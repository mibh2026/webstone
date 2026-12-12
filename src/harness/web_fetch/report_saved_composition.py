"""Combine validated saved comparisons without changing their measured records."""
from harness.web_fetch.report_model import RenderContext
from copy import deepcopy
import json
import shutil
import re
from collections import Counter
from decimal import Decimal
from pathlib import Path, PurePosixPath

from lexbench_webfetch.paths import contained_path, safe_identifier
from harness.record_io import file_sha256 as _hash
from harness.web_fetch.report_i18n import saved_matrix_text as _text


def _frozen_report(root, binding):
    """Verify a published tree without reinterpreting its historical verdicts."""
    audit = root / 'saved-matrix-audit.json'
    if _hash(audit) != binding['sha256']:
        raise ValueError('Frozen report audit changed')
    files = _read(audit)['files']
    inventory = list(root.rglob('*'))
    if root.is_symlink() or any(p.is_symlink() for p in inventory):
        raise ValueError('Frozen reports reject symlinks')
    actual = {p.relative_to(root).as_posix() for p in inventory if p.is_file()}
    if actual != set(files) | {'saved-matrix-audit.json'}:
        raise ValueError('Frozen report file inventory changed')
    for name, digest in files.items():
        if _hash(root / name) != digest:
            raise ValueError('Frozen report file changed: ' + name)
    return _read(root / 'matrix.json')


def _namespace_extension_evidence(text):
    """Qualify lazy sources only in views rendered beneath the outer report root."""
    if re.search(r'\bdata-record=', text):
        raise ValueError('Nested report requires explicit evidence-file bindings')
    return re.sub(r'\bdata-file="([^"]+)"', r'data-file="additional/\1"', text)


def _restore_extension_evidence(text):
    """Recover only the namespace projection used by frozen older extensions."""
    return re.sub(r'\bdata-file="additional/([^"]+)"', r'data-file="\1"', text)


def _extended_home(base, addition, base_model, added_model, overview, note, *, ranked=False, presentation=None):
    """Use saved comparison cells; never recompute scores across scorer editions."""
    from bs4 import BeautifulSoup
    from html import escape
    old = BeautifulSoup(base, 'html.parser')
    new = BeautifulSoup(addition, 'html.parser')
    family_order = [f['id'] for f in base_model['report_families']]
    added_order = [f['id'] for f in added_model['report_families']]
    if set(family_order) != set(added_order):
        raise ValueError('Report extensions require the same task families')
    for identifier in ['ranking-overall', *('ranking-' + f for f in family_order)]:
        target, source = old.find('table', id=identifier), new.find('table', id=identifier)
        if target is None or source is None:
            raise ValueError('Missing comparison table: ' + identifier)
        if ranked:
            continue
        # An unranked source has no index column. Add one before merging so
        # the same schema preserves provider links and all saved metric cells.
        for table in (target, source):
            if table.get('data-row-index') == 'false':
                table.thead.tr.insert(0, old.new_tag('th'))
                if table.has_attr('data-col'):
                    table['data-col'] = str(int(table['data-col']) + 1)
                for row in table.tbody.find_all('tr', recursive=False):
                    row.insert(0, old.new_tag('td'))
        if identifier == 'ranking-overall':
            # Sortable headers may wrap their labels in a button.
            unknown_headers = [next((h for h in table.select('thead th')
                                    if re.search('无法判定|Undecidable', h.get_text())), None)
                               for table in (target, source)]
            if any(h is not None for h in unknown_headers):
                header = next(h for h in unknown_headers if h is not None)
                for table, present in zip((target, source), unknown_headers, strict=True):
                    if present is None:
                        table.thead.tr.insert(4, deepcopy(header))
                        for row in table.tbody.find_all('tr', recursive=False):
                            cell = old.new_tag('td', attrs={'data-sort': '0'})
                            cell.string = '0'
                            row.insert(4, cell)
        old_rows, new_rows = target.tbody.find_all('tr', recursive=False), source.tbody.find_all('tr', recursive=False)
        if len(old_rows) != len(base_model['providers']) or len(new_rows) != len(added_model['providers']):
            raise ValueError('Comparison table provider population differs')
        target['data-row-index'] = 'false'
        target.thead.tr.find(['th', 'td']).string = _text('extension_index')
        if identifier == 'ranking-overall':
            target_headers = target.thead.tr.find_all('th', recursive=False)
            source_headers = source.thead.tr.find_all('th', recursive=False)
            if len(source_headers) != len(target_headers):
                longer, shorter = ((source, target) if len(source_headers) > len(target_headers)
                                   else (target, source))
                headers = longer.thead.tr.find_all('th', recursive=False)
                if abs(len(source_headers) - len(target_headers)) != 1 or not re.match(
                        r'^(审查结果|Review coverage)', headers[-1].get_text(strip=True)):
                    raise ValueError('Incompatible overall comparison metrics')
                shorter.thead.tr.append(deepcopy(headers[-1]))
                for row in shorter.tbody.find_all('tr', recursive=False):
                    cell = old.new_tag('td', attrs={'data-sort': '-1'})
                    cell.string = _text('extension_unrecorded')
                    row.append(cell)
                source_headers = source.thead.tr.find_all('th', recursive=False)
            if len(source_headers) != len(target.thead.tr.find_all('th', recursive=False)):
                raise ValueError('Incompatible overall comparison metrics')
        for index, row in enumerate(old_rows, 1):
            row.find('td').string = str(index)
        for index, row in enumerate(new_rows, len(old_rows) + 1):
            cells = row.find_all('td', recursive=False)
            if identifier == 'ranking-overall':
                if len(cells) != len(source_headers):
                    raise ValueError('Unexpected overall metric columns')
                offset = 4 + int(any(h is not None for h in unknown_headers))
                reordered = cells[:offset] + [cells[offset + added_order.index(f)] for f in family_order] + cells[offset + len(added_order):]
                row.clear()
                for cell in reordered:
                    row.append(cell)
            row.find('td').string = str(index)
            for link in row.find_all('a', href=True):
                link['href'] = 'additional/' + link['href']
            target.tbody.append(row)
        # Values remain sortable, but mixed scorer editions have no shared best.
        for cell in target.find_all(True):
            if 'class' in cell.attrs:
                cell['class'] = [c for c in cell['class'] if c not in {'good', 'bad'} and not re.search(r'best|worst|winner', c)]
        for emphasis in target.find_all('strong'):
            emphasis.unwrap()
        for index, header in enumerate(target.select('thead th')):
            button = header.find('button', class_='sort-button')
            if button:
                button['onclick'] = f"sortTable('{identifier}',{index})"
    if not ranked:
        explanation = old.new_tag('p', attrs={'class': 'source-note', 'data-composition-scope': 'scoring'})
        explanation.string = note
        old.find('table', id='ranking-overall').parent.insert_before(explanation)
    methods = old.find('table', id='method-overview')
    legacy_overview = methods is None
    column_count = len(methods.select('thead th')) if methods is not None else 0
    show_prices = column_count == 3 if column_count else (
        not legacy_overview or any(re.search(r'\d', m['price']) for m in overview))
    if methods is None:
        from harness.web_fetch.report import section, table
        from harness.web_fetch.report_i18n import t
        headers = [t('method', 'Method'), t('configuration', 'Configuration'),
                   _text('extension_price_column')]
        fragment = section(headers[1],
            table(headers if show_prices else headers[:2], [], 'method-overview',
                  metrics=[], include_index=False),
            'method-overview-section')
        old.find(id='overall-ranking').insert_after(BeautifulSoup(fragment, 'html.parser'))
        methods = old.find('table', id='method-overview')
    for method in overview:
        row = old.new_tag('tr', attrs={'data-added-method': method['id']})
        settings = '<p>' + escape(method['configuration']) + '</p>'
        if method.get('configurations'):
            settings = '<dl class="method-settings">' + ''.join(
                '<div><dt>' + escape(group['category']) + '</dt><dd><ul class="method-parameters">'
                + ''.join('<li><span>' + escape(parameter['label']) + '</span><code>'
                    + escape(parameter['name'] + '=' + json.dumps(parameter['value'], ensure_ascii=False, separators=(',', ':')))
                    + '</code></li>' for parameter in group['parameters'])
                + '</ul>' + ('<p>' + escape(group['note']) + '</p>' if group.get('note') else '')
                + '</dd></div>' for group in method['configurations']) + '</dl>'
        sources = ' · '.join('<a href="' + escape(s['url'], quote=True) + '">' + escape(s['label']) + '</a>' for s in method['sources'])
        pricing = (
            '<td>' + escape(method['price']) + '<p>' + escape(method['billing'])
            + '</p>' + sources + '</td>'
        ) if show_prices else ''
        fragment = BeautifulSoup(
            '<td><a href="additional/providers/' + escape(method['id']) + '.html">'
            + escape(method['label']) + '</a><small class="method-execution">'
            + escape(method['execution']) + '</small></td><td>' + settings + '</td>' + pricing,
            'html.parser')
        for cell in list(fragment.contents):
            row.append(cell)
        methods.tbody.append(row)
    if legacy_overview:
        methods['style'] = 'table-layout:fixed;width:100%'
        for heading, width in zip(methods.select('thead th'), ('28%', '47%', '25%') if show_prices else ('32%', '68%'), strict=True):
            heading['style'] = 'width:' + width
        for cell in methods.select('tbody td'):
            cell['style'] = 'white-space:normal;overflow-wrap:anywhere;vertical-align:top'
        for execution in methods.select('.method-execution'):
            execution['style'] = 'display:block;margin-top:4px'
    heading = old.find(id='overall-ranking')
    if heading and heading.find('h2'):
        heading.find('h2').string = _text('extension_audit_title')
    before_count = len(base_model['providers'])
    after_count = before_count + len(added_model['providers'])
    for node in old.find_all(string=True):
        if node.parent.get('data-composition-scope'):
            continue
        text = str(node)
        updated = re.sub(r'\b' + str(before_count) + r' 种(已测)?方法',
                         lambda match: str(after_count) + ' 种' + (match[1] or '') + '方法', text)
        updated = updated.replace('按本轮任务通过率排序。', _text('extension_audit_basis'))
        if updated != text:
            node.replace_with(updated)
    entry = old.new_tag('p', attrs={'class': 'source-note', 'data-added-report': 'true'})
    entry.append(BeautifulSoup('<a href="additional/index.html">' + escape(_text('extension_method_details')) + '</a>', 'html.parser'))
    methods.parent.insert_after(entry)
    if ranked:
        _unified_home(old, base_model, added_model, presentation)
    return str(old)


def _rank_extension_table(table, score_column, *, minimize=(), maximize=(), ascending=False):
    """Use the report owner's ranking and extrema implementation on saved cells."""
    from bs4 import BeautifulSoup
    from harness.web_fetch.report import comparative_rows, shared_ranks
    from harness.web_fetch.report_model import MethodScope, model_render_context
    for emphasis in table.select('strong'):
        emphasis.unwrap()
    rows = table.tbody.find_all('tr', recursive=False)
    rows.sort(key=lambda row: (1 if ascending else -1) * float(row.find_all('td')[score_column]['data-sort']))
    scores = [float(row.find_all('td')[score_column]['data-sort']) * (-1 if ascending else 1) for row in rows]
    directions = {c: ('saved_metric_' + str(c), 'min') for c in minimize}
    directions.update({c: ('saved_metric_' + str(c), 'max') for c in maximize})
    ctx = model_render_context(methods=MethodScope(), descriptive_ranks=True)
    highlighted = comparative_rows([('', ''.join(str(c) for c in row.find_all('td', recursive=False))) for row in rows], directions, ctx=ctx)
    table.tbody.clear()
    for (_, cells), rank in zip(highlighted, shared_ranks(scores), strict=True):
        row = BeautifulSoup('<tr>' + cells + '</tr>', 'html.parser').tr
        row.find('td').string = str(rank)
        table.tbody.append(row)
    table['data-row-index'] = 'false'
    table.thead.tr.find('th').string = _text('extension_rank')


def _model_fetch_badges(page):
    """Mark methods the registry declares as a model company's own web retrieval tool."""
    from harness.web_fetch.methods import report_method_catalog
    methods = {name: row for name, row in report_method_catalog()['methods'].items()
               if 'model_fetch' in row.get('report_badges', ())}
    labels = {label for row in methods.values()
              for label in (*row['label'].values(), *row.get('report_label_variants', ()))}
    route = re.compile(r'/providers/(?:' + '|'.join(map(re.escape, methods)) + r')\.html$')
    for link in page.select('a[href], span[data-report-en]'):
        if link.name == 'a' and not route.search('/' + link['href']):
            continue
        if link.name == 'span' and (link.get('data-report-en') not in labels or link.find_parent('a')):
            continue
        if link.select_one('.model-fetch-badge'):
            continue
        badge = page.new_tag('sup', attrs={'class': 'model-fetch-badge',
            'title': _text('extension_model_fetch_title'),
            'style': 'font-size:10px;margin-left:4px;padding:2px 4px;border-radius:4px;background:#e8efff;color:#1746a2;white-space:nowrap'})
        badge.string = _text('extension_model_fetch')
        link.append(badge)


def _extension_case_routes(cases, added):
    """Match every task once, retaining duplicate URLs with distinct case IDs."""
    remaining = dict(cases)
    pending = {case['id']: case for case in added}
    routes = {}
    def key(case):
        return case['url'], case.get('name', '')
    def contract(case):
        return {k: v for k, v in case.items() if k != 'id'}
    def bind(source, target):
        routes[source] = target
        pending.pop(source)
        remaining.pop(target)
    # Stable task IDs take precedence even when the frozen editions differ.
    for identifier, case in list(pending.items()):
        if identifier in remaining and key(case) == key(remaining[identifier]):
            bind(identifier, identifier)
    # Renamed IDs require a uniquely matching frozen definition. Never guess
    # how indistinguishable repeated tasks correspond across editions.
    for identifier, case in list(pending.items()):
        matches = sorted(i for i, candidate in remaining.items()
                         if key(candidate) == key(case) and contract(candidate) == contract(case))
        if len(matches) == 1:
            bind(identifier, matches[0])
    for identifier, case in list(pending.items()):
        matches = [i for i, candidate in remaining.items() if key(candidate) == key(case)]
        if len(matches) != 1:
            raise ValueError('Report extension has ambiguous or unmatched task identities')
        bind(identifier, matches[0])
    if remaining:
        raise ValueError('Report extension omitted task identities')
    return routes


def _uncalled_without_result(row):
    return (row.get('status') == 'not_called' and row.get('called') is False
            and row.get('record_path') is None)


def _joined_presentation(output, *, ctx):
    """Join frozen renderer inputs through a one-to-one task identity mapping."""
    from harness.record_io import load_jsonl
    base = _read(output / 'dataset.json')
    cases = {c['id']: c for c in base['cases']}
    base_records = load_jsonl(output / 'results.jsonl')
    extra = _read(output / 'additional/dataset.json')
    routes = _extension_case_routes(cases, extra['cases'])
    if any(c.get('task_kind', 'body') != cases[routes[c['id']]].get('task_kind', 'body') for c in extra['cases']):
        raise ValueError('Joined presentation requires the same task kinds')
    audit = _read(output / 'additional/saved-matrix-audit.json')
    paths = {name: 'additional/' + name for name in audit['files']}
    added_records = _project(load_jsonl(output / 'additional/results.jsonl'), paths)
    records, views = [], {}
    for prefix, dataset, source_records, mapping in (
            ('', base, base_records, {key: key for key in cases}),
            ('additional/', extra, added_records, routes)):
        source_cases = {case['id']: case for case in dataset['cases']}
        for record in source_records:
            source_id = record['case_id']
            comparison_id = mapping[source_id]
            key = record['provider'], comparison_id
            if key in views:
                raise ValueError('Joined presentation repeats a saved task result')
            case = (_read(contained_path(output, record['report_source_case_path'], reject_symlinks=True))
                    if record.get('report_source_case_path') else record.get('report_source_case') or source_cases[source_id])
            views[key] = {'case': case,
                'task_href': prefix+'datasets/'+source_id+'.html',
                'attempt_href': prefix+'attempts/'+record['attempt_id']+'.html'}
            record['case_id'] = comparison_id
            records.append(record)
    base_model, added_model = _read(output/'matrix.json'), _read(output/'additional/matrix.json')
    providers = base_model['providers'] + added_model['providers']
    from harness.web_fetch.report import succeeded, measured
    expected = {}
    for model, mapping in ((base_model, {key: key for key in cases}), (added_model, routes)):
        for row in model['rows']:
            # An explicitly uncalled position remains in the missing inventory.
            if _uncalled_without_result(row):
                continue
            key = row['provider'], mapping[row['suite'] + '--' + row['case_id']]
            if key in expected:
                raise ValueError('Joined presentation repeats a saved task result')
            expected[key] = row
    if len(records) != len(expected):
        raise ValueError('Joined presentation result population differs')
    for record in records:
        row = expected[record['provider'], record['case_id']]
        case = views[record['provider'], record['case_id']]['case']
        verdict = succeeded(record, case, ctx=ctx) if measured(record, case, ctx=ctx) else None
        # Adapter rejection retains its saved failure value without claiming a
        # product call or entering the measurable-result denominator.
        if row.get('status') == 'adapter_rejected':
            verdict = False
        if (verdict != row['passed']
                or record['elapsed_ms'] != row['elapsed_ms']):
            raise ValueError('Joined presentation changed saved scores or latency')
    return cases, records, providers, base.get('report_suites', []), views


def _presentation_suites(suites, options):
    if options is None:
        options = {}
    if not isinstance(options, dict) or set(options) - {'family_order', 'family_labels', 'collapse_configuration', 'ranking_prices'}:
        raise ValueError('Unsupported saved-report presentation options')
    labels = options.get('family_labels', {})
    if (not isinstance(labels, dict) or set(labels) - {suite['id'] for suite in suites}
            or any(not isinstance(label, str) or not label.strip() for label in labels.values())):
        raise ValueError('Family presentation labels must name existing families with nonempty text')
    suites = [{**suite, 'label': labels.get(suite['id'], suite['label'])} for suite in suites]
    for key in ('collapse_configuration', 'ranking_prices'):
        if key in options and type(options[key]) is not bool:
            raise ValueError('Presentation collapse/pricing options must be boolean')
    order = options.get('family_order')
    if order is None:
        return suites
    if (not isinstance(order, list) or not all(isinstance(key, str) for key in order)
            or len(order) != len(set(order)) or set(order) != {suite['id'] for suite in suites}):
        raise ValueError('Family presentation order must name every family exactly once')
    by_id = {suite['id']: suite for suite in suites}
    return [by_id[key] for key in order]


def _apply_presentation_options(page, presentation):
    order = presentation['family_order']
    labels = presentation['family_labels']
    for bar in page.select('.tab-bar'):
        buttons = bar.find_all('button', recursive=False)
        by_key = {button.get('data-tab'): button for button in buttons}
        if len(buttons) != len(order) or set(by_key) != set(order):
            continue
        for key in order:
            by_key[key].string = labels[key]
            bar.append(by_key[key].extract())
        panels = [page.find(id=by_key[key].get('aria-controls')) for key in order]
        if all(panel is not None and panel.parent is bar.parent for panel in panels):
            for key, panel in zip(order, panels, strict=True):
                heading = panel.find('h3')
                if heading is not None:
                    heading.string = labels[key]
                bar.parent.append(panel.extract())
    if presentation['options'].get('collapse_configuration'):
        owner = page.find(id='method-overview-section')
        if owner is not None and owner.select_one('details.method-configuration') is None:
            container = owner.select_one('.wrap') or owner
            heading = container.find('h2')
            if heading is None:
                raise ValueError('Method configuration heading is missing')
            details = page.new_tag('details', attrs={'class': 'method-configuration'})
            summary = page.new_tag('summary')
            heading['style'] = 'display:inline'
            summary.append(heading.extract())
            details.append(summary)
            for node in list(container.contents):
                details.append(node.extract())
            container.append(details)


def _shared_presentations(output, *, options=None):
    """Render one participant matrix through the existing shared components."""
    from harness.web_fetch import report as renderer
    from harness.web_fetch.report_model import MethodScope, RenderContext, model_render_context
    cases, records, providers, suites, views = _joined_presentation(output, ctx=RenderContext())
    suites = _presentation_suites(suites, options)
    from harness.web_fetch.report_model import report_model
    model = report_model({'cases': list(cases.values())}, records, participants=providers, suites=suites)
    labels = model.labels
    ctx = model_render_context(model, methods=MethodScope(), descriptive_ranks=True, result_views=views)
    overall = renderer.overall_ranking(records, cases, passing_latency=True, ctx=ctx)
    return {'options': options or {}, 'family_order': [suite['id'] for suite in suites],
            'family_labels': {suite['id']: suite['label'] for suite in suites},
            'overall': overall, 'usage': renderer.token_usage_comparison(records, ctx=ctx),
            'method_prices': _read(output/'extension-prices.json') if (output/'extension-prices.json').is_file() else {},
            'families': {f['id']: renderer.saved_suite_ranking(records, cases, f['id'], ctx=ctx) for f in suites},
            'timing': renderer.overview_matched_latency(records, cases, ctx=ctx),
            'cards': ''.join(renderer.overview_card(records, cases, f['id'], f['label'], list(labels), ctx=ctx) for f in suites),
            'analysis': renderer.analysis_body(records, cases, ctx=ctx) + renderer.all_final_call_latency(records, ctx=ctx),
            'guide': renderer.render_explainer(output, cases, records, authored=False, ctx=ctx)}


def _unified_home(page, base_model, added_model, presentation):
    """Install shared-renderer views without grouping contestants by source."""
    from bs4 import BeautifulSoup
    from harness.web_fetch.report_style import RANKING_STICKY
    rows = base_model['rows'] + added_model['rows']
    if rows and all(row.get('called') and row.get('passed') is not None for row in rows):
        # A complete joined comparison must not inherit base-only coverage counts.
        for node in page.select('.reliability, #overview p.callout, #completion'):
            node.decompose()
    limits = page.find(id='saved-limitations')
    if limits is not None and not limits.find('li'):
        limits.decompose()
    for note in page.select('[data-composition-scope], [data-added-report]'):
        note.decompose()
    method_section = page.find(id='method-overview-section')
    if method_section:
        owner = method_section.select_one('.wrap') or method_section
        intro = owner.find('p', recursive=False)
        if intro:
            intro.string = _text('extension_price_units')
    page.select_one('#overall-ranking h2').string = _text('extension_ranking_title')
    for identifier, content in [('ranking-overall', presentation['overall']),
                                *[('ranking-' + key, value) for key, value in presentation['families'].items()]]:
        rendered = BeautifulSoup(content, 'html.parser')
        fragment = rendered.find('table', id=identifier)
        if identifier == 'ranking-overall':
            owner = page.find(id='overall-ranking')
            container = owner.select_one('.wrap') or owner
            heading = owner.find('h2').extract()
            container.clear()
            container.append(heading)
            # Install the whole component, including conditional latency and
            # metric explanations, rather than retaining base-only siblings.
            container.append(rendered)
        else:
            page.find('table', id=identifier).replace_with(fragment)
        if fragment.select_one('td[data-rank]') is not None:
            fragment.thead.tr.find('th').string = _text('extension_rank')
        else:
            if identifier != 'ranking-overall':
                for note in rendered.select('p.callout'):
                    fragment.parent.insert_before(note)
            if identifier == 'ranking-overall':
                page.select_one('#overall-ranking h2').string = _text('extension_audit_title')
        fragment['data-row-index'] = 'false'
    if presentation.get('usage'):
        rendered_usage = BeautifulSoup(presentation['usage'], 'html.parser')
        target = page.find(id='token-consumption') or page.find(id='token-usage')
        if target is not None:
            target.replace_with(rendered_usage)
        else:
            page.find(id='overall-ranking').insert_after(rendered_usage)
    if page.head and page.select_one('#ranking-overall td[data-rank]'):
        style = page.new_tag('style', attrs={'data-report-page-style': ''})
        style.string = RANKING_STICKY
        page.head.append(style)
    timing = page.select_one('#overall-matched-latency .wrap')
    if timing:
        timing.clear()
        timing.append(BeautifulSoup('<h2>' + _text('extension_shared_latency') + '</h2>' + presentation['timing'], 'html.parser'))
        for note in timing.select('p.source-note'):
            note.decompose()
        if timing.find('details'):
            timing.find('details')['open'] = ''
    cards = page.select_one('#overview .grid')
    if cards:
        cards.clear()
        cards.append(BeautifulSoup(presentation['cards'], 'html.parser'))
    for node in list(page.find_all(string=True)):
        text = str(node)
        text = text.replace(_text('extension_audit_basis'), _text('extension_ordering'))
        if text != str(node):
            node.replace_with(text)
    _apply_presentation_options(page, presentation)
    added_ids = {provider['id'] for provider in added_model['providers']}
    for link in page.select('a[href^="providers/"]'):
        if Path(link['href']).stem in added_ids:
            link['href'] = 'additional/' + link['href']
    _model_fetch_badges(page)
    if presentation['options'].get('ranking_prices', True):
        _home_method_summary(page, presentation.get('method_prices', {}))


def _home_method_summary(page, prices=None):
    """Reuse the saved method overview for compact ranking prices and routes."""
    methods = {}
    prices = prices or {}
    overview = page.select_one('#method-overview')
    heading = overview.select_one('thead') if overview else None
    if heading and len(heading.select('th')) == 2:
        return
    overview_unit = bool(heading and re.search(r'千次|1,?000\s*(?:requests?|calls?)', heading.get_text(), re.I))
    for row in page.select('#method-overview tbody tr'):
        cells = row.find_all('td', recursive=False)
        link = row.select_one('a[href*="providers/"]')
        if len(cells) < 3 or link is None:
            continue
        execution = cells[0].select_one('.method-execution')
        execution = execution.get_text(' ', strip=True) if execution else cells[0].get_text(' ', strip=True)
        local = bool(re.search(r'本地|local|CLI', execution, re.I))
        remote = bool(re.search(r'API|云端|远程|remote|hosted|HTTP', execution, re.I))
        price_node = cells[-1].select_one('.method-price')
        price = price_node.get_text(strip=True) if price_node else next(cells[-1].stripped_strings, '')
        override = prices.get(Path(link['href']).stem)
        if override is not None:
            price = override['price']
            price_node = None
        amount = re.match(r'\$([\d,.]+)(?:[–−-]\$?([\d,.]+))?', price)
        per_thousand = bool(re.search(r'/\s*(?:千次|1,?000\s*(?:requests?|calls?|fetches|次))', price, re.I))
        per_request = bool(re.search(r'/\s*(?:次(?:调用)?|requests?|calls?|fetch(?:es)?)(?!\w)', price, re.I))
        if price_node and overview_unit and amount and amount.end() == len(price):
            per_thousand = True
        money = r'\$[\d,.]+(?:[–−-]\$?[\d,.]+)?'
        native = re.fullmatch(rf'({money}(?:\s*/\s*{money})?)\s*/\s*(hour|million tokens)', price, re.I)
        note = None
        if local:
            price = '—'
        elif native:
            price = native[1]
            if native[2].lower() == 'hour':
                price = _text('extension_price_hour_amount', amount=price)
                note = _text('extension_price_duration')
            else:
                if '/' in price:
                    incoming, outgoing = (part.strip() for part in price.split('/'))
                    price = _text('extension_price_tokens', incoming=incoming, outgoing=outgoing)
                note = _text('extension_price_token_unit')
        elif amount and per_request:
            price = '$' + '–'.join(format((Decimal(value.replace(',', '')) * 1000).normalize(), 'f')
                             for value in amount.groups() if value is not None)
            price = _text('extension_price_requests', amount=price)
        elif amount and per_thousand:
            price = '$' + amount[1] + ('–' + amount[2] if amount[2] else '')
            if override and override.get('billing_mode') == 'difficulty':
                price = _text('extension_price_pages', amount=price)
                note = _text('extension_price_difficulty')
            else:
                price = _text('extension_price_requests', amount=price)
        elif override and override.get('billing_mode') == 'unpublished':
            price = _text('extension_price_unpublished')
        else:
            price = '—'
        if override and override.get('billing'):
            billing = override['billing']
            paragraph = cells[-1].select_one('.method-billing p') or cells[-1].find('p')
            if paragraph is None:
                paragraph = page.new_tag('p')
                cells[-1].append(paragraph)
            paragraph.clear()
            translated = page.new_tag('span', attrs={'data-report-en': billing['en']})
            translated.string = billing['zh']
            paragraph.append(translated)
            scope = cells[-1].select_one('.method-price-scope')
            if scope and scope is not paragraph:
                scope.decompose()
            overview_price = cells[-1].select_one('.method-price')
            if overview_price:
                overview_price.string = price
            elif cells[-1].contents and isinstance(cells[-1].contents[0], str):
                cells[-1].contents[0].replace_with(price)
        if override and override.get('note') and not local:
            note = override['note']
        route = _text('extension_local') if local else 'API' if remote else None
        methods[Path(link['href']).stem] = (price, note, route)
    if set(prices) - set(methods):
        raise ValueError('Method price quote names an unknown method')
    ranking = page.select_one('#ranking-overall')
    if ranking is None:
        return
    heading = page.new_tag('th')
    heading.string = _text('extension_price_column')
    ranking.thead.tr.append(heading)
    for row in ranking.select('tbody tr'):
        link = row.select_one('a[href*="providers/"]')
        price, note, execution = methods.get(Path(link['href']).stem, ('—', None, None)) if link else ('—', None, None)
        cell = page.new_tag('td', attrs={'class': 'method-unit-price'})
        value = page.new_tag('span', attrs={'class': 'method-price-amount'})
        value.string = price
        cell.append(value)
        if note:
            detail = page.new_tag('small', attrs={'class': 'method-price-note',
                'style': 'display:block;font-size:11px;line-height:1.4;margin-top:3px;opacity:.75;white-space:normal'})
            if isinstance(note, dict):
                translated = page.new_tag('span', attrs={'data-report-en': note['en']})
                translated.string = note['zh']
                detail.append(translated)
            else:
                detail.string = note
            cell.append(detail)
        row.append(cell)
        if execution:
            badge = page.new_tag('sup', attrs={'class': 'method-route-badge',
                'style': 'font-size:10px;margin-left:4px;padding:2px 4px;border-radius:4px;background:#e8efff;color:#1746a2;white-space:nowrap'})
            badge.string = execution
            link.append(badge)


def _check_method_presentation(page):
    """Check authored method prose and diagnostic tables, excluding evidence/code."""
    from bs4 import BeautifulSoup
    overview = page.select_one('#method-overview')
    if overview and overview.thead:
        columns = len(overview.select('thead th'))
        if any(len(row.find_all('td', recursive=False)) != columns
               for row in overview.select('tbody tr')):
            raise ValueError('Inconsistent method overview column counts')
    if not (page.html and str(page.html.get('lang', '')).startswith('en')):
        for paragraph in page.select('#method-overview td:nth-child(2) p'):
            authored = BeautifulSoup(str(paragraph), 'html.parser')
            for source in authored.select('code, pre, q, blockquote, [data-evidence]'):
                source.decompose()
            prose = re.sub(r'https?://\S+', '', authored.get_text(' ', strip=True))
            if re.search(r"(?:[A-Za-z][A-Za-z’'_-]*[ ,;:]+){12}[A-Za-z]", prose):
                raise ValueError('Chinese method explanation contains English prose')
    table = page.select_one('#overall-matched-latency-table')
    if table and (table.select('[data-rank], strong, .good, .comparison-winner') or
                  table.get('data-row-index') != 'false' or len(table.select('thead th')) != 4):
        raise ValueError('Shared-pass latency must remain unranked diagnostic detail')


_EXTENSION_ROUTES = ('analysis/index.html', 'methodology/index.html',
                     'adoption/index.html', 'reproduce/index.html', 'review/index.html',
                     'guide/index.html', 'accounts/index.html', 'changes/index.html')


def _namespace_review_ids(content, prefix, *, used=None):
    """Keep retained controls and accessibility references with their elements."""
    used = set() if used is None else set(used)
    renamed = {}
    for tag in content.select('[id]'):
        original = tag['id']
        identifier = prefix + original
        while identifier in used:
            identifier = prefix + identifier
        used.add(identifier)
        renamed[original] = tag['id'] = identifier
    for tag in content.find_all(True):
        if tag.get('href', '').startswith('#'):
            tag['href'] = '#' + renamed.get(tag['href'][1:], tag['href'][1:])
        for attribute in list(tag.attrs):
            if attribute.startswith('on'):
                tag[attribute] = re.sub(r'''(['"])([^'"]+)\1''',
                    lambda m: m[1] + renamed.get(m[2], m[2]) + m[1], tag[attribute])
            elif attribute in {'for', 'aria-controls', 'aria-labelledby', 'aria-describedby'}:
                tag[attribute] = ' '.join(renamed.get(value, value) for value in tag[attribute].split())


def _review_source_sections(old, new, base_model, added_model):
    # Review scopes and protocols belong to their source, including prose
    # without a table. Keep complete sections instead of joining by schema.
    _namespace_review_ids(new, 'additional-', used={tag['id'] for tag in old.select('[id]')})
    for page, model in ((old, base_model), (new, added_model)):
        labels = ', '.join(provider.get('label', provider['id']) for provider in model['providers'])
        for section in page.select('main section'):
            if section.has_attr('data-source-review') or section.find_parent(attrs={'data-source-review': True}):
                continue
            heading = section.find('h2')
            if heading:
                label = page.new_tag('span', attrs={'class': 'source-note'})
                label.string = ' · ' + labels
                heading.append(label)
    container = old.find('main') or old.body
    for child in list((new.find('main') or new.body).children):
        if not isinstance(child, str) and (child.name == 'h1' or child.find('h1')):
            continue
        container.append(child)
    return str(old)


def _extension_page(base, addition, route, base_model, added_model, overview, note):
    """Merge public comparisons and method inventories, preserving source evidence."""
    from bs4 import BeautifulSoup
    from urllib.parse import urljoin, urlsplit
    import posixpath
    old, new = BeautifulSoup(base, 'html.parser'), BeautifulSoup(_namespace_extension_evidence(addition), 'html.parser')
    if route == 'changes/index.html':
        if note:
            section = old.new_tag('section', attrs={'class':'section', 'id':'report-extension-change'})
            heading = old.new_tag('h2')
            heading.string = _text('changes_report_update')
            paragraph = old.new_tag('p')
            paragraph.string = note
            section.extend([heading, paragraph])
            container = old.find('main') or old.body
            hero = container.select_one('.hero')
            if hero:
                hero.insert_after(section)
            else:
                container.insert(0, section)
        return str(old)
    if route == 'accounts/index.html':
        for paragraph in old.find_all('p'):
            if paragraph.get_text().strip().startswith('需要供应商账号的方法：'):
                paragraph.append('、' + '、'.join(p.get('label', p['id']) for p in added_model['providers']))
    if route == 'adoption/index.html':
        from html import escape
        prices = old.select_one('#method-guide-pricing .wrap')
        if prices:
            fragment = '<div class="table-wrap"><table id="model-fetch-pricing"><thead><tr>' + ''.join('<th>' + escape(label) + '</th>' for label in _text('extension_prices_headers')) + '</tr></thead><tbody>'
            for method in overview:
                fragment += '<tr><td><a href="../additional/providers/' + method['id'] + '.html">' + escape(method['label']) + '</a></td><td>' + escape(method['price']) + '</td><td>' + escape(method['billing']) + '</td><td>' + ' · '.join('<a href="' + escape(s['url'], quote=True) + '">' + escape(s['label']) + '</a>' for s in method['sources']) + '</td></tr>'
            prices.append(BeautifulSoup(fragment + '</tbody></table></div>', 'html.parser'))
        incoming = new.find(id='method-guide-pricing')
        if incoming:
            incoming.decompose()
    # Relative links in copied fragments still target the added frozen report.
    for tag in new.select('[href], [src]'):
        for attribute in ('href', 'src'):
            value = tag.get(attribute)
            if not value or value.startswith('#') or urlsplit(value).scheme or value.startswith('//'):
                continue
            resolved = urlsplit(urljoin('https://report.invalid/additional/' + route, value))
            tag[attribute] = posixpath.relpath(resolved.path.lstrip('/'), posixpath.dirname(route))
            if resolved.query:
                tag[attribute] += '?' + resolved.query
            if resolved.fragment:
                tag[attribute] += '#' + resolved.fragment
    if route == 'review/index.html':
        return _review_source_sections(old, new, base_model, added_model)
    if route == 'adoption/index.html':
        interfaces = old.find(id='method-guide-interfaces')
        if interfaces:
            container = interfaces.select_one('.wrap') or interfaces
            for provider in added_model['providers']:
                panel = new.find(id='interface-' + provider['id'])
                if panel:
                    existing = interfaces.find(id=panel['id'])
                    if existing:
                        existing.replace_with(panel)
                    else:
                        container.append(panel)
    def headers(table):
        return tuple(c.get_text(' ', strip=True) for c in table.select('thead th'))
    def indexed(table):
        head = headers(table)
        rows = table.select('tbody tr')
        return (table.get('data-row-index') != 'false' and head
                and head[0] in {'序号', 'No.', 'No', '#'}
                and all(row.find('td') and not row.find('td').find('a')
                        and not row.find('td').has_attr('data-rank')
                        and row.find('td').get_text(strip=True) == str(index)
                        for index, row in enumerate(rows, 1)))
    tables = list(old.select('table'))
    unmatched = []
    for source_table in list(new.select('table')):
        candidates = [t for t in tables if headers(t) == headers(source_table)]
        if len(candidates) == 1:
            target_table = candidates[0]
            renumber = indexed(target_table) and indexed(source_table)
            if len(headers(source_table)) > 1 and headers(source_table)[1] in {'任务类别', '核对点', '参数'}:
                continue
            for row in list(source_table.tbody.find_all('tr', recursive=False)):
                target_table.tbody.append(row)
            if renumber:
                for index, row in enumerate(target_table.tbody.find_all('tr', recursive=False), 1):
                    row.find('td').string = str(index)
            else:
                target_table['data-row-index'] = 'false'
        elif source_table.tbody and source_table.tbody.find('tr'):
            unmatched.append(source_table)
    # Include interface/settings/review sections that have no corresponding base section.
    selected = []
    for section in new.select('section'):
        heading = section.find(['h1', 'h2'])
        if not heading or heading.name == 'h1':
            continue
        identifier = section.get('id')
        if identifier and not old.find(id=identifier):
            selected.append(section)
        elif any(table in section.descendants for table in unmatched):
            selected.append(section)
    container = old.find('main') or old.body
    for section in selected:
        container.append(section)
    if route == 'methodology/index.html':
        for table in old.select('table'):
            if '外层超时' not in headers(table):
                continue
            represented = {Path(link['href']).stem for link in table.select('tbody a[href]')}
            for row in table.select('tbody tr'):
                cells = row.find_all('td')
                if len(cells) > 1:
                    represented.add(cells[1].get_text(strip=True))
            for provider in added_model['providers']:
                if provider['id'] in represented or provider.get('label', provider['id']) in represented:
                    continue
                settings = [s for group in added_model.get('execution_settings', [])
                            if group['provider'] == provider['id'] for s in group['settings']]
                def observed(key, settings=settings):
                    values = sorted({str(s[key]) for s in settings if key in s})
                    return ' / '.join(values) if values else _text('extension_unrecorded')
                row = old.new_tag('tr')
                values = [str(len(table.select('tbody tr')) + 1), provider.get('label', provider['id']),
                          '—', observed('timeout_seconds'), *([_text('extension_unrecorded')]*3), observed('max_failure_retries')]
                for value in values:
                    cell = old.new_tag('td')
                    cell.string = value
                    row.append(cell)
                table.tbody.append(row)
        details = old.new_tag('details')
        summary = old.new_tag('summary')
        summary.string = _text('extension_scoring_versions')
        details.append(summary)
        paragraph = old.new_tag('p')
        paragraph.string = note
        details.append(paragraph)
        container.append(details)
    # Only the population summary owns these counts; never rewrite evidence,
    # prices, dates, elapsed times or identifiers elsewhere in the document.
    before_methods = len(base_model['providers'])
    after_methods = before_methods + len(added_model['providers'])
    before_results = len(base_model['rows'])
    after_results = before_results + len(added_model['rows'])
    if route == 'reproduce/index.html':
        for paragraph in old.select('p'):
            text = paragraph.get_text()
            match = re.match(r'^(本报告纳入 |This report includes )([\d,]+)( 个逻辑结果。| logical results\.)', text)
            if match and int(match[2].replace(',', '')) == before_results:
                paragraph.string = text[:match.start(2)] + f'{after_results:,}' + text[match.end(2):]
    for summary in old.select('.hero .lead'):
        for node in list(summary.find_all(string=True)):
            text = re.sub(r'\b' + str(before_methods) + r' 种(已测)?方法',
                          lambda match: str(after_methods) + ' 种' + (match[1] or '') + '方法', str(node))
            text = re.sub(r'(?<!\d)' + str(before_results) + r'(?= 个逻辑结果)',
                          str(after_results), text)
            if text != str(node):
                node.replace_with(text)
    _model_fetch_badges(old)
    return str(old)


def _extension_english_views(output, primary):
    """Use the shared localizer; frozen source editions remain immutable."""
    from harness.report_languages import generated_languages, language_metadata_path
    from harness.web_fetch.report_i18n import localize_html, published_report_catalog, release_translations
    from bs4 import BeautifulSoup
    def english_available(root):
        index = root/'extension-base-pages/en/index.html'
        if not index.is_file():
            index = root/'en/index.html'
        exists = index.is_file() and not BeautifulSoup(index.read_text(encoding='utf-8'),
            'html.parser').find(attrs={'data-english-not-generated': True})
        declared = 'en' in generated_languages(root) if language_metadata_path(root).is_file() else exists
        if declared and not exists:
            raise ValueError('Declared English source has no generated homepage')
        return declared
    if not english_available(output):
        return {}
    targets = {}
    for prefix in ('', 'additional/'):
        root = output/prefix
        files = _read(root/'saved-matrix-audit.json')['files']
        has_english = english_available(root)
        for name in files:
            if not name.endswith('.html'):
                continue
            counterpart = 'en/' + name
            targets[prefix + name] = prefix + (counterpart if has_english and counterpart in files else name)
    targets.update({route: 'en/' + route for route in primary})
    history = output/'report-changes.json'
    catalog = published_report_catalog(output, release_translations(_read(history)) if history.is_file() else {})
    return {'en/' + route: localize_html(content, PurePosixPath(route),
                catalog=catalog, route_targets=targets)
            for route, content in primary.items()}


def _extension_views(output, base_model, added_model, overview, note, *, ranked=True, options=None):
    """Return deterministic non-home views; source pages remain hash-bound copies."""
    result = {}
    if not ranked:
        return _extension_english_views(output, {'index.html': (output/'index.html').read_text(encoding='utf-8')})
    for route in _EXTENSION_ROUTES:
        retained = output / 'extension-base-pages' / route
        source = retained if retained.exists() else output / route
        addition = output / 'additional' / route
        if source.is_file() and addition.is_file():
            if route in {'analysis/index.html', 'guide/index.html'}:
                result[route] = source.read_text(encoding='utf-8')
                continue
            result[route] = _extension_page(source.read_text(encoding='utf-8'),
                addition.read_text(encoding='utf-8'), route, base_model, added_model, overview, note)
    from bs4 import BeautifulSoup
    presentation = _shared_presentations(output, options=options)
    added_providers = {p['id'] for p in added_model['providers']}
    for route, key in [('analysis/index.html', 'analysis'), ('guide/index.html', 'guide')]:
        if route not in result:
            continue
        page = BeautifulSoup(result[route], 'html.parser')
        container = page.find('main') or page.body
        container.clear()
        container.append(BeautifulSoup(presentation[key], 'html.parser'))
        for link in page.select('a[href]'):
            match = re.search(r'providers/([^/]+)\.html', link['href'])
            if match and ('/additional/' not in '/' + link['href']):
                if match[1] in added_providers:
                    link['href'] = link['href'][:match.start()] + 'additional/' + link['href'][match.start():]
        _model_fetch_badges(page)
        _apply_presentation_options(page, presentation)
        result[route] = str(page)

    result.update(_extension_english_views(output,
        {'index.html': (output/'index.html').read_text(encoding='utf-8'), **result}))
    return result


def _selected_method_prices(spec_path, spec):
    from harness.web_fetch.report_saved_matrix import _path
    binding = spec['method_prices']
    path = _path(spec_path.parent, binding['path'])
    if _hash(path) != binding['sha256']:
        raise ValueError('Method price binding changed')
    prices = _read(path)
    for quote in prices.values():
        if not isinstance(quote.get('price'), str) or not quote.get('sources') or not quote.get('checked_at'):
            raise ValueError('Method prices require a quote, sources and verification date')
        if quote.get('billing_mode', 'request') not in {'request', 'duration', 'tokens', 'difficulty', 'unpublished'}:
            raise ValueError('Unknown method billing mode')
        for field in ('note', 'billing'):
            if field in quote and (not isinstance(quote[field], dict) or
                    any(not isinstance(quote[field].get(language), str) or not quote[field][language].strip()
                        for language in ('en', 'zh'))):
                raise ValueError('Price notes require English and Chinese text')
    return prices


def build_published_extension(spec_path, output):
    """Extend a frozen publication while retaining each scoring edition verbatim."""
    from harness.web_fetch.report_saved_matrix import _path, _write
    spec = _read(spec_path)
    base_root = _path(spec_path.parent, spec['published_base']['root'])
    added_root = _path(spec_path.parent, spec['additional_report']['root'])
    base = _frozen_report(base_root, spec['published_base']['audit'])
    added = _frozen_report(added_root, spec['additional_report']['audit'])
    if {p['id'] for p in base['providers']} & {p['id'] for p in added['providers']}:
        raise ValueError('Report extension has duplicate providers')
    population = None
    for model in (base, added):
        for provider in model['providers']:
            rows = [r for r in model['rows'] if r['provider'] == provider['id']]
            urls = Counter((r['url'], r.get('name', '')) for r in rows)
            if not rows or (population is not None and urls != population):
                raise ValueError('Report extension task URL populations differ')
            population = urls
    overview_path = _path(spec_path.parent, spec['method_overview']['path'])
    if _hash(overview_path) != spec['method_overview']['sha256']:
        raise ValueError('Method configuration and pricing binding changed')
    overview = _read(overview_path)
    if {p['id'] for p in overview} != {p['id'] for p in added['providers']}:
        raise ValueError('Method overview must cover every added provider')
    shutil.copytree(base_root, output)
    shutil.copytree(added_root, output / 'additional')
    shutil.copyfile(base_root / 'index.html', output / 'extension-base-home.txt')
    if 'method_prices' in spec:
        _write(output/'extension-prices.json', _selected_method_prices(spec_path, spec))
    ranked = spec.get('presentation') == 'ranked'
    (output / 'index.html').write_text(_extended_home(
        (base_root / 'index.html').read_text(encoding='utf-8'), (added_root / 'index.html').read_text(encoding='utf-8'),
        base, added, overview, spec['comparison_note'], ranked=ranked, presentation=_shared_presentations(output, options=spec.get('presentation_options')) if ranked else None), encoding='utf-8')
    pages = _extension_views(output, base, added, overview, spec['comparison_note'], ranked=ranked,
                             options=spec.get('presentation_options'))
    for route, content in pages.items():
        retained = output / 'extension-base-pages' / route
        if (output/route).is_file():
            retained.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(output / route, retained)
        (output/route).parent.mkdir(parents=True, exist_ok=True)
        (output / route).write_text(content, encoding='utf-8')
    _write(output / 'extension-methods.json', overview)
    _write(output / 'saved-extension.json', {
        'schema_version': 1, 'spec_sha256': _hash(spec_path),
        'base_audit_sha256': _hash(base_root / 'saved-matrix-audit.json'),
        'additional_audit_sha256': _hash(added_root / 'saved-matrix-audit.json'),
        'comparison_note': spec['comparison_note'], 'provider_calls_added': 0,
        'presentation': spec.get('presentation', 'audit'), 'presentation_pages': list(pages),
        'presentation_options': spec.get('presentation_options', {}),
        'providers': base['providers'] + added['providers'],
        'files': {p.relative_to(output).as_posix(): _hash(p) for p in output.rglob('*') if p.is_file()}})
    check_published_extension(output)
    return output / 'index.html'


def check_published_extension(output):
    from bs4 import BeautifulSoup
    proof = _read(output / 'saved-extension.json')
    inventory = list(output.rglob('*'))
    if output.is_symlink() or any(p.is_symlink() for p in inventory):
        raise ValueError('Published extensions reject symlinks')
    actual = {p.relative_to(output).as_posix() for p in inventory if p.is_file()}
    if actual != set(proof['files']) | {'saved-extension.json'}:
        raise ValueError('Published extension inventory changed')
    for name, digest in proof['files'].items():
        if _hash(output / name) != digest:
            raise ValueError('Published extension bytes changed: ' + name)
    baseline = _read(output / 'saved-matrix-audit.json')
    if (_hash(output / 'saved-matrix-audit.json') != proof['base_audit_sha256']
            or _hash(output / 'additional/saved-matrix-audit.json') != proof['additional_audit_sha256']
            or _hash(output / 'extension-base-home.txt') != baseline['files']['index.html']):
        raise ValueError('Published extension source binding changed')
    for name, digest in baseline['files'].items():
        retained = ('extension-base-home.txt' if name == 'index.html' else
                    'extension-base-pages/' + name if name in proof.get('presentation_pages', []) else name)
        if proof['files'].get(retained) != digest:
            raise ValueError('Published extension changed original evidence: ' + name)
    additional = _read(output / 'additional/saved-matrix-audit.json')
    for name, digest in additional['files'].items():
        if proof['files'].get('additional/' + name) != digest:
            import hashlib
            path = output/'additional'/name
            if (not name.endswith('.html') or hashlib.sha256(_restore_extension_evidence(
                    path.read_text(encoding='utf-8')).encode()).hexdigest() != digest):
                raise ValueError('Published extension changed added evidence: ' + name)
    expected = _extended_home((output / 'extension-base-home.txt').read_text(encoding='utf-8'),
        (output / 'additional/index.html').read_text(encoding='utf-8'), _read(output / 'matrix.json'),
        _read(output / 'additional/matrix.json'), _read(output / 'extension-methods.json'),
        proof['comparison_note'], ranked=proof.get('presentation') == 'ranked',
        presentation=_shared_presentations(output, options=proof.get('presentation_options')) if proof.get('presentation') == 'ranked' else None)
    if (output / 'index.html').read_text(encoding='utf-8') != expected:
        raise ValueError('Published extension comparison differs from source metrics')
    views = _extension_views(output, _read(output / 'matrix.json'),
        _read(output / 'additional/matrix.json'), _read(output / 'extension-methods.json'),
        proof['comparison_note'], ranked=proof.get('presentation') == 'ranked',
        options=proof.get('presentation_options'))
    if set(views) != set(proof.get('presentation_pages', [])):
        raise ValueError('Published extension omitted comparison pages')
    for route, content in views.items():
        if (output / route).read_text(encoding='utf-8') != content:
            raise ValueError('Published comparison page differs from its frozen sources: ' + route)
    for route in ('analysis/index.html', 'en/analysis/index.html'):
        if route in views:
            analysis = BeautifulSoup(views[route], 'html.parser')
            provider_count = len(proof['providers'])
            for selector in ('#compare-a option', '[data-compare-method]'):
                if len(analysis.select(selector)) != provider_count:
                    raise ValueError('Unified method comparison omitted selectable methods')
            expected_rows = sum(not _uncalled_without_result(row)
                for name in ('matrix.json', 'additional/matrix.json')
                for row in _read(output / name)['rows'])
            if len(analysis.select('#filtered-table tbody tr')) != expected_rows:
                raise ValueError('Unified result inventory omitted saved results')
    if proof.get('presentation') == 'ranked':
        from harness.web_fetch.report_check import check_token_usage_presentation
        records = _joined_presentation(output, ctx=RenderContext())[1]
        check_token_usage_presentation((output/'index.html').read_text(encoding="utf-8"), records)
    home = BeautifulSoup((output / 'index.html').read_text(encoding='utf-8'), 'html.parser')
    count = len(proof['providers'])
    homes = [home]
    if 'en/index.html' in views:
        homes.append(BeautifulSoup(views['en/index.html'], 'html.parser'))
    for page in homes:
        _check_method_presentation(page)
        for table in page.select('table[id^="ranking-"]'):
            if len(table.tbody.find_all('tr', recursive=False)) != count or table.get('data-row-index') != 'false':
                raise ValueError('Published extension comparison population differs')
        if len(page.select('[data-added-method]')) != len(_read(output / 'extension-methods.json')):
            raise ValueError('Published extension omitted method configurations')
    from urllib.parse import urljoin, urlsplit, unquote
    for route in ['index.html', *proof.get('presentation_pages', [])]:
        page = home if route == 'index.html' else BeautifulSoup((output / route).read_text(encoding='utf-8'), 'html.parser')
        for link in page.select('a[href]'):
            url = urlsplit(urljoin('https://extension.invalid/' + route, link['href']))
            if url.netloc == 'extension.invalid' and url.path != '/':
                if not contained_path(output, unquote(url.path.lstrip('/')), reject_symlinks=True).is_file():
                    raise ValueError('Published extension has a broken page link: ' + route + ': ' + link['href'])
    return {'valid': True, 'files_verified': len(proof['files']), 'providers': count, 'provider_calls_added': 0}


def refresh_published_extension(output, *, spec_path=None):
    """Validate a complete replacement before installing it; restore on failure."""
    import os
    import tempfile
    from harness.safety import evidence_tree_identity, unlinked_path
    output = unlinked_path(output)
    before = evidence_tree_identity(output)
    with tempfile.TemporaryDirectory(prefix='.' + output.name + '-refresh-', dir=output.parent) as work:
        staging = Path(work)/'report'
        # All changes below use atomic replacement; unchanged evidence can share
        # inodes instead of copying potentially large immutable provider files.
        shutil.copytree(output, staging, copy_function=os.link)
        result = _refresh_published_extension(staging, spec_path=spec_path)
        if evidence_tree_identity(output) != before:
            raise ValueError('Published extension changed during refresh')
        previous = output.parent/(Path(work).name + '-previous')
        output.rename(previous)
        try:
            staging.rename(output)
        except BaseException:
            try:
                previous.rename(output)
            except OSError as error:
                raise RuntimeError('Refresh rollback failed; prior report retained at ' + str(previous)) from error
            raise
        shutil.rmtree(previous)
    return result


def _refresh_published_extension(output, *, spec_path=None):
    """Rebuild the home view from the same hash-bound, immutable source trees."""
    from harness.reporting.publication import atomic_write
    from harness.record_io import json_bytes
    import hashlib
    proof = _read(output / 'saved-extension.json')
    overview = _read(output / 'extension-methods.json')
    prices = _read(output/'extension-prices.json') if (output/'extension-prices.json').is_file() else {}
    if spec_path is not None:
        spec = _read(spec_path)
        if (spec['published_base']['audit']['sha256'] != proof['base_audit_sha256']
                or spec['additional_report']['audit']['sha256'] != proof['additional_audit_sha256']):
            raise ValueError('Refresh cannot replace frozen report sources')
        from harness.web_fetch.report_saved_matrix import _path
        path = _path(spec_path.parent, spec['method_overview']['path'])
        if _hash(path) != spec['method_overview']['sha256']:
            raise ValueError('Refresh method overview binding changed')
        overview = _read(path)
        if {p['id'] for p in overview} != {p['id'] for p in _read(output / 'extension-methods.json')}:
            raise ValueError('Refresh cannot replace methods')
        if 'method_prices' in spec:
            prices = _selected_method_prices(spec_path, spec)
    ranked = (spec.get('presentation') if spec_path is not None else proof.get('presentation')) == 'ranked'
    note = spec['comparison_note'] if spec_path is not None else proof['comparison_note']
    options = spec.get('presentation_options', {}) if spec_path is not None else proof.get('presentation_options', {})
    presentation = _shared_presentations(output, options=options) if ranked else None
    if presentation is not None:
        presentation['method_prices'] = prices
    home = _extended_home((output / 'extension-base-home.txt').read_text(encoding='utf-8'),
        (output / 'additional/index.html').read_text(encoding='utf-8'), _read(output / 'matrix.json'),
        _read(output / 'additional/matrix.json'), overview,
        note, ranked=ranked, presentation=presentation)
    for name, digest in proof['files'].items():
        actual = _hash(contained_path(output, name, reject_symlinks=True))
        if actual != digest and not (name == 'index.html' and actual == hashlib.sha256(home.encode()).hexdigest()):
            raise ValueError('Cannot refresh changed extension evidence: ' + name)
    baseline = _read(output / 'saved-matrix-audit.json')
    if _hash(output / 'extension-base-home.txt') != baseline['files']['index.html']:
        raise ValueError('Cannot refresh changed base home')
    atomic_write(output / 'index.html', home.encode())
    if prices or (output/'extension-prices.json').is_file():
        atomic_write(output/'extension-prices.json', json_bytes(prices))
        proof['files']['extension-prices.json'] = _hash(output/'extension-prices.json')
    pages = _extension_views(output, _read(output / 'matrix.json'),
        _read(output / 'additional/matrix.json'), overview, note, ranked=ranked, options=options)
    for route, content in pages.items():
        retained = output / 'extension-base-pages' / route
        if route in baseline['files'] and not retained.exists():
            retained.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(output / route, retained)
        atomic_write(output / route, content.encode())
        proof['files'][route] = _hash(output / route)
        if retained.is_file():
            proof['files']['extension-base-pages/' + route] = _hash(retained)
    for route in set(proof.get('presentation_pages', [])) - set(pages):
        if route in baseline['files']:
            retained = output/'extension-base-pages'/route
            atomic_write(output/route, retained.read_bytes())
            proof['files'][route] = _hash(output/route)
        else:
            (output/route).unlink()
            proof['files'].pop(route)
    proof['presentation_pages'] = list(pages)
    proof['presentation'] = 'ranked' if ranked else 'audit'
    proof['comparison_note'] = note
    proof['presentation_options'] = options
    if spec_path is not None:
        atomic_write(output / 'extension-methods.json', json_bytes(overview))
        proof['files']['extension-methods.json'] = _hash(output / 'extension-methods.json')
        proof['spec_sha256'] = _hash(spec_path)
    proof['files']['index.html'] = _hash(output / 'index.html')
    atomic_write(output / 'saved-extension.json', json_bytes(proof))
    return check_published_extension(output)


def _read(path):
    return json.loads(path.read_bytes())


def _project(value, paths):
    if isinstance(value, dict):
        return {k: _project(v, paths) for k, v in value.items()}
    if isinstance(value, list):
        return [_project(v, paths) for v in value]
    return paths.get(value, value) if isinstance(value, str) else value


def _public_spec(spec):
    result = {k: deepcopy(spec[k]) for k in ('title', 'limitations', 'presentation', 'combined_ranking', 'scope_notes', 'ranking', 'report_families', 'retain_source_reviews', 'frozen_sources', 'retain_source_task_contracts') if k in spec}
    if spec.get('native_policy_registry'):
        result['native_policy_registry'] = True
    return result


def _composition_source(root, binding, mode):
    if mode in (None, 'frozen_report'):
        model = _frozen_report(root, binding)
        if mode is None and not model.get('public_evidence_views') and model.get('presentation') != 'final':
            from harness.web_fetch.report_saved_matrix import check_saved_matrix
            check_saved_matrix(root)
        return model
    if mode != 'verified':
        raise ValueError('Unknown saved report source mode')
    from harness.web_fetch.report_saved_matrix import check_saved_matrix
    check_saved_matrix(root)
    return _read(root/'matrix.json')


def composition_model(output, spec, snapshots):
    from harness.web_fetch.report_saved_matrix import _case_identity, _totals
    providers, rows, cases, suites, families = [], [], {}, None, None
    execution_settings = []
    method_registry = {}
    expected_population = None
    for snapshot in snapshots:
        if snapshot['path'] != 'evidence/saved-reports/' + safe_identifier(snapshot['id']):
            raise ValueError('Invalid saved composition snapshot path')
        root = contained_path(output, snapshot['path'], reject_symlinks=True)
        if _hash(root / 'saved-matrix-audit.json') != snapshot['sha256']:
            raise ValueError('Saved composition source audit changed')
        model = _composition_source(root, snapshot, 'frozen_report' if spec.get('frozen_sources') else snapshot.get('source_mode'))
        audit = _read(root / 'saved-matrix-audit.json')
        if 'providers' in snapshot:
            selected = snapshot['providers']
            available = {p['id'] for p in model['providers']}
            if (not isinstance(selected, list) or not selected
                    or any(not isinstance(p, str) for p in selected)
                    or len(selected) != len(set(selected)) or not set(selected) <= available):
                raise ValueError('Invalid saved report provider selection')
            model['providers'] = [p for p in model['providers'] if p['id'] in selected]
            model['rows'] = [r for r in model['rows'] if r['provider'] in selected]
        if suites is None:
            suites, families = model['suites'], model.get('report_families')
        if (spec.get('report_families') and {s['id'] for s in suites} != {s['id'] for s in model['suites']}
                or not spec.get('report_families') and (suites != model['suites'] or families != model.get('report_families'))):
            raise ValueError('Saved comparisons have different task groups')
        if {p['id'] for p in providers} & {p['id'] for p in model['providers']}:
            raise ValueError('Saved comparisons have duplicate methods')
        providers.extend(model['providers'])
        paths = {name: snapshot['path'] + '/' + name for name in audit['files']}
        retained = {provider['id'] for provider in model['providers']}
        method_registry.update({name: deepcopy(value) for name, value in model.get('method_registry', {}).items()
                                if name in retained})
        execution_settings.extend(_project([group for group in model.get('execution_settings', [])
                                            if group['provider'] in retained], paths))
        population = set()
        for row in model['rows']:
            key = row['suite'], row['case_id']
            case = _case_identity(_read(root / row['case_path']))
            if key in cases and cases[key] != case:
                same_identity = (cases[key].url, cases[key].name, cases[key].task_kind) == (case.url, case.name, case.task_kind)
                if not spec.get('retain_source_task_contracts') or not same_identity:
                    raise ValueError('Saved comparisons have different frozen tasks')
            cases.setdefault(key, case)
            population.add(key)
        if expected_population is not None and population != expected_population:
            raise ValueError('Saved comparisons have different case populations')
        expected_population = population
        projected = _project(model['rows'], paths)
        if snapshot.get('retain_public_evidence_views') and model.get('public_evidence_views'):
            for row in projected:
                row['public_evidence_views'] = True
        if spec.get('frozen_sources'):
            for row in projected:
                if 'score_revision' in row:
                    row['source_score_revision'] = row.pop('score_revision')
        rows.extend(projected)
    if not rows:
        raise ValueError('Saved composition requires reports')
    result = dict(title=spec['title'], providers=providers, suites=suites, rows=rows,
                  totals=_totals(rows), limitations=spec.get('limitations', []),
                  presentation=spec.get('presentation', 'audit'),
                  combined_ranking=spec.get('combined_ranking', True),
                  source_bindings=[{'name': s['id'], 'sha256': s['sha256']} for s in snapshots],
                  scores_changed=any(row.get('score_revision') or row.get('source_score_revision') for row in rows))
    result['execution_settings'] = execution_settings
    if method_registry:
        result['method_registry'] = method_registry
    if 'report_families' in spec or families is not None:
        result['report_families'] = spec.get('report_families', families)
    for key in ('scope_notes', 'ranking'):
        if key in spec:
            result[key] = spec[key]
    if spec.get('scope_notes', 'report') not in {'report', 'external'}:
        raise ValueError('Unknown saved composition scope note policy')
    if spec.get('ranking', 'diagnostic') not in {'diagnostic', 'saved_task_pass_rate'}:
        raise ValueError('Unknown saved composition ranking policy')
    if spec.get('ranking') == 'saved_task_pass_rate':
        result['descriptive_comparison'] = True
    if spec.get('native_policy_registry'):
        result['native_policy_registry'] = {'path': 'native-policy-registry.json',
                                           'sha256': _hash(output / 'native-policy-registry.json')}
    if spec.get('retain_source_reviews'):
        result['source_review_pages'] = [
            {'path': snapshot['path'] + '/review/index.html',
             'providers': _read(output/snapshot['path']/'matrix.json')['providers']}
            for snapshot in snapshots]
    if spec.get('retain_source_task_contracts'):
        result['retain_source_task_contracts'] = True
    if spec.get('frozen_sources'):
        result['frozen_source_prefixes'] = [snapshot['path'] for snapshot in snapshots]
    return result


def render_source_reviews(output, model):
    """Retain frozen review scopes beneath the composition's own navigation."""
    from bs4 import BeautifulSoup
    from urllib.parse import urljoin, urlsplit, urlunsplit
    sources = model.get('source_review_pages')
    if not sources:
        return
    path = output/'review/index.html'
    page = BeautifulSoup(path.read_text(encoding='utf-8'), 'html.parser')
    main = page.find('main')
    for child in list(main.children):
        if not isinstance(child, str) and (child.name == 'h1' or child.find('h1')):
            continue
        child.extract()
    for index, source in enumerate(sources):
        original = BeautifulSoup((output/source['path']).read_text(encoding='utf-8'), 'html.parser')
        content = original.find('main')
        _namespace_review_ids(content, f'source-review-{index}-')
        for node in content.select('a[href]'):
            href = node['href']
            if not href.startswith('#') and not urlsplit(href).scheme and not urlsplit(href).netloc:
                target = urlsplit(urljoin('https://report.invalid/' + source['path'], href))
                node['href'] = urlunsplit(('', '', '../' + target.path.lstrip('/'), target.query, target.fragment))
        section = page.new_tag('section', attrs={'data-source-review': source['path']})
        heading = page.new_tag('h2')
        heading.string = ', '.join(p.get('label', p['id']) for p in source['providers'])
        section.append(heading)
        for title in content.find_all('h1'):
            title.decompose()
        for child in list(content.children):
            section.append(child)
        main.append(section)
    path.write_text(str(page), encoding='utf-8')


def build_composition(spec_path, output):
    from harness.web_fetch.report_saved_matrix import generate_saved_matrix
    from harness.web_fetch.report_saved_matrix import _path, _write, check_saved_matrix
    spec = _read(spec_path)
    if spec.get('schema_version') != 1 or not isinstance(spec.get('saved_reports'), list):
        raise ValueError('Unsupported saved composition specification')
    if 'retain_source_reviews' in spec and type(spec['retain_source_reviews']) is not bool:
        raise ValueError('Source review retention must be explicitly enabled or disabled')
    if 'frozen_sources' in spec and type(spec['frozen_sources']) is not bool:
        raise ValueError('Frozen source selection must be explicitly enabled or disabled')
    if spec.get('frozen_sources') and spec.get('presentation', 'audit') != 'audit':
        raise ValueError('Frozen source composition retains historical scores without final certification')
    if 'retain_source_task_contracts' in spec and type(spec['retain_source_task_contracts']) is not bool:
        raise ValueError('Source task retention must be explicitly enabled or disabled')
    if spec.get('retain_source_task_contracts') and not spec.get('frozen_sources'):
        raise ValueError('Historical task contracts require frozen source imports')
    snapshots, identifiers = [], set()
    output.mkdir()
    for item in spec['saved_reports']:
        if item.get('role', 'main') != 'main':
            raise ValueError('Saved composition supports main methods only')
        identifier = safe_identifier(item['id'])
        if identifier in identifiers:
            raise ValueError('Duplicate saved report identifier')
        identifiers.add(identifier)
        root = _path(spec_path.parent, item['root'])
        audit_path = root / 'saved-matrix-audit.json'
        if _hash(audit_path) != item['audit']['sha256']:
            raise ValueError('Saved report audit differs from binding')
        mode = 'frozen_report' if spec.get('frozen_sources') else item.get('source_mode')
        model = _composition_source(root, item['audit'], mode)
        relative = 'evidence/saved-reports/' + identifier
        shutil.copytree(root, output / relative)
        snapshot = {'id': identifier, 'path': relative, 'sha256': _hash(audit_path)}
        if mode is not None:
            snapshot['source_mode'] = mode
        if 'retain_public_evidence_views' in item:
            if type(item['retain_public_evidence_views']) is not bool:
                raise ValueError('Public evidence retention must be explicitly enabled or disabled')
            snapshot['retain_public_evidence_views'] = item['retain_public_evidence_views']
        if 'providers' in item:
            snapshot['providers'] = item['providers']
        if model.get('public_evidence_views') and 'retain_public_evidence_views' not in snapshot:
            snapshot['retain_public_evidence_views'] = True
        snapshots.append(snapshot)
        # Revision receipts use report-root review attachment links. Preserve
        # those exact bytes, rejecting ambiguous collisions across sources.
        receipt_paths = ({row['score_revision']['receipt_path'] for row in model['rows']
                          if row.get('score_revision')} if not spec.get('frozen_sources') else set())
        for receipt_path in sorted(receipt_paths):
            receipt = _read(root / receipt_path)
            for name in receipt.get('review_files', {}).values():
                target = output / name
                if target.exists() and target.read_bytes() != (root / name).read_bytes():
                    raise ValueError('Conflicting saved review attachments')
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(root / name, target)
    registry = spec.get('native_policy_registry')
    if registry:
        source = _path(spec_path.parent, registry['path'])
        if _hash(source) != registry['sha256']:
            raise ValueError('Native policy registry changed')
        shutil.copyfile(source, output / 'native-policy-registry.json')
    model = composition_model(output, spec, snapshots)
    _write(output / 'matrix.json', model)
    _write(output / 'saved-composition.json', {'spec': _public_spec(spec), 'snapshots': snapshots})
    entry = generate_saved_matrix(output, model)
    files = {p.relative_to(output).as_posix(): _hash(p) for p in output.rglob('*') if p.is_file()}
    _write(output / 'saved-matrix-audit.json', dict(schema_version=1, spec_sha256=_hash(spec_path),
        sources=model['source_bindings'], files=files, totals=model['totals'],
        provider_calls_added=0, scores_changed=model['scores_changed']))
    check_saved_matrix(output)
    return entry


def check_composition(output, spec_path=None):
    stored = _read(output / 'saved-composition.json')
    if spec_path is not None and _public_spec(_read(Path(spec_path))) != stored['spec']:
        raise ValueError('Saved composition specification changed')
    if composition_model(output, stored['spec'], stored['snapshots']) != _read(output / 'matrix.json'):
        raise ValueError('Saved composition differs from its immutable source reports')
