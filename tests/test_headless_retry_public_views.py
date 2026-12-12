"""Historical retry views use their own observed response, never the final one."""

import hashlib
import json

import pytest

from harness.web_fetch.report_saved_matrix import _headless_retry_scoring_record


def fixture(tmp_path):
    def save(name, value):
        raw = value if isinstance(value, bytes) else json.dumps(value).encode()
        path = tmp_path / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
        return {"path": name, "sha256": hashlib.sha256(raw).hexdigest()}

    answer = save("artifacts/answer.txt", b"wrong body")
    native = save(
        "artifacts/answer.bin",
        {"content": "wrong body", "url": "https://example.org/", "title": "Native title"},
    )
    log = save(
        "call-logs/call.json",
        {
            "identity": {"provider": "browser", "case_id": "case"},
            "request": {"route": "headless_markdown"},
            "response": {"status_code": 200, "final_url": "https://example.org/"},
            "output": {"sha256": answer["sha256"]},
            "timing": {"elapsed_ms": 10, "deadline_overrun": False, "deadline_budget_ms": 45000},
        },
    )
    call = {
        "ok": True,
        "status_code": 200,
        "elapsed_ms": 10,
        "artifact_path": answer["path"],
        "content_sha256": answer["sha256"],
        "artifact_sha256": {native["path"]: native["sha256"]},
        "call_log": log,
        "task_pass": False,
    }
    record = {
        "provider": "browser",
        "case_id": "case",
        "title": "Unrelated final title",
        "final_url": "https://other.example/",
    }
    case = {"id": "case", "url": "https://example.org/", "expected_any": ["expected body"]}
    return record, call, case


def test_native_retry_context_is_bound_to_its_own_response(tmp_path):
    record, call, case = fixture(tmp_path)
    actual = _headless_retry_scoring_record(tmp_path, record, call, case)
    assert actual["title"] == "Native title"
    assert actual["final_url"] == case["url"]
    assert actual["metrics"]["content_pass"] is False


@pytest.mark.parametrize(
    "defect", ["native_bytes", "answer_hash", "wrong_verdict", "missing_log", "wrong_case"]
)
def test_invalid_retry_context_is_rejected(tmp_path, defect):
    record, call, case = fixture(tmp_path)
    if defect == "native_bytes":
        (tmp_path / "artifacts/answer.bin").write_text("{}")
    elif defect == "answer_hash":
        call["content_sha256"] = "0" * 64
    elif defect == "wrong_verdict":
        call["task_pass"] = True
    elif defect == "missing_log":
        call.pop("call_log")
    else:
        record["case_id"] = "other"
    with pytest.raises(ValueError):
        _headless_retry_scoring_record(tmp_path, record, call, case)


@pytest.mark.parametrize("defect", [None, "missing_diagnostic", "changed_log"])
def test_native_cli_retry_replays_bytes_with_its_frozen_policy(tmp_path, defect):
    from harness.web_fetch.native_projection import (
        native_projection_policy,
        native_projection_source,
    )
    from harness.web_fetch.report_saved_matrix import _native_retry_scoring_record
    from lexbench_webfetch.scoring import SCORING_SOURCE_SHA256

    record, call, case = fixture(tmp_path)
    record.update(
        provider_type="moli_webfetch", metrics={"scoring_source_sha256": SCORING_SOURCE_SHA256}
    )
    policy = native_projection_policy("moli_webfetch")
    path = tmp_path / policy["source_path"]
    path.parent.mkdir(parents=True)
    path.write_bytes(native_projection_source("moli_webfetch"))
    native = tmp_path / "artifacts/answer.bin"
    native.write_bytes((tmp_path / "artifacts/answer.txt").read_bytes())
    call["artifact_sha256"]["artifacts/answer.bin"] = hashlib.sha256(
        native.read_bytes()
    ).hexdigest()
    log_path = tmp_path / call["call_log"]["path"]
    log = json.loads(log_path.read_text())
    log["response"].update(final_url=None, status_code=None)
    log_path.write_text(json.dumps(log))
    call.update(
        status_code=None,
        call_log={**call["call_log"], "sha256": hashlib.sha256(log_path.read_bytes()).hexdigest()},
    )
    stderr = tmp_path / "private_artifacts/call.stderr.log"
    stderr.parent.mkdir()
    stderr.write_bytes(b"INFO native process completed\n")
    call["private_artifacts"] = [
        {
            "path": stderr.relative_to(tmp_path).as_posix(),
            "sha256": hashlib.sha256(stderr.read_bytes()).hexdigest(),
        }
    ]
    call["native_route_receipt"] = {
        "answer_selection_policy": policy,
        "protocol_errors": [],
        "requests": [{"signature": {"interface": "ordinary_markdown"}}],
    }
    if defect == "missing_diagnostic":
        call["private_artifacts"] = []
    elif defect == "changed_log":
        log_path.write_text("{}")
    if defect:
        with pytest.raises(ValueError):
            _native_retry_scoring_record(tmp_path, record, call, case)
    else:
        actual = _native_retry_scoring_record(tmp_path, record, call, case)
        assert actual["title"] is None
        assert actual["final_url"] is None
        assert actual["metrics"]["content_sha256"] == call["content_sha256"]


@pytest.mark.parametrize("captured", [True, False])
def test_literal_headless_stdout_requires_its_capture_receipt(tmp_path, captured):
    record, call, case = fixture(tmp_path)
    call["artifact_sha256"] = {}
    path = tmp_path / call["call_log"]["path"]
    log = json.loads(path.read_text())
    log["capture"] = {"process_stdout": "bound_as_output" if captured else "not_retained"}
    path.write_text(json.dumps(log))
    call["call_log"]["sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
    if captured:
        assert _headless_retry_scoring_record(tmp_path, record, call, case)["title"] is None
    else:
        with pytest.raises(ValueError):
            _headless_retry_scoring_record(tmp_path, record, call, case)


def test_headless_retry_rejects_unknown_language_that_can_change_acceptance(tmp_path):
    record, call, case = fixture(tmp_path)
    case.update(
        expected_any=["wrong body"],
        expected_document_language="en",
        expected_final_url=case["url"],
        page_identity_required=True,
    )
    with pytest.raises(ValueError):
        _headless_retry_scoring_record(tmp_path, record, call, case)


def test_saved_registry_reaches_account_page_and_remains_source_bound(tmp_path):
    from harness.web_fetch.report_saved_matrix import check_saved_matrix
    from tests.test_saved_matrix_evidence import build, write
    from tests.test_saved_matrix_evidence import fixture as source_fixture

    spec, _, _, _ = source_fixture(tmp_path)
    spec["method_registry"] = {
        "method": {
            "report_access": {
                "type": "local",
                "account": "Local fixture requires no hosted account.",
                "configuration": "Synthetic local configuration.",
                "links": [],
                "env_vars": [],
            }
        }
    }
    root = build(tmp_path, spec).parent
    assert "Local fixture requires no hosted account." in (root / "accounts/index.html").read_text()
    dataset = json.loads((root / "dataset.json").read_text())
    assert dataset["comparison"]["method_registry"] == spec["method_registry"]
    model = json.loads((root / "matrix.json").read_text())
    model["method_registry"]["method"]["report_access"]["account"] = "Altered account requirement"
    audit = json.loads((root / "saved-matrix-audit.json").read_text())
    audit["files"]["matrix.json"] = write(root / "matrix.json", model)["sha256"]
    write(root / "saved-matrix-audit.json", audit)
    with pytest.raises(ValueError, match="Method registry differs"):
        check_saved_matrix(root, spec_path=tmp_path / "spec.json")


@pytest.mark.parametrize("same_call", [True, False])
def test_final_retry_inventory_uses_only_the_same_bound_physical_call(tmp_path, same_call):
    from harness.web_fetch.report_saved_matrix import _record_public_views
    from lexbench_webfetch.scoring import score_attempt
    from tests.test_saved_matrix_evidence import fixture as source_fixture
    from tests.test_saved_matrix_evidence import write

    _, source, record, _ = source_fixture(tmp_path)
    case = json.loads((source / "dataset.json").read_text())["cases"][0]
    answer = b"meta-csrf-token: synthetic-csrf-value\nanswer"
    (source / record["artifact_path"]).write_bytes(answer)
    record["metrics"] = score_attempt(case, answer, ok=True)
    log = {
        "schema_version": 1,
        "identity": {},
        "request": {},
        "response": {},
        "process": {},
        "error": {"stack": []},
        "events": [],
        "capture": {},
        "output": {"sha256": record["metrics"]["content_sha256"]},
        "timing": {"elapsed_ms": record["elapsed_ms"]},
    }

    def bound(name):
        value = write(source / name, log)
        return {**value, "path": name, "bytes": (source / name).stat().st_size}

    current = bound("call-logs/current.json")
    record["provider_metadata"]["call_log"] = current
    call = {key: record.get(key) for key in ("artifact_path", "elapsed_ms", "ok", "status_code")}
    call.update(
        content_sha256=record["metrics"]["content_sha256"],
        task_pass=True,
        call_log=current if same_call else bound("call-logs/other.json"),
    )
    record["provider_metadata"]["retry"] = {"attempts": [call]}
    if same_call:
        assert _record_public_views(source, record, case)
    else:
        with pytest.raises(ValueError, match="original scoring inputs"):
            _record_public_views(source, record, case)


def test_composition_preserves_each_selected_method_access_registry(tmp_path):
    from harness.web_fetch.report_saved_matrix import build_saved_matrix, check_saved_matrix
    from tests.test_saved_matrix_evidence import build, write
    from tests.test_saved_matrix_evidence import fixture as source_fixture

    entries = []
    for index in range(2):
        folder = tmp_path / str(index)
        spec, source, record, _ = source_fixture(folder)
        provider = "method-" + str(index)
        spec["providers"] = [{"id": provider, "label": provider}]
        record["provider"] = provider
        record["attempt_id"] = "run-" + str(index)
        spec["sources"][0]["results"] = write(source / "results.jsonl", record)
        spec["method_registry"] = {
            provider: {
                "report_access": {
                    "type": "local",
                    "account": "Local account rule " + str(index),
                    "configuration": "Recorded local route",
                    "links": [],
                    "env_vars": [],
                }
            }
        }
        root = build(folder, spec).parent
        audit = root / "saved-matrix-audit.json"
        entries.append(
            {
                "id": "source-" + str(index),
                "root": str(root),
                "audit": {
                    "path": str(audit),
                    "sha256": hashlib.sha256(audit.read_bytes()).hexdigest(),
                },
            }
        )
    spec_path = tmp_path / "composition.json"
    write(
        spec_path,
        {"schema_version": 1, "title": "Combined local methods", "saved_reports": entries},
    )
    root = build_saved_matrix(spec_path, tmp_path / "combined").parent
    assert check_saved_matrix(root, spec_path=spec_path)["valid"]
    account = (root / "accounts/index.html").read_text()
    assert "Local account rule 0" in account and "Local account rule 1" in account


def test_missing_native_envelope_cannot_borrow_final_call_context(tmp_path):
    record, call, case = fixture(tmp_path)
    call["artifact_sha256"] = {}
    record["provider_metadata"] = {"native_metadata": {"format": "native_json"}}
    path = tmp_path / call["call_log"]["path"]
    log = json.loads(path.read_text())
    log["capture"] = {"process_stdout": "bound_as_output"}
    path.write_text(json.dumps(log))
    call["call_log"]["sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
    with pytest.raises(ValueError):
        _headless_retry_scoring_record(tmp_path, record, call, case)
