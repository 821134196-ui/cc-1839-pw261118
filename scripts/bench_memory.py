#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Memory gate for the UnitCert dual-version service.

Runs `unitcert verify` over the deterministic 100,000-record workload with BOTH
dictionary editions loaded (the default `data/` set contains units-v1.json and
units-v2.json, and the run summary asserts `both_versions_resident: true`).

Peak RSS is measured directly for the Lean process via `os.wait4`
(`rusage.ru_maxrss`, KiB on Linux) — not via Python's own footprint and not via
a shell pipeline.  The gate is strict: peak must be below 96 MiB (98304 KiB).

    python3 -I scripts/bench_memory.py [--n 100000] [--threshold-mib 96]

Exit 0 iff the line count, summary and RSS gate all pass.
"""

import argparse
import json
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BIN = Path(os.environ.get("UNITCERT_BIN", str(ROOT / ".lake" / "build" / "bin" / "unitcert")))
DATA = ROOT / "data"
BENCH_DIR = DATA / "bench"


def wait4_peak(cmd, stdout_path, stderr_path):
    """Spawn cmd with stdout->stdout_path (if given) and stderr->stderr_path,
    reap it with wait4, and return (exit_code, peak_rss_kib)."""
    out_f = open(stdout_path, "wb") if stdout_path else subprocess.DEVNULL
    err_f = open(stderr_path, "wb") if stderr_path else None
    try:
        p = subprocess.Popen(cmd, cwd=str(ROOT),
                             stdout=out_f if stdout_path else None,
                             stderr=err_f if err_f else None)
        _pid, status, rusage = os.wait4(p.pid, 0)
        code = os.waitstatus_to_exitcode(status)
        return code, rusage.ru_maxrss
    finally:
        if stdout_path:
            out_f.close()
        if err_f is not None:
            err_f.close()


def read_summary(path):
    if not path or not Path(path).exists():
        return None
    for ln in Path(path).read_text(encoding="utf-8", errors="replace").splitlines():
        try:
            obj = json.loads(ln)
            if isinstance(obj, dict) and "mode" in obj:
                return obj
        except json.JSONDecodeError:
            continue
    return None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=100000)
    ap.add_argument("--threshold-mib", type=float, default=96.0)
    ap.add_argument("--input", default=str(BENCH_DIR / "certs-100k.jsonl"))
    ap.add_argument("--output", default=str(BENCH_DIR / "verified-100k.jsonl"))
    ap.add_argument("--keep-output", action="store_true", default=True)
    args = ap.parse_args()

    threshold_kib = int(args.threshold_mib * 1024)
    in_path = Path(args.input)
    out_path = Path(args.output)
    err_path = BENCH_DIR / "verify-100k.stderr.jsonl"

    # The script opens its own stderr logs under BENCH_DIR before spawning
    # gen-bench (which would otherwise create the directory itself).
    BENCH_DIR.mkdir(parents=True, exist_ok=True)

    if not BIN.exists():
        print(f"ERROR: binary not found: {BIN}; run `lake build` first", file=sys.stderr)
        return 2

    # Generate the workload if the requested file is missing (deterministic).
    if not in_path.exists() or sum(1 for _ in open(in_path, "rb")) != args.n:
        print(f"Generating {args.n} records -> {in_path} ...")
        gen_err = BENCH_DIR / "gen-bench.stderr.log"
        rc, _ = wait4_peak([str(BIN), "gen-bench", "--n", str(args.n),
                            "--out", str(in_path)], None, str(gen_err))
        if rc != 0:
            print(f"ERROR: gen-bench failed with exit {rc}; see {gen_err}", file=sys.stderr)
            return 2

    n_lines = sum(1 for _ in open(in_path, "rb"))
    print(f"Input:  {in_path} ({n_lines} lines, {in_path.stat().st_size} bytes)")
    print(f"Binary: {BIN}")
    print(f"RSS threshold: < {args.threshold_mib:g} MiB ({threshold_kib} KiB), "
          f"measured with both dictionary editions resident")

    if out_path.exists():
        out_path.unlink()

    rc, peak_kib = wait4_peak(
        [str(BIN), "verify", "--dicts", str(DATA),
         "--certs", str(in_path), "--out", str(out_path)],
        None, str(err_path))

    peak_mib = peak_kib / 1024.0
    print(f"Verify exit code: {rc}")
    print(f"Peak RSS (wait4 ru_maxrss): {peak_kib} KiB = {peak_mib:.2f} MiB")

    summary = read_summary(err_path)
    if summary is None:
        print(f"ERROR: no summary JSON on stderr; see {err_path}", file=sys.stderr)
        print(Path(err_path).read_text(errors="replace")[-2000:], file=sys.stderr)
        return 1

    out_lines = sum(1 for _ in open(out_path, "rb")) if out_path.exists() else 0
    print(f"Output lines: {out_lines}")
    print("Summary: " + json.dumps(summary, ensure_ascii=False, sort_keys=True))

    ok = True
    if rc != 0:
        print(f"FAIL: verify exited {rc}")
        ok = False
    if out_lines != args.n:
        print(f"FAIL: expected {args.n} output lines, got {out_lines}")
        ok = False
    if summary.get("lines") != args.n:
        print(f"FAIL: summary lines={summary.get('lines')} != {args.n}")
        ok = False
    if summary.get("valid") != args.n or summary.get("errors") != 0:
        print(f"FAIL: expected all {args.n} valid / 0 errors; "
              f"valid={summary.get('valid')} errors={summary.get('errors')}")
        ok = False
    if summary.get("both_versions_resident") is not True:
        print("FAIL: both_versions_resident is not true")
        ok = False
    if summary.get("dictionaries_loaded") != ["v1", "v2"]:
        print(f"FAIL: dictionaries_loaded={summary.get('dictionaries_loaded')}")
        ok = False
    if peak_kib >= threshold_kib:
        print(f"FAIL: peak RSS {peak_mib:.2f} MiB >= threshold {args.threshold_mib:g} MiB")
        ok = False
    else:
        print(f"RSS GATE PASS: {peak_mib:.2f} MiB < {args.threshold_mib:g} MiB "
              f"(headroom {args.threshold_mib - peak_mib:.2f} MiB)")

    print("BENCH " + ("PASS" if ok else "FAIL"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
