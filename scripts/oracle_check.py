#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Independent oracle for the UnitCert Lean 4 deliverable.

This script does NOT trust the Lean implementation's arithmetic: it parses the
shipped dictionaries and JSONL inputs itself with the Python standard library
(`fractions.Fraction`, exact rational arithmetic) and re-derives every expected
verdict / migration / collision.  It then runs the built `unitcert` binary and
compares its JSONL output line by line.

Run with isolated mode (the project ships no third-party Python deps):

    python3 -I scripts/oracle_check.py

Exit code 0 iff every assertion passes; otherwise 1 with the first mismatch.
"""

import json
import os
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BIN = Path(os.environ.get("UNITCERT_BIN", str(ROOT / ".lake" / "build" / "bin" / "unitcert")))
DATA = ROOT / "data"
ROUND = DATA / "rounding"

failures = []
checks = 0


def check(cond, label, detail=""):
    global checks
    checks += 1
    if not cond:
        failures.append(f"FAIL: {label}" + (f"\n      {detail}" if detail else ""))
        print(f"  [FAIL] {label} {detail}")
    else:
        print(f"  [ok] {label}")


def frac(s):
    """Parse the project's rational textual form (int, n/d, decimal) exactly."""
    s = str(s).strip()
    if "/" in s:
        a, b = s.split("/", 1)
        return Fraction(int(a), int(b))
    if "." in s:
        return Fraction(s)  # Fraction accepts decimal strings exactly
    return Fraction(int(s))


def load_dict(path):
    doc = json.loads(Path(path).read_text(encoding="utf-8"))
    units = {code: {"dim": u["dim"], "factor": frac(u["factor"])}
             for code, u in doc["units"].items()}
    return doc["version"], units


V1_VER, V1 = load_dict(DATA / "units-v1.json")
V2_VER, V2 = load_dict(DATA / "units-v2.json")
RV1_VER, RV1 = load_dict(ROUND / "units-v1.json")
RV2_VER, RV2 = load_dict(ROUND / "units-v2.json")


def run_cli(args, stdin=None):
    """Run the Lean binary; return (exit, stdout_lines, summary_or_None, stderr_text)."""
    p = subprocess.run([str(BIN)] + args, cwd=str(ROOT),
                       input=stdin, capture_output=True, text=True, timeout=300)
    out_lines = [ln for ln in p.stdout.splitlines() if ln.strip()]
    err_lines = [ln for ln in p.stderr.splitlines() if ln.strip()]
    summary = None
    for ln in err_lines:
        try:
            obj = json.loads(ln)
            if isinstance(obj, dict) and "mode" in obj:
                summary = obj
        except json.JSONDecodeError:
            pass
    return p.returncode, out_lines, summary, p.stderr


def jlines(lines):
    return [json.loads(ln) for ln in lines]


def verify_expectations(records, dicts):
    """Independent re-implementation of verifyLine's decision for records that
    carry `expected`. Returns list of (idx, rec, oracle_status, oracle_code,
    oracle_canonical)."""
    out = []
    for i, rec in enumerate(records, 1):
        ver = rec.get("version")
        d = dicts.get(ver)
        if d is None:
            out.append((i, rec, "error", "unknown_version", None))
            continue
        ucode = rec.get("unit")
        u = d.get(ucode)
        if u is None:
            out.append((i, rec, "error", "unknown_unit", None))
            continue
        try:
            q = frac(rec["value"])
        except Exception:
            out.append((i, rec, "error", "bad_rational", None))
            continue
        if rec.get("dim") is not None and rec["dim"] != u["dim"]:
            out.append((i, rec, "error", "dimension_mismatch", q * u["factor"]))
            continue
        canon = q * u["factor"]
        if "expected" not in rec:
            out.append((i, rec, "converted", "converted", canon))
            continue
        try:
            exp = frac(rec["expected"])
        except Exception:
            out.append((i, rec, "error", "bad_expected", canon))
            continue
        tol = Fraction(0)
        if "tolerance" in rec:
            try:
                tol = frac(rec["tolerance"])
            except Exception:
                out.append((i, rec, "error", "bad_tolerance", canon))
                continue
        diff = abs(canon - exp)
        if diff <= tol:
            code = "exact_match" if tol == 0 and canon == exp else "within_tolerance"
            out.append((i, rec, "valid", code, canon))
        else:
            code = "exact_mismatch" if tol == 0 else "tolerance_exceeded"
            out.append((i, rec, "invalid", code, canon))
    return out


def main():
    print(f"Oracle root: {ROOT}")
    print(f"Binary:       {BIN}  (exists={BIN.exists()})")
    check(BIN.exists(), "unitcert binary is built")

    # ---------------------------------------------------------------- selftest
    print("\n== selftest ==")
    rc, out, summ, err = run_cli(["selftest"])
    check(rc == 0, "selftest exit 0", err[-500:])
    check(any("SELFTEST OK" in ln for ln in out), "selftest reports all checks OK", str(out[-3:]))
    n_checks = None
    for ln in out:
        if "SELFTEST OK" in ln:
            n_checks = int(ln.split("—")[1].split()[0]) if "—" in ln else int(ln.split()[-2])
    check(n_checks == 33, "selftest count is 33", f"got {n_checks}")

    # ---------------------------------------------------------- counterexamples
    print("\n== counterexamples ==")
    rc, out, _, err = run_cli(["cex"])
    cex_text = "\n".join(out)
    check(rc == 0, "cex exit 0", err[-300:])
    check("same abbreviation `chi`" in cex_text, "cex prints same-name chi table")
    check("9/10" in cex_text and "false=invalid" in cex_text and "true=accept" in cex_text,
          "cex shows the trap divergence (v1 false / naive v2 true)")
    check("2" in cex_text and "12/5" in cex_text, "cex shows rounding witnesses 2 and 12/5")

    # ----------------------------------------------------------- core verify
    print("\n== verify data/certs-core.jsonl ==")
    core_records = [json.loads(ln) for ln in (DATA / "certs-core.jsonl").read_text(encoding="utf-8").splitlines() if ln.strip()]
    rc, out, summ, err = run_cli(["verify", "--dicts", str(DATA),
                                  "--certs", str(DATA / "certs-core.jsonl")])
    check(rc == 0, "core verify exit 0", err[-500:])
    rows = jlines(out)
    check(len(rows) == len(core_records) == 13, "core emits one result per record (13)",
          f"rows={len(rows)}")
    check(summ is not None and summ["lines"] == 13 and summ["valid"] == 11
          and summ["invalid"] == 2 and summ["errors"] == 0,
          "core summary 13 lines / 11 valid / 2 invalid / 0 errors", str(summ))
    check(summ["dictionaries_loaded"] == ["v1", "v2"] and summ["both_versions_resident"] is True,
          "summary records both versions resident", str(summ and summ.get("dictionaries_loaded")))

    dicts = {"v1": V1, "v2": V2}
    oracle = {r[0]: r for r in verify_expectations(core_records, dicts)}
    for row in rows:
        i = row["line"]
        _, rec, ost, ocode, ocanon = oracle[i]
        check(row["status"] == ost and row["code"] == ocode,
              f"core line {i} {rec.get('id')}: {row['status']}/{row['code']} == oracle {ost}/{ocode}")
        if ocanon is not None and row.get("canonical") is not None:
            check(frac(row["canonical"]) == ocanon,
                  f"core line {i} canonical {row['canonical']} == oracle {ocanon}")

    by_id = {r["id"]: r for r in rows}
    trap = by_id["C-TRAP-ACCEPT"]
    check(trap["status"] == "invalid" and trap["code"] == "exact_mismatch",
          "C-TRAP-ACCEPT judged invalid by its own v1 attribution")
    check(frac(trap["canonical"]) == Fraction(1), "C-TRAP-ACCEPT physical canonical is exactly 1 m")
    cv = trap["cross_version"]
    check(cv is not None and cv["conflict"] is True and cv["scale_equal"] is False,
          "trap cross-version shadow flags same-name scale conflict")
    check(frac(cv["naive_canonical"]) == Fraction(9, 10),
          "naive v2 canonical for 3 chi is exactly 9/10", cv and cv["naive_canonical"])
    check(cv["naive_verdict"] == "valid", "audit-only naive v2 verdict would wrongly accept",
          str(cv and cv["naive_verdict"]))

    honest = by_id["C-OLD-CHI-OK"]
    check(honest["status"] == "valid", "C-OLD-CHI-OK valid under v1")
    check(honest["cross_version"]["naive_verdict"] == "invalid"
          and frac(honest["cross_version"]["naive_canonical"]) == Fraction(9, 10),
          "same honest cert would be wrongly rejected by naive v2")

    v2chi = by_id["C-V2-CHI"]
    check(v2chi["status"] == "valid" and frac(v2chi["canonical"]) == Fraction(3),
          "C-V2-CHI judged by v2 (10 * 3/10 = 3)")
    check(v2chi["cross_version"]["other_version"] == "v1"
          and frac(v2chi["cross_version"]["naive_canonical"]) == Fraction(10, 3)
          and v2chi["cross_version"]["conflict"] is True,
          "v2 chi cross-shadow uses v1 scale 1/3 -> 10/3 conflict")

    zhang_old = by_id["C-ZHANG-CONFLICT"]
    check(zhang_old["status"] == "valid" and zhang_old["code"] == "exact_match"
          and frac(zhang_old["canonical"]) == Fraction(10, 3),
          "v1 zhang certificate still valid by attribution (10/3)")
    check(zhang_old["cross_version"]["naive_verdict"] == "invalid"
          and frac(zhang_old["cross_version"]["naive_canonical"]) == Fraction(3),
          "naive v2 zhang would reject the old cert (3 vs 10/3)")
    check(by_id["C-V2-ZHANG"]["status"] == "valid", "v2 zhang certificate valid under v2")

    tol_ok = by_id["C-TOL-OK"]
    check(tol_ok["status"] == "valid" and tol_ok["code"] == "within_tolerance",
          "tolerance boundary inclusive: |99/100 - 1| = 1/100 accepted")
    check(by_id["C-TOL-FAIL"]["code"] == "tolerance_exceeded",
          "|98/100 - 1| = 2/100 > 1/100 rejected with tolerance_exceeded")
    check(by_id["C-NEG-MM"]["canonical"] == "-1/500", "signed rational -2 mm -> -1/500")

    # strict must return 1 because of the two invalid records
    rc_s, _, _, _ = run_cli(["verify", "--dicts", str(DATA),
                             "--certs", str(DATA / "certs-core.jsonl"), "--strict"])
    check(rc_s == 1, "verify --strict exits 1 on invalid records", f"rc={rc_s}")

    # ----------------------------------------------------------- mixed / bad
    print("\n== verify data/certs-mixed.jsonl (bad items + continuity) ==")
    mixed_raw = (DATA / "certs-mixed.jsonl").read_text(encoding="utf-8").splitlines()
    rc, out, summ, err = run_cli(["verify", "--dicts", str(DATA),
                                   "--certs", str(DATA / "certs-mixed.jsonl")])
    check(rc == 0, "mixed verify exit 0 (batch completes)", err[-500:])
    mrows = jlines(out)
    check(len(mixed_raw) == 11 and len(mrows) == 11, "11 physical lines -> 11 result records",
          f"input={len(mixed_raw)} output={len(mrows)}")
    check(summ["lines"] == 11 and summ["valid"] == 3 and summ["invalid"] == 1
          and summ["errors"] == 7, "mixed summary 11 / 3 valid / 1 invalid / 7 errors", str(summ))
    expected_codes = {
        1: ("valid", "exact_match", "C-CONTINUE-START"),
        2: ("error", "bad_json", None),
        3: ("error", "unknown_version", "C-BAD-VERSION"),
        4: ("error", "unknown_unit", "C-BAD-UNIT"),
        5: ("error", "bad_rational", "C-BAD-RATIONAL"),
        6: ("error", "dimension_mismatch", "C-BAD-DIM"),
        7: ("error", "missing_version", "C-MISSING-VERSION"),
        8: ("error", "bad_expected", "C-BAD-EXPECTED"),
        9: ("valid", "exact_match", "C-CONTINUE-AFTER-BAD"),
        10: ("invalid", "exact_mismatch", "C-TRAP-ACCEPT-MIXED"),
        11: ("valid", "exact_match", "C-CONTINUE-END"),
    }
    for row in mrows:
        ln = row["line"]
        st, code, rid = expected_codes[ln]
        check(row["status"] == st and row["code"] == code,
              f"mixed line {ln}: {row['status']}/{row['code']} (expect {st}/{code})")
        if rid is not None:
            check(row["id"] == rid, f"mixed line {ln} id preserved {rid}")
    check(mrows[8]["id"] == "C-CONTINUE-AFTER-BAD" and mrows[8]["status"] == "valid",
          "verification continues immediately after the seven bad records")
    check(mrows[10]["id"] == "C-CONTINUE-END" and mrows[10]["status"] == "valid",
          "last record after all bad items is still verified")
    rc_s, _, _, _ = run_cli(["verify", "--dicts", str(DATA),
                             "--certs", str(DATA / "certs-mixed.jsonl"), "--strict"])
    check(rc_s == 1, "mixed --strict exits 1", f"rc={rc_s}")

    # stdin path with `-`
    stdin_rec = '{"id":"STDIN-ORACLE","version":"v1","unit":"chi","value":"3","expected":"1"}\n'
    rc, out, summ, err = run_cli(["verify", "--dicts", str(DATA), "--certs", "-"], stdin=stdin_rec)
    check(rc == 0 and len(out) == 1 and jlines(out)[0]["id"] == "STDIN-ORACLE"
          and jlines(out)[0]["status"] == "valid", "verify --certs - reads stdin correctly",
          f"rc={rc} out={out[:1]} err={err[-200:]}")

    # ------------------------------------------------------------ migration
    print("\n== migrate data/certs-migrate.jsonl (exact) ==")
    mig_records = [json.loads(ln) for ln in (DATA / "certs-migrate.jsonl").read_text(encoding="utf-8").splitlines() if ln.strip()]
    rc, out, summ, err = run_cli(["migrate", "--dicts", str(DATA),
                                   "--certs", str(DATA / "certs-migrate.jsonl")])
    check(rc == 0, "migrate exit 0", err[-500:])
    mrows = jlines(out)
    check(len(mrows) == 5, "migrate emits 5 results", f"got {len(mrows)}")
    check(summ["migrated"] == 4 and summ["errors"] == 1
          and summ["same_name_conflicts"] == 1 and summ["rounding_collisions"] == 0,
          "migrate summary 4 migrated / 1 conflict / 0 collisions", str(summ))
    mig_by_id = {r["id"]: r for r in mrows}
    rules = {("v1", "chi"): ("v2", "chi-legacy"), ("v1", "cun"): ("v2", "cun-legacy"),
             ("v1", "cm"): ("v2", "cm"), ("v1", "li"): ("v2", "li")}
    for rec in mig_records:
        rid = rec["id"]
        row = mig_by_id[rid]
        sv, su = rec["version"], rec["unit"]
        src_factor = dicts[sv][su]["factor"]
        canon = frac(rec["value"]) * src_factor
        check(frac(row["canonical"]) == canon, f"migrate {rid}: canonical {row['canonical']} == oracle {canon}")
        if (sv, su) in rules:
            tv, tu = rules[(sv, su)]
            tgt_factor = V2[tu]["factor"]
            want_val = canon / tgt_factor
            check(row["status"] == "migrated" and row["code"] == "migrated",
                  f"migrate {rid}: status migrated")
            check(row["target_version"] == tv and row["target_unit"] == tu,
                  f"migrate {rid}: rule target {tv}:{tu}")
            check(frac(row["value"]) == want_val and frac(row["exact_value"]) == want_val,
                  f"migrate {rid}: emitted {row['value']} / exact {row['exact_value']} == oracle {want_val}")
            check(frac(row["value"]) * tgt_factor == canon,
                  f"migrate {rid}: value * target factor == source physical quantity (preservation)")
        else:
            check(row["status"] == "error" and row["code"] == "same_name_conflict",
                  f"migrate {rid}: refused with same_name_conflict, got {row['code']}")
            check(row.get("target_unit") is None, f"migrate {rid}: no target assigned")
    check(mig_by_id["M-CHI-3"]["value"] == "3"
          and mig_by_id["M-CHI-3"]["canonical"] == "1"
          and mig_by_id["M-CHI-3"]["rule_id"] == "M5", "M-CHI-3 exact witness 3 -> 3 (canon 1, rule M5)")
    check(mig_by_id["M-CUN-10"]["value"] == "10"
          and mig_by_id["M-CUN-10"]["canonical"] == "1/3"
          and mig_by_id["M-CUN-10"]["rule_id"] == "M6", "M-CUN-10 witness 10 -> 10 (canon 1/3, rule M6)")
    rc_s, _, _, _ = run_cli(["migrate", "--dicts", str(DATA),
                             "--certs", str(DATA / "certs-migrate.jsonl"), "--strict"])
    check(rc_s == 1, "migrate --strict exits 1 on the conflict", f"rc={rc_s}")

    # --------------------------------------------- rounding collision dataset
    print("\n== rounding collision (trunc + exact) ==")
    rc, out, summ, err = run_cli(["migrate", "--dicts", str(ROUND),
                                   "--certs", str(ROUND / "certs.jsonl"), "--round", "trunc"])
    check(rc == 0, "rounding trunc run exit 0", err[-400:])
    rrows = {r["id"]: r for r in jlines(out)}
    ra, rb = rrows["R-A"], rrows["R-B"]
    check(ra["value"] == "2" and ra["exact_value"] == "2" and ra["canonical"] == "10",
          "R-A: 5 rold * 2 = 10 canonical; exact target 10/5 = 2 rnew; trunc 2", str(ra))
    check(rb["value"] == "2" and rb["exact_value"] == "12/5" and rb["canonical"] == "12",
          "R-B: 6 rold * 2 = 12 canonical; exact target 12/5 = 2.4 rnew; trunc 2", str(rb))
    check(ra["collision_with"] is None and rb["collision_with"] == "R-A"
          and rb["collision_canonical"] == "10",
          "R-B enriched with collision_with=R-A and collision_canonical=10", str(rb))
    check(summ["rounding_collisions"] == 1 and summ["migrated"] == 2,
          "trunc summary reports exactly 1 rounding collision", str(summ))
    # Independent truncation check
    check(int(Fraction(12, 5).__floor__()) == 2 and int(Fraction(2).__trunc__()) == 2,
          "Python oracle confirms both truncated displays are 2")
    check(Fraction(10) != Fraction(12), "the two physical quantities are distinct (10 vs 12)")

    rc, out, summ, err = run_cli(["migrate", "--dicts", str(ROUND),
                                   "--certs", str(ROUND / "certs.jsonl"), "--round", "exact"])
    xrows = {r["id"]: r for r in jlines(out)}
    check(xrows["R-A"]["value"] == "2" and xrows["R-B"]["value"] == "12/5"
          and xrows["R-A"]["collision_with"] is None and xrows["R-B"]["collision_with"] is None,
          "exact mode keeps 2 and 12/5 distinct and raises no collision")
    check(summ["rounding_collisions"] == 0, "exact summary collisions = 0", str(summ))

    # ---------------------------------------------------------------- convert
    print("\n== convert single-value CLI ==")
    rc, out, _, err = run_cli(["convert", "--dicts", str(DATA), "--version", "v1",
                               "--unit", "chi", "--value", "3",
                               "--to-version", "v2", "--to-unit", "chi-legacy"])
    c = json.loads(out[0])
    check(rc == 0 and c["converted"] == "3" and c["physical_quantity_preserved"] is True
          and c["same_name_cross_edition"] is False,
          "convert chi 3 -> chi-legacy gives 3, preserved, not same-name", str(c))
    rc, out, _, err = run_cli(["convert", "--dicts", str(DATA), "--version", "v1",
                               "--unit", "chi", "--value", "3",
                               "--to-version", "v2", "--to-unit", "chi"])
    c = json.loads(out[0])
    check(rc == 0 and c["converted"] == "10/3" and c["physical_quantity_preserved"] is True
          and c["same_name_cross_edition"] is True,
          "convert same-name chi->chi rescales 3 -> 10/3 with hazard flag", str(c))
    check(frac(c["converted"]) * V2["chi"]["factor"] == Fraction(1) == frac(c["canonical"]),
          "same-name conversion round-trips to the same physical quantity")
    rc, out, _, _ = run_cli(["convert", "--dicts", str(DATA), "--version", "v1",
                             "--unit", "chi", "--value", "3"])
    c = json.loads(out[0])
    check(rc == 0 and c["canonical"] == "1" and "converted" not in c,
          "convert without target reports canonical only", str(c))
    rc, out, _, err = run_cli(["convert", "--dicts", str(DATA), "--version", "v1",
                               "--unit", "mm", "--value", "-2",
                               "--to-version", "v2", "--to-unit", "mm"])
    c = json.loads(out[0])
    check(rc == 0 and c["canonical"] == "-1/500" and c["converted"] == "-2",
          "convert handles negative rational values", str(c))
    rc, _, _, _ = run_cli(["verify", "--dicts", str(ROOT / "no-such-dir"),
                           "--certs", str(DATA / "certs-core.jsonl")])
    check(rc == 2, "missing dictionary directory exits 2 (config error)", f"rc={rc}")

    # --------------------------------------- generated workload small-scale oracle
    print("\n== generated workload n=2000 cross-check ==")
    gen_out = Path("/tmp/unitcert-oracle-bench-2k.jsonl")
    ver_out = Path("/tmp/unitcert-oracle-verified-2k.jsonl")
    rc, out, summ, err = run_cli(["gen-bench", "--n", "2000", "--out", str(gen_out)])
    check(rc == 0 and gen_out.exists(), "gen-bench --n 2000 writes file", err[-300:])
    gens = [json.loads(ln) for ln in gen_out.read_text(encoding="utf-8").splitlines() if ln.strip()]
    check(len(gens) == 2000, "generated file has 2000 records", f"got {len(gens)}")
    rc, out, summ, err = run_cli(["verify", "--dicts", str(DATA),
                                   "--certs", str(gen_out), "--out", str(ver_out)])
    check(rc == 0, "verify generated workload exits 0", err[-400:])
    vrows = [json.loads(ln) for ln in ver_out.read_text(encoding="utf-8").splitlines() if ln.strip()]
    check(len(vrows) == 2000, "verified output has 2000 lines", f"got {len(vrows)}")
    gen_by_line = {i + 1: g for i, g in enumerate(gens)}
    bad = 0
    for row in vrows:
        g = gen_by_line[row["line"]]
        d = dicts[g["version"]]
        canon = frac(g["value"]) * d[g["unit"]]["factor"]
        want_expected = canon
        if row["status"] != "valid" or row["code"] != "exact_match":
            bad += 1
        if frac(row["canonical"]) != canon or frac(g["expected"]) != want_expected:
            bad += 1
    check(bad == 0, "all 2000 generated records verify exact_match with oracle-correct canonicals",
          f"mismatches={bad}")
    check(summ["lines"] == 2000 and summ["valid"] == 2000 and summ["errors"] == 0,
          "generated summary 2000/2000 valid", str(summ))

    # ----------------------------------------------------------------- report
    print(f"\n{'='*60}")
    if failures:
        print(f"ORACLE FAILED: {len(failures)} failure(s) among {checks} checks")
        for f in failures:
            print(f)
        sys.exit(1)
    print(f"ORACLE OK — all {checks} independent checks passed")
    sys.exit(0)


if __name__ == "__main__":
    main()
