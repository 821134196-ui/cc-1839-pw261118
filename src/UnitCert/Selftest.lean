import UnitCert.Engine
import UnitCert.Counterexamples

/-!
# `UnitCert.Selftest` — executable acceptance checks

Runs the core scenarios in-process (also wired to the `unitcert-test`
executable and the `unitcert selftest` subcommand).  Build-time `#guard`/theorems
cover the proofs; this module checks the executable pipeline on the exact trap
and collision witnesses.
-/

namespace UnitCert.Selftest

def check (cond : Bool) (label : String) : IO Unit := do
  unless cond do throw (IO.userError s!"SELFTEST FAILED: {label}")

def checkEqQ (got want : Q) (label : String) : IO Unit :=
  check (Q.beq got want) label

def runSelftestImpl : IO UInt32 := do
  let nref ← IO.mkRef 0
  let tick := fun (label : String) (c : Bool) => do
    check c label; nref.modify (· + 1)

  -- Rational parsing / formatting
  tick "parse 1/3" (Q.parse "1/3" == some (Q.raw 1 3))
  tick "parse -2/5" (Q.parse "-2/5" == some (Q.raw (-2) 5))
  tick "parse decimal 0.5 -> 1/2" ((Q.parse "0.5").map Q.format == some "1/2")
  tick "parse decimal 12.50 -> 25/2" ((Q.parse "12.50").map Q.format == some "25/2")
  tick "parse rejects garbage" ((Q.parse "abc").isNone)
  tick "parse rejects denominator zero" ((Q.parse "1/0").isNone)
  tick "tostring reduced" (qstr (Q.raw 10 5) == "2")
  tick "trunc collision values" (Q.truncZero Counterexamples.migratedA == 2 &&
                                Q.truncZero Counterexamples.migratedB == 2)
  tick "round nearest half away" (Q.roundNearest (Q.raw 5 2) == 3 &&
                                Q.roundNearest (Q.raw (-5) 2) == -3)

  -- JSON mini round trip incl. unicode escape
  let j := JsonMini.parse "{\"id\":\"x\",\"label\":\"\\u4e2d\\u6587\",\"n\":3}"
  match j with
  | .ok jv =>
    tick "json unicode decode" (jv.getStr? "label" == some "中文")
    tick "json render contains id"
      (((JsonMini.renderLine jv).splitOn "\"id\":\"x\"").length == 2)
  | .error e => throw (IO.userError s!"json parse: {e}")

  -- Load the shipped dual-version dictionaries from the conventional data dir.
  let vsRes ← VersionSet.loadDir "data" true
  let vs ← match vsRes with
    | .ok vs => pure vs
    | .error e => throw (IO.userError s!"load data dictionaries: {e}")
  tick "both editions loaded" (vs.v1.version == "v1" && vs.v2.version == "v2")
  tick "chi scales differ" (let a := vs.v1.find? "chi" |>.get!; let b := vs.v2.find? "chi" |>.get!;
                             !Q.beq a.factor b.factor && Q.beq a.factor (Q.raw 1 3) &&
                             Q.beq b.factor (Q.raw 3 10))
  tick "cm scale stable across editions" (
    let a := vs.v1.find? "cm" |>.get!; let b := vs.v2.find? "cm" |>.get!; Q.beq a.factor b.factor)

  -- Headline trap: C-TRAP-ACCEPT record.
  let trap := "{\"id\":\"C-TRAP-ACCEPT\",\"version\":\"v1\",\"unit\":\"chi\",\"value\":\"3\",\"expected\":\"9/10\"}"
  let rTrap := verifyLine vs 1 trap
  tick "trap record correctly invalid under attribution" (rTrap.status == "invalid")
  tick "trap code exact_mismatch" (rTrap.code == "exact_mismatch")
  tick "trap canonical is 1" (rTrap.canonical.map (Q.beq · Q.one) == some true)
  tick "trap cross conflict flagged" (rTrap.cross.any (·.conflict))
  tick "trap naive v2 would accept" (rTrap.cross.bind (·.naiveStatus) == some "valid")

  -- Honest old certificate: 3 v1 chi expected 1 -> valid; naive v2 rejects.
  let honest := "{\"id\":\"C-OLD-CHI-OK\",\"version\":\"v1\",\"unit\":\"chi\",\"value\":\"3\",\"expected\":\"1\"}"
  let rHonest := verifyLine vs 2 honest
  tick "honest old chi valid by own version" (rHonest.status == "valid")
  tick "honest old chi naive v2 invalid" (rHonest.cross.bind (·.naiveStatus) == some "invalid")

  -- A v2 certificate must be judged by v2 even though v1 has the same name.
  let v2cert := "{\"id\":\"C-V2-CHI\",\"version\":\"v2\",\"unit\":\"chi\",\"value\":\"10\",\"expected\":\"3\"}"
  let rV2 := verifyLine vs 3 v2cert
  tick "v2 chi cert valid under v2" (rV2.status == "valid")
  tick "v2 chi cross to v1 is conflict" (rV2.cross.any (·.conflict))

  -- Bad items do not poison neighbouring records.
  let badUnknown := "{\"id\":\"BAD-VER\",\"version\":\"v9\",\"unit\":\"cm\",\"value\":\"1\"}"
  let rBadV := verifyLine vs 4 badUnknown
  tick "unknown version is error" (rBadV.status == "error" && rBadV.code == "unknown_version")
  let badUnit := "{\"id\":\"BAD-UNIT\",\"version\":\"v1\",\"unit\":\"furlong\",\"value\":\"1\"}"
  let rBadU := verifyLine vs 5 badUnit
  tick "unknown unit is error" (rBadU.status == "error" && rBadU.code == "unknown_unit")
  let badRat := "{\"id\":\"BAD-RAT\",\"version\":\"v1\",\"unit\":\"cm\",\"value\":\"nope\"}"
  let rBadR := verifyLine vs 6 badRat
  tick "bad rational is error" (rBadR.status == "error" && rBadR.code == "bad_rational")
  let badJson := "{not json"
  let rBadJ := verifyLine vs 7 badJson
  tick "malformed json is bad_json" (rBadJ.status == "error" && rBadJ.code == "bad_json")
  let after := "{\"id\":\"AFTER\",\"version\":\"v1\",\"unit\":\"cm\",\"value\":\"100\",\"expected\":\"1\"}"
  let rAfter := verifyLine vs 8 after
  tick "record after bad items still verified" (rAfter.status == "valid" && rAfter.id == some "AFTER")

  -- Migration: legal renamed equivalent preserves quantity exactly.
  let migChi := "{\"id\":\"M-CHI\",\"version\":\"v1\",\"unit\":\"chi\",\"value\":\"3\"}"
  let mMig := migrateLine vs .exact 9 migChi none
  tick "migrate chi -> chi-legacy exact value 3" (mMig.status == "migrated" &&
        mMig.targetUnit == some "chi-legacy" && mMig.value == some "3" &&
        mMig.canonical.map (qstr ·) == some "1")
  -- Exact rescale to mm yields 1000/3.
  let migCun := "{\"id\":\"M-CUN\",\"version\":\"v1\",\"unit\":\"cun\",\"value\":\"10\"}"
  let ruleCunMm : MigRule := { fromVersion := "v1", fromUnit := "cun", toVersion := "v2", toUnit := "mm" }
  let vs2 : VersionSet := { vs with migration := ruleCunMm :: vs.migration }
  let mCun := migrateLine vs2 .exact 10 migCun none
  tick "exact rescale 10 cun -> 1000/3 mm" (mCun.status == "migrated" &&
        mCun.value == some "1000/3" && mCun.canonical.map (qstr ·) == some "1/3")

  -- Rounding collision dataset through the same engine.
  let rvsRes ← VersionSet.loadDir "data/rounding" true
  let rvs ← match rvsRes with
    | .ok vs => pure vs
    | .error e => throw (IO.userError s!"load rounding dicts: {e}")
  let ra := migrateLine rvs .trunc 11
    "{\"id\":\"R-A\",\"version\":\"v1\",\"unit\":\"rold\",\"value\":\"5\"}" none
  let rb := migrateLine rvs .trunc 12
    "{\"id\":\"R-B\",\"version\":\"v1\",\"unit\":\"rold\",\"value\":\"6\"}" none
  tick "rounding collision both emit 2" (ra.value == some "2" && rb.value == some "2")
  tick "rounding collision canonicals 10 vs 12" (
    ra.canonical.map (qstr ·) == some "10" && rb.canonical.map (qstr ·) == some "12")
  let rax := migrateLine rvs .exact 13
    "{\"id\":\"R-A\",\"version\":\"v1\",\"unit\":\"rold\",\"value\":\"5\"}" none
  let rbx := migrateLine rvs .exact 14
    "{\"id\":\"R-B\",\"version\":\"v1\",\"unit\":\"rold\",\"value\":\"6\"}" none
  tick "exact migration keeps 2 and 12/5" (rax.value == some "2" && rbx.value == some "12/5")

  let n ← nref.get
  IO.println s!"SELFTEST OK — {n} checks passed"
  return 0

def runSelftest : IO UInt32 := do
  try
    runSelftestImpl
  catch e =>
    IO.eprintln s!"{e}"
    pure (1 : UInt32)

end UnitCert.Selftest
