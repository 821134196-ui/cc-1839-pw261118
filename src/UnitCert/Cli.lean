import UnitCert.Batch
import UnitCert.Selftest

/-!
# `UnitCert.Cli` — command line interface

```
unitcert verify        --dicts DIR --certs FILE.jsonl [--out FILE] [--strict]
unitcert migrate       --dicts DIR --certs FILE.jsonl [--out FILE]
                        [--round exact|trunc|floor|nearest] [--strict]
unitcert convert       --dicts DIR --version v1 --unit chi --value 3
                        [--to-version v2 --to-unit chi-legacy]
unitcert gen-bench     [--dicts DIR] [--n 100000] [--out FILE.jsonl]
unitcert counterexamples
unitcert selftest
unitcert help
```

JSONL result records go to stdout (or `--out`); the run summary is one JSON
line on stderr.  Exit codes: `0` stream processed; `1` strict mode found
invalid/error records (or selftest failure); `2` usage / configuration / IO
failure.
-/

namespace UnitCert.Cli

structure Args where
  flags : List (String × String) := []
  positional : List String := []

/-- Argument folding for the small CLI grammar.  Marked `partial` because the
`--key value` lookahead nests a match on the tail list; the grammar is total
over finite argv in practice. -/
private partial def parseArgsGo (a : Args) : List String → Args
  | [] => a
  | arg :: rest =>
    if arg.startsWith "--" then
      let body := arg.drop 2
      match body.splitOn "=" with
      | [k, v] => parseArgsGo { a with flags := (k, v) :: a.flags } rest
      | [k] =>
        match rest with
        | v :: rest2 =>
          if v.startsWith "--" then
            -- The next token is another long option, so this flag is boolean.
            parseArgsGo { a with flags := (k, "true") :: a.flags } rest
          else
            -- Consume the token as this option's value.  This deliberately
            -- includes `-` (the stdin/stdout convention) and negative
            -- rationals such as `-1/2`, which must not be mistaken for flags.
            parseArgsGo { a with flags := (k, v) :: a.flags } rest2
        | [] => { a with flags := (k, "true") :: a.flags }
      | _ => parseArgsGo a rest
    else
      parseArgsGo { a with positional := arg :: a.positional } rest

def parseArgs (argv : List String) : Args :=
  let a := parseArgsGo {} argv
  { a with flags := a.flags.reverse, positional := a.positional.reverse }

def Args.flag? (a : Args) (k : String) : Option String :=
  (a.flags.find? (·.1 == k)).map (·.2)

def Args.has (a : Args) (k : String) : Bool := (a.flag? k).isSome

def helpText : String :=
"unitcert — dual-version unit conversion & certificate verification (Lean 4, exact rationals)

Commands:
  verify          Verify JSONL certificates using each record's own `version`
                  attribution; both dictionary editions stay loaded.
  migrate         Migrate JSONL certificates through the authorized rule table;
                  exact rational rescaling preserves the physical quantity.
  convert         Convert one rational value between two units (or just report
                  the canonical quantity in the attributed dictionary).
  gen-bench       Generate a deterministic N-record JSONL workload (default 100000).
  counterexamples Print the same-name-different-quantity and rounding-collision
                  witnesses (machine-checked in UnitCert.Counterexamples).
  selftest        Run in-process acceptance checks.
  help            Show this help.

Common options:
  --dicts DIR     Directory with units-v1.json, units-v2.json, migration.json
                  (default: data/ relative to the working directory).
  --certs FILE    JSONL input path, or `-` for stdin.
  --out FILE      Write JSONL results to FILE instead of stdout.
  --strict        Exit 1 if any record is invalid/error (batch still completes).
  --round MODE    migrate only: exact (default) | trunc | floor | nearest.

Output: one JSON object per input record on stdout; one summary JSON line on
stderr. All quantities are exact rational strings (e.g. \"1000/3\"); no floats."

/-- Load the dual-version set from `--dicts` (default `data`) or explicit
`--v1`, `--v2` and `--migration` file paths. -/
def loadSet (a : Args) (needMigration : Bool) : IO (Except String VersionSet) := do
  match a.flag? "v1", a.flag? "v2" with
  | some p1, some p2 =>
    let r1 ← Dict.load p1
    match r1 with
    | .error e => return .error e
    | .ok v1 =>
      let r2 ← Dict.load p2
      match r2 with
      | .error e => return .error e
      | .ok v2 =>
        let mut rules : List MigRule := []
        match a.flag? "migration" with
        | some mp =>
          let text ← IO.FS.readFile mp
          match JsonMini.parse text with
          | .error e => return .error s!"{mp}: JSON parse error: {e}"
          | .ok j =>
            for rj in ((j.get? "rules").bind JVal.asArr |>.getD []) do
              match MigRule.fromJson rj with
              | .error e => return .error s!"{mp}: {e}"
              | .ok r => rules := r :: rules
        | none => pure ()
        pure (.ok { v1, v2, migration := rules.reverse })
  | _, _ =>
    let dir := (a.flag? "dicts").getD "data"
    VersionSet.loadDir dir needMigration

def failConfig (msg : String) : IO α := throw (IO.userError msg)

/-- Zero-pad a benchmark record index to at least 6 digits (no `leftPad` in
this minimal toolchain's String API). -/
def pad6 (i : Nat) : String :=
  let digits := toString i
  if digits.length ≥ 6 then digits
  else String.mk (List.replicate (6 - digits.length) '0') ++ digits

def ensureParentDir (path : String) : IO Unit :=
  match (System.FilePath.mk path).parent with
  | some d => IO.FS.createDirAll d
  | none => pure ()

def runCex : IO UInt32 := do
  IO.println "== Counterexample 1: same abbreviation `chi`, two scales =="
  IO.println s!"  v1 dictionary: 1 chi = {qstr Counterexamples.v1Chi} m"
  IO.println s!"  v2 dictionary: 1 chi = {qstr Counterexamples.v2Chi} m"
  IO.println s!"  old cert 3 chi under v1      -> canonical {qstr (Q.mul Counterexamples.three Counterexamples.v1Chi)} m"
  IO.println s!"  same text under naive v2     -> canonical {qstr (Q.mul Counterexamples.three Counterexamples.v2Chi)} m"
  IO.println s!"  expected 9/10: correct v1 verdict={Q.beq (Q.mul Counterexamples.three Counterexamples.v1Chi) Counterexamples.nineTenths} (false=invalid); naive v2 verdict={Q.beq (Q.mul Counterexamples.three Counterexamples.v2Chi) Counterexamples.nineTenths} (true=accept)"
  IO.println ""
  IO.println "== Counterexample 2: rounding collision (truncation) =="
  IO.println s!"  scales: 1 rold = {qstr Counterexamples.rold} canonical; 1 rnew = {qstr Counterexamples.rnew} canonical"
  IO.println s!"  A: 5 rold -> exact {qstr Counterexamples.migratedA} rnew -> trunc {Q.truncZero Counterexamples.migratedA}; physical {qstr (Q.mul Counterexamples.qA Counterexamples.rold)}"
  IO.println s!"  B: 6 rold -> exact {qstr Counterexamples.migratedB} rnew -> trunc {Q.truncZero Counterexamples.migratedB}; physical {qstr (Q.mul Counterexamples.qB Counterexamples.rold)}"
  IO.println s!"  rounded displays equal: {Q.truncZero Counterexamples.migratedA == Q.truncZero Counterexamples.migratedB}; exact physical equality: {Q.beq (Q.mul Counterexamples.qA Counterexamples.rold) (Q.mul Counterexamples.qB Counterexamples.rold)}"
  IO.println ""
  IO.println "Proofs: UnitCert.Proofs.convert_preserves_physical and the theorems in UnitCert.Counterexamples (lake build)."
  return 0

/-- Deterministic N-record workload generated from the loaded dictionaries,
so every record carries an exact expected canonical value. -/
def runGenBench (a : Args) : IO UInt32 := do
  let n := ((a.flag? "n").bind String.toNat?).getD 100000
  let out := (a.flag? "out").getD "data/bench/certs-100k.jsonl"
  let vsRes ← loadSet a false
  let vs ← match vsRes with
    | .ok vs => pure vs
    | .error e => failConfig e
  -- (edition, unit, integer quantity base) rotation; codes exist in data dicts.
  let steps : List (String × String × Nat) := [
    ("v1", "m", 1), ("v1", "cm", 100), ("v1", "mm", 1000), ("v1", "li", 2),
    ("v1", "chi", 3), ("v1", "cun", 10), ("v1", "zhang", 1),
    ("v2", "m", 1), ("v2", "cm", 100), ("v2", "mm", 1000), ("v2", "li", 2),
    ("v2", "chi", 10), ("v2", "chi-legacy", 3), ("v2", "cun-legacy", 10),
    ("v2", "zhang", 1), ("v2", "cun", 10), ("v2", "chi", 3)
  ]
  ensureParentDir out
  let h ← IO.FS.Handle.mk out IO.FS.Mode.write
  for i in List.range n do
    let (v, ucode, q0) := steps.getD (i % steps.length) ("v1", "m", 1)
    let d := vs.ofVersion v |>.get!
    let u := d.find? ucode |>.get!
    let qn := q0 + (i / steps.length) % 7
    let q : Q := Q.ofInt (qn : Int)
    let expected := canonicalValue q u
    let id := s!"B-{pad6 i}"
    let j := JVal.obj [
      ("id", .str id), ("version", .str v), ("unit", .str ucode),
      ("value", .str (toString qn)), ("dim", .str u.dim),
      ("expected", .str (qstr expected)) ]
    h.putStr (JsonMini.renderLine j ++ "\n")
  h.flush
  IO.eprintln s!"gen-bench: wrote {n} records to {out}"
  return 0

def commandVerify (a : Args) : IO UInt32 := do
  let vsRes ← loadSet a false
  let vs ← match vsRes with
    | .ok vs => pure vs
    | .error e => failConfig e
  let certs := (a.flag? "certs").getD "data/certs-core.jsonl"
  let out := (a.flag? "out").getD ""
  Batch.runVerify vs certs out (a.has "strict")

def commandMigrate (a : Args) : IO UInt32 := do
  let mode ← match RoundMode.parse ((a.flag? "round").getD "exact") with
    | some m => pure m
    | none => failConfig "invalid --round; expected exact|trunc|floor|nearest"
  let vsRes ← loadSet a true
  let vs ← match vsRes with
    | .ok vs => pure vs
    | .error e => failConfig e
  let certs := (a.flag? "certs").getD "data/certs-core.jsonl"
  let out := (a.flag? "out").getD ""
  Batch.runMigrate vs mode certs out (a.has "strict")

def commandConvert (a : Args) : IO UInt32 := do
  let vsRes ← loadSet a false
  let vs ← match vsRes with
    | .ok vs => pure vs
    | .error e => failConfig e
  match a.flag? "version", a.flag? "unit", a.flag? "value" with
  | some v, some u, some q =>
    Batch.runConvert vs v u q (a.flag? "to-version") (a.flag? "to-unit")
  | _, _, _ => failConfig "convert requires --version, --unit, --value (see `unitcert help`)"

def dispatch (argv : List String) : IO UInt32 := do
  let a := parseArgs argv
  try
    match a.positional with
    | [] => IO.println helpText; pure (0 : UInt32)
    | "help" :: _ | "--help" :: _ | "-h" :: _ => IO.println helpText; pure (0 : UInt32)
    | "selftest" :: _ => UnitCert.Selftest.runSelftest
    | "counterexamples" :: _ | "cex" :: _ => runCex
    | "gen-bench" :: _ => runGenBench a
    | "convert" :: _ => commandConvert a
    | "verify" :: _ => commandVerify a
    | "migrate" :: _ => commandMigrate a
    | cmd :: _ => do IO.eprintln s!"error: unknown command `{cmd}`"; IO.eprintln helpText; pure (2 : UInt32)
  catch e =>
    IO.eprintln s!"unitcert: {e}"
    pure (2 : UInt32)

end UnitCert.Cli
