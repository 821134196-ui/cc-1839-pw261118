import UnitCert.Engine
import Std.Data.HashMap

/-!
# `UnitCert.Batch` — streaming JSONL batch services

Both services stream records one line at a time: input is read with `getLine`
and each result is written immediately, so a 100,000-record run keeps only the
two dictionaries, small counters and a tiny collision index resident.  A bad
line becomes one error result and the loop continues.
-/

namespace UnitCert.Batch

/-- Remove the line terminator included by `Handle.getLine`. -/
def stripEol (s : String) : String :=
  let s := if s.endsWith "\n" then s.dropRight 1 else s
  if s.endsWith "\r" then s.dropRight 1 else s

/-- Iterate over physical lines of a JSONL file (or `-` for stdin).  The EOF
convention of the Lean runtime is that `getLine` returns the empty string. -/
partial def iterateLines (path : String) (f : Nat → String → IO Unit) : IO Unit := do
  if path == "-" then
    let st ← IO.getStdin
    let rec loopStdin (n : Nat) : IO Unit := do
      let line ← st.getLine
      if line.isEmpty then return ()
      f (n + 1) line
      loopStdin (n + 1)
    loopStdin 0
  else
    let h ← IO.FS.Handle.mk path IO.FS.Mode.read
    let rec loopFile (n : Nat) : IO Unit := do
      let line ← h.getLine
      if line.isEmpty then return ()
      f (n + 1) line
      loopFile (n + 1)
    loopFile 0

structure Counts where
  lines      : Nat := 0
  valid      : Nat := 0
  invalid    : Nat := 0
  converted  : Nat := 0
  errors     : Nat := 0
  migrated   : Nat := 0
  conflicts  : Nat := 0
  collisions : Nat := 0
  codeCounts : List (String × Nat) := []

def bumpCode (cs : List (String × Nat)) (code : String) : List (String × Nat) :=
  if cs.any (·.1 == code) then
    cs.map fun (c, n) => if c == code then (c, n + 1) else (c, n)
  else (code, 1) :: cs

/-- Open the output sink: `out == "-"` (or empty) writes JSONL to stdout;
otherwise to a freshly created file.  Returns the line writer and a flush. -/
def openSink (out : String) : IO ((String → IO Unit) × IO Unit) := do
  if out.isEmpty || out == "-" then
    pure (fun s => IO.println s, pure ())
  else
    let h ← IO.FS.Handle.mk out IO.FS.Mode.write
    pure (fun s => h.putStr (s ++ "\n"), h.flush)

def summaryJson (mode : String) (vs : VersionSet) (c : Counts) : JVal :=
  let codes := (c.codeCounts.map fun (code, n) => (code, JVal.num (toString n)))
  .obj [
    ("mode", .str mode),
    ("lines", .num (toString c.lines)),
    ("valid", .num (toString c.valid)),
    ("invalid", .num (toString c.invalid)),
    ("converted", .num (toString c.converted)),
    ("errors", .num (toString c.errors)),
    ("migrated", .num (toString c.migrated)),
    ("same_name_conflicts", .num (toString c.conflicts)),
    ("rounding_collisions", .num (toString c.collisions)),
    ("code_counts", .obj codes),
    ("dictionaries_loaded", .arr [.str vs.v1.version, .str vs.v2.version]),
    ("both_versions_resident", .bool true),
    ("processing", .str "streaming-jsonl")
  ]

/-- Run the old-certificate verification service with BOTH editions loaded.
Returns the process exit code (`1` under `--strict` when any record is
invalid/error; `0` when the whole stream was processed). -/
def runVerify (vs : VersionSet) (input out : String) (strict : Bool) : IO UInt32 := do
  let (writeLine, flushOut) ← openSink out
  let cref ← IO.mkRef ({} : Counts)
  iterateLines input fun lineNo raw => do
    let content := stripEol raw
    if content.isEmpty then return ()
    let r := verifyLine vs lineNo content
    writeLine (JsonMini.renderLine (VResult.toJson r))
    cref.modify fun c =>
      let c0 := { c with
        lines := c.lines + 1
        codeCounts := bumpCode c.codeCounts r.code }
      let c1 :=
        match r.status with
        | "valid"     => { c0 with valid := c0.valid + 1 }
        | "invalid"   => { c0 with invalid := c0.invalid + 1 }
        | "converted" => { c0 with converted := c0.converted + 1 }
        | _           => { c0 with errors := c0.errors + 1 }
      if r.cross.any (·.conflict) then { c1 with conflicts := c1.conflicts + 1 } else c1
  flushOut
  let c ← cref.get
  IO.eprintln (JsonMini.renderLine (summaryJson "verify" vs c))
  if strict && (c.errors > 0 || c.invalid > 0) then return 1 else return 0

/-- Run the migration endpoint through the authorized rule table.  Rounded runs
additionally detect distinct physical quantities collapsed to one rounded
output key (the rounding-collision condition). -/
def runMigrate (vs : VersionSet) (mode : RoundMode) (input out : String)
    (strict : Bool) : IO UInt32 := do
  let (writeLine, flushOut) ← openSink out
  let cref ← IO.mkRef ({} : Counts)
  let seenRef ← IO.mkRef (Std.HashMap.emptyWithCapacity 64 : Std.HashMap String (String × Q))
  iterateLines input fun lineNo raw => do
    let content := stripEol raw
    if content.isEmpty then return ()
    let m0 := migrateLine vs mode lineNo content none
    let m ←
      if m0.status == "migrated" then do
        let key := s!"{m0.targetVersion.getD ""}|{m0.targetUnit.getD ""}|{m0.value.getD ""}"
        let seen ← seenRef.get
        match seen[key]? with
        | some (firstId, firstCanon) =>
          match m0.canonical with
          | some cq =>
            if Q.beq cq firstCanon then
              pure m0
            else do
              cref.modify fun c => { c with collisions := c.collisions + 1 }
              pure { m0 with collisionWith := some firstId,
                             collisionCanon := some (qstr firstCanon) }
          | none => pure m0
        | none =>
          seenRef.modify fun hm =>
            hm.insert key (m0.id.getD s!"line-{lineNo}", m0.canonical.getD Q.zero)
          pure m0
      else pure m0
    writeLine (JsonMini.renderLine (MResult.toJson m))
    cref.modify fun c =>
      let c0 := { c with lines := c.lines + 1, codeCounts := bumpCode c.codeCounts m.code }
      let c1 :=
        if m.status == "migrated" then { c0 with migrated := c0.migrated + 1 }
        else { c0 with errors := c0.errors + 1 }
      -- The dedicated conflict counter mirrors the `same_name_conflict` code so
      -- the run summary reports the hazard count even when code_counts is read
      -- separately.
      if m.code == "same_name_conflict" then { c1 with conflicts := c1.conflicts + 1 }
      else c1
  flushOut
  let c ← cref.get
  IO.eprintln (JsonMini.renderLine (summaryJson "migrate" vs c))
  if strict && c.errors > 0 then return 1 else return 0

/-- Single exact conversion request (used by the `convert` subcommand). -/
def runConvert (vs : VersionSet) (version ucode : String) (qtext : String)
    (targetVersion : Option String) (targetUnit : Option String) : IO UInt32 := do
  match vs.ofVersion version with
  | none => IO.eprintln s!"error: unknown attributed version `{version}` (loaded: {vs.v1.version}, {vs.v2.version})"; return 2
  | some d =>
    match d.find? ucode with
    | none => IO.eprintln s!"error: unit `{ucode}` not in dictionary {version}"; return 2
    | some u =>
      match Q.parse qtext with
      | none => IO.eprintln s!"error: invalid rational value `{qtext}`"; return 2
      | some q =>
        let canonical := canonicalValue q u
        let base : List (String × JVal) := [
          ("version", .str version), ("unit", .str ucode), ("value", .str (qstr q)),
          ("factor", .str (qstr u.factor)), ("dimension", .str u.dim),
          ("canonical", .str (qstr canonical)) ]
        match targetVersion, targetUnit with
        | some tv, some tu =>
          match vs.ofVersion tv with
          | none => IO.eprintln s!"error: unknown target version `{tv}`"; return 2
          | some td =>
            match td.find? tu with
            | none => IO.eprintln s!"error: target unit `{tu}` not in dictionary {tv}"; return 2
            | some tuDef =>
              let converted := convertToUnit q u tuDef
              let preserved := Q.beq (Q.mul converted tuDef.factor) canonical
              -- Explicitly flag the dangerous case: same abbreviation used in
              -- two editions with different scales.  The rescale below is still
              -- physically exact (it goes through the two real factors), but the
              -- flag warns that a display-name-only migration would be wrong.
              let sameNameCross :=
                ucode == tu && version != tv && !Q.beq u.factor tuDef.factor
              let j := JVal.obj (base ++ [
                ("target_version", .str tv), ("target_unit", .str tu),
                ("converted", .str (qstr converted)),
                ("target_factor", .str (qstr tuDef.factor)),
                ("same_name_cross_edition", .bool sameNameCross),
                ("physical_quantity_preserved", .bool preserved) ])
              IO.println (JsonMini.renderLine j)
              return if preserved then 0 else 3
        | _, _ =>
          IO.println (JsonMini.renderLine (JVal.obj base))
          return 0

end UnitCert.Batch
