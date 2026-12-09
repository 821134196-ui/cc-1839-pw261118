import UnitCert.Q
import UnitCert.JsonMini

/-!
# `UnitCert.Dict` — versioned unit dictionaries and the dual-version set

A `Dict` is one edition of the unit dictionary (`v1` old / `v2` new).  Each
unit maps an abbreviation to an exact rational `factor`:

    1 <unit> = factor <canonical unit of `dim`>

e.g. `v1:chi = 1/3 m`, `v2:chi = 3/10 m` — the same abbreviation, different
physical scales.  A `VersionSet` keeps BOTH editions resident simultaneously:
the old-certificate verification service must keep working after the migration
endpoint adopts the new dictionary, and the memory budget is measured with both
editions in use.
-/

namespace UnitCert

/-- One dictionary entry. -/
structure UnitDef where
  code   : String
  dim    : String
  factor : Q
  label  : String := ""
  deriving Repr

/-- One edition of the unit dictionary. -/
structure Dict where
  version : String
  name    : String := ""
  units   : List UnitDef
  deriving Repr

/-- Total fallback values so `Option.get!` is usable on lookups whose presence
is guaranteed by the shipped datasets (the pipeline itself uses explicit
`match`/`Except` handling for untrusted input). -/
instance : Inhabited UnitDef :=
  ⟨{ code := "", dim := "", factor := Q.zero }⟩

instance : Inhabited Dict :=
  ⟨{ version := "", units := [] }⟩

namespace Dict

def find? (d : Dict) (code : String) : Option UnitDef :=
  d.units.find? fun u => u.code == code

def hasSameCode? (d : Dict) (code : String) : Bool := (d.find? code).isSome

/-- Parse a dictionary JSON document:
```json
{ "version": "v1", "name": "...",
  "units": { "chi": {"dim":"length","factor":"1/3","label":"..."}, ... } }
```
Factor must be an exact rational literal accepted by `Q.parse`. -/
def fromJson (j : JVal) : Except String Dict := do
  let version ← match j.getStr? "version" with
    | some v => pure v
    | none => .error "dictionary missing string field `version`"
  let name := (j.getStr? "name").getD ""
  let unitsJ ← match j.get? "units" with
    | some (.obj kvs) => pure kvs
    | _ => .error "dictionary missing object field `units`"
  let mut units : List UnitDef := []
  for (code, uj) in unitsJ do
    let dim ← match uj.getStr? "dim" with
      | some d => pure d
      | none => throw s!"unit `{code}` missing string field `dim`"
    let factorText ← match uj.getStr? "factor" with
      | some f => pure f
      | none => throw s!"unit `{code}` missing string field `factor`"
    let factor ← match Q.parse factorText with
      | some q => pure q
      | none => throw s!"unit `{code}` has invalid rational factor `{factorText}`"
    if Q.beq factor Q.zero then
      throw s!"unit `{code}` has zero factor"
    let label := (uj.getStr? "label").getD ""
    units := { code, dim, factor, label } :: units
  pure { version, name, units := units.reverse }

/-- Load a dictionary from a file. -/
def load (path : System.FilePath) : IO (Except String Dict) := do
  let text ← IO.FS.readFile path
  match JsonMini.parse text with
  | .error e => pure (.error s!"{path}: JSON parse error: {e}")
  | .ok j => pure (Dict.fromJson j)

end Dict

/-- One authorized migration rule from an old-edition unit to a new-edition
unit.  The rule names the *semantic* target; conversion always rescales by the
exact factor ratio so the physical quantity is preserved (see
`UnitCert.Proofs.convert_preserves_physical`). -/
structure MigRule where
  id          : String := ""
  fromVersion : String
  fromUnit    : String
  toVersion   : String
  toUnit      : String
  kind        : String := ""
  deriving Repr

namespace MigRule

def fromKey (r : MigRule) : String := s!"{r.fromVersion}|{r.fromUnit}"

def toKey (r : MigRule) : String := s!"{r.toVersion}|{r.toUnit}"

def fromJson (j : JVal) : Except String MigRule := do
  let fv ← match j.getStr? "from_version" with
    | some v => pure v | none => .error "migration rule missing `from_version`"
  let fu ← match j.getStr? "from_unit" with
    | some v => pure v | none => .error "migration rule missing `from_unit`"
  let tv ← match j.getStr? "to_version" with
    | some v => pure v | none => .error "migration rule missing `to_version`"
  let tu ← match j.getStr? "to_unit" with
    | some v => pure v | none => .error "migration rule missing `to_unit`"
  let id := (j.getStr? "id").getD ""
  let kind := (j.getStr? "kind").getD ""
  pure { id, fromVersion := fv, fromUnit := fu, toVersion := tv, toUnit := tu, kind }

end MigRule

/-- Both dictionary editions plus the migration table, all resident. -/
structure VersionSet where
  v1        : Dict
  v2        : Dict
  migration : List MigRule
  deriving Repr

namespace VersionSet

/-- Select the dictionary that issued a certificate.  Old certificates are
judged ONLY by their own attribution — there is no silent fallback to v2. -/
def ofVersion (vs : VersionSet) (v : String) : Option Dict :=
  if v == vs.v1.version then some vs.v1
  else if v == vs.v2.version then some vs.v2
  else none

def otherOf (vs : VersionSet) (v : String) : Option Dict :=
  if v == vs.v1.version then some vs.v2
  else if v == vs.v2.version then some vs.v1
  else none

def ruleFor? (vs : VersionSet) (version unit : String) : Option MigRule :=
  let key := s!"{version}|{unit}"
  vs.migration.find? fun r => r.fromKey == key

/-- Load the standard layout `DIR/units-v1.json`, `DIR/units-v2.json`,
`DIR/migration.json` (the migration table is optional for verification). -/
def loadDir (dir : System.FilePath) (needMigration : Bool) : IO (Except String VersionSet) := do
  let r1 ← Dict.load (dir / "units-v1.json")
  match r1 with
  | .error e => return .error e
  | .ok v1 =>
    let r2 ← Dict.load (dir / "units-v2.json")
    match r2 with
    | .error e => return .error e
    | .ok v2 =>
      let mut rules : List MigRule := []
      let migPath := dir / "migration.json"
      let migExists ← migPath.pathExists
      if migExists then
        let text ← IO.FS.readFile migPath
        match JsonMini.parse text with
        | .error e => return .error s!"{migPath}: JSON parse error: {e}"
        | .ok j =>
          let ruleJs := (j.get? "rules").bind JVal.asArr |>.getD []
          for rj in ruleJs do
            match MigRule.fromJson rj with
            | .error e => return .error s!"{migPath}: {e}"
            | .ok r => rules := r :: rules
      else if needMigration then
        return .error s!"missing migration table {migPath}"
      let vs : VersionSet := { v1, v2, migration := rules.reverse }
      -- Validate that every rule references existing editions/units.
      for r in vs.migration do
        match vs.ofVersion r.fromVersion with
        | none => return .error s!"rule {r.id}: unknown source version `{r.fromVersion}`"
        | some d => if (d.find? r.fromUnit).isNone then
            return .error s!"rule {r.id}: source unit `{r.fromUnit}` absent from {r.fromVersion}"
        match vs.ofVersion r.toVersion with
        | none => return .error s!"rule {r.id}: unknown target version `{r.toVersion}`"
        | some d => if (d.find? r.toUnit).isNone then
            return .error s!"rule {r.id}: target unit `{r.toUnit}` absent from {r.toVersion}"
      pure (.ok vs)

end VersionSet

end UnitCert
