import UnitCert.Convert

/-!
# `UnitCert.Engine` — pure certificate verification and migration

The functions here are total and side-effect free: a malformed or unknown item
produces an `error` result instead of throwing, so a batch can continue with
the remaining records.  The streaming driver lives in `UnitCert.Batch`.
-/

namespace UnitCert

/-! ## Verification result -/

structure CrossInfo where
  otherVersion   : String
  unit           : String
  scaleEqual     : Bool
  conflict       : Bool
  naiveCanonical : Q
  naiveStatus    : Option String := none
  deriving Repr

structure VResult where
  line        : Nat
  id          : Option String
  status      : String          -- valid | invalid | converted | error
  code        : String
  version     : Option String := none
  unit        : Option String := none
  valueText   : Option String := none
  factorText  : Option String := none
  dimension   : Option String := none
  canonical   : Option Q := none
  expected    : Option Q := none
  tolerance   : Q := Q.zero
  difference  : Option Q := none
  cross       : Option CrossInfo := none
  message     : String := ""

namespace VResult

def err (line : Nat) (id : Option String) (code message : String)
    (version : Option String := none) (unit : Option String := none) : VResult :=
  { line, id, status := "error", code, message, version, unit }

def toJson (r : VResult) : JVal :=
  let qj : Option Q → JVal := fun
    | some q => .str (qstr q)
    | none => .null
  let crossJ : JVal :=
    match r.cross with
    | none => .null
    | some c =>
      .obj [
        ("other_version", .str c.otherVersion),
        ("unit", .str c.unit),
        ("same_name", .bool true),
        ("scale_equal", .bool c.scaleEqual),
        ("conflict", .bool c.conflict),
        ("naive_canonical", .str (qstr c.naiveCanonical)),
        ("naive_verdict", c.naiveStatus.map .str |>.getD .null)
      ]
  .obj [
    ("line", .num (toString r.line)),
    ("id", r.id.map .str |>.getD .null),
    ("status", .str r.status),
    ("code", .str r.code),
    ("version", r.version.map .str |>.getD .null),
    ("unit", r.unit.map .str |>.getD .null),
    ("value", r.valueText.map .str |>.getD .null),
    ("factor", r.factorText.map .str |>.getD .null),
    ("dimension", r.dimension.map .str |>.getD .null),
    ("canonical", qj r.canonical),
    ("expected", qj r.expected),
    ("tolerance", .str (qstr r.tolerance)),
    ("difference", qj r.difference),
    ("cross_version", crossJ),
    ("message", .str r.message)
  ]

end VResult

/-- Compute the cross-edition shadow for a certificate's unit: if the same
abbreviation exists in the OTHER loaded dictionary, compute what the quantity
would be under that edition's scale.  This is audit-only; it never influences
the verdict, which always uses the certificate's own attribution. -/
def crossInfo? (vs : VersionSet) (certVersion : String) (u : UnitDef)
    (q : Q) (expected : Option Q) (tol : Q) : Option CrossInfo :=
  match vs.otherOf certVersion with
  | none => none
  | some od =>
    match od.find? u.code with
    | none => none
    | some ou =>
      let scaleEqual := Q.beq u.factor ou.factor
      let naive := canonicalValue q ou
      let naiveStatus :=
        expected.map fun e =>
          match compareExact naive e tol with
          | .within => "valid"
          | .mismatch => "invalid"
      some {
        otherVersion := od.version
        unit := u.code
        scaleEqual
        conflict := !scaleEqual
        naiveCanonical := naive
        naiveStatus
      }

/-- Verify one parsed certificate record.  Every bad input yields an `error`
`VResult`; nothing here aborts the batch. -/
def verifyJ (vs : VersionSet) (line : Nat) (j : JVal) : VResult :=
  let id := j.getStr? "id"
  let fail := fun (code msg : String) (v u : Option String) =>
    VResult.err line id code msg v u
  match j.getStr? "version" with
  | none => fail "missing_version" "record has no string `version` attribution" none none
  | some v =>
    match vs.ofVersion v with
    | none =>
      fail "unknown_version"
        s!"attributed dictionary version `{v}` is not loaded; the certificate is judged by its own edition only"
        (some v) none
    | some d =>
      match j.getStr? "unit" with
      | none => fail "missing_unit" s!"record (version {v}) has no string `unit`" (some v) none
      | some ucode =>
        match d.find? ucode with
        | none =>
          fail "unknown_unit"
            s!"unit `{ucode}` is not defined in the attributed dictionary {v} (it is not looked up in another edition)"
            (some v) (some ucode)
        | some u =>
          match j.getStr? "value" with
          | none => fail "missing_value" s!"certificate {id.getD (toString line)} has no `value`" (some v) (some ucode)
          | some vtext =>
            match Q.parse vtext with
            | none =>
              fail "bad_rational" s!"value `{vtext}` is not an exact rational (use e.g. 3, 1/3, 0.5)" (some v) (some ucode)
            | some q =>
              match j.getStr? "dim" with
              | some dim =>
                if dim != u.dim then
                  fail "dimension_mismatch"
                    s!"record declares dimension `{dim}` but unit `{ucode}` in {v} has dimension `{u.dim}`"
                    (some v) (some ucode)
                else verifyOk vs line id j v d u ucode vtext q
              | none => verifyOk vs line id j v d u ucode vtext q

where
  verifyOk (vs : VersionSet) (line : Nat) (id : Option String) (j : JVal)
      (v : String) (_d : Dict) (u : UnitDef) (ucode vtext : String) (q : Q) : VResult :=
    let canonical := canonicalValue q u
    let tolRaw := j.getStr? "tolerance"
    let tolParsed := tolRaw.bind Q.parse
    let tol := tolParsed.getD Q.zero
    let tolBad := tolRaw.isSome && tolParsed.isNone
    match j.getStr? "expected" with
    | some etext =>
      match Q.parse etext with
      | none =>
        { VResult.err line id "bad_expected" s!"expected `{etext}` is not an exact rational"
            (some v) (some ucode) with
          valueText := some vtext, factorText := some (qstr u.factor),
          dimension := some u.dim, canonical := some canonical }
      | some expected =>
        if tolBad then
          { VResult.err line id "bad_tolerance" "`tolerance` is not an exact rational"
              (some v) (some ucode) with
            valueText := some vtext, factorText := some (qstr u.factor),
            dimension := some u.dim, canonical := some canonical, expected := some expected }
        else
          let cmp := compareExact canonical expected tol
          let diff := Q.sub canonical expected
          let cross := crossInfo? vs v u q expected tol
          match cmp with
          | .within =>
            let code := if Q.beq tol Q.zero && Q.beq canonical expected then "exact_match"
                        else "within_tolerance"
            { line, id, status := "valid", code, version := some v, unit := some ucode,
              valueText := some vtext, factorText := some (qstr u.factor),
              dimension := some u.dim, canonical := some canonical, expected := some expected,
              tolerance := tol, difference := some diff, cross := cross,
              message := if code == "exact_match" then "exact rational comparison passed"
                         else "within declared rational tolerance" }
          | .mismatch =>
            { line, id, status := "invalid", code := if Q.beq tol Q.zero then "exact_mismatch" else "tolerance_exceeded",
              version := some v, unit := some ucode, valueText := some vtext,
              factorText := some (qstr u.factor), dimension := some u.dim,
              canonical := some canonical, expected := some expected, tolerance := tol,
              difference := some diff, cross := cross,
              message := s!"canonical {qstr canonical} != expected {qstr expected} (exact rational)" }
    | none =>
      let cross := crossInfo? vs v u q none Q.zero
      { line, id, status := "converted", code := "converted", version := some v,
        unit := some ucode, valueText := some vtext, factorText := some (qstr u.factor),
        dimension := some u.dim, canonical := some canonical, expected := none,
        tolerance := Q.zero, difference := none, cross := cross,
        message := "no `expected` field; exact canonical quantity computed" }

/-- Verify one raw JSONL line.  A parse failure is itself a recorded bad item
(`bad_json`) so the caller can keep the stream going. -/
def verifyLine (vs : VersionSet) (line : Nat) (raw : String) : VResult :=
  match JsonMini.parse raw with
  | .error e => VResult.err line none "bad_json" s!"JSON parse failed: {e}"
  | .ok j => verifyJ vs line j

/-! ## Migration result -/

structure MResult where
  line           : Nat
  id             : Option String
  status         : String          -- migrated | error
  code           : String
  sourceVersion  : Option String := none
  sourceUnit     : Option String := none
  sourceValue    : Option String := none
  targetVersion  : Option String := none
  targetUnit     : Option String := none
  value          : Option String := none   -- emitted (possibly rounded) value
  exactValue     : Option String := none
  rounding       : String := "exact"
  canonical      : Option Q := none
  ruleId         : Option String := none
  collisionWith   : Option String := none
  collisionCanon : Option String := none
  message        : String := ""

namespace MResult

def err (line : Nat) (id : Option String) (code message : String)
    (sv su : Option String) : MResult :=
  { line, id, status := "error", code, message, sourceVersion := sv, sourceUnit := su }

def toJson (m : MResult) : JVal :=
  let qj : Option Q → JVal := fun
    | some q => .str (qstr q)
    | none => .null
  .obj [
    ("line", .num (toString m.line)),
    ("id", m.id.map .str |>.getD .null),
    ("status", .str m.status),
    ("code", .str m.code),
    ("source_version", m.sourceVersion.map .str |>.getD .null),
    ("source_unit", m.sourceUnit.map .str |>.getD .null),
    ("source_value", m.sourceValue.map .str |>.getD .null),
    ("target_version", m.targetVersion.map .str |>.getD .null),
    ("target_unit", m.targetUnit.map .str |>.getD .null),
    ("value", m.value.map .str |>.getD .null),
    ("exact_value", m.exactValue.map .str |>.getD .null),
    ("rounding", .str m.rounding),
    ("canonical", qj m.canonical),
    ("rule_id", m.ruleId.map .str |>.getD .null),
    ("collision_with", m.collisionWith.map .str |>.getD .null),
    ("collision_canonical", m.collisionCanon.map .str |>.getD .null),
    ("message", .str m.message)
  ]

end MResult

/-- Migrate one certificate through the authorized rule table, preserving the
physical quantity by exact rescaling.  `collision?` is supplied by the batch
tracker for rounded runs (key → first record sharing the rounded output key). -/
def migrateJ (vs : VersionSet) (mode : RoundMode) (line : Nat) (j : JVal)
    (collision? : Option (String × String)) : MResult :=
  let id := j.getStr? "id"
  let merr := fun (code msg : String) (sv su : Option String) =>
    MResult.err line id code msg sv su
  match j.getStr? "version" with
  | none => merr "missing_version" "record has no `version` attribution" none none
  | some v =>
    match vs.ofVersion v with
    | none => merr "unknown_version"
        s!"source edition `{v}` is not loaded; migration refuses to guess attribution"
        (some v) none
    | some d =>
      match j.getStr? "unit" with
      | none => merr "missing_unit" s!"record (version {v}) has no `unit`" (some v) none
      | some ucode =>
        match d.find? ucode with
        | none => merr "unknown_unit"
            s!"unit `{ucode}` is not defined in source dictionary {v}" (some v) (some ucode)
        | some u =>
          match j.getStr? "value" with
          | none => merr "missing_value" "record has no `value`" (some v) (some ucode)
          | some vtext =>
            match Q.parse vtext with
            | none => merr "bad_rational"
                s!"value `{vtext}` is not an exact rational" (some v) (some ucode)
            | some q =>
              let canonical := canonicalValue q u
              match vs.ruleFor? v ucode with
              | none =>
                -- Distinguish the dangerous display-only same-name conflict.
                let conflict := match vs.v2.find? ucode with
                  | some ou => !Q.beq u.factor ou.factor && v == vs.v1.version
                  | none => match vs.v1.find? ucode with
                    | some ou => !Q.beq u.factor ou.factor && v == vs.v2.version
                    | none => false
                let code := if conflict then "same_name_conflict" else "no_migration_rule"
                let msg := if conflict then
                  s!"same abbreviation `{ucode}` exists in both editions with different scales; " ++
                  "no authorized semantic migration rule maps this pairing — refusing to migrate by display name"
                else
                  s!"no migration rule for {v}:{ucode}; the record is skipped and verification of later records continues"
                { MResult.err line id code msg (some v) (some ucode) with
                  sourceValue := some vtext, canonical := some canonical }
              | some rule =>
                match vs.ofVersion rule.toVersion with
                | none => merr "bad_rule" s!"rule {rule.id} targets unknown version {rule.toVersion}" (some v) (some ucode)
                | some td =>
                  match td.find? rule.toUnit with
                  | none => merr "bad_rule"
                      s!"rule {rule.id} targets missing unit {rule.toUnit} in {rule.toVersion}"
                      (some v) (some ucode)
                  | some tu =>
                    let exact := convertToUnit q u tu
                    let emitted := RoundMode.apply mode exact
                    let collisionWith := collision?.map (·.1)
                    let collisionCanon := collision?.map (·.2)
                    { line, id, status := "migrated", code := "migrated",
                      sourceVersion := some v, sourceUnit := some ucode,
                      sourceValue := some vtext, targetVersion := some rule.toVersion,
                      targetUnit := some rule.toUnit,
                      value := some (qstr emitted), exactValue := some (qstr exact),
                      rounding := mode.name, canonical := some canonical,
                      ruleId := if rule.id.isEmpty then none else some rule.id,
                      collisionWith, collisionCanon,
                      message :=
                        if mode == .exact then
                          "exact rational migration preserves the canonical physical quantity"
                        else
                          s!"migrated with `{mode.name}` integer rounding; exact value retained in `exact_value`" }

/-- Raw-line migration entry point (parse errors become error results). -/
def migrateLine (vs : VersionSet) (mode : RoundMode) (line : Nat) (raw : String)
    (collision? : Option (String × String)) : MResult :=
  match JsonMini.parse raw with
  | .error e => MResult.err line none "bad_json" s!"JSON parse failed: {e}" none none
  | .ok j => migrateJ vs mode line j collision?

end UnitCert
