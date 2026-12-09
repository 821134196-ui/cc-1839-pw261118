import UnitCert.Proofs

/-!
# `UnitCert.Counterexamples` — the two required counterexamples

1. **同名异量 (same abbreviation, different quantity).**  Both dictionaries
   define `chi`, but v1 uses `1/3 m` and v2 uses `3/10 m`.  For the old
   certificate `3 chi` the true physical quantity is `1 m`; blindly applying the
   new dictionary yields `9/10 m`.  A certificate whose expected canonical value
   is `9/10` is therefore rejected by the correct attribution-based verifier but
   *accepted* by the naive new-edition check — the exact misjudgment the task
   describes.  The concrete inequalities and the two executable verdicts are
   machine-checked here (`decide` over the exact rational kernel).

2. **取整碰撞 (rounding collision).**  Old unit `rold` has scale `2`, new unit
   `rnew` has scale `5`.  Certificates with integer values `5` and `6` rold have
   distinct physical quantities `10` and `12`, but exact migration to rnew gives
   `2` and `12/5`; truncating to an integer display maps BOTH to `2`.  Exact
   rational comparison keeps them apart; rounding-based comparison collides.

The `#eval` lines print the witness table when the file is elaborated directly
(`lake env lean src/UnitCert/Counterexamples.lean`).
-/

namespace UnitCert.Counterexamples

open UnitCert

/-! ## 1. Same name, different scale: `chi` v1 = 1/3 vs v2 = 3/10 -/

def v1Chi : Q := Q.raw 1 3
def v2Chi : Q := Q.raw 3 10
def three : Q := Q.ofInt 3
def nineTenths : Q := Q.raw 9 10
def oneMeter : Q := Q.one

/-- The old certificate `3 chi (v1)` physically is exactly `1 m`. -/
theorem old_chi_is_one_meter :
    Q.Eq (Q.mul three v1Chi) oneMeter := by
  unfold Q.Eq
  decide

/-- The naive new-dictionary reading of the same record is `9/10 m`. -/
theorem naive_new_chi_is_nine_tenths :
    Q.Eq (Q.mul three v2Chi) nineTenths := by
  unfold Q.Eq
  decide

/-- The two readings are NOT rationally equal: `1 ≠ 9/10`. -/
theorem same_name_different_quantity :
    ¬ Q.Eq (Q.mul three v1Chi) (Q.mul three v2Chi) := by
  unfold Q.Eq
  decide

/-- Headline trap record: expected `9/10` (the wrong-scale result).
Correct v1 attribution verdict: reject (`false`); naive v2 verdict: accept
(`true`). -/
theorem trap_accept_divergence :
    Q.beq (Q.mul three v1Chi) nineTenths = false ∧
    Q.beq (Q.mul three v2Chi) nineTenths = true := by
  constructor <;> decide

/-- The opposite misjudgment direction: an honest old certificate `3 chi` with
expected `1` is accepted by the attributed v1 verifier but rejected by the
naive v2 lookup. -/
theorem trap_reject_divergence :
    Q.beq (Q.mul three v1Chi) oneMeter = true ∧
    Q.beq (Q.mul three v2Chi) oneMeter = false := by
  constructor <;> decide

#eval s!"[cex1] v1 3chi canonical = {qstr (Q.mul three v1Chi)} m; naive v2 3chi = {qstr (Q.mul three v2Chi)} m; correct v1 verdict vs expected 9/10 = {Q.beq (Q.mul three v1Chi) nineTenths} (false=invalid); naive v2 verdict = {Q.beq (Q.mul three v2Chi) nineTenths} (true=accept)"

/-! ## 2. Rounding collision: 5 and 6 `rold` both truncate to `2 rnew` -/

def rold : Q := Q.ofInt 2      -- 1 rold = 2 canonical units
def rnew : Q := Q.ofInt 5      -- 1 rnew = 5 canonical units
def qA : Q := Q.ofInt 5
def qB : Q := Q.ofInt 6

/-- Exact migrated target values: `5*2/5 = 2` and `6*2/5 = 12/5`. -/
def migratedA : Q := convertQ qA rold rnew
def migratedB : Q := convertQ qB rold rnew

theorem migratedA_exact : Q.Eq migratedA (Q.ofInt 2) := by
  unfold Q.Eq migratedA
  decide

theorem migratedB_exact : Q.Eq migratedB (Q.raw 12 5) := by
  unfold Q.Eq migratedB
  decide

/-- Truncation toward zero maps both exact migrated values to integer `2`. -/
theorem trunc_collision : Q.truncZero migratedA = 2 ∧ Q.truncZero migratedB = 2 := by
  constructor <;> decide

/-- Yet the source physical quantities are distinct: `10` vs `12`. -/
theorem physical_quantities_distinct :
    ¬ Q.Eq (Q.mul qA rold) (Q.mul qB rold) := by
  unfold Q.Eq
  decide

/-- Exact comparison distinguishes the two records. -/
theorem exact_check_distinguishes :
    Q.beq (Q.mul qA rold) (Q.mul qB rold) = false := by decide

/-- The legal exact migration itself preserves each physical quantity
(application of the general proof to this witness). -/
theorem collision_migration_still_preserves :
    Q.Eq (Q.mul migratedA rnew) (Q.mul qA rold) ∧
    Q.Eq (Q.mul migratedB rnew) (Q.mul qB rold) :=
  ⟨Proofs.convert_preserves_physical qA rold rnew (by decide),
   Proofs.convert_preserves_physical qB rold rnew (by decide)⟩

#eval s!"[cex2] A: 5 rold -> exact {qstr migratedA} rnew, trunc -> {Q.truncZero migratedA}; physical = {qstr (Q.mul qA rold)}; B: 6 rold -> exact {qstr migratedB} rnew, trunc -> {Q.truncZero migratedB}; physical = {qstr (Q.mul qB rold)}; rounded display collision: {Q.truncZero migratedA == Q.truncZero migratedB}; exact physical equality: {Q.beq (Q.mul qA rold) (Q.mul qB rold)}"

end UnitCert.Counterexamples
