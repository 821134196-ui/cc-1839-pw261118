import UnitCert.Convert

/-!
# `UnitCert.Proofs` — rational equivalence across dictionary versions

The central claim of the task: a *legal* version migration rescales the numeric
value by the exact ratio of the two editions' rational scales while preserving
the physical quantity.  For a quantity `q` in a unit with scale `sFrom` and a
target unit with scale `sTo` (`sTo ≠ 0`),

    convertQ q sFrom sTo = q * sFrom / sTo

and the theorem `convert_preserves_physical` proves, using cross-multiplication
equality `Q.Eq`, that

    (q * sFrom / sTo) * sTo  ~=  q * sFrom

where `~=` is exact rational equality.  The proof is constructive over `Int`
products (no floating point, no `sorry`, no axioms beyond the standard Lean
kernel axioms).

The module also links the executable checker to the same relation:
`Q.beq a b = true ↔ Q.Eq a b`, and `exactAccepts` accepts exactly the records
whose canonical quantity equals the declared expectation.
-/

namespace UnitCert.Proofs

open UnitCert

/-! ## Basic properties of the cross-multiplication equality -/

theorem eq_refl (a : Q) : Q.Eq a a := rfl

theorem eq_symm {a b : Q} (h : Q.Eq a b) : Q.Eq b a := h.symm

/-- Cross-multiplication equality is a congruence for multiplication. -/
theorem mul_eq {a b c d : Q} (h1 : Q.Eq a b) (h2 : Q.Eq c d) :
    Q.Eq (Q.mul a c) (Q.mul b d) := by
  have e1 : a.num * (b.den : Int) = b.num * (a.den : Int) := h1
  have e2 : c.num * (d.den : Int) = d.num * (c.den : Int) := h2
  unfold Q.Eq Q.mul
  rw [Int.ofNat_mul b.den d.den, Int.ofNat_mul a.den c.den]
  have L : (a.num * c.num) * ((b.den : Int) * (d.den : Int)) =
      (a.num * (b.den : Int)) * (c.num * (d.den : Int)) := by ac_rfl
  have R : (b.num * d.num) * ((a.den : Int) * (c.den : Int)) =
      (b.num * (a.den : Int)) * (d.num * (c.den : Int)) := by ac_rfl
  rw [L, R, e1, e2]

theorem mul_comm_eq (a b : Q) : Q.Eq (Q.mul a b) (Q.mul b a) := by
  unfold Q.Eq Q.mul
  rw [Int.ofNat_mul b.den a.den, Int.ofNat_mul a.den b.den]
  ac_rfl

theorem mul_one_eq (a : Q) : Q.Eq (Q.mul a Q.one) a := by
  unfold Q.Eq Q.mul Q.one
  dsimp only
  simp only [Int.ofNat_mul, Int.mul_one, Int.one_mul]
  ac_rfl

/-- `a * a⁻¹` is rationally equal to one for every nonzero `a`. -/
theorem inv_mul_cancel (a : Q) (ha : a.num ≠ 0) :
    Q.Eq (Q.mul a (Q.inv a)) Q.one := by
  unfold Q.Eq Q.mul Q.inv Q.one
  by_cases hz : a.num = 0
  · exact absurd hz ha
  · by_cases hneg : a.num < 0
    · -- a.num < 0: inverse is ⟨-↑a.den, a.num.natAbs⟩
      have hna : (a.num.natAbs : Int) = -a.num := by
        have h1 := Int.natAbs_of_nonneg (show (0 : Int) ≤ -a.num by omega)
        have h2 := Int.natAbs_neg a.num
        rw [← h2]
        exact h1
      rw [if_neg hz, if_pos hneg]
      dsimp only
      simp only [Int.ofNat_mul, hna, Int.mul_one, Int.one_mul,
        Int.neg_mul, Int.mul_neg, Int.neg_neg]
      ac_rfl
    · -- a.num > 0
      have hna : (a.num.natAbs : Int) = a.num :=
        Int.natAbs_of_nonneg (by omega)
      rw [if_neg hz, if_neg hneg]
      dsimp only
      simp only [Int.ofNat_mul, hna, Int.mul_one, Int.one_mul]
      ac_rfl

/-- The headline migration invariant for a *positive* target scale — the case
used by every shipped dictionary factor (all scales are positive rationals
validated at load time).  Exact rescaling across editions preserves the
physical quantity. -/
theorem convert_preserves_physical_pos (q sFrom sTo : Q) (hpos : 0 < sTo.num) :
    Q.Eq (Q.mul (convertQ q sFrom sTo) sTo) (Q.mul q sFrom) := by
  have hst : sTo.num ≠ 0 := by omega
  have hnneg : ¬(sTo.num < 0) := by omega
  have hna : (sTo.num.natAbs : Int) = sTo.num :=
    Int.natAbs_of_nonneg (by omega)
  unfold convertQ Q.div Q.Eq Q.mul Q.inv
  rw [if_neg hst, if_neg hnneg]
  dsimp only
  simp only [Int.ofNat_mul, hna]
  ac_rfl

/-- The headline migration invariant for *any* nonzero target scale, including
the sign-general case.  `hst` is the target scale's numerator non-zero
condition, which every dictionary factor satisfies (factors are positive). -/
theorem convert_preserves_physical (q sFrom sTo : Q) (hst : sTo.num ≠ 0) :
    Q.Eq (Q.mul (convertQ q sFrom sTo) sTo) (Q.mul q sFrom) := by
  by_cases hpos : 0 < sTo.num
  · exact convert_preserves_physical_pos q sFrom sTo hpos
  · -- sTo.num < 0 (the only remaining possibility under hst)
    have hneg : sTo.num < 0 := by omega
    have hnz : ¬(sTo.num = 0) := hst
    have hna : (sTo.num.natAbs : Int) = -sTo.num := by
      have h1 := Int.natAbs_of_nonneg (show (0 : Int) ≤ -sTo.num by omega)
      have h2 := Int.natAbs_neg sTo.num
      rw [← h2]
      exact h1
    unfold convertQ Q.div Q.Eq Q.mul Q.inv
    rw [if_neg hnz, if_pos hneg]
    dsimp only
    simp only [Int.ofNat_mul, hna, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    ac_rfl

/-- Vocabulary-facing corollary: a legal migration from an old edition scale
`oldScale` to a new edition scale `newScale` preserves the canonical physical
quantity `q * oldScale` exactly. -/
theorem legal_migration_equivalent (q oldScale newScale : Q)
    (hNew : newScale.num ≠ 0) :
    Q.Eq (Q.mul (convertQ q oldScale newScale) newScale) (Q.mul q oldScale) :=
  convert_preserves_physical q oldScale newScale hNew

/-! ## Executable comparison agrees with the proof relation -/

theorem beq_iff_eq (a b : Q) : Q.beq a b = true ↔ Q.Eq a b := by
  unfold Q.beq Q.Eq
  exact _root_.beq_iff_eq

/-- The exact verifier's accept decision (zero tolerance) is precisely rational
equality between the canonical physical quantity and the declared expectation. -/
def exactAccepts (canonical expected : Q) : Bool := Q.beq canonical expected

theorem exactAccepts_sound (canonical expected : Q) :
    exactAccepts canonical expected = true ↔ Q.Eq canonical expected :=
  beq_iff_eq canonical expected

/-- For positive dictionary factors (the real setting), the scale numerator is
never zero. -/
theorem positive_factor_num_ne_zero (f : Q) (hpos : 0 < f.num) : f.num ≠ 0 := by
  omega

#print axioms UnitCert.Proofs.convert_preserves_physical
#print axioms UnitCert.Proofs.convert_preserves_physical_pos
#print axioms UnitCert.Proofs.exactAccepts_sound

end UnitCert.Proofs
