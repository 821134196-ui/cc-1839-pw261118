import UnitCert.Q
import UnitCert.Dict

/-!
# `UnitCert.Convert` — exact conversion and the verification decision

All arithmetic is exact `Q` rational arithmetic.  For a unit with scale `s`
(`1 unit = s` canonical units), a certificate quantity `q` has physical value

    canonical(q, u) = q * s

To move `q` from source unit `uS` (scale `sS`) to target unit `uT` (scale `sT`),
the exact target quantity is

    convert(q, uS, uT) = q * sS / sT

and the proof `UnitCert.Proofs.convert_preserves_physical` shows
`convert(q,uS,uT) * sT = q * sS` as rational equivalence: the physical quantity
is preserved across the version change.
-/

namespace UnitCert

/-- Exact physical quantity in the dictionary's canonical dimension unit. -/
def canonicalValue (q : Q) (u : UnitDef) : Q := Q.mul q u.factor

/-- Exact rescaling between two rational scales `sFrom`, `sTo` (in the same
canonical dimension): target value `= q * sFrom / sTo`. -/
def convertQ (q sFrom sTo : Q) : Q :=
  Q.div (Q.mul q sFrom) sTo

/-- Exact rescaling from one dictionary unit to another via their scales. -/
def convertToUnit (q : Q) (src tgt : UnitDef) : Q :=
  convertQ q src.factor tgt.factor

/-- Rounding mode for the optional integer-display migration path.  The
default and the verification path always use `exact`. -/
inductive RoundMode where
  | exact
  | trunc
  | floor
  | nearest
  deriving Repr, BEq, DecidableEq

namespace RoundMode

def parse : String → Option RoundMode
  | "exact"   => some .exact
  | "trunc"   => some .trunc
  | "floor"   => some .floor
  | "nearest" => some .nearest
  | _ => none

def name : RoundMode → String
  | .exact => "exact"
  | .trunc => "trunc"
  | .floor => "floor"
  | .nearest => "nearest"

/-- Apply the chosen integer rounding; `exact` returns the rational unchanged. -/
def apply (m : RoundMode) (q : Q) : Q :=
  match m with
  | .exact => q
  | .trunc   => Q.ofInt (Q.truncZero q)
  | .floor   => Q.ofInt (Q.floor q)
  | .nearest => Q.ofInt (Q.roundNearest q)

end RoundMode

/-- Outcome of exact comparison against a declared expected value. -/
inductive CompareOut where
  | within      -- |canonical - expected| ≤ tolerance
  | mismatch    -- exact value differs beyond tolerance
  deriving Repr, BEq

/-- Exact comparison with an inclusive rational tolerance (default `0`, i.e.
strict equality). -/
def compareExact (canonical expected tolerance : Q) : CompareOut :=
  let diff := Q.sub canonical expected
  if Q.leB (Q.abs diff) tolerance then .within else .mismatch

/-- Render a rational in canonical reduced textual form for output. -/
def qstr (q : Q) : String := Q.format q

end UnitCert
