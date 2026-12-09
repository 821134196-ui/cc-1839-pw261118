/-!
# `UnitCert.Q` — exact rational quantities

The benchmark image ships a minimal Lean 4.19 toolchain without the core `Rat`
module and without `norm_num`.  Certificate conversion must be *exact* (the task
forbids floating point and requires rational equivalence proofs), so this module
provides a small, self-contained rational kernel:

* `Q` is a fraction `num / den` with `den > 0` maintained by every constructor.
  Operations produce raw (possibly unreduced) fractions; `Q.norm` reduces for
  display and for canonical output.
* `Q.Eq` is cross-multiplication equality — the semantic equality of rationals.
  It is the relation used by the proofs in `UnitCert.Proofs`.
* `Q.beq` / `Q.ltB` / `Q.leB` are the executable decidable comparisons.
* `Q.parse` accepts `"3"`, `"-2"`, `"1/3"`, `"-2/5"`, `"0.5"`, `"12.50"`.
* `Q.truncZero` / `Q.floor` / `Q.roundNearest` implement the rounding modes used
  by the optional (and explicitly non-exact) migration rounding path and by the
  rounding-collision counterexample.

No floating point is used anywhere in the verification path.
-/

namespace UnitCert

/-- Exact rational number `num / den`; the invariant `den > 0` holds for all
values produced by this module.  Sign is carried by `num`. -/
structure Q where
  num : Int
  den : Nat
  deriving Repr, BEq, DecidableEq

namespace Q

def zero : Q := ⟨0, 1⟩
def one : Q := ⟨1, 1⟩

/-- Construct an integer rational. -/
def ofInt (n : Int) : Q := ⟨n, 1⟩

/-- Raw constructor (denominator must be positive; callers of parsed/scale data
go through `parse` or dictionary loading which validates positivity). -/
def raw (n : Int) (d : Nat) : Q := ⟨n, d⟩

/-- Reduce a fraction by `gcd(|num|, den)`, keeping the denominator positive.
Exact division is used; the sign stays on the numerator. -/
def norm (q : Q) : Q :=
  let g := Nat.gcd q.num.natAbs q.den
  if g == 0 then q
  else ⟨q.num.tdiv (g : Int), q.den / g⟩

def add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den⟩

def sub (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den⟩

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den⟩

def neg (a : Q) : Q := ⟨-a.num, a.den⟩

/-- Reciprocal.  `Q.inv 0 = 0` (total); callers only invert nonzero scales. -/
def inv (a : Q) : Q :=
  if a.num = 0 then zero
  else if a.num < 0 then ⟨-(a.den : Int), a.num.natAbs⟩
  else ⟨(a.den : Int), a.num.natAbs⟩

def div (a b : Q) : Q := mul a (inv b)

instance : Add Q := ⟨add⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Neg Q := ⟨neg⟩
instance : Div Q := ⟨div⟩

/-! ## Exact comparison via cross multiplication (dens are positive) -/

/-- Semantic rational equality: `a.num / a.den = b.num / b.den` iff
`a.num * b.den = b.num * a.den`.  Works for unreduced fractions too. -/
def Eq (a b : Q) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

/-- Executable exact equality (cross multiplication, no normalization needed). -/
def beq (a b : Q) : Bool :=
  (a.num * (b.den : Int)) == (b.num * (a.den : Int))

/-- Executable strict order. -/
def ltB (a b : Q) : Bool :=
  (a.num * (b.den : Int)) < (b.num * (a.den : Int))

/-- Executable non-strict order. -/
def leB (a b : Q) : Bool :=
  (a.num * (b.den : Int)) ≤ (b.num * (a.den : Int))

instance : LT Q := ⟨fun a b => ltB a b = true⟩
instance : LE Q := ⟨fun a b => leB a b = true⟩

/-- Absolute value as a rational. -/
def abs (a : Q) : Q := if a.num < 0 then neg a else a

/-- Truncation toward zero (the common "取整" of an integer display). -/
def truncZero (q : Q) : Int := q.num.tdiv (q.den : Int)

/-- Floor (round down, `⌊q⌋`), correct for negative rationals too. -/
def floor (q : Q) : Int := Int.ediv q.num (q.den : Int)

/-- Round to nearest integer; halves go away from zero. -/
def roundNearest (q : Q) : Int :=
  let t := q.num.tdiv (q.den : Int)
  let r := q.num - t * (q.den : Int)
  if q.num ≥ 0 then
    if 2 * r ≥ (q.den : Int) then t + 1 else t
  else
    if 2 * (-r) ≥ (q.den : Int) then t - 1 else t

/-! ## Parsing and formatting -/

/-- Parse a run of consecutive decimal digits, returning the accumulated value
and the unconsumed tail (starting at the first non-digit).  At least one digit
is required; a leading `0` is handled correctly. -/
private def digitsNat (cs : List Char) : Option (Nat × List Char) :=
  let rec go (acc : Nat) : List Char → Option (Nat × List Char)
    | [] => some (acc, [])
    | c :: rest =>
      if c.isDigit then go (acc * 10 + (c.toNat - '0'.toNat)) rest
      else some (acc, c :: rest)
  match cs with
  | c :: rest =>
    if c.isDigit then go (c.toNat - '0'.toNat) rest
    else none
  | [] => none

/-- Parse an exact rational from its canonical textual form. -/
def parse (s : String) : Option Q :=
  let cs := s.trim.toList
  let (negSign, cs) :=
    match cs with
    | '-' :: rest => (true, rest)
    | '+' :: rest => (false, rest)
    | _ => (false, cs)
  match digitsNat cs with
  | none => none
  | some (n, rest) =>
    let num : Int := if negSign then -(n : Int) else (n : Int)
    match rest with
    | '/' :: rest2 =>
      match digitsNat rest2 with
      | some (d, []) => if d == 0 then none else some (norm ⟨num, d⟩)
      | _ => none
    | '.' :: rest2 =>
      match digitsNat rest2 with
      | some (frac, rest3) =>
        if rest3.isEmpty then
          let k := rest2.length  -- number of fractional digits consumed
          let den := Nat.pow 10 k
          some (norm ⟨num * (den : Int) + (if negSign then -(frac : Int) else (frac : Int)), den⟩)
        else none
      | none => none  -- "1." with no fractional digits is rejected
    | [] => some (norm ⟨num, 1⟩)
    | _ => none

/-- Canonical exact string: integers without denominator, otherwise `num/den`
with a positive denominator and a reduced fraction. -/
def format (q : Q) : String :=
  let r := norm q
  if r.den == 1 then s!"{r.num}" else s!"{r.num}/{r.den}"

instance : ToString Q := ⟨format⟩

/-- Total variant of `parse` for literals already validated (dictionary factors
go through `Dict.fromJson` which handles errors explicitly).  An invalid
literal yields `Q.zero`; callers in the verification pipeline use `parse`
directly and report `bad_rational`. -/
def parseOrZero (s : String) : Q :=
  match parse s with
  | some q => q
  | none => zero

end Q
end UnitCert
