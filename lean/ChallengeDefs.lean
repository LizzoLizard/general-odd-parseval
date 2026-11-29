/-
  ChallengeDefs.lean: the definitions used in the statements of `Challenge.lean`.

  No imports (Lean core only). This file and `Challenge.lean` are the trusted part:
  a reader only needs to check that these definitions mean what they say.
-/

namespace GeneralOddParsevalChallenge

/-- Boolean vectors `F_2^n`, as functions `Fin n → Bool`. -/
abbrev Vec (n : Nat) := Fin n → Bool

/-- Sign encoding: `false ↦ +1`, `true ↦ -1`. -/
def sign (b : Bool) : Int := if b then -1 else 1

/-- Prepend a coordinate. -/
def consVec {n : Nat} (b : Bool) (v : Vec n) : Vec (n + 1) :=
  fun i => match i with
    | ⟨0, _⟩ => b
    | ⟨k + 1, h⟩ => v ⟨k, Nat.lt_of_succ_lt_succ h⟩

/-- Drop the first coordinate. -/
def tailVec {n : Nat} (v : Vec (n + 1)) : Vec n :=
  fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

/-- Sum of an integer-valued function over all `2^n` vectors of `F_2^n`. -/
def sumVecs : {n : Nat} → (Vec n → Int) → Int
  | 0, g => g (fun i => Fin.elim0 i)
  | _ + 1, g =>
    sumVecs (fun v => g (consVec false v)) +
    sumVecs (fun v => g (consVec true v))

/-- Inner product `a · x` modulo 2. -/
def dot : {n : Nat} → Vec n → Vec n → Bool
  | 0, _, _ => false
  | _ + 1, a, x =>
    xor (a ⟨0, Nat.zero_lt_succ _⟩ && x ⟨0, Nat.zero_lt_succ _⟩)
        (dot (tailVec a) (tailVec x))

/-- Hamming weight `|{x : F(x) = true}|`. -/
def hammingWeight {n : Nat} (F : Vec n → Bool) : Int :=
  sumVecs (fun x => if F x then 1 else 0)

/-- Hamming distance `|{x : F(x) ≠ G(x)}|`. -/
def hammingDist {n : Nat} (F G : Vec n → Bool) : Int :=
  sumVecs (fun x => if F x != G x then 1 else 0)

/-- The affine function `x ↦ (a · x) ⊕ c`. -/
def affine {n : Nat} (a : Vec n) (c : Bool) (x : Vec n) : Bool :=
  xor (dot a x) c

/-- `F` is balanced: it takes the value `true` exactly `2^(n-1)` times. -/
def isBalanced (n : Nat) (F : Vec n → Bool) : Prop :=
  2 * hammingWeight F = (2 : Int) ^ n

/-- `nl(F) ≥ d`: `F` is at Hamming distance at least `d` from every affine function. -/
def hasNonlinearityAtLeast (n : Nat) (F : Vec n → Bool) (d : Int) : Prop :=
  ∀ (a : Vec n) (c : Bool), d ≤ hammingDist F (affine a c)

/-- Walsh–Hadamard transform `W_g(a) = ∑_x g(x) (-1)^(a · x)`. -/
def walsh {n : Nat} (g : Vec n → Int) (a : Vec n) : Int :=
  sumVecs (fun x => g x * sign (dot a x))

/-- Walsh–Hadamard transform of a Boolean function: `W_F(a) = ∑_x (-1)^(F(x) + a · x)`. -/
def walshBool {n : Nat} (F : Vec n → Bool) (a : Vec n) : Int :=
  walsh (fun x => sign (F x)) a

/-- `sqrtStep m = ⌊2^(m-2) · √2⌋` for `m ≥ 2`, computed digit by digit
    (`sqrtStep m` is the largest `q` with `q^2 ≤ 2^(2m-3)`). -/
def sqrtStep : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | m + 1 =>
    let q := sqrtStep m
    if (2 * q + 1) * (2 * q + 1) ≤ 2 ^ (2 * (m + 1) - 3) then 2 * q + 1 else 2 * q

/-- The balanced Parseval peak in dimension `2m + 1`: `4 (sqrtStep m + 1)`. -/
def parsevalBalPeak (m : Nat) : Int := 4 * ((sqrtStep m : Int) + 1)

/-- The balanced Parseval nonlinearity ceiling in dimension `2m + 1`:
    `2^(2m) - parsevalBalPeak m / 2`. -/
def parsevalBalNL (m : Nat) : Int := (2 : Int) ^ (2 * m) - 2 * ((sqrtStep m : Int) + 1)

end GeneralOddParsevalChallenge
