/-
  GeneralOddParseval.lean — Standalone pure-Lean 4.15.0 formalization (ZERO Mathlib,
  ZERO external imports, ZERO sorry, ZERO native_decide, ZERO custom axioms) proving:

    1. Universal discrete-difference divisibility for Boolean Walsh transforms
       (for ALL n, ALL F : F_2^n → Bool, ALL j with j + 1 ≤ n).
    2. Universal Reed–Muller minimum distance (`rm_min_distance`, for ALL n, r).
    3. Unconstrained 2-adic Walsh rigidity (`unconstrained_exact_residue`):
       when the peak B = 2^k(2q+1) satisfies `(B - 2)^2 < 2^n` and the single
       2-adic energy inequality, EVERY (even unbalanced!) Boolean function with
       |W_F| ≤ B has W_F(a) ≡ 2^k (mod 2^(k+1)) everywhere (ZERO-FREE spectrum!).
    4. Balanced Tier-A 2-adic RM Cascade Master Theorem (`balanced_tierA_no_nl`):
       single-inequality exclusion of |W_F| ≤ B for balanced F at any valuation k = v_2(B) ≥ 2.
    5. Balanced Tier-B Hyperplane L-Descent Master Theorem (`balanced_tierB_no_nl`):
       single-inequality exclusion for B ≡ 4 (mod 8) using involutive linear hyperplane shear
       and recursive 2-adic RM cascade inside L = supportXor^⊥.
    6. Unconditional Infinite-Family Theorems (pure-`Nat` irrationality of `√2`):
       - `infinitely_many_odd_beat_balanced_parseval`: for every M, ∃ odd n = 2m + 1 ≥ M
         where NO balanced n-variable Boolean function achieves `parsevalBalNL m`.
       - `infinitely_many_odd_unconstrained_zero_free`: for every M, ∃ odd n = 2m + 1 ≥ M
         where every (even unbalanced!) n-variable Boolean function achieving `parsevalBalNL m`
         has `W_F(a) ≡ 4 (mod 8)` everywhere (completely zero-free Walsh spectrum).
    7. Eleven concrete kernel-verified odd-dimension corollaries:
       n = 7, 9, 13, 17, 27, 29, 33, 35, 37, 39, 41.
    8. Version 3: exact coverage of the two cascades at the balanced Parseval ceiling.
       With b_j = sqrtStep j % 2 (the j-th binary digit of √2):
       - `tierA_exact_criterion`: Tier A applies at the peak iff (P-2)^2 < 2^n iff b_(m+1) = 1;
       - `tierB_exact_criterion`: Tier B applies iff (P-3)^2 < 2^n iff b_(m+1) = 1 or b_(m+2) = 1;
       - `cascade_gain_at_most_two`: no peak B ≥ P + 4 passes either energy inequality;
       - `exact_coverage`: some cascade instance applies iff
         b_(m+1) = 1 or (b_m, b_(m+1), b_(m+2)) = (0, 0, 1);
       - `digit_criterion_beats_balanced_parseval`, `covered_dimension_zero_free`
         (linear-twist argument) and `tierA_dimension_residue`
         (W_F ≡ 2^k mod 2^(k+1) everywhere when b_(m+1) = 1).
-/

namespace GeneralOddParseval

/-! ## Section 0: Pure-`Init` Arithmetic Helpers -/

private theorem int_pow_add (a : Int) (m : Nat) : ∀ k : Nat, a ^ (m + k) = a ^ m * a ^ k
  | 0 => by change a ^ m = a ^ m * 1; rw [Int.mul_one]
  | k + 1 => by
    have : m + (k + 1) = (m + k) + 1 := by omega
    rw [this, Int.pow_succ, int_pow_add a m k, Int.pow_succ, Int.mul_assoc]

private theorem two_pow_pos (k : Nat) : (0 : Int) < (2 : Int) ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Int.pow_succ]; omega

private theorem two_pow_lt_of_lt {a b : Nat} (h : a < b) : (2 : Int) ^ a < (2 : Int) ^ b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [Int.pow_succ]
    by_cases heq : a = b
    · subst heq; have := two_pow_pos a; omega
    · have := ih (by omega); have := two_pow_pos b; omega

private theorem two_pow_dvd_of_le {a b : Nat} (h : a ≤ b) : (2 : Int) ^ a ∣ (2 : Int) ^ b := by
  have : b = a + (b - a) := by omega
  conv => rhs; rw [this, int_pow_add]
  exact ⟨(2 : Int) ^ (b - a), rfl⟩

private theorem dvd_mul_right_of_dvd {a b c : Int} (h : a ∣ b) : a ∣ b * c := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t * c, by rw [ht, Int.mul_assoc]⟩

private theorem lin_energy_eq (N d A C : Int) :
    N * A - (A - C) * d = (N - d) * A + d * C := by
  simp only [Int.sub_mul]
  rw [Int.mul_comm A d, Int.mul_comm C d]
  omega

private theorem lin_energy_sub1_eq (N d A C : Int) :
    N * A - (A - C) * d - C = (N - d) * A + (d - 1) * C := by
  simp only [Int.sub_mul, Int.one_mul]
  rw [Int.mul_comm A d, Int.mul_comm C d]
  omega

private theorem nat_two_pow_pos (k : Nat) : 1 ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have h1 := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h1
    exact h1

private theorem sq_sub_expand (a b : Int) :
    (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_comm b a]
  omega

private theorem sq_add_expand (a b : Int) :
    (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  simp only [Int.add_mul, Int.mul_add, Int.mul_comm b a]
  omega

private theorem sq_le_of_abs_le {z B : Int} (hlo : -B ≤ z) (hhi : z ≤ B) : z * z ≤ B * B := by
  have h := Int.mul_nonneg (show 0 ≤ B - z by omega) (show 0 ≤ B + z by omega)
  simp only [Int.sub_mul, Int.mul_add, Int.mul_comm z B] at h
  omega

/-! ## Section 1: Textbook Definitions & Sum Algebra -/

/-- Boolean vectors `F_2^n`. -/
abbrev Vec (n : Nat) := Fin n → Bool

/-- Sign encoding: `false ↦ +1`, `true ↦ -1`. -/
def sign (b : Bool) : Int := if b then -1 else 1

/-- Zero vector in `F_2^n`. -/
def zeroVec {n : Nat} : Vec n := fun _ => false

/-- Bitwise XOR on `F_2^n`. -/
def xorVec {n : Nat} (a b : Vec n) : Vec n := fun i => xor (a i) (b i)

/-- Standard basis vector `e_p` in `F_2^n`. -/
def basisVec {n : Nat} (p : Fin n) : Vec n := fun i => decide (i = p)

/-- Prepend a Boolean coordinate to a vector in `F_2^n`. -/
def consVec {n : Nat} (b : Bool) (v : Vec n) : Vec (n + 1) :=
  fun i => match i with
    | ⟨0, _⟩ => b
    | ⟨k + 1, h⟩ => v ⟨k, Nat.lt_of_succ_lt_succ h⟩

/-- Drop the first coordinate of a vector in `F_2^(n+1)`. -/
def tailVec {n : Nat} (v : Vec (n + 1)) : Vec n :=
  fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

/-- Computable zero-vector test (avoids any `Decidable` instance on `Fin n → Bool`). -/
def isZeroVec : {n : Nat} → Vec n → Bool
  | 0, _ => true
  | _ + 1, v => !(v ⟨0, Nat.zero_lt_succ _⟩) && isZeroVec (tailVec v)

/-- Sum of an integer-valued function over all `2^n` vectors of `F_2^n`. -/
def sumVecs : {n : Nat} → (Vec n → Int) → Int
  | 0, g => g (fun i => Fin.elim0 i)
  | _ + 1, g =>
    sumVecs (fun v => g (consVec false v)) +
    sumVecs (fun v => g (consVec true v))

/-- Inner product modulo 2 on `F_2^n`. -/
def dot : {n : Nat} → Vec n → Vec n → Bool
  | 0, _, _ => false
  | _ + 1, a, x =>
    xor (a ⟨0, Nat.zero_lt_succ _⟩ && x ⟨0, Nat.zero_lt_succ _⟩)
        (dot (tailVec a) (tailVec x))

/-- Hamming weight `|{x ∈ F_2^n : F(x) = true}|`. -/
def hammingWeight {n : Nat} (F : Vec n → Bool) : Int :=
  sumVecs (fun x => if F x then 1 else 0)

/-- Hamming distance `|{x ∈ F_2^n : F(x) ≠ G(x)}|`. -/
def hammingDist {n : Nat} (F G : Vec n → Bool) : Int :=
  sumVecs (fun x => if F x != G x then 1 else 0)

/-- Affine Boolean function `x ↦ (a · x) ⊕ c`. -/
def affine {n : Nat} (a : Vec n) (c : Bool) (x : Vec n) : Bool :=
  xor (dot a x) c

/-- Balancedness: `2 * hammingWeight F = 2^n`. -/
def isBalanced (n : Nat) (F : Vec n → Bool) : Prop :=
  2 * hammingWeight F = (2 : Int) ^ n

/-- Nonlinearity at least `d`: distance to every affine function is `≥ d`. -/
def hasNonlinearityAtLeast (n : Nat) (F : Vec n → Bool) (d : Int) : Prop :=
  ∀ (a : Vec n) (c : Bool), d ≤ hammingDist F (affine a c)

/-- Walsh–Hadamard transform `W_g(a) = ∑_{x ∈ F_2^n} g(x) (-1)^{a · x}`. -/
def walsh {n : Nat} (g : Vec n → Int) (a : Vec n) : Int :=
  sumVecs (fun x => g x * sign (dot a x))

/-- Walsh–Hadamard transform of a Boolean function `F`. -/
def walshBool {n : Nat} (F : Vec n → Bool) (a : Vec n) : Int :=
  walsh (fun x => sign (F x)) a

/-- Count of points `a ∈ F_2^n` where `g(a)` is odd (`g a % 2 = 1`). -/
def oddCount {n : Nat} (g : Vec n → Int) : Int :=
  sumVecs (fun a => if g a % 2 = 1 then 1 else 0)

/-! ### Elementary `Vec` & `sumVecs` Lemmas -/

private theorem consVec_head {n : Nat} (b : Bool) (v : Vec n) :
    consVec b v ⟨0, Nat.zero_lt_succ n⟩ = b := rfl

private theorem tailVec_cons {n : Nat} (b : Bool) (v : Vec n) :
    tailVec (consVec b v) = v := by
  funext ⟨k, hk⟩; rfl

private theorem tailVec_zeroVec {n : Nat} :
    tailVec (zeroVec : Vec (n + 1)) = (zeroVec : Vec n) := rfl

private theorem consVec_eta {n : Nat} (v : Vec (n + 1)) :
    consVec (v ⟨0, Nat.zero_lt_succ n⟩) (tailVec v) = v := by
  funext ⟨k, hk⟩
  cases k with
  | zero => rfl
  | succ k => rfl

private theorem zeroVec_cons {n : Nat} :
    (zeroVec : Vec (n + 1)) = consVec false zeroVec := by
  funext ⟨k, hk⟩; cases k <;> rfl

private theorem isZeroVec_true_iff : {n : Nat} → (a : Vec n) →
    (isZeroVec a = true ↔ a = zeroVec)
  | 0, a => by
    constructor
    · intro _; funext i; exact Fin.elim0 i
    · intro _; rfl
  | n + 1, a => by
    constructor
    · intro h
      simp only [isZeroVec, Bool.and_eq_true, Bool.not_eq_true'] at h
      have ht := (isZeroVec_true_iff (tailVec a)).mp h.2
      funext ⟨k, hk⟩
      cases k with
      | zero => exact h.1
      | succ k' => exact congrFun ht ⟨k', Nat.lt_of_succ_lt_succ hk⟩
    · intro h; subst h
      simp only [isZeroVec, zeroVec, tailVec_zeroVec, Bool.not_false, Bool.true_and]
      exact (isZeroVec_true_iff (zeroVec : Vec n)).mpr rfl

private theorem isZeroVec_zero {n : Nat} : isZeroVec (zeroVec : Vec n) = true :=
  (isZeroVec_true_iff zeroVec).mpr rfl

private theorem xorVec_cons {n : Nat} (b1 b2 : Bool) (v1 v2 : Vec n) :
    xorVec (consVec b1 v1) (consVec b2 v2) = consVec (xor b1 b2) (xorVec v1 v2) := by
  funext ⟨k, hk⟩
  cases k with
  | zero => rfl
  | succ k => rfl

private theorem xorVec_comm {n : Nat} (a b : Vec n) : xorVec a b = xorVec b a := by
  funext i; exact Bool.xor_comm (a i) (b i)

private theorem xorVec_assoc {n : Nat} (a b c : Vec n) :
    xorVec (xorVec a b) c = xorVec a (xorVec b c) := by
  funext i; exact Bool.xor_assoc (a i) (b i) (c i)

private theorem xorVec_self {n : Nat} (a : Vec n) : xorVec a a = zeroVec := by
  funext i; simp [xorVec, zeroVec]

private theorem xorVec_zero_right {n : Nat} (a : Vec n) : xorVec a zeroVec = a := by
  funext i; simp [xorVec, zeroVec]

private theorem xorVec_zero_left {n : Nat} (a : Vec n) : xorVec zeroVec a = a := by
  funext i; simp [xorVec, zeroVec]

private theorem dot_cons {n : Nat} (b1 b2 : Bool) (v1 v2 : Vec n) :
    dot (consVec b1 v1) (consVec b2 v2) = xor (b1 && b2) (dot v1 v2) := rfl

private theorem dot_zero_left : {n : Nat} → (x : Vec n) → dot zeroVec x = false
  | 0, _ => rfl
  | _ + 1, x => by
    unfold dot
    rw [tailVec_zeroVec, dot_zero_left (tailVec x)]
    rfl

private theorem dot_zero_right : {n : Nat} → (a : Vec n) → dot a zeroVec = false
  | 0, _ => rfl
  | _ + 1, a => by
    unfold dot
    rw [tailVec_zeroVec, dot_zero_right (tailVec a)]
    simp [zeroVec]

private theorem dot_comm : {n : Nat} → (a b : Vec n) → dot a b = dot b a
  | 0, _, _ => rfl
  | _ + 1, a, b => by
    unfold dot
    rw [Bool.and_comm, dot_comm (tailVec a) (tailVec b)]

private theorem dot_xor_left : {n : Nat} → (a b x : Vec n) →
    dot (xorVec a b) x = xor (dot a x) (dot b x)
  | 0, _, _, _ => rfl
  | _ + 1, a, b, x => by
    have ih := dot_xor_left (tailVec a) (tailVec b) (tailVec x)
    have ht : tailVec (xorVec a b) = xorVec (tailVec a) (tailVec b) := rfl
    unfold dot
    rw [ht, ih]
    change xor (xor (a ⟨0, Nat.zero_lt_succ _⟩) (b ⟨0, Nat.zero_lt_succ _⟩) && x ⟨0, Nat.zero_lt_succ _⟩)
               (xor (dot (tailVec a) (tailVec x)) (dot (tailVec b) (tailVec x))) =
           xor (xor (a ⟨0, Nat.zero_lt_succ _⟩ && x ⟨0, Nat.zero_lt_succ _⟩) (dot (tailVec a) (tailVec x)))
               (xor (b ⟨0, Nat.zero_lt_succ _⟩ && x ⟨0, Nat.zero_lt_succ _⟩) (dot (tailVec b) (tailVec x)))
    cases a ⟨0, Nat.zero_lt_succ _⟩ <;> cases b ⟨0, Nat.zero_lt_succ _⟩ <;>
      cases x ⟨0, Nat.zero_lt_succ _⟩ <;> cases dot (tailVec a) (tailVec x) <;>
      cases dot (tailVec b) (tailVec x) <;> rfl

private theorem dot_xor_right {n : Nat} (a x y : Vec n) :
    dot a (xorVec x y) = xor (dot a x) (dot a y) := by
  rw [dot_comm, dot_xor_left, dot_comm x a, dot_comm y a]

private theorem dot_basisVec : {n : Nat} → (a : Vec n) → (p : Fin n) →
    dot a (basisVec p) = a p
  | 0, _, p => Fin.elim0 p
  | m + 1, a, ⟨0, hk⟩ => by
    have h0 : basisVec ⟨0, hk⟩ ⟨0, Nat.zero_lt_succ m⟩ = true := by simp [basisVec]
    have ht : tailVec (basisVec ⟨0, hk⟩) = (zeroVec : Vec m) := by
      funext ⟨j, hj⟩
      have hne : (⟨j + 1, Nat.succ_lt_succ hj⟩ : Fin (m + 1)) ≠ ⟨0, hk⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      simp only [tailVec, basisVec, zeroVec, hne, decide_false]
    unfold dot
    rw [h0, ht, dot_zero_right, Bool.and_true, Bool.xor_false]
  | m + 1, a, ⟨k + 1, hk⟩ => by
    have h0 : basisVec ⟨k + 1, hk⟩ ⟨0, Nat.zero_lt_succ m⟩ = false := by
      have hne : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ ⟨k + 1, hk⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      simp only [basisVec, hne, decide_false]
    have ht : tailVec (basisVec ⟨k + 1, hk⟩) = basisVec ⟨k, Nat.lt_of_succ_lt_succ hk⟩ := by
      funext ⟨j, hj⟩; simp [tailVec, basisVec, Fin.ext_iff]
    unfold dot
    rw [h0, ht, Bool.and_false, Bool.false_xor]
    exact dot_basisVec (tailVec a) ⟨k, Nat.lt_of_succ_lt_succ hk⟩

private theorem sign_xor (b c : Bool) : sign (xor b c) = sign b * sign c := by
  cases b <;> cases c <;> rfl

private theorem sign_sq (b : Bool) : sign b * sign b = 1 := by
  cases b <;> rfl

private theorem sumVecs_congr : {n : Nat} → {f g : Vec n → Int} →
    (∀ x, f x = g x) → sumVecs f = sumVecs g
  | 0, _, _, h => h _
  | _ + 1, _, _, h => by
    simp only [sumVecs]
    rw [sumVecs_congr (fun v => h (consVec false v)),
        sumVecs_congr (fun v => h (consVec true v))]

private theorem sumVecs_add : {n : Nat} → (f g : Vec n → Int) →
    sumVecs (fun x => f x + g x) = sumVecs f + sumVecs g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    simp only [sumVecs, sumVecs_add]
    omega

private theorem sumVecs_sub : {n : Nat} → (f g : Vec n → Int) →
    sumVecs (fun x => f x - g x) = sumVecs f - sumVecs g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    simp only [sumVecs, sumVecs_sub]
    omega

private theorem sumVecs_mul_left : {n : Nat} → (c : Int) → (f : Vec n → Int) →
    sumVecs (fun x => c * f x) = c * sumVecs f
  | 0, _, _ => rfl
  | _ + 1, c, f => by
    simp only [sumVecs, sumVecs_mul_left, Int.mul_add]

private theorem sumVecs_const : {n : Nat} → (c : Int) →
    sumVecs (n := n) (fun _ => c) = (2 : Int) ^ n * c
  | 0, c => by simp [sumVecs]
  | n + 1, c => by
    simp only [sumVecs, sumVecs_const, Int.pow_succ]
    rw [Int.mul_comm ((2 : Int) ^ n) 2, Int.mul_assoc]
    omega

private theorem sumVecs_mono : {n : Nat} → {f g : Vec n → Int} →
    (∀ x, f x ≤ g x) → sumVecs f ≤ sumVecs g
  | 0, _, _, h => h _
  | _ + 1, _, _, h =>
    Int.add_le_add (sumVecs_mono (fun v => h (consVec false v)))
                   (sumVecs_mono (fun v => h (consVec true v)))

private theorem sumVecs_delta_zero : {n : Nat} → (c : Int) →
    sumVecs (n := n) (fun a => if isZeroVec a then c else 0) = c
  | 0, c => by simp [sumVecs, isZeroVec]
  | n + 1, c => by
    simp only [sumVecs]
    have s1 : sumVecs (fun v : Vec n => if isZeroVec (consVec false v) then c else 0) =
        sumVecs (fun v : Vec n => if isZeroVec v then c else 0) :=
      sumVecs_congr (fun v => rfl)
    have s2 : sumVecs (fun v : Vec n => if isZeroVec (consVec true v) then c else 0) =
        sumVecs (n := n) (fun _ => (0 : Int)) :=
      sumVecs_congr (fun v => rfl)
    rw [s1, s2, sumVecs_delta_zero c, sumVecs_const]
    simp

private theorem sumVecs_xor_shift : {n : Nat} → (d : Vec n) → (f : Vec n → Int) →
    sumVecs (fun x => f (xorVec x d)) = sumVecs f
  | 0, _, f => by
    simp only [sumVecs]
    congr 1; funext i; exact Fin.elim0 i
  | _ + 1, d, f => by
    simp only [sumVecs]
    have hcons : ∀ b (v : Vec _),
        xorVec (consVec b v) d =
          consVec (xor b (d ⟨0, Nat.zero_lt_succ _⟩)) (xorVec v (tailVec d)) := by
      intro b v
      conv => lhs; rw [← consVec_eta d, xorVec_cons]
    cases hd : d ⟨0, Nat.zero_lt_succ _⟩
    · simp only [hcons, hd, Bool.xor_false]
      rw [sumVecs_xor_shift (tailVec d) (fun v => f (consVec false v)),
          sumVecs_xor_shift (tailVec d) (fun v => f (consVec true v))]
    · have hf : ∀ v, f (xorVec (consVec false v) d) = f (consVec true (xorVec v (tailVec d))) := by
        intro v; rw [hcons, hd]; rfl
      have ht : ∀ v, f (xorVec (consVec true v) d) = f (consVec false (xorVec v (tailVec d))) := by
        intro v; rw [hcons, hd]; rfl
      rw [sumVecs_congr hf, sumVecs_congr ht,
          sumVecs_xor_shift (tailVec d) (fun v => f (consVec true v)),
          sumVecs_xor_shift (tailVec d) (fun v => f (consVec false v)),
          Int.add_comm]

/-! ### Walsh Transform: Parseval, Balance, Nonlinearity -/

private theorem walsh_cons {n : Nat} (g : Vec (n + 1) → Int) (b : Bool) (a : Vec n) :
    walsh g (consVec b a) =
      walsh (fun v => g (consVec false v)) a +
      sign b * walsh (fun v => g (consVec true v)) a := by
  simp only [walsh, sumVecs]
  congr 1
  · apply sumVecs_congr; intro v
    rw [dot_cons]; simp [Bool.and_false, Bool.false_xor]
  · rw [← sumVecs_mul_left]
    apply sumVecs_congr; intro v
    rw [dot_cons, Bool.and_true, sign_xor]
    simp only [Int.mul_assoc, Int.mul_left_comm]

/-- Parseval's identity for arbitrary integer tables on `F_2^n`. -/
theorem walsh_parseval : {n : Nat} → (g : Vec n → Int) →
    sumVecs (fun a => walsh g a * walsh g a) = (2 : Int) ^ n * sumVecs (fun x => g x * g x)
  | 0, g => by simp [sumVecs, walsh, dot, sign]
  | n + 1, g => by
    let g0 : Vec n → Int := fun v => g (consVec false v)
    let g1 : Vec n → Int := fun v => g (consVec true v)
    have hstep : ∀ a : Vec n,
        walsh g (consVec false a) * walsh g (consVec false a) +
        walsh g (consVec true a) * walsh g (consVec true a) =
        2 * (walsh g0 a * walsh g0 a + walsh g1 a * walsh g1 a) := by
      intro a
      rw [walsh_cons g false a, walsh_cons g true a]
      simp only [sign, Bool.false_eq_true, ↓reduceIte, Int.one_mul, Int.neg_mul]
      let u := walsh g0 a
      let v := walsh g1 a
      change (u + v) * (u + v) + (u + -v) * (u + -v) = 2 * (u * u + v * v)
      simp only [Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.neg_neg]
      omega
    calc
      sumVecs (fun a => walsh g a * walsh g a)
          = sumVecs (fun a => walsh g (consVec false a) * walsh g (consVec false a) +
                              walsh g (consVec true a) * walsh g (consVec true a)) := by
            simp only [sumVecs, sumVecs_add]
      _ = sumVecs (fun a => 2 * (walsh g0 a * walsh g0 a + walsh g1 a * walsh g1 a)) :=
            sumVecs_congr hstep
      _ = 2 * (sumVecs (fun a => walsh g0 a * walsh g0 a) +
               sumVecs (fun a => walsh g1 a * walsh g1 a)) := by
            rw [sumVecs_mul_left, sumVecs_add]
      _ = 2 * ((2 : Int) ^ n * sumVecs (fun x => g0 x * g0 x) +
               (2 : Int) ^ n * sumVecs (fun x => g1 x * g1 x)) := by
            rw [walsh_parseval g0, walsh_parseval g1]
      _ = (2 : Int) ^ (n + 1) * sumVecs (fun x => g x * g x) := by
            rw [Int.pow_succ, Int.mul_comm ((2 : Int) ^ n) 2, Int.mul_assoc, ← Int.mul_add]
            rfl

/-- Parseval's identity for Boolean functions: `∑_a W_F(a)^2 = 2^(2n)`. -/
theorem walshBool_parseval {n : Nat} (F : Vec n → Bool) :
    sumVecs (fun a => walshBool F a * walshBool F a) = (2 : Int) ^ (2 * n) := by
  unfold walshBool
  rw [walsh_parseval]
  have h1 : ∀ x : Vec n, sign (F x) * sign (F x) = 1 := fun x => sign_sq (F x)
  rw [sumVecs_congr h1, sumVecs_const, Int.mul_one, ← int_pow_add]
  have : n + n = 2 * n := by omega
  rw [this]

/-- `W_F(0) = 0` when `F` is balanced. -/
theorem walshBool_zero_of_balanced {n : Nat} (F : Vec n → Bool) (hbal : isBalanced n F) :
    walshBool F zeroVec = 0 := by
  unfold walshBool walsh
  have h1 : ∀ x : Vec n, sign (F x) * sign (dot zeroVec x) =
      1 - 2 * (if F x then 1 else 0) := by
    intro x; rw [dot_zero_left]; cases F x <;> rfl
  rw [sumVecs_congr h1, sumVecs_sub, sumVecs_const, sumVecs_mul_left, Int.mul_one]
  unfold isBalanced hammingWeight at hbal
  omega

private theorem walshBool_eq_dist_false {n : Nat} (F : Vec n → Bool) (a : Vec n) :
    walshBool F a = (2 : Int) ^ n - 2 * hammingDist F (affine a false) := by
  unfold walshBool walsh hammingDist affine
  have h1 : ∀ x : Vec n, sign (F x) * sign (dot a x) =
      1 - 2 * (if F x != xor (dot a x) false then 1 else 0) := by
    intro x; cases F x <;> cases dot a x <;> rfl
  rw [sumVecs_congr h1, sumVecs_sub, sumVecs_const, sumVecs_mul_left, Int.mul_one]

private theorem walshBool_eq_dist_true {n : Nat} (F : Vec n → Bool) (a : Vec n) :
    -walshBool F a = (2 : Int) ^ n - 2 * hammingDist F (affine a true) := by
  unfold walshBool walsh hammingDist affine
  have h1 : ∀ x : Vec n, -(sign (F x) * sign (dot a x)) =
      1 - 2 * (if F x != xor (dot a x) true then 1 else 0) := by
    intro x; cases F x <;> cases dot a x <;> rfl
  have hneg : -sumVecs (fun x => sign (F x) * sign (dot a x)) =
      sumVecs (fun x => -(sign (F x) * sign (dot a x))) := by
    have := sumVecs_mul_left (-1) (fun x => sign (F x) * sign (dot a x))
    simp only [Int.neg_mul, Int.one_mul] at this
    exact this.symm
  rw [hneg, sumVecs_congr h1, sumVecs_sub, sumVecs_const, sumVecs_mul_left, Int.mul_one]

/-- Nonlinearity `≥ d` implies `|W_F(a)| ≤ 2^n - 2d` for all `a`. -/
theorem abs_walshBool_le_of_nl {n : Nat} (F : Vec n → Bool) (d B : Int)
    (hnl : hasNonlinearityAtLeast n F d) (hB : (2 : Int) ^ n - 2 * d ≤ B) :
    ∀ a : Vec n, -B ≤ walshBool F a ∧ walshBool F a ≤ B := by
  intro a
  have h0 := hnl a false
  have h1 := hnl a true
  have e0 := walshBool_eq_dist_false F a
  have e1 := walshBool_eq_dist_true F a
  omega

/-- Constant-one Walsh transform: `2^n` at `0` and `0` elsewhere, so always divisible by `2^n`. -/
private theorem walsh_const_one_dvd {n : Nat} (a : Vec n) :
    (2 : Int) ^ n ∣ walsh (fun _ => (1 : Int)) a := by
  by_cases ha : a = zeroVec
  · subst ha
    have h1 : ∀ x : Vec n, (1 : Int) * sign (dot zeroVec x) = 1 := by
      intro x; rw [dot_zero_left]; rfl
    unfold walsh; rw [sumVecs_congr h1, sumVecs_const]; exact ⟨1, by omega⟩
  · have hex : ∃ p : Fin n, a p = true := by
      apply Classical.byContradiction; intro h; apply ha; funext i
      cases hai : a i with
      | false => rfl
      | true => exact False.elim (h ⟨i, hai⟩)
    obtain ⟨p, hp⟩ := hex
    have hbp : dot a (basisVec p) = true := by rw [dot_basisVec, hp]
    have hshift := sumVecs_xor_shift (basisVec p) (fun x => sign (dot a x))
    have hflip : ∀ x : Vec n, sign (dot a (xorVec x (basisVec p))) = -sign (dot a x) := by
      intro x; rw [dot_xor_right, hbp, sign_xor]; cases dot a x <;> rfl
    have hneg : sumVecs (fun x => -sign (dot a x)) = -sumVecs (fun x => sign (dot a x)) := by
      have := sumVecs_mul_left (-1) (fun x => sign (dot a x))
      simp only [Int.neg_mul, Int.one_mul] at this; exact this
    have hz : walsh (fun _ => (1 : Int)) a = 0 := by
      have hw : walsh (fun _ => (1 : Int)) a = sumVecs (fun x => sign (dot a x)) :=
        sumVecs_congr (fun x => Int.one_mul _)
      rw [hw]
      rw [sumVecs_congr hflip, hneg] at hshift
      omega
    rw [hz]; exact ⟨0, by simp⟩

/-- Parity relation: for `n ≥ 2`, `4 ∣ W_F(a)` iff `2 ∣ hammingWeight F`. -/
private theorem walshBool_dvd_four_iff_even_wt {n : Nat} (hn : 2 ≤ n)
    (F : Vec n → Bool) (a : Vec n) :
    ((4 : Int) ∣ walshBool F a) ↔ ((2 : Int) ∣ hammingWeight F) := by
  have h2n4 : (4 : Int) ∣ (2 : Int) ^ n := two_pow_dvd_of_le hn
  have hwtA : (2 : Int) ∣ sumVecs (fun x => if dot a x then (1 : Int) else 0) := by
    obtain ⟨u, hu⟩ := walsh_const_one_dvd a
    have hrel : walsh (fun _ => (1 : Int)) a =
        (2 : Int) ^ n - 2 * sumVecs (fun x => if dot a x then (1 : Int) else 0) := by
      unfold walsh
      have h1 : ∀ x : Vec n, (1 : Int) * sign (dot a x) =
          1 - 2 * (if dot a x then 1 else 0) := by intro x; cases dot a x <;> rfl
      rw [sumVecs_congr h1, sumVecs_sub, sumVecs_const, sumVecs_mul_left, Int.mul_one]
    obtain ⟨t, ht⟩ := h2n4
    have hpow4 : (2 : Int) ^ n * u = 4 * (t * u) := by
      rw [ht, Int.mul_assoc]
    rw [hu, hpow4, ht] at hrel
    exact ⟨t - t * u, by omega⟩
  have hpw : ∀ x : Vec n,
      (if F x != affine a false x then (1 : Int) else 0) =
      (if F x then 1 else 0) + (if dot a x then 1 else 0) -
      2 * (if F x && dot a x then 1 else 0) := by
    intro x; unfold affine; cases F x <;> cases dot a x <;> rfl
  have hdist : hammingDist F (affine a false) =
      hammingWeight F + sumVecs (fun x => if dot a x then (1 : Int) else 0) -
      2 * sumVecs (fun x => if F x && dot a x then (1 : Int) else 0) := by
    unfold hammingDist hammingWeight
    rw [sumVecs_congr hpw, sumVecs_sub, sumVecs_add, sumVecs_mul_left]
  rw [walshBool_eq_dist_false, hdist]
  obtain ⟨t4, ht4⟩ := h2n4
  obtain ⟨tA, htA⟩ := hwtA
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨t4 - q - tA + sumVecs (fun x => if F x && dot a x then (1 : Int) else 0), by omega⟩
  · rintro ⟨tF, htF⟩
    exact ⟨t4 - tF - tA + sumVecs (fun x => if F x && dot a x then (1 : Int) else 0), by omega⟩

/-- Every Walsh coefficient of a balanced function on `n ≥ 2` variables is divisible by 4. -/
theorem walshBool_dvd_four_of_balanced {n : Nat} (hn : 2 ≤ n) (F : Vec n → Bool)
    (hbal : isBalanced n F) (a : Vec n) : (4 : Int) ∣ walshBool F a := by
  rw [walshBool_dvd_four_iff_even_wt hn F a]
  have h2n4 : (4 : Int) ∣ (2 : Int) ^ n := by
    have : n = 2 + (n - 2) := by omega
    rw [this, int_pow_add]; exact ⟨(2 : Int) ^ (n - 2), rfl⟩
  obtain ⟨t, ht⟩ := h2n4
  unfold isBalanced at hbal
  exact ⟨t, by omega⟩

/-! ## Section 2: Discrete Differences & Universal Reed–Muller Minimum Distance -/

/-- First discrete difference along `d`. -/
def diff {n : Nat} (d : Vec n) (g : Vec n → Int) (a : Vec n) : Int :=
  g a - g (xorVec a d)

/-- Iterated discrete difference along a list of directions `ds`. -/
def diffs {n : Nat} : List (Vec n) → (Vec n → Int) → Vec n → Int
  | [], g, a => g a
  | d :: ds, g, a => diffs ds (diff d g) a

private theorem diffs_congr {n : Nat} : (ds : List (Vec n)) → {f g : Vec n → Int} →
    (∀ a, f a = g a) → ∀ a, diffs ds f a = diffs ds g a
  | [], _, _, h, a => h a
  | d :: ds, _, _, h, a =>
    diffs_congr ds (fun x => by simp only [diff, h]) a

private theorem diffs_sub {n : Nat} : (ds : List (Vec n)) → (f g : Vec n → Int) →
    ∀ a, diffs ds (fun x => f x - g x) a = diffs ds f a - diffs ds g a
  | [], _, _, _ => rfl
  | d :: ds, f, g, a => by
    have h1 : ∀ x, diff d (fun y => f y - g y) x = diff d f x - diff d g x := by
      intro x; simp only [diff]; omega
    rw [diffs, diffs_congr ds h1 a, diffs_sub ds (diff d f) (diff d g) a]; rfl

private theorem diffs_mul_left {n : Nat} : (ds : List (Vec n)) → (c : Int) → (f : Vec n → Int) →
    ∀ a, diffs ds (fun x => c * f x) a = c * diffs ds f a
  | [], _, _, _ => rfl
  | d :: ds, c, f, a => by
    have h1 : ∀ x, diff d (fun y => c * f y) x = c * diff d f x := by
      intro x; simp only [diff, Int.mul_sub]
    rw [diffs, diffs_congr ds h1 a, diffs_mul_left ds c (diff d f) a]; rfl

private theorem diffs_const {n : Nat} (ds : List (Vec n)) (hne : ds ≠ []) (c : Int) (a : Vec n) :
    diffs ds (fun _ => c) a = 0 := by
  have hz : ∀ (es : List (Vec n)) (x : Vec n), diffs es (fun _ => (0 : Int)) x = 0 := by
    intro es; induction es with
    | nil => intro _; rfl
    | cons _ _ ih => intro x; exact diffs_congr _ (fun _ => Int.sub_self 0) x ▸ ih x
  cases ds with
  | nil => exact False.elim (hne rfl)
  | cons d ds' =>
    have h0 : ∀ x, diff d (fun _ => c) x = 0 := fun _ => Int.sub_self c
    rw [diffs, diffs_congr ds' h0 a, hz]

private theorem diffs_dvd_of_pointwise_dvd {n : Nat} : (ds : List (Vec n)) → {m : Int} →
    {f : Vec n → Int} → (∀ a, m ∣ f a) → ∀ a, m ∣ diffs ds f a
  | [], _, _, h, a => h a
  | d :: ds, _, _, h, a =>
    diffs_dvd_of_pointwise_dvd ds (fun x => Int.dvd_sub (h x) (h (xorVec x d))) a

private theorem diff_walsh {n : Nat} (d : Vec n) (v : Vec n → Int) (a : Vec n) :
    diff d (walsh v) a = 2 * walsh (fun x => if dot d x then v x else 0) a := by
  unfold diff walsh
  rw [← sumVecs_sub, ← sumVecs_mul_left]
  apply sumVecs_congr; intro x
  dsimp only
  rw [dot_xor_left]
  have hneg1 : ∀ z : Int, z * (-1) = -z := fun z => by omega
  cases dot d x <;> cases dot a x
  · change v x * 1 - v x * 1 = 2 * (0 * 1); omega
  · change v x * (-1) - v x * (-1) = 2 * (0 * (-1)); omega
  · change v x * 1 - v x * (-1) = 2 * (v x * 1); rw [hneg1]; omega
  · change v x * (-1) - v x * 1 = 2 * (v x * (-1)); rw [hneg1]; omega

/-- The `k`-th discrete difference of ANY integer Walsh transform is divisible by `2^k`. -/
theorem diffs_walsh_dvd {n : Nat} : (ds : List (Vec n)) → (v : Vec n → Int) →
    ∀ a, (2 : Int) ^ ds.length ∣ diffs ds (walsh v) a
  | [], v, a => ⟨walsh v a, by simp [diffs]⟩
  | d :: ds, v, a => by
    simp only [diffs, List.length_cons, Int.pow_succ]
    rw [diffs_congr ds (diff_walsh d v) a, diffs_mul_left]
    obtain ⟨z, hz⟩ := diffs_walsh_dvd ds (fun x => if dot d x then v x else 0) a
    rw [hz]
    exact ⟨z, by rw [Int.mul_comm ((2 : Int) ^ ds.length) 2, Int.mul_assoc]⟩

/-- Universal Boolean difference divisibility: for ANY `F : F_2^n → Bool` (balanced or not!)
    and ANY list `ds` with `ds.length + 1 ≤ n`, `2^(ds.length + 1) ∣ diffs ds (walshBool F) a`. -/
theorem diffs_walshBool_dvd {n : Nat} (F : Vec n → Bool) (ds : List (Vec n))
    (hlen : ds.length + 1 ≤ n) (a : Vec n) :
    (2 : Int) ^ (ds.length + 1) ∣ diffs ds (walshBool F) a := by
  have hsplit : ∀ b : Vec n, walshBool F b =
      walsh (fun _ => (1 : Int)) b - 2 * walsh (fun x => if F x then 1 else 0) b := by
    intro b
    unfold walshBool walsh
    rw [← sumVecs_mul_left, ← sumVecs_sub]
    apply sumVecs_congr; intro x
    dsimp only
    cases F x <;> cases dot b x <;> rfl
  rw [diffs_congr ds hsplit a, diffs_sub, diffs_mul_left]
  have hdvd1 : (2 : Int) ^ (ds.length + 1) ∣ diffs ds (walsh (fun _ => (1 : Int))) a := by
    apply diffs_dvd_of_pointwise_dvd ds
    intro b
    obtain ⟨t, ht⟩ := walsh_const_one_dvd b
    have hpow : (2 : Int) ^ (ds.length + 1) ∣ (2 : Int) ^ n := by
      have hn' : n = (ds.length + 1) + (n - (ds.length + 1)) := by omega
      conv => rhs; rw [hn', int_pow_add]
      exact ⟨(2 : Int) ^ (n - (ds.length + 1)), rfl⟩
    obtain ⟨u, hu⟩ := hpow
    exact ⟨u * t, by rw [ht, hu, Int.mul_assoc]⟩
  have hdvd2 : (2 : Int) ^ (ds.length + 1) ∣
      2 * diffs ds (walsh (fun x => if F x then 1 else 0)) a := by
    obtain ⟨z, hz⟩ := diffs_walsh_dvd ds (fun x => if F x then 1 else 0) a
    rw [hz, Int.pow_succ]
    exact ⟨z, by rw [Int.mul_comm ((2 : Int) ^ ds.length) 2, Int.mul_assoc]⟩
  exact Int.dvd_sub hdvd1 hdvd2

/-! ### Universal Reed–Muller Minimum Distance (`rm_min_distance`) -/

private theorem diffs_lift_cons {n : Nat} : (ds : List (Vec n)) → (b : Bool) →
    (g : Vec (n + 1) → Int) → ∀ v : Vec n,
    diffs (ds.map (consVec false)) g (consVec b v) =
      diffs ds (fun x => g (consVec b x)) v
  | [], _, _, _ => rfl
  | d :: ds, b, g, v => by
    simp only [List.map_cons, diffs]
    rw [diffs_lift_cons ds b (diff (consVec false d) g) v]
    apply diffs_congr ds
    intro x
    simp only [diff, xorVec_cons, Bool.xor_false]

/-- Universal Reed–Muller minimum distance over `ℤ/2ℤ`:
    any function `g : F_2^n → ℤ` whose `(r + 1)`-st discrete differences are all even
    and which takes at least one odd value must take at least `2^n / 2^r` odd values. -/
theorem rm_min_distance : {n : Nat} → (r : Nat) → (g : Vec n → Int) →
    (∀ ds : List (Vec n), ds.length = r + 1 → ∀ a, diffs ds g a % 2 = 0) →
    (∃ b : Vec n, g b % 2 = 1) →
    (2 : Int) ^ n ≤ (2 : Int) ^ r * oddCount g
  | 0, r, g, _, ⟨b, hb⟩ => by
    have h0 : b = (fun i : Fin 0 => Fin.elim0 i) := by funext i; exact Fin.elim0 i
    subst h0
    have hoc : oddCount g = 1 := by simp [oddCount, sumVecs, hb]
    rw [hoc, Int.mul_one]
    have hp := two_pow_pos r
    change 1 ≤ (2 : Int) ^ r; omega
  | n + 1, 0, g, hdeg, ⟨b, hb⟩ => by
    have hall : ∀ a : Vec (n + 1), g a % 2 = 1 := by
      intro a
      have hd := hdeg [xorVec a b] rfl a
      simp only [diffs, diff] at hd
      have hxb : xorVec a (xorVec a b) = b := by
        rw [← xorVec_assoc, xorVec_self, xorVec_zero_left]
      rw [hxb] at hd
      omega
    have hoc : oddCount g = (2 : Int) ^ (n + 1) := by
      unfold oddCount
      have h1 : ∀ a : Vec (n + 1), (if g a % 2 = 1 then (1 : Int) else 0) = 1 :=
        fun a => by simp [hall a]
      rw [sumVecs_congr h1, sumVecs_const, Int.mul_one]
    rw [hoc, Int.pow_zero, Int.one_mul]
    exact Int.le_refl _
  | n + 1, r + 1, g, hdeg, ⟨b, hb⟩ => by
    let g0 : Vec n → Int := fun v => g (consVec false v)
    let g1 : Vec n → Int := fun v => g (consVec true v)
    let h  : Vec n → Int := fun v => g0 v - g1 v
    have hsplit_oc : oddCount g = oddCount g0 + oddCount g1 := rfl
    have hdeg0 : ∀ ds : List (Vec n), ds.length = r + 2 → ∀ v, diffs ds g0 v % 2 = 0 := by
      intro ds hlen v
      have := hdeg (ds.map (consVec false)) (by simp [hlen]) (consVec false v)
      rwa [diffs_lift_cons] at this
    have hdeg1 : ∀ ds : List (Vec n), ds.length = r + 2 → ∀ v, diffs ds g1 v % 2 = 0 := by
      intro ds hlen v
      have := hdeg (ds.map (consVec false)) (by simp [hlen]) (consVec true v)
      rwa [diffs_lift_cons] at this
    have hdegh : ∀ ds : List (Vec n), ds.length = r + 1 → ∀ v, diffs ds h v % 2 = 0 := by
      intro ds hlen v
      let e0 : Vec (n + 1) := consVec true zeroVec
      have := hdeg (e0 :: ds.map (consVec false)) (by simp [hlen]) (consVec false v)
      simp only [diffs] at this
      rw [diffs_lift_cons] at this
      have heq : ∀ x : Vec n, diff e0 g (consVec false x) = h x := by
        intro x
        simp only [diff, e0, xorVec_cons, Bool.false_xor, xorVec_zero_right, h, g0, g1]
      rwa [diffs_congr ds heq v] at this
    by_cases hlive : ∃ v : Vec n, h v % 2 = 1
    · have ih := rm_min_distance r h hdegh hlive
      have hle : oddCount h ≤ oddCount g0 + oddCount g1 := by
        unfold oddCount
        rw [← sumVecs_add]
        apply sumVecs_mono; intro v
        dsimp only [h]
        by_cases h0 : g0 v % 2 = 1 <;> by_cases h1 : g1 v % 2 = 1 <;> simp [h0, h1] <;> omega
      have hpos := two_pow_pos r
      have hmul : (2 : Int) ^ r * oddCount h ≤ (2 : Int) ^ r * (oddCount g0 + oddCount g1) :=
        Int.mul_le_mul_of_nonneg_left hle (by omega)
      rw [hsplit_oc, Int.pow_succ, Int.pow_succ,
          Int.mul_comm ((2 : Int) ^ r) 2, Int.mul_assoc]
      omega
    · have heven : ∀ v : Vec n, g0 v % 2 = g1 v % 2 := by
        intro v
        have hnot : h v % 2 ≠ 1 := fun hv => hlive ⟨v, hv⟩
        dsimp only [h] at hnot; omega
      have hlive0 : ∃ v : Vec n, g0 v % 2 = 1 := by
        refine ⟨tailVec b, ?_⟩
        have hb' := hb; rw [← consVec_eta b] at hb'
        cases hb0 : b ⟨0, Nat.zero_lt_succ n⟩
        · rw [hb0] at hb'; exact hb'
        · rw [hb0] at hb'; have := heven (tailVec b); dsimp only [g0, g1] at *; omega
      have hlive1 : ∃ v : Vec n, g1 v % 2 = 1 := by
        obtain ⟨v, hv⟩ := hlive0
        exact ⟨v, by rw [← heven v]; exact hv⟩
      have ih0 := rm_min_distance (r + 1) g0 hdeg0 hlive0
      have ih1 := rm_min_distance (r + 1) g1 hdeg1 hlive1
      rw [hsplit_oc, Int.pow_succ, Int.mul_add]
      omega

/-! ## Section 3: Unconstrained 2-Adic Rigidity & Balanced Tier-A Cascade -/

private theorem abs_le_sub_of_mod {z B m : Int} (hm : 0 < m)
    (hlo : -B ≤ z) (hhi : z ≤ B) (hdB : (2 * m) ∣ B) (hdz : m ∣ z) (hnd : ¬ (2 * m) ∣ z) :
    -(B - m) ≤ z ∧ z ≤ B - m := by
  obtain ⟨q, hq⟩ := hdB
  obtain ⟨r, hr⟩ := hdz
  have hB : B = m * (2 * q) := by rw [hq, Int.mul_comm 2 m, Int.mul_assoc]
  have hne : r ≠ 2 * q ∧ r ≠ -(2 * q) := by
    constructor <;> intro heq <;> apply hnd
    · exact ⟨q, by rw [hr, heq, Int.mul_comm 2 m, Int.mul_assoc]⟩
    · exact ⟨-q, by rw [hr, heq, Int.mul_neg, Int.mul_neg, Int.mul_comm 2 m, Int.mul_assoc]⟩
  have hrle : r ≤ 2 * q :=
    Int.le_of_mul_le_mul_left (by rw [← hr, ← hB]; exact hhi) hm
  have hrge : -(2 * q) ≤ r :=
    Int.le_of_mul_le_mul_left (by rw [Int.mul_neg, ← hB, ← hr]; exact hlo) hm
  have h1 : r ≤ 2 * q - 1 := by omega
  have h2 : -(2 * q - 1) ≤ r := by omega
  have m1 := Int.mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ m)
  have m2 := Int.mul_le_mul_of_nonneg_left h2 (by omega : 0 ≤ m)
  rw [← hr, Int.mul_sub, Int.mul_one, ← hB] at m1
  rw [← hr, Int.mul_neg, Int.mul_sub, Int.mul_one, ← hB] at m2
  omega

private theorem abs_le_sub_of_even_mod {z B m : Int} (hm : 0 < m)
    (hlo : -B ≤ z) (hhi : z ≤ B) (hBodd : ∃ q : Int, B = m * (2 * q + 1))
    (hd2z : (2 * m) ∣ z) :
    -(B - m) ≤ z ∧ z ≤ B - m := by
  obtain ⟨q, hq⟩ := hBodd
  obtain ⟨r, hr⟩ := hd2z
  have hz : z = m * (2 * r) := by rw [hr, Int.mul_comm 2 m, Int.mul_assoc]
  have h1 : 2 * r ≤ 2 * q + 1 :=
    Int.le_of_mul_le_mul_left (by rw [← hz, ← hq]; exact hhi) hm
  have h2 : -(2 * q + 1) ≤ 2 * r :=
    Int.le_of_mul_le_mul_left (by rw [Int.mul_neg, ← hq, ← hz]; exact hlo) hm
  have hr1 : 2 * r ≤ 2 * q := by omega
  have hr2 : -(2 * q) ≤ 2 * r := by omega
  have m1 := Int.mul_le_mul_of_nonneg_left hr1 (by omega : 0 ≤ m)
  have m2 := Int.mul_le_mul_of_nonneg_left hr2 (by omega : 0 ≤ m)
  have hBm : B - m = m * (2 * q) := by rw [hq, Int.mul_add, Int.mul_one]; omega
  rw [← hz, ← hBm] at m1
  rw [Int.mul_neg, ← hz, ← hBm] at m2
  omega

private theorem walshBool_quotient_deg {n j : Nat} (hj1 : 1 ≤ j) (hjn : j + 1 ≤ n)
    (F : Vec n → Bool) (hdiv : ∀ a, (2 : Int) ^ j ∣ walshBool F a) (c : Int) :
    ∀ ds : List (Vec n), ds.length = j → ∀ a,
      diffs ds (fun b => walshBool F b / (2 : Int) ^ j + c) a % 2 = 0 := by
  intro ds hlen a
  let m : Int := (2 : Int) ^ j
  have hm : 0 < m := two_pow_pos j
  have hne : ds ≠ [] := by intro h; simp [h] at hlen; omega
  have hrepr : ∀ b, m * (walshBool F b / m + c) = walshBool F b + m * c := by
    intro b
    obtain ⟨t, ht⟩ := hdiv b
    have hdiv_eq : walshBool F b / m = t := by
      rw [ht, Int.mul_ediv_cancel_left _ (Int.ne_of_gt hm)]
    rw [hdiv_eq, Int.mul_add, ht]
  have e := diffs_mul_left ds m (fun b => walshBool F b / m + c) a
  have hadd : ∀ b, walshBool F b + m * c = walshBool F b - (-(m * c)) := fun b => by omega
  rw [diffs_congr ds hrepr a, diffs_congr ds hadd a, diffs_sub,
      diffs_const ds hne (-(m * c)) a, Int.sub_zero] at e
  obtain ⟨z, hz⟩ := diffs_walshBool_dvd F ds (by omega) a
  rw [hlen, Int.pow_succ] at hz
  have hz' : m * diffs ds (fun b => walshBool F b / m + c) a = m * (2 * z) := by
    rw [← e, hz]; dsimp only [m]; rw [Int.mul_assoc]
  have heq := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hm) hz'
  rw [heq]; omega

/-- Energy identity: `(2^n) * B^2 - (B^2 - (B - 2^r)^2) * 2^(n - (r - 1)) = 2^n * B^2 - 4 * 2^n * B + 2^(n + r + 1)`. -/
private theorem energy_deficit_identity {n r : Nat} (hr1 : 1 ≤ r) (hrn : r ≤ n) (B : Int) :
    (2 : Int) ^ n * (B * B) -
      (B * B - (B - (2 : Int) ^ r) * (B - (2 : Int) ^ r)) * (2 : Int) ^ (n - (r - 1)) =
    (2 : Int) ^ n * (B * B) - 4 * ((2 : Int) ^ n * B) + (2 : Int) ^ (n + r + 1) := by
  have hprod1 : (2 : Int) ^ (n - (r - 1)) * (2 : Int) ^ r = 2 * (2 : Int) ^ n := by
    rw [← int_pow_add]; have : n - (r - 1) + r = n + 1 := by omega
    rw [this, Int.pow_succ, Int.mul_comm]
  have hprod2 : (2 : Int) ^ (n - (r - 1)) * ((2 : Int) ^ r * (2 : Int) ^ r) =
      (2 : Int) ^ (n + r + 1) := by
    rw [← int_pow_add, ← int_pow_add]; congr 1; omega
  have hexp : B * B - (B - (2 : Int) ^ r) * (B - (2 : Int) ^ r) =
      2 * (B * (2 : Int) ^ r) - (2 : Int) ^ r * (2 : Int) ^ r := by
    rw [sq_sub_expand]; omega
  rw [hexp, Int.sub_mul]
  have ht1 : 2 * (B * (2 : Int) ^ r) * (2 : Int) ^ (n - (r - 1)) = 4 * ((2 : Int) ^ n * B) := by
    calc 2 * (B * (2 : Int) ^ r) * (2 : Int) ^ (n - (r - 1))
        = 2 * (B * ((2 : Int) ^ (n - (r - 1)) * (2 : Int) ^ r)) := by
          rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm ((2 : Int) ^ r)]
      _ = 2 * (B * (2 * (2 : Int) ^ n)) := by rw [hprod1]
      _ = 2 * (2 * ((2 : Int) ^ n * B)) := by
          congr 1; rw [Int.mul_comm B, Int.mul_assoc, Int.mul_comm ((2 : Int) ^ n) B]
      _ = 4 * ((2 : Int) ^ n * B) := by omega
  have ht2 : (2 : Int) ^ r * (2 : Int) ^ r * (2 : Int) ^ (n - (r - 1)) =
      (2 : Int) ^ (n + r + 1) := by
    rw [Int.mul_comm _ ((2 : Int) ^ (n - (r - 1)))]; exact hprod2
  rw [ht1, ht2]; omega

/-- Single unconstrained 2-adic step: if `2^j ∣ W_F`, `2^(j+1) ∣ B`, and the single
    RM energy inequality holds, then `2^(j+1) ∣ W_F` everywhere! -/
theorem unconstrained_2adic_step {n j : Nat} (hj1 : 1 ≤ j) (hjn : j + 1 ≤ n)
    (F : Vec n → Bool) (B : Int) (hBm : (2 : Int) ^ j ≤ B)
    (hcap : ∀ a, -B ≤ walshBool F a ∧ walshBool F a ≤ B)
    (hdiv : ∀ a, (2 : Int) ^ j ∣ walshBool F a)
    (hBdiv : (2 : Int) ^ (j + 1) ∣ B)
    (hE : ((2 : Int) ^ n - (2 : Int) ^ (n - (j - 1))) * (B * B) +
          (2 : Int) ^ (n - (j - 1)) * ((B - (2 : Int) ^ j) * (B - (2 : Int) ^ j)) <
          (2 : Int) ^ (2 * n)) :
    ∀ a, (2 : Int) ^ (j + 1) ∣ walshBool F a := by
  let m : Int := (2 : Int) ^ j
  have hm : 0 < m := two_pow_pos j
  have h2m : (2 : Int) ^ (j + 1) = 2 * m := by rw [Int.pow_succ, Int.mul_comm]
  by_cases hall : ∀ a, (2 : Int) ^ (j + 1) ∣ walshBool F a
  · exact hall
  · exfalso
    let g : Vec n → Int := fun a => walshBool F a / m + 0
    have hlive : ∃ a, g a % 2 = 1 := by
      apply Classical.byContradiction; intro h; apply hall; intro a
      have hne : g a % 2 ≠ 1 := fun e => h ⟨a, e⟩
      obtain ⟨t, ht⟩ := hdiv a
      have hqt : walshBool F a / m = t := by
        rw [ht, Int.mul_ediv_cancel_left _ (Int.ne_of_gt hm)]
      have ht2 : t % 2 = 0 := by dsimp only [g] at hne; rw [hqt, Int.add_zero] at hne; omega
      rw [h2m, ht]
      exact ⟨t / 2, by rw [Int.mul_comm 2 m, Int.mul_assoc]; congr 1; omega⟩
    have hdeg : ∀ ds : List (Vec n), ds.length = (j - 1) + 1 → ∀ a, diffs ds g a % 2 = 0 := by
      intro ds hlen a
      exact walshBool_quotient_deg hj1 hjn F hdiv 0 ds (by omega) a
    have hrm := rm_min_distance (j - 1) g hdeg hlive
    have hdm : (2 : Int) ^ (j - 1) * (2 : Int) ^ (n - (j - 1)) = (2 : Int) ^ n := by
      rw [← int_pow_add]; congr 1; omega
    have hoc : (2 : Int) ^ (n - (j - 1)) ≤ oddCount g :=
      Int.le_of_mul_le_mul_left (by rw [hdm]; exact hrm) (two_pow_pos (j - 1))
    have hdiff_nn : 0 ≤ B * B - (B - m) * (B - m) := by
      have : (B - m) * (B - m) ≤ B * B := sq_le_of_abs_le (by omega) (by omega)
      omega
    have hpt : ∀ a : Vec n,
        walshBool F a * walshBool F a ≤
        B * B - (B * B - (B - m) * (B - m)) * (if g a % 2 = 1 then 1 else 0) := by
      intro a
      obtain ⟨hlo, hhi⟩ := hcap a
      by_cases hg : g a % 2 = 1
      · simp only [hg, ↓reduceIte, Int.mul_one]
        have hnd : ¬ (2 * m) ∣ walshBool F a := by
          intro h2d; obtain ⟨u, hu⟩ := h2d
          have hqt : walshBool F a / m = 2 * u := by
            have : walshBool F a = m * (2 * u) := by rw [hu, Int.mul_comm 2 m, Int.mul_assoc]
            rw [this, Int.mul_ediv_cancel_left _ (Int.ne_of_gt hm)]
          dsimp only [g] at hg; rw [hqt, Int.add_zero] at hg; omega
        have hab := abs_le_sub_of_mod hm hlo hhi (h2m ▸ hBdiv) (hdiv a) hnd
        have hsq := sq_le_of_abs_le hab.1 hab.2
        omega
      · simp only [hg, ↓reduceIte, Int.mul_zero, Int.sub_zero]
        exact sq_le_of_abs_le hlo hhi
    have hsum := sumVecs_mono hpt
    rw [walshBool_parseval, sumVecs_sub, sumVecs_const, sumVecs_mul_left] at hsum
    change (2 : Int) ^ (2 * n) ≤
      (2 : Int) ^ n * (B * B) - (B * B - (B - m) * (B - m)) * oddCount g at hsum
    have hmul := Int.mul_le_mul_of_nonneg_left hoc hdiff_nn
    have hlin := lin_energy_eq ((2 : Int) ^ n) ((2 : Int) ^ (n - (j - 1))) (B * B) ((B - m) * (B - m))
    dsimp only [m] at hsum hmul hlin
    omega

private theorem tierA_ineq_mono {n j k : Nat} (hj : 1 ≤ j) (hjk : j < k) (hkn : k + 1 ≤ n)
    {B : Int}
    (hEk : ((2 : Int) ^ n - (2 : Int) ^ (n - (k - 1))) * (B * B) +
           (2 : Int) ^ (n - (k - 1)) * ((B - (2 : Int) ^ k) * (B - (2 : Int) ^ k)) <
           (2 : Int) ^ (2 * n)) :
    ((2 : Int) ^ n - (2 : Int) ^ (n - (j - 1))) * (B * B) +
    (2 : Int) ^ (n - (j - 1)) * ((B - (2 : Int) ^ j) * (B - (2 : Int) ^ j)) <
    (2 : Int) ^ (2 * n) := by
  have hrew : ∀ r : Nat, 1 ≤ r → r ≤ n →
      ((2 : Int) ^ n - (2 : Int) ^ (n - (r - 1))) * (B * B) +
      (2 : Int) ^ (n - (r - 1)) * ((B - (2 : Int) ^ r) * (B - (2 : Int) ^ r)) =
      (2 : Int) ^ n * (B * B) - 4 * ((2 : Int) ^ n * B) + (2 : Int) ^ (n + r + 1) := by
    intro r hr1 hrn
    rw [← lin_energy_eq, energy_deficit_identity hr1 hrn B]
  rw [hrew j hj (by omega), hrew k (by omega) (by omega)] at *
  have hpow_lt : (2 : Int) ^ (n + j + 1) < (2 : Int) ^ (n + k + 1) :=
    two_pow_lt_of_lt (by omega)
  omega

/-- **Master Theorem I-A (Unconstrained 2-Adic Rigidity & Zero-Free Spectrum):**
    For ANY `n ≥ 3`, `2 ≤ k ≤ n - 1`, and odd multiple `B = 2^k * (2q + 1)` with
    `(B - 2)^2 < 2^n` and the single top-step energy inequality, EVERY (even unbalanced!)
    Boolean function `F : F_2^n → Bool` with `|W_F| ≤ B` must satisfy
    `W_F(a) ≡ 2^k (mod 2^(k+1))` for ALL `a ∈ F_2^n` (in particular, `W_F(a) ≠ 0` everywhere!). -/
theorem unconstrained_exact_residue {n k : Nat} (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n)
    (F : Vec n → Bool) (B : Int) (q : Int) (hq : 0 ≤ q)
    (hB : B = (2 : Int) ^ k * (2 * q + 1))
    (hodd_elim : (B - 2) * (B - 2) < (2 : Int) ^ n)
    (hcap : ∀ a, -B ≤ walshBool F a ∧ walshBool F a ≤ B)
    (hEk : ((2 : Int) ^ n - (2 : Int) ^ (n - (k - 1))) * (B * B) +
           (2 : Int) ^ (n - (k - 1)) * ((B - (2 : Int) ^ k) * (B - (2 : Int) ^ k)) <
           (2 : Int) ^ (2 * n)) :
    ∀ a : Vec n, walshBool F a % (2 : Int) ^ (k + 1) = (2 : Int) ^ k := by
  have hBk : (2 : Int) ^ k ≤ B := by
    rw [hB]; have := two_pow_pos k
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ 2 * q + 1 by omega) (by omega : 0 ≤ (2 : Int) ^ k)
    omega
  -- Step 0: Force 4 ∣ W_F everywhere (since odd hammingWeight forces W_F ≡ 2 mod 4 => |W_F| ≤ B - 2)
  have hdiv4 : ∀ a : Vec n, (4 : Int) ∣ walshBool F a := by
    have h4B : (4 : Int) ∣ B := by
      rw [hB]; have : k = 2 + (k - 2) := by omega
      rw [this, int_pow_add]; exact ⟨(2 : Int) ^ (k - 2) * (2 * q + 1), by simp [Int.mul_assoc]⟩
    have h2n4 : (4 : Int) ∣ (2 : Int) ^ n := by
      have : n = 2 + (n - 2) := by omega
      rw [this, int_pow_add]; exact ⟨(2 : Int) ^ (n - 2), rfl⟩
    by_cases hwt : (2 : Int) ∣ hammingWeight F
    · intro a; exact (walshBool_dvd_four_iff_even_wt (by omega) F a).mpr hwt
    · exfalso
      have hle : ∀ a : Vec n, walshBool F a * walshBool F a ≤ (B - 2) * (B - 2) := by
        intro a
        have hnd4 : ¬ (4 : Int) ∣ walshBool F a := by
          intro h4a; exact hwt ((walshBool_dvd_four_iff_even_wt (by omega) F a).mp h4a)
        have h2a : (2 : Int) ∣ walshBool F a := by
          rw [walshBool_eq_dist_false]
          obtain ⟨t, ht⟩ := h2n4
          exact ⟨2 * t - hammingDist F (affine a false), by omega⟩
        obtain ⟨hlo, hhi⟩ := hcap a
        have hab := abs_le_sub_of_mod (m := 2) (by decide) hlo hhi h4B h2a hnd4
        exact sq_le_of_abs_le hab.1 hab.2
      have hsum := sumVecs_mono hle
      rw [walshBool_parseval, sumVecs_const] at hsum
      have hmul := Int.mul_lt_mul_of_pos_left hodd_elim (two_pow_pos n)
      have hsq : (2 : Int) ^ n * (2 : Int) ^ n = (2 : Int) ^ (2 * n) := by
        rw [← int_pow_add]; congr 1; omega
      omega
  -- Step 1: Induction on j from 2 up to k, proving 2^j ∣ W_F everywhere!
  have hdiv_all : ∀ j : Nat, 2 ≤ j → j ≤ k → ∀ a : Vec n, (2 : Int) ^ j ∣ walshBool F a := by
    intro j hj2 hjk
    induction j with
    | zero => omega
    | succ j' ih =>
      by_cases h2 : j' = 1
      · subst h2; exact hdiv4
      · have hdiv_prev := ih (by omega) (by omega)
        have hBj : (2 : Int) ^ (j' + 1) ∣ B := by
          rw [hB]; exact dvd_mul_right_of_dvd (two_pow_dvd_of_le (by omega))
        have hBm : (2 : Int) ^ j' ≤ B := by
          have : (2 : Int) ^ j' < (2 : Int) ^ k := two_pow_lt_of_lt (by omega)
          omega
        have hEj := tierA_ineq_mono (j := j') (by omega) (by omega) hkn hEk
        exact unconstrained_2adic_step (by omega) (by omega) F B hBm hcap hdiv_prev hBj hEj
  have hdivk := hdiv_all k hk2 (Nat.le_refl k)
  -- Step 2: At j = k, g(a) = W_F(a)/2^k + 1 detects 2^(k+1) ∣ W_F(a).
  let m : Int := (2 : Int) ^ k
  have hm : 0 < m := two_pow_pos k
  have h2m : (2 : Int) ^ (k + 1) = 2 * m := by rw [Int.pow_succ, Int.mul_comm]
  intro a
  apply Classical.byContradiction; intro hneq
  have h2div_a : (2 * m) ∣ walshBool F a := by
    obtain ⟨t, ht⟩ := hdivk a
    rw [h2m] at hneq
    have hcases : t % 2 = 0 ∨ t % 2 = 1 := by omega
    have ht0 : t % 2 = 0 := by
      cases hcases with
      | inl h0 => exact h0
      | inr h1 =>
        have ht_odd : t = 2 * (t / 2) + 1 := by omega
        have hwa : walshBool F a = m + (2 * m) * (t / 2) := by
          conv => lhs; rw [ht, ht_odd]
          change m * (2 * (t / 2) + 1) = m + (2 * m) * (t / 2)
          rw [Int.mul_add, Int.mul_one, ← Int.mul_assoc, Int.mul_comm m 2, Int.add_comm]
        have hrem : walshBool F a % (2 * m) = m := by
          rw [hwa, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
        exact False.elim (hneq hrem)
    exact ⟨t / 2, by rw [ht, Int.mul_comm 2 m, Int.mul_assoc]; congr 1; omega⟩
  let g : Vec n → Int := fun b => walshBool F b / m + 1
  have hlive : ∃ b, g b % 2 = 1 := by
    refine ⟨a, ?_⟩
    obtain ⟨u, hu⟩ := h2div_a
    have hqt : walshBool F a / m = 2 * u := by
      have : walshBool F a = m * (2 * u) := by rw [hu, Int.mul_comm 2 m, Int.mul_assoc]
      rw [this, Int.mul_ediv_cancel_left _ (Int.ne_of_gt hm)]
    dsimp only [g]; rw [hqt]; omega
  have hdeg : ∀ ds : List (Vec n), ds.length = (k - 1) + 1 → ∀ b, diffs ds g b % 2 = 0 := by
    intro ds hlen b
    exact walshBool_quotient_deg (by omega) hkn F hdivk 1 ds (by omega) b
  have hrm := rm_min_distance (k - 1) g hdeg hlive
  have hdm : (2 : Int) ^ (k - 1) * (2 : Int) ^ (n - (k - 1)) = (2 : Int) ^ n := by
    rw [← int_pow_add]; congr 1; omega
  have hoc : (2 : Int) ^ (n - (k - 1)) ≤ oddCount g :=
    Int.le_of_mul_le_mul_left (by rw [hdm]; exact hrm) (two_pow_pos (k - 1))
  have hdiff_nn : 0 ≤ B * B - (B - m) * (B - m) := by
    have : (B - m) * (B - m) ≤ B * B := sq_le_of_abs_le (by omega) (by omega)
    omega
  have hpt : ∀ b : Vec n,
      walshBool F b * walshBool F b ≤
      B * B - (B * B - (B - m) * (B - m)) * (if g b % 2 = 1 then 1 else 0) := by
    intro b
    obtain ⟨hlo, hhi⟩ := hcap b
    by_cases hg : g b % 2 = 1
    · simp only [hg, ↓reduceIte, Int.mul_one]
      have h2db : (2 * m) ∣ walshBool F b := by
        obtain ⟨t, ht⟩ := hdivk b
        have hqt : walshBool F b / m = t := by
          rw [ht, Int.mul_ediv_cancel_left _ (Int.ne_of_gt hm)]
        dsimp only [g] at hg; rw [hqt] at hg
        exact ⟨t / 2, by rw [ht, Int.mul_comm 2 m, Int.mul_assoc]; congr 1; omega⟩
      have hab := abs_le_sub_of_even_mod hm hlo hhi ⟨q, hB⟩ h2db
      have hsq := sq_le_of_abs_le hab.1 hab.2
      omega
    · simp only [hg, ↓reduceIte, Int.mul_zero, Int.sub_zero]
      exact sq_le_of_abs_le hlo hhi
  have hsum := sumVecs_mono hpt
  rw [walshBool_parseval, sumVecs_sub, sumVecs_const, sumVecs_mul_left] at hsum
  change (2 : Int) ^ (2 * n) ≤
    (2 : Int) ^ n * (B * B) - (B * B - (B - m) * (B - m)) * oddCount g at hsum
  have hmul := Int.mul_le_mul_of_nonneg_left hoc hdiff_nn
  have hlin := lin_energy_eq ((2 : Int) ^ n) ((2 : Int) ^ (n - (k - 1))) (B * B) ((B - m) * (B - m))
  dsimp only [m] at hsum hmul hlin
  omega

/-- **Master Theorem I-B (Balanced Tier-A 2-Adic RM Cascade):**
    Sharp balanced version (using `W_F(0) = 0`).
    Let `n ≥ 3`, `2 ≤ k ≤ n - 1`, and `B = 2^k * (2q + 1)` (`q ≥ 0`). If
    `(2^n - 2^(n - (k - 1))) * B^2 + (2^(n - (k - 1)) - 1) * (B - 2^k)^2 < 2^(2n)`,
    then NO balanced `n`-variable Boolean function satisfies `|W_F(a)| ≤ B` for all `a`. -/
theorem balanced_tierA_exclusion {n k : Nat} (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n)
    (F : Vec n → Bool) (hbal : isBalanced n F)
    (B : Int) (q : Int) (hq : 0 ≤ q)
    (hB : B = (2 : Int) ^ k * (2 * q + 1))
    (hcap : ∀ a, -B ≤ walshBool F a ∧ walshBool F a ≤ B)
    (hEk : ((2 : Int) ^ n - (2 : Int) ^ (n - (k - 1))) * (B * B) +
           ((2 : Int) ^ (n - (k - 1)) - 1) * ((B - (2 : Int) ^ k) * (B - (2 : Int) ^ k)) <
           (2 : Int) ^ (2 * n)) : False := by
  have hBk : (2 : Int) ^ k ≤ B := by
    rw [hB]; have := two_pow_pos k
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ 2 * q + 1 by omega) (by omega : 0 ≤ (2 : Int) ^ k)
    omega
  have hzero : walshBool F zeroVec = 0 := walshBool_zero_of_balanced F hbal
  have hbal_step : ∀ j : Nat, 2 ≤ j → j < k →
      (∀ a, (2 : Int) ^ j ∣ walshBool F a) →
      ∀ a, (2 : Int) ^ (j + 1) ∣ walshBool F a := by
    intro j hj2 hjk hdiv
    let mj : Int := (2 : Int) ^ j
    have hmj : 0 < mj := two_pow_pos j
    have h2mj : (2 : Int) ^ (j + 1) = 2 * mj := by rw [Int.pow_succ, Int.mul_comm]
    have hBj : (2 : Int) ^ (j + 1) ∣ B := by
      rw [hB]; exact dvd_mul_right_of_dvd (two_pow_dvd_of_le (by omega))
    by_cases hall : ∀ a, (2 : Int) ^ (j + 1) ∣ walshBool F a
    · exact hall
    · exfalso
      let g : Vec n → Int := fun a => walshBool F a / mj + 0
      have hlive : ∃ a, g a % 2 = 1 := by
        apply Classical.byContradiction; intro h; apply hall; intro a
        have hne : g a % 2 ≠ 1 := fun e => h ⟨a, e⟩
        obtain ⟨t, ht⟩ := hdiv a
        have hqt : walshBool F a / mj = t := by
          rw [ht, Int.mul_ediv_cancel_left _ (Int.ne_of_gt hmj)]
        have ht2 : t % 2 = 0 := by dsimp only [g] at hne; rw [hqt, Int.add_zero] at hne; omega
        rw [h2mj, ht]
        exact ⟨t / 2, by rw [Int.mul_comm 2 mj, Int.mul_assoc]; congr 1; omega⟩
      have hdeg : ∀ ds : List (Vec n), ds.length = (j - 1) + 1 → ∀ a, diffs ds g a % 2 = 0 := by
        intro ds hlen a
        exact walshBool_quotient_deg (by omega) (by omega) F hdiv 0 ds (by omega) a
      have hrm := rm_min_distance (j - 1) g hdeg hlive
      have hdm : (2 : Int) ^ (j - 1) * (2 : Int) ^ (n - (j - 1)) = (2 : Int) ^ n := by
        rw [← int_pow_add]; congr 1; omega
      have hoc : (2 : Int) ^ (n - (j - 1)) ≤ oddCount g :=
        Int.le_of_mul_le_mul_left (by rw [hdm]; exact hrm) (two_pow_pos (j - 1))
      have hmj_le_B : mj ≤ B := by
        have : mj ≤ (2 : Int) ^ k := by
          have hk' : k = j + (k - j) := by omega
          conv => rhs; rw [hk', int_pow_add]
          dsimp only [mj]
          have := two_pow_pos (k - j)
          have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ (2 : Int) ^ (k - j) by omega)
                    (by omega : 0 ≤ (2 : Int) ^ j)
          rw [Int.mul_one] at this; exact this
        omega
      have hdiff_nn : 0 ≤ B * B - (B - mj) * (B - mj) := by
        have : (B - mj) * (B - mj) ≤ B * B := sq_le_of_abs_le (by omega) (by omega)
        omega
      have hg0 : g zeroVec % 2 = 0 := by simp [g, hzero]
      have hpt : ∀ a : Vec n,
          walshBool F a * walshBool F a + (if isZeroVec a then B * B else 0) ≤
          B * B - (B * B - (B - mj) * (B - mj)) * (if g a % 2 = 1 then 1 else 0) := by
        intro a
        cases ha0 : isZeroVec a
        · simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero]
          obtain ⟨hlo, hhi⟩ := hcap a
          by_cases hg : g a % 2 = 1
          · simp only [hg, ↓reduceIte, Int.mul_one]
            have hnd : ¬ (2 * mj) ∣ walshBool F a := by
              intro h2d; obtain ⟨u, hu⟩ := h2d
              have hqt : walshBool F a / mj = 2 * u := by
                have : walshBool F a = mj * (2 * u) := by rw [hu, Int.mul_comm 2 mj, Int.mul_assoc]
                rw [this, Int.mul_ediv_cancel_left _ (Int.ne_of_gt hmj)]
              dsimp only [g] at hg; rw [hqt, Int.add_zero] at hg; omega
            have hab := abs_le_sub_of_mod hmj hlo hhi (h2mj ▸ hBj) (hdiv a) hnd
            have hsq := sq_le_of_abs_le hab.1 hab.2; omega
          · simp only [hg, ↓reduceIte, Int.mul_zero, Int.sub_zero]
            exact sq_le_of_abs_le hlo hhi
        · have haz : a = zeroVec := (isZeroVec_true_iff a).mp ha0
          subst haz; simp [hzero, hg0]
      have hsum := sumVecs_mono hpt
      rw [sumVecs_add, walshBool_parseval, sumVecs_delta_zero,
          sumVecs_sub, sumVecs_const, sumVecs_mul_left] at hsum
      change (2 : Int) ^ (2 * n) + B * B ≤
        (2 : Int) ^ n * (B * B) - (B * B - (B - mj) * (B - mj)) * oddCount g at hsum
      have hmul := Int.mul_le_mul_of_nonneg_left hoc hdiff_nn
      have hEj_eq := energy_deficit_identity (n := n) (r := j) (by omega) (by omega) B
      have hEk_eq := energy_deficit_identity (n := n) (r := k) (by omega) (by omega) B
      have hEk_rew := (lin_energy_sub1_eq ((2 : Int) ^ n) ((2 : Int) ^ (n - (k - 1)))
                        (B * B) ((B - (2 : Int) ^ k) * (B - (2 : Int) ^ k))).symm
      have hpow_lt : (2 : Int) ^ (n + j + 1) < (2 : Int) ^ (n + k + 1) :=
        two_pow_lt_of_lt (by omega)
      have hsq_le : (B - (2 : Int) ^ k) * (B - (2 : Int) ^ k) ≤ B * B := by
        have := two_pow_pos k; exact sq_le_of_abs_le (by omega) (by omega)
      dsimp only [mj] at hsum hmul
      omega
  -- Induct j from 2 up to k:
  have hdiv_all : ∀ j : Nat, 2 ≤ j → j ≤ k → ∀ a : Vec n, (2 : Int) ^ j ∣ walshBool F a := by
    intro j hj2 hjk
    induction j with
    | zero => omega
    | succ j' ih =>
      by_cases h2 : j' = 1
      · subst h2; exact walshBool_dvd_four_of_balanced (by omega) F hbal
      · exact hbal_step j' (by omega) (by omega) (ih (by omega) (by omega))
  have hdivk := hdiv_all k hk2 (Nat.le_refl k)
  -- Final step at j = k: g(a) = W_F(a)/2^k + 1 has g(0) = 1 (ALWAYS LIVE!)
  let m : Int := (2 : Int) ^ k
  have hm : 0 < m := two_pow_pos k
  let g : Vec n → Int := fun a => walshBool F a / m + 1
  have hg0 : g zeroVec % 2 = 1 := by simp [g, hzero]
  have hdeg : ∀ ds : List (Vec n), ds.length = (k - 1) + 1 → ∀ a, diffs ds g a % 2 = 0 := by
    intro ds hlen a
    exact walshBool_quotient_deg (by omega) hkn F hdivk 1 ds (by omega) a
  have hrm := rm_min_distance (k - 1) g hdeg ⟨zeroVec, hg0⟩
  have hdm : (2 : Int) ^ (k - 1) * (2 : Int) ^ (n - (k - 1)) = (2 : Int) ^ n := by
    rw [← int_pow_add]; congr 1; omega
  have hoc : (2 : Int) ^ (n - (k - 1)) ≤ oddCount g :=
    Int.le_of_mul_le_mul_left (by rw [hdm]; exact hrm) (two_pow_pos (k - 1))
  have hdiff_nn : 0 ≤ B * B - (B - m) * (B - m) := by
    have : (B - m) * (B - m) ≤ B * B := sq_le_of_abs_le (by omega) (by omega)
    omega
  have hpt : ∀ a : Vec n,
      walshBool F a * walshBool F a + (if isZeroVec a then (B - m) * (B - m) else 0) ≤
      B * B - (B * B - (B - m) * (B - m)) * (if g a % 2 = 1 then 1 else 0) := by
    intro a
    cases ha0 : isZeroVec a
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero]
      obtain ⟨hlo, hhi⟩ := hcap a
      by_cases hg : g a % 2 = 1
      · simp only [hg, ↓reduceIte, Int.mul_one]
        have h2da : (2 * m) ∣ walshBool F a := by
          obtain ⟨t, ht⟩ := hdivk a
          have hqt : walshBool F a / m = t := by
            rw [ht, Int.mul_ediv_cancel_left _ (Int.ne_of_gt hm)]
          dsimp only [g] at hg; rw [hqt] at hg
          exact ⟨t / 2, by rw [ht, Int.mul_comm 2 m, Int.mul_assoc]; congr 1; omega⟩
        have hab := abs_le_sub_of_even_mod hm hlo hhi ⟨q, hB⟩ h2da
        have hsq := sq_le_of_abs_le hab.1 hab.2; omega
      · simp only [hg, ↓reduceIte, Int.mul_zero, Int.sub_zero]
        exact sq_le_of_abs_le hlo hhi
    · have haz : a = zeroVec := (isZeroVec_true_iff a).mp ha0
      subst haz; simp [hzero, hg0]; omega
  have hsum := sumVecs_mono hpt
  rw [sumVecs_add, walshBool_parseval, sumVecs_delta_zero,
      sumVecs_sub, sumVecs_const, sumVecs_mul_left] at hsum
  change (2 : Int) ^ (2 * n) + (B - m) * (B - m) ≤
    (2 : Int) ^ n * (B * B) - (B * B - (B - m) * (B - m)) * oddCount g at hsum
  have hmul := Int.mul_le_mul_of_nonneg_left hoc hdiff_nn
  have hlin := lin_energy_sub1_eq ((2 : Int) ^ n) ((2 : Int) ^ (n - (k - 1))) (B * B) ((B - m) * (B - m))
  dsimp only [m] at hsum hmul hlin
  omega

/-- Textbook nonlinearity wrapper for Master Theorem I-B (`balanced_tierA_exclusion`). -/
theorem balanced_tierA_no_nl {n k : Nat} (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n)
    (B : Int) (q : Int) (hq : 0 ≤ q)
    (hB : B = (2 : Int) ^ k * (2 * q + 1))
    (hEk : ((2 : Int) ^ n - (2 : Int) ^ (n - (k - 1))) * (B * B) +
           ((2 : Int) ^ (n - (k - 1)) - 1) * ((B - (2 : Int) ^ k) * (B - (2 : Int) ^ k)) <
           (2 : Int) ^ (2 * n))
    (d : Int) (hd : (2 : Int) ^ n - 2 * d ≤ B) :
    ¬ ∃ F : Vec n → Bool, isBalanced n F ∧ hasNonlinearityAtLeast n F d := by
  rintro ⟨F, hbal, hnl⟩
  exact balanced_tierA_exclusion hk2 hkn F hbal B q hq hB
    (abs_walshBool_le_of_nl F d B hnl hd) hEk

/-! ## Section 4: Master Theorem II (Hyperplane `L`-Descent Cascade — Tier B) -/

/-- Involutive coordinate swap of index `0` and index `p` in `F_2^(n+1)`. -/
private def swap0 {n : Nat} (p : Fin (n + 1)) (x : Vec (n + 1)) : Vec (n + 1) :=
  fun i => if i = ⟨0, Nat.zero_lt_succ n⟩ then x p
           else if i = p then x ⟨0, Nat.zero_lt_succ n⟩
           else x i

private theorem swap0_invol {n : Nat} (p : Fin (n + 1)) (x : Vec (n + 1)) :
    swap0 p (swap0 p x) = x := by
  funext i; unfold swap0
  by_cases hi0 : i = ⟨0, Nat.zero_lt_succ n⟩
  · subst hi0
    by_cases hp0 : p = ⟨0, Nat.zero_lt_succ n⟩
    · subst hp0; simp only [↓reduceIte]
    · simp only [↓reduceIte, hp0]
  · by_cases hip : i = p
    · subst hip; simp only [hi0, ↓reduceIte]
    · simp only [hi0, hip, ↓reduceIte]

private theorem dot_update {m : Nat} (q : Fin m) (u v : Vec m) (bu bv : Bool) :
    dot (fun i => if i = q then bu else u i) (fun i => if i = q then bv else v i) =
    xor (xor (bu && bv) (u q && v q)) (dot u v) := by
  induction m with
  | zero => exact Fin.elim0 q
  | succ m ih =>
    cases q with
    | mk j hj =>
      cases j with
      | zero =>
        have htail1 : tailVec (fun i => if i = ⟨0, hj⟩ then bu else u i) = tailVec u := by
          funext ⟨r, hr⟩
          have hne : (⟨r + 1, Nat.succ_lt_succ hr⟩ : Fin (m + 1)) ≠ ⟨0, hj⟩ := by
            intro h; have := congrArg Fin.val h; simp at this
          simp only [tailVec, hne, ↓reduceIte]
        have htail2 : tailVec (fun i => if i = ⟨0, hj⟩ then bv else v i) = tailVec v := by
          funext ⟨r, hr⟩
          have hne : (⟨r + 1, Nat.succ_lt_succ hr⟩ : Fin (m + 1)) ≠ ⟨0, hj⟩ := by
            intro h; have := congrArg Fin.val h; simp at this
          simp only [tailVec, hne, ↓reduceIte]
        unfold dot
        rw [htail1, htail2]
        simp only [↓reduceIte]
        cases bu <;> cases bv <;> cases u ⟨0, hj⟩ <;> cases v ⟨0, hj⟩ <;>
          cases dot (tailVec u) (tailVec v) <;> rfl
      | succ j' =>
        have h0 : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ ⟨j' + 1, hj⟩ := by
          intro h; cases h
        have htail1 : tailVec (fun i => if i = ⟨j' + 1, hj⟩ then bu else u i) =
            (fun i => if i = ⟨j', Nat.lt_of_succ_lt_succ hj⟩ then bu else tailVec u i) := by
          funext ⟨r, hr⟩
          simp only [tailVec]
          by_cases heq : r = j'
          · subst heq; simp
          · have hne1 : (⟨r + 1, Nat.succ_lt_succ hr⟩ : Fin (m + 1)) ≠ ⟨j' + 1, hj⟩ := by
              intro h; exact heq (Nat.succ.inj (Fin.mk.inj h))
            have hne2 : (⟨r, hr⟩ : Fin m) ≠ ⟨j', Nat.lt_of_succ_lt_succ hj⟩ := by
              intro h; exact heq (Fin.mk.inj h)
            simp [hne1, hne2]
        have htail2 : tailVec (fun i => if i = ⟨j' + 1, hj⟩ then bv else v i) =
            (fun i => if i = ⟨j', Nat.lt_of_succ_lt_succ hj⟩ then bv else tailVec v i) := by
          funext ⟨r, hr⟩
          simp only [tailVec]
          by_cases heq : r = j'
          · subst heq; simp
          · have hne1 : (⟨r + 1, Nat.succ_lt_succ hr⟩ : Fin (m + 1)) ≠ ⟨j' + 1, hj⟩ := by
              intro h; exact heq (Nat.succ.inj (Fin.mk.inj h))
            have hne2 : (⟨r, hr⟩ : Fin m) ≠ ⟨j', Nat.lt_of_succ_lt_succ hj⟩ := by
              intro h; exact heq (Fin.mk.inj h)
            simp [hne1, hne2]
        unfold dot
        rw [htail1, htail2]
        simp only [h0, ↓reduceIte]
        rw [ih ⟨j', Nat.lt_of_succ_lt_succ hj⟩ (tailVec u) (tailVec v)]
        change xor (u ⟨0, Nat.zero_lt_succ m⟩ && v ⟨0, Nat.zero_lt_succ m⟩)
               (xor (xor (bu && bv) (u ⟨j' + 1, hj⟩ && v ⟨j' + 1, hj⟩))
                    (dot (tailVec u) (tailVec v))) =
               xor (xor (bu && bv) (u ⟨j' + 1, hj⟩ && v ⟨j' + 1, hj⟩))
               (xor (u ⟨0, Nat.zero_lt_succ m⟩ && v ⟨0, Nat.zero_lt_succ m⟩)
                    (dot (tailVec u) (tailVec v)))
        cases (u ⟨0, Nat.zero_lt_succ m⟩ && v ⟨0, Nat.zero_lt_succ m⟩) <;>
          cases (xor (bu && bv) (u ⟨j' + 1, hj⟩ && v ⟨j' + 1, hj⟩)) <;>
          cases dot (tailVec u) (tailVec v) <;> rfl

private theorem swap0_dot {n : Nat} (p : Fin (n + 1)) (a x : Vec (n + 1)) :
    dot (swap0 p a) (swap0 p x) = dot a x := by
  cases p with
  | mk k hk =>
    cases k with
    | zero =>
      have hId : ∀ v : Vec (n + 1), swap0 ⟨0, hk⟩ v = v := by
        intro v; funext i; unfold swap0
        by_cases h : i = ⟨0, hk⟩
        · subst h; simp only [↓reduceIte]
        · simp only [h, ↓reduceIte]
      rw [hId a, hId x]
    | succ k' =>
      let q : Fin n := ⟨k', Nat.lt_of_succ_lt_succ hk⟩
      have htSwap : ∀ v : Vec (n + 1),
          tailVec (swap0 ⟨k' + 1, hk⟩ v) =
          (fun i => if i = q then v ⟨0, Nat.zero_lt_succ n⟩ else tailVec v i) := by
        intro v; funext ⟨r, hr⟩
        simp only [tailVec, swap0]
        have hne0 : (⟨r + 1, Nat.succ_lt_succ hr⟩ : Fin (n + 1)) ≠ ⟨0, Nat.zero_lt_succ n⟩ := by
          intro h; cases h
        simp only [hne0, ↓reduceIte]
        by_cases heq : r = k'
        · subst heq; simp [q]
        · have h1 : (⟨r + 1, Nat.succ_lt_succ hr⟩ : Fin (n + 1)) ≠ ⟨k' + 1, hk⟩ := by
            intro h; exact heq (Nat.succ.inj (Fin.mk.inj h))
          have h2 : (⟨r, hr⟩ : Fin n) ≠ q := by
            intro h; exact heq (Fin.mk.inj h)
          simp [h1, h2]
      unfold dot
      rw [htSwap a, htSwap x, dot_update q (tailVec a) (tailVec x)]
      simp only [swap0, ↓reduceIte]
      change xor (a ⟨k' + 1, hk⟩ && x ⟨k' + 1, hk⟩)
             (xor (xor (a ⟨0, Nat.zero_lt_succ n⟩ && x ⟨0, Nat.zero_lt_succ n⟩)
                       (a ⟨k' + 1, hk⟩ && x ⟨k' + 1, hk⟩))
                  (dot (tailVec a) (tailVec x))) =
             xor (a ⟨0, Nat.zero_lt_succ n⟩ && x ⟨0, Nat.zero_lt_succ n⟩)
                 (dot (tailVec a) (tailVec x))
      cases (a ⟨k' + 1, hk⟩ && x ⟨k' + 1, hk⟩) <;>
        cases (a ⟨0, Nat.zero_lt_succ n⟩ && x ⟨0, Nat.zero_lt_succ n⟩) <;>
        cases dot (tailVec a) (tailVec x) <;> rfl

private theorem sumVecs_swap0 {n : Nat} (p : Fin (n + 1)) (f : Vec (n + 1) → Int) :
    sumVecs (fun x => f (swap0 p x)) = sumVecs f := by
  cases p with
  | mk k hk =>
    cases k with
    | zero =>
      apply sumVecs_congr; intro x
      have hId : swap0 ⟨0, hk⟩ x = x := by
        funext i; unfold swap0
        by_cases h : i = ⟨0, hk⟩
        · subst h; simp only [↓reduceIte]
        · simp only [h, ↓reduceIte]
      rw [hId]
    | succ k' =>
      let q : Fin n := ⟨k', Nat.lt_of_succ_lt_succ hk⟩
      have hsplit : ∀ (m : Nat) (q : Fin m) (h : Bool → Vec m → Int),
          sumVecs (fun v : Vec m => h (v q) (fun i => if i = q then false else v i)) +
          sumVecs (fun v : Vec m => h (v q) (fun i => if i = q then true else v i)) =
          sumVecs (fun v : Vec m => h false v) + sumVecs (fun v : Vec m => h true v) := by
        intro m; induction m with
        | zero => intro q; exact Fin.elim0 q
        | succ m ih =>
          intro q h
          cases q with
          | mk j hj =>
            cases j with
            | zero =>
              simp only [sumVecs]
              have hc : ∀ (b1 b2 : Bool) (w : Vec m),
                  (fun i : Fin (m + 1) => if i = ⟨0, hj⟩ then b2 else consVec b1 w i) =
                  consVec b2 w := by
                intro b1 b2 w; funext ⟨r, hr⟩; cases r <;> rfl
              simp only [consVec_head, hc]
              omega
            | succ j' =>
              let q' : Fin m := ⟨j', Nat.lt_of_succ_lt_succ hj⟩
              simp only [sumVecs]
              have hc : ∀ (b1 b2 : Bool) (w : Vec m),
                  (fun i : Fin (m + 1) => if i = ⟨j' + 1, hj⟩ then b2 else consVec b1 w i) =
                  consVec b1 (fun i => if i = q' then b2 else w i) := by
                intro b1 b2 w; funext ⟨r, hr⟩
                cases r with
                | zero => rfl
                | succ r' =>
                  simp only [consVec]
                  by_cases heq : r' = j'
                  · subst heq; simp [q']
                  · have h1 : (⟨r' + 1, hr⟩ : Fin (m + 1)) ≠ ⟨j' + 1, hj⟩ := by
                      intro h; exact heq (Nat.succ.inj (Fin.mk.inj h))
                    have h2 : (⟨r', Nat.lt_of_succ_lt_succ hr⟩ : Fin m) ≠ q' := by
                      intro h; exact heq (Fin.mk.inj h)
                    simp [h1, h2]
              have hval : ∀ (b1 : Bool) (w : Vec m), consVec b1 w ⟨j' + 1, hj⟩ = w q' := fun _ _ => rfl
              simp only [hc, hval]
              have ih0 := ih q' (fun b w => h b (consVec false w))
              have ih1 := ih q' (fun b w => h b (consVec true w))
              omega
      have hswap_eq : ∀ (b : Bool) (v : Vec n),
          swap0 ⟨k' + 1, hk⟩ (consVec b v) =
          consVec (v q) (fun i => if i = q then b else v i) := by
        intro b v; funext ⟨r, hr⟩
        cases r with
        | zero => simp [swap0, consVec, q]
        | succ r' =>
          simp only [swap0, consVec]
          have hne0 : (⟨r' + 1, hr⟩ : Fin (n + 1)) ≠ ⟨0, Nat.zero_lt_succ n⟩ := by
            intro h; cases h
          simp only [hne0, ↓reduceIte]
          by_cases heq : r' = k'
          · subst heq; simp [q]
          · have h1 : (⟨r' + 1, hr⟩ : Fin (n + 1)) ≠ ⟨k' + 1, hk⟩ := by
              intro h; exact heq (Nat.succ.inj (Fin.mk.inj h))
            have h2 : (⟨r', Nat.lt_of_succ_lt_succ hr⟩ : Fin n) ≠ q := by
              intro h; exact heq (Fin.mk.inj h)
            simp [h1, h2]
      simp only [sumVecs, hswap_eq]
      exact hsplit n q (fun b v => f (consVec b v))

private def shear {n : Nat} (s : Vec (n + 1)) (x : Vec (n + 1)) : Vec (n + 1) :=
  consVec (dot s x) (tailVec x)

private def shearT {n : Nat} (s : Vec (n + 1)) (a : Vec (n + 1)) : Vec (n + 1) :=
  consVec (a ⟨0, Nat.zero_lt_succ n⟩)
          (if a ⟨0, Nat.zero_lt_succ n⟩ then xorVec (tailVec a) (tailVec s) else tailVec a)

private theorem shear_dot {n : Nat} (s a x : Vec (n + 1))
    (hs : s ⟨0, Nat.zero_lt_succ n⟩ = true) :
    dot a (shearT s x) = dot (shear s a) x := by
  have hs0 : dot s a = xor (a ⟨0, Nat.zero_lt_succ n⟩) (dot (tailVec s) (tailVec a)) := by
    conv => lhs; rw [← consVec_eta s, ← consVec_eta a, dot_cons, hs, Bool.true_and]
  unfold shear shearT
  conv => lhs; rw [← consVec_eta a, dot_cons]
  conv => rhs; rw [← consVec_eta x, dot_cons, hs0]
  cases hx0 : x ⟨0, Nat.zero_lt_succ n⟩
  · simp only [Bool.and_false, Bool.false_xor, Bool.false_eq_true, ↓reduceIte]
  · simp only [Bool.and_true, ↓reduceIte, dot_xor_right, dot_comm (tailVec a) (tailVec s)]
    cases a ⟨0, Nat.zero_lt_succ n⟩ <;> cases dot (tailVec s) (tailVec a) <;>
      cases dot (tailVec a) (tailVec x) <;> rfl

private theorem sumVecs_shearT {n : Nat} (s : Vec (n + 1)) (f : Vec (n + 1) → Int) :
    sumVecs (fun x => f (shearT s x)) = sumVecs f := by
  have h0 : ∀ v : Vec n, shearT s (consVec false v) = consVec false v := fun _ => rfl
  have h1 : ∀ v : Vec n, shearT s (consVec true v) = consVec true (xorVec v (tailVec s)) := fun _ => rfl
  simp only [sumVecs, h0, h1]
  rw [sumVecs_xor_shift (tailVec s) (fun v => f (consVec true v))]

private theorem shear_dot_s {n : Nat} (s : Vec (n + 1))
    (hs : s ⟨0, Nat.zero_lt_succ n⟩ = true) (b : Bool) (a' : Vec n) :
    dot (shear s (consVec b a')) s = b := by
  have h1 : dot s (consVec b a') = xor b (dot (tailVec s) a') := by
    conv => lhs; rw [← consVec_eta s, dot_cons, hs, Bool.true_and]
  unfold shear
  rw [tailVec_cons, h1]
  conv => lhs; arg 2; rw [← consVec_eta s]
  rw [dot_cons, hs, Bool.and_true, dot_comm a' (tailVec s)]
  cases b <;> cases dot (tailVec s) a' <;> rfl

private theorem shear_invol {n : Nat} (s a : Vec (n + 1))
    (hs : s ⟨0, Nat.zero_lt_succ n⟩ = true) :
    shear s (shear s a) = a := by
  have hhd : dot s (shear s a) = a ⟨0, Nat.zero_lt_succ n⟩ := by
    rw [dot_comm, ← consVec_eta a]
    exact shear_dot_s s hs (a ⟨0, Nat.zero_lt_succ n⟩) (tailVec a)
  unfold shear
  rw [tailVec_cons]
  have h2 : dot s (consVec (dot s a) (tailVec a)) = a ⟨0, Nat.zero_lt_succ n⟩ := hhd
  rw [h2, consVec_eta]

/-- Any function `g : F_2^n → ℤ` with `g(0) ≡ 0 (mod 2)` and all 2nd differences even
    is linear modulo 2: `g(a) % 2 = if dot s a then 1 else 0` for a vector `s`. -/
private theorem linear_mod2_of_diffs2 {n : Nat} (g : Vec n → Int)
    (hg0 : g zeroVec % 2 = 0)
    (hdeg : ∀ d1 d2 a : Vec n, diffs [d1, d2] g a % 2 = 0) :
    ∃ s : Vec n, ∀ a : Vec n, g a % 2 = if dot s a then 1 else 0 := by
  have hadd : ∀ u v : Vec n, g (xorVec u v) % 2 = (g u + g v) % 2 := by
    intro u v
    have hd := hdeg u v zeroVec
    simp only [diffs, diff, xorVec_zero_left] at hd
    rw [xorVec_comm v u] at hd
    omega
  clear hdeg
  induction n with
  | zero =>
    refine ⟨zeroVec, fun a => ?_⟩
    have ha : a = zeroVec := by funext i; exact Fin.elim0 i
    subst ha; simp [dot_zero_left, hg0]
  | succ m ih =>
    let g' : Vec m → Int := fun v => g (consVec false v)
    have hg'0 : g' zeroVec % 2 = 0 := by
      dsimp only [g']; rw [← zeroVec_cons]; exact hg0
    have hadd' : ∀ u v : Vec m, g' (xorVec u v) % 2 = (g' u + g' v) % 2 := by
      intro u v
      have := hadd (consVec false u) (consVec false v)
      rw [xorVec_cons, Bool.xor_false] at this
      exact this
    obtain ⟨s', hs'⟩ := ih g' hg'0 hadd'
    let e0 : Vec (m + 1) := consVec true zeroVec
    let b0 : Bool := decide (g e0 % 2 = 1)
    refine ⟨consVec b0 s', fun a => ?_⟩
    conv => lhs; rw [← consVec_eta a]
    conv => rhs; rw [← consVec_eta a]
    cases ha0 : a ⟨0, Nat.zero_lt_succ m⟩
    · rw [dot_cons, Bool.and_false, Bool.false_xor]
      exact hs' (tailVec a)
    · have hdecomp : consVec true (tailVec a) = xorVec e0 (consVec false (tailVec a)) := by
        simp only [e0, xorVec_cons, Bool.xor_false, xorVec_zero_left]
      conv => lhs; rw [hdecomp, hadd]
      rw [dot_cons, Bool.and_true]
      have ht := hs' (tailVec a)
      dsimp only [g'] at ht
      have hb0 : g e0 % 2 = if b0 then 1 else 0 := by
        dsimp only [b0]; by_cases h : g e0 % 2 = 1 <;> simp [h] <;> omega
      cases hb : b0 <;> cases hd : dot s' (tailVec a) <;>
        simp [hb, hd] at hb0 ht ⊢ <;> omega

private theorem half_quotient_deg {m j : Nat} (hj2 : 2 ≤ j)
    (v L : Vec m → Int) (hrepr : ∀ a, L a = 2 * walsh v a)
    (hdiv : ∀ a, (2 : Int) ^ j ∣ L a) (c : Int) :
    ∀ ds : List (Vec m), ds.length = j → ∀ a,
      diffs ds (fun b => L b / (2 : Int) ^ j + c) a % 2 = 0 := by
  intro ds hlen a
  let M : Int := (2 : Int) ^ j
  have hM : 0 < M := two_pow_pos j
  have hne : ds ≠ [] := by intro h; simp [h] at hlen; omega
  have hmul : ∀ b, M * (L b / M + c) = L b + M * c := by
    intro b; obtain ⟨t, ht⟩ := hdiv b
    have hqt : L b / M = t := by rw [ht, Int.mul_ediv_cancel_left _ (Int.ne_of_gt hM)]
    rw [hqt, Int.mul_add, ht]
  have e := diffs_mul_left ds M (fun b => L b / M + c) a
  have hadd : ∀ b, L b + M * c = L b - (-(M * c)) := fun b => by omega
  rw [diffs_congr ds hmul a, diffs_congr ds hadd a, diffs_sub,
      diffs_const ds hne (-(M * c)) a, Int.sub_zero,
      diffs_congr ds hrepr a, diffs_mul_left] at e
  obtain ⟨z, hz⟩ := diffs_walsh_dvd ds v a
  rw [hlen] at hz
  have hz' : M * diffs ds (fun b => L b / M + c) a = M * (2 * z) := by
    rw [← e, hz]; dsimp only [M]; rw [Int.mul_left_comm]
  have heq := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hM) hz'
  rw [heq]; omega

private theorem half_space_energy_bound {m r : Nat} (hr3 : 3 ≤ r) (hrm : r ≤ m)
    (v L : Vec m → Int) (hrepr : ∀ a, L a = 2 * walsh v a) (hdc : L zeroVec = 0)
    (B' q : Int) (hq : 0 ≤ q) (hB' : B' = (2 : Int) ^ r * (2 * q + 1))
    (hcap : ∀ a, -B' ≤ L a ∧ L a ≤ B')
    (hdiv8 : ∀ a, (8 : Int) ∣ L a) :
    sumVecs (fun a => L a * L a) ≤
      ((2 : Int) ^ m - (2 : Int) ^ (m - (r - 1))) * (B' * B') +
      ((2 : Int) ^ (m - (r - 1)) - 1) * ((B' - (2 : Int) ^ r) * (B' - (2 : Int) ^ r)) := by
  let E_top : Int :=
    ((2 : Int) ^ m - (2 : Int) ^ (m - (r - 1))) * (B' * B') +
    ((2 : Int) ^ (m - (r - 1)) - 1) * ((B' - (2 : Int) ^ r) * (B' - (2 : Int) ^ r))
  have hB'r : (2 : Int) ^ r ≤ B' := by
    rw [hB']; have := two_pow_pos r
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ 2 * q + 1 by omega) (by omega : 0 ≤ (2 : Int) ^ r)
    omega
  have hstep : ∀ j : Nat, 3 ≤ j → j < r →
      (∀ a, (2 : Int) ^ j ∣ L a) →
      (sumVecs (fun a => L a * L a) ≤ E_top) ∨ (∀ a, (2 : Int) ^ (j + 1) ∣ L a) := by
    intro j hj3 hjr hdiv
    by_cases hall : ∀ a, (2 : Int) ^ (j + 1) ∣ L a
    · exact Or.inr hall
    · left
      let mj : Int := (2 : Int) ^ j
      have hmj : 0 < mj := two_pow_pos j
      have h2mj : (2 : Int) ^ (j + 1) = 2 * mj := by rw [Int.pow_succ, Int.mul_comm]
      have hB'j : (2 : Int) ^ (j + 1) ∣ B' := by
        rw [hB']; exact dvd_mul_right_of_dvd (two_pow_dvd_of_le (by omega))
      let g : Vec m → Int := fun a => L a / mj + 0
      have hlive : ∃ a, g a % 2 = 1 := by
        apply Classical.byContradiction; intro h; apply hall; intro a
        have hne : g a % 2 ≠ 1 := fun e => h ⟨a, e⟩
        obtain ⟨t, ht⟩ := hdiv a
        have hqt : L a / mj = t := by rw [ht, Int.mul_ediv_cancel_left _ (Int.ne_of_gt hmj)]
        have ht2 : t % 2 = 0 := by dsimp only [g] at hne; rw [hqt, Int.add_zero] at hne; omega
        rw [h2mj, ht]
        exact ⟨t / 2, by rw [Int.mul_comm 2 mj, Int.mul_assoc]; congr 1; omega⟩
      have hdeg : ∀ ds : List (Vec m), ds.length = (j - 1) + 1 → ∀ a, diffs ds g a % 2 = 0 := by
        intro ds hlen a
        exact half_quotient_deg (by omega) v L hrepr hdiv 0 ds (by omega) a
      have hrm_d := rm_min_distance (j - 1) g hdeg hlive
      have hdm : (2 : Int) ^ (j - 1) * (2 : Int) ^ (m - (j - 1)) = (2 : Int) ^ m := by
        rw [← int_pow_add]; congr 1; omega
      have hoc : (2 : Int) ^ (m - (j - 1)) ≤ oddCount g :=
        Int.le_of_mul_le_mul_left (by rw [hdm]; exact hrm_d) (two_pow_pos (j - 1))
      have hmj_le : mj ≤ B' := by
        have : mj ≤ (2 : Int) ^ r := by
          have hr' : r = j + (r - j) := by omega
          conv => rhs; rw [hr', int_pow_add]
          dsimp only [mj]
          have := two_pow_pos (r - j)
          have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ (2 : Int) ^ (r - j) by omega)
                    (by omega : 0 ≤ (2 : Int) ^ j)
          rw [Int.mul_one] at this; exact this
        omega
      have hdiff_nn : 0 ≤ B' * B' - (B' - mj) * (B' - mj) := by
        have : (B' - mj) * (B' - mj) ≤ B' * B' := sq_le_of_abs_le (by omega) (by omega)
        omega
      have hg0 : g zeroVec % 2 = 0 := by simp [g, hdc]
      have hpt : ∀ a : Vec m,
          L a * L a + (if isZeroVec a then B' * B' else 0) ≤
          B' * B' - (B' * B' - (B' - mj) * (B' - mj)) * (if g a % 2 = 1 then 1 else 0) := by
        intro a
        cases ha0 : isZeroVec a
        · simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero]
          obtain ⟨hlo, hhi⟩ := hcap a
          by_cases hg : g a % 2 = 1
          · simp only [hg, ↓reduceIte, Int.mul_one]
            have hnd : ¬ (2 * mj) ∣ L a := by
              intro h2d; obtain ⟨u, hu⟩ := h2d
              have hqt : L a / mj = 2 * u := by
                have : L a = mj * (2 * u) := by rw [hu, Int.mul_comm 2 mj, Int.mul_assoc]
                rw [this, Int.mul_ediv_cancel_left _ (Int.ne_of_gt hmj)]
              dsimp only [g] at hg; rw [hqt, Int.add_zero] at hg; omega
            have hab := abs_le_sub_of_mod hmj hlo hhi (h2mj ▸ hB'j) (hdiv a) hnd
            have hsq := sq_le_of_abs_le hab.1 hab.2; omega
          · simp only [hg, ↓reduceIte, Int.mul_zero, Int.sub_zero]
            exact sq_le_of_abs_le hlo hhi
        · have haz : a = zeroVec := (isZeroVec_true_iff a).mp ha0
          subst haz; simp [hdc, hg0]
      have hsum := sumVecs_mono hpt
      rw [sumVecs_add, sumVecs_delta_zero, sumVecs_sub, sumVecs_const, sumVecs_mul_left] at hsum
      change sumVecs (fun a => L a * L a) + B' * B' ≤
        (2 : Int) ^ m * (B' * B') - (B' * B' - (B' - mj) * (B' - mj)) * oddCount g at hsum
      have hmul := Int.mul_le_mul_of_nonneg_left hoc hdiff_nn
      have hEj_eq := energy_deficit_identity (n := m) (r := j) (by omega) (by omega) B'
      have hEr_eq := energy_deficit_identity (n := m) (r := r) (by omega) hrm B'
      have hEtop_rew : E_top =
          (2 : Int) ^ m * (B' * B') -
          (B' * B' - (B' - (2 : Int) ^ r) * (B' - (2 : Int) ^ r)) * (2 : Int) ^ (m - (r - 1)) -
          (B' - (2 : Int) ^ r) * (B' - (2 : Int) ^ r) :=
        (lin_energy_sub1_eq ((2 : Int) ^ m) ((2 : Int) ^ (m - (r - 1)))
          (B' * B') ((B' - (2 : Int) ^ r) * (B' - (2 : Int) ^ r))).symm
      have hpow_lt : (2 : Int) ^ (m + j + 1) < (2 : Int) ^ (m + r + 1) :=
        two_pow_lt_of_lt (by omega)
      have hsq_le : (B' - (2 : Int) ^ r) * (B' - (2 : Int) ^ r) ≤ B' * B' := by
        have := two_pow_pos r; exact sq_le_of_abs_le (by omega) (by omega)
      dsimp only [mj] at hsum hmul
      omega
  have hind : ∀ j : Nat, 3 ≤ j → j ≤ r →
      (sumVecs (fun a => L a * L a) ≤ E_top) ∨ (∀ a, (2 : Int) ^ j ∣ L a) := by
    intro j hj3 hjr
    induction j with
    | zero => omega
    | succ j' ih =>
      by_cases h3 : j' = 2
      · subst h3; exact Or.inr (fun a => by simpa using hdiv8 a)
      · cases ih (by omega) (by omega) with
        | inl hle => exact Or.inl hle
        | inr hdiv => exact hstep j' (by omega) (by omega) hdiv
  cases hind r hr3 (Nat.le_refl r) with
  | inl hle => exact hle
  | inr hdivr =>
    let M : Int := (2 : Int) ^ r
    have hM : 0 < M := two_pow_pos r
    let g : Vec m → Int := fun a => L a / M + 1
    have hg0 : g zeroVec % 2 = 1 := by simp [g, hdc]
    have hdeg : ∀ ds : List (Vec m), ds.length = (r - 1) + 1 → ∀ a, diffs ds g a % 2 = 0 := by
      intro ds hlen a
      exact half_quotient_deg (by omega) v L hrepr hdivr 1 ds (by omega) a
    have hrm_dist := rm_min_distance (r - 1) g hdeg ⟨zeroVec, hg0⟩
    have hdm : (2 : Int) ^ (r - 1) * (2 : Int) ^ (m - (r - 1)) = (2 : Int) ^ m := by
      rw [← int_pow_add]; congr 1; omega
    have hoc : (2 : Int) ^ (m - (r - 1)) ≤ oddCount g :=
      Int.le_of_mul_le_mul_left (by rw [hdm]; exact hrm_dist) (two_pow_pos (r - 1))
    have hdiff_nn : 0 ≤ B' * B' - (B' - M) * (B' - M) := by
      have : (B' - M) * (B' - M) ≤ B' * B' := sq_le_of_abs_le (by omega) (by omega)
      omega
    have hpt : ∀ a : Vec m,
        L a * L a + (if isZeroVec a then (B' - M) * (B' - M) else 0) ≤
        B' * B' - (B' * B' - (B' - M) * (B' - M)) * (if g a % 2 = 1 then 1 else 0) := by
      intro a
      cases ha0 : isZeroVec a
      · simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero]
        obtain ⟨hlo, hhi⟩ := hcap a
        by_cases hg : g a % 2 = 1
        · simp only [hg, ↓reduceIte, Int.mul_one]
          have h2da : (2 * M) ∣ L a := by
            obtain ⟨t, ht⟩ := hdivr a
            have hqt : L a / M = t := by rw [ht, Int.mul_ediv_cancel_left _ (Int.ne_of_gt hM)]
            dsimp only [g] at hg; rw [hqt] at hg
            exact ⟨t / 2, by rw [ht, Int.mul_comm 2 M, Int.mul_assoc]; congr 1; omega⟩
          have hab := abs_le_sub_of_even_mod hM hlo hhi ⟨q, hB'⟩ h2da
          have hsq := sq_le_of_abs_le hab.1 hab.2; omega
        · simp only [hg, ↓reduceIte, Int.mul_zero, Int.sub_zero]
          exact sq_le_of_abs_le hlo hhi
      · have haz : a = zeroVec := (isZeroVec_true_iff a).mp ha0
        subst haz; simp [hdc, hg0]; omega
    have hsum := sumVecs_mono hpt
    rw [sumVecs_add, sumVecs_delta_zero, sumVecs_sub, sumVecs_const, sumVecs_mul_left] at hsum
    change sumVecs (fun a => L a * L a) + (B' - M) * (B' - M) ≤
      (2 : Int) ^ m * (B' * B') - (B' * B' - (B' - M) * (B' - M)) * oddCount g at hsum
    have hmul := Int.mul_le_mul_of_nonneg_left hoc hdiff_nn
    have hlin : (2 : Int) ^ m * (B' * B') -
        (B' * B' - (B' - M) * (B' - M)) * (2 : Int) ^ (m - (r - 1)) - (B' - M) * (B' - M) = E_top :=
      lin_energy_sub1_eq ((2 : Int) ^ m) ((2 : Int) ^ (m - (r - 1))) (B' * B') ((B' - M) * (B' - M))
    omega

/-- **Master Theorem II (Balanced Tier-B Hyperplane `L`-Descent Cascade):**
    For ANY `n = m + 1` (`m ≥ 3`), `3 ≤ r ≤ m`, and `B = B' + 4` with `B' = 2^r * (2q + 1)`
    (so `B ≡ 4 (mod 8)` and `v_2(B - 4) = r`), if the single hyperplane energy inequality holds,
    then NO balanced `(m + 1)`-variable Boolean function has `|W_F(a)| ≤ B` everywhere! -/
theorem balanced_tierB_exclusion {m r : Nat} (hr3 : 3 ≤ r) (hrm : r ≤ m)
    (F : Vec (m + 1) → Bool) (hbal : isBalanced (m + 1) F)
    (B' q : Int) (hq : 0 ≤ q) (hB' : B' = (2 : Int) ^ r * (2 * q + 1))
    (hcap : ∀ a, -(B' + 4) ≤ walshBool F a ∧ walshBool F a ≤ B' + 4)
    (hE : (2 : Int) ^ m * ((B' + 4) * (B' + 4)) +
          ((2 : Int) ^ m - (2 : Int) ^ (m - (r - 1))) * (B' * B') +
          ((2 : Int) ^ (m - (r - 1)) - 1) * ((B' - (2 : Int) ^ r) * (B' - (2 : Int) ^ r)) <
          (2 : Int) ^ (2 * (m + 1))) : False := by
  let B : Int := B' + 4
  have hB'r : (2 : Int) ^ r ≤ B' := by
    rw [hB']; have := two_pow_pos r
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ 2 * q + 1 by omega) (by omega : 0 ≤ (2 : Int) ^ r)
    omega
  have h8B' : (8 : Int) ∣ B' := by
    rw [hB']; have : r = 3 + (r - 3) := by omega
    rw [this, int_pow_add]
    exact ⟨(2 : Int) ^ (r - 3) * (2 * q + 1), by simp [Int.mul_assoc]⟩
  have hBodd4 : ∃ t : Int, B = 4 * (2 * t + 1) := by
    obtain ⟨u, hu⟩ := h8B'
    exact ⟨u, by dsimp only [B]; omega⟩
  have hdiv4 : ∀ a : Vec (m + 1), (4 : Int) ∣ walshBool F a :=
    walshBool_dvd_four_of_balanced (by omega) F hbal
  have hzero : walshBool F zeroVec = 0 := walshBool_zero_of_balanced F hbal
  let g2 : Vec (m + 1) → Int := fun a => walshBool F a / 4
  have hg2_0 : g2 zeroVec % 2 = 0 := by simp [g2, hzero]
  have hg2_deg : ∀ d1 d2 a : Vec (m + 1), diffs [d1, d2] g2 a % 2 = 0 := by
    intro d1 d2 a
    have h := walshBool_quotient_deg (j := 2) (by decide) (by omega) F hdiv4 0 [d1, d2] rfl a
    simpa only [g2, Int.add_zero] using h
  obtain ⟨s, hs⟩ := linear_mod2_of_diffs2 g2 hg2_0 hg2_deg
  by_cases hs0 : s = zeroVec
  · have hpt : ∀ a : Vec (m + 1),
        walshBool F a * walshBool F a + (if isZeroVec a then B' * B' else 0) ≤ B' * B' := by
      intro a
      cases ha0 : isZeroVec a
      · simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero]
        have h8a : (8 : Int) ∣ walshBool F a := by
          obtain ⟨t, ht⟩ := hdiv4 a
          have hqt : g2 a = t := by dsimp only [g2]; rw [ht]; omega
          have hdot := hs a; rw [hs0, dot_zero_left] at hdot; simp at hdot
          rw [hqt] at hdot
          exact ⟨t / 2, by omega⟩
        obtain ⟨hlo, hhi⟩ := hcap a
        have hab := abs_le_sub_of_even_mod (m := 4) (by decide) hlo hhi hBodd4 h8a
        have hBm : B - 4 = B' := by dsimp only [B]; omega
        rw [hBm] at hab
        exact sq_le_of_abs_le hab.1 hab.2
      · have haz : a = zeroVec := (isZeroVec_true_iff a).mp ha0
        subst haz; simp [hzero]
    have hsum := sumVecs_mono hpt
    rw [sumVecs_add, walshBool_parseval, sumVecs_delta_zero, sumVecs_const] at hsum
    have hB'pos : 0 < B' := by have := two_pow_pos r; omega
    have h2m_pos := two_pow_pos m
    have hEd := energy_deficit_identity (n := m) (r := r) (by omega) hrm B'
    have h1 : (2 : Int) ^ m * ((B' + 4) * (B' + 4)) =
        (2 : Int) ^ m * (B' * B') + 8 * ((2 : Int) ^ m * B') + 16 * (2 : Int) ^ m := by
      have hexp : (B' + 4) * (B' + 4) = B' * B' + (8 * B' + 16) := by
        rw [sq_add_expand]; omega
      rw [hexp, Int.mul_add, Int.mul_add, Int.mul_comm ((2 : Int) ^ m) 16, Int.mul_left_comm ((2 : Int) ^ m) 8 B']
      omega
    have h2 : ((2 : Int) ^ m - (2 : Int) ^ (m - (r - 1))) * (B' * B') +
              ((2 : Int) ^ (m - (r - 1)) - 1) * ((B' - (2 : Int) ^ r) * (B' - (2 : Int) ^ r)) =
              (2 : Int) ^ m * (B' * B') - 4 * ((2 : Int) ^ m * B') + (2 : Int) ^ (m + r + 1) -
              (B' - (2 : Int) ^ r) * (B' - (2 : Int) ^ r) := by
      rw [← lin_energy_sub1_eq, hEd]
    have hpow : (2 : Int) ^ (m + 1) * (B' * B') =
        (2 : Int) ^ m * (B' * B') + (2 : Int) ^ m * (B' * B') := by
      rw [Int.pow_succ, Int.mul_comm ((2 : Int) ^ m) 2, Int.mul_assoc]; omega
    have hsq_le : (B' - (2 : Int) ^ r) * (B' - (2 : Int) ^ r) ≤ B' * B' := by
      have := two_pow_pos r; exact sq_le_of_abs_le (by omega) (by omega)
    have hnn1 : 0 ≤ (2 : Int) ^ m * B' := Int.mul_nonneg (by omega) (by omega)
    have hnn2 : 0 ≤ (2 : Int) ^ (m + r + 1) := by have := two_pow_pos (m + r + 1); omega
    omega
  · have hexp : ∃ p : Fin (m + 1), s p = true := by
      apply Classical.byContradiction; intro h; apply hs0; funext i
      cases hsi : s i with
      | false => rfl
      | true => exact False.elim (h ⟨i, hsi⟩)
    obtain ⟨p, hp⟩ := hexp
    let s' : Vec (m + 1) := swap0 p s
    have hs'0 : s' ⟨0, Nat.zero_lt_succ m⟩ = true := by
      dsimp only [s', swap0]; simp [hp]
    let G : Vec (m + 1) → Bool := fun x => F (swap0 p (shearT s' x))
    have hspec : ∀ a : Vec (m + 1), walshBool G a = walshBool F (swap0 p (shear s' a)) := by
      intro a
      unfold walshBool walsh
      dsimp only [G]
      rw [← sumVecs_swap0 p (fun x => sign (F x) * sign (dot (swap0 p (shear s' a)) x))]
      rw [← sumVecs_shearT s' (fun x => sign (F (swap0 p x)) * sign (dot (swap0 p (shear s' a)) (swap0 p x)))]
      apply sumVecs_congr; intro x
      rw [swap0_dot, shear_dot s' (shear s' a) x hs'0, shear_invol s' a hs'0]
    let L : Vec m → Int := fun a' => walshBool G (consVec false a')
    let H : Vec m → Int := fun a' => walshBool G (consVec true a')
    let v : Vec m → Int := fun x' => (sign (G (consVec false x')) + sign (G (consVec true x'))) / 2
    have hL_repr : ∀ a' : Vec m, L a' = 2 * walsh v a' := by
      intro a'
      dsimp only [L, walshBool]
      rw [walsh_cons]
      simp only [sign, Bool.false_eq_true, ↓reduceIte, Int.one_mul]
      unfold walsh
      rw [← sumVecs_add, ← sumVecs_mul_left]
      apply sumVecs_congr; intro x'
      dsimp only [v]
      cases G (consVec false x') <;> cases G (consVec true x') <;> cases dot a' x' <;> rfl
    have hL_dc : L zeroVec = 0 := by
      dsimp only [L]; rw [hspec]
      have hz1 : shear s' (consVec false zeroVec) = zeroVec := by
        unfold shear; rw [← zeroVec_cons, dot_zero_right, tailVec_zeroVec]; exact zeroVec_cons.symm
      have hz2 : swap0 p zeroVec = zeroVec := by
        funext i; unfold swap0; by_cases h1 : i = ⟨0, Nat.zero_lt_succ m⟩ <;>
          by_cases h2 : i = p <;> simp [h1, h2, zeroVec]
      rw [hz1, hz2, hzero]
    have hL_div8 : ∀ a' : Vec m, (8 : Int) ∣ L a' := by
      intro a'
      dsimp only [L]; rw [hspec]
      let u : Vec (m + 1) := swap0 p (shear s' (consVec false a'))
      obtain ⟨t, ht⟩ := hdiv4 u
      have hdot : dot s u = false := by
        dsimp only [u]
        rw [← swap0_invol p s, swap0_dot, dot_comm (swap0 p s)]
        exact shear_dot_s s' hs'0 false a'
      have hmod := hs u; rw [hdot] at hmod; simp at hmod
      have hqt : g2 u = t := by dsimp only [g2]; rw [ht]; omega
      rw [hqt] at hmod
      exact ⟨t / 2, by rw [ht]; omega⟩
    have hL_cap : ∀ a' : Vec m, -B' ≤ L a' ∧ L a' ≤ B' := by
      intro a'
      have h8a := hL_div8 a'
      have hc := hcap (swap0 p (shear s' (consVec false a')))
      rw [← hspec] at hc
      have hab := abs_le_sub_of_even_mod (m := 4) (by decide) hc.1 hc.2 hBodd4 h8a
      have hBm : B - 4 = B' := by dsimp only [B]; omega
      rw [hBm] at hab; exact hab
    have hEL := half_space_energy_bound hr3 hrm v L hL_repr hL_dc B' q hq hB' hL_cap hL_div8
    have hEH : sumVecs (fun a' => H a' * H a') ≤ (2 : Int) ^ m * (B * B) := by
      have hpt : ∀ a' : Vec m, H a' * H a' ≤ B * B := by
        intro a'
        have hc := hcap (swap0 p (shear s' (consVec true a')))
        rw [← hspec] at hc
        exact sq_le_of_abs_le hc.1 hc.2
      have hsm := sumVecs_mono hpt
      rw [sumVecs_const] at hsm; exact hsm
    have htot : sumVecs (fun a => walshBool G a * walshBool G a) =
        sumVecs (fun a' => L a' * L a') + sumVecs (fun a' => H a' * H a') := rfl
    rw [walshBool_parseval] at htot
    dsimp only [B] at hEH
    omega

/-- Textbook nonlinearity wrapper for Master Theorem II (`balanced_tierB_exclusion`). -/
theorem balanced_tierB_no_nl {m r : Nat} (hr3 : 3 ≤ r) (hrm : r ≤ m)
    (B' q : Int) (hq : 0 ≤ q) (hB' : B' = (2 : Int) ^ r * (2 * q + 1))
    (hE : (2 : Int) ^ m * ((B' + 4) * (B' + 4)) +
          ((2 : Int) ^ m - (2 : Int) ^ (m - (r - 1))) * (B' * B') +
          ((2 : Int) ^ (m - (r - 1)) - 1) * ((B' - (2 : Int) ^ r) * (B' - (2 : Int) ^ r)) <
          (2 : Int) ^ (2 * (m + 1)))
    (d : Int) (hd : (2 : Int) ^ (m + 1) - 2 * d ≤ B' + 4) :
    ¬ ∃ F : Vec (m + 1) → Bool, isBalanced (m + 1) F ∧ hasNonlinearityAtLeast (m + 1) F d := by
  rintro ⟨F, hbal, hnl⟩
  exact balanced_tierB_exclusion hr3 hrm F hbal B' q hq hB'
    (abs_walshBool_le_of_nl F d (B' + 4) hnl hd) hE

/-! ## Section 5: Unconditional Infinite-Family Theorems (Pure `Nat` Irrationality of `√2`) -/

/-- Exact binary-digit recursion for `q(m) = ⌊2^(m - 2) * √2⌋` (`m ≥ 2`), pure `Init` (no `Nat.sqrt`). -/
def sqrtStep : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | m + 1 =>
    let q := sqrtStep m
    if (2 * q + 1) * (2 * q + 1) ≤ 2 ^ (2 * (m + 1) - 3) then 2 * q + 1 else 2 * q

/-- Exact balanced Parseval peak `B_bal(2m + 1) = 4 * (sqrtStep m + 1)` (valid for all `m ≥ 2`). -/
def parsevalBalPeak (m : Nat) : Int := 4 * ((sqrtStep m : Int) + 1)

/-- Exact balanced Parseval nonlinearity ceiling `2^(2m) - B_bal(2m+1)/2`. -/
def parsevalBalNL (m : Nat) : Int := (2 : Int) ^ (2 * m) - 2 * ((sqrtStep m : Int) + 1)

/-- An odd power of 2 is NEVER a perfect square. -/
private theorem odd_two_pow_ne_sq : ∀ k a : Nat, a * a ≠ 2 ^ (2 * k + 1)
  | 0, a, h => by
    have hcases : a = 0 ∨ a = 1 ∨ 2 ≤ a := by omega
    rcases hcases with rfl | rfl | h2
    · simp at h
    · simp at h
    · have : 4 ≤ a * a := Nat.mul_le_mul h2 h2
      simp at h; omega
  | k + 1, a, h => by
    have hpow : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by
      have : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [this, Nat.pow_add, Nat.mul_comm]
    rw [hpow] at h
    have ha_even : a % 2 = 0 := by
      by_cases ho : a % 2 = 0
      · exact ho
      · have h1 : a = 2 * (a / 2) + 1 := by omega
        have hsq : a * a = 4 * ((a / 2) * (a / 2) + (a / 2)) + 1 := by
          conv => lhs; rw [h1]
          simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
          have h4 : 2 * (a / 2) * (2 * (a / 2)) = 4 * ((a / 2) * (a / 2)) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm (a / 2) 2, ← Nat.mul_assoc]
          omega
        omega
    have ha2 : a = 2 * (a / 2) := by omega
    have hred : (a / 2) * (a / 2) = 2 ^ (2 * k + 1) := by
      have hsq : a * a = 4 * ((a / 2) * (a / 2)) := by
        conv => lhs; rw [ha2]
        rw [Nat.mul_assoc, Nat.mul_left_comm (a / 2) 2, ← Nat.mul_assoc]
      omega
    exact odd_two_pow_ne_sq k (a / 2) hred

private theorem sqrtStep_succ {m : Nat} (hm : 2 ≤ m) :
    sqrtStep (m + 1) = 2 * sqrtStep m ∨ sqrtStep (m + 1) = 2 * sqrtStep m + 1 := by
  cases m with
  | zero => omega
  | succ m' =>
    cases m' with
    | zero => omega
    | succ m'' =>
      simp only [sqrtStep]
      by_cases h : (2 * sqrtStep (m'' + 2) + 1) * (2 * sqrtStep (m'' + 2) + 1) ≤ 2 ^ (2 * (m'' + 3) - 3)
      · right; simp only [h, ↓reduceIte]
      · left; simp only [h, ↓reduceIte]

/-- `sqrtStep m` strictly brackets `2^(2m - 3)`: `q^2 < 2^(2m - 3) < (q + 1)^2` for all `m ≥ 2`. -/
private theorem sqrtStep_bounds {m : Nat} (hm : 2 ≤ m) :
    sqrtStep m * sqrtStep m < 2 ^ (2 * m - 3) ∧
    2 ^ (2 * m - 3) < (sqrtStep m + 1) * (sqrtStep m + 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ m' =>
      cases m' with
      | zero => decide
      | succ m'' =>
        obtain ⟨hlo, hhi⟩ := ih (by omega)
        have h4 : 2 ^ (2 * (m'' + 3) - 3) = 4 * 2 ^ (2 * (m'' + 2) - 3) := by
          have : 2 * (m'' + 3) - 3 = (2 * (m'' + 2) - 3) + 2 := by omega
          rw [this, Nat.pow_add, Nat.mul_comm]
        let q := sqrtStep (m'' + 2)
        have hlo' : q * q < 2 ^ (2 * (m'' + 2) - 3) := hlo
        have hhi' : 2 ^ (2 * (m'' + 2) - 3) < (q + 1) * (q + 1) := hhi
        have hsq_2q : (2 * q) * (2 * q) = 4 * (q * q) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm q 2, ← Nat.mul_assoc]
        have hsq_2q2 : (2 * q + 2) * (2 * q + 2) = 4 * ((q + 1) * (q + 1)) := by
          have : 2 * q + 2 = 2 * (q + 1) := by omega
          rw [this, Nat.mul_assoc, Nat.mul_left_comm (q + 1) 2, ← Nat.mul_assoc]
        have hne : ∀ a : Nat, a * a ≠ 2 ^ (2 * (m'' + 3) - 3) := by
          intro a
          have : 2 * (m'' + 3) - 3 = 2 * (m'' + 1) + 1 := by omega
          rw [this]; exact odd_two_pow_ne_sq (m'' + 1) a
        change (if (2 * q + 1) * (2 * q + 1) ≤ 2 ^ (2 * (m'' + 3) - 3) then 2 * q + 1 else 2 * q) *
               (if (2 * q + 1) * (2 * q + 1) ≤ 2 ^ (2 * (m'' + 3) - 3) then 2 * q + 1 else 2 * q) <
               2 ^ (2 * (m'' + 3) - 3) ∧
               2 ^ (2 * (m'' + 3) - 3) <
               ((if (2 * q + 1) * (2 * q + 1) ≤ 2 ^ (2 * (m'' + 3) - 3) then 2 * q + 1 else 2 * q) + 1) *
               ((if (2 * q + 1) * (2 * q + 1) ≤ 2 ^ (2 * (m'' + 3) - 3) then 2 * q + 1 else 2 * q) + 1)
        by_cases hle : (2 * q + 1) * (2 * q + 1) ≤ 2 ^ (2 * (m'' + 3) - 3)
        · simp only [hle, ↓reduceIte]
          have hlt := Nat.lt_of_le_of_ne hle (hne (2 * q + 1))
          have hhi2 : 2 ^ (2 * (m'' + 3) - 3) < (2 * q + 2) * (2 * q + 2) := by
            rw [h4, hsq_2q2]; omega
          exact ⟨hlt, hhi2⟩
        · simp only [hle, ↓reduceIte]
          have hlo2 : (2 * q) * (2 * q) < 2 ^ (2 * (m'' + 3) - 3) := by
            rw [h4, hsq_2q]; omega
          exact ⟨hlo2, by omega⟩

/-- Verification that `parsevalBalPeak m` IS the exact balanced Parseval peak for ALL `m ≥ 2`! -/
theorem parsevalBalPeak_exact {m : Nat} (hm : 2 ≤ m) :
    ((2 : Int) ^ (2 * m + 1) - 1) * ((parsevalBalPeak m - 4) * (parsevalBalPeak m - 4)) <
      (2 : Int) ^ (2 * (2 * m + 1)) ∧
    (2 : Int) ^ (2 * (2 * m + 1)) ≤
      ((2 : Int) ^ (2 * m + 1) - 1) * (parsevalBalPeak m * parsevalBalPeak m) := by
  obtain ⟨hlo, hhi⟩ := sqrtStep_bounds hm
  have hloI : ((sqrtStep m : Int) * (sqrtStep m : Int)) < (2 : Int) ^ (2 * m - 3) := by exact_mod_cast hlo
  have hhiI : (2 : Int) ^ (2 * m - 3) < ((sqrtStep m : Int) + 1) * ((sqrtStep m : Int) + 1) := by
    exact_mod_cast hhi
  have h16 : (16 : Int) * (2 : Int) ^ (2 * m - 3) = (2 : Int) ^ (2 * m + 1) := by
    have : 2 * m + 1 = 4 + (2 * m - 3) := by omega
    rw [this, int_pow_add]; rfl
  have hsq2 : (2 : Int) ^ (2 * (2 * m + 1)) = (2 : Int) ^ (2 * m + 1) * (2 : Int) ^ (2 * m + 1) := by
    rw [← int_pow_add]; congr 1; omega
  have hposN : (0 : Int) < (2 : Int) ^ (2 * m + 1) := two_pow_pos (2 * m + 1)
  have hNge16 : (16 : Int) ≤ (2 : Int) ^ (2 * m + 1) := by
    rw [← h16]; have := two_pow_pos (2 * m - 3); omega
  constructor
  · have heq : (parsevalBalPeak m - 4) * (parsevalBalPeak m - 4) =
        16 * ((sqrtStep m : Int) * (sqrtStep m : Int)) := by
      unfold parsevalBalPeak
      have hsub : 4 * ((sqrtStep m : Int) + 1) - 4 = 4 * (sqrtStep m : Int) := by omega
      rw [hsub, Int.mul_assoc, Int.mul_left_comm (sqrtStep m : Int) 4, ← Int.mul_assoc]; rfl
    rw [heq, hsq2]
    have hltN : 16 * ((sqrtStep m : Int) * (sqrtStep m : Int)) < (2 : Int) ^ (2 * m + 1) := by omega
    have hnn : 0 ≤ 16 * ((sqrtStep m : Int) * (sqrtStep m : Int)) :=
      Int.mul_nonneg (by decide) (int_sq_nonneg _)
    have m1 := Int.mul_le_mul_of_nonneg_right
      (show (2 : Int) ^ (2 * m + 1) - 1 ≤ (2 : Int) ^ (2 * m + 1) by omega) hnn
    have m2 := Int.mul_lt_mul_of_pos_left hltN hposN
    omega
  · have heq : parsevalBalPeak m * parsevalBalPeak m =
        16 * (((sqrtStep m : Int) + 1) * ((sqrtStep m : Int) + 1)) := by
      unfold parsevalBalPeak
      rw [Int.mul_assoc, Int.mul_left_comm ((sqrtStep m : Int) + 1) 4, ← Int.mul_assoc]; rfl
    rw [heq, hsq2]
    have hge : (2 : Int) ^ (2 * m + 1) + 16 ≤ 16 * (((sqrtStep m : Int) + 1) * ((sqrtStep m : Int) + 1)) := by omega
    have m1 := Int.mul_le_mul_of_nonneg_left hge (by omega : 0 ≤ (2 : Int) ^ (2 * m + 1) - 1)
    have hexp : ((2 : Int) ^ (2 * m + 1) - 1) * ((2 : Int) ^ (2 * m + 1) + 16) =
        (2 : Int) ^ (2 * m + 1) * (2 : Int) ^ (2 * m + 1) + 15 * (2 : Int) ^ (2 * m + 1) - 16 := by
      simp only [Int.sub_mul, Int.mul_add, Int.one_mul]
      rw [Int.mul_comm ((2 : Int) ^ (2 * m + 1)) 16]; omega
    omega

/-- Pure-`Nat` irrationality of `√2`: `sqrtStep` has infinitely many `01` transitions! -/
private theorem exists_transition_01 (M : Nat) :
    ∃ m : Nat, M ≤ m ∧ 3 ≤ m ∧ sqrtStep m % 2 = 0 ∧ sqrtStep (m + 1) = 2 * sqrtStep m + 1 := by
  let M0 : Nat := if M ≤ 3 then 3 else M
  have hlin : ∀ u : Nat, u < 2 ^ u := by
    intro u; induction u with
    | zero => decide
    | succ u ih => rw [Nat.pow_succ]; omega
  -- Claim 1: cannot stay all-zeros forever from any base!
  have h_exists_one : ∀ base : Nat, 2 ≤ base →
      ∃ k : Nat, base ≤ k ∧ sqrtStep (k + 1) = 2 * sqrtStep k + 1 := by
    intro base hbase
    apply Classical.byContradiction; intro hno
    have hall0 : ∀ t : Nat, sqrtStep (base + t) = 2 ^ t * sqrtStep base := by
      intro t; induction t with
      | zero => simp
      | succ t ih =>
        have hrec := sqrtStep_succ (show 2 ≤ base + t by omega)
        have hnot1 : sqrtStep (base + t + 1) ≠ 2 * sqrtStep (base + t) + 1 :=
          fun h1 => hno ⟨base + t, by omega, h1⟩
        have h0 : sqrtStep (base + t + 1) = 2 * sqrtStep (base + t) := by omega
        have : base + (t + 1) = base + t + 1 := by omega
        rw [this, h0, ih, Nat.pow_succ, Nat.mul_comm (2 ^ t) 2, Nat.mul_assoc]
    let t : Nat := 2 * sqrtStep base + 2
    have h2t_gt : 2 * sqrtStep base + 1 < 2 ^ t := by
      have h1 := hlin (2 * sqrtStep base + 2)
      change 2 * sqrtStep base + 1 < 2 ^ (2 * sqrtStep base + 2)
      omega
    obtain ⟨hlo_b, _⟩ := sqrtStep_bounds hbase
    obtain ⟨_, hhi_t⟩ := sqrtStep_bounds (show 2 ≤ base + t by omega)
    have hpow_eq : 2 ^ (2 * (base + t) - 3) = (2 ^ t * 2 ^ t) * 2 ^ (2 * base - 3) := by
      have : 2 * (base + t) - 3 = (t + t) + (2 * base - 3) := by omega
      rw [this, Nat.pow_add, Nat.pow_add]
    rw [hall0 t, hpow_eq] at hhi_t
    have hgap : sqrtStep base * sqrtStep base + 1 ≤ 2 ^ (2 * base - 3) := hlo_b
    have hmul : (2 ^ t * 2 ^ t) * (sqrtStep base * sqrtStep base) + (2 ^ t * 2 ^ t) ≤
        (2 ^ t * 2 ^ t) * 2 ^ (2 * base - 3) := by
      have := Nat.mul_le_mul_left (2 ^ t * 2 ^ t) hgap
      rwa [Nat.mul_add, Nat.mul_one] at this
    have hexp : (2 ^ t * sqrtStep base + 1) * (2 ^ t * sqrtStep base + 1) =
        (2 ^ t * 2 ^ t) * (sqrtStep base * sqrtStep base) + 2 ^ t * (2 * sqrtStep base) + 1 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      have hsq : 2 ^ t * sqrtStep base * (2 ^ t * sqrtStep base) =
          2 ^ t * 2 ^ t * (sqrtStep base * sqrtStep base) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm (sqrtStep base) (2 ^ t), ← Nat.mul_assoc]
      have hmid : 2 ^ t * sqrtStep base + 2 ^ t * sqrtStep base = 2 ^ t * (2 * sqrtStep base) := by
        rw [← Nat.mul_add]; congr 1; omega
      rw [hsq]; omega
    have h2t_pos : 1 ≤ 2 ^ t := nat_two_pow_pos t
    have hdom : 2 ^ t * (2 * sqrtStep base) + 1 < 2 ^ t * 2 ^ t := by
      have h1 : 2 ^ t * (2 * sqrtStep base + 1) < 2 ^ t * 2 ^ t :=
        Nat.mul_lt_mul_of_pos_left h2t_gt (by omega)
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
    omega
  -- Claim 2: cannot stay all-ones forever from any base!
  have h_exists_zero : ∀ base : Nat, 2 ≤ base →
      ∃ k : Nat, base ≤ k ∧ sqrtStep (k + 1) = 2 * sqrtStep k := by
    intro base hbase
    apply Classical.byContradiction; intro hno
    have hall1 : ∀ t : Nat, sqrtStep (base + t) + 1 = 2 ^ t * (sqrtStep base + 1) := by
      intro t; induction t with
      | zero => simp
      | succ t ih =>
        have hrec := sqrtStep_succ (show 2 ≤ base + t by omega)
        have hnot0 : sqrtStep (base + t + 1) ≠ 2 * sqrtStep (base + t) :=
          fun h0 => hno ⟨base + t, by omega, h0⟩
        have h1 : sqrtStep (base + t + 1) = 2 * sqrtStep (base + t) + 1 := by omega
        have : base + (t + 1) = base + t + 1 := by omega
        rw [this, h1, Nat.pow_succ]
        have : 2 * sqrtStep (base + t) + 1 + 1 = 2 * (sqrtStep (base + t) + 1) := by omega
        rw [this, ih, Nat.mul_comm (2 ^ t) 2, Nat.mul_assoc]
    let t : Nat := 2 * (sqrtStep base + 1) + 2
    have h2t_gt : 2 * (sqrtStep base + 1) < 2 ^ t := by
      have h1 := hlin (2 * (sqrtStep base + 1) + 2)
      change 2 * (sqrtStep base + 1) < 2 ^ (2 * (sqrtStep base + 1) + 2)
      omega
    obtain ⟨_, hhi_b⟩ := sqrtStep_bounds hbase
    obtain ⟨hlo_t, _⟩ := sqrtStep_bounds (show 2 ≤ base + t by omega)
    have hpow_eq : 2 ^ (2 * (base + t) - 3) = (2 ^ t * 2 ^ t) * 2 ^ (2 * base - 3) := by
      have : 2 * (base + t) - 3 = (t + t) + (2 * base - 3) := by omega
      rw [this, Nat.pow_add, Nat.pow_add]
    have hq1 := hall1 t
    have hgap : 2 ^ (2 * base - 3) + 1 ≤ (sqrtStep base + 1) * (sqrtStep base + 1) := hhi_b
    have hmul : (2 ^ t * 2 ^ t) * 2 ^ (2 * base - 3) + 2 ^ t * 2 ^ t ≤
        (2 ^ t * 2 ^ t) * ((sqrtStep base + 1) * (sqrtStep base + 1)) := by
      have := Nat.mul_le_mul_left (2 ^ t * 2 ^ t) hgap
      rwa [Nat.mul_add, Nat.mul_one] at this
    have hsq_eq : (sqrtStep (base + t) + 1) * (sqrtStep (base + t) + 1) =
        (2 ^ t * 2 ^ t) * ((sqrtStep base + 1) * (sqrtStep base + 1)) := by
      rw [hq1, Nat.mul_assoc, Nat.mul_left_comm (sqrtStep base + 1) (2 ^ t), ← Nat.mul_assoc]
    have hexp : (sqrtStep (base + t) + 1) * (sqrtStep (base + t) + 1) =
        sqrtStep (base + t) * sqrtStep (base + t) + 2 * sqrtStep (base + t) + 1 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    have hle_2q : 2 * sqrtStep (base + t) + 1 < 2 ^ t * (2 * (sqrtStep base + 1)) := by
      have : 2 * (sqrtStep (base + t) + 1) = 2 ^ t * (2 * (sqrtStep base + 1)) := by
        rw [hq1, Nat.mul_left_comm]
      omega
    have h2t_pos : 1 ≤ 2 ^ t := nat_two_pow_pos t
    have hdom : 2 ^ t * (2 * (sqrtStep base + 1)) < 2 ^ t * 2 ^ t :=
      Nat.mul_lt_mul_of_pos_left h2t_gt (by omega)
    rw [hpow_eq] at hlo_t
    omega
  -- Find a zero step `k0 ≥ M0`, then walk backwards from first one step `k1 ≥ k0 + 1`!
  have hM0_3 : 3 ≤ M0 := by dsimp only [M0]; split <;> omega
  have hM0_M : M ≤ M0 := by dsimp only [M0]; split <;> omega
  obtain ⟨k0, hk0_ge, hk0_zero⟩ := h_exists_zero M0 (by omega)
  obtain ⟨k1, hk1_ge, hk1_one⟩ := h_exists_one (k0 + 1) (by omega)
  have hwalk : ∀ d : Nat,
      sqrtStep (k0 + 1 + d + 1) = 2 * sqrtStep (k0 + 1 + d) + 1 →
      ∃ j : Nat, j ≤ d ∧ sqrtStep (k0 + 1 + j) % 2 = 0 ∧
        sqrtStep (k0 + 1 + j + 1) = 2 * sqrtStep (k0 + 1 + j) + 1 := by
    intro d; induction d with
    | zero =>
      intro h1
      refine ⟨0, Nat.le_refl 0, ?_, h1⟩
      have : k0 + 1 + 0 = k0 + 1 := by omega
      rw [this, hk0_zero]; omega
    | succ d' ih =>
      intro h1
      by_cases hev : sqrtStep (k0 + 1 + (d' + 1)) % 2 = 0
      · exact ⟨d' + 1, Nat.le_refl _, hev, h1⟩
      · have hrec := sqrtStep_succ (show 2 ≤ k0 + 1 + d' by omega)
        have hprev : sqrtStep (k0 + 1 + d' + 1) = 2 * sqrtStep (k0 + 1 + d') + 1 := by
          have : k0 + 1 + (d' + 1) = k0 + 1 + d' + 1 := by omega
          rw [this] at hev
          rcases hrec with h0 | h1'
          · rw [h0] at hev; omega
          · exact h1'
        obtain ⟨j, hjle, hjev, hj1⟩ := ih hprev
        exact ⟨j, by omega, hjev, hj1⟩
  obtain ⟨j, _, hjev, hj1⟩ := hwalk (k1 - (k0 + 1)) (by
    have : k0 + 1 + (k1 - (k0 + 1)) = k1 := by omega
    rw [this]; exact hk1_one)
  refine ⟨k0 + 1 + j, by omega, by omega, hjev, hj1⟩

private theorem sq_ne_two_pow_sub_one {m : Nat} (hm : 3 ≤ m) (x : Int) :
    x * x ≠ (2 : Int) ^ (2 * m - 1) - 1 := by
  have h4 : (4 : Int) ∣ (2 : Int) ^ (2 * m - 1) := by
    have : 2 * m - 1 = 2 + (2 * m - 3) := by omega
    rw [this, int_pow_add]; exact ⟨(2 : Int) ^ (2 * m - 3), rfl⟩
  obtain ⟨t, ht⟩ := h4
  intro heq
  have hmod : (x * x) % 4 = (x % 4) * (x % 4) % 4 := Int.mul_emod x x 4
  have hcases : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  have hsqmod : (x * x) % 4 = 0 ∨ (x * x) % 4 = 1 := by
    rw [hmod]
    rcases hcases with h | h | h | h <;> rw [h] <;> decide
  have hrhs : ((2 : Int) ^ (2 * m - 1) - 1) % 4 = 3 := by rw [ht]; omega
  rw [heq] at hsqmod
  omega

/-- Shared arithmetic core for `01` transitions: gives BOTH the unconstrained AND balanced `k = 2` inequalities! -/
private theorem transition_01_bounds {m : Nat} (hm3 : 3 ≤ m)
    (hev : sqrtStep m % 2 = 0) (h1 : sqrtStep (m + 1) = 2 * sqrtStep m + 1) :
    let B := parsevalBalPeak m
    let q : Int := (sqrtStep m / 2 : Nat)
    (0 ≤ q) ∧
    (B = (2 : Int) ^ 2 * (2 * q + 1)) ∧
    ((B - 2) * (B - 2) + 4 < (2 : Int) ^ (2 * m + 1)) ∧
    (((2 : Int) ^ (2 * m + 1) - (2 : Int) ^ (2 * m + 1 - (2 - 1))) * (B * B) +
     (2 : Int) ^ (2 * m + 1 - (2 - 1)) * ((B - (2 : Int) ^ 2) * (B - (2 : Int) ^ 2)) <
     (2 : Int) ^ (2 * (2 * m + 1))) := by
  intro B q
  have hqnn : 0 ≤ q := Int.ofNat_zero_le _
  have hB : B = (2 : Int) ^ 2 * (2 * q + 1) := by
    dsimp only [B, parsevalBalPeak, q]
    have hq_eq : sqrtStep m = 2 * (sqrtStep m / 2) := by omega
    have hqI : (sqrtStep m : Int) = 2 * (sqrtStep m / 2 : Nat) := by exact_mod_cast hq_eq
    omega
  obtain ⟨hlo', _⟩ := sqrtStep_bounds (show 2 ≤ m + 1 by omega)
  rw [h1] at hlo'
  have hpow_eq : 2 * (m + 1) - 3 = 2 * m - 1 := by omega
  rw [hpow_eq] at hlo'
  have hloI : ((2 * (sqrtStep m : Int) + 1) * (2 * (sqrtStep m : Int) + 1)) < (2 : Int) ^ (2 * m - 1) := by
    exact_mod_cast hlo'
  have hne := sq_ne_two_pow_sub_one hm3 (2 * (sqrtStep m : Int) + 1)
  have hstrict : (2 * (sqrtStep m : Int) + 1) * (2 * (sqrtStep m : Int) + 1) + 1 < (2 : Int) ^ (2 * m - 1) := by
    omega
  have hBsub2 : B - 2 = 2 * (2 * (sqrtStep m : Int) + 1) := by
    dsimp only [B, parsevalBalPeak]; omega
  have h4pow : 4 * (2 : Int) ^ (2 * m - 1) = (2 : Int) ^ (2 * m + 1) := by
    have : 2 * m + 1 = 2 + (2 * m - 1) := by omega
    rw [this, int_pow_add]; rfl
  have hB2_lt : (B - 2) * (B - 2) + 4 < (2 : Int) ^ (2 * m + 1) := by
    rw [hBsub2]
    have hsq4 : (2 * (2 * (sqrtStep m : Int) + 1)) * (2 * (2 * (sqrtStep m : Int) + 1)) =
        4 * ((2 * (sqrtStep m : Int) + 1) * (2 * (sqrtStep m : Int) + 1)) := by
      rw [Int.mul_assoc, Int.mul_left_comm (2 * (sqrtStep m : Int) + 1) 2, ← Int.mul_assoc]; rfl
    rw [hsq4]; omega
  have hEk : ((2 : Int) ^ (2 * m + 1) - (2 : Int) ^ (2 * m + 1 - (2 - 1))) * (B * B) +
      (2 : Int) ^ (2 * m + 1 - (2 - 1)) * ((B - (2 : Int) ^ 2) * (B - (2 : Int) ^ 2)) <
      (2 : Int) ^ (2 * (2 * m + 1)) := by
    have hidx : 2 * m + 1 - (2 - 1) = 2 * m := by omega
    rw [hidx]
    have h2n : (2 : Int) ^ (2 * m + 1) = 2 * (2 : Int) ^ (2 * m) := by rw [Int.pow_succ, Int.mul_comm]
    have hsq2 : (2 : Int) ^ (2 * (2 * m + 1)) = (2 : Int) ^ (2 * m + 1) * (2 : Int) ^ (2 * m + 1) := by
      rw [← int_pow_add]; congr 1; omega
    have hident : ((2 : Int) ^ (2 * m + 1) - (2 : Int) ^ (2 * m)) * (B * B) +
        (2 : Int) ^ (2 * m) * ((B - 4) * (B - 4)) =
        (2 : Int) ^ (2 * m + 1) * ((B - 2) * (B - 2) + 4) := by
      have h1 : (B - 4) * (B - 4) = B * B - 8 * B + 16 := by rw [sq_sub_expand]; omega
      have h2 : (B - 2) * (B - 2) + 4 = B * B - 4 * B + 8 := by rw [sq_sub_expand]; omega
      rw [h2n, h1, h2]
      have hsub : 2 * (2 : Int) ^ (2 * m) - (2 : Int) ^ (2 * m) = (2 : Int) ^ (2 * m) := by omega
      rw [hsub, ← Int.mul_add, Int.mul_comm 2 ((2 : Int) ^ (2 * m)), Int.mul_assoc]
      congr 1; omega
    change ((2 : Int) ^ (2 * m + 1) - (2 : Int) ^ (2 * m)) * (B * B) +
        (2 : Int) ^ (2 * m) * ((B - 4) * (B - 4)) < (2 : Int) ^ (2 * (2 * m + 1))
    rw [hident, hsq2]
    exact Int.mul_lt_mul_of_pos_left hB2_lt (two_pow_pos (2 * m + 1))
  exact ⟨hqnn, hB, hB2_lt, hEk⟩

/-- **UNCONDITIONAL INFINITE-FAMILY THEOREM 1 (`infinitely_many_odd_beat_balanced_parseval`):**
    For EVERY `M : Nat`, there exists an ODD dimension `n = 2m + 1 ≥ M` such that
    NO balanced `n`-variable Boolean function achieves the classical balanced Parseval
    nonlinearity ceiling `parsevalBalNL m` (equivalently `nl_bal(2m+1) ≤ parsevalBalNL m - 2`)! -/
theorem infinitely_many_odd_beat_balanced_parseval (M : Nat) :
    ∃ m : Nat, M ≤ 2 * m + 1 ∧ 3 ≤ m ∧
      ¬ ∃ F : Vec (2 * m + 1) → Bool,
          isBalanced (2 * m + 1) F ∧ hasNonlinearityAtLeast (2 * m + 1) F (parsevalBalNL m) := by
  obtain ⟨m, hmM, hm3, hev, h1⟩ := exists_transition_01 M
  refine ⟨m, by omega, hm3, ?_⟩
  obtain ⟨hqnn, hB, _, hEk_unc⟩ := transition_01_bounds hm3 hev h1
  have hEk : ((2 : Int) ^ (2 * m + 1) - (2 : Int) ^ (2 * m + 1 - (2 - 1))) *
             (parsevalBalPeak m * parsevalBalPeak m) +
             ((2 : Int) ^ (2 * m + 1 - (2 - 1)) - 1) *
             ((parsevalBalPeak m - (2 : Int) ^ 2) * (parsevalBalPeak m - (2 : Int) ^ 2)) <
             (2 : Int) ^ (2 * (2 * m + 1)) := by
    have hnn := int_sq_nonneg (parsevalBalPeak m - (2 : Int) ^ 2)
    have hsub : ((2 : Int) ^ (2 * m + 1 - (2 - 1)) - 1) *
        ((parsevalBalPeak m - (2 : Int) ^ 2) * (parsevalBalPeak m - (2 : Int) ^ 2)) =
        (2 : Int) ^ (2 * m + 1 - (2 - 1)) *
        ((parsevalBalPeak m - (2 : Int) ^ 2) * (parsevalBalPeak m - (2 : Int) ^ 2)) -
        ((parsevalBalPeak m - (2 : Int) ^ 2) * (parsevalBalPeak m - (2 : Int) ^ 2)) := by
      rw [Int.sub_mul, Int.one_mul]
    omega
  have hhd : (2 : Int) ^ (2 * m + 1) - 2 * parsevalBalNL m ≤ parsevalBalPeak m := by
    unfold parsevalBalNL parsevalBalPeak
    rw [Int.pow_succ]; omega
  exact balanced_tierA_no_nl (n := 2 * m + 1) (k := 2) (by decide) (by omega)
    (parsevalBalPeak m) (sqrtStep m / 2 : Nat) hqnn hB hEk (parsevalBalNL m) hhd

/-- **UNCONDITIONAL INFINITE-FAMILY THEOREM 2 (`infinitely_many_odd_unconstrained_zero_free`):**
    For EVERY `M : Nat`, there exists an ODD dimension `n = 2m + 1 ≥ M` such that
    EVERY (even UNBALANCED!) Boolean function `F : F_2^n → Bool` attaining the unconstrained
    Parseval bound `|W_F(a)| ≤ parsevalBalPeak m` MUST satisfy `W_F(a) ≡ 4 (mod 8)` for ALL `a` —
    in particular, its Walsh spectrum is completely ZERO-FREE (`∀ a, W_F(a) ≠ 0`)! -/
theorem infinitely_many_odd_unconstrained_zero_free (M : Nat) :
    ∃ m : Nat, M ≤ 2 * m + 1 ∧ 3 ≤ m ∧
      ∀ F : Vec (2 * m + 1) → Bool,
        hasNonlinearityAtLeast (2 * m + 1) F (parsevalBalNL m) →
        ∀ a : Vec (2 * m + 1), walshBool F a % 8 = 4 ∧ walshBool F a ≠ 0 := by
  obtain ⟨m, hmM, hm3, hev, h1⟩ := exists_transition_01 M
  refine ⟨m, by omega, hm3, ?_⟩
  intro F hnl a
  obtain ⟨hqnn, hB, hB2_lt, hEk⟩ := transition_01_bounds hm3 hev h1
  have hhd : (2 : Int) ^ (2 * m + 1) - 2 * parsevalBalNL m ≤ parsevalBalPeak m := by
    unfold parsevalBalNL parsevalBalPeak
    rw [Int.pow_succ]; omega
  have hres := unconstrained_exact_residue (n := 2 * m + 1) (k := 2) (by decide) (by omega)
    F (parsevalBalPeak m) (sqrtStep m / 2 : Nat) hqnn hB (by omega)
    (abs_walshBool_le_of_nl F (parsevalBalNL m) (parsevalBalPeak m) hnl hhd) hEk a
  refine ⟨hres, ?_⟩
  intro hz; rw [hz] at hres; omega

/-! ## Section 6: Concrete Kernel-Verified Odd-Dimension Corollaries (`n = 7..41`) -/

/-- `n = 7`: `nl_bal(7) ≤ 56` (beats balanced Parseval `58`, `B = 12, k = 2`). -/
theorem no_balanced_7var_nl58 :
    ¬ ∃ F : Vec 7 → Bool, isBalanced 7 F ∧ hasNonlinearityAtLeast 7 F 58 :=
  balanced_tierA_no_nl (n := 7) (k := 2) (by decide) (by decide) 12 1 (by decide)
    (by decide) (by decide) 58 (by decide)

/-- `n = 9`: `nl_bal(9) ≤ 242` (beats balanced Parseval `244`, `B = 24, k = 3`). -/
theorem no_balanced_9var_nl244 :
    ¬ ∃ F : Vec 9 → Bool, isBalanced 9 F ∧ hasNonlinearityAtLeast 9 F 244 :=
  balanced_tierA_no_nl (n := 9) (k := 3) (by decide) (by decide) 24 1 (by decide)
    (by decide) (by decide) 244 (by decide)

/-- `n = 13`: `nl_bal(13) ≤ 4048` (beats balanced Parseval `4050`, `B = 92, k = 2`). -/
theorem no_balanced_13var_nl4050 :
    ¬ ∃ F : Vec 13 → Bool, isBalanced 13 F ∧ hasNonlinearityAtLeast 13 F 4050 :=
  balanced_tierA_no_nl (n := 13) (k := 2) (by decide) (by decide) 92 11 (by decide)
    (by decide) (by decide) 4050 (by decide)

/-- `n = 17`: `nl_bal(17) ≤ 65352` (beats balanced Parseval `65354`, `B = 364, k = 2`). -/
theorem no_balanced_17var_nl65354 :
    ¬ ∃ F : Vec 17 → Bool, isBalanced 17 F ∧ hasNonlinearityAtLeast 17 F 65354 :=
  balanced_tierA_no_nl (n := 17) (k := 2) (by decide) (by decide) 364 45 (by decide)
    (by decide) (by decide) 65354 (by decide)

/-- `n = 27`: `nl_bal(27) ≤ 67103068` (beats balanced Parseval `67103070` via Tier-B `L`-descent! `B = 11588, r = 6`). -/
theorem no_balanced_27var_nl67103070 :
    ¬ ∃ F : Vec 27 → Bool, isBalanced 27 F ∧ hasNonlinearityAtLeast 27 F 67103070 :=
  balanced_tierB_no_nl (m := 26) (r := 6) (by decide) (by decide) 11584 90 (by decide)
    (by decide) (by decide) 67103070 (by decide)

/-- `n = 29`: `nl_bal(29) ≤ 268423868` (beats balanced Parseval `268423870`, `B = 23172, k = 2`). -/
theorem no_balanced_29var_nl268423870 :
    ¬ ∃ F : Vec 29 → Bool, isBalanced 29 F ∧ hasNonlinearityAtLeast 29 F 268423870 :=
  balanced_tierA_no_nl (n := 29) (k := 2) (by decide) (by decide) 23172 2896 (by decide)
    (by decide) (by decide) 268423870 (by decide)

/-- `n = 33`: `nl_bal(33) ≤ 4294920952` (beats balanced Parseval `4294920954` via Tier-B `L`-descent! `B = 92684, r = 3`). -/
theorem no_balanced_33var_nl4294920954 :
    ¬ ∃ F : Vec 33 → Bool, isBalanced 33 F ∧ hasNonlinearityAtLeast 33 F 4294920954 :=
  balanced_tierB_no_nl (m := 32) (r := 3) (by decide) (by decide) 92680 5792 (by decide)
    (by decide) (by decide) 4294920954 (by decide)

/-- `n = 35`: `nl_bal(35) ≤ 17179776500` (beats balanced Parseval `17179776502`, `B = 185364, k = 2`). -/
theorem no_balanced_35var_nl17179776502 :
    ¬ ∃ F : Vec 35 → Bool, isBalanced 35 F ∧ hasNonlinearityAtLeast 35 F 17179776502 :=
  balanced_tierA_no_nl (n := 35) (k := 2) (by decide) (by decide) 185364 23170 (by decide)
    (by decide) (by decide) 17179776502 (by decide)

/-- `n = 37`: `nl_bal(37) ≤ 68719291370` (beats balanced Parseval `68719291372`, `B = 370728, k = 3`). -/
theorem no_balanced_37var_nl68719291372 :
    ¬ ∃ F : Vec 37 → Bool, isBalanced 37 F ∧ hasNonlinearityAtLeast 37 F 68719291372 :=
  balanced_tierA_no_nl (n := 37) (k := 3) (by decide) (by decide) 370728 23170 (by decide)
    (by decide) (by decide) 68719291372 (by decide)

/-- `n = 39`: `nl_bal(39) ≤ 274877536214` (beats balanced Parseval `274877536216`, `B = 741456, k = 4`). -/
theorem no_balanced_39var_nl274877536216 :
    ¬ ∃ F : Vec 39 → Bool, isBalanced 39 F ∧ hasNonlinearityAtLeast 39 F 274877536216 :=
  balanced_tierA_no_nl (n := 39) (k := 4) (by decide) (by decide) 741456 23170 (by decide)
    (by decide) (by decide) 274877536216 (by decide)

/-- `n = 41`: `nl_bal(41) ≤ 1099510886318` (beats balanced Parseval `1099510886320`, `B = 1482912, k = 5`!). -/
theorem no_balanced_41var_nl1099510886320 :
    ¬ ∃ F : Vec 41 → Bool, isBalanced 41 F ∧ hasNonlinearityAtLeast 41 F 1099510886320 :=
  balanced_tierA_no_nl (n := 41) (k := 5) (by decide) (by decide) 1482912 23170 (by decide)
    (by decide) (by decide) 1099510886320 (by decide)

/-! ## Section 7 (v3): Exact Coverage of the Two Cascades -/

/-- Tier-A energy, polynomial form (`N = T s'`, `s = 2 s'`). -/
private theorem energyA_bal_poly (T s B : Int) :
    (T * s - T) * (B * B) + (T - 1) * ((B - 2 * s) * (B - 2 * s)) =
    T * s * (B * B - 4 * B + 4 * s) - (B - 2 * s) * (B - 2 * s) := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.one_mul,
    Int.mul_one, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  simp only [← Int.mul_assoc]
  omega

private theorem energyA_unc_poly (T s B : Int) :
    (T * s - T) * (B * B) + T * ((B - 2 * s) * (B - 2 * s)) =
    T * s * (B * B - 4 * B + 4 * s) := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.one_mul,
    Int.mul_one, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  simp only [← Int.mul_assoc]
  omega

/-- Tier-B energy, polynomial form (`2^M = T s'`, `s = 2 s'`, `N = 2 T s'`). -/
private theorem energyB_poly (T s B : Int) :
    T * s * ((B + 4) * (B + 4)) + (T * s - T) * (B * B) + (T - 1) * ((B - 2 * s) * (B - 2 * s)) =
    2 * (T * s) * ((B + 1) * (B + 1) + 7 + 2 * s) - (B - 2 * s) * (B - 2 * s) := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.one_mul,
    Int.mul_one, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  simp only [← Int.mul_assoc]
  omega

/-- `p^2 < 2^(2m-3)` iff `p ≤ sqrtStep m`. -/
private theorem sq_lt_iff_le_sqrtStep {m : Nat} (hm : 2 ≤ m) (p : Nat) :
    p * p < 2 ^ (2 * m - 3) ↔ p ≤ sqrtStep m := by
  obtain ⟨hlo, hhi⟩ := sqrtStep_bounds hm
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro hlt
    have : (sqrtStep m + 1) * (sqrtStep m + 1) ≤ p * p := Nat.mul_le_mul hlt hlt
    omega
  · intro h
    have : p * p ≤ sqrtStep m * sqrtStep m := Nat.mul_le_mul h h
    omega

private theorem sqrtStep_succ_eq {m : Nat} (hm : 2 ≤ m) :
    sqrtStep (m + 1) = 2 * sqrtStep m + sqrtStep (m + 1) % 2 := by
  rcases sqrtStep_succ hm with h | h <;> omega

private theorem cast_sq_lt (p e : Nat) :
    p * p < 2 ^ e ↔ (p : Int) * (p : Int) < (2 : Int) ^ e := by
  constructor <;> intro h <;> exact_mod_cast h

/-- Tier-A digit link: `(P - 2)^2 < 2^(2m+1)` iff the bit `b_(m+1)` is `1`. -/
private theorem digitA {m : Nat} (hm : 3 ≤ m) :
    (parsevalBalPeak m - 2) * (parsevalBalPeak m - 2) < (2 : Int) ^ (2 * m + 1) ↔
    sqrtStep (m + 1) % 2 = 1 := by
  have hS := sqrtStep_succ_eq (m := m) (by omega)
  have hiff := sq_lt_iff_le_sqrtStep (m := m + 1) (by omega) (2 * sqrtStep m + 1)
  have hidx : 2 * (m + 1) - 3 = 2 * m - 1 := by omega
  rw [hidx, cast_sq_lt] at hiff
  have hP : parsevalBalPeak m - 2 = 2 * (2 * (sqrtStep m : Int) + 1) := by
    unfold parsevalBalPeak; omega
  have h4 : (2 : Int) ^ (2 * m + 1) = 4 * (2 : Int) ^ (2 * m - 1) := by
    have : 2 * m + 1 = 2 + (2 * m - 1) := by omega
    rw [this, int_pow_add]; rfl
  have hsq : (2 * (2 * (sqrtStep m : Int) + 1)) * (2 * (2 * (sqrtStep m : Int) + 1)) =
      4 * ((2 * (sqrtStep m : Int) + 1) * (2 * (sqrtStep m : Int) + 1)) := by
    rw [Int.mul_assoc, Int.mul_left_comm (2 * (sqrtStep m : Int) + 1) 2, ← Int.mul_assoc]; rfl
  rw [hP, hsq, h4]
  have hcast : ((2 * sqrtStep m + 1 : Nat) : Int) = 2 * (sqrtStep m : Int) + 1 := by push_cast; rfl
  rw [hcast] at hiff
  constructor
  · intro h; have := hiff.mp (by omega); omega
  · intro h; have := hiff.mpr (by omega); omega

/-- Tier-B digit link: `(P - 3)^2 < 2^(2m+1)` iff `b_(m+1) = 1` or `b_(m+2) = 1`. -/
private theorem digitB {m : Nat} (hm : 3 ≤ m) :
    (parsevalBalPeak m - 3) * (parsevalBalPeak m - 3) < (2 : Int) ^ (2 * m + 1) ↔
    (sqrtStep (m + 1) % 2 = 1 ∨ sqrtStep (m + 2) % 2 = 1) := by
  have hS1 := sqrtStep_succ_eq (m := m) (by omega)
  have hS2 : sqrtStep (m + 2) = 2 * sqrtStep (m + 1) + sqrtStep (m + 2) % 2 :=
    sqrtStep_succ_eq (m := m + 1) (by omega)
  have hiff := sq_lt_iff_le_sqrtStep (m := m + 2) (by omega) (4 * sqrtStep m + 1)
  have hidx : 2 * (m + 2) - 3 = 2 * m + 1 := by omega
  rw [hidx, cast_sq_lt] at hiff
  have hP : parsevalBalPeak m - 3 = 4 * (sqrtStep m : Int) + 1 := by
    unfold parsevalBalPeak; omega
  have hcast : ((4 * sqrtStep m + 1 : Nat) : Int) = 4 * (sqrtStep m : Int) + 1 := by push_cast; rfl
  rw [hcast] at hiff
  rw [hP]
  constructor
  · intro h; have := hiff.mp h; omega
  · intro h; exact hiff.mpr (by omega)

/-- Facts about the balanced peak `P = 4 (sqrtStep m + 1)` and `N = 2^(2m+1)`. -/
private theorem peak_facts {m : Nat} (hm : 3 ≤ m) :
    (parsevalBalPeak m - 4) * (parsevalBalPeak m - 4) < (2 : Int) ^ (2 * m + 1) ∧
    (2 : Int) ^ (2 * m + 1) < parsevalBalPeak m * parsevalBalPeak m ∧
    parsevalBalPeak m ≤ (2 : Int) ^ (m + 1) ∧ 2 ≤ sqrtStep m := by
  obtain ⟨hlo, hhi⟩ := sqrtStep_bounds (m := m) (by omega)
  rw [cast_sq_lt] at hlo
  have hhiI : (2 : Int) ^ (2 * m - 3) < ((sqrtStep m : Int) + 1) * ((sqrtStep m : Int) + 1) := by
    exact_mod_cast hhi
  have h16 : (2 : Int) ^ (2 * m + 1) = 16 * (2 : Int) ^ (2 * m - 3) := by
    have : 2 * m + 1 = 4 + (2 * m - 3) := by omega
    rw [this, int_pow_add]; rfl
  have e1 : (parsevalBalPeak m - 4) * (parsevalBalPeak m - 4) =
      16 * ((sqrtStep m : Int) * (sqrtStep m : Int)) := by
    have : parsevalBalPeak m - 4 = 4 * (sqrtStep m : Int) := by unfold parsevalBalPeak; omega
    rw [this, Int.mul_assoc, Int.mul_left_comm (sqrtStep m : Int) 4, ← Int.mul_assoc]; rfl
  have e2 : parsevalBalPeak m * parsevalBalPeak m =
      16 * (((sqrtStep m : Int) + 1) * ((sqrtStep m : Int) + 1)) := by
    unfold parsevalBalPeak
    rw [Int.mul_assoc, Int.mul_left_comm ((sqrtStep m : Int) + 1) 4, ← Int.mul_assoc]; rfl
  -- S + 1 ≤ 2^(m-1)
  have hS : sqrtStep m + 1 ≤ 2 ^ (m - 1) := by
    apply Nat.le_of_not_lt
    intro hlt
    have hge : 2 ^ (m - 1) ≤ sqrtStep m := by omega
    have hsq : 2 ^ (m - 1) * 2 ^ (m - 1) ≤ sqrtStep m * sqrtStep m := Nat.mul_le_mul hge hge
    have hpw : 2 ^ (m - 1) * 2 ^ (m - 1) = 2 * 2 ^ (2 * m - 3) := by
      rw [← Nat.pow_add]
      have : m - 1 + (m - 1) = (2 * m - 3) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    have hlo' : sqrtStep m * sqrtStep m < 2 ^ (2 * m - 3) := by exact_mod_cast hlo
    omega
  have hSI : (sqrtStep m : Int) + 1 ≤ (2 : Int) ^ (m - 1) := by exact_mod_cast hS
  have h4 : (2 : Int) ^ (m + 1) = 4 * (2 : Int) ^ (m - 1) := by
    have : m + 1 = 2 + (m - 1) := by omega
    rw [this, int_pow_add]; rfl
  have h8 : 8 ≤ 2 ^ (2 * m - 3) := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 3 ≤ 2 * m - 3 by omega)
    simpa using this
  have hS2 : 2 ≤ sqrtStep m := by
    apply Nat.le_of_not_lt
    intro hlt
    have : (sqrtStep m + 1) * (sqrtStep m + 1) ≤ 2 * 2 := Nat.mul_le_mul (by omega) (by omega)
    omega
  refine ⟨by rw [e1, h16]; omega, by rw [e2, h16]; omega, ?_, hS2⟩
  unfold parsevalBalPeak; rw [h4]; omega

private theorem sq_mono {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b :=
  Int.mul_le_mul hab hab ha (Int.le_trans ha hab)

/-- Tier-A gap: `2^n - (B - 2)^2 ≡ -4 (mod 4 s)`, so a positive gap is at least `4 s - 4`. -/
private theorem tierA_gap {n k : Nat} (hk2 : 2 ≤ k) (hkn : k + 2 ≤ n) (B q : Int)
    (hB : B = (2 : Int) ^ k * (2 * q + 1))
    (hpos : (B - 2) * (B - 2) < (2 : Int) ^ n) :
    (B - 2) * (B - 2) + 4 * (2 : Int) ^ k - 4 ≤ (2 : Int) ^ n := by
  have hs : (2 : Int) ^ k = 4 * (2 : Int) ^ (k - 2) := by
    have : k = 2 + (k - 2) := by omega
    conv => lhs; rw [this]
    rw [int_pow_add]; rfl
  have hN : (2 : Int) ^ n = 16 * ((2 : Int) ^ (k - 2) * (2 : Int) ^ (n - k - 2)) := by
    have : n = 4 + ((k - 2) + (n - k - 2)) := by omega
    conv => lhs; rw [this]
    rw [int_pow_add, int_pow_add]; rfl
  have htpos : 0 < (2 : Int) ^ (k - 2) := two_pow_pos _
  generalize (2 : Int) ^ (k - 2) = t at hs hN htpos
  generalize (2 : Int) ^ (n - k - 2) = M at hN
  rw [hs] at hB ⊢; rw [hN] at hpos ⊢; subst hB
  have hexp : (4 * t * (2 * q + 1) - 2) * (4 * t * (2 * q + 1) - 2) =
      16 * (t * (t * (2 * q + 1) * (2 * q + 1) - (2 * q + 1))) + 4 := by
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.one_mul, Int.mul_one,
      Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    simp only [← Int.mul_assoc]
    omega
  rw [hexp] at hpos ⊢
  generalize t * (2 * q + 1) * (2 * q + 1) - (2 * q + 1) = w at hpos ⊢
  have e : t * M - t * w = t * (M - w) := (Int.mul_sub t M w).symm
  have h1 : 1 ≤ M - w := by
    apply Int.not_lt.mp
    intro hlt
    have := Int.mul_le_mul_of_nonneg_left (show M - w ≤ 0 by omega) (Int.le_of_lt htpos)
    rw [Int.mul_zero] at this
    omega
  have := Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt htpos)
  rw [Int.mul_one] at this
  omega

/-- Tier-B gap: `2^n - (B' + 1)^2 ≡ -1 (mod 2 s)`, so a positive gap is at least `2 s - 1`. -/
private theorem tierB_gap {n r : Nat} (hr1 : 1 ≤ r) (hrn : r + 1 ≤ n) (B q : Int)
    (hB : B = (2 : Int) ^ r * (2 * q + 1))
    (hpos : (B + 1) * (B + 1) < (2 : Int) ^ n) :
    (B + 1) * (B + 1) + 2 * (2 : Int) ^ r - 1 ≤ (2 : Int) ^ n := by
  have hs : (2 : Int) ^ r = 2 * (2 : Int) ^ (r - 1) := by
    have : r = 1 + (r - 1) := by omega
    conv => lhs; rw [this]
    rw [int_pow_add]; rfl
  have hN : (2 : Int) ^ n = 4 * ((2 : Int) ^ (r - 1) * (2 : Int) ^ (n - r - 1)) := by
    have : n = 2 + ((r - 1) + (n - r - 1)) := by omega
    conv => lhs; rw [this]
    rw [int_pow_add, int_pow_add]; rfl
  have htpos : 0 < (2 : Int) ^ (r - 1) := two_pow_pos _
  generalize (2 : Int) ^ (r - 1) = t at hs hN htpos
  generalize (2 : Int) ^ (n - r - 1) = M at hN
  rw [hs] at hB ⊢; rw [hN] at hpos ⊢; subst hB
  have hexp : (2 * t * (2 * q + 1) + 1) * (2 * t * (2 * q + 1) + 1) =
      4 * (t * (t * (2 * q + 1) * (2 * q + 1) + (2 * q + 1))) + 1 := by
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.one_mul, Int.mul_one,
      Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    simp only [← Int.mul_assoc]
    omega
  rw [hexp] at hpos ⊢
  generalize t * (2 * q + 1) * (2 * q + 1) + (2 * q + 1) = w at hpos ⊢
  have e : t * M - t * w = t * (M - w) := (Int.mul_sub t M w).symm
  have h1 : 1 ≤ M - w := by
    apply Int.not_lt.mp
    intro hlt
    have := Int.mul_le_mul_of_nonneg_left (show M - w ≤ 0 by omega) (Int.le_of_lt htpos)
    rw [Int.mul_zero] at this
    omega
  have := Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt htpos)
  rw [Int.mul_one] at this
  omega

private theorem two_pow_odd_mod3 : ∀ m : Nat, (2 : Int) ^ (2 * m + 1) % 3 = 2
  | 0 => by decide
  | m + 1 => by
    have h := two_pow_odd_mod3 m
    have : 2 * (m + 1) + 1 = 2 + (2 * m + 1) := by omega
    rw [this, int_pow_add]
    change (4 * (2 : Int) ^ (2 * m + 1)) % 3 = 2
    omega

private theorem sq_mod3 (x : Int) : (x * x) % 3 = 0 ∨ (x * x) % 3 = 1 := by
  have hmod : (x * x) % 3 = (x % 3) * (x % 3) % 3 := Int.mul_emod x x 3
  have hcases : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rw [hmod]
  rcases hcases with h | h | h <;> rw [h] <;> decide

private theorem peakA_ne {m : Nat} (hm : 3 ≤ m) :
    (parsevalBalPeak m - 2) * (parsevalBalPeak m - 2) ≠ (2 : Int) ^ (2 * m + 1) := by
  intro h
  have hP : parsevalBalPeak m - 2 = 2 * (2 * (sqrtStep m : Int) + 1) := by
    unfold parsevalBalPeak; omega
  have h4 : (2 : Int) ^ (2 * m + 1) = 4 * (2 : Int) ^ (2 * (m - 1) + 1) := by
    have : 2 * m + 1 = 2 + (2 * (m - 1) + 1) := by omega
    rw [this, int_pow_add]; rfl
  have hsq : (2 * (2 * (sqrtStep m : Int) + 1)) * (2 * (2 * (sqrtStep m : Int) + 1)) =
      4 * ((2 * (sqrtStep m : Int) + 1) * (2 * (sqrtStep m : Int) + 1)) := by
    rw [Int.mul_assoc, Int.mul_left_comm (2 * (sqrtStep m : Int) + 1) 2, ← Int.mul_assoc]; rfl
  rw [hP, hsq, h4] at h
  have h' : (2 * (sqrtStep m : Int) + 1) * (2 * (sqrtStep m : Int) + 1) = (2 : Int) ^ (2 * (m - 1) + 1) := by
    omega
  have hN : (2 * sqrtStep m + 1) * (2 * sqrtStep m + 1) = 2 ^ (2 * (m - 1) + 1) := by exact_mod_cast h'
  exact odd_two_pow_ne_sq (m - 1) _ hN

private theorem peakB_ne {m : Nat} :
    (parsevalBalPeak m - 3) * (parsevalBalPeak m - 3) ≠ (2 : Int) ^ (2 * m + 1) := by
  intro h
  have hP : parsevalBalPeak m - 3 = ((4 * sqrtStep m + 1 : Nat) : Int) := by
    unfold parsevalBalPeak; push_cast; omega
  rw [hP] at h
  have hN : (4 * sqrtStep m + 1) * (4 * sqrtStep m + 1) = 2 ^ (2 * m + 1) := by exact_mod_cast h
  exact odd_two_pow_ne_sq m _ hN

private theorem s_le_of_decomp {k : Nat} {B q : Int} (hq : 0 ≤ q)
    (hB : B = (2 : Int) ^ k * (2 * q + 1)) : (2 : Int) ^ k ≤ B := by
  have h := Int.mul_nonneg (Int.le_of_lt (two_pow_pos k)) (show 0 ≤ 2 * q by omega)
  rw [hB, Int.mul_add, Int.mul_one]; omega

private theorem pow_le_imp_le {a b : Nat} (h : (2 : Int) ^ a ≤ (2 : Int) ^ b) : a ≤ b := by
  apply Nat.le_of_not_lt; intro hlt
  have := two_pow_lt_of_lt hlt; omega

private theorem four_le_two_pow {k : Nat} (hk : 2 ≤ k) : (4 : Int) ≤ (2 : Int) ^ k := by
  have : k = 2 + (k - 2) := by omega
  rw [this, int_pow_add]
  have := two_pow_pos (k - 2)
  change (4 : Int) ≤ 4 * (2 : Int) ^ (k - 2); omega

/-- **Tier-A exact criterion (v3).** At the balanced peak, the balanced Tier-A energy inequality
    holds iff `(B - 2)^2 < 2^(2m+1)`, iff the bit `b_(m+1)` of `√2` is `1`. -/
theorem tierA_exact_criterion {m k : Nat} (hm : 3 ≤ m) (hk2 : 2 ≤ k) (hkn : k + 1 ≤ 2 * m + 1)
    (B q : Int) (hq : 0 ≤ q) (hBP : B = parsevalBalPeak m) (hB : B = (2 : Int) ^ k * (2 * q + 1)) :
    ((((2 : Int) ^ (2 * m + 1) - (2 : Int) ^ (2 * m + 1 - (k - 1))) * (B * B) +
       ((2 : Int) ^ (2 * m + 1 - (k - 1)) - 1) * ((B - (2 : Int) ^ k) * (B - (2 : Int) ^ k)) <
       (2 : Int) ^ (2 * (2 * m + 1))) ↔
      (B - 2) * (B - 2) < (2 : Int) ^ (2 * m + 1)) ∧
    ((B - 2) * (B - 2) < (2 : Int) ^ (2 * m + 1) ↔ sqrtStep (m + 1) % 2 = 1) := by
  refine ⟨?_, by rw [hBP]; exact digitA hm⟩
  obtain ⟨hP4, _, hPle, _⟩ := peak_facts hm
  rw [← hBP] at hP4 hPle
  have hsB := s_le_of_decomp hq hB
  have hs4 := four_le_two_pow hk2
  have hkm : k ≤ m + 1 := pow_le_imp_le (Int.le_trans hsB hPle)
  have hne : (B - 2) * (B - 2) ≠ (2 : Int) ^ (2 * m + 1) := by rw [hBP]; exact peakA_ne hm
  -- energy in normal form
  have hN : (2 : Int) ^ (2 * m + 1) = (2 : Int) ^ (2 * m + 1 - (k - 1)) * (2 : Int) ^ (k - 1) := by
    rw [← int_pow_add]; congr 1; omega
  have hs : (2 : Int) ^ k = 2 * (2 : Int) ^ (k - 1) := by
    have : k = 1 + (k - 1) := by omega
    conv => lhs; rw [this]
    rw [int_pow_add]; rfl
  have hNN : (2 : Int) ^ (2 * (2 * m + 1)) = (2 : Int) ^ (2 * m + 1) * (2 : Int) ^ (2 * m + 1) := by
    rw [← int_pow_add]; congr 1; omega
  have key : ((2 : Int) ^ (2 * m + 1) - (2 : Int) ^ (2 * m + 1 - (k - 1))) * (B * B) +
      ((2 : Int) ^ (2 * m + 1 - (k - 1)) - 1) * ((B - (2 : Int) ^ k) * (B - (2 : Int) ^ k)) =
      (2 : Int) ^ (2 * m + 1) * ((B - 2) * (B - 2) - 4 + 2 * (2 : Int) ^ k) -
      (B - (2 : Int) ^ k) * (B - (2 : Int) ^ k) := by
    have e := energyA_bal_poly ((2 : Int) ^ (2 * m + 1 - (k - 1))) ((2 : Int) ^ (k - 1)) B
    rw [← hN, ← hs] at e
    rw [e, sq_sub_expand B 2]
    congr 2; rw [hs]; omega
  rw [key, hNN]
  have hgap_pre := tierA_gap (n := 2 * m + 1) hk2 (by omega) B q hB
  generalize hNdef : (2 : Int) ^ (2 * m + 1) = N at *
  generalize hX : (B - 2) * (B - 2) = X at *
  have hNpos : 0 < N := by rw [← hNdef]; exact two_pow_pos _
  have hsq_s : (B - (2 : Int) ^ k) * (B - (2 : Int) ^ k) < N := by
    have := sq_mono (show 0 ≤ B - (2 : Int) ^ k by omega) (show B - (2 : Int) ^ k ≤ B - 4 by omega)
    omega
  have hsq_nn := int_sq_nonneg (B - (2 : Int) ^ k)
  constructor
  · intro hE
    apply Int.not_le.mp; intro hge
    have hge' : N + 1 ≤ X := by omega
    have := Int.mul_le_mul_of_nonneg_left (show N + 5 ≤ X - 4 + 2 * (2 : Int) ^ k by omega)
      (Int.le_of_lt hNpos)
    rw [Int.mul_add] at this
    omega
  · intro hlt
    have hgap := hgap_pre hlt
    have := Int.mul_le_mul_of_nonneg_left (show X - 4 + 2 * (2 : Int) ^ k ≤ N - 8 by omega)
      (Int.le_of_lt hNpos)
    rw [Int.mul_sub] at this
    omega

/-- **Tier-B exact criterion (v3).** With `B' = P - 4` (the Tier-B shape needs `8 ∣ B'`, i.e.
    `b_m = 0`), the Tier-B energy inequality on `2m + 1` variables holds iff
    `(P - 3)^2 < 2^(2m+1)`, iff `b_(m+1) = 1` or `b_(m+2) = 1`. -/
theorem tierB_exact_criterion {m r : Nat} (hm : 3 ≤ m) (hr3 : 3 ≤ r) (hrm : r ≤ 2 * m)
    (B' q : Int) (hq : 0 ≤ q) (hBP : B' + 4 = parsevalBalPeak m)
    (hB' : B' = (2 : Int) ^ r * (2 * q + 1)) :
    (((2 : Int) ^ (2 * m) * ((B' + 4) * (B' + 4)) +
       ((2 : Int) ^ (2 * m) - (2 : Int) ^ (2 * m - (r - 1))) * (B' * B') +
       ((2 : Int) ^ (2 * m - (r - 1)) - 1) * ((B' - (2 : Int) ^ r) * (B' - (2 : Int) ^ r)) <
       (2 : Int) ^ (2 * (2 * m + 1))) ↔
      (B' + 1) * (B' + 1) < (2 : Int) ^ (2 * m + 1)) ∧
    ((B' + 1) * (B' + 1) < (2 : Int) ^ (2 * m + 1) ↔
      (sqrtStep (m + 1) % 2 = 1 ∨ sqrtStep (m + 2) % 2 = 1)) := by
  have hB1 : B' + 1 = parsevalBalPeak m - 3 := by omega
  refine ⟨?_, by rw [hB1]; exact digitB hm⟩
  obtain ⟨hP4, _, _, _⟩ := peak_facts hm
  have hP4' : B' * B' < (2 : Int) ^ (2 * m + 1) := by
    have : B' = parsevalBalPeak m - 4 := by omega
    rw [this]; exact hP4
  have hsB := s_le_of_decomp hq hB'
  have hs8 : (8 : Int) ≤ (2 : Int) ^ r := by
    have : r = 3 + (r - 3) := by omega
    rw [this, int_pow_add]
    have := two_pow_pos (r - 3)
    change (8 : Int) ≤ 8 * (2 : Int) ^ (r - 3); omega
  have hne : (B' + 1) * (B' + 1) ≠ (2 : Int) ^ (2 * m + 1) := by rw [hB1]; exact peakB_ne
  have hM : (2 : Int) ^ (2 * m) = (2 : Int) ^ (2 * m - (r - 1)) * (2 : Int) ^ (r - 1) := by
    rw [← int_pow_add]; congr 1; omega
  have hs : (2 : Int) ^ r = 2 * (2 : Int) ^ (r - 1) := by
    have : r = 1 + (r - 1) := by omega
    conv => lhs; rw [this]
    rw [int_pow_add]; rfl
  have hN2 : (2 : Int) ^ (2 * m + 1) = 2 * (2 : Int) ^ (2 * m) := by
    rw [Int.pow_succ, Int.mul_comm]
  have hNN : (2 : Int) ^ (2 * (2 * m + 1)) = (2 : Int) ^ (2 * m + 1) * (2 : Int) ^ (2 * m + 1) := by
    rw [← int_pow_add]; congr 1; omega
  have key : (2 : Int) ^ (2 * m) * ((B' + 4) * (B' + 4)) +
      ((2 : Int) ^ (2 * m) - (2 : Int) ^ (2 * m - (r - 1))) * (B' * B') +
      ((2 : Int) ^ (2 * m - (r - 1)) - 1) * ((B' - (2 : Int) ^ r) * (B' - (2 : Int) ^ r)) =
      (2 : Int) ^ (2 * m + 1) * ((B' + 1) * (B' + 1) + 7 + (2 : Int) ^ r) -
      (B' - (2 : Int) ^ r) * (B' - (2 : Int) ^ r) := by
    have e := energyB_poly ((2 : Int) ^ (2 * m - (r - 1))) ((2 : Int) ^ (r - 1)) B'
    rw [← hM, ← hs, ← hN2] at e
    rw [e]
  rw [key, hNN]
  have hgap_pre := tierB_gap (n := 2 * m + 1) (by omega) (by omega) B' q hB'
  have hmod := two_pow_odd_mod3 m
  have hsqm := sq_mod3 (B' + 1)
  generalize hNdef : (2 : Int) ^ (2 * m + 1) = N at *
  generalize hY : (B' + 1) * (B' + 1) = Y at *
  have hNpos : 0 < N := by rw [← hNdef]; exact two_pow_pos _
  have hsq_s : (B' - (2 : Int) ^ r) * (B' - (2 : Int) ^ r) < N := by
    have := sq_mono (show 0 ≤ B' - (2 : Int) ^ r by omega) (show B' - (2 : Int) ^ r ≤ B' by omega)
    omega
  have hsq_nn := int_sq_nonneg (B' - (2 : Int) ^ r)
  constructor
  · intro hE
    apply Int.not_le.mp; intro hge
    have := Int.mul_le_mul_of_nonneg_left (show N + 16 ≤ Y + 7 + (2 : Int) ^ r by omega)
      (Int.le_of_lt hNpos)
    rw [Int.mul_add] at this
    omega
  · intro hlt
    have hgap := hgap_pre hlt
    -- `Y + 15 ≠ N` (mod 3), so for `s = 8` the gap `2s - 1 = 15` is impossible
    have h15 : Y + 15 ≠ N := by intro h; omega
    have hbound : Y + 7 + (2 : Int) ^ r ≤ N - 1 := by
      by_cases hr : r = 3
      · subst hr; change Y + 7 + 8 ≤ N - 1; change Y + 2 * 8 - 1 ≤ N at hgap; omega
      · have : (16 : Int) ≤ (2 : Int) ^ r := by
          have : r = 4 + (r - 4) := by omega
          rw [this, int_pow_add]
          have := two_pow_pos (r - 4)
          change (16 : Int) ≤ 16 * (2 : Int) ^ (r - 4); omega
        omega
    have := Int.mul_le_mul_of_nonneg_left hbound (Int.le_of_lt hNpos)
    rw [Int.mul_sub, Int.mul_one] at this
    omega

private theorem energyA_key {n k : Nat} (hk1 : 1 ≤ k) (hkn : k ≤ n + 1) (B : Int) :
    ((2 : Int) ^ n - (2 : Int) ^ (n - (k - 1))) * (B * B) +
      ((2 : Int) ^ (n - (k - 1)) - 1) * ((B - (2 : Int) ^ k) * (B - (2 : Int) ^ k)) =
    (2 : Int) ^ n * ((B - 2) * (B - 2) - 4 + 2 * (2 : Int) ^ k) -
      (B - (2 : Int) ^ k) * (B - (2 : Int) ^ k) ∧
    ((2 : Int) ^ n - (2 : Int) ^ (n - (k - 1))) * (B * B) +
      (2 : Int) ^ (n - (k - 1)) * ((B - (2 : Int) ^ k) * (B - (2 : Int) ^ k)) =
    (2 : Int) ^ n * ((B - 2) * (B - 2) - 4 + 2 * (2 : Int) ^ k) := by
  have hN : (2 : Int) ^ n = (2 : Int) ^ (n - (k - 1)) * (2 : Int) ^ (k - 1) := by
    rw [← int_pow_add]; congr 1; omega
  have hs : (2 : Int) ^ k = 2 * (2 : Int) ^ (k - 1) := by
    have : k = 1 + (k - 1) := by omega
    conv => lhs; rw [this]
    rw [int_pow_add]; rfl
  have e1 := energyA_bal_poly ((2 : Int) ^ (n - (k - 1))) ((2 : Int) ^ (k - 1)) B
  have e2 := energyA_unc_poly ((2 : Int) ^ (n - (k - 1))) ((2 : Int) ^ (k - 1)) B
  rw [← hN, ← hs] at e1 e2
  have hx : B * B - 4 * B + 4 * (2 : Int) ^ (k - 1) = (B - 2) * (B - 2) - 4 + 2 * (2 : Int) ^ k := by
    rw [sq_sub_expand B 2, hs]; omega
  rw [hx] at e1 e2
  exact ⟨e1, e2⟩

private theorem energyB_key {M r : Nat} (hr1 : 1 ≤ r) (hrM : r ≤ M + 1) (B' : Int) :
    (2 : Int) ^ M * ((B' + 4) * (B' + 4)) +
      ((2 : Int) ^ M - (2 : Int) ^ (M - (r - 1))) * (B' * B') +
      ((2 : Int) ^ (M - (r - 1)) - 1) * ((B' - (2 : Int) ^ r) * (B' - (2 : Int) ^ r)) =
    (2 : Int) ^ (M + 1) * ((B' + 1) * (B' + 1) + 7 + (2 : Int) ^ r) -
      (B' - (2 : Int) ^ r) * (B' - (2 : Int) ^ r) := by
  have hM : (2 : Int) ^ M = (2 : Int) ^ (M - (r - 1)) * (2 : Int) ^ (r - 1) := by
    rw [← int_pow_add]; congr 1; omega
  have hs : (2 : Int) ^ r = 2 * (2 : Int) ^ (r - 1) := by
    have : r = 1 + (r - 1) := by omega
    conv => lhs; rw [this]
    rw [int_pow_add]; rfl
  have hN2 : (2 : Int) ^ (M + 1) = 2 * (2 : Int) ^ M := by rw [Int.pow_succ, Int.mul_comm]
  have e := energyB_poly ((2 : Int) ^ (M - (r - 1))) ((2 : Int) ^ (r - 1)) B'
  rw [← hM, ← hs, ← hN2] at e
  exact e

private theorem two_sq_pow {n : Nat} : (2 : Int) ^ (2 * n) = (2 : Int) ^ n * (2 : Int) ^ n := by
  rw [← int_pow_add]; congr 1; omega

private theorem mul_pred_succ (N : Int) : (N - 1) * (N + 1) = N * N - 1 := by
  simp only [Int.sub_mul, Int.mul_add, Int.one_mul, Int.mul_one]; omega

/-- **The cascades gain at most two (v3).** No admissible peak `B ≥ P + 4` satisfies either
    energy inequality, so the master theorems never prove `nl_bal(2m+1) ≤ parsevalBalNL m - 4`. -/
theorem cascade_gain_at_most_two {m : Nat} (hm : 3 ≤ m) :
    (∀ (k : Nat) (B q : Int), 2 ≤ k → k + 1 ≤ 2 * m + 1 → 0 ≤ q →
      B = (2 : Int) ^ k * (2 * q + 1) → parsevalBalPeak m + 4 ≤ B →
      ¬ (((2 : Int) ^ (2 * m + 1) - (2 : Int) ^ (2 * m + 1 - (k - 1))) * (B * B) +
          ((2 : Int) ^ (2 * m + 1 - (k - 1)) - 1) * ((B - (2 : Int) ^ k) * (B - (2 : Int) ^ k)) <
          (2 : Int) ^ (2 * (2 * m + 1)))) ∧
    (∀ (r : Nat) (B' q : Int), 3 ≤ r → r ≤ 2 * m → 0 ≤ q →
      B' = (2 : Int) ^ r * (2 * q + 1) → parsevalBalPeak m + 4 ≤ B' + 4 →
      ¬ ((2 : Int) ^ (2 * m) * ((B' + 4) * (B' + 4)) +
          ((2 : Int) ^ (2 * m) - (2 : Int) ^ (2 * m - (r - 1))) * (B' * B') +
          ((2 : Int) ^ (2 * m - (r - 1)) - 1) * ((B' - (2 : Int) ^ r) * (B' - (2 : Int) ^ r)) <
          (2 : Int) ^ (2 * (2 * m + 1)))) := by
  obtain ⟨_, hPN, _, hS2⟩ := peak_facts hm
  have hP8 : 8 ≤ parsevalBalPeak m := by unfold parsevalBalPeak; omega
  have hNpos : 0 < (2 : Int) ^ (2 * m + 1) := two_pow_pos _
  constructor
  · intro k B q hk2 hkn hq hB hPB hE
    rw [(energyA_key (n := 2 * m + 1) (by omega) (by omega) B).1, two_sq_pow] at hE
    have hsB := s_le_of_decomp hq hB
    have hs4 := four_le_two_pow hk2
    have hX : parsevalBalPeak m * parsevalBalPeak m ≤ (B - 2) * (B - 2) :=
      sq_mono (by omega) (by omega)
    have hBs : (B - (2 : Int) ^ k) * (B - (2 : Int) ^ k) ≤ (B - 2) * (B - 2) :=
      sq_mono (by omega) (by omega)
    generalize (2 : Int) ^ (2 * m + 1) = N at *
    generalize (B - 2) * (B - 2) = X at *
    have h1 := Int.mul_le_mul_of_nonneg_left (show X + 4 ≤ X - 4 + 2 * (2 : Int) ^ k by omega)
      (Int.le_of_lt hNpos)
    have h2 := Int.mul_le_mul_of_nonneg_left (show N + 1 ≤ X by omega) (show 0 ≤ N - 1 by omega)
    rw [mul_pred_succ, Int.sub_mul, Int.one_mul] at h2
    rw [Int.mul_add] at h1
    omega
  · intro r B' q hr3 hrm hq hB' hPB hE
    rw [energyB_key (M := 2 * m) (by omega) (by omega) B', two_sq_pow] at hE
    have hsB := s_le_of_decomp hq hB'
    have hs8 : (8 : Int) ≤ (2 : Int) ^ r := by
      have : r = 3 + (r - 3) := by omega
      rw [this, int_pow_add]
      have := two_pow_pos (r - 3)
      change (8 : Int) ≤ 8 * (2 : Int) ^ (r - 3); omega
    have hY : parsevalBalPeak m * parsevalBalPeak m ≤ (B' + 1) * (B' + 1) :=
      sq_mono (by omega) (by omega)
    have hBs1 : (B' - (2 : Int) ^ r) * (B' - (2 : Int) ^ r) ≤ B' * B' := sq_mono (by omega) (by omega)
    have hBs2 : B' * B' ≤ (B' + 1) * (B' + 1) := sq_mono (by omega) (by omega)
    generalize (2 : Int) ^ (2 * m + 1) = N at *
    generalize (B' + 1) * (B' + 1) = Y at *
    have h1 := Int.mul_le_mul_of_nonneg_left (show Y + 15 ≤ Y + 7 + (2 : Int) ^ r by omega)
      (Int.le_of_lt hNpos)
    have h2 := Int.mul_le_mul_of_nonneg_left (show N + 1 ≤ Y by omega) (show 0 ≤ N - 1 by omega)
    rw [mul_pred_succ, Int.sub_mul, Int.one_mul] at h2
    rw [Int.mul_add] at h1
    omega

private theorem two_adic_decomp (x : Nat) (hx : 0 < x) : ∃ j q : Nat, x = 2 ^ j * (2 * q + 1) := by
  by_cases h : x % 2 = 1
  · exact ⟨0, x / 2, by rw [Nat.pow_zero, Nat.one_mul]; omega⟩
  · obtain ⟨j, q, hq⟩ := two_adic_decomp (x / 2) (by omega)
    refine ⟨j + 1, q, ?_⟩
    rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 (2 * q + 1), ← Nat.mul_assoc, ← hq]
    omega
termination_by x
decreasing_by omega

private theorem peak_gap_eq {m : Nat} :
    (2 : Int) ^ (2 * m + 1) - 2 * parsevalBalNL m = parsevalBalPeak m := by
  unfold parsevalBalNL parsevalBalPeak
  rw [Int.pow_succ]; omega

/-- **Exact coverage (v3).** Some instance of Master Theorem I-B or II applies at the balanced
    Parseval ceiling in dimension `2m + 1` iff `b_(m+1) = 1` or `(b_m, b_(m+1), b_(m+2)) = (0,0,1)`,
    where `b_j = sqrtStep j % 2` is the `j`-th bit of `√2`. -/
theorem exact_coverage {m : Nat} (hm : 3 ≤ m) :
    ((∃ (k : Nat) (B q : Int), 2 ≤ k ∧ k + 1 ≤ 2 * m + 1 ∧ 0 ≤ q ∧
        B = (2 : Int) ^ k * (2 * q + 1) ∧
        (((2 : Int) ^ (2 * m + 1) - (2 : Int) ^ (2 * m + 1 - (k - 1))) * (B * B) +
          ((2 : Int) ^ (2 * m + 1 - (k - 1)) - 1) * ((B - (2 : Int) ^ k) * (B - (2 : Int) ^ k)) <
          (2 : Int) ^ (2 * (2 * m + 1))) ∧
        (2 : Int) ^ (2 * m + 1) - 2 * parsevalBalNL m ≤ B) ∨
     (∃ (r : Nat) (B' q : Int), 3 ≤ r ∧ r ≤ 2 * m ∧ 0 ≤ q ∧
        B' = (2 : Int) ^ r * (2 * q + 1) ∧
        ((2 : Int) ^ (2 * m) * ((B' + 4) * (B' + 4)) +
          ((2 : Int) ^ (2 * m) - (2 : Int) ^ (2 * m - (r - 1))) * (B' * B') +
          ((2 : Int) ^ (2 * m - (r - 1)) - 1) * ((B' - (2 : Int) ^ r) * (B' - (2 : Int) ^ r)) <
          (2 : Int) ^ (2 * (2 * m + 1))) ∧
        (2 : Int) ^ (2 * m + 1) - 2 * parsevalBalNL m ≤ B' + 4)) ↔
    (sqrtStep (m + 1) % 2 = 1 ∨
      (sqrtStep m % 2 = 0 ∧ sqrtStep (m + 1) % 2 = 0 ∧ sqrtStep (m + 2) % 2 = 1)) := by
  obtain ⟨_, _, hPle, hS2⟩ := peak_facts hm
  have hgain := cascade_gain_at_most_two hm
  rw [peak_gap_eq]
  constructor
  · rintro (⟨k, B, q, hk2, hkn, hq, hB, hE, hd⟩ | ⟨r, B', q, hr3, hrm, hq, hB', hE, hd⟩)
    · -- 4 ∣ B, so B = P or B ≥ P + 4
      have h4 : B = 4 * ((2 : Int) ^ (k - 2) * (2 * q + 1)) := by
        have hs : (2 : Int) ^ k = 4 * (2 : Int) ^ (k - 2) := by
          have : k = 2 + (k - 2) := by omega
          conv => lhs; rw [this]
          rw [int_pow_add]; rfl
        rw [hB, hs, Int.mul_assoc]
      have hcase : B = parsevalBalPeak m ∨ parsevalBalPeak m + 4 ≤ B := by
        unfold parsevalBalPeak at hd ⊢; omega
      rcases hcase with hBP | hge
      · left; exact ((tierA_exact_criterion hm hk2 hkn B q hq hBP hB).2.mp
          ((tierA_exact_criterion hm hk2 hkn B q hq hBP hB).1.mp hE))
      · exact absurd hE (hgain.1 k B q hk2 hkn hq hB hge)
    · have h8 : B' = 8 * ((2 : Int) ^ (r - 3) * (2 * q + 1)) := by
        have hs : (2 : Int) ^ r = 8 * (2 : Int) ^ (r - 3) := by
          have : r = 3 + (r - 3) := by omega
          conv => lhs; rw [this]
          rw [int_pow_add]; rfl
        rw [hB', hs, Int.mul_assoc]
      have hcase : B' + 4 = parsevalBalPeak m ∨ parsevalBalPeak m + 4 ≤ B' + 4 := by
        unfold parsevalBalPeak at hd ⊢; omega
      rcases hcase with hBP | hge
      · have hdig := (tierB_exact_criterion hm hr3 hrm B' q hq hBP hB').2.mp
          ((tierB_exact_criterion hm hr3 hrm B' q hq hBP hB').1.mp hE)
        have hev : sqrtStep m % 2 = 0 := by
          unfold parsevalBalPeak at hBP
          have : (sqrtStep m : Int) % 2 = 0 := by omega
          omega
        omega
      · exact absurd hE (hgain.2 r B' q hr3 hrm hq hB' hge)
  · intro hdig
    by_cases hA : sqrtStep (m + 1) % 2 = 1
    · left
      obtain ⟨j, q, hjq⟩ := two_adic_decomp (sqrtStep m + 1) (by omega)
      have hjqI : (sqrtStep m : Int) + 1 = (2 : Int) ^ j * (2 * (q : Int) + 1) := by exact_mod_cast hjq
      have hB : parsevalBalPeak m = (2 : Int) ^ (j + 2) * (2 * (q : Int) + 1) := by
        unfold parsevalBalPeak
        rw [hjqI, int_pow_add]
        show (4 : Int) * ((2 : Int) ^ j * (2 * (q : Int) + 1)) = (2 : Int) ^ j * 4 * (2 * (q : Int) + 1)
        rw [Int.mul_comm ((2 : Int) ^ j) 4, Int.mul_assoc]
      have hkm : j + 2 ≤ m + 1 :=
        pow_le_imp_le (Int.le_trans (s_le_of_decomp (Int.ofNat_zero_le q) hB) hPle)
      have hcrit := tierA_exact_criterion hm (k := j + 2) (by omega) (by omega)
        (parsevalBalPeak m) q (Int.ofNat_zero_le q) rfl hB
      exact ⟨j + 2, parsevalBalPeak m, q, by omega, by omega, Int.ofNat_zero_le q, hB,
        hcrit.1.mpr (hcrit.2.mpr hA), Int.le_refl _⟩
    · right
      have hev : sqrtStep m % 2 = 0 := by omega
      have hB2 : sqrtStep (m + 2) % 2 = 1 := by omega
      obtain ⟨j, q, hjq⟩ := two_adic_decomp (sqrtStep m) (by omega)
      have hj1 : 1 ≤ j := by
        apply Nat.le_of_not_lt; intro hj0
        have : j = 0 := by omega
        subst this; rw [Nat.pow_zero, Nat.one_mul] at hjq; omega
      have hjqI : (sqrtStep m : Int) = (2 : Int) ^ j * (2 * (q : Int) + 1) := by exact_mod_cast hjq
      have hB' : parsevalBalPeak m - 4 = (2 : Int) ^ (j + 2) * (2 * (q : Int) + 1) := by
        have : parsevalBalPeak m - 4 = 4 * (sqrtStep m : Int) := by unfold parsevalBalPeak; omega
        rw [this, hjqI, int_pow_add]
        show (4 : Int) * ((2 : Int) ^ j * (2 * (q : Int) + 1)) = (2 : Int) ^ j * 4 * (2 * (q : Int) + 1)
        rw [Int.mul_comm ((2 : Int) ^ j) 4, Int.mul_assoc]
      have hrm : j + 2 ≤ m + 1 :=
        pow_le_imp_le (Int.le_trans (s_le_of_decomp (Int.ofNat_zero_le q) hB')
          (by have := hPle; omega))
      have hcrit := tierB_exact_criterion hm (r := j + 2) (by omega) (by omega)
        (parsevalBalPeak m - 4) q (Int.ofNat_zero_le q) (by omega) hB'
      exact ⟨j + 2, parsevalBalPeak m - 4, q, by omega, by omega, Int.ofNat_zero_le q, hB',
        hcrit.1.mpr (hcrit.2.mpr (Or.inr hB2)), by omega⟩

/-- Linear twist: a zero of `W_F` at `a0` makes `F ⊕ (a0 · x)` balanced, with the same
    nonlinearity. -/
private theorem twist_balanced_nl {n : Nat} (F : Vec n → Bool) (a0 : Vec n) (d : Int)
    (hnl : hasNonlinearityAtLeast n F d) (hz : walshBool F a0 = 0) :
    isBalanced n (fun x => xor (F x) (dot a0 x)) ∧
    hasNonlinearityAtLeast n (fun x => xor (F x) (dot a0 x)) d := by
  constructor
  · unfold walshBool walsh at hz
    have h1 : ∀ x : Vec n, sign (F x) * sign (dot a0 x) =
        1 - 2 * (if xor (F x) (dot a0 x) then 1 else 0) := by
      intro x; cases F x <;> cases dot a0 x <;> rfl
    rw [sumVecs_congr h1, sumVecs_sub, sumVecs_const, sumVecs_mul_left, Int.mul_one] at hz
    unfold isBalanced hammingWeight
    dsimp only
    omega
  · intro a c
    have h0 := hnl (xorVec a a0) c
    unfold hammingDist at h0 ⊢
    have h : ∀ x : Vec n,
        (if (xor (F x) (dot a0 x) != affine a c x) = true then (1 : Int) else 0) =
        (if (F x != affine (xorVec a a0) c x) = true then (1 : Int) else 0) := by
      intro x
      unfold affine; rw [dot_xor_left]
      cases F x <;> cases dot a x <;> cases dot a0 x <;> cases c <;> rfl
    rw [sumVecs_congr h]; exact h0

/-- **Beating the balanced Parseval ceiling, exactly characterised (v3).** -/
theorem digit_criterion_beats_balanced_parseval {m : Nat} (hm : 3 ≤ m)
    (hdig : sqrtStep (m + 1) % 2 = 1 ∨
      (sqrtStep m % 2 = 0 ∧ sqrtStep (m + 1) % 2 = 0 ∧ sqrtStep (m + 2) % 2 = 1)) :
    ¬ ∃ F : Vec (2 * m + 1) → Bool,
      isBalanced (2 * m + 1) F ∧ hasNonlinearityAtLeast (2 * m + 1) F (parsevalBalNL m) := by
  rcases (exact_coverage hm).mpr hdig with
    ⟨k, B, q, hk2, hkn, hq, hB, hE, hd⟩ | ⟨r, B', q, hr3, hrm, hq, hB', hE, hd⟩
  · exact balanced_tierA_no_nl hk2 hkn B q hq hB hE _ hd
  · exact balanced_tierB_no_nl (m := 2 * m) hr3 hrm B' q hq hB' hE _ hd

/-- **Zero-free spectra in every covered dimension (v3).** -/
theorem covered_dimension_zero_free {m : Nat} (hm : 3 ≤ m)
    (hdig : sqrtStep (m + 1) % 2 = 1 ∨
      (sqrtStep m % 2 = 0 ∧ sqrtStep (m + 1) % 2 = 0 ∧ sqrtStep (m + 2) % 2 = 1)) :
    ∀ F : Vec (2 * m + 1) → Bool, hasNonlinearityAtLeast (2 * m + 1) F (parsevalBalNL m) →
      ∀ a : Vec (2 * m + 1), walshBool F a ≠ 0 := by
  intro F hnl a hz
  obtain ⟨hbal, hnl'⟩ := twist_balanced_nl F a _ hnl hz
  exact digit_criterion_beats_balanced_parseval hm hdig ⟨_, hbal, hnl'⟩

/-- **2-adic rigidity in every Tier-A dimension (v3).** If `b_(m+1) = 1` and
    `parsevalBalPeak m = 2^k (2q + 1)`, every function reaching the ceiling has
    `W_F(a) ≡ 2^k (mod 2^(k+1))` for all `a`. -/
theorem tierA_dimension_residue {m k : Nat} (hm : 3 ≤ m) (hA : sqrtStep (m + 1) % 2 = 1)
    (hk2 : 2 ≤ k) (q : Int) (hq : 0 ≤ q) (hB : parsevalBalPeak m = (2 : Int) ^ k * (2 * q + 1)) :
    ∀ F : Vec (2 * m + 1) → Bool, hasNonlinearityAtLeast (2 * m + 1) F (parsevalBalNL m) →
      ∀ a : Vec (2 * m + 1), walshBool F a % (2 : Int) ^ (k + 1) = (2 : Int) ^ k := by
  intro F hnl
  obtain ⟨_, _, hPle, _⟩ := peak_facts hm
  have hkm : k ≤ m + 1 := pow_le_imp_le (Int.le_trans (s_le_of_decomp hq hB) hPle)
  have hodd := (digitA hm).mpr hA
  have hgap := tierA_gap (n := 2 * m + 1) hk2 (by omega) (parsevalBalPeak m) q hB hodd
  have hs4 := four_le_two_pow hk2
  have hNpos : 0 < (2 : Int) ^ (2 * m + 1) := two_pow_pos _
  have hEk : ((2 : Int) ^ (2 * m + 1) - (2 : Int) ^ (2 * m + 1 - (k - 1))) *
        (parsevalBalPeak m * parsevalBalPeak m) +
      (2 : Int) ^ (2 * m + 1 - (k - 1)) *
        ((parsevalBalPeak m - (2 : Int) ^ k) * (parsevalBalPeak m - (2 : Int) ^ k)) <
      (2 : Int) ^ (2 * (2 * m + 1)) := by
    rw [(energyA_key (n := 2 * m + 1) (by omega) (by omega) _).2, two_sq_pow]
    have := Int.mul_lt_mul_of_pos_left
      (show (parsevalBalPeak m - 2) * (parsevalBalPeak m - 2) - 4 + 2 * (2 : Int) ^ k <
        (2 : Int) ^ (2 * m + 1) by omega) hNpos
    exact this
  exact unconstrained_exact_residue (n := 2 * m + 1) hk2 (by omega) F (parsevalBalPeak m) q hq hB
    (by omega) (abs_walshBool_le_of_nl F (parsevalBalNL m) (parsevalBalPeak m) hnl
      (by rw [peak_gap_eq]; exact Int.le_refl _)) hEk
#print axioms unconstrained_exact_residue
#print axioms balanced_tierA_no_nl
#print axioms balanced_tierB_no_nl
#print axioms parsevalBalPeak_exact
#print axioms infinitely_many_odd_beat_balanced_parseval
#print axioms infinitely_many_odd_unconstrained_zero_free
#print axioms no_balanced_7var_nl58
#print axioms no_balanced_9var_nl244
#print axioms no_balanced_13var_nl4050
#print axioms no_balanced_17var_nl65354
#print axioms no_balanced_27var_nl67103070
#print axioms no_balanced_29var_nl268423870
#print axioms no_balanced_33var_nl4294920954
#print axioms no_balanced_35var_nl17179776502
#print axioms no_balanced_37var_nl68719291372
#print axioms no_balanced_39var_nl274877536216
#print axioms no_balanced_41var_nl1099510886320

#print axioms tierA_exact_criterion
#print axioms tierB_exact_criterion
#print axioms cascade_gain_at_most_two
#print axioms exact_coverage
#print axioms digit_criterion_beats_balanced_parseval
#print axioms covered_dimension_zero_free
#print axioms tierA_dimension_residue
end GeneralOddParseval
