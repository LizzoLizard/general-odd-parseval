/-
  Solution.lean: proofs of the statements in `Challenge.lean`.

  The proofs come from `GeneralOddParseval.lean` (unchanged). Its definitions are written out
  separately from `ChallengeDefs.lean`, so the first section shows the two sets of definitions
  agree; each challenge statement is then rewritten to the original one and closed by it.
-/
import ChallengeDefs
import GeneralOddParseval

namespace GeneralOddParsevalChallenge

/-! ## Bridge: the challenge definitions agree with those of `GeneralOddParseval` -/

private theorem sumVecs_eq : ∀ {n : Nat} (g : Vec n → Int),
    sumVecs g = GeneralOddParseval.sumVecs g
  | 0, _ => rfl
  | _ + 1, g => by
    rw [sumVecs, GeneralOddParseval.sumVecs, sumVecs_eq, sumVecs_eq]; rfl

private theorem sumVecs_fn : @sumVecs = @GeneralOddParseval.sumVecs := by
  funext n g; exact sumVecs_eq g

private theorem dot_eq : ∀ {n : Nat} (a x : Vec n), dot a x = GeneralOddParseval.dot a x
  | 0, _, _ => rfl
  | _ + 1, a, x => by
    rw [dot, GeneralOddParseval.dot, dot_eq]; rfl

private theorem dot_fn : @dot = @GeneralOddParseval.dot := by
  funext n a x; exact dot_eq a x

private theorem sign_fn : sign = GeneralOddParseval.sign := by
  funext b; rfl

private theorem walsh_fn : @walsh = @GeneralOddParseval.walsh := by
  funext n g a
  unfold walsh GeneralOddParseval.walsh
  rw [sumVecs_fn, dot_fn, sign_fn]

private theorem walshBool_fn : @walshBool = @GeneralOddParseval.walshBool := by
  funext n F a
  unfold walshBool GeneralOddParseval.walshBool
  rw [walsh_fn, sign_fn]

private theorem isBalanced_fn : isBalanced = GeneralOddParseval.isBalanced := by
  funext n F
  unfold isBalanced GeneralOddParseval.isBalanced hammingWeight GeneralOddParseval.hammingWeight
  rw [sumVecs_fn]

private theorem affine_fn : @affine = @GeneralOddParseval.affine := by
  funext n a c x
  unfold affine GeneralOddParseval.affine
  rw [dot_fn]

private theorem hasNonlinearityAtLeast_fn :
    hasNonlinearityAtLeast = GeneralOddParseval.hasNonlinearityAtLeast := by
  funext n F d
  unfold hasNonlinearityAtLeast GeneralOddParseval.hasNonlinearityAtLeast hammingDist
    GeneralOddParseval.hammingDist
  rw [sumVecs_fn, affine_fn]

private theorem sqrtStep_eq : ∀ m : Nat, sqrtStep m = GeneralOddParseval.sqrtStep m
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | m + 3 => by
    show (if (2 * sqrtStep (m + 2) + 1) * (2 * sqrtStep (m + 2) + 1) ≤ 2 ^ (2 * (m + 2 + 1) - 3)
          then 2 * sqrtStep (m + 2) + 1 else 2 * sqrtStep (m + 2)) =
        (if (2 * GeneralOddParseval.sqrtStep (m + 2) + 1) * (2 * GeneralOddParseval.sqrtStep (m + 2) + 1)
            ≤ 2 ^ (2 * (m + 2 + 1) - 3)
          then 2 * GeneralOddParseval.sqrtStep (m + 2) + 1 else 2 * GeneralOddParseval.sqrtStep (m + 2))
    rw [sqrtStep_eq (m + 2)]

private theorem sqrtStep_fn : sqrtStep = GeneralOddParseval.sqrtStep := by
  funext m; exact sqrtStep_eq m

private theorem parsevalBalPeak_fn : parsevalBalPeak = GeneralOddParseval.parsevalBalPeak := by
  funext m
  unfold parsevalBalPeak GeneralOddParseval.parsevalBalPeak
  rw [sqrtStep_eq]

private theorem parsevalBalNL_fn : parsevalBalNL = GeneralOddParseval.parsevalBalNL := by
  funext m
  unfold parsevalBalNL GeneralOddParseval.parsevalBalNL
  rw [sqrtStep_eq]

/-! ## The challenge statements -/

/-- **Master Theorem I-A** (unconstrained 2-adic rigidity). For `2 ≤ k ≤ n - 1` and
    `B = 2^k (2q + 1)` with `(B - 2)^2 < 2^n` and the energy inequality `hEk`, every Boolean
    function with `|W_F| ≤ B` (balanced or not) has `W_F(a) ≡ 2^k (mod 2^(k+1))` for all `a`. -/
theorem unconstrained_exact_residue {n k : Nat} (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n)
    (F : Vec n → Bool) (B : Int) (q : Int) (hq : 0 ≤ q)
    (hB : B = (2 : Int) ^ k * (2 * q + 1))
    (hodd_elim : (B - 2) * (B - 2) < (2 : Int) ^ n)
    (hcap : ∀ a, -B ≤ walshBool F a ∧ walshBool F a ≤ B)
    (hEk : ((2 : Int) ^ n - (2 : Int) ^ (n - (k - 1))) * (B * B) +
           (2 : Int) ^ (n - (k - 1)) * ((B - (2 : Int) ^ k) * (B - (2 : Int) ^ k)) <
           (2 : Int) ^ (2 * n)) :
    ∀ a : Vec n, walshBool F a % (2 : Int) ^ (k + 1) = (2 : Int) ^ k := by
  rw [walshBool_fn] at hcap ⊢
  exact GeneralOddParseval.unconstrained_exact_residue hk2 hkn F B q hq hB hodd_elim hcap hEk

/-- **Master Theorem I-B** (balanced Tier-A cascade). Under the energy inequality `hEk`, no
    balanced function on `n` variables has nonlinearity `≥ d` when `2^n - 2d ≤ B = 2^k (2q + 1)`. -/
theorem balanced_tierA_no_nl {n k : Nat} (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n)
    (B : Int) (q : Int) (hq : 0 ≤ q)
    (hB : B = (2 : Int) ^ k * (2 * q + 1))
    (hEk : ((2 : Int) ^ n - (2 : Int) ^ (n - (k - 1))) * (B * B) +
           ((2 : Int) ^ (n - (k - 1)) - 1) * ((B - (2 : Int) ^ k) * (B - (2 : Int) ^ k)) <
           (2 : Int) ^ (2 * n))
    (d : Int) (hd : (2 : Int) ^ n - 2 * d ≤ B) :
    ¬ ∃ F : Vec n → Bool, isBalanced n F ∧ hasNonlinearityAtLeast n F d := by
  rw [isBalanced_fn, hasNonlinearityAtLeast_fn]
  exact GeneralOddParseval.balanced_tierA_no_nl hk2 hkn B q hq hB hEk d hd

/-- **Master Theorem II** (balanced Tier-B hyperplane descent, `B ≡ 4 mod 8` case). -/
theorem balanced_tierB_no_nl {m r : Nat} (hr3 : 3 ≤ r) (hrm : r ≤ m)
    (B' q : Int) (hq : 0 ≤ q) (hB' : B' = (2 : Int) ^ r * (2 * q + 1))
    (hE : (2 : Int) ^ m * ((B' + 4) * (B' + 4)) +
          ((2 : Int) ^ m - (2 : Int) ^ (m - (r - 1))) * (B' * B') +
          ((2 : Int) ^ (m - (r - 1)) - 1) * ((B' - (2 : Int) ^ r) * (B' - (2 : Int) ^ r)) <
          (2 : Int) ^ (2 * (m + 1)))
    (d : Int) (hd : (2 : Int) ^ (m + 1) - 2 * d ≤ B' + 4) :
    ¬ ∃ F : Vec (m + 1) → Bool, isBalanced (m + 1) F ∧ hasNonlinearityAtLeast (m + 1) F d := by
  rw [isBalanced_fn, hasNonlinearityAtLeast_fn]
  exact GeneralOddParseval.balanced_tierB_no_nl hr3 hrm B' q hq hB' hE d hd

/-- `parsevalBalPeak m` is the exact balanced Parseval peak for all `m ≥ 2`. -/
theorem parsevalBalPeak_exact {m : Nat} (hm : 2 ≤ m) :
    ((2 : Int) ^ (2 * m + 1) - 1) * ((parsevalBalPeak m - 4) * (parsevalBalPeak m - 4)) <
      (2 : Int) ^ (2 * (2 * m + 1)) ∧
    (2 : Int) ^ (2 * (2 * m + 1)) ≤
      ((2 : Int) ^ (2 * m + 1) - 1) * (parsevalBalPeak m * parsevalBalPeak m) := by
  rw [parsevalBalPeak_fn]
  exact GeneralOddParseval.parsevalBalPeak_exact hm

/-- **Infinite family 1.** For every `M` there is an odd `n = 2m + 1 ≥ M` such that no balanced
    function on `n` variables reaches the balanced Parseval ceiling `parsevalBalNL m`. -/
theorem infinitely_many_odd_beat_balanced_parseval (M : Nat) :
    ∃ m : Nat, M ≤ 2 * m + 1 ∧ 3 ≤ m ∧
      ¬ ∃ F : Vec (2 * m + 1) → Bool,
          isBalanced (2 * m + 1) F ∧ hasNonlinearityAtLeast (2 * m + 1) F (parsevalBalNL m) := by
  rw [isBalanced_fn, hasNonlinearityAtLeast_fn, parsevalBalNL_fn]
  exact GeneralOddParseval.infinitely_many_odd_beat_balanced_parseval M

/-- **Infinite family 2.** For every `M` there is an odd `n = 2m + 1 ≥ M` such that every
    (possibly unbalanced) function with nonlinearity `≥ parsevalBalNL m` has
    `W_F(a) ≡ 4 (mod 8)` for all `a`, so its Walsh spectrum has no zeros. -/
theorem infinitely_many_odd_unconstrained_zero_free (M : Nat) :
    ∃ m : Nat, M ≤ 2 * m + 1 ∧ 3 ≤ m ∧
      ∀ F : Vec (2 * m + 1) → Bool,
        hasNonlinearityAtLeast (2 * m + 1) F (parsevalBalNL m) →
        ∀ a : Vec (2 * m + 1), walshBool F a % 8 = 4 ∧ walshBool F a ≠ 0 := by
  rw [hasNonlinearityAtLeast_fn, parsevalBalNL_fn, walshBool_fn]
  exact GeneralOddParseval.infinitely_many_odd_unconstrained_zero_free M

/-- `n = 7`: no balanced function on 7 variables has nonlinearity `≥ 58`. -/
theorem no_balanced_7var_nl58 :
    ¬ ∃ F : Vec 7 → Bool, isBalanced 7 F ∧ hasNonlinearityAtLeast 7 F 58 := by
  rw [isBalanced_fn, hasNonlinearityAtLeast_fn]
  exact GeneralOddParseval.no_balanced_7var_nl58

/-- `n = 9`: no balanced function on 9 variables has nonlinearity `≥ 244`. -/
theorem no_balanced_9var_nl244 :
    ¬ ∃ F : Vec 9 → Bool, isBalanced 9 F ∧ hasNonlinearityAtLeast 9 F 244 := by
  rw [isBalanced_fn, hasNonlinearityAtLeast_fn]
  exact GeneralOddParseval.no_balanced_9var_nl244

/-- `n = 13`: no balanced function on 13 variables has nonlinearity `≥ 4050`. -/
theorem no_balanced_13var_nl4050 :
    ¬ ∃ F : Vec 13 → Bool, isBalanced 13 F ∧ hasNonlinearityAtLeast 13 F 4050 := by
  rw [isBalanced_fn, hasNonlinearityAtLeast_fn]
  exact GeneralOddParseval.no_balanced_13var_nl4050

/-- `n = 17`: no balanced function on 17 variables has nonlinearity `≥ 65354`. -/
theorem no_balanced_17var_nl65354 :
    ¬ ∃ F : Vec 17 → Bool, isBalanced 17 F ∧ hasNonlinearityAtLeast 17 F 65354 := by
  rw [isBalanced_fn, hasNonlinearityAtLeast_fn]
  exact GeneralOddParseval.no_balanced_17var_nl65354

/-- `n = 27`: no balanced function on 27 variables has nonlinearity `≥ 67103070`. -/
theorem no_balanced_27var_nl67103070 :
    ¬ ∃ F : Vec 27 → Bool, isBalanced 27 F ∧ hasNonlinearityAtLeast 27 F 67103070 := by
  rw [isBalanced_fn, hasNonlinearityAtLeast_fn]
  exact GeneralOddParseval.no_balanced_27var_nl67103070

/-- `n = 29`: no balanced function on 29 variables has nonlinearity `≥ 268423870`. -/
theorem no_balanced_29var_nl268423870 :
    ¬ ∃ F : Vec 29 → Bool, isBalanced 29 F ∧ hasNonlinearityAtLeast 29 F 268423870 := by
  rw [isBalanced_fn, hasNonlinearityAtLeast_fn]
  exact GeneralOddParseval.no_balanced_29var_nl268423870

/-- `n = 33`: no balanced function on 33 variables has nonlinearity `≥ 4294920954`. -/
theorem no_balanced_33var_nl4294920954 :
    ¬ ∃ F : Vec 33 → Bool, isBalanced 33 F ∧ hasNonlinearityAtLeast 33 F 4294920954 := by
  rw [isBalanced_fn, hasNonlinearityAtLeast_fn]
  exact GeneralOddParseval.no_balanced_33var_nl4294920954

/-- `n = 35`: no balanced function on 35 variables has nonlinearity `≥ 17179776502`. -/
theorem no_balanced_35var_nl17179776502 :
    ¬ ∃ F : Vec 35 → Bool, isBalanced 35 F ∧ hasNonlinearityAtLeast 35 F 17179776502 := by
  rw [isBalanced_fn, hasNonlinearityAtLeast_fn]
  exact GeneralOddParseval.no_balanced_35var_nl17179776502

/-- `n = 37`: no balanced function on 37 variables has nonlinearity `≥ 68719291372`. -/
theorem no_balanced_37var_nl68719291372 :
    ¬ ∃ F : Vec 37 → Bool, isBalanced 37 F ∧ hasNonlinearityAtLeast 37 F 68719291372 := by
  rw [isBalanced_fn, hasNonlinearityAtLeast_fn]
  exact GeneralOddParseval.no_balanced_37var_nl68719291372

/-- `n = 39`: no balanced function on 39 variables has nonlinearity `≥ 274877536216`. -/
theorem no_balanced_39var_nl274877536216 :
    ¬ ∃ F : Vec 39 → Bool, isBalanced 39 F ∧ hasNonlinearityAtLeast 39 F 274877536216 := by
  rw [isBalanced_fn, hasNonlinearityAtLeast_fn]
  exact GeneralOddParseval.no_balanced_39var_nl274877536216

/-- `n = 41`: no balanced function on 41 variables has nonlinearity `≥ 1099510886320`. -/
theorem no_balanced_41var_nl1099510886320 :
    ¬ ∃ F : Vec 41 → Bool, isBalanced 41 F ∧ hasNonlinearityAtLeast 41 F 1099510886320 := by
  rw [isBalanced_fn, hasNonlinearityAtLeast_fn]
  exact GeneralOddParseval.no_balanced_41var_nl1099510886320

/-! ## Version 3: exact coverage of the two cascades -/

/-- **Tier-A exact criterion (v3).** At the balanced peak, the balanced Tier-A energy inequality
    holds iff `(B - 2)^2 < 2^(2m+1)`, iff the bit `b_(m+1)` of `√2` is `1`. -/
theorem tierA_exact_criterion {m k : Nat} (hm : 3 ≤ m) (hk2 : 2 ≤ k) (hkn : k + 1 ≤ 2 * m + 1)
    (B q : Int) (hq : 0 ≤ q) (hBP : B = parsevalBalPeak m) (hB : B = (2 : Int) ^ k * (2 * q + 1)) :
    ((((2 : Int) ^ (2 * m + 1) - (2 : Int) ^ (2 * m + 1 - (k - 1))) * (B * B) +
       ((2 : Int) ^ (2 * m + 1 - (k - 1)) - 1) * ((B - (2 : Int) ^ k) * (B - (2 : Int) ^ k)) <
       (2 : Int) ^ (2 * (2 * m + 1))) ↔
      (B - 2) * (B - 2) < (2 : Int) ^ (2 * m + 1)) ∧
    ((B - 2) * (B - 2) < (2 : Int) ^ (2 * m + 1) ↔ sqrtStep (m + 1) % 2 = 1) := by
  rw [parsevalBalPeak_fn] at hBP; rw [sqrtStep_fn]
  exact GeneralOddParseval.tierA_exact_criterion hm hk2 hkn B q hq hBP hB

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
  rw [parsevalBalPeak_fn] at hBP; rw [sqrtStep_fn]
  exact GeneralOddParseval.tierB_exact_criterion hm hr3 hrm B' q hq hBP hB'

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
  rw [parsevalBalPeak_fn]
  exact GeneralOddParseval.cascade_gain_at_most_two hm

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
  rw [parsevalBalNL_fn, sqrtStep_fn]
  exact GeneralOddParseval.exact_coverage hm

/-- **Beating the balanced Parseval ceiling, exactly characterised (v3).** -/
theorem digit_criterion_beats_balanced_parseval {m : Nat} (hm : 3 ≤ m)
    (hdig : sqrtStep (m + 1) % 2 = 1 ∨
      (sqrtStep m % 2 = 0 ∧ sqrtStep (m + 1) % 2 = 0 ∧ sqrtStep (m + 2) % 2 = 1)) :
    ¬ ∃ F : Vec (2 * m + 1) → Bool,
      isBalanced (2 * m + 1) F ∧ hasNonlinearityAtLeast (2 * m + 1) F (parsevalBalNL m) := by
  rw [sqrtStep_fn] at hdig
  rw [isBalanced_fn, hasNonlinearityAtLeast_fn, parsevalBalNL_fn]
  exact GeneralOddParseval.digit_criterion_beats_balanced_parseval hm hdig

/-- **Zero-free spectra in every covered dimension (v3).** -/
theorem covered_dimension_zero_free {m : Nat} (hm : 3 ≤ m)
    (hdig : sqrtStep (m + 1) % 2 = 1 ∨
      (sqrtStep m % 2 = 0 ∧ sqrtStep (m + 1) % 2 = 0 ∧ sqrtStep (m + 2) % 2 = 1)) :
    ∀ F : Vec (2 * m + 1) → Bool, hasNonlinearityAtLeast (2 * m + 1) F (parsevalBalNL m) →
      ∀ a : Vec (2 * m + 1), walshBool F a ≠ 0 := by
  rw [sqrtStep_fn] at hdig
  rw [hasNonlinearityAtLeast_fn, parsevalBalNL_fn, walshBool_fn]
  exact GeneralOddParseval.covered_dimension_zero_free hm hdig

/-- **2-adic rigidity in every Tier-A dimension (v3).** If `b_(m+1) = 1` and
    `parsevalBalPeak m = 2^k (2q + 1)`, every function reaching the ceiling has
    `W_F(a) ≡ 2^k (mod 2^(k+1))` for all `a`. -/
theorem tierA_dimension_residue {m k : Nat} (hm : 3 ≤ m) (hA : sqrtStep (m + 1) % 2 = 1)
    (hk2 : 2 ≤ k) (q : Int) (hq : 0 ≤ q) (hB : parsevalBalPeak m = (2 : Int) ^ k * (2 * q + 1)) :
    ∀ F : Vec (2 * m + 1) → Bool, hasNonlinearityAtLeast (2 * m + 1) F (parsevalBalNL m) →
      ∀ a : Vec (2 * m + 1), walshBool F a % (2 : Int) ^ (k + 1) = (2 : Int) ^ k := by
  rw [sqrtStep_fn] at hA; rw [parsevalBalPeak_fn] at hB
  rw [hasNonlinearityAtLeast_fn, parsevalBalNL_fn, walshBool_fn]
  exact GeneralOddParseval.tierA_dimension_residue hm hA hk2 q hq hB

end GeneralOddParsevalChallenge
