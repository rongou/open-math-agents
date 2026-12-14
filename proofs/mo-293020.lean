import OMAStatements.S_mo_293020

/-!
# Proof for mo-293020: Simulate coin tossing by die tossing

We establish:
1. Parity obstruction (`tvDist = 1` when `n % 2 ≠ m % 2`).
2. Exact variances (`n` for `coinPMF n` and `m * (4k² - 1) / 3` for `diePMF m k`).
3. Uniform `O(1 / √m)` total variation upper bound via real discrete Parseval on `[0, π / 2]`,
   elementary Taylor/exponential/trigonometric bounds on `[0, 1/(2k)]`, `[1/(2k), π/(2k)]`,
   and `[π/(2k), π/2]`, and Chebyshev + Cauchy-Schwarz truncation at `R = ⌈τ √m⌉`.
-/

namespace OMA.P_mo_293020

open OMA.S_mo_293020
open scoped BigOperators

/-! ### Section 1: Basic PMF properties, parity obstruction, and exact variances -/

private def dieStep (k : ℕ) (j : Fin (2 * k)) : ℤ :=
  2 * (j : ℤ) + 1 - 2 * (k : ℤ)

private def revEquiv (n : ℕ) : Fin n ≃ Fin n where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

private lemma dieStep_rev (k : ℕ) (j : Fin (2 * k)) :
    dieStep k (Fin.rev j) = -dieStep k j := by
  unfold dieStep
  have hj : (j : ℕ) < 2 * k := j.isLt
  have hrev : (Fin.rev j : ℕ) = 2 * k - (j : ℕ) - 1 := by
    simp [Fin.rev]
    omega
  omega

private lemma dieStep_abs_le (k : ℕ) (j : Fin (2 * k)) :
    |dieStep k j| ≤ 2 * (k : ℤ) - 1 := by
  unfold dieStep
  have hj : (j : ℕ) < 2 * k := j.isLt
  rw [abs_le]
  omega

private lemma dieStep_mod_two (k : ℕ) (j : Fin (2 * k)) :
    dieStep k j % 2 = 1 := by
  unfold dieStep
  omega

private lemma summable_of_abs_bound {f : ℤ → ℝ} (B : ℤ) (h : ∀ z : ℤ, B < |z| → f z = 0) :
    Summable f := by
  refine summable_of_ne_finset_zero (s := Finset.Icc (-B) B) ?_
  intro z hz
  apply h
  rw [Finset.mem_Icc] at hz
  by_contra hle
  apply hz
  rw [not_lt, abs_le] at hle
  exact hle

private lemma tsum_eq_sum_Icc_of_abs_bound {f : ℤ → ℝ} (B : ℤ)
    (h : ∀ z : ℤ, B < |z| → f z = 0) :
    ∑' z : ℤ, f z = ∑ z ∈ Finset.Icc (-B) B, f z := by
  refine tsum_eq_sum (s := Finset.Icc (-B) B) ?_
  intro z hz
  apply h
  rw [Finset.mem_Icc] at hz
  by_contra hle
  apply hz
  rw [not_lt, abs_le] at hle
  exact hle

private lemma tsum_shift (f : ℤ → ℝ) (a : ℤ) :
    ∑' z : ℤ, f (z - a) = ∑' z : ℤ, f z := by
  exact Equiv.tsum_eq (Equiv.subRight a) f

private lemma tsum_neg_eq (f : ℤ → ℝ) :
    ∑' z : ℤ, f (-z) = ∑' z : ℤ, f z := by
  exact Equiv.tsum_eq (Equiv.neg ℤ) f

private lemma coinPMF_nonneg (n : ℕ) (z : ℤ) : 0 ≤ coinPMF n z := by
  induction n generalizing z with
  | zero =>
    unfold coinPMF
    split_ifs <;> norm_num
  | succ n ih =>
    unfold coinPMF
    linarith [ih (z - 1), ih (z + 1)]

private lemma coinPMF_support (n : ℕ) (z : ℤ) (hz : (n : ℤ) < |z|) : coinPMF n z = 0 := by
  induction n generalizing z with
  | zero =>
    unfold coinPMF
    have hne : z ≠ 0 := by
      intro h0
      subst h0
      simp at hz
    simp [hne]
  | succ n ih =>
    unfold coinPMF
    have h1 : (n : ℤ) < |z - 1| := by
      have := abs_sub_abs_le_abs_sub z 1
      simp only [abs_one] at this
      omega
    have h2 : (n : ℤ) < |z + 1| := by
      have := abs_sub_abs_le_abs_sub z (-1)
      simp only [sub_neg_eq_add, abs_neg, abs_one] at this
      omega
    rw [ih (z - 1) h1, ih (z + 1) h2]
    ring

private lemma coinPMF_summable (n : ℕ) : Summable (coinPMF n) :=
  summable_of_abs_bound n (coinPMF_support n)

private lemma coinPMF_tsum (n : ℕ) : ∑' z : ℤ, coinPMF n z = 1 := by
  induction n with
  | zero =>
    rw [tsum_eq_sum_Icc_of_abs_bound 0 (coinPMF_support 0)]
    simp [coinPMF]
  | succ n ih =>
    have h1 : Summable (fun z : ℤ => coinPMF n (z - 1)) :=
      (coinPMF_summable n).comp_injective (Equiv.subRight (1 : ℤ)).injective
    have h2 : Summable (fun z : ℤ => coinPMF n (z + 1)) :=
      (coinPMF_summable n).comp_injective (Equiv.addRight (1 : ℤ)).injective
    calc
      ∑' z : ℤ, coinPMF (n + 1) z
          = ∑' z : ℤ, ((coinPMF n (z - 1) + coinPMF n (z + 1)) * (1 / 2 : ℝ)) := by
              congr 1; ext z
              rw [show coinPMF (n + 1) z = (coinPMF n (z - 1) + coinPMF n (z + 1)) / 2 from rfl]
              ring
      _ = (∑' z : ℤ, (coinPMF n (z - 1) + coinPMF n (z + 1))) * (1 / 2 : ℝ) :=
              tsum_mul_right
      _ = ((∑' z : ℤ, coinPMF n (z - 1)) + ∑' z : ℤ, coinPMF n (z + 1)) * (1 / 2 : ℝ) := by
              rw [h1.tsum_add h2]
      _ = (1 + 1) * (1 / 2 : ℝ) := by
              have hs1 : ∑' z : ℤ, coinPMF n (z - 1) = 1 := by
                rw [tsum_shift, ih]
              have hs2 : ∑' z : ℤ, coinPMF n (z + 1) = 1 := by
                simpa [sub_neg_eq_add] using (tsum_shift (coinPMF n) (-1)).trans ih
              rw [hs1, hs2]
      _ = 1 := by ring

private lemma coinPMF_neg (n : ℕ) (z : ℤ) : coinPMF n (-z) = coinPMF n z := by
  induction n generalizing z with
  | zero =>
    unfold coinPMF
    simp
  | succ n ih =>
    unfold coinPMF
    have h1 : coinPMF n (-z - 1) = coinPMF n (z + 1) := by
      have : -z - 1 = -(z + 1) := by ring
      rw [this, ih]
    have h2 : coinPMF n (-z + 1) = coinPMF n (z - 1) := by
      have : -z + 1 = -(z - 1) := by ring
      rw [this, ih]
    rw [h1, h2]
    ring

private lemma coinPMF_parity (n : ℕ) (z : ℤ) (h : z % 2 ≠ (n : ℤ) % 2) : coinPMF n z = 0 := by
  induction n generalizing z with
  | zero =>
    unfold coinPMF
    have hne : z ≠ 0 := by
      intro h0
      subst h0
      simp at h
    simp [hne]
  | succ n ih =>
    unfold coinPMF
    have h1 : (z - 1) % 2 ≠ (n : ℤ) % 2 := by omega
    have h2 : (z + 1) % 2 ≠ (n : ℤ) % 2 := by omega
    rw [ih (z - 1) h1, ih (z + 1) h2]
    ring

private lemma diePMF_nonneg (m k : ℕ) (hk : 1 ≤ k) (z : ℤ) : 0 ≤ diePMF m k z := by
  induction m generalizing z with
  | zero =>
    unfold diePMF
    split_ifs <;> norm_num
  | succ m ih =>
    unfold diePMF
    apply mul_nonneg
    · positivity
    · exact Finset.sum_nonneg (fun j _ => ih _)

private lemma diePMF_support (m k : ℕ) (_hk : 1 ≤ k) (z : ℤ)
    (hz : (m : ℤ) * (2 * (k : ℤ) - 1) < |z|) : diePMF m k z = 0 := by
  induction m generalizing z with
  | zero =>
    unfold diePMF
    simp only [Nat.cast_zero, zero_mul] at hz
    have hne : z ≠ 0 := by
      intro h0
      subst h0
      simp at hz
    simp [hne]
  | succ m ih =>
    unfold diePMF
    have hsum : ∑ j : Fin (2 * k), diePMF m k (z - dieStep k j) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      apply ih
      have hstep := dieStep_abs_le k j
      have htri := abs_sub_abs_le_abs_sub z (dieStep k j)
      push_cast at hz
      linarith
    simpa [dieStep] using congrArg ((1 / (2 * (k : ℝ))) * ·) hsum

private lemma diePMF_summable (m k : ℕ) (hk : 1 ≤ k) : Summable (diePMF m k) :=
  summable_of_abs_bound ((m : ℤ) * (2 * (k : ℤ) - 1)) (diePMF_support m k hk)

private lemma diePMF_tsum (m k : ℕ) (hk : 1 ≤ k) : ∑' z : ℤ, diePMF m k z = 1 := by
  induction m with
  | zero =>
    rw [tsum_eq_sum_Icc_of_abs_bound 0 (by simpa using diePMF_support 0 k hk)]
    simp [diePMF]
  | succ m ih =>
    have hsum : ∀ j : Fin (2 * k), Summable (fun z : ℤ => diePMF m k (z - dieStep k j)) :=
      fun j => (diePMF_summable m k hk).comp_injective (Equiv.subRight (dieStep k j)).injective
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc
      ∑' z : ℤ, diePMF (m + 1) k z
          = (1 / (2 * (k : ℝ))) *
              ∑' z : ℤ, ∑ j : Fin (2 * k), diePMF m k (z - dieStep k j) := by
              simpa [diePMF, dieStep] using
                (tsum_mul_left (a := (1 / (2 * (k : ℝ))))
                  (f := fun z : ℤ => ∑ j : Fin (2 * k), diePMF m k (z - dieStep k j)))
      _ = (1 / (2 * (k : ℝ))) *
              ∑ j : Fin (2 * k), ∑' z : ℤ, diePMF m k (z - dieStep k j) := by
              rw [Summable.tsum_finsetSum (fun j _ => hsum j)]
      _ = (1 / (2 * (k : ℝ))) * ∑ _j : Fin (2 * k), (1 : ℝ) := by
              congr 1
              apply Finset.sum_congr rfl
              intro j _
              rw [tsum_shift, ih]
      _ = (1 / (2 * (k : ℝ))) * (2 * (k : ℝ)) := by
              simp [Nat.cast_mul]
      _ = 1 := by
              field_simp [hk_ne]

private lemma diePMF_neg (m k : ℕ) (z : ℤ) : diePMF m k (-z) = diePMF m k z := by
  induction m generalizing z with
  | zero =>
    unfold diePMF
    simp
  | succ m ih =>
    unfold diePMF
    congr 1
    calc
      ∑ j : Fin (2 * k), diePMF m k (-z - dieStep k j)
          = ∑ j : Fin (2 * k), diePMF m k (-z - dieStep k (Fin.rev j)) := by
              symm
              exact Equiv.sum_comp (revEquiv (2 * k)) (fun j => diePMF m k (-z - dieStep k j))
      _ = ∑ j : Fin (2 * k), diePMF m k (z - dieStep k j) := by
              apply Finset.sum_congr rfl
              intro j _
              rw [dieStep_rev]
              have : -z - -dieStep k j = -(z - dieStep k j) := by ring
              rw [this, ih]

private lemma diePMF_parity (m k : ℕ) (z : ℤ) (h : z % 2 ≠ (m : ℤ) % 2) :
    diePMF m k z = 0 := by
  induction m generalizing z with
  | zero =>
    unfold diePMF
    have hne : z ≠ 0 := by
      intro h0
      subst h0
      simp at h
    simp [hne]
  | succ m ih =>
    unfold diePMF
    have hsum : ∑ j : Fin (2 * k), diePMF m k (z - dieStep k j) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      apply ih
      have hmod := dieStep_mod_two k j
      omega
    simpa [dieStep] using congrArg ((1 / (2 * (k : ℝ))) * ·) hsum

private lemma diePMF_one (m : ℕ) (z : ℤ) : diePMF m 1 z = coinPMF m z := by
  induction m generalizing z with
  | zero =>
    rfl
  | succ m ih =>
    rw [show diePMF (m + 1) 1 z = (1 / (2 * ((1 : ℕ) : ℝ))) *
          ∑ j : Fin (2 * 1), diePMF m 1 (z - (2 * (j : ℤ) + 1 - 2 * ((1 : ℕ) : ℤ))) from rfl,
      show coinPMF (m + 1) z = (coinPMF m (z - 1) + coinPMF m (z + 1)) / 2 from rfl]
    simp_rw [ih]
    have hsum2 : ∑ j : Fin (2 * 1), coinPMF m (z - (2 * (j : ℤ) + 1 - 2 * ((1 : ℕ) : ℤ))) =
        coinPMF m (z + 1) + coinPMF m (z - 1) := by
      change ∑ j : Fin 2, coinPMF m (z - (2 * (j : ℤ) + 1 - 2)) = _
      rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
      have h1 : z - (2 * (0 : ℤ) + 1 - 2) = z + 1 := by ring
      have h2 : z - (2 * (1 : ℤ) + 1 - 2) = z - 1 := by ring
      rw [h1, h2]
    rw [hsum2]
    norm_num
    ring

private lemma parity_obstruction (n m k : ℕ) (hk : 1 ≤ k) (hpar : n % 2 ≠ m % 2) :
    tvDist (coinPMF n) (diePMF m k) = 1 := by
  unfold tvDist
  have hpoint : ∀ z : ℤ, |coinPMF n z - diePMF m k z| = coinPMF n z + diePMF m k z := by
    intro z
    by_cases hzn : z % 2 = (n : ℤ) % 2
    · have hzm : z % 2 ≠ (m : ℤ) % 2 := by omega
      rw [diePMF_parity m k z hzm, sub_zero, add_zero, abs_of_nonneg (coinPMF_nonneg n z)]
    · rw [coinPMF_parity n z hzn, zero_sub, zero_add, abs_neg,
        abs_of_nonneg (diePMF_nonneg m k hk z)]
  simp_rw [hpoint]
  rw [(coinPMF_summable n).tsum_add (diePMF_summable m k hk), coinPMF_tsum n,
    diePMF_tsum m k hk]
  ring

private lemma tsum_z_mul_symm {f : ℤ → ℝ} (hsym : ∀ z : ℤ, f (-z) = f z) :
    ∑' z : ℤ, (z : ℝ) * f z = 0 := by
  have h := tsum_neg_eq (fun z : ℤ => (z : ℝ) * f z)
  have h2 : ∑' z : ℤ, ((-z : ℤ) : ℝ) * f (-z) = -(∑' z : ℤ, (z : ℝ) * f z) := by
    calc
      ∑' z : ℤ, ((-z : ℤ) : ℝ) * f (-z)
          = ∑' z : ℤ, -((z : ℝ) * f z) := by
              congr 1; ext z; rw [hsym z]; simp
      _ = -(∑' z : ℤ, (z : ℝ) * f z) := tsum_neg
  linarith

private lemma tsum_sq_mul_shift {f : ℤ → ℝ} (B : ℤ) (hsupp : ∀ z : ℤ, B < |z| → f z = 0)
    (hsym : ∀ z : ℤ, f (-z) = f z) (a : ℤ) :
    ∑' z : ℤ, (z : ℝ) ^ 2 * f (z - a) =
      (∑' z : ℤ, (z : ℝ) ^ 2 * f z) + (a : ℝ) ^ 2 * (∑' z : ℤ, f z) := by
  have hsum2 : Summable (fun z : ℤ => (z : ℝ) ^ 2 * f z) :=
    summable_of_abs_bound B (fun z hz => by rw [hsupp z hz, mul_zero])
  have hsum1 : Summable (fun z : ℤ => (2 * (a : ℝ)) * ((z : ℝ) * f z)) :=
    summable_of_abs_bound B (fun z hz => by rw [hsupp z hz, mul_zero, mul_zero])
  have hsum0 : Summable (fun z : ℤ => (a : ℝ) ^ 2 * f z) :=
    summable_of_abs_bound B (fun z hz => by rw [hsupp z hz, mul_zero])
  calc
    ∑' z : ℤ, (z : ℝ) ^ 2 * f (z - a)
        = ∑' z : ℤ, ((z + a : ℤ) : ℝ) ^ 2 * f z := by
            simpa [add_sub_cancel_right] using
              (Equiv.tsum_eq (Equiv.addRight a) (fun z : ℤ => (z : ℝ) ^ 2 * f (z - a))).symm
    _ = ∑' z : ℤ,
          ((z : ℝ) ^ 2 * f z + (2 * (a : ℝ)) * ((z : ℝ) * f z) + (a : ℝ) ^ 2 * f z) := by
            congr 1; ext z; push_cast; ring
    _ = (∑' z : ℤ, ((z : ℝ) ^ 2 * f z + (2 * (a : ℝ)) * ((z : ℝ) * f z))) +
          ∑' z : ℤ, (a : ℝ) ^ 2 * f z := (hsum2.add hsum1).tsum_add hsum0
    _ = (∑' z : ℤ, (z : ℝ) ^ 2 * f z) + (∑' z : ℤ, (2 * (a : ℝ)) * ((z : ℝ) * f z)) +
          ∑' z : ℤ, (a : ℝ) ^ 2 * f z := by rw [hsum2.tsum_add hsum1]
    _ = (∑' z : ℤ, (z : ℝ) ^ 2 * f z) + (2 * (a : ℝ)) * (∑' z : ℤ, (z : ℝ) * f z) +
          (a : ℝ) ^ 2 * (∑' z : ℤ, f z) := by rw [tsum_mul_left, tsum_mul_left]
    _ = (∑' z : ℤ, (z : ℝ) ^ 2 * f z) + (a : ℝ) ^ 2 * (∑' z : ℤ, f z) := by
          rw [tsum_z_mul_symm hsym]; ring

private lemma coinPMF_variance (n : ℕ) :
    ∑' z : ℤ, (z : ℝ) ^ 2 * coinPMF n z = (n : ℝ) := by
  induction n with
  | zero =>
    rw [tsum_eq_sum_Icc_of_abs_bound 0
      (fun z hz => by rw [coinPMF_support 0 z hz, mul_zero])]
    simp [coinPMF]
  | succ n ih =>
    have h1 : Summable (fun z : ℤ => (z : ℝ) ^ 2 * coinPMF n (z - 1)) := by
      refine summable_of_abs_bound ((n : ℤ) + 1) ?_
      intro z hz
      have : (n : ℤ) < |z - 1| := by
        have := abs_sub_abs_le_abs_sub z 1
        simp only [abs_one] at this
        omega
      rw [coinPMF_support n (z - 1) this, mul_zero]
    have h2 : Summable (fun z : ℤ => (z : ℝ) ^ 2 * coinPMF n (z + 1)) := by
      refine summable_of_abs_bound ((n : ℤ) + 1) ?_
      intro z hz
      have : (n : ℤ) < |z + 1| := by
        have := abs_sub_abs_le_abs_sub z (-1)
        simp only [sub_neg_eq_add, abs_neg, abs_one] at this
        omega
      rw [coinPMF_support n (z + 1) this, mul_zero]
    calc
      ∑' z : ℤ, (z : ℝ) ^ 2 * coinPMF (n + 1) z
          = (∑' z : ℤ, ((z : ℝ) ^ 2 * coinPMF n (z - 1) + (z : ℝ) ^ 2 * coinPMF n (z + 1))) *
              (1 / 2 : ℝ) := by
              rw [← tsum_mul_right]
              congr 1; ext z
              rw [show coinPMF (n + 1) z = (coinPMF n (z - 1) + coinPMF n (z + 1)) / 2 from rfl]
              ring
      _ = ((∑' z : ℤ, (z : ℝ) ^ 2 * coinPMF n (z - 1)) +
            ∑' z : ℤ, (z : ℝ) ^ 2 * coinPMF n (z + 1)) * (1 / 2 : ℝ) := by
              rw [h1.tsum_add h2]
      _ = (((n : ℝ) + 1) + ((n : ℝ) + 1)) * (1 / 2 : ℝ) := by
              have hs1 := tsum_sq_mul_shift n (coinPMF_support n) (coinPMF_neg n) 1
              have hs2 := tsum_sq_mul_shift n (coinPMF_support n) (coinPMF_neg n) (-1)
              simp only [sub_neg_eq_add, Int.cast_one, Int.cast_neg, one_pow, neg_sq,
                one_mul, ih, coinPMF_tsum n] at hs1 hs2
              rw [hs1, hs2]
      _ = ((n + 1 : ℕ) : ℝ) := by push_cast; ring

private lemma sum_dieStep_sq (k : ℕ) :
    ∑ j : Fin (2 * k), ((dieStep k j : ℤ) : ℝ) ^ 2 =
      (2 * (k : ℝ)) * (4 * (k : ℝ) ^ 2 - 1) / 3 := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hsplit :
        ∑ j : Fin (2 * (k + 1)), ((dieStep (k + 1) j : ℤ) : ℝ) ^ 2 =
          ((dieStep (k + 1) 0 : ℤ) : ℝ) ^ 2 +
            ∑ j : Fin (2 * k + 1), ((dieStep (k + 1) j.succ : ℤ) : ℝ) ^ 2 :=
      Fin.sum_univ_succ (n := 2 * k + 1)
        (f := fun j : Fin (2 * (k + 1)) => ((dieStep (k + 1) j : ℤ) : ℝ) ^ 2)
    have hsplit2 :
        ∑ j : Fin (2 * k + 1), ((dieStep (k + 1) j.succ : ℤ) : ℝ) ^ 2 =
          (∑ j : Fin (2 * k), ((dieStep k j : ℤ) : ℝ) ^ 2) +
            ((2 * (k : ℝ) + 1) ^ 2) := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · apply Finset.sum_congr rfl
        intro j _
        unfold dieStep
        simp only [Fin.val_succ, Fin.val_castSucc]
        push_cast
        ring
      · unfold dieStep
        simp only [Fin.val_last, Fin.val_succ]
        push_cast
        ring
    have h0 : ((dieStep (k + 1) 0 : ℤ) : ℝ) ^ 2 = (2 * (k : ℝ) + 1) ^ 2 := by
      unfold dieStep
      simp only [Fin.val_zero]
      push_cast
      ring
    rw [hsplit, hsplit2, h0, ih]
    push_cast
    ring

private lemma diePMF_variance (m k : ℕ) (hk : 1 ≤ k) :
    ∑' z : ℤ, (z : ℝ) ^ 2 * diePMF m k z =
      (m : ℝ) * (4 * (k : ℝ) ^ 2 - 1) / 3 := by
  induction m with
  | zero =>
    rw [tsum_eq_sum_Icc_of_abs_bound 0
      (fun z hz => by
        have h0 := diePMF_support 0 k hk z (by simpa using hz)
        rw [h0, mul_zero])]
    simp [diePMF]
  | succ m ih =>
    have hsum : ∀ j : Fin (2 * k),
        Summable (fun z : ℤ => (z : ℝ) ^ 2 * diePMF m k (z - dieStep k j)) := by
      intro j
      refine summable_of_abs_bound (((m : ℤ) + 1) * (2 * (k : ℤ) - 1)) ?_
      intro z hz
      have hstep := dieStep_abs_le k j
      have htri := abs_sub_abs_le_abs_sub z (dieStep k j)
      have hz' : (m : ℤ) * (2 * (k : ℤ) - 1) < |z - dieStep k j| := by linarith
      rw [diePMF_support m k hk (z - dieStep k j) hz', mul_zero]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc
      ∑' z : ℤ, (z : ℝ) ^ 2 * diePMF (m + 1) k z
          = (1 / (2 * (k : ℝ))) *
              ∑' z : ℤ, ∑ j : Fin (2 * k), (z : ℝ) ^ 2 * diePMF m k (z - dieStep k j) := by
              rw [← tsum_mul_left]
              congr 1; ext z
              simp only [diePMF, dieStep, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              ring
      _ = (1 / (2 * (k : ℝ))) *
              ∑ j : Fin (2 * k), ∑' z : ℤ, (z : ℝ) ^ 2 * diePMF m k (z - dieStep k j) := by
              rw [Summable.tsum_finsetSum (fun j _ => hsum j)]
      _ = (1 / (2 * (k : ℝ))) *
              ∑ j : Fin (2 * k),
                ((m : ℝ) * (4 * (k : ℝ) ^ 2 - 1) / 3 + ((dieStep k j : ℤ) : ℝ) ^ 2) := by
              congr 1
              apply Finset.sum_congr rfl
              intro j _
              rw [tsum_sq_mul_shift ((m : ℤ) * (2 * (k : ℤ) - 1)) (diePMF_support m k hk)
                (diePMF_neg m k) (dieStep k j), ih, diePMF_tsum m k hk, mul_one]
      _ = (1 / (2 * (k : ℝ))) *
              ((2 * (k : ℝ)) * ((m : ℝ) * (4 * (k : ℝ) ^ 2 - 1) / 3) +
                (2 * (k : ℝ)) * (4 * (k : ℝ) ^ 2 - 1) / 3) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, sum_dieStep_sq k]
              push_cast
              ring
      _ = ((m + 1 : ℕ) : ℝ) * (4 * (k : ℝ) ^ 2 - 1) / 3 := by
              push_cast
              field_simp [hk_ne]

/-! ### Section 2: Characteristic functions and Real Discrete Parseval -/

private noncomputable def dieChar (k : ℕ) (t : ℝ) : ℝ :=
  (1 / (2 * (k : ℝ))) * ∑ j : Fin (2 * k), Real.cos (((dieStep k j : ℤ) : ℝ) * t)

private lemma tsum_sin_mul_symm {f : ℤ → ℝ} (hsym : ∀ z : ℤ, f (-z) = f z) (t : ℝ) :
    ∑' z : ℤ, f z * Real.sin ((z : ℝ) * t) = 0 := by
  have h := tsum_neg_eq (fun z : ℤ => f z * Real.sin ((z : ℝ) * t))
  have h2 : ∑' z : ℤ, f (-z) * Real.sin (((-z : ℤ) : ℝ) * t) =
      -(∑' z : ℤ, f z * Real.sin ((z : ℝ) * t)) := by
    calc
      ∑' z : ℤ, f (-z) * Real.sin (((-z : ℤ) : ℝ) * t)
          = ∑' z : ℤ, -(f z * Real.sin ((z : ℝ) * t)) := by
              congr 1; ext z
              rw [hsym z, Int.cast_neg, neg_mul, Real.sin_neg]
              ring
      _ = -(∑' z : ℤ, f z * Real.sin ((z : ℝ) * t)) := tsum_neg
  linarith

private lemma tsum_cos_mul_shift {f : ℤ → ℝ} (B : ℤ) (hsupp : ∀ z : ℤ, B < |z| → f z = 0)
    (hsym : ∀ z : ℤ, f (-z) = f z) (a : ℤ) (t : ℝ) :
    ∑' z : ℤ, f (z - a) * Real.cos ((z : ℝ) * t) =
      (∑' z : ℤ, f z * Real.cos ((z : ℝ) * t)) * Real.cos ((a : ℝ) * t) := by
  have hc : Summable (fun z : ℤ => f z * Real.cos ((z : ℝ) * t) * Real.cos ((a : ℝ) * t)) :=
    summable_of_abs_bound B (fun z hz => by rw [hsupp z hz]; ring)
  have hs : Summable (fun z : ℤ => f z * Real.sin ((z : ℝ) * t) * Real.sin ((a : ℝ) * t)) :=
    summable_of_abs_bound B (fun z hz => by rw [hsupp z hz]; ring)
  calc
    ∑' z : ℤ, f (z - a) * Real.cos ((z : ℝ) * t)
        = ∑' z : ℤ, f z * Real.cos (((z + a : ℤ) : ℝ) * t) := by
            simpa [add_sub_cancel_right] using
              (Equiv.tsum_eq (Equiv.addRight a)
                (fun z : ℤ => f (z - a) * Real.cos ((z : ℝ) * t))).symm
    _ = ∑' z : ℤ, (f z * Real.cos ((z : ℝ) * t) * Real.cos ((a : ℝ) * t) -
          f z * Real.sin ((z : ℝ) * t) * Real.sin ((a : ℝ) * t)) := by
            congr 1; ext z
            rw [Int.cast_add, add_mul, Real.cos_add]
            ring
    _ = (∑' z : ℤ, f z * Real.cos ((z : ℝ) * t) * Real.cos ((a : ℝ) * t)) -
          ∑' z : ℤ, f z * Real.sin ((z : ℝ) * t) * Real.sin ((a : ℝ) * t) := hc.tsum_sub hs
    _ = (∑' z : ℤ, f z * Real.cos ((z : ℝ) * t)) * Real.cos ((a : ℝ) * t) -
          (∑' z : ℤ, f z * Real.sin ((z : ℝ) * t)) * Real.sin ((a : ℝ) * t) := by
            rw [tsum_mul_right, tsum_mul_right]
    _ = (∑' z : ℤ, f z * Real.cos ((z : ℝ) * t)) * Real.cos ((a : ℝ) * t) := by
            rw [tsum_sin_mul_symm hsym t]; ring

private lemma coinPMF_char (n : ℕ) (t : ℝ) :
    ∑' z : ℤ, coinPMF n z * Real.cos ((z : ℝ) * t) = (Real.cos t) ^ n := by
  induction n with
  | zero =>
    rw [tsum_eq_sum_Icc_of_abs_bound 0
      (fun z hz => by rw [coinPMF_support 0 z hz, zero_mul])]
    simp [coinPMF]
  | succ n ih =>
    have h1 : Summable (fun z : ℤ => coinPMF n (z - 1) * Real.cos ((z : ℝ) * t)) := by
      refine summable_of_abs_bound ((n : ℤ) + 1) ?_
      intro z hz
      have : (n : ℤ) < |z - 1| := by
        have := abs_sub_abs_le_abs_sub z 1
        simp only [abs_one] at this
        omega
      rw [coinPMF_support n (z - 1) this, zero_mul]
    have h2 : Summable (fun z : ℤ => coinPMF n (z + 1) * Real.cos ((z : ℝ) * t)) := by
      refine summable_of_abs_bound ((n : ℤ) + 1) ?_
      intro z hz
      have : (n : ℤ) < |z + 1| := by
        have := abs_sub_abs_le_abs_sub z (-1)
        simp only [sub_neg_eq_add, abs_neg, abs_one] at this
        omega
      rw [coinPMF_support n (z + 1) this, zero_mul]
    calc
      ∑' z : ℤ, coinPMF (n + 1) z * Real.cos ((z : ℝ) * t)
          = (∑' z : ℤ, (coinPMF n (z - 1) * Real.cos ((z : ℝ) * t) +
              coinPMF n (z + 1) * Real.cos ((z : ℝ) * t))) * (1 / 2 : ℝ) := by
              rw [← tsum_mul_right]
              congr 1; ext z
              rw [show coinPMF (n + 1) z = (coinPMF n (z - 1) + coinPMF n (z + 1)) / 2 from rfl]
              ring
      _ = ((∑' z : ℤ, coinPMF n (z - 1) * Real.cos ((z : ℝ) * t)) +
            ∑' z : ℤ, coinPMF n (z + 1) * Real.cos ((z : ℝ) * t)) * (1 / 2 : ℝ) := by
              rw [h1.tsum_add h2]
      _ = ((Real.cos t) ^ n * Real.cos t + (Real.cos t) ^ n * Real.cos t) * (1 / 2 : ℝ) := by
              have hs1 := tsum_cos_mul_shift n (coinPMF_support n) (coinPMF_neg n) 1 t
              have hs2 := tsum_cos_mul_shift n (coinPMF_support n) (coinPMF_neg n) (-1) t
              simp only [sub_neg_eq_add, Int.cast_one, Int.cast_neg, one_mul, neg_mul,
                Real.cos_neg, ih] at hs1 hs2
              rw [hs1, hs2]
      _ = (Real.cos t) ^ (n + 1) := by ring

private lemma diePMF_char (m k : ℕ) (hk : 1 ≤ k) (t : ℝ) :
    ∑' z : ℤ, diePMF m k z * Real.cos ((z : ℝ) * t) = (dieChar k t) ^ m := by
  induction m with
  | zero =>
    rw [tsum_eq_sum_Icc_of_abs_bound 0
      (fun z hz => by
        have h0 := diePMF_support 0 k hk z (by simpa using hz)
        rw [h0, zero_mul])]
    simp [diePMF]
  | succ m ih =>
    have hsum : ∀ j : Fin (2 * k),
        Summable (fun z : ℤ => diePMF m k (z - dieStep k j) * Real.cos ((z : ℝ) * t)) := by
      intro j
      refine summable_of_abs_bound (((m : ℤ) + 1) * (2 * (k : ℤ) - 1)) ?_
      intro z hz
      have hstep := dieStep_abs_le k j
      have htri := abs_sub_abs_le_abs_sub z (dieStep k j)
      have hz' : (m : ℤ) * (2 * (k : ℤ) - 1) < |z - dieStep k j| := by linarith
      rw [diePMF_support m k hk (z - dieStep k j) hz', zero_mul]
    calc
      ∑' z : ℤ, diePMF (m + 1) k z * Real.cos ((z : ℝ) * t)
          = (1 / (2 * (k : ℝ))) *
              ∑' z : ℤ, ∑ j : Fin (2 * k),
                diePMF m k (z - dieStep k j) * Real.cos ((z : ℝ) * t) := by
              rw [← tsum_mul_left]
              congr 1; ext z
              simp only [diePMF, dieStep, Finset.mul_sum, Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro j _
              ring
      _ = (1 / (2 * (k : ℝ))) *
              ∑ j : Fin (2 * k),
                ∑' z : ℤ, diePMF m k (z - dieStep k j) * Real.cos ((z : ℝ) * t) := by
              rw [Summable.tsum_finsetSum (fun j _ => hsum j)]
      _ = (1 / (2 * (k : ℝ))) *
              ∑ j : Fin (2 * k),
                (dieChar k t) ^ m * Real.cos (((dieStep k j : ℤ) : ℝ) * t) := by
              congr 1
              apply Finset.sum_congr rfl
              intro j _
              rw [tsum_cos_mul_shift ((m : ℤ) * (2 * (k : ℤ) - 1)) (diePMF_support m k hk)
                (diePMF_neg m k) (dieStep k j) t, ih]
      _ = (dieChar k t) ^ (m + 1) := by
              rw [← Finset.mul_sum]
              unfold dieChar
              ring

private lemma dieChar_mul_sin (k : ℕ) (hk : 1 ≤ k) (t : ℝ) :
    2 * (k : ℝ) * Real.sin t * dieChar k t = Real.sin (2 * (k : ℝ) * t) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : 2 * (k : ℝ) * Real.sin t * dieChar k t =
      (1 / 2 : ℝ) * ∑ j ∈ Finset.range (2 * k),
        (Real.sin ((2 * ((j + 1 : ℕ) : ℝ) - 2 * (k : ℝ)) * t) -
          Real.sin ((2 * (j : ℝ) - 2 * (k : ℝ)) * t)) := by
    unfold dieChar
    have hcancel : 2 * (k : ℝ) * Real.sin t *
        ((1 / (2 * (k : ℝ))) * ∑ j : Fin (2 * k), Real.cos (((dieStep k j : ℤ) : ℝ) * t)) =
        ∑ j : Fin (2 * k), Real.sin t * Real.cos (((dieStep k j : ℤ) : ℝ) * t) := by
      rw [← mul_assoc, mul_comm (2 * (k : ℝ) * Real.sin t) (1 / (2 * (k : ℝ)))]
      have : (1 / (2 * (k : ℝ))) * (2 * (k : ℝ) * Real.sin t) = Real.sin t := by
        field_simp [hk_ne]
      rw [this, Finset.mul_sum]
    rw [hcancel, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold dieStep
    push_cast
    have ha : (2 * ((j : ℝ) + 1) - 2 * (k : ℝ)) * t =
        (2 * (j : ℝ) + 1 - 2 * (k : ℝ)) * t + t := by ring
    have hb : (2 * (j : ℝ) - 2 * (k : ℝ)) * t =
        (2 * (j : ℝ) + 1 - 2 * (k : ℝ)) * t - t := by ring
    rw [ha, hb, Real.sin_add, Real.sin_sub]
    ring
  rw [h1, Finset.sum_range_sub (fun j : ℕ => Real.sin ((2 * (j : ℝ) - 2 * (k : ℝ)) * t)) (2 * k)]
  push_cast
  have ha : (2 * (2 * (k : ℝ)) - 2 * (k : ℝ)) * t = 2 * (k : ℝ) * t := by ring
  have hb : (2 * (0 : ℝ) - 2 * (k : ℝ)) * t = -(2 * (k : ℝ) * t) := by ring
  rw [ha, hb, Real.sin_neg]
  ring

private lemma integral_cos_two_mul (r : ℤ) :
    ∫ t in (0 : ℝ)..(Real.pi / 2), Real.cos (2 * (r : ℝ) * t) =
      if r = 0 then Real.pi / 2 else 0 := by
  by_cases hr : r = 0
  · subst hr
    simp
  · rw [if_neg hr]
    have hr_ne : (2 * (r : ℝ)) ≠ 0 := by
      have : (r : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hr
      exact mul_ne_zero two_ne_zero this
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun x : ℝ => Real.sin (2 * (r : ℝ) * x) / (2 * (r : ℝ)))
          (Real.cos (2 * (r : ℝ) * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => 2 * (r : ℝ) * x) (2 * (r : ℝ)) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * (r : ℝ))
      have h2 := (Real.hasDerivAt_sin (2 * (r : ℝ) * t)).comp t h1
      have h3 := h2.div_const (2 * (r : ℝ))
      simpa [mul_div_cancel_right₀ _ hr_ne] using h3
    have hint : IntervalIntegrable (fun t : ℝ => Real.cos (2 * (r : ℝ) * t))
        MeasureTheory.volume 0 (Real.pi / 2) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hpi : 2 * (r : ℝ) * (Real.pi / 2) = (r : ℝ) * Real.pi := by ring
    rw [hpi, Real.sin_int_mul_pi]
    simp

private lemma discrete_parseval {d : ℤ → ℝ} (B : ℤ) (_hB : 0 ≤ B)
    (hsupp : ∀ z : ℤ, B < |z| → d z = 0)
    (hsym : ∀ z : ℤ, d (-z) = d z)
    (p : ℤ) (hpar : ∀ z : ℤ, z % 2 ≠ p % 2 → d z = 0) :
    ∑' z : ℤ, (d z) ^ 2 =
      (2 / Real.pi) *
        ∫ t in (0 : ℝ)..(Real.pi / 2), (∑' z : ℤ, d z * Real.cos ((z : ℝ) * t)) ^ 2 := by
  let S : Finset ℤ := Finset.Icc (-B) B
  have htsum_sq : ∑' z : ℤ, (d z) ^ 2 = ∑ z ∈ S, (d z) ^ 2 :=
    tsum_eq_sum_Icc_of_abs_bound B (fun z hz => by rw [hsupp z hz]; ring)
  have hchar : ∀ t : ℝ, ∑' z : ℤ, d z * Real.cos ((z : ℝ) * t) =
      ∑ z ∈ S, d z * Real.cos ((z : ℝ) * t) :=
    fun t => tsum_eq_sum_Icc_of_abs_bound B (fun z hz => by rw [hsupp z hz, zero_mul])
  simp_rw [hchar]
  have hexpand : ∀ t : ℝ,
      (∑ z ∈ S, d z * Real.cos ((z : ℝ) * t)) ^ 2 =
        ∑ z₁ ∈ S, ∑ z₂ ∈ S,
          (d z₁ * d z₂ / 2) *
            (Real.cos (((z₁ - z₂ : ℤ) : ℝ) * t) + Real.cos (((z₁ + z₂ : ℤ) : ℝ) * t)) := by
    intro t
    rw [sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro z₁ _
    apply Finset.sum_congr rfl
    intro z₂ _
    have hc := Real.cos_add ((z₁ : ℝ) * t) ((z₂ : ℝ) * t)
    have hs := Real.cos_sub ((z₁ : ℝ) * t) ((z₂ : ℝ) * t)
    push_cast
    rw [sub_mul, add_mul, hc, hs]
    ring
  simp_rw [hexpand]
  have hint_inner : ∀ z₁ z₂ : ℤ,
      IntervalIntegrable
        (fun t : ℝ => (d z₁ * d z₂ / 2) *
          (Real.cos (((z₁ - z₂ : ℤ) : ℝ) * t) + Real.cos (((z₁ + z₂ : ℤ) : ℝ) * t)))
        MeasureTheory.volume 0 (Real.pi / 2) := by
    intro z₁ z₂
    exact (Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2))
  have hint_outer : ∀ z₁ ∈ S,
      IntervalIntegrable
        (fun t : ℝ => ∑ z₂ ∈ S, (d z₁ * d z₂ / 2) *
          (Real.cos (((z₁ - z₂ : ℤ) : ℝ) * t) + Real.cos (((z₁ + z₂ : ℤ) : ℝ) * t)))
        MeasureTheory.volume 0 (Real.pi / 2) := by
    intro z₁ _
    exact Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2)
  rw [intervalIntegral.integral_finsetSum hint_outer]
  have hterm : ∀ z₁ ∈ S,
      ∫ t in (0 : ℝ)..(Real.pi / 2),
        ∑ z₂ ∈ S, (d z₁ * d z₂ / 2) *
          (Real.cos (((z₁ - z₂ : ℤ) : ℝ) * t) + Real.cos (((z₁ + z₂ : ℤ) : ℝ) * t)) =
      (Real.pi / 2) * (d z₁) ^ 2 := by
    intro z₁ hz₁
    rw [intervalIntegral.integral_finsetSum (fun z₂ _ => hint_inner z₁ z₂)]
    have hpair : ∀ z₂ ∈ S,
        ∫ t in (0 : ℝ)..(Real.pi / 2),
          (d z₁ * d z₂ / 2) *
            (Real.cos (((z₁ - z₂ : ℤ) : ℝ) * t) + Real.cos (((z₁ + z₂ : ℤ) : ℝ) * t)) =
        (d z₁ * d z₂ / 2) *
          ((if z₂ = z₁ then Real.pi / 2 else 0) + (if z₂ = -z₁ then Real.pi / 2 else 0)) := by
      intro z₂ _
      rw [intervalIntegral.integral_const_mul]
      by_cases hd : d z₁ * d z₂ = 0
      · simp [hd]
      · have hd1 : d z₁ ≠ 0 := left_ne_zero_of_mul hd
        have hd2 : d z₂ ≠ 0 := right_ne_zero_of_mul hd
        have hp1 : z₁ % 2 = p % 2 := by
          by_contra hne
          exact hd1 (hpar z₁ hne)
        have hp2 : z₂ % 2 = p % 2 := by
          by_contra hne
          exact hd2 (hpar z₂ hne)
        have heven_sub : ∃ r : ℤ, z₁ - z₂ = 2 * r := ⟨(z₁ - z₂) / 2, by omega⟩
        have heven_add : ∃ r : ℤ, z₁ + z₂ = 2 * r := ⟨(z₁ + z₂) / 2, by omega⟩
        rcases heven_sub with ⟨r₁, hr₁⟩
        rcases heven_add with ⟨r₂, hr₂⟩
        have hi_add : ∫ t in (0 : ℝ)..(Real.pi / 2),
              (Real.cos (((z₁ - z₂ : ℤ) : ℝ) * t) + Real.cos (((z₁ + z₂ : ℤ) : ℝ) * t)) =
            (∫ t in (0 : ℝ)..(Real.pi / 2), Real.cos (((z₁ - z₂ : ℤ) : ℝ) * t)) +
              ∫ t in (0 : ℝ)..(Real.pi / 2), Real.cos (((z₁ + z₂ : ℤ) : ℝ) * t) :=
          intervalIntegral.integral_add
            (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _)
        rw [hi_add]
        have hi1 : ∫ t in (0 : ℝ)..(Real.pi / 2), Real.cos (((z₁ - z₂ : ℤ) : ℝ) * t) =
            if z₂ = z₁ then Real.pi / 2 else 0 := by
          have : ∀ t : ℝ, Real.cos (((z₁ - z₂ : ℤ) : ℝ) * t) = Real.cos (2 * (r₁ : ℝ) * t) := by
            intro t; rw [hr₁]; push_cast; ring_nf
          simp_rw [this]
          rw [integral_cos_two_mul r₁]
          have hiff : r₁ = 0 ↔ z₂ = z₁ := by omega
          simp [hiff]
        have hi2 : ∫ t in (0 : ℝ)..(Real.pi / 2), Real.cos (((z₁ + z₂ : ℤ) : ℝ) * t) =
            if z₂ = -z₁ then Real.pi / 2 else 0 := by
          have : ∀ t : ℝ, Real.cos (((z₁ + z₂ : ℤ) : ℝ) * t) = Real.cos (2 * (r₂ : ℝ) * t) := by
            intro t; rw [hr₂]; push_cast; ring_nf
          simp_rw [this]
          rw [integral_cos_two_mul r₂]
          have hiff : r₂ = 0 ↔ z₂ = -z₁ := by omega
          simp [hiff]
        rw [hi1, hi2]
    rw [Finset.sum_congr rfl hpair]
    have hneg_mem : -z₁ ∈ S := by
      simp only [S, Finset.mem_Icc] at hz₁ ⊢
      omega
    have hsplit :
        ∑ z₂ ∈ S, (d z₁ * d z₂ / 2) *
          ((if z₂ = z₁ then Real.pi / 2 else 0) + (if z₂ = -z₁ then Real.pi / 2 else 0)) =
        (∑ z₂ ∈ S, if z₂ = z₁ then (d z₁ * d z₂ / 2) * (Real.pi / 2) else 0) +
          ∑ z₂ ∈ S, if z₂ = -z₁ then (d z₁ * d z₂ / 2) * (Real.pi / 2) else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z₂ _
      split_ifs <;> ring
    rw [hsplit, Finset.sum_ite_eq' S z₁, Finset.sum_ite_eq' S (-z₁),
      if_pos hz₁, if_pos hneg_mem, hsym z₁]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, htsum_sq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

private lemma parseval_coin_die (n m k : ℕ) (hk : 1 ≤ k) (hpar : n % 2 = m % 2) :
    ∑' z : ℤ, (coinPMF n z - diePMF m k z) ^ 2 =
      (2 / Real.pi) *
        ∫ t in (0 : ℝ)..(Real.pi / 2), ((Real.cos t) ^ n - (dieChar k t) ^ m) ^ 2 := by
  let B : ℤ := max (n : ℤ) ((m : ℤ) * (2 * (k : ℤ) - 1))
  have hB : 0 ≤ B := le_trans (Nat.cast_nonneg n) (le_max_left _ _)
  have hsupp : ∀ z : ℤ, B < |z| → coinPMF n z - diePMF m k z = 0 := by
    intro z hz
    have h1 : (n : ℤ) < |z| := lt_of_le_of_lt (le_max_left _ _) hz
    have h2 : (m : ℤ) * (2 * (k : ℤ) - 1) < |z| := lt_of_le_of_lt (le_max_right _ _) hz
    rw [coinPMF_support n z h1, diePMF_support m k hk z h2, sub_self]
  have hsym : ∀ z : ℤ, coinPMF n (-z) - diePMF m k (-z) = coinPMF n z - diePMF m k z := by
    intro z; rw [coinPMF_neg, diePMF_neg]
  have hpar' : ∀ z : ℤ, z % 2 ≠ (m : ℤ) % 2 → coinPMF n z - diePMF m k z = 0 := by
    intro z hz
    have hzn : z % 2 ≠ (n : ℤ) % 2 := by omega
    rw [coinPMF_parity n z hzn, diePMF_parity m k z hz, sub_self]
  rw [discrete_parseval B hB hsupp hsym (m : ℤ) hpar']
  congr 2
  ext t
  have hsub :
      ∑' z : ℤ, (coinPMF n z - diePMF m k z) * Real.cos ((z : ℝ) * t) =
        (Real.cos t) ^ n - (dieChar k t) ^ m := by
    have hc : Summable (fun z : ℤ => coinPMF n z * Real.cos ((z : ℝ) * t)) :=
      summable_of_abs_bound n (fun z hz => by rw [coinPMF_support n z hz, zero_mul])
    have hd : Summable (fun z : ℤ => diePMF m k z * Real.cos ((z : ℝ) * t)) :=
      summable_of_abs_bound ((m : ℤ) * (2 * (k : ℤ) - 1))
        (fun z hz => by rw [diePMF_support m k hk z hz, zero_mul])
    calc
      ∑' z : ℤ, (coinPMF n z - diePMF m k z) * Real.cos ((z : ℝ) * t)
          = ∑' z : ℤ, (coinPMF n z * Real.cos ((z : ℝ) * t) -
              diePMF m k z * Real.cos ((z : ℝ) * t)) := by
              congr 1; ext z; ring
      _ = (∑' z : ℤ, coinPMF n z * Real.cos ((z : ℝ) * t)) -
            ∑' z : ℤ, diePMF m k z * Real.cos ((z : ℝ) * t) := hc.tsum_sub hd
      _ = (Real.cos t) ^ n - (dieChar k t) ^ m := by
            rw [coinPMF_char n t, diePMF_char m k hk t]
  rw [hsub]

/-! ### Section 3: Elementary calculus, trigonometric, and integral inequalities -/

private lemma hasDerivAt_eq {f : ℝ → ℝ} {a b x : ℝ} (h : HasDerivAt f a x) (hab : a = b) :
    HasDerivAt f b x :=
  hab ▸ h

private lemma nonneg_of_deriv_nonneg_from_zero {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hnonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x) :
    ∀ x : ℝ, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hderiv y).continuousAt.continuousWithinAt)
      (fun y _ => (hderiv y).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    rw [interior_Ici] at hy
    rw [(hderiv y).deriv]
    exact hnonneg y (le_of_lt hy)
  have := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  linarith

private lemma sin_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have h := nonneg_of_deriv_nonneg_from_zero
    (f := fun y => y - Real.sin y) (f' := fun y => 1 - Real.cos y)
    (by simp)
    (fun y => (hasDerivAt_id y).sub (Real.hasDerivAt_sin y))
    (fun y _ => by linarith [Real.cos_le_one y]) x hx
  linarith

private lemma one_sub_sq_div_two_le_cos (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hpos : ∀ y : ℝ, 0 ≤ y → 1 - y ^ 2 / 2 ≤ Real.cos y := by
    intro y hy
    have h := nonneg_of_deriv_nonneg_from_zero
      (f := fun t => Real.cos t - (1 - t ^ 2 / 2))
      (f' := fun t => t - Real.sin t)
      (by simp)
      (fun t => by
        have h1 := Real.hasDerivAt_cos t
        have h2 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2) (-t) t :=
          hasDerivAt_eq ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2))
            (by ring)
        exact hasDerivAt_eq (h1.sub h2) (by ring))
      (fun t ht => by linarith [sin_le_self_of_nonneg ht]) y hy
    linarith
  rcases le_total 0 x with hx | hx
  · exact hpos x hx
  · have h := hpos (-x) (neg_nonneg.mpr hx)
    rw [Real.cos_neg] at h
    linarith [show (-x) ^ 2 = x ^ 2 by ring]

private lemma sub_cube_div_six_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  have h := nonneg_of_deriv_nonneg_from_zero
    (f := fun t => Real.sin t - (t - t ^ 3 / 6))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2))
    (by simp)
    (fun t => by
      have h1 := Real.hasDerivAt_sin t
      have h2 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6) (1 - t ^ 2 / 2) t :=
        hasDerivAt_eq ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)) (by ring)
      exact h1.sub h2)
    (fun t _ => by linarith [one_sub_sq_div_two_le_cos t]) x hx
  linarith

private lemma cos_le_one_sub_sq_add_fourth (x : ℝ) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hpos : ∀ y : ℝ, 0 ≤ y → Real.cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 := by
    intro y hy
    have h := nonneg_of_deriv_nonneg_from_zero
      (f := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t)
      (f' := fun t => Real.sin t - (t - t ^ 3 / 6))
      (by simp)
      (fun t => by
        have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 24) (-t + t ^ 3 / 6) t :=
          hasDerivAt_eq
            (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
              ((hasDerivAt_pow 4 t).div_const 24))
            (by ring)
        exact hasDerivAt_eq (h1.sub (Real.hasDerivAt_cos t)) (by ring))
      (fun t ht => by linarith [sub_cube_div_six_le_sin ht]) y hy
    linarith
  rcases le_total 0 x with hx | hx
  · exact hpos x hx
  · have h := hpos (-x) (neg_nonneg.mpr hx)
    rw [Real.cos_neg] at h
    linarith [show (-x) ^ 2 = x ^ 2 by ring, show (-x) ^ 4 = x ^ 4 by ring]

private lemma sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_deriv_nonneg_from_zero
    (f := fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t)
    (f' := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t)
    (by simp)
    (fun t => by
      have h1 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6 + s ^ 5 / 120)
          (1 - t ^ 2 / 2 + t ^ 4 / 24) t :=
        hasDerivAt_eq
          (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
            ((hasDerivAt_pow 5 t).div_const 120))
          (by ring)
      exact h1.sub (Real.hasDerivAt_sin t))
    (fun t _ => by linarith [cos_le_one_sub_sq_add_fourth t]) x hx
  linarith

private lemma mul_cos_le_sin_on_Icc_pi {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi) :
    x * Real.cos x ≤ Real.sin x := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Real.sin s - s * Real.cos s)
      (t * Real.sin t) t := by
    intro t
    have h1 := Real.hasDerivAt_sin t
    have h2 := (hasDerivAt_id t).mul (Real.hasDerivAt_cos t)
    exact hasDerivAt_eq (h1.sub h2) (by simp only [id_eq]; ring)
  have hmono : MonotoneOn (fun s : ℝ => Real.sin s - s * Real.cos s) (Set.Icc 0 Real.pi) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi)
      (fun y _ => (hderiv y).continuousAt.continuousWithinAt)
      (fun y _ => (hderiv y).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    rw [interior_Icc] at hy
    rw [(hderiv y).deriv]
    exact mul_nonneg (le_of_lt hy.1) (Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hy.1) (le_of_lt hy.2))
  have h0 : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, le_of_lt Real.pi_pos⟩
  have hle := hmono h0 ⟨hx0, hxpi⟩ hx0
  simp at hle
  linarith

private lemma cos_le_exp_neg_sq_div_two {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi / 2) :
    Real.cos x ≤ Real.exp (-(x ^ 2 / 2)) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Real.exp (s ^ 2 / 2) * Real.cos s)
      (Real.exp (t ^ 2 / 2) * (t * Real.cos t - Real.sin t)) t := by
    intro t
    have hp : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t :=
      hasDerivAt_eq ((hasDerivAt_pow 2 t).div_const 2) (by ring)
    exact hasDerivAt_eq (hp.exp.mul (Real.hasDerivAt_cos t)) (by ring)
  have hanti : AntitoneOn (fun s : ℝ => Real.exp (s ^ 2 / 2) * Real.cos s)
      (Set.Icc 0 (Real.pi / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2))
      (fun y _ => (hderiv y).continuousAt.continuousWithinAt)
      (fun y _ => (hderiv y).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    rw [interior_Icc] at hy
    rw [(hderiv y).deriv]
    have hle := mul_cos_le_sin_on_Icc_pi (le_of_lt hy.1) (by linarith [hy.2, Real.pi_pos])
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have h0 : (0 : ℝ) ∈ Set.Icc 0 (Real.pi / 2) := ⟨le_rfl, by linarith [Real.pi_pos]⟩
  have hle := hanti h0 ⟨hx0, hxpi⟩ hx0
  dsimp only at hle
  have h0val : Real.exp ((0 : ℝ) ^ 2 / 2) * Real.cos 0 = 1 := by norm_num
  rw [h0val] at hle
  have hmul : Real.exp (-(x ^ 2 / 2)) * (Real.exp (x ^ 2 / 2) * Real.cos x) ≤
      Real.exp (-(x ^ 2 / 2)) * 1 :=
    mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_one] at hmul
  exact hmul

private lemma sin_div_le_sin_one {u : ℝ} (hu1 : 1 ≤ u) (hupi : u ≤ Real.pi) :
    Real.sin u / u ≤ 101 / 120 := by
  have hderiv : ∀ t ∈ Set.Icc (1 : ℝ) Real.pi,
      HasDerivAt (fun s : ℝ => Real.sin s / s) ((t * Real.cos t - Real.sin t) / t ^ 2) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact hasDerivAt_eq ((Real.hasDerivAt_sin t).div (hasDerivAt_id t) ht0) (by ring)
  have hanti : AntitoneOn (fun s : ℝ => Real.sin s / s) (Set.Icc 1 Real.pi) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 1 Real.pi)
      (fun y hy => (hderiv y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hderiv y (interior_subset hy)).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    rw [interior_Icc] at hy
    rw [(hderiv y ⟨le_of_lt hy.1, le_of_lt hy.2⟩).deriv]
    have hle := mul_cos_le_sin_on_Icc_pi (by linarith [hy.1]) (le_of_lt hy.2)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg y)
  have h1mem : (1 : ℝ) ∈ Set.Icc 1 Real.pi := ⟨le_rfl, by linarith [Real.pi_gt_three]⟩
  have hle := hanti h1mem ⟨hu1, hupi⟩ hu1
  have hsin1 : Real.sin 1 ≤ 101 / 120 := by
    have := sin_le_taylor5 (x := 1) (by norm_num)
    norm_num at this
    exact this
  simp only [div_one] at hle
  linarith

private lemma one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  linarith [Real.add_one_le_exp (-x)]

private lemma exp_neg_le_quad {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h := nonneg_of_deriv_nonneg_from_zero
    (f := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t))
    (f' := fun t => -1 + t + Real.exp (-t))
    (by simp)
    (fun t => by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2) (-1 + t) t :=
        hasDerivAt_eq
          (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
            ((hasDerivAt_pow 2 t).div_const 2))
          (by ring)
      have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).neg.exp
      exact hasDerivAt_eq (h1.sub h2) (by ring))
    (fun t _ => by linarith [one_sub_le_exp_neg t]) x hx
  linarith

private lemma abs_exp_neg_sub_exp_neg_le {x y : ℝ} :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| * Real.exp (-min x y) := by
  have haux : ∀ a b : ℝ, a ≤ b → Real.exp (-a) - Real.exp (-b) ≤ (b - a) * Real.exp (-a) := by
    intro a b hab
    have h1 : 1 - (b - a) ≤ Real.exp (-(b - a)) := one_sub_le_exp_neg (b - a)
    have h2 : Real.exp (-a) * (1 - (b - a)) ≤ Real.exp (-a) * Real.exp (-(b - a)) :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    rw [← Real.exp_add] at h2
    have heq : -a + -(b - a) = -b := by ring
    rw [heq] at h2
    linarith
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))),
      abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
    exact haux x y hxy
  · rw [min_eq_right hyx, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact haux y x hyx

private lemma abs_pow_sub_pow_le (n : ℕ) {a b M : ℝ} (hM : 0 ≤ M)
    (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |a ^ n - b ^ n| ≤ (n : ℝ) * M ^ (n - 1) * |a - b| := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    cases n with
    | zero =>
      simp
    | succ n =>
      have hdecomp : a ^ (n + 2) - b ^ (n + 2) =
          a ^ (n + 1) * (a - b) + (a ^ (n + 1) - b ^ (n + 1)) * b := by ring
      rw [hdecomp]
      have h1 : |a ^ (n + 1)| ≤ M ^ (n + 1) := by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg a) ha (n + 1)
      have h2 : |a ^ (n + 1) * (a - b)| ≤ M ^ (n + 1) * |a - b| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      have h3 : |(a ^ (n + 1) - b ^ (n + 1)) * b| ≤
          ((n + 1 : ℕ) : ℝ) * M ^ (n + 1) * |a - b| := by
        rw [abs_mul]
        calc
          |a ^ (n + 1) - b ^ (n + 1)| * |b|
              ≤ (((n + 1 : ℕ) : ℝ) * M ^ n * |a - b|) * M := by
                  exact mul_le_mul ih hb (abs_nonneg b) (by positivity)
          _ = ((n + 1 : ℕ) : ℝ) * M ^ (n + 1) * |a - b| := by
                  rw [pow_succ]; ring
      calc
        |a ^ (n + 1) * (a - b) + (a ^ (n + 1) - b ^ (n + 1)) * b|
            ≤ |a ^ (n + 1) * (a - b)| + |(a ^ (n + 1) - b ^ (n + 1)) * b| := abs_add_le _ _
        _ ≤ M ^ (n + 1) * |a - b| + ((n + 1 : ℕ) : ℝ) * M ^ (n + 1) * |a - b| :=
            add_le_add h2 h3
        _ = ((n + 2 : ℕ) : ℝ) * M ^ (n + 1) * |a - b| := by push_cast; ring

private lemma pow_mul_exp_neg_le_factorial {u : ℝ} (hu : 0 ≤ u) (r : ℕ) :
    u ^ r * Real.exp (-u) ≤ (r.factorial : ℝ) := by
  have h1 := Real.pow_div_factorial_le_exp u hu r
  have hfac : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have h2 : u ^ r ≤ (r.factorial : ℝ) * Real.exp u := by
    rwa [div_le_iff₀ hfac, mul_comm] at h1
  calc
    u ^ r * Real.exp (-u) ≤ ((r.factorial : ℝ) * Real.exp u) * Real.exp (-u) :=
      mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = (r.factorial : ℝ) * (Real.exp u * Real.exp (-u)) := by ring
    _ = (r.factorial : ℝ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma integral_pow_mul_exp_neg_sq_le {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (r : ℕ) :
    ∫ t in (0 : ℝ)..b, t ^ (2 * r) * Real.exp (-(a * t ^ 2)) ≤
      (((r.factorial : ℝ) + ((r + 1).factorial : ℝ)) * Real.pi / 2) /
        (a ^ r * Real.sqrt a) := by
  have hpoint : ∀ t : ℝ,
      t ^ (2 * r) * Real.exp (-(a * t ^ 2)) ≤
        (((r.factorial : ℝ) + ((r + 1).factorial : ℝ)) / a ^ r) * (1 / (1 + a * t ^ 2)) := by
    intro t
    set u : ℝ := a * t ^ 2
    have hu : 0 ≤ u := mul_nonneg ha.le (sq_nonneg t)
    have hden : 0 < 1 + u := by linarith
    have har : 0 < a ^ r := pow_pos ha r
    have h1 := pow_mul_exp_neg_le_factorial hu r
    have h2 := pow_mul_exp_neg_le_factorial hu (r + 1)
    have hsum : (1 + u) * (u ^ r * Real.exp (-u)) ≤
        (r.factorial : ℝ) + ((r + 1).factorial : ℝ) := by
      have : (1 + u) * (u ^ r * Real.exp (-u)) =
          u ^ r * Real.exp (-u) + u ^ (r + 1) * Real.exp (-u) := by
        rw [pow_succ]; ring
      rw [this]
      exact add_le_add h1 h2
    have hdiv : u ^ r * Real.exp (-u) ≤
        ((r.factorial : ℝ) + ((r + 1).factorial : ℝ)) / (1 + u) :=
      (le_div_iff₀' hden).mpr hsum
    have hpow : u ^ r = a ^ r * t ^ (2 * r) := by
      simp only [u, mul_pow, pow_mul]
    rw [hpow, mul_assoc] at hdiv
    have hdiv2 : t ^ (2 * r) * Real.exp (-u) ≤
        (((r.factorial : ℝ) + ((r + 1).factorial : ℝ)) / (1 + u)) / a ^ r :=
      (le_div_iff₀' har).mpr hdiv
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv2
  have hint1 : IntervalIntegrable (fun t : ℝ => t ^ (2 * r) * Real.exp (-(a * t ^ 2)))
      MeasureTheory.volume 0 b :=
    (Continuous.intervalIntegrable (by fun_prop) 0 b)
  have hcont2 : Continuous (fun t : ℝ => (1 : ℝ) / (1 + a * t ^ 2)) := by
    refine continuous_const.div (continuous_const.add (continuous_const.mul (continuous_pow 2))) ?_
    intro t
    have : 0 ≤ a * t ^ 2 := mul_nonneg ha.le (sq_nonneg t)
    linarith
  have hint2 : IntervalIntegrable
      (fun t : ℝ => (((r.factorial : ℝ) + ((r + 1).factorial : ℝ)) / a ^ r) *
        (1 / (1 + a * t ^ 2))) MeasureTheory.volume 0 b :=
    (hcont2.intervalIntegrable 0 b).const_mul _
  have hle_int := intervalIntegral.integral_mono_on hb hint1 hint2 (fun t _ => hpoint t)
  rw [intervalIntegral.integral_const_mul] at hle_int
  have hsq : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hatan_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) b,
      HasDerivAt (fun x : ℝ => Real.arctan (Real.sqrt a * x) / Real.sqrt a)
        (1 / (1 + a * t ^ 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => Real.sqrt a * x) (Real.sqrt a) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.sqrt a)
    have h2 := (Real.hasDerivAt_arctan (Real.sqrt a * t)).comp t h1
    have h3 := h2.div_const (Real.sqrt a)
    have hsq2 : (Real.sqrt a * t) ^ 2 = a * t ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ha.le]
    have hsq_ne : Real.sqrt a ≠ 0 := hsq.ne'
    exact hasDerivAt_eq h3 (by rw [hsq2]; field_simp [hsq_ne])
  have hint_atan : ∫ t in (0 : ℝ)..b, (1 : ℝ) / (1 + a * t ^ 2) =
      Real.arctan (Real.sqrt a * b) / Real.sqrt a := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hatan_deriv (hcont2.intervalIntegrable 0 b)]
    simp
  rw [hint_atan] at hle_int
  have harctan : Real.arctan (Real.sqrt a * b) / Real.sqrt a ≤ (Real.pi / 2) / Real.sqrt a :=
    div_le_div_of_nonneg_right (Real.arctan_lt_pi_div_two _).le hsq.le
  have hcoef : 0 ≤ ((r.factorial : ℝ) + ((r + 1).factorial : ℝ)) / a ^ r := by positivity
  calc
    ∫ t in (0 : ℝ)..b, t ^ (2 * r) * Real.exp (-(a * t ^ 2))
        ≤ (((r.factorial : ℝ) + ((r + 1).factorial : ℝ)) / a ^ r) *
            ((Real.pi / 2) / Real.sqrt a) :=
          le_trans hle_int (mul_le_mul_of_nonneg_left harctan hcoef)
    _ = (((r.factorial : ℝ) + ((r + 1).factorial : ℝ)) * Real.pi / 2) /
          (a ^ r * Real.sqrt a) := by ring

private lemma geom_pow_le_div_cube {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {m : ℕ} (hm : 1 ≤ m) :
    q ^ m ≤ 6 / ((1 - q) ^ 3 * (m : ℝ) ^ 3) := by
  have h1q : 0 < 1 - q := by linarith
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqexp : q ≤ Real.exp (-(1 - q)) := by
    have := one_sub_le_exp_neg (1 - q)
    linarith
  have hpow : q ^ m ≤ Real.exp (-((m : ℝ) * (1 - q))) := by
    calc
      q ^ m ≤ (Real.exp (-(1 - q))) ^ m := pow_le_pow_left₀ hq0 hqexp m
      _ = Real.exp ((m : ℝ) * -(1 - q)) := (Real.exp_nat_mul _ m).symm
      _ = Real.exp (-((m : ℝ) * (1 - q))) := by ring_nf
  have h3 := pow_mul_exp_neg_le_factorial (u := (m : ℝ) * (1 - q)) (by positivity) 3
  norm_num [Nat.factorial] at h3
  have hden : 0 < (1 - q) ^ 3 * (m : ℝ) ^ 3 := by positivity
  have h3' : Real.exp (-((m : ℝ) * (1 - q))) ≤ 6 / ((1 - q) ^ 3 * (m : ℝ) ^ 3) := by
    rw [le_div_iff₀ hden]
    have hmul : (1 - q) ^ 3 * (m : ℝ) ^ 3 = ((m : ℝ) * (1 - q)) ^ 3 := by ring
    rw [hmul, mul_comm]
    exact h3
  exact le_trans hpow h3'

private lemma integral_inv_pow_even_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {m : ℕ} (hm : 2 ≤ m) :
    ∫ t in a..b, (t ^ (2 * m))⁻¹ ≤ ((2 * (m : ℝ) - 1) * a ^ (2 * m - 1))⁻¹ := by
  set p : ℕ := 2 * m - 1
  have hp_pos : 1 ≤ p := by omega
  have hp_eq : p + 1 = 2 * m := by omega
  have hp_real : (p : ℝ) = 2 * (m : ℝ) - 1 := by
    have : (p : ℝ) + 1 = 2 * (m : ℝ) := by exact_mod_cast hp_eq
    linarith
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => -(((p : ℝ) * x ^ p)⁻¹)) ((t ^ (2 * m))⁻¹) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    have ht_ne : t ≠ 0 := ht_pos.ne'
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : HasDerivAt (fun x : ℝ => (p : ℝ) * x ^ p) ((p : ℝ) * ((p : ℝ) * t ^ (p - 1))) t :=
      (hasDerivAt_pow p t).const_mul (p : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => ((p : ℝ) * x ^ p)⁻¹)
        (-((p : ℝ) * ((p : ℝ) * t ^ (p - 1))) / ((p : ℝ) * t ^ p) ^ 2) t :=
      h1.inv (mul_ne_zero hp_ne (pow_ne_zero p ht_ne))
    have h3 : HasDerivAt (fun x : ℝ => -(((p : ℝ) * x ^ p)⁻¹))
        (-(-((p : ℝ) * ((p : ℝ) * t ^ (p - 1))) / ((p : ℝ) * t ^ p) ^ 2)) t := h2.neg
    refine hasDerivAt_eq h3 ?_
    have hpow1 : t ^ (2 * m) = t ^ (p - 1) * t ^ 2 := by
      have h2m : 2 * m = (p - 1) + 2 := by omega
      rw [h2m, pow_add]
    have hpow2 : t ^ p = t ^ (p - 1) * t := by
      have hp1 : p = (p - 1) + 1 := by omega
      conv_lhs => rw [hp1]
      rw [pow_succ]
    rw [hpow1, hpow2]
    field_simp [hp_ne, ht_ne]
  have hcont : ContinuousOn (fun t : ℝ => (t ^ (2 * m))⁻¹) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine ContinuousOn.inv₀ (continuous_pow (2 * m)).continuousOn ?_
    intro t ht
    exact pow_ne_zero _ (lt_of_lt_of_le ha ht.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable)]
  have hb_nonneg : 0 ≤ (((p : ℝ) * b ^ p)⁻¹) := by
    have hb_pos : 0 < b := lt_of_lt_of_le ha hab
    positivity
  rw [hp_real] at hb_nonneg ⊢
  linarith

/-! ### Section 4: `L^2` bound on `[0, π / 2]` for `m ≥ 2`, `k ≥ 2` -/

private lemma dieChar_bounds_small {k : ℕ} (hk : 2 ≤ k) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / (2 * (k : ℝ))) :
    let V : ℝ := (4 * (k : ℝ) ^ 2 - 1) / 3
    0 ≤ dieChar k t ∧
      dieChar k t ≤ Real.exp (-(V * t ^ 2 / 4)) ∧
      |dieChar k t - Real.exp (-(V * t ^ 2 / 2))| ≤ (2 / 3) * V ^ 2 * t ^ 4 := by
  intro V
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hV_ge_k2 : (k : ℝ) ^ 2 ≤ V := by
    dsimp [V]
    nlinarith
  have hV_le : V ≤ (4 / 3) * (k : ℝ) ^ 2 := by
    dsimp [V]
    linarith
  have hV_pos : 0 < V := by nlinarith
  have hVt2 : V * t ^ 2 ≤ 1 / 3 := by
    have ht2 : t ^ 2 ≤ 1 / (4 * (k : ℝ) ^ 2) := by
      have hsq : t ^ 2 ≤ (1 / (2 * (k : ℝ))) ^ 2 := sq_le_sq' (by linarith) ht1
      convert hsq using 1
      ring
    calc
      V * t ^ 2 ≤ ((4 / 3) * (k : ℝ) ^ 2) * (1 / (4 * (k : ℝ) ^ 2)) :=
        mul_le_mul hV_le ht2 (sq_nonneg t) (by positivity)
      _ = 1 / 3 := by field_simp [hk_pos.ne']
  have hlower : 1 - V * t ^ 2 / 2 ≤ dieChar k t := by
    unfold dieChar
    have hsum_le : ∑ j : Fin (2 * k), (1 - (((dieStep k j : ℤ) : ℝ) * t) ^ 2 / 2) ≤
        ∑ j : Fin (2 * k), Real.cos (((dieStep k j : ℤ) : ℝ) * t) :=
      Finset.sum_le_sum (fun j _ => one_sub_sq_div_two_le_cos _)
    have hcalc : (1 / (2 * (k : ℝ))) *
        ∑ j : Fin (2 * k), (1 - (((dieStep k j : ℤ) : ℝ) * t) ^ 2 / 2) =
        1 - V * t ^ 2 / 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      have hsq : ∑ j : Fin (2 * k), (((dieStep k j : ℤ) : ℝ) * t) ^ 2 / 2 =
          (∑ j : Fin (2 * k), ((dieStep k j : ℤ) : ℝ) ^ 2) * (t ^ 2 / 2) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hsq, sum_dieStep_sq k]
      push_cast
      dsimp [V]
      field_simp [hk_pos.ne']
    rw [← hcalc]
    exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
  have hupper : dieChar k t ≤ 1 - V * t ^ 2 / 2 + (2 / 3) * V ^ 2 * t ^ 4 := by
    unfold dieChar
    have hsum_le : ∑ j : Fin (2 * k), Real.cos (((dieStep k j : ℤ) : ℝ) * t) ≤
        ∑ j : Fin (2 * k),
          (1 - (((dieStep k j : ℤ) : ℝ) * t) ^ 2 / 2 +
            (((dieStep k j : ℤ) : ℝ) * t) ^ 4 / 24) :=
      Finset.sum_le_sum (fun j _ => cos_le_one_sub_sq_add_fourth _)
    have hstep4 : ∀ j : Fin (2 * k),
        (((dieStep k j : ℤ) : ℝ) * t) ^ 4 / 24 ≤ (2 / 3) * V ^ 2 * t ^ 4 := by
      intro j
      have habs : |((dieStep k j : ℤ) : ℝ)| ≤ 2 * (k : ℝ) := by
        have h1 : |dieStep k j| ≤ 2 * (k : ℤ) := by linarith [dieStep_abs_le k j]
        exact_mod_cast h1
      have h4 : ((dieStep k j : ℤ) : ℝ) ^ 4 ≤ 16 * V ^ 2 := by
        have hsq : ((dieStep k j : ℤ) : ℝ) ^ 2 ≤ 4 * V := by
          have : ((dieStep k j : ℤ) : ℝ) ^ 2 ≤ (2 * (k : ℝ)) ^ 2 := by
            rw [← sq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg ((dieStep k j : ℤ) : ℝ)]) habs
          nlinarith
        nlinarith [sq_nonneg (((dieStep k j : ℤ) : ℝ) ^ 2)]
      calc
        (((dieStep k j : ℤ) : ℝ) * t) ^ 4 / 24
            = ((dieStep k j : ℤ) : ℝ) ^ 4 * (t ^ 4 / 24) := by ring
        _ ≤ (16 * V ^ 2) * (t ^ 4 / 24) := mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = (2 / 3) * V ^ 2 * t ^ 4 := by ring
    have hsum_le2 :
        ∑ j : Fin (2 * k),
          (1 - (((dieStep k j : ℤ) : ℝ) * t) ^ 2 / 2 +
            (((dieStep k j : ℤ) : ℝ) * t) ^ 4 / 24) ≤
        ∑ j : Fin (2 * k),
          (1 - (((dieStep k j : ℤ) : ℝ) * t) ^ 2 / 2 + (2 / 3) * V ^ 2 * t ^ 4) :=
      Finset.sum_le_sum (fun j _ => by linarith [hstep4 j])
    have hcalc : (1 / (2 * (k : ℝ))) *
        ∑ j : Fin (2 * k),
          (1 - (((dieStep k j : ℤ) : ℝ) * t) ^ 2 / 2 + (2 / 3) * V ^ 2 * t ^ 4) =
        1 - V * t ^ 2 / 2 + (2 / 3) * V ^ 2 * t ^ 4 := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, mul_one]
      have hsq : ∑ j : Fin (2 * k), (((dieStep k j : ℤ) : ℝ) * t) ^ 2 / 2 =
          (∑ j : Fin (2 * k), ((dieStep k j : ℤ) : ℝ) ^ 2) * (t ^ 2 / 2) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hsq, sum_dieStep_sq k]
      push_cast
      dsimp [V]
      field_simp [hk_pos.ne']
    rw [← hcalc]
    exact mul_le_mul_of_nonneg_left (le_trans hsum_le hsum_le2) (by positivity)
  have hexp_lo : 1 - V * t ^ 2 / 2 ≤ Real.exp (-(V * t ^ 2 / 2)) :=
    one_sub_le_exp_neg (V * t ^ 2 / 2)
  have hexp_hi : Real.exp (-(V * t ^ 2 / 2)) ≤ 1 - V * t ^ 2 / 2 + (2 / 3) * V ^ 2 * t ^ 4 := by
    have hq := exp_neg_le_quad (x := V * t ^ 2 / 2) (by positivity)
    nlinarith [sq_nonneg (V * t ^ 2)]
  refine ⟨by linarith, ?_, ?_⟩
  · have hq : 1 - V * t ^ 2 / 2 + (2 / 3) * V ^ 2 * t ^ 4 ≤ 1 - V * t ^ 2 / 4 := by
      have hVt2_nn : 0 ≤ V * t ^ 2 := mul_nonneg hV_pos.le (sq_nonneg t)
      have hsq_eq : V ^ 2 * t ^ 4 = (V * t ^ 2) * (V * t ^ 2) := by ring
      nlinarith
    exact le_trans hupper (le_trans hq (one_sub_le_exp_neg (V * t ^ 2 / 4)))
  · rw [abs_le]
    constructor <;> linarith

private lemma sq_sum_three_le (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

private lemma pointwise_I1_A {n : ℕ} {τ2 t : ℝ} (hn5 : 5 ≤ n) (hn_lo : τ2 / 2 ≤ (n : ℝ))
    (ht0 : 0 ≤ t) (ht_pi : t ≤ Real.pi / 2) :
    ((Real.cos t) ^ n - Real.exp (-((n : ℝ) * t ^ 2 / 2))) ^ 2 ≤
      ((n : ℝ) ^ 2 / 64) * (t ^ 8 * Real.exp (-((τ2 / 4) * t ^ 2))) := by
  have hcos0 : 0 ≤ Real.cos t :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], ht_pi⟩
  have hcos_exp : Real.cos t ≤ Real.exp (-(t ^ 2 / 2)) :=
    cos_le_exp_neg_sq_div_two ht0 ht_pi
  have hdiff : |Real.cos t - Real.exp (-(t ^ 2 / 2))| ≤ t ^ 4 / 8 := by
    have hc1 := one_sub_sq_div_two_le_cos t
    have hc2 := cos_le_one_sub_sq_add_fourth t
    have he1 := one_sub_le_exp_neg (t ^ 2 / 2)
    have he2 := exp_neg_le_quad (x := t ^ 2 / 2) (by positivity)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (t ^ 2)]
  have hpow := abs_pow_sub_pow_le n (Real.exp_pos (-(t ^ 2 / 2))).le
    (by rw [abs_of_nonneg hcos0]; exact hcos_exp)
    (by rw [abs_of_nonneg (Real.exp_pos _).le])
  have hexp_n : (Real.exp (-(t ^ 2 / 2))) ^ n = Real.exp (-((n : ℝ) * t ^ 2 / 2)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp_nm1 : (Real.exp (-(t ^ 2 / 2))) ^ (n - 1) ≤ Real.exp (-(τ2 * t ^ 2 / 8)) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hnm1 : τ2 / 4 ≤ ((n - 1 : ℕ) : ℝ) := by
      have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hn_real : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
      linarith
    nlinarith [sq_nonneg t]
  have hA : |(Real.cos t) ^ n - Real.exp (-((n : ℝ) * t ^ 2 / 2))| ≤
      (n : ℝ) * (t ^ 4 / 8) * Real.exp (-(τ2 * t ^ 2 / 8)) := by
    calc
      |(Real.cos t) ^ n - Real.exp (-((n : ℝ) * t ^ 2 / 2))|
          = |(Real.cos t) ^ n - (Real.exp (-(t ^ 2 / 2))) ^ n| := by rw [hexp_n]
      _ ≤ (n : ℝ) * (Real.exp (-(t ^ 2 / 2))) ^ (n - 1) * |Real.cos t - Real.exp (-(t ^ 2 / 2))| := hpow
      _ ≤ (n : ℝ) * Real.exp (-(τ2 * t ^ 2 / 8)) * (t ^ 4 / 8) := by
            have h1 := mul_le_mul_of_nonneg_left hexp_nm1 (Nat.cast_nonneg n)
            exact mul_le_mul h1 hdiff (abs_nonneg _) (by positivity)
      _ = (n : ℝ) * (t ^ 4 / 8) * Real.exp (-(τ2 * t ^ 2 / 8)) := by ring
  have hsq : ((Real.cos t) ^ n - Real.exp (-((n : ℝ) * t ^ 2 / 2))) ^ 2 ≤
      ((n : ℝ) * (t ^ 4 / 8) * Real.exp (-(τ2 * t ^ 2 / 8))) ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg ((Real.cos t) ^ n - Real.exp (-((n : ℝ) * t ^ 2 / 2)))]) hA
  have hexp2 : (Real.exp (-(τ2 * t ^ 2 / 8))) ^ 2 = Real.exp (-((τ2 / 4) * t ^ 2)) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  calc
    ((Real.cos t) ^ n - Real.exp (-((n : ℝ) * t ^ 2 / 2))) ^ 2
        ≤ ((n : ℝ) * (t ^ 4 / 8) * Real.exp (-(τ2 * t ^ 2 / 8))) ^ 2 := hsq
    _ = ((n : ℝ) ^ 2 / 64) * (t ^ 8 * (Real.exp (-(τ2 * t ^ 2 / 8))) ^ 2) := by ring
    _ = ((n : ℝ) ^ 2 / 64) * (t ^ 8 * Real.exp (-((τ2 / 4) * t ^ 2))) := by rw [hexp2]

private lemma pointwise_I1_B {n : ℕ} {V τ2 t : ℝ} (hV_pos : 0 < V) (hτ2_pos : 0 < τ2)
    (hn_lo : τ2 / 2 ≤ (n : ℝ)) (hvar : |(n : ℝ) - τ2| ≤ V) :
    (Real.exp (-((n : ℝ) * t ^ 2 / 2)) - Real.exp (-(τ2 * t ^ 2 / 2))) ^ 2 ≤
      (V ^ 2 / 4) * (t ^ 4 * Real.exp (-((τ2 / 2) * t ^ 2))) := by
  have h1 := abs_exp_neg_sub_exp_neg_le (x := (n : ℝ) * t ^ 2 / 2) (y := τ2 * t ^ 2 / 2)
  have hdiff : |(n : ℝ) * t ^ 2 / 2 - τ2 * t ^ 2 / 2| ≤ (V / 2) * t ^ 2 := by
    have : (n : ℝ) * t ^ 2 / 2 - τ2 * t ^ 2 / 2 = ((n : ℝ) - τ2) * (t ^ 2 / 2) := by ring
    rw [this, abs_mul, abs_of_nonneg (by positivity : 0 ≤ t ^ 2 / 2)]
    nlinarith [sq_nonneg t]
  have hmin : τ2 * t ^ 2 / 4 ≤ min ((n : ℝ) * t ^ 2 / 2) (τ2 * t ^ 2 / 2) := by
    rw [le_min_iff]
    constructor <;> nlinarith [sq_nonneg t]
  have hexp : Real.exp (-min ((n : ℝ) * t ^ 2 / 2) (τ2 * t ^ 2 / 2)) ≤
      Real.exp (-(τ2 * t ^ 2 / 4)) := Real.exp_le_exp.mpr (by linarith)
  have hB : |Real.exp (-((n : ℝ) * t ^ 2 / 2)) - Real.exp (-(τ2 * t ^ 2 / 2))| ≤
      (V / 2) * t ^ 2 * Real.exp (-(τ2 * t ^ 2 / 4)) :=
    le_trans h1 (mul_le_mul hdiff hexp (Real.exp_pos _).le (by positivity))
  have hsq : (Real.exp (-((n : ℝ) * t ^ 2 / 2)) - Real.exp (-(τ2 * t ^ 2 / 2))) ^ 2 ≤
      ((V / 2) * t ^ 2 * Real.exp (-(τ2 * t ^ 2 / 4))) ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg (Real.exp (-((n : ℝ) * t ^ 2 / 2)) - Real.exp (-(τ2 * t ^ 2 / 2)))]) hB
  have hexp2 : (Real.exp (-(τ2 * t ^ 2 / 4))) ^ 2 = Real.exp (-((τ2 / 2) * t ^ 2)) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  calc
    (Real.exp (-((n : ℝ) * t ^ 2 / 2)) - Real.exp (-(τ2 * t ^ 2 / 2))) ^ 2
        ≤ ((V / 2) * t ^ 2 * Real.exp (-(τ2 * t ^ 2 / 4))) ^ 2 := hsq
    _ = (V ^ 2 / 4) * (t ^ 4 * (Real.exp (-(τ2 * t ^ 2 / 4))) ^ 2) := by ring
    _ = (V ^ 2 / 4) * (t ^ 4 * Real.exp (-((τ2 / 2) * t ^ 2))) := by rw [hexp2]

private lemma pointwise_I1_C {m k : ℕ} {t : ℝ} (hm : 2 ≤ m) (hk : 2 ≤ k)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / (2 * (k : ℝ))) :
    let V : ℝ := (4 * (k : ℝ) ^ 2 - 1) / 3
    let τ2 : ℝ := (m : ℝ) * V
    (Real.exp (-(τ2 * t ^ 2 / 2)) - (dieChar k t) ^ m) ^ 2 ≤
      ((4 / 9) * (m : ℝ) ^ 2 * V ^ 4) * (t ^ 8 * Real.exp (-((τ2 / 4) * t ^ 2))) := by
  intro V τ2
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hV_pos : 0 < V := by dsimp [V]; nlinarith
  rcases dieChar_bounds_small hk ht0 ht1 with ⟨hd0, hd_exp, hd_diff⟩
  have hexp_le : Real.exp (-(V * t ^ 2 / 2)) ≤ Real.exp (-(V * t ^ 2 / 4)) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])
  have hpow := abs_pow_sub_pow_le m (a := Real.exp (-(V * t ^ 2 / 2))) (b := dieChar k t)
    (M := Real.exp (-(V * t ^ 2 / 4))) (Real.exp_pos _).le
    (by rw [abs_of_nonneg (Real.exp_pos _).le]; exact hexp_le)
    (by rw [abs_of_nonneg hd0]; exact hd_exp)
  have hexp_m : (Real.exp (-(V * t ^ 2 / 2))) ^ m = Real.exp (-(τ2 * t ^ 2 / 2)) := by
    rw [← Real.exp_nat_mul]; dsimp [τ2]; congr 1; ring
  have hexp_mm1 : (Real.exp (-(V * t ^ 2 / 4))) ^ (m - 1) ≤ Real.exp (-(τ2 * t ^ 2 / 8)) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hmm1 : (m : ℝ) / 2 ≤ ((m - 1 : ℕ) : ℝ) := by
      have : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      linarith
    have hVt2_nn : 0 ≤ V * t ^ 2 := mul_nonneg hV_pos.le (sq_nonneg t)
    dsimp [τ2]
    nlinarith
  have hC : |Real.exp (-(τ2 * t ^ 2 / 2)) - (dieChar k t) ^ m| ≤
      (2 / 3) * (m : ℝ) * V ^ 2 * t ^ 4 * Real.exp (-(τ2 * t ^ 2 / 8)) := by
    calc
      |Real.exp (-(τ2 * t ^ 2 / 2)) - (dieChar k t) ^ m|
          = |(Real.exp (-(V * t ^ 2 / 2))) ^ m - (dieChar k t) ^ m| := by rw [hexp_m]
      _ ≤ (m : ℝ) * (Real.exp (-(V * t ^ 2 / 4))) ^ (m - 1) *
            |Real.exp (-(V * t ^ 2 / 2)) - dieChar k t| := hpow
      _ ≤ (m : ℝ) * Real.exp (-(τ2 * t ^ 2 / 8)) * ((2 / 3) * V ^ 2 * t ^ 4) := by
            rw [abs_sub_comm]
            have h1 := mul_le_mul_of_nonneg_left hexp_mm1 (Nat.cast_nonneg m)
            exact mul_le_mul h1 hd_diff (abs_nonneg _) (by positivity)
      _ = (2 / 3) * (m : ℝ) * V ^ 2 * t ^ 4 * Real.exp (-(τ2 * t ^ 2 / 8)) := by ring
  have hsq : (Real.exp (-(τ2 * t ^ 2 / 2)) - (dieChar k t) ^ m) ^ 2 ≤
      ((2 / 3) * (m : ℝ) * V ^ 2 * t ^ 4 * Real.exp (-(τ2 * t ^ 2 / 8))) ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg (Real.exp (-(τ2 * t ^ 2 / 2)) - (dieChar k t) ^ m)]) hC
  have hexp2 : (Real.exp (-(τ2 * t ^ 2 / 8))) ^ 2 = Real.exp (-((τ2 / 4) * t ^ 2)) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  calc
    (Real.exp (-(τ2 * t ^ 2 / 2)) - (dieChar k t) ^ m) ^ 2
        ≤ ((2 / 3) * (m : ℝ) * V ^ 2 * t ^ 4 * Real.exp (-(τ2 * t ^ 2 / 8))) ^ 2 := hsq
    _ = ((4 / 9) * (m : ℝ) ^ 2 * V ^ 4) * (t ^ 8 * (Real.exp (-(τ2 * t ^ 2 / 8))) ^ 2) := by ring
    _ = ((4 / 9) * (m : ℝ) ^ 2 * V ^ 4) * (t ^ 8 * Real.exp (-((τ2 / 4) * t ^ 2))) := by rw [hexp2]

private lemma integral_I1_le {m k n : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k)
    (hvar : |(n : ℝ) - (m : ℝ) * ((4 * (k : ℝ) ^ 2 - 1) / 3)| ≤ (4 * (k : ℝ) ^ 2 - 1) / 3) :
    let V : ℝ := (4 * (k : ℝ) ^ 2 - 1) / 3
    let τ2 : ℝ := (m : ℝ) * V
    ∫ t in (0 : ℝ)..(1 / (2 * (k : ℝ))), ((Real.cos t) ^ n - (dieChar k t) ^ m) ^ 2 ≤
      300000 / ((m : ℝ) ^ 2 * Real.sqrt τ2) := by
  intro V τ2
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hV_ge5 : 5 ≤ V := by dsimp [V]; nlinarith
  have hV_pos : 0 < V := by linarith
  have hτ2_ge10 : 10 ≤ τ2 := by dsimp [τ2]; nlinarith
  have hτ2_pos : 0 < τ2 := by linarith
  have hn_lo : τ2 / 2 ≤ (n : ℝ) := by
    have h1 := (abs_le.mp hvar).1
    dsimp [τ2, V] at *
    nlinarith
  have hn_hi : (n : ℝ) ≤ (3 / 2) * τ2 := by
    have h2 := (abs_le.mp hvar).2
    dsimp [τ2, V] at *
    nlinarith
  have hn_ge5 : (5 : ℝ) ≤ (n : ℝ) := by linarith
  have hn_nat : 5 ≤ n := by exact_mod_cast hn_ge5
  have hbd_pos : 0 ≤ 1 / (2 * (k : ℝ)) := by positivity
  have hpoint : ∀ t ∈ Set.Icc (0 : ℝ) (1 / (2 * (k : ℝ))),
      ((Real.cos t) ^ n - (dieChar k t) ^ m) ^ 2 ≤
        3 * (((n : ℝ) ^ 2 / 64) * (t ^ 8 * Real.exp (-((τ2 / 4) * t ^ 2))) +
          (V ^ 2 / 4) * (t ^ 4 * Real.exp (-((τ2 / 2) * t ^ 2))) +
          ((4 / 9) * (m : ℝ) ^ 2 * V ^ 4) * (t ^ 8 * Real.exp (-((τ2 / 4) * t ^ 2)))) := by
    intro t ht
    have ht_pi : t ≤ Real.pi / 2 := by
      have : 1 / (2 * (k : ℝ)) ≤ 1 / 4 := by
        have hk4 : (4 : ℝ) ≤ 2 * (k : ℝ) := by linarith
        exact one_div_le_one_div_of_le (by norm_num) hk4
      linarith [ht.2, Real.pi_gt_three]
    set A : ℝ := (Real.cos t) ^ n - Real.exp (-((n : ℝ) * t ^ 2 / 2))
    set B : ℝ := Real.exp (-((n : ℝ) * t ^ 2 / 2)) - Real.exp (-(τ2 * t ^ 2 / 2))
    set C : ℝ := Real.exp (-(τ2 * t ^ 2 / 2)) - (dieChar k t) ^ m
    have hdecomp : (Real.cos t) ^ n - (dieChar k t) ^ m = A + B + C := by dsimp [A, B, C]; ring
    rw [hdecomp]
    have hA2 := pointwise_I1_A hn_nat hn_lo ht.1 ht_pi
    have hB2 := pointwise_I1_B hV_pos hτ2_pos hn_lo hvar (t := t)
    have hC2 := pointwise_I1_C hm hk ht.1 ht.2
    exact le_trans (sq_sum_three_le A B C)
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hA2 hB2) hC2) (by norm_num))
  have hint_lhs : IntervalIntegrable (fun t : ℝ => ((Real.cos t) ^ n - (dieChar k t) ^ m) ^ 2)
      MeasureTheory.volume 0 (1 / (2 * (k : ℝ))) := by
    unfold dieChar
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hint_g4 : IntervalIntegrable (fun t : ℝ => t ^ 8 * Real.exp (-((τ2 / 4) * t ^ 2)))
      MeasureTheory.volume 0 (1 / (2 * (k : ℝ))) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hint_g2 : IntervalIntegrable (fun t : ℝ => t ^ 4 * Real.exp (-((τ2 / 2) * t ^ 2)))
      MeasureTheory.volume 0 (1 / (2 * (k : ℝ))) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hint_rhs : IntervalIntegrable
      (fun t : ℝ => 3 * (((n : ℝ) ^ 2 / 64) * (t ^ 8 * Real.exp (-((τ2 / 4) * t ^ 2))) +
        (V ^ 2 / 4) * (t ^ 4 * Real.exp (-((τ2 / 2) * t ^ 2))) +
        ((4 / 9) * (m : ℝ) ^ 2 * V ^ 4) * (t ^ 8 * Real.exp (-((τ2 / 4) * t ^ 2)))))
      MeasureTheory.volume 0 (1 / (2 * (k : ℝ))) :=
    (((hint_g4.const_mul _).add (hint_g2.const_mul _)).add (hint_g4.const_mul _)).const_mul _
  have hle := intervalIntegral.integral_mono_on hbd_pos hint_lhs hint_rhs hpoint
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hint_g4.const_mul _).add (hint_g2.const_mul _))
      (hint_g4.const_mul _),
    intervalIntegral.integral_add (hint_g4.const_mul _) (hint_g2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hle
  have hg4 := integral_pow_mul_exp_neg_sq_le (a := τ2 / 4) (b := 1 / (2 * (k : ℝ)))
    (by positivity) hbd_pos 4
  have hg2 := integral_pow_mul_exp_neg_sq_le (a := τ2 / 2) (b := 1 / (2 * (k : ℝ)))
    (by positivity) hbd_pos 2
  have hsq4 : Real.sqrt (τ2 / 4) = Real.sqrt τ2 / 2 := by
    rw [Real.sqrt_div hτ2_pos.le]
    norm_num
  have hsq2 : Real.sqrt (τ2 / 2) = Real.sqrt τ2 / Real.sqrt 2 := by
    rw [Real.sqrt_div hτ2_pos.le]
  have hsqrtτ : 0 < Real.sqrt τ2 := Real.sqrt_pos.mpr hτ2_pos
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hsq2_lt2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hg4' : ∫ t in (0 : ℝ)..(1 / (2 * (k : ℝ))), t ^ 8 * Real.exp (-((τ2 / 4) * t ^ 2)) ≤
      147456 / (τ2 ^ 4 * Real.sqrt τ2) := by
    have hfac : ((4 : ℕ).factorial : ℝ) + ((5 : ℕ).factorial : ℝ) = 144 := by
      norm_num [Nat.factorial]
    rw [hfac, hsq4] at hg4
    have hsimp : (144 * Real.pi / 2) / ((τ2 / 4) ^ 4 * (Real.sqrt τ2 / 2)) =
        (36864 * Real.pi) / (τ2 ^ 4 * Real.sqrt τ2) := by
      field_simp [hτ2_pos.ne', hsqrtτ.ne']
      ring
    rw [hsimp] at hg4
    exact le_trans hg4 (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hg2' : ∫ t in (0 : ℝ)..(1 / (2 * (k : ℝ))), t ^ 4 * Real.exp (-((τ2 / 2) * t ^ 2)) ≤
      128 / (τ2 ^ 2 * Real.sqrt τ2) := by
    have hfac : ((2 : ℕ).factorial : ℝ) + ((3 : ℕ).factorial : ℝ) = 8 := by
      norm_num [Nat.factorial]
    rw [hfac, hsq2] at hg2
    have hsimp : (8 * Real.pi / 2) / ((τ2 / 2) ^ 2 * (Real.sqrt τ2 / Real.sqrt 2)) =
        (16 * Real.pi * Real.sqrt 2) / (τ2 ^ 2 * Real.sqrt τ2) := by
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hτ2_pos.ne', hsqrtτ.ne', hs2]
      ring
    rw [hsimp] at hg2
    have hnum : 16 * Real.pi * Real.sqrt 2 ≤ 128 := by
      have : Real.pi * Real.sqrt 2 ≤ 4 * 2 :=
        mul_le_mul hpi4.le hsq2_lt2.le (Real.sqrt_nonneg _) (by norm_num)
      linarith
    exact le_trans hg2 (div_le_div_of_nonneg_right hnum (by positivity))
  have hterm1 : ((n : ℝ) ^ 2 / 64) *
      (∫ t in (0 : ℝ)..(1 / (2 * (k : ℝ))), t ^ 8 * Real.exp (-((τ2 / 4) * t ^ 2))) ≤
      5184 / ((m : ℝ) ^ 2 * Real.sqrt τ2) := by
    have h1 : ((n : ℝ) ^ 2 / 64) *
        (∫ t in (0 : ℝ)..(1 / (2 * (k : ℝ))), t ^ 8 * Real.exp (-((τ2 / 4) * t ^ 2))) ≤
        (((3 / 2) * τ2) ^ 2 / 64) * (147456 / (τ2 ^ 4 * Real.sqrt τ2)) := by
      have hn2 : (n : ℝ) ^ 2 / 64 ≤ ((3 / 2) * τ2) ^ 2 / 64 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      exact mul_le_mul hn2 hg4'
        (intervalIntegral.integral_nonneg hbd_pos (fun t _ => by positivity)) (by positivity)
    have h2 : (((3 / 2) * τ2) ^ 2 / 64) * (147456 / (τ2 ^ 4 * Real.sqrt τ2)) =
        5184 / (τ2 ^ 2 * Real.sqrt τ2) := by
      field_simp [hτ2_pos.ne', hsqrtτ.ne']
      ring
    have h3 : 5184 / (τ2 ^ 2 * Real.sqrt τ2) ≤ 5184 / ((m : ℝ) ^ 2 * Real.sqrt τ2) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have : (m : ℝ) ^ 2 ≤ τ2 ^ 2 := by
        have hmv : (m : ℝ) ≤ τ2 := by dsimp [τ2]; nlinarith
        nlinarith
      exact mul_le_mul_of_nonneg_right this hsqrtτ.le
    exact le_trans h1 (by rw [h2]; exact h3)
  have hterm2 : (V ^ 2 / 4) *
      (∫ t in (0 : ℝ)..(1 / (2 * (k : ℝ))), t ^ 4 * Real.exp (-((τ2 / 2) * t ^ 2))) ≤
      32 / ((m : ℝ) ^ 2 * Real.sqrt τ2) := by
    have hm_ne : (m : ℝ) ≠ 0 := by linarith
    have h1 := mul_le_mul_of_nonneg_left hg2' (by positivity : 0 ≤ V ^ 2 / 4)
    have h2 : (V ^ 2 / 4) * (128 / (τ2 ^ 2 * Real.sqrt τ2)) =
        32 / ((m : ℝ) ^ 2 * Real.sqrt τ2) := by
      dsimp [τ2]
      field_simp [hV_pos.ne', hm_ne, hsqrtτ.ne']
      ring
    linarith
  have hterm3 : ((4 / 9) * (m : ℝ) ^ 2 * V ^ 4) *
      (∫ t in (0 : ℝ)..(1 / (2 * (k : ℝ))), t ^ 8 * Real.exp (-((τ2 / 4) * t ^ 2))) ≤
      65536 / ((m : ℝ) ^ 2 * Real.sqrt τ2) := by
    have hm_ne : (m : ℝ) ≠ 0 := by linarith
    have h1 := mul_le_mul_of_nonneg_left hg4'
      (by positivity : 0 ≤ (4 / 9) * (m : ℝ) ^ 2 * V ^ 4)
    have h2 : ((4 / 9) * (m : ℝ) ^ 2 * V ^ 4) * (147456 / (τ2 ^ 4 * Real.sqrt τ2)) =
        65536 / ((m : ℝ) ^ 2 * Real.sqrt τ2) := by
      dsimp [τ2]
      field_simp [hV_pos.ne', hm_ne, hsqrtτ.ne']
      ring
    linarith
  have hsum_all :
      3 * (5184 / ((m : ℝ) ^ 2 * Real.sqrt τ2) + 32 / ((m : ℝ) ^ 2 * Real.sqrt τ2) +
        65536 / ((m : ℝ) ^ 2 * Real.sqrt τ2)) ≤ 300000 / ((m : ℝ) ^ 2 * Real.sqrt τ2) := by
    have hden : 0 < (m : ℝ) ^ 2 * Real.sqrt τ2 := by positivity
    rw [← add_div, ← add_div, mul_div_assoc']
    exact div_le_div_of_nonneg_right (by norm_num) hden.le
  exact le_trans hle (le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hterm1 hterm2) hterm3) (by norm_num)) hsum_all)

private lemma integral_coin_tail_le {m k n : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k)
    (hvar : |(n : ℝ) - (m : ℝ) * ((4 * (k : ℝ) ^ 2 - 1) / 3)| ≤ (4 * (k : ℝ) ^ 2 - 1) / 3) :
    let V : ℝ := (4 * (k : ℝ) ^ 2 - 1) / 3
    let τ2 : ℝ := (m : ℝ) * V
    ∫ t in (1 / (2 * (k : ℝ)))..(Real.pi / 2), (Real.cos t) ^ (2 * n) ≤
      2048 / ((m : ℝ) ^ 2 * Real.sqrt τ2) := by
  intro V τ2
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_ne : (m : ℝ) ≠ 0 := by linarith
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hV_ge_k2 : (k : ℝ) ^ 2 ≤ V := by dsimp [V]; nlinarith
  have hV_pos : 0 < V := by nlinarith
  have hτ2_pos : 0 < τ2 := by dsimp [τ2]; positivity
  have hsqrtτ : 0 < Real.sqrt τ2 := Real.sqrt_pos.mpr hτ2_pos
  have hn_lo : τ2 / 2 ≤ (n : ℝ) := by
    have h1 := (abs_le.mp hvar).1
    dsimp [τ2, V] at *
    nlinarith
  have ha_le_b : 1 / (2 * (k : ℝ)) ≤ Real.pi / 2 := by
    have : 1 / (2 * (k : ℝ)) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith [Real.pi_gt_three]
  have hpoint : ∀ t ∈ Set.Icc (1 / (2 * (k : ℝ))) (Real.pi / 2),
      (Real.cos t) ^ (2 * n) ≤ 16 * V ^ 2 * (t ^ 4 * Real.exp (-((τ2 / 2) * t ^ 2))) := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
    have hcos0 : 0 ≤ Real.cos t :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], ht.2⟩
    have hcos_exp : Real.cos t ≤ Real.exp (-(t ^ 2 / 2)) :=
      cos_le_exp_neg_sq_div_two ht0 ht.2
    have hpow : (Real.cos t) ^ (2 * n) ≤ Real.exp (-((τ2 / 2) * t ^ 2)) := by
      calc
        (Real.cos t) ^ (2 * n) ≤ (Real.exp (-(t ^ 2 / 2))) ^ (2 * n) :=
          pow_le_pow_left₀ hcos0 hcos_exp (2 * n)
        _ = Real.exp (-((n : ℝ) * t ^ 2)) := by
          rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
        _ ≤ Real.exp (-((τ2 / 2) * t ^ 2)) :=
          Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])
    have h2kt : 1 ≤ 2 * (k : ℝ) * t := by
      calc
        1 = 2 * (k : ℝ) * (1 / (2 * (k : ℝ))) := by field_simp [hk_pos.ne']
        _ ≤ 2 * (k : ℝ) * t := mul_le_mul_of_nonneg_left ht.1 (by positivity)
    have h1_le : 1 ≤ 16 * V ^ 2 * t ^ 4 := by
      have h4 : 1 ≤ (2 * (k : ℝ) * t) ^ 4 := one_le_pow₀ h2kt
      have hV2 : (k : ℝ) ^ 4 ≤ V ^ 2 := by nlinarith [sq_nonneg (k : ℝ)]
      have : (2 * (k : ℝ) * t) ^ 4 = 16 * (k : ℝ) ^ 4 * t ^ 4 := by ring
      nlinarith [pow_nonneg ht0 4]
    calc
      (Real.cos t) ^ (2 * n) ≤ 1 * Real.exp (-((τ2 / 2) * t ^ 2)) := by linarith
      _ ≤ (16 * V ^ 2 * t ^ 4) * Real.exp (-((τ2 / 2) * t ^ 2)) :=
        mul_le_mul_of_nonneg_right h1_le (Real.exp_pos _).le
      _ = 16 * V ^ 2 * (t ^ 4 * Real.exp (-((τ2 / 2) * t ^ 2))) := by ring
  have hint_lhs : IntervalIntegrable (fun t : ℝ => (Real.cos t) ^ (2 * n))
      MeasureTheory.volume (1 / (2 * (k : ℝ))) (Real.pi / 2) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hint_g2_full : IntervalIntegrable
      (fun t : ℝ => 16 * V ^ 2 * (t ^ 4 * Real.exp (-((τ2 / 2) * t ^ 2))))
      MeasureTheory.volume 0 (Real.pi / 2) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hint_g2_sub : IntervalIntegrable
      (fun t : ℝ => 16 * V ^ 2 * (t ^ 4 * Real.exp (-((τ2 / 2) * t ^ 2))))
      MeasureTheory.volume (1 / (2 * (k : ℝ))) (Real.pi / 2) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hint_g2_left : IntervalIntegrable
      (fun t : ℝ => 16 * V ^ 2 * (t ^ 4 * Real.exp (-((τ2 / 2) * t ^ 2))))
      MeasureTheory.volume 0 (1 / (2 * (k : ℝ))) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h1 := intervalIntegral.integral_mono_on ha_le_b hint_lhs hint_g2_sub hpoint
  have h2 : ∫ t in (1 / (2 * (k : ℝ)))..(Real.pi / 2),
        16 * V ^ 2 * (t ^ 4 * Real.exp (-((τ2 / 2) * t ^ 2))) ≤
      ∫ t in (0 : ℝ)..(Real.pi / 2),
        16 * V ^ 2 * (t ^ 4 * Real.exp (-((τ2 / 2) * t ^ 2))) := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_g2_left hint_g2_sub
    have hleft_nn : 0 ≤ ∫ t in (0 : ℝ)..(1 / (2 * (k : ℝ))),
        16 * V ^ 2 * (t ^ 4 * Real.exp (-((τ2 / 2) * t ^ 2))) :=
      intervalIntegral.integral_nonneg (by positivity) (fun t _ => by positivity)
    linarith
  have h3 := integral_pow_mul_exp_neg_sq_le (a := τ2 / 2) (b := Real.pi / 2)
    (by positivity) (by linarith [Real.pi_pos]) 2
  have hsq2 : Real.sqrt (τ2 / 2) = Real.sqrt τ2 / Real.sqrt 2 :=
    Real.sqrt_div hτ2_pos.le 2
  have hsq2_lt2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h3' : ∫ t in (0 : ℝ)..(Real.pi / 2), t ^ 4 * Real.exp (-((τ2 / 2) * t ^ 2)) ≤
      128 / (τ2 ^ 2 * Real.sqrt τ2) := by
    have hfac : ((2 : ℕ).factorial : ℝ) + ((3 : ℕ).factorial : ℝ) = 8 := by
      norm_num [Nat.factorial]
    rw [hfac, hsq2] at h3
    have hsimp : (8 * Real.pi / 2) / ((τ2 / 2) ^ 2 * (Real.sqrt τ2 / Real.sqrt 2)) =
        (16 * Real.pi * Real.sqrt 2) / (τ2 ^ 2 * Real.sqrt τ2) := by
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hτ2_pos.ne', hsqrtτ.ne', hs2]
      ring
    rw [hsimp] at h3
    have hnum : 16 * Real.pi * Real.sqrt 2 ≤ 128 := by
      have : Real.pi * Real.sqrt 2 ≤ 4 * 2 :=
        mul_le_mul Real.pi_lt_four.le hsq2_lt2.le (Real.sqrt_nonneg _) (by norm_num)
      linarith
    exact le_trans h3 (div_le_div_of_nonneg_right hnum (by positivity))
  have h4 : 16 * V ^ 2 * (128 / (τ2 ^ 2 * Real.sqrt τ2)) =
      2048 / ((m : ℝ) ^ 2 * Real.sqrt τ2) := by
    dsimp [τ2]
    field_simp [hV_pos.ne', hm_ne, hsqrtτ.ne']
    ring
  calc
    ∫ t in (1 / (2 * (k : ℝ)))..(Real.pi / 2), (Real.cos t) ^ (2 * n)
        ≤ ∫ t in (0 : ℝ)..(Real.pi / 2),
            16 * V ^ 2 * (t ^ 4 * Real.exp (-((τ2 / 2) * t ^ 2))) := le_trans h1 h2
    _ = 16 * V ^ 2 * ∫ t in (0 : ℝ)..(Real.pi / 2), t ^ 4 * Real.exp (-((τ2 / 2) * t ^ 2)) :=
          intervalIntegral.integral_const_mul _ _
    _ ≤ 16 * V ^ 2 * (128 / (τ2 ^ 2 * Real.sqrt τ2)) :=
          mul_le_mul_of_nonneg_left h3' (by positivity)
    _ = 2048 / ((m : ℝ) ^ 2 * Real.sqrt τ2) := h4

private lemma inv_k_m_cube_le {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) :
    let V : ℝ := (4 * (k : ℝ) ^ 2 - 1) / 3
    let τ2 : ℝ := (m : ℝ) * V
    1 / ((k : ℝ) * (m : ℝ) ^ 3) ≤ 2 / ((m : ℝ) ^ 2 * Real.sqrt τ2) := by
  intro V τ2
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hV_pos : 0 < V := by dsimp [V]; nlinarith
  have hτ2_le : τ2 ≤ (2 * (k : ℝ) * (m : ℝ)) ^ 2 := by
    dsimp [τ2, V]
    nlinarith
  have hτ_le : Real.sqrt τ2 ≤ 2 * (k : ℝ) * (m : ℝ) :=
    (Real.sqrt_le_left (by positivity)).mpr hτ2_le
  have hτ2_pos : 0 < τ2 := by dsimp [τ2]; positivity
  have hsqrtτ : 0 < Real.sqrt τ2 := Real.sqrt_pos.mpr hτ2_pos
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma integral_die_I2_le {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) :
    let V : ℝ := (4 * (k : ℝ) ^ 2 - 1) / 3
    let τ2 : ℝ := (m : ℝ) * V
    ∫ t in (1 / (2 * (k : ℝ)))..(Real.pi / (2 * (k : ℝ))), (dieChar k t) ^ (2 * m) ≤
      60000 / ((m : ℝ) ^ 2 * Real.sqrt τ2) := by
  intro V τ2
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hab : 1 / (2 * (k : ℝ)) ≤ Real.pi / (2 * (k : ℝ)) :=
    div_le_div_of_nonneg_right (by linarith [Real.pi_gt_three]) (by positivity)
  have hpoint : ∀ t ∈ Set.Icc (1 / (2 * (k : ℝ))) (Real.pi / (2 * (k : ℝ))),
      (dieChar k t) ^ (2 * m) ≤ ((576 : ℝ) / 625) ^ m := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
    have ht_le : t ≤ 4 / 5 := by
      have h1 : Real.pi / (2 * (k : ℝ)) ≤ Real.pi / 4 :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
      linarith [ht.2, Real.pi_lt_d2]
    have hsin_lo : (89 / 100) * t ≤ Real.sin t := by
      have h1 := sub_cube_div_six_le_sin ht_pos.le
      have ht2 : t ^ 2 ≤ 16 / 25 := by nlinarith
      nlinarith
    have hsin_pos : 0 < Real.sin t := by linarith
    have hu1 : 1 ≤ 2 * (k : ℝ) * t := by
      calc
        1 = 2 * (k : ℝ) * (1 / (2 * (k : ℝ))) := by field_simp [hk_pos.ne']
        _ ≤ 2 * (k : ℝ) * t := mul_le_mul_of_nonneg_left ht.1 (by positivity)
    have hupi : 2 * (k : ℝ) * t ≤ Real.pi := by
      calc
        2 * (k : ℝ) * t ≤ 2 * (k : ℝ) * (Real.pi / (2 * (k : ℝ))) :=
          mul_le_mul_of_nonneg_left ht.2 (by positivity)
        _ = Real.pi := by field_simp [hk_pos.ne']
    have hsin_hi : Real.sin (2 * (k : ℝ) * t) ≤ (85 / 100) * (2 * (k : ℝ) * t) := by
      have hdiv := sin_div_le_sin_one hu1 hupi
      have hu_pos : 0 < 2 * (k : ℝ) * t := by positivity
      have hle : Real.sin (2 * (k : ℝ) * t) ≤ (101 / 120) * (2 * (k : ℝ) * t) :=
        (div_le_iff₀ hu_pos).mp hdiv
      linarith
    have hsin_nn : 0 ≤ Real.sin (2 * (k : ℝ) * t) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hupi
    have hid := dieChar_mul_sin k (by omega) t
    have habs : |dieChar k t| ≤ 24 / 25 := by
      have hdenom : 0 < 2 * (k : ℝ) * Real.sin t := by positivity
      have heq : dieChar k t = Real.sin (2 * (k : ℝ) * t) / (2 * (k : ℝ) * Real.sin t) := by
        rw [eq_div_iff hdenom.ne']; linarith
      rw [heq, abs_of_nonneg (div_nonneg hsin_nn hdenom.le), div_le_iff₀ hdenom]
      nlinarith
    have hsq : (dieChar k t) ^ 2 ≤ (576 : ℝ) / 625 := by
      have := sq_le_sq' (by linarith [abs_nonneg (dieChar k t)]) habs
      rw [sq_abs] at this
      norm_num at this
      exact this
    calc
      (dieChar k t) ^ (2 * m) = ((dieChar k t) ^ 2) ^ m := pow_mul _ 2 m
      _ ≤ ((576 : ℝ) / 625) ^ m := pow_le_pow_left₀ (sq_nonneg _) hsq m
  have hint_lhs : IntervalIntegrable (fun t : ℝ => (dieChar k t) ^ (2 * m))
      MeasureTheory.volume (1 / (2 * (k : ℝ))) (Real.pi / (2 * (k : ℝ))) := by
    unfold dieChar
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  have h1 := intervalIntegral.integral_mono_on hab hint_lhs intervalIntegrable_const hpoint
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  have hlen : Real.pi / (2 * (k : ℝ)) - 1 / (2 * (k : ℝ)) ≤ 2 / (k : ℝ) := by
    have : Real.pi / (2 * (k : ℝ)) - 1 / (2 * (k : ℝ)) = (Real.pi - 1) / (2 * (k : ℝ)) := by ring
    rw [this]
    have hpi : Real.pi - 1 ≤ 4 := by linarith [Real.pi_lt_four]
    have : (Real.pi - 1) / (2 * (k : ℝ)) ≤ 4 / (2 * (k : ℝ)) :=
      div_le_div_of_nonneg_right hpi (by positivity)
    have h4 : (4 : ℝ) / (2 * (k : ℝ)) = 2 / (k : ℝ) := by ring
    linarith
  have hgeom := geom_pow_le_div_cube (q := (576 : ℝ) / 625) (by norm_num) (by norm_num) (by omega : 1 ≤ m)
  have hgeom' : ((576 : ℝ) / 625) ^ m ≤ 13182 / (m : ℝ) ^ 3 := by
    have hm_ne : (m : ℝ) ≠ 0 := by linarith
    have h1 : 6 / ((1 - (576 : ℝ) / 625) ^ 3 * (m : ℝ) ^ 3) =
        (6 * (625 / 49 : ℝ) ^ 3) / (m : ℝ) ^ 3 := by
      field_simp [hm_ne]
      ring
    rw [h1] at hgeom
    exact le_trans hgeom (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have hprod : (2 / (k : ℝ)) * (13182 / (m : ℝ) ^ 3) = 26364 * (1 / ((k : ℝ) * (m : ℝ) ^ 3)) := by
    ring
  have hinv := inv_k_m_cube_le hm hk
  calc
    ∫ t in (1 / (2 * (k : ℝ)))..(Real.pi / (2 * (k : ℝ))), (dieChar k t) ^ (2 * m)
        ≤ (2 / (k : ℝ)) * (13182 / (m : ℝ) ^ 3) :=
          le_trans h1 (mul_le_mul hlen hgeom' (by positivity) (by positivity))
    _ = 26364 * (1 / ((k : ℝ) * (m : ℝ) ^ 3)) := hprod
    _ ≤ 26364 * (2 / ((m : ℝ) ^ 2 * Real.sqrt τ2)) :=
          mul_le_mul_of_nonneg_left hinv (by norm_num)
    _ ≤ 60000 / ((m : ℝ) ^ 2 * Real.sqrt τ2) := by
          rw [mul_div_assoc']
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

private lemma integral_die_I3_le {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) :
    let V : ℝ := (4 * (k : ℝ) ^ 2 - 1) / 3
    let τ2 : ℝ := (m : ℝ) * V
    ∫ t in (Real.pi / (2 * (k : ℝ)))..(Real.pi / 2), (dieChar k t) ^ (2 * m) ≤
      1000 / ((m : ℝ) ^ 2 * Real.sqrt τ2) := by
  intro V τ2
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have ha_pos : 0 < Real.pi / (2 * (k : ℝ)) := by positivity
  have hab : Real.pi / (2 * (k : ℝ)) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
  have hpoint : ∀ t ∈ Set.Icc (Real.pi / (2 * (k : ℝ))) (Real.pi / 2),
      (dieChar k t) ^ (2 * m) ≤
        (Real.pi / (4 * (k : ℝ))) ^ (2 * m) * (t ^ (2 * m))⁻¹ := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
    have hsin_lo : 2 / Real.pi * t ≤ Real.sin t := Real.mul_le_sin ht_pos.le ht.2
    have hsin_pos : 0 < Real.sin t := lt_of_lt_of_le (by positivity) hsin_lo
    have hid := dieChar_mul_sin k (by omega) t
    have habs : |dieChar k t| ≤ (Real.pi / (4 * (k : ℝ))) * t⁻¹ := by
      have hdenom : 0 < 2 * (k : ℝ) * Real.sin t := by positivity
      have heq : dieChar k t = Real.sin (2 * (k : ℝ) * t) / (2 * (k : ℝ) * Real.sin t) := by
        rw [eq_div_iff hdenom.ne']; linarith
      rw [heq, abs_div, abs_of_pos hdenom]
      have h1 : |Real.sin (2 * (k : ℝ) * t)| ≤ 1 := Real.abs_sin_le_one _
      have h2 : 2 * (k : ℝ) * (2 / Real.pi * t) ≤ 2 * (k : ℝ) * Real.sin t :=
        mul_le_mul_of_nonneg_left hsin_lo (by positivity)
      calc
        |Real.sin (2 * (k : ℝ) * t)| / (2 * (k : ℝ) * Real.sin t)
            ≤ 1 / (2 * (k : ℝ) * (2 / Real.pi * t)) :=
              div_le_div₀ (by norm_num) h1 (by positivity) h2
        _ = (Real.pi / (4 * (k : ℝ))) * t⁻¹ := by
              field_simp [Real.pi_ne_zero, hk_pos.ne', ht_pos.ne']
              ring
    have hpow : |dieChar k t| ^ (2 * m) ≤ ((Real.pi / (4 * (k : ℝ))) * t⁻¹) ^ (2 * m) :=
      pow_le_pow_left₀ (abs_nonneg _) habs (2 * m)
    rw [← abs_pow, abs_of_nonneg (Even.pow_nonneg (even_two_mul m) _)] at hpow
    simpa [mul_pow, inv_pow] using hpow
  have hint_lhs : IntervalIntegrable (fun t : ℝ => (dieChar k t) ^ (2 * m))
      MeasureTheory.volume (Real.pi / (2 * (k : ℝ))) (Real.pi / 2) := by
    unfold dieChar
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hint_rhs : IntervalIntegrable
      (fun t : ℝ => (Real.pi / (4 * (k : ℝ))) ^ (2 * m) * (t ^ (2 * m))⁻¹)
      MeasureTheory.volume (Real.pi / (2 * (k : ℝ))) (Real.pi / 2) := by
    have hcont : ContinuousOn (fun t : ℝ => (t ^ (2 * m))⁻¹)
        (Set.uIcc (Real.pi / (2 * (k : ℝ))) (Real.pi / 2)) := by
      rw [Set.uIcc_of_le hab]
      refine ContinuousOn.inv₀ (continuous_pow (2 * m)).continuousOn ?_
      intro t ht
      exact pow_ne_zero _ (lt_of_lt_of_le ha_pos ht.1).ne'
    exact (hcont.intervalIntegrable).const_mul _
  have h1 := intervalIntegral.integral_mono_on hab hint_lhs hint_rhs hpoint
  rw [intervalIntegral.integral_const_mul] at h1
  have h2 := integral_inv_pow_even_le ha_pos hab hm
  have h3 := le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
  have halg : (Real.pi / (4 * (k : ℝ))) ^ (2 * m) *
      ((2 * (m : ℝ) - 1) * (Real.pi / (2 * (k : ℝ))) ^ (2 * m - 1))⁻¹ =
      (Real.pi / (2 * (k : ℝ))) * ((1 / 4 : ℝ) ^ m) / (2 * (m : ℝ) - 1) := by
    have hsplit : (Real.pi / (4 * (k : ℝ))) ^ (2 * m) =
        ((Real.pi / (2 * (k : ℝ))) / 2) ^ (2 * m) := by congr 1; ring
    rw [hsplit, div_pow]
    have hpow2 : (Real.pi / (2 * (k : ℝ))) ^ (2 * m) =
        (Real.pi / (2 * (k : ℝ))) ^ (2 * m - 1) * (Real.pi / (2 * (k : ℝ))) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ 2 * m), pow_succ]
    have h2pow : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by
      rw [pow_mul]; norm_num
    rw [hpow2, h2pow]
    have hne1 : (Real.pi / (2 * (k : ℝ))) ^ (2 * m - 1) ≠ 0 := pow_ne_zero _ ha_pos.ne'
    have hne2 : (2 * (m : ℝ) - 1) ≠ 0 := by linarith
    have hne3 : (4 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [one_div_pow]
    field_simp [hne1, hne2, hne3]
  rw [halg] at h3
  have hgeom := geom_pow_le_div_cube (q := (1 / 4 : ℝ)) (by norm_num) (by norm_num) (by omega : 1 ≤ m)
  have hgeom' : (1 / 4 : ℝ) ^ m ≤ 48 / (m : ℝ) ^ 3 := by
    have hm_ne : (m : ℝ) ≠ 0 := by linarith
    have h1 : 6 / ((1 - (1 / 4 : ℝ)) ^ 3 * (m : ℝ) ^ 3) = (6 * (4 / 3 : ℝ) ^ 3) / (m : ℝ) ^ 3 := by
      field_simp [hm_ne]; ring
    rw [h1] at hgeom
    exact le_trans hgeom (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have hpi2 : Real.pi / (2 * (k : ℝ)) ≤ 2 / (k : ℝ) := by
    have : Real.pi / (2 * (k : ℝ)) ≤ 4 / (2 * (k : ℝ)) :=
      div_le_div_of_nonneg_right Real.pi_lt_four.le (by positivity)
    have h4 : (4 : ℝ) / (2 * (k : ℝ)) = 2 / (k : ℝ) := by ring
    linarith
  have hdiv1 : (Real.pi / (2 * (k : ℝ))) * ((1 / 4 : ℝ) ^ m) / (2 * (m : ℝ) - 1) ≤
      (2 / (k : ℝ)) * (48 / (m : ℝ) ^ 3) := by
    have hnum : (Real.pi / (2 * (k : ℝ))) * ((1 / 4 : ℝ) ^ m) ≤
        (2 / (k : ℝ)) * (48 / (m : ℝ) ^ 3) :=
      mul_le_mul hpi2 hgeom' (by positivity) (by positivity)
    exact le_trans (div_le_self (by positivity) (by linarith)) hnum
  have hinv := inv_k_m_cube_le hm hk
  calc
    ∫ t in (Real.pi / (2 * (k : ℝ)))..(Real.pi / 2), (dieChar k t) ^ (2 * m)
        ≤ (2 / (k : ℝ)) * (48 / (m : ℝ) ^ 3) := le_trans h3 hdiv1
    _ = 96 * (1 / ((k : ℝ) * (m : ℝ) ^ 3)) := by ring
    _ ≤ 96 * (2 / ((m : ℝ) ^ 2 * Real.sqrt τ2)) :=
          mul_le_mul_of_nonneg_left hinv (by norm_num)
    _ ≤ 1000 / ((m : ℝ) ^ 2 * Real.sqrt τ2) := by
          rw [mul_div_assoc']
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

private lemma l2_bound_main {m k n : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) (hpar : n % 2 = m % 2)
    (hvar : |(n : ℝ) - (m : ℝ) * ((4 * (k : ℝ) ^ 2 - 1) / 3)| ≤ (4 * (k : ℝ) ^ 2 - 1) / 3) :
    let V : ℝ := (4 * (k : ℝ) ^ 2 - 1) / 3
    let τ2 : ℝ := (m : ℝ) * V
    ∑' z : ℤ, (coinPMF n z - diePMF m k z) ^ 2 ≤
      430000 / ((m : ℝ) ^ 2 * Real.sqrt τ2) := by
  intro V τ2
  rw [parseval_coin_die n m k (by omega) hpar]
  have hint1 : IntervalIntegrable (fun t : ℝ => ((Real.cos t) ^ n - (dieChar k t) ^ m) ^ 2)
      MeasureTheory.volume 0 (1 / (2 * (k : ℝ))) := by
    unfold dieChar; exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hint23 : IntervalIntegrable (fun t : ℝ => ((Real.cos t) ^ n - (dieChar k t) ^ m) ^ 2)
      MeasureTheory.volume (1 / (2 * (k : ℝ))) (Real.pi / 2) := by
    unfold dieChar; exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint23]
  have hI1 := integral_I1_le hm hk hvar
  have htail_split :
      ∫ t in (1 / (2 * (k : ℝ)))..(Real.pi / 2), ((Real.cos t) ^ n - (dieChar k t) ^ m) ^ 2 ≤
        2 * ((∫ t in (1 / (2 * (k : ℝ)))..(Real.pi / 2), (Real.cos t) ^ (2 * n)) +
          (∫ t in (1 / (2 * (k : ℝ)))..(Real.pi / (2 * (k : ℝ))), (dieChar k t) ^ (2 * m)) +
          (∫ t in (Real.pi / (2 * (k : ℝ)))..(Real.pi / 2), (dieChar k t) ^ (2 * m))) := by
    have hab : 1 / (2 * (k : ℝ)) ≤ Real.pi / 2 := by
      have : 1 / (2 * (k : ℝ)) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 4 ≤ 2 * k))
      linarith [Real.pi_gt_three]
    have hpoint : ∀ t ∈ Set.Icc (1 / (2 * (k : ℝ))) (Real.pi / 2),
        ((Real.cos t) ^ n - (dieChar k t) ^ m) ^ 2 ≤
          2 * ((Real.cos t) ^ (2 * n) + (dieChar k t) ^ (2 * m)) := by
      intro t _
      have h1 : (Real.cos t) ^ (2 * n) = ((Real.cos t) ^ n) ^ 2 := by
        rw [mul_comm, pow_mul]
      have h2 : (dieChar k t) ^ (2 * m) = ((dieChar k t) ^ m) ^ 2 := by
        rw [mul_comm, pow_mul]
      rw [h1, h2]
      nlinarith [sq_nonneg ((Real.cos t) ^ n + (dieChar k t) ^ m)]
    have hint_cos : IntervalIntegrable (fun t : ℝ => (Real.cos t) ^ (2 * n))
        MeasureTheory.volume (1 / (2 * (k : ℝ))) (Real.pi / 2) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hint_die : IntervalIntegrable (fun t : ℝ => (dieChar k t) ^ (2 * m))
        MeasureTheory.volume (1 / (2 * (k : ℝ))) (Real.pi / 2) := by
      unfold dieChar; exact Continuous.intervalIntegrable (by fun_prop) _ _
    have hint_die1 : IntervalIntegrable (fun t : ℝ => (dieChar k t) ^ (2 * m))
        MeasureTheory.volume (1 / (2 * (k : ℝ))) (Real.pi / (2 * (k : ℝ))) := by
      unfold dieChar; exact Continuous.intervalIntegrable (by fun_prop) _ _
    have hint_die2 : IntervalIntegrable (fun t : ℝ => (dieChar k t) ^ (2 * m))
        MeasureTheory.volume (Real.pi / (2 * (k : ℝ))) (Real.pi / 2) := by
      unfold dieChar; exact Continuous.intervalIntegrable (by fun_prop) _ _
    have hle := intervalIntegral.integral_mono_on hab hint23 ((hint_cos.add hint_die).const_mul 2)
      hpoint
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint_cos hint_die,
      ← intervalIntegral.integral_add_adjacent_intervals hint_die1 hint_die2] at hle
    linarith
  have hcoin := integral_coin_tail_le hm hk hvar
  have hdie2 := integral_die_I2_le hm hk
  have hdie3 := integral_die_I3_le hm hk
  have hsum_int :
      (∫ t in (0 : ℝ)..(1 / (2 * (k : ℝ))), ((Real.cos t) ^ n - (dieChar k t) ^ m) ^ 2) +
        (∫ t in (1 / (2 * (k : ℝ)))..(Real.pi / 2), ((Real.cos t) ^ n - (dieChar k t) ^ m) ^ 2) ≤
      430000 / ((m : ℝ) ^ 2 * Real.sqrt τ2) := by
    have hden : 0 < (m : ℝ) ^ 2 * Real.sqrt τ2 := by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hV_pos : 0 < V := by dsimp [V]; nlinarith
      have hτ2_pos : 0 < τ2 := by dsimp [τ2]; positivity
      positivity
    have hcomb :
        300000 / ((m : ℝ) ^ 2 * Real.sqrt τ2) +
          2 * (2048 / ((m : ℝ) ^ 2 * Real.sqrt τ2) +
            60000 / ((m : ℝ) ^ 2 * Real.sqrt τ2) +
            1000 / ((m : ℝ) ^ 2 * Real.sqrt τ2)) ≤
        430000 / ((m : ℝ) ^ 2 * Real.sqrt τ2) := by
      rw [← add_div, ← add_div, mul_div_assoc', ← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) hden.le
    linarith
  have h2pi : 2 / Real.pi ≤ 1 := by
    rw [div_le_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hnn : 0 ≤ (∫ t in (0 : ℝ)..(1 / (2 * (k : ℝ))), ((Real.cos t) ^ n - (dieChar k t) ^ m) ^ 2) +
      (∫ t in (1 / (2 * (k : ℝ)))..(Real.pi / 2), ((Real.cos t) ^ n - (dieChar k t) ^ m) ^ 2) := by
    have h1 := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume)
      (by positivity : (0 : ℝ) ≤ 1 / (2 * (k : ℝ)))
      (fun t _ => sq_nonneg ((Real.cos t) ^ n - (dieChar k t) ^ m))
    have hab : 1 / (2 * (k : ℝ)) ≤ Real.pi / 2 := by
      have : 1 / (2 * (k : ℝ)) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 4 ≤ 2 * k))
      linarith [Real.pi_gt_three]
    have h2 := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hab
      (fun t _ => sq_nonneg ((Real.cos t) ^ n - (dieChar k t) ^ m))
    linarith
  calc
    (2 / Real.pi) *
        ((∫ t in (0 : ℝ)..(1 / (2 * (k : ℝ))), ((Real.cos t) ^ n - (dieChar k t) ^ m) ^ 2) +
          (∫ t in (1 / (2 * (k : ℝ)))..(Real.pi / 2), ((Real.cos t) ^ n - (dieChar k t) ^ m) ^ 2))
        ≤ 1 * (430000 / ((m : ℝ) ^ 2 * Real.sqrt τ2)) :=
          mul_le_mul h2pi hsum_int hnn (by norm_num)
    _ = 430000 / ((m : ℝ) ^ 2 * Real.sqrt τ2) := one_mul _

/-! ### Section 5: Chebyshev + Cauchy-Schwarz and final theorem -/

private lemma tvDist_le_one (n m k : ℕ) (hk : 1 ≤ k) :
    tvDist (coinPMF n) (diePMF m k) ≤ 1 := by
  unfold tvDist
  have hsum_abs : Summable (fun z : ℤ => |coinPMF n z - diePMF m k z|) :=
    summable_of_abs_bound (max (n : ℤ) ((m : ℤ) * (2 * (k : ℤ) - 1))) (fun z hz => by
      rw [coinPMF_support n z (lt_of_le_of_lt (le_max_left _ _) hz),
        diePMF_support m k hk z (lt_of_le_of_lt (le_max_right _ _) hz), sub_self, abs_zero])
  have hle : ∑' z : ℤ, |coinPMF n z - diePMF m k z| ≤
      ∑' z : ℤ, (coinPMF n z + diePMF m k z) := by
    refine hsum_abs.tsum_le_tsum (fun z => ?_)
      ((coinPMF_summable n).add (diePMF_summable m k hk))
    calc
      |coinPMF n z - diePMF m k z| ≤ |coinPMF n z| + |diePMF m k z| := abs_sub _ _
      _ = coinPMF n z + diePMF m k z := by
            rw [abs_of_nonneg (coinPMF_nonneg n z), abs_of_nonneg (diePMF_nonneg m k hk z)]
  rw [(coinPMF_summable n).tsum_add (diePMF_summable m k hk), coinPMF_tsum n,
    diePMF_tsum m k hk] at hle
  linarith

private lemma sq_sum_le_card_mul_sum_sq_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  have hexpand : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2) - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        (s.card : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
      intro i _
      have : ∀ j ∈ s, (f i - f j) ^ 2 = (f i) ^ 2 - (2 * f i) * f j + (f j) ^ 2 := by
        intro j _; ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : ∑ i ∈ s, 2 * f i * ∑ j ∈ s, f j = 2 * (∑ i ∈ s, f i) ^ 2 := by
      rw [← Finset.sum_mul]
      have : ∑ i ∈ s, 2 * f i = 2 * ∑ i ∈ s, f i := (Finset.mul_sum s f 2).symm
      rw [this, sq]
      ring
    rw [hmid]
    ring
  linarith

private lemma tvDist_uniform_bound_ge_two {m k n : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k)
    (hpar : n % 2 = m % 2)
    (hvar : |(n : ℝ) - (m : ℝ) * ((4 * (k : ℝ) ^ 2 - 1) / 3)| ≤ (4 * (k : ℝ) ^ 2 - 1) / 3) :
    tvDist (coinPMF n) (diePMF m k) ≤ 600 / Real.sqrt (m : ℝ) := by
  set V : ℝ := (4 * (k : ℝ) ^ 2 - 1) / 3
  set τ2 : ℝ := (m : ℝ) * V
  set τ : ℝ := Real.sqrt τ2
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_ne : (m : ℝ) ≠ 0 := by linarith
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hV_ge5 : 5 ≤ V := by dsimp [V]; nlinarith
  have hτ2_ge10 : 10 ≤ τ2 := by dsimp [τ2]; nlinarith
  have hτ2_pos : 0 < τ2 := by linarith
  have hτ_pos : 0 < τ := Real.sqrt_pos.mpr hτ2_pos
  have hsqm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hsqm_ge1 : 1 ≤ Real.sqrt (m : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hτm_ge4 : 4 ≤ τ * Real.sqrt (m : ℝ) := by
    have hsq : (4 : ℝ) ^ 2 ≤ (τ * Real.sqrt (m : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hτ2_pos.le, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ (m : ℝ))]
      nlinarith
    nlinarith [mul_nonneg hτ_pos.le hsqm_pos.le]
  set R : ℕ := Nat.ceil (τ * Real.sqrt (m : ℝ))
  have hR_ge : τ * Real.sqrt (m : ℝ) ≤ (R : ℝ) := Nat.le_ceil _
  have hR_le : (R : ℝ) ≤ τ * Real.sqrt (m : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith
  set B : ℤ := max (max (n : ℤ) ((m : ℤ) * (2 * (k : ℤ) - 1))) (R : ℤ)
  set S_all : Finset ℤ := Finset.Icc (-B) B
  set S_in : Finset ℤ := Finset.Icc (-(R : ℤ)) (R : ℤ)
  have hsub : S_in ⊆ S_all := by
    intro z hz
    simp only [S_in, S_all, Finset.mem_Icc] at hz ⊢
    have hRB : (R : ℤ) ≤ B := le_max_right _ _
    omega
  have hsupp_d : ∀ z : ℤ, B < |z| → |coinPMF n z - diePMF m k z| = 0 := by
    intro z hz
    have h1 : (n : ℤ) < |z| := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hz
    have h2 : (m : ℤ) * (2 * (k : ℤ) - 1) < |z| :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hz
    rw [coinPMF_support n z h1, diePMF_support m k (by omega) z h2, sub_self, abs_zero]
  have htsum_eq : ∑' z : ℤ, |coinPMF n z - diePMF m k z| =
      (∑ z ∈ S_in, |coinPMF n z - diePMF m k z|) +
        ∑ z ∈ S_all \ S_in, |coinPMF n z - diePMF m k z| := by
    rw [tsum_eq_sum_Icc_of_abs_bound B hsupp_d, ← Finset.sum_sdiff hsub, add_comm]
  -- Bulk bound via Cauchy-Schwarz + Parseval
  have hcard : (S_in.card : ℝ) ≤ 3 * τ * Real.sqrt (m : ℝ) := by
    have hc : S_in.card = 2 * R + 1 := by
      simp only [S_in, Int.card_Icc]
      omega
    rw [hc]
    push_cast
    linarith
  have hsum_sq_in : ∑ z ∈ S_in, |coinPMF n z - diePMF m k z| ^ 2 ≤
      430000 / ((m : ℝ) ^ 2 * τ) := by
    have hsumm : Summable (fun z : ℤ => (coinPMF n z - diePMF m k z) ^ 2) :=
      summable_of_abs_bound B (fun z hz => by
        have h0 := hsupp_d z hz
        rw [abs_eq_zero] at h0
        rw [h0]; ring)
    have hle_tsum : ∑ z ∈ S_in, (coinPMF n z - diePMF m k z) ^ 2 ≤
        ∑' z : ℤ, (coinPMF n z - diePMF m k z) ^ 2 :=
      hsumm.sum_le_tsum S_in (fun z _ => sq_nonneg _)
    simp_rw [sq_abs]
    exact le_trans hle_tsum (l2_bound_main hm hk hpar hvar)
  have hbulk_sq : (∑ z ∈ S_in, |coinPMF n z - diePMF m k z|) ^ 2 ≤
      (1140 : ℝ) ^ 2 / (m : ℝ) := by
    have hcs := sq_sum_le_card_mul_sum_sq_real S_in
      (fun z : ℤ => |coinPMF n z - diePMF m k z|)
    have h1 : (S_in.card : ℝ) * ∑ z ∈ S_in, |coinPMF n z - diePMF m k z| ^ 2 ≤
        (3 * τ * Real.sqrt (m : ℝ)) * (430000 / ((m : ℝ) ^ 2 * τ)) :=
      mul_le_mul hcard hsum_sq_in (Finset.sum_nonneg (fun z _ => sq_nonneg _)) (by positivity)
    have h2 : (3 * τ * Real.sqrt (m : ℝ)) * (430000 / ((m : ℝ) ^ 2 * τ)) =
        1290000 / ((m : ℝ) * Real.sqrt (m : ℝ)) := by
      have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (by linarith)
      field_simp [hτ_pos.ne', hsqm_pos.ne', hm_ne]
      nlinarith
    have h3 : 1290000 / ((m : ℝ) * Real.sqrt (m : ℝ)) ≤ (1140 : ℝ) ^ 2 / (m : ℝ) := by
      have hden : (m : ℝ) ≤ (m : ℝ) * Real.sqrt (m : ℝ) := by nlinarith
      exact le_trans (div_le_div_of_nonneg_left (by norm_num) (by linarith) hden)
        (div_le_div_of_nonneg_right (by norm_num) (by linarith))
    exact le_trans hcs (le_trans h1 (by rw [h2]; exact h3))
  have hbulk : ∑ z ∈ S_in, |coinPMF n z - diePMF m k z| ≤ 1140 / Real.sqrt (m : ℝ) := by
    have hnn : 0 ≤ ∑ z ∈ S_in, |coinPMF n z - diePMF m k z| :=
      Finset.sum_nonneg (fun z _ => abs_nonneg _)
    have hsq : (∑ z ∈ S_in, |coinPMF n z - diePMF m k z|) ^ 2 ≤ (1140 / Real.sqrt (m : ℝ)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ (m : ℝ))]
      exact hbulk_sq
    nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1140) hsqm_pos.le]
  -- Tail bound via Chebyshev
  have htail : ∑ z ∈ S_all \ S_in, |coinPMF n z - diePMF m k z| ≤
      (5 / 2) / Real.sqrt (m : ℝ) := by
    have hterm : ∀ z ∈ S_all \ S_in,
        |coinPMF n z - diePMF m k z| ≤
          ((z : ℝ) ^ 2 * coinPMF n z + (z : ℝ) ^ 2 * diePMF m k z) / (R : ℝ) ^ 2 := by
      intro z hz
      rw [Finset.mem_sdiff] at hz
      have hR_lt : (R : ℤ) < |z| := by
        simp only [S_in, Finset.mem_Icc] at hz
        by_contra hle
        apply hz.2
        rw [not_lt, abs_le] at hle
        exact hle
      have hR2_le : (R : ℝ) ^ 2 ≤ (z : ℝ) ^ 2 := by
        have h1 : (R : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast hR_lt.le
        rw [← sq_abs (z : ℝ)]
        exact sq_le_sq' (by linarith) h1
      have htri : |coinPMF n z - diePMF m k z| ≤ coinPMF n z + diePMF m k z := by
        calc
          |coinPMF n z - diePMF m k z| ≤ |coinPMF n z| + |diePMF m k z| := abs_sub _ _
          _ = coinPMF n z + diePMF m k z := by
                rw [abs_of_nonneg (coinPMF_nonneg n z),
                  abs_of_nonneg (diePMF_nonneg m k (by omega) z)]
      rw [le_div_iff₀ (sq_pos_of_pos hR_pos)]
      have hsum_nn : 0 ≤ coinPMF n z + diePMF m k z :=
        add_nonneg (coinPMF_nonneg n z) (diePMF_nonneg m k (by omega) z)
      calc
        |coinPMF n z - diePMF m k z| * (R : ℝ) ^ 2
            ≤ (coinPMF n z + diePMF m k z) * (z : ℝ) ^ 2 :=
              mul_le_mul htri hR2_le (sq_nonneg _) hsum_nn
        _ = (z : ℝ) ^ 2 * coinPMF n z + (z : ℝ) ^ 2 * diePMF m k z := by ring
    have hsum1 : ∑ z ∈ S_all \ S_in, |coinPMF n z - diePMF m k z| ≤
        ((∑ z ∈ S_all \ S_in, (z : ℝ) ^ 2 * coinPMF n z) +
          ∑ z ∈ S_all \ S_in, (z : ℝ) ^ 2 * diePMF m k z) / (R : ℝ) ^ 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_le_sum hterm
    have hsc : Summable (fun z : ℤ => (z : ℝ) ^ 2 * coinPMF n z) :=
      summable_of_abs_bound n (fun z hz => by rw [coinPMF_support n z hz, mul_zero])
    have hsd : Summable (fun z : ℤ => (z : ℝ) ^ 2 * diePMF m k z) :=
      summable_of_abs_bound ((m : ℤ) * (2 * (k : ℤ) - 1))
        (fun z hz => by rw [diePMF_support m k (by omega) z hz, mul_zero])
    have hle_c : ∑ z ∈ S_all \ S_in, (z : ℝ) ^ 2 * coinPMF n z ≤ (n : ℝ) := by
      rw [← coinPMF_variance n]
      exact hsc.sum_le_tsum _ (fun z _ => mul_nonneg (sq_nonneg _) (coinPMF_nonneg n z))
    have hle_d : ∑ z ∈ S_all \ S_in, (z : ℝ) ^ 2 * diePMF m k z ≤ τ2 := by
      have hv := diePMF_variance m k (by omega)
      have hτ2_eq : τ2 = (m : ℝ) * (4 * (k : ℝ) ^ 2 - 1) / 3 := by dsimp [τ2, V]; ring
      rw [hτ2_eq, ← hv]
      exact hsd.sum_le_tsum _ (fun z _ => mul_nonneg (sq_nonneg _) (diePMF_nonneg m k (by omega) z))
    have hn_hi : (n : ℝ) ≤ (3 / 2) * τ2 := by
      have h2 := (abs_le.mp hvar).2
      dsimp [τ2, V] at *
      nlinarith
    have hR2 : (m : ℝ) * τ2 ≤ (R : ℝ) ^ 2 := by
      have hsq : (τ * Real.sqrt (m : ℝ)) ^ 2 ≤ (R : ℝ) ^ 2 :=
        sq_le_sq' (by linarith) hR_ge
      rw [mul_pow, Real.sq_sqrt hτ2_pos.le, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ (m : ℝ))] at hsq
      linarith
    calc
      ∑ z ∈ S_all \ S_in, |coinPMF n z - diePMF m k z|
          ≤ ((n : ℝ) + τ2) / (R : ℝ) ^ 2 :=
            le_trans hsum1 (div_le_div_of_nonneg_right (add_le_add hle_c hle_d) (sq_nonneg _))
      _ ≤ ((5 / 2) * τ2) / ((m : ℝ) * τ2) :=
            div_le_div₀ (by positivity) (by linarith) (by positivity) hR2
      _ = (5 / 2) / (m : ℝ) := by field_simp [hτ2_pos.ne', hm_ne]
      _ ≤ (5 / 2) / Real.sqrt (m : ℝ) := by
            have hsqm_le_m : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
              nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ (m : ℝ))]
            exact div_le_div_of_nonneg_left (by norm_num) hsqm_pos hsqm_le_m
  unfold tvDist
  rw [htsum_eq]
  have htot : (1 / 2 : ℝ) * (1140 / Real.sqrt (m : ℝ) + (5 / 2) / Real.sqrt (m : ℝ)) ≤
      600 / Real.sqrt (m : ℝ) := by
    rw [← add_div, mul_div_assoc']
    exact div_le_div_of_nonneg_right (by norm_num) hsqm_pos.le
  linarith

private lemma tvDist_uniform_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ m k n : ℕ, 1 ≤ m → 1 ≤ k → n % 2 = m % 2 →
      |(n : ℝ) - (m : ℝ) * (4 * (k : ℝ) ^ 2 - 1) / 3| ≤ (4 * (k : ℝ) ^ 2 - 1) / 3 →
      tvDist (coinPMF n) (diePMF m k) ≤ C / Real.sqrt (m : ℝ) := by
  refine ⟨600, by norm_num, ?_⟩
  intro m k n hm hk hpar hvar
  by_cases hm1 : m = 1
  · subst hm1
    simp only [Nat.cast_one, Real.sqrt_one, div_one]
    exact le_trans (tvDist_le_one n 1 k hk) (by norm_num)
  · have hm2 : 2 ≤ m := by omega
    by_cases hk1 : k = 1
    · subst hk1
      have hvar' : |(n : ℝ) - (m : ℝ)| ≤ 1 := by
        norm_num at hvar
        exact hvar
      have hnm : n = m := by
        rcases abs_le.mp hvar' with ⟨h1, h2⟩
        have h1' : (m : ℤ) - 1 ≤ (n : ℤ) := by exact_mod_cast (by linarith : (m : ℝ) - 1 ≤ (n : ℝ))
        have h2' : (n : ℤ) ≤ (m : ℤ) + 1 := by exact_mod_cast (by linarith : (n : ℝ) ≤ (m : ℝ) + 1)
        omega
      subst hnm
      have hzero : tvDist (coinPMF n) (diePMF n 1) = 0 := by
        unfold tvDist
        simp [diePMF_one]
      rw [hzero]
      positivity
    · have hk2 : 2 ≤ k := by omega
      have hvar' : |(n : ℝ) - (m : ℝ) * ((4 * (k : ℝ) ^ 2 - 1) / 3)| ≤
          (4 * (k : ℝ) ^ 2 - 1) / 3 := by
        simpa [mul_div_assoc] using hvar
      exact tvDist_uniform_bound_ge_two hm2 hk2 hpar hvar'

end OMA.P_mo_293020

theorem OMA.solution : type_of% @OMA.S_mo_293020.main :=
  ⟨OMA.P_mo_293020.parity_obstruction,
   OMA.P_mo_293020.coinPMF_variance,
   OMA.P_mo_293020.diePMF_variance,
   OMA.P_mo_293020.tvDist_uniform_bound⟩
