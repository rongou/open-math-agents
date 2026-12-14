import OMAReductions.R_mse_5133875_R1

/-!
Proof of hypothesis H1 of reduction mse-5133875.R1:
Fourier tail estimate for polynomials in e and pi.
Credit: @RiverMint78
-/

namespace Mse5133875R1H1Proof

open scoped BigOperators Real
open Finset Filter Topology Complex MeasureTheory Set OMA.S_mse_5133875

/-! ### Part 1: Newton forward differences and generating series for Q(n) -/

private def coeffA (n k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * ((k + 1 - j : ℕ) : ℝ) ^ n

private def fwdDiff : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f, a => f a
  | k + 1, f, a => fwdDiff k f (a + 1) - fwdDiff k f a

private lemma fwdDiff_step (k : ℕ) (f : ℕ → ℝ) (a : ℕ) :
    fwdDiff (k + 1) f a = fwdDiff k (fun i => f (i + 1) - f i) a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    change fwdDiff (k + 1) f (a + 1) - fwdDiff (k + 1) f a =
      fwdDiff k (fun i => f (i + 1) - f i) (a + 1) - fwdDiff k (fun i => f (i + 1) - f i) a
    rw [ih (a + 1), ih a]

private lemma fwdDiff_zero (k : ℕ) (a : ℕ) :
    fwdDiff k (fun _ => (0 : ℝ)) a = 0 := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp [fwdDiff, ih]

private lemma fwdDiff_add (k : ℕ) (f g : ℕ → ℝ) (a : ℕ) :
    fwdDiff k (fun i => f i + g i) a = fwdDiff k f a + fwdDiff k g a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    change (fwdDiff k (fun i => f i + g i) (a + 1) - fwdDiff k (fun i => f i + g i) a) =
      (fwdDiff k f (a + 1) - fwdDiff k f a) + (fwdDiff k g (a + 1) - fwdDiff k g a)
    rw [ih (a + 1), ih a]
    ring

private lemma fwdDiff_const_mul (k : ℕ) (c : ℝ) (f : ℕ → ℝ) (a : ℕ) :
    fwdDiff k (fun i => c * f i) a = c * fwdDiff k f a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    change (fwdDiff k (fun i => c * f i) (a + 1) - fwdDiff k (fun i => c * f i) a) =
      c * (fwdDiff k f (a + 1) - fwdDiff k f a)
    rw [ih (a + 1), ih a]
    ring

private lemma fwdDiff_finset_sum {ι : Type*} (s : Finset ι) (k : ℕ) (g : ι → ℕ → ℝ) (a : ℕ) :
    fwdDiff k (fun i => ∑ m ∈ s, g m i) a = ∑ m ∈ s, fwdDiff k (g m) a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [fwdDiff_zero]
  | @insert m₀ s hm₀ ihs =>
    simp_rw [Finset.sum_insert hm₀]
    rw [fwdDiff_add, ihs]

private lemma fwdDiff_eq_alternating_sum (k : ℕ) (f : ℕ → ℝ) (a : ℕ) :
    fwdDiff k f a =
      ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - i) * (k.choose i : ℝ) * f (a + i) := by
  induction k generalizing a with
  | zero => simp [fwdDiff]
  | succ k ih =>
    change fwdDiff k f (a + 1) - fwdDiff k f a =
      ∑ i ∈ Finset.range (k + 2), (-1 : ℝ) ^ (k + 1 - i) * ((k + 1).choose i : ℝ) * f (a + i)
    rw [ih (a + 1), ih a]
    have hlhs2 :
        ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - i) * (k.choose i : ℝ) * f (a + i) =
        (∑ x ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - x) * -(k.choose (x + 1) : ℝ) * f (a + (x + 1))) +
          (-1 : ℝ) ^ k * f a := by
      rw [Finset.sum_range_succ' _ k]
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero]
      congr 1
      rw [Finset.sum_range_succ _ k]
      simp only [Nat.choose_succ_self, Nat.cast_zero, neg_zero, mul_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxk : x < k := Finset.mem_range.mp hx
      rw [show k - x = (k - (x + 1)) + 1 by omega, pow_succ]
      ring
    have hrhs :
        ∑ i ∈ Finset.range (k + 2), (-1 : ℝ) ^ (k + 1 - i) * ((k + 1).choose i : ℝ) * f (a + i) =
        (∑ x ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - x) * ((k + 1).choose (x + 1) : ℝ) * f (a + (x + 1))) +
          (-1 : ℝ) ^ (k + 1) * f a := by
      rw [Finset.sum_range_succ' _ (k + 1)]
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero,
        Nat.succ_sub_succ_eq_sub]
    rw [hlhs2, hrhs]
    have hcomb :
        (∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - i) * (k.choose i : ℝ) * f (a + 1 + i)) -
        (∑ x ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - x) * -(k.choose (x + 1) : ℝ) * f (a + (x + 1))) =
        ∑ x ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - x) * ((k + 1).choose (x + 1) : ℝ) * f (a + (x + 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [show a + 1 + x = a + (x + 1) by omega, Nat.choose_succ_succ k x]
      push_cast
      ring
    have h0 : -((-1 : ℝ) ^ k * f a) = (-1 : ℝ) ^ (k + 1) * f a := by
      rw [pow_succ]
      ring
    linarith [hcomb, h0]

private lemma fwdDiff_zero_eq_coeffA (n k : ℕ) :
    fwdDiff k (fun i => ((i + 1 : ℕ) : ℝ) ^ n) 0 = coeffA n k := by
  rw [fwdDiff_eq_alternating_sum, coeffA, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [Nat.add_sub_cancel]
  rw [Nat.sub_sub_self hik, Nat.choose_symm hik, zero_add]
  rw [show k - i + 1 = k + 1 - i by omega]

private lemma fwdDiff_pow_eq_zero :
    ∀ (n k a : ℕ), n < k → fwdDiff k (fun i => ((i + 1 : ℕ) : ℝ) ^ n) a = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k a hnk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [fwdDiff_step]
    have hdiff : (fun i : ℕ => ((i + 1 + 1 : ℕ) : ℝ) ^ n - ((i + 1 : ℕ) : ℝ) ^ n) =
        fun i : ℕ => ∑ m ∈ Finset.range n, (n.choose m : ℝ) * ((i + 1 : ℕ) : ℝ) ^ m := by
      ext i
      have hb := add_pow (((i + 1 : ℕ) : ℝ)) 1 n
      rw [Finset.sum_range_succ] at hb
      simp only [Nat.choose_self, Nat.cast_one, one_pow, mul_one] at hb
      have hcast : (((i + 1 + 1 : ℕ) : ℝ)) = ((i + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast, hb]
      have hsum :
          ∑ x ∈ Finset.range n, ((i + 1 : ℕ) : ℝ) ^ x * (n.choose x : ℝ) =
          ∑ m ∈ Finset.range n, (n.choose m : ℝ) * ((i + 1 : ℕ) : ℝ) ^ m :=
        Finset.sum_congr rfl fun m _ => mul_comm _ _
      linarith
    rw [hdiff, fwdDiff_finset_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hmn : m < n := Finset.mem_range.mp hm
    rw [fwdDiff_const_mul, ih m hmn k' a (by omega), mul_zero]

private lemma newton_forward_eval (t : ℕ) (f : ℕ → ℝ) (a : ℕ) :
    f (a + t) = ∑ k ∈ Finset.range (t + 1), (t.choose k : ℝ) * fwdDiff k f a := by
  induction t generalizing a with
  | zero => simp [fwdDiff]
  | succ t ih =>
    rw [show a + (t + 1) = (a + 1) + t by omega, ih (a + 1)]
    have hstep : ∀ k : ℕ, fwdDiff k f (a + 1) = fwdDiff k f a + fwdDiff (k + 1) f a := by
      intro k
      simp [fwdDiff]
    simp_rw [hstep, mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' _ (t + 1)]
    rw [Finset.sum_range_succ' _ t]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
    have hextra :
        ∑ x ∈ Finset.range t, (t.choose (x + 1) : ℝ) * fwdDiff (x + 1) f a =
        ∑ x ∈ Finset.range (t + 1), (t.choose (x + 1) : ℝ) * fwdDiff (x + 1) f a := by
      rw [Finset.sum_range_succ _ t]
      simp
    rw [hextra]
    have hpas :
        (∑ x ∈ Finset.range (t + 1), (t.choose (x + 1) : ℝ) * fwdDiff (x + 1) f a) +
        (∑ x ∈ Finset.range (t + 1), (t.choose x : ℝ) * fwdDiff (x + 1) f a) =
        ∑ x ∈ Finset.range (t + 1), ((t + 1).choose (x + 1) : ℝ) * fwdDiff (x + 1) f a := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Nat.choose_succ_succ t x]
      push_cast
      ring
    linarith [hpas]

private lemma pow_eq_sum_choose_coeffA (n t : ℕ) :
    ((t + 1 : ℕ) : ℝ) ^ n = ∑ k ∈ Finset.range (n + 1), (t.choose k : ℝ) * coeffA n k := by
  let f : ℕ → ℝ := fun i => ((i + 1 : ℕ) : ℝ) ^ n
  have h1 : ((t + 1 : ℕ) : ℝ) ^ n = f (0 + t) := by simp [f]
  rw [h1, newton_forward_eval t f 0]
  have hsub1 : ∑ k ∈ Finset.range (t + 1), (t.choose k : ℝ) * fwdDiff k f 0 =
      ∑ k ∈ Finset.range (max t n + 1), (t.choose k : ℝ) * fwdDiff k f 0 := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hkt => ?_
    have htk : t < k := by simp only [Finset.mem_range, not_lt] at hkt; omega
    simp [Nat.choose_eq_zero_of_lt htk]
  have hsub2 : ∑ k ∈ Finset.range (n + 1), (t.choose k : ℝ) * fwdDiff k f 0 =
      ∑ k ∈ Finset.range (max t n + 1), (t.choose k : ℝ) * fwdDiff k f 0 := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hkn => ?_
    have hnk : n < k := by simp only [Finset.mem_range, not_lt] at hkn; omega
    dsimp only [f]
    rw [fwdDiff_pow_eq_zero n k 0 hnk, mul_zero]
  rw [hsub1, ← hsub2]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fwdDiff_zero_eq_coeffA]

private lemma two_mul_exp_neg_one_lt_one : 2 * Real.exp (-1) < 1 := by
  have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  rw [Real.exp_neg]
  exact (mul_inv_lt_iff₀ (Real.exp_pos 1)).mpr (by linarith)

private lemma summable_choose_mul_exp (k : ℕ) :
    Summable (fun t : ℕ => (t.choose k : ℝ) * Real.exp (-((t + 1 : ℕ) : ℝ))) := by
  have hr0 : 0 ≤ 2 * Real.exp (-1) := by positivity
  have hmaj : Summable (fun t : ℕ => Real.exp (-1) * (2 * Real.exp (-1)) ^ t) :=
    (hasSum_geometric_of_lt_one hr0 two_mul_exp_neg_one_lt_one).summable.mul_left _
  refine Summable.of_nonneg_of_le (fun t => by positivity) (fun t => ?_) hmaj
  have hch : (t.choose k : ℝ) ≤ (2 : ℝ) ^ t := by
    exact_mod_cast t.choose_le_two_pow k
  have hexp : Real.exp (-((t + 1 : ℕ) : ℝ)) = Real.exp (-1) * Real.exp (-1) ^ t := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp, mul_pow]
  calc
    (t.choose k : ℝ) * (Real.exp (-1) * Real.exp (-1) ^ t)
      ≤ (2 : ℝ) ^ t * (Real.exp (-1) * Real.exp (-1) ^ t) :=
        mul_le_mul_of_nonneg_right hch (by positivity)
    _ = Real.exp (-1) * ((2 : ℝ) ^ t * Real.exp (-1) ^ t) := by ring

private lemma hasSum_choose_mul_exp (k : ℕ) :
    HasSum (fun t : ℕ => (t.choose k : ℝ) * Real.exp (-((t + 1 : ℕ) : ℝ)))
      ((1 / (Real.exp 1 - 1)) ^ (k + 1)) := by
  have he1 : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))
  have hr0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  have hr1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  induction k with
  | zero =>
    have hfun : (fun t : ℕ => (t.choose 0 : ℝ) * Real.exp (-((t + 1 : ℕ) : ℝ))) =
        fun t : ℕ => Real.exp (-1) * Real.exp (-1) ^ t := by
      ext t
      rw [Nat.choose_zero_right, Nat.cast_one, one_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [hfun, pow_one]
    have hg := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (Real.exp (-1))
    have hval : Real.exp (-1) * (1 - Real.exp (-1))⁻¹ = 1 / (Real.exp 1 - 1) := by
      rw [Real.exp_neg]
      have hpos : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      field_simp [he1.ne', hpos]
    rwa [hval] at hg
  | succ k ih =>
    have hs := summable_choose_mul_exp (k + 1)
    refine hs.hasSum_iff.mpr ?_
    let S := ∑' t : ℕ, (t.choose (k + 1) : ℝ) * Real.exp (-((t + 1 : ℕ) : ℝ))
    change S = (1 / (Real.exp 1 - 1)) ^ (k + 2)
    have hshift : S = ∑' t : ℕ, ((t + 1).choose (k + 1) : ℝ) * Real.exp (-((t + 2 : ℕ) : ℝ)) := by
      dsimp only [S]
      rw [hs.tsum_eq_zero_add]
      simp only [Nat.choose_zero_succ, Nat.cast_zero, zero_mul, zero_add]
    have hpas : (fun t : ℕ => ((t + 1).choose (k + 1) : ℝ) * Real.exp (-((t + 2 : ℕ) : ℝ))) =
        fun t : ℕ => Real.exp (-1) *
          ((t.choose (k + 1) : ℝ) * Real.exp (-((t + 1 : ℕ) : ℝ)) +
           (t.choose k : ℝ) * Real.exp (-((t + 1 : ℕ) : ℝ))) := by
      ext t
      rw [Nat.choose_succ_succ t k]
      have hexp : Real.exp (-((t + 2 : ℕ) : ℝ)) = Real.exp (-1) * Real.exp (-((t + 1 : ℕ) : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp]
      push_cast
      ring
    have hadd :
        ∑' t : ℕ, ((t + 1).choose (k + 1) : ℝ) * Real.exp (-((t + 2 : ℕ) : ℝ)) =
          Real.exp (-1) * (S + (1 / (Real.exp 1 - 1)) ^ (k + 1)) := by
      rw [hpas, tsum_mul_left, hs.tsum_add ih.summable, ih.tsum_eq]
    have heq : (1 - Real.exp (-1)) * S = Real.exp (-1) * (1 / (Real.exp 1 - 1)) ^ (k + 1) := by
      linarith [hshift, hadd]
    have hpos : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    have h1m : 1 - Real.exp (-1) = (Real.exp 1 - 1) / Real.exp 1 := by
      rw [Real.exp_neg]
      field_simp [hpos]
    rw [h1m, Real.exp_neg] at heq
    have hne : (Real.exp 1 - 1) / Real.exp 1 ≠ 0 := div_ne_zero he1.ne' hpos
    apply mul_left_cancel₀ hne
    rw [heq, pow_succ (1 / (Real.exp 1 - 1)) (k + 1)]
    field_simp [he1.ne', hpos]

private lemma Q_div_exp_sub_one_eq_tsum (n : ℕ) :
    Q n / (Real.exp 1 - 1) ^ (n + 1) =
      (∑' t : ℕ, ((t + 1 : ℕ) : ℝ) ^ n * Real.exp (-((t + 1 : ℕ) : ℝ))) - n.factorial := by
  have he1 : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))
  have hterm : (fun t : ℕ => ((t + 1 : ℕ) : ℝ) ^ n * Real.exp (-((t + 1 : ℕ) : ℝ))) =
      fun t : ℕ => ∑ k ∈ Finset.range (n + 1),
        coeffA n k * ((t.choose k : ℝ) * Real.exp (-((t + 1 : ℕ) : ℝ))) := by
    ext t
    rw [pow_eq_sum_choose_coeffA n t, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hhas : HasSum (fun t : ℕ => ((t + 1 : ℕ) : ℝ) ^ n * Real.exp (-((t + 1 : ℕ) : ℝ)))
      (∑ k ∈ Finset.range (n + 1), coeffA n k * (1 / (Real.exp 1 - 1)) ^ (k + 1)) := by
    rw [hterm]
    exact hasSum_sum fun k _ => (hasSum_choose_mul_exp k).mul_left (coeffA n k)
  rw [hhas.tsum_eq]
  unfold Q
  have hsum_eq :
      (∑ k ∈ Finset.range (n + 1), (Real.exp 1 - 1) ^ (n - k) * coeffA n k) /
        (Real.exp 1 - 1) ^ (n + 1) =
      ∑ k ∈ Finset.range (n + 1), coeffA n k * (1 / (Real.exp 1 - 1)) ^ (k + 1) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : (Real.exp 1 - 1) ^ (n + 1) =
        (Real.exp 1 - 1) ^ (n - k) * (Real.exp 1 - 1) ^ (k + 1) := by
      rw [← pow_add, show n - k + (k + 1) = n + 1 by omega]
    rw [hpow, one_div_pow]
    field_simp [he1.ne']
  have hQ_rw :
      (-(Real.exp 1 - 1) ^ (n + 1) * (n.factorial : ℝ) +
        ∑ k ∈ Finset.range (n + 1),
          (Real.exp 1 - 1) ^ (n - k) *
            ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * ((k + 1 - j : ℕ) : ℝ) ^ n) /
        (Real.exp 1 - 1) ^ (n + 1) =
      -(n.factorial : ℝ) +
        (∑ k ∈ Finset.range (n + 1), (Real.exp 1 - 1) ^ (n - k) * coeffA n k) /
          (Real.exp 1 - 1) ^ (n + 1) := by
    rw [add_div]
    congr 1
    have hne : (Real.exp 1 - 1) ^ (n + 1) ≠ 0 := pow_ne_zero _ he1.ne'
    field_simp [hne]
  rw [hQ_rw, hsum_eq]
  ring

/-! ### Part 2: Explicit antiderivative and Fourier series on UnitAddCircle -/

private noncomputable def freqC (j : ℤ) : ℂ :=
  1 + 2 * Real.pi * Complex.I * j

private lemma freqC_re (j : ℤ) : (freqC j).re = 1 := by
  simp [freqC, mul_assoc]

private lemma freqC_im (j : ℤ) : (freqC j).im = 2 * Real.pi * j := by
  simp [freqC, mul_assoc]

private lemma freqC_ne_zero (j : ℤ) : freqC j ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp [freqC_re] at hre

private noncomputable def antideriv (n : ℕ) (c : ℂ) (x : ℝ) : ℂ :=
  -Complex.exp (-c * x) * ∑ r ∈ Finset.range (n + 1),
    ((n.factorial : ℂ) / ((r.factorial : ℂ) * c ^ (n + 1 - r))) * (x : ℂ) ^ r

private lemma hasDerivAt_antideriv (n : ℕ) {c : ℂ} (hc : c ≠ 0) (x : ℝ) :
    HasDerivAt (antideriv n c) ((x : ℂ) ^ n * Complex.exp (-c * x)) x := by
  let S : ℝ → ℂ := fun y => ∑ r ∈ Finset.range (n + 1),
    ((n.factorial : ℂ) / ((r.factorial : ℂ) * c ^ (n + 1 - r))) * (y : ℂ) ^ r
  have hlin : HasDerivAt (fun y : ℝ => -c * (y : ℂ)) (-c * 1) x :=
    ((hasDerivAt_id x).ofReal_comp).const_mul (-c)
  have hexp_val : -(Complex.exp (-c * (x : ℂ)) * (-c * 1)) = Complex.exp (-c * (x : ℂ)) * c := by
    ring
  have hexp : HasDerivAt (fun y : ℝ => -Complex.exp (-c * (y : ℂ))) (Complex.exp (-c * (x : ℂ)) * c) x :=
    hexp_val ▸ hlin.cexp.neg
  have hpow : ∀ r : ℕ, HasDerivAt (fun y : ℝ => ((n.factorial : ℂ) / ((r.factorial : ℂ) * c ^ (n + 1 - r))) * (y : ℂ) ^ r)
      (((n.factorial : ℂ) / ((r.factorial : ℂ) * c ^ (n + 1 - r))) * ((r : ℂ) * (x : ℂ) ^ (r - 1) * 1)) x := by
    intro r
    exact (((hasDerivAt_id x).ofReal_comp).pow r).const_mul _
  have hS : HasDerivAt S
      (∑ r ∈ Finset.range (n + 1),
        ((n.factorial : ℂ) / ((r.factorial : ℂ) * c ^ (n + 1 - r))) * ((r : ℂ) * (x : ℂ) ^ (r - 1) * 1)) x :=
    HasDerivAt.fun_sum fun r _ => hpow r
  have hprod : HasDerivAt (antideriv n c)
      (Complex.exp (-c * (x : ℂ)) * c * S x + -Complex.exp (-c * (x : ℂ)) *
        ∑ r ∈ Finset.range (n + 1),
          ((n.factorial : ℂ) / ((r.factorial : ℂ) * c ^ (n + 1 - r))) * ((r : ℂ) * (x : ℂ) ^ (r - 1) * 1)) x :=
    hexp.mul hS
  have hderiv_eq :
      Complex.exp (-c * (x : ℂ)) * c * S x + -Complex.exp (-c * (x : ℂ)) *
        ∑ r ∈ Finset.range (n + 1),
          ((n.factorial : ℂ) / ((r.factorial : ℂ) * c ^ (n + 1 - r))) * ((r : ℂ) * (x : ℂ) ^ (r - 1) * 1) =
      (x : ℂ) ^ n * Complex.exp (-c * (x : ℂ)) := by
    dsimp [S]
    rw [Finset.sum_range_succ _ n]
    rw [Finset.sum_range_succ' _ n]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_self_left, pow_one,
      Nat.add_one_sub_one]
    have hmid :
        ∑ k ∈ Finset.range n,
          ((n.factorial : ℂ) / (((k + 1).factorial : ℂ) * c ^ (n + 1 - (k + 1)))) *
            (((k + 1 : ℕ) : ℂ) * (x : ℂ) ^ k * 1) =
        c * ∑ k ∈ Finset.range n,
          ((n.factorial : ℂ) / ((k.factorial : ℂ) * c ^ (n + 1 - k))) * (x : ℂ) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have hpowc : c ^ (n + 1 - k) = c * c ^ (n + 1 - (k + 1)) := by
        rw [← pow_succ', show n + 1 - (k + 1) + 1 = n + 1 - k by omega]
      rw [Nat.factorial_succ k, hpowc]
      have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hks : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcp : c ^ (n + 1 - (k + 1)) ≠ 0 := pow_ne_zero _ hc
      push_cast
      field_simp [hc, hkf, hks, hcp]
    rw [hmid]
    have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hlast : c * (((n.factorial : ℂ) / ((n.factorial : ℂ) * c)) * (x : ℂ) ^ n) = (x : ℂ) ^ n := by
      field_simp [hc, hnf]
    linear_combination Complex.exp (-c * (x : ℂ)) * hlast
  rwa [hderiv_eq] at hprod

private lemma antideriv_zero (n : ℕ) (c : ℂ) :
    antideriv n c 0 = -(n.factorial : ℂ) / c ^ (n + 1) := by
  unfold antideriv
  rw [Finset.sum_range_succ' _ n]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_one_mul, pow_succ, mul_zero,
    Finset.sum_const_zero, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.sub_zero,
    pow_zero, mul_one, neg_div]

private lemma mul_ofReal_re' (z : ℂ) (r : ℝ) : (z * (r : ℂ)).re = z.re * r := by
  simp [Complex.mul_re]

private lemma tendsto_antideriv_nat_atTop (n : ℕ) (j : ℤ) :
    Tendsto (fun M : ℕ => antideriv n (freqC j) (M : ℝ)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let c := freqC j
  have hnorm : ∀ M : ℕ, ‖antideriv n c (M : ℝ)‖ ≤
      ∑ r ∈ Finset.range (n + 1),
        ‖(n.factorial : ℂ) / ((r.factorial : ℂ) * c ^ (n + 1 - r))‖ *
          ((M : ℝ) ^ r * Real.exp (-(M : ℝ))) := by
    intro M
    unfold antideriv
    rw [norm_mul, norm_neg, Complex.norm_exp]
    have hre : (-c * ((M : ℝ) : ℂ)).re = -(M : ℝ) := by
      rw [neg_mul, Complex.neg_re, mul_ofReal_re', freqC_re, one_mul]
    rw [hre]
    calc
      Real.exp (-(M : ℝ)) * ‖∑ r ∈ Finset.range (n + 1),
          ((n.factorial : ℂ) / ((r.factorial : ℂ) * c ^ (n + 1 - r))) * ((M : ℝ) : ℂ) ^ r‖
        ≤ Real.exp (-(M : ℝ)) * ∑ r ∈ Finset.range (n + 1),
            ‖((n.factorial : ℂ) / ((r.factorial : ℂ) * c ^ (n + 1 - r))) * ((M : ℝ) : ℂ) ^ r‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le
      _ = ∑ r ∈ Finset.range (n + 1),
            ‖(n.factorial : ℂ) / ((r.factorial : ℂ) * c ^ (n + 1 - r))‖ *
              ((M : ℝ) ^ r * Real.exp (-(M : ℝ))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg M)]
          ring
  have hlim : Tendsto (fun M : ℕ => ∑ r ∈ Finset.range (n + 1),
      ‖(n.factorial : ℂ) / ((r.factorial : ℂ) * c ^ (n + 1 - r))‖ *
        ((M : ℝ) ^ r * Real.exp (-(M : ℝ)))) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _r ∈ Finset.range (n + 1), 0 by simp]
    refine tendsto_finsetSum _ fun r _ => ?_
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero r).comp
      tendsto_natCast_atTop_atTop).const_mul
        ‖(n.factorial : ℂ) / ((r.factorial : ℂ) * c ^ (n + 1 - r))‖
  exact squeeze_zero (fun _ => norm_nonneg _) hnorm hlim

private lemma hasSum_interval_laplace (n : ℕ) (j : ℤ) :
    HasSum (fun t : ℕ => ∫ y in (0 : ℝ)..1,
      Complex.exp (-2 * Real.pi * Complex.I * j * y) *
        (((t : ℂ) + y) ^ n * Complex.exp (-((t : ℂ) + y))))
      ((n.factorial : ℂ) / (freqC j) ^ (n + 1)) := by
  let c := freqC j
  have hc : c ≠ 0 := freqC_ne_zero j
  have hterm : ∀ t : ℕ,
      (∫ y in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * Complex.I * j * y) *
          (((t : ℂ) + y) ^ n * Complex.exp (-((t : ℂ) + y)))) =
      antideriv n c ((t + 1 : ℕ) : ℝ) - antideriv n c (t : ℝ) := by
    intro t
    have hint_eq :
        (fun y : ℝ => Complex.exp (-2 * Real.pi * Complex.I * j * y) *
          (((t : ℂ) + y) ^ n * Complex.exp (-((t : ℂ) + y)))) =
        fun y : ℝ => ((y + (t : ℝ) : ℝ) : ℂ) ^ n * Complex.exp (-c * ((y + (t : ℝ) : ℝ) : ℂ)) := by
      ext y
      have hper : Complex.exp (-(2 * Real.pi * Complex.I * j * (t : ℂ))) = 1 := by
        have hmul : -(2 * Real.pi * Complex.I * j * (t : ℂ)) =
            ((-j * (t : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast
          ring
        rw [hmul]
        exact Complex.exp_int_mul_two_pi_mul_I _
      have hexp : Complex.exp (-c * ((y + (t : ℝ) : ℝ) : ℂ)) =
          Complex.exp (-2 * Real.pi * Complex.I * j * y) * Complex.exp (-((t : ℂ) + y)) *
            Complex.exp (-(2 * Real.pi * Complex.I * j * (t : ℂ))) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        dsimp [c, freqC]
        push_cast
        ring
      rw [hexp, hper, mul_one]
      push_cast
      ring
    rw [hint_eq]
    rw [intervalIntegral.integral_comp_add_right
      (fun x : ℝ => (x : ℂ) ^ n * Complex.exp (-c * x)) (t : ℝ)]
    rw [zero_add, add_comm (1 : ℝ) (t : ℝ), ← Nat.cast_add_one]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_antideriv n hc x)
      ((Continuous.intervalIntegrable (by fun_prop) _ _))
  rw [hasSum_iff_tendsto_nat_of_summable_norm]
  · simp_rw [hterm, Finset.sum_range_sub (fun k : ℕ => antideriv n c (k : ℝ)), Nat.cast_zero, antideriv_zero]
    have hlim := (tendsto_antideriv_nat_atTop n j).sub_const (-(n.factorial : ℂ) / c ^ (n + 1))
    have h0eq : (0 : ℂ) - (-(n.factorial : ℂ) / c ^ (n + 1)) = (n.factorial : ℂ) / c ^ (n + 1) := by ring
    rwa [h0eq] at hlim
  · -- Summability of norms bounded by ((t + 1)^n * exp(-t))
    have hmaj : Summable (fun t : ℕ => Real.exp 1 * (((t + 1 : ℕ) : ℝ) ^ n * Real.exp (-((t + 1 : ℕ) : ℝ)))) := by
      refine Summable.mul_left _ ?_
      have h1 : (fun t : ℕ => ((t + 1 : ℕ) : ℝ) ^ n * Real.exp (-((t + 1 : ℕ) : ℝ))) =
          fun t : ℕ => ∑ k ∈ Finset.range (n + 1),
            coeffA n k * ((t.choose k : ℝ) * Real.exp (-((t + 1 : ℕ) : ℝ))) := by
        ext t
        rw [pow_eq_sum_choose_coeffA n t, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1]
      exact summable_sum fun k _ => (summable_choose_mul_exp k).mul_left _
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun t => ?_) hmaj
    have hle : ∀ y ∈ Set.uIoc (0 : ℝ) 1,
        ‖Complex.exp (-2 * Real.pi * Complex.I * j * y) *
          (((t : ℂ) + y) ^ n * Complex.exp (-((t : ℂ) + y)))‖ ≤
        Real.exp 1 * (((t + 1 : ℕ) : ℝ) ^ n * Real.exp (-((t + 1 : ℕ) : ℝ))) := by
      intro y hy
      rw [Set.uIoc_of_le zero_le_one] at hy
      have hy0 : 0 ≤ y := hy.1.le
      have hy1 : y ≤ 1 := hy.2
      rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, norm_pow]
      have hre1 : (-2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (y : ℂ)).re = 0 := by
        have hz : -2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (y : ℂ) =
            ((-2 * Real.pi * j * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hz, Complex.mul_I_re]
        simp
      have hre2 : (-((t : ℂ) + (y : ℂ))).re = -((t : ℝ) + y) := by simp
      have hn1 : ‖(t : ℂ) + (y : ℂ)‖ = (t : ℝ) + y := by
        rw [show (t : ℂ) + (y : ℂ) = (((t : ℝ) + y : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hre1, Real.exp_zero, one_mul, hre2, hn1]
      have hp : ((t : ℝ) + y) ^ n ≤ ((t + 1 : ℕ) : ℝ) ^ n := by
        apply pow_le_pow_left₀ (by positivity)
        push_cast
        linarith
      have hex : Real.exp (-((t : ℝ) + y)) ≤ Real.exp 1 * Real.exp (-((t + 1 : ℕ) : ℝ)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        push_cast
        linarith
      calc
        ((t : ℝ) + y) ^ n * Real.exp (-((t : ℝ) + y))
          ≤ ((t + 1 : ℕ) : ℝ) ^ n * (Real.exp 1 * Real.exp (-((t + 1 : ℕ) : ℝ))) :=
            mul_le_mul hp hex (by positivity) (by positivity)
        _ = Real.exp 1 * (((t + 1 : ℕ) : ℝ) ^ n * Real.exp (-((t + 1 : ℕ) : ℝ))) := by ring
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hle

private lemma summable_majorant_g (n : ℕ) :
    Summable (fun t : ℕ => Real.exp 1 * (((t + 1 : ℕ) : ℝ) ^ n * Real.exp (-((t + 1 : ℕ) : ℝ)))) := by
  refine Summable.mul_left _ ?_
  have h1 : (fun t : ℕ => ((t + 1 : ℕ) : ℝ) ^ n * Real.exp (-((t + 1 : ℕ) : ℝ))) =
      fun t : ℕ => ∑ k ∈ Finset.range (n + 1),
        coeffA n k * ((t.choose k : ℝ) * Real.exp (-((t + 1 : ℕ) : ℝ))) := by
    ext t
    rw [pow_eq_sum_choose_coeffA n t, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h1]
  exact summable_sum fun k _ => (summable_choose_mul_exp k).mul_left _

private noncomputable def gFun (n : ℕ) (y : ℝ) : ℂ :=
  ∑' t : ℕ, ((t : ℂ) + y) ^ n * Complex.exp (-((t : ℂ) + y))

private lemma gFun_term_bound (n t : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ‖((t : ℂ) + y) ^ n * Complex.exp (-((t : ℂ) + y))‖ ≤
      Real.exp 1 * (((t + 1 : ℕ) : ℝ) ^ n * Real.exp (-((t + 1 : ℕ) : ℝ))) := by
  rw [norm_mul, norm_pow, Complex.norm_exp]
  have hre : (-((t : ℂ) + (y : ℂ))).re = -((t : ℝ) + y) := by simp
  have hn1 : ‖(t : ℂ) + (y : ℂ)‖ = (t : ℝ) + y := by
    rw [show (t : ℂ) + (y : ℂ) = (((t : ℝ) + y : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hre, hn1]
  have hp : ((t : ℝ) + y) ^ n ≤ ((t + 1 : ℕ) : ℝ) ^ n := by
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    linarith
  have hex : Real.exp (-((t : ℝ) + y)) ≤ Real.exp 1 * Real.exp (-((t + 1 : ℕ) : ℝ)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  calc
    ((t : ℝ) + y) ^ n * Real.exp (-((t : ℝ) + y))
      ≤ ((t + 1 : ℕ) : ℝ) ^ n * (Real.exp 1 * Real.exp (-((t + 1 : ℕ) : ℝ))) :=
        mul_le_mul hp hex (by positivity) (by positivity)
    _ = Real.exp 1 * (((t + 1 : ℕ) : ℝ) ^ n * Real.exp (-((t + 1 : ℕ) : ℝ))) := by ring

private lemma continuousOn_gFun (n : ℕ) : ContinuousOn (gFun n) (Set.Icc 0 1) := by
  refine continuousOn_tsum (fun t => by fun_prop) (summable_majorant_g n) ?_
  intro t y hy
  exact gFun_term_bound n t hy.1 hy.2

private lemma gFun_zero_eq_one (n : ℕ) (hn : 1 ≤ n) : gFun n 0 = gFun n 1 := by
  unfold gFun
  have hs : Summable (fun t : ℕ => ((t : ℂ) + (0 : ℝ)) ^ n * Complex.exp (-((t : ℂ) + (0 : ℝ)))) :=
    Summable.of_norm_bounded (summable_majorant_g n) fun t => gFun_term_bound n t le_rfl zero_le_one
  rw [hs.tsum_eq_zero_add]
  have hz : (((0 : ℕ) : ℂ) + ((0 : ℝ) : ℂ)) ^ n * Complex.exp (-(((0 : ℕ) : ℂ) + ((0 : ℝ) : ℂ))) = 0 := by
    simp [zero_pow (by omega : n ≠ 0)]
  rw [hz, zero_add]
  congr 1
  ext t
  push_cast
  ring_nf

private lemma fourierCoeff_periodized_gFun (n : ℕ) (hn : 1 ≤ n) (j : ℤ) :
    let G : C(UnitAddCircle, ℂ) := ContinuousMap.mk
      (AddCircle.liftIco 1 0 (gFun n))
      (AddCircle.liftIco_zero_continuous (gFun_zero_eq_one n hn) (continuousOn_gFun n))
    fourierCoeff G j = (n.factorial : ℂ) / (freqC j) ^ (n + 1) := by
  intro G
  rw [fourierCoeff_eq_intervalIntegral G j 0, zero_add, one_div_one, one_smul]
  let F : ℕ → C(ℝ, ℂ) := fun t => ContinuousMap.mk
    (fun y : ℝ => Complex.exp (-2 * Real.pi * Complex.I * j * y) *
      (((t : ℂ) + y) ^ n * Complex.exp (-((t : ℂ) + y))))
    (by fun_prop)
  have hF_sum : Summable (fun t : ℕ => ‖(F t).restrict (⟨Set.uIcc 0 1, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun t => ?_) (summable_majorant_g n)
    refine (ContinuousMap.norm_le _ (by positivity)).mpr ?_
    rintro ⟨y, hy⟩
    rw [TopologicalSpace.Compacts.coe_mk, Set.uIcc_of_le zero_le_one] at hy
    simp only [ContinuousMap.restrict_apply, F, ContinuousMap.coe_mk]
    rw [norm_mul, Complex.norm_exp]
    have hre : (-2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (y : ℂ)).re = 0 := by
      have hz : -2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (y : ℂ) =
          ((-2 * Real.pi * j * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hz, Complex.mul_I_re]
      simp
    rw [hre, Real.exp_zero, one_mul]
    exact gFun_term_bound n t hy.1 hy.2
  have hswap := (intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hF_sum).symm
  have hint_congr :
      (∫ x in (0 : ℝ)..1, fourier (-j) (x : UnitAddCircle) • G (x : UnitAddCircle)) =
      ∫ x in (0 : ℝ)..1, ∑' t : ℕ, F t x := by
    refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun x hx => ?_
    have hGx : G (x : UnitAddCircle) = gFun n x := by
      change AddCircle.liftIco 1 0 (gFun n) (x : UnitAddCircle) = gFun n x
      exact AddCircle.liftIco_zero_coe_apply (Set.Ioo_subset_Ico_self hx)
    rw [hGx, smul_eq_mul, fourier_coe_apply]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * ((-j : ℤ) : ℂ) * (x : ℂ) / (1 : ℝ)) =
        Complex.exp (-2 * Real.pi * Complex.I * j * x) := by
      congr 1
      push_cast
      ring
    rw [hexp]
    dsimp [gFun, F]
    rw [tsum_mul_left]
  rw [hint_congr, hswap]
  exact (hasSum_interval_laplace n j).tsum_eq

private lemma summable_fourier_rhs (n : ℕ) (hn : 1 ≤ n) :
    Summable (fun j : ℤ => (n.factorial : ℂ) / (freqC j) ^ (n + 1)) := by
  have hm : 2 ≤ n + 1 := by omega
  have hmaj1 : Summable (fun j : ℤ => if j = 0 then (n.factorial : ℝ) else 0) :=
    (hasSum_ite_eq (0 : ℤ) (n.factorial : ℝ)).summable
  have hmaj2 : Summable (fun j : ℤ => (n.factorial : ℝ) * |1 / (j : ℝ) ^ (n + 1)|) := by
    refine Summable.mul_left _ ?_
    rwa [summable_abs_iff, Real.summable_one_div_int_pow]
  rw [← summable_norm_iff]
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) (hmaj1.add hmaj2)
  by_cases hj : j = 0
  · subst hj
    have hf0 : freqC 0 = 1 := by simp [freqC]
    simp only [↓reduceIte, hf0, one_pow, div_one, Complex.norm_natCast]
    have h0 : (n.factorial : ℝ) * |1 / ((0 : ℤ) : ℝ) ^ (n + 1)| ≥ 0 := by positivity
    linarith
  · simp only [hj, ↓reduceIte, zero_add]
    rw [norm_div, norm_pow, Complex.norm_natCast]
    have hj_abs : (1 : ℝ) ≤ |(j : ℝ)| := by
      have : (1 : ℤ) ≤ |j| := Int.one_le_abs hj
      exact_mod_cast this
    have him : |(j : ℝ)| ≤ ‖freqC j‖ := by
      have h1 : |(freqC j).im| ≤ ‖freqC j‖ := Complex.abs_im_le_norm (freqC j)
      rw [freqC_im, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h1
      have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      nlinarith
    have hpow : |(j : ℝ)| ^ (n + 1) ≤ ‖freqC j‖ ^ (n + 1) :=
      pow_le_pow_left₀ (abs_nonneg _) him (n + 1)
    have hpos : 0 < |(j : ℝ)| ^ (n + 1) := pow_pos (by linarith) (n + 1)
    rw [abs_div, abs_one, abs_pow, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hpos hpow) (Nat.cast_nonneg _)

private lemma hasSum_fourier_at_zero (n : ℕ) (hn : 1 ≤ n) :
    HasSum (fun j : ℤ => (n.factorial : ℂ) / (freqC j) ^ (n + 1)) (gFun n 1) := by
  let G : C(UnitAddCircle, ℂ) := ContinuousMap.mk
    (AddCircle.liftIco 1 0 (gFun n))
    (AddCircle.liftIco_zero_continuous (gFun_zero_eq_one n hn) (continuousOn_gFun n))
  have hcoeff : ∀ j : ℤ, fourierCoeff G j = (n.factorial : ℂ) / (freqC j) ^ (n + 1) :=
    fourierCoeff_periodized_gFun n hn
  have hsumG : Summable (fourierCoeff G) :=
    (summable_fourier_rhs n hn).congr fun j => (hcoeff j).symm
  have hpt := has_pointwise_sum_fourier_series_of_summable hsumG ((0 : ℝ) : UnitAddCircle)
  have hG0 : G ((0 : ℝ) : UnitAddCircle) = gFun n 1 := by
    change AddCircle.liftIco 1 0 (gFun n) ((0 : ℝ) : UnitAddCircle) = gFun n 1
    rw [AddCircle.liftIco_zero_coe_apply (Set.left_mem_Ico.mpr zero_lt_one), gFun_zero_eq_one n hn]
  rw [hG0] at hpt
  refine hpt.congr_fun fun j => ?_
  rw [hcoeff j, QuotientAddGroup.mk_zero, fourier_eval_zero, smul_eq_mul, mul_one]

/-! ### Part 3: Pairing positive and negative modes and identifying P(n) -/

private lemma gFun_one_re (n : ℕ) :
    (gFun n 1).re = ∑' t : ℕ, ((t + 1 : ℕ) : ℝ) ^ n * Real.exp (-((t + 1 : ℕ) : ℝ)) := by
  unfold gFun
  have hcast : (fun t : ℕ => ((t : ℂ) + ((1 : ℝ) : ℂ)) ^ n * Complex.exp (-((t : ℂ) + ((1 : ℝ) : ℂ)))) =
      fun t : ℕ => ((((t + 1 : ℕ) : ℝ) ^ n * Real.exp (-((t + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
    ext t
    rw [Complex.ofReal_mul, Complex.ofReal_exp]
    congr 1
    · push_cast; ring
    · congr 1; push_cast; ring
  rw [hcast, ← Complex.ofReal_tsum, Complex.ofReal_re]

private lemma freqC_neg_eq_conj (j : ℤ) : freqC (-j) = starRingEnd ℂ (freqC j) := by
  simp [freqC, mul_assoc, map_ofNat]

private lemma pair_mode_re (n : ℕ) (k : ℕ) :
    ((n.factorial : ℂ) / (freqC (k : ℤ)) ^ (n + 1) +
      (n.factorial : ℂ) / (freqC (-(k : ℤ))) ^ (n + 1)).re =
    2 * (n.factorial : ℝ) * ((1 : ℂ) / (freqC (k : ℤ)) ^ (n + 1)).re := by
  rw [freqC_neg_eq_conj]
  let z : ℂ := (1 : ℂ) / (freqC (k : ℤ)) ^ (n + 1)
  have h1 : (n.factorial : ℂ) / (freqC (k : ℤ)) ^ (n + 1) = (n.factorial : ℂ) * z := by
    dsimp [z]; ring
  have h2 : (n.factorial : ℂ) / (starRingEnd ℂ (freqC (k : ℤ))) ^ (n + 1) =
      (n.factorial : ℂ) * starRingEnd ℂ z := by
    dsimp [z]
    rw [map_div₀, map_one, map_pow]
    ring
  rw [h1, h2, ← mul_add]
  have hz : z + starRingEnd ℂ z = ((2 * z.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [two_mul]
  rw [hz, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

private lemma first_mode_re_eq_P (n : ℕ) :
    ((1 : ℂ) / (freqC 1) ^ (n + 1)).re = P n / (1 + 4 * Real.pi ^ 2) ^ (n + 1) := by
  let s : ℝ := 1 + 4 * Real.pi ^ 2
  have hs_pos : 0 < s := by positivity
  have hprod : freqC 1 * starRingEnd ℂ (freqC 1) = (s : ℂ) := by
    apply Complex.ext
    · simp [freqC, s, map_ofNat, pow_two]; ring
    · simp [freqC, s, map_ofNat, pow_two]
  have hdiv : (1 : ℂ) / (freqC 1) ^ (n + 1) =
      (starRingEnd ℂ (freqC 1)) ^ (n + 1) / (s : ℂ) ^ (n + 1) := by
    have hc : (freqC 1) ^ (n + 1) ≠ 0 := pow_ne_zero _ (freqC_ne_zero 1)
    have hsC : (s : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs_pos.ne')
    rw [div_eq_div_iff hc hsC, one_mul, ← mul_pow, mul_comm, hprod]
  rw [hdiv, div_eq_mul_inv, ← Complex.ofReal_pow, ← Complex.ofReal_inv, mul_ofReal_re']
  have hconj_re : ((starRingEnd ℂ (freqC 1)) ^ (n + 1)).re = ((freqC 1) ^ (n + 1)).re := by
    rw [← map_pow, Complex.conj_re]
  rw [hconj_re, div_eq_mul_inv]
  congr 1
  -- Show ((1 + 2 * π * I) ^ (n + 1)).re = P n
  have hf1 : freqC 1 = 1 + (2 * Real.pi) * Complex.I := by
    simp [freqC, mul_assoc]
  rw [hf1, add_comm, add_pow]
  have hre_sum :
      (∑ m ∈ Finset.range (n + 2),
        ((2 * Real.pi : ℂ) * Complex.I) ^ m * (1 : ℂ) ^ (n + 1 - m) * ((n + 1).choose m : ℂ)).re =
      ∑ m ∈ Finset.range (n + 2),
        (((n + 1).choose m : ℝ) * (((2 * Real.pi : ℂ) * Complex.I) ^ m).re) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [one_pow, mul_one, ← Complex.ofReal_natCast, mul_ofReal_re']
    ring
  rw [hre_sum]
  unfold P
  have heven_odd : ∀ m : ℕ,
      (((n + 1).choose m : ℝ) * (((2 * Real.pi : ℂ) * Complex.I) ^ m).re) =
      if m % 2 = 0 then
        (-1 : ℝ) ^ (m / 2) * ((n + 1).choose m : ℝ) * (2 * Real.pi) ^ m
      else 0 := by
    intro m
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2)]
      rw [mul_pow, pow_mul Complex.I 2 j, Complex.I_sq]
      have hcast : ((2 * Real.pi : ℂ) ^ (2 * j) * (-1 : ℂ) ^ j) =
          ((((2 * Real.pi) ^ (2 * j) * (-1 : ℝ) ^ j : ℝ)) : ℂ) := by push_cast; ring
      rw [hcast, Complex.ofReal_re]
      ring
    · have hmod : (2 * j + 1) % 2 = 1 := by omega
      simp only [hmod, one_ne_zero, ↓reduceIte]
      have hre0 : (((2 * Real.pi : ℂ) * Complex.I) ^ (2 * j + 1)).re = 0 := by
        rw [mul_pow, pow_succ Complex.I (2 * j), pow_mul Complex.I 2 j, Complex.I_sq, ← mul_assoc]
        have hcast : (2 * (Real.pi : ℂ)) ^ (2 * j + 1) * (-1 : ℂ) ^ j =
            ((((2 * Real.pi) ^ (2 * j + 1) * (-1 : ℝ) ^ j : ℝ)) : ℂ) := by
          push_cast; ring
        rw [hcast, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
      rw [hre0, mul_zero]
  simp_rw [heven_odd, ← Finset.sum_filter]
  have htrunc :
      ∑ j ∈ Finset.range (n + 2),
        (-1 : ℝ) ^ j * ((n + 1).choose (2 * j) : ℝ) * (2 * Real.pi) ^ (2 * j) =
      ∑ j ∈ (Finset.range (n + 2)).filter (fun j => 2 * j < n + 2),
        (-1 : ℝ) ^ j * ((n + 1).choose (2 * j) : ℝ) * (2 * Real.pi) ^ (2 * j) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hlt => ?_
    simp only [Finset.mem_filter, not_and, not_lt] at hlt
    have hgt : n + 1 < 2 * j := by have := hlt hj; omega
    simp [Nat.choose_eq_zero_of_lt hgt]
  rw [htrunc]
  refine Finset.sum_nbij' (fun m => m / 2) (fun j => 2 * j) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    omega
  · intro m hm
    simp only [Finset.mem_filter] at hm
    omega
  · intro j _
    exact Nat.mul_div_right j (by decide : 0 < 2)
  · intro m hm
    simp only [Finset.mem_filter] at hm
    have hm2 : 2 * (m / 2) = m := by omega
    rw [hm2]

private lemma hasSum_tail_identity (n : ℕ) (hn : 2 ≤ n) :
    let L := 2 * (n.factorial : ℝ) * (Real.exp 1 - 1) ^ (n + 1) / (1 + 4 * Real.pi ^ 2) ^ (n + 1)
    HasSum (fun k : ℕ => (1 + 4 * Real.pi ^ 2) ^ (n + 1) *
      ((1 : ℂ) / (freqC ((k + 2 : ℕ) : ℤ)) ^ (n + 1)).re) (Q n / L - P n) := by
  intro L
  have hn1 : 1 ≤ n := by omega
  have he1 : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))
  have hs_pos : 0 < 1 + 4 * Real.pi ^ 2 := by positivity
  have hnf_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hfourier_re := (Complex.reCLM.hasSum (hasSum_fourier_at_zero n hn1).nat_add_neg)
  have hzero : ((n.factorial : ℂ) / (freqC 0) ^ (n + 1)).re = (n.factorial : ℝ) := by
    have hf0 : freqC 0 = 1 := by simp [freqC]
    rw [hf0, one_pow, div_one, Complex.natCast_re]
  -- Shift by 2: peel off k = 0 and k = 1!
  have hpair_fn :
      (fun k : ℕ => (Complex.reCLM ((n.factorial : ℂ) / (freqC (k : ℤ)) ^ (n + 1) +
        (n.factorial : ℂ) / (freqC (-(k : ℤ))) ^ (n + 1)))) =
      fun k : ℕ => 2 * (n.factorial : ℝ) * ((1 : ℂ) / (freqC (k : ℤ)) ^ (n + 1)).re := by
    ext k
    exact pair_mode_re n k
  have hsum_nat : HasSum (fun k : ℕ => 2 * (n.factorial : ℝ) * ((1 : ℂ) / (freqC (k : ℤ)) ^ (n + 1)).re)
      ((gFun n 1).re + (n.factorial : ℝ)) := by
    have hrhs : Complex.reCLM (gFun n 1 + (n.factorial : ℂ) / (freqC 0) ^ (n + 1)) =
        (gFun n 1).re + (n.factorial : ℝ) := by
      simp only [Complex.reCLM_apply, Complex.add_re, hzero]
    rwa [hpair_fn, hrhs] at hfourier_re
  have hshift2 := (hasSum_nat_add_iff' 2).mpr hsum_nat
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hshift2
  have hk0 : 2 * (n.factorial : ℝ) * ((1 : ℂ) / (freqC ((0 : ℕ) : ℤ)) ^ (n + 1)).re =
      2 * (n.factorial : ℝ) := by
    have hf0 : freqC 0 = 1 := by simp [freqC]
    simp [hf0]
  have hk1 : 2 * (n.factorial : ℝ) * ((1 : ℂ) / (freqC ((1 : ℕ) : ℤ)) ^ (n + 1)).re =
      2 * (n.factorial : ℝ) * (P n / (1 + 4 * Real.pi ^ 2) ^ (n + 1)) := by
    rw [Int.ofNat_one, first_mode_re_eq_P]
  rw [hk0, hk1, gFun_one_re] at hshift2
  have hQ := Q_div_exp_sub_one_eq_tsum n
  let scale := (1 + 4 * Real.pi ^ 2) ^ (n + 1) / (2 * (n.factorial : ℝ))
  have hscaled := hshift2.mul_left scale
  have hfn : (fun k : ℕ => scale * (2 * (n.factorial : ℝ) *
      ((1 : ℂ) / (freqC ((k + 2 : ℕ) : ℤ)) ^ (n + 1)).re)) =
      fun k : ℕ => (1 + 4 * Real.pi ^ 2) ^ (n + 1) *
        ((1 : ℂ) / (freqC ((k + 2 : ℕ) : ℤ)) ^ (n + 1)).re := by
    ext k
    dsimp [scale]
    field_simp [hnf_pos.ne']
  have hval : scale * ((∑' t : ℕ, ((t + 1 : ℕ) : ℝ) ^ n * Real.exp (-((t + 1 : ℕ) : ℝ))) +
      (n.factorial : ℝ) -
      (2 * (n.factorial : ℝ) + 2 * (n.factorial : ℝ) * (P n / (1 + 4 * Real.pi ^ 2) ^ (n + 1)))) =
      Q n / L - P n := by
    dsimp [scale, L]
    have htsum_eq : ∑' t : ℕ, ((t + 1 : ℕ) : ℝ) ^ n * Real.exp (-((t + 1 : ℕ) : ℝ)) =
        Q n / (Real.exp 1 - 1) ^ (n + 1) + (n.factorial : ℝ) := by linarith [hQ]
    rw [htsum_eq]
    have he_ne : (Real.exp 1 - 1) ^ (n + 1) ≠ 0 := pow_ne_zero _ he1.ne'
    have hs_ne : (1 + 4 * Real.pi ^ 2) ^ (n + 1) ≠ 0 := pow_ne_zero _ hs_pos.ne'
    field_simp [hnf_pos.ne', he_ne, hs_ne]
    ring
  rwa [hfn, hval] at hscaled

/-! ### Part 4: Elementary telescoping bound on the off-frequency tail -/

private lemma pi_add_inv_four_pi_le : Real.pi + 1 / (4 * Real.pi) ≤ (7 / 2 : ℝ) := by
  have hgt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hlt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hinv : 1 / (4 * Real.pi) ≤ 1 / 12 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

private lemma eight_div_cube_le_two_sub (k : ℕ) :
    (8 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 3 ≤
      2 * (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) := by
  let j : ℝ := ((k + 2 : ℕ) : ℝ)
  have hj1 : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
  have hj2 : 0 < j := by positivity
  have heq : ((k + 1 : ℕ) : ℝ) = j - 1 := by
    dsimp [j]; push_cast; ring
  have hj_1_pos : 0 < j - 1 := by rw [← heq]; exact hj1
  rw [heq]
  have hdiff : 2 * (1 / (j - 1) - 1 / j) - 8 / j ^ 3 =
      2 * (j - 2) ^ 2 / ((j - 1) * j ^ 3) := by
    field_simp [hj_1_pos.ne', hj2.ne']
    ring
  have hnonneg : 0 ≤ 2 * (j - 2) ^ 2 / ((j - 1) * j ^ 3) := by positivity
  linarith

private lemma hasSum_two_telescoping :
    HasSum (fun k : ℕ => (2 : ℝ) * (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ))) 2 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hsum : ∀ M : ℕ,
        (∑ k ∈ Finset.range M, (2 : ℝ) * (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ))) =
        2 - 2 / ((M + 1 : ℕ) : ℝ) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
    simp_rw [hsum]
    have hinv : Tendsto (fun M : ℕ => (2 : ℝ) / ((M + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℝ)) atTop atTop := by
        simpa [Nat.cast_add] using tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa using tendsto_const_nhds.div_atTop h1
    simpa using tendsto_const_nhds.sub hinv
  · intro k
    have hle : 1 / ((k + 2 : ℕ) : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
    linarith

theorem main_bound (n : ℕ) (hn : 2 ≤ n) :
    let L := 2 * (n.factorial : ℝ) * (Real.exp 1 - 1) ^ (n + 1) / (1 + 4 * Real.pi ^ 2) ^ (n + 1)
    |Q n / L - P n| ≤ 2 * (7 / 2 : ℝ) ^ (n + 1) := by
  intro L
  have htail := hasSum_tail_identity n hn
  let f : ℕ → ℝ := fun k => (1 + 4 * Real.pi ^ 2) ^ (n + 1) *
    ((1 : ℂ) / (freqC ((k + 2 : ℕ) : ℤ)) ^ (n + 1)).re
  let maj : ℕ → ℝ := fun k => (7 / 2 : ℝ) ^ (n + 1) *
    ((2 : ℝ) * (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)))
  have hmaj_sum : HasSum maj (2 * (7 / 2 : ℝ) ^ (n + 1)) := by
    simpa [maj, mul_comm] using hasSum_two_telescoping.mul_left ((7 / 2 : ℝ) ^ (n + 1))
  have hterm_le : ∀ k : ℕ, |f k| ≤ maj k := by
    intro k
    dsimp [f, maj]
    have hs_pos : 0 ≤ (1 + 4 * Real.pi ^ 2) ^ (n + 1) := by positivity
    rw [abs_mul, abs_of_nonneg hs_pos]
    let j : ℝ := ((k + 2 : ℕ) : ℝ)
    have hj_pos : 0 < j := by positivity
    have hj_ge2 : (2 : ℝ) ≤ j := by dsimp [j]; exact_mod_cast (by omega : 2 ≤ k + 2)
    have hpi : 0 < Real.pi := Real.pi_pos
    have hnorm_ge : 2 * Real.pi * j ≤ ‖freqC ((k + 2 : ℕ) : ℤ)‖ := by
      have him := Complex.abs_im_le_norm (freqC ((k + 2 : ℕ) : ℤ))
      rw [freqC_im] at him
      have hcast : (((k + 2 : ℕ) : ℤ) : ℝ) = j := by dsimp [j]; norm_cast
      rw [hcast, abs_of_pos (by positivity)] at him
      exact him
    have hre_le : |((1 : ℂ) / (freqC ((k + 2 : ℕ) : ℤ)) ^ (n + 1)).re| ≤
        1 / (2 * Real.pi * j) ^ (n + 1) := by
      calc
        |((1 : ℂ) / (freqC ((k + 2 : ℕ) : ℤ)) ^ (n + 1)).re|
          ≤ ‖(1 : ℂ) / (freqC ((k + 2 : ℕ) : ℤ)) ^ (n + 1)‖ := Complex.abs_re_le_norm _
        _ = 1 / ‖freqC ((k + 2 : ℕ) : ℤ)‖ ^ (n + 1) := by rw [norm_div, norm_one, norm_pow]
        _ ≤ 1 / (2 * Real.pi * j) ^ (n + 1) :=
          one_div_le_one_div_of_le (pow_pos (by positivity) _)
            (pow_le_pow_left₀ (by positivity) hnorm_ge _)
    have hsplit : (1 + 4 * Real.pi ^ 2) ^ (n + 1) * (1 / (2 * Real.pi * j) ^ (n + 1)) =
        (Real.pi + 1 / (4 * Real.pi)) ^ (n + 1) * (2 / j) ^ (n + 1) := by
      rw [← mul_div_assoc, mul_one, ← div_pow, ← mul_pow]
      congr 1
      field_simp [hpi.ne', hj_pos.ne']
      ring
    have hbase : (Real.pi + 1 / (4 * Real.pi)) ^ (n + 1) ≤ (7 / 2 : ℝ) ^ (n + 1) :=
      pow_le_pow_left₀ (by positivity) pi_add_inv_four_pi_le (n + 1)
    have h2j_le1 : 2 / j ≤ 1 := (div_le_one hj_pos).mpr hj_ge2
    have h2j_pow : (2 / j) ^ (n + 1) ≤ (2 / j) ^ 3 :=
      pow_le_pow_of_le_one (by positivity) h2j_le1 (by omega : 3 ≤ n + 1)
    have hcube : (2 / j) ^ 3 = 8 / j ^ 3 := by
      rw [div_pow]
      norm_num
    calc
      (1 + 4 * Real.pi ^ 2) ^ (n + 1) * |((1 : ℂ) / (freqC ((k + 2 : ℕ) : ℤ)) ^ (n + 1)).re|
        ≤ (1 + 4 * Real.pi ^ 2) ^ (n + 1) * (1 / (2 * Real.pi * j) ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left hre_le hs_pos
      _ = (Real.pi + 1 / (4 * Real.pi)) ^ (n + 1) * (2 / j) ^ (n + 1) := hsplit
      _ ≤ (7 / 2 : ℝ) ^ (n + 1) * (2 / j) ^ 3 :=
          mul_le_mul hbase h2j_pow (by positivity) (by positivity)
      _ = (7 / 2 : ℝ) ^ (n + 1) * (8 / j ^ 3) := by rw [hcube]
      _ ≤ (7 / 2 : ℝ) ^ (n + 1) * (2 * (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (eight_div_cube_le_two_sub k) (by positivity)
  have hf_abs_sum : Summable (fun k => |f k|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_le hmaj_sum.summable
  have hf_norm_sum : Summable (fun k => ‖f k‖) := by
    simpa only [Real.norm_eq_abs] using hf_abs_sum
  have hnorm_tsum : |∑' k : ℕ, f k| ≤ ∑' k : ℕ, |f k| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hf_norm_sum
  rw [← htail.tsum_eq]
  calc
    |∑' k : ℕ, f k| ≤ ∑' k : ℕ, |f k| := hnorm_tsum
    _ ≤ ∑' k : ℕ, maj k := hf_abs_sum.tsum_le_tsum hterm_le hmaj_sum.summable
    _ = 2 * (7 / 2 : ℝ) ^ (n + 1) := hmaj_sum.tsum_eq

end Mse5133875R1H1Proof

theorem OMA.solution : OMA.R_mse_5133875_R1.H1 :=
  Mse5133875R1H1Proof.main_bound
