import OMAReductions.R_oeis_a006318_R1_H1_R1_H2_R1

/-!
Reduction `oeis-a006318.R1.H1.R1.H2.R1.H1.R1` of step `H1` of `oeis-a006318.R1.H1.R1.H2.R1`:
eliminating `p < 2 * n - 1` and all small primes `13 < n ≤ 31` when `p ∣ schroder n`
and `schroderPoly p (n - 1) ∣ X ^ (p - 1) - 1`.

1. Proves the truncated generating-function identity `(1 - X) * S(X) ≡ 1 + X * S(X)^2`
   and derives both the quadratic convolution `schroder_conv` and the three-term recurrence
   `(k + 3) * schroder (k + 2) + k * schroder k = (6 * k + 9) * schroder (k + 1)`.
2. Extends the parent's `reciprocal_coeff` to all `k ≤ n - 1` (`ts k = -schroder (k - 1)` for `k ≥ 2`)
   and descends via the three-term recurrence to prove `2 * n - 1 ≤ p` for all primes `n > 13`.
3. Discharges `n = 17, 19, 23, 29, 31` (`13 < n ≤ 31`) completely by checking `schRec n % p ≠ 0`
   over all primes `p ∈ [2 * n - 1, n * (n + 1))`.
4. Splits `37 ≤ n` into `p = 2 * n - 1`, `2 * n + 1 ≤ p ∧ p % 4 = 1`, and `2 * n + 1 ≤ p ∧ p % 4 = 3`.
-/

namespace OMA.R_oeis_a006318_R1_H1_R1_H2_R1_H1_R1

open Finset Polynomial OMA.S_oeis_a006318

/-- Boundary case `p = 2 * n - 1` (`37 ≤ n`, `p ∣ schroder n`). -/
def H1 : Prop :=
  ∀ n : ℕ, 37 ≤ n → n.Prime → (2 * n - 1).Prime →
    (schroder n : ZMod (2 * n - 1)) = 0 → (schroder (n - 1) : ZMod (2 * n - 1)) ≠ 0 →
    ¬ schroderPoly (2 * n - 1) (n - 1) ∣ (X ^ (2 * n - 2) - 1 : (ZMod (2 * n - 1))[X])

/-- Split-prime case `p ≡ 1 [MOD 4]` with `2 * n + 1 ≤ p` (`37 ≤ n`, `p ∣ schroder n`). -/
def H2 : Prop :=
  ∀ n : ℕ, 37 ≤ n → n.Prime → ∀ p : ℕ, p.Prime → 2 * n + 1 ≤ p → p < n * (n + 1) →
    p % 4 = 1 → (schroder n : ZMod p) = 0 → (schroder (n - 1) : ZMod p) ≠ 0 →
    ¬ schroderPoly p (n - 1) ∣ (X ^ (p - 1) - 1 : (ZMod p)[X])

/-- Inert-prime case `p ≡ 3 [MOD 4]` with `2 * n + 1 ≤ p` (`37 ≤ n`, `p ∣ schroder n`). -/
def H3 : Prop :=
  ∀ n : ℕ, 37 ≤ n → n.Prime → ∀ p : ℕ, p.Prime → 2 * n + 1 ≤ p → p < n * (n + 1) →
    p % 4 = 3 → (schroder n : ZMod p) = 0 → (schroder (n - 1) : ZMod p) ≠ 0 →
    ¬ schroderPoly p (n - 1) ∣ (X ^ (p - 1) - 1 : (ZMod p)[X])

section Helpers

private lemma sch_coeff (p n j : ℕ) (hj : j ≤ n) :
    (schroderPoly p n).coeff j = (schroder (n - j) : ZMod p) := by
  unfold schroderPoly
  rw [finsetSum_coeff, sum_eq_single (n - j)]
  · have h : j = n - (n - j) := by omega
    rw [coeff_C_mul, coeff_X_pow, if_pos h, mul_one]
  · intro k hk hne
    have hkn := mem_range.mp hk
    have h : j ≠ n - k := by omega
    simp [coeff_X_pow, h]
  · intro h
    exact (h (mem_range.mpr (by omega))).elim

private lemma sch_degree (p n : ℕ) [Fact p.Prime] : (schroderPoly p n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold schroderPoly
    apply natDegree_sum_le_of_forall_le
    intro k _
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
  · rw [sch_coeff p n n le_rfl]
    simp [schroder]

private def Agree (N : ℕ) (f g : Polynomial ℚ) : Prop :=
  ∀ k ≤ N, f.coeff k = g.coeff k

private lemma agree_refl (N : ℕ) (f : Polynomial ℚ) : Agree N f f := fun _ _ => rfl

private lemma agree_symm {N : ℕ} {f g : Polynomial ℚ} (h : Agree N f g) : Agree N g f :=
  fun k hk => (h k hk).symm

private lemma agree_trans {N : ℕ} {f g h : Polynomial ℚ}
    (h1 : Agree N f g) (h2 : Agree N g h) : Agree N f h :=
  fun k hk => (h1 k hk).trans (h2 k hk)

private lemma agree_mono {M N : ℕ} {f g : Polynomial ℚ} (hMN : M ≤ N) (h : Agree N f g) :
    Agree M f g :=
  fun k hk => h k (hk.trans hMN)

private lemma agree_add {N : ℕ} {f₁ f₂ g₁ g₂ : Polynomial ℚ}
    (hf : Agree N f₁ f₂) (hg : Agree N g₁ g₂) : Agree N (f₁ + g₁) (f₂ + g₂) := by
  intro k hk
  simp only [coeff_add, hf k hk, hg k hk]

private lemma agree_sub {N : ℕ} {f₁ f₂ g₁ g₂ : Polynomial ℚ}
    (hf : Agree N f₁ f₂) (hg : Agree N g₁ g₂) : Agree N (f₁ - g₁) (f₂ - g₂) := by
  intro k hk
  simp only [coeff_sub, hf k hk, hg k hk]

private lemma agree_smul {N : ℕ} (c : ℚ) {f g : Polynomial ℚ} (h : Agree N f g) :
    Agree N (C c * f) (C c * g) := by
  intro k hk
  simp only [coeff_C_mul, h k hk]

private lemma agree_mul {N : ℕ} {f₁ f₂ g₁ g₂ : Polynomial ℚ}
    (hf : Agree N f₁ f₂) (hg : Agree N g₁ g₂) : Agree N (f₁ * g₁) (f₂ * g₂) := by
  intro k hk
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl (fun i hi => ?_)
  have hi' := mem_range.mp hi
  rw [hf i (by omega), hg (k - i) (by omega)]

private lemma agree_pow {N : ℕ} {f g : Polynomial ℚ} (h : Agree N f g) (m : ℕ) :
    Agree N (f ^ m) (g ^ m) := by
  induction m with
  | zero => exact agree_refl N 1
  | succ m ih => exact agree_mul ih h

private lemma agree_sum {N : ℕ} {ι : Type*} (s : Finset ι) (f g : ι → Polynomial ℚ)
    (h : ∀ i ∈ s, Agree N (f i) (g i)) : Agree N (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro k hk
  simp only [finsetSum_coeff]
  exact sum_congr rfl (fun i hi => h i hi k hk)

private lemma agree_deriv {N : ℕ} {f g : Polynomial ℚ} (h : Agree (N + 1) f g) :
    Agree N f.derivative g.derivative := by
  intro k hk
  simp only [coeff_derivative, h (k + 1) (by omega)]

private noncomputable def P (c N : ℕ) : Polynomial ℚ :=
  ∑ m ∈ range (N + 1), C ((Nat.choose (m + c) c : ℕ) : ℚ) * X ^ m

private lemma P_zero_mul (N : ℕ) : Agree N (P 0 N * (1 - X)) 1 := by
  intro k hk
  have hid : P 0 N * (1 - X) = 1 - X ^ (N + 1) := by
    unfold P
    simp only [Nat.choose_zero_right, Nat.cast_one, map_one, one_mul]
    rw [mul_sub, mul_one]
    have hm : (∑ m ∈ range (N + 1), (X : Polynomial ℚ) ^ m) * X =
        ∑ m ∈ range (N + 1), (X : Polynomial ℚ) ^ (m + 1) := by
      rw [sum_mul]
      refine sum_congr rfl (fun m _ => by ring)
    have hsub : ∀ M : ℕ, (∑ m ∈ range (M + 1), ((X : Polynomial ℚ) ^ m - (X : Polynomial ℚ) ^ (m + 1))) =
        1 - (X : Polynomial ℚ) ^ (M + 1) := by
      intro M
      induction M with
      | zero => simp
      | succ n ih => rw [sum_range_succ, ih]; ring
    rw [hm, ← sum_sub_distrib, hsub N]
  rw [hid, coeff_sub, coeff_one, coeff_X_pow]
  have hne : k ≠ N + 1 := by omega
  simp [hne]

private lemma P_succ_mul (c N : ℕ) : Agree N (P (c + 1) N * (1 - X)) (P c N) := by
  intro k hk
  have hmul : P (c + 1) N * (1 - X) =
      (∑ m ∈ range (N + 1), C ((Nat.choose (m + (c + 1)) (c + 1) : ℕ) : ℚ) * X ^ m) -
      ∑ m ∈ range (N + 1), C ((Nat.choose (m + (c + 1)) (c + 1) : ℕ) : ℚ) * X ^ (m + 1) := by
    unfold P
    rw [mul_sub, mul_one, sum_mul]
    congr 1
    refine sum_congr rfl (fun m _ => by ring)
  rw [hmul, coeff_sub]
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp [P, Nat.choose_self]
  · rw [sum_eq_single k (fun m _ hm => by simp [Ne.symm hm]) (fun h => (h (mem_range.mpr (by omega))).elim)]
    rw [sum_eq_single (k - 1) (fun m _ hm => by
        have hmk : k ≠ m + 1 := fun h => hm (by omega)
        simp [hmk])
      (fun h => (h (mem_range.mpr (by omega))).elim)]
    simp only [ite_true, mul_one, show k - 1 + 1 = k by omega]
    unfold P
    rw [finsetSum_coeff, sum_eq_single k (fun m _ hm => by simp [Ne.symm hm])
      (fun h => (h (mem_range.mpr (by omega))).elim)]
    simp only [coeff_C_mul, coeff_X_pow, ite_true, mul_one]
    have hpas : Nat.choose (k + (c + 1)) (c + 1) =
        Nat.choose (k - 1 + (c + 1)) c + Nat.choose (k - 1 + (c + 1)) (c + 1) := by
      rw [show k + (c + 1) = (k - 1 + (c + 1)) + 1 by omega]
      exact Nat.choose_succ_succ (k - 1 + (c + 1)) c
    have hpasQ : (Nat.choose (k + (c + 1)) (c + 1) : ℚ) =
        (Nat.choose (k + c) c : ℚ) + (Nat.choose (k - 1 + (c + 1)) (c + 1) : ℚ) := by
      rw [show k + c = k - 1 + (c + 1) by omega]
      exact_mod_cast hpas
    linarith

private lemma P_pow_mul (c N : ℕ) : Agree N (P c N * (1 - X) ^ (c + 1)) 1 := by
  induction c with
  | zero => simpa using P_zero_mul N
  | succ c ih =>
    have heq : P (c + 1) N * (1 - X) ^ (c + 1 + 1) = (P (c + 1) N * (1 - X)) * (1 - X) ^ (c + 1) := by
      ring
    rw [heq]
    exact agree_trans (agree_mul (P_succ_mul c N) (agree_refl N _)) ih

private lemma agree_cancel_one_sub {N : ℕ} {f g : Polynomial ℚ}
    (h : Agree N ((1 - X) * f) ((1 - X) * g)) : Agree N f g := by
  have hm := agree_mul (agree_refl N (P 0 N)) h
  have h1 : Agree N (P 0 N * ((1 - X) * f)) f := by
    rw [← mul_assoc]
    simpa using agree_mul (P_zero_mul N) (agree_refl N f)
  have h2 : Agree N (P 0 N * ((1 - X) * g)) g := by
    rw [← mul_assoc]
    simpa using agree_mul (P_zero_mul N) (agree_refl N g)
  exact agree_trans (agree_symm h1) (agree_trans hm h2)

private lemma agree_cancel_one_sub_pow (m : ℕ) {N : ℕ} {f g : Polynomial ℚ}
    (h : Agree N (f * (1 - X) ^ m) (g * (1 - X) ^ m)) : Agree N f g := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    apply ih
    apply agree_cancel_one_sub
    have he1 : (1 - X) * (f * (1 - X) ^ m) = f * (1 - X) ^ (m + 1) := by ring
    have he2 : (1 - X) * (g * (1 - X) ^ m) = g * (1 - X) ^ (m + 1) := by ring
    rw [he1, he2]
    exact h

private lemma one_sub_mul_P_even (k N : ℕ) : Agree N ((1 - X) * P (2 * k) N) (P 1 N ^ k) := by
  have h1 : Agree N ((1 - X) * P (2 * k) N * (1 - X) ^ (2 * k)) 1 := by
    rw [show (1 - X) * P (2 * k) N * (1 - X) ^ (2 * k) = P (2 * k) N * (1 - X) ^ (2 * k + 1) by ring]
    exact P_pow_mul (2 * k) N
  have h2 : Agree N (P 1 N ^ k * (1 - X) ^ (2 * k)) 1 := by
    rw [pow_mul, ← mul_pow]
    simpa using agree_pow (P_pow_mul 1 N) k
  exact agree_cancel_one_sub_pow (2 * k) (agree_trans h1 (agree_symm h2))

private noncomputable def S (N : ℕ) : Polynomial ℚ :=
  ∑ n ∈ range (N + 1), C (schroder n : ℚ) * X ^ n

private noncomputable def Cat (N : ℕ) : Polynomial ℚ :=
  ∑ k ∈ range (N + 1), C (catalan k : ℚ) * X ^ k

private lemma S_agree_sum_P (N : ℕ) :
    Agree N (S N) (∑ k ∈ range (N + 1), C (catalan k : ℚ) * X ^ k * P (2 * k) N) := by
  intro n hn
  unfold S
  rw [finsetSum_coeff, sum_eq_single n (fun m _ hm => by simp [Ne.symm hm])
    (fun h => (h (mem_range.mpr (by omega))).elim)]
  simp only [coeff_C_mul, coeff_X_pow, ite_true, mul_one]
  unfold schroder
  push_cast
  rw [finsetSum_coeff]
  have hsplit : (∑ k ∈ range (N + 1), (C (catalan k : ℚ) * X ^ k * P (2 * k) N).coeff n) =
      ∑ k ∈ range (n + 1), (C (catalan k : ℚ) * X ^ k * P (2 * k) N).coeff n := by
    symm
    refine sum_subset (range_mono (by omega)) (fun k hk hkn => ?_)
    rw [mem_range] at hk hkn
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    simp [show ¬ k ≤ n by omega]
  rw [hsplit]
  refine sum_congr rfl (fun k hk => ?_)
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  simp only [hkn, ite_true]
  unfold P
  rw [finsetSum_coeff, sum_eq_single (n - k) (fun m _ hm => by simp [Ne.symm hm])
    (fun h => (h (mem_range.mpr (by omega))).elim)]
  simp only [coeff_C_mul, coeff_X_pow, ite_true, mul_one]
  rw [show n - k + 2 * k = n + k by omega]
  ring

private lemma cat_quad (N : ℕ) : Agree N (Cat N) (1 + X * Cat N ^ 2) := by
  intro k hk
  have hcatC : ∀ m ≤ N, (Cat N).coeff m = (catalan m : ℚ) := by
    intro m hm
    unfold Cat
    rw [finsetSum_coeff, sum_eq_single m (fun r _ hr => by simp [Ne.symm hr])
      (fun hf => (hf (mem_range.mpr (by omega))).elim)]
    simp
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · rw [hcatC 0 hk]
    simp [coeff_add, coeff_one, mul_coeff_zero, coeff_X_zero, catalan_zero]
  · have hxk : (X * Cat N ^ 2).coeff k = (Cat N ^ 2).coeff (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hkpos, coeff_X_mul]
    rw [hcatC k hk, coeff_add, coeff_one, if_neg hkpos.ne', zero_add, hxk, sq, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hcat : catalan k = ∑ i ∈ range k, catalan i * catalan (k - 1 - i) := by
      rw [show k = (k - 1) + 1 by omega, catalan_succ',
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [Nat.succ_eq_add_one, show k - 1 + 1 = k by omega]
    rw [hcat]
    push_cast
    rw [Nat.succ_eq_add_one, show k - 1 + 1 = k by omega]
    refine sum_congr rfl (fun i hi => ?_)
    have hi' := mem_range.mp hi
    rw [hcatC i (by omega), hcatC (k - 1 - i) (by omega)]

private lemma agree_comp_zero {N : ℕ} {f g h : Polynomial ℚ}
    (h0 : h.coeff 0 = 0) (hfg : Agree N f g) : Agree N (f.comp h) (g.comp h) := by
  have hpow : ∀ i : ℕ, N < i → Agree N (h ^ i) 0 := by
    intro i hi k hk
    obtain ⟨r, rfl⟩ : ∃ r, h = X * r := ⟨h.divX, (X_mul_divX_add h).symm.trans (by simp [h0])⟩
    rw [mul_pow, coeff_X_pow_mul']
    simp [show ¬ i ≤ k by omega]
  have hsum : ∀ F : Polynomial ℚ, Agree N (F.comp h) (∑ i ∈ range (N + 1), C (F.coeff i) * h ^ i) := by
    intro F k hk
    rw [comp_eq_sum_left, sum_def, finsetSum_coeff, finsetSum_coeff]
    have hsub : (F.support ∩ range (N + 1)) ⊆ range (N + 1) := inter_subset_right
    rw [← sum_subset hsub (fun i hi hni => by
      simp only [mem_inter, mem_range, not_and] at hni
      have : i ∉ F.support := fun hs => hni hs (mem_range.mp hi)
      simp [notMem_support_iff.mp this])]
    rw [← sum_subset (inter_subset_left : F.support ∩ range (N + 1) ⊆ F.support) (fun i hi hni => by
      have hiN : N < i := by
        simp only [mem_inter, not_and] at hni
        by_contra hle; exact hni hi (mem_range.mpr (by omega))
      rw [coeff_C_mul, hpow i hiN k hk, coeff_zero, mul_zero])]
  refine agree_trans (hsum f) (agree_trans (agree_sum (range (N + 1)) _ _ (fun i hi => ?_)) (agree_symm (hsum g)))
  rw [hfg i (Nat.lt_succ_iff.mp (mem_range.mp hi))]
  exact agree_refl N _

private lemma one_sub_S_quad (N : ℕ) : Agree N ((1 - X) * S N) (1 + X * S N ^ 2) := by
  let Y := X * P 1 N
  have hY0 : Y.coeff 0 = 0 := by simp [Y]
  have hS1 : Agree N ((1 - X) * S N) (∑ k ∈ range (N + 1), C (catalan k : ℚ) * Y ^ k) := by
    refine agree_trans (agree_mul (agree_refl N (1 - X)) (S_agree_sum_P N)) ?_
    rw [mul_sum]
    refine agree_sum (range (N + 1)) _ _ (fun k _ => ?_)
    have he1 : (1 - X) * (C (catalan k : ℚ) * X ^ k * P (2 * k) N) =
        C (catalan k : ℚ) * X ^ k * ((1 - X) * P (2 * k) N) := by ring
    have he2 : C (catalan k : ℚ) * Y ^ k = C (catalan k : ℚ) * X ^ k * P 1 N ^ k := by
      dsimp [Y]; ring
    rw [he1, he2]
    exact agree_mul (agree_refl N _) (one_sub_mul_P_even k N)
  have hcomp_eq : (Cat N).comp Y = ∑ k ∈ range (N + 1), C (catalan k : ℚ) * Y ^ k := by
    unfold Cat
    rw [Polynomial.sum_comp]
    refine sum_congr rfl (fun k _ => by simp)
  have hCatY : Agree N ((1 - X) * S N) ((Cat N).comp Y) := by
    rw [hcomp_eq]; exact hS1
  have hquadY : Agree N ((Cat N).comp Y) (1 + Y * ((Cat N).comp Y) ^ 2) := by
    have hq := agree_comp_zero hY0 (cat_quad N)
    simpa only [add_comp, one_comp, mul_comp, X_comp, pow_comp] using hq
  have hsub1 : Agree N ((1 - X) * S N) (1 + Y * ((1 - X) * S N) ^ 2) :=
    agree_trans hCatY (agree_trans hquadY (agree_add (agree_refl N 1) (agree_mul (agree_refl N Y) (agree_pow (agree_symm hCatY) 2))))
  have hY_elim : Agree N (Y * (1 - X) ^ 2) X := by
    have he : Y * (1 - X) ^ 2 = X * (P 1 N * (1 - X) ^ 2) := by dsimp [Y]; ring
    rw [he]
    simpa using agree_mul (agree_refl N X) (P_pow_mul 1 N)
  have he2 : Y * ((1 - X) * S N) ^ 2 = (Y * (1 - X) ^ 2) * S N ^ 2 := by ring
  rw [he2] at hsub1
  exact agree_trans hsub1 (agree_add (agree_refl N 1) (agree_mul hY_elim (agree_refl N _)))

private lemma schroder_conv (k : ℕ) (hk : 1 ≤ k) :
    schroder k = schroder (k - 1) + ∑ j ∈ range k, schroder j * schroder (k - 1 - j) := by
  have h := one_sub_S_quad k k le_rfl
  have hx1 : (X * S k).coeff k = (S k).coeff (k - 1) := by
    conv_lhs => arg 2; rw [← Nat.sub_add_cancel hk]
    rw [coeff_X_mul]
  have hx2 : (X * S k ^ 2).coeff k = (S k ^ 2).coeff (k - 1) := by
    conv_lhs => arg 2; rw [← Nat.sub_add_cancel hk]
    rw [coeff_X_mul]
  rw [sub_mul, one_mul, coeff_sub, hx1] at h
  rw [coeff_add, coeff_one, if_neg (by omega : k ≠ 0), zero_add, hx2] at h
  have hS : ∀ j ≤ k, (S k).coeff j = (schroder j : ℚ) := by
    intro j hj
    unfold S
    rw [finsetSum_coeff, sum_eq_single j (fun m _ hm => by simp [Ne.symm hm])
      (fun hf => (hf (mem_range.mpr (by omega))).elim)]
    simp
  rw [hS k le_rfl, hS (k - 1) (by omega), sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  have hsum : (∑ i ∈ range (k - 1 + 1), (S k).coeff i * (S k).coeff (k - 1 - i)) =
      ∑ j ∈ range k, (schroder j : ℚ) * (schroder (k - 1 - j) : ℚ) := by
    rw [show k - 1 + 1 = k by omega]
    refine sum_congr rfl (fun j hj => ?_)
    have hj' := mem_range.mp hj
    rw [hS j (by omega), hS (k - 1 - j) (by omega)]
  rw [hsum] at h
  have hQ : (schroder k : ℚ) = (schroder (k - 1) : ℚ) + ∑ j ∈ range k, (schroder j : ℚ) * (schroder (k - 1 - j) : ℚ) := by
    linarith
  exact_mod_cast hQ

private lemma schroder_rec (k : ℕ) (hk : 1 ≤ k) :
    (k + 2) * schroder (k + 1) + (k - 1) * schroder (k - 1) = (6 * k + 3) * schroder k := by
  let N := k + 2
  have hquad := one_sub_S_quad N
  have hderiv : Agree (N - 1) ((1 - X) * S N).derivative (1 + X * S N ^ 2).derivative :=
    agree_deriv (agree_mono (by dsimp [N]; omega) hquad)
  have hd_lhs : ((1 - X) * S N).derivative = -S N + (1 - X) * (S N).derivative := by
    rw [derivative_mul, derivative_sub, derivative_one, derivative_X]
    ring
  have hd_rhs : (1 + X * S N ^ 2).derivative = S N ^ 2 + 2 * X * S N * (S N).derivative := by
    rw [derivative_add, derivative_one, zero_add, derivative_mul, derivative_X, derivative_pow]
    simp only [Nat.cast_ofNat, map_ofNat]
    ring
  have hlin : Agree (N - 1) ((2 * X * S N - (1 - X)) * (S N).derivative + (S N ^ 2 + S N)) 0 := by
    intro j hj
    have he : (2 * X * S N - (1 - X)) * (S N).derivative + (S N ^ 2 + S N) =
        (1 + X * S N ^ 2).derivative - ((1 - X) * S N).derivative := by
      rw [hd_lhs, hd_rhs]
      ring
    rw [he, coeff_sub, hderiv j hj, sub_self, coeff_zero]
  have hsq : Agree N ((2 * X * S N - (1 - X)) ^ 2) (1 - 6 * X + X ^ 2) := by
    have he1 : (2 * X * S N - (1 - X)) ^ 2 = 4 * X * (X * S N ^ 2 - (1 - X) * S N) + (1 - X) ^ 2 := by ring
    have he2 : Agree N (X * S N ^ 2 - (1 - X) * S N) (-1) := by
      intro j hj
      have := hquad j hj
      simp only [coeff_sub, coeff_add, coeff_one, coeff_neg] at this ⊢
      linarith
    rw [he1]
    have h1 := agree_add (agree_mul (agree_refl N (4 * X)) he2) (agree_refl N ((1 - X) ^ 2))
    refine agree_trans h1 ?_
    intro j _; congr 1; ring
  have hXprod : Agree (N - 1) (X * ((2 * X * S N - (1 - X)) * (S N ^ 2 + S N)))
      ((1 - 3 * X) * S N - (1 + X)) := by
    have he1 : X * ((2 * X * S N - (1 - X)) * (S N ^ 2 + S N)) =
        (2 * X * S N - (1 - X)) * ((X * S N ^ 2) + X * S N) := by ring
    have he2 : Agree N (X * S N ^ 2) ((1 - X) * S N - 1) := by
      intro j hj
      have := hquad j hj
      simp only [coeff_sub, coeff_add, coeff_one] at this ⊢
      linarith
    have he3 := agree_mono (by omega : N - 1 ≤ N)
      (agree_mul (agree_refl N (2 * X * S N - (1 - X))) (agree_add he2 (agree_refl N (X * S N))))
    rw [he1]
    refine agree_trans he3 ?_
    have he4 : (2 * X * S N - (1 - X)) * ((1 - X) * S N - 1 + X * S N) =
        2 * (X * S N ^ 2) - (1 + X) * S N + (1 - X) := by ring
    rw [he4]
    have he5 := agree_mono (by omega : N - 1 ≤ N) (agree_add (agree_sub (agree_smul 2 he2) (agree_refl N ((1 + X) * S N))) (agree_refl N (1 - X)))
    refine agree_trans he5 ?_
    intro j _; congr 1; simp only [map_ofNat]; ring
  have hode : Agree (N - 1) (X * (1 - 6 * X + X ^ 2) * (S N).derivative + ((1 - 3 * X) * S N - (1 + X))) 0 := by
    have hm1 := agree_mul (agree_refl (N - 1) (X * (2 * X * S N - (1 - X)))) hlin
    have heL : X * (2 * X * S N - (1 - X)) * ((2 * X * S N - (1 - X)) * (S N).derivative + (S N ^ 2 + S N)) =
        X * (2 * X * S N - (1 - X)) ^ 2 * (S N).derivative +
        X * ((2 * X * S N - (1 - X)) * (S N ^ 2 + S N)) := by ring
    rw [heL] at hm1
    have hL2 := agree_add (agree_mul (agree_mul (agree_refl (N - 1) X) (agree_mono (by omega : N - 1 ≤ N) hsq)) (agree_refl (N - 1) (S N).derivative)) hXprod
    exact agree_trans (agree_symm hL2) (by simpa using hm1)
  have hk_mem : k + 1 ≤ N - 1 := by dsimp [N]; omega
  have hS : ∀ j ≤ N, (S N).coeff j = (schroder j : ℚ) := by
    intro j hj
    unfold S
    rw [finsetSum_coeff, sum_eq_single j (fun m _ hm => by simp [Ne.symm hm])
      (fun hf => (hf (mem_range.mpr (by dsimp [N] at hj; omega))).elim)]
    simp
  have hd_S : ∀ j ≤ N - 1, (S N).derivative.coeff j = ((j : ℚ) + 1) * (schroder (j + 1) : ℚ) := by
    intro j hj
    rw [coeff_derivative, hS (j + 1) (by dsimp [N] at hj ⊢; omega)]
    ring
  have hode2 : Agree (N - 1)
      ((X - C 6 * X ^ 2 + X ^ 3) * (S N).derivative + (S N - C 3 * (X * S N) - 1 - X)) 0 := by
    refine agree_trans (agree_symm ?_) hode
    intro j _
    congr 1
    simp only [map_ofNat]
    ring
  have hc := hode2 (k + 1) hk_mem
  rw [coeff_zero, coeff_add, coeff_sub, coeff_sub, coeff_sub, add_mul, sub_mul,
    coeff_add, coeff_sub, coeff_X_mul, mul_assoc (C 6), coeff_C_mul, coeff_X_pow_mul',
    coeff_X_pow_mul', coeff_C_mul, coeff_X_mul, coeff_one, coeff_X] at hc
  have h1 : ¬ k + 1 = 0 := by omega
  have h2 : ¬ 1 = k + 1 := by omega
  have hle2 : 2 ≤ k + 1 := by omega
  simp only [h1, h2, hle2, ite_true, ite_false, sub_zero] at hc
  rw [show k + 1 - 2 = k - 1 by omega] at hc
  rw [hd_S k (by dsimp [N]; omega), hd_S (k - 1) (by dsimp [N]; omega)] at hc
  rw [hS (k + 1) (by dsimp [N]; omega), hS k (by dsimp [N]; omega)] at hc
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp only [show ¬ 3 ≤ (2 : ℕ) by omega, ite_false, add_zero] at hc
    have hQ : (3 : ℚ) * (schroder 2 : ℚ) = 9 * (schroder 1 : ℚ) := by
      simp at hc
      linarith
    have hN : 3 * schroder 2 = 9 * schroder 1 := by exact_mod_cast hQ
    simp [hN]
  · have hle3 : 3 ≤ k + 1 := by omega
    simp only [hle3, ite_true] at hc
    rw [show k + 1 - 3 = k - 2 by omega, hd_S (k - 2) (by dsimp [N]; omega)] at hc
    rw [show k - 2 + 1 = k - 1 by omega, show ((k - 2 : ℕ) : ℚ) + 1 = (k : ℚ) - 1 by
      have : (2 : ℚ) ≤ k := by exact_mod_cast hk2
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring] at hc
    have hk_sub : ((k - 1 : ℕ) : ℚ) + 1 = (k : ℚ) := by
      have : (1 : ℚ) ≤ k := by exact_mod_cast hk
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hk_sub, show k - 1 + 1 = k by omega] at hc
    have hk1_cast : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
      rw [Nat.cast_sub hk]
      simp
    have hQ : ((k : ℚ) + 2) * (schroder (k + 1) : ℚ) + ((k - 1 : ℕ) : ℚ) * (schroder (k - 1) : ℚ) =
        (6 * (k : ℚ) + 3) * (schroder k : ℚ) := by
      rw [hk1_cast]
      linarith
    exact_mod_cast hQ

private lemma schroder_one : schroder 1 = 2 := by
  simp [schroder, catalan_eq_centralBinom_div]
  decide

private lemma gcd_schroder_lt {p : ℕ} (hp : p.Prime) (hp13 : 13 < p) :
    ∀ r : ℕ, r + 2 < p → p ∣ schroder r → p ∣ schroder (r + 1) → False := by
  intro r
  induction r with
  | zero =>
    intro _ _ h1
    rw [schroder_one] at h1
    have := Nat.le_of_dvd (by decide) h1
    omega
  | succ r ih =>
    intro hrp hr1 hr2
    have hrec := schroder_rec (r + 1) (by omega)
    have hdiv : p ∣ r * schroder r := by
      have hl : p ∣ (r + 1 + 2) * schroder (r + 1 + 1) := dvd_mul_of_dvd_right hr2 _
      have hr : p ∣ (6 * (r + 1) + 3) * schroder (r + 1) := dvd_mul_of_dvd_right hr1 _
      rw [show r + 1 - 1 = r by omega] at hrec
      have heq : r * schroder r + (r + 1 + 2) * schroder (r + 1 + 1) = (6 * (r + 1) + 3) * schroder (r + 1) := by
        linarith
      exact (Nat.dvd_add_left hl).mp (heq ▸ hr)
    rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hrpos
    · rw [schroder_one] at hr1
      have := Nat.le_of_dvd (by decide) hr1
      omega
    · have hpr : p ∣ schroder r := (hp.dvd_mul.mp hdiv).resolve_left (fun hd => by
        have := Nat.le_of_dvd hrpos hd
        omega)
      exact ih (by omega) hpr hr1

private noncomputable def ts (i : ℕ) : ℤ :=
  match i with
  | 0 => 1
  | 1 => -2
  | j + 2 => -(schroder (j + 1) : ℤ)

private lemma ts_conv (k : ℕ) :
    (∑ i ∈ range (k + 1), ts i * (schroder (k - i) : ℤ)) = if k = 0 then 1 else 0 := by
  rcases k with _ | _ | k
  · simp [ts, schroder]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp [ts, schroder_one, show schroder 0 = 1 by simp [schroder]]
  · have hsum : (∑ i ∈ range (k + 2 + 1), ts i * (schroder (k + 2 - i) : ℤ)) =
        ts 0 * (schroder (k + 2) : ℤ) + ts 1 * (schroder (k + 1) : ℤ) +
          ∑ j ∈ range (k + 1), -(schroder (j + 1) : ℤ) * (schroder (k - j) : ℤ) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.sub_zero, show k + 2 - 1 = k + 1 by omega]
      have hterm : ∀ x ∈ range (k + 1), ts (x + 1 + 1) * (schroder (k + 2 - (x + 1 + 1)) : ℤ) =
          -(schroder (x + 1) : ℤ) * (schroder (k - x) : ℤ) := fun x _ => by
        rw [show k + 2 - (x + 1 + 1) = k - x by omega, show x + 1 + 1 = x + 2 by omega]
        simp only [ts]
      rw [Finset.sum_congr rfl hterm]
      simp only [ts]
      ring
    rw [hsum]
    simp only [ts, one_mul]
    rw [show (-2 : ℤ) * (schroder (k + 1) : ℤ) = -2 * (schroder (k + 1) : ℤ) by ring]
    have hconv := schroder_conv (k + 2) (by omega)
    rw [show k + 2 - 1 = k + 1 by omega, Finset.sum_range_succ'] at hconv
    simp only [Nat.sub_zero, show schroder 0 = 1 by simp [schroder], one_mul] at hconv
    have hconvZ : (schroder (k + 2) : ℤ) = 2 * (schroder (k + 1) : ℤ) +
        ∑ j ∈ range (k + 1), (schroder (j + 1) : ℤ) * (schroder (k - j) : ℤ) := by
      have : (∑ x ∈ range (k + 1), schroder (x + 1) * schroder (k + 1 - (x + 1))) =
          ∑ j ∈ range (k + 1), schroder (j + 1) * schroder (k - j) :=
        Finset.sum_congr rfl (fun x _ => by rw [show k + 1 - (x + 1) = k - x by omega])
      rw [this] at hconv
      zify at hconv
      linarith
    have hneg : (∑ j ∈ range (k + 1), -(schroder (j + 1) : ℤ) * (schroder (k - j) : ℤ)) =
        -(∑ j ∈ range (k + 1), (schroder (j + 1) : ℤ) * (schroder (k - j) : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hneg, hconvZ]
    simp only [show ¬ k + 2 = 0 by omega, ite_false]
    ring

private lemma gap_2n_sub_one {p n : ℕ} [Fact p.Prime] (hn : 13 < n) (hnPrime : n.Prime)
    (hnp : n + 12 ≤ p) (hdiv : schroderPoly p (n - 1) ∣ (X ^ (p - 1) - 1 : (ZMod p)[X])) :
    2 * n - 1 ≤ p := by
  obtain ⟨q, hq⟩ := hdiv
  have hp : p.Prime := Fact.out
  have hf : schroderPoly p (n - 1) ≠ 0 :=
    ne_zero_of_natDegree_gt (by rw [sch_degree]; omega : 0 < (schroderPoly p (n - 1)).natDegree)
  have htop : (X ^ (p - 1) - 1 : (ZMod p)[X]).natDegree = p - 1 :=
    natDegree_X_pow_sub_C
  have hq0 : q ≠ 0 := by
    intro h0
    have hz : (X ^ (p - 1) - 1 : (ZMod p)[X]) = 0 := by rw [hq, h0, mul_zero]
    rw [hz, natDegree_zero] at htop
    omega
  have hdeg : q.natDegree = p - n := by
    have hdegm := congrArg natDegree hq
    rw [htop, natDegree_mul hf hq0, sch_degree] at hdegm
    omega
  have hrev_q : ∀ k ≤ n - 1, q.reverse.coeff k = (ts k : ZMod p) := by
    have hrev_sch : ∀ i ≤ n - 1, (schroderPoly p (n - 1)).reverse.coeff i = (schroder i : ZMod p) := by
      intro i hi
      rw [coeff_reverse, sch_degree, revAt_le hi, sch_coeff p (n - 1) _ (Nat.sub_le _ _),
        show n - 1 - (n - 1 - i) = i by omega]
    have hrhs : ∀ k ≤ n - 1, (X ^ (p - 1) - 1 : (ZMod p)[X]).reverse.coeff k = if k = 0 then 1 else 0 := by
      intro k hk
      have hk_le : k ≤ p - 1 := by omega
      rw [coeff_reverse, htop, revAt_le hk_le, coeff_sub, coeff_X_pow, coeff_one]
      have hne0 : p - 1 - k ≠ 0 := by omega
      have heqp : (p - 1 - k = p - 1) ↔ k = 0 := by omega
      simp [hne0, heqp]
    have hcon : ∀ k ≤ n - 1,
        (∑ i ∈ range (k + 1), q.reverse.coeff i * (schroder (k - i) : ZMod p)) =
          if k = 0 then 1 else 0 := by
      intro k hk
      have he : q.reverse * (schroderPoly p (n - 1)).reverse = (X ^ (p - 1) - 1 : (ZMod p)[X]).reverse := by
        rw [hq, reverse_mul_of_domain, mul_comm]
      rw [← hrhs k hk, ← he, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine sum_congr rfl (fun i hi => ?_)
      have hi' := mem_range.mp hi
      rw [hrev_sch (k - i) (by omega)]
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have hc := hcon k hk
      rw [sum_range_succ, Nat.sub_self, show schroder 0 = 1 by simp [schroder], Nat.cast_one, mul_one] at hc
      have hsum : (∑ i ∈ range k, q.reverse.coeff i * (schroder (k - i) : ZMod p)) =
          ∑ i ∈ range k, (ts i : ZMod p) * (schroder (k - i) : ZMod p) := by
        refine sum_congr rfl (fun i hi => ?_)
        have hi' := mem_range.mp hi
        rw [ih i hi' (by omega)]
      rw [hsum] at hc
      have ht := congrArg (fun z : ℤ => (z : ZMod p)) (ts_conv k)
      push_cast at ht
      rw [sum_range_succ, Nat.sub_self, show schroder 0 = 1 by simp [schroder], Nat.cast_one, mul_one] at ht
      by_cases h0 : k = 0
      · simp only [h0, if_true] at hc ht ⊢
        exact add_left_cancel (hc.trans ht.symm)
      · simp only [h0, if_false] at hc ht
        exact add_left_cancel (hc.trans ht.symm)
  by_contra! hbad
  have hodd_n : Odd n := hnPrime.odd_of_ne_two (by omega)
  have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
  have hp_le : p ≤ 2 * n - 3 := by
    obtain ⟨a, ha⟩ := hodd_n
    obtain ⟨b, hb⟩ := hodd_p
    omega
  have hm1 : p - n + 1 ≤ n - 2 := by omega
  have hm2 : p - n + 2 ≤ n - 1 := by omega
  have hq_deg : q.reverse.natDegree ≤ p - n := q.reverse_natDegree_le.trans_eq hdeg
  have hz1 : q.reverse.coeff (p - n + 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by omega : q.reverse.natDegree < p - n + 1)
  have hz2 : q.reverse.coeff (p - n + 2) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by omega : q.reverse.natDegree < p - n + 2)
  rw [hrev_q (p - n + 1) (by omega)] at hz1
  rw [hrev_q (p - n + 2) (by omega)] at hz2
  have hts1 : ts (p - n + 1) = -(schroder (p - n) : ℤ) := by
    rw [show p - n + 1 = (p - n - 1) + 2 by omega]
    simp only [ts, show p - n - 1 + 1 = p - n by omega]
  have hts2 : ts (p - n + 2) = -(schroder (p - n + 1) : ℤ) := by
    simp only [ts]
  rw [hts1, Int.cast_neg, neg_eq_zero, Int.cast_natCast] at hz1
  rw [hts2, Int.cast_neg, neg_eq_zero, Int.cast_natCast] at hz2
  exact gcd_schroder_lt hp (by omega) (p - n) (by omega)
    ((ZMod.natCast_eq_zero_iff _ _).mp hz1) ((ZMod.natCast_eq_zero_iff _ _).mp hz2)

private def schPair : ℕ → ℕ × ℕ
  | 0 => (1, 2)
  | k + 1 =>
    let p := schPair k
    (p.2, ((6 * (k + 1) + 3) * p.2 - k * p.1) / (k + 3))

private lemma schPair_eq : ∀ k : ℕ, schPair k = (schroder k, schroder (k + 1)) := by
  intro k
  induction k with
  | zero => simp [schPair, schroder_one, show schroder 0 = 1 by simp [schroder]]
  | succ k ih =>
    rw [schPair, ih]
    refine Prod.ext rfl ?_
    have hrec := schroder_rec (k + 1) (by omega)
    rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega,
      show k + 1 - 1 = k by omega] at hrec
    have heq : (6 * (k + 1) + 3) * schroder (k + 1) - k * schroder k = (k + 3) * schroder (k + 2) := by
      omega
    rw [heq, Nat.mul_div_right _ (by omega)]

private def coprimeSmall (p : ℕ) : Bool :=
  p % 2 != 0 && p % 3 != 0 && p % 5 != 0 && p % 7 != 0 && p % 11 != 0 &&
  p % 13 != 0 && p % 17 != 0 && p % 19 != 0 && p % 23 != 0 && p % 29 != 0 && p % 31 != 0

private def checkTree (v hi : ℕ) : ℕ → ℕ → Bool
  | 0, lo => decide (hi ≤ lo) || !coprimeSmall lo || v % lo != 0
  | d + 1, lo => checkTree v hi d lo && checkTree v hi d (lo + 2 ^ d)

private lemma checkTree_sound (v hi d lo p : ℕ) (h : checkTree v hi d lo = true)
    (hlo : lo ≤ p) (hhi : p < lo + 2 ^ d) (hbound : p < hi) (hc : coprimeSmall p = true) :
    v % p ≠ 0 := by
  induction d generalizing lo with
  | zero =>
    have hpeq : p = lo := by simp at hhi; omega
    subst hpeq
    simpa [checkTree, hc, Nat.not_le.mpr hbound] using h
  | succ d ih =>
    simp only [checkTree, Bool.and_eq_true] at h
    by_cases hlt : p < lo + 2 ^ d
    · exact ih lo h.1 hlo hlt
    · have hge : lo + 2 ^ d ≤ p := Nat.le_of_not_lt hlt
      have hhi' : p < (lo + 2 ^ d) + 2 ^ d := by
        rw [Nat.pow_succ, mul_two] at hhi
        omega
      exact ih (lo + 2 ^ d) h.2 hge hhi'

private lemma sch17_val : (schPair 17).1 = 111818026018 := by decide +kernel
private lemma sch19_val : (schPair 19).1 = 3236724317174 := by decide +kernel
private lemma sch23_val : (schPair 23).1 = 2832923350929742 := by decide +kernel
private lemma sch29_val : (schPair 29).1 = 79228031819993134650 := by decide +kernel
private lemma sch31_val : (schPair 31).1 = 2441263009246175852478 := by decide +kernel

private lemma small_dvd_check_17 : checkTree 111818026018 306 9 33 = true := by decide +kernel
private lemma small_dvd_check_19 : checkTree 3236724317174 380 9 37 = true := by decide +kernel
private lemma small_dvd_check_23 : checkTree 2832923350929742 552 9 45 = true := by decide +kernel
private lemma small_dvd_check_29 : checkTree 79228031819993134650 870 10 57 = true := by decide +kernel
private lemma small_dvd_check_31 : checkTree 2441263009246175852478 992 10 61 = true := by decide +kernel

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_oeis_a006318_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 n hn hnPrime p hp hnp hrange h0 h1_ne hdiv
  let : Fact p.Prime := ⟨hp⟩
  have h2n : 2 * n - 1 ≤ p := gap_2n_sub_one hn hnPrime hnp hdiv
  by_cases hn37 : 37 ≤ n
  · rcases eq_or_lt_of_le h2n with hp_eq | hp_gt
    · subst hp_eq
      rw [show 2 * n - 1 - 1 = 2 * n - 2 by omega] at hdiv
      exact h1 n hn37 hnPrime hp h0 h1_ne hdiv
    · have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
      have h2n1 : 2 * n + 1 ≤ p := by
        obtain ⟨k, hk⟩ := hp_odd
        omega
      have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by
        obtain ⟨k, hk⟩ := hp_odd
        omega
      rcases hmod4 with h41 | h43
      · exact h2 n hn37 hnPrime p hp h2n1 hrange h41 h0 h1_ne hdiv
      · exact h3 n hn37 hnPrime p hp h2n1 hrange h43 h0 h1_ne hdiv
  · have hn_mod_ne : ∀ q : ℕ, 1 < q → q ≤ 5 → n % q ≠ 0 := by
      intro q hq1 hq5 hm
      have hq : q ∣ n := Nat.dvd_of_mod_eq_zero hm
      rcases hnPrime.eq_one_or_self_of_dvd q hq with h1 | h1 <;> omega
    have hn2 := hn_mod_ne 2 (by omega) (by omega)
    have hn3 := hn_mod_ne 3 (by omega) (by omega)
    have hn5 := hn_mod_ne 5 (by omega) (by omega)
    have hsmall : n = 17 ∨ n = 19 ∨ n = 23 ∨ n = 29 ∨ n = 31 := by
      have hn_le36 : n ≤ 36 := by omega
      interval_cases n <;> omega
    have hp33 : 33 ≤ p := by
      rcases hsmall with rfl | rfl | rfl | rfl | rfl <;> omega
    have hmod_ne : ∀ q : ℕ, 1 < q → q ≤ 31 → p % q ≠ 0 := by
      intro q hq1 hq31 hm
      have hq : q ∣ p := Nat.dvd_of_mod_eq_zero hm
      rcases hp.eq_one_or_self_of_dvd q hq with h1 | h1 <;> omega
    have hp2 : p % 2 = 1 := by
      have := hmod_ne 2 (by omega) (by omega)
      omega
    have hcop : coprimeSmall p = true := by
      simp [coprimeSmall, hp2, hmod_ne 3 (by omega) (by omega),
        hmod_ne 5 (by omega) (by omega), hmod_ne 7 (by omega) (by omega),
        hmod_ne 11 (by omega) (by omega), hmod_ne 13 (by omega) (by omega),
        hmod_ne 17 (by omega) (by omega), hmod_ne 19 (by omega) (by omega),
        hmod_ne 23 (by omega) (by omega), hmod_ne 29 (by omega) (by omega),
        hmod_ne 31 (by omega) (by omega)]
    have hdvd : (schPair n).1 % p = 0 := by
      rw [(congrArg Prod.fst (schPair_eq n))]
      exact Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    rcases hsmall with rfl | rfl | rfl | rfl | rfl
    · rw [sch17_val] at hdvd; exact checkTree_sound 111818026018 306 9 33 p small_dvd_check_17 (by omega) (by omega) (by omega) hcop hdvd
    · rw [sch19_val] at hdvd; exact checkTree_sound 3236724317174 380 9 37 p small_dvd_check_19 (by omega) (by omega) (by omega) hcop hdvd
    · rw [sch23_val] at hdvd; exact checkTree_sound 2832923350929742 552 9 45 p small_dvd_check_23 (by omega) (by omega) (by omega) hcop hdvd
    · rw [sch29_val] at hdvd; exact checkTree_sound 79228031819993134650 870 10 57 p small_dvd_check_29 (by omega) (by omega) (by omega) hcop hdvd
    · rw [sch31_val] at hdvd; exact checkTree_sound 2441263009246175852478 992 10 61 p small_dvd_check_31 (by omega) (by omega) (by omega) hcop hdvd

end OMA.R_oeis_a006318_R1_H1_R1_H2_R1_H1_R1
