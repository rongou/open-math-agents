import OMAReductions.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_variants_general_interval_R1

-- The pair count is a double sum over the finitely many critical-line ordinates in (0, T]
-- (zeros of zeta in a bounded set are finite), weighted by multiplicities; the window
-- conditions are then compared pointwise.
-- Credit: @YevhenDiachenko0

namespace W11Mont
open MontgomeryPairCorrelationConjecture

noncomputable def g (γ : ℝ) : ℂ := (1 / 2 : ℂ) + Complex.I * (γ : ℂ)

theorem g_re (γ : ℝ) : (g γ).re = 1 / 2 := by simp [g]
theorem g_im (γ : ℝ) : (g γ).im = γ := by simp [g]
theorem g_of {s : ℂ} (h : s.re = 1 / 2) : g s.im = s := by
  apply Complex.ext <;> simp [g, h]

theorem fin_ord (T : ℝ) :
    {γ : ℝ | γ ∈ Set.Ioc 0 T ∧ zetaCriticalZeroMultiplicity γ ≠ 0}.Finite := by
  have hb : Bornology.IsBounded (g '' Set.Icc 0 T) :=
    (isCompact_Icc.image (by unfold g; fun_prop)).isBounded
  refine ((hb.finite_riemannZeta_zeros).image Complex.im).subset ?_
  rintro γ ⟨hγ, hm⟩
  refine ⟨g γ, ⟨⟨γ, Set.Ioc_subset_Icc_self hγ, rfl⟩, ?_⟩, g_im γ⟩
  by_contra hz
  apply hm
  simp only [zetaCriticalZeroMultiplicity, Complex.zeroCountOn_singleton]
  exact Complex.analyticOrderNatAt_eq_zero_of_ne_zero hz

theorem inner_eq (T A B c : ℝ) :
    Complex.zeroCountOn riemannZeta
        {s : ℂ | s.re = 1 / 2 ∧ s.im ∈ Set.Ioc 0 T ∧ A ≤ s.im - c ∧ s.im - c ≤ B} =
      ∑ᶠ γ ∈ {γ : ℝ | γ ∈ Set.Ioc 0 T ∧ A ≤ γ - c ∧ γ - c ≤ B}, zetaCriticalZeroMultiplicity γ := by
  have hS : {s : ℂ | s.re = 1 / 2 ∧ s.im ∈ Set.Ioc 0 T ∧ A ≤ s.im - c ∧ s.im - c ≤ B} =
      g '' {γ : ℝ | γ ∈ Set.Ioc 0 T ∧ A ≤ γ - c ∧ γ - c ≤ B} := by
    ext s
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨s.im, h2, g_of h1⟩
    · rintro ⟨γ, hγ, rfl⟩
      exact ⟨g_re γ, by rw [g_im]; exact hγ⟩
  rw [Complex.zeroCountOn, hS, finsum_mem_image]
  · simp only [zetaCriticalZeroMultiplicity, Complex.zeroCountOn_singleton, g]
  · intro x _ y _ hxy
    simpa only [g_im] using congrArg Complex.im hxy

theorem to_sum (T : ℝ) (A : Set ℝ) (hA : A ⊆ Set.Ioc 0 T) (h : ℝ → ℕ)
    (hh : ∀ γ, zetaCriticalZeroMultiplicity γ = 0 → h γ = 0) :
    ∑ᶠ γ ∈ A, h γ = ∑ γ ∈ (fin_ord T).toFinset, A.indicator h γ := by
  rw [finsum_mem_def]
  apply finsum_eq_sum_of_support_subset
  intro γ hγ
  rw [Function.mem_support] at hγ
  have hmem : γ ∈ A := by
    by_contra hn
    exact hγ (Set.indicator_of_notMem hn h)
  rw [Set.indicator_of_mem hmem] at hγ
  simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  exact ⟨hA hmem, fun hm => hγ (hh γ hm)⟩

open Classical in
theorem count_eq (T α β : ℝ) :
    zetaPairCorrelationCount T α β =
      ∑ γ₂ ∈ (fin_ord T).toFinset, ∑ γ₁ ∈ (fin_ord T).toFinset,
        if (2 * Real.pi * α / Real.log T ≤ γ₁ - γ₂ ∧ γ₁ - γ₂ ≤ 2 * Real.pi * β / Real.log T)
        then zetaCriticalZeroMultiplicity γ₂ * zetaCriticalZeroMultiplicity γ₁ else 0 := by
  unfold zetaPairCorrelationCount
  simp only [inner_eq]
  rw [to_sum T (Set.Ioc 0 T) subset_rfl _ (fun γ h => by rw [h, zero_mul])]
  apply Finset.sum_congr rfl
  intro γ₂ hγ₂
  have hγ₂' : γ₂ ∈ Set.Ioc 0 T := by
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hγ₂; exact hγ₂.1
  rw [Set.indicator_of_mem hγ₂']
  rw [to_sum T _ (fun x hx => hx.1) _ (fun γ h => h), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro γ₁ hγ₁
  have hγ₁' : γ₁ ∈ Set.Ioc 0 T := by
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hγ₁; exact hγ₁.1
  simp only [Set.indicator_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Set.mem_setOf.mp h1).2 h2
  · exact absurd (Set.mem_setOf.mpr ⟨hγ₁', h2⟩) h1
  · rw [mul_zero]

theorem key1 (A B C x : ℝ) (n : ℕ) (hAB : A ≤ B) (hBC : B ≤ C) :
    (if A ≤ x ∧ x ≤ B then n else 0) + (if B ≤ x ∧ x ≤ C then n else 0) =
      (if A ≤ x ∧ x ≤ C then n else 0) + (if B ≤ x ∧ x ≤ B then n else 0) := by
  by_cases h1 : A ≤ x <;> by_cases h2 : x ≤ B <;> by_cases h3 : B ≤ x <;> by_cases h4 : x ≤ C <;>
    simp only [h1, h2, h3, h4, and_self, and_true, true_and, and_false, false_and, ↓reduceIte,
      add_zero, zero_add] <;>
    first | rfl | omega | (exfalso; linarith)

theorem key2 (A B C D x : ℝ) (n : ℕ) (hAB : A ≤ B) (hBC : B < C) (hCD : C ≤ D) :
    (if A ≤ x ∧ x ≤ B then n else 0) + (if C ≤ x ∧ x ≤ D then n else 0) ≤
      (if A ≤ x ∧ x ≤ D then n else 0) := by
  by_cases h1 : A ≤ x <;> by_cases h2 : x ≤ B <;> by_cases h3 : C ≤ x <;> by_cases h4 : x ≤ D <;>
    simp only [h1, h2, h3, h4, and_self, and_true, true_and, and_false, false_and, ↓reduceIte,
      add_zero, zero_add] <;>
    first | omega | (exfalso; linarith)

theorem scale_le {T a b : ℝ} (hT : 1 < T) (hab : a ≤ b) :
    2 * Real.pi * a / Real.log T ≤ 2 * Real.pi * b / Real.log T :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab (by positivity)) (Real.log_pos hT).le

theorem scale_lt {T a b : ℝ} (hT : 1 < T) (hab : a < b) :
    2 * Real.pi * a / Real.log T < 2 * Real.pi * b / Real.log T :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hab (by positivity)) (Real.log_pos hT)

open Classical in
theorem h1_adj (T a b c : ℝ) (hT : 1 < T) (hab : a ≤ b) (hbc : b ≤ c) :
    zetaPairCorrelationCount T a b + zetaPairCorrelationCount T b c =
      zetaPairCorrelationCount T a c + zetaPairCorrelationCount T b b := by
  simp only [count_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
  exact key1 _ _ _ _ _ (scale_le hT hab) (scale_le hT hbc)

open Classical in
theorem h1_sep (T a b c d : ℝ) (hT : 1 < T) (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) :
    zetaPairCorrelationCount T a b + zetaPairCorrelationCount T c d ≤
      zetaPairCorrelationCount T a d := by
  simp only [count_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => ?_))
  exact key2 _ _ _ _ _ _ (scale_le hT hab) (scale_lt hT hbc) (scale_le hT hcd)

open Classical in
theorem h2_refl (T a b : ℝ) :
    zetaPairCorrelationCount T a b = zetaPairCorrelationCount T (-b) (-a) := by
  rw [count_eq, count_eq]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
  have e1 : 2 * Real.pi * -b / Real.log T = -(2 * Real.pi * b / Real.log T) := by ring
  have e2 : 2 * Real.pi * -a / Real.log T = -(2 * Real.pi * a / Real.log T) := by ring
  rw [e1, e2]
  split_ifs with h1 h2 h2
  · exact mul_comm _ _
  · exact absurd ⟨by linarith [h1.2], by linarith [h1.1]⟩ h2
  · exact absurd ⟨by linarith [h2.2], by linarith [h2.1]⟩ h1
  · rfl

end W11Mont

theorem OMA.solution : OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_variants_general_interval_R1.H1 :=
  ⟨fun T a b c hT hab hbc => W11Mont.h1_adj T a b c hT hab hbc,
   fun T a b c d hT hab hbc hcd => W11Mont.h1_sep T a b c d hT hab hbc hcd⟩
