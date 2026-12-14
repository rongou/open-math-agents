import OMAStatements.S_arxiv_2310_01705
import Mathlib

-- Lemma 2.3 and Example 2.7 of arXiv:2310.01705. For the lemma, evaluate the factorization at 0
-- for the constant coefficient, and compare norms of leading coefficients (the roots of unity
-- have norm 1) for the leading coefficient. The example is a list of polynomial identities;
-- the positive sign is impossible for f₁ and f₂ because their constant terms are negative.


open Polynomial OMA.S_arxiv_2310_01705

theorem eval_zero_prod (g : ℤ[X]) (ζ : ℂ) (n : ℕ) :
    (∏ i ∈ Finset.range n, (g.map (Int.castRingHom ℂ)).comp (C (ζ ^ i) * X)).eval 0 =
      ((g.eval 0 : ℤ) : ℂ) ^ n := by
  rw [eval_prod]
  simp [eval_comp, eval_map, eval₂_at_zero, coeff_zero_eq_eval_zero]

theorem norm_leadingCoeff_prod (g : ℤ[X]) (ζ : ℂ) (n : ℕ) (hζ : ‖ζ‖ = 1) :
    ‖(∏ i ∈ Finset.range n,
      (g.map (Int.castRingHom ℂ)).comp (C (ζ ^ i) * X)).leadingCoeff‖ =
      |(g.leadingCoeff : ℝ)| ^ n := by
  have hζ0 : ζ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hζ
    exact zero_ne_one hζ
  rw [leadingCoeff_prod, norm_prod]
  have : ∀ i ∈ Finset.range n,
      ‖((g.map (Int.castRingHom ℂ)).comp (C (ζ ^ i) * X)).leadingCoeff‖ =
        |(g.leadingCoeff : ℝ)| := by
    intro i _
    have hz : ζ ^ i ≠ 0 := pow_ne_zero _ hζ0
    rw [leadingCoeff_comp (by rw [natDegree_C_mul_X _ hz]; exact one_ne_zero),
      leadingCoeff_map_of_injective (RingHom.injective_int (Int.castRingHom ℂ))]
    simp [hζ]
  rw [Finset.prod_congr rfl this]
  simp

theorem lemma23 (n : ℕ) (Δ : ℤ[X]) (hn : 2 ≤ n) (h : IsHartley n Δ) :
    (∃ c : ℤ, |Δ.leadingCoeff| = c ^ n) ∧ (∃ d : ℤ, |Δ.coeff 0| = d ^ n) := by
  obtain ⟨g, ζ, hζ, h⟩ := h
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  have hlc : ((Δ.comp (X ^ n)).map (Int.castRingHom ℂ)).leadingCoeff = (Δ.leadingCoeff : ℂ) := by
    rw [leadingCoeff_map_of_injective (RingHom.injective_int (Int.castRingHom ℂ)),
      leadingCoeff_comp (by rw [natDegree_X_pow]; omega)]
    simp
  have hev : ((Δ.comp (X ^ n)).map (Int.castRingHom ℂ)).eval 0 = ((Δ.coeff 0 : ℤ) : ℂ) := by
    have : n ≠ 0 := by omega
    simp [eval_map, eval₂_at_zero, coeff_zero_eq_eval_zero, eval_comp, this]
  constructor
  · refine ⟨|g.leadingCoeff|, ?_⟩
    have h1 : ‖(Δ.leadingCoeff : ℂ)‖ = |(g.leadingCoeff : ℝ)| ^ n := by
      rw [← hlc, ← norm_leadingCoeff_prod g ζ n hζ1]
      rcases h with h | h
      · rw [h]
      · rw [h, leadingCoeff_neg, norm_neg]
    rw [Complex.norm_intCast] at h1
    exact_mod_cast h1
  · refine ⟨|g.eval 0|, ?_⟩
    have h2 : ((Δ.coeff 0 : ℤ) : ℂ) = ((g.eval 0 : ℤ) : ℂ) ^ n ∨
        ((Δ.coeff 0 : ℤ) : ℂ) = -((g.eval 0 : ℤ) : ℂ) ^ n := by
      rw [← hev, ← eval_zero_prod g ζ n]
      rcases h with h | h
      · left; rw [h]
      · right; rw [h, eval_neg]
    rcases h2 with h2 | h2
    · have h3 : Δ.coeff 0 = (g.eval 0) ^ n := by exact_mod_cast h2
      rw [h3, abs_pow]
    · have h3 : Δ.coeff 0 = -(g.eval 0) ^ n := by exact_mod_cast h2
      rw [h3, abs_neg, abs_pow]

theorem key : Δ₀.comp (X ^ 2) = (h₁ * h₂) * (h₁ * h₂).comp (-X) := by
  simp only [Δ₀, h₁, h₂]
  simp
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_01705.main := by
  refine ⟨lemma23, ?_, ?_, key, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨h₁ * h₂, -1, IsPrimitiveRoot.neg_one 0 (by norm_num), Or.inl ?_⟩
    rw [key]
    simp [Finset.prod_range_succ, Polynomial.map_comp]
  · simp only [Δ₀, f₁, f₂]
    ring
  · simp only [h₁, h₂]
    ring
  · simp only [f₁, h₁]
    simp
    ring
  · simp only [f₂, h₂]
    simp
    ring
  · rintro ⟨g, hg⟩
    have := congrArg (eval 0) hg
    simp [f₁, eval_comp] at this
    nlinarith [sq_nonneg (g.eval 0)]
  · rintro ⟨g, hg⟩
    have := congrArg (eval 0) hg
    simp [f₂, eval_comp] at this
    nlinarith [sq_nonneg (g.eval 0)]
