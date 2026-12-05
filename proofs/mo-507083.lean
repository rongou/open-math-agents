import OMAStatements.S_mo_507083
import Mathlib

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_507083.main := by
  intro x y t L
  refine ⟨(∏ j, (L j + t)) + ∏ j, (L j - t), ?_, ?_, ?_⟩
  · intro a b
    have ht : eval ![a, b, 0] t = 0 := by simp [t]
    rw [map_add, map_prod, map_prod]
    simp only [map_add, map_sub, ht, add_zero, sub_zero]
    ring
  · intro z i
    have hF : eval z ((∏ j, (L j + t)) + ∏ j, (L j - t))
        = (∏ j, eval z (L j + t)) + ∏ j, eval z (L j - t) := by
      rw [map_add, map_prod, map_prod]
    constructor
    · intro h
      rw [hF, Finset.prod_eq_zero (Finset.mem_univ i) h, zero_add]
    · intro h
      have h2 : ∏ j, eval z (L j - t) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h
      rw [hF, h2, add_zero]
  · rintro ⟨c, a, b, d, hF⟩
    have key : ∀ τ : ℝ, 2 * (τ ^ 4 + 102 * τ ^ 2 + 216)
        = c * ∏ i, (a i * 2 + b i + d i * τ) := by
      intro τ
      have h := congrArg (eval ![2, 1, τ]) hF
      have h1 : eval ![2, 1, τ] ((∏ j, (L j + t)) + ∏ j, (L j - t))
          = 2 * (τ ^ 4 + 102 * τ ^ 2 + 216) := by
        simp [Fin.prod_univ_four, L, x, y, t]
        ring
      rw [h1] at h
      rw [h]
      simp [x, y, t]
    have hd : ∀ i, d i = 0 := by
      intro i
      by_contra hne
      have h := key (-(a i * 2 + b i) / d i)
      have e : a i * 2 + b i + d i * (-(a i * 2 + b i) / d i) = 0 := by
        field_simp <;> ring
      rw [Finset.prod_eq_zero (Finset.mem_univ i) e, mul_zero] at h
      have hp : 0 < 2 * ((-(a i * 2 + b i) / d i) ^ 4
          + 102 * (-(a i * 2 + b i) / d i) ^ 2 + 216) := by positivity
      linarith
    have h0 := key 0
    have h1 := key 1
    simp only [hd] at h0 h1
    norm_num at h0 h1
    linarith
