import OMAStatements.S_mo_507083
import Mathlib

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_507083.main := by
  intro x y t L
  refine ⟨∏ j, (L j + t) + ∏ j, (L j - t), ?_, ?_, ?_⟩
  · intro a b
    simp only [map_add, map_prod, map_sub, t, eval_X]
    simp
    ring
  · intro z i
    constructor
    · intro hz
      rw [map_add, map_prod, map_prod]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, zero_add]
    · intro hz
      rw [map_add, map_prod, map_prod]
      rw [Finset.prod_eq_zero (f := fun j => eval z (L j - t)) (Finset.mem_univ i) hz, add_zero]
  · rintro ⟨c, a, b, d, h⟩
    have key : ∀ s : ℝ, 2 * (s ^ 4 + 102 * s ^ 2 + 216) =
        c * ∏ i, (a i * 2 + b i * 1 + d i * s) := by
      intro s
      have h1 := congrArg (eval ![2, 1, s]) h
      simp only [map_add, map_prod, map_mul, map_sub, eval_C, x, y, t, L, eval_X] at h1
      simp [Fin.prod_univ_four] at h1
      simp only [Fin.prod_univ_four, mul_one]
      rw [← h1]
      ring
    have hd : ∀ i, d i = 0 := by
      intro i
      by_contra hne
      have h2 := key (-(a i * 2 + b i * 1) / d i)
      rw [Finset.prod_eq_zero (Finset.mem_univ i)] at h2
      · nlinarith [sq_nonneg ((-(a i * 2 + b i * 1) / d i) ^ 2),
          sq_nonneg (-(a i * 2 + b i * 1) / d i)]
      · field_simp
        ring
    have h0 := key 0
    have h1 := key 1
    simp only [hd, zero_mul, add_zero] at h0 h1
    linarith
