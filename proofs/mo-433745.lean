import OMAStatements.S_mo_433745
import Mathlib

open Complex OMA.S_mo_433745 in
theorem trace_hermOf (N : ℕ) (v w : EuclideanSpace ℝ (Fin N × Fin N)) :
    Matrix.trace (hermOf N v * hermOf N w) = ((inner ℝ v w : ℝ) : ℂ) := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    rw [ofReal_ne_zero]; positivity
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type]
  push_cast
  have key : ∀ k l : Fin N, hermOf N v k l * hermOf N w l k + hermOf N v l k * hermOf N w k l
      = (w (k, l) * v (k, l) + w (l, k) * v (l, k) : ℂ) := by
    intro k l
    rcases lt_trichotomy k l with h | h | h
    · simp only [hermOf, h.ne, h.ne', h, not_lt_of_gt h, if_false, if_true]
      field_simp
      rw [hs]; ring_nf; rw [I_sq]; ring
    · subst h; simp only [hermOf, if_true]; ring
    · simp only [hermOf, h.ne, h.ne', h, not_lt_of_gt h, if_false, if_true]
      field_simp
      rw [hs]; ring_nf; rw [I_sq]; ring
  have e1 : ∑ k, ∑ l, hermOf N v k l * hermOf N w l k
      = ∑ k, ∑ l, hermOf N v l k * hermOf N w k l := Finset.sum_comm
  have e2 : ∑ k : Fin N, ∑ l : Fin N, (w (l, k) * v (l, k) : ℂ)
      = ∑ k, ∑ l, (w (k, l) * v (k, l) : ℂ) := Finset.sum_comm
  have : (2 : ℂ) * ∑ k, ∑ l, hermOf N v k l * hermOf N w l k
      = 2 * ∑ k, ∑ l, (w (k, l) * v (k, l) : ℂ) := by
    calc (2 : ℂ) * ∑ k, ∑ l, hermOf N v k l * hermOf N w l k
        = ∑ k, ∑ l, (hermOf N v k l * hermOf N w l k + hermOf N v l k * hermOf N w k l) := by
          rw [two_mul]; nth_rewrite 2 [e1]; simp only [← Finset.sum_add_distrib]
      _ = ∑ k, ∑ l, (w (k, l) * v (k, l) + w (l, k) * v (l, k) : ℂ) := by simp only [key]
      _ = 2 * ∑ k, ∑ l, (w (k, l) * v (k, l) : ℂ) := by
          simp only [Finset.sum_add_distrib]; rw [e2]; ring
  exact mul_left_cancel₀ two_ne_zero this

open Complex OMA.S_mo_433745 in
theorem OMA.solution : type_of% @OMA.S_mo_433745.main := by
  intro N hN
  refine ⟨((Real.pi : ℂ) / ((N : ℂ) / 2)) ^ (Fintype.card (Fin N × Fin N) / 2 : ℂ), ?_, ?_⟩
  · have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [Ne, cpow_eq_zero_iff]
    exact fun h => div_ne_zero this (div_ne_zero hN' two_ne_zero) h.1
  · intro w
    have hb : 0 < ((N : ℂ) / 2).re := by
      simp; exact_mod_cast hN
    have := GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace hb I w
    simp only [trace_hermOf, real_inner_self_eq_norm_sq] at this ⊢
    convert this using 2
    · push_cast; ring_nf; funext v; rw [real_inner_comm]
    · congr 1; push_cast; field_simp; rw [I_sq]; ring
