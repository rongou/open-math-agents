import OMAStatements.S_mo_506146
import Mathlib
open OMA.S_mo_506146
private def p : Fin 3 → ℂ := ![1,-1,Complex.I]
private def q : Fin 3 → M 1 := ![1,1,-1]
private lemma r (k : Fin 3) : ‖p k‖ = 1 := by fin_cases k <;> simp [p]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506146.main) := by
  intro h
  obtain ⟨N,D,s,t⟩ := h 1 1 (by decide) p (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [p, Complex.ext_iff]) r q
    (by intro k; fin_cases k <;> simp [q, Matrix.mem_unitaryGroup_iff])
  have u (k : Fin 3) : ev N (p k) = q k * ev D (p k) := by
    rw [← t k, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (s _ (r k)).1, Matrix.mul_one]
  have a := u 0
  have b := u 1
  simp [ev, p, q] at a b
  have v : N 0 = D 0 := by linear_combination (norm := module) (2:ℂ)⁻¹ • a + (2:ℂ)⁻¹ • b
  have w : N = D := by funext k; fin_cases k; exact v; exact add_left_cancel (v ▸ a)
  have c := t 2
  rw [w, Matrix.mul_nonsing_inv _ (s _ (r 2)).1] at c
  change (1 : M 1) = -1 at c
  norm_num [← Matrix.ext_iff] at c
