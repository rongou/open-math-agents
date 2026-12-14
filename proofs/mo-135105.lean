import OMAStatements.S_mo_135105
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_135105.main) := by
  intro h
  have hinj : Function.Injective (fun _ : Fin ((0 : Polynomial ℂ).natDegree + 1) => (0 : ℂ)) := by
    intro a b _
    apply Fin.ext
    have ha := a.2
    have hb := b.2
    simp only [Polynomial.natDegree_zero, zero_add] at ha hb
    omega
  obtain ⟨δ, hδ, hall⟩ := h 1 1 0 1 isCoprime_one_left one_ne_zero
    (isCoprime_zero_left.mpr isUnit_one) one_ne_zero (by simp) _ hinj (by simp) 1 one_pos
  have hs : ∑ i : Fin ((0 : Polynomial ℂ).natDegree + 1),
      ‖(fun _ => ((δ / 2 : ℝ) : ℂ)) i - (Polynomial.derivative (1 : Polynomial ℂ) * 1
        - 1 * Polynomial.derivative 1).eval ((fun _ => (0 : ℂ)) i)
        / ((1 : Polynomial ℂ).eval ((fun _ => (0 : ℂ)) i)) ^ 2‖ < δ := by
    simp only [Polynomial.natDegree_zero, zero_add, Fin.sum_univ_one]
    simp only [Polynomial.derivative_one, zero_mul, mul_zero, sub_zero, Polynomial.eval_zero,
      zero_div, Complex.norm_real]
    rw [Real.norm_eq_abs, abs_of_pos (by linarith), Finset.sum_const]
    have key : ∀ k : ℕ, k ≤ 1 → (k : ℝ) * (δ / 2) < δ := by
      intro k hk
      have : (k : ℝ) ≤ 1 := by exact_mod_cast hk
      nlinarith
    rw [nsmul_eq_mul]
    apply key
    apply Finset.card_le_one.mpr
    intro a _ b _
    apply Fin.ext
    have ha := a.2
    have hb := b.2
    simp at ha hb
    omega
  obtain ⟨P₁, Q₁, _, hP, hQ, _, _, hi⟩ := hall _ hs
  have hP0 : Polynomial.derivative P₁ = 0 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero (p := P₁) (by simpa using hP), Polynomial.derivative_C]
  have hQ0 : Polynomial.derivative Q₁ = 0 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero (p := Q₁) (by simpa using hQ), Polynomial.derivative_C]
  have := (hi ⟨0, by simp⟩).2
  rw [hP0, hQ0] at this
  simp only [zero_mul, mul_zero, sub_zero, Polynomial.eval_zero, zero_div] at this
  have h2 : ((δ / 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]
    linarith
  exact h2 this.symm
