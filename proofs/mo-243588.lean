import OMAStatements.S_mo_243588

namespace OMA.H243588
open OMA.S_mo_243588

lemma value_eq (a : Form 4) (x y : ℝ) :
    value a x y = a 0 * y^4 + a 1 * x * y^3 + a 2*x^2*y^2 + a 3 * x^3*y + a 4*x^4 := by
  unfold value
  rw [Fin.sum_univ_five]
  simp

lemma coeffs (a b : Form 4) (p q r s : ℝ)
    (h : ∀ x y, value b x y = value a (p*x+q*y) (r*x+s*y)) :
    b 0 = a 0*s^4 + a 1*q*s^3 + a 2*q^2*s^2 + a 3*q^3*s + a 4*q^4 ∧
    b 1 = 4*a 0*r*s^3 + a 1*p*s^3 + 3*a 1*q*r*s^2 + 2*a 2*p*q*s^2 + 2*a 2*q^2*r*s + 3*a 3*p*q^2*s + a 3*q^3*r + 4*a 4*p*q^3 ∧
    b 2 = 6*a 0*r^2*s^2 + 3*a 1*p*r*s^2 + 3*a 1*q*r^2*s + a 2*p^2*s^2 + 4*a 2*p*q*r*s + a 2*q^2*r^2 + 3*a 3*p^2*q*s + 3*a 3*p*q^2*r + 6*a 4*p^2*q^2 ∧
    b 3 = 4*a 0*r^3*s + 3*a 1*p*r^2*s + a 1*q*r^3 + 2*a 2*p^2*r*s + 2*a 2*p*q*r^2 + a 3*p^3*s + 3*a 3*p^2*q*r + 4*a 4*p^3*q ∧
    b 4 = a 0*r^4 + a 1*p*r^3 + a 2*p^2*r^2 + a 3*p^3*r + a 4*p^4 := by
  have h1 := h 0 1
  have h2 := h 1 0
  have h3 := h 1 1
  have h4 := h 1 (-1)
  have h5 := h 2 1
  rw [value_eq, value_eq] at h1 h2 h3 h4 h5
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination h1
  · linear_combination (h3-h4)/2 - (h5 + 3*h1 - 3*h3 - h4 - 12*h2)/6
  · linear_combination (h3+h4)/2 - h1 - h2
  · linear_combination (h5 + 3*h1 - 3*h3 - h4 - 12*h2)/6
  · linear_combination h2

lemma det_sq (p q r s : ℝ) (h : p*s-q*r = 1 ∨ p*s-q*r = -1) : (p*s-q*r)^2 = 1 := by
  rcases h with h | h <;> rw [h] <;> norm_num

lemma solution_proof : type_of% @OMA.S_mo_243588.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n ι _ _ f d e D hs hd _
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab
      unfold height
      congr 1
      funext i
      rw [hs.1 i a b hab]
    · intro t a
      unfold height
      rw [mul_comm, Finset.sup'_mul₀ (by positivity)]
      congr 1
      funext i
      rw [hs.2 i t a, abs_mul, mul_pow, abs_pow, ← pow_mul, (hd i).2.2, mul_comm]
    · intro a T hT
      unfold height
      rw [Finset.sup'_le_iff]
      apply forall_congr'
      intro i
      simp only [Finset.mem_univ, true_implies]
      rw [← (hd i).2.2, pow_mul]
      exact pow_le_pow_iff_left₀ (abs_nonneg (f i a)) (pow_nonneg hT _) (hd i).2.1.ne'
  · refine ⟨?_, ?_⟩
    · intro i a b hab
      obtain ⟨p, q, r, s, hdet, h⟩ := hab
      have h2 := det_sq p q r s hdet
      obtain ⟨e0, e1, e2, e3, e4⟩ := coeffs a b p q r s h
      cases i
      · simp only [quartic, I]
        rw [e0, e1, e2, e3, e4]
        linear_combination ((p*s-q*r)^2+1) * (12*a 4*a 0 - 3*a 3*a 1 + a 2^2) * h2
      · simp only [quartic, J]
        rw [e0, e1, e2, e3, e4]
        linear_combination ((p*s-q*r)^4+(p*s-q*r)^2+1) * (72*a 4*a 2*a 0 + 9*a 3*a 2*a 1 - 27*a 4*a 1^2 - 27*a 0*a 3^2 - 2*a 2^3) / 2 * h2
    · intro i t a
      cases i <;> simp only [quartic, I, J] <;> norm_num <;> ring
  · intro a
    have hJ : |J a / 2| ^ 2 = J a ^ 2 / 4 := by rw [sq_abs]; ring
    unfold height
    apply le_antisymm
    · apply Finset.sup'_le
      intro i _
      cases i
      · simp [quartic]
      · simp only [quartic, if_true]
        rw [hJ]
        exact le_max_right _ _
    · apply max_le
      · exact Finset.le_sup' (fun i => |quartic i a| ^ (if i = true then 2 else 3)) (Finset.mem_univ false)
      · refine le_trans (le_of_eq ?_) (Finset.le_sup' (fun i => |quartic i a| ^ (if i = true then 2 else 3)) (Finset.mem_univ true))
        simp only [quartic, if_true]
        rw [hJ]

end OMA.H243588

theorem OMA.solution : type_of% @OMA.S_mo_243588.main := OMA.H243588.solution_proof
