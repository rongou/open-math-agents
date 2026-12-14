import OMAStatements.S_mo_407425

open OMA.S_mo_407425

namespace OMA.P_mo_407425

lemma pw_eq {n : ℕ} (P : Matrix (Letter n) (Letter n) ℝ) :
    ∀ t i j, pathWeight P t i j = (P ^ t) i j := by
  intro t
  induction t with
  | zero =>
    intro i j
    simp [pathWeight, Matrix.one_apply]
  | succ t ih =>
    intro i j
    rw [pow_succ', Matrix.mul_apply]
    simp only [pathWeight, ih]

lemma ao_eq {n : ℕ} (P : Matrix (Letter n) (Letter n) ℝ) (last : Letter n → ℝ) :
    ∀ (l : List (ℕ × Letter n)) (i : Letter n),
      afterObservation P last i l = matrixObservations P last i l := by
  intro l
  induction l with
  | nil => intro i; simp [afterObservation, matrixObservations]
  | cons hd tl ih =>
    intro i
    obtain ⟨t, j⟩ := hd
    simp only [afterObservation, matrixObservations, ih, pw_eq]

end OMA.P_mo_407425

theorem OMA.solution : type_of% @OMA.S_mo_407425.main := by
  intro n P μ τ s k r i j rest
  have hp : ∀ t i j, pathWeight P t i j = (P ^ t) i j := OMA.P_mo_407425.pw_eq P
  simp only [hp, OMA.P_mo_407425.ao_eq]
  refine ⟨trivial, ?_⟩
  intro hD hC
  rw [mul_div_mul_right _ _ (ne_of_gt hC)]
