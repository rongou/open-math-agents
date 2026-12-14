import OMAStatements.S_mo_268443
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_268443.main := by
  intro A
  let s (i : Fin 14) := i = 0 ∨ i = 3 ∨ i = 5 ∨ i = 6
  let B : Matrix (Fin 14) (Fin 14) ℤ := Matrix.of fun i j =>
    if (s i ∧ 8 ≤ j.1) ∨ (s j ∧ 8 ≤ i.1) then 1 - A i j else A i j
  let P : Matrix (Fin 14) (Fin 14) ℤ := Matrix.of fun i j =>
    if s i ∧ s j then (if i = j then -1 else 1) else if i = j then 2 else 0
  have hPA : P * A = B * P := by decide +kernel
  have hPP : P * P = Matrix.diagonal (fun _ => (4 : ℤ)) := by decide +kernel
  have hm01 : B.map (fun x => x * (x - 1)) = 0 := by decide +kernel
  have h01 : ∀ i j, B i j = 0 ∨ B i j = 1 := by
    intro i j
    have h := congrFun (congrFun hm01 i) j
    simp only [Matrix.map_apply, Matrix.zero_apply, mul_eq_zero, sub_eq_zero] at h
    exact h
  have hcp : B.charpoly = A.charpoly := by
    have h := congrArg Matrix.det (show Polynomial.C.mapMatrix P * A.charmatrix = B.charmatrix * Polynomial.C.mapMatrix P by
      simp only [Matrix.charmatrix, Matrix.mul_sub, Matrix.sub_mul, (Matrix.scalar_commute (Polynomial.X : Polynomial ℤ) (Commute.all _) _).eq]
      rw [← RingHom.map_mul, ← RingHom.map_mul, hPA])
    have hd : P.det ≠ 0 := fun h0 => by
      have := congrArg Matrix.det hPP
      rw [Matrix.det_mul, h0, Matrix.det_diagonal] at this
      simp at this
    rw [Matrix.det_mul, Matrix.det_mul] at h
    exact (mul_left_cancel₀ (by rw [← RingHom.map_det]; exact Polynomial.C_ne_zero.2 hd) (h.trans (mul_comm _ _))).symm
  refine ⟨B, by unfold Matrix.IsSymm; decide +kernel, h01, by decide +kernel, hcp, ?_⟩
  rintro ⟨σ, hσ⟩
  have h07 : σ.symm 0 = σ.symm 7 := by
    apply (by decide +kernel : Function.Injective (fun i : Fin 14 => A i))
    funext j
    show A (σ.symm 0) j = A (σ.symm 7) j
    rw [← hσ, ← hσ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (by decide +kernel : ∀ c, B 0 c = B 7 c) _
  exact absurd (σ.symm.injective h07) (by decide)
