import OMAStatements.S_mo_193650
import Mathlib
open OMA.S_mo_193650

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_193650.main) := by
  intro h
  let e (i : Fin 4) : E := Pi.single i 1
  let L (i j : Fin 4) : E →L[ℝ] E := (ContinuousLinearMap.proj i).smulRight (e j)
  have k (A : E →L[ℝ] E) x : fderiv ℝ (fun p => omega (e 0) (A p)) x (e 0) = A (e 0) 1 := by
    rw [show (fun p => omega (e 0) (A p)) = ContinuousLinearMap.proj 1 ∘L A by ext; simp [omega, e], ContinuousLinearMap.fderiv]; rfl
  have d x : divergence (fun _ => e 0) x = 0 := by simp [divergence]
  have i (A : E →L[ℝ] E) (hA : A (e 0) 1 = 0) : InS (fun _ => e 0) A := ⟨A.contDiff, fun x => by simp only [k, d, hA]; simp⟩
  have := (h _ contDiff_const _ _ (i (L 0 2) (by simp [L, e])) (i (L 2 1) (by simp [L, e]))).2 0
  rw [show VectorField.lieBracket ℝ (L 0 2) (L 2 1) = ⇑(L 2 1 ∘L L 0 2 - L 0 2 ∘L L 2 1) from funext fun p => by simp [VectorField.lieBracket], k, d] at this
  simp [L, e] at this
