import OMAStatements.S_mo_392102
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.TensorProduct.Basis

open Module OMA.S_mo_392102
open scoped Matrix TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_392102.main := by
  intro S R _ _ d b σ
  let A := embeddingMatrix b σ
  let coords := (b.baseChange R).equivFun
  have coordinates (z : R ⊗[ℤ] S) : evaluateAll b σ z = A *ᵥ coords z := by
    funext i
    simp only [evaluateAll, Basis.constr_apply_fintype, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct, A, embeddingMatrix, Matrix.of_apply, coords]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine ⟨?_, ?_⟩
  · intro r s i
    have hs : (∑ j, (b.repr s j : R) * σ i (b j)) = σ i s := by
      simpa only [map_sum, map_mul, map_intCast, zsmul_eq_mul] using congrArg (σ i) (b.sum_repr s)
    simp only [evaluateAll, Basis.constr_apply_fintype, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Basis.equivFun_apply, Basis.baseChange_repr_tmul, zsmul_eq_mul]
    calc
      _ = r * ∑ j, (b.repr s j : R) * σ i (b j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ac_rfl
      _ = _ := by rw [hs, mul_comm]
  · intro h y
    change y ∈ Set.range (evaluateAll b σ) ↔ ∀ i, A.det ∣ (A.adjugate *ᵥ y) i
    constructor
    · rintro ⟨z, rfl⟩ i
      rw [coordinates, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
        Matrix.one_mulVec]
      exact dvd_mul_right A.det (coords z i)
    · intro hy
      let v : Fin d → R := fun i => Classical.choose (hy i)
      have hv : A.adjugate *ᵥ y = A.det • v := by
        funext i
        exact Classical.choose_spec (hy i)
      refine ⟨coords.symm v, ?_⟩
      rw [coordinates, LinearEquiv.apply_symm_apply]
      have hcancel : A.det • (A *ᵥ v) = A.det • y := by
        rw [← Matrix.mulVec_smul, ← hv, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
          Matrix.smul_mulVec, Matrix.one_mulVec]
      funext i
      exact h (congrFun hcancel i)
