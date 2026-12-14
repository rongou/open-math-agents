import OMAStatements.S_mo_353713
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

theorem OMA.solution : type_of% @OMA.S_mo_353713.main := by
  intro F _ n u v hu hv
  classical
  let f : (F ∙ u) ≃ₗ[F] (F ∙ v) :=
    (LinearEquiv.coord F (Fin n → F) u hu).trans
      (LinearEquiv.toSpanNonzeroSingleton F (Fin n → F) v hv)
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  have hgu : g u = v := by
    have h1 := hg ⟨u, Submodule.mem_span_singleton_self u⟩
    have h2 : f ⟨u, Submodule.mem_span_singleton_self u⟩ =
        ⟨v, Submodule.mem_span_singleton_self v⟩ := by
      simp only [f, LinearEquiv.trans_apply, LinearEquiv.coord_self,
        LinearEquiv.toSpanNonzeroSingleton_one]
    rw [h2] at h1
    exact h1.symm
  refine ⟨⟨LinearMap.toMatrix' g.toLinearMap, LinearMap.toMatrix' g.symm.toLinearMap, ?_, ?_⟩, ?_⟩
  · rw [← LinearMap.toMatrix'_comp]
    have : g.toLinearMap.comp g.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x => by simp
    rw [this, LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp]
    have : g.symm.toLinearMap.comp g.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x => by simp
    rw [this, LinearMap.toMatrix'_id]
  · show Matrix.mulVec (LinearMap.toMatrix' g.toLinearMap) u = v
    rw [LinearMap.toMatrix'_mulVec]
    exact hgu
