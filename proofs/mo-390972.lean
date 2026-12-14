import OMAStatements.S_mo_390972
import Mathlib

namespace OMA.W218b

/-- The closed set where a continuous map to `Prop` is false. -/
def zeroSet {X : Type*} [MetricSpace X] (f : C(X, Prop)) : TopologicalSpace.Closeds X :=
  ⟨{x | ¬ f x}, by
    have : IsOpen {x | f x} := isOpen_iff_continuous_mem.mpr (by simpa using f.continuous)
    exact this.isClosed_compl⟩

end OMA.W218b

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_390972.main := by
  intro X _
  refine ⟨TopologicalSpace.induced OMA.W218b.zeroSet inferInstance, ?_⟩
  intro K L
  rw [@nhds_induced, tendsto_comap_iff, tendsto_iff_edist_tendsto_0]
  have hz : ∀ M : TopologicalSpace.Compacts X,
      OMA.W218b.zeroSet (OMA.S_mo_390972.complementIndicator M) = M.toCloseds := by
    intro M
    apply TopologicalSpace.Closeds.ext
    ext x
    simp [OMA.W218b.zeroSet, OMA.S_mo_390972.complementIndicator]
  simp only [Function.comp_def, hz, TopologicalSpace.Closeds.edist_eq]
  rfl
