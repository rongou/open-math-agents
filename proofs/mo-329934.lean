import OMAStatements.S_mo_329934
import Mathlib

open OMA.S_mo_329934 in
theorem OMA.solution : type_of% @OMA.S_mo_329934.main := by
  intro I E F V W _ _ _ _ _ _ _ _ _ _ j k f g hg
  have hVk : VectorTopology (limitTopology k) :=
    ⟨topologicalAddGroup_sInf fun t ht => ht.1.1,
      continuousSMul_sInf fun t ht => ht.1.2.1,
      LocallyConvexSpace.sInf fun t ht => ht.1.2.2⟩
  refine ⟨⟨topologicalAddGroup_sInf fun t ht => ht.1.1,
      continuousSMul_sInf fun t ht => ht.1.2.1,
      LocallyConvexSpace.sInf fun t ht => ht.1.2.2⟩, hVk, ?_⟩
  rw [continuous_iff_le_induced]
  apply sInf_le
  obtain ⟨h1, h2, h3⟩ := hVk
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · let _ : TopologicalSpace W := limitTopology k
    exact topologicalAddGroup_induced g
  · let _ : TopologicalSpace W := limitTopology k
    exact continuousSMul_induced g
  · let _ : TopologicalSpace W := limitTopology k
    exact LocallyConvexSpace.induced g
  · intro i
    rw [continuous_induced_rng]
    let _ : TopologicalSpace W := limitTopology k
    have e : (g ∘ (j i)) = (k i) ∘ (f i) := by
      funext x
      exact congrArg (fun h => h x) (hg i)
    rw [e]
    refine Continuous.comp ?_ (f i).continuous
    exact continuous_sInf_rng.2 fun t ht => ht.2 i
