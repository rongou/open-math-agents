import OMAStatements.S_mo_329934
import Mathlib

open OMA.S_mo_329934

theorem OMA.vt_limit {I : Type*} {E : I → Type*} {V : Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
    [AddCommGroup V] [Module ℝ V] (j : ∀ i, E i →ₗ[ℝ] V) :
    VectorTopology (limitTopology j) := by
  unfold VectorTopology limitTopology
  refine ⟨topologicalAddGroup_sInf fun t ht => ?_, continuousSMul_sInf fun t ht => ?_,
    LocallyConvexSpace.sInf fun t ht => ?_⟩
  · obtain ⟨⟨h1, h2, h3⟩, -⟩ := ht
    exact h1
  · obtain ⟨⟨h1, h2, h3⟩, -⟩ := ht
    exact h2
  · obtain ⟨⟨h1, h2, h3⟩, -⟩ := ht
    exact h3

theorem OMA.solution : type_of% @OMA.S_mo_329934.main := by
  intro I E F V W _ _ _ _ _ _ _ _ _ _ j k f g hcomm
  refine ⟨OMA.vt_limit j, OMA.vt_limit k, ?_⟩
  unfold limitTopology
  refine continuous_sInf_rng.2 fun τ hτ => ?_
  rw [continuous_iff_le_induced]
  obtain ⟨⟨h1, h2, h3⟩, hc⟩ := hτ
  refine sInf_le ⟨?_, fun i => ?_⟩
  · letI : TopologicalSpace W := τ
    unfold VectorTopology
    exact ⟨topologicalAddGroup_induced g, continuousSMul_induced g, LocallyConvexSpace.induced g⟩
  · rw [continuous_induced_rng]
    have hfun : (g ∘ (j i)) = (k i) ∘ (f i) := by
      funext x
      have := congrArg (fun l => l x) (hcomm i)
      simpa using this
    rw [hfun]
    exact (hc i).comp (f i).continuous
