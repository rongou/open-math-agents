import OMAStatements.S_mo_135308

open OMA.S_mo_135308

open scoped ContDiff Manifold Topology

namespace OMA.P_mo_135308
end OMA.P_mo_135308

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_135308.main) := by
  intro h
  letI tG : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  haveI : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  letI cG : ChartedSpace (Fin 0 → ℝ) (Equiv.Perm (Fin 3)) := ChartedSpace.ofDiscreteTopology
  letI cM : ChartedSpace (Fin 0 → ℝ) (Fin 3) := ChartedSpace.ofDiscreteTopology
  haveI : IsManifold 𝓘(ℝ, Fin 0 → ℝ) ∞ (Equiv.Perm (Fin 3)) := IsManifold.of_discreteTopology _
  haveI : IsManifold 𝓘(ℝ, Fin 0 → ℝ) ∞ (Fin 3) := IsManifold.of_discreteTopology _
  haveI : LieGroup 𝓘(ℝ, Fin 0 → ℝ) ∞ (Equiv.Perm (Fin 3)) :=
    { contMDiff_mul := contMDiff_of_discreteTopology
      contMDiff_inv := contMDiff_of_discreteTopology }
  have hsm : ContMDiff ((𝓘(ℝ, Fin 0 → ℝ)).prod 𝓘(ℝ, Fin 0 → ℝ)) 𝓘(ℝ, Fin 0 → ℝ) ∞
      (fun p : Equiv.Perm (Fin 3) × Fin 3 => p.1 • p.2) := contMDiff_of_discreteTopology
  have hor : preservesOrientation (n := 0) (G := Equiv.Perm (Fin 3)) (M := Fin 3) := by
    refine ⟨fun x => chartAt (Fin 0 → ℝ) x,
      fun x => ⟨mem_chart_source _ x, StructureGroupoid.chart_mem_maximalAtlas _ x⟩, ?_⟩
    intro g x y z _ _
    rw [LinearMap.det_eq_one_of_subsingleton]
    exact one_pos
  let H : Subgroup (Equiv.Perm (Fin 3)) := MulAction.stabilizer _ (0 : Fin 3)
  have hH : H ≠ ⊥ := by
    intro hb
    have hs : Equiv.swap (1 : Fin 3) 2 ∈ H := by
      show Equiv.swap (1 : Fin 3) 2 ∈ MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)
      rw [MulAction.mem_stabilizer_iff]
      decide
    rw [hb, Subgroup.mem_bot] at hs
    exact absurd hs (by decide)
  have hx : (0 : Fin 3) ∈ orbitType H := ⟨1, fun k => by simp [H, MulAction.mem_stabilizer_iff]⟩
  have := h 0 0 (Equiv.Perm (Fin 3)) (Fin 3) hsm hor H (isClosed_discrete _) hH 0 hx
  omega
