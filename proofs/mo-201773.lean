import OMAStatements.S_mo_201773
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_201773.main := by
  intro X _ _ x
  constructor
  · intro hC
    obtain ⟨Z, hZ, hCZ⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ hC
    have hxZ : x ∈ Z := hCZ mem_connectedComponent
    have hZC : Z ⊆ connectedComponent x :=
      hZ.1.isConnected.isPreconnected.subset_connectedComponent hxZ
    refine ⟨Z, hZ, hxZ, fun W hW hne => ?_⟩
    rw [Set.disjoint_iff]
    rintro y ⟨hyW, hyZ⟩
    apply hne
    have hU : IsPreconnected (W ∪ Z) :=
      IsPreconnected.union y hyW hyZ hW.1.isConnected.isPreconnected
        hZ.1.isConnected.isPreconnected
    have hWZ : W ⊆ Z := fun w hw =>
      hCZ (hU.subset_connectedComponent (Or.inr hxZ) (Or.inl hw))
    exact le_antisymm hWZ (hW.2 hZ.1 hWZ)
  · rintro ⟨Z, hZ, hxZ, hdisj⟩
    have hfin := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents (α := X)
    have hcompl : Zᶜ = ⋃₀ (irreducibleComponents X \ {Z}) := by
      ext y
      constructor
      · intro hy
        have : y ∈ ⋃₀ irreducibleComponents X := by
          rw [sUnion_irreducibleComponents]; trivial
        obtain ⟨W, hW, hyW⟩ := this
        refine ⟨W, ⟨hW, ?_⟩, hyW⟩
        rintro rfl
        exact hy hyW
      · rintro ⟨W, ⟨hW, hne⟩, hyW⟩ hyZ
        exact Set.disjoint_left.1 (hdisj W hW hne) hyW hyZ
    have hclosed : IsClosed (⋃₀ (irreducibleComponents X \ {Z})) := by
      rw [Set.sUnion_eq_biUnion]
      exact (hfin.sdiff).isClosed_biUnion fun W hW => isClosed_of_mem_irreducibleComponents W hW.1
    have hclopen : IsClopen Z := ⟨isClosed_of_mem_irreducibleComponents Z hZ, by
      rw [← isClosed_compl_iff, hcompl]; exact hclosed⟩
    have h1 := hclopen.connectedComponent_subset hxZ
    have h2 := hZ.1.isConnected.isPreconnected.subset_connectedComponent hxZ
    rw [Set.Subset.antisymm h1 h2]
    exact hZ.1
