import OMAStatements.S_mo_454499

namespace OMA.R_mo_454499_R2

open Set TopologicalSpace

-- Credit: @bigdegenenergy.

/-- In the locally compact Lindelöf case a metrizable open neighborhood at
    each point suffices for second countability, with no countability
    assumption on the original family of neighborhoods. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [LocallyCompactSpace X] [LindelofSpace X],
    (∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ MetrizableSpace V) →
    SecondCountableTopology X

/-- The complementary case: at least one of local compactness and Lindelöfness
    is absent. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T4Space X] [FirstCountableTopology X]
    (U : ℕ → Set X), (∀ n, IsOpen (U n)) → (∀ n, MetrizableSpace (U n)) →
    (⋃ n, U n) = univ → ¬ (LocallyCompactSpace X ∧ LindelofSpace X) →
    MetrizableSpace X

/-- Shrink the metrizable neighborhoods to compact neighborhoods, then pass
    to a countable subcover by their second-countable interiors. -/
theorem locallyCompact_lindelof_case : H1 := by
  classical
  intro X _ _ _ hlocal
  have hcompact : ∀ x : X, ∃ K : Set X,
      IsCompact K ∧ x ∈ interior K ∧ MetrizableSpace K := by
    intro x
    obtain ⟨V, hVo, hxV, hVm⟩ := hlocal x
    obtain ⟨K, hK, hxK, hKV⟩ := exists_compact_subset hVo hxV
    letI : MetrizableSpace V := hVm
    exact ⟨K, hK, hxK, (Topology.IsEmbedding.inclusion hKV).metrizableSpace⟩
  choose K hK hxK hKm using hcompact
  obtain ⟨s, hs, hcover⟩ := LindelofSpace.elim_nhds_subcover
    (fun x => interior (K x)) (fun x => isOpen_interior.mem_nhds (hxK x))
  letI : Countable s := hs.to_subtype
  letI : ∀ x : s, SecondCountableTopology (interior (K (x : X))) := fun x => by
    letI : CompactSpace (K (x : X)) := isCompact_iff_compactSpace.mp (hK x)
    letI : MetrizableSpace (K (x : X)) := hKm x
    letI : SecondCountableTopology (K (x : X)) := inferInstance
    exact (Topology.IsEmbedding.inclusion interior_subset).secondCountableTopology
  apply secondCountableTopology_of_countable_cover
    (U := fun x : s => interior (K (x : X))) (fun _ => isOpen_interior)
  simpa only [Set.iUnion_subtype] using hcover

/-- The locally compact Lindelöf branch is second countable and hence
    metrizable by Urysohn's theorem; the other branch is exactly the remainder. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_454499.main := by
  classical
  intro h1 h2 X _ _ _ U hUo hUm hcover
  by_cases h : LocallyCompactSpace X ∧ LindelofSpace X
  · letI : LocallyCompactSpace X := h.1
    letI : LindelofSpace X := h.2
    letI : SecondCountableTopology X := h1 X (by
      intro x
      have hx : x ∈ ⋃ n, U n := hcover.symm ▸ mem_univ x
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact ⟨U n, hUo n, hn, hUm n⟩)
    exact metrizableSpace_of_t3_secondCountable X
  · exact h2 X U hUo hUm hcover h

end OMA.R_mo_454499_R2
