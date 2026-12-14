import OMAStatements.S_mo_406065
import Mathlib

-- Problem: Conditions replacing compactness
-- Upstream: formal-conjectures statements/mo-406065.lean:0 (declaration OMA.S_mo_406065.main)
-- Credit: @YevhenDiachenko0 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-! Proof sketch

Zorn's lemma for `⊆` (`zorn_superset_nonempty`) on the family of closed convex nonempty
`T`-invariant subsets of `C`, which contains `C`. For a nonempty chain `c`, the intersection
`⋂₀ c` is a subset of `C`, closed, convex and `T`-invariant. It is nonempty by Cantor's
intersection theorem: `L = closure (T '' C)` is compact (totally bounded and closed in a complete
space), and the sets `K ∩ L` (`K ∈ c`) form a directed family of nonempty compact closed sets;
nonempty because `x ∈ K` gives `T x ∈ K ∩ L`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_406065.main := by
  intro E _ _ _ C T hne hC hconv hT hmap htb
  set S : Set (Set E) := {K | OMA.S_mo_406065.invariantMember C T K} with hS
  have hCS : C ∈ S := ⟨subset_rfl, hne, hC, hconv, hmap⟩
  have hLc : IsCompact (closure (T '' C)) :=
    htb.closure.isCompact_of_isClosed isClosed_closure
  have H : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ S, ∀ s ∈ c, lb ⊆ s := by
    intro c hcS hch hcne
    refine ⟨⋂₀ c, ⟨?_, ?_, ?_, ?_, ?_⟩, fun s hs => Set.sInter_subset_of_mem hs⟩
    · obtain ⟨K, hK⟩ := hcne
      exact (Set.sInter_subset_of_mem hK).trans (hcS hK).1
    · have : Nonempty c := hcne.to_subtype
      have hI := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        (fun K : c => (K : Set E) ∩ closure (T '' C)) ?_ ?_ ?_ ?_
      · obtain ⟨x, hx⟩ := hI
        refine ⟨x, Set.mem_sInter.mpr fun K hK => ?_⟩
        exact (Set.mem_iInter.mp hx ⟨K, hK⟩).1
      · intro K₁ K₂
        rcases hch.total K₁.2 K₂.2 with h | h
        · exact ⟨K₁, subset_rfl, Set.inter_subset_inter_left _ h⟩
        · exact ⟨K₂, Set.inter_subset_inter_left _ h, subset_rfl⟩
      · intro K
        obtain ⟨x, hx⟩ := (hcS K.2).2.1
        exact ⟨T x, (hcS K.2).2.2.2.2 hx, subset_closure ⟨x, (hcS K.2).1 hx, rfl⟩⟩
      · intro K
        exact hLc.inter_left (hcS K.2).2.2.1
      · intro K
        exact (hcS K.2).2.2.1.inter isClosed_closure
    · exact isClosed_sInter fun K hK => (hcS hK).2.2.1
    · exact convex_sInter fun K hK => (hcS hK).2.2.2.1
    · exact fun x hx => Set.mem_sInter.mpr fun K hK =>
        (hcS hK).2.2.2.2 (Set.mem_sInter.mp hx K hK)
  obtain ⟨m, -, hm⟩ := zorn_superset_nonempty S H C hCS
  exact ⟨m, hm⟩
