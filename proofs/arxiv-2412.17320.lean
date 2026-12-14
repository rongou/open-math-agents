import OMAStatements.S_arxiv_2412_17320
-- Credit: @Oceanswave

/-!
The orbit core of an ideal under a group action by ring automorphisms is stable,
idempotent, equals the supremum of all stable subideals, and preserves radicality.
-/

open OMA.S_arxiv_2412_17320 (orbitCore Stable)

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_17320.main := by
  intro G R _ _ ρ I
  have hmem : ∀ {J : Ideal R} {x : R}, x ∈ orbitCore ρ J ↔ ∀ g : G, ρ g x ∈ J :=
    fun {_ _} => Submodule.mem_iInf _
  have hle : ∀ J : Ideal R, orbitCore ρ J ≤ J := fun J x hx => by simpa using hmem.1 hx 1
  have hstab : Stable ρ (orbitCore ρ I) := by
    intro g x hx; refine hmem.2 fun h => ?_
    simpa using hmem.1 hx (h * g)
  refine ⟨hstab, le_antisymm (hle _) (by intro x hx; exact hmem.2 fun g => hstab g x hx),
    le_antisymm (le_sSup ⟨hle I, hstab⟩) (sSup_le fun J ⟨hJI, hJS⟩ => ?_), fun hrad => ?_⟩
  · intro x hx; exact hmem.2 fun g => hJI (hJS g x hx)
  · intro x ⟨n, hx⟩; exact hmem.2 fun g => hrad ⟨n, by simpa using hmem.1 hx g⟩

