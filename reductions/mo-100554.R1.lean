import OMAStatements.S_mo_100554

/-!
# Finite patches and the geometry of polygonal meshes

The first two hypotheses concern the correspondence between filled simple
polygons and the meshes of a good parameter code. The third concerns bounded
patches and exact tileability supports for good codes.
-/

namespace OMA.R_mo_100554_R1

open OMA.S_mo_100554 Set

/-- Valid mesh families give filled simple polygons of distinct congruence classes. -/
def H1 : Prop :=
  ∀ (n : ℕ) (code : PatchCode n) (p : Parameters code), GoodCode code → InBox code p →
    let P : Fin n → Set Plane := fun i => WithLp.toLp 2 '' MeshRegion (code.mesh i) (p i)
    (∀ i, IsPolygon (P i)) ∧ ∀ i j, i ≠ j → ¬ PolygonCongruent (P i) (P j)

/-- Every finite family of distinct simple polygon types admits a good mesh code. -/
def H2 : Prop :=
  ∀ (n : ℕ) (P : Fin n → Set Plane), (∀ i, IsPolygon (P i)) →
    (∀ i j, i ≠ j → ¬ PolygonCongruent (P i) (P j)) →
    ∃ (code : PatchCode n) (p : Parameters code), GoodCode code ∧ InBox code p ∧
      ∀ i, WithLp.toLp 2 '' MeshRegion (code.mesh i) (p i) = P i

/-- Bounded-patch certificates characterize exact support patterns of good meshes. -/
def H3 : Prop :=
  ∀ (n : ℕ) (edges : Finset (Finset (Fin n))), PassesFinitePatchCriterion edges ↔
    IsClutter edges ∧
      ∃ (code : PatchCode n) (p : Parameters code), GoodCode code ∧ InBox code p ∧
        ∀ S, Tiles (fun i => WithLp.toLp 2 '' MeshRegion (code.mesh i) (p i)) S ↔
          ∃ E ∈ edges, E ⊆ S

section

private theorem tiles_mono {n : ℕ} {P : Fin n → Set Plane} {S U : Finset (Fin n)}
    (h : S ⊆ U) (hS : Tiles P S) : Tiles P U := by
  obtain ⟨T, hcover, hdisjoint, hcopies⟩ := hS
  refine ⟨T, hcover, hdisjoint, ?_⟩
  intro Q hQ
  obtain ⟨i, hi, hcopy⟩ := hcopies Q hQ
  exact ⟨i, h hi, hcopy⟩

private theorem not_tiles_empty {n : ℕ} (P : Fin n → Set Plane) : ¬ Tiles P ∅ := by
  rintro ⟨T, hcover, _, hcopies⟩
  have hzero : (0 : Plane) ∈ ⋃ Q ∈ T, Q := hcover ▸ mem_univ _
  obtain ⟨Q, hQ⟩ := mem_iUnion.mp hzero
  obtain ⟨hQT, _⟩ := mem_iUnion.mp hQ
  obtain ⟨i, hi, _⟩ := hcopies Q hQT
  simp at hi

private theorem tiles_iff_contains_minimal {n : ℕ} (P : Fin n → Set Plane) (S : Finset (Fin n)) :
    Tiles P S ↔ ∃ U, U ⊆ S ∧ IsMinimalTilingSet P U := by
  constructor
  · refine Finset.strongInductionOn
      (p := fun W => Tiles P W → ∃ U, U ⊆ W ∧ IsMinimalTilingSet P U) S ?_
    intro W ih hW
    by_cases hmin : ∀ U, U ⊆ W → U ≠ W → ¬ Tiles P U
    · exact ⟨W, Finset.Subset.refl W, hW, hmin⟩
    · push Not at hmin
      obtain ⟨U, hUW, hne, hU⟩ := hmin
      have hstrict := Finset.ssubset_iff_subset_ne.mpr ⟨hUW, hne⟩
      obtain ⟨V, hVU, hV⟩ := ih U hstrict hU
      exact ⟨V, hVU.trans hUW, hV⟩
  · rintro ⟨U, hUS, hU⟩
    exact tiles_mono hUS hU.1

private theorem exact_minimal_iff_upward {n : ℕ} {P : Fin n → Set Plane}
    {edges : Finset (Finset (Fin n))} (hC : IsClutter edges) :
    (∀ S, S ∈ edges ↔ IsMinimalTilingSet P S) ↔
      (∀ S, Tiles P S ↔ ∃ U ∈ edges, U ⊆ S) := by
  constructor
  · intro h S
    rw [tiles_iff_contains_minimal]
    constructor
    · rintro ⟨U, hUS, hU⟩
      exact ⟨U, (h U).mpr hU, hUS⟩
    · rintro ⟨U, hU, hUS⟩
      exact ⟨U, hUS, (h U).mp hU⟩
  · intro h S
    constructor
    · intro hS
      refine ⟨(h S).mpr ⟨S, hS, Finset.Subset.refl S⟩, ?_⟩
      intro U hUS hne hU
      obtain ⟨V, hV, hVU⟩ := (h U).mp hU
      have hVS := hC.2 V hV S hS (hVU.trans hUS)
      exact hne (Finset.Subset.antisymm hUS (hVS ▸ hVU))
    · rintro ⟨hS, hmin⟩
      obtain ⟨U, hU, hUS⟩ := (h S).mp hS
      have heq : U = S := by
        by_contra hne
        exact hmin U hUS hne ((h U).mpr ⟨U, hU, Finset.Subset.refl U⟩)
      exact heq ▸ hU

end

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_100554.main := by
  intro h₁ h₂ h₃ n edges
  rw [h₃ n edges]
  constructor
  · rintro ⟨P, hP, hdistinct, he⟩
    have hc : IsClutter edges := by
      refine ⟨fun he₀ => not_tiles_empty P ((he ∅).1 he₀).1, ?_⟩
      intro S hS U hU hsub
      by_contra hne
      exact ((he U).1 hU).2 S hsub hne ((he S).1 hS).1
    obtain ⟨code, p, hg, hp, hshape⟩ := h₂ n P hP hdistinct
    have heq : (fun i => WithLp.toLp 2 '' MeshRegion (code.mesh i) (p i)) = P := funext hshape
    exact ⟨hc, code, p, hg, hp, heq ▸ (exact_minimal_iff_upward hc).1 he⟩
  · rintro ⟨hc, code, p, hg, hp, hs⟩
    obtain ⟨hpoly, hdistinct⟩ := h₁ n code p hg hp
    exact ⟨_, hpoly, hdistinct, (exact_minimal_iff_upward hc).2 hs⟩

end OMA.R_mo_100554_R1
