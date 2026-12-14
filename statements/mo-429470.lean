import Mathlib

namespace OMA.S_mo_429470

/-- The parabolic Springer fibre `𝒫_u = {gP ∈ G/P | g⁻¹ u g ∈ P}` associated to a subgroup `P ≤ G`
and an element `u ∈ G`. -/
def springerFibre {G : Type*} [Group G] (P : Subgroup G) (u : G) : Set (G ⧸ P) :=
  {q | ∃ g : G, (g : G ⧸ P) = q ∧ g⁻¹ * u * g ∈ P}

/-- The intersection of the conjugacy class of `u` in `G` with the subgroup `P`. -/
def conjInSubgroup {G : Type*} [Group G] (P : Subgroup G) (u : G) : Set G :=
  {x | x ∈ P ∧ ∃ g : G, g⁻¹ * u * g = x}

/-- Point-counting formula for parabolic Springer fibres: for any finite group `G`, subgroup `P ≤ G`,
and element `u ∈ G`, `|𝒫_u| · |P| = |C_G(u)| · |u^G ∩ P|`. -/
theorem main :
    ∀ (G : Type*) [Group G] [Fintype G] (P : Subgroup G) (u : G),
      Nat.card (springerFibre P u) * Nat.card P =
        Nat.card (Subgroup.centralizer ({u} : Set G)) * Nat.card (conjInSubgroup P u) := by
  sorry

end OMA.S_mo_429470
