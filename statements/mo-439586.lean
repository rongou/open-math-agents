import Mathlib

/-!
# Decompositions of groups and the existence of apartments

Source: https://mathoverflow.net/questions/439586

The passage is Bruhat and Tits (1972), p. 74, §4.2.5, third paragraph.
The reference apartment contains the nonempty set Ω, and N stabilizes that
apartment (§4.1.2). In coordinates adapted to one vector chamber, a reference
sector of that direction is a translate of the open positive orthant (§4.1.5).
Every apartment is a group translate of the reference apartment, and every sector
is a group translate of a reference sector of the chosen direction (§4.2.5).

The first two conclusions identify subsector inclusion in these coordinates and
identify the union over the whole direction with the union over the subsectors
of any one reference sector. The last conclusion is the implication asked for
in the post.
-/

namespace OMA.S_mo_439586

/-- The image of a set under the given left action. -/
def translate {G X : Type*} [SMul G X] (g : G) (S : Set X) : Set X :=
  (fun x => g • x) '' S

/-- A sector of the chosen direction in the reference apartment. -/
def sector {ι X : Type*} (chart : (ι → ℝ) → X) (v : ι → ℝ) : Set X :=
  chart '' {x | ∀ i, v i < x i}

/-- The group orbit of the reference apartment. -/
def apartments {G ι X : Type*} [SMul G X] (chart : (ι → ℝ) → X) : Set (Set X) :=
  Set.range (fun g : G => translate g (Set.range chart))

/-- Sectors of the building, with the Weyl group action on directions absorbed
into the choice of the translating group element. -/
def sectors {G ι X : Type*} [SMul G X] (chart : (ι → ℝ) → X) : Set (Set X) :=
  Set.range (fun q : G × (ι → ℝ) => translate q.1 (sector chart q.2))

/-- The pointwise fixer, viewed as a set for multiplication of group elements. -/
def fixer {G X : Type*} [SMul G X] (S : Set X) : Set G :=
  {g | ∀ x ∈ S, g • x = x}

/-- The union of the pointwise fixers of all reference sectors of one direction. -/
def directionFixers {G ι X : Type*} [SMul G X] (chart : (ι → ℝ) → X) : Set G :=
  ⋃ v, fixer (sector chart v)

theorem main :
    ∀ {G ι X : Type*} [Group G] [Fintype ι] [MulAction G X]
      (chart : (ι → ℝ) → X) (N : Subgroup G) (Ω : Set X),
      Function.Injective chart →
      Ω.Nonempty →
      Ω ⊆ Set.range chart →
      (∀ n ∈ N, translate n (Set.range chart) = Set.range chart) →
      (∀ v w, sector chart w ⊆ sector chart v ↔ ∀ i, v i ≤ w i) ∧
      (∀ v (b : G), b ∈ directionFixers chart ↔
        ∃ w, sector chart w ⊆ sector chart v ∧ b ∈ fixer (sector chart w)) ∧
      ((∀ g : G, ∃ p ∈ fixer Ω, ∃ n ∈ N, ∃ b ∈ directionFixers chart,
        g = p * n * b) →
        ∀ C ∈ sectors (G := G) chart, ∃ A ∈ apartments (G := G) chart,
          Ω ⊆ A ∧ ∃ C' ∈ sectors (G := G) chart, C' ⊆ C ∧ C' ⊆ A) := by
  sorry

end OMA.S_mo_439586
