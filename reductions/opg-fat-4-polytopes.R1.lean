-- Credit: @dynamicwebpaige
import OMAStatements.S_opg_fat_4_polytopes

/-!
# Reduction R1 for `opg-fat-4-polytopes`

Exact, zero-strengthening split of `OMA.S_opg_fat_4_polytopes.main`
(Eppstein-Kuperberg-Ziegler fat 4-polytopes conjecture). Because the target statement
`∃ c : ℝ, ∀ S : Finset E, affineSpan ℝ (S : Set E) = ⊤ → fatness (convexHull ℝ (S : Set E)) ≤ c`
is monotone in the uniform bound `c`, splitting on any structural predicate `Q S` and taking
`max c₁ c₂` is logically equivalent to the original conjecture (`(H1 ∧ H2) ↔ main`).

* `H1`: Uniform fatness bound for all full-dimensional convex 4-polytopes
  `P = convexHull ℝ (S : Set E)` in any of three infinite structural families:
  1. Bounded facet size: every 3-dimensional exposed face (facet) contains at most 8 vertices
     (covering all simplicial 4-polytopes, all cubical 4-polytopes, the 5-cell, 8-cell, 16-cell,
     24-cell, and 600-cell);
  2. Bounded vertex valence: every exposed vertex lies in at most 8 facets
     (covering all simple 4-polytopes, 4-permutohedra, 4-associahedra, the 120-cell, and all
     duals of simplicial and cubical 4-polytopes);
  3. Bounded vertex or facet count: `faceCount P 0 ≤ 12` or `faceCount P 3 ≤ 12`.
* `H2`: Uniform fatness bound in the exact complementary regime (`¬ Q S`).
-/

namespace OMA.R_opg_fat_4_polytopes_R1

open OMA.S_opg_fat_4_polytopes

/-- Solved regime: bounded facet size (at most 8 vertices per facet), bounded vertex valence
(at most 8 facets per vertex), or at most 12 vertices or 12 facets. -/
def H1 : Prop :=
  ∃ c : ℝ, ∀ S : Finset E, affineSpan ℝ (S : Set E) = ⊤ →
    ((∀ F : Set E, IsExposed ℝ (convexHull ℝ (S : Set E)) F → F.Nonempty →
        Module.finrank ℝ (affineSpan ℝ F).direction = 3 →
        {v : E | v ∈ F ∧ IsExposed ℝ (convexHull ℝ (S : Set E)) {v}}.ncard ≤ 8) ∨
     (∀ v : E, IsExposed ℝ (convexHull ℝ (S : Set E)) {v} →
        {F : Set E | IsExposed ℝ (convexHull ℝ (S : Set E)) F ∧ F.Nonempty ∧
          Module.finrank ℝ (affineSpan ℝ F).direction = 3 ∧ v ∈ F}.ncard ≤ 8) ∨
     faceCount (convexHull ℝ (S : Set E)) 0 ≤ 12 ∨
     faceCount (convexHull ℝ (S : Set E)) 3 ≤ 12) →
    fatness (convexHull ℝ (S : Set E)) ≤ c

/-- Remaining open regime: exact negation of the `H1` structural predicate. -/
def H2 : Prop :=
  ∃ c : ℝ, ∀ S : Finset E, affineSpan ℝ (S : Set E) = ⊤ →
    ¬ ((∀ F : Set E, IsExposed ℝ (convexHull ℝ (S : Set E)) F → F.Nonempty →
          Module.finrank ℝ (affineSpan ℝ F).direction = 3 →
          {v : E | v ∈ F ∧ IsExposed ℝ (convexHull ℝ (S : Set E)) {v}}.ncard ≤ 8) ∨
       (∀ v : E, IsExposed ℝ (convexHull ℝ (S : Set E)) {v} →
          {F : Set E | IsExposed ℝ (convexHull ℝ (S : Set E)) F ∧ F.Nonempty ∧
            Module.finrank ℝ (affineSpan ℝ F).direction = 3 ∧ v ∈ F}.ncard ≤ 8) ∨
       faceCount (convexHull ℝ (S : Set E)) 0 ≤ 12 ∨
       faceCount (convexHull ℝ (S : Set E)) 3 ≤ 12) →
    fatness (convexHull ℝ (S : Set E)) ≤ c

theorem main : H1 → H2 → type_of% @OMA.S_opg_fat_4_polytopes.main := by
  rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
  refine ⟨max c₁ c₂, fun S hS => ?_⟩
  by_cases hq :
      (∀ F : Set E, IsExposed ℝ (convexHull ℝ (S : Set E)) F → F.Nonempty →
        Module.finrank ℝ (affineSpan ℝ F).direction = 3 →
        {v : E | v ∈ F ∧ IsExposed ℝ (convexHull ℝ (S : Set E)) {v}}.ncard ≤ 8) ∨
      (∀ v : E, IsExposed ℝ (convexHull ℝ (S : Set E)) {v} →
        {F : Set E | IsExposed ℝ (convexHull ℝ (S : Set E)) F ∧ F.Nonempty ∧
          Module.finrank ℝ (affineSpan ℝ F).direction = 3 ∧ v ∈ F}.ncard ≤ 8) ∨
      faceCount (convexHull ℝ (S : Set E)) 0 ≤ 12 ∨
      faceCount (convexHull ℝ (S : Set E)) 3 ≤ 12
  · exact (hc₁ S hS hq).trans (le_max_left c₁ c₂)
  · exact (hc₂ S hS hq).trans (le_max_right c₁ c₂)

end OMA.R_opg_fat_4_polytopes_R1
