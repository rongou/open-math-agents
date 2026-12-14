import Mathlib

/-!
# Can computers take uniform samples from a polytope?

Source: https://mathoverflow.net/questions/311727
Credit: @marcusbuffett

The pointwise lattice-counting limit need not agree with normalized
Lebesgue measure on Borel subsets of the polytope. In the counterexample
the plane is the real line and the polytope is its unit interval. The
union of all its decimal grids is Borel and carries every discrete
sample while having Lebesgue measure zero.
-/

namespace OMA.S_mo_311727

open Set Filter MeasureTheory Topology

def decimalGrid {V : Type*} [AddCommGroup V] [Module ℝ V] {N : ℕ}
    (coords : V ≃ₗ[ℝ] (Fin N → ℝ)) (r : ℕ) : Set V :=
  {x | ∀ i, ∃ a : ℤ, coords x i = (a : ℝ) / (10 : ℝ) ^ r}

noncomputable def gridMass {V : Type*} [AddCommGroup V] [Module ℝ V] {N : ℕ}
    (coords : V ≃ₗ[ℝ] (Fin N → ℝ)) (B E : Set V) (r : ℕ) : ℝ :=
  ((decimalGrid coords r ∩ E).ncard : ℝ) / ((decimalGrid coords r ∩ B).ncard : ℝ)

theorem main :
  ∃ (N : ℕ) (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
    (_ : MeasurableSpace V) (_ : BorelSpace V)
    (coords : V ≃ₗ[ℝ] (Fin N → ℝ))
    (d : ℕ) (plane : EuclideanSpace ℝ (Fin d) →ᵃⁱ[ℝ] V)
    (vertices : Finset V) (E : Set V) (L : ℝ),
    let P := range plane
    let B := convexHull ℝ (vertices : Set V)
    (∀ r, ∃ x ∈ P ∩ decimalGrid coords r, ∃ y ∈ P ∩ decimalGrid coords r, x ≠ y) ∧
    B ⊆ P ∧ (interior (plane ⁻¹' B)).Nonempty ∧
    (∀ r, (decimalGrid coords r ∩ B).Finite ∧ (decimalGrid coords r ∩ B).Nonempty) ∧
    E ⊆ B ∧ MeasurableSet E ∧
    Tendsto (gridMass coords B E) atTop (𝓝 L) ∧
    L ≠ ((volume (plane ⁻¹' E)) / (volume (plane ⁻¹' B))).toReal := by
  sorry

end OMA.S_mo_311727
