import Mathlib

/-!
# Density of the set of element orders in finite groups

Source: https://mathoverflow.net/questions/275054
Credit: @markbentzjr

For a finite group `G`, let `O(G)` be the set of orders of its elements. For `n > 8`, the
question considers finite groups with `O(G) ⊆ {1, …, n}` and asks whether the maximum
possible density `|O(G)| / n` tends to zero as `n → ∞`.

## Conventions

* `O(G)` is represented by the finite set `elementOrderSpectrum G`, the image of `orderOf`
  on all elements of `G`.
* The admissibility condition is written exactly as `orderOf g ∈ Finset.Icc 1 n`.
* The maximum in the question is a maximum over a proper class of isomorphism types. The
  statement below uses the equivalent uniform `ε`-`N` formulation: densities of all
  admissible finite groups tend uniformly to zero. Since these densities are nonnegative,
  this is the meaning of convergence of their maxima (or suprema) to zero.
* Finite groups are quantified in `Type`; every finite group has an isomorphic representative
  there, so this is no restriction.
* The second, open-ended part of the post asking for good lower-bound examples is not part of
  this sharp asymptotic statement.
-/

namespace OMA.S_mo_275054

/-- The finite set of orders occurring among elements of a finite group. -/
noncomputable def elementOrderSpectrum (G : Type*) [Group G] [Fintype G] : Finset ℕ :=
  Finset.univ.image (fun g : G => orderOf g)

/-- The density `|O(G)| / n` of element orders, as a real number. -/
noncomputable def elementOrderDensity (G : Type*) [Group G] [Fintype G] (n : ℕ) : ℝ :=
  ((elementOrderSpectrum G).card : ℝ) / (n : ℝ)

/-- The defining condition on the class `G_n`: every element order lies in `{1, …, n}`. -/
noncomputable def ElementOrderSpectrumWithin (G : Type*) [Group G] [Fintype G] (n : ℕ) :
    Prop :=
  ∀ g : G, orderOf g ∈ Finset.Icc 1 n

/-- Uniform convergence to zero of the largest possible density of the set of element orders
for finite groups whose element orders lie in `{1, …, n}` with `n > 8`. -/
noncomputable def ElementOrderDensityTendsToZero : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 8 < n →
    ∀ (G : Type) [Group G] [Fintype G],
      ElementOrderSpectrumWithin G n → elementOrderDensity G n < ε

/-- Does the maximal density of the set of orders of elements tend to zero? -/
theorem main : ElementOrderDensityTendsToZero := by
  sorry

end OMA.S_mo_275054
