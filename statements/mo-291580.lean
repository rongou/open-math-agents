import Mathlib

/-!
# Equi-Hölder embeddings in Hilbert space

Source: Taras Banakh, https://mathoverflow.net/questions/291580
Credit: @ihor-sokoliuk

The question defines dimension by the limsup of log N(ε) / log(1/ε), where
N(ε) is the least number of sets of diameter at most ε that cover the space.
Finiteness is equivalent to the eventual polynomial bound below: choose any
positive exponent strictly larger than the limsup for one direction, and
take logarithms for the converse. The Hilbert target may be taken to be real
ℓ² because the continuous image of a compact metric space is separable and
its closed linear span is separable.

The existing answer https://mathoverflow.net/a/291855 gives a related bound
with different exponents. This question requires a single common exponent.
-/

namespace OMA.S_mo_291580

/-- At every sufficiently small positive scale there is a cover by at most
(1/ε)^d sets, each of diameter at most ε. -/
def HasFiniteUpperBoxDimension (X : Type*) [MetricSpace X] : Prop :=
  ∃ d δ : ℝ, 0 < d ∧ 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
    ∃ U : Finset (Set X), (∀ x : X, ∃ s ∈ U, x ∈ s) ∧
      (∀ s ∈ U, ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ ε) ∧
      (U.card : ℝ) ≤ (1 / ε) ^ d

/-- Does every compact metric space of finite upper box dimension admit
an equi-Hölder embedding into real ℓ²? -/
theorem main : ∀ (X : Type*) [MetricSpace X] [CompactSpace X],
    HasFiniteUpperBoxDimension X →
      ∃ (f : X → lp (fun _ : ℕ ↦ ℝ) 2) (c C α : ℝ),
        0 < c ∧ 0 < C ∧ 0 < α ∧ ∀ x y : X,
          c * dist x y ^ α ≤ dist (f x) (f y) ∧
          dist (f x) (f y) ≤ C * dist x y ^ α := by
  sorry

end OMA.S_mo_291580
