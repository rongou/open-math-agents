import Mathlib

/-!
# Monotonicity of the capacity cross-term

Tom Hutchcroft and Perla Sousi,
*Logarithmic corrections to scaling in the four-dimensional uniform spanning tree*, Lemma 2.4.
https://arxiv.org/abs/2010.15830

The Green-function cross-term of two finite subsets of the integer lattice increases
when either set is enlarged. The proof applies to transient walk laws with a symmetric,
finite Green function and derives the last-exit identity from the Markov property.
-/

namespace OMA.S_arxiv_2010_15830

open MeasureTheory
open scoped ENNReal

abbrev Site (d : ℕ) := Fin d → ℤ
abbrev Path (d : ℕ) := ℕ → Site d

def hit {d : ℕ} (A : Finset (Site d)) : Set (Path d) := {p | ∃ n, p n ∈ A}
def escape {d : ℕ} (A : Finset (Site d)) : Set (Path d) := {p | ∀ n : ℕ, p (n + 1) ∉ A}
def atSite {d : ℕ} (n : ℕ) (y : Site d) : Set (Path d) := {p | p n = y}

structure Walk (d : ℕ) where
  law : Site d → Measure (Path d)
  probability : ∀ x, IsProbabilityMeasure (law x)
  markov : ∀ x y n (S : Set (Path d)), MeasurableSet S →
    law x {p | p n = y ∧ (fun j => p (n + j)) ∈ S} = law x (atSite n y) * law y S
  transient : ∀ x (A : Finset (Site d)),
    ∀ᵐ p ∂law x, ∃ n : ℕ, ∀ k > n, p k ∉ A

noncomputable def green {d : ℕ} (X : Walk d) (x y : Site d) : ℝ≥0∞ :=
  ∑' n : ℕ, X.law x (atSite n y)

noncomputable def crossTerm {d : ℕ} (X : Walk d) (A B : Finset (Site d)) : ℝ≥0∞ :=
  (2 * (d : ℝ≥0∞)) * ∑ x ∈ A, ∑ y ∈ B,
    X.law x (escape A) * green X x y * X.law y (escape B)

theorem main : ∀ (d : ℕ) (X : Walk d),
    (∀ x y, green X x y = green X y x) →
    (∀ x y, green X x y ≠ ⊤) →
    ∀ A A' B B' : Finset (Site d), A ⊆ A' → B ⊆ B' →
      (crossTerm X A B).toReal ≤ (crossTerm X A' B').toReal := by
  sorry

end OMA.S_arxiv_2010_15830
