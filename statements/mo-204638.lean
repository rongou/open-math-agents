import Mathlib

/-!
Title: Holomorphic extension of a section of a line bundle
Source: https://mathoverflow.net/questions/204638

We use the universal-cover presentation of the flat complete Kähler threefold
X = (ℂ/ℤ[i])² × ℂ. Deck transformations translate the first two coordinates
by Gaussian integers (hence are holomorphic Euclidean isometries and curvature
and all derivatives vanish). The divisor z = 0 is the compact product of the
two square tori, covered by the product of their closed fundamental squares.
Sections of the trivial line bundle are represented by invariant functions on
the cover. We test the proposed extension assertion on this X and divisor.
-/
namespace OMA.S_mo_204638
abbrev Cover := (ℂ × ℂ) × ℂ
def shift (p : Cover) (a b c d : ℤ) : Cover :=
  ((p.1.1 + a + b * Complex.I, p.1.2 + c + d * Complex.I), p.2)
def away : Set Cover := {p | p.2 ≠ 0}
def invariantOn (s : Set Cover) (f : Cover → ℂ) : Prop :=
  ∀ p ∈ s, ∀ a b c d : ℤ, f (shift p a b c d) = f p

theorem main : ∀ f : Cover → ℂ, invariantOn away f → DifferentiableOn ℂ f away →
    (∀ p ∈ away, f p ≠ 0) → ∃ g : Cover → ℂ, invariantOn Set.univ g ∧
    Differentiable ℂ g ∧ Set.EqOn g f away := by sorry
end OMA.S_mo_204638
