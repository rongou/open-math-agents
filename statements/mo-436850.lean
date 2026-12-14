import Mathlib

/-!
# Functions whose zero extension are in $H^1$

Source: https://mathoverflow.net/questions/436850
Credit: @Eloitor

The question uses W¹ᵖ in the body, with H¹ as the case p = 2. For 1 ≤ p < ∞
the criterion is that a p-quasiopen set contained in Ω up to a Lebesgue
null set is contained in Ω up to a set of zero Sobolev p-capacity.

This combines the zero boundary value criterion for quasicontinuous
representatives (Kinnunen, Sobolev Spaces, §4.5, Corollary 4.35) with the
description of quasiopen sets as positivity sets (Björn, Björn and Malý,
arXiv:1509.02326, Proposition 3.4 and the proof of Theorem 1.1).
For the forward implication take a nonnegative function with the prescribed
positivity set. For the reverse implication use the nonzero set of the
quasicontinuous representative of the extension.

The post leaves p unspecified. At p = ∞ the stated norm closure fails
on every nonempty open set, as a compactly supported Lipschitz tent
inside a ball has a jump in its gradient across the sphere.
-/

namespace OMA.S_mo_436850

open MeasureTheory
open scoped ENNReal ContDiff

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

def IsTest (Ω : Set (E n)) (φ : E n → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- A Sobolev function with weak differential D, tested in every constant
direction. Values of u and D outside Ω are immaterial. -/
def InW1p (p : ℝ≥0∞) (Ω : Set (E n)) (u : E n → ℝ)
    (D : E n → E n →L[ℝ] ℝ) : Prop :=
  MemLp u p (volume.restrict Ω) ∧ MemLp D p (volume.restrict Ω) ∧
    ∀ φ, IsTest Ω φ → ∀ v : E n,
      (∫ x in Ω, u x * fderiv ℝ φ x v) = -(∫ x in Ω, D x v * φ x)

/-- The source's implication, with membership in W₀¹ᵖ expressed by
approximation in the sum of the two Lᵖ norms. -/
def ZeroExtensionProperty (p : ℝ≥0∞) (Ω : Set (E n)) : Prop :=
  ∀ u D, InW1p p Ω u D →
    (∃ G, InW1p p Set.univ (Ω.indicator u) G) →
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ φ, IsTest Ω φ ∧
      eLpNorm (u - φ) p (volume.restrict Ω) +
        eLpNorm (D - fderiv ℝ φ) p (volume.restrict Ω) < ε

/-- Inhomogeneous Sobolev p-capacity for finite p. Admissible functions
are at least one almost everywhere on an open neighbourhood of A. -/
noncomputable def capacity (p : ℝ≥0∞) (A : Set (E n)) : ℝ≥0∞ :=
  sInf {c | ∃ u D, InW1p p Set.univ u D ∧
    (∃ V : Set (E n), IsOpen V ∧ A ⊆ V ∧ ∀ᵐ x ∂volume.restrict V, 1 ≤ u x) ∧
    c = (eLpNorm u p volume) ^ p.toReal + (eLpNorm D p volume) ^ p.toReal}

def QuasiOpen (p : ℝ≥0∞) (U : Set (E n)) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ V : Set (E n),
    IsOpen V ∧ capacity p V < ε ∧ IsOpen (U ∪ V)

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (p : ℝ≥0∞), 1 ≤ p →
      ∀ Ω : Set (E n), IsOpen Ω → Bornology.IsBounded Ω →
        (ZeroExtensionProperty p Ω ↔
          if p = ⊤ then Ω = ∅
          else ∀ U : Set (E n), QuasiOpen p U → volume (U \ Ω) = 0 →
            capacity p (U \ Ω) = 0) := by
  sorry

end OMA.S_mo_436850

