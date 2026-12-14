import Mathlib

open MeasureTheory
open scoped InnerProductSpace

noncomputable section
namespace OMA.S_mo_82257

abbrev H := Lp ℂ 2 (volume : Measure ℝ)

/-- Multiplication by a polynomial, using almost everywhere equality in complex L². -/
def PolyImage (p : Polynomial ℂ) (f g : H) : Prop :=
  ∀ᵐ t : ℝ, g t = p.eval (t : ℂ) * f t

def position (f g : H) : Prop := ∀ᵐ t : ℝ, g t = (t : ℂ) * f t

/-- The algebraic polynomial orbit, before taking any closure. -/
def orbit (D : Submodule ℂ H) : Submodule ℂ H :=
  Submodule.span ℂ {g | ∃ f ∈ D, ∃ p, PolyImage p f g}

/-- Graph of the restriction on the specified domain. -/
def restriction (E : Submodule ℂ H) : Set (H × H) :=
  {z | z.1 ∈ E ∧ position z.1 z.2}

/-- Adjoint graph in the closed ambient subspace, written in ambient coordinates. -/
def adjGraph (E : Submodule ℂ H) : Set (H × H) :=
  {z | z.1 ∈ E.topologicalClosure ∧ z.2 ∈ E.topologicalClosure ∧
    ∀ w ∈ restriction E, ⟪w.2, z.1⟫_ℂ = ⟪w.1, z.2⟫_ℂ}

/-- Criteria for properness and failure of self-adjointness of the original restriction.
They hold even without a lower bound on position uncertainty. The second criterion
uses norm closedness of the algebraic orbit, not closedness of an operator graph. -/
theorem main : ∀ (D : Submodule ℂ H)
    (hD : ∀ f ∈ D, ∀ p, ∃ g, PolyImage p f g),
    (∀ f ∈ orbit D, ∃ g ∈ orbit D, position f g) ∧
    ((orbit D).topologicalClosure ≠ ⊤ ↔
      ∃ u : H, u ≠ 0 ∧ ∀ f ∈ D, ∀ p : Polynomial ℂ,
        (∫ t : ℝ, (p.eval (t : ℂ) * f t) * star (u t)) = 0) ∧
    (restriction (orbit D) ≠ adjGraph (orbit D) ↔
      ¬ IsClosed (orbit D : Set H)) := by sorry

end OMA.S_mo_82257
