import Mathlib

/-!
# Diagonal action on external product of trivial principal bundles

Source: https://mathoverflow.net/questions/354426
Credit: @marcusbuffett

A sufficient condition for the diagonal section is that the original
section is stable under the right action. In the conjugation coordinates,
the middle action then changes the second group coordinate by left
multiplication and preserves the first group coordinate.

Take the additive complex group acting by translation on the first and
second coordinates of the complex plane. For a line with direction
(a,b), transversality to the conjugation action requires a+b ≠ 0.
The induced diagonal section in the external product additionally needs
a ≠ b. In particular, the line with direction (1,1) is a counterexample
to inheriting the section automatically.
-/

open Function

namespace OMA.S_mo_354426

def left (g : ℂ) (p : ℂ × ℂ) : ℂ × ℂ := (g + p.1, p.2)

def right (p : ℂ × ℂ) (g : ℂ) : ℂ × ℂ := (p.1, p.2 + g)

def line (a b t : ℂ) : ℂ × ℂ := (a * t, b * t)

def quotientCoordinates (p : (ℂ × ℂ) × (ℂ × ℂ)) : ℂ × ℂ × ℂ :=
  (p.1.1, p.2.2, p.1.2 + p.2.1)

def original (a b : ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  right (left p.1 (line a b p.2)) (-p.1)

def diagonal (a b : ℂ) (p : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  quotientCoordinates (left p.1 (line a b p.2.1), right (line a b p.2.2) (-p.1))

def IsAnalyticIso {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F) : Prop :=
  Differentiable ℂ f ∧ ∃ inv : F → E,
    Differentiable ℂ inv ∧ LeftInverse inv f ∧ RightInverse inv f

def StableSectionCriterion : Prop :=
  ∀ {G P X : Type} [Group G] (L R : G → P → P) (s : X → P),
    (∀ g h p, L g (L h p) = L (g * h) p) →
    (∀ g h p, R g (R h p) = R (h * g) p) →
    (∀ g h p, L g (R h p) = R h (L g p)) →
    (∀ p, L 1 p = p) → (∀ p, R 1 p = p) →
    (∀ h x, ∃ y, R h (s x) = s y) →
    Bijective (fun p : G × X ↦ R p.1⁻¹ (L p.1 (s p.2))) →
    ∀ p q : P, ∃! t : G × X × X, ∃ h : G,
      R h⁻¹ p = R t.1⁻¹ (L t.1 (s t.2.1)) ∧ L h q = R t.1⁻¹ (L t.1 (s t.2.2))

theorem main :
    StableSectionCriterion ∧ Surjective quotientCoordinates ∧
    (∀ p q, quotientCoordinates p = quotientCoordinates q ↔
      ∃ g, q = (right p.1 (-g), left g p.2)) ∧
    ∀ a b : ℂ, a + b ≠ 0 →
      IsAnalyticIso (original a b) ∧ (IsAnalyticIso (diagonal a b) ↔ a ≠ b) := by
  sorry

end OMA.S_mo_354426
