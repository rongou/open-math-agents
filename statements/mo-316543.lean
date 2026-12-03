import Mathlib

/-!
# Intermediate exponents for Sobolev extension domains

Source: https://mathoverflow.net/questions/316543 and Problem 1 of
Piotr Hajłasz's Oberwolfach report on extension domains (2010).
The endpoint operators may be chosen separately as in the report.
Weak derivatives are specified by integration against smooth test functions.
-/

namespace OMA.S_mo_316543

open MeasureTheory
open scoped NNReal ENNReal BigOperators

abbrev Space (n : ℕ) := Fin n → ℝ

def HasWeakGradient {n : ℕ} (Ω : Set (Space n)) (f : Space n → ℝ)
    (g : Fin n → Space n → ℝ) : Prop :=
  ∀ i (φ : Space n → ℝ), ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ x in Ω, f x * fderiv ℝ φ x (Pi.single i 1)) = -(∫ x in Ω, g i x * φ x)

def IsSobolev {n : ℕ} (Ω : Set (Space n)) (p : ℝ≥0∞) (f : Space n → ℝ)
    (g : Fin n → Space n → ℝ) : Prop :=
  MemLp f p (volume.restrict Ω) ∧
    (∀ i, MemLp (g i) p (volume.restrict Ω)) ∧ HasWeakGradient Ω f g

noncomputable def sobolevNorm {n : ℕ} (Ω : Set (Space n)) (p : ℝ≥0∞)
    (f : Space n → ℝ) (g : Fin n → Space n → ℝ) : ℝ≥0∞ :=
  eLpNorm f p (volume.restrict Ω) + ∑ i, eLpNorm (g i) p (volume.restrict Ω)

def IsExtensionDomain {n : ℕ} (Ω : Set (Space n)) (p : ℝ≥0∞) : Prop :=
  ∃ (E : (Space n → ℝ) →ₗ[ℝ] (Space n → ℝ)) (C : ℝ≥0),
    ∀ f g, IsSobolev Ω p f g →
      (E f =ᵐ[volume.restrict Ω] f) ∧
      ∃ h, IsSobolev Set.univ p (E f) h ∧
        sobolevNorm Set.univ p (E f) h ≤ (C : ℝ≥0∞) * sobolevNorm Ω p f g

theorem main :
    ∀ (n : ℕ) (Ω : Set (Space n)), 0 < n → IsOpen Ω → IsConnected Ω →
      Bornology.IsBounded Ω →
      ∀ p q r : ℝ≥0∞, 1 ≤ p → p < r → r < q →
        IsExtensionDomain Ω p → IsExtensionDomain Ω q → IsExtensionDomain Ω r := by
  sorry

end OMA.S_mo_316543
