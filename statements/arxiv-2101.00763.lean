import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Bidisc Nehari theorem and dyadic product BMO characterization

Holmes, Treil and Volberg, abstract, Section 2, Definition 4.3 and the
extension of Theorem 9.2 to unrestricted symbols,
https://arxiv.org/abs/2101.00763. The bidisc assertion uses the equivalent
bounded-symbol formulation for little Hankel forms (see Section 6 of
https://arxiv.org/abs/math/0601272). The dyadic assertion uses finite Haar
tests of the repeated commutator and finite subsums of the nonnegative
Chang–Fefferman rectangle sum.
Credit: @samuelmichelich
-/

namespace OMA.S_arxiv_2101_00763

open MeasureTheory Set
open scoped ENNReal

noncomputable section

def coefficientNorm {ι : Type*} (a : ι →₀ ℂ) : ℝ :=
  Real.sqrt (a.sum fun _ z => ‖z‖ ^ 2)

def bilinearForm {ι : Type*} (K : ι → ι → ℂ) (a b : ι →₀ ℂ) : ℂ :=
  a.sum fun i x => b.sum fun j y => x * y * K i j

def HasFormBound {ι : Type*} (K : ι → ι → ℂ) (M : ℝ) : Prop :=
  ∀ a b : ι →₀ ℂ, ‖bilinearForm K a b‖ ≤ M * coefficientNorm a * coefficientNorm b

abbrev Plane := ℝ × ℝ
abbrev FourierIndex := ℕ × ℕ

/-- Normalized Haar measure on the two-torus in angle coordinates modulo
one. The endpoints of the square carry zero measure. -/
def torusMeasure : Measure Plane :=
  volume.restrict (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1)

def nonnegativeFourierCoeff (φ : Plane → ℂ) (k : FourierIndex) : ℂ :=
  ∫ x, φ x * Complex.exp
    (-(2 * (Real.pi : ℂ) * Complex.I * ((k.1 : ℂ) * x.1 + (k.2 : ℂ) * x.2)))
    ∂torusMeasure

def BidiscNehari : Prop :=
  ∀ a : FourierIndex → ℂ,
    (∃ M : ℝ, 0 ≤ M ∧ HasFormBound (fun i j => a (i + j)) M) ↔
      ∃ φ : Plane → ℂ, MemLp φ ⊤ torusMeasure ∧
        ∀ k, nonnegativeFourierCoeff φ k = a k

/-- An integer scale k and integer location j index
the interval [j 2⁻ᵏ, (j+1) 2⁻ᵏ). -/
abbrev DyadicInterval := ℤ × ℤ
abbrev DyadicRectangle := DyadicInterval × DyadicInterval

def intervalLength (I : DyadicInterval) : ℝ := (2 : ℝ) ^ (-I.1)

def interval (I : DyadicInterval) : Set ℝ :=
  Ico ((I.2 : ℝ) * intervalLength I) ((I.2 + 1 : ℤ) * intervalLength I)

def leftChild (I : DyadicInterval) : DyadicInterval := (I.1 + 1, 2 * I.2)
def rightChild (I : DyadicInterval) : DyadicInterval := (I.1 + 1, 2 * I.2 + 1)
def parent (I : DyadicInterval) : DyadicInterval := (I.1 - 1, I.2 / 2)

def haar (I : DyadicInterval) (x : ℝ) : ℝ :=
  ((interval (rightChild I)).indicator (fun _ => (1 : ℝ)) x -
    (interval (leftChild I)).indicator (fun _ => (1 : ℝ)) x) /
      Real.sqrt (intervalLength I)

def shiftHaar (I : DyadicInterval) (x : ℝ) : ℝ :=
  if I.1 % 2 = 0 then haar (rightChild I) x - haar (leftChild I) x else 0

def adjointShiftHaar (I : DyadicInterval) (x : ℝ) : ℝ :=
  if I.1 % 2 = 0 then 0
  else if I.2 % 2 = 1 then haar (parent I) x else -haar (parent I) x

def rectangle (R : DyadicRectangle) : Set Plane :=
  interval R.1 ×ˢ interval R.2

def haarCoefficient (b : Plane → ℂ) (R : DyadicRectangle) : ℂ :=
  ∫ x, b x * ((haar R.1 x.1 * haar R.2 x.2 : ℝ) : ℂ)

def oneVariableKernel (I J : DyadicInterval) (x : ℝ) : ℝ :=
  haar I x * adjointShiftHaar J x - shiftHaar I x * haar J x

/-- Pairing the four terms of [T₂,[T₁,M_b]] with a Haar test and moving
the shifts on outputs to their adjoints gives this matrix. -/
def commutatorMatrix (b : Plane → ℂ) (R S : DyadicRectangle) : ℂ :=
  ∫ x, b x * ((oneVariableKernel R.1 S.1 x.1 * oneVariableKernel R.2 S.2 x.2 : ℝ) : ℂ)

def HasProductBMOBound (b : Plane → ℂ) (B : ℝ) : Prop :=
  ∀ (U F : Finset DyadicRectangle),
    (∀ R ∈ F, rectangle R ⊆ (⋃ S ∈ U, rectangle S)) →
      (∑ R ∈ F, ‖haarCoefficient b R‖ ^ 2) ≤
        B ^ 2 * (volume (⋃ S ∈ U, rectangle S)).toReal

/-- The bound is uniform on the whole symbol class; no restrictions are
imposed on the parity of the nonzero Haar coefficients. -/
def DyadicCharacterization : Prop :=
  ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ b : Plane → ℂ, (∀ K : Set Plane, IsCompact K → IntegrableOn b K) →
      (∀ M : ℝ, 0 ≤ M → HasFormBound (commutatorMatrix b) M →
        HasProductBMOBound b (C₁ * M)) ∧
      ∀ B : ℝ, 0 ≤ B → HasProductBMOBound b B →
        HasFormBound (commutatorMatrix b) (C₂ * B)

theorem main : BidiscNehari ∧ DyadicCharacterization := by
  sorry

end

end OMA.S_arxiv_2101_00763
