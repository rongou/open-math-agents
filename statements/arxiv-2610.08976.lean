import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The endpoint weak (1,1) multiplier estimate on the Engel group

Zhicheng Han and Zhipeng Yang, the first open question following Theorem 1.2,
https://arxiv.org/abs/2610.08976. Lebesgue measure in the coordinates of
Section 2.1 is Haar measure. The nonnegative sub-Laplacian is specified by
its closed horizontal Dirichlet form. The scalar measures of its spectral
projections determine each bounded Borel multiplier by polarization.
Credit: @samuelmichelich
-/

namespace OMA.S_arxiv_2610_08976

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform

noncomputable section

abbrev Engel := Fin 4 → ℝ
abbrev L2 := Lp ℂ 2 (volume : Measure Engel)

def horizontalX (f : Engel → ℂ) (x : Engel) : ℂ :=
  fderiv ℝ f x (Pi.single (0 : Fin 4) 1)

def horizontalY (f : Engel → ℂ) (x : Engel) : ℂ :=
  fderiv ℝ f x
    (Pi.single (1 : Fin 4) 1 + x 0 • Pi.single (2 : Fin 4) 1 +
      ((x 0) ^ 2 / 2) • Pi.single (3 : Fin 4) 1)

/-- The closure is in the product of the three L² spaces for f, Xf and Yf. -/
def horizontalGraph : Set (L2 × L2 × L2) :=
  closure {p | ∃ f : Engel → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    (p.1 : Engel → ℂ) =ᵐ[volume] f ∧
    (p.2.1 : Engel → ℂ) =ᵐ[volume] horizontalX f ∧
    (p.2.2 : Engel → ℂ) =ᵐ[volume] horizontalY f}

def HasDirichletEnergy (f : L2) (q : ℝ) : Prop :=
  ∃ xDeriv yDeriv : L2, (f, xDeriv, yDeriv) ∈ horizontalGraph ∧
    q = ‖xDeriv‖ ^ 2 + ‖yDeriv‖ ^ 2

structure SpectralResolution where
  projection : Set ℝ → L2 →L[ℂ] L2
  scalarMeasure : L2 → Measure ℝ

/-- The scalar measures encode countable additivity on the Borel sets.
The first spectral moment gives the quadratic form of the sub-Laplacian. -/
def IsEngelResolution (R : SpectralResolution) : Prop :=
  R.projection univ = ContinuousLinearMap.id ℂ L2 ∧
  (∀ A B : Set ℝ, MeasurableSet A → MeasurableSet B →
    R.projection (A ∩ B) = (R.projection A).comp (R.projection B)) ∧
  (∀ A : Set ℝ, MeasurableSet A → ∀ u v : L2,
    inner ℂ (R.projection A u) v = inner ℂ u (R.projection A v)) ∧
  (∀ u : L2, ∀ A : Set ℝ, MeasurableSet A →
    R.scalarMeasure u A = ENNReal.ofReal (‖R.projection A u‖ ^ 2)) ∧
  (∀ u : L2, R.scalarMeasure u (Iio 0) = 0) ∧
  ∀ (u : L2) (q : ℝ), HasDirichletEnergy u q ↔
    0 ≤ q ∧ (∫⁻ r, ENNReal.ofReal r ∂(R.scalarMeasure u)) = ENNReal.ofReal q

def extendMultiplier (F : Ici (0 : ℝ) → ℂ) (r : ℝ) : ℂ :=
  if h : 0 ≤ r then F ⟨r, h⟩ else 0

def IsMultiplier (R : SpectralResolution) (F : Ici (0 : ℝ) → ℂ)
    (T : L2 →L[ℂ] L2) : Prop :=
  ∀ u : L2, inner ℂ u (T u) = ∫ r, extendMultiplier F r ∂(R.scalarMeasure u)

/-- The Fourier Sobolev norm with Mathlib's frequency convention. -/
def sobolevTwo (f : ℝ → ℂ) : ℝ≥0∞ :=
  (∫⁻ ξ : ℝ, ENNReal.ofReal
    ((1 + (2 * Real.pi * ξ) ^ 2) ^ 2 * ‖𝓕 f ξ‖ ^ 2)) ^ (1 / 2 : ℝ)

def localSobolevTwo (χ : ℝ → ℂ) (F : Ici (0 : ℝ) → ℂ) : ℝ≥0∞ :=
  ⨆ r : {r : ℝ // 0 < r}, sobolevTwo (fun x => χ x * extendMultiplier F (r.val * x))

def weakL1 (u : L2) : ℝ≥0∞ :=
  ⨆ a : {a : ℝ // 0 < a}, ENNReal.ofReal a.val * volume {x : Engel | a.val < ‖u x‖}

/-- Endpoint s = 2 of the weak (1,1) estimate in Section 1. -/
theorem main :
    ∀ R : SpectralResolution, IsEngelResolution R →
    ∀ χ : ℝ → ℂ, χ ≠ 0 → ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ioi 0 →
      ∃ C : ℝ, 0 < C ∧
        ∀ F : Ici (0 : ℝ) → ℂ, Measurable F → (∃ B : ℝ, ∀ s, ‖F s‖ ≤ B) →
          localSobolevTwo χ F < ⊤ →
          ∃ T : L2 →L[ℂ] L2, IsMultiplier R F T ∧
            ∀ u : L2, MemLp (u : Engel → ℂ) 1 volume →
              weakL1 (T u) ≤ ENNReal.ofReal C * localSobolevTwo χ F *
                eLpNorm (u : Engel → ℂ) 1 volume := by
  sorry

end

end OMA.S_arxiv_2610_08976
