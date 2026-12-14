import Mathlib

/-!
MathOverflow 308355. We use the real-line Plancherel transform in the question.
Frequency coordinates are F(ξ) = √(2π) M(f)(2πξ), since the inverse Fourier
transform uses the positive sign and cycles per unit. With r = exp t the
Mellin kernel times dr becomes exp(2πiξt) √(exp t) dt. The graph below
uses this L² definition, without assuming absolute convergence of the integral.
Weighted spaces use measurable representatives on the positive half-line.
-/
open MeasureTheory Set Real FourierTransform
noncomputable section
namespace OMA.S_mo_308355

abbrev H := Lp ℂ 2 (volume : Measure ℝ)

def weighted (w : ℝ → ℝ) (f : ℝ → ℂ) : Prop :=
  Measurable f ∧ IntegrableOn (fun r => w r * ‖f r‖ ^ 2) (Ioi 0)

def liftLog (f : ℝ → ℂ) (t : ℝ) : ℂ := (√(exp t) : ℂ) * f (exp t)

def mellin (f : ℝ → ℂ) (F : H) : Prop :=
  ∃ g : H, liftLog f =ᵐ[volume] (g : ℝ → ℂ) ∧ 𝓕⁻ g = F

def kernel (f : ℝ → ℂ) (s r : ℝ) : ℂ :=
  (r : ℂ) ^ (-(1 : ℂ) / 2 + Complex.I * s) * f r

def integralM (f : ℝ → ℂ) (s : ℝ) : ℂ :=
  (√(2 * π) : ℂ)⁻¹ * ∫ r in Ioi (0 : ℝ), kernel f s r

/-- The first weight gives an exponential moment condition. The reciprocal
weight admits no everywhere-defined real-line Plancherel transform. Its
maximal domain and its image on that domain are both specified. -/
theorem main :
    (∀ (f : ℝ → ℂ) (g : SchwartzMap ℝ ℂ), liftLog f = (g : ℝ → ℂ) →
      ∀ F : H, mellin f F ↔ (F : ℝ → ℂ) =ᵐ[volume]
        (fun ξ => (√(2 * π) : ℂ) * integralM f (2 * π * ξ))) ∧
    (∀ f, Measurable f → ((∃ F, mellin f F) ↔ weighted (fun _ => 1) f)) ∧
    (∀ f, weighted (fun r => 1 + r) f → ∃ F, mellin f F) ∧
    (∀ F : H, (∃ f, weighted (fun r => 1 + r) f ∧ mellin f F) ↔
      Integrable (fun t : ℝ => exp t * ‖(𝓕 F : H) t‖ ^ 2)) ∧
    (∃ f, weighted (fun r => (1 + r)⁻¹) f ∧ ¬ ∃ F, mellin f F) ∧
    (∀ F : H, ∃ f, weighted (fun r => (1 + r)⁻¹) f ∧ mellin f F) := by sorry

end OMA.S_mo_308355
