import Mathlib

/-!
# Heat equation energy regularity on the circle

The circle has angular period 2π. The Sobolev norm is the norm of the
weighted Fourier coefficients in the Hilbert space of square-summable complex
sequences. The weak equation is tested against every smooth periodic spatial
function and integrated in time from the prescribed initial value. The fields
are spatially integrable and may be complex-valued.

Source: timur, MathOverflow 103541 (30 July 2012).
https://mathoverflow.net/questions/103541/recovering-full-regularity-by-energy-method-in-the-heat-equation
-/

namespace OMA.S_mo_103541

open MeasureTheory Set Filter
open scoped ENNReal ContDiff

noncomputable section

abbrev period : ℝ := 2 * Real.pi

instance periodPositive : Fact (0 < period) := ⟨by unfold period; positivity⟩

abbrev CircleL1 := Lp ℂ 1 (AddCircle.haarAddCircle (T := period))

abbrev CoeffSpace := lp (fun _ : ℤ => ℂ) 2

abbrev timeMeasure (T : ℝ) := volume.restrict (Icc 0 T)

def coeff (v : CircleL1) (k : ℤ) : ℂ := fourierCoeff v k

def weight (s : ℝ) (k : ℤ) : ℝ := (1 + (k : ℝ) ^ 2) ^ (s / 2)

/-- Bochner essential boundedness of the spatial Sobolev vector, in Fourier coordinates. -/
def InftySobolev (T s : ℝ) (v : ℝ → CircleL1) : Prop :=
  ∃ V : ℝ → CoeffSpace, MemLp V ⊤ (timeMeasure T) ∧
    ∀ᵐ t ∂timeMeasure T, ∀ k : ℤ, V t k = weight s k • coeff (v t) k

/-- The normalized spatial integral of a test function times a periodic field. -/
def pairing (v q : ℝ → ℂ) : ℂ :=
  (1 / period) • ∫ x in (0 : ℝ)..period, q x * v x

/-- Pull a function on the circle back to a periodic function of angle. -/
def angular (v : CircleL1) (x : ℝ) : ℂ := v (x : AddCircle period)

/-- Integrated weak formulation with initial trace. Two spatial integrations
by parts put both derivatives of the diffusion term on the test function. -/
def SolvesHeat (T : ℝ) (g : ℝ → ℂ) (u f : ℝ → CircleL1) : Prop :=
  ∀ q : ℝ → ℂ, Function.Periodic q period → ContDiff ℝ ∞ q →
    let rhs := fun t => pairing (angular (u t)) (deriv (deriv q)) +
      pairing (angular (f t)) q
    IntervalIntegrable rhs volume 0 T ∧
      ∀ᵐ t ∂timeMeasure T, pairing (angular (u t)) q =
        pairing g q + ∫ τ in (0 : ℝ)..t, rhs τ

/-- For each finite nonnegative time horizon and each positive forcing exponent,
the solution with arbitrary smooth periodic initial value belongs to L∞ in time
with values in the full spatial Sobolev space of order two. -/
theorem main :
    ∀ (T s : ℝ), 0 ≤ T → 0 < s →
    ∀ (g : ℝ → ℂ), Function.Periodic g period → ContDiff ℝ ∞ g →
    ∀ (u f : ℝ → CircleL1), SolvesHeat T g u f →
    InftySobolev T s f → InftySobolev T 2 u := by
  sorry

end

end OMA.S_mo_103541
