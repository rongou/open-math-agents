import Mathlib

/-!
# What drift can a single finite Lévy path reveal?

Grzenio asks whether continuous observation on a finite interval determines
the drift of a real Lévy process with no Gaussian part and unknown jump law.
We use truncation x when |x| ≤ 1 and zero otherwise. A finite-variation path
has a recoverable linear coefficient after removing its absolutely summable
jumps. The compensated drift in the characteristic triplet, however, cannot
in general be recovered even from the entire path with probability one.

The negative result uses the joint characteristic functions of increments
on every disjoint collection of subintervals. Conditional on a Poisson count,
add independent uniform jump times to any background path. Changing a positive
rate changes the triplet drift and preserves equivalence of the observation
laws. A finite additional atom preserves both infinite-activity and
infinite-variation criteria. The zero background gives compound Poisson
examples outright. Determination means exact almost-sure recovery.

Source: https://mathoverflow.net/questions/81731/observing-drift-of-a-levy-process
Credit: Grzenio posed the question. George Lowther explained on the source
page the role of the compensator when the Lévy measure is known.
For the classical Lévy–Itô decomposition and the finite-variation criterion
see A. E. Kyprianou, Fluctuations of Lévy Processes with Applications,
second edition, Chapter 2. Formalization and proof by @jh005479-sudo.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal unitInterval BigOperators
namespace OMA.S_mo_81731

/-- Remove every observed jump from the net change on (0,T]. -/
def slope (T : ℝ) (x : ℝ → ℝ) : ℝ :=
  (x T - x 0 - ∑' u : Ioc (0 : ℝ) T, (x u - Function.leftLim x u)) / T

/-- An absolutely summable jump function and a linear continuous part. -/
def finitePath (T : ℝ) (x : ℝ → ℝ) (b : ℝ) (j : Ioc (0 : ℝ) T → ℝ) : Prop :=
  Summable (fun u => |j u|) ∧ ∀ t ∈ Icc 0 T,
    x t = x 0 + b*t + ∑' u : Ioc (0 : ℝ) T, if (u:ℝ) ≤ t then j u else 0

/-- Time on the finite observation window is rescaled to [0,1]. -/
abbrev Path := unitInterval → ℝ

/-- Add n jumps of size a at the listed times to a background trajectory. -/
def marked (a : ℝ) (n : ℕ) (z : Path × (Fin n → unitInterval)) : Path :=
  fun t => z.1 t + ∑ i, if z.2 i ≤ t then a else 0

/-- Conditional on the count, the times are independent uniform points. -/
def conditioned (P : Measure Path) (a : ℝ) (n : ℕ) : Measure Path :=
  (P.prod (Measure.pi (fun _ : Fin n => (volume : Measure unitInterval)))).map (marked a n)

/-- The observed law with added Poisson jumps of mean count r on the window. -/
def observed (P : Measure Path) (a : ℝ) (r : ℝ≥0) : Measure Path :=
  Measure.sum fun n : ℕ => poissonMeasure r {n} • conditioned P a n

def jumpPath (a : ℝ) (u : unitInterval) : Path := fun t => if u ≤ t then a else 0

def osc (v : ℝ) : ℂ := Complex.exp ((v:ℂ)*Complex.I)

def test {n : ℕ} (s t : Fin n → unitInterval) (w : Fin n → ℝ) (x : Path) : ℂ :=
  osc (∑ i, w i * (x (t i) - x (s i)))

/-- Joint characteristic functions of disjoint increments, for time rescaled
from [0,T] to [0,1], with stationary independent-increment exponent ψ. -/
def hasExponent (P : Measure Path) (T : ℝ) (ψ : ℝ → ℂ) : Prop :=
  ∀ (n : ℕ) (s t : Fin n → unitInterval) (w : Fin n → ℝ), (∀ i, s i ≤ t i) →
    (Pairwise fun i j => Disjoint (Ioc (s i) (t i)) (Ioc (s j) (t j))) →
    (∫ x, test s t w x ∂P) =
      Complex.exp (∑ i, (T:ℂ) * ((t i : ℝ) - (s i : ℝ) : ℝ) * ψ (w i))

/-- Conventional truncation at one. -/
def small (x : ℝ) : ℝ := if |x| ≤ 1 then x else 0

def kernel (u x : ℝ) : ℂ := osc (u*x)-1-((u*small x : ℝ):ℂ)*Complex.I

/-- Lévy–Khintchine exponent with zero Gaussian coefficient. -/
def triplet (g : ℝ) (ν : Measure ℝ) (u : ℝ) : ℂ :=
  ((u*g : ℝ):ℂ)*Complex.I + ∫ x, kernel u x ∂ν

def withAtom (ν : Measure ℝ) (r : ℝ≥0) (a : ℝ) : Measure ℝ :=
  ν + (r : ℝ≥0∞) • Measure.dirac a

/-- Total small-jump variation criterion in the Lévy measure. -/
def smallMass (ν : Measure ℝ) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal |small x| ∂ν

def levyMass (ν : Measure ℝ) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (min 1 (x^2)) ∂ν

theorem main :
    (∀ {T b : ℝ}, 0 < T → ∀ {x : ℝ → ℝ} {j : Ioc (0 : ℝ) T → ℝ},
      finitePath T x b j → slope T x = b) ∧
    (∀ T : ℝ, hasExponent (Measure.dirac (0 : Path)) T (triplet 0 0)) ∧
    (∀ (P : Measure Path) [IsProbabilityMeasure P] (ν : Measure ℝ) (g T a : ℝ),
      ∀ hT : 0 < T, 0 < a → a ≤ 1 → ν {0} = 0 → levyMass ν < ⊤ →
      (∀ u, Integrable (kernel u) ν) → hasExponent P T (triplet g ν) →
      (∀ (r : ℝ≥0) (hr : 0 < r),
        hasExponent (observed P a (⟨(r:ℝ)*T, mul_nonneg r.property hT.le⟩ : ℝ≥0)) T
          (triplet (g+(r:ℝ)*a) (withAtom ν r a)) ∧
        withAtom ν r a {0} = 0 ∧ levyMass (withAtom ν r a) < ⊤ ∧
        (withAtom ν r a univ = ⊤ ↔ ν univ = ⊤) ∧
        (smallMass (withAtom ν r a) = ⊤ ↔ smallMass ν = ⊤)) ∧
      (∀ (r s : ℝ≥0) (hr : 0 < r) (hs : 0 < s), r ≠ s →
        ¬ ∃ F : Path → ℝ,
        (∀ᵐ x ∂observed P a (⟨(r:ℝ)*T, mul_nonneg r.property hT.le⟩ : ℝ≥0), F x = g+(r:ℝ)*a) ∧
        (∀ᵐ x ∂observed P a (⟨(s:ℝ)*T, mul_nonneg s.property hT.le⟩ : ℝ≥0), F x = g+(s:ℝ)*a))) := by
  sorry

end OMA.S_mo_81731
