import Mathlib

/-!
# The leading poles of Steiner's circular spectral zeta functions

Source: https://mathoverflow.net/questions/486321
Paper: https://inspirehep.net/files/4376f238161269a5ef0fc93dbc16ae4c

The zero-based radial and angular indices in (5.22) give the Hurwitz
parameter `3/4 + m/2`. In the sum over positive angular momenta,
`m = ℓ + 1`, so this is `(2ℓ + 5)/4`. Equation (5.21) prints the
denominator `2` in that position.

Equation (5.23) splits each partial wave into a power integral, an
endpoint correction and a Mellin integral. The angular sum of the
power integrals produces the pole. The other two angular sums extend
holomorphically across it. If the angular spacing is `h`, the
positive-angular power sum has residue `1 / (2 * h)`. The
degeneracy factor is two. The scale is evaluated at `s = 1`
when computing the Laurent coefficient, while the full function
retains its factor `ε ^ (-s)`.

The exact heat trace uses the positive zeros of the integer-order Bessel
functions. The source's heat-trace estimate (5.8) is spectral input for the
comparison. The theorem derives the pole of its Mellin transform in the
same half-plane as (5.24). The different residues quantify the error
from using the fixed-order McMahon approximation before taking an
unbounded angular sum.
-/

noncomputable section

namespace OMA.S_mo_486321

open Set Filter Asymptotics
open scoped Topology

/-- The unscaled partial wave in the domain of convergence. -/
def partialWave (a : ℝ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, 1 / ((n : ℂ) + (a : ℂ)) ^ (2 * s)

/-- The common factor converting the dimensionless sum to the spectral zeta function. -/
def scale (ε : ℝ) (s : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ (-2 * s) * (ε : ℂ) ^ (-s)

/-- The circular sum consistent with the partial-wave formula (5.22). -/
def wkb (ε : ℝ) (s : ℂ) : ℂ :=
  scale ε s * (partialWave (3 / 4) s +
    2 * ∑' l : ℕ, partialWave ((2 * (l : ℝ) + 5) / 4) s)

/-- The circular sum with the angular shift printed in (5.21). -/
def printed (ε : ℝ) (s : ℂ) : ℂ :=
  scale ε s * (partialWave (3 / 4) s +
    2 * ∑' l : ℕ, partialWave ((2 * (l : ℝ) + 5) / 2) s)

/-- A Laurent expansion with a regular remainder throughout the half-plane
of (5.24), agreeing with the spectral sum in its domain of convergence. -/
def Expansion (f : ℂ → ℂ) (residue : ℂ) : Prop :=
  ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s | 1 / 2 < s.re} ∧
    ∀ s : ℂ, 1 < s.re → f s = residue / (s - 1) + F s

/-- The bracket in (5.23). -/
def kernel (t : ℝ) : ℝ :=
  1 / (Real.exp t - 1) - 1 / t + 1 / 2

/-- The integral term of (5.23), including its Gamma factor. -/
def individualIntegral (a : ℝ) (s : ℂ) : ℂ :=
  mellin (fun t ↦ ((Real.exp (-a * t) * kernel t : ℝ) : ℂ)) (2 * s) /
    Complex.Gamma (2 * s)

/-- The integral term after the positive angular momenta are summed. -/
def angularIntegral (a h : ℝ) (s : ℂ) : ℂ :=
  mellin (fun t ↦ ((Real.exp (-a * t) * kernel t / (1 - Real.exp (-h * t)) : ℝ) : ℂ))
    (2 * s) / Complex.Gamma (2 * s)

def powerTerm (a : ℝ) (s : ℂ) : ℂ :=
  (a : ℂ) ^ (1 - 2 * s) / (2 * s - 1)

def endpointTerm (a : ℝ) (s : ℂ) : ℂ :=
  (a : ℂ) ^ (-2 * s) / 2

def powerSum (a h : ℝ) (s : ℂ) : ℂ :=
  ∑' l : ℕ, powerTerm (a + h * l) s

def endpointSum (a h : ℝ) (s : ℂ) : ℂ :=
  ∑' l : ℕ, endpointTerm (a + h * l) s

/-- The integer-order Bessel function of the first kind. -/
def besselJ (m : ℕ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ)^k * (x / 2)^(2 * k + m) /
    ((k.factorial : ℝ) * ((k + m).factorial : ℝ))

def positiveRoots (m : ℕ) : Set ℝ :=
  {x | 0 < x ∧ besselJ m x = 0}

/-- The radial index starts at zero. -/
def besselZero (m n : ℕ) : ℝ :=
  sInf {x ∈ positiveRoots m | (positiveRoots m ∩ Iio x).encard = (n : ℕ∞)}

/-- The unit energy of each signed angular momentum and radial mode. -/
def diskEnergy (i : ℤ × ℕ) : ℝ := (besselZero i.1.natAbs i.2)^2

/-- The exact heat trace of the unit disk. -/
def diskTrace (t : ℝ) : ℂ :=
  ∑' i : ℤ × ℕ, (Real.exp (-(diskEnergy i) * t) : ℂ)

/-- The exact disk spectral zeta function in (5.6) and (5.7). -/
def exactDisk (ε : ℝ) (s : ℂ) : ℂ :=
  (ε : ℂ)^(-s) * ∑' i : ℤ × ℕ, 1 / (diskEnergy i : ℂ)^s

/-- The positive spectrum and convergence conditions in Sections 2 and 5,
together with the leading small-time heat trace estimate from (5.8). -/
structure DiskTraceInput : Prop where
  positive : ∀ i, 0 < diskEnergy i
  heatSummable : ∀ t : ℝ, 0 < t → Summable (fun i ↦ (Real.exp (-(diskEnergy i) * t) : ℂ))
  zetaSummable : ∀ r : ℝ, 1 < r → Summable (fun i ↦ 1 / (diskEnergy i)^r)
  locallyIntegrable : MeasureTheory.LocallyIntegrableOn diskTrace (Ioi 0)
  tail : ∃ c : ℝ, 0 < c ∧ diskTrace =O[atTop] (fun t ↦ Real.exp (-c * t))
  small : (fun t ↦ diskTrace t - (1 / 4 : ℂ) / (t : ℂ))
    =O[𝓝[>] 0] (fun t ↦ t ^ (-(1 / 2 : ℝ)))

theorem main :
    (∀ a : ℝ, 0 < a → ∀ s : ℂ, 1 / 2 < s.re →
      partialWave a s = powerTerm a s + endpointTerm a s + individualIntegral a s) ∧
    (∀ h ∈ ({1 / 2, 1} : Set ℝ),
      (∀ s : ℂ, 1 < s.re →
        HasSum (fun l : ℕ ↦ partialWave (h * (l + 5 / 2)) s)
          (powerSum (h * (5 / 2)) h s + endpointSum (h * (5 / 2)) h s +
            angularIntegral (h * (5 / 2)) h s)) ∧
      (∀ s : ℂ, 1 / 2 < s.re →
        HasSum (fun l : ℕ ↦ individualIntegral (h * (l + 5 / 2)) s)
          (angularIntegral (h * (5 / 2)) h s)) ∧
      Expansion (powerSum (h * (5 / 2)) h) (1 / (2 * (h : ℂ))) ∧
      DifferentiableOn ℂ (endpointSum (h * (5 / 2)) h) {s | 1 / 2 < s.re} ∧
      DifferentiableOn ℂ (angularIntegral (h * (5 / 2)) h) {s | 1 / 2 < s.re}) ∧
    (∀ ε : ℝ, 0 < ε →
      Expansion (wkb ε) (2 / ((Real.pi : ℂ)^2 * (ε : ℂ))) ∧
      Expansion (printed ε) (1 / ((Real.pi : ℂ)^2 * (ε : ℂ))) ∧
      (DiskTraceInput →
        Expansion (exactDisk ε) (1 / (4 * (ε : ℂ))) ∧
        Expansion (fun s ↦ exactDisk ε s - wkb ε s)
          (1 / (4 * (ε : ℂ)) - 2 / ((Real.pi : ℂ)^2 * (ε : ℂ)))) ∧
      2 / (Real.pi^2 * ε) < 1 / (4 * ε)) := by
  sorry

end OMA.S_mo_486321
