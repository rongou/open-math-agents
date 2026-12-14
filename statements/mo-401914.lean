import Mathlib

/-!
# Smooth cut-off in homogeneous Besov space

Source https://mathoverflow.net/questions/401914, asked by Desura.
Self-answer https://mathoverflow.net/a/402185.
Credit @evnsnclr.

Can each smooth element of the stated homogeneous Besov space be approximated in
its Besov norm by multiplying it by smooth compactly supported cut-offs?

The displayed decomposition on ℝⁿ uses a positive integer dimension, Euclidean balls
and annuli centered at the origin, and Lebesgue measure. We use complex-valued
tempered distributions and Mathlib's Fourier normalization for the displayed
Fourier multipliers. A compactly supported smooth symbol is packaged as a Schwartz
function. Its multiplier is evaluated by convolving the distribution with the
inverse Fourier transform of the scaled symbol. Smooth representatives are identified
by testing against compactly supported smooth functions, as in the answer's final
test-function identity.

In the displayed Besov definition, the index on the low-frequency limit is a
natural number independent of the dimension. The index of the norm is the integer
j in the blocks, as in the answer's definition of the dyadic blocks. The norms
take extended nonnegative values before finiteness is imposed. The question's
s > 0 and finite p and r are used with the lower bounds 1 from the answer's
exponent convention. The last line of the question raises s < n/p as a possibility.
The self-answer treats that range, and its Fatou argument gives a bound without
establishing convergence in the Besov norm.

The answer's χ(x/R) specifies the dilation of a single real cut-off with values
in [0,1]. We call its profile η to distinguish it from the Fourier symbol χ.
The profile equals one near zero, the smooth cut-off convention implicit in the
answer's final test-function identity. For each smooth element we ask for such a
profile whose cut-offs belong eventually to the Besov space and converge there
as R tends to positive infinity.

Numerical controls used a one-dimensional Gaussian exp(−x²/8), with p = r = 2,
a smooth profile χ equal to one on [−1,1] and zero outside [−2,2], and
φ(ξ) = χ(ξ/2) − χ(ξ). On two FFT grids the Gaussian transform matched the
analytic transform within 2 × 10⁻¹⁵, and the dyadic partition summed to one at
the sampled frequencies. Low-pass norms decreased for the Gaussian as the
scale increased and stayed one for the constant function. For s = 1/4, 1/2,
and 1, truncated norm estimates for the cut-off error at radii 1/2, 1, 2, 4,
and 8 decreased on both grids.

Not stated here: the motivating intersections with L^q, the inhomogeneous
comparison, and the convolution density result cited as motivation. The statement
addresses the smooth cut-off step in the homogeneous space.
-/

namespace OMA.S_mo_401914

open MeasureTheory Filter
open scoped SchwartzMap FourierTransform ENNReal NNReal Topology

noncomputable section

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev Distribution (n : ℕ) := TemperedDistribution (Space n) ℂ

structure LittlewoodPaley (n : ℕ) where
  low : SchwartzMap (Space n) ℂ
  high : SchwartzMap (Space n) ℂ
  low_support : ∃ b : ℝ, 0 < b ∧ tsupport (low : Space n → ℂ) ⊆ Metric.closedBall 0 b
  high_support : ∃ a b : ℝ, 0 < a ∧ a < b ∧
    tsupport (high : Space n → ℂ) ⊆ {ξ | a ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ b}
  partition : ∀ ξ : Space n, low ξ + (∑' j : ℕ, high ((2 : ℝ) ^ (-(j : ℤ)) • ξ)) = 1

/-- The function with Fourier multiplier symbol ξ ↦ m (a • ξ) applied to u. -/
def multiplierValues {n : ℕ} (m : SchwartzMap (Space n) ℂ)
    (hm : HasCompactSupport (m : Space n → ℂ)) (a : ℝ) (ha : a ≠ 0)
    (u : Distribution n) (x : Space n) : ℂ :=
  let scaled := (hm.comp_smul ha).toSchwartzMap
    (m.smooth'.comp (by fun_prop))
  let kernel := 𝓕⁻ scaled
  let reflected := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.neg ℝ : Space n ≃L[ℝ] Space n) kernel
  u (reflected.compSubConstCLM ℂ x)

def lowBlock {n : ℕ} (L : LittlewoodPaley n) (k : ℕ) (u : Distribution n) :
    Space n → ℂ :=
  multiplierValues L.low
    (by
      obtain ⟨b, _, hb⟩ := L.low_support
      exact (isCompact_closedBall 0 b).of_isClosed_subset (isClosed_tsupport _) hb)
    ((2 : ℝ) ^ k) (by positivity) u

def dyadicBlock {n : ℕ} (L : LittlewoodPaley n) (j : ℤ) (u : Distribution n) :
    Space n → ℂ :=
  multiplierValues L.high
    (by
      obtain ⟨a, b, _, _, hb⟩ := L.high_support
      exact (isCompact_closedBall 0 b).of_isClosed_subset (isClosed_tsupport _)
        (fun ξ hξ => by simpa [Metric.mem_closedBall, dist_zero_right] using (hb hξ).2))
    ((2 : ℝ) ^ (-j)) (by positivity) u

def besovNorm {n : ℕ} (L : LittlewoodPaley n) (s : ℝ) (p r : ℝ≥0)
    (u : Distribution n) : ℝ≥0∞ :=
  (∑' j : ℤ, (ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) *
    eLpNorm (dyadicBlock L j u) (p : ℝ≥0∞) volume) ^ (r : ℝ)) ^ (1 / (r : ℝ))

def MemBesov {n : ℕ} (L : LittlewoodPaley n) (s : ℝ) (p r : ℝ≥0)
    (u : Distribution n) : Prop :=
  Tendsto (fun k : ℕ => eLpNorm (lowBlock L k u) ∞ volume) atTop (𝓝 0) ∧
    besovNorm L s p r u < ∞

def HasSmoothRepresentative {n : ℕ} (u : Distribution n) : Prop :=
  ∃ f : Space n → ℂ, ContDiff ℝ ⊤ f ∧
    ∀ g : SchwartzMap (Space n) ℂ, HasCompactSupport (g : Space n → ℂ) →
      u g = ∫ x, f x * g x

def IsCutoff {n : ℕ} (η : Space n → ℝ) : Prop :=
  ContDiff ℝ ⊤ η ∧ HasCompactSupport η ∧ (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ Metric.ball (0 : Space n) ρ, η x = 1

def cutOff {n : ℕ} (η : Space n → ℝ) (R : ℝ) (u : Distribution n) :
    Distribution n :=
  TemperedDistribution.smulLeftCLM ℂ (fun x => (η (R⁻¹ • x) : ℂ)) u

theorem main : ∀ (n : ℕ), 0 < n → ∀ (L : LittlewoodPaley n)
    (s : ℝ), 0 < s → ∀ (p r : ℝ≥0), 1 ≤ p → 1 ≤ r →
    ∀ u : Distribution n, MemBesov L s p r u → HasSmoothRepresentative u →
    ∃ η : Space n → ℝ, IsCutoff η ∧
      (∀ᶠ R : ℝ in atTop, MemBesov L s p r (cutOff η R u)) ∧
      Tendsto (fun R : ℝ => besovNorm L s p r (u - cutOff η R u)) atTop (𝓝 0) := by
  sorry

end

end OMA.S_mo_401914
