import Mathlib

/-!
# Smoothing property of a certain singular integral operator of non-convolution type

Source: https://mathoverflow.net/questions/382656
Asked by Matt Rosenzweig. Formalization credit: @evnsnclr.

For each Riesz exponent 0 < s < 2 in dimension two and each admissible vector field v,
the operator obtained by applying the homogeneous derivative of order 1 - s/2 on both
sides of T_{s,v} extends from smooth compactly supported functions to a bounded
linear operator on L².

The question says that the vector field can be assumed to be as nice as desired.
We take v to be smooth and globally Lipschitz. The global Lipschitz bound controls
the velocity differences on the whole plane. The author's final comment identifies
Lipschitz regularity as sufficient in the Coulomb case. The bound may depend on the
field and on the exponent.

The opening paragraph fixes the Euclidean plane and normalizes the Riesz kernel by
g_s * f = |∇|^(s-2) f. We use Lebesgue measure and Mathlib's Fourier transform
with phase −2πi x·ξ, so the derivative multiplier is (2π|ξ|)^a
and the stated Riesz normalization gives
c_s = Γ(s/2)/(π 2^(2−s) Γ(1−s/2)).
The kernel formula specifies x ≠ y. We set its value on the null diagonal to zero.
Evaluating the second Fréchet derivative on two copies of v(x)−v(y) gives precisely
the stated Frobenius contraction.

We use complex scalar functions, with the real formulation equivalent by
complexification because the kernel is real. In the displayed composition the outer
derivative is interpreted weakly by moving it onto a smooth compactly supported test
function using its real Fourier symbol. The agreement in main is this distributional
agreement on the whole plane. The inner derivative acts on the input test function
before the kernel integral, as in the displayed composition. These pairings use
ordinary absolutely convergent integrals. The differentiated test functions are
bounded and integrable, and the Lipschitz condition bounds the kernel by a constant
times |x−y|^(−s).

Not stated here: the literature request and the s = 0 case, which the question
already treats via the Christ–Journé result. The mathematical claim concerns the
Riesz range asked about in the final paragraph.

Numerical controls used s = 0.5, 1, and 1.5. For z = (1.25, −0.75) and velocity
differences (0.75, 1.25), (1.25, −0.75), (0.5, 1), and (0, 0), centered second
differences of g_s at step 0.001 matched the explicit Hessian contraction to
absolute error below 2.2 × 10⁻⁷. Radial midpoint quadrature at the origin for the
Gaussian exp(−π|x|²) compared convolution with g_s against inverse Fourier
integration with multiplier (2π|ξ|)^(s−2), with relative error below 1.3 × 10⁻¹⁰.

Theorem 4.1, equations (4.5)–(4.6), of Rosenzweig and Serfaty gives the
corresponding second-order homogeneous Sobolev estimate.
https://onlinelibrary.wiley.com/doi/full/10.1002/cpa.70010
-/

namespace OMA.S_mo_382656

open MeasureTheory
open scoped ContDiff Distributions FourierTransform

abbrev Plane := EuclideanSpace ℝ (Fin 2)

abbrev Test := 𝓓((⊤ : TopologicalSpace.Opens Plane), ℂ)

noncomputable abbrev L2 := Lp ℂ 2 (volume : Measure Plane)

noncomputable def testToL2 (f : Test) : L2 :=
  (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport).toLp f

noncomputable def rieszConstant (s : ℝ) : ℝ :=
  Real.Gamma (s / 2) / (Real.pi * (2 : ℝ) ^ (2 - s) * Real.Gamma (1 - s / 2))

noncomputable def rieszPotential (s : ℝ) (z : Plane) : ℝ :=
  rieszConstant s * ‖z‖ ^ (-s)

noncomputable def kernel (s : ℝ) (v : Plane → Plane) (x y : Plane) : ℝ := by
  classical
  exact if x = y then 0 else
    iteratedFDeriv ℝ 2 (rieszPotential s) (x - y) ![v x - v y, v x - v y]

noncomputable def singularIntegral (s : ℝ) (v : Plane → Plane)
    (f : Plane → ℂ) (x : Plane) : ℂ :=
  ∫ y, kernel s v x y • f y

noncomputable def homogeneousDerivative (a : ℝ) (f : Test) : Plane → ℂ :=
  𝓕⁻ (fun ξ : Plane => (2 * Real.pi * ‖ξ‖) ^ a • 𝓕 (f : Plane → ℂ) ξ)

theorem main :
    ∀ (s : ℝ), 0 < s → s < 2 →
    ∀ (v : Plane → Plane), ContDiff ℝ ∞ v → (∃ L : NNReal, LipschitzWith L v) →
    ∃ B : L2 →L[ℂ] L2, ∀ f g : Test,
      (∫ x, star (g x) * B (testToL2 f) x) =
        ∫ x, star (homogeneousDerivative (1 - s / 2) g x) *
          singularIntegral s v (homogeneousDerivative (1 - s / 2) f) x := by
  sorry

end OMA.S_mo_382656
