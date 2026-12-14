import Mathlib

/-!
# Sobolev embedding on sphere

MathOverflow question by user72829. https://mathoverflow.net/questions/436156
Credit: @evnsnclr

For each finite real p ≥ 2 and each round two-dimensional sphere, put α = 1 − 2/p.
Does one constant for that sphere and p bound the Lᵖ norm of every real H^α function
by that constant times its H^α norm?

The question says that S is a two-dimensional sphere. The asker clarifies that S
is the round sphere embedded in ℝ³ with the metric induced from ℝ³
(https://mathoverflow.net/questions/436156#comment-1123880).
Translation permits a center at zero. The radius ranges over all positive reals.
The usual Lᵖ space in the question uses induced surface area, obtained by pushing
the unit sphere area forward by dilation and multiplying by the area factor r².
Mathlib's polar-coordinate measure of Euclidean volume gives the unit sphere area.

The question defines the norm via the L² norm of (1 − Δ)^(α/2).
For the nonpositive Laplace–Beltrami sign in this formula, the degree n spherical
harmonics have eigenvalue −n(n+1)/r². They are restrictions of homogeneous
harmonic polynomials on ℝ³ and give the orthogonal decomposition of L².
The H^α norm is the square root of the sum of squared L² projection norms
weighted by (1 + n(n+1)/r²)^α. Finiteness of this sum specifies membership
for the nonnegative α in the question. L² functions are taken up to equality
almost everywhere. The Lᵖ membership in the conclusion makes the stated
Lᵖ norm inequality meaningful.

Numerical checks used radii 1 and 2 and exponents 2 and 4. For the first three
zonal harmonics combined with coefficients 1, −0.7 and 1.3, the norm computed
from the weighted projections agreed with direct quadrature of the L² norm
of the modewise transformed function to a relative tolerance of 10⁻¹³.
At p = 2 both agreed with the original L² norm. For the constant function 1,
the Lᵖ norm agreed with (4πr²)^(1/p).
-/

namespace OMA.S_mo_436156

open MeasureTheory
open scoped ENNReal

noncomputable section

abbrev Ambient := EuclideanSpace ℝ (Fin 3)

abbrev Sphere (r : ℝ) := Metric.sphere (0 : Ambient) r

def dilate {r : ℝ} (hr : 0 < r) (x : Sphere 1) : Sphere r :=
  ⟨r • (x : Ambient), by
    have hx : ‖(x : Ambient)‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using x.property
    simp [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hx]⟩

def surfaceArea {r : ℝ} (hr : 0 < r) : Measure (Sphere r) :=
  Real.toNNReal (r ^ 2) • (volume : Measure Ambient).toSphere.map (dilate hr)

abbrev SphereL2 {r : ℝ} (hr : 0 < r) := Lp ℝ 2 (surfaceArea hr)

def polynomialRestriction {r : ℝ} (hr : 0 < r) (P : MvPolynomial (Fin 3) ℝ) :
    SphereL2 hr := by
  let μ := (volume : Measure Ambient).toSphere
  letI : IsFiniteMeasure (μ.map (dilate hr)) := μ.isFiniteMeasure_map (dilate hr)
  letI : IsFiniteMeasureOnCompacts (surfaceArea hr) :=
    IsFiniteMeasureOnCompacts.smul_nnreal (μ := μ.map (dilate hr)) _
  let f : Sphere r → ℝ := fun x => P.eval (WithLp.ofLp (x : Ambient))
  have hf : Continuous f :=
    P.continuous_eval.comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
  exact (hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)).toLp f

def harmonicSubspace {r : ℝ} (hr : 0 < r) (n : ℕ) : ClosedSubmodule ℝ (SphereL2 hr) :=
  (Submodule.span ℝ
    { f | ∃ P : MvPolynomial (Fin 3) ℝ, P.IsHomogeneous n ∧
        (∑ i : Fin 3, MvPolynomial.pderiv i (MvPolynomial.pderiv i P)) = 0 ∧
        polynomialRestriction hr P = f }).closure

def sobolevEnergy {r : ℝ} (hr : 0 < r) (α : ℝ) (f : SphereL2 hr) (n : ℕ) : ℝ :=
  Real.rpow (1 + (n : ℝ) * ((n : ℝ) + 1) / r ^ 2) α *
    ‖(harmonicSubspace hr n).toSubmodule.starProjection f‖ ^ 2

def memSobolev {r : ℝ} (hr : 0 < r) (α : ℝ) (f : SphereL2 hr) : Prop :=
  Summable (sobolevEnergy hr α f)

def sobolevNorm {r : ℝ} (hr : 0 < r) (α : ℝ) (f : SphereL2 hr) : ℝ :=
  Real.sqrt (∑' n : ℕ, sobolevEnergy hr α f n)

theorem main :
    ∀ (r : ℝ) (hr : 0 < r) (p : ℝ), 2 ≤ p →
      ∃ C : ℝ, ∀ f : SphereL2 hr, memSobolev hr (1 - 2 / p) f →
        MemLp (⇑f) (ENNReal.ofReal p) (surfaceArea hr) ∧
        lpNorm (⇑f) (ENNReal.ofReal p) (surfaceArea hr) ≤ C * sobolevNorm hr (1 - 2 / p) f := by
  sorry

end

end OMA.S_mo_436156
