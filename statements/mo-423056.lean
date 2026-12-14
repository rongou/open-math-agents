import Mathlib

/-!
# Products of Heaviside functions and the localized Fourier criterion

The Heaviside step function H equals one on the positive half-line and zero
on the negative half-line. Any positive integer power defines the same
distribution, independently of the point value assigned at zero.

Write cut φ for φH and scale for 2πi. Under the convention with Fourier
kernel exp(−2πikx), Plancherel gives the absolutely convergent convolution
of the transforms of cut φ with itself at every frequency. The result
equals the transform of (φ²)H. Integration by parts and the Riemann–Lebesgue
lemma give (2πik) times the transform of cut φ tending to φ(0) in both
directions. If φ(0) is nonzero, the required rapid decay fails in both
directions at the jump. This illustrates why the sufficient wavefront-set
criterion can fail even when the localized Fourier product exists.

The derivative of the step acts as the Dirac delta. In a commutative ring
with a derivation, every idempotent has zero derivative, giving the
obstruction to a multiplication with all these identities. The main
theorem also records the failure of local integrability of 1/x at zero.

Question: https://mathoverflow.net/questions/423056
Source for the localized Fourier-product criterion and the step example:
C. Brouder, N. V. Dang and F. Hélein, A smooth introduction to the wavefront
set, https://arxiv.org/abs/1404.1778.
-/

noncomputable section
open Set Filter MeasureTheory FourierTransform
open scoped Topology FourierTransform SchwartzMap ContDiff ComplexConjugate InnerProductSpace
namespace OMA.S_mo_423056

def step (c : ℂ) (x : ℝ) : ℂ := if x=0 then c else if 0<x then 1 else 0

def cut (φ : ℝ → ℂ) (x : ℝ) := (Ioi (0:ℝ)).indicator φ x

def scale : ℂ := (2*(Real.pi:ℂ))*Complex.I

theorem main :
    (∀ (c : ℂ) (n : ℕ), 0<n → ∀ φ : ℝ → ℂ,
      (∫ x, step c x ^ n * φ x) = ∫ x in Ioi (0:ℝ), φ x) ∧
    (∀ (φ : ℝ → ℂ), Continuous φ → HasCompactSupport φ → ∀ k : ℝ,
      Integrable (fun t => 𝓕 (cut φ) t * 𝓕 (cut φ) (k-t)) ∧
      (∫ t, 𝓕 (cut φ) t * 𝓕 (cut φ) (k-t)) = 𝓕 (cut (fun x => φ x ^ 2)) k) ∧
    (∀ (φ : ℝ → ℂ), ContDiff ℝ 1 φ → HasCompactSupport φ →
      Tendsto (fun k : ℝ => scale * k * 𝓕 (cut φ) k) (cocompact ℝ) (𝓝 (φ 0))) ∧
    (∀ b : ℝ, 0<b → ¬ IntegrableOn (fun x : ℝ => x⁻¹) (Ioo 0 b)) ∧
    (∀ (c : ℂ) (φ : ℝ → ℂ), ContDiff ℝ 1 φ → HasCompactSupport φ →
      -(∫ x, step c x * deriv φ x) = φ 0) ∧
    (∀ {A : Type} [CommRing A] (D : A →+ A), (∀ a b, D (a*b) = D a*b + a*D b) →
      ∀ H : A, H*H=H → D H=0) := by
  sorry

end OMA.S_mo_423056
