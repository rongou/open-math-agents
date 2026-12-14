import Mathlib

/-!
# Does the weak formulation of a parabolic PDE apply to a good non-test function?

Source: https://mathoverflow.net/questions/396520
Asker: tituf
Credit: @evnsnclr

The claim is (1′) for each positive time and each smooth positive probability density
R satisfying the stated bounds with ρ. It equates the change in relative entropy with
the negative time integral of the flux velocity dotted with the relative log gradient.

* In the opening paragraph, space is Euclidean over the reals and time starts at zero.
  Functions are written with time first. Their values at negative times are immaterial.
  Hölder continuity in both variables uses a single positive exponent at most one
  on the product with the nonnegative time axis.
* The opening W¹,¹ assumption uses a measurable representative of the spatial weak
  gradient on space-time, specified on almost every positive-time slice by integration
  by parts. Since ρ is continuous and positive, its weak log gradient is ∇ρ / ρ.
* In (1), the spatial derivatives through order two and the first time derivative are
  jointly continuous at positive times. The compact spatial support is uniform in
  nonnegative time. The improper time integral uses the right-hand limit at zero.
* The five finite integrals following (1′) are expressed by Lebesgue integrability.
  Time endpoints have measure zero in space-time integrals. Spatial log derivatives
  of R are classical.
* The stated local dual bound for ∂ₜρ is expressed by testing the distribution against
  smooth functions compactly supported in each interior cylinder, with the spatial
  W¹,¹ norm integrated in time from the footnote. This bound is equivalent to admitting
  a bounded extension to the indicated space. The stated initial L¹ limit is included.

Not stated here: The proposed inference of local L∞ regularity for ∂ₜρ, and the
auxiliary limit (2) and cutoff calculation (2′), which concern a possible derivation.

Controls: In dimension one with A = 1, checked Gaussian solutions with initial
variance 2 and drift b(x) = kx, using k = 0 and k = 1. Used Gaussian R of variance 3.
At t = 1/4 and t = 1, Simpson quadrature of the two sides of (1), using
φ(s,x) = (1+s) max(1−x²,0)³, gave discrepancies below 8 × 10⁻⁸.
Quadrature of the entropy differences and flux integrals in (1′) for the same
solutions and times gave discrepancies below 3 × 10⁻¹⁰.
-/

namespace OMA.S_mo_396520

open MeasureTheory Set Filter
open scoped Topology Interval ContDiff NNReal

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def HasWeakSpatialGradient {d : ℕ} (u : Space d → ℝ) (g : Space d → Space d) : Prop :=
  Integrable u ∧ Integrable g ∧
    ∀ (ψ : Space d → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ i : Fin d,
      (∫ x, u x * fderiv ℝ ψ x (PiLp.single 2 i 1)) = -(∫ x, g x i * ψ x)

def ParabolicTest {d : ℕ} (φ : ℝ → Space d → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × Space d => φ p.1 p.2) (Ici 0 ×ˢ univ) ∧
  (∀ s > 0, ContDiff ℝ 2 (φ s)) ∧
  (∀ x, DifferentiableOn ℝ (fun s => φ s x) (Ioi 0)) ∧
  ContinuousOn (fun p : ℝ × Space d => fderiv ℝ (φ p.1) p.2) (Ioi 0 ×ˢ univ) ∧
  ContinuousOn (fun p : ℝ × Space d => fderiv ℝ (fderiv ℝ (φ p.1)) p.2)
    (Ioi 0 ×ˢ univ) ∧
  ContinuousOn (fun p : ℝ × Space d => deriv (fun s => φ s p.2) p.1)
    (Ioi 0 ×ˢ univ) ∧
  ∃ K : Set (Space d), IsCompact K ∧ ∀ s ≥ 0, Function.support (φ s) ⊆ K

def LocalTimeDerivativeBound {d : ℕ} (ρ : ℝ → Space d → ℝ) : Prop :=
  ∀ (B : Set (Space d)), IsOpen B → IsCompact (closure B) →
    ∀ a c : ℝ, 0 < a → a < c → ∃ C : ℝ, 0 ≤ C ∧
      ∀ ψ : ℝ × Space d → ℝ, ContDiff ℝ ∞ ψ →
        tsupport ψ ⊆ Ioo a c ×ˢ B → HasCompactSupport ψ →
        |∫ s in a..c, ∫ x in B, ρ s x * deriv (fun r => ψ (r, x)) s| ≤
          C * (∫ s in a..c, ∫ x in B,
            |ψ (s, x)| + ‖gradient (fun y => ψ (s, y)) x‖)

noncomputable def LogGradient {d : ℕ} (ρ : ℝ → Space d → ℝ)
    (g : ℝ → Space d → Space d) (s : ℝ) (x : Space d) : Space d :=
  (ρ s x)⁻¹ • g s x

noncomputable def FluxVelocity {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b : Space d → Space d) (ρ : ℝ → Space d → ℝ)
    (g : ℝ → Space d → Space d) (s : ℝ) (x : Space d) : Space d :=
  WithLp.toLp 2 (A.mulVec (fun i => LogGradient ρ g s x i)) + b x

def WeakEquation {d : ℕ} (ρ : ℝ → Space d → ℝ)
    (v : ℝ → Space d → Space d) : Prop :=
  ∀ t > 0, ∀ φ : ℝ → Space d → ℝ, ParabolicTest φ →
    Tendsto (fun ε : ℝ => ∫ s in ε..t, ∫ x,
        (deriv (fun r => φ r x) s - inner ℝ (v s x) (gradient (φ s) x)) * ρ s x)
      (𝓝[>] 0) (𝓝 ((∫ x, φ t x * ρ t x) - (∫ x, φ 0 x * ρ 0 x)))

noncomputable def SlabMeasure (d : ℕ) (t : ℝ) : Measure (ℝ × Space d) :=
  (volume.restrict (Ioc 0 t)).prod volume

noncomputable def RelativeEntropy {d : ℕ} (ρ : ℝ → Space d → ℝ)
    (R : Space d → ℝ) (t : ℝ) : ℝ :=
  ∫ x, Real.log (ρ t x / R x) * ρ t x

theorem main :
    ∀ {d : ℕ} (ρ : ℝ → Space d → ℝ) (g : ℝ → Space d → Space d)
    (A : Matrix (Fin d) (Fin d) ℝ) (b : Space d → Space d) (R : Space d → ℝ)
    (hρpos : ∀ s ≥ 0, ∀ x, 0 < ρ s x)
    (hρmass : ∀ s ≥ 0, Integrable (ρ s) ∧ (∫ x, ρ s x) = 1)
    (hρholder : ∃ α C : ℝ≥0, 0 < α ∧ α ≤ 1 ∧
      HolderOnWith C α (fun p : ℝ × Space d => ρ p.1 p.2) (Ici 0 ×ˢ univ))
    (hgMeas : AEStronglyMeasurable (fun p : ℝ × Space d => g p.1 p.2)
      ((volume.restrict (Ioi 0)).prod volume))
    (hρSobolev : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
      HasWeakSpatialGradient (ρ s) (g s))
    (hA : A.PosDef) (hb : ContDiff ℝ 1 b)
    (hweak : WeakEquation ρ (FluxVelocity A b ρ g))
    (hR : ContDiff ℝ ∞ R) (hRpos : ∀ x, 0 < R x)
    (hRmass : Integrable R ∧ (∫ x, R x) = 1)
    (hDrift : ∀ t ≥ 0, Integrable
      (fun p : ℝ × Space d => ‖b p.2‖ ^ 2 * ρ p.1 p.2) (SlabMeasure d t))
    (hFisher : ∀ t ≥ 0, Integrable
      (fun p : ℝ × Space d => ‖g p.1 p.2‖ ^ 2 / ρ p.1 p.2) (SlabMeasure d t))
    (hLogDensity : ∀ t ≥ 0, Integrable (fun x => |Real.log (ρ t x)| ^ 2 * ρ t x))
    (hLogReference : ∀ t ≥ 0, Integrable (fun x => |Real.log (R x)| ^ 2 * ρ t x))
    (hGradReference : ∀ t ≥ 0, Integrable
      (fun p : ℝ × Space d => ‖gradient (fun x => Real.log (R x)) p.2‖ ^ 2 * ρ p.1 p.2)
      (SlabMeasure d t))
    (hTimeDual : LocalTimeDerivativeBound ρ)
    (hInitial : Tendsto (fun ε : ℝ => ∫ x, |ρ ε x - ρ 0 x|) (𝓝[>] 0) (𝓝 0)),
    ∀ t > 0, RelativeEntropy ρ R t - RelativeEntropy ρ R 0 =
      -(∫ s in (0 : ℝ)..t, ∫ x, inner ℝ (FluxVelocity A b ρ g s x)
        (LogGradient ρ g s x - gradient (fun y => Real.log (R y)) x) * ρ s x) := by
  sorry

end OMA.S_mo_396520
