import Mathlib

/-!
# Exponential decay for wave equation in even dimensions

Source https://mathoverflow.net/questions/294058. Asked by Appliqué.
Credit @evnsnclr.

Does the solution of (1) in positive even spatial dimension satisfy the displayed local
H² exponential estimate when the real potential is essentially bounded and compactly
supported, the Schrödinger operator has empty discrete spectrum, and zero is not a
resonance?

The phrase *even dimensions* refers to positive spatial dimensions, starting at two.
The reply at https://mathoverflow.net/questions/294058#comment730062_294058 specifies
the nonpositive Laplacian. The initial conditions in (1) give the energy solution, with
continuous H¹ displacement and L² velocity and with (1) tested against smooth compactly
supported spatial functions. The comp subscripts denote essential compact support.
A bounded domain is a nonempty bounded connected open set.

The displayed norm inequality is read with a fixed support bound for the two initial
data, as in the cited resonance expansion (Theorem 3.11 in the final Dyatlov–Zworski
edition at https://math.mit.edu/~dyatlov/res/res_final.pdf). The constants may depend
on the potential, the support bound and the observation domain.

For the two spectral conditions in the final sentence, H acts in L² on domain H².
Its discrete spectrum consists of its isolated eigenvalues of finite multiplicity.
Zero resonance is read in the resolvent sense used by the cited notes, including a
zero eigenstate. The corresponding outgoing zero solutions are the H²_loc solutions
of Hf = 0 that are bounded at infinity in dimension two and O(|x|^(2−d)) at infinity
in dimensions d ≥ 4. The real formulation suffices since H has real coefficients.
The H² norm in the displayed bound counts each mixed derivative once.

Counterexample control. For q = 0 in dimension four, the outgoing zero condition
requires a harmonic function decaying as |x|⁻², and the free Laplacian has no discrete
spectrum. For nonnegative smooth compactly supported initial velocity of positive
integral and zero displacement, the interior free-wave formula produces a t⁻³ tail
on bounded sets. See the free-wave asymptotics in
https://www.math.purdue.edu/~kdatchev/598/freewaves.pdf#page=30.
At distance r = 2 and t = 4, 8, 16, 32, 64, a centered difference of the
two-dimensional interior kernel (t² − r²)⁻¹ᐟ², multiplied by −t², agreed with the
rescaled four-dimensional kernel (1 − (r/t)²)⁻³ᐟ² to absolute error below 10⁻⁸.
The dimension-two free case admits a constant zero state and was excluded from
the counterexample check by the stated resonance condition. Independently,
Christiansen–Datchev give the dimension-two asymptotic with a nonzero, nonnegative
compactly supported potential and no zero resonance in equation (1.2) of
https://arxiv.org/abs/2312.13446.

Not stated here: the odd-dimensional background estimate and the broader invitation
to describe even-dimensional behavior. The final yes-or-no question specifies the claim.
-/

namespace OMA.S_mo_294058

open MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Interval

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def IsTestFunction {d : ℕ} (Ω : Set (Space d)) (φ : Space d → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

noncomputable def coordinateDerivative {d : ℕ} (i : Fin d) (f : Space d → ℝ) (x : Space d) : ℝ :=
  fderiv ℝ f x (PiLp.single 2 i 1)

noncomputable def laplace {d : ℕ} (f : Space d → ℝ) (x : Space d) : ℝ :=
  ∑ i : Fin d, coordinateDerivative i (coordinateDerivative i f) x

def WeakPartial {d : ℕ} (Ω : Set (Space d)) (i : Fin d)
    (f g : Space d → ℝ) : Prop :=
  ∀ φ, IsTestFunction Ω φ →
    (∫ x in Ω, f x * coordinateDerivative i φ x) = -(∫ x in Ω, g x * φ x)

structure SobolevOne {d : ℕ} (Ω : Set (Space d)) (f : Space d → ℝ) where
  gradient : Fin d → Space d → ℝ
  memLp : MemLp f 2 (volume.restrict Ω)
  gradient_memLp : ∀ i, MemLp (gradient i) 2 (volume.restrict Ω)
  gradient_weak : ∀ i, WeakPartial Ω i f (gradient i)

structure SobolevTwo {d : ℕ} (Ω : Set (Space d)) (f : Space d → ℝ)
    extends SobolevOne Ω f where
  hessian : Fin d → Fin d → Space d → ℝ
  hessian_memLp : ∀ i j, MemLp (hessian i j) 2 (volume.restrict Ω)
  hessian_weak : ∀ i j, WeakPartial Ω i (gradient j) (hessian i j)

noncomputable def l2Norm {d : ℕ} (Ω : Set (Space d)) (f : Space d → ℝ) : ℝ :=
  (eLpNorm f 2 (volume.restrict Ω)).toReal

noncomputable def SobolevOne.normSq {d : ℕ} {Ω : Set (Space d)} {f : Space d → ℝ}
    (h : SobolevOne Ω f) : ℝ :=
  l2Norm Ω f ^ 2 + ∑ i, l2Norm Ω (h.gradient i) ^ 2

noncomputable def SobolevTwo.norm {d : ℕ} {Ω : Set (Space d)} {f : Space d → ℝ}
    (h : SobolevTwo Ω f) : ℝ :=
  Real.sqrt (h.toSobolevOne.normSq +
    ∑ i, ∑ j, if i ≤ j then l2Norm Ω (h.hessian i j) ^ 2 else 0)

def SupportedInBall {d : ℕ} (R : ℝ) (f : Space d → ℝ) : Prop :=
  ∀ᵐ x ∂volume, ‖x‖ > R → f x = 0

noncomputable def schrodingerPairing {d : ℕ} (q f φ : Space d → ℝ) : ℝ :=
  ∫ x, f x * (-laplace φ x + q x * φ x)

def ShiftedSchrodinger {d : ℕ} (q : Space d → ℝ) (energy : ℝ)
    (f g : Space d → ℝ) : Prop :=
  Nonempty (SobolevTwo univ f) ∧ MemLp g 2 volume ∧
  ∀ φ, IsTestFunction univ φ →
    schrodingerPairing q f φ - energy * (∫ x, f x * φ x) = ∫ x, g x * φ x

def InResolvent {d : ℕ} (q : Space d → ℝ) (energy : ℝ) : Prop :=
  (∀ g : Space d → ℝ, MemLp g 2 volume → ∃ f, ShiftedSchrodinger q energy f g) ∧
  ∃ M : ℝ, 0 < M ∧
    ∀ f g, ShiftedSchrodinger q energy f g → l2Norm univ f ≤ M * l2Norm univ g

def InDiscreteSpectrum {d : ℕ} (q : Space d → ℝ) (energy : ℝ) : Prop :=
  (∃ f, ShiftedSchrodinger q energy f 0 ∧ ¬ f =ᵐ[volume] 0) ∧
  (∃ ε : ℝ, 0 < ε ∧
    ∀ nearby : ℝ, 0 < |nearby - energy| → |nearby - energy| < ε → InResolvent q nearby) ∧
  ∃ (m : ℕ) (generators : Fin m → Space d → ℝ),
    (∀ i, ShiftedSchrodinger q energy (generators i) 0) ∧
    ∀ f, ShiftedSchrodinger q energy f 0 →
      ∃ a : Fin m → ℝ, f =ᵐ[volume] fun x => ∑ i, a i * generators i x

def HasZeroResonance {d : ℕ} (q : Space d → ℝ) : Prop :=
  ∃ f : Space d → ℝ,
    (¬ f =ᵐ[volume] 0) ∧
    (∀ R : ℝ, 0 < R → Nonempty (SobolevTwo (Metric.ball 0 R) f)) ∧
    (∀ φ, IsTestFunction univ φ → schrodingerPairing q f φ = 0) ∧
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧
      ∀ᵐ x ∂volume, R < ‖x‖ → |f x| ≤ C / ‖x‖ ^ (d - 2)

structure WaveSolution {d : ℕ} (q u₀ u₁ : Space d → ℝ)
    (u : ℝ → Space d → ℝ) where
  velocity : ℝ → Space d → ℝ
  displacementH1 : ∀ t, SobolevOne univ (u t)
  velocityL2 : ∀ t, MemLp (velocity t) 2 volume
  displacement_continuous :
    ContinuousOn (fun t => (displacementH1 t).memLp.toLp (u t)) (Ici 0)
  gradient_continuous : ∀ i,
    ContinuousOn (fun t =>
      ((displacementH1 t).gradient_memLp i).toLp ((displacementH1 t).gradient i)) (Ici 0)
  velocity_continuous : ContinuousOn (fun t => (velocityL2 t).toLp (velocity t)) (Ici 0)
  initial_displacement : u 0 =ᵐ[volume] u₀
  initial_velocity : velocity 0 =ᵐ[volume] u₁
  displacement_equation : ∀ φ, IsTestFunction univ φ → ∀ t : ℝ, 0 ≤ t →
    (∫ x, (u t x - u 0 x) * φ x) = ∫ s in 0..t, (∫ x, velocity s x * φ x)
  velocity_equation : ∀ φ, IsTestFunction univ φ → ∀ t : ℝ, 0 ≤ t →
    (∫ x, (velocity t x - velocity 0 x) * φ x) =
      -(∫ s in 0..t, schrodingerPairing q (u s) φ)

theorem main :
    ∀ (d : ℕ), 0 < d → Even d →
    ∀ (q : Space d → ℝ), MemLp q ⊤ volume → (∃ R > 0, SupportedInBall R q) →
    (∀ energy : ℝ, ¬ InDiscreteSpectrum q energy) → ¬ HasZeroResonance q →
    ∀ (R : ℝ), 0 < R →
    ∀ (Ω : Set (Space d)), IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω →
      ∃ C γ T : ℝ, 0 < C ∧ 0 < γ ∧ 0 < T ∧
        ∀ (u₀ u₁ : Space d → ℝ) (h₀ : SobolevOne univ u₀),
          MemLp u₁ 2 volume → SupportedInBall R u₀ → SupportedInBall R u₁ →
          ∀ (u : ℝ → Space d → ℝ), Nonempty (WaveSolution q u₀ u₁ u) →
          ∀ t : ℝ, T ≤ t → ∃ h : SobolevTwo Ω (u t),
            h.norm ≤ C * Real.exp (-γ * t) *
              (Real.sqrt h₀.normSq + l2Norm univ u₁) := by
  sorry

end OMA.S_mo_294058
