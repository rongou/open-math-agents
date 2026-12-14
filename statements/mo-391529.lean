import Mathlib

/-!
# Green's first identity after a change of norm

Source: https://mathoverflow.net/questions/391529

The ordinary Euclidean Green identity is the input identity stated in the
question. The theorem transports that identity to the Hausdorff measures of
any other norm, with the same Euclidean differential operators. The boundary
normal is a positive scalar multiple of the Euclidean outward unit normal
almost everywhere. The scalar is the ratio of the volume multiplier to the
boundary measure change, expressed using a Radon–Nikodym derivative.

For the unit disk, doubling the norm scales area by four and boundary
length by two. With the constant function one and the squared radius
divided by two, the original Euclidean unit normal gives the wrong flux
after this change of measure.
-/

namespace OMA.S_mo_391529

open MeasureTheory
open scoped ENNReal NNReal ContDiff

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def grad {n : ℕ} (s : Set (E n)) (f : E n → ℝ) (x : E n) : E n :=
  WithLp.toLp 2 (fun i => fderivWithin ℝ f s x (EuclideanSpace.single i 1))

noncomputable def laplacian {n : ℕ} (s : Set (E n)) (f : E n → ℝ) (x : E n) : ℝ :=
  ∑ i, fderivWithin ℝ (grad s f) s x (EuclideanSpace.single i 1) i

/-- A fixed positive factor specifies the normalization of the Hausdorff
measure in each dimension, independently of the norm. -/
noncomputable def hausdorff (V : Type*) [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
    (d : ℕ) (a : ℝ≥0) : Measure V :=
  a • μH[(d : ℝ)]

/-- Pull the Hausdorff measure in the new norm back to the Euclidean
coordinates in which the gradients and the normal are written. -/
noncomputable def changedHausdorff {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    (e : E n ≃L[ℝ] V) (d : ℕ) (a : ℝ≥0) : Measure (E n) :=
  (hausdorff V d a).map e.symm

/-- The ordinary Euclidean identity on the domain is taken as given.
The ordinary boundary measure is sigma-finite on a smooth boundary.
The normalization factors can in particular be chosen to be the Euclidean
volumes of the half-unit balls in the two indicated dimensions. -/
def GreenTransport : Prop :=
    ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
      [MeasurableSpace V] [BorelSpace V]
      (e : E (n + 1) ≃L[ℝ] V) (a b : ℝ≥0) (_ : 0 < a) (_ : 0 < b)
      (Ω : Set (E (n + 1))) (normal : E (n + 1) → E (n + 1)),
      let Γ := frontier Ω
      let μ₀ := (hausdorff (E (n + 1)) (n + 1) a).restrict Ω
      let ν₀ := (hausdorff (E (n + 1)) n b).restrict Γ
      let μ := (changedHausdorff e (n + 1) a).restrict Ω
      let ν := (changedHausdorff e n b).restrict Γ
      SigmaFinite ν₀ →
      (∀ (f g : E (n + 1) → ℝ), ContDiffOn ℝ ∞ f (closure Ω) → ContDiffOn ℝ ∞ g (closure Ω) →
        (∫ x, inner ℝ (grad (closure Ω) f x) (grad (closure Ω) g x) ∂μ₀) =
          (∫ x, f x * inner ℝ (grad (closure Ω) g x) (normal x) ∂ν₀) -
            (∫ x, f x * laplacian (closure Ω) g x ∂μ₀)) →
      ∃ c : ℝ≥0, 0 < c ∧ μ = c • μ₀ ∧ ν₀ ≪ ν ∧ ν ≪ ν₀ ∧
        let w := fun x => (c : ℝ) * (ν₀.rnDeriv ν x).toReal
        (∀ᵐ x ∂ν, 0 < w x) ∧
        ∀ (f g : E (n + 1) → ℝ), ContDiffOn ℝ ∞ f (closure Ω) → ContDiffOn ℝ ∞ g (closure Ω) →
          (∫ x, inner ℝ (grad (closure Ω) f x) (grad (closure Ω) g x) ∂μ) =
            (∫ x, f x * inner ℝ (grad (closure Ω) g x) (w x • normal x) ∂ν) -
              (∫ x, f x * laplacian (closure Ω) g x ∂μ)

def unitDisk : Set (E 2) := Metric.ball 0 1

noncomputable def diskQuadratic (x : E 2) : ℝ := (1 / 2 : ℝ) * ‖x‖ ^ 2

/-- The map sending `x` to `2 • x` realizes the doubled Euclidean norm
by pulling back the Euclidean norm and its Hausdorff measures. -/
noncomputable def diskDilation : E 2 ≃L[ℝ] E 2 :=
  Units.mk0 (2 : ℝ) (by norm_num) • ContinuousLinearEquiv.refl ℝ (E 2)

/-- On the unit circle the point `x` is itself the Euclidean outward unit
normal. For `f = 1` and `g = diskQuadratic`, the positive Laplacian
integral and the Euclidean identity force a nonzero Euclidean flux.
With the doubled norm, the same unit normal no longer gives the identity. -/
def UnitDiskFluxObstruction : Prop :=
  ContDiff ℝ ∞ diskQuadratic ∧
  (∀ x ∈ frontier unitDisk, ‖x‖ = 1 ∧ grad (closure unitDisk) diskQuadratic x = x) ∧
  ∀ (a b : ℝ≥0), 0 < a → 0 < b →
    let s := closure unitDisk
    let Γ := frontier unitDisk
    let μ₀ := (hausdorff (E 2) 2 a).restrict unitDisk
    let ν₀ := (hausdorff (E 2) 1 b).restrict Γ
    let μ := (changedHausdorff diskDilation 2 a).restrict unitDisk
    let ν := (changedHausdorff diskDilation 1 b).restrict Γ
    let gradientTerm := fun ρ => ∫ x, inner ℝ (grad s (fun _ => 1) x) (grad s diskQuadratic x) ∂ρ
    let bulk := fun ρ => ∫ x, laplacian s diskQuadratic x ∂ρ
    let flux := fun ρ => ∫ x, inner ℝ (grad s diskQuadratic x) x ∂ρ
    μ = (4 : ℝ≥0) • μ₀ ∧ ν = (2 : ℝ≥0) • ν₀ ∧
      0 < bulk μ₀ ∧ (gradientTerm μ₀ = flux ν₀ - bulk μ₀ →
        gradientTerm μ ≠ flux ν - bulk μ)

theorem main : GreenTransport ∧ UnitDiskFluxObstruction := by
  sorry

end OMA.S_mo_391529
