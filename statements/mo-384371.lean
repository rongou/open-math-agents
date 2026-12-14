import Mathlib

/-!
# Maximum entropy in the hyperbolic plane
https://mathoverflow.net/questions/384371

Use geodesic polar coordinates about the prescribed point, in curvature
minus one. Write t = cosh r - 1. The area element sinh r dr dθ becomes
dt dθ. The pole has zero area and angles run through one full turn.
The loss is cosh(distance) - 1 by the hyperbolic law of cosines.
Its expected value is minimized at the mean and its minimum is the
variance. This loss agrees to second order with half the squared distance.
No symmetry is imposed on competing densities. Entropy is relative to
hyperbolic area. We separate the case of entropy minus infinity.
-/
noncomputable section
namespace OMA.S_mo_384371
open Real Set MeasureTheory

abbrev Polar := ℝ × ℝ
def area : Measure Polar :=
  (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc 0 (2 * π)))

def side (t : ℝ) := √((1 + t)^2 - 1)

def loss (s a : ℝ) (z : Polar) :=
  (1 + s) * (1 + z.1) - side s * side z.1 * cos (z.2 - a) - 1

def admissible (v : ℝ) (f : Polar → ℝ) : Prop :=
  (∀ᵐ z ∂area, 0 ≤ f z) ∧ Integrable f area ∧ (∫ z, f z ∂area) = 1 ∧
  Integrable (fun z => z.1 * f z) area ∧ (∫ z, z.1 * f z ∂area) = v ∧
  ∀ s : ℝ, 0 < s → ∀ a : ℝ, Integrable (fun z => loss s a z * f z) area ∧
    v ≤ ∫ z, loss s a z * f z ∂area

def gibbs (v : ℝ) (z : Polar) := (1 / (2 * π * v)) * exp (-(1 / v) * z.1)

def info (f : Polar → ℝ) (z : Polar) := -(f z * log (f z))

theorem main :
    (∀ r : ℝ, 0 ≤ r → side (cosh r - 1) = sinh r ∧
      HasDerivAt (fun x => cosh x - 1) (sinh r) r) ∧
    (Set.BijOn (fun r : ℝ => cosh r - 1) (Ioi 0) (Ioi 0)) ∧
    (∀ g : ℝ → ℝ, (∫ t in Ioi (0 : ℝ), g t) =
      ∫ r in Ioi (0 : ℝ), sinh r * g (cosh r - 1)) ∧
    (∀ r u : ℝ, 0 ≤ r → 0 ≤ u → ∀ θ a : ℝ,
      loss (cosh u - 1) a (cosh r - 1, θ) =
      cosh u * cosh r - sinh u * sinh r * cos (θ - a) - 1) ∧
    (∀ (a : ℝ) (z : Polar), loss 0 a z = z.1) ∧
    ∀ v : ℝ, 0 < v →
    admissible v (gibbs v) ∧
    (∀ s : ℝ, 0 < s → ∀ a : ℝ, v < ∫ z, loss s a z * gibbs v z ∂area) ∧
    Integrable (info (gibbs v)) area ∧
    (∫ z, info (gibbs v) z ∂area) = 1 + log (2 * π * v) ∧
    ∀ f, admissible v f →
      Integrable (fun z => max (info f z) 0) area ∧
      (Integrable (info f) area →
        (∫ z, info f z ∂area) ≤ 1 + log (2 * π * v) ∧
        ((∫ z, info f z ∂area) = 1 + log (2 * π * v) ↔ f =ᵐ[area] gibbs v)) := by
  sorry
end OMA.S_mo_384371
