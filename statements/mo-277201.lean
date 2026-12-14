import Mathlib

/-!
# Space-time Poincaré inequality for solution of parabolic equation

Source: https://mathoverflow.net/questions/277201
Credit: @bufoproover

Let n be a positive integer and R > 0. For an open Euclidean ball B_R of
radius R about any center in ℝⁿ, set Q_R = B_R × (−R², 0], with product
Lebesgue measure. Applying spatial Poincaré at each time bounds the squared
deviation from the spatial mean at that time by the integral of the
squared spatial gradient. For general functions, adding a multiple of time
shows why the slice means cannot in general be replaced by a single constant.

Suppose instead that u : ℝⁿ × ℝ → ℝ solves the nondivergence equation
∂ₜu = ∑ᵢ ∑ⱼ aⁱʲ ∂ᵢ∂ⱼu, with both spatial indices running from 1 to n
(represented by Fin n). The entries of A belong to L∞ on all of space-time.
For 0 < λ ≤ Λ, the ellipticity bounds are understood as
λ|v|² ≤ vᵀAv ≤ Λ|v|² for every v ∈ ℝⁿ at almost every space-time point.

We interpret solution in the strong almost-everywhere sense: u, its first
and second weak spatial derivatives, and its first weak time derivative
are locally integrable on ℝⁿ × ℝ, and the equation holds almost everywhere
there. Weak derivatives are specified by integration by parts against
smooth compactly supported test functions. No continuity or everywhere
existence of ordinary derivatives is required.

Is there a positive constant C depending only on R, n, λ, and Λ such that
∫_{Q_R} |u − ū|² ≤ C ∫_{Q_R} |∇ₓu|² for all such coefficients, solutions,
and ball centers? Here ū is the integral of u over Q_R divided by its
volume, and |∇ₓu|² is the sum of the squares of the first weak spatial
derivatives. The two squared integrals are taken as nonnegative integrals,
which may be infinite. The additional bound on the spatial derivatives
of the coefficients mentioned for the application is not assumed.
-/

namespace OMA.S_mo_277201

open MeasureTheory
open scoped BigOperators ContDiff

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev SpaceTime (n : ℕ) := Space n × ℝ

noncomputable def spatialDirection {n : ℕ} (i : Fin n) : SpaceTime n :=
  (EuclideanSpace.single i (1 : ℝ), 0)

def HasWeakDirectionalDerivative {n : ℕ} (μ : Measure (SpaceTime n))
    (v : SpaceTime n) (f g : SpaceTime n → ℝ) : Prop :=
  LocallyIntegrable f μ ∧ LocallyIntegrable g μ ∧
    ∀ φ : SpaceTime n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ z, g z * φ z ∂μ) = -(∫ z, f z * (fderiv ℝ φ z) v ∂μ)

theorem main :
    ∀ (n : ℕ), 0 < n →
    ∀ (R lam Λ : ℝ), 0 < R → 0 < lam → lam ≤ Λ →
    let μ : Measure (SpaceTime n) :=
      (volume : Measure (Space n)).prod (volume : Measure ℝ)
    ∃ C : ℝ, 0 < C ∧
      ∀ (c : Space n) (A : SpaceTime n → Matrix (Fin n) (Fin n) ℝ)
        (u : SpaceTime n → ℝ) (dxu : Fin n → SpaceTime n → ℝ)
        (dxxu : Fin n → Fin n → SpaceTime n → ℝ) (dtu : SpaceTime n → ℝ),
        (∀ i j : Fin n, MemLp (fun z => A z i j) ⊤ μ) →
        (∀ᵐ z ∂μ, ∀ v : Fin n → ℝ,
          let q := dotProduct v ((A z).mulVec v)
          lam * dotProduct v v ≤ q ∧ q ≤ Λ * dotProduct v v) →
        (∀ i : Fin n, HasWeakDirectionalDerivative μ (spatialDirection i) u (dxu i)) →
        (∀ i j : Fin n,
          HasWeakDirectionalDerivative μ (spatialDirection i) (dxu j) (dxxu i j)) →
        HasWeakDirectionalDerivative μ (0, 1) u dtu →
        (∀ᵐ z ∂μ, dtu z = ∑ i : Fin n, ∑ j : Fin n, A z i j * dxxu i j z) →
        let μQ := μ.restrict (Set.prod (Metric.ball c R) (Set.Ioc (-(R ^ 2)) 0))
        let ubar := MeasureTheory.average μQ u
        (∫⁻ z, ENNReal.ofReal (|u z - ubar| ^ 2) ∂μQ) ≤
          ENNReal.ofReal C *
            (∫⁻ z, ENNReal.ofReal (∑ i : Fin n, (dxu i z) ^ 2) ∂μQ) := by
  sorry

end OMA.S_mo_277201
