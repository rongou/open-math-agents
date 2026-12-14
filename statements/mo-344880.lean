import Mathlib

/-!
# Limits of harmonic measures at a boundary point
Source: https://mathoverflow.net/questions/344880
The asker takes a bounded domain `D` in `R^m`, a boundary point `y` and points `x_n` of `D`
tending to `y`, and asks what weak limit points the harmonic measures `omega(x_n, D)` can have.

Harmonic measure is encoded by its defining property: `omega x` is a probability measure on the
boundary of `D` such that `h(x) = integral of h d(omega x)` for every function `h` that is
harmonic in `D` and continuous on the closure of `D` (this holds for the harmonic measure of
every bounded open set). The claim: if `y` is an exposed boundary point (a linear functional
attains its strict maximum over the closure of `D` only at `y`, which holds for example at every
boundary point of a ball or of any strictly convex bounded domain), then `omega(x_n, D)`
converges weakly to the Dirac mass at `y`, i.e. the limit measure is `delta_y`.
For a continuous function on the boundary (extended continuously, by Tietze, if desired) the
integrals against `omega x_n` converge to its value at `y`.
-/

namespace OMA.S_mo_344880

open MeasureTheory Filter Topology InnerProductSpace

theorem main : ∀ (m : ℕ) (D : Set (EuclideanSpace ℝ (Fin m))), IsOpen D →
    Bornology.IsBounded D →
    ∀ (ω : EuclideanSpace ℝ (Fin m) → Measure (EuclideanSpace ℝ (Fin m))),
    (∀ x ∈ D, IsProbabilityMeasure (ω x)) →
    (∀ x ∈ D, ω x (frontier D)ᶜ = 0) →
    (∀ x ∈ D, ∀ h : EuclideanSpace ℝ (Fin m) → ℝ,
      ContinuousOn h (closure D) → HarmonicOnNhd h D → ∫ z, h z ∂(ω x) = h x) →
    ∀ y ∈ frontier D,
    (∃ ℓ : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ, ∀ z ∈ closure D, z ≠ y → ℓ z < ℓ y) →
    ∀ xs : ℕ → EuclideanSpace ℝ (Fin m), (∀ n, xs n ∈ D) → Tendsto xs atTop (𝓝 y) →
    ∀ f : EuclideanSpace ℝ (Fin m) → ℝ, ContinuousOn f (frontier D) →
    Tendsto (fun n => ∫ z, f z ∂(ω (xs n))) atTop (𝓝 (f y)) := by
  sorry

end OMA.S_mo_344880
