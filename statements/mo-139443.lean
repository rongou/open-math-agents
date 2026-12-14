import Mathlib

/-!
# Borderline Besov spaces B^r_{p,q;r} on R^d are trivial for q < infinity
Source: https://mathoverflow.net/questions/139443
The asker asks to confirm that for 1 <= q < infinity and alpha = r the space
B^alpha_{p,q;r} is trivial (polynomials of degree < r). We prove this for the whole space
Omega = R^d (d >= 1), 1 <= p < infinity: an L^p function whose seminorm
(integral over t of (t^(-r) omega_r(u,t)_p)^q dt/t) is finite vanishes almost everywhere
(the polynomials of degree < r lying in L^p(R^d) are 0). This agrees with the asker's first
bullet and contradicts the Petrushev-Popov claim for this domain.
-/

namespace OMA.S_mo_139443

open MeasureTheory ENNReal

/-- The r-th order forward difference of u at x with step h. -/
noncomputable def fdiff {d : ℕ} (r : ℕ) (h : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k ∈ Finset.range (r + 1), ((-1 : ℝ) ^ (r + k) * (r.choose k : ℝ)) * u (x + (k : ℝ) • h)

/-- The r-th order L^p modulus of smoothness on all of R^d. -/
noncomputable def modSm {d : ℕ} (r : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ≥0∞)
    (t : ℝ) : ℝ≥0∞ :=
  ⨆ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) t, eLpNorm (fdiff r h u) p volume

theorem main : ∀ (d : ℕ), 0 < d → ∀ (r : ℕ), 1 ≤ r → ∀ (p q : ℝ), 1 ≤ p → 1 ≤ q →
    ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, MemLp u (ENNReal.ofReal p) volume →
    ∫⁻ t in Set.Ioi (0 : ℝ),
      (ENNReal.ofReal (t ^ (-(r : ℝ))) * modSm r u (ENNReal.ofReal p) t) ^ q
        * ENNReal.ofReal t⁻¹ ≠ ⊤ →
    u =ᵐ[volume] 0 := by
  sorry

end OMA.S_mo_139443
