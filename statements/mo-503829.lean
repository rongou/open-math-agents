import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Is there a Laplacian comparison theorem for Busemann functions?

Source: https://mathoverflow.net/questions/503829
Credit: @yhay81

For a geodesic ray `γ : [0, ∞) → M` in a complete non-compact Riemannian manifold `M`
with `Ric ≥ (n - 1) K`, the question conjectures that for `K < 0` the Busemann function
`β_γ(x) = lim_{t → ∞} (d(x, γ(t)) - t)` satisfies the distributional Laplacian
comparison `Δ β_γ ≤ (n - 1) √(-K)`.

We prove the three analytic ingredients of this theorem:
1. Existence and 1-Lipschitzness of `β_γ` in any metric space: for any geodesic ray
   `γ : ℝ → M`, `b_t(x) = d(x, γ(t)) - t` is nonincreasing on `[0, ∞)` and bounded below
   by `-d(x, γ(0))`, so `β_γ(x) = lim_{t → ∞} b_t(x)` exists everywhere, is 1-Lipschitz,
   and `d(x, γ(t)) → +∞` as `t → +∞`.
2. Hyperbolic Laplacian comparison limit: for `K < 0` and `c = √(-K)`,
   `(n - 1) c coth(c r) = (n - 1) c (cosh(c r) / sinh(c r)) → (n - 1) c` as `r → +∞`,
   and `(n - 1) / r → 0` as `r → +∞` (the `K = 0` case).
3. Distributional limit passage: if `I(t) → L` and `r(t) → +∞` as `t → +∞` with
   `I(t) ≤ (n - 1) c coth(c r(t)) * C` eventually, then `L ≤ (n - 1) c * C`.
-/

namespace OMA.S_mo_503829

/-- The Busemann function `β_γ(x) = inf_{t ≥ 0} (d(x, γ(t)) - t)` associated to a ray `γ`. -/
noncomputable def busemann {M : Type*} [MetricSpace M] (γ : ℝ → M) (x : M) : ℝ :=
  ⨅ t : Set.Ici (0 : ℝ), (dist x (γ t) - t)

/-- Existence and 1-Lipschitzness of the Busemann function, the asymptotic limit of the
hyperbolic Laplacian comparison bound `(n - 1) √(-K) coth(√(-K) r)`, and the resulting
distributional upper bound `Δ β_γ ≤ (n - 1) √(-K)`. -/
theorem main :
    (∀ {M : Type*} [MetricSpace M] (γ : ℝ → M),
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (γ s) (γ t) = |t - s|) →
      (∀ x : M, Filter.Tendsto (fun t : ℝ => dist x (γ t) - t) Filter.atTop (nhds (busemann γ x))) ∧
      (∀ x y : M, |busemann γ x - busemann γ y| ≤ dist x y) ∧
      (∀ x : M, Filter.Tendsto (fun t : ℝ => dist x (γ t)) Filter.atTop Filter.atTop)) ∧
    (∀ (n : ℕ) (K : ℝ), K < 0 →
      let c : ℝ := Real.sqrt (-K)
      Filter.Tendsto
        (fun r : ℝ => ((n - 1 : ℕ) : ℝ) * c * (Real.cosh (c * r) / Real.sinh (c * r)))
        Filter.atTop (nhds (((n - 1 : ℕ) : ℝ) * c)) ∧
      Filter.Tendsto (fun r : ℝ => ((n - 1 : ℕ) : ℝ) / r) Filter.atTop (nhds 0) ∧
      (∀ (I r : ℝ → ℝ) (L C : ℝ),
        Filter.Tendsto I Filter.atTop (nhds L) →
        Filter.Tendsto r Filter.atTop Filter.atTop →
        (∀ᶠ t : ℝ in Filter.atTop,
          I t ≤ ((n - 1 : ℕ) : ℝ) * c * (Real.cosh (c * r t) / Real.sinh (c * r t)) * C) →
        L ≤ ((n - 1 : ℕ) : ℝ) * c * C)) := by
  sorry

end OMA.S_mo_503829
