import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# MathOverflow 296238: Curvature on bad 2-orbifolds

We formalize the proof that closed bad 2-orbifolds — teardrops `S²(n)` (`n ≥ 2`) and
`(p, q)`-footballs/spindles `S²(p, q)` (`p, q ≥ 2`, `p ≠ q`) — admit no constant-curvature
orbifold metric, together with the sharp existence of constant-curvature metrics on good
`(p, p)`-footballs:

1. **Orbifold Euler characteristic and finite spherical-cover obstruction (Thurston /
   Killing-Hopf)**:
   - For a teardrop `S²(n)` (`n ≥ 2`), `χ_orb = 1 + 1/n > 0`, and there is no positive
     integer `N` with `χ_orb = 2 / N`.
   - For a `(p, q)`-spindle `S²(p, q)` (`p, q ≥ 2`), `χ_orb = 1/p + 1/q > 0`, and there
     exists a positive integer `N` with `p ∣ N`, `q ∣ N`, and `χ_orb = 2 / N` if and only
     if `p = q` (in which case `N = p`).
   - Any closed orientable 2-orbifold `(g, L)` with cone orders `≥ 2` and `χ_orb > 0`
     must have `g = 0` and at most `3` cone points.
2. **Direct constant-curvature rotational metric obstruction (Wu 1991)**:
   For any `L > 0`, `K ∈ ℝ`, `p, q ≥ 1`, and `C²` warping profile `f` on `[0, L]` solving
   the constant-Gauss-curvature Jacobi equation `f'' + K · f = 0` with `f(0) = f(L) = 0`,
   `f > 0` on `(0, L)`, and cone-angle boundary derivatives `f'(0) = 1/p`, `f'(L) = -1/q`,
   necessarily `K > 0` (by convexity when `K ≤ 0`) and `p = q` (by conservation of the
   first integral `E(r) = (f'(r))² + K · (f(r))²`). Thus neither teardrops (`p = 1, q ≥ 2`)
   nor bad `(p, q)`-footballs (`p ≠ q`) admit a constant-curvature rotational metric.
3. **Sharpness (good `(p, p)`-footballs)**:
   Conversely, for every `p ≥ 1` and every `K > 0`, there exist `L > 0` and `f, f', f''`
   realizing a constant-curvature `K` rotational metric on `S²(p, p)`.
-/

namespace OMA.S_mo_296238

theorem main :
    -- Part 1: Orbifold Euler characteristic & finite spherical-cover obstruction
    ((∀ n : ℕ, 2 ≤ n →
        let chi : ℚ := 2 - (1 - (n : ℚ)⁻¹)
        0 < chi ∧ ¬ ∃ N : ℕ, 1 ≤ N ∧ chi = 2 / (N : ℚ)) ∧
     (∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
        let chi : ℚ := 2 - (1 - (p : ℚ)⁻¹) - (1 - (q : ℚ)⁻¹)
        0 < chi ∧
        ((∃ N : ℕ, 1 ≤ N ∧ p ∣ N ∧ q ∣ N ∧ chi = 2 / (N : ℚ)) ↔ p = q)) ∧
     (∀ (g : ℕ) (L : List ℕ), (∀ n ∈ L, 2 ≤ n) →
        (0 : ℚ) < (2 - 2 * (g : ℚ)) - (L.map fun n : ℕ => (1 : ℚ) - (n : ℚ)⁻¹).sum →
        g = 0 ∧ L.length ≤ 3)) ∧
    -- Part 2: Direct constant-curvature Jacobi ODE obstruction (Wu 1991)
    (∀ (L K : ℝ) (p q : ℕ) (f f' f'' : ℝ → ℝ),
      0 < L → 1 ≤ p → 1 ≤ q →
      (∀ r ∈ Set.Icc 0 L, HasDerivAt f (f' r) r ∧ HasDerivAt f' (f'' r) r ∧ f'' r + K * f r = 0) →
      f 0 = 0 → f L = 0 →
      (∀ r ∈ Set.Ioo 0 L, 0 < f r) →
      f' 0 = (p : ℝ)⁻¹ → f' L = -(q : ℝ)⁻¹ →
      0 < K ∧ p = q) ∧
    -- Part 3: Sharpness — every good (p, p)-football admits a constant curvature K > 0 metric
    (∀ (K : ℝ) (p : ℕ), 0 < K → 1 ≤ p →
      ∃ (L : ℝ) (f f' f'' : ℝ → ℝ),
        0 < L ∧
        (∀ r ∈ Set.Icc 0 L, HasDerivAt f (f' r) r ∧ HasDerivAt f' (f'' r) r ∧ f'' r + K * f r = 0) ∧
        f 0 = 0 ∧ f L = 0 ∧
        (∀ r ∈ Set.Ioo 0 L, 0 < f r) ∧
        f' 0 = (p : ℝ)⁻¹ ∧ f' L = -(p : ℝ)⁻¹) := by
  sorry

end OMA.S_mo_296238
