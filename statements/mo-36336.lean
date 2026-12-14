import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Sharpness of the exponential Mahler-measure bound in terms of the regulator for unit rank r = 1

Source: https://mathoverflow.net/questions/36336

The asker asks for an upper bound (better than exponential in the regulator `R`) on the minimax
`min_U max_{u_i ∈ U} M(u_i)` over all bases `U = {u_1, ..., u_r}` of fundamental units of a
number field `K` of unit rank `r = r_1 + r_2 - 1`, where `M(a)` is the Mahler measure (the
product of all archimedean absolute values of `a` that exceed `1`).

As pointed out in the answer and comments, in the real quadratic case (`r = 1`), the fundamental
unit is unique up to sign and inversion (`v ∈ {u, -u, u⁻¹, -u⁻¹}` where `u > 1` has Galois
conjugate `s * u⁻¹` with `s ∈ {-1, 1}`):
1. Every choice of generator `v ∈ {u, -u, u⁻¹, -u⁻¹}` has the exact same Mahler measure
   `M(v) = max(1, |v|) * max(1, |v̄|) = u = exp(R)`, where `R = |log |v|| = log u` is the
   regulator. Thus the minimax over all fundamental bases is identically `exp(R)`.
2. For the infinite family of real quadratic units `u_t = (t + √(t² + 4)) / 2` (`t ∈ ℕ, t ≥ 1`)
   solving `u_t² - t u_t - 1 = 0` (with conjugate `ū_t = -u_t⁻¹`), `R_t = log u_t` grows
   arbitrarily large with `M(u_t) = exp(R_t)`; in particular, for every `c < 1` and `C > 0`,
   there exists `t ≥ 1` with `M(u_t) > C * exp(c * R_t)`, so no sub-exponential bound holds
   for `r = 1`.

Credit: @yhay81

Not stated: upper bounds for higher unit rank `r > 1` (e.g. via Minkowski's second theorem /
LLL reduction on the logarithmic unit lattice).
-/

namespace OMA.S_mo_36336

/-- The archimedean Mahler measure of a real quadratic unit with embeddings `v` and `vbar`. -/
noncomputable def quadMahler (v vbar : ℝ) : ℝ :=
  max 1 |v| * max 1 |vbar|

theorem main :
    (∀ (u s : ℝ), 1 < u → (s = 1 ∨ s = -1) →
      ∀ (v vbar : ℝ),
        ((v = u ∧ vbar = s * u⁻¹) ∨
         (v = -u ∧ vbar = -(s * u⁻¹)) ∨
         (v = u⁻¹ ∧ vbar = s * u) ∨
         (v = -u⁻¹ ∧ vbar = -(s * u))) →
        |Real.log (|v|)| = Real.log u ∧
        quadMahler v vbar = Real.exp (|Real.log (|v|)|)) ∧
    (∀ (c C : ℝ), c < 1 → 0 < C →
      ∃ (t : ℕ), 1 ≤ t ∧
        let u : ℝ := ((t : ℝ) + Real.sqrt ((t : ℝ) ^ 2 + 4)) / 2
        let ubar : ℝ := ((t : ℝ) - Real.sqrt ((t : ℝ) ^ 2 + 4)) / 2
        u ^ 2 - (t : ℝ) * u - 1 = 0 ∧
        ubar = -u⁻¹ ∧
        1 < u ∧
        quadMahler u ubar = Real.exp (Real.log u) ∧
        C * Real.exp (c * Real.log u) < quadMahler u ubar) := by
  sorry

end OMA.S_mo_36336
