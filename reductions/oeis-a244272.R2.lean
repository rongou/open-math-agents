import OMAStatements.S_oeis_a244272

-- Reduction oeis-a244272.R2 of A244272: Decimal expansion of exp(gamma)/log(2), a conjectural constant related to the asymptotic counting of Mersenne primes, where gamma
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A244272: the two one-sided halves of Lenstra's Mersenne-prime-exponent asymptotic

`M n` counts the prime exponents `p ≤ n` with `2 ^ p - 1` prime. The conjecture has two
directions that are known by completely different means (in fact neither is known):

* `H1`, the upper half: there are not *more* Mersenne prime exponents than the heuristic
  predicts, `M n ≤ (1 + ε) * exp(γ)/log 2 * log n` eventually.
* `H2`, the lower half: there are not *fewer*, `(1 - ε) * exp(γ)/log 2 * log n ≤ M n`
  eventually. This half already contains the infinitude of Mersenne primes.

The file proves that the two halves together give exactly the target: `H2` turns
`exp(γ)/log 2 * log n → ∞` into `Tendsto M atTop atTop`, and both halves squeeze the ratio
`M n / (exp(γ)/log 2 * log n)` into every neighbourhood of `1`, which is the asymptotic.
-/

namespace OMA.R_oeis_a244272_R2

open Filter Asymptotics
open scoped Topology

/-- The upper half of Lenstra's asymptotic: eventually `M n` is at most `1 + ε` times the
predicted main term. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (OMA.S_oeis_a244272.M n : ℝ) ≤
      (1 + ε) * (Real.exp Real.eulerMascheroniConstant / Real.log 2 * Real.log n)

/-- The lower half of Lenstra's asymptotic: eventually `M n` is at least `1 - ε` times the
predicted main term. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (1 - ε) * (Real.exp Real.eulerMascheroniConstant / Real.log 2 * Real.log n) ≤
      (OMA.S_oeis_a244272.M n : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a244272.main := by
  intro h1 h2
  have hc : 0 < Real.exp Real.eulerMascheroniConstant / Real.log 2 :=
    div_pos (Real.exp_pos _) (Real.log_pos (by norm_num))
  constructor
  · -- the lower half forces `M n` to infinity
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hhalf : Tendsto
        (fun n : ℕ => (1 / 2) *
          (Real.exp Real.eulerMascheroniConstant / Real.log 2 * Real.log n)) atTop atTop := by
      have h := hlog.const_mul_atTop (show 0 < (1 / 2) * (Real.exp Real.eulerMascheroniConstant /
        Real.log 2) from by positivity)
      simpa only [mul_assoc] using h
    refine tendsto_atTop_mono' atTop ?_ hhalf
    filter_upwards [h2 (1 / 2) (by norm_num)] with n hn
    norm_num at hn
    exact hn
  · -- both halves squeeze the ratio to `1`
    apply isEquivalent_of_tendsto_one
    change Tendsto (fun n : ℕ => (OMA.S_oeis_a244272.M n : ℝ) /
      (Real.exp Real.eulerMascheroniConstant / Real.log 2 * Real.log n)) atTop (𝓝 1)
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε2 : 0 < ε / 2 := by linarith
    filter_upwards [h1 (ε / 2) hε2, h2 (ε / 2) hε2,
      eventually_ge_atTop (2 : ℕ)] with n hupper hlower hn
    have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    have hpos : 0 < Real.exp Real.eulerMascheroniConstant / Real.log 2 * Real.log n :=
      mul_pos hc hL
    have hlo : 1 - ε / 2 ≤
        (OMA.S_oeis_a244272.M n : ℝ) /
          (Real.exp Real.eulerMascheroniConstant / Real.log 2 * Real.log n) := by
      rw [le_div_iff₀ hpos]
      nlinarith [hlower]
    have hhi : (OMA.S_oeis_a244272.M n : ℝ) /
          (Real.exp Real.eulerMascheroniConstant / Real.log 2 * Real.log n) ≤ 1 + ε / 2 := by
      rw [div_le_iff₀ hpos]
      nlinarith [hupper]
    have habs : |(OMA.S_oeis_a244272.M n : ℝ) /
          (Real.exp Real.eulerMascheroniConstant / Real.log 2 * Real.log n) - 1| ≤ ε / 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [Real.dist_eq]
    linarith

end OMA.R_oeis_a244272_R2
