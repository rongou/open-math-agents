import OMAReductions.R_ERH_extended_riemann_hypothesis_R3
import Mathlib

/-!
# Jensen Circle-Average Bound for Completed Dedekind Zeta via Entireness and Zero-Free Disks

Reduces `ERH.extended_riemann_hypothesis.R3.H2` (showing that for every `a < b : ℚ` and
`ε > 0`, there exists `q ∈ (a, b)` with
`circleAverage (log ‖F ·‖) (1 + I * q) (1 / 2) < log ‖F (1 + I * q)‖ + ε`, where `F` is the
Taylor series of the completed Dedekind zeta function `G` centered at `s = 2`) to two canonical
analytic properties:

- `H1` (Entireness of the Taylor continuation `F`): `Differentiable ℂ F` on `ℂ`.
- `H2` (Existence of a zero-free closed disk of radius `1 / 2` in every rational height window):
  for every `a < b : ℚ`, there exists `q ∈ (a, b)` such that `F z ≠ 0` on
  `Metric.closedBall (1 + Complex.I * (q : ℝ)) (1 / 2)`.

In `main`, on such a zero-free closed disk, `MeromorphicOn.divisor F (closedBall c (1 / 2)) = 0`
identically (since `F` is analytic and non-vanishing on `closedBall c (1 / 2)`), so Mathlib's
Jensen formula `AnalyticOnNhd.circleAverage_log_norm` gives
`circleAverage (log ‖F ·‖) c (1 / 2) = log ‖F c‖ < log ‖F c‖ + ε`.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R3

open Complex Metric NumberField NumberField.InfinitePlace

/-- Entireness of the Taylor series `F` of the completed Dedekind zeta function `G`
centered at `s = 2`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    let G : ℂ → ℂ := fun s => s * (s - 1) * (Complex.exp (s * (Real.log (discr K).natAbs / 2 : ℝ)) *
      Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K) * dedekindZeta K s
    let F : ℂ → ℂ := fun z => ∑' n : ℕ, (n.factorial : ℂ)⁻¹ * iteratedDeriv n G 2 * (z - 2) ^ n
    Differentiable ℂ F

/-- Existence of a zero-free closed disk of radius `1 / 2` centered on `Re s = 1` in every
rational height window `(a, b)`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    let G : ℂ → ℂ := fun s => s * (s - 1) * (Complex.exp (s * (Real.log (discr K).natAbs / 2 : ℝ)) *
      Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K) * dedekindZeta K s
    let F : ℂ → ℂ := fun z => ∑' n : ℕ, (n.factorial : ℂ)⁻¹ * iteratedDeriv n G 2 * (z - 2) ^ n
    ∀ a b : ℚ, a < b →
      ∃ q : ℚ, a < q ∧ q < b ∧
        ∀ z ∈ closedBall (1 + I * (q : ℝ)) (1 / 2 : ℝ), F z ≠ 0

theorem main :
    H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R3.H2 := by
  intro h1 h2 K _ _ G F a b hab ε hε
  have hF_diff : Differentiable ℂ F := h1 K
  obtain ⟨q, haq, hqb, hnz⟩ := h2 K a b hab
  set c : ℂ := 1 + I * (q : ℝ)
  have hc_mem : c ∈ closedBall c (1 / 2 : ℝ) := mem_closedBall_self (by norm_num)
  have hFc_ne : F c ≠ 0 := hnz c hc_mem
  have hF_an : AnalyticOnNhd ℂ F (closedBall c |(1 / 2 : ℝ)|) := fun z _ => hF_diff.analyticAt z
  have hjensen := hF_an.circleAverage_log_norm (by norm_num : (1 / 2 : ℝ) ≠ 0) hFc_ne
  have hdiv_zero : ∀ u : ℂ, MeromorphicOn.divisor F (closedBall c |(1 / 2 : ℝ)|) u = 0 := by
    intro u
    rw [MeromorphicOn.divisor_def]
    by_cases hu : u ∈ closedBall c |(1 / 2 : ℝ)|
    · rw [if_pos ⟨hF_an.meromorphicOn, hu⟩]
      have hu' : u ∈ closedBall c (1 / 2 : ℝ) := by
        simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using hu
      have hFu_ne : F u ≠ 0 := hnz u hu'
      have hord0 : analyticOrderAt F u = 0 :=
        (hF_diff.analyticAt u).analyticOrderAt_eq_zero.mpr hFu_ne
      have hm0 : meromorphicOrderAt F u = 0 := by
        rw [(hF_diff.analyticAt u).meromorphicOrderAt_eq, hord0]
        rfl
      simp [hm0]
    · rw [if_neg (fun h => hu h.2)]
  have hsum0 :
      (∑ᶠ u : ℂ, (MeromorphicOn.divisor F (closedBall c |(1 / 2 : ℝ)|) u : ℝ) *
        Real.log ((1 / 2 : ℝ) * ‖c - u‖⁻¹)) = 0 := by
    have hfun : (fun u : ℂ => (MeromorphicOn.divisor F (closedBall c |(1 / 2 : ℝ)|) u : ℝ) *
        Real.log ((1 / 2 : ℝ) * ‖c - u‖⁻¹)) = fun _ => 0 := by
      ext u
      simp [hdiv_zero u]
    rw [hfun]
    exact finsum_zero
  rw [hsum0, zero_add] at hjensen
  refine ⟨q, haq, hqb, ?_⟩
  change Real.circleAverage (fun z => Real.log ‖F z‖) c (1 / 2) < Real.log ‖F c‖ + ε
  rw [hjensen]
  linarith

end OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R3
