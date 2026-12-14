import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1
import Mathlib

/-!
Reduction of Erdos 114 step R1.H2.R1.H4.R2.H4.R1.H1.R1.H4.R1.H3 (the stationary route, every degree
`n ≥ 2`: Zhang `maximizer_circle_excess_on_chord` combined with `collinear_circle_mass`).

Notation: `b = (1 - 1/n)/2`, `U_n = 2π - 2π Γ(-1/n)/Γ(b)²` (`mobiusUniversalBound`), and for a
monic `q` of degree `n` with critical values on the unit circle
`E(q) = ∫_{|q| = 1} |(1/2) (q²/q')'|² dμH[1] - 2π ((n+1)/(2n))²` is the first source-coefficient
excess. A centered length maximizer `q` is considered, with `δ` half the diameter of its critical
values. The hypotheses are theorems of the Lean development `EHP` (arXiv:2611.12830).
- H1 (`collinear_line_deficit_of_diameter`): a line bound `L` for diameter 2 gives the bound
  `L (diam / 2)^(1/n)` for every diameter.
- H2 (`length_add_first_excess_diameter_le_of_line_bound`): under such a bound with `L ≥ 0`,
  `length(q) + E(q) + L δ^(1/n) ≤ U_n` for a centered monic `q` with unit critical values.
- H3 (`stationary_exterior_coefficient_energy`, `disk_exterior_coefficient_lower` and
  `unit_circle_diameter_disk_of_le_eight_fifths`): if every monic polynomial of degree `n` has
  length at most `B`, the first source-coefficient mean of `q` is zero and `length(q) ≤ 2π (1 + T)`,
  there is `y ≥ 0` (the norm of the degree-`n` exterior coefficient) with
  `2π (1 + 1/T) b² y² ≤ E(q)` and `b A - K δ ≤ y` whenever `0 ≤ A`, `A² + δ² ≤ 1`, `δ ≤ 4/5`,
  `K ≥ 0` and `B/(2π) - 1 ≤ K²`.
- H4 (`maximizer_first_moment_zero`): the first variation at a centered length maximizer
  vanishes: the mean of `(1/2) (q²/q')'` over the lemniscate is zero.
`main` obtains the line bound from H1, the length bound `U_n` for every monic polynomial from H2
applied to the maximizer `q` itself, the zero mean from H4, and `y` from H3; it sets
`E = E(q)/(1 + 1/T)`.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1

open Polynomial MeasureTheory Filter Metric Set
open scoped ENNReal

/-- Line normalization (Zhang `collinear_line_deficit_of_diameter`). -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ L : ℝ,
    (∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n-1) = 0 →
      Metric.diam (F.eval '' {z | F.derivative.IsRoot z}) = 2 →
      ∀ w u : ℂ, ‖u‖ = 1 →
        F.eval '' {z | F.derivative.IsRoot z} ⊆ Set.range (fun t : ℝ => w+u*(t:ℂ)) →
        L < limUnder atTop (fun R : ℝ => 2*(n:ℝ)*R -
          (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) ''
            Set.Icc (-(R^n)) (R^n)))).toReal)) →
    ∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n-1) = 0 →
      (∃ x y : ℂ, p.derivative.IsRoot x ∧ p.derivative.IsRoot y ∧ p.eval x ≠ p.eval y) →
      ∀ w u : ℂ, ‖u‖ = 1 →
        p.eval '' {z | p.derivative.IsRoot z} ⊆ Set.range (fun t : ℝ => w+u*(t:ℂ)) →
        L * (Metric.diam (p.eval '' {z | p.derivative.IsRoot z}) / 2) ^ (n:ℝ)⁻¹ ≤
          limUnder atTop (fun R : ℝ => 2*(n:ℝ)*R -
            (μH[1] (p.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) ''
              Set.Icc (-(R^n)) (R^n)))).toReal)

/-- Möbius boundary mass with the first excess and a line-deficit bound
(Zhang `length_add_first_excess_diameter_le_of_line_bound`). -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ L : ℝ, 0 ≤ L →
    (∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n-1) = 0 →
      (∃ x y : ℂ, p.derivative.IsRoot x ∧ p.derivative.IsRoot y ∧ p.eval x ≠ p.eval y) →
      ∀ w u : ℂ, ‖u‖ = 1 →
        p.eval '' {z | p.derivative.IsRoot z} ⊆ Set.range (fun t : ℝ => w+u*(t:ℂ)) →
        L * (Metric.diam (p.eval '' {z | p.derivative.IsRoot z}) / 2) ^ (n:ℝ)⁻¹ ≤
          limUnder atTop (fun R : ℝ => 2*(n:ℝ)*R -
            (μH[1] (p.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) ''
              Set.Icc (-(R^n)) (R^n)))).toReal)) →
    ∀ q : ℂ[X], q.Monic → q.natDegree = n → q.coeff (n-1) = 0 →
      (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ = 1) →
      Erdos114.lemniscateLength q +
          ENNReal.ofReal ((∫⁻ z in Erdos114.lemniscate q, ENNReal.ofReal
              (‖(C (1 / 2 : ℂ) * (q ^ 2 / q.derivative).derivative).eval z‖ ^ 2)
              ∂(μH[1] : Measure ℂ)).toReal - 2 * Real.pi * (((n : ℝ) + 1) / (2 * n)) ^ 2) +
          ENNReal.ofReal (L * (Metric.diam (q.eval '' {z | q.derivative.IsRoot z}) / 2) ^
            (n:ℝ)⁻¹) ≤
        ENNReal.ofReal (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) /
          Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2)

/-- Stationary exterior coefficient (Zhang `stationary_exterior_coefficient_energy`,
`disk_exterior_coefficient_lower`, `unit_circle_diameter_disk_of_le_eight_fifths`). -/
def H3 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ B T : ℝ, 0 < T →
    (∀ p : ℂ[X], p.Monic → p.natDegree = n → Erdos114.lemniscateLength p ≤ ENNReal.ofReal B) →
    ∀ q : ℂ[X], q.Monic → q.natDegree = n →
      (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ = 1) →
      (∫ z in Erdos114.lemniscate q, (C (1 / 2 : ℂ) * (q ^ 2 / q.derivative).derivative).eval z
        ∂(μH[1] : Measure ℂ)) = 0 →
      (Erdos114.lemniscateLength q).toReal ≤ 2 * Real.pi * (1 + T) →
      ∀ δ : ℝ, δ = Metric.diam (q.eval '' {z | q.derivative.IsRoot z}) / 2 → 0 < δ →
      ∃ y : ℝ, 0 ≤ y ∧
        2 * Real.pi * (1 + 1 / T) * ((1 - 1 / (n : ℝ)) / 2) ^ 2 * y ^ 2 ≤
          (∫⁻ z in Erdos114.lemniscate q, ENNReal.ofReal
              (‖(C (1 / 2 : ℂ) * (q ^ 2 / q.derivative).derivative).eval z‖ ^ 2)
              ∂(μH[1] : Measure ℂ)).toReal - 2 * Real.pi * (((n : ℝ) + 1) / (2 * n)) ^ 2 ∧
        ∀ A K : ℝ, 0 ≤ A → 0 ≤ K → A ^ 2 + δ ^ 2 ≤ 1 → δ ≤ 4 / 5 →
          B / (2 * Real.pi) - 1 ≤ K ^ 2 →
          (1 - 1 / (n : ℝ)) / 2 * A - K * δ ≤ y

/-- The first variation at a centered length maximizer vanishes (Zhang
`maximizer_first_moment_zero`, `maximizer_first_sqrt_moment_zero`). -/
def H4 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n-1) = 0 →
    (∀ r : ℂ[X], r.Monic → r.natDegree = n →
      Erdos114.lemniscateLength r ≤ Erdos114.lemniscateLength p) →
    (∫ z in Erdos114.lemniscate p, (C (1 / 2 : ℂ) * (p ^ 2 / p.derivative).derivative).eval z
      ∂(μH[1] : Measure ℂ)) = 0

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 n hn L T K hL hT hK hTK hUT hline q hq hd hc hmax hu δ hδ hδpos
  have hn2 : 2 ≤ n := hn
  have hl := h1 n hn2 L hline
  have hQmass := h2 n hn2 L hL hl q hq hd hc hu
  rw [← hδ] at hQmass
  set U : ℝ := 2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) /
    Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2 with hUdef
  set r : ℝ := Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2 with hr
  have h2pi : (0:ℝ) < 2 * Real.pi := by positivity
  have hUr : U = 2 * Real.pi * (1 - r) := by
    rw [hUdef, hr]; ring
  have hUB : ∀ p : ℂ[X], p.Monic → p.natDegree = n →
      Erdos114.lemniscateLength p ≤ ENNReal.ofReal U :=
    fun p hp hpd => (hmax p hp hpd).trans ((le_add_right (le_add_right le_rfl)).trans hQmass)
  have hUle : U ≤ 2 * Real.pi * (1 + T) := by
    rw [hUr]; nlinarith [hUT]
  have hLen : (Erdos114.lemniscateLength q).toReal ≤ 2 * Real.pi * (1 + T) := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    exact (hUB q hq hd).trans (ENNReal.ofReal_le_ofReal hUle)
  have hmean := h4 n hn2 q hq hd hc hmax
  have hKB : U / (2 * Real.pi) - 1 ≤ K ^ 2 := by
    have : U / (2 * Real.pi) - 1 = -r := by
      rw [hUr]; field_simp; ring
    rw [this]; exact le_trans hUT hTK
  obtain ⟨y, hy0, hyE, hdisk⟩ := h3 n hn2 U T hT hUB q hq hd hu hmean hLen δ hδ hδpos
  set Ex : ℝ := (∫⁻ z in Erdos114.lemniscate q, ENNReal.ofReal
      (‖(C (1 / 2 : ℂ) * (q ^ 2 / q.derivative).derivative).eval z‖ ^ 2)
      ∂(μH[1] : Measure ℂ)).toReal - 2 * Real.pi * (((n : ℝ) + 1) / (2 * n)) ^ 2 with hEx
  have hfac : 0 < 1 + 1 / T := by positivity
  have hb0 : 0 ≤ ((1 - 1 / (n : ℝ)) / 2) ^ 2 := sq_nonneg _
  refine ⟨Ex / (1 + 1 / T), ?_, ?_, ?_⟩
  · apply div_nonneg _ hfac.le
    refine le_trans ?_ hyE
    positivity
  · intro A hA hAδ hsm
    have hm : max 0 ((1 - (n : ℝ)⁻¹) / 2 * A - K * δ) ≤ y := by
      refine max_le hy0 ?_
      have := hdisk A K hA hK hAδ hsm hKB
      rwa [one_div] at this
    have hm0 : 0 ≤ max 0 ((1 - (n : ℝ)⁻¹) / 2 * A - K * δ) := le_max_left _ _
    have hsq : max 0 ((1 - (n : ℝ)⁻¹) / 2 * A - K * δ) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hm0 hm 2
    have hpi : (157 / 25 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.pi_gt_d2]
    rw [le_div_iff₀ hfac]
    have hb' : ((1 - (n : ℝ)⁻¹) / 2) ^ 2 = ((1 - 1 / (n : ℝ)) / 2) ^ 2 := by rw [one_div]
    calc (157 / 25 : ℝ) * ((1 - (n : ℝ)⁻¹) / 2) ^ 2 *
          max 0 ((1 - (n : ℝ)⁻¹) / 2 * A - K * δ) ^ 2 * (1 + 1 / T)
        ≤ (2 * Real.pi) * ((1 - (n : ℝ)⁻¹) / 2) ^ 2 * y ^ 2 * (1 + 1 / T) := by
          gcongr
      _ = 2 * Real.pi * (1 + 1 / T) * ((1 - 1 / (n : ℝ)) / 2) ^ 2 * y ^ 2 := by
          rw [hb']; ring
      _ ≤ Ex := hyE
  · have hE' : (1 + 1 / T) * (Ex / (1 + 1 / T)) = Ex := by field_simp
    rw [hE']
    exact hQmass

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1
