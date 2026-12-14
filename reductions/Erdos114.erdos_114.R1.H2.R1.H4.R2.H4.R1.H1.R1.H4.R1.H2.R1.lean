import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1
open Polynomial MeasureTheory Filter Metric Set
open scoped ENNReal Topology
def H1 : Prop :=
  (∀ n : ℕ, 2 ≤ n → ∀ q : ℂ[X], q.Monic → q.natDegree = n →
    (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ = 1) →
    ∃ g H : ℂ → ℂ, g 0 = 1 ∧ AnalyticOnNhd ℂ g (ball (0:ℂ) 1) ∧
    (∀ t ∈ ball (0:ℂ) 1, (q.scaleRoots t).eval (g t) = 1) ∧
    H 0 = 1 ∧ AnalyticOnNhd ℂ H (ball (0:ℂ) 1) ∧
    (∀ t ∈ ball (0:ℂ) 1, H t ^ 2 = g t - t * deriv g t)) ∧
  (∀ n : ℕ, 2 ≤ n → ∀ q : ℂ[X], q.Monic → q.natDegree = n →
    (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ = 1) →
    ∀ δ : ℝ, δ = Metric.diam (q.eval '' {z | q.derivative.IsRoot z}) / 2 →
    δ ≤ 4/5 →
    ∃ c : ℂ, ‖c‖^2 + δ^2 = 1 ∧ ∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z-c‖ ≤ δ)

def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n ≤ 10 →
    (∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n-1) = 0 →
      Metric.diam (F.eval '' {z | F.derivative.IsRoot z}) = 2 →
      ∀ w u : ℂ, ‖u‖ = 1 →
        F.eval '' {z | F.derivative.IsRoot z} ⊆ Set.range (fun t : ℝ => w+u*(t:ℂ)) →
        (if n = 8 then (77/100:ℝ) else if n = 9 then 41/50 else 841/1000) <
        limUnder atTop (fun R : ℝ => 2*(n:ℝ)*R -
          (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) '' Set.Icc (-(R^n)) (R^n)))).toReal)) →
    ∀ q : ℂ[X], q.Monic → q.natDegree = n → q.coeff (n-1) = 0 →
    (∀ r : ℂ[X], r.Monic → r.natDegree = n → Erdos114.lemniscateLength r ≤ Erdos114.lemniscateLength q) →
    (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ = 1) →
    ∀ δ : ℝ, δ = Metric.diam (q.eval '' {z | q.derivative.IsRoot z}) / 2 → 0 < δ →
    ∀ g H : ℂ → ℂ, g 0 = 1 → AnalyticOnNhd ℂ g (ball (0:ℂ) 1) →
    (∀ t ∈ ball (0:ℂ) 1, (q.scaleRoots t).eval (g t) = 1) →
    H 0 = 1 → AnalyticOnNhd ℂ H (ball (0:ℂ) 1) →
    (∀ t ∈ ball (0:ℂ) 1, H t ^ 2 = g t - t * deriv g t) →
    -(Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2) ≤ (if n = 8 then (21263/10000:ℝ) else if n = 9 then 2443/1000 else 2759/1000) →
    Erdos114.lemniscateLength q + ENNReal.ofReal ((if n = 8 then (1589/1000:ℝ) else if n = 9 then 61/40 else 729/500) * (2*Real.pi*((1-(n:ℝ)⁻¹)/2)^2*‖iteratedDeriv n H 0/(n.factorial:ℂ)‖^2)) +
      ENNReal.ofReal ((if n = 8 then (77/100:ℝ) else if n = 9 then 41/50 else 841/1000) * δ ^ (n:ℝ)⁻¹ * (if n = 8 then 1 + ((n:ℝ)⁻¹) ^ 2 * (1 - δ ^ 2) else 1)) ≤ ENNReal.ofReal (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2)

def H3 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n ≤ 10 → ∀ q : ℂ[X], q.Monic → q.natDegree = n → q.coeff (n-1) = 0 →
    (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ = 1) →
    ∀ (c : ℂ) (δ : ℝ), 0 < δ → δ ≤ 4/5 → ‖c‖^2 + δ^2 = 1 →
    (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z-c‖ ≤ δ) →
    ∀ g H : ℂ → ℂ, g 0 = 1 → AnalyticOnNhd ℂ g (ball (0:ℂ) 1) →
    (∀ t ∈ ball (0:ℂ) 1, (q.scaleRoots t).eval (g t) = 1) →
    H 0 = 1 → AnalyticOnNhd ℂ H (ball (0:ℂ) 1) →
    (∀ t ∈ ball (0:ℂ) 1, H t ^ 2 = g t - t * deriv g t) →
    ∀ B : ℝ, (∀ r : ℂ[X], r.Monic → r.natDegree = n → Erdos114.lemniscateLength r ≤ ENNReal.ofReal B) →
    (n = 10 → B/(2*Real.pi)-1 ≤ (if n = 8 then (53/100:ℝ) else if n = 9 then 28/25 else 166102379/100000000)^2) →
    ((1-(n:ℝ)⁻¹)/2)*‖c‖-(if n = 8 then (53/100:ℝ) else if n = 9 then 28/25 else 166102379/100000000)*δ ≤ ‖iteratedDeriv n H 0/(n.factorial:ℂ)‖

def H4 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n ≤ 10 →
    -(Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2) ≤ (if n = 8 then (21263/10000:ℝ) else if n = 9 then 2443/1000 else 2759/1000)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1.H2 := by
  intro h1 h2 hch h6 n hn h10 hline q hq hd hc hm hu δ hδ hpos
  obtain ⟨ha,h7⟩ := h1
  obtain ⟨g,H,hg0,hga,hg,hH0,hHa,hH⟩ := ha n (by omega) q hq hd hu
  have he := h6 n hn h10
  have hmass := h2 n hn h10 hline q hq hd hc hm hu δ hδ hpos g H hg0 hga hg hH0 hHa hH he
  have hb : 0 ≤ ((1-(n:ℝ)⁻¹)/2) := by
    have hx : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    linarith [inv_le_one_of_one_le₀ hx]
  refine ⟨(2*Real.pi*((1-(n:ℝ)⁻¹)/2)^2*‖iteratedDeriv n H 0/(n.factorial:ℂ)‖^2), by positivity, ?_, hmass⟩
  intro C hC hCδ hs
  obtain ⟨c,hcsq,hball⟩ := h7 n (by omega) q hq hd hu δ hδ hs
  have hcc : C ≤ ‖c‖ := (sq_le_sq₀ hC (norm_nonneg _)).mp (by linarith only [hCδ,hcsq])
  have hchord : ((1-(n:ℝ)⁻¹)/2)*‖c‖-(if n = 8 then (53/100:ℝ) else if n = 9 then 28/25 else 166102379/100000000)*δ ≤ ‖iteratedDeriv n H 0/(n.factorial:ℂ)‖ := by
    have hU : ∀ r : ℂ[X], r.Monic → r.natDegree = n → Erdos114.lemniscateLength r ≤ ENNReal.ofReal (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2) :=
      fun r hr hdr => (hm r hr hdr).trans ((le_add_right (le_add_right le_rfl)).trans hmass)
    have henergy : n = 10 → (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2)/(2*Real.pi)-1 ≤ ((if n = 8 then (53/100:ℝ) else if n = 9 then 28/25 else 166102379/100000000))^2 := by
      intro hn10
      rw [show (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2)/(2*Real.pi)-1 =
        -(Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2) by field_simp; ring]
      rw [hn10] at he ⊢
      exact he.trans (by norm_num)
    exact hch n hn h10 q hq hd hc hu c δ hpos hs hcsq hball g H hg0 hga hg hH0 hHa hH _ hU henergy
  have hy : max 0 (((1-(n:ℝ)⁻¹)/2)*C-(if n = 8 then (53/100:ℝ) else if n = 9 then 28/25 else 166102379/100000000)*δ) ≤ ‖iteratedDeriv n H 0/(n.factorial:ℂ)‖ :=
    max_le (norm_nonneg _) ((sub_le_sub_right (mul_le_mul_of_nonneg_left hcc hb) _).trans hchord)
  have hpi : (157/25:ℝ) ≤ 2*Real.pi := by linarith only [Real.pi_gt_d2]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hpi (sq_nonneg _))
    (pow_le_pow_left₀ (le_max_left _ _) hy 2) (sq_nonneg _) (by positivity)
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1
