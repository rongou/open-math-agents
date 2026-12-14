import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1
import Mathlib
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1
open Polynomial MeasureTheory Filter Metric Set
open scoped ENNReal Topology BigOperators
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ F : ℂ → ℂ[X],
    (∀ t ∈ ball (0:ℂ) 1, (F t).Monic ∧ (F t).natDegree = n) →
    (∀ z, (F 0).derivative.IsRoot z → ‖(F 0).eval z‖ = 1) →
    ∀ P : ℕ → ℂ → ℂ[X], (∀ t, P 0 t = 1) →
    (∀ k t, P (k+1) t =
      (∑ j ∈ Finset.range (n*k+1), monomial j (deriv (fun u => (P k u).coeff j) t)) +
      (((F t)^2 / (F t).derivative) * (P k t).derivative + Polynomial.C (1/2:ℂ) * (((F t)^2 / (F t).derivative)).derivative * P k t)) →
    ∀ g H : ℂ → ℂ, g 0 = 1 → AnalyticOnNhd ℂ g (ball (0:ℂ) 1) →
    (∀ t ∈ ball (0:ℂ) 1, ((F 0).scaleRoots t).eval (g t) = 1) →
    H 0 = 1 → AnalyticOnNhd ℂ H (ball (0:ℂ) 1) →
    (∀ t ∈ ball (0:ℂ) 1, H t ^ 2 = g t - t * deriv g t) →
    ∀ k : ℕ, 2*Real.pi*((ascPochhammer ℝ (k+1)).eval (-((1-(n:ℝ)⁻¹)/2)) / ((k+1).factorial:ℝ))^2*‖iteratedDeriv n H 0/(n.factorial:ℂ)‖^2 ≤
      (∫⁻ z in Erdos114.lemniscate (F 0), ENNReal.ofReal
      (‖(Polynomial.C (((k+1).factorial:ℂ)⁻¹) * P (k+1) 0).eval z‖^2) ∂(μH[1] : Measure ℂ)).toReal -
      2*Real.pi*((ascPochhammer ℝ (k+1)).eval (((n:ℝ)+1)/(2*n))/((k+1).factorial:ℝ))^2

def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ q : ℂ[X], q.Monic → q.natDegree = n → q.coeff (n-1) = 0 →
    (∀ z, q.derivative.IsRoot z → ‖q.eval z‖ = 1) →
    (∀ r : ℂ[X], r.Monic → r.natDegree = n → Erdos114.lemniscateLength r ≤ Erdos114.lemniscateLength q) →
    ∀ g H : ℂ → ℂ, g 0 = 1 → AnalyticOnNhd ℂ g (ball (0:ℂ) 1) →
    (∀ t ∈ ball (0:ℂ) 1, (q.scaleRoots t).eval (g t) = 1) →
    H 0 = 1 → AnalyticOnNhd ℂ H (ball (0:ℂ) 1) →
    (∀ t ∈ ball (0:ℂ) 1, H t ^ 2 = g t - t * deriv g t) →
    ∀ T : ℝ, 0 < T → (Erdos114.lemniscateLength q).toReal ≤ 2*Real.pi*(1+T) →
    2*Real.pi*(1+1/T)*((1-(n:ℝ)⁻¹)/2)^2*‖iteratedDeriv n H 0/(n.factorial:ℂ)‖^2 ≤
        (∫⁻ z in Erdos114.lemniscate q, ENNReal.ofReal
          (‖(Polynomial.C (1/2:ℂ) * (q^2 / q.derivative).derivative).eval z‖^2) ∂(μH[1] : Measure ℂ)).toReal -
          2*Real.pi*(((n:ℝ)+1)/(2*n))^2

def H3 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n ≤ 10 →
    (if n = 8 then (1589/1000:ℝ) else if n = 9 then 61/40 else 729/500)*((1-(n:ℝ)⁻¹)/2)^2 ≤
      (∑ k ∈ Finset.range (if n = 10 then 3 else 8), ((ascPochhammer ℝ (k+1)).eval (-((1-(n:ℝ)⁻¹)/2)) / ((k+1).factorial:ℝ))^2) + ((1-(n:ℝ)⁻¹)/2)^2/(if n = 8 then (21263/10000:ℝ) else if n = 9 then 2443/1000 else 2759/1000)

theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 n hn h10 F hF hu hm P hp0 hpS g H hg0 hga hg hH0 hHa hH hlen
  have hT : 0 < (if n = 8 then (21263/10000:ℝ) else if n = 9 then 2443/1000 else 2759/1000) := by split_ifs <;> norm_num
  have hF' (t : ℂ) (ht : t ∈ ball 0 1) : (F t).Monic ∧ (F t).natDegree = n := ⟨(hF t ht).1,(hF t ht).2.1⟩
  have h0 : (0:ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have he := h2 n (by omega) (F 0) (hF 0 h0).1 (hF 0 h0).2.1 (hF 0 h0).2.2 hu hm g H hg0 hga hg hH0 hHa hH _ hT hlen
  have hp1 : P 1 0 = Polynomial.C (1/2:ℂ) * ((F 0)^2/(F 0).derivative).derivative := by
    have hP0 : P 0 = fun _ => 1 := funext hp0
    have h := hpS 0 0
    rw [hP0] at h
    simpa using h
  let e : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal ((∫⁻ z in Erdos114.lemniscate (F 0), ENNReal.ofReal
      (‖(Polynomial.C (((k+1).factorial:ℂ)⁻¹) * P (k+1) 0).eval z‖^2) ∂(μH[1] : Measure ℂ)).toReal -
      2*Real.pi*((ascPochhammer ℝ (k+1)).eval (((n:ℝ)+1)/(2*n))/((k+1).factorial:ℝ))^2)
  let a : ℕ → ℝ := fun k => 2*Real.pi*((ascPochhammer ℝ (k+1)).eval (-((1-(n:ℝ)⁻¹)/2)) / ((k+1).factorial:ℝ))^2*‖iteratedDeriv n H 0/(n.factorial:ℂ)‖^2
  let b : ℝ := 2*Real.pi/(if n = 8 then (21263/10000:ℝ) else if n = 9 then 2443/1000 else 2759/1000)*((1-(n:ℝ)⁻¹)/2)^2*‖iteratedDeriv n H 0/(n.factorial:ℂ)‖^2
  have ha (k : ℕ) : 0 ≤ a k := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hlower (k : ℕ) : ENNReal.ofReal (a k) ≤ e k :=
    ENNReal.ofReal_le_ofReal (h1 n (by omega) F hF' hu P hp0 hpS g H hg0 hga hg hH0 hHa hH k)
  have hfirst : ENNReal.ofReal (a 0+b) ≤ e 0 := by
    apply ENNReal.ofReal_le_ofReal
    dsimp only [a,b]
    simp only [zero_add, Nat.factorial_one, Nat.cast_one, inv_one, div_one,
      ascPochhammer_succ_eval, ascPochhammer_zero, eval_one, mul_one, add_zero, C_1, one_mul, hp1]
    convert he using 1 <;> ring
  have hJ : 0 < (if n = 10 then 3 else 8) := by split_ifs <;> decide
  let s : Finset ℕ := Finset.range (if n = 10 then 3 else 8)
  have hsum : (∑ k ∈ s, ENNReal.ofReal (a k + if k = 0 then b else 0)) ≤ ∑' k, e k := by
    refine (Finset.sum_le_sum ?_).trans (ENNReal.sum_le_tsum s)
    intro k hk
    by_cases h : k = 0
    · subst k; simpa using hfirst
    · simpa only [if_neg h, add_zero] using hlower k
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => add_nonneg (ha k) (by split_ifs <;> positivity))] at hsum
  have hw := h3 n hn h10
  have hle : (if n = 8 then (1589/1000:ℝ) else if n = 9 then 61/40 else 729/500)*(2*Real.pi*((1-(n:ℝ)⁻¹)/2)^2*‖iteratedDeriv n H 0/(n.factorial:ℂ)‖^2) ≤ ∑ k ∈ s, (a k + if k=0 then b else 0) := by
    rw [Finset.sum_add_distrib]
    have h0s : 0 ∈ s := Finset.mem_range.mpr hJ
    have hbs : (∑ k ∈ s, if k=0 then b else 0) = b := by simp [h0s]
    rw [hbs]
    simp only [a,b,s, ← Finset.mul_sum, ← Finset.sum_mul]
    calc
      _ = 2*Real.pi*((if n = 8 then (1589/1000:ℝ) else if n = 9 then 61/40 else 729/500)*((1-(n:ℝ)⁻¹)/2)^2)*‖iteratedDeriv n H 0/(n.factorial:ℂ)‖^2 := by ring
      _ ≤ 2*Real.pi*((∑ k ∈ Finset.range (if n = 10 then 3 else 8), ((ascPochhammer ℝ (k+1)).eval (-((1-(n:ℝ)⁻¹)/2)) / ((k+1).factorial:ℝ))^2)+((1-(n:ℝ)⁻¹)/2)^2/(if n = 8 then (21263/10000:ℝ) else if n = 9 then 2443/1000 else 2759/1000))*‖iteratedDeriv n H 0/(n.factorial:ℂ)‖^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw Real.two_pi_pos.le) (sq_nonneg _)
      _ = _ := by ring
  exact (ENNReal.ofReal_le_ofReal hle).trans hsum
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1
