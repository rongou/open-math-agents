import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-! The ninth exterior coefficient equals one eighteenth of a sum of eight
critical values plus a cubic remainder in the lower coefficients. The energy
bound controls the lower coefficients, and a log majorant bounds the remainder. -/
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
open Polynomial Complex Metric Set Finset
open scoped InnerProductSpace

/-- First moment identity for the ninth exterior coefficient. -/
def H1 : Prop :=
  ∀ q : ℂ[X], q.Monic → q.natDegree = 9 → q.coeff (9-1) = 0 →
    ∀ g H : ℂ → ℂ, g 0 = 1 → AnalyticOnNhd ℂ g (Metric.ball 0 1) →
    (∀ t ∈ Metric.ball (0:ℂ) 1, ∑ k ∈ Finset.range (9+1),
      q.coeff k * t^(9-k) * (g t)^k = 1) →
    H 0 = 1 → AnalyticOnNhd ℂ H (Metric.ball 0 1) →
    (∀ t ∈ Metric.ball (0:ℂ) 1, H t ^ 2 = g t - t * deriv g t) →
    ∃ ζ : Fin 8 → ℂ, (∀ i, q.derivative.IsRoot (ζ i)) ∧
      iteratedDeriv 9 H 0 / ((Nat.factorial 9) : ℂ) =
        (∑ i, q.eval (ζ i))/18 +
        (let h : ℕ → ℂ := fun j => iteratedDeriv j H 0 / ((Nat.factorial j) : ℂ)
         (h 2)*(h 7) + (h 3)*(h 6) + (h 4)*(h 5) - (h 2)^2*(h 5) - 2*(h 2)*(h 3)*(h 4) -
           (h 3)^3/3 + (h 2)^3*(h 3))

/-- Energy bound for the exterior coefficients of order two to nine. -/
def H2 : Prop :=
  ∀ q : ℂ[X], q.Monic → q.natDegree = 9 →
    (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ ≤ 1) →
    ∀ g H : ℂ → ℂ, g 0 = 1 → AnalyticOnNhd ℂ g (Metric.ball 0 1) →
    (∀ t ∈ Metric.ball (0:ℂ) 1, ∑ k ∈ Finset.range (9+1),
      q.coeff k * t^(9-k) * (g t)^k = 1) →
    H 0 = 1 → deriv H 0 = 0 → AnalyticOnNhd ℂ H (Metric.ball 0 1) →
    (∀ t ∈ Metric.ball (0:ℂ) 1, H t ^ 2 = g t - t * deriv g t) →
    ∑ j ∈ Finset.range 8, ‖iteratedDeriv (j+2) H 0 / ((Nat.factorial (j+2)) : ℂ)‖^2 ≤
      (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (9 : ℝ))) /
        Real.Gamma ((1 - 1 / (9 : ℝ)) / 2) ^ 2)/(2*Real.pi)-1

/-- Numeric value of the universal energy for degree nine. -/
def H3 : Prop :=
  (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (9 : ℝ))) / Real.Gamma ((1 - 1 / (9 : ℝ)) / 2) ^ 2)/(2*Real.pi)-1 ≤ (2443/1000:ℝ)

/-- Cubic log majorant on the unit energy ball. -/
def H4 : Prop :=
  ∀ a b c d e f : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ e → 0 ≤ f →
    a^2+b^2+c^2+d^2+e^2+f^2 ≤ 1 →
    a*f + b*e + c*d + a^2*d + 2*a*b*c + b^3/3 + a^3*b ≤ 28/27

private lemma rem_norm (h : ℕ → ℂ) :
    ‖(h 2)*(h 7) + (h 3)*(h 6) + (h 4)*(h 5) - (h 2)^2*(h 5) - 2*(h 2)*(h 3)*(h 4) -
        (h 3)^3/3 + (h 2)^3*(h 3)‖ ≤
      ‖h 2‖*‖h 7‖ + ‖h 3‖*‖h 6‖ + ‖h 4‖*‖h 5‖ + ‖h 2‖^2*‖h 5‖ +
        2*‖h 2‖*‖h 3‖*‖h 4‖ + ‖h 3‖^3/3 + ‖h 2‖^3*‖h 3‖ := by
  have ha {x y : ℂ} {A : ℝ} (hx : ‖x‖≤A) : ‖x+y‖≤A+‖y‖ :=
    (norm_add_le _ _).trans (add_le_add hx le_rfl)
  have hs {x y : ℂ} {A : ℝ} (hx : ‖x‖≤A) : ‖x-y‖≤A+‖y‖ :=
    (norm_sub_le _ _).trans (add_le_add hx le_rfl)
  have hh : ‖(h 2)*(h 7) + (h 3)*(h 6) + (h 4)*(h 5) - (h 2)^2*(h 5) - 2*(h 2)*(h 3)*(h 4) -
        (h 3)^3/3 + (h 2)^3*(h 3)‖ ≤ ‖h 2*h 7‖+‖h 3*h 6‖+‖h 4*h 5‖+
      ‖(h 2)^2*h 5‖+‖2*h 2*h 3*h 4‖+‖(h 3)^3/3‖+‖(h 2)^3*h 3‖ :=
    ha (hs (hs (hs (ha (norm_add_le _ _)))))
  simpa [norm_mul,norm_pow,norm_div] using hh

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro k1 k2 k3 k4 q hq hd hc u hu hcv hproj g H hg0 hga hg' hH0 hH1 hHa hH
  have hg (t : ℂ) (ht : t ∈ Metric.ball (0:ℂ) 1) :
      ∑ k ∈ Finset.range (9+1), q.coeff k * t^(9-k) * (g t)^k = 1 := by
    have h := hg' t ht
    rw [Polynomial.eval_eq_sum_range' (by rw [Polynomial.natDegree_scaleRoots,hd]; omega : (q.scaleRoots t).natDegree < 9+1)] at h
    simpa only [Polynomial.coeff_scaleRoots,hd] using h
  let h (j : ℕ) : ℂ := iteratedDeriv j H 0 / ((Nat.factorial j) : ℂ)
  obtain ⟨ζ,hζ,ht⟩ := k1 q hq hd hc g H hg0 hga hg hH0 hHa hH
  change h 9 = (∑ i, q.eval (ζ i))/18 + ((h 2)*(h 7) + (h 3)*(h 6) + (h 4)*(h 5) -
    (h 2)^2*(h 5) - 2*(h 2)*(h 3)*(h 4) - (h 3)^3/3 + (h 2)^3*(h 3)) at ht
  have hinner (z : ℂ) : -‖z‖ ≤ ⟪z,u⟫_ℝ := by
    have hx := abs_real_inner_le_norm z u
    rw [hu,mul_one] at hx
    exact (abs_le.mp hx).1
  by_contra! hbad
  change ⟪h 9,u⟫_ℝ < -(292/243) at hbad
  have hlow : 292/243 < ‖h 9‖ := by linarith only [hbad,hinner (h 9)]
  have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤292/243) hlow.le 2
  have hb : ∑ j ∈ Finset.range 8, ‖h (j+2)‖^2 ≤ 2443/1000 :=
    (k2 q hq hd hcv g H hg0 hga hg hH0 hH1 hHa hH).trans k3
  norm_num only [sum_range_succ,sum_range_zero,Nat.reduceAdd,zero_add] at hb
  have henergy : ‖h 2‖^2+‖h 3‖^2+‖h 4‖^2+‖h 5‖^2+‖h 6‖^2+‖h 7‖^2 ≤ 1 := by
    linarith only [hb,hsq,sq_nonneg ‖h 8‖]
  have hr := (rem_norm h).trans (k4 _ _ _ _ _ _ (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) henergy)
  have hm := sum_le_sum (s:=Finset.univ) (fun i _ => hproj (ζ i) (hζ i))
  simp only [sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hm
  have ht' : h 9 = (1/18:ℝ) • (∑ i, q.eval (ζ i)) + ((h 2)*(h 7) + (h 3)*(h 6) + (h 4)*(h 5) -
      (h 2)^2*(h 5) - 2*(h 2)*(h 3)*(h 4) - (h 3)^3/3 + (h 2)^3*(h 3)) := by
    rw [ht,Complex.real_smul]; push_cast; ring
  rw [ht',inner_add_left,real_inner_smul_left,sum_inner] at hbad
  linarith only [hm,hr,hbad,hinner ((h 2)*(h 7) + (h 3)*(h 6) + (h 4)*(h 5) -
    (h 2)^2*(h 5) - 2*(h 2)*(h 3)*(h 4) - (h 3)^3/3 + (h 2)^3*(h 3))]

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
