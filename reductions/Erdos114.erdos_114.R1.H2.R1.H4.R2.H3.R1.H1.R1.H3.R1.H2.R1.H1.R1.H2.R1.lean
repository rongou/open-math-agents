import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
import Mathlib
open Polynomial MeasureTheory Filter Metric Set Complex Erdos114
open scoped ENNReal Topology BigOperators Real
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
  (∀ n : ℕ, 2 ≤ n → ∀ q : ℂ[X], q.Monic → q.natDegree = n → q.coeff (n-1) = 0 →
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
          2*Real.pi*(((n:ℝ)+1)/(2*n))^2) ∧
  (∀ n : ℕ, 5 ≤ n → n ≤ 7 →
  let W : ℝ := if n=5 then 318/1000 else if n=6 then 313/1000 else 308/1000
  let T : ℝ := if n=5 then 118311/100000 else if n=6 then 1496241/1000000 else 181079/100000
  let J : ℕ := if n=5 then 20 else if n=6 then 100 else 15
  (-Real.Gamma (-(1/(n:ℝ))) / Real.Gamma ((1-1/(n:ℝ))/2)^2 ≤ T) ∧
  W ≤ (∑ k ∈ Finset.range J, ((ascPochhammer ℝ (k+1)).eval (-((1-(n:ℝ)⁻¹)/2)) / ((k+1).factorial:ℝ))^2) + ((1-(n:ℝ)⁻¹)/2)^2/T)

def H3 : Prop :=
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
    2*Real.pi*((ascPochhammer ℝ 2).eval (-((1-(n:ℝ)⁻¹)/2)) / (2:ℝ))^2*‖iteratedDeriv n H 0/(n.factorial:ℂ)‖^2 +
    2*Real.pi*‖iteratedDeriv (2*n) (fun t : ℂ => ((Polynomial.C (1/2:ℂ)*P 2 0).scaleRoots t).eval (g t)*H t) 0/((2*n).factorial:ℂ)‖^2 ≤
      (∫⁻ z in Erdos114.lemniscate (F 0), ENNReal.ofReal
      (‖(Polynomial.C (1/2:ℂ) * P 2 0).eval z‖^2) ∂(μH[1] : Measure ℂ)).toReal -
      2*Real.pi*((ascPochhammer ℝ 2).eval (((n:ℝ)+1)/(2*n))/(2:ℝ))^2

def H4 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 7 →
  let E (q : ℂ[X]) (r : ℝ) (φ g : ℂ → ℂ) :=
    DifferentiableOn ℂ φ (ball 0 r) ∧ φ 0 = 1 ∧ (∀ u ∈ ball 0 r, u ≠ 0 → u^n*q.eval (φ u/u) = 1) ∧
    DifferentiableOn ℂ g (ball 0 r) ∧ g 0 = 1 ∧ (∀ u ∈ ball 0 r, g u^2 = φ u - u*deriv φ u)
  ∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n-1) = 0 →
    (∀ x, p.derivative.IsRoot x → ‖p.eval x‖ = 1) →
    ∀ (φ g : ℂ → ℂ) (F : ℂ → ℂ[X]) (φF gF : ℂ → ℂ → ℂ), E p 1 φ g → F 0 = p →
    (∀ β ∈ ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ (F β).coeff (n-1) = 0 ∧
      ∀ j, HasDerivAt (fun t => (F t).coeff j) (((F β)^2 % (F β).derivative).coeff j) β) →
    (∀ β ∈ ball (0:ℂ) (1/2), E (F β) (1/2) (φF β) (gF β)) →
    ∀ P : ℕ → ℂ → ℂ[X], (∀ t, P 0 t = 1) →
    (∀ k t, P (k+1) t =
      (∑ j ∈ Finset.range (n*k+1), monomial j (deriv (fun u => (P k u).coeff j) t)) +
      (((F t)^2 / (F t).derivative) * (P k t).derivative + Polynomial.C (1/2:ℂ) * (((F t)^2 / (F t).derivative)).derivative * P k t)) →
    let b : ℝ := (1-1/(n:ℝ))/2
    let h1 := iteratedDeriv n g 0 / (n.factorial:ℂ)
    let h2 := iteratedDeriv (2*n) g 0 / ((2*n).factorial:ℂ)
    let γ2 := ((b*(b+1)/2:ℝ):ℂ)*h2 - (b:ℂ)*deriv (fun β => iteratedDeriv n (gF β) 0 / (n.factorial:ℂ)) 0
    iteratedDeriv (2*n) (fun t : ℂ => ((Polynomial.C (1/2:ℂ)*P 2 0).scaleRoots t).eval (φ t)*g t) 0/((2*n).factorial:ℂ) = γ2

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 n hn5 hn7 W E p hp hd hc hu hm hupper φ g F φF gF hE hF0 hF hEF P hp0 hpS
  have hn : 2≤n := by omega
  let T : ℝ := if n=5 then 118311/100000 else if n=6 then 1496241/1000000 else 181079/100000
  let J : ℕ := if n=5 then 20 else if n=6 then 100 else 15
  have hT : 0<T := by dsimp [T]; split_ifs <;> norm_num
  have hJ : 2≤J := by dsimp [J]; split_ifs <;> decide
  obtain ⟨hGamma,hW⟩ := h2.2 n hn5 hn7
  change W ≤ (∑ k ∈ Finset.range J, ((ascPochhammer ℝ (k+1)).eval (-((1-(n:ℝ)⁻¹)/2)) / ((k+1).factorial:ℝ))^2) + ((1-(n:ℝ)⁻¹)/2)^2/T at hW
  have hUle : (2*π - 2*π*Real.Gamma (-(1/(n:ℝ)))/Real.Gamma ((1-1/(n:ℝ))/2)^2) ≤ 2*π*(1+T) := by
    have H := mul_le_mul_of_nonneg_left hGamma Real.two_pi_pos.le
    change (2*π)*(-Real.Gamma (-(1/(n:ℝ)))/Real.Gamma ((1-1/(n:ℝ))/2)^2) ≤ (2*π)*T at H
    linarith only [H,show 2*π - 2*π*Real.Gamma (-(1/(n:ℝ)))/Real.Gamma ((1-1/(n:ℝ))/2)^2 =
      2*π + (2*π)*(-Real.Gamma (-(1/(n:ℝ)))/Real.Gamma ((1-1/(n:ℝ))/2)^2) by ring,
      show 2*π*(1+T)=2*π+(2*π)*T by ring]
  have hlen : (lemniscateLength p).toReal ≤ 2*π*(1+T) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hupper.trans (ENNReal.ofReal_le_ofReal hUle))
  have hF' (t : ℂ) (ht : t ∈ ball 0 1) : (F t).Monic ∧ (F t).natDegree = n := ⟨(hF t ht).1,(hF t ht).2.1⟩
  have huF : ∀ z, (F 0).derivative.IsRoot z → ‖(F 0).eval z‖=1 := by rwa [hF0]
  have hId := h4 n hn5 hn7 p hp hd hc hu φ g F φF gF hE hF0 hF hEF P hp0 hpS
  obtain ⟨hφ,hφ0,hrel,hg,hg0,hsq⟩ := hE
  have hφa := hφ.analyticOnNhd isOpen_ball
  have hga := hg.analyticOnNhd isOpen_ball
  have hφp (t : ℂ) (ht : t ∈ ball 0 1) : (p.scaleRoots t).eval (φ t) = 1 := by
    by_cases ht0 : t=0
    · subst t; simp [scaleRoots_zero,hφ0,hp.leadingCoeff]
    · have he := hrel t ht ht0
      have he' := scaleRoots_eval_mul p (φ t/t) t
      rw [mul_div_cancel₀ _ ht0,hd] at he'
      exact he'.trans he
  have hφF : ∀ t ∈ ball (0:ℂ) 1, ((F 0).scaleRoots t).eval (φ t)=1 := by rwa [hF0]
  have he := h2.1 n hn p hp hd hc hu hm φ g hφ0 hφa hφp hg0 hga hsq T hT hlen
  have hp1 : P 1 0 = Polynomial.C (1/2:ℂ) * (p^2/p.derivative).derivative := by
    have hP0 : P 0 = fun _ => 1 := funext hp0
    have h := hpS 0 0
    rw [hP0,hF0] at h
    simpa using h
  let e : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal ((∫⁻ z in Erdos114.lemniscate (F 0), ENNReal.ofReal
      (‖(Polynomial.C (((k+1).factorial:ℂ)⁻¹) * P (k+1) 0).eval z‖^2) ∂(μH[1] : Measure ℂ)).toReal -
      2*Real.pi*((ascPochhammer ℝ (k+1)).eval (((n:ℝ)+1)/(2*n))/((k+1).factorial:ℝ))^2)
  let a : ℕ → ℝ := fun k => 2*Real.pi*((ascPochhammer ℝ (k+1)).eval (-((1-(n:ℝ)⁻¹)/2)) / ((k+1).factorial:ℝ))^2*‖iteratedDeriv n g 0/(n.factorial:ℂ)‖^2
  let b : ℝ := 2*Real.pi/T*((1-(n:ℝ)⁻¹)/2)^2*‖iteratedDeriv n g 0/(n.factorial:ℂ)‖^2
  let γ2 : ℂ := (((1-1/(n:ℝ))/2*(((1-1/(n:ℝ))/2)+1)/2:ℝ):ℂ)*(iteratedDeriv (2*n) g 0/((2*n).factorial:ℂ)) -
    (((1-1/(n:ℝ))/2:ℝ):ℂ)*deriv (fun β => iteratedDeriv n (gF β) 0/(n.factorial:ℂ)) 0
  let c : ℝ := 2*π*‖γ2‖^2
  have ha (k : ℕ) : 0 ≤ a k := by dsimp [a]; positivity
  have hb : 0≤b := by dsimp [b]; positivity
  have hcc : 0≤c := by dsimp [c]; positivity
  have hlower (k : ℕ) : ENNReal.ofReal (a k) ≤ e k :=
    ENNReal.ofReal_le_ofReal (h1 n hn F hF' huF P hp0 hpS φ g hφ0 hφa hφF hg0 hga hsq k)
  have hfirst : ENNReal.ofReal (a 0+b) ≤ e 0 := by
    apply ENNReal.ofReal_le_ofReal
    dsimp only [a,b,e]
    simp only [zero_add, Nat.factorial_one, Nat.cast_one, inv_one, div_one,
      ascPochhammer_succ_eval, ascPochhammer_zero, eval_one, mul_one, add_zero, C_1, one_mul, hp1,hF0]
    convert he using 1 <;> ring
  have hsecond : ENNReal.ofReal (a 1+c) ≤ e 1 := by
    apply ENNReal.ofReal_le_ofReal
    have hh := h3 n hn F hF' huF P hp0 hpS φ g hφ0 hφa hφF hg0 hga hsq
    change iteratedDeriv (2*n) (fun t : ℂ => ((Polynomial.C (1/2:ℂ)*P 2 0).scaleRoots t).eval (φ t)*g t) 0/((2*n).factorial:ℂ) = γ2 at hId
    rw [hId] at hh
    simpa only [a,e,c,Nat.reduceAdd,show (2:ℕ).factorial=2 by decide,Nat.cast_ofNat,one_div] using hh
  let s : Finset ℕ := Finset.range J
  have hsum : (∑ k ∈ s, ENNReal.ofReal (a k + (if k=0 then b else 0) + (if k=1 then c else 0))) ≤ ∑' k, e k := by
    refine (Finset.sum_le_sum ?_).trans (ENNReal.sum_le_tsum s)
    intro k hk
    by_cases h : k=0
    · subst k; simpa using hfirst
    by_cases h' : k=1
    · subst k; simpa using hsecond
    simpa only [if_neg h,if_neg h',add_zero] using hlower k
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => add_nonneg (add_nonneg (ha k) (by split_ifs <;> positivity)) (by split_ifs <;> positivity))] at hsum
  have h0s : 0∈s := Finset.mem_range.mpr (by omega)
  have h1s : 1∈s := Finset.mem_range.mpr (by omega)
  have hbs : (∑ k∈s, if k=0 then b else 0)=b := by simp [h0s]
  have hcs : (∑ k∈s, if k=1 then c else 0)=c := by simp [h1s]
  have hle : 2*π*(W*‖iteratedDeriv n g 0/(n.factorial:ℂ)‖^2 + ‖γ2‖^2) ≤
      ∑ k∈s, (a k + (if k=0 then b else 0) + (if k=1 then c else 0)) := by
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hbs,hcs]
    simp only [a,b,s, ← Finset.mul_sum, ← Finset.sum_mul]
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW Real.two_pi_pos.le) (sq_nonneg ‖iteratedDeriv n g 0/(n.factorial:ℂ)‖)
    dsimp only [c]
    calc
      _ = 2*π*W*‖iteratedDeriv n g 0/(n.factorial:ℂ)‖^2 + 2*π*‖γ2‖^2 := by ring
      _ ≤ 2*π*((∑ k ∈ Finset.range J, ((ascPochhammer ℝ (k+1)).eval (-((1-(n:ℝ)⁻¹)/2)) / ((k+1).factorial:ℝ))^2) + ((1-(n:ℝ)⁻¹)/2)^2/T)*‖iteratedDeriv n g 0/(n.factorial:ℂ)‖^2 + 2*π*‖γ2‖^2 := add_le_add hh le_rfl
      _ = _ := by ring
  exact (ENNReal.ofReal_le_ofReal hle).trans hsum
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
