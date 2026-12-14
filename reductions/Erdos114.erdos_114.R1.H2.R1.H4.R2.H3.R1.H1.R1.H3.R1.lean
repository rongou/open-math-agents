import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1
import Mathlib

/-!
Reduction of Erdős Problem 114 step `H4.R2.H3.R1.H1.R1.H3`
(universal length bound + stationary two-coefficient circle-to-line mass bound for `5 ≤ n ≤ 7`).

Splits `H1.R1.H3` into four independent obligations:
* `H1`: Universal length bound `lemniscateLength Q ≤ ENNReal.ofReal U_n` for all monic degree-`n`
  polynomials `Q` (`5 ≤ n ≤ 7`).
* `H2`: Stationary two-coefficient circle-to-line mass balance (`prop:new-mass` +
  `lem:stationary-coefficients`) for centered global maximizers `p`.
* `H3`: Circular-arc exterior coefficient lower bounds on `‖h_n(p)‖` and `‖γ_2(p)‖` for
  `0 < δ ≤ 173/200` (`lem:arc-capacity` + `lem:affine-second-coefficient` + Cauchy bound).
* `H4`: Antipodal circle mean lower bound for `5 ≤ n ≤ 7` (`AntipodalCircleMass`).
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1

open Polynomial MeasureTheory Set Complex Metric Erdos114
open scoped ENNReal Real

/-- Universal length bound `lemniscateLength Q ≤ ENNReal.ofReal U_n` for `5 ≤ n ≤ 7`. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 7 → ∀ Q : ℂ[X], Q.Monic → Q.natDegree = n →
    lemniscateLength Q ≤ ENNReal.ofReal
      (2*π - 2*π*Real.Gamma (-(1/(n:ℝ)))/Real.Gamma ((1-1/(n:ℝ))/2)^2)

/-- Stationary two-coefficient circle-to-line mass balance for centered global maximizers. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 7 →
  let ofR := ENNReal.ofReal
  let L : ℝ := if n=5 then 9/10 else if n=6 then 73/100 else 367/500
  let W : ℝ := if n=5 then 318/1000 else if n=6 then 313/1000 else 308/1000
  let E (q : ℂ[X]) (r : ℝ) (φ g : ℂ → ℂ) :=
    DifferentiableOn ℂ φ (ball 0 r) ∧ φ 0 = 1 ∧ (∀ u ∈ ball 0 r, u ≠ 0 → u^n*q.eval (φ u/u) = 1) ∧
    DifferentiableOn ℂ g (ball 0 r) ∧ g 0 = 1 ∧ (∀ u ∈ ball 0 r, g u^2 = φ u - u*deriv φ u)
  (∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n-1) = 0 →
    (∀ x, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) →
    (∃ x, F.derivative.IsRoot x ∧ F.eval x = 1) → (∃ y, F.derivative.IsRoot y ∧ F.eval y = -1) →
    L < (1/2:ℝ)*∫ θ in Ioo (0:ℝ) π, ∫ h : ℝ, ((n:ℝ) -
      (({x:ℝ | (F.eval (exp ((θ:ℂ)*I)*((x:ℂ)+(h:ℂ)*I))).im = 0}).ncard:ℝ))) →
  ∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n-1) = 0 →
    (∀ x, p.derivative.IsRoot x → ‖p.eval x‖ = 1) →
    (∀ q : ℂ[X], q.Monic → q.natDegree = n → lemniscateLength q ≤ lemniscateLength p) →
    ∀ δ > (0:ℝ), ∀ x₀ y₀, p.derivative.IsRoot x₀ → p.derivative.IsRoot y₀ →
    ‖p.eval x₀ - p.eval y₀‖ = 2*δ → lemniscateLength p ≠ ⊤ ∧
    ∃ (φ g : ℂ → ℂ) (F : ℂ → ℂ[X]) (φF gF : ℂ → ℂ → ℂ), E p 1 φ g ∧ F 0 = p ∧
      (∀ β ∈ ball (0:ℂ) (1/2), (F β).Monic ∧ (F β).natDegree = n ∧ (F β).coeff (n-1) = 0 ∧
        (∀ j, HasDerivAt (fun u => (F u).coeff j) (((F β)^2 % (F β).derivative).coeff j) β) ∧
        E (F β) (1/2) (φF β) (gF β)) ∧
      let b : ℝ := (1-1/(n:ℝ))/2
      let h1 := iteratedDeriv n g 0 / (n.factorial:ℂ); let h2 := iteratedDeriv (2*n) g 0 / ((2*n).factorial:ℂ)
      let γ2 := ((b*(b+1)/2:ℝ):ℂ)*h2 - (b:ℂ)*deriv (fun β => iteratedDeriv n (gF β) 0 / (n.factorial:ℂ)) 0
      ofR ((lemniscateLength p).toReal + 2*π*(W*‖h1‖^2 + ‖γ2‖^2)) +
        ofR (δ^(1/(n:ℝ)))*(ofR L*((ofR (2*π))⁻¹*∫⁻ t in Ioo (0:ℝ) (2*π),
          ofR ((‖1-exp ((t:ℂ)*I)*p.eval x₀‖*‖1-exp ((t:ℂ)*I)*p.eval y₀‖)^(-(1/(n:ℝ)))))) ≤
        ofR (2*π - 2*π*Real.Gamma (-(1/(n:ℝ)))/Real.Gamma b^2)

/-- Circular-arc exterior coefficient lower bounds on `‖h_n(p)‖` and `‖γ_2(p)‖` for `0 < δ ≤ 173/200`. -/
def H3 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 7 →
  let E (q : ℂ[X]) (r : ℝ) (φ g : ℂ → ℂ) :=
    DifferentiableOn ℂ φ (ball 0 r) ∧ φ 0 = 1 ∧ (∀ u ∈ ball 0 r, u ≠ 0 → u^n*q.eval (φ u/u) = 1) ∧
    DifferentiableOn ℂ g (ball 0 r) ∧ g 0 = 1 ∧ (∀ u ∈ ball 0 r, g u^2 = φ u - u*deriv φ u)
  (∀ Q : ℂ[X], Q.Monic → Q.natDegree = n → lemniscateLength Q ≤ ENNReal.ofReal
    (2*π - 2*π*Real.Gamma (-(1/(n:ℝ)))/Real.Gamma ((1-1/(n:ℝ))/2)^2)) →
  ∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n-1) = 0 →
    (∀ x, p.derivative.IsRoot x → ‖p.eval x‖ = 1) → ∀ δ > (0:ℝ), δ ≤ 173/200 →
    (∃ x y, p.derivative.IsRoot x ∧ p.derivative.IsRoot y ∧ ‖p.eval x - p.eval y‖ = 2*δ) →
    (∀ x y, p.derivative.IsRoot x → p.derivative.IsRoot y → ‖p.eval x - p.eval y‖ ≤ 2*δ) →
    ∀ (φ g : ℂ → ℂ) (F : ℂ → ℂ[X]) (φF gF : ℂ → ℂ → ℂ), E p 1 φ g → F 0 = p →
      (∀ β ∈ ball (0:ℂ) (1/2), (F β).Monic ∧ (F β).natDegree = n ∧ (F β).coeff (n-1) = 0 ∧
        (∀ j, HasDerivAt (fun u => (F u).coeff j) (((F β)^2 % (F β).derivative).coeff j) β) ∧
        E (F β) (1/2) (φF β) (gF β)) →
      let b : ℝ := (1-1/(n:ℝ))/2
      let κ : ℝ := if n=5 then 9/50 else if n=6 then 27/100 else 9/25
      let H : ℝ := if n=5 then 1088/1000 else if n=6 then 1224/1000 else 1346/1000
      let c := Real.sqrt (1-δ^2); let gr := 1/Real.sqrt (2*(1+c))
      let h1 := iteratedDeriv n g 0 / (n.factorial:ℂ); let h2 := iteratedDeriv (2*n) g 0 / ((2*n).factorial:ℂ)
      let γ2 := ((b*(b+1)/2:ℝ):ℂ)*h2 - (b:ℂ)*deriv (fun β => iteratedDeriv n (gF β) 0 / (n.factorial:ℂ)) 0
      max 0 (b*c - κ*gr*δ) ≤ ‖h1‖ ∧
      max 0 (-(b^2*(b-1)*(b+3)/4)*(c^2 - 2*κ*gr*δ*c/b) - δ^2*(b*((n-1:ℝ)/(2*n)+8*κ/3) + b*(b+1)/2*H)) ≤ ‖γ2‖

/-- Antipodal circle mean lower bound for `5 ≤ n ≤ 7`. -/
def H4 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 7 → ∀ v₁ v₂ : ℂ, ‖v₁‖ = 1 → ‖v₂‖ = 1 →
    ENNReal.ofReal (if n=5 then (9171/10000:ℝ) else if n=6 then 73949/100000 else 370303/500000) ≤
      ENNReal.ofReal (if n=5 then (9/10:ℝ) else if n=6 then 73/100 else 367/500) *
        ((ENNReal.ofReal (2*π))⁻¹ * ∫⁻ t in Ioo (0:ℝ) (2*π),
          ENNReal.ofReal ((‖1 - exp ((t:ℂ)*I)*v₁‖ * ‖1 - exp ((t:ℂ)*I)*v₂‖)^(-(1/(n:ℝ)))))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 n hn5 hn7
  dsimp only
  have hU := h1 n hn5 hn7
  refine ⟨fun q hq hdq _ => hU q hq hdq, ?_⟩
  intro hline p hp hdp hcp hunit hmax δ hδ0 ⟨x₀, y₀, hx₀, hy₀, hxy⟩ hdiam
  have hδ_pos : 0 < δ := by
    have : (0 : ℝ) < if n = 5 then (1/72:ℝ) else if n = 6 then 1/107 else 1/151 := by
      interval_cases n <;> norm_num
    linarith
  obtain ⟨hfin, φ, g, F, φF, gF, hExt, hF0, hFall, hineq⟩ :=
    h2 n hn5 hn7 hline p hp hdp hcp hunit hmax δ hδ_pos x₀ y₀ hx₀ hy₀ hxy
  refine ⟨hfin, ?_⟩
  have hLJ := h4 n hn5 hn7 (p.eval x₀) (p.eval y₀) (hunit x₀ hx₀) (hunit y₀ hy₀)
  set LJ : ℝ := if n = 5 then (9171/10000:ℝ) else if n = 6 then 73949/100000 else 370303/500000
  have hLJ_nn : 0 ≤ LJ := by dsimp [LJ]; interval_cases n <;> norm_num
  have hδpow_nn : 0 ≤ δ ^ (1 / (n : ℝ)) := Real.rpow_nonneg hδ_pos.le _
  set W : ℝ := if n = 5 then 318/1000 else if n = 6 then 313/1000 else 308/1000
  have hW_nn : 0 ≤ W := by dsimp [W]; interval_cases n <;> norm_num
  set b : ℝ := (1 - 1 / (n : ℝ)) / 2
  set h1c := iteratedDeriv n g 0 / (n.factorial : ℂ)
  set h2c := iteratedDeriv (2 * n) g 0 / ((2 * n).factorial : ℂ)
  set γ2c := ((b * (b + 1) / 2 : ℝ) : ℂ) * h2c -
    (b : ℂ) * deriv (fun β => iteratedDeriv n (gF β) 0 / (n.factorial : ℂ)) 0
  set Eterm : ℝ := if δ ≤ 173/200 then
    let κ : ℝ := if n = 5 then 9/50 else if n = 6 then 27/100 else 9/25
    let H : ℝ := if n = 5 then 1088/1000 else if n = 6 then 1224/1000 else 1346/1000
    let c : ℝ := Real.sqrt (1-δ^2); let gr : ℝ := 1/Real.sqrt (2*(1+c))
    2*π*(W*(max 0 (b*c-κ*gr*δ))^2 +
      (max 0 (-(b^2*(b-1)*(b+3)/4)*(c^2-2*κ*gr*δ*c/b) - δ^2*(b*((n-1:ℝ)/(2*n)+8*κ/3)+b*(b+1)/2*H)))^2)
    else 0
  have hE_le : Eterm ≤ 2 * π * (W * ‖h1c‖ ^ 2 + ‖γ2c‖ ^ 2) := by
    dsimp only [Eterm]
    by_cases hδ173 : δ ≤ 173/200
    · rw [if_pos hδ173]
      obtain ⟨hd1, hd2⟩ := h3 n hn5 hn7 hU p hp hdp hcp hunit δ hδ_pos hδ173
        ⟨x₀, y₀, hx₀, hy₀, hxy⟩ hdiam φ g F φF gF hExt hF0 hFall
      have hsq1 : (max 0 _)^2 ≤ ‖h1c‖^2 := pow_le_pow_left₀ (le_max_left 0 _) hd1 2
      have hsq2 : (max 0 _)^2 ≤ ‖γ2c‖^2 := pow_le_pow_left₀ (le_max_left 0 _) hd2 2
      have hmul1 : W * (max 0 _)^2 ≤ W * ‖h1c‖^2 := mul_le_mul_of_nonneg_left hsq1 hW_nn
      exact mul_le_mul_of_nonneg_left (add_le_add hmul1 hsq2) Real.two_pi_pos.le
    · rw [if_neg hδ173]
      exact mul_nonneg Real.two_pi_pos.le (add_nonneg (mul_nonneg hW_nn (sq_nonneg _)) (sq_nonneg _))
  have hE_nn : 0 ≤ Eterm := by
    dsimp only [Eterm]
    by_cases hδ173 : δ ≤ 173/200
    · rw [if_pos hδ173]
      exact mul_nonneg Real.two_pi_pos.le (add_nonneg (mul_nonneg hW_nn (sq_nonneg _)) (sq_nonneg _))
    · rw [if_neg hδ173]
  have hlen_nn : 0 ≤ (lemniscateLength p).toReal := ENNReal.toReal_nonneg
  have hstep : ENNReal.ofReal ((lemniscateLength p).toReal + Eterm + LJ * δ ^ (1 / (n : ℝ))) ≤
      ENNReal.ofReal (2*π - 2*π*Real.Gamma (-(1/(n:ℝ)))/Real.Gamma ((1-1/(n:ℝ))/2)^2) := by
    rw [ENNReal.ofReal_add (add_nonneg hlen_nn hE_nn) (mul_nonneg hLJ_nn hδpow_nn),
      mul_comm LJ, ENNReal.ofReal_mul hδpow_nn]
    exact (add_le_add (ENNReal.ofReal_le_ofReal (add_le_add le_rfl hE_le))
      (mul_le_mul_right hLJ _)).trans hineq
  have hU_pos : 0 ≤ 2*π - 2*π*Real.Gamma (-(1/(n:ℝ)))/Real.Gamma ((1-1/(n:ℝ))/2)^2 := by
    by_contra! hneg
    have hzero : ENNReal.ofReal (2*π - 2*π*Real.Gamma (-(1/(n:ℝ)))/Real.Gamma ((1-1/(n:ℝ))/2)^2) = 0 :=
      ENNReal.ofReal_eq_zero.mpr hneg.le
    rw [hzero, le_zero_iff, ENNReal.ofReal_eq_zero] at hstep
    have hpos : 0 < LJ * δ ^ (1 / (n : ℝ)) := mul_pos (by dsimp [LJ]; interval_cases n <;> norm_num) (Real.rpow_pos_of_pos hδ_pos _)
    linarith
  exact (ENNReal.ofReal_le_ofReal_iff hU_pos).mp hstep

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1
