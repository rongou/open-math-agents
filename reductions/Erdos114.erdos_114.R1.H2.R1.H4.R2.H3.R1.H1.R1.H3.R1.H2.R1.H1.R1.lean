import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H2_R1
import Mathlib
open Polynomial MeasureTheory Filter Metric Set Complex Erdos114
open scoped ENNReal Topology BigOperators Real
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ F : ℂ → ℂ[X], (∀ t ∈ ball (0:ℂ) 1, (F t).Monic ∧ (F t).natDegree = n ∧ (F t).coeff (n-1) = 0) →
    (∀ (j : ℕ) (t : ℂ), t ∈ ball (0:ℂ) 1 → HasDerivAt (fun u => (F u).coeff j) (((F t)^2 % (F t).derivative).coeff j) t) →
    (∀ z, (F 0).derivative.IsRoot z → ‖(F 0).eval z‖ = 1) →
    ∀ P : ℕ → ℂ → ℂ[X], (∀ t, P 0 t = 1) →
    (∀ k t, P (k+1) t =
      (∑ j ∈ Finset.range (n*k+1), monomial j (deriv (fun u => (P k u).coeff j) t)) +
      (((F t)^2 / (F t).derivative) * (P k t).derivative + Polynomial.C (1/2:ℂ) * (((F t)^2 / (F t).derivative)).derivative * P k t)) →
    ∀ N : ℝ → ℂ → ℝ, N = (fun (r : ℝ) (ξ : ℂ) => (1-r^2)^(-(n:ℝ)⁻¹) *
      ((Erdos114.lemniscateLength (X^n-1)).toReal - (Erdos114.lemniscateLength
      (Polynomial.C ((((1-‖(r:ℂ)*ξ‖^2)^(n:ℝ)⁻¹:ℝ):ℂ)⁻¹ ^ (F ((r:ℂ)*ξ)).natDegree)⁻¹ *
      (F ((r:ℂ)*ξ)).comp (Polynomial.C (((1-‖(r:ℂ)*ξ‖^2)^(n:ℝ)⁻¹:ℝ):ℂ)⁻¹ * X + Polynomial.C 0) -
      Polynomial.C (star ((r:ℂ)*ξ)))).toReal)) →
    Erdos114.lemniscateLength (F 0) + (∑' k : ℕ, ENNReal.ofReal ((∫⁻ z in Erdos114.lemniscate (F 0), ENNReal.ofReal
      (‖(Polynomial.C (((k+1).factorial:ℂ)⁻¹) * P (k+1) 0).eval z‖^2) ∂(μH[1] : Measure ℂ)).toReal -
      2*Real.pi*((ascPochhammer ℝ (k+1)).eval (((n:ℝ)+1)/(2*n))/((k+1).factorial:ℝ))^2)) + (∫⁻ ξ, liminf (fun k : ℕ => ENNReal.ofReal (N (1-1/((k:ℝ)+2)) ξ)) atTop ∂((ENNReal.ofReal (2*Real.pi))⁻¹ • (μH[1] : Measure ℂ).restrict (sphere (0:ℂ) 1))) ≤ ENNReal.ofReal (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2)


def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 7 →
  let W : ℝ := if n=5 then 318/1000 else if n=6 then 313/1000 else 308/1000
  let E (q : ℂ[X]) (r : ℝ) (φ g : ℂ → ℂ) :=
    DifferentiableOn ℂ φ (ball 0 r) ∧ φ 0 = 1 ∧ (∀ u ∈ ball 0 r, u ≠ 0 → u^n*q.eval (φ u/u) = 1) ∧
    DifferentiableOn ℂ g (ball 0 r) ∧ g 0 = 1 ∧ (∀ u ∈ ball 0 r, g u^2 = φ u - u*deriv φ u)
  ∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n-1) = 0 →
    (∀ x, p.derivative.IsRoot x → ‖p.eval x‖ = 1) →
    (∀ q : ℂ[X], q.Monic → q.natDegree = n → lemniscateLength q ≤ lemniscateLength p) →
  lemniscateLength p ≤ ENNReal.ofReal (2*π - 2*π*Real.Gamma (-(1/(n:ℝ)))/Real.Gamma ((1-1/(n:ℝ))/2)^2) →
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
    ENNReal.ofReal (2*π*(W*‖h1‖^2 + ‖γ2‖^2)) ≤ (∑' k : ℕ, ENNReal.ofReal ((∫⁻ z in Erdos114.lemniscate (F 0), ENNReal.ofReal
      (‖(Polynomial.C (((k+1).factorial:ℂ)⁻¹) * P (k+1) 0).eval z‖^2) ∂(μH[1] : Measure ℂ)).toReal -
      2*Real.pi*((ascPochhammer ℝ (k+1)).eval (((n:ℝ)+1)/(2*n))/((k+1).factorial:ℝ))^2))

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro hm hs n hn5 hn7 W E p hp hd hc hcv hmax φ g F φF gF hE hF0 hF hEF N hN
  have hFn : ∀ t ∈ ball (0:ℂ) 1, (F t).Monic ∧ (F t).natDegree = n ∧ (F t).coeff (n-1) = 0 :=
    fun t ht => ⟨(hF t ht).1,(hF t ht).2.1,(hF t ht).2.2.1⟩
  have hder : ∀ j t, t ∈ ball (0:ℂ) 1 → HasDerivAt (fun u => (F u).coeff j) (((F t)^2 % (F t).derivative).coeff j) t :=
    fun j t ht => (hF t ht).2.2.2 j
  have huF : ∀ z, (F 0).derivative.IsRoot z → ‖(F 0).eval z‖ = 1 := by simpa only [hF0] using hcv
  let P : ℕ → ℂ → ℂ[X] := Nat.rec (fun _ => 1) (fun k p t =>
      (∑ j ∈ Finset.range (n*k+1), monomial j (deriv (fun u => (p u).coeff j) t)) +
      (((F t)^2 / (F t).derivative) * (p t).derivative + Polynomial.C (1/2:ℂ) * (((F t)^2 / (F t).derivative)).derivative * p t))
  have hp0 (t : ℂ) : P 0 t = 1 := rfl
  have hpS (k : ℕ) (t : ℂ) : P (k+1) t =
      (∑ j ∈ Finset.range (n*k+1), monomial j (deriv (fun u => (P k u).coeff j) t)) +
      (((F t)^2 / (F t).derivative) * (P k t).derivative + Polynomial.C (1/2:ℂ) * (((F t)^2 / (F t).derivative)).derivative * P k t) := rfl
  have mass := hm n (by omega) F hFn hder huF P hp0 hpS N (funext fun r => funext fun ξ => hN r ξ)
  have hupper : lemniscateLength p ≤ ENNReal.ofReal (2*π - 2*π*Real.Gamma (-(1/(n:ℝ)))/Real.Gamma ((1-1/(n:ℝ))/2)^2) := by
    rw [←hF0]
    exact (le_add_right (le_add_right le_rfl)).trans mass
  have energy := hs n hn5 hn7 p hp hd hc hcv hmax hupper φ g F φF gF hE hF0 hF hEF P hp0 hpS
  rw [hF0] at mass energy
  exact (add_le_add (add_le_add le_rfl energy) le_rfl).trans mass
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
