import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1
import Mathlib
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1
open Polynomial MeasureTheory Filter Metric Set
open scoped ENNReal Topology BigOperators
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n-1) = 0 →
    (∀ z : ℂ, p.derivative.IsRoot z → ‖p.eval z‖ ≤ 1) →
    ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ t ∈ ball (0:ℂ) 1, (F t).Monic ∧ (F t).natDegree = n ∧ (F t).coeff (n-1) = 0) ∧
      ∀ (j : ℕ) (t : ℂ), t ∈ ball (0:ℂ) 1 → HasDerivAt (fun u => (F u).coeff j) (((F t)^2 % (F t).derivative).coeff j) t

def H2 : Prop :=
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

def H3 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n ≤ 10 → ∀ F : ℂ → ℂ[X],
    (∀ t ∈ ball (0:ℂ) 1, (F t).Monic ∧ (F t).natDegree = n ∧ (F t).coeff (n-1) = 0) →
    (∀ z, (F 0).derivative.IsRoot z → ‖(F 0).eval z‖ = 1) →
    (∀ r : ℂ[X], r.Monic → r.natDegree = n → Erdos114.lemniscateLength r ≤ Erdos114.lemniscateLength (F 0)) →
    ∀ P : ℕ → ℂ → ℂ[X], (∀ t, P 0 t = 1) →
    (∀ k t, P (k+1) t =
      (∑ j ∈ Finset.range (n*k+1), monomial j (deriv (fun u => (P k u).coeff j) t)) +
      (((F t)^2 / (F t).derivative) * (P k t).derivative + Polynomial.C (1/2:ℂ) * (((F t)^2 / (F t).derivative)).derivative * P k t)) →
    ∀ g H : ℂ → ℂ, g 0 = 1 → AnalyticOnNhd ℂ g (ball (0:ℂ) 1) →
    (∀ t ∈ ball (0:ℂ) 1, ((F 0).scaleRoots t).eval (g t) = 1) →
    H 0 = 1 → AnalyticOnNhd ℂ H (ball (0:ℂ) 1) →
    (∀ t ∈ ball (0:ℂ) 1, H t ^ 2 = g t - t * deriv g t) →
    (Erdos114.lemniscateLength (F 0)).toReal ≤ 2*Real.pi*(1+(if n = 8 then (21263/10000:ℝ) else if n = 9 then 2443/1000 else 2759/1000)) →
    ENNReal.ofReal ((if n = 8 then (1589/1000:ℝ) else if n = 9 then 61/40 else 729/500)*(2*Real.pi*((1-(n:ℝ)⁻¹)/2)^2*‖iteratedDeriv n H 0/(n.factorial:ℂ)‖^2)) ≤ (∑' k : ℕ, ENNReal.ofReal ((∫⁻ z in Erdos114.lemniscate (F 0), ENNReal.ofReal
      (‖(Polynomial.C (((k+1).factorial:ℂ)⁻¹) * P (k+1) 0).eval z‖^2) ∂(μH[1] : Measure ℂ)).toReal -
      2*Real.pi*((ascPochhammer ℝ (k+1)).eval (((n:ℝ)+1)/(2*n))/((k+1).factorial:ℝ))^2))

def H4 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n ≤ 10 →
    (∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n-1) = 0 →
      Metric.diam (F.eval '' {z | F.derivative.IsRoot z}) = 2 →
      ∀ w u : ℂ, ‖u‖ = 1 →
        F.eval '' {z | F.derivative.IsRoot z} ⊆ Set.range (fun t : ℝ => w+u*(t:ℂ)) →
        (if n = 8 then (77/100:ℝ) else if n = 9 then 41/50 else 841/1000) <
        limUnder atTop (fun R : ℝ => 2*(n:ℝ)*R -
          (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) '' Set.Icc (-(R^n)) (R^n)))).toReal)) →
    ∀ F : ℂ → ℂ[X], (∀ t ∈ ball (0:ℂ) 1, (F t).Monic ∧ (F t).natDegree = n ∧ (F t).coeff (n-1) = 0) →
    (∀ (j : ℕ) (t : ℂ), t ∈ ball (0:ℂ) 1 → HasDerivAt (fun u => (F u).coeff j) (((F t)^2 % (F t).derivative).coeff j) t) →
    (∀ z, (F 0).derivative.IsRoot z → ‖(F 0).eval z‖ = 1) →
    ∀ δ : ℝ, δ = Metric.diam ((F 0).eval '' {z | (F 0).derivative.IsRoot z})/2 → 0 < δ →
    ∀ N : ℝ → ℂ → ℝ, N = (fun (r : ℝ) (ξ : ℂ) => (1-r^2)^(-(n:ℝ)⁻¹) *
      ((Erdos114.lemniscateLength (X^n-1)).toReal - (Erdos114.lemniscateLength
      (Polynomial.C ((((1-‖(r:ℂ)*ξ‖^2)^(n:ℝ)⁻¹:ℝ):ℂ)⁻¹ ^ (F ((r:ℂ)*ξ)).natDegree)⁻¹ *
      (F ((r:ℂ)*ξ)).comp (Polynomial.C (((1-‖(r:ℂ)*ξ‖^2)^(n:ℝ)⁻¹:ℝ):ℂ)⁻¹ * X + Polynomial.C 0) -
      Polynomial.C (star ((r:ℂ)*ξ)))).toReal)) →
    ENNReal.ofReal ((if n = 8 then (77/100:ℝ) else if n = 9 then 41/50 else 841/1000)*δ^(n:ℝ)⁻¹*(if n = 8 then 1 + ((n:ℝ)⁻¹) ^ 2 * (1 - δ ^ 2) else 1)) ≤ (∫⁻ ξ, liminf (fun k : ℕ => ENNReal.ofReal (N (1-1/((k:ℝ)+2)) ξ)) atTop ∂((ENNReal.ofReal (2*Real.pi))⁻¹ • (μH[1] : Measure ℂ).restrict (sphere (0:ℂ) 1)))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n hn h10 hl q hq hd hc hm hu δ hδ hpos g H hg0 hga hg hH0 hHa hH he
  obtain ⟨F,hF0,hF,hder⟩ := h1 n (by omega) q hq hd hc (fun z hz => (hu z hz).le)
  have huF : ∀ z, (F 0).derivative.IsRoot z → ‖(F 0).eval z‖ = 1 := by simpa only [hF0] using hu
  let P : ℕ → ℂ → ℂ[X] := Nat.rec (fun _ => 1) (fun k p t =>
      (∑ j ∈ Finset.range (n*k+1), monomial j (deriv (fun u => (p u).coeff j) t)) +
      (((F t)^2 / (F t).derivative) * (p t).derivative + Polynomial.C (1/2:ℂ) * (((F t)^2 / (F t).derivative)).derivative * p t))
  have hp0 (t : ℂ) : P 0 t = 1 := rfl
  have hpS (k : ℕ) (t : ℂ) : P (k+1) t =
      (∑ j ∈ Finset.range (n*k+1), monomial j (deriv (fun u => (P k u).coeff j) t)) +
      (((F t)^2 / (F t).derivative) * (P k t).derivative + Polynomial.C (1/2:ℂ) * (((F t)^2 / (F t).derivative)).derivative * P k t) := rfl
  let N : ℝ → ℂ → ℝ := (fun (r : ℝ) (ξ : ℂ) => (1-r^2)^(-(n:ℝ)⁻¹) *
      ((Erdos114.lemniscateLength (X^n-1)).toReal - (Erdos114.lemniscateLength
      (Polynomial.C ((((1-‖(r:ℂ)*ξ‖^2)^(n:ℝ)⁻¹:ℝ):ℂ)⁻¹ ^ (F ((r:ℂ)*ξ)).natDegree)⁻¹ *
      (F ((r:ℂ)*ξ)).comp (Polynomial.C (((1-‖(r:ℂ)*ξ‖^2)^(n:ℝ)⁻¹:ℝ):ℂ)⁻¹ * X + Polynomial.C 0) -
      Polynomial.C (star ((r:ℂ)*ξ)))).toReal))
  have mass := h2 n (by omega) F hF hder huF P hp0 hpS N rfl
  have hUB : Erdos114.lemniscateLength (F 0) ≤ ENNReal.ofReal (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2) :=
    ((le_add_right (le_add_right le_rfl)).trans mass)
  have hUle : (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2) ≤ 2*Real.pi*(1+(if n = 8 then (21263/10000:ℝ) else if n = 9 then 2443/1000 else 2759/1000)) := by
    have h := mul_le_mul_of_nonneg_left he Real.two_pi_pos.le
    calc
      (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2) = 2*Real.pi + 2*Real.pi * -(Real.Gamma (-(1/(n:ℝ))) / Real.Gamma ((1-1/(n:ℝ))/2)^2) := by ring
      _ ≤ _ := add_le_add (le_refl (2*Real.pi)) h
      _ = _ := by ring
  have hlen : (Erdos114.lemniscateLength (F 0)).toReal ≤ 2*Real.pi*(1+(if n = 8 then (21263/10000:ℝ) else if n = 9 then 2443/1000 else 2759/1000)) := by
    refine ENNReal.toReal_le_of_le_ofReal ?_ (hUB.trans (ENNReal.ofReal_le_ofReal hUle))
    have hT : 0 < (if n = 8 then (21263/10000:ℝ) else if n = 9 then 2443/1000 else 2759/1000) := by split_ifs <;> norm_num
    positivity
  have hsel := h3 n hn h10 F hF huF (by simpa only [hF0] using hm) P hp0 hpS g H hg0 hga
    (by simpa only [hF0] using hg) hH0 hHa hH hlen
  have hline := h4 n hn h10 hl F hF hder huF δ (by simpa only [hF0] using hδ) hpos N rfl
  have hh := (add_le_add (add_le_add le_rfl hsel) hline).trans mass
  simpa only [hF0] using hh
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1
