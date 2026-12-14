import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Polynomial MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section

def H1 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n ≤ 9 → ∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n-1) = 0 →
    ∀ w u : ℂ, ‖u‖ = 1 →
    limUnder atTop (fun R : ℝ => 2*(n:ℝ)*R - (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) '' Set.Icc (-(R^n)) (R^n)))).toReal) ≤ (if n = 8 then (77/100:ℝ) else 41/50) →
    let caps : Array ℕ := if n = 8 then #[0,0,189772,67368,321133,507656,778323,0,1000000]
      else #[0,0,118500,19200,83400,325800,607000,819600,0,1000000]
    ∀ j, 2 ≤ j → j ≤ n → ‖F.coeff j‖ ≤ (caps[j]?.getD 0 : ℝ) / 1000000

def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n ≤ 9 → ∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n-1) = 0 →
    Metric.diam (F.eval '' {z | F.derivative.IsRoot z}) = 2 →
    ∀ w u : ℂ, ‖u‖ = 1 →
    F.eval '' {z | F.derivative.IsRoot z} ⊆ Set.range (fun t : ℝ => w+u*(t:ℂ)) →
    (let caps : Array ℕ := if n = 8 then #[0,0,189772,67368,321133,507656,778323,0,1000000]
      else #[0,0,118500,19200,83400,325800,607000,819600,0,1000000]
    ∀ j, 2 ≤ j → j ≤ n → ‖F.coeff j‖ ≤ (caps[j]?.getD 0 : ℝ) / 1000000) →
    (if n = 8 then (271/500:ℝ) else 4/13) ≤ ‖F.coeff 1‖

def H3 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n ≤ 9 → ∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n-1) = 0 →
    ∀ w u : ℂ, ‖u‖ = 1 →
    (let caps : Array ℕ := if n = 8 then #[0,0,189772,67368,321133,507656,778323,0,1000000]
      else #[0,0,118500,19200,83400,325800,607000,819600,0,1000000]
    ∀ j, 2 ≤ j → j ≤ n → ‖F.coeff j‖ ≤ (caps[j]?.getD 0 : ℝ) / 1000000) →
    (if n = 8 then (271/500:ℝ) else 4/13) ≤ ‖F.coeff 1‖ →
    (if n = 8 then (77/100:ℝ) else 41/50) < limUnder atTop (fun R : ℝ => 2*(n:ℝ)*R - (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) '' Set.Icc (-(R^n)) (R^n)))).toReal)

theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro hcap hlinear hstrip n hn hn9 F hF hd hc hD w u hu hcol
  have hh : (if n = 8 then (77/100:ℝ) else if n = 9 then 41/50 else if n = 10 then 841/1000 else if n = 11 then 431/500 else if n = 12 then 43/50 else if n = 13 then 827/1000 else if n = 14 then 33/40 else 2047/2500) = (if n = 8 then (77/100:ℝ) else 41/50) := by
    interval_cases n <;> norm_num
  rw [hh]
  by_contra! hsmall
  have hb := hcap n hn hn9 F hF hd hc w u hu hsmall
  exact (not_lt_of_ge hsmall) (hstrip n hn hn9 F hF hd hc w u hu hb
    (hlinear n hn hn9 F hF hd hc hD w u hu hcol hb))
end
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
