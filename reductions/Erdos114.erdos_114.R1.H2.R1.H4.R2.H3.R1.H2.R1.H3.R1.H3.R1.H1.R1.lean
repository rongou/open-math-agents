import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
open Set MeasureTheory
open scoped ENNReal
def H1 : Prop :=
  ∀ i : ℕ, 0 ≤ i → i < 64 → ∀ α θ f r : ℝ, f ∈ Icc (0:ℝ) (1/2) →
    r ∈ Icc (0:ℝ) 1 → r ∈ Icc (Real.sin ((i:ℝ)*(Real.pi/128))) (Real.sin ((i+1:ℕ)*(Real.pi/128))) →
    let w := (fun θ : ℝ => ∫⁻ h in Ioi (0:ℝ),
      let E := 4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
        h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
        4*h^4*f*Real.cos (2*θ)-4*h^6
      let y := Real.sin (5*θ+α)
      let b := |2*h*f*Real.sin (2*θ)*Real.sin (5*θ+α)+4*h^3*Real.cos (5*θ+α)|
      (if 0 < E+r^2*y^2+r*b then (1:ℝ≥0∞) else 0) +
      (if 0 < E+r^2*y^2-r*b then (1:ℝ≥0∞) else 0))
    ENNReal.ofReal ((((fun i : ℕ => ([0,0,0,39,109,224,284,334,369,399,429,454,474,489,514,529,579,609,644,684,739,779,804,834,854,874,894,909,929,949,959,974,989,999,1014,1019,1034,1039,1049,1054,1064,1069,1079,1084,1094,1094,1099,1114,1119,1119,1124,1134,1134,1134,1134,1144,1149,1149,1149,1149,1149,1149,1149,1149] : List ℕ)[i]!) i : ℕ):ℝ)/512) ≤ w θ + w (θ+Real.pi/2)

def H2 : Prop :=
  (∀ i : ℕ, 0 ≤ i → i < 64 → ∀ α θ f r : ℝ, f ∈ Icc (0:ℝ) (1/2) →
    r ∈ Icc (0:ℝ) 1 → r ∈ Icc (Real.sin ((i:ℝ)*(Real.pi/128))) (Real.sin ((i+1:ℕ)*(Real.pi/128))) →
    let w := (fun θ : ℝ => ∫⁻ h in Ioi (0:ℝ),
      let E := 4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
        h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
        4*h^4*f*Real.cos (2*θ)-4*h^6
      let y := Real.sin (5*θ+α)
      let b := |2*h*f*Real.sin (2*θ)*Real.sin (5*θ+α)+4*h^3*Real.cos (5*θ+α)|
      (if 0 < E+r^2*y^2+r*b then (1:ℝ≥0∞) else 0) +
      (if 0 < E+r^2*y^2-r*b then (1:ℝ≥0∞) else 0))
    ENNReal.ofReal ((((fun i : ℕ => ([0,0,0,39,109,224,284,334,369,399,429,454,474,489,514,529,579,609,644,684,739,779,804,834,854,874,894,909,929,949,959,974,989,999,1014,1019,1034,1039,1049,1054,1064,1069,1079,1084,1094,1094,1099,1114,1119,1119,1124,1134,1134,1134,1134,1144,1149,1149,1149,1149,1149,1149,1149,1149] : List ℕ)[i]!) i : ℕ):ℝ)/512) ≤ w θ + w (θ+Real.pi/2)) → ∀ α ∈ Icc (0:ℝ) (Real.pi/2), ∀ β ∈ Icc (0:ℝ) Real.pi, ∀ f : ℝ, 0 ≤ f → f ≤ 1/2 → ENNReal.ofReal (36/17) < (∫⁻ θ in Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ, if 0 < (1:ℝ)^2 * Real.sin (5*θ+α)^2 * Real.sin (2*θ+α+β)^2 +
      4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
      2*h*f*(1:ℝ)*Real.sin (2*θ)*Real.sin (5*θ+α)*Real.sin (2*θ+α+β) +
      h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
      4*h^3*(1:ℝ)*Real.cos (5*θ+α)*Real.sin (2*θ+α+β) +
      4*h^4*f*Real.cos (2*θ) - 4*h^6 then (1:ℝ≥0∞) else 0)

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2
  exact h2 h1
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
