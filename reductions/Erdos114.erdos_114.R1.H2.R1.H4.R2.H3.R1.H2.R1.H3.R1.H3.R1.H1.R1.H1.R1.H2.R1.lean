import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
open Set MeasureTheory
open scoped ENNReal
def H1 : Prop :=
  ∀ i : ℕ, 16 ≤ i → i < 20 → ∀ α θ f r : ℝ, f ∈ Icc (0:ℝ) (1/2) →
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
  ∀ i : ℕ, 20 ≤ i → i < 24 → ∀ α θ f r : ℝ, f ∈ Icc (0:ℝ) (1/2) →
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

def H3 : Prop :=
  ∀ i : ℕ, 24 ≤ i → i < 28 → ∀ α θ f r : ℝ, f ∈ Icc (0:ℝ) (1/2) →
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

def H4 : Prop :=
  ∀ i : ℕ, 28 ≤ i → i < 32 → ∀ α θ f r : ℝ, f ∈ Icc (0:ℝ) (1/2) →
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 i hlo hhi α θ f r hf hr hb
  by_cases h : i < 20
  · exact h1 i hlo h α θ f r hf hr hb
  by_cases h' : i < 24
  · exact h2 i (by omega) h' α θ f r hf hr hb
  by_cases h'' : i < 28
  · exact h3 i (by omega) h'' α θ f r hf hr hb
  · exact h4 i (by omega) hhi α θ f r hf hr hb
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
