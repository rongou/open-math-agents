import OMAReductions.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib

/-! Check the final interval pair for each harmonic. Statements and proof ingredients come from the verified R2 angular-moment argument. -/

namespace OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1

open Finset
open scoped BigOperators Classical

/-- Degree 4, ninth and tenth intervals. -/
def H1 : Prop :=
  let j : ℕ := 1
  let B : Fin 10 → ℕ := ![7536,9949,12103,15195,16763,18555,19806,21524,23796,25106]
  let T := (Set.Ioi (1:ℝ)).indicator fun x : ℝ => ∑' z : ℤ×ℤ,
    ((z.1:ℂ)+Complex.I*(z.2:ℂ))^(4*j) * Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2))
  let V (t : ℝ) := (mellin T ((1/2:ℂ)+(t:ℂ)*Complex.I+(2*j:ℕ))).re
  ∀ i : Fin 10, 8 ≤ i.val → V (((B i:ℝ)-1)/1000) * V ((B i:ℝ)/1000) < 0

/-- Degree 8, ninth and tenth intervals. -/
def H2 : Prop :=
  let j : ℕ := 2
  let B : Fin 10 → ℕ := ![4118,7400,11249,12785,15075,16129,19092,20439,22219,23550]
  let T := (Set.Ioi (1:ℝ)).indicator fun x : ℝ => ∑' z : ℤ×ℤ,
    ((z.1:ℂ)+Complex.I*(z.2:ℂ))^(4*j) * Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2))
  let V (t : ℝ) := (mellin T ((1/2:ℂ)+(t:ℂ)*Complex.I+(2*j:ℕ))).re
  ∀ i : Fin 10, 8 ≤ i.val → V (((B i:ℝ)-1)/1000) * V ((B i:ℝ)/1000) < 0

/-- Degree 12, ninth and tenth intervals. -/
def H3 : Prop :=
  let j : ℕ := 3
  let B : Fin 10 → ℕ := ![1727,6448,9100,10654,13324,15752,17514,18515,20568,21742]
  let T := (Set.Ioi (1:ℝ)).indicator fun x : ℝ => ∑' z : ℤ×ℤ,
    ((z.1:ℂ)+Complex.I*(z.2:ℂ))^(4*j) * Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2))
  let V (t : ℝ) := (mellin T ((1/2:ℂ)+(t:ℂ)*Complex.I+(2*j:ℕ))).re
  ∀ i : Fin 10, 8 ≤ i.val → V (((B i:ℝ)-1)/1000) * V ((B i:ℝ)/1000) < 0

theorem main : H1 → H2 → H3 → OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H1_R1.H4 := by
  intro a b c m
  fin_cases m
  · exact a
  · exact b
  · exact c

end OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
