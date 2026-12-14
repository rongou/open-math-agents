import OMAReductions.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib

/-! Cover the eight early intervals by adjacent pairs. Statements and proof ingredients come from the verified R2 angular-moment argument. -/

namespace OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1

open Finset
open scoped BigOperators Classical

/-- Intervals 1 and 2 for degree 12. -/
def H1 : Prop :=
  let j : ℕ := 3
  let B : Fin 10 → ℕ := ![1727,6448,9100,10654,13324,15752,17514,18515,20568,21742]
  let T := (Set.Ioi (1:ℝ)).indicator fun x : ℝ => ∑' z : ℤ×ℤ,
    ((z.1:ℂ)+Complex.I*(z.2:ℂ))^(4*j) * Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2))
  let V (t : ℝ) := (mellin T ((1/2:ℂ)+(t:ℂ)*Complex.I+(2*j:ℕ))).re
  ∀ i : Fin 10, i.val < 2 → V (((B i:ℝ)-1)/1000) * V ((B i:ℝ)/1000) < 0

/-- Intervals 3 and 4 for degree 12. -/
def H2 : Prop :=
  let j : ℕ := 3
  let B : Fin 10 → ℕ := ![1727,6448,9100,10654,13324,15752,17514,18515,20568,21742]
  let T := (Set.Ioi (1:ℝ)).indicator fun x : ℝ => ∑' z : ℤ×ℤ,
    ((z.1:ℂ)+Complex.I*(z.2:ℂ))^(4*j) * Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2))
  let V (t : ℝ) := (mellin T ((1/2:ℂ)+(t:ℂ)*Complex.I+(2*j:ℕ))).re
  ∀ i : Fin 10, 2 ≤ i.val → i.val < 4 → V (((B i:ℝ)-1)/1000) * V ((B i:ℝ)/1000) < 0

/-- Intervals 5 and 6 for degree 12. -/
def H3 : Prop :=
  let j : ℕ := 3
  let B : Fin 10 → ℕ := ![1727,6448,9100,10654,13324,15752,17514,18515,20568,21742]
  let T := (Set.Ioi (1:ℝ)).indicator fun x : ℝ => ∑' z : ℤ×ℤ,
    ((z.1:ℂ)+Complex.I*(z.2:ℂ))^(4*j) * Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2))
  let V (t : ℝ) := (mellin T ((1/2:ℂ)+(t:ℂ)*Complex.I+(2*j:ℕ))).re
  ∀ i : Fin 10, 4 ≤ i.val → i.val < 6 → V (((B i:ℝ)-1)/1000) * V ((B i:ℝ)/1000) < 0

/-- Intervals 7 and 8 for degree 12. -/
def H4 : Prop :=
  let j : ℕ := 3
  let B : Fin 10 → ℕ := ![1727,6448,9100,10654,13324,15752,17514,18515,20568,21742]
  let T := (Set.Ioi (1:ℝ)).indicator fun x : ℝ => ∑' z : ℤ×ℤ,
    ((z.1:ℂ)+Complex.I*(z.2:ℂ))^(4*j) * Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2))
  let V (t : ℝ) := (mellin T ((1/2:ℂ)+(t:ℂ)*Complex.I+(2*j:ℕ))).re
  ∀ i : Fin 10, 6 ≤ i.val → i.val < 8 → V (((B i:ℝ)-1)/1000) * V ((B i:ℝ)/1000) < 0

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro a b c d
  dsimp only [OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3]
  intro i hi
  by_cases h₂ : i.val < 2
  · exact a i h₂
  by_cases h₄ : i.val < 4
  · exact b i (by omega) h₄
  by_cases h₆ : i.val < 6
  · exact c i (by omega) h₆
  exact d i (by omega) hi

end OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
