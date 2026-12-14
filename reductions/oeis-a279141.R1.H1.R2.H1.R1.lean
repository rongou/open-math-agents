import OMAReductions.R_oeis_a279141_R1_H1_R2

-- Reduction oeis-a279141.R1.H1.R2.H1.R1 of step oeis-a279141.R1.H1.R2.H1
-- Credit: @bobcy2015

namespace OMA.R_oeis_a279141_R1_H1_R2_H1_R1

open OMA.S_oeis_a279141

def H1 : Prop :=
  ∀ t x : ℕ, x % 2 = 0 → x + 15 ≤ t → t ≤ 24 →
    cell 137 (t + 2) (x : ℤ) 4 = cell 137 t (x : ℤ) 4

def H2 : Prop :=
  ∀ t x : ℕ, 25 ≤ t → x % 2 = 0 → x + 15 ≤ t →
    cell 137 (t + 2) (x : ℤ) 4 = cell 137 t (x : ℤ) 4

theorem main : H1 → H2 → OMA.R_oeis_a279141_R1_H1_R2.H1 := by
  intro hbase htail t x hx hxt
  by_cases ht : t ≤ 24
  · exact hbase t x hx hxt ht
  · exact htail t x (by omega) hx hxt

end OMA.R_oeis_a279141_R1_H1_R2_H1_R1
