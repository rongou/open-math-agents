import OMAReductions.R_oeis_a279142_R1

-- Reduction oeis-a279142.R1.H2.R1 of step oeis-a279142.R1.H2
-- Credit: @bobcy2015

namespace OMA.R_oeis_a279142_R1_H2_R1

def H1 : Prop :=
  ∀ t x : ℕ, 12 ≤ t → t < 13 → x ≤ 8 →
    OMA.S_oeis_a279142.cell 137 (t + 6) (x : ℤ) 0 =
      OMA.S_oeis_a279142.cell 137 t (x : ℤ) 0

def H2 : Prop :=
  ∀ t x : ℕ, 13 ≤ t → x ≤ 8 →
    OMA.S_oeis_a279142.cell 137 (t + 6) (x : ℤ) 0 =
      OMA.S_oeis_a279142.cell 137 t (x : ℤ) 0

theorem main : H1 → H2 → OMA.R_oeis_a279142_R1.H2 := by
  intro h1 h2 t x ht hx
  by_cases ht13 : t < 13
  · exact h1 t x ht ht13 hx
  · exact h2 t x (by omega) hx

end OMA.R_oeis_a279142_R1_H2_R1
