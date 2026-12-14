import OMAReductions.R_oeis_a279144_R1_H2_R3

/-! The modulo-three phase splits into two independent modulo-six phases. -/

namespace OMA.R_oeis_a279144_R1_H2_R3_H3_R1

open OMA.S_oeis_a279144

def H1 : Prop := ∀ t : ℕ, 12 ≤ t → t % 6 = 2 →
  (cell 137 t 10 0 || cell 137 t 9 1) = true

def H2 : Prop := ∀ t : ℕ, 12 ≤ t → t % 6 = 5 →
  (cell 137 t 10 0 || cell 137 t 9 1) = true

theorem main : H1 → H2 → OMA.R_oeis_a279144_R1_H2_R3.H3 := by
  intro h2 h5 t ht hp
  have hphase : t % 6 = 2 ∨ t % 6 = 5 := by omega
  rcases hphase with h | h
  · exact h2 t ht h
  · exact h5 t ht h

end OMA.R_oeis_a279144_R1_H2_R3_H3_R1
