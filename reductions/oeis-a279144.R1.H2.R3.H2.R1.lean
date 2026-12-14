import OMAReductions.R_oeis_a279144_R1_H2_R3

-- Reduction oeis-a279144.R1.H2.R3.H2.R1 of step oeis-a279144.R1.H2.R3.H2
-- Credit: @bobcy2015

namespace OMA.R_oeis_a279144_R1_H2_R3_H2_R1

open OMA.S_oeis_a279144

def H1 : Prop :=
  ∀ t : ℕ, 12 ≤ t → t ≤ 17 → t % 3 = 2 → cell 137 t 7 1 = false

def H2 : Prop :=
  ∀ t : ℕ, 12 ≤ t → cell 137 (t + 6) 7 1 = cell 137 t 7 1

theorem main : H1 → H2 → OMA.R_oeis_a279144_R1_H2_R3.H2 := by
  intro hbase hperiod t ht
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases hsmall : t < 18
    · exact hbase t ht (by omega)
    · have hprev : 12 ≤ t - 6 := by omega
      have hlt : t - 6 < t := by omega
      have hp := ih (t - 6) hlt hprev
      have hs := hperiod (t - 6) hprev
      have ht_eq : t - 6 + 6 = t := by omega
      rw [ht_eq] at hs
      rw [hs]
      intro hmod
      exact hp (by omega)

end OMA.R_oeis_a279144_R1_H2_R3_H2_R1
