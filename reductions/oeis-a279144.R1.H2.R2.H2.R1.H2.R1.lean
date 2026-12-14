import OMAReductions.R_oeis_a279144_R1_H2_R2_H2_R1

-- Reduction oeis-a279144.R1.H2.R2.H2.R1.H2.R1 of step oeis-a279144.R1.H2.R2.H2.R1.H2
-- Credit: @bobcy2015

namespace OMA.R_oeis_a279144_R1_H2_R2_H2_R1_H2_R1

open OMA.S_oeis_a279144

def H1 : Prop :=
  ∀ t : ℕ, 13 ≤ t → t ≤ 18 →
    (cell 137 t 6 1 ^^ cell 137 t 8 1 ^^ cell 137 t 7 2) = false

def H2 : Prop :=
  ∀ t : ℕ, 13 ≤ t →
    cell 137 (t + 6) 6 1 = cell 137 t 6 1 ∧
    cell 137 (t + 6) 8 1 = cell 137 t 8 1 ∧
    cell 137 (t + 6) 7 2 = cell 137 t 7 2

theorem main : H1 → H2 → OMA.R_oeis_a279144_R1_H2_R2_H2_R1.H2 := by
  intro hbase hperiod t ht
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases hsmall : t < 19
    · exact hbase t ht (by omega)
    · have hprev : 13 ≤ t - 6 := by omega
      have hlt : t - 6 < t := by omega
      have hp := ih (t - 6) hlt hprev
      have h6 := (hperiod (t - 6) hprev).1
      have h8 := (hperiod (t - 6) hprev).2.1
      have h7 := (hperiod (t - 6) hprev).2.2
      have ht_eq : t - 6 + 6 = t := by omega
      rw [ht_eq] at h6 h8 h7
      rw [h6, h8, h7]
      exact hp

end OMA.R_oeis_a279144_R1_H2_R2_H2_R1_H2_R1
