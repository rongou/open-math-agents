import OMAReductions.R_oeis_a279144_R1_H2_R3_H3_R1

-- Reduction oeis-a279144.R1.H2.R3.H3.R1.H1.R1 of step oeis-a279144.R1.H2.R3.H3.R1.H1
-- Credit: @bobcy2015

namespace OMA.R_oeis_a279144_R1_H2_R3_H3_R1_H1_R1

open OMA.S_oeis_a279144

def H1 : Prop :=
  ∀ t : ℕ, 12 ≤ t → t ≤ 17 → t % 6 = 2 →
    (cell 137 t 10 0 || cell 137 t 9 1) = true

def H2 : Prop :=
  ∀ t : ℕ, 12 ≤ t → t % 6 = 2 →
    (cell 137 (t + 6) 10 0 || cell 137 (t + 6) 9 1) =
      (cell 137 t 10 0 || cell 137 t 9 1)

theorem main : H1 → H2 → OMA.R_oeis_a279144_R1_H2_R3_H3_R1.H1 := by
  intro hbase hperiod t ht hp
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases hsmall : t < 18
    · exact hbase t ht (by omega) hp
    · have hprev : 12 ≤ t - 6 := by omega
      have hlt : t - 6 < t := by omega
      have hpprev : (t - 6) % 6 = 2 := by omega
      have hprev_value := ih (t - 6) hlt hprev hpprev
      have hs := hperiod (t - 6) hprev hpprev
      have ht_eq : t - 6 + 6 = t := by omega
      rw [ht_eq] at hs
      rw [hs]
      exact hprev_value

end OMA.R_oeis_a279144_R1_H2_R3_H3_R1_H1_R1
