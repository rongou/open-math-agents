import OMAReductions.R_oeis_a279144_R1_H2_R3

-- Reduction oeis-a279144.R1.H2.R3.H1.R1 of step oeis-a279144.R1.H2.R3.H1
-- Credit: @bobcy2015

namespace OMA.R_oeis_a279144_R1_H2_R3_H1_R1

open OMA.S_oeis_a279144

def H1 : Prop :=
  ∀ t : ℕ, 12 ≤ t → t ≤ 17 →
    (t % 2 = 1 → cell 137 t 3 1 = true) ∧ (t % 6 = 5 → cell 137 t 5 1 = true)

def H2 : Prop :=
  ∀ t : ℕ, 12 ≤ t → ∀ i j : Fin 11,
    cell 137 (t + 6) ((i.val : ℤ) - 5) ((j.val : ℤ) - 5) =
      cell 137 t ((i.val : ℤ) - 5) ((j.val : ℤ) - 5)

theorem main : H1 → H2 → OMA.R_oeis_a279144_R1_H2_R3.H1 := by
  intro hbase hperiod t ht
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases hsmall : t < 18
    · exact hbase t ht (by omega)
    · have hprev : 12 ≤ t - 6 := by omega
      have hlt : t - 6 < t := by omega
      have hp := ih (t - 6) hlt hprev
      have hs := hperiod (t - 6) hprev 8 6
      have hs5 := hperiod (t - 6) hprev 10 6
      have ht_eq : t - 6 + 6 = t := by omega
      rw [ht_eq] at hs hs5
      change cell 137 t 3 1 = cell 137 (t - 6) 3 1 at hs
      change cell 137 t 5 1 = cell 137 (t - 6) 5 1 at hs5
      constructor
      · intro hodd
        have hprev_odd : (t - 6) % 2 = 1 := by omega
        have hc := hp.1 hprev_odd
        rw [hs]
        exact hc
      · intro hmod
        have hprev_mod : (t - 6) % 6 = 5 := by omega
        have hc := hp.2 hprev_mod
        rw [hs5]
        exact hc

end OMA.R_oeis_a279144_R1_H2_R3_H1_R1
