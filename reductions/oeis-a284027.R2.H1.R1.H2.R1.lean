import OMAReductions.R_oeis_a284027_R2_H1_R1

-- Reduction oeis-a284027.R2.H1.R1.H2.R1 of step oeis-a284027.R2.H1.R1.H2
-- Credit: @bobcy2015

namespace OMA.R_oeis_a284027_R2_H1_R1_H2_R1

open OMA.S_oeis_a284027

def H1 : Prop :=
  ∀ t : ℕ, 26 ≤ t → t ≤ 31 → cell 782 t 2 1 = true

def H2 : Prop :=
  ∀ t : ℕ, 26 ≤ t → cell 782 (t + 6) 2 1 = cell 782 t 2 1

theorem main : H1 → H2 → OMA.R_oeis_a284027_R2_H1_R1.H2 := by
  intro hbase hperiod t ht
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases hsmall : t < 32
    · exact hbase t ht (by omega)
    · have hprev : 26 ≤ t - 6 := by omega
      have hlt : t - 6 < t := by omega
      have hp := ih (t - 6) hlt hprev
      have hs := hperiod (t - 6) hprev
      have ht_eq : t - 6 + 6 = t := by omega
      rw [ht_eq] at hs
      rw [hs]
      exact hp

end OMA.R_oeis_a284027_R2_H1_R1_H2_R1
