import OMAReductions.R_oeis_a284027_R2

-- Reduction oeis-a284027.R2.H3.R1 of step oeis-a284027.R2.H3
-- Credit: @bobcy2015

namespace OMA.R_oeis_a284027_R2_H3_R1

open OMA.S_oeis_a284027

def H1 : Prop :=
  ∀ t : ℕ, 22 ≤ t → t ≤ 28 → t % 4 = 1 →
    cell 782 t 4 1 = true ∧ cell 782 t 3 2 = false

def H2 : Prop :=
  ∀ t : ℕ, 22 ≤ t → t % 4 = 1 →
    cell 782 (t + 4) 4 1 = cell 782 t 4 1 ∧
    cell 782 (t + 4) 3 2 = cell 782 t 3 2

theorem main : H1 → H2 → OMA.R_oeis_a284027_R2.H3 := by
  intro hbase hperiod t ht
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro hmod
    by_cases hsmall : t < 29
    · exact hbase t ht (by omega) hmod
    · have hprev : 22 ≤ t - 4 := by omega
      have hlt : t - 4 < t := by omega
      have hprev_mod : (t - 4) % 4 = 1 := by omega
      have hp := ih (t - 4) hlt hprev hprev_mod
      have hs := hperiod (t - 4) hprev hprev_mod
      have ht_eq : t - 4 + 4 = t := by omega
      rw [ht_eq] at hs
      rw [hs.1, hs.2]
      exact hp

end OMA.R_oeis_a284027_R2_H3_R1
