import OMAReductions.R_oeis_a002385_R1_H2_R1
open Nat

-- Step oeis-a002385.R1.H2.R1.H1: hypothesis H1 of the refinement of oeis-a002385.R1.H2.
-- The index of p is primeCounting p <= p, and the number of base-ten digits is monotone,
-- so the index never has more digits than p. Both lengths are odd and differ, hence the
-- index has at least two fewer digits.

private theorem primeCounting_le_self (n : ℕ) : primeCounting n ≤ n := by
  rw [← primesLE_card_eq_primeCounting n, primesLE_eq_filter_Icc_two n]
  calc ((Finset.Icc 2 n).filter Prime).card ≤ (Finset.Icc 2 n).card := Finset.card_filter_le _ _
    _ ≤ n := by rw [card_Icc]; omega

theorem OMA.solution : OMA.R_oeis_a002385_R1_H2_R1.H1 := by
  intro p hp100 hpp hpq ho1 ho2 hne
  have hle : (digits 10 p.primeCounting).length ≤ (digits 10 p).length :=
    le_length_digits_le 10 (primeCounting p) p (primeCounting_le_self p)
  obtain ⟨k, hk⟩ := ho1
  obtain ⟨l, hl⟩ := ho2
  omega
