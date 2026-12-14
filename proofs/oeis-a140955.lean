import OMAStatements.S_oeis_a140955
import Mathlib

/-!
Allowing p = q adds at most the one representation p = q = n/2, so `twoPrimeReps n ≤ distinctReps n + 1`.
A term n has `distinctReps n < 2`, hence `twoPrimeReps n ≤ 3`, so n ≤ A056636 3 = 128 (the set is bounded,
since otherwise its `sSup` would be 0). The finitely many n ≤ 128 are checked by `decide`.
-/

open Finset OMA.S_oeis_a140955 in
theorem OMA.solution : type_of% @OMA.S_oeis_a140955.main := by
  intro h
  unfold A056636 at h
  refine ⟨by unfold inSeq distinctReps; decide +kernel, fun n hn => ?_⟩
  have b : BddAbove {n : ℕ | Even n ∧ twoPrimeReps n ≤ 3} := by
    by_contra hn
    have := Nat.sSup_of_not_bddAbove hn
    omega
  have r : twoPrimeReps n ≤ distinctReps n + 1 := by
    unfold twoPrimeReps distinctReps
    refine (card_le_card fun p hp => ?_).trans (card_insert_le (n / 2) _)
    simp only [mem_insert, mem_filter] at hp ⊢
    rcases hp.2.2.2.lt_or_eq with h | h
    · exact .inr ⟨hp.1, hp.2.1, hp.2.2.1, h⟩
    · exact .inl (by omega)
  have d := hn.2
  have := le_csSup b ⟨hn.1, by omega⟩
  exact (by unfold inSeq distinctReps; decide +kernel : ∀ n < 129, inSeq n → n ≤ 38) n (by omega) hn

