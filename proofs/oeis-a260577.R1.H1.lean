import OMAReductions.R_oeis_a260577_R1

namespace A260577H1

open OMA.S_oeis_a260577

local instance : DecidablePred P := fun n => by
  unfold P
  infer_instance

private def terms : List ℕ :=
  [4, 15, 16, 20, 21, 24, 27, 28, 30, 32, 33, 36, 39,
   42, 45, 48, 52, 54, 55, 56, 57, 63, 64, 66, 68]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem p_iff_mem_terms (n : ℕ) (hn : n ≤ 68) :
    P n ↔ n ∈ terms := by
  interval_cases n <;> decide

private theorem filter_p_eq (n : ℕ) (hn : n ≤ 68) :
    ((Finset.range n).filter P) =
      ((Finset.range n).filter fun k => k ∈ terms) := by
  apply Finset.ext
  intro k
  simp only [Finset.mem_filter, Finset.mem_range]
  exact and_congr_right fun hk =>
    p_iff_mem_terms k (le_trans (Nat.le_of_lt hk) hn)

private theorem nth_from_table (i n : ℕ) (hn : n ≤ 68) (hm : n ∈ terms)
    (hc : ((Finset.range n).filter fun k => k ∈ terms).card = i) :
    Nat.nth P i = n := by
  have hp : P n := (p_iff_mem_terms n hn).2 hm
  have hcount : Nat.count P n = i := by
    simpa only [Nat.count_eq_card_filter_range, filter_p_eq n hn] using hc
  simpa only [hcount] using (Nat.nth_count hp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem nth_eq_terms (i : ℕ) (hi : i < 25) :
    Nat.nth P i = terms[i]! := by
  interval_cases i <;> apply nth_from_table <;> decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem bound (x : ℕ) (hlo : 6 ≤ x) (hhi : x ≤ 25) :
    x ≤ 2 * ((Finset.range x).filter fun i => 3 ∣ Nat.nth P i).card := by
  have hf :
      ((Finset.range x).filter fun i => 3 ∣ Nat.nth P i) =
        ((Finset.range x).filter fun i => 3 ∣ terms[i]!) := by
    apply Finset.ext
    intro i
    simp only [Finset.mem_filter, Finset.mem_range]
    apply and_congr_right
    intro hi
    rw [nth_eq_terms i (lt_of_lt_of_le hi hhi)]
  rw [hf]
  interval_cases x <;> decide

end A260577H1

theorem OMA.solution : OMA.R_oeis_a260577_R1.H1 :=
  A260577H1.bound
