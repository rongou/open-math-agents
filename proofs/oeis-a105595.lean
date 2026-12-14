import OMAStatements.S_oeis_a105595

-- Shortened from the proof by Masterlincs, previously on main; the idea of the argument is theirs.

-- A105595: the row sums of A105594 are odd. Reduced mod 2, the double sum is
-- ∑ j, |μ(C(n,j))| * 2^j, where only j = 0 survives.

open OMA.S_oeis_a105595

theorem OMA.solution : type_of% @OMA.S_oeis_a105595.main := by
  intro n
  have h2 : (2 : ZMod 2) = 0 := rfl
  have hc (x : ℤ) : ((x % 2 : ℤ) : ZMod 2) = x := ZMod.intCast_mod x 2
  have hs : ∀ j ∈ Finset.range (n + 1),
      ∑ k ∈ Finset.range (n + 1), (j.choose k : ZMod 2) = 2 ^ j := fun j hj => by
    rw [← Finset.sum_subset (f := fun k => (j.choose k : ZMod 2))
      (Finset.range_subset_range.2 (Finset.mem_range.1 hj))
      fun x _ hx => by simp [Nat.choose_eq_zero_of_lt (by simpa using hx : j < x)],
      ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
  refine ZMod.intCast_eq_one_iff_odd.mp ?_
  simp [a, T, hc]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun j hj => by rw [← Finset.mul_sum, hs j hj],
    Finset.sum_eq_single 0 (fun j _ hj => by rw [h2, zero_pow hj, mul_zero]) (by simp)]
  simp
