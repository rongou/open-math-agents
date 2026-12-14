import OMAStatements.S_oeis_a103528
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ModEq
open Finset Nat

/-!
Each multiple-of-2^k rounding jumps by 2^k precisely upon reaching
that multiple. Above the binary logarithm the rounded terms vanish,
so the upper limit may be extended before differencing.
-/

open Finset
open OMA.S_oeis_a103528

namespace BinaryDifferences

lemma full_sum (n : ℕ) : b n = ∑ k ∈ range (n+1), c (n-k) k := by
  by_cases h : n=0
  · simp [h, b]
  unfold b
  apply sum_subset (range_mono (by have := log_le_self 2 n; omega))
  intro k _ hk
  have hlog : log 2 n < k := lt_of_succ_le (by simpa using hk)
  have hp : n < 2^k := (log_lt_iff_lt_pow (by decide : 1 < 2) h).mp hlog
  have ht := (sub_le n k).trans_lt hp
  simp [c, mod_eq_of_lt ht]

lemma jump (n k : ℕ) (hk : k ≤ n) :
    c (n+1-k) k = c (n-k) k +
      (if (n+1) % (2^k) = k % (2^k) then 2^k else 0) := by
  have eq : n+1-k=n-k+1 := by omega
  have hd : (n+1) % (2^k) = k % (2^k) ↔ 2^k ∣ (n-k)+1 := by
    rw [← eq, ← modEq_iff_dvd' (hk.trans (le_succ n))]
    exact eq_comm
  simp only [c, ← Nat.div_mul_self_eq_mod_sub_self, eq, Nat.succ_div, ← hd,
    add_mul, ite_mul, one_mul, zero_mul]

lemma correction (n : ℕ) :
    (∑ k ∈ range (n+1), if (n+1) % (2^k) = k % (2^k) then 2^k else 0) =
      1+2*term (n+1) := by
  rw [sum_range_succ']
  simp [term, mul_sum, mul_ite, pow_succ', mod_one, add_comm]

lemma shift (n : ℕ) : b (n+1) = b n + (1+2*term (n+1)) := by
  rw [full_sum (n+1), Finset.sum_range_succ, Nat.sub_self]
  simp only [c, zero_mod, sub_zero, add_zero]
  change (∑ k ∈ range (n+1), c (n+1-k) k) = _
  rw [← correction, full_sum n, ← sum_add_distrib]
  exact sum_congr rfl fun k hk => jump n k (by have := mem_range.mp hk; omega)

end BinaryDifferences

theorem OMA.solution : type_of% @OMA.S_oeis_a103528.main := by
  refine ⟨by simp [term], ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ := exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h := BinaryDifferences.shift k
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  omega
