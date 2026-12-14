import OMAReductions.R_oeis_a055030_R1
import Mathlib

open Finset

private theorem a (p e m : ℕ) :
    (∑ k ∈ range (p * m), (k : ZMod p) ^ e) =
      (m : ZMod p) * ∑ k ∈ range p, (k : ZMod p) ^ e := by
  induction m with
  | zero => simp
  | succ m n =>
    rw [Nat.mul_succ, sum_range_add, n]
    push_cast
    simp [add_mul]

theorem OMA.solution : OMA.R_oeis_a055030_R1.H1 := by
  intro n b _ c d
  rw [Nat.squarefree_iff_prime_squarefree] at c
  push_neg at c
  obtain ⟨p, g, m, h⟩ := c
  haveI := Fact.mk g
  have e : p ∣ n := ⟨p * m, by rw [h, mul_assoc]⟩
  have f := (ZMod.natCast_eq_zero_iff _ p).2 (e.trans d)
  have i : range n = insert 0 (Icc 1 (n - 1)) := by
    ext k
    simp
    omega
  have j : ∑ k ∈ Icc 1 (n - 1), k ^ (n - 1) = ∑ k ∈ range n, k ^ (n - 1) := by
    rw [i, sum_insert (by simp), zero_pow (by omega), zero_add]
  have l : ((∑ k ∈ range n, k ^ (n - 1) : ℕ) : ZMod p) = 0 := by
    rw [h, mul_assoc]
    push_cast
    rw [a]
    push_cast
    simp
  rw [j, Nat.cast_add, l] at f
  simpa using f

