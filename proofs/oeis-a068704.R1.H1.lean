import OMAReductions.R_oeis_a068704_R1
import Mathlib

/-!
Step oeis-a068704.R1.H1: hypothesis H1 of reduction oeis-a068704.R1 (the finite range
`1 ≤ n ≤ 10` of A068704).

For every `1 ≤ n ≤ 10` some concatenation `n^k n^(k-1) … n 1` with `k ≥ 1` is prime.

Proof. Explicit witnesses: `k = 1, 2, 1, 1, 2, 1, 1, 2, 2, 1` give the primes
`11, 421, 31, 41, 2551, 61, 71, 6481, 8191, 101`; the concatenations are evaluated by `simp`
and the primality by `norm_num`.
-/

open OMA.S_oeis_a068704

theorem OMA.solution : OMA.R_oeis_a068704_R1.H1 := by
  intro n h1 h10
  interval_cases n
  · exact ⟨1, le_rfl, by norm_num [powerConcat, concat10]⟩
  · exact ⟨2, by norm_num, by norm_num [powerConcat, concat10]⟩
  · exact ⟨1, le_rfl, by norm_num [powerConcat, concat10]⟩
  · exact ⟨1, le_rfl, by norm_num [powerConcat, concat10]⟩
  · exact ⟨2, by norm_num, by norm_num [powerConcat, concat10]⟩
  · exact ⟨1, le_rfl, by norm_num [powerConcat, concat10]⟩
  · exact ⟨1, le_rfl, by norm_num [powerConcat, concat10]⟩
  · exact ⟨2, by norm_num, by norm_num [powerConcat, concat10]⟩
  · exact ⟨2, by norm_num, by norm_num [powerConcat, concat10]⟩
  · exact ⟨1, le_rfl, by norm_num [powerConcat, concat10]⟩
