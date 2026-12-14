import OMAReductions.R_oeis_a054408_R1

open OMA.S_oeis_a054408
open scoped Classical

theorem E (a : ℕ → ℕ) (n : ℕ) : ∃ m, eligible a n m := by
  obtain ⟨p, hp, pr⟩ := Nat.exists_infinite_primes (2 * partialSum a n + 2)
  refine ⟨p - partialSum a n, by omega, fun h => ?_, by rwa [Nat.add_sub_cancel' (by omega)]⟩
  obtain ⟨i, hi, e⟩ := Finset.mem_image.1 h
  have := Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) hi
  unfold partialSum at *
  omega

noncomputable def A : ℕ → ℕ
  | 0 => 0
  | n + 1 => Nat.find (E (fun i => if h : i ≤ n then A i else 0) n)

theorem OMA.solution : OMA.R_oeis_a054408_R1.H1 := by
  refine ⟨A, fun n => ?_⟩
  have key m : eligible (fun i => if h : i ≤ n then A i else 0) n m ↔ eligible A n m := by
    unfold eligible used partialSum
    rw [Finset.image_congr fun i hi => dif_pos (Finset.mem_Icc.1 hi).2, Finset.sum_congr rfl fun i hi => dif_pos (Finset.mem_Icc.1 hi).2]
  rw [A.eq_2, ← key]
  exact ⟨Nat.find_spec (E _ n), fun m h => Nat.find_min' _ ((key m).2 h)⟩
