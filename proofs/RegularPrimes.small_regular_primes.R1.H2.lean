import OMAReductions.R_RegularPrimes_small_regular_primes_R1

def entry (n : ℕ) : ℚ :=
  ([1, 1/2, 1/6, 0, -1/30, 0, 1/42, 0, -1/30, 0, 5/66, 0,
    -691/2730, 0, 7/6, 0, -3617/510, 0, 43867/798, 0, -174611/330, 0,
    854513/138, 0, -236364091/2730, 0, 8553103/6, 0, -23749461029/870] : List ℚ)[n]?.getD 0

theorem recurrence : ∀ i : Fin 29, entry i = 1 -
    ∑ k ∈ Finset.range i.val, i.val.choose k / (i.val - k + 1) * entry k := by
  decide +kernel

theorem correct (n : ℕ) (hn : n < 29) : bernoulli' n = entry n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [bernoulli'_def, recurrence ⟨n, hn⟩]
    exact congrArg _ (Finset.sum_congr rfl fun k hk => by rw [ih k (by simpa using hk) (by simp at hk; omega)])

theorem OMA.solution : OMA.R_RegularPrimes_small_regular_primes_R1.H2 := by
  intro p hp k hk
  rw [correct k (by simp at hp hk; omega)]
  revert k p
  decide +kernel
