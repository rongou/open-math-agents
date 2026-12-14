import OMAStatements.S_oeis_a319385

open OMA.S_oeis_a319385

theorem step (t : ℕ) : f (2^(t+1)) = 2^t := by
  rw [pow_succ, f, if_pos (even_iff_two_dvd.mpr (dvd_mul_left 2 _))]
  omega

theorem iter (t i : ℕ) (hi : i ≤ t) : f^[i] (2^t) = 2^(t-i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    let b := t-(i+1)
    have he : t-i = b+1 := by dsimp [b]; omega
    rw [he, step]

theorem ratio (b : ℕ) : ((2^(b+1) : ℕ) : ℚ) / (Nat.totient (2^(b+1)) : ℚ) = 2 := by
  rw [Nat.totient_prime_pow_succ Nat.prime_two]
  push_cast
  simp [pow_succ]

theorem OMA.solution : type_of% @OMA.S_oeis_a319385.main := by
  rintro k ⟨t,rfl⟩
  refine ⟨2^t, t, Nat.one_le_two_pow, by simp [iter], ?_, ?_⟩
  · intro i hi
    rw [iter _ _ hi.le]
    exact ne_of_gt (Nat.one_lt_pow (by omega) (by norm_num))
  · rw [trajSum, Finset.sum_range_succ]
    have h (i : ℕ) (hi : i ∈ Finset.range t) :
        ((f^[i] (2^t) : ℕ) : ℚ) / (Nat.totient (f^[i] (2^t)) : ℚ) = 2 := by
      have hit := Finset.mem_range.mp hi
      rw [iter _ _ hit.le, show t-i=(t-i-1)+1 by omega]
      exact ratio _
    rw [Finset.sum_congr rfl h, iter _ _ (le_refl t)]
    simp
    ring
