import OMAStatements.S_oeis_a029795

/-! A positive power of ten contributes just the digit 0 to any one-digit multiple.
Thus every positive power of ten c, but twice such a power never does. -/

namespace OMA.S_oeis_a029795

private theorem b (j d : ℕ) (g : 0 < j) (h : 0 < d) (i : d < 10) :
    (Nat.digits 10 (10 ^ j * d)).toFinset = {0, d} := by
  rw [Nat.digits_base_pow_mul (by norm_num) h, Nat.digits_of_lt 10 d (by omega) i]
  ext x
  simp [Nat.ne_of_gt g, or_comm]

private theorem c (j : ℕ) (g : 0 < j) : P (10 ^ j) := by
  have f (i : ℕ) (j : 0 < i) : (Nat.digits 10 (10 ^ i)).toFinset = {0, 1} := by
    simpa using b i 1 j (by decide) (by decide)
  unfold P
  rw [← pow_mul, f j g, f (j * 3) (by omega)]

private theorem d (j : ℕ) (g : 0 < j) : ¬ P (10 ^ j * 2) := by
  unfold P
  rw [mul_pow, ← pow_mul, b j 2 g (by decide) (by decide)]
  rw [show (2 : ℕ)^3 = 8 by decide, b (j * 3) 8 (by omega) (by decide) (by decide)]
  decide

theorem e : ¬ (type_of% @main) := by
  rintro ⟨m, N, h⟩
  have l : (Set.ofPred P).Infinite := Set.infinite_of_forall_exists_gt fun x =>
    ⟨10 ^ (x + 1), c _ (by omega), by
      have := Nat.lt_pow_self (by decide : 1 < 10) (n := x + 1)
      omega⟩
  let j := m + N + 1
  have g : j < 10 ^ j := Nat.lt_pow_self (by decide)
  let k := 10 ^ j * 2
  have p : m + N ≤ k := by dsimp [k, j] at *; omega
  have q : P (a (k - m)) := Nat.nth_mem_of_infinite l _
  rw [h (k - m) (by omega), Nat.add_sub_of_le (by omega : m ≤ k)] at q
  exact d j (by dsimp [j]; omega) q

end OMA.S_oeis_a029795

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a029795.main) := OMA.S_oeis_a029795.e
