import OMAStatements.S_oeis_a331377

namespace OMA.S_oeis_a331377

private theorem P (k : ℕ) : ((walk k).1 + (walk k).2 - k) % 2 = 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have : ((direction (runState k).1).1 + (direction (runState k).1).2) % 2 = 1 := by
      unfold direction; split <;> decide
    simp only [walk, Prod.fst_add, Prod.snd_add]; push_cast; omega

private theorem Q {n : ℕ} (hn : 1 < n) : ((spiral (prime n)).1 + (spiral (prime n)).2) % 2 = 0 := by
  have := Nat.nth_strictMono Nat.infinite_setOfPred_prime (show 0 < n - 1 by omega)
  rw [Nat.nth_prime_zero_eq_two] at this
  have := (Nat.prime_nth_prime _).eq_two_or_odd.resolve_left this.ne'
  have := P (Nat.nth Nat.Prime (n - 1) - 1)
  unfold spiral prime
  omega

private theorem A (v w : ℤ × ℤ) (hv : (v.1 + v.2) % 2 = 0) (hw : (w.1 + w.2) % 2 = 0) :
    ∃ z : ℤ, triangleArea v w = z := by
  obtain ⟨r, hr⟩ : ∃ r, v.2 = 2 * r - v.1 := ⟨(v.1 + v.2) / 2, by omega⟩
  obtain ⟨s, hs⟩ : ∃ s, w.2 = 2 * s - w.1 := ⟨(w.1 + w.2) / 2, by omega⟩
  obtain ⟨k, hk⟩ : 2 ∣ v.1 * w.2 - v.2 * w.1 := by rw [hr, hs]; exact ⟨v.1 * s - r * w.1, by ring⟩
  exact ⟨|k|, by simp [triangleArea, hk, abs_mul]⟩

end OMA.S_oeis_a331377

open OMA.S_oeis_a331377 in
theorem OMA.solution : type_of% @OMA.S_oeis_a331377.main := by
  intro _ n hn
  by_cases h : n = 1
  · subst h
    exact ⟨1, by norm_num [a, prime, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
      Nat.nth_prime_two_eq_five, show spiral 2 = (1, 0) from rfl, show spiral 3 = (1, 1) from rfl,
      show spiral 5 = (-1, 1) from rfl, triangleArea]⟩
  have h₁ := Q (n := n) (by omega)
  have h₂ := Q (n := n + 1) (by omega)
  have h₃ := Q (n := n + 2) (by omega)
  apply A <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> omega
