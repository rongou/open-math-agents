import OMAReductions.R_Andrica_andrica_conjecture_R2

/-! An interval proof of the first fifty cases of Andrica’s inequality.
Shorter proof by @acse-bq23. First proof by @dogaozden. -/

/-- Each prime below 233 has a prime within twice its integer square root. -/
private theorem nearby : ∀ p < 233, Nat.Prime p →
    ∃ q ∈ Finset.Ioc p (p + 2 * p.sqrt), Nat.Prime q := by
  decide +kernel

private theorem sqrt_gap {p q : ℕ} (h : q ≤ p + 2 * p.sqrt) :
    Real.sqrt q - Real.sqrt p < 1 := by
  have upper : (q : ℝ) ≤ p + 2 * (p.sqrt : ℝ) := by exact_mod_cast h
  rw [sub_lt_iff_lt_add, Real.sqrt_lt' (add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _))]
  nlinarith only [upper, Real.sq_sqrt (Nat.cast_nonneg p), Real.nat_sqrt_le_real_sqrt (a := p)]

private theorem prime_count : 50 ≤ Nat.count Nat.Prime 233 := by decide +kernel

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_R2.H1 := by
  intro n hn
  let p := n.nth Nat.Prime
  have hp : p < 233 := Nat.nth_lt_of_lt_count (hn.trans_le prime_count)
  obtain ⟨q, hq, prime⟩ := nearby p hp (Nat.prime_nth_prime n)
  obtain ⟨above, bound⟩ := Finset.mem_Ioc.mp hq
  have next : (n + 1).nth Nat.Prime ≤ q :=
    le_of_not_gt fun h => above.not_ge (Nat.le_nth_of_lt_nth_succ h prime)
  exact sqrt_gap (next.trans bound)
