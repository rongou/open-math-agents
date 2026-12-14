import OMAStatements.S_oeis_a212279

-- Reduction oeis-a212279.R1 of A212279: (q(n)^2 + 1) mod q(n+1) for the primes q(n) = 1 mod 4.
-- Credit: @GoodBadBitcoin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A212279 from a gap bound for the primes congruent to 1 mod 4

Let `p < p'` be consecutive primes congruent to `1` mod `4` and `g = p' - p`. Then
`p ^ 2 + 1 = p' * (p' - 2 g) + (g ^ 2 + 1)`, so `(p ^ 2 + 1) % p' = g ^ 2 + 1` as soon as
`g ^ 2 + 1 < p'`. The conjecture `a n = gap n ^ 2 + 1` for `n > 159` therefore follows from the gap
bound `g ^ 2 + 1 < p'` for `p ≥ 2213`, the 160th such prime. (The bound fails for `p = 2161`,
the 159th, which is why the conjecture starts at 160.)

* `H1`: the gap bound for `p ≥ 10 ^ 6`. This is the open part (it would follow from a
  Cramér-type bound for this progression).
* `H2`: the gap bound for `2213 ≤ p < 10 ^ 6`, a finite verification.
* `H3`: the 160th prime congruent to `1` mod `4` is at least `2213`, a finite verification.
-/

namespace OMA.R_oeis_a212279_R1

open OMA.S_oeis_a212279

/-- Open tail: consecutive primes `p < p'` congruent to `1` mod `4` with `p ≥ 10 ^ 6` satisfy
`(p' - p) ^ 2 + 1 < p'`. -/
def H1 : Prop := ∀ p p' : ℕ, p.Prime → p % 4 = 1 → p'.Prime → p' % 4 = 1 → p < p' →
  (∀ r : ℕ, r.Prime → r % 4 = 1 → p < r → p' ≤ r) → 10 ^ 6 ≤ p → (p' - p) ^ 2 + 1 < p'

/-- Finite range: the same bound for `2213 ≤ p < 10 ^ 6`. -/
def H2 : Prop := ∀ p p' : ℕ, p.Prime → p % 4 = 1 → p'.Prime → p' % 4 = 1 → p < p' →
  (∀ r : ℕ, r.Prime → r % 4 = 1 → p < r → p' ≤ r) → 2213 ≤ p → p < 10 ^ 6 →
  (p' - p) ^ 2 + 1 < p'

/-- The 160th prime congruent to `1` mod `4` is at least `2213`. -/
def H3 : Prop := 2213 ≤ Nat.nth (fun p : ℕ => p.Prime ∧ p % 4 = 1) 159

lemma mod_eq (p g : ℕ) (h : g ^ 2 + 1 < p + g) : (p ^ 2 + 1) % (p + g) = g ^ 2 + 1 := by
  have hg : g ≤ p := by nlinarith
  obtain ⟨d, rfl⟩ : ∃ d, p = g + d := ⟨p - g, by omega⟩
  have e : (g + d) ^ 2 + 1 = g ^ 2 + 1 + (g + d + g) * d := by ring
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a212279.main := by
  intro h1 h2 h3 n hn
  have inf : (Set.ofPred fun p : ℕ => p.Prime ∧ p % 4 = 1).Infinite := by
    have h := Nat.infinite_setOfPred_prime_modEq_one (k := 4) (by norm_num)
    refine h.mono fun p hp => ⟨hp.1, ?_⟩
    have := hp.2
    unfold Nat.ModEq at this
    simpa using this
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  unfold a gap q
  simp only [Nat.add_sub_cancel]
  set P := fun p : ℕ => p.Prime ∧ p % 4 = 1 with hP
  have hp := Nat.nth_mem_of_infinite inf k
  have hp' := Nat.nth_mem_of_infinite inf (k + 1)
  have hlt : Nat.nth P k < Nat.nth P (k + 1) := Nat.nth_strictMono inf (Nat.lt_succ_self k)
  have hge : 2213 ≤ Nat.nth P k := h3.trans (Nat.nth_monotone inf (by omega))
  have hnext : ∀ r : ℕ, r.Prime → r % 4 = 1 → Nat.nth P k < r → Nat.nth P (k + 1) ≤ r := by
    intro r hr hr4 hlt'
    have hPr : P r := ⟨hr, hr4⟩
    rw [← Nat.nth_count hPr] at hlt' ⊢
    exact Nat.nth_monotone inf ((Nat.nth_strictMono inf).lt_iff_lt.mp hlt')
  have hb : (Nat.nth P (k + 1) - Nat.nth P k) ^ 2 + 1 < Nat.nth P (k + 1) := by
    rcases Nat.lt_or_ge (Nat.nth P k) (10 ^ 6) with hl | hl
    · exact h2 _ _ hp.1 hp.2 hp'.1 hp'.2 hlt hnext hge hl
    · exact h1 _ _ hp.1 hp.2 hp'.1 hp'.2 hlt hnext hl
  obtain ⟨g, hg⟩ : ∃ g, Nat.nth P (k + 1) = Nat.nth P k + g := ⟨_, (Nat.add_sub_cancel' hlt.le).symm⟩
  rw [hg] at hb ⊢
  rw [Nat.add_sub_cancel_left] at hb ⊢
  exact mod_eq _ _ hb

end OMA.R_oeis_a212279_R1
