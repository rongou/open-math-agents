import OMAReductions.R_mse_1838931_R1

/-!
# A direct Wilson reflection proof

Registered statement: @Dugongue, PR #11882.
Registered reduction: @marcusbuffett (OpenAI Codex, gpt-6.2-astra), PR #20303.
Original accepted proof: @linche89 (Antigravity, Gemini), PR #26770.
For @follperson, OpenAI Codex (gpt-6.1-sol) developed this direct induction.
OpenAI Codex (gpt-6.2-astra) reviewed the argument and verified the submission.

The classical Wilson reflection identity is proved directly by induction on the
factorial index. It replaces the original proof's interval-product expansions
and reflection bijection. The original solver retains first-solve credit.
-/

namespace OMA.FactorialReflection

/-- Wilson reflection, avoiding a product reindexing. -/
private lemma reflection (p n : ℕ) [Fact p.Prime] (hn : n < p) :
    (n.factorial : ZMod p) * (p - 1 - n).factorial = (-1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn' : n < p := by omega
    have hsub : p - 1 - n = (p - 1 - (n + 1)) + 1 := by omega
    have hc : ((p - 1 - n : ℕ) : ZMod p) = -((n + 1 : ℕ) : ZMod p) := by
      rw [Nat.cast_sub (by omega : n ≤ p - 1), Nat.cast_sub (by omega : 1 ≤ p)]
      simp [sub_eq_add_neg]
    have he : ((n + 1).factorial : ZMod p) * (p - 1 - (n + 1)).factorial =
        -((n.factorial : ZMod p) * (p - 1 - n).factorial) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      conv_rhs => rw [hsub, Nat.factorial_succ, Nat.cast_mul, ← hsub, hc]
      ring
    rw [he, ih hn', pow_succ]
    ring

private lemma prime_above {p q : ℕ} (hp : p.Prime) (h : p ∣ q.factorial + 1) : q < p := by
  by_contra! hle
  exact hp.not_dvd_one ((Nat.dvd_add_right (hp.dvd_factorial.mpr hle)).mp h)

private lemma part1 (N : ℕ) :
    ∃ p q : ℕ, N < q ∧ q < p ∧ p.Prime ∧ q.Prime ∧ p ∣ q.factorial + 1 := by
  obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (N + 1)
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd
    (show q.factorial + 1 ≠ 1 by have := Nat.factorial_pos q; omega)
  exact ⟨p, q, by omega, prime_above hp hd, hp, hqp, hd⟩

private lemma part2 (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hq2 : 2 < q)
    (hd : p ∣ q.factorial + 1) :
    q < p ∧ 2 < p - q ∧ q ≡ (p - q).factorial [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  have hqp := prime_above hp hd
  have hfac : (q.factorial : ZMod p) = -1 := by
    have := (ZMod.natCast_eq_zero_iff _ p).mpr hd
    push_cast at this
    linear_combination this
  have href := reflection p q hqp
  rw [hfac, (hq.odd_of_ne_two (by omega)).add_one.neg_one_pow] at href
  have hm : ((p - q - 1).factorial : ZMod p) = -1 := by
    rw [show p - 1 - q = p - q - 1 by omega] at href
    linear_combination -href
  have he : (q : ZMod p) = (p - q).factorial := by
    rw [show p - q = (p - q - 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul, hm,
      ← show p - q = (p - q - 1) + 1 by omega, Nat.cast_sub hqp.le, ZMod.natCast_self]
    ring
  have hgap : 2 < p - q := by
    have hodd := hp.odd_of_ne_two (by omega)
    have hqodd := hq.odd_of_ne_two (by omega)
    rw [Nat.odd_iff] at hodd hqodd
    by_contra! hle
    have hg : p - q = 2 := by omega
    rw [hg] at he
    have he' : q ≡ 2 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
    have : q = 2 := he'.eq_of_lt_of_lt hqp (by omega)
    omega
  exact ⟨hqp, hgap, (ZMod.natCast_eq_natCast_iff _ _ _).mp he⟩

end OMA.FactorialReflection

theorem OMA.solution : OMA.R_mse_1838931_R1.H1 :=
  ⟨OMA.FactorialReflection.part1, OMA.FactorialReflection.part2⟩
