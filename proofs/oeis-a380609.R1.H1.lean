import OMAReductions.R_oeis_a380609_R1

/-! Fermat's little theorem bounds a run of prime successors in the orbit. -/

open OMA.S_oeis_a380609

private theorem mapAtPrime {x : ℕ} (h : (2 * x + 1).Prime) : f x = 2 * x + 1 := by
  simp [f, gpf, h.primeFactors]

private theorem exitsChain {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) :
    ∃ k q : ℕ, q.Prime ∧ f^[k] p = q ∧ ¬ (2 * q + 1).Prime := by
  by_contra h
  have successorPrime (k : ℕ) (hk : (f^[k] p).Prime) : (2 * f^[k] p + 1).Prime := by
    by_contra hbad
    exact h ⟨k, _, hk, rfl, hbad⟩
  have primeAt (k : ℕ) : (f^[k] p).Prime := by
    induction k with
    | zero => simpa using hp
    | succ k ih =>
      rw [Function.iterate_succ_apply', mapAtPrime (successorPrime k ih)]
      exact successorPrime k ih
  have value (k : ℕ) : f^[k] p + 1 = 2 ^ k * (p + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', mapAtPrime (successorPrime k (primeAt k)),
        pow_succ', mul_assoc, ← ih]
      omega
  let _ : Fact p.Prime := ⟨hp⟩
  have twoNonzero : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa only [Nat.cast_ofNat] using hz)
    exact hp₂ ((Nat.le_of_dvd (by decide) hdiv).antisymm hp.two_le)
  have hpow := ZMod.pow_card_sub_one_eq_one twoNonzero
  have hcast : (↑(f^[p - 1] p) : ZMod p) + 1 = 0 + 1 := by
    have hc := congrArg (fun x : ℕ => (x : ZMod p)) (value (p - 1))
    push_cast at hc
    simpa [hpow] using hc
  have hdiv := (ZMod.natCast_eq_zero_iff (f^[p - 1] p) p).mp (add_right_cancel hcast)
  have hbound : 2 ≤ (2 : ℕ) ^ (p - 1) := by
    have hpmin := hp.two_le
    have hexp : p - 1 = (p - 2) + 1 := by omega
    have hpos : 0 < (2 : ℕ) ^ (p - 2) := by positivity
    rw [hexp, pow_succ]
    omega
  have hlarge : p < f^[p - 1] p := by
    have hb := Nat.mul_le_mul_right (p + 1) hbound
    have hv := value (p - 1)
    omega
  obtain heq | heq := (Nat.dvd_prime (primeAt (p - 1))).mp hdiv
  · exact hp.ne_one heq
  · omega

theorem OMA.solution : OMA.R_oeis_a380609_R1.H1 := by
  intro p hp
  by_cases h : p = 2
  · subst p
    obtain ⟨k, q, hq, heq, hbad⟩ := exitsChain (p := 5) (by decide) (by decide)
    refine ⟨k + 1, q, hq, ?_, hbad⟩
    rw [Function.iterate_succ_apply, mapAtPrime (by decide : (2 * 2 + 1 : ℕ).Prime)]
    exact heq
  · exact exitsChain hp h

