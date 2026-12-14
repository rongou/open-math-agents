import OMAStatements.S_oeis_a088628

-- Credit: @anywheredoor
-- Separate the decimal profile calculation from the local prime-counting problem.

namespace OMA.R_oeis_a088628_R1

/-- The digit multiset of `1, ..., m` contains an arbitrarily long balanced suffix.
The unused digits fit a leading block whose length is arbitrarily small relative to the suffix. -/
def H1 : Prop :=
  ∀ k₀ T : ℕ, ∃ M : ℕ, ∀ m ≥ M, m % 3 = 1 →
    ∃ k b : ℕ, k₀ ≤ k ∧ 0 < b ∧ b % 3 = 1 ∧ T * (Nat.digits 10 b).length ≤ k ∧
      ∀ v < 10 ^ (10 * k),
        Multiset.ofList (Nat.digitsAppend 10 (10 * k) v) = k • Multiset.ofList (List.range 10) →
        Multiset.ofList (Nat.digits 10 (b * 10 ^ (10 * k) + v)) =
          OMA.S_oeis_a088628.firstNumbersDigits m

/-- A local existence theorem for primes with a balanced, padded decimal suffix.
The leading block already ensures compatibility with the digit-sum condition modulo three. -/
def H2 : Prop :=
  ∃ k₀ T : ℕ, 0 < T ∧ ∀ k ≥ k₀, ∀ b : ℕ, 0 < b → b % 3 = 1 →
    T * (Nat.digits 10 b).length ≤ k →
      ∃ v < 10 ^ (10 * k), Nat.Prime (b * 10 ^ (10 * k) + v) ∧
        Multiset.ofList (Nat.digitsAppend 10 (10 * k) v) = k • Multiset.ofList (List.range 10)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088628.main := by
  intro profile localPrimes
  obtain ⟨k₀, T, _, primes⟩ := localPrimes
  obtain ⟨M, extract⟩ := profile k₀ T
  refine ⟨M, ?_⟩
  intro m hm hm3
  obtain ⟨k, b, hk, hb, hb3, short, fits⟩ := extract m hm.le hm3
  obtain ⟨v, hv, hp, balanced⟩ := primes k hk b hb hb3 short
  exact ⟨b * 10 ^ (10 * k) + v, hp, fits v hv balanced⟩

end OMA.R_oeis_a088628_R1
