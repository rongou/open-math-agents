import OMAStatements.S_oeis_a085331

-- Reduction oeis-a085331.R1 of A085331: Numbers k such that phi(rev(k)) = k.
-- Credit: @jwiedeman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- This is the argument of the OEIS entry itself:
--   H1 = the digit identity rev(2*(10^j-4)) = 3*(10^j-3) for j ≥ 1 (elementary, provable:
--        2*(10^j-4) = 1 9…9 2 and 3*(10^j-3) = 2 9…9 1 with j-1 nines),
--   H2 = infinitely many j with 10^j - 3 prime (OPEN: primes 7, 97, 997, 10^17-3, …; A089675).
-- main: for such j, phi(3*(10^j-3)) = 2*(10^j-4), so 2*(10^j-4) is a term.

namespace OMA.R_oeis_a085331_R1

def H1 : Prop := ∀ j : ℕ, 1 ≤ j →
  Nat.ofDigits 10 (Nat.digits 10 (2 * (10 ^ j - 4))).reverse = 3 * (10 ^ j - 3)

def H2 : Prop := {j : ℕ | (10 ^ j - 3).Prime}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a085331.main := by
  intro h1 h2
  have hpos : ∀ j : ℕ, (10 ^ j - 3).Prime → 1 ≤ j := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; exact absurd hj (by norm_num)
    · exact h
  have hge : ∀ j : ℕ, 1 ≤ j → 10 ≤ 10 ^ j := by
    intro j hj
    calc 10 = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  have hinj : Set.InjOn (fun j : ℕ => 2 * (10 ^ j - 4)) {j : ℕ | (10 ^ j - 3).Prime} := by
    intro a ha b hb hab
    have h1a := hge a (hpos a ha)
    have h1b := hge b (hpos b hb)
    have : 10 ^ a = 10 ^ b := by
      simp only at hab
      omega
    exact Nat.pow_right_injective (le_refl 2 |>.trans (by norm_num)) this
  refine (h2.image hinj).mono ?_
  rintro k ⟨j, hj, rfl⟩
  have hj1 := hpos j hj
  have h10 := hge j hj1
  refine ⟨by show 0 < 2 * (10 ^ j - 4); omega, ?_⟩
  show Nat.totient (Nat.ofDigits 10 (Nat.digits 10 (2 * (10 ^ j - 4))).reverse) = 2 * (10 ^ j - 4)
  rw [h1 j hj1]
  have hp : (10 ^ j - 3).Prime := hj
  have hne : (3 : ℕ) ≠ 10 ^ j - 3 := by
    intro h
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    rw [pow_succ] at h
    omega
  have hcop : Nat.Coprime 3 (10 ^ j - 3) := (Nat.coprime_primes Nat.prime_three hp).2 hne
  rw [Nat.totient_mul hcop, Nat.totient_prime Nat.prime_three, Nat.totient_prime hp]
  omega

end OMA.R_oeis_a085331_R1
