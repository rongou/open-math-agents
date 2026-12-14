import OMAReductions.R_oeis_a005809_R1

/-!
The even branch of A005809 reduces to numbers with an odd prime factor larger
than three that survive the carry test and all cubic cofactor congruences.
The excluded cases are handled by Lucas's theorem modulo three and periodic
unit products modulo eight. The cofactor condition follows from Jacobsthal's
binomial congruence modulo the cube of a prime larger than three.
-/

namespace OMA.R_oeis_a005809_R1_H2_R1

open Finset
open scoped Nat

/-- Neither an even multiple of three nor a power of two can pass. -/
def H1 : Prop :=
  ∀ n : ℕ, 102 ≤ n → n % 2 = 0 →
    (3 ∣ n ∨ ∃ e : ℕ, n = 2 ^ e) →
    ¬ Nat.choose (3 * n) n ≡ 3 [MOD n ^ 3]

/-- Every positive prime-power factor above three gives a cofactor test. -/
def H2 : Prop :=
  ∀ n : ℕ, Nat.choose (3 * n) n ≡ 3 [MOD n ^ 3] →
    ∀ p : ℕ, p.Prime → 3 < p → ∀ e r : ℕ, n = r * p ^ (e + 1) →
      Nat.choose (3 * r) r ≡ 3 [MOD p ^ 3]

/-- Eliminate the remaining even indices after the carry and cofactor tests. -/
def H3 : Prop :=
  ∀ n : ℕ, 102 ≤ n → n % 2 = 0 → ¬ 3 ∣ n → (¬ ∃ e : ℕ, n = 2 ^ e) →
    (∀ p : ℕ, p.Prime → p ∣ n →
      ((Ico 1 (Nat.log p (3 * n) + 1)).filter (fun i =>
        p ^ i ≤ n % p ^ i + (2 * n) % p ^ i)).card = 0) →
    (∀ p : ℕ, p.Prime → 3 < p → ∀ e r : ℕ, n = r * p ^ (e + 1) →
      Nat.choose (3 * r) r ≡ 3 [MOD p ^ 3]) →
    ¬ Nat.choose (3 * n) n ≡ 3 [MOD n ^ 3]

theorem main : H1 → H2 → H3 → OMA.R_oeis_a005809_R1.H2 := by
  intro hspecial hcofactor hremaining n hn he hcarry hpass
  by_cases hs : 3 ∣ n ∨ ∃ e : ℕ, n = 2 ^ e
  · exact hspecial n hn he hs hpass
  apply hremaining n hn he (fun h => hs (Or.inl h)) (fun h => hs (Or.inr h)) ?_
    (hcofactor n hpass) hpass
  intro p hp hpn
  have hp3 : p ≠ 3 := fun h => hs (Or.inl (h ▸ hpn))
  simpa only [if_neg hp3] using hcarry p hp hpn

end OMA.R_oeis_a005809_R1_H2_R1
