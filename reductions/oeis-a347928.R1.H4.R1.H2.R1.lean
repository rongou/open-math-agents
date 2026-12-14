import OMAReductions.R_oeis_a347928_R1_H4_R1
import Mathlib

-- Reduction oeis-a347928.R1.H4.R1.H2.R1 of step oeis-a347928.R1.H4.R1.H2 (A347928, index 2 * m + 1).
-- Credit: @MK-Henry
-- Write n = 2 * m + 1 and K = v2(m) + 1, so 2^K exactly divides n - 1. Step R1.H4.R1.H2 says that no odd
-- prime q dividing 2^K - 1 divides the content of P(n), apart from the cases already settled (q = 3 with
-- 3 not dividing K, and q = 7 with 7 not dividing K and n not 0 or 1 modulo 7). It is split here:
-- H1 is every prime q >= 11 with q not dividing K and n not 0 or 1 modulo q (for q = 31 also n not 8 or
-- 24 modulo 31). A complete proof exists (Theorem C: along the refinement with one variable per 2-adic
-- level, the third Taylor coefficient of P(n) at X = -2 is, modulo q, a unit times K n (n - 1) (5 + 6 n (n - 1)
-- [q = 31]) / 84; it comes from the explicit third order expansion of the refinement, a support argument
-- that leaves only the triples {e, e, e'} with e < K, and geometric sums modulo q) and will be filed as the
-- proof of the step. H2 is everything else (q = 5, q = 7, q = 3 with 3 | K, q | K, and the residue
-- classes n = 0, 1 modulo q and n = 8, 24 modulo 31).

namespace OMA.R_oeis_a347928_R1_H4_R1_H2_R1

open OMA.S_oeis_a347928

def H1 : Prop :=
  ∀ m q : ℕ, 1 ≤ m → q.Prime → 11 ≤ q → q ∣ 2 ^ (padicValNat 2 m + 1) - 1 →
    ¬ q ∣ padicValNat 2 m + 1 → (2 * m + 1) % q ≠ 0 → (2 * m + 1) % q ≠ 1 →
    (q = 31 → (2 * m + 1) % 31 ≠ 8 ∧ (2 * m + 1) % 31 ≠ 24) →
    ¬ (q : ℤ) ∣ (P (2 * m + 1)).content

def H2 : Prop :=
  ∀ m q : ℕ, 1 ≤ m → q.Prime → q ≠ 2 → q ∣ 2 ^ (padicValNat 2 m + 1) - 1 →
    (q = 3 → 3 ∣ padicValNat 2 m + 1) →
    (q = 7 → 7 ∣ padicValNat 2 m + 1 ∨ (2 * m + 1) % 7 = 0 ∨ (2 * m + 1) % 7 = 1) →
    (11 ≤ q → q ∣ padicValNat 2 m + 1 ∨ (2 * m + 1) % q = 0 ∨ (2 * m + 1) % q = 1 ∨
      (q = 31 ∧ ((2 * m + 1) % 31 = 8 ∨ (2 * m + 1) % 31 = 24))) →
    ¬ (q : ℤ) ∣ (P (2 * m + 1)).content

theorem main : H1 → H2 → OMA.R_oeis_a347928_R1_H4_R1.H2 := by
  intro h1 h2 m q hm hq hq2 hdiv h3 h7
  by_cases h11 : 11 ≤ q
  · by_cases hc : ¬ q ∣ padicValNat 2 m + 1 ∧ (2 * m + 1) % q ≠ 0 ∧ (2 * m + 1) % q ≠ 1 ∧
        (q = 31 → (2 * m + 1) % 31 ≠ 8 ∧ (2 * m + 1) % 31 ≠ 24)
    · exact h1 m q hm hq h11 hdiv hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
    · refine h2 m q hm hq hq2 hdiv h3 h7 (fun _ => ?_)
      by_cases a : q ∣ padicValNat 2 m + 1
      · exact Or.inl a
      by_cases b : (2 * m + 1) % q = 0
      · exact Or.inr (Or.inl b)
      by_cases c : (2 * m + 1) % q = 1
      · exact Or.inr (Or.inr (Or.inl c))
      right; right; right
      by_cases d : q = 31
      · refine ⟨d, ?_⟩
        by_contra hd
        push_neg at hd
        exact hc ⟨a, b, c, fun _ => hd⟩
      · exact absurd ⟨a, b, c, fun h => absurd h d⟩ hc
  · exact h2 m q hm hq hq2 hdiv h3 h7 (fun h => absurd h h11)

end OMA.R_oeis_a347928_R1_H4_R1_H2_R1
