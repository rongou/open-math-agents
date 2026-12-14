import OMAReductions.R_oeis_a347928_R1_H4_R1_H2_R1
import Mathlib

-- Reduction oeis-a347928.R1.H4.R1.H2.R1.H2.R1 of step oeis-a347928.R1.H4.R1.H2.R1.H2 (A347928, index 2 * m + 1).
-- Credit: @MK-Henry
-- Write n = 2 * m + 1 and K = v2(m) + 1, so 2^K exactly divides n - 1. Step R1.H4.R1.H2.R1.H2 says that no odd prime
-- q dividing 2^K - 1 divides the content of P(n) in the cases not settled by Theorems A, B and C. Let D(n) be the
-- digit sum over 0 < Z < 2m with v2(Z) > K of (2^(-v2(Z)) - 1) phi(n - Z) in Z/q, where phi(t) = t (t - 1) (2t - 1).
-- H1 (Corollary C2, q = 7, 7 not dividing K, n = 0 or 1 modulo 7, D(n) non-zero): there the third Taylor
-- coefficient of P(n) at X = -2 is a unit times K D(n) modulo 7; a complete Lean proof will be filed.
-- H2 (Corollary C4', primes q >= 11 other than 31 and 127, q not dividing K, n = 0 or 1 modulo q, D(n) non-zero):
-- by the fourth order expansion of the 2-adic refinement, the fourth Taylor coefficient is -(5/84) (-1)^n K D(n).
-- H3 (Theorems D and E): q = 5 with 5 not dividing K and n not 2 or 4 modulo 5 (a4 or a5 is a unit times K/4), and
-- q = 3 with 18 not dividing K and n = 2 modulo 3 (a4 is a unit times K/6); proved by finite certificates.
-- H4 is everything else: q = 3 with 18 | K or n not 2 modulo 3, q = 5 with 5 | K or n = 2, 4 modulo 5, and for
-- q >= 7: q | K, or q = 31 with n = 8, 24 modulo 31, or n = 0, 1 modulo q with q = 31, q = 127 or D(n) = 0.

namespace OMA.R_oeis_a347928_R1_H4_R1_H2_R1_H2_R1

open OMA.S_oeis_a347928

def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → 7 ∣ 2 ^ (padicValNat 2 m + 1) - 1 → ¬ 7 ∣ padicValNat 2 m + 1 →
    ((2 * m + 1) % 7 = 0 ∨ (2 * m + 1) % 7 = 1) →
    (∑ Z ∈ Finset.range (2 * m), if padicValNat 2 m + 1 < padicValNat 2 Z then
      ((2 : ZMod 7)⁻¹ ^ padicValNat 2 Z - 1) * ((2 * m + 1 - Z : ℕ) : ZMod 7) *
        (((2 * m + 1 - Z : ℕ) : ZMod 7) - 1) * (2 * ((2 * m + 1 - Z : ℕ) : ZMod 7) - 1) else 0) ≠ 0 →
    ¬ (7 : ℤ) ∣ (P (2 * m + 1)).content

def H2 : Prop :=
  ∀ m q : ℕ, 1 ≤ m → q.Prime → 11 ≤ q → q ≠ 31 → q ≠ 127 → q ∣ 2 ^ (padicValNat 2 m + 1) - 1 →
    ¬ q ∣ padicValNat 2 m + 1 → ((2 * m + 1) % q = 0 ∨ (2 * m + 1) % q = 1) →
    (∑ Z ∈ Finset.range (2 * m), if padicValNat 2 m + 1 < padicValNat 2 Z then
      ((2 : ZMod q)⁻¹ ^ padicValNat 2 Z - 1) * ((2 * m + 1 - Z : ℕ) : ZMod q) *
        (((2 * m + 1 - Z : ℕ) : ZMod q) - 1) * (2 * ((2 * m + 1 - Z : ℕ) : ZMod q) - 1) else 0) ≠ 0 →
    ¬ (q : ℤ) ∣ (P (2 * m + 1)).content

def H3 : Prop :=
  ∀ m q : ℕ, 1 ≤ m → q ∣ 2 ^ (padicValNat 2 m + 1) - 1 →
    ((q = 5 ∧ ¬ 5 ∣ padicValNat 2 m + 1 ∧ (2 * m + 1) % 5 ≠ 2 ∧ (2 * m + 1) % 5 ≠ 4) ∨
      (q = 3 ∧ 3 ∣ padicValNat 2 m + 1 ∧ ¬ 18 ∣ padicValNat 2 m + 1 ∧ (2 * m + 1) % 3 = 2)) →
    ¬ (q : ℤ) ∣ (P (2 * m + 1)).content

def H4 : Prop :=
  ∀ m q : ℕ, 1 ≤ m → q.Prime → q ≠ 2 → q ∣ 2 ^ (padicValNat 2 m + 1) - 1 →
    (q = 3 → 3 ∣ padicValNat 2 m + 1 ∧ (18 ∣ padicValNat 2 m + 1 ∨ (2 * m + 1) % 3 ≠ 2)) →
    (q = 5 → 5 ∣ padicValNat 2 m + 1 ∨ (2 * m + 1) % 5 = 2 ∨ (2 * m + 1) % 5 = 4) →
    (7 ≤ q → q ∣ padicValNat 2 m + 1 ∨ (q = 31 ∧ ((2 * m + 1) % 31 = 8 ∨ (2 * m + 1) % 31 = 24)) ∨
      (((2 * m + 1) % q = 0 ∨ (2 * m + 1) % q = 1) ∧ (q = 31 ∨ q = 127 ∨
        (∑ Z ∈ Finset.range (2 * m), if padicValNat 2 m + 1 < padicValNat 2 Z then
          ((2 : ZMod q)⁻¹ ^ padicValNat 2 Z - 1) * ((2 * m + 1 - Z : ℕ) : ZMod q) *
            (((2 * m + 1 - Z : ℕ) : ZMod q) - 1) * (2 * ((2 * m + 1 - Z : ℕ) : ZMod q) - 1) else 0) = 0))) →
    ¬ (q : ℤ) ∣ (P (2 * m + 1)).content

lemma prime_ge_seven (q : ℕ) (hq : q.Prime) (h7 : 7 ≤ q) : q = 7 ∨ 11 ≤ q := by
  by_contra h
  push_neg at h
  obtain ⟨h1, h2⟩ := h
  interval_cases q <;> first | exact absurd rfl h1 | exact absurd hq (by norm_num)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a347928_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 m q hm hq hq2 hdiv hq3 hq7 hq11
  by_cases hE : q = 3 ∧ ¬ 18 ∣ padicValNat 2 m + 1 ∧ (2 * m + 1) % 3 = 2
  · exact h3 m q hm hdiv (Or.inr ⟨hE.1, hq3 hE.1, hE.2.1, hE.2.2⟩)
  by_cases hD : q = 5 ∧ ¬ 5 ∣ padicValNat 2 m + 1 ∧ (2 * m + 1) % 5 ≠ 2 ∧ (2 * m + 1) % 5 ≠ 4
  · exact h3 m q hm hdiv (Or.inl hD)
  by_cases hz : (∑ Z ∈ Finset.range (2 * m), if padicValNat 2 m + 1 < padicValNat 2 Z then
      ((2 : ZMod q)⁻¹ ^ padicValNat 2 Z - 1) * ((2 * m + 1 - Z : ℕ) : ZMod q) *
        (((2 * m + 1 - Z : ℕ) : ZMod q) - 1) * (2 * ((2 * m + 1 - Z : ℕ) : ZMod q) - 1) else 0) = 0
  · refine h4 m q hm hq hq2 hdiv (fun h => ⟨hq3 h, ?_⟩) (fun h => ?_) (fun h => ?_)
    · by_cases a : 18 ∣ padicValNat 2 m + 1
      · exact Or.inl a
      · exact Or.inr (fun b => hE ⟨h, a, b⟩)
    · by_cases a : 5 ∣ padicValNat 2 m + 1
      · exact Or.inl a
      by_cases b : (2 * m + 1) % 5 = 2
      · exact Or.inr (Or.inl b)
      by_cases c : (2 * m + 1) % 5 = 4
      · exact Or.inr (Or.inr c)
      exact absurd ⟨h, a, b, c⟩ hD
    · by_cases a : q ∣ padicValNat 2 m + 1
      · exact Or.inl a
      rcases prime_ge_seven q hq h with rfl | h11
      · rcases hq7 rfl with b | b
        · exact absurd b a
        · exact Or.inr (Or.inr ⟨b, Or.inr (Or.inr hz)⟩)
      · rcases hq11 h11 with b | b | b | b
        · exact absurd b a
        · exact Or.inr (Or.inr ⟨Or.inl b, Or.inr (Or.inr hz)⟩)
        · exact Or.inr (Or.inr ⟨Or.inr b, Or.inr (Or.inr hz)⟩)
        · exact Or.inr (Or.inl b)
  · by_cases h7 : q = 7
    · subst h7
      by_cases a : 7 ∣ padicValNat 2 m + 1
      · refine h4 m 7 hm hq hq2 hdiv (fun h => by omega) (fun h => by omega) (fun _ => Or.inl a)
      · rcases hq7 rfl with b | b
        · exact absurd b a
        · exact h1 m hm hdiv a b hz
    by_cases h11 : 11 ≤ q
    · by_cases c : q ≠ 31 ∧ q ≠ 127 ∧ ¬ q ∣ padicValNat 2 m + 1 ∧ ((2 * m + 1) % q = 0 ∨ (2 * m + 1) % q = 1)
      · exact h2 m q hm hq h11 c.1 c.2.1 hdiv c.2.2.1 c.2.2.2 hz
      · refine h4 m q hm hq hq2 hdiv (fun h => by omega) (fun h => by omega) (fun _ => ?_)
        by_cases a : q ∣ padicValNat 2 m + 1
        · exact Or.inl a
        rcases hq11 h11 with b | b | b | b
        · exact absurd b a
        · right; right; refine ⟨Or.inl b, ?_⟩
          by_cases d : q = 31
          · exact Or.inl d
          by_cases e : q = 127
          · exact Or.inr (Or.inl e)
          exact absurd ⟨d, e, a, Or.inl b⟩ c
        · right; right; refine ⟨Or.inr b, ?_⟩
          by_cases d : q = 31
          · exact Or.inl d
          by_cases e : q = 127
          · exact Or.inr (Or.inl e)
          exact absurd ⟨d, e, a, Or.inr b⟩ c
        · exact Or.inr (Or.inl b)
    · refine h4 m q hm hq hq2 hdiv (fun h => ⟨hq3 h, ?_⟩) (fun h => ?_) (fun h => ?_)
      · by_cases a : 18 ∣ padicValNat 2 m + 1
        · exact Or.inl a
        · exact Or.inr (fun b => hE ⟨h, a, b⟩)
      · by_cases a : 5 ∣ padicValNat 2 m + 1
        · exact Or.inl a
        by_cases b : (2 * m + 1) % 5 = 2
        · exact Or.inr (Or.inl b)
        by_cases c : (2 * m + 1) % 5 = 4
        · exact Or.inr (Or.inr c)
        exact absurd ⟨h, a, b, c⟩ hD
      · rcases prime_ge_seven q hq h with b | b
        · exact absurd b h7
        · exact absurd b h11

end OMA.R_oeis_a347928_R1_H4_R1_H2_R1_H2_R1
