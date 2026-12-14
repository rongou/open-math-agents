import OMAReductions.R_Erdos396_erdos_396_R4_H2_R4_H2_R3

namespace OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R3_H1_R2

open Finset
open scoped Classical

/-- The square of the radical outside the initial primes passes the
central binomial divisibility test on a set of positive upper density. -/
def H1 : Prop := ∀ L : ℕ, ∃ c : ℕ, ∀ A : ℕ, ∃ N > A,
    N < c * ((range N).filter (fun x => ∀ j < L, ∀ p : ℕ, p.Prime →
      L < p → p ∣ x+j+1 → p^2 ∣ x.centralBinom)).card

/-- Failures at repeated prime factors have density zero. For large primes
the square dividing a shift already restricts the count. For bounded primes
one can truncate the shift valuation and count carries at that prime. -/
def H2 : Prop := ∀ L c : ℕ, ∃ A : ℕ, ∀ N > A,
    c * ((range N).filter (fun x => ∃ j < L, ∃ p : ℕ, p.Prime ∧ L < p ∧
      2 ≤ (x+j+1).factorization p ∧
      x.centralBinom.factorization p < 2 * (x+j+1).factorization p)).card ≤ N

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R3.H1 := by
  classical
  intro hr he L
  obtain ⟨c, hc⟩ := hr L
  refine ⟨2*c, fun A => ?_⟩
  obtain ⟨B, hB⟩ := he L (2*c)
  obtain ⟨N, hN, hcount⟩ := hc (max A B)
  specialize hB N (lt_of_le_of_lt (le_max_right _ _) hN)
  refine ⟨N, lt_of_le_of_lt (le_max_left _ _) hN, ?_⟩
  let good := (range N).filter (fun x => ∀ j < L, ∀ p : ℕ, p.Prime → L < p →
    2 * (x+j+1).factorization p ≤ x.centralBinom.factorization p)
  let bad := (range N).filter (fun x => ∃ j < L, ∃ p : ℕ, p.Prime ∧ L < p ∧
    2 ≤ (x+j+1).factorization p ∧
    x.centralBinom.factorization p < 2 * (x+j+1).factorization p)
  have sub : (range N).filter (fun x => ∀ j < L, ∀ p : ℕ, p.Prime →
      L < p → p ∣ x+j+1 → p^2 ∣ x.centralBinom) ⊆ good ∪ bad := by
    intro x hx
    obtain ⟨hx, hs⟩ := mem_filter.mp hx
    apply mem_union.mpr
    by_cases hb : x ∈ bad
    · exact Or.inr hb
    left
    apply mem_filter.mpr
    refine ⟨hx, fun j hj p hp hL => ?_⟩
    by_contra! hf
    have hd : p ∣ x+j+1 := by
      by_contra hn
      rw [Nat.factorization_eq_zero_of_not_dvd hn] at hf
      omega
    have hv := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero x)).mp
      (hs j hj p hp hL hd)
    exact hb (mem_filter.mpr ⟨hx, j, hj, p, hp, hL, by omega, hf⟩)
  have h := (card_le_card sub).trans (card_union_le good bad)
  have hh := lt_of_lt_of_le hcount (Nat.mul_le_mul_left c h)
  rw [Nat.mul_add] at hh
  change 2*c*bad.card ≤ N at hB
  change N < 2*c*good.card
  simp only [Nat.mul_assoc] at hB ⊢
  omega

end OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R3_H1_R2
