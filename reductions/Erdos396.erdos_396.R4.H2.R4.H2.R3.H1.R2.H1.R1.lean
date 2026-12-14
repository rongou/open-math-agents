import OMAReductions.R_Erdos396_erdos_396_R4_H2_R4_H2_R3_H1_R2

namespace OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R3_H1_R2_H1_R1

open Finset
open scoped Classical

/-- Positive upper density for a carry above the units digit at each large divisor. -/
def H1 : Prop := ∀ L : ℕ, ∃ c : ℕ, ∀ A : ℕ, ∃ N > A,
    N < c * ((range N).filter (fun x => ∀ j < L, ∀ p : ℕ, p.Prime →
      2*L < p → p ∣ x+j+1 → ∃ k ≥ 2, p^k ≤ 2*(x % p^k))).card

/-- Almost every central binomial coefficient contains the squares of all
primes up to any fixed bound. -/
def H2 : Prop := ∀ B c : ℕ, ∃ A : ℕ, ∀ N > A,
    c * ((range N).filter (fun x => ∃ p ≤ B, Nat.Prime p ∧
      ¬ p^2 ∣ x.centralBinom)).card ≤ N

/-- The divisor of the shift forces the units carry. A higher carry then
gives the second factor of the prime by Kummer's theorem. -/
def H3 : Prop := ∀ x d p : ℕ, p.Prime → 0 < d → 2*d < p → p ∣ x+d →
    (∃ k ≥ 2, p^k ≤ 2*(x % p^k)) → p^2 ∣ x.centralBinom

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R3_H1_R2.H1 := by
  classical
  intro hd hb hcarry L
  obtain ⟨c, hc⟩ := hd L
  refine ⟨2*c, fun A => ?_⟩
  obtain ⟨T, hT⟩ := hb (2*L) (2*c)
  obtain ⟨N, hN, hcount⟩ := hc (max A T)
  specialize hT N (lt_of_le_of_lt (le_max_right _ _) hN)
  refine ⟨N, lt_of_le_of_lt (le_max_left _ _) hN, ?_⟩
  let good := (range N).filter (fun x => ∀ j < L, ∀ p : ℕ, p.Prime →
    L < p → p ∣ x+j+1 → p^2 ∣ x.centralBinom)
  let bad := (range N).filter (fun x => ∃ p ≤ 2*L, Nat.Prime p ∧
    ¬ p^2 ∣ x.centralBinom)
  have sub : (range N).filter (fun x => ∀ j < L, ∀ p : ℕ, p.Prime →
      2*L < p → p ∣ x+j+1 → ∃ k ≥ 2, p^k ≤ 2*(x % p^k)) ⊆ good ∪ bad := by
    intro x hx
    obtain ⟨hx, hs⟩ := mem_filter.mp hx
    apply mem_union.mpr
    by_cases he : x ∈ bad
    · exact Or.inr he
    left
    refine mem_filter.mpr ⟨hx, fun j hj p hp _ hdiv => ?_⟩
    by_cases hl : 2*L < p
    · exact hcarry x (j+1) p hp (by omega) (by omega)
        (by simpa only [Nat.add_assoc] using hdiv) (hs j hj p hp hl hdiv)
    · by_contra hn
      exact he (mem_filter.mpr ⟨hx, p, by omega, hp, hn⟩)
  have bound := (card_le_card sub).trans (card_union_le good bad)
  have hh := lt_of_lt_of_le hcount (Nat.mul_le_mul_left c bound)
  rw [Nat.mul_add] at hh
  change 2*c*bad.card ≤ N at hT
  change N < 2*c*good.card
  simp only [Nat.mul_assoc] at hT ⊢
  omega

end OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R3_H1_R2_H1_R1
