import OMAReductions.R_Erdos396_erdos_396_R4_H2_R4_H2_R3

namespace OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R3_H1_R1

open Finset
open scoped Classical

/-- Simultaneous two-carry condition, independent of prime multiplicities. -/
def H1 : Prop := ∀ L : ℕ, ∃ c : ℕ, ∀ A : ℕ, ∃ N > A,
    N < c * ((range N).filter (fun x => ∀ j < L, ∀ p : ℕ, p.Prime → L < p →
      p ∣ x+j+1 → p^2 ∣ x.centralBinom)).card

/-- Failures at repeated prime factors have density zero. For bounded primes
this is a fixed-prime carry estimate. The tail is bounded by counting
multiples of prime squares in each shift. -/
def H2 : Prop := ∀ L d : ℕ, ∃ A : ℕ, ∀ N > A,
    d * ((range N).filter (fun x => ∃ j < L, ∃ p : ℕ, p.Prime ∧
      2 ≤ (x+j+1).factorization p ∧
      x.centralBinom.factorization p < 2 * (x+j+1).factorization p)).card ≤ N

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R3.H1 := by
  classical
  intro hs he L
  obtain ⟨c, hc⟩ := hs L
  refine ⟨2*c, fun A => ?_⟩
  obtain ⟨B, hB⟩ := he L (2*c)
  obtain ⟨N, hN, hm⟩ := hc (max A B)
  refine ⟨N, by omega, ?_⟩
  specialize hB N (by omega)
  let S := (range N).filter (fun x => ∀ j < L, ∀ p : ℕ, p.Prime → L < p →
    p ∣ x+j+1 → p^2 ∣ x.centralBinom)
  let E := (range N).filter (fun x => ∃ j < L, ∃ p : ℕ, p.Prime ∧
    2 ≤ (x+j+1).factorization p ∧
    x.centralBinom.factorization p < 2 * (x+j+1).factorization p)
  let G := (range N).filter (fun x => ∀ j < L, ∀ p : ℕ, p.Prime → L < p →
    2 * (x+j+1).factorization p ≤ x.centralBinom.factorization p)
  change N < c*S.card at hm
  change 2*c*E.card ≤ N at hB
  change N < 2*c*G.card
  have hsub : S ⊆ G ∪ E := by
    intro x hx
    obtain ⟨hr, h⟩ := mem_filter.mp hx
    by_cases hxE : x ∈ E
    · exact mem_union_right _ hxE
    apply mem_union_left
    apply mem_filter.mpr
    refine ⟨hr, ?_⟩
    intro j hj p hp hL
    by_contra! hf
    apply hxE
    apply mem_filter.mpr
    refine ⟨hr, j, hj, p, hp, ?_, hf⟩
    by_contra! hv
    have hd : p ∣ x+j+1 := by
      by_contra hnd
      rw [Nat.factorization_eq_zero_of_not_dvd hnd] at hf
      omega
    have htwo := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero x)).mp
      (h j hj p hp hL hd)
    omega
  have hh := Nat.mul_le_mul_left c ((card_le_card hsub).trans (card_union_le G E))
  rw [Nat.mul_add] at hh
  rw [Nat.mul_assoc] at hB ⊢
  omega

end OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R3_H1_R1
