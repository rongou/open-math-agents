import OMAReductions.R_Erdos396_erdos_396_R4_H2_R4_H2_R3_H1_R2

namespace OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R3_H1_R2_H2_R1

open Finset
open scoped Classical

/-- Large prime powers of exponent at least two have a small reciprocal
tail, uniformly for a fixed finite collection of shifts. -/
def H1 : Prop := ∀ L c : ℕ, ∃ B A : ℕ, ∀ N > A,
    c * ((range N).filter (fun x => ∃ j < L, ∃ p e : ℕ,
      p.Prime ∧ 2 ≤ e ∧ B < p^e ∧ p^e ∣ x+j+1)).card ≤ N

/-- For any finite range of primes, almost every central binomial
coefficient has at least the prescribed valuation at every such prime. -/
def H2 : Prop := ∀ B k c : ℕ, ∃ A : ℕ, ∀ N > A,
    c * ((range N).filter (fun x => ∃ p ≤ B, p.Prime ∧
      x.centralBinom.factorization p < k)).card ≤ N

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R3_H1_R2.H2 := by
  classical
  intro htail hcarry L c
  obtain ⟨B, A, ha⟩ := htail L (2*c)
  obtain ⟨D, hd⟩ := hcarry B (2*B) (2*c)
  refine ⟨max A D, fun N hN => ?_⟩
  specialize ha N (lt_of_le_of_lt (le_max_left _ _) hN)
  specialize hd N (lt_of_le_of_lt (le_max_right _ _) hN)
  let tail := (range N).filter (fun x => ∃ j < L, ∃ p e : ℕ,
    p.Prime ∧ 2 ≤ e ∧ B < p^e ∧ p^e ∣ x+j+1)
  let low := (range N).filter (fun x => ∃ p ≤ B, p.Prime ∧
    x.centralBinom.factorization p < 2*B)
  apply le_trans (Nat.mul_le_mul_left c (card_le_card (t := tail ∪ low) ?_))
  · have hu := Nat.mul_le_mul_left c (card_union_le tail low)
    rw [Nat.mul_add] at hu
    change 2*c*tail.card ≤ N at ha
    change 2*c*low.card ≤ N at hd
    simp only [Nat.mul_assoc] at ha hd
    omega
  · intro x hx
    obtain ⟨hx, j, hj, p, hp, _, he, hf⟩ := mem_filter.mp hx
    let e := (x+j+1).factorization p
    change 2 ≤ e at he
    change x.centralBinom.factorization p < 2*e at hf
    apply mem_union.mpr
    by_cases ht : B < p^e
    · exact Or.inl (mem_filter.mpr ⟨hx, j, hj, p, e, hp, he, ht,
        (hp.pow_dvd_iff_le_factorization (by omega : x+j+1 ≠ 0)).mpr le_rfl⟩)
    · have hb := le_of_not_gt ht
      have hpB : p ≤ B := (calc
        p = p^1 := (pow_one p).symm
        _ ≤ p^e := Nat.pow_le_pow_right hp.pos (by omega)
        _ ≤ B := hb)
      have heB : e ≤ B := le_trans (Nat.le_of_lt (Nat.lt_pow_self hp.one_lt)) hb
      exact Or.inr (mem_filter.mpr ⟨hx, p, hpB, hp, by omega⟩)

end OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R3_H1_R2_H2_R1
