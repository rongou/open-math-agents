import OMAReductions.R_Erdos396_erdos_396_R4_H2_R2_H2_R3

/-! Select a smooth tuple and use the carry count to certify divisibility at every offset. -/

namespace OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R3_H2_R1

open Finset
open scoped Classical

/-- Joint smoothness in a dyadic interval. The exponent is fixed before
the scale is chosen, and the length of the tuple is arbitrary. -/
def H1 : Prop := ∀ k u M : ℕ, ∃ X ≥ M, ∃ a ∈ Ico X (2*X),
    ∀ z < k, ∀ p : ℕ, p.Prime → p ∣ a+z+1 → p^u ≤ X

/-- Conditional carry estimate on smooth tuples. With a sufficiently
small smoothness exponent, at most half the candidate starts have a
prime power for which doubling supplies too few carries. -/
def H2 : Prop := ∀ k : ℕ, ∃ u M : ℕ, 0 < u ∧ ∀ X ≥ M,
    let S := (Ico X (2*X)).filter fun a =>
      ∀ z p : ℕ, z < k → p.Prime → p ∣ a+z+1 → p^u ≤ X
    2 * (S.filter fun a => ∃ z ∈ range k, ∃ p ∈ (a+z+1).primeFactors,
      let m := a+z+1
      ((Ico 1 (Nat.log p (2*m)+1)).filter fun j =>
        p^j ≤ m % p^j + m % p^j).card < m.factorization p).card ≤ S.card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R3.H2 := by
  intro smooth carries L _
  refine ⟨1, ?_⟩
  intro N
  let k := L*(N+1)
  obtain ⟨u,M,_,bound⟩ := carries k
  obtain ⟨X,hX,b,hb,hs⟩ := smooth k u M
  specialize bound X hX
  dsimp only at bound
  have hmem : b ∈ (Ico X (2*X)).filter (fun a =>
      ∀ z p : ℕ, z < k → p.Prime → p ∣ a+z+1 → p^u ≤ X) := by
    rw [mem_filter]
    refine ⟨hb, ?_⟩
    exact fun z p hz hp hd => hs z hz p hp hd
  have hpos := card_pos.mpr ⟨b,hmem⟩
  have smaller {x y : ℕ} (h : 2*x ≤ y) (hy : 0 < y) : x < y := by omega
  obtain ⟨a,ha,hgood⟩ := exists_mem_notMem_of_card_lt_card (smaller bound hpos)
  refine ⟨a,N+1,by omega,∅,by simp,?_⟩
  intro z hz _
  dsimp only
  intro p hp hd
  let m := a+z+1
  have hm : m ≠ 0 := by dsimp [m]; omega
  have hdiv : m ∣ m.centralBinom := by
    apply (Nat.factorization_le_iff_dvd hm (Nat.centralBinom_ne_zero _)).mp
    intro q
    by_cases hq : q ∈ m.primeFactors
    · have hprime := (Nat.mem_primeFactors.mp hq).1
      rw [Nat.centralBinom_eq_two_mul_choose, Nat.factorization_choose hprime
        (by omega : m ≤ 2*m) (Nat.lt_succ_self _)]
      apply Nat.le_of_not_gt
      intro h
      apply hgood
      exact mem_filter.mpr ⟨ha,z,mem_range.mpr hz,q,hq,by simpa only [show 2*m-m = m by omega] using h⟩
    · have hzq : m.factorization q = 0 := Finsupp.notMem_support_iff.mp hq
      simp [hzq]
  change p ∣ m / Nat.gcd m m.centralBinom at hd
  rw [Nat.gcd_eq_left hdiv, Nat.div_self (Nat.pos_of_ne_zero hm)] at hd
  exact Nat.le_of_dvd (by decide) hd

end OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R3_H2_R1
