import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1_H2_R2

/-- Divisors supported away from two and three come entirely from the
distinct primes in the product. -/
def H1 : Prop :=
  ∀ (c a : ℕ) (T : Finset ℕ), 3 < c.minFac →
    (∀ q ∈ T, q.Prime) → c ∣ 2^a*19683*(∏ q ∈ T, q) →
    ∃ U ⊆ T, (∏ q ∈ U, q) = c

/-- After all Fermat factors cancel, their successors alone contribute
to the numerator and the remaining primes supply the denominator. -/
def H2 : Prop :=
  {h : ℕ | 20 ≤ h ∧ ∃ A B : Finset ℕ, 2 ≤ A.card ∧ Disjoint A B ∧
    (∀ q ∈ A, q.Prime) ∧ (∏ q ∈ A, q) = Nat.fermatNumber h ∧
    (∀ q ∈ B, q.Prime ∧ q ≠ 2 ∧ q ∉ ({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) ∧
    (∏ q ∈ A, (q+1))*2^15*(∏ q ∈ B, (q+1)) =
      2^(2^h+1)*19683*(∏ q ∈ B, q)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1.H2 := by
  intro extract finiteSupport
  apply finiteSupport.subset
  rintro h ⟨high,p,c,k,hp,pr,le,fac,hk,T,out,good,bal⟩
  have cn : c ≠ 1 := by have := pr.two_le; omega
  have kp : 0 < k := by
    by_contra! hz
    have : k = 0 := by omega
    simp [this] at hk
    exact pr.ne_one hk
  have big : 4 ≤ 2^(h+2) := by
    rw [pow_add]
    have := Nat.one_le_two_pow (n := h)
    omega
  have lp : 3 < p := by nlinarith [Nat.mul_le_mul_right (2^(h+2)) kp]
  have cd : c ∣ Nat.fermatNumber h := ⟨p, by rw [← fac, mul_comm]⟩
  have pm : p ≤ c.minFac := hp ▸ Nat.minFac_le_of_dvd
    (Nat.minFac_prime cn).two_le ((Nat.minFac_dvd c).trans cd)
  have dv : c ∣ 2^(2^h)*19683*(∏ q ∈ T, q) := by
    rw [← bal]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  obtain ⟨U,sub,prod⟩ := extract c (2^h) T (lt_of_lt_of_le lp pm) (fun q hq => (good q hq).1) dv
  have nmem : p ∉ U := fun hpU => out (sub hpU)
  have nonempty : U.Nonempty := by
    by_contra! hu
    simp [hu] at prod
    omega
  refine ⟨high,insert p U,T \ U,?_,?_,?_,?_,?_,?_⟩
  · rw [Finset.card_insert_of_notMem nmem]
    have := Finset.card_pos.mpr nonempty
    omega
  · apply Finset.disjoint_left.mpr
    intro q hq hr
    rcases Finset.mem_insert.mp hq with rfl | hm
    · exact out (Finset.mem_sdiff.mp hr).1
    · exact (Finset.mem_sdiff.mp hr).2 hm
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hm
    · exact pr
    · exact (good q (sub hm)).1
  · rwa [Finset.prod_insert nmem,prod]
  · exact fun q hq => good q (Finset.mem_sdiff.mp hq).1
  · have shift : p+1=2*(k*2^(h+1)+1) := by
      rw [hk,pow_succ (2:ℕ) (h+1)]
      ring
    rw [← Finset.prod_sdiff sub (f := fun q : ℕ => q+1),
      ← Finset.prod_sdiff sub (f := fun q : ℕ => q), prod] at bal
    rw [Finset.prod_insert nmem,shift,pow_succ (2:ℕ) (2^h)]
    apply Nat.eq_of_mul_eq_mul_left (lt_of_lt_of_le pr.pos le)
    linear_combination 2 * bal

end OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1_H2_R2
