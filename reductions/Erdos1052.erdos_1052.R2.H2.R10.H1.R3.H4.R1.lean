import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H4_R1

/-- Away from the exceptional prime 257, the cofactor has primitive
prime divisors only. Their order for base two is 16 times r. -/
def H1 : Prop :=
  ∀ r F : ℕ, r.Prime → 257 < r → 257 * F = 2^(8*r)+1 →
    ∀ p ∈ F.primeFactors, 16*r ∣ p-1

/-- Finiteness for the residual balance after removing the fixed support
and the chain from 257 through 43 to 11. -/
def H2 : Prop :=
  {r : ℕ | r.Prime ∧ 257 < r ∧ ∃ F : ℕ, ∃ T : Finset ℕ,
    257*F = 2^(8*r)+1 ∧ (∀ p ∈ F.primeFactors, 16*r ∣ p-1) ∧
    (∀ p ∈ T, p.Prime ∧ p ∉ ({2,3,5,11,19,23,43,137,139,151,257,547,4831,9661} : Finset ℕ)) ∧
    F*2^25*(∏ p ∈ T, (p+1)) = 2^(8*r)*173889*(∏ p ∈ T, p)}.Finite

set_option maxRecDepth 10000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3.H4 := by
  intro order fin
  apply ((Set.finite_Iic (8*257 : ℕ)).union (fin.image (fun r => 8*r))).subset
  rintro a ⟨⟨r,odd,prime,rfl⟩,ha,S,_,_,hs,E⟩
  by_cases small : r ≤ 257
  · exact Or.inl (show 8*r ≤ 8*257 by omega)
  right
  refine ⟨r,?_,rfl⟩
  have pos : 0 < 8*r := by omega
  obtain ⟨pr,out,bal⟩ := Core42255027.balance_of_test pos hs E
  have good (p : ℕ) (h : p∈S) : p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠139 := by
    have exc := out p h
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at exc
    exact ⟨(pr p h).1,(pr p h).2,exc⟩
  let P := S \ {5,19,23,137,151,547,4831,9661}
  obtain ⟨_,_,rest,bal',ob,_⟩ := Core3139Seed.residual pos good bal
  change (2^(8*r)+1)*2^21*(∏ p ∈ P,(p+1)) = 2^(8*r+1)*1565001*(∏ p ∈ P,p) at bal'
  change (2^(8*r)+1)*(∏ p ∈ P,ordCompl[2](p+1)) = 1565001*(∏ p ∈ P,p) at ob
  have dvd : 257 ∣ 2^(8*r)+1 := by
    rw [pow_mul]
    apply dvd_trans (by decide : 257 ∣ (2:ℕ)^8+1)
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^8 : ℕ) 1
  have force {q : ℕ} (pq : q.Prime) (exc : ¬q ∣ 1565001)
      (hd : q ∣ (2^(8*r)+1)*(∏ p ∈ P,ordCompl[2](p+1))) : q∈P := by
    rw [ob] at hd
    obtain ⟨p,hp,d⟩ := (pq.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp
      ((pq.dvd_mul.mp hd).resolve_left exc)
    rwa [(Nat.prime_dvd_prime_iff_eq pq (rest p hp).1).mp d]
  have shift {p q : ℕ} (m : p∈P) (pq : q.Prime) (exc : ¬q ∣ 1565001)
      (d : q ∣ ordCompl[2](p+1)) : q∈P :=
    force pq exc ((d.trans (Finset.dvd_prod_of_mem (fun p : ℕ => ordCompl[2](p+1)) m)).mul_left _)
  have h257 : 257∈P := force (by decide) (by decide +kernel) (dvd.mul_right _)
  have h43 : 43∈P := shift h257 (by decide) (by decide +kernel) (by decide +kernel)
  have h11 : 11∈P := shift h43 (by decide) (by decide +kernel) (by decide +kernel)
  have sub : ({11,43,257} : Finset ℕ) ⊆ P := by
    simp [Finset.insert_subset_iff,h11,h43,h257]
  obtain ⟨F,hF⟩ := dvd
  refine ⟨prime,by omega,F,P \ {11,43,257},hF.symm,order r F prime (by omega) hF.symm,?_,?_⟩
  · intro p h
    obtain ⟨m,exc⟩ := Finset.mem_sdiff.mp h
    obtain ⟨pp,n2,n3,n139,other⟩ := rest p m
    refine ⟨pp,?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at exc other ⊢
    tauto
  · rw [←Finset.prod_sdiff sub (f:=fun p : ℕ => p+1),
        ←Finset.prod_sdiff sub (f:=fun p : ℕ => p),hF,pow_succ 2 (8*r)] at bal'
    have l : (∏p∈({11,43,257}:Finset ℕ),(p+1)) = 136224 := by decide
    have u : (∏p∈({11,43,257}:Finset ℕ),p) = 121561 := by decide
    rw [l,u] at bal'
    nlinarith only [bal']

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H4_R1
