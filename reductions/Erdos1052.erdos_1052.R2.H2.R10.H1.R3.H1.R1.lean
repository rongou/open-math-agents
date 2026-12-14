import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H1_R1

-- For prime a at least five, the quotient by three has no remaining
-- core factor. Its prime divisors have multiplicative order 2*a for two.
def H1 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), Odd a → a.Prime → 5 ≤ a →
    (∀ p ∈ P, p.Prime) →
    2^a+1 ∣ 1565001*(∏ p ∈ P,p) →
    ∃ U ⊆ P, 2^a+1 = 3*(∏ p ∈ U,p) ∧
      ∀ p ∈ U, 2*a ∣ p-1

-- After cancelling the seed product, only the complement contributes
-- primes on the right. Seed primes still contribute shifted factors.
def H2 : Prop :=
  {a : ℕ | Odd a ∧ a.Prime ∧ 5 ≤ a ∧ ∃ U V : Finset ℕ, Disjoint U V ∧
    (∀ p ∈ U ∪ V, p.Prime ∧ p ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) ∧
    (∀ p ∈ U, 2*a ∣ p-1) ∧
    2^a+1 = 3*(∏ p ∈ U,p) ∧
    3*2^21*(∏ p ∈ U,(p+1))*(∏ p ∈ V,(p+1)) =
      2^(a+1)*1565001*(∏ p ∈ V,p)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3.H1 := by
  intro extract fin
  apply fin.subset
  intro a hw
  obtain ⟨⟨odd,prime⟩,lo,S,_,_,hs,E⟩ := hw
  have pos : 0<a := by omega
  obtain ⟨hp,hout,bal⟩ := Core42255027.balance_of_test pos hs E
  have hps (q : ℕ) (m : q∈S) : q.Prime ∧ q≠2 ∧ q≠3 ∧ q≠139 := by
    have out := hout q m
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at out
    exact ⟨(hp q m).1,(hp q m).2,out⟩
  let P := S \ {5,19,23,137,151,547,4831,9661}
  obtain ⟨_,_,hr,en,eo,_⟩ := Core3139Seed.residual pos hps bal
  obtain ⟨U,sub,seed,order⟩ := extract a P odd prime lo (fun p m => (hr p m).1)
    (eo ▸ dvd_mul_right _ _)
  let V := P \ U
  have dis : Disjoint U V := Finset.disjoint_left.mpr fun _ hu hv => (Finset.mem_sdiff.mp hv).2 hu
  have un : U ∪ V = P := Finset.union_sdiff_of_subset sub
  refine ⟨odd,prime,lo,U,V,dis,?_,order,seed,?_⟩
  · rw [un]
    intro p m
    obtain ⟨pp,h2,h3,h139,hf⟩ := hr p m
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hf ⊢
    tauto
  · change (2^a+1)*2^21*(∏ p ∈ P,(p+1)) = 2^(a+1)*1565001*(∏ p ∈ P,p) at en
    rw [←un,Finset.prod_union dis,Finset.prod_union dis,seed] at en
    have positive : 0 < ∏ p ∈ U,p := Finset.prod_pos fun p m => (hr p (sub m)).1.pos
    apply Nat.eq_of_mul_eq_mul_left positive
    calc
      _ = (3*(∏ p ∈ U,p))*2^21*((∏ p ∈ U,(p+1))*(∏ p ∈ V,(p+1))) := by ring
      _ = _ := en
      _ = _ := by ring

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H1_R1
