import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1_H1_R2

/-- A prime exponent above three supplies a divisor of full order. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → ∃ q k : ℕ, q.Prime ∧ 0 < k ∧
    q = 2*k*p+1 ∧ q ∣ 2^p+1

/-- Finiteness after exchanging a full-order prime for its half-successor. -/
def H2 : Prop :=
  {h : ℕ | 20 ≤ h ∧ h.Prime ∧ (Nat.fermatNumber h).Prime ∧
    ∃ p k c : ℕ, p = 2^h-1 ∧ p.Prime ∧ 0 < k ∧ (2*k*p+1).Prime ∧
      (2*k*p+1)*c = 2^p+1 ∧ ∃ S : Finset ℕ, 2*k*p+1 ∉ S ∧
      (∀ r ∈ S, r.Prime ∧ r ≠ 2 ∧ r ∉ ({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) ∧
      c*(k*p+1)*2^15*(∏ r ∈ S, (r+1)) =
        2^p*19683*(∏ r ∈ S, r)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1.H1 := by
  intro divisor finiteSet
  apply finiteSet.subset
  rintro h ⟨high,hp,mp,fp,T,good,bal⟩
  let p := 2^h-1
  have lower := Nat.pow_le_pow_right (by decide : 0 < 2) high
  have large : 3 < p := by dsimp [p]; omega
  obtain ⟨q,k,qp,kpos,shape,dvdSource⟩ := divisor p mp large
  have qlarge : 3 < q := by nlinarith [Nat.mul_le_mul_right p (show 1 ≤ k by omega)]
  have nq : ¬ q ∣ 19683 := by
    change ¬ q ∣ 3^9
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq qp Nat.prime_three).mp (qp.dvd_of_dvd_pow hd)
    omega
  have ntwo : ¬ q ∣ 2^(2^h) := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp (qp.dvd_of_dvd_pow hd)
    omega
  change (2^p+1)*2^15*(∏ r ∈ T, (r+1)) = _ at bal
  have d := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dvdSource (2^15)) (∏ r ∈ T, (r+1))
  rw [bal] at d
  have prodD := (qp.dvd_mul.mp d).resolve_left (fun hd => (qp.dvd_mul.mp hd).elim ntwo nq)
  obtain ⟨r,hr,dr⟩ := (qp.prime.dvd_finsetProd_iff (fun r : ℕ => r)).mp prodD
  have mem : q ∈ T := ((Nat.prime_dvd_prime_iff_eq qp (good r hr).1).mp dr).symm ▸ hr
  obtain ⟨c,fac⟩ := dvdSource
  refine ⟨high,hp,fp,p,k,c,rfl,mp,kpos,shape ▸ qp,shape ▸ fac.symm,T.erase q,?_,?_,?_⟩
  · rw [← shape]
    exact Finset.notMem_erase _ _
  · exact fun r hr => good r (Finset.mem_of_mem_erase hr)
  · have pred : p+1 = 2^h := by dsimp [p]; omega
    rw [← Finset.mul_prod_erase T (fun r : ℕ => r+1) mem,
      ← Finset.mul_prod_erase T (fun r : ℕ => r) mem, fac, ← pred, pow_succ] at bal
    have shift : q+1 = 2*(k*p+1) := by rw [shape]; ring
    rw [shift] at bal
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2*q by omega)
    linear_combination bal

end OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1_H1_R2
