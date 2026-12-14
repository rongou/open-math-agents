import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2
import Mathlib.NumberTheory.Fermat

/-! Descent at the least prime factor of the Fermat number. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1

/-- After a prime Fermat source is removed, the predecessor exponent
is a Mersenne prime and satisfies the stripped balance in its own right. -/
def H1 : Prop :=
  {h : ℕ | 20 ≤ h ∧ h.Prime ∧ (2^h-1 : ℕ).Prime ∧ (Nat.fermatNumber h).Prime ∧
    ∃ T : Finset ℕ,
      (∀ q ∈ T, q.Prime ∧ q ≠ 2 ∧ q ∉ ({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) ∧
      (2^(2^h-1)+1)*2^15*(∏ q ∈ T, (q+1)) =
        2^(2^h)*19683*(∏ q ∈ T, q)}.Finite

/-- For a composite Fermat source, peel its least prime factor.
The odd part of its successor becomes a new factor in the balance. -/
def H2 : Prop :=
  {h : ℕ | 20 ≤ h ∧ ∃ p c k : ℕ,
    p = (Nat.fermatNumber h).minFac ∧ p.Prime ∧ p ≤ c ∧
    p*c = Nat.fermatNumber h ∧ p = k*2^(h+2)+1 ∧
    ∃ T : Finset ℕ, p ∉ T ∧
      (∀ q ∈ T, q.Prime ∧ q ≠ 2 ∧ q ∉ ({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) ∧
      (c*(k*2^(h+1)+1))*2^15*(∏ q ∈ T, (q+1)) =
        2^(2^h)*19683*(∏ q ∈ T, q)}.Finite

set_option maxRecDepth 6000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2.H3 := by
  intro primeCase compositeCase
  apply ((primeCase.union compositeCase).image (fun h : ℕ => 2^h)).subset
  rintro a ⟨⟨shape,high⟩,low,S,_,_,primes,eqn⟩
  obtain ⟨P,_,good,natBal,oddBal,_⟩ := Core1594323Seed.of_test (by omega : 0<a) primes eqn
  let h := a.factorization 2
  let F := Nat.fermatNumber h
  let p := F.minFac
  have src : 2^a+1 = F := congrArg (fun n : ℕ => 2^n+1) shape
  have pp : p.Prime := Nat.minFac_prime (Nat.fermatNumber_ne_one h)
  have pd : p ∣ F := Nat.minFac_dvd _
  obtain ⟨k,hk⟩ := Nat.fermat_primeFactors_one_lt h p (by change 1<a.factorization 2; omega) pp pd
  have big : 4 ≤ 2^(h+2) := by
    rw [pow_add]
    have := Nat.one_le_two_pow (n := h)
    omega
  have kp : k ≠ 0 := by rintro rfl; simp at hk; exact pp.ne_one hk
  have pl : 3 < p := by nlinarith [Nat.one_le_iff_ne_zero.mpr kp, Nat.mul_le_mul_right (2^(h+2)) (Nat.one_le_iff_ne_zero.mpr kp)]
  have n3 : ¬p∣19683 := by
    change ¬p∣3^9
    exact fun hd => (by omega : p≠3) ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp (pp.dvd_of_dvd_pow hd))
  rw [src] at oddBal natBal
  have dd := dvd_mul_of_dvd_left pd (∏q∈P,ordCompl[2](q+1))
  rw [oddBal] at dd
  obtain ⟨q,hq,dq⟩ := (pp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp ((pp.dvd_mul.mp dd).resolve_left n3)
  have mem : p ∈ P := ((Nat.prime_dvd_prime_iff_eq pp (good q hq).1).mp dq).symm ▸ hq
  let T := P.erase p
  have pg := fun q (hq : q∈T) => good q (Finset.mem_of_mem_erase hq)
  obtain ⟨c,fac⟩ := pd
  rw [← Finset.mul_prod_erase P (fun q : ℕ => q+1) mem,
    ← Finset.mul_prod_erase P (fun q : ℕ => q) mem, fac] at natBal
  have peel : c*(p+1)*2^15*(∏q∈T,(q+1)) = 2^(a+1)*19683*(∏q∈T,q) := by
    apply Nat.eq_of_mul_eq_mul_left pp.pos
    dsimp only [T]
    linear_combination natBal
  refine ⟨h,?_,shape.symm⟩
  by_cases unit : c=1
  · subst c
    simp only [mul_one, one_mul] at fac peel
    have pred : a-1+1=a := by omega
    have back : (2^(a-1)+1)*2^15*(∏q∈T,(q+1)) = 2^a*19683*(∏q∈T,q) := by
      rw [←fac,←src,show 2^a+1+1=2*(2^(a-1)+1) by
        have e := pow_succ (2:ℕ) (a-1)
        rw [pred] at e
        rw [e]; ring,pow_succ (2:ℕ) a] at peel
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
      linear_combination peel
    have evenA : 2∣a := shape ▸ dvd_pow_self _ (by omega)
    have ht : 20 ≤ h := high
    have lower := Nat.pow_le_pow_right (by decide : 0<2) ht
    have small : 14 ≤ a-1 := by change 2^20 ≤ 2^h at lower; change a=2^h at shape; omega
    have simple := fun q (hq : q∈T) => And.intro (pg q hq).1 (pg q hq).2.1
    have back' : (2^(a-1)+1)*2^15*(∏q∈T,(q+1)) =
        2^(a-1+1)*19683*(∏q∈T,q) := by rw [pred]; exact back
    have odd := Core1594323Seed.residual_odd (by omega : 0<a-1) simple back'
    have mass := Core1594323Seed.residual_mass_add_inv_lt (fun q (hq : q∈T) => (pg q hq).1.pos) back'
    have mers := (Core1594323Shape.residual small pg odd (mass.trans_le (by norm_num))).1
      (Nat.odd_iff.mpr (by omega))
    have mp : (2^h-1 : ℕ).Prime := shape ▸ mers
    exact Or.inl ⟨high,Nat.Prime.of_mersenne mp,mp,show F.Prime by rwa [fac],T,pg,shape ▸ back⟩
  · have pc : p ≤ c := Nat.minFac_le_of_dvd (by
        have cf : c ≠ 0 := by rintro rfl; simp at fac; have pos : 2<F := Nat.two_lt_fermatNumber h; omega
        omega) (dvd_of_mul_left_dvd (show p*c∣F from fac ▸ dvd_rfl))
    have shift : p+1=2*(k*2^(h+1)+1) := by rw [hk,pow_succ (2:ℕ) (h+1)]; ring
    rw [shift,pow_succ (2:ℕ) a] at peel
    apply Or.inr
    refine ⟨high,p,c,k,rfl,pp,pc,fac.symm,hk,T,Finset.notMem_erase _ _,pg,?_⟩
    change a=2^h at shape
    rw [←shape]
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    linear_combination peel

end OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1
