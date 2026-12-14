import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R1_H3_R1
import Mathlib

/-!
# Outside witnesses for ramified successors

For a counted prime p, choose the least prime factor q of n with
2*p dividing q-1. A primitive divisor supplies a witness. Group the
counted primes by their chosen q. The product of each group divides
(q-1)/2. After multiplying, the counted primes cancel, leaving a
lower bound for the product of the chosen witnesses outside the set.
-/

-- Credit: @cfopuser
-- Uses: #48074, #83487 and desk notes #315380, #334206.

open scoped BigOperators

/-! Odd-shift primitive divisor theorem extracted from public reduction #83487.
Its cyclotomic proof is credited there to merged Erdos1052.erdos_1052.R2.H1.R3.H1.R4. -/

namespace OMA.RamifiedPrimitiveCharges
open Finset Polynomial
open scoped Classical BigOperators

private theorem root_of_factor {p k z : ℕ} (hp : p.Prime)
    (hd : p ∣ (eval (z : ℤ) (cyclotomic k ℤ)).natAbs) :
    IsRoot (cyclotomic k (ZMod p)) (z : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcast : (z : ZMod p) = Int.castRingHom (ZMod p) (z : ℤ) := by simp
  rw [IsRoot.def, ← map_cyclotomic_int k (ZMod p), eval_map, hcast,
    eval₂_hom, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
  apply Int.dvd_natAbs.1
  exact_mod_cast hd

private theorem double_cyclo_dvd {d z : ℕ} (hd : 0 < d) (hz : 1 < z) :
    (eval (z : ℤ) (cyclotomic (2*d) ℤ)).natAbs ∣ z^d+1 := by
  have hmem : d ∈ (2*d).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨dvd_mul_left _ _,by omega⟩
  have h := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmem
  have h' := map_dvd (evalRingHom (z : ℤ)) h
  simp only [map_mul,map_sub,map_pow,map_one,coe_evalRingHom,eval_X] at h'
  have hz' : (1:ℤ) < z := by exact_mod_cast hz
  have hne : (z : ℤ)^d - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (one_lt_pow₀ hz' hd.ne'))
  have he : (z : ℤ)^(2*d)-1 = ((z:ℤ)^d-1)*((z:ℤ)^d+1) := by rw [mul_comm 2 d,pow_mul]; ring
  rw [he] at h'
  have hv := (mul_dvd_mul_iff_left hne).mp h'
  have heval : (z : ℤ)^d + 1 = ((z^d+1 : ℕ) : ℤ) := by push_cast; rfl
  rw [heval] at hv
  exact Int.natAbs_dvd_natAbs.mpr hv

private theorem odd_factor {z d : ℕ} (hz : 3 ≤ z) (hzodd : Odd z) (hd : 1 < d) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ (eval (z : ℤ) (cyclotomic (2*d) ℤ)).natAbs := by
  let v := (eval (z : ℤ) (cyclotomic (2*d) ℤ)).natAbs
  have hv : 2 < v := by
    have h := sub_one_lt_natAbs_cyclotomic_eval (n := 2*d) (q := z) (by omega) (by omega)
    dsimp [v]
    omega
  by_cases ht : 2 ∣ v
  · have evenD : Even d := by
      by_contra h
      have ho : Odd d := Nat.not_even_iff_odd.mp h
      obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd hd.ne'
      have hr2 : r ≠ 2 := fun he => (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (he ▸ hrd))
      have hnot {q : ℕ} (hq : q.Prime) (k : ℕ) : q^k ≠ 2*d := by
        intro he
        have h2 : 2 ∣ q^k := he ▸ dvd_mul_right 2 d
        have hq2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp (Nat.prime_two.dvd_of_dvd_pow h2)
        have hdr : r ∣ q^k := he ▸ hrd.mul_left 2
        have hqr := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hdr)
        omega
      have hroot := root_of_factor Nat.prime_two ht
      have hz1 : (z : ZMod 2) = 1 := by
        rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
        exact Nat.odd_iff.mp hzodd
      rw [hz1, IsRoot.def,eval_one_cyclotomic_not_prime_pow hnot] at hroot
      exact one_ne_zero hroot
    obtain ⟨k,hk⟩ := evenD
    have he : z^d % 4 = 1 := by
      have hz2 : z^2 %4=1 := by obtain ⟨j,hj⟩ := hzodd; rw [hj]; ring_nf; omega
      rw [hk, ← two_mul, pow_mul,Nat.pow_mod,hz2,one_pow]; decide
    have hno : ¬4 ∣ v := fun he' => by
      have h4 := he'.trans (double_cyclo_dvd (d := d) (z := z) (by omega) (by omega))
      omega
    obtain ⟨w,hw⟩ := ht
    obtain ⟨p,hp,hdw⟩ := Nat.exists_prime_and_dvd (show w ≠ 1 by omega)
    have hdv : p ∣ v := hw ▸ hdw.mul_left 2
    refine ⟨p,hp,?_,hdv⟩
    rintro rfl
    exact hno (by omega)
  · obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd (show v ≠ 1 by omega)
    exact ⟨p,hp,fun h => ht (h ▸ hp'), hp'⟩

private theorem cyclo_order {z N p : ℕ} (hp : p.Prime) (hN : N≠0)
    (hd : p ∣ (eval (z : ℤ) (cyclotomic N ℤ)).natAbs) :
    orderOf (z : ZMod p) = ordCompl[p] N := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero ((ordCompl[p] N : ℕ) : ZMod p) := NeZero.of_not_dvd _ (Nat.not_dvd_ordCompl hp hN)
  have h := root_of_factor hp hd
  have eq : p^N.factorization p * ordCompl[p] N = N := Nat.ordProj_mul_ordCompl_eq_self N p
  have hr := (isRoot_cyclotomic_prime_pow_mul_iff_of_charP (R:=ZMod p)
    (p:=p) (k:=N.factorization p) (m:=ordCompl[p] N) (μ:=(z:ZMod p))).mp (by rw [eq]; exact h)
  exact hr.eq_orderOf.symm

private theorem other_index_prime {z N p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : r≠p)
    (hN : N≠0) (hpz : ¬p∣z) (hd : p∣(eval (z:ℤ) (cyclotomic N ℤ)).natAbs) (hrN : r∣N) :
    r<p := by
  let : Fact p.Prime := ⟨hp⟩
  have hv := Nat.dvd_ordCompl_of_dvd_not_dvd (p:=p) hrN
    (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hr).mp h).symm)
  rw [← cyclo_order hp hN hd] at hv
  have hpm : orderOf (z : ZMod p) ∣ p-1 := ZMod.orderOf_dvd_card_sub_one
    (mt (CharP.cast_eq_zero_iff _ _ _).1 hpz)
  have le := Nat.le_of_dvd (show 0 < p-1 by have := hp.two_le; omega) (hv.trans hpm)
  omega

private theorem exceptional_once {z N p : ℕ} (hz : 1<z) (hN : 0<N)
    (hp : p.Prime) (ho : Odd p) (hpN : p∣N)
    (hd : p∣(eval (z:ℤ) (cyclotomic N ℤ)).natAbs) :
    ((eval (z:ℤ) (cyclotomic N ℤ)).natAbs).factorization p ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let k := N/p
  have keq : k*p=N := Nat.div_mul_cancel hpN
  have hk : 0<k := Nat.div_pos (Nat.le_of_dvd hN hpN) hp.pos
  have hklt : k<N := by rw [←keq]; exact lt_mul_of_one_lt_right hk hp.one_lt
  have hkdiv : k∣N := keq ▸ dvd_mul_right k p
  let x := z^k
  have hx : 1<x := one_lt_pow₀ hz hk.ne'
  have horder : orderOf (z:ZMod p) ∣ k := by
    rw [cyclo_order hp hN.ne' hd,← Nat.ordCompl_div_of_dvd hp hpN]
    exact Nat.ordCompl_dvd _ _
  have hxg : (x:ZMod p)=1 := by simpa [x] using (orderOf_dvd_iff_pow_eq_one.mp horder)
  have hsub : p∣x-1 := (ZMod.natCast_eq_zero_iff _ _).mp (by rw [Nat.cast_sub hx.le,Nat.cast_one,hxg,sub_self])
  have hxn : ¬ p∣x := fun h => by
    have := (ZMod.natCast_eq_zero_iff _ _).mpr h
    exact one_ne_zero (hxg ▸ this)
  have val := padicValNat.pow_sub_pow ho hx hsub hxn (n:=p) hp.ne_zero
  rw [one_pow,padicValNat_self] at val
  have D := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
    (Nat.mem_properDivisors.mpr ⟨hkdiv,hklt⟩)
  have E := map_dvd (evalRingHom (z:ℤ)) D
  simp only [map_mul,map_sub,map_pow,map_one,coe_evalRingHom,eval_X] at E
  have ex1 : (z:ℤ)^k-1=((x-1:ℕ):ℤ) := by rw [Nat.cast_sub hx.le]; push_cast; rfl
  have ex2 : (z:ℤ)^N-1=((x^p-1:ℕ):ℤ) := by
    rw [Nat.cast_sub (one_le_pow₀ hx.le),Nat.cast_one,←keq,pow_mul]
    push_cast
    rfl
  rw [ex1,ex2] at E
  have dd := Int.natAbs_dvd_natAbs.mpr E
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at dd
  let V := (eval (z:ℤ) (cyclotomic N ℤ)).natAbs
  have vpos : V≠0 := by
    have le := sub_one_lt_natAbs_cyclotomic_eval (n:=N) (q:=z) (by omega : 1<N) (by omega)
    change z-1<V at le; omega
  have xn : x^p-1≠0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ hx hp.ne_zero)
  have g := (Nat.factorization_le_iff_dvd (mul_ne_zero (Nat.sub_ne_zero_of_lt hx) vpos) xn).mpr dd p
  rw [Nat.factorization_mul (Nat.sub_ne_zero_of_lt hx) vpos,Finsupp.add_apply] at g
  rw [Nat.factorization_def _ hp,Nat.factorization_def (x^p-1) hp,val] at g
  change V.factorization p ≤ 1
  omega

/-- Bang's primitive-divisor theorem in the odd-base, even-index range required here. -/
theorem primitive_odd_shift {z e : ℕ} (hz : 3≤z) (ho : Odd z) (he : 2≤e) :
    ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p∣z^e+1 ∧ orderOf (z : ZMod p)=2*e := by
  let N := 2*e
  let V := (eval (z:ℤ) (cyclotomic N ℤ)).natAbs
  have hN : 1<N := by dsimp [N]; omega
  have hD : V∣z^e+1 := double_cyclo_dvd (by omega) (by omega)
  have nz (p : ℕ) (hp : p.Prime) (hd : p∣V) : ¬p∣z := by
    intro hpz
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow hpz (by omega : e≠0))).mpr (hd.trans hD))
  by_contra! bad
  have all (p : ℕ) (hp : p.Prime) (hd : p∣V) : p∣N := by
    by_contra hpN
    have hp2 : p≠2 := fun eq => hpN (eq ▸ dvd_mul_right 2 e)
    have o := cyclo_order hp hN.ne_zero hd
    rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ hp).mpr (Or.inr hpN)] at o
    exact bad p hp hp2 (hd.trans hD) o
  obtain ⟨r,hr,hr2,hrd⟩ := odd_factor hz ho (by omega : 1<e)
  have rV : r∣V := hrd
  have rn := all r hr rV
  have uniq (p : ℕ) (hp : p.Prime) (hpV : p∣V) : p=r := by
    by_contra ne
    have a := other_index_prime hp hr (Ne.symm ne) hN.ne_zero (nz _ hp hpV) hpV rn
    have b := other_index_prime hr hp ne hN.ne_zero (nz _ hr rV) rV (all p hp hpV)
    omega
  have once := exceptional_once (by omega : 1<z) hN.le hr (hr.odd_of_ne_two hr2) rn rV
  have hb := sub_one_pow_totient_lt_natAbs_cyclotomic_eval (q:=z) hN (by omega)
  change (z-1)^N.totient<V at hb
  have v0 : V≠0 := by omega
  have dv : V∣r := by
    rw [← Nat.factorization_le_iff_dvd v0 hr.ne_zero]
    intro p
    by_cases hp : p.Prime
    · by_cases h : p∣V
      · rw [uniq p hp h,hr.factorization_self]; exact once
      · rw [Nat.factorization_eq_zero_of_not_dvd h]; exact Nat.zero_le _
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have t := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd rn)
  rw [Nat.totient_prime hr] at t
  have A : r ≤ 2^(r-1) := by have := (r-1).lt_two_pow_self; have := hr.pos; omega
  have B : 2^(r-1) ≤ (z-1)^N.totient :=
    (Nat.pow_le_pow_right (by decide : 0<2) t).trans (Nat.pow_le_pow_left (by omega) _)
  have := Nat.le_of_dvd hr.pos dv
  omega

end OMA.RamifiedPrimitiveCharges

/-! Append after the public cyclotomic lemma in lease41-primitive-odd-shift.lean.
`order_witness` follows the exact public proof in #83487. -/

namespace OMA.RamifiedPrimitiveCharges
open scoped Classical BigOperators

private theorem odd_component {n z a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) (cop : a.Coprime 2) (dvd : a ∣ z^(n.factorization z)+1) :
    a ∣ n := by
  have component := Finset.dvd_prod_of_mem (fun x : ℕ => 1+x^(n.factorization x)) hz
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, Nat.add_comm 1] at component
  exact cop.dvd_of_dvd_mul_left (dvd.trans component)

private theorem order_witness {n z p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) (z3 : 3 ≤ z) (zo : Odd z) (large : 2 ≤ d)
    (pd : p ∣ d) (liftD : z^d+1 ∣ z^(n.factorization z)+1) :
    ∃ q ∈ n.primeFactors, orderOf (z : ZMod q) = 2*d ∧ 2*p ∣ q-1 := by
  obtain ⟨q,qp,q2,factor,ord⟩ := primitive_odd_shift z3 zo large
  have cop := (Nat.coprime_primes qp Nat.prime_two).mpr q2
  have qn := odd_component hn hz cop (factor.trans liftD)
  letI : Fact q.Prime := ⟨qp⟩
  have nz : ¬ q ∣ z := by
    intro dz
    exact qp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow dz (by omega : d ≠ 0))).mpr factor)
  have groupOrder : orderOf (z : ZMod q) ∣ q-1 :=
    ZMod.orderOf_dvd_card_sub_one (mt (CharP.cast_eq_zero_iff _ _ _).1 nz)
  rw [ord] at groupOrder
  exact ⟨q, Nat.mem_primeFactors.mpr ⟨qp,qn,hn.2.ne'⟩, ord,
    (Nat.mul_dvd_mul_left 2 pd).trans groupOrder⟩


/-- Every ramified successor has an odd-support outlet in its primitive order class. -/
theorem ramified_outlet {n z p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) (hz3 : 3 ≤ z) (hzOdd : Odd z)
    (hExp : 2 ≤ n.factorization z) (hp : p ∣ n.factorization z) :
    ∃ q ∈ n.primeFactors, 2 * p ∣ q - 1 := by
  obtain ⟨q, hq, _, hd⟩ := order_witness hn hz hz3 hzOdd hExp hp dvd_rfl
  exact ⟨q, hq, hd⟩

/-- The repeated-support formulation of the same outlet. -/
theorem ramified_outlet_of_mem {n z p : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (hz : z ∈ S) (hp : p ∣ n.factorization z) :
    ∃ q ∈ n.primeFactors, 2 * p ∣ q - 1 := by
  obtain ⟨hzP, hz2, hzSq⟩ := (hS z).mp hz
  have hzn : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hzP, (dvd_pow_self z (by decide : (2 : ℕ) ≠ 0)).trans hzSq, hn.2.ne'⟩
  exact ramified_outlet hn hzn (by have := hzP.two_le; omega) (hzP.odd_of_ne_two hz2)
    ((hzP.pow_dvd_iff_le_factorization hn.2.ne').mp hzSq) hp

end OMA.RamifiedPrimitiveCharges

open scoped BigOperators

namespace OMA.Lease41Witness

private theorem prime_subset_prod_dvd {S : Finset ℕ} {m : ℕ} (hm : m ≠ 0)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ m) : (∏ p ∈ S, p) ∣ m := by
  have hsub : S ⊆ m.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(hS p hp).1, (hS p hp).2, hm⟩
  have hrad : (∏ p ∈ m.primeFactors, p) ∣ ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hdata := Nat.mem_primeFactors.mp hp
    exact dvd_pow_self p (hdata.1.factorization_pos_of_dvd hm hdata.2.1).ne'
  have hprod : (∏ p ∈ m.primeFactors, p ^ m.factorization p) = m := by
    rw [← Nat.support_factorization]
    exact Nat.factorization_prod_pow_eq_self hm
  rw [hprod] at hrad
  exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans hrad

/-- Every counted prime chooses a larger congruence witness. The product of
the selected witnesses outside the counted set pays for all counted vertices. -/
theorem outside_witness_product {V P : Finset ℕ} {f : ℕ → ℕ}
    (hV : ∀ p ∈ V, p.Prime ∧ p ≠ 2) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hf : ∀ p ∈ V, f p ∈ P ∧ 2 * p ∣ f p - 1) :
    let W := V.image f \ V
    W ⊆ P \ V ∧ 2 ^ (V.card + W.card) ≤ ∏ q ∈ W, q := by
  classical
  let W := V.image f \ V
  let U := V ∪ W
  have hW : W ⊆ P \ V := by
    intro q hq
    obtain ⟨himg, hnot⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp himg
    exact Finset.mem_sdiff.mpr ⟨(hf p hp).1, hnot⟩
  have hMap (p : ℕ) (hp : p ∈ V) : f p ∈ U := by
    by_cases h : f p ∈ V
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ hp, h⟩)
  have hDis : Disjoint V W := Finset.disjoint_left.mpr fun q hq hqw => (Finset.mem_sdiff.mp hqw).2 hq
  have hLocal (q : ℕ) (hq : q ∈ U) : 2 * (∏ p ∈ V.filter (fun p => f p = q), p) ≤ q := by
    have hqData : q.Prime ∧ q ≠ 2 := by
      rcases Finset.mem_union.mp hq with h | h
      · exact hV q h
      · exact hP q (Finset.mem_sdiff.mp (hW h)).1
    have hq3 : 3 ≤ q := by
      have := hqData.1.two_le
      have := hqData.2
      omega
    let T := V.filter (fun p => f p = q)
    by_cases hT : T.Nonempty
    · have hb : 0 < (q - 1) / 2 := by omega
      have hTdiv (p : ℕ) (hp : p ∈ T) : 2 * p ∣ q - 1 := by
        obtain ⟨hpV, hpq⟩ := Finset.mem_filter.mp hp
        simpa only [hpq] using (hf p hpV).2
      have hprimes (p : ℕ) (hp : p ∈ T) : p.Prime ∧ p ∣ (q - 1) / 2 := by
        refine ⟨(hV p (Finset.mem_filter.mp hp).1).1, ?_⟩
        obtain ⟨k, hk⟩ := hTdiv p hp
        rw [hk, mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < (2 : ℕ))]
        exact dvd_mul_right p k
      have hDp := Nat.le_of_dvd hb (prime_subset_prod_dvd hb.ne' hprimes)
      obtain ⟨p, hpm⟩ := hT
      have hTwo : 2 ∣ q - 1 := (dvd_mul_right 2 p).trans (hTdiv p hpm)
      have hEq := Nat.mod_add_div (q - 1) 2
      rw [Nat.mod_eq_zero_of_dvd hTwo, zero_add] at hEq
      exact (Nat.mul_le_mul_left 2 hDp).trans (by omega)
    · have hempty := Finset.not_nonempty_iff_eq_empty.mp hT
      change 2 * (∏ p ∈ T, p) ≤ q
      rw [hempty, Finset.prod_empty, mul_one]
      omega
  have hFib : (∏ q ∈ U, ∏ p ∈ V.filter (fun p => f p = q), p) = ∏ p ∈ V, p :=
    Finset.prod_fiberwise_of_maps_to (g := f) (t := U) hMap (fun p => p)
  have hBound : (∏ q ∈ U, 2 * (∏ p ∈ V.filter (fun p => f p = q), p)) ≤ ∏ q ∈ U, q :=
    Finset.prod_le_prod' hLocal
  rw [Finset.prod_mul_distrib, Finset.prod_const, hFib] at hBound
  have hCard : U.card = V.card + W.card := Finset.card_union_of_disjoint hDis
  have hProd : (∏ q ∈ U, q) = (∏ q ∈ W, q) * ∏ p ∈ V, p := by
    rw [show U = V ∪ W from rfl, Finset.prod_union hDis, mul_comm]
  rw [hCard, hProd] at hBound
  have hVpos : 0 < ∏ p ∈ V, p := Nat.pos_of_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun p hp => (hV p hp).1.ne_zero)
  refine ⟨hW, ?_⟩
  apply le_of_not_gt
  intro h
  exact (not_lt_of_ge hBound) (Nat.mul_lt_mul_of_pos_right h hVpos)

end OMA.Lease41Witness

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R1_H3_R1_H1_R2

def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    let V := S.biUnion (fun z => (1 + z ^ n.factorization z).primeFactors.filter
      (fun p => p ≠ 2 ∧ p ∣ n.factorization z))
    ∀ f : ℕ → ℕ, (∀ p ∈ V, f p ∈ n.primeFactors ∧ 2 * p ∣ f p - 1 ∧
      ∀ q ∈ n.primeFactors, 2 * p ∣ q - 1 → f p ≤ q) →
    let W := V.image f \ V
    (∏ q ∈ W \ S, q) ≤ K

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    let V := S.biUnion (fun z => (1 + z ^ n.factorization z).primeFactors.filter
      (fun p => p ≠ 2 ∧ p ∣ n.factorization z))
    ∀ f : ℕ → ℕ, (∀ p ∈ V, f p ∈ n.primeFactors ∧ 2 * p ∣ f p - 1 ∧
      ∀ q ∈ n.primeFactors, 2 * p ∣ q - 1 → f p ≤ q) →
    let W := V.image f \ V
    (∏ q ∈ W ∩ S, q) ≤ K

open OMA.RamifiedPrimitiveCharges

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R1_H3_R1.H1 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨B * A, ?_⟩
  intro n hn hSquare S hS hWeight
  let V := S.biUnion (fun z => (1 + z ^ n.factorization z).primeFactors.filter
    (fun p => p ≠ 2 ∧ p ∣ n.factorization z))
  let C (p : ℕ) := n.primeFactors.filter (fun q => 2 * p ∣ q - 1)
  have hCounted {p : ℕ} (hp : p ∈ V) :
      ∃ z ∈ S, p.Prime ∧ p ≠ 2 ∧ p ∣ n.factorization z := by
    obtain ⟨z, hz, hzp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hp, hp2, hpd⟩ := Finset.mem_filter.mp hzp
    exact ⟨z, hz, Nat.prime_of_mem_primeFactors hp, hp2, hpd⟩
  have hPrimeV (p : ℕ) (hp : p ∈ V) : p.Prime ∧ p ≠ 2 := by
    obtain ⟨_, _, hp, hp2, _⟩ := hCounted hp
    exact ⟨hp, hp2⟩
  have hC (p : ℕ) (hp : p ∈ V) : (C p).Nonempty := by
    obtain ⟨z, hz, _, _, hpd⟩ := hCounted hp
    obtain ⟨q, hq, hdiv⟩ := ramified_outlet_of_mem hn hS hz hpd
    exact ⟨q, Finset.mem_filter.mpr ⟨hq, hdiv⟩⟩
  let f (p : ℕ) : ℕ := if hp : p ∈ V then (C p).min' (hC p hp) else 2
  have hChoice (p : ℕ) (hp : p ∈ V) : f p ∈ n.primeFactors ∧ 2 * p ∣ f p - 1 ∧
      ∀ q ∈ n.primeFactors, 2 * p ∣ q - 1 → f p ≤ q := by
    rw [show f p = (C p).min' (hC p hp) by simp [f, hp]]
    obtain ⟨hm, hd⟩ := Finset.mem_filter.mp (Finset.min'_mem (C p) (hC p hp))
    exact ⟨hm, hd, fun q hq hd => Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hq, hd⟩)⟩
  let W := V.image f \ V
  change V.card ≤ B * A
  have hChoiceOdd (p : ℕ) (hp : p ∈ V) : f p ∈ n.primeFactors.erase 2 ∧ 2 * p ∣ f p - 1 := by
    obtain ⟨hm, hd, _⟩ := hChoice p hp
    refine ⟨Finset.mem_erase.mpr ⟨?_, hm⟩, hd⟩
    intro he
    rw [he] at hd
    have hs := Nat.le_of_dvd (by decide : 0 < (2 : ℕ) - 1) hd
    have hPrime := (hPrimeV p hp).1.two_le
    omega
  have hOddPrime (p : ℕ) (hp : p ∈ n.primeFactors.erase 2) : p.Prime ∧ p ≠ 2 := by
    obtain ⟨h2, hm⟩ := Finset.mem_erase.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hm, h2⟩
  have hProd : (∏ q ∈ W, q) ≤ B * A := by
    have hDis : Disjoint (W ∩ S) (W \ S) := Finset.disjoint_left.mpr fun q hq hq' =>
      (Finset.mem_sdiff.mp hq').2 (Finset.mem_inter.mp hq).2
    have hCover : (W ∩ S) ∪ (W \ S) = W := by
      ext q
      constructor
      · intro hq
        rcases Finset.mem_union.mp hq with hq | hq
        · exact (Finset.mem_inter.mp hq).1
        · exact (Finset.mem_sdiff.mp hq).1
      · intro hq
        by_cases hs : q ∈ S
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hq, hs⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hq, hs⟩)
    rw [← hCover, Finset.prod_union hDis]
    exact Nat.mul_le_mul (hB n hn hSquare S hS hWeight f hChoice)
      (hA n hn hSquare S hS hWeight f hChoice)
  have hOutside := (OMA.Lease41Witness.outside_witness_product hPrimeV hOddPrime hChoiceOdd).2
  have hFirst : V.card ≤ (2 : ℕ) ^ V.card := by
    exact Nat.le_of_lt (by apply Nat.lt_two_pow_self)
  have hSmall : V.card ≤ 2 ^ (V.card + W.card) :=
    hFirst.trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact hSmall.trans (hOutside.trans hProd)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R1_H3_R1_H1_R2
