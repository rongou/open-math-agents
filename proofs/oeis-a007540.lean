import OMAStatements.S_oeis_a007540

-- Ordowski/Resta, OEIS A007540; Lerch's congruence, statement @sntntHb.
-- First formalization @Volkopat (#28231). Incumbent 94e6e6757303b0250ea7afba745a8fc87157a136.
-- Use the square-zero ideal in ZMod (p^2). Instead of the integer
-- Lerch quotient calculation, compare the p-th and (p-1)-th powers
-- of the principal unit minus the Wilson factorial.
open Finset

private theorem linearProduct {R : Type*} [CommRing R] (f : ℕ → R) (s : Finset ℕ)
    (h : ∀ i ∈ s, ∀ j ∈ s, (f i-1)*(f j-1)=0) :
    ∏ i ∈ s, f i = 1+∑ i ∈ s, (f i-1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hz : (f a-1)*(∑ i ∈ s, (f i-1))=0 := by
      rw [mul_sum]
      exact sum_eq_zero fun i hi => h a (mem_insert_self _ _) i (mem_insert_of_mem hi)
    rw [prod_insert ha,sum_insert ha,ih (fun i hi j hj => h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))]
    linear_combination hz

theorem OMA.solution : type_of% @OMA.S_oeis_a007540.main := by
  intro p hp hp2
  let R := ZMod (p^2)
  have hc : (p:R)*(p:R)=0 := by
    change (p:ZMod (p^2))*(p:ZMod (p^2))=0
    rw [← Nat.cast_mul,← pow_two,ZMod.natCast_self]
  let W : R := (p-1).factorial
  have he : Even (p-1) := by obtain ⟨t,ht⟩ := hp.odd_of_ne_two hp2; exact ⟨t,by omega⟩
  have fac : ∀ k ∈ Ico 1 p, ∃ q : R, (k:R)^(p-1)-1=(p:R)*q := by
    intro k hk
    obtain ⟨hl,hu⟩ := mem_Ico.mp hk
    have h := Int.ModEq.pow_card_sub_one_eq_one hp (Nat.isCoprime_iff_coprime.mpr (Nat.coprime_of_lt_prime (by omega) hu hp).symm)
    obtain ⟨q,hq⟩ := Int.modEq_iff_dvd.mp h.symm
    refine ⟨(q:R),?_⟩
    have e := congrArg (Int.castRingHom R) hq
    rw [map_sub,map_pow,map_one,map_mul] at e
    simpa using e
  have H := linearProduct (fun k => (k:R)^(p-1)) (Ico 1 p) (by
    intro i hi j hj
    obtain ⟨x,hx⟩ := fac i hi
    obtain ⟨y,hy⟩ := fac j hj
    rw [hx,hy,show (p:R)*x*((p:R)*y)=(p*p:R)*(x*y) by ring,hc,zero_mul])
  have hprod : (∏ i ∈ Ico 1 p,i)=(p-1).factorial := by
    simpa only [Nat.sub_add_cancel hp.one_le] using prod_Ico_id_eq_factorial (p-1)
  rw [prod_pow,← Nat.cast_prod,hprod] at H
  rw [sum_sub_distrib,sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one,Nat.cast_sub hp.one_le] at H
  have hw : (p:ℤ) ∣ ((p-1).factorial:ℤ)+1 := by
    let : Fact p.Prime := ⟨hp⟩
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [ZMod.wilsons_lemma]
    ring
  obtain ⟨q,hq⟩ := hw
  have hqR := congrArg (Int.castRingHom R) hq
  rw [map_add,map_one,map_mul] at hqR
  have hqR' : W+1=(p:R)*(q:R) := by simpa [W] using hqR
  have hwR : -W-1=(p:R)*(-(q:R)) := by linear_combination -hqR'
  have hsq : (-W-1)*(-W-1)=0 := by
    rw [hwR,show (p:R)*(-(q:R))*((p:R)*(-(q:R)))=(p*p:R)*((q:R)^2) by ring,hc,zero_mul]
  have ht := linearProduct (fun _ => -W) (range p) (by intros; exact hsq)
  rw [prod_const,card_range,sum_const,card_range,nsmul_eq_mul,hwR,← mul_assoc,hc,zero_mul,add_zero] at ht
  have hsign : (-W)^(p-1)=W^(p-1) := he.neg_pow W
  rw [← Nat.cast_pow,← ZMod.intCast_eq_intCast_iff,← ZMod.intCast_eq_intCast_iff]
  push_cast
  change W = -1 ↔ (∑ k ∈ Ico 1 p, (k:R)^(p-1))=(p:R)-1
  simp only [Nat.cast_one] at H
  change W^(p-1)=1+((∑ k ∈ Ico 1 p, (k:R)^(p-1))-((p:R)-1)) at H
  constructor
  · intro e
    rw [e,he.neg_one_pow] at H
    linear_combination -H
  · intro e
    rw [e,sub_self,add_zero,← hsign] at H
    have ep : (-W)^p=(-W)^(p-1)*(-W) := by
      exact (congrArg (fun n : ℕ => (-W)^n) (Nat.sub_add_cancel hp.one_le).symm).trans (pow_succ _ _)
    rw [ep,H,one_mul] at ht
    linear_combination -ht
