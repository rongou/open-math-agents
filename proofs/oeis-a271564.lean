import OMAStatements.S_oeis_a271564
import Mathlib

/-!
The proof uses the Chinese remainder theorem to count endpoint pairs and
subtract the pairs with the one remaining intermediate unit. The CRT
count for two offsets follows the approach in the accepted A059861 proof.
-/

namespace OMA.GapSixProof

open OMA.S_oeis_a271564 Finset
open scoped BigOperators

private abbrev UnitsAt (T : Finset ℕ) (m : ℕ) :=
  {x : ZMod m // ∀ j∈T, IsUnit (x+(j : ZMod m))}

private theorem card_mul (T : Finset ℕ) {m n : ℕ} [NeZero m] [NeZero n]
    (cop : m.Coprime n) :
    Nat.card (UnitsAt T (m*n)) = Nat.card (UnitsAt T m)*Nat.card (UnitsAt T n) := by
  let e := ZMod.chineseRemainder cop
  have condition (x : ZMod (m*n)) :
      (∀ j∈T, IsUnit (x+(j : ZMod (m*n)))) ↔
      ((∀ j∈T, IsUnit ((e x).1+(j : ZMod m))) ∧
       (∀ j∈T, IsUnit ((e x).2+(j : ZMod n)))) := by
    have each (j : ℕ) :
        IsUnit (x+(j : ZMod (m*n))) ↔
          IsUnit ((e x).1+(j : ZMod m)) ∧
          IsUnit ((e x).2+(j : ZMod n)) := by
      rw [← isUnit_map_iff e, map_add, map_natCast, Prod.isUnit_iff]
      rfl
    simp only [each, forall_and]
  rw [← Nat.card_prod]
  exact Nat.card_congr ((e.toEquiv.subtypeEquiv condition).trans Equiv.subtypeProdEquivProd)

private theorem card_one (T : Finset ℕ) : Nat.card (UnitsAt T 1)=1 := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have only : (univ.filter (fun x : ZMod 1 => ∀ j∈T,IsUnit (x+(j:ZMod 1))))=univ := by
    ext x
    simp only [mem_filter, mem_univ, true_and, iff_true]
    intro j _
    rw [Subsingleton.elim (x+(j:ZMod 1)) 1]
    exact isUnit_one
  rw [only,card_univ,ZMod.card]

private theorem factprod_pos (S : Finset ℕ) (prime : ∀ p∈S,p.Prime) : 0 < ∏ p∈S,p :=
  prod_pos fun p hp => (prime p hp).pos

private theorem card_product (T S : Finset ℕ) (prime : ∀ p∈S,p.Prime) :
    Nat.card (UnitsAt T (∏ p∈S,p)) = ∏ p∈S,Nat.card (UnitsAt T p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [prod_empty] using card_one T
  | insert p S outside ih =>
    have hp := prime p (mem_insert_self p S)
    have ps (r) (hr : r∈S) := prime r (mem_insert_of_mem hr)
    let : NeZero p := ⟨hp.ne_zero⟩
    let : NeZero (∏ r∈S,r) := ⟨(factprod_pos S ps).ne'⟩
    have cop : p.Coprime (∏ q∈S,q) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hp (ps q hq)).mpr (fun he => outside (he ▸ hq))
    rw [prod_insert outside,prod_insert outside,card_mul T cop,ih ps]

private theorem card_prime (p : ℕ) (T : Finset ℕ) (prime : p.Prime)
    (inj : Set.InjOn (fun j : ℕ => -(j : ZMod p)) T) :
    Nat.card (UnitsAt T p)=p-T.card := by
  classical
  let : Fact p.Prime := ⟨prime⟩
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have same :
      (univ.filter (fun x : ZMod p => ∀ j∈T, IsUnit (x+(j:ZMod p)))) =
        univ \ T.image (fun j : ℕ => -(j : ZMod p)) := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_sdiff,mem_image,isUnit_iff_ne_zero]
    constructor
    · intro all ⟨j,mem,eq⟩
      exact all j mem (by rw [← eq]; ring)
    · intro none j mem zero
      exact none ⟨j,mem,(eq_neg_of_add_eq_zero_left zero).symm⟩
  rw [same,card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card,card_image_of_injOn inj]

private theorem offsets_injective {T : Finset ℕ} (sub : T ⊆ {0,2,4,6}) {p : ℕ}
    (prime : p.Prime) (pBig : 3<p) : Set.InjOn (fun j : ℕ => -(j : ZMod p)) T := by
  have even_le (j : ℕ) (hj : j∈T) : j%2=0 ∧ j ≤ 6 := by
    have cases := sub hj
    simp only [mem_insert,mem_singleton] at cases
    rcases cases with rfl | rfl | rfl | rfl <;> decide
  have cannot {i j : ℕ} (iMem : i∈T) (jMem : j∈T) (lt : i<j)
      (eq : (i : ZMod p)=(j : ZMod p)) : False := by
    have modEq := (ZMod.natCast_eq_natCast_iff _ _ _).mp eq
    have div := (Nat.modEq_iff_dvd' lt.le).mp modEq
    have iParity := even_le i iMem
    have jParity := even_le j jMem
    have eqD : j-i=2*((j-i)/2) := by omega
    rw [eqD] at div
    have q := (prime.odd_of_ne_two (by omega)).coprime_two_right.dvd_of_dvd_mul_left div
    have pv := Nat.le_of_dvd (by omega : 0<(j-i)/2) q
    omega
  intro i hi j hj e
  have eq := neg_injective e
  rcases lt_trichotomy i j with lo | same | high
  · exact (cannot hi hj lo eq).elim
  · exact same
  · exact (cannot hj hi high eq.symm).elim


private def EndpointPair {m : ℕ} (x : ZMod m) : Prop :=
  IsUnit x ∧ IsUnit (x+6)

private def NoMiddle {m : ℕ} (j : ℕ) (x : ZMod m) : Prop :=
  EndpointPair x ∧ ¬ IsUnit (x+(j : ZMod m))

private theorem card_remove_middle (m j : ℕ) [NeZero m] :
    Nat.card {x : ZMod m // NoMiddle j x} =
      Nat.card (UnitsAt {0,6} m) - Nat.card (UnitsAt {0,6,j} m) := by
  classical
  have ends (x : ZMod m) :
      (∀ i∈({0,6} : Finset ℕ), IsUnit (x+(i:ZMod m))) ↔ EndpointPair x := by
    simp [EndpointPair]
  have third (x : ZMod m) :
      (∀ i∈({0,6,j} : Finset ℕ), IsUnit (x+(i:ZMod m))) ↔
      EndpointPair x ∧ IsUnit (x+(j:ZMod m)) := by
    simp [EndpointPair, and_assoc]
  let E : Finset (ZMod m) := univ.filter EndpointPair
  let I : Finset (ZMod m) := univ.filter (fun x => EndpointPair x ∧ IsUnit (x+(j:ZMod m)))
  have sub : I ⊆ E := fun x h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.1⟩
  have remove : univ.filter (NoMiddle j) = E \ I := by
    ext x
    simp only [E,I,mem_filter,mem_sdiff, mem_univ, true_and, NoMiddle]
    tauto
  have eqE : univ.filter (fun x : ZMod m => ∀ i∈({0,6} : Finset ℕ), IsUnit (x+(i:ZMod m)))=E := by
    ext x
    simp only [E,mem_filter,ends]
  have eqI : univ.filter (fun x : ZMod m => ∀ i∈({0,6,j} : Finset ℕ), IsUnit (x+(i:ZMod m)))=I := by
    ext x
    simp only [I,mem_filter,third]
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,remove,card_sdiff_of_subset sub]
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [eqE,eqI]

private theorem units_six (x : ZMod 6) : IsUnit x ↔ x=1 ∨ x=5 := by
  have h := ZMod.val_lt x
  have eq := ZMod.natCast_zmod_val x
  interval_cases v : x.val <;> rw [← eq,ZMod.isUnit_iff_coprime] <;> decide +kernel

private theorem one_middle (j : ℕ) (hj : j∈Icc (1 : ℕ) 5) :
    IsUnit ((1 : ZMod 6)+(j:ZMod 6)) ↔ j=4 := by
  obtain ⟨lower,upper⟩ := mem_Icc.mp hj
  interval_cases j <;> rw [units_six] <;> decide +kernel

private theorem five_middle (j : ℕ) (hj : j∈Icc (1 : ℕ) 5) :
    IsUnit ((5 : ZMod 6)+(j:ZMod 6)) ↔ j=2 := by
  obtain ⟨lower,upper⟩ := mem_Icc.mp hj
  interval_cases j <;> rw [units_six] <;> decide +kernel

private theorem count_split {m : ℕ} [NeZero m] (cop : Nat.Coprime 6 m) :
    Nat.card {x : ZMod (6*m) // IsGapStart x} =
      Nat.card {x : ZMod m // NoMiddle 4 x} + Nat.card {x : ZMod m // NoMiddle 2 x} := by
  classical
  let e := ZMod.chineseRemainder cop
  let filterSplit (x : ZMod 6 × ZMod m) :=
    (x.1=1 ∧ NoMiddle 4 x.2) ∨ (x.1=5 ∧ NoMiddle 2 x.2)
  have condition (x : ZMod (6*m)) : IsGapStart x ↔ filterSplit (e x) := by
    have pair : IsUnit x ↔ IsUnit (e x).1 ∧ IsUnit (e x).2 := by
      rw [← isUnit_map_iff e,Prod.isUnit_iff]
    have atOffset (j : ℕ) :
        IsUnit (x+(j:ZMod (6*m))) ↔
          IsUnit ((e x).1+(j:ZMod 6)) ∧ IsUnit ((e x).2+(j:ZMod m)) := by
      rw [← isUnit_map_iff e, map_add,map_natCast,Prod.isUnit_iff]
      rfl
    have endOffset :
        IsUnit (x+6) ↔ IsUnit (e x).1 ∧ IsUnit ((e x).2+6) := by
      have zero : (6 : ZMod 6)=0 := by decide +kernel
      simpa only [Nat.cast_ofNat,zero,add_zero] using atOffset 6
    rw [IsGapStart,pair,endOffset]
    constructor
    · rintro ⟨⟨unit,first⟩,⟨_,last⟩,between⟩
      rcases (units_six _).mp unit with one | five
      · refine Or.inl ⟨one,⟨first,last⟩,?_⟩
        intro u
        apply between 4 (by decide)
        exact (atOffset 4).mpr ⟨by rw [one]; exact (one_middle 4 (by decide)).mpr rfl,u⟩
      · refine Or.inr ⟨five,⟨first,last⟩,?_⟩
        intro u
        apply between 2 (by decide)
        exact (atOffset 2).mpr ⟨by rw [five]; exact (five_middle 2 (by decide)).mpr rfl,u⟩
    · intro split
      have reverse (r : ZMod 6) (j : ℕ) (xEq : (e x).1=r) (unit : IsUnit r)
          (only : ∀ k∈Icc (1 : ℕ) 5, IsUnit (r+(k:ZMod 6)) → k=j)
          (middle : NoMiddle j (e x).2) :
          (IsUnit (e x).1 ∧ IsUnit (e x).2) ∧
            (IsUnit (e x).1 ∧ IsUnit ((e x).2+6)) ∧
            ∀ k∈Icc (1 : ℕ) 5, ¬ IsUnit (x+(k:ZMod (6*m))) := by
        have hx : IsUnit (e x).1 := xEq ▸ unit
        refine ⟨⟨hx,middle.1.1⟩,⟨hx,middle.1.2⟩,?_⟩
        intro k hk u
        obtain ⟨atSix,atM⟩ := (atOffset k).mp u
        rw [xEq] at atSix
        exact middle.2 (only k hk atSix ▸ atM)
      rcases split with ⟨one,A⟩ | ⟨five,B⟩
      · exact reverse 1 4 one isUnit_one (fun k hk => (one_middle k hk).mp) A
      · exact reverse 5 2 five ((units_six _).mpr (Or.inr rfl)) (fun k hk => (five_middle k hk).mp) B
  rw [Nat.card_congr (e.toEquiv.subtypeEquiv condition)]
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Nat.card_eq_fintype_card,Fintype.card_subtype,
    Nat.card_eq_fintype_card,Fintype.card_subtype]
  let A := univ.filter (NoMiddle 4 : ZMod m → Prop)
  let B := univ.filter (NoMiddle 2 : ZMod m → Prop)
  have selected : univ.filter filterSplit =
      (({1} : Finset (ZMod 6)) ×ˢ A) ∪ (({5} : Finset (ZMod 6)) ×ˢ B) := by
    ext x
    simp only [filterSplit,A,B,mem_filter,mem_univ,true_and,mem_union,mem_product,mem_singleton]
  have disjoint : Disjoint (({1} : Finset (ZMod 6)) ×ˢ A) (({5} : Finset (ZMod 6)) ×ˢ B) := by
    rw [Finset.disjoint_left]
    intro x h1 h5
    have one := mem_singleton.mp (mem_product.mp h1).1
    have five := mem_singleton.mp (mem_product.mp h5).1
    exact (by decide : (1 : ZMod 6) ≠ 5) (one.symm.trans five)
  rw [selected,card_union_of_disjoint disjoint,Finset.card_product,Finset.card_product,card_singleton,card_singleton,
    one_mul,one_mul]

private theorem gap_two : Nat.card {x : ZMod 2 // IsGapStart x}=0 := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have no : (univ.filter (IsGapStart : ZMod 2 → Prop))=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x h
    obtain ⟨unit,_,inside⟩ := (mem_filter.mp h).2
    have noTwo := inside 2 (by decide)
    have eq : ((2:ℕ):ZMod 2)=0 := by decide +kernel
    exact noTwo (by simpa only [eq,add_zero] using unit)
  rw [no,card_empty]

private theorem primorial_split {cutoff : ℕ} (lower : 3 ≤ cutoff) :
    OMA.S_oeis_a271564.primorial cutoff=6*(∏ p∈largerPrimes cutoff,p) := by
  have partition : primesThrough cutoff = {2,3} ∪ largerPrimes cutoff := by
    ext p
    simp only [largerPrimes,mem_union,mem_filter,mem_insert,mem_singleton,
      primesThrough,mem_range]
    constructor
    · rintro ⟨bounded,pr⟩
      by_cases large : 3<p
      · exact Or.inr ⟨⟨bounded,pr⟩,large⟩
      · have lo := pr.two_le
        exact Or.inl (by omega)
    · rintro ((rfl | rfl) | ⟨hp,_⟩)
      · exact ⟨by omega,Nat.prime_two⟩
      · exact ⟨by omega,Nat.prime_three⟩
      · exact hp
  have separate : Disjoint ({2,3} : Finset ℕ) (largerPrimes cutoff) := by
    rw [Finset.disjoint_left]
    intro p hS hT
    have large := (mem_filter.mp hT).2
    simp only [mem_insert,mem_singleton] at hS
    omega
  unfold OMA.S_oeis_a271564.primorial
  rw [partition,prod_union separate]
  congr 1

private theorem large_prime_data {cutoff p : ℕ} (h : p∈largerPrimes cutoff) :
    p.Prime ∧ 3<p := ⟨(mem_filter.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩

private theorem large_coprime {p : ℕ} (pr : p.Prime) (large : 3<p) :
    Nat.Coprime 6 p := by
  rw [Nat.coprime_comm, pr.coprime_iff_not_dvd]
  intro div
  rcases pr.dvd_mul.mp (show p∣2*3 from div) with l | r
  · have h := Nat.le_of_dvd (by decide : 0<2) l
    omega
  · have h := Nat.le_of_dvd (by decide : 0<3) r
    omega

private theorem count_large_offsets (S T : Finset ℕ) (valid : ∀ p∈S,p.Prime ∧ 3<p)
    (small : T ⊆ {0,2,4,6}) :
    Nat.card (UnitsAt T (∏ p∈S,p)) = ∏ p∈S,(p-T.card) := by
  rw [card_product T S (fun p hp => (valid p hp).1)]
  apply prod_congr rfl
  intro p hp
  obtain ⟨pPrime,pBig⟩ := valid p hp
  exact card_prime p T pPrime (offsets_injective small pPrime pBig)

theorem counted (cutoff : ℕ) (pr : cutoff.Prime) :
    Nat.card {x : ZMod (OMA.S_oeis_a271564.primorial cutoff) // IsGapStart x} =
      2*(∏ p∈largerPrimes cutoff,(p-2))-2*(∏ p∈largerPrimes cutoff,(p-3)) := by
  by_cases two : cutoff=2
  · subst cutoff
    have directly : OMA.S_oeis_a271564.primorial 2=2 := by decide +kernel
    have none : largerPrimes 2=∅ := by decide +kernel
    rw [directly,gap_two,none]
    decide +kernel
  have low : 3 ≤ cutoff := by have small := pr.two_le; omega
  let S := largerPrimes cutoff
  let m := ∏ p∈S,p
  have data (p : ℕ) (hp : p∈S) := large_prime_data hp
  let : NeZero m := ⟨(factprod_pos S (fun p hp => (data p hp).1)).ne'⟩
  have cop : Nat.Coprime 6 m := Nat.Coprime.prod_right fun p hp =>
    large_coprime (data p hp).1 (data p hp).2
  have base : Nat.card (UnitsAt {0,6} m)=∏ p∈S,(p-2) := by
    have t := count_large_offsets S {0,6} data (by decide : ({0,6}:Finset ℕ) ⊆ {0,2,4,6})
    simpa only [show ({0,6}:Finset ℕ).card=2 by decide] using t
  have atTwo : Nat.card (UnitsAt {0,6,2} m)=∏ p∈S,(p-3) := by
    have t := count_large_offsets S {0,6,2} data (by decide : ({0,6,2}:Finset ℕ) ⊆ {0,2,4,6})
    simpa only [show ({0,6,2}:Finset ℕ).card=3 by decide] using t
  have atFour : Nat.card (UnitsAt {0,6,4} m)=∏ p∈S,(p-3) := by
    have t := count_large_offsets S {0,6,4} data (by decide : ({0,6,4}:Finset ℕ) ⊆ {0,2,4,6})
    simpa only [show ({0,6,4}:Finset ℕ).card=3 by decide] using t
  have identity : OMA.S_oeis_a271564.primorial cutoff=6*m := primorial_split low
  change Nat.card {x : ZMod (OMA.S_oeis_a271564.primorial cutoff) // IsGapStart x} =
      2*(∏ p∈S,(p-2))-2*(∏ p∈S,(p-3))
  rw [identity,count_split cop,card_remove_middle m 4,card_remove_middle m 2,base,atFour,atTwo]
  omega

end OMA.GapSixProof

theorem OMA.solution : type_of% @OMA.S_oeis_a271564.main := by
  exact OMA.GapSixProof.counted
