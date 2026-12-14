import OMAStatements.S_oeis_a309012

/-!
# Sun’s conjecture on sixteenth-power inversions

STATUS: NEW. We prove all three parity assertions of Zhi-Wei Sun’s
conjecture OEIS A309012, recorded in the registry by Sudharsan Rajendiran.
Gauss and Eisenstein’s classical sign lemma supplies the folded descent
count. Pairing by a square root of minus one is related to Huang’s balanced
pairing theorem, which also yields the branch for primes congruent to
five modulo eight. The square-permutation formula of Sun implies the
branch for primes congruent to three modulo eight. The equal sixteenth
powers in the other branches are accounted for by their fourth-power ratio.

References: https://oeis.org/A309012, https://arxiv.org/abs/1809.07766,
https://arxiv.org/abs/2008.10152.
-/

abbrev P (k : ℕ) := 8*k+3
open OMA.S_oeis_a309012
abbrev F (k : ℕ) := Fact (P k).Prime
namespace SunParity
open Finset ZMod
def inversions {m : ℕ} (v : Fin m → ℕ) : ℕ :=
  ∑ i, ((Ioi i).filter (fun j => v j < v i)).card
private def cmp (a b : ℕ) : ℤ := if b<a then -1 else if a<b then 1 else 0
private theorem cmp_neg (a b : ℕ) : cmp a b = -cmp b a := by
  rcases lt_trichotomy a b with h|rfl|h <;> simp_all [cmp] <;> omega

private theorem product_eq {m : ℕ} (v : Fin m → ℕ) (inj : Function.Injective v) :
    (∏ i, ∏ j∈Ioi i, cmp (v i) (v j)) = (-1:ℤ)^inversions v := by
  unfold inversions
  rw [←prod_pow_eq_pow_sum]
  apply prod_congr rfl; intro i _
  rw [←prod_const]
  rw [prod_filter]
  apply prod_congr rfl
  intro j hj
  have hne : v i ≠ v j := fun h => (mem_Ioi.mp hj).ne (inj h)
  unfold cmp
  split_ifs <;> omega

theorem even_reordering {m : ℕ} (v : Fin m → ℕ) (inj : Function.Injective v)
    (P : Equiv.Perm (Fin m)) (hP : P.sign=1) :
    inversions (v ∘ P) % 2 = inversions v % 2 := by
  have eq := P.prod_Ioi_comp_eq_sign_mul_prod (f:=fun i j=>cmp (v i) (v j))
    (fun i j=>cmp_neg (v i) (v j))
  rw [hP,Units.val_one,Int.cast_one,one_mul, product_eq v inj] at eq
  change (∏ i, ∏ j∈Ioi i, cmp ((v ∘ P) i) ((v ∘ P) j)) = _ at eq
  rw [product_eq _ (inj.comp P.injective)] at eq
  have e : Even (inversions (v ∘ P)) ↔ Even (inversions v) := by
    rw [←neg_one_pow_eq_one_iff_even (R:=ℤ) (by decide),
      ←neg_one_pow_eq_one_iff_even (R:=ℤ) (by decide),eq]
  rw [Nat.even_iff,Nat.even_iff] at e
  omega

theorem source_eq (k : ℕ) : N (8*k+3) =
    inversions (fun i : Fin (4*k+1) => (i.val+1)^16%(8*k+3)) := by
  unfold N inversions
  rw [←card_sigma]
  apply card_bij (fun a ha => (⟨⟨a.1-1,by
    have := (mem_filter.mp ha).2; omega⟩,⟨a.2-1,by
    have := (mem_filter.mp ha).2; omega⟩⟩ : Σ _ : Fin (4*k+1), Fin (4*k+1)))
  · intro a ha
    obtain ⟨_,h1,h2,h3,h4⟩ := mem_filter.mp ha
    apply mem_sigma.mpr
    refine ⟨mem_univ _,mem_filter.mpr ⟨mem_Ioi.mpr ?_,?_⟩⟩
    · change a.1-1<a.2-1; omega
    · change (a.2-1+1)^16%(8*k+3)<(a.1-1+1)^16%(8*k+3)
      simpa only [Nat.sub_add_cancel (by omega : 1≤a.1),Nat.sub_add_cancel (by omega : 1≤a.2)] using h4
  · rintro ⟨a,b⟩ h ⟨c,d⟩ h' eq
    have h1 := (mem_filter.mp h).2
    have h2 := (mem_filter.mp h').2
    have e1 := congrArg (fun z : Σ _ : Fin (4*k+1), Fin (4*k+1) => z.1.val) eq
    have e2 := congrArg (fun z : Σ _ : Fin (4*k+1), Fin (4*k+1) => z.2.val) eq
    dsimp at h1 h2 e1 e2; congr 1 <;> omega
  · rintro ⟨i,j⟩ hj
    obtain ⟨_,hh⟩ := mem_sigma.mp hj
    obtain ⟨ord,inv⟩ := mem_filter.mp hh
    have lt := mem_Ioi.mp ord
    have hi:=i.isLt; have hj:=j.isLt
    refine ⟨(i.val+1,j.val+1),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,by omega,by exact Nat.add_lt_add_right lt _,by omega,inv⟩,?_⟩
    simp
abbrev Half (k : ℕ) := Fin (4*k+1)
abbrev char (k : ℕ) [F k] := quadraticChar (ZMod (P k))
def repr {k : ℕ} (i : Half k) : ZMod (P k) := ((i.val+1:ℕ):ZMod (P k))

theorem char_neg (k : ℕ) [F k] : char k (-1) = -1 := by
  have h := legendreSym.at_neg_one (p:=P k) (by dsimp [P]; omega)
  rw [ZMod.χ₄_nat_three_mod_four (by dsimp [P]; omega)] at h
  simpa [char,legendreSym] using h

theorem char_two (k : ℕ) [F k] : char k 2 = -1 := by
  have h := legendreSym.at_two (p:=P k) (by dsimp [P]; omega)
  rw [ZMod.χ₈_nat_eq_if_mod_eight] at h
  simpa [char,legendreSym,P,show (8*k+3)%8=3 by omega,show (8*k+3)%2=1 by omega] using h

theorem repr_ne {k : ℕ} (i : Half k) : repr i ≠ 0 := by
  have hi := i.isLt
  have ht : i.val+1 < P k := by dsimp [P]; omega
  intro h
  have hv := congrArg ZMod.val h
  rw [repr,ZMod.val_natCast_of_lt ht,ZMod.val_zero] at hv
  omega


def foldDouble (k : ℕ) (i : Half k) : Half k :=
  ⟨if i.val < 2*k then 2*i.val+1 else 8*k-2*i.val,by split <;> have := i.isLt <;> omega⟩

noncomputable def doublePerm (k : ℕ) : Equiv.Perm (Half k) :=
  Equiv.ofBijective (foldDouble k) ((Finite.injective_iff_bijective).mp (by
    intro i j e
    have h := congrArg Fin.val e
    simp only [foldDouble] at h
    apply Fin.ext
    split_ifs at h <;> have := i.isLt <;> have := j.isLt <;> omega))

theorem double_char (k : ℕ) [F k] (i : Half k) :
    char k (repr (doublePerm k i)) =
      if i.val<2*k then -char k (repr i) else char k (repr i) := by
  change char k (repr (foldDouble k i)) = _
  by_cases h : i.val<2*k
  · rw [if_pos h]
    have eq : repr (foldDouble k i)=2*repr i := by
      unfold repr foldDouble
      simp only [if_pos h,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
      ring
    rw [eq,map_mul,char_two,neg_one_mul]
  · rw [if_neg h]
    have eq : repr (foldDouble k i)=(-1)*(2*repr i) := by
      unfold repr foldDouble
      simp only [if_neg h]
      rw [show 8*k-2*i.val+1=P k-(2*(i.val+1)) by have := i.isLt; dsimp [P]; omega,
        Nat.cast_sub (by have := i.isLt; dsimp [P]; omega),ZMod.natCast_self]
      push_cast; ring
    rw [eq,map_mul,map_mul,char_neg,char_two]; ring

theorem quarter_zero (k : ℕ) [F k] :
    ∑ i∈(univ.filter (fun i : Half k => i.val<2*k)), char k (repr i) = 0 := by
  have a := (Equiv.sum_comp (doublePerm k)) (fun i=>char k (repr i))
  simp only [double_char] at a
  let T := univ.filter (fun i : Half k => i.val<2*k)
  have e : (∑ i : Half k, (if i.val<2*k then -char k (repr i) else char k (repr i))) =
      (∑ i, char k (repr i)) - 2*∑ i∈T,char k (repr i) := by
    rw [show (∑ i∈T,char k (repr i)) = ∑ i:Half k, if i.val<2*k then char k (repr i) else 0 from sum_filter ..,
      mul_sum,←sum_sub_distrib]
    apply sum_congr rfl; intro i _; split_ifs <;> ring
  rw [e] at a
  change ∑ i∈T, char k (repr i) = 0
  omega

theorem quarter_card (k : ℕ) [F k] :
    (univ.filter (fun i : Half k => i.val<2*k ∧ char k (repr i)=1)).card = k := by
  let T := univ.filter (fun i : Half k => i.val<2*k)
  have cT : T.card=2*k := by
    let t : Half k := ⟨2*k, by omega⟩
    have hset : T=Iio t := by ext i; simp [T,t]; rfl
    rw [hset]
    exact Fin.card_Iio t
  have eq : (∑ i∈T,char k (repr i)) =
      2*((T.filter (fun i=>char k (repr i)=1)).card:ℤ)-T.card := by
    rw [←sum_boole,mul_sum]
    rw [show (T.card:ℤ)=∑ _i∈T,(1:ℤ) by simp,←sum_sub_distrib]
    apply sum_congr rfl; intro i _
    rcases quadraticChar_dichotomy (repr_ne i) with h|h <;> simp [char,h]
  have z := quarter_zero k
  change ∑ i∈T, char k (repr i) = 0 at z
  rw [z,cT] at eq
  have h : (T.filter (fun i=>char k (repr i)=1)).card=k := by omega
  simpa [T,filter_filter] using h
def value (k : ℕ) [F k] (i : Half k) : ℕ :=
  if char k (repr i)=1 then i.val+1 else P k-(i.val+1)

theorem value_bound {k} [F k] (i : Half k) : 0<value k i ∧ value k i<P k := by
  unfold value; have := i.isLt; dsimp [P]; split <;> omega

theorem cast_value {k} [F k] (i : Half k) :
    (value k i : ZMod (P k)) = if char k (repr i)=1 then repr i else -repr i := by
  unfold value
  split <;> rename_i h
  · rfl
  · have := i.isLt
    rw [Nat.cast_sub (by dsimp [P]; omega),ZMod.natCast_self,zero_sub]
    rfl

theorem value_char {k} [F k] (i : Half k) :
    char k (value k i : ZMod (P k))=1 := by
  rw [cast_value]
  split <;> rename_i h
  · exact h
  · rw [← neg_one_mul (repr i),map_mul,char_neg]
    rcases quadraticChar_dichotomy (repr_ne i) with e|e <;> change char k (repr i) = _ at e <;> omega

theorem value_ne {k} [F k] (i : Half k) :
    (value k i : ZMod (P k)) ≠ 0 := by
  rw [cast_value]; split <;> simp [repr_ne]

theorem value_injective {k} [F k] : Function.Injective (value k) := by
  intro i j eq
  have hi := i.isLt; have hj := j.isLt
  unfold value at eq; apply Fin.ext
  split_ifs at eq <;> dsimp [P] at * <;> omega

theorem cast_value_injective {k} [F k] :
    Function.Injective (fun i : Half k => (value k i : ZMod (P k))) := by
  intro i j h; apply value_injective
  simpa only [ZMod.val_natCast_of_lt (value_bound i).2, ZMod.val_natCast_of_lt (value_bound j).2]
    using congrArg ZMod.val h

theorem exists_lift {k} [F k] {z : ZMod (P k)} (nz : z≠0) (qr : char k z=1) :
    ∃ i : Half k, (value k i : ZMod (P k))=z := by
  have lo : 0<z.val := Nat.pos_of_ne_zero (by simpa using nz)
  have hi := z.val_lt
  by_cases h : z.val≤4*k+1
  · let i : Half k := ⟨z.val-1,by omega⟩
    have e : repr i=z := by
      unfold repr; dsimp [i]
      rw [Nat.sub_add_cancel lo,ZMod.natCast_zmod_val]
    exact ⟨i,by rw [cast_value,e,if_pos qr]⟩
  · let i : Half k := ⟨P k-z.val-1,by dsimp [P] at *; omega⟩
    have e : repr i = -z := by
      unfold repr; dsimp [i]
      rw [Nat.sub_add_cancel (by omega),Nat.cast_sub hi.le,ZMod.natCast_self,ZMod.natCast_zmod_val,zero_sub]
    have no : char k (repr i) ≠ 1 := by
      rw [e,←neg_one_mul z,map_mul,char_neg,qr]; decide
    exact ⟨i,by rw [cast_value,if_neg no,e,neg_neg]⟩

private theorem exists_square {k} [F k] (i : Half k) :
    ∃ j : Half k, (value k j : ZMod (P k))=(value k i : ZMod (P k))^2 := by
  apply exists_lift (pow_ne_zero _ (value_ne i))
  rw [map_pow,value_char,one_pow]

noncomputable def squareIndex {k} [F k] (i : Half k) : Half k :=
  Classical.choose (exists_square i)

theorem squareIndex_spec {k} [F k] (i : Half k) :
    (value k (squareIndex i) : ZMod (P k))=(value k i : ZMod (P k))^2 :=
  Classical.choose_spec (exists_square i)

noncomputable def sqPerm (k) [F k] : Equiv.Perm (Half k) :=
  Equiv.ofBijective squareIndex (Finite.injective_iff_bijective.mp (by
    intro i j e
    have h := congrArg (fun z : Half k=>(value k z : ZMod (P k))) e
    simp only [squareIndex_spec] at h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
    · exact cast_value_injective h
    · have square := value_char i
      rw [h,←neg_one_mul,map_mul,char_neg,value_char] at square
      contradiction))

theorem perm_fourth {k} [F k] (i : Half k) :
    value k ((sqPerm k ^ 4) i) = (i.val+1)^16%P k := by
  have sqstep (j : Half k) : (value k (sqPerm k j) : ZMod (P k))=(value k j : ZMod (P k))^2 := squareIndex_spec j
  have E : (value k ((sqPerm k ^ 4) i) : ZMod (P k))=(repr i)^16 := by
    have eq : (sqPerm k ^ 4) i = sqPerm k (sqPerm k (sqPerm k (sqPerm k i))) := by
      simp only [pow_succ,pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply]
    rw [eq,sqstep,sqstep,sqstep,sqstep,cast_value]; split <;> ring
  have ev := congrArg ZMod.val E
  rw [ZMod.val_natCast_of_lt (value_bound _).2] at ev
  simpa only [repr,←Nat.cast_pow,ZMod.val_natCast] using ev


theorem value_inverts {k} [F k] (i j : Half k) (lt : i<j) :
    value k j < value k i ↔ char k (repr i)≠1 := by
  have hi := i.isLt; have hj := j.isLt
  change i.val<j.val at lt
  unfold value
  split_ifs <;> dsimp [P] at * <;> omega

theorem count_bad (k : ℕ) [F k] :
    (univ.filter (fun i : Half k => i.val%2=1 ∧ char k (repr i)≠1)).card = k := by
  apply Eq.trans _ (quarter_card k)
  simp only [card_filter]
  rw [←Equiv.sum_comp (doublePerm k) (fun i : Half k => if i.val%2=1 ∧ char k (repr i)≠1 then (1:ℕ) else 0)]
  apply sum_congr rfl; intro i _
  rw [double_char]
  have eq : (doublePerm k i).val=if i.val<2*k then 2*i.val+1 else 8*k-2*i.val := rfl
  rw [eq]
  rcases quadraticChar_dichotomy (repr_ne i) with h|h <;> change char k (repr i)=_ at h <;>
    split_ifs <;> have := i.isLt <;> omega

theorem inversion_value (k : ℕ) [F k] :
    inversions (value k) % 2 = k%2 := by
  unfold inversions
  have row (i : Half k) :
      ((Ioi i).filter fun j => value k j < value k i).card =
        if char k (repr i)≠1 then 4*k-i.val else 0 := by
    by_cases h : char k (repr i)=1
    · have eq : ((Ioi i).filter fun j=>value k j<value k i)=∅ :=
        eq_empty_iff_forall_notMem.mpr (fun j hj => by
          have z := mem_filter.mp hj
          exact ((value_inverts i j (mem_Ioi.mp z.1)).mp z.2) h)
      simp [eq,h]
    · have eq : ((Ioi i).filter fun j=>value k j<value k i)=Ioi i :=
        filter_true_of_mem (fun j hj=> (value_inverts i j (mem_Ioi.mp hj)).mpr h)
      rw [eq,if_pos h,Fin.card_Ioi]; rfl
  simp only [row]
  rw [sum_nat_mod]
  have term (i : Half k) : (if char k (repr i)≠1 then 4*k-i.val else 0)%2 =
      if i.val%2=1 ∧ char k (repr i)≠1 then 1 else 0 := by
    split_ifs <;> have := i.isLt <;> omega
  simp only [term,sum_boole,count_bad]; rfl

theorem three (p : ℕ) (hp : p.Prime) (hmod : p%8=3) :
    N p % 2 = ((p-3)/8)%2 := by
  obtain ⟨k,rfl⟩ : ∃ k, p=P k := ⟨p/8,by dsimp [P]; omega⟩
  have : Fact (P k).Prime := ⟨hp⟩
  rw [source_eq]
  have eq : (fun i : Half k => (i.val+1)^16%P k) = value k ∘ ⇑(sqPerm k ^ 4 : Equiv.Perm (Half k)) :=
    funext fun i => (perm_fourth i).symm
  rw [eq,even_reordering (value k) value_injective _ (by
    rw [map_pow]; rcases Int.units_eq_one_or (Equiv.Perm.sign (sqPerm k)) with h|h <;> rw [h] <;> decide),
    inversion_value]
  dsimp [P]; omega
end SunParity




namespace SunNine
open Finset ZMod
def Q (p m : ℕ) := (Icc 1 (2*m)).filter (fun j : ℕ => jacobiSym (j:ℤ) p = 1)

private def doubleRep (p x : ℕ) := if 4*x<p then 2*x else p-2*x

private theorem double_image {p m : ℕ} (he : p=4*m+1) (h9 : p%16=9) :
    (Q p m).image (doubleRep p) = Q p m := by
  have oddp : Odd p := Nat.odd_iff.mpr (by omega)
  have cht : jacobiSym 2 p = 1 := by
    rw [jacobiSym.at_two oddp, ZMod.χ₈_nat_eq_if_mod_eight]
    simp [show p%2=1 by omega,show p%8=1 by omega]
  have hmem (x) (hx : x∈Q p m) : doubleRep p x∈Q p m := by
    obtain ⟨hi,hc⟩ := mem_filter.mp hx
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    apply mem_filter.mpr
    constructor
    · apply mem_Icc.mpr; unfold doubleRep; split <;> omega
    · unfold doubleRep
      have ec : jacobiSym ((2*x:ℕ):ℤ) p=1 := by push_cast; rw [jacobiSym.mul_left,cht,hc,one_mul]
      split
      · exact ec
      · rw [Nat.cast_sub (by omega : 2*x≤p)]
        have js : jacobiSym ((p:ℤ)-((2*x:ℕ):ℤ)) p =
            jacobiSym (-((2*x:ℕ):ℤ)) p := by
          apply jacobiSym.mod_left'
          rw [sub_eq_add_neg, Int.add_emod]; simp
        rw [js,jacobiSym.neg _ oddp,ZMod.χ₄_nat_one_mod_four (by omega),ec,one_mul]
  have inj : Set.InjOn (doubleRep p) (Q p m) := by
    intro x hx y hy eq
    have h1 := mem_Icc.mp (mem_filter.mp hx).1
    have h2 := mem_Icc.mp (mem_filter.mp hy).1
    unfold doubleRep at eq
    split_ifs at eq <;> omega
  apply eq_of_subset_of_card_le
  · exact image_subset_iff.mpr hmem
  · exact (card_image_of_injOn inj).ge

private theorem count_low {p m : ℕ} (he : p=4*m+1) :
    ((Q p m).filter (fun x=>4*x<p)).card = R p := by
  congr 1
  ext x
  simp only [Q,mem_filter,mem_Icc,mem_range]
  omega

theorem product_at_card {p m : ℕ} (hp : p.Prime) (he : p=4*m+1) (h9 : p%16=9)
    (size : (Q p m).card=m) :
    (2:ZMod p)^m=(-1:ZMod p)^R p := by
  have : Fact p.Prime := ⟨hp⟩
  let S := Q p m
  have eqS := double_image he h9
  have inj : Set.InjOn (doubleRep p) S := card_image_iff.mp (by rw [eqS])
  have prodD : (∏ x∈S, (doubleRep p x : ZMod p)) = ∏ x∈S,(x:ZMod p) := by
    rw [← prod_image inj]; change (∏ x∈(Q p m).image (doubleRep p),(x:ZMod p))=_; rw [eqS]
  have term (x) (hx : x∈S) : (doubleRep p x : ZMod p) =
      (if ¬4*x<p then (-1:ZMod p) else 1) * (2*(x:ZMod p)) := by
    have hi := mem_Icc.mp (mem_filter.mp hx).1
    unfold doubleRep
    by_cases h : 4*x<p
    · rw [if_pos h,if_neg (not_not.mpr h),one_mul]; push_cast; rfl
    · rw [if_neg h,if_pos h,Nat.cast_sub (by omega : 2*x≤p),ZMod.natCast_self]; push_cast; ring
  rw [prod_congr rfl term,prod_mul_distrib,prod_mul_distrib,prod_const] at prodD
  have ct : (S.filter (fun x=>¬4*x<p)).card = m-R p := by
    have eq := card_filter_add_card_filter_not (s:=S) (fun x=>4*x<p)
    change ((Q p m).filter _).card + _ = (Q p m).card at eq
    rw [count_low he,size] at eq; omega
  have ps : (∏ x∈S,(if ¬4*x<p then (-1:ZMod p) else 1)) =
      (-1:ZMod p)^(m-R p) := by
    rw [←prod_filter,prod_const,ct]
  rw [ps,←mul_assoc] at prodD
  have nz : (∏ x∈S,(x:ZMod p)) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i hi
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp (mem_filter.mp hi).1
    intro h
    have := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega : i<p),ZMod.val_zero] at this
    omega
  change (-1 : ZMod p)^(m-R p) * (2:ZMod p)^(Q p m).card * _ = _ at prodD
  rw [size] at prodD
  have cancel : (-1:ZMod p)^(m-R p)*(2:ZMod p)^m=1 :=
    (mul_right_cancel₀ nz (by rwa [one_mul] : _ = 1*(∏ x∈S,(x:ZMod p))))
  have hR : R p ≤ m := by
    rw [←count_low he]; exact (card_filter_le ..).trans size.le
  have e : Even (m-R p) ↔ Even (R p) := by
    simp only [Nat.even_iff]; omega
  rw [neg_one_pow_congr e] at cancel
  rcases neg_one_pow_eq_or (R:=ZMod p) (R p) with h|h <;>
    rw [h] at cancel ⊢ <;> first | simpa using cancel | exact neg_eq_iff_eq_neg.mp (by simpa using cancel)
end SunNine


namespace SunProduct
open Finset
variable (p:ℕ) [Fact p.Prime]
def roots (n:ℕ) : Finset (ZMod p) := univ.filter fun x => x^n=1
@[simp] theorem mem_roots {x:ZMod p} {n:ℕ} : x∈roots p n ↔ x^n=1 := by simp [roots]

theorem primitive {n:ℕ} (div:n∣p-1) : ∃u:ZMod p,IsPrimitiveRoot u n := by
  have hp := (Fact.out : p.Prime).one_lt
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hg
  have hg' : IsPrimitiveRoot (g:ZMod p) (p-1) := IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hg)
  obtain ⟨k,hk⟩ := div
  exact ⟨(g:ZMod p)^k,hg'.pow (by omega) (hk.trans (Nat.mul_comm ..))⟩

theorem card_roots {n:ℕ} (div:n∣p-1) : (roots p n).card=n := by
  obtain ⟨u,hu⟩ := primitive p div
  have hp := (Fact.out : p.Prime).one_lt
  have hn : 0<n := Nat.pos_of_dvd_of_pos div (by omega)
  have eq : roots p n=Polynomial.nthRootsFinset n (1:ZMod p) := by
    ext x; rw [mem_roots,Polynomial.mem_nthRootsFinset hn]
  exact eq ▸ hu.card_nthRootsFinset

theorem full_product {n:ℕ} (div:n∣p-1) : (∏ x∈(roots p n).erase 1, (1-x))=(n:ZMod p) := by
  obtain ⟨u,hu⟩ := primitive p div
  have hp := (Fact.out : p.Prime).one_lt
  have hn : 0<n := Nat.pos_of_dvd_of_pos div (by omega)
  obtain ⟨v,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
  have : NeZero (v+1) := ⟨by omega⟩
  have eq : (∏ k∈range v,(1-u^(k+1)))=∏ x∈(roots p (v+1)).erase 1, (1-x) := by
    apply prod_bij (fun i _ => u^(i+1))
    · intro i hi
      have lt := mem_range.mp hi
      apply mem_erase.mpr
      refine ⟨hu.pow_ne_one_of_pos_of_lt (by omega) (by omega),(mem_roots p).mpr ?_⟩
      rw [←pow_mul,Nat.mul_comm,pow_mul,hu.pow_eq_one,one_pow]
    · intro i hi j hj eq
      have := hu.pow_inj (by have := mem_range.mp hi;omega) (by have := mem_range.mp hj;omega) eq
      omega
    · intro x hx
      obtain ⟨ne,mem⟩ := mem_erase.mp hx
      obtain ⟨j,lt,hj⟩ := hu.eq_pow_of_pow_eq_one ((mem_roots p).mp mem)
      cases j with
      | zero => simp_all
      | succ j => exact ⟨j,mem_range.mpr (by omega),hj⟩
    · simp
  rw [←eq,hu.prod_one_sub_pow_eq_order,Nat.cast_succ]

theorem roots_subset {d m:ℕ} (div:d∣m) : roots p d ⊆ roots p m := by
  obtain ⟨q,rfl⟩:=div
  intro x hx;simp [pow_mul,(mem_roots p).mp hx]

theorem quotient_product {m d:ℕ} (dm:d∣m) (mp:m∣p-1) :
    (∏ x∈roots p m \ roots p d, (1-x))=(m:ZMod p)/d := by
  have sub:=roots_subset p dm
  have eq : (roots p m).erase 1 \ (roots p d).erase 1 = roots p m \ roots p d := by
    ext x; by_cases x=1 <;> simp_all
  have h:=prod_sdiff (f:=fun x:ZMod p=>1-x) (erase_subset_erase 1 sub)
  rw [eq,full_product p (dm.trans mp),full_product p mp] at h
  have hp := (Fact.out:p.Prime).one_lt
  have hd := Nat.pos_of_dvd_of_pos (dm.trans mp) (by omega)
  have le := Nat.le_of_dvd (show 0<p-1 by omega) (dm.trans mp)
  have d0 : (d:ZMod p)≠0 := fun z=> by have := Nat.le_of_dvd hd ((ZMod.natCast_eq_zero_iff ..).mp z);omega
  exact (eq_div_iff d0).mpr h
theorem fourth_root {m:ℕ} (hp:p=4*m+1) {x:ZMod p} (hx:x∈roots p m) :
    ∃u:ZMod p, u^4=x := by
  have m0:= (Fact.out:p.Prime).one_lt
  have hm : 0 < m := by omega
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨g,hg⟩ := primitive p (dvd_refl (p-1))
  have prim : IsPrimitiveRoot (g^4) m := hg.pow (by omega) (by omega)
  obtain ⟨i,_,eq⟩:=prim.eq_pow_of_pow_eq_one ((mem_roots p).mp hx)
  refine ⟨g^i,?_⟩
  rwa [←pow_mul,Nat.mul_comm,pow_mul] at eq

theorem sqrt_neg_one {m:ℕ} (hp:p=4*m+1) : ∃t:ZMod p,t^2=-1 := by
  obtain ⟨t,ht⟩:= primitive p (show 4∣p-1 from ⟨m,by omega⟩)
  have h : (t^2)^2=1 := by rw [←pow_mul]; exact ht.pow_eq_one
  exact ⟨t,(sq_eq_one_iff.mp h).resolve_left (ht.pow_ne_one_of_pos_of_lt (by decide) (by decide))⟩

theorem mem_kernel {m b:ℕ} {x:ZMod p} (hx:x∈roots p m) :
    x∈roots p (m.gcd b) ↔ x^b=1 := by
  simp only [mem_roots,←orderOf_dvd_iff_pow_eq_one,Nat.dvd_gcd_iff]
  exact and_iff_right (orderOf_dvd_of_pow_eq_one ((mem_roots p).mp hx))

theorem fourth_power_mem {m:ℕ} (hp:p=4*m+1) {x:ZMod p} (nx:x≠0) :
    x^4∈roots p m := by
  rw [mem_roots,←pow_mul,show 4*m=p-1 by omega]
  exact ZMod.pow_card_sub_one_eq_one nx


def diff (m d:ℕ) : Finset (ZMod p) := roots p m \ roots p d
def reps (m d:ℕ) : Finset (ZMod p) := (diff p m d).filter fun x=> x.val < x⁻¹.val
@[simp] theorem mem_diff {m d:ℕ} {x:ZMod p} : x∈diff p m d ↔ x^m=1 ∧ x^d≠1 := by simp [diff]
@[simp] theorem inv_diff {m d:ℕ} {x:ZMod p} : x⁻¹∈diff p m d ↔ x∈diff p m d := by simp [inv_pow]
theorem split_reps {m d:ℕ} (hm:0 < m) (par:Even d ∨ Odd m) :
    Disjoint (reps p m d) ((reps p m d).image Inv.inv) ∧
      reps p m d ∪ (reps p m d).image Inv.inv=diff p m d := by
  classical
  have nofix (x:ZMod p) (hx:x∈diff p m d) : x⁻¹≠x := by
    obtain ⟨hx,hd⟩:=(mem_diff p).mp hx
    intro eq
    rcases inv_eq_self₀.mp eq with h|h|h <;> subst x
    · rcases par with ev|od
      · exact hd ev.neg_one_pow
      · rw [od.neg_one_pow] at hx
        exact hd (by rw [hx,one_pow])
    · simp [zero_pow hm.ne'] at hx
    · exact hd (one_pow d)
  constructor
  · apply disjoint_left.mpr
    rintro x hx hy
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
    have a := (mem_filter.mp hx).2
    have b := (mem_filter.mp hy').2
    simp only [inv_inv] at a
    omega
  · ext x
    constructor
    · rintro hx
      rcases mem_union.mp hx with h|h
      · exact (mem_filter.mp h).1
      · obtain ⟨y,hy,rfl⟩:=mem_image.mp h
        exact (inv_diff p).mpr (mem_filter.mp hy).1
    · intro hx
      by_cases c : x.val<x⁻¹.val
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,c⟩)
      · apply mem_union_right _ (mem_image.mpr ⟨x⁻¹,?_,inv_inv x⟩)
        apply mem_filter.mpr; refine ⟨(inv_diff p).mpr hx,?_⟩
        simp only [inv_inv]
        have ne : x⁻¹.val≠x.val := fun e=>nofix x hx (ZMod.val_injective p e)
        omega

theorem reps_card {m d:ℕ} (dm:d∣m) (mp:m∣p-1) (par:Even d ∨ Odd m) :
    (reps p m d).card=(m-d)/2 := by
  have hp:1<p := (Fact.out:p.Prime).one_lt
  obtain ⟨dis,eq⟩:=split_reps p (Nat.pos_of_dvd_of_pos mp (by omega)) par
  have r:=card_union_of_disjoint dis
  rw [eq,card_image_of_injective _ inv_injective,diff,card_sdiff_of_subset (roots_subset p dm),
    card_roots p mp,card_roots p (dm.trans mp)] at r
  omega

theorem paired_product {m d:ℕ} (dm:d∣m) (mp:m∣p-1) (par:Even d ∨ Odd m) :
    (∏ x∈reps p m d,(1-x))^(2*m)=
        ((-1:ZMod p)^((m-d)/2)*((m:ZMod p)/d))^m := by
  have hp:1<p := (Fact.out:p.Prime).one_lt
  have hm := Nat.pos_of_dvd_of_pos mp (show 0<p-1 by omega)
  obtain ⟨dis,eq⟩:=split_reps p hm par
  let T:=reps p m d
  have pair (x:ZMod p) (hx:x∈T) :
      (1-x)^(2*m)=(-1*(1-x)*(1-x⁻¹))^m := by
    have root := ((mem_diff p).mp (mem_filter.mp hx).1).1
    have nz:x≠0 := by intro e;simp [e,zero_pow hm.ne'] at root
    have identity : (1-x)^2 = (-1*(1-x)*(1-x⁻¹))*x := by field_simp;ring
    rw [pow_mul,identity,mul_pow,root,mul_one]
  have allprod : (∏ x∈T, (1-x)*(1-x⁻¹))=(m:ZMod p)/d := by
    rw [prod_mul_distrib,←prod_image (f:=fun x:ZMod p=>1-x) (inv_injective.injOn (s:=(T:Set (ZMod p)))),
      ←prod_union dis,eq]
    exact quotient_product p dm mp
  calc
    _ = ∏ x∈T, (1-x)^(2*m) := (prod_pow ..).symm
    _ = ∏ x∈T, ((-1)*(1-x)*(1-x⁻¹))^m := prod_congr rfl pair
    _ = (∏ x∈T, (-1)*((1-x)*(1-x⁻¹)))^m := by simp only [mul_assoc,prod_pow]
    _ = _ := by rw [prod_mul_distrib,prod_const,allprod,reps_card p dm mp par]
theorem field_product {m b:ℕ} (hp:p=4*m+1) (ev:Even b) :
    (∏ x∈reps p m (m.gcd b),(1-x))^(2*m)=
      ((-1:ZMod p)^((m-m.gcd b)/2+1)/(4*(m.gcd b:ℕ)))^m := by
  have le := (Fact.out : p.Prime).one_lt
  have mp: m∣p-1 := ⟨4,by omega⟩
  have par : Even (m.gcd b) ∨ Odd m := by
    rcases Nat.even_or_odd m with h|h
    · exact Or.inl (even_iff_two_dvd.mpr <| Nat.dvd_gcd h.two_dvd ev.two_dvd)
    · exact Or.inr h
  rw [paired_product p (Nat.gcd_dvd_left m b) mp par]
  have four : (4:ZMod p)≠0 := by
    change ((4:ℕ):ZMod p)≠0
    intro h
    have := Nat.le_of_dvd (by decide : 0<4) ((ZMod.natCast_eq_zero_iff ..).mp h)
    omega
  have rel : 4*(m:ZMod p)+1=0 := by
    simpa using congrArg (fun n:ℕ => (n:ZMod p)) hp.symm
  congr 1
  rw [pow_succ,div_mul_eq_div_div]
  rw [←mul_div_assoc,←div_mul_eq_mul_div,show (m:ZMod p)=(-1)/4 from (eq_div_iff four).2 (by linear_combination rel)]
  ring
def sunSign (m:ℕ) : ZMod p := (∏x∈reps p m (m.gcd 4), (1-x))^(2*m)

private theorem divided {m:ℕ} (hp:p=4*m+1) (em:Even m) :
    sunSign p m = ((4*(m.gcd 4:ℕ):ZMod p)^m)⁻¹ := by
  unfold sunSign
  rw [field_product p hp (by decide : Even 4),div_pow,←pow_mul,mul_comm _ m,pow_mul,em.neg_one_pow,one_pow,one_div]

private theorem two_period {m:ℕ} (hp:p=4*m+1) : (2:ZMod p)^(4*m)=1 := by
  have pr := (Fact.out:p.Prime).one_lt
  have h2 : (2:ZMod p)≠0 := by
    change ((2:ℕ):ZMod p)≠0
    intro h
    have := Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff ..).mp h)
    omega
  rw [show 4*m=p-1 by omega]; exact ZMod.pow_card_sub_one_eq_one h2

theorem one_mod_sixteen {m:ℕ} (hp:p=4*m+1) (res:p%16=1) : sunSign p m=1 := by
  have d:m.gcd 4=4 := Nat.gcd_eq_right (show 4∣m from ⟨m/4,by omega⟩)
  rw [divided p hp (even_iff_two_dvd.mpr ⟨m/2,by omega⟩),d]
  have z := two_period p hp
  rw [pow_mul] at z
  norm_num at z ⊢
  simpa using z

theorem nine_mod_sixteen {m:ℕ} (hp:p=4*m+1) (res:p%16=9) : sunSign p m=(2:ZMod p)^m := by
  have d:m.gcd 4=2 := by rw [Nat.gcd_comm,Nat.gcd_rec,show m%4=2 by omega];decide
  rw [divided p hp (even_iff_two_dvd.mpr ⟨m/2,by omega⟩),d]
  have z : ((4*(2:ℕ):ZMod p)^m)*(2:ZMod p)^m=1 := by
    rw [←mul_pow]; have e:=two_period p hp; rw [pow_mul] at e; norm_num at e ⊢; exact e
  exact (inv_eq_of_mul_eq_one_right z)

theorem five_mod_eight {m:ℕ} (hp:p=4*m+1) (res:p%8=5) :
    sunSign p m=(-1:ZMod p)^((p-3)/8) := by
  have d:m.gcd 4=1 := by
    rw [Nat.gcd_comm,Nat.gcd_rec]
    rcases (show m%4=1 ∨ m%4=3 by omega) with e|e <;> rw [e] <;> decide
  have v : legendreSym p 2=-1 := by
    rw [legendreSym.at_two (by omega),ZMod.χ₈_nat_eq_if_mod_eight]
    simp [res,show p%2=1 by omega]
  have pow : (4:ZMod p)^m=-1 := by
    have z:=legendreSym.eq_pow p 2
    rw [v] at z
    rw [show p/2=2*m by omega,pow_mul] at z
    norm_num at z
    exact z.symm
  have odd : Odd m := (Nat.odd_iff).mpr (by omega)
  unfold sunSign; rw [field_product p hp (by decide : Even 4),d,Nat.cast_one,mul_one,div_pow,←pow_mul,mul_comm _ m,pow_mul,odd.neg_one_pow,pow]
  rw [show (m-1)/2=(p-3)/8 by omega,pow_succ]
  ring
end SunProduct





namespace SunNine
open Finset
theorem qcard {p m : ℕ} (hp : p.Prime) (he : p=4*m+1) :
    (Q p m).card=m := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have pp := hp.one_lt
  have mn : m ≠ 0 := by omega
  have euler (x : ℕ) (hx : 0<x) (lt : x<p) :
      jacobiSym (x:ℤ) p=1 ↔ (x:ZMod p)^(2*m)=1 := by
    have nz : (x:ZMod p) ≠ 0 := by
      intro h
      exact (Nat.le_of_dvd hx ((ZMod.natCast_eq_zero_iff ..).mp h)).not_gt lt
    rw [←jacobiSym.legendreSym.to_jacobiSym,legendreSym.eq_one_iff' p nz,
      ZMod.euler_criterion p nz,show p/2=2*m by omega]
  let f (q : ℕ × Bool) : ZMod p := if q.2 then -(q.1:ZMod p) else q.1
  have key : (Q p m ×ˢ (univ:Finset Bool)).card = (SunProduct.roots p (2*m)).card := by
    apply card_bij (fun q _ => f q)
    · rintro ⟨x,b⟩ h
      obtain ⟨hx,_⟩ := mem_product.mp h
      obtain ⟨hx,hc⟩ := mem_filter.mp hx
      obtain ⟨xl,xu⟩ := mem_Icc.mp hx
      rw [SunProduct.mem_roots]
      have eq := (euler x xl (by omega)).mp hc
      cases b <;> simp [f,eq]
    · rintro ⟨x,b⟩ h ⟨y,c⟩ h' eq
      obtain ⟨xl,xu⟩ := mem_Icc.mp (mem_filter.mp (mem_product.mp h).1).1
      obtain ⟨yl,yu⟩ := mem_Icc.mp (mem_filter.mp (mem_product.mp h').1).1
      have nx : (x : ZMod p)≠0 := by
        intro h; have := Nat.le_of_dvd xl ((ZMod.natCast_eq_zero_iff ..).mp h); omega
      have ny : (y : ZMod p)≠0 := by
        intro h; have := Nat.le_of_dvd yl ((ZMod.natCast_eq_zero_iff ..).mp h); omega
      have : NeZero (x:ZMod p) := ⟨nx⟩
      have : NeZero (y:ZMod p) := ⟨ny⟩
      have e := congrArg ZMod.val eq
      cases b <;> cases c <;> simp only [f, Bool.false_eq_true, if_false, if_true,
        ZMod.val_neg_of_ne_zero,ZMod.val_natCast_of_lt (show x<p by omega),
        ZMod.val_natCast_of_lt (show y<p by omega), Prod.mk.injEq] at e ⊢ <;> simp_all <;> omega
    · intro z hz
      have eq := (SunProduct.mem_roots p).mp hz
      have nz : z ≠ 0 := by rintro rfl; simp [mn] at eq
      have : NeZero z := ⟨nz⟩
      have ht := ZMod.val_lt z
      have pos : 0<z.val := by
        by_contra! h
        have e : z.val=0 := by omega
        exact nz (by rw [←ZMod.natCast_zmod_val z,e];simp)
      by_cases h : z.val≤2*m
      · exact ⟨(z.val,false),mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,h⟩,
          (euler _ pos ht).mpr (by simpa using eq)⟩,mem_univ _⟩,by simp [f]⟩
      · have zneg : (-z).val=p-z.val := ZMod.val_neg_of_ne_zero z
        have pos' : 0<(-z).val := by omega
        have lt' := ZMod.val_lt (-z)
        exact ⟨((-z).val,true),mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨pos',by omega⟩,
          (euler _ pos' lt').mpr (by simp [eq])⟩,mem_univ _⟩,by simp [f]⟩
  have div : 2*m ∣ p-1 := ⟨2,by omega⟩
  rw [SunProduct.card_roots p div, card_product] at key
  simp only [card_univ,Fintype.card_bool] at key
  omega

/-- The registered quarter count gives the quartic residue character of two. -/
theorem nine {p m : ℕ} (hp : p.Prime) (he : p=4*m+1) (h9 : p%16=9) :
    (2 : ZMod p)^m = (-1 : ZMod p)^R p :=
  product_at_card hp he h9 (qcard hp he)
end SunNine


namespace SunDescent
open Finset

def H (p : ℕ) : Finset ℕ := Ico 1 (p / 2 + 1)
def fold (p y : ℕ) : ℕ := min (y % p) (p - y % p)
def D (p c : ℕ) : ℕ := ((H p).filter (fun x => fold p (c*x) < x)).card

private theorem carry {p t x : ℕ} (hp : 0<p) (hx : 2*x<p)
    (hne : (t+2*x)%p ≠ 0) :
    (t+2*x)/p = t/p + (if fold p (t+x) < x then 1 else 0) := by
  let r := t%p
  have hr : r<p := Nat.mod_lt _ hp
  have he : p*(t/p)+r=t := by simpa [r,add_comm] using Nat.mod_add_div t p
  have hsplit (y : ℕ) : t+y = p*(t/p)+(r+y) := by rw [←Nat.add_assoc, he]
  rw [hsplit, Nat.mul_add_div hp]
  unfold fold
  rw [hsplit x, Nat.mul_add_mod]
  rw [hsplit, Nat.mul_add_mod] at hne
  have hstrict : r+2*x ≠ p := by rintro h; simp [h] at hne
  by_cases h : r+2*x < p
  · rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt (show r+x<p by omega)]
    simp only [min_lt_iff]
    split_ifs <;> omega
  · have div : (r+2*x)/p = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [div]
    simp only [min_lt_iff]
    by_cases h' : r+x<p
    · rw [Nat.mod_eq_of_lt h']; split_ifs <;> omega
    · rw [Nat.mod_eq_sub_mod (by omega : p≤r+x),Nat.mod_eq_of_lt (by omega)]
      split_ifs <;> omega

private theorem even_lift {p : ℕ} [prime : Fact p.Prime] (hp : p≠2)
    (a : ℕ) (odd : a%2=1) (hm : ¬ p∣a) (hh : ¬ p∣a+2) :
    (-1 : ℤ)^(D p (a+1))=legendreSym p (((a+1:ℕ):ℤ)^2-1) := by
  have hs : (∑ x ∈ H p, x*(a+2)/p) = (∑ x ∈ H p, x*a/p) + D p (a+1) := by
    rw [D, card_filter, ←sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    obtain ⟨xl,xh⟩ := mem_Ico.mp hx
    have oddp := (Nat.Prime.mod_two_eq_one_iff_ne_two prime.out).mpr hp
    have xp : x<p := by omega
    have xnd : ¬p∣x := fun h => (Nat.le_of_dvd (by omega) h).not_gt xp
    have hh' : ¬p∣x*(a+2) := by simpa only [prime.out.dvd_mul,not_or] using And.intro xnd hh
    have nz : (x*a+2*x)%p ≠ 0 := by
      have eq : x*a+2*x=x*(a+2) := by ring
      simpa [eq,Nat.dvd_iff_mod_eq_zero] using hh'
    rw [show x*(a+2)=x*a+2*x by ring, show (a+1)*x=x*a+x by ring]
    exact carry prime.out.pos (by omega) nz
  have h1 := ZMod.eisenstein_lemma hp (a:=a) odd
    (fun h => hm ((ZMod.natCast_eq_zero_iff ..).mp h))
  have h2 := ZMod.eisenstein_lemma hp (a:=a+2) (by omega)
    (fun h => hh ((ZMod.natCast_eq_zero_iff ..).mp h))
  change legendreSym p _ = (-1) ^ (∑ x ∈ H p, x*a/p) at h1
  change legendreSym p _ = (-1) ^ (∑ x ∈ H p, x*(a+2)/p) at h2
  rw [hs, pow_add] at h2
  have eq : (((a+1:ℕ):ℤ)^2-1)=(a:ℤ)*((a+2:ℕ):ℤ) := by push_cast; ring
  rw [eq,legendreSym.mul,h1,h2,←mul_assoc,←sq]
  rw [←h1, legendreSym.sq_one _ (by exact_mod_cast (show (a : ZMod p) ≠ 0 from fun h => hm ((ZMod.natCast_eq_zero_iff ..).mp h))), one_mul]

theorem descent_field {p : ℕ} [prime : Fact p.Prime] (hp : p ≠ 2) (c : ℕ)
    (hm : (c : ZMod p) ≠ 1) (hh : (c : ZMod p) ≠ -1) :
    (-1 : ℤ)^(D p c) = legendreSym p ((c:ℤ)^2-1) := by
  have oddp := (Nat.Prime.mod_two_eq_one_iff_ne_two prime.out).mpr hp
  obtain ⟨e, even, pos, modEq⟩ :
      ∃ e : ℕ, e%2=0 ∧ 0<e ∧ (e : ZMod p) = c := by
    by_cases he : c%2=0
    · refine ⟨c+p+p,by omega,by have := prime.out.pos; omega,?_⟩
      simp
    · exact ⟨c+p,by omega,by have := prime.out.pos; omega,by simp⟩
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have ha : a%2=1 := by omega
  have modA : (a : ZMod p) + 1 = c := by simpa using modEq
  have hn1 : ¬ p ∣ a := by
    intro hd
    rw [(ZMod.natCast_eq_zero_iff ..).mpr hd,zero_add] at modA
    exact hm modA.symm
  have hn2 : ¬ p ∣ a+2 := by
    intro hd
    have hz := (ZMod.natCast_eq_zero_iff (a+2) p).mpr hd
    push_cast at hz
    apply hh
    linear_combination -modA + hz
  have hD : D p (a+1) = D p c := by
    unfold D fold
    congr 1
    apply filter_congr
    intro x _
    have same := (ZMod.natCast_eq_natCast_iff ((a+1)*x) (c*x) p).mp
      (by push_cast; rw [modA])
    change (a+1)*x%p = c*x%p at same
    rw [same]
  rw [←hD, even_lift hp a ha hn1 hn2]
  unfold legendreSym
  push_cast
  rw [modA]


end SunDescent

namespace SunCross
open Finset
open scoped BigOperators Classical

section
variable {V I : Type*} [LinearOrder V] [Fintype V] [Fintype I]

/-- Each unequal-label pair occurs in increasing order. -/
abbrev Edge (f : V → ℕ) := {w : V × V // w.1 < w.2 ∧ f w.1 ≠ f w.2}

noncomputable def edge {f : V → ℕ} (x y : V) (h : f x ≠ f y) : Edge f := by
  classical
  by_cases hxy : x < y
  · exact ⟨(x,y),hxy,h⟩
  · exact ⟨(y,x),lt_of_le_of_ne (le_of_not_gt hxy) (fun e => h (congrArg f e.symm)),h.symm⟩

/-- A labelled edge contributes one iff its smaller endpoint has the greater output. -/
def bit {f : V → ℕ} (w : Edge f) : ZMod 2 :=
  if f w.val.2 < f w.val.1 then 1 else 0

private theorem bit_edge {f : V → ℕ} (x y : V) (h : f x ≠ f y) :
    bit (edge x y h) =
      if x<y then (if f y<f x then 1 else 0) else (if f x<f y then 1 else 0) := by
  by_cases H : x<y <;> simp [edge,bit,H]

theorem two_arrows {f : V → ℕ} (x y z : V) (hy : f x ≠ f y)
    (hz : f x ≠ f z) (he : f y = f z) :
    bit (edge x y hy) + bit (edge x z hz) =
      (if y<x then 1 else 0) + (if z<x then 1 else 0) := by
  have hn : x ≠ y := fun e => hy (congrArg f e)
  have hm : x ≠ z := fun e => hz (congrArg f e)
  rcases lt_or_gt_of_ne hn with H|H <;> rcases lt_or_gt_of_ne hm with J|J <;>
    rcases lt_or_gt_of_ne hz with G|G <;>
    simp [bit_edge,H,J,not_lt_of_gt H,not_lt_of_gt J,he,G,not_lt_of_gt G] <;> decide

/-- A family of orientations gives two equal-labelled outgoing destinations at
each source and index. Its undirected edges cover all unequal-label pairs once. -/
theorem directed_parity (f : V → ℕ) (g : I → V → Bool → V)
    (unlike : ∀ i x b, f x ≠ f (g i x b))
    (same : ∀ i x, f (g i x false) = f (g i x true))
    (partition : Function.Bijective (fun q : I × V × Bool =>
      edge q.2.1 (g q.1 q.2.1 q.2.2) (unlike q.1 q.2.1 q.2.2))) :
    (∑ w : Edge f, bit w) =
    ∑ i : I, ∑ x : V, ((if g i x false < x then 1 else 0 : ZMod 2) +
                         (if g i x true < x then 1 else 0 : ZMod 2)) := by
  classical
  let e := Equiv.ofBijective _ partition
  calc
    _ = ∑ q : I × V × Bool, bit (e q) := (Equiv.sum_comp e bit).symm
    _ = _ := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro x _
      simpa [e,add_comm] using two_arrows x (g i x false) (g i x true)
        (unlike i x false) (unlike i x true) (same i x)

end
end SunCross

namespace SunCross
open Finset

variable {V A : Type*} [LinearOrder V] [DecidableEq A]
variable {f : V → ℕ}

theorem edge_eq_iff (x y z w : V) (hx : f x ≠ f y) (hz : f z ≠ f w) :
    edge x y hx = edge z w hz ↔ (x=z ∧ y=w) ∨ (x=w ∧ y=z) := by
  have a : x ≠ y := fun h => hx (congrArg f h)
  have b : z ≠ w := fun h => hz (congrArg f h)
  rcases lt_or_gt_of_ne a with H|H <;> rcases lt_or_gt_of_ne b with J|J <;>
    simp [edge,H,J,not_lt_of_gt H,not_lt_of_gt J] <;> grind

/-- Choosing one of the two ratios certifies the coverage condition of directed_parity. -/
theorem oriented_bij (T : Finset A) (ratio : V → V → A)
    (g : T → V → Bool → V) (unlike : ∀ i x b, f x ≠ f (g i x b))
    (orient : ∀ x y, f x ≠ f y → (ratio x y ∈ T ↔ ratio y x ∉ T))
    (image : ∀ (i:T) x y, (∃ b, g i x b = y) ↔ ratio x y = i.val)
    (inj : ∀ i x, Function.Injective (g i x)) :
    Function.Bijective (fun q : T × V × Bool =>
      edge q.2.1 (g q.1 q.2.1 q.2.2) (unlike q.1 q.2.1 q.2.2)) := by
  classical
  have rel (i:T) (x:V) (b:Bool) : ratio x (g i x b) = i.val :=
    (image i _ _).mp ⟨b,rfl⟩
  constructor
  · rintro ⟨i,x,b⟩ ⟨j,y,c⟩ h
    change edge x (g i x b) _ = edge y (g j y c) _ at h
    rcases (edge_eq_iff _ _ _ _ _ _).mp h with ⟨rfl,h⟩|⟨h1,h2⟩
    · have e : i=j := Subtype.ext ((rel i x b).symm.trans ((congrArg (ratio x) h).trans (rel j x c)))
      subst j
      rw [inj i x h]
    · have a := rel i x b
      have b' := rel j y c
      have m : ratio x (g i x b) ∈ T := a ▸ i.property
      have n := (orient _ _ (unlike i x b)).mp m
      rw [h2,h1,b'] at n
      exact (n j.property).elim
  · rintro ⟨⟨x,y⟩,hxy,hn⟩
    by_cases h : ratio x y ∈ T
    · let i : T := ⟨ratio x y,h⟩
      obtain ⟨b,hb⟩ := (image i x y).mpr rfl
      refine ⟨(i,x,b),?_⟩
      apply Subtype.ext
      simp [edge,hb,hxy]
    · have m : ratio y x ∈ T := by simpa using (orient _ _ hn).not.mp h
      let i : T := ⟨ratio y x,m⟩
      obtain ⟨b,hb⟩ := (image i y x).mpr rfl
      refine ⟨(i,y,b),?_⟩
      apply Subtype.ext
      simp [edge,hb,not_lt_of_gt hxy]

end SunCross

namespace SunHalf
open Finset
abbrev V (p : ℕ) := ↥(Ico 1 (p/2+1))

variable {p : ℕ} [Fact p.Prime]
def val (x : V p) : ZMod p := (x.val:ZMod p)
def low (z : ZMod p) := min z.val (-z).val

theorem coe_low (z : ZMod p) : (low z : ZMod p) = z ∨ (low z : ZMod p) = -z := by
  by_cases h : z.val ≤ (-z).val
  · exact Or.inl (by simp [low,min_eq_left h])
  · exact Or.inr (by simp [low,min_eq_right (le_of_not_ge h)])

theorem low_neg (z : ZMod p) : low (-z) = low z := by simp [low,min_comm]

theorem valnum (x : V p) : (val x).val = x.val := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp x.property
  have hp := (Fact.out : p.Prime).two_le
  simp [val, ZMod.val_natCast, Nat.mod_eq_of_lt (show x.val < p by omega)]

theorem ne0 (x : V p) : val x ≠ 0 := by
  have h := valnum x
  have ha := (mem_Ico.mp x.property).1
  intro eq
  simp [eq] at h
  omega

theorem low_self (x : V p) : low (val x) = x.val := by
  have : NeZero (val x) := ⟨ne0 x⟩
  have hb := (mem_Ico.mp x.property).2
  simp [low,ZMod.val_neg_of_ne_zero,valnum,min_eq_left (show x.val≤p-x.val by omega)]

def rep (z : ZMod p) (hz : z ≠ 0) : V p := by
  refine ⟨low z, mem_Ico.mpr ?_⟩
  have : NeZero z := ⟨hz⟩
  have hp := ZMod.val_lt z
  have ha : 0 < z.val := Nat.pos_of_ne_zero (fun e => hz (by rw [←ZMod.natCast_zmod_val z,e];simp))
  rw [low,ZMod.val_neg_of_ne_zero]
  omega

theorem rep_iff (z : ZMod p) (hz : z≠0) (y : V p) :
    rep z hz = y ↔ val y=z ∨ val y= -z := by
  constructor
  · rintro rfl
    exact coe_low z
  · intro h
    apply Subtype.ext
    change low z = y.val
    rcases h with h|h
    · rw [←h,low_self]
    · rw [←low_neg,←h,low_self]

theorem pow_four_roots (t x y : ZMod p) (ht : t^2= -1) :
    x^4 = y^4 ↔ (x=y ∨ x= -y) ∨ (x=t*y ∨ x= -(t*y)) := by
  constructor
  · intro e
    have h : (x^2)^2=(y^2)^2 := by simpa [←pow_mul] using e
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
    · exact Or.inl (sq_eq_sq_iff_eq_or_eq_neg.mp h)
    · exact Or.inr <| sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [mul_pow,ht,h];ring)
  · have H : t^4=1 := by calc
        t^4 = (t^2)^2 := by ring
        _ = 1 := by rw [ht];ring
    rintro ((rfl|rfl)|(rfl|rfl))
    · rfl
    · ring
    · rw [mul_pow,H,one_mul]
    · calc (-(t*y))^4 = (t*y)^4 := by ring
           _ = y^4 := by rw [mul_pow,H,one_mul]


def lab (x : V p) : ℕ := ((val x)^16).val
def ratio (x y : V p) : ZMod p := (val y / val x)^4

theorem ratio_symm (x y : V p) : ratio y x = (ratio x y)⁻¹ := by rw [ratio,ratio,←inv_pow,inv_div]

theorem unequal_iff (x y : V p) :
    lab x ≠ lab y ↔ (ratio x y)^4 ≠ 1 := by
  have E : lab x = lab y ↔ (ratio x y)^4=1 := by
    rw [lab,lab,ratio,←pow_mul,div_pow, div_eq_one_iff_eq (pow_ne_zero _ (ne0 x))]
    change ((val x)^16).val = ((val y)^16).val ↔ (val y)^16 = (val x)^16
    constructor
    · intro h;exact (ZMod.val_injective p h).symm
    · intro h;rw [h]
  exact not_congr E

def arrow (u t : ZMod p) (hu : u≠0) (ht : t≠0) (x : V p) (b : Bool) : V p :=
  if b then rep (t*(u*val x)) (mul_ne_zero ht (mul_ne_zero hu (ne0 x)))
  else rep (u*val x) (mul_ne_zero hu (ne0 x))

theorem exists_arrow (u t : ZMod p) (hu : u≠0) (ht : t≠0) (ht2 : t^2= -1)
    (x y : V p) : (∃ b, arrow u t hu ht x b = y) ↔ ratio x y = u^4 := by
  have e : ratio x y = u^4 ↔ (val y)^4=(u*val x)^4 := by
    rw [ratio,div_pow,div_eq_iff (pow_ne_zero _ (ne0 x)),mul_pow]
  rw [e,pow_four_roots t _ _ ht2]
  constructor
  · rintro ⟨b,h⟩
    cases b with
    | false => exact Or.inl ((rep_iff _ (mul_ne_zero hu (ne0 x)) _).mp h)
    | true => exact Or.inr ((rep_iff _ (mul_ne_zero ht (mul_ne_zero hu (ne0 x))) _).mp h)
  · rintro (h|h)
    · exact ⟨false,(rep_iff _ (mul_ne_zero hu (ne0 x)) _).mpr h⟩
    · exact ⟨true,(rep_iff _ (mul_ne_zero ht (mul_ne_zero hu (ne0 x))) _).mpr h⟩

end SunHalf

namespace SunDescent
open Finset SunHalf

variable {p : ℕ} [prime : Fact p.Prime]

private theorem lab_value (x : V p) : lab x = x.val^16%p := by
  change ((x.val:ZMod p)^16).val=_
  rw [←Nat.cast_pow, ZMod.val_natCast]

theorem source_count (hp : p ≠ 2) :
    (N p : ZMod 2) =
      ∑ w : SunCross.Edge (lab (p:=p)), SunCross.bit w := by
  classical
  have oddp := (Nat.Prime.mod_two_eq_one_iff_ne_two prime.out).mpr hp
  unfold SunCross.bit
  rw [sum_boole]
  congr 1
  unfold N
  let dst := (univ : Finset (SunCross.Edge (lab (p:=p)))).filter
    fun w => lab w.val.2 < lab w.val.1
  change _ = dst.card
  symm
  apply card_bij (fun (w : SunCross.Edge (lab (p:=p))) _ => (w.val.1.val,w.val.2.val))
  · rintro ⟨⟨x,y⟩,ord,hn⟩ hw
    have plus : lab y < lab x := (mem_filter.mp hw).2
    have xh := mem_Ico.mp x.property
    have yh := mem_Ico.mp y.property
    change x.val < y.val at ord
    simpa only [mem_filter, mem_product, mem_range, ←lab_value] using
      (show (x.val<p ∧ y.val<p) ∧ 0<x.val ∧ x.val<y.val ∧ 2*y.val<p ∧ lab y<lab x by omega)
  · rintro ⟨⟨x,y⟩,h⟩ _ ⟨⟨a,b⟩,h'⟩ _ eq
    apply Subtype.ext
    exact Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (Subtype.ext (congrArg Prod.snd eq))
  · rintro ⟨a,b⟩ hw
    obtain ⟨_,ha,hab,hb,hl⟩ := mem_filter.mp hw
    let x : V p := ⟨a,mem_Ico.mpr (by omega)⟩
    let y : V p := ⟨b,mem_Ico.mpr (by omega)⟩
    have h : lab y<lab x := by simpa only [lab_value] using hl
    exact ⟨⟨(x,y),hab,h.ne'⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem fold_count (c : ZMod p) (hc : c ≠ 0) :
    (D p c.val : ZMod 2) = ∑ x : V p,
      if rep (c*val x) (mul_ne_zero hc (ne0 x)) < x then 1 else 0 := by
  classical
  unfold D
  rw [card_filter, Nat.cast_sum]
  change (∑ x ∈ Ico 1 (p/2+1), _) = _
  rw [←sum_attach]
  apply sum_congr rfl
  intro x _
  have : NeZero (c*val x) := ⟨mul_ne_zero hc (ne0 x)⟩
  change ((if fold p (c.val*x.val)<x.val then 1 else 0 : ℕ) : ZMod 2) =
    if low (c*val x)<x.val then 1 else 0
  have h : ((c*val x).val)=(c.val*x.val)%p := by
    simp only [ZMod.val_mul,valnum]
  simp only [fold,low,ZMod.val_neg_of_ne_zero,h]
  split <;> simp_all

theorem sign_field (hp : p ≠ 2) (c : ZMod p) (hm : c ≠ 1) (hh : c ≠ -1) :
    (-1:ZMod p)^(D p c.val) = (c^2-1)^(p/2) := by
  have h := descent_field hp c.val (by simpa using hm) (by simpa using hh)
  have e := congrArg (Int.cast (R:=ZMod p)) h
  simpa only [Int.cast_pow, Int.cast_neg, Int.cast_one,legendreSym.eq_pow,
    Int.cast_sub, Int.cast_natCast,ZMod.natCast_zmod_val] using e

end SunDescent

namespace SunDarts
open SunHalf SunProduct Finset
noncomputable section
variable {p m : ℕ} [Fact p.Prime]

abbrev L (p m : ℕ) [Fact p.Prime] := reps p m (m.gcd 4)

theorem allowed (_hp:p=4*m+1) (i : L p m) : (i.val)^4 ≠ 1 := by
  obtain ⟨a,b⟩ := mem_sdiff.mp (mem_filter.mp i.property).1
  exact fun e => b ((mem_kernel p a).mpr e)

noncomputable def u (hp:p=4*m+1) (i : L p m) :=
  (fourth_root p hp (mem_sdiff.mp (mem_filter.mp i.property).1).1).choose

theorem upow (hp:p=4*m+1) (i : L p m) : u hp i ^ 4=i.val :=
  (fourth_root p hp (mem_sdiff.mp (mem_filter.mp i.property).1).1).choose_spec

theorem unz (hp:p=4*m+1) (i : L p m) : u hp i ≠ 0 := by
  have hm : 0 < m := by have := (Fact.out:p.Prime).one_lt;omega
  have r := (mem_roots p).mp (mem_sdiff.mp (mem_filter.mp i.property).1).1
  intro e
  rw [←upow hp i,e,zero_pow (by decide : 4≠0),zero_pow hm.ne'] at r
  exact zero_ne_one r

theorem fourth_not_one (hp:p=4*m+1) (i:L p m) : u hp i ^ 4 ≠ 1 := by
  intro h
  apply allowed hp i
  rw [←upow hp i,h,one_pow]

theorem orient (hp:p=4*m+1) (x y : V p) (hne : lab x ≠ lab y) :
    ratio x y ∈ L p m ↔ ratio y x ∉ L p m := by
  have belongs := fourth_power_mem p hp (div_ne_zero (ne0 y) (ne0 x))
  have outside := (mem_kernel p (b:=4) belongs).not.mpr ((unequal_iff x y).mp hne)
  have hx : ratio x y ∈ diff p m (m.gcd 4) := mem_sdiff.mpr ⟨belongs,outside⟩
  have hm : 0 < m := by have := (Fact.out:p.Prime).one_lt;omega
  have par : Even (m.gcd 4) ∨ Odd m := by
    rcases Nat.even_or_odd m with ev|od
    · exact Or.inl (even_iff_two_dvd.mpr (Nat.dvd_gcd ev.two_dvd (by decide)))
    · exact Or.inr od
  obtain ⟨dis,cover⟩:=split_reps p hm par
  rw [ratio_symm x y]
  have mirror (z : ZMod p) : z∈(L p m).image Inv.inv ↔ z⁻¹∈L p m := by
    constructor
    · rintro h
      obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      simpa using hb
    · exact fun h=>mem_image.mpr ⟨_,h,inv_inv _⟩
  rw [←mirror]
  rw [←cover] at hx
  exact ⟨fun h h' => disjoint_left.mp dis h h',fun h => (mem_union.mp hx).resolve_right h⟩

theorem t4 {t:ZMod p} (hh:t^2= -1) : t^4=1 :=
  calc t^4=(t^2)^2 := by ring
       _=1 := by rw [hh];ring

theorem tnz {t:ZMod p} (hh:t^2= -1) : t≠0 := by
  intro h;have H:=t4 hh;simp [h] at H

theorem inj_arrow (hp:p=4*m+1) {t:ZMod p} (hh:t^2= -1) (i:L p m) (x:V p) :
    Function.Injective (arrow (u hp i) t (unz hp i) (tnz hh) x) := by
  have : Fact (2<p) := ⟨by have := (Fact.out:p.Prime).one_lt;omega⟩
  let w := u hp i * val x
  have nz : w≠0 := mul_ne_zero (unz hp i) (ne0 x)
  suffices ne : rep w nz ≠ rep (t*w) (mul_ne_zero (tnz hh) nz) by
    intro b c h
    cases b <;> cases c <;> first | rfl | exact (ne h).elim | exact (ne h.symm).elim
  intro e
  have E := (rep_iff (t*w) (mul_ne_zero (tnz hh) nz) (rep w nz)).mp e.symm
  have D := coe_low w
  change val (rep w nz) = w ∨ val (rep w nz) = -w at D
  have h : t=1 ∨ t= -1 := by
    rcases E with h|h <;> rcases D with h'|h' <;> rw [h'] at h
    · exact Or.inl ((mul_right_cancel₀ nz) (by simpa using h.symm : t*w=1*w))
    · exact Or.inr ((mul_right_cancel₀ nz) (by simpa using h.symm : t*w=(-1)*w))
    · exact Or.inr ((mul_right_cancel₀ nz) (by linear_combination h : t*w=(-1)*w))
    · exact Or.inl ((mul_right_cancel₀ nz) (by linear_combination h : t*w=1*w))
  rcases h with rfl|rfl <;> simp at hh <;> exact ZMod.neg_one_ne_one hh.symm

theorem parity (hp:p=4*m+1) {t:ZMod p} (hh:t^2= -1) :
    (∑ w : SunCross.Edge (lab (p:=p)), SunCross.bit w) =
    ∑ i : L p m, ∑ x : V p,
      ((if arrow (u hp i) t (unz hp i) (tnz hh) x false < x then 1 else 0 : ZMod 2) +
       (if arrow (u hp i) t (unz hp i) (tnz hh) x true < x then 1 else 0 : ZMod 2)) := by
  let g (i:L p m) := arrow (u hp i) t (unz hp i) (tnz hh)
  have image (i:L p m) (x y : V p) : (∃ b, g i x b=y) ↔ ratio x y=i.val := by
    rw [←upow hp i]
    exact exists_arrow _ _ _ _ hh x y
  have valratio (i:L p m) (x:V p) (b:Bool) : ratio x (g i x b) = i.val := (image i x (g i x b)).mp ⟨b,rfl⟩
  have unlike (i:L p m) (x:V p) (b:Bool) : lab x≠lab (g i x b) :=
    (unequal_iff _ _).mpr (by rw [valratio];exact allowed hp i)
  have eqval (x y : V p) : (val y)^16 = (ratio x y)^4 * (val x)^16 := by
    rw [ratio,←pow_mul,div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (ne0 x))]
  have same (i:L p m) (x:V p) : lab (g i x false)=lab (g i x true) := by
    simp only [lab,eqval x (g i x false),eqval x (g i x true),valratio]
  exact SunCross.directed_parity lab g unlike same (SunCross.oriented_bij _ ratio g unlike (orient hp) image (inj_arrow hp hh))
end
end SunDarts

namespace SunProduct
open Finset
variable (p:ℕ) [Fact p.Prime]
theorem orient {m d:ℕ} (hm:0 < m) (par:Even d ∨ Odd m) {x:ZMod p} (hx:x∈diff p m d) :
    x∈reps p m d ↔ x⁻¹∉reps p m d := by
  obtain ⟨dis,split⟩:=split_reps p hm par
  constructor
  · rintro h h'
    exact disjoint_left.mp dis h (mem_image.mpr ⟨x⁻¹,h',inv_inv x⟩)
  · intro h
    rw [←split,mem_union] at hx
    exact hx.resolve_right (by rintro h';obtain ⟨y,hy,rfl⟩:=mem_image.mp h';exact h (by simpa using hy))


theorem all_factors {m:ℕ} (hp:p=4*m+1) :
    (∏x∈reps p m (m.gcd 4), (1-x)^(p/2))=sunSign p m := by
  rw [prod_pow,show p/2=2*m by omega,sunSign]

theorem combine_factors {t u:ZMod p} (ht:t^2=-1) :
    (u^2-1)^(p/2)*((t*u)^2-1)^(p/2)=(1-u^4)^(p/2) := by
  rw [←mul_pow,mul_pow t u 2,ht];congr 1;ring
end SunProduct

namespace SunAggregate
open Finset SunDarts SunProduct SunHalf SunDescent

private theorem neg_mod {p:ℕ} (n:ℕ) : (-1:ZMod p)^n=(-1:ZMod p)^(n%2) := by
  conv_lhs => rw [←Nat.mod_add_div n 2,pow_add,pow_mul]
  simp

theorem sign {p m:ℕ} (hp:p.Prime) (he:p=4*m+1) :
    letI : Fact p.Prime:=⟨hp⟩
    (-1:ZMod p)^(N p)=sunSign p m := by
  let : Fact p.Prime:=⟨hp⟩
  have prime2 : p≠2 := by omega
  obtain ⟨t,ht⟩:=sqrt_neg_one p he
  let c (i:L p m) := D p (u he i).val + D p (t*u he i).val
  have rc (i:L p m) : (∑ x : V p,
      ((if arrow (u he i) t (unz he i) (tnz ht) x false < x then 1 else 0 : ZMod 2) +
       (if arrow (u he i) t (unz he i) (tnz ht) x true < x then 1 else 0 : ZMod 2)))=(c i:ZMod 2) := by
    simp only [c,sum_add_distrib,Nat.cast_add]
    congr 1
    · exact (fold_count (u he i) (unz he i)).symm
    · simpa only [arrow,if_true,mul_assoc] using (fold_count (t*u he i) (mul_ne_zero (tnz ht) (unz he i))).symm
  have congruence := (source_count (p:=p) prime2).trans ((parity he ht).trans (sum_congr rfl fun i _=>rc i))
  rw [←Nat.cast_sum] at congruence
  have parity_eq := congrArg ZMod.val congruence
  simp only [ZMod.val_natCast] at parity_eq
  have exp (i:L p m) : (-1:ZMod p)^(c i)=(1-i.val)^(p/2) := by
    have uno := fourth_not_one he i
    have other : (t*u he i)^4≠1 := by rw [mul_pow,t4 ht,one_mul];exact uno
    have eliminate (v:ZMod p) (nf:v^4≠1) : v≠1 ∧ v≠ -1 := by
      constructor <;> rintro rfl <;> norm_num at nf
    obtain ⟨a,b⟩:=eliminate _ uno
    obtain ⟨a',b'⟩:=eliminate _ other
    simp only [c,pow_add,sign_field prime2 _ a b,sign_field prime2 _ a' b',combine_factors p ht,upow he i]
  calc
    _ = (-1:ZMod p)^(∑ i:L p m,c i) := by rw [neg_mod (N p),neg_mod (∑ i:L p m,c i),parity_eq]
    _ = ∏i:L p m, (1-i.val)^(p/2) := by rw [←prod_pow_eq_pow_sum];exact prod_congr rfl (fun i _=>exp i)
    _ = _ := (prod_coe_sort (L p m) (fun x : ZMod p => (1-x)^(p/2))).trans (all_factors p he)

end SunAggregate

namespace SunEnd
open OMA.S_oeis_a309012

private theorem parity {p u v : ℕ} [Fact p.Prime] [Fact (2<p)]
    (eq : (-1 : ZMod p)^u = (-1 : ZMod p)^v) : u%2 = v%2 := by
  have iff : Even u ↔ Even v := by
    rw [←neg_one_pow_eq_one_iff_even (R:=ZMod p) ZMod.neg_one_ne_one,
      ←neg_one_pow_eq_one_iff_even (R:=ZMod p) ZMod.neg_one_ne_one,eq]
  rw [Nat.even_iff,Nat.even_iff] at iff
  omega

theorem from_sign (sign : ∀ {p m : ℕ} [Fact p.Prime], p.Prime → p=4*m+1 →
    (-1:ZMod p)^(N p)=SunProduct.sunSign p m) :
    type_of% @OMA.S_oeis_a309012.main := by
  intro p hp h2
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (2<p) := ⟨by have := hp.two_le; omega⟩
  set m := p/4 with hm
  refine ⟨?_,?_,?_⟩
  · intro h
    have he : p=4*m+1 := by omega
    have e := (sign hp he).trans (SunProduct.one_mod_sixteen p he h)
    exact parity (v:=0) (by simpa using e)
  · intro h
    have he : p=4*m+1 := by omega
    exact parity (((sign hp he).trans (SunProduct.nine_mod_sixteen p he h)).trans (SunNine.nine hp he h))
  · rintro (h|h)
    · exact SunParity.three p hp h
    · have he : p=4*m+1 := by omega
      exact parity ((sign hp he).trans (SunProduct.five_mod_eight p he h))
end SunEnd

theorem OMA.solution : type_of% @OMA.S_oeis_a309012.main :=
  SunEnd.from_sign (fun hp he => SunAggregate.sign hp he)
