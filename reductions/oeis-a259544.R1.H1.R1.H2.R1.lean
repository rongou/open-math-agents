import OMAReductions.R_oeis_a259544_R1_H1_R1
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Forbidden last elements for sets with distinct subset means

The pairs of old subsets determine an explicit finite set of rational
numbers. An integer outside the old set extends it with distinct means
exactly when it avoids these numbers. Source: https://oeis.org/A259544.
-/

namespace OMA.R_oeis_a259544_R1_H1_R1_H2_R1
open OMA.S_oeis_a259544 Finset
open scoped BigOperators

private def total (u : Finset ℕ) : ℚ := ((∑ z ∈ u,z : ℕ):ℚ)
private def size (u : Finset ℕ) : ℚ := u.card

private def cross (u v : Finset ℕ) := total u * size v = total v * size u

private theorem cross_iff (u v : Finset ℕ) : cross u v ↔
    (∑ x ∈ u,x)*v.card=(∑ x ∈ v,x)*u.card := by
  unfold cross size total
  exact_mod_cast Iff.rfl

private def firstValue (u v : Finset ℕ) : ℚ :=
  (total v*(size u+1)-total u*size v)/size v

private def secondValue (u v : Finset ℕ) : ℚ :=
  (total v*(size u+1)-total u*(size v+1))/(size v-size u)

private def pairs (s : Finset ℕ) := s.powerset ×ˢ s.powerset

private def forbidden (s : Finset ℕ) : Finset ℚ :=
  (((pairs s).filter fun t => t.2.Nonempty).image fun t => firstValue t.1 t.2) ∪
  (((pairs s).filter fun t => t.1.card ≠ t.2.card).image fun t => secondValue t.1 t.2)

private theorem bad_iff (s : Finset ℕ) (x : ℚ) : x ∈ forbidden s ↔
    (∃ u v : Finset ℕ, u ⊆ s ∧ v ⊆ s ∧ v.Nonempty ∧ x=firstValue u v) ∨
    (∃ u v : Finset ℕ, u ⊆ s ∧ v ⊆ s ∧ u.card≠v.card ∧ x=secondValue u v) := by
  simp only [forbidden,pairs,mem_union,mem_image,mem_filter,mem_product,mem_powerset,Prod.exists]
  constructor
  · rintro (⟨u,v,⟨⟨us,vs⟩,ok⟩,rfl⟩|⟨u,v,⟨⟨us,vs⟩,ok⟩,rfl⟩)
    · exact Or.inl ⟨u,v,us,vs,ok,rfl⟩
    · exact Or.inr ⟨u,v,us,vs,ok,rfl⟩
  · rintro (⟨u,v,us,vs,ok,rfl⟩|⟨u,v,us,vs,ok,rfl⟩)
    · exact Or.inl ⟨u,v,⟨⟨us,vs⟩,ok⟩,rfl⟩
    · exact Or.inr ⟨u,v,⟨⟨us,vs⟩,ok⟩,rfl⟩

private theorem total_insert {x : ℕ} {u : Finset ℕ} (hx : x ∉ u) :
    total (insert x u)=(x:ℚ)+total u := by simp only [total,sum_insert hx,Nat.cast_add]

private theorem size_insert {x : ℕ} {u : Finset ℕ} (hx : x ∉ u) :
    size (insert x u)=size u+1 := by simp [size,card_insert_of_notMem hx]

private theorem first_collision {x : ℕ} {u v : Finset ℕ} (hu : x ∉ u) (hv : v.Nonempty) :
    cross (insert x u) v ↔ (x:ℚ)=firstValue u v := by
  have pos : 0<size v := by unfold size; exact_mod_cast card_pos.mpr hv
  rw [cross,total_insert hu,size_insert hu,firstValue,eq_div_iff pos.ne']
  constructor <;> intro h <;> linarith only [h]

private theorem second_collision {x : ℕ} {u v : Finset ℕ} (hu : x ∉ u) (hv : x ∉ v)
    (hc : u.card ≠ v.card) : cross (insert x u) (insert x v) ↔ (x:ℚ)=secondValue u v := by
  have ne : size v-size u ≠ 0 := sub_ne_zero.mpr (by unfold size; exact_mod_cast Ne.symm hc)
  rw [cross,total_insert hu,total_insert hv,size_insert hu,size_insert hv,secondValue,eq_div_iff ne]
  constructor <;> intro h <;> linarith only [h]

private theorem equal_size {s u v : Finset ℕ} {x : ℕ} (good : hasDistinctMeans s)
    (us : u ⊆ s) (vs : v ⊆ s) (hu : x ∉ u) (hv : x ∉ v)
    (hc : u.card=v.card) (he : cross (insert x u) (insert x v)) : u=v := by
  by_cases empty : u.card=0
  · have ev : v.card=0 := hc ▸ empty
    rw [card_eq_zero.mp empty,card_eq_zero.mp ev]
  have pu : u.Nonempty := card_pos.mp (by omega)
  have pv : v.Nonempty := card_pos.mp (by omega)
  have sz : size u=size v := by unfold size; exact_mod_cast hc
  have pos : 0<size v+1 := by unfold size; positivity
  rw [cross,total_insert hu,total_insert hv,size_insert hu,size_insert hv,sz] at he
  have sums := (mul_left_inj' pos.ne').mp he
  have st : total u=total v := by linarith only [sums]
  apply good u v us vs pu pv
  apply (cross_iff u v).mp
  simp only [cross,st,sz]

/-- The pairs of subsets of the old set determine exactly which new
integers lead to an equality between two distinct means. -/
theorem extension_iff {s : Finset ℕ} {x : ℕ} (good : hasDistinctMeans s) (fresh : x ∉ s) :
    hasDistinctMeans (insert x s) ↔ (x:ℚ) ∉ forbidden s := by
  constructor
  · intro full bad
    rcases (bad_iff _ _).mp bad with ⟨u,v,us,vs,vne,e⟩|⟨u,v,us,vs,hc,e⟩
    · have hu : x ∉ u := fun h => fresh (us h)
      have c := (cross_iff _ _).mp ((first_collision hu vne).mpr e)
      have eq := full (insert x u) v (insert_subset_insert x us)
        (vs.trans (subset_insert x s)) (insert_nonempty _ _) vne c
      exact fresh (vs (eq ▸ mem_insert_self x u))
    · have hu : x ∉ u := fun h => fresh (us h)
      have hv : x ∉ v := fun h => fresh (vs h)
      have c := (cross_iff _ _).mp ((second_collision hu hv hc).mpr e)
      have eq := full (insert x u) (insert x v) (insert_subset_insert x us) (insert_subset_insert x vs)
        (insert_nonempty _ _) (insert_nonempty _ _) c
      have counts := congrArg Finset.card eq
      simp only [card_insert_of_notMem hu,card_insert_of_notMem hv] at counts
      omega
  · intro allowed u v us vs pu pv hit
    have c := (cross_iff _ _).mpr hit
    have strip {w : Finset ℕ} (ws : w ⊆ insert x s) : w.erase x ⊆ s := by
      intro z hz
      exact (mem_insert.mp (ws (mem_erase.mp hz).2)).resolve_left (mem_erase.mp hz).1
    have old {w : Finset ℕ} (ws : w ⊆ insert x s) (absent : x ∉ w) : w ⊆ s := by
      simpa only [erase_eq_of_notMem absent] using strip ws
    have clash {w z : Finset ℕ} (ws : w ⊆ insert x s) (zs : z ⊆ insert x s)
        (xin : x ∈ w) (xout : x ∉ z) (nonempty : z.Nonempty) (same : cross w z) : False := by
      let a := w.erase x
      have ax : x ∉ a := notMem_erase x w
      have wa : insert x a=w := insert_erase xin
      have e := (first_collision ax nonempty).mp (wa.symm ▸ same)
      exact allowed ((bad_iff _ _).mpr (Or.inl ⟨a,z,strip ws,old zs xout,nonempty,e⟩))
    by_cases xu : x ∈ u
    · by_cases xv : x ∈ v
      · let a := u.erase x
        let b := v.erase x
        have ax : x ∉ a := notMem_erase x u
        have bx : x ∉ b := notMem_erase x v
        have ua : insert x a=u := insert_erase xu
        have vb : insert x b=v := insert_erase xv
        have cc : cross (insert x a) (insert x b) := by rw [ua,vb]; exact c
        by_cases count : a.card=b.card
        · have ab := equal_size good (strip us) (strip vs) ax bx count cc
          exact ua.symm.trans ((congrArg (insert x) ab).trans vb)
        · exact False.elim (allowed ((bad_iff _ _).mpr (Or.inr
            ⟨a,b,strip us,strip vs,count,(second_collision ax bx count).mp cc⟩)))
      · exact False.elim (clash us vs xu xv pv c)
    · by_cases xv : x ∈ v
      · exact False.elim (clash vs us xv xu pu (Eq.symm c))
      · exact good u v (old us xu) (old vs xv) pu pv hit

/-- A bounded interval of length one more than the number of forbidden
values always contains an admissible extension, if it is above the old set. -/
theorem bounded_extension {s : Finset ℕ} {M : ℕ} (good : hasDistinctMeans s)
    (bounded : ∀ z ∈ s, z ≤ M) :
    ∃ x : ℕ, M < x ∧ x ≤ M+(forbidden s).card+1 ∧ hasDistinctMeans (insert x s) := by
  let W := Icc (M+1) (M+(forbidden s).card+1)
  have wide : (forbidden s).card < W.card := by dsimp [W]; rw [Nat.card_Icc]; omega
  have inj : Function.Injective (fun z : ℕ => (z:ℚ)) := Nat.cast_injective
  have miss : ¬ W.image (fun z : ℕ => (z:ℚ)) ⊆ forbidden s := by
    intro sub
    have small := card_le_card sub
    rw [card_image_of_injective W inj] at small
    omega
  obtain ⟨r,hr,out⟩ := Finset.not_subset.mp miss
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
  obtain ⟨lo,hi⟩ := mem_Icc.mp hx
  have fresh : x ∉ s := fun h => (not_lt_of_ge (bounded _ h)) lo
  exact ⟨x,lo,hi,(extension_iff good fresh).mpr out⟩

theorem forbidden_card (s : Finset ℕ) : (forbidden s).card ≤ 2*(4^s.card) := by
  unfold forbidden
  apply (card_union_le _ _).trans
  have bound (f : Finset ℕ × Finset ℕ → ℚ) (p : Finset ℕ × Finset ℕ → Prop) [DecidablePred p] :
      (((pairs s).filter p).image f).card ≤ (pairs s).card :=
    card_image_le.trans (card_filter_le _ _)
  have both := Nat.add_le_add (bound (fun t => firstValue t.1 t.2) (fun t => t.2.Nonempty))
    (bound (fun t => secondValue t.1 t.2) (fun t => t.1.card≠t.2.card))
  have power : (pairs s).card=4^s.card := by
    rw [pairs,card_product,card_powerset,←mul_pow]
    norm_num
  simpa only [power,two_mul] using both

private def feasible (n M : ℕ) : Prop :=
  ∃ s : Finset ℕ, s.card=n ∧ (∀ x ∈ s, 0<x ∧ x≤M) ∧ hasDistinctMeans s

private theorem feasible_some (n : ℕ) : ∃ M, feasible n M := by
  induction n with
  | zero =>
    exact ⟨0,∅,rfl,by simp,by intro u v hu hv; simp_all⟩
  | succ n ih =>
    obtain ⟨M,s,sz,hs,good⟩ := ih
    obtain ⟨x,l,_,ok⟩ := bounded_extension good (fun z hz => (hs z hz).2)
    have fresh : x ∉ s := fun h => (not_lt_of_ge (hs _ h).2) l
    refine ⟨x,insert x s,by simp [fresh,sz],?_,ok⟩
    intro z hz
    rcases mem_insert.mp hz with rfl|h
    · exact ⟨by omega,le_rfl⟩
    · exact ⟨(hs _ h).1,(hs _ h).2.trans (Nat.le_of_lt l)⟩

private theorem realized (n : ℕ) : feasible n (a n) :=
  Nat.sInf_mem (s:={M | feasible n M}) (feasible_some n)

private theorem least {n M : ℕ} (h : feasible n M) : a n ≤ M := Nat.sInf_le (s:={z | feasible n z}) h

private theorem shift_down {s : Finset ℕ} {b : ℕ} (hb : ∀ z ∈ s, b ≤ z)
    (good : hasDistinctMeans s) : hasDistinctMeans (s.image fun z => z-b) := by
  let f := fun z : ℕ => z-b
  have inj {w : Finset ℕ} (ws : w ⊆ s) : Set.InjOn f (w:Set ℕ) := by
    intro i hi j hj eq
    have := hb i (ws hi)
    have := hb j (ws hj)
    dsimp only [f] at eq
    omega
  have sumid {w : Finset ℕ} (ws : w ⊆ s) :
      (∑ z ∈ w.image f,z)+w.card*b=∑ z ∈ w,z := by
    rw [sum_image (fun _ hi _ hj => inj ws hi hj)]
    calc (∑ z ∈ w,f z)+w.card*b = ∑ z ∈ w,(f z+b) := by simp [sum_add_distrib]
         _ = _ := sum_congr rfl fun z hz => Nat.sub_add_cancel (hb _ (ws hz))
  intro u v hu hv pu pv eq
  obtain ⟨l,ls,leq⟩ := subset_image_iff.mp hu
  obtain ⟨r,rs,req⟩ := subset_image_iff.mp hv
  change l.image f=u at leq
  change r.image f=v at req
  subst u
  subst v
  have lc := card_image_of_injOn (inj ls)
  have rc := card_image_of_injOn (inj rs)
  rw [lc,rc] at eq
  have equal : (∑ z ∈ l,z)*r.card=(∑ z ∈ r,z)*l.card := by
    rw [←sumid ls,←sumid rs]
    nlinarith only [eq]
  have lr := good l r ls rs (by simpa using pu) (by simpa using pv) equal
  rw [lr]

private theorem normalized {n M : ℕ} (hn : 0<n) (h : feasible n M) :
    ∃ s : Finset ℕ, s.card=n ∧ 1∈s ∧ (∀ x ∈ s, 0<x ∧ x≤M) ∧ hasDistinctMeans s := by
  obtain ⟨s,sz,bounds,good⟩ := h
  have nonempty : s.Nonempty := card_pos.mp (by omega)
  let m := s.min' nonempty
  have hm : m ∈ s := min'_mem _ _
  have mp := (bounds _ hm).1
  have below {x : ℕ} (hx : x ∈ s) : m ≤ x := min'_le _ _ hx
  let b := m-1
  let f := fun z : ℕ => z-b
  have inj : Set.InjOn f (s:Set ℕ) := by
    intro x hx y hy eq
    have := below hx
    have := below hy
    dsimp [f,b] at eq
    omega
  refine ⟨s.image f,(card_image_of_injOn inj).trans sz,mem_image.mpr ⟨m,hm,?_⟩,?_,?_⟩
  · dsimp [f,b]; omega
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have := below hy
    have := (bounds _ hy).2
    dsimp [f,b]; omega
  · exact shift_down (fun _ hx => (Nat.sub_le _ _).trans (below hx)) good

/-- The finite forbidden set is exact and has a uniform cardinal bound. -/
def H1 : Prop := ∀ (s : Finset ℕ) (x : ℕ), hasDistinctMeans s → x ∉ s →
  (hasDistinctMeans (insert x s) ↔ (x:ℚ) ∉ forbidden s) ∧ (forbidden s).card ≤ 2*(4^s.card)

theorem H1_holds : H1 := fun s _ h hx => ⟨extension_iff h hx, forbidden_card s⟩

/-- Every allowable last integer of each normalized prefix lies in the
explicit rational set of forbidden extensions. -/
def H2 : Prop := ∀ (n : ℕ) (s : Finset ℕ), 16<n → s.card+1=n → 1∈s →
  (∀ z ∈ s, 0<z) → hasDistinctMeans s → ∀ x : ℕ, (∀ z ∈ s, z<x) → x<2^(n-1) →
  (x:ℚ) ∈ forbidden s

theorem main : H1 → H2 → OMA.R_oeis_a259544_R1_H1_R1.H2 := by
  intro law covers n hn
  by_contra! small
  obtain ⟨t,sz,one,bd,good⟩ := normalized (by omega : 0<n) (realized n)
  have nonempty : t.Nonempty := ⟨1,one⟩
  let x := t.max' nonempty
  have xmax : x∈t := max'_mem _ _
  have mx (z : ℕ) (hz : z∈t) : z ≤ x := le_max' _ _ hz
  let s := t.erase x
  have fresh : x ∉ s := notMem_erase _ _
  have whole : insert x s=t := insert_erase xmax
  have cs : s.card+1=n := by rw [←whole,card_insert_of_notMem fresh] at sz; exact sz
  have xp : 1<x := by
    by_contra! low
    have sub : t ⊆ {1} := by
      intro y hy; have := (bd _ hy).1; have := mx _ hy; simp only [mem_singleton]; omega
    have := card_le_card sub
    simp only [card_singleton] at this
    omega
  have pos : ∀ z ∈ s, 0<z := fun z hz => (bd _ (mem_erase.mp hz).2).1
  have restricted : hasDistinctMeans s := fun u v us vs => good u v (us.trans (erase_subset _ _)) (vs.trans (erase_subset _ _))
  have top : ∀ z ∈ s, z<x := fun z hz => lt_of_le_of_ne (mx z (mem_erase.mp hz).2) (mem_erase.mp hz).1
  have forbiddenX := covers n s hn cs (mem_erase.mpr ⟨by omega,one⟩) pos restricted x top
    (lt_of_le_of_lt (bd x xmax).2 small)
  exact ((law s x restricted fresh).1.mp (whole.symm ▸ good)) forbiddenX

theorem equivalent : H2 ↔ OMA.R_oeis_a259544_R1_H1_R1.H2 := by
  refine ⟨main H1_holds,?_⟩
  intro large n s hn sz one pos good x top small
  by_contra missing
  have xp := top 1 one
  have fresh : x ∉ s := fun hx => (lt_irrefl x) (top x hx)
  have feasibleX : feasible n x := by
    refine ⟨insert x s,by simpa only [card_insert_of_notMem fresh] using sz,?_,
      (extension_iff good fresh).mpr missing⟩
    intro y hy
    rcases mem_insert.mp hy with rfl|h
    · exact ⟨by omega,le_rfl⟩
    · exact ⟨pos _ h,(top _ h).le⟩
  exact (not_lt_of_ge ((large n hn).trans (least feasibleX))) small

end OMA.R_oeis_a259544_R1_H1_R1_H2_R1
