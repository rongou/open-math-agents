import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Basic

open Finset
open scoped BigOperators

lemma layout_total (A : Fin 6 → Fin 19 → Bool) (C : Fin 19 → Finset (Fin 6))
    (column_form : ∀ p, C p = univ.filter fun a => A a p = true)
    (sizes : ∀ a, (univ.filter fun p => A a p = true).card = 5) :
    (∑ p : Fin 19, (C p).card) = 30 := by
  calc
    _ = ∑ p : Fin 19, ∑ a : Fin 6, if A a p = true then (1 : Nat) else 0 := by
      apply sum_congr rfl
      intro p _
      rw [← sum_filter, column_form p]
      simp
    _ = ∑ a : Fin 6, ∑ p : Fin 19, if A a p = true then (1 : Nat) else 0 := sum_comm
    _ = ∑ _a : Fin 6, (5 : Nat) := by
      apply sum_congr rfl
      intro a _
      rw [← sum_filter]
      simpa using sizes a
    _ = _ := by simp

lemma layout_counts (C : Fin 19 → Finset (Fin 6)) (total : (∑ p : Fin 19, (C p).card) = 30)
    (overlap : ∀ p q, p ≠ q → (C p ∩ C q).card ≤ 1) :
    let F := (univ.filter fun p => 2 ≤ (C p).card).image C
    (univ.filter fun p => 0 < (C p).card).card + ∑ T ∈ F, (T.card - 1) = 30 := by
  let shared := univ.filter fun p => 2 ≤ (C p).card
  let used := univ.filter fun p => 0 < (C p).card
  have using_columns : (shared : Set (Fin 19)).InjOn C := by
    intro p hp q hq same
    by_contra different
    have small := overlap p q different
    rw [same,inter_self] at small
    have many := (mem_filter.1 (mem_coe.1 hq)).2
    omega
  have split (p : Fin 19) : (C p).card =
      (if 0 < (C p).card then 1 else 0) +
      (if 2 ≤ (C p).card then (C p).card - 1 else 0) := by
    split_ifs <;> omega
  have sum_split : (∑ p : Fin 19, (C p).card) =
      used.card + ∑ p ∈ shared, ((C p).card - 1) := by
    calc
      _ = ∑ p : Fin 19, ((if 0 < (C p).card then 1 else 0) +
          (if 2 ≤ (C p).card then (C p).card - 1 else 0)) :=
        sum_congr rfl (fun p _ => split p)
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter, ← sum_filter]
        simp [used,shared]
  change used.card + ∑ T ∈ shared.image C, (T.card - 1) = 30
  rw [sum_image using_columns]
  exact sum_split.symm.trans total

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1.H1
  dsimp only
  rintro ⟨M,_,_,rowPairs,colPairs,aSizes,bSizes,cSizes,inside,_,U,hu,four,noTriple,eight,covered⟩
  let A (a : Fin 6) (p : Fin 19) := M (.inl a) (.inl p)
  let C (p : Fin 19) := univ.filter fun a : Fin 6 => A a p = true
  let F := (univ.filter fun p => 2 ≤ (C p).card).image C
  let Pairs := F.filter fun T => T.card = 2
  have count8 : Pairs.card = 8 := eight
  let used := univ.filter fun p => 0 < (C p).card
  have loc (p : Fin 19) (a : Fin 6) : a ∈ C p ↔ A a p = true := by simp [C]
  have at_most (p : Fin 19) : (C p).card ≤ 4 := by
    have seen := inside p
    change _ + 2 * (C p).card = 9 at seen
    omega
  have overlap (p q : Fin 19) (different : p ≠ q) : (C p ∩ C q).card ≤ 1 := by
    apply card_le_one.2
    intro a ha b hb
    have on_both (x : Fin 6) (hx : x ∈ C p ∩ C q) : A x p = true ∧ A x q = true := by
      obtain ⟨hp,hq⟩ := mem_inter.1 hx
      exact ⟨(loc p x).1 hp,(loc q x).1 hq⟩
    obtain ⟨_,_,same⟩ := colPairs (.inl p) (.inl q) (fun e => different (Sum.inl.inj e))
    exact Sum.inl.inj ((same (.inl a) (on_both a ha)).trans (same (.inl b) (on_both b hb)).symm)
  have sizes (T : Finset (Fin 6)) (ht : T ∈ F) : 2 ≤ T.card ∧ T.card ≤ 4 := by
    obtain ⟨p,hp,rfl⟩ := mem_image.1 ht
    exact ⟨(mem_filter.1 hp).2,at_most p⟩
  have uniq (T : Finset (Fin 6)) (ht : T ∈ F) (tFour : T.card = 4) : T = U := by
    by_contra different
    have small : (T ∩ U).card ≤ 1 := by
      obtain ⟨p,_,rfl⟩ := mem_image.1 ht
      obtain ⟨q,_,same⟩ := mem_image.1 hu
      rw [← same]
      exact overlap p q (fun equal => different ((congrArg C equal).trans same))
    have sum := card_union_add_card_inter T U
    have bound : (T ∪ U).card ≤ 6 :=
      (card_le_card (subset_univ _)).trans_eq (Fintype.card_fin _)
    omega
  have residue : F.erase U = Pairs := by
    ext T
    simp only [Pairs, mem_erase, mem_filter]
    constructor
    · rintro ⟨ne,ht⟩
      refine ⟨ht,?_⟩
      have ⟨lo,hi⟩ := sizes T ht
      have n3 := noTriple T ht
      have n4 : T.card ≠ 4 := fun eq => ne (uniq T ht eq)
      omega
    · rintro ⟨ht,two⟩
      refine ⟨?_,ht⟩
      intro eq
      rw [eq,four] at two
      omega
  have sumPairs : (∑ T ∈ Pairs, (T.card - 1)) = Pairs.card := by
    calc
      _ = ∑ _T ∈ Pairs, 1 := by
        apply sum_congr rfl
        intro T ht
        rw [(mem_filter.1 ht).2]
      _ = _ := by simp
  have sum := sum_erase_add F (fun T => T.card - 1) hu
  rw [residue,sumPairs,count8,four] at sum
  have usedCount : used.card + ∑ T ∈ F, (T.card - 1) = 30 :=
    layout_counts C (layout_total A C (fun _ => rfl) aSizes) overlap
  have allUsed : used = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,Fintype.card_fin]
    omega
  have nonempty (p : Fin 19) : (C p).Nonempty := by
    apply card_pos.1
    have hp : p ∈ used := allUsed ▸ mem_univ _
    exact (mem_filter.1 hp).2
  obtain ⟨p,_,point⟩ := mem_image.1 hu
  obtain ⟨q,_,other⟩ := mem_image.1 (mem_filter.1 covered).1
  change C p = U at point
  change C q = univ \ U at other
  have q_two : (C q).card = 2 := other.symm ▸ (mem_filter.1 covered).2
  have ne : p ≠ q := by
    intro same
    rw [← same,point,four] at q_two
    omega
  obtain ⟨l,hl,_⟩ := colPairs (.inl p) (.inl q) (fun e => ne (Sum.inl.inj e))
  have noHeavy (a : Fin 6) (hp : A a p = true) (hq : A a q = true) : False := by
    have hp' := (loc p a).2 hp
    have hq' := (loc q a).2 hq
    rw [point] at hp'
    rw [other] at hq'
    exact (mem_sdiff.1 hq').2 hp'
  cases l with
  | inl a => exact noHeavy a hl.1 hl.2
  | inr l =>
    cases l with
    | inr c =>
      let onLine := univ.filter fun x : Fin 19 => M (.inr (.inr c)) (.inl x) = true
      have one : onLine.card ≤ 1 := (cSizes c).le
      exact ne (card_le_one.1 one p (mem_filter.2 ⟨mem_univ _,hl.1⟩)
        q (mem_filter.2 ⟨mem_univ _,hl.2⟩))
    | inl b =>
      let onLine := univ.filter fun x : Fin 19 => M (.inr (.inl b)) (.inl x) = true
      have sz : onLine.card = 3 := bSizes b
      have newPoint : (onLine \ {p,q}).Nonempty := by
        apply sdiff_nonempty.2
        intro sub
        have le := card_le_card sub
        have lim : ({p,q} : Finset (Fin 19)).card ≤ 2 :=
          (card_insert_le p {q}).trans_eq (by simp)
        omega
      obtain ⟨t,ht⟩ := newPoint
      obtain ⟨onB,notOld⟩ := mem_sdiff.1 ht
      have tOnB := (mem_filter.1 onB).2
      have tp : t ≠ p := fun same => notOld (same ▸ mem_insert_self _ _)
      have tq : t ≠ q := fun same => notOld (same ▸ mem_insert_of_mem (mem_singleton_self _))
      obtain ⟨a,belongs⟩ := nonempty t
      have tOnA := (loc t a).1 belongs
      obtain ⟨_,_,unique⟩ := rowPairs (.inl a) (.inr (.inl b)) (by simp)
      by_cases inU : a ∈ U
      · have onA : A a p = true := (loc p a).1 (point.symm ▸ inU)
        exact tp (Sum.inl.inj ((unique (.inl t) ⟨tOnA,tOnB⟩).trans
          (unique (.inl p) ⟨onA,hl.1⟩).symm))
      · have outside : a ∈ univ \ U := mem_sdiff.2 ⟨mem_univ _,inU⟩
        have onA : A a q = true := (loc q a).1 (other.symm ▸ outside)
        exact tq (Sum.inl.inj ((unique (.inl t) ⟨tOnA,tOnB⟩).trans
          (unique (.inl q) ⟨onA,hl.2⟩).symm))
