import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Basic

-- Credit: @avivorly
open Finset
open scoped BigOperators

lemma third_point_for_disjoint_heavy_support
    (M : Fin 6 ⊕ (Fin 37 ⊕ Fin 68) → Fin 19 ⊕ Fin 92 → Bool)
    (rowPairs : ∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true)
    (colPairs : ∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true)
    (bSizes : ∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3)
    (cSizes : ∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1)
    (C : Fin 19 → Finset (Fin 6))
    (loc : ∀ p a, a ∈ C p ↔ M (.inl a) (.inl p) = true)
    (p q : Fin 19) (ne : p ≠ q) (apart : Disjoint (C p) (C q)) :
    ∃ t, t ≠ p ∧ t ≠ q ∧ Disjoint (C t) (C p ∪ C q) := by
  obtain ⟨l,hl,_⟩ := colPairs (.inl p) (.inl q) (fun e => ne (Sum.inl.inj e))
  cases l with
  | inl a =>
    exact False.elim (disjoint_left.1 apart ((loc p a).2 hl.1) ((loc q a).2 hl.2))
  | inr l =>
    cases l with
    | inr c =>
      let onLine := univ.filter fun x : Fin 19 => M (.inr (.inr c)) (.inl x) = true
      have one : onLine.card ≤ 1 := (cSizes c).le
      exact False.elim (ne (card_le_one.1 one p (mem_filter.2 ⟨mem_univ _,hl.1⟩)
        q (mem_filter.2 ⟨mem_univ _,hl.2⟩)))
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
      refine ⟨t,tp,tq,disjoint_left.2 ?_⟩
      intro a onT onOld
      have tOnA := (loc t a).1 onT
      obtain ⟨_,_,unique⟩ := rowPairs (.inl a) (.inr (.inl b)) (by simp)
      rcases mem_union.1 onOld with onP | onQ
      · exact tp (Sum.inl.inj ((unique (.inl t) ⟨tOnA,tOnB⟩).trans
          (unique (.inl p) ⟨(loc p a).1 onP,hl.1⟩).symm))
      · exact tq (Sum.inl.inj ((unique (.inl t) ⟨tOnA,tOnB⟩).trans
          (unique (.inl q) ⟨(loc q a).1 onQ,hl.2⟩).symm))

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

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H2_R1.H4 := by
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H2_R1.H4
  dsimp only
  rintro ⟨M,_,_,rowPairs,colPairs,aSizes,bSizes,cSizes,_,_,atMost,triples,pairs,p,q,pThree,qThree,union⟩
  let A (a : Fin 6) (p : Fin 19) := M (.inl a) (.inl p)
  let C (p : Fin 19) := univ.filter fun a : Fin 6 => A a p = true
  let F := (univ.filter fun p => 2 ≤ (C p).card).image C
  let x := (F.filter fun T => T.card = 2).card
  let y := (F.filter fun T => T.card = 3).card
  let used := univ.filter fun p => 0 < (C p).card
  have x_size : x = 7 := pairs
  have y_size : y = 2 := triples
  have loc (p : Fin 19) (a : Fin 6) : a ∈ C p ↔ A a p = true := by simp [C]
  have csize (T : Finset (Fin 6)) (ht : T ∈ F) : 2 ≤ T.card ∧ T.card ≤ 3 := by
    obtain ⟨r,hr,rfl⟩ := mem_image.1 ht
    exact ⟨(mem_filter.1 hr).2,atMost r⟩
  have per_support (T : Finset (Fin 6)) (ht : T ∈ F) :
      T.card-1 = (if T.card = 2 then 1 else 0) + (if T.card = 3 then 2 else 0) := by
    have limits := csize T ht
    split_ifs <;> omega
  have savings : (∑ T ∈ F, (T.card - 1)) = 11 := by
    calc
      _ = ∑ T ∈ F, ((if T.card = 2 then 1 else 0) + (if T.card = 3 then 2 else 0)) :=
        sum_congr rfl per_support
      _ = x + 2*y := by
        rw [sum_add_distrib,← sum_filter,← sum_filter]
        simp [x,y,Nat.mul_comm]
      _ = 11 := by rw [x_size,y_size]
  have overlap (p q : Fin 19) (different : p ≠ q) : (C p ∩ C q).card ≤ 1 := by
    apply card_le_one.2
    intro a ha b hb
    have on_both (z : Fin 6) (hz : z ∈ C p ∩ C q) : A z p = true ∧ A z q = true := by
      obtain ⟨hp,hq⟩ := mem_inter.1 hz
      exact ⟨(loc p z).1 hp,(loc q z).1 hq⟩
    obtain ⟨_,_,same⟩ := colPairs (.inl p) (.inl q) (fun e => different (Sum.inl.inj e))
    exact Sum.inl.inj ((same (.inl a) (on_both a ha)).trans (same (.inl b) (on_both b hb)).symm)
  have totals : used.card + ∑ T ∈ F, (T.card - 1) = 30 :=
    layout_counts C (layout_total A C (fun _ => rfl) aSizes) overlap
  have allUsed : used = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,Fintype.card_fin]
    omega
  change (C p).card = 3 at pThree
  change (C q).card = 3 at qThree
  change C p ∪ C q = univ at union
  have sum := card_union_add_card_inter (C p) (C q)
  rw [union,card_univ,Fintype.card_fin,pThree,qThree] at sum
  have emptyInter : (C p ∩ C q).card = 0 := by omega
  have apart := disjoint_iff_inter_eq_empty.2 (card_eq_zero.1 emptyInter)
  have diff : p ≠ q := by
    intro equal
    rw [equal,inter_self,qThree] at emptyInter
    omega
  obtain ⟨t,_,_,empty⟩ := third_point_for_disjoint_heavy_support M rowPairs colPairs bSizes cSizes
    C loc p q diff apart
  rw [union] at empty
  have in_use : t ∈ used := allUsed ▸ mem_univ _
  have found := card_pos.1 ((mem_filter.1 in_use).2)
  obtain ⟨a,ha⟩ := found
  exact disjoint_left.1 empty ha (mem_univ _)
