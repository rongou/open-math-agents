import OMAReductions.R_oeis_a261280_R2
import Mathlib

namespace OMA_a261280_R2_H1_Aux

open Finset Matrix
open scoped BigOperators

/-! ### Part 1: Finpartition insertion equivalence and Stirling numbers of the second kind -/

private lemma subtype_heq {α : Type*} {p q : α → Prop} {a b : α}
    (ha : p a) (hb : q b) (hpq : p = q) (hab : a = b) :
    HEq (⟨a, ha⟩ : Subtype p) (⟨b, hb⟩ : Subtype q) := by
  subst hpq
  subst hab
  exact HEq.rfl

private def finpartitionInsertEquiv {α : Type*} [DecidableEq α] (S : Finset α) (a₀ : α)
    (ha₀ : a₀ ∉ S) :
    Finpartition (insert a₀ S) ≃ Finpartition S ⊕ Σ P : Finpartition S, P.parts := by
  let toSum (Q : Finpartition (insert a₀ S)) : Finpartition S ⊕ Σ P : Finpartition S, P.parts :=
    let B₀ := Q.part a₀
    have hB₀_mem : B₀ ∈ Q.parts := Q.part_mem.mpr (Finset.mem_insert_self a₀ S)
    have ha₀_B₀ : a₀ ∈ B₀ := Q.mem_part_self.mpr (Finset.mem_insert_self a₀ S)
    if hsing : B₀ = {a₀} then
      Sum.inl
        { parts := Q.parts.erase {a₀}
          supIndep := Q.supIndep.subset (Finset.erase_subset _ _)
          sup_parts := by
            ext x
            simp only [Finset.mem_sup, id_eq, Finset.mem_erase]
            constructor
            · rintro ⟨C, ⟨hCne, hCmem⟩, hxC⟩
              have hxins : x ∈ insert a₀ S := Q.subset hCmem hxC
              have hxa : x ≠ a₀ := by
                intro hx
                rw [hx] at hxC
                have := Q.eq_of_mem_parts hCmem (hsing ▸ hB₀_mem) hxC (Finset.mem_singleton_self a₀)
                exact hCne this
              exact (Finset.mem_insert.mp hxins).resolve_left hxa
            · intro hxS
              have hxins : x ∈ insert a₀ S := Finset.mem_insert_of_mem hxS
              obtain ⟨C, hCmem, hxC⟩ := Q.exists_mem hxins
              refine ⟨C, ⟨?_, hCmem⟩, hxC⟩
              intro rfl
              exact ha₀ ((Finset.mem_singleton.mp hxC) ▸ hxS)
          bot_notMem := fun h => Q.bot_notMem (Finset.mem_of_mem_erase h) }
    else
      let B := B₀.erase a₀
      have hBne : B ≠ ∅ := by
        intro hB0
        apply hsing
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          by_contra hxa
          have : x ∈ B := Finset.mem_erase.mpr ⟨hxa, hx⟩
          rw [hB0] at this
          exact Finset.notMem_empty x this
        · rintro rfl; exact ha₀_B₀
      let P : Finpartition S :=
        { parts := insert B (Q.parts.erase B₀)
          supIndep := by
            rw [Finset.supIndep_iff_pairwiseDisjoint]
            intro C₁ hC₁ C₂ hC₂ hne
            show Disjoint C₁ C₂
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at hC₁ hC₂
            rcases hC₁ with rfl | ⟨hC₁ne, hC₁m⟩ <;> rcases hC₂ with rfl | ⟨hC₂ne, hC₂m⟩
            · exact (hne rfl).elim
            · exact (Q.disjoint hB₀_mem hC₂m hC₂ne.symm).mono_left (Finset.erase_subset a₀ B₀)
            · exact (Q.disjoint hC₁m hB₀_mem hC₁ne).mono_right (Finset.erase_subset a₀ B₀)
            · exact Q.disjoint hC₁m hC₂m hne
          sup_parts := by
            ext x
            simp only [Finset.mem_sup, id_eq, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨C, rfl | ⟨hCne, hCm⟩, hxC⟩
              · have hx1 := Finset.mem_erase.mp hxC
                exact (Finset.mem_insert.mp (Q.subset hB₀_mem hx1.2)).resolve_left hx1.1
              · have hxa : x ≠ a₀ := by
                  intro hx
                  rw [hx] at hxC
                  exact hCne (Q.eq_of_mem_parts hCm hB₀_mem hxC ha₀_B₀)
                exact (Finset.mem_insert.mp (Q.subset hCm hxC)).resolve_left hxa
            · intro hxS
              have hxa : x ≠ a₀ := fun h => ha₀ (h ▸ hxS)
              obtain ⟨C, hCm, hxC⟩ := Q.exists_mem (Finset.mem_insert_of_mem hxS)
              by_cases hCB : C = B₀
              · subst hCB
                exact ⟨B, Or.inl rfl, Finset.mem_erase.mpr ⟨hxa, hxC⟩⟩
              · exact ⟨C, Or.inr ⟨hCB, hCm⟩, hxC⟩
          bot_notMem := by
            simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_erase, not_or]
            exact ⟨hBne.symm, fun h => Q.empty_notMem_parts h.2⟩ }
      Sum.inr ⟨P, ⟨B, Finset.mem_insert_self B _⟩⟩
  let ofSum : Finpartition S ⊕ (Σ P : Finpartition S, P.parts) → Finpartition (insert a₀ S)
    | Sum.inl P =>
      { parts := insert {a₀} P.parts
        supIndep := by
          rw [Finset.supIndep_iff_pairwiseDisjoint]
          intro C₁ hC₁ C₂ hC₂ hne
          show Disjoint C₁ C₂
          simp only [Finset.mem_coe, Finset.mem_insert] at hC₁ hC₂
          rcases hC₁ with rfl | h1 <;> rcases hC₂ with rfl | h2
          · exact (hne rfl).elim
          · rw [Finset.disjoint_singleton_left]; exact fun h => ha₀ (P.subset h2 h)
          · rw [Finset.disjoint_singleton_right]; exact fun h => ha₀ (P.subset h1 h)
          · exact P.disjoint h1 h2 hne
        sup_parts := by
          ext x
          simp only [Finset.mem_sup, id_eq, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨C, rfl | hCm, hxC⟩
            · exact Or.inl (Finset.mem_singleton.mp hxC)
            · exact Or.inr (P.subset hCm hxC)
          · rintro (hx | hxS)
            · rw [hx]; exact ⟨{a₀}, Or.inl rfl, Finset.mem_singleton_self a₀⟩
            · obtain ⟨C, hCm, hxC⟩ := P.exists_mem hxS
              exact ⟨C, Or.inr hCm, hxC⟩
        bot_notMem := by
          simp only [Finset.bot_eq_empty, Finset.mem_insert, not_or]
          exact ⟨(Finset.singleton_ne_empty a₀).symm, P.empty_notMem_parts⟩ }
    | Sum.inr ⟨P, ⟨B, hB⟩⟩ =>
      { parts := insert (insert a₀ B) (P.parts.erase B)
        supIndep := by
          rw [Finset.supIndep_iff_pairwiseDisjoint]
          intro C₁ hC₁ C₂ hC₂ hne
          show Disjoint C₁ C₂
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at hC₁ hC₂
          rcases hC₁ with rfl | ⟨h1n, h1m⟩ <;> rcases hC₂ with rfl | ⟨h2n, h2m⟩
          · exact (hne rfl).elim
          · rw [Finset.disjoint_insert_left]
            exact ⟨fun h => ha₀ (P.subset h2m h), P.disjoint hB h2m h2n.symm⟩
          · rw [Finset.disjoint_insert_right]
            exact ⟨fun h => ha₀ (P.subset h1m h), P.disjoint h1m hB h1n⟩
          · exact P.disjoint h1m h2m hne
        sup_parts := by
          ext x
          simp only [Finset.mem_sup, id_eq, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨C, rfl | ⟨_, hCm⟩, hxC⟩
            · rcases Finset.mem_insert.mp hxC with hx | hxB
              · exact Or.inl hx
              · exact Or.inr (P.subset hB hxB)
            · exact Or.inr (P.subset hCm hxC)
          · rintro (hx | hxS)
            · rw [hx]; exact ⟨insert a₀ B, Or.inl rfl, Finset.mem_insert_self a₀ B⟩
            · obtain ⟨C, hCm, hxC⟩ := P.exists_mem hxS
              by_cases hCB : C = B
              · subst hCB
                exact ⟨insert a₀ C, Or.inl rfl, Finset.mem_insert_of_mem hxC⟩
              · exact ⟨C, Or.inr ⟨hCB, hCm⟩, hxC⟩
        bot_notMem := by
          simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_erase, not_or]
          exact ⟨(Finset.insert_ne_empty a₀ B).symm, fun h => P.empty_notMem_parts h.2⟩ }
  refine
    { toFun := toSum
      invFun := ofSum
      left_inv := ?_
      right_inv := ?_ }
  · intro Q
    dsimp [toSum]
    split_ifs with hsing
    · ext C
      change C ∈ insert {a₀} (Q.parts.erase {a₀}) ↔ C ∈ Q.parts
      have hmem : {a₀} ∈ Q.parts := hsing ▸ Q.part_mem.mpr (Finset.mem_insert_self a₀ S)
      rw [Finset.insert_erase hmem]
    · ext C
      change C ∈ insert (insert a₀ (Q.part a₀ |>.erase a₀))
        ((insert (Q.part a₀ |>.erase a₀) (Q.parts.erase (Q.part a₀))).erase (Q.part a₀ |>.erase a₀)) ↔
        C ∈ Q.parts
      have hB₀_mem : Q.part a₀ ∈ Q.parts := Q.part_mem.mpr (Finset.mem_insert_self a₀ S)
      have ha₀_B₀ : a₀ ∈ Q.part a₀ := Q.mem_part_self.mpr (Finset.mem_insert_self a₀ S)
      have hins : insert a₀ ((Q.part a₀).erase a₀) = Q.part a₀ := Finset.insert_erase ha₀_B₀
      have hnotmem : (Q.part a₀).erase a₀ ∉ Q.parts.erase (Q.part a₀) := by
        intro hm
        have h1 := Finset.mem_erase.mp hm
        have hdisj := Q.disjoint hB₀_mem h1.2 h1.1.symm
        have hne : ((Q.part a₀).erase a₀).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro he
          apply hsing
          ext x
          simp only [Finset.mem_singleton]
          constructor
          · intro hx
            by_contra hxa
            have : x ∈ (Q.part a₀).erase a₀ := Finset.mem_erase.mpr ⟨hxa, hx⟩
            rw [he] at this
            exact Finset.notMem_empty x this
          · rintro rfl; exact ha₀_B₀
        obtain ⟨y, hy⟩ := hne
        exact Finset.disjoint_left.mp hdisj (Finset.mem_of_mem_erase hy) hy
      rw [Finset.erase_insert hnotmem, hins, Finset.insert_erase hB₀_mem]
  · intro x
    rcases x with P | ⟨P, ⟨B, hB⟩⟩
    · set Q := ofSum (Sum.inl P)
      have hQparts : Q.parts = insert {a₀} P.parts := rfl
      have hpart : Q.part a₀ = {a₀} :=
        Q.part_eq_of_mem (hQparts ▸ Finset.mem_insert_self {a₀} P.parts)
          (Finset.mem_singleton_self a₀)
      have hnotmem : {a₀} ∉ P.parts := fun h => ha₀ (P.subset h (Finset.mem_singleton_self a₀))
      change toSum Q = Sum.inl P
      dsimp only [toSum]
      rw [dif_pos hpart]
      congr 1
      ext C
      change C ∈ Q.parts.erase {a₀} ↔ C ∈ P.parts
      rw [hQparts, Finset.erase_insert hnotmem]
    · set Q := ofSum (Sum.inr ⟨P, ⟨B, hB⟩⟩)
      have hQparts : Q.parts = insert (insert a₀ B) (P.parts.erase B) := rfl
      have hpart : Q.part a₀ = insert a₀ B :=
        Q.part_eq_of_mem (hQparts ▸ Finset.mem_insert_self (insert a₀ B) _)
          (Finset.mem_insert_self a₀ B)
      have ha₀B : a₀ ∉ B := fun h => ha₀ (P.subset hB h)
      have hne_sing : insert a₀ B ≠ {a₀} := by
        intro heq
        obtain ⟨y, hy⟩ := P.nonempty_of_mem_parts hB
        have : y ∈ ({a₀} : Finset α) := heq ▸ Finset.mem_insert_of_mem hy
        exact ha₀B ((Finset.mem_singleton.mp this) ▸ hy)
      have herase : (insert a₀ B).erase a₀ = B := Finset.erase_insert ha₀B
      have hnotmem : insert a₀ B ∉ P.parts.erase B := fun h =>
        ha₀ (P.subset (Finset.mem_of_mem_erase h) (Finset.mem_insert_self a₀ B))
      have hnot_sing : Q.part a₀ ≠ {a₀} := by rw [hpart]; exact hne_sing
      change toSum Q = Sum.inr ⟨P, ⟨B, hB⟩⟩
      dsimp only [toSum]
      rw [dif_neg hnot_sing]
      congr 1
      have hparts_eq : insert ((Q.part a₀).erase a₀) (Q.parts.erase (Q.part a₀)) = P.parts := by
        rw [hpart, herase, hQparts, Finset.erase_insert hnotmem, Finset.insert_erase hB]
      refine Sigma.ext (Finpartition.ext hparts_eq) ?_
      refine subtype_heq _ hB ?_ (by rw [hpart, herase])
      change (fun C => C ∈ insert ((Q.part a₀).erase a₀) (Q.parts.erase (Q.part a₀))) =
        (fun C => C ∈ P.parts)
      rw [hparts_eq]

private lemma finpartitionInsertEquiv_symm_card_inl {α : Type*} [DecidableEq α]
    (S : Finset α) (a₀ : α) (ha₀ : a₀ ∉ S) (P : Finpartition S) :
    ((finpartitionInsertEquiv S a₀ ha₀).symm (Sum.inl P)).parts.card = P.parts.card + 1 := by
  have hnotmem : {a₀} ∉ P.parts := fun h => ha₀ (P.subset h (Finset.mem_singleton_self a₀))
  change (insert {a₀} P.parts).card = P.parts.card + 1
  rw [Finset.card_insert_of_notMem hnotmem]

private lemma finpartitionInsertEquiv_symm_card_inr {α : Type*} [DecidableEq α]
    (S : Finset α) (a₀ : α) (ha₀ : a₀ ∉ S) (P : Finpartition S) (B : P.parts) :
    ((finpartitionInsertEquiv S a₀ ha₀).symm (Sum.inr ⟨P, B⟩)).parts.card = P.parts.card := by
  have hnotmem : insert a₀ B.val ∉ P.parts.erase B.val := fun h =>
    ha₀ (P.subset (Finset.mem_of_mem_erase h) (Finset.mem_insert_self a₀ B.val))
  change (insert (insert a₀ B.val) (P.parts.erase B.val)).card = P.parts.card
  rw [Finset.card_insert_of_notMem hnotmem, Finset.card_erase_add_one B.property]

private lemma card_finpartition_eq_stirlingSecond {α : Type*} [DecidableEq α] (S : Finset α) :
    ∀ j : ℕ, Fintype.card {P : Finpartition S // P.parts.card = j} =
      Nat.stirlingSecond S.card j := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro j
    have huniq : ∀ P : Finpartition (∅ : Finset α), P = Finpartition.empty (Finset α) := by
      intro P
      ext C
      simp [Finpartition.parts_eq_empty_iff.mpr rfl]
    cases j with
    | zero =>
      rw [Finset.card_empty, show Nat.stirlingSecond 0 0 = 1 by decide]
      haveI : Unique {P : Finpartition (∅ : Finset α) // P.parts.card = 0} :=
        { default := ⟨Finpartition.empty (Finset α), by simp [Finpartition.empty]⟩
          uniq := fun ⟨P, _⟩ => Subtype.ext (huniq P) }
      exact Fintype.card_unique
    | succ j =>
      rw [Finset.card_empty, Nat.stirlingSecond_zero_succ]
      apply Fintype.card_eq_zero_iff.mpr
      refine ⟨fun ⟨P, hP⟩ => ?_⟩
      rw [huniq P] at hP
      simp [Finpartition.empty] at hP
  | @insert a₀ S ha₀ ih =>
    intro j
    rw [Finset.card_insert_of_notMem ha₀]
    cases j with
    | zero =>
      rw [Nat.stirlingSecond_succ_zero]
      apply Fintype.card_eq_zero_iff.mpr
      refine ⟨fun ⟨P, hP⟩ => ?_⟩
      obtain ⟨C, hCP, _⟩ := P.exists_mem (Finset.mem_insert_self a₀ S)
      have hpos : 0 < P.parts.card := Finset.card_pos.mpr ⟨C, hCP⟩
      omega
    | succ j =>
      rw [Nat.stirlingSecond_succ_succ]
      let e := finpartitionInsertEquiv S a₀ ha₀
      let A := {Q : Finpartition (insert a₀ S) // Q.parts.card = j + 1}
      let Mid := {x : Finpartition S ⊕ Σ P : Finpartition S, P.parts // (e.symm x).parts.card = j + 1}
      let B := {P : Finpartition S // P.parts.card = j} ⊕
        Σ P : {P : Finpartition S // P.parts.card = j + 1}, P.val.parts
      have hAM : A ≃ Mid :=
        { toFun := fun ⟨Q, hQ⟩ => ⟨e Q, by rw [Equiv.symm_apply_apply]; exact hQ⟩
          invFun := fun ⟨x, hx⟩ => ⟨e.symm x, hx⟩
          left_inv := fun ⟨Q, _⟩ => Subtype.ext (e.symm_apply_apply Q)
          right_inv := fun ⟨x, _⟩ => Subtype.ext (e.apply_symm_apply x) }
      have hMB : Mid ≃ B :=
        { toFun := fun
            | ⟨Sum.inl P, h⟩ => Sum.inl ⟨P, by
                have hc := finpartitionInsertEquiv_symm_card_inl S a₀ ha₀ P
                change (e.symm (Sum.inl P)).parts.card = P.parts.card + 1 at hc
                omega⟩
            | ⟨Sum.inr ⟨P, C⟩, h⟩ => Sum.inr ⟨⟨P, by
                have hc := finpartitionInsertEquiv_symm_card_inr S a₀ ha₀ P C
                change (e.symm (Sum.inr ⟨P, C⟩)).parts.card = P.parts.card at hc
                omega⟩, C⟩
          invFun := fun
            | Sum.inl ⟨P, h⟩ => ⟨Sum.inl P, by
                have hc := finpartitionInsertEquiv_symm_card_inl S a₀ ha₀ P
                change (e.symm (Sum.inl P)).parts.card = P.parts.card + 1 at hc
                omega⟩
            | Sum.inr ⟨⟨P, h⟩, C⟩ => ⟨Sum.inr ⟨P, C⟩, by
                have hc := finpartitionInsertEquiv_symm_card_inr S a₀ ha₀ P C
                change (e.symm (Sum.inr ⟨P, C⟩)).parts.card = P.parts.card at hc
                omega⟩
          left_inv := fun
            | ⟨Sum.inl _, _⟩ => rfl
            | ⟨Sum.inr ⟨_, _⟩, _⟩ => rfl
          right_inv := fun
            | Sum.inl ⟨_, _⟩ => rfl
            | Sum.inr ⟨⟨_, _⟩, _⟩ => rfl }
      have hAB : A ≃ B := hAM.trans hMB
      rw [Fintype.card_congr hAB, Fintype.card_sum, Fintype.card_sigma, ih j]
      have hsig : (∑ P : {P : Finpartition S // P.parts.card = j + 1}, Fintype.card P.val.parts) =
          (j + 1) * Nat.stirlingSecond S.card (j + 1) := by
        have hconst : ∀ P : {P : Finpartition S // P.parts.card = j + 1},
            Fintype.card P.val.parts = j + 1 := fun P => by
          rw [Fintype.card_coe, P.property]
        simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul, ih (j + 1), mul_comm]
      rw [hsig, add_comm]

/-! ### Part 2: Coarsening bijection between {Q ≥ P} and Finpartition P.parts -/

private lemma finpart_le {α : Type*} [DecidableEq α] {S : Finset α}
    {P Q : Finpartition S} (h : P ≤ Q) {A : Finset α} (hA : A ∈ P.parts) :
    ∃ C ∈ Q.parts, A ⊆ C := by
  have h' : ∀ c, c ∈ P.parts → ∃ d ∈ Q.parts, c ⊆ d := h
  exact h' A hA

private def coarsenToFun {α : Type*} [DecidableEq α] {S : Finset α}
    (P : Finpartition S) (Q : {Q : Finpartition S // P ≤ Q}) : Finpartition P.parts :=
  { parts := Q.val.parts.image (fun C => P.parts.filter (fun A => A ⊆ C))
    supIndep := by
      rw [Finset.supIndep_iff_pairwiseDisjoint]
      intro B₁ hB₁ B₂ hB₂ hne
      show Disjoint B₁ B₂
      simp only [Finset.mem_coe, Finset.mem_image] at hB₁ hB₂
      obtain ⟨C₁, hC₁, rfl⟩ := hB₁
      obtain ⟨C₂, hC₂, rfl⟩ := hB₂
      have hCne : C₁ ≠ C₂ := fun h => hne (by rw [h])
      have hCdisj : Disjoint C₁ C₂ := Q.val.disjoint hC₁ hC₂ hCne
      rw [Finset.disjoint_left]
      intro A hA₁ hA₂
      have hA₁' := Finset.mem_filter.mp hA₁
      have hA₂' := Finset.mem_filter.mp hA₂
      obtain ⟨x, hxA⟩ := P.nonempty_of_mem_parts hA₁'.1
      exact Finset.disjoint_left.mp hCdisj (hA₁'.2 hxA) (hA₂'.2 hxA)
    sup_parts := by
      ext A
      simp only [Finset.mem_sup, id_eq, Finset.mem_image]
      constructor
      · rintro ⟨B, ⟨C, _, rfl⟩, hA⟩
        exact (Finset.mem_filter.mp hA).1
      · intro hAP
        obtain ⟨C, hCQ, hAC⟩ := finpart_le Q.property hAP
        exact ⟨P.parts.filter (fun A' => A' ⊆ C), ⟨C, hCQ, rfl⟩,
          Finset.mem_filter.mpr ⟨hAP, hAC⟩⟩
    bot_notMem := by
      simp only [Finset.bot_eq_empty, Finset.mem_image]
      rintro ⟨C, hCQ, hCe⟩
      obtain ⟨x, hxC⟩ := Q.val.nonempty_of_mem_parts hCQ
      have hxS : x ∈ S := Q.val.subset hCQ hxC
      obtain ⟨A, hAP, hxA⟩ := P.exists_mem hxS
      obtain ⟨C', hC'Q, hAC'⟩ := finpart_le Q.property hAP
      have hCC' : C = C' := Q.val.eq_of_mem_parts hCQ hC'Q hxC (hAC' hxA)
      have hAmem : A ∈ P.parts.filter (fun A' => A' ⊆ C) :=
        Finset.mem_filter.mpr ⟨hAP, by rw [hCC']; exact hAC'⟩
      rw [hCe] at hAmem
      exact Finset.notMem_empty A hAmem }

private def coarsenInvFun {α : Type*} [DecidableEq α] {S : Finset α}
    (P : Finpartition S) (R : Finpartition P.parts) : {Q : Finpartition S // P ≤ Q} :=
  ⟨{ parts := R.parts.image (fun B => B.biUnion id)
     supIndep := by
       rw [Finset.supIndep_iff_pairwiseDisjoint]
       intro C₁ hC₁ C₂ hC₂ hne
       show Disjoint C₁ C₂
       simp only [Finset.mem_coe, Finset.mem_image] at hC₁ hC₂
       obtain ⟨B₁, hB₁, rfl⟩ := hC₁
       obtain ⟨B₂, hB₂, rfl⟩ := hC₂
       have hBne : B₁ ≠ B₂ := fun h => hne (by rw [h])
       have hBdisj : Disjoint B₁ B₂ := R.disjoint hB₁ hB₂ hBne
       rw [Finset.disjoint_left]
       intro x hx₁ hx₂
       obtain ⟨A₁, hA₁B, hxA₁⟩ := Finset.mem_biUnion.mp hx₁
       obtain ⟨A₂, hA₂B, hxA₂⟩ := Finset.mem_biUnion.mp hx₂
       have hAeq : A₁ = A₂ := P.eq_of_mem_parts (R.subset hB₁ hA₁B) (R.subset hB₂ hA₂B) hxA₁ hxA₂
       exact Finset.disjoint_left.mp hBdisj hA₁B (by rw [hAeq]; exact hA₂B)
     sup_parts := by
       ext x
       simp only [Finset.mem_sup, id_eq, Finset.mem_image]
       constructor
       · rintro ⟨C, ⟨B, hB, rfl⟩, hxC⟩
         obtain ⟨A, hAB, hxA⟩ := Finset.mem_biUnion.mp hxC
         exact P.subset (R.subset hB hAB) hxA
       · intro hxS
         obtain ⟨A, hAP, hxA⟩ := P.exists_mem hxS
         obtain ⟨B, hBR, hAB⟩ := R.exists_mem hAP
         exact ⟨B.biUnion id, ⟨B, hBR, rfl⟩, Finset.mem_biUnion.mpr ⟨A, hAB, hxA⟩⟩
     bot_notMem := by
       simp only [Finset.bot_eq_empty, Finset.mem_image]
       rintro ⟨B, hBR, hBe⟩
       obtain ⟨A, hAB⟩ := R.nonempty_of_mem_parts hBR
       obtain ⟨x, hxA⟩ := P.nonempty_of_mem_parts (R.subset hBR hAB)
       have hx : x ∈ B.biUnion id := Finset.mem_biUnion.mpr ⟨A, hAB, hxA⟩
       rw [hBe] at hx
       exact Finset.notMem_empty x hx },
    by
      intro A hAP
      obtain ⟨B, hBR, hAB⟩ := R.exists_mem hAP
      refine ⟨B.biUnion id, Finset.mem_image_of_mem _ hBR, ?_⟩
      intro x hxA
      exact Finset.mem_biUnion.mpr ⟨A, hAB, hxA⟩⟩

private lemma coarsenToFun_parts {α : Type*} [DecidableEq α] {S : Finset α}
    (P : Finpartition S) (Q : {Q : Finpartition S // P ≤ Q}) :
    (coarsenToFun P Q).parts = Q.val.parts.image (fun C => P.parts.filter (fun A => A ⊆ C)) :=
  rfl

private lemma coarsenInvFun_parts {α : Type*} [DecidableEq α] {S : Finset α}
    (P : Finpartition S) (R : Finpartition P.parts) :
    (coarsenInvFun P R).val.parts = R.parts.image (fun B => B.biUnion id) :=
  rfl

private def coarseningEquiv {α : Type*} [DecidableEq α] {S : Finset α} (P : Finpartition S) :
    {Q : Finpartition S // P ≤ Q} ≃ Finpartition P.parts where
  toFun := coarsenToFun P
  invFun := coarsenInvFun P
  left_inv Q := by
    apply Subtype.ext
    apply Finpartition.ext
    ext C
    rw [coarsenInvFun_parts, coarsenToFun_parts]
    have hbi : ∀ C' ∈ Q.val.parts, (P.parts.filter (fun A => A ⊆ C')).biUnion id = C' := by
      intro C' hC'
      ext x
      constructor
      · intro hx
        obtain ⟨A, hAf, hxA⟩ := Finset.mem_biUnion.mp hx
        exact (Finset.mem_filter.mp hAf).2 hxA
      · intro hxC'
        obtain ⟨A, hAP, hxA⟩ := P.exists_mem (Q.val.subset hC' hxC')
        obtain ⟨C'', hC'', hAC''⟩ := finpart_le Q.property hAP
        have heq : C' = C'' := Q.val.eq_of_mem_parts hC' hC'' hxC' (hAC'' hxA)
        exact Finset.mem_biUnion.mpr
          ⟨A, Finset.mem_filter.mpr ⟨hAP, by rw [heq]; exact hAC''⟩, hxA⟩
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨B, ⟨C', hC', rfl⟩, rfl⟩
      rwa [hbi C' hC']
    · intro hC
      exact ⟨P.parts.filter (fun A => A ⊆ C), ⟨C, hC, rfl⟩, hbi C hC⟩
  right_inv R := by
    apply Finpartition.ext
    ext B
    rw [coarsenToFun_parts, coarsenInvFun_parts]
    have hfilt : ∀ B' ∈ R.parts, P.parts.filter (fun A => A ⊆ B'.biUnion id) = B' := by
      intro B' hB'
      ext A
      constructor
      · intro hAf
        obtain ⟨hAP, hsub⟩ := Finset.mem_filter.mp hAf
        obtain ⟨x, hxA⟩ := P.nonempty_of_mem_parts hAP
        obtain ⟨A', hA'B', hxA'⟩ := Finset.mem_biUnion.mp (hsub hxA)
        have heq : A = A' := P.eq_of_mem_parts hAP (R.subset hB' hA'B') hxA hxA'
        rw [heq]
        exact hA'B'
      · intro hAB'
        exact Finset.mem_filter.mpr
          ⟨R.subset hB' hAB', fun x hxA => Finset.mem_biUnion.mpr ⟨A, hAB', hxA⟩⟩
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨C, ⟨B', hB', rfl⟩, rfl⟩
      rwa [hfilt B' hB']
    · intro hB
      exact ⟨B.biUnion id, ⟨B, hB, rfl⟩, hfilt B hB⟩

private lemma coarseningEquiv_card {α : Type*} [DecidableEq α] {S : Finset α}
    (P : Finpartition S) (Q : {Q : Finpartition S // P ≤ Q}) :
    (coarseningEquiv P Q).parts.card = Q.val.parts.card := by
  change (coarsenToFun P Q).parts.card = Q.val.parts.card
  rw [coarsenToFun_parts]
  apply Finset.card_image_of_injOn
  intro C₁ hC₁ C₂ hC₂ heq
  simp only [Finset.mem_coe] at hC₁ hC₂
  obtain ⟨x, hxC₁⟩ := Q.val.nonempty_of_mem_parts hC₁
  obtain ⟨A, hAP, hxA⟩ := P.exists_mem (Q.val.subset hC₁ hxC₁)
  obtain ⟨C', hC', hAC'⟩ := finpart_le Q.property hAP
  have hC₁eq : C₁ = C' := Q.val.eq_of_mem_parts hC₁ hC' hxC₁ (hAC' hxA)
  have hAmem₁ : A ∈ P.parts.filter (fun A' => A' ⊆ C₁) :=
    Finset.mem_filter.mpr ⟨hAP, by rw [hC₁eq]; exact hAC'⟩
  have hAmem₂ : A ∈ P.parts.filter (fun A' => A' ⊆ C₂) := by
    dsimp only at heq
    rw [← heq]
    exact hAmem₁
  have hAC₂ : A ⊆ C₂ := (Finset.mem_filter.mp hAmem₂).2
  exact Q.val.eq_of_mem_parts hC₁ hC₂ hxC₁ (hAC₂ hxA)

section
open scoped Classical
noncomputable section

private lemma card_coarsening_eq_stirlingSecond {α : Type*} [DecidableEq α] {S : Finset α}
    (P : Finpartition S) (j : ℕ) :
    Fintype.card {Q : {Q : Finpartition S // P ≤ Q} // Q.val.parts.card = j} =
      Nat.stirlingSecond P.parts.card j := by
  classical
  let e : {Q : {Q : Finpartition S // P ≤ Q} // Q.val.parts.card = j} ≃
      {R : Finpartition P.parts // R.parts.card = j} :=
    { toFun := fun ⟨Q, hQ⟩ => ⟨coarseningEquiv P Q, by rw [coarseningEquiv_card, hQ]⟩
      invFun := fun ⟨R, hR⟩ => ⟨(coarseningEquiv P).symm R, by
        have hc := coarseningEquiv_card P ((coarseningEquiv P).symm R)
        rw [Equiv.apply_symm_apply] at hc
        omega⟩
      left_inv := fun ⟨Q, _⟩ => Subtype.ext ((coarseningEquiv P).symm_apply_apply Q)
      right_inv := fun ⟨R, _⟩ => Subtype.ext ((coarseningEquiv P).apply_symm_apply R) }
  rw [Fintype.card_congr e, card_finpartition_eq_stirlingSecond P.parts j]

/-! ### Part 3: Chains of partitions and powers of the Stirling matrix -/

private lemma card_parts_le {α : Type*} [DecidableEq α] {S : Finset α} (P : Finpartition S) :
    P.parts.card ≤ S.card := by
  have hbi : P.parts.biUnion id = S := P.biUnion_parts
  have hcard_bi : (P.parts.biUnion id).card = ∑ A ∈ P.parts, A.card :=
    Finset.card_biUnion (fun A hA B hB hne => P.disjoint hA hB hne)
  rw [hbi] at hcard_bi
  calc P.parts.card = ∑ _A ∈ P.parts, 1 := by simp
    _ ≤ ∑ A ∈ P.parts, A.card :=
      Finset.sum_le_sum fun A hA => Finset.one_le_card.mpr (P.nonempty_of_mem_parts hA)
    _ = S.card := hcard_bi.symm

private def stirlingMat (n : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℕ :=
  Matrix.of fun i j => Nat.stirlingSecond i.val j.val

private abbrev Chains (n k : ℕ) (P : Finpartition (Finset.univ : Finset (Fin n))) (j : ℕ) : Type :=
  {c : Fin (k + 1) → Finpartition (Finset.univ : Finset (Fin n)) //
    Monotone c ∧ c 0 = P ∧ (c (Fin.last k)).parts.card = j}

private lemma chains_heq {n k : ℕ} {P₁ P₂ : Finpartition (Finset.univ : Finset (Fin n))} {j : ℕ}
    (hP : P₁ = P₂) {c₁ : Chains n k P₁ j} {c₂ : Chains n k P₂ j} (hc : c₁.val = c₂.val) :
    HEq c₁ c₂ := by
  subst hP
  exact heq_of_eq (Subtype.ext hc)

private lemma card_chains_eq_stirlingMat_pow (n : ℕ) :
    ∀ (k : ℕ) (P : Finpartition (Finset.univ : Finset (Fin n))) (j : Fin (n + 2)),
      Fintype.card (Chains n k P j.val) =
        ((stirlingMat n) ^ k)
          ⟨P.parts.card, by
            have hle := card_parts_le P
            simp only [Finset.card_univ, Fintype.card_fin] at hle
            omega⟩ j := by
  classical
  intro k
  induction k with
  | zero =>
    intro P j
    have hP_lt : P.parts.card < n + 2 := by
      have hle := card_parts_le P
      simp only [Finset.card_univ, Fintype.card_fin] at hle
      omega
    rw [pow_zero, Matrix.one_apply]
    by_cases hEq : (⟨P.parts.card, hP_lt⟩ : Fin (n + 2)) = j
    · rw [if_pos hEq]
      have hcard : P.parts.card = j.val := congrArg Fin.val hEq
      haveI : Unique (Chains n 0 P j.val) :=
        { default := ⟨fun _ => P, fun _ _ _ => le_rfl, rfl, hcard⟩
          uniq := fun ⟨c, _, hc0, _⟩ => by
            apply Subtype.ext
            funext t
            fin_cases t
            exact hc0 }
      exact Fintype.card_unique
    · rw [if_neg hEq]
      have hne : P.parts.card ≠ j.val := fun h => hEq (Fin.ext h)
      apply Fintype.card_eq_zero_iff.mpr
      refine ⟨fun ⟨c, _, hc0, hlast⟩ => ?_⟩
      have h0 : Fin.last 0 = (0 : Fin 1) := rfl
      rw [h0, hc0] at hlast
      exact hne hlast
  | succ k ih =>
    intro P j
    have hP_lt : P.parts.card < n + 2 := by
      have hle := card_parts_le P
      simp only [Finset.card_univ, Fintype.card_fin] at hle
      omega
    let stepEquiv : Chains n (k + 1) P j.val ≃
        Σ Q : {Q : Finpartition (Finset.univ : Finset (Fin n)) // P ≤ Q},
          Chains n k Q.val j.val :=
      { toFun := fun ⟨c, hmon, hc0, hlast⟩ =>
          ⟨⟨c (0 : Fin (k + 1)).succ, by
              rw [← hc0]
              exact hmon (Fin.zero_le _)⟩,
            ⟨fun t => c t.succ,
              fun a b hab => hmon (Fin.succ_le_succ_iff.mpr hab),
              rfl,
              by simpa [Fin.succ_last] using hlast⟩⟩
        invFun := fun ⟨⟨Q, hPQ⟩, ⟨c', hmon', hc'0, hlast'⟩⟩ =>
          ⟨Fin.cases P c',
            by
              intro a b hab
              cases a using Fin.cases with
              | zero =>
                cases b using Fin.cases with
                | zero => exact le_rfl
                | succ t =>
                  dsimp only [Fin.cases_zero, Fin.cases_succ]
                  refine hPQ.trans ?_
                  dsimp only at hc'0
                  rw [← hc'0]
                  exact hmon' (Fin.zero_le t)
              | succ s =>
                cases b using Fin.cases with
                | zero =>
                  exact absurd (Fin.val_le_of_le hab) (by simp)
                | succ t =>
                  dsimp only [Fin.cases_succ]
                  exact hmon' (Fin.succ_le_succ_iff.mp hab),
            rfl,
            by simpa [← Fin.succ_last] using hlast'⟩
        left_inv := fun ⟨c, hmon, hc0, hlast⟩ => by
          apply Subtype.ext
          funext i
          refine Fin.cases ?_ ?_ i
          · exact hc0.symm
          · intro t; rfl
        right_inv := fun ⟨⟨Q, hPQ⟩, ⟨c', hmon', hc'0, hlast'⟩⟩ => by
          refine Sigma.ext (Subtype.ext hc'0) ?_
          exact chains_heq hc'0 rfl }
    rw [Fintype.card_congr stepEquiv, Fintype.card_sigma]
    have hih : ∀ Q : {Q : Finpartition (Finset.univ : Finset (Fin n)) // P ≤ Q},
        Fintype.card (Chains n k Q.val j.val) =
          ((stirlingMat n) ^ k)
            ⟨Q.val.parts.card, by
              have hle := card_parts_le Q.val
              simp only [Finset.card_univ, Fintype.card_fin] at hle
              omega⟩ j := fun Q => ih Q.val j
    simp_rw [hih]
    let g : {Q : Finpartition (Finset.univ : Finset (Fin n)) // P ≤ Q} → Fin (n + 2) :=
      fun Q => ⟨Q.val.parts.card, by
        have hle := card_parts_le Q.val
        simp only [Finset.card_univ, Fintype.card_fin] at hle
        omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := g)
      (fun _ _ => Finset.mem_univ _)]
    rw [pow_succ', Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro m _
    have hconst : ∑ Q ∈ Finset.univ.filter (fun Q => g Q = m),
        ((stirlingMat n) ^ k) (g Q) j =
        ∑ _Q ∈ Finset.univ.filter (fun Q => g Q = m), ((stirlingMat n) ^ k) m j := by
      apply Finset.sum_congr rfl
      intro Q hQ
      rw [(Finset.mem_filter.mp hQ).2]
    rw [hconst, Finset.sum_const, smul_eq_mul]
    congr 1
    have hfilt_eq : (Finset.univ.filter (fun Q : {Q : Finpartition (Finset.univ : Finset (Fin n)) // P ≤ Q} =>
        g Q = m)).card =
        Fintype.card {Q : {Q : Finpartition (Finset.univ : Finset (Fin n)) // P ≤ Q} //
          Q.val.parts.card = m.val} := by
      rw [Fintype.card_subtype]
      congr 1
      ext Q
      simp [g, Fin.ext_iff]
    rw [hfilt_eq, card_coarsening_eq_stirlingSecond P m.val]
    rfl

/-! ### Part 4: Discrete and indiscrete partitions, and final bijection -/

private def discreteUniv (n : ℕ) : Finpartition (Finset.univ : Finset (Fin n)) where
  parts := (Finset.univ : Finset (Fin n)).image (fun x => {x})
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro a ha b hb hne
    show Disjoint a b
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at ha hb
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    rw [Finset.disjoint_singleton]
    intro hxy
    exact hne (by rw [hxy])
  sup_parts := by
    ext x
    simp
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_image, Finset.mem_univ, true_and]
    rintro ⟨x, hx⟩
    exact Finset.singleton_ne_empty x hx

private lemma discreteUniv_card (n : ℕ) : (discreteUniv n).parts.card = n := by
  change ((Finset.univ : Finset (Fin n)).image (fun x => ({x} : Finset (Fin n)))).card = n
  rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ, Fintype.card_fin]

private lemma discreteUniv_le {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    discreteUniv n ≤ P := by
  intro b hb
  change b ∈ (Finset.univ : Finset (Fin n)).image (fun x => ({x} : Finset (Fin n))) at hb
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨c, hc, hxc⟩ := P.exists_mem (Finset.mem_univ x)
  exact ⟨c, hc, Finset.singleton_subset_iff.mpr hxc⟩

private def indiscreteUniv {n : ℕ} (hn : 0 < n) : Finpartition (Finset.univ : Finset (Fin n)) where
  parts := {Finset.univ}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro a ha b hb hne
    simp only [Finset.mem_coe, Finset.mem_singleton] at ha hb
    exact (hne (ha.trans hb.symm)).elim
  sup_parts := by simp
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_singleton]
    intro h
    have hmem : (⟨0, hn⟩ : Fin n) ∈ (∅ : Finset (Fin n)) := h.symm ▸ Finset.mem_univ _
    exact Finset.notMem_empty _ hmem

private lemma indiscreteUniv_card {n : ℕ} (hn : 0 < n) : (indiscreteUniv hn).parts.card = 1 :=
  Finset.card_singleton _

private lemma le_indiscreteUniv {n : ℕ} (hn : 0 < n)
    (P : Finpartition (Finset.univ : Finset (Fin n))) : P ≤ indiscreteUniv hn := by
  intro b _
  exact ⟨Finset.univ, Finset.mem_singleton_self _, Finset.subset_univ b⟩

private lemma eq_indiscreteUniv_of_card_one {n : ℕ} (hn : 0 < n)
    (P : Finpartition (Finset.univ : Finset (Fin n))) (hcard : P.parts.card = 1) :
    P = indiscreteUniv hn := by
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcard
  have hsup := P.sup_parts
  rw [hb, Finset.sup_singleton, id_eq] at hsup
  ext c
  change c ∈ P.parts ↔ c ∈ ({Finset.univ} : Finset (Finset (Fin n)))
  rw [hb, hsup]

private theorem count_antitone_eq_stirlingMat_pow (n : ℕ) (hn : 0 < n) :
    OMA.S_oeis_a261280.a n =
      ((Matrix.of fun i j : Fin (n + 2) => Nat.stirlingSecond i.val j.val) ^ (n + 1))
        (Fin.castSucc (Fin.last n)) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ := by
  classical
  let e : {f : Fin n → Finpartition (Finset.univ : Finset (Fin n)) // Antitone f} ≃
      Chains n (n + 1) (discreteUniv n) 1 :=
    { toFun := fun ⟨f, hf⟩ =>
        ⟨fun i =>
            if h0 : i.val = 0 then discreteUniv n
            else if h1 : i.val ≤ n then f ⟨n - i.val, by omega⟩
            else indiscreteUniv hn,
          by
            intro i j hij
            have hij' : i.val ≤ j.val := hij
            dsimp only
            split_ifs with hi0 hi1 hj0 hj1 hj0 hj1
            · exact le_rfl
            · exact discreteUniv_le _
            · exact discreteUniv_le _
            · omega
            · apply hf
              show n - j.val ≤ n - i.val
              omega
            · exact le_indiscreteUniv hn _
            · omega
            · omega
            · exact le_rfl,
          by simp,
          by
            have h0 : ¬ (Fin.last (n + 1) : Fin (n + 2)).val = 0 := by
              simp only [Fin.val_last]; omega
            have h1 : ¬ (Fin.last (n + 1) : Fin (n + 2)).val ≤ n := by
              simp only [Fin.val_last]; omega
            dsimp only
            rw [dif_neg h0, dif_neg h1]
            exact indiscreteUniv_card hn⟩
      invFun := fun ⟨c, hmon, _, _⟩ =>
        ⟨fun t => c ⟨n - t.val, by omega⟩,
          fun a b hab => by
            apply hmon
            show n - b.val ≤ n - a.val
            have : a.val ≤ b.val := hab
            omega⟩
      left_inv := fun ⟨f, _⟩ => by
        apply Subtype.ext
        funext t
        have ht : t.val < n := t.isLt
        have h0 : ¬ (n - t.val = 0) := by omega
        have h1 : n - t.val ≤ n := by omega
        dsimp only
        rw [dif_neg h0, dif_pos h1]
        congr 1
        ext
        dsimp only
        omega
      right_inv := fun ⟨c, _, hc0, hlast⟩ => by
        apply Subtype.ext
        funext i
        have hi : i.val < n + 2 := i.isLt
        dsimp only
        split_ifs with h0 h1
        · have hi0 : i = 0 := Fin.ext h0
          rw [hi0, hc0]
        · congr 1
          ext
          dsimp only
          omega
        · have hilast : i = Fin.last (n + 1) := by
            ext
            simp only [Fin.val_last]
            omega
          rw [hilast]
          exact (eq_indiscreteUniv_of_card_one hn _ hlast).symm }
  unfold OMA.S_oeis_a261280.a
  rw [Nat.card_eq_fintype_card, Fintype.card_congr e,
    card_chains_eq_stirlingMat_pow n (n + 1) (discreteUniv n)
      ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩]
  have hrow : (⟨(discreteUniv n).parts.card, by
      have hle := card_parts_le (discreteUniv n)
      simp only [Finset.card_univ, Fintype.card_fin] at hle
      omega⟩ : Fin (n + 2)) =
      Fin.castSucc (Fin.last n) := by
    ext
    simp [discreteUniv_card]
  exact congrArg (fun i => ((stirlingMat n) ^ (n + 1)) i
    ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩) hrow

end
end

end OMA_a261280_R2_H1_Aux

theorem OMA.solution : OMA.R_oeis_a261280_R2.H1 := by
  intro n hn
  exact OMA_a261280_R2_H1_Aux.count_antitone_eq_stirlingMat_pow n hn
