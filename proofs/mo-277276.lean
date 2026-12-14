import OMAStatements.S_mo_277276

open Finset
open scoped BigOperators

namespace OMA.S_mo_277276

lemma oma_move {l r : ℕ} (N : Fin l → Finset (Fin r)) (S : Finset (Fin l))
    (v u : Fin l) (hv : v ∈ S) :
    (hood N ((insert u S).erase v)).card = (hood N S).card ↔
      (added N v u \ hood N S).card = (exclusive N S v \ added N v u).card := by
  let A := hood N S
  let B := hood N ((insert u S).erase v)
  let C := hood N (S.erase v)
  change B.card = A.card ↔ _
  have hold (y : Fin r) : y ∈ A ↔ y ∈ N v ∨ y ∈ C := by
    change y ∈ hood N S ↔ _
    calc
      _ ↔ y ∈ hood N (insert v (S.erase v)) := by rw [insert_erase hv]
      _ ↔ _ := by simp [hood, C, biUnion_insert]
  have hnew (y : Fin r) : y ∈ B ↔ y ∈ added N v u ∨ y ∈ C := by
    by_cases h : u = v
    · subst u
      simp [B, C, added, insert_eq_of_mem hv]
    · have he : (insert u S).erase v = insert u (S.erase v) := by
        ext x
        simp only [mem_erase, mem_insert]
        constructor
        · rintro ⟨hx, rfl | hxS⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hxS⟩
        · rintro (rfl | ⟨hx, hxS⟩)
          · exact ⟨h, Or.inl rfl⟩
          · exact ⟨hx, Or.inr hxS⟩
      simp [B, C, he, hood, added, h, biUnion_insert]
  have hex (y : Fin r) : y ∈ exclusive N S v ↔ y ∈ N v ∧ y ∉ C := by
    simp only [exclusive, mem_filter, C, hood, mem_biUnion, mem_erase]
    constructor
    · rintro ⟨hy, h⟩
      refine ⟨hy, ?_⟩
      rintro ⟨w, ⟨hwv, hwS⟩, hyw⟩
      exact h w hwS hwv hyw
    · rintro ⟨hy, h⟩
      exact ⟨hy, fun w hwS hwv hyw => h ⟨w, ⟨hwv, hwS⟩, hyw⟩⟩
  have hgain : B \ A = added N v u \ A := by
    ext y
    simp only [mem_sdiff, hnew, hold]
    tauto
  have hloss : A \ B = exclusive N S v \ added N v u := by
    ext y
    simp only [mem_sdiff, hnew, hold, hex]
    tauto
  have hB := card_sdiff_add_card_inter B A
  have hA := card_sdiff_add_card_inter A B
  rw [hgain, inter_comm B A] at hB
  rw [hloss] at hA
  change B.card = A.card ↔ (added N v u \ A).card = _
  omega

lemma oma_count (l r : ℕ) (N : Fin l → Finset (Fin r)) (S U : Finset (Fin l)) :
    (moves N S U).card = ∑ v ∈ S, ((boundary N S ∩ U).filter fun u =>
      (added N v u \ hood N S).card = (exclusive N S v \ added N v u).card).card := by
  let V := boundary N S ∩ U
  let F := fun v : Fin l => V.filter fun u =>
    (added N v u \ hood N S).card = (exclusive N S v \ added N v u).card
  have h (p : Fin l × Fin l) : p ∈ moves N S U ↔ p.1 ∈ S ∧ p.2 ∈ F p.1 := by
    simp only [moves, mem_filter, mem_product, F, V]
    constructor
    · rintro ⟨⟨hv, hu⟩, he⟩
      exact ⟨hv, hu, (oma_move N S p.1 p.2 hv).mp he⟩
    · rintro ⟨hv, hu, he⟩
      exact ⟨⟨hv, hu⟩, (oma_move N S p.1 p.2 hv).mpr he⟩
  simpa only [← card_eq_sum_ones] using
    (sum_finset_product _ _ _ h (f := fun _ => (1 : ℕ)))

lemma oma_bound (l r dl dr : ℕ) (N : Fin l → Finset (Fin r)) (S : Finset (Fin l)) :
    regular N dl dr → S.card * dl ≤ (hood N S).card * dr := by
  rintro ⟨hL, hR⟩
  apply card_mul_le_card_mul (fun v y => y ∈ N v)
  · intro v hv
    rw [← hL v]
    apply card_le_card
    intro y hy
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨v, hv, hy⟩, hy⟩
  · intro y _
    rw [← hR y]
    apply card_le_card
    intro v hv
    exact mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2⟩

def oma_edges (v : Fin 10) : Finset (Fin 5) :=
  match v.val with
  | 0 => {0, 1}
  | 1 => {0, 2}
  | 2 => {0, 3}
  | 3 => {0, 4}
  | 4 => {1, 2}
  | 5 => {1, 3}
  | 6 => {1, 4}
  | 7 => {2, 3}
  | 8 => {2, 4}
  | _ => {3, 4}

end OMA.S_mo_277276

open OMA.S_mo_277276

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_277276.main := by
  refine ⟨oma_count, oma_bound, ?_⟩
  refine ⟨oma_edges, {0, 1, 2}, {0, 4, 7}, {0, 1, 4}, ?_⟩
  unfold regular
  decide