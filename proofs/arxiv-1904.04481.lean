import OMAStatements.S_arxiv_1904_04481

open OMA.S_arxiv_1904_04481

namespace OMA.P_arxiv_1904_04481

open Finset

lemma inner {R : Type*} [CommRing R] {α : Type*} [Fintype α] [DecidableEq α]
    (b : Finset α) :
    (∑ a ∈ univ.filter (fun a => b ⊆ a), (-1 : R) ^ (a.card - b.card))
      = if b = univ then 1 else 0 := by
  have h1 : (∑ a ∈ univ.filter (fun a => b ⊆ a), (-1 : R) ^ (a.card - b.card))
      = ∑ c ∈ (univ \ b).powerset, (-1 : R) ^ c.card := by
    refine Finset.sum_nbij' (fun a => a \ b) (fun c => b ∪ c) ?_ ?_ ?_ ?_ ?_
    · intro a _
      rw [mem_powerset]
      exact sdiff_subset_sdiff (subset_univ a) (le_refl b)
    · intro c hc
      simp
    · intro a ha
      simp only [mem_filter, mem_univ, true_and] at ha
      simp [union_sdiff_of_subset ha]
    · intro c hc
      rw [mem_powerset] at hc
      rw [union_sdiff_left]
      rw [Finset.sdiff_eq_self_iff_disjoint]
      exact (disjoint_of_subset_left hc disjoint_sdiff_self_left)
    · intro a ha
      simp only [mem_filter, mem_univ, true_and] at ha
      rw [card_sdiff_of_subset ha]
  rw [h1]
  have h2 : (∑ c ∈ (univ \ b).powerset, (-1 : R) ^ c.card)
      = (((∑ c ∈ (univ \ b).powerset, (-1 : ℤ) ^ c.card) : ℤ) : R) := by
    push_cast; rfl
  rw [h2, sum_powerset_neg_one_pow_card]
  have h3 : (univ \ b = ∅) ↔ b = univ := by
    rw [sdiff_eq_empty_iff_subset, univ_subset_iff]
  by_cases hb : b = univ
  · rw [if_pos (h3.mpr hb), if_pos hb]; simp
  · rw [if_neg (fun h => hb (h3.mp h)), if_neg hb]; simp

lemma key {R : Type*} [CommRing R] {α : Type*} [Fintype α] [DecidableEq α]
    (f : Finset α → R) :
    (∑ a : Finset α, ∑ b ∈ a.powerset, (-1 : R) ^ (a.card - b.card) * f b) = f univ := by
  rw [Finset.sum_comm' (t' := univ) (s' := fun b => univ.filter (fun a => b ⊆ a))]
  · simp_rw [← Finset.sum_mul]
    simp_rw [inner]
    simp
  · intro x y
    simp

lemma cuts_univ (n : ℕ) : ofCuts n univ = Composition.ones n := by
  rw [Composition.eq_ones_iff_length]
  have hb : ((compositionAsSetEquiv n).symm univ).boundaries = univ := by
    ext i
    simp only [compositionAsSetEquiv, Equiv.coe_fn_symm_mk, Set.toFinset_ofPred, mem_filter,
      mem_univ, true_and, exists_prop, iff_true]
    rcases i with ⟨i, hi⟩
    cases i with
    | zero => left; rfl
    | succ k =>
      right
      by_cases hk : k + 1 = n
      · left; ext; simp [hk]
      · right
        exact ⟨⟨k, by omega⟩, rfl⟩
  change ((compositionAsSetEquiv n).symm univ).toComposition.length = n
  rw [CompositionAsSet.toComposition_length]
  unfold CompositionAsSet.length
  rw [hb]
  simp

end OMA.P_arxiv_1904_04481

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_04481.main := by
  intro R _ n h
  classical
  unfold ribbon
  rw [OMA.P_arxiv_1904_04481.key (fun b => ((ofCuts n b).blocks.map h).prod)]
  rw [OMA.P_arxiv_1904_04481.cuts_univ, Composition.ones_blocks, List.map_replicate,
    List.prod_replicate]
