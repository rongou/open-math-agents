import OMAStatements.S_mo_133310
open Finset

open OMA.S_mo_133310

private lemma mem_sums {p : ℕ} {B C : Finset (ZMod p)} {x : ZMod p} :
    x ∈ sums B C ↔ ∃ b ∈ B, ∃ c ∈ C, b+c=x := by
  simp [sums]
  grind

theorem OMA.solution : type_of% @OMA.S_mo_133310.main := by
  intro p hp A r
  classical
  constructor
  · rintro ⟨B,C,hB,hC,hr⟩
    let S := sums B C
    let E := S \ A
    have hU : S ⊆ A ∪ E := by
      intro x hx
      by_cases ha : x ∈ A
      · exact mem_union_left _ ha
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,ha⟩)
    change E.card + (A \ S).card ≤ r at hr
    obtain ⟨c₀,hc₀⟩ := card_pos.mp (by omega : 0 < C.card)
    let B' := B.image (fun b => b+c₀)
    let C' := C.image (fun c => c-c₀)
    have hb' : B'.card = B.card := card_image_of_injective _ (add_left_injective c₀)
    have hc' : C'.card = C.card := card_image_of_injective _ (sub_left_injective)
    have hall (b : ZMod p) (hb : b ∈ B') (c : ZMod p) (hc : c ∈ C') : b+c ∈ S := by
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hc
      exact mem_sums.mpr ⟨u,hu,w,hw,by abel⟩
    have hBC : C' ⊆ centers B' (A ∪ E) := by
      intro c hc
      exact mem_filter.mpr ⟨mem_univ _, fun b hb => hU (hall b hb c hc)⟩
    have hS : S ⊆ sums B' (centers B' (A ∪ E)) := by
      intro x hx
      obtain ⟨b,hb,c,hc,rfl⟩ := mem_sums.mp hx
      exact mem_sums.mpr ⟨b+c₀,mem_image_of_mem _ hb,c-c₀,hBC (mem_image_of_mem _ hc),by abel⟩
    have hmiss := card_le_card (sdiff_subset_sdiff (Subset.refl A) hS)
    refine ⟨E, mem_powerset.mpr ?_, by omega, B', mem_powerset.mpr ?_, by omega, ?_, by omega⟩
    · intro x hx
      exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩
    · intro x hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
      exact hU (mem_sums.mpr ⟨b,hb,c₀,hc₀,rfl⟩)
    · have := card_le_card hBC
      omega
  · rintro ⟨E,_,_,B,_,hB,hC,hr⟩
    refine ⟨B,centers B (A ∪ E),hB,hC,?_⟩
    have hs : sums B (centers B (A ∪ E)) \ A ⊆ E := by
      intro z hz
      obtain ⟨hz,ha⟩ := mem_sdiff.mp hz
      obtain ⟨b,hb,c,hc,rfl⟩ := mem_sums.mp hz
      exact (mem_union.mp ((mem_filter.mp hc).2 b hb)).resolve_left ha
    exact (Nat.add_le_add_right (card_le_card hs) _).trans hr
