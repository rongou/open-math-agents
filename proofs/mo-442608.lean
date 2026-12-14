import OMAStatements.S_mo_442608
open OMA.S_mo_442608

-- Forward: by_contra! and feed the non-detecting part of V as K; backward: choose a detecting B in K for each distinct pair.
theorem OMA.solution : type_of% @OMA.S_mo_442608.main := by
  intro F laws V
  refine ⟨fun h A hA a b hab => ?_, fun h K hK A hA => ?_⟩
  · by_contra! H
    obtain ⟨I, B, Q, hB, q, hq, g, hg⟩ := h {B ∈ V | ¬Detects A B a b} ⟨fun _ h => h.1, fun e he C hC => by_contra fun hc => let ⟨B, hB, hBe, hD⟩ := H e ⟨C, hC, hc⟩; hBe (he B ⟨hB, hD⟩)⟩ A hA
    exact hab (hg (funext fun i => by_contra ((hB i).2 ⟨Q i, q i, hq i, g i, ·⟩)))
  · choose B hB Q q hq g hg using fun (i : {p : _ × A.carrier // p.1 ≠ p.2}) => show ∃ B ∈ K, Detects A B i.1.1 i.1.2 from
      let ⟨e, ⟨C, hC, hCe⟩, he⟩ := h A hA _ _ i.2
      let ⟨B, hB, hBe⟩ := not_forall₂.1 (hCe <| hK.2 e · C hC)
      ⟨B, hB, he B (hK.1 hB) hBe⟩
    exact ⟨_, B, Q, hB, q, hq, g, fun a b hab => by_contra (hg ⟨(a, b), ·⟩ (congrFun hab _))⟩
