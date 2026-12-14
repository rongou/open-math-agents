import OMAStatements.S_mo_485367
import Mathlib

open Finset OMA.S_mo_485367

private theorem e {U V : Type} (H : SimpleGraph U) (G : SimpleGraph V)
    (h : BranchMinor H G) : ∃ f : U ↪ BranchSet G,
      ∀ ⦃i j⦄, H.Adj i j → (hadwigerGraph G).Adj (f i) (f j) := by
  obtain ⟨W, hc, hd, he⟩ := h
  let f : U → BranchSet G := fun i => ⟨W i, hc i⟩
  have hf : Function.Injective f := by
    intro i j hEq
    by_contra hij
    obtain ⟨x, hx⟩ := (hc i).1
    have hw : W i = W j := congrArg Subtype.val hEq
    exact Set.disjoint_left.mp (hd hij) hx (hw ▸ hx)
  refine ⟨⟨f, hf⟩, ?_⟩
  intro i j h
  exact ⟨hd h.ne, he h⟩

theorem OMA.solution : type_of% @OMA.S_mo_485367.main := by
  classical
  refine ⟨e, ?_⟩
  intro V _ G n
  constructor
  · intro h
    obtain ⟨f, hf⟩ := e _ G h
    refine ⟨univ.map f, by simp, ?_⟩
    intro a ha b hb hab
    obtain ⟨i, _, rfl⟩ := mem_map.mp ha
    obtain ⟨j, _, rfl⟩ := mem_map.mp hb
    exact hf (fun h => hab (congrArg f h))
  · rintro ⟨C, hcard, hcl⟩
    let e : Fin n ≃ {x // x ∈ C} := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
    let f : Fin n → BranchSet G := fun i => (e i).1
    have hadj : ∀ ⦃i j⦄, i ≠ j → (hadwigerGraph G).Adj (f i) (f j) := by
      intro i j hij
      exact hcl (e i).2 (e j).2 (fun he => hij (e.injective (Subtype.ext he)))
    refine ⟨fun i => (f i).1, fun i => (f i).2, ?_, ?_⟩
    · intro i j hij
      exact (hadj hij).1
    · intro i j hij
      exact (hadj hij.ne).2
