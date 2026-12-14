import OMAStatements.S_mo_93231
import Mathlib

open OMA.S_mo_93231

theorem OMA.solution : type_of% @OMA.S_mo_93231.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b G H _ _ l
    constructor
    · simp
    · simp [Feasible, List.all_eq_true, Finset.mem_toList, Bool.or_eq_true, Prod.forall]
      constructor <;> rintro ⟨f, hf⟩ <;> refine ⟨f, ?_⟩
      · intro i j
        constructor <;> tauto
      · constructor <;> intro i j h <;> specialize hf i j <;> tauto
  · intro a G
    simp [Feasible, SimpleGraph.top_adj]
  · intro a H
    constructor
    · rintro ⟨f, g, l⟩
      have h : Function.Injective f := fun _ _ h => Fin.ext (l _ _ h)
      refine ⟨Equiv.ofBijective f ⟨h, Finite.injective_iff_surjective.mp h⟩, ?_⟩
      intro i j h
      exact g i j (by simp [SimpleGraph.pathGraph_adj, h])
    · rintro ⟨e, g⟩
      refine ⟨e, ?_, fun _ _ h => congrArg Fin.val (e.injective h)⟩
      intro i j h
      rcases SimpleGraph.pathGraph_adj.mp h with h | h
      · exact g i j h
      · exact (g j i h).symm

