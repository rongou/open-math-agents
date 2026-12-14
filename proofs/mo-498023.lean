import OMAStatements.S_mo_498023
import Mathlib

open CategoryTheory TopCat Set

theorem OMA.solution : type_of% @OMA.S_mo_498023.main := by
  constructor
  · intro X F G f h
    letI := h
    exact TopCat.Presheaf.isIso_of_stalkFunctor_map_iso f
  · let X := CofiniteTopology ℕ
    obtain ⟨a,b,hab⟩ := exists_pair_ne X
    have h : IsPreirreducible (univ : Set X) := PreirreducibleSpace.isPreirreducible_univ
    refine ⟨X, inferInstance, inferInstance, inferInstance, ?_, {a}, {b}, ⟨a,rfl⟩, ⟨b,rfl⟩, isClosed_singleton, isClosed_singleton, ?_, ?_⟩
    · intro hT
      exact hab (h.subsingleton (mem_univ a) (mem_univ b))
    · simpa using hab
    · rintro ⟨f,hf,ha,hb⟩
      have he : f a = f b := (h.image f hf.continuousOn).subsingleton ⟨a,mem_univ a,rfl⟩ ⟨b,mem_univ b,rfl⟩
      rw [ha a rfl,hb b rfl] at he
      exact zero_ne_one he
