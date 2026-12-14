import OMAStatements.S_mo_326951
import Mathlib
open OMA.S_mo_326951

theorem OMA.solution : type_of% @OMA.S_mo_326951.main := by
  intro n edges
  constructor
  · rintro ⟨c, hc⟩
    let f (s : Fin n) : Fin 40 := ⟨(c s).val, by have := (c s).isLt; omega⟩
    refine ⟨fun a s t r => decide (a = s ∧ r = s ∧ t = f s), ?_, ?_, ?_⟩
    · intro s
      exact ⟨f s, by simp, by simp⟩
    · intro a s t r h
      simp only [decide_eq_true_eq] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact ⟨rfl,rfl,(c _).isLt⟩
    · intro e he t h
      simp at h
      exact hc e he (Fin.ext (congrArg (fun q : Fin 40 => q.val) (h.1.symm.trans h.2)))
  · rintro ⟨x, hu, ha, he⟩
    choose f hf using fun s => (hu s).exists
    refine ⟨fun s => ⟨(f s).val, (ha s s _ s (hf s)).2.2⟩, ?_⟩
    intro e hem h
    have ht : f e.1 = f e.2 := Fin.ext (congrArg (fun q : Fin 3 => q.val) h)
    exact he e hem _ ⟨hf _, ht.symm ▸ hf e.2⟩
