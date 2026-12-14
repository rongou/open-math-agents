import OMAStatements.S_mo_335008
import Mathlib
open OMA.S_mo_335008 in
theorem OMA.solution : type_of% @OMA.S_mo_335008.main := by
  let st : Index → Set Bool := fun i => if (ofLex i).1 = 0 then {false} else Set.univ
  have hmono : Monotone st := by
    intro i j hij
    by_cases hi : (ofLex i).1 = 0
    · intro b hb
      simp only [st, hi, if_true, Set.mem_singleton_iff] at hb
      subst hb
      simp only [st]
      split_ifs <;> simp
    · have hj : (ofLex j).1 ≠ 0 := by
        intro hj
        apply hi
        have h1 : (ofLex i).1 ≤ (ofLex j).1 := (Prod.Lex.le_iff.mp hij).elim
          (fun h => h.le) (fun h => h.1.le)
        rw [hj] at h1
        exact Fin.le_zero_iff.mp h1
      simp only [st, hi, hj, if_false]
      exact le_rfl
  let D : Diagram :=
    { stage := st
      pointed := fun i => by simp only [st]; split_ifs <;> simp
      inclusion := hmono
      factorsAtSuccessor := fun i => by
        show st (next i) ⊆ st i
        simp only [st, next, ofLex_toLex]
        exact le_rfl }
  refine ⟨D, fun hs => ?_⟩
  obtain ⟨x, hx⟩ := hs (Quot.mk _ ⟨toLex ((1 : Fin 2), 0), ⟨true, by simp [D, st]⟩⟩)
  have key := congrArg (Quot.lift (fun v : Vertex D => v.2.val) (fun a b h => h.2)) hx
  have hx0 : x.val = false := by
    have := x.2
    simpa [D, st, first] using this
  simp only [componentAtFirst] at key
  simp [hx0] at key
