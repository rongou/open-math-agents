import OMAStatements.S_mo_219929
import Mathlib

/-!
Deduction theorem by induction on derivations (the generalization step uses the axiom `allImp`
and freshness of the variable for the discharged hypothesis). Classical cases then follows from
the axiom `classicalCases`, and existential elimination from `exImp` after generalizing.
-/

theorem OMA.solution : type_of% @OMA.S_mo_219929.main := by
  intro R T G
  have ded : ∀ (p q : OMA.S_mo_219929.Formula R), OMA.S_mo_219929.Derives T (insert p G) q →
      OMA.S_mo_219929.Derives T G (.imp p q) := by
    intro p q h
    induction h with
    | hyp hq =>
      rcases Set.mem_insert_iff.mp hq with h | hq
      · rw [h]
        exact .mp (.mp (.s p (.imp p p) p) (.k p (.imp p p))) (.k p p)
      · exact .mp (.k _ p) (.hyp hq)
    | ax hq => exact .mp (.k _ p) (.ax hq)
    | k a b => exact .mp (.k _ p) (.k a b)
    | s a b c => exact .mp (.k _ p) (.s a b c)
    | classicalCases a b => exact .mp (.k _ p) (.classicalCases a b)
    | allImp x a b hx => exact .mp (.k _ p) (.allImp x a b hx)
    | exImp x a b hx => exact .mp (.k _ p) (.exImp x a b hx)
    | mp _ _ ih1 ih2 => exact .mp (.mp (.s p _ _) ih1) ih2
    | gen hfresh _ ih =>
      have hxp := hfresh p (Set.mem_insert p G)
      have hG : OMA.S_mo_219929.Fresh _ G := fun r hr => hfresh r (Set.mem_insert_of_mem p hr)
      exact .mp (.allImp _ p _ hxp) (.gen hG ih)
  intro p q
  refine ⟨fun h1 h2 => ?_, fun x hx hxq hex h => ?_⟩
  · exact .mp (.mp (.classicalCases p q) (ded p q h1)) (ded (.imp p .bot) q h2)
  · exact .mp (.mp (.exImp x p q hxq) (.gen hx (ded p q h))) hex
