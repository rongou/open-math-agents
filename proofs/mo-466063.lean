import OMAStatements.S_mo_466063
import Mathlib
open OMA.S_mo_466063

theorem OMA.solution : type_of% @OMA.S_mo_466063.main := by
  classical
  intro k A _ _ _ _ n M N _ _ _ _ _ _ E _ _ _ _ _ hE f g ar irr dim i
  rcases irr i with hi | hi
  · let J := {j : Fin (n+1) // j ≠ i}
    let ins : ((j : J) → E j.val) →ₗ[A] ((j : Fin (n+1)) → E j) :=
      { toFun := fun x j => if h : j ≠ i then x ⟨j,h⟩ else 0
        map_add' := by
          intro x y
          ext j
          by_cases h : j ≠ i
          · simp [h]
          · have hj : j = i := Classical.byContradiction h
            subst j
            simp
        map_smul' := by
          intro c x
          ext j
          by_cases h : j ≠ i
          · simp [h]
          · have hj : j = i := Classical.byContradiction h
            subst j
            simp }
    have hc : Fintype.card J = n := by simp [J, Fintype.card_subtype_compl]
    letI (j : J) : Nontrivial (E j.val) := (hE j.val).1
    apply False.elim (dim J hc (fun j => E j.val) (g.comp ins) ?_)
    apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm _ bot_le
    intro x hx
    have hx' : ins x ∈ LinearMap.ker g := hx
    rw [← ar.2.2.1] at hx'
    obtain ⟨m,hm⟩ := hx'
    have hz : m = 0 := hi (by simpa [ins, LinearMap.comp_apply] using congrFun hm i : ((LinearMap.proj i).comp f) m = ((LinearMap.proj i).comp f) 0)
    subst m
    rw [map_zero] at hm
    change x = 0
    funext j
    simpa [ins, j.property] using (congrFun hm j.val).symm
  · exact hi
