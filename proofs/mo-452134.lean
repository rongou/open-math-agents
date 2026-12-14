import OMAStatements.S_mo_452134

open OMA.S_mo_452134
open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_452134

theorem D_ne {i : Fin 2} (hi : ¬ i = 0) : D i = Bool := by
  simp [D, hi]

noncomputable def flp (i : Fin 2) : D i → D i :=
  if hi : i = 0 then fun x => x
  else fun x => cast (D_ne hi).symm (Bool.not (cast (D_ne hi) x))

theorem flp_ne {i : Fin 2} (hi : ¬ i = 0) (y : D i) : flp i y ≠ y := by
  unfold flp
  rw [dif_neg hi]
  intro hc
  have h2 := congrArg (cast (D_ne hi)) hc
  simp only [cast_cast, cast_eq] at h2
  exact Bool.not_ne_self _ h2

theorem flp_rec {a b : Fin 2} (h : a = b) (y : D a) :
    (h ▸ flp a y : D b) = flp b (h ▸ y) := by
  subst h
  rfl

end OMA.P_mo_452134

open OMA.P_mo_452134 in
theorem OMA.solution : type_of% @OMA.S_mo_452134.main := by
  intro X e r h hX c hc hiso
  obtain ⟨φ⟩ := hiso
  let E := Types.isLimitEquivSections hc
  have hsub : ∀ a b : c.pt, a = b := fun a b => φ.injective (Subsingleton.elim _ _)
  let u : X.sections := E (φ.symm PUnit.unit)
  let v : ∀ j, X.obj j := fun j => (e j).symm (fun s => flp _ (e j (u.val j) s))
  have hv : v ∈ X.sections := by
    intro m n f
    apply (e n).injective
    funext s
    rw [hX f]
    simp only [v, Equiv.apply_symm_apply]
    rw [flp_rec]
    rw [← hX f, u.property f]
  have huv : u = ⟨v, hv⟩ := by
    apply E.symm.injective
    exact hsub _ _
  let s0 : Str (SimplexCategory.mk 0) := OrderHom.const _ 1
  have hl : ¬ last s0 = 0 := by decide
  have key := congrArg (fun w : X.sections => e _ (w.val (SimplexCategory.mk 0)) s0) huv
  simp only [v, Equiv.apply_symm_apply] at key
  exact flp_ne hl _ key.symm
