import OMAStatements.S_mo_299830
import Mathlib
open Filter OMA.S_mo_299830

theorem OMA.solution : type_of% @OMA.S_mo_299830.main := by
  intro I _ U _ h
  obtain ⟨j, hj, hr⟩ := h
  let a : Hyper U →+* Twice U := {
    toFun := Germ.const
    map_one' := rfl
    map_mul' := fun _ _ => rfl
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  let b : Hyper U →+* Twice U := {
    toFun := Germ.map (Germ.const (l := (U : Filter I)) : ℝ → Hyper U)
    map_one' := rfl
    map_mul' := fun x y => by induction x using Quotient.inductionOn with | _ x => induction y using Quotient.inductionOn with | _ y => rfl
    map_zero' := rfl
    map_add' := fun x y => by induction x using Quotient.inductionOn with | _ x => induction y using Quotient.inductionOn with | _ y => rfl }
  refine ⟨j.comp a, j.comp b, hj.comp (fun _ _ h => (Germ.const_inj (l := (U : Filter I))).mp h), hj.comp ?_, fun r => ⟨hr r, hr r⟩, ?_⟩
  · intro x y
    induction x using Quotient.inductionOn with | _ x =>
      induction y using Quotient.inductionOn with | _ y =>
        intro hxy
        apply Quotient.sound
        exact (Quotient.exact hxy : ∀ᶠ i in (U : Filter I), (Germ.const (x i) : Hyper U) = Germ.const (y i)).mono (fun _ h => (Germ.const_inj (l := (U : Filter I))).mp h)
  · intro x hx
    by_contra! hn
    have hab : a x = b x := hj (hn.1.trans hn.2.symm)
    induction x using Quotient.inductionOn with | _ s =>
      have he := (Quotient.exact hab : ∀ᶠ i in (U : Filter I), (↑s : Hyper U) = Germ.const (s i))
      obtain ⟨i, hi⟩ := he.exists
      exact hx (s i) hi
