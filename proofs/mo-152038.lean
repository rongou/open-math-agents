import OMAStatements.S_mo_152038
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_152038.main := by
  intro h
  let X := Grpd.of (SingleObj (Multiplicative (ZMod 2)))
  let Y := Grpd.of (Discrete Unit)
  let x : X := SingleObj.star (Multiplicative (ZMod 2))
  let : Subsingleton (X : Type) := ⟨fun a b => by cases a; cases b; rfl⟩
  let f : X ⟶ Y := (Functor.const X).obj (Discrete.mk ())
  obtain ⟨Z, i, p, hi, hp, hcomp⟩ := h X Y f
  let : Mono i := hi
  let : Functor.IsEquivalence p := hp
  have collapse (a b : x ⟶ x) : i.map a = i.map b := by
    apply p.map_injective
    change (i ≫ p).map a = (i ≫ p).map b
    rw [hcomp]
    rfl
  let t : X ⟶ X := (Functor.const X).obj x
  have ht : (𝟙 X : X ⟶ X) ≫ i = t ≫ i := by
    change (CategoryTheory.Functor.id X) ⋙ i = t ⋙ i
    refine CategoryTheory.Functor.ext (fun a => congrArg i.obj (Subsingleton.elim a x)) ?_
    intro a b g
    cases a
    cases b
    simp
    change i.map g = i.map (𝟙 x)
    exact collapse g (𝟙 x)
  have he := (cancel_mono i).mp ht
  let a : x ⟶ x := Multiplicative.ofAdd (1 : ZMod 2)
  have hm := congrArg (fun F : X ⟶ X => (F.map a : Multiplicative (ZMod 2))) he
  change (1 : ZMod 2) = 0 at hm
  exact one_ne_zero hm
