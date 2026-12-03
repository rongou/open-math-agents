import OMAStatements.S_mo_256466
import Mathlib
open CategoryTheory OMA.S_mo_256466
private theorem transportMate {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
    {L : A ⥤ B} {R : B ⥤ A} {L' : C ⥤ D} {R' : D ⥤ C} (a : L ⊣ R) (b : L' ⊣ R')
    {G G' : A ⥤ C} {H H' : B ⥤ D} (e : G = G') (h : H = H')
    {s : TwoSquare G L L' H} {t : TwoSquare G' L L' H'} (k : HEq s t) :
    HEq (mateEquiv a b s) (mateEquiv a b t) := by
  subst G'; subst H'; cases eq_of_heq k; rfl

theorem OMA.solution : type_of% @OMA.S_mo_256466.main := by
  intro I _ A B _ _ C D L R a s hi hc
  refine ⟨fun {i j} f => mateEquiv (a i) (a j) (s f), fun _ => rfl, ?_, ?_⟩
  · intro i
    apply HEq.trans (transportMate (a i) (a i) (C.map_id i) (D.map_id i) (hi i))
    apply heq_of_eq
    ext X
    simp [mateEquiv]
  · intro i j k f g
    rw [← mateEquiv_vcomp]
    exact transportMate _ _ (C.map_comp f g) (D.map_comp f g) (hc f g)
