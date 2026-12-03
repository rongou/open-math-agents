import OMAStatements.S_mo_490068
import Mathlib
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_490068.main := by
  intro C D _ _ F G A I J hF hG
  constructor
  · intro X Y f hx hy
    have h := congrArg I.val (A.unit.naturality f)
    change I.val (f ≫ A.unit.app Y) = I.val (A.unit.app X ≫ G.map (F.map f)) at h
    rw [I.comp, I.comp, (I.one _).2 hx, (I.one _).2 hy, one_mul, mul_one] at h
    exact le_antisymm (hF f) (h.trans_le (hG _))
  · intro X Y f hx hy
    have h := congrArg J.val (A.counit.naturality f)
    change J.val (F.map (G.map f) ≫ A.counit.app Y) = J.val (A.counit.app X ≫ f) at h
    rw [J.comp, J.comp, (J.one _).2 hx, (J.one _).2 hy, one_mul, mul_one] at h
    exact le_antisymm (hG f) (h.symm.trans_le (hF _))
