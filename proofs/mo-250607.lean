import OMAStatements.S_mo_250607
import Mathlib
open CategoryTheory CategoryTheory.Limits Opposite
theorem OMA.solution : type_of% @OMA.S_mo_250607.main := by
  intro P C B _ _ _ _ _ F G _ _ X Y f minimal _ J _ i p hip
  let d := G.map f.op
  let q := cokernel.π d
  let l := Projective.factorThru i q
  have hl : l ≫ q = i := Projective.factorThru_comp i q
  let a := 𝟙 _ - q ≫ p ≫ l
  let u := G.preimage a
  have hu : f.op ≫ u = f.op := by apply G.map_injective; simp [u, d, a, q, Preadditive.comp_sub, ← Category.assoc, cokernel.condition]
  have h : u.unop ≫ f = f := congrArg Quiver.Hom.unop hu
  haveI : IsIso (F.map u.unop) := minimal _ (by rw [← F.map_comp, h])
  haveI : IsIso u.unop := isIso_of_reflects_iso _ F
  haveI : IsIso u := inferInstanceAs (IsIso u.unop.op)
  have ha : IsIso a := by simpa [u] using (inferInstance : IsIso (G.map u))
  have hlz : l = 0 := (cancel_mono a).mp (by simp [a, Preadditive.comp_sub, ← Category.assoc, hl, hip])
  simpa [← hl, hlz] using hip.symm
