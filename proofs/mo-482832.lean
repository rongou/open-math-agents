import OMAStatements.S_mo_482832
import Mathlib
-- Credit: @pankajarm

open CategoryTheory

theorem x482_hom_ext {G X : Type} [Group G] [MulAction G X]
    {a b : OMA.S_mo_482832.HomotopyFiber G X} (f₁ f₂ : a ⟶ b) : f₁ = f₂ := by
  apply Subtype.ext
  have h1 := f₁.2.2
  have h2 := f₂.2.2
  have : f₁.1 * a.g = f₂.1 * a.g := h1.trans h2.symm
  exact mul_right_cancel this

noncomputable def x482_functor (G X : Type) [Group G] [MulAction G X] :
    OMA.S_mo_482832.HomotopyFiber G X ⥤ Discrete X where
  obj p := Discrete.mk (p.g⁻¹ • p.x)
  map {a b} f := eqToHom (by
    obtain ⟨h, hx, hg⟩ := f
    congr 1
    rw [← hx, ← hg, mul_inv_rev, mul_smul, inv_smul_smul])
  map_id _ := rfl
  map_comp _ _ := Subsingleton.elim _ _

noncomputable def x482_inverse (G X : Type) [Group G] [MulAction G X] :
    Discrete X ⥤ OMA.S_mo_482832.HomotopyFiber G X :=
  Discrete.functor (fun x => (⟨x, 1⟩ : OMA.S_mo_482832.HomotopyFiber G X))

noncomputable def x482_equiv (G X : Type) [Group G] [MulAction G X] :
    CategoryTheory.Equivalence (OMA.S_mo_482832.HomotopyFiber G X) (Discrete X) :=
  CategoryTheory.Equivalence.mk (x482_functor G X) (x482_inverse G X)
    (NatIso.ofComponents
      (fun p => {
        hom := ⟨p.g⁻¹, rfl, inv_mul_cancel p.g⟩
        inv := ⟨p.g, by
          show p.g • (p.g⁻¹ • p.x) = p.x
          rw [smul_inv_smul], mul_one p.g⟩
        hom_inv_id := x482_hom_ext _ _
        inv_hom_id := x482_hom_ext _ _ })
      (fun _ => x482_hom_ext _ _))
    (Discrete.natIso (fun x => eqToIso (by
      show Discrete.mk ((1 : G)⁻¹ • x.as) = x
      simp)))

theorem OMA.solution : type_of% @OMA.S_mo_482832.main := by
  intro G X _ _
  exact ⟨x482_equiv G X, fun _ => rfl, fun _ => rfl⟩
