import OMAStatements.S_mo_206792

open OMA.S_mo_206792
open CategoryTheory

namespace OMA.P_mo_206792

universe u v

def spanOf (O : Type u) [Category.{v} O] : SpanMonad O (Σ (x : O) (y : O), x ⟶ y) where
  src a := a.1
  tgt a := a.2.1
  unit x := ⟨x, x, 𝟙 x⟩
  mul f g h := ⟨f.1, g.2.1, f.2.2 ≫ eqToHom h ≫ g.2.2⟩
  src_unit _ := rfl
  tgt_unit _ := rfl
  src_mul _ _ _ := rfl
  tgt_mul _ _ _ := rfl
  unit_mul f := by
    obtain ⟨x, y, f⟩ := f
    simp
  mul_unit f := by
    obtain ⟨x, y, f⟩ := f
    simp
  assoc f g k h j := by
    obtain ⟨x, y, f⟩ := f
    obtain ⟨y', z, g⟩ := g
    obtain ⟨z', w, k⟩ := k
    simp only at h j
    subst h
    subst j
    simp

end OMA.P_mo_206792

theorem OMA.solution : type_of% @OMA.S_mo_206792.main := by
  intro O _
  refine ⟨Σ (x : O) (y : O), x ⟶ y, OMA.P_mo_206792.spanOf O, fun x y =>
    { toFun := fun f => ⟨⟨x, y, f⟩, rfl, rfl⟩
      invFun := fun a => eqToHom a.2.1.symm ≫ a.1.2.2 ≫ eqToHom a.2.2
      left_inv := fun f => by
        change eqToHom rfl ≫ f ≫ eqToHom rfl = f
        simp
      right_inv := fun a => by
        obtain ⟨⟨a, b, f⟩, h1, h2⟩ := a
        change a = x at h1
        change b = y at h2
        subst h1
        subst h2
        apply Subtype.ext
        change (⟨a, b, eqToHom rfl ≫ f ≫ eqToHom rfl⟩ : Σ (x : O) (y : O), x ⟶ y) = ⟨a, b, f⟩
        simp }, fun x => rfl, ?_⟩
  intro x y z f g
  change (⟨x, z, f ≫ g⟩ : Σ (x : O) (y : O), x ⟶ y) = ⟨x, z, f ≫ eqToHom rfl ≫ g⟩
  simp
