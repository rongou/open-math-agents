import Mathlib
/-! # When this coend is invariant up to homotopy?
https://mathoverflow.net/questions/409606 -/
namespace OMA.S_mo_409606
open CategoryTheory
universe u
variable {I : Type u} [Category.{u} I]
structure Pairing (D : Iᵒᵖ ⥤ Type u) (X : I ⥤ TopCat.{u}) (T : TopCat.{u}) where
  leg (i : I) : D.obj (.op i) → (X.obj i ⟶ T)
  bal {i j : I} (g : i ⟶ j) (d : D.obj (.op j)) : X.map g ≫ leg j d = leg i (D.map g.op d)
structure Coend (D : Iᵒᵖ ⥤ Type u) (X : I ⥤ TopCat.{u}) where
  pt : TopCat.{u}
  incl : Pairing D X pt
  desc {T : TopCat.{u}} : Pairing D X T → (pt ⟶ T)
  fac {T : TopCat.{u}} (s : Pairing D X T) (i : I) (d : D.obj (.op i)) : incl.leg i d ≫ desc s = s.leg i d
  uniq {T : TopCat.{u}} (a b : pt ⟶ T) : (∀ i d, incl.leg i d ≫ a = incl.leg i d ≫ b) → a = b
theorem main : ∀ (D : Iᵒᵖ ⥤ Type u) (k : I) (s : D ⟶ yoneda.obj k) (r : yoneda.obj k ⟶ D), s ≫ r = 𝟙 D → ∀ (X Y : I ⥤ TopCat.{u}) (f : X ⟶ Y), ∀ (W : MorphismProperty TopCat.{u}) [W.IsStableUnderRetracts], (∀ i, W (f.app i)) → ∀ (A : Coend D X) (B : Coend D Y) (m : A.pt ⟶ B.pt), (∀ i d, A.incl.leg i d ≫ m = f.app i ≫ B.incl.leg i d) → W m := by sorry
end OMA.S_mo_409606
