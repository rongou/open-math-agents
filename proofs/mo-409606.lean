import OMAStatements.S_mo_409606
import Mathlib
open CategoryTheory OMA.S_mo_409606
namespace OMA
universe u
variable {I : Type u} [Category.{u} I]
variable {D : Iᵒᵖ ⥤ Type u} {k : I}
private def emb (s : D ⟶ yoneda.obj k) (X : I ⥤ TopCat.{u}) : Pairing D X (X.obj k) where
  leg i d := X.map (s.app _ d)
  bal g d := by
    rw [← X.map_comp]
    exact congrArg X.map (ConcreteCategory.congr_hom (s.naturality g.op) d).symm
private theorem split (s : D ⟶ yoneda.obj k) (r : yoneda.obj k ⟶ D) (h : s ≫ r = 𝟙 D) (X : I ⥤ TopCat.{u}) (A : Coend D X) : A.desc (emb s X) ≫ A.incl.leg k (r.app _ (𝟙 k)) = 𝟙 A.pt := by
  apply A.uniq
  intro i d
  rw [← Category.assoc, A.fac, Category.comp_id]
  change X.map (s.app _ d) ≫ _ = _
  rw [A.incl.bal]
  congr 1
  have t := ConcreteCategory.congr_hom (r.naturality (s.app _ d).op) (𝟙 k)
  have q := ConcreteCategory.congr_hom (NatTrans.congr_app h (.op i)) d
  change r.app _ (s.app _ d ≫ 𝟙 k) = _ at t
  simp only [Category.comp_id] at t
  exact t.symm.trans q
end OMA
theorem OMA.solution : type_of% @OMA.S_mo_409606.main := by
  intro I _ D k s r h X Y f W _ hf A B m hm
  apply W.of_retract (g := f.app k) _ (hf k)
  have comm : A.desc (emb s X) ≫ f.app k = m ≫ B.desc (emb s Y) := by
    apply A.uniq
    intro i d
    rw [← Category.assoc, A.fac, ← Category.assoc, hm, Category.assoc, B.fac]
    exact f.naturality _
  exact { i := Arrow.homMk (A.desc (emb s X)) (B.desc (emb s Y)) comm
          r := Arrow.homMk (A.incl.leg k (r.app _ (𝟙 k))) (B.incl.leg k (r.app _ (𝟙 k))) (hm _ _)
          retract := by ext1 <;> first | exact split s r h X A | exact split s r h Y B }
