import Mathlib
/-! # What about lax-coherence results?
https://mathoverflow.net/questions/111284 -/
namespace OMA.S_mo_111284
open CategoryTheory Bicategory
variable {B C : Type*} [Bicategory B] [Bicategory C]
inductive Expr (B : Type*) [Bicategory B] : B → B → Type _ where
| atom {a b : B} (f : a ⟶ b) : Expr B a b
| one (a : B) : Expr B a a
| mul {a b c : B} : Expr B a b → Expr B b c → Expr B a c

def val {a b : B} : Expr B a b → (a ⟶ b)
| .atom f => f
| .one a => 𝟙 a
| .mul x y => val x ≫ val y

def img (F : LaxFunctor B C) {a b : B} : Expr B a b → (F.obj a ⟶ F.obj b)
| .atom f => F.map f
| .one a => 𝟙 (F.obj a)
| .mul x y => img F x ≫ img F y

inductive Move (F : LaxFunctor B C) : {a b : B} → (x y : Expr B a b) → (val x ⟶ val y) → (img F x ⟶ img F y) → Prop where
| assoc {a b c d : B} (x : Expr B a b) (y : Expr B b c) (z : Expr B c d) : Move F (.mul (.mul x y) z) (.mul x (.mul y z)) (α_ _ _ _).hom (α_ _ _ _).hom
| left {a b : B} (x : Expr B a b) : Move F x (.mul (.one a) x) (λ_ _).inv (λ_ _).inv
| right {a b : B} (x : Expr B a b) : Move F x (.mul x (.one b)) (ρ_ _).inv (ρ_ _).inv
| symm {a b : B} {x y : Expr B a b} (i : val x ≅ val y) (j : img F x ≅ img F y) : Move F x y i.hom j.hom → Move F y x i.inv j.inv
| refl {a b : B} (x : Expr B a b) : Move F x x (𝟙 _) (𝟙 _)
| trans {a b : B} {x y z : Expr B a b} {p : val x ⟶ val y} {q : val y ⟶ val z} {u : img F x ⟶ img F y} {v : img F y ⟶ img F z} : Move F x y p u → Move F y z q v → Move F x z (p ≫ q) (u ≫ v)
| wl {a b c : B} (x : Expr B a b) {y z : Expr B b c} {p : val y ⟶ val z} {q : img F y ⟶ img F z} : Move F y z p q → Move F (.mul x y) (.mul x z) (val x ◁ p) (img F x ◁ q)
| wr {a b c : B} {x y : Expr B a b} (z : Expr B b c) {p : val x ⟶ val y} {q : img F x ⟶ img F y} : Move F x y p q → Move F (.mul x z) (.mul y z) (p ▷ val z) (q ▷ img F z)

inductive Pasting (F : LaxFunctor B C) : {a b : B} → (x : Expr B a b) → (img F x ⟶ F.map (val x)) → Prop where
| atom {a b : B} (f : a ⟶ b) : Pasting F (.atom f) (𝟙 _)
| one (a : B) : Pasting F (.one a) (F.mapId a)
| join {a b c : B} {x : Expr B a b} {y : Expr B b c} {p q} : Pasting F x p → Pasting F y q → Pasting F (.mul x y) (p ▷ img F y ≫ F.map (val x) ◁ q ≫ F.mapComp _ _)
| transport {a b : B} {x y : Expr B a b} (i : val x ≅ val y) {j p} : Move F x y i.hom j → Pasting F y p → Pasting F x (j ≫ p ≫ F.map₂ i.inv)

theorem main : ∀ (F : LaxFunctor B C) {a b : B} (x : Expr B a b) {p q}, Pasting F x p → Pasting F x q → p = q := by sorry
end OMA.S_mo_111284
