import Mathlib
/-! # Lie algebra associated to a profinite group
https://mathoverflow.net/questions/258705
We use the category of abelian Lie algebras: the bracket is identically zero,
so its Lie morphisms are exactly the linear maps. -/
namespace OMA.S_mo_258705
open CategoryTheory
abbrev K := ZMod 2
structure LieObj where
  carrier : Type
  [ringInst : LieRing carrier]
  [algInst : LieAlgebra K carrier]
instance (L : LieObj) : LieRing L.carrier := L.ringInst
instance (L : LieObj) : LieAlgebra K L.carrier := L.algInst
instance : Category LieObj where
  Hom A B := A.carrier →ₗ⁅K⁆ B.carrier
  id A := LieHom.id
  comp f g := g.comp f
abbrev Elementary (G : ProfiniteGrp.{0}) := ∃ n : ℕ, Nonempty (G ≃* Multiplicative (Fin n → K))
theorem main : ∃ F : ProfiniteGrp.{0} ⥤ LieObj, ∀ (G H : ProfiniteGrp), Elementary G → Elementary H → Function.Bijective (F.map (X := G) (Y := H)) := by sorry
end OMA.S_mo_258705
