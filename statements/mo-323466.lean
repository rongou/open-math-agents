import Mathlib
/-! # Finding a curve through a zero-cycle and a dense subset
https://mathoverflow.net/questions/323466 -/
namespace OMA.S_mo_323466
open AlgebraicGeometry CategoryTheory
noncomputable section
local instance (k : Type) [Field k] (σ : Type) : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ k) := MvPolynomial.gradedAlgebra
/-- Inclusion of scalars in the degree-zero homogeneous component. -/
def scalarMap (k : Type) [Field k] (n : ℕ) : k →+* (MvPolynomial.homogeneousSubmodule (Fin (n+1)) k 0) where
  toFun a := ⟨MvPolynomial.C a, MvPolynomial.isHomogeneous_C _ a⟩
  map_one' := Subtype.ext (map_one MvPolynomial.C)
  map_zero' := Subtype.ext (map_zero MvPolynomial.C)
  map_add' a b := Subtype.ext (map_add MvPolynomial.C a b)
  map_mul' a b := Subtype.ext (map_mul MvPolynomial.C a b)
/-- The structural morphism of standard projective space. -/
def spaceMap (k : Type) [Field k] (n : ℕ) :
    Proj (MvPolynomial.homogeneousSubmodule (Fin (n+1)) k) ⟶ Spec (CommRingCat.of k) :=
  Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (scalarMap k n))
/-- Projectivity over a field, including projective zero-space. -/
def ProjectiveOver (k : Type) [Field k] {X : Scheme} (f : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  IsIso f ∨ ∃ (n : ℕ) (i : X ⟶ _), IsClosedImmersion i ∧ i ≫ spaceMap k n = f
/-- Dimension one via strict chains of nonempty irreducible closed subsets. -/
def Curve (X : Scheme) (C : Set X) : Prop :=
  IsClosed C ∧ IsIrreducible C ∧
  (∃ D : Set X, IsClosed D ∧ IsIrreducible D ∧ D ⊂ C) ∧
  ¬ ∃ D E : Set X, IsClosed D ∧ IsIrreducible D ∧ IsClosed E ∧ IsIrreducible E ∧ D ⊂ E ∧ E ⊂ C

theorem main : ∀ (k : Type) [Field k] (X : Scheme) (f : X ⟶ Spec (CommRingCat.of k)),
  Smooth f → IsIntegral X → ProjectiveOver k f →
  ∀ U : Set X, IsOpen U → Dense U → ∀ z : {p : X // IsClosed ({p} : Set X)} →₀ ℤ,
  ∃ C : Set X, Curve X C ∧ (∀ p ∈ z.support, p.val ∈ C) ∧ (C ∩ U).Nonempty := by sorry
end
end OMA.S_mo_323466
