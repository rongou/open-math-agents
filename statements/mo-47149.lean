import Mathlib
/-! # Quotient of an algebraic group by the connected component containing identity
https://mathoverflow.net/questions/47149

Counterexample: the fiberwise component quotient of μ₂ over ℤ.
-/
namespace OMA.S_mo_47149
open AlgebraicGeometry CategoryTheory
noncomputable abbrev ZS := Spec (CommRingCat.of ℤ)
noncomputable def toZ (A : CommRingCat) : Spec A ⟶ ZS := Spec.map (CommRingCat.ofHom (Int.castRingHom A))
abbrev MuTwo (A : CommRingCat) := {x : A // x ^ 2 = 1}
def sameComponent {A : CommRingCat} (x y : MuTwo A) : Prop :=
  ∀ P : PrimeSpectrum A, x.val - y.val ∈ P.asIdeal
noncomputable def pullRoot {A B : CommRingCat} (f : A ⟶ B) (x : MuTwo A) : MuTwo B :=
  ⟨f.hom x.val, by rw [← map_pow, x.property, map_one]⟩
theorem main : ¬ ∃ (Q : Scheme.{0}) (q : ∀ A : CommRingCat, MuTwo A → (Spec A ⟶ Q)),
    (∀ {A B} (f : A ⟶ B) (x : MuTwo A), Spec.map f ≫ q A x = q B (pullRoot f x)) ∧
    (∀ A (x y : MuTwo A), q A x = q A y ↔ sameComponent x y) := by sorry
end OMA.S_mo_47149
