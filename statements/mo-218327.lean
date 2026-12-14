import Mathlib
/-! # On a very weak notion of fibration (of topological spaces)
https://mathoverflow.net/questions/218327
A sufficient condition: a pointed contraction of the base admits a compatible deformation of the total space starting at the identity. The comparison at the contraction point is even a homotopy equivalence.
-/
namespace OMA.S_mo_218327
open scoped unitInterval
variable {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
abbrev Fib (f : C(Y,X)) (x : X) := {y : Y // f y = x}
abbrev HF (f : C(Y,X)) (x : X) := {p : Y × C(I,X) // p.2 0 = f p.1 ∧ p.2 1 = x}
def cmp (f : C(Y,X)) (x : X) : C(Fib f x, HF f x) where
  toFun y := ⟨(y.1, ContinuousMap.const I x), y.2.symm, rfl⟩
  continuous_toFun := by fun_prop

theorem main : ∀ (f : C(Y,X)) (x : X) (h : C(I × X,X)) (k : C(I × Y,Y)),
    (∀ z, h (0,z) = z) → (∀ z, h (1,z) = x) → (∀ t, h (t,x) = x) →
    (∀ y, k (0,y) = y) → (∀ t y, f (k (t,y)) = h (t,f y)) →
    ∃ r : C(HF f x, Fib f x), (r.comp (cmp f x)).Homotopic (ContinuousMap.id _) ∧
      ((cmp f x).comp r).Homotopic (ContinuousMap.id _) := by sorry
end OMA.S_mo_218327
