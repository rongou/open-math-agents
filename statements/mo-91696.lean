import Mathlib

/-! # Are torsors over unipotent groups trivial?
https://mathoverflow.net/questions/91696

A counterexample in characteristic two. The kernel of P is a closed subgroup
of the vector group, and the indicated fiber is its translation torsor.
Over the algebraic closure both are parametrized by one affine coordinate.
-/
namespace OMA.S_mo_91696
abbrev K := RatFunc (ZMod 2)
noncomputable abbrev t : K := RatFunc.X
def P {R : Type*} [CommRing R] (c : R) (v : R × R) := v.1^4 + v.1 + c*v.2^4
 theorem main :
 (∀ (R : Type) [CommRing R] [Algebra K R], let c := algebraMap K R t;
   (∀ v w : R × R, P c (v+w) = P c v + P c w) ∧
   (∀ v w : R × R, P c v = c^2 → P c w = c^2 → ∃! g : R × R, P c g = 0 ∧ g + v = w)) ∧
 (∃ u : AlgebraicClosure K, u ≠ 0 ∧ u^4 = algebraMap K _ t ∧
   ∀ (R : Type) [CommRing R] [Algebra (AlgebraicClosure K) R] (b : R),
     let a := algebraMap (AlgebraicClosure K) R u;
     Function.Bijective (fun v : {v : R × R // P (a^4) v = b} => v.val.1 + a*v.val.2)) ∧
 ¬ ∃ v : K × K, P t v = t^2 := by sorry
end OMA.S_mo_91696
