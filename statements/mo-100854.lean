import Mathlib
/-! # A generator-independent relative jet algebra
https://mathoverflow.net/questions/100854 -/
namespace OMA.S_mo_100854
open scoped BigOperators
variable (R B : Type*) [CommRing R] [CommRing B] [Algebra R B] (n : ℕ)
abbrev W := Fin (n+1) → B
abbrev P := SymmetricAlgebra R (W B n)
noncomputable def inc (i : Fin (n+1)) : B →ₗ[R] P R B n := (SymmetricAlgebra.ι R _).comp (LinearMap.single R (fun _ => B) i)
noncomputable def defect (i : Fin (n+1)) : TensorProduct R B B →ₗ[R] P R B n := (inc R B n i).comp (LinearMap.mul' R B) - ∑ p : Fin (n+1), if p ≤ i then (LinearMap.mul' R _).comp (TensorProduct.map (inc R B n p) (inc R B n (i-p))) else 0
def conv {C : Type*} [CommRing C] (f : Fin (n+1) → B → C) (i : Fin (n+1)) (a b : B) := ∑ p : Fin (n+1), if p ≤ i then f p a * f (i-p) b else 0
noncomputable def rel : Ideal (P R B n) := Ideal.span ((Set.range fun i => inc R B n i 1 - (if i = 0 then 1 else 0)) ∪ ⋃ i, Set.range (defect R B n i))
abbrev J := P R B n ⧸ rel R B n
noncomputable def coeff (i : Fin (n+1)) (a : B) : J R B n := Ideal.Quotient.mk _ (inc R B n i a)
theorem main : ∀ (R B : Type*) [CommRing R] [CommRing B] [Algebra R B] (n : ℕ) (C : Type*) [CommRing C] [Algebra R C] (f : Fin (n+1) → B →ₗ[R] C), (∀ i, f i 1 = if i = 0 then 1 else 0) → (∀ i a b, f i (a*b) = conv B n (fun j => f j) i a b) → ∃! g : J R B n →ₐ[R] C, ∀ i a, g (coeff R B n i a) = f i a := by sorry
end OMA.S_mo_100854
