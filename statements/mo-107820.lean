import Mathlib

/-! # Homotopy pullbacks of tensor product chain complexes
Source: https://mathoverflow.net/questions/107820

Counterexample over ℚ. For vector spaces regarded as cochain complexes in
 degree zero, the homotopy pullback of `A → C ← B` is the two-term complex
`A × B → C`, in degrees 0 and 1, whose differential is `f(a)-g(b)`.
Its H⁰ is the kernel and its H¹ is the cokernel of this differential.
We use the cospans ℚ → ℚ ← 0 and 0 → ℚ ← ℚ, with identity legs.
The first two differentials are bijective (so both pullbacks are acyclic),
whereas the termwise tensor differential is not surjective (so H¹ ≠ 0).
For comparison, the two zero cospans have bijective differentials, as does
 their termwise tensor. Thus even the homology of the output cannot be
recovered from the quasi-isomorphism types of the two input pullbacks.
-/
namespace OMA.S_mo_107820

abbrev Z := PUnit

def fiberDifferential {A B C : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [Module ℚ A] [Module ℚ B] [Module ℚ C]
    (f : A →ₗ[ℚ] C) (g : B →ₗ[ℚ] C) : A × B →ₗ[ℚ] C :=
  f.comp (LinearMap.fst ℚ A B) - g.comp (LinearMap.snd ℚ A B)

abbrev f : ℚ →ₗ[ℚ] ℚ := LinearMap.id
abbrev g : Z →ₗ[ℚ] ℚ := 0
abbrev ft : Z →ₗ[ℚ] ℚ := 0
abbrev gt : ℚ →ₗ[ℚ] ℚ := LinearMap.id
abbrev z : Z →ₗ[ℚ] Z := 0

theorem main :
    Function.Bijective (fiberDifferential f g) ∧
    Function.Bijective (fiberDifferential ft gt) ∧
    ¬ Function.Surjective (fiberDifferential (TensorProduct.map f ft)
      (TensorProduct.map g gt)) ∧
    Function.Bijective (fiberDifferential z z) ∧
    Function.Bijective (fiberDifferential (TensorProduct.map z z)
      (TensorProduct.map z z)) := by sorry
end OMA.S_mo_107820
