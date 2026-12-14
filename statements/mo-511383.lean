import Mathlib

/-!
# Nondegeneracy of the integral on the sum of two left coideal subalgebras

Source: https://mathoverflow.net/questions/511383

Let `H` be a finite-dimensional semisimple Hopf algebra over `ℂ` and let `λ ∈ H*` be a nonzero
integral. By Larson-Sweedler the bilinear form `(x, y) ↦ λ (x * y)` is nondegenerate on `H`, and
its restriction to any left coideal subalgebra is nondegenerate as well. The source asks:

**Question.** If `L` and `K` are left coideal subalgebras of `H`, is the restriction of
`λ` to the subspace `L + K` necessarily nondegenerate?

The only answer proves the special case where one of `L`, `K` is a Hopf subalgebra and states
that the general case is open. `main` states the affirmative answer; a disproof is a semisimple
Hopf algebra with two left coideal subalgebras `L`, `K` and a nonzero `x ∈ L + K` with
`λ (x * y) = 0` for all `y ∈ L + K`.

Formalization. `H` is a `HopfAlgebra ℂ H` that is finite-dimensional and semisimple as a ring.
An integral in `H*` is a left integral `φ`, i.e. `Σ x₁ φ(x₂) = φ(x) 1` for all `x`, written with
`Coalgebra.comul` and `TensorProduct.rid`. Since a semisimple Hopf algebra over `ℂ` is
cosemisimple, `H*` is unimodular and left and right integrals coincide. A left coideal
subalgebra is a subalgebra `L` with `Δ(L) ⊆ H ⊗ L`, where `H ⊗ L` is the image of
`H ⊗ L → H ⊗ H` (injective over a field). Nondegeneracy of the restriction to the finite-
dimensional subspace `L + K` is stated as triviality of its left radical, which is equivalent to
nondegeneracy in finite dimension.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_511383

def IsLeftIntegral {H : Type} [Ring H] [HopfAlgebra ℂ H] (φ : Module.Dual ℂ H) : Prop :=
  ∀ x : H, TensorProduct.rid ℂ H (LinearMap.lTensor H φ (Coalgebra.comul x)) = φ x • (1 : H)

def IsLeftCoideal {H : Type} [Ring H] [HopfAlgebra ℂ H] (L : Subalgebra ℂ H) : Prop :=
  ∀ x ∈ L, Coalgebra.comul (R := ℂ) x ∈
    LinearMap.range (LinearMap.lTensor H (Subalgebra.val L).toLinearMap)

theorem main :
    ∀ (H : Type) [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] [IsSemisimpleRing H]
      (φ : Module.Dual ℂ H), φ ≠ 0 → IsLeftIntegral φ →
      ∀ L K : Subalgebra ℂ H, IsLeftCoideal L → IsLeftCoideal K →
        ∀ x ∈ Subalgebra.toSubmodule L ⊔ Subalgebra.toSubmodule K,
          (∀ y ∈ Subalgebra.toSubmodule L ⊔ Subalgebra.toSubmodule K, φ (x * y) = 0) →
            x = 0 := by
  sorry

end OMA.S_mo_511383
