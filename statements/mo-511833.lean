import Mathlib

/-!
# Multiplicity-one occurrence of `𝔨`-types for symmetric pairs

Source: https://mathoverflow.net/questions/511833

Let `(𝔤, 𝔨)` be a symmetric pair, where `𝔤` is a semisimple complex Lie algebra and `𝔨` is the
fixed-point subalgebra of an involutive automorphism of `𝔤`. The source asks:

**Question.** If an irreducible `𝔨`-module `M` occurs as a submodule of (the restriction to
`𝔨` of) some finite-dimensional `𝔤`-module, does there exist a dominant integral weight `λ`
with `[L(λ)|_𝔨 : M] = 1`?

In the comments the question is restated as "if a `𝔨`-module appears in a finite-dimensional
`𝔤`-module, must it also appear with multiplicity one?"; the asker reports only checking
examples, and there is no answer. `main` states the affirmative answer; a disproof is a symmetric
pair and an irreducible `𝔨`-module `M` occurring in some finite-dimensional `𝔤`-module but with
multiplicity different from one in every finite-dimensional irreducible `𝔤`-module.

Formalization. The involution is a Lie algebra automorphism `θ` with `θ (θ x) = x` and `𝔨` is
its fixed-point subalgebra `fixedSubalgebra θ`. Finite-dimensional `𝔤`-modules are restricted
to `𝔨` through the subalgebra action. The modules `L(λ)`, `λ ∈ P⁺`, are exactly the
finite-dimensional irreducible `𝔤`-modules. Since `𝔨` is reductive in `𝔤`, `L(λ)|_𝔨` is
semisimple and `End_𝔨(M) = ℂ`, so the multiplicity `[L(λ)|_𝔨 : M]` equals
`dim Hom_𝔨(M, L(λ))`, written as the `finrank` of the space of `𝔨`-module maps.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_511833

def fixedSubalgebra {g : Type} [LieRing g] [LieAlgebra ℂ g] (θ : g ≃ₗ⁅ℂ⁆ g) :
    LieSubalgebra ℂ g where
  carrier := {x | θ x = x}
  add_mem' := by
    intro a b ha hb
    change θ a = a at ha
    change θ b = b at hb
    change θ (a + b) = a + b
    rw [map_add, ha, hb]
  zero_mem' := by
    change θ 0 = 0
    exact map_zero θ
  smul_mem' := by
    intro c x hx
    change θ x = x at hx
    change θ (c • x) = c • x
    rw [map_smul, hx]
  lie_mem' := by
    intro x y hx hy
    change θ x = x at hx
    change θ y = y at hy
    change θ ⁅x, y⁆ = ⁅x, y⁆
    rw [LieEquiv.map_lie, hx, hy]

theorem main :
    ∀ (g : Type) [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
      [LieAlgebra.IsSemisimple ℂ g] (θ : g ≃ₗ⁅ℂ⁆ g), (∀ x, θ (θ x) = x) →
      ∀ (M : Type) [AddCommGroup M] [Module ℂ M] [LieRingModule (fixedSubalgebra θ) M]
        [LieModule ℂ (fixedSubalgebra θ) M], LieModule.IsIrreducible ℂ (fixedSubalgebra θ) M →
        (∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : LieRingModule g W)
            (_ : LieModule ℂ g W), FiniteDimensional ℂ W ∧
            ∃ f : M →ₗ⁅ℂ, fixedSubalgebra θ⁆ W, Function.Injective f) →
        ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : LieRingModule g V)
          (_ : LieModule ℂ g V), FiniteDimensional ℂ V ∧ LieModule.IsIrreducible ℂ g V ∧
          Module.finrank ℂ (M →ₗ⁅ℂ, fixedSubalgebra θ⁆ V) = 1 := by
  sorry

end OMA.S_mo_511833
