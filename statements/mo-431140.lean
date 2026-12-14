import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Basic

namespace OMA.S_mo_431140

/-!
# MO-431140: Reflexive Tensor Powers `(M^[p])^[q] ≅ M^[p * q]`

MathOverflow 431140 asks whether the reflexive tensor power `F^[p] := (F^{⊗ p})**`
satisfies `(F^[p])^[q] ≅ F^[p * q]`.

In the module-theoretic setting over a commutative ring `R`, using Mathlib's
`TensorPower R p M` and `Module.Dual R`, we formalize:
1. Universal duality retraction: for any `R`-module `M`,
   `(Module.Dual.eval R M).dualMap.comp (Module.Dual.eval R (Module.Dual R M)) = LinearMap.id`.
2. Locally free / f.g. projective case: over any commutative ring `R`, for any
   finitely generated projective `R`-module `M` and all `p q : ℕ`,
   `(M^[p])^[q] ≃ₗ[R] M^[p * q]`.
3. Coherent / f.g. module case over any PID (including arbitrary torsion): over any
   principal ideal domain `R`, for any finitely generated `R`-module `M` and all `p q : ℕ`,
   `(M^[p])^[q] ≃ₗ[R] M^[p * q]`.
4. Necessity of finite generation: over `ZMod 2`, for `M = ℕ →₀ ZMod 2`,
   `(M^[1])^[1]` is not linearly equivalent to `M^[1 * 1]`.
-/

/-- The reflexive `p`-th tensor power `M^[p] := (M^{⊗ p})**` of an `R`-module `M`. -/
abbrev ReflexiveTensorPower (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M]
    (p : ℕ) : Type :=
  Module.Dual R (Module.Dual R (TensorPower R p M))

/-- Part 1: Universal duality retraction on any module over any commutative ring. -/
def part1_dual_eval_retract : Prop :=
  ∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M],
    (Module.Dual.eval R M).dualMap.comp (Module.Dual.eval R (Module.Dual R M)) = LinearMap.id

/-- Part 2: For every finitely generated projective module `M` over any commutative ring `R`
and all `p q : ℕ`, `(M^[p])^[q] ≃ₗ[R] M^[p * q]`. -/
def part2_fg_projective_reflexive_power_mul : Prop :=
  ∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] (p q : ℕ),
    Nonempty
      (ReflexiveTensorPower R (ReflexiveTensorPower R M p) q ≃ₗ[R]
        ReflexiveTensorPower R M (p * q))

/-- Part 3: For every finitely generated module `M` (possibly with torsion) over any
principal ideal domain `R` and all `p q : ℕ`, `(M^[p])^[q] ≃ₗ[R] M^[p * q]`. -/
def part3_pid_fg_module_reflexive_power_mul : Prop :=
  ∀ (R M : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (p q : ℕ),
    Nonempty
      (ReflexiveTensorPower R (ReflexiveTensorPower R M p) q ≃ₗ[R]
        ReflexiveTensorPower R M (p * q))

/-- Part 4: Without finite generation, `(M^[1])^[1] ≃ₗ[R] M^[1 * 1]` fails for
`M = ℕ →₀ ZMod 2` over `ZMod 2`. -/
def part4_infinite_dim_counterexample : Prop :=
  ¬ Nonempty
    (ReflexiveTensorPower (ZMod 2) (ReflexiveTensorPower (ZMod 2) (ℕ →₀ ZMod 2) 1) 1 ≃ₗ[ZMod 2]
      ReflexiveTensorPower (ZMod 2) (ℕ →₀ ZMod 2) (1 * 1))

theorem main :
    part1_dual_eval_retract ∧
    part2_fg_projective_reflexive_power_mul ∧
    part3_pid_fg_module_reflexive_power_mul ∧
    part4_infinite_dim_counterexample := by
  sorry

end OMA.S_mo_431140
