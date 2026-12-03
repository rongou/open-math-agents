import Mathlib

/-!
# Topological spaces with nowhere locally constant functions to the reals
Source: https://mathoverflow.net/questions/423515
Credit: @pankajarm
What is stated: For any completely regular topological space `X`, the existence of a continuous
nowhere locally constant function `f : C(X, ℝ)` (i.e. not constant on any nonempty open set) is
characterized algebraically by each of three equivalent conditions:
1. There exists `f ∈ C(X, ℝ)` with no nonzero eigenfunction in `C(X, ℝ)` (i.e. `f * g = c • g`
   implies `g = 0`).
2. There exists `f ∈ C^*(X, ℝ)` (`BoundedContinuousFunction X ℝ`) with no nonzero eigenfunction
   in `C^*(X, ℝ)`.
3. There exists a Hermitian (self-adjoint, i.e. `∀ x, star (f x) = f x`) element
   `f ∈ C^*(X, ℂ)` (`BoundedContinuousFunction X ℂ`) with no nonzero eigenfunction in `C^*(X, ℂ)`.
Reading choices: A continuous function `f : C(X, ℝ)` being nowhere locally constant is stated
directly as `∀ U : Set X, IsOpen U → U.Nonempty → ¬ Set.Subsingleton (f '' U)`, matching the
asker's definition (not constant on any nonempty open set). Completely regular spaces use Mathlib's
`CompletelyRegularSpace X`. The rings `C(X)`, `C^*(X)`, and `C^*_ℂ(X)` are formalized via
`C(X, ℝ)`, `BoundedContinuousFunction X ℝ`, and `BoundedContinuousFunction X ℂ` respectively.
We state the characterization in positive form (existence of a nowhere locally constant function),
which is logically equivalent to the contrapositive formulation in the posted answer.
Asks left out: Sufficient conditions from the other answer (which do not give a characterization
of all such spaces).
How it is settled: Proved. If `f * g = c • g` for some `g ≠ 0`, then `f` is constant (equal to
`c`) on the nonempty open set `{x | g x ≠ 0}`; conversely, if `f` is constant on a nonempty open
set `U`, complete regularity yields a bounded continuous bump function `g` supported in `U` with
`g x₀ = 1` (hence `g ≠ 0`) satisfying `f * g = c • g`. Passing between `C(X, ℝ)` and `C^*(X, ℝ)`
uses composition with `Real.arctan`, which is continuous, bounded, and injective.
-/

namespace OMA.S_mo_423515

theorem main :
    ∀ (X : Type) [TopologicalSpace X] [CompletelyRegularSpace X],
      ((∃ f : C(X, ℝ),
          ∀ U : Set X, IsOpen U → U.Nonempty → ¬ Set.Subsingleton (f '' U)) ↔
        (∃ f : C(X, ℝ),
          ∀ (g : C(X, ℝ)) (c : ℝ), f * g = c • g → g = 0)) ∧
      ((∃ f : C(X, ℝ),
          ∀ U : Set X, IsOpen U → U.Nonempty → ¬ Set.Subsingleton (f '' U)) ↔
        (∃ f : BoundedContinuousFunction X ℝ,
          ∀ (g : BoundedContinuousFunction X ℝ) (c : ℝ), f * g = c • g → g = 0)) ∧
      ((∃ f : C(X, ℝ),
          ∀ U : Set X, IsOpen U → U.Nonempty → ¬ Set.Subsingleton (f '' U)) ↔
        (∃ f : BoundedContinuousFunction X ℂ,
          (∀ x, star (f x) = f x) ∧
          ∀ (g : BoundedContinuousFunction X ℂ) (c : ℂ), f * g = c • g → g = 0)) := by
  sorry

end OMA.S_mo_423515
