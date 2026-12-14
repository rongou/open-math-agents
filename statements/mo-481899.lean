import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# MathOverflow 481899: Representation of Dirac-delta distribution in subspace of functions

Source: https://mathoverflow.net/questions/481899/representation-of-dirac-delta-distribution-in-subspace-of-functions

MathOverflow 481899 considers a finite-dimensional subspace `V = span {φ_1, ..., φ_n} ⊂ L^2(Ω)`
spanned by linearly independent continuous non-negative functions (specifically ReLU ridge
functions `φ_i(x) = max(n_i · x + t_i, 0)` with unit vectors `n_i` and distinct scalars `t_i`),
and asks whether the unique `w ∈ V` satisfying `∫_Ω φ_i(x) w(x) dx = φ_i(x^*)` for all `i`
admits a bound `‖w‖_{L^2(Ω)}^2 ≤ C * n` for a constant `C` without further assumptions on `φ_i`.

The answer is negative: on `Ω = [0, 1]` with `x^* = 0` and unit vector `-1`,
1. Already for `n = 1` and `φ(x) = max((-1) * x + t, 0)` (`0 < t < 1`), the explicit function
   `w = (3 / t^2) • φ ∈ span {φ}` satisfies `∫_[0,1] φ(x) w(x) dx = φ(0)` and
   `∫_[0,1] w(x)^2 dx = 3 / t`, which exceeds any prescribed `C`.
2. More generally, for every `n ≥ 1` and every `C : ℝ`, there exist distinct scalars `t_i` such
   that the `n` continuous non-negative ReLU functions `φ_i(x) = max((-1) * x + t_i, 0)` are
   linearly independent on `[0, 1]` and every continuous `w` satisfying
   `∫_[0,1] φ_i(x) w(x) dx = φ_i(0)` for all `i` obeys `C * n < ∫_[0,1] w(x)^2 dx`.
-/

namespace OMA.S_mo_481899

/-- The 1D ReLU ridge function `φ_t(x) = max((-1) * x + t, 0)` with unit vector `-1`. -/
def reluRidge (t : ℝ) (x : ℝ) : ℝ :=
  max ((-1 : ℝ) * x + t) 0

theorem main :
    (∀ C : ℝ, ∃ (t : ℝ) (w : ℝ → ℝ),
      0 < t ∧ t < 1 ∧
      Continuous (reluRidge t) ∧
      (∀ x : ℝ, 0 ≤ reluRidge t x) ∧
      reluRidge t ≠ 0 ∧
      w ∈ Submodule.span ℝ ({reluRidge t} : Set (ℝ → ℝ)) ∧
      (∫ x in Set.Icc (0 : ℝ) 1, reluRidge t x * w x) = reluRidge t 0 ∧
      C < ∫ x in Set.Icc (0 : ℝ) 1, (w x) ^ 2) ∧
    (∀ (C : ℝ) (n : ℕ), 1 ≤ n →
      ∃ t : Fin n → ℝ,
        Function.Injective t ∧
        (∀ i : Fin n, Continuous (reluRidge (t i)) ∧ ∀ x : ℝ, 0 ≤ reluRidge (t i) x) ∧
        LinearIndependent ℝ (fun i : Fin n => fun x : Set.Icc (0 : ℝ) 1 => reluRidge (t i) x.1) ∧
        ∀ w : ℝ → ℝ, Continuous w →
          (∀ i : Fin n, (∫ x in Set.Icc (0 : ℝ) 1, reluRidge (t i) x * w x) = reluRidge (t i) 0) →
          C * (n : ℝ) < ∫ x in Set.Icc (0 : ℝ) 1, (w x) ^ 2) := by
  sorry

end OMA.S_mo_481899
