import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Convergence of eigenfunctions for Sturm–Liouville operators with singular potentials

Source: https://mathoverflow.net/questions/464411
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

Use the quasi-derivative representation of `−y″ + u′y` from Savchuk and
Shkalikov, https://doi.org/10.1007/BF02674332. For an eigenvalue sequence
converging as in the source, normalize each eigenstate by the norm of
its initial pair `(y(a), y′(a) − u(a)y(a))`, where the second coordinate
is the continuous quasi-derivative. A subsequence then converges
uniformly, and the full sequence converges when the initial pairs
converge, as they can be chosen to do for fixed separated conditions.
-/

namespace OMA.S_mo_464411

open Filter MeasureTheory
open scoped ContDiff Topology

abbrev Eigenstate := ℂ × ℂ
abbrev BoundaryMap := (Eigenstate × Eigenstate) →L[ℂ] Eigenstate

/-- First-order system for the function and its quasi-derivative. -/
def system (u : ℝ → ℂ) (eigenvalue : ℂ) (t : ℝ) (v : Eigenstate) : Eigenstate :=
  (u t * v.1 + v.2, -(eigenvalue + (u t)^2) * v.1 - u t * v.2)

/-- Integral form of the equation with fixed endpoint conditions. -/
def IsNormalizedEigenstate (a b : ℝ) (B : BoundaryMap) (u : ℝ → ℂ)
    (eigenvalue : ℂ) (v : ℝ → Eigenstate) : Prop :=
  ContinuousOn v (Set.Icc a b) ∧ ‖v a‖ = 1 ∧ B (v a, v b) = 0 ∧
    ∀ x ∈ Set.Icc a b, v x = v a + ∫ t in a..x, system u eigenvalue t (v t)

/-- Uniform convergence of both coordinates, and L² convergence of the functions. -/
def ConvergesOn (a b : ℝ) (V : ℕ → ℝ → Eigenstate) (v : ℝ → Eigenstate) : Prop :=
  TendstoUniformlyOn V v atTop (Set.Icc a b) ∧
    Tendsto (fun n => eLpNorm (fun x => (V n x).1 - (v x).1) 2
      (volume.restrict (Set.Icc a b))) atTop (𝓝 0)

theorem main :
    ∀ (a b : ℝ), a < b → ∀ (B : BoundaryMap) (u : ℝ → ℂ) (U : ℕ → ℝ → ℂ),
      let μ := volume.restrict (Set.Icc a b)
      MemLp u 2 μ → (∀ n, ContDiff ℝ ∞ (U n)) → (∀ n, MemLp (U n) 2 μ) →
      Tendsto (fun n => eLpNorm (U n - u) 2 μ) atTop (𝓝 0) →
      ∀ (eigenvalue : ℂ) (Λ : ℕ → ℂ), Tendsto Λ atTop (𝓝 eigenvalue) →
        ∀ V : ℕ → ℝ → Eigenstate, (∀ n, IsNormalizedEigenstate a b B (U n) (Λ n) (V n)) →
          (∃ (v : ℝ → Eigenstate) (φ : ℕ → ℕ),
            StrictMono φ ∧ IsNormalizedEigenstate a b B u eigenvalue v ∧ ConvergesOn a b (V ∘ φ) v) ∧
          ∀ v₀ : Eigenstate, Tendsto (fun n => V n a) atTop (𝓝 v₀) →
            ∃ v : ℝ → Eigenstate,
              v a = v₀ ∧ IsNormalizedEigenstate a b B u eigenvalue v ∧ ConvergesOn a b V v := by
  sorry

end OMA.S_mo_464411
