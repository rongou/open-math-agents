import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Is the space of analytic sections of a vector bundle a Fréchet space?
Source: https://mathoverflow.net/questions/423858
Credit: @yhay81

The question asks whether the space `Γ^ω(M, E)` of real-analytic sections of
a real-analytic vector bundle `E → M` over a compact manifold `M` carries a
natural Fréchet space structure, or at least is a Baire topological vector
space.

The answer is negative: the natural inductive-limit (Silva / LF) topology on
real-analytic functions expresses `Γ^ω(M, E)` as a countable union of strictly
increasing closed proper subspaces (functions extending holomorphically to
neighborhoods of radius `1 / (n + 1)`), and no topological vector space that
is a countable union of closed proper subspaces can be a Baire space (hence
cannot be a Fréchet space).

We formalize both parts:
1. Abstract Baire-category obstruction: if a real topological vector space `X`
   is covered by a countable family of closed proper subspaces `E : ℕ → Submodule ℝ X`,
   then `X` is not a `BaireSpace`.
2. Concrete realization for real-analytic functions on `S¹` modeled by
   exponentially decaying Fourier coefficients: the subspaces
   `analyticBand r = {c : ℕ → ℝ | Summable (fun k => |c k| * exp (r * k))}`
   satisfy `analyticBand (1 / (n + 1)) ⊊ analyticBand (1 / (n + 2))` for every
   `n : ℕ`, so the union `⋃ n, analyticBand (1 / (n + 1))` is a strictly
   increasing countable union of subspaces (hence fails to be Baire under any
   TVS topology making each `analyticBand (1 / (n + 1))` closed).
-/

namespace OMA.S_mo_423858

/-- Sequences of Fourier coefficients with exponential decay rate `r > 0`,
corresponding to real-analytic functions extending holomorphically to a strip
of width `r`. -/
def analyticBand (r : ℝ) : Set (ℕ → ℝ) :=
  {c : ℕ → ℝ | Summable (fun k : ℕ => |c k| * Real.exp (r * (k : ℝ)))}

theorem main :
    (∀ {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
      [ContinuousAdd X] [ContinuousSMul ℝ X]
      (E : ℕ → Submodule ℝ X),
      (∀ n : ℕ, IsClosed (E n : Set X)) →
      (∀ n : ℕ, (E n : Set X) ≠ Set.univ) →
      (⋃ n : ℕ, (E n : Set X)) = Set.univ →
      ¬ BaireSpace X) ∧
    (∀ n : ℕ,
      analyticBand (1 / ((n : ℝ) + 1)) ⊆ analyticBand (1 / ((n : ℝ) + 2)) ∧
      ∃ c : ℕ → ℝ,
        c ∈ analyticBand (1 / ((n : ℝ) + 2)) ∧
        c ∉ analyticBand (1 / ((n : ℝ) + 1))) := by
  sorry

end OMA.S_mo_423858
