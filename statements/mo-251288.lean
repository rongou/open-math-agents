import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation

/-!
# Comparison of Clifford norms and Pin group conventions

Source: https://mathoverflow.net/questions/251288, question body.

The question compares the two standard Clifford norms on the Clifford algebra `Cl(q)` of a
quadratic form `q : V → K`: `N(x) = t(α(x)) * x` and `N'(x) = t(x) * x`, where `α` is the
grade involution (`CliffordAlgebra.involute`, determined by `α(ι v) = -ι v`) and `t` is the
principal antiautomorphism (`CliffordAlgebra.reverse`, determined by `t(ι v) = ι v`).
It observes that the resulting Pin groups `{x | N(x) = 1}` and `{x | N'(x) = 1}` do not agree
in general, while they yield the same Spin groups because `N` and `N'` coincide on the even
subalgebra `{x | α(x) = x}`.

We formalize:
1. For any field `K`, `K`-vector space `V`, and quadratic form `Q : QuadraticForm K V`,
   `N(ι v) = -(algebraMap K _ (Q v))` and `N'(ι v) = algebraMap K _ (Q v)` for all `v : V`,
   and `N(x) = N'(x)` whenever `CliffordAlgebra.involute x = x`.
2. For `K = ℝ`, `V = ℝ`, and `Q = QuadraticMap.sq` (`Q v = v^2`), the sets
   `{x | N(x) = 1}` and `{x | N'(x) = 1}` are distinct (witnessed by `ι 1`).

Credit: @yhay81

Not stated here: the Cartan-Dieudonné surjection from the Clifford group onto `O(q)`, the
third convention using `N^2`, and the literature survey requested by the question.
-/

namespace OMA.S_mo_251288

/-- The Clifford norm `N(x) = t(α(x)) * x`. -/
noncomputable def cliffordNorm {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (x : CliffordAlgebra Q) : CliffordAlgebra Q :=
  CliffordAlgebra.reverse (CliffordAlgebra.involute x) * x

/-- Scharlau's Clifford norm `N'(x) = t(x) * x`. -/
noncomputable def cliffordNorm' {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (x : CliffordAlgebra Q) : CliffordAlgebra Q :=
  CliffordAlgebra.reverse x * x

/-- Basic identities relating `N` and `N'`, their agreement on even elements, and their
disagreement for the standard 1-dimensional real quadratic form `v ↦ v^2`. -/
theorem main :
    (∀ {K V : Type} [Field K] [AddCommGroup V] [Module K V] (Q : QuadraticForm K V),
      (∀ v : V,
        cliffordNorm Q (CliffordAlgebra.ι Q v) = -(algebraMap K (CliffordAlgebra Q) (Q v)) ∧
        cliffordNorm' Q (CliffordAlgebra.ι Q v) = algebraMap K (CliffordAlgebra Q) (Q v)) ∧
      (∀ x : CliffordAlgebra Q,
        CliffordAlgebra.involute x = x → cliffordNorm Q x = cliffordNorm' Q x)) ∧
    ({x : CliffordAlgebra (QuadraticMap.sq (R := ℝ)) |
        cliffordNorm (QuadraticMap.sq (R := ℝ)) x = 1} ≠
     {x : CliffordAlgebra (QuadraticMap.sq (R := ℝ)) |
        cliffordNorm' (QuadraticMap.sq (R := ℝ)) x = 1}) := by
  sorry

end OMA.S_mo_251288
