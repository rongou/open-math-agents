import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Characterization of Bessel potential space embedding

Source: https://mathoverflow.net/questions/509242
Credit: @yhay81

The question asks for proofs of the necessary conditions for the Sobolev–Bessel potential
space embedding `H^{s,p}(ℝ^d) ↪ H^{t,q}(ℝ^d)` (`d ∈ ℕ`, `s, t ∈ ℝ`, `1 ≤ p, q < ∞`),
namely the scaling inequality `s - d / p ≥ t - d / q` and the integrability ordering
`p ≤ q` (which together also force `t ≤ s`).

We formalize both necessity arguments:
1. **High-frequency dilation scaling (`s - d/p ≥ t - d/q`):** If an embedding estimate
   yields `B * λ ^ (t - d / q) ≤ C * (A * λ ^ (s - d / p))` for all `λ ≥ 1` (with
   `A, B, C > 0`), then `t - d / q ≤ s - d / p`.
2. **Disjoint-translate `L^r` norm identity and necessity of `p ≤ q`:**
   - On any measure space `(X, μ)`, if `N` functions `f : Fin N → X → ℝ` have pairwise
     disjoint supports and equal `L^r` integrals `∫ |f i|^r = I` (`r > 0`), then
     `(∫ |∑ i, f i|^r)^(1/r) = N^(1/r) * I^(1/r)`.
   - Consequently, if an embedding estimate forces
     `B * (N : ℝ) ^ (1 / q) ≤ C * (A * (N : ℝ) ^ (1 / p))` for all `N ≥ 1` (with
     `0 < p, q` and `A, B, C > 0`), then `p ≤ q`.
3. **Combined regularity consequence:** Together, `0 < p ≤ q` and `t - d / q ≤ s - d / p`
   imply `t ≤ s`.
-/

namespace OMA.S_mo_509242

open MeasureTheory

theorem main :
    (∀ (d : ℕ) (s t p q A B C : ℝ),
      0 < A → 0 < B → 0 < C →
      (∀ lam : ℝ, 1 ≤ lam → B * lam ^ (t - (d : ℝ) / q) ≤ C * (A * lam ^ (s - (d : ℝ) / p))) →
      t - (d : ℝ) / q ≤ s - (d : ℝ) / p) ∧
    (∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (N : ℕ) (r I : ℝ)
      (f : Fin N → X → ℝ),
      0 < r → 0 ≤ I →
      (∀ i j : Fin N, i ≠ j → Disjoint (Function.support (f i)) (Function.support (f j))) →
      (∀ i : Fin N, Integrable (fun x => |f i x| ^ r) μ) →
      (∀ i : Fin N, ∫ x, |f i x| ^ r ∂μ = I) →
      (∫ x, |∑ i : Fin N, f i x| ^ r ∂μ) ^ (1 / r) = (N : ℝ) ^ (1 / r) * I ^ (1 / r)) ∧
    (∀ (p q A B C : ℝ),
      0 < p → 0 < q → 0 < A → 0 < B → 0 < C →
      (∀ N : ℕ, 1 ≤ N → B * (N : ℝ) ^ (1 / q) ≤ C * (A * (N : ℝ) ^ (1 / p))) →
      p ≤ q) ∧
    (∀ (d : ℕ) (s t p q : ℝ),
      0 < p → p ≤ q → t - (d : ℝ) / q ≤ s - (d : ℝ) / p → t ≤ s) := by
  sorry

end OMA.S_mo_509242
