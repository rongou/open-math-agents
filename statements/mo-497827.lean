import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Basic

/-!
# Difference between Besov and Triebel-Lizorkin spaces

Source: https://mathoverflow.net/questions/497827
Credit: @yhay81

The question asks about concrete differences between the Besov scale `B^s_{p,q}`
(mixed norm `ℓ^q(L^p)` of Littlewood-Paley blocks) and the Triebel-Lizorkin scale
`F^s_{p,q}` (mixed norm `L^p(ℓ^q)` of Littlewood-Paley blocks). A comment on the
question quotes the inclusion directions between `B^s_{p,q}` and `F^s_{p,q}` with
the directions inverted.

We prove the sharp mixed-norm comparison for all nonnegative arrays `f : Fin m → Fin n → ℝ`
and `0 < p, q`:
1. If `q ≤ p`, then `‖f‖_{L^p(ℓ^q)} ≤ ‖f‖_{ℓ^q(L^p)}` (corresponding to `B^s_{p,q} ↪ F^s_{p,q}`).
2. If `q = p`, then `‖f‖_{L^p(ℓ^q)} = ‖f‖_{ℓ^q(L^p)}` (`B^s_{p,p} = F^s_{p,p}`).
3. If `p ≤ q`, then `‖f‖_{ℓ^q(L^p)} ≤ ‖f‖_{L^p(ℓ^q)}` (corresponding to `F^s_{p,q} ↪ B^s_{p,q}`).
4. Strict separation whenever `q ≠ p`: for the `2 × 2` disjoint-support array `I₂`
   (`f j x = 1` if `j = x` and `0` otherwise), `‖I₂‖_{L^p(ℓ^q)} = 2^(1/p)` while
   `‖I₂‖_{ℓ^q(L^p)} = 2^(1/q)`, strictly separating the two norms.
-/

namespace OMA.S_mo_497827

/-- Besov-type mixed norm `ℓ^q(L^p)` of a nonnegative finite array `f : Fin m → Fin n → ℝ`. -/
noncomputable def besovNorm {m n : ℕ} (p q : ℝ) (f : Fin m → Fin n → ℝ) : ℝ :=
  (∑ j : Fin m, (∑ x : Fin n, (f j x) ^ p) ^ (q / p)) ^ (1 / q)

/-- Triebel-Lizorkin-type mixed norm `L^p(ℓ^q)` of a nonnegative finite array `f : Fin m → Fin n → ℝ`. -/
noncomputable def tlNorm {m n : ℕ} (p q : ℝ) (f : Fin m → Fin n → ℝ) : ℝ :=
  (∑ x : Fin n, (∑ j : Fin m, (f j x) ^ q) ^ (p / q)) ^ (1 / p)

/-- Sharp comparison and strict separation between Besov `ℓ^q(L^p)` and Triebel-Lizorkin
`L^p(ℓ^q)` mixed norms. -/
theorem main :
    (∀ {m n : ℕ} (p q : ℝ) (f : Fin m → Fin n → ℝ),
      0 < p → 0 < q → q ≤ p → (∀ j x, 0 ≤ f j x) →
      tlNorm p q f ≤ besovNorm p q f) ∧
    (∀ {m n : ℕ} (p : ℝ) (f : Fin m → Fin n → ℝ),
      0 < p → (∀ j x, 0 ≤ f j x) →
      tlNorm p p f = besovNorm p p f) ∧
    (∀ {m n : ℕ} (p q : ℝ) (f : Fin m → Fin n → ℝ),
      0 < p → 0 < q → p ≤ q → (∀ j x, 0 ≤ f j x) →
      besovNorm p q f ≤ tlNorm p q f) ∧
    (∀ (p q : ℝ), 0 < p → 0 < q →
      let diag : Fin 2 → Fin 2 → ℝ := fun j x => if j = x then 1 else 0
      tlNorm p q diag = (2 : ℝ) ^ (1 / p) ∧
      besovNorm p q diag = (2 : ℝ) ^ (1 / q) ∧
      (q < p → tlNorm p q diag < besovNorm p q diag) ∧
      (p < q → besovNorm p q diag < tlNorm p q diag)) := by
  sorry

end OMA.S_mo_497827
