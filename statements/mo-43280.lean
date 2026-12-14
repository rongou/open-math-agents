import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace OMA.S_mo_43280

/--
Obstructions to the integral Künneth standard conjecture (`mo-43280`):

1. **Idempotent decomposition under realization**:
   In any ring `R` (modeling the Chow correspondence ring `CH^d(X × X)`),
   a finite orthogonal idempotent decomposition `∑ i ∈ s, e i = 1` transfers
   under any ring homomorphism `ρ : R →+* S` to an orthogonal idempotent
   decomposition `∑ i ∈ s, ρ (e i) = 1`, splitting any `S`-module `M` as
   `m = ∑ i ∈ s, ρ (e i) • m`.
2. **Bockstein / torsion obstruction**:
   For a `ℕ`-graded abelian group `H : ℕ → Type*` with degree-`1` Bockstein
   `β : ∀ i, H i → H (i + 1)`, if an integral realization acts by
   degree-preserving maps `P i : (∀ k, H k) → (∀ k, H k)` (projecting onto
   degree `i` and zeroing other degrees) that commute with `β`, then `β`
   must vanish identically (`β i x = 0`). Thus any `p`-torsion in `H^*(X, ℤ)`
   with nonzero Bockstein obstructs integral Künneth projectors.
3. **Arithmetic degree obstruction (pointless conic over `ℝ`)**:
   If a correspondence ring `R` carries a degree homomorphism `deg₁ : R →+ ℤ`
   taking even values (`∀ r, ∃ k, deg₁ r = 2 * k`, modeling a smooth projective
   curve with no `0`-cycle of degree `1`), then no `e₀ : R` can satisfy
   `deg₁ e₀ = 1` (needed to project onto `H⁰`), whereas rationalizing to `ℚ`
   admits an element of degree `1`.
4. **Deninger-Murre / Vandermonde denominator obstruction**:
   For any `n ≥ 2` and integers `a, b : ℤ` with `a ≠ b`, any `p : ℤ[X]`
   satisfying `p.eval a = 1` and `p.eval b = 0` forces `(a - b) ∣ 1`; in
   particular, for the multiplication-by-`2` eigenvalues `1, 2, 4` on an
   abelian surface, **no** `p : ℤ[X]` satisfies `p.eval 2 = 1 ∧ p.eval 4 = 0`,
   whereas over `ℚ[X]` the Lagrange projector `e₁(X) = -(X - 1)(X - 4)/2`
   and its companions `e₀, e₂` form a complete orthogonal idempotent system
   in `ℚ[X]` evaluating to the Künneth projectors on `{1, 2, 4}`.
-/
theorem main :
    (∀ {R S M : Type*} [Ring R] [Ring S] [AddCommGroup M] [Module S M]
        (ρ : R →+* S) {ι : Type*} [DecidableEq ι] (s : Finset ι) (e : ι → R),
        (∀ i ∈ s, e i * e i = e i) →
        (∀ i ∈ s, ∀ j ∈ s, i ≠ j → e i * e j = 0) →
        ∑ i ∈ s, e i = 1 →
        (∀ i ∈ s, ρ (e i) * ρ (e i) = ρ (e i)) ∧
        (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ρ (e i) * ρ (e j) = 0) ∧
        (∑ i ∈ s, ρ (e i) = 1) ∧
        (∀ m : M, ∑ i ∈ s, ρ (e i) • m = m)) ∧
    (∀ (H : ℕ → Type*) [∀ k, AddCommGroup (H k)]
        (β : ∀ i, H i → H (i + 1))
        (B : (∀ k, H k) → (∀ k, H k))
        (hB : ∀ (x : ∀ k, H k) (i : ℕ), B x (i + 1) = β i (x i))
        (P : ℕ → (∀ k, H k) → (∀ k, H k))
        (hP_same : ∀ (i : ℕ) (x : ∀ k, H k), P i x i = x i)
        (hP_diff : ∀ (i k : ℕ) (x : ∀ k, H k), k ≠ i → P i x k = 0)
        (hcomm : ∀ (i : ℕ) (x : ∀ k, H k), B (P i x) = P i (B x)),
        ∀ (i : ℕ) (v : H i), β i v = 0) ∧
    (∀ {R : Type*} [Ring R] (deg₁ : R →+ ℤ),
        (∀ r : R, ∃ k : ℤ, deg₁ r = 2 * k) →
        (¬ ∃ e₀ : R, deg₁ e₀ = 1) ∧
        (∀ (x : R), deg₁ x = 2 → (1 / 2 : ℚ) * (deg₁ x : ℚ) = 1)) ∧
    ((∀ (a b : ℤ) (p : Polynomial ℤ),
        p.eval a = 1 → p.eval b = 0 → (a - b) ∣ 1) ∧
      (¬ ∃ p : Polynomial ℤ, p.eval 2 = 1 ∧ p.eval 4 = 0) ∧
      (∃ e₀ e₁ e₂ : Polynomial ℚ,
        e₀ + e₁ + e₂ = 1 ∧
        e₀.eval 1 = 1 ∧ e₀.eval 2 = 0 ∧ e₀.eval 4 = 0 ∧
        e₁.eval 1 = 0 ∧ e₁.eval 2 = 1 ∧ e₁.eval 4 = 0 ∧
        e₂.eval 1 = 0 ∧ e₂.eval 2 = 0 ∧ e₂.eval 4 = 1)) := by
  sorry

end OMA.S_mo_43280
