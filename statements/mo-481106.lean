import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

namespace OMA.S_mo_481106

/-- A non-archimedean additive valuation on a field `K` (of arbitrary characteristic),
recorded on nonzero elements by `val : K → ℤ`. -/
structure NonArchVal (K : Type) [Field K] where
  val : K → ℤ
  val_mul : ∀ x y : K, x ≠ 0 → y ≠ 0 → val (x * y) = val x + val y
  val_add : ∀ x y : K, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → min (val x) (val y) ≤ val (x + y)

/-- Coefficients of the split polynomial `∏_{t < d} (1 - α t * X)` defined recursively. -/
def polyCoeff {K : Type} [CommRing K] : ∀ {d : ℕ}, (Fin d → K) → ℕ → K
  | 0, _, j => if j = 0 then 1 else 0
  | d + 1, α, j =>
      if j = 0 then 1
      else polyCoeff (Fin.init α) j - α (Fin.last d) * polyCoeff (Fin.init α) (j - 1)

/-- Evaluation of a polynomial `∑_{j ≤ d} a j * x^j` at `x : K`. -/
def polyEval {K : Type} [CommRing K] (a : ℕ → K) (d : ℕ) (x : K) : K :=
  ∑ j : Fin (d + 1), a j.1 * x ^ j.1

/--
MathOverflow 481106 (Zeros of power series and Newton polygon in non-archimedean
complete algebraically closed fields of arbitrary characteristic, including `char K = p > 0`):

The Newton polygon theorem does NOT require derivatives or characteristic `0`:
1. Ultrametric root-slope principle (arbitrary characteristic): for any polynomial
   `f(X) = 1 + a₁ X + ... + a_d X^d` over any non-archimedean valued field `(K, V)`,
   every root `r` of `f` is nonzero and the minimum of `V.val (a_j) + j * V.val r`
   is attained at two distinct indices `j₁ ≠ j₂` (so `-V.val r` is a Newton polygon slope).
2. Exact Newton polygon theorem for split polynomials `f(X) = ∏_{t < d} (1 - α_t X)`
   (arbitrary characteristic, including inseparable roots where `f' = 0`):
   - `polyEval (polyCoeff α) d x = ∏ t, (1 - α t * x)` and `polyCoeff α 0 = 1`;
   - lower Newton bound `V.val (a_j) ≥ ∑_{t < j} V.val (α_t)` for all `j ≤ d`;
   - exact vertex equality `V.val (a_j) = ∑_{t < j} V.val (α_t)` at every break point
     (`j = 0`, `j = d`, or `V.val (α_{j-1}) < V.val (α_j)`);
   - for every slope `μ : ℤ`, the horizontal length `j₂ - j₁` of the slope-`μ` segment
     of the lower convex hull equals the exact number of reciprocal roots with valuation `μ`,
     with exact segment slope `μ` and supporting-line inequality for all Newton points.
3. Closed-ball Weierstrass unit nonvanishing & characteristic-`p` inseparable witness:
   - any unit series `u(X) = 1 + ∑_{j ≥ 1} u_j X^j` with `V.val (u_j) > j * m` has
     every truncation nonvanishing with valuation `0` on the closed ball `V.val x ≥ -m`;
   - in characteristic `p ≥ 2` (`(p : K) * x = 0`), the inseparable polynomial `(1 - α X)^p`
     still satisfies `polyCoeff 0 = 1`, `polyCoeff p ≠ 0`, and `V.val (polyCoeff p) = p * V.val α`.
-/
theorem main :
    -- Part 1: Ultrametric root-slope principle (arbitrary characteristic)
    (∀ {K : Type} [Field K] (V : NonArchVal K) (a : ℕ → K) (d : ℕ) (r : K),
      a 0 = 1 → polyEval a d r = 0 →
      r ≠ 0 ∧
      ∃ j₁ j₂ : Fin (d + 1), j₁ ≠ j₂ ∧ a j₁.1 ≠ 0 ∧ a j₂.1 ≠ 0 ∧
        V.val (a j₁.1) + (j₁.1 : ℤ) * V.val r = V.val (a j₂.1) + (j₂.1 : ℤ) * V.val r ∧
        (∀ j : Fin (d + 1), a j.1 ≠ 0 →
          V.val (a j₁.1) + (j₁.1 : ℤ) * V.val r ≤ V.val (a j.1) + (j.1 : ℤ) * V.val r)) ∧
    -- Part 2: Complete Newton polygon theorem for split polynomials (arbitrary characteristic)
    (∀ {K : Type} [Field K] (V : NonArchVal K) {d : ℕ} (α : Fin d → K),
      (∀ t : Fin d, α t ≠ 0) →
      (∀ t₁ t₂ : Fin d, t₁ ≤ t₂ → V.val (α t₁) ≤ V.val (α t₂)) →
      (∀ x : K, polyEval (polyCoeff α) d x = ∏ t : Fin d, (1 - α t * x)) ∧
      polyCoeff α 0 = 1 ∧
      (∀ j : ℕ, j ≤ d → polyCoeff α j ≠ 0 →
        (∑ t : Fin d, if t.1 < j then V.val (α t) else 0) ≤ V.val (polyCoeff α j)) ∧
      (∀ j : ℕ, j ≤ d →
        (j = 0 ∨ j = d ∨
          ∃ (h1 : j - 1 < d) (h2 : j < d), V.val (α ⟨j - 1, h1⟩) < V.val (α ⟨j, h2⟩)) →
        polyCoeff α j ≠ 0 ∧
        V.val (polyCoeff α j) = ∑ t : Fin d, if t.1 < j then V.val (α t) else 0) ∧
      (∀ μ : ℤ,
        let j₁ : ℕ := (Finset.univ.filter (fun t : Fin d => V.val (α t) < μ)).card
        let j₂ : ℕ := (Finset.univ.filter (fun t : Fin d => V.val (α t) ≤ μ)).card
        j₁ ≤ j₂ ∧ j₂ ≤ d ∧
        j₂ - j₁ = (Finset.univ.filter (fun t : Fin d => V.val (α t) = μ)).card ∧
        polyCoeff α j₁ ≠ 0 ∧ polyCoeff α j₂ ≠ 0 ∧
        V.val (polyCoeff α j₂) - V.val (polyCoeff α j₁) = ((j₂ - j₁ : ℕ) : ℤ) * μ ∧
        (∀ j : ℕ, j ≤ d → polyCoeff α j ≠ 0 →
          V.val (polyCoeff α j₁) + ((j : ℤ) - (j₁ : ℤ)) * μ ≤ V.val (polyCoeff α j)))) ∧
    -- Part 3a: Weierstrass unit nonvanishing on closed ball V.val x ≥ -m
    (∀ {K : Type} [Field K] (V : NonArchVal K) (u : ℕ → K) (m : ℤ),
      u 0 = 1 →
      (∀ j : ℕ, 1 ≤ j → u j ≠ 0 → (j : ℤ) * m < V.val (u j)) →
      ∀ (N : ℕ) (x : K), (x = 0 ∨ -m ≤ V.val x) →
        polyEval u N x ≠ 0 ∧ V.val (polyEval u N x) = 0) ∧
    -- Part 3b: Characteristic-p inseparable witness (1 - α X)^p
    (∀ {K : Type} [Field K] (V : NonArchVal K) (p : ℕ) (α : K),
      2 ≤ p → (∀ x : K, (p : K) * x = 0) → α ≠ 0 →
      polyCoeff (fun _ : Fin p => α) 0 = 1 ∧
      polyCoeff (fun _ : Fin p => α) p ≠ 0 ∧
      V.val (polyCoeff (fun _ : Fin p => α) p) = (p : ℤ) * V.val α) := by
  sorry

end OMA.S_mo_481106
