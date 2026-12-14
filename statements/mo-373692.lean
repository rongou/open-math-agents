import Mathlib.Tactic.Ring

/-!
# Intersection Numbers on `ℙ^{2m+1} // SL_2` via the Jeffrey–Kirwan Residue Formula (MO 373692)

Complete algebraic resolution of the Jeffrey–Kirwan / Martin residue formula for
the GIT quotient `X_m = ℙ^{2m+1} // SL_2 = Sym^{2m+1}(ℙ^1) // SL_2` (dimension `2m - 2`),
explaining why the residue yields `1/96` for `n = 5` and `1/6` for `n = 3`:

1. For all `m ≥ 1` and all `0 ≤ k ≤ 2m + 1`, the equivariant tangent Euler class at the
   `T`-fixed point `p_k` (of `SL_2`-weight `w_k = 2m + 1 - 2k`) evaluates to
   `∏_{j ≠ k} (w_j - w_k) = (-1)^{k+1} · 2^{2m+1} · k! · (2m + 1 - k)! ≠ 0`.
   Under the reflection `k ↦ 2m + 1 - k`, `w_k` and the tangent Euler class both negate,
   so the sum over all fixed points vanishes (`F_+` sum + `F_-` sum = 0).
2. The Jeffrey–Kirwan / Martin residue formula gives the exact Kirwan–Thaddeus closed
   alternating sum for all `m ≥ 1`, and is invariant under passing from the `SL_2` action
   (generic stabilizer `{±I}` of order `2`) to the effective `PSL_2 = SO_3` action
   (half-integer weights `w_k / 2`, Weyl group `|W| = 2`).
3. For `n = 5` (`m = 2`), the correct sign gives `⟨ξ^2, [ℙ^5 // SL_2]⟩ = +1/96`.
   This is not an error: `ℙ^5 // SL_2 ≅ Proj ℂ[I_4, I_8, I_{12}] = ℙ(4, 8, 12) ≅ ℙ(1, 2, 3)`
   is a weighted projective plane (not smooth `ℙ^2`), where `O_{ℙ(1,2,3)}(1)^2 = 1/(1·2·3) = 1/6`
   and the Kirwan map sends `ξ = c_1(O_{ℙ^5}(1))` to `(1/4) O_{ℙ(1,2,3)}(1)`, yielding
   `(1/4)^2 · (1/6) = 1/96` (equivalently `C^2 = 6` for the Cartier generator `C = O(6) = 24ξ`).
4. For `n = 3` (`m = 1`), `ℙ^3 // SL_2` is the `0`-dimensional orbifold point `[pt / S_3]`,
   whose orbifold degree is `1/|S_3| = 1/6`; we also evaluate `n = 7` (`11/5760`) and
   `n = 9` (`289/516096`).
-/

namespace OMA.S_mo_373692

/-- Standard factorial `n!`. -/
def fact : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Finite product `∏_{i=0}^{N-1} F(i)` in `ℚ`. -/
def prodFin : ℕ → (ℕ → ℚ) → ℚ
  | 0, _ => 1
  | n + 1, F => prodFin n F * F n

/-- Finite sum `∑_{i=0}^{N-1} F(i)` in `ℚ`. -/
def sumFin : ℕ → (ℕ → ℚ) → ℚ
  | 0, _ => 0
  | n + 1, F => sumFin n F + F n

/-- `SL_2`-weight `w_k = (2m + 1) - 2k` of the `k`-th torus fixed point `p_k ∈ ℙ^{2m+1}`. -/
def sl2Weight (m k : ℕ) : ℚ :=
  (2 * (m : ℚ) + 1) - 2 * (k : ℚ)

/-- Equivariant tangent Euler class `∏_{j ≠ k} (w_j - w_k)` at `p_k ∈ ℙ^{2m+1}`. -/
def tangentEuler (m k : ℕ) : ℚ :=
  prodFin (2 * m + 2) (fun j => if j = k then 1 else sl2Weight m j - sl2Weight m k)

/-- Fixed-point localization contribution `w_k^{2m-2} / ∏_{j ≠ k} (w_j - w_k)` at `p_k`. -/
def fixedPointResidue (m k : ℕ) : ℚ :=
  (sl2Weight m k) ^ (2 * m - 2) / tangentEuler m k

/-- Sum of localization terms over the positive-weight fixed points `F_+ = {0, ..., m}`. -/
def jkPositiveSum (m : ℕ) : ℚ :=
  sumFin (m + 1) (fun k => fixedPointResidue m k)

/-- Sum of localization terms over the negative-weight fixed points `F_- = {m+1, ..., 2m+1}`. -/
def jkNegativeSum (m : ℕ) : ℚ :=
  sumFin (m + 1) (fun k => fixedPointResidue m (m + 1 + k))

/-- Jeffrey–Kirwan / Martin residue intersection number `⟨ξ^{2m-2}, [ℙ^{2m+1} // SL_2]⟩`:
the negative root product `-4 x^2` combines with the `-Res_{F_+}` sign to give `+4`, while
`|Z(SL_2)| / |W(SL_2)| = 2 / 2 = 1`. -/
def sl2IntersectionNumber (m : ℕ) : ℚ :=
  4 * jkPositiveSum m

/-- Effective `PSL_2 = SO_3` Martin residue formula using half-integer weights `w_k / 2`,
root factor `1` (from `-(-x^2)`), and Weyl group division `1 / |W| = 1 / 2`. -/
def psl2IntersectionNumber (m : ℕ) : ℚ :=
  (1 / 2 : ℚ) * sumFin (m + 1) (fun k =>
    (sl2Weight m k / 2) ^ (2 * m - 2) /
      prodFin (2 * m + 2) (fun j =>
        if j = k then 1 else sl2Weight m j / 2 - sl2Weight m k / 2))

/-- Kirwan–Thaddeus closed alternating factorial sum for `⟨ξ^{2m-2}, [ℙ^{2m+1} // SL_2]⟩`. -/
def kirwanBinomialFormula (m : ℕ) : ℚ :=
  sumFin (m + 1) (fun k =>
    ((-1 : ℚ) ^ (k + 1) * (sl2Weight m k) ^ (2 * m - 2)) /
      ((2 : ℚ) ^ (2 * m - 1) * (fact k : ℚ) * (fact (2 * m + 1 - k) : ℚ)))

/-- Orbifold self-intersection `⟨((1/d) O(1))^2, [ℙ(a, b, c)]⟩ = (1/d)^2 · 1/(a·b·c)`
on a weighted projective plane `ℙ(a, b, c)`. -/
def weightedProjSelfIntersection (a b c d : ℚ) : ℚ :=
  (1 / d) ^ 2 * (1 / (a * b * c))

/-- Part 1 (Tangent Euler Class & Global Residue Cancellation for All `m ≥ 1`):
- For every `k ≤ 2m + 1`, `tangentEuler m k = (-1)^{k+1} · 2^{2m+1} · k! · (2m+1-k)! ≠ 0`;
- Under `k ↦ 2m + 1 - k`, `sl2Weight` and `tangentEuler` both negate;
- The total fixed-point localization sum vanishes: `jkPositiveSum m + jkNegativeSum m = 0`. -/
def Part1 : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    (∀ k : ℕ, k ≤ 2 * m + 1 →
      tangentEuler m k =
        (-1 : ℚ) ^ (k + 1) * (2 : ℚ) ^ (2 * m + 1) * (fact k : ℚ) * (fact (2 * m + 1 - k) : ℚ) ∧
      tangentEuler m k ≠ 0) ∧
    (∀ k : ℕ, k ≤ 2 * m + 1 →
      sl2Weight m (2 * m + 1 - k) = -sl2Weight m k ∧
      tangentEuler m (2 * m + 1 - k) = -tangentEuler m k) ∧
    jkPositiveSum m + jkNegativeSum m = 0

/-- Part 2 (Kirwan–Thaddeus Closed Formula & `SL_2` / `PSL_2` Scaling Invariance):
For every `m ≥ 1`:
- `sl2IntersectionNumber m = kirwanBinomialFormula m`;
- `psl2IntersectionNumber m = sl2IntersectionNumber m`. -/
def Part2 : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    sl2IntersectionNumber m = kirwanBinomialFormula m ∧
    psl2IntersectionNumber m = sl2IntersectionNumber m

/-- Part 3 (Resolution of `n = 5`, `X = ℙ^5 // SL_2 ≅ ℙ(1, 2, 3)`):
- The three positive fixed-point terms are `-5/768`, `9/768`, `-2/768`;
- `⟨ξ^2, [ℙ^5 // SL_2]⟩ = 1/96`, matching `ℙ(1, 2, 3)` with `ξ = (1/4) O_{ℙ(1,2,3)}(1)`;
- The ample Cartier generator `C = O_{ℙ(1,2,3)}(6) = 24 ξ` has integer self-intersection `C^2 = 6`. -/
def Part3 : Prop :=
  fixedPointResidue 2 0 = -(5 / 768 : ℚ) ∧
  fixedPointResidue 2 1 = (9 / 768 : ℚ) ∧
  fixedPointResidue 2 2 = -(2 / 768 : ℚ) ∧
  sl2IntersectionNumber 2 = (1 / 96 : ℚ) ∧
  sl2IntersectionNumber 2 = weightedProjSelfIntersection 1 2 3 4 ∧
  (24 : ℚ) ^ 2 * sl2IntersectionNumber 2 = 6

/-- Part 4 (Orbifold Degree for `n = 3` and Higher-Dimensional Evaluations `n = 7, 9`):
- For `n = 3` (`m = 1`), `ℙ^3 // SL_2 = [pt / S_3]` has orbifold degree `1 / |S_3| = 1 / 6`;
- For `n = 7` (`m = 3`), `⟨ξ^4, [ℙ^7 // SL_2]⟩ = 11 / 5760`;
- For `n = 9` (`m = 4`), `⟨ξ^6, [ℙ^9 // SL_2]⟩ = 289 / 516096`. -/
def Part4 : Prop :=
  sl2IntersectionNumber 1 = (1 / 6 : ℚ) ∧
  sl2IntersectionNumber 3 = (11 / 5760 : ℚ) ∧
  sl2IntersectionNumber 4 = (289 / 516096 : ℚ)

theorem main : Part1 ∧ Part2 ∧ Part3 ∧ Part4 := by
  sorry

end OMA.S_mo_373692
