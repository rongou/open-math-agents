import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Estimating the volume of a semialgebraic set from above
Source: https://mathoverflow.net/questions/106862
Credit: @yhay81

The question asks for an algorithm that, given a finite system of integer
polynomial inequalities defining a finite-volume semialgebraic set `S ⊆ ℝⁿ`,
generates rational numbers converging to `vol(S)` from above, noting that
unbounded sets are the main difficulty.

The answer initially proposed partitioning `[-k, k]ⁿ` into cubes of side `1/k`
and counting those intersecting `S` (divided by `kⁿ`) as an upper bound on
`vol(S)` at step `k`. As pointed out in the comments (and acknowledged in the
answer's update), this fails for unbounded finite-volume semialgebraic sets.

We state the claim that for every basic semialgebraic set `S ⊆ ℝ²` defined by
finitely many integer polynomial inequalities with finite Lebesgue measure
`volume S < ⊤`, the truncated `1/k`-grid cube cover inside `[-k, k]²` gives an
upper bound `≥ volume S` for every `k ≥ 1`. This claim is false (disproved in
`OMA.disproof` by the unbounded finite-volume semialgebraic set
`S = {(x, y) | x ≥ 2, y ≥ 0, x² y ≤ 1}`, which has `0 < volume S < ⊤` but
empty intersection with `[-1, 1]²`).
-/

namespace OMA.S_mo_106862

/-- Evaluate an integer polynomial in two variables `(x, y)` given as a list of
monomials `(coeff, degX, degY)`. -/
def evalPoly2 (p : List (ℤ × ℕ × ℕ)) (z : ℝ × ℝ) : ℝ :=
  (p.map (fun t => (t.1 : ℝ) * z.1 ^ t.2.1 * z.2 ^ t.2.2)).sum

/-- Basic semialgebraic set in `ℝ²` defined by `p(x, y) ≥ 0` for all `p ∈ P`. -/
def semialgSet (P : List (List (ℤ × ℕ × ℕ))) : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | ∀ p ∈ P, 0 ≤ evalPoly2 p z}

/-- The closed `1/k`-grid cube at integer coordinates `(i, j)` in `ℝ²`. -/
def gridCube (k : ℕ) (i j : ℤ) : Set (ℝ × ℝ) :=
  Set.Icc ((i : ℝ) / (k : ℝ)) (((i + 1 : ℤ) : ℝ) / (k : ℝ)) ×ˢ
  Set.Icc ((j : ℝ) / (k : ℝ)) (((j + 1 : ℤ) : ℝ) / (k : ℝ))

/-- The truncated `1/k`-grid cover of `S` inside `[-k, k]²`: union of all
`1/k`-cubes indexed by `(i, j) ∈ [-k², k² - 1]²` that intersect `S`. -/
def truncatedGridCover (S : Set (ℝ × ℝ)) (k : ℕ) : Set (ℝ × ℝ) :=
  ⋃ (i ∈ Finset.Ico (-(k : ℤ) ^ 2) ((k : ℤ) ^ 2))
    (j ∈ Finset.Ico (-(k : ℤ) ^ 2) ((k : ℤ) ^ 2))
    (_ : (S ∩ gridCube k i j).Nonempty),
    gridCube k i j

theorem main :
    ∀ (P : List (List (ℤ × ℕ × ℕ))),
      MeasureTheory.volume (semialgSet P) < ⊤ →
      ∀ k : ℕ, 1 ≤ k →
        MeasureTheory.volume (semialgSet P) ≤
          MeasureTheory.volume (truncatedGridCover (semialgSet P) k) := by
  sorry

end OMA.S_mo_106862
