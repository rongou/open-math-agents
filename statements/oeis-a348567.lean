import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fin.Rev

/-!
# A348567: fully symmetric recurrent sandpiles of the n × n grid

Source: https://oeis.org/A348567
Credit: @ahmedeidmansy

Grains of sand sit on the cells of an `n × n` grid. A cell holding four or more grains topples:
it sends one grain to each of its grid neighbours, and grains pushed off the edge of the grid are
lost. A stable configuration (every cell holds at most three grains) is recurrent when it can be
reached from every configuration by adding grains and toppling until stable; the recurrent
configurations are exactly the ones that keep reappearing when grains are dropped at random again
and again. `a(n)` (OEIS A348567) counts the recurrent configurations that look the same under all
eight symmetries of the square.

The entry records the conjecture of Andrei Zabolotskii (Nov 23, 2025):

  `a(n) = ∏_{h=1}^{⌈n/2⌉} ∏_{k=h}^{⌈n/2⌉} (4 - 2·cos((2h-1)π/(n+1)) - 2·cos((2k-1)π/(n+1)))`,

a product over the odd frequencies `2h-1` and `2k-1`. A proof of the conjecture, via the
determinant of a folded grid Laplacian (Florescu, Morar, Perkinson, Salter and Xu, 2015), was
announced by James Guillochon in November 2026 at https://guillochon.github.io/symmetric-sandpiles/ .

## Formalization

* `Config n` is a function from the cells `Fin n × Fin n` of the grid to `ℕ`. The sink is
  implicit: a toppling cell always sends out four grains, one per side, and grains addressed to a
  side with no neighbouring cell are lost.
* `Reach` is the reflexive-transitive closure of legal toppling steps, so `Reach s t` with
  `Stable t` says that `s` stabilizes to `t`.
* `Recurrent s` says that `s` is stable and reachable from every configuration after adding
  grains.
* `FullySymmetric s` says that `s` is fixed by a quarter turn and by the diagonal reflection of
  the square; these two maps generate its full symmetry group (eight elements).
* `theorem main` is the conjectured product formula for every `n`, stated as an equality of real
  numbers between `a n` and the product of the eigenvalue factors.
-/

namespace OMA.S_oeis_a348567

/-- The cells of the `n × n` grid. -/
abbrev Cell (n : ℕ) := Fin n × Fin n

/-- A sandpile configuration: `s c` is the number of grains on cell `c`. Grains pushed off the
edge of the grid are lost, so the outside of the grid plays the role of the sink. -/
abbrev Config (n : ℕ) := Cell n → ℕ

/-- Two cells are adjacent when they share a side of the grid. -/
abbrev Adjacent {n : ℕ} (c d : Cell n) : Prop :=
  (c.1 = d.1 ∧ (c.2.val + 1 = d.2.val ∨ d.2.val + 1 = c.2.val)) ∨
    (c.2 = d.2 ∧ (c.1.val + 1 = d.1.val ∨ d.1.val + 1 = c.1.val))

/-- One toppling of the cell `c`: `c` loses four grains and each grid neighbour gains one; grains
addressed to a missing neighbour (off the edge of the grid) are lost. -/
def topple {n : ℕ} (c : Cell n) (s : Config n) : Config n :=
  fun d => s d - (if d = c then 4 else 0) + (if Adjacent c d then 1 else 0)

/-- A single legal toppling step: some cell with at least four grains topples. -/
def ToppleStep {n : ℕ} (s t : Config n) : Prop :=
  ∃ c : Cell n, 4 ≤ s c ∧ t = topple c s

/-- `Reach s t`: `t` is obtained from `s` by a finite sequence of legal toppling steps. -/
def Reach {n : ℕ} (s t : Config n) : Prop :=
  Relation.ReflTransGen ToppleStep s t

/-- A configuration is stable when no cell can topple. -/
def Stable {n : ℕ} (s : Config n) : Prop := ∀ c, s c < 4

/-- A stable configuration is recurrent when from every configuration one can add grains and
topple until reaching it. -/
def Recurrent {n : ℕ} (s : Config n) : Prop :=
  Stable s ∧ ∀ d : Config n, ∃ e : Config n, Reach (fun c => d c + e c) s

/-- Rotation of a cell by a quarter turn of the square: `(i, j) ↦ (j, n - 1 - i)`. -/
def quarterTurn {n : ℕ} (c : Cell n) : Cell n := (c.2, c.1.rev)

/-- Reflection of a cell across the main diagonal: `(i, j) ↦ (j, i)`. -/
def reflect {n : ℕ} (c : Cell n) : Cell n := (c.2, c.1)

/-- A configuration is fully symmetric when it looks the same under all eight symmetries of the
square; the quarter turn and the diagonal reflection generate that symmetry group. -/
def FullySymmetric {n : ℕ} (s : Config n) : Prop :=
  (∀ c, s (quarterTurn c) = s c) ∧ ∀ c, s (reflect c) = s c

/-- `a n`: the number of fully symmetric recurrent sandpiles of the `n × n` grid
(OEIS A348567). -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {s : Config n | Recurrent s ∧ FullySymmetric s}

/-- Zabolotskii's conjectured product formula for OEIS A348567. -/
theorem main :
    ∀ n : ℕ, (a n : ℝ) =
      ∏ h ∈ Finset.Icc 1 ((n + 1) / 2), ∏ k ∈ Finset.Icc h ((n + 1) / 2),
        (4 - 2 * Real.cos ((2 * (h : ℝ) - 1) * Real.pi / ((n : ℝ) + 1)) -
          2 * Real.cos ((2 * (k : ℝ) - 1) * Real.pi / ((n : ℝ) + 1))) := by
  sorry

end OMA.S_oeis_a348567
