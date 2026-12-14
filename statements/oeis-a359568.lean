import Mathlib

/-!
# A359568: Maximum number of distinct folds after folding a square sheet of paper n times

Source: https://oeis.org/A359568 (S. Brunner, Jan 06 2023)
Author's replies to an editor (linked from the entry): https://oeis.org/A359568/a359568.txt
Credit: @sullibar

Conjecture (OEIS, Formula section): a(n) = 2*a(n-1) + 4 - n, for n > 2.
Known terms (offset 0, found by hand): 0, 1, 3, 7, 14, 27, 52.

## The rules of the source, paraphrased
* every fold is a straight line from one edge of the paper to another, through all layers of the
  stack at once;
* if an earlier fold is itself folded in half, it then counts as two folds;
* a single fold made through several layers at once counts as one fold only.

## How this file models them (the source is informal; these are the modelling choices)
* The sheet is the open unit square in the plane: its boundary is a raw edge, never a fold.
* A folded stack is recorded by `pos`, sending each point of the unfolded sheet to the place it
  occupies in the stack. Layer order is not recorded: it does not affect which points are creased.
* A fold is an oriented line `⟪v, x⟫ = c`. Folding through all layers reflects every point of the
  stack on the negative side across the line; the rest stays (`FoldLine.fold`). Folding the other
  side over instead gives a mirror image of the same stack; it is covered by reversing the line.
  Folding the whole stack along one straight line is always physically possible.
* Folds are sets of points of the unfolded sheet. One fold operation creates ONE new fold: every
  point of the sheet lying on the line in the stack, in all layers together, except points that
  already belong to an earlier fold (folding again along an existing crease creates nothing new).
* Every earlier fold is cut by the new line into its part on the positive side, its part on the
  negative side and its part on the line: an earlier fold folded in half becomes two folds.
  It becomes exactly two, even when the crease runs through several layers and is therefore cut
  at several places of the unfolded sheet (the cut is counted in the stack, not per layer).
* A fold counts when it has positive length (one-dimensional Hausdorff measure), so a line that
  only touches the paper, or misses it, adds nothing; such moves never increase the count.
* `a n` is the largest count over all sequences of `n` folds (each fold at most doubles the count
  and adds one, so the set of counts is bounded and its supremum is attained).

## The author's own test (from the replies to an editor)
The author confirms that every fold line is allowed and that one operation through several layers
is one fold. The test given there: view the stack as an X-ray showing only the folded edges and
count the different straight lines. This file counts folds by their history instead. The two
counts agree unless two different folds lie exactly on top of each other in the stack: this file
then counts two, a strict X-ray reading one. The OEIS Example misaligns such folds in order to
count them, so the source appears to count two as well. The count by history is never below the
X-ray count.

Check of the model against the source (an exact rational simulation, outside Lean): the folding
recipe of the OEIS Example section (half, half, a corner of the stack to its center, then folds
parallel to the corner fold) gives 0, 1, 3, 7, 14, 27, 52, 101, 198, 391 in this model: the listed
terms and the three next terms suggested in the OEIS comments. This check is a lower bound only:
it shows that `a n` is at least these values in this model, not that it equals them.
-/

namespace OMA.S_oeis_a359568

open MeasureTheory

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The sheet of paper: the open unit square. -/
def sheet : Set Plane := {x | ∀ i, 0 < x i ∧ x i < 1}

/-- An oriented straight line `{x | ⟪v, x⟫ = c}`, with `v ≠ 0`. -/
structure FoldLine where
  v : Plane
  c : ℝ
  v_ne : v ≠ 0

/-- Signed position of a point with respect to the line: positive side, negative side or on it. -/
noncomputable def FoldLine.side (L : FoldLine) (x : Plane) : ℝ := inner ℝ L.v x - L.c

/-- Folding the plane along `L`: the negative side is reflected across `L` onto the positive side. -/
noncomputable def FoldLine.fold (L : FoldLine) (x : Plane) : Plane :=
  if 0 ≤ L.side x then x else x - (2 * L.side x / ‖L.v‖ ^ 2) • L.v

/-- A folded state: where each point of the unfolded sheet lies in the stack, and the folds made so
far, each as a set of points of the unfolded sheet. -/
structure FoldState where
  pos : Plane → Plane
  folds : List (Set Plane)

/-- The flat, unfolded sheet. -/
def FoldState.init : FoldState := ⟨id, []⟩

/-- One more fold, along `L`, through all layers of the stack. -/
noncomputable def FoldState.step (σ : FoldState) (L : FoldLine) : FoldState where
  pos := L.fold ∘ σ.pos
  folds :=
    σ.folds.flatMap (fun P =>
      [P ∩ {p | 0 < L.side (σ.pos p)}, P ∩ {p | L.side (σ.pos p) < 0},
        P ∩ {p | L.side (σ.pos p) = 0}]) ++
    [{p | p ∈ sheet ∧ L.side (σ.pos p) = 0} \ ⋃ P ∈ σ.folds, P]

/-- The number of distinct folds: the folds of positive length. -/
noncomputable def FoldState.count (σ : FoldState) : ℕ :=
  σ.folds.countP fun P => decide (0 < μH[1] P)

/-- A359568(n): the maximum number of distinct folds after folding the sheet `n` times. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {m | ∃ Ls : List FoldLine, Ls.length = n ∧
    (Ls.foldl FoldState.step FoldState.init).count = m}

/-- The conjecture: a(n) = 2*a(n-1) + 4 - n for n > 2. -/
theorem main : ∀ n : ℕ, 2 < n → (a n : ℤ) = 2 * (a (n - 1) : ℤ) + 4 - (n : ℤ) := by
  sorry

end OMA.S_oeis_a359568
