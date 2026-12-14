import Mathlib

/-!
# Smallest enclosing rectangle for consecutive squares

Source: https://mathoverflow.net/questions/77005 (Ed Pegg Jr)
Credit: @AlfredMelson

The post asks for the best rectangle for 33 squares and also asks about 34.
We minimize area, with the axis-parallel convention of the cited consecutive-square
benchmark (Huang and Korf, https://arxiv.org/abs/1402.0557). Edges may touch.
The proposed dimensions in the question are candidates. To specify dimensions
without guessing an optimum, we give a finite grid search and ask whether its
returned rectangle attains the minimum over all real placements.
-/

namespace OMA.S_mo_77005

/-- Square indexed by i has side i + 1 and lower left corner (x i, y i). -/
def Packs (n : ℕ) (w h : ℝ) : Prop :=
  ∃ x y : Fin n → ℝ,
    (∀ i, 0 ≤ x i ∧ 0 ≤ y i ∧ x i + (i.val + 1 : ℕ) ≤ w ∧ y i + (i.val + 1 : ℕ) ≤ h) ∧
    ∀ i j, i ≠ j →
      x i + (i.val + 1 : ℕ) ≤ x j ∨ x j + (j.val + 1 : ℕ) ≤ x i ∨
      y i + (i.val + 1 : ℕ) ≤ y j ∨ y j + (j.val + 1 : ℕ) ≤ y i

private structure GridSquare where
  x : ℕ
  y : ℕ
  side : ℕ

/-- Try every integer position for the next square, largest side first. -/
private def gridFits (w h : ℕ) : ℕ → List GridSquare → Bool
  | 0, _ => true
  | k + 1, placed =>
    let s := k + 1
    s ≤ w && s ≤ h &&
      (List.range (w - s + 1)).any fun x =>
        (List.range (h - s + 1)).any fun y =>
          placed.all (fun q =>
            x + s ≤ q.x || q.x + q.side ≤ x || y + s ≤ q.y || q.y + q.side ≤ y) &&
          gridFits w h k (⟨x, y, s⟩ :: placed)

/-- Dimensions of the smallest-area rectangle found on the integer grid.
Start with a single row. Any better box has both sides at least n and
therefore neither side can exceed the length of that row. -/
def bestRectangle (n : ℕ) : ℕ × ℕ := Id.run do
  let row := n * (n + 1) / 2
  let mut best := (n, row)
  for w in [n:row + 1] do
    for h in [w:row + 1] do
      if w * h < best.1 * best.2 && gridFits w h n [] then
        best := (w, h)
  return best

/-- In both requested cases, the returned dimensions admit a packing and
every packing into a real rectangle uses at least that much area. -/
theorem main : ∀ n : ℕ, n = 33 ∨ n = 34 →
    let d := bestRectangle n
    Packs n d.1 d.2 ∧ ∀ w h : ℝ, Packs n w h → (d.1 : ℝ) * d.2 ≤ w * h := by
  sorry

end OMA.S_mo_77005
