import Mathlib

/-!
# Volume-order paths in supercritical bond percolation

Source: https://mathoverflow.net/questions/189431

The positive answer is stated as a lower bound of order n^d with
probability tending to one. The upper bound is the number of vertices
in the box. Each edge is indexed by its starting vertex in the positive
coordinate direction and by that coordinate.
-/

namespace OMA.S_mo_189431

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

abbrev Vertex (d : ℕ) := Fin d → ℤ
abbrev Configuration (d : ℕ) := (Vertex d × Fin d) → Bool

noncomputable def law (d : ℕ) (p : Set.Icc (0 : ℝ) 1) : Measure (Configuration d) :=
  Measure.infinitePi (fun _ : Vertex d × Fin d => bernoulliMeasure true false p)

def OpenAdjacent {d : ℕ} (ω : Configuration d) (x y : Vertex d) : Prop :=
  ∃ i, (ω (x, i) = true ∧ y = x + Pi.single i 1) ∨
    (ω (y, i) = true ∧ x = y + Pi.single i 1)

def Supercritical (d : ℕ) (p : Set.Icc (0 : ℝ) 1) : Prop :=
  ∃ q : Set.Icc (0 : ℝ) 1, q.val < p.val ∧
    0 < law d q {ω | {x | Relation.ReflTransGen (OpenAdjacent ω) 0 x}.Infinite}

def HasLongPath {d : ℕ} (ω : Configuration d) (n : ℕ) (a : ℝ) : Prop :=
  ∃ (length : ℕ) (v : Fin (length + 1) → Vertex d),
    a * (n : ℝ) ^ d ≤ (length : ℝ) ∧ Function.Injective v ∧
    (∀ j i, 0 ≤ v j i ∧ v j i ≤ (n : ℤ)) ∧
    ∀ j : Fin length, OpenAdjacent ω (v j.castSucc) (v j.succ)

theorem main :
    ∀ d : ℕ, 3 ≤ d → ∀ p : Set.Icc (0 : ℝ) 1, Supercritical d p →
      ∃ a : ℝ, 0 < a ∧
        Tendsto (fun n : ℕ => law d p {ω | HasLongPath ω n a}) atTop (𝓝 1) := by
  sorry

end OMA.S_mo_189431
