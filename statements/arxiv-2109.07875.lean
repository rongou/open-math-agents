import Mathlib

namespace OMA.S_arxiv_2109_07875

open Filter
open scoped Topology

private abbrev GridVertex (m n : ℕ) := Fin (m + 1) × Fin n

private def rectangle (m n : ℕ) : SimpleGraph (GridVertex m n) :=
  (SimpleGraph.pathGraph (m + 1)).boxProd (SimpleGraph.pathGraph n)

private def cylinder (m n : ℕ) : SimpleGraph (GridVertex m n) :=
  (SimpleGraph.pathGraph (m + 1)).boxProd (SimpleGraph.cycleGraph n)

/-- Count undirected edge sets, so the starting vertex and direction of a walk
do not affect the count. -/
private noncomputable def cycleCount {m n : ℕ} (G : SimpleGraph (GridVertex m n))
    (condition : ∀ x, G.Walk x x → Prop) : ℕ :=
  {E : Set (Sym2 (GridVertex m n)) |
    ∃ (x : GridVertex m n) (w : G.Walk x x),
      w.IsHamiltonianCycle ∧ condition x w ∧ w.edgeSet = E}.ncard

/-- A circuit on the cylinder is contractible exactly when the signed number of
crossings of the seam between columns n - 1 and 0 is zero, for n ≥ 3. -/
private def winding {m n : ℕ} {x : GridVertex m n}
    (w : (cylinder m n).Walk x x) : ℤ :=
  (w.darts.map fun d =>
    if d.fst.1 = d.snd.1 then
      if d.fst.2.val + 1 = n ∧ d.snd.2.val = 0 then 1
      else if d.fst.2.val = 0 ∧ d.snd.2.val + 1 = n then -1 else 0
    else 0).sum

private noncomputable def total (m n : ℕ) : ℕ :=
  cycleCount (cylinder m n) (fun _ _ => True)

private noncomputable def contractible (m n : ℕ) : ℕ :=
  cycleCount (cylinder m n) (fun _ w => winding w = 0)

private noncomputable def noncontractible (m n : ℕ) : ℕ :=
  cycleCount (cylinder m n) (fun _ w => winding w ≠ 0)

private noncomputable def rectangular (m n : ℕ) : ℕ :=
  cycleCount (rectangle m n) (fun _ _ => True)

/-- The inverse radius of convergence, given by the Cauchy–Hadamard formula. -/
private noncomputable def growthRate (count : ℕ → ℕ) : ℝ :=
  limsup (fun n : ℕ => (count n : ℝ) ^ (1 / (n : ℝ))) atTop

private def hasAsymptotic (count : ℕ → ℕ) (model : ℕ → ℝ) : Prop :=
  Tendsto (fun n => (count n : ℝ) / model n) atTop (𝓝 1)

private noncomputable def consecutiveRatio (count : ℕ → ℕ) (step n : ℕ) : ℝ :=
  (count (step * (n + 1)) : ℝ) / count (step * n)

/-- Conjectures 1 and 2 from https://arxiv.org/abs/2109.07875.
For odd m, the total and contractible counts have the same asymptotic
a * n * theta^n, with theta from the contractible counts. For even m,
the total count is asymptotic to theta^n with theta from the
non-contractible counts. Also, the rectangular and contractible
counts have the same ratio limit, using only even widths when m is even. -/
theorem main :
    ∀ m : ℕ, 1 ≤ m →
      (if Odd m then
        let theta := growthRate (contractible m)
        0 < theta ∧ ∃ a : ℝ, 0 < a ∧
          hasAsymptotic (contractible m) (fun n => a * n * theta ^ n) ∧
          hasAsymptotic (total m) (fun n => a * n * theta ^ n)
      else
        let theta := growthRate (noncontractible m)
        0 < theta ∧ hasAsymptotic (total m) (fun n => theta ^ n)) ∧
      (let step := if Odd m then 1 else 2
       ∃ L : ℝ,
         Tendsto (consecutiveRatio (rectangular m) step) atTop (𝓝 L) ∧
         Tendsto (consecutiveRatio (contractible m) step) atTop (𝓝 L)) := by
  sorry

end OMA.S_arxiv_2109_07875
