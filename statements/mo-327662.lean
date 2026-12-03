import Mathlib

/-!
# Uniqueness of tagged Riemann-sum limits in `Lᵖ`

Source: https://mathoverflow.net/questions/327662

Question 2 asks about a fixed sequence of interval partitions with mesh tending
 to zero. If each sequence of tagged Riemann sums has a limit in `Lᵖ`, then
`main` asserts that they all converge to a common `Lᵖ` class. A disproof would
exhibit a process and a sequence of partitions where the limits differ.

## Formalization notes

* The process is given by its time sections in real-valued `Lᵖ` on a probability
  space, with `1 ≤ p < ∞` as required by the finite order `p` norm. Only values
  in `[a,b]` enter the sums, and the time sections can be extended by zero outside it.
* A partition stores its increasing endpoints, beginning at `a` and ending at `b`.
  The mesh condition bounds all its interval lengths eventually by each positive
  `ε`. Tags lie in the closed intervals as written in the source.
* Convergence and coincidence use the norm topology and equality in `Lᵖ`, so
  equality identifies random variables that are equal almost surely.
-/

namespace OMA.S_mo_327662

open Filter MeasureTheory
open scoped ENNReal Topology

structure Partition (a b : ℝ) where
  intervals : ℕ
  endpoint : Fin (intervals + 1) → ℝ
  increasing : StrictMono endpoint
  first : endpoint 0 = a
  last : endpoint (Fin.last intervals) = b

def Partition.length {a b : ℝ} (P : Partition a b) (i : Fin P.intervals) : ℝ :=
  P.endpoint i.succ - P.endpoint i.castSucc

def Partition.Tags {a b : ℝ} (P : Partition a b) :=
  (i : Fin P.intervals) → Set.Icc (P.endpoint i.castSucc) (P.endpoint i.succ)

noncomputable def riemannSum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    {a b : ℝ} (X : ℝ → Lp ℝ p μ) (P : Partition a b) (tags : P.Tags) : Lp ℝ p μ :=
  ∑ i : Fin P.intervals, P.length i • X (tags i).val

theorem main : ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ≥0∞) [Fact (1 ≤ p)], p < ∞ → ∀ (a b : ℝ) (X : ℝ → Lp ℝ p μ)
      (P : ℕ → Partition a b),
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, (P n).length i < ε) →
      (∀ tags : (n : ℕ) → (P n).Tags, ∃ I : Lp ℝ p μ,
        Tendsto (fun n => riemannSum X (P n) (tags n)) atTop (𝓝 I)) →
      ∃ I : Lp ℝ p μ, ∀ tags : (n : ℕ) → (P n).Tags,
        Tendsto (fun n => riemannSum X (P n) (tags n)) atTop (𝓝 I) := by
  sorry

end OMA.S_mo_327662
