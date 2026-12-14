import Mathlib

/-!
# Probability of m crossings of 0 before time n of a Gaussian random walk

Source: https://mathoverflow.net/questions/352597
Credit: @marcusbuffett

The probability is a finite sum of Gaussian region probabilities.
Index the regions by the negative, zero and positive signs of the
partial sums. For each sign pattern, checking for m upward crossings
is a finite test on ordered time indices. The integration regions
are given by linear constraints on independent standard Gaussian
increments, so this gives an exact formula for every m and n.
-/

namespace OMA.S_mo_352597

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable def walkLaw (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

noncomputable def walkValue {n : ℕ} (x : Fin n → ℝ) (j : Fin (n + 1)) : ℝ :=
  ∑ i, if i.val < j.val then x i else 0

noncomputable def signAt (z : ℝ) : Fin 3 :=
  if z < 0 then 0 else if 0 < z then 2 else 1

def hasCrossings {n : ℕ} (m : ℕ) (s : Fin (n + 1) → Fin 3) : Prop :=
  ∃ a b : Fin m → Fin (n + 1),
    (∀ i, a i < b i ∧ s (a i) = 0 ∧ s (b i) = 2) ∧
      (∀ i j, i < j → b i < a j)

noncomputable def region {n : ℕ} (s : Fin (n + 1) → Fin 3) : Set (Fin n → ℝ) :=
  {x | ∀ j, signAt (walkValue x j) = s j}

noncomputable def noCrossings {n : ℕ} (m : ℕ) : Set (Fin n → ℝ) :=
  {x | ¬ ∃ a b : Fin m → Fin (n + 1),
    (∀ i, a i < b i ∧ walkValue x (a i) < 0 ∧ 0 < walkValue x (b i)) ∧
      (∀ i j, i < j → b i < a j)}

noncomputable def regionSum (n m : ℕ) : ℝ≥0∞ := by
  classical
  exact ∑ s ∈ Finset.univ.filter (fun s => ¬ hasCrossings m s), walkLaw n (region s)

theorem main :
  ∀ (n m : ℕ), walkLaw n (noCrossings m) = regionSum n m := by
  sorry

end OMA.S_mo_352597
