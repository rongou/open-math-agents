import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Existence of a minimal zero-entropy measure-theoretically strong mixing Z-subshift

Source: https://mathoverflow.net/questions/422596

Credit: @yhay81

The question asks for a construction of a `ℤ`-subshift `X ⊆ A^ℤ` (here over the binary
alphabet `Fin 2`) which is:
1. minimal (every nonempty closed forward-invariant subset equals `X`),
2. of zero topological entropy (`lim_{n → ∞} log(p_X(n)) / n = 0`, where `p_X(n)` is
   the number of length-`n` words occurring in `X`), and
3. measure-theoretically strong mixing with respect to some shift-invariant Borel
   probability measure `μ` supported on `X`.

As noted in the comment, the trivial one-point subshift `X = {fun _ => 0}` with the
Dirac probability measure `δ_{x₀}` satisfies all three conditions (word complexity
`p_X(n) = 1`, topological entropy `0`, and `μ(A ∩ T^{-n} B) = μ(A) μ(B)` for all `n`).
-/

namespace OMA.S_mo_422596

open Filter MeasureTheory

/-- The left shift on bi-infinite binary sequences `ℤ → Fin 2`. -/
def shift (x : ℤ → Fin 2) : ℤ → Fin 2 :=
  fun k => x (k + 1)

/-- The set of length-`n` words occurring in a subset `X ⊆ (ℤ → Fin 2)`. -/
def words (X : Set (ℤ → Fin 2)) (n : ℕ) : Set (Fin n → Fin 2) :=
  {w | ∃ x ∈ X, ∀ i : Fin n, x (i : ℤ) = w i}

/-- The word complexity `p_X(n)` (number of length-`n` words in `X`). -/
noncomputable def wordComplexity (X : Set (ℤ → Fin 2)) (n : ℕ) : ℕ :=
  (Set.toFinite (words X n)).toFinset.card

theorem main :
    letI : TopologicalSpace (Fin 2) := ⊥
    letI : MeasurableSpace (ℤ → Fin 2) := borel (ℤ → Fin 2)
    ∃ X : Set (ℤ → Fin 2),
      (X.Nonempty ∧ IsClosed X ∧ shift '' X = X) ∧
      (∀ Y : Set (ℤ → Fin 2), Y ⊆ X → Y.Nonempty → IsClosed Y → shift '' Y ⊆ Y → Y = X) ∧
      Tendsto (fun n : ℕ => Real.log (wordComplexity X n : ℝ) / (n : ℝ)) atTop (nhds 0) ∧
      ∃ μ : Measure (ℤ → Fin 2),
        IsProbabilityMeasure μ ∧
        μ Xᶜ = 0 ∧
        MeasurePreserving shift μ μ ∧
        ∀ A B : Set (ℤ → Fin 2), MeasurableSet A → MeasurableSet B →
          Tendsto (fun n : ℕ => μ (A ∩ (shift^[n] ⁻¹' B))) atTop (nhds (μ A * μ B)) := by
  sorry

end OMA.S_mo_422596
