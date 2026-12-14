import Mathlib

/-!
# Supremum of a martingale

Source: https://mathoverflow.net/questions/229786
Credit: @jaredwilder

READING CHOICES:
- The window has the exact inclusive indices n-10 through n, with natural subtraction.
- The process is an arbitrary real-valued martingale.
- The question asks for information about the distribution of its window maximum.
- This statement gives a general one-sided maximal tail estimate from optional stopping.
- We use the positive part of the process to avoid assuming the martingale is nonnegative.
- A bound in terms of the global running maximum is supplied; the source already
  mentions Doob's inequality, so this is an exploratory formal candidate rather
  than a claim of a novel or stronger martingale concentration theorem.
-/
namespace OMA.S_mo_229786

open MeasureTheory
open scoped NNReal ENNReal MeasureTheory

universe u

noncomputable def windowMax {Ω : Type u} (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (Finset.Icc (n - 10) n).sup'
    (Finset.nonempty_Icc.mpr (Nat.sub_le n 10)) (fun k => f k ω)

theorem main :
    ∀ {Ω : Type u} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
      [IsFiniteMeasure μ] (𝓕 : Filtration ℕ m0) (f : ℕ → Ω → ℝ),
      Martingale f 𝓕 μ →
      ∀ (n : ℕ) (ε : ℝ≥0),
        (ε : ENNReal) * μ {ω | (ε : ℝ) ≤ windowMax f n ω} ≤
          ENNReal.ofReal
            (∫ ω in {ω | (ε : ℝ) ≤
              (Finset.range (n + 1)).sup'
                Finset.nonempty_range_add_one
                (fun k => (f ⊔ (0 : ℕ → Ω → ℝ)) k ω)},
              (f ⊔ (0 : ℕ → Ω → ℝ)) n ω ∂μ) := by
  sorry

end OMA.S_mo_229786
