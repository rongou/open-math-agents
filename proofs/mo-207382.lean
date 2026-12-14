import OMAStatements.S_mo_207382
import Mathlib
open OMA.S_mo_207382 MeasureTheory Finset
open scoped ENNReal
theorem nn {p q} (B : Mat p q) : 0 ≤ frobSq B := by unfold frobSq; positivity
theorem point {p q} (A H : Mat p q) : frobSq H + frobSq H ≤ frobSq (A-H) + frobSq (A- -H) := by
  unfold frobSq
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  simp only [Matrix.sub_apply, Matrix.neg_apply]
  nlinarith [sq_nonneg (A i j)]
theorem OMA.solution : type_of% @OMA.S_mo_207382.main := by
  intro n p q _ _ _ X H _ μ _ ν _ h₁ h₂ T hT
  let f := fun y => ENNReal.ofReal (frobSq (T y - H))
  let g := fun y => ENNReal.ofReal (frobSq (T y - -H))
  have hf : Measurable f := by
    simp only [f, frobSq, Matrix.sub_apply]; fun_prop
  have hh := lintegral_mono (μ := ν) (f := fun _ => ENNReal.ofReal (frobSq H) + ENNReal.ofReal (frobSq H)) (g := fun y => f y + g y) (by
    intro y
    dsimp [f,g]
    rw [← ENNReal.ofReal_add (nn _) (nn _), ← ENNReal.ofReal_add (nn _) (nn _)]
    exact ENNReal.ofReal_le_ofReal (point (T y) H))
  rw [lintegral_const, add_mul, lintegral_add_left hf] at hh
  have ha : (∫⁻ y, f y ∂ν) ≤ risk X μ T H := lintegral_mono' h₁ le_rfl
  have hb : (∫⁻ y, g y ∂ν) ≤ risk X μ T (-H) := lintegral_mono' h₂ le_rfl
  by_contra bad
  rw [not_le] at bad
  exact (not_lt_of_ge hh) (ENNReal.add_lt_add (lt_of_le_of_lt (ha.trans (le_max_left _ _)) bad) (lt_of_le_of_lt (hb.trans (le_max_right _ _)) bad))

