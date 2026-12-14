import OMAStatements.S_mo_352597

open OMA.S_mo_352597

namespace OMA.P_mo_352597

open MeasureTheory

noncomputable def sig {n : ℕ} (x : Fin n → ℝ) : Fin (n + 1) → Fin 3 :=
  fun j => signAt (walkValue x j)

lemma signAt_eq_zero (z : ℝ) : signAt z = 0 ↔ z < 0 := by
  unfold signAt
  split_ifs with h1 h2 <;> constructor <;> intro h <;>
    first | exact h1 | rfl | exact absurd h (by decide) | linarith

lemma signAt_eq_two (z : ℝ) : signAt z = 2 ↔ 0 < z := by
  unfold signAt
  split_ifs with h1 h2 <;> constructor <;> intro h <;>
    first | exact h2 | rfl | exact absurd h (by decide) | linarith

lemma measurable_signAt : Measurable signAt := by
  unfold signAt
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const)

lemma measurable_walkValue {n : ℕ} (j : Fin (n + 1)) :
    Measurable fun x : Fin n → ℝ => walkValue x j := by
  unfold walkValue
  refine Finset.measurable_sum _ fun i _ => ?_
  split_ifs
  · exact measurable_pi_apply i
  · exact measurable_const

lemma measurable_sig {n : ℕ} : Measurable (sig (n := n)) := by
  unfold sig
  exact measurable_pi_lambda _ fun j => measurable_signAt.comp (measurable_walkValue j)

end OMA.P_mo_352597

open OMA.P_mo_352597 in
theorem OMA.solution : type_of% @OMA.S_mo_352597.main := by
  classical
  intro n m
  have hreg : ∀ s : Fin (n + 1) → Fin 3, region s = sig ⁻¹' {s} := by
    intro s
    ext x
    simp [region, sig, funext_iff]
  have key : noCrossings (n := n) m =
      sig ⁻¹' ↑(Finset.univ.filter fun s : Fin (n + 1) → Fin 3 => ¬ hasCrossings m s) := by
    ext x
    simp [noCrossings, hasCrossings, sig, signAt_eq_zero, signAt_eq_two]
  unfold regionSum
  rw [key]
  simp only [hreg]
  rw [MeasureTheory.sum_measure_preimage_singleton]
  intro y _
  exact measurable_sig (measurableSet_singleton y)
