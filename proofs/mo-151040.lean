import OMAStatements.S_mo_151040
import Mathlib

namespace OMA.P151040

lemma expand (s : Finset ℕ) (w y z : ℕ → ℝ) (ca cb : ℝ) :
    ∑ i ∈ s, w i * ((y i - ca) * (z i - cb)) =
      (∑ i ∈ s, w i * (y i * z i)) - cb * ∑ i ∈ s, w i * y i - ca * ∑ i ∈ s, w i * z i +
        ca * cb * ∑ i ∈ s, w i := by
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end OMA.P151040

open OMA.S_mo_151040 in
theorem OMA.solution : type_of% @OMA.S_mo_151040.main := by
  intro N α x m C hα0 hα1 hC
  have key : ∀ t : ℕ,
      ((1 - α) ^ t + ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i) = 1) ∧
      (∀ a, (state α x m C t).1 a =
        (1 - α) ^ t * m a + ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i) * x i a) ∧
      (∀ a b, (state α x m C t).2 a b =
        (1 - α) ^ t * (C a b + (m a - (state α x m C t).1 a) * (m b - (state α x m C t).1 b)) +
        ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i) *
          ((x i a - (state α x m C t).1 a) * (x i b - (state α x m C t).1 b))) := by
    intro t
    induction t with
    | zero => simp [state]
    | succ t ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have hμ' : ∀ a, (state α x m C (t + 1)).1 a =
          (state α x m C t).1 a + α * (x (t + 1) a - (state α x m C t).1 a) := by
        intro a
        simp [state, step]
      have hS' : ∀ a b, (state α x m C (t + 1)).2 a b =
          (1 - α) * ((state α x m C t).2 a b + α * ((x (t + 1) a - (state α x m C t).1 a) *
            (x (t + 1) b - (state α x m C t).1 b))) := by
        intro a b
        simp [state, step, Matrix.vecMulVec_apply]
        ring
      have hw : ∀ i ∈ Finset.Icc 1 t,
          α * (1 - α) ^ (t + 1 - i) = (1 - α) * (α * (1 - α) ^ (t - i)) := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        rw [show t + 1 - i = (t - i) + 1 by omega, pow_succ]
        ring
      have hsplit : ∀ g : ℕ → ℝ, ∑ i ∈ Finset.Icc 1 (t + 1), α * (1 - α) ^ (t + 1 - i) * g i =
          (1 - α) * ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i) * g i + α * g (t + 1) := by
        intro g
        rw [Finset.sum_Icc_succ_top (by omega), Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun i hi => ?_
          rw [hw i hi]
          ring
        · simp
      refine ⟨?_, ?_, ?_⟩
      · have := hsplit (fun _ => 1)
        simp only [mul_one] at this
        rw [this, pow_succ]
        linear_combination (1 - α) * h1
      · intro a
        rw [hμ', hsplit (fun i => x i a), h2 a, pow_succ]
        ring
      · intro a b
        rw [hS', hsplit (fun i => (x i a - (state α x m C (t + 1)).1 a) *
          (x i b - (state α x m C (t + 1)).1 b)), h3 a b, hμ' a, hμ' b]
        simp only [OMA.P151040.expand]
        have hW : ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i) = 1 - (1 - α) ^ t := by
          linarith
        have hQa : ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i) * x i a =
            (state α x m C t).1 a - (1 - α) ^ t * m a := by linarith [h2 a]
        have hQb : ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i) * x i b =
            (state α x m C t).1 b - (1 - α) ^ t * m b := by linarith [h2 b]
        rw [hW, hQa, hQb, pow_succ]
        ring
  have hpsd : ∀ t, (state α x m C t).2.PosSemidef := by
    intro t
    induction t with
    | zero => exact hC
    | succ t ih =>
      have hv : (Matrix.vecMulVec (x (t + 1) - (state α x m C t).1)
          (x (t + 1) - (state α x m C t).1)).PosSemidef := by
        simpa using Matrix.posSemidef_vecMulVec_self_star (x (t + 1) - (state α x m C t).1)
      exact (ih.add (hv.smul hα0.le)).smul (by linarith)
  intro t μ S
  obtain ⟨h1, h2, h3⟩ := key t
  refine ⟨h1, ?_, ?_, hpsd t⟩
  · funext a
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    exact h2 a
  · ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, Pi.sub_apply]
    exact h3 a b
