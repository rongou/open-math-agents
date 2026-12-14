import OMAStatements.S_mo_394189
import Mathlib

open Matrix OMA.S_mo_394189 in
theorem OMA.solution : type_of% @OMA.S_mo_394189.main := by
  refine ⟨?_, ?_⟩
  · intro V _ _ E D p hp v
    constructor
    · rintro ⟨D', q, ⟨⟨hq0, hq1⟩, _⟩, c, hc, hqc⟩
      refine ⟨?_, ?_⟩
      · have : c * ∑ i : Retained v, p i.1 = 1 := by
          rw [Finset.mul_sum, ← hq1]
          exact Finset.sum_congr rfl fun i _ => (hqc i).symm
        by_contra hneg
        push_neg at hneg
        nlinarith
      · intro i
        by_contra hno
        push_neg at hno
        have hrow := sum_row_of_mem_rowStochastic D'.stochastic_weights i
        rw [Finset.sum_eq_zero (fun j _ => D'.supported i j (hno j))] at hrow
        exact zero_ne_one hrow
    · rintro ⟨hS, hE⟩
      choose g hg using hE
      set S := ∑ i : Retained v, p i.1 with hSdef
      have hp0 : ∀ w, 0 ≤ p w := hp.1.1
      let r' : Retained v → ℝ := fun i => p i.1 / S
      have hr'sum : ∑ i, r' i = 1 := by
        simp only [r']
        rw [← Finset.sum_div, div_self hS.ne']
      have hr'prob : Probability r' := ⟨fun i => div_nonneg (hp0 _) hS.le, hr'sum⟩
      let D' : PageRankData (reducedEdges E v) :=
        { restart := r'
          follow := fun _ => 0
          weights := Matrix.of fun i j => if j = g i then (1 : ℝ) else 0
          restart_probability := hr'prob
          follow_range := fun _ => ⟨le_rfl, zero_le_one⟩
          stochastic_weights := by
            rw [mem_rowStochastic_iff_sum]
            refine ⟨fun i j => by simp only [Matrix.of_apply]; split_ifs <;> norm_num, fun i => ?_⟩
            simp
          supported := by
            intro i j hij
            have : j ≠ g i := fun h => hij (h ▸ hg i)
            simp [this] }
      refine ⟨D', r', ⟨hr'prob, ?_⟩, 1 / S, by positivity, fun i => by simp [r']; ring⟩
      funext j
      simp only [vecMul, dotProduct, PageRankData.transition, D']
      simp only [zero_mul, sub_zero, one_mul, zero_add]
      rw [← Finset.sum_mul, hr'sum, one_mul]
  · let E : Fin 2 → Fin 2 → Prop := fun _ j => j = 0
    have hprob : Probability (fun _ : Fin 2 => (1 / 2 : ℝ)) := ⟨fun _ => by norm_num, by simp⟩
    let D : PageRankData E :=
      { restart := fun _ => 1 / 2
        follow := fun _ => 0
        weights := Matrix.of fun _ j => if j = 0 then (1 : ℝ) else 0
        restart_probability := hprob
        follow_range := fun _ => ⟨le_rfl, zero_le_one⟩
        stochastic_weights := by
          rw [mem_rowStochastic_iff_sum]
          refine ⟨fun i j => by simp only [Matrix.of_apply]; split_ifs <;> norm_num, fun i => ?_⟩
          simp
        supported := by
          intro i j hij
          simp only [E] at hij
          simp [hij] }
    refine ⟨E, D, fun _ => 1 / 2, 0, ⟨hprob, ?_⟩, ?_, ?_⟩
    · funext j
      simp only [vecMul, dotProduct, PageRankData.transition, D]
      simp
    · apply Finset.sum_pos (fun _ _ => by norm_num)
      exact ⟨⟨1, by decide⟩, Finset.mem_univ _⟩
    · rintro ⟨D', q, _, _⟩
      have hrow := Matrix.sum_row_of_mem_rowStochastic D'.stochastic_weights ⟨1, by decide⟩
      rw [Finset.sum_eq_zero] at hrow
      · exact zero_ne_one hrow
      · intro j _
        apply D'.supported
        have hj : j.1 ≠ 0 := j.2
        simp only [reducedEdges, E]
        tauto
