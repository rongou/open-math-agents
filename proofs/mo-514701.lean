import OMAStatements.S_mo_514701

open MeasureTheory Set Filter
open scoped ENNReal Topology


open OMA.S_mo_514701

theorem OMA.solution : type_of% @OMA.S_mo_514701.main := by
  rintro ⟨μ, c, h⟩
  letI : IsProbabilityMeasure μ := c
  let A : ℕ → Set UnitCube := fun i => {x | (1 / 2 : ℝ) ≤ x.val i}
  let T := fun n => ⋃ i : ℕ, ⋃ (_ : n ≤ i), A i
  have a (i : ℕ) : MeasurableSet (A i) :=
    measurableSet_le measurable_const ((measurable_pi_apply i).comp measurable_subtype_coe)
  have b (n : ℕ) : MeasurableSet (T n) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => a i
  have d : Antitone T := by
    intro a b hab x hx
    obtain ⟨i, hx⟩ := mem_iUnion.mp hx
    obtain ⟨hbi, hxi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hab.trans hbi, hxi⟩⟩
  have e : (⋂ n, T n) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have g := x.property.1.tendsto_atTop_zero.eventually_lt_const (show (0 : ℝ) < (1 / 2) ^ 2 by norm_num)
    obtain ⟨n, p⟩ := eventually_atTop.1 g
    obtain ⟨i, hi⟩ := mem_iUnion.mp (mem_iInter.mp hx n)
    obtain ⟨j, k⟩ := mem_iUnion.mp hi
    change (1 / 2 : ℝ) ≤ x.val i at k
    exact (not_lt_of_ge (pow_le_pow_left₀ (by norm_num) k 2)) (p i j)
  have l := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (b n).nullMeasurableSet) d ⟨0, measure_ne_top μ _⟩
  rw [e, measure_empty] at l
  have m (n : ℕ) : 1 / 2 ≤ μ (T n) := by
    rw [← h n]
    exact measure_mono fun _ hx => mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨le_rfl, hx⟩⟩
  have o : (1 / 2 : ℝ≥0∞) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds l (Eventually.of_forall m)
  norm_num at o
