import OMAStatements.S_mo_90314
import Mathlib
open Set MeasureTheory
open OMA.S_mo_90314
theorem OMA.solution : type_of% @OMA.S_mo_90314.main := by
  classical
  intro a b c
  have hc : (0 : ℝ) < c+1 := by positivity
  have cells (h : PP a b c) : MeasurableSet (cell h) ∧
      cell h ⊆ Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) ∧
      volume (cell h) = ENNReal.ofReal ((1 / (c+1 : ℝ)) ^ (a*b)) := by
    refine ⟨?_, ?_, ?_⟩
    · exact MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ico)
    · intro x hx
      rw [cell, mem_univ_pi] at hx
      rw [mem_univ_pi]
      intro i
      constructor
      · exact le_trans (div_nonneg (by positivity) hc.le) (hx i).1
      · have hn : ((h.val i).val : ℝ) + 1 ≤ c+1 := by exact_mod_cast (h.val i).isLt
        exact le_trans (hx i).2.le ((div_le_one hc).mpr hn)
    · rw [cell, Real.volume_pi_Ico]
      have he (i : Grid a b) : (((h.val i).val : ℝ) + 1) / (c+1) - (h.val i).val / (c+1) = 1 / (c+1) := by ring
      simp_rw [he]
      rw [Finset.prod_const, ← ENNReal.ofReal_pow]
      · simp [Grid, Fintype.card_prod]
      · positivity
  have hd (h k : PP a b c) (hne : h ≠ k) : Disjoint (cell h) (cell k) := by
    rw [Set.disjoint_left]
    intro x hx hy
    rw [cell, Set.mem_univ_pi] at hx hy
    have eqh : h.val = k.val := by
      funext i
      apply Fin.ext
      have hx' := hx i
      have hy' := hy i
      have h1 : ((h.val i).val : ℝ) < (k.val i).val + 1 :=
        (div_lt_div_iff_of_pos_right hc).mp (lt_of_le_of_lt hx'.1 hy'.2)
      have h2 : ((k.val i).val : ℝ) < (h.val i).val + 1 :=
        (div_lt_div_iff_of_pos_right hc).mp (lt_of_le_of_lt hy'.1 hx'.2)
      have n1 : (h.val i).val < (k.val i).val + 1 := by exact_mod_cast h1
      have n2 : (k.val i).val < (h.val i).val + 1 := by exact_mod_cast h2
      omega
    exact hne (Subtype.ext eqh)
  let z : PP a b c := ⟨fun _ => 0, fun _ _ _ _ => le_rfl⟩
  have hz : 0 < volume (cell z) := by rw [(cells z).2.2]; positivity
  have sub (h : PP a b c) : cell h ⊆ region a b c := by
    exact Set.subset_iUnion (fun k : PP a b c => cell k) h
  have hp : 0 < volume (region a b c) := lt_of_lt_of_le hz (measure_mono (sub z))
  have hf : volume (region a b c) < ⊤ :=
    (measure_mono (iUnion_subset fun h => (cells h).2.1)).trans_lt
      (by rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]; simp [Real.volume_Icc])
  refine ⟨cells, hd, hp, hf, ?_⟩
  intro h k
  rw [(cells h).2.2, (cells k).2.2]
