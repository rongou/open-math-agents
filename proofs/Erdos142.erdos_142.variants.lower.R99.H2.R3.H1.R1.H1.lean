import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H2_R3_H1_R1

open Filter Finset Real
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R3_H1_R1.H1 := by
  classical
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with N hN
  intro A hA
  let L := Nat.sqrt N + 1
  have hL : 0 < L := Nat.succ_pos _
  have hLN : L ≤ N := by
    have := Nat.sqrt_le N
    dsimp [L]
    nlinarith
  let D := fun m : ℕ => ((A ∩ Icc m (2*m)).card : ℝ) / m
  obtain ⟨w, hw, hmax⟩ := (Icc L N).exists_max_image D ⟨L, mem_Icc.mpr ⟨le_rfl, hLN⟩⟩
  refine ⟨w, hw, ?_⟩
  have hD : 0 ≤ D w := by dsimp [D]; positivity
  have bound (k : ℕ) (B : Finset ℕ) (hB : B ⊆ A)
      (ht : ∀ a ∈ B, a < 2^k * L) :
      ∑ a ∈ B, (a : ℝ)⁻¹ ≤ (k : ℝ) * D w := by
    induction k generalizing B with
    | zero =>
      have he : B = ∅ := eq_empty_iff_forall_notMem.mpr (by
        intro a ha
        have := (mem_Icc.mp (hA (hB ha))).1
        have := ht a ha
        simp [L] at * <;> omega)
      simp [he]
    | succ k ih =>
      let m := 2^k * L
      have hm : 0 < m := by dsimp [m]; positivity
      let C := B.filter (fun a => a < m)
      let E := B.filter (fun a => ¬ a < m)
      have hc := ih C ((filter_subset _ _).trans hB) (by
        intro a ha
        exact (mem_filter.mp ha).2)
      have he : ∑ a ∈ E, (a : ℝ)⁻¹ ≤ D w := by
        rcases E.eq_empty_or_nonempty with hem | ⟨b, hb⟩
        · simpa [hem] using hD
        have hsub : E ⊆ A ∩ Icc m (2*m) := by
          intro a ha
          obtain ⟨hab, ham⟩ := mem_filter.mp ha
          have hat := ht a hab
          rw [pow_succ, mul_right_comm] at hat
          exact mem_inter.mpr ⟨hB hab, mem_Icc.mpr ⟨by omega, by dsimp [m]; omega⟩⟩
        have hmn := (mem_Icc.mp (hA (mem_inter.mp (hsub hb)).1)).2
        have hmb := (mem_Icc.mp (mem_inter.mp (hsub hb)).2).1
        calc
          _ ≤ ∑ _a ∈ E, (m : ℝ)⁻¹ := sum_le_sum (fun a ha =>
            inv_anti₀ (by exact_mod_cast hm) (by exact_mod_cast (mem_Icc.mp (mem_inter.mp (hsub ha)).2).1))
          _ = (E.card : ℝ) / m := by simp [div_eq_mul_inv]
          _ ≤ D m := div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hsub) (by positivity)
          _ ≤ D w := hmax m (mem_Icc.mpr ⟨by dsimp [m]; exact Nat.le_mul_of_pos_left _ (by positivity), hmb.trans hmn⟩)
      have hsplit := sum_filter_add_sum_filter_not B (fun a => a < m) (fun a => (a : ℝ)⁻¹)
      change (∑ a ∈ C, (a : ℝ)⁻¹) + (∑ a ∈ E, (a : ℝ)⁻¹) = _ at hsplit
      rw [← hsplit, Nat.cast_succ, add_mul, one_mul]
      exact add_le_add hc he
  let k := Nat.log 2 N
  have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have hs := bound (k+1) A Subset.rfl (by
    intro a ha
    exact ((mem_Icc.mp (hA ha)).2.trans_lt ht).trans_le (Nat.le_mul_of_pos_right _ hL))
  have hp : (2 : ℝ)^k ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have hl := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at hl
  have h2 := Real.log_two_gt_d9
  have hn := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ N by exact_mod_cast (by omega : 2 ≤ N))
  apply hs.trans
  apply mul_le_mul_of_nonneg_right _ hD
  push_cast
  nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) by positivity) (show 0 ≤ log 2 - 1/2 by linarith)]
