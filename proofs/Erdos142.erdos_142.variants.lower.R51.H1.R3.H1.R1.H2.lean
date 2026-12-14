import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H1_R3_H1_R1

open Filter

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R3_H1_R1.H2 := by
  classical
  intro M
  filter_upwards [eventually_ge_atTop (2 ^ M : ℕ)] with N hN
  intro q c
  let m := Nat.log 2 N
  have hpos : 0 < N := lt_of_lt_of_le (by positivity) hN
  refine ⟨m, Nat.le_log_of_pow_le (by decide) hN, Nat.pow_log_le_self 2 hpos.ne', ?_, ?_⟩
  · have hupper : N ≤ 2 ^ (m + 1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
    have hreal : (N : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast hupper
    calc
      Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ (m + 1)) :=
        Real.log_le_log (by exact_mod_cast hpos) hreal
      _ = ((m : ℝ) + 1) * Real.log 2 := by simp [Real.log_pow]
      _ ≤ (m : ℝ) + 1 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        nlinarith [mul_nonneg (by positivity : 0 ≤ (m : ℝ) + 1) (show 0 ≤ 1 - Real.log 2 by linarith)]
  · let s := Finset.Icc 1 (2 ^ m)
    let fiber := fun j : Fin q => s.filter (fun x => c x = j)
    obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image (fun j => (fiber j).card)
      ⟨c 0, Finset.mem_univ _⟩
    refine ⟨j, fiber j, Finset.filter_subset _ _, fun x hx => (Finset.mem_filter.mp hx).2, ?_⟩
    have hsum : s.card = ∑ i : Fin q, (fiber i).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    have hmass : 2 ^ m ≤ (fiber j).card * q := calc
      2 ^ m = s.card := by simp [s, Nat.card_Icc]
      _ = _ := hsum
      _ ≤ ∑ _i : Fin q, (fiber j).card := Finset.sum_le_sum hj
      _ = _ := by simp [mul_comm]
    exact_mod_cast hmass
