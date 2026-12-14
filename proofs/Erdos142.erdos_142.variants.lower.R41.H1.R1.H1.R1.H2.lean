import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H1_R1_H1_R1

open Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R1_H1_R1.H2 := by
  intro K hK
  have hsum : Summable (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    simpa [Nat.cast_add, Nat.cast_one] using this
  refine ⟨K * ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 2, ?_⟩
  intro T hT
  set f : ℕ → ℝ := fun x => (log (x : ℝ)) ^ 2 / x with hf
  have h0 : ∑ x ∈ T, f x = ∑ x ∈ T.erase 0, f x := by
    by_cases h : (0 : ℕ) ∈ T
    · rw [← Finset.add_sum_erase T f h]; simp [hf]
    · rw [Finset.erase_eq_of_notMem h]
  show ∑ x ∈ T, f x ≤ _
  rw [h0]
  set N := (T.erase 0).sup id + 1
  have hmaps : ∀ x ∈ T.erase 0, Nat.log 2 x ∈ Finset.range N := by
    intro x hx
    rw [Finset.mem_range]
    have h1 : x ≤ (T.erase 0).sup id := Finset.le_sup (f := id) hx
    have h2 : Nat.log 2 x ≤ x := (Nat.log_lt_self 2 (Finset.ne_of_mem_erase hx)).le
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hblock : ∀ j ∈ Finset.range N,
      ∑ x ∈ (T.erase 0).filter (fun x => Nat.log 2 x = j), f x ≤ K * (1 / ((j : ℝ) + 1) ^ 2) := by
    intro j _
    have hsub : (T.erase 0).filter (fun x => Nat.log 2 x = j) ⊆ T ∩ Finset.Ico (2 ^ j) (2 ^ (j + 1)) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨hx, hj⟩ := hx
      have hx0 := Finset.ne_of_mem_erase hx
      rw [Finset.mem_inter, Finset.mem_Ico]
      refine ⟨Finset.mem_of_mem_erase hx, ?_, ?_⟩
      · rw [← hj]; exact Nat.pow_log_le_self 2 hx0
      · rw [← hj]; exact Nat.lt_pow_succ_log_self (by norm_num) x
    have hterm : ∀ x ∈ (T.erase 0).filter (fun x => Nat.log 2 x = j),
        f x ≤ ((j : ℝ) + 1) ^ 2 / (2 : ℝ) ^ j := by
      intro x hx
      have hx' := Finset.mem_Ico.mp (Finset.mem_inter.mp (hsub hx)).2
      have hlo : ((2 : ℝ) ^ j) ≤ (x : ℝ) := by exact_mod_cast hx'.1
      have hhi : (x : ℝ) < (2 : ℝ) ^ (j + 1) := by exact_mod_cast hx'.2
      have hpos : (0 : ℝ) < 2 ^ j := by positivity
      have hxpos : (0 : ℝ) < x := lt_of_lt_of_le hpos hlo
      have hlog0 : 0 ≤ log (x : ℝ) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
        linarith)
      have hlog1 : log (x : ℝ) ≤ (j : ℝ) + 1 := by
        have h1 : log (x : ℝ) ≤ log ((2 : ℝ) ^ (j + 1)) := Real.log_le_log hxpos hhi.le
        rw [Real.log_pow] at h1
        have h2 : log (2 : ℝ) < 1 := by
          have := Real.log_two_lt_d9; linarith
        have h3 : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by positivity
        push_cast at h1 h3
        nlinarith
      simp only [hf]
      rw [div_le_div_iff₀ hxpos hpos]
      have : log (x : ℝ) ^ 2 ≤ ((j : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hlog0 hlog1 2
      have hsq : 0 ≤ ((j : ℝ) + 1) ^ 2 := by positivity
      calc log (x : ℝ) ^ 2 * 2 ^ j ≤ ((j : ℝ) + 1) ^ 2 * 2 ^ j :=
            mul_le_mul_of_nonneg_right this hpos.le
        _ ≤ ((j : ℝ) + 1) ^ 2 * x := mul_le_mul_of_nonneg_left hlo hsq
    have hcard : (((T.erase 0).filter (fun x => Nat.log 2 x = j)).card : ℝ) * ((j : ℝ) + 1) ^ 4
        ≤ K * (2 : ℝ) ^ j := by
      have := hT j
      have hc : (((T.erase 0).filter (fun x => Nat.log 2 x = j)).card : ℝ)
          ≤ ((T ∩ Finset.Ico (2 ^ j) (2 ^ (j + 1))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have : (0 : ℝ) ≤ ((j : ℝ) + 1) ^ 4 := by positivity
      nlinarith
    calc ∑ x ∈ (T.erase 0).filter (fun x => Nat.log 2 x = j), f x
        ≤ ∑ x ∈ (T.erase 0).filter (fun x => Nat.log 2 x = j), ((j : ℝ) + 1) ^ 2 / (2 : ℝ) ^ j :=
          Finset.sum_le_sum hterm
      _ = (((T.erase 0).filter (fun x => Nat.log 2 x = j)).card : ℝ) * (((j : ℝ) + 1) ^ 2 / (2 : ℝ) ^ j) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ K * (1 / ((j : ℝ) + 1) ^ 2) := by
          have hpos : (0 : ℝ) < 2 ^ j := by positivity
          have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
          have e1 : (((T.erase 0).filter (fun x => Nat.log 2 x = j)).card : ℝ) * (((j : ℝ) + 1) ^ 2 / (2 : ℝ) ^ j)
              = ((((T.erase 0).filter (fun x => Nat.log 2 x = j)).card : ℝ) * ((j : ℝ) + 1) ^ 4)
                * (1 / ((2 : ℝ) ^ j * ((j : ℝ) + 1) ^ 2)) := by
            field_simp
          have e2 : K * (1 / ((j : ℝ) + 1) ^ 2) = (K * (2 : ℝ) ^ j) * (1 / ((2 : ℝ) ^ j * ((j : ℝ) + 1) ^ 2)) := by
            field_simp
          rw [e1, e2]
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
  calc ∑ j ∈ Finset.range N, ∑ x ∈ (T.erase 0).filter (fun x => Nat.log 2 x = j), f x
      ≤ ∑ j ∈ Finset.range N, K * (1 / ((j : ℝ) + 1) ^ 2) := Finset.sum_le_sum hblock
    _ = K * ∑ j ∈ Finset.range N, (1 / ((j : ℝ) + 1) ^ 2) := by rw [Finset.mul_sum]
    _ ≤ K * ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hK
        exact hsum.sum_le_tsum _ (fun j _ => by positivity)
