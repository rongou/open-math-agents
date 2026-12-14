import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R2

/-! Dyadic counting bounds imply summability of reciprocals. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R2.H2 := by
  classical
  intro A C hC
  have hpos : 0 ≤ C := by
    simpa using hC 0 ∅ (by simp) (by simp)
  let g := fun j : ℕ => (2 * C) * ((((j + 2 : ℕ) : ℝ) ^ 2)⁻¹)
  have hs : Summable g := by
    apply Summable.mul_left
    exact (summable_nat_add_iff 2).mpr (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2))
  apply summable_of_sum_le (c := ∑' j, g j)
  · intro n
    simp only [Set.indicator_apply]
    split <;> positivity
  intro u
  let s := u.filter fun n => n ∈ A ∧ n ≠ 0
  have he : ∑ n ∈ u, A.indicator (fun x : ℕ => (x : ℝ)⁻¹) n =
      ∑ n ∈ s, (n : ℝ)⁻¹ := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases ha : n ∈ A <;> by_cases hz : n = 0 <;> simp [ha, hz]
  rw [he, ← Finset.sum_fiberwise_of_maps_to (fun n hn => Finset.mem_image_of_mem (Nat.log 2) hn)]
  apply le_trans (Finset.sum_le_sum fun j hj => ?_) (hs.sum_le_tsum _ fun i _ => by
    dsimp [g]
    positivity)
  let t := s.filter fun n => Nat.log 2 n = j
  have ht {n} (hn : n ∈ t) : n ∈ A ∧ n ≠ 0 ∧ Nat.log 2 n = j := by
    have hm := Finset.mem_filter.mp hn
    exact ⟨(Finset.mem_filter.mp hm.1).2.1, (Finset.mem_filter.mp hm.1).2.2, hm.2⟩
  have hc := hC (j+1) t (by
    intro n hn
    obtain ⟨_, hz, heq⟩ := ht hn
    exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hz,
      heq ▸ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le⟩) (fun n hn => (ht hn).1)
  calc
    ∑ n ∈ t, (n : ℝ)⁻¹ ≤ ∑ _n ∈ t, ((2 : ℝ)^j)⁻¹ := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨_, hz, heq⟩ := ht hn
      apply inv_anti₀ (by positivity)
      exact_mod_cast (heq ▸ Nat.pow_log_le_self 2 hz : 2^j ≤ n)
    _ = (t.card : ℝ) * ((2 : ℝ)^j)⁻¹ := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = g j := by
      simp only [g, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, pow_succ (2 : ℝ) j]
      rw [show (j : ℝ) + 1 + 1 = j + 2 by ring]
      field_simp
