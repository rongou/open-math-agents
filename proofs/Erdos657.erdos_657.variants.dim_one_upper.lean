import FormalConjectures.ErdosProblems.«657»

-- Shorter proof of Erdős Problem 657 — dim one upper
-- Credit: @B221393

open Real Filter Finset

theorem OMA.solution : type_of% @Erdos657.erdos_657.variants.dim_one_upper := by
  refine ⟨14, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop ⌈exp 16⌉₊] with n hn
  have A : exp 16 ≤ n := Nat.ceil_le.1 hn
  have B : (0 : ℝ) < n := (exp_pos _).trans_le A
  have C : 16 ≤ log n := by rw [← log_exp 16]; exact log_le_log (exp_pos _) A
  set s := √(log n)
  have D : s ^ 2 = log n := sq_sqrt (by linarith)
  have E : 4 ≤ s := (le_sqrt' (by norm_num)).2 (by linarith)
  set N := ⌈(n : ℝ) * exp (8 * s)⌉₊
  have F : (n : ℝ) * exp (8 * s) ≤ N := Nat.le_ceil _
  have G : (1 : ℝ) ≤ n * exp (8 * s) := one_le_mul_of_one_le_of_one_le
    ((one_le_exp (by norm_num)).trans A) (one_le_exp (by linarith))
  have H : (N : ℝ) ≤ 2 * (n * exp (8 * s)) := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ n * exp (8 * s))
    linarith
  have I : log N ≤ (s + 4) ^ 2 := by
    have h1 := log_le_log (by linarith) H
    rw [log_mul (by norm_num) (by positivity), log_mul B.ne' (exp_pos _).ne', log_exp] at h1
    linarith [log_two_lt_d9, D]
  have J : √(log N) ≤ s + 4 := (sqrt_le_left (by linarith)).2 I
  have K : (n : ℝ) ≤ rothNumberNat N := by
    have h1 : (n : ℝ) ≤ n * exp (8 * s) * exp (-4 * (s + 4)) := by
      rw [mul_assoc, ← exp_add]
      exact le_mul_of_one_le_right B.le (one_le_exp (by linarith))
    exact h1.trans ((mul_le_mul F (exp_le_exp.2 (by linarith)) (by positivity) (by positivity)).trans
      Behrend.roth_lower_bound)
  obtain ⟨t, L, M, O⟩ := rothNumberNat_spec N
  obtain ⟨u, P, Q⟩ := exists_subset_card_eq (by exact_mod_cast (M ▸ K) : n ≤ t.card)
  have R : ∀ a ∈ u, ∀ b ∈ u, ∀ c ∈ u, a ≠ c → a ≠ b → dist (a : ℝ) b ≠ dist (b : ℝ) c := by
    intro a ha b hb c hc Z X h
    rw [Real.dist_eq, Real.dist_eq] at h
    rcases abs_eq_abs.1 h with h' | h'
    · exact X (O (mem_coe.2 (P ha)) (mem_coe.2 (P hb)) (mem_coe.2 (P hc))
        (by exact_mod_cast (by linarith : (a : ℝ) + c = b + b)))
    · exact Z (by exact_mod_cast (by linarith : (a : ℝ) = c))
  refine ⟨u.image (Nat.cast : ℕ → ℝ), by rw [card_image_of_injective _ Nat.cast_injective, Q], ?_, ?_⟩
  · intro x hx y hy z hz hxy hyz hxz hiso
    simp only [coe_image, Set.mem_image, mem_coe] at hx hy hz
    obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy; obtain ⟨c, hc, rfl⟩ := hz
    have X : a ≠ b := mt (congrArg _) hxy
    have Y : b ≠ c := mt (congrArg _) hyz
    have Z : a ≠ c := mt (congrArg _) hxz
    rcases hiso with h | h | h
    · exact R a ha b hb c hc Z X h
    · exact R b hb c hc a ha X.symm Y h
    · exact R c hc a ha b hb Y.symm Z.symm h
  · have S : distanceSet (u.image (Nat.cast : ℕ → ℝ)) ⊆ (range N).image (Nat.cast : ℕ → ℝ) := by
      intro d hd
      simp only [distanceSet, mem_image, mem_offDiag] at hd
      obtain ⟨⟨_, _⟩, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, -⟩, rfl⟩ := hd
      have V := mem_range.1 (L (P ha))
      have W := mem_range.1 (L (P hb))
      exact mem_image.2 ⟨((a : ℤ) - b).natAbs, mem_range.2 (by omega), by
        simp [Nat.cast_natAbs, Real.dist_eq]⟩
    have T : (distinctDistances (u.image (Nat.cast : ℕ → ℝ)) : ℝ) ≤ N := by
      exact_mod_cast (card_le_card S).trans (card_image_le.trans (by simp))
    have U : 2 * exp (8 * s) ≤ (2 : ℝ) ^ (14 * s) := by
      rw [rpow_def_of_pos (by norm_num),
        show (2 : ℝ) * exp (8 * s) = exp (log 2 + 8 * s) by rw [exp_add, exp_log (by norm_num)]]
      exact exp_le_exp.2 (by nlinarith [log_two_gt_d9, log_two_lt_d9])
    calc _ ≤ (N : ℝ) := T
      _ ≤ n * (2 * exp (8 * s)) := by linarith
      _ ≤ n * (2 : ℝ) ^ (14 * s) := mul_le_mul_of_nonneg_left U B.le
