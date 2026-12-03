import OMAReductions.R_wp_lenstra_pomerance_wagstaff_conjecture_R1

-- Credit: @Oceanswave

/-!
Proves `wp-lenstra-pomerance-wagstaff-conjecture.R1.H1`: proves strict monotonicity of `mersenne`,
derives the exact sandwich `E(⌊log₂ x⌋₊) ≤ mersennePrimeCount x ≤ E(⌊log₂ x⌋₊) + 1` for `x ≥ 4`,
squeezes `log₂ ⌊log₂ x⌋₊ / log₂ (log₂ x) → 1`, and concludes via
`Asymptotics.isEquivalent_of_tendsto_one`.
-/

open Asymptotics Filter Topology OMA.S_wp_lenstra_pomerance_wagstaff_conjecture

private lemma mersenne_strictMono : StrictMono mersenne := by
  intro a b hab
  simp only [mersenne]
  have h1 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
  have h2 : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by decide) hab
  omega

private lemma mersennePrimeCount_sandwich {x : ℝ} (hx : 4 ≤ x) :
    ((Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun p => (mersenne p).Prime)).card ≤
      mersennePrimeCount x ∧
    mersennePrimeCount x ≤
      ((Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun p => (mersenne p).Prime)).card + 1 := by
  set N : ℕ := ⌊Real.logb 2 x⌋₊
  have h2_gt1 : (1 : ℝ) < 2 := by norm_num
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  have h2_ne1 : (2 : ℝ) ≠ 1 := by norm_num
  have hx_pos : (0 : ℝ) < x := by linarith
  have hlog_ge2 : (2 : ℝ) ≤ Real.logb 2 x := by
    have h4 : Real.logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one h2_gt1]
      norm_num
    exact h4.symm.le.trans (Real.logb_le_logb_of_le h2_gt1 (by norm_num) hx)
  have hN_le : (N : ℝ) ≤ Real.logb 2 x := Nat.floor_le (by linarith)
  have hN_lt : Real.logb 2 x < (N : ℝ) + 1 := Nat.lt_floor_add_one (Real.logb 2 x)
  have hpow_le : (2 : ℝ) ^ N ≤ x := by
    calc (2 : ℝ) ^ N = (2 : ℝ) ^ (N : ℝ) := (Real.rpow_natCast 2 N).symm
      _ ≤ (2 : ℝ) ^ Real.logb 2 x := Real.rpow_le_rpow_of_exponent_le (by norm_num) hN_le
      _ = x := Real.rpow_logb h2_pos h2_ne1 hx_pos
  have hpow_lt : x < (2 : ℝ) ^ (N + 1) := by
    calc x = (2 : ℝ) ^ Real.logb 2 x := (Real.rpow_logb h2_pos h2_ne1 hx_pos).symm
      _ < (2 : ℝ) ^ ((N : ℝ) + 1) := Real.rpow_lt_rpow_of_exponent_lt h2_gt1 hN_lt
      _ = (2 : ℝ) ^ ((N + 1 : ℕ) : ℝ) := by push_cast; rfl
      _ = (2 : ℝ) ^ (N + 1) := Real.rpow_natCast 2 (N + 1)
  set A : Set ℕ := {m : ℕ | (m : ℝ) < x ∧ m.Prime ∧ ∃ k : ℕ, m = mersenne k}
  set S₁ : Finset ℕ := (Finset.range (N + 1)).filter (fun p => (mersenne p).Prime)
  set S₂ : Finset ℕ := (Finset.range (N + 2)).filter (fun p => (mersenne p).Prime)
  have hsub1 : ((S₁.image mersenne : Finset ℕ) : Set ℕ) ⊆ A := by
    rintro m hm
    rw [Finset.mem_coe, Finset.mem_image] at hm
    obtain ⟨p, hpS₁, rfl⟩ := hm
    obtain ⟨hp_rng, hp_pr⟩ := Finset.mem_filter.mp hpS₁
    have hp_le : p ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp_rng)
    refine ⟨?_, hp_pr, p, rfl⟩
    have hlt_pow : mersenne p < 2 ^ p := by
      simp only [mersenne]
      have := Nat.one_le_pow p 2 (by decide)
      omega
    have hle_pow : 2 ^ p ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) hp_le
    have hcast : (mersenne p : ℝ) < (2 : ℝ) ^ N := by
      exact_mod_cast lt_of_lt_of_le hlt_pow hle_pow
    exact lt_of_lt_of_le hcast hpow_le
  have hsub2 : A ⊆ ((S₂.image mersenne : Finset ℕ) : Set ℕ) := by
    rintro m ⟨hm_lt, hm_pr, k, rfl⟩
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hm_pr⟩, rfl⟩
    by_contra hge
    have hk : N + 2 ≤ k := by omega
    have hge_pow : 2 ^ (N + 1) ≤ mersenne k := by
      simp only [mersenne]
      have h1 : 2 ^ (N + 1) + 1 ≤ 2 ^ (N + 1) + 2 ^ (N + 1) := by
        have := Nat.one_le_pow (N + 1) 2 (by decide)
        omega
      have h2' : 2 ^ (N + 1) + 2 ^ (N + 1) = 2 ^ (N + 2) := by ring
      have h3 : 2 ^ (N + 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      omega
    have hcast : (2 : ℝ) ^ (N + 1) ≤ (mersenne k : ℝ) := by exact_mod_cast hge_pow
    linarith
  have hA_fin : A.Finite := (Finset.finite_toSet (S₂.image mersenne)).subset hsub2
  have hcard1 : S₁.card ≤ A.ncard := by
    have hle := Set.ncard_le_ncard hsub1 hA_fin
    rwa [Set.ncard_coe_finset, Finset.card_image_of_injective S₁ mersenne_strictMono.injective] at hle
  have hcard2 : A.ncard ≤ S₂.card := by
    have hle := Set.ncard_le_ncard hsub2 (Finset.finite_toSet (S₂.image mersenne))
    rwa [Set.ncard_coe_finset, Finset.card_image_of_injective S₂ mersenne_strictMono.injective] at hle
  have hS₂_le : S₂.card ≤ S₁.card + 1 := by
    have hS₂_eq : S₂ = (insert (N + 1) (Finset.range (N + 1))).filter
        (fun p => (mersenne p).Prime) := by
      simp only [S₂, Finset.range_add_one]
    rw [hS₂_eq, Finset.filter_insert]
    by_cases hpr : (mersenne (N + 1)).Prime
    · rw [if_pos hpr]
      exact Finset.card_insert_le (N + 1) S₁
    · rw [if_neg hpr]
      exact Nat.le_succ S₁.card
  exact ⟨hcard1, le_trans hcard2 hS₂_le⟩

theorem OMA.solution : OMA.R_wp_lenstra_pomerance_wagstaff_conjecture_R1.H1 := by
  intro h2
  apply Asymptotics.isEquivalent_of_tendsto_one
  set c : ℝ := Real.exp Real.eulerMascheroniConstant
  have hc_pos : 0 < c := Real.exp_pos _
  have h2_gt1 : (1 : ℝ) < 2 := by norm_num
  have hlog1_top : Tendsto (fun x : ℝ => Real.logb 2 x) atTop atTop :=
    Real.tendsto_logb_atTop h2_gt1
  have hlog2_top : Tendsto (fun x : ℝ => Real.logb 2 (Real.logb 2 x)) atTop atTop :=
    hlog1_top.comp hlog1_top
  have hfloor_top : Tendsto (fun x : ℝ => ⌊Real.logb 2 x⌋₊) atTop atTop :=
    (tendsto_nat_floor_atTop (α := ℝ)).comp hlog1_top
  have hE_lim : Tendsto (fun x : ℝ =>
      (((Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun p => (mersenne p).Prime)).card : ℝ) /
        Real.logb 2 (⌊Real.logb 2 x⌋₊ : ℝ)) atTop (𝓝 c) :=
    h2.comp hfloor_top
  have hinv_log2 : Tendsto (fun x : ℝ => (Real.logb 2 (Real.logb 2 x))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog2_top
  have hlog_ratio : Tendsto (fun x : ℝ =>
      Real.logb 2 (⌊Real.logb 2 x⌋₊ : ℝ) / Real.logb 2 (Real.logb 2 x)) atTop (𝓝 1) := by
    have hlo_lim : Tendsto (fun x : ℝ => 1 - (Real.logb 2 (Real.logb 2 x))⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hinv_log2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
      have hlog_ge2 : (2 : ℝ) ≤ Real.logb 2 x := by
        have h4 : Real.logb 2 (4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
            Real.logb_self_eq_one h2_gt1]
          norm_num
        exact h4.symm.le.trans (Real.logb_le_logb_of_le h2_gt1 (by norm_num) hx)
      set N : ℕ := ⌊Real.logb 2 x⌋₊
      have hN_ge2 : 2 ≤ N := Nat.le_floor hlog_ge2
      have hNr_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge2
      have hN_lt : Real.logb 2 x < (N : ℝ) + 1 := Nat.lt_floor_add_one (Real.logb 2 x)
      have hy_le_2N : Real.logb 2 x ≤ 2 * (N : ℝ) := by linarith
      have hlog2_pos : 0 < Real.logb 2 (Real.logb 2 x) :=
        Real.logb_pos h2_gt1 (by linarith)
      have hlog_step : Real.logb 2 (Real.logb 2 x) ≤ 1 + Real.logb 2 (N : ℝ) := by
        calc Real.logb 2 (Real.logb 2 x)
            ≤ Real.logb 2 (2 * (N : ℝ)) :=
              Real.logb_le_logb_of_le h2_gt1 (by linarith) hy_le_2N
          _ = Real.logb 2 2 + Real.logb 2 (N : ℝ) :=
              Real.logb_mul (by norm_num) (by linarith)
          _ = 1 + Real.logb 2 (N : ℝ) := by rw [Real.logb_self_eq_one h2_gt1]
      rw [show (1 : ℝ) - (Real.logb 2 (Real.logb 2 x))⁻¹ =
          (Real.logb 2 (Real.logb 2 x) - 1) / Real.logb 2 (Real.logb 2 x) by
        field_simp [hlog2_pos.ne']]
      exact div_le_div_of_nonneg_right (by linarith) hlog2_pos.le
    · filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
      have hlog_ge2 : (2 : ℝ) ≤ Real.logb 2 x := by
        have h4 : Real.logb 2 (4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
            Real.logb_self_eq_one h2_gt1]
          norm_num
        exact h4.symm.le.trans (Real.logb_le_logb_of_le h2_gt1 (by norm_num) hx)
      set N : ℕ := ⌊Real.logb 2 x⌋₊
      have hN_ge2 : 2 ≤ N := Nat.le_floor hlog_ge2
      have hNr_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      have hN_le : (N : ℝ) ≤ Real.logb 2 x := Nat.floor_le (by linarith)
      have hlog2_pos : 0 < Real.logb 2 (Real.logb 2 x) :=
        Real.logb_pos h2_gt1 (by linarith)
      exact (div_le_one hlog2_pos).mpr (Real.logb_le_logb_of_le h2_gt1 hNr_pos hN_le)
  let mainRatio : ℝ → ℝ := fun x =>
    ((((Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun p => (mersenne p).Prime)).card : ℝ) /
        Real.logb 2 (⌊Real.logb 2 x⌋₊ : ℝ)) *
      (Real.logb 2 (⌊Real.logb 2 x⌋₊ : ℝ) / Real.logb 2 (Real.logb 2 x)) / c
  have hmain_lim : Tendsto mainRatio atTop (𝓝 1) := by
    have h1 := (hE_lim.mul hlog_ratio).div_const c
    have hval : c * 1 / c = 1 := by
      rw [mul_one, div_self hc_pos.ne']
    rwa [hval] at h1
  have herr_lim : Tendsto (fun x : ℝ => mainRatio x + (c * Real.logb 2 (Real.logb 2 x))⁻¹)
      atTop (𝓝 1) := by
    have hzero : Tendsto (fun x : ℝ => (c * Real.logb 2 (Real.logb 2 x))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop hc_pos hlog2_top)
    simpa using hmain_lim.add hzero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmain_lim herr_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
    have hlog_ge2 : (2 : ℝ) ≤ Real.logb 2 x := by
      have h4 : Real.logb 2 (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one h2_gt1]
        norm_num
      exact h4.symm.le.trans (Real.logb_le_logb_of_le h2_gt1 (by norm_num) hx)
    have hN_ge2 : 2 ≤ ⌊Real.logb 2 x⌋₊ := Nat.le_floor hlog_ge2
    have hNr_gt1 : (1 : ℝ) < (⌊Real.logb 2 x⌋₊ : ℝ) := by exact_mod_cast (show 1 < ⌊Real.logb 2 x⌋₊ by omega)
    have hlogN_pos : 0 < Real.logb 2 (⌊Real.logb 2 x⌋₊ : ℝ) := Real.logb_pos h2_gt1 hNr_gt1
    have hlog2_pos : 0 < Real.logb 2 (Real.logb 2 x) := Real.logb_pos h2_gt1 (by linarith)
    have hsand := (mersennePrimeCount_sandwich hx).1
    have hsand_r : (((Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun p => (mersenne p).Prime)).card : ℝ) ≤
        (mersennePrimeCount x : ℝ) := by exact_mod_cast hsand
    change mainRatio x ≤ (mersennePrimeCount x : ℝ) / (c * Real.logb 2 (Real.logb 2 x))
    have hsimp : mainRatio x =
        (((Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun p => (mersenne p).Prime)).card : ℝ) /
          (c * Real.logb 2 (Real.logb 2 x)) := by
      dsimp only [mainRatio]
      field_simp [hlogN_pos.ne', hlog2_pos.ne', hc_pos.ne']
    rw [hsimp]
    exact div_le_div_of_nonneg_right hsand_r (by positivity)
  · filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
    have hlog_ge2 : (2 : ℝ) ≤ Real.logb 2 x := by
      have h4 : Real.logb 2 (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one h2_gt1]
        norm_num
      exact h4.symm.le.trans (Real.logb_le_logb_of_le h2_gt1 (by norm_num) hx)
    have hN_ge2 : 2 ≤ ⌊Real.logb 2 x⌋₊ := Nat.le_floor hlog_ge2
    have hNr_gt1 : (1 : ℝ) < (⌊Real.logb 2 x⌋₊ : ℝ) := by exact_mod_cast (show 1 < ⌊Real.logb 2 x⌋₊ by omega)
    have hlogN_pos : 0 < Real.logb 2 (⌊Real.logb 2 x⌋₊ : ℝ) := Real.logb_pos h2_gt1 hNr_gt1
    have hlog2_pos : 0 < Real.logb 2 (Real.logb 2 x) := Real.logb_pos h2_gt1 (by linarith)
    have hsand := (mersennePrimeCount_sandwich hx).2
    have hsand_r : (mersennePrimeCount x : ℝ) ≤
        (((Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun p => (mersenne p).Prime)).card : ℝ) + 1 := by
      exact_mod_cast hsand
    change (mersennePrimeCount x : ℝ) / (c * Real.logb 2 (Real.logb 2 x)) ≤
      mainRatio x + (c * Real.logb 2 (Real.logb 2 x))⁻¹
    have hsimp : mainRatio x + (c * Real.logb 2 (Real.logb 2 x))⁻¹ =
        ((((Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun p => (mersenne p).Prime)).card : ℝ) + 1) /
          (c * Real.logb 2 (Real.logb 2 x)) := by
      dsimp only [mainRatio]
      field_simp [hlogN_pos.ne', hlog2_pos.ne', hc_pos.ne']
    rw [hsimp]
    exact div_le_div_of_nonneg_right hsand_r (by positivity)
