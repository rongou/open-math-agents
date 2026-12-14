import OMAStatements.S_mo_208707

open OMA.S_mo_208707 Filter Topology Finset

namespace OMA.P_mo_208707

lemma choose_sub_le (k a b : ℕ) (ha : k ≤ a) (hb : k ≤ b) :
    (a - k).choose (b - k) ≤ a.choose b := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (a - (k + 1)).choose (b - (k + 1)) ≤
        (a - (k + 1) + 1).choose (b - (k + 1) + 1) := by
      rw [Nat.choose_succ_succ]
      exact Nat.le_add_right _ _
    have ha1 : a - (k + 1) + 1 = a - k := by omega
    have hb1 : b - (k + 1) + 1 = b - k := by omega
    rw [ha1, hb1] at h1
    exact h1.trans (ih (by omega) (by omega))

lemma exists_d_of_lt_block (n : ℕ) (c : ℝ) (hc : 1 < c) (j : ℕ) (hj : j < block n c) :
    ∃ d : ℝ, 1 < d ∧ (j : ℝ) < threshold n c d := by
  have hc0 : c ≠ 0 := by linarith
  have hcont : ContinuousAt (fun d : ℝ ↦ (2 : ℝ) ^ ((n : ℝ) / (c * d))) 1 := by
    have h1 : ContinuousAt (fun d : ℝ ↦ (n : ℝ) / (c * d)) 1 :=
      continuousAt_const.div (continuousAt_const.mul continuousAt_id) (by simpa using hc0)
    exact (Real.continuousAt_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).comp h1
  have hval : (j : ℝ) < (2 : ℝ) ^ ((n : ℝ) / (c * 1)) := by
    rw [mul_one]
    have hM : (block n c : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / c) :=
      Nat.floor_le (Real.rpow_nonneg (by norm_num) _)
    exact lt_of_lt_of_le (Nat.cast_lt.mpr hj) hM
  have hmem : (fun d : ℝ ↦ (2 : ℝ) ^ ((n : ℝ) / (c * d))) ⁻¹' Set.Ioi (j : ℝ) ∈ 𝓝 (1 : ℝ) :=
    hcont.preimage_mem_nhds (Ioi_mem_nhds hval)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨1 + ε / 2, by linarith, ?_⟩
  have hdist : 1 + ε / 2 ∈ Metric.ball (1 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    have hdiff : (1 + ε / 2) - 1 = ε / 2 := by ring
    rw [hdiff, abs_of_pos (by linarith)]
    linarith
  exact hball hdist

lemma sum_ways (L W M : ℕ) (hML : M ≤ L) :
    ∑ j ∈ range (W + 1), ways L W M j = L.choose W := by
  have h := Nat.add_choose_eq M (L - M) W
  rw [Nat.add_sub_of_le hML, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  exact h.symm

lemma one_sub_singleProb_bounds (L W M : ℕ) (P : ℕ → Prop)
    (hM1 : 1 ≤ M) (hML : M ≤ L) (hWL : W ≤ L)
    (hP : ∀ j, j < M → P j) :
    0 ≤ 1 - singleProb L W M P ∧ 1 - singleProb L W M P ≤ (W : ℝ) / (L : ℝ) := by
  classical
  have hchoose_pos : (0 : ℝ) < (L.choose W : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hWL)
  have hsum_all : (∑ j ∈ range (W + 1), (ways L W M j : ℝ)) = (L.choose W : ℝ) := by
    exact_mod_cast sum_ways L W M hML
  have hsplit : (∑ j ∈ (range (W + 1)).filter P, (ways L W M j : ℝ)) +
      (∑ j ∈ (range (W + 1)).filter (fun j ↦ ¬ P j), (ways L W M j : ℝ)) =
      (L.choose W : ℝ) := by
    rw [Finset.sum_filter_add_sum_filter_not, hsum_all]
  have hsub : 1 - singleProb L W M P =
      (∑ j ∈ (range (W + 1)).filter (fun j ↦ ¬ P j), (ways L W M j : ℝ)) / (L.choose W : ℝ) := by
    unfold singleProb
    have hne : (L.choose W : ℝ) ≠ 0 := ne_of_gt hchoose_pos
    have hcongr : (∑ j ∈ (range (W + 1)).filter P, (ways L W M j : ℝ)) =
        (∑ j ∈ @Finset.filter ℕ P (Classical.decPred P) (range (W + 1)), (ways L W M j : ℝ)) := by
      congr 1
    rw [← hcongr]
    field_simp [hne]
    linarith
  rw [hsub]
  refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hchoose_pos.le, ?_⟩
  have hterm : ∀ j ∈ (range (W + 1)).filter (fun j ↦ ¬ P j), j ≠ M → (ways L W M j : ℝ) = 0 := by
    intro j hj hne
    rw [Finset.mem_filter] at hj
    have hgt : M < j := by
      rcases lt_trichotomy j M with hlt | heq | hgt
      · exact False.elim (hj.2 (hP j hlt))
      · exact False.elim (hne heq)
      · exact hgt
    simp [ways, Nat.choose_eq_zero_of_lt hgt]
  by_cases hMW : M ≤ W
  · have hsum_le : ∑ j ∈ (range (W + 1)).filter (fun j ↦ ¬ P j), (ways L W M j : ℝ) ≤
        (ways L W M M : ℝ) := by
      by_cases hmem : M ∈ (range (W + 1)).filter (fun j ↦ ¬ P j)
      · rw [Finset.sum_eq_single M (fun j hj hne ↦ hterm j hj hne) (fun h ↦ False.elim (h hmem))]
      · rw [Finset.sum_eq_zero (fun j hj ↦ hterm j hj (fun heq ↦ hmem (heq ▸ hj)))]
        exact Nat.cast_nonneg _
    have hwaysM : ways L W M M ≤ (L - 1).choose (W - 1) := by
      simp only [ways, Nat.choose_self, one_mul]
      have hsub1 : (L - 1) - (M - 1) = L - M := by omega
      have hsub2 : (W - 1) - (M - 1) = W - M := by omega
      rw [← hsub1, ← hsub2]
      exact choose_sub_le (M - 1) (L - 1) (W - 1) (by omega) (by omega)
    have hW1 : 1 ≤ W := le_trans hM1 hMW
    have hL1 : 1 ≤ L := le_trans hM1 hML
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hid : L * (L - 1).choose (W - 1) = L.choose W * W := by
      have := Nat.add_one_mul_choose_eq (L - 1) (W - 1)
      rwa [Nat.sub_add_cancel hL1, Nat.sub_add_cancel hW1] at this
    have hidR : ((L - 1).choose (W - 1) : ℝ) / (L.choose W : ℝ) = (W : ℝ) / (L : ℝ) := by
      rw [div_eq_div_iff (ne_of_gt hchoose_pos) (ne_of_gt hLpos)]
      have : (L : ℝ) * ((L - 1).choose (W - 1) : ℝ) = (L.choose W : ℝ) * (W : ℝ) := by
        exact_mod_cast hid
      linarith
    calc
      (∑ j ∈ (range (W + 1)).filter (fun j ↦ ¬ P j), (ways L W M j : ℝ)) / (L.choose W : ℝ)
          ≤ (ways L W M M : ℝ) / (L.choose W : ℝ) :=
            div_le_div_of_nonneg_right hsum_le hchoose_pos.le
      _ ≤ ((L - 1).choose (W - 1) : ℝ) / (L.choose W : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hwaysM) hchoose_pos.le
      _ = (W : ℝ) / (L : ℝ) := hidR
  · have hsum_zero : ∑ j ∈ (range (W + 1)).filter (fun j ↦ ¬ P j), (ways L W M j : ℝ) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      apply hterm j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      omega
    rw [hsum_zero, zero_div]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma block_bounds (n : ℕ) (c : ℝ) (hc : 1 < c) :
    1 ≤ block n c ∧ block n c ≤ 2 ^ n := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / c) :=
    Real.one_le_rpow (by norm_num) (div_nonneg (Nat.cast_nonneg n) (by linarith))
  have h2 : (2 : ℝ) ^ ((n : ℝ) / c) ≤ ((2 ^ n : ℕ) : ℝ) := by
    have hle : (n : ℝ) / c ≤ (n : ℝ) := div_le_self (Nat.cast_nonneg n) hc.le
    calc
      (2 : ℝ) ^ ((n : ℝ) / c) ≤ (2 : ℝ) ^ (n : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
      _ = ((2 ^ n : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
  exact ⟨Nat.le_floor (by simpa using h1), Nat.floor_le_of_le h2⟩

lemma weight_le_pow (n : ℕ) (s : ℝ) : weight n s ≤ 2 ^ n := by
  have hns : (0 : ℝ) ≤ (n : ℝ) ^ s := Real.rpow_nonneg (Nat.cast_nonneg n) s
  have hle : (n : ℝ) - (n : ℝ) ^ s ≤ (n : ℝ) := sub_le_self _ hns
  have h2 : (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) ^ s) ≤ ((2 ^ n : ℕ) : ℝ) := by
    calc
      (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) ^ s) ≤ (2 : ℝ) ^ (n : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
      _ = ((2 ^ n : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
  exact Nat.floor_le_of_le h2

lemma one_le_draws (n : ℕ) (t : ℝ) : 1 ≤ draws n t := by
  have hnt : (0 : ℝ) ≤ (n : ℝ) ^ t := Real.rpow_nonneg (Nat.cast_nonneg n) t
  exact Nat.le_floor (by simpa using Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hnt)

end OMA.P_mo_208707

theorem OMA.solution : type_of% @OMA.S_mo_208707.main := by
  intro s t c hs _ht1 _ht _ht2 hc
  have hlim : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-((n : ℝ) ^ s))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ s) atTop atTop :=
      (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop
    exact (tendsto_rpow_atBot_of_base_gt_one 2 (by norm_num)).comp
      (tendsto_neg_atTop_atBot.comp hpow)
  have hzero : Tendsto (fun n : ℕ ↦
      (1 - singleProb (2 ^ n) (weight n s) (block n c)
        (fun j ↦ ∃ d : ℝ, 1 < d ∧ (j : ℝ) < threshold n c d)) ^ draws n t) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hlim
    · refine Eventually.of_forall fun n ↦ ?_
      have hM := OMA.P_mo_208707.block_bounds n c hc
      have hW := OMA.P_mo_208707.weight_le_pow n s
      have hb := OMA.P_mo_208707.one_sub_singleProb_bounds (2 ^ n) (weight n s) (block n c)
        (fun j ↦ ∃ d : ℝ, 1 < d ∧ (j : ℝ) < threshold n c d)
        hM.1 hM.2 hW (OMA.P_mo_208707.exists_d_of_lt_block n c hc)
      exact pow_nonneg hb.1 _
    · refine Eventually.of_forall fun n ↦ ?_
      have hM := OMA.P_mo_208707.block_bounds n c hc
      have hW := OMA.P_mo_208707.weight_le_pow n s
      have hr := OMA.P_mo_208707.one_le_draws n t
      have hb := OMA.P_mo_208707.one_sub_singleProb_bounds (2 ^ n) (weight n s) (block n c)
        (fun j ↦ ∃ d : ℝ, 1 < d ∧ (j : ℝ) < threshold n c d)
        hM.1 hM.2 hW (OMA.P_mo_208707.exists_d_of_lt_block n c hc)
      have hLpos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
      have hWL1 : (weight n s : ℝ) / ((2 ^ n : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one hLpos]
        exact_mod_cast hW
      have hpow_le : (1 - singleProb (2 ^ n) (weight n s) (block n c)
          (fun j ↦ ∃ d : ℝ, 1 < d ∧ (j : ℝ) < threshold n c d)) ^ draws n t ≤
          1 - singleProb (2 ^ n) (weight n s) (block n c)
          (fun j ↦ ∃ d : ℝ, 1 < d ∧ (j : ℝ) < threshold n c d) :=
        pow_le_of_le_one hb.1 (hb.2.trans hWL1) (by omega)
      have hratio : (weight n s : ℝ) / ((2 ^ n : ℕ) : ℝ) ≤ (2 : ℝ) ^ (-((n : ℝ) ^ s)) := by
        have hfl : (weight n s : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) ^ s) :=
          Nat.floor_le (Real.rpow_nonneg (by norm_num) _)
        have hcast : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ (n : ℝ) := by
          rw [Real.rpow_natCast]; norm_cast
        calc
          (weight n s : ℝ) / ((2 ^ n : ℕ) : ℝ)
              ≤ (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) ^ s) / (2 : ℝ) ^ (n : ℝ) := by
                rw [hcast]
                exact div_le_div_of_nonneg_right hfl (Real.rpow_nonneg (by norm_num) _)
          _ = (2 : ℝ) ^ (-((n : ℝ) ^ s)) := by
                rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
                congr 1
                ring
      exact hpow_le.trans (hb.2.trans hratio)
  have hmain : Tendsto (fun n : ℕ ↦ 1 - (1 - singleProb (2 ^ n) (weight n s) (block n c)
      (fun j ↦ ∃ d : ℝ, 1 < d ∧ (j : ℝ) < threshold n c d)) ^ draws n t) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hzero
  simpa [anyProb] using hmain
