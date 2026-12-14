import OMAReductions.R_arxiv_2312_01319_R1
import Mathlib.Analysis.SpecificLimits.Basic

-- Proof of step arxiv-2312.01319.R1.H1 (Falconer 1984 / Eigen 1985):
-- Every set of reals containing a sub-exponential convergent sequence fails to
-- embed affinely into a positive-measure periodic-excision subset of [0, 1].
-- Credit: @dynamicwebpaige

theorem OMA.solution : OMA.R_arxiv_2312_01319_R1.H1 := by
  classical
  intro A ⟨L, x, hxA, hxne, hxtend, hratio⟩
  let ε : ℕ → ℝ := fun k => (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k => by
    dsimp only [ε]
    positivity
  have hε_le : ∀ k : ℕ, ε k ≤ 1 / 4 := fun k => by
    dsimp only [ε]
    have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hε_tsum : ∑' k : ℕ, ENNReal.ofReal (ε k) = ENNReal.ofReal (1 / 2 : ℝ) := by
    have hgeom : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ k) 2 := by
      have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)
      rwa [show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num] at h
    have hε_sum : HasSum ε (1 / 2 : ℝ) := by
      have h := hgeom.mul_left (1 / 4 : ℝ)
      rwa [show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num] at h
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => le_of_lt (hε_pos k)) hε_sum.summable,
      hε_sum.tsum_eq]
  have hN_exists : ∀ k : ℕ, ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n →
      |x (n + 1) - x n| ≤ (ε k / 8) * |x n - L| := by
    intro k
    have hε8 : 0 < ε k / 8 := by linarith [hε_pos k]
    obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hratio) (ε k / 8) hε8
    refine ⟨N0, fun n hn => ?_⟩
    have hdist := hN0 n hn
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (abs_nonneg _) (abs_nonneg _))] at hdist
    have hden : 0 < |x n - L| := abs_pos.mpr (sub_ne_zero.mpr (hxne n))
    exact (div_le_iff₀ hden).mp (le_of_lt hdist)
  choose N hN using hN_exists
  let M : ℕ → ℕ := fun k => Nat.ceil (((k : ℝ) + 1) / |x (N k) - L|) + 1
  have hM_pos : ∀ k : ℕ, (0 : ℝ) < (M k : ℝ) := fun k => by
    dsimp only [M]
    positivity
  have hM_bound : ∀ k : ℕ, ((k : ℝ) + 1) / (M k : ℝ) ≤ |x (N k) - L| := by
    intro k
    have hden : 0 < |x (N k) - L| := abs_pos.mpr (sub_ne_zero.mpr (hxne (N k)))
    have hceil : ((k : ℝ) + 1) / |x (N k) - L| ≤ (M k : ℝ) := by
      calc ((k : ℝ) + 1) / |x (N k) - L|
          ≤ (Nat.ceil (((k : ℝ) + 1) / |x (N k) - L|) : ℝ) := Nat.le_ceil _
        _ ≤ (M k : ℝ) := by
          dsimp only [M]
          push_cast
          linarith
    have hmul : (k : ℝ) + 1 ≤ (M k : ℝ) * |x (N k) - L| := by
      rwa [div_le_iff₀ hden] at hceil
    rw [div_le_iff₀ (hM_pos k)]
    linarith
  let U : ℕ → Set ℝ := fun k =>
    ⋃ j : ℤ, Set.Ioo ((j : ℝ) / (M k : ℝ)) (((j : ℝ) + ε k) / (M k : ℝ))
  let E : Set ℝ := Set.Icc (0 : ℝ) 1 \ ⋃ k : ℕ, U k
  have hU_meas : ∀ k : ℕ, MeasurableSet (U k) := fun k =>
    MeasurableSet.iUnion (fun _ => measurableSet_Ioo)
  have hE_meas : MeasurableSet E :=
    measurableSet_Icc.diff (MeasurableSet.iUnion hU_meas)
  have hsub_k : ∀ k : ℕ, Set.Icc (0 : ℝ) 1 ∩ U k ⊆
      ⋃ j : Fin (M k),
        Set.Ioo ((j.val : ℝ) / (M k : ℝ)) (((j.val : ℝ) + ε k) / (M k : ℝ)) := by
    intro k z hz
    rcases hz with ⟨⟨hz0, hz1⟩, hzU⟩
    rcases Set.mem_iUnion.mp hzU with ⟨j, hj1, hj2⟩
    have hm : (0 : ℝ) < (M k : ℝ) := hM_pos k
    have hlt_add : (0 : ℝ) < ((j : ℝ) + ε k) / (M k : ℝ) := lt_of_le_of_lt hz0 hj2
    have hpos_num : (0 : ℝ) < (j : ℝ) + ε k := (div_pos_iff_of_pos_right hm).mp hlt_add
    have hj_gt : (-1 : ℝ) < (j : ℝ) := by linarith [hε_le k]
    have hj_nonneg : (0 : ℤ) ≤ j := by
      have : (-1 : ℤ) < j := by exact_mod_cast hj_gt
      omega
    have hj_lt_real : (j : ℝ) / (M k : ℝ) < 1 := lt_of_lt_of_le hj1 hz1
    have hj_lt_m : (j : ℝ) < (M k : ℝ) := by
      have := (div_lt_iff₀ hm).mp hj_lt_real
      linarith
    have hj_lt_int : j < (M k : ℤ) := by exact_mod_cast hj_lt_m
    have hj_toNat_lt : j.toNat < M k := by omega
    have hj_cast : ((j.toNat : ℕ) : ℝ) = (j : ℝ) := by
      have h1 : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj_nonneg
      exact_mod_cast h1
    refine Set.mem_iUnion.mpr ⟨⟨j.toNat, hj_toNat_lt⟩, ?_, ?_⟩
    · simpa [hj_cast] using hj1
    · simpa [hj_cast] using hj2
  have hvol_k : ∀ k : ℕ,
      MeasureTheory.volume (Set.Icc (0 : ℝ) 1 ∩ U k) ≤ ENNReal.ofReal (ε k) := by
    intro k
    have hstep1 : MeasureTheory.volume (Set.Icc (0 : ℝ) 1 ∩ U k) ≤
        ∑' j : Fin (M k), MeasureTheory.volume
          (Set.Ioo ((j.val : ℝ) / (M k : ℝ)) (((j.val : ℝ) + ε k) / (M k : ℝ))) :=
      (MeasureTheory.measure_mono (hsub_k k)).trans (MeasureTheory.measure_iUnion_le _)
    have hterm : ∀ j : Fin (M k),
        MeasureTheory.volume
          (Set.Ioo ((j.val : ℝ) / (M k : ℝ)) (((j.val : ℝ) + ε k) / (M k : ℝ))) =
        ENNReal.ofReal (ε k / (M k : ℝ)) := by
      intro j
      rw [Real.volume_Ioo]
      congr 1
      ring
    have hsum : (∑' j : Fin (M k), MeasureTheory.volume
        (Set.Ioo ((j.val : ℝ) / (M k : ℝ)) (((j.val : ℝ) + ε k) / (M k : ℝ)))) =
        ENNReal.ofReal (ε k) := by
      simp_rw [hterm]
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        mul_div_cancel₀ _ (ne_of_gt (hM_pos k))]
    exact hstep1.trans_eq hsum
  have hvol_union : MeasureTheory.volume (Set.Icc (0 : ℝ) 1 ∩ ⋃ k : ℕ, U k) ≤
      ENNReal.ofReal (1 / 2 : ℝ) := by
    calc MeasureTheory.volume (Set.Icc (0 : ℝ) 1 ∩ ⋃ k : ℕ, U k)
        = MeasureTheory.volume (⋃ k : ℕ, Set.Icc (0 : ℝ) 1 ∩ U k) := by rw [Set.inter_iUnion]
      _ ≤ ∑' k : ℕ, MeasureTheory.volume (Set.Icc (0 : ℝ) 1 ∩ U k) :=
          MeasureTheory.measure_iUnion_le _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (ε k) := ENNReal.tsum_le_tsum hvol_k
      _ = ENNReal.ofReal (1 / 2 : ℝ) := hε_tsum
  have hE_pos : 0 < MeasureTheory.volume E := by
    rw [pos_iff_ne_zero]
    intro hzero
    have hcov : Set.Icc (0 : ℝ) 1 ⊆ E ∪ (Set.Icc (0 : ℝ) 1 ∩ ⋃ k : ℕ, U k) := by
      intro z hz
      by_cases hzU : z ∈ ⋃ k : ℕ, U k
      · exact Or.inr ⟨hz, hzU⟩
      · exact Or.inl ⟨hz, hzU⟩
    have hle1 : (1 : ENNReal) ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
      calc (1 : ENNReal)
          = MeasureTheory.volume (Set.Icc (0 : ℝ) 1) := by
              rw [Real.volume_Icc]
              norm_num
        _ ≤ MeasureTheory.volume (E ∪ (Set.Icc (0 : ℝ) 1 ∩ ⋃ k : ℕ, U k)) :=
              MeasureTheory.measure_mono hcov
        _ ≤ MeasureTheory.volume E + MeasureTheory.volume (Set.Icc (0 : ℝ) 1 ∩ ⋃ k : ℕ, U k) :=
              MeasureTheory.measure_union_le _ _
        _ ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
              rw [hzero, zero_add]
              exact hvol_union
    have hlt1 : ENNReal.ofReal (1 / 2 : ℝ) < (1 : ENNReal) := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    exact not_le_of_gt hlt1 hle1
  refine ⟨E, hE_meas, hE_pos, ?_⟩
  intro c d hd hsub
  let y : ℕ → ℝ := fun n => c + d * x n
  let yinf : ℝ := c + d * L
  have hy_notU : ∀ n k : ℕ, y n ∉ U k := by
    intro n k hmem
    have hyE : y n ∈ E := hsub ⟨x n, hxA n, rfl⟩
    exact hyE.2 (Set.mem_iUnion.mpr ⟨k, hmem⟩)
  have hy_abs : ∀ n : ℕ, |y n - yinf| = |d| * |x n - L| := by
    intro n
    have h : y n - yinf = d * (x n - L) := by
      dsimp only [y, yinf]
      ring
    rw [h, abs_mul]
  have hy_step : ∀ k n : ℕ, N k ≤ n → |y (n + 1) - y n| ≤ (ε k / 8) * |y n - yinf| := by
    intro k n hn
    have h : y (n + 1) - y n = d * (x (n + 1) - x n) := by
      dsimp only [y]
      ring
    rw [h, abs_mul, hy_abs n]
    have h1 := mul_le_mul_of_nonneg_left (hN k n hn) (abs_nonneg d)
    linarith
  have hy_tend : Filter.Tendsto y Filter.atTop (nhds yinf) :=
    (hxtend.const_mul d).const_add c
  have hd_pos : 0 < |d| := abs_pos.mpr hd
  let k : ℕ := Nat.ceil ((4 : ℝ) / |d|)
  have hk_mul : (4 : ℝ) ≤ |d| * ((k : ℝ) + 1) := by
    have h1 : (4 : ℝ) / |d| ≤ (k : ℝ) := Nat.le_ceil _
    have h2 : (4 : ℝ) ≤ (k : ℝ) * |d| := (div_le_iff₀ hd_pos).mp h1
    nlinarith
  let m : ℝ := (M k : ℝ)
  have hm : 0 < m := hM_pos k
  have hstart : 4 / m ≤ |y (N k) - yinf| := by
    rw [hy_abs (N k)]
    have h1 : 4 / m ≤ |d| * (((k : ℝ) + 1) / m) := by
      have : 4 / m ≤ (|d| * ((k : ℝ) + 1)) / m :=
        div_le_div_of_nonneg_right hk_mul (le_of_lt hm)
      linarith [mul_div_assoc |d| ((k : ℝ) + 1) m]
    have h2 : |d| * (((k : ℝ) + 1) / m) ≤ |d| * |x (N k) - L| :=
      mul_le_mul_of_nonneg_left (hM_bound k) (abs_nonneg d)
    exact h1.trans h2
  have hy_ne_start : y (N k) ≠ yinf := by
    intro heq
    have : 4 / m ≤ 0 := by simpa [heq] using hstart
    have hpos4 : 0 < 4 / m := by positivity
    linarith
  rcases lt_or_gt_of_ne hy_ne_start with hlt | hgt
  · -- Case y (N k) < yinf: sequence stays strictly below yinf for all n >= N k
    have hbelow : ∀ r : ℕ, y (N k + r) < yinf := by
      intro r
      induction r with
      | zero => simpa using hlt
      | succ r ih =>
        have hst := hy_step k (N k + r) (Nat.le_add_right (N k) r)
        have habs : |y (N k + r) - yinf| = yinf - y (N k + r) := by
          rw [abs_of_neg (sub_neg.mpr ih)]
          ring
        rw [habs] at hst
        have hup : y (N k + (r + 1)) - y (N k + r) ≤ |y (N k + r + 1) - y (N k + r)| := by
          simpa [Nat.add_assoc] using le_abs_self (y (N k + r + 1) - y (N k + r))
        have hε_small : ε k / 8 ≤ 1 / 32 := by linarith [hε_le k]
        nlinarith
    have hbelow_ge : ∀ n : ℕ, N k ≤ n → y n < yinf := by
      intro n hn
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
      exact hbelow r
    have hdist_start : 4 / m ≤ yinf - y (N k) := by
      have habs : |y (N k) - yinf| = yinf - y (N k) := by
        rw [abs_of_neg (sub_neg.mpr hlt)]
        ring
      rwa [habs] at hstart
    let j : ℤ := ⌊m * yinf⌋ - 2
    have hj_cast : (j : ℝ) = (⌊m * yinf⌋ : ℝ) - 2 := by
      dsimp only [j]
      push_cast
      ring
    have hj_lo : yinf - 3 / m < (j : ℝ) / m := by
      have hfl := Int.lt_floor_add_one (m * yinf)
      have hnum : m * yinf - 3 < (j : ℝ) := by linarith
      have hdiv : (m * yinf - 3) / m < (j : ℝ) / m := div_lt_div_of_pos_right hnum hm
      have hsimp : (m * yinf - 3) / m = yinf - 3 / m := by field_simp
      linarith
    have hj_hi : (j : ℝ) / m ≤ yinf - 2 / m := by
      have hfl := Int.floor_le (m * yinf)
      have hnum : (j : ℝ) ≤ m * yinf - 2 := by linarith
      have hdiv : (j : ℝ) / m ≤ (m * yinf - 2) / m :=
        div_le_div_of_nonneg_right hnum (le_of_lt hm)
      have hsimp : (m * yinf - 2) / m = yinf - 2 / m := by field_simp
      linarith
    have hj_lt_yinf : (j : ℝ) / m < yinf := by
      have : 0 < 2 / m := by positivity
      linarith
    have hev : ∀ᶠ n in Filter.atTop, (j : ℝ) / m < y n :=
      (tendsto_order.mp hy_tend).1 ((j : ℝ) / m) hj_lt_yinf
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
    have hyN_le : y (N k) ≤ (j : ℝ) / m := by
      have h34 : 3 / m < 4 / m := div_lt_div_of_pos_right (by norm_num) hm
      linarith
    have hNK : N k < K := by
      by_contra hnot
      have hlt' := hK (N k) (by omega)
      linarith
    let S : Finset ℕ := (Finset.Icc (N k) K).filter (fun n => y n ≤ (j : ℝ) / m)
    have hSne : S.Nonempty := by
      refine ⟨N k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, le_of_lt hNK⟩, hyN_le⟩⟩
    let n0 : ℕ := S.max' hSne
    have hn0_mem : n0 ∈ S := Finset.max'_mem S hSne
    have hn0_ge : N k ≤ n0 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn0_mem).1).1
    have hn0_le : y n0 ≤ (j : ℝ) / m := (Finset.mem_filter.mp hn0_mem).2
    have hn0_next : (j : ℝ) / m < y (n0 + 1) := by
      by_contra hnot
      have hnot' : y (n0 + 1) ≤ (j : ℝ) / m := not_lt.mp hnot
      have hltK : n0 + 1 < K := by
        by_contra hge
        have := hK (n0 + 1) (by omega)
        linarith
      have hmem1 : n0 + 1 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_of_lt hltK⟩, hnot'⟩
      have hle_max : n0 + 1 ≤ n0 := Finset.le_max' S (n0 + 1) hmem1
      omega
    have hn0_below : y n0 < yinf := hbelow_ge n0 hn0_ge
    have hstep0 : y (n0 + 1) - y n0 ≤ (ε k / 8) * (yinf - y n0) := by
      have hst := hy_step k n0 hn0_ge
      have habs : |y n0 - yinf| = yinf - y n0 := by
        rw [abs_of_neg (sub_neg.mpr hn0_below)]
        ring
      rw [habs] at hst
      exact (le_abs_self _).trans hst
    have hclose : yinf - y n0 ≤ 4 / m := by
      by_contra hfar
      have hfar' : 4 / m < yinf - y n0 := not_le.mp hfar
      have hε_small : ε k / 8 ≤ 1 / 32 := by linarith [hε_le k]
      have h1 : yinf - y (n0 + 1) ≥ (1 - ε k / 8) * (yinf - y n0) := by linarith
      have h2 : (1 - ε k / 8) * (yinf - y n0) ≥ (31 / 32 : ℝ) * (yinf - y n0) := by nlinarith
      have h3 : (31 / 32 : ℝ) * (4 / m) > 3 / m := by
        have h31 : (31 / 32 : ℝ) * (4 / m) = (31 / 8 : ℝ) / m := by ring
        rw [h31]
        exact div_lt_div_of_pos_right (by norm_num) hm
      linarith
    have hjump : y (n0 + 1) - y n0 < ε k / m := by
      have h1 : (ε k / 8) * (yinf - y n0) ≤ (ε k / 8) * (4 / m) :=
        mul_le_mul_of_nonneg_left hclose (by linarith [hε_pos k])
      have h2 : (ε k / 8) * (4 / m) = (ε k / m) / 2 := by ring
      have h3 : 0 < ε k / m := div_pos (hε_pos k) hm
      linarith
    have hupper : y (n0 + 1) < ((j : ℝ) + ε k) / m := by
      have hsplit : ((j : ℝ) + ε k) / m = (j : ℝ) / m + ε k / m := by ring
      linarith
    exact hy_notU (n0 + 1) k (Set.mem_iUnion.mpr ⟨j, hn0_next, hupper⟩)
  · -- Case yinf < y (N k): sequence stays strictly above yinf for all n >= N k
    have habove : ∀ r : ℕ, yinf < y (N k + r) := by
      intro r
      induction r with
      | zero => simpa using hgt
      | succ r ih =>
        have hst := hy_step k (N k + r) (Nat.le_add_right (N k) r)
        have habs : |y (N k + r) - yinf| = y (N k + r) - yinf :=
          abs_of_pos (sub_pos.mpr ih)
        rw [habs] at hst
        have hdn : y (N k + r) - y (N k + (r + 1)) ≤ |y (N k + r + 1) - y (N k + r)| := by
          have : -(y (N k + r + 1) - y (N k + r)) ≤ |y (N k + r + 1) - y (N k + r)| :=
            neg_le_abs _
          simpa [Nat.add_assoc] using this
        have hε_small : ε k / 8 ≤ 1 / 32 := by linarith [hε_le k]
        nlinarith
    have habove_ge : ∀ n : ℕ, N k ≤ n → yinf < y n := by
      intro n hn
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
      exact habove r
    have hdist_start : 4 / m ≤ y (N k) - yinf := by
      have habs : |y (N k) - yinf| = y (N k) - yinf := abs_of_pos (sub_pos.mpr hgt)
      rwa [habs] at hstart
    let j : ℤ := ⌊m * yinf⌋ + 2
    have hj_cast : (j : ℝ) = (⌊m * yinf⌋ : ℝ) + 2 := by
      dsimp only [j]
      push_cast
      ring
    have hj_lo : yinf + 1 / m < (j : ℝ) / m := by
      have hfl := Int.lt_floor_add_one (m * yinf)
      have hnum : m * yinf + 1 < (j : ℝ) := by linarith
      have hdiv : (m * yinf + 1) / m < (j : ℝ) / m := div_lt_div_of_pos_right hnum hm
      have hsimp : (m * yinf + 1) / m = yinf + 1 / m := by field_simp
      linarith
    have hj_hi : (j : ℝ) / m ≤ yinf + 2 / m := by
      have hfl := Int.floor_le (m * yinf)
      have hnum : (j : ℝ) ≤ m * yinf + 2 := by linarith
      have hdiv : (j : ℝ) / m ≤ (m * yinf + 2) / m :=
        div_le_div_of_nonneg_right hnum (le_of_lt hm)
      have hsimp : (m * yinf + 2) / m = yinf + 2 / m := by field_simp
      linarith
    have hje_hi : ((j : ℝ) + ε k) / m ≤ yinf + (9 / 4 : ℝ) / m := by
      have hsplit : ((j : ℝ) + ε k) / m = (j : ℝ) / m + ε k / m := by ring
      have hεm : ε k / m ≤ (1 / 4 : ℝ) / m := div_le_div_of_nonneg_right (hε_le k) (le_of_lt hm)
      have h2 : yinf + 2 / m + (1 / 4 : ℝ) / m = yinf + (9 / 4 : ℝ) / m := by ring
      linarith
    have hje_gt_yinf : yinf < ((j : ℝ) + ε k) / m := by
      have hsplit : ((j : ℝ) + ε k) / m = (j : ℝ) / m + ε k / m := by ring
      have h1 : 0 < 1 / m := by positivity
      have h2 : 0 < ε k / m := div_pos (hε_pos k) hm
      linarith
    have hev : ∀ᶠ n in Filter.atTop, y n < ((j : ℝ) + ε k) / m :=
      (tendsto_order.mp hy_tend).2 (((j : ℝ) + ε k) / m) hje_gt_yinf
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
    have hyN_ge : ((j : ℝ) + ε k) / m ≤ y (N k) := by
      have h94 : (9 / 4 : ℝ) / m < 4 / m := div_lt_div_of_pos_right (by norm_num) hm
      linarith
    have hNK : N k < K := by
      by_contra hnot
      have hlt' := hK (N k) (by omega)
      linarith
    let S : Finset ℕ := (Finset.Icc (N k) K).filter (fun n => ((j : ℝ) + ε k) / m ≤ y n)
    have hSne : S.Nonempty := by
      refine ⟨N k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, le_of_lt hNK⟩, hyN_ge⟩⟩
    let n0 : ℕ := S.max' hSne
    have hn0_mem : n0 ∈ S := Finset.max'_mem S hSne
    have hn0_ge : N k ≤ n0 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn0_mem).1).1
    have hn0_hi : ((j : ℝ) + ε k) / m ≤ y n0 := (Finset.mem_filter.mp hn0_mem).2
    have hn0_next : y (n0 + 1) < ((j : ℝ) + ε k) / m := by
      by_contra hnot
      have hnot' : ((j : ℝ) + ε k) / m ≤ y (n0 + 1) := not_lt.mp hnot
      have hltK : n0 + 1 < K := by
        by_contra hge
        have := hK (n0 + 1) (by omega)
        linarith
      have hmem1 : n0 + 1 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_of_lt hltK⟩, hnot'⟩
      have hle_max : n0 + 1 ≤ n0 := Finset.le_max' S (n0 + 1) hmem1
      omega
    have hn0_above : yinf < y n0 := habove_ge n0 hn0_ge
    have hstep0 : y n0 - y (n0 + 1) ≤ (ε k / 8) * (y n0 - yinf) := by
      have hst := hy_step k n0 hn0_ge
      have habs : |y n0 - yinf| = y n0 - yinf := abs_of_pos (sub_pos.mpr hn0_above)
      rw [habs] at hst
      have hdn : y n0 - y (n0 + 1) ≤ |y (n0 + 1) - y n0| := by
        have := neg_le_abs (y (n0 + 1) - y n0)
        linarith
      exact hdn.trans hst
    have hclose : y n0 - yinf ≤ 4 / m := by
      by_contra hfar
      have hfar' : 4 / m < y n0 - yinf := not_le.mp hfar
      have hε_small : ε k / 8 ≤ 1 / 32 := by linarith [hε_le k]
      have h1 : y (n0 + 1) - yinf ≥ (1 - ε k / 8) * (y n0 - yinf) := by linarith
      have h2 : (1 - ε k / 8) * (y n0 - yinf) ≥ (31 / 32 : ℝ) * (y n0 - yinf) := by nlinarith
      have h3 : (31 / 32 : ℝ) * (4 / m) > (9 / 4 : ℝ) / m := by
        have h31 : (31 / 32 : ℝ) * (4 / m) = (31 / 8 : ℝ) / m := by ring
        rw [h31]
        exact div_lt_div_of_pos_right (by norm_num) hm
      linarith
    have hjump : y n0 - y (n0 + 1) < ε k / m := by
      have h1 : (ε k / 8) * (y n0 - yinf) ≤ (ε k / 8) * (4 / m) :=
        mul_le_mul_of_nonneg_left hclose (by linarith [hε_pos k])
      have h2 : (ε k / 8) * (4 / m) = (ε k / m) / 2 := by ring
      have h3 : 0 < ε k / m := div_pos (hε_pos k) hm
      linarith
    have hlower : (j : ℝ) / m < y (n0 + 1) := by
      have hsplit : ((j : ℝ) + ε k) / m = (j : ℝ) / m + ε k / m := by ring
      linarith
    exact hy_notU (n0 + 1) k (Set.mem_iUnion.mpr ⟨j, hlower, hn0_next⟩)
