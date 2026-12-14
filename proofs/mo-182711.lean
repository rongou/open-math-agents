import OMAStatements.S_mo_182711

open Filter Topology Finset

namespace OMA.S_mo_182711_Proof

private lemma sum_intervalIntegral_grid {F : ℝ → ℝ} {a b h : ℝ} {k0 N : ℕ}
    (hk0 : k0 ≤ N) (hF : ContinuousOn F (Set.Icc a b))
    (ha : a ≤ (k0 : ℝ) * h) (hb : (N : ℝ) * h ≤ b) (hh : 0 ≤ h) :
    ∑ k ∈ Finset.Icc (k0 + 1) N, ∫ x in (((k - 1 : ℕ) : ℝ) * h)..((k : ℝ) * h), F x =
      ∫ x in ((k0 : ℝ) * h)..((N : ℝ) * h), F x := by
  induction N with
  | zero =>
    have hk00 : k0 = 0 := Nat.eq_zero_of_le_zero hk0
    subst hk00
    simp
  | succ n ih =>
    by_cases hle : k0 ≤ n
    · have hIcc : Finset.Icc (k0 + 1) (n + 1) = insert (n + 1) (Finset.Icc (k0 + 1) n) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hnb : (n : ℝ) * h ≤ b := by
        have : (n : ℝ) * h ≤ ((n + 1 : ℕ) : ℝ) * h := by
          gcongr
          exact_mod_cast Nat.le_succ n
        linarith
      rw [ih hle hnb, add_comm]
      have hsub1 : Set.uIcc ((k0 : ℝ) * h) ((n : ℝ) * h) ⊆ Set.Icc a b := by
        rw [Set.uIcc_of_le (by gcongr)]
        exact Set.Icc_subset_Icc ha hnb
      have hsub2 : Set.uIcc ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h) ⊆ Set.Icc a b := by
        rw [Set.uIcc_of_le (by gcongr; exact_mod_cast Nat.le_succ n)]
        have han : a ≤ (n : ℝ) * h := le_trans ha (by gcongr)
        exact Set.Icc_subset_Icc han hb
      have hi1 : IntervalIntegrable F MeasureTheory.volume ((k0 : ℝ) * h) ((n : ℝ) * h) :=
        (hF.mono hsub1).intervalIntegrable
      have hi2 : IntervalIntegrable F MeasureTheory.volume ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h) :=
        (hF.mono hsub2).intervalIntegrable
      simpa using intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    · have hk0n : k0 = n + 1 := by omega
      subst hk0n
      simp

private lemma riemann_sum_bound {F : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hF : ContinuousOn F (Set.Icc a b))
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x ∈ Set.Icc a b, |F x| ≤ M)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    (huc : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |x - y| ≤ δ → |F x - F y| ≤ ε)
    {N : ℕ} (hN : 0 < N) (hhδ : b / (N : ℝ) ≤ δ) (hhba : b / (N : ℝ) < b - a) :
    |(∑ k ∈ (Finset.Icc 1 N).filter (fun k : ℕ => a ≤ (k : ℝ) * (b / (N : ℝ))),
        F ((k : ℝ) * (b / (N : ℝ))) * (b / (N : ℝ))) -
      ∫ x in a..b, F x| ≤ 2 * M * (b / (N : ℝ)) + ε * (b - a) := by
  set h : ℝ := b / (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hbpos : 0 < b := lt_trans ha hab
  have hhpos : 0 < h := div_pos hbpos hNpos
  have hNh : (N : ℝ) * h = b := by
    dsimp [h]
    field_simp
  set S := (Finset.Icc 1 N).filter (fun k : ℕ => a ≤ (k : ℝ) * h)
  have hS_ne : S.Nonempty := by
    refine ⟨N, ?_⟩
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hN, le_rfl⟩, by rw [hNh]; exact le_of_lt hab⟩
  set k0 := S.min' hS_ne
  have hk0_mem : k0 ∈ S := Finset.min'_mem S hS_ne
  have hk0_ge1 : 1 ≤ k0 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk0_mem).1).1
  have hk0_leN : k0 ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk0_mem).1).2
  have hk0_ha : a ≤ (k0 : ℝ) * h := (Finset.mem_filter.mp hk0_mem).2
  have hk0_lt : (k0 : ℝ) * h < a + h := by
    by_cases h1 : k0 = 1
    · rw [h1]
      simp only [Nat.cast_one, one_mul]
      linarith
    · have hprev : k0 - 1 ∉ S := by
        intro hm
        have := Finset.min'_le S (k0 - 1) hm
        omega
      simp only [S, Finset.mem_filter, Finset.mem_Icc, not_and, not_le] at hprev
      have hlt : ((k0 - 1 : ℕ) : ℝ) * h < a := hprev ⟨by omega, by omega⟩
      have hcast : ((k0 - 1 : ℕ) : ℝ) = (k0 : ℝ) - 1 := by
        rw [Nat.cast_sub hk0_ge1, Nat.cast_one]
      rw [hcast] at hlt
      linarith
  have hS_eq : S = Finset.Icc k0 N := by
    ext k
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · intro hk
      exact ⟨Finset.min'_le S k (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hk.1, hk.2⟩), hk.1.2⟩
    · intro hk
      refine ⟨⟨le_trans hk0_ge1 hk.1, hk.2⟩, le_trans hk0_ha ?_⟩
      gcongr
      exact_mod_cast hk.1
  have hIcc_split : Finset.Icc k0 N = insert k0 (Finset.Icc (k0 + 1) N) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hS_eq, hIcc_split, Finset.sum_insert (by simp)]
  have hint_split : ∫ x in a..b, F x =
      (∫ x in a..((k0 : ℝ) * h), F x) + (∫ x in ((k0 : ℝ) * h)..b, F x) := by
    have hsub1 : Set.uIcc a ((k0 : ℝ) * h) ⊆ Set.Icc a b := by
      rw [Set.uIcc_of_le hk0_ha]
      exact Set.Icc_subset_Icc le_rfl (by rw [← hNh]; gcongr)
    have hsub2 : Set.uIcc ((k0 : ℝ) * h) b ⊆ Set.Icc a b := by
      rw [Set.uIcc_of_le (by rw [← hNh]; gcongr)]
      exact Set.Icc_subset_Icc hk0_ha le_rfl
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hF.mono hsub1).intervalIntegrable (hF.mono hsub2).intervalIntegrable).symm
  rw [hint_split, ← hNh, ← sum_intervalIntegral_grid hk0_leN hF hk0_ha (by rw [hNh]) (le_of_lt hhpos)]
  have hrearr :
      F ((k0 : ℝ) * h) * h + ∑ k ∈ Finset.Icc (k0 + 1) N, F ((k : ℝ) * h) * h -
        ((∫ x in a..((k0 : ℝ) * h), F x) +
          ∑ k ∈ Finset.Icc (k0 + 1) N, ∫ x in (((k - 1 : ℕ) : ℝ) * h)..((k : ℝ) * h), F x) =
      (F ((k0 : ℝ) * h) * h - ∫ x in a..((k0 : ℝ) * h), F x) +
        ∑ k ∈ Finset.Icc (k0 + 1) N,
          (F ((k : ℝ) * h) * h - ∫ x in (((k - 1 : ℕ) : ℝ) * h)..((k : ℝ) * h), F x) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [hrearr]
  calc
    |(F ((k0 : ℝ) * h) * h - ∫ x in a..((k0 : ℝ) * h), F x) +
        ∑ k ∈ Finset.Icc (k0 + 1) N,
          (F ((k : ℝ) * h) * h - ∫ x in (((k - 1 : ℕ) : ℝ) * h)..((k : ℝ) * h), F x)|
      ≤ |F ((k0 : ℝ) * h) * h - ∫ x in a..((k0 : ℝ) * h), F x| +
        |∑ k ∈ Finset.Icc (k0 + 1) N,
          (F ((k : ℝ) * h) * h - ∫ x in (((k - 1 : ℕ) : ℝ) * h)..((k : ℝ) * h), F x)| :=
      abs_add_le _ _
    _ ≤ (|F ((k0 : ℝ) * h) * h| + |∫ x in a..((k0 : ℝ) * h), F x|) +
        ∑ k ∈ Finset.Icc (k0 + 1) N,
          |F ((k : ℝ) * h) * h - ∫ x in (((k - 1 : ℕ) : ℝ) * h)..((k : ℝ) * h), F x| := by
      gcongr
      · exact abs_sub _ _
      · exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (M * h + M * h) + ∑ k ∈ Finset.Icc (k0 + 1) N, ε * h := by
      gcongr with k hk
      · rw [abs_mul, abs_of_pos hhpos]
        have hk0_memIcc : (k0 : ℝ) * h ∈ Set.Icc a b :=
          ⟨hk0_ha, by rw [← hNh]; gcongr⟩
        exact mul_le_mul_of_nonneg_right (hM _ hk0_memIcc) (le_of_lt hhpos)
      · have hnorm : ‖∫ x in a..((k0 : ℝ) * h), F x‖ ≤ M * |(k0 : ℝ) * h - a| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro x hx
          rw [Set.uIoc_of_le hk0_ha] at hx
          have hxIcc : x ∈ Set.Icc a b :=
            ⟨le_of_lt hx.1, le_trans hx.2 (by rw [← hNh]; gcongr)⟩
          simpa [Real.norm_eq_abs] using hM x hxIcc
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hk0_ha)] at hnorm
        exact le_trans hnorm (mul_le_mul_of_nonneg_left (by linarith) hM0)
      · simp only [Finset.mem_Icc] at hk
        have hk_ge1 : 1 ≤ k := by omega
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub hk_ge1, Nat.cast_one]
        have hlen : (k : ℝ) * h - ((k - 1 : ℕ) : ℝ) * h = h := by
          rw [hcast]; ring
        have hconst : F ((k : ℝ) * h) * h =
            ∫ _ in (((k - 1 : ℕ) : ℝ) * h)..((k : ℝ) * h), F ((k : ℝ) * h) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hlen, mul_comm]
        rw [hconst]
        have hle_grid : ((k - 1 : ℕ) : ℝ) * h ≤ (k : ℝ) * h := by
          rw [hcast]; nlinarith
        have hsub : Set.uIcc (((k - 1 : ℕ) : ℝ) * h) ((k : ℝ) * h) ⊆ Set.Icc a b := by
          rw [Set.uIcc_of_le hle_grid]
          have h1 : a ≤ ((k - 1 : ℕ) : ℝ) * h := by
            have : k0 ≤ k - 1 := by omega
            exact le_trans hk0_ha (by gcongr)
          have h2 : (k : ℝ) * h ≤ b := by
            rw [← hNh]; gcongr; exact hk.2
          exact Set.Icc_subset_Icc h1 h2
        rw [← intervalIntegral.integral_sub intervalIntegrable_const (hF.mono hsub).intervalIntegrable]
        have hnorm : ‖∫ x in (((k - 1 : ℕ) : ℝ) * h)..((k : ℝ) * h), (F ((k : ℝ) * h) - F x)‖ ≤
            ε * |(k : ℝ) * h - ((k - 1 : ℕ) : ℝ) * h| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro x hx
          rw [Set.uIoc_of_le hle_grid] at hx
          have hxIcc : x ∈ Set.Icc a b := hsub (by
            rw [Set.uIcc_of_le hle_grid]
            exact ⟨le_of_lt hx.1, hx.2⟩)
          have hkhIcc : (k : ℝ) * h ∈ Set.Icc a b := hsub (by
            rw [Set.uIcc_of_le hle_grid]
            exact ⟨hle_grid, le_rfl⟩)
          have hdist : |(k : ℝ) * h - x| ≤ δ := by
            rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]
            linarith [hx.1, hlen, hhδ]
          simpa [Real.norm_eq_abs] using huc _ hkhIcc x hxIcc hdist
        rw [Real.norm_eq_abs, hlen, abs_of_pos hhpos] at hnorm
        exact hnorm
    _ ≤ 2 * M * h + ε * ((N : ℝ) * h - a) := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hcard : ((N + 1 - (k0 + 1) : ℕ) : ℝ) * h ≤ (N : ℝ) * h - a := by
        have hsub : N + 1 - (k0 + 1) = N - k0 := by omega
        rw [hsub, Nat.cast_sub hk0_leN, sub_mul]
        linarith
      nlinarith

private lemma riemann_sum_tendsto {F : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hF : ContinuousOn F (Set.Icc a b)) :
    Tendsto (fun N : ℕ =>
      ∑ k ∈ (Finset.Icc 1 N).filter (fun k : ℕ => a ≤ (k : ℝ) * (b / (N : ℝ))),
        F ((k : ℝ) * (b / (N : ℝ))) * (b / (N : ℝ)))
      atTop (nhds (∫ x in a..b, F x)) := by
  have hbpos : 0 < b := lt_trans ha hab
  have hcomp : IsCompact (Set.Icc a b) := isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hF
  set M' := max M 0
  have hM'0 : 0 ≤ M' := le_max_right M 0
  have hM' : ∀ x ∈ Set.Icc a b, |F x| ≤ M' := fun x hx =>
    le_trans (by simpa [Real.norm_eq_abs] using hM x hx) (le_max_left M 0)
  have huc_on : UniformContinuousOn F (Set.Icc a b) := hcomp.uniformContinuousOn_of_continuous hF
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / (2 * (b - a)) := div_pos hε (by linarith)
  rw [Metric.uniformContinuousOn_iff] at huc_on
  obtain ⟨δ, hδpos, hδ⟩ := huc_on (ε / (2 * (b - a))) hε2
  have hdiv_tendsto : Tendsto (fun N : ℕ => b / (N : ℝ)) atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat b
  have hbound_h : ∀ᶠ N : ℕ in atTop,
      0 < N ∧ b / (N : ℝ) ≤ δ / 2 ∧ b / (N : ℝ) < b - a ∧
      2 * M' * (b / (N : ℝ)) < ε / 2 := by
    have h1 : ∀ᶠ N : ℕ in atTop, 0 < N := eventually_atTop.mpr ⟨1, fun n hn => hn⟩
    have h2 : ∀ᶠ N : ℕ in atTop, b / (N : ℝ) < δ / 2 :=
      hdiv_tendsto.eventually (gt_mem_nhds (half_pos hδpos))
    have h3 : ∀ᶠ N : ℕ in atTop, b / (N : ℝ) < b - a :=
      hdiv_tendsto.eventually (gt_mem_nhds (sub_pos.mpr hab))
    have h4 : ∀ᶠ N : ℕ in atTop, 2 * M' * (b / (N : ℝ)) < ε / 2 := by
      have ht : Tendsto (fun N : ℕ => 2 * M' * (b / (N : ℝ))) atTop (nhds (2 * M' * 0)) :=
        tendsto_const_nhds.mul hdiv_tendsto
      rw [mul_zero] at ht
      exact ht.eventually (gt_mem_nhds (half_pos hε))
    filter_upwards [h1, h2, h3, h4] with N h1 h2 h3 h4
    exact ⟨h1, le_of_lt h2, h3, h4⟩
  rw [eventually_atTop] at hbound_h
  obtain ⟨N0, hN0⟩ := hbound_h
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨hNpos, hhδ, hhba, hMh⟩ := hN0 N hN
  rw [Real.dist_eq]
  have hbd := riemann_sum_bound ha hab hF hM'0 hM' (le_of_lt hε2) (half_pos hδpos)
    (fun x hx y hy hxy => le_of_lt (hδ x hx y hy (by rw [Real.dist_eq]; linarith)))
    hNpos hhδ hhba
  have hmul : ε / (2 * (b - a)) * (b - a) = ε / 2 := by
    have hba_ne : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
    field_simp
  linarith

private lemma riemann_sum_2d_tendsto {f g : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) :
    Tendsto (fun N : ℕ =>
      ∑ k ∈ (Finset.Icc 1 N).filter (fun k : ℕ => a ≤ (k : ℝ) * (b / (N : ℝ))),
        ∑ l ∈ (Finset.Icc 1 N).filter (fun l : ℕ => a ≤ (l : ℝ) * (b / (N : ℝ))),
          (f ((k : ℝ) * (b / (N : ℝ))) * g ((l : ℝ) * (b / (N : ℝ)))) /
            (Real.pi * ((k : ℝ) * (b / (N : ℝ)) + (l : ℝ) * (b / (N : ℝ)))) *
            (b / (N : ℝ)) ^ 2)
      atTop (nhds (∫ x in a..b, ∫ y in a..b, (f x * g y) / (Real.pi * (x + y)))) := by
  set K : ℝ × ℝ → ℝ := fun p => (f p.1 * g p.2) / (Real.pi * (p.1 + p.2))
  have hK : ContinuousOn K (Set.Icc a b ×ˢ Set.Icc a b) := by
    refine ((hf.comp continuousOn_fst (fun p hp => hp.1)).mul
      (hg.comp continuousOn_snd (fun p hp => hp.2))).div ?_ ?_
    · exact continuousOn_const.mul (continuousOn_fst.add continuousOn_snd)
    · intro p hp
      have hpos : 0 < p.1 + p.2 := add_pos (lt_of_lt_of_le ha hp.1.1) (lt_of_lt_of_le ha hp.2.1)
      exact mul_ne_zero (ne_of_gt Real.pi_pos) (ne_of_gt hpos)
  have hcomp : IsCompact (Set.Icc a b ×ˢ Set.Icc a b) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hK
  set M' := max M 0
  have hM'0 : 0 ≤ M' := le_max_right M 0
  have hM' : ∀ p ∈ Set.Icc a b ×ˢ Set.Icc a b, |K p| ≤ M' := fun p hp =>
    le_trans (by simpa [Real.norm_eq_abs] using hM p hp) (le_max_left M 0)
  have huc_K : UniformContinuousOn K (Set.Icc a b ×ˢ Set.Icc a b) :=
    hcomp.uniformContinuousOn_of_continuous hK
  -- First, x ↦ ∫ y in a..b, K (x, y) is continuous on [a, b]
  have hG : ContinuousOn (fun x => ∫ y in a..b, K (x, y)) (Set.Icc a b) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    have hε' : 0 < ε / (2 * (b - a)) := div_pos hε (by linarith)
    rw [Metric.uniformContinuousOn_iff] at huc_K
    obtain ⟨δ, hδpos, hδ⟩ := huc_K (ε / (2 * (b - a))) hε'
    refine ⟨δ, hδpos, fun x' hx' hxx' => ?_⟩
    rw [Real.dist_eq]
    have hi1 : IntervalIntegrable (fun y => K (x', y)) MeasureTheory.volume a b := by
      have hc : ContinuousOn (fun y => K (x', y)) (Set.Icc a b) :=
        hK.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hx', hy⟩)
      exact (hc.mono (by rw [Set.uIcc_of_le (le_of_lt hab)])).intervalIntegrable
    have hi2 : IntervalIntegrable (fun y => K (x, y)) MeasureTheory.volume a b := by
      have hc : ContinuousOn (fun y => K (x, y)) (Set.Icc a b) :=
        hK.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hx, hy⟩)
      exact (hc.mono (by rw [Set.uIcc_of_le (le_of_lt hab)])).intervalIntegrable
    rw [← intervalIntegral.integral_sub hi1 hi2]
    have hnorm : ‖∫ y in a..b, (K (x', y) - K (x, y))‖ ≤ (ε / (2 * (b - a))) * |b - a| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro y hy
      rw [Set.uIoc_of_le (le_of_lt hab)] at hy
      have hyIcc : y ∈ Set.Icc a b := ⟨le_of_lt hy.1, hy.2⟩
      have hdist : dist (x', y) (x, y) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact hxx'
      simpa [Real.norm_eq_abs, Real.dist_eq] using le_of_lt (hδ (x', y) ⟨hx', hyIcc⟩ (x, y) ⟨hx, hyIcc⟩ hdist)
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hab)] at hnorm
    have hmul : ε / (2 * (b - a)) * (b - a) = ε / 2 := by
      have hne : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
      field_simp
    linarith
  have h1d := riemann_sum_tendsto ha hab hG
  -- Now compare the 2D Riemann sum with the 1D Riemann sum of G
  rw [Metric.tendsto_atTop] at h1d ⊢
  intro ε hε
  obtain ⟨N1, hN1⟩ := h1d (ε / 2) (half_pos hε)
  have hbpos : 0 < b := lt_trans ha hab
  have hε2 : 0 < ε / (4 * b * (b - a)) := div_pos hε (by positivity [sub_pos.mpr hab])
  rw [Metric.uniformContinuousOn_iff] at huc_K
  obtain ⟨δ, hδpos, hδ⟩ := huc_K (ε / (4 * b * (b - a))) hε2
  have hdiv_tendsto : Tendsto (fun N : ℕ => b / (N : ℝ)) atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat b
  have hbound_h : ∀ᶠ N : ℕ in atTop,
      0 < N ∧ b / (N : ℝ) ≤ δ / 2 ∧ b / (N : ℝ) < b - a ∧
      b * (2 * M' * (b / (N : ℝ))) < ε / 4 := by
    have h1 : ∀ᶠ N : ℕ in atTop, 0 < N := eventually_atTop.mpr ⟨1, fun n hn => hn⟩
    have h2 : ∀ᶠ N : ℕ in atTop, b / (N : ℝ) < δ / 2 :=
      hdiv_tendsto.eventually (gt_mem_nhds (half_pos hδpos))
    have h3 : ∀ᶠ N : ℕ in atTop, b / (N : ℝ) < b - a :=
      hdiv_tendsto.eventually (gt_mem_nhds (sub_pos.mpr hab))
    have h4 : ∀ᶠ N : ℕ in atTop, b * (2 * M' * (b / (N : ℝ))) < ε / 4 := by
      have ht : Tendsto (fun N : ℕ => b * (2 * M' * (b / (N : ℝ)))) atTop (nhds (b * (2 * M' * 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.mul hdiv_tendsto)
      rw [mul_zero, mul_zero] at ht
      exact ht.eventually (gt_mem_nhds (by linarith))
    filter_upwards [h1, h2, h3, h4] with N h1 h2 h3 h4
    exact ⟨h1, le_of_lt h2, h3, h4⟩
  rw [eventually_atTop] at hbound_h
  obtain ⟨N2, hN2⟩ := hbound_h
  refine ⟨max N1 N2, fun N hN => ?_⟩
  have hN1' : N1 ≤ N := le_trans (le_max_left _ _) hN
  have hN2' : N2 ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨hNpos, hhδ, hhba, hMh⟩ := hN2 N hN2'
  have hdist1 : dist
      (∑ k ∈ (Finset.Icc 1 N).filter (fun k : ℕ => a ≤ (k : ℝ) * (b / (N : ℝ))),
        (∫ y in a..b, K ((k : ℝ) * (b / (N : ℝ)), y)) * (b / (N : ℝ)))
      (∫ x in a..b, ∫ y in a..b, K (x, y)) < ε / 2 := hN1 N hN1'
  set h : ℝ := b / (N : ℝ)
  have hhpos : 0 < h := div_pos hbpos (Nat.cast_pos.mpr hNpos)
  set S := (Finset.Icc 1 N).filter (fun k : ℕ => a ≤ (k : ℝ) * h)
  have hdist2 : dist
      (∑ k ∈ S, ∑ l ∈ S, K ((k : ℝ) * h, (l : ℝ) * h) * h ^ 2)
      (∑ k ∈ S, (∫ y in a..b, K ((k : ℝ) * h, y)) * h) < ε / 2 := by
    rw [Real.dist_eq, ← Finset.sum_sub_distrib]
    calc
      |∑ k ∈ S, ((∑ l ∈ S, K ((k : ℝ) * h, (l : ℝ) * h) * h ^ 2) -
          (∫ y in a..b, K ((k : ℝ) * h, y)) * h)|
        ≤ ∑ k ∈ S, |(∑ l ∈ S, K ((k : ℝ) * h, (l : ℝ) * h) * h ^ 2) -
            (∫ y in a..b, K ((k : ℝ) * h, y)) * h| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ S, (2 * M' * h + (ε / (4 * b * (b - a))) * (b - a)) * h := by
        gcongr with k hk
        have hk_Icc : (k : ℝ) * h ∈ Set.Icc a b := by
          simp only [S, Finset.mem_filter, Finset.mem_Icc] at hk
          refine ⟨hk.2, ?_⟩
          have hle : (k : ℝ) * h ≤ (N : ℝ) * h := by gcongr; exact_mod_cast hk.1.2
          have hNh : (N : ℝ) * h = b := by dsimp [h]; field_simp
          linarith
        have hrew : (∑ l ∈ S, K ((k : ℝ) * h, (l : ℝ) * h) * h ^ 2) -
            (∫ y in a..b, K ((k : ℝ) * h, y)) * h =
            ((∑ l ∈ S, K ((k : ℝ) * h, (l : ℝ) * h) * h) -
              ∫ y in a..b, K ((k : ℝ) * h, y)) * h := by
          rw [sub_mul, Finset.sum_mul]
          congr 1
          apply Finset.sum_congr rfl
          intro l _
          ring
        rw [hrew, abs_mul, abs_of_pos hhpos]
        gcongr
        have hFk : ContinuousOn (fun y => K ((k : ℝ) * h, y)) (Set.Icc a b) :=
          hK.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hk_Icc, hy⟩)
        exact riemann_sum_bound ha hab hFk hM'0 (fun y hy => hM' _ ⟨hk_Icc, hy⟩)
          (le_of_lt hε2) (half_pos hδpos)
          (fun y1 hy1 y2 hy2 hy12 => by
            have hdist : dist ((k : ℝ) * h, y1) ((k : ℝ) * h, y2) < δ := by
              rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
              linarith
            exact le_of_lt (hδ _ ⟨hk_Icc, hy1⟩ _ ⟨hk_Icc, hy2⟩ hdist))
          hNpos hhδ hhba
      _ ≤ b * (2 * M' * h + (ε / (4 * b * (b - a))) * (b - a)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : (S.card : ℝ) * h ≤ b := by
          have hS_le : S.card ≤ N := by
            calc S.card ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
              _ = N := by simp
          have hNh : (N : ℝ) * h = b := by dsimp [h]; field_simp
          calc (S.card : ℝ) * h ≤ (N : ℝ) * h := by gcongr
            _ = b := hNh
        have hnonneg : 0 ≤ 2 * M' * h + (ε / (4 * b * (b - a))) * (b - a) := by
          positivity [sub_pos.mpr hab]
        calc (S.card : ℝ) * ((2 * M' * h + (ε / (4 * b * (b - a))) * (b - a)) * h)
            = ((S.card : ℝ) * h) * (2 * M' * h + (ε / (4 * b * (b - a))) * (b - a)) := by ring
          _ ≤ b * (2 * M' * h + (ε / (4 * b * (b - a))) * (b - a)) :=
            mul_le_mul_of_nonneg_right hcard hnonneg
      _ < ε / 2 := by
        have hmul : b * ((ε / (4 * b * (b - a))) * (b - a)) = ε / 4 := by
          have hbne : b ≠ 0 := ne_of_gt hbpos
          have hbane : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
          field_simp
        linarith [mul_add b (2 * M' * h) ((ε / (4 * b * (b - a))) * (b - a))]
  exact lt_of_le_of_lt (dist_triangle _ _ _) (by linarith)

end OMA.S_mo_182711_Proof

theorem OMA.solution : type_of% @OMA.S_mo_182711.main := by
  intro C hC hdisc a b ha hab f g hf hg
  have hbpos : 0 < b := lt_trans ha hab
  have hLHS := OMA.S_mo_182711_Proof.riemann_sum_2d_tendsto ha hab hf hg
  have hf2 : ContinuousOn (fun x => (f x) ^ 2) (Set.Icc a b) := hf.pow 2
  have hg2 : ContinuousOn (fun y => (g y) ^ 2) (Set.Icc a b) := hg.pow 2
  have hRHS1 := (OMA.S_mo_182711_Proof.riemann_sum_tendsto ha hab hf2).sqrt
  have hRHS2 := (OMA.S_mo_182711_Proof.riemann_sum_tendsto ha hab hg2).sqrt
  have hRHS : Tendsto (fun N : ℕ =>
      C * Real.sqrt (∑ k ∈ (Finset.Icc 1 N).filter (fun k : ℕ => a ≤ (k : ℝ) * (b / (N : ℝ))),
            (f ((k : ℝ) * (b / (N : ℝ)))) ^ 2 * (b / (N : ℝ))) *
          Real.sqrt (∑ l ∈ (Finset.Icc 1 N).filter (fun l : ℕ => a ≤ (l : ℝ) * (b / (N : ℝ))),
            (g ((l : ℝ) * (b / (N : ℝ)))) ^ 2 * (b / (N : ℝ))))
      atTop (nhds (C * Real.sqrt (∫ x in a..b, (f x) ^ 2) * Real.sqrt (∫ y in a..b, (g y) ^ 2))) :=
    (tendsto_const_nhds.mul hRHS1).mul hRHS2
  apply le_of_tendsto_of_tendsto hLHS hRHS
  rw [Filter.EventuallyLE, eventually_atTop]
  refine ⟨1, fun N hN => ?_⟩
  set h : ℝ := b / (N : ℝ)
  have hhpos : 0 < h := div_pos hbpos (Nat.cast_pos.mpr hN)
  set S := (Finset.Icc 1 N).filter (fun k : ℕ => a ≤ (k : ℝ) * h)
  let u : ℕ → ℝ := fun k => if a ≤ (k : ℝ) * h then f ((k : ℝ) * h) * Real.sqrt h else 0
  let v : ℕ → ℝ := fun l => if a ≤ (l : ℝ) * h then g ((l : ℝ) * h) * Real.sqrt h else 0
  have hstep := hdisc N u v
  have hL_eq : ∑ k ∈ Finset.Icc 1 N, ∑ l ∈ Finset.Icc 1 N, (u k * v l) / (Real.pi * (k + l : ℝ)) =
      ∑ k ∈ S, ∑ l ∈ S,
        (f ((k : ℝ) * h) * g ((l : ℝ) * h)) / (Real.pi * ((k : ℝ) * h + (l : ℝ) * h)) * h ^ 2 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : a ≤ (k : ℝ) * h
    · simp only [hk, ↓reduceIte, u]
      dsimp only [S]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro l _
      by_cases hl : a ≤ (l : ℝ) * h
      · simp only [hl, ↓reduceIte, v]
        have hsq : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt (le_of_lt hhpos)
        have hne : h ≠ 0 := ne_of_gt hhpos
        have hden : Real.pi * ((k : ℝ) * h + (l : ℝ) * h) = (Real.pi * ((k : ℝ) + (l : ℝ))) * h := by ring
        rw [hden]
        calc (f ((k : ℝ) * h) * Real.sqrt h * (g ((l : ℝ) * h) * Real.sqrt h)) /
              (Real.pi * ((k : ℝ) + (l : ℝ)))
            = (f ((k : ℝ) * h) * g ((l : ℝ) * h) * (Real.sqrt h * Real.sqrt h)) /
              (Real.pi * ((k : ℝ) + (l : ℝ))) := by ring
          _ = (f ((k : ℝ) * h) * g ((l : ℝ) * h) * h) / (Real.pi * ((k : ℝ) + (l : ℝ))) := by rw [hsq]
          _ = (f ((k : ℝ) * h) * g ((l : ℝ) * h)) / ((Real.pi * ((k : ℝ) + (l : ℝ))) * h) * h ^ 2 := by
              field_simp
      · simp [hl, v]
    · simp [hk, u]
  have hU_eq : ∑ k ∈ Finset.Icc 1 N, (u k) ^ 2 = ∑ k ∈ S, (f ((k : ℝ) * h)) ^ 2 * h := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : a ≤ (k : ℝ) * h
    · simp only [hk, ↓reduceIte, u, mul_pow, Real.sq_sqrt (le_of_lt hhpos)]
    · simp [hk, u]
  have hV_eq : ∑ l ∈ Finset.Icc 1 N, (v l) ^ 2 = ∑ l ∈ S, (g ((l : ℝ) * h)) ^ 2 * h := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : a ≤ (l : ℝ) * h
    · simp only [hl, ↓reduceIte, v, mul_pow, Real.sq_sqrt (le_of_lt hhpos)]
    · simp [hl, v]
  rw [hL_eq, hU_eq, hV_eq] at hstep
  exact hstep
