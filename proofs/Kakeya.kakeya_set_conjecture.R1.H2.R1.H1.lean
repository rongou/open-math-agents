-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
import OMAReductions.R_Kakeya_kakeya_set_conjecture_R1_H2_R1
/-! Cover the exceptional points and enlarge the radii within a summable error budget. -/

open scoped ENNReal

theorem OMA.solution : OMA.R_Kakeya_kakeya_set_conjecture_R1_H2_R1.H1 := by
  classical
  intro h n hn F hF s hs hsn
  obtain ⟨ε, hε, hcov⟩ := h hn F hF s hs hsn
  let c := ENNReal.ofReal (ε / 2)
  have hc : 0 < c := ENNReal.ofReal_pos.mpr (by positivity)
  refine ⟨c, hc, ?_⟩
  intro x r Z hZ hsub hr
  obtain ⟨y, hy⟩ : ∃ y : ℕ → EuclideanSpace ℝ (Fin n), Z ⊆ Set.range y := by
    rcases Z.eq_empty_or_nonempty with he | hz
    · exact ⟨x, he ▸ Set.empty_subset _⟩
    · obtain ⟨y, he⟩ := hZ.exists_eq_range hz
      exact ⟨y, he.le⟩
  let e := Equiv.natSumNatEquivNat
  let X : ℕ ⊕ ℕ → EuclideanSpace ℝ (Fin n) := Sum.elim x y
  let R : ℕ ⊕ ℕ → ℝ := Sum.elim r (fun _ => 0)
  obtain ⟨w, hw, hsum⟩ := ENNReal.exists_pos_sum_of_countable hc.ne' (ℕ ⊕ ℕ)
  let δ (i : ℕ ⊕ ℕ) : ℝ := min 1 ((w i : ℝ) ^ s⁻¹)
  have hδ i : 0 < δ i := lt_min zero_lt_one (Real.rpow_pos_of_pos (by exact_mod_cast hw i) _)
  have hcost i : ENNReal.ofReal (δ i) ^ s ≤ w i := by
    rw [ENNReal.ofReal_rpow_of_nonneg (hδ i).le hs.le]
    have hb := Real.rpow_le_rpow (hδ i).le (min_le_right 1 ((w i : ℝ) ^ s⁻¹)) hs.le
    simpa [Real.rpow_inv_rpow (w i).coe_nonneg hs.ne'] using ENNReal.ofReal_le_ofReal hb
  let ρ i := max (R i) (δ i)
  have hρ i : 0 < ρ i ∧ ρ i ≤ 1 := by
    refine ⟨(hδ i).trans_le (le_max_right ..), max_le ?_ (min_le_left ..)⟩
    cases i with
    | inl j => exact (hr j).2
    | inr j => exact zero_le_one
  have hcover : F ⊆ ⋃ k, Metric.ball (X (e.symm k)) (ρ (e.symm k)) := by
    intro z hz
    apply Set.mem_iUnion.mpr
    rcases hsub hz with hZz | hball
    · obtain ⟨j, rfl⟩ := hy hZz
      exact ⟨e (.inr j), by rw [e.symm_apply_apply]; exact Metric.mem_ball_self (hρ (.inr j)).1⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hball
      refine ⟨e (.inl j), ?_⟩
      rw [e.symm_apply_apply]
      exact (Metric.ball_subset_ball (le_max_left (r j) (δ (.inl j))) hj)
  have hh := hcov _ _ hcover (fun k => hρ (e.symm k))
  rw [e.symm.tsum_eq (fun i => ENNReal.ofReal (ρ i) ^ s)] at hh
  have hpoint i : ENNReal.ofReal (ρ i) ^ s ≤ ENNReal.ofReal (R i) ^ s + w i := by
    rcases le_total (R i) (δ i) with hi | hi
    · simpa only [ρ, max_eq_right hi] using
        (hcost i).trans (le_add_self : (w i : ℝ≥0∞) ≤ _ + w i)
    · simp [ρ, max_eq_left hi]
  have hbase : (∑' i, ENNReal.ofReal (R i) ^ s) = ∑' j, ENNReal.ofReal (r j) ^ s := by
    rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
    simp [R, ENNReal.zero_rpow_of_pos hs]
  have hb := hh.trans (ENNReal.tsum_le_tsum hpoint)
  rw [ENNReal.tsum_add, hbase] at hb
  have hcc : c + c = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ ε / 2) (by positivity)]
    congr 1
    ring
  apply (ENNReal.add_le_add_iff_right (ENNReal.ofReal_ne_top : c ≠ ⊤)).mp
  exact hcc ▸ hb.trans (add_le_add le_rfl hsum.le)
