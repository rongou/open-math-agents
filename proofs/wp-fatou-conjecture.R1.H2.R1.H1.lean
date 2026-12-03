import OMAReductions.R_wp_fatou_conjecture_R1_H2_R1

-- Credit: @Oceanswave

/-!
Proves `wp-fatou-conjecture.R1.H2.R1.H1`: discharges the exterior `2 < ‖c‖` via exponential
critical-orbit growth `‖(quadMap c)^[k + 1] 0‖ ≥ ‖c‖ * (‖c‖ - 1) ^ k`, proves complex-conjugation
invariance of `IsHyperbolicParam` (including chain-rule conjugation of cycle multipliers), and
deduces `Dense {c | IsHyperbolicParam c}` from upper-half-disk `1 / (m + 1)` approximation.
-/

open Filter Topology Bornology OMA.S_wp_fatou_conjecture

private lemma conj_conjLIE (z : ℂ) : Complex.conjLIE (Complex.conjLIE z) = z := by
  apply Complex.ext <;> simp [Complex.conjLIE_apply]

private lemma isHyperbolicParam_of_two_lt_norm {c : ℂ} (hc : 2 < ‖c‖) :
    IsHyperbolicParam c := by
  left
  rw [← tendsto_norm_atTop_iff_cobounded]
  have hbound : ∀ k : ℕ, ‖c‖ * (‖c‖ - 1) ^ k ≤ ‖(quadMap c)^[k + 1] 0‖ := by
    intro k
    induction k with
    | zero =>
      change ‖c‖ * (‖c‖ - 1) ^ 0 ≤ ‖(0 : ℂ) ^ 2 + c‖
      rw [pow_zero, mul_one, show (0 : ℂ) ^ 2 + c = c by ring]
    | succ k ih =>
      set w : ℂ := (quadMap c)^[k + 1] 0
      have h1 : (1 : ℝ) ≤ (‖c‖ - 1) ^ k := one_le_pow₀ (by linarith)
      have hcw : ‖c‖ ≤ ‖w‖ := by nlinarith
      have hstep : (quadMap c)^[k + 2] 0 = w ^ 2 + c := by
        rw [Function.iterate_succ_apply']
        rfl
      rw [hstep]
      have htri : ‖w ^ 2‖ ≤ ‖w ^ 2 + c‖ + ‖c‖ := by
        have h := norm_sub_le (w ^ 2 + c) c
        rwa [add_sub_cancel_right] at h
      rw [norm_pow] at htri
      have hquad : ‖w‖ * (‖c‖ - 1) ≤ ‖w‖ ^ 2 - ‖c‖ := by nlinarith
      have hmul : ‖c‖ * (‖c‖ - 1) ^ (k + 1) ≤ ‖w‖ * (‖c‖ - 1) := by
        have : ‖c‖ * (‖c‖ - 1) ^ (k + 1) = (‖c‖ * (‖c‖ - 1) ^ k) * (‖c‖ - 1) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right ih (by linarith)
      linarith
  have hgrow : Tendsto (fun k : ℕ => ‖c‖ * (‖c‖ - 1) ^ k) atTop atTop :=
    Tendsto.const_mul_atTop (by linarith) (tendsto_pow_atTop_atTop_of_one_lt (by linarith))
  have hshift : Tendsto (fun k : ℕ => ‖(quadMap c)^[k + 1] 0‖) atTop atTop :=
    tendsto_atTop_mono hbound hgrow
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

private lemma quadMap_iter_conj (c w : ℂ) (k : ℕ) :
    (quadMap (Complex.conjLIE c))^[k] (Complex.conjLIE w) =
      Complex.conjLIE ((quadMap c)^[k] w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp only [quadMap, Complex.conjLIE_apply, map_add, map_pow]

private lemma quadMap_iter_hasDerivAt (c : ℂ) :
    ∀ (p : ℕ) (z : ℂ), ∃ d : ℂ,
      HasDerivAt ((quadMap c)^[p]) d z ∧
      HasDerivAt ((quadMap (Complex.conjLIE c))^[p]) (Complex.conjLIE d) (Complex.conjLIE z) := by
  intro p
  induction p with
  | zero =>
    intro z
    refine ⟨1, hasDerivAt_id z, ?_⟩
    simpa [Complex.conjLIE_apply] using hasDerivAt_id (Complex.conjLIE z)
  | succ p ih =>
    intro z
    obtain ⟨d, hd, hdc⟩ := ih z
    have hq : ∀ (a w : ℂ), HasDerivAt (quadMap a) (2 * w) w := fun a w => by
      have h1 : HasDerivAt (fun z : ℂ => z ^ 2 + a) (((2 : ℕ) : ℂ) * w ^ (2 - 1)) w :=
        (hasDerivAt_pow 2 w).add_const a
      have h2 : (((2 : ℕ) : ℂ) * w ^ (2 - 1)) = 2 * w := by norm_num
      rw [h2] at h1
      exact h1
    refine ⟨2 * ((quadMap c)^[p] z) * d, ?_, ?_⟩
    · rw [Function.iterate_succ']
      exact (hq c ((quadMap c)^[p] z)).comp z hd
    · rw [Function.iterate_succ']
      have hstep := (hq (Complex.conjLIE c)
        ((quadMap (Complex.conjLIE c))^[p] (Complex.conjLIE z))).comp (Complex.conjLIE z) hdc
      have hderiv_eq : 2 * ((quadMap (Complex.conjLIE c))^[p] (Complex.conjLIE z)) *
          Complex.conjLIE d = Complex.conjLIE (2 * ((quadMap c)^[p] z) * d) := by
        rw [quadMap_iter_conj]
        simp only [Complex.conjLIE_apply, map_mul, map_ofNat]
      rwa [hderiv_eq] at hstep

private lemma isHyperbolicParam_conj {c : ℂ} (h : IsHyperbolicParam c) :
    IsHyperbolicParam (Complex.conjLIE c) := by
  rcases h with hesc | ⟨p, z, ⟨hp_pos, hfix, _, hmult⟩, j, htend⟩
  · left
    rw [← tendsto_norm_atTop_iff_cobounded] at hesc ⊢
    refine hesc.congr fun k => ?_
    have h0 : (quadMap (Complex.conjLIE c))^[k] 0 = Complex.conjLIE ((quadMap c)^[k] 0) := by
      simpa using quadMap_iter_conj c 0 k
    rw [h0, Complex.conjLIE.norm_map]
  · right
    obtain ⟨d, hd, hdc⟩ := quadMap_iter_hasDerivAt c p z
    refine ⟨p, Complex.conjLIE z, ⟨hp_pos, ?_, hdc.differentiableAt, ?_⟩, j, ?_⟩
    · rw [quadMap_iter_conj, hfix]
    · rw [hdc.deriv, Complex.conjLIE.norm_map, ← hd.deriv]
      exact hmult
    · have hlim := (Complex.conjLIE.continuous.tendsto z).comp htend
      refine hlim.congr fun k => ?_
      dsimp only [Function.comp_apply]
      simpa using (quadMap_iter_conj c 0 (j + p * k)).symm

theorem OMA.solution : OMA.R_wp_fatou_conjecture_R1_H2_R1.H1 := by
  intro h2
  rw [Metric.dense_iff]
  intro c r hr
  rcases lt_or_ge 2 ‖c‖ with hgt | hle
  · exact ⟨c, Metric.mem_ball_self hr, isHyperbolicParam_of_two_lt_norm hgt⟩
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
    rcases le_or_gt 0 c.im with him | him
    · obtain ⟨c', hc'_dist, hc'_hyp⟩ := h2 c hle him m
      refine ⟨c', ?_, hc'_hyp⟩
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_trans hc'_dist hm
    · set c₀ : ℂ := Complex.conjLIE c
      have hc₀_norm : ‖c₀‖ ≤ 2 := by
        dsimp only [c₀]
        rw [Complex.conjLIE.norm_map]
        exact hle
      have hc₀_im : 0 ≤ c₀.im := by
        simp only [c₀, Complex.conjLIE_apply, Complex.conj_im]
        linarith
      obtain ⟨c₁, hc₁_dist, hc₁_hyp⟩ := h2 c₀ hc₀_norm hc₀_im m
      refine ⟨Complex.conjLIE c₁, ?_, isHyperbolicParam_conj hc₁_hyp⟩
      rw [Metric.mem_ball]
      calc dist (Complex.conjLIE c₁) c
          = dist (Complex.conjLIE c₁) (Complex.conjLIE c₀) := by rw [conj_conjLIE]
        _ = dist c₁ c₀ := Complex.conjLIE.dist_map c₁ c₀
        _ = ‖c₁ - c₀‖ := dist_eq_norm c₁ c₀
        _ < 1 / ((m : ℝ) + 1) := hc₁_dist
        _ < r := hm
