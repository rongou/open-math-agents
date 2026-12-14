import OMAStatements.S_mo_345245

-- Problem: Bounding $1/\zeta(s)$ given RH
-- Upstream: formal-conjectures statements/mo-345245.lean:0 (declaration OMA.S_mo_345245.main)
-- Credit: @elisemory (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open scoped Topology
open Complex Metric Filter Set

namespace OMA.S_mo_345245_Proof

open OMA.S_mo_345245

/-! ### Section 1: Elementary real inequalities -/

private lemma sublinear_rpow_le {K α ε : ℝ} (hK : 0 ≤ K) (hα0 : 0 < α) (hα1 : α < 1)
    (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ u : ℝ, 0 ≤ u → K * u ^ α ≤ ε * u + D := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  set U : ℝ := max 1 ((K / ε) ^ (1 / (1 - α)))
  have hU_pos : 0 < U := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨K * U ^ α + 1, by positivity, fun u hu => ?_⟩
  by_cases hle : u ≤ U
  · have hpow : u ^ α ≤ U ^ α := Real.rpow_le_rpow hu hle hα0.le
    have h1 : K * u ^ α ≤ K * U ^ α := mul_le_mul_of_nonneg_left hpow hK
    have h2 : 0 ≤ ε * u := mul_nonneg hε.le hu
    linarith
  · push Not at hle
    have hu_pos : 0 < u := lt_trans hU_pos hle
    have hU_ge : (K / ε) ^ (1 / (1 - α)) ≤ u := le_trans (le_max_right _ _) hle.le
    have hpow_ge : K / ε ≤ u ^ (1 - α) := by
      calc
        K / ε = ((K / ε) ^ (1 / (1 - α))) ^ (1 - α) := by
          rw [← Real.rpow_mul (div_nonneg hK hε.le), one_div_mul_cancel h1α.ne', Real.rpow_one]
        _ ≤ u ^ (1 - α) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hK hε.le) _) hU_ge h1α.le
    have hmul : K ≤ ε * u ^ (1 - α) := by linarith [(div_le_iff₀ hε).mp hpow_ge]
    have hKu : K * u ^ α ≤ ε * u := by
      calc
        K * u ^ α ≤ (ε * u ^ (1 - α)) * u ^ α :=
          mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hu α)
        _ = ε * (u ^ (1 - α) * u ^ α) := by ring
        _ = ε * u := by
          rw [← Real.rpow_add hu_pos, sub_add_cancel, Real.rpow_one]
    have hD_nonneg : 0 ≤ K * U ^ α + 1 := by positivity
    linarith

/-! ### Section 2: Borel–Carathéodory and Hadamard Three-Circles -/

private lemma borel_caratheodory {f : ℂ → ℂ} {c : ℂ} {r R A : ℝ}
    (hr : 0 < r) (hrR : r < R) (hA : 0 < A)
    (hd : DifferentiableOn ℂ f (ball c R))
    (hre : ∀ z ∈ ball c R, (f z).re ≤ (f c).re + A) :
    ∀ z ∈ closedBall c r, ‖f z‖ ≤ (2 * r / (R - r)) * A + ‖f c‖ := by
  have hR : 0 < R := lt_trans hr hrR
  set ψ : ℂ → ℂ := fun w => (f w - f c) / ((2 * A : ℂ) - (f w - f c))
  have hden_ne : ∀ w ∈ ball c R, (2 * A : ℂ) - (f w - f c) ≠ 0 := by
    intro w hw h0
    have hre_le := hre w hw
    have hre0 : ((2 * A : ℂ) - (f w - f c)).re = 0 := by rw [h0]; simp
    simp only [sub_re, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero] at hre0
    linarith
  have hψ_diff : DifferentiableOn ℂ ψ (ball c R) := by
    refine (hd.sub (differentiableOn_const (f c))).div ?_ hden_ne
    exact (differentiableOn_const _).sub (hd.sub (differentiableOn_const (f c)))
  have hψ_c : ψ c = 0 := by simp [ψ]
  have hψ_le_one : ∀ w ∈ ball c R, ‖ψ w‖ ≤ 1 := by
    intro w hw
    have hne := hden_ne w hw
    rw [norm_div, div_le_one (norm_pos_iff.mpr hne)]
    have hsq : ‖f w - f c‖ ^ 2 ≤ ‖(2 * A : ℂ) - (f w - f c)‖ ^ 2 := by
      have hre_le : (f w).re - (f c).re ≤ A := by linarith [hre w hw]
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, sub_re, sub_im, mul_re, re_ofNat, ofReal_re, im_ofNat,
        ofReal_im, mul_zero, sub_zero, mul_im]
      nlinarith
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hmaps : MapsTo ψ (ball c R) (closedBall (ψ c) 1) := by
    intro w hw
    rw [hψ_c, mem_closedBall_zero_iff]
    exact hψ_le_one w hw
  intro z hz
  have hz_ball : z ∈ ball c R := closedBall_subset_ball hrR hz
  have hdist : dist (ψ z) (ψ c) ≤ 1 / R * dist z c :=
    Complex.dist_le_div_mul_dist_of_mapsTo_ball hψ_diff hmaps hz_ball
  rw [hψ_c, dist_zero_right] at hdist
  have hψz : ‖ψ z‖ ≤ r / R := by
    have hzc : dist z c ≤ r := mem_closedBall.mp hz
    calc
      ‖ψ z‖ ≤ 1 / R * dist z c := hdist
      _ ≤ 1 / R * r := mul_le_mul_of_nonneg_left hzc (by positivity)
      _ = r / R := by ring
  have hψz_lt : ‖ψ z‖ < 1 := lt_of_le_of_lt hψz ((div_lt_one hR).mpr hrR)
  have h1_add_ne : (1 : ℂ) + ψ z ≠ 0 := by
    intro h0
    have h1 : ψ z = -1 := eq_neg_of_add_eq_zero_right h0
    rw [h1, norm_neg, norm_one] at hψz_lt
    exact lt_irrefl 1 hψz_lt
  have h1_add_lb : (R - r) / R ≤ ‖(1 : ℂ) + ψ z‖ := by
    have htri : (1 : ℝ) - ‖ψ z‖ ≤ ‖(1 : ℂ) + ψ z‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-ψ z)
      simpa using this
    calc
      (R - r) / R = 1 - r / R := by field_simp [hR.ne']
      _ ≤ 1 - ‖ψ z‖ := by linarith
      _ ≤ ‖(1 : ℂ) + ψ z‖ := htri
  have hrec : f z - f c = (2 * A : ℂ) * ψ z / (1 + ψ z) := by
    have hne := hden_ne z hz_ball
    have hmul : ψ z * ((2 * A : ℂ) - (f z - f c)) = f z - f c := div_mul_cancel₀ _ hne
    rw [eq_div_iff h1_add_ne]
    linear_combination -hmul
  have hsub_le : ‖f z - f c‖ ≤ (2 * r / (R - r)) * A := by
    rw [hrec, norm_div, norm_mul]
    have h2A : ‖(2 * A : ℂ)‖ = 2 * A := by
      rw [show (2 * A : ℂ) = ((2 * A : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [h2A]
    have hRsub : 0 < R - r := sub_pos.mpr hrR
    have hden_pos : 0 < (R - r) / R := div_pos hRsub hR
    calc
      2 * A * ‖ψ z‖ / ‖(1 : ℂ) + ψ z‖
          ≤ 2 * A * (r / R) / ((R - r) / R) := by
            apply div_le_div₀ (by positivity)
            · exact mul_le_mul_of_nonneg_left hψz (by positivity)
            · exact hden_pos
            · exact h1_add_lb
      _ = (2 * r / (R - r)) * A := by field_simp [hR.ne', hRsub.ne']
  calc
    ‖f z‖ = ‖(f z - f c) + f c‖ := by rw [sub_add_cancel]
    _ ≤ ‖f z - f c‖ + ‖f c‖ := norm_add_le _ _
    _ ≤ (2 * r / (R - r)) * A + ‖f c‖ := by linarith

private lemma hadamard_three_circles {f : ℂ → ℂ} {c : ℂ} {r₁ r₂ r₃ R' M₁ M₃ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ < r₃) (hr₃R : r₃ < R')
    (hr₂_ge : 1 ≤ r₂) (hM₁ : 1 ≤ M₁) (hM₃ : 1 ≤ M₃)
    (hd : DifferentiableOn ℂ f (ball c R'))
    (hb₁ : ∀ z ∈ closedBall c r₁, ‖f z‖ ≤ M₁)
    (hb₃ : ∀ z ∈ closedBall c r₃, ‖f z‖ ≤ M₃) :
    ∀ z ∈ closedBall c r₂,
      ‖f z‖ ≤ max r₁⁻¹ 1 * r₂ * M₁ ^ (1 - Real.log (r₂ / r₁) / Real.log (r₃ / r₁)) *
        M₃ ^ (Real.log (r₂ / r₁) / Real.log (r₃ / r₁)) := by
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr₁₂
  have hr₃ : 0 < r₃ := lt_trans hr₂ hr₂₃
  have hr₃_ge : 1 ≤ r₃ := le_trans hr₂_ge hr₂₃.le
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one hM₁
  have hM₃_pos : 0 < M₃ := lt_of_lt_of_le zero_lt_one hM₃
  have hlog31_pos : 0 < Real.log (r₃ / r₁) :=
    Real.log_pos ((one_lt_div hr₁).mpr (lt_trans hr₁₂ hr₂₃))
  set α : ℝ := Real.log (r₂ / r₁) / Real.log (r₃ / r₁)
  set γ : ℝ := -(Real.log (M₃ / M₁) / Real.log (r₃ / r₁))
  set p : ℤ := ⌊γ⌋
  have hp_le : (p : ℝ) ≤ γ := Int.floor_le γ
  have hγ_lt : γ - 1 < (p : ℝ) := by linarith [Int.lt_floor_add_one γ]
  set B : ℝ := r₁ ^ γ * M₁
  have hB_pos : 0 < B := mul_pos (Real.rpow_pos_of_pos hr₁ γ) hM₁_pos
  have hB_eq : r₃ ^ γ * M₃ = B := by
    have hratio : (r₃ / r₁) ^ γ = M₁ / M₃ := by
      rw [Real.rpow_def_of_pos (div_pos hr₃ hr₁)]
      have : Real.log (r₃ / r₁) * γ = Real.log (M₁ / M₃) := by
        have hne := hlog31_pos.ne'
        dsimp only [γ]
        rw [Real.log_div hM₁_pos.ne' hM₃_pos.ne', Real.log_div hM₃_pos.ne' hM₁_pos.ne']
        field_simp [hne]
        ring
      rw [this, Real.exp_log (div_pos hM₁_pos hM₃_pos)]
    rw [Real.div_rpow hr₃.le hr₁.le] at hratio
    have h1 := (div_eq_div_iff (Real.rpow_pos_of_pos hr₁ γ).ne' hM₃_pos.ne').mp hratio
    dsimp only [B]
    linarith
  set K : ℝ := max r₁⁻¹ 1
  have hK_ge1 : 1 ≤ K := le_max_right _ _
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge1
  set H : ℂ → ℂ := fun w => (w - c) ^ p * f w
  set U : Set ℂ := {w : ℂ | r₁ < dist w c ∧ dist w c < r₃}
  have hU_bdd : Bornology.IsBounded U :=
    isBounded_ball.subset (fun w hw => mem_ball.mpr hw.2)
  have hclU_sub : closure U ⊆ {w : ℂ | r₁ ≤ dist w c ∧ dist w c ≤ r₃} := by
    refine closure_minimal (fun w hw => ⟨hw.1.le, hw.2.le⟩) ?_
    exact (isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      (isClosed_le (continuous_id.dist continuous_const) continuous_const)
  have hH_diff_cl : DifferentiableOn ℂ H {w : ℂ | r₁ ≤ dist w c ∧ dist w c ≤ r₃} := by
    intro w hw
    have hw_ne : w - c ≠ 0 := by
      intro h0
      have hd0 : dist w c = 0 := by rw [dist_eq_norm, h0, norm_zero]
      linarith [hw.1]
    have hw_ball : w ∈ ball c R' := mem_ball.mpr (lt_of_le_of_lt hw.2 hr₃R)
    have h1 : DifferentiableAt ℂ (fun z => (z - c) ^ p) w :=
      ((differentiableAt_id.sub (differentiableAt_const c)).zpow (Or.inl hw_ne))
    have h2 : DifferentiableAt ℂ f w :=
      hd.differentiableAt (isOpen_ball.mem_nhds hw_ball)
    exact (h1.mul h2).differentiableWithinAt
  have hH_dc : DiffContOnCl ℂ H U :=
    ⟨hH_diff_cl.mono (fun w hw => ⟨hw.1.le, hw.2.le⟩),
     (hH_diff_cl.mono hclU_sub).continuousOn⟩
  have hfrU : ∀ w ∈ frontier U, dist w c = r₁ ∨ dist w c = r₃ := by
    intro w hw
    have hcl := hclU_sub hw.1
    by_contra hne
    push Not at hne
    have hlt1 : r₁ < dist w c := lt_of_le_of_ne hcl.1 (Ne.symm hne.1)
    have hlt3 : dist w c < r₃ := lt_of_le_of_ne hcl.2 hne.2
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
        (isOpen_lt (continuous_id.dist continuous_const) continuous_const)
    exact hw.2 (by rw [hU_open.interior_eq]; exact ⟨hlt1, hlt3⟩)
  have hH_fr : ∀ w ∈ frontier U, ‖H w‖ ≤ K * B := by
    intro w hw
    have hnormH : ‖H w‖ = (dist w c) ^ (p : ℝ) * ‖f w‖ := by
      simp only [H, norm_mul, norm_zpow, ← dist_eq_norm, Real.rpow_intCast]
    rw [hnormH]
    rcases hfrU w hw with h1 | h3
    · rw [h1]
      have hfw : ‖f w‖ ≤ M₁ := hb₁ w (mem_closedBall.mpr h1.le)
      have hpow : r₁ ^ (p : ℝ) = r₁ ^ ((p : ℝ) - γ) * r₁ ^ γ := by
        rw [← Real.rpow_add hr₁, sub_add_cancel]
      have hfac : r₁ ^ ((p : ℝ) - γ) ≤ K := by
        by_cases hr1_le : r₁ ≤ 1
        · calc
            r₁ ^ ((p : ℝ) - γ) ≤ r₁ ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge hr₁ hr1_le (by linarith)
            _ = r₁⁻¹ := Real.rpow_neg_one r₁
            _ ≤ K := le_max_left _ _
        · push Not at hr1_le
          calc
            r₁ ^ ((p : ℝ) - γ) ≤ r₁ ^ (0 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hr1_le.le (by linarith)
            _ = 1 := Real.rpow_zero r₁
            _ ≤ K := le_max_right _ _
      calc
        r₁ ^ (p : ℝ) * ‖f w‖ ≤ r₁ ^ (p : ℝ) * M₁ :=
          mul_le_mul_of_nonneg_left hfw (Real.rpow_nonneg hr₁.le _)
        _ = r₁ ^ ((p : ℝ) - γ) * B := by rw [hpow]; dsimp only [B]; ring
        _ ≤ K * B := mul_le_mul_of_nonneg_right hfac hB_pos.le
    · rw [h3]
      have hfw : ‖f w‖ ≤ M₃ := hb₃ w (mem_closedBall.mpr h3.le)
      have hpow : r₃ ^ (p : ℝ) = r₃ ^ ((p : ℝ) - γ) * r₃ ^ γ := by
        rw [← Real.rpow_add hr₃, sub_add_cancel]
      have hfac : r₃ ^ ((p : ℝ) - γ) ≤ K := by
        calc
          r₃ ^ ((p : ℝ) - γ) ≤ r₃ ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hr₃_ge (by linarith)
          _ = 1 := Real.rpow_zero r₃
          _ ≤ K := hK_ge1
      calc
        r₃ ^ (p : ℝ) * ‖f w‖ ≤ r₃ ^ (p : ℝ) * M₃ :=
          mul_le_mul_of_nonneg_left hfw (Real.rpow_nonneg hr₃.le _)
        _ = r₃ ^ ((p : ℝ) - γ) * (r₃ ^ γ * M₃) := by rw [hpow]; ring
        _ = r₃ ^ ((p : ℝ) - γ) * B := by rw [hB_eq]
        _ ≤ K * B := mul_le_mul_of_nonneg_right hfac hB_pos.le
  have hsphere_le : ∀ w ∈ sphere c r₂,
      ‖f w‖ ≤ K * r₂ * M₁ ^ (1 - α) * M₃ ^ α := by
    intro w hw
    have hdw : dist w c = r₂ := mem_sphere.mp hw
    have hw_U : w ∈ closure U := subset_closure ⟨hdw ▸ hr₁₂, hdw ▸ hr₂₃⟩
    have hHw : ‖H w‖ ≤ K * B :=
      Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hH_dc hH_fr hw_U
    have hnormH : ‖H w‖ = r₂ ^ (p : ℝ) * ‖f w‖ := by
      simp only [H, norm_mul, norm_zpow, ← dist_eq_norm, hdw, Real.rpow_intCast]
    rw [hnormH] at hHw
    have hr2p_pos : 0 < r₂ ^ (p : ℝ) := Real.rpow_pos_of_pos hr₂ _
    have hfw1 : ‖f w‖ ≤ K * (r₂ ^ (-((p : ℝ))) * B) := by
      rw [Real.rpow_neg hr₂.le]
      calc
        ‖f w‖ = (r₂ ^ (p : ℝ))⁻¹ * (r₂ ^ (p : ℝ) * ‖f w‖) := by field_simp [hr2p_pos.ne']
        _ ≤ (r₂ ^ (p : ℝ))⁻¹ * (K * B) := mul_le_mul_of_nonneg_left hHw (by positivity)
        _ = K * ((r₂ ^ (p : ℝ))⁻¹ * B) := by ring
    have hsplit : r₂ ^ (-(p : ℝ)) * B = r₂ ^ (γ - (p : ℝ)) * (r₂ ^ (-γ) * B) := by
      have : r₂ ^ (-(p : ℝ)) = r₂ ^ (γ - (p : ℝ)) * r₂ ^ (-γ) := by
        rw [← Real.rpow_add hr₂]
        congr 1; ring
      rw [this]; ring
    have hr2_fac : r₂ ^ (γ - (p : ℝ)) ≤ r₂ := by
      calc
        r₂ ^ (γ - (p : ℝ)) ≤ r₂ ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hr₂_ge (by linarith)
        _ = r₂ := Real.rpow_one r₂
    have hB_interp : r₂ ^ (-γ) * B = M₁ ^ (1 - α) * M₃ ^ α := by
      have h1 : r₂ ^ (-γ) * r₁ ^ γ = (r₂ / r₁) ^ (-γ) := by
        rw [Real.div_rpow hr₂.le hr₁.le, div_eq_mul_inv, ← Real.rpow_neg hr₁.le, neg_neg]
      have h2 : (r₂ / r₁) ^ (-γ) = (M₃ / M₁) ^ α := by
        rw [Real.rpow_def_of_pos (div_pos hr₂ hr₁), Real.rpow_def_of_pos (div_pos hM₃_pos hM₁_pos)]
        congr 1
        dsimp only [α, γ]
        ring
      have h3 : (M₃ / M₁) ^ α * M₁ = M₁ ^ (1 - α) * M₃ ^ α := by
        rw [Real.div_rpow hM₃_pos.le hM₁_pos.le, Real.rpow_sub hM₁_pos, Real.rpow_one]
        ring
      calc
        r₂ ^ (-γ) * B = (r₂ ^ (-γ) * r₁ ^ γ) * M₁ := by dsimp only [B]; ring
        _ = (M₃ / M₁) ^ α * M₁ := by rw [h1, h2]
        _ = M₁ ^ (1 - α) * M₃ ^ α := h3
    rw [hsplit, hB_interp] at hfw1
    calc
      ‖f w‖ ≤ K * (r₂ ^ (γ - (p : ℝ)) * (M₁ ^ (1 - α) * M₃ ^ α)) := hfw1
      _ ≤ K * (r₂ * (M₁ ^ (1 - α) * M₃ ^ α)) := by
        apply mul_le_mul_of_nonneg_left _ hK_pos.le
        exact mul_le_mul_of_nonneg_right hr2_fac (by positivity)
      _ = K * r₂ * M₁ ^ (1 - α) * M₃ ^ α := by ring
  intro z hz
  have hball_dc : DiffContOnCl ℂ f (ball c r₂) :=
    ⟨hd.mono (ball_subset_ball (lt_trans hr₂₃ hr₃R).le), by
      rw [closure_ball c hr₂.ne']
      exact (hd.mono (closedBall_subset_ball (lt_trans hr₂₃ hr₃R))).continuousOn⟩
  have hfr_sub : frontier (ball c r₂) ⊆ sphere c r₂ := frontier_ball_subset_sphere
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hball_dc ?_ ?_
  · intro w hw
    exact hsphere_le w (hfr_sub hw)
  · rwa [closure_ball c hr₂.ne']

/-! ### Section 3: Holomorphic logarithm on an open ball -/

private lemma hasDerivAt_comp_of_complex {g : ℂ → ℂ} {φ : ℝ → ℂ} {g' φ' : ℂ} {u : ℝ}
    (hg : HasDerivAt g g' (φ u)) (hφ : HasDerivAt φ φ' u) :
    HasDerivAt (fun t : ℝ => g (φ t)) (g' * φ') u := by
  rw [hasDerivAt_iff_hasFDerivAt] at hg hφ ⊢
  have hcomp := (hg.restrictScalars ℝ).comp u hφ
  have hlin : ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearMap.toSpanSingleton ℂ g') ∘SL
      ContinuousLinearMap.toSpanSingleton ℝ φ' =
      ContinuousLinearMap.toSpanSingleton ℝ (g' * φ') := by
    ext
    simp [mul_comm]
  simpa only [hlin, Function.comp_def] using hcomp

private lemma exists_holomorphic_log_on_ball {h : ℂ → ℂ} {c : ℂ} {R r : ℝ}
    (hr : 0 < r) (hrR : r ≤ R)
    (hd : DifferentiableOn ℂ h (ball c R))
    (hne : ∀ z ∈ ball c R, h z ≠ 0)
    (hslit : ∀ z ∈ ball c r, h z ∈ slitPlane) :
    ∃ f : ℂ → ℂ,
      DifferentiableOn ℂ f (ball c R) ∧
      (∀ z ∈ ball c R, Complex.exp (f z) = h z) ∧
      (∀ z ∈ ball c r, f z = Complex.log (h z)) := by
  have hR : 0 < R := lt_of_lt_of_le hr hrR
  set g : ℂ → ℂ := fun z => deriv h z / h z
  have hg_an : AnalyticOnNhd ℂ g (ball c R) := by
    have hh_an : AnalyticOnNhd ℂ h (ball c R) := hd.analyticOnNhd isOpen_ball
    exact hh_an.deriv.div hh_an hne
  have hg_diff : DifferentiableOn ℂ g (ball c R) := hg_an.differentiableOn
  have hdg_cont : ContinuousOn (deriv g) (ball c R) :=
    hg_an.deriv.continuousOn
  set f : ℂ → ℂ := fun z =>
    Complex.log (h c) + ∫ u in (0 : ℝ)..1, (z - c) * g (c + (u : ℂ) * (z - c))
  have hseg_mem : ∀ {z : ℂ}, z ∈ ball c R → ∀ u ∈ Set.Icc (0 : ℝ) 1,
      c + (u : ℂ) * (z - c) ∈ ball c R := by
    intro z hz u hu
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hu.1]
    have hzc : ‖z - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hz
    calc
      u * ‖z - c‖ ≤ 1 * ‖z - c‖ := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)
      _ = ‖z - c‖ := one_mul _
      _ < R := hzc
  have hf_deriv : ∀ z₀ ∈ ball c R, HasDerivAt f (g z₀) z₀ := by
    intro z₀ hz₀
    have hz₀_lt : dist z₀ c < R := mem_ball.mp hz₀
    set δ : ℝ := (R - dist z₀ c) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    set R₁ : ℝ := dist z₀ c + δ
    have hR₁_lt : R₁ < R := by dsimp only [R₁, δ]; linarith
    have hball_sub : ball z₀ δ ⊆ closedBall c R₁ := by
      intro z hz
      rw [mem_closedBall]
      calc
        dist z c ≤ dist z z₀ + dist z₀ c := dist_triangle _ _ _
        _ ≤ δ + dist z₀ c := by linarith [mem_ball.mp hz]
        _ = R₁ := by ring
    have hK_sub : closedBall c R₁ ⊆ ball c R := closedBall_subset_ball hR₁_lt
    have hK_cpt : IsCompact (closedBall c R₁) := isCompact_closedBall c R₁
    obtain ⟨M₁, hM₁⟩ := hK_cpt.exists_bound_of_continuousOn (hg_diff.continuousOn.mono hK_sub)
    obtain ⟨M₂, hM₂⟩ := hK_cpt.exists_bound_of_continuousOn (hdg_cont.mono hK_sub)
    set B : ℝ := max M₁ 0 + R * max M₂ 0
    set F : ℂ → ℝ → ℂ := fun z u => (z - c) * g (c + (u : ℂ) * (z - c))
    set F' : ℂ → ℝ → ℂ := fun z u =>
      g (c + (u : ℂ) * (z - c)) + (u : ℂ) * (z - c) * deriv g (c + (u : ℂ) * (z - c))
    have huIoc_sub : Set.uIoc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le zero_le_one]
      exact Set.Ioc_subset_Icc_self
    have hpt_in_K : ∀ z ∈ ball z₀ δ, ∀ u ∈ Set.Icc (0 : ℝ) 1,
        c + (u : ℂ) * (z - c) ∈ closedBall c R₁ := by
      intro z hz u hu
      have hzK : dist z c ≤ R₁ := mem_closedBall.mp (hball_sub hz)
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hu.1]
      calc
        u * ‖z - c‖ ≤ 1 * ‖z - c‖ := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)
        _ = dist z c := by rw [one_mul, ← dist_eq_norm]
        _ ≤ R₁ := hzK
    have hF_diff : ∀ z ∈ ball z₀ δ, ∀ u ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun w => F w u) (F' z u) z := by
      intro z hz u hu
      have hmem : c + (u : ℂ) * (z - c) ∈ ball c R := hK_sub (hpt_in_K z hz u hu)
      have hg_at : HasDerivAt g (deriv g (c + (u : ℂ) * (z - c))) (c + (u : ℂ) * (z - c)) :=
        (hg_diff.differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt
      have hlin : HasDerivAt (fun w : ℂ => c + (u : ℂ) * (w - c)) (u : ℂ) z := by
        have h1 : HasDerivAt (fun w : ℂ => w - c) 1 z := by
          simpa using (hasDerivAt_id z).sub_const c
        have h2 : HasDerivAt (fun w : ℂ => (u : ℂ) * (w - c)) ((u : ℂ) * 1) z :=
          h1.const_mul (u : ℂ)
        simpa using h2.const_add c
      have hcomp : HasDerivAt (fun w : ℂ => g (c + (u : ℂ) * (w - c)))
          (deriv g (c + (u : ℂ) * (z - c)) * (u : ℂ)) z :=
        by simpa only [Function.comp_def] using hg_at.comp z hlin
      have hsub : HasDerivAt (fun w : ℂ => w - c) 1 z := by
        simpa using (hasDerivAt_id z).sub_const c
      exact (hsub.fun_mul hcomp).congr_deriv (by dsimp only [F']; ring)
    have hF_cont : ∀ z ∈ ball z₀ δ, ContinuousOn (F z) (Set.uIcc (0 : ℝ) 1) := by
      intro z hz
      rw [Set.uIcc_of_le zero_le_one]
      refine continuousOn_const.mul (hg_diff.continuousOn.comp ?_ ?_)
      · exact continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      · intro u hu; exact hK_sub (hpt_in_K z hz u hu)
    have hF'_cont : ContinuousOn (F' z₀) (Set.uIcc (0 : ℝ) 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      have hz₀_in : z₀ ∈ ball z₀ δ := mem_ball_self hδ
      have hmap : MapsTo (fun u : ℝ => c + (u : ℂ) * (z₀ - c)) (Set.Icc 0 1) (ball c R) :=
        fun u hu => hK_sub (hpt_in_K z₀ hz₀_in u hu)
      have hlin_cont : ContinuousOn (fun u : ℝ => c + (u : ℂ) * (z₀ - c)) (Set.Icc 0 1) :=
        continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      exact (hg_diff.continuousOn.comp hlin_cont hmap).add
        ((Complex.continuous_ofReal.continuousOn.mul continuousOn_const).mul
          (hdg_cont.comp hlin_cont hmap))
    have hderiv_int : HasDerivAt (fun z => ∫ u in (0 : ℝ)..1, F z u)
        (∫ u in (0 : ℝ)..1, F' z₀ u) z₀ := by
      refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (s := ball z₀ δ) (bound := fun _ : ℝ => B)
        (isOpen_ball.mem_nhds (mem_ball_self hδ)) ?_ ?_ ?_ ?_ ?_ ?_).2
      · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with z hz
        exact ((hF_cont z hz).mono (by
          rw [Set.uIoc_of_le zero_le_one, Set.uIcc_of_le zero_le_one]
          exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc
      · exact (hF_cont z₀ (mem_ball_self hδ)).intervalIntegrable
      · exact (hF'_cont.mono (by
          rw [Set.uIoc_of_le zero_le_one, Set.uIcc_of_le zero_le_one]
          exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc
      · refine Filter.Eventually.of_forall fun u hu z hz => ?_
        have hu' : u ∈ Set.Icc (0 : ℝ) 1 := huIoc_sub hu
        have hpt := hpt_in_K z hz u hu'
        have hzR : ‖z - c‖ ≤ R := by
          have := mem_closedBall.mp (hball_sub hz)
          rw [dist_eq_norm] at this
          linarith
        calc
          ‖F' z u‖ ≤ ‖g (c + (u : ℂ) * (z - c))‖ +
              ‖(u : ℂ) * (z - c) * deriv g (c + (u : ℂ) * (z - c))‖ := norm_add_le _ _
          _ ≤ max M₁ 0 + (1 * R) * max M₂ 0 := by
            gcongr
            · exact le_trans (hM₁ _ hpt) (le_max_left _ _)
            · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu'.1]
              exact mul_le_mul (mul_le_mul hu'.2 hzR (norm_nonneg _) zero_le_one)
                (le_trans (hM₂ _ hpt) (le_max_left _ _)) (norm_nonneg _) (by positivity)
          _ = B := by dsimp only [B]; ring
      · exact intervalIntegrable_const
      · exact Filter.Eventually.of_forall fun u hu z hz => hF_diff z hz u (huIoc_sub hu)
    have hint_eq : ∫ u in (0 : ℝ)..1, F' z₀ u = g z₀ := by
      have hftc : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => (t : ℂ) * g (c + (t : ℂ) * (z₀ - c))) (F' z₀ u) u := by
        intro u hu
        rw [Set.uIcc_of_le zero_le_one] at hu
        have hmem := hseg_mem hz₀ u hu
        have hg_at : HasDerivAt g (deriv g (c + (u : ℂ) * (z₀ - c))) (c + (u : ℂ) * (z₀ - c)) :=
          (hg_diff.differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
        have hlin : HasDerivAt (fun t : ℝ => c + (t : ℂ) * (z₀ - c)) (z₀ - c) u := by
          simpa using (h1.mul_const (z₀ - c)).const_add c
        have hcomp : HasDerivAt (fun t : ℝ => g (c + (t : ℂ) * (z₀ - c)))
            (deriv g (c + (u : ℂ) * (z₀ - c)) * (z₀ - c)) u :=
          hasDerivAt_comp_of_complex hg_at hlin
        exact (h1.fun_mul hcomp).congr_deriv (by dsimp only [F']; ring)
      have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hF'_cont.intervalIntegrable
      simpa using heval
    rw [hint_eq] at hderiv_int
    exact hderiv_int.const_add (Complex.log (h c))
  have hf_diff : DifferentiableOn ℂ f (ball c R) :=
    fun z hz => (hf_deriv z hz).differentiableAt.differentiableWithinAt
  have hexp : ∀ z ∈ ball c R, Complex.exp (f z) = h z := by
    set q : ℂ → ℂ := fun z => h z * Complex.exp (-f z)
    have hq_deriv : ∀ z ∈ ball c R, HasDerivAt q 0 z := by
      intro z hz
      have hh_at : HasDerivAt h (deriv h z) z :=
        (hd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      have he_at : HasDerivAt (fun w => Complex.exp (-f w))
          (Complex.exp (-f z) * (-g z)) z :=
        (hf_deriv z hz).neg.cexp
      have hprod := hh_at.fun_mul he_at
      refine hprod.congr_deriv ?_
      have hnz := hne z hz
      dsimp only [g]
      field_simp [hnz]
      ring
    have hq_const : ∀ z ∈ ball c R, q z = q c := fun z hz =>
      isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c R).isPreconnected
        (fun w hw => (hq_deriv w hw).differentiableAt.differentiableWithinAt)
        (fun w hw => (hq_deriv w hw).deriv) hz (mem_ball_self hR)
    have hqc : q c = 1 := by
      have hfc : f c = Complex.log (h c) := by simp [f]
      have hhc_ne : h c ≠ 0 := hne c (mem_ball_self hR)
      simp only [q, hfc, Complex.exp_neg, Complex.exp_log hhc_ne, mul_inv_cancel₀ hhc_ne]
    intro z hz
    have hqz : h z * Complex.exp (-f z) = 1 := by rw [← hqc]; exact hq_const z hz
    calc
      Complex.exp (f z) = (h z * Complex.exp (-f z)) * Complex.exp (f z) := by rw [hqz, one_mul]
      _ = h z * (Complex.exp (-f z) * Complex.exp (f z)) := by ring
      _ = h z := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hlog : ∀ z ∈ ball c r, f z = Complex.log (h z) := by
    have hsub : ball c r ⊆ ball c R := ball_subset_ball hrR
    have hlog_deriv : ∀ z ∈ ball c r, HasDerivAt (fun w => Complex.log (h w)) (g z) z := by
      intro z hz
      have hh_at : HasDerivAt h (deriv h z) z :=
        (hd.differentiableAt (isOpen_ball.mem_nhds (hsub hz))).hasDerivAt
      have hl_at := hh_at.clog (hslit z hz)
      simpa [g, div_eq_mul_inv] using hl_at
    intro z hz
    refine isOpen_ball.eqOn_of_deriv_eq (convex_ball c r).isPreconnected
      (hf_diff.mono hsub)
      (fun w hw => (hlog_deriv w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by rw [(hf_deriv w (hsub hw)).deriv, (hlog_deriv w hw).deriv])
      (mem_ball_self hr) (by simp [f]) hz
  exact ⟨f, hf_diff, hexp, hlog⟩

/-! ### Section 4: Bounds on `riemannZeta` -/

private lemma hasSum_riemannZeta_sub_one {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => ((n + 2 : ℕ) : ℂ) ^ (-s)) (riemannZeta s - 1) := by
  have hsum := LSeriesHasSum_one hs
  have hsum1 : HasSum (fun n : ℕ => LSeries.term 1 s (n + 1)) (riemannZeta s) := by
    have := (hasSum_nat_add_iff' (f := fun n => LSeries.term 1 s n) 1).mpr hsum
    simpa [LSeries.term] using this
  have hsum2 : HasSum (fun n : ℕ => LSeries.term 1 s (n + 2)) (riemannZeta s - 1) := by
    have h := (hasSum_nat_add_iff' (f := fun n => LSeries.term 1 s (n + 1)) 1).mpr hsum1
    have ht1 : LSeries.term 1 s 1 = 1 := by simp [LSeries.term]
    rw [Finset.sum_range_one, ht1] at h
    exact h
  refine hsum2.congr_fun fun n => ?_
  simp only [LSeries.term, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
    Pi.one_apply, one_div, Complex.cpow_neg]

private lemma norm_riemannZeta_sub_one_le {s : ℂ} (hs : (5 : ℝ) / 2 ≤ s.re) :
    ‖riemannZeta s - 1‖ ≤ 1 / 2 := by
  have hsum_cpow := hasSum_riemannZeta_sub_one (by linarith : 1 < s.re)
  have htele : HasSum (fun n : ℕ => (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2))) (1 / 2) := by
    have h1 : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) 1 := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
            1 - 1 / ((N : ℝ) + 1) := by
          intro N
          induction N with
          | zero => simp
          | succ n ih =>
            rw [Finset.sum_range_succ, ih]
            push_cast
            ring
        simp_rw [hpart]
        have htend : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using tendsto_const_nhds.sub htend
      · intro n
        have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [sub_nonneg]
        exact one_div_le_one_div_of_le hpos1 (by linarith)
    simpa using h1.mul_left (1 / 2 : ℝ)
  have hdom : ∀ n : ℕ, ‖((n + 2 : ℕ) : ℂ) ^ (-s)‖ ≤
      (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) := by
    intro n
    have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [show ((n + 2 : ℕ) : ℂ) = (((n : ℝ) + 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hn2_pos, neg_re]
    have h1 : ((n : ℝ) + 2) ^ (-s.re) ≤ ((n : ℝ) + 2) ^ (-(5 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : ((n : ℝ) + 2) ^ (-(5 / 2 : ℝ)) ≤
        (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) := by
      have hdiff : (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) =
          1 / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
        field_simp [hn1_pos.ne', hn2_pos.ne']
        ring
      rw [hdiff, Real.rpow_neg hn2_pos.le, one_div]
      refine inv_anti₀ (by positivity) ?_
      have hsq : (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) ^ 2 ≤ (((n : ℝ) + 2) ^ (5 / 2 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast (((n : ℝ) + 2) ^ (5 / 2 : ℝ)) 2,
          ← Real.rpow_mul hn2_pos.le]
        norm_num
        have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith [sq_nonneg ((n : ℝ) + 2), sq_nonneg (n : ℝ)]
      exact le_of_sq_le_sq hsq (Real.rpow_nonneg hn2_pos.le _)
    exact le_trans h1 h2
  have hnorm_sum : HasSum (fun n : ℕ => ‖((n + 2 : ℕ) : ℂ) ^ (-s)‖)
      (∑' n : ℕ, ‖((n + 2 : ℕ) : ℂ) ^ (-s)‖) :=
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdom htele.summable).hasSum
  calc
    ‖riemannZeta s - 1‖ = ‖∑' n : ℕ, ((n + 2 : ℕ) : ℂ) ^ (-s)‖ := by rw [hsum_cpow.tsum_eq]
    _ ≤ ∑' n : ℕ, ‖((n + 2 : ℕ) : ℂ) ^ (-s)‖ :=
      norm_tsum_le_tsum_norm hnorm_sum.summable
    _ ≤ 1 / 2 := by
      rw [← htele.tsum_eq]
      exact hnorm_sum.summable.tsum_le_tsum hdom htele.summable

private lemma riemannZeta_mem_slitPlane_and_log_le {s : ℂ} (hs : (5 : ℝ) / 2 ≤ s.re) :
    riemannZeta s ∈ slitPlane ∧ ‖Complex.log (riemannZeta s)‖ ≤ 1 := by
  have hle := norm_riemannZeta_sub_one_le hs
  have hre_pos : 0 < (riemannZeta s).re := by
    have hre_sub : |(riemannZeta s - 1).re| ≤ 1 / 2 :=
      le_trans (Complex.abs_re_le_norm _) hle
    rw [sub_re, one_re, abs_le] at hre_sub
    linarith
  refine ⟨Or.inl hre_pos, ?_⟩
  have hlog := Complex.norm_log_one_add_half_le_self hle
  rw [add_sub_cancel] at hlog
  linarith

/-- Closed-form Euler–Maclaurin summand on `[n+1, n+2]`. -/
private noncomputable def emTerm (n : ℕ) (s : ℂ) : ℂ :=
  ((n + 2 : ℕ) : ℂ) ^ (-s) -
    (((n + 1 : ℕ) : ℂ) ^ (1 - s) - ((n + 2 : ℕ) : ℂ) ^ (1 - s)) / (s - 1)

private lemma hasDerivAt_ofReal_add_cpow (a : ℝ) (c : ℂ) {u : ℝ} (hpos : 0 < a + u) :
    HasDerivAt (fun t : ℝ => (((a + t : ℝ) : ℂ) ^ c))
      (c * (((a + u : ℝ) : ℂ) ^ (c - 1))) u := by
  have hslit : (((a + u : ℝ) : ℂ)) ∈ slitPlane := Or.inl (by simpa using hpos)
  have hcpow : HasDerivAt (fun z : ℂ => z ^ c) (c * (((a + u : ℝ) : ℂ) ^ (c - 1)))
      (((a + u : ℝ) : ℂ)) := by
    simpa using (hasDerivAt_id (((a + u : ℝ) : ℂ))).cpow_const hslit
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
  have hbase : HasDerivAt (fun t : ℝ => (((a + t : ℝ) : ℂ))) 1 u := by
    simpa [Complex.ofReal_add] using h1.const_add (a : ℂ)
  simpa using hasDerivAt_comp_of_complex (g := fun z : ℂ => z ^ c)
    (φ := fun t : ℝ => ((a + t : ℝ) : ℂ)) hcpow hbase

private lemma emTerm_eq_integral (n : ℕ) {s : ℂ} (hs : s ≠ 1) :
    emTerm n s =
      (-s) * ∫ u in (0 : ℝ)..1, (u : ℂ) * ((((n : ℝ) + 1 + u : ℝ) : ℂ) ^ (-s - 1)) := by
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  set G : ℝ → ℂ := fun u =>
    (u : ℂ) * ((((n : ℝ) + 1 + u : ℝ) : ℂ) ^ (-s)) +
      ((((n : ℝ) + 1 + u : ℝ) : ℂ) ^ (1 - s)) / (s - 1)
  have hpos : ∀ u ∈ Set.uIcc (0 : ℝ) 1, 0 < ((n : ℝ) + 1) + u := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    linarith [Nat.cast_nonneg (α := ℝ) n, hu.1]
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt G ((-s) * ((u : ℂ) * ((((n : ℝ) + 1 + u : ℝ) : ℂ) ^ (-s - 1)))) u := by
    intro u hu
    have hp := hpos u hu
    have hp1 := hasDerivAt_ofReal_add_cpow ((n : ℝ) + 1) (-s) hp
    have hp2 := hasDerivAt_ofReal_add_cpow ((n : ℝ) + 1) (1 - s) hp
    have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
    have hsum := (ht.fun_mul hp1).fun_add (hp2.div_const (s - 1))
    refine hsum.congr_deriv ?_
    have hexp : (1 - s) - 1 = -s := by ring
    rw [hexp]
    field_simp [hs1]
    ring
  have hcont : ContinuousOn
      (fun u : ℝ => (-s) * ((u : ℂ) * ((((n : ℝ) + 1 + u : ℝ) : ℂ) ^ (-s - 1))))
      (Set.uIcc (0 : ℝ) 1) := by
    refine continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul ?_)
    refine ContinuousOn.cpow_const ?_ (fun u hu => Or.inl (by simpa using hpos u hu))
    exact Complex.continuous_ofReal.continuousOn.comp
      (continuousOn_const.add continuousOn_id) (mapsTo_univ _ _)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at hftc
  rw [hftc]
  simp only [G, emTerm]
  have h1 : (((n : ℝ) + 1 + 1 : ℝ) : ℂ) = ((n + 2 : ℕ) : ℂ) := by push_cast; ring
  have h0 : (((n : ℝ) + 1 + 0 : ℝ) : ℂ) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [h1, h0]
  push_cast
  field_simp [hs1]
  ring

private lemma norm_emTerm_le (n : ℕ) {s : ℂ} (hs : s ≠ 1) (hre : 0 < s.re) :
    ‖emTerm n s‖ ≤ ‖s‖ * ((n : ℝ) + 1) ^ (-s.re - 1) := by
  rw [emTerm_eq_integral n hs, norm_mul, norm_neg]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
  have hbound : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      ‖(u : ℂ) * ((((n : ℝ) + 1 + u : ℝ) : ℂ) ^ (-s - 1))‖ ≤ ((n : ℝ) + 1) ^ (-s.re - 1) := by
    intro u hu
    have hp : 0 < (n : ℝ) + 1 + u := by linarith [Nat.cast_nonneg (α := ℝ) n, hu.1]
    have hp1 : 0 < (n : ℝ) + 1 := by positivity
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1.le,
      Complex.norm_cpow_eq_rpow_re_of_pos hp]
    have hre_eq : (-s - 1).re = -s.re - 1 := by simp
    rw [hre_eq]
    have hpow : ((n : ℝ) + 1 + u) ^ (-s.re - 1) ≤ ((n : ℝ) + 1) ^ (-s.re - 1) :=
      Real.rpow_le_rpow_of_nonpos hp1 (by linarith [hu.1]) (by linarith)
    calc
      u * ((n : ℝ) + 1 + u) ^ (-s.re - 1)
          ≤ 1 * ((n : ℝ) + 1) ^ (-s.re - 1) :=
            mul_le_mul hu.2 hpow (Real.rpow_nonneg hp.le _) zero_le_one
      _ = ((n : ℝ) + 1) ^ (-s.re - 1) := one_mul _
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := ((n : ℝ) + 1) ^ (-s.re - 1))
    (fun u hu => hbound u (by rwa [Set.uIoc_of_le zero_le_one] at hu))

private lemma emTerm_differentiableOn (n : ℕ) :
    DifferentiableOn ℂ (emTerm n) {s : ℂ | s ≠ 1} := by
  intro s hs
  have h1 : (((n + 2 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : (((n + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1 : DifferentiableAt ℂ (fun z : ℂ => ((n + 2 : ℕ) : ℂ) ^ (-z)) s :=
    (differentiableAt_id.neg).const_cpow (Or.inl h1)
  have hd2 : DifferentiableAt ℂ (fun z : ℂ => ((n + 1 : ℕ) : ℂ) ^ (1 - z)) s :=
    ((differentiableAt_const 1).sub differentiableAt_id).const_cpow (Or.inl h2)
  have hd3 : DifferentiableAt ℂ (fun z : ℂ => ((n + 2 : ℕ) : ℂ) ^ (1 - z)) s :=
    ((differentiableAt_const 1).sub differentiableAt_id).const_cpow (Or.inl h1)
  have hd_div : DifferentiableAt ℂ
      (fun z : ℂ => (((n + 1 : ℕ) : ℂ) ^ (1 - z) - ((n + 2 : ℕ) : ℂ) ^ (1 - z)) / (z - 1)) s :=
    (hd2.sub hd3).div (differentiableAt_id.sub (differentiableAt_const 1)) (sub_ne_zero.mpr hs)
  exact (hd1.sub hd_div).differentiableWithinAt

private lemma riemannZeta_eq_em_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = 1 + (s - 1)⁻¹ + ∑' n : ℕ, emTerm n s := by
  have hsne : s ≠ 1 := fun h => by rw [h, one_re] at hs; exact lt_irrefl 1 hs
  have hsum2 := hasSum_riemannZeta_sub_one hs
  have htele : HasSum
      (fun n : ℕ => (((n + 1 : ℕ) : ℂ) ^ (1 - s) - ((n + 2 : ℕ) : ℂ) ^ (1 - s)) / (s - 1))
      ((s - 1)⁻¹) := by
    have htele0 : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N,
        (((k + 1 : ℕ) : ℂ) ^ (1 - s) - ((k + 2 : ℕ) : ℂ) ^ (1 - s))) atTop (𝓝 1) := by
      have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N,
          (((k + 1 : ℕ) : ℂ) ^ (1 - s) - ((k + 2 : ℕ) : ℂ) ^ (1 - s)) =
          1 - ((N + 1 : ℕ) : ℂ) ^ (1 - s) := by
        intro N
        induction N with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          ring
      simp_rw [hpart]
      have htend0 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hnorm : ∀ N : ℕ, ‖((N + 1 : ℕ) : ℂ) ^ (1 - s)‖ = ((N : ℝ) + 1) ^ (1 - s.re) := by
          intro N
          rw [show ((N + 1 : ℕ) : ℂ) = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
          simp
        simp_rw [hnorm]
        have h1 : Tendsto (fun x : ℝ => x ^ (1 - s.re)) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop (by linarith : 0 < -(1 - s.re))).congr
            (fun x => by congr 1; ring)
        exact h1.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub htend0
    have htele_div : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N,
        (((k + 1 : ℕ) : ℂ) ^ (1 - s) - ((k + 2 : ℕ) : ℂ) ^ (1 - s)) / (s - 1))
        atTop (𝓝 ((s - 1)⁻¹)) := by
      have h := htele0.div_const (s - 1)
      rw [one_div] at h
      exact h.congr fun N => by rw [Finset.sum_div]
    have hsumm : Summable (fun n : ℕ =>
        (((n + 1 : ℕ) : ℂ) ^ (1 - s) - ((n + 2 : ℕ) : ℂ) ^ (1 - s)) / (s - 1)) := by
      have hsumm_em : Summable (fun n : ℕ => emTerm n s) := by
        have hdom : Summable (fun n : ℕ => ‖s‖ * ((n : ℝ) + 1) ^ (-s.re - 1)) := by
          have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ (s.re + 1))⁻¹) :=
            Real.summable_nat_rpow_inv.mpr (by linarith)
          have h2 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (s.re + 1))⁻¹) :=
            (summable_nat_add_iff 1).mpr h1
          refine (h2.mul_left ‖s‖).congr fun n => ?_
          push_cast
          rw [← Real.rpow_neg (by positivity)]
          congr 2; ring
        exact Summable.of_norm_bounded hdom (fun n => norm_emTerm_le n hsne (by linarith))
      have hsub := hsum2.summable.sub hsumm_em
      refine hsub.congr fun n => ?_
      dsimp only [emTerm]
      ring
    exact hasSum_iff_tendsto_nat_of_summable_norm hsumm.norm |>.mpr htele_div
  have hcomb : HasSum (fun n : ℕ => emTerm n s) ((riemannZeta s - 1) - (s - 1)⁻¹) :=
    hsum2.sub htele
  have heq := hcomb.tsum_eq
  linear_combination -heq

private lemma riemannZeta_eq_em_of_pos_im {s : ℂ} (hre : (1 : ℝ) / 4 < s.re) (him : 0 < s.im) :
    riemannZeta s = 1 + (s - 1)⁻¹ + ∑' n : ℕ, emTerm n s := by
  set M : ℝ := max (s.re + 2) (max (s.im + 2) 4)
  set U : Set ℂ := {z : ℂ | (1 : ℝ) / 4 < z.re ∧ z.re < M ∧ 0 < z.im ∧ z.im < M}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)))
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    simp only [U, Set.mem_ofPred_eq, add_re, smul_re, smul_eq_mul, add_im, smul_im] at hx hy ⊢
    rcases hx with ⟨hx1, hx2, hx3, hx4⟩
    rcases hy with ⟨hy1, hy2, hy3, hy4⟩
    have hlt : ∀ {p q L : ℝ}, L < p → L < q → L < a * p + b * q := fun {p q L} hp hq => by
      have hL : L = a * L + b * L := by rw [← add_mul, hab, one_mul]
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        rw [ha0, hb1]; linarith
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have h1 : a * L < a * p := mul_lt_mul_of_pos_left hp ha_pos
        have h2 : b * L ≤ b * q := mul_le_mul_of_nonneg_left hq.le hb
        linarith
    have hgt : ∀ {p q R : ℝ}, p < R → q < R → a * p + b * q < R := fun {p q R} hp hq => by
      have hR : R = a * R + b * R := by rw [← add_mul, hab, one_mul]
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        rw [ha0, hb1]; linarith
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have h1 : a * p < a * R := mul_lt_mul_of_pos_left hp ha_pos
        have h2 : b * q ≤ b * R := mul_le_mul_of_nonneg_left hq.le hb
        linarith
    exact ⟨hlt hx1 hy1, hgt hx2 hy2, hlt hx3 hy3, hgt hx4 hy4⟩
  have hU_ne1 : ∀ z ∈ U, z ≠ 1 := by
    intro z hz h1
    subst h1
    have : (0 : ℝ) < (1 : ℂ).im := hz.2.2.1
    simp at this
  have hU_norm : ∀ z ∈ U, ‖z‖ ≤ 2 * M := by
    intro z hz
    have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _))
    have h1 : |z.re| ≤ M := abs_le.mpr ⟨by linarith [hz.1], hz.2.1.le⟩
    have h2 : |z.im| ≤ M := abs_le.mpr ⟨by linarith [hz.2.2.1], hz.2.2.2.le⟩
    calc
      ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      _ ≤ M + M := add_le_add h1 h2
      _ = 2 * M := by ring
  set F : ℂ → ℂ := fun z => 1 + (z - 1)⁻¹ + ∑' n : ℕ, emTerm n z
  have hF_diff : DifferentiableOn ℂ F U := by
    have h1 : DifferentiableOn ℂ (fun z : ℂ => 1 + (z - 1)⁻¹) U :=
      (differentiableOn_const 1).add
        ((differentiableOn_id.sub (differentiableOn_const 1)).inv
          (fun z hz => sub_ne_zero.mpr (hU_ne1 z hz)))
    have h2 : DifferentiableOn ℂ (fun z : ℂ => ∑' n : ℕ, emTerm n z) U := by
      have hdom : Summable (fun n : ℕ => (2 * M) * ((n : ℝ) + 1) ^ (-(5 / 4 : ℝ))) := by
        have hs1 : Summable (fun n : ℕ => ((n : ℝ) ^ ((5 : ℝ) / 4))⁻¹) :=
          Real.summable_nat_rpow_inv.mpr (by norm_num)
        have hs2 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 4))⁻¹) :=
          (summable_nat_add_iff 1).mpr hs1
        refine (hs2.mul_left (2 * M)).congr fun n => ?_
        push_cast
        rw [← Real.rpow_neg (by positivity)]
      refine Complex.differentiableOn_tsum_of_summable_norm hdom
        (fun n => (emTerm_differentiableOn n).mono hU_ne1) hU_open (fun n z hz => ?_)
      have hne := hU_ne1 z hz
      have hre_pos : 0 < z.re := by linarith [hz.1]
      calc
        ‖emTerm n z‖ ≤ ‖z‖ * ((n : ℝ) + 1) ^ (-z.re - 1) := norm_emTerm_le n hne hre_pos
        _ ≤ (2 * M) * ((n : ℝ) + 1) ^ (-(5 / 4 : ℝ)) := by
          apply mul_le_mul (hU_norm z hz) _ (Real.rpow_nonneg (by positivity) _)
          · have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num)
              (le_trans (le_max_right _ _) (le_max_right _ _))
            linarith
          · exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
              (by linarith [hz.1])
    exact h1.add h2
  have hzeta_an : AnalyticOnNhd ℂ riemannZeta U :=
    (differentiableOn_riemannZeta.mono hU_ne1).analyticOnNhd hU_open
  have hF_an : AnalyticOnNhd ℂ F U := hF_diff.analyticOnNhd hU_open
  set z₀ : ℂ := (2 : ℂ) + Complex.I
  have hz₀_U : z₀ ∈ U := by
    have hM4 : 4 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    simp only [U, z₀, Set.mem_ofPred_eq, add_re, re_ofNat, I_re, add_zero, add_im, im_ofNat, I_im,
      zero_add]
    refine ⟨by norm_num, by linarith, by norm_num, by linarith⟩
  have hev : riemannZeta =ᶠ[𝓝 z₀] F := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (x := z₀) (by norm_num : (0 : ℝ) < 1 / 2))] with z hz
    have hre1 : 1 < z.re := by
      have hdist : |z.re - 2| < 1 / 2 := by
        have h1 := mem_ball.mp hz
        rw [dist_eq_norm] at h1
        calc
          |z.re - 2| = |(z - z₀).re| := by simp [z₀]
          _ ≤ ‖z - z₀‖ := Complex.abs_re_le_norm _
          _ < 1 / 2 := h1
      rw [abs_lt] at hdist
      linarith
    exact riemannZeta_eq_em_of_one_lt_re hre1
  have hs_U : s ∈ U := by
    have hM1 : s.re + 2 ≤ M := le_max_left _ _
    have hM2 : s.im + 2 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    exact ⟨hre, by linarith, him, by linarith⟩
  exact hzeta_an.eqOn_of_preconnected_of_eventuallyEq hF_an hU_conv.isPreconnected hz₀_U hev hs_U

private lemma riemannZeta_eq_em_of_neg_im {s : ℂ} (hre : (1 : ℝ) / 4 < s.re) (him : s.im < 0) :
    riemannZeta s = 1 + (s - 1)⁻¹ + ∑' n : ℕ, emTerm n s := by
  set M : ℝ := max (s.re + 2) (max (-s.im + 2) 4)
  set U : Set ℂ := {z : ℂ | (1 : ℝ) / 4 < z.re ∧ z.re < M ∧ -M < z.im ∧ z.im < 0}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)))
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    simp only [U, Set.mem_ofPred_eq, add_re, smul_re, smul_eq_mul, add_im, smul_im] at hx hy ⊢
    rcases hx with ⟨hx1, hx2, hx3, hx4⟩
    rcases hy with ⟨hy1, hy2, hy3, hy4⟩
    have hlt : ∀ {p q L : ℝ}, L < p → L < q → L < a * p + b * q := fun {p q L} hp hq => by
      have hL : L = a * L + b * L := by rw [← add_mul, hab, one_mul]
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        rw [ha0, hb1]; linarith
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have h1 : a * L < a * p := mul_lt_mul_of_pos_left hp ha_pos
        have h2 : b * L ≤ b * q := mul_le_mul_of_nonneg_left hq.le hb
        linarith
    have hgt : ∀ {p q R : ℝ}, p < R → q < R → a * p + b * q < R := fun {p q R} hp hq => by
      have hR : R = a * R + b * R := by rw [← add_mul, hab, one_mul]
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        rw [ha0, hb1]; linarith
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have h1 : a * p < a * R := mul_lt_mul_of_pos_left hp ha_pos
        have h2 : b * q ≤ b * R := mul_le_mul_of_nonneg_left hq.le hb
        linarith
    exact ⟨hlt hx1 hy1, hgt hx2 hy2, hlt hx3 hy3, hgt hx4 hy4⟩
  have hU_ne1 : ∀ z ∈ U, z ≠ 1 := by
    intro z hz h1
    subst h1
    have : (1 : ℂ).im < 0 := hz.2.2.2
    simp at this
  have hU_norm : ∀ z ∈ U, ‖z‖ ≤ 2 * M := by
    intro z hz
    have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _))
    have h1 : |z.re| ≤ M := abs_le.mpr ⟨by linarith [hz.1], hz.2.1.le⟩
    have h2 : |z.im| ≤ M := abs_le.mpr ⟨hz.2.2.1.le, by linarith [hz.2.2.2]⟩
    calc
      ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      _ ≤ M + M := add_le_add h1 h2
      _ = 2 * M := by ring
  set F : ℂ → ℂ := fun z => 1 + (z - 1)⁻¹ + ∑' n : ℕ, emTerm n z
  have hF_diff : DifferentiableOn ℂ F U := by
    have h1 : DifferentiableOn ℂ (fun z : ℂ => 1 + (z - 1)⁻¹) U :=
      (differentiableOn_const 1).add
        ((differentiableOn_id.sub (differentiableOn_const 1)).inv
          (fun z hz => sub_ne_zero.mpr (hU_ne1 z hz)))
    have h2 : DifferentiableOn ℂ (fun z : ℂ => ∑' n : ℕ, emTerm n z) U := by
      have hdom : Summable (fun n : ℕ => (2 * M) * ((n : ℝ) + 1) ^ (-(5 / 4 : ℝ))) := by
        have hs1 : Summable (fun n : ℕ => ((n : ℝ) ^ ((5 : ℝ) / 4))⁻¹) :=
          Real.summable_nat_rpow_inv.mpr (by norm_num)
        have hs2 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 4))⁻¹) :=
          (summable_nat_add_iff 1).mpr hs1
        refine (hs2.mul_left (2 * M)).congr fun n => ?_
        push_cast
        rw [← Real.rpow_neg (by positivity)]
      refine Complex.differentiableOn_tsum_of_summable_norm hdom
        (fun n => (emTerm_differentiableOn n).mono hU_ne1) hU_open (fun n z hz => ?_)
      have hne := hU_ne1 z hz
      have hre_pos : 0 < z.re := by linarith [hz.1]
      calc
        ‖emTerm n z‖ ≤ ‖z‖ * ((n : ℝ) + 1) ^ (-z.re - 1) := norm_emTerm_le n hne hre_pos
        _ ≤ (2 * M) * ((n : ℝ) + 1) ^ (-(5 / 4 : ℝ)) := by
          apply mul_le_mul (hU_norm z hz) _ (Real.rpow_nonneg (by positivity) _)
          · have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num)
              (le_trans (le_max_right _ _) (le_max_right _ _))
            linarith
          · exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
              (by linarith [hz.1])
    exact h1.add h2
  have hzeta_an : AnalyticOnNhd ℂ riemannZeta U :=
    (differentiableOn_riemannZeta.mono hU_ne1).analyticOnNhd hU_open
  have hF_an : AnalyticOnNhd ℂ F U := hF_diff.analyticOnNhd hU_open
  set z₀ : ℂ := (2 : ℂ) - Complex.I
  have hz₀_U : z₀ ∈ U := by
    have hM4 : 4 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    simp only [U, z₀, Set.mem_ofPred_eq, sub_re, re_ofNat, I_re, sub_zero, sub_im, im_ofNat, I_im,
      zero_sub]
    refine ⟨by norm_num, by linarith, by linarith, by norm_num⟩
  have hev : riemannZeta =ᶠ[𝓝 z₀] F := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (x := z₀) (by norm_num : (0 : ℝ) < 1 / 2))] with z hz
    have hre1 : 1 < z.re := by
      have hdist : |z.re - 2| < 1 / 2 := by
        have h1 := mem_ball.mp hz
        rw [dist_eq_norm] at h1
        calc
          |z.re - 2| = |(z - z₀).re| := by simp [z₀]
          _ ≤ ‖z - z₀‖ := Complex.abs_re_le_norm _
          _ < 1 / 2 := h1
      rw [abs_lt] at hdist
      linarith
    exact riemannZeta_eq_em_of_one_lt_re hre1
  have hs_U : s ∈ U := by
    have hM1 : s.re + 2 ≤ M := le_max_left _ _
    have hM2 : -s.im + 2 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    exact ⟨hre, by linarith, by linarith, him⟩
  exact hzeta_an.eqOn_of_preconnected_of_eventuallyEq hF_an hU_conv.isPreconnected hz₀_U hev hs_U

private lemma tsum_rpow_neg_three_halves_le :
    (∑' n : ℕ, ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))) ≤ 3 := by
  have hsumm : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
    have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    have h2 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2))⁻¹) :=
      (summable_nat_add_iff 1).mpr h1
    refine h2.congr fun n => ?_
    push_cast
    rw [← Real.rpow_neg (by positivity)]
  rw [hsumm.tsum_eq_zero_add]
  have h0 : ((0 : ℕ) : ℝ) + 1 = 1 := by norm_num
  rw [h0, Real.one_rpow]
  have htele : HasSum
      (fun n : ℕ => 2 * (1 / Real.sqrt ((n : ℝ) + 1) - 1 / Real.sqrt ((n : ℝ) + 2))) 2 := by
    have h1 : HasSum (fun n : ℕ => 1 / Real.sqrt ((n : ℝ) + 1) - 1 / Real.sqrt ((n : ℝ) + 2)) 1 := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N,
            (1 / Real.sqrt ((k : ℝ) + 1) - 1 / Real.sqrt ((k : ℝ) + 2)) =
            1 - 1 / Real.sqrt ((N : ℝ) + 1) := by
          intro N
          induction N with
          | zero => simp
          | succ n ih =>
            rw [Finset.sum_range_succ, ih]
            push_cast
            ring
        simp_rw [hpart]
        have htend : Tendsto (fun N : ℕ => 1 / Real.sqrt ((N : ℝ) + 1)) atTop (𝓝 0) := by
          have hsq : Tendsto (fun N : ℕ => Real.sqrt ((N : ℝ) + 1)) atTop atTop :=
            Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          exact (tendsto_inv_atTop_zero.comp hsq).congr (fun N => by simp [one_div])
        simpa using tendsto_const_nhds.sub htend
      · intro n
        rw [sub_nonneg]
        exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_le_sqrt (by linarith))
    simpa using h1.mul_left 2
  have hdom : ∀ n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ)) ≤
      2 * (1 / Real.sqrt ((n : ℝ) + 1) - 1 / Real.sqrt ((n : ℝ) + 2)) := by
    intro n
    set a : ℝ := (n : ℝ) + 1
    have ha : 0 < a := by positivity
    have ha1 : 0 < a + 1 := by positivity
    have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
    have hsqa1 : 0 < Real.sqrt (a + 1) := Real.sqrt_pos.mpr ha1
    have hcast : ((n + 1 : ℕ) : ℝ) + 1 = a + 1 := by dsimp only [a]; push_cast; ring
    have hcast2 : (n : ℝ) + 2 = a + 1 := by dsimp only [a]; ring
    rw [hcast, hcast2]
    have hpow : (a + 1) ^ (-(3 / 2 : ℝ)) = 1 / ((a + 1) * Real.sqrt (a + 1)) := by
      rw [Real.rpow_neg ha1.le, one_div]
      congr 1
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ha1, Real.rpow_one,
        Real.sqrt_eq_rpow]
    rw [hpow]
    have hdiff : 2 * (1 / Real.sqrt a - 1 / Real.sqrt (a + 1)) =
        2 / (Real.sqrt a * Real.sqrt (a + 1) * (Real.sqrt (a + 1) + Real.sqrt a)) := by
      have hsum_pos : 0 < Real.sqrt (a + 1) + Real.sqrt a := by positivity
      have hmul : (Real.sqrt (a + 1) - Real.sqrt a) * (Real.sqrt (a + 1) + Real.sqrt a) = 1 := by
        nlinarith [Real.sq_sqrt ha.le, Real.sq_sqrt ha1.le]
      field_simp [hsqa.ne', hsqa1.ne', hsum_pos.ne']
      linarith
    rw [hdiff, div_le_div_iff₀ (by positivity) (by positivity)]
    have hle : Real.sqrt a ≤ Real.sqrt (a + 1) := Real.sqrt_le_sqrt (by linarith)
    have h1 : Real.sqrt a * (Real.sqrt (a + 1) + Real.sqrt a) ≤ 2 * (a + 1) := by
      nlinarith [Real.mul_self_sqrt ha.le, Real.mul_self_sqrt ha1.le]
    have h2 := mul_le_mul_of_nonneg_right h1 hsqa1.le
    linarith
  have htail : (∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ))) ≤ 2 := by
    have hsumm_shift : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ))) :=
      (summable_nat_add_iff 1).mpr hsumm
    calc
      (∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ)))
          ≤ ∑' n : ℕ, 2 * (1 / Real.sqrt ((n : ℝ) + 1) - 1 / Real.sqrt ((n : ℝ) + 2)) :=
            hsumm_shift.tsum_le_tsum hdom htele.summable
      _ = 2 := htele.tsum_eq
  linarith

private lemma norm_riemannZeta_le_linear {s : ℂ} (hre : (1 : ℝ) / 2 ≤ s.re)
    (him : 5 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 2 + 3 * ‖s‖ := by
  have hsne : s ≠ 1 := by
    intro h1
    rw [h1, one_im, abs_zero] at him
    linarith
  have heq : riemannZeta s = 1 + (s - 1)⁻¹ + ∑' n : ℕ, emTerm n s := by
    rcases lt_or_gt_of_ne (show s.im ≠ 0 by intro h0; rw [h0, abs_zero] at him; linarith) with
      hneg | hpos
    · exact riemannZeta_eq_em_of_neg_im (by linarith) hneg
    · exact riemannZeta_eq_em_of_pos_im (by linarith) hpos
  rw [heq]
  have hinv : ‖(s - 1)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    have h1 : (1 : ℝ) ≤ ‖s - 1‖ := by
      calc
        (1 : ℝ) ≤ 5 := by norm_num
        _ ≤ |s.im| := him
        _ = |(s - 1).im| := by simp
        _ ≤ ‖s - 1‖ := Complex.abs_im_le_norm _
    exact inv_le_one_of_one_le₀ h1
  have hdom : Summable (fun n : ℕ => ‖s‖ * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
    have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    have h2 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2))⁻¹) :=
      (summable_nat_add_iff 1).mpr h1
    refine (h2.mul_left ‖s‖).congr fun n => ?_
    push_cast
    rw [← Real.rpow_neg (by positivity)]
  have hbound : ∀ n : ℕ, ‖emTerm n s‖ ≤ ‖s‖ * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
    intro n
    calc
      ‖emTerm n s‖ ≤ ‖s‖ * ((n : ℝ) + 1) ^ (-s.re - 1) := norm_emTerm_le n hsne (by linarith)
      _ ≤ ‖s‖ * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg s)
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
          (by linarith)
  have htsum_le : ‖∑' n : ℕ, emTerm n s‖ ≤ 3 * ‖s‖ := by
    have hs_em : Summable (fun n : ℕ => ‖emTerm n s‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hdom
    calc
      ‖∑' n : ℕ, emTerm n s‖ ≤ ∑' n : ℕ, ‖emTerm n s‖ := norm_tsum_le_tsum_norm hs_em
      _ ≤ ∑' n : ℕ, ‖s‖ * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := hs_em.tsum_le_tsum hbound hdom
      _ = ‖s‖ * ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := tsum_mul_left
      _ ≤ ‖s‖ * 3 := mul_le_mul_of_nonneg_left tsum_rpow_neg_three_halves_le (norm_nonneg s)
      _ = 3 * ‖s‖ := by ring
  calc
    ‖1 + (s - 1)⁻¹ + ∑' n : ℕ, emTerm n s‖
        ≤ ‖(1 : ℂ) + (s - 1)⁻¹‖ + ‖∑' n : ℕ, emTerm n s‖ := norm_add_le _ _
    _ ≤ (‖(1 : ℂ)‖ + ‖(s - 1)⁻¹‖) + 3 * ‖s‖ := add_le_add (norm_add_le _ _) htsum_le
    _ ≤ (1 + 1) + 3 * ‖s‖ := by rw [norm_one]; linarith
    _ = 2 + 3 * ‖s‖ := by ring

/-! ### Section 5: Large-`|t|` bound via local logarithm, Borel–Carathéodory, and Hadamard -/

private lemma norm_inverseZeta_large {ε : ℝ} (hε : 0 < ε) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ T : ℝ, 0 ≤ T → RiemannHypothesisUpTo (T + 100) →
        ∀ σ t : ℝ, (σ = 3 / 4 ∨ σ = 1) → 10 ≤ |t| → |t| ≤ T →
          ‖inverseZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C₁ * (|t| + 3) ^ ε := by
  set α : ℝ := Real.log ((9 / 4 : ℝ) / (1 / 2 : ℝ)) / Real.log ((19 / 8 : ℝ) / (1 / 2 : ℝ))
  have hlog_num_pos : 0 < Real.log ((9 / 4 : ℝ) / (1 / 2 : ℝ)) := Real.log_pos (by norm_num)
  have hlog_den_pos : 0 < Real.log ((19 / 8 : ℝ) / (1 / 2 : ℝ)) := Real.log_pos (by norm_num)
  have hα0 : 0 < α := div_pos hlog_num_pos hlog_den_pos
  have hα1 : α < 1 := by
    rw [div_lt_one hlog_den_pos]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  set K₀ : ℝ := 153 + 76 * Real.log 7
  have hK₀_ge1 : 1 ≤ K₀ := by
    have hlog7_nn : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num)
    dsimp only [K₀]
    linarith
  set K : ℝ := (9 / 2 : ℝ) * K₀ ^ α
  have hK_nn : 0 ≤ K := by positivity
  obtain ⟨D, hD_pos, hD⟩ := sublinear_rpow_le hK_nn hα0 hα1 hε
  refine ⟨Real.exp D, Real.exp_pos D, fun T hT hRH σ t hσ ht10 htT => ?_⟩
  set c : ℂ := (3 : ℂ) + (t : ℂ) * Complex.I
  set R' : ℝ := 79 / 32
  set R : ℝ := 39 / 16
  set r₃ : ℝ := 19 / 8
  set r₂ : ℝ := 9 / 4
  set r₁ : ℝ := 1 / 2
  have hball_re : ∀ z ∈ ball c R', (17 : ℝ) / 32 < z.re := by
    intro z hz
    have h1 : |z.re - 3| < R' := by
      have hdist := mem_ball.mp hz
      rw [dist_eq_norm] at hdist
      calc
        |z.re - 3| = |(z - c).re| := by simp [c]
        _ ≤ ‖z - c‖ := Complex.abs_re_le_norm _
        _ < R' := hdist
    rw [abs_lt] at h1
    dsimp only [R'] at h1
    linarith
  have hball_im : ∀ z ∈ ball c R', 7 < |z.im| ∧ |z.im| ≤ T + 100 := by
    intro z hz
    have h1 : |z.im - t| < R' := by
      have hdist := mem_ball.mp hz
      rw [dist_eq_norm] at hdist
      calc
        |z.im - t| = |(z - c).im| := by simp [c]
        _ ≤ ‖z - c‖ := Complex.abs_im_le_norm _
        _ < R' := hdist
    have htri1 : |t| - |z.im - t| ≤ |z.im| := by
      have := abs_sub_abs_le_abs_sub t z.im
      rw [abs_sub_comm] at this
      linarith
    have htri2 : |z.im| ≤ |t| + |z.im - t| := by
      have h := abs_add_le (z.im - t) t
      rw [sub_add_cancel] at h
      linarith
    dsimp only [R'] at h1
    exact ⟨by linarith, by linarith⟩
  have hball_ne1 : ∀ z ∈ ball c R', z ≠ 1 := by
    intro z hz h1
    have him := (hball_im z hz).1
    rw [h1, one_im, abs_zero] at him
    linarith
  have hball_nz : ∀ z ∈ ball c R', riemannZeta z ≠ 0 := by
    intro z hz h0
    by_cases h1 : 1 ≤ z.re
    · exact riemannZeta_ne_zero_of_one_le_re h1 h0
    · push Not at h1
      have hre := hball_re z hz
      have hhalf := hRH z h0 (by linarith) h1 (hball_im z hz).2
      linarith
  have hslit_small : ∀ z ∈ ball c r₁, riemannZeta z ∈ slitPlane := by
    intro z hz
    have hre : (5 : ℝ) / 2 ≤ z.re := by
      have h1 : |z.re - 3| < r₁ := by
        have hdist := mem_ball.mp hz
        rw [dist_eq_norm] at hdist
        calc
          |z.re - 3| = |(z - c).re| := by simp [c]
          _ ≤ ‖z - c‖ := Complex.abs_re_le_norm _
          _ < r₁ := hdist
      rw [abs_lt] at h1
      dsimp only [r₁] at h1
      linarith
    exact (riemannZeta_mem_slitPlane_and_log_le hre).1
  obtain ⟨f, hf_diff, hf_exp, hf_log⟩ :=
    exists_holomorphic_log_on_ball (r := r₁) (R := R')
      (by dsimp only [r₁]; norm_num) (by dsimp only [r₁, R']; norm_num)
      (differentiableOn_riemannZeta.mono hball_ne1) hball_nz hslit_small
  have hb₁ : ∀ z ∈ closedBall c r₁, ‖f z‖ ≤ 1 := by
    have hre_small : ∀ z ∈ closedBall c r₁, (5 : ℝ) / 2 ≤ z.re := by
      intro z hz
      have h1 : |z.re - 3| ≤ r₁ := by
        have hdist := mem_closedBall.mp hz
        rw [dist_eq_norm] at hdist
        calc
          |z.re - 3| = |(z - c).re| := by simp [c]
          _ ≤ ‖z - c‖ := Complex.abs_re_le_norm _
          _ ≤ r₁ := hdist
      rw [abs_le] at h1
      dsimp only [r₁] at h1
      linarith
    intro z hz
    have hz_ball : z ∈ ball c R' := closedBall_subset_ball (by dsimp only [r₁, R']; norm_num) hz
    have hf_cont_at : ContinuousAt f z :=
      (hf_diff.differentiableAt (isOpen_ball.mem_nhds hz_ball)).continuousAt
    have hlog_cont_at : ContinuousAt (fun w => Complex.log (riemannZeta w)) z := by
      have hζ_cont : ContinuousAt riemannZeta z :=
        (differentiableAt_riemannZeta (hball_ne1 z hz_ball)).continuousAt
      have hcl : ContinuousAt Complex.log (riemannZeta z) :=
        (Complex.hasDerivAt_log (riemannZeta_mem_slitPlane_and_log_le (hre_small z hz)).1).continuousAt
      exact hcl.comp hζ_cont
    have heq_z : f z = Complex.log (riemannZeta z) := by
      have hz_cl : z ∈ closure (ball c r₁) := by
        rwa [closure_ball c (by dsimp only [r₁]; norm_num)]
      obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hz_cl
      have h1 : Tendsto (fun n => f (u n)) atTop (𝓝 (f z)) := hf_cont_at.tendsto.comp hu_lim
      have h2 : Tendsto (fun n => Complex.log (riemannZeta (u n))) atTop
          (𝓝 (Complex.log (riemannZeta z))) := hlog_cont_at.tendsto.comp hu_lim
      have heq_u : (fun n => f (u n)) = (fun n => Complex.log (riemannZeta (u n))) :=
        funext fun n => hf_log (u n) (hu_mem n)
      rw [heq_u] at h1
      exact tendsto_nhds_unique h1 h2
    rw [heq_z]
    exact (riemannZeta_mem_slitPlane_and_log_le (hre_small z hz)).2
  have hlog3_ge1 : 1 ≤ Real.log (|t| + 3) := by
    have he3 : Real.exp 1 ≤ |t| + 3 := by
      have := Real.exp_one_lt_d9
      linarith [abs_nonneg t]
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (|t| + 3) := Real.log_le_log (Real.exp_pos 1) he3
  have hfc_le1 : ‖f c‖ ≤ 1 := hb₁ c (mem_closedBall_self (by dsimp only [r₁]; norm_num))
  set A : ℝ := 1 + Real.log 7 + Real.log (|t| + 3)
  have hA_pos : 0 < A := by
    have hlog7_nn : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num)
    dsimp only [A]
    linarith
  have hre_f : ∀ z ∈ ball c R, (f z).re ≤ (f c).re + A := by
    intro z hz
    have hz' : z ∈ ball c R' := ball_subset_ball (by dsimp only [R, R']; norm_num) hz
    have hζ_nz : 0 < ‖riemannZeta z‖ := norm_pos_iff.mpr (hball_nz z hz')
    have hre_eq : (f z).re = Real.log ‖riemannZeta z‖ := by
      rw [← hf_exp z hz', Complex.norm_exp, Real.log_exp]
    have hnorm_z : ‖z‖ ≤ |t| + 6 := by
      have hdist : ‖z - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hz
      have hc_norm : ‖c‖ ≤ 3 + |t| := by
        calc
          ‖c‖ ≤ ‖(3 : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = 3 + |t| := by simp [Complex.norm_real]
      have htri : ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by simpa using norm_add_le (z - c) c
      dsimp only [R] at hdist
      linarith
    have hζ_le : ‖riemannZeta z‖ ≤ 7 * (|t| + 3) := by
      have hlin := norm_riemannZeta_le_linear (s := z) (by linarith [hball_re z hz'])
        (by linarith [(hball_im z hz').1])
      linarith [abs_nonneg t]
    have hlog_le : Real.log ‖riemannZeta z‖ ≤ Real.log 7 + Real.log (|t| + 3) := by
      calc
        Real.log ‖riemannZeta z‖ ≤ Real.log (7 * (|t| + 3)) :=
          Real.log_le_log hζ_nz hζ_le
        _ = Real.log 7 + Real.log (|t| + 3) :=
          Real.log_mul (by norm_num) (by positivity)
    have hfc_re : -(f c).re ≤ 1 := by
      have := neg_le_abs (f c).re
      have := le_trans this (Complex.abs_re_le_norm (f c))
      linarith
    rw [hre_eq]
    dsimp only [A]
    linarith
  have hb₃ : ∀ z ∈ closedBall c r₃, ‖f z‖ ≤ K₀ * Real.log (|t| + 3) := by
    intro z hz
    have hbc := borel_caratheodory (f := f) (c := c) (r := r₃) (R := R) (A := A)
      (by dsimp only [r₃]; norm_num) (by dsimp only [r₃, R]; norm_num) hA_pos
      (hf_diff.mono (ball_subset_ball (by dsimp only [R, R']; norm_num))) hre_f z hz
    have hcoef : 2 * r₃ / (R - r₃) = 76 := by dsimp only [r₃, R]; norm_num
    rw [hcoef] at hbc
    have hlog7_nn : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num)
    dsimp only [A, K₀] at hbc ⊢
    nlinarith
  have hM₃_ge1 : 1 ≤ K₀ * Real.log (|t| + 3) := by nlinarith
  have hb₂ := hadamard_three_circles (f := f) (c := c)
    (r₁ := r₁) (r₂ := r₂) (r₃ := r₃) (R' := R') (M₁ := 1) (M₃ := K₀ * Real.log (|t| + 3))
    (by dsimp only [r₁]; norm_num) (by dsimp only [r₁, r₂]; norm_num)
    (by dsimp only [r₂, r₃]; norm_num) (by dsimp only [r₃, R']; norm_num)
    (by dsimp only [r₂]; norm_num) le_rfl hM₃_ge1 hf_diff hb₁ hb₃
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hs_mem : s ∈ closedBall c r₂ := by
    rw [mem_closedBall, dist_eq_norm]
    have hsub : s - c = ((σ - 3 : ℝ) : ℂ) := by simp [s, c]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs]
    dsimp only [r₂]
    rcases hσ with rfl | rfl <;> norm_num
  have hfs_le : ‖f s‖ ≤ K * (Real.log (|t| + 3)) ^ α := by
    have h1 := hb₂ s hs_mem
    have hmax : max r₁⁻¹ 1 * r₂ = 9 / 2 := by dsimp only [r₁, r₂]; norm_num
    have hpow1 : (1 : ℝ) ^ (1 - Real.log (r₂ / r₁) / Real.log (r₃ / r₁)) = 1 := Real.one_rpow _
    have hmul_rpow : (K₀ * Real.log (|t| + 3)) ^ α = K₀ ^ α * (Real.log (|t| + 3)) ^ α :=
      Real.mul_rpow (by linarith) (by linarith)
    have hα_eq : Real.log (r₂ / r₁) / Real.log (r₃ / r₁) = α := rfl
    rw [hα_eq, hmax, hpow1, mul_one, hmul_rpow] at h1
    simpa [K, mul_assoc] using h1
  have hfs_lin : ‖f s‖ ≤ ε * Real.log (|t| + 3) + D :=
    le_trans hfs_le (hD (Real.log (|t| + 3)) (by linarith))
  have hs_ne1 : s ≠ 1 := by
    intro h1
    have : s.im = 0 := by rw [h1]; simp
    simp only [s, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add] at this
    rw [this, abs_zero] at ht10
    linarith
  have hs_ball : s ∈ ball c R' := closedBall_subset_ball (by dsimp only [r₂, R']; norm_num) hs_mem
  rw [inverseZeta, if_neg hs_ne1, ← hf_exp s hs_ball, ← Complex.exp_neg, Complex.norm_exp]
  have hneg_re : (-f s).re ≤ ‖f s‖ := by
    rw [neg_re]
    exact le_trans (neg_le_abs _) (Complex.abs_re_le_norm _)
  calc
    Real.exp (-f s).re ≤ Real.exp (ε * Real.log (|t| + 3) + D) :=
      Real.exp_le_exp.mpr (le_trans hneg_re hfs_lin)
    _ = Real.exp D * Real.exp (Real.log (|t| + 3) * ε) := by
          rw [Real.exp_add, mul_comm (Real.exp _), mul_comm ε]
    _ = Real.exp D * (|t| + 3) ^ ε := by rw [← Real.rpow_def_of_pos (by positivity)]

/-! ### Section 6: Compact range `|t| ≤ 10` -/

private lemma continuousAt_inverseZeta_one : ContinuousAt inverseZeta 1 := by
  rw [ContinuousAt, inverseZeta, if_pos rfl]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hres := riemannZeta_residue_one
  have hnorm_res : Tendsto (fun s : ℂ => ‖(s - 1) * riemannZeta s‖) (𝓝[≠] 1) (𝓝 1) := by
    have h1 : Tendsto (fun s : ℂ => ‖(s - 1) * riemannZeta s‖) (𝓝[≠] 1) (𝓝 ‖(1 : ℂ)‖) :=
      (continuous_norm.tendsto 1).comp hres
    simpa using h1
  have hev_half : ∀ᶠ s in 𝓝[≠] (1 : ℂ), (1 / 2 : ℝ) < ‖(s - 1) * riemannZeta s‖ :=
    hnorm_res.eventually (Ioi_mem_nhds (by norm_num))
  rw [eventually_nhdsWithin_iff] at hev_half
  have hev_small : ∀ᶠ s in 𝓝 (1 : ℂ), ‖s - 1‖ < ε / 2 := by
    have h1 : Tendsto (fun s : ℂ => ‖s - (1 : ℂ)‖) (𝓝 1) (𝓝 0) := by
      have hc : Continuous (fun s : ℂ => ‖s - (1 : ℂ)‖) :=
        (continuous_id.sub continuous_const).norm
      simpa using hc.tendsto (1 : ℂ)
    exact h1.eventually (Iio_mem_nhds (by linarith))
  filter_upwards [hev_half, hev_small] with s hs_half hs_small
  rw [dist_zero_right]
  by_cases h1 : s = 1
  · subst h1
    simpa [inverseZeta] using hε
  · rw [inverseZeta, if_neg h1, norm_inv]
    have hprod_gt : 1 / 2 < ‖s - 1‖ * ‖riemannZeta s‖ := by
      simpa [norm_mul] using hs_half h1
    have hζ_pos : 0 < ‖riemannZeta s‖ := by
      by_contra hle
      push Not at hle
      have h0 : ‖riemannZeta s‖ = 0 := le_antisymm hle (norm_nonneg _)
      rw [h0, mul_zero] at hprod_gt
      linarith
    have hinv_lt : (‖riemannZeta s‖)⁻¹ < 2 * ‖s - 1‖ := by
      rw [inv_lt_iff_one_lt_mul₀ hζ_pos]
      linarith
    linarith

private lemma norm_inverseZeta_compact (hRH10 : RiemannHypothesisUpTo 10) :
    ∃ M₀ : ℝ, 0 < M₀ ∧
      ∀ σ t : ℝ, (σ = 3 / 4 ∨ σ = 1) → |t| ≤ 10 →
        ‖inverseZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M₀ := by
  set line34 : ℝ → ℂ := fun x => ((3 / 4 : ℝ) : ℂ) + (x : ℂ) * Complex.I
  set line1 : ℝ → ℂ := fun x => (1 : ℂ) + (x : ℂ) * Complex.I
  have hcont_34 : ContinuousOn (fun t : ℝ => inverseZeta (line34 t)) (Set.Icc (-10 : ℝ) 10) := by
    intro t ht
    have hne1 : line34 t ≠ 1 := by
      intro h1
      have := congr_arg Complex.re h1
      simp [line34] at this
      norm_num at this
    have hnz : riemannZeta (line34 t) ≠ 0 := by
      intro h0
      have him : |(line34 t).im| ≤ 10 := by
        simpa [line34, abs_le] using ht
      have hre := hRH10 _ h0 (by simp [line34]) (by simp [line34]; norm_num) him
      simp [line34] at hre
      norm_num at hre
    have hline : ContinuousAt line34 t :=
      continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
    have hinv_cont : ContinuousAt (fun z : ℂ => (riemannZeta z)⁻¹) (line34 t) :=
      (differentiableAt_riemannZeta hne1).continuousAt.inv₀ hnz
    have hev : (fun x : ℝ => inverseZeta (line34 x)) =ᶠ[𝓝 t]
        (fun x : ℝ => (riemannZeta (line34 x))⁻¹) := by
      refine Filter.Eventually.of_forall fun x => ?_
      have hne : line34 x ≠ 1 := by
        intro h1
        have := congr_arg Complex.re h1
        simp [line34] at this
        norm_num at this
      simp [inverseZeta, hne]
    exact ((ContinuousAt.comp hinv_cont hline).congr hev.symm).continuousWithinAt
  have hcont_1 : ContinuousOn (fun t : ℝ => inverseZeta (line1 t)) (Set.Icc (-10 : ℝ) 10) := by
    intro t _
    have hline : ContinuousAt line1 t :=
      continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
    by_cases ht0 : t = 0
    · subst ht0
      have h1 : line1 0 = 1 := by simp [line1]
      have hc : ContinuousAt inverseZeta (line1 0) := by
        rw [h1]; exact continuousAt_inverseZeta_one
      exact (ContinuousAt.comp hc hline).continuousWithinAt
    · have hne1 : line1 t ≠ 1 := by
        intro h1
        have := congr_arg Complex.im h1
        simp [line1] at this
        exact ht0 this
      have hnz : riemannZeta (line1 t) ≠ 0 :=
        riemannZeta_ne_zero_of_one_le_re (by simp [line1])
      have hinv_cont : ContinuousAt (fun z : ℂ => (riemannZeta z)⁻¹) (line1 t) :=
        (differentiableAt_riemannZeta hne1).continuousAt.inv₀ hnz
      have hev : inverseZeta =ᶠ[𝓝 (line1 t)] (fun z : ℂ => (riemannZeta z)⁻¹) := by
        filter_upwards [isOpen_ne.mem_nhds hne1] with z hz
        simp [inverseZeta, hz]
      exact (ContinuousAt.comp (hinv_cont.congr hev.symm) hline).continuousWithinAt
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_34
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_1
  refine ⟨max (max M₁ M₂) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun σ t hσ ht => ?_⟩
  have ht_mem : t ∈ Set.Icc (-10 : ℝ) 10 := abs_le.mp ht
  rcases hσ with rfl | rfl
  · exact le_trans (hM₁ t ht_mem) (le_trans (le_max_left _ _) (le_max_left _ _))
  · simpa [line1] using le_trans (hM₂ t ht_mem) (le_trans (le_max_right _ _) (le_max_left _ _))

end OMA.S_mo_345245_Proof

theorem OMA.solution : type_of% @OMA.S_mo_345245.main := by
  intro ε hε
  by_cases hRH10 : OMA.S_mo_345245.RiemannHypothesisUpTo 10
  · obtain ⟨C₁, hC₁_pos, hC₁⟩ := OMA.S_mo_345245_Proof.norm_inverseZeta_large hε
    obtain ⟨M₀, hM₀_pos, hM₀⟩ := OMA.S_mo_345245_Proof.norm_inverseZeta_compact hRH10
    refine ⟨max C₁ M₀, lt_of_lt_of_le hC₁_pos (le_max_left _ _), fun T hT hRH σ t hσ htT => ?_⟩
    by_cases ht10 : |t| ≤ 10
    · have hpow_ge1 : (1 : ℝ) ≤ (|t| + 3) ^ ε :=
        Real.one_le_rpow (by linarith [abs_nonneg t]) hε.le
      calc
        ‖OMA.S_mo_345245.inverseZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖
            ≤ M₀ := hM₀ σ t hσ ht10
        _ ≤ max C₁ M₀ := le_max_right _ _
        _ = max C₁ M₀ * 1 := (mul_one _).symm
        _ ≤ max C₁ M₀ * (|t| + 3) ^ ε :=
          mul_le_mul_of_nonneg_left hpow_ge1 (lt_of_lt_of_le hC₁_pos (le_max_left _ _)).le
    · push Not at ht10
      calc
        ‖OMA.S_mo_345245.inverseZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖
            ≤ C₁ * (|t| + 3) ^ ε := hC₁ T hT hRH σ t hσ ht10.le htT
        _ ≤ max C₁ M₀ * (|t| + 3) ^ ε :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)
  · refine ⟨1, zero_lt_one, fun T hT hRH => False.elim (hRH10 ?_)⟩
    intro ρ h0 hre0 hre1 him
    exact hRH ρ h0 hre0 hre1 (by linarith)
