import OMAStatements.S_arxiv_2204_11472

/-!
# Reduction of the weighted Neumann eigenvalue upper bound for densities

Unconditional results established in this file:
* Scale invariance: dilation `x ↦ r • x` reduces the conjecture for any integrable density
  `0 ≤ ρ ≤ 1` of positive mass to unit-mass densities `∫ x, ρ x = 1` (and also to unit-ball
  mass `∫ x, ρ x = (volume (Metric.ball 0 1)).toReal`).
* Complete resolution of `k = 0` in all dimensions `d ≥ 2` via smooth dilated compactly supported
  bump functions.
* Complete resolution of `k = 1` in all dimensions `d ≥ 2` (weighted first Neumann eigenvalue bound
  for densities):
  - Exact dimensional Gamma-volume inequality `d + 2 ≤ 4 * π^2 * ω_d ^ (-(4 : ℝ) / d)` for `d ≥ 2`.
  - Smooth radial potential minimization with coercivity and dominated differentiation under the
    integral sign, producing bounded smooth test fields `u_j` orthogonal to `1` in `L²(ρ)`.
  - Pointwise Frobenius gradient bound `∑ j, ‖fderiv ℝ (u_j) y‖^2 ≤ d` via inner-product duality.
  - Bathtub lower bound on `∑ j, mass ρ u_j` and layer-cake computation of `∫_{B_1} ‖y‖^2`.
  - Smooth compact cutoff and `2 × 2` quadratic-form control for all nonzero linear combinations.

Remaining hypotheses (normalized to unit-mass densities `∫ x, ρ x = 1`):
* `H1`: the `k = 2` case (weighted second Neumann eigenvalue bound) in all dimensions `d ≥ 2`.
* `H2`: the higher-index regime `k ≥ 3` in all dimensions `d ≥ 2`.
-/

namespace OMA.R_arxiv_2204_11472_R1

open MeasureTheory Filter Metric
open scoped BigOperators ContDiff Topology RealInnerProductSpace

/-- The `k = 2` case for unit-mass densities in all dimensions `d ≥ 2`. -/
def H1 : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (ρ : OMA.S_arxiv_2204_11472.Space d → ℝ),
    Integrable ρ → (∀ᵐ x ∂volume, 0 ≤ ρ x ∧ ρ x ≤ 1) → (∫ x, ρ x) = 1 →
    ∀ (ε : ℝ), 0 < ε →
      ∃ f : Fin 3 → OMA.S_arxiv_2204_11472.Space d → ℝ,
        (∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i)) ∧
        ∀ c : Fin 3 → ℝ, c ≠ 0 →
          let u := fun x => ∑ i, c i * f i x
          0 < OMA.S_arxiv_2204_11472.mass ρ u ∧
            OMA.S_arxiv_2204_11472.energy ρ u ≤
              (OMA.S_arxiv_2204_11472.polyaBound ρ 2 + ε) * OMA.S_arxiv_2204_11472.mass ρ u

/-- The higher-index regime `k ≥ 3` for unit-mass densities in all dimensions `d ≥ 2`. -/
def H2 : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (ρ : OMA.S_arxiv_2204_11472.Space d → ℝ),
    Integrable ρ → (∀ᵐ x ∂volume, 0 ≤ ρ x ∧ ρ x ≤ 1) → (∫ x, ρ x) = 1 →
    ∀ (k : ℕ), 3 ≤ k → ∀ (ε : ℝ), 0 < ε →
      ∃ f : Fin (k + 1) → OMA.S_arxiv_2204_11472.Space d → ℝ,
        (∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i)) ∧
        ∀ c : Fin (k + 1) → ℝ, c ≠ 0 →
          let u := fun x => ∑ i, c i * f i x
          0 < OMA.S_arxiv_2204_11472.mass ρ u ∧
            OMA.S_arxiv_2204_11472.energy ρ u ≤
              (OMA.S_arxiv_2204_11472.polyaBound ρ k + ε) * OMA.S_arxiv_2204_11472.mass ρ u

section Helpers

open OMA.S_arxiv_2204_11472

/-! ### Part 1: Inner-product functional norm, unit ball volume, and Gamma-volume inequality -/

private lemma norm_innerSL_eq {d : ℕ} (v : Space d) : ‖innerSL ℝ v‖ = ‖v‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun x => ?_
    simpa only [innerSL_apply_apply, Real.norm_eq_abs] using abs_real_inner_le_norm v x
  · by_cases hv : v = 0
    · simp [hv]
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have h1 : ‖v‖ ^ 2 ≤ ‖innerSL ℝ v‖ * ‖v‖ := by
        have hle := (innerSL ℝ v).le_opNorm v
        rw [innerSL_apply_apply, real_inner_self_eq_norm_sq,
          Real.norm_of_nonneg (sq_nonneg ‖v‖)] at hle
        exact hle
      nlinarith

private lemma volume_unitBall_toReal_eq {d : ℕ} (hd : 1 ≤ d) :
    (volume (Metric.ball (0 : Space d) 1)).toReal =
      √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  rw [EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
  rw [ENNReal.toReal_ofReal]
  positivity

private lemma volume_unitBall_toReal_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < (volume (Metric.ball (0 : Space d) 1)).toReal := by
  rw [volume_unitBall_toReal_eq hd]
  positivity

private lemma volume_ball_toReal {d : ℕ} (hd : 1 ≤ d) (x : Space d) {r : ℝ} (hr : 0 ≤ r) :
    (volume (Metric.ball x r)).toReal =
      r ^ d * (volume (Metric.ball (0 : Space d) 1)).toReal := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  rw [volume_unitBall_toReal_eq hd, EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal]
  positivity

private lemma gamma_polya_pow_bound :
    ∀ d : ℕ, 2 ≤ d → ((d + 2 : ℝ) / 4) ^ d ≤ Real.Gamma ((d : ℝ) / 2 + 1) ^ 4 := by
  intro d hd
  induction d using Nat.strong_induction_on with
  | h d ih =>
    match d with
    | 0 => omega
    | 1 => omega
    | 2 =>
      norm_num [Real.Gamma_nat_eq_factorial]
    | 3 =>
      have hG : Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * √Real.pi := by
        rw [Real.Gamma_add_one (by norm_num)]
        have h2 : (3 : ℝ) / 2 = 1 / 2 + 1 := by norm_num
        rw [h2, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
        ring
      push_cast
      rw [hG]
      have hsq : (√Real.pi) ^ 4 = Real.pi ^ 2 := by
        calc (√Real.pi) ^ 4 = ((√Real.pi) ^ 2) ^ 2 := by ring
          _ = Real.pi ^ 2 := by rw [Real.sq_sqrt Real.pi_pos.le]
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hpow : (3 / 4 * √Real.pi) ^ 4 = (81 / 256 : ℝ) * Real.pi ^ 2 := by
        calc (3 / 4 * √Real.pi) ^ 4 = (3 / 4 : ℝ) ^ 4 * (√Real.pi) ^ 4 := by ring
          _ = (81 / 256 : ℝ) * Real.pi ^ 2 := by rw [hsq]; norm_num
      rw [hpow]
      nlinarith
    | 4 =>
      have hG : Real.Gamma ((4 : ℝ) / 2 + 1) = 2 := by
        have h : ((4 : ℝ) / 2 + 1) = ((2 : ℕ) : ℝ) + 1 := by norm_num
        rw [h, Real.Gamma_nat_eq_factorial]
        norm_num
      push_cast
      rw [hG]
      norm_num
    | m' + 5 =>
      set m : ℕ := m' + 3
      have hm_eq : m' + 5 = m + 2 := by omega
      rw [hm_eq]
      have hih := ih m (by omega) (by omega)
      have hG : Real.Gamma (((m + 2 : ℕ) : ℝ) / 2 + 1) =
          ((m : ℝ) / 2 + 1) * Real.Gamma ((m : ℝ) / 2 + 1) := by
        have harg : (((m + 2 : ℕ) : ℝ) / 2 + 1) = ((m : ℝ) / 2 + 1) + 1 := by
          push_cast; ring
        rw [harg, Real.Gamma_add_one (by positivity)]
      rw [hG, mul_pow]
      have hx : (5 : ℝ) ≤ (m : ℝ) + 2 := by exact_mod_cast (show 5 ≤ m + 2 by omega)
      have hstep1 : (((m + 2 : ℕ) : ℝ) + 2) / 4 =
          ((m : ℝ) + 2) / 4 * (1 + 2 / ((m : ℝ) + 2)) := by
        push_cast; field_simp
      have hpow_split : ((((m + 2 : ℕ) : ℝ) + 2) / 4) ^ (m + 2) =
          (((m : ℝ) + 2) / 4) ^ m * (1 + 2 / ((m : ℝ) + 2)) ^ m *
            (((m : ℝ) + 4) / 4) ^ 2 := by
        rw [pow_add]
        have h1 : ((((m + 2 : ℕ) : ℝ) + 2) / 4) ^ m =
            (((m : ℝ) + 2) / 4) ^ m * (1 + 2 / ((m : ℝ) + 2)) ^ m := by
          rw [hstep1, mul_pow]
        have h2 : ((((m + 2 : ℕ) : ℝ) + 2) / 4) ^ 2 = (((m : ℝ) + 4) / 4) ^ 2 := by
          congr 1; push_cast; ring
        rw [h1, h2]
      rw [hpow_split]
      have hexp_le : (1 + 2 / ((m : ℝ) + 2)) ^ m ≤ Real.exp 2 := by
        have h1 : 1 + 2 / ((m : ℝ) + 2) ≤ Real.exp (2 / ((m : ℝ) + 2)) := by
          linarith [Real.add_one_le_exp (2 / ((m : ℝ) + 2))]
        calc (1 + 2 / ((m : ℝ) + 2)) ^ m
            ≤ (Real.exp (2 / ((m : ℝ) + 2))) ^ m :=
              pow_le_pow_left₀ (by positivity) h1 m
          _ = Real.exp ((m : ℝ) * (2 / ((m : ℝ) + 2))) := by
              rw [← Real.exp_nat_mul]
          _ ≤ Real.exp 2 := by
              apply Real.exp_le_exp.mpr
              rw [mul_div_assoc', div_le_iff₀ (by positivity)]
              linarith
      have hexp2 : Real.exp 2 < 8 := by
        have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
        have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        rw [he2]
        nlinarith [Real.exp_pos 1]
      have hfactor : (1 + 2 / ((m : ℝ) + 2)) ^ m * (((m : ℝ) + 4) / 4) ^ 2 ≤
          ((m : ℝ) / 2 + 1) ^ 4 := by
        have h1 : (1 + 2 / ((m : ℝ) + 2)) ^ m * (((m : ℝ) + 4) / 4) ^ 2 ≤
            8 * (((m : ℝ) + 4) / 4) ^ 2 :=
          mul_le_mul_of_nonneg_right (hexp_le.trans hexp2.le) (by positivity)
        have h2 : 8 * (((m : ℝ) + 4) / 4) ^ 2 ≤ ((m : ℝ) / 2 + 1) ^ 4 := by
          have hlin : (m : ℝ) + 4 ≤ 7 / 5 * ((m : ℝ) + 2) := by linarith
          have hsq : ((m : ℝ) + 4) ^ 2 ≤ (49 / 25 : ℝ) * ((m : ℝ) + 2) ^ 2 := by nlinarith
          have hq : 25 * ((m : ℝ) + 2) ^ 2 ≤ ((m : ℝ) + 2) ^ 4 := by nlinarith
          nlinarith
        exact h1.trans h2
      calc (((m : ℝ) + 2) / 4) ^ m * (1 + 2 / ((m : ℝ) + 2)) ^ m * (((m : ℝ) + 4) / 4) ^ 2
          = (((m : ℝ) + 2) / 4) ^ m *
              ((1 + 2 / ((m : ℝ) + 2)) ^ m * (((m : ℝ) + 4) / 4) ^ 2) := by ring
        _ ≤ Real.Gamma ((m : ℝ) / 2 + 1) ^ 4 * ((m : ℝ) / 2 + 1) ^ 4 :=
            mul_le_mul hih hfactor (by positivity) (by positivity)
        _ = ((m : ℝ) / 2 + 1) ^ 4 * Real.Gamma ((m : ℝ) / 2 + 1) ^ 4 := by ring

private lemma dim_add_two_le_polyaBound_unitBall {d : ℕ} (hd : 2 ≤ d)
    {ρ : Space d → ℝ}
    (hmass : (∫ x, ρ x) = (volume (Metric.ball (0 : Space d) 1)).toReal) :
    (d : ℝ) + 2 ≤ polyaBound ρ 1 := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  set volB := (volume (Metric.ball (0 : Space d) 1)).toReal
  have hvolB_pos : 0 < volB := volume_unitBall_toReal_pos hd1
  have hvolB_eq : volB = √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := volume_unitBall_toReal_eq hd1
  have hG_pos : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hpolya_def : polyaBound ρ 1 = 4 * Real.pi ^ 2 * (1 / (volB * volB)) ^ (2 / (d : ℝ)) := by
    unfold polyaBound
    dsimp only
    rw [Nat.cast_one, hmass]
    rfl
  rw [hpolya_def]
  have hpow : (1 / (volB * volB)) ^ (2 / (d : ℝ)) =
      Real.Gamma ((d : ℝ) / 2 + 1) ^ (4 / (d : ℝ)) / Real.pi ^ 2 := by
    have hbase : 1 / (volB * volB) =
        Real.Gamma ((d : ℝ) / 2 + 1) ^ 2 / Real.pi ^ d := by
      rw [hvolB_eq]
      have hsq : (√Real.pi ^ d) ^ 2 = Real.pi ^ d := by
        rw [sq, ← mul_pow, Real.mul_self_sqrt Real.pi_pos.le]
      field_simp
      exact hsq.symm
    rw [hbase, Real.div_rpow (by positivity) (by positivity)]
    have hnum : (Real.Gamma ((d : ℝ) / 2 + 1) ^ 2) ^ (2 / (d : ℝ)) =
        Real.Gamma ((d : ℝ) / 2 + 1) ^ (4 / (d : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hG_pos.le]
      congr 1; push_cast; ring
    have hden : (Real.pi ^ d) ^ (2 / (d : ℝ)) = Real.pi ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
      have hmul : (d : ℝ) * (2 / (d : ℝ)) = 2 := by field_simp
      rw [hmul, Real.rpow_two]
    rw [hnum, hden]
  rw [hpow]
  have hcancel : 4 * Real.pi ^ 2 * (Real.Gamma ((d : ℝ) / 2 + 1) ^ (4 / (d : ℝ)) / Real.pi ^ 2) =
      4 * Real.Gamma ((d : ℝ) / 2 + 1) ^ (4 / (d : ℝ)) := by
    have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_pos.ne'
    field_simp
  rw [hcancel]
  have hmain := gamma_polya_pow_bound d hd
  have h1 : (((d + 2 : ℝ) / 4) ^ d) ^ (1 / (d : ℝ)) ≤
      (Real.Gamma ((d : ℝ) / 2 + 1) ^ 4) ^ (1 / (d : ℝ)) :=
    Real.rpow_le_rpow (by positivity) hmain (by positivity)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    mul_one_div_cancel hd_pos.ne', Real.rpow_one] at h1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hG_pos.le] at h1
  have h4 : ((4 : ℕ) : ℝ) * (1 / (d : ℝ)) = 4 / (d : ℝ) := by push_cast; ring
  rw [h4] at h1
  linarith

/-! ### Part 2: Scale invariance -/

private lemma scale_reduction {d : ℕ} (hd : 1 ≤ d)
    {ρ : Space d → ℝ}
    (hInt : Integrable ρ) (hRange : ∀ᵐ x ∂volume, 0 ≤ ρ x ∧ ρ x ≤ 1)
    (hPos : 0 < ∫ x, ρ x)
    {targetMass : ℝ} (htarget : 0 < targetMass)
    {k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hscaled : ∀ (σ : Space d → ℝ), Integrable σ → (∀ᵐ x ∂volume, 0 ≤ σ x ∧ σ x ≤ 1) →
      (∫ x, σ x) = targetMass → ∀ (δ : ℝ), 0 < δ →
        ∃ g : Fin (k + 1) → Space d → ℝ,
          (∀ i, ContDiff ℝ ∞ (g i) ∧ HasCompactSupport (g i)) ∧
          ∀ c : Fin (k + 1) → ℝ, c ≠ 0 →
            let v := fun x => ∑ i, c i * g i x
            0 < mass σ v ∧ energy σ v ≤ (polyaBound σ k + δ) * mass σ v) :
    ∃ f : Fin (k + 1) → Space d → ℝ,
      (∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i)) ∧
      ∀ c : Fin (k + 1) → ℝ, c ≠ 0 →
        let u := fun x => ∑ i, c i * f i x
        0 < mass ρ u ∧ energy ρ u ≤ (polyaBound ρ k + ε) * mass ρ u := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  set M := ∫ x, ρ x
  set r : ℝ := (M / targetMass) ^ (1 / (d : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hPos htarget) _
  have hr_pow : r ^ d = M / targetMass := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hPos htarget).le,
      one_div_mul_cancel hd_pos.ne', Real.rpow_one]
  set σ : Space d → ℝ := fun y => ρ (r • y)
  have hfinrank : Module.finrank ℝ (Space d) = d := by
    simp [Space, finrank_euclideanSpace, Fintype.card_fin]
  have hσ_int : Integrable σ := hInt.comp_smul hr_pos.ne'
  have hσ_range : ∀ᵐ y ∂volume, 0 ≤ σ y ∧ σ y ≤ 1 := by
    have hsmul : Measure.QuasiMeasurePreserving (fun y : Space d => r • y) volume volume :=
      Measure.quasiMeasurePreserving_smul volume hr_pos.ne'
    exact hsmul.ae hRange
  have hσ_mass : (∫ y, σ y) = targetMass := by
    change (∫ y, ρ (r • y)) = targetMass
    rw [Measure.integral_comp_smul, hfinrank, smul_eq_mul,
      abs_of_pos (inv_pos.mpr (pow_pos hr_pos d)), hr_pow]
    have hM : M ≠ 0 := hPos.ne'
    have ht : targetMass ≠ 0 := htarget.ne'
    change (M / targetMass)⁻¹ * M = targetMass
    field_simp
  have hpolya_scale : polyaBound σ k = r ^ 2 * polyaBound ρ k := by
    set volB := (volume (Metric.ball (0 : Space d) 1)).toReal
    have hvolB_pos : 0 < volB := volume_unitBall_toReal_pos hd
    have hdef1 : polyaBound σ k = 4 * Real.pi ^ 2 * ((k : ℝ) / (volB * targetMass)) ^ (2 / (d : ℝ)) := by
      unfold polyaBound; dsimp only; rw [hσ_mass]; rfl
    have hdef2 : polyaBound ρ k = 4 * Real.pi ^ 2 * ((k : ℝ) / (volB * M)) ^ (2 / (d : ℝ)) := rfl
    rw [hdef1, hdef2]
    have hrat : (k : ℝ) / (volB * targetMass) = r ^ d * ((k : ℝ) / (volB * M)) := by
      rw [hr_pow]; field_simp
    rw [hrat, Real.mul_rpow (by positivity) (by positivity)]
    have hr2 : (r ^ d) ^ (2 / (d : ℝ)) = r ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]
      have hmul : (d : ℝ) * (2 / (d : ℝ)) = 2 := by field_simp
      rw [hmul, Real.rpow_two]
    rw [hr2]; ring
  obtain ⟨g, hg_reg, hg_bound⟩ := hscaled σ hσ_int hσ_range hσ_mass (r ^ 2 * ε) (by positivity)
  refine ⟨fun i x => g i (r⁻¹ • x), ?_, ?_⟩
  · intro i
    refine ⟨(hg_reg i).1.comp (contDiff_const_smul r⁻¹), ?_⟩
    exact (hg_reg i).2.comp_homeomorph (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr_pos.ne'))
  · intro c hc
    set v : Space d → ℝ := fun y => ∑ i, c i * g i y
    set u : Space d → ℝ := fun x => ∑ i, c i * g i (r⁻¹ • x)
    have huv : ∀ x, u x = v (r⁻¹ • x) := fun x => rfl
    have hv_cd : ContDiff ℝ ∞ v :=
      ContDiff.sum fun i _ => contDiff_const.mul (hg_reg i).1
    have hmass_eq : mass ρ u = r ^ d * mass σ v := by
      unfold mass
      have hchg : (∫ y, σ y * (v y) ^ 2) = |(r ^ d)⁻¹| * ∫ x, ρ x * (u x) ^ 2 := by
        have hcomp := Measure.integral_comp_smul volume (fun x : Space d => ρ x * (u x) ^ 2) r
        rw [hfinrank, smul_eq_mul] at hcomp
        have heq : (fun y : Space d => σ y * (v y) ^ 2) =
            fun y => (fun x : Space d => ρ x * (u x) ^ 2) (r • y) := by
          ext y; simp only [σ, huv, inv_smul_smul₀ hr_pos.ne']
        rw [heq]; exact hcomp
      rw [abs_of_pos (inv_pos.mpr (pow_pos hr_pos d))] at hchg
      have hrp : r ^ d ≠ 0 := pow_ne_zero d hr_pos.ne'
      calc (∫ x, ρ x * (u x) ^ 2)
          = r ^ d * ((r ^ d)⁻¹ * ∫ x, ρ x * (u x) ^ 2) := by field_simp
        _ = r ^ d * ∫ y, σ y * (v y) ^ 2 := by rw [← hchg]
    have henergy_eq : energy ρ u = r ^ d * (r⁻¹ ^ 2 * energy σ v) := by
      unfold energy
      have hfderiv_u : ∀ x, fderiv ℝ u x = r⁻¹ • fderiv ℝ v (r⁻¹ • x) := by
        intro x
        have h1 : HasFDerivAt v (fderiv ℝ v (r⁻¹ • x)) (r⁻¹ • x) :=
          (hv_cd.differentiable (by decide) _).hasFDerivAt
        have h2 : HasFDerivAt (fun z : Space d => r⁻¹ • z)
            (r⁻¹ • ContinuousLinearMap.id ℝ (Space d)) x :=
          (r⁻¹ • ContinuousLinearMap.id ℝ (Space d)).hasFDerivAt
        have hcomp := h1.comp x h2
        have heq_fn : (v ∘ fun z : Space d => r⁻¹ • z) = u := by
          ext z; exact (huv z).symm
        rw [heq_fn] at hcomp
        rw [hcomp.fderiv]
        ext w; simp
      have hnorm_u : ∀ x, ‖fderiv ℝ u x‖ ^ 2 = r⁻¹ ^ 2 * ‖fderiv ℝ v (r⁻¹ • x)‖ ^ 2 := by
        intro x
        rw [hfderiv_u x, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), mul_pow]
      have hchg : (∫ y, σ y * ‖fderiv ℝ v y‖ ^ 2) =
          |(r ^ d)⁻¹| * ∫ x, ρ x * ‖fderiv ℝ v (r⁻¹ • x)‖ ^ 2 := by
        have hcomp := Measure.integral_comp_smul volume
          (fun x : Space d => ρ x * ‖fderiv ℝ v (r⁻¹ • x)‖ ^ 2) r
        rw [hfinrank, smul_eq_mul] at hcomp
        have heq : (fun y : Space d => σ y * ‖fderiv ℝ v y‖ ^ 2) =
            fun y => (fun x : Space d => ρ x * ‖fderiv ℝ v (r⁻¹ • x)‖ ^ 2) (r • y) := by
          ext y; simp only [σ, inv_smul_smul₀ hr_pos.ne']
        rw [heq]; exact hcomp
      rw [abs_of_pos (inv_pos.mpr (pow_pos hr_pos d))] at hchg
      have hrp : r ^ d ≠ 0 := pow_ne_zero d hr_pos.ne'
      calc (∫ x, ρ x * ‖fderiv ℝ u x‖ ^ 2)
          = ∫ x, r⁻¹ ^ 2 * (ρ x * ‖fderiv ℝ v (r⁻¹ • x)‖ ^ 2) := by
            congr 1; ext x; rw [hnorm_u x]; ring
        _ = r⁻¹ ^ 2 * ∫ x, ρ x * ‖fderiv ℝ v (r⁻¹ • x)‖ ^ 2 := integral_const_mul _ _
        _ = r ^ d * (r⁻¹ ^ 2 * ((r ^ d)⁻¹ * ∫ x, ρ x * ‖fderiv ℝ v (r⁻¹ • x)‖ ^ 2)) := by
            field_simp
        _ = r ^ d * (r⁻¹ ^ 2 * ∫ y, σ y * ‖fderiv ℝ v y‖ ^ 2) := by rw [← hchg]
    have ⟨hv_pos, hv_le⟩ := hg_bound c hc
    refine ⟨?_, ?_⟩
    · rw [hmass_eq]; positivity
    · rw [henergy_eq, hmass_eq]
      rw [hpolya_scale] at hv_le
      have hmul : r⁻¹ ^ 2 * energy σ v ≤ (polyaBound ρ k + ε) * mass σ v := by
        calc r⁻¹ ^ 2 * energy σ v
            ≤ r⁻¹ ^ 2 * ((r ^ 2 * polyaBound ρ k + r ^ 2 * ε) * mass σ v) := by gcongr
          _ = (polyaBound ρ k + ε) * mass σ v := by
              have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_pos.ne'
              field_simp
      calc r ^ d * (r⁻¹ ^ 2 * energy σ v)
          ≤ r ^ d * ((polyaBound ρ k + ε) * mass σ v) := by gcongr
        _ = (polyaBound ρ k + ε) * (r ^ d * mass σ v) := by ring

/-! ### Part 3: Smooth dilated cutoff bump and `k = 0` -/

private lemma exists_unit_bump (d : ℕ) :
    ∃ (b : Space d → ℝ) (C : ℝ),
      ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      (∀ x, 0 ≤ b x ∧ b x ≤ 1) ∧
      (∀ x, ‖x‖ ≤ 1 → b x = 1) ∧
      0 ≤ C ∧ (∀ x, ‖fderiv ℝ b x‖ ≤ C) := by
  let bf : ContDiffBump (0 : Space d) :=
    { rIn := 1
      rOut := 2
      rIn_pos := zero_lt_one
      rIn_lt_rOut := one_lt_two }
  have hcd : ContDiff ℝ ∞ (bf : Space d → ℝ) := bf.contDiff
  have hcs : HasCompactSupport (bf : Space d → ℝ) := bf.hasCompactSupport
  have hfd_cont : Continuous (fun x => ‖fderiv ℝ (bf : Space d → ℝ) x‖) :=
    (hcd.continuous_fderiv (by decide)).norm
  have hfd_cs : HasCompactSupport (fun x => ‖fderiv ℝ (bf : Space d → ℝ) x‖) :=
    (hcs.fderiv ℝ).norm
  obtain ⟨C, hC⟩ := hfd_cont.bounded_above_of_compact_support hfd_cs
  refine ⟨bf, max C 0, hcd, hcs, fun x => ⟨bf.nonneg, bf.le_one⟩, ?_, le_max_right _ _, ?_⟩
  · intro x hx
    exact bf.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
  · intro x
    have hx := hC x
    rw [norm_norm] at hx
    exact hx.trans (le_max_left _ _)

private lemma case_k_zero {d : ℕ} (ρ : Space d → ℝ)
    (hInt : Integrable ρ) (hRange : ∀ᵐ x ∂volume, 0 ≤ ρ x ∧ ρ x ≤ 1)
    (hPos : 0 < ∫ x, ρ x) (ε : ℝ) (hε : 0 < ε) :
    ∃ f : Fin 1 → Space d → ℝ,
      (∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i)) ∧
      ∀ c : Fin 1 → ℝ, c ≠ 0 →
        let u := fun x => ∑ i, c i * f i x
        0 < mass ρ u ∧ energy ρ u ≤ (polyaBound ρ 0 + ε) * mass ρ u := by
  obtain ⟨b, C, hb_cd, hb_cs, hb_rng, hb_one, hC_nn, hC_bd⟩ := exists_unit_bump d
  set m := ∫ x, ρ x
  have hlim : Tendsto (fun n : ℕ => ∫ x, ρ x * (b (((n : ℝ) + 1)⁻¹ • x)) ^ 2)
      atTop (𝓝 (∫ x, ρ x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖ρ x‖) ?_ hInt.norm ?_ ?_
    · intro n
      have hcont : Continuous (fun x : Space d => (b (((n : ℝ) + 1)⁻¹ • x)) ^ 2) :=
        (hb_cd.continuous.comp (continuous_const_smul _)).pow 2
      exact hInt.aestronglyMeasurable.mul hcont.aestronglyMeasurable
    · intro n
      filter_upwards with x
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
      have hsq1 : (b (((n : ℝ) + 1)⁻¹ • x)) ^ 2 ≤ 1 := by
        have := hb_rng (((n : ℝ) + 1)⁻¹ • x)
        nlinarith
      exact mul_le_of_le_one_right (norm_nonneg _) hsq1
    · filter_upwards with x
      have hev : ∀ᶠ n : ℕ in atTop, ρ x * (b (((n : ℝ) + 1)⁻¹ • x)) ^ 2 = ρ x := by
        obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
        filter_upwards [eventually_ge_atTop N] with n hn
        have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hle1 : ‖((n : ℝ) + 1)⁻¹ • x‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnpos.le), inv_mul_le_iff₀ hnpos]
          have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        rw [hb_one _ hle1, one_pow, mul_one]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp (hlim.eventually (Ioi_mem_nhds (half_lt_self hPos)))
  obtain ⟨N2, hN2⟩ := exists_nat_gt (C / √(ε / 2))
  set N := max N1 N2
  set L : ℝ := (N : ℝ) + 1
  have hL_pos : 0 < L := by positivity
  set χ : Space d → ℝ := fun x => b (L⁻¹ • x)
  have hχ_cd : ContDiff ℝ ∞ χ := hb_cd.comp (contDiff_const_smul L⁻¹)
  have hχ_cs : HasCompactSupport χ :=
    hb_cs.comp_homeomorph (Homeomorph.smulOfNeZero L⁻¹ (inv_ne_zero hL_pos.ne'))
  have hmass_gt : m / 2 < mass ρ χ := hN1 N (le_max_left _ _)
  have hmass_pos : 0 < mass ρ χ := by linarith
  have hfd_χ : ∀ x, ‖fderiv ℝ χ x‖ ≤ C / L := by
    intro x
    have h1 : HasFDerivAt b (fderiv ℝ b (L⁻¹ • x)) (L⁻¹ • x) :=
      (hb_cd.differentiable (by decide) _).hasFDerivAt
    have h2 : HasFDerivAt (fun z : Space d => L⁻¹ • z)
        (L⁻¹ • ContinuousLinearMap.id ℝ (Space d)) x :=
      (L⁻¹ • ContinuousLinearMap.id ℝ (Space d)).hasFDerivAt
    have hcomp := h1.comp x h2
    have heq : (b ∘ fun z : Space d => L⁻¹ • z) = χ := rfl
    rw [heq] at hcomp
    rw [hcomp.fderiv]
    have hclm : (fderiv ℝ b (L⁻¹ • x)).comp (L⁻¹ • ContinuousLinearMap.id ℝ (Space d)) =
        L⁻¹ • fderiv ℝ b (L⁻¹ • x) := by ext w; simp
    rw [hclm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL_pos.le), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hC_bd _) hL_pos.le
  have henergy_le : energy ρ χ ≤ (C / L) ^ 2 * m := by
    unfold energy
    have hint1 : Integrable (fun x => ρ x * ‖fderiv ℝ χ x‖ ^ 2) := by
      have hcont : Continuous (fun x => ‖fderiv ℝ χ x‖ ^ 2) :=
        ((hχ_cd.continuous_fderiv (by decide)).norm).pow 2
      refine Integrable.mono' (hInt.norm.const_mul ((C / L) ^ 2))
        (hInt.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
      filter_upwards with x
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hfd_χ x) 2)
        (norm_nonneg _)
    calc (∫ x, ρ x * ‖fderiv ℝ χ x‖ ^ 2)
        ≤ ∫ x, ρ x * (C / L) ^ 2 := by
          refine integral_mono_ae hint1 (hInt.mul_const _) ?_
          filter_upwards [hRange] with x hx
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hfd_χ x) 2) hx.1
      _ = (C / L) ^ 2 * m := by rw [integral_mul_const, mul_comm]
  have hCL_sq : (C / L) ^ 2 ≤ ε / 2 := by
    have hLgt : C / √(ε / 2) < L := by
      have : (N2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right N1 N2
      linarith
    have hsqrt_pos : 0 < √(ε / 2) := Real.sqrt_pos.mpr (half_pos hε)
    have hdiv : C / L ≤ √(ε / 2) := by
      rw [div_le_iff₀ hL_pos]
      have h1 := (div_lt_iff₀ hsqrt_pos).mp hLgt
      linarith
    calc (C / L) ^ 2 ≤ (√(ε / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) hdiv 2
      _ = ε / 2 := Real.sq_sqrt (half_pos hε).le
  have hpolya0 : 0 ≤ polyaBound ρ 0 := by
    unfold polyaBound
    simp only [Nat.cast_zero, zero_div]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg le_rfl _)
  refine ⟨fun _ => χ, fun _ => ⟨hχ_cd, hχ_cs⟩, ?_⟩
  intro c hc
  have hc0 : c 0 ≠ 0 := by
    intro h0; apply hc; ext i; fin_cases i; exact h0
  have hu : (fun x => ∑ i : Fin 1, c i * χ x) = fun x => c 0 * χ x := by
    ext x; simp
  change 0 < mass ρ (fun x => ∑ i : Fin 1, c i * χ x) ∧
    energy ρ (fun x => ∑ i : Fin 1, c i * χ x) ≤
      (polyaBound ρ 0 + ε) * mass ρ (fun x => ∑ i : Fin 1, c i * χ x)
  rw [hu]
  have hmass_c : mass ρ (fun x => c 0 * χ x) = (c 0) ^ 2 * mass ρ χ := by
    unfold mass
    have : (fun x => ρ x * (c 0 * χ x) ^ 2) = fun x => (c 0) ^ 2 * (ρ x * (χ x) ^ 2) := by
      ext x; ring
    rw [this, integral_const_mul]
  have henergy_c : energy ρ (fun x => c 0 * χ x) = (c 0) ^ 2 * energy ρ χ := by
    unfold energy
    have hfd_c : ∀ x, fderiv ℝ (fun y => c 0 * χ y) x = c 0 • fderiv ℝ χ x := by
      intro x
      exact ((hχ_cd.differentiable (by decide) x).hasFDerivAt.const_mul (c 0)).fderiv
    have : (fun x => ρ x * ‖fderiv ℝ (fun y => c 0 * χ y) x‖ ^ 2) =
        fun x => (c 0) ^ 2 * (ρ x * ‖fderiv ℝ χ x‖ ^ 2) := by
      ext x
      rw [hfd_c x, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [this, integral_const_mul]
  rw [hmass_c, henergy_c]
  have hc0_sq : 0 < (c 0) ^ 2 := sq_pos_of_ne_zero hc0
  refine ⟨mul_pos hc0_sq hmass_pos, ?_⟩
  have hstep : energy ρ χ ≤ (polyaBound ρ 0 + ε) * mass ρ χ := by
    have h1 : energy ρ χ ≤ (ε / 2) * m :=
      henergy_le.trans (mul_le_mul_of_nonneg_right hCL_sq hPos.le)
    nlinarith
  nlinarith

/-! ### Part 4: Layer-cake moment of the unit ball -/

private lemma integral_norm_sq_unitBall {d : ℕ} (hd : 1 ≤ d) :
    (∫ x in Metric.ball (0 : Space d) 1, ‖x‖ ^ 2) =
      ((d : ℝ) / ((d : ℝ) + 2)) * (volume (Metric.ball (0 : Space d) 1)).toReal := by
  set B : Set (Space d) := Metric.ball (0 : Space d) 1
  set volB := (volume B).toReal
  have hvolB_pos : 0 < volB := volume_unitBall_toReal_pos hd
  have hB_fin : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hnn : 0 ≤ᵐ[volume.restrict B] (fun x : Space d => ‖x‖ ^ 2) :=
    Filter.Eventually.of_forall fun x => sq_nonneg _
  have hmeas_nsq : Measurable (fun x : Space d => ‖x‖ ^ 2) :=
    (continuous_norm.pow 2).measurable
  have hint_eq : (∫ x in B, ‖x‖ ^ 2) =
      (∫⁻ x in B, ENNReal.ofReal (‖x‖ ^ 2)).toReal :=
    integral_eq_lintegral_of_nonneg_ae hnn hmeas_nsq.aestronglyMeasurable
  rw [hint_eq, lintegral_eq_lintegral_meas_le (volume.restrict B) hnn hmeas_nsq.aemeasurable]
  have hmeas_t : ∀ t : ℝ, 0 < t →
      (volume.restrict B) {x : Space d | t ≤ ‖x‖ ^ 2} =
        if t < 1 then ENNReal.ofReal (volB * (1 - t ^ ((d : ℝ) / 2))) else 0 := by
    intro t ht
    rw [Measure.restrict_apply (measurableSet_le measurable_const hmeas_nsq)]
    by_cases ht1 : t < 1
    · rw [if_pos ht1]
      have hset : {x : Space d | t ≤ ‖x‖ ^ 2} ∩ B = B \ Metric.ball (0 : Space d) (√t) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, B, Metric.mem_ball,
          dist_zero_right, Set.mem_sdiff, not_lt]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h2, Real.sqrt_le_iff.mpr ⟨norm_nonneg x, h1⟩⟩
        · rintro ⟨h1, h2⟩
          exact ⟨(Real.sqrt_le_iff.mp h2).2, h1⟩
      rw [hset]
      have hsqrt_lt : √t < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using ht1)
      have hsub : Metric.ball (0 : Space d) (√t) ⊆ B :=
        Metric.ball_subset_ball hsqrt_lt.le
      have hb_eq : volume (Metric.ball (0 : Space d) (√t)) =
          ENNReal.ofReal ((√t) ^ d * volB) := by
        rw [← ENNReal.ofReal_toReal measure_ball_lt_top.ne,
          volume_ball_toReal hd 0 (Real.sqrt_nonneg t)]
      have hpow_rt : (√t) ^ d = t ^ ((d : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
        congr 1; ring
      rw [measure_sdiff hsub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne]
      rw [← ENNReal.ofReal_toReal hB_fin, hb_eq, hpow_rt,
        ← ENNReal.ofReal_sub _ (by positivity)]
      congr 1; ring
    · rw [if_neg ht1]
      have hempty : {x : Space d | t ≤ ‖x‖ ^ 2} ∩ B = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, B, Metric.mem_ball, dist_zero_right,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        have hsq : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
        linarith
      rw [hempty, measure_empty]
  have hlint : (∫⁻ t in Set.Ioi (0 : ℝ), (volume.restrict B) {x : Space d | t ≤ ‖x‖ ^ 2}) =
      ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (volB * (1 - t ^ ((d : ℝ) / 2))) := by
    have hsplit : (∫⁻ t in Set.Ioi (0 : ℝ), (volume.restrict B) {x : Space d | t ≤ ‖x‖ ^ 2}) =
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (volB * (1 - t ^ ((d : ℝ) / 2))) := by
      have h1 : ∫⁻ t in Set.Ioi (0 : ℝ), (volume.restrict B) {x : Space d | t ≤ ‖x‖ ^ 2} =
          ∫⁻ t in Set.Ioi (0 : ℝ),
            Set.indicator (Set.Ioo 0 1)
              (fun t => ENNReal.ofReal (volB * (1 - t ^ ((d : ℝ) / 2)))) t := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        rw [hmeas_t t ht]
        by_cases ht1 : t < 1
        · rw [if_pos ht1, Set.indicator_of_mem (show t ∈ Set.Ioo (0 : ℝ) 1 from ⟨ht, ht1⟩)]
        · rw [if_neg ht1, Set.indicator_of_notMem (fun h => ht1 h.2)]
      rw [h1, lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_self_of_subset_left Set.Ioo_subset_Ioi_self]
    rw [hsplit, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [hlint]
  have hcont_g : ContinuousOn (fun t : ℝ => volB * (1 - t ^ ((d : ℝ) / 2))) (Set.Icc 0 1) := by
    refine continuousOn_const.mul (continuousOn_const.sub ?_)
    exact ContinuousOn.rpow_const continuousOn_id fun _ _ => Or.inr (by positivity)
  have hnn_g : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ volB * (1 - t ^ ((d : ℝ) / 2)) := by
    intro t ht
    have hle : t ^ ((d : ℝ) / 2) ≤ 1 := Real.rpow_le_one ht.1.le ht.2 (by positivity)
    exact mul_nonneg hvolB_pos.le (sub_nonneg.mpr hle)
  have hint_g : IntegrableOn (fun t : ℝ => volB * (1 - t ^ ((d : ℝ) / 2))) (Set.Ioc 0 1) volume :=
    (hcont_g.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint_g (ae_restrict_of_forall_mem measurableSet_Ioc hnn_g),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc hnn_g)]
  have hd_half_gt : (-1 : ℝ) < (d : ℝ) / 2 := by
    have : (0 : ℝ) < (d : ℝ) / 2 := by positivity
    linarith
  rw [← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    intervalIntegrable_const (intervalIntegral.intervalIntegrable_rpow' hd_half_gt)]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
    integral_rpow (Or.inl hd_half_gt)]
  rw [Real.one_rpow, Real.zero_rpow (by positivity), sub_zero]
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  have hd2' : (d : ℝ) / 2 + 1 ≠ 0 := by positivity
  field_simp
  ring

/-! ### Part 5: Smooth radial potential, center-of-mass minimizer, and `k = 1` -/

private lemma potential_orth_center {d : ℕ} (p : ℕ) (hp : 1 ≤ p)
    (ρ : Space d → ℝ) (hInt : Integrable ρ) (hRange : ∀ᵐ x ∂volume, 0 ≤ ρ x ∧ ρ x ≤ 1)
    (hPos : 0 < ∫ x, ρ x) :
    ∃ z0 : Space d, ∀ j : Fin d,
      (∫ x, ρ x * ((1 + (‖x - z0‖ ^ 2) ^ (2 * p)) ^ (-(1 / (4 * (p : ℝ)))) * (x - z0) j)) = 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  set volR := ∫ x, ρ x
  let w : ℝ → ℝ := fun s => (1 + s ^ (2 * p)) ^ (-(1 / (4 * (p : ℝ))))
  let Φ : Space d → ℝ := fun y => (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(‖y‖ ^ 2), w s
  have hbase_ge_one : ∀ s : ℝ, 1 ≤ 1 + s ^ (2 * p) := fun s => by
    have : 0 ≤ s ^ (2 * p) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg s) p
    linarith
  have hbase_pos : ∀ s : ℝ, 0 < 1 + s ^ (2 * p) := fun s => by linarith [hbase_ge_one s]
  have hw_pos : ∀ s : ℝ, 0 < w s := fun s => Real.rpow_pos_of_pos (hbase_pos s) _
  have hw_cd : ContDiff ℝ ∞ w :=
    (contDiff_const.add (contDiff_id.pow (2 * p))).rpow_const_of_ne fun s => (hbase_pos s).ne'
  have hw_cont : Continuous w := hw_cd.continuous
  have hw_mul_norm_le : ∀ y : Space d, w (‖y‖ ^ 2) * ‖y‖ ≤ 1 := by
    intro y
    have hsq : (w (‖y‖ ^ 2) * ‖y‖) ^ 2 ≤ 1 := by
      have h1 : (w (‖y‖ ^ 2)) ^ 2 = (1 + (‖y‖ ^ 2) ^ (2 * p)) ^ (-(1 / (2 * (p : ℝ)))) := by
        dsimp only [w]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hbase_pos _).le]
        congr 1; push_cast; field_simp; ring
      rw [mul_pow, h1]
      by_cases hy : ‖y‖ = 0
      · simp [hy]
      · have hy2 : 0 < ‖y‖ ^ 2 := sq_pos_of_ne_zero hy
        have hle : (1 + (‖y‖ ^ 2) ^ (2 * p)) ^ (-(1 / (2 * (p : ℝ)))) ≤
            ((‖y‖ ^ 2) ^ (2 * p)) ^ (-(1 / (2 * (p : ℝ)))) :=
          Real.rpow_le_rpow_of_nonpos (pow_pos hy2 _) (by linarith) (neg_nonpos.mpr (by positivity))
        have hpow_simp : ((‖y‖ ^ 2) ^ (2 * p)) ^ (-(1 / (2 * (p : ℝ)))) = (‖y‖ ^ 2)⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hy2.le]
          have hm : ((2 * p : ℕ) : ℝ) * (-(1 / (2 * (p : ℝ)))) = -1 := by
            push_cast; field_simp
          rw [hm, Real.rpow_neg_one]
        rw [hpow_simp] at hle
        calc (1 + (‖y‖ ^ 2) ^ (2 * p)) ^ (-(1 / (2 * (p : ℝ)))) * ‖y‖ ^ 2
            ≤ (‖y‖ ^ 2)⁻¹ * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_right hle hy2.le
          _ = 1 := inv_mul_cancel₀ hy2.ne'
    nlinarith [hw_pos (‖y‖ ^ 2), norm_nonneg y]
  have hΦ_fderiv : ∀ y : Space d, HasFDerivAt Φ (innerSL ℝ (w (‖y‖ ^ 2) • y)) y := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, w s)
        ((1 / 2 : ℝ) * w (‖y‖ ^ 2)) (‖y‖ ^ 2) :=
      (intervalIntegral.integral_hasDerivAt_right (hw_cont.intervalIntegrable 0 (‖y‖ ^ 2))
        hw_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hw_cont.continuousAt).const_mul _
    have h2 : HasFDerivAt (fun z : Space d => ‖z‖ ^ 2) (2 • innerSL ℝ y) y :=
      (hasStrictFDerivAt_norm_sq y).hasFDerivAt
    have hcomp := h1.comp_hasFDerivAt y h2
    have hL : ((1 / 2 : ℝ) * w (‖y‖ ^ 2)) • (2 • innerSL ℝ y) =
        innerSL ℝ (w (‖y‖ ^ 2) • y) := by
      ext v
      simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
        real_inner_smul_left, smul_eq_mul]
      change ((1 / 2 : ℝ) * w (‖y‖ ^ 2)) * ((2 : ℕ) • ⟪y, v⟫) = w (‖y‖ ^ 2) * ⟪y, v⟫
      rw [nsmul_eq_mul]
      push_cast
      ring
    rw [hL] at hcomp
    exact hcomp
  have hΦ_grad_le : ∀ y : Space d, ‖innerSL ℝ (w (‖y‖ ^ 2) • y)‖ ≤ 1 := by
    intro y
    rw [norm_innerSL_eq, norm_smul, Real.norm_of_nonneg (hw_pos _).le]
    exact hw_mul_norm_le y
  have hΦ_lip : ∀ y1 y2 : Space d, ‖Φ y1 - Φ y2‖ ≤ ‖y1 - y2‖ := by
    intro y1 y2
    have h := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y _ => (hΦ_fderiv y).hasFDerivWithinAt) (fun y _ => hΦ_grad_le y)
      (Set.mem_univ y2) (Set.mem_univ y1)
    simpa only [one_mul] using h
  have hΦ_cont : Continuous Φ :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun a b => by
      simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using hΦ_lip a b).continuous
  have hΦ_growth : ∀ y : Space d, 1 ≤ ‖y‖ → (3 / 4 : ℝ) * (‖y‖ - 1) ≤ Φ y := by
    intro y hy
    have hΦ_split : Φ y = (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..1, w s) +
        (1 / 2 : ℝ) * (∫ s in (1 : ℝ)..(‖y‖ ^ 2), w s) := by
      dsimp only [Φ]
      rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals
        (hw_cont.intervalIntegrable 0 1) (hw_cont.intervalIntegrable 1 (‖y‖ ^ 2))]
    rw [hΦ_split]
    have hpart1 : 0 ≤ (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..1, w s) :=
      mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg zero_le_one fun s _ => (hw_pos s).le)
    have h1_le_sq : (1 : ℝ) ≤ ‖y‖ ^ 2 := by nlinarith
    have hw_lower : ∀ s ∈ Set.Icc (1 : ℝ) (‖y‖ ^ 2),
        (3 / 4 : ℝ) * s ^ (-(1 / 2 : ℝ)) ≤ w s := by
      intro s hs
      have hs1 : 1 ≤ s := hs.1
      have hs_pos : 0 < s := by linarith
      have hsp : 1 ≤ s ^ (2 * p) := one_le_pow₀ hs1
      have hle2 : 1 + s ^ (2 * p) ≤ 2 * s ^ (2 * p) := by linarith
      have hrp : (2 * s ^ (2 * p)) ^ (-(1 / (4 * (p : ℝ)))) ≤ w s :=
        Real.rpow_le_rpow_of_nonpos (hbase_pos s) hle2 (neg_nonpos.mpr (by positivity))
      have hsplit : (2 * s ^ (2 * p)) ^ (-(1 / (4 * (p : ℝ)))) =
          (2 : ℝ) ^ (-(1 / (4 * (p : ℝ)))) * s ^ (-(1 / 2 : ℝ)) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le]
        congr 1; push_cast; field_simp; ring
      rw [hsplit] at hrp
      have h34 : (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (-(1 / (4 * (p : ℝ)))) := by
        have h_exp : -(1 / 4 : ℝ) ≤ -(1 / (4 * (p : ℝ))) := by
          have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
          have h1 : 1 / (4 * (p : ℝ)) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
          linarith
        have h2 : (2 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (2 : ℝ) ^ (-(1 / (4 * (p : ℝ)))) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h_exp
        have h3 : (3 / 4 : ℝ) ^ 4 ≤ (2 : ℝ)⁻¹ := by norm_num
        have h4 : (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
          have hpow : ((3 / 4 : ℝ) ^ 4) ^ (1 / 4 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) h3 (by positivity)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hpow
          have heq1 : ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 := by norm_num
          rw [heq1, Real.rpow_one] at hpow
          rw [Real.rpow_neg zero_le_two]
          simpa only [Real.inv_rpow zero_le_two] using hpow
        exact h4.trans h2
      exact (mul_le_mul_of_nonneg_right h34 (Real.rpow_nonneg hs_pos.le _)).trans hrp
    have hint_low : (∫ s in (1 : ℝ)..(‖y‖ ^ 2), (3 / 4 : ℝ) * s ^ (-(1 / 2 : ℝ))) ≤
        ∫ s in (1 : ℝ)..(‖y‖ ^ 2), w s := by
      refine intervalIntegral.integral_mono_on h1_le_sq ?_ (hw_cont.intervalIntegrable _ _) hw_lower
      exact (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
    have hint_eval : (∫ s in (1 : ℝ)..(‖y‖ ^ 2), (3 / 4 : ℝ) * s ^ (-(1 / 2 : ℝ))) =
        (3 / 2 : ℝ) * (‖y‖ - 1) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
      have hexp : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
      rw [hexp, Real.one_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg y)]
      ring
    linarith
  let F : Space d → ℝ := fun z => ∫ x, ρ x * (Φ (x - z) - Φ x)
  have hF_int : ∀ z : Space d, Integrable (fun x => ρ x * (Φ (x - z) - Φ x)) := by
    intro z
    have hcont : Continuous (fun x : Space d => Φ (x - z) - Φ x) :=
      (hΦ_cont.comp (continuous_id.sub continuous_const)).sub hΦ_cont
    refine Integrable.mono' (hInt.norm.const_mul ‖z‖)
      (hInt.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul, mul_comm]
    have hbd : ‖Φ (x - z) - Φ x‖ ≤ ‖z‖ := by
      have := hΦ_lip (x - z) x
      rwa [sub_sub_cancel_left, norm_neg] at this
    exact mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
  have hF_fderiv : ∀ z : Space d,
      HasFDerivAt F (∫ x, (-(ρ x)) • innerSL ℝ (w (‖x - z‖ ^ 2) • (x - z))) z := by
    intro z
    let G : Space d → Space d → ℝ := fun z' x => ρ x * (Φ (x - z') - Φ x)
    let G' : Space d → Space d → Space d →L[ℝ] ℝ :=
      fun z' x => (-(ρ x)) • innerSL ℝ (w (‖x - z'‖ ^ 2) • (x - z'))
    have hG_diff : ∀ x z', HasFDerivAt (fun z'' => G z'' x) (G' z' x) z' := by
      intro x z'
      have hsub : HasFDerivAt (fun z'' : Space d => x - z'')
          (-(ContinuousLinearMap.id ℝ (Space d))) z' :=
        (hasFDerivAt_id z').const_sub x
      have hcomp := (hΦ_fderiv (x - z')).comp z' hsub
      have hsub2 := hcomp.sub_const (Φ x)
      have hmul := hsub2.const_mul (ρ x)
      have hL : ρ x • ((innerSL ℝ (w (‖x - z'‖ ^ 2) • (x - z'))).comp
          (-(ContinuousLinearMap.id ℝ (Space d)))) = G' z' x := by
        ext v
        simp [G', innerSL_apply_apply]
      rwa [hL] at hmul
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := G) (F' := G')
      (s := Set.univ) Filter.univ_mem ?_ (hF_int z) ?_ ?_ hInt.norm ?_
    · exact Filter.Eventually.of_forall fun z' => (hF_int z').aestronglyMeasurable
    · have hcont_g : Continuous (fun x : Space d => innerSL ℝ (w (‖x - z‖ ^ 2) • (x - z))) :=
        (innerSL ℝ : Space d →L[ℝ] StrongDual ℝ (Space d)).continuous.comp
          ((hw_cont.comp ((continuous_id.sub continuous_const).norm.pow 2)).smul
            (continuous_id.sub continuous_const))
      exact (hInt.aestronglyMeasurable.neg).smul hcont_g.aestronglyMeasurable
    · filter_upwards with x
      intro z' _
      dsimp only [G']
      rw [norm_smul, norm_neg]
      exact mul_le_of_le_one_right (norm_nonneg _) (hΦ_grad_le (x - z'))
    · filter_upwards with x
      intro z' _
      exact hG_diff x z'
  have hF_cont : Continuous F :=
    continuous_iff_continuousAt.mpr fun z => (hF_fderiv z).continuousAt
  have hlim_M : Tendsto (fun M : ℕ => ∫ x, (Metric.ball (0 : Space d) (M : ℝ)).indicator ρ x)
      atTop (𝓝 volR) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖ρ x‖) ?_ hInt.norm ?_ ?_
    · intro M; exact hInt.aestronglyMeasurable.indicator measurableSet_ball
    · intro M; filter_upwards with x; exact norm_indicator_le_norm_self _ _
    · filter_upwards with x
      obtain ⟨M0, hM0⟩ := exists_nat_gt ‖x‖
      have hev : ∀ᶠ M : ℕ in atTop,
          (Metric.ball (0 : Space d) (M : ℝ)).indicator ρ x = ρ x := by
        filter_upwards [eventually_ge_atTop M0] with M hM
        apply Set.indicator_of_mem
        simp only [Metric.mem_ball, dist_zero_right]
        exact hM0.trans_le (by exact_mod_cast hM)
      exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  obtain ⟨M0, hM0⟩ := eventually_atTop.mp
    (hlim_M.eventually (Ioi_mem_nhds (show (7 / 8 : ℝ) * volR < volR by linarith)))
  set M : ℝ := (M0 : ℝ)
  have hM_nn : 0 ≤ M := Nat.cast_nonneg M0
  have hBM_mass : (7 / 8 : ℝ) * volR < ∫ x in Metric.ball (0 : Space d) M, ρ x := by
    rw [← integral_indicator measurableSet_ball]
    exact hM0 M0 le_rfl
  set R_big : ℝ := max (M + 1) (4 * M + 3)
  have hR_big_nn : 0 ≤ R_big := le_trans (by linarith) (le_max_left _ _)
  have hF_pos_outside : ∀ z : Space d, R_big ≤ ‖z‖ → 0 < F z := by
    intro z hz
    have h1 : M + 1 ≤ ‖z‖ := (le_max_left _ _).trans hz
    have h2 : 4 * M + 3 ≤ ‖z‖ := (le_max_right _ _).trans hz
    set BM : Set (Space d) := Metric.ball (0 : Space d) M
    have hΦ_zero : Φ 0 = 0 := by simp [Φ]
    have hpw : ∀ᵐ x ∂volume,
        (BM.indicator (fun x => ρ x * ((3 / 4 : ℝ) * (‖z‖ - M - 1) - M)) x +
         BMᶜ.indicator (fun x => ρ x * (-‖z‖)) x) ≤ ρ x * (Φ (x - z) - Φ x) := by
      filter_upwards [hRange] with x hx
      by_cases hxM : x ∈ BM
      · rw [Set.indicator_of_mem hxM, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hxM),
          add_zero]
        apply mul_le_mul_of_nonneg_left _ hx.1
        have hxm : ‖x‖ < M := by simpa [BM, Metric.mem_ball, dist_zero_right] using hxM
        have hdist : ‖z‖ - M ≤ ‖x - z‖ := by
          have := norm_sub_norm_le z x; rw [norm_sub_rev] at this; linarith
        have hlow := hΦ_growth (x - z) (by linarith)
        have hΦx : Φ x ≤ M := by
          have hlip0 := hΦ_lip x 0
          rw [hΦ_zero, sub_zero, sub_zero, Real.norm_eq_abs] at hlip0
          linarith [le_abs_self (Φ x)]
        linarith
      · rw [Set.indicator_of_notMem hxM, Set.indicator_of_mem hxM, zero_add]
        apply mul_le_mul_of_nonneg_left _ hx.1
        have hlip := hΦ_lip (x - z) x
        rw [sub_sub_cancel_left, norm_neg, Real.norm_eq_abs] at hlip
        linarith [neg_le_of_abs_le hlip]
    have hint_low : Integrable (fun x =>
        BM.indicator (fun x => ρ x * ((3 / 4 : ℝ) * (‖z‖ - M - 1) - M)) x +
        BMᶜ.indicator (fun x => ρ x * (-‖z‖)) x) :=
      ((hInt.mul_const _).indicator measurableSet_ball).add
        ((hInt.mul_const _).indicator measurableSet_ball.compl)
    have hlow_int := integral_mono_ae hint_low (hF_int z) hpw
    rw [integral_add ((hInt.mul_const _).indicator measurableSet_ball)
      ((hInt.mul_const _).indicator measurableSet_ball.compl),
      integral_indicator measurableSet_ball, integral_indicator measurableSet_ball.compl,
      integral_mul_const, integral_mul_const] at hlow_int
    set m1 := ∫ x in BM, ρ x
    set m2 := ∫ x in BMᶜ, ρ x
    have hm12 : m1 + m2 = volR := integral_add_compl measurableSet_ball hInt
    have hm2_lt : m2 < (1 / 8 : ℝ) * volR := by linarith
    have hcoeff_nn : 0 ≤ (3 / 4 : ℝ) * (‖z‖ - M - 1) - M := by linarith
    have hval1 : (7 / 8 : ℝ) * volR * ((3 / 4 : ℝ) * (‖z‖ - M - 1) - M) ≤
        m1 * ((3 / 4 : ℝ) * (‖z‖ - M - 1) - M) :=
      mul_le_mul_of_nonneg_right hBM_mass.le hcoeff_nn
    have hval2 : -((1 / 8 : ℝ) * volR) * ‖z‖ ≤ m2 * (-‖z‖) := by nlinarith [norm_nonneg z]
    have hpos_rhs : 0 < (7 / 8 : ℝ) * volR * ((3 / 4 : ℝ) * (‖z‖ - M - 1) - M) +
        (-((1 / 8 : ℝ) * volR) * ‖z‖) := by
      have hlin : 0 < (17 / 32 : ℝ) * ‖z‖ - (49 / 32 : ℝ) * M - 21 / 32 := by linarith
      have hfact : (7 / 8 : ℝ) * volR * ((3 / 4 : ℝ) * (‖z‖ - M - 1) - M) +
          (-((1 / 8 : ℝ) * volR) * ‖z‖) =
          volR * ((17 / 32 : ℝ) * ‖z‖ - (49 / 32 : ℝ) * M - 21 / 32) := by ring
      rw [hfact]
      exact mul_pos hPos hlin
    linarith
  have hK_ne : (Metric.closedBall (0 : Space d) R_big).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR_big_nn⟩
  obtain ⟨z0, _, hz0_min⟩ :=
    (isCompact_closedBall (0 : Space d) R_big).exists_isMinOn hK_ne hF_cont.continuousOn
  have hF0 : F 0 = 0 := by simp [F]
  have hz0_le_zero : F z0 ≤ 0 := by
    rw [← hF0]; exact hz0_min (Metric.mem_closedBall_self hR_big_nn)
  have hz0_global : ∀ z : Space d, F z0 ≤ F z := by
    intro z
    by_cases hz : z ∈ Metric.closedBall (0 : Space d) R_big
    · exact hz0_min hz
    · simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hz
      exact hz0_le_zero.trans (hF_pos_outside z hz.le).le
  have hz0_lmin : IsLocalMin F z0 := Filter.Eventually.of_forall hz0_global
  have hF_deriv_zero :
      (∫ x, (-(ρ x)) • innerSL ℝ (w (‖x - z0‖ ^ 2) • (x - z0))) = 0 := by
    rw [← (hF_fderiv z0).fderiv]
    exact hz0_lmin.fderiv_eq_zero
  refine ⟨z0, fun j => ?_⟩
  have hint_der : Integrable (fun x : Space d =>
      (-(ρ x)) • innerSL ℝ (w (‖x - z0‖ ^ 2) • (x - z0))) := by
    have hcont_g : Continuous (fun x : Space d => innerSL ℝ (w (‖x - z0‖ ^ 2) • (x - z0))) :=
      (innerSL ℝ : Space d →L[ℝ] StrongDual ℝ (Space d)).continuous.comp
        ((hw_cont.comp ((continuous_id.sub continuous_const).norm.pow 2)).smul
          (continuous_id.sub continuous_const))
    refine Integrable.mono' hInt.norm
      ((hInt.aestronglyMeasurable.neg).smul hcont_g.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_smul, norm_neg]
    exact mul_le_of_le_one_right (norm_nonneg _) (hΦ_grad_le (x - z0))
  have hev0 : (∫ x, (-(ρ x)) • innerSL ℝ (w (‖x - z0‖ ^ 2) • (x - z0)))
      (EuclideanSpace.single j (1 : ℝ)) = 0 := by
    rw [hF_deriv_zero]; rfl
  rw [ContinuousLinearMap.integral_apply hint_der] at hev0
  have hsimp : (fun x : Space d =>
      ((-(ρ x)) • innerSL ℝ (w (‖x - z0‖ ^ 2) • (x - z0))) (EuclideanSpace.single j (1 : ℝ))) =
      fun x => -(ρ x * (w (‖x - z0‖ ^ 2) * (x - z0) j)) := by
    ext x
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
      smul_eq_mul, EuclideanSpace.inner_single_right, one_mul,
      starRingEnd_apply, star_trivial, PiLp.smul_apply]
    ring
  rw [hsimp, integral_neg, neg_eq_zero] at hev0
  exact hev0

private lemma radial_fields_grad_sum_le {d : ℕ} (p : ℕ) (hp : 1 ≤ p) (z0 x : Space d) :
    ∑ j : Fin d,
      ‖fderiv ℝ (fun z : Space d =>
        (1 + (‖z - z0‖ ^ 2) ^ (2 * p)) ^ (-(1 / (4 * (p : ℝ)))) * (z - z0) j) x‖ ^ 2 ≤ (d : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  let w : ℝ → ℝ := fun s => (1 + s ^ (2 * p)) ^ (-(1 / (4 * (p : ℝ))))
  have hbase_ge_one : ∀ s : ℝ, 1 ≤ 1 + s ^ (2 * p) := fun s => by
    have : 0 ≤ s ^ (2 * p) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg s) p
    linarith
  have hbase_pos : ∀ s : ℝ, 0 < 1 + s ^ (2 * p) := fun s => by linarith [hbase_ge_one s]
  have hw_pos : ∀ s : ℝ, 0 < w s := fun s => Real.rpow_pos_of_pos (hbase_pos s) _
  have hw_le_one : ∀ s : ℝ, w s ≤ 1 := fun s =>
    Real.rpow_le_one_of_one_le_of_nonpos (hbase_ge_one s) (neg_nonpos.mpr (by positivity))
  set y : Space d := x - z0
  set s : ℝ := ‖y‖ ^ 2
  have hs_nn : 0 ≤ s := sq_nonneg _
  set α : ℝ := (1 + s ^ (2 * p)) ^ (-(1 / (4 * (p : ℝ))) - 1) * s ^ (2 * p - 1)
  have hα_nn : 0 ≤ α := mul_nonneg (Real.rpow_nonneg (hbase_pos s).le _) (pow_nonneg hs_nn _)
  have hαs_le_w : α * s ≤ w s := by
    have hsp : s ^ (2 * p - 1) * s = s ^ (2 * p) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hpow_sub : (1 + s ^ (2 * p)) ^ (-(1 / (4 * (p : ℝ))) - 1) =
        w s * (1 + s ^ (2 * p))⁻¹ := by
      dsimp only [w]
      rw [Real.rpow_sub (hbase_pos s), Real.rpow_one, div_eq_mul_inv]
    calc α * s = (1 + s ^ (2 * p)) ^ (-(1 / (4 * (p : ℝ))) - 1) * (s ^ (2 * p - 1) * s) := by ring
      _ = w s * (s ^ (2 * p) / (1 + s ^ (2 * p))) := by rw [hsp, hpow_sub]; ring
      _ ≤ w s * 1 := by
          apply mul_le_mul_of_nonneg_left _ (hw_pos s).le
          rw [div_le_one (hbase_pos s)]; linarith
      _ = w s := mul_one _
  have hw_deriv : HasDerivAt w (-(1 / 2 : ℝ) * α) s := by
    have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) + t ^ (2 * p)) ((2 * p : ℕ) * s ^ (2 * p - 1)) s := by
      have h0 := (hasDerivAt_pow (2 * p) s).const_add (1 : ℝ)
      exact h0
    have h2 := h1.rpow_const (p := -(1 / (4 * (p : ℝ)))) (Or.inl (hbase_pos s).ne')
    convert h2 using 1
    dsimp only [α]
    push_cast
    field_simp
    ring
  have hu_fderiv : ∀ j : Fin d,
      HasFDerivAt (fun z : Space d => w (‖z - z0‖ ^ 2) * (z - z0) j)
        (innerSL ℝ (w s • EuclideanSpace.single j (1 : ℝ) - (α * y j) • y)) x := by
    intro j
    have hsub : HasFDerivAt (fun z : Space d => z - z0)
        (ContinuousLinearMap.id ℝ (Space d)) x :=
      (hasFDerivAt_id x).sub_const z0
    have hnsq : HasFDerivAt (fun z : Space d => ‖z - z0‖ ^ 2) (2 • innerSL ℝ y) x := by
      have hcomp := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.comp x hsub
      rw [ContinuousLinearMap.comp_id] at hcomp
      exact hcomp
    have hw_fd : HasFDerivAt (fun z : Space d => w (‖z - z0‖ ^ 2))
        ((-(1 / 2 : ℝ) * α) • (2 • innerSL ℝ y)) x := by
      have hcomp := HasDerivAt.comp_hasFDerivAt x hw_deriv hnsq
      exact hcomp
    have hcoord_fd : HasFDerivAt (fun z : Space d => (z - z0) j)
        (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))) x := by
      have hlin := (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp x hsub
      rw [ContinuousLinearMap.comp_id] at hlin
      have heq : (fun z : Space d => (z - z0) j) =
          fun z => inner ℝ (EuclideanSpace.single j (1 : ℝ)) (z - z0) := by
        ext z; simp [EuclideanSpace.inner_single_left]
      rw [heq]
      exact hlin
    have hmul := hw_fd.mul hcoord_fd
    have hL : w s • innerSL ℝ (EuclideanSpace.single j (1 : ℝ)) +
        y j • ((-(1 / 2 : ℝ) * α) • (2 • innerSL ℝ y)) =
        innerSL ℝ (w s • EuclideanSpace.single j (1 : ℝ) - (α * y j) • y) := by
      ext v
      simp [innerSL_apply_apply, EuclideanSpace.inner_single_left]
      ring
    change HasFDerivAt (fun z : Space d => w (‖z - z0‖ ^ 2) * (z - z0) j)
      (w s • innerSL ℝ (EuclideanSpace.single j (1 : ℝ)) +
        y j • ((-(1 / 2 : ℝ) * α) • (2 • innerSL ℝ y))) x at hmul
    rwa [hL] at hmul
  have hnorm_j : ∀ j : Fin d,
      ‖fderiv ℝ (fun z : Space d => w (‖z - z0‖ ^ 2) * (z - z0) j) x‖ ^ 2 =
        (w s) ^ 2 - 2 * w s * α * (y j) ^ 2 + α ^ 2 * (y j) ^ 2 * s := by
    intro j
    rw [(hu_fderiv j).fderiv, norm_innerSL_eq, norm_sub_sq_real]
    have hnorm_e : ‖w s • EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = (w s) ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (hw_pos s).le, PiLp.norm_single,
        norm_one, mul_one]
    have hnorm_y : ‖(α * y j) • y‖ ^ 2 = α ^ 2 * (y j) ^ 2 * s := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow]
    have hinner : ⟪w s • EuclideanSpace.single j (1 : ℝ), (α * y j) • y⟫ =
        w s * α * (y j) ^ 2 := by
      rw [real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left,
        starRingEnd_apply, star_trivial, one_mul]
      ring
    rw [hnorm_e, hnorm_y, hinner]
    ring
  have hsum_y : ∑ j : Fin d, (y j) ^ 2 = s := by
    dsimp only [s]
    rw [EuclideanSpace.norm_sq_eq]
    congr 1; ext j; rw [Real.norm_eq_abs, sq_abs]
  calc ∑ j : Fin d, ‖fderiv ℝ (fun z : Space d => w (‖z - z0‖ ^ 2) * (z - z0) j) x‖ ^ 2
      = ∑ j : Fin d, ((w s) ^ 2 - 2 * w s * α * (y j) ^ 2 + α ^ 2 * (y j) ^ 2 * s) := by
        congr 1; ext j; exact hnorm_j j
    _ = (d : ℝ) * (w s) ^ 2 - 2 * w s * α * (∑ j : Fin d, (y j) ^ 2) +
          α ^ 2 * (∑ j : Fin d, (y j) ^ 2) * s := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = (d : ℝ) * (w s) ^ 2 - α * s * (2 * w s - α * s) := by rw [hsum_y]; ring
    _ ≤ (d : ℝ) * (w s) ^ 2 := by
        have hsub_nn : 0 ≤ α * s * (2 * w s - α * s) :=
          mul_nonneg (mul_nonneg hα_nn hs_nn) (by linarith [hw_pos s])
        linarith
    _ ≤ (d : ℝ) := by
        have hw2 : (w s) ^ 2 ≤ 1 := by nlinarith [hw_pos s, hw_le_one s]
        nlinarith

private lemma radial_fields_mass_sum_ge {d : ℕ} (hd : 1 ≤ d) (p : ℕ) (hp : 1 ≤ p)
    (ρ : Space d → ℝ) (hInt : Integrable ρ) (hRange : ∀ᵐ x ∂volume, 0 ≤ ρ x ∧ ρ x ≤ 1)
    (hmass : (∫ x, ρ x) = (volume (Metric.ball (0 : Space d) 1)).toReal)
    (z0 : Space d) :
    (2 : ℝ) ^ (-(1 / (2 * (p : ℝ)))) *
      (((d : ℝ) / ((d : ℝ) + 2)) * (volume (Metric.ball (0 : Space d) 1)).toReal) ≤
    ∑ j : Fin d, mass ρ (fun x =>
      (1 + (‖x - z0‖ ^ 2) ^ (2 * p)) ^ (-(1 / (4 * (p : ℝ)))) * (x - z0) j) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  set volB := (volume (Metric.ball (0 : Space d) 1)).toReal
  have hvolB_pos : 0 < volB := volume_unitBall_toReal_pos hd
  let w : ℝ → ℝ := fun s => (1 + s ^ (2 * p)) ^ (-(1 / (4 * (p : ℝ))))
  let u : Fin d → Space d → ℝ := fun j x => w (‖x - z0‖ ^ 2) * (x - z0) j
  let ψ : ℝ → ℝ := fun s => (w s) ^ 2 * s
  have hbase_ge_one : ∀ s : ℝ, 1 ≤ 1 + s ^ (2 * p) := fun s => by
    have : 0 ≤ s ^ (2 * p) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg s) p
    linarith
  have hbase_pos : ∀ s : ℝ, 0 < 1 + s ^ (2 * p) := fun s => by linarith [hbase_ge_one s]
  have hw_pos : ∀ s : ℝ, 0 < w s := fun s => Real.rpow_pos_of_pos (hbase_pos s) _
  have hw_cont : Continuous w :=
    (continuous_const.add (continuous_pow (2 * p))).rpow_const fun s => Or.inl (hbase_pos s).ne'
  have hψ_cont : Continuous ψ := (hw_cont.pow 2).mul continuous_id
  have hψ_rpow_eq : ∀ s : ℝ, ψ s = (1 + s ^ (2 * p)) ^ (-(1 / (2 * (p : ℝ)))) * s := by
    intro s
    dsimp only [ψ, w]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hbase_pos s).le]
    congr 1; push_cast; field_simp; ring
  have hψ_le_one : ∀ y : Space d, ψ (‖y‖ ^ 2) ≤ 1 := by
    intro y
    rw [hψ_rpow_eq]
    by_cases hy : ‖y‖ = 0
    · simp [hy]
    · have hy2 : 0 < ‖y‖ ^ 2 := sq_pos_of_ne_zero hy
      have hle : (1 + (‖y‖ ^ 2) ^ (2 * p)) ^ (-(1 / (2 * (p : ℝ)))) ≤
          ((‖y‖ ^ 2) ^ (2 * p)) ^ (-(1 / (2 * (p : ℝ)))) :=
        Real.rpow_le_rpow_of_nonpos (pow_pos hy2 _) (by linarith) (neg_nonpos.mpr (by positivity))
      have hpow_simp : ((‖y‖ ^ 2) ^ (2 * p)) ^ (-(1 / (2 * (p : ℝ)))) = (‖y‖ ^ 2)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy2.le]
        have hm : ((2 * p : ℕ) : ℝ) * (-(1 / (2 * (p : ℝ)))) = -1 := by
          push_cast; field_simp
        rw [hm, Real.rpow_neg_one]
      rw [hpow_simp] at hle
      calc (1 + (‖y‖ ^ 2) ^ (2 * p)) ^ (-(1 / (2 * (p : ℝ)))) * ‖y‖ ^ 2
          ≤ (‖y‖ ^ 2)⁻¹ * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_right hle hy2.le
        _ = 1 := inv_mul_cancel₀ hy2.ne'
  set c2p : ℝ := (2 : ℝ) ^ (-(1 / (2 * (p : ℝ))))
  have hc2p_pos : 0 < c2p := Real.rpow_pos_of_pos zero_lt_two _
  have hψ_le_c : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ψ s ≤ c2p := by
    intro s hs0 hs1
    rw [hψ_rpow_eq]
    by_cases hs : s = 0
    · simp [hs, hc2p_pos.le]
    · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
      have hpow_le : s ^ (2 * p) ≤ 1 := pow_le_one₀ hs0 hs1
      have hrp : (1 + s ^ (2 * p)) ^ (-(1 / (2 * (p : ℝ)))) ≤
          (2 * s ^ (2 * p)) ^ (-(1 / (2 * (p : ℝ)))) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.mpr (by positivity))
      have hsplit : (2 * s ^ (2 * p)) ^ (-(1 / (2 * (p : ℝ)))) = c2p * s⁻¹ := by
        rw [Real.mul_rpow zero_le_two (pow_nonneg hs0 _)]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hs0]
        have hm : ((2 * p : ℕ) : ℝ) * (-(1 / (2 * (p : ℝ)))) = -1 := by push_cast; field_simp
        rw [hm, Real.rpow_neg_one]
      rw [hsplit] at hrp
      calc (1 + s ^ (2 * p)) ^ (-(1 / (2 * (p : ℝ)))) * s
          ≤ (c2p * s⁻¹) * s := mul_le_mul_of_nonneg_right hrp hs0
        _ = c2p := by field_simp
  have hψ_ge_c : ∀ s : ℝ, 1 ≤ s → c2p ≤ ψ s := by
    intro s hs1
    have hs_pos : 0 < s := by linarith
    rw [hψ_rpow_eq]
    have hpow_ge : 1 ≤ s ^ (2 * p) := one_le_pow₀ hs1
    have hrp : (2 * s ^ (2 * p)) ^ (-(1 / (2 * (p : ℝ)))) ≤
        (1 + s ^ (2 * p)) ^ (-(1 / (2 * (p : ℝ)))) :=
      Real.rpow_le_rpow_of_nonpos (hbase_pos s) (by linarith) (neg_nonpos.mpr (by positivity))
    have hsplit : (2 * s ^ (2 * p)) ^ (-(1 / (2 * (p : ℝ)))) = c2p * s⁻¹ := by
      rw [Real.mul_rpow zero_le_two (pow_nonneg hs_pos.le _)]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le]
      have hm : ((2 * p : ℕ) : ℝ) * (-(1 / (2 * (p : ℝ)))) = -1 := by push_cast; field_simp
      rw [hm, Real.rpow_neg_one]
    rw [hsplit] at hrp
    calc c2p = (c2p * s⁻¹) * s := by field_simp
      _ ≤ (1 + s ^ (2 * p)) ^ (-(1 / (2 * (p : ℝ)))) * s :=
        mul_le_mul_of_nonneg_right hrp hs_pos.le
  have hψ_ge_cs : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → c2p * s ≤ ψ s := by
    intro s hs0 hs1
    rw [hψ_rpow_eq]
    have hpow_le : s ^ (2 * p) ≤ 1 := pow_le_one₀ hs0 hs1
    have hrp : c2p ≤ (1 + s ^ (2 * p)) ^ (-(1 / (2 * (p : ℝ)))) :=
      Real.rpow_le_rpow_of_nonpos (hbase_pos s) (by linarith) (neg_nonpos.mpr (by positivity))
    exact mul_le_mul_of_nonneg_right hrp hs0
  set Bz : Set (Space d) := Metric.ball z0 1
  have hBz_vol : (volume Bz).toReal = volB := by
    rw [volume_ball_toReal hd z0 zero_le_one, one_pow, one_mul]
  have hBz_ind_int : Integrable (Bz.indicator (fun _ : Space d => (1 : ℝ))) :=
    (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
  have hρψ_int : Integrable (fun x => ρ x * ψ (‖x - z0‖ ^ 2)) := by
    refine Integrable.mono' hInt.norm
      (hInt.aestronglyMeasurable.mul
        (hψ_cont.comp ((continuous_id.sub continuous_const).norm.pow 2)).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_of_le_one_right (norm_nonneg _) (hψ_le_one (x - z0))
  have hBψ_int : Integrable (fun x => Bz.indicator (fun _ : Space d => (1 : ℝ)) x * ψ (‖x - z0‖ ^ 2)) := by
    refine Integrable.mono' hBz_ind_int.norm
      (hBz_ind_int.aestronglyMeasurable.mul
        (hψ_cont.comp ((continuous_id.sub continuous_const).norm.pow 2)).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_of_le_one_right (norm_nonneg _) (hψ_le_one (x - z0))
  have hbathtub : (∫ x in Bz, ψ (‖x - z0‖ ^ 2)) ≤ ∫ x, ρ x * ψ (‖x - z0‖ ^ 2) := by
    have hdiff_nn : 0 ≤ ∫ x, (ρ x - Bz.indicator (fun _ => (1 : ℝ)) x) * (ψ (‖x - z0‖ ^ 2) - c2p) := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hRange] with x hx
      by_cases hxB : x ∈ Bz
      · rw [Set.indicator_of_mem hxB]
        have hs1 : ‖x - z0‖ ^ 2 ≤ 1 := by
          have hlt : ‖x - z0‖ < 1 := by simpa [Bz, Metric.mem_ball, dist_eq_norm] using hxB
          nlinarith [norm_nonneg (x - z0)]
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hx.2])
          (sub_nonpos.mpr (hψ_le_c _ (sq_nonneg _) hs1))
      · rw [Set.indicator_of_notMem hxB, sub_zero]
        have hs1 : 1 ≤ ‖x - z0‖ ^ 2 := by
          have hge : 1 ≤ ‖x - z0‖ := by simpa [Bz, Metric.mem_ball, dist_eq_norm, not_lt] using hxB
          nlinarith
        exact mul_nonneg hx.1 (sub_nonneg.mpr (hψ_ge_c _ hs1))
    have hexpand : (fun x => (ρ x - Bz.indicator (fun _ => (1 : ℝ)) x) * (ψ (‖x - z0‖ ^ 2) - c2p)) =
        fun x => (ρ x * ψ (‖x - z0‖ ^ 2) - Bz.indicator (fun _ => (1 : ℝ)) x * ψ (‖x - z0‖ ^ 2)) -
          c2p * (ρ x - Bz.indicator (fun _ => (1 : ℝ)) x) := by
      ext x; ring
    have hint_part1 : Integrable (fun x => ρ x * ψ (‖x - z0‖ ^ 2) -
        Bz.indicator (fun _ => (1 : ℝ)) x * ψ (‖x - z0‖ ^ 2)) := hρψ_int.sub hBψ_int
    have hint_part2 : Integrable (fun x => c2p * (ρ x - Bz.indicator (fun _ => (1 : ℝ)) x)) :=
      (hInt.sub hBz_ind_int).const_mul c2p
    rw [hexpand, integral_sub hint_part1 hint_part2, integral_sub hρψ_int hBψ_int,
      integral_const_mul, integral_sub hInt hBz_ind_int] at hdiff_nn
    have hB_mass : (∫ x, Bz.indicator (fun _ : Space d => (1 : ℝ)) x) = volB := by
      rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def, hBz_vol]
    rw [hmass, hB_mass, sub_self, mul_zero, sub_zero] at hdiff_nn
    have hB_eq : (∫ x, Bz.indicator (fun _ : Space d => (1 : ℝ)) x * ψ (‖x - z0‖ ^ 2)) =
        ∫ x in Bz, ψ (‖x - z0‖ ^ 2) := by
      rw [← integral_indicator measurableSet_ball]
      congr 1; ext x; by_cases hx : x ∈ Bz <;> simp [Bz, hx]
    linarith
  have hBz_moment : c2p * (((d : ℝ) / ((d : ℝ) + 2)) * volB) ≤ ∫ x in Bz, ψ (‖x - z0‖ ^ 2) := by
    have hstep1 : (∫ x in Bz, c2p * ‖x - z0‖ ^ 2) ≤ ∫ x in Bz, ψ (‖x - z0‖ ^ 2) := by
      have hint1 : IntegrableOn (fun x : Space d => c2p * ‖x - z0‖ ^ 2) Bz :=
        (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).continuousOn.integrableOn_compact
          (isCompact_closedBall z0 1) |>.mono_set Metric.ball_subset_closedBall
      have hint2 : IntegrableOn (fun x : Space d => ψ (‖x - z0‖ ^ 2)) Bz :=
        (hψ_cont.comp ((continuous_id.sub continuous_const).norm.pow 2)).continuousOn.integrableOn_compact
          (isCompact_closedBall z0 1) |>.mono_set Metric.ball_subset_closedBall
      refine setIntegral_mono_on hint1 hint2 measurableSet_ball fun x hx => ?_
      have hs1 : ‖x - z0‖ ^ 2 ≤ 1 := by
        have hlt : ‖x - z0‖ < 1 := by simpa [Bz, Metric.mem_ball, dist_eq_norm] using hx
        nlinarith [norm_nonneg (x - z0)]
      exact hψ_ge_cs _ (sq_nonneg _) hs1
    have htrans : (∫ x in Bz, ‖x - z0‖ ^ 2) = ∫ y in Metric.ball (0 : Space d) 1, ‖y‖ ^ 2 := by
      rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
      have heq : (fun x : Space d => Bz.indicator (fun x => ‖x - z0‖ ^ 2) x) =
          fun x => (Metric.ball (0 : Space d) 1).indicator (fun y => ‖y‖ ^ 2) (x - z0) := by
        ext x
        by_cases hx : x ∈ Bz
        · have hx' : x - z0 ∈ Metric.ball (0 : Space d) 1 := by
            simpa [Bz, Metric.mem_ball, dist_eq_norm] using hx
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
        · have hx' : x - z0 ∉ Metric.ball (0 : Space d) 1 := by
            simpa [Bz, Metric.mem_ball, dist_eq_norm] using hx
          rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
      rw [heq, integral_sub_right_eq_self]
    rw [integral_const_mul, htrans, integral_norm_sq_unitBall hd] at hstep1
    exact hstep1
  have hu_mass_int : ∀ j : Fin d, Integrable (fun x => ρ x * (u j x) ^ 2) := by
    intro j
    have hcont : Continuous (fun x => (u j x) ^ 2) :=
      ((hw_cont.comp ((continuous_id.sub continuous_const).norm.pow 2)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (continuous_id.sub continuous_const))).pow 2
    refine Integrable.mono' hInt.norm (hInt.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    have hle : (u j x) ^ 2 ≤ 1 := by
      have hterm : (u j x) ^ 2 ≤ ∑ i : Fin d, (u i x) ^ 2 :=
        Finset.single_le_sum (f := fun i : Fin d => (u i x) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
      have hsum : ∑ i : Fin d, (u i x) ^ 2 = ψ (‖x - z0‖ ^ 2) := by
        dsimp only [u, ψ]
        have h1 : ∑ i : Fin d, (w (‖x - z0‖ ^ 2) * (x - z0) i) ^ 2 =
            (w (‖x - z0‖ ^ 2)) ^ 2 * ∑ i : Fin d, ((x - z0) i) ^ 2 := by
          simp_rw [mul_pow, ← Finset.mul_sum]
        rw [h1, EuclideanSpace.norm_sq_eq]
        congr 2; ext i; rw [Real.norm_eq_abs, sq_abs]
      exact hterm.trans (hsum ▸ hψ_le_one (x - z0))
    exact mul_le_of_le_one_right (norm_nonneg _) hle
  unfold mass
  rw [← integral_finsetSum _ fun j _ => hu_mass_int j]
  have heq : (fun x => ∑ j : Fin d, ρ x * (u j x) ^ 2) = fun x => ρ x * ψ (‖x - z0‖ ^ 2) := by
    ext x
    rw [← Finset.mul_sum]
    congr 1
    dsimp only [u, ψ]
    have h1 : ∑ j : Fin d, (w (‖x - z0‖ ^ 2) * (x - z0) j) ^ 2 =
        (w (‖x - z0‖ ^ 2)) ^ 2 * ∑ j : Fin d, ((x - z0) j) ^ 2 := by
      simp_rw [mul_pow, ← Finset.mul_sum]
    rw [h1, EuclideanSpace.norm_sq_eq]
    congr 2; ext j; rw [Real.norm_eq_abs, sq_abs]
  rw [heq]
  exact hBz_moment.trans hbathtub

private lemma quad_form_pos_and_bound
    {M00 M01 M11 E0 E1 LamE volR Mv gap c0 c1 : ℝ}
    (hPos : 0 < volR) (hv_mass_pos : 0 < Mv) (hLamE_pos : 0 < LamE) (hgap_pos : 0 < gap)
    (hM00_gt : volR / 2 < M00) (hM11_gt : Mv / 2 < M11)
    (hM01_lt1 : |M01| < √(volR * Mv) / 4)
    (hM01_lt2 : |M01| < √((LamE * volR / 4) * (gap / 4)) / (2 * LamE))
    (hA : LamE * volR / 4 ≤ LamE * M00 - E0)
    (hB : gap / 4 ≤ LamE * M11 - E1)
    (hc_nz : c0 ≠ 0 ∨ c1 ≠ 0) :
    0 < c0 ^ 2 * M00 + 2 * c0 * c1 * M01 + c1 ^ 2 * M11 ∧
      c0 ^ 2 * E0 + c1 ^ 2 * E1 ≤
        LamE * (c0 ^ 2 * M00 + 2 * c0 * c1 * M01 + c1 ^ 2 * M11) := by
  refine ⟨?_, ?_⟩
  · have hM01_sq : M01 ^ 2 < (volR / 4) * (Mv / 4) := by
      have hsq : |M01| ^ 2 < (√(volR * Mv) / 4) ^ 2 :=
        pow_lt_pow_left₀ hM01_lt1 (abs_nonneg _) (by norm_num)
      rw [sq_abs, div_pow, Real.sq_sqrt (mul_pos hPos hv_mass_pos).le] at hsq
      have h16 : (4 : ℝ) ^ 2 = 16 := by norm_num
      rw [h16] at hsq
      linarith
    have hdet : M01 ^ 2 < M00 * M11 := by
      have : (volR / 2) * (Mv / 2) < M00 * M11 :=
        mul_lt_mul'' hM00_gt hM11_gt (half_pos hPos).le (half_pos hv_mass_pos).le
      have hpos_prod : 0 < volR * Mv := mul_pos hPos hv_mass_pos
      nlinarith
    have hM00_pos : 0 < M00 := by linarith
    have hcs : M00 * (c0 ^ 2 * M00 + 2 * c0 * c1 * M01 + c1 ^ 2 * M11) =
        (M00 * c0 + M01 * c1) ^ 2 + (M00 * M11 - M01 ^ 2) * c1 ^ 2 := by ring
    have hpos_prod : 0 < M00 * (c0 ^ 2 * M00 + 2 * c0 * c1 * M01 + c1 ^ 2 * M11) := by
      rcases hc_nz with hc0 | hc1
      · by_cases hc1' : c1 = 0
        · rw [hc1']
          simp only [mul_zero, zero_mul, zero_pow two_ne_zero, add_zero]
          exact mul_pos hM00_pos (mul_pos (sq_pos_of_ne_zero hc0) hM00_pos)
        · have : 0 < (M00 * M11 - M01 ^ 2) * c1 ^ 2 :=
            mul_pos (sub_pos.mpr hdet) (sq_pos_of_ne_zero hc1')
          rw [hcs]; linarith [sq_nonneg (M00 * c0 + M01 * c1)]
      · have : 0 < (M00 * M11 - M01 ^ 2) * c1 ^ 2 :=
          mul_pos (sub_pos.mpr hdet) (sq_pos_of_ne_zero hc1)
        rw [hcs]; linarith [sq_nonneg (M00 * c0 + M01 * c1)]
    exact (mul_pos_iff_of_pos_left hM00_pos).mp hpos_prod
  · have hC_sq : (LamE * M01) ^ 2 ≤ (LamE * volR / 4) * (gap / 4) := by
      have h1 : LamE * |M01| < √((LamE * volR / 4) * (gap / 4)) / 2 := by
        have := (lt_div_iff₀ (by positivity : 0 < 2 * LamE)).mp hM01_lt2
        linarith
      have hsq := pow_le_pow_left₀ (by positivity) h1.le 2
      rw [mul_pow, sq_abs, div_pow, Real.sq_sqrt (by positivity)] at hsq
      nlinarith [mul_pos (show 0 < LamE * volR / 4 by positivity) (show 0 < gap / 4 by positivity)]
    set A0 := LamE * volR / 4
    set B0 := gap / 4
    have hA0_pos : 0 < A0 := by positivity
    have hquad_nn : 0 ≤ A0 * c0 ^ 2 + 2 * (LamE * M01) * c0 * c1 + B0 * c1 ^ 2 := by
      have hid : A0 * (A0 * c0 ^ 2 + 2 * (LamE * M01) * c0 * c1 + B0 * c1 ^ 2) =
          (A0 * c0 + (LamE * M01) * c1) ^ 2 + (A0 * B0 - (LamE * M01) ^ 2) * c1 ^ 2 := by ring
      have hnn : 0 ≤ A0 * (A0 * c0 ^ 2 + 2 * (LamE * M01) * c0 * c1 + B0 * c1 ^ 2) := by
        rw [hid]
        exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hC_sq) (sq_nonneg _))
      exact nonneg_of_mul_nonneg_right hnn hA0_pos
    nlinarith [sq_nonneg c0, sq_nonneg c1]

private lemma energy_linear_comb_le {d : ℕ}
    (ρ f0 f1 : Space d → ℝ) (hInt : Integrable ρ) (hRange : ∀ᵐ x ∂volume, 0 ≤ ρ x ∧ ρ x ≤ 1)
    (hf0_cd : ContDiff ℝ ∞ f0) (hf1_cd : ContDiff ℝ ∞ f1)
    (hint_f0 : Integrable (fun x => ρ x * ‖fderiv ℝ f0 x‖ ^ 2))
    (hint_f1 : Integrable (fun x => ρ x * ‖fderiv ℝ f1 x‖ ^ 2))
    {η : ℝ} (hη_pos : 0 < η) (c0 c1 : ℝ) :
    energy ρ (fun x => c0 * f0 x + c1 * f1 x) ≤
      (1 + η⁻¹) * c0 ^ 2 * energy ρ f0 + (1 + η) * c1 ^ 2 * energy ρ f1 := by
  have hpw : ∀ x, ‖fderiv ℝ (fun y => c0 * f0 y + c1 * f1 y) x‖ ^ 2 ≤
      (1 + η⁻¹) * c0 ^ 2 * ‖fderiv ℝ f0 x‖ ^ 2 +
      (1 + η) * c1 ^ 2 * ‖fderiv ℝ f1 x‖ ^ 2 := by
    intro x
    have hfdu : fderiv ℝ (fun y => c0 * f0 y + c1 * f1 y) x =
        c0 • fderiv ℝ f0 x + c1 • fderiv ℝ f1 x :=
      (((hf0_cd.differentiable (by decide) x).hasFDerivAt.const_mul c0).add
        ((hf1_cd.differentiable (by decide) x).hasFDerivAt.const_mul c1)).fderiv
    rw [hfdu]
    have htri : ‖c0 • fderiv ℝ f0 x + c1 • fderiv ℝ f1 x‖ ≤
        |c0| * ‖fderiv ℝ f0 x‖ + |c1| * ‖fderiv ℝ f1 x‖ := by
      calc ‖c0 • fderiv ℝ f0 x + c1 • fderiv ℝ f1 x‖
          ≤ ‖c0 • fderiv ℝ f0 x‖ + ‖c1 • fderiv ℝ f1 x‖ := norm_add_le _ _
        _ = |c0| * ‖fderiv ℝ f0 x‖ + |c1| * ‖fderiv ℝ f1 x‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    set a : ℝ := |c0| * ‖fderiv ℝ f0 x‖
    set b : ℝ := |c1| * ‖fderiv ℝ f1 x‖
    have hsqη : (√η) ^ 2 = η := Real.sq_sqrt hη_pos.le
    have hsqηi : ((√η)⁻¹) ^ 2 = η⁻¹ := by rw [inv_pow, hsqη]
    have hmulη : (√η)⁻¹ * √η = 1 := inv_mul_cancel₀ (Real.sqrt_pos.mpr hη_pos).ne'
    have h0 : 0 ≤ ((√η)⁻¹ * a - √η * b) ^ 2 := sq_nonneg _
    have h2ab : 2 * a * b ≤ η⁻¹ * a ^ 2 + η * b ^ 2 := by
      have hexp : ((√η)⁻¹ * a - √η * b) ^ 2 =
          ((√η)⁻¹) ^ 2 * a ^ 2 - 2 * ((√η)⁻¹ * √η) * a * b + (√η) ^ 2 * b ^ 2 := by ring
      rw [hexp, hsqη, hsqηi, hmulη] at h0
      linarith
    have ha2 : a ^ 2 = c0 ^ 2 * ‖fderiv ℝ f0 x‖ ^ 2 := by dsimp only [a]; rw [mul_pow, sq_abs]
    have hb2 : b ^ 2 = c1 ^ 2 * ‖fderiv ℝ f1 x‖ ^ 2 := by dsimp only [b]; rw [mul_pow, sq_abs]
    have hyoung : (a + b) ^ 2 ≤ (1 + η⁻¹) * a ^ 2 + (1 + η) * b ^ 2 := by
      have : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring
      linarith
    rw [ha2, hb2] at hyoung
    exact hsq.trans (by simpa only [mul_assoc] using hyoung)
  have hcu : ContDiff ℝ ∞ (fun y => c0 * f0 y + c1 * f1 y) :=
    (contDiff_const.mul hf0_cd).add (contDiff_const.mul hf1_cd)
  have hint_u : Integrable (fun x => ρ x * ‖fderiv ℝ (fun y => c0 * f0 y + c1 * f1 y) x‖ ^ 2) := by
    refine Integrable.mono'
      ((hint_f0.norm.const_mul ((1 + η⁻¹) * c0 ^ 2)).add
        (hint_f1.norm.const_mul ((1 + η) * c1 ^ 2)))
      (hInt.aestronglyMeasurable.mul
        ((hcu.continuous_fderiv (by decide)).norm.pow 2).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    have hmul := mul_le_mul_of_nonneg_left (hpw x) (norm_nonneg (ρ x))
    have h1 : ‖ρ x * ‖fderiv ℝ f0 x‖ ^ 2‖ = ‖ρ x‖ * ‖fderiv ℝ f0 x‖ ^ 2 := by
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    have h2 : ‖ρ x * ‖fderiv ℝ f1 x‖ ^ 2‖ = ‖ρ x‖ * ‖fderiv ℝ f1 x‖ ^ 2 := by
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    change ‖ρ x‖ * ‖fderiv ℝ (fun y => c0 * f0 y + c1 * f1 y) x‖ ^ 2 ≤
      (1 + η⁻¹) * c0 ^ 2 * ‖ρ x * ‖fderiv ℝ f0 x‖ ^ 2‖ +
      (1 + η) * c1 ^ 2 * ‖ρ x * ‖fderiv ℝ f1 x‖ ^ 2‖
    rw [h1, h2]
    linarith
  have hint_rhs : Integrable (fun x => (1 + η⁻¹) * c0 ^ 2 * (ρ x * ‖fderiv ℝ f0 x‖ ^ 2) +
      (1 + η) * c1 ^ 2 * (ρ x * ‖fderiv ℝ f1 x‖ ^ 2)) :=
    (hint_f0.const_mul _).add (hint_f1.const_mul _)
  unfold energy
  calc (∫ x, ρ x * ‖fderiv ℝ (fun y => c0 * f0 y + c1 * f1 y) x‖ ^ 2)
      ≤ ∫ x, ((1 + η⁻¹) * c0 ^ 2 * (ρ x * ‖fderiv ℝ f0 x‖ ^ 2) +
          (1 + η) * c1 ^ 2 * (ρ x * ‖fderiv ℝ f1 x‖ ^ 2)) := by
        refine integral_mono_ae hint_u hint_rhs ?_
        filter_upwards [hRange] with x hx
        have := mul_le_mul_of_nonneg_left (hpw x) hx.1
        linarith
    _ = (1 + η⁻¹) * c0 ^ 2 * energy ρ f0 + (1 + η) * c1 ^ 2 * energy ρ f1 := by
        rw [integral_add (hint_f0.const_mul _) (hint_f1.const_mul _),
          integral_const_mul, integral_const_mul]
        rfl

private lemma cutoff_pair_from_orth {d : ℕ}
    (ρ : Space d → ℝ) (hInt : Integrable ρ) (hRange : ∀ᵐ x ∂volume, 0 ≤ ρ x ∧ ρ x ≤ 1)
    (hPos : 0 < ∫ x, ρ x) (Λ ε : ℝ) (hΛ_pos : 0 < Λ) (hε : 0 < ε)
    (v : Space d → ℝ) (hv_cd : ContDiff ℝ ∞ v) (hv_abs : ∀ x, |v x| ≤ 1)
    (D : ℝ) (hv_grad : ∀ x, ‖fderiv ℝ v x‖ ^ 2 ≤ D)
    (hv_orth : (∫ x, ρ x * v x) = 0)
    (hv_mass_pos : 0 < mass ρ v) (hv_energy_lt : energy ρ v < (Λ + ε / 2) * mass ρ v) :
    ∃ f : Fin 2 → Space d → ℝ,
      (∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i)) ∧
      ∀ c : Fin 2 → ℝ, c ≠ 0 →
        let u := fun x => ∑ i, c i * f i x
        0 < mass ρ u ∧ energy ρ u ≤ (Λ + ε) * mass ρ u := by
  obtain ⟨b, C, hb_cd, hb_cs, hb_rng, hb_one, hC_nn, hC_bd⟩ := exists_unit_bump d
  set volR := ∫ x, ρ x
  set Mv := mass ρ v
  set Ev := energy ρ v
  have hv_en_nn : 0 ≤ Ev := by
    unfold Ev energy
    refine integral_nonneg_of_ae ?_
    filter_upwards [hRange] with x hx
    exact mul_nonneg hx.1 (sq_nonneg _)
  have hv_en_int : Integrable (fun x => ρ x * ‖fderiv ℝ v x‖ ^ 2) := by
    refine Integrable.mono' (hInt.norm.const_mul D)
      (hInt.aestronglyMeasurable.mul
        ((hv_cd.continuous_fderiv (by decide)).norm.pow 2).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hv_grad x) (norm_nonneg _)
  set gap : ℝ := (Λ + 3 * ε / 4) * Mv - Ev
  have hgap_pos : 0 < gap := by dsimp only [gap]; nlinarith [hv_energy_lt, hv_mass_pos, hε]
  set η : ℝ := min 1 (gap / (6 * (Ev + 1)))
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hgap_pos (by linarith))
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hη_bound : (1 + η) ^ 2 * Ev ≤ (Λ + 3 * ε / 4) * Mv - gap / 2 := by
    have hη_le : η ≤ gap / (6 * (Ev + 1)) := min_le_right _ _
    have h2a : η * (2 + η) ≤ 3 * η := by
      have : 2 + η ≤ 3 := by linarith
      simpa [mul_comm] using mul_le_mul_of_nonneg_left this hη_pos.le
    have h2 : η * (2 + η) * Ev ≤ 3 * η * (Ev + 1) :=
      (mul_le_mul_of_nonneg_right h2a hv_en_nn).trans (by linarith)
    have h3 : 3 * η * (Ev + 1) ≤ gap / 2 := by
      have hmul : η * (6 * (Ev + 1)) ≤ gap := (le_div_iff₀ (by linarith)).mp hη_le
      linarith
    have h4 : (1 + η) ^ 2 * Ev - Ev = η * (2 + η) * Ev := by ring
    dsimp only [gap] at *
    linarith
  have hM00_lim : Tendsto (fun n : ℕ => ∫ x, ρ x * (b (((n : ℝ) + 1)⁻¹ • x)) ^ 2)
      atTop (𝓝 volR) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖ρ x‖) ?_ hInt.norm ?_ ?_
    · intro n
      exact hInt.aestronglyMeasurable.mul
        ((hb_cd.continuous.comp (continuous_const_smul _)).pow 2).aestronglyMeasurable
    · intro n
      filter_upwards with x
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
      have hsq : (b (((n : ℝ) + 1)⁻¹ • x)) ^ 2 ≤ 1 :=
        pow_le_one₀ (hb_rng _).1 (hb_rng _).2
      exact mul_le_of_le_one_right (norm_nonneg _) hsq
    · filter_upwards with x
      obtain ⟨N0, hN0⟩ := exists_nat_gt ‖x‖
      have hev : ∀ᶠ n : ℕ in atTop, ρ x * (b (((n : ℝ) + 1)⁻¹ • x)) ^ 2 = ρ x := by
        filter_upwards [eventually_ge_atTop N0] with n hn
        have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hle1 : ‖((n : ℝ) + 1)⁻¹ • x‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnpos.le), inv_mul_le_iff₀ hnpos]
          have : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        rw [hb_one _ hle1, one_pow, mul_one]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  have hM01_lim : Tendsto (fun n : ℕ => ∫ x, ρ x * (b (((n : ℝ) + 1)⁻¹ • x)) ^ 2 * v x)
      atTop (𝓝 0) := by
    rw [← hv_orth]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖ρ x‖) ?_ hInt.norm ?_ ?_
    · intro n
      exact (hInt.aestronglyMeasurable.mul
        ((hb_cd.continuous.comp (continuous_const_smul _)).pow 2).aestronglyMeasurable).mul
        hv_cd.continuous.aestronglyMeasurable
    · intro n
      filter_upwards with x
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
      have h2 := hv_abs x
      have hsq : (b (((n : ℝ) + 1)⁻¹ • x)) ^ 2 ≤ 1 :=
        pow_le_one₀ (hb_rng _).1 (hb_rng _).2
      calc ‖ρ x‖ * (b (((n : ℝ) + 1)⁻¹ • x)) ^ 2 * |v x|
          ≤ ‖ρ x‖ * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hsq (norm_nonneg _)) h2
            (abs_nonneg _) (by positivity)
        _ = ‖ρ x‖ := by ring
    · filter_upwards with x
      obtain ⟨N0, hN0⟩ := exists_nat_gt ‖x‖
      have hev : ∀ᶠ n : ℕ in atTop, ρ x * (b (((n : ℝ) + 1)⁻¹ • x)) ^ 2 * v x = ρ x * v x := by
        filter_upwards [eventually_ge_atTop N0] with n hn
        have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hle1 : ‖((n : ℝ) + 1)⁻¹ • x‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnpos.le), inv_mul_le_iff₀ hnpos]
          have : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        rw [hb_one _ hle1, one_pow, mul_one]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  have hM11_lim : Tendsto (fun n : ℕ => ∫ x, ρ x * (b (((n : ℝ) + 1)⁻¹ • x) * v x) ^ 2)
      atTop (𝓝 Mv) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖ρ x‖) ?_ hInt.norm ?_ ?_
    · intro n
      exact hInt.aestronglyMeasurable.mul
        (((hb_cd.continuous.comp (continuous_const_smul _)).mul hv_cd.continuous).pow 2).aestronglyMeasurable
    · intro n
      filter_upwards with x
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
      have h1sq : (b (((n : ℝ) + 1)⁻¹ • x)) ^ 2 ≤ 1 := pow_le_one₀ (hb_rng _).1 (hb_rng _).2
      have h2sq : (v x) ^ 2 ≤ 1 := by
        rw [← sq_abs (v x)]; exact pow_le_one₀ (abs_nonneg _) (hv_abs x)
      have hsq : (b (((n : ℝ) + 1)⁻¹ • x) * v x) ^ 2 ≤ 1 := by
        rw [mul_pow]; exact mul_le_one₀ h1sq (sq_nonneg _) h2sq
      exact mul_le_of_le_one_right (norm_nonneg _) hsq
    · filter_upwards with x
      obtain ⟨N0, hN0⟩ := exists_nat_gt ‖x‖
      have hev : ∀ᶠ n : ℕ in atTop,
          ρ x * (b (((n : ℝ) + 1)⁻¹ • x) * v x) ^ 2 = ρ x * (v x) ^ 2 := by
        filter_upwards [eventually_ge_atTop N0] with n hn
        have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hle1 : ‖((n : ℝ) + 1)⁻¹ • x‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnpos.le), inv_mul_le_iff₀ hnpos]
          have : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        rw [hb_one _ hle1, one_mul]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  set LamE : ℝ := Λ + ε
  have hLamE_pos : 0 < LamE := by linarith
  set δM : ℝ := min (√(volR * Mv) / 4) (√((LamE * volR / 4) * (gap / 4)) / (2 * LamE))
  have hδM_pos : 0 < δM := lt_min (by positivity) (by positivity)
  have h1_ev := hM00_lim.eventually (Ioi_mem_nhds (half_lt_self hPos))
  have h2_ev := hM11_lim.eventually (Ioi_mem_nhds (half_lt_self hv_mass_pos))
  have h3_ev : ∀ᶠ n : ℕ in atTop, (Λ + 3 * ε / 4) * Mv < LamE *
      ∫ x, ρ x * (b (((n : ℝ) + 1)⁻¹ • x) * v x) ^ 2 := by
    have hlt : (Λ + 3 * ε / 4) * Mv < LamE * Mv :=
      mul_lt_mul_of_pos_right (by dsimp only [LamE]; linarith) hv_mass_pos
    exact (hM11_lim.const_mul LamE).eventually (Ioi_mem_nhds hlt)
  have h4_ev : ∀ᶠ n : ℕ in atTop, |∫ x, ρ x * (b (((n : ℝ) + 1)⁻¹ • x)) ^ 2 * v x| < δM := by
    filter_upwards [hM01_lim.eventually (Metric.ball_mem_nhds 0 hδM_pos)] with n hn
    simpa [Metric.mem_ball, Real.dist_eq] using hn
  have h5_ev : ∀ᶠ n : ℕ in atTop,
      (1 + η⁻¹) * (C / ((n : ℝ) + 1)) ^ 2 * volR < LamE * volR / 4 ∧
      (1 + η) * (1 + η⁻¹) * (C / ((n : ℝ) + 1)) ^ 2 * volR < gap / 4 := by
    have hCL0 : Tendsto (fun n : ℕ => (C / ((n : ℝ) + 1)) ^ 2 * volR) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ => C / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (hinv.pow 2).mul_const volR
    have ha0 : Tendsto (fun n : ℕ => (1 + η⁻¹) * ((C / ((n : ℝ) + 1)) ^ 2 * volR)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hCL0.const_mul (1 + η⁻¹)
    have hb0 : Tendsto (fun n : ℕ => ((1 + η) * (1 + η⁻¹)) * ((C / ((n : ℝ) + 1)) ^ 2 * volR))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hCL0.const_mul ((1 + η) * (1 + η⁻¹))
    have ha := ha0.eventually (Iio_mem_nhds (by positivity : 0 < LamE * volR / 4))
    have hb := hb0.eventually (Iio_mem_nhds (by positivity : 0 < gap / 4))
    filter_upwards [ha, hb] with n hna hnb
    exact ⟨by simpa [mul_assoc] using hna, by simpa [mul_assoc] using hnb⟩
  obtain ⟨N, hN1, hN2, hN3, hN4, hN5a, hN5b⟩ :=
    (h1_ev.and (h2_ev.and (h3_ev.and (h4_ev.and h5_ev)))).exists
  set L : ℝ := (N : ℝ) + 1
  have hL_pos : 0 < L := by positivity
  set χ : Space d → ℝ := fun x => b (L⁻¹ • x)
  have hχ_cd : ContDiff ℝ ∞ χ := hb_cd.comp (contDiff_const_smul L⁻¹)
  have hχ_cs : HasCompactSupport χ :=
    hb_cs.comp_homeomorph (Homeomorph.smulOfNeZero L⁻¹ (inv_ne_zero hL_pos.ne'))
  have hχ_rng : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x => hb_rng (L⁻¹ • x)
  have hfd_χ : ∀ x, ‖fderiv ℝ χ x‖ ≤ C / L := by
    intro x
    have h1 : HasFDerivAt b (fderiv ℝ b (L⁻¹ • x)) (L⁻¹ • x) :=
      (hb_cd.differentiable (by decide) _).hasFDerivAt
    have h2 : HasFDerivAt (fun z : Space d => L⁻¹ • z)
        (L⁻¹ • ContinuousLinearMap.id ℝ (Space d)) x :=
      (L⁻¹ • ContinuousLinearMap.id ℝ (Space d)).hasFDerivAt
    have hcomp := h1.comp x h2
    have heq : (b ∘ fun z : Space d => L⁻¹ • z) = χ := rfl
    rw [heq] at hcomp
    rw [hcomp.fderiv]
    have hclm : (fderiv ℝ b (L⁻¹ • x)).comp (L⁻¹ • ContinuousLinearMap.id ℝ (Space d)) =
        L⁻¹ • fderiv ℝ b (L⁻¹ • x) := by ext w; simp
    rw [hclm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL_pos.le), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hC_bd _) hL_pos.le
  set f0 : Space d → ℝ := χ
  set f1 : Space d → ℝ := fun x => χ x * v x
  have hf1_cd : ContDiff ℝ ∞ f1 := hχ_cd.mul hv_cd
  have hf1_cs : HasCompactSupport f1 := hχ_cs.mul_right
  have hpw_f1 : ∀ x, ‖fderiv ℝ f1 x‖ ^ 2 ≤
      (1 + η) * ‖fderiv ℝ v x‖ ^ 2 + (1 + η⁻¹) * (C / L) ^ 2 := by
    intro x
    have hfd1 : fderiv ℝ f1 x = χ x • fderiv ℝ v x + v x • fderiv ℝ χ x := by
      have h := ((hχ_cd.differentiable (by decide) x).hasFDerivAt.mul
        (hv_cd.differentiable (by decide) x).hasFDerivAt).fderiv
      have hfeq : (χ * v) = f1 := rfl
      rw [hfeq] at h
      rw [h, add_comm]
    rw [hfd1]
    have htri : ‖χ x • fderiv ℝ v x + v x • fderiv ℝ χ x‖ ≤ ‖fderiv ℝ v x‖ + C / L := by
      calc ‖χ x • fderiv ℝ v x + v x • fderiv ℝ χ x‖
          ≤ ‖χ x • fderiv ℝ v x‖ + ‖v x • fderiv ℝ χ x‖ := norm_add_le _ _
        _ = |χ x| * ‖fderiv ℝ v x‖ + |v x| * ‖fderiv ℝ χ x‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ 1 * ‖fderiv ℝ v x‖ + 1 * (C / L) := by
            have hχa : |χ x| ≤ 1 := by rw [abs_of_nonneg (hχ_rng x).1]; exact (hχ_rng x).2
            exact add_le_add (mul_le_mul_of_nonneg_right hχa (norm_nonneg _))
              (mul_le_mul (hv_abs x) (hfd_χ x) (norm_nonneg _) zero_le_one)
        _ = ‖fderiv ℝ v x‖ + C / L := by ring
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    set a := ‖fderiv ℝ v x‖
    set b' := C / L
    have hsqη : (√η) ^ 2 = η := Real.sq_sqrt hη_pos.le
    have hsqηi : ((√η)⁻¹) ^ 2 = η⁻¹ := by rw [inv_pow, hsqη]
    have hmulη : √η * (√η)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr hη_pos).ne'
    have h0 : 0 ≤ (√η * a - (√η)⁻¹ * b') ^ 2 := sq_nonneg _
    have hexp : (√η * a - (√η)⁻¹ * b') ^ 2 =
        (√η) ^ 2 * a ^ 2 - 2 * (√η * (√η)⁻¹) * a * b' + ((√η)⁻¹) ^ 2 * b' ^ 2 := by ring
    rw [hexp, hsqη, hsqηi, hmulη] at h0
    have hy : (a + b') ^ 2 ≤ (1 + η) * a ^ 2 + (1 + η⁻¹) * b' ^ 2 := by
      have : (a + b') ^ 2 = a ^ 2 + 2 * a * b' + b' ^ 2 := by ring
      linarith
    exact hsq.trans hy
  have hint_f0 : Integrable (fun x => ρ x * ‖fderiv ℝ f0 x‖ ^ 2) := by
    refine Integrable.mono' (hInt.norm.const_mul ((C / L) ^ 2))
      (hInt.aestronglyMeasurable.mul
        ((hχ_cd.continuous_fderiv (by decide)).norm.pow 2).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hfd_χ x) 2) (norm_nonneg _)
  have hint_f1 : Integrable (fun x => ρ x * ‖fderiv ℝ f1 x‖ ^ 2) := by
    refine Integrable.mono' (hInt.norm.const_mul ((1 + η) * D + (1 + η⁻¹) * (C / L) ^ 2))
      (hInt.aestronglyMeasurable.mul
        ((hf1_cd.continuous_fderiv (by decide)).norm.pow 2).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), mul_comm]
    have hle : ‖fderiv ℝ f1 x‖ ^ 2 ≤ (1 + η) * D + (1 + η⁻¹) * (C / L) ^ 2 := by
      have h1 : (1 + η) * ‖fderiv ℝ v x‖ ^ 2 ≤ (1 + η) * D :=
        mul_le_mul_of_nonneg_left (hv_grad x) (by linarith)
      linarith [hpw_f1 x]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  have hE00_le : energy ρ f0 ≤ (C / L) ^ 2 * volR := by
    unfold energy
    calc (∫ x, ρ x * ‖fderiv ℝ f0 x‖ ^ 2)
        ≤ ∫ x, ρ x * (C / L) ^ 2 := by
          refine integral_mono_ae hint_f0 (hInt.mul_const _) ?_
          filter_upwards [hRange] with x hx
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hfd_χ x) 2) hx.1
      _ = (C / L) ^ 2 * volR := by rw [integral_mul_const, mul_comm]
  have hE11_le : energy ρ f1 ≤ (1 + η) * Ev + (1 + η⁻¹) * (C / L) ^ 2 * volR := by
    unfold energy
    calc (∫ x, ρ x * ‖fderiv ℝ f1 x‖ ^ 2)
        ≤ ∫ x, ((1 + η) * (ρ x * ‖fderiv ℝ v x‖ ^ 2) +
            (1 + η⁻¹) * (C / L) ^ 2 * ρ x) := by
          refine integral_mono_ae hint_f1 ((hv_en_int.const_mul _).add (hInt.const_mul _)) ?_
          filter_upwards [hRange] with x hx
          have := mul_le_mul_of_nonneg_left (hpw_f1 x) hx.1
          linarith
      _ = (1 + η) * Ev + (1 + η⁻¹) * (C / L) ^ 2 * volR := by
          rw [integral_add (hv_en_int.const_mul _) (hInt.const_mul _),
            integral_const_mul, integral_const_mul]
          rfl
  refine ⟨![f0, f1], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨hχ_cd, hχ_cs⟩
    · exact ⟨hf1_cd, hf1_cs⟩
  · intro c hc
    set c0 := c 0
    set c1 := c 1
    have hc_nz : c0 ≠ 0 ∨ c1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hc; ext i; fin_cases i
      · exact h.1
      · exact h.2
    have hu_eq : (fun x => ∑ i : Fin 2, c i * ![f0, f1] i x) = fun x => c0 * f0 x + c1 * f1 x := by
      ext x; simp [Fin.sum_univ_two, c0, c1]
    change 0 < mass ρ (fun x => ∑ i : Fin 2, c i * ![f0, f1] i x) ∧
      energy ρ (fun x => ∑ i : Fin 2, c i * ![f0, f1] i x) ≤
        LamE * mass ρ (fun x => ∑ i : Fin 2, c i * ![f0, f1] i x)
    rw [hu_eq]
    set M00 := ∫ x, ρ x * (f0 x) ^ 2
    set M01 := ∫ x, ρ x * (f0 x) ^ 2 * v x
    set M11 := ∫ x, ρ x * (f1 x) ^ 2
    have hM00_int : Integrable (fun x => ρ x * (f0 x) ^ 2) := by
      refine Integrable.mono' hInt.norm
        (hInt.aestronglyMeasurable.mul (hχ_cd.continuous.pow 2).aestronglyMeasurable) ?_
      filter_upwards with x
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (hχ_rng x).1 (hχ_rng x).2)
    have hM01_int : Integrable (fun x => ρ x * (f0 x) ^ 2 * v x) := by
      refine Integrable.mono' hInt.norm
        ((hInt.aestronglyMeasurable.mul (hχ_cd.continuous.pow 2).aestronglyMeasurable).mul
          hv_cd.continuous.aestronglyMeasurable) ?_
      filter_upwards with x
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
      have hsq : (f0 x) ^ 2 ≤ 1 := pow_le_one₀ (hχ_rng x).1 (hχ_rng x).2
      calc ‖ρ x‖ * (f0 x) ^ 2 * |v x|
          ≤ ‖ρ x‖ * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hsq (norm_nonneg _)) (hv_abs x)
            (abs_nonneg _) (by positivity)
        _ = ‖ρ x‖ := by ring
    have hM11_int : Integrable (fun x => ρ x * (f1 x) ^ 2) := by
      refine Integrable.mono' hInt.norm
        (hInt.aestronglyMeasurable.mul (hf1_cd.continuous.pow 2).aestronglyMeasurable) ?_
      filter_upwards with x
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
      have h1sq : (χ x) ^ 2 ≤ 1 := pow_le_one₀ (hχ_rng x).1 (hχ_rng x).2
      have h2sq : (v x) ^ 2 ≤ 1 := by
        rw [← sq_abs (v x)]; exact pow_le_one₀ (abs_nonneg _) (hv_abs x)
      have hsq : (f1 x) ^ 2 ≤ 1 := by
        dsimp only [f1]; rw [mul_pow]; exact mul_le_one₀ h1sq (sq_nonneg _) h2sq
      exact mul_le_of_le_one_right (norm_nonneg _) hsq
    have hmass_quad : mass ρ (fun x => c0 * f0 x + c1 * f1 x) =
        c0 ^ 2 * M00 + 2 * c0 * c1 * M01 + c1 ^ 2 * M11 := by
      unfold mass
      have hfn : (fun x => ρ x * (c0 * f0 x + c1 * f1 x) ^ 2) =
          fun x => (c0 ^ 2 * (ρ x * (f0 x) ^ 2) + (2 * c0 * c1) * (ρ x * (f0 x) ^ 2 * v x)) +
            c1 ^ 2 * (ρ x * (f1 x) ^ 2) := by
        ext x; dsimp only [f0, f1]; ring
      have h12 : Integrable (fun x => c0 ^ 2 * (ρ x * (f0 x) ^ 2) +
          (2 * c0 * c1) * (ρ x * (f0 x) ^ 2 * v x)) :=
        (hM00_int.const_mul _).add (hM01_int.const_mul _)
      rw [hfn, integral_add h12 (hM11_int.const_mul _),
        integral_add (hM00_int.const_mul _) (hM01_int.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul]
    have henergy_quad : energy ρ (fun x => c0 * f0 x + c1 * f1 x) ≤
        c0 ^ 2 * ((1 + η⁻¹) * (C / L) ^ 2 * volR) +
        c1 ^ 2 * ((1 + η) * ((1 + η) * Ev + (1 + η⁻¹) * (C / L) ^ 2 * volR)) := by
      have hbase := energy_linear_comb_le ρ f0 f1 hInt hRange hχ_cd hf1_cd hint_f0 hint_f1
        hη_pos c0 c1
      have h1 : (1 + η⁻¹) * c0 ^ 2 * energy ρ f0 ≤
          c0 ^ 2 * ((1 + η⁻¹) * (C / L) ^ 2 * volR) := by
        have := mul_le_mul_of_nonneg_left hE00_le (show 0 ≤ (1 + η⁻¹) * c0 ^ 2 by positivity)
        linarith
      have h2 : (1 + η) * c1 ^ 2 * energy ρ f1 ≤
          c1 ^ 2 * ((1 + η) * ((1 + η) * Ev + (1 + η⁻¹) * (C / L) ^ 2 * volR)) := by
        have := mul_le_mul_of_nonneg_left hE11_le (show 0 ≤ (1 + η) * c1 ^ 2 by positivity)
        linarith
      linarith
    have hM00_gt : volR / 2 < M00 := hN1
    have hM11_gt : Mv / 2 < M11 := hN2
    have hM01_lt1 : |M01| < √(volR * Mv) / 4 := lt_of_lt_of_le hN4 (min_le_left _ _)
    have hM01_lt2 : |M01| < √((LamE * volR / 4) * (gap / 4)) / (2 * LamE) :=
      lt_of_lt_of_le hN4 (min_le_right _ _)
    have hA : LamE * volR / 4 ≤ LamE * M00 - (1 + η⁻¹) * (C / L) ^ 2 * volR := by
      have h1 : LamE * (volR / 2) < LamE * M00 := mul_lt_mul_of_pos_left hM00_gt hLamE_pos
      linarith
    have hB : gap / 4 ≤ LamE * M11 -
        (1 + η) * ((1 + η) * Ev + (1 + η⁻¹) * (C / L) ^ 2 * volR) := by
      have hexp : (1 + η) * ((1 + η) * Ev + (1 + η⁻¹) * (C / L) ^ 2 * volR) =
          (1 + η) ^ 2 * Ev + (1 + η) * (1 + η⁻¹) * (C / L) ^ 2 * volR := by ring
      rw [hexp]
      linarith
    have ⟨hq1, hq2⟩ := quad_form_pos_and_bound hPos hv_mass_pos hLamE_pos hgap_pos
      hM00_gt hM11_gt hM01_lt1 hM01_lt2 hA hB hc_nz
    rw [hmass_quad]
    exact ⟨hq1, henergy_quad.trans hq2⟩

private lemma case_k_one_unitBall {d : ℕ} (hd : 2 ≤ d)
    (ρ : Space d → ℝ)
    (hInt : Integrable ρ) (hRange : ∀ᵐ x ∂volume, 0 ≤ ρ x ∧ ρ x ≤ 1)
    (hmass : (∫ x, ρ x) = (volume (Metric.ball (0 : Space d) 1)).toReal)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ f : Fin 2 → Space d → ℝ,
      (∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i)) ∧
      ∀ c : Fin 2 → ℝ, c ≠ 0 →
        let u := fun x => ∑ i, c i * f i x
        0 < mass ρ u ∧ energy ρ u ≤ (polyaBound ρ 1 + ε) * mass ρ u := by
  have hd1 : 1 ≤ d := by omega
  set volB := (volume (Metric.ball (0 : Space d) 1)).toReal
  have hvolB_pos : 0 < volB := volume_unitBall_toReal_pos hd1
  have hPos : 0 < ∫ x, ρ x := hmass.symm ▸ hvolB_pos
  have hpolya_ge : (d : ℝ) + 2 ≤ polyaBound ρ 1 :=
    dim_add_two_le_polyaBound_unitBall hd hmass
  have hpolya_pos : 0 < polyaBound ρ 1 := by linarith
  have hlim_p : Tendsto (fun p : ℕ => (2 : ℝ) ^ (1 / (2 * ((p : ℝ) + 1)))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun p : ℕ => 1 / (2 * ((p : ℝ) + 1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop zero_lt_two)
    have hcomp := (Real.continuousAt_const_rpow (show (2 : ℝ) ≠ 0 by norm_num)).tendsto.comp h0
    simpa only [Function.comp_def, Real.rpow_zero] using hcomp
  have htarget_lt : (1 : ℝ) < ((d : ℝ) + 2 + ε / 2) / ((d : ℝ) + 2) := by
    rw [one_lt_div (by positivity)]; linarith
  obtain ⟨p0, hp0⟩ := eventually_atTop.mp (hlim_p.eventually (Iio_mem_nhds htarget_lt))
  set p : ℕ := p0 + 1
  have hp_ge1 : 1 ≤ p := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have h2p_bound : (2 : ℝ) ^ (1 / (2 * (p : ℝ))) * ((d : ℝ) + 2) < polyaBound ρ 1 + ε / 2 := by
    have h1 : (2 : ℝ) ^ (1 / (2 * (p : ℝ))) < ((d : ℝ) + 2 + ε / 2) / ((d : ℝ) + 2) := by
      simpa [p, Nat.cast_add, Nat.cast_one] using hp0 p0 le_rfl
    have h2 : (2 : ℝ) ^ (1 / (2 * (p : ℝ))) * ((d : ℝ) + 2) < (d : ℝ) + 2 + ε / 2 :=
      (lt_div_iff₀ (by positivity)).mp h1
    linarith
  obtain ⟨z0, hz0_orth⟩ := potential_orth_center p hp_ge1 ρ hInt hRange hPos
  let u : Fin d → Space d → ℝ :=
    fun j x => (1 + (‖x - z0‖ ^ 2) ^ (2 * p)) ^ (-(1 / (4 * (p : ℝ)))) * (x - z0) j
  have hbase_pos : ∀ s : ℝ, 0 < 1 + s ^ (2 * p) := fun s => by
    have : 0 ≤ s ^ (2 * p) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg s) p
    linarith
  have hu_cd : ∀ j, ContDiff ℝ ∞ (u j) := by
    intro j
    have hshift : ContDiff ℝ ∞ (fun x : Space d => x - z0) := contDiff_id.sub contDiff_const
    have hw_cd : ContDiff ℝ ∞ (fun s : ℝ => (1 + s ^ (2 * p)) ^ (-(1 / (4 * (p : ℝ))))) :=
      (contDiff_const.add (contDiff_id.pow (2 * p))).rpow_const_of_ne fun s => (hbase_pos s).ne'
    exact (hw_cd.comp (hshift.norm_sq ℝ)).mul ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hshift)
  have hu_abs : ∀ j x, |u j x| ≤ 1 := by
    intro j x
    dsimp only [u]
    have hw_pos : 0 < (1 + (‖x - z0‖ ^ 2) ^ (2 * p)) ^ (-(1 / (4 * (p : ℝ)))) :=
      Real.rpow_pos_of_pos (hbase_pos _) _
    rw [abs_mul, abs_of_pos hw_pos]
    have hc : |(x - z0) j| ≤ ‖x - z0‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - z0) j
    have hsq : ((1 + (‖x - z0‖ ^ 2) ^ (2 * p)) ^ (-(1 / (4 * (p : ℝ)))) * ‖x - z0‖) ^ 2 ≤ 1 := by
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (hbase_pos _).le]
      have hexp : (-(1 / (4 * (p : ℝ)))) * ((2 : ℕ) : ℝ) = -(1 / (2 * (p : ℝ))) := by
        push_cast; field_simp; ring
      rw [hexp]
      by_cases hy : ‖x - z0‖ = 0
      · simp [hy]
      · have hy2 : 0 < ‖x - z0‖ ^ 2 := sq_pos_of_ne_zero hy
        have hle : (1 + (‖x - z0‖ ^ 2) ^ (2 * p)) ^ (-(1 / (2 * (p : ℝ)))) ≤
            ((‖x - z0‖ ^ 2) ^ (2 * p)) ^ (-(1 / (2 * (p : ℝ)))) :=
          Real.rpow_le_rpow_of_nonpos (pow_pos hy2 _) (by linarith) (neg_nonpos.mpr (by positivity))
        have hps : ((‖x - z0‖ ^ 2) ^ (2 * p)) ^ (-(1 / (2 * (p : ℝ)))) = (‖x - z0‖ ^ 2)⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hy2.le]
          have hm : ((2 * p : ℕ) : ℝ) * (-(1 / (2 * (p : ℝ)))) = -1 := by push_cast; field_simp
          rw [hm, Real.rpow_neg_one]
        rw [hps] at hle
        calc (1 + (‖x - z0‖ ^ 2) ^ (2 * p)) ^ (-(1 / (2 * (p : ℝ)))) * ‖x - z0‖ ^ 2
            ≤ (‖x - z0‖ ^ 2)⁻¹ * ‖x - z0‖ ^ 2 := mul_le_mul_of_nonneg_right hle hy2.le
          _ = 1 := inv_mul_cancel₀ hy2.ne'
    have hprod : (1 + (‖x - z0‖ ^ 2) ^ (2 * p)) ^ (-(1 / (4 * (p : ℝ)))) * ‖x - z0‖ ≤ 1 := by
      nlinarith [norm_nonneg (x - z0)]
    exact (mul_le_mul_of_nonneg_left hc hw_pos.le).trans hprod
  have hu_grad_j : ∀ j x, ‖fderiv ℝ (u j) x‖ ^ 2 ≤ (d : ℝ) := fun j x =>
    (Finset.single_le_sum (f := fun i : Fin d => ‖fderiv ℝ (u i) x‖ ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j)).trans
      (radial_fields_grad_sum_le p hp_ge1 z0 x)
  have hu_energy_int : ∀ j, Integrable (fun x => ρ x * ‖fderiv ℝ (u j) x‖ ^ 2) := by
    intro j
    refine Integrable.mono' (hInt.norm.const_mul (d : ℝ))
      (hInt.aestronglyMeasurable.mul
        (((hu_cd j).continuous_fderiv (by decide)).norm.pow 2).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hu_grad_j j x) (norm_nonneg _)
  have hsum_energy_le : (∑ j : Fin d, energy ρ (u j)) ≤ (d : ℝ) * volB := by
    unfold energy
    rw [← integral_finsetSum _ fun j _ => hu_energy_int j]
    calc (∫ x, ∑ j : Fin d, ρ x * ‖fderiv ℝ (u j) x‖ ^ 2)
        ≤ ∫ x, ρ x * (d : ℝ) := by
          refine integral_mono_ae (integrable_finsetSum _ fun j _ => hu_energy_int j)
            (hInt.mul_const _) ?_
          filter_upwards [hRange] with x hx
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (radial_fields_grad_sum_le p hp_ge1 z0 x) hx.1
      _ = (d : ℝ) * volB := by rw [integral_mul_const, hmass, mul_comm]
  have hsum_mass_ge := radial_fields_mass_sum_ge hd1 p hp_ge1 ρ hInt hRange hmass z0
  set Λ := polyaBound ρ 1 + ε / 2
  have hΛ_pos : 0 < Λ := by dsimp only [Λ]; linarith
  set c2p : ℝ := (2 : ℝ) ^ (-(1 / (2 * (p : ℝ))))
  have hc2p_pos : 0 < c2p := Real.rpow_pos_of_pos zero_lt_two _
  have hsum_strict : ∑ j : Fin d, energy ρ (u j) < Λ * ∑ j : Fin d, mass ρ (u j) := by
    have hinv : c2p⁻¹ = (2 : ℝ) ^ (1 / (2 * (p : ℝ))) := by
      dsimp only [c2p]
      rw [Real.rpow_neg zero_le_two, inv_inv]
    have h1 : (d : ℝ) * volB < Λ * (c2p * (((d : ℝ) / ((d : ℝ) + 2)) * volB)) := by
      have hprod : (d : ℝ) * volB =
          ((2 : ℝ) ^ (1 / (2 * (p : ℝ))) * ((d : ℝ) + 2)) *
            (c2p * (((d : ℝ) / ((d : ℝ) + 2)) * volB)) := by
        rw [← hinv]
        have hc0 : c2p ≠ 0 := hc2p_pos.ne'
        have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
        field_simp
      rw [hprod]
      exact mul_lt_mul_of_pos_right h2p_bound (by positivity)
    exact hsum_energy_le.trans_lt (h1.trans_le (mul_le_mul_of_nonneg_left hsum_mass_ge hΛ_pos.le))
  have hex_j : ∃ j0 : Fin d, energy ρ (u j0) < Λ * mass ρ (u j0) := by
    by_contra hno
    push Not at hno
    have hge : Λ * ∑ j : Fin d, mass ρ (u j) ≤ ∑ j : Fin d, energy ρ (u j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => hno j
    linarith
  obtain ⟨j0, hj0⟩ := hex_j
  have hj0_en_nn : 0 ≤ energy ρ (u j0) := by
    unfold energy
    refine integral_nonneg_of_ae ?_
    filter_upwards [hRange] with x hx
    exact mul_nonneg hx.1 (sq_nonneg _)
  have hj0_mass_pos : 0 < mass ρ (u j0) :=
    (mul_pos_iff_of_pos_left hΛ_pos).mp (hj0_en_nn.trans_lt hj0)
  exact cutoff_pair_from_orth ρ hInt hRange hPos (polyaBound ρ 1) ε hpolya_pos hε
    (u j0) (hu_cd j0) (hu_abs j0) (d : ℝ) (hu_grad_j j0)
    (hz0_orth j0) hj0_mass_pos hj0

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2204_11472.main := by
  intro h1 h2 d hd ρ hInt hRange hPos k ε hε
  match k with
  | 0 => exact case_k_zero ρ hInt hRange hPos ε hε
  | 1 =>
    exact scale_reduction (by omega) hInt hRange hPos
      (volume_unitBall_toReal_pos (by omega)) hε
      fun σ hσInt hσRng hσMass δ hδ => case_k_one_unitBall hd σ hσInt hσRng hσMass δ hδ
  | 2 =>
    exact scale_reduction (by omega) hInt hRange hPos zero_lt_one hε
      fun σ hσInt hσRng hσMass δ hδ => h1 d hd σ hσInt hσRng hσMass δ hδ
  | k + 3 =>
    exact scale_reduction (by omega) hInt hRange hPos zero_lt_one hε
      fun σ hσInt hσRng hσMass δ hδ => h2 d hd σ hσInt hσRng hσMass (k + 3) (by omega) δ hδ

end OMA.R_arxiv_2204_11472_R1
