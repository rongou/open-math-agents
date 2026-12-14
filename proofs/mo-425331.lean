import OMAStatements.S_mo_425331
import Mathlib

namespace OMA.S_mo_425331.Proof

private lemma diag_spread_bound {H L θ ε₁ : ℝ} (hH : 0 < H) (hL : 0 < L) (hθ : 0 < θ)
    (hε₁ : 0 < ε₁) {x y : ℝ} (hx0 : 0 ≤ x)
    (hHbound : y ≤ H * x) (hLbound : y ≤ x + L * x ^ (1 - θ)) :
    y - x ≤ ε₁ * x + max H (L * max 1 ((L / ε₁) ^ (1 / θ))) := by
  set M : ℝ := max 1 ((L / ε₁) ^ (1 / θ))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM2 : (L / ε₁) ^ (1 / θ) ≤ M := le_max_right _ _
  have hC1 : H ≤ max H (L * M) := le_max_left _ _
  have hC2 : L * M ≤ max H (L * M) := le_max_right _ _
  by_cases hx1 : x ≤ 1
  · have : y - x ≤ H := by nlinarith
    linarith [mul_nonneg hε₁.le hx0]
  · push Not at hx1
    have hxpos : 0 < x := by linarith
    by_cases hxM : x ≤ M
    · have hrpow : x ^ (1 - θ) ≤ x := by
        calc x ^ (1 - θ) ≤ x ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
          _ = x := Real.rpow_one x
      have : L * x ^ (1 - θ) ≤ L * M := by
        nlinarith
      linarith [mul_nonneg hε₁.le hx0]
    · push Not at hxM
      have hbase_pos : 0 < L / ε₁ := div_pos hL hε₁
      have hpow_lt : L / ε₁ < x ^ θ := by
        have h1 : (L / ε₁) ^ (1 / θ) < x := lt_of_le_of_lt hM2 hxM
        have h2 : ((L / ε₁) ^ (1 / θ)) ^ θ < x ^ θ :=
          Real.rpow_lt_rpow (Real.rpow_nonneg hbase_pos.le _) h1 hθ
        rwa [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hθ.ne', Real.rpow_one] at h2
      have hL_lt : L < ε₁ * x ^ θ := by
        have h := (div_lt_iff₀ hε₁).mp hpow_lt
        linarith
      have hpow_nonneg : 0 < x ^ (1 - θ) := Real.rpow_pos_of_pos hxpos _
      have hmul : L * x ^ (1 - θ) < ε₁ * x := by
        calc L * x ^ (1 - θ) < (ε₁ * x ^ θ) * x ^ (1 - θ) :=
              mul_lt_mul_of_pos_right hL_lt hpow_nonneg
          _ = ε₁ * (x ^ θ * x ^ (1 - θ)) := by ring
          _ = ε₁ * x ^ (θ + (1 - θ)) := by rw [← Real.rpow_add hxpos]
          _ = ε₁ * x := by simp
      have hLM_pos : 0 ≤ max H (L * M) := le_trans hH.le hC1
      linarith

private lemma offdiag_bound {K η ε₂ R b : ℝ} (hK : 0 < K) (hη : 0 < η) (hε₂ : 0 < ε₂)
    (hR : 0 ≤ R) (hb_pow : b ^ (2 + η) ≤ K * R ^ 2) :
    b ≤ ε₂ * R + (K / ε₂ ^ 2) ^ (1 / η) := by
  set M : ℝ := (K / ε₂ ^ 2) ^ (1 / η)
  have hM0 : 0 ≤ M := Real.rpow_nonneg (div_nonneg hK.le (sq_nonneg _)) _
  by_cases h1 : b ≤ ε₂ * R
  · linarith
  · by_cases h2 : b ≤ M
    · linarith [mul_nonneg hε₂.le hR]
    · exfalso
      push Not at h1 h2
      have hbpos : 0 < b := lt_of_le_of_lt (mul_nonneg hε₂.le hR) h1
      have hsq : ε₂ ^ 2 * R ^ 2 < b ^ 2 := by
        have : (ε₂ * R) ^ 2 < b ^ 2 := by nlinarith [mul_nonneg hε₂.le hR]
        linarith [show (ε₂ * R) ^ 2 = ε₂ ^ 2 * R ^ 2 by ring]
      have hbase_pos : 0 < K / ε₂ ^ 2 := div_pos hK (sq_pos_of_pos hε₂)
      have hpow_lt : K / ε₂ ^ 2 < b ^ η := by
        have hlt := Real.rpow_lt_rpow hM0 h2 hη
        rwa [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hη.ne', Real.rpow_one] at hlt
      have hprod : K * R ^ 2 < b ^ (2 + η) := by
        have h2eq : (b : ℝ) ^ (2 + η) = b ^ 2 * b ^ η := by
          rw [Real.rpow_add hbpos, Real.rpow_two]
        rw [h2eq]
        have h3 : (ε₂ ^ 2 * R ^ 2) * (K / ε₂ ^ 2) ≤ b ^ 2 * (K / ε₂ ^ 2) :=
          mul_le_mul_of_nonneg_right hsq.le hbase_pos.le
        have h4 : b ^ 2 * (K / ε₂ ^ 2) < b ^ 2 * b ^ η :=
          mul_lt_mul_of_pos_left hpow_lt (sq_pos_of_pos hbpos)
        have h5 : (ε₂ ^ 2 * R ^ 2) * (K / ε₂ ^ 2) = K * R ^ 2 := by
          field_simp [hε₂.ne']
        linarith
      linarith

private lemma frobNorm_sq_eq (a b c : Fin 3 → ℝ) :
    ∑ i : Fin 3 ⊕ Fin 3, ∑ j : Fin 3 ⊕ Fin 3, (tracelessRm a b c i j) ^ 2 =
      (∑ i : Fin 3, (a i - scalarCurv a c / 6) ^ 2) +
      (∑ i : Fin 3, (c i - scalarCurv a c / 6) ^ 2) +
      2 * (∑ i : Fin 3, (b i) ^ 2) := by
  have h1 : ∀ (f : Fin 3 → ℝ),
      ∑ i : Fin 3, ∑ j : Fin 3, (Matrix.diagonal f i j) ^ 2 = ∑ i : Fin 3, (f i) ^ 2 := by
    intro f
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [Matrix.diagonal]
    · intro j _ hji; simp [Matrix.diagonal, Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have htl : tracelessRm a b c =
      Matrix.fromBlocks
        (Matrix.diagonal (fun i => a i - scalarCurv a c / 6))
        (Matrix.diagonal b)
        (Matrix.diagonal b)
        (Matrix.diagonal (fun i => c i - scalarCurv a c / 6)) := by
    ext (i | i) (j | j) <;>
      simp [tracelessRm, curvOp, Matrix.diagonal, Matrix.one_apply] <;>
      split_ifs <;> ring
  rw [htl, Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Finset.sum_add_distrib, h1]
  ring

end OMA.S_mo_425331.Proof

theorem OMA.solution : type_of% @OMA.S_mo_425331.main := by
  intro G H δ J η K θ L hG hH hδ hJ hη hK hθ hL ε hε
  set ε₁ : ℝ := ε / 4
  set ε₂ : ℝ := ε / 6
  have hε₁ : 0 < ε₁ := by positivity
  have hε₂ : 0 < ε₂ := by positivity
  set C₁ : ℝ := max H (L * max 1 ((L / ε₁) ^ (1 / θ)))
  set C₂ : ℝ := (K / ε₂ ^ 2) ^ (1 / η)
  refine ⟨4 * C₁ + 3 * C₂, fun a b c hX => ?_⟩
  rcases hX with ⟨ha0, ha01, ha12, hc0, hc01, hc12, hb01, hb12, _hpos, htr,
    _hGineq, haH, hcH, _hJineq, hKineq, haL, hcL⟩
  set R : ℝ := OMA.S_mo_425331.scalarCurv a c
  have hsumA : ∑ i : Fin 3, a i = a 0 + a 1 + a 2 := by
    simp [Fin.sum_univ_three]
  have hsumC : ∑ i : Fin 3, c i = c 0 + c 1 + c 2 := by
    simp [Fin.sum_univ_three]
  have hR_eqA : R = 2 * (a 0 + a 1 + a 2) := by
    change (∑ i : Fin 3, a i) + (∑ i : Fin 3, c i) = _
    rw [← htr, hsumA]; ring
  have hR_eqC : R = 2 * (c 0 + c 1 + c 2) := by
    change (∑ i : Fin 3, a i) + (∑ i : Fin 3, c i) = _
    rw [htr, hsumC]; ring
  have hR0 : 0 ≤ R := by linarith
  have ha0_le : a 0 ≤ R / 6 := by linarith
  have ha2_ge : R / 6 ≤ a 2 := by linarith
  have hc0_le : c 0 ≤ R / 6 := by linarith
  have hc2_ge : R / 6 ≤ c 2 := by linarith
  have hda : a 2 - a 0 ≤ ε₁ * a 0 + C₁ :=
    OMA.S_mo_425331.Proof.diag_spread_bound hH hL hθ hε₁ ha0 haH haL
  have hdc : c 2 - c 0 ≤ ε₁ * c 0 + C₁ :=
    OMA.S_mo_425331.Proof.diag_spread_bound hH hL hθ hε₁ hc0 hcH hcL
  have hb1_nonneg : 0 ≤ b 1 := le_trans (abs_nonneg (b 0)) hb01
  have hb2_nonneg : 0 ≤ b 2 := le_trans hb1_nonneg hb12
  have hb2_pow : (b 2) ^ (2 + η) ≤ K * R ^ 2 := by
    have h1 : (b 2) ^ (2 + η) ≤ (b 1 + b 2) ^ (2 + η) :=
      Real.rpow_le_rpow hb2_nonneg (by linarith only [hb1_nonneg]) (by linarith only [hη])
    have h2 : K * a 0 * c 0 ≤ K * R ^ 2 := by
      have ha0R : a 0 ≤ R := by linarith only [ha0_le, hR0]
      have hc0R : c 0 ≤ R := by linarith only [hc0_le, hR0]
      have hac : a 0 * c 0 ≤ R ^ 2 := by nlinarith only [ha0, hc0, ha0R, hc0R]
      nlinarith only [hK, hac]
    linarith only [h1, hKineq, h2]
  have hdb : b 2 ≤ ε₂ * R + C₂ :=
    OMA.S_mo_425331.Proof.offdiag_bound hK hη hε₂ hR0 hb2_pow
  have ha_sq : ∑ i : Fin 3, (a i - R / 6) ^ 2 ≤ 3 * (a 2 - a 0) ^ 2 := by
    rw [Fin.sum_univ_three]
    have h0 : (a 0 - R / 6) ^ 2 ≤ (a 2 - a 0) ^ 2 := by nlinarith only [ha0_le, ha2_ge]
    have h1 : (a 1 - R / 6) ^ 2 ≤ (a 2 - a 0) ^ 2 := by nlinarith only [ha01, ha12, ha0_le, ha2_ge]
    have h2 : (a 2 - R / 6) ^ 2 ≤ (a 2 - a 0) ^ 2 := by nlinarith only [ha0_le, ha2_ge]
    linarith only [h0, h1, h2]
  have hc_sq : ∑ i : Fin 3, (c i - R / 6) ^ 2 ≤ 3 * (c 2 - c 0) ^ 2 := by
    rw [Fin.sum_univ_three]
    have h0 : (c 0 - R / 6) ^ 2 ≤ (c 2 - c 0) ^ 2 := by nlinarith only [hc0_le, hc2_ge]
    have h1 : (c 1 - R / 6) ^ 2 ≤ (c 2 - c 0) ^ 2 := by nlinarith only [hc01, hc12, hc0_le, hc2_ge]
    have h2 : (c 2 - R / 6) ^ 2 ≤ (c 2 - c 0) ^ 2 := by nlinarith only [hc0_le, hc2_ge]
    linarith only [h0, h1, h2]
  have hb_sq : ∑ i : Fin 3, (b i) ^ 2 ≤ 3 * (b 2) ^ 2 := by
    rw [Fin.sum_univ_three]
    have h0 : (b 0) ^ 2 ≤ (b 2) ^ 2 := by
      have habs : |b 0| ≤ b 2 := le_trans hb01 hb12
      have habs0 : 0 ≤ |b 0| := abs_nonneg (b 0)
      nlinarith only [habs, habs0, sq_abs (b 0)]
    have h1 : (b 1) ^ 2 ≤ (b 2) ^ 2 := by nlinarith only [hb1_nonneg, hb12]
    linarith only [h0, h1]
  have hnorm_le : OMA.S_mo_425331.frobNorm (OMA.S_mo_425331.tracelessRm a b c) ≤
      2 * (a 2 - a 0) + 2 * (c 2 - c 0) + 3 * b 2 := by
    unfold OMA.S_mo_425331.frobNorm
    rw [OMA.S_mo_425331.Proof.frobNorm_sq_eq]
    have hda0 : 0 ≤ a 2 - a 0 := by linarith only [ha01, ha12]
    have hdc0 : 0 ≤ c 2 - c 0 := by linarith only [hc01, hc12]
    have hrhs_nonneg : 0 ≤ 2 * (a 2 - a 0) + 2 * (c 2 - c 0) + 3 * b 2 := by
      linarith only [hda0, hdc0, hb2_nonneg]
    refine Real.sqrt_le_iff.mpr ⟨hrhs_nonneg, ?_⟩
    nlinarith only [ha_sq, hc_sq, hb_sq, hda0, hdc0, hb2_nonneg]
  have hlin : 2 * (a 2 - a 0) + 2 * (c 2 - c 0) + 3 * b 2 ≤ ε * R + (4 * C₁ + 3 * C₂) := by
    have h1 : ε₁ * a 0 ≤ ε₁ * (R / 6) := mul_le_mul_of_nonneg_left ha0_le hε₁.le
    have h2 : ε₁ * c 0 ≤ ε₁ * (R / 6) := mul_le_mul_of_nonneg_left hc0_le hε₁.le
    have hεR : 0 ≤ ε * R := mul_nonneg hε.le hR0
    have h1' : ε₁ * a 0 ≤ ε * R / 24 := by
      have : ε₁ * (R / 6) = ε * R / 24 := by dsimp only [ε₁]; ring
      linarith only [h1, this]
    have h2' : ε₁ * c 0 ≤ ε * R / 24 := by
      have : ε₁ * (R / 6) = ε * R / 24 := by dsimp only [ε₁]; ring
      linarith only [h2, this]
    have h3' : 3 * (ε₂ * R) = ε * R / 2 := by dsimp only [ε₂]; ring
    linarith only [hda, hdc, hdb, h1', h2', h3', hεR]
  exact le_trans hnorm_le hlin
