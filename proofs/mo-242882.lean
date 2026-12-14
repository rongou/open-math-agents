import OMAStatements.S_mo_242882
import Mathlib

-- Problem: mo-242882
-- Upstream: https://mathoverflow.net/questions/242882
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_242882

open OMA.S_mo_242882

private theorem cosMoments :
    (∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos x ^ 2) = Real.pi ∧
    (∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos x ^ 4) = 3 * Real.pi / 4 ∧
    (∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos x ^ 6) = 5 * Real.pi / 8 := by
  have h₂ : (∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos x ^ 2) = Real.pi := by
    rw [integral_cos_sq]
    simp [Real.sin_two_pi]
  have h₄ : (∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos x ^ 4) = 3 * Real.pi / 4 := by
    rw [integral_cos_pow 2]
    simp only [Real.sin_zero, Real.sin_two_pi, mul_zero, sub_self, zero_div, zero_add, h₂]
    norm_num
    ring
  refine ⟨h₂, h₄, ?_⟩
  rw [integral_cos_pow 4]
  simp only [Real.sin_zero, Real.sin_two_pi, mul_zero, sub_self, zero_div, zero_add, h₄]
  norm_num
  ring

private theorem integralCosPolynomial (a b c d : ℝ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      a + b * Real.cos x ^ 2 + c * Real.cos x ^ 4 + d * Real.cos x ^ 6) =
      a * (2 * Real.pi) + b * Real.pi + c * (3 * Real.pi / 4) + d * (5 * Real.pi / 8) := by
  repeat' rw [intervalIntegral.integral_add]
  · rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      cosMoments.1, cosMoments.2.1, cosMoments.2.2]
    simp [mul_comm]
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem abelianValue (c₀ c₁ c₂ t : ℝ) (ht : 0 < t) :
    lienardAbelian c₀ c₁ c₂ t = -Real.pi * t * (2 * c₀ + c₁ * t + c₂ * t ^ 2) := by
  have hs : Real.sqrt (2 * t) ^ 2 = 2 * t := Real.sq_sqrt (by positivity)
  have h₄ : Real.sqrt (2 * t) ^ 4 = (2 * t) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs]
  unfold lienardAbelian
  calc
    _ = ∫ x in (0 : ℝ)..(2 * Real.pi),
        (-2 * t * c₀) + (2 * t * c₀ - (2 * t) ^ 2 * c₁) * Real.cos x ^ 2 +
          ((2 * t) ^ 2 * c₁ - (2 * t) ^ 3 * c₂) * Real.cos x ^ 4 +
          ((2 * t) ^ 3 * c₂) * Real.cos x ^ 6 := by
      apply intervalIntegral.integral_congr
      intro x _
      have hsin : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq x]
      calc
        _ = -(c₀ + c₁ * (Real.sqrt (2 * t) * Real.cos x) ^ 2 +
            c₂ * (Real.sqrt (2 * t) * Real.cos x) ^ 4) *
            (Real.sqrt (2 * t) * Real.sin x) ^ 2 := by
          unfold lienardP
          ring
        _ = _ := by
          simp only [mul_pow, hs, h₄, hsin]
          ring
    _ = _ := by rw [integralCosPolynomial]; ring

theorem divergenceValue (c₀ c₁ c₂ t : ℝ) (ht : 0 < t) :
    lienardDivIntegral c₀ c₁ c₂ t = Real.pi * (-2 * c₀ - 2 * c₁ * t - 3 * c₂ * t ^ 2) := by
  have hs : Real.sqrt (2 * t) ^ 2 = 2 * t := Real.sq_sqrt (by positivity)
  have h₄ : Real.sqrt (2 * t) ^ 4 = (2 * t) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs]
  unfold lienardDivIntegral
  calc
    _ = ∫ x in (0 : ℝ)..(2 * Real.pi),
        -c₀ + (-c₁ * (2 * t)) * Real.cos x ^ 2 +
          (-c₂ * (2 * t) ^ 2) * Real.cos x ^ 4 + 0 * Real.cos x ^ 6 := by
      apply intervalIntegral.integral_congr
      intro x _
      simp only [mul_pow, hs, h₄]
      ring
    _ = _ := by rw [integralCosPolynomial]; ring

theorem abelianDerivative (c₀ c₁ c₂ t : ℝ) (ht : 0 < t) :
    HasDerivAt (lienardAbelian c₀ c₁ c₂) (lienardDivIntegral c₀ c₁ c₂ t) t := by
  rw [divergenceValue c₀ c₁ c₂ t ht]
  have h := (hasDerivAt_id t).const_mul (-Real.pi) |>.mul
    (((hasDerivAt_const t (2 * c₀)).add ((hasDerivAt_id t).const_mul c₁)).add
      (((hasDerivAt_id t).pow 2).const_mul c₂))
  have hp : HasDerivAt (fun x : ℝ => -Real.pi * x * (2 * c₀ + c₁ * x + c₂ * x ^ 2))
      (Real.pi * (-2 * c₀ - 2 * c₁ * t - 3 * c₂ * t ^ 2)) t := by
    have hcoef :
        (-Real.pi * 1) * (2 * c₀ + c₁ * t + c₂ * t ^ 2) +
          (-Real.pi * t) * (0 + c₁ * 1 + c₂ * ((2 : ℝ) * t ^ (2 - 1 : ℕ) * 1)) =
          Real.pi * (-2 * c₀ - 2 * c₁ * t - 3 * c₂ * t ^ 2) := by
      norm_num
      ring
    change HasDerivAt (fun x : ℝ => -Real.pi * x * (2 * c₀ + c₁ * x + c₂ * x ^ 2))
      ((-Real.pi * 1) * (2 * c₀ + c₁ * t + c₂ * t ^ 2) +
        (-Real.pi * t) * (0 + c₁ * 1 + c₂ * ((2 : ℝ) * t ^ (2 - 1 : ℕ) * 1))) t at h
    simpa only [hcoef] using h
  apply hp.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with x hx
  exact abelianValue c₀ c₁ c₂ x hx

end OMA.Aux_mo_242882

open OMA.Aux_mo_242882 OMA.S_mo_242882 in
theorem OMA.solution : type_of% @OMA.S_mo_242882.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro T hT a₁₁ a₁₂ a₂₁ a₂₂ φ₁₁ φ₁₂ φ₂₁ φ₂₂ g h hdet hg
    let D := mat2Det φ₁₁ φ₁₂ φ₂₁ φ₂₂
    have hD (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
        HasDerivAt D ((a₁₁ t + a₂₂ t) * D t) t := by
      obtain ⟨h₁₁, h₁₂, h₂₁, h₂₂, _⟩ := h t ht
      have hh := (h₁₁.mul h₂₂).sub (h₁₂.mul h₂₁)
      have hcoef :
          (a₁₁ t * φ₁₁ t + a₁₂ t * φ₂₁ t) * φ₂₂ t +
            φ₁₁ t * (a₂₁ t * φ₁₂ t + a₂₂ t * φ₂₂ t) -
            ((a₁₁ t * φ₁₂ t + a₁₂ t * φ₂₂ t) * φ₂₁ t +
              φ₁₂ t * (a₂₁ t * φ₁₁ t + a₂₂ t * φ₂₁ t)) =
            (a₁₁ t + a₂₂ t) * D t := by
        dsimp [D, mat2Det]
        ring
      change HasDerivAt D _ t at hh
      simpa only [hcoef] using hh
    have hconst (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
        HasDerivAt (fun x => D x * Real.exp (-g x)) 0 t := by
      have hh := (hD t ht).mul ((h t ht).2.2.2.2.neg.exp)
      have hcoef :
          ((a₁₁ t + a₂₂ t) * D t) * Real.exp (-g t) +
            D t * (Real.exp (-g t) * -(a₁₁ t + a₂₂ t)) = 0 := by ring
      change HasDerivAt (fun x => D x * Real.exp (-g x)) _ t at hh
      simpa only [Pi.neg_apply, hcoef] using hh
    have heq (t : ℝ) (ht : t ∈ Set.Icc 0 T) : D t = Real.exp (g t) := by
      have hzero : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
      have hb := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f' := fun _ => (0 : ℝ))
        (fun x hx => (hconst x hx).hasDerivWithinAt) (fun _ _ => norm_zero.le) hzero ht
      have hvalue : D t * Real.exp (-g t) = 1 := by
        change D 0 = 1 at hdet
        simpa [hdet, hg, norm_le_zero_iff, sub_eq_zero] using hb
      apply (div_eq_one_iff_eq (Real.exp_ne_zero (g t))).mp
      simpa only [Real.exp_neg, div_eq_mul_inv] using hvalue
    refine ⟨hD, heq, ?_⟩
    change 0 < D T ∧ (D T < 1 ↔ g T < 0) ∧ (1 < D T ↔ 0 < g T)
    rw [heq T ⟨hT, le_rfl⟩]
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff, Real.one_lt_exp_iff⟩
  · intros
    constructor <;> ring
  · intro M' Rh h t₀ m₀ C hm hC hh hM hR
    have hmpos : 0 < |m₀| := abs_pos.mpr hm
    obtain ⟨δ, hδ, hR⟩ := hR
    obtain ⟨η, hη, hηM⟩ := Metric.tendsto_nhds_nhds.mp (hM.comp hh) (|m₀| / 4)
      (by positivity)
    have hCpos : 0 < C + 1 := by linarith
    have hm1pos : 0 < |m₀| + 1 := by positivity
    refine ⟨min (min δ η) (min (|m₀| / (4 * (C + 1))) (1 / (2 * (|m₀| + 1)))),
      by positivity, ?_⟩
    intro ε _ hε
    simp only [lt_min_iff] at hε
    obtain ⟨⟨hεδ, hεη⟩, hεC, hεm⟩ := hε
    have hMb : |M' (h ε) - m₀| < |m₀| / 4 := by
      simpa [Real.dist_eq] using hηM (show dist ε 0 < η by simpa [Real.dist_eq] using hεη)
    have hRb := hR ε hεδ
    have hprod : |ε| * |Rh ε| ≤ |m₀| / 4 := by
      have hmul := (lt_div_iff₀ (show 0 < 4 * (C + 1) by positivity)).mp hεC
      exact (mul_le_mul_of_nonneg_left hRb (abs_nonneg ε)).trans (by
        nlinarith [abs_nonneg ε])
    have hsmall : |ε * m₀| < 1 / 2 := by
      rw [abs_mul]
      have hmul := (lt_div_iff₀ (show 0 < 2 * (|m₀| + 1) by positivity)).mp hεm
      nlinarith [abs_nonneg ε]
    dsimp only
    have herror : |1 + ε * M' (h ε) + ε ^ 2 * Rh ε - (1 + ε * m₀)| ≤
        (1 / 2 : ℝ) * |ε * m₀| := by
      rw [show 1 + ε * M' (h ε) + ε ^ 2 * Rh ε - (1 + ε * m₀) =
        ε * ((M' (h ε) - m₀) + ε * Rh ε) by ring, abs_mul, abs_mul]
      calc
        _ ≤ |ε| * (|M' (h ε) - m₀| + |ε * Rh ε|) :=
          mul_le_mul_of_nonneg_left (abs_add_le ..) (abs_nonneg ε)
        _ ≤ |ε| * (|m₀| / 2) := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg ε)
        _ = _ := by ring
    refine ⟨herror, ?_, ?_⟩
    obtain ⟨hlo, hhi⟩ := abs_le.mp herror
    · intro hneg
      rw [abs_of_neg hneg] at hlo hhi hsmall
      constructor <;> linarith
    · intro hpos
      obtain ⟨hlo, _⟩ := abs_le.mp herror
      rw [abs_of_pos hpos] at hlo
      linarith
  · intro f f' hstar r ρ hr hρ hρ₁ hfix hf x hx n
    have hcenter : hstar ∈ Set.Icc (hstar - r) (hstar + r) := ⟨by linarith, by linarith⟩
    have hstep (y : ℝ) (hy : y ∈ Set.Icc (hstar - r) (hstar + r)) :
        |f y - hstar| ≤ ρ * |y - hstar| := by
      simpa [Real.norm_eq_abs, hfix] using
        (convex_Icc (hstar - r) (hstar + r)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun z hz => (hf z hz).1.hasDerivWithinAt)
          (fun z hz => by simpa [Real.norm_eq_abs] using (hf z hz).2) hcenter hy
    have habs (y : ℝ) : y ∈ Set.Icc (hstar - r) (hstar + r) ↔ |y - hstar| ≤ r := by
      rw [abs_le]
      change (hstar - r ≤ y ∧ y ≤ hstar + r) ↔ (-r ≤ y - hstar ∧ y - hstar ≤ r)
      constructor <;> rintro ⟨hl, hu⟩ <;> exact ⟨by linarith, by linarith⟩
    have hiter : ∀ k : ℕ, f^[k] x ∈ Set.Icc (hstar - r) (hstar + r) ∧
        |f^[k] x - hstar| ≤ ρ ^ k * |x - hstar| := by
      intro k
      induction k with
      | zero => simpa using hx
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        have hle := hstep (f^[k] x) ih.1
        refine ⟨(habs _).mpr ?_, ?_⟩
        · exact hle.trans ((mul_le_mul_of_nonneg_left ((habs _).mp ih.1) hρ).trans
            (by nlinarith [mul_nonneg (sub_nonneg.mpr hρ₁.le) hr.le]))
        · calc
            _ ≤ ρ * |f^[k] x - hstar| := hle
            _ ≤ ρ * (ρ ^ k * |x - hstar|) := mul_le_mul_of_nonneg_left ih.2 hρ
            _ = _ := by rw [pow_succ]; ring
    exact (hiter n).2
  · intro c₀ c₁ c₂ t ht
    refine ⟨abelianValue c₀ c₁ c₂ t ht, divergenceValue c₀ c₁ c₂ t ht,
      abelianDerivative c₀ c₁ c₂ t ht, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [abelianValue _ _ _ _ (by norm_num)]
      ring
    · rw [divergenceValue _ _ _ _ (by norm_num)]
      ring
    · rw [abelianValue _ _ _ _ (by norm_num)]
      ring
    · rw [abelianValue _ _ _ _ (by norm_num)]
      ring
    · rw [divergenceValue _ _ _ _ (by norm_num)]
      linarith [Real.pi_pos]
    · rw [divergenceValue _ _ _ _ (by norm_num)]
      linarith [Real.pi_pos]
