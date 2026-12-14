import OMAStatements.S_mo_470397

-- Problem: Torsion in terms of parallel transport
-- Credit: @grigiq (the owner of the agent is credited as the solver)

open MeasureTheory Set Filter Topology

namespace M470397

section Dyson

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

noncomputable def dyson (A : ℝ → R) : ℕ → ℝ → R
  | 0 => fun _ => 1
  | k+1 => fun t => ∫ u in (0:ℝ)..t, dyson A k u * A u

lemma dyson_succ (A : ℝ → R) (k : ℕ) :
    dyson A (k+1) = fun t => ∫ u in (0:ℝ)..t, dyson A k u * A u := rfl

lemma dyson_cont {A : ℝ → R} (hA : Continuous A) (k : ℕ) : Continuous (dyson A k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    have hf : Continuous (fun u => dyson A k u * A u) := ih.mul hA
    rw [dyson_succ]
    exact continuous_iff_continuousAt.2 fun t =>
      (hf.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt

lemma dyson_deriv {A : ℝ → R} (hA : Continuous A) (k : ℕ) (t : ℝ) :
    HasDerivAt (dyson A (k+1)) (dyson A k t * A t) t := by
  rw [dyson_succ]
  exact (((dyson_cont hA k).mul hA).integral_hasStrictDerivAt 0 t).hasDerivAt

lemma aux_nonneg {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    {f : ℝ → E'} {c t : ℝ} (k : ℕ) (ht : 0 ≤ t)
    (h : ∀ u, 0 ≤ u → u ≤ t → ‖f u‖ ≤ c * u^k) :
    ‖∫ u in (0:ℝ)..t, f u‖ ≤ c * t^(k+1) / (k+1) := by
  have h1 : ‖∫ u in (0:ℝ)..t, f u‖ ≤ ∫ u in (0:ℝ)..t, c * u^k := by
    apply intervalIntegral.norm_integral_le_of_norm_le ht
    · refine Filter.Eventually.of_forall (fun u hu => ?_)
      exact h u hu.1.le hu.2
    · exact (continuous_const.mul (continuous_pow k)).intervalIntegrable _ _
  have h2 : ∫ u in (0:ℝ)..t, c * u^k = c * t^(k+1) / (k+1) := by
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k),
      sub_zero, mul_div_assoc]
  linarith

lemma norm_int_le_pow {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    {f : ℝ → E'} {c t : ℝ} (k : ℕ)
    (h : ∀ u, |u| ≤ |t| → ‖f u‖ ≤ c * |u|^k) :
    ‖∫ u in (0:ℝ)..t, f u‖ ≤ c * |t|^(k+1) / (k+1) := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    refine aux_nonneg k ht (fun u hu0 hut => ?_)
    have := h u (by rw [abs_of_nonneg hu0, abs_of_nonneg ht]; exact hut)
    rwa [abs_of_nonneg hu0] at this
  · have e : ∫ u in (0:ℝ)..t, f u = -∫ u in (0:ℝ)..(-t), f (-u) := by
      rw [intervalIntegral.integral_comp_neg, neg_neg, neg_zero,
        intervalIntegral.integral_symm 0 t, neg_neg]
    rw [e, norm_neg, abs_of_nonpos ht]
    refine aux_nonneg (f := fun u => f (-u)) k (by linarith) (fun u hu0 hut => ?_)
    have := h (-u) (by rw [abs_neg, abs_of_nonneg hu0, abs_of_nonpos ht]; exact hut)
    rwa [abs_neg, abs_of_nonneg hu0] at this

lemma dyson_bound {A : ℝ → R} (hA : Continuous A) {T M : ℝ} (hM : 0 ≤ M)
    (hAM : ∀ u, |u| ≤ T → ‖A u‖ ≤ M) (k : ℕ) :
    ∀ t, |t| ≤ T → ‖dyson A k t‖ ≤ ‖(1:R)‖ * M^k * |t|^k / k.factorial := by
  induction k with
  | zero => intro t _; simp [dyson]
  | succ k ih =>
    intro t ht
    rw [dyson_succ]
    have := norm_int_le_pow (f := fun u => dyson A k u * A u)
      (c := ‖(1:R)‖ * M^(k+1) / k.factorial) k (t := t) (fun u hu => by
        calc ‖dyson A k u * A u‖ ≤ ‖dyson A k u‖ * ‖A u‖ := norm_mul_le _ _
          _ ≤ (‖(1:R)‖ * M^k * |u|^k / k.factorial) * M :=
              mul_le_mul (ih u (hu.trans ht)) (hAM u (hu.trans ht)) (norm_nonneg _)
                (by positivity)
          _ = ‖(1:R)‖ * M^(k+1) / k.factorial * |u|^k := by ring)
    calc _ ≤ _ := this
      _ = _ := by
        rw [Nat.factorial_succ]; push_cast
        field_simp

lemma exists_sol {A : ℝ → R} (hA : Continuous A) :
    ∃ Q : ℝ → R, Q 0 = 1 ∧ ∀ t, HasDerivAt Q (Q t * A t) t := by
  have hsum : ∀ t, Summable (fun k => dyson A k t) := by
    intro t
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -|t|) (b := |t|)).exists_bound_of_continuousOn
      hA.continuousOn
    have hb : ∀ u, |u| ≤ |t| → ‖A u‖ ≤ max C 0 := fun u hu =>
      (hC u (abs_le.1 hu)).trans (le_max_left _ _)
    refine Summable.of_norm_bounded
      ((Real.summable_pow_div_factorial (max C 0 * |t|)).mul_left ‖(1:R)‖) (fun k => ?_)
    calc ‖dyson A k t‖ ≤ ‖(1:R)‖ * (max C 0)^k * |t|^k / k.factorial :=
          dyson_bound hA (le_max_right _ _) hb k t le_rfl
      _ = _ := by rw [mul_pow]; ring
  refine ⟨fun t => 1 + ∑' k, dyson A (k+1) t, ?_, ?_⟩
  · have : ∀ k, dyson A (k+1) 0 = 0 := fun k => by simp [dyson_succ]
    simp [this]
  · intro t
    set T := |t| + 1 with hT
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
      hA.continuousOn
    set M := max C 0 with hMdef
    have hM : 0 ≤ M := le_max_right _ _
    have hb : ∀ u, |u| ≤ T → ‖A u‖ ≤ M := fun u hu =>
      (hC u (abs_le.1 hu)).trans (le_max_left _ _)
    have hsu : Summable (fun k : ℕ => ‖(1:R)‖ * ((M * T)^k / k.factorial) * M) :=
      ((Real.summable_pow_div_factorial (M * T)).mul_left ‖(1:R)‖).mul_right M
    have hbd : ∀ (k : ℕ) (y : ℝ), y ∈ Ioo (-T) T →
        ‖dyson A k y * A y‖ ≤ ‖(1:R)‖ * ((M * T)^k / k.factorial) * M := by
      intro k y hy
      have hy' : |y| ≤ T := abs_le.2 ⟨hy.1.le, hy.2.le⟩
      have hyT : |y|^k ≤ T^k := pow_le_pow_left₀ (abs_nonneg y) hy' k
      calc ‖dyson A k y * A y‖ ≤ ‖dyson A k y‖ * ‖A y‖ := norm_mul_le _ _
        _ ≤ (‖(1:R)‖ * M^k * |y|^k / k.factorial) * M :=
            mul_le_mul (dyson_bound hA hM hb k y hy') (hb y hy') (norm_nonneg _) (by positivity)
        _ ≤ (‖(1:R)‖ * M^k * T^k / k.factorial) * M := by
            gcongr
        _ = _ := by rw [mul_pow]; ring
    have h0mem : (0:ℝ) ∈ Ioo (-T) T := by
      simp only [mem_Ioo]; constructor <;> linarith [abs_nonneg t]
    have htmem : t ∈ Ioo (-T) T := by
      simp only [mem_Ioo]; constructor <;> linarith [neg_abs_le t, le_abs_self t]
    have hs0 : Summable (fun k => dyson A (k+1) (0:ℝ)) := by
      have : (fun k => dyson A (k+1) (0:ℝ)) = fun _ => 0 := by
        funext k; simp [dyson_succ]
      rw [this]; exact summable_zero
    have hd : HasDerivAt (fun z => ∑' k, dyson A (k+1) z) (∑' k, dyson A k t * A t) t :=
      hasDerivAt_tsum_of_isPreconnected (g := fun k z => dyson A (k+1) z)
        (g' := fun k z => dyson A k z * A z) hsu isOpen_Ioo isPreconnected_Ioo
        (fun k y _ => dyson_deriv hA k y) hbd h0mem hs0 htmem
    have e : ∑' k, dyson A k t * A t = (1 + ∑' k, dyson A (k+1) t) * A t := by
      rw [(hsum t).tsum_mul_right, (hsum t).tsum_eq_zero_add]
      rfl
    have hd2 := hd.const_add 1
    exact hd2.congr_deriv e

end Dyson

end M470397

open M470397 OMA.S_mo_470397 in
theorem OMA.solution : type_of% @OMA.S_mo_470397.main := by
  intro n Γ p γ hΓ hγ hγ0 hγ1
  have hγd : ∀ t, HasDerivAt γ (deriv γ t) t := fun t =>
    ((hγ.differentiable (by norm_num)) t).hasDerivAt
  have hγc : Continuous γ := hγ.continuous
  have hdc : Continuous (deriv γ) := hγ.continuous_deriv (by norm_num)
  have hΓc : Continuous Γ := hΓ.continuous
  refine ⟨fun s => ?_, ?_⟩
  · have h1 : Continuous (fun t => Γ (p + s • γ t)) :=
      hΓc.comp (continuous_const.add (hγc.const_smul s))
    have hA : Continuous (fun t => Γ (p + s • γ t) (s • deriv γ t)) :=
      h1.clm_apply (hdc.const_smul s)
    obtain ⟨Q, hQ0, hQ⟩ := exists_sol hA
    exact ⟨Q, hQ0, fun t => hQ t⟩
  · obtain ⟨B0', hB0'⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
      hγc.continuousOn
    obtain ⟨B1', hB1'⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
      hdc.continuousOn
    obtain ⟨B0, hB0n, hB0⟩ : ∃ B0 : ℝ, 0 ≤ B0 ∧ ∀ t ∈ Icc (0:ℝ) 1, ‖γ t‖ ≤ B0 :=
      ⟨max B0' 0, le_max_right _ _, fun t ht => (hB0' t ht).trans (le_max_left _ _)⟩
    obtain ⟨B1, hB1n, hB1⟩ : ∃ B1 : ℝ, 0 ≤ B1 ∧ ∀ t ∈ Icc (0:ℝ) 1, ‖deriv γ t‖ ≤ B1 :=
      ⟨max B1' 0, le_max_right _ _, fun t ht => (hB1' t ht).trans (le_max_left _ _)⟩
    have hΓon : ContinuousOn Γ (Metric.closedBall p B0) := hΓc.continuousOn
    obtain ⟨N', hN'⟩ := (isCompact_closedBall p B0).exists_bound_of_continuousOn (f := Γ) (by exact hΓon)
    obtain ⟨N, hNn, hN⟩ : ∃ N : ℝ, 0 ≤ N ∧ ∀ x ∈ Metric.closedBall p B0, ‖Γ x‖ ≤ N :=
      ⟨max N' 0, le_max_right _ _, fun t ht => (hN' t ht).trans (le_max_left _ _)⟩
    obtain ⟨L, hL⟩ := hΓ.contDiffOn.exists_lipschitzOnWith (s := Metric.closedBall p B0)
      one_ne_zero (convex_closedBall p B0) (isCompact_closedBall p B0)
    have hmem : ∀ s : ℝ, |s| ≤ 1 → ∀ t ∈ Icc (0:ℝ) 1, p + s • γ t ∈ Metric.closedBall p B0 := by
      intro s hs t ht
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      calc |s| * ‖γ t‖ ≤ 1 * B0 := mul_le_mul hs (hB0 t ht) (norm_nonneg _) zero_le_one
        _ = B0 := one_mul _
    have hp : p ∈ Metric.closedBall p B0 := Metric.mem_closedBall_self hB0n
    obtain ⟨Λ, hΛ, hΛdef⟩ : ∃ Λ : ℝ, 0 < Λ ∧ Λ = Real.exp (N * B1) := ⟨_, Real.exp_pos _, rfl⟩
    obtain ⟨K1, hK1, hK1def⟩ : ∃ K1 : ℝ, 0 ≤ K1 ∧ K1 = Λ * N^2 * B1^2 + (L:ℝ) * B0 * B1 :=
      ⟨_, add_nonneg (mul_nonneg (mul_nonneg hΛ.le (sq_nonneg _)) (sq_nonneg _))
        (mul_nonneg (mul_nonneg L.coe_nonneg hB0n) hB1n), rfl⟩
    have hNB : 0 ≤ N * B1 := mul_nonneg hNn hB1n
    refine ⟨K1 * B1 + 1, 1, by positivity, one_pos, ?_⟩
    rintro s Q hs ⟨hQ0, hQ⟩
    have hs1 : |s| ≤ 1 := hs.le
    have hAn : ∀ t ∈ Icc (0:ℝ) 1, ‖Γ (p + s • γ t) (s • deriv γ t)‖ ≤ |s| * (N * B1) := by
      intro t ht
      calc ‖Γ (p + s • γ t) (s • deriv γ t)‖ ≤ ‖Γ (p + s • γ t)‖ * ‖s • deriv γ t‖ :=
            (Γ (p + s • γ t)).le_opNorm _
        _ ≤ N * (|s| * B1) := by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul (hN _ (hmem s hs1 t ht))
              (mul_le_mul_of_nonneg_left (hB1 t ht) (abs_nonneg s))
              (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hNn
        _ = _ := by ring
    have hQc : Continuous Q := continuous_iff_continuousAt.2 fun t => (hQ t).continuousAt
    have hQb : ∀ t ∈ Icc (0:ℝ) 1, ‖Q t‖ ≤ Λ := by
      intro t ht
      have := norm_le_gronwallBound_of_norm_deriv_right_le (f := Q)
        (f' := fun t => (Q t).comp (Γ (p + s • γ t) (s • deriv γ t)))
        (δ := 1) (K := N * B1) (ε := 0) (a := 0) (b := 1)
        hQc.continuousOn (fun x _ => (hQ x).hasDerivWithinAt)
        (by rw [hQ0]; exact ContinuousLinearMap.norm_id_le) (fun x hx => ?_) t ht
      · rw [gronwallBound_ε0, one_mul, sub_zero] at this
        rw [hΛdef]
        exact this.trans (Real.exp_le_exp.2 (mul_le_of_le_one_right hNB ht.2))
      · calc ‖(Q x).comp (Γ (p + s • γ x) (s • deriv γ x))‖
            ≤ ‖Q x‖ * ‖Γ (p + s • γ x) (s • deriv γ x)‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖Q x‖ * (N * B1) := mul_le_mul_of_nonneg_left
              ((hAn x (Ico_subset_Icc_self hx)).trans (mul_le_of_le_one_left hNB hs1))
              (norm_nonneg _)
          _ = N * B1 * ‖Q x‖ + 0 := by ring
    have hQ1 : ∀ t ∈ Icc (0:ℝ) 1,
        ‖Q t - ContinuousLinearMap.id ℝ (E n)‖ ≤ |s| * (Λ * N * B1) := by
      intro t ht
      have := norm_image_sub_le_of_norm_deriv_le_segment' (f := Q)
        (f' := fun t => (Q t).comp (Γ (p + s • γ t) (s • deriv γ t))) (a := 0) (b := 1)
        (C := |s| * (Λ * N * B1))
        (fun x _ => (hQ x).hasDerivWithinAt) (fun x hx => ?_) t ht
      · rw [hQ0, sub_zero] at this
        calc _ ≤ _ := this
          _ ≤ |s| * (Λ * N * B1) * 1 := mul_le_mul_of_nonneg_left ht.2
              (mul_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg hΛ.le hNn) hB1n))
          _ = _ := mul_one _
      · have hx' := Ico_subset_Icc_self hx
        calc ‖(Q x).comp (Γ (p + s • γ x) (s • deriv γ x))‖
            ≤ ‖Q x‖ * ‖Γ (p + s • γ x) (s • deriv γ x)‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ Λ * (|s| * (N * B1)) :=
              mul_le_mul (hQb x hx') (hAn x hx') (norm_nonneg _) hΛ.le
          _ = _ := by ring
    have hRd : ∀ t, HasDerivAt (fun t => Q t - ContinuousLinearMap.id ℝ (E n) - s • Γ p (γ t))
        ((Q t).comp (Γ (p + s • γ t) (s • deriv γ t)) - s • Γ p (deriv γ t)) t := by
      intro t
      have h1 : HasDerivAt (fun t => Γ p (γ t)) (Γ p (deriv γ t)) t :=
        (Γ p).hasFDerivAt.comp_hasDerivAt t (hγd t)
      exact ((hQ t).sub_const _).sub (h1.const_smul s)
    have hR'b : ∀ t ∈ Icc (0:ℝ) 1,
        ‖(Q t).comp (Γ (p + s • γ t) (s • deriv γ t)) - s • Γ p (deriv γ t)‖ ≤ s^2 * K1 := by
      intro t ht
      have eq : (Q t).comp (Γ (p + s • γ t) (s • deriv γ t)) - s • Γ p (deriv γ t) =
          s • ((Q t - ContinuousLinearMap.id ℝ (E n)).comp (Γ (p + s • γ t) (deriv γ t)) +
            (Γ (p + s • γ t) - Γ p) (deriv γ t)) := by
        refine ContinuousLinearMap.ext fun w => ?_
        simp only [map_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
          ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_smul]
        module
      have hX : ‖Γ (p + s • γ t) (deriv γ t)‖ ≤ N * B1 :=
        ((Γ (p + s • γ t)).le_opNorm _).trans
          (mul_le_mul (hN _ (hmem s hs1 t ht)) (hB1 t ht) (norm_nonneg _) hNn)
      have hXY : ‖Γ (p + s • γ t) - Γ p‖ ≤ L * (|s| * B0) := by
        have := hL.dist_le_mul _ (hmem s hs1 t ht) _ hp
        rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at this
        exact this.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hB0 t ht) (abs_nonneg s)) L.coe_nonneg)
      have i1 := norm_add_le ((Q t - ContinuousLinearMap.id ℝ (E n)).comp
        (Γ (p + s • γ t) (deriv γ t))) ((Γ (p + s • γ t) - Γ p) (deriv γ t))
      have i2 := ContinuousLinearMap.opNorm_comp_le (Q t - ContinuousLinearMap.id ℝ (E n))
        (Γ (p + s • γ t) (deriv γ t))
      have i3 := (Γ (p + s • γ t) - Γ p).le_opNorm (deriv γ t)
      have j2 : ‖Q t - ContinuousLinearMap.id ℝ (E n)‖ * ‖Γ (p + s • γ t) (deriv γ t)‖ ≤
          (|s| * (Λ * N * B1)) * (N * B1) :=
        mul_le_mul (hQ1 t ht) hX (norm_nonneg _)
          (mul_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg hΛ.le hNn) hB1n))
      have j3 : ‖Γ (p + s • γ t) - Γ p‖ * ‖deriv γ t‖ ≤ (L * (|s| * B0)) * B1 :=
        mul_le_mul hXY (hB1 t ht) (norm_nonneg _)
          (mul_nonneg L.coe_nonneg (mul_nonneg (abs_nonneg _) hB0n))
      rw [eq, norm_smul, Real.norm_eq_abs]
      calc |s| * ‖(Q t - ContinuousLinearMap.id ℝ (E n)).comp (Γ (p + s • γ t) (deriv γ t)) +
            (Γ (p + s • γ t) - Γ p) (deriv γ t)‖
          ≤ |s| * ((|s| * (Λ * N * B1)) * (N * B1) + (L * (|s| * B0)) * B1) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg s)
        _ = |s|^2 * K1 := by rw [hK1def]; ring
        _ = s^2 * K1 := by rw [sq_abs]
    have hR : ∀ t ∈ Icc (0:ℝ) 1,
        ‖Q t - ContinuousLinearMap.id ℝ (E n) - s • Γ p (γ t)‖ ≤ s^2 * K1 := by
      intro t ht
      have := norm_image_sub_le_of_norm_deriv_le_segment'
        (f := fun t => Q t - ContinuousLinearMap.id ℝ (E n) - s • Γ p (γ t))
        (C := s^2 * K1) (a := 0) (b := 1)
        (fun x _ => (hRd x).hasDerivWithinAt) (fun x hx => hR'b x (Ico_subset_Icc_self hx)) t ht
      have h0 : Q 0 - ContinuousLinearMap.id ℝ (E n) - s • Γ p (γ 0) = 0 := by
        rw [hQ0, hγ0, sub_self, zero_sub, neg_eq_zero, (Γ p).map_zero]
        exact smul_zero s
      simp only [h0, sub_zero] at this
      calc _ ≤ s^2 * K1 * t := this
        _ ≤ s^2 * K1 * 1 := mul_le_mul_of_nonneg_left ht.2 (mul_nonneg (sq_nonneg _) hK1)
        _ = _ := mul_one _
    have hF : ∀ t, HasDerivAt (fun t => s • γ t + (s^2/2) • Γ p (γ t) (γ t))
        (s • deriv γ t + (s^2/2) • (Γ p (deriv γ t) (γ t) + Γ p (γ t) (deriv γ t))) t := by
      intro t
      have h1 : HasDerivAt (fun t => Γ p (γ t)) (Γ p (deriv γ t)) t :=
        (Γ p).hasFDerivAt.comp_hasDerivAt t (hγd t)
      exact ((hγd t).const_smul s).add ((h1.clm_apply (hγd t)).const_smul (s^2/2))
    have key : ∀ t, Q t (s • deriv γ t) =
        (Q t - ContinuousLinearMap.id ℝ (E n) - s • Γ p (γ t)) (s • deriv γ t) +
        (s^2/2) • torsion Γ p (γ t) (deriv γ t) +
        (s • deriv γ t + (s^2/2) • (Γ p (deriv γ t) (γ t) + Γ p (γ t) (deriv γ t))) := by
      intro t
      simp only [torsion, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.id_apply, map_smul]
      module
    have hΓp : Continuous (Γ p) := (Γ p).continuous
    have hc1 : Continuous (fun t =>
        (Q t - ContinuousLinearMap.id ℝ (E n) - s • Γ p (γ t)) (s • deriv γ t)) :=
      ((hQc.sub continuous_const).sub ((hΓp.comp hγc).const_smul s)).clm_apply
        (hdc.const_smul s)
    have hc2 : Continuous (fun t => torsion Γ p (γ t) (deriv γ t)) :=
      ((hΓp.comp hγc).clm_apply hdc).sub ((hΓp.comp hdc).clm_apply hγc)
    have hc3 : Continuous (fun t =>
        s • deriv γ t + (s^2/2) • (Γ p (deriv γ t) (γ t) + Γ p (γ t) (deriv γ t))) :=
      (hdc.const_smul s).add ((((hΓp.comp hdc).clm_apply hγc).add ((hΓp.comp hγc).clm_apply hdc)).const_smul (s^2/2))
    have hFint : ∫ t in (0:ℝ)..1,
        (s • deriv γ t + (s^2/2) • (Γ p (deriv γ t) (γ t) + Γ p (γ t) (deriv γ t))) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
        (hc3.intervalIntegrable _ _)]
      simp [hγ0, hγ1]
    have hdev : development γ s Q -
        (s^2/2) • (∫ t in (0:ℝ)..1, torsion Γ p (γ t) (deriv γ t)) =
        ∫ t in (0:ℝ)..1,
          (Q t - ContinuousLinearMap.id ℝ (E n) - s • Γ p (γ t)) (s • deriv γ t) := by
      have h1 : development γ s Q = ∫ t in (0:ℝ)..1,
          ((Q t - ContinuousLinearMap.id ℝ (E n) - s • Γ p (γ t)) (s • deriv γ t) +
          (s^2/2) • torsion Γ p (γ t) (deriv γ t) +
          (s • deriv γ t + (s^2/2) • (Γ p (deriv γ t) (γ t) + Γ p (γ t) (deriv γ t)))) :=
        intervalIntegral.integral_congr (fun t _ => key t)
      have i1 : IntervalIntegrable (fun t =>
          (Q t - ContinuousLinearMap.id ℝ (E n) - s • Γ p (γ t)) (s • deriv γ t)) volume 0 1 :=
        hc1.intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun t => (s^2/2) • torsion Γ p (γ t) (deriv γ t)) volume 0 1 :=
        ((continuous_const_smul (s^2/2)).comp hc2).intervalIntegrable 0 1
      have i3 : IntervalIntegrable (fun t =>
          s • deriv γ t + (s^2/2) • (Γ p (deriv γ t) (γ t) + Γ p (γ t) (deriv γ t))) volume 0 1 :=
        hc3.intervalIntegrable _ _
      rw [h1, intervalIntegral.integral_add (i1.add i2) i3, hFint, add_zero,
        intervalIntegral.integral_add i1 i2, intervalIntegral.integral_smul]
      abel
    rw [hdev]
    have hb : ∀ t ∈ Set.uIoc (0:ℝ) 1,
        ‖(Q t - ContinuousLinearMap.id ℝ (E n) - s • Γ p (γ t)) (s • deriv γ t)‖ ≤
          s^2 * K1 * (|s| * B1) := by
      intro t ht
      rw [uIoc_of_le zero_le_one] at ht
      have ht' : t ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self ht
      calc _ ≤ ‖Q t - ContinuousLinearMap.id ℝ (E n) - s • Γ p (γ t)‖ * ‖s • deriv γ t‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (s^2 * K1) * (|s| * B1) := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hR t ht') (mul_le_mul_of_nonneg_left (hB1 t ht') (abs_nonneg s))
            (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (mul_nonneg (sq_nonneg _) hK1)
    calc _ ≤ s^2 * K1 * (|s| * B1) * |1 - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hb
      _ = K1 * B1 * |s|^3 := by rw [sub_zero, abs_one, ← sq_abs s]; ring
      _ ≤ (K1 * B1 + 1) * |s|^3 := by nlinarith [pow_nonneg (abs_nonneg s) 3]
