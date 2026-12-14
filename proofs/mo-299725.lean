import OMAStatements.S_mo_299725

open Polynomial

private lemma exists_poly_of_norm_le_pow :
    ∀ (N : ℕ) (f : ℂ → ℂ),
      Differentiable ℂ f →
      (∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * (1 + ‖z‖) ^ N) →
      ∃ r : Polynomial ℂ, ∀ z : ℂ, f z = r.eval z := by
  intro N
  induction N with
  | zero =>
    intro f hf ⟨C, hC⟩
    refine ⟨Polynomial.C (f 0), fun z => ?_⟩
    rw [Polynomial.eval_C]
    exact hf.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.mpr ⟨C, by
      rintro _ ⟨w, rfl⟩
      simpa using hC w⟩) z 0
  | succ N ih =>
    intro f hf ⟨C, hC⟩
    let g : ℂ → ℂ := dslope f 0
    have hg_diff : Differentiable ℂ g := by
      rw [← differentiableOn_univ]
      exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hf.differentiableOn
    have hcomp : IsCompact (Metric.closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
    obtain ⟨M, hM⟩ := (hcomp.image hg_diff.continuous).isBounded.subset_closedBall (0 : ℂ)
    let C' : ℝ := max (max M 0) (2 * max C 0 + ‖f 0‖)
    have hC'_bound : ∀ z : ℂ, ‖g z‖ ≤ C' * (1 + ‖z‖) ^ N := by
      intro z
      by_cases hz : ‖z‖ ≤ 1
      · have hgz : ‖g z‖ ≤ M := by
          have hmem : g z ∈ Metric.closedBall (0 : ℂ) M :=
            hM ⟨z, by simpa [Metric.mem_closedBall, dist_zero_right] using hz, rfl⟩
          simpa [Metric.mem_closedBall, dist_zero_right] using hmem
        have h1 : (1 : ℝ) ≤ (1 + ‖z‖) ^ N := one_le_pow₀ (by linarith [norm_nonneg z])
        have hC'M : M ≤ C' := le_trans (le_max_left M 0) (le_max_left _ _)
        have hC'0 : 0 ≤ C' := le_trans (le_max_right M 0) (le_max_left _ _)
        calc ‖g z‖ ≤ M := hgz
          _ ≤ C' := hC'M
          _ = C' * 1 := (mul_one C').symm
          _ ≤ C' * (1 + ‖z‖) ^ N := mul_le_mul_of_nonneg_left h1 hC'0
      · replace hz : 1 < ‖z‖ := not_le.mp hz
        have hz0 : z ≠ 0 := by
          intro h0
          rw [h0, norm_zero] at hz
          linarith
        have hgz : g z = (f z - f 0) / z := by
          simp [g, dslope_of_ne _ hz0, slope_def_field]
        rw [hgz, norm_div]
        have hnum : ‖f z - f 0‖ ≤ max C 0 * (1 + ‖z‖) ^ (N + 1) + ‖f 0‖ := by
          calc ‖f z - f 0‖ ≤ ‖f z‖ + ‖f 0‖ := norm_sub_le _ _
            _ ≤ C * (1 + ‖z‖) ^ (N + 1) + ‖f 0‖ := by linarith [hC z]
            _ ≤ max C 0 * (1 + ‖z‖) ^ (N + 1) + ‖f 0‖ := by
              gcongr
              exact le_max_left C 0
        have h1z : 1 + ‖z‖ ≤ 2 * ‖z‖ := by linarith
        have h1pow : (1 : ℝ) ≤ (1 + ‖z‖) ^ N := one_le_pow₀ (by linarith [norm_nonneg z])
        have hdiv : (max C 0 * (1 + ‖z‖) ^ (N + 1) + ‖f 0‖) / ‖z‖ ≤
            (2 * max C 0 + ‖f 0‖) * (1 + ‖z‖) ^ N := by
          rw [div_le_iff₀ (by linarith)]
          have hstep1 : max C 0 * (1 + ‖z‖) ^ (N + 1) ≤
              2 * max C 0 * (1 + ‖z‖) ^ N * ‖z‖ := by
            rw [pow_succ]
            have : (1 + ‖z‖) ^ N * (1 + ‖z‖) ≤ (1 + ‖z‖) ^ N * (2 * ‖z‖) :=
              mul_le_mul_of_nonneg_left h1z (by positivity)
            nlinarith [le_max_right C 0]
          have hstep2 : ‖f 0‖ ≤ ‖f 0‖ * (1 + ‖z‖) ^ N * ‖z‖ := by
            have hprod : 1 ≤ (1 + ‖z‖) ^ N * ‖z‖ := by nlinarith
            nlinarith [norm_nonneg (f 0)]
          linarith
        have hC'2 : 2 * max C 0 + ‖f 0‖ ≤ C' := le_max_right _ _
        calc ‖f z - f 0‖ / ‖z‖
            ≤ (max C 0 * (1 + ‖z‖) ^ (N + 1) + ‖f 0‖) / ‖z‖ :=
              div_le_div_of_nonneg_right hnum (by linarith)
          _ ≤ (2 * max C 0 + ‖f 0‖) * (1 + ‖z‖) ^ N := hdiv
          _ ≤ C' * (1 + ‖z‖) ^ N :=
              mul_le_mul_of_nonneg_right hC'2 (by positivity)
    obtain ⟨r, hr⟩ := ih g hg_diff ⟨C', hC'_bound⟩
    refine ⟨Polynomial.X * r + Polynomial.C (f 0), fun z => ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, ← hr z]
    by_cases hz : z = 0
    · simp [hz]
    · simp [g, dslope_of_ne _ hz, slope_def_field, mul_div_cancel₀ _ hz]

private lemma poly_norm_bound (q : Polynomial ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖q.eval z‖ ≤ C * (1 + ‖z‖) ^ q.natDegree := by
  refine ⟨∑ i ∈ Finset.range (q.natDegree + 1), ‖q.coeff i‖, Finset.sum_nonneg (fun _ _ => norm_nonneg _), fun z => ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  calc ‖∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * z ^ i‖
      ≤ ∑ i ∈ Finset.range (q.natDegree + 1), ‖q.coeff i * z ^ i‖ := norm_sum_le _ _
    _ = ∑ i ∈ Finset.range (q.natDegree + 1), ‖q.coeff i‖ * ‖z‖ ^ i := by
        simp [norm_pow]
    _ ≤ ∑ i ∈ Finset.range (q.natDegree + 1), ‖q.coeff i‖ * (1 + ‖z‖) ^ q.natDegree := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        gcongr
        calc ‖z‖ ^ i ≤ (1 + ‖z‖) ^ i := pow_le_pow_left₀ (norm_nonneg z) (by linarith) i
          _ ≤ (1 + ‖z‖) ^ q.natDegree := pow_le_pow_right₀ (by linarith [norm_nonneg z]) hi'
    _ = (∑ i ∈ Finset.range (q.natDegree + 1), ‖q.coeff i‖) * (1 + ‖z‖) ^ q.natDegree := by
        rw [Finset.sum_mul]

private lemma poly_norm_lower (p : Polynomial ℂ) (hp : 1 ≤ p.natDegree) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, ‖z‖ ≤ K * (1 + ‖p.eval z‖) := by
  have hp_ne : p ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hp
    omega
  have hlc : 0 < ‖p.leadingCoeff‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)
  let S : ℝ := ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  let R : ℝ := max 1 (2 * S / ‖p.leadingCoeff‖)
  have hR1 : 1 ≤ R := le_max_left _ _
  let K : ℝ := max R (2 / ‖p.leadingCoeff‖)
  have hK0 : 0 ≤ K := le_trans (by linarith) (le_trans hR1 (le_max_left _ _))
  refine ⟨K, hK0, fun z => ?_⟩
  by_cases hz : ‖z‖ ≤ R
  · calc ‖z‖ ≤ R := hz
      _ ≤ K := le_max_left _ _
      _ = K * 1 := (mul_one K).symm
      _ ≤ K * (1 + ‖p.eval z‖) := mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (p.eval z)]) hK0
  · replace hz : R < ‖z‖ := not_le.mp hz
    have hz1 : 1 ≤ ‖z‖ := le_trans hR1 (le_of_lt hz)
    have hlow : ‖p.leadingCoeff‖ / 2 * ‖z‖ ^ p.natDegree ≤ ‖p.eval z‖ := by
      have heval : p.eval z = p.leadingCoeff * z ^ p.natDegree +
          ∑ i ∈ Finset.range p.natDegree, p.coeff i * z ^ i := by
        rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
        rfl
      have hrest : ‖∑ i ∈ Finset.range p.natDegree, p.coeff i * z ^ i‖ ≤
          S * ‖z‖ ^ (p.natDegree - 1) := by
        calc ‖∑ i ∈ Finset.range p.natDegree, p.coeff i * z ^ i‖
            ≤ ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i * z ^ i‖ := norm_sum_le _ _
          _ = ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ * ‖z‖ ^ i := by
              simp [norm_pow]
          _ ≤ ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ * ‖z‖ ^ (p.natDegree - 1) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hi' : i ≤ p.natDegree - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hi') (norm_nonneg _)
          _ = S * ‖z‖ ^ (p.natDegree - 1) := by rw [Finset.sum_mul]
      have hS_le : S ≤ ‖p.leadingCoeff‖ / 2 * ‖z‖ := by
        have hR2 : 2 * S / ‖p.leadingCoeff‖ < ‖z‖ := lt_of_le_of_lt (le_max_right _ _) hz
        rw [div_lt_iff₀ hlc] at hR2
        linarith
      have hrest2 : S * ‖z‖ ^ (p.natDegree - 1) ≤ ‖p.leadingCoeff‖ / 2 * ‖z‖ ^ p.natDegree := by
        have hpow : ‖z‖ * ‖z‖ ^ (p.natDegree - 1) = ‖z‖ ^ p.natDegree := by
          rw [← pow_succ', Nat.sub_add_cancel hp]
        calc S * ‖z‖ ^ (p.natDegree - 1)
            ≤ (‖p.leadingCoeff‖ / 2 * ‖z‖) * ‖z‖ ^ (p.natDegree - 1) :=
              mul_le_mul_of_nonneg_right hS_le (by positivity)
          _ = ‖p.leadingCoeff‖ / 2 * ‖z‖ ^ p.natDegree := by rw [mul_assoc, hpow]
      have htri : ‖p.leadingCoeff * z ^ p.natDegree‖ -
          ‖∑ i ∈ Finset.range p.natDegree, p.coeff i * z ^ i‖ ≤ ‖p.eval z‖ := by
        have h1 := norm_add_le
          (p.leadingCoeff * z ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree, p.coeff i * z ^ i)
          (-(∑ i ∈ Finset.range p.natDegree, p.coeff i * z ^ i))
        rw [add_neg_cancel_right, norm_neg] at h1
        rw [heval]
        linarith
      rw [norm_mul, norm_pow] at htri
      linarith
    have hpow_ge : ‖z‖ ≤ ‖z‖ ^ p.natDegree := by
      simpa using pow_le_pow_right₀ hz1 hp
    have hlin : ‖p.leadingCoeff‖ / 2 * ‖z‖ ≤ ‖p.eval z‖ :=
      le_trans (mul_le_mul_of_nonneg_left hpow_ge (by positivity)) hlow
    have h2 : ‖z‖ ≤ (2 / ‖p.leadingCoeff‖) * ‖p.eval z‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlc]
      linarith
    calc ‖z‖ ≤ (2 / ‖p.leadingCoeff‖) * ‖p.eval z‖ := h2
      _ ≤ K * ‖p.eval z‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
      _ ≤ K * (1 + ‖p.eval z‖) := mul_le_mul_of_nonneg_left (by linarith) hK0

theorem OMA.solution : type_of% @OMA.S_mo_299725.main := by
  intro f p q hf hp hfpq
  obtain ⟨Cq, hCq0, hCq⟩ := poly_norm_bound q
  obtain ⟨K, hK0, hK⟩ := poly_norm_lower p hp
  refine exists_poly_of_norm_le_pow q.natDegree f hf ⟨Cq * (1 + K) ^ q.natDegree, fun w => ?_⟩
  have hdeg : (p - Polynomial.C w).degree ≠ 0 := by
    have hnat : (p - Polynomial.C w).natDegree = p.natDegree := by
      rw [sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.natDegree_add_C]
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (p - Polynomial.C w) hdeg
  have hpz : p.eval z = w := by
    have : (p - Polynomial.C w).eval z = 0 := hz
    simp only [Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at this
    exact this
  rw [← hpz, hfpq z]
  have h1z : 1 + ‖z‖ ≤ (1 + K) * (1 + ‖p.eval z‖) := by
    have hzK := hK z
    nlinarith [norm_nonneg (p.eval z)]
  calc ‖q.eval z‖ ≤ Cq * (1 + ‖z‖) ^ q.natDegree := hCq z
    _ ≤ Cq * ((1 + K) * (1 + ‖p.eval z‖)) ^ q.natDegree :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1z _) hCq0
    _ = Cq * (1 + K) ^ q.natDegree * (1 + ‖p.eval z‖) ^ q.natDegree := by
        rw [mul_pow, mul_assoc]
