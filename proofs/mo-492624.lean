import OMAStatements.S_mo_492624

namespace OMA.S_mo_492624

noncomputable section

section BasicOps

private abbrev S : H2 →L[ℂ] H2 := unilateralShift
private abbrev Sstar : H2 →L[ℂ] H2 := ContinuousLinearMap.adjoint unilateralShift

private lemma clm_mul_apply (A B : H2 →L[ℂ] H2) (x : H2) : (A * B) x = A (B x) := rfl
private lemma clm_one_apply (x : H2) : (1 : H2 →L[ℂ] H2) x = x := rfl
private lemma clm_add_apply (A B : H2 →L[ℂ] H2) (x : H2) : (A + B) x = A x + B x := rfl
private lemma clm_sub_apply (A B : H2 →L[ℂ] H2) (x : H2) : (A - B) x = A x - B x := rfl
private lemma clm_smul_apply (c : ℂ) (A : H2 →L[ℂ] H2) (x : H2) : (c • A) x = c • A x := rfl

private lemma clm_adjoint_mul (A B : H2 →L[ℂ] H2) :
    ContinuousLinearMap.adjoint (A * B) =
    ContinuousLinearMap.adjoint B * ContinuousLinearMap.adjoint A := by
  rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
    ← ContinuousLinearMap.star_eq_adjoint, star_mul]

private lemma shift_apply_zero (x : H2) : (S x) 0 = 0 := rfl

private lemma shift_apply_succ (x : H2) (n : ℕ) : (S x) (n + 1) = x n := rfl

private lemma shift_pow_apply (m : ℕ) (x : H2) (n : ℕ) :
    ((S ^ m) x) n = if n < m then 0 else x (n - m) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', clm_mul_apply]
    cases n with
    | zero => simp [shift_apply_zero]
    | succ n =>
      rw [shift_apply_succ, ih n]
      by_cases h : n < m
      · have h' : n + 1 < m + 1 := Nat.succ_lt_succ h
        simp [h, h']
      · have h' : ¬ (n + 1 < m + 1) := fun hc => h (Nat.lt_of_succ_lt_succ hc)
        simp [h, h']

private lemma basisVec_apply (k n : ℕ) : (basisVec k) n = if n = k then 1 else 0 := by
  unfold basisVec
  rw [lp.single_apply]
  by_cases h : n = k
  · subst h; simp
  · simp [h]

private lemma basisVec_norm (k : ℕ) : ‖basisVec k‖ = 1 := by
  unfold basisVec
  rw [lp.norm_single (by norm_num)]
  simp

private lemma inner_basisVec (k : ℕ) (x : H2) : @inner ℂ H2 _ (basisVec k) x = x k := by
  rw [lp.inner_eq_tsum]
  rw [tsum_eq_single k]
  · simp [basisVec_apply]
  · intro n hn
    simp [basisVec_apply, hn]

private lemma shift_basisVec (k : ℕ) : S (basisVec k) = basisVec (k + 1) := by
  ext n
  cases n with
  | zero => simp [shift_apply_zero, basisVec_apply]
  | succ n =>
    rw [shift_apply_succ, basisVec_apply, basisVec_apply]
    simp

private lemma shift_pow_basisVec (m k : ℕ) : (S ^ m) (basisVec k) = basisVec (k + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', clm_mul_apply, ih, shift_basisVec]
    rfl

private lemma shift_norm (x : H2) : ‖S x‖ = ‖x‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
  congr 1
  have hs : Summable (fun n : ℕ => ‖(S x) n‖ ^ (2 : ENNReal).toReal) :=
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp (S x).2
  rw [Summable.tsum_eq_zero_add hs]
  simp [shift_apply_zero, shift_apply_succ]

private lemma shift_pow_norm (m : ℕ) (x : H2) : ‖(S ^ m) x‖ = ‖x‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', clm_mul_apply, shift_norm, ih]

private lemma shift_pow_opNorm_le (m : ℕ) : ‖S ^ m‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
  rw [one_mul, shift_pow_norm]

private lemma Sstar_apply (x : H2) (n : ℕ) : (Sstar x) n = x (n + 1) := by
  rw [← inner_basisVec n (Sstar x), ContinuousLinearMap.adjoint_inner_right,
    shift_basisVec, inner_basisVec]

private lemma Sstar_pow_apply (m : ℕ) (x : H2) (n : ℕ) : ((Sstar ^ m) x) n = x (n + m) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', clm_mul_apply, Sstar_apply, ih (n + 1)]
    exact congr_arg (fun k => x k) (by omega)

private lemma Sstar_mul_S : Sstar * S = 1 := by
  ext x n
  rw [clm_mul_apply, Sstar_apply, shift_apply_succ]
  rfl

private lemma S_mul_Sstar_ne_one : S * Sstar ≠ 1 := by
  intro h
  have h0 : ((S * Sstar) (basisVec 0)) 0 = ((1 : H2 →L[ℂ] H2) (basisVec 0)) 0 := by rw [h]
  rw [clm_mul_apply, clm_one_apply] at h0
  simp [shift_apply_zero, basisVec_apply] at h0

private lemma vacuumProj_apply (x : H2) : vacuumProj x = (x 0) • basisVec 0 := by
  ext n
  unfold vacuumProj
  rw [clm_sub_apply, clm_one_apply, clm_mul_apply, lp.coeFn_sub, Pi.sub_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  cases n with
  | zero => simp [shift_apply_zero, basisVec_apply]
  | succ n => simp [shift_apply_succ, Sstar_apply, basisVec_apply]

private lemma matrixUnit_apply (i j : ℕ) (x : H2) : matrixUnit i j x = (x j) • basisVec i := by
  unfold matrixUnit
  rw [clm_mul_apply, clm_mul_apply, vacuumProj_apply,
    Sstar_pow_apply, Nat.zero_add, map_smul, shift_pow_basisVec, Nat.zero_add]

private lemma norm_sq_eq_tsum (x : H2) : ‖x‖ ^ 2 = ∑' n : ℕ, ‖x n‖ ^ 2 := by
  have h1 := lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) x
  have hnn : 0 ≤ ∑' n : ℕ, ‖x n‖ ^ (2 : ℝ) :=
    tsum_nonneg (fun n => Real.rpow_nonneg (norm_nonneg _) _)
  have h2 : ‖x‖ ^ 2 = ((∑' n : ℕ, ‖x n‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) ^ 2 := by
    rw [h1]
    simp
  rw [h2, ← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

private lemma summable_norm_sq (x : H2) : Summable (fun n : ℕ => ‖x n‖ ^ 2) := by
  have hx := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp x.2
  simpa using hx

private def finTrunc (N : ℕ) (x : H2) : H2 :=
  ∑ k ∈ Finset.range N, (x k) • basisVec k

private lemma finTrunc_apply (N : ℕ) (x : H2) (n : ℕ) :
    (finTrunc N x) n = if n < N then x n else 0 := by
  unfold finTrunc
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, lp.coeFn_add, Pi.add_apply, ih, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, basisVec_apply]
    by_cases h1 : n < N
    · have h2 : n ≠ N := Nat.ne_of_lt h1
      have h3 : n < N + 1 := Nat.lt_succ_of_lt h1
      simp [h1, h2, h3]
    · by_cases h2 : n = N
      · subst h2; simp
      · have h3 : ¬ (n < N + 1) := by omega
        simp [h1, h2, h3]

private lemma finTrunc_norm_le (N : ℕ) (x : H2) : ‖finTrunc N x‖ ≤ ‖x‖ := by
  have hsq : ‖finTrunc N x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
    refine Summable.tsum_le_tsum (fun n => ?_) (summable_norm_sq _) (summable_norm_sq _)
    rw [finTrunc_apply]
    split_ifs
    · exact le_rfl
    · simp
  nlinarith [norm_nonneg (finTrunc N x), norm_nonneg x]

private lemma tendsto_finTrunc (x : H2) :
    Filter.Tendsto (fun N => finTrunc N x) Filter.atTop (nhds x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsum : Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, ‖x n‖ ^ 2)
      Filter.atTop (nhds (∑' n : ℕ, ‖x n‖ ^ 2)) :=
    (summable_norm_sq x).hasSum.tendsto_sum_nat
  have hdiff : Filter.Tendsto (fun N => (∑' n : ℕ, ‖x n‖ ^ 2) - ∑ n ∈ Finset.range N, ‖x n‖ ^ 2)
      Filter.atTop (nhds 0) := by
    have h0 := (tendsto_const_nhds (x := ∑' n : ℕ, ‖x n‖ ^ 2)).sub hsum
    rwa [sub_self] at h0
  rw [Metric.tendsto_atTop] at hdiff
  obtain ⟨N₀, hN₀⟩ := hdiff (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N₀, fun N hN => ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖finTrunc N x - x‖ ^ 2 = (∑' n : ℕ, ‖x n‖ ^ 2) - ∑ n ∈ Finset.range N, ‖x n‖ ^ 2 := by
    rw [norm_sq_eq_tsum]
    have hsplit : (∑' n : ℕ, ‖x n‖ ^ 2) =
        (∑ n ∈ Finset.range N, ‖x n‖ ^ 2) + ∑' n : ℕ, ‖(finTrunc N x - x) n‖ ^ 2 := by
      have h1 : (∑ n ∈ Finset.range N, ‖x n‖ ^ 2) =
          ∑' n : ℕ, (if n < N then ‖x n‖ ^ 2 else 0) := by
        rw [tsum_eq_sum (s := Finset.range N)]
        · refine Finset.sum_congr rfl (fun n hn => ?_)
          simp [Finset.mem_range.mp hn]
        · intro n hn
          simp [Finset.mem_range.not.mp hn]
      rw [h1, ← Summable.tsum_add]
      · congr 1
        ext n
        rw [lp.coeFn_sub, Pi.sub_apply, finTrunc_apply]
        split_ifs <;> simp
      · exact (summable_norm_sq x).of_nonneg_of_le (fun n => by split_ifs <;> positivity)
          (fun n => by split_ifs <;> [exact le_rfl; exact sq_nonneg _])
      · exact summable_norm_sq (finTrunc N x - x)
    linarith
  have hlt := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by rw [← hsq]; exact sq_nonneg _)] at hlt
  rw [← hsq] at hlt
  nlinarith [norm_nonneg (finTrunc N x - x)]

private lemma op_eq_of_basisVec (A B : H2 →L[ℂ] H2)
    (h : ∀ k : ℕ, A (basisVec k) = B (basisVec k)) : A = B := by
  ext1 x
  have htr : ∀ N : ℕ, A (finTrunc N x) = B (finTrunc N x) := fun N => by
    unfold finTrunc
    simp [map_sum, map_smul, h]
  have hA : Filter.Tendsto (fun N => A (finTrunc N x)) Filter.atTop (nhds (A x)) :=
    A.continuous.continuousAt.tendsto.comp (tendsto_finTrunc x)
  have hB : Filter.Tendsto (fun N => B (finTrunc N x)) Filter.atTop (nhds (B x)) :=
    B.continuous.continuousAt.tendsto.comp (tendsto_finTrunc x)
  have hB' : Filter.Tendsto (fun N => A (finTrunc N x)) Filter.atTop (nhds (B x)) := by
    simpa [htr] using hB
  exact tendsto_nhds_unique hA hB'

private lemma op_eq_zero_of_inner (T : H2 →L[ℂ] H2)
    (h : ∀ x y : H2, @inner ℂ H2 _ x (T y) = 0) : T = 0 := by
  ext1 y
  have h1 := h (T y) y
  exact inner_self_eq_zero.mp h1

private lemma isometry_adjoint_mul_self (U : H2 →L[ℂ] H2) (hU : ∀ x : H2, ‖U x‖ = ‖x‖) :
    ContinuousLinearMap.adjoint U * U = 1 := by
  have hinner : ∀ x y : H2, @inner ℂ H2 _ (U x) (U y) = @inner ℂ H2 _ x y := by
    intro x y
    have hpol := inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (U x) (U y)
    have hpol' := inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) x y
    rw [hpol, hpol']
    have h1 : ‖U x + U y‖ = ‖x + y‖ := by rw [← map_add, hU]
    have h2 : ‖U x - U y‖ = ‖x - y‖ := by rw [← map_sub, hU]
    have h3 : ‖U x - (RCLike.I : ℂ) • U y‖ = ‖x - (RCLike.I : ℂ) • y‖ := by
      rw [← map_smul, ← map_sub, hU]
    have h4 : ‖U x + (RCLike.I : ℂ) • U y‖ = ‖x + (RCLike.I : ℂ) • y‖ := by
      rw [← map_smul, ← map_add, hU]
    rw [h1, h2, h3, h4]
  have hzero : ContinuousLinearMap.adjoint U * U - 1 = 0 := by
    refine op_eq_zero_of_inner _ (fun x y => ?_)
    rw [clm_sub_apply, clm_mul_apply, clm_one_apply, inner_sub_right,
      ContinuousLinearMap.adjoint_inner_right, hinner, sub_self]
  exact sub_eq_zero.mp hzero

end BasicOps

section ToeplitzCStar

private def matrixUnitSpan : Submodule ℂ (H2 →L[ℂ] H2) :=
  Submodule.span ℂ (Set.range (fun p : ℕ × ℕ => matrixUnit p.1 p.2))

private lemma S_mem_toeplitzStar : S ∈ toeplitzStarSubalgebra :=
  StarAlgebra.subset_adjoin ℂ _ (Set.mem_singleton S)

private lemma Sstar_mem_toeplitzStar : Sstar ∈ toeplitzStarSubalgebra := by
  have h : star S = Sstar := ContinuousLinearMap.star_eq_adjoint S
  rw [← h]
  exact star_mem S_mem_toeplitzStar

private lemma vacuumProj_mem_toeplitzStar : vacuumProj ∈ toeplitzStarSubalgebra := by
  unfold vacuumProj
  exact sub_mem (one_mem _) (mul_mem S_mem_toeplitzStar Sstar_mem_toeplitzStar)

private lemma matrixUnit_mem_toeplitzStar (i j : ℕ) :
    matrixUnit i j ∈ toeplitzStarSubalgebra := by
  unfold matrixUnit
  exact mul_mem (mul_mem (pow_mem S_mem_toeplitzStar i) vacuumProj_mem_toeplitzStar)
    (pow_mem Sstar_mem_toeplitzStar j)

private lemma compactIdeal_subset_toeplitzCStar : compactIdeal ⊆ toeplitzCStarAlgebra := by
  unfold compactIdeal toeplitzCStarAlgebra
  refine closure_mono ?_
  change (matrixUnitSpan : Set (H2 →L[ℂ] H2)) ⊆ (toeplitzStarSubalgebra : Set (H2 →L[ℂ] H2))
  have hsub : matrixUnitSpan ≤ toeplitzStarSubalgebra.toSubalgebra.toSubmodule := by
    rw [matrixUnitSpan, Submodule.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact matrixUnit_mem_toeplitzStar i j
  exact hsub

private lemma adjoint_mem_toeplitzCStar (A : H2 →L[ℂ] H2) (hA : A ∈ toeplitzCStarAlgebra) :
    ContinuousLinearMap.adjoint A ∈ toeplitzCStarAlgebra := by
  have hcont : Continuous (fun X : H2 →L[ℂ] H2 => ContinuousLinearMap.adjoint X) :=
    ContinuousLinearMap.adjoint.continuous
  have himg : ContinuousLinearMap.adjoint A ∈
      ContinuousLinearMap.adjoint '' closure (toeplitzStarSubalgebra : Set (H2 →L[ℂ] H2)) :=
    ⟨A, hA, rfl⟩
  have hsub := image_closure_subset_closure_image hcont himg
  refine closure_mono ?_ hsub
  rintro _ ⟨B, hB, rfl⟩
  dsimp only
  have hst : star B = ContinuousLinearMap.adjoint B := ContinuousLinearMap.star_eq_adjoint B
  rw [← hst]
  exact star_mem hB

private lemma commutant_toeplitzCStar :
    commutant toeplitzCStarAlgebra = Set.range (algebraMap ℂ (H2 →L[ℂ] H2)) := by
  ext T
  constructor
  · intro hT
    have hS : T * S = S * T := hT S (subset_closure S_mem_toeplitzStar)
    have hP0 : T * vacuumProj = vacuumProj * T :=
      hT vacuumProj (subset_closure vacuumProj_mem_toeplitzStar)
    let c : ℂ := (T (basisVec 0)) 0
    have h0 : T (basisVec 0) = c • basisVec 0 := by
      have hvp0 : vacuumProj (basisVec 0) = basisVec 0 := by
        rw [vacuumProj_apply, basisVec_apply]
        simp
      have h1 : T (basisVec 0) = vacuumProj (T (basisVec 0)) := by
        calc T (basisVec 0) = T (vacuumProj (basisVec 0)) := by rw [hvp0]
          _ = (T * vacuumProj) (basisVec 0) := rfl
          _ = (vacuumProj * T) (basisVec 0) := by rw [hP0]
          _ = vacuumProj (T (basisVec 0)) := rfl
      rw [h1, vacuumProj_apply]
    have hpow : ∀ k : ℕ, T * (S ^ k) = (S ^ k) * T := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hS, ← mul_assoc]
    have hbasis : ∀ k : ℕ, T (basisVec k) = (algebraMap ℂ (H2 →L[ℂ] H2) c) (basisVec k) := fun k => by
      have hk : basisVec k = (S ^ k) (basisVec 0) := by
        rw [shift_pow_basisVec, Nat.zero_add]
      rw [hk]
      calc T ((S ^ k) (basisVec 0)) = (T * (S ^ k)) (basisVec 0) := rfl
        _ = ((S ^ k) * T) (basisVec 0) := by rw [hpow k]
        _ = (S ^ k) (T (basisVec 0)) := rfl
        _ = (S ^ k) (c • basisVec 0) := by rw [h0]
        _ = c • (S ^ k) (basisVec 0) := map_smul _ _ _
        _ = (algebraMap ℂ (H2 →L[ℂ] H2) c) ((S ^ k) (basisVec 0)) := by
            simp [Algebra.algebraMap_eq_smul_one]
    exact ⟨c, (op_eq_of_basisVec T _ hbasis).symm⟩
  · rintro ⟨c, rfl⟩ A _
    simp [Algebra.commutes]

private lemma S_mul_matrixUnit (i j : ℕ) : S * matrixUnit i j = matrixUnit (i + 1) j := by
  refine op_eq_of_basisVec _ _ (fun k => ?_)
  rw [clm_mul_apply, matrixUnit_apply, matrixUnit_apply, map_smul, shift_basisVec]

private lemma matrixUnit_mul_S_zero (i : ℕ) : matrixUnit i 0 * S = 0 := by
  refine op_eq_of_basisVec _ _ (fun k => ?_)
  rw [clm_mul_apply, matrixUnit_apply, shift_apply_zero]
  simp

private lemma matrixUnit_mul_S_succ (i j : ℕ) :
    matrixUnit i (j + 1) * S = matrixUnit i j := by
  refine op_eq_of_basisVec _ _ (fun k => ?_)
  rw [clm_mul_apply, matrixUnit_apply, matrixUnit_apply, shift_apply_succ]

private lemma matrixUnit_adjoint (i j : ℕ) :
    ContinuousLinearMap.adjoint (matrixUnit i j) = matrixUnit j i := by
  refine op_eq_of_basisVec _ _ (fun k => ?_)
  ext n
  rw [← inner_basisVec n, ContinuousLinearMap.adjoint_inner_right, matrixUnit_apply,
    matrixUnit_apply, inner_smul_left, inner_basisVec, basisVec_apply, basisVec_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, basisVec_apply]
  by_cases h1 : n = j
  · subst h1; by_cases h2 : k = i <;> simp [h2]
  · simp [h1, Ne.symm h1]

private lemma star_matrixUnitSpan {F : H2 →L[ℂ] H2} (hF : F ∈ matrixUnitSpan) :
    star F ∈ matrixUnitSpan := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    rw [ContinuousLinearMap.star_eq_adjoint, matrixUnit_adjoint]
    exact Submodule.subset_span ⟨(j, i), rfl⟩
  · simp
  · intro x y _ _ hx hy; rw [star_add]; exact add_mem hx hy
  · intro c x _ hx; rw [star_smul]; exact Submodule.smul_mem _ (star c) hx

private lemma left_mul_matrixUnitSpan_S {F : H2 →L[ℂ] H2} (hF : F ∈ matrixUnitSpan) :
    S * F ∈ matrixUnitSpan := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    rw [S_mul_matrixUnit]
    exact Submodule.subset_span ⟨(i + 1, j), rfl⟩
  · simp
  · intro x y _ _ hx hy; rw [mul_add]; exact add_mem hx hy
  · intro c x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

private lemma right_mul_matrixUnitSpan_S {F : H2 →L[ℂ] H2} (hF : F ∈ matrixUnitSpan) :
    F * S ∈ matrixUnitSpan := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    cases j with
    | zero => rw [matrixUnit_mul_S_zero]; exact zero_mem _
    | succ j => rw [matrixUnit_mul_S_succ]; exact Submodule.subset_span ⟨(i, j), rfl⟩
  · simp
  · intro x y _ _ hx hy; rw [add_mul]; exact add_mem hx hy
  · intro c x _ hx; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

private lemma mul_matrixUnitSpan_both {A : H2 →L[ℂ] H2} (hA : A ∈ toeplitzStarSubalgebra) :
    (∀ F ∈ matrixUnitSpan, A * F ∈ matrixUnitSpan) ∧
    (∀ F ∈ matrixUnitSpan, F * A ∈ matrixUnitSpan) := by
  induction hA using StarAlgebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.mp hx]
    exact ⟨fun _ hF => left_mul_matrixUnitSpan_S hF, fun _ hF => right_mul_matrixUnitSpan_S hF⟩
  | algebraMap c =>
    refine ⟨fun F hF => ?_, fun F hF => ?_⟩
    · rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact Submodule.smul_mem _ c hF
    · rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
      exact Submodule.smul_mem _ c hF
  | add x y _ _ ihx ihy =>
    refine ⟨fun F hF => ?_, fun F hF => ?_⟩
    · rw [add_mul]; exact add_mem (ihx.1 F hF) (ihy.1 F hF)
    · rw [mul_add]; exact add_mem (ihx.2 F hF) (ihy.2 F hF)
  | mul x y _ _ ihx ihy =>
    refine ⟨fun F hF => ?_, fun F hF => ?_⟩
    · rw [mul_assoc]; exact ihx.1 _ (ihy.1 F hF)
    · rw [← mul_assoc]; exact ihy.2 _ (ihx.2 F hF)
  | star x _ ihx =>
    refine ⟨fun F hF => ?_, fun F hF => ?_⟩
    · have h1 : star x * F = star (star F * x) := by simp [star_mul]
      rw [h1]
      exact star_matrixUnitSpan (ihx.2 _ (star_matrixUnitSpan hF))
    · have h1 : F * star x = star (x * star F) := by simp [star_mul]
      rw [h1]
      exact star_matrixUnitSpan (ihx.1 _ (star_matrixUnitSpan hF))

private lemma comm_S_and_Sstar_mem_matrixUnitSpan {A : H2 →L[ℂ] H2} (hA : A ∈ toeplitzStarSubalgebra) :
    (A * S - S * A ∈ matrixUnitSpan) ∧ (A * Sstar - Sstar * A ∈ matrixUnitSpan) := by
  induction hA using StarAlgebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.mp hx]
    refine ⟨by rw [sub_self]; exact zero_mem _, ?_⟩
    have h : S * Sstar - Sstar * S = -vacuumProj := by
      unfold vacuumProj
      rw [Sstar_mul_S]
      abel
    rw [h]
    have hvp : vacuumProj = matrixUnit 0 0 := by
      unfold matrixUnit
      simp
    rw [hvp]
    exact neg_mem (Submodule.subset_span ⟨(0, 0), rfl⟩)
  | algebraMap c =>
    exact ⟨by rw [Algebra.commutes, sub_self]; exact zero_mem _,
      by rw [Algebra.commutes, sub_self]; exact zero_mem _⟩
  | add x y _ _ ihx ihy =>
    refine ⟨?_, ?_⟩
    · have h : (x + y) * S - S * (x + y) = (x * S - S * x) + (y * S - S * y) := by noncomm_ring
      rw [h]; exact add_mem ihx.1 ihy.1
    · have h : (x + y) * Sstar - Sstar * (x + y) =
          (x * Sstar - Sstar * x) + (y * Sstar - Sstar * y) := by noncomm_ring
      rw [h]; exact add_mem ihx.2 ihy.2
  | mul x y hx hy ihx ihy =>
    refine ⟨?_, ?_⟩
    · have h : (x * y) * S - S * (x * y) = x * (y * S - S * y) + (x * S - S * x) * y := by
        noncomm_ring
      rw [h]
      exact add_mem ((mul_matrixUnitSpan_both hx).1 _ ihy.1) ((mul_matrixUnitSpan_both hy).2 _ ihx.1)
    · have h : (x * y) * Sstar - Sstar * (x * y) =
          x * (y * Sstar - Sstar * y) + (x * Sstar - Sstar * x) * y := by noncomm_ring
      rw [h]
      exact add_mem ((mul_matrixUnitSpan_both hx).1 _ ihy.2) ((mul_matrixUnitSpan_both hy).2 _ ihx.2)
  | star x _ ihx =>
    have hS : star S = Sstar := ContinuousLinearMap.star_eq_adjoint S
    have hSs : star Sstar = S := by rw [← hS, star_star]
    refine ⟨?_, ?_⟩
    · have h : star x * S - S * star x = -star (x * Sstar - Sstar * x) := by
        rw [star_sub, star_mul, star_mul, hSs]
        abel
      rw [h]
      exact neg_mem (star_matrixUnitSpan ihx.2)
    · have h : star x * Sstar - Sstar * star x = -star (x * S - S * x) := by
        rw [star_sub, star_mul, star_mul, hS]
        abel
      rw [h]
      exact neg_mem (star_matrixUnitSpan ihx.1)

private lemma comm_toeplitzStar_mem_matrixUnitSpan {B : H2 →L[ℂ] H2}
    (hB : B ∈ toeplitzStarSubalgebra) :
    ∀ A ∈ toeplitzStarSubalgebra, A * B - B * A ∈ matrixUnitSpan := by
  induction hB using StarAlgebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.mp hx]
    intro A hA
    exact (comm_S_and_Sstar_mem_matrixUnitSpan hA).1
  | algebraMap c =>
    intro A _
    rw [Algebra.commutes, sub_self]
    exact zero_mem _
  | add x y _ _ ihx ihy =>
    intro A hA
    have h : A * (x + y) - (x + y) * A = (A * x - x * A) + (A * y - y * A) := by noncomm_ring
    rw [h]
    exact add_mem (ihx A hA) (ihy A hA)
  | mul x y hx hy ihx ihy =>
    intro A hA
    have h : A * (x * y) - (x * y) * A = (A * x - x * A) * y + x * (A * y - y * A) := by
      noncomm_ring
    rw [h]
    exact add_mem ((mul_matrixUnitSpan_both hy).2 _ (ihx A hA))
      ((mul_matrixUnitSpan_both hx).1 _ (ihy A hA))
  | star x _ ihx =>
    intro A hA
    have h : A * star x - star x * A = -star (star A * x - x * star A) := by
      rw [star_sub, star_mul, star_mul, star_star]
      abel
    rw [h]
    exact neg_mem (star_matrixUnitSpan (ihx (star A) (star_mem hA)))

private lemma comm_toeplitzCStar_mem_compactIdeal (A : H2 →L[ℂ] H2)
    (hA : A ∈ toeplitzCStarAlgebra) (B : H2 →L[ℂ] H2) (hB : B ∈ toeplitzCStarAlgebra) :
    A * B - B * A ∈ compactIdeal := by
  have hcont : Continuous (fun p : (H2 →L[ℂ] H2) × (H2 →L[ℂ] H2) => p.1 * p.2 - p.2 * p.1) :=
    (continuous_fst.mul continuous_snd).sub (continuous_snd.mul continuous_fst)
  have hpair : (A, B) ∈ closure ((toeplitzStarSubalgebra : Set (H2 →L[ℂ] H2)) ×ˢ
      (toeplitzStarSubalgebra : Set (H2 →L[ℂ] H2))) := by
    rw [closure_prod_eq]
    exact ⟨hA, hB⟩
  have himg := image_closure_subset_closure_image hcont ⟨(A, B), hpair, rfl⟩
  refine closure_mono ?_ himg
  rintro _ ⟨⟨X, Y⟩, ⟨hX, hY⟩, rfl⟩
  exact comm_toeplitzStar_mem_matrixUnitSpan hY X hX

end ToeplitzCStar

section AnalyticalToeplitz

private lemma subset_wotClosure (M : Set (H2 →L[ℂ] H2)) : M ⊆ wotClosure M := by
  intro T hT ε hε F
  refine ⟨T, hT, fun p _ => ?_⟩
  simp [hε]

private lemma wotClosure_mono {M N : Set (H2 →L[ℂ] H2)} (h : M ⊆ N) :
    wotClosure M ⊆ wotClosure N := by
  intro T hT ε hε F
  obtain ⟨A, hA, hclose⟩ := hT ε hε F
  exact ⟨A, h hA, hclose⟩

private lemma wotClosure_wotClosure (M : Set (H2 →L[ℂ] H2)) :
    wotClosure (wotClosure M) = wotClosure M := by
  refine Set.Subset.antisymm ?_ (subset_wotClosure _)
  intro T hT ε hε F
  obtain ⟨B, hB, hTB⟩ := hT (ε / 2) (half_pos hε) F
  obtain ⟨A, hA, hBA⟩ := hB (ε / 2) (half_pos hε) F
  refine ⟨A, hA, fun p hp => ?_⟩
  have hsub : @inner ℂ H2 _ p.1 ((T - A) p.2) =
      @inner ℂ H2 _ p.1 ((T - B) p.2) + @inner ℂ H2 _ p.1 ((B - A) p.2) := by
    rw [← inner_add_right, ← clm_add_apply, sub_add_sub_cancel]
  rw [hsub]
  calc ‖@inner ℂ H2 _ p.1 ((T - B) p.2) + @inner ℂ H2 _ p.1 ((B - A) p.2)‖
      ≤ ‖@inner ℂ H2 _ p.1 ((T - B) p.2)‖ + ‖@inner ℂ H2 _ p.1 ((B - A) p.2)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hTB p hp) (hBA p hp)
    _ = ε := add_halves ε

private lemma closure_subset_wotClosure (M : Set (H2 →L[ℂ] H2)) :
    closure M ⊆ wotClosure M := by
  intro T hT ε hε F
  let C : ℝ := 1 + ∑ p ∈ F, ‖p.1‖ * ‖p.2‖
  have hC : 0 < C := by
    have hnn : 0 ≤ ∑ p ∈ F, ‖p.1‖ * ‖p.2‖ :=
      Finset.sum_nonneg (fun p _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    linarith
  rw [Metric.mem_closure_iff] at hT
  obtain ⟨A, hA, hdist⟩ := hT (ε / C) (div_pos hε hC)
  refine ⟨A, hA, fun p hp => ?_⟩
  have hle : ‖p.1‖ * ‖p.2‖ ≤ C := by
    have h1 : ‖p.1‖ * ‖p.2‖ ≤ ∑ q ∈ F, ‖q.1‖ * ‖q.2‖ :=
      Finset.single_le_sum (fun q _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hp
    linarith
  calc ‖@inner ℂ H2 _ p.1 ((T - A) p.2)‖
      ≤ ‖p.1‖ * ‖(T - A) p.2‖ := norm_inner_le_norm _ _
    _ ≤ ‖p.1‖ * (‖T - A‖ * ‖p.2‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm (T - A) p.2) (norm_nonneg _)
    _ = (‖p.1‖ * ‖p.2‖) * ‖T - A‖ := by ring
    _ ≤ C * ‖T - A‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    _ < C * (ε / C) := by
        rw [dist_eq_norm] at hdist
        exact mul_lt_mul_of_pos_left hdist hC
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hC)

private lemma polySubalgebra_subset_toeplitzStar :
    (polySubalgebra : Set (H2 →L[ℂ] H2)) ⊆ (toeplitzStarSubalgebra : Set (H2 →L[ℂ] H2)) := by
  have hsub : polySubalgebra ≤ toeplitzStarSubalgebra.toSubalgebra := by
    rw [polySubalgebra, Algebra.adjoin_le_iff]
    rintro _ rfl
    exact S_mem_toeplitzStar
  exact hsub

private lemma discAlgebra_subset_inter : discAlgebra ⊆ L1 ∩ toeplitzCStarAlgebra := by
  intro T hT
  refine ⟨closure_subset_wotClosure _ hT, closure_mono polySubalgebra_subset_toeplitzStar hT⟩

private lemma wotClosure_discAlgebra : wotClosure discAlgebra = L1 := by
  refine Set.Subset.antisymm ?_ (wotClosure_mono subset_closure)
  calc wotClosure discAlgebra
      ⊆ wotClosure L1 := wotClosure_mono (fun T hT => (discAlgebra_subset_inter hT).1)
    _ = L1 := wotClosure_wotClosure _

private lemma polySubalgebra_comm_S {A : H2 →L[ℂ] H2} (hA : A ∈ polySubalgebra) :
    A * S = S * A := by
  induction hA using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.mp hx]
  | algebraMap c => exact Algebra.commutes c S
  | add x y _ _ ihx ihy => rw [add_mul, mul_add, ihx, ihy]
  | mul x y _ _ ihx ihy => rw [mul_assoc, ihy, ← mul_assoc, ihx, mul_assoc]

private lemma L1_subset_commutant_S : L1 ⊆ commutant {unilateralShift} := by
  intro T hT A hA
  rw [Set.mem_singleton_iff.mp hA]
  suffices hzero : T * S - S * T = 0 by exact sub_eq_zero.mp hzero
  refine op_eq_zero_of_inner _ (fun x y => ?_)
  by_contra hne
  classical
  have hpos : 0 < ‖@inner ℂ H2 _ x ((T * S - S * T) y)‖ := norm_pos_iff.mpr hne
  let F : Finset (H2 × H2) := {(x, S y), (Sstar x, y)}
  obtain ⟨P, hP, hclose⟩ := hT (‖@inner ℂ H2 _ x ((T * S - S * T) y)‖ / 2) (half_pos hpos) F
  have hPS : P * S = S * P := polySubalgebra_comm_S hP
  have hrew : @inner ℂ H2 _ x ((T * S - S * T) y) =
      @inner ℂ H2 _ x ((T - P) (S y)) - @inner ℂ H2 _ (Sstar x) ((T - P) y) := by
    have hadj : @inner ℂ H2 _ (Sstar x) ((T - P) y) = @inner ℂ H2 _ x (S ((T - P) y)) :=
      ContinuousLinearMap.adjoint_inner_left unilateralShift ((T - P) y) x
    rw [hadj]
    have hPeq : P (S y) = S (P y) := by
      change (P * S) y = (S * P) y
      rw [hPS]
    rw [clm_sub_apply, clm_mul_apply, clm_mul_apply, clm_sub_apply, clm_sub_apply,
      map_sub, inner_sub_right, inner_sub_right, inner_sub_right, hPeq]
    ring
  have h1 := hclose (x, S y) (by simp [F])
  have h2 := hclose (Sstar x, y) (by simp [F])
  have hlt : ‖@inner ℂ H2 _ x ((T * S - S * T) y)‖ < ‖@inner ℂ H2 _ x ((T * S - S * T) y)‖ := by
    calc ‖@inner ℂ H2 _ x ((T * S - S * T) y)‖
        = ‖@inner ℂ H2 _ x ((T - P) (S y)) - @inner ℂ H2 _ (Sstar x) ((T - P) y)‖ := by rw [hrew]
      _ ≤ ‖@inner ℂ H2 _ x ((T - P) (S y))‖ + ‖@inner ℂ H2 _ (Sstar x) ((T - P) y)‖ :=
          norm_sub_le _ _
      _ < ‖@inner ℂ H2 _ x ((T * S - S * T) y)‖ / 2 +
          ‖@inner ℂ H2 _ x ((T * S - S * T) y)‖ / 2 := add_lt_add h1 h2
      _ = ‖@inner ℂ H2 _ x ((T * S - S * T) y)‖ := add_halves _
  exact lt_irrefl _ hlt

private lemma comm_S_pow {T : H2 →L[ℂ] H2} (hT : T * S = S * T) (m : ℕ) :
    T * (S ^ m) = (S ^ m) * T := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hT, ← mul_assoc]

private lemma commutant_S_toeplitz {T : H2 →L[ℂ] H2} (hT : T ∈ commutant {unilateralShift})
    (i j : ℕ) :
    (i < j → @inner ℂ H2 _ (basisVec i) (T (basisVec j)) = 0) ∧
    (j ≤ i → @inner ℂ H2 _ (basisVec i) (T (basisVec j)) =
      @inner ℂ H2 _ (basisVec (i - j)) (T (basisVec 0))) := by
  have hS : T * S = S * T := hT S (Set.mem_singleton S)
  have hTj : T (basisVec j) = (S ^ j) (T (basisVec 0)) := by
    have hj : basisVec j = (S ^ j) (basisVec 0) := by rw [shift_pow_basisVec, Nat.zero_add]
    rw [hj]
    change (T * (S ^ j)) (basisVec 0) = ((S ^ j) * T) (basisVec 0)
    rw [comm_S_pow hS j]
  rw [hTj, inner_basisVec, shift_pow_apply, inner_basisVec]
  exact ⟨fun h => if_pos h, fun h => if_neg (Nat.not_lt.mpr h)⟩

private lemma commutant_S_comm {A B : H2 →L[ℂ] H2}
    (hA : A ∈ commutant {unilateralShift}) (hB : B ∈ commutant {unilateralShift}) :
    A * B = B * A := by
  have hAS : A * S = S * A := hA S (Set.mem_singleton S)
  have hBS : B * S = S * B := hB S (Set.mem_singleton S)
  have hcoord : ∀ X Y : H2 →L[ℂ] H2, X ∈ commutant {unilateralShift} →
      ∀ k : ℕ, ((X * Y) (basisVec 0)) k =
        ∑ j ∈ Finset.range (k + 1), (Y (basisVec 0)) j * (X (basisVec 0)) (k - j) := by
    intro X Y hX k
    have htend : Filter.Tendsto
        (fun N => @inner ℂ H2 _ (basisVec k) (X (finTrunc N (Y (basisVec 0)))))
        Filter.atTop (nhds (@inner ℂ H2 _ (basisVec k) (X (Y (basisVec 0))))) := by
      have hc : Continuous (fun z : H2 => @inner ℂ H2 _ (basisVec k) (X z)) :=
        continuous_const.inner X.continuous
      exact hc.continuousAt.tendsto.comp (tendsto_finTrunc (Y (basisVec 0)))
    have hconst : ∀ N : ℕ, k + 1 ≤ N →
        @inner ℂ H2 _ (basisVec k) (X (finTrunc N (Y (basisVec 0)))) =
        ∑ j ∈ Finset.range (k + 1), (Y (basisVec 0)) j * (X (basisVec 0)) (k - j) := by
      intro N hN
      unfold finTrunc
      rw [map_sum, inner_sum]
      have hterm : ∀ j : ℕ,
          @inner ℂ H2 _ (basisVec k) (X ((Y (basisVec 0)) j • basisVec j)) =
          if j ≤ k then (Y (basisVec 0)) j * (X (basisVec 0)) (k - j) else 0 := fun j => by
        rw [map_smul, inner_smul_right]
        by_cases hj : j ≤ k
        · rw [if_pos hj, (commutant_S_toeplitz hX k j).2 hj, inner_basisVec]
        · rw [if_neg hj, (commutant_S_toeplitz hX k j).1 (Nat.lt_of_not_ge hj), mul_zero]
      simp_rw [hterm]
      rw [← Finset.sum_subset (Finset.range_mono hN)]
      · refine Finset.sum_congr rfl (fun j hj => ?_)
        rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      · intro j _ hj
        rw [if_neg (fun hle => hj (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))]
    have htend2 : Filter.Tendsto
        (fun N => @inner ℂ H2 _ (basisVec k) (X (finTrunc N (Y (basisVec 0)))))
        Filter.atTop (nhds (∑ j ∈ Finset.range (k + 1),
          (Y (basisVec 0)) j * (X (basisVec 0)) (k - j))) :=
      tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨k + 1, fun N hN => (hconst N hN).symm⟩)
    rw [← inner_basisVec k]
    exact tendsto_nhds_unique htend htend2
  have h0 : (A * B) (basisVec 0) = (B * A) (basisVec 0) := by
    ext k
    rw [hcoord A B hA k, hcoord B A hB k]
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : k + 1 - 1 - j = k - j := by omega
    have hsub2 : k - (k - j) = j := by omega
    rw [hsub, hsub2, mul_comm]
  refine op_eq_of_basisVec (A * B) (B * A) (fun m => ?_)
  have hm : basisVec m = (S ^ m) (basisVec 0) := by rw [shift_pow_basisVec, Nat.zero_add]
  rw [hm]
  have hAB : (A * B) * (S ^ m) = (S ^ m) * (A * B) := by
    rw [mul_assoc, comm_S_pow hBS m, ← mul_assoc, comm_S_pow hAS m, mul_assoc]
  have hBA : (B * A) * (S ^ m) = (S ^ m) * (B * A) := by
    rw [mul_assoc, comm_S_pow hAS m, ← mul_assoc, comm_S_pow hBS m, mul_assoc]
  calc (A * B) ((S ^ m) (basisVec 0)) = ((A * B) * (S ^ m)) (basisVec 0) := rfl
    _ = ((S ^ m) * (A * B)) (basisVec 0) := by rw [hAB]
    _ = (S ^ m) ((A * B) (basisVec 0)) := rfl
    _ = (S ^ m) ((B * A) (basisVec 0)) := by rw [h0]
    _ = ((S ^ m) * (B * A)) (basisVec 0) := rfl
    _ = ((B * A) * (S ^ m)) (basisVec 0) := by rw [hBA]
    _ = (B * A) ((S ^ m) (basisVec 0)) := rfl

private def diagUnitary (ζ : ℂ) (hζ : ‖ζ‖ = 1) : H2 →L[ℂ] H2 :=
  let hmem : ∀ x : H2, Memℓp (fun n : ℕ => ζ ^ n * x n) 2 := fun x => by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    have hx := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp x.2
    simpa [norm_mul, norm_pow, hζ] using hx
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => ζ ^ n * x n, hmem x⟩
      map_add' := fun x y => by ext n; exact mul_add (ζ ^ n) (x n) (y n)
      map_smul' := fun c x => by
        ext n
        change ζ ^ n * (c * x n) = c * (ζ ^ n * x n)
        exact mul_left_comm (ζ ^ n) c (x n) }
    1
    (fun x => by
      rw [one_mul]
      have hnorm : ‖(⟨fun n => ζ ^ n * x n, hmem x⟩ : H2)‖ = ‖x‖ := by
        rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
        congr 1
        congr 1
        ext n
        simp [hζ]
      exact hnorm.le)

private lemma diagUnitary_norm (ζ : ℂ) (hζ : ‖ζ‖ = 1) (x : H2) :
    ‖diagUnitary ζ hζ x‖ = ‖x‖ := by
  have hsq : ‖diagUnitary ζ hζ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
    congr 1
    ext n
    change ‖ζ ^ n * x n‖ ^ 2 = ‖x n‖ ^ 2
    simp [hζ]
  nlinarith [norm_nonneg (diagUnitary ζ hζ x), norm_nonneg x]

private lemma diagUnitary_basisVec (ζ : ℂ) (hζ : ‖ζ‖ = 1) (k : ℕ) :
    diagUnitary ζ hζ (basisVec k) = (ζ ^ k) • basisVec k := by
  ext n
  change ζ ^ n * (basisVec k) n = (ζ ^ k) * (basisVec k) n
  rw [basisVec_apply]
  split_ifs with h
  · subst h; ring
  · simp

private def cesaroPoly (T : H2 →L[ℂ] H2) (N : ℕ) : H2 →L[ℂ] H2 :=
  ∑ k ∈ Finset.range N, ((1 - (k : ℂ) / (N : ℂ)) * (T (basisVec 0)) k) • (S ^ k)

private lemma cesaroPoly_mem_polySubalgebra (T : H2 →L[ℂ] H2) (N : ℕ) :
    cesaroPoly T N ∈ polySubalgebra := by
  unfold cesaroPoly
  refine sum_mem (fun k _ => ?_)
  exact Subalgebra.smul_mem _ (pow_mem (Algebra.subset_adjoin (Set.mem_singleton S)) k) _

private lemma root_of_unity_norm (M : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))‖ = 1 := by
  have hre : (2 * Real.pi * Complex.I / (M : ℂ)).re = 0 := by
    rw [div_eq_mul_inv]
    simp [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  rw [Complex.norm_exp, hre, Real.exp_zero]

private lemma root_of_unity_orthog (M : ℕ) (hM : 0 < M) (a b : ℕ) (ha : a < M) (hb : b < M) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))
    ∑ m ∈ Finset.range M, (ω ^ (m * a)) * star (ω ^ (m * b)) =
      if a = b then (M : ℂ) else 0 := by
  intro ω
  have hω_norm : ‖ω‖ = 1 := root_of_unity_norm M
  have hω_ne : ω ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hω_norm
    norm_num at hω_norm
  have hω_star : star ω = ω⁻¹ := by
    have hmul : ω * star ω = 1 := by
      rw [Complex.star_def, Complex.mul_conj', hω_norm]
      norm_num
    exact eq_inv_of_mul_eq_one_right hmul
  have hωM : ω ^ M = 1 := by
    rw [← Complex.exp_nat_mul]
    have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
    have harg : (M : ℂ) * (2 * Real.pi * Complex.I / (M : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp [hMne]
    rw [harg, Complex.exp_two_pi_mul_I]
  let z : ℂ := ω ^ a * (ω ^ b)⁻¹
  have hterm : ∀ m : ℕ, (ω ^ (m * a)) * star (ω ^ (m * b)) = z ^ m := fun m => by
    dsimp only [z]
    rw [star_pow, hω_star, inv_pow, mul_pow, inv_pow, ← pow_mul, ← pow_mul,
      mul_comm a m, mul_comm b m]
  simp_rw [hterm]
  by_cases hab : a = b
  · subst hab
    have hz1 : z = 1 := mul_inv_cancel₀ (pow_ne_zero a hω_ne)
    simp [hz1]
  · rw [if_neg hab]
    have hzM : z ^ M = 1 := by
      dsimp only [z]
      rw [mul_pow, inv_pow, ← pow_mul, mul_comm a M, pow_mul, hωM, one_pow,
        ← pow_mul, mul_comm b M, pow_mul, hωM, one_pow, inv_one, mul_one]
    have hz_ne : z ≠ 1 := by
      intro hz1
      have heq : ω ^ a = ω ^ b := by
        have h1 := congr_arg (· * ω ^ b) hz1
        dsimp only [z] at h1
        rw [inv_mul_cancel_right₀ (pow_ne_zero b hω_ne), one_mul] at h1
        exact h1
      have hdiff : ∃ d : ℕ, 0 < d ∧ d < M ∧ ω ^ d = 1 := by
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · refine ⟨b - a, by omega, by omega, ?_⟩
          have hba : ω ^ (b - a) * ω ^ a = ω ^ b := by
            rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlt)]
          rw [← heq] at hba
          exact mul_right_cancel₀ (pow_ne_zero a hω_ne) (by simpa using hba)
        · refine ⟨a - b, by omega, by omega, ?_⟩
          have hab' : ω ^ (a - b) * ω ^ b = ω ^ a := by
            rw [← pow_add, Nat.sub_add_cancel (le_of_lt hgt)]
          rw [heq] at hab'
          exact mul_right_cancel₀ (pow_ne_zero b hω_ne) (by simpa using hab')
      rcases hdiff with ⟨d, hd0, hdM, hωd⟩
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at hωd
      rcases hωd with ⟨k, hk⟩
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        apply mul_ne_zero
        · apply mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos))
        · exact Complex.I_ne_zero
      have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
      have hrat : ((d : ℂ) / (M : ℂ)) = (k : ℂ) := by
        apply mul_right_cancel₀ hpi
        calc ((d : ℂ) / (M : ℂ)) * (2 * Real.pi * Complex.I)
            = (d : ℂ) * (2 * Real.pi * Complex.I / (M : ℂ)) := by ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
      have hreal : (d : ℝ) = (k : ℝ) * (M : ℝ) := by
        have h1 : (d : ℂ) = (k : ℂ) * (M : ℂ) := by
          rw [← hrat, div_mul_cancel₀ _ hMne]
        have h2 := congr_arg Complex.re h1
        simpa using h2
      have hk_gt : (0 : ℝ) < (k : ℝ) := by
        have hd0' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd0
        have hM0' : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
        nlinarith
      have hk_lt : (k : ℝ) < 1 := by
        have hdM' : (d : ℝ) < (M : ℝ) := Nat.cast_lt.mpr hdM
        have hM0' : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
        nlinarith
      have hk1 : (1 : ℤ) ≤ k := by
        have : (0 : ℤ) < k := by exact_mod_cast hk_gt
        omega
      have hk0 : k < 1 := by exact_mod_cast hk_lt
      omega
    rw [geom_sum_eq hz_ne, hzM, sub_self, zero_div]

private lemma cesaroPoly_basis_inner (T : H2 →L[ℂ] H2) (N i j : ℕ) :
    @inner ℂ H2 _ (basisVec i) (cesaroPoly T N (basisVec j)) =
      if j ≤ i ∧ i - j < N then
        (1 - ((i - j : ℕ) : ℂ) / (N : ℂ)) * (T (basisVec 0)) (i - j)
      else 0 := by
  unfold cesaroPoly
  rw [FunLike.coe_sum, Finset.sum_apply, inner_sum]
  by_cases hji : j ≤ i
  · have hterm : ∀ k ∈ Finset.range N,
        @inner ℂ H2 _ (basisVec i)
          ((((1 - (k : ℂ) / (N : ℂ)) * (T (basisVec 0)) k) • (S ^ k)) (basisVec j)) =
        if k = i - j then (1 - (k : ℂ) / (N : ℂ)) * (T (basisVec 0)) k else 0 := by
      intro k _
      rw [clm_smul_apply, inner_smul_right, shift_pow_basisVec, inner_basisVec, basisVec_apply]
      by_cases hk : k = i - j
      · have heq : i = j + k := by omega
        rw [if_pos hk, if_pos heq, mul_one]
      · have hne : i ≠ j + k := by omega
        rw [if_neg hk, if_neg hne, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range N) (i - j)]
    by_cases hlt : i - j < N
    · rw [if_pos (Finset.mem_range.mpr hlt), if_pos ⟨hji, hlt⟩]
    · rw [if_neg (by simpa [Finset.mem_range] using hlt), if_neg (by tauto)]
  · rw [if_neg (fun h => hji h.1)]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [clm_smul_apply, inner_smul_right, shift_pow_basisVec, inner_basisVec, basisVec_apply,
      if_neg (by omega), mul_zero]

private lemma fejer_weight_sum (N L : ℕ) (hN : 0 < N) :
    let M : ℕ := N + L + 1
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))
    ∑ m ∈ Finset.range M,
      ((1 / ((M : ℝ) * (N : ℝ))) * ‖∑ r ∈ Finset.range N, ω ^ (m * r)‖ ^ 2) = 1 := by
  intro M ω
  have hM : 0 < M := by omega
  have hC : (∑ m ∈ Finset.range M,
      (((1 / ((M : ℝ) * (N : ℝ))) * ‖∑ r ∈ Finset.range N, ω ^ (m * r)‖ ^ 2 : ℝ) : ℂ)) = 1 := by
    have hterm : ∀ m : ℕ,
        (((1 / ((M : ℝ) * (N : ℝ))) * ‖∑ r ∈ Finset.range N, ω ^ (m * r)‖ ^ 2 : ℝ) : ℂ) =
        (1 / ((M : ℂ) * (N : ℂ))) *
        ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N, (ω ^ (m * r)) * star (ω ^ (m * s)) := fun m => by
      push_cast
      congr 1
      have hsq : ((‖∑ r ∈ Finset.range N, ω ^ (m * r)‖ : ℂ) ^ 2) =
          (∑ r ∈ Finset.range N, ω ^ (m * r)) * star (∑ s ∈ Finset.range N, ω ^ (m * s)) := by
        rw [← Complex.mul_conj', Complex.star_def]
      rw [hsq, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Finset.mul_sum]
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap :
        (∑ r ∈ Finset.range N, ∑ m ∈ Finset.range M, ∑ s ∈ Finset.range N,
          (ω ^ (m * r)) * star (ω ^ (m * s))) =
        ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N,
          ∑ m ∈ Finset.range M, (ω ^ (m * r)) * star (ω ^ (m * s)) :=
      Finset.sum_congr rfl (fun r _ => Finset.sum_comm)
    rw [hswap]
    have hinner_sum :
        (∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N,
          ∑ m ∈ Finset.range M, (ω ^ (m * r)) * star (ω ^ (m * s))) =
        (M : ℂ) * (N : ℂ) := by
      have h1 : ∀ r ∈ Finset.range N, ∀ s ∈ Finset.range N,
          (∑ m ∈ Finset.range M, (ω ^ (m * r)) * star (ω ^ (m * s))) =
          if r = s then (M : ℂ) else 0 := fun r hr s hs =>
        root_of_unity_orthog M hM r s
          (by have := Finset.mem_range.mp hr; omega)
          (by have := Finset.mem_range.mp hs; omega)
      calc (∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N,
            ∑ m ∈ Finset.range M, (ω ^ (m * r)) * star (ω ^ (m * s)))
          = ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N, if r = s then (M : ℂ) else 0 :=
            Finset.sum_congr rfl (fun r hr => Finset.sum_congr rfl (fun s hs => h1 r hr s hs))
        _ = ∑ r ∈ Finset.range N, (M : ℂ) := by
            refine Finset.sum_congr rfl (fun r hr => ?_)
            rw [Finset.sum_ite_eq (Finset.range N) r, if_pos hr]
        _ = (M : ℂ) * (N : ℂ) := by simp [mul_comm]
    rw [hinner_sum]
    have hMN : (M : ℂ) * (N : ℂ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM))
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN))
    exact one_div_mul_cancel hMN
  exact_mod_cast hC

private lemma cesaroPoly_inner_trunc {T : H2 →L[ℂ] H2} (hT : T ∈ commutant {unilateralShift})
    (N L : ℕ) (hN : 0 < N) (x y : H2) :
    ‖@inner ℂ H2 _ (finTrunc L x) (cesaroPoly T N (finTrunc L y))‖ ≤ ‖T‖ * ‖x‖ * ‖y‖ := by
  let M : ℕ := N + L + 1
  have hM : 0 < M := by omega
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))
  have hω_norm : ‖ω‖ = 1 := root_of_unity_norm M
  have hωm_norm : ∀ m : ℕ, ‖ω ^ m‖ = 1 := fun m => by rw [norm_pow, hω_norm, one_pow]
  let w : ℕ → ℝ := fun m =>
    (1 / ((M : ℝ) * (N : ℝ))) * ‖∑ r ∈ Finset.range N, ω ^ (m * r)‖ ^ 2
  have hw_nonneg : ∀ m : ℕ, 0 ≤ w m := fun m => by dsimp only [w]; positivity
  have hw_complex : ∀ m : ℕ, (w m : ℂ) =
      (1 / ((M : ℂ) * (N : ℂ))) *
      ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N, (ω ^ (m * r)) * star (ω ^ (m * s)) := fun m => by
    dsimp only [w]
    push_cast
    congr 1
    have hsq : ((‖∑ r ∈ Finset.range N, ω ^ (m * r)‖ : ℂ) ^ 2) =
        (∑ r ∈ Finset.range N, ω ^ (m * r)) * star (∑ s ∈ Finset.range N, ω ^ (m * s)) := by
      rw [← Complex.mul_conj', Complex.star_def]
    rw [hsq, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.mul_sum]
  have hsum_w : ∑ m ∈ Finset.range M, w m = 1 := fejer_weight_sum N L hN
  have hbasis_id : ∀ i ∈ Finset.range L, ∀ j ∈ Finset.range L,
      @inner ℂ H2 _ (basisVec i) (cesaroPoly T N (basisVec j)) =
      ∑ m ∈ Finset.range M, (w m : ℂ) *
        @inner ℂ H2 _ (diagUnitary (ω ^ m) (hωm_norm m) (basisVec i))
          (T (diagUnitary (ω ^ m) (hωm_norm m) (basisVec j))) := by
    intro i hi j hj
    have hiL : i < L := Finset.mem_range.mp hi
    have hjL : j < L := Finset.mem_range.mp hj
    have hdiag : ∀ m : ℕ,
        @inner ℂ H2 _ (diagUnitary (ω ^ m) (hωm_norm m) (basisVec i))
          (T (diagUnitary (ω ^ m) (hωm_norm m) (basisVec j))) =
        (star (ω ^ (m * i)) * (ω ^ (m * j))) * @inner ℂ H2 _ (basisVec i) (T (basisVec j)) := by
      intro m
      rw [diagUnitary_basisVec, diagUnitary_basisVec, map_smul, inner_smul_left,
        inner_smul_right, ← pow_mul, ← pow_mul]
      change (starRingEnd ℂ (ω ^ (m * i))) * (ω ^ (m * j) * @inner ℂ H2 _ (basisVec i) (T (basisVec j))) = _
      rw [← Complex.star_def]
      ring
    have hdiag' : ∀ m : ℕ,
        (w m : ℂ) * @inner ℂ H2 _ (diagUnitary (ω ^ m) (hωm_norm m) (basisVec i))
          (T (diagUnitary (ω ^ m) (hωm_norm m) (basisVec j))) =
        ((w m : ℂ) * (star (ω ^ (m * i)) * (ω ^ (m * j)))) *
          @inner ℂ H2 _ (basisVec i) (T (basisVec j)) := fun m => by
      rw [hdiag m]
      ring
    simp_rw [hdiag']
    rw [← Finset.sum_mul]
    rw [cesaroPoly_basis_inner]
    by_cases hij : i < j
    · rw [(commutant_S_toeplitz hT i j).1 hij, mul_zero, if_neg (by omega)]
    · have hji : j ≤ i := Nat.le_of_not_lt hij
      rw [(commutant_S_toeplitz hT i j).2 hji, inner_basisVec]
      have hcoeff :
          (∑ m ∈ Finset.range M, (w m : ℂ) * (star (ω ^ (m * i)) * ω ^ (m * j))) =
          if i - j < N then 1 - ((i - j : ℕ) : ℂ) / (N : ℂ) else 0 := by
        simp_rw [hw_complex]
        have hfac :
            (∑ m ∈ Finset.range M,
              (1 / ((M : ℂ) * (N : ℂ)) *
                ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N, (ω ^ (m * r)) * star (ω ^ (m * s))) *
              (star (ω ^ (m * i)) * ω ^ (m * j))) =
            (1 / ((M : ℂ) * (N : ℂ))) *
            ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N,
              ∑ m ∈ Finset.range M, (ω ^ (m * (r + j))) * star (ω ^ (m * (s + i))) := by
          simp_rw [mul_assoc]
          rw [← Finset.mul_sum]
          congr 1
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun s _ => ?_)
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [mul_add, mul_add, pow_add, pow_add, star_mul']
          ring
        rw [hfac]
        have horth : ∀ r ∈ Finset.range N, ∀ s ∈ Finset.range N,
            (∑ m ∈ Finset.range M, (ω ^ (m * (r + j))) * star (ω ^ (m * (s + i)))) =
            if r + j = s + i then (M : ℂ) else 0 := fun r hr s hs =>
          root_of_unity_orthog M hM (r + j) (s + i)
            (by have := Finset.mem_range.mp hr; omega)
            (by have := Finset.mem_range.mp hs; omega)
        rw [Finset.sum_congr rfl (fun r hr => Finset.sum_congr rfl (fun s hs => horth r hr s hs))]
        have hcount :
            (∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N, if r + j = s + i then (M : ℂ) else 0) =
            (if i - j < N then ((N - (i - j) : ℕ) : ℂ) else 0) * (M : ℂ) := by
          have hinner_s : ∀ r ∈ Finset.range N,
              (∑ s ∈ Finset.range N, if r + j = s + i then (M : ℂ) else 0) =
              if i - j ≤ r then (M : ℂ) else 0 := by
            intro r hr
            have hrN : r < N := Finset.mem_range.mp hr
            by_cases hle : i - j ≤ r
            · rw [if_pos hle]
              rw [Finset.sum_eq_single (r - (i - j))]
              · rw [if_pos (by omega)]
              · intro s _ hs; rw [if_neg (by omega)]
              · intro hmem
                exfalso
                exact hmem (Finset.mem_range.mpr (by omega))
            · rw [if_neg hle]
              refine Finset.sum_eq_zero (fun s _ => if_neg (by omega))
          rw [Finset.sum_congr rfl hinner_s]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 1
          have hcard : (Finset.filter (fun r => i - j ≤ r) (Finset.range N)).card =
              if i - j < N then N - (i - j) else 0 := by
            by_cases hlt : i - j < N
            · rw [if_pos hlt]
              have heq : Finset.filter (fun r => i - j ≤ r) (Finset.range N) =
                  Finset.Ico (i - j) N := by
                ext r; simp [Finset.mem_Ico, and_comm]
              rw [heq, Nat.card_Ico]
            · rw [if_neg hlt]
              have heq : Finset.filter (fun r => i - j ≤ r) (Finset.range N) = ∅ := by
                ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty,
                  iff_false, not_and]; omega
              rw [heq, Finset.card_empty]
          rw [hcard]
          split_ifs <;> simp
        rw [hcount]
        have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
        have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
        split_ifs with hlt
        · rw [Nat.cast_sub (le_of_lt hlt)]
          field_simp [hMne, hNne]
        · simp
      rw [hcoeff]
      by_cases hlt : i - j < N
      · rw [if_pos ⟨hji, hlt⟩, if_pos hlt]
      · rw [if_neg (by tauto), if_neg hlt, zero_mul]
  have havg :
      @inner ℂ H2 _ (finTrunc L x) (cesaroPoly T N (finTrunc L y)) =
      ∑ m ∈ Finset.range M, (w m : ℂ) *
        @inner ℂ H2 _ (diagUnitary (ω ^ m) (hωm_norm m) (finTrunc L x))
          (T (diagUnitary (ω ^ m) (hωm_norm m) (finTrunc L y))) := by
    unfold finTrunc
    simp_rw [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    calc (∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
          starRingEnd ℂ (x i) * (y j * @inner ℂ H2 _ (basisVec i) (cesaroPoly T N (basisVec j))))
        = ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
            ∑ m ∈ Finset.range M, (w m : ℂ) *
              (starRingEnd ℂ (x i) * (y j *
                @inner ℂ H2 _ (diagUnitary (ω ^ m) (hωm_norm m) (basisVec i))
                  (T (diagUnitary (ω ^ m) (hωm_norm m) (basisVec j))))) := by
          refine Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => ?_))
          rw [hbasis_id i hi j hj, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun m _ => by ring)
      _ = ∑ m ∈ Finset.range M, (w m : ℂ) *
            ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
              starRingEnd ℂ (x i) * (y j *
                @inner ℂ H2 _ (diagUnitary (ω ^ m) (hωm_norm m) (basisVec i))
                  (T (diagUnitary (ω ^ m) (hωm_norm m) (basisVec j)))) := by
          have hswap : ∀ i ∈ Finset.range L,
              (∑ j ∈ Finset.range L, ∑ m ∈ Finset.range M, (w m : ℂ) *
                (starRingEnd ℂ (x i) * (y j *
                  @inner ℂ H2 _ (diagUnitary (ω ^ m) (hωm_norm m) (basisVec i))
                    (T (diagUnitary (ω ^ m) (hωm_norm m) (basisVec j)))))) =
              ∑ m ∈ Finset.range M, ∑ j ∈ Finset.range L, (w m : ℂ) *
                (starRingEnd ℂ (x i) * (y j *
                  @inner ℂ H2 _ (diagUnitary (ω ^ m) (hωm_norm m) (basisVec i))
                    (T (diagUnitary (ω ^ m) (hωm_norm m) (basisVec j))))) :=
            fun _ _ => Finset.sum_comm
          rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
          refine Finset.sum_congr rfl (fun m _ => ?_)
          simp_rw [← Finset.mul_sum]
  rw [havg]
  calc ‖∑ m ∈ Finset.range M, (w m : ℂ) *
          @inner ℂ H2 _ (diagUnitary (ω ^ m) (hωm_norm m) (finTrunc L x))
            (T (diagUnitary (ω ^ m) (hωm_norm m) (finTrunc L y)))‖
      ≤ ∑ m ∈ Finset.range M, ‖(w m : ℂ) *
          @inner ℂ H2 _ (diagUnitary (ω ^ m) (hωm_norm m) (finTrunc L x))
            (T (diagUnitary (ω ^ m) (hωm_norm m) (finTrunc L y)))‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.range M, w m * (‖T‖ * ‖x‖ * ‖y‖) := by
        refine Finset.sum_le_sum (fun m _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nonneg m)]
        refine mul_le_mul_of_nonneg_left ?_ (hw_nonneg m)
        calc ‖@inner ℂ H2 _ (diagUnitary (ω ^ m) (hωm_norm m) (finTrunc L x))
                (T (diagUnitary (ω ^ m) (hωm_norm m) (finTrunc L y)))‖
            ≤ ‖diagUnitary (ω ^ m) (hωm_norm m) (finTrunc L x)‖ *
              ‖T (diagUnitary (ω ^ m) (hωm_norm m) (finTrunc L y))‖ := norm_inner_le_norm _ _
          _ ≤ ‖finTrunc L x‖ * (‖T‖ * ‖diagUnitary (ω ^ m) (hωm_norm m) (finTrunc L y)‖) := by
              rw [diagUnitary_norm]
              exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm T _) (norm_nonneg _)
          _ = ‖T‖ * ‖finTrunc L x‖ * ‖finTrunc L y‖ := by
              rw [diagUnitary_norm]; ring
          _ ≤ ‖T‖ * ‖x‖ * ‖y‖ := by
              have hxL := finTrunc_norm_le L x
              have hyL := finTrunc_norm_le L y
              exact mul_le_mul (mul_le_mul_of_nonneg_left hxL (norm_nonneg T)) hyL
                (norm_nonneg _) (mul_nonneg (norm_nonneg T) (norm_nonneg x))
    _ = (∑ m ∈ Finset.range M, w m) * (‖T‖ * ‖x‖ * ‖y‖) := by rw [← Finset.sum_mul]
    _ = ‖T‖ * ‖x‖ * ‖y‖ := by rw [hsum_w, one_mul]

private lemma cesaroPoly_opNorm_le {T : H2 →L[ℂ] H2} (hT : T ∈ commutant {unilateralShift})
    (N : ℕ) (hN : 0 < N) : ‖cesaroPoly T N‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) (fun y => ?_)
  have hinner_all : ∀ x : H2, ‖@inner ℂ H2 _ x (cesaroPoly T N y)‖ ≤ ‖T‖ * ‖x‖ * ‖y‖ := by
    intro x
    have htend : Filter.Tendsto
        (fun L => ‖@inner ℂ H2 _ (finTrunc L x) (cesaroPoly T N (finTrunc L y))‖)
        Filter.atTop (nhds ‖@inner ℂ H2 _ x (cesaroPoly T N y)‖) :=
      ((tendsto_finTrunc x).inner
        ((cesaroPoly T N).continuous.continuousAt.tendsto.comp (tendsto_finTrunc y))).norm
    exact le_of_tendsto htend (Filter.Eventually.of_forall (fun L => cesaroPoly_inner_trunc hT N L hN x y))
  have hself := hinner_all (cesaroPoly T N y)
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)] at hself
  by_cases hz : ‖cesaroPoly T N y‖ = 0
  · rw [hz]; exact mul_nonneg (norm_nonneg T) (norm_nonneg y)
  · have hpos : 0 < ‖cesaroPoly T N y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    nlinarith

private lemma cesaroPoly_tendsto_basis {T : H2 →L[ℂ] H2} (hT : T ∈ commutant {unilateralShift})
    (i j : ℕ) :
    Filter.Tendsto (fun N => @inner ℂ H2 _ (basisVec i) ((T - cesaroPoly T N) (basisVec j)))
      Filter.atTop (nhds 0) := by
  by_cases hij : i < j
  · have h0 : ∀ N : ℕ, @inner ℂ H2 _ (basisVec i) ((T - cesaroPoly T N) (basisVec j)) = 0 := by
      intro N
      rw [clm_sub_apply, inner_sub_right, (commutant_S_toeplitz hT i j).1 hij,
        cesaroPoly_basis_inner, if_neg (by omega), sub_zero]
    simp only [h0]
    exact tendsto_const_nhds
  · have hji : j ≤ i := Nat.le_of_not_lt hij
    have hval : ∀ N : ℕ, i - j < N →
        @inner ℂ H2 _ (basisVec i) ((T - cesaroPoly T N) (basisVec j)) =
        (((i - j : ℕ) : ℂ) / (N : ℂ)) * (T (basisVec 0)) (i - j) := by
      intro N hlt
      rw [clm_sub_apply, inner_sub_right, (commutant_S_toeplitz hT i j).2 hji, inner_basisVec,
        cesaroPoly_basis_inner, if_pos ⟨hji, hlt⟩]
      ring
    have hdiv : Filter.Tendsto
        (fun N : ℕ => (((i - j : ℕ) : ℂ) / (N : ℂ)) * (T (basisVec 0)) (i - j))
        Filter.atTop (nhds 0) := by
      have hnat : Filter.Tendsto (fun N : ℕ => ((N : ℂ))⁻¹) Filter.atTop (nhds 0) := by
        rw [Metric.tendsto_atTop]
        intro δ hδ
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
        refine ⟨max N₀ 1, fun N hN => ?_⟩
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        have hNgt : 1 / δ < (N : ℝ) :=
          lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hN))
        rw [dist_zero_right, norm_inv, Complex.norm_natCast]
        rw [inv_lt_comm₀ hNpos hδ]
        simpa [one_div] using hNgt
      have h1 : Filter.Tendsto
          (fun N : ℕ => (((i - j : ℕ) : ℂ) * (N : ℂ)⁻¹) * (T (basisVec 0)) (i - j))
          Filter.atTop (nhds ((((i - j : ℕ) : ℂ) * 0) * (T (basisVec 0)) (i - j))) :=
        (tendsto_const_nhds.mul hnat).mul tendsto_const_nhds
      simpa [div_eq_mul_inv] using h1
    exact hdiv.congr' (Filter.eventually_atTop.mpr ⟨i - j + 1, fun N hN => (hval N (by omega)).symm⟩)

private lemma cesaroPoly_tendsto_inner {T : H2 →L[ℂ] H2} (hT : T ∈ commutant {unilateralShift})
    (x y : H2) :
    Filter.Tendsto (fun N => @inner ℂ H2 _ x ((T - cesaroPoly T N) y))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set B : ℝ := 2 * ‖T‖ + 1
  have hB : 0 < B := by have := norm_nonneg T; linarith
  have hB1 : 0 < 3 * B * (‖y‖ + 1) := by positivity
  have hB2 : 0 < 3 * B * (‖x‖ + 1) := by positivity
  obtain ⟨Lx, hLx⟩ := Metric.tendsto_atTop.mp (tendsto_finTrunc x) (δ / (3 * B * (‖y‖ + 1)))
    (div_pos hδ hB1)
  obtain ⟨Ly, hLy⟩ := Metric.tendsto_atTop.mp (tendsto_finTrunc y) (δ / (3 * B * (‖x‖ + 1)))
    (div_pos hδ hB2)
  set L : ℕ := max Lx Ly
  have hdx : ‖x - finTrunc L x‖ < δ / (3 * B * (‖y‖ + 1)) := by
    have h1 := hLx L (le_max_left _ _)
    rwa [dist_comm, dist_eq_norm] at h1
  have hdy : ‖y - finTrunc L y‖ < δ / (3 * B * (‖x‖ + 1)) := by
    have h1 := hLy L (le_max_right _ _)
    rwa [dist_comm, dist_eq_norm] at h1
  have htr_tendsto : Filter.Tendsto
      (fun N => @inner ℂ H2 _ (finTrunc L x) ((T - cesaroPoly T N) (finTrunc L y)))
      Filter.atTop (nhds 0) := by
    unfold finTrunc
    simp_rw [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    have h0 : (0 : ℂ) = ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
        starRingEnd ℂ (x i) * (y j * 0) := by simp
    rw [h0]
    refine tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ => ?_))
    exact tendsto_const_nhds.mul (tendsto_const_nhds.mul (cesaroPoly_tendsto_basis hT i j))
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htr_tendsto (δ / 3) (by linarith)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hNpos : 0 < N := by omega
  have hDnorm : ‖T - cesaroPoly T N‖ ≤ B := by
    have hle1 : ‖T - cesaroPoly T N‖ ≤ ‖T‖ + ‖cesaroPoly T N‖ := norm_sub_le _ _
    have hle2 : ‖cesaroPoly T N‖ ≤ ‖T‖ := cesaroPoly_opNorm_le hT N hNpos
    linarith
  have hsplit : @inner ℂ H2 _ x ((T - cesaroPoly T N) y) =
      @inner ℂ H2 _ (x - finTrunc L x) ((T - cesaroPoly T N) y) +
      @inner ℂ H2 _ (finTrunc L x) ((T - cesaroPoly T N) (y - finTrunc L y)) +
      @inner ℂ H2 _ (finTrunc L x) ((T - cesaroPoly T N) (finTrunc L y)) := by
    simp only [inner_sub_left, map_sub, inner_sub_right]
    ring
  rw [dist_zero_right, hsplit]
  have h1 : ‖@inner ℂ H2 _ (x - finTrunc L x) ((T - cesaroPoly T N) y)‖ < δ / 3 := by
    have ha : ‖@inner ℂ H2 _ (x - finTrunc L x) ((T - cesaroPoly T N) y)‖ ≤
        ‖x - finTrunc L x‖ * ‖(T - cesaroPoly T N) y‖ := norm_inner_le_norm _ _
    have hb : ‖(T - cesaroPoly T N) y‖ ≤ B * (‖y‖ + 1) := by
      have hle := ContinuousLinearMap.le_opNorm (T - cesaroPoly T N) y
      have hmul : ‖T - cesaroPoly T N‖ * ‖y‖ ≤ B * (‖y‖ + 1) :=
        mul_le_mul hDnorm (by linarith) (norm_nonneg y) (le_of_lt hB)
      linarith
    have hc : ‖x - finTrunc L x‖ * (B * (‖y‖ + 1)) < δ / 3 := by
      have hBne : B ≠ 0 := ne_of_gt hB
      have hyne : ‖y‖ + 1 ≠ 0 := by positivity
      have hpos' : 0 < B * (‖y‖ + 1) := by positivity
      calc ‖x - finTrunc L x‖ * (B * (‖y‖ + 1))
          < (δ / (3 * B * (‖y‖ + 1))) * (B * (‖y‖ + 1)) := mul_lt_mul_of_pos_right hdx hpos'
        _ = δ / 3 := by field_simp [hBne, hyne]
    calc ‖@inner ℂ H2 _ (x - finTrunc L x) ((T - cesaroPoly T N) y)‖
        ≤ ‖x - finTrunc L x‖ * ‖(T - cesaroPoly T N) y‖ := ha
      _ ≤ ‖x - finTrunc L x‖ * (B * (‖y‖ + 1)) :=
          mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ < δ / 3 := hc
  have h2 : ‖@inner ℂ H2 _ (finTrunc L x) ((T - cesaroPoly T N) (y - finTrunc L y))‖ < δ / 3 := by
    have ha : ‖@inner ℂ H2 _ (finTrunc L x) ((T - cesaroPoly T N) (y - finTrunc L y))‖ ≤
        ‖finTrunc L x‖ * ‖(T - cesaroPoly T N) (y - finTrunc L y)‖ := norm_inner_le_norm _ _
    have hb : ‖finTrunc L x‖ ≤ ‖x‖ + 1 := by linarith [finTrunc_norm_le L x]
    have hc : ‖(T - cesaroPoly T N) (y - finTrunc L y)‖ ≤ B * ‖y - finTrunc L y‖ := by
      have hle := ContinuousLinearMap.le_opNorm (T - cesaroPoly T N) (y - finTrunc L y)
      have hmul := mul_le_mul_of_nonneg_right hDnorm (norm_nonneg (y - finTrunc L y))
      linarith
    have hd : (B * (‖x‖ + 1)) * ‖y - finTrunc L y‖ < δ / 3 := by
      have hBne : B ≠ 0 := ne_of_gt hB
      have hxne : ‖x‖ + 1 ≠ 0 := by positivity
      have hpos' : 0 < B * (‖x‖ + 1) := by positivity
      calc (B * (‖x‖ + 1)) * ‖y - finTrunc L y‖
          < (B * (‖x‖ + 1)) * (δ / (3 * B * (‖x‖ + 1))) := mul_lt_mul_of_pos_left hdy hpos'
        _ = δ / 3 := by field_simp [hBne, hxne]
    calc ‖@inner ℂ H2 _ (finTrunc L x) ((T - cesaroPoly T N) (y - finTrunc L y))‖
        ≤ ‖finTrunc L x‖ * ‖(T - cesaroPoly T N) (y - finTrunc L y)‖ := ha
      _ ≤ (‖x‖ + 1) * (B * ‖y - finTrunc L y‖) :=
          mul_le_mul hb hc (norm_nonneg _) (by positivity)
      _ = (B * (‖x‖ + 1)) * ‖y - finTrunc L y‖ := by ring
      _ < δ / 3 := hd
  have h3 : ‖@inner ℂ H2 _ (finTrunc L x) ((T - cesaroPoly T N) (finTrunc L y))‖ < δ / 3 := by
    have ht := hN₀ N (le_trans (le_max_left _ _) hN)
    rwa [dist_zero_right] at ht
  have htri1 := norm_add_le
    (@inner ℂ H2 _ (x - finTrunc L x) ((T - cesaroPoly T N) y) +
      @inner ℂ H2 _ (finTrunc L x) ((T - cesaroPoly T N) (y - finTrunc L y)))
    (@inner ℂ H2 _ (finTrunc L x) ((T - cesaroPoly T N) (finTrunc L y)))
  have htri2 := norm_add_le
    (@inner ℂ H2 _ (x - finTrunc L x) ((T - cesaroPoly T N) y))
    (@inner ℂ H2 _ (finTrunc L x) ((T - cesaroPoly T N) (y - finTrunc L y)))
  linarith

private lemma commutant_S_subset_L1 : commutant {unilateralShift} ⊆ L1 := by
  intro T hT ε hε F
  have hex : ∀ p : H2 × H2, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ‖@inner ℂ H2 _ p.1 ((T - cesaroPoly T N) p.2)‖ < ε := fun p => by
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (cesaroPoly_tendsto_inner hT p.1 p.2) ε hε
    exact ⟨N₀, fun N hN => by simpa [dist_zero_right] using hN₀ N hN⟩
  choose N₀ hN₀ using hex
  let N : ℕ := F.sup N₀
  refine ⟨cesaroPoly T N, cesaroPoly_mem_polySubalgebra T N, fun p hp => ?_⟩
  exact hN₀ p N (Finset.le_sup hp)

private lemma L1_eq_commutant_S : L1 = commutant {unilateralShift} :=
  Set.Subset.antisymm L1_subset_commutant_S commutant_S_subset_L1

private lemma L1_comm (A : H2 →L[ℂ] H2) (hA : A ∈ L1) (B : H2 →L[ℂ] H2) (hB : B ∈ L1) :
    A * B = B * A := by
  rw [L1_eq_commutant_S] at hA hB
  exact commutant_S_comm hA hB

private lemma commutant_L1 : commutant L1 = L1 := by
  refine Set.Subset.antisymm ?_ (fun A hA B hB => L1_comm A hA B hB)
  intro T hT
  rw [L1_eq_commutant_S]
  intro A hA
  rw [Set.mem_singleton_iff.mp hA]
  have hS : S ∈ L1 := subset_wotClosure _ (Algebra.subset_adjoin (Set.mem_singleton S))
  exact hT S hS

private lemma S_mem_L1 : S ∈ L1 :=
  subset_wotClosure _ (Algebra.subset_adjoin (Set.mem_singleton S))

private lemma Sstar_not_mem_L1 : Sstar ∉ L1 := by
  intro h
  rw [L1_eq_commutant_S] at h
  have hcomm : Sstar * S = S * Sstar := h S (Set.mem_singleton S)
  rw [Sstar_mul_S] at hcomm
  exact S_mul_Sstar_ne_one hcomm.symm

end AnalyticalToeplitz

section BlaschkeSeparation

private lemma summable_shift_pow (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    Summable (fun k : ℕ => ((a : ℂ) ^ k) • (S ^ k)) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one ha0 ha1) (fun k => ?_)
  rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha0]
  calc a ^ k * ‖S ^ k‖ ≤ a ^ k * 1 :=
        mul_le_mul_of_nonneg_left (shift_pow_opNorm_le k) (pow_nonneg ha0 k)
    _ = a ^ k := mul_one _

private def invShift (a : ℝ) : H2 →L[ℂ] H2 :=
  ∑' k : ℕ, ((a : ℂ) ^ k) • (S ^ k)

private lemma invShift_mul_left (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    (1 - (a : ℂ) • S) * invShift a = 1 := by
  have hs := summable_shift_pow a ha0 ha1
  have hmul : ((a : ℂ) • S) * invShift a = ∑' k : ℕ, ((a : ℂ) ^ (k + 1)) • (S ^ (k + 1)) := by
    have h1 := (hs.hasSum.mul_left ((a : ℂ) • S)).tsum_eq
    unfold invShift
    rw [← h1]
    congr 1
    funext k
    rw [smul_mul_smul_comm, pow_succ', pow_succ']
  rw [sub_mul, one_mul, hmul]
  unfold invShift
  rw [Summable.tsum_eq_zero_add hs]
  simp

private lemma invShift_comm_S (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    invShift a * S = S * invShift a := by
  have hs := summable_shift_pow a ha0 ha1
  have h1 := (hs.hasSum.mul_right S).tsum_eq
  have h2 := (hs.hasSum.mul_left S).tsum_eq
  unfold invShift
  rw [← h1, ← h2]
  congr 1
  funext k
  rw [smul_mul_assoc, mul_smul_comm, ← pow_succ, ← pow_succ']

private lemma invShift_apply_zero (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    (invShift a (basisVec 0)) 0 = 1 := by
  have hs := summable_shift_pow a ha0 ha1
  have heval : Continuous (fun T : H2 →L[ℂ] H2 => (T (basisVec 0)) 0) := by
    have h1 : (fun T : H2 →L[ℂ] H2 => (T (basisVec 0)) 0) =
        fun T => @inner ℂ H2 _ (basisVec 0) (T (basisVec 0)) := by
      ext T; rw [inner_basisVec]
    rw [h1]
    exact continuous_const.inner (ContinuousLinearMap.apply ℂ H2 (basisVec 0)).continuous
  let φ : (H2 →L[ℂ] H2) →+ ℂ :=
    { toFun := fun T => (T (basisVec 0)) 0
      map_zero' := rfl
      map_add' := fun A B => by
        change ((A + B) (basisVec 0)) 0 = (A (basisVec 0)) 0 + (B (basisVec 0)) 0
        rw [clm_add_apply, lp.coeFn_add, Pi.add_apply] }
  have hmap := hs.hasSum.map φ heval
  have heq : (invShift a (basisVec 0)) 0 = ∑' k : ℕ, φ (((a : ℂ) ^ k) • (S ^ k)) :=
    hmap.tsum_eq.symm
  rw [heq, tsum_eq_single 0]
  · change (((((a : ℂ) ^ 0) • (S ^ 0)) (basisVec 0)) 0) = 1
    simp [basisVec_apply]
  · intro k hk
    change ((((a : ℂ) ^ k) • (S ^ k)) (basisVec 0)) 0 = 0
    rw [clm_smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, shift_pow_basisVec,
      Nat.zero_add, basisVec_apply, if_neg (Ne.symm hk), mul_zero]

private def blaschkeFactor (a : ℝ) : H2 →L[ℂ] H2 :=
  ((a : ℂ) • 1 - S) * invShift a

private lemma blaschkeFactor_comm_S (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    blaschkeFactor a * S = S * blaschkeFactor a := by
  calc blaschkeFactor a * S
      = ((a : ℂ) • 1 - S) * (invShift a * S) := by unfold blaschkeFactor; rw [mul_assoc]
    _ = ((a : ℂ) • 1 - S) * (S * invShift a) := by rw [invShift_comm_S a ha0 ha1]
    _ = (((a : ℂ) • 1 - S) * S) * invShift a := by rw [← mul_assoc]
    _ = (S * ((a : ℂ) • 1 - S)) * invShift a := by
        rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    _ = S * blaschkeFactor a := by unfold blaschkeFactor; rw [mul_assoc]

private lemma blaschkeFactor_isometry (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) (y : H2) :
    ‖blaschkeFactor a y‖ = ‖y‖ := by
  let x : H2 := invShift a y
  have hy : (1 - (a : ℂ) • S) x = y := by
    change ((1 - (a : ℂ) • S) * invShift a) y = y
    rw [invShift_mul_left a ha0 ha1, clm_one_apply]
  have h1 : ‖((a : ℂ) • 1 - S) x‖ ^ 2 = ‖(1 - (a : ℂ) • S) x‖ ^ 2 := by
    have hA : ‖(a : ℂ) • x - S x‖ ^ 2 =
        ‖(a : ℂ) • x‖ ^ 2 - 2 * RCLike.re (@inner ℂ H2 _ ((a : ℂ) • x) (S x)) + ‖S x‖ ^ 2 :=
      norm_sub_sq (𝕜 := ℂ) ((a : ℂ) • x) (S x)
    have hB : ‖x - (a : ℂ) • S x‖ ^ 2 =
        ‖x‖ ^ 2 - 2 * RCLike.re (@inner ℂ H2 _ x ((a : ℂ) • S x)) + ‖(a : ℂ) • S x‖ ^ 2 :=
      norm_sub_sq (𝕜 := ℂ) x ((a : ℂ) • S x)
    change ‖(a : ℂ) • x - S x‖ ^ 2 = ‖x - (a : ℂ) • S x‖ ^ 2
    rw [hA, hB, norm_smul, norm_smul, shift_norm, inner_smul_left, inner_smul_right]
    simp only [Complex.conj_ofReal, Complex.norm_real, Real.norm_of_nonneg ha0]
    ring
  have hbf : blaschkeFactor a y = ((a : ℂ) • 1 - S) x := rfl
  have h2 : ‖blaschkeFactor a y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [hbf, ← hy]
    exact h1
  nlinarith [norm_nonneg (blaschkeFactor a y), norm_nonneg y]

private lemma blaschkeFactor_basisVec0_zero (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    (blaschkeFactor a (basisVec 0)) 0 = (a : ℂ) := by
  unfold blaschkeFactor
  rw [clm_mul_apply, clm_sub_apply, clm_smul_apply, clm_one_apply,
    lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    invShift_apply_zero a ha0 ha1, shift_apply_zero, mul_one, sub_zero]

private lemma blaschkeFactor_sub_one_basisVec0 (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ‖(blaschkeFactor a - 1) (basisVec 0)‖ ^ 2 = 2 * (1 - a) := by
  rw [clm_sub_apply, clm_one_apply, norm_sub_sq (𝕜 := ℂ),
    blaschkeFactor_isometry a ha0 ha1, basisVec_norm]
  have hsymm : @inner ℂ H2 _ (blaschkeFactor a (basisVec 0)) (basisVec 0) =
      starRingEnd ℂ (@inner ℂ H2 _ (basisVec 0) (blaschkeFactor a (basisVec 0))) :=
    (inner_conj_symm _ _).symm
  rw [hsymm, inner_basisVec, blaschkeFactor_basisVec0_zero a ha0 ha1]
  simp only [Complex.conj_ofReal, RCLike.re_to_complex, Complex.ofReal_re]
  ring

private def geomVec (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) : H2 :=
  ⟨fun n => (a : ℂ) ^ n, by
    show Memℓp (fun n : ℕ => (a : ℂ) ^ n) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    have hsq : Summable (fun n : ℕ => (a ^ 2) ^ n) :=
      summable_geometric_of_lt_one (sq_nonneg a) (by nlinarith)
    convert hsq using 1
    ext n
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg ha0, ENNReal.toReal_ofNat,
      Real.rpow_two, ← pow_mul, ← pow_mul, mul_comm]⟩

private lemma Sstar_geomVec (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    Sstar (geomVec a ha0 ha1) = (a : ℂ) • geomVec a ha0 ha1 := by
  ext n
  rw [Sstar_apply]
  change (a : ℂ) ^ (n + 1) = (a : ℂ) * (a : ℂ) ^ n
  rw [pow_succ']

private lemma blaschkeFactor_adjoint_geomVec (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ContinuousLinearMap.adjoint (blaschkeFactor a) (geomVec a ha0 ha1) = 0 := by
  unfold blaschkeFactor
  rw [clm_adjoint_mul, map_sub, map_smulₛₗ, ContinuousLinearMap.adjoint_one]
  rw [clm_mul_apply, clm_sub_apply, clm_smul_apply, clm_one_apply, Sstar_geomVec]
  simp [Complex.conj_ofReal]

private def aSeq (k : ℕ) : ℝ := 1 - (1 / 4 : ℝ) ^ (k + 1)

private lemma aSeq_nonneg (k : ℕ) : 0 ≤ aSeq k := by
  unfold aSeq
  have h1 : (1 / 4 : ℝ) ^ (k + 1) ≤ (1 / 4 : ℝ) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith

private lemma aSeq_pos (k : ℕ) : 0 < aSeq k := by
  unfold aSeq
  have h1 : (1 / 4 : ℝ) ^ (k + 1) ≤ (1 / 4 : ℝ) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith

private lemma aSeq_lt_one (k : ℕ) : aSeq k < 1 := by
  unfold aSeq
  have h1 : (0 : ℝ) < (1 / 4 : ℝ) ^ (k + 1) := by positivity
  linarith

private lemma aSeq_strictMono : StrictMono aSeq := by
  intro i j hij
  unfold aSeq
  have hlt : (1 / 4 : ℝ) ^ (j + 1) < (1 / 4 : ℝ) ^ (i + 1) :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
  linarith

private def BProd : ℕ → H2 →L[ℂ] H2
  | 0 => 1
  | m + 1 => BProd m * blaschkeFactor (aSeq m)

private lemma BProd_isometry (m : ℕ) (x : H2) : ‖BProd m x‖ = ‖x‖ := by
  induction m generalizing x with
  | zero => simp [BProd]
  | succ m ih =>
    rw [BProd, clm_mul_apply, ih,
      blaschkeFactor_isometry (aSeq m) (aSeq_nonneg m) (aSeq_lt_one m)]

private lemma BProd_comm_S (m : ℕ) : BProd m * S = S * BProd m := by
  induction m with
  | zero => simp [BProd]
  | succ m ih =>
    rw [BProd, mul_assoc, blaschkeFactor_comm_S (aSeq m) (aSeq_nonneg m) (aSeq_lt_one m),
      ← mul_assoc, ih, mul_assoc]

private lemma BProd_comm_blaschke (m k : ℕ) :
    BProd m * blaschkeFactor (aSeq k) = blaschkeFactor (aSeq k) * BProd m := by
  have h1 : BProd m ∈ commutant {unilateralShift} := fun A hA => by
    rw [Set.mem_singleton_iff.mp hA]; exact BProd_comm_S m
  have h2 : blaschkeFactor (aSeq k) ∈ commutant {unilateralShift} := fun A hA => by
    rw [Set.mem_singleton_iff.mp hA]
    exact blaschkeFactor_comm_S (aSeq k) (aSeq_nonneg k) (aSeq_lt_one k)
  exact commutant_S_comm h1 h2

private lemma BProd_adjoint_geomVec {m k : ℕ} (hkm : k < m) :
    ContinuousLinearMap.adjoint (BProd m) (geomVec (aSeq k) (aSeq_nonneg k) (aSeq_lt_one k)) = 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases heq : k = m
    · subst heq
      rw [BProd, BProd_comm_blaschke, clm_adjoint_mul, clm_mul_apply,
        blaschkeFactor_adjoint_geomVec (aSeq k) (aSeq_nonneg k) (aSeq_lt_one k), map_zero]
    · have hlt : k < m := by omega
      rw [BProd, clm_adjoint_mul, clm_mul_apply, ih hlt, map_zero]

private lemma BProd_step_basisVec (m j : ℕ) :
    ‖BProd (m + 1) (basisVec j) - BProd m (basisVec j)‖ ≤ 2 * (1 / 2 : ℝ) ^ (m + 1) := by
  have hj : basisVec j = (S ^ j) (basisVec 0) := by rw [shift_pow_basisVec, Nat.zero_add]
  have heq : BProd (m + 1) (basisVec j) - BProd m (basisVec j) =
      BProd m ((S ^ j) ((blaschkeFactor (aSeq m) - 1) (basisVec 0))) := by
    rw [hj, BProd]
    have hc : (blaschkeFactor (aSeq m) - 1) * (S ^ j) = (S ^ j) * (blaschkeFactor (aSeq m) - 1) := by
      rw [sub_mul, mul_sub, one_mul, mul_one,
        comm_S_pow (blaschkeFactor_comm_S (aSeq m) (aSeq_nonneg m) (aSeq_lt_one m)) j]
    change (BProd m * blaschkeFactor (aSeq m)) ((S ^ j) (basisVec 0)) -
        BProd m ((S ^ j) (basisVec 0)) = _
    calc (BProd m * blaschkeFactor (aSeq m)) ((S ^ j) (basisVec 0)) - BProd m ((S ^ j) (basisVec 0))
        = BProd m (((blaschkeFactor (aSeq m) - 1) * (S ^ j)) (basisVec 0)) := by
          rw [clm_mul_apply, clm_mul_apply, clm_sub_apply, clm_one_apply, map_sub]
      _ = BProd m (((S ^ j) * (blaschkeFactor (aSeq m) - 1)) (basisVec 0)) := by rw [hc]
      _ = BProd m ((S ^ j) ((blaschkeFactor (aSeq m) - 1) (basisVec 0))) := rfl
  rw [heq, BProd_isometry, shift_pow_norm]
  have hsq := blaschkeFactor_sub_one_basisVec0 (aSeq m) (aSeq_nonneg m) (aSeq_lt_one m)
  have h1 : 2 * (1 - aSeq m) = 2 * (1 / 4 : ℝ) ^ (m + 1) := by unfold aSeq; ring
  have h2 : 2 * (1 / 4 : ℝ) ^ (m + 1) ≤ (2 * (1 / 2 : ℝ) ^ (m + 1)) ^ 2 := by
    have hpow : ((1 / 2 : ℝ) ^ (m + 1)) ^ 2 = (1 / 4 : ℝ) ^ (m + 1) := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (m + 1)]
  rw [h1] at hsq
  nlinarith [norm_nonneg ((blaschkeFactor (aSeq m) - 1) (basisVec 0)),
    pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (m + 1)]

private lemma BProd_cauchy_basisVec (j : ℕ) :
    CauchySeq (fun m => BProd m (basisVec j)) := by
  refine cauchySeq_of_le_geometric (1 / 2 : ℝ) 1 (by norm_num) (fun m => ?_)
  rw [dist_comm, dist_eq_norm]
  have h := BProd_step_basisVec m j
  calc ‖BProd (m + 1) (basisVec j) - BProd m (basisVec j)‖
      ≤ 2 * (1 / 2 : ℝ) ^ (m + 1) := h
    _ = 1 * (1 / 2 : ℝ) ^ m := by rw [pow_succ]; ring

private lemma BProd_cauchy (x : H2) : CauchySeq (fun m => BProd m x) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨L, hL⟩ := Metric.tendsto_atTop.mp (tendsto_finTrunc x) (ε / 3) (by linarith)
  have htr : CauchySeq (fun m => BProd m (finTrunc L x)) := by
    unfold finTrunc
    have hsum : (fun m => BProd m (∑ k ∈ Finset.range L, (x k) • basisVec k)) =
        fun m => ∑ k ∈ Finset.range L, (x k) • BProd m (basisVec k) := by
      ext m; simp [map_sum, map_smul]
    rw [hsum]
    have hconv : ∀ k ∈ Finset.range L, ∃ y : H2,
        Filter.Tendsto (fun m => (x k) • BProd m (basisVec k)) Filter.atTop (nhds y) := by
      intro k _
      obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (BProd_cauchy_basisVec k)
      exact ⟨(x k) • y, tendsto_const_nhds.smul hy⟩
    choose y hy using hconv
    have ht : Filter.Tendsto (fun m => ∑ k ∈ Finset.range L, (x k) • BProd m (basisVec k))
        Filter.atTop (nhds (∑ k ∈ Finset.range L, if hk : k ∈ Finset.range L then y k hk else 0)) := by
      refine tendsto_finsetSum _ (fun k hk => ?_)
      simp [hk, hy k hk]
    exact ht.cauchySeq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp htr (ε / 3) (by linarith)
  refine ⟨N, fun m hm n hn => ?_⟩
  have hdx : ‖x - finTrunc L x‖ < ε / 3 := by
    have h1 := hL L le_rfl
    rwa [dist_comm, dist_eq_norm] at h1
  have hdmn : ‖BProd m (finTrunc L x) - BProd n (finTrunc L x)‖ < ε / 3 := by
    simpa [dist_eq_norm] using hN m hm n hn
  rw [dist_eq_norm]
  have hsplit : BProd m x - BProd n x =
      BProd m (x - finTrunc L x) + (BProd m (finTrunc L x) - BProd n (finTrunc L x)) -
      BProd n (x - finTrunc L x) := by
    simp only [map_sub]; abel
  rw [hsplit]
  have htri1 := norm_sub_le
    (BProd m (x - finTrunc L x) + (BProd m (finTrunc L x) - BProd n (finTrunc L x)))
    (BProd n (x - finTrunc L x))
  have htri2 := norm_add_le
    (BProd m (x - finTrunc L x))
    (BProd m (finTrunc L x) - BProd n (finTrunc L x))
  rw [BProd_isometry] at htri1
  rw [BProd_isometry] at htri2
  linarith

private def blaschkeLimFun (x : H2) : H2 :=
  Classical.choose (cauchySeq_tendsto_of_complete (BProd_cauchy x))

private lemma tendsto_BProd (x : H2) :
    Filter.Tendsto (fun m => BProd m x) Filter.atTop (nhds (blaschkeLimFun x)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (BProd_cauchy x))

private def blaschkeLimit : H2 →L[ℂ] H2 :=
  LinearMap.mkContinuous
    { toFun := blaschkeLimFun
      map_add' := fun x y => by
        have h1 : Filter.Tendsto (fun m => BProd m (x + y)) Filter.atTop
            (nhds (blaschkeLimFun (x + y))) := tendsto_BProd (x + y)
        have h2 : Filter.Tendsto (fun m => BProd m x + BProd m y) Filter.atTop
            (nhds (blaschkeLimFun x + blaschkeLimFun y)) :=
          (tendsto_BProd x).add (tendsto_BProd y)
        simp only [map_add] at h1
        exact tendsto_nhds_unique h1 h2
      map_smul' := fun c x => by
        have h1 : Filter.Tendsto (fun m => BProd m (c • x)) Filter.atTop
            (nhds (blaschkeLimFun (c • x))) := tendsto_BProd (c • x)
        have h2 : Filter.Tendsto (fun m => c • BProd m x) Filter.atTop
            (nhds (c • blaschkeLimFun x)) := tendsto_const_nhds.smul (tendsto_BProd x)
        simp only [map_smul] at h1
        exact tendsto_nhds_unique h1 h2 }
    1
    (fun x => by
      rw [one_mul]
      have hnorm : Filter.Tendsto (fun m => ‖BProd m x‖) Filter.atTop (nhds ‖blaschkeLimFun x‖) :=
        (tendsto_BProd x).norm
      have hconst : Filter.Tendsto (fun m => ‖BProd m x‖) Filter.atTop (nhds ‖x‖) := by
        simp only [BProd_isometry]
        exact tendsto_const_nhds
      exact le_of_eq (tendsto_nhds_unique hnorm hconst))

private lemma blaschkeLimit_isometry (x : H2) : ‖blaschkeLimit x‖ = ‖x‖ := by
  have hnorm : Filter.Tendsto (fun m => ‖BProd m x‖) Filter.atTop (nhds ‖blaschkeLimit x‖) :=
    (tendsto_BProd x).norm
  have hconst : Filter.Tendsto (fun m => ‖BProd m x‖) Filter.atTop (nhds ‖x‖) := by
    simp only [BProd_isometry]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hnorm hconst

private lemma blaschkeLimit_mem_L1 : blaschkeLimit ∈ L1 := by
  rw [L1_eq_commutant_S]
  intro A hA
  rw [Set.mem_singleton_iff.mp hA]
  ext1 x
  have h1 : Filter.Tendsto (fun m => BProd m (S x)) Filter.atTop (nhds ((blaschkeLimit * S) x)) :=
    tendsto_BProd (S x)
  have h2 : Filter.Tendsto (fun m => S (BProd m x)) Filter.atTop (nhds ((S * blaschkeLimit) x)) :=
    S.continuous.continuousAt.tendsto.comp (tendsto_BProd x)
  have heq : ∀ m : ℕ, BProd m (S x) = S (BProd m x) := fun m => by
    change (BProd m * S) x = (S * BProd m) x
    rw [BProd_comm_S m]
  simp_rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

private lemma blaschkeLimit_adjoint_geomVec (k : ℕ) :
    ContinuousLinearMap.adjoint blaschkeLimit (geomVec (aSeq k) (aSeq_nonneg k) (aSeq_lt_one k)) = 0 := by
  let v := geomVec (aSeq k) (aSeq_nonneg k) (aSeq_lt_one k)
  suffices h : ∀ x : H2, @inner ℂ H2 _ x (ContinuousLinearMap.adjoint blaschkeLimit v) = 0 by
    exact inner_self_eq_zero.mp (h (ContinuousLinearMap.adjoint blaschkeLimit v))
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  have ht : Filter.Tendsto (fun m => @inner ℂ H2 _ (BProd m x) v) Filter.atTop
      (nhds (@inner ℂ H2 _ (blaschkeLimit x) v)) :=
    (tendsto_BProd x).inner tendsto_const_nhds
  have h0 : ∀ m : ℕ, k < m → @inner ℂ H2 _ (BProd m x) v = 0 := fun m hm => by
    rw [← ContinuousLinearMap.adjoint_inner_right, BProd_adjoint_geomVec hm, inner_zero_right]
  have ht0 : Filter.Tendsto (fun m => @inner ℂ H2 _ (BProd m x) v) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨k + 1, fun m hm => (h0 m (by omega)).symm⟩)
  exact tendsto_nhds_unique ht ht0

private lemma matrixUnitSpan_exists_cutoff {F : H2 →L[ℂ] H2} (hF : F ∈ matrixUnitSpan) :
    ∃ M : ℕ, ∀ x : H2, (∀ j < M, x j = 0) → F x = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    refine ⟨j + 1, fun x hx => ?_⟩
    rw [matrixUnit_apply, hx j (Nat.lt_succ_self j), zero_smul]
  · exact ⟨0, fun _ _ => rfl⟩
  · rintro X Y _ _ ⟨Mx, hMx⟩ ⟨My, hMy⟩
    refine ⟨max Mx My, fun x hx => ?_⟩
    rw [clm_add_apply,
      hMx x (fun j hj => hx j (lt_of_lt_of_le hj (le_max_left _ _))),
      hMy x (fun j hj => hx j (lt_of_lt_of_le hj (le_max_right _ _))), add_zero]
  · rintro c X _ ⟨Mx, hMx⟩
    refine ⟨Mx, fun x hx => ?_⟩
    rw [clm_smul_apply, hMx x hx, smul_zero]

private lemma sum_geomVec_apply {M : ℕ} (s : Finset (Fin (M + 1))) (c : Fin (M + 1) → ℂ) (n : ℕ) :
    (∑ k ∈ s, c k • geomVec (aSeq k.1) (aSeq_nonneg k.1) (aSeq_lt_one k.1)) n =
      ∑ k ∈ s, c k * ((aSeq k.1 : ℂ) ^ n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rfl

private lemma geomVec_linearIndep (M : ℕ) (c : Fin (M + 1) → ℂ)
    (hsum : (∑ k : Fin (M + 1), c k • geomVec (aSeq k.1) (aSeq_nonneg k.1) (aSeq_lt_one k.1)) = 0) :
    c = 0 := by
  by_contra hne
  have hex : ∃ k : Fin (M + 1), c k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  let S_nz : Finset (Fin (M + 1)) := Finset.univ.filter (fun k => c k ≠ 0)
  have hSne : S_nz.Nonempty := by
    rcases hex with ⟨k, hk⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let kmax : Fin (M + 1) := S_nz.max' hSne
  have hkmax_mem : kmax ∈ S_nz := Finset.max'_mem S_nz hSne
  have hkmax_ne : c kmax ≠ 0 := (Finset.mem_filter.mp hkmax_mem).2
  have hkmax_ge : ∀ k : Fin (M + 1), c k ≠ 0 → k ≤ kmax := fun k hk =>
    Finset.le_max' S_nz k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
  have hzero_n : ∀ n : ℕ, ∑ k : Fin (M + 1), c k * ((aSeq k.1 : ℂ) ^ n) = 0 := by
    intro n
    have h1 := congr_arg (fun z : H2 => z n) hsum
    rw [sum_geomVec_apply] at h1
    exact h1
  have hdiv_n : ∀ n : ℕ,
      ∑ k : Fin (M + 1), c k * (((aSeq k.1 / aSeq kmax.1 : ℝ) : ℂ) ^ n) = 0 := by
    intro n
    have hpos : (aSeq kmax.1 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (aSeq_pos kmax.1))
    have hpow : (aSeq kmax.1 : ℂ) ^ n ≠ 0 := pow_ne_zero n hpos
    have h1 : (∑ k : Fin (M + 1), c k * (((aSeq k.1 / aSeq kmax.1 : ℝ) : ℂ) ^ n)) *
        ((aSeq kmax.1 : ℂ) ^ n) = 0 := by
      rw [Finset.sum_mul]
      calc (∑ k : Fin (M + 1), c k * (((aSeq k.1 / aSeq kmax.1 : ℝ) : ℂ) ^ n) *
              (aSeq kmax.1 : ℂ) ^ n)
          = ∑ k : Fin (M + 1), c k * ((aSeq k.1 : ℂ) ^ n) := by
            refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [Complex.ofReal_div, div_pow, mul_assoc, div_mul_cancel₀ _ hpow]
        _ = 0 := hzero_n n
    exact (mul_eq_zero.mp h1).resolve_right hpow
  have htend : Filter.Tendsto
      (fun n : ℕ => ∑ k : Fin (M + 1), c k * (((aSeq k.1 / aSeq kmax.1 : ℝ) : ℂ) ^ n))
      Filter.atTop (nhds (c kmax)) := by
    have htarget : c kmax = ∑ k : Fin (M + 1), if k = kmax then c k else 0 := by simp
    rw [htarget]
    refine tendsto_finsetSum _ (fun k _ => ?_)
    by_cases hck : c k = 0
    · by_cases heq : k = kmax
      · exact absurd (heq ▸ hck) hkmax_ne
      · simp [hck, heq]
    · by_cases heq : k = kmax
      · subst heq
        have h1 : aSeq kmax.1 / aSeq kmax.1 = 1 := div_self (ne_of_gt (aSeq_pos kmax.1))
        simp [h1]
      · rw [if_neg heq]
        have hlt : k.1 < kmax.1 := lt_of_le_of_ne (hkmax_ge k hck) (fun h => heq (Fin.ext h))
        have hr0 : 0 ≤ aSeq k.1 / aSeq kmax.1 :=
          div_nonneg (aSeq_nonneg k.1) (le_of_lt (aSeq_pos kmax.1))
        have hr1 : aSeq k.1 / aSeq kmax.1 < 1 :=
          (div_lt_one (aSeq_pos kmax.1)).mpr (aSeq_strictMono hlt)
        have hpow0 : Filter.Tendsto (fun n : ℕ => ((aSeq k.1 / aSeq kmax.1 : ℝ) : ℂ) ^ n)
            Filter.atTop (nhds 0) := by
          have hr : Filter.Tendsto (fun n : ℕ => (aSeq k.1 / aSeq kmax.1) ^ n)
              Filter.atTop (nhds 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
          have hc : Filter.Tendsto (fun n : ℕ => (((aSeq k.1 / aSeq kmax.1) ^ n : ℝ) : ℂ))
              Filter.atTop (nhds ((0 : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.continuousAt.tendsto.comp hr
          simpa [Complex.ofReal_pow] using hc
        simpa using (tendsto_const_nhds.mul hpow0)
  have htend0 : Filter.Tendsto
      (fun n : ℕ => ∑ k : Fin (M + 1), c k * (((aSeq k.1 / aSeq kmax.1 : ℝ) : ℂ) ^ n))
      Filter.atTop (nhds 0) := by
    simp only [hdiv_n]
    exact tendsto_const_nhds
  exact hkmax_ne (tendsto_nhds_unique htend htend0)

private lemma blaschkeLimit_not_mem_toeplitzCStar : blaschkeLimit ∉ toeplitzCStarAlgebra := by
  intro hmem
  have hPstar : ContinuousLinearMap.adjoint blaschkeLimit ∈ toeplitzCStarAlgebra :=
    adjoint_mem_toeplitzCStar blaschkeLimit hmem
  have hcomm : ContinuousLinearMap.adjoint blaschkeLimit * blaschkeLimit -
      blaschkeLimit * ContinuousLinearMap.adjoint blaschkeLimit ∈ compactIdeal :=
    comm_toeplitzCStar_mem_compactIdeal _ hPstar _ hmem
  rw [isometry_adjoint_mul_self blaschkeLimit blaschkeLimit_isometry] at hcomm
  unfold compactIdeal at hcomm
  rw [Metric.mem_closure_iff] at hcomm
  obtain ⟨F, hF_mem, hF_dist⟩ := hcomm (1 / 2) (by norm_num)
  obtain ⟨M, hM⟩ := matrixUnitSpan_exists_cutoff hF_mem
  let ev : (Fin (M + 1) → ℂ) →ₗ[ℂ] (Fin M → ℂ) :=
    { toFun := fun c j =>
        (∑ k : Fin (M + 1), c k • geomVec (aSeq k.1) (aSeq_nonneg k.1) (aSeq_lt_one k.1)) j.1
      map_add' := fun c₁ c₂ => by
        ext j
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, lp.coeFn_add]
      map_smul' := fun r c => by
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul,
          ← Finset.smul_sum, lp.coeFn_smul] }
  have hker_ne : LinearMap.ker ev ≠ ⊥ := by
    intro hbot
    have hrank := LinearMap.finrank_range_add_finrank_ker ev
    rw [hbot, finrank_bot, add_zero] at hrank
    have hle : Module.finrank ℂ (LinearMap.range ev) ≤ Module.finrank ℂ (Fin M → ℂ) :=
      Submodule.finrank_le _
    rw [hrank, Module.finrank_fin_fun, Module.finrank_fin_fun] at hle
    omega
  obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let w : H2 := ∑ k : Fin (M + 1), c k • geomVec (aSeq k.1) (aSeq_nonneg k.1) (aSeq_lt_one k.1)
  have hw_ne : w ≠ 0 := fun hw0 => hc_ne (geomVec_linearIndep M c hw0)
  have hFw : F w = 0 := by
    refine hM w (fun j hj => ?_)
    have h1 := congr_fun (LinearMap.mem_ker.mp hc_ker) ⟨j, hj⟩
    simpa [ev, w] using h1
  have hPstar_w : ContinuousLinearMap.adjoint blaschkeLimit w = 0 := by
    dsimp only [w]
    rw [map_sum]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [map_smul, blaschkeLimit_adjoint_geomVec k.1, smul_zero]
  have hdiff_w : ((1 - blaschkeLimit * ContinuousLinearMap.adjoint blaschkeLimit) - F) w = w := by
    rw [clm_sub_apply, clm_sub_apply, clm_one_apply, clm_mul_apply, hPstar_w, map_zero,
      sub_zero, hFw, sub_zero]
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hlt : ‖w‖ < (1 / 2) * ‖w‖ := by
    calc ‖w‖ = ‖((1 - blaschkeLimit * ContinuousLinearMap.adjoint blaschkeLimit) - F) w‖ := by
          rw [hdiff_w]
      _ ≤ ‖(1 - blaschkeLimit * ContinuousLinearMap.adjoint blaschkeLimit) - F‖ * ‖w‖ :=
          ContinuousLinearMap.le_opNorm _ w
      _ < (1 / 2) * ‖w‖ := by
          rw [dist_eq_norm] at hF_dist
          exact mul_lt_mul_of_pos_right hF_dist hw_pos
  linarith

end BlaschkeSeparation

end

end OMA.S_mo_492624

theorem OMA.solution : type_of% @OMA.S_mo_492624.main := by
  refine ⟨OMA.S_mo_492624.L1_eq_commutant_S,
    OMA.S_mo_492624.L1_comm,
    OMA.S_mo_492624.commutant_L1,
    ⟨OMA.S_mo_492624.S, OMA.S_mo_492624.S_mem_L1, OMA.S_mo_492624.Sstar_not_mem_L1⟩,
    ⟨OMA.S_mo_492624.Sstar_mul_S, OMA.S_mo_492624.S_mul_Sstar_ne_one⟩,
    OMA.S_mo_492624.adjoint_mem_toeplitzCStar,
    OMA.S_mo_492624.commutant_toeplitzCStar,
    OMA.S_mo_492624.compactIdeal_subset_toeplitzCStar,
    OMA.S_mo_492624.discAlgebra_subset_inter,
    OMA.S_mo_492624.wotClosure_discAlgebra,
    ⟨OMA.S_mo_492624.Sstar, subset_closure OMA.S_mo_492624.Sstar_mem_toeplitzStar,
      OMA.S_mo_492624.Sstar_not_mem_L1⟩,
    ⟨OMA.S_mo_492624.blaschkeLimit, OMA.S_mo_492624.blaschkeLimit_mem_L1,
      OMA.S_mo_492624.blaschkeLimit_not_mem_toeplitzCStar⟩,
    fun T hT i j => OMA.S_mo_492624.commutant_S_toeplitz
      (OMA.S_mo_492624.L1_eq_commutant_S ▸ hT) i j,
    OMA.S_mo_492624.comm_toeplitzCStar_mem_compactIdeal⟩
