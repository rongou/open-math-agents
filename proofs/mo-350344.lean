import OMAStatements.S_mo_350344
import Mathlib

namespace OMA.P350344

open OMA.S_mo_350344

private noncomputable abbrev finObj (n : ℕ) : MixTopObj where
  X := Fin n → ℝ
  normed := inferInstance
  space := inferInstance
  u := inferInstance
  topAdd := inferInstance
  contSmul := inferInstance
  locConv := inferInstance
  norm_le_tau := le_rfl
  ball_complete := (isCompact_closedBall (0 : Fin n → ℝ) 1).isComplete
  ball_bounded := NormedSpace.isVonNBounded_closedBall ℝ (Fin n → ℝ) 1

private noncomputable abbrev finMap {m n : ℕ} (h : m ≤ n) : MixTopHom (finObj n) (finObj m) where
  toLinearMap :=
    { toFun := fun x i => x ⟨i.1, Nat.lt_of_lt_of_le i.2 h⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  short := fun x =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i =>
      norm_le_pi_norm x ⟨i.1, Nat.lt_of_lt_of_le i.2 h⟩
  cont_on_ball :=
    (continuous_pi fun i => continuous_apply (⟨i.1, Nat.lt_of_lt_of_le i.2 h⟩ : Fin n)).continuousOn

private noncomputable abbrev finSystem : CountableProjectiveSystem where
  obj := finObj
  map := fun h => finMap h
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

private abbrev coord (x : ProjLim finSystem) (k : ℕ) : ℝ :=
  x.1 (k + 1) ⟨k, Nat.lt_succ_self k⟩

private lemma coord_eq (x : ProjLim finSystem) (n : ℕ) (i : Fin n) :
    x.1 n i = coord x i.1 := by
  have hcompat := congrFun (x.2.1 (Nat.succ_le_of_lt i.2)) ⟨i.1, Nat.lt_succ_self i.1⟩
  exact hcompat

private lemma abs_coord_le_norm (x : ProjLim finSystem) (k : ℕ) :
    |coord x k| ≤ ‖x‖ := by
  calc |coord x k|
      = ‖x.1 (k + 1) ⟨k, Nat.lt_succ_self k⟩‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖x.1 (k + 1)‖ := norm_le_pi_norm (x.1 (k + 1)) ⟨k, Nat.lt_succ_self k⟩
    _ ≤ ⨆ n : ℕ, ‖x.1 n‖ := le_ciSup x.2.2 (k + 1)
    _ = ‖x‖ := rfl

private lemma geom_half_summable : Summable (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + 1)) := by
  have h : Summable (fun k : ℕ => (2 : ℝ)⁻¹ ^ k) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  simpa [pow_succ'] using h.mul_left (2 : ℝ)⁻¹

private lemma geom_half_tsum : ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) = 1 := by
  have h : ∑' k : ℕ, (2 : ℝ)⁻¹ ^ k = (1 - (2 : ℝ)⁻¹)⁻¹ :=
    tsum_geometric_of_lt_one (by positivity) (by norm_num)
  have h1 : (∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1)) = (2 : ℝ)⁻¹ * ∑' k : ℕ, (2 : ℝ)⁻¹ ^ k := by
    simpa [pow_succ'] using tsum_mul_left (a := (2 : ℝ)⁻¹) (f := fun k : ℕ => (2 : ℝ)⁻¹ ^ k)
  rw [h1, h]
  norm_num

private lemma summable_term (x : ProjLim finSystem) :
    Summable (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + 1) * coord x k) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + 1) * ‖x‖)
    (geom_half_summable.mul_right ‖x‖) fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (abs_coord_le_norm x k) (by positivity)

private noncomputable def lam : ProjLim finSystem →ₗ[ℝ] ℝ where
  toFun x := ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * coord x k
  map_add' x y := by
    have hadd : ∀ k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * coord (x + y) k =
        (2 : ℝ)⁻¹ ^ (k + 1) * coord x k + (2 : ℝ)⁻¹ ^ (k + 1) * coord y k := fun k => by
      change (2 : ℝ)⁻¹ ^ (k + 1) * (coord x k + coord y k) = _
      ring
    simp_rw [hadd]
    exact (summable_term x).tsum_add (summable_term y)
  map_smul' c x := by
    have hsmul : ∀ k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * coord (c • x) k =
        c * ((2 : ℝ)⁻¹ ^ (k + 1) * coord x k) := fun k => by
      change (2 : ℝ)⁻¹ ^ (k + 1) * (c * coord x k) = _
      ring
    simp_rw [hsmul]
    exact tsum_mul_left

private def U : Set (ProjLim finSystem) := { x | lam x = 0 }

private def seqToProjLim (s : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hs : ∀ k : ℕ, |s k| ≤ M) :
    ProjLim finSystem :=
  ⟨fun n i => s i.1,
   fun _ => rfl,
   ⟨M, by
     rintro _ ⟨n, rfl⟩
     exact (pi_norm_le_iff_of_nonneg hM).mpr fun i => by
       rw [Real.norm_eq_abs]
       exact hs i.1⟩⟩

private lemma finSystem_mittagLeffler :
    ∀ (m n k : ℕ) (hmn : m ≤ n) (hmk : m ≤ k), n ≤ k →
      ((finSystem.map hmn).toLinearMap '' Metric.closedBall (0 : (finSystem.obj n).X) 1) ⊆
        @closure _ (finSystem.obj m).u.toTopologicalSpace
          ((finSystem.map hmk).toLinearMap '' Metric.closedBall (0 : (finSystem.obj k).X) 1) := by
  intro m n k hmn hmk _ y hy
  rcases hy with ⟨x, hx, rfl⟩
  apply subset_closure
  let z : Fin k → ℝ := fun i => if hi : i.1 < m then x ⟨i.1, Nat.lt_of_lt_of_le hi hmn⟩ else 0
  refine ⟨z, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    dsimp [z]
    split_ifs with hi
    · exact (norm_le_pi_norm x ⟨i.1, Nat.lt_of_lt_of_le hi hmn⟩).trans hx
    · simp
  · funext i
    change z ⟨i.1, Nat.lt_of_lt_of_le i.2 hmk⟩ = x ⟨i.1, Nat.lt_of_lt_of_le i.2 hmn⟩
    simp [z, i.2]

private lemma U_proj_dense (n : ℕ) :
    @Dense _ (finSystem.obj n).u.toTopologicalSpace (projLimMap finSystem n '' U) := by
  have hsurj : projLimMap finSystem n '' U = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro y
    let S : ℝ := ∑ j : Fin n, (2 : ℝ)⁻¹ ^ (j.1 + 1) * y j
    let C : ℝ := -(2 : ℝ) ^ n * S
    let s : ℕ → ℝ := fun k => if hk : k < n then y ⟨k, hk⟩ else C
    let M : ℝ := max ‖y‖ |C|
    have hM : 0 ≤ M := le_trans (norm_nonneg y) (le_max_left _ _)
    have hs : ∀ k : ℕ, |s k| ≤ M := fun k => by
      dsimp [s]
      split_ifs with hk
      · exact ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm y ⟨k, hk⟩)).trans
          (le_max_left _ _)
      · exact le_max_right _ _
    let x := seqToProjLim s M hM hs
    refine ⟨x, ?_, ?_⟩
    · change lam x = 0
      have hlamx : lam x = ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * s k := by
        simp only [lam, LinearMap.coe_mk, AddHom.coe_mk, coord, x, seqToProjLim]
      rw [hlamx]
      have hsum_s : Summable (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + 1) * s k) := by
        simpa only [coord, x, seqToProjLim] using summable_term x
      rw [← hsum_s.sum_add_tsum_nat_add n]
      have hhead : ∑ k ∈ Finset.range n, (2 : ℝ)⁻¹ ^ (k + 1) * s k = S := by
        rw [← Fin.sum_univ_eq_sum_range (fun k => (2 : ℝ)⁻¹ ^ (k + 1) * s k) n]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [s, j.2]
      have htail : ∑' m : ℕ, (2 : ℝ)⁻¹ ^ (m + n + 1) * s (m + n) = -S := by
        have hterm : ∀ m : ℕ, (2 : ℝ)⁻¹ ^ (m + n + 1) * s (m + n) =
            ((2 : ℝ)⁻¹ ^ n * C) * (2 : ℝ)⁻¹ ^ (m + 1) := fun m => by
          have hnot : ¬ (m + n < n) := by omega
          simp only [s, dif_neg hnot]
          rw [show m + n + 1 = n + (m + 1) by omega, pow_add]
          ring
        simp_rw [hterm]
        rw [tsum_mul_left, geom_half_tsum, mul_one]
        dsimp [C]
        have hinv : (2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
        calc (2 : ℝ)⁻¹ ^ n * (-(2 : ℝ) ^ n * S)
            = -((2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n) * S := by ring
          _ = -S := by rw [hinv]; ring
      rw [hhead, htail, add_neg_cancel]
    · funext i
      change s i.1 = y i
      simp [s, i.2]
  rw [hsurj]
  exact @dense_univ _ (finSystem.obj n).u.toTopologicalSpace

private noncomputable abbrev projLimLinearMap (n : ℕ) : ProjLim finSystem →ₗ[ℝ] (Fin n → ℝ) where
  toFun x := projLimMap finSystem n x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable abbrev sigma : TopologicalSpace (ProjLim finSystem) :=
  projLimTau finSystem ⊓ TopologicalSpace.induced lam inferInstance

private lemma projLimTau_eq :
    projLimTau finSystem =
      ⨅ n : ℕ, TopologicalSpace.induced (projLimLinearMap n) Pi.topologicalSpace := by
  rfl

private lemma sigma_topAdd : @IsTopologicalAddGroup (ProjLim finSystem) sigma _ := by
  have h1 : @IsTopologicalAddGroup (ProjLim finSystem) (projLimTau finSystem) _ := by
    rw [projLimTau_eq]
    exact topologicalAddGroup_iInf fun n =>
      topologicalAddGroup_induced (projLimLinearMap n).toAddMonoidHom
  have h2 : @IsTopologicalAddGroup (ProjLim finSystem)
      (TopologicalSpace.induced lam inferInstance) _ :=
    topologicalAddGroup_induced lam.toAddMonoidHom
  exact @topologicalAddGroup_inf _ _ _ _ h1 h2

private lemma sigma_contSmul : @ContinuousSMul ℝ (ProjLim finSystem) _ _ sigma := by
  have h1 : @ContinuousSMul ℝ (ProjLim finSystem) _ _ (projLimTau finSystem) := by
    rw [projLimTau_eq]
    exact continuousSMul_iInf fun n => continuousSMul_induced (projLimLinearMap n)
  have h2 : @ContinuousSMul ℝ (ProjLim finSystem) _ _
      (TopologicalSpace.induced lam inferInstance) :=
    continuousSMul_induced lam
  exact @continuousSMul_inf _ _ _ _ _ _ h1 h2

private lemma sigma_locConv : @LocallyConvexSpace ℝ (ProjLim finSystem) _ _ _ _ sigma := by
  let _ : TopologicalSpace (ProjLim finSystem) := sigma
  have _ : IsTopologicalAddGroup (ProjLim finSystem) := sigma_topAdd
  let p : SeminormFamily ℝ (ProjLim finSystem) (Option ℕ) := fun o =>
    match o with
    | none => (normSeminorm ℝ ℝ).comp lam
    | some n => (normSeminorm ℝ (Fin n → ℝ)).comp (projLimLinearMap n)
  have hp : WithSeminorms p := by
    rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
    have hinf : @nhds _ sigma 0 =
        @nhds _ (projLimTau finSystem) 0 ⊓
          @nhds _ (TopologicalSpace.induced lam inferInstance) 0 :=
      @nhds_inf _ (projLimTau finSystem) (TopologicalSpace.induced lam inferInstance) 0
    rw [iInf_option, inf_comm]
    change @nhds _ sigma 0 = _
    rw [hinf]
    congr 1
    · rw [projLimTau_eq, nhds_iInf]
      refine iInf_congr fun n => ?_
      rw [nhds_induced]
      change Filter.comap (projLimLinearMap n) (nhds (0 : Fin n → ℝ)) =
        Filter.comap (fun x => ‖projLimLinearMap n x‖) (nhds 0)
      rw [← comap_norm_nhds_zero (E := Fin n → ℝ), Filter.comap_comap]
      rfl
    · rw [nhds_induced, map_zero]
      change Filter.comap lam (nhds (0 : ℝ)) = Filter.comap (fun x => ‖lam x‖) (nhds 0)
      conv_lhs => rw [← comap_norm_nhds_zero (E := ℝ), Filter.comap_comap]
      rfl
  exact hp.toLocallyConvexSpace

private lemma continuous_coord_tau (k : ℕ) :
    @Continuous (ProjLim finSystem) ℝ (projLimTau finSystem) inferInstance (fun x => coord x k) := by
  have hproj : @Continuous (ProjLim finSystem) (Fin (k + 1) → ℝ) (projLimTau finSystem)
      Pi.topologicalSpace (projLimLinearMap (k + 1)) := by
    rw [continuous_iff_le_induced, projLimTau_eq]
    exact iInf_le (fun n : ℕ => TopologicalSpace.induced (projLimLinearMap n) Pi.topologicalSpace)
      (k + 1)
  exact @Continuous.comp _ _ _ (projLimTau finSystem) Pi.topologicalSpace inferInstance
    (projLimLinearMap (k + 1)) (fun f : Fin (k + 1) → ℝ => f ⟨k, Nat.lt_succ_self k⟩)
    (continuous_apply (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1))) hproj

private lemma sigma_eq_tau_on_ball (r : ℝ) (hr : 0 < r) :
    @instTopologicalSpaceSubtype (ProjLim finSystem)
      (· ∈ Metric.closedBall (0 : ProjLim finSystem) r) sigma =
    @instTopologicalSpaceSubtype (ProjLim finSystem)
      (· ∈ Metric.closedBall (0 : ProjLim finSystem) r) (projLimTau finSystem) := by
  let B := { x : ProjLim finSystem // x ∈ Metric.closedBall (0 : ProjLim finSystem) r }
  change TopologicalSpace.induced (Subtype.val : B → ProjLim finSystem)
      (projLimTau finSystem ⊓ TopologicalSpace.induced lam inferInstance) =
    TopologicalSpace.induced (Subtype.val : B → ProjLim finSystem) (projLimTau finSystem)
  rw [induced_inf, induced_compose, inf_eq_left]
  rw [← continuous_iff_le_induced]
  let _ : TopologicalSpace (ProjLim finSystem) := projLimTau finSystem
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (2 : ℝ)⁻¹ ^ N * (2 * r) < ε / 2 := by
    have hpos : 0 < ε / (4 * r) := by positivity
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (2 : ℝ)⁻¹ < 1)
    refine ⟨N, ?_⟩
    have hmul := mul_lt_mul_of_pos_right hN (by positivity : (0 : ℝ) < 2 * r)
    have hsimp : ε / (4 * r) * (2 * r) = ε / 2 := by
      field_simp
      ring
    linarith
  let δ : ℝ := ε / (2 * ((N : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  let V : Set B := ⋂ k : Fin N, { y : B | |coord y.1 k.1 - coord x.1 k.1| < δ }
  have hV_open : IsOpen V := by
    refine isOpen_iInter_of_finite fun k => ?_
    have hcont : Continuous (fun y : B => |coord y.1 k.1 - coord x.1 k.1|) :=
      ((continuous_coord_tau k.1).comp continuous_subtype_val).sub continuous_const |>.abs
    exact isOpen_lt hcont continuous_const
  have hxV : x ∈ V := by
    rw [Set.mem_iInter]
    intro k
    change |coord x.1 k.1 - coord x.1 k.1| < δ
    rw [sub_self, abs_zero]
    exact hδ
  filter_upwards [hV_open.mem_nhds hxV] with y hy
  rw [Real.dist_eq]
  change |lam y.1 - lam x.1| < ε
  have hcoord_sub : ∀ k : ℕ, coord (y.1 - x.1) k = coord y.1 k - coord x.1 k := fun _ => rfl
  have hsub : lam y.1 - lam x.1 =
      ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * (coord y.1 k - coord x.1 k) := by
    rw [← map_sub lam y.1 x.1]
    simp only [lam, LinearMap.coe_mk, AddHom.coe_mk, hcoord_sub]
  rw [hsub]
  have hsum : Summable (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + 1) * (coord y.1 k - coord x.1 k)) := by
    simpa only [hcoord_sub] using summable_term (y.1 - x.1)
  rw [← hsum.sum_add_tsum_nat_add N]
  have hhead_le : |∑ k ∈ Finset.range N, (2 : ℝ)⁻¹ ^ (k + 1) * (coord y.1 k - coord x.1 k)| ≤
      (N : ℝ) * δ := by
    calc |∑ k ∈ Finset.range N, (2 : ℝ)⁻¹ ^ (k + 1) * (coord y.1 k - coord x.1 k)|
        ≤ ∑ k ∈ Finset.range N, |(2 : ℝ)⁻¹ ^ (k + 1) * (coord y.1 k - coord x.1 k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range N, δ := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_range] at hk
          rw [abs_mul, abs_of_nonneg (by positivity)]
          have hpow : (2 : ℝ)⁻¹ ^ (k + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
          have hcoord : |coord y.1 k - coord x.1 k| < δ := by
            have := Set.mem_iInter.mp hy ⟨k, hk⟩
            exact this
          calc (2 : ℝ)⁻¹ ^ (k + 1) * |coord y.1 k - coord x.1 k|
              ≤ 1 * δ := mul_le_mul hpow hcoord.le (abs_nonneg _) zero_le_one
            _ = δ := one_mul δ
      _ = (N : ℝ) * δ := by simp
  have htail_le : |∑' m : ℕ, (2 : ℝ)⁻¹ ^ (m + N + 1) * (coord y.1 (m + N) - coord x.1 (m + N))| ≤
      (2 : ℝ)⁻¹ ^ N * (2 * r) := by
    have hbd : ∀ m : ℕ,
        ‖(2 : ℝ)⁻¹ ^ (m + N + 1) * (coord y.1 (m + N) - coord x.1 (m + N))‖ ≤
        ((2 : ℝ)⁻¹ ^ N * (2 * r)) * (2 : ℝ)⁻¹ ^ (m + 1) := fun m => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      have hy_r : ‖y.1‖ ≤ r := by
        have h : y.1 ∈ Metric.closedBall (0 : ProjLim finSystem) r := y.2
        rwa [Metric.mem_closedBall, dist_zero_right] at h
      have hx_r : ‖x.1‖ ≤ r := by
        have h : x.1 ∈ Metric.closedBall (0 : ProjLim finSystem) r := x.2
        rwa [Metric.mem_closedBall, dist_zero_right] at h
      have hdiff : |coord y.1 (m + N) - coord x.1 (m + N)| ≤ 2 * r := by
        calc |coord y.1 (m + N) - coord x.1 (m + N)|
            ≤ |coord y.1 (m + N)| + |coord x.1 (m + N)| := abs_sub _ _
          _ ≤ ‖y.1‖ + ‖x.1‖ := add_le_add (abs_coord_le_norm y.1 _) (abs_coord_le_norm x.1 _)
          _ ≤ r + r := add_le_add hy_r hx_r
          _ = 2 * r := by ring
      rw [show m + N + 1 = N + (m + 1) by omega, pow_add]
      calc (2 : ℝ)⁻¹ ^ N * (2 : ℝ)⁻¹ ^ (m + 1) * |coord y.1 (m + N) - coord x.1 (m + N)|
          ≤ (2 : ℝ)⁻¹ ^ N * (2 : ℝ)⁻¹ ^ (m + 1) * (2 * r) :=
            mul_le_mul_of_nonneg_left hdiff (by positivity)
        _ = (2 : ℝ)⁻¹ ^ N * (2 * r) * (2 : ℝ)⁻¹ ^ (m + 1) := by ring
    have hsum_maj : Summable (fun m : ℕ => ((2 : ℝ)⁻¹ ^ N * (2 * r)) * (2 : ℝ)⁻¹ ^ (m + 1)) :=
      geom_half_summable.mul_left _
    have hnorm := norm_tsum_le_tsum_norm (hsum.comp_injective (add_left_injective N)).norm
    have hle := hnorm.trans (Summable.tsum_le_tsum hbd
      (hsum.comp_injective (add_left_injective N)).norm hsum_maj)
    rw [Real.norm_eq_abs] at hle
    rw [tsum_mul_left, geom_half_tsum, mul_one] at hle
    exact hle
  have hNdelta : (N : ℝ) * δ < ε / 2 := by
    dsimp [δ]
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith
  calc |(∑ k ∈ Finset.range N, (2 : ℝ)⁻¹ ^ (k + 1) * (coord y.1 k - coord x.1 k)) +
        ∑' m : ℕ, (2 : ℝ)⁻¹ ^ (m + N + 1) * (coord y.1 (m + N) - coord x.1 (m + N))|
      ≤ |∑ k ∈ Finset.range N, (2 : ℝ)⁻¹ ^ (k + 1) * (coord y.1 k - coord x.1 k)| +
        |∑' m : ℕ, (2 : ℝ)⁻¹ ^ (m + N + 1) * (coord y.1 (m + N) - coord x.1 (m + N))| :=
        abs_add_le _ _
    _ ≤ (N : ℝ) * δ + (2 : ℝ)⁻¹ ^ N * (2 * r) := add_le_add hhead_le htail_le
    _ < ε / 2 + ε / 2 := add_lt_add hNdelta hN
    _ = ε := add_halves ε

private lemma not_dense_U : ¬ @Dense _ (projLimMixedTopology finSystem) U := by
  have hle : projLimMixedTopology finSystem ≤ sigma :=
    sInf_le ⟨sigma_topAdd, sigma_contSmul, sigma_locConv, sigma_eq_tau_on_ball⟩
  have hle_lam : projLimMixedTopology finSystem ≤ TopologicalSpace.induced lam inferInstance :=
    hle.trans inf_le_right
  have hcont : @Continuous (ProjLim finSystem) ℝ (projLimMixedTopology finSystem) inferInstance lam :=
    continuous_iff_le_induced.mpr hle_lam
  have hclosed : @IsClosed (ProjLim finSystem) (projLimMixedTopology finSystem) U := by
    have hU : U = lam ⁻¹' {(0 : ℝ)} := rfl
    rw [hU]
    exact @IsClosed.preimage _ _ (projLimMixedTopology finSystem) inferInstance lam
      hcont {0} isClosed_singleton
  intro hdense
  have hcl : @closure _ (projLimMixedTopology finSystem) U = Set.univ :=
    @Dense.closure_eq _ (projLimMixedTopology finSystem) U hdense
  rw [@IsClosed.closure_eq _ (projLimMixedTopology finSystem) U hclosed] at hcl
  let xOne : ProjLim finSystem := seqToProjLim (fun _ => 1) 1 zero_le_one (fun _ => by norm_num)
  have hmem : xOne ∈ U := by
    rw [hcl]
    trivial
  have hlam : lam xOne = 1 := by
    simp only [lam, LinearMap.coe_mk, AddHom.coe_mk, coord, xOne, seqToProjLim, mul_one]
    exact geom_half_tsum
  have h01 : (1 : ℝ) = 0 := hlam.symm.trans hmem
  norm_num at h01

end OMA.P350344

open OMA.S_mo_350344 OMA.P350344 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350344.main) := by
  intro h
  exact not_dense_U (h finSystem U finSystem_mittagLeffler U_proj_dense)
