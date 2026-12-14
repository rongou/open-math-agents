import OMAStatements.S_mo_467154

/-
Crux. Local Hölder dependence for an autonomous ODE.
For every normed real vector space X with NormedAddCommGroup and NormedSpace, the following holds.

local_holder_flow [FiniteDimensional ℝ X] {S : Set X}
    {F : X → X} {x₀ : X} {α : ℝ≥0} (h₀ : x₀ ∈ S) (hα : 0 < α)
    (hF : ContDiffHolderOn 1 α F S) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ S ∧
      ∃ δ > (0 : ℝ), ∃ φ : X → ℝ → X,
        (∀ x ∈ U, φ x 0 = x ∧
          ∀ t ∈ Ioo (-δ) δ, HasDerivAt (φ x) (F (φ x t)) t ∧ φ x t ∈ S) ∧
        ∀ t ∈ Icc 0 δ, ContDiffHolderOn 1 α (fun x => φ x t) U
-/

open scoped ContDiff Manifold NNReal Topology
open Set Filter Metric ContinuousLinearMap
open OMA.S_mo_467154

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem rightDerivative {u : ℝ → Y} {v : Y} {a b t : ℝ}
    (ht : t ∈ Ico a b) (h : HasDerivWithinAt u v (Icc a b) t) :
    HasDerivWithinAt u v (Ici t) t := by
  apply h.mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)]
    with s hs hs'
  exact ⟨ht.1.trans hs, hs'.le⟩

private theorem gronwall_error {a b : ℝ} {K ε : ℝ}
    (hK : 0 ≤ K) (hε : 0 ≤ ε) {u u' : ℝ → Y}
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (u' t) (Icc a b) t) (h0 : u a = 0)
    (hbound : ∀ t ∈ Ico a b, ‖u' t‖ ≤ K * ‖u t‖ + ε) :
    ∀ t ∈ Icc a b, ‖u t‖ ≤ gronwallBound 0 K 1 (b - a) * ε := by
  intro t ht
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (HasDerivWithinAt.continuousOn hu)
    (fun s hs => rightDerivative hs (hu s (Ico_subset_Icc_self hs)))
    (show ‖u a‖ ≤ 0 by simp [h0]) hbound t ht
  refine h.trans ((gronwallBound_mono le_rfl hε hK) (sub_le_sub_right ht.2 a) |>.trans_eq ?_)
  by_cases hK0 : K = 0
  · simp [hK0, gronwallBound_K0, mul_comm]
  · simp only [gronwallBound_of_K_ne_0 hK0]
    ring

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
private theorem holderOnWith_of_norm_sub_le {s : Set X} {f : X → Y} {α C : ℝ≥0}
    (h : ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ (C : ℝ) * ‖x - y‖ ^ (α : ℝ)) :
    HolderOnWith C α f s := by
  intro x hx y hy
  rw [edist_nndist, edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg,
    ← ENNReal.coe_mul, ENNReal.coe_le_coe]
  apply NNReal.coe_le_coe.mp
  simpa only [NNReal.coe_mul, NNReal.coe_rpow, ← dist_nndist, dist_eq_norm] using h x hx y hy

private theorem holder_iterated_one {s : Set X} {f : X → Y} {α C : ℝ≥0}
    (h : HolderOnWith C α (fderiv ℝ f) s) :
    HolderOnWith C α (iteratedFDeriv ℝ 1 f) s := by
  apply holderOnWith_of_norm_sub_le
  intro x hx y hy
  refine le_trans ?_ (by simpa only [dist_eq_norm] using h.dist_le hx hy)
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro m
  simpa [Fin.prod_univ_one] using (fderiv ℝ f x - fderiv ℝ f y).le_opNorm (m 0)

private theorem holder_fderiv {s : Set X} {f : X → Y} {α C : ℝ≥0}
    (h : HolderOnWith C α (iteratedFDeriv ℝ 1 f) s) :
    HolderOnWith C α (fderiv ℝ f) s := by
  apply holderOnWith_of_norm_sub_le
  intro x hx y hy
  refine le_trans ?_ (by simpa only [dist_eq_norm] using h.dist_le hx hy)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  have hv := (iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 f y).le_opNorm
    (fun _ => v)
  simpa [Fin.prod_univ_one] using hv

private theorem taylor_holder {s : Set X} {F : X → Y} {A : X → X →L[ℝ] Y}
    {α C : ℝ≥0} (hs : Convex ℝ s) (hA : ∀ x ∈ s, HasFDerivAt F (A x) x)
    (hH : HolderOnWith C α A s) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    ‖F y - F x - A x (y - x)‖ ≤ (C : ℝ) * ‖y - x‖ ^ (α : ℝ) * ‖y - x‖ := by
  let D := s ∩ closedBall x ‖y - x‖
  have hD : Convex ℝ D := hs.inter (convex_closedBall ..)
  apply hD.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz => (hA z hz.1).hasFDerivWithinAt)
  · intro z hz
    rw [← dist_eq_norm]
    exact hH.dist_le_of_le hz.1 hx (mem_closedBall.mp hz.2)
  · exact ⟨hx, mem_closedBall_self (norm_nonneg _)⟩
  · exact ⟨hy, mem_closedBall.mpr (by rw [dist_eq_norm])⟩

private theorem hasFDerivWithinAt_of_holder_remainder {s : Set X} {f : X → Y}
    {x : X} {L : X →L[ℝ] Y} {α K : ℝ} (hα : 0 < α)
    (h : ∀ y ∈ s, ‖f y - f x - L (y - x)‖ ≤ K * ‖y - x‖ ^ α * ‖y - x‖) :
    HasFDerivWithinAt f L s x := by
  apply HasFDerivWithinAt.of_isLittleO
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hcont : ContinuousAt (fun y : X => K * ‖y - x‖ ^ α) x :=
    continuousAt_const.mul ((Real.continuous_rpow_const hα.le).continuousAt.comp
      ((continuous_id.sub continuous_const).norm.continuousAt (x := x)))
  have hval : K * ‖x - x‖ ^ α < c := by simp [Real.zero_rpow hα.ne', hc]
  have hev := hcont.eventually_lt continuousAt_const hval
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hev] with y hy hyc
  exact (h y hy).trans (mul_le_mul_of_nonneg_right hyc.le (norm_nonneg _))

private theorem variational_endpoint {F : X → X} {A : X → X →L[ℝ] X}
    {s U : Set X} {a b : ℝ} {α C : ℝ≥0} {K P L : ℝ}
    (hab : a ≤ b) (hα : 0 < α) (hs : Convex ℝ s) (hU : IsOpen U)
    (hA : ∀ x ∈ s, HasFDerivAt F (A x) x) (hH : HolderOnWith C α A s)
    (hK : 0 ≤ K) (hA_bound : ∀ x ∈ s, ‖A x‖ ≤ K) (hP : 0 ≤ P) (hL : 0 ≤ L)
    {φ : X → ℝ → X} {J : X → ℝ → X →L[ℝ] X}
    (hφ₀ : ∀ x ∈ U, φ x a = x) (hJ₀ : ∀ x ∈ U, J x a = ContinuousLinearMap.id ℝ X)
    (hφ : ∀ x ∈ U, ∀ t ∈ Icc a b, HasDerivWithinAt (φ x) (F (φ x t)) (Icc a b) t)
    (hJ : ∀ x ∈ U, ∀ t ∈ Icc a b,
      HasDerivWithinAt (J x) ((A (φ x t)).comp (J x t)) (Icc a b) t)
    (hmem : ∀ x ∈ U, ∀ t ∈ Icc a b, φ x t ∈ s)
    (hJ_bound : ∀ x ∈ U, ∀ t ∈ Icc a b, ‖J x t‖ ≤ P)
    (hφ_lip : ∀ x ∈ U, ∀ y ∈ U, ∀ t ∈ Icc a b, ‖φ x t - φ y t‖ ≤ L * ‖x - y‖) :
    ∀ t ∈ Icc a b, ContDiffHolderOn 1 α (fun x => φ x t) U := by
  let B := gronwallBound 0 K 1 (b - a)
  have hB : 0 ≤ B := by
    rw [← gronwallBound_x0 0 K 1]
    exact gronwallBound_mono le_rfl zero_le_one hK (sub_nonneg.mpr hab)
  have coeff (x) (hx : x ∈ U) (y) (hy : y ∈ U) (t) (ht : t ∈ Icc a b) :
      ‖A (φ x t) - A (φ y t)‖ ≤ (C : ℝ) * L ^ (α : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
    rw [← dist_eq_norm, mul_assoc, ← Real.mul_rpow hL (norm_nonneg _)]
    exact hH.dist_le_of_le (hmem x hx t ht) (hmem y hy t ht)
      (by simpa only [dist_eq_norm] using hφ_lip x hx y hy t ht)
  have hder (t) (ht : t ∈ Icc a b) (x) (hx : x ∈ U) :
      HasFDerivAt (fun y => φ y t) (J x t) x := by
    apply HasFDerivWithinAt.hasFDerivAt (s := U) _ (hU.mem_nhds hx)
    apply hasFDerivWithinAt_of_holder_remainder (K := B * (C : ℝ) * L ^ (α : ℝ) * L)
      (show (0 : ℝ) < α from hα)
    intro y hy
    let R := fun t => φ y t - φ x t - J x t (y - x)
    let err := fun t => F (φ y t) - F (φ x t) - A (φ x t) (φ y t - φ x t)
    let ε := (C : ℝ) * (L * ‖y - x‖) ^ (α : ℝ) * (L * ‖y - x‖)
    have hR (r) (hr : r ∈ Icc a b) :
        HasDerivWithinAt R (A (φ x r) (R r) + err r) (Icc a b) r := by
      have hJd : HasDerivWithinAt (fun r => J x r (y - x))
          (A (φ x r) (J x r (y - x))) (Icc a b) r := by
        simpa using (hJ x hx r hr).clm_apply (hasDerivWithinAt_const r (Icc a b) (y - x))
      have heq : A (φ x r) (R r) + err r =
          F (φ y r) - F (φ x r) - A (φ x r) (J x r (y - x)) := by
        simp only [R, err, map_sub]
        abel
      rw [heq]
      exact ((hφ y hy r hr).sub (hφ x hx r hr)).sub hJd
    have hErr (r) (hr : r ∈ Icc a b) : ‖err r‖ ≤ ε := by
      refine (taylor_holder hs hA hH (hmem x hx r hr) (hmem y hy r hr)).trans ?_
      have hle := hφ_lip y hy x hx r hr
      have hp := Real.rpow_le_rpow (norm_nonneg _) hle α.coe_nonneg
      exact mul_le_mul (mul_le_mul_of_nonneg_left hp C.coe_nonneg) hle
        (norm_nonneg _) (by positivity)
    have hR₀ : R a = 0 := by simp [R, hφ₀ x hx, hφ₀ y hy, hJ₀ x hx]
    have hRd (r) (hr : r ∈ Ico a b) : ‖A (φ x r) (R r) + err r‖ ≤ K * ‖R r‖ + ε := by
      have hr' := Ico_subset_Icc_self hr
      refine (norm_add_le _ _).trans (add_le_add ?_ (hErr r hr'))
      exact ((A (φ x r)).le_opNorm (R r)).trans
        (mul_le_mul_of_nonneg_right (hA_bound _ (hmem x hx r hr')) (norm_nonneg _))
    have est := gronwall_error hK (show 0 ≤ ε by dsimp [ε]; positivity) hR hR₀ hRd t ht
    calc
      ‖φ y t - φ x t - J x t (y - x)‖ ≤ B * ε := est
      _ = B * (C : ℝ) * L ^ (α : ℝ) * L * ‖y - x‖ ^ (α : ℝ) * ‖y - x‖ := by
        dsimp [ε]
        rw [Real.mul_rpow hL (norm_nonneg _)]
        ring
  intro t ht
  let D : ℝ≥0 := ⟨B * ((C : ℝ) * L ^ (α : ℝ) * P), by positivity⟩
  have hholder : HolderOnWith D α (fderiv ℝ (fun x => φ x t)) U := by
    apply holderOnWith_of_norm_sub_le
    intro x hx y hy
    rw [(hder t ht x hx).fderiv, (hder t ht y hy).fderiv]
    let S := fun r => J x r - J y r
    let err := fun r => (A (φ x r) - A (φ y r)).comp (J y r)
    let ε := (C : ℝ) * L ^ (α : ℝ) * ‖x - y‖ ^ (α : ℝ) * P
    have hS (r) (hr : r ∈ Icc a b) :
        HasDerivWithinAt S ((A (φ x r)).comp (S r) + err r) (Icc a b) r := by
      have heq : (A (φ x r)).comp (S r) + err r =
          (A (φ x r)).comp (J x r) - (A (φ y r)).comp (J y r) := by
        simp only [S, err, comp_sub, sub_comp]
        abel
      rw [heq]
      exact (hJ x hx r hr).sub (hJ y hy r hr)
    have hS₀ : S a = 0 := by simp [S, hJ₀ x hx, hJ₀ y hy]
    have hSd (r) (hr : r ∈ Ico a b) :
        ‖(A (φ x r)).comp (S r) + err r‖ ≤ K * ‖S r‖ + ε := by
      have hr' := Ico_subset_Icc_self hr
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (hA_bound _ (hmem x hx r hr')) (norm_nonneg _))
      · exact (opNorm_comp_le _ _).trans
          (mul_le_mul (coeff x hx y hy r hr') (hJ_bound y hy r hr') (norm_nonneg _) (by positivity))
    have est := gronwall_error hK (show 0 ≤ ε by dsimp [ε]; positivity) hS hS₀ hSd t ht
    change ‖S t‖ ≤ (D : ℝ) * ‖x - y‖ ^ (α : ℝ)
    calc
      ‖S t‖ ≤ B * ε := est
      _ = (D : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
        change B * ((C : ℝ) * L ^ (α : ℝ) * ‖x - y‖ ^ (α : ℝ) * P) =
          (B * ((C : ℝ) * L ^ (α : ℝ) * P)) * ‖x - y‖ ^ (α : ℝ)
        ring
  refine ⟨?_, fun x hx => ⟨U, hU, hx, Subset.rfl, D, holder_iterated_one hholder⟩⟩
  simpa using (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hU).2
    ⟨fun x hx => (hder t ht x hx).differentiableAt.differentiableWithinAt,
      by simp, contDiffOn_zero.mpr (hholder.continuousOn hα)⟩

private theorem picard_flow_stays {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {v : ℝ → X → X} {a b : ℝ} {t₀ : Icc a b} {x₀ : X}
    {R r L K : ℝ≥0} (h : IsPicardLindelof v t₀ x₀ R r L K) :
    ∃ φ : X → ℝ → X, ∀ x ∈ closedBall x₀ r, φ x t₀ = x ∧
      ∀ t ∈ Icc a b,
        HasDerivWithinAt (φ x) (v t (φ x t)) (Icc a b) t ∧ φ x t ∈ closedBall x₀ R := by
  classical
  choose ψ hψ using fun x hx => ODE.FunSpace.exists_isFixedPt_next (x := x) h hx
  refine ⟨fun x => if hx : x ∈ closedBall x₀ r then (ψ x hx).compProj else 0, ?_⟩
  intro x hx
  simp only [dif_pos hx]
  refine ⟨?_, fun t ht => ⟨?_, (ψ x hx).compProj_mem_closedBall h.mul_max_le⟩⟩
  · rw [ODE.FunSpace.compProj_val, ← hψ x hx, ODE.FunSpace.next_apply₀]
  · apply ODE.hasDerivWithinAt_picard_Icc t₀.2 h.continuousOn_uncurry
      (ψ x hx).continuous_compProj.continuousOn
      (fun _ _ => (ψ x hx).compProj_mem_closedBall h.mul_max_le) x ht |>.congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hψ x hx]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]

private theorem forward_lipschitz {a b : ℝ} {K : ℝ≥0} {s U : Set X}
    {F : X → X} {φ : X → ℝ → X} (hlip : LipschitzOnWith K F s)
    (hφ₀ : ∀ x ∈ U, φ x a = x)
    (hφ : ∀ x ∈ U, ∀ t ∈ Icc a b, HasDerivWithinAt (φ x) (F (φ x t)) (Icc a b) t)
    (hmem : ∀ x ∈ U, ∀ t ∈ Icc a b, φ x t ∈ s) :
    ∀ x ∈ U, ∀ y ∈ U, ∀ t ∈ Icc a b,
      ‖φ x t - φ y t‖ ≤ Real.exp (K * (b - a)) * ‖x - y‖ := by
  intro x hx y hy t ht
  have est := dist_le_of_trajectories_ODE_of_mem (v := fun _ => F) (s := fun _ => s)
    (fun _ _ => hlip) (HasDerivWithinAt.continuousOn (hφ x hx))
    (fun r hr => rightDerivative hr (hφ x hx r (Ico_subset_Icc_self hr)))
    (fun r hr => hmem x hx r (Ico_subset_Icc_self hr))
    (HasDerivWithinAt.continuousOn (hφ y hy))
    (fun r hr => rightDerivative hr (hφ y hy r (Ico_subset_Icc_self hr)))
    (fun r hr => hmem y hy r (Ico_subset_Icc_self hr))
    (δ := dist x y) (by rw [hφ₀ x hx, hφ₀ y hy]) t ht
  rw [dist_eq_norm, dist_eq_norm] at est
  refine est.trans ?_
  rw [mul_comm (Real.exp _)]
  gcongr
  exact ht.2

private theorem local_holder_flow_on_ball [CompleteSpace X]
    {F : X → X} {x₀ : X} {R K L C α : ℝ≥0}
    (hR : 0 < R) (hα : 0 < α)
    (hsmooth : ∀ x ∈ closedBall x₀ R, HasFDerivAt F (fderiv ℝ F x) x)
    (hH : HolderOnWith C α (fderiv ℝ F) (closedBall x₀ R))
    (hbound : ∀ x ∈ closedBall x₀ R, ‖fderiv ℝ F x‖ ≤ K)
    (hFbound : ∀ x ∈ closedBall x₀ R, ‖F x‖ ≤ L) :
    ∃ δ > (0 : ℝ), ∃ φ : X → ℝ → X,
      (∀ x ∈ ball x₀ ((R : ℝ) / 2), φ x 0 = x ∧
        ∀ t ∈ Ioo (-δ) δ, HasDerivAt (φ x) (F (φ x t)) t ∧ φ x t ∈ closedBall x₀ R) ∧
      ∀ t ∈ Icc 0 δ, ContDiffHolderOn 1 α (fun x => φ x t) (ball x₀ ((R : ℝ) / 2)) := by
  let r : ℝ≥0 := R / 2
  let δ : ℝ := min (R / (2 * ((L : ℝ) + 1))) (1 / (2 * (K : ℝ) + 1))
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact lt_min (by positivity) (by positivity)
  let t₀ : Icc (-δ) δ := ⟨0, by simp [hδ.le]⟩
  have hbound' (x) (hx : x ∈ closedBall x₀ R) : ‖fderiv ℝ F x‖₊ ≤ K :=
    NNReal.coe_le_coe.mp (hbound x hx)
  have hlip : LipschitzOnWith K F (closedBall x₀ R) :=
    (convex_closedBall x₀ R).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (fun x hx => (hsmooth x hx).hasFDerivWithinAt) hbound'
  have hpic : IsPicardLindelof (fun _ => F) t₀ x₀ R r L K := by
    apply IsPicardLindelof.of_time_independent hFbound hlip
    change (L : ℝ) * max (δ - 0) (0 - -δ) ≤ (R : ℝ) - r
    simp only [sub_zero, zero_sub, neg_neg, max_self, r, NNReal.coe_div, NNReal.coe_ofNat]
    have hd := (le_div_iff₀ (show 0 < 2 * ((L : ℝ) + 1) by positivity)).1
      (min_le_left ((R : ℝ) / (2 * ((L : ℝ) + 1))) (1 / (2 * (K : ℝ) + 1)))
    nlinarith [hδ.le]
  obtain ⟨φ, hφ⟩ := picard_flow_stays hpic
  let U := ball x₀ ((R : ℝ) / 2)
  have hU : U ⊆ closedBall x₀ r := ball_subset_closedBall
  have φ₀ (x) (hx : x ∈ U) : φ x 0 = x := (hφ x (hU hx)).1
  have φ' (x) (hx : x ∈ U) (t) (ht : t ∈ Icc (-δ) δ) :=
    (hφ x (hU hx)).2 t ht
  let I := ContinuousLinearMap.id ℝ X
  have getJ (x) (hx : x ∈ U) :
      ∃ J : ℝ → X →L[ℝ] X, J 0 = I ∧ ∀ t ∈ Icc (-δ) δ,
        HasDerivWithinAt J ((fderiv ℝ F (φ x t)).comp (J t)) (Icc (-δ) δ) t ∧
          ‖J t‖ ≤ 2 := by
    let A := fun t => fderiv ℝ F (φ x t)
    have hAb (t) (ht : t ∈ Icc (-δ) δ) : ‖A t‖ ≤ K :=
      hbound _ (φ' x hx t ht).2
    have hAc : ContinuousOn A (Icc (-δ) δ) :=
      (hH.continuousOn hα).comp
        (HasDerivWithinAt.continuousOn fun t ht => (φ' x hx t ht).1)
        (fun t ht => (φ' x hx t ht).2)
    have hI (J : X →L[ℝ] X) (hJ : J ∈ closedBall I 1) : ‖J‖ ≤ 2 := by
      have hJ' : ‖J - I‖ ≤ 1 := by simpa only [mem_closedBall, dist_eq_norm] using hJ
      have hI' : ‖I‖ ≤ 1 := norm_id_le
      calc
        ‖J‖ ≤ ‖J - I‖ + ‖I‖ := norm_le_norm_sub_add _ _
        _ ≤ 2 := by linarith
    have hlin : IsPicardLindelof (fun t J => (A t).comp J) t₀ I 1 0 (2 * K) K := by
      constructor
      · intro t ht
        apply LipschitzOnWith.of_dist_le_mul
        intro J _ J' _
        simp only [dist_eq_norm, ← comp_sub]
        exact (opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (hAb t ht) (norm_nonneg _))
      · intro J _
        exact hAc.clm_comp continuousOn_const
      · intro t ht J hJ
        exact (opNorm_comp_le _ _).trans (by
          push_cast
          calc
            ‖A t‖ * ‖J‖ ≤ (K : ℝ) * 2 :=
              mul_le_mul (hAb t ht) (hI J hJ) (norm_nonneg _) K.coe_nonneg
            _ = 2 * K := mul_comm _ _)
      · change ((2 * K : ℝ≥0) : ℝ) * max (δ - 0) (0 - -δ) ≤ 1 - 0
        push_cast
        simp only [sub_zero, zero_sub, neg_neg, max_self]
        have hd := (le_div_iff₀ (show 0 < 2 * (K : ℝ) + 1 by positivity)).1
          (min_le_right ((R : ℝ) / (2 * ((L : ℝ) + 1))) (1 / (2 * (K : ℝ) + 1)))
        linarith [hδ.le]
    obtain ⟨J, hJ⟩ := picard_flow_stays hlin
    have hval := hJ I (mem_closedBall_self (by simp))
    exact ⟨J I, hval.1, fun t ht => ⟨(hval.2 t ht).1, hI _ (hval.2 t ht).2⟩⟩
  classical
  choose J hJ using getJ
  let V := fun x => if hx : x ∈ U then J x hx else 0
  have hV (x) (hx : x ∈ U) : V x = J x hx := dif_pos hx
  have sub : Icc (0 : ℝ) δ ⊆ Icc (-δ) δ := Icc_subset_Icc_left (by linarith)
  have dφ (x) (hx : x ∈ U) (t) (ht : t ∈ Icc (0 : ℝ) δ) :=
    (φ' x hx t (sub ht)).1.mono sub
  have hmem (x) (hx : x ∈ U) (t) (ht : t ∈ Icc (0 : ℝ) δ) :=
    (φ' x hx t (sub ht)).2
  refine ⟨δ, hδ, φ, ?_, ?_⟩
  · exact fun x hx => ⟨φ₀ x hx, fun t ht =>
      ⟨(φ' x hx t (Ioo_subset_Icc_self ht)).1.hasDerivAt (Icc_mem_nhds ht.1 ht.2),
        (φ' x hx t (Ioo_subset_Icc_self ht)).2⟩⟩
  · exact variational_endpoint (J := V) (P := 2) hδ.le hα
      (convex_closedBall ..) isOpen_ball hsmooth hH
      K.coe_nonneg hbound (by norm_num) (Real.exp_nonneg _) φ₀
      (fun x hx => by simpa only [hV x hx] using (hJ x hx).1)
      dφ (fun x hx t ht => by simpa only [hV x hx] using ((hJ x hx).2 t (sub ht)).1.mono sub)
      hmem (fun x hx t ht => by simpa only [hV x hx] using ((hJ x hx).2 t (sub ht)).2)
      (forward_lipschitz hlip φ₀ dφ hmem)

private theorem local_holder_flow [FiniteDimensional ℝ X] {S : Set X}
    {F : X → X} {x₀ : X} {α : ℝ≥0} (h₀ : x₀ ∈ S) (hα : 0 < α)
    (hF : ContDiffHolderOn 1 α F S) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ S ∧
      ∃ δ > (0 : ℝ), ∃ φ : X → ℝ → X,
        (∀ x ∈ U, φ x 0 = x ∧
          ∀ t ∈ Ioo (-δ) δ, HasDerivAt (φ x) (F (φ x t)) t ∧ φ x t ∈ S) ∧
        ∀ t ∈ Icc 0 δ, ContDiffHolderOn 1 α (fun x => φ x t) U := by
  obtain ⟨W, hW, hW₀, hWS, C, hC⟩ := hF.2 x₀ h₀
  obtain ⟨R, hR, hRW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hW₀)
  let r : ℝ≥0 := ⟨R / 2, (half_pos hR).le⟩
  have hr : 0 < r := half_pos hR
  have hrW : closedBall x₀ r ⊆ W := (closedBall_subset_ball (half_lt_self hR)).trans hRW
  have hrS : closedBall x₀ r ⊆ S := hrW.trans hWS
  have hC' := (holder_fderiv hC).mono hrW
  have hcompact := isCompact_closedBall x₀ (r : ℝ)
  obtain ⟨K, hK⟩ := hcompact.exists_bound_of_continuousOn (hC'.continuousOn hα)
  obtain ⟨L, hL⟩ := hcompact.exists_bound_of_continuousOn (hF.1.continuousOn.mono hrS)
  have hx : x₀ ∈ closedBall x₀ (r : ℝ) := mem_closedBall_self r.coe_nonneg
  lift K to ℝ≥0 using (norm_nonneg _).trans (hK x₀ hx)
  lift L to ℝ≥0 using (norm_nonneg _).trans (hL x₀ hx)
  have hdiff (x) (hx : x ∈ closedBall x₀ r) : HasFDerivAt F (fderiv ℝ F x) x :=
    (((hF.1.mono hWS).contDiffAt (hW.mem_nhds (hrW hx))).differentiableAt one_ne_zero).hasFDerivAt
  obtain ⟨δ, hδ, φ, hsol, hreg⟩ :=
    local_holder_flow_on_ball hr hα hdiff hC' hK hL
  have hsub : ball x₀ ((r : ℝ) / 2) ⊆ S :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall (half_le_self r.coe_nonneg)).trans hrS)
  exact ⟨_, isOpen_ball, mem_ball_self (half_pos hr), hsub, δ, hδ, φ,
    fun x hx => ⟨(hsol x hx).1, fun t ht => ⟨((hsol x hx).2 t ht).1, hrS ((hsol x hx).2 t ht).2⟩⟩,
    hreg⟩



section HolderCalculus

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private def HolderNear (α : ℝ≥0) (f : X → Y) (x : X) : Prop :=
  ∃ U ∈ 𝓝 x, ∃ C : ℝ≥0, HolderOnWith C α f U

private def C1HolderAt (α : ℝ≥0) (f : X → Y) (x : X) : Prop :=
  ContDiffAt ℝ 1 f x ∧ HolderNear α (fderiv ℝ f) x

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
private theorem HolderNear.congr {α : ℝ≥0} {f g : X → Y} {x : X}
    (hf : HolderNear α f x) (hfg : f =ᶠ[𝓝 x] g) : HolderNear α g x := by
  obtain ⟨U, hU, C, hC⟩ := hf
  refine ⟨U ∩ {y | f y = g y}, inter_mem hU hfg, C, ?_⟩
  intro a ha b hb
  rw [← ha.2, ← hb.2]
  exact hC a ha.1 b hb.1

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ Z] in
private theorem HolderNear.pair {α : ℝ≥0} {f : X → Y} {g : X → Z} {x : X}
    (hf : HolderNear α f x) (hg : HolderNear α g x) :
    HolderNear α (fun u => (f u, g u)) x := by
  obtain ⟨U, hU, C, hC⟩ := hf
  obtain ⟨V, hV, D, hD⟩ := hg
  refine ⟨U ∩ V, inter_mem hU hV, max C D, ?_⟩
  apply holderOnWith_of_norm_sub_le
  intro a ha b hb
  change max ‖f a - f b‖ ‖g a - g b‖ ≤ _
  exact max_le
    (by rw [← dist_eq_norm, ← dist_eq_norm]; exact (hC.mono_const (le_max_left C D)).dist_le ha.1 hb.1)
    (by rw [← dist_eq_norm, ← dist_eq_norm]; exact (hD.mono_const (le_max_right C D)).dist_le ha.2 hb.2)

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ Z] in
private theorem HolderNear.comp {α β : ℝ≥0} {f : X → Y} {g : Y → Z} {x : X}
    (hg : HolderNear α g (f x)) (hf : HolderNear β f x) (hfc : ContinuousAt f x) :
    HolderNear (α * β) (g ∘ f) x := by
  obtain ⟨U, hU, C, hC⟩ := hf
  obtain ⟨V, hV, D, hD⟩ := hg
  exact ⟨U ∩ f ⁻¹' V, inter_mem hU (hfc.preimage_mem_nhds hV), _,
    hD.comp (hC.mono inter_subset_left) (fun _ ha => ha.2)⟩

private theorem holderNear_one {f : X → Y} {x : X} (hf : ContDiffAt ℝ 1 f x) :
    HolderNear 1 f x := by
  obtain ⟨K, U, hU, hK⟩ := hf.exists_lipschitzOnWith
  exact ⟨U, hU, K, hK.holderOnWith⟩

private theorem holderNear_of_contDiffAt {α : ℝ≥0} (hα : α ≤ 1)
    {f : X → Y} {x : X} (hf : ContDiffAt ℝ 1 f x) : HolderNear α f x := by
  obtain ⟨U, hU, K, hK⟩ := holderNear_one hf
  let V := U ∩ ball x 1
  have hV : V ∈ 𝓝 x := inter_mem hU (ball_mem_nhds _ zero_lt_one)
  have hdiam (a) (ha : a ∈ V) (b) (hb : b ∈ V) : edist a b ≤ (2 : ℝ≥0) := by
    have h := (dist_triangle_right a b x).trans
      (add_le_add (mem_ball.mp ha.2).le (mem_ball.mp hb.2).le)
    rw [edist_nndist, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nndist]
    push_cast
    linarith
  exact ⟨V, hV, _, HolderOnWith.of_le hdiam (hK.mono inter_subset_left) hα⟩

private theorem C1HolderAt.of_contDiffAt {α : ℝ≥0} (hα : α ≤ 1)
    {f : X → Y} {x : X} (hf : ContDiffAt ℝ 2 f x) : C1HolderAt α f x :=
  ⟨hf.of_le (by norm_num), holderNear_of_contDiffAt hα (hf.fderiv_right (by norm_num))⟩

private theorem C1HolderAt.pair {α : ℝ≥0} {f : X → Y} {g : X → Z} {x : X}
    (hf : C1HolderAt α f x) (hg : C1HolderAt α g x) :
    C1HolderAt α (fun u => (f u, g u)) x := by
  refine ⟨hf.1.prodMk hg.1, ?_⟩
  let A := (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := X) (F := Y) (G := Z) ℝ).toContinuousLinearEquiv
  have hA : HolderNear 1 A ((fderiv ℝ f x), fderiv ℝ g x) :=
    holderNear_one A.toContinuousLinearMap.contDiff.contDiffAt
  have hpair : ContinuousAt (fun u => (fderiv ℝ f u, fderiv ℝ g u)) x :=
    (hf.1.continuousAt_fderiv one_ne_zero).prodMk (hg.1.continuousAt_fderiv one_ne_zero)
  have h := hA.comp (x := x) (f := fun u => (fderiv ℝ f u, fderiv ℝ g u))
    (hf.2.pair hg.2) hpair
  rw [one_mul] at h
  apply h.congr
  filter_upwards [hf.1.eventually (by simp), hg.1.eventually (by simp)] with u hu hv
  exact ((hu.differentiableAt one_ne_zero).fderiv_prodMk (hv.differentiableAt one_ne_zero)).symm

private theorem C1HolderAt.comp {α : ℝ≥0} {f : X → Y} {g : Y → Z} {x : X}
    (hg : C1HolderAt α g (f x)) (hf : C1HolderAt α f x) :
    C1HolderAt α (g ∘ f) x := by
  refine ⟨hg.1.comp x hf.1, ?_⟩
  have hg' := hg.2.comp (holderNear_one hf.1) hf.1.continuousAt
  rw [mul_one] at hg'
  let P : (Y →L[ℝ] Z) × (X →L[ℝ] Y) → (X →L[ℝ] Z) := fun p => p.1.comp p.2
  have hp' : ContDiff ℝ 1 P :=
    (((compL ℝ X Y Z).contDiff.comp contDiff_fst).clm_apply contDiff_snd)
  let R : X → (Y →L[ℝ] Z) × (X →L[ℝ] Y) := fun u => (fderiv ℝ g (f u), fderiv ℝ f u)
  have hR : ContinuousAt R x :=
    ((hg.1.continuousAt_fderiv one_ne_zero).comp hf.1.continuousAt).prodMk
      (hf.1.continuousAt_fderiv one_ne_zero)
  have h := (holderNear_one (hp'.contDiffAt (x := R x))).comp (hg'.pair hf.2) hR
  rw [one_mul] at h
  apply h.congr
  have he : ∀ᶠ u in 𝓝 x, ContDiffAt ℝ 1 g (f u) :=
    hf.1.continuousAt.eventually (hg.1.eventually (by simp))
  filter_upwards [he, hf.1.eventually (by simp)] with u hu hv
  exact (fderiv_comp u (hu.differentiableAt one_ne_zero) (hv.differentiableAt one_ne_zero)).symm

private theorem c1HolderAt_of_on {α : ℝ≥0} {f : X → Y} {s : Set X} {x : X}
    (h : ContDiffHolderOn 1 α f s) (hx : x ∈ s) : C1HolderAt α f x := by
  obtain ⟨U, hU, hxU, hUs, C, hC⟩ := h.2 x hx
  have hmem := hU.mem_nhds hxU
  exact ⟨h.1.contDiffAt (mem_of_superset hmem hUs), U, hmem, C, holder_fderiv hC⟩

private theorem contDiffHolderOn_of_at {α : ℝ≥0} {f : X → Y} {s : Set X}
    (hs : IsOpen s) (h : ∀ x ∈ s, C1HolderAt α f x) : ContDiffHolderOn 1 α f s := by
  refine ⟨fun x hx => (h x hx).1.contDiffWithinAt, fun x hx => ?_⟩
  obtain ⟨U, hU, C, hC⟩ := (h x hx).2
  obtain ⟨V, hVU, hV, hxV⟩ := _root_.mem_nhds_iff.mp (inter_mem hU (hs.mem_nhds hx))
  exact ⟨V, hV, hxV, hVU.trans inter_subset_right, C,
    holder_iterated_one (hC.mono (hVU.trans inter_subset_left))⟩

private theorem c1HolderAt_fderiv_of_two {α : ℝ≥0} {f : X → Y} {s : Set X} {x : X}
    (h : ContDiffHolderOn 2 α f s) (hx : x ∈ s) : C1HolderAt α (fderiv ℝ f) x := by
  obtain ⟨U, hU, hxU, hUs, C, hC⟩ := h.2 x hx
  have hmem := hU.mem_nhds hxU
  refine ⟨(h.1.contDiffAt (mem_of_superset hmem hUs)).fderiv_right (by norm_num),
    U, hmem, C, holder_fderiv ?_⟩
  apply holderOnWith_of_norm_sub_le
  intro y hy z hz
  let A := continuousMultilinearCurryRightEquiv' ℝ 1 X Y
  have heq (u : X) : A (iteratedFDeriv ℝ 2 f u) = iteratedFDeriv ℝ 1 (fderiv ℝ f) u := by
    change A (iteratedFDeriv ℝ (1 + 1) f u) = _
    rw [iteratedFDeriv_succ_eq_comp_right]
    exact A.apply_symm_apply _
  rw [← heq y, ← heq z]
  have hab : A (iteratedFDeriv ℝ 2 f y - iteratedFDeriv ℝ 2 f z) =
      A (iteratedFDeriv ℝ 2 f y) - A (iteratedFDeriv ℝ 2 f z) :=
    A.toLinearEquiv.map_sub _ _
  rw [← hab, A.norm_map]
  simpa only [dist_eq_norm] using hC.dist_le hy hz

private theorem C1HolderAt.clm_apply {α : ℝ≥0} (hα : α ≤ 1)
    {f : X → Y →L[ℝ] Z} {g : X → Y} {x : X}
    (hf : C1HolderAt α f x) (hg : C1HolderAt α g x) :
    C1HolderAt α (fun u => f u (g u)) x := by
  have h : ContDiff ℝ 2 (fun p : (Y →L[ℝ] Z) × Y => p.1 p.2) :=
    isBoundedBilinearMap_apply.contDiff
  exact (C1HolderAt.of_contDiffAt hα h.contDiffAt).comp (hf.pair hg)

private theorem contDiff_flip {n : ℕ∞ω} :
    ContDiff ℝ n (fun f : Y →L[ℝ] Y →L[ℝ] Z => f.flip) := by
  let A : (Y →L[ℝ] Y →L[ℝ] Z) →L[ℝ] (Y →L[ℝ] Y →L[ℝ] Z) :=
    (ContinuousLinearMap.flipₗᵢ ℝ Y Y Z).toContinuousLinearEquiv.toContinuousLinearMap
  change ContDiff ℝ n A
  exact ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Y →L[ℝ] Y →L[ℝ] Z)
    (F := Y →L[ℝ] Y →L[ℝ] Z) A

private theorem C1HolderAt.clm_flip {α : ℝ≥0} (hα : α ≤ 1)
    {f : X → Y →L[ℝ] Y →L[ℝ] Z} {x : X} (hf : C1HolderAt α f x) :
    C1HolderAt α (fun u => (f u).flip) x :=
  (C1HolderAt.of_contDiffAt hα (contDiff_flip (Y := Y) (Z := Z)).contDiffAt).comp hf

end HolderCalculus

section
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]

private noncomputable def metricMap (g : MetricField E M) (q : M) (x : E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  let e := extChartAt 𝓘(ℝ, E) q
  let D := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y : E => e.symm y) x
  (compL ℝ E E ℝ).flip D ∘L (g (e.symm x)).comp D

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem metricMap_apply (g : MetricField E M) (q : M) (x u w : E) :
    metricMap g q x u w = metricInChart g q x u w := rfl

omit [FiniteDimensional ℝ E] in
private theorem chartVelocity_inj {q : M} {x : E}
    (hx : x ∈ (extChartAt 𝓘(ℝ, E) q).target) :
    Function.Injective (chartVelocity (extChartAt 𝓘(ℝ, E) q) x) := by
  have h := isInvertible_mfderivWithin_extChartAt_symm hx
  rw [show range (𝓘(ℝ, E) : E → E) = univ by exact range_id, mfderivWithin_univ] at h
  obtain ⟨e, he⟩ := h
  change Function.Injective
    (⇑(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q).symm x))
  rw [← he]
  exact e.injective

private theorem metricMap_invertible {g : MetricField E M} {α : ℝ≥0}
    (hg : IsHolderRiemannianMetric α g) {q : M} {x : E}
    (hx : x ∈ (extChartAt 𝓘(ℝ, E) q).target) :
    (metricMap g q x).IsInvertible := by
  let B := metricMap g q x
  have hpos (u : E) (hu : u ≠ 0) : 0 < B u u := by
    rw [metricMap_apply]
    apply hg.2.1
    have hi := chartVelocity_inj hx
    have hzero : chartVelocity (extChartAt 𝓘(ℝ, E) q) x 0 = 0 := map_zero _
    exact fun hh => hu (hi (hh.trans hzero.symm))
  have hker (u : E) (hu : B u = 0) : u = 0 := by
    by_contra hn
    simpa [hu] using hpos u hn
  have hinj : Function.Injective B := by
    intro u v heq
    apply sub_eq_zero.mp
    exact hker (u - v) (by simp [map_sub, heq])
  let C : Module.Dual ℝ E ≃ₗ[ℝ] (E →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
  have : FiniteDimensional ℝ (E →L[ℝ] ℝ) := C.finiteDimensional
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) :=
    (Subspace.dual_finrank_eq).symm.trans C.finrank_eq
  let e := (B.toLinearMap.linearEquivOfInjective hinj hdim).toContinuousLinearEquiv
  refine ⟨e, ?_⟩
  ext u w
  change B.toLinearMap.linearEquivOfInjective hinj hdim u w = B u w
  rw [LinearMap.linearEquivOfInjective_apply]
  rfl
  
omit [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem metricMap_contDiffOn {g : MetricField E M} {α : ℝ≥0}
    (hg : IsHolderRiemannianMetric α g) (q : M) :
    ContDiffOn ℝ 2 (metricMap g q) (extChartAt 𝓘(ℝ, E) q).target := by
  refine contDiffOn_clm_apply.mpr fun u => contDiffOn_clm_apply.mpr fun w => ?_
  exact (hg.2.2 q u w).1

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem metricInChart_hasFDerivAt {g : MetricField E M} {α : ℝ≥0}
    (hg : IsHolderRiemannianMetric α g) {q : M} {x u w : E}
    (hx : x ∈ (extChartAt 𝓘(ℝ, E) q).target) :
    HasFDerivAt (fun y => metricInChart g q y u w)
      ((ContinuousLinearMap.apply ℝ ℝ w).comp
        ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) u).comp (fderiv ℝ (metricMap g q) x))) x := by
  have hg' : ContDiffAt ℝ 2 (metricMap g q) x :=
    (metricMap_contDiffOn hg q).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) q).mem_nhds hx)
  have hd := (hg'.differentiableAt (by norm_num)).hasFDerivAt
  simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, metricMap_apply]
    using (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) u).hasFDerivAt.comp x hd)

private noncomputable def chartAcceleration (g : MetricField E M) (q : M) (x v : E) : E :=
  let D := fderiv ℝ (metricMap g q) x
  let B := (D.flip v).flip v
  (metricMap g q x).inverse ((1 / 2 : ℝ) • B - D v v)

private theorem chartAcceleration_iff {g : MetricField E M} {α : ℝ≥0}
    (hg : IsHolderRiemannianMetric α g) {q : M} {x v a : E}
    (hx : x ∈ (extChartAt 𝓘(ℝ, E) q).target) :
    GeodesicEquation g q x v a ↔ a = chartAcceleration g q x v := by
  let G := metricMap g q x
  let D := fderiv ℝ (metricMap g q) x
  let B := (D.flip v).flip v
  have hG := metricMap_invertible hg hx
  have eqn : GeodesicEquation g q x v a ↔ G a = (1 / 2 : ℝ) • B - D v v := by
    unfold GeodesicEquation
    constructor
    · intro h
      ext w
      have hw := h w
      rw [(metricInChart_hasFDerivAt (u := v) (w := w) hg hx).fderiv,
        (metricInChart_hasFDerivAt (u := v) (w := v) hg hx).fderiv, ← metricMap_apply] at hw
      change 2 * G a w + 2 * D v v w - D w v v = 0 at hw
      change G a w = (1 / 2 : ℝ) * D w v v - D v v w
      linarith
    · intro h w
      have hw := congrArg (fun f : E →L[ℝ] ℝ => f w) h
      rw [(metricInChart_hasFDerivAt (u := v) (w := w) hg hx).fderiv,
        (metricInChart_hasFDerivAt (u := v) (w := v) hg hx).fderiv, ← metricMap_apply]
      change G a w = (1 / 2 : ℝ) * D w v v - D v v w at hw
      change 2 * G a w + 2 * D v v w - D w v v = 0
      linarith
  rw [eqn]
  change G a = (1 / 2 : ℝ) • B - D v v ↔ a = G.inverse ((1 / 2 : ℝ) • B - D v v)
  rw [eq_comm (a := G a), eq_comm (a := a)]
  exact hG.inverse_apply_eq.symm

private noncomputable def chartSpray (g : MetricField E M) (q : M) (z : E × E) : E × E :=
  (z.2, chartAcceleration g q z.1 z.2)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem contDiffOn_flip {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : E → A →L[ℝ] A →L[ℝ] B} {s : Set E} (h : ContDiffOn ℝ 1 f s) :
    ContDiffOn ℝ 1 (fun x => (f x).flip) s :=
  (contDiff_flip (Y := A) (Z := B)).comp_contDiffOn h

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem chartSpray_contDiffOn {g : MetricField E M} {α : ℝ≥0}
    (hg : IsHolderRiemannianMetric α g) (q : M) :
    ContDiffOn ℝ 1 (chartSpray g q) ((extChartAt 𝓘(ℝ, E) q).target ×ˢ univ) := by
  let U := (extChartAt 𝓘(ℝ, E) q).target
  have hU : IsOpen U := isOpen_extChartAt_target q
  have hG := metricMap_contDiffOn hg q
  have hD := hG.fderiv_of_isOpen hU (m := 1) (by norm_num)
  have hinv : ContDiffOn ℝ 1 (fun x => (metricMap g q x).inverse) U := by
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    exact (metricMap_invertible hg hx).contDiffAt_map_inverse.comp x
      ((hG.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).contDiffAt (hU.mem_nhds hx))
  let V := U ×ˢ (univ : Set E)
  have hf : MapsTo Prod.fst V U := fun _ hx => hx.1
  have hI := hinv.comp contDiffOn_fst hf
  have hB := hD.comp contDiffOn_fst hf
  have hf' := (contDiffOn_flip (E := E × E) hB).clm_apply contDiffOn_snd
  have hf'' := (contDiffOn_flip (E := E × E) hf').clm_apply contDiffOn_snd
  exact contDiffOn_snd.prodMk
    (hI.clm_apply ((hf''.const_smul (1 / 2 : ℝ)).sub
      ((hB.clm_apply contDiffOn_snd).clm_apply contDiffOn_snd)))

private def SolvesGeodesicOn (g : MetricField E M) (γ : ℝ → M) (s : Set ℝ) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 2 γ s ∧
    ∀ t ∈ s, ∀ q : M, γ t ∈ (extChartAt 𝓘(ℝ, E) q).source →
      let x : ℝ → E := fun u => extChartAt 𝓘(ℝ, E) q (γ u)
      GeodesicEquation g q (x t) (deriv x t) (deriv (deriv x) t)

omit [FiniteDimensional ℝ E] in
private theorem coordCurve_contDiffAt {γ : ℝ → M} {q : M} {t : ℝ} {s : Set ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 2 γ s) (hs : s ∈ 𝓝 t)
    (hsrc : γ t ∈ (extChartAt 𝓘(ℝ, E) q).source) :
    ContDiffAt ℝ 2 (fun u => extChartAt 𝓘(ℝ, E) q (γ u)) t := by
  exact ((contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (x := q) (by simpa using hsrc)).comp t
    (hγ.contMDiffAt hs)).contDiffAt

omit [FiniteDimensional ℝ E] in
private theorem coordCurve_deriv {γ : ℝ → M} {q : M} {t : ℝ} {s : Set ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 2 γ s) (hs : s ∈ 𝓝 t)
    (hsrc : γ t ∈ (extChartAt 𝓘(ℝ, E) q).source) :
    deriv (fun u => extChartAt 𝓘(ℝ, E) q (γ u)) t =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q) (γ t)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1) := by
  have hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2 (extChartAt 𝓘(ℝ, E) q) (γ t) :=
    contMDiffAt_extChartAt' (by simpa using hsrc)
  change fderiv ℝ ((extChartAt 𝓘(ℝ, E) q) ∘ γ) t 1 = _
  rw [← mfderiv_eq_fderiv]
  exact mfderiv_comp_apply t (hc.mdifferentiableAt (by norm_num))
    ((hγ.contMDiffAt hs).mdifferentiableAt (by norm_num)) 1

private noncomputable def chartPhase (q : M) (γ : ℝ → M) (t : ℝ) : E × E :=
  let x : ℝ → E := fun u => extChartAt 𝓘(ℝ, E) q (γ u)
  (x t, deriv x t)

private theorem chartPhase_solves {g : MetricField E M} {α : ℝ≥0}
    (hg : IsHolderRiemannianMetric α g) {γ : ℝ → M} {q : M} {t : ℝ} {s : Set ℝ}
    (hγ : SolvesGeodesicOn g γ s) (hs : s ∈ 𝓝 t)
    (hsrc : γ t ∈ (extChartAt 𝓘(ℝ, E) q).source) :
    HasDerivAt (chartPhase q γ) (chartSpray g q (chartPhase q γ t)) t := by
  let x : ℝ → E := fun u => extChartAt 𝓘(ℝ, E) q (γ u)
  have hx : ContDiffAt ℝ 2 x t := coordCurve_contDiffAt hγ.1 hs hsrc
  have hx' : ContDiffAt ℝ 1 (deriv x) t := hx.derivWithin (by norm_num)
  have ha : deriv (deriv x) t = chartAcceleration g q (x t) (deriv x t) :=
    (chartAcceleration_iff hg ((extChartAt 𝓘(ℝ, E) q).map_source hsrc)).mp
      (hγ.2 t (mem_of_mem_nhds hs) q hsrc)
  change HasDerivAt (fun u => (x u, deriv x u))
    (deriv x t, chartAcceleration g q (x t) (deriv x t)) t
  rw [← ha]
  exact ((hx.differentiableAt (by norm_num)).hasDerivAt).prodMk
    ((hx'.differentiableAt (by norm_num)).hasDerivAt)

private theorem geodesic_germ_unique {g : MetricField E M} {α : ℝ≥0}
    (hg : IsHolderRiemannianMetric α g) {γ η : ℝ → M} {q : M} {t : ℝ} {s : Set ℝ}
    (hγ : SolvesGeodesicOn g γ s) (hη : SolvesGeodesicOn g η s) (hs : s ∈ 𝓝 t)
    (hγq : γ t ∈ (extChartAt 𝓘(ℝ, E) q).source)
    (hηq : η t ∈ (extChartAt 𝓘(ℝ, E) q).source)
    (heq : chartPhase (E := E) q γ t = chartPhase q η t) : γ =ᶠ[𝓝 t] η := by
  let e := extChartAt 𝓘(ℝ, E) q
  have hopen : IsOpen (e.target ×ˢ (univ : Set E)) :=
    (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) q).prod isOpen_univ
  have hz : chartPhase q γ t ∈ e.target ×ˢ (univ : Set E) :=
    ⟨e.map_source hγq, mem_univ _⟩
  obtain ⟨K, V, hV, hlip⟩ :=
    ((chartSpray_contDiffOn hg q).contDiffAt (hopen.mem_nhds hz)).exists_lipschitzOnWith
  have hsource {ζ : ℝ → M} (hζ : SolvesGeodesicOn g ζ s) (hq : ζ t ∈ e.source) :
      ∀ᶠ u in 𝓝 t, ζ u ∈ e.source :=
    (hζ.1.contMDiffAt hs).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := 𝓘(ℝ, E)) q).mem_nhds hq)
  have hphase {ζ : ℝ → M} (hζ : SolvesGeodesicOn g ζ s) (hq : ζ t ∈ e.source)
      (hV' : V ∈ 𝓝 (chartPhase q ζ t)) :
      ∀ᶠ u in 𝓝 t, HasDerivAt (chartPhase q ζ) (chartSpray g q (chartPhase q ζ u)) u ∧
        chartPhase q ζ u ∈ V := by
    refine Filter.Eventually.and ?_
      ((chartPhase_solves hg hζ hs hq).continuousAt.preimage_mem_nhds hV')
    filter_upwards [eventually_eventually_nhds.2 hs, hsource hζ hq] with u hu huq
    exact chartPhase_solves hg hζ hu huq
  have hloc : chartPhase q γ =ᶠ[𝓝 t] chartPhase q η :=
    ODE_solution_unique_of_eventually (v := fun _ => chartSpray g q) (s := fun _ => V)
      (.of_forall fun _ => hlip) (hphase hγ hγq hV) (hphase hη hηq (heq ▸ hV)) heq
  filter_upwards [hloc, hsource hγ hγq, hsource hη hηq] with u hu huγ huη
  have hp : e (γ u) = e (η u) := congrArg Prod.fst hu
  rw [← e.left_inv huγ, hp, e.left_inv huη]

private theorem geodesic_unique_on [T2Space M] {g : MetricField E M} {α : ℝ≥0}
    (hg : IsHolderRiemannianMetric α g) {γ η : ℝ → M} {t : ℝ} {s : Set ℝ}
    (hγ : SolvesGeodesicOn g γ s) (hη : SolvesGeodesicOn g η s)
    (hopen : IsOpen s) (hconn : IsPreconnected s) (ht : t ∈ s)
    (hp : γ t = η t)
    (hv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1 = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) η t 1) :
    EqOn γ η s := by
  let A : Set ℝ := {u | γ =ᶠ[𝓝 u] η}
  have hA : IsOpen A := isOpen_iff_mem_nhds.mpr fun _ hu => eventually_eventually_nhds.2 hu
  have hmem : t ∈ A := by
    let q := γ t
    have hγq : γ t ∈ (extChartAt 𝓘(ℝ, E) q).source := mem_extChartAt_source q
    have hηq : η t ∈ (extChartAt 𝓘(ℝ, E) q).source := hp ▸ hγq
    have hs := hopen.mem_nhds ht
    apply geodesic_germ_unique hg hγ hη hs hγq hηq
    refine Prod.ext (congrArg (extChartAt 𝓘(ℝ, E) q) hp) ?_
    change deriv (fun u => extChartAt 𝓘(ℝ, E) q (γ u)) t =
      deriv (fun u => extChartAt 𝓘(ℝ, E) q (η u)) t
    rw [coordCurve_deriv hγ.1 hs hγq, coordCurve_deriv hη.1 hs hηq]
    exact congrArg₂ (fun (r : M) (u : E) =>
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q) r u) hp hv
  have hclosed : closure A ∩ s ⊆ A := by
    intro u hu
    have hs := hopen.mem_nhds hu.2
    have hfreq := mem_closure_iff_frequently.mp hu.1
    have hpeq : γ u = η u := tendsto_nhds_unique_of_frequently_eq
      (hγ.1.contMDiffAt hs).continuousAt (hη.1.contMDiffAt hs).continuousAt
      (hfreq.mono fun _ (ha : _ ∈ A) => ha.eq_of_nhds)
    let q := γ u
    have hγq : γ u ∈ (extChartAt 𝓘(ℝ, E) q).source := mem_extChartAt_source q
    have hηq : η u ∈ (extChartAt 𝓘(ℝ, E) q).source := hpeq ▸ hγq
    apply geodesic_germ_unique hg hγ hη hs hγq hηq
    apply tendsto_nhds_unique_of_frequently_eq
      (chartPhase_solves hg hγ hs hγq).continuousAt
      (chartPhase_solves hg hη hs hηq).continuousAt
    exact hfreq.mono fun v (ha : v ∈ A) => by
      have h := ha.fun_comp (extChartAt 𝓘(ℝ, E) q)
      exact Prod.ext h.eq_of_nhds h.deriv_eq
  intro u hu
  have hsub := hconn.subset_of_closure_inter_subset hA ⟨t, ht, hmem⟩ hclosed
  have h : u ∈ A := hsub hu
  exact h.eq_of_nhds

private theorem timeOneGeodesic_unique [T2Space M] {g : MetricField E M} {α : ℝ≥0}
    (hg : IsHolderRiemannianMetric α g) {p : M} {v : TangentSpace 𝓘(ℝ, E) p}
    {γ η : ℝ → M} (hγ : IsTimeOneGeodesic g p v γ) (hη : IsTimeOneGeodesic g p v η) :
    γ 1 = η 1 := by
  obtain ⟨a, b, ha, hb, hp, hv, hγd, hγe⟩ := hγ
  obtain ⟨c, d, hc, hd, hp', hv', hηd, hηe⟩ := hη
  let s := Ioo (max a c) (min b d)
  have hsa : s ⊆ Ioo a b := fun _ h => ⟨(le_max_left _ _).trans_lt h.1, h.2.trans_le (min_le_left _ _)⟩
  have hsc : s ⊆ Ioo c d := fun _ h => ⟨(le_max_right _ _).trans_lt h.1, h.2.trans_le (min_le_right _ _)⟩
  have hγ : SolvesGeodesicOn g γ s := ⟨hγd.mono hsa, fun t ht => hγe t (hsa ht)⟩
  have hη : SolvesGeodesicOn g η s := ⟨hηd.mono hsc, fun t ht => hηe t (hsc ht)⟩
  have h₀ : (0 : ℝ) ∈ s := ⟨max_lt ha hc, lt_min (by linarith) (by linarith)⟩
  have h₁ : (1 : ℝ) ∈ s := ⟨max_lt (by linarith) (by linarith), lt_min hb hd⟩
  exact geodesic_unique_on hg hγ hη isOpen_Ioo isPreconnected_Ioo h₀
    (hp.trans hp'.symm) (hv.trans hv'.symm) h₁

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem metricMap_holder {g : MetricField E M} {α : ℝ≥0}
    (hg : IsHolderRiemannianMetric α g) (q : M) :
    ContDiffHolderOn 2 α (metricMap g q) (extChartAt 𝓘(ℝ, E) q).target := by
  classical
  let s := (extChartAt 𝓘(ℝ, E) q).target
  have hs : IsOpen s := isOpen_extChartAt_target q
  have hG := metricMap_contDiffOn hg q
  refine ⟨hG, fun x hx => ?_⟩
  let b := Module.finBasis ℝ E
  have hpair (i j : Fin (Module.finrank ℝ E)) := (hg.2.2 q (b i) (b j)).2 x hx
  choose U hU hxU hUs C hC using hpair
  let V := s ∩ ⋂ i, ⋂ j, U i j
  have hopen : IsOpen V := hs.inter (isOpen_iInter_of_finite fun i =>
    isOpen_iInter_of_finite (hU i))
  have hxV : x ∈ V := ⟨hx, mem_iInter.mpr fun i => mem_iInter.mpr (hxU i)⟩
  have hVs : V ⊆ s := inter_subset_left
  obtain ⟨K, hK, hb₁⟩ := b.exists_opNorm_le (F := E →L[ℝ] ℝ)
  obtain ⟨L, hL, hb₂⟩ := b.exists_opNorm_le (F := ℝ)
  let D : ℝ≥0 := ∑ i, ∑ j, C i j
  let B : ℝ≥0 := ⟨K * L, mul_nonneg hK.le hL.le⟩
  refine ⟨V, hopen, hxV, hVs, B * D, ?_⟩
  apply holderOnWith_of_norm_sub_le
  intro y hy z hz
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro m
  let T := (iteratedFDeriv ℝ 2 (metricMap g q) y -
    iteratedFDeriv ℝ 2 (metricMap g q) z) m
  let d := (D : ℝ) * ‖y - z‖ ^ (α : ℝ) * ∏ k, ‖m k‖
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hcoeff (i j : Fin (Module.finrank ℝ E)) : ‖T (b i) (b j)‖ ≤ d := by
    let S := (ContinuousLinearMap.apply ℝ ℝ (b j)).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (b i))
    have hcalc {u : E} (hu : u ∈ s) :
        iteratedFDeriv ℝ 2 (fun v => metricInChart g q v (b i) (b j)) u m =
          iteratedFDeriv ℝ 2 (metricMap g q) u m (b i) (b j) := by
      have he := S.iteratedFDeriv_comp_left (hG.contDiffAt (hs.mem_nhds hu)) (i := 2)
        (by norm_num : (2 : ℕ∞ω) ≤ 2)
      exact congrArg (fun A : E [×2]→L[ℝ] ℝ => A m) he
    have hcy : y ∈ U i j := mem_iInter.mp (mem_iInter.mp hy.2 i) j
    have hcz : z ∈ U i j := mem_iInter.mp (mem_iInter.mp hz.2 i) j
    have hD : C i j ≤ D :=
      (Finset.single_le_sum (fun k _ => show 0 ≤ C i k from zero_le) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun k _ => show 0 ≤ ∑ j, C k j from zero_le) (Finset.mem_univ i))
    have hdist := (hC i j).dist_le hcy hcz
    rw [dist_eq_norm, dist_eq_norm] at hdist
    change ‖iteratedFDeriv ℝ 2 (metricMap g q) y m (b i) (b j) -
      iteratedFDeriv ℝ 2 (metricMap g q) z m (b i) (b j)‖ ≤ d
    rw [← hcalc hy.1, ← hcalc hz.1]
    let D' := iteratedFDeriv ℝ 2 (fun v => metricInChart g q v (b i) (b j)) y -
      iteratedFDeriv ℝ 2 (fun v => metricInChart g q v (b i) (b j)) z
    change ‖D' m‖ ≤ d
    refine (D'.le_opNorm m).trans ?_
    change ‖iteratedFDeriv ℝ 2 (fun v => metricInChart g q v (b i) (b j)) y -
      iteratedFDeriv ℝ 2 (fun v => metricInChart g q v (b i) (b j)) z‖ *
        (∏ k, ‖m k‖) ≤ d
    dsimp [d]
    gcongr
    exact hdist.trans (by gcongr)
  change ‖T‖ ≤ _
  calc
    ‖T‖ ≤ K * (L * d) := hb₁ (mul_nonneg hL.le hd) fun i => hb₂ hd (hcoeff i)
    _ = _ := by change K * (L * d) = (K * L * (D : ℝ)) * ‖y - z‖ ^ (α : ℝ) * ∏ k, ‖m k‖
                dsimp [d]
                ring




section

noncomputable local instance (priority := 1100) :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

noncomputable local instance (priority := 1100) :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1100000 in
private theorem christoffel_covector_holder {α : ℝ≥0} (hα : α ≤ 1)
    {D : X → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ} {v : X → E} {x : X}
    (hD : C1HolderAt α D x) (hv : C1HolderAt α v x) :
    C1HolderAt α (fun u => (1 / 2 : ℝ) • ((D u).flip (v u)).flip (v u) - D u (v u) (v u)) x := by
  have hL : C1HolderAt α (fun u => (D u).flip) x := hD.clm_flip hα
  have hM : C1HolderAt α (fun u => (D u).flip (v u)) x := hL.clm_apply hα hv
  have hR : C1HolderAt α (fun u => ((D u).flip (v u)).flip) x := hM.clm_flip hα
  have hA : C1HolderAt α (fun u => ((D u).flip (v u)).flip (v u)) x := hR.clm_apply hα hv
  have hD' : C1HolderAt α (fun u => D u (v u)) x := hD.clm_apply hα hv
  have hB : C1HolderAt α (fun u => D u (v u) (v u)) x := hD'.clm_apply hα hv
  let P : (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ) → E →L[ℝ] ℝ := fun p =>
    (1 / 2 : ℝ) • p.1 - p.2
  have hP : ContDiff ℝ 2 P := (contDiff_fst.const_smul (1 / 2 : ℝ)).sub contDiff_snd
  let G : X → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ) := fun u =>
    (((D u).flip (v u)).flip (v u), D u (v u) (v u))
  have hpair : C1HolderAt α G x := hA.pair hB
  exact (C1HolderAt.of_contDiffAt hα (hP.contDiffAt (x := G x))).comp hpair

set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1100000 in
private theorem chartSpray_holder {g : MetricField E M} {α : ℝ≥0}
    (hα : α ≤ 1) (hg : IsHolderRiemannianMetric α g) (q : M) :
    ContDiffHolderOn 1 α (chartSpray g q) ((extChartAt 𝓘(ℝ, E) q).target ×ˢ univ) := by
  let U := (extChartAt 𝓘(ℝ, E) q).target
  have hU : IsOpen U := isOpen_extChartAt_target q
  apply contDiffHolderOn_of_at (hU.prod isOpen_univ)
  intro z hz
  have hfst : C1HolderAt α Prod.fst z := C1HolderAt.of_contDiffAt hα contDiff_fst.contDiffAt
  have hsnd : C1HolderAt α Prod.snd z := C1HolderAt.of_contDiffAt hα contDiff_snd.contDiffAt
  have hG : C1HolderAt α (metricMap g q) z.1 :=
    C1HolderAt.of_contDiffAt hα ((metricMap_contDiffOn hg q).contDiffAt (hU.mem_nhds hz.1))
  have hD : C1HolderAt α (fun u : E × E => fderiv ℝ (metricMap g q) u.1) z :=
    (c1HolderAt_fderiv_of_two (metricMap_holder hg q) hz.1).comp hfst
  have hI' : C1HolderAt α (fun A : E →L[ℝ] E →L[ℝ] ℝ => A.inverse) (metricMap g q z.1) :=
    C1HolderAt.of_contDiffAt hα (metricMap_invertible hg hz.1).contDiffAt_map_inverse
  have hI : C1HolderAt α (fun v : E × E => (metricMap g q v.1).inverse) z :=
    hI'.comp (x := z) (f := metricMap g q ∘ Prod.fst) (hG.comp hfst)
  have ha : C1HolderAt α (fun u : E × E => chartAcceleration g q u.1 u.2) z :=
    hI.clm_apply hα (christoffel_covector_holder hα hD hsnd)
  exact hsnd.pair ha

end

omit [FiniteDimensional ℝ E] in
private theorem metric_pullback_fderiv {B : E → E →L[ℝ] E →L[ℝ] ℝ} {T : E → E}
    {x v w d : E} (hB : DifferentiableAt ℝ B (T x)) (hT : ContDiffAt ℝ 2 T x) :
    let P := fderiv ℝ T x
    let H := fderiv ℝ (fderiv ℝ T) x
    fderiv ℝ (fun u => B (T u) (fderiv ℝ T u v) (fderiv ℝ T u w)) x d =
      fderiv ℝ B (T x) (P d) (P v) (P w) +
        B (T x) (H d v) (P w) + B (T x) (P v) (H d w) := by
  let P := fderiv ℝ T x
  let H := fderiv ℝ (fderiv ℝ T) x
  have hT' : DifferentiableAt ℝ T x := hT.differentiableAt (by norm_num)
  have hP : ContDiffAt ℝ 1 (fderiv ℝ T) x := hT.fderiv_right (by norm_num)
  have hv := (hP.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const (x := x) (c := v))
  have hw := (hP.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const (x := x) (c := w))
  have hBT : HasFDerivAt (B ∘ T) ((fderiv ℝ B (T x)).comp (fderiv ℝ T x)) x :=
    HasFDerivAt.comp (G := E →L[ℝ] E →L[ℝ] ℝ) x hB.hasFDerivAt hT'.hasFDerivAt
  have hBv := hBT.clm_apply (u := fun y => fderiv ℝ T y v) hv
  have h := (hBv.clm_apply (u := fun y => fderiv ℝ T y w) hw).fderiv
  change fderiv ℝ (fun u => (B ∘ T) u (fderiv ℝ T u v) (fderiv ℝ T u w)) x d = _
  rw [h]
  simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply, Function.comp_apply,
    ContinuousLinearMap.flip_apply, map_zero, zero_add]
  ring

private theorem geodesicEquation_pullback {A B : E → E →L[ℝ] E →L[ℝ] ℝ} {T : E → E}
    {x v a : E} (hB : DifferentiableAt ℝ B (T x))
    (hsym : ∀ v w, B (T x) v w = B (T x) w v)
    (hT : ContDiffAt ℝ 2 T x) (hsurj : Function.Surjective (fderiv ℝ T x))
    (hpull : ∀ᶠ y in 𝓝 x, ∀ v w, A y v w = B (T y) (fderiv ℝ T y v) (fderiv ℝ T y w))
    (hA : ∀ w, 2 * A x a w + 2 * fderiv ℝ (fun y => A y v w) x v -
      fderiv ℝ (fun y => A y v v) x w = 0) :
    let P := fderiv ℝ T x
    let H := fderiv ℝ (fderiv ℝ T) x
    ∀ u, 2 * B (T x) (P a + H v v) u +
      2 * fderiv ℝ (fun y => B y (P v) u) (T x) (P v) -
      fderiv ℝ (fun y => B y (P v) (P v)) (T x) u = 0 := by
  let P := fderiv ℝ T x
  let H := fderiv ℝ (fderiv ℝ T) x
  change ∀ u : E, 2 * B (T x) (P a + H v v) u +
    2 * fderiv ℝ (fun y => B y (P v) u) (T x) (P v) -
    fderiv ℝ (fun y => B y (P v) (P v)) (T x) u = 0
  intro u
  obtain ⟨w, rfl⟩ := hsurj u
  have hsymH : H w v = H v w := hT.isSymmSndFDerivAt (by norm_num) w v
  have hDeriv (b c : E) :
      fderiv ℝ (fun y => B y b c) (T x) =
        (ContinuousLinearMap.apply ℝ ℝ c).comp
          ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) b).comp (fderiv ℝ B (T x))) :=
    by
      let L : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ c).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) b)
      have hL : HasFDerivAt (fun A : E →L[ℝ] E →L[ℝ] ℝ => L A) L (B (T x)) :=
        ContinuousLinearMap.hasFDerivAt (x := B (T x)) L
      have h : HasFDerivAt (L ∘ B) (L.comp (fderiv ℝ B (T x))) (T x) :=
        HasFDerivAt.comp (F := E →L[ℝ] E →L[ℝ] ℝ) (G := ℝ)
          (f := B) (f' := fderiv ℝ B (T x)) (g := fun A => L A) (g' := L)
          (T x) hL hB.hasFDerivAt
      exact h.fderiv
  have hA' (b c : E) :
      fderiv ℝ (fun y => A y b c) x =
        fderiv ℝ (fun y => B (T y) (fderiv ℝ T y b) (fderiv ℝ T y c)) x :=
    Filter.EventuallyEq.fderiv_eq (hpull.mono fun y hy => hy b c)
  have h := hA w
  rw [hpull.self_of_nhds a w, hA' v w, hA' v v,
    metric_pullback_fderiv hB hT, metric_pullback_fderiv hB hT] at h
  change 2 * B (T x) (P a) (P w) +
    2 * (fderiv ℝ B (T x) (P v) (P v) (P w) + B (T x) (H v v) (P w) +
      B (T x) (P v) (H v w)) -
    (fderiv ℝ B (T x) (P w) (P v) (P v) + B (T x) (H w v) (P v) +
      B (T x) (P v) (H w v)) = 0 at h
  change 2 * B (T x) (P a + H v v) (P w) +
    2 * fderiv ℝ (fun y => B y (P v) (P w)) (T x) (P v) -
    fderiv ℝ (fun y => B y (P v) (P v)) (T x) (P w) = 0
  rw [hDeriv, hDeriv, map_add, add_apply]
  change 2 * (B (T x) (P a) (P w) + B (T x) (H v v) (P w)) +
    2 * fderiv ℝ B (T x) (P v) (P v) (P w) -
    fderiv ℝ B (T x) (P w) (P v) (P v) = 0
  rw [hsymH, hsym (H v w) (P v)] at h
  linarith

omit [FiniteDimensional ℝ E] in
private theorem chart_change_contDiffAt {q r : M} {x : E}
    (hx : x ∈ (extChartAt 𝓘(ℝ, E) q).target)
    (hr : (extChartAt 𝓘(ℝ, E) q).symm x ∈ (extChartAt 𝓘(ℝ, E) r).source) :
    ContDiffAt ℝ 3 (extChartAt 𝓘(ℝ, E) r ∘ (extChartAt 𝓘(ℝ, E) q).symm) x := by
  have hq : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 3 (extChartAt 𝓘(ℝ, E) q).symm x :=
    (contMDiffOn_extChartAt_symm q).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) q).mem_nhds hx)
  have hd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 3 (extChartAt 𝓘(ℝ, E) r)
      ((extChartAt 𝓘(ℝ, E) q).symm x) :=
    contMDiffAt_extChartAt' (by simpa using hr)
  exact (hd.comp x hq).contDiffAt

omit [FiniteDimensional ℝ E] in
private theorem chart_change_deriv {q r : M} {x : E}
    (hx : x ∈ (extChartAt 𝓘(ℝ, E) q).target)
    (hr : (extChartAt 𝓘(ℝ, E) q).symm x ∈ (extChartAt 𝓘(ℝ, E) r).source) :
    fderiv ℝ (extChartAt 𝓘(ℝ, E) r ∘ (extChartAt 𝓘(ℝ, E) q).symm) x =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) r)
        ((extChartAt 𝓘(ℝ, E) q).symm x)).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q).symm x) := by
  have hq : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2 (extChartAt 𝓘(ℝ, E) q).symm x :=
    (contMDiffOn_extChartAt_symm q).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) q).mem_nhds hx)
  rw [← mfderiv_eq_fderiv]
  exact mfderiv_comp x (mdifferentiableAt_extChartAt (by simpa using hr))
    (hq.mdifferentiableAt (by norm_num))

omit [FiniteDimensional ℝ E] in
private theorem metric_change_chart {g : MetricField E M} {q r : M} {x : E}
    (hx : x ∈ (extChartAt 𝓘(ℝ, E) q).target)
    (hr : (extChartAt 𝓘(ℝ, E) q).symm x ∈ (extChartAt 𝓘(ℝ, E) r).source) :
    let T := extChartAt 𝓘(ℝ, E) r ∘ (extChartAt 𝓘(ℝ, E) q).symm
    ∀ᶠ y in 𝓝 x, ∀ v w, metricMap g q y v w =
      metricMap g r (T y) (fderiv ℝ T y v) (fderiv ℝ T y w) := by
  let e := extChartAt 𝓘(ℝ, E) q
  let e' := extChartAt 𝓘(ℝ, E) r
  let T := e' ∘ e.symm
  have hdom : ∀ᶠ y in 𝓝 x, y ∈ e.target ∧ e.symm y ∈ e'.source :=
    Filter.Eventually.and ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) q).mem_nhds hx)
      ((continuousAt_extChartAt_symm'' hx).preimage_mem_nhds
        ((isOpen_extChartAt_source (I := 𝓘(ℝ, E)) r).mem_nhds hr))
  filter_upwards [eventually_eventually_nhds.2 hdom, hdom] with y hy hym v w
  have hs : T y ∈ e'.target := e'.map_source hym.2
  have hy' : (e'.symm ∘ T) =ᶠ[𝓝 y] e.symm :=
    hy.mono fun j hj => e'.left_inv hj.2
  have hS : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2 e'.symm (T y) :=
    (contMDiffOn_extChartAt_symm r).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) r).mem_nhds hs)
  have hT := (chart_change_contDiffAt hym.1 hym.2).contMDiffAt
  have hder : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e'.symm (T y)).comp (fderiv ℝ T y) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y := by
    have hm := mfderiv_comp y (hS.mdifferentiableAt (by norm_num))
      (hT.mdifferentiableAt (by norm_num))
    have he : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) T y = fderiv ℝ T y := mfderiv_eq_fderiv
    exact (congrArg (fun D : E →L[ℝ] E => (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e'.symm (T y)).comp D)
      he.symm).trans (hm.symm.trans hy'.mfderiv_eq)
  have hb (u z : E) : g (e.symm y) u z = g (e'.symm (T y)) u z :=
    congrArg (fun p : M => g p u z) hy'.eq_of_nhds.symm
  change g (e.symm y) _ _ = g (e'.symm (T y)) _ _
  refine (hb _ _).trans ?_
  exact congrArg₂ (fun (u z : E) => g (e'.symm (T y)) u z)
    (congrArg (fun D : E →L[ℝ] E => D v) hder).symm
    (congrArg (fun D : E →L[ℝ] E => D w) hder).symm

private theorem chart_change_equation {g : MetricField E M} {α : ℝ≥0}
    (hg : IsHolderRiemannianMetric α g) {q r : M} {x v a : E}
    (hx : x ∈ (extChartAt 𝓘(ℝ, E) q).target)
    (hr : (extChartAt 𝓘(ℝ, E) q).symm x ∈ (extChartAt 𝓘(ℝ, E) r).source)
    (he : GeodesicEquation g q x v a) :
    let T := extChartAt 𝓘(ℝ, E) r ∘ (extChartAt 𝓘(ℝ, E) q).symm
    GeodesicEquation g r (T x) (fderiv ℝ T x v)
      (fderiv ℝ T x a + fderiv ℝ (fderiv ℝ T) x v v) := by
  let e := extChartAt 𝓘(ℝ, E) q
  let e' := extChartAt 𝓘(ℝ, E) r
  let T := e' ∘ e.symm
  have hB : ContDiffAt ℝ 2 (metricMap g r) (T x) :=
    (metricMap_contDiffOn hg r).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) r).mem_nhds (e'.map_source hr))
  have hS (v w : E) : metricMap g r (T x) v w = metricMap g r (T x) w v :=
    hg.1 _ _ _
  have hqi := isInvertible_mfderivWithin_extChartAt_symm hx
  rw [show range (𝓘(ℝ, E) : E → E) = univ by exact range_id, mfderivWithin_univ] at hqi
  have hti : (fderiv ℝ T x).IsInvertible := by
    rw [chart_change_deriv hx hr]
    exact (isInvertible_mfderiv_extChartAt hr).comp hqi
  obtain ⟨L, hL⟩ := hti
  have honto : Function.Surjective (fderiv ℝ T x) := by
    rw [← hL]
    exact L.surjective
  exact geodesicEquation_pullback (hB.differentiableAt (by norm_num)) hS
    ((chart_change_contDiffAt hx hr).of_le (by norm_num)) honto (metric_change_chart hx hr) he

omit [FiniteDimensional ℝ E] in
private theorem curve_comp_second {T : E → E} {f : ℝ → E} {t : ℝ}
    (hf : ContDiffAt ℝ 2 f t) (hT : ContDiffAt ℝ 2 T (f t)) :
    deriv (T ∘ f) t = fderiv ℝ T (f t) (deriv f t) ∧
    deriv (deriv (T ∘ f)) t =
      fderiv ℝ T (f t) (deriv (deriv f) t) +
        fderiv ℝ (fderiv ℝ T) (f t) (deriv f t) (deriv f t) := by
  have hD (u : ℝ) (hu : DifferentiableAt ℝ f u) (hTu : DifferentiableAt ℝ T (f u)) :
      deriv (T ∘ f) u = fderiv ℝ T (f u) (deriv f u) :=
    (hTu.hasFDerivAt.comp_hasDerivAt u hu.hasDerivAt).deriv
  refine ⟨hD t (hf.differentiableAt (by norm_num)) (hT.differentiableAt (by norm_num)), ?_⟩
  have hTf : ∀ᶠ u in 𝓝 t, ContDiffAt ℝ 2 T (f u) :=
    hf.continuousAt.eventually (hT.eventually (by simp))
  have he : (deriv (T ∘ f)) =ᶠ[𝓝 t] (fun u => fderiv ℝ T (f u) (deriv f u)) := by
    filter_upwards [hTf, hf.eventually (by simp)] with u hu hv
    exact hD u (hv.differentiableAt (by norm_num)) (hu.differentiableAt (by norm_num))
  have hf' : ContDiffAt ℝ 1 (deriv f) t := hf.derivWithin (by norm_num)
  have hT' : ContDiffAt ℝ 1 (fderiv ℝ T) (f t) := hT.fderiv_right (by norm_num)
  have hc := (hT'.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
    (hf.differentiableAt (by norm_num)).hasDerivAt
  rw [he.deriv_eq]
  simpa only [Function.comp_apply, add_comm] using
    (hc.clm_apply (hf'.differentiableAt one_ne_zero).hasDerivAt).deriv

private theorem geodesicOfChartPhase {g : MetricField E M} {α : ℝ≥0}
    (hg : IsHolderRiemannianMetric α g) {q : M} {z : ℝ → E × E} {s : Set ℝ}
    (hs : IsOpen s)
    (hz : ∀ t ∈ s, HasDerivAt z (chartSpray g q (z t)) t ∧
      (z t).1 ∈ (extChartAt 𝓘(ℝ, E) q).target) :
    SolvesGeodesicOn g (fun u => (extChartAt 𝓘(ℝ, E) q).symm (z u).1) s := by
  let e := extChartAt 𝓘(ℝ, E) q
  let f : ℝ → E := fun t => (z t).1
  let v : ℝ → E := fun t => (z t).2
  let a : ℝ → E := fun t => chartAcceleration g q (f t) (v t)
  have hdf (t) (ht : t ∈ s) : HasDerivAt f (v t) t := (hz t ht).1.fst
  have hdv (t) (ht : t ∈ s) : HasDerivAt v (a t) t := (hz t ht).1.snd
  have hzCont : ContinuousOn z s := fun t ht => (hz t ht).1.continuousAt.continuousWithinAt
  have hd (t) (ht : t ∈ s) : deriv f t = v t := (hdf t ht).deriv
  have hda (t) (ht : t ∈ s) : deriv (deriv f) t = a t := by
    have he : deriv f =ᶠ[𝓝 t] v := Filter.Eventually.mono (hs.mem_nhds ht) fun u hu => hd u hu
    exact he.deriv_eq.trans (hdv t ht).deriv
  have ha : ContinuousOn a s := by
    have he : a = Prod.snd ∘ chartSpray g q ∘ z := rfl
    rw [he]
    exact continuous_snd.comp_continuousOn
      ((chartSpray_contDiffOn hg q).continuousOn.comp hzCont
        (fun t ht => ⟨(hz t ht).2, mem_univ _⟩))
  have hv : ContDiffOn ℝ 1 v s := by
    rw [show (1 : ℕ∞ω) = 0 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
    exact ⟨fun t ht => (hdv t ht).differentiableAt.differentiableWithinAt, by simp,
      (contDiffOn_zero.mpr ha).congr (fun t ht => (hdv t ht).deriv)⟩
  have hf : ContDiffOn ℝ 2 f s := by
    rw [show (2 : ℕ∞ω) = 1 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
    exact ⟨fun t ht => (hdf t ht).differentiableAt.differentiableWithinAt, by simp, hv.congr hd⟩
  refine ⟨(contMDiffOn_extChartAt_symm q).comp hf.contMDiffOn (fun t ht => (hz t ht).2), ?_⟩
  intro t ht r hr
  let T := extChartAt 𝓘(ℝ, E) r ∘ e.symm
  change GeodesicEquation g r ((T ∘ f) t) (deriv (T ∘ f) t) (deriv (deriv (T ∘ f)) t)
  have he := (chartAcceleration_iff hg ((hz t ht).2)).mpr (rfl : a t = a t)
  have hT : ContDiffAt ℝ 2 T (f t) :=
    (chart_change_contDiffAt (hz t ht).2 hr).of_le (by norm_num)
  have h := curve_comp_second (hf.contDiffAt (hs.mem_nhds ht)) hT
  rw [h.1, h.2, hd t ht, hda t ht]
  exact chart_change_equation hg (hz t ht).2 hr he

private theorem C1HolderAt.congr {α : ℝ≥0} {f h : X → Y} {x : X}
    (hf : C1HolderAt α f x) (he : f =ᶠ[𝓝 x] h) : C1HolderAt α h x := by
  refine ⟨hf.1.congr_of_eventuallyEq he.symm, hf.2.congr ?_⟩
  exact he.eventuallyEq_nhds.mono fun y hy => hy.fderiv_eq

private theorem C1HolderAt.eventually {α : ℝ≥0} {f : X → Y} {x : X}
    (hf : C1HolderAt α f x) : ∀ᶠ y in 𝓝 x, C1HolderAt α f y := by
  obtain ⟨U, hU, C, hC⟩ := hf.2
  filter_upwards [hf.1.eventually (by simp : (1 : ℕ∞ω) ≠ ∞),
    eventually_eventually_nhds.2 hU] with y hy hUy
  exact ⟨hy, U, hUy, C, hC⟩

private theorem SolvesGeodesicOn.mono {g : MetricField E M} {γ : ℝ → M}
    {s u : Set ℝ} (h : SolvesGeodesicOn g γ s) (hu : u ⊆ s) : SolvesGeodesicOn g γ u :=
  ⟨h.1.mono hu, fun t ht => h.2 t (hu ht)⟩

private theorem SolvesGeodesicOn.of_locally {g : MetricField E M} {γ : ℝ → M}
    {s : Set ℝ} (H : ∀ t ∈ s, ∃ (η : ℝ → M) (u : Set ℝ),
      u ∈ 𝓝 t ∧ SolvesGeodesicOn g η u ∧ γ =ᶠ[𝓝 t] η) :
    SolvesGeodesicOn g γ s := by
  constructor
  · intro t ht
    obtain ⟨η, u, hu, hη, he⟩ := H t ht
    exact ((he.contMDiffAt_iff).2 (hη.1.contMDiffAt hu)).contMDiffWithinAt
  · intro t ht q hq
    obtain ⟨η, u, hu, hη, he⟩ := H t ht
    have hq' : η t ∈ (extChartAt 𝓘(ℝ, E) q).source := he.eq_of_nhds ▸ hq
    have hc := he.fun_comp (extChartAt 𝓘(ℝ, E) q)
    have hc' : deriv (extChartAt 𝓘(ℝ, E) q ∘ γ) =ᶠ[𝓝 t]
        deriv (extChartAt 𝓘(ℝ, E) q ∘ η) :=
      hc.eventuallyEq_nhds.mono fun y hy => hy.deriv_eq
    change GeodesicEquation g q ((extChartAt 𝓘(ℝ, E) q ∘ γ) t)
      (deriv (extChartAt 𝓘(ℝ, E) q ∘ γ) t)
      (deriv (deriv (extChartAt 𝓘(ℝ, E) q ∘ γ)) t)
    rw [hc.eq_of_nhds, hc.deriv_eq, hc'.deriv_eq]
    exact hη.2 t (mem_of_mem_nhds hu) q hq'

private theorem chartPhase_congr {q : M} {γ η : ℝ → M} {t : ℝ}
    (h : γ =ᶠ[𝓝 t] η) : chartPhase (E := E) q γ t = chartPhase q η t := by
  have h' := h.fun_comp (extChartAt 𝓘(ℝ, E) q)
  exact Prod.ext h'.eq_of_nhds h'.deriv_eq

private theorem chartPhase_of_flow {g : MetricField E M} {q : M}
    {z : ℝ → E × E} {t : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t)
    (hz : ∀ u ∈ s, HasDerivAt z (chartSpray g q (z u)) u ∧
      (z u).1 ∈ (extChartAt 𝓘(ℝ, E) q).target) :
    chartPhase q (fun u => (extChartAt 𝓘(ℝ, E) q).symm (z u).1) t = z t := by
  let e := extChartAt 𝓘(ℝ, E) q
  have he : (fun u => e (e.symm (z u).1)) =ᶠ[𝓝 t] (fun u => (z u).1) :=
    Filter.Eventually.mono hs fun u hu => e.right_inv (hz u hu).2
  have hder : HasDerivAt (fun u => (z u).1) (z t).2 t :=
    (hz t (mem_of_mem_nhds hs)).1.fst
  exact Prod.ext he.eq_of_nhds (he.deriv_eq.trans hder.deriv)

private theorem chartPhase_change {q r : M} {γ : ℝ → M} {t : ℝ} {s : Set ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 2 γ s) (hs : s ∈ 𝓝 t)
    (hq : γ t ∈ (extChartAt 𝓘(ℝ, E) q).source)
    (hr : γ t ∈ (extChartAt 𝓘(ℝ, E) r).source) :
    let T := extChartAt 𝓘(ℝ, E) r ∘ (extChartAt 𝓘(ℝ, E) q).symm
    chartPhase r γ t = (T (chartPhase q γ t).1,
      fderiv ℝ T (chartPhase q γ t).1 (chartPhase q γ t).2) := by
  let e := extChartAt 𝓘(ℝ, E) q
  let d := extChartAt 𝓘(ℝ, E) r
  let T := d ∘ e.symm
  let f := e ∘ γ
  have hT : ContDiffAt ℝ 2 T (f t) := (chart_change_contDiffAt (e.map_source hq)
    (show e.symm (f t) ∈ d.source by simpa only [f, Function.comp_apply, e.left_inv hq] using hr)).of_le
      (by norm_num)
  have hf := coordCurve_contDiffAt hγ hs hq
  have hsrc := (hγ.contMDiffAt hs).continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source (I := 𝓘(ℝ, E)) q).mem_nhds hq)
  have he : (d ∘ γ) =ᶠ[𝓝 t] (T ∘ f) :=
    Filter.Eventually.mono hsrc fun u hu => (congrArg d (e.left_inv hu)).symm
  exact Prod.ext he.eq_of_nhds (he.deriv_eq.trans (curve_comp_second hf hT).1)

private theorem phaseChange_holder {α : ℝ≥0} (hα : α ≤ 1)
    {q r : M} {z : E × E}
    (hq : z.1 ∈ (extChartAt 𝓘(ℝ, E) q).target)
    (hr : (extChartAt 𝓘(ℝ, E) q).symm z.1 ∈ (extChartAt 𝓘(ℝ, E) r).source) :
    let T := extChartAt 𝓘(ℝ, E) r ∘ (extChartAt 𝓘(ℝ, E) q).symm
    C1HolderAt α (fun z : E × E => (T z.1, fderiv ℝ T z.1 z.2)) z := by
  let T := extChartAt 𝓘(ℝ, E) r ∘ (extChartAt 𝓘(ℝ, E) q).symm
  have hT : ContDiffAt ℝ 3 T z.1 := chart_change_contDiffAt hq hr
  have hT' : ContDiffAt ℝ 2 (fderiv ℝ T) z.1 := hT.fderiv_right (by norm_num)
  apply C1HolderAt.of_contDiffAt hα
  exact ((hT.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).comp z contDiff_fst.contDiffAt).prodMk
    ((hT'.comp z contDiff_fst.contDiffAt).clm_apply contDiff_snd.contDiffAt)

private theorem chartPhase_holder_change {α : ℝ≥0} (hα : α ≤ 1)
    {q r : M} {Γ : E → ℝ → M} {x : E} {t : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 t)
    (hΓ : ∀ᶠ y in 𝓝 x, ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 2 (Γ y) s)
    (hq : ∀ᶠ y in 𝓝 x, Γ y t ∈ (extChartAt 𝓘(ℝ, E) q).source)
    (hH : C1HolderAt α (fun y => chartPhase (E := E) q (Γ y) t) x)
    (hr : Γ x t ∈ (extChartAt 𝓘(ℝ, E) r).source) :
    (∀ᶠ y in 𝓝 x, Γ y t ∈ (extChartAt 𝓘(ℝ, E) r).source) ∧
      C1HolderAt α (fun y => chartPhase (E := E) r (Γ y) t) x := by
  let e := extChartAt 𝓘(ℝ, E) q
  let d := extChartAt 𝓘(ℝ, E) r
  let z := fun y => chartPhase (E := E) q (Γ y) t
  have hxq := hq.self_of_nhds
  have hxt : (z x).1 ∈ e.target := e.map_source hxq
  have hex : e.symm (z x).1 = Γ x t := e.left_inv hxq
  have hr' : e.symm (z x).1 ∈ d.source := hex.symm ▸ hr
  have hcont : ContinuousAt (fun y => e.symm (z y).1) x :=
    ContinuousAt.comp (f := fun y => (z y).1) (g := e.symm)
      (continuousAt_extChartAt_symm'' hxt) hH.1.continuousAt.fst
  have hnear : ∀ᶠ y in 𝓝 x, e.symm (z y).1 ∈ d.source :=
    hcont.preimage_mem_nhds ((isOpen_extChartAt_source (I := 𝓘(ℝ, E)) r).mem_nhds hr')
  refine ⟨?_, ((phaseChange_holder hα hxt hr').comp hH).congr ?_⟩
  · filter_upwards [hq, hnear] with y hy hyr
    have he : e.symm (z y).1 = Γ y t := e.left_inv hy
    exact he ▸ hyr
  filter_upwards [hΓ, hq, hnear] with y hy hyq hyr
  have he : e.symm (z y).1 = Γ y t := e.left_inv hyq
  exact (chartPhase_change hy hs hyq (he ▸ hyr)).symm

private theorem flow_in_chart {g : MetricField E M} {α : ℝ≥0}
    (hα : 0 < α) (hα₁ : α ≤ 1) (hg : IsHolderRiemannianMetric α g)
    {q : M} {z₀ : E × E} (hz₀ : z₀.1 ∈ (extChartAt 𝓘(ℝ, E) q).target) :
    ∃ U : Set (E × E), IsOpen U ∧ z₀ ∈ U ∧
      ∃ δ > (0 : ℝ), ∃ ψ : (E × E) → ℝ → ℝ → M,
        (∀ z ∈ U, ∀ a : ℝ, SolvesGeodesicOn g (ψ z a) (Ioo (a - δ) (a + δ)) ∧
          chartPhase (E := E) q (ψ z a) a = z ∧
          ∀ t ∈ Ioo (a - δ) (a + δ), ψ z a t ∈ (extChartAt 𝓘(ℝ, E) q).source) ∧
        ∀ a : ℝ, ∀ t ∈ Ico a (a + δ), ContDiffHolderOn 1 α
          (fun z => chartPhase (E := E) q (ψ z a) t) U := by
  let e := extChartAt 𝓘(ℝ, E) q
  obtain ⟨U, hU, hzU, _, δ, hδ, φ, hφ, hreg⟩ :=
    local_holder_flow (X := E × E) (x₀ := z₀) (show z₀ ∈ e.target ×ˢ (univ : Set E) from
      ⟨hz₀, mem_univ _⟩) hα (chartSpray_holder hα₁ hg q)
  let ψ := fun z a t => e.symm (φ z (t - a)).1
  have hd (z) (hz : z ∈ U) (a t : ℝ) (ht : t ∈ Ioo (a - δ) (a + δ)) :
      HasDerivAt (fun u => φ z (u - a)) (chartSpray g q (φ z (t - a))) t ∧
      (φ z (t - a)).1 ∈ e.target := by
    have ht' : t - a ∈ Ioo (-δ) δ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨((hφ z hz).2 (t - a) ht').1.comp_sub_const t a, ((hφ z hz).2 (t - a) ht').2.1⟩
  have hp (z) (hz : z ∈ U) (a t : ℝ) (ht : t ∈ Ioo (a - δ) (a + δ)) :
      chartPhase (E := E) q (ψ z a) t = φ z (t - a) :=
    chartPhase_of_flow (isOpen_Ioo.mem_nhds ht) (hd z hz a)
  refine ⟨U, hU, hzU, δ, hδ, ψ, ?_, ?_⟩
  · intro z hz a
    refine ⟨geodesicOfChartPhase hg isOpen_Ioo (hd z hz a), ?_,
      fun t ht => e.map_target (hd z hz a t ht).2⟩
    rw [hp z hz a a ⟨by linarith, by linarith⟩, sub_self, (hφ z hz).1]
  · intro a t ht
    apply contDiffHolderOn_of_at hU
    intro z hz
    have ht' : t - a ∈ Icc (0 : ℝ) δ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine (c1HolderAt_of_on (hreg (t - a) ht') hz).congr ?_
    exact Filter.Eventually.mono (hU.mem_nhds hz) fun y hy =>
      (hp y hy a t ⟨by linarith [ht.1], ht.2⟩).symm

private theorem geodesic_germ_of_same_initial_phase [T2Space M] {g : MetricField E M}
    {α : ℝ≥0} (hg : IsHolderRiemannianMetric α g) {γ η : ℝ → M} {q : M}
    {l r l' r' a : ℝ}
    (hγ : SolvesGeodesicOn g γ (Ioo l r)) (hη : SolvesGeodesicOn g η (Ioo l' r'))
    (h₀ : (0 : ℝ) ∈ Ioo l r) (h₀' : (0 : ℝ) ∈ Ioo l' r')
    (ha : a ∈ Ioo l r) (ha' : a ∈ Ioo l' r')
    (hq : γ 0 ∈ (extChartAt 𝓘(ℝ, E) q).source)
    (hq' : η 0 ∈ (extChartAt 𝓘(ℝ, E) q).source)
    (he : chartPhase (E := E) q γ 0 = chartPhase q η 0) :
    γ =ᶠ[𝓝 a] η := by
  let s := Ioo (max l l') (min r r')
  have hs {t} (ht : t ∈ Ioo l r) (ht' : t ∈ Ioo l' r') : t ∈ s :=
    ⟨max_lt ht.1 ht'.1, lt_min ht.2 ht'.2⟩
  have hγ' := hγ.mono (show s ⊆ Ioo l r from fun t ht =>
    ⟨(le_max_left _ _).trans_lt ht.1, ht.2.trans_le (min_le_left _ _)⟩)
  have hη' := hη.mono (show s ⊆ Ioo l' r' from fun t ht =>
    ⟨(le_max_right _ _).trans_lt ht.1, ht.2.trans_le (min_le_right _ _)⟩)
  have h := geodesic_germ_unique hg hγ' hη' (isOpen_Ioo.mem_nhds (hs h₀ h₀')) hq hq' he
  have hv := congrArg (fun D : ℝ →L[ℝ] E => D 1)
    (h.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)))
  have heq := geodesic_unique_on hg hγ' hη' isOpen_Ioo isPreconnected_Ioo
    (hs h₀ h₀') h.eq_of_nhds hv
  exact Filter.Eventually.mono (isOpen_Ioo.mem_nhds (hs ha ha')) heq

private theorem glueGeodesic {g : MetricField E M}
    {α : ℝ≥0} (hg : IsHolderRiemannianMetric α g) {γ η : ℝ → M}
    {q : M} {l r c d a : ℝ}
    (hγ : SolvesGeodesicOn g γ (Ioo l r)) (hη : SolvesGeodesicOn g η (Ioo c d))
    (ha : a ∈ Ioo l r) (ha' : a ∈ Ioo c d)
    (hq : γ a ∈ (extChartAt 𝓘(ℝ, E) q).source)
    (hq' : η a ∈ (extChartAt 𝓘(ℝ, E) q).source)
    (he : chartPhase (E := E) q γ a = chartPhase q η a) :
    let θ := fun t : ℝ => if t < a then γ t else η t
    SolvesGeodesicOn g θ (Ioo l d) ∧
      (∀ t ≤ a, θ =ᶠ[𝓝 t] γ) ∧ (∀ t ≥ a, θ =ᶠ[𝓝 t] η) := by
  let θ := fun t : ℝ => if t < a then γ t else η t
  have hl : ∀ t < a, θ =ᶠ[𝓝 t] γ := fun t ht =>
    Filter.Eventually.mono (Iio_mem_nhds ht) fun u hu => if_pos hu
  have hr : ∀ t > a, θ =ᶠ[𝓝 t] η := fun t ht =>
    Filter.Eventually.mono (Ioi_mem_nhds ht) fun u hu => if_neg (not_lt_of_gt hu)
  have heq := geodesic_germ_unique hg (hγ.mono inter_subset_left) (hη.mono inter_subset_right)
    (inter_mem (isOpen_Ioo.mem_nhds ha) (isOpen_Ioo.mem_nhds ha')) hq hq' he
  have hγa : θ =ᶠ[𝓝 a] γ := by
    filter_upwards [heq] with t ht
    by_cases hta : t < a
    · exact if_pos hta
    · exact (if_neg hta).trans ht.symm
  have hηa : θ =ᶠ[𝓝 a] η := hγa.trans heq
  have hle (t) (ht : t ≤ a) : θ =ᶠ[𝓝 t] γ := ht.lt_or_eq.elim (hl t) (fun h => h.symm ▸ hγa)
  have hge (t) (ht : a ≤ t) : θ =ᶠ[𝓝 t] η := ht.lt_or_eq.elim (hr t) (fun h => h ▸ hηa)
  refine ⟨SolvesGeodesicOn.of_locally (fun t ht => ?_), hle, hge⟩
  by_cases hta : t ≤ a
  · exact ⟨γ, Ioo l r, isOpen_Ioo.mem_nhds ⟨ht.1, hta.trans_lt ha.2⟩, hγ, hle t hta⟩
  · have hat := le_of_not_ge hta
    exact ⟨η, Ioo c d, isOpen_Ioo.mem_nhds ⟨ha'.1.trans_le hat, ht.2⟩, hη, hge t hat⟩

private def PhaseFamilyAt (g : MetricField E M) (α : ℝ≥0) (p : M)
    (init : E → E × E) (x : E) (a : ℝ) : Prop :=
  ∃ l < (0 : ℝ), ∃ r > a, ∃ Γ : E → ℝ → M,
    (∀ᶠ y in 𝓝 x, SolvesGeodesicOn g (Γ y) (Ioo l r) ∧
      Γ y 0 ∈ (extChartAt 𝓘(ℝ, E) p).source ∧ chartPhase p (Γ y) 0 = init y) ∧
    ∀ q : M, Γ x a ∈ (extChartAt 𝓘(ℝ, E) q).source →
      (∀ᶠ y in 𝓝 x, Γ y a ∈ (extChartAt 𝓘(ℝ, E) q).source) ∧
        C1HolderAt α (fun y => chartPhase (E := E) q (Γ y) a) x

private theorem PhaseFamilyAt.start {g : MetricField E M} {α : ℝ≥0}
    (hα : 0 < α) (hα₁ : α ≤ 1) (hg : IsHolderRiemannianMetric α g) {p : M}
    {init : E → E × E} {x : E}
    (hx : (init x).1 ∈ (extChartAt 𝓘(ℝ, E) p).target)
    (hi : C1HolderAt α init x) :
    PhaseFamilyAt g α p init x 0 := by
  obtain ⟨U, hU, hxU, δ, hδ, ψ, hψ, _⟩ := flow_in_chart hα hα₁ hg hx
  have hinit := hi.1.continuousAt.preimage_mem_nhds (hU.mem_nhds hxU)
  let Γ := fun y => ψ (init y) 0
  have htime : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have h : ∀ᶠ y in 𝓝 x, SolvesGeodesicOn g (Γ y) (Ioo (-δ) δ) ∧
      Γ y 0 ∈ (extChartAt 𝓘(ℝ, E) p).source ∧ chartPhase p (Γ y) 0 = init y := by
    filter_upwards [hinit] with y hy
    have h := hψ (init y) hy 0
    simpa only [zero_sub, zero_add] using And.intro h.1 (And.intro (h.2.2 _ (by simpa using htime)) h.2.1)
  refine ⟨-δ, neg_lt_zero.mpr hδ, δ, hδ, Γ, h, fun q hq => ?_⟩
  have hphase : C1HolderAt α (fun y => chartPhase p (Γ y) 0) x :=
    hi.congr (h.mono fun _ hy => hy.2.2.symm)
  exact chartPhase_holder_change hα₁ (isOpen_Ioo.mem_nhds htime)
    (h.mono fun _ hy => hy.1.1) (h.mono fun _ hy => hy.2.1) hphase hq

private theorem PhaseFamilyAt.extend [T2Space M] {g : MetricField E M} {α : ℝ≥0}
    (hα₁ : α ≤ 1) (hg : IsHolderRiemannianMetric α g) {p q : M}
    {init : E → E × E} {x : E} {a b l' r' δ : ℝ} {γ : ℝ → M}
    (hγ : SolvesGeodesicOn g γ (Ioo l' r')) (hγ₀ : (0 : ℝ) ∈ Ioo l' r')
    (hγa : a ∈ Ioo l' r') (hp : γ 0 ∈ (extChartAt 𝓘(ℝ, E) p).source)
    (hi : chartPhase p γ 0 = init x) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < a + δ)
    {U : Set (E × E)} (hU : IsOpen U)
    (haq : γ a ∈ (extChartAt 𝓘(ℝ, E) q).source) (haU : chartPhase q γ a ∈ U)
    {ψ : (E × E) → ℝ → M}
    (hψ : ∀ z ∈ U, SolvesGeodesicOn g (ψ z) (Ioo (a - δ) (a + δ)) ∧
      chartPhase q (ψ z) a = z ∧
      ∀ t ∈ Ioo (a - δ) (a + δ), ψ z t ∈ (extChartAt 𝓘(ℝ, E) q).source)
    (hreg : ContDiffHolderOn 1 α (fun z => chartPhase (E := E) q (ψ z) b) U)
    (h : PhaseFamilyAt g α p init x a) : PhaseFamilyAt g α p init x b := by
  obtain ⟨l, hl, r, hr, Γ, hΓ, hΓreg⟩ := h
  have haΓ : a ∈ Ioo l r := ⟨hl.trans_le ha, hr⟩
  have h₀Γ : (0 : ℝ) ∈ Ioo l r := ⟨hl, ha.trans_lt hr⟩
  have H := hΓ.self_of_nhds
  have he := geodesic_germ_of_same_initial_phase hg H.1 hγ h₀Γ hγ₀ haΓ hγa
    H.2.1 hp (H.2.2.trans hi.symm)
  obtain ⟨hsrc, hphase⟩ := hΓreg q (he.eq_of_nhds.symm ▸ haq)
  let z := fun y => chartPhase (E := E) q (Γ y) a
  have hzx : z x = chartPhase q γ a := chartPhase_congr he
  have hz : z x ∈ U := hzx.symm ▸ haU
  have hnear := hphase.1.continuousAt.preimage_mem_nhds (hU.mem_nhds hz)
  let Θ := fun y (t : ℝ) => if t < a then Γ y t else ψ (z y) t
  have haδ : a ∈ Ioo (a - δ) (a + δ) := ⟨by linarith, hab.trans_lt hb⟩
  have hbδ : b ∈ Ioo (a - δ) (a + δ) := ⟨haδ.1.trans_le hab, hb⟩
  have hΘ : ∀ᶠ y in 𝓝 x, SolvesGeodesicOn g (Θ y) (Ioo l (a + δ)) ∧
      Θ y 0 ∈ (extChartAt 𝓘(ℝ, E) p).source ∧ chartPhase p (Θ y) 0 = init y ∧
      Θ y b ∈ (extChartAt 𝓘(ℝ, E) q).source ∧
      chartPhase (E := E) q (Θ y) b = chartPhase q (ψ (z y)) b := by
    filter_upwards [hΓ, hsrc, hnear] with y hy hyq hyU
    have hstep := hψ (z y) hyU
    obtain ⟨hsolve, hleft, hright⟩ := glueGeodesic hg hy.1 hstep.1 haΓ haδ hyq
      (hstep.2.2 a haδ) hstep.2.1.symm
    have hleft₀ : Θ y 0 = Γ y 0 := (hleft 0 ha).eq_of_nhds
    have hrightb : Θ y b = ψ (z y) b := (hright b hab).eq_of_nhds
    refine ⟨hsolve, hleft₀.symm ▸ hy.2.1,
      (chartPhase_congr (hleft 0 ha)).trans hy.2.2,
      hrightb.symm ▸ hstep.2.2 b hbδ, chartPhase_congr (hright b hab)⟩
  refine ⟨l, hl, a + δ, hb, Θ,
    hΘ.mono (fun _ hy => ⟨hy.1, hy.2.1, hy.2.2.1⟩), fun d hd => ?_⟩
  have hΘreg : C1HolderAt α (fun y => chartPhase (E := E) q (Θ y) b) x := by
    exact ((c1HolderAt_of_on hreg hz).comp hphase).congr
      (hΘ.mono fun _ hy => hy.2.2.2.2.symm)
  exact chartPhase_holder_change hα₁ (isOpen_Ioo.mem_nhds ⟨hl.trans_le (ha.trans hab), hb⟩)
    (hΘ.mono fun _ hy => hy.1.1) (hΘ.mono fun _ hy => hy.2.2.2.1) hΘreg hd

private theorem propagate_Icc {P : ℝ → Prop} (h₀ : P 0)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ V : Set ℝ, IsOpen V ∧ t ∈ V ∧
      ∀ a ∈ V, ∀ b ∈ V, a ∈ Icc (0 : ℝ) 1 → a ≤ b → P a → P b) : P 1 := by
  classical
  let J := Icc (0 : ℝ) 1
  choose V hopen hmem hstep using fun t : J => h t t.2
  let c (t : J) : Set J := Subtype.val ⁻¹' V t
  have hc (t) : IsOpen (c t) := (hopen t).preimage continuous_subtype_val
  have hcover : (univ : Set J) ⊆ ⋃ t, c t := fun t _ => mem_iUnion.mpr ⟨t, hmem t⟩
  obtain ⟨u, hu₀, hmono, ⟨m, hm⟩, hseg⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc (c := c) zero_le_one hc hcover
  have H (n : ℕ) : P (u n) := by
    induction n with
    | zero => simpa only [hu₀] using h₀
    | succ n ih =>
      have hle : u n ≤ u (n + 1) := hmono (Nat.le_succ n)
      obtain ⟨i, hi⟩ := hseg n
      exact hstep i (u n) (hi ⟨le_rfl, hle⟩) (u (n + 1)) (hi ⟨hle, le_rfl⟩)
        (u n).2 hle ih
  simpa only [hm m le_rfl] using H m

private theorem PhaseFamilyAt.timeOne [T2Space M] {g : MetricField E M} {α : ℝ≥0}
    (hα : 0 < α) (hα₁ : α ≤ 1) (hg : IsHolderRiemannianMetric α g) {p : M}
    {init : E → E × E} {x : E} (hi : C1HolderAt α init x)
    {γ : ℝ → M} {l r : ℝ} (hl : l < 0) (hr : 1 < r)
    (hγ : SolvesGeodesicOn g γ (Ioo l r))
    (hp : γ 0 ∈ (extChartAt 𝓘(ℝ, E) p).source) (hinit : chartPhase p γ 0 = init x) :
    PhaseFamilyAt g α p init x 1 := by
  have hstart : (init x).1 ∈ (extChartAt 𝓘(ℝ, E) p).target := by
    rw [← hinit]
    exact (extChartAt 𝓘(ℝ, E) p).map_source hp
  apply propagate_Icc (PhaseFamilyAt.start hα hα₁ hg hstart hi)
  intro t ht
  let q := γ t
  let e := extChartAt 𝓘(ℝ, E) q
  have ht' : t ∈ Ioo l r := ⟨hl.trans_le ht.1, ht.2.trans_lt hr⟩
  have htq : γ t ∈ e.source := mem_extChartAt_source q
  obtain ⟨U, hU, htU, δ, hδ, ψ, hψ, hreg⟩ :=
    flow_in_chart hα hα₁ hg (z₀ := chartPhase q γ t) (e.map_source htq)
  have hsrc : ∀ᶠ a in 𝓝 t, γ a ∈ e.source :=
    (hγ.1.contMDiffAt (isOpen_Ioo.mem_nhds ht')).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := 𝓘(ℝ, E)) q).mem_nhds htq)
  have hmem : ∀ᶠ a in 𝓝 t, chartPhase q γ a ∈ U :=
    (chartPhase_solves hg hγ (isOpen_Ioo.mem_nhds ht') htq).continuousAt.preimage_mem_nhds
      (hU.mem_nhds htU)
  have hshort : Ioo (t - δ / 3) (t + δ / 3) ∈ 𝓝 t :=
    Ioo_mem_nhds (by linarith) (by linarith)
  obtain ⟨V, hV, hVo, htV⟩ := _root_.mem_nhds_iff.mp
    (inter_mem hshort (Filter.Eventually.and hsrc hmem))
  refine ⟨V, hVo, htV, fun a ha b hb haI hab hP => ?_⟩
  have ha' := hV ha
  have hb' := hV hb
  have hlt : b < a + δ := by
    have h₁ : t - δ / 3 < a := ha'.1.1
    have h₂ : b < t + δ / 3 := hb'.1.2
    linarith
  exact PhaseFamilyAt.extend hα₁ hg hγ ⟨hl, by linarith⟩
    ⟨hl.trans_le haI.1, haI.2.trans_lt hr⟩ hp hinit haI.1 hab hlt hU
    ha'.2.1 ha'.2.2 (ψ := fun z => ψ z a) (fun z hz => hψ z hz a)
    (hreg a b ⟨hab, hlt⟩) hP

private noncomputable def atlasInitialPhase (e : OpenPartialHomeomorph M E)
    (p : M) (w x : E) : E × E :=
  let q := extChartAt 𝓘(ℝ, E) p
  (x, fderiv ℝ (q ∘ e.symm) (e (q.symm x)) w)

private theorem atlasInitialPhase_contDiffAt {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {p : M} {w x : E}
    (hx : x ∈ (extChartAt 𝓘(ℝ, E) p).target)
    (hs : (extChartAt 𝓘(ℝ, E) p).symm x ∈ e.source) :
    ContDiffAt ℝ 2 (atlasInitialPhase e p w) x := by
  let q := extChartAt 𝓘(ℝ, E) p
  let y := q.symm x
  have hyq : y ∈ q.source := q.map_target hx
  have h3 : (3 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hqy : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 3 q y :=
    contMDiffAt_extChartAt' (by simpa [q] using hyq)
  have hey : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 3 e y :=
    (contMDiffAt_of_mem_maximalAtlas he hs).of_le h3
  have hqi : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 3 q.symm x :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) p).mem_nhds hx)
  have hei : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 3 e.symm (e y) :=
    (contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hs)).of_le h3
  have hT : ContDiffAt ℝ 3 (q ∘ e.symm) (e y) := by
    apply ContMDiffAt.contDiffAt
    apply ContMDiffAt.comp (e y) _ hei
    rwa [e.left_inv hs]
  have hD : ContDiffAt ℝ 2 (fderiv ℝ (q ∘ e.symm)) (e y) := hT.fderiv_right (by norm_num)
  have hf : ContDiffAt ℝ 2 (e ∘ q.symm) x :=
    (hey.comp x hqi).contDiffAt.of_le (by norm_num)
  exact contDiff_id.contDiffAt.prodMk ((hD.comp x hf).clm_apply contDiffAt_const)

private theorem atlasInitialPhase_snd {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {p : M} {w x : E}
    (hx : x ∈ (extChartAt 𝓘(ℝ, E) p).target)
    (hs : (extChartAt 𝓘(ℝ, E) p).symm x ∈ e.source) :
    (atlasInitialPhase e p w x).2 =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p)
        ((extChartAt 𝓘(ℝ, E) p).symm x)
        (chartVelocity e.toPartialEquiv (e ((extChartAt 𝓘(ℝ, E) p).symm x)) w) := by
  let q := extChartAt 𝓘(ℝ, E) p
  let y := q.symm x
  have hq : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) q (e.symm (e y)) := by
    rw [e.left_inv hs]
    exact mdifferentiableAt_extChartAt (by simpa [q] using q.map_target hx)
  have hei : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e y) :=
    (contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hs)).mdifferentiableAt (by simp)
  let T : E → E := q ∘ e.symm
  let v : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e y) w
  let K (m : M) : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q m v
  let J : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) T (e y) w
  have hD : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) T (e y) = fderiv ℝ T (e y) :=
    mfderiv_eq_fderiv
  have h₁ : fderiv ℝ T (e y) w = J := congrArg (fun D : E →L[ℝ] E => D w) hD.symm
  have h₂ : J = K (e.symm (e y)) := mfderiv_comp_apply (e y) hq hei w
  change fderiv ℝ T (e y) w = K y
  exact h₁.trans (h₂.trans (congrArg K (e.left_inv hs)))

private theorem chartPhase_eq_initial_iff {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {p : M} {w x : E}
    (hx : x ∈ (extChartAt 𝓘(ℝ, E) p).target)
    (hs : (extChartAt 𝓘(ℝ, E) p).symm x ∈ e.source)
    {η : ℝ → M} {s : Set ℝ} (hη : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 2 η s)
    (h₀ : s ∈ 𝓝 (0 : ℝ)) (hsrc : η 0 ∈ (extChartAt 𝓘(ℝ, E) p).source) :
    chartPhase p η 0 = atlasInitialPhase e p w x ↔
      η 0 = (extChartAt 𝓘(ℝ, E) p).symm x ∧
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) η 0 1 =
          chartVelocity e.toPartialEquiv (e ((extChartAt 𝓘(ℝ, E) p).symm x)) w := by
  let q := extChartAt 𝓘(ℝ, E) p
  let y := q.symm x
  let vη : E := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) η 0 1
  let v₀ : E := chartVelocity e.toPartialEquiv (e y) w
  let K (m : M) (v : E) : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q m v
  have hder : (chartPhase (E := E) p η 0).2 = K (η 0) vη :=
    coordCurve_deriv hη h₀ hsrc
  have hv : (atlasInitialPhase e p w x).2 = K y v₀ := atlasInitialPhase_snd he hx hs
  change chartPhase p η 0 = atlasInitialPhase e p w x ↔ η 0 = y ∧ vη = v₀
  constructor
  · intro h
    have hpos : q (η 0) = x := congrArg Prod.fst h
    have heq : η 0 = y := (q.left_inv hsrc).symm.trans (congrArg q.symm hpos)
    have hvel : K y vη = K y v₀ :=
      (congrArg (fun z => K z vη) heq.symm).trans (hder.symm.trans ((congrArg Prod.snd h).trans hv))
    obtain ⟨L, hL⟩ := isInvertible_mfderiv_extChartAt (q.map_target hx)
    refine ⟨heq, L.injective ?_⟩
    change L.toContinuousLinearMap vη = L.toContinuousLinearMap v₀
    rw [hL]
    exact hvel
  · rintro ⟨hy, hv'⟩
    refine Prod.ext ?_ ?_
    · change q (η 0) = x
      exact (congrArg q hy).trans (q.right_inv hx)
    · exact hder.trans ((congrArg₂ K hy hv').trans hv.symm)

private theorem timeOne_regular_in_chart [T2Space M] {g : MetricField E M} {α : ℝ≥0}
    (hα : 0 < α) (hα₁ : α ≤ 1) (hg : IsHolderRiemannianMetric α g)
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (w : E) {f : M → M}
    (hf : ∀ p γ, IsTimeOneGeodesic g p (chartVelocity e.toPartialEquiv (e p) w) γ → f p = γ 1) :
    ContMDiffOneHolderOn (E := E) α f
      {p ∈ e.source | ∃ γ, IsTimeOneGeodesic g p (chartVelocity e.toPartialEquiv (e p) w) γ} := by
  let S := {p ∈ e.source | ∃ γ, IsTimeOneGeodesic g p (chartVelocity e.toPartialEquiv (e p) w) γ}
  have hlocal (p : M) (hp : p ∈ S) :
      let q := extChartAt 𝓘(ℝ, E) p
      let r := extChartAt 𝓘(ℝ, E) (f p)
      (∀ᶠ y in 𝓝 (q p), y ∈ q.target ∧ q.symm y ∈ S ∧ f (q.symm y) ∈ r.source) ∧
        C1HolderAt α (fun y => r (f (q.symm y))) (q p) := by
    let q := extChartAt 𝓘(ℝ, E) p
    let x := q p
    let r := extChartAt 𝓘(ℝ, E) (f p)
    let init := atlasInitialPhase e p w
    have hx : x ∈ q.target := q.map_source (mem_extChartAt_source p)
    have hxinv : q.symm x = p := q.left_inv (mem_extChartAt_source p)
    have hxe : q.symm x ∈ e.source := hxinv.symm ▸ hp.1
    have hi : C1HolderAt α init x :=
      C1HolderAt.of_contDiffAt hα₁ (atlasInitialPhase_contDiffAt he hx hxe)
    obtain ⟨γ, hγ⟩ := hp.2
    obtain ⟨a, b, ha, hb, hγp, hγv, hγd, hγe⟩ := hγ
    have hγ₀ : (0 : ℝ) ∈ Ioo a b := ⟨ha, by linarith⟩
    have hγq : γ 0 ∈ q.source := hγp.symm ▸ mem_extChartAt_source p
    let vfield (m : M) : E := chartVelocity e.toPartialEquiv (e m) w
    have hv : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0 1 : E) = vfield (q.symm x) :=
      hγv.trans (congrArg vfield hxinv.symm)
    have hγinit : chartPhase p γ 0 = init x :=
      (chartPhase_eq_initial_iff he hx hxe hγd (isOpen_Ioo.mem_nhds hγ₀) hγq).2
        ⟨hγp.trans hxinv.symm, hv⟩
    obtain ⟨l, hl, u, hu, Γ, hΓ, hΓreg⟩ :=
      PhaseFamilyAt.timeOne hα hα₁ hg hi ha hb ⟨hγd, hγe⟩ hγq hγinit
    have htarget : q.target ∈ 𝓝 x := (isOpen_extChartAt_target p).mem_nhds hx
    have hsource : ∀ᶠ y in 𝓝 x, q.symm y ∈ e.source :=
      (continuousAt_extChartAt_symm'' hx).preimage_mem_nhds (e.open_source.mem_nhds hxe)
    have hsol : ∀ᶠ y in 𝓝 x, y ∈ q.target ∧ q.symm y ∈ S ∧ f (q.symm y) = Γ y 1 := by
      filter_upwards [htarget, hsource, hΓ] with y hy hye hG
      obtain ⟨hpos, hvel⟩ := (chartPhase_eq_initial_iff he hy hye hG.1.1
        (isOpen_Ioo.mem_nhds ⟨hl, by linarith⟩) hG.2.1).1 hG.2.2
      have hgy : IsTimeOneGeodesic g (q.symm y)
          (chartVelocity e.toPartialEquiv (e (q.symm y)) w) (Γ y) :=
        ⟨l, u, hl, hu, hpos, hvel, hG.1.1, hG.1.2⟩
      exact ⟨hy, ⟨hye, Γ y, hgy⟩, hf _ _ hgy⟩
    have hΓx : f p = Γ x 1 := by simpa only [hxinv] using hsol.self_of_nhds.2.2
    have hΓr : Γ x 1 ∈ r.source := hΓx ▸ mem_extChartAt_source (f p)
    obtain ⟨hnear, hreg⟩ := hΓreg (f p) hΓr
    refine ⟨?_, ?_⟩
    · filter_upwards [hsol, hnear] with y hy hyr
      exact ⟨hy.1, hy.2.1, hy.2.2.symm ▸ hyr⟩
    · have hfst : C1HolderAt α (Prod.fst : E × E → E) (chartPhase (f p) (Γ x) 1) :=
        C1HolderAt.of_contDiffAt hα₁ contDiff_fst.contDiffAt
      refine (hfst.comp (x := x) (f := fun y : E => chartPhase (E := E) (f p) (Γ y) 1) hreg).congr ?_
      exact hsol.mono fun y hy => congrArg r hy.2.2.symm
  refine ⟨?_, fun p hp => ?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    intro p hp
    let q := extChartAt 𝓘(ℝ, E) p
    have hq : p ∈ q.source := mem_extChartAt_source p
    have hc : ContinuousAt (q : M → E) p :=
      (contMDiffAt_extChartAt' (n := 1) (I := 𝓘(ℝ, E)) (x := p) (by simpa [q] using hq)).continuousAt
    have hpre := hc.eventually ((hlocal p hp).1.mono fun _ hy => hy.2.1)
    filter_upwards [hpre, (isOpen_extChartAt_source (I := 𝓘(ℝ, E)) p).mem_nhds hq] with y hy hyq
    rwa [q.left_inv hyq] at hy
  · have h := hlocal p hp
    obtain ⟨V, hsub, hV, hpV⟩ := _root_.mem_nhds_iff.mp (Filter.Eventually.and h.1 h.2.eventually)
    exact ⟨V, hV, hpV, fun y hy => (hsub hy).1.1, fun y hy => (hsub hy).1.2.1,
      fun y hy => (hsub hy).1.2.2, contDiffHolderOn_of_at hV fun y hy => (hsub hy).2⟩

theorem OMA.solution : type_of% @OMA.S_mo_467154.main := by
  intro E M _ _ _ _ _ _ _ _ α hα hα₁ g hg
  classical
  let exp : TangentBundle 𝓘(ℝ, E) M → M := fun z =>
    if h : ∃ γ : ℝ → M, IsTimeOneGeodesic g z.1 z.2 γ then Classical.choose h 1 else z.1
  have hexp (p : M) (v : TangentSpace 𝓘(ℝ, E) p) (γ : ℝ → M)
      (hγ : IsTimeOneGeodesic g p v γ) : exp ⟨p, v⟩ = γ 1 := by
    have h : ∃ η : ℝ → M, IsTimeOneGeodesic g p v η := ⟨γ, hγ⟩
    change (if h : ∃ η : ℝ → M, IsTimeOneGeodesic g p v η then Classical.choose h 1 else p) = γ 1
    rw [dif_pos h]
    exact timeOneGeodesic_unique hg (Classical.choose_spec h) hγ
  refine ⟨exp, hexp, ?_⟩
  intro e he w
  exact timeOne_regular_in_chart hα hα₁.le hg he w (fun p γ hγ => hexp p _ γ hγ)

end
