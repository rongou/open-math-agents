import OMAStatements.S_mo_414828

open OMA.S_mo_414828
open Filter Set Metric Real
open scoped Topology RealInnerProductSpace ContDiff

namespace OMA.P_mo_414828

abbrev E := SpaceTime 1
abbrev S := Space 1
noncomputable def T : E →L[ℝ] ℝ := WithLp.fstL 2 ℝ ℝ S
noncomputable def P : S →L[ℝ] ℝ := EuclideanSpace.proj 0
noncomputable def Q : E →L[ℝ] ℝ := P.comp (WithLp.sndL 2 ℝ ℝ S)
def e (t : ℝ) : E := WithLp.toLp 2 (t, 0)
def D : Set E := ball (e 1) 1

lemma time_ball (X : E) (h : X ∈ D) : 0 < T X ∧ T X < 2 := by
  have hh := WithLp.norm_fst_le ℝ (X - e 1)
  change |T X - 1| ≤ ‖X - e 1‖ at hh
  have hn : ‖X - e 1‖ < 1 := mem_ball_iff_norm.mp h
  exact ⟨by linarith [(abs_lt.mp (hh.trans_lt hn)).1],
    by linarith [(abs_lt.mp (hh.trans_lt hn)).2]⟩

lemma distance_sq (X : E) :
    ‖X - e 0‖ ^ 2 = ‖X - e 1‖ ^ 2 - 1 + 2 * T X := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  change |T X - 0| ^ 2 + ‖X.snd - 0‖ ^ 2 =
    |T X - 1| ^ 2 + ‖X.snd - 0‖ ^ 2 - 1 + 2 * T X
  simp only [sq_abs]
  ring

noncomputable def rho (X : E) := ‖X - e 1‖ ^ 2 - 1

lemma rho_gradient (X : E) : gradient rho X = (2 : ℝ) • (X - e 1) := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have h : HasFDerivAt rho (2 • innerSL ℝ (X - e 1)) X := by
    have h' := (((hasFDerivAt_id X).sub_const (e 1)).norm_sq.sub_const 1)
    simp only [id_eq, ContinuousLinearMap.comp_id] at h'
    exact h'
  have he : InnerProductSpace.toDual ℝ E ((2 : ℝ) • (X - e 1)) =
      2 • innerSL ℝ (X - e 1) := by
    ext Y
    simp [InnerProductSpace.toDual_apply_apply]
  rwa [he]

lemma D_boundary : HasC2BoundaryWithBoundedMeanCurvature D := by
  let U : Set E := {e 1}ᶜ
  have ho : IsOpen U := isClosed_singleton.isOpen_compl
  have hu : ContDiffOn ℝ 2 (unitNormal rho) U := by
    unfold unitNormal
    simp_rw [rho_gradient]
    have hh : ContDiff ℝ 2 (fun X : E => (2 : ℝ) • (X - e 1)) := by fun_prop
    have hn : ∀ X ∈ U, (2 : ℝ) • (X - e 1) ≠ 0 := by
      intro X hX
      exact smul_ne_zero (by norm_num) (sub_ne_zero.mpr hX)
    exact ((hh.contDiffOn.norm ℝ hn).inv (fun X hX => norm_ne_zero_iff.mpr (hn X hX))).smul hh.contDiffOn
  have hs : sphere (e 1) 1 ⊆ U := by
    intro X hX hh
    have h := mem_sphere.mp hX
    change X = e 1 at hh
    simp [hh] at h
  let tr := fun X : E => LinearMap.trace ℝ E (fderiv ℝ (unitNormal rho) X).toLinearMap
  have hc : ContinuousOn tr (sphere (e 1) 1) := by
    have htr : Continuous (fun f : E →L[ℝ] E => LinearMap.trace ℝ E f.toLinearMap) :=
      ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional
    exact (htr.comp_continuousOn (hu.continuousOn_fderiv_of_isOpen ho (by norm_num))).mono hs
  obtain ⟨C, hC⟩ := (isCompact_sphere (e 1) 1).exists_bound_of_continuousOn hc
  refine ⟨max C 0, le_max_right _ _, fun X hX => ?_⟩
  have hS : X ∈ sphere (e 1) 1 := frontier_ball_subset_sphere hX
  have hnorm := mem_sphere_iff_norm.mp hS
  refine ⟨rho, ?_, by simp [rho, hnorm], ?_, ?_, (hC X hS).trans (le_max_left _ _)⟩
  · exact ((contDiff_id.sub contDiff_const).norm_sq ℝ |>.sub contDiff_const).contDiffAt
  · rw [rho_gradient]
    exact smul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (sub_ne_zero.mpr (hs hS))
  · filter_upwards [] with Y
    have hp := norm_nonneg (Y - e 1)
    simp only [D, mem_ball_iff_norm, rho]
    constructor <;> intro h <;> nlinarith

noncomputable def k (j : ℕ) : ℝ := (2 : ℝ) ^ j
lemma kpos (j : ℕ) : 0 < k j := by unfold k; positivity
lemma kone (j : ℕ) : 1 ≤ k j := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
lemma ks : Summable fun j => (k j)⁻¹ := by
  simpa only [k, inv_pow, one_div] using summable_geometric_two
lemma ks2 : Summable fun j => (k j ^ 2)⁻¹ := by
  apply ks.of_nonneg_of_le (fun j => by positivity)
  intro j
  exact inv_anti₀ (kpos j) (by nlinarith [kone j, sq_nonneg (k j - 1)])
noncomputable def A (j : ℕ) (t x : ℝ) := exp (k j ^ 2 * (-t)) * cos (k j * x)
noncomputable def B (j : ℕ) (t x : ℝ) := exp (k j ^ 2 * (-t)) * sin (k j * x)
noncomputable def u (X : E) := ∑' j, (k j ^ 2)⁻¹ * A j (T X) (Q X)
noncomputable def phi (X : E) := ∑' j, (k j ^ 2)⁻¹ * A j (‖X - e 0‖ ^ 2 / 2) (Q X)

lemma decay (j : ℕ) {d t : ℝ} (hd : 0 < d) (ht : d ≤ t) :
    exp (k j ^ 2 * (-t)) ≤ d⁻¹ * (k j)⁻¹ := by
  have hk := kpos j
  have h' : exp (-(k j ^ 2 * d)) ≤ (d * k j)⁻¹ := by
    rw [le_inv_comm₀ (exp_pos _) (by positivity)]
    rw [← exp_neg, neg_neg]
    nlinarith [Real.add_one_le_exp (k j ^ 2 * d),
      mul_nonneg (show 0 ≤ k j ^ 2 - k j by nlinarith [sq_nonneg (k j - 1), kone j]) hd.le]
  rw [mul_inv] at h'
  refine (exp_le_exp.mpr ?_).trans h'
  calc
    k j ^ 2 * (-t) ≤ k j ^ 2 * (-d) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ = -(k j ^ 2 * d) := by ring

lemma trig_bd (j : ℕ) (t x : ℝ) :
    |A j t x| ≤ exp (k j ^ 2 * (-t)) ∧ |B j t x| ≤ exp (k j ^ 2 * (-t)) := by
  simp only [A, B, abs_mul, abs_of_pos (exp_pos _)]
  exact ⟨mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _),
    mul_le_of_le_one_right (exp_pos _).le (abs_sin_le_one _)⟩

lemma u_cont : ContinuousOn u {X | 0 ≤ T X} := by
  refine continuousOn_tsum (fun j => ?_) ks2 (fun j X hX => ?_)
  · unfold A
    fun_prop
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_of_le_one_right (by positivity) ((trig_bd j _ _).1.trans ?_)
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (neg_nonpos.mpr hX))

lemma series_C1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : Set F} (ho : IsOpen V) (hc : IsPreconnected V)
    {f : ℕ → F → ℝ} {g : ℕ → F → F →L[ℝ] ℝ} {b : ℕ → ℝ}
    (hb : Summable b) (hf : ∀ j X, X ∈ V → HasFDerivAt (f j) (g j X) X)
    (hg : ∀ j, ContinuousOn (g j) V) (hgb : ∀ j X, X ∈ V → ‖g j X‖ ≤ b j)
    (hs : ∀ X ∈ V, Summable (fun j => f j X)) :
    ContDiffOn ℝ 1 (fun X => ∑' j, f j X) V ∧
      ∀ X ∈ V, HasFDerivAt (fun Y => ∑' j, f j Y) (∑' j, g j X) X := by
  have hh (X : F) (hX : X ∈ V) :=
    hasFDerivAt_tsum_of_isPreconnected hb ho hc hf hgb hX (hs X hX) hX
  refine ⟨?_, hh⟩
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen ho]
  refine ⟨fun X hX => (hh X hX).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact (continuousOn_tsum hg hb hgb).congr (fun X hX => (hh X hX).fderiv)

lemma term_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t x : F → ℝ} {dt dx : F →L[ℝ] ℝ} {X : F}
    (ht : HasFDerivAt t dt X) (hx : HasFDerivAt x dx X) (j : ℕ) :
    HasFDerivAt (fun Y => (k j ^ 2)⁻¹ * A j (t Y) (x Y))
      (-A j (t X) (x X) • dt - ((k j)⁻¹ * B j (t X) (x X)) • dx) X := by
  have h := ((((ht.neg).const_smul (k j ^ 2)).exp).mul
    ((hx.const_smul (k j)).cos)).const_smul ((k j ^ 2)⁻¹)
  have hn := (kpos j).ne'
  convert h using 1 <;> ext Y <;>
    simp [A, B, smul_eq_mul] <;> field_simp <;> ring

lemma term_summable (t x : ℝ) (ht : 0 ≤ t) :
    Summable fun j => (k j ^ 2)⁻¹ * A j t x := by
  refine Summable.of_norm_bounded ks2 fun j => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) ((trig_bd j t x).1.trans
    (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (neg_nonpos.mpr ht))))

noncomputable def du (j : ℕ) (X : E) : E →L[ℝ] ℝ :=
  -A j (T X) (Q X) • T - ((k j)⁻¹ * B j (T X) (Q X)) • Q

lemma du_bound (j : ℕ) (X : E) {d : ℝ} (hd : 0 < d) (hX : d ≤ T X) :
    ‖du j X‖ ≤ (‖T‖ * d⁻¹ + ‖Q‖) * (k j)⁻¹ := by
  have hA := (trig_bd j (T X) (Q X)).1.trans (decay j hd hX)
  have hB := (trig_bd j (T X) (Q X)).2.trans
    (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)))
  unfold du
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr (kpos j))]
  calc
    _ ≤ (d⁻¹ * (k j)⁻¹) * ‖T‖ + ((k j)⁻¹ * 1) * ‖Q‖ := by gcongr <;> exact (inv_pos.mpr (kpos j)).le
    _ = _ := by ring

lemma u_diff (X : E) (hX : 0 < T X) :
    ContDiffAt ℝ 1 u X ∧ HasFDerivAt u (∑' j, du j X) X ∧ Summable (fun j => du j X) := by
  let d := T X / 2
  have hd : 0 < d := by dsimp [d]; linarith
  let V := {Y : E | d < T Y}
  have ho : IsOpen V := isOpen_lt continuous_const T.continuous
  have hc : IsPreconnected V := (convex_halfSpace_gt T.toLinearMap.isLinear d).isPreconnected
  have hv : X ∈ V := by change d < T X; dsimp [d]; linarith
  have hh (Y : E) (hY : Y ∈ V) : d ≤ T Y := le_of_lt hY
  have hb := ks.mul_left (‖T‖ * d⁻¹ + ‖Q‖)
  have hgb (j : ℕ) (Y : E) (hY : Y ∈ V) := du_bound j Y hd (hh Y hY)
  obtain ⟨h₁, h₂⟩ := series_C1 ho hc hb
    (fun j Y _ => term_deriv (T.hasFDerivAt) (Q.hasFDerivAt) j)
    (g := du) (fun j => by unfold du A B; fun_prop) hgb
    (fun Y hY => term_summable _ _ (by linarith [hh Y hY]))
  exact ⟨h₁.contDiffAt (ho.mem_nhds hv), h₂ X hv, .of_norm_bounded hb (fun j => hgb j X hv)⟩

noncomputable def cap (X : E) := ‖X - e 0‖ ^ 2 / 2
noncomputable def dc (X : E) : E →L[ℝ] ℝ := innerSL ℝ (X - e 0)
lemma cap_diff (X : E) : HasFDerivAt cap (dc X) X := by
  have h := (((hasFDerivAt_id X).sub_const (e 0)).norm_sq.const_smul (1 / 2 : ℝ))
  convert h using 1 <;> ext Y <;> simp [cap, dc, div_eq_mul_inv] <;> ring

lemma cap_nonneg (X : E) : 0 ≤ cap X := by unfold cap; positivity

lemma gaussian (r : ℝ) : r * exp (-(r ^ 2 / 2)) ≤ 2 := by
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  nlinarith [Real.add_one_le_exp (r ^ 2 / 2), sq_nonneg (r - 1 / 2)]

lemma phi_diff : ContDiff ℝ 1 phi := by
  rw [← contDiffOn_univ]
  let G (j : ℕ) (X : E) := -A j (cap X) (Q X) • dc X - ((k j)⁻¹ * B j (cap X) (Q X)) • Q
  refine (series_C1 isOpen_univ isPreconnected_univ (ks.mul_left (2 + ‖Q‖))
    (fun j X _ => term_deriv (cap_diff X) Q.hasFDerivAt j)
    (g := G) (fun j => ?_) (fun j X _ => ?_) (fun X _ => term_summable _ _ (cap_nonneg X))).1
  · unfold G A B cap dc
    fun_prop
  · have hA := (trig_bd j (cap X) (Q X)).1
    have hB := (trig_bd j (cap X) (Q X)).2.trans
      (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (neg_nonpos.mpr (cap_nonneg X))))
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr (kpos j)), dc,
      innerSL_apply_norm]
    have hG : exp (k j ^ 2 * (-cap X)) * ‖X - e 0‖ ≤ 2 * (k j)⁻¹ := by
      have he : k j ^ 2 * (-cap X) = -((k j * ‖X - e 0‖) ^ 2 / 2) := by
        unfold cap
        ring
      rw [he, ← div_eq_mul_inv, le_div_iff₀ (kpos j)]
      simpa only [mul_assoc, mul_left_comm, mul_comm] using gaussian (k j * ‖X - e 0‖)
    calc
      _ ≤ exp (k j ^ 2 * (-cap X)) * ‖X - e 0‖ + ((k j)⁻¹ * 1) * ‖Q‖ := by
        gcongr <;> exact (inv_pos.mpr (kpos j)).le
      _ ≤ 2 * (k j)⁻¹ + ((k j)⁻¹ * 1) * ‖Q‖ := add_le_add_left hG _
      _ = _ := by ring

noncomputable def f (t x : ℝ) := ∑' j, (k j ^ 2)⁻¹ * A j t x
noncomputable def fx (t x : ℝ) := ∑' j, -(k j)⁻¹ * B j t x
noncomputable def fxx (t x : ℝ) := ∑' j, -A j t x

lemma cos_diff (j : ℕ) (t x : ℝ) :
    HasDerivAt (fun y => (k j ^ 2)⁻¹ * A j t y) (-(k j)⁻¹ * B j t x) x := by
  have h := ((hasDerivAt_const_mul (x := x) (k j)).cos.const_mul (exp (k j ^ 2 * (-t)))).const_mul
    ((k j ^ 2)⁻¹)
  have he : -(k j)⁻¹ * B j t x =
      (k j ^ 2)⁻¹ * (exp (k j ^ 2 * (-t)) * (-sin (k j * x) * k j)) := by
    unfold B
    field_simp [(kpos j).ne']
    <;> ring
  rw [he]
  exact h

lemma sin_diff (j : ℕ) (t x : ℝ) :
    HasDerivAt (fun y => -(k j)⁻¹ * B j t y) (-A j t x) x := by
  have h := ((hasDerivAt_const_mul (x := x) (k j)).sin.const_mul (exp (k j ^ 2 * (-t)))).const_mul
    (-(k j)⁻¹)
  have he : -A j t x = -(k j)⁻¹ * (exp (k j ^ 2 * (-t)) * (cos (k j * x) * k j)) := by
    unfold A
    field_simp [(kpos j).ne']
    <;> ring
  rw [he]
  exact h

lemma slice_diff (t : ℝ) (ht : 0 < t) :
    ContDiff ℝ 2 (f t) ∧ iteratedDeriv 2 (f t) = fxx t := by
  have hB (j : ℕ) (x : ℝ) : ‖-(k j)⁻¹ * B j t x‖ ≤ (k j)⁻¹ := by
    rw [norm_mul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr (kpos j)), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (inv_pos.mpr (kpos j)).le ((trig_bd j t x).2.trans
      (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith))))
  have hA (j : ℕ) (x : ℝ) : ‖-A j t x‖ ≤ t⁻¹ * (k j)⁻¹ := by
    rw [norm_neg, Real.norm_eq_abs]
    exact (trig_bd j t x).1.trans (decay j ht le_rfl)
  have h₁ (x : ℝ) : HasDerivAt (f t) (fx t x) x :=
    hasDerivAt_tsum ks (cos_diff · t) hB (term_summable t 0 ht.le) x
  have h₂ (x : ℝ) : HasDerivAt (fx t) (fxx t x) x :=
    hasDerivAt_tsum (ks.mul_left t⁻¹) (sin_diff · t) hA
      (.of_norm_bounded ks fun j => hB j 0) x
  have h₃ : Continuous (fxx t) := continuous_tsum (fun j => by unfold A; fun_prop)
    (ks.mul_left t⁻¹) hA
  have he₁ : deriv (f t) = fx t := funext fun x => (h₁ x).deriv
  have he₂ : deriv (fx t) = fxx t := funext fun x => (h₂ x).deriv
  refine ⟨?_, ?_⟩
  · rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiff_succ_iff_deriv, he₁, contDiff_one_iff_deriv, he₂]
    exact ⟨fun x => (h₁ x).differentiableAt, by simp, fun x => (h₂ x).differentiableAt, h₃⟩
  · rw [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one, he₁, he₂]

lemma slice_eval (t : ℝ) (y : S) : u (WithLp.toLp 2 (t, y)) = f t (P y) := rfl

lemma lap_eval (t : ℝ) (ht : 0 < t) (y : S) :
    Laplacian.laplacian (fun z : S => u (WithLp.toLp 2 (t, z))) y = fxx t (P y) := by
  change Laplacian.laplacian (f t ∘ P) y = _
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 1) ℝ)]
  simp only [Fin.sum_univ_one, P.iteratedFDeriv_comp_right (slice_diff t ht).1 y (by norm_num : (2 : ℕ∞ω) ≤ 2),
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rw [← (slice_diff t ht).2, iteratedDeriv_eq_iteratedFDeriv]
  congr 1
  ext i
  fin_cases i <;> simp [P, EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply]

lemma time_gradient (X : E) : T (gradient u X) = fderiv ℝ u X (e 1) := by
  calc
    _ = ⟪gradient u X, e 1⟫ := by
      simp only [WithLp.prod_inner_apply, e, WithLp.ofLp_toLp, Real.inner_apply, mul_one,
        inner_zero_right, add_zero]
      <;> rfl
    _ = _ := inner_gradient_left

lemma eval_time (X : E) (hX : 0 < T X) : T (gradient u X) = fxx (T X) (Q X) := by
  obtain ⟨_, h, hs⟩ := u_diff X hX
  rw [time_gradient, h.fderiv]
  let L := ContinuousLinearMap.apply ℝ ℝ (e 1)
  change L (∑' j, du j X) = _
  rw [L.map_tsum hs]
  exact tsum_congr fun j => by simp [L, du, Q, T, e, fxx]

lemma time_deriv (X : E) (hX : 0 < T X) :
    deriv (fun t : ℝ => u (WithLp.toLp 2 (t, X.snd))) X.fst = T (gradient u X) := by
  let L : ℝ →L[ℝ] E := (1 : ℝ →L[ℝ] ℝ).smulRight (e 1)
  have hl : HasDerivAt (fun t : ℝ => WithLp.toLp 2 (t, X.snd)) (e 1) X.fst := by
    have hh := (L.hasFDerivAt (x := X.fst)).hasDerivAt.add_const (WithLp.toLp 2 (0, X.snd))
    have he : (fun t : ℝ => WithLp.toLp 2 (t, X.snd)) =
        fun t => L t + WithLp.toLp 2 (0, X.snd) := by
      funext t
      apply WithLp.ofLp_injective 2
      simp [L, e]
    rw [he]
    simpa [L] using hh
  have h := (u_diff X hX).2.1.comp_hasDerivAt X.fst hl
  rw [time_gradient, (u_diff X hX).2.1.fderiv]
  exact h.deriv

lemma caloric : IsCaloricOn u D := by
  refine ⟨fun X hX => (u_diff X (time_ball X hX).1).1.contDiffWithinAt, fun X hX => ?_⟩
  have ht := (time_ball X hX).1
  refine ⟨((slice_diff (T X) ht).1.comp P.contDiff).contDiffAt, ?_⟩
  rw [time_deriv X ht, eval_time X ht]
  exact (lap_eval (T X) ht X.snd).symm

lemma trace (X : E) (hX : X ∈ frontier D) :
    Tendsto u (𝓝[D] X) (𝓝 (phi X)) := by
  have hn : ‖X - e 1‖ = 1 := mem_sphere_iff_norm.mp (frontier_ball_subset_sphere hX)
  have ht : 0 ≤ T X := by
    have hh := WithLp.norm_fst_le ℝ (X - e 1)
    change |T X - 1| ≤ ‖X - e 1‖ at hh
    linarith [(abs_le.mp (hn ▸ hh)).1]
  have he : cap X = T X := by unfold cap; rw [distance_sq, hn]; ring
  have hv : phi X = u X := by
    change (∑' j, (k j ^ 2)⁻¹ * A j (cap X) (Q X)) = u X
    rw [he]
    rfl
  rw [hv]
  exact ((u_cont X ht).mono fun Y hY => (time_ball Y hY).1.le).tendsto

lemma e_cont : Continuous e := by
  unfold e
  fun_prop

lemma bad (v : E) : ¬ Tendsto (gradient u) (𝓝[D] (e 0)) (𝓝 v) := by
  intro h
  let I := Ioo (0 : ℝ) 2
  have hi : ∀ᶠ t in 𝓝[I] (0 : ℝ), t ∈ I := eventually_mem_nhdsWithin
  have hn : NeBot (𝓝[I] (0 : ℝ)) := mem_closure_iff_nhdsWithin_neBot.mp
    (by change 0 ∈ closure (Ioo (0 : ℝ) 2); rw [closure_Ioo (by norm_num)]; norm_num)
  have he : Tendsto e (𝓝[I] (0 : ℝ)) (𝓝[D] (e 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨e_cont.continuousAt.continuousWithinAt, ?_⟩
    filter_upwards [hi] with t ht
    have ha : |t - 1| < 1 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    apply mem_ball_iff_norm.mpr
    simpa [e, ← WithLp.toLp_sub, WithLp.norm_toLp_fst 2 ℝ S, Real.norm_eq_abs] using ha
  have hl : Tendsto (fun t => -T (gradient u (e t))) (𝓝[I] (0 : ℝ)) (𝓝 (-T v)) :=
    (T.continuous.continuousAt.tendsto.comp (h.comp he)).neg
  obtain ⟨N, hN⟩ := exists_nat_gt (-T v)
  have hh : Tendsto (fun t : ℝ => ∑ j ∈ Finset.range N, exp (k j ^ 2 * (-t)))
      (𝓝[I] (0 : ℝ)) (𝓝 (N : ℝ)) := by
    have hc : Continuous (fun t : ℝ => ∑ j ∈ Finset.range N, exp (k j ^ 2 * (-t))) := by fun_prop
    have hc' := (hc.continuousAt (x := (0 : ℝ))).continuousWithinAt (s := I).tendsto
    simpa using hc' 
  refine (not_le_of_gt hN) (le_of_tendsto_of_tendsto hh hl ?_)
  filter_upwards [hi] with t ht
  have hsum : Summable (fun j => exp (k j ^ 2 * (-t))) := .of_norm_bounded
    (ks.mul_left t⁻¹) (fun j => by rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact decay j ht.1 le_rfl)
  rw [eval_time (e t) ht.1]
  have hx : fxx (T (e t)) (Q (e t)) = -(∑' j, exp (k j ^ 2 * (-t))) := by
    simp [fxx, A, T, Q, e, tsum_neg]
  rw [hx, neg_neg]
  exact hsum.sum_le_tsum _ (fun j _ => (exp_pos _).le)

end OMA.P_mo_414828

open OMA.P_mo_414828

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414828.main) := by
  intro h
  have hb : e 0 ∈ frontier D := by
    rw [D, frontier_ball _ one_ne_zero]
    apply mem_sphere_iff_norm.mpr
    norm_num [e, ← WithLp.toLp_sub, WithLp.norm_toLp_fst 2 ℝ S, Real.norm_eq_abs]
  obtain ⟨v, hv⟩ := h 1 (by decide) D isOpen_ball (isConnected_ball one_pos) isBounded_ball
    (fun X hX => (time_ball X hX).1) D_boundary phi u phi_diff.contDiffOn caloric
    (fun X hX => trace X hX.1) (e 0) hb
  exact bad v hv
