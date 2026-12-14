import OMAStatements.S_mo_341772

/- Crux. For every natural number n, every open Ω ⊆ Space n with HasC1Boundary Ω,
and every x ∈ frontier Ω, there exists z : Space n such that for every
y ∈ frontier Ω with ‖y - z‖ ≤ ‖x - z‖, there exists φ : Space n → ℝ with
DefinesBoundaryAt Ω y φ and 0 < ⟪gradient φ y, y - z⟫. -/

open Set Filter InnerProductSpace
open scoped Topology Laplacian RealInnerProductSpace

namespace OMA
open S_mo_341772

variable {n : ℕ} {Ω : Set (Space n)}

private theorem penalty_center (hΩ : IsOpen Ω) (hbd : HasC1Boundary Ω)
    {x : Space n} (hx : x ∈ frontier Ω) :
    ∃ z : Space n, ∀ y ∈ frontier Ω, ‖y - z‖ ≤ ‖x - z‖ →
      ∃ φ : Space n → ℝ, DefinesBoundaryAt Ω y φ ∧
        0 < ⟪gradient φ y, y - z⟫ := by
  obtain ⟨φ, hφ, hzero, hne, heq⟩ := hbd x hx
  let g := gradient φ x
  have hg : 0 < ‖g‖ := norm_pos_iff.mpr hne
  have hgrad : ContinuousAt (gradient φ) x := by
    change ContinuousAt (fun y => (InnerProductSpace.toDual ℝ (Space n)).symm
      (fderiv ℝ φ y)) x
    exact (InnerProductSpace.toDual ℝ (Space n)).symm.continuous.continuousAt.comp
      (hφ.fderiv_right (m := 0) (by norm_num)).continuousAt
  obtain ⟨U, hU, hφU⟩ := hφ.contDiffOn (m := 1) le_rfl (by simp)
  have hdiff : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 φ y :=
    (Filter.eventually_mem_set.mpr hU).eventually_nhds.mono fun y hy => hφU.contDiffAt hy
  have hnear : ∀ᶠ y in 𝓝 x, ‖gradient φ y - g‖ < ‖g‖ / 16 := by
    simpa [g, Metric.mem_ball, dist_eq_norm] using
      hgrad.tendsto.eventually (Metric.ball_mem_nhds (gradient φ x) (by positivity : 0 < ‖g‖ / 16))
  have htangent := (hφ.differentiableAt (by norm_num)).hasFDerivAt.isLittleO.bound
    (show 0 < ‖g‖ / 16 by positivity)
  have hlocal := hdiff.and (heq.eventually_nhds.and (hnear.and htangent))
  obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.mp hlocal
  let r := e / (4 * ‖g‖)
  have hr : 0 < r := by dsimp [r]; positivity
  have hre : r * ‖g‖ = e / 4 := by dsimp [r]; field_simp
  let z := x - r • g
  have hxz : x - z = r • g := by dsimp [z]; abel
  have hxz' : ‖x - z‖ = r * ‖g‖ := by rw [hxz, norm_smul, Real.norm_of_nonneg hr.le]
  refine ⟨z, fun y hy hyz => ?_⟩
  have hyx : ‖y - x‖ ≤ 2 * r * ‖g‖ := by
    calc
      ‖y - x‖ = ‖(y - z) - (x - z)‖ := by congr 1; abel
      _ ≤ ‖y - z‖ + ‖x - z‖ := norm_sub_le _ _
      _ ≤ 2 * r * ‖g‖ := by rw [hxz'] at hyz ⊢; linarith
  obtain ⟨hφy, heqy, hgy, hty⟩ := hball
    (show y ∈ Metric.ball x e by rw [Metric.mem_ball, dist_eq_norm]; linarith)
  rw [hΩ.frontier_eq] at hy
  -- The local sign condition and continuity force φ to vanish on the frontier.
  have hφyz : φ y = 0 := by
    apply le_antisymm
    · by_contra! hypos
      have hpos : ∀ᶠ w in 𝓝 y, 0 < φ w :=
        hφy.continuousAt.eventually (lt_mem_nhds hypos)
      exact (mem_closure_iff_frequently.mp hy.1) <|
        (heqy.and hpos).mono fun w ⟨hw, hp⟩ hwΩ => (not_lt_of_ge hp.le) (hw.mp hwΩ)
    · exact le_of_not_gt fun hn => hy.2 (heqy.self_of_nhds.mpr hn)
  have hgn : gradient φ y ≠ 0 := by
    intro h
    rw [h, zero_sub, norm_neg] at hgy
    linarith
  refine ⟨φ, ⟨hφy, hφyz, hgn, heqy⟩, ?_⟩
  have h1 : |⟪g, y - x⟫| ≤ ‖g‖ / 16 * ‖y - x‖ := by
    have h : ‖φ y - φ x - fderiv ℝ φ x (y - x)‖ ≤ ‖g‖ / 16 * ‖y - x‖ := hty
    simpa [hφyz, hzero, ← inner_gradient_left, g, Real.norm_eq_abs] using h
  have h2 : |⟪gradient φ y - g, y - x⟫| ≤ ‖g‖ / 16 * ‖y - x‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hgy.le (norm_nonneg _))
  have h3 : |⟪gradient φ y - g, g⟫| ≤ ‖g‖ / 16 * ‖g‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hgy.le hg.le)
  have h4 := (abs_le.mp h1).1
  have h5 := (abs_le.mp h2).1
  have h6 := (abs_le.mp h3).1
  have h7 := mul_le_mul_of_nonneg_left hyx (show 0 ≤ ‖g‖ / 16 by positivity)
  have h8 := mul_le_mul_of_nonneg_left h6 hr.le
  rw [inner_sub_left] at h5 h8
  rw [real_inner_self_eq_norm_sq] at h8
  have heqz : y - z = (y - x) + r • g := by rw [← hxz]; abel
  rw [heqz, inner_add_right, real_inner_smul_right]
  have hp : 0 < r * ‖g‖ ^ 2 := by positivity
  nlinarith


private theorem eventually_contDiff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} {k : ℕ}
    (h : ContDiffAt ℝ k f x) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ k f y := by
  obtain ⟨U, hU, hc⟩ := h.contDiffOn (m := k) le_rfl (by simp)
  exact (Filter.eventually_mem_set.mpr hU).eventually_nhds.mono fun y hy => hc.contDiffAt hy

private theorem line_hasDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E →L[ℝ] F}
    {x v : E} {s : ℝ} (h : HasFDerivAt f f' (x + s • v)) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (f' v) s := by
  exact h.comp_hasDerivAt s (by simpa using ((hasDerivAt_id s).smul_const v).const_add x)

private theorem left_lt_of_deriv_pos {f : ℝ → ℝ} {a d : ℝ}
    (h : HasDerivWithinAt f d (Iic a) a) (hd : 0 < d) :
    ∀ᶠ b in 𝓝[<] a, f b < f a := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp
    (h.mono Iio_subset_Iic_self)
  filter_upwards [ht.eventually (lt_mem_nhds hd), self_mem_nhdsWithin] with b hb hba
  rw [slope_def_field, lt_div_iff_of_neg (sub_neg.mpr hba), zero_mul, sub_neg] at hb
  exact hb

private theorem deriv_nonneg_at_left_max {f : ℝ → ℝ} {a d : ℝ}
    (h : HasDerivWithinAt f d (Iic a) a) (hm : ∀ᶠ b in 𝓝[<] a, f b ≤ f a) :
    0 ≤ d := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp
    (h.mono Iio_subset_Iic_self)
  refine ge_of_tendsto ht ?_
  filter_upwards [hm, self_mem_nhdsWithin] with b hb hba
  rw [slope_def_field]
  exact div_nonneg_iff.mpr (Or.inr ⟨sub_nonpos.mpr hb, sub_nonpos.mpr hba.le⟩)

private theorem second_nonpos_at_max {f : ℝ → ℝ} {a d : ℝ}
    (hf : ContDiffAt ℝ 2 f a) (h : HasDerivAt (deriv f) d a) (hm : IsLocalMax f a) :
    d ≤ 0 := by
  by_contra! hd
  have hneg := left_lt_of_deriv_pos h.hasDerivWithinAt hd
  rw [hm.deriv_eq_zero] at hneg
  rw [eventually_nhdsWithin_iff] at hneg
  have hdiff := (eventually_contDiff hf).mono
    (fun b hb => hb.differentiableAt (by norm_num))
  obtain ⟨e, he, he'⟩ := Metric.mem_nhds_iff.mp (hneg.and (hdiff.and hm))
  let b := a - e / 2
  have hba : b < a := by dsimp [b]; linarith
  have ball : Icc b a ⊆ Metric.ball a e := by
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2)]
    dsimp [b] at hx
    linarith [hx.1]
  have hco : ContinuousOn f (Icc b a) :=
    fun x hx => (he' (ball hx)).2.1.continuousAt.continuousWithinAt
  have hdo : DifferentiableOn ℝ f (Ioo b a) :=
    fun x hx => (he' (ball (Ioo_subset_Icc_self hx))).2.1.differentiableWithinAt
  obtain ⟨q, hq, hq'⟩ := exists_deriv_eq_slope f hba hco hdo
  have hqneg : deriv f q < 0 := (he' (ball (Ioo_subset_Icc_self hq))).1 hq.2
  have hb := (he' (ball (left_mem_Icc.mpr hba.le))).2.2
  rw [hq'] at hqneg
  exact (not_lt_of_ge (div_nonneg (sub_nonneg.mpr hb) (sub_pos.mpr hba).le)) hqneg

private theorem line_second {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (v : E) (h : ContDiffAt ℝ 2 f x) :
    HasDerivAt (deriv (fun s : ℝ => f (x + s • v)))
      (fderiv ℝ (fderiv ℝ f) x v v) 0 := by
  have hline : ContinuousAt (fun s : ℝ => x + s • v) 0 := by fun_prop
  have hnear : ∀ᶠ s : ℝ in 𝓝 0, ContDiffAt ℝ 2 f (x + s • v) := by
    apply (show Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) by
      simpa only [ContinuousAt, zero_smul, add_zero] using hline).eventually
    exact eventually_contDiff h
  have hf : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (x + (0 : ℝ) • v) := by
    simpa using ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt
  have hh := (line_hasDeriv hf).clm_apply (hasDerivAt_const 0 v)
  apply (show HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • v) v)
    (fderiv ℝ (fderiv ℝ f) x v v) 0 by simpa using hh).congr_of_eventuallyEq
  filter_upwards [hnear] with s hs
  exact (line_hasDeriv (hs.differentiableAt (by norm_num)).hasFDerivAt).deriv

private theorem laplacian_diagonal {f : Space n → ℝ} (x : Space n) :
    Δ f x = ∑ i, fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.basisFun (Fin n) ℝ i)
      (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp [iteratedFDeriv_two_apply]

private theorem laplacian_nonpos_at_max {f : Space n → ℝ} {x : Space n}
    (hf : ContDiffAt ℝ 2 f x) (hm : IsLocalMax f x) : Δ f x ≤ 0 := by
  rw [laplacian_diagonal]
  apply Finset.sum_nonpos
  intro i _
  let v := EuclideanSpace.basisFun (Fin n) ℝ i
  have hc : ContDiffAt ℝ 2 (fun s : ℝ => x + s • v) 0 := by fun_prop
  have hh : ContDiffAt ℝ 2 (fun s : ℝ => f (x + s • v)) 0 :=
    (show ContDiffAt ℝ 2 f (x + (0 : ℝ) • v) by simpa using hf).comp 0 hc
  have hmax : IsLocalMax (fun s : ℝ => f (x + s • v)) 0 := by
    have ht : Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) := by
      simpa [ContinuousAt] using hc.continuousAt
    change ∀ᶠ s : ℝ in 𝓝 0, f (x + s • v) ≤ f (x + (0 : ℝ) • v)
    simpa using ht.eventually hm
  exact second_nonpos_at_max hh (line_second v hf) hmax

private theorem norm_sq_line (x v z : Space n) (s : ℝ) :
    HasDerivAt (fun t : ℝ => ‖x + t • v - z‖ ^ 2) (2 * ⟪x + s • v - z, v⟫) s := by
  simpa using ((((hasDerivAt_id s).smul_const v).const_add x).sub_const z).norm_sq

private theorem norm_sq_smooth (z : Space n) :
    ContDiff ℝ 2 (fun x : Space n => ‖x - z‖ ^ 2) :=
  ContDiff.norm_sq ℝ (contDiff_id.sub contDiff_const)

private theorem laplacian_norm_sq (x z : Space n) :
    Δ (fun y : Space n => ‖y - z‖ ^ 2) x = 2 * (n : ℝ) := by
  rw [laplacian_diagonal]
  have H (i : Fin n) :
      fderiv ℝ (fderiv ℝ (fun y : Space n => ‖y - z‖ ^ 2)) x
        (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ i) = 2 := by
    let v := EuclideanSpace.basisFun (Fin n) ℝ i
    have hv : ‖v‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.norm_eq_one i
    have heq (s : ℝ) :
        deriv (fun t : ℝ => ‖x + t • v - z‖ ^ 2) s = 2 * ⟪x - z, v⟫ + 2 * s := by
      rw [(norm_sq_line x v z s).deriv,
        show x + s • v - z = (x - z) + s • v by abel,
        inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]
      ring
    have hd : HasDerivAt (fun s : ℝ => 2 * ⟪x - z, v⟫ + 2 * s) 2 0 := by
      simpa only [id_eq, mul_one] using
        ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (2 * ⟪x - z, v⟫)
    have h2 := line_second (x := x) v (norm_sq_smooth z).contDiffAt
    rw [show deriv (fun t : ℝ => ‖x + t • v - z‖ ^ 2) = _ from funext heq] at h2
    exact h2.deriv.symm.trans hd.deriv
  simp only [H, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem inward_line {x : Space n} {φ : Space n → ℝ}
    (h : DefinesBoundaryAt Ω x φ) :
    ∀ᶠ s : ℝ in 𝓝[<] 0, x + s • gradient φ x ∈ Ω := by
  obtain ⟨hc, hz, hn, he⟩ := h
  have hd : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • gradient φ x) := by
    simpa using (hc.differentiableAt (by norm_num)).hasFDerivAt
  have hdp : 0 < fderiv ℝ φ x (gradient φ x) := by
    rw [← inner_gradient_left, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hn)
  have hlt := left_lt_of_deriv_pos (line_hasDeriv hd).hasDerivWithinAt hdp
  have ht : Tendsto (fun s : ℝ => x + s • gradient φ x) (𝓝[<] 0) (𝓝 x) := by
    have hct : ContinuousAt (fun s : ℝ => x + s • gradient φ x) 0 := by fun_prop
    refine (show Tendsto (fun s : ℝ => x + s • gradient φ x) (𝓝 (0 : ℝ)) (𝓝 x) by
      simpa [ContinuousAt] using hct).mono_left
      nhdsWithin_le_nhds
  filter_upwards [ht.eventually he, hlt] with s hs hl
  exact hs.mpr (by simpa [hz] using hl)

private theorem slice_continuous {T : ℝ} {w : ℝ → Space n → ℝ}
    (hw : ClassicalNeumann Ω T w) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ContinuousOn (w t) (closure Ω) :=
  hw.1.comp (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨ht, hx⟩)

private theorem initial_le_closure {T : ℝ} (hT : 0 < T) {w : ℝ → Space n → ℝ}
    (hw : ClassicalNeumann Ω T w) (hi : ∀ x ∈ Ω, w 0 x ≤ 0) :
    ∀ x ∈ closure Ω, w 0 x ≤ 0 := by
  intro x hx
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hx
  exact le_of_tendsto ((slice_continuous hw ⟨le_rfl, hT⟩ x hx).mono subset_closure)
    (by filter_upwards [self_mem_nhdsWithin] with y hy; exact hi y hy)

private theorem maximum_neumann (hΩ : IsOpen Ω) (hbounded : Bornology.IsBounded Ω)
    (hbd : HasC1Boundary Ω) {T D : ℝ} (hT : 0 < T) (hD : 0 < D)
    {w : ℝ → Space n → ℝ} (hw : ClassicalNeumann Ω T w)
    (hi : ∀ x ∈ Ω, w 0 x ≤ 0)
    (hpde : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, 0 < w t x →
      deriv (fun s => w s x) t - D * Δ (w t) x ≤ -w t x) :
    ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, w t x ≤ 0 := by
  intro t ht x hx
  by_contra! hpos
  let S := Icc 0 t ×ˢ closure Ω
  have hST : S ⊆ Ico 0 T ×ˢ closure Ω :=
    fun a ha => ⟨⟨ha.1.1, ha.1.2.trans_lt ht.2⟩, ha.2⟩
  have hS : IsCompact S := isCompact_Icc.prod (Metric.isCompact_of_isClosed_isBounded
    isClosed_closure hbounded.closure)
  have hnS : S.Nonempty := ⟨(t, x), ⟨ht.1, le_rfl⟩, hx⟩
  obtain ⟨p, hp, hm⟩ := hS.exists_isMaxOn hnS (hw.1.mono hST)
  let M := w p.1 p.2
  have hM : 0 < M := hpos.trans_le (hm (show (t, x) ∈ S from ⟨⟨ht.1, le_rfl⟩, hx⟩))
  obtain ⟨z, hz⟩ : ∃ z : Space n, ∀ y ∈ frontier Ω, ‖y - z‖ ≤ ‖p.2 - z‖ →
      ∃ φ : Space n → ℝ, DefinesBoundaryAt Ω y φ ∧ 0 < ⟪gradient φ y, y - z⟫ := by
    by_cases hpΩ : p.2 ∈ Ω
    · refine ⟨p.2, fun y hy hdist => ?_⟩
      have hey : y = p.2 := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
        (by simpa using hdist) (norm_nonneg _)))
      rw [hey, hΩ.frontier_eq] at hy
      exact (hy.2 hpΩ).elim
    · exact penalty_center hΩ hbd (by rw [hΩ.frontier_eq]; exact ⟨hp.2, hpΩ⟩)
  -- The perturbed maximum stays within the radius controlled by the penalty center.
  let q := fun y : Space n => ‖y - z‖ ^ 2
  let A := q p.2 + D * (2 * (n : ℝ)) + 1
  have hA : 0 < A := by dsimp [A, q]; positivity
  let ε := M / (2 * A)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεA : ε * A = M / 2 := by dsimp [ε]; field_simp
  have hsmall : ε * q p.2 + D * (ε * (2 * (n : ℝ))) < M := by
    dsimp [A] at hεA
    nlinarith
  let F := fun a : ℝ × Space n => w a.1 a.2 - ε * q a.2
  have hcont : ContinuousOn F S :=
    (hw.1.mono hST).sub (show ContinuousOn (fun a : ℝ × Space n => ε * q a.2) S by
      dsimp [q]
      fun_prop)
  obtain ⟨a, ha, hmax⟩ := hS.exists_isMaxOn hnS hcont
  have hF : M - ε * q p.2 ≤ w a.1 a.2 - ε * q a.2 := hmax hp
  have hwmax : w a.1 a.2 ≤ M := hm ha
  have hq : q a.2 ≤ q p.2 := by
    by_contra! h
    have hh := mul_lt_mul_of_pos_left h hε
    linarith
  have hwa : M - ε * q p.2 ≤ w a.1 a.2 := hF.trans
    (sub_le_self _ (mul_nonneg hε.le (sq_nonneg _)))
  have hwpos : 0 < w a.1 a.2 := by
    have hh : 0 ≤ D * (ε * (2 * (n : ℝ))) := by positivity
    linarith
  have hat₀ : 0 < a.1 := by
    by_contra! hn
    have hzero : a.1 = 0 := le_antisymm hn ha.1.1
    exact hwpos.not_ge (hzero ▸ initial_le_closure hT hw hi a.2 ha.2)
  have hat : a.1 ∈ Ioo 0 T := ⟨hat₀, ha.1.2.trans_lt ht.2⟩
  have hax : a.2 ∈ Ω := by
    by_contra hn
    have haf : a.2 ∈ frontier Ω := by rw [hΩ.frontier_eq]; exact ⟨ha.2, hn⟩
    have hdist : ‖a.2 - z‖ ≤ ‖p.2 - z‖ := by
      dsimp [q] at hq
      nlinarith [norm_nonneg (a.2 - z), norm_nonneg (p.2 - z)]
    obtain ⟨φ, hφ, hangle⟩ := hz a.2 haf hdist
    let g := gradient φ a.2
    have hsp := (hw.2 a.1 hat).2.2 a.2 haf φ hφ
    have hh := hsp.sub
      (((norm_sq_line a.2 g z 0).const_mul ε).hasDerivWithinAt (s := Iic (0 : ℝ)))
    have hleft : ∀ᶠ s : ℝ in 𝓝[<] 0,
        w a.1 (a.2 + s • g) - ε * ‖a.2 + s • g - z‖ ^ 2 ≤
          w a.1 (a.2 + (0 : ℝ) • g) - ε * ‖a.2 + (0 : ℝ) • g - z‖ ^ 2 := by
      filter_upwards [inward_line hφ] with s hs
      have hval : F (a.1, a.2 + s • g) ≤ F a :=
        hmax (show (a.1, a.2 + s • g) ∈ S from ⟨ha.1, subset_closure hs⟩)
      simpa only [F, q, zero_smul, add_zero] using hval
    have hcontr := deriv_nonneg_at_left_max hh hleft
    simp only [zero_smul, add_zero, zero_sub] at hcontr
    rw [real_inner_comm] at hcontr
    exact (neg_lt_zero.mpr (mul_pos hε (mul_pos (by norm_num) hangle))).not_ge hcontr
  have htime : 0 ≤ deriv (fun s => w s a.2) a.1 := by
    apply deriv_nonneg_at_left_max ((hw.2 a.1 hat).2.1 a.2 hax).hasDerivAt.hasDerivWithinAt
    have hprev : ∀ᶠ s in 𝓝[<] a.1, 0 < s :=
      (show ∀ᶠ s in 𝓝 a.1, 0 < s from Ioi_mem_nhds hat₀).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hprev] with s hs hs₀
    have hv : F (s, a.2) ≤ F a :=
      hmax (show (s, a.2) ∈ S from ⟨⟨hs₀.le, hs.le.trans ha.1.2⟩, ha.2⟩)
    dsimp [F] at hv
    linarith
  have hspace : IsLocalMax (fun y => w a.1 y - ε * q y) a.2 := by
    change ∀ᶠ y in 𝓝 a.2, w a.1 y - ε * q y ≤ w a.1 a.2 - ε * q a.2
    filter_upwards [hΩ.eventually_mem hax] with y hy
    exact hmax (show (a.1, y) ∈ S from ⟨ha.1, subset_closure hy⟩)
  have hwcd := ((hw.2 a.1 hat).1 a.2 hax).contDiffAt (hΩ.mem_nhds hax)
  have hqcd : ContDiffAt ℝ 2 q a.2 := (norm_sq_smooth z).contDiffAt
  have hεcd : ContDiffAt ℝ 2 (ε • q) a.2 := contDiffAt_const.smul hqcd
  have hΔ := laplacian_nonpos_at_max (hwcd.sub hεcd) hspace
  change Δ (w a.1 - ε • q) a.2 ≤ 0 at hΔ
  rw [hwcd.laplacian_sub hεcd, laplacian_smul ε hqcd,
    show Δ q a.2 = 2 * (n : ℝ) from laplacian_norm_sq a.2 z] at hΔ
  have hΔ' := mul_le_mul_of_nonneg_left (sub_nonpos.mp hΔ) hD.le
  have hbulk := hpde a.1 hat a.2 hax hwpos
  simp only [smul_eq_mul] at hΔ'
  linarith

private theorem exp_deriv (k t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (k * s)) (k * Real.exp (k * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id t).const_mul k).exp

-- The exponential weight gives the interior inequality a strictly negative right-hand side.
private theorem weighted_bulk {D C : ℝ} {c u v : ℝ → Space n → ℝ}
    {t : ℝ} {x : Space n} (hcu : ContDiffAt ℝ 2 (u t) x)
    (hcv : ContDiffAt ℝ 2 (v t) x) (hu : DifferentiableAt ℝ (fun s => u s x) t)
    (hv : DifferentiableAt ℝ (fun s => v s x) t) (hc : c t x ≤ C)
    (hr : S_mo_341772.residual D c u t x ≤ S_mo_341772.residual D c v t x) :
    let w := fun t x => Real.exp (-(C + 1) * t) * (u t x - v t x)
    0 < w t x → deriv (fun s => w s x) t - D * Δ (w t) x ≤ -w t x := by
  intro w hp
  let k := -(C + 1)
  have hdu := hu.hasDerivAt.sub hv.hasDerivAt
  have hd := ((exp_deriv k t).mul hdu).deriv
  change deriv (fun s => w s x) t = _ at hd
  have hΔ : Δ (w t) x = Real.exp (k * t) * (Δ (u t) x - Δ (v t) x) := by
    change Δ (Real.exp (k * t) • (u t - v t)) x = _
    have hcd : ContDiffAt ℝ 2 (u t - v t) x := hcu.sub hcv
    rw [laplacian_smul _ hcd, hcu.laplacian_sub hcv, smul_eq_mul]
  unfold S_mo_341772.residual at hr
  have hdiff : deriv (fun s => u s x) t - deriv (fun s => v s x) t -
      D * (Δ (u t) x - Δ (v t) x) ≤ c t x * (u t x - v t x) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hdiff (Real.exp_pos (k * t)).le
  have hcoef : c t x + k ≤ -1 := by dsimp [k]; linarith
  have hcoef' := mul_le_mul_of_nonneg_right hcoef hp.le
  change (c t x + k) * (Real.exp (k * t) * (u t x - v t x)) ≤
    -1 * (Real.exp (k * t) * (u t x - v t x)) at hcoef'
  calc
    deriv (fun s => w s x) t - D * Δ (w t) x =
        Real.exp (k * t) * (deriv (fun s => u s x) t - deriv (fun s => v s x) t -
          D * (Δ (u t) x - Δ (v t) x)) + k * (Real.exp (k * t) * (u t x - v t x)) := by
      rw [hd, hΔ]
      simp only [Pi.sub_apply]
      ring
    _ ≤ Real.exp (k * t) * (c t x * (u t x - v t x)) +
        k * (Real.exp (k * t) * (u t x - v t x)) := add_le_add hmul le_rfl
    _ = (c t x + k) * (Real.exp (k * t) * (u t x - v t x)) := by ring
    _ ≤ -1 * (Real.exp (k * t) * (u t x - v t x)) := hcoef'
    _ = -w t x := by change _ = -(Real.exp (k * t) * (u t x - v t x)); ring

private theorem comparison (hΩ : IsOpen Ω) (hbounded : Bornology.IsBounded Ω)
    (hbd : HasC1Boundary Ω) {T D C : ℝ} {c : ℝ → Space n → ℝ}
    (hT : 0 < T) (hD : 0 < D)
    (hc : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, |c t x| ≤ C)
    (u v : ℝ → Space n → ℝ) (hu : ClassicalNeumann Ω T u) (hv : ClassicalNeumann Ω T v)
    (hi : ∀ x ∈ Ω, u 0 x ≤ v 0 x)
    (hr : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, residual D c u t x ≤ residual D c v t x) :
    ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, u t x ≤ v t x := by
  let k := -(C + 1)
  let w := fun t x => Real.exp (k * t) * (u t x - v t x)
  have hw : ClassicalNeumann Ω T w := by
    constructor
    · have he : Continuous (fun a : ℝ × Space n => Real.exp (k * a.1)) := by fun_prop
      exact he.continuousOn.mul (hu.1.sub hv.1)
    · intro t ht
      obtain ⟨hu₁, hu₂, hu₃⟩ := hu.2 t ht
      obtain ⟨hv₁, hv₂, hv₃⟩ := hv.2 t ht
      refine ⟨contDiffOn_const.mul (hu₁.sub hv₁), ?_, ?_⟩
      · intro x hx
        exact (exp_deriv k t).differentiableAt.mul ((hu₂ x hx).sub (hv₂ x hx))
      · intro x hx φ hφ
        simpa [w] using ((hu₃ x hx φ hφ).sub (hv₃ x hx φ hφ)).const_mul
          (Real.exp (k * t))
  have hwi : ∀ x ∈ Ω, w 0 x ≤ 0 :=
    fun x hx => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hi x hx))
  have hwp : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, 0 < w t x →
      deriv (fun s => w s x) t - D * Δ (w t) x ≤ -w t x := by
    intro t ht x hx hp
    obtain ⟨hu₁, hu₂, _⟩ := hu.2 t ht
    obtain ⟨hv₁, hv₂, _⟩ := hv.2 t ht
    exact weighted_bulk ((hu₁ x hx).contDiffAt (hΩ.mem_nhds hx))
      ((hv₁ x hx).contDiffAt (hΩ.mem_nhds hx)) (hu₂ x hx) (hv₂ x hx)
      (abs_le.mp (hc t ht x hx)).2 (hr t ht x hx) hp
  intro t ht x hx
  have hh := maximum_neumann hΩ hbounded hbd hT hD hw hwi hwp t ht x hx
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hh (Real.exp_pos _))

private theorem neumann_spatial_const {T k A : ℝ} :
    ClassicalNeumann Ω T (fun t _ => Real.exp (k * t) * A) := by
  constructor
  · change ContinuousOn (fun a : ℝ × Space n => Real.exp (k * a.1) * A) _
    fun_prop
  · intro t ht
    refine ⟨contDiffOn_const, fun x hx => ((exp_deriv k t).mul_const A).differentiableAt,
      fun x hx φ hφ => ?_⟩
    exact (hasDerivAt_const 0 (Real.exp (k * t) * A)).hasDerivWithinAt

private theorem residual_spatial_const (D : ℝ) (c : ℝ → Space n → ℝ)
    (k A t : ℝ) (x : Space n) :
    residual D c (fun t _ => Real.exp (k * t) * A) t x =
      (k - c t x) * (Real.exp (k * t) * A) := by
  unfold S_mo_341772.residual
  rw [((exp_deriv k t).mul_const A).deriv, laplacian_const]
  simp only [Pi.zero_apply]
  ring

private theorem profile_smooth (x : Space n) (R : ℝ) :
    ContDiff ℝ 2 (fun y : Space n => (R - ‖y - x‖ ^ 2) ^ 2) :=
  (contDiff_const.sub (norm_sq_smooth x)).pow 2

private theorem laplacian_profile (x z : Space n) (R : ℝ) :
    Δ (fun y : Space n => (R - ‖y - z‖ ^ 2) ^ 2) x =
      8 * ‖x - z‖ ^ 2 - 4 * (n : ℝ) * (R - ‖x - z‖ ^ 2) := by
  rw [laplacian_diagonal]
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have H (i : Fin n) :
      fderiv ℝ (fderiv ℝ (fun y : Space n => (R - ‖y - z‖ ^ 2) ^ 2)) x (b i) (b i) =
        8 * ⟪x - z, b i⟫ ^ 2 - 4 * (R - ‖x - z‖ ^ 2) := by
    let v := b i
    have hv : ‖v‖ = 1 := b.orthonormal.norm_eq_one i
    have hq (s : ℝ) :
        HasDerivAt (fun t : ℝ => R - ‖x + t • v - z‖ ^ 2) (-(2 * ⟪x + s • v - z, v⟫)) s :=
      (norm_sq_line x v z s).const_sub R
    have heq (s : ℝ) :
        deriv (fun t : ℝ => (R - ‖x + t • v - z‖ ^ 2) ^ 2) s =
          -4 * ((R - ‖x + s • v - z‖ ^ 2) * ⟪x + s • v - z, v⟫) := by
      rw [show deriv (fun t : ℝ => (R - ‖x + t • v - z‖ ^ 2) ^ 2) s = _ from
        ((hq s).pow 2).deriv]
      ring
    have hi (s : ℝ) : ⟪x + s • v - z, v⟫ = ⟪x - z, v⟫ + s := by
      rw [show x + s • v - z = x - z + s • v by abel,
        inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]
      ring
    have hid : HasDerivAt (fun s : ℝ => ⟪x + s • v - z, v⟫) 1 0 := by
      simpa only [hi, id_eq] using (hasDerivAt_id (0 : ℝ)).const_add ⟪x - z, v⟫
    have hd := ((hq 0).mul hid).const_mul (-4)
    have h2 := line_second (x := x) v (profile_smooth z R).contDiffAt
    rw [show deriv (fun t : ℝ => (R - ‖x + t • v - z‖ ^ 2) ^ 2) = _ from funext heq] at h2
    have hs := h2.deriv.symm.trans hd.deriv
    simp only [zero_smul, add_zero] at hs
    change (fderiv ℝ (fderiv ℝ (fun y : Space n => (R - ‖y - z‖ ^ 2) ^ 2)) x) v v =
      8 * ⟪x - z, v⟫ ^ 2 - 4 * (R - ‖x - z‖ ^ 2)
    rw [hs]
    ring
  change (∑ i, fderiv ℝ (fderiv ℝ (fun y : Space n => (R - ‖y - z‖ ^ 2) ^ 2)) x
    (b i) (b i)) = _
  simp_rw [H]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsum : ∑ i, ⟪x - z, b i⟫ ^ 2 = ‖x - z‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm] using b.sum_sq_norm_inner_right (x - z)
  rw [hsum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem profile_lap_lower (x z : Space n) {R : ℝ} (hR : 0 < R) :
    -(((n : ℝ) + 2) ^ 2 / R * (R - ‖x - z‖ ^ 2) ^ 2) ≤
      Δ (fun y : Space n => (R - ‖y - z‖ ^ 2) ^ 2) x := by
  rw [laplacian_profile, ← sub_nonneg]
  let q := R - ‖x - z‖ ^ 2
  change 0 ≤ 8 * ‖x - z‖ ^ 2 - 4 * (n : ℝ) * q - (-(((n : ℝ) + 2) ^ 2 / R * q ^ 2))
  apply nonneg_of_mul_nonneg_right _ hR
  have hdiv : R * (((n : ℝ) + 2) ^ 2 / R) = ((n : ℝ) + 2) ^ 2 := by field_simp
  have hformula : R * (8 * ‖x - z‖ ^ 2 - 4 * (n : ℝ) * q -
      (-(((n : ℝ) + 2) ^ 2 / R * q ^ 2))) =
      ((n + 2 : ℝ) * q - 2 * R) ^ 2 + 4 * R ^ 2 := by
    rw [show ‖x - z‖ ^ 2 = R - q by dsimp [q]; ring]
    calc
      _ = R * (8 * (R - q) - 4 * (n : ℝ) * q) + (R * (((n : ℝ) + 2) ^ 2 / R)) * q ^ 2 := by ring
      _ = _ := by rw [hdiv]; ring
  rw [hformula]
  positivity

private theorem strict_pos (hΩ : IsOpen Ω)
    {T D C : ℝ} {c : ℝ → Space n → ℝ} (hT : 0 < T) (hD : 0 < D)
    (hc : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, |c t x| ≤ C)
    {ρ : Space n → ℝ} (hρ : ∀ x ∈ Ω, 0 < ρ x)
    {u : ℝ → Space n → ℝ} (hu : IsSolution Ω T D c ρ u)
    (hpos : ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, 0 ≤ u t x) :
    ∀ t ∈ Ico 0 T, ∀ x ∈ Ω, 0 < u t x := by
  intro t ht z hz
  obtain ⟨e, he, heΩ⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hz)
  let r := e / 2
  have hr : 0 < r := by dsimp [r]; positivity
  let B := Metric.closedBall z r
  have hBΩ : B ⊆ Ω := by
    intro y hy
    apply heΩ
    have hh := Metric.mem_closedBall.mp hy
    exact Metric.mem_ball.mpr (hh.trans_lt (by dsimp [r]; linarith))
  have hBcl : B ⊆ closure Ω := hBΩ.trans subset_closure
  have hzB : z ∈ B := Metric.mem_closedBall_self hr.le
  have hBc : IsCompact B := isCompact_closedBall z r
  obtain ⟨b, hb, hm⟩ := hBc.exists_isMinOn ⟨z, hzB⟩
    ((slice_continuous hu.1 ⟨le_rfl, hT⟩).mono hBcl)
  let m := u 0 b
  have hm₀ : 0 < m := by
    change 0 < u 0 b
    rw [hu.2.1 (hBΩ hb)]
    exact hρ b (hBΩ hb)
  let R := r ^ 2
  have hR : 0 < R := by dsimp [R]; positivity
  let q := fun y : Space n => R - ‖y - z‖ ^ 2
  let A := m / R ^ 2
  have hA : 0 < A := by dsimp [A]; positivity
  have hAR : A * R ^ 2 = m := by
    dsimp [A]
    field_simp
  -- The quartic profile vanishes on the sphere and has Δ(q²) ≥ -Kq².
  let K := ((n : ℝ) + 2) ^ 2 / R
  let k := -(C + D * K)
  let f := fun s y => (Real.exp (k * s) * A) * q y ^ 2
  have hfc (s : ℝ) : ContDiff ℝ 2 (f s) :=
    contDiff_const.mul (profile_smooth z R)
  have hft (s : ℝ) (y : Space n) :
      HasDerivAt (fun a => f a y) ((k * Real.exp (k * s) * A) * q y ^ 2) s :=
    ((exp_deriv k s).mul_const A).mul_const (q y ^ 2)
  have hfr (s : ℝ) (hs : s ∈ Ioo 0 T) (y : Space n) (hy : y ∈ Ω) :
      S_mo_341772.residual D c f s y ≤ 0 := by
    have hΔ : Δ (f s) y = (Real.exp (k * s) * A) * Δ (fun x => q x ^ 2) y := by
      change Δ ((Real.exp (k * s) * A) • (fun x => q x ^ 2)) y = _
      rw [laplacian_smul _ (profile_smooth z R).contDiffAt, smul_eq_mul]
    have hlap : -(K * q y ^ 2) ≤ Δ (fun x => q x ^ 2) y := profile_lap_lower y z hR
    have hmul := mul_le_mul_of_nonneg_left hlap hD.le
    have hcoef : k - c s y ≤ -(D * K) := by
      have h := (abs_le.mp (hc s hs y hy)).1
      dsimp [k]
      linarith
    have hmul' := mul_le_mul_of_nonneg_right hcoef (sq_nonneg (q y))
    have hh : (k - c s y) * q y ^ 2 - D * Δ (fun x => q x ^ 2) y ≤ 0 := by
      linarith only [hmul, hmul']
    rw [S_mo_341772.residual, (hft s y).deriv, hΔ]
    calc
      _ = (Real.exp (k * s) * A) * ((k - c s y) * q y ^ 2 -
          D * Δ (fun x => q x ^ 2) y) := by dsimp only [f]; ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Real.exp_pos _).le hA.le) hh
  let ℓ := -(C + 1)
  let w := fun s y => Real.exp (ℓ * s) * (f s y - u s y)
  have hi : ∀ y ∈ B, w 0 y ≤ 0 := by
    intro y hy
    have hyd : ‖y - z‖ ≤ r := by simpa only [B, Metric.mem_closedBall, dist_eq_norm] using hy
    have hq₀ : 0 ≤ q y := by
      dsimp [q, R]
      apply sub_nonneg.mpr
      gcongr
    have hqR : q y ≤ R := sub_le_self _ (sq_nonneg _)
    have hqq : q y ^ 2 ≤ R ^ 2 := by gcongr
    have hf : f 0 y ≤ m := by
      simpa only [f, mul_zero, Real.exp_zero, one_mul, hAR] using
        mul_le_mul_of_nonneg_left hqq hA.le
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hf.trans (hm hy)))
  have hside : ∀ s ∈ Ico 0 T, ∀ y ∈ B, y ∉ Metric.ball z r → w s y ≤ 0 := by
    intro s hs y hy hyn
    have hdy : ‖y - z‖ = r := by
      have hle := Metric.mem_closedBall.mp hy
      have hge := le_of_not_gt (fun h : dist y z < r => hyn (Metric.mem_ball.mpr h))
      simpa only [dist_eq_norm] using le_antisymm hle hge
    have hq : q y = 0 := by simp [q, R, hdy]
    have hspos := hpos s hs y (hBcl hy)
    have hf : f s y = 0 := by simp [f, hq]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hf.symm ▸ hspos))
  by_contra! hn
  have hwpos : 0 < w t z := by
    have hq : q z = R := by simp [q]
    have hf : 0 < f t z := by
      change 0 < (Real.exp (k * t) * A) * q z ^ 2
      rw [hq]
      positivity
    exact mul_pos (Real.exp_pos _) (sub_pos.mpr (hn.trans_lt hf))
  let S := Icc 0 t ×ˢ B
  have hST : S ⊆ Ico 0 T ×ˢ closure Ω := by
    intro p hp
    exact ⟨⟨hp.1.1, hp.1.2.trans_lt ht.2⟩, hBcl hp.2⟩
  have hS : IsCompact S := isCompact_Icc.prod hBc
  have htS : (t, z) ∈ S := ⟨⟨ht.1, le_rfl⟩, hzB⟩
  have hfw : Continuous (Function.uncurry f) := by
    dsimp only [Function.uncurry, f, q]
    fun_prop
  have hew : Continuous (fun a : ℝ × Space n => Real.exp (ℓ * a.1)) := by fun_prop
  have hcw : ContinuousOn (Function.uncurry w) S :=
    hew.continuousOn.mul (hfw.continuousOn.sub (hu.1.1.mono hST))
  obtain ⟨a, ha, hmax⟩ := hS.exists_isMaxOn ⟨(t, z), htS⟩ hcw
  have wap : 0 < w a.1 a.2 := hwpos.trans_le (hmax htS)
  have hat₀ : 0 < a.1 := by
    by_contra! hl
    have hzero := le_antisymm hl ha.1.1
    exact wap.not_ge (hzero ▸ hi a.2 ha.2)
  have hat : a.1 ∈ Ioo 0 T := ⟨hat₀, ha.1.2.trans_lt ht.2⟩
  have hab : a.2 ∈ Metric.ball z r := by
    by_contra! nh
    exact wap.not_ge (hside a.1 ⟨hat.1.le, hat.2⟩ a.2 ha.2 nh)
  have hax : a.2 ∈ Ω := hBΩ ha.2
  obtain ⟨hu₁, hu₂, _⟩ := hu.1.2 a.1 hat
  have huc := (hu₁ a.2 hax).contDiffAt (hΩ.mem_nhds hax)
  have hut := hu₂ a.2 hax
  have hwt : 0 ≤ deriv (fun s => w s a.2) a.1 := by
    have hd : DifferentiableAt ℝ (fun s => w s a.2) a.1 :=
      (exp_deriv ℓ a.1).differentiableAt.mul ((hft a.1 a.2).differentiableAt.sub hut)
    apply deriv_nonneg_at_left_max hd.hasDerivAt.hasDerivWithinAt
    have hprev : ∀ᶠ s in 𝓝[<] a.1, 0 < s :=
      (show ∀ᶠ s in 𝓝 a.1, 0 < s from Ioi_mem_nhds hat₀).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hprev] with s hs hs₀
    exact hmax (show (s, a.2) ∈ S from ⟨⟨hs₀.le, hs.le.trans ha.1.2⟩, ha.2⟩)
  have hws : IsLocalMax (w a.1) a.2 := by
    change ∀ᶠ y in 𝓝 a.2, w a.1 y ≤ w a.1 a.2
    filter_upwards [Metric.isOpen_ball.eventually_mem hab] with y hy
    exact hmax (show (a.1, y) ∈ S from ⟨ha.1, Metric.ball_subset_closedBall hy⟩)
  have hwc : ContDiffAt ℝ 2 (w a.1) a.2 :=
    contDiffAt_const.mul ((hfc a.1).contDiffAt.sub huc)
  have hwΔ := laplacian_nonpos_at_max hwc hws
  have hpde := weighted_bulk ((hfc a.1).contDiffAt) huc (hft a.1 a.2).differentiableAt hut
    (abs_le.mp (hc a.1 hat a.2 hax)).2
    ((hfr a.1 hat a.2 hax).trans_eq (hu.2.2 a.1 hat a.2 hax).symm) wap
  change deriv (fun s => w s a.2) a.1 - D * Δ (w a.1) a.2 ≤ -w a.1 a.2 at hpde
  linarith only [hwt, mul_nonpos_of_nonneg_of_nonpos hD.le hwΔ, hpde, wap]

end OMA

open OMA OMA.S_mo_341772

theorem OMA.solution : type_of% @OMA.S_mo_341772.main := by
  intro n Ω hΩ hbounded hbd T D C c hT hD hC hc
  have compare := comparison hΩ hbounded hbd hT hD hc
  refine ⟨compare, ?_⟩
  intro ρ hρ u hu
  have hn : 0 ≤ sInf (ρ '' Ω) := by
    by_cases he : (ρ '' Ω).Nonempty
    · exact le_csInf he (by rintro _ ⟨x, hx, rfl⟩; exact (hρ x hx).le)
    · rw [Set.not_nonempty_iff_eq_empty.mp he, Real.sInf_empty]
  have hb : BddBelow (ρ '' Ω) := ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact (hρ x hx).le⟩
  have hk : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbounded.closure
  have hsub : ρ '' Ω ⊆ u 0 '' closure Ω := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, subset_closure hx, hu.2.1 hx⟩
  have hba : BddAbove (ρ '' Ω) :=
    (hk.image_of_continuousOn (slice_continuous hu.1 ⟨le_rfl, hT⟩)).bddAbove.mono hsub
  have hn' : 0 ≤ sSup (ρ '' Ω) := by
    by_cases he : Ω.Nonempty
    · obtain ⟨x, hx⟩ := he
      exact (hρ x hx).le.trans (le_csSup hba (mem_image_of_mem ρ hx))
    · rw [Set.not_nonempty_iff_eq_empty.mp he, image_empty, Real.sSup_empty]
  let lo := fun t (_ : Space n) => Real.exp (-C * t) * sInf (ρ '' Ω)
  let hi := fun t (_ : Space n) => Real.exp (C * t) * sSup (ρ '' Ω)
  have hlo : ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, lo t x ≤ u t x := by
    apply compare lo u neumann_spatial_const hu.1
    · intro x hx
      simpa [lo, hu.2.1 hx] using (csInf_le hb (mem_image_of_mem ρ hx))
    · intro t ht x hx
      rw [hu.2.2 t ht x hx, residual_spatial_const]
      have hcoef := (abs_le.mp (hc t ht x hx)).1
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hcoef)
        (mul_nonneg (Real.exp_pos _).le hn)
  have hhi : ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, u t x ≤ hi t x := by
    apply compare u hi hu.1 neumann_spatial_const
    · intro x hx
      simpa [hi, hu.2.1 hx] using (le_csSup hba (mem_image_of_mem ρ hx))
    · intro t ht x hx
      rw [hu.2.2 t ht x hx, residual_spatial_const]
      exact mul_nonneg (sub_nonneg.mpr (abs_le.mp (hc t ht x hx)).2)
        (mul_nonneg (Real.exp_pos _).le hn')
  have hnonneg : ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, 0 ≤ u t x :=
    fun t ht x hx => (mul_nonneg (Real.exp_pos _).le hn).trans (hlo t ht x hx)
  refine ⟨fun t ht x hx => ⟨hlo t ht x hx, hhi t ht x hx⟩,
    strict_pos hΩ hT hD hc hρ hu hnonneg, ?_⟩
  intro v hv t ht x hx
  have hinit : EqOn (u 0) (v 0) Ω := hu.2.1.trans hv.2.1.symm
  have hres (s : ℝ) (hs : s ∈ Ioo 0 T) (y : Space n) (hy : y ∈ Ω) :
      OMA.S_mo_341772.residual D c u s y = OMA.S_mo_341772.residual D c v s y :=
    (hu.2.2 s hs y hy).trans (hv.2.2 s hs y hy).symm
  exact le_antisymm
    (compare u v hu.1 hv.1 (fun y hy => (hinit hy).le)
      (fun s hs y hy => (hres s hs y hy).le) t ht x hx)
    (compare v u hv.1 hu.1 (fun y hy => (hinit hy).ge)
      (fun s hs y hy => (hres s hs y hy).ge) t ht x hx)

