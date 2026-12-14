import OMAStatements.S_mo_316959

/-
Crux (smooth extension of a local primitive).
For every U : Set Torus, every f : Torus → ℝ, and every a : R3 →L[ℝ] ℝ,
if IsOpen U and SmoothlyBounded U and
  ∀ x : R3, torusCover x ∈ U → HasFDerivAt (f ∘ torusCover) a x,
then there exists g : Torus → ℝ such that ContDiff ℝ ∞ (g ∘ torusCover)
and ∀ y : Torus, y ∈ U → g y = f y.
-/

namespace OMA
open Set Filter MeasureTheory
open scoped ContDiff Topology
open S_mo_316959

private def coordinate (i : Fin 3) : R3 := Pi.single i 1

private theorem exists_coordinate_nonzero {a : R3 →L[ℝ] ℝ} (ha : a ≠ 0) :
    ∃ i, a (coordinate i) ≠ 0 := by
  classical
  by_contra! h
  apply ha
  apply ContinuousLinearMap.ext
  intro x
  have hx : (∑ i : Fin 3, x i • coordinate i) = x := by
    ext j
    simp [coordinate, Pi.single_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_ite, Finset.sum_ite_eq', eq_comm]
  conv_lhs => rw [← hx]
  simp [map_sum, h]

private theorem covector_mem_span {a b : R3 →L[ℝ] ℝ} (hb : b ≠ 0)
    (h : ∀ i j, a (coordinate i) * b (coordinate j) =
      a (coordinate j) * b (coordinate i)) :
    a ∈ Submodule.span ℝ {b} := by
  classical
  obtain ⟨j, hj⟩ := exists_coordinate_nonzero hb
  rw [Submodule.mem_span_singleton]
  refine ⟨a (coordinate j) / b (coordinate j), ?_⟩
  have hz : a - (a (coordinate j) / b (coordinate j)) • b = 0 := by
    by_contra hn
    obtain ⟨i, hi⟩ := exists_coordinate_nonzero hn
    apply hi
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [sub_eq_zero]
    field_simp [hj]
    exact h i j
  exact (sub_eq_zero.mp hz).symm

private theorem cover_continuous : Continuous torusCover :=
  continuous_pi fun i =>
    (AddCircle.continuous_mk' (p := (1 : ℝ))).comp (continuous_apply i)

private theorem cover_open : IsOpenMap torusCover :=
  IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
    (.of_forall fun _ => QuotientAddGroup.mk_surjective)

private theorem cover_surj : Function.Surjective torusCover := by
  intro y
  choose x hx using fun i : Fin 3 => QuotientAddGroup.mk_surjective (y i)
  exact ⟨x, funext hx⟩

private theorem coordinate_straightening {ρ : R3 → ℝ} {x : R3}
    (hρ : ContDiffAt ℝ ∞ ρ x) (h₀ : fderiv ℝ ρ x ≠ 0) :
    ∃ (i : Fin 3) (e : OpenPartialHomeomorph R3 R3),
      x ∈ e.source ∧ ∀ y : R3, e y i = ρ y := by
  classical
  let a := fderiv ℝ ρ x
  obtain ⟨i, hi⟩ := exists_coordinate_nonzero h₀
  let P : R3 →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let S : ℝ →L[ℝ] R3 := ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℝ) i
  let L : R3 →L[ℝ] R3 := ContinuousLinearMap.id ℝ R3 + S.comp (a - P)
  have hLi (v : R3) : L v i = a v := by simp [L, S, P]
  have hLj (v : R3) (j : Fin 3) (hj : j ≠ i) : L v j = v j := by
    simp [L, S, Pi.single_apply, hj, Ne.symm hj]
  have hker : L.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    change L v = 0 at hv
    have hv' : v = v i • coordinate i := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [coordinate]
      · rw [← hLj v j hj, hv]
        simp [coordinate, Pi.single_apply, hj, Ne.symm hj]
    have ha : a v = 0 := by rw [← hLi, hv]; rfl
    have hvi : v i = 0 := by
      rw [hv', map_smul] at ha
      exact (mul_eq_zero.mp ha).resolve_right hi
    rw [hv', hvi, zero_smul]
  have hinj : Function.Injective L.toLinearMap := LinearMap.ker_eq_bot.mp hker
  have hsurj : L.range = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hinj)
  let E : R3 ≃L[ℝ] R3 := ContinuousLinearEquiv.ofBijective L hker hsurj
  let F : R3 → R3 := fun y => y + S (ρ y - P y)
  have hF : ContDiffAt ℝ ∞ F x :=
    contDiffAt_id.add (S.contDiff.contDiffAt.comp x (hρ.sub P.contDiff.contDiffAt))
  have hD : HasFDerivAt F (E : R3 →L[ℝ] R3) x := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact (hasFDerivAt_id x).add
      (S.hasFDerivAt.comp x ((hρ.differentiableAt (by simp)).hasFDerivAt.sub P.hasFDerivAt))
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  refine ⟨i, hF.toOpenPartialHomeomorph F hD hn,
    hF.mem_toOpenPartialHomeomorph_source hD hn, ?_⟩
  intro y
  change F y i = ρ y
  simp [F, S, P]

private theorem local_preconnected {U : Set Torus} (hU : IsOpen U)
    (hs : SmoothlyBounded U) {x : R3} (hx : x ∈ closure (torusCover ⁻¹' U)) :
    ∃ W : Set R3, IsOpen W ∧ x ∈ W ∧ IsPreconnected (W ∩ torusCover ⁻¹' U) := by
  have hopen : IsOpen (torusCover ⁻¹' U) := hU.preimage cover_continuous
  by_cases hx' : x ∈ torusCover ⁻¹' U
  · obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hx')
    refine ⟨Metric.ball x r, Metric.isOpen_ball, Metric.mem_ball_self hr, ?_⟩
    rw [inter_eq_left.mpr hsub]
    exact (convex_ball x r).isPreconnected
  have hxF : x ∈ frontier (torusCover ⁻¹' U) := by
    rw [frontier, hopen.interior_eq]
    exact ⟨hx, hx'⟩
  obtain ⟨V, ρ, hV, hxV, hρ, _, hρ', hside⟩ := hs x hxF
  obtain ⟨i, e, hxe, he⟩ :=
    coordinate_straightening ((hρ x hxV).contDiffAt (hV.mem_nhds hxV)) hρ'
  have hn : e '' (e.source ∩ V) ∈ 𝓝 (e x) :=
    (e.isOpen_image_source_inter hV).mem_nhds ⟨x, ⟨hxe, hxV⟩, rfl⟩
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp hn
  let D := Metric.ball (e x) r
  have hDt : D ⊆ e.target := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := hrsub hz
    exact e.map_source hy.1
  have hDV : MapsTo e.symm D V := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := hrsub hz
    simpa [e.left_inv hy.1] using hy.2
  let W := e.symm '' D
  have hW : IsOpen W := e.isOpen_image_symm_of_subset_target Metric.isOpen_ball hDt
  refine ⟨W, hW, ⟨e x, Metric.mem_ball_self hr, e.left_inv hxe⟩, ?_⟩
  let H : Set R3 := {z | z i < 0}
  have hH : Convex ℝ H :=
    convex_halfSpace_lt (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i
      ).toLinearMap.isLinear 0
  have hEq : W ∩ torusCover ⁻¹' U = e.symm '' (D ∩ H) := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hy⟩
      refine ⟨z, ⟨hz, ?_⟩, rfl⟩
      change z i < 0
      rw [← e.right_inv (hDt hz), he]
      exact (hside _ (hDV hz)).mp hy
    · rintro ⟨z, ⟨hz, hzH⟩, rfl⟩
      refine ⟨⟨z, hz, rfl⟩, (hside _ (hDV hz)).mpr ?_⟩
      rw [← he, e.right_inv (hDt hz)]
      exact hzH
  rw [hEq]
  exact ((convex_ball _ _).inter hH).isPreconnected.image e.symm
    (e.continuousOn_symm.mono fun _ hz => hDt hz.1)

private theorem local_affine {U : Set Torus} (hU : IsOpen U)
    (hs : SmoothlyBounded U) {f : Torus → ℝ} {a : R3 →L[ℝ] ℝ}
    (hf : ∀ x : R3, torusCover x ∈ U → HasFDerivAt (f ∘ torusCover) a x) (x : R3) :
    ∃ (V : Set R3) (c : ℝ), IsOpen V ∧ x ∈ V ∧
      EqOn (f ∘ torusCover) (fun z => a z + c) (V ∩ torusCover ⁻¹' U) := by
  by_cases hx : x ∈ closure (torusCover ⁻¹' U)
  · obtain ⟨V, hV, hxV, hconn⟩ := local_preconnected hU hs hx
    have ho := hV.inter (hU.preimage cover_continuous)
    obtain ⟨c, hc⟩ := ho.exists_eq_add_of_fderiv_eq hconn
      (fun z hz => (hf z hz.2).differentiableAt.differentiableWithinAt)
      a.differentiable.differentiableOn (fun z hz => by
        rw [(hf z hz.2).fderiv, a.hasFDerivAt.fderiv])
    exact ⟨V, c, hV, hxV, hc⟩
  · exact ⟨_, 0, isClosed_closure.isOpen_compl, hx,
      fun z hz => (hz.1 (subset_closure hz.2)).elim⟩

private theorem cover_injOn_ball {c : R3} {r : ℝ} (hr : 2 * r ≤ 1) :
    InjOn torusCover (Metric.ball c r) := by
  intro x hx y hy he
  ext i
  have hdist : dist x y < 1 := by
    have h₁ := Metric.mem_ball.mp hx
    have h₂ := Metric.mem_ball.mp hy
    have h₃ := dist_triangle_right x y c
    linarith
  have hi : |x i - y i| < 1 :=
    (dist_le_pi_dist x y i).trans_lt hdist
  have hzero : ((x i - y i : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub]
    exact sub_eq_zero.mpr (congrFun he i)
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hzero
  have hcast : (n : ℝ) = x i - y i := by
    simpa [zsmul_eq_mul] using hn
  rw [← hcast, abs_lt] at hi
  have hleft : (-1 : ℤ) < n := by exact_mod_cast hi.1
  have hright : n < (1 : ℤ) := by exact_mod_cast hi.2
  have hn₀ : n = 0 := by omega
  simp [hn₀] at hcast
  exact (sub_eq_zero.mp hcast.symm)

private theorem cover_translate (x y z : R3) (h : torusCover y = torusCover x) :
    torusCover (z - x + y) = torusCover z := by
  ext i
  change ((z i - x i + y i : ℝ) : UnitAddCircle) = (z i : UnitAddCircle)
  rw [AddCircle.coe_add, AddCircle.coe_sub, show (y i : UnitAddCircle) = (x i : UnitAddCircle)
    from congrFun h i, sub_add_cancel]

private theorem descend_local {c : R3} {r R : ℝ} (hr : r < R) (hR : 2 * R ≤ 1)
    {p : R3 → ℝ} (hp : ContDiff ℝ ∞ p)
    (hs : Function.support p ⊆ Metric.closedBall c r) :
    ∃ P : Torus → ℝ, ContDiff ℝ ∞ (P ∘ torusCover) ∧
      EqOn (P ∘ torusCover) p (Metric.ball c R) ∧
      EqOn P (fun _ => 0) (torusCover '' Metric.closedBall c r)ᶜ := by
  classical
  let D := Metric.ball c R
  let K := torusCover '' Metric.closedBall c r
  let P : Torus → ℝ := fun t =>
    if ht : t ∈ torusCover '' D then p (Classical.choose ht) else 0
  have he : EqOn (P ∘ torusCover) p D := by
    intro x hx
    have hm : torusCover x ∈ torusCover '' D := mem_image_of_mem _ hx
    change dite _ _ _ = _
    rw [dif_pos hm]
    exact congrArg p (cover_injOn_ball hR (Classical.choose_spec hm).1 hx
      (Classical.choose_spec hm).2)
  have h₀ : EqOn P (fun _ => 0) Kᶜ := by
    intro t ht
    by_cases hm : t ∈ torusCover '' D
    · rw [show P t = p (Classical.choose hm) by exact dif_pos hm]
      apply Function.notMem_support.mp
      intro hin
      exact ht ⟨Classical.choose hm, hs hin, (Classical.choose_spec hm).2⟩
    · exact dif_neg hm
  refine ⟨P, contDiff_iff_contDiffAt.mpr fun x => ?_, he, h₀⟩
  by_cases hx : torusCover x ∈ torusCover '' D
  · obtain ⟨y, hy, hxy⟩ := hx
    let T : R3 → R3 := fun z => z - x + y
    have hT : ContDiff ℝ ∞ T := (contDiff_id.sub contDiff_const).add contDiff_const
    have hTy : T x = y := by simp [T]
    apply ((hp.comp hT).contDiffAt (x := x)).congr_of_eventuallyEq
    filter_upwards [(Metric.isOpen_ball.preimage hT.continuous).mem_nhds
      (show T x ∈ D by simpa [hTy] using hy)] with z hz
    exact (congrArg P (cover_translate x y z hxy).symm).trans (he hz)
  · have hclosed : IsClosed K :=
      ((isCompact_closedBall c r).image cover_continuous).isClosed
    have hxK : x ∈ torusCover ⁻¹' Kᶜ := fun ⟨y, hy, hey⟩ =>
      hx ⟨y, Metric.closedBall_subset_ball hr hy, hey⟩
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(hclosed.isOpen_compl.preimage cover_continuous).mem_nhds hxK] with z hz
    exact h₀ hz

private theorem primitive_patch {U : Set Torus} (hU : IsOpen U)
    (hs : SmoothlyBounded U) {f : Torus → ℝ} {a : R3 →L[ℝ] ℝ}
    (hf : ∀ x : R3, torusCover x ∈ U → HasFDerivAt (f ∘ torusCover) a x) (y : Torus) :
    ∃ P Q : Torus → ℝ, ContDiff ℝ ∞ (P ∘ torusCover) ∧
      ContDiff ℝ ∞ (Q ∘ torusCover) ∧ (∀ t, 0 ≤ Q t) ∧ Q y = 1 ∧
      ∀ t ∈ U, P t = Q t * f t := by
  obtain ⟨x, rfl⟩ := cover_surj y
  obtain ⟨V, c, hV, hxV, hc⟩ := local_affine hU hs hf x
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hxV)
  let R := min ε (1 / 2)
  have hR : 0 < R := lt_min hε (by norm_num)
  have hR₁ : 2 * R ≤ 1 := by
    have hh : R ≤ 1 / 2 := min_le_right _ _
    linarith
  have hRV : Metric.ball x R ⊆ V :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball
  let β : ContDiffBump x := ⟨R / 4, R / 2, by positivity, by linarith⟩
  let p : R3 → ℝ := fun z => β z * (a z + c)
  have hp : ContDiff ℝ ∞ p := β.contDiff.mul (a.contDiff.add contDiff_const)
  have hβ : Function.support (β : R3 → ℝ) ⊆ Metric.closedBall x (R / 2) := by
    rw [β.support_eq]
    exact Metric.ball_subset_closedBall
  have hps : Function.support p ⊆ Metric.closedBall x (R / 2) := by
    intro z hz
    apply hβ
    exact fun h => hz (by simp [p, h])
  obtain ⟨P, hP, hPe, hP₀⟩ := descend_local (by linarith : R / 2 < R) hR₁ hp hps
  obtain ⟨Q, hQ, hQe, hQ₀⟩ :=
    descend_local (by linarith : R / 2 < R) hR₁ β.contDiff hβ
  have hcenter : x ∈ Metric.ball x R := Metric.mem_ball_self hR
  refine ⟨P, Q, hP, hQ, ?_, ?_, ?_⟩
  · intro t
    by_cases ht : t ∈ torusCover '' Metric.ball x R
    · obtain ⟨z, hz, rfl⟩ := ht
      exact (hQe hz).ge.trans' β.nonneg
    · rw [hQ₀ (show t ∈ (torusCover '' Metric.closedBall x (R / 2))ᶜ from
        fun ⟨z, hz, he⟩ => ht ⟨z, Metric.closedBall_subset_ball (by linarith) hz, he⟩)]
  · exact (hQe hcenter).trans (β.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity)))
  · intro t ht
    by_cases hm : t ∈ torusCover '' Metric.ball x R
    · obtain ⟨z, hz, rfl⟩ := hm
      change (P ∘ torusCover) z = (Q ∘ torusCover) z * f (torusCover z)
      rw [hPe hz, hQe hz]
      exact congrArg (β z * ·) (hc ⟨hRV hz, ht⟩).symm
    · have ht' : t ∈ (torusCover '' Metric.closedBall x (R / 2))ᶜ :=
        fun ⟨z, hz, he⟩ => hm ⟨z, Metric.closedBall_subset_ball (by linarith) hz, he⟩
      rw [hP₀ ht', hQ₀ ht']
      simp

private theorem extend_primitive {U : Set Torus} (hU : IsOpen U)
    (hs : SmoothlyBounded U) {f : Torus → ℝ} {a : R3 →L[ℝ] ℝ}
    (hf : ∀ x : R3, torusCover x ∈ U → HasFDerivAt (f ∘ torusCover) a x) :
    ∃ g : Torus → ℝ, ContDiff ℝ ∞ (g ∘ torusCover) ∧ EqOn g f U := by
  classical
  choose P Q hP hQ hQn hQy hPQ using fun y => primitive_patch hU hs hf y
  let V : Torus → Set Torus := fun y => {t | 0 < Q y t}
  have hV (y : Torus) : IsOpen (V y) := by
    rw [← image_preimage_eq (f := torusCover) (V y) cover_surj]
    exact cover_open _ (isOpen_lt continuous_const (hQ y).continuous)
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover V hV
    (fun y _ => mem_iUnion.mpr ⟨y, by simp [V, hQy y]⟩)
  have hp (t : Torus) : 0 < ∑ i ∈ I, Q i t := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hI (mem_univ t))
    obtain ⟨hiI, hit⟩ := mem_iUnion.mp hi
    exact Finset.sum_pos' (fun j _ => hQn j t) ⟨i, hiI, hit⟩
  refine ⟨fun t => (∑ i ∈ I, P i t) / (∑ i ∈ I, Q i t), ?_, ?_⟩
  · exact (ContDiff.sum (s := I) (fun i _ => hP i)).div
      (ContDiff.sum (s := I) (fun i _ => hQ i)) (fun x => (hp (torusCover x)).ne')
  · intro t ht
    change (∑ i ∈ I, P i t) / (∑ i ∈ I, Q i t) = f t
    apply (div_eq_iff (hp t).ne').mpr
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (hPQ i t ht).trans (mul_comm _ _)

private theorem cover_add_coordinate (x : R3) (i : Fin 3) :
    torusCover (x + coordinate i) = torusCover x := by
  ext j
  change ((x j + coordinate i j : ℝ) : UnitAddCircle) = (x j : UnitAddCircle)
  by_cases hj : j = i
  · subst j
    simpa [coordinate] using AddCircle.coe_add_period (p := (1 : ℝ)) (x i)
  · simp [coordinate, Pi.single_apply, hj, Ne.symm hj]

private theorem integral_direction_eq_zero {P : R3 → ℝ} (hP : ContDiff ℝ 1 P)
    (i : Fin 3) (y : R3) (hper : ∀ x, P (x + coordinate i) = P x) :
    (∫ t in (0 : ℝ)..1, fderiv ℝ P (t • coordinate i + y) (coordinate i)) = 0 := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => P (s • coordinate i + y))
      (fderiv ℝ P (t • coordinate i + y) (coordinate i)) t := by
    have h₁ : HasDerivAt (fun s : ℝ => s • coordinate i + y) (coordinate i) t := by
      simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (coordinate i)).add_const y)
    exact ((hP.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t h₁
  have hc : Continuous (fun t : ℝ => fderiv ℝ P (t • coordinate i + y) (coordinate i)) :=
    (hP.continuous_fderiv_apply one_ne_zero).comp
      (continuous_id.smul continuous_const |>.add continuous_const |>.prodMk continuous_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable _ _)]
  simpa only [one_smul, zero_smul, zero_add, add_comm (coordinate i) y, hper, sub_self]

private theorem interval_square_swap {F : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) :
    (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, F s t) =
      ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, F s t := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact (hF.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private theorem periodic_curl_constant {P Q : R3 → ℝ} (hP : ContDiff ℝ 1 P)
    (hQ : ContDiff ℝ 1 Q) (i j : Fin 3)
    (hp : ∀ x, P (x + coordinate i) = P x)
    (hq : ∀ x, Q (x + coordinate j) = Q x)
    {c : ℝ} (hc : ∀ x, fderiv ℝ P x (coordinate i) =
      fderiv ℝ Q x (coordinate j) - c) : c = 0 := by
  let X (s t : ℝ) := t • coordinate i + s • coordinate j
  let D (s t : ℝ) := fderiv ℝ Q (X s t) (coordinate j)
  have hcont : Continuous (Function.uncurry D) := by
    have hX : Continuous (Function.uncurry X) :=
      (continuous_snd.smul continuous_const).add (continuous_fst.smul continuous_const)
    exact (hQ.continuous_fderiv_apply one_ne_zero).comp
      (hX.prodMk continuous_const)
  have hinner (s : ℝ) : (∫ t in (0 : ℝ)..1, D s t) = c := by
    have h₀ := integral_direction_eq_zero hP i (s • coordinate j) hp
    change (∫ t in (0 : ℝ)..1, fderiv ℝ P (X s t) (coordinate i)) = 0 at h₀
    simp_rw [hc] at h₀
    change (∫ t in (0 : ℝ)..1, D s t - c) = 0 at h₀
    have hDt : Continuous (D s) := hcont.comp (continuous_const.prodMk continuous_id)
    rw [intervalIntegral.integral_sub (hDt.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)] at h₀
    simpa using sub_eq_zero.mp h₀
  have hother (t : ℝ) : (∫ s in (0 : ℝ)..1, D s t) = 0 := by
    simpa only [D, X, add_comm (t • coordinate i)] using
      integral_direction_eq_zero hQ j (t • coordinate i) hq
  have he := interval_square_swap hcont
  simp only [hinner, hother, intervalIntegral.integral_const, sub_zero, one_smul] at he
  exact he

private theorem mixed_minors {a b : R3 →L[ℝ] ℝ} {f g : Torus → ℝ}
    (hf : ContDiff ℝ ∞ (f ∘ torusCover)) (hg : ContDiff ℝ ∞ (g ∘ torusCover))
    (hz : ∀ x : R3, fderiv ℝ (f ∘ torusCover) x = a ∨
      fderiv ℝ (g ∘ torusCover) x = b) :
    ∀ i j, a (coordinate i) * b (coordinate j) =
      a (coordinate j) * b (coordinate i) := by
  let F := f ∘ torusCover
  let G := g ∘ torusCover
  let Gd (k : Fin 3) (x : R3) := fderiv ℝ G x (coordinate k)
  let P (k : Fin 3) (x : R3) :=
    a (coordinate k) * G x - b (coordinate k) * F x + F x * Gd k x
  have hF : ContDiff ℝ 1 F := hf.of_le (by simp)
  have hG : ContDiff ℝ 1 G := hg.of_le (by simp)
  have htwo : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.mpr le_top
  have hG' : ContDiff ℝ 1 (fderiv ℝ G) := hg.fderiv_right
    (show (1 : ℕ∞ω) + 1 ≤ ∞ from htwo)
  have hGd (k : Fin 3) : ContDiff ℝ 1 (Gd k) := hG'.clm_apply contDiff_const
  have hP (k : Fin 3) : ContDiff ℝ 1 (P k) :=
    ((contDiff_const.mul hG).sub (contDiff_const.mul hF)).add (hF.mul (hGd k))
  have hFp (x : R3) (k : Fin 3) : F (x + coordinate k) = F x :=
    congrArg f (cover_add_coordinate x k)
  have hGp (x : R3) (k : Fin 3) : G (x + coordinate k) = G x :=
    congrArg g (cover_add_coordinate x k)
  have hGdp (x : R3) (k l : Fin 3) : Gd k (x + coordinate l) = Gd k x := by
    change fderiv ℝ G (x + coordinate l) (coordinate k) = fderiv ℝ G x (coordinate k)
    rw [← fderiv_comp_add_right]
    have he : (fun y => G (y + coordinate l)) = G := funext fun y => hGp y l
    rw [he]
  have hPp (x : R3) (k l : Fin 3) : P k (x + coordinate l) = P k x := by
    simp only [P, hFp x l, hGp x l, hGdp x k l]
  have hGdd (k : Fin 3) (x : R3) :
      fderiv ℝ (Gd k) x = (fderiv ℝ (fderiv ℝ G) x).flip (coordinate k) := by
    change fderiv ℝ (fun y => fderiv ℝ G y ((fun _ : R3 => coordinate k) y)) x = _
    rw [fderiv_clm_apply (hG'.differentiable one_ne_zero x) (differentiableAt_const (coordinate k))]
    simp
  have hDP (k : Fin 3) (x : R3) : fderiv ℝ (P k) x =
      a (coordinate k) • fderiv ℝ G x - b (coordinate k) • fderiv ℝ F x +
        (F x • fderiv ℝ (Gd k) x + Gd k x • fderiv ℝ F x) := by
    have hdF := hF.differentiable one_ne_zero x
    have hdG := hG.differentiable one_ne_zero x
    exact (((hdG.hasFDerivAt.const_mul (a (coordinate k))).sub
      (hdF.hasFDerivAt.const_mul (b (coordinate k)))).add
      (hdF.hasFDerivAt.mul ((hGd k).differentiable one_ne_zero x).hasFDerivAt)).fderiv
  intro i j
  apply sub_eq_zero.mp
  apply periodic_curl_constant (hP j) (hP i) i j (fun x => hPp x j i) (fun x => hPp x i j)
  intro x
  have hsym : fderiv ℝ (fderiv ℝ G) x (coordinate i) (coordinate j) =
      fderiv ℝ (fderiv ℝ G) x (coordinate j) (coordinate i) :=
    (hg.contDiffAt (x := x)).isSymmSndFDerivAt
      (by simpa only [minSmoothness_of_isRCLikeNormedField] using htwo) _ _
  have hzero : (a (coordinate i) - fderiv ℝ F x (coordinate i)) *
      (b (coordinate j) - fderiv ℝ G x (coordinate j)) -
      (a (coordinate j) - fderiv ℝ F x (coordinate j)) *
      (b (coordinate i) - fderiv ℝ G x (coordinate i)) = 0 := by
    have hhx : fderiv ℝ F x = a ∨ fderiv ℝ G x = b := hz x
    rcases hhx with hh | hh <;> simp [hh]
  rw [hDP j x, hDP i x, hGdd, hGdd]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul,
    Gd, hsym]
  linear_combination hzero

end OMA

open OMA Set Filter
open scoped ContDiff Topology
open OMA.S_mo_316959

theorem OMA.solution : type_of% @OMA.S_mo_316959.main := by
  classical
  intro U V hU _ hs hV _ ht A B
  by_cases ha : A = ⊥
  · exact Or.inl ha
  by_cases hb : B = ⊥
  · exact Or.inr (Or.inl hb)
  have hm : ∀ a ∈ A, ∀ b ∈ B, ∀ i j,
      a (coordinate i) * b (coordinate j) = a (coordinate j) * b (coordinate i) := by
    rintro a ⟨f, hf⟩ b ⟨g, hg⟩
    obtain ⟨F, hF, hFe⟩ := extend_primitive hU hs hf
    obtain ⟨G, hG, hGe⟩ := extend_primitive hV ht hg
    have hreplace {W : Set Torus} (hW : IsOpen W) {p q : Torus → ℝ}
        (he : EqOn q p W) {c : R3 →L[ℝ] ℝ}
        (hp : ∀ x : R3, torusCover x ∈ W → HasFDerivAt (p ∘ torusCover) c x)
        {x : R3} (hx : torusCover x ∈ W) :
        fderiv ℝ (q ∘ torusCover) x = c := by
      apply HasFDerivAt.fderiv
      apply (hp x hx).congr_of_eventuallyEq
      filter_upwards [(hW.preimage cover_continuous).mem_nhds hx] with y hy
      exact he hy
    apply mixed_minors hF hG
    intro x
    by_cases hx : torusCover x ∈ closure U
    · left
      have hc : IsClosed {z : R3 | fderiv ℝ (F ∘ torusCover) z = a} :=
        isClosed_eq (hF.continuous_fderiv (by simp)) continuous_const
      have hs' : closure (torusCover ⁻¹' U) ⊆ {z : R3 | fderiv ℝ (F ∘ torusCover) z = a} :=
        closure_minimal (fun _ hy => hreplace hU hFe hf hy) hc
      apply hs'
      rwa [← cover_open.preimage_closure_eq_closure_preimage cover_continuous]
    · exact Or.inr (hreplace hV hGe hg hx)
  obtain ⟨a, haA, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ha
  obtain ⟨b, hbB, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  have hAB : A ≤ B := fun v hv =>
    (Submodule.span_singleton_le_iff_mem b B).2 hbB (covector_mem_span hb0 (hm v hv b hbB))
  have hBA : B ≤ A := fun v hv =>
    (Submodule.span_singleton_le_iff_mem a A).2 haA
      (covector_mem_span ha0 (fun i j => by
        simpa [mul_comm] using (hm a haA v hv j i)))
  have hB : B = Submodule.span ℝ {a} :=
    le_antisymm (fun v hv => covector_mem_span ha0 (fun i j => by
      simpa [mul_comm] using (hm a haA v hv j i)))
      ((Submodule.span_singleton_le_iff_mem a B).2 (hAB haA))
  exact Or.inr (Or.inr ⟨le_antisymm hAB hBA, by
    rw [le_antisymm hAB hBA, hB]
    exact finrank_span_singleton ha0⟩)

