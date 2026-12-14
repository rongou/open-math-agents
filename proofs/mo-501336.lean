import OMAStatements.S_mo_501336

open Set Filter MeasureTheory
open scoped Topology
namespace OMA.Mo501336
abbrev W (F : Type) := ℂ × F
section Calculus
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

lemma line_fderiv {g : E → F} {x v : E} (h : DifferentiableAt ℂ g x) :
    deriv (fun z : ℂ => g (x + z • v)) 0 = fderiv ℂ g x v := by
  have H : HasFDerivAt g (fderiv ℂ g x) (x + (0 : ℂ) • v) := by simpa using h.hasFDerivAt
  have L : HasDerivAt (fun z : ℂ => x + z • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x
  exact (H.comp_hasDerivAt (0 : ℂ) L).deriv

noncomputable def lines (f : E → F) (hc : Continuous f) (v : E) (x : E) : C(ℂ, F) :=
  ⟨fun z => f (x + z • v), by fun_prop⟩

variable [CompleteSpace F] [FiniteDimensional ℂ E]

lemma diff_fderiv_cont {g : E → F} (hg : Differentiable ℂ g) : Continuous (fderiv ℂ g) := by
  rw [continuous_clm_apply]
  intro v
  have hl (x : E) : Differentiable ℂ (fun z : ℂ => g (x + z • v)) := by fun_prop
  have hgc := hg.continuous
  have hc : Continuous (lines g hgc v) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun a : E × ℂ => g (a.1 + a.2 • v))
    fun_prop
  rw [continuous_iff_continuousAt]
  intro x
  have hu := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp (hc.continuousAt (x := x))
  have h := (hu.tendstoLocallyUniformlyOn (s := univ)).deriv
    (Eventually.of_forall (fun b => (hl b).differentiableOn)) isOpen_univ
  change Tendsto (fun y => fderiv ℂ g y v) (𝓝 x) (𝓝 (fderiv ℂ g x v))
  simpa only [lines, ContinuousMap.coe_mk, Function.comp_def, line_fderiv (hg _)] using
    h.tendsto_at (mem_univ (0 : ℂ))

lemma cd_one {g : E → F} (hg : Differentiable ℂ g) : ContDiff ℂ 1 g := by
  change ContDiff ℂ (0 + 1) g
  rw [contDiff_succ_iff_fderiv]
  exact ⟨hg, by simp, contDiff_zero.mpr (diff_fderiv_cont hg)⟩

lemma compact_integral {H : E → ℝ → F} {H' : E → ℝ → E →L[ℂ] F}
    {u : Set E} (hu : IsOpen u) {a b : ℝ} {x : E} (hx : x ∈ u)
    (hc : ContinuousOn (Function.uncurry H) (u ×ˢ Icc a b))
    (hc' : ContinuousOn (Function.uncurry H') (u ×ˢ Icc a b))
    (hd : ∀ y ∈ u, ∀ t ∈ Icc a b, HasFDerivAt (fun w => H w t) (H' y t) y) :
    DifferentiableAt ℂ (fun y => ∫ t in Icc a b, H y t) x := by
  let : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
  let : NormedSpace ℝ (E →L[ℂ] F) := NormedSpace.restrictScalars ℝ ℂ (E →L[ℂ] F)
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hu x hx
  let s := Metric.closedBall x (δ / 2)
  let k := Icc a b
  let μ := (volume : Measure ℝ).restrict k
  have hs : s ∈ 𝓝 x := Metric.closedBall_mem_nhds _ (by linarith)
  have hsu : s ⊆ u := (Metric.closedBall_subset_ball (by linarith : δ / 2 < δ)).trans hsub
  have hbnd := (isCompact_closedBall x (δ / 2)).prod (isCompact_Icc (a := a) (b := b))
  obtain ⟨B, hB⟩ := hbnd.exists_bound_of_continuousOn (hc'.mono (prod_mono hsu Subset.rfl))
  have hl (y : E) : Continuous (fun t : ℝ => (y,t)) := by fun_prop
  have hct (y : E) (hy : y ∈ u) : ContinuousOn (H y) k :=
    hc.comp' (hl y).continuousOn (fun _ ht => ⟨hy, ht⟩)
  have hct' : ContinuousOn (H' x) k :=
    hc'.comp' (hl x).continuousOn (fun _ ht => ⟨hx, ht⟩)
  have hae : ∀ᵐ t ∂μ, t ∈ k := ae_restrict_mem measurableSet_Icc
  apply (hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (s := s)
    (F' := H') (bound := fun _ => B) hs ?_ ?_ ?_ ?_ (integrable_const _) ?_).differentiableAt
  · filter_upwards [hu.mem_nhds hx] with y hy
    exact (hct y hy).aestronglyMeasurable measurableSet_Icc
  · exact (hct x hx).integrableOn_Icc
  · exact hct'.aestronglyMeasurable measurableSet_Icc
  · filter_upwards [hae] with t ht y hy
    exact hB (y,t) ⟨hy, ht⟩
  · filter_upwards [hae] with t ht y hy
    exact hd y (hsu hy) t ht

noncomputable def avg (k : ℕ) (r : ℝ) (f : E → F) (v x : E) : F :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • circleIntegral (fun z : ℂ => (z ^ k)⁻¹ • f (x + z • v)) 0 r

lemma avg_diff {f : E → F} {U T : Set E} (ho : IsOpen T) {k : ℕ} {r : ℝ} (hr : 0 < r) {v : E}
    (hc : ContinuousOn f U) (hd : ContinuousOn (fderiv ℂ f) U)
    (hf : ∀ x ∈ U, DifferentiableAt ℂ f x)
    (ht : ∀ x ∈ T, ∀ z ∈ Metric.sphere (0 : ℂ) r, x + z • v ∈ U) :
    DifferentiableOn ℂ (avg k r f v) T := by
  let C := circleMap 0 r
  let w (t : ℝ) := deriv C t * (C t ^ k)⁻¹
  have hC : Continuous C := by dsimp [C]; fun_prop
  have hw : Continuous w := by
    dsimp [w, C]
    simp_rw [deriv_circleMap]
    apply (hC.mul continuous_const).mul ((hC.pow k).inv₀ ?_)
    intro t
    apply pow_ne_zero
    rw [← norm_ne_zero_iff, norm_circleMap_zero, abs_of_pos hr]
    exact hr.ne'
  let : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
  have heq : avg k r f v = fun x => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      ∫ t in Icc (0 : ℝ) (2 * Real.pi), w t • f (x + C t • v) := by
    funext x
    rw [avg, circleIntegral_def_Icc]
    simp only [w, C, mul_smul]
  rw [heq]
  intro x hx
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.const_smul
  have hm : MapsTo (fun p : E × ℝ => p.1 + C p.2 • v) (T ×ˢ Icc 0 (2 * Real.pi)) U :=
    fun p hp => ht p.1 hp.1 _ (circleMap_mem_sphere _ hr.le _)
  have hct : Continuous (fun p : E × ℝ => p.1 + C p.2 • v) := by fun_prop
  apply compact_integral ho hx (H' := fun y t => w t • fderiv ℂ f (y + C t • v))
  · exact (hw.comp continuous_snd).continuousOn.smul (hc.comp hct.continuousOn hm)
  · exact (hw.comp continuous_snd).continuousOn.smul (hd.comp hct.continuousOn hm)
  · intro y hy t _
    have h := hf (y + C t • v) (ht y hy _ (circleMap_mem_sphere _ hr.le _))
    simpa [Function.comp_def] using ((h.hasFDerivAt.comp y
      ((hasFDerivAt_id y).add_const (C t • v))).fun_const_smul (w t))

lemma diff_eval_fderiv {g : E → F} (hg : Differentiable ℂ g) (v : E) :
    Differentiable ℂ (fun x => fderiv ℂ g x v) := by
  have he (x : E) : fderiv ℂ g x v = avg 2 1 g v x := by
    have hl : Differentiable ℂ (fun z : ℂ => g (x + z • v)) := by fun_prop
    have h := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
      isOpen_univ (subset_univ (Metric.closedBall (0 : ℂ) 1)) hl.differentiableOn
      (Metric.mem_ball_self zero_lt_one : (0 : ℂ) ∈ Metric.ball 0 1)
    simpa only [sub_zero, avg, line_fderiv (v := v) (hg x)] using h.symm
  simp_rw [he, ← differentiableOn_univ]
  exact avg_diff isOpen_univ zero_lt_one hg.continuous.continuousOn
    (diff_fderiv_cont hg).continuousOn (fun x _ => hg x) (fun _ _ _ _ => mem_univ _)

lemma avg_eq {f : E → F} {r : ℝ} (hr : 0 < r) {v x : E}
    (hf : Differentiable ℂ (fun z : ℂ => f (x + z • v))) : avg 1 r f v x = f x := by
  have h := (hf.differentiableOn (s := closure (Metric.ball (0 : ℂ) r))).diffContOnCl
  simpa [avg] using h.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (Metric.mem_ball_self hr)

lemma fderiv_contAt {f : E → F} {x : E} (h : ContDiffAt ℂ 1 f x) : ContinuousAt (fderiv ℂ f) x := by
  have H : ContDiffAt ℂ ((0 : ℕ) + 1) f x := by simpa using h
  obtain ⟨d,⟨s,hs,hd⟩,hc⟩ := contDiffAt_succ_iff_hasFDerivAt.mp H
  apply hc.continuousAt.congr
  filter_upwards [hs] with y hy
  exact (hd y hy).fderiv.symm
end Calculus

section Geometry
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]

noncomputable def jac (g : E → E) (x : E) : ℂ := (fderiv ℂ g x).det

lemma jac_reg {g : E → E} {x : E} : jac g x ≠ 0 ↔ Function.Injective (fderiv ℂ g x) := by
  rw [jac, ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot]
  rfl

lemma jac_surj {g : E → E} {x : E} (h : jac g x ≠ 0) : Function.Surjective (fderiv ℂ g x) :=
  LinearMap.injective_iff_surjective.mp (jac_reg.mp h)

lemma null_image [MeasurableSpace E] [BorelSpace E] {g : E → E} {s : Set E}
    (hg : ∀ x ∈ s, DifferentiableAt ℂ g x) (hs : ∀ x ∈ s, jac g x = 0) :
    Measure.addHaar (g '' s) = 0 := by
  let : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (Measure.addHaar : Measure E)
    (fun x hx => ((hg x hx).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt)
  intro x hx
  apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
  intro he
  have hi := LinearMap.ker_eq_bot.mp he
  exact (jac_reg.mpr hi) (hs x hx)

lemma jac_diff {g : E → E} (hg : Differentiable ℂ g) : Differentiable ℂ (jac g) := by
  classical
  let b := Module.finBasis ℂ E
  have he : jac g = fun y => (LinearMap.toMatrix b b (fderiv ℂ g y).toLinearMap).det := by
    funext y
    exact (LinearMap.det_toMatrix b _).symm
  rw [he]
  simp_rw [Matrix.det_apply]
  apply Differentiable.fun_sum
  intro σ _
  apply Differentiable.const_smul
  have hd (i : Fin (Module.finrank ℂ E)) :
      Differentiable ℂ (fun y => (LinearMap.toMatrix b b (fderiv ℂ g y).toLinearMap) (σ i) i) := by
    simp only [LinearMap.toMatrix_apply]
    exact (b.coord (σ i)).toContinuousLinearMap.differentiable.comp (diff_eval_fderiv hg (b i))
  have hprod (s : Finset (Fin (Module.finrank ℂ E))) :
      Differentiable ℂ (fun y => ∏ i ∈ s, (LinearMap.toMatrix b b (fderiv ℂ g y).toLinearMap) (σ i) i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi hs => simpa only [Finset.prod_insert hi] using (hd i).fun_mul hs
  exact hprod _

lemma pack (P : E →L[ℂ] G) (hs : Function.Surjective P)
    (hdim : Module.finrank ℂ E = Module.finrank ℂ G + Module.finrank ℂ F) :
    ∃ R : E →L[ℂ] F, Function.Bijective (P.prod R) := by
  have hk : Module.finrank ℂ P.toLinearMap.ker = Module.finrank ℂ F := by
    have h := P.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, hdim] at h
    omega
  let l := LinearEquiv.ofFinrankEq P.toLinearMap.ker F hk
  obtain ⟨r, hr⟩ := l.toLinearMap.exists_extend
  let R := r.toContinuousLinearMap
  refine ⟨R, ?_, ?_⟩
  · change Function.Injective (P.prod R).toLinearMap
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have h : (P v, r v) = (0, 0) := hv
    have hv' : v ∈ P.toLinearMap.ker := congrArg Prod.fst h
    have hl : l ⟨v, hv'⟩ = 0 := (LinearMap.congr_fun hr ⟨v, hv'⟩).symm.trans (congrArg Prod.snd h)
    exact congrArg Subtype.val (l.map_eq_zero_iff.mp hl)
  · intro ⟨a,b⟩
    obtain ⟨v, hv⟩ := hs a
    let u := l.symm (b - r v)
    refine ⟨v + (u : E), Prod.ext ?_ ?_⟩
    · change P (v + (u : E)) = a
      rw [map_add, hv, show P (u : E) = 0 from u.2, add_zero]
    · change r (v + (u : E)) = b
      rw [map_add, show r (u : E) = b - r v from
        (LinearMap.congr_fun hr u).trans (l.apply_symm_apply _)]
      abel

lemma inv {g : E → F} {x : E} (hg : ContDiffAt ℂ 1 g x) (hi : Function.Bijective (fderiv ℂ g x)) :
    ∃ e : OpenPartialHomeomorph E F, x ∈ e.source ∧ (e : E → F) = g ∧ ContDiffAt ℂ 1 e.symm (g x) := by
  let L := (LinearEquiv.ofBijective (fderiv ℂ g x).toLinearMap hi).toContinuousLinearEquiv
  have hd : HasFDerivAt g (L : E →L[ℂ] F) x := (hg.differentiableAt one_ne_zero).hasFDerivAt
  exact ⟨hg.toOpenPartialHomeomorph g hd one_ne_zero, hg.mem_toOpenPartialHomeomorph_source hd one_ne_zero,
    rfl, hg.to_localInverse hd one_ne_zero⟩

lemma loc_inj {g : E → E} {x : E} (hg : ContDiffAt ℂ 1 g x) (hx : jac g x ≠ 0) :
    ∃ U ∈ 𝓝 x, InjOn g U := by
  obtain ⟨e,he,rfl,_⟩ := inv hg ⟨jac_reg.mp hx, jac_surj hx⟩
  exact ⟨e.source, e.open_source.mem_nhds he, e.injOn⟩

lemma image_good {f g : E → E} (hg : ContDiff ℂ 1 g) (hh : ContDiff ℂ 1 (f ∘ g))
    {x : E} (hx : jac g x ≠ 0) : ContDiffAt ℂ 1 f (g x) := by
  obtain ⟨e, hex, he, hd⟩ := inv (hg.contDiffAt (x := x)) ⟨jac_reg.mp hx, jac_surj hx⟩
  have hyt : g x ∈ e.target := he ▸ e.map_source hex
  have hy : e.symm (g x) = x := he ▸ e.left_inv hex
  have hcomp : ContDiffAt ℂ 1 (f ∘ g) (e.symm (g x)) := by rw [hy]; exact hh.contDiffAt
  apply (hcomp.comp (g x) hd).congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds hyt] with y hy
  change f y = f (g (e.symm y))
  rw [← he, e.right_inv hy]

lemma cut_chart {p : E → G} {x : E} (hp : ContDiffAt ℂ 1 p x)
    (hs : Function.Surjective (fderiv ℂ p x))
    (hdim : Module.finrank ℂ E = Module.finrank ℂ G + Module.finrank ℂ F) :
    ∃ (U : Set E) (V : Set F) (φ : F → E), IsOpen U ∧ IsOpen V ∧ x ∈ U ∧
      (∀ b ∈ V, ContDiffAt ℂ 1 φ b) ∧ InjOn φ V ∧
      {y ∈ U | p y = p x} ⊆ φ '' V ∧ ∀ b ∈ V, p (φ b) = p x := by
  obtain ⟨R, hR⟩ := pack _ hs hdim
  let q : E → G × F := fun y => (p y, R y)
  have hq : ContDiffAt ℂ 1 q x := hp.prodMk R.contDiff.contDiffAt
  have hd : HasFDerivAt q ((fderiv ℂ p x).prod R) x :=
    (hp.differentiableAt one_ne_zero).hasFDerivAt.prodMk R.hasFDerivAt
  obtain ⟨e,he,heq,hij⟩ := inv hq (hd.fderiv.symm ▸ hR)
  have hcd : ∀ᶠ w in 𝓝 (p x, R x), ContDiffAt ℂ 1 e.symm w := hij.eventually (by norm_num)
  obtain ⟨T, hTsub, hTo, hxT⟩ := mem_nhds_iff.mp hcd
  let W' := T ∩ e.target
  have hWo : IsOpen W' := hTo.inter e.open_target
  have hxW : q x ∈ W' := ⟨hxT, heq ▸ e.map_source he⟩
  let U := e.source ∩ e ⁻¹' W'
  let V := (fun b : F => (p x,b)) ⁻¹' W'
  let φ : F → E := fun b => e.symm (p x,b)
  refine ⟨U,V,φ, e.isOpen_inter_preimage hWo, hWo.preimage (by fun_prop),
    ⟨he, by change e x ∈ W'; rwa [heq]⟩, ?_, ?_, ?_, ?_⟩
  · intro b hb
    have hb' : ContDiffAt ℂ 1 e.symm (p x,b) := hTsub hb.1
    exact hb'.comp b (by fun_prop)
  · intro a ha b hb hab
    exact congrArg Prod.snd (e.symm.injOn ha.2 hb.2 hab)
  · rintro y ⟨⟨hy,hyW⟩,hpy⟩
    have hh : (p x,R y) = e y := by rw [heq]; exact Prod.ext hpy.symm rfl
    refine ⟨R y, ?_, ?_⟩
    · change (p x,R y) ∈ W'
      rw [hh]
      exact hyW
    · change e.symm (p x,R y) = y
      rw [hh, e.left_inv hy]
  · intro b hb
    exact congrArg Prod.fst ((congrFun heq (φ b)).symm.trans (e.right_inv hb.2))

noncomputable def dir (a : E → ℂ) (v : E) : ℕ → E → ℂ
  | 0 => a
  | k+1 => fun x => fderiv ℂ (dir a v k) x v

lemma all_dir {a : E → ℂ} (ha : Differentiable ℂ a) (v : E) (k : ℕ) : Differentiable ℂ (dir a v k) := by
  induction k with
  | zero => exact ha
  | succ k hk => exact diff_eval_fderiv hk v

lemma iter_dir {a : E → ℂ} {x v : E} (hd : Differentiable ℂ a) (k : ℕ) :
    iteratedDeriv k (fun z : ℂ => a (x + z • v)) = fun z => dir a v k (x + z • v) := by
  induction k with
  | zero => rfl
  | succ k hk =>
    rw [iteratedDeriv_succ, hk]
    funext z
    have hl : HasDerivAt (fun t : ℂ => x + t • v) v z := by
      simpa using ((hasDerivAt_id z).smul_const v).const_add x
    exact (((all_dir hd v k (x + z • v)).hasFDerivAt).comp_hasDerivAt z hl).deriv

lemma dir_some {a : E → ℂ} (hd : Differentiable ℂ a) {x v : E} (hx : a x = 0) (hv : a (x + v) ≠ 0) :
    ∃ k, dir a v k x = 0 ∧ dir a v (k+1) x ≠ 0 := by
  let b : ℂ → ℂ := fun z => a (x + z • v)
  have hb : Differentiable ℂ b := by dsimp [b]; fun_prop
  have han : AnalyticOnNhd ℂ b univ := fun z _ => hb.analyticAt z
  have hn : analyticOrderAt b 0 ≠ ⊤ := by
    intro h
    apply hv
    simpa [b] using han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ (0 : ℂ)) (analyticOrderAt_eq_top.mp h) (mem_univ (1 : ℂ))
  have H := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hb.analyticAt 0)).mp
    (Nat.cast_analyticOrderNatAt hn).symm
  generalize analyticOrderNatAt b 0 = n at H
  cases n with
  | zero => exact False.elim (H.2 (by simpa [b] using hx))
  | succ k =>
    exact ⟨k, by simpa [b, iter_dir hd] using H.1 k (Nat.lt_succ_self k),
      by simpa [b, iter_dir hd] using H.2⟩

lemma zero_near {a : E → ℂ} (ha : Differentiable ℂ a) (hn : ∃ x, a x ≠ 0) :
    Dense {x | a x ≠ 0} := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  by_contra! h
  obtain ⟨x,hx⟩ := hUne
  obtain ⟨y,hy⟩ := hn
  let b : ℂ → ℂ := fun z => a (x + z • (y-x))
  have hb : Differentiable ℂ b := by dsimp [b]; fun_prop
  have he : b =ᶠ[𝓝 0] 0 := by
    have hc : ContinuousAt (fun z : ℂ => x + z • (y-x)) 0 := by fun_prop
    have H : ∀ᶠ z : ℂ in 𝓝 0, x + z • (y-x) ∈ U := hc (by simpa using hU.mem_nhds hx)
    filter_upwards [H] with z hz
    change a (x + z • (y-x)) = 0
    by_contra hd
    have h' : x + z • (y-x) ∈ U ∩ {x | a x ≠ 0} := ⟨hz,hd⟩
    simp [h] at h'
  have han : AnalyticOnNhd ℂ b univ := fun z _ => hb.analyticAt z
  apply hy
  simpa [b, add_sub_cancel] using han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ (0 : ℂ)) he (mem_univ (1 : ℂ))

lemma covered {a : E → ℂ}
    (S : ℕ × ℕ → Set E) (hS : {x | a x = 0} ⊆ ⋃ i, S i)
    (hlocal : ∀ i (x : S i), ∃ (U : Set E) (V : Set F) (φ : F → E), IsOpen U ∧ IsOpen V ∧
      (x : E) ∈ U ∧ (∀ b ∈ V, ContDiffAt ℂ 1 φ b) ∧ S i ∩ U ⊆ φ '' V) :
    ∃ (ι : Type) (_ : Countable ι) (V : ι → Set F) (φ : ι → F → E),
      (∀ i b, b ∈ V i → ContDiffAt ℂ 1 (φ i) b) ∧ {x | a x = 0} ⊆ ⋃ i, φ i '' V i := by
  classical
  choose U V φ hU hV hx hφ hsub using hlocal
  have hcov (i : ℕ × ℕ) : S i ⊆ ⋃ x, U i x := fun x hx' => mem_iUnion.mpr ⟨⟨x,hx'⟩, hx i ⟨x,hx'⟩⟩
  have hl (i : ℕ × ℕ) : IsLindelof (S i) := IsLindelof.of_coe
  choose T hT hTc using fun i => (hl i).elim_countable_subcover (U i) (hU i) (hcov i)
  letI (i : ℕ × ℕ) : Countable (T i) := hT i
  let ι := Σ i, T i
  refine ⟨ι, inferInstance, fun j => V j.1 j.2, fun j => φ j.1 j.2, fun j => hφ j.1 j.2, ?_⟩
  intro x hx0
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hS hx0)
  obtain ⟨z, hz⟩ := mem_iUnion.mp (hTc i hi)
  obtain ⟨hzT,hzx⟩ := mem_iUnion.mp hz
  exact mem_iUnion.mpr ⟨⟨i,⟨z,hzT⟩⟩, hsub i z ⟨hi,hzx⟩⟩

lemma zero_cover {a : W F → ℂ} (ha : Differentiable ℂ a) (hn : ∃ x, a x ≠ 0) :
    ∃ (ι : Type) (_ : Countable ι) (V : ι → Set F) (φ : ι → F → W F),
      (∀ i b, b ∈ V i → ContDiffAt ℂ 1 (φ i) b) ∧ {x | a x = 0} ⊆ ⋃ i, φ i '' V i := by
  let v := TopologicalSpace.denseSeq (W F)
  let S (i : ℕ × ℕ) := {x | dir a (v i.1) i.2 x = 0 ∧ dir a (v i.1) (i.2+1) x ≠ 0}
  apply covered S
  · intro x hx
    have ha' := ha.continuous
    have hV : IsOpen {w : W F | a (x+w) ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
    obtain ⟨y,hy⟩ := hn
    have hne : {w : W F | a (x+w) ≠ 0}.Nonempty := ⟨y-x, by simpa [add_sub_cancel] using hy⟩
    obtain ⟨_,hw,⟨m,rfl⟩⟩ := dense_iff_inter_open.mp (TopologicalSpace.denseRange_denseSeq (W F)) _ hV hne
    obtain ⟨k,hk⟩ := dir_some ha hx hw
    exact mem_iUnion.mpr ⟨(m,k),hk⟩
  · intro i x
    let p := dir a (v i.1) i.2
    have hp := cd_one (all_dir ha (v i.1) i.2)
    have hx : p x = 0 := x.2.1
    have hd : fderiv ℂ p x (v i.1) ≠ 0 := x.2.2
    have hs : Function.Surjective (fderiv ℂ p (x : W F)) := by
      intro z
      refine ⟨(z / fderiv ℂ p x (v i.1)) • v i.1, ?_⟩
      simp [smul_eq_mul, div_mul_cancel₀ _ hd]
    obtain ⟨U,V,φ,hu,hv,hxu,hφ,_,hsub,_⟩ := cut_chart hp.contDiffAt hs
      (F := F) (by rw [Module.finrank_prod])
    refine ⟨U,V,φ,hu,hv,hxu,hφ,?_⟩
    intro y hy
    exact hsub ⟨hy.2, hy.1.1.trans hx.symm⟩

lemma countable_fiber {p : F → F} {s : Set F} {b : F}
    (h : ∀ x ∈ s, p x = b → ∃ U ∈ 𝓝 x, InjOn p U) : {x ∈ s | p x = b}.Countable := by
  let T := {x ∈ s | p x = b}
  have hd : IsDiscrete T := by
    apply IsDiscrete.of_nhdsWithin
    intro x hx
    obtain ⟨U,hU,hi⟩ := h x hx.1 hx.2
    rw [Filter.le_pure_iff]
    apply mem_of_superset (inter_mem_inf hU (by simp : T ∈ 𝓟 T))
    rintro y ⟨hyU,hyT⟩
    exact hi hyU (mem_of_mem_nhds hU) (hyT.2.trans hx.2.symm)
  exact IsLindelof.of_coe.countable_of_isDiscrete hd

lemma regular_base [MeasurableSpace F] [BorelSpace F]
    {A Ω : Set E} {ι : Type} [Countable ι] {V : ι → Set F} {φ : ι → F → E}
    (hv : ∀ i b, b ∈ V i → ContDiffAt ℂ 1 (φ i) b) (hA : A ⊆ ⋃ i, φ i '' V i)
    {p : E → F} (hp : ∀ x ∈ Ω, ContDiffAt ℂ 1 p x) :
    ∀ᵐ b ∂(Measure.addHaar : Measure F), {x ∈ A ∩ Ω | p x = b}.Countable ∧
      ∀ x ∈ A ∩ Ω, p x = b → Function.Surjective (fderiv ℂ p x) := by
  let P (i : ι) := p ∘ φ i
  let W' (i : ι) := {x ∈ V i | φ i x ∈ Ω}
  have hcd (i : ι) (x : F) (hx : x ∈ W' i) : ContDiffAt ℂ 1 (P i) x :=
    (hp (φ i x) hx.2).comp x (hv i x hx.1)
  have hae (i : ι) : ∀ᵐ b ∂(Measure.addHaar : Measure F), ∀ x ∈ W' i, P i x = b → jac (P i) x ≠ 0 := by
    let B := P i '' {x ∈ W' i | jac (P i) x = 0}
    have hzero : Measure.addHaar B = 0 := null_image
      (fun x hx => (hcd i x hx.1).differentiableAt one_ne_zero) (fun _ hx => hx.2)
    have hset : {b | ¬ (b ∉ B)} = B := by ext b; simp only [mem_setOf_eq, not_not]
    have ha : ∀ᵐ b ∂(Measure.addHaar : Measure F), b ∉ B := ae_iff.mpr (hset.symm ▸ hzero)
    filter_upwards [ha] with b hb x hx he h0
    exact hb ⟨x, ⟨hx,h0⟩, he⟩
  filter_upwards [ae_all_iff.mpr hae] with b hb
  have hcount (i : ι) : {x ∈ W' i | P i x = b}.Countable :=
    countable_fiber (fun x hx he => loc_inj (hcd i x hx) (hb i x hx he))
  constructor
  · apply (countable_iUnion (fun i => (hcount i).image (φ i))).mono
    intro x hx
    obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp (hA hx.1.1)
    exact mem_iUnion.mpr ⟨i,y,⟨⟨hy,hx.1.2⟩,hx.2⟩,rfl⟩
  · intro x hx hxb
    obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp (hA hx.1)
    have hsurj := jac_surj (hb i y ⟨hy,hx.2⟩ hxb)
    have hchain := ((hp _ hx.2).differentiableAt one_ne_zero).hasFDerivAt.comp y
      ((hv i y hy).differentiableAt one_ne_zero).hasFDerivAt
    change Function.Surjective (fderiv ℂ (p ∘ φ i) y) at hsurj
    rw [hchain.fderiv] at hsurj
    intro z
    obtain ⟨w, hw⟩ := hsurj z
    exact ⟨_, hw⟩
end Geometry

section Finish
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] [MeasurableSpace F] [BorelSpace F]

noncomputable def proj (v : F) : W F →L[ℂ] F :=
  ContinuousLinearMap.snd ℂ ℂ F - (ContinuousLinearMap.id ℂ ℂ).smulRight v ∘SL ContinuousLinearMap.fst ℂ ℂ F

lemma proj_apply (v : F) (x : W F) : proj v x = x.2 - x.1 • v := rfl
lemma proj_surj (v : F) : Function.Surjective (proj v) := by
  intro b
  exact ⟨(0,b), by simp [proj_apply]⟩

lemma slice_diff {f g : W F → W F} (hg : ContDiff ℂ 1 g) (hfg : Continuous (f ∘ g))
    (hs : Function.Surjective g) {v b : F} {A : Set (W F)}
    (hc : {x ∈ A | proj v (g x) = b}.Countable) (hr : ∀ x ∉ A, ContDiffAt ℂ 1 f (g x))
    (hfib : ∀ y : W F, proj v y = b → {x | g x = y}.Countable)
    (hcurve : ∀ x : W F, proj v (g x) = b → ∃ (V : Set ℂ) (γ : ℂ → W F) (w : ℂ),
      IsOpen V ∧ w ∈ V ∧ γ w = x ∧ InjOn γ V ∧
      (∀ t ∈ V, ContDiffAt ℂ 1 γ t) ∧ ∀ t ∈ V, proj v (g (γ t)) = b) :
    Differentiable ℂ (fun z : ℂ => f (z,b + z • v)) := by
  simp only [proj_apply] at hc hfib hcurve
  let h : ℂ → W F := fun z => f (z,b + z • v)
  have hh : Continuous h := by
    rw [continuous_iff_continuousAt]
    intro z
    obtain ⟨x,hx⟩ := hs (z,b + z • v)
    have hx' : (g x).2 - (g x).1 • v = b := by simp [hx]
    obtain ⟨V,γ,w,ho,hw,hxw,hi,hγ,hlevel⟩ := hcurve x hx'
    let a : ℂ → ℂ := fun t => (g (γ t)).1
    have haz : a w = z := by simp [a,hxw,hx]
    have ha : AnalyticAt ℂ a w := by
      apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
      filter_upwards [ho.mem_nhds hw] with t ht
      exact ((hg.differentiable one_ne_zero (γ t)).comp t ((hγ t ht).differentiableAt one_ne_zero)).fst
    have heq : h ∘ a =ᶠ[𝓝 w] (f ∘ g) ∘ γ := by
      filter_upwards [ho.mem_nhds hw] with t ht
      change f ((g (γ t)).1, b + (g (γ t)).1 • v) = f (g (γ t))
      exact congrArg f (Prod.ext rfl (by rw [← hlevel t ht]; abel))
    rcases ha.eventually_constant_or_nhds_le_map_nhds with he | he
    · have he' : ∀ᶠ t in 𝓝 w, t ∈ V ∧ g (γ t) = g x := by
        filter_upwards [he,ho.mem_nhds hw] with t ht hV
        have ht' : (g (γ t)).1 = (g x).1 := by simpa [a,hxw] using ht
        refine ⟨hV, Prod.ext ht' ?_⟩
        rw [sub_eq_iff_eq_add.mp (hlevel t hV), sub_eq_iff_eq_add.mp hx', ht']
      obtain ⟨W',hW,hWo,hwW⟩ := mem_nhds_iff.mp he'
      have hincl : γ '' W' ⊆ {u | g u = g x} := by rintro _ ⟨t,ht,rfl⟩; exact (hW ht).2
      have hcount : W'.Countable := countable_of_injective_of_countable_image
        (hi.mono (fun t ht => (hW ht).1)) ((hfib _ hx').mono hincl)
      exact False.elim (hWo.measure_ne_zero volume ⟨w,hwW⟩ (hcount.measure_zero volume))
    · have hc' : ContinuousAt ((f ∘ g) ∘ γ) w := hfg.continuousAt.comp ((hγ w hw).continuousAt)
      have ht : Tendsto h (map a (𝓝 w)) (𝓝 (h (a w))) := by
        rw [tendsto_map'_iff]
        exact (hc'.congr heq.symm)
      rw [← haz]
      exact ht.mono_left he
  change Differentiable ℂ h
  intro z
  refine (Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable
    (c := z) (R := 1) (hc.image fun x => (g x).1) hh.continuousOn ?_ zero_lt_one).analyticAt.differentiableAt
  intro t ht
  obtain ⟨x,hx⟩ := hs (t,b + t • v)
  have hxA : x ∉ A := by
    intro hxA
    exact ht.2 ⟨x,⟨hxA,by simp [hx]⟩,by simp [hx]⟩
  have H : ContDiffAt ℂ 1 f (t,b + t • v) := hx ▸ hr x hxA
  exact (H.differentiableAt one_ne_zero).comp t (by fun_prop)

lemma radius {g : W F → W F} (hs : Function.Surjective g) {A U : Set (W F)}
    (hU : ∀ x ∉ A, g x ∈ U) (y : W F)
    (H : ∀ᵐ v ∂(Measure.addHaar : Measure F),
      {x ∈ A ∩ {x | (g x).1 ≠ y.1} | ((g x).1 - y.1)⁻¹ • ((g x).2 - y.2) = v}.Countable) :
    ∃ (v : F) (r : ℝ), 0 < r ∧ ∀ z ∈ Metric.sphere (0 : ℂ) r, y + z • ((1 : ℂ),v) ∈ U := by
  let : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  have : NeBot (ae (Measure.addHaar : Measure F)) := by infer_instance
  obtain ⟨v,hv⟩ := H.exists
  let R := (fun x : W F => ‖(g x).1 - y.1‖) ''
    {x ∈ A ∩ {x | (g x).1 ≠ y.1} | ((g x).1 - y.1)⁻¹ • ((g x).2 - y.2) = v}
  have hR : R.Countable := hv.image _
  have hD : Dense Rᶜ := (volume : Measure ℝ).dense_of_ae (ae_iff.mpr (by simpa using hR.measure_zero volume))
  obtain ⟨r,hr,hR'⟩ := dense_iff_inter_open.mp hD (Ioi 0) isOpen_Ioi ⟨1,show (0 : ℝ) < 1 from zero_lt_one⟩
  refine ⟨v,r,hr,?_⟩
  intro z hz
  obtain ⟨x,hx⟩ := hs (y + z • ((1 : ℂ),v))
  apply hx ▸ hU x ?_
  intro hxA
  have hz' : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
  have hzn : z ≠ 0 := by rw [← norm_ne_zero_iff,hz']; exact ne_of_gt hr
  have hx1 : (g x).1 - y.1 = z := by simp [hx]
  have hx2 : (g x).2 - y.2 = z • v := by simp [hx]
  have hxne : (g x).1 ≠ y.1 := sub_ne_zero.mp (hx1 ▸ hzn)
  apply hR'
  refine ⟨x,⟨⟨hxA,hxne⟩,by rw [hx1,hx2,inv_smul_smul₀ hzn]⟩,?_⟩
  change ‖(g x).1 - y.1‖ = r
  rwa [hx1]

lemma thicken {U : Set (W F)} (hU : IsOpen U) {y v : W F} {r : ℝ}
    (h : ∀ z ∈ Metric.sphere (0 : ℂ) r, y + z • v ∈ U) :
    ∃ T : Set (W F), IsOpen T ∧ y ∈ T ∧ ∀ x ∈ T, ∀ z ∈ Metric.sphere (0 : ℂ) r, x + z • v ∈ U := by
  let K := (fun z : ℂ => y + z • v) '' Metric.sphere 0 r
  have hK : IsCompact K := (isCompact_sphere _ _).image (by fun_prop)
  obtain ⟨δ,hδ,hsub⟩ := hK.exists_thickening_subset_open hU (image_subset_iff.mpr h)
  refine ⟨Metric.ball y δ, Metric.isOpen_ball, Metric.mem_ball_self hδ, ?_⟩
  intro x hx z hz
  apply hsub
  have hzK : y + z • v ∈ K := ⟨z,hz,rfl⟩
  apply Metric.ball_subset_thickening hzK δ
  simpa [Metric.mem_ball, dist_add_right] using hx

lemma transfer {f g h : W F → W F} {U T B R : Set (W F)}
    (hg : Continuous g) (hfg : Continuous (f ∘ g)) (hs : Function.Surjective g)
    (hU : IsOpen U) (hT : IsOpen T) (hB : Dense B) (hR : Dense R)
    (hr : MapsTo g R U) (hc : ContinuousOn f U) (hh : ContinuousOn h T)
    (he : EqOn h f (T ∩ B)) : EqOn h f T := by
  have h₁ : EqOn h f (U ∩ T) := by
    apply EqOn.of_subset_closure (s := (U ∩ T) ∩ B) _ (hh.mono inter_subset_right) (hc.mono inter_subset_left)
      inter_subset_left (hB.open_subset_closure_inter (hU.inter hT))
    intro y hy
    exact he ⟨hy.1.2,hy.2⟩
  have h₂ : EqOn (h ∘ g) (f ∘ g) (g ⁻¹' T) := by
    apply EqOn.of_subset_closure (s := g ⁻¹' T ∩ R) _ (hh.comp hg.continuousOn (fun _ h => h))
      hfg.continuousOn inter_subset_left (hR.open_subset_closure_inter (hT.preimage hg))
    intro x hx
    exact h₁ ⟨hr hx.2,hx.1⟩
  intro y hy
  obtain ⟨x,rfl⟩ := hs y
  exact h₂ hy

set_option maxHeartbeats 600000 in
lemma descent {f g : W F → W F} (hg : Differentiable ℂ g) (hs : Function.Surjective g)
    (hh : Differentiable ℂ (f ∘ g)) : Differentiable ℂ f := by
  classical
  let : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  let : FiniteDimensional ℝ (W F) := FiniteDimensional.trans ℝ ℂ (W F)
  let A := {x | jac g x = 0}
  have hgn : ∃ x, jac g x ≠ 0 := by
    by_contra! h
    have hz := null_image (g := g) (s := univ) (fun x _ => hg x) (fun x _ => h x)
    rw [image_univ, hs.range_eq] at hz
    exact isOpen_univ.measure_ne_zero (Measure.addHaar : Measure (W F)) univ_nonempty hz
  have hR : Dense Aᶜ := zero_near (jac_diff hg) hgn
  obtain ⟨ι,hι,V,φ,hφ,hA⟩ := zero_cover (jac_diff hg) hgn
  let U := {x | ContDiffAt ℂ 1 f x}
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact (show ContDiffAt ℂ 1 f x from hx).eventually (by norm_num)
  have hc (x : W F) (hx : x ∉ A) : g x ∈ U := image_good (cd_one hg) (cd_one hh) hx
  have hslices (v : F) : ∀ᵐ b ∂(Measure.addHaar : Measure F),
      Differentiable ℂ (fun z : ℂ => f (z,b + z • v)) := by
    let p := proj v ∘ g
    have hp : ContDiff ℂ 1 p := (proj v).contDiff.comp (cd_one hg)
    have H := regular_base (A := A) (Ω := univ) hφ hA (fun x _ => hp.contDiffAt (x := x))
    filter_upwards [H] with b hb
    have hb' : {x ∈ A | p x = b}.Countable := by simpa only [inter_univ] using hb.1
    apply slice_diff (cd_one hg) hh.continuous hs hb' hc
    · intro y hy
      have hcnt : {x ∈ Aᶜ | g x = y}.Countable := countable_fiber
        (fun x hx _ => loc_inj (cd_one hg).contDiffAt hx)
      apply (hcnt.union hb').mono
      intro x hx
      by_cases h0 : x ∈ A
      · exact Or.inr ⟨h0, by change proj v (g x) = b; rw [show g x = y from hx]; exact hy⟩
      · exact Or.inl ⟨h0,hx⟩
    · intro x hx
      have hsurj : Function.Surjective (fderiv ℂ p x) := by
        by_cases h0 : x ∈ A
        · exact hb.2 x ⟨h0,mem_univ _⟩ hx
        · rw [fderiv_comp x (proj v).differentiableAt (hg x), (proj v).fderiv]
          exact (proj_surj v).comp (jac_surj h0)
      obtain ⟨D,K,γ,_,hKo,hxD,hγ,hi,hcover,hle⟩ := cut_chart (F := ℂ) hp.contDiffAt hsurj
        (by rw [Module.finrank_prod, add_comm])
      obtain ⟨w,hw,hwx⟩ := hcover ⟨hxD,rfl⟩
      exact ⟨K,γ,w,hKo,hw,hwx,hi,hγ,fun t ht => (hle t ht).trans hx⟩
  intro y
  let Ω := {x | (g x).1 ≠ y.1}
  let p (x : W F) := ((g x).1 - y.1)⁻¹ • ((g x).2 - y.2)
  have hp (x : W F) (hx : x ∈ Ω) : ContDiffAt ℂ 1 p x := by
    have h := (cd_one hg).contDiffAt (x := x)
    have hn : (g x).1 - y.1 ≠ 0 := sub_ne_zero.mpr hx
    exact ((h.fst.sub contDiffAt_const).inv hn).smul (h.snd.sub contDiffAt_const)
  have H := regular_base hφ hA hp
  obtain ⟨v,r,hr,hcircle⟩ := radius hs hc y (H.mono fun _ h => h.1)
  obtain ⟨T,hTo,hyT,hT⟩ := thicken hU hcircle
  let k := avg 1 r f ((1 : ℂ),v)
  have hcU : ContinuousOn f U := fun x hx =>
    (show ContDiffAt ℂ 1 f x from hx).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℂ k T := avg_diff hTo hr hcU
    (fun x hx => (fderiv_contAt (show ContDiffAt ℂ 1 f x from hx)).continuousWithinAt)
    (fun x hx => (show ContDiffAt ℂ 1 f x from hx).differentiableAt one_ne_zero) hT
  let S := {b | Differentiable ℂ (fun z : ℂ => f (z,b + z • v))}
  have hS : Dense S := (Measure.addHaar : Measure F).dense_of_ae (hslices v)
  have hB : Dense ((proj v) ⁻¹' S) := hS.preimage ((proj v).isOpenMap (proj_surj v))
  have he : EqOn k f (T ∩ (proj v) ⁻¹' S) := by
    intro x hx
    apply avg_eq hr
    have Hx : Differentiable ℂ (fun z : ℂ => f (z,proj v x + z • v)) := hx.2
    have hl : Differentiable ℂ (fun z : ℂ => x.1 + z) := by fun_prop
    have he' : (fun z : ℂ => f (x + z • ((1 : ℂ),v))) =
        (fun z : ℂ => f (z,proj v x + z • v)) ∘ (fun z : ℂ => x.1 + z) := by
      funext z
      apply congrArg f
      apply Prod.ext
      · change x.1 + z * 1 = x.1 + z
        simp
      · change x.2 + z • v = (x.2 - x.1 • v) + (x.1 + z) • v
        rw [add_smul]
        abel
    rw [he']
    exact Hx.comp hl
  have hEq := transfer hg.continuous hh.continuous hs hU hTo hB hR
    (fun x hx => hc x hx) hcU hd.continuousOn he
  apply (hd.differentiableAt (hTo.mem_nhds hyT)).congr_of_eventuallyEq
  filter_upwards [hTo.mem_nhds hyT] with x hx
  exact (hEq hx).symm
end Finish
end OMA.Mo501336

theorem OMA.solution : type_of% @OMA.S_mo_501336.main := by
  intro n f g hg hs hfg
  cases n with
  | zero =>
    have h : f = fun _ => f 0 := by funext x; exact Subsingleton.elim _ _
    rw [h]
    exact differentiable_const _
  | succ n =>
    let e := Fin.consEquivL ℂ (fun _ : Fin (n+1) => ℂ)
    let G := e.symm ∘ g ∘ e
    let F := e.symm ∘ f ∘ e
    have hG : Differentiable ℂ G := e.symm.differentiable.comp (hg.comp e.differentiable)
    have hsG : Function.Surjective G := e.symm.surjective.comp (hs.comp e.surjective)
    have hfG : Differentiable ℂ (F ∘ G) := by
      simpa [F,G,Function.comp_def] using e.symm.differentiable.comp (hfg.comp e.differentiable)
    have H := OMA.Mo501336.descent hG hsG hfG
    simpa [F,Function.comp_def] using e.differentiable.comp (H.comp e.symm.differentiable)