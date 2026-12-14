import OMAStatements.S_mo_271513

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace OMA.S_mo_271513

def modulated (a : ℝ) (b : ContDiffBump (0:ℝ)) (f : ℝ → ℂ) (z : Plane) : ℂ :=
  phase (-a) z.2 * ((b z.2:ℝ):ℂ) * f z.1

theorem phase_norm (a v : ℝ) : ‖phase a v‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_sub (a v w : ℝ) : phase (-a) (v-w) = phase (-a) v * phase a w := by
  unfold phase; rw [←Complex.exp_add]; congr 1; push_cast; ring

theorem mod_smooth (a : ℝ) (b : ContDiffBump (0:ℝ)) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (modulated a b f) := by
  have hphase : ContDiff ℝ ∞ (phase (-a)) := by
    unfold phase; apply ContDiff.cexp
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const
  exact ((hphase.comp contDiff_snd).mul (Complex.ofRealCLM.contDiff.comp (b.contDiff.comp contDiff_snd))).mul (hf.comp contDiff_fst)

theorem mod_support (a : ℝ) (b : ContDiffBump (0:ℝ)) {f : ℝ → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (modulated a b f) := by
  apply HasCompactSupport.intro (hf.prod b.hasCompactSupport)
  intro z hz
  by_cases hx : z.1 ∈ tsupport f
  · have hv : z.2 ∉ tsupport b := fun h => hz ⟨hx,h⟩
    simp [modulated,image_eq_zero_of_notMem_tsupport hv]
  · simp [modulated,image_eq_zero_of_notMem_tsupport hx]

theorem exact_truncation (S : Plane → ℝ) (a ε x v R B : ℝ) (b : ContDiffBump (0:ℝ)) (f : ℝ → ℂ)
    (hv : |v| ≤ R) (hb : R+B ≤ b.rIn) (hS : ∀ y, f y ≠ 0 → |S (x,y)| ≤ B) :
    truncPlane S ε (modulated a b f) (x,v) = phase (-a) v * truncLine S a ε f x := by
  unfold truncPlane truncLine
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : f y = 0
  · simp [modulated,hy]
  · have harg : v-S (x,y) ∈ Metric.closedBall 0 b.rIn := by
      rw [Metric.mem_closedBall,Real.dist_eq,sub_zero]
      exact (abs_sub _ _).trans ((add_le_add hv (hS _ hy)).trans hb)
    simp only [modulated,b.one_of_mem_closedBall harg,Complex.ofReal_one,mul_one,phase_sub]
    push_cast; ring

def window (r B : ℝ) (hr : 0<r) (hB : 0≤B) : ContDiffBump (0:ℝ) :=
  ⟨r+B,r+B+1,by linarith,by linarith⟩

theorem bound_shift (S : Plane → ℝ) (hS : Continuous S) (k : ℝ) (f : ℝ → ℂ) (fs : HasCompactSupport f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Icc (-k) k, ∀ y, f y ≠ 0 → |S (x,y)| ≤ B := by
  have h := ((isCompact_Icc (α:=ℝ) (a := -k) (b := k)).prod fs).bddAbove_image (hS.abs.continuousOn)
  obtain ⟨C,hC⟩ := h
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro x hx y hy
  apply (hC _).trans (le_max_left _ _)
  exact mem_image_of_mem _ ⟨hx,subset_tsupport f hy⟩

theorem local_pv {p : ℝ≥0∞} [Fact (1≤p)]
    (S : Plane → ℝ) (a k r B : ℝ) (hr : 0<r) (hB : 0≤B)
    (g : ℝ → ℂ) (H : PlaneLp p →L[ℂ] PlaneLp p) (hH : RepresentsPlane S H)
    (f : ℝ → ℂ) (fc : ContDiff ℝ ∞ f) (fs : HasCompactSupport f)
    (hl : ∀ᵐ x, Tendsto (fun n : ℕ => truncLine S a ((n:ℝ)+1)⁻¹ f x) atTop (𝓝 (g x)))
    (bound : ∀ x ∈ Icc (-k) k, ∀ y, f y ≠ 0 → |S (x,y)| ≤ B) :
    let b := window r B hr hB
    let F := modulated a b f
    let U := H (((mod_smooth a b fc).continuous.memLp_of_hasCompactSupport (mod_support a b fs)).toLp F)
    ∀ᵐ z : Plane, z ∈ Icc (-k) k ×ˢ Icc (-r) r → ‖U z‖ = ‖g z.1‖ := by
  dsimp only
  let b := window r B hr hB
  have hh := hH (modulated a b f) (mod_smooth a b fc) (mod_support a b fs)
  have hx := (Measure.quasiMeasurePreserving_fst (μ:= (volume : Measure ℝ)) (ν:= (volume : Measure ℝ))).ae hl
  filter_upwards [hx,hh] with z hz hZ
  intro hmem
  have he (n : ℕ) := exact_truncation S a ((n:ℝ)+1)⁻¹ z.1 z.2 r B b f (abs_le.mpr hmem.2) le_rfl (bound _ hmem.1)
  simp_rw [he] at hZ
  have hlim := tendsto_nhds_unique hZ (hz.const_mul (phase (-a) z.2))
  rw [hlim,norm_mul,phase_norm,one_mul]

theorem energy_norm {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}
    [hp : Fact (1≤p)] (pt : p ≠ ⊤) (v : Lp ℂ p μ) :
    ∫ x, ‖v x‖ ^ p.toReal ∂μ = ‖v‖ ^ p.toReal := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp.out).ne'
  have hq := ENNReal.toReal_pos hp0 pt
  have hi : 0 ≤ ∫ x, ‖v x‖ ^ p.toReal ∂μ := integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  rw [Lp.norm_def,(Lp.memLp v).eLpNorm_eq_integral_rpow_norm hp0 pt, ENNReal.toReal_ofReal (Real.rpow_nonneg hi _),
    ←Real.rpow_mul hi, inv_mul_cancel₀ hq.ne',Real.rpow_one]

theorem energy_rep {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}
    [Fact (1≤p)] (pt : p ≠ ⊤) {f : X → ℂ} (hf : MemLp f p μ) :
    ∫ x, ‖f x‖ ^ p.toReal ∂μ = ‖hf.toLp f‖^p.toReal := by
  rw [←energy_norm pt]
  exact integral_congr_ae (hf.coeFn_toLp.fun_comp (fun v => ‖v‖^p.toReal)).symm

theorem rectangle_energy (u : ℝ → ℂ) (U : Plane → ℂ) (k r q : ℝ) (hr : 0≤r) (hq : 0≤q) (hu : Integrable (fun x => ‖u x‖^q))
    (hI : Integrable (fun z => ‖U z‖^q)) (he : ∀ᵐ z, z ∈ Icc (-k) k ×ˢ Icc (-r) r → ‖u z.1‖ ≤ ‖U z‖) :
    (∫ x in Icc (-k) k, ‖u x‖ ^ q) * (2*r) ≤ ∫ z, ‖U z‖^q := by
  let E := Icc (-k) k ×ˢ Icc (-r) r
  have hs : MeasurableSet E := measurableSet_Icc.prod measurableSet_Icc
  have hEq : (∫ z in E, ‖u z.1‖^q * (1:ℝ)) ≤ ∫ z in E, ‖U z‖^q := by
    have huf : IntegrableOn (fun z : Plane => ‖u z.1‖^q*(1:ℝ)) E volume := by
      change Integrable (fun z : ℝ × ℝ => ‖u z.1‖^q*(1:ℝ)) (((volume : Measure ℝ).prod volume).restrict (Icc (-k) k ×ˢ Icc (-r) r))
      rw [←Measure.prod_restrict]
      exact hu.integrableOn.mul_prod (integrableOn_const isCompact_Icc.measure_lt_top.ne)
    refine integral_mono_ae huf hI.integrableOn ?_
    apply (ae_restrict_iff' hs).2
    filter_upwards [he] with z hz hmem
    simpa only [mul_one] using Real.rpow_le_rpow (norm_nonneg _) (hz hmem) hq
  have hmul := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun x => ‖u x‖^q) (fun _ : ℝ => (1:ℝ)) (Icc (-k) k) (Icc (-r) r)
  have hv : (∫ _ in Icc (-r) r, (1:ℝ)) = 2*r := by
    rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith)]; simp; ring
  rw [hv] at hmul
  rw [←hmul]
  change (∫ z in E, ‖u z.1‖^q*(1:ℝ)) ≤ _
  apply hEq.trans
  exact setIntegral_le_integral hI (Eventually.of_forall (fun z => Real.rpow_nonneg (norm_nonneg _) _))

theorem cutoff_energy (a q : ℝ) (hq : 0<q) (b : ContDiffBump (0:ℝ)) (f : ℝ → ℂ) :
    (∫ z : Plane, ‖modulated a b f z‖^q) ≤ (∫ x, ‖f x‖^q)*(2*b.rOut) := by
  have eq (z : Plane) : ‖modulated a b f z‖^q = ‖f z.1‖^q * (b z.2)^q := by
    simp only [modulated,norm_mul,phase_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg b.nonneg]
    rw [Real.mul_rpow b.nonneg (norm_nonneg _),mul_comm]
  simp_rw [eq]
  rw [show (volume : Measure Plane) = (volume : Measure ℝ).prod volume from rfl,integral_prod_mul (fun x => ‖f x‖^q) (fun y => (b y)^q)]
  apply mul_le_mul_of_nonneg_left _ (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _)
  let I := Icc (-b.rOut) b.rOut
  have hb : ∫ x in I, b x ^ q = ∫ x, b x ^ q := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx; rw [b.zero_of_le_dist (by
      rw [Real.dist_eq,sub_zero]; by_contra! h; exact hx (abs_le.mp h.le)), Real.zero_rpow hq.ne']
  rw [←hb]
  have hc : Continuous (fun x => b x ^ q) := b.continuous.rpow_const (fun _ => Or.inr hq.le)
  have hle := setIntegral_mono_on (μ:=volume) (s:=I) hc.integrableOn_Icc (integrableOn_const isCompact_Icc.measure_lt_top.ne)
    measurableSet_Icc (fun x _ => Real.rpow_le_one b.nonneg b.le_one hq.le)
  apply hle.trans_eq
  rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith [b.rOut_pos])]; simp; ring

theorem exhaust {h : ℝ → ℝ} (hi : Integrable h) (C : ℝ)
    (hk : ∀ k : ℝ, (∫ x in Icc (-k) k, h x) ≤ C) : ∫ x, h x ≤ C := by
  let E := fun n : ℕ => Icc (-(n:ℝ)) (n:ℝ)
  have hu : (⋃ n : ℕ, E n) = univ := by
    apply eq_univ_of_forall; intro x; obtain ⟨n,hn⟩ := exists_nat_gt |x|
    exact mem_iUnion.mpr ⟨n,abs_le.mp hn.le⟩
  have hm : Monotone E := fun i j hij => Icc_subset_Icc (neg_le_neg (by exact_mod_cast hij)) (by exact_mod_cast hij)
  have hl := tendsto_setIntegral_of_monotone (s:=E) (fun _ => measurableSet_Icc) hm (hi.integrableOn (s:=⋃ n,E n))
  rw [hu,setIntegral_univ] at hl
  exact le_of_tendsto' hl (fun n => hk n)

theorem remove_margin (A C B : ℝ) (hC : 0≤C) (hB : 0≤B)
    (h : ∀ r : ℝ, 0<r → A*(2*r) ≤ C*(2*(r+B+1))) : A ≤ C := by
  by_contra! hAC
  let r := (C*(B+1)+1)/(A-C)
  have hr : 0<r := div_pos (by positivity) (by linarith)
  have he : r*(A-C)=C*(B+1)+1 := div_mul_cancel₀ _ (sub_ne_zero.mpr hAC.ne')
  nlinarith [h r hr]

theorem dominated_bound {p : ℝ≥0∞} [hp : Fact (1≤p)] (pt : p≠⊤)
    (S : Plane → ℝ) (hS : Continuous S) (a : ℝ)
    (g : ℝ → ℂ) (H : PlaneLp p →L[ℂ] PlaneLp p) (hH : RepresentsPlane S H)
    (f : ℝ → ℂ) (fc : ContDiff ℝ ∞ f) (fs : HasCompactSupport f)
    (hl : ∀ᵐ x, Tendsto (fun n : ℕ => truncLine S a ((n:ℝ)+1)⁻¹ f x) atTop (𝓝 (g x)))
    (u : LineLp p) (hu : ∀ᵐ x, ‖u x‖ ≤ ‖g x‖) :
    let fL := (fc.continuous.memLp_of_hasCompactSupport fs (p:=p) (μ:=volume)).toLp f
    ‖u‖ ≤ ‖H‖*‖fL‖ := by
  let fL : LineLp p := (fc.continuous.memLp_of_hasCompactSupport fs).toLp f
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp.out).ne'
  let q := p.toReal
  have hq : 0<q := ENNReal.toReal_pos hp0 pt
  change ‖u‖ ≤ ‖H‖*‖fL‖
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hq).mp
  rw [← energy_norm pt u]
  apply exhaust ((Lp.memLp u).integrable_norm_rpow hp0 pt)
  intro k
  obtain ⟨B,hB,hbound⟩ := bound_shift S hS k f fs
  apply remove_margin _ _ B (by positivity) hB
  intro r hr
  let b := window r B hr hB
  let F := modulated a b f
  have hF : MemLp F p (volume : Measure Plane) :=
    (mod_smooth a b fc).continuous.memLp_of_hasCompactSupport (mod_support a b fs)
  let FL := hF.toLp F
  let U := H FL
  have he := local_pv S a k r B hr hB g H hH f fc fs hl hbound
  have hu' := (Measure.quasiMeasurePreserving_fst (μ:= (volume : Measure ℝ)) (ν:= (volume : Measure ℝ))).ae hu
  have hrect := rectangle_energy u U k r q hr.le hq.le ((Lp.memLp u).integrable_norm_rpow hp0 pt) ((Lp.memLp U).integrable_norm_rpow hp0 pt) (by
    filter_upwards [he,hu'] with z hZ hz; intro hmem; rw [hZ hmem]; exact hz)
  have hin := cutoff_energy a q hq b f
  rw [energy_rep pt hF,energy_rep pt (fc.continuous.memLp_of_hasCompactSupport fs)] at hin
  have hop := Real.rpow_le_rpow (norm_nonneg _) (H.le_opNorm FL) hq.le
  rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _)] at hop
  rw [energy_norm pt U] at hrect
  calc
    _ ≤ ‖U‖^q := hrect
    _ ≤ ‖H‖^q*‖FL‖^q := hop
    _ ≤ ‖H‖^q*(‖fL‖^q*(2*b.rOut)) := mul_le_mul_of_nonneg_left hin (by positivity)
    _ = _ := by rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]; unfold b window; ring

theorem transfer {p : ℝ≥0∞} [hp : Fact (1≤p)] (pt : p≠⊤)
    (S : Plane → ℝ) (hS : Continuous S) (a : ℝ)
    (T : LineLp p →L[ℂ] LineLp p) (H : PlaneLp p →L[ℂ] PlaneLp p)
    (hT : RepresentsLine S a T) (hH : RepresentsPlane S H) : ‖T‖ ≤ ‖H‖ := by
  apply T.opNorm_le_bound (norm_nonneg _)
  have hc : IsClosed {v : LineLp p | ‖T v‖ ≤ ‖H‖*‖v‖} := isClosed_le (T.continuous.norm) (continuous_const.mul continuous_norm)
  have hd := Lp.dense_hasCompactSupport_contDiff (E:=ℝ) (F:=ℂ) (μ:=volume) pt
  intro v
  apply hc.closure_subset
  apply closure_mono _ (hd v)
  rintro u ⟨f,he,fs,fc⟩
  have hf : MemLp f p (volume : Measure ℝ) := fc.continuous.memLp_of_hasCompactSupport fs
  have heq : u = hf.toLp f := Lp.ext (he.trans hf.coeFn_toLp.symm)
  rw [heq]
  exact dominated_bound pt S hS a (T (hf.toLp f)) H hH f fc fs (hT f fc fs) _ (ae_of_all _ fun _ => le_rfl)

theorem raw_bound {p : ℝ≥0∞} [Fact (1≤p)] (pt : p≠⊤) (S : Plane → ℝ) (hS : Continuous S)
    (a : ℝ) (H : PlaneLp p →L[ℂ] PlaneLp p) (hH : RepresentsPlane S H)
    (f : ℝ → ℂ) (fc : ContDiff ℝ ∞ f) (fs : HasCompactSupport f)
    (g : ℝ → ℂ) (hg : AEStronglyMeasurable g volume)
    (hl : ∀ᵐ x, Tendsto (fun n : ℕ => truncLine S a ((n:ℝ)+1)⁻¹ f x) atTop (𝓝 (g x))) :
    MemLp g p volume ∧ eLpNorm g p volume ≤ ENNReal.ofReal (‖H‖*‖(fc.continuous.memLp_of_hasCompactSupport fs (p:=p) (μ:=volume)).toLp f‖) := by
  let v := hg.mk g
  let D := fun n : ℕ => Icc (-(n:ℝ)) n ∩ {x | ‖v x‖ ≤ n}
  let u := fun n => (D n).indicator v
  have vm : Measurable v := hg.measurable_mk
  have hm (n : ℕ) : MeasurableSet (D n) := measurableSet_Icc.inter (measurableSet_le vm.norm measurable_const)
  have hu (n : ℕ) : MemLp (u n) p volume := by
    have hb := memLp_indicator_const (μ:=(volume : Measure ℝ)) p (hm n) (n:ℝ)
      (Or.inr (lt_of_le_of_lt (measure_mono (inter_subset_left (s:=Icc (-(n:ℝ)) n) (t:={x | ‖v x‖ ≤ n}))) isCompact_Icc.measure_lt_top).ne)
    apply hb.of_le ((vm.indicator (hm n)).aestronglyMeasurable)
    filter_upwards with x
    by_cases hx : x ∈ D n
    · simpa [u,hx] using hx.2
    · simp [u,hx]
  have hnorm (n : ℕ) : ∀ᵐ x, ‖((hu n).toLp (u n)) x‖ ≤ ‖g x‖ := by
    filter_upwards [(hu n).coeFn_toLp,hg.ae_eq_mk] with x hx hv
    rw [hx,hv]; by_cases h : x ∈ D n <;> simp [u,h,v]
  have hlim : ∀ᵐ x, Tendsto (fun n => u n x) atTop (𝓝 (g x)) := by
    filter_upwards [hg.ae_eq_mk] with x hx
    apply tendsto_const_nhds.congr'
    obtain ⟨N,hN⟩ := exists_nat_gt (max |x| ‖v x‖)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hle : max |x| ‖v x‖ ≤ n := hN.le.trans (by exact_mod_cast hn)
    have hD : x ∈ D n := ⟨abs_le.mp ((le_max_left _ _).trans hle),(le_max_right _ _).trans hle⟩
    simpa [u,hD,v] using hx
  have hFat := Lp.eLpNorm_lim_le_liminf_eLpNorm (p:=p) (fun n => (hu n).1) g hlim
  have hbound (n : ℕ) := dominated_bound pt S hS a g H hH f fc fs hl _ (hnorm n)
  have hd : eLpNorm g p volume ≤ ENNReal.ofReal (‖H‖*‖(fc.continuous.memLp_of_hasCompactSupport fs (p:=p) (μ:=volume)).toLp f‖) := by
    apply hFat.trans
    apply liminf_le_of_frequently_le'
    apply Eventually.frequently
    filter_upwards with n
    have he := ENNReal.ofReal_le_ofReal (hbound n)
    rwa [Lp.norm_toLp,ENNReal.ofReal_toReal (hu n).2.ne] at he
  exact ⟨⟨hg,hd.trans_lt ENNReal.ofReal_lt_top⟩,hd⟩

theorem hilbert_equality (S : Plane → ℝ) (hS : Continuous S)
    (T : ℝ → LineLp 2 →L[ℂ] LineLp 2) (H : PlaneLp 2 →L[ℂ] PlaneLp 2)
    (hT : ∀ a, RepresentsLine S a (T a)) (hH : RepresentsPlane S H)
    (U : PlaneLp 2 →ₗᵢ[ℂ] FibreLp)
    (diagonal : ∀ F, ∀ᵐ a, U (H F) a = T a (U F a)) :
    sSup (range (fun a => ‖T a‖)) = ‖H‖ := by
  have hub (a : ℝ) := transfer (p:=2) (by norm_num) S hS a (T a) H (hT a) hH
  have hb : BddAbove (range fun a => ‖T a‖) := ⟨‖H‖,fun _ ⟨a,h⟩ => h ▸ hub a⟩
  let M := sSup (range fun a => ‖T a‖)
  have hm (a : ℝ) : ‖T a‖ ≤ M := le_csSup hb (mem_range_self _)
  have hM : 0 ≤ M := (norm_nonneg (T 0)).trans (hm 0)
  apply le_antisymm (csSup_le (range_nonempty _) (fun _ ⟨a,h⟩ => h ▸ hub a))
  apply H.opNorm_le_bound hM
  intro F
  have hn : ‖U (H F)‖ ≤ ‖M • U F‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [diagonal F,Lp.coeFn_smul M (U F)] with a ha hb'
    rw [ha,hb',Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg hM]
    exact ((T a).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hm a) (norm_nonneg _))
  simpa only [U.norm_map,norm_smul,Real.norm_eq_abs,abs_of_nonneg hM] using hn

theorem full :
    (∀ (p : ℝ≥0∞) [Fact (1≤p)], p≠⊤ → ∀ (S : Plane → ℝ), Continuous S → ∀ a
      (H : PlaneLp p →L[ℂ] PlaneLp p), RepresentsPlane S H →
      ∀ (f : ℝ → ℂ) (fc : ContDiff ℝ ∞ f) (fs : HasCompactSupport f)
        (g : ℝ → ℂ), AEStronglyMeasurable g volume →
        (∀ᵐ x, Tendsto (fun n : ℕ => truncLine S a ((n:ℝ)+1)⁻¹ f x) atTop (𝓝 (g x))) →
        MemLp g p volume ∧ eLpNorm g p volume ≤ ENNReal.ofReal (‖H‖*‖(fc.continuous.memLp_of_hasCompactSupport fs (p:=p) (μ:=volume)).toLp f‖)) ∧
    (∀ (p : ℝ≥0∞) [Fact (1≤p)], p≠⊤ → ∀ (S : Plane → ℝ), Continuous S →
      ∀ (T : ℝ → LineLp p →L[ℂ] LineLp p) (H : PlaneLp p →L[ℂ] PlaneLp p),
      (∀ a, RepresentsLine S a (T a)) → RepresentsPlane S H → ∀ a, ‖T a‖ ≤ ‖H‖) ∧
    (∀ (S : Plane → ℝ), Continuous S → ∀ (T : ℝ → LineLp 2 →L[ℂ] LineLp 2)
      (H : PlaneLp 2 →L[ℂ] PlaneLp 2), (∀ a, RepresentsLine S a (T a)) → RepresentsPlane S H →
      ∀ U : PlaneLp 2 →ₗᵢ[ℂ] FibreLp, (∀ F, ∀ᵐ a, U (H F) a = T a (U F a)) →
        sSup (range (fun a => ‖T a‖)) = ‖H‖) := by
  refine ⟨fun _ _ pt S hS a H hH f fc fs g hg hl => raw_bound pt S hS a H hH f fc fs g hg hl,
    fun _ _ pt S hS T H hT hH a => transfer pt S hS a (T a) H (hT a) hH,hilbert_equality⟩

end OMA.S_mo_271513

theorem OMA.solution : type_of% @OMA.S_mo_271513.main := by
  exact OMA.S_mo_271513.full
