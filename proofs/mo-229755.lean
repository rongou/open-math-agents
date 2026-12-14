import OMAStatements.S_mo_229755

/-!
Start with two clusters, each containing two nearby Gaussian centers. Reverse a
three-to-one imbalance inside each cluster and use identical Gaussian noise in
both samples. The resulting positive mixtures are within any prescribed positive
transport distance at every order. An event selecting the two heavily weighted
centers retains a probability gap after smoothing. Gaussian second moments give
exactly unit variance by choosing the cluster spacing.

For the positive result, a Gaussian change of mean has a quadratic
relative-entropy cost. Shift the two Euler chains linearly from their initial
separation to zero, compose these one-step estimates, and use Hoeffding's
lemma on bounded tests. Regularity of finite Borel measures on the real line
then extends the weak-limit estimate to all measurable events. For the sharp
Gaussian case the two densities cross at their midpoint.
-/

noncomputable section
open OMA.S_mo_229755
namespace OMA.S_mo_229755

section
open MeasureTheory

theorem expectation_gap {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f g d : Ω → ℝ) (L : ℝ) (hf : Integrable f P) (hg : Integrable g P)
    (hd : Integrable d P) (h : ∀ᵐ x ∂P, |f x-g x| ≤ L*d x) :
    |(∫ x, f x ∂P) - ∫ x, g x ∂P| ≤ L * ∫ x, d x ∂P := by
  rw [← integral_sub hf hg,← integral_const_mul L]
  exact abs_integral_le_integral_abs.trans
    (integral_mono_ae (hf.sub hg).abs (hd.const_mul L) h)

end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem distance_atoms (a d : ℝ) (hd : 0 ≤ d) (i : Fin 8) :
    |positions a d i - positions a (-d) i| = 2*d := by
  fin_cases i <;> simp [positions,sub_eq_add_neg] <;>
    first | rw [abs_of_nonneg (by linarith)] <;> ring | rw [abs_of_nonpos (by linarith)] <;> ring

end

section
open MeasureTheory ProbabilityTheory Real

theorem harnack_test {E : Type*} [MeasurableSpace E] (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (c : ℝ) (hh : LogHarnack μ ν c)
    (I : E → ℝ) (hm : Measurable I) (hI : ∀ x, I x ∈ Set.Icc (0:ℝ) 1) :
    |(∫ x, I x ∂μ)-(∫ x, I x ∂ν)| ≤ Real.sqrt (c/2) := by
  have hInt : Integrable I μ := Integrable.of_mem_Icc 0 1 hm.aemeasurable (ae_of_all _ hI)
  let s := 4*((∫ x, I x ∂μ)-(∫ x, I x ∂ν))
  let g := fun x => s*(I x - (∫ x, I x ∂ν))
  have hg : Measurable g := (hm.sub_const _).const_mul _
  have hb : ∃ B, ∀ x, |g x| ≤ B := by
    refine ⟨|s| *(1+|(∫ x, I x ∂ν)|),fun x => ?_⟩
    rw [show |g x| = |s| *|I x-(∫ x, I x ∂ν)| from abs_mul _ _]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    calc
      _ ≤ |I x| + |(∫ x, I x ∂ν)| := abs_sub _ _
      _ ≤ _ := by rw [abs_of_nonneg (hI x).1]; linarith [(hI x).2]
  have hu := hh g hg hb
  have hmg := (hasSubgaussianMGF_of_mem_Icc (μ := ν) hm.aemeasurable (ae_of_all _ hI)).mgf_le s
  have hpos := (hasSubgaussianMGF_of_mem_Icc (μ := ν) hm.aemeasurable (ae_of_all _ hI)).integrable_exp_mul s
  rw [mgf] at hmg
  have hgt : 0 < ∫ x, Real.exp (g x) ∂ν := by
    apply (integral_pos_iff_support_of_nonneg (fun x => (Real.exp_pos _).le) hpos).mpr
    simp [Function.support, Real.exp_ne_zero]
  have hlog := Real.log_le_log hgt hmg
  rw [Real.log_exp] at hlog
  have hl : (∫ x, g x ∂μ) = s*((∫ x, I x ∂μ)-(∫ x, I x ∂ν)) := by
    rw [show g = (fun x => s*(I x - (∫ x, I x ∂ν))) from rfl,integral_const_mul,integral_sub hInt (integrable_const _)]
    simp
  rw [hl] at hu
  change Real.log (∫ x, Real.exp (g x) ∂ν) ≤ _ at hlog
  norm_num at hlog
  have hs : ((∫ x, I x ∂μ)-(∫ x, I x ∂ν))^2 ≤ c/2 := by dsimp [s] at *; nlinarith
  exact (Real.le_sqrt (abs_nonneg _) (by nlinarith [sq_nonneg ((∫ x, I x ∂μ)-(∫ x, I x ∂ν))] )).mpr (by simpa only [sq_abs] using hs)

end

section
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

theorem gaussian_event (x : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (A : Set ℝ) :
    (gaussianReal x v).real A = ∫ u in A, gaussianPDFReal x v u := by
  rw [measureReal_def,gaussianReal_apply_eq_integral _ hv,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]

theorem cdf_shift (x m : ℝ) (v : ℝ≥0) :
    (gaussianReal x v).real (Iic m) = (gaussianReal 0 v).real (Iic (m-x)) := by
  have hg := gaussianReal_map_add_const (μ := 0) (v := v) x
  rw [zero_add] at hg
  rw [measureReal_def,← hg,Measure.map_apply (by fun_prop) measurableSet_Iic,measureReal_def]
  congr 2
  ext a
  change a+x ≤ m ↔ a ≤ m-x
  constructor <;> intro h <;> linarith

theorem gaussian_interval (v : ℝ≥0) (hv : v ≠ 0) (a b : ℝ) (hab : a ≤ b) :
    (gaussianReal 0 v).real (Ioc a b) ≤ (b-a) * (Real.sqrt (2*Real.pi*v))⁻¹ := by
  rw [gaussian_event _ hv]
  have hpt (u : ℝ) : gaussianPDFReal 0 v u ≤ (Real.sqrt (2*Real.pi*v))⁻¹ := by
    unfold gaussianPDFReal
    apply mul_le_of_le_one_right (by positivity)
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  calc
    _ ≤ ∫ _ : ℝ in Ioc a b, (Real.sqrt (2*Real.pi*v))⁻¹ :=
      integral_mono (integrable_gaussianPDFReal _ _).restrict (integrableOn_const (hs := by simp)) hpt
    _ = _ := by rw [setIntegral_const,Real.volume_real_Ioc_of_le hab,smul_eq_mul]

theorem gaussian_cross {x y u : ℝ} (v : ℝ≥0) (h : (u-y)^2 ≤ (u-x)^2) :
    gaussianPDFReal x v u ≤ gaussianPDFReal y v u := by
  unfold gaussianPDFReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg h) (by positivity))

theorem gaussian_mid_upper {x y : ℝ} (hxy : x ≤ y) (v : ℝ≥0) (hv : v ≠ 0)
    (A : Set ℝ) (hA : MeasurableSet A) :
    (gaussianReal x v).real A - (gaussianReal y v).real A ≤
      (gaussianReal 0 v).real (Ioc ((x+y)/2-y) ((x+y)/2-x)) := by
  let m := (x+y)/2
  let f := fun u => gaussianPDFReal x v u - gaussianPDFReal y v u
  have hf : Integrable f := (integrable_gaussianPDFReal x v).sub (integrable_gaussianPDFReal y v)
  have hi (A : Set ℝ) (hA : MeasurableSet A) :
      (gaussianReal x v).real A - (gaussianReal y v).real A = ∫ u, A.indicator f u := by
    rw [integral_indicator hA,gaussian_event _ hv,gaussian_event _ hv,
      ← integral_sub (integrable_gaussianPDFReal _ _).restrict (integrable_gaussianPDFReal _ _).restrict]
  have hfront (u : ℝ) (hu : u ≤ m) : 0 ≤ f u := by
    apply sub_nonneg.mpr
    apply gaussian_cross
    dsimp [m] at hu
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ x+y-2*u by linarith)]
  have hback (u : ℝ) (hu : ¬ u ≤ m) : f u ≤ 0 := by
    apply sub_nonpos.mpr
    apply gaussian_cross
    dsimp [m] at hu
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 2*u-(x+y) by linarith)]
  have hmax : (∫ u, A.indicator f u) ≤ ∫ u, (Iic m).indicator f u := by
    apply integral_mono (hf.indicator hA) (hf.indicator measurableSet_Iic)
    intro u
    by_cases h : u ∈ A <;> by_cases h' : u ≤ m <;>
      simp [h,h',Set.indicator] <;> first | exact hfront _ h' | exact hback _ h'
  rw [← hi _ measurableSet_Iic,cdf_shift x m v,cdf_shift y m v] at hmax
  rw [← Iic_sdiff_Iic,measureReal_sdiff (Iic_subset_Iic.mpr (by linarith)) measurableSet_Iic,hi _ hA]
  exact hmax

theorem gaussian_sharp_ordered {x y : ℝ} (hxy : x ≤ y) {v : ℝ≥0} (hv : v ≠ 0) :
    TVBound (gaussianReal x v) (gaussianReal y v)
      ((gaussianReal 0 v).real (Ioc ((x+y)/2-y) ((x+y)/2-x))) := by
  intro A hA
  have hp := gaussian_mid_upper hxy v hv A hA
  have hn := gaussian_mid_upper hxy v hv Aᶜ hA.compl
  rw [probReal_compl_eq_one_sub hA,probReal_compl_eq_one_sub hA] at hn
  exact abs_le.mpr ⟨by linarith,hp⟩

theorem gaussian_lipschitz (x y : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    TVBound (gaussianReal x v) (gaussianReal y v)
      (|x-y| * (Real.sqrt (2*Real.pi*v))⁻¹) := by
  have h (a b : ℝ) (hle : a ≤ b) (A : Set ℝ) (hA : MeasurableSet A) :=
    le_trans (gaussian_sharp_ordered hle hv A hA)
      (gaussian_interval v hv ((a+b)/2-b) ((a+b)/2-a) (by linarith))
  intro A hA
  rcases le_total x y with hl|hl
  · rw [abs_of_nonpos (sub_nonpos.mpr hl)]
    have e := h x y hl A hA
    rwa [show (x+y)/2-x-((x+y)/2-y) = -(x-y) by ring] at e
  · rw [abs_sub_comm ((gaussianReal x v).real A),abs_of_nonneg (sub_nonneg.mpr hl)]
    have e := h y x hl A hA
    rwa [show (y+x)/2-y-((y+x)/2-x) = x-y by ring] at e

end

section
open MeasureTheory ProbabilityTheory Real

theorem kernel_event {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (K : Kernel E F) [IsMarkovKernel K] (μ : Measure E) (A : Set F) (hA : MeasurableSet A) :
    (K ∘ₘ μ).real A = ∫ x, (K x).real A ∂μ := by
  rw [measureReal_def,Measure.bind_apply hA K.aemeasurable,
    ← integral_toReal (K.measurable_coe hA).aemeasurable (ae_of_all _ (fun x => measure_lt_top _ _))]
  rfl

theorem kernel_coupling {E F : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [MeasurableSpace F]
    (K : Kernel E F) [IsMarkovKernel K] (J : Measure (E × E)) [IsProbabilityMeasure J] (C : ℝ)
    (hK : ∀ x y, TVBound (K x) (K y) (C*dist x y))
    (hd : Integrable (fun z : E × E => dist z.1 z.2) J) :
    TVBound (K ∘ₘ J.map Prod.fst) (K ∘ₘ J.map Prod.snd) (C * ∫ z, dist z.1 z.2 ∂J) := by
  intro A hA
  let f := fun x => (K x).real A
  have hm : Measurable f := (K.measurable_coe hA).ennreal_toReal
  have hf : Integrable (fun z : E × E => f z.1) J :=
    (integrable_map_measure hm.aestronglyMeasurable measurable_fst.aemeasurable).mp
      (Kernel.IsMarkovKernel.integrable _ K hA)
  have hg : Integrable (fun z : E × E => f z.2) J :=
    (integrable_map_measure hm.aestronglyMeasurable measurable_snd.aemeasurable).mp
      (Kernel.IsMarkovKernel.integrable _ K hA)
  rw [kernel_event _ _ _ hA,kernel_event _ _ _ hA,integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable]
  exact expectation_gap J _ _ _ C hf hg hd (ae_of_all _ (fun z => hK _ _ A hA))

end

section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

theorem blend_prob {E : Type*} [MeasurableSpace E] (m : Fin 8 → Measure E)
    (hp : ∀ i, IsProbabilityMeasure (m i)) : IsProbabilityMeasure (blend m) := by
  constructor
  simp only [blend,Measure.smul_apply,Measure.finsetSum_apply,fun i => (hp i).measure_univ,smul_eq_mul]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem blend_real {E : Type*} [MeasurableSpace E] (m : Fin 8 → Measure E)
    (hp : ∀ i, IsProbabilityMeasure (m i)) (A : Set E) :
    (blend m).real A = (∑ i, (m i).real A)/8 := by
  letI (i : Fin 8) := hp i
  simp only [measureReal_def,blend,Measure.smul_apply,Measure.finsetSum_apply,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]
  norm_num [div_eq_inv_mul]

theorem blend_integral {E : Type*} [MeasurableSpace E] (m : Fin 8 → Measure E)
    (f : E → ℝ) (hf : ∀ i, Integrable f (m i)) :
    (∫ x, f x ∂blend m) = (∑ i, ∫ x, f x ∂m i)/8 := by
  rw [blend,integral_smul_measure,integral_finsetSum_measure (fun i _ => hf i)]
  norm_num [smul_eq_mul,div_eq_inv_mul]

theorem blend_map {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (m : Fin 8 → Measure E) (f : E → F) (hf : Measurable f) :
    (blend m).map f = blend (fun i => (m i).map f) := by
  ext s hs
  simp [blend,Measure.map_apply hf hs,Measure.finsetSum_apply,Measure.smul_apply]

theorem blend_ac {E : Type*} [MeasurableSpace E] (m : Fin 8 → Measure E)
    (ν : Measure E) (h : ∀ i, m i ≪ ν) : blend m ≪ ν := by
  intro A hA
  simp [blend,Measure.smul_apply,Measure.finsetSum_apply,fun i => h i hA]

theorem ac_blend {E : Type*} [MeasurableSpace E] (m : Fin 8 → Measure E)
    (ν : Measure E) (h : ν ≪ m 0) : ν ≪ blend m := by
  intro A hA
  apply h
  simp [blend,Measure.smul_apply,Measure.finsetSum_apply] at hA
  exact hA 0

theorem cloudy_prob (a d : ℝ) (v : ℝ≥0) : IsProbabilityMeasure (cloudy a d v) :=
  blend_prob _ (fun _ => inferInstance)

theorem cloudy_mean (a d : ℝ) (v : ℝ≥0) :
    (∫ x, x ∂cloudy a d v) = d/2 := by
  rw [cloudy,blend_integral _ (fun x : ℝ => x) (fun i => (memLp_id_gaussianReal (μ := positions a d i) (v := v) 1).integrable (by simp))]
  simp only [integral_id_gaussianReal,Fin.sum_univ_succ]
  simp [positions] <;> ring

theorem shifted_second (x c : ℝ) (v : ℝ≥0) :
    (∫ z, (z-c)^2 ∂gaussianReal x v) = v + (x-c)^2 := by
  have hm : MemLp (fun z : ℝ => z - c) 2 (gaussianReal x v) :=
    (memLp_id_gaussianReal 2).sub (memLp_const _)
  have he := variance_eq_sub hm
  have hv := variance_add_const (measurable_id.aestronglyMeasurable (μ := gaussianReal x v)) (-c)
  have hv' : variance (fun z : ℝ => z-c) (gaussianReal x v) = v := by
    simpa [sub_eq_add_neg] using hv
  have hi : Integrable (fun z => z) (gaussianReal x v) := (memLp_id_gaussianReal 1).integrable (by simp)
  rw [hv',integral_sub hi (integrable_const _),integral_id_gaussianReal] at he
  simp only [integral_const,probReal_univ,one_smul,Pi.pow_apply] at he
  linarith

theorem cloudy_var (a d : ℝ) (v : ℝ≥0) : variance id (cloudy a d v) = a^2+3*d^2/4+v := by
  rw [variance_eq_integral measurable_id.aemeasurable]
  change (∫ x, (x-(∫ u, u ∂cloudy a d v))^2 ∂cloudy a d v) = _
  rw [cloudy_mean,cloudy,blend_integral]
  · simp only [shifted_second,Fin.sum_univ_succ]
    simp [positions] <;> ring
  · intro i
    have h : MemLp (fun x : ℝ => x - d/2) 2 (gaussianReal (positions a d i) v) :=
      (memLp_id_gaussianReal 2).sub (memLp_const _)
    exact h.integrable_sq

end

section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

theorem cloudy_close (a d : ℝ) (hd : 0 ≤ d) (v : ℝ≥0) (p : ℝ≥0∞) :
    wasserstein p (cloudy a d v) (cloudy a (-d) v) ≤ ENNReal.ofReal (2*d) := by
  let X := positions a d
  let Y := positions a (-d)
  let f := fun (i : Fin 8) (u : ℝ) => (u+X i,u+Y i)
  let G := gaussianReal 0 v
  let m := fun i => G.map (f i)
  have hm i : Measurable (f i) := by dsimp [f]; fun_prop
  have hp := blend_prob m (fun i => Measure.isProbabilityMeasure_map (hm i).aemeasurable)
  have marg (g : ℝ × ℝ → ℝ) (hg : Measurable g) (Z : Fin 8 → ℝ)
      (hz : ∀ i u, g (f i u) = u+Z i) :
      (blend m).map g = blend (fun i => gaussianReal (Z i) v) := by
    rw [blend_map _ _ hg]
    congr 1
    funext i
    rw [show m i = G.map (f i) from rfl,Measure.map_map hg (hm i),
      show g ∘ f i = (· + Z i) from funext (hz i)]
    simpa [G] using (gaussianReal_map_add_const (μ := 0) (v := v) (Z i))
  let C : Couplings (cloudy a d v) (cloudy a (-d) v) :=
    ⟨blend m,hp,marg _ measurable_fst X (fun _ _ => rfl),marg _ measurable_snd Y (fun _ _ => rfl)⟩
  have hbound : ∀ᵐ z ∂blend m, ‖z.1-z.2‖ ≤ 2*d := by
    rw [blend,Measure.ae_ennreal_smul_measure_eq (show (8:ℝ≥0∞)⁻¹ ≠ 0 by simp),← Measure.sum_fintype,Measure.ae_sum_iff]
    intro i
    apply (ae_map_iff (hm i).aemeasurable (measurableSet_le (by fun_prop) measurable_const)).mpr
    apply ae_of_all
    intro u
    change |u+X i-(u+Y i)| ≤ _
    rw [show u+X i-(u+Y i)=X i-Y i by ring]
    exact (distance_atoms a d hd i).le
  calc
    _ ≤ eLpNorm (fun z : ℝ × ℝ => z.1-z.2) p C.val := iInf_le _ C
    _ ≤ _ := by simpa [hp.measure_univ] using eLpNorm_le_of_ae_bound (p := p) hbound

noncomputable def noiseVar (d : ℝ) : ℝ≥0 := ⟨(d/8)^2,sq_nonneg _⟩

theorem noise_tail (m d : ℝ) (hd : 0 < d) :
    (gaussianReal m (noiseVar d)).real {z | d/2 ≤ |z-m|} ≤ 1/16 := by
  have h := meas_ge_le_variance_div_sq (memLp_id_gaussianReal (μ := m) (v := noiseVar d) 2)
    (show 0 < d/2 by linarith)
  change gaussianReal m (noiseVar d) {z | d/2 ≤ |z-(∫ x, x ∂gaussianReal m (noiseVar d))|} ≤ _ at h
  rw [integral_id_gaussianReal,variance_id_gaussianReal] at h
  have he : (noiseVar d : ℝ)/(d/2)^2 = 1/16 := by
    change (d/8)^2/(d/2)^2 = _
    field_simp [ne_of_gt hd]; ring
  rw [he] at h
  have hc := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) h
  simpa [measureReal_def] using hc

def positiveBalls (a d : ℝ) : Set ℝ := {z | |z-(a+d)| < d/2 ∨ |z-(-a+d)| < d/2}

theorem balls_meas (a d : ℝ) : MeasurableSet (positiveBalls a d) :=
  (measurableSet_lt (show Measurable (fun z : ℝ => |z-(a+d)|) by fun_prop) measurable_const).union
    (measurableSet_lt (show Measurable (fun z : ℝ => |z-(-a+d)|) by fun_prop) measurable_const)

theorem inside_mass {a d m : ℝ} (hd : 0 < d) (hm : m=a+d ∨ m= -a+d) :
    15/16 ≤ (gaussianReal m (noiseVar d)).real (positiveBalls a d) := by
  have hsub : (positiveBalls a d)ᶜ ⊆ {z | d/2 ≤ |z-m|} := by
    intro z hz
    change ¬ (|z-(a+d)| < d/2 ∨ |z-(-a+d)| < d/2) at hz
    rcases hm with rfl|rfl <;> simp only [Set.mem_setOf_eq] <;> push_neg at hz <;> tauto
  have h := (measureReal_mono (μ := gaussianReal m (noiseVar d)) hsub).trans (noise_tail m d hd)
  rw [probReal_compl_eq_one_sub (balls_meas a d)] at h
  linarith

theorem outside_mass {a d m : ℝ} (hd : 0 < d) (ha : 2*d < a) (hm : m=a-d ∨ m= -a-d) :
    (gaussianReal m (noiseVar d)).real (positiveBalls a d) ≤ 1/16 := by
  apply le_trans _ (noise_tail m d hd)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro z hz
  change d/2 ≤ |z-m|
  change |z-(a+d)| < d/2 ∨ |z-(-a+d)| < d/2 at hz
  by_contra! hh
  rcases hm with rfl|rfl <;> rcases hz with hz|hz <;> rw [abs_lt] at hh hz <;> linarith

theorem cloudy_gap (a d : ℝ) (hd : 0 < d) (ha : 2*d < a) :
    3/8 ≤ (cloudy a d (noiseVar d)).real (positiveBalls a d) -
      (cloudy a (-d) (noiseVar d)).real (positiveBalls a d) := by
  let A := positiveBalls a d
  let F := fun m => (gaussianReal m (noiseVar d)).real A
  have h₁ : 15/16 ≤ F (a+d) := inside_mass hd (Or.inl rfl)
  have h₂ : 15/16 ≤ F (-a+d) := inside_mass hd (Or.inr rfl)
  have h₃ : F (a-d) ≤ 1/16 := outside_mass hd ha (Or.inl rfl)
  have h₄ : F (-a-d) ≤ 1/16 := outside_mass hd ha (Or.inr rfl)
  have e (b : ℝ) : (cloudy a b (noiseVar d)).real A =
      (3*F (a+b)+F (a-b)+3*F (-a+b)+F (-a-b))/8 := by
    rw [cloudy,blend_real _ (fun i => inferInstance)]
    change (∑ i, F (positions a b i))/8 = _
    simp only [Fin.sum_univ_succ]
    simp [positions] <;> ring
  change 3/8 ≤ (cloudy a d (noiseVar d)).real A - (cloudy a (-d) (noiseVar d)).real A
  rw [e,e]
  simp only [sub_neg_eq_add,← sub_eq_add_neg]
  linarith

end

section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

theorem smooth_counter (ε : ℝ) (hε : 0 < ε) :
    ∃ (a d : ℝ) (v : ℝ≥0), 0 < v ∧
      (let μ := cloudy a d v; let ν := cloudy a (-d) v;
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∀ p : ℝ≥0∞, wasserstein p μ ν < ENNReal.ofReal ε) ∧
      μ ≪ volume ∧ volume ≪ μ ∧ ν ≪ volume ∧ volume ≪ ν ∧
      variance id μ = 1 ∧ variance id ν = 1 ∧
      ∃ A : Set ℝ, MeasurableSet A ∧ 3/8 ≤ μ.real A - ν.real A) := by
  let d := min (ε/4) (1/4)
  have hd : 0 < d := lt_min (by linarith) (by norm_num)
  have hu : d ≤ 1/4 := min_le_right _ _
  have hε' : d ≤ ε/4 := min_le_left _ _
  have hs : d^2 ≤ 1/16 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1/4+d by linarith)]
  let a := Real.sqrt (1-3*d^2/4-(d/8)^2)
  have ha₀ : 0 ≤ a := Real.sqrt_nonneg _
  have ha₂ : a^2=1-3*d^2/4-(d/8)^2 := Real.sq_sqrt (by nlinarith)
  have ha : 2*d < a := by
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 2*d+a by linarith)]
  let v := noiseVar d
  have hv : v ≠ 0 := by
    change (⟨(d/8)^2, _⟩ : ℝ≥0) ≠ 0
    exact NNReal.coe_ne_zero.mp (by change (d/8)^2 ≠ 0; positivity)
  have ac₁ (b : ℝ) : cloudy a b v ≪ volume :=
    blend_ac _ _ (fun i => gaussianReal_absolutelyContinuous _ hv)
  have ac₂ (b : ℝ) : volume ≪ cloudy a b v :=
    ac_blend _ _ (gaussianReal_absolutelyContinuous' _ hv)
  refine ⟨a,d,v,pos_iff_ne_zero.mpr hv,cloudy_prob _ _ _,cloudy_prob _ _ _,fun p =>
    lt_of_le_of_lt (cloudy_close a d hd.le v p) ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith)),
    ac₁ _,ac₂ _,ac₁ _,ac₂ _,?_,?_,positiveBalls a d,balls_meas a d,cloudy_gap a d hd ha⟩
  · rw [cloudy_var]
    change a^2+3*d^2/4+(d/8)^2 = 1
    linarith
  · rw [cloudy_var]
    change a^2+3*(-d)^2/4+(d/8)^2=1
    nlinarith

end

section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

theorem bounded_integral {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (f : E → ℝ) (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) : Integrable f μ :=
  (integrable_const B).mono' hf.aestronglyMeasurable (ae_of_all _ hb)

theorem log_mgf_positive {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (g : E → ℝ) (hg : Measurable g) {B : ℝ} (hb : ∀ x, |g x| ≤ B) :
    0 < (∫ x, Real.exp (g x) ∂μ) := by
  have hi := bounded_integral μ _ (Real.measurable_exp.comp hg) (B := Real.exp B) (fun x => by
    change |Real.exp (g x)| ≤ Real.exp B
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hb x)))
  apply (integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) hi).mpr
  simp [Function.support, Real.exp_ne_zero]

theorem tilted_jensen {E : Type*} [MeasurableSpace E] (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (r : E → ℝ) (hr : Integrable r μ)
    (ht : ∀ g : E → ℝ, Measurable g → (∃ B : ℝ, ∀ x, |g x| ≤ B) →
      ∫ x, Real.exp (g x+r x) ∂μ = ∫ x, Real.exp (g x) ∂ν) :
    LogHarnack μ ν (-(∫ x, r x ∂μ)) := by
  intro g hg hb
  obtain ⟨B,hB⟩ := hb
  let Z := ∫ x, Real.exp (g x) ∂ν
  have hZ : 0 < Z := log_mgf_positive ν g hg hB
  let F := fun x => g x+r x-Real.log Z
  have hF : Integrable F μ := ((bounded_integral μ g hg hB).add hr).sub (integrable_const _)
  have hunit : (∫ x, Real.exp (F x) ∂μ) = 1 := by
    simp_rw [F, Real.exp_sub, Real.exp_log hZ, div_eq_mul_inv]
    rw [integral_mul_const,ht g hg ⟨B,hB⟩]
    exact mul_inv_cancel₀ hZ.ne'
  have hi : Integrable (fun x => Real.exp (F x)) μ := Integrable.of_integral_ne_zero (by rw [hunit]; norm_num)
  have hle := integral_mono (hF.add (integrable_const 1)) hi (fun x => Real.add_one_le_exp (F x))
  change (∫ x, F x+1 ∂μ) ≤ _ at hle
  rw [integral_add hF (integrable_const _),hunit] at hle
  simp only [integral_const,probReal_univ,one_smul] at hle
  dsimp only [F] at hle
  rw [integral_sub (f := fun z => g z+r z) (g := fun _ => Real.log Z) ((bounded_integral μ g hg hB).add hr) (integrable_const _),
    integral_add (bounded_integral μ g hg hB) hr,integral_const,probReal_univ,one_smul] at hle
  change (∫ x, g x ∂μ) ≤ Real.log Z + _
  linarith

theorem gaussian_harnack (x y : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    LogHarnack (gaussianReal x v) (gaussianReal y v) ((x-y)^2/(2*v)) := by
  let c := (x-y)^2/(2*v)
  let r := fun z : ℝ => (y-x)/v*(z-x)-c
  have hi : Integrable (fun z : ℝ => z) (gaussianReal x v) :=
    (memLp_id_gaussianReal 1).integrable (by simp)
  have hr : Integrable r (gaussianReal x v) := (((hi.sub (integrable_const _)).const_mul _).sub (integrable_const _))
  have he : (∫ z, r z ∂gaussianReal x v) = -c := by
    dsimp only [r]
    rw [integral_sub (f := fun z => (y-x)/v*(z-x)) (g := fun _ => c) ((hi.sub (integrable_const x)).const_mul _) (integrable_const c),integral_const_mul,
      integral_sub hi (integrable_const _),integral_id_gaussianReal]
    simp
  have hh := tilted_jensen (gaussianReal x v) (gaussianReal y v) r hr
  rw [he,neg_neg] at hh
  apply hh
  intro g _ _
  rw [integral_gaussianReal_eq_integral_smul hv,integral_gaussianReal_eq_integral_smul hv]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  simp only [smul_eq_mul,gaussianPDFReal,mul_assoc,← Real.exp_add]
  congr 2
  dsimp [r,c]
  field_simp [NNReal.coe_ne_zero.mpr hv]
  <;> ring

end

section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

theorem bind_integral {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (K : Kernel E F) [IsMarkovKernel K] (μ : Measure E) [IsProbabilityMeasure μ]
    {g : F → ℝ} (hi : Integrable g (K ∘ₘ μ)) :
    (∫ z, g z ∂(K ∘ₘ μ)) = ∫ x, ∫ z, g z ∂K x ∂μ := by
  rw [Measure.comp_eq_comp_const_apply] at hi ⊢
  exact Kernel.integral_comp hi

theorem kernel_comp_harnack {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (K T : Kernel E F) [IsMarkovKernel K] [IsMarkovKernel T] (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {b c : ℝ}
    (hm : LogHarnack μ ν b) (hk : ∀ x, LogHarnack (K x) (T x) c) :
    LogHarnack (K ∘ₘ μ) (T ∘ₘ ν) (b+c) := by
  intro g hg hB
  obtain ⟨B,hgB⟩ := hB
  let h := fun x => Real.log (∫ z, Real.exp (g z) ∂T x)
  have hem : Measurable (fun z => Real.exp (g z)) := Real.measurable_exp.comp hg
  have hhm : Measurable h := Real.measurable_log.comp hem.stronglyMeasurable.integral_kernel.measurable
  have hexp (x : F) : |Real.exp (g x)| ≤ Real.exp B := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hgB x))
  have hbnd (m : Measure F) [IsProbabilityMeasure m] := bounded_integral m _ hem hexp
  have hhB (x : E) : |h x| ≤ B := by
    have hlow : (∫ _ : F, Real.exp (-B) ∂T x) ≤ ∫ z, Real.exp (g z) ∂T x :=
      integral_mono (integrable_const _) (hbnd _) (fun z => Real.exp_le_exp.mpr (abs_le.mp (hgB z)).1)
    have hupp : (∫ z, Real.exp (g z) ∂T x) ≤ ∫ _ : F, Real.exp B ∂T x :=
      integral_mono (hbnd _) (integrable_const _) (fun z => (le_abs_self _).trans (hexp z))
    simp only [integral_const,probReal_univ,one_smul] at hlow hupp
    have h1 := Real.log_le_log (Real.exp_pos _) hlow
    have h2 := Real.log_le_log (log_mgf_positive _ _ hg hgB) hupp
    rw [Real.log_exp] at h1 h2
    exact abs_le.mpr ⟨h1,h2⟩
  have heq (x : E) : Real.exp (h x) = ∫ z, Real.exp (g z) ∂T x :=
    Real.exp_log (log_mgf_positive _ _ hg hgB)
  have H := hm h hhm ⟨B,hhB⟩
  simp_rw [heq] at H
  rw [bind_integral T ν (hbnd _),bind_integral K μ (bounded_integral _ _ hg hgB)]
  have hi : Integrable (fun x => ∫ z, g z ∂K x) μ := by
    apply bounded_integral μ _ hg.stronglyMeasurable.integral_kernel.measurable (B := B)
    intro x
    apply le_trans abs_integral_le_integral_abs
    have t := integral_mono (bounded_integral (K x) g hg hgB).abs (integrable_const B) (fun z => hgB z)
    simpa using t
  have hhI := bounded_integral μ _ hhm hhB
  have le := integral_mono hi (hhI.add (integrable_const c)) (fun x => hk x g hg ⟨B,hgB⟩)
  change _ ≤ ∫ x, h x+c ∂μ at le
  rw [integral_add hhI (integrable_const c),integral_const,probReal_univ,one_smul] at le
  linarith

end

section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

instance gaussMarkov (b : C(ℝ,ℝ)) (h : ℝ≥0) (u v : ℝ) : IsMarkovKernel (gaussStep b h u v) :=
  ⟨fun _ => inferInstanceAs (IsProbabilityMeasure (gaussianReal _ _))⟩

theorem euler_prob (b : C(ℝ,ℝ)) (h : ℝ≥0) (x : ℝ) (j : ℕ) : IsProbabilityMeasure (euler b h x j) := by
  induction j with
  | zero => exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac x))
  | succ j ih => letI := ih; unfold euler; infer_instance

theorem shift_step (b : C(ℝ,ℝ)) (h : ℝ≥0) (u v : ℝ) (μ : Measure ℝ) :
    ((gaussStep b h 0 0) ∘ₘ μ).map (· + v) = gaussStep b h u v ∘ₘ μ.map (· + u) := by
  ext A hA
  rw [Measure.map_apply (by fun_prop) hA,Measure.bind_apply ((show Measurable (fun z : ℝ => z+v) by fun_prop) hA) (Kernel.aemeasurable _),
    Measure.bind_apply hA (Kernel.aemeasurable _),lintegral_map ((gaussStep b h u v).measurable_coe hA)
      (show Measurable (fun z : ℝ => z+u) by fun_prop)]
  apply lintegral_congr
  intro z
  change gaussianReal (z-0+h*b (z-0)+0) (4*h) ((· + v) ⁻¹' A) =
    gaussianReal (z+u-u+h*b (z+u-u)+v) (4*h) A
  simp only [sub_zero,add_zero,add_sub_cancel_right]
  rw [← Measure.map_apply (show Measurable (fun z : ℝ => z+v) by fun_prop) hA,gaussianReal_map_add_const]

theorem dirac_harnack (x : ℝ) : LogHarnack (Measure.dirac x) (Measure.dirac x) 0 := by
  intro g _ _
  simp

theorem step_cost (b : C(ℝ,ℝ)) (L : ℝ) (hb : ∀ x y, |b x-b y| ≤ L*|x-y|)
    (h : ℝ≥0) (hh : 0 < h) (u v B : ℝ) (hbound : |v-u| + h*(L*|u|) ≤ B) (z : ℝ) :
    LogHarnack (gaussStep b h u v z) (gaussStep b h 0 0 z) (B^2/(8*h)) := by
  let m := z-u+h*b (z-u)+v
  let n := z+h*b z
  have he : m-n = (v-u)+h*(b (z-u)-b z) := by dsimp [m,n]; ring
  have hb' := hb (z-u) z
  rw [show z-u-z = -u by ring,abs_neg] at hb'
  have hle : |m-n| ≤ B := by
    rw [he]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_of_nonneg h.coe_nonneg]
    exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left hb' h.coe_nonneg) _) hbound
  have hp : (m-n)^2 ≤ B^2 := by
    simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) hle 2)
  have hc := div_le_div_of_nonneg_right hp (show 0 ≤ 8*(h:ℝ) by positivity)
  have hv : (4*h : ℝ≥0) ≠ 0 := by positivity
  have H := gaussian_harnack m n (4*h) hv
  simp only [NNReal.coe_mul,NNReal.coe_ofNat,show (2:ℝ)*(4*h)=8*h by ring] at H
  change LogHarnack (gaussianReal m (4*h)) (gaussianReal (z-0+h*b (z-0)+0) (4*h)) _
  simp only [sub_zero,add_zero]
  intro g hg hB
  exact (H g hg hB).trans (add_le_add_right hc _)

theorem path_harnack (b : C(ℝ,ℝ)) (L : ℝ) (hb : ∀ x y, |b x-b y| ≤ L*|x-y|)
    (h : ℝ≥0) (hh : 0 < h) (x y : ℝ) (D : ℕ → ℝ) (h₀ : D 0 = y-x)
    (N : ℕ) (B : ℝ) (hstep : ∀ j < N, |D (j+1)-D j| + h*(L*|D j|) ≤ B) :
    ∀ j ≤ N, LogHarnack ((euler b h x j).map (· + D j)) (euler b h y j)
      (j*(B^2/(8*h))) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [euler,h₀,Measure.map_dirac' (show Measurable (fun z : ℝ => z+(y-x)) by fun_prop),Nat.cast_zero,zero_mul,
      show x+(y-x)=y by ring]
    exact dirac_harnack y
  | succ j ih =>
    intro hj
    haveI := euler_prob b h x j
    haveI := euler_prob b h y j
    haveI : IsProbabilityMeasure ((euler b h x j).map (· + D j)) :=
      Measure.isProbabilityMeasure_map (measurable_id.add_const _).aemeasurable
    have e := kernel_comp_harnack (gaussStep b h (D j) (D (j+1))) (gaussStep b h 0 0) _ _
      (ih (by omega)) (step_cost b L hb h hh _ _ B (hstep j (by omega)))
    rw [euler,euler,shift_step,Nat.cast_succ,add_mul,one_mul]
    exact e

end

section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

theorem grid_harnack (b : C(ℝ,ℝ)) (L : ℝ) (hL : 0 ≤ L)
    (hb : ∀ x y, |b x-b y| ≤ L*|x-y|) (t : ℝ≥0) (ht : 0 < t)
    (x y : ℝ) (N : ℕ) (hN : 0 < N) :
    LogHarnack (euler b (t/N) x N) (euler b (t/N) y N) (((1+t*L)*|y-x|)^2/(8*t)) := by
  let n : ℝ := N
  have hn : 0 < n := by dsimp [n]; exact_mod_cast hN
  let h : ℝ≥0 := t/N
  have hh : 0 < h := by dsimp [h]; positivity
  have he : (h:ℝ) = t/n := by simp [h,n]
  let D := fun j : ℕ => (1-(j:ℝ)/n)*(y-x)
  let B := (1/n+(h:ℝ)*L)*|y-x|
  have h₀ : D 0 = y-x := by simp [D]
  have hx : D N = 0 := by simp [D,show (N:ℝ)/n=1 from div_self hn.ne']
  have hs (j : ℕ) (hj : j < N) : |D (j+1)-D j| + h*(L*|D j|) ≤ B := by
    have hdiff : D (j+1)-D j = -(1/n)*(y-x) := by dsimp [D]; push_cast; ring
    have hj' : (j:ℝ) ≤ n := by dsimp [n]; exact_mod_cast hj.le
    have hlo : 0 ≤ (j:ℝ)/n := by positivity
    have hup : (j:ℝ)/n ≤ 1 := (div_le_one hn).mpr hj'
    have had : |D j| ≤ |y-x| := by
      rw [show |D j|=|1-(j:ℝ)/n| *|y-x| from abs_mul _ _,abs_of_nonneg (by linarith : 0 ≤ 1-(j:ℝ)/n)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    rw [hdiff,abs_mul,abs_neg,abs_of_pos (by positivity : 0 < 1/n)]
    have bound := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left had hL) h.coe_nonneg
    dsimp [B]; linarith only [bound]
  have hg := path_harnack b L hb h hh x y D h₀ N B hs N le_rfl
  have hc : (N:ℝ)*(B^2/(8*(h:ℝ))) = ((1+(t:ℝ)*L)*|y-x|)^2/(8*t) := by
    change n*(B^2/(8*(h:ℝ))) = _
    dsimp [B]; rw [he]
    have ht' : (t:ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr ht.ne'
    field_simp [hn.ne',ht'] <;> ring
  simpa only [hx,add_zero,Measure.map_id',hc] using hg

end

section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

theorem event_from_tests (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (c : ℝ) (hh : ∀ f : C(ℝ,ℝ), (∀ x, f x ∈ Icc 0 1) →
      (∫ x, f x ∂μ) - (∫ x, f x ∂ν) ≤ c) (A : Set ℝ) (hA : MeasurableSet A) :
    μ.real A - ν.real A ≤ c := by
  by_contra! hbad
  let e := (μ.real A - ν.real A-c)/3
  have he : 0 < e := by dsimp [e]; linarith
  have hp := (ENNReal.ofReal_pos.mpr he).ne'
  obtain ⟨F,hFA,hF,hsmall⟩ := hA.exists_isClosed_lt_add (measure_ne_top μ A) hp
  obtain ⟨U,hAU,hU,hlarge⟩ := A.exists_isOpen_lt_add (measure_ne_top ν A) hp
  have small := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (by finiteness)).mpr hsmall
  have large := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (by finiteness)).mpr hlarge
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal he.le] at small large
  change μ.real A < μ.real F + e at small
  change ν.real U < ν.real A + e at large
  have disj : Disjoint Uᶜ F := disjoint_left.mpr (fun x hu hf => hu (hAU (hFA hf)))
  obtain ⟨f,hzero,hone,hI⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl hF disj
  have ii (m : Measure ℝ) [IsProbabilityMeasure m] : Integrable (fun x => f x) m :=
    Integrable.of_mem_Icc 0 1 f.continuous.measurable.aemeasurable (ae_of_all _ hI)
  have hm : μ.real F ≤ ∫ x, f x ∂μ := by
    rw [← integral_indicator_one hF.measurableSet]
    apply integral_mono ((integrable_const (1:ℝ)).indicator hF.measurableSet) (ii μ)
    intro x
    by_cases hx : x ∈ F
    · simp [hx,hone hx]
    · simpa [hx] using (hI x).1
  have hn : (∫ x, f x ∂ν) ≤ ν.real U := by
    rw [← integral_indicator_one hU.measurableSet]
    apply integral_mono (ii ν) ((integrable_const (1:ℝ)).indicator hU.measurableSet)
    intro x
    by_cases hx : x ∈ U
    · simpa [hx] using (hI x).2
    · simp [hx,hzero hx]
  have bound := hh f hI
  dsimp [e] at *; linarith

end

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal

theorem diffusion_tv (b : C(ℝ,ℝ)) (L : ℝ) (hL : 0 ≤ L) (hb : ∀ x y, |b x-b y| ≤ L*|x-y|)
    (t : ℝ≥0) (ht : 0 < t) (x y : ℝ) (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hx : EulerLimit b t x μ) (hy : EulerLimit b t y ν) :
    TVBound μ ν ((1+t*L)*|y-x|/(4*Real.sqrt t)) := by
  let c := ((1+t*L)*|y-x|)^2/(8*t)
  have hc : Real.sqrt (c/2) = (1+t*L)*|y-x|/(4*Real.sqrt t) := by
    have eq : c/2 = ((1+t*L)*|y-x|/(4*Real.sqrt t))^2 := by
      rw [div_pow,mul_pow (4:ℝ) (Real.sqrt t),Real.sq_sqrt t.coe_nonneg]
      dsimp [c]
      field_simp [NNReal.coe_ne_zero.mpr ht.ne'] <;> ring
    rw [eq,Real.sqrt_sq (by positivity)]
  have hbnd (f : C(ℝ,ℝ)) (hI : ∀ u, f u ∈ Icc 0 1) :
      |(∫ z, f z ∂μ) - (∫ z, f z ∂ν)| ≤ Real.sqrt (c/2) := by
    have hf : ∃ B : ℝ, ∀ u, |f u| ≤ B := ⟨1,fun u => by rw [abs_of_nonneg (hI u).1]; exact (hI u).2⟩
    apply le_of_tendsto ((hx f hf).sub (hy f hf)).abs
    apply Filter.Eventually.of_forall
    intro n
    haveI := euler_prob b (t/(n+1 : ℕ)) x (n+1)
    haveI := euler_prob b (t/(n+1 : ℕ)) y (n+1)
    exact harnack_test _ _ c (grid_harnack b L hL hb t ht x y _ (Nat.succ_pos n)) f f.continuous.measurable hI
  intro A hA
  rw [← hc]
  apply abs_le.mpr
  constructor
  · have h := event_from_tests ν μ (Real.sqrt (c/2)) (fun f hI => by
      have ht := (abs_le.mp (hbnd f hI)).1
      linarith) A hA
    linarith
  · exact event_from_tests μ ν _ (fun f hI => (abs_le.mp (hbnd f hI)).2) A hA

end

section
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

theorem gaussian_sup (x y : ℝ) (hxy : x ≤ y) (v : ℝ≥0) (hv : v ≠ 0) :
    let m := (x+y)/2
    let r := (gaussianReal 0 v).real (Ioc (m-y) (m-x))
    TVBound (gaussianReal x v) (gaussianReal y v) r ∧
    (gaussianReal x v).real (Iic m) - (gaussianReal y v).real (Iic m) = r := by
  refine ⟨gaussian_sharp_ordered hxy hv,?_⟩
  rw [cdf_shift x ((x+y)/2) v,cdf_shift y ((x+y)/2) v,← Iic_sdiff_Iic,
    measureReal_sdiff (Iic_subset_Iic.mpr (by linarith)) measurableSet_Iic]

end

section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

theorem w1_kernel {F : Type*} [MeasurableSpace F] (K : Kernel ℝ F) [IsMarkovKernel K]
    (C : ℝ) (hC : 0 < C) (hK : ∀ x y, TVBound (K x) (K y) (C*dist x y))
    (μ ν : Measure ℝ) (A : Set F) (hA : MeasurableSet A) :
    ENNReal.ofReal |(K ∘ₘ μ).real A-(K ∘ₘ ν).real A| ≤ ENNReal.ofReal C * wasserstein 1 μ ν := by
  rw [wasserstein,ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr hC).ne' ENNReal.ofReal_ne_top]
  apply le_iInf
  intro J
  let d := fun z : ℝ × ℝ => z.1-z.2
  haveI := J.property.1
  by_cases hi : Integrable d J.val
  · have hd : Integrable (fun z : ℝ × ℝ => dist z.1 z.2) J.val := hi.norm
    have h := kernel_coupling K J.val C hK hd A hA
    rw [J.property.2.1,J.property.2.2] at h
    apply le_trans (ENNReal.ofReal_le_ofReal h)
    rw [ENNReal.ofReal_mul hC.le,eLpNorm_one_eq_lintegral_enorm]
    have he := ofReal_integral_norm_eq_lintegral_enorm hi
    exact le_of_eq (congrArg (ENNReal.ofReal C * ·) he)
  · have htop : eLpNorm d 1 J.val = ⊤ := by
      by_contra hn
      exact hi (memLp_one_iff_integrable.mp ⟨(show Measurable d by dsimp [d]; fun_prop).aestronglyMeasurable,
        lt_top_iff_ne_top.mpr hn⟩)
    change _ ≤ _ * eLpNorm d 1 J.val
    simp [htop, (ENNReal.ofReal_pos.mpr hC).ne']

end

end OMA.S_mo_229755

open OMA.S_mo_229755

theorem OMA.solution : type_of% @OMA.S_mo_229755.main := by
  refine ⟨smooth_counter,fun K _ C hc h μ ν A hA => w1_kernel K C hc h μ ν A hA,
    fun x y v hv => ⟨gaussian_lipschitz x y hv,fun h => gaussian_sup x y h v hv⟩,?_⟩
  intro b L hL hb t ht x y
  exact ⟨fun N hn => grid_harnack b L hL hb t ht x y N hn,
    fun μ ν _ _ hx hy => diffusion_tv b L hL hb t ht x y μ ν hx hy⟩
