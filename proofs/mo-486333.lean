import OMAStatements.S_mo_486333

-- Problem: multivariate integral equation to find a probability density function
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_486333.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

open MeasureTheory Set OMA.S_mo_486333
open scoped ENNReal

namespace MO486333

lemma simplex_meas : MeasurableSet simplex := by
  unfold simplex
  exact (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_const (measurable_fst.comp measurable_snd)).inter
    ((measurableSet_le measurable_const (measurable_snd.comp measurable_snd)).inter
    (measurableSet_le ((measurable_fst.add (measurable_fst.comp measurable_snd)).add
      (measurable_snd.comp measurable_snd)) measurable_const)))

lemma simplex_bound {p : Point} (hp : p ∈ simplex) : p.1 ≤ 1 := by
  rcases hp with ⟨_, hy, hz, h⟩
  linarith

lemma ae_bound : ∀ᵐ p ∂μ, p.1 ≤ 1 :=
  (ae_restrict_mem simplex_meas).mono fun _ h => simplex_bound h

lemma pull_meas : Measurable (fun z : Point × ℝ => pullback z.2 z.1) := by
  unfold pullback
  fun_prop

lemma j_meas {f : Point → ℝ≥0∞} (hf : Measurable f) (a : ℝ) : Measurable (J a f) := by
  let s : Set (Point × ℝ) := {z | 0 < z.2 ∧ z.2 < z.1.1}
  have hs : MeasurableSet s := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst))
  let k := fun z : Point × ℝ => ENNReal.ofReal ((1-z.2)^(-a)) * f (pullback z.2 z.1)
  have hk : Measurable k := by
    exact (by fun_prop : Measurable (fun z : Point × ℝ => ENNReal.ofReal ((1-z.2)^(-a)))).mul
      (hf.comp pull_meas)
  convert (hk.indicator hs).lintegral_prod_right' (ν := (volume : Measure ℝ)) using 1
  funext p
  unfold J
  rw [← lintegral_indicator measurableSet_Ioo]
  rfl

lemma pull_preimage {t : ℝ} (ht : 0 ≤ t) (h : t < 1) :
    pullback t ⁻¹' simplex = {p : Point | t ≤ p.1} ∩ simplex := by
  ext p
  have hc : 0 < 1-t := by linarith
  change (0 ≤ (p.1-t)/(1-t) ∧ 0 ≤ p.2.1/(1-t) ∧ 0 ≤ p.2.2/(1-t) ∧
    (p.1-t)/(1-t)+p.2.1/(1-t)+p.2.2/(1-t) ≤ 1) ↔
    t ≤ p.1 ∧ 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1+p.2.1+p.2.2 ≤ 1
  rw [← add_div, ← add_div, div_le_iff₀ hc]
  simp only [le_div_iff₀ hc, zero_mul, one_mul]
  constructor <;> intro H <;> obtain ⟨_, _, _⟩ := H <;> grind

lemma pull_map {t : ℝ} (h : t < 1) :
    Measure.map (pullback t) volume =
      ENNReal.ofReal ((1-t)^3) • (volume : Measure Point) := by
  have hc : 0 < 1-t := by linarith
  have hR : (volume : Measure ℝ).IsAddHaarMeasure := by infer_instance
  have hRR : ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure := by
    exact Measure.prod.instIsAddHaarMeasure _ _
  have hV : (volume : Measure Point).IsAddHaarMeasure := by
    change ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))).IsAddHaarMeasure
    exact Measure.prod.instIsAddHaarMeasure _ _
  let b : Point := (-t, 0, 0)
  have he : pullback t = (fun q : Point => (1-t)⁻¹ • q) ∘ (fun p => b+p) := by
    funext p
    ext <;> simp [pullback, b, div_eq_inv_mul, sub_eq_add_neg, add_comm, Prod.smul_mk]
    ring
  rw [he, ← Measure.map_map (by fun_prop) (by fun_prop),
    Measure.IsAddLeftInvariant.map_add_left_eq_self b,
    Measure.map_addHaar_smul _ (inv_ne_zero hc.ne')]
  have hd : Module.finrank ℝ Point = 3 := by simp [Point, Module.finrank_prod]
  rw [hd, inv_pow, inv_inv, abs_of_nonneg (by positivity)]

lemma slice {t : ℝ} (ht : 0 < t) (h : t < 1) {f : Point → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, ({q : Point | t ≤ q.1}.indicator (fun q => f (pullback t q))) p ∂μ) =
      ENNReal.ofReal ((1-t)^3) * ∫⁻ q, f q ∂μ := by
  have hs : MeasurableSet {q : Point | t ≤ q.1} := measurableSet_le measurable_const measurable_fst
  have hm : Measurable (pullback t) := by unfold pullback; fun_prop
  unfold μ
  rw [setLIntegral_indicator hs, ← pull_preimage ht.le h,
    ← lintegral_indicator (hm simplex_meas)]
  have he : (pullback t ⁻¹' simplex).indicator (fun q => f (pullback t q)) =
      fun q => simplex.indicator f (pullback t q) := by
    funext q
    by_cases hq : pullback t q ∈ simplex <;> simp [Set.indicator, hq]
  rw [he, ← lintegral_map (hf.indicator simplex_meas) hm, pull_map h,
    lintegral_smul_measure, lintegral_indicator simplex_meas]
  rfl

lemma transport {F : ℝ → Point → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    (∫⁻ p, ∫⁻ t in Ioo 0 p.1, F t (pullback t p) ∂volume ∂μ) =
      ∫⁻ t in Ioo (0:ℝ) 1, ENNReal.ofReal ((1-t)^3) * ∫⁻ q, F t q ∂μ := by
  classical
  have : SFinite μ := by unfold μ; infer_instance
  let D : Set (Point × ℝ) := {z | z.2 ≤ z.1.1}
  let K := D.indicator (fun z : Point × ℝ => F z.2 (pullback z.2 z.1))
  have hK : Measurable K :=
    (hF.comp (measurable_snd.prodMk pull_meas)).indicator
      (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
  calc
    _ = ∫⁻ p, ∫⁻ t in Ioc (0:ℝ) 1, K (p,t) ∂volume ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_bound] with p hp
      have he : Iic p.1 ∩ Ioc 0 1 = Ioc 0 p.1 := by
        ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioc]; constructor <;> grind
      change _ = ∫⁻ t in Ioc (0:ℝ) 1, (Iic p.1).indicator (fun u => F u (pullback u p)) t
      rw [setLIntegral_indicator measurableSet_Iic, he, restrict_Ioo_eq_restrict_Ioc]
    _ = ∫⁻ t in Ioc (0:ℝ) 1, ∫⁻ p, K (p,t) ∂μ := by
      exact lintegral_lintegral_swap (f := fun p t => K (p,t)) hK.aemeasurable
    _ = _ := by
      rw [← restrict_Ioo_eq_restrict_Ioc]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := (0:ℝ)) (b := 1))] with t ht
      exact slice ht.1 ht.2 (hF.comp (measurable_const.prodMk measurable_id))

lemma j_mass (a : ℝ) {f : Point → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, J a f p ∂μ) =
      (∫⁻ t in Ioo (0:ℝ) 1, ENNReal.ofReal ((1-t)^(3-a))) * ∫⁻ q, f q ∂μ := by
  let F := fun (t : ℝ) (q : Point) => ENNReal.ofReal ((1-t)^(-a)) * f q
  have hF : Measurable (Function.uncurry F) := by
    change Measurable (fun z : ℝ × Point => ENNReal.ofReal ((1-z.1)^(-a)) * f z.2)
    fun_prop
  change (∫⁻ p, ∫⁻ t in Ioo 0 p.1, F t (pullback t p) ∂volume ∂μ) = _
  rw [transport hF, ← lintegral_mul_const _ (by fun_prop : Measurable
    (fun t : ℝ => ENNReal.ofReal ((1-t)^(3-a))))]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := (0:ℝ)) (b := 1))] with t ht
  have ht' : 0 < 1-t := sub_pos.mpr ht.2
  dsimp only [F]
  rw [lintegral_const_mul _ hf, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  rw [show (3:ℝ)-a = 3 + (-a) by ring, Real.rpow_add ht']
  norm_num

lemma mass_three {f : Point → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, J 3 f p ∂μ) = ∫⁻ p, f p ∂μ := by
  rw [j_mass _ hf]
  simp

lemma j_congr {f g : Point → ℝ≥0∞} (h : f =ᵐ[μ] g) (a : ℝ) : J a f =ᵐ[μ] J a g := by
  classical
  obtain ⟨N, hN, hm, hn⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  let d := N.indicator (fun _ : Point => (1 : ℝ≥0∞))
  have hd : Measurable d := measurable_const.indicator hm
  have hdz : ∫⁻ p, d p ∂μ = 0 := by simp [d, lintegral_indicator hm, hn]
  have hJ : ∫⁻ p, J 0 d p ∂μ = 0 := by rw [j_mass _ hd, hdz, mul_zero]
  filter_upwards [(lintegral_eq_zero_iff (j_meas hd 0)).mp hJ] with p hp
  have he : ∫⁻ t in Ioo 0 p.1, d (pullback t p) = 0 := by simpa [J] using hp
  have hm' : Measurable (fun t => d (pullback t p)) :=
    hd.comp (pull_meas.comp (measurable_const.prodMk measurable_id))
  apply lintegral_congr_ae
  filter_upwards [(lintegral_eq_zero_iff hm').mp he] with t ht
  have hnot : pullback t p ∉ N := by
    intro ht'
    simp [d, ht'] at ht
  have hfg : f (pullback t p) = g (pullback t p) := by
    by_contra hne
    exact hnot (hN hne)
  rw [hfg]

lemma mass_seven {f : Point → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, J (7/3) f p ∂μ) = (3/5 : ℝ≥0∞) * ∫⁻ p, f p ∂μ := by
  rw [j_mass _ hf]
  congr 1
  rw [show (3:ℝ)-7/3 = 2/3 by norm_num, restrict_Ioo_eq_restrict_Ioc]
  let k := fun t : ℝ => (1-t)^(2/3 : ℝ)
  have hc : Continuous k := by
    exact (continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr (by norm_num))
  have hi : IntegrableOn k (Ioc 0 1) := hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] k := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with x hx
    exact Real.rpow_nonneg (sub_nonneg.mpr hx.2) _
  change (∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal (k t)) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,
    ← intervalIntegral.integral_of_le zero_le_one]
  dsimp [k]
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^(2/3 : ℝ)) 1,
    integral_rpow (Or.inl (by norm_num))]
  norm_num [ENNReal.ofReal_div_of_pos]

lemma j_add {f g : Point → ℝ≥0∞} (hf : Measurable f) (_hg : Measurable g) (a : ℝ) (p : Point) :
    J a (fun q => f q + g q) p = J a f p + J a g p := by
  have h : Measurable (fun t => ENNReal.ofReal ((1-t)^(-a)) * f (pullback t p)) :=
    (by fun_prop : Measurable (fun t : ℝ => ENNReal.ofReal ((1-t)^(-a)))).mul
      (hf.comp (pull_meas.comp (measurable_const.prodMk measurable_id)))
  simp only [J, mul_add, lintegral_add_left h]

lemma j_const (c : ℝ≥0∞) {f : Point → ℝ≥0∞} (hf : Measurable f) (a : ℝ) (p : Point) :
    J a (fun q => c * f q) p = c * J a f p := by
  unfold J
  simp_rw [mul_left_comm _ c]
  apply lintegral_const_mul
  exact (by fun_prop : Measurable (fun t : ℝ => ENNReal.ofReal ((1-t)^(-a)))).mul
    (hf.comp (pull_meas.comp (measurable_const.prodMk measurable_id)))

lemma density_congr {f g : Point → ℝ≥0∞} (h : f =ᵐ[μ] g) (hf : IsDensity f) : IsDensity g :=
  ⟨hf.1.congr h, (lintegral_congr_ae h).symm.trans hf.2⟩

lemma solution_congr {f f' g g' : Point → ℝ≥0∞} (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g')
    (hs : IsSolution g f) : IsSolution g' f' := by
  refine ⟨density_congr hf hs.1, ?_⟩
  filter_upwards [hf, hg, j_congr hf (7/3), hs.2] with p hp hq hj he
  simpa only [← hp, ← hq, ← hj] using he

lemma explicit_congr {g g' : Point → ℝ≥0∞} (hg : g =ᵐ[μ] g') :
    explicitSolution g =ᵐ[μ] explicitSolution g' := by
  filter_upwards [hg, j_congr hg 3] with p h j
  simp [explicitSolution, h, j]

lemma explicit_meas {g : Point → ℝ≥0∞} (hg : Measurable g) : Measurable (explicitSolution g) :=
  (hg.const_mul _).add ((j_meas hg 3).const_mul _)

lemma coeff_product : (2/3 : ℝ≥0∞) * (3/5) = 2/5 := by
  calc
    _ = ENNReal.ofReal ((2/3 : ℝ) * (3/5)) := by
      rw [ENNReal.ofReal_mul (by norm_num)]
      norm_num [ENNReal.ofReal_div_of_pos]
    _ = _ := by norm_num [ENNReal.ofReal_div_of_pos]

lemma coeff_sum : (3/5 : ℝ≥0∞) + (2/5) = 1 := by
  calc
    _ = ENNReal.ofReal ((3/5 : ℝ) + (2/5)) := by
      rw [ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num [ENNReal.ofReal_div_of_pos]
    _ = _ := by norm_num

lemma compare_solutions {g f v : Point → ℝ≥0∞} (hf : Measurable f) (hv : Measurable v)
    (sf : IsSolution g f) (sv : IsSolution g v) : f ≤ᵐ[μ] v := by
  let d := fun p => f p - v p
  have hd : Measurable d := hf.sub hv
  have hj (p : Point) : J (7/3) f p ≤ J (7/3) d p + J (7/3) v p := by
    rw [← j_add hd hv]
    apply lintegral_mono
    intro t
    apply mul_le_mul_of_nonneg_left _ bot_le
    exact le_tsub_add
  have hle : d ≤ᵐ[μ] fun p => (2/3 : ℝ≥0∞) * J (7/3) d p := by
    filter_upwards [sf.2, sv.2] with p hfp hvp
    apply tsub_le_iff_right.mpr
    calc
      f p = _ := hfp
      _ ≤ (2/3 : ℝ≥0∞) * (J (7/3) d p + J (7/3) v p) + (3/5 : ℝ≥0∞) * g p := by
        gcongr; exact hj p
      _ = _ := by rw [mul_add, add_assoc, ← hvp]
  let m := ∫⁻ p, d p ∂μ
  have hfinite : m ≠ ∞ := by
    have hh : m ≤ ∫⁻ p, f p ∂μ := lintegral_mono fun p => tsub_le_self
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (sf.1.2 ▸ hh)
  have hm : m ≤ (2/5 : ℝ≥0∞) * m := by
    have hh := lintegral_mono_ae hle
    rw [lintegral_const_mul _ (j_meas hd _), mass_seven hd, ← mul_assoc] at hh
    rwa [coeff_product] at hh
  have hzero : m = 0 := by
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num)) hfinite) hm
    rw [ENNReal.toReal_mul] at hh
    norm_num at hh
    rcases (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm (by linarith) ENNReal.toReal_nonneg) with H | H
    · exact H
    · exact (hfinite H).elim
  filter_upwards [(lintegral_eq_zero_iff hd).mp hzero] with p hp
  exact tsub_eq_zero_iff_le.mp hp

lemma existence_of_composition {g : Point → ℝ≥0∞} (hg : Measurable g) (hd : IsDensity g)
    (hc : ∀ p : Point, p.1 ≤ 1 → J (7/3) g p + (2/3 : ℝ≥0∞) * J (7/3) (J 3 g) p = J 3 g p) :
    IsSolution g (explicitSolution g) := by
  refine ⟨⟨(explicit_meas hg).aemeasurable, ?_⟩, ?_⟩
  · unfold explicitSolution
    rw [lintegral_add_left (hg.const_mul _), lintegral_const_mul _ hg,
      lintegral_const_mul _ (j_meas hg 3), mass_three hg, hd.2]
    simpa only [mul_one] using coeff_sum
  · filter_upwards [ae_bound] with p hp
    change _ = (2/3 : ℝ≥0∞) * J (7/3)
      (fun q => (3/5 : ℝ≥0∞)*g q + (2/5 : ℝ≥0∞)*J 3 g q) p + _
    rw [j_add (hg.const_mul _) ((j_meas hg 3).const_mul _),
      j_const _ hg, j_const _ (j_meas hg 3)]
    unfold explicitSolution
    rw [← hc p hp, mul_add, mul_add, ← mul_assoc (2/3 : ℝ≥0∞) (3/5), coeff_product]
    ring

lemma finish (comp : ∀ {g : Point → ℝ≥0∞}, Measurable g → ∀ p : Point, p.1 ≤ 1 →
    J (7/3) g p + (2/3 : ℝ≥0∞) * J (7/3) (J 3 g) p = J 3 g p) :
    ∀ g : Point → ℝ≥0∞, IsDensity g → IsSolution g (explicitSolution g) ∧
      ∀ f : Point → ℝ≥0∞, IsSolution g f → f =ᵐ[μ] explicitSolution g := by
  intro g hd
  let G := hd.1.mk g
  have hG : Measurable G := hd.1.measurable_mk
  have eg : g =ᵐ[μ] G := hd.1.ae_eq_mk
  have ev := explicit_congr eg
  have sG := existence_of_composition hG (density_congr eg hd) (comp hG)
  refine ⟨solution_congr ev.symm eg.symm sG, ?_⟩
  intro f sf
  let F := sf.1.1.mk f
  have hF : Measurable F := sf.1.1.measurable_mk
  have ef : f =ᵐ[μ] F := sf.1.1.ae_eq_mk
  have sF := solution_congr ef eg sf
  have le₁ := compare_solutions hF (explicit_meas hG) sF sG
  have le₂ := compare_solutions (explicit_meas hG) hF sG sF
  exact ef.trans ((le₁.antisymm le₂).trans ev.symm)

end MO486333

open MeasureTheory Set
open scoped ENNReal

namespace MO486333
open OMA.S_mo_486333

private noncomputable def ck (a x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1-x) ^ (-a))

private lemma ck_meas (a : ℝ) : Measurable (ck a) := by
  unfold ck
  fun_prop

private lemma comp_pb_meas (p : Point) : Measurable (fun u ↦ pullback u p) := by
  unfold pullback
  fun_prop

private lemma comp_pb (p : Point) (t s : ℝ) (ht : 0 < 1-t) (hs : 0 < 1-s) :
    pullback s (pullback t p) = pullback (t+(1-t)*s) p := by
  have hu : 0 < 1-(t+(1-t)*s) := by nlinarith [mul_pos ht hs]
  ext <;> dsimp [pullback] <;> field_simp [ht.ne', hs.ne', hu.ne'] <;> ring

private lemma ck_inner (t s : ℝ) (ht : 0 < 1-t) (hs : 0 < 1-s) :
    ck (7/3) t * ck 3 s =
      ENNReal.ofReal (1-t) * (ck (1/3) t * ck 3 (t+(1-t)*s)) := by
  unfold ck
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← ENNReal.ofReal_mul ht.le]
  congr 1
  rw [show 1-(t+(1-t)*s) = (1-t)*(1-s) by ring, Real.mul_rpow ht.le hs.le]
  calc
    _ = (1-t) ^ ((1 : ℝ) + (-(1/3)) + (-3)) * (1-s) ^ (-(3 : ℝ)) := by
      norm_num
    _ = _ := by
      rw [Real.rpow_add ht, Real.rpow_add ht, Real.rpow_one]
      ring

private lemma comp_inner (p : Point) (g : Point → ℝ≥0∞) (hp : p.1 ≤ 1) {t : ℝ}
    (ht : t ∈ Ioo 0 p.1) :
    ck (7/3) t * J 3 g (pullback t p) =
      ∫⁻ u in Ioo t p.1, ck (1/3) t * (ck 3 u * g (pullback u p)) := by
  have hc : 0 < 1-t := by linarith [ht.2]
  let e (s : ℝ) := t+(1-t)*s
  let b := (p.1-t)/(1-t)
  have him : e '' Ioo 0 b = Ioo t p.1 := by
    ext u
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hsb := (lt_div_iff₀ hc).1 hs.2
      constructor <;> dsimp [e]
      · nlinarith [mul_pos hc hs.1]
      · nlinarith
    · intro hu
      refine ⟨(u-t)/(1-t), ⟨div_pos (sub_pos.mpr hu.1) hc, ?_⟩, ?_⟩
      · exact (div_lt_div_iff_of_pos_right hc).2 (sub_lt_sub_right hu.2 _)
      · dsimp [e]
        field_simp [hc.ne']
        <;> ring
  have hj : ∀ s ∈ Ioo 0 b, HasDerivWithinAt e (1-t) (Ioo 0 b) s := by
    intro s _
    simpa [e] using (((hasDerivAt_id s).const_mul (1-t)).const_add t).hasDerivWithinAt
  have hm : MonotoneOn e (Ioo 0 b) := by
    intro x _ y _ hxy
    simpa [e, add_comm] using add_le_add_left (mul_le_mul_of_nonneg_left hxy hc.le) t
  rw [← him, lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioo hj hm]
  change ck (7/3) t * (∫⁻ s in Ioo 0 b, ck 3 s * g (pullback s (pullback t p))) = _
  rw [← lintegral_const_mul' (ck (7/3) t) _ (show ck (7/3) t ≠ ∞ from ENNReal.ofReal_ne_top)]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro s hs
  have hsle : s < 1 := by
    have hsb := (lt_div_iff₀ hc).1 hs.2
    exact ((lt_div_iff₀ hc).2 (by linarith : s*(1-t) < 1-t)).trans_le
      (by rw [div_self hc.ne'])
  dsimp only
  rw [comp_pb p t s hc (by linarith), ← mul_assoc, ck_inner t s hc (by linarith)]
  dsimp [e]
  ac_rfl

private lemma comp_triangle (x : ℝ) (H : ℝ → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ t in Ioo 0 x, ∫⁻ u in Ioo t x, ck (1/3) t * H u) =
      ∫⁻ u in Ioo 0 x, (∫⁻ t in Ioo 0 u, ck (1/3) t) * H u := by
  classical
  let F (t u : ℝ) := if t < u then ck (1/3) t * H u else 0
  have hF : Measurable (Function.uncurry F) := by
    change Measurable (fun z : ℝ × ℝ ↦ if z.1 < z.2 then ck (1/3) z.1 * H z.2 else 0)
    exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (((ck_meas _).comp measurable_fst).mul (hH.comp measurable_snd)) measurable_const
  calc
    _ = ∫⁻ t in Ioo 0 x, ∫⁻ u in Ioo 0 x, F t u := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro t ht
      have he : Ioi t ∩ Ioo 0 x = Ioo t x := by
        ext v
        simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
        exact ⟨fun h ↦ ⟨h.1,h.2.2⟩, fun h ↦ ⟨h.1,ht.1.trans h.1,h.2⟩⟩
      change _ = ∫⁻ u in Ioo 0 x, (Ioi t).indicator (fun u ↦ ck (1/3) t * H u) u
      rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, he]
    _ = ∫⁻ u in Ioo 0 x, ∫⁻ t in Ioo 0 x, F t u := lintegral_lintegral_swap hF.aemeasurable
    _ = _ := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro u hu
      have he : Iio u ∩ Ioo 0 x = Ioo 0 u := by
        ext v
        simp only [mem_inter_iff, mem_Iio, mem_Ioo]
        exact ⟨fun h ↦ ⟨h.2.1,h.1⟩, fun h ↦ ⟨h.2,h.1,h.2.trans hu.2⟩⟩
      change (∫⁻ t in Ioo 0 x, (Iio u).indicator (fun t ↦ ck (1/3) t * H u) t) = _
      rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, he,
        lintegral_mul_const _ (ck_meas _)]

private lemma comp_primitive {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    (∫⁻ t in Ioo 0 u, ck (1/3) t) = ENNReal.ofReal ((3/2)*(1-(1-u)^((2:ℝ)/3))) := by
  let r : ℝ := -(1/3)
  have hc : ContinuousOn (fun t : ℝ ↦ (1-t)^r) (Icc 0 u) := by
    apply (continuous_const.sub continuous_id).continuousOn.rpow_const
    intro t ht
    left
    change 1-t ≠ 0
    linarith [ht.2]
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le).1
    (hc.intervalIntegrable_of_Icc (μ := volume) hu.le)
  have hn : ∀ᵐ t : ℝ ∂volume.restrict (Ioc 0 u), 0 ≤ (1-t)^r := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg (by linarith [ht.2]) _
  change (∫⁻ t in Ioo 0 u, ENNReal.ofReal ((1-t)^r)) = _
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hi hn,
    ← intervalIntegral.integral_of_le hu.le, intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t^r) 1,
    integral_rpow (Or.inl (show -1 < r by norm_num [r])), sub_zero, Real.one_rpow]
  rw [show r+1 = (2:ℝ)/3 by norm_num [r]]
  congr 1
  ring

private lemma comp_coeff {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    ck (7/3) u + (2/3 : ℝ≥0∞) * (∫⁻ t in Ioo 0 u, ck (1/3) t) * ck 3 u = ck 3 u := by
  rw [comp_primitive hu hu']
  have hx : 0 < 1-u := by linarith
  have hq : (1-u)^((2:ℝ)/3) ≤ 1 := Real.rpow_le_one hx.le (by linarith) (by norm_num)
  have hv : 0 ≤ ((3:ℝ)/2)*(1-(1-u)^((2:ℝ)/3)) := by positivity
  have hc : ENNReal.ofReal ((2:ℝ)/3) = (2/3 : ℝ≥0∞) := by norm_num [ENNReal.ofReal_div_of_pos]
  unfold ck
  rw [← hc, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2/3),
    ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hv),
    ← ENNReal.ofReal_add (Real.rpow_nonneg hx.le _) (by positivity)]
  congr 1
  have he : (1-u)^(-((7:ℝ)/3)) = (1-u)^((2:ℝ)/3) * (1-u)^(-(3:ℝ)) := by
    rw [← Real.rpow_add hx]
    norm_num
  rw [he]
  ring

theorem composition {g : Point → ℝ≥0∞} (hg : Measurable g) (p : Point) (hp : p.1 ≤ 1) :
    J (7/3) g p + (2/3 : ℝ≥0∞) * J (7/3) (J 3 g) p = J 3 g p := by
  let G (u : ℝ) := g (pullback u p)
  have hG : Measurable G := hg.comp (comp_pb_meas p)
  have hj : J (7/3) (J 3 g) p =
      ∫⁻ u in Ioo 0 p.1, (∫⁻ t in Ioo 0 u, ck (1/3) t) * (ck 3 u * G u) := by
    calc
      _ = ∫⁻ t in Ioo 0 p.1, ∫⁻ u in Ioo t p.1, ck (1/3) t * (ck 3 u * G u) :=
        setLIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ comp_inner p g hp ht)
      _ = _ := comp_triangle _ _ ((ck_meas _).mul hG)
  rw [hj]
  change (∫⁻ u in Ioo 0 p.1, ck (7/3) u * G u) + _ = ∫⁻ u in Ioo 0 p.1, ck 3 u * G u
  rw [← lintegral_const_mul' (2/3 : ℝ≥0∞) _ (ENNReal.div_ne_top (by norm_num) (by norm_num))]
  rw [← lintegral_add_left (f := fun u ↦ ck (7/3) u * G u) ((ck_meas _).mul hG)]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro u hu
  have he := comp_coeff hu.1 (lt_of_lt_of_le hu.2 hp)
  calc
    _ = (ck (7/3) u + (2/3 : ℝ≥0∞) * (∫⁻ t in Ioo 0 u, ck (1/3) t) * ck 3 u) * G u := by
      rw [add_mul]
      ac_rfl
    _ = _ := by rw [he]

end MO486333

theorem OMA.solution : type_of% @OMA.S_mo_486333.main :=
  MO486333.finish MO486333.composition
