/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @seionwon (upstream commit c14030243e7c064da8da7bd2d7840b7dacf90f94).
Proof from @survexman (PR #231883, commit 1136419085c8b94d8bd9edd9aadcdc2df2a99a2b).
Source: https://github.com/lefttosolve2/open-math-agents/blob/1136419085c8b94d8bd9edd9aadcdc2df2a99a2b/proofs/mo-103755.lean
Changes: added source attribution and removed redundant simp arguments.
-/

import OMAStatements.S_mo_103755
import Mathlib

/-!
# mo-103755: Is this process strictly positive?

Assembled root proof.
* Reduction R1 (merged, reductions/mo-103755.R1.lean): fixed-time positivity via a stopped
  backward Laplace barrier and a squared-Brownian counterexample for returns. Credit: @seionwon.
* q18 (existence of canonical Wiener measure, Levy-Ciesielski construction): from PR #228351.
  Credit: @Cameron-Lyons.
* q19 (stopped Ito identity for the squared Brownian path): from PR #228448.
  Credit: @Cameron-Lyons.
-/

section R1part
/-! Fixed-time positivity by a localized backward Laplace test, and Brownian sign crossings on shrinking intervals. Credit: @seionwon. -/
open Set Filter MeasureTheory ProbabilityTheory OMA.S_mo_103755
open scoped ENNReal NNReal Topology Interval
noncomputable section
namespace OMAR1mo103755


private theorem q0 (T : ℝ≥0) (R : ℝ) (w : Paths) : halt T R w ≤ T :=
  csInf_le (OrderBot.bddBelow _) (Or.inl rfl)

private theorem q1 {T s : ℝ≥0} {R : ℝ} {w : Paths} (h : s<halt T R w) : w s<R := by
  by_contra! hn
  exact h.not_ge (csInf_le (OrderBot.bddBelow _) (Or.inr ⟨h.le.trans (q0 _ _ _),hn⟩))

private theorem q2 {T : ℝ≥0} {R : ℝ} {w : Paths} (h : w ∈ boundedPaths T R) :
    halt T R w = T := by
  apply le_antisymm (q0 _ _ _)
  apply le_csInf ⟨T,Or.inl rfl⟩
  rintro s (rfl | ⟨hs,hw⟩)
  · rfl
  · exact ((h s hs).not_ge hw).elim

private theorem q3 {T a d s x : ℝ} (ha : 0<a) (hd : 0<d) (hs : s≤T) :
    ContDiffAt ℝ 2 (barrier T a d) (s,x) := by
  have h : 0 < d+a*(T-s) := add_pos_of_pos_of_nonneg hd (mul_nonneg ha.le (sub_nonneg.mpr hs))
  unfold barrier
  fun_prop (disch := first | assumption | positivity | exact h.ne')

private theorem q4 {σ : ℝ → ℝ} {T a d s x : ℝ} (ha : 0<a) (hd : 0<d)
    (hs : s≤T) (hx : (σ x)^2 ≤ 2*a*x) : generator σ (barrier T a d) s x ≤ 0 := by
  let v := d+a*(T-s)
  have hv : 0<v := add_pos_of_pos_of_nonneg hd (mul_nonneg ha.le (sub_nonneg.mpr hs))
  have den : HasDerivAt (fun u : ℝ => d+a*(T-u)) (-a) s := by
    apply ((hasDerivAt_const s d).add (((hasDerivAt_const s T).sub (hasDerivAt_id s)).const_mul a)).congr_deriv
    ring
  have dt : HasDerivAt (fun s' => barrier T a d (s',x))
      (barrier T a d (s,x)*(1/v - a*x/v^2)) s := by
    have part := (((hasDerivAt_const s (Real.log d)).sub (den.log hv.ne')).div_const a).sub
      ((hasDerivAt_const s x).div den hv.ne')
    apply part.exp.congr_deriv
    change barrier T a d (s,x) * ((0 - -a/v)/a-(0*v-x*(-a))/v^2) = _
    field_simp [ha.ne',hv.ne']
    ring
  have dx (z : ℝ) : HasDerivAt (fun z' => barrier T a d (s,z'))
      (barrier T a d (s,z)*(-1/v)) z := by
    apply ((hasDerivAt_const z ((Real.log d-Real.log v)/a)).sub
      ((hasDerivAt_id z).div_const v)).exp.congr_deriv
    change barrier T a d (s,z)*(0-1/v) = _
    ring
  have dx' : (fun z => deriv (fun z' => barrier T a d (s,z')) z) =
      fun z => barrier T a d (s,z)*(-1/v) := funext fun z => (dx z).deriv
  unfold generator
  rw [dt.deriv,(dx x).deriv,dx',((dx x).mul_const (-1/v)).deriv]
  have he : 0 ≤ barrier T a d (s,x) := (Real.exp_pos _).le
  have hn := mul_nonpos_of_nonneg_of_nonpos (div_nonneg he (sq_nonneg v))
    (show (σ x)^2/2-a*x ≤ 0 by linarith)
  calc
    _ = barrier T a d (s,x)/v^2*((σ x)^2/2-a*x) := by field_simp [hv.ne']; ring
    _ ≤ 0 := hn

private theorem q5 {q50 : Measure Paths} {σ : ℝ → ℝ} {y R a d : ℝ} {T : ℝ≥0}
    (hsol : solves q50 y σ) (hyR : y<R) (hR : 0<R) (ha : 0<a) (hd : 0<d)
    (hsig : ∀ x ∈ Icc 0 R, (σ x)^2 ≤ 2*a*x) :
    (∫⁻ w, ENNReal.ofReal (terminal T R (barrier T a d) w) ∂q50) ≤
    ENNReal.ofReal (barrier T a d (0,y)) := by
  let F := barrier (T:ℝ) a d
  have hprob := hsol.1
  obtain ⟨ht,hacc,he⟩ := hsol.2.2 T R hyR hR F (fun s hs x _ => q3 ha hd hs.2)
  have neg : accumulated σ F T R ≤ᵐ[q50] 0 := by
    filter_upwards [hsol.2.1] with w hw
    let q := halt T R w
    change (∫ s in (0:ℝ)..(q:ℝ), generator σ F s (w s.toNNReal)) ≤ 0
    apply Eq.trans_le (intervalIntegral.integral_of_le (a:=(0:ℝ)) (b:=(q:ℝ)) (μ:=volume)
      (f:=fun s : ℝ => generator σ F s (w s.toNNReal)) q.2)
    apply integral_nonpos_of_ae
    have hn : ∀ᵐ s : ℝ ∂volume, s ≠ (q:ℝ) := by simp [ae_iff]
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hn] with s hs hne
    have hs' : s.toNNReal < q := by
      simpa only [Real.toNNReal_coe] using (Real.toNNReal_lt_toNNReal_iff_of_nonneg hs.1.le).mpr (lt_of_le_of_ne hs.2 hne)
    have hnon := hw.2 s.toNNReal
    have htop : s ≤ (T:ℝ) := hs.2.trans (by exact_mod_cast q0 T R w)
    exact q4 ha hd htop (hsig _ ⟨hnon,(q1 hs').le⟩)
  have h0 (w : Paths) : halt 0 R w = 0 := le_antisymm (q0 _ _ _) bot_le
  have init : (fun w => terminal 0 R F w - accumulated σ F 0 R w) =ᵐ[q50] fun _ => F (0,y) := by
    filter_upwards [hsol.2.1] with w hw
    simp [terminal,accumulated,h0,hw.1]
  have iden := he 0 bot_le univ MeasurableSet.univ
  simp only [Measure.restrict_univ] at iden
  rw [integral_sub ht hacc,integral_congr_ae init,integral_const,probReal_univ,one_smul] at iden
  rw [← ofReal_integral_eq_lintegral_ofReal ht (ae_of_all _ fun w => (Real.exp_pos _).le)]
  apply ENNReal.ofReal_le_ofReal
  linarith [integral_nonpos_of_ae neg]

/-- A quantitative boundary estimate for paths surviving below the localization ceiling.
The left multiplier is exp(-h/d), and the right side is the initial Laplace barrier. -/
theorem q6 {q50 : Measure Paths} {σ : ℝ → ℝ} {y R a d h : ℝ} {T : ℝ≥0}
    (hsol : solves q50 y σ) (hyR : y<R) (hR : 0<R) (ha : 0<a) (hd : 0<d)
    (hsig : ∀ x ∈ Icc 0 R, (σ x)^2 ≤ 2*a*x) :
    q50 ({w | w T ≤ h} ∩ boundedPaths T R) * ENNReal.ofReal (Real.exp (-h/d)) ≤
      ENNReal.ofReal (barrier T a d (0,y)) := by
  let F := barrier (T:ℝ) a d
  let c := ENNReal.ofReal (Real.exp (-h/d))
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have ht := (hsol.2.2 T R hyR hR F (fun s hs x _ => q3 ha hd hs.2)).1
  have incl : {w | w T≤h} ∩ boundedPaths T R ⊆ {w | c ≤ ENNReal.ofReal (terminal T R F w)} := by
    intro w hw
    have hx : w T ≤ h := hw.1
    apply ENNReal.ofReal_le_ofReal
    simp only [terminal,q2 hw.2,F,barrier,sub_self,mul_zero,add_zero,zero_div,zero_sub]
    exact Real.exp_le_exp.mpr (by rw [neg_div]; exact neg_le_neg (div_le_div_of_nonneg_right hx hd.le))
  have mark := meas_ge_le_lintegral_div (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
    ht.aestronglyMeasurable.aemeasurable) hc (show c ≠ ∞ from ENNReal.ofReal_ne_top)
  exact (ENNReal.mul_le_of_le_div ((measure_mono incl).trans mark)).trans
    (q5 hsol hyR hR ha hd hsig)

private theorem q7 {q50 : Measure Paths} {σ : ℝ → ℝ} {y R : ℝ} {T : ℝ≥0}
    (hsol : solves q50 y σ) (hhold : halfHolder σ) (hy : 0≤y)
    (hyR : y<R) (hT : 0<T) : q50 ({w | w T=0} ∩ boundedPaths T R) = 0 := by
  have hR : 0 < R := lt_of_le_of_lt hy hyR
  obtain ⟨K,hK,hc⟩ := hhold.2 R hR
  let a := K+1
  have ha : 0<a := by unfold a; linarith
  have bound x (hx : x ∈ Icc 0 R) : (σ x)^2 ≤ 2*a*x := by
    have h := hc x hx 0 ⟨le_rfl,hR.le⟩
    rw [hhold.1,sub_zero,sub_zero,abs_of_nonneg hx.1] at h
    unfold a
    nlinarith [mul_nonneg hK hx.1,hx.1]
  have hr (d : ℝ) (hd : 0<d) : q50 ({w | w T=0} ∩ boundedPaths T R) ≤
      ENNReal.ofReal (barrier T a d (0,y)) := by
    let F := barrier (T:ℝ) a d
    have hmeas := (hsol.2.2 T R hyR hR F (fun s hs x _ => q3 ha hd hs.2)).1
    calc
      q50 ({w | w T=0} ∩ boundedPaths T R) ≤ q50 {w | (1:ℝ≥0∞) ≤ ENNReal.ofReal (terminal T R F w)} := by
        apply measure_mono
        intro w hw
        have hhit : w T=0 := hw.1
        simp [terminal,q2 hw.2,hhit,F,barrier]
      _ ≤ ∫⁻ w, ENNReal.ofReal (terminal T R F w) ∂q50 := by
        simpa using meas_ge_le_lintegral_div (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
          hmeas.aestronglyMeasurable.aemeasurable) (by norm_num : (1:ℝ≥0∞) ≠ 0) (by norm_num : (1:ℝ≥0∞) ≠ ∞)
      _ ≤ _ := q5 hsol hyR hR ha hd bound
  have ht : 0 < (T:ℝ) := by exact_mod_cast hT
  have hv : Tendsto (fun d : ℝ => d+a*((T:ℝ)-0)) (𝓝[>] 0) (𝓝 (a*T)) := by
    have hi : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using hi.add_const (a*(T:ℝ))
  have hc0 : Tendsto (fun d : ℝ => Real.log (d+a*((T:ℝ)-0))) (𝓝[>] 0) (𝓝 (Real.log (a*T))) :=
    (Real.continuousAt_log (mul_pos ha ht).ne').tendsto.comp hv
  have hx0 : Tendsto (fun d : ℝ => y/(d+a*((T:ℝ)-0))) (𝓝[>] 0) (𝓝 (y/(a*T))) :=
    tendsto_const_nhds.div hv (mul_pos ha ht).ne'
  have lim : Tendsto (fun d : ℝ => ENNReal.ofReal (barrier T a d (0,y))) (𝓝[>] 0) (𝓝 0) := by
    have hp : 0 < 1/a := one_div_pos.mpr ha
    have id0 : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have pow0 : Tendsto (fun d : ℝ => d^(1/a)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_apply,Function.comp_def,Real.zero_rpow hp.ne'] using ((Real.continuous_rpow_const hp.le).tendsto 0).comp id0
    have hh := pow0.mul (Real.continuous_exp.continuousAt.tendsto.comp ((hc0.neg.div_const a).sub hx0))
    have heq : (fun d : ℝ => d^(1/a)*Real.exp (-Real.log (d+a*((T:ℝ)-0))/a-y/(d+a*((T:ℝ)-0))))
        =ᶠ[𝓝[>] 0] fun d => barrier T a d (0,y) := by
      filter_upwards [self_mem_nhdsWithin] with d hd
      rw [Real.rpow_def_of_pos hd,← Real.exp_add]
      unfold barrier
      congr 1
      ring
    have hz : Tendsto (fun d : ℝ => barrier T a d (0,y)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul] using hh.congr' heq
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hz
  exact le_antisymm (ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun d hd => hr d hd)) bot_le

theorem q8 {q50 : Measure Paths} {σ : ℝ → ℝ} {y : ℝ}
    (hsol : solves q50 y σ) (hhold : halfHolder σ) (hy : 0≤y) (T : ℝ≥0) (hT : 0<T) :
    ∀ᵐ w ∂q50, 0 < w T := by
  have zero : q50 {w | w T=0}=0 := by
    let R (n : ℕ) := y+(n:ℝ)+1
    have cover : {w : Paths | w T=0} ⊆ ⋃ n : ℕ, ({w | w T=0} ∩ boundedPaths T (R n)) := by
      intro w hw
      obtain ⟨M,hM⟩ := (isCompact_Icc (a:=(0:ℝ≥0)) (b:=T)).bddAbove_image w.continuous.continuousOn
      obtain ⟨n,hn⟩ := exists_nat_gt M
      refine mem_iUnion.mpr ⟨n,hw,fun s hs => ?_⟩
      have h := hM (mem_image_of_mem w ⟨bot_le,hs⟩)
      unfold R
      linarith
    apply measure_mono_null cover
    apply measure_iUnion_null
    exact fun n => q7 hsol hhold hy (by unfold R; linarith [Nat.cast_nonneg (α:=ℝ) n]) hT
  have hz : ∀ᵐ w ∂q50, w T ≠ 0 := by simpa only [ae_iff,not_not] using zero
  filter_upwards [hz,hsol.2.1] with w hw hnon
  exact lt_of_le_of_ne (hnon.2 T) hw.symm

private theorem q9 : halfHolder squareCoef := by
  refine ⟨by simp [squareCoef],fun R _ => ⟨4,by norm_num,?_⟩⟩
  intro x hx z hz
  have ax := Real.sq_sqrt hx.1
  have az := Real.sq_sqrt hz.1
  have sx := Real.sqrt_nonneg x
  have sz := Real.sqrt_nonneg z
  unfold squareCoef
  rcases le_total z x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith [mul_nonneg sz (sub_nonneg.mpr (Real.sqrt_le_sqrt h))]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith [mul_nonneg sx (sub_nonneg.mpr (Real.sqrt_le_sqrt h))]

private def q10 : ℝ≥0∞ := gaussianReal 0 1 (Ioo (-3:ℝ) (-2)) * gaussianReal 0 1 (Ioo (0:ℝ) 1)

private theorem q11 : 0 < q10 := by
  have pos (l u : ℝ) (h : l<u) : 0 < gaussianReal 0 1 (Ioo l u) := by
    apply pos_iff_ne_zero.mpr
    intro hzero
    have hn : volume (Ioo l u) = 0 := gaussianReal_absolutelyContinuous' 0 one_ne_zero hzero
    rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at hn
    linarith
  exact ENNReal.mul_pos (pos _ _ (by norm_num)).ne' (pos _ _ (by norm_num)).ne'

private theorem q12 {Ω : Type*} [MeasurableSpace Ω] {q50 : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B q50) :
    q10 ≤ q50 {w | 0 < B 1 w ∧ B 2 w < 0} := by
  let D := fun w => B 2 w - B 1 w
  have hd : IndepFun D (B 1) q50 := by
    simpa only [Function.comp_def,D,one_add_one_eq_two] using (hB.indepFun_shift 1).comp (measurable_pi_apply (1:ℝ≥0))
      (measurable_pi_apply (⟨1,by simp⟩ : Iic (1:ℝ≥0)))
  have hlaw : HasLaw D (gaussianReal 0 1) q50 := by simpa only [D,one_add_one_eq_two] using (hB.shift 1).hasLaw_eval 1
  let A := Ioo (-3:ℝ) (-2)
  let C := Ioo (0:ℝ) 1
  have eqD : q50 (D ⁻¹' A) = gaussianReal 0 1 A :=
    hlaw.measure_eq (p:=fun x => x∈A) measurableSet_Ioo
  have eqC : q50 ((B 1) ⁻¹' C) = gaussianReal 0 1 C :=
    (hB.hasLaw_eval 1).measure_eq (p:=fun x => x∈C) measurableSet_Ioo
  have hid := hd.measure_inter_preimage_eq_mul A C measurableSet_Ioo measurableSet_Ioo
  rw [eqD,eqC] at hid
  apply hid.symm.le.trans
  apply measure_mono
  rintro w ⟨⟨hl,hu⟩,⟨hl',hu'⟩⟩
  exact ⟨hl',by change B 2 w-B 1 w < -2 at hu; change B 1 w < 1 at hu'; linarith⟩

private theorem q13 {W : Measure Paths} (hw : wiener W) (s : ℝ≥0) (hs : 0<s) :
    q10 ≤ W {w | 0<w s ∧ w (s*2)<0} := by
  have h := q12 (hw.toIsPreBrownianReal.smul hs.ne')
  have hs' : (0:ℝ)<s := by exact_mod_cast hs
  have hc := inv_pos.mpr (Real.sqrt_pos.mpr hs')
  apply h.trans (measure_mono ?_)
  rintro w ⟨hp,hn⟩
  simp only [mul_one] at hp
  exact ⟨(mul_pos_iff_of_pos_left hc).mp hp,(lt_of_not_ge (fun h => hn.not_ge (mul_nonneg hc.le h)))⟩

private def q14 (t : ℝ≥0) : Set Paths :=
  ⋃ (s : ℝ≥0) (_ : 0<s ∧ s*2≤t), {w | 0 < w s ∧ w (s*2)<0}

private theorem q15 (t : ℝ≥0) : IsOpen (q14 t) := by
  apply isOpen_iUnion
  intro s
  apply isOpen_iUnion
  intro _
  have h (v : ℝ≥0) : Continuous (fun w : Paths => w v) := continuous_eval_const v
  exact (isOpen_lt (g:=fun w : Paths => w s) continuous_const (h s)).inter
    (isOpen_lt (h (s*2)) continuous_const)

private theorem q16 : Monotone q14 := by
  intro a b hab w hw
  obtain ⟨s,hs⟩ := mem_iUnion.mp hw
  obtain ⟨hm,h⟩ := mem_iUnion.mp hs
  exact mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨⟨hm.1,hm.2.trans hab⟩,h⟩⟩

private theorem q17 {W : Measure Paths} (hw : wiener W) :
    0 < W.map squarePath {w | returnsAtZero w} := by
  let t (n : ℕ) : ℝ≥0 := 1/(n+1:ℝ≥0)
  have timing : Antitone t := by
    intro i j hij
    change 1/((j:ℝ≥0)+1) ≤ 1/((i:ℝ≥0)+1)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hm : ∀ n, q10 ≤ W (q14 (t n)) := by
    intro n
    have ht : 0 < t n := by dsimp [t]; positivity
    let s := t n/2
    have hs : 0 < s := div_pos ht (by norm_num)
    have he : s*2=t n := by dsimp [s]; exact div_mul_cancel₀ _ (by norm_num)
    apply (q13 hw s hs).trans (measure_mono ?_)
    intro w h
    exact mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨⟨hs,he.le⟩,h⟩⟩
  have hfin := hw.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hanti : Antitone (fun n => q14 (t n)) := q16.comp_antitone timing
  have hi := hanti.measure_iInter (μ:=W) (fun n => (q15 _).measurableSet.nullMeasurableSet)
    ⟨0,measure_ne_top W _⟩
  have hz : q10 ≤ W (⋂ n, q14 (t n)) := hi.symm ▸ le_iInf hm
  have hmap : Continuous squarePath := continuous_id.mul continuous_id
  apply q11.trans_le (hz.trans ((measure_mono ?_).trans (Measure.le_map_apply hmap.measurable.aemeasurable _)))
  intro w hw' u hu
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hu
  obtain ⟨s,hs⟩ := mem_iUnion.mp (mem_iInter.mp hw' n)
  obtain ⟨⟨hs,hst⟩,hp,hm⟩ := mem_iUnion.mp hs
  have hs2 : s ≤ s*2 := by simpa using (mul_le_mul_of_nonneg_left (by norm_num : (1:ℝ≥0) ≤ 2) hs.le)
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc' hs2 w.continuous.continuousOn ⟨hm.le,hp.le⟩
  exact ⟨v,hs.trans_le hv.1,hv.2.trans (hst.trans hn.le),by simp [squarePath,he]⟩


/-- Existence of the canonical Wiener law on continuous real paths. -/
def q18 : Prop := ∃ W : Measure Paths, wiener W

/-- The stopped Itô identity for the square of canonical Brownian motion. -/
def q19 : Prop := ∀ W : Measure Paths, wiener W → solves (W.map squarePath) 0 squareCoef

theorem main : q18 → q19 → type_of% @OMA.S_mo_103755.main := by
  intro h1 h2
  obtain ⟨W,hw⟩ := h1
  exact ⟨⟨squareCoef,W.map squarePath,q9,h2 W hw,q17 hw⟩,
    fun _ _ _ hy hhold hsol T hT => q8 hsol hhold hy T hT⟩

end OMAR1mo103755

end

end R1part


/-!
# Existence of canonical Wiener measure on `C(ℝ≥0, ℝ)`

Proves `OMA.R_mo_103755_R1.q18`: there exists a measure `W : Measure Paths` (`Paths = C(ℝ≥0, ℝ)`)
satisfying `wiener W` (i.e. `IsBrownianReal (fun t w => w t) W`).

We construct Brownian motion via the Lévy–Ciesielski Schauder series over an infinite i.i.d.
standard Gaussian product space `Measure.infinitePi (fun _ : ℕ × q49 => gaussianReal 0 1)`,
prove the dyadic covariance identity purely algebraically via the parallelogram law, obtain
almost-sure uniform convergence on every compact interval via the exponential moment bound and
Borel–Cantelli, prove Borel measurability of the path map into `C(ℝ≥0, ℝ)` from pointwise
measurability via the compact-open subbasis, and identify all finite-dimensional distributions
via `Measure.ext_of_charFun`.
-/

namespace MO103755H1Proof

open Set Filter MeasureTheory ProbabilityTheory OMA.S_mo_103755
open scoped ENNReal NNReal Topology

noncomputable section

-- ### 1. Borel measurability into `Paths = C(ℝ≥0, ℝ)` from pointwise measurability

private lemma q20 {α : Type*} [MeasurableSpace α]
    (Φ : α → Paths) (hΦ : ∀ t : ℝ≥0, Measurable (fun a => Φ a t)) :
    Measurable Φ := by
  have hgen : pathMeasurable =
      MeasurableSpace.generateFrom
        (image2 (fun K U ↦ {f : Paths | MapsTo f K U}) {K | IsCompact K} {U | IsOpen U}) :=
    borel_eq_generateFrom_of_subbasis ContinuousMap.compactOpen_eq
  rw [measurable_iff_comap_le, hgen, MeasurableSpace.comap_generateFrom]
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨_, ⟨K, hK, U, hU, rfl⟩, rfl⟩
  have hK' : IsCompact K := hK
  have hU' : IsOpen U := hU
  by_cases hUuniv : U = univ
  · subst hUuniv
    convert MeasurableSet.univ
    ext a
    simp [MapsTo]
  · have hUc_ne : Uᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
      intro h; exact hUuniv (compl_empty_iff.mp h))
    have hUc_closed : IsClosed Uᶜ := hU'.isClosed_compl
    obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense K
    let C : ℕ → Set ℝ := fun n => {x : ℝ | 1 / ((n : ℝ) + 1) ≤ Metric.infDist x Uᶜ}
    let V : ℕ → Set ℝ := fun n => {x : ℝ | 1 / ((n : ℝ) + 1) < Metric.infDist x Uᶜ}
    have hC_closed : ∀ n, IsClosed (C n) := fun n =>
      isClosed_le continuous_const (Metric.continuous_infDist_pt Uᶜ)
    have hV_open : ∀ n, IsOpen (V n) := fun n =>
      isOpen_lt continuous_const (Metric.continuous_infDist_pt Uᶜ)
    have hC_sub_U : ∀ n, C n ⊆ U := by
      intro n x hx
      have hpos : 0 < Metric.infDist x Uᶜ := lt_of_lt_of_le (by positivity) hx
      by_contra hxU
      have hmem : x ∈ Uᶜ := hxU
      have := Metric.infDist_zero_of_mem hmem
      linarith
    have hU_sub_iUnion : U ⊆ ⋃ n : ℕ, V n := by
      intro x hx
      have hpos : 0 < Metric.infDist x Uᶜ :=
        (hUc_closed.notMem_iff_infDist_pos hUc_ne).mp (by simpa using hx)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact mem_iUnion.mpr ⟨n, hn⟩
    have hpre : Φ ⁻¹' {f : Paths | MapsTo f K U} =
        ⋃ n : ℕ, ⋂ t ∈ D, {a : α | Φ a t.val ∈ C n} := by
      ext a
      simp only [mem_preimage, mem_ofPred_eq, mem_iUnion, mem_iInter]
      constructor
      · intro hmaps
        have hcomp : IsCompact (Φ a '' K) := hK'.image (Φ a).continuous
        have hcov : Φ a '' K ⊆ ⋃ n : ℕ, V n :=
          (image_subset_iff.mpr hmaps).trans hU_sub_iUnion
        obtain ⟨F, hF⟩ := hcomp.elim_finite_subcover V hV_open hcov
        let N := F.sup id
        refine ⟨N, fun t _ => ?_⟩
        have hmem : Φ a t.val ∈ ⋃ i ∈ F, V i := hF (mem_image_of_mem (Φ a) t.property)
        simp only [mem_iUnion] at hmem
        obtain ⟨i, hiF, hVi⟩ := hmem
        have hiN : i ≤ N := Finset.le_sup (f := id) hiF
        have hle : (1 : ℝ) / ((N : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := by
          apply one_div_le_one_div_of_le (by positivity)
          have : (i : ℝ) ≤ N := by exact_mod_cast hiN
          linarith
        exact le_trans hle (le_of_lt hVi)
      · rintro ⟨n, hn⟩ t ht
        have hcont : Continuous (fun s : K => Φ a s.val) :=
          (Φ a).continuous.comp continuous_subtype_val
        have hclosed_pre : IsClosed {s : K | Φ a s.val ∈ C n} :=
          (hC_closed n).preimage hcont
        have hsub : D ⊆ {s : K | Φ a s.val ∈ C n} := fun s hs => hn s hs
        have hmem_all : (⟨t, ht⟩ : K) ∈ {s : K | Φ a s.val ∈ C n} := by
          have := hD_dense.closure_eq
          have hcl : closure D ⊆ {s : K | Φ a s.val ∈ C n} :=
            closure_minimal hsub hclosed_pre
          exact hcl (by rw [this]; trivial)
        exact hC_sub_U n hmem_all
    rw [hpre]
    exact MeasurableSet.iUnion fun n =>
      MeasurableSet.biInter hD_cnt fun t _ => (hC_closed n).measurableSet.preimage (hΦ t.val)

-- ### 2. Clamped ramp and Schauder hat functions with algebraic parallelogram covariance

private def q21 (x : ℝ) : ℝ := max 0 (min 1 x)

private lemma q22 : Continuous q21 := by
  unfold q21; fun_prop

private lemma q23 (x : ℝ) : 0 ≤ q21 x := le_max_left _ _
private lemma q24 (x : ℝ) : q21 x ≤ 1 := max_le (by norm_num) (min_le_left _ _)

private lemma q25 {x : ℝ} (hx : x ≤ 0) : q21 x = 0 := by
  unfold q21
  have : min 1 x ≤ 0 := le_trans (min_le_right _ _) hx
  exact max_eq_left this

private lemma q26 {x : ℝ} (hx : 1 ≤ x) : q21 x = 1 := by
  unfold q21
  rw [min_eq_left hx, max_eq_right (by norm_num)]

private lemma q27 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : q21 x = x := by
  unfold q21
  rw [min_eq_right h1, max_eq_right h0]

private lemma q28 {x y : ℝ} (h : x ≤ y) : q21 x ≤ q21 y :=
  max_le_max_left 0 (min_le_min_left 1 h)

private lemma q29 (u : ℝ) :
    q21 u = (q21 (2 * u) + q21 (2 * u - 1)) / 2 := by
  by_cases h0 : u ≤ 0
  · rw [q25 h0, q25 (by linarith), q25 (by linarith)]
    ring
  · by_cases h1 : u ≤ 1 / 2
    · rw [q27 (by linarith) (by linarith),
        q27 (by linarith) (by linarith),
        q25 (by linarith)]
      ring
    · by_cases h2 : u ≤ 1
      · rw [q27 (by linarith) h2,
          q26 (by linarith),
          q27 (by linarith) (by linarith)]
        ring
      · rw [q26 (by linarith),
          q26 (by linarith),
          q26 (by linarith)]
        ring

private lemma q30 (u : ℝ) :
    0 ≤ q21 (2 * u) - q21 (2 * u - 1) ∧
    q21 (2 * u) - q21 (2 * u - 1) ≤ 1 := by
  constructor
  · have := q28 (show 2 * u - 1 ≤ 2 * u by linarith)
    linarith
  · have h1 := q24 (2 * u)
    have h2 := q23 (2 * u - 1)
    linarith

private lemma q31 {u : ℝ} (hu : u ≤ 0) :
    q21 (2 * u) - q21 (2 * u - 1) = 0 := by
  rw [q25 (by linarith), q25 (by linarith), sub_self]

private lemma q32 {u : ℝ} (hu : 1 ≤ u) :
    q21 (2 * u) - q21 (2 * u - 1) = 0 := by
  rw [q26 (by linarith), q26 (by linarith), sub_self]

private def q33 (k j : ℕ) (t : ℝ) : ℝ :=
  q21 ((2 : ℝ) ^ k * t - (j : ℝ))

private def q34 (k j : ℕ) (t : ℝ) : ℝ :=
  (2 * Real.sqrt ((2 : ℝ) ^ k))⁻¹ * (q33 (k + 1) (2 * j) t - q33 (k + 1) (2 * j + 1) t)

private lemma q35 (k j : ℕ) : Continuous (q34 k j) := by
  unfold q34 q33
  exact continuous_const.mul ((q22.comp (by fun_prop)).sub
    (q22.comp (by fun_prop)))

private lemma q36 (k j : ℕ) (t : ℝ) :
    q33 k j t = (q33 (k + 1) (2 * j) t + q33 (k + 1) (2 * j + 1) t) / 2 := by
  unfold q33
  have h1 : (2 : ℝ) ^ (k + 1) * t - ((2 * j : ℕ) : ℝ) = 2 * ((2 : ℝ) ^ k * t - (j : ℝ)) := by
    push_cast; ring
  have h2 : (2 : ℝ) ^ (k + 1) * t - ((2 * j + 1 : ℕ) : ℝ) = 2 * ((2 : ℝ) ^ k * t - (j : ℝ)) - 1 := by
    push_cast; ring
  rw [h1, h2]
  exact q29 _

private lemma q37 (k j : ℕ) (t : ℝ) : 0 ≤ q34 k j t := by
  unfold q34 q33
  have h1 : (2 : ℝ) ^ (k + 1) * t - ((2 * j : ℕ) : ℝ) = 2 * ((2 : ℝ) ^ k * t - (j : ℝ)) := by
    push_cast; ring
  have h2 : (2 : ℝ) ^ (k + 1) * t - ((2 * j + 1 : ℕ) : ℝ) = 2 * ((2 : ℝ) ^ k * t - (j : ℝ)) - 1 := by
    push_cast; ring
  rw [h1, h2]
  exact mul_nonneg (by positivity) (q30 _).1

private lemma q38 (k j : ℕ) (t : ℝ) : q34 k j t ≤ (2 * Real.sqrt ((2 : ℝ) ^ k))⁻¹ := by
  unfold q34 q33
  have h1 : (2 : ℝ) ^ (k + 1) * t - ((2 * j : ℕ) : ℝ) = 2 * ((2 : ℝ) ^ k * t - (j : ℝ)) := by
    push_cast; ring
  have h2 : (2 : ℝ) ^ (k + 1) * t - ((2 * j + 1 : ℕ) : ℝ) = 2 * ((2 : ℝ) ^ k * t - (j : ℝ)) - 1 := by
    push_cast; ring
  rw [h1, h2]
  calc (2 * Real.sqrt ((2 : ℝ) ^ k))⁻¹ * (q21 (2 * ((2 : ℝ) ^ k * t - (j : ℝ))) -
        q21 (2 * ((2 : ℝ) ^ k * t - (j : ℝ)) - 1))
      ≤ (2 * Real.sqrt ((2 : ℝ) ^ k))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (q30 _).2 (by positivity)
    _ = _ := mul_one _

private lemma q39 {k j : ℕ} {t : ℝ} (h : (2 : ℝ) ^ k * t ≤ j) :
    q34 k j t = 0 := by
  unfold q34 q33
  have h1 : (2 : ℝ) ^ (k + 1) * t - ((2 * j : ℕ) : ℝ) = 2 * ((2 : ℝ) ^ k * t - (j : ℝ)) := by
    push_cast; ring
  have h2 : (2 : ℝ) ^ (k + 1) * t - ((2 * j + 1 : ℕ) : ℝ) = 2 * ((2 : ℝ) ^ k * t - (j : ℝ)) - 1 := by
    push_cast; ring
  rw [h1, h2, q31 (by linarith), mul_zero]

private lemma q40 {k j : ℕ} {t : ℝ} (h : (j : ℝ) + 1 ≤ (2 : ℝ) ^ k * t) :
    q34 k j t = 0 := by
  unfold q34 q33
  have h1 : (2 : ℝ) ^ (k + 1) * t - ((2 * j : ℕ) : ℝ) = 2 * ((2 : ℝ) ^ k * t - (j : ℝ)) := by
    push_cast; ring
  have h2 : (2 : ℝ) ^ (k + 1) * t - ((2 * j + 1 : ℕ) : ℝ) = 2 * ((2 : ℝ) ^ k * t - (j : ℝ)) - 1 := by
    push_cast; ring
  rw [h1, h2, q32 (by linarith), mul_zero]

private lemma q41 {k : ℕ} {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) (t : ℝ) :
    q34 k j₁ t = 0 ∨ q34 k j₂ t = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast hlt
    by_cases ht : (2 : ℝ) ^ k * t ≤ (j₂ : ℝ)
    · exact Or.inr (q39 ht)
    · exact Or.inl (q40 (by linarith))
  · have hle : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast hgt
    by_cases ht : (2 : ℝ) ^ k * t ≤ (j₁ : ℝ)
    · exact Or.inl (q39 ht)
    · exact Or.inr (q40 (by linarith))

private lemma q42 (k : ℕ) (c : Fin (2 ^ k) → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hc : ∀ j, |c j| ≤ B) (t : ℝ) :
    |∑ j : Fin (2 ^ k), c j * q34 k j.val t| ≤ B * (2 * Real.sqrt ((2 : ℝ) ^ k))⁻¹ := by
  by_cases hex : ∃ j₀ : Fin (2 ^ k), q34 k j₀.val t ≠ 0
  · rcases hex with ⟨j₀, hj₀⟩
    have hsum : ∑ j : Fin (2 ^ k), c j * q34 k j.val t = c j₀ * q34 k j₀.val t := by
      rw [Finset.sum_eq_single j₀]
      · intro j _ hne
        have hval : j.val ≠ j₀.val := fun h => hne (Fin.ext h)
        rcases q41 (k := k) hval t with h0 | h0
        · rw [h0, mul_zero]
        · exact absurd h0 hj₀
      · intro h; exact absurd (Finset.mem_univ j₀) h
    rw [hsum, abs_mul, abs_of_nonneg (q37 k j₀.val t)]
    exact mul_le_mul (hc j₀) (q38 k j₀.val t) (q37 k j₀.val t) hB
  · push Not at hex
    have hsum : ∑ j : Fin (2 ^ k), c j * q34 k j.val t = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hex j, mul_zero]
    rw [hsum, abs_zero]
    positivity

private lemma q43 (k j : ℕ) (s t : ℝ) :
    ((2 : ℝ) ^ k)⁻¹ * (q33 k j s * q33 k j t) + q34 k j s * q34 k j t =
      ((2 : ℝ) ^ (k + 1))⁻¹ *
        (q33 (k + 1) (2 * j) s * q33 (k + 1) (2 * j) t +
         q33 (k + 1) (2 * j + 1) s * q33 (k + 1) (2 * j + 1) t) := by
  rw [q36 k j s, q36 k j t]
  unfold q34
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hsq : Real.sqrt ((2 : ℝ) ^ k) ^ 2 = (2 : ℝ) ^ k := Real.sq_sqrt h2k.le
  have hne : Real.sqrt ((2 : ℝ) ^ k) ≠ 0 := (Real.sqrt_pos.mpr h2k).ne'
  set a := q33 (k + 1) (2 * j) s
  set b := q33 (k + 1) (2 * j + 1) s
  set c := q33 (k + 1) (2 * j) t
  set d := q33 (k + 1) (2 * j + 1) t
  have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
  rw [hpow]
  field_simp [h2k.ne', hne]
  rw [hsq]
  ring

private def q44 (K : ℕ) (s t : ℝ) : ℝ :=
  q21 s * q21 t +
    ∑ k ∈ Finset.range K, ∑ j : Fin (2 ^ k), q34 k j.val s * q34 k j.val t

private lemma q45 (K : ℕ) (s t : ℝ) :
    q44 K s t =
      ((2 : ℝ) ^ K)⁻¹ * ∑ j ∈ Finset.range (2 ^ K), q33 K j s * q33 K j t := by
  induction K with
  | zero =>
    simp [q44, q33]
  | succ K ih =>
    unfold q44
    rw [Finset.sum_range_succ, ← add_assoc]
    change q44 K s t + _ = _
    rw [ih]
    have hfin : ∑ j : Fin (2 ^ K), q34 K j.val s * q34 K j.val t =
        ∑ j ∈ Finset.range (2 ^ K), q34 K j s * q34 K j t :=
      Fin.sum_univ_eq_sum_range (fun j => q34 K j s * q34 K j t) (2 ^ K)
    rw [hfin, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hterm : ∀ j ∈ Finset.range (2 ^ K),
        ((2 : ℝ) ^ K)⁻¹ * (q33 K j s * q33 K j t) + q34 K j s * q34 K j t =
        ((2 : ℝ) ^ (K + 1))⁻¹ *
          (q33 (K + 1) (2 * j) s * q33 (K + 1) (2 * j) t +
           q33 (K + 1) (2 * j + 1) s * q33 (K + 1) (2 * j + 1) t) :=
      fun j _ => q43 K j s t
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    have hpow : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
    rw [hpow]
    clear ih hfin hterm hpow
    induction (2 ^ K) with
    | zero => simp
    | succ n ihn =>
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ihn, add_assoc]

private lemma q46 (s t : ℝ) :
    Tendsto (fun K => q44 K s t) atTop (𝓝 (min (q21 s) (q21 t))) := by
  wlog hst : s ≤ t generalizing s t
  · have hsymm : ∀ K, q44 K s t = q44 K t s := fun K => by
      unfold q44
      rw [mul_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp_rw [hsymm, min_comm (q21 s) (q21 t)]
    exact this t s (le_of_not_ge hst)
  rw [min_eq_left (q28 hst)]
  by_cases hs0 : s ≤ 0
  · rw [q25 hs0]
    have hzero : ∀ K, q44 K s t = 0 := fun K => by
      rw [q45]
      have : ∑ j ∈ Finset.range (2 ^ K), q33 K j s * q33 K j t = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        have hle : (2 : ℝ) ^ K * s - (j : ℝ) ≤ 0 := by
          have h1 : (2 : ℝ) ^ K * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hs0
          have h2 : (0 : ℝ) ≤ j := by positivity
          linarith
        simp [q33, q25 hle]
      rw [this, mul_zero]
    simp_rw [hzero]
    exact tendsto_const_nhds
  · by_cases hs1 : 1 ≤ s
    · rw [q26 hs1]
      have hone : ∀ K, q44 K s t = 1 := fun K => by
        rw [q45]
        have : ∑ j ∈ Finset.range (2 ^ K), q33 K j s * q33 K j t = (2 : ℝ) ^ K := by
          have h1 : ∀ j ∈ Finset.range (2 ^ K), q33 K j s * q33 K j t = 1 := by
            intro j hj
            have hjlt : j + 1 ≤ 2 ^ K := Finset.mem_range.mp hj
            have hjr : (j : ℝ) + 1 ≤ (2 : ℝ) ^ K := by exact_mod_cast hjlt
            have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
            have hsj : 1 ≤ (2 : ℝ) ^ K * s - (j : ℝ) := by nlinarith
            have htj : 1 ≤ (2 : ℝ) ^ K * t - (j : ℝ) := by nlinarith
            simp [q33, q26 hsj, q26 htj]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          push_cast; rfl
        rw [this, inv_mul_cancel₀ (by positivity)]
      simp_rw [hone]
      exact tendsto_const_nhds
    · have hs_mem : 0 ≤ s ∧ s ≤ 1 := ⟨by linarith, by linarith⟩
      rw [q27 hs_mem.1 hs_mem.2]
      have hbound : ∀ K : ℕ, |q44 K s t - s| ≤ ((2 : ℝ)⁻¹) ^ K := by
        intro K
        rw [q45]
        set q := ⌊(2 : ℝ) ^ K * s⌋₊
        have hq_le_real : (q : ℝ) ≤ (2 : ℝ) ^ K * s :=
          Nat.floor_le (mul_nonneg (by positivity) hs_mem.1)
        have hq_lt_real : (2 : ℝ) ^ K * s < (q : ℝ) + 1 := Nat.lt_floor_add_one _
        have hq_lt : q < 2 ^ K := by
          have hlt : (2 : ℝ) ^ K * s < (2 : ℝ) ^ K := by
            have : s < 1 := lt_of_not_ge hs1
            nlinarith [show (0 : ℝ) < (2 : ℝ) ^ K by positivity]
          have : (q : ℝ) < (2 : ℝ) ^ K := lt_of_le_of_lt hq_le_real hlt
          exact_mod_cast this
        have hlower : (q : ℝ) ≤ ∑ j ∈ Finset.range (2 ^ K), q33 K j s * q33 K j t := by
          calc (q : ℝ) = ∑ j ∈ Finset.range q, (1 : ℝ) := by simp
            _ = ∑ j ∈ Finset.range q, q33 K j s * q33 K j t := by
                apply Finset.sum_congr rfl
                intro j hj
                have hjr : (j : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj)
                have hsj : 1 ≤ (2 : ℝ) ^ K * s - (j : ℝ) := by linarith
                have htj : 1 ≤ (2 : ℝ) ^ K * t - (j : ℝ) := by
                  have : (2 : ℝ) ^ K * s ≤ (2 : ℝ) ^ K * t :=
                    mul_le_mul_of_nonneg_left hst (by positivity)
                  linarith
                simp [q33, q26 hsj, q26 htj]
            _ ≤ ∑ j ∈ Finset.range (2 ^ K), q33 K j s * q33 K j t := by
                apply Finset.sum_le_sum_of_subset_of_nonneg
                · exact Finset.range_mono hq_lt.le
                · intro j _ _
                  exact mul_nonneg (q23 _) (q23 _)
        have hupper : ∑ j ∈ Finset.range (2 ^ K), q33 K j s * q33 K j t ≤ (q : ℝ) + 1 := by
          have hsub : ∑ j ∈ Finset.range (2 ^ K), q33 K j s * q33 K j t =
              ∑ j ∈ Finset.range (q + 1), q33 K j s * q33 K j t := by
            symm
            apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hq_lt))
            intro j _ hjnot
            have hge : q + 1 ≤ j := by simpa [Finset.mem_range] using hjnot
            have hger : (q : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hge
            have hsj : (2 : ℝ) ^ K * s - (j : ℝ) ≤ 0 := by linarith
            simp [q33, q25 hsj]
          rw [hsub]
          calc ∑ j ∈ Finset.range (q + 1), q33 K j s * q33 K j t
              ≤ ∑ _j ∈ Finset.range (q + 1), (1 : ℝ) := by
                apply Finset.sum_le_sum
                intro j _
                calc q33 K j s * q33 K j t ≤ 1 * 1 :=
                      mul_le_mul (q24 _) (q24 _)
                        (q23 _) (by norm_num)
                  _ = 1 := mul_one 1
            _ = (q : ℝ) + 1 := by simp
        have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
        rw [inv_pow]
        rw [abs_le]
        constructor
        · have h1 : ((2 : ℝ) ^ K)⁻¹ * (q : ℝ) ≤
              ((2 : ℝ) ^ K)⁻¹ * ∑ j ∈ Finset.range (2 ^ K), q33 K j s * q33 K j t :=
            mul_le_mul_of_nonneg_left hlower (by positivity)
          have h2 : s - ((2 : ℝ) ^ K)⁻¹ < ((2 : ℝ) ^ K)⁻¹ * (q : ℝ) := by
            have := mul_lt_mul_of_pos_left hq_lt_real (inv_pos.mpr h2k_pos)
            rw [inv_mul_cancel_left₀ h2k_pos.ne', mul_add, mul_one] at this
            linarith
          linarith
        · have h1 : ((2 : ℝ) ^ K)⁻¹ * ∑ j ∈ Finset.range (2 ^ K), q33 K j s * q33 K j t ≤
              ((2 : ℝ) ^ K)⁻¹ * ((q : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hupper (by positivity)
          have h2 : ((2 : ℝ) ^ K)⁻¹ * ((q : ℝ) + 1) ≤ s + ((2 : ℝ) ^ K)⁻¹ := by
            have := mul_le_mul_of_nonneg_left hq_le_real (inv_nonneg.mpr h2k_pos.le)
            rw [inv_mul_cancel_left₀ h2k_pos.ne'] at this
            rw [mul_add, mul_one]
            linarith
          linarith
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun K => norm_nonneg _) (fun K => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num))
      simpa [Real.norm_eq_abs] using hbound K

private lemma q47 (M : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M) :
    ∑ m ∈ Finset.range M, q21 (x - (m : ℝ)) = x := by
  induction M generalizing x with
  | zero =>
    have hx0' : x = 0 := by
      have h0 : ((0 : ℕ) : ℝ) = 0 := Nat.cast_zero
      linarith
    rw [hx0', Finset.range_zero, Finset.sum_empty]
  | succ M ih =>
    rw [Finset.sum_range_succ]
    by_cases hle : x ≤ M
    · rw [ih hx0 hle, q25 (by linarith), add_zero]
    · have hMlt : (M : ℝ) ≤ x := le_of_not_ge hle
      have hprev : ∑ m ∈ Finset.range M, q21 (x - (m : ℝ)) = (M : ℝ) := by
        have h1 : ∀ m ∈ Finset.range M, q21 (x - (m : ℝ)) = 1 := by
          intro m hm
          have hmr : (m : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_range.mp hm)
          exact q26 (by linarith)
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hlast : q21 (x - (M : ℝ)) = x - (M : ℝ) := by
        apply q27 (by linarith)
        have : x ≤ (M : ℝ) + 1 := by push_cast at hxM; linarith
        linarith
      rw [hprev, hlast]
      ring

private lemma q48 (M : ℕ) {s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hsM : s ≤ M) (htM : t ≤ M) :
    ∑ m ∈ Finset.range M, min (q21 (s - (m : ℝ))) (q21 (t - (m : ℝ))) = min s t := by
  wlog hst : s ≤ t generalizing s t
  · rw [min_comm s t]
    have hswap : ∑ m ∈ Finset.range M, min (q21 (s - (m : ℝ))) (q21 (t - (m : ℝ))) =
        ∑ m ∈ Finset.range M, min (q21 (t - (m : ℝ))) (q21 (s - (m : ℝ))) :=
      Finset.sum_congr rfl fun m _ => min_comm _ _
    rw [hswap]
    exact this ht0 hs0 htM hsM (le_of_not_ge hst)
  rw [min_eq_left hst]
  have heq : ∀ m ∈ Finset.range M,
      min (q21 (s - (m : ℝ))) (q21 (t - (m : ℝ))) = q21 (s - (m : ℝ)) :=
    fun m _ => min_eq_left (q28 (by linarith))
  rw [Finset.sum_congr rfl heq]
  exact q47 M hs0 hsM

-- ### 3. Product Gaussian probability space, exponential tail bound, and Borel–Cantelli

private abbrev q49 := Option (Σ k : ℕ, Fin (2 ^ k))
private abbrev Ω := (ℕ × q49) → ℝ

private def q50 : Measure Ω :=
  Measure.infinitePi (fun _ : ℕ × q49 => gaussianReal 0 1)

private instance : IsProbabilityMeasure q50 := by
  unfold q50; infer_instance

private lemma q51 (q : ℕ × q49) :
    HasLaw (fun ω : Ω => ω q) (gaussianReal 0 1) q50 := by
  refine ⟨(measurable_pi_apply q).aemeasurable, ?_⟩
  exact (measurePreserving_eval_infinitePi
    (fun _ : ℕ × q49 => gaussianReal 0 1) q).map_eq

private lemma q52 : iIndepFun (fun q (ω : Ω) => ω q) q50 :=
  iIndepFun_infinitePi (P := fun _ : ℕ × q49 => gaussianReal 0 1)
    (X := fun _ x => x) (fun _ => measurable_id)

private lemma q53 (r : ℝ) :
    gaussianReal 0 1 {x : ℝ | r ≤ x} ≤ ENNReal.ofReal (Real.exp (2 - 2 * r)) := by
  have hint : Integrable (fun x : ℝ => Real.exp (2 * x)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal 2
  have hmgf : ∫ x : ℝ, Real.exp (2 * x) ∂gaussianReal 0 1 = Real.exp 2 := by
    have h := congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))) 2
    simp only [mgf, id_eq, zero_mul, zero_add, NNReal.coe_one, one_mul] at h
    convert h using 2
    norm_num
  have hle : ENNReal.ofReal (Real.exp (2 * r)) * gaussianReal 0 1 {x : ℝ | r ≤ x} ≤
      ENNReal.ofReal (Real.exp 2) := by
    calc ENNReal.ofReal (Real.exp (2 * r)) * gaussianReal 0 1 {x : ℝ | r ≤ x}
        ≤ ENNReal.ofReal (Real.exp (2 * r)) *
            gaussianReal 0 1 {x : ℝ | ENNReal.ofReal (Real.exp (2 * r)) ≤
              ENNReal.ofReal (Real.exp (2 * x))} := by
          gcongr
          intro hx
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (2 * x)) ∂gaussianReal 0 1 :=
          mul_meas_ge_le_lintegral₀ (by fun_prop) _
      _ = ENNReal.ofReal (∫ x, Real.exp (2 * x) ∂gaussianReal 0 1) :=
          (ofReal_integral_eq_lintegral_ofReal hint
            (ae_of_all _ fun x => (Real.exp_pos _).le)).symm
      _ = ENNReal.ofReal (Real.exp 2) := by rw [hmgf]
  have hc0 : ENNReal.ofReal (Real.exp (2 * r)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hc_top : ENNReal.ofReal (Real.exp (2 * r)) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [← ENNReal.mul_le_mul_iff_right hc0 hc_top]
  refine hle.trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))

private lemma q54 (r : ℝ) :
    gaussianReal 0 1 {x : ℝ | r ≤ |x|} ≤ ENNReal.ofReal (2 * Real.exp (2 - 2 * r)) := by
  have hsub : {x : ℝ | r ≤ |x|} ⊆ {x : ℝ | r ≤ x} ∪ {x : ℝ | r ≤ -x} := by
    intro x hx
    rcases le_or_gt 0 x with h0 | h0
    · exact Or.inl (by simpa [abs_of_nonneg h0] using hx)
    · exact Or.inr (by simpa [abs_of_neg h0] using hx)
  have hneg : gaussianReal 0 1 {x : ℝ | r ≤ -x} = gaussianReal 0 1 {x : ℝ | r ≤ x} := by
    have hmap : (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
      simpa using (gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0)))
    have hpre : {x : ℝ | r ≤ -x} = Neg.neg ⁻¹' Ici r := rfl
    have hici : {x : ℝ | r ≤ x} = Ici r := rfl
    rw [hpre, hici, ← Measure.map_apply measurable_neg measurableSet_Ici, hmap]
  calc gaussianReal 0 1 {x : ℝ | r ≤ |x|}
      ≤ gaussianReal 0 1 ({x : ℝ | r ≤ x} ∪ {x : ℝ | r ≤ -x}) := measure_mono hsub
    _ ≤ gaussianReal 0 1 {x : ℝ | r ≤ x} + gaussianReal 0 1 {x : ℝ | r ≤ -x} :=
        measure_union_le _ _
    _ = gaussianReal 0 1 {x : ℝ | r ≤ x} + gaussianReal 0 1 {x : ℝ | r ≤ x} := by rw [hneg]
    _ ≤ ENNReal.ofReal (Real.exp (2 - 2 * r)) + ENNReal.ofReal (Real.exp (2 - 2 * r)) :=
        add_le_add (q53 r) (q53 r)
    _ = ENNReal.ofReal (2 * Real.exp (2 - 2 * r)) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ← two_mul]

private def q55 (m k : ℕ) : Set Ω :=
  ⋃ j : Fin (2 ^ k), {ω : Ω | (k : ℝ) + 1 ≤ |ω (m, (some ⟨k, j⟩ : q49))|}

private lemma q56 (m k : ℕ) : MeasurableSet (q55 m k) :=
  MeasurableSet.iUnion fun j =>
    measurableSet_le measurable_const (measurable_pi_apply (m, (some ⟨k, j⟩ : q49))).abs

private lemma q57 (m k : ℕ) :
    q50 (q55 m k) ≤ ENNReal.ofReal (2 * (2 / Real.exp 2) ^ k) := by
  have h1 : q50 (q55 m k) ≤ ∑ j : Fin (2 ^ k), q50 {ω : Ω | (k : ℝ) + 1 ≤ |ω (m, (some ⟨k, j⟩ : q49))|} :=
    measure_iUnion_fintype_le q50 _
  have h2 : ∀ j : Fin (2 ^ k),
      q50 {ω : Ω | (k : ℝ) + 1 ≤ |ω (m, (some ⟨k, j⟩ : q49))|} ≤
        ENNReal.ofReal (2 * Real.exp (2 - 2 * ((k : ℝ) + 1))) := by
    intro j
    have hlaw := (q51 (m, (some ⟨k, j⟩ : q49))).map_eq
    have hpre : {ω : Ω | (k : ℝ) + 1 ≤ |ω (m, (some ⟨k, j⟩ : q49))|} =
        (fun ω : Ω => ω (m, (some ⟨k, j⟩ : q49))) ⁻¹' {x : ℝ | (k : ℝ) + 1 ≤ |x|} := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply _)
      (measurableSet_le measurable_const measurable_abs), hlaw]
    exact q54 ((k : ℝ) + 1)
  refine h1.trans ((Finset.sum_le_sum fun j _ => h2 j).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show ((2 ^ k : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ k) by
    rw [ENNReal.ofReal_pow (by norm_num)]; norm_cast]
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hexp : Real.exp (2 - 2 * ((k : ℝ) + 1)) = (Real.exp 2)⁻¹ ^ k := by
    rw [show (2 : ℝ) - 2 * ((k : ℝ) + 1) = -((k : ℝ) * 2) by ring,
      Real.exp_neg, Real.exp_nat_mul, inv_pow]
  rw [hexp, div_pow, div_eq_mul_inv, inv_pow]
  ring_nf
  rfl

private def q58 : Set Ω :=
  ⋂ m : ℕ, ⋃ N : ℕ, ⋂ k : ℕ, ⋂ (_ : N ≤ k), (q55 m k)ᶜ

private lemma q59 : MeasurableSet q58 :=
  MeasurableSet.iInter fun m => MeasurableSet.iUnion fun _N =>
    MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => (q56 m k).compl

private lemma q60 : ∀ᵐ ω ∂q50, ω ∈ q58 := by
  have hratio_lt : 2 / Real.exp 2 < 1 := by
    have he1 : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have he2 : (4 : ℝ) < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    rw [div_lt_one (Real.exp_pos 2)]
    linarith
  have hratio_nonneg : (0 : ℝ) ≤ 2 / Real.exp 2 := by positivity
  have hs_real : Summable (fun k : ℕ => 2 * (2 / Real.exp 2) ^ k) :=
    (summable_geometric_of_lt_one hratio_nonneg hratio_lt).mul_left 2
  have hbc : ∀ m : ℕ, ∀ᵐ ω ∂q50, ∀ᶠ k in atTop, ω ∉ q55 m k := by
    intro m
    apply ae_eventually_notMem
    have hle : ∑' k : ℕ, q50 (q55 m k) ≤ ∑' k : ℕ, ENNReal.ofReal (2 * (2 / Real.exp 2) ^ k) :=
      ENNReal.tsum_le_tsum (q57 m)
    have hfin : ∑' k : ℕ, ENNReal.ofReal (2 * (2 / Real.exp 2) ^ k) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs_real]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hfin hle
  have hall : ∀ᵐ ω ∂q50, ∀ m : ℕ, ∀ᶠ k in atTop, ω ∉ q55 m k := ae_all_iff.mpr hbc
  filter_upwards [hall] with ω hω
  simp only [q58, mem_iInter, mem_iUnion, mem_compl_iff]
  intro m
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hω m)
  exact ⟨N, hN⟩

-- ### 4. Continuous Brownian path construction

private def q61 (m k : ℕ) (ω : Ω) (t : ℝ≥0) : ℝ :=
  ∑ j : Fin (2 ^ k), ω (m, some ⟨k, j⟩) * q34 k j.val ((t : ℝ) - (m : ℝ))

private lemma q62 (m k : ℕ) (ω : Ω) :
    Continuous (q61 m k ω) := by
  unfold q61
  exact continuous_finsetSum _ fun j _ =>
    continuous_const.mul ((q35 k j.val).comp
      (NNReal.continuous_coe.sub continuous_const))

private lemma q63 (m k : ℕ) (t : ℝ≥0) :
    Measurable (fun ω : Ω => q61 m k ω t) := by
  unfold q61
  exact Finset.measurable_sum _ fun j _ =>
    (measurable_pi_apply (m, (some ⟨k, j⟩ : q49))).mul_const _

private lemma q64 (m k : ℕ) (ω : Ω) {t : ℝ≥0} (ht : (t : ℝ) ≤ (m : ℝ)) :
    q61 m k ω t = 0 := by
  unfold q61
  apply Finset.sum_eq_zero
  intro j _
  have hle : (2 : ℝ) ^ k * ((t : ℝ) - (m : ℝ)) ≤ (j.val : ℝ) := by
    have h1 : (2 : ℝ) ^ k * ((t : ℝ) - (m : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have h2 : (0 : ℝ) ≤ (j.val : ℝ) := by positivity
    linarith
  rw [q39 hle, mul_zero]

private lemma q65 :
    Summable (fun k : ℕ => ((k : ℝ) + 1) * (2 * Real.sqrt ((2 : ℝ) ^ k))⁻¹) := by
  have hr_nonneg : (0 : ℝ) ≤ (Real.sqrt 2)⁻¹ := by positivity
  have hr_lt : (Real.sqrt 2)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    right
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact this
  have hnorm : ‖(Real.sqrt 2)⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hr_nonneg]
    exact hr_lt
  have h1 : Summable (fun k : ℕ => (k : ℝ) * ((Real.sqrt 2)⁻¹) ^ k) := by
    simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have h2 : Summable (fun k : ℕ => ((Real.sqrt 2)⁻¹) ^ k) :=
    summable_geometric_of_lt_one hr_nonneg hr_lt
  have h3 : Summable (fun k : ℕ => (((k : ℝ) + 1) * ((Real.sqrt 2)⁻¹) ^ k) / 2) := by
    have := (h1.add h2).div_const 2
    refine this.congr fun k => by ring
  refine h3.congr fun k => ?_
  have hsq : Real.sqrt ((2 : ℝ) ^ k) = (Real.sqrt 2) ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  rw [hsq, inv_pow]
  ring

private lemma q66 {ω : Ω} (hω : ω ∈ q58) (m : ℕ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ k t, ‖q61 m k ω t‖ ≤ u k := by
  simp only [q58, mem_iInter, mem_iUnion, mem_compl_iff] at hω
  obtain ⟨N, hN⟩ := hω m
  let B : ℕ → ℝ := fun k =>
    if N ≤ k then (k : ℝ) + 1
    else (Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (2 ^ k) => |ω (m, some ⟨k, j⟩)|))
  let u : ℕ → ℝ := fun k => B k * (2 * Real.sqrt ((2 : ℝ) ^ k))⁻¹
  refine ⟨u, ?_, ?_⟩
  · have hEq : u =ᶠ[atTop] fun k : ℕ => ((k : ℝ) + 1) * (2 * Real.sqrt ((2 : ℝ) ^ k))⁻¹ := by
      filter_upwards [eventually_ge_atTop N] with k hk
      simp [u, B, hk]
    rw [← Nat.cofinite_eq_atTop] at hEq
    exact q65.congr_cofinite hEq.symm
  · intro k t
    rw [Real.norm_eq_abs]
    apply q42
    · unfold B
      split_ifs
      · positivity
      · exact le_trans (abs_nonneg _)
          (Finset.le_sup' (f := fun j : Fin (2 ^ k) => |ω (m, some ⟨k, j⟩)|)
            (Finset.mem_univ ⟨0, by positivity⟩))
    · intro j
      unfold B
      split_ifs with hk
      · have hnot : ω ∉ q55 m k := hN k hk
        simp only [q55, mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hnot
        exact le_of_lt (hnot j)
      · exact Finset.le_sup' (f := fun j : Fin (2 ^ k) => |ω (m, some ⟨k, j⟩)|) (Finset.mem_univ j)

private def q67 (m : ℕ) (ω : Ω) (t : ℝ≥0) : ℝ :=
  ω (m, none) * q21 ((t : ℝ) - (m : ℝ)) + ∑' k : ℕ, q61 m k ω t

private lemma q68 {ω : Ω} (hω : ω ∈ q58) (m : ℕ) :
    Continuous (q67 m ω) := by
  unfold q67
  obtain ⟨u, hu_sum, hu_bound⟩ := q66 hω m
  have h1 : Continuous (fun t : ℝ≥0 => ω (m, none) * q21 ((t : ℝ) - (m : ℝ))) :=
    continuous_const.mul (q22.comp (NNReal.continuous_coe.sub continuous_const))
  have h2 : Continuous (fun t : ℝ≥0 => ∑' k : ℕ, q61 m k ω t) :=
    continuous_tsum (fun k => q62 m k ω) hu_sum hu_bound
  exact h1.add h2

private lemma q69 (m : ℕ) (ω : Ω) {t : ℝ≥0} (ht : (t : ℝ) ≤ (m : ℝ)) :
    q67 m ω t = 0 := by
  unfold q67
  rw [q25 (by linarith), mul_zero, zero_add]
  have h0 : ∀ k, q61 m k ω t = 0 := fun k => q64 m k ω ht
  simp [h0]

private lemma q70 (m : ℕ) (t : ℝ≥0) :
    Measurable (fun ω : Ω => q67 m ω t) := by
  unfold q67
  have h1 : Measurable (fun ω : Ω => ω (m, none) * q21 ((t : ℝ) - (m : ℝ))) :=
    (measurable_pi_apply (m, none)).mul_const _
  have h2 : Measurable (fun ω : Ω => ∑' k : ℕ, q61 m k ω t) := by
    exact Measurable.tsum (fun k => q63 m k t)
  exact h1.add h2

private def q71 (ω : Ω) (t : ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range (⌊(t : ℝ)⌋₊ + 1), q67 m ω t

private lemma q72 (ω : Ω) (M : ℕ) {t : ℝ≥0} (ht : (t : ℝ) ≤ (M : ℝ)) :
    q71 ω t = ∑ m ∈ Finset.range M, q67 m ω t := by
  unfold q71
  by_cases hle : ⌊(t : ℝ)⌋₊ + 1 ≤ M
  · apply Finset.sum_subset (Finset.range_mono hle)
    intro m _ hmnot
    have hm : ⌊(t : ℝ)⌋₊ + 1 ≤ m := by simpa [Finset.mem_range] using hmnot
    have htm : (t : ℝ) ≤ (m : ℝ) := by
      have h1 : (t : ℝ) < (⌊(t : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (⌊(t : ℝ)⌋₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    exact q69 m ω htm
  · have hlt : M < ⌊(t : ℝ)⌋₊ + 1 := Nat.lt_of_not_ge hle
    have hfloor_le : ⌊(t : ℝ)⌋₊ ≤ M := Nat.floor_le_of_le ht
    have hfloor_eq : ⌊(t : ℝ)⌋₊ = M := by omega
    rw [hfloor_eq, Finset.sum_range_succ, q69 M ω ht, add_zero]

private lemma q73 {ω : Ω} (hω : ω ∈ q58) : Continuous (q71 ω) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let M : ℕ := ⌊(t₀ : ℝ)⌋₊ + 2
  have hlt : (t₀ : ℝ≥0) < (M : ℝ≥0) := by
    have h1 : (t₀ : ℝ) < (⌊(t₀ : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (t₀ : ℝ) < (M : ℝ) := by
      dsimp [M]; push_cast; linarith
    exact_mod_cast h2
  have hcont : Continuous (fun t : ℝ≥0 => ∑ m ∈ Finset.range M, q67 m ω t) :=
    continuous_finsetSum _ fun m _ => q68 hω m
  have hev : q71 ω =ᶠ[𝓝 t₀] fun t : ℝ≥0 => ∑ m ∈ Finset.range M, q67 m ω t := by
    filter_upwards [eventually_lt_nhds hlt] with t ht
    exact q72 ω M (by exact_mod_cast ht.le)
  exact hcont.continuousAt.congr hev.symm

open Classical in
private def q74 (ω : Ω) : Paths :=
  if h : ω ∈ q58 then ⟨q71 ω, q73 h⟩ else 0

private lemma q75 {ω : Ω} (hω : ω ∈ q58) (t : ℝ≥0) :
    q74 ω t = q71 ω t := by
  classical
  simp [q74, hω]

private lemma q76 : Measurable q74 := by
  classical
  apply q20
  intro t
  have hraw : Measurable (fun ω : Ω => q71 ω t) := by
    unfold q71
    exact Finset.measurable_sum _ fun m _ => q70 m t
  have heq : (fun ω : Ω => q74 ω t) =
      fun ω => if ω ∈ q58 then q71 ω t else 0 := by
    funext ω
    by_cases h : ω ∈ q58 <;> simp [q74, h]
  rw [heq]
  exact hraw.ite q59 measurable_const

-- ### 5. Finite-dimensional Gaussian laws via `Measure.ext_of_charFun`

private def q77 (M K : ℕ) : Finset (ℕ × q49) :=
  (Finset.range M) ×ˢ
    (insert (none : q49)
      ((Finset.range K).biUnion fun k =>
        Finset.univ.image fun j : Fin (2 ^ k) => (some ⟨k, j⟩ : q49)))

private def q78 (q : ℕ × q49) (t : ℝ≥0) : ℝ :=
  match q.2 with
  | none => q21 ((t : ℝ) - (q.1 : ℝ))
  | some ⟨k, j⟩ => q34 k j.val ((t : ℝ) - (q.1 : ℝ))

private def q79 (M K : ℕ) (ω : Ω) (t : ℝ≥0) : ℝ :=
  ∑ q ∈ q77 M K, q78 q t * ω q

private lemma q80 (M K : ℕ) (ω : Ω) (t : ℝ≥0) :
    q79 M K ω t = ∑ m ∈ Finset.range M,
      (ω (m, none) * q21 ((t : ℝ) - (m : ℝ)) +
        ∑ k ∈ Finset.range K, q61 m k ω t) := by
  unfold q79 q77
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro m _
  have hnotmem : (none : q49) ∉ (Finset.range K).biUnion (fun k =>
      Finset.univ.image fun j : Fin (2 ^ k) => (some ⟨k, j⟩ : q49)) := by
    simp
  rw [Finset.sum_insert hnotmem]
  congr 1
  · simp [q78, mul_comm]
  · rw [Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_image]
      · unfold q61
        apply Finset.sum_congr rfl
        intro j _
        simp [q78, mul_comm]
      · intro j₁ _ j₂ _ heq
        injection heq with hsig
        exact eq_of_heq (Sigma.ext_iff.mp hsig).2
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx1 hx2
      rcases hx1 with ⟨j₁, rfl⟩
      rcases hx2 with ⟨j₂, hEq⟩
      injection hEq with hsig
      exact hne (Sigma.ext_iff.mp hsig).1.symm

private lemma q81 (M K : ℕ) (s t : ℝ≥0) :
    ∑ q ∈ q77 M K, q78 q s * q78 q t =
      ∑ m ∈ Finset.range M, q44 K ((s : ℝ) - (m : ℝ)) ((t : ℝ) - (m : ℝ)) := by
  unfold q77
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro m _
  have hnotmem : (none : q49) ∉ (Finset.range K).biUnion (fun k =>
      Finset.univ.image fun j : Fin (2 ^ k) => (some ⟨k, j⟩ : q49)) := by
    simp
  rw [Finset.sum_insert hnotmem]
  unfold q44
  congr 1
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro j _
      simp [q78]
    · intro j₁ _ j₂ _ heq
      injection heq with hsig
      exact eq_of_heq (Sigma.ext_iff.mp hsig).2
  · intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx1 hx2
    rcases hx1 with ⟨j₁, rfl⟩
    rcases hx2 with ⟨j₂, hEq⟩
    injection hEq with hsig
    exact hne (Sigma.ext_iff.mp hsig).1.symm

private lemma q82 {ω : Ω} (hω : ω ∈ q58) (M : ℕ) {t : ℝ≥0}
    (ht : (t : ℝ) ≤ (M : ℝ)) :
    Tendsto (fun K => q79 M K ω t) atTop (𝓝 (q74 ω t)) := by
  rw [q75 hω, q72 ω M ht]
  simp_rw [q80]
  apply tendsto_finsetSum
  intro m _
  unfold q67
  apply tendsto_const_nhds.add
  obtain ⟨u, hu_sum, hu_bound⟩ := q66 hω m
  have hsum : Summable (fun k => q61 m k ω t) :=
    Summable.of_norm_bounded hu_sum (fun k => hu_bound k t)
  exact hsum.hasSum.tendsto_sum_nat

private lemma q83 (S : Finset (ℕ × q49)) (a : ℕ × q49 → ℝ) :
    ∫ ω : Ω, Complex.exp (((∑ q ∈ S, a q * ω q : ℝ) : ℂ) * Complex.I) ∂q50 =
      Complex.exp (-((∑ q ∈ S, (a q) ^ 2 : ℝ) : ℂ) / 2) := by
  have hind : iIndepFun (fun q (ω : Ω) => a q * ω q) q50 :=
    q52.comp (fun q x => a q * x) (fun q => measurable_const.mul measurable_id)
  have hmeas : ∀ q ∈ S, Measurable (fun ω : Ω => a q * ω q) :=
    fun q _ => measurable_const.mul (measurable_pi_apply q)
  have hcf := congrFun ((hind.restrict S).charFun_map_fun_finsetSum_eq_prod
    (fun q hq => (hmeas q hq).aemeasurable)) 1
  simp only [Finset.prod_apply] at hcf
  have hlhs : charFun (q50.map (fun ω => ∑ q ∈ S, a q * ω q)) 1 =
      ∫ ω : Ω, Complex.exp (((∑ q ∈ S, a q * ω q : ℝ) : ℂ) * Complex.I) ∂q50 := by
    rw [charFun_apply_real, integral_map]
    · simp only [Complex.ofReal_one, one_mul]
    · exact (Finset.measurable_sum S hmeas).aemeasurable
    · exact (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable
  rw [← hlhs, hcf]
  have hterm : ∀ q ∈ S, charFun (q50.map (fun ω => a q * ω q)) 1 =
      Complex.exp (-((a q) ^ 2 : ℂ) / 2) := by
    intro q _
    have hcomp : (fun ω : Ω => a q * ω q) = (fun x : ℝ => a q * x) ∘ (fun ω : Ω => ω q) := rfl
    rw [hcomp, ← Measure.map_map (g := fun x : ℝ => a q * x) (f := fun ω : Ω => ω q)
      (by fun_prop) (measurable_pi_apply q),
      (q51 q).map_eq, charFun_map_mul, charFun_gaussianReal]
    simp only [mul_one, Complex.ofReal_zero, NNReal.coe_one, Complex.ofReal_one, one_mul]
    ring_nf
  rw [Finset.prod_congr rfl hterm, ← Complex.exp_sum]
  congr 1
  rw [← Finset.sum_div, Finset.sum_neg_distrib]
  push_cast
  rfl

private lemma q84 : wiener (q50.map q74) := by
  let W : Measure Paths := q50.map q74
  have hprob : IsProbabilityMeasure W := Measure.isProbabilityMeasure_map q76.aemeasurable
  refine ⟨⟨fun I => ?_⟩, ae_of_all W (fun w => w.continuous)⟩
  have heval_meas : Measurable (fun (w : Paths) => I.restrict (fun x => w x)) :=
    measurable_pi_lambda _ fun i => (continuous_eval_const i.val).measurable
  refine ⟨heval_meas.aemeasurable, ?_⟩
  apply (MeasurableEquiv.toLp 2 (I → ℝ)).map_measurableEquiv_injective
  have htoLp_meas : Measurable (WithLp.toLp 2 : (I → ℝ) → EuclideanSpace ℝ I) := by fun_prop
  rw [MeasurableEquiv.coe_toLp, Measure.map_map htoLp_meas heval_meas,
    Measure.map_map (htoLp_meas.comp heval_meas) q76,
    (BrownianReal.measurePreserving_toLp_projectiveFamily I).map_eq]
  change Measure.map (fun ω => WithLp.toLp 2 (fun i : I => q74 ω i.val)) q50 = _
  apply Measure.ext_of_charFun
  ext x
  rw [charFun_multivariateGaussian (BrownianReal.posSemidef_covMatrix I)]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  -- Pick M ≥ max I
  let M : ℕ := ⌈(I.sup id : ℝ≥0)⌉₊ + 1
  have hM : ∀ i : I, (i.val : ℝ) ≤ (M : ℝ) := by
    intro i
    have hle : i.val ≤ I.sup id := Finset.le_sup (f := id) i.property
    have hler : (i.val : ℝ) ≤ (I.sup id : ℝ≥0) := by exact_mod_cast hle
    have hceil : ((I.sup id : ℝ≥0) : ℝ) ≤ (⌈(I.sup id : ℝ≥0)⌉₊ : ℝ) := Nat.le_ceil _
    dsimp [M]; push_cast; linarith
  -- LHS as an integral over Ω
  have hlhs_int : charFun (q50.map (fun ω => WithLp.toLp 2 (fun i : I => q74 ω i.val))) x =
      ∫ ω : Ω, Complex.exp (((∑ i : I, q74 ω i.val * x i : ℝ) : ℂ) * Complex.I) ∂q50 := by
    rw [charFun_apply, integral_map]
    · apply integral_congr_ae
      filter_upwards with ω
      congr 2
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    · exact (htoLp_meas.comp (heval_meas.comp q76)).aemeasurable
    · exact (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
  rw [hlhs_int]
  -- Finite-level integrals converge to LHS by Dominated Convergence
  have hlim_lhs : Tendsto (fun K : ℕ =>
      ∫ ω : Ω, Complex.exp (((∑ i : I, q79 M K ω i.val * x i : ℝ) : ℂ) * Complex.I) ∂q50)
      atTop (𝓝 (∫ ω : Ω, Complex.exp (((∑ i : I, q74 ω i.val * x i : ℝ) : ℂ) * Complex.I) ∂q50)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · intro K
      have hm : Measurable (fun ω : Ω => ∑ i : I, q79 M K ω i.val * x i) := by
        apply Finset.measurable_sum
        intro i _
        refine (Finset.measurable_sum _ fun q _ =>
          measurable_const.mul (measurable_pi_apply q)).mul_const _
      exact (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)).measurable.comp hm |>.aestronglyMeasurable
    · exact integrable_const 1
    · intro K
      filter_upwards with ω
      rw [Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [q60] with ω hω
      have hsum_t : Tendsto (fun K => ∑ i : I, q79 M K ω i.val * x i)
          atTop (𝓝 (∑ i : I, q74 ω i.val * x i)) :=
        tendsto_finsetSum _ fun i _ =>
          (q82 hω M (hM i)).mul_const (x i)
      exact (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)).continuousAt.tendsto.comp hsum_t
  -- Evaluate each finite-level integral via q83
  have hval_K : ∀ K : ℕ,
      ∫ ω : Ω, Complex.exp (((∑ i : I, q79 M K ω i.val * x i : ℝ) : ℂ) * Complex.I) ∂q50 =
        Complex.exp (-((∑ i : I, ∑ j : I, x i * x j *
          ∑ m ∈ Finset.range M, q44 K ((i.val : ℝ) - (m : ℝ)) ((j.val : ℝ) - (m : ℝ)) : ℝ) : ℂ) / 2) := by
    intro K
    let a : ℕ × q49 → ℝ := fun q => ∑ i : I, x i * q78 q i.val
    have hlin : ∀ ω : Ω, ∑ i : I, q79 M K ω i.val * x i = ∑ q ∈ q77 M K, a q * ω q := by
      intro ω
      unfold q79
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q _
      dsimp [a]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp_rw [hlin]
    rw [q83 (q77 M K) a]
    congr 2
    congr 1
    have hquad : ∑ q ∈ q77 M K, (a q) ^ 2 =
        ∑ i : I, ∑ j : I, x i * x j * ∑ q ∈ q77 M K, q78 q i.val * q78 q j.val := by
      have h1 : ∀ q ∈ q77 M K, (a q) ^ 2 =
          ∑ i : I, ∑ j : I, x i * x j * (q78 q i.val * q78 q j.val) := by
        intro q _
        dsimp [a]
        rw [sq, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.mul_sum]
    rw [hquad]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [q81]
  -- Limit of RHS as K → ∞
  have hlim_rhs : Tendsto (fun K : ℕ =>
      Complex.exp (-((∑ i : I, ∑ j : I, x i * x j *
        ∑ m ∈ Finset.range M, q44 K ((i.val : ℝ) - (m : ℝ)) ((j.val : ℝ) - (m : ℝ)) : ℝ) : ℂ) / 2))
      atTop (𝓝 (Complex.exp (-((x.ofLp ⬝ᵥ (BrownianReal.covMatrix I).mulVec x.ofLp : ℝ) : ℂ) / 2))) := by
    have hcov : Tendsto (fun K : ℕ =>
        ∑ i : I, ∑ j : I, x i * x j *
          ∑ m ∈ Finset.range M, q44 K ((i.val : ℝ) - (m : ℝ)) ((j.val : ℝ) - (m : ℝ)))
        atTop (𝓝 (x.ofLp ⬝ᵥ (BrownianReal.covMatrix I).mulVec x.ofLp)) := by
      have hquad_eq : x.ofLp ⬝ᵥ (BrownianReal.covMatrix I).mulVec x.ofLp =
          ∑ i : I, ∑ j : I, x i * x j * min (i.val : ℝ) (j.val : ℝ) := by
        simp only [dotProduct, Matrix.mulVec, BrownianReal.covMatrix, Matrix.of_apply,
          Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hquad_eq]
      apply tendsto_finsetSum
      intro i _
      apply tendsto_finsetSum
      intro j _
      have hm_lim : Tendsto (fun K : ℕ =>
          ∑ m ∈ Finset.range M, q44 K ((i.val : ℝ) - (m : ℝ)) ((j.val : ℝ) - (m : ℝ)))
          atTop (𝓝 (min (i.val : ℝ) (j.val : ℝ))) := by
        rw [← q48 M i.val.coe_nonneg j.val.coe_nonneg (hM i) (hM j)]
        exact tendsto_finsetSum _ fun m _ =>
          q46 ((i.val : ℝ) - (m : ℝ)) ((j.val : ℝ) - (m : ℝ))
      exact hm_lim.const_mul (x i * x j)
    exact (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.neg).div_const 2)).continuousAt.tendsto.comp hcov
  simp_rw [hval_K] at hlim_lhs
  simpa only [neg_div] using tendsto_nhds_unique hlim_lhs hlim_rhs

end

end MO103755H1Proof


/-!
# Stopped Itô identity for squared canonical Brownian motion

Proves `OMA.R_mo_103755_R1.q19`: for any canonical Wiener measure `W : Measure Paths`, the pushforward
`W.map squarePath` solves the localized space-time martingale problem `solves (W.map squarePath) 0 squareCoef`.

Setting `G (u, b) = F (u, b ^ 2)`, the chain rule gives `∂_u G + (1/2) ∂_{bb} G = generator squareCoef F u (b^2)`.
On a uniform grid `t_k = s + k * h` of `[s, T]`, we localize to `E_k = A' ∩ {t_k < τ}`, apply 1D Taylor
expansion with integral remainder on small increments `|Δ_k| ≤ δ`, use independent Brownian increments
(`IsPreBrownianReal.indepFun_shift`), Gaussian symmetry and second/fourth moments to bound each step's
error by `2 ε h + C_δ h^2`, telescope the grid sum, and pass to `N → ∞` by dominated convergence.
-/

namespace MO103755H2Proof

open Set Filter MeasureTheory ProbabilityTheory OMA.S_mo_103755
open scoped ENNReal NNReal Topology Interval

noncomputable section

-- ### 1. Basic properties of `squarePath`, `halt`, and `past`

private lemma q85 : Continuous squarePath := by
  change Continuous (fun w : Paths => w * w)
  exact continuous_id.mul continuous_id

private lemma q86 : Measurable squarePath :=
  q85.measurable

private lemma q87 (s : ℝ≥0) : past s ≤ pathMeasurable := by
  apply iSup_le
  intro t
  rw [← measurable_iff_comap_le]
  exact (continuous_eval_const t.val).measurable

private lemma q88 {s t : ℝ≥0} (h : s ≤ t) : past s ≤ past t := by
  apply iSup_le
  intro u
  exact le_iSup_of_le ⟨u.val, u.property.trans h⟩ le_rfl

private lemma q89 {s u : ℝ≥0} (hu : u ≤ s) :
    @Measurable Paths ℝ (past s) inferInstance (fun w => w u) := by
  rw [measurable_iff_comap_le]
  exact le_iSup_of_le ⟨u, hu⟩ le_rfl

private lemma q90 (s : ℝ≥0) :
    @Measurable Paths Paths (past s) (past s) squarePath := by
  rw [measurable_iff_comap_le]
  unfold past
  rw [MeasurableSpace.comap_iSup]
  apply iSup_le
  intro t
  rw [MeasurableSpace.comap_comp]
  have heq : (fun w : Paths => (squarePath w) t.val) = fun w => w t.val * w t.val := rfl
  change MeasurableSpace.comap (fun w : Paths => (squarePath w) t.val) inferInstance ≤ _
  rw [heq, ← measurable_iff_comap_le]
  have hm := q89 t.property
  exact hm.mul hm

private lemma q0 (T : ℝ≥0) (R : ℝ) (y : Paths) : halt T R y ≤ T :=
  csInf_le (OrderBot.bddBelow _) (Or.inl rfl)

private lemma q91 {T t : ℝ≥0} {R : ℝ} {y : Paths} (ht : t < T) :
    t < halt T R y ↔ ∀ u ≤ t, y u < R := by
  constructor
  · intro hlt u hu
    by_contra hge
    push Not at hge
    have hmem : u ∈ {s : ℝ≥0 | s = T ∨ s ≤ T ∧ R ≤ y s} :=
      Or.inr ⟨hu.trans ht.le, hge⟩
    have hle : halt T R y ≤ u := csInf_le (OrderBot.bddBelow _) hmem
    exact not_lt_of_ge (hle.trans hu) hlt
  · intro hall
    have hcont : Continuous y := y.continuous
    have hlt_t : y t < R := hall t le_rfl
    have hev : ∀ᶠ u in 𝓝 t, y u < R := hcont.continuousAt.eventually (gt_mem_nhds hlt_t)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
    let t' : ℝ≥0 := min T (t + ⟨δ / 2, by linarith⟩)
    have ht_lt : t < t' := by
      apply lt_min ht
      have hpos : (0 : ℝ≥0) < ⟨δ / 2, by linarith⟩ := by exact_mod_cast half_pos hδ_pos
      exact lt_add_of_pos_right t hpos
    have hle_halt : t' ≤ halt T R y := by
      apply le_csInf ⟨T, Or.inl rfl⟩
      rintro u (rfl | ⟨_, hyu⟩)
      · exact min_le_left _ _
      · by_contra hult
        push Not at hult
        by_cases hut : u ≤ t
        · exact not_lt_of_ge hyu (hall u hut)
        · push Not at hut
          have hdist : dist u t < δ := by
            rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hut.le))]
            have h1 : (u : ℝ) < (t : ℝ) + δ / 2 := by
              have : u < t + ⟨δ / 2, by linarith⟩ := lt_of_lt_of_le hult (min_le_right _ _)
              exact_mod_cast this
            linarith
          exact not_lt_of_ge hyu (hδ hdist)
    exact lt_of_lt_of_le ht_lt hle_halt

private lemma q92 {T s : ℝ≥0} {R : ℝ} {y : Paths} (hs : s ≤ T) :
    halt s R y = min s (halt T R y) := by
  apply le_antisymm
  · apply le_min (q0 s R y)
    apply le_csInf ⟨T, Or.inl rfl⟩
    rintro u (rfl | ⟨huT, hyu⟩)
    · exact (q0 s R y).trans hs
    · by_cases hus : u ≤ s
      · exact csInf_le (OrderBot.bddBelow _) (Or.inr ⟨hus, hyu⟩)
      · push Not at hus
        exact (q0 s R y).trans hus.le
  · apply le_csInf ⟨s, Or.inl rfl⟩
    rintro u (rfl | ⟨hus, hyu⟩)
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (csInf_le (OrderBot.bddBelow _) (Or.inr ⟨hus.trans hs, hyu⟩))

private lemma q93 {T : ℝ≥0} {R : ℝ} {y : Paths} (h0 : y 0 < R)
    {u : ℝ≥0} (hu : u ≤ halt T R y) : y u ≤ R := by
  by_cases hlt : u < halt T R y
  · by_contra hgt
    push Not at hgt
    have hmem : u ∈ {s : ℝ≥0 | s = T ∨ s ≤ T ∧ R ≤ y s} :=
      Or.inr ⟨hu.trans (q0 T R y), hgt.le⟩
    exact not_le_of_gt hlt (csInf_le (OrderBot.bddBelow _) hmem)
  · have heq : u = halt T R y := le_antisymm hu (le_of_not_gt hlt)
    subst heq
    by_cases htau0 : halt T R y = 0
    · rw [htau0]; exact h0.le
    · have hpos : (0 : ℝ≥0) < halt T R y := pos_iff_ne_zero.mpr htau0
      have hlim : Tendsto (fun n : ℕ => halt T R y - min (halt T R y) (1 / ((n : ℝ≥0) + 1)))
          atTop (𝓝 (halt T R y)) := by
        have hzero : Tendsto (fun n : ℕ => (1 : ℝ≥0) / ((n : ℝ≥0) + 1)) atTop (𝓝 0) := by
          rw [← NNReal.tendsto_coe]
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have hmin0 : Tendsto (fun n : ℕ => min (halt T R y) (1 / ((n : ℝ≥0) + 1))) atTop (𝓝 0) := by
          simpa [min_eq_right zero_le] using tendsto_const_nhds.min hzero
        simpa using tendsto_const_nhds.sub hmin0
      have hy_lim := y.continuous.continuousAt.tendsto.comp hlim
      refine le_of_tendsto hy_lim (Eventually.of_forall fun n => ?_)
      have hsub_lt : halt T R y - min (halt T R y) (1 / ((n : ℝ≥0) + 1)) < halt T R y := by
        apply tsub_lt_self hpos
        exact lt_min hpos (by positivity)
      by_contra hgt
      push Not at hgt
      have hmem : halt T R y - min (halt T R y) (1 / ((n : ℝ≥0) + 1)) ∈
          {s : ℝ≥0 | s = T ∨ s ≤ T ∧ R ≤ y s} :=
        Or.inr ⟨hsub_lt.le.trans (q0 T R y), hgt.le⟩
      exact not_le_of_gt hsub_lt (csInf_le (OrderBot.bddBelow _) hmem)

private lemma q94 (T t : ℝ≥0) (R : ℝ) :
    @MeasurableSet Paths (past t) {y : Paths | t < halt T R y} := by
  by_cases ht : t < T
  · obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense (Iic t)
    have heq : {y : Paths | t < halt T R y} =
        ⋃ n : ℕ, ⋂ u ∈ D, {y : Paths | y u.val ≤ R - 1 / ((n : ℝ) + 1)} := by
      ext y
      simp only [mem_ofPred_eq, q91 ht, mem_iUnion, mem_iInter]
      constructor
      · intro hall
        have hcomp : IsCompact (y '' Iic t) :=
          (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).of_isClosed_subset isClosed_Iic
            (fun u hu => ⟨zero_le, hu⟩) |>.image y.continuous
        have hne : (y '' Iic t).Nonempty := ⟨y t, t, Set.mem_Iic.mpr le_rfl, rfl⟩
        obtain ⟨x, ⟨u₀, hu₀, rfl⟩, hmax⟩ := hcomp.exists_isMaxOn hne continuousOn_id
        have hpos : 0 < R - y u₀ := sub_pos.mpr (hall u₀ hu₀)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
        refine ⟨n, fun u _ => ?_⟩
        have hle : y u.val ≤ y u₀ := hmax ⟨u.val, u.property, rfl⟩
        linarith
      · rintro ⟨n, hn⟩ u hu
        have hcont : Continuous (fun v : Iic t => y v.val) :=
          y.continuous.comp continuous_subtype_val
        have hclosed : IsClosed {v : Iic t | y v.val ≤ R - 1 / ((n : ℝ) + 1)} :=
          isClosed_le hcont continuous_const
        have hsub : D ⊆ {v : Iic t | y v.val ≤ R - 1 / ((n : ℝ) + 1)} := fun v hv => hn v hv
        have hcl : closure D ⊆ {v : Iic t | y v.val ≤ R - 1 / ((n : ℝ) + 1)} :=
          closure_minimal hsub hclosed
        have hmem : (⟨u, hu⟩ : Iic t) ∈ {v : Iic t | y v.val ≤ R - 1 / ((n : ℝ) + 1)} :=
          hcl (by rw [hD_dense.closure_eq]; trivial)
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith [show y u ≤ R - 1 / ((n : ℝ) + 1) from hmem]
    rw [heq]
    exact MeasurableSet.iUnion fun n =>
      MeasurableSet.biInter hD_cnt fun u _ =>
        measurableSet_le (q89 u.property) measurable_const
  · have hempty : {y : Paths | t < halt T R y} = ∅ := by
      ext y
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact (q0 T R y).trans (le_of_not_gt ht)
    rw [hempty]
    exact @MeasurableSet.empty Paths (past t)

private lemma q95 (T : ℝ≥0) (R : ℝ) : Measurable (halt T R) := by
  apply measurable_of_Ioi
  intro t
  exact q87 t _ (q94 T t R)

-- ### 2. Gaussian moments for `gaussianReal 0 v`

private lemma q96 :
    Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 1) := by
  have h1 : Integrable (fun x : ℝ => Real.exp (1 * x)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal 1
  have h2 : Integrable (fun x : ℝ => Real.exp ((-1) * x)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal (-1)
  refine ((h1.add h2).const_mul 24).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hbound : ∀ u : ℝ, 0 ≤ u → u ^ 4 ≤ 24 * Real.exp u := by
    intro u hu
    have hsum := Real.sum_le_exp_of_nonneg hu 5
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith [pow_nonneg hu 0, pow_nonneg hu 1, pow_nonneg hu 2, pow_nonneg hu 3]
  rcases le_or_gt 0 x with hx | hx
  · have h3 := hbound x hx
    have hpos : 0 < Real.exp ((-1) * x) := Real.exp_pos _
    simp only [Pi.add_apply, one_mul]
    linarith
  · have h3 := hbound (-x) (by linarith)
    have hpos : 0 < Real.exp x := Real.exp_pos x
    have h4 : (-x) ^ 4 = x ^ 4 := by ring
    rw [h4] at h3
    simp only [Pi.add_apply, neg_mul, one_mul]
    linarith

private def q97 : ℝ := ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1

private lemma q98 : 0 ≤ q97 :=
  integral_nonneg fun x => by positivity

private lemma q99 (v : ℝ≥0) :
    Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 v) := by
  have hmap : (gaussianReal 0 1).map (fun x : ℝ => Real.sqrt (v : ℝ) * x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]
    simp [Real.sq_sqrt v.coe_nonneg]
  rw [← hmap, integrable_map_measure (by fun_prop) (by fun_prop)]
  change Integrable (fun x : ℝ => (Real.sqrt (v : ℝ) * x) ^ 4) (gaussianReal 0 1)
  have heq : (fun x : ℝ => (Real.sqrt (v : ℝ) * x) ^ 4) =
      fun x => (Real.sqrt (v : ℝ)) ^ 4 * x ^ 4 := funext fun x => by ring
  rw [heq]
  exact q96.const_mul _

private lemma q100 (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v = q97 * (v : ℝ) ^ 2 := by
  have hmap : (gaussianReal 0 1).map (fun x : ℝ => Real.sqrt (v : ℝ) * x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]
    simp [Real.sq_sqrt v.coe_nonneg]
  rw [← hmap, integral_map (by fun_prop) (by fun_prop)]
  have heq : (fun x : ℝ => (Real.sqrt (v : ℝ) * x) ^ 4) =
      fun x => (v : ℝ) ^ 2 * x ^ 4 := funext fun x => by
    have hsq : Real.sqrt (v : ℝ) ^ 2 = (v : ℝ) := Real.sq_sqrt v.coe_nonneg
    calc (Real.sqrt (v : ℝ) * x) ^ 4 = (Real.sqrt (v : ℝ) ^ 2) ^ 2 * x ^ 4 := by ring
      _ = (v : ℝ) ^ 2 * x ^ 4 := by rw [hsq]
  rw [heq, integral_const_mul]
  unfold q97
  ring

private lemma q101 (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by
  have hvar := variance_id_gaussianReal (μ := (0 : ℝ)) (v := v)
  have hmem : MemLp id 2 (gaussianReal 0 v) := memLp_id_gaussianReal 2
  rw [variance_eq_integral hmem.aemeasurable] at hvar
  simpa [integral_id_gaussianReal] using hvar

private lemma q102 (v : ℝ≥0) (δ : ℝ) :
    ∫ x : ℝ, ({y : ℝ | |y| ≤ δ}).indicator (fun y => y) x ∂gaussianReal 0 v = 0 := by
  have hmap : (gaussianReal 0 v).map Neg.neg = gaussianReal 0 v := by
    simpa using (gaussianReal_map_neg (μ := (0 : ℝ)) (v := v))
  have hneg : ∫ x : ℝ, ({y : ℝ | |y| ≤ δ}).indicator (fun y => y) x ∂gaussianReal 0 v =
      ∫ x : ℝ, -({y : ℝ | |y| ≤ δ}).indicator (fun y => y) x ∂gaussianReal 0 v := by
    conv_lhs => rw [← hmap]
    rw [integral_map (by fun_prop)]
    · apply integral_congr_ae
      filter_upwards with x
      by_cases hx : |x| ≤ δ
      · simp [Set.indicator, hx]
      · simp [Set.indicator, hx]
    · exact (measurable_id.indicator (measurableSet_le measurable_abs measurable_const)).aestronglyMeasurable
  rw [integral_neg] at hneg
  linarith

private lemma q103 (v : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∫ x : ℝ, ({y : ℝ | δ < |y|}).indicator (fun _ => (1 : ℝ)) x ∂gaussianReal 0 v ≤
      q97 * (v : ℝ) ^ 2 / δ ^ 4 := by
  have h1 : Integrable (({y : ℝ | δ < |y|}).indicator (fun _ => (1 : ℝ))) (gaussianReal 0 v) :=
    (integrable_const 1).indicator (measurableSet_lt measurable_const measurable_abs)
  have h2 : Integrable (fun x : ℝ => x ^ 4 / δ ^ 4) (gaussianReal 0 v) :=
    (q99 v).div_const _
  calc ∫ x : ℝ, ({y : ℝ | δ < |y|}).indicator (fun _ => (1 : ℝ)) x ∂gaussianReal 0 v
      ≤ ∫ x : ℝ, x ^ 4 / δ ^ 4 ∂gaussianReal 0 v := by
        apply integral_mono h1 h2
        intro x
        by_cases hx : δ < |x|
        · rw [Set.indicator_of_mem (show x ∈ {y : ℝ | δ < |y|} from hx), one_le_div (by positivity)]
          have hpow : δ ^ 4 ≤ |x| ^ 4 := pow_le_pow_left₀ hδ.le hx.le 4
          have habs4 : |x| ^ 4 = x ^ 4 := by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
          simpa [habs4] using hpow
        · rw [Set.indicator_of_notMem (show x ∉ {y : ℝ | δ < |y|} from hx)]
          positivity
    _ = (∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v) / δ ^ 4 := integral_div _ _
    _ = q97 * (v : ℝ) ^ 2 / δ ^ 4 := by rw [q100]

private lemma q104 (v : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∫ x : ℝ, ({y : ℝ | δ < |y|}).indicator (fun y => y ^ 2) x ∂gaussianReal 0 v ≤
      q97 * (v : ℝ) ^ 2 / δ ^ 2 := by
  have hsq_int : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have h1 : Integrable (({y : ℝ | δ < |y|}).indicator (fun y => y ^ 2)) (gaussianReal 0 v) :=
    hsq_int.indicator (measurableSet_lt measurable_const measurable_abs)
  have h2 : Integrable (fun x : ℝ => x ^ 4 / δ ^ 2) (gaussianReal 0 v) :=
    (q99 v).div_const _
  calc ∫ x : ℝ, ({y : ℝ | δ < |y|}).indicator (fun y => y ^ 2) x ∂gaussianReal 0 v
      ≤ ∫ x : ℝ, x ^ 4 / δ ^ 2 ∂gaussianReal 0 v := by
        apply integral_mono h1 h2
        intro x
        by_cases hx : δ < |x|
        · rw [Set.indicator_of_mem (show x ∈ {y : ℝ | δ < |y|} from hx), le_div_iff₀ (by positivity)]
          have hpow : δ ^ 2 ≤ x ^ 2 := by
            have := pow_le_pow_left₀ hδ.le hx.le 2
            simpa [sq_abs] using this
          nlinarith [sq_nonneg x]
        · rw [Set.indicator_of_notMem (show x ∉ {y : ℝ | δ < |y|} from hx)]
          positivity
    _ = (∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v) / δ ^ 2 := integral_div _ _
    _ = q97 * (v : ℝ) ^ 2 / δ ^ 2 := by rw [q100]

-- ### 3. 1D Taylor expansion with integral remainder and chain rule for `G (u, b) = F (u, b^2)`

private lemma q105 {g : ℝ → ℝ} {x : ℝ} {m n : WithTop ℕ∞}
    (h : ContDiffAt ℝ n g x) (hmn : m + 1 ≤ n) : ContDiffAt ℝ m (deriv g) x :=
  (h.fderiv_right hmn).clm_apply contDiffAt_const

private lemma q106 {g : ℝ → ℝ} {b Δ : ℝ}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 g (b + t * Δ)) :
    g (b + Δ) - g b - Δ * deriv g b - (1 / 2) * Δ ^ 2 * deriv (deriv g) b =
      Δ ^ 2 * ∫ t in (0 : ℝ)..(1 : ℝ), (1 - t) * (deriv (deriv g) (b + t * Δ) - deriv (deriv g) b) := by
  let φ : ℝ → ℝ := fun t => g (b + t * Δ) + (1 - t) * Δ * deriv g (b + t * Δ)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt φ ((1 - t) * Δ ^ 2 * deriv (deriv g) (b + t * Δ)) t := by
    intro t ht
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hcd : ContDiffAt ℝ 2 g (b + t * Δ) := hg t ht
    have hlin : HasDerivAt (fun s : ℝ => b + s * Δ) Δ t := by
      have := ((hasDerivAt_id t).mul_const Δ).const_add b
      exact this.congr_deriv (by ring)
    have hd1 : HasDerivAt g (deriv g (b + t * Δ)) (b + t * Δ) :=
      (hcd.differentiableAt (by norm_num)).hasDerivAt
    have hd2 : HasDerivAt (deriv g) (deriv (deriv g) (b + t * Δ)) (b + t * Δ) :=
      ((q105 hcd (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
    have hcomp1 : HasDerivAt (fun s => g (b + s * Δ)) (deriv g (b + t * Δ) * Δ) t :=
      HasDerivAt.comp (h₂ := g) (h := fun s : ℝ => b + s * Δ) t hd1 hlin
    have hcomp2 : HasDerivAt (fun s => deriv g (b + s * Δ))
        (deriv (deriv g) (b + t * Δ) * Δ) t :=
      HasDerivAt.comp (h₂ := deriv g) (h := fun s : ℝ => b + s * Δ) t hd2 hlin
    have hcoef : HasDerivAt (fun s : ℝ => (1 - s) * Δ) (-Δ) t := by
      have := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const Δ
      exact this.congr_deriv (by ring)
    have hprod := hcoef.mul hcomp2
    have hsum := hcomp1.add hprod
    exact hsum.congr_deriv (by ring)
  have hcont_g2 : ContinuousOn (fun t : ℝ => deriv (deriv g) (b + t * Δ)) (uIcc 0 1) := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    intro t ht
    have hcd : ContDiffAt ℝ 2 g (b + t * Δ) := hg t ht
    have hc : ContinuousAt (deriv (deriv g)) (b + t * Δ) :=
      (q105 (q105 hcd (m := 1) (by norm_num)) (m := 0) (by norm_num)).continuousAt
    have hlin_c : ContinuousAt (fun s : ℝ => b + s * Δ) t := by fun_prop
    exact (ContinuousAt.comp (g := deriv (deriv g)) (f := fun s : ℝ => b + s * Δ) hc hlin_c).continuousWithinAt
  have hint1 : IntervalIntegrable (fun t : ℝ => (1 - t) * Δ ^ 2 * deriv (deriv g) (b + t * Δ))
      volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    exact ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).mul hcont_g2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint1
  have hphi0 : φ 0 = g b + Δ * deriv g b := by simp [φ]
  have hphi1 : φ 1 = g (b + Δ) := by simp [φ]
  rw [hphi1, hphi0] at hftc
  have hhalf : ∫ t in (0 : ℝ)..(1 : ℝ), (1 - t) = (1 / 2 : ℝ) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := (1 : ℝ))
      (f := fun t : ℝ => t - t ^ 2 / 2) (f' := fun t : ℝ => 1 - t)
      (fun t _ => ((hasDerivAt_id t).sub (((hasDerivAt_pow 2 t).div_const 2))).congr_deriv (by ring))
      ((continuousOn_const.sub continuousOn_id).intervalIntegrable)
    norm_num at h
    exact h
  have hsub : Δ ^ 2 * ∫ t in (0 : ℝ)..(1 : ℝ),
        (1 - t) * (deriv (deriv g) (b + t * Δ) - deriv (deriv g) b) =
      (∫ t in (0 : ℝ)..(1 : ℝ), (1 - t) * Δ ^ 2 * deriv (deriv g) (b + t * Δ)) -
      (1 / 2) * Δ ^ 2 * deriv (deriv g) b := by
    have hsplit : (fun t : ℝ => (1 - t) * (deriv (deriv g) (b + t * Δ) - deriv (deriv g) b)) =
        fun t => (1 - t) * deriv (deriv g) (b + t * Δ) - (1 - t) * deriv (deriv g) b := by
      funext t; ring
    rw [hsplit, intervalIntegral.integral_sub]
    · rw [intervalIntegral.integral_mul_const, hhalf]
      have hconst : Δ ^ 2 * ∫ t in (0 : ℝ)..(1 : ℝ), (1 - t) * deriv (deriv g) (b + t * Δ) =
          ∫ t in (0 : ℝ)..(1 : ℝ), (1 - t) * Δ ^ 2 * deriv (deriv g) (b + t * Δ) := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1; funext t; ring
      rw [mul_sub, hconst]; ring
    · exact ((continuousOn_const.sub continuousOn_id).mul hcont_g2).intervalIntegrable
    · exact ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).intervalIntegrable
  rw [hsub, hftc]
  ring

private lemma q107 {F : ℝ × ℝ → ℝ} {u b : ℝ}
    (hF : ContDiffAt ℝ 2 F (u, b ^ 2)) :
    deriv (fun v => F (v, b ^ 2)) u +
      (1 / 2) * deriv (fun h => deriv (fun z => F (u, z ^ 2)) h) b =
    generator squareCoef F u (b ^ 2) := by
  have hF_x : ContDiffAt ℝ 2 (fun x : ℝ => F (u, x)) (b ^ 2) :=
    hF.comp (b ^ 2) (contDiffAt_const.prodMk contDiffAt_id)
  have hF_x_ev : ∀ᶠ z in 𝓝 b, ContDiffAt ℝ 2 (fun x : ℝ => F (u, x)) (z ^ 2) := by
    have hopen : ∀ᶠ p in 𝓝 (u, b ^ 2), ContDiffAt ℝ 2 F p := hF.eventually (by decide)
    have hcont : ContinuousAt (fun z : ℝ => (u, z ^ 2)) b := by fun_prop
    filter_upwards [hcont.eventually hopen] with z hz
    exact hz.comp (z ^ 2) (contDiffAt_const.prodMk contDiffAt_id)
  have hd1_ev : ∀ᶠ z in 𝓝 b,
      deriv (fun w => F (u, w ^ 2)) z = 2 * z * deriv (fun x => F (u, x)) (z ^ 2) := by
    filter_upwards [hF_x_ev] with z hz
    have h1 : HasDerivAt (fun x : ℝ => F (u, x)) (deriv (fun x => F (u, x)) (z ^ 2)) (z ^ 2) :=
      (hz.differentiableAt (by norm_num)).hasDerivAt
    have h2 : HasDerivAt (fun w : ℝ => w ^ 2) (2 * z) z :=
      (hasDerivAt_pow 2 z).congr_deriv (by norm_num)
    have hcomp : HasDerivAt (fun w : ℝ => F (u, w ^ 2)) (deriv (fun x : ℝ => F (u, x)) (z ^ 2) * (2 * z)) z :=
      HasDerivAt.comp (h₂ := fun x : ℝ => F (u, x)) (h := fun w : ℝ => w ^ 2) z h1 h2
    rw [hcomp.deriv]
    ring
  have hd2_eq : deriv (fun h => deriv (fun z => F (u, z ^ 2)) h) b =
      deriv (fun z => 2 * z * deriv (fun x => F (u, x)) (z ^ 2)) b :=
    Filter.EventuallyEq.deriv_eq hd1_ev
  have hd_fx : HasDerivAt (deriv (fun x : ℝ => F (u, x)))
      (deriv (fun h => deriv (fun x => F (u, x)) h) (b ^ 2)) (b ^ 2) :=
    ((q105 hF_x (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hsq : HasDerivAt (fun z : ℝ => z ^ 2) (2 * b) b :=
    (hasDerivAt_pow 2 b).congr_deriv (by norm_num)
  have hprod : HasDerivAt (fun z : ℝ => 2 * z * deriv (fun x => F (u, x)) (z ^ 2))
      (2 * deriv (fun x => F (u, x)) (b ^ 2) +
        4 * b ^ 2 * deriv (fun h => deriv (fun x => F (u, x)) h) (b ^ 2)) b := by
    have h2z : HasDerivAt (fun z : ℝ => 2 * z) 2 b :=
      ((hasDerivAt_id b).const_mul (2 : ℝ)).congr_deriv (by ring)
    have hcomp : HasDerivAt (fun z : ℝ => deriv (fun x : ℝ => F (u, x)) (z ^ 2))
        (deriv (fun h => deriv (fun x => F (u, x)) h) (b ^ 2) * (2 * b)) b :=
      HasDerivAt.comp (h₂ := deriv (fun x : ℝ => F (u, x))) (h := fun z : ℝ => z ^ 2) b hd_fx hsq
    exact (h2z.mul hcomp).congr_deriv (by ring)
  rw [hd2_eq, hprod.deriv]
  unfold generator squareCoef
  have hsqrt : (2 * Real.sqrt (b ^ 2)) ^ 2 / 2 = 2 * b ^ 2 := by
    have hnonneg : 0 ≤ b ^ 2 := sq_nonneg b
    calc (2 * Real.sqrt (b ^ 2)) ^ 2 / 2 = 4 * (Real.sqrt (b ^ 2)) ^ 2 / 2 := by ring
      _ = 4 * b ^ 2 / 2 := by rw [Real.sq_sqrt hnonneg]
      _ = 2 * b ^ 2 := by ring
  rw [hsqrt]
  ring

-- ### 4. Independence of Brownian increments from `past t` and Riemann-sum helper

private lemma q108 {W : Measure Paths} (hW : wiener W)
    {t h : ℝ≥0} {X : Paths → ℝ} (hX : @Measurable Paths ℝ (past t) inferInstance X)
    {g : ℝ → ℝ} (hg : Measurable g) :
    IndepFun X (fun w : Paths => g (w (t + h) - w t)) W := by
  have hind := hW.indepFun_shift t
  have hind' : IndepFun (fun (w : Paths) (u : Iic t) => w u.val)
      (fun (w : Paths) => g (w (t + h) - w t)) W := by
    have h1 := hind.symm
    exact h1.comp measurable_id (hg.comp (measurable_pi_apply h))
  have hcomap : MeasurableSpace.comap (fun (w : Paths) (u : Iic t) => w u.val) inferInstance =
      past t := by
    unfold past
    change MeasurableSpace.comap (fun (w : Paths) (u : Iic t) => w u.val)
      (⨆ u : Iic t, MeasurableSpace.comap (fun f : (v : Iic t) → ℝ => f u) inferInstance) = _
    rw [MeasurableSpace.comap_iSup]
    simp_rw [MeasurableSpace.comap_comp]
    rfl
  rw [IndepFun_iff_Indep] at hind' ⊢
  refine indep_of_indep_of_le_left hind' ?_
  rw [hcomap, ← measurable_iff_comap_le]
  exact hX

private lemma q109 {W : Measure Paths} (hW : wiener W) (t h : ℝ≥0) :
    HasLaw (fun w : Paths => w (t + h) - w t) (gaussianReal 0 h) W := by
  have hshift := hW.shift t
  simpa using hshift.hasLaw_eval h

private lemma q110 {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun N : ℕ =>
      let h := (b - a) / ((N : ℝ) + 1)
      ∑ k ∈ Finset.range (N + 1), h * f (a + (k : ℝ) * h))
      atTop (𝓝 (∫ u in a..b, f u)) := by
  have hf_uc : UniformContinuousOn f (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_cases hba : a = b
  · refine ⟨0, fun N _ => ?_⟩
    subst hba
    simp [hε]
  · have hL_pos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab hba)
    rw [Metric.uniformContinuousOn_iff] at hf_uc
    obtain ⟨δ, hδ_pos, hδ⟩ := hf_uc (ε / (2 * (b - a))) (div_pos hε (by positivity))
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / δ)
    refine ⟨N₀, fun N hN => ?_⟩
    let h : ℝ := (b - a) / ((N : ℝ) + 1)
    have hh_pos : 0 < h := div_pos hL_pos (by positivity)
    have hh_lt : h < δ := by
      have hN' : (b - a) / δ < (N : ℝ) + 1 := by
        have : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      exact (div_lt_iff₀ (by positivity)).mpr (by
        have := (div_lt_iff₀ hδ_pos).mp hN'
        linarith)
    have hint_split : ∫ u in a..b, f u =
        ∑ k ∈ Finset.range (N + 1), ∫ u in (a + (k : ℝ) * h)..(a + ((k : ℝ) + 1) * h), f u := by
      have hsub : ∀ m : ℕ, ∫ u in a..(a + (m : ℝ) * h), f u =
          ∑ k ∈ Finset.range m, ∫ u in (a + (k : ℝ) * h)..(a + ((k : ℝ) + 1) * h), f u := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, ← ihm, intervalIntegral.integral_add_adjacent_intervals]
          · push_cast; rfl
          · exact hf.intervalIntegrable _ _
          · exact hf.intervalIntegrable _ _
      have htop : a + ((N + 1 : ℕ) : ℝ) * h = b := by
        dsimp [h]; push_cast; field_simp; ring
      rw [← htop, hsub (N + 1)]
    rw [Real.dist_eq, hint_split]
    dsimp only
    have hdiff : (∑ k ∈ Finset.range (N + 1), h * f (a + (k : ℝ) * h)) -
          (∑ k ∈ Finset.range (N + 1), ∫ u in (a + (k : ℝ) * h)..(a + ((k : ℝ) + 1) * h), f u) =
        ∑ k ∈ Finset.range (N + 1),
          ∫ u in (a + (k : ℝ) * h)..(a + ((k : ℝ) + 1) * h), (f (a + (k : ℝ) * h) - f u) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hdiff]
    have hbound_k : ∀ k ∈ Finset.range (N + 1),
        ‖∫ u in (a + (k : ℝ) * h)..(a + ((k : ℝ) + 1) * h), (f (a + (k : ℝ) * h) - f u)‖ ≤
          (ε / (2 * (b - a))) * h := by
      intro k hk
      have hk_le : (k : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast (Finset.mem_range.mp hk)
      have hkh_le : a + (k : ℝ) * h ≤ a + ((k : ℝ) + 1) * h := by nlinarith
      have htop_le : a + ((k : ℝ) + 1) * h ≤ b := by
        dsimp [h]
        have h1 : ((k : ℝ) + 1) * ((b - a) / ((N : ℝ) + 1)) ≤ ((N : ℝ) + 1) * ((b - a) / ((N : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hk_le (by positivity)
        rw [mul_div_cancel₀ _ (by positivity)] at h1
        linarith
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := a + (k : ℝ) * h) (b := a + ((k : ℝ) + 1) * h) (C := ε / (2 * (b - a)))
        (f := fun u => f (a + (k : ℝ) * h) - f u) fun u hu => by
          rw [uIoc_of_le hkh_le] at hu
          have h1 : a + (k : ℝ) * h ∈ Icc a b := ⟨by linarith [show 0 ≤ (k : ℝ) * h by positivity], by linarith⟩
          have h2 : u ∈ Icc a b := ⟨by linarith [hu.1, show 0 ≤ (k : ℝ) * h by positivity], hu.2.trans htop_le⟩
          have hd : dist (a + (k : ℝ) * h) u < δ := by
            rw [Real.dist_eq, abs_of_nonpos (by linarith [hu.1])]
            linarith [hu.2]
          simpa [Real.norm_eq_abs, Real.dist_eq] using (hδ _ h1 _ h2 hd).le
      rw [abs_of_nonneg (by linarith), show a + ((k : ℝ) + 1) * h - (a + (k : ℝ) * h) = h by ring] at hnorm
      exact hnorm
    calc |∑ k ∈ Finset.range (N + 1), ∫ u in (a + (k : ℝ) * h)..(a + ((k : ℝ) + 1) * h), (f (a + (k : ℝ) * h) - f u)|
        = ‖∑ k ∈ Finset.range (N + 1), ∫ u in (a + (k : ℝ) * h)..(a + ((k : ℝ) + 1) * h), (f (a + (k : ℝ) * h) - f u)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∑ k ∈ Finset.range (N + 1), ‖∫ u in (a + (k : ℝ) * h)..(a + ((k : ℝ) + 1) * h), (f (a + (k : ℝ) * h) - f u)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range (N + 1), (ε / (2 * (b - a))) * h := Finset.sum_le_sum hbound_k
      _ = ((N : ℝ) + 1) * ((ε / (2 * (b - a))) * h) := by simp
      _ = ε / 2 := by dsimp [h]; field_simp
      _ < ε := half_lt_self hε

private lemma q111 (n : ℕ) (p : ℕ → Prop) [DecidablePred p]
    (hdown : ∀ k₁ k₂, k₁ < k₂ → p k₂ → p k₁) :
    (Finset.range n).filter p = Finset.range ((Finset.range n).filter p).card := by
  set S := (Finset.range n).filter p
  have hsub : S ⊆ Finset.range S.card := by
    intro x hx
    rw [Finset.mem_range]
    have hlt_sub : Finset.range x ⊆ S.erase x := by
      intro y hy
      rw [Finset.mem_erase]
      have hyx : y < x := Finset.mem_range.mp hy
      have hx' := Finset.mem_filter.mp hx
      exact ⟨hyx.ne, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans hyx (Finset.mem_range.mp hx'.1)),
        hdown y x hyx hx'.2⟩⟩
    have hc1 := Finset.card_le_card hlt_sub
    rw [Finset.card_range, Finset.card_erase_of_mem hx] at hc1
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨x, hx⟩
    omega
  exact Finset.eq_of_subset_of_card_le hsub (by simp)

private lemma q112 {f : ℝ → ℝ} (hf : Continuous f)
    {a b c : ℝ} (ha : a ≤ c) (hc : c ≤ b) (hab : a < b) :
    Tendsto (fun N : ℕ =>
      let h := (b - a) / ((N : ℝ) + 1)
      ∑ k ∈ Finset.range (N + 1), if a + (k : ℝ) * h < c then h * f (a + (k : ℝ) * h) else 0)
      atTop (𝓝 (∫ u in a..c, f u)) := by
  have hf_uc : UniformContinuousOn f (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hf.continuousOn
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM a ⟨le_rfl, hab.le⟩)
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_cases hac : a = c
  · refine ⟨0, fun N _ => ?_⟩
    subst hac
    have hzero : ∀ k ∈ Finset.range (N + 1),
        (if a + (k : ℝ) * ((b - a) / ((N : ℝ) + 1)) < a then
          ((b - a) / ((N : ℝ) + 1)) * f (a + (k : ℝ) * ((b - a) / ((N : ℝ) + 1))) else 0) = 0 := by
      intro k _
      have hpos : 0 ≤ (k : ℝ) * ((b - a) / ((N : ℝ) + 1)) := by positivity
      rw [if_neg (by linarith)]
    rw [Real.dist_eq, Finset.sum_congr rfl hzero]
    simp [hε]
  · have hac_lt : a < c := lt_of_le_of_ne ha hac
    have hL_pos : 0 < b - a := sub_pos.mpr hab
    rw [Metric.uniformContinuousOn_iff] at hf_uc
    obtain ⟨δ, hδ_pos, hδ⟩ := hf_uc (ε / (4 * (b - a))) (div_pos hε (by positivity))
    let δ' : ℝ := min δ (ε / (4 * (M + 1)))
    have hδ'_pos : 0 < δ' := lt_min hδ_pos (div_pos hε (by positivity))
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / δ')
    refine ⟨N₀, fun N hN => ?_⟩
    let h : ℝ := (b - a) / ((N : ℝ) + 1)
    have hh_pos : 0 < h := div_pos hL_pos (by positivity)
    have hh_lt : h < δ' := by
      have hN' : (b - a) / δ' < (N : ℝ) + 1 := by
        have : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      exact (div_lt_iff₀ (by positivity)).mpr (by
        have := (div_lt_iff₀ hδ'_pos).mp hN'
        linarith)
    have hh_δ : h < δ := lt_of_lt_of_le hh_lt (min_le_left _ _)
    have hh_M : h * M < ε / 4 := by
      have h1 : h < ε / (4 * (M + 1)) := lt_of_lt_of_le hh_lt (min_le_right _ _)
      have h2 : h * (4 * (M + 1)) < ε := (lt_div_iff₀ (by positivity)).mp h1
      nlinarith
    -- Number of grid points strictly below `c`
    let m : ℕ := ((Finset.range (N + 1)).filter (fun k : ℕ => a + (k : ℝ) * h < c)).card
    have hfilter_eq : (Finset.range (N + 1)).filter (fun k : ℕ => a + (k : ℝ) * h < c) = Finset.range m :=
      q111 (N + 1) (fun k : ℕ => a + (k : ℝ) * h < c) fun k₁ k₂ hlt hk2 => by
        have hk12 : (k₁ : ℝ) < (k₂ : ℝ) := by exact_mod_cast hlt
        nlinarith
    have hm_le : m ≤ N + 1 := by
      have : Finset.range m ⊆ Finset.range (N + 1) := by
        rw [← hfilter_eq]; exact Finset.filter_subset _ _
      have := Finset.card_le_card this
      simpa using this
    have hm_pos : 0 < m := by
      have h0 : 0 ∈ Finset.range m := by
        rw [← hfilter_eq, Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.succ_pos N, by simpa using hac_lt⟩
      exact Finset.mem_range.mp h0
    have hsum_eq : (∑ k ∈ Finset.range (N + 1), if a + (k : ℝ) * h < c then h * f (a + (k : ℝ) * h) else 0) =
        ∑ k ∈ Finset.range m, h * f (a + (k : ℝ) * h) := by
      rw [← Finset.sum_filter, hfilter_eq]
    have ham_lt : a + ((m - 1 : ℕ) : ℝ) * h < c := by
      have hmem : m - 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
      rw [← hfilter_eq, Finset.mem_filter] at hmem
      exact hmem.2
    have hcm_le : c ≤ a + (m : ℝ) * h := by
      by_cases hfull : m = N + 1
      · rw [hfull]
        have htop : a + ((N + 1 : ℕ) : ℝ) * h = b := by dsimp [h]; push_cast; field_simp; ring
        rw [htop]; exact hc
      · have hnot : m ∉ Finset.range m := by simp
        rw [← hfilter_eq, Finset.mem_filter, Finset.mem_range] at hnot
        push Not at hnot
        exact hnot (by omega)
    have ham_le_b : a + (m : ℝ) * h ≤ b := by
      have htop : a + ((N + 1 : ℕ) : ℝ) * h = b := by dsimp [h]; push_cast; field_simp; ring
      have hmr : (m : ℝ) ≤ (N + 1 : ℕ) := by exact_mod_cast hm_le
      nlinarith
    have hgap : a + (m : ℝ) * h - c ≤ h := by
      have h1 : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
        have : m = (m - 1) + 1 := by omega
        exact_mod_cast this
      rw [h1]
      linarith
    have hint_m : ∫ u in a..(a + (m : ℝ) * h), f u =
        ∑ k ∈ Finset.range m, ∫ u in (a + (k : ℝ) * h)..(a + ((k : ℝ) + 1) * h), f u := by
      clear hfilter_eq hm_le hm_pos hsum_eq ham_lt hcm_le ham_le_b hgap
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ← ihm, intervalIntegral.integral_add_adjacent_intervals]
        · push_cast; rfl
        · exact hf.intervalIntegrable _ _
        · exact hf.intervalIntegrable _ _
    have hsplit_int : ∫ u in a..(a + (m : ℝ) * h), f u =
        (∫ u in a..c, f u) + ∫ u in c..(a + (m : ℝ) * h), f u :=
      (intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
        (hf.intervalIntegrable _ _)).symm
    have htail_norm : ‖∫ u in c..(a + (m : ℝ) * h), f u‖ ≤ M * h := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := c)
        (b := a + (m : ℝ) * h) (C := M) (f := f) fun u hu => by
          rw [uIoc_of_le hcm_le] at hu
          exact hM u ⟨ha.trans hu.1.le, hu.2.trans ham_le_b⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hcm_le)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hgap hM0)
    have hriem_norm : ‖(∑ k ∈ Finset.range m, h * f (a + (k : ℝ) * h)) -
          ∫ u in a..(a + (m : ℝ) * h), f u‖ ≤ ε / 4 := by
      rw [hint_m, ← Finset.sum_sub_distrib]
      have hterm : ∀ k ∈ Finset.range m,
          h * f (a + (k : ℝ) * h) - ∫ u in (a + (k : ℝ) * h)..(a + ((k : ℝ) + 1) * h), f u =
          ∫ u in (a + (k : ℝ) * h)..(a + ((k : ℝ) + 1) * h), (f (a + (k : ℝ) * h) - f u) := by
        intro k _
        rw [intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _),
          intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [Finset.sum_congr rfl hterm]
      have hbk : ∀ k ∈ Finset.range m,
          ‖∫ u in (a + (k : ℝ) * h)..(a + ((k : ℝ) + 1) * h), (f (a + (k : ℝ) * h) - f u)‖ ≤
            (ε / (4 * (b - a))) * h := by
        intro k hk
        have hk_le : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_range.mp hk)
        have hkh_le : a + (k : ℝ) * h ≤ a + ((k : ℝ) + 1) * h := by nlinarith
        have htop_le : a + ((k : ℝ) + 1) * h ≤ b := by nlinarith
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := a + (k : ℝ) * h) (b := a + ((k : ℝ) + 1) * h) (C := ε / (4 * (b - a)))
          (f := fun u => f (a + (k : ℝ) * h) - f u) fun u hu => by
            rw [uIoc_of_le hkh_le] at hu
            have h1 : a + (k : ℝ) * h ∈ Icc a b := ⟨by linarith [show 0 ≤ (k : ℝ) * h by positivity], by linarith⟩
            have h2 : u ∈ Icc a b := ⟨by linarith [hu.1, show 0 ≤ (k : ℝ) * h by positivity], hu.2.trans htop_le⟩
            have hd : dist (a + (k : ℝ) * h) u < δ := by
              rw [Real.dist_eq, abs_of_nonpos (by linarith [hu.1])]
              linarith [hu.2]
            simpa [Real.norm_eq_abs, Real.dist_eq] using (hδ _ h1 _ h2 hd).le
        rw [abs_of_nonneg (by linarith), show a + ((k : ℝ) + 1) * h - (a + (k : ℝ) * h) = h by ring] at hnorm
        exact hnorm
      calc ‖∑ k ∈ Finset.range m, ∫ u in (a + (k : ℝ) * h)..(a + ((k : ℝ) + 1) * h), (f (a + (k : ℝ) * h) - f u)‖
          ≤ ∑ k ∈ Finset.range m, ‖∫ u in (a + (k : ℝ) * h)..(a + ((k : ℝ) + 1) * h), (f (a + (k : ℝ) * h) - f u)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range m, (ε / (4 * (b - a))) * h := Finset.sum_le_sum hbk
        _ = (m : ℝ) * ((ε / (4 * (b - a))) * h) := by simp
        _ ≤ ((N : ℝ) + 1) * ((ε / (4 * (b - a))) * h) := by
            have hmr : (m : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hm_le
            exact mul_le_mul_of_nonneg_right hmr (by positivity)
        _ = ε / 4 := by dsimp [h]; field_simp
    dsimp only
    rw [Real.dist_eq, hsum_eq]
    have htri : (∑ k ∈ Finset.range m, h * f (a + (k : ℝ) * h)) - ∫ u in a..c, f u =
        ((∑ k ∈ Finset.range m, h * f (a + (k : ℝ) * h)) - ∫ u in a..(a + (m : ℝ) * h), f u) +
        ∫ u in c..(a + (m : ℝ) * h), f u := by
      rw [hsplit_int]; ring
    rw [htri, ← Real.norm_eq_abs]
    calc ‖((∑ k ∈ Finset.range m, h * f (a + (k : ℝ) * h)) - ∫ u in a..(a + (m : ℝ) * h), f u) +
            ∫ u in c..(a + (m : ℝ) * h), f u‖
        ≤ ‖(∑ k ∈ Finset.range m, h * f (a + (k : ℝ) * h)) - ∫ u in a..(a + (m : ℝ) * h), f u‖ +
          ‖∫ u in c..(a + (m : ℝ) * h), f u‖ := norm_add_le _ _
      _ ≤ ε / 4 + M * h := add_le_add hriem_norm htail_norm
      _ < ε / 4 + ε / 4 := by linarith
      _ < ε := by linarith


-- ### 5. Smooth box extension and clamped derivatives

private def q113 (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := F (p.1, p.2 ^ 2)
private def q114 (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun v => q113 F (v, p.2)) p.1
private def q115 (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun z => q113 F (p.1, z)) p.2
private def q116 (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun h => deriv (fun z => q113 F (p.1, z)) h) p.2
private def q117 (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := q114 F p + (1 / 2) * q116 F p

private def q118 (T : ℝ≥0) (u : ℝ) : ℝ := max 0 (min (T : ℝ) u)
private def q119 (B : ℝ) (b : ℝ) : ℝ := max (-B) (min B b)

private def q120 (T : ℝ≥0) (B : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  q113 F (q118 T p.1, q119 B p.2)
private def q121 (T : ℝ≥0) (B : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  q115 F (q118 T p.1, q119 B p.2)
private def q122 (T : ℝ≥0) (B : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  q116 F (q118 T p.1, q119 B p.2)
private def q123 (T : ℝ≥0) (B : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  q117 F (q118 T p.1, q119 B p.2)

private lemma q124 (T : ℝ≥0) (u : ℝ) : q118 T u ∈ Icc (0 : ℝ) (T : ℝ) :=
  ⟨le_max_left _ _, max_le T.coe_nonneg (min_le_left _ _)⟩

private lemma q125 {T : ℝ≥0} {u : ℝ} (hu1 : 0 ≤ u) (hu2 : u ≤ (T : ℝ)) :
    q118 T u = u := by
  simp [q118, min_eq_right hu2, max_eq_right hu1]

private lemma q126 {B : ℝ} (hB : 0 ≤ B) (b : ℝ) : q119 B b ∈ Icc (-B) B :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma q127 {B b : ℝ} (hb : |b| ≤ B) : q119 B b = b := by
  rcases abs_le.mp hb with ⟨h1, h2⟩
  simp [q119, min_eq_right h2, max_eq_right h1]

private lemma q128 (T : ℝ≥0) (B : ℝ) :
    Continuous (fun p : ℝ × ℝ => (q118 T p.1, q119 B p.2)) := by
  unfold q118 q119
  fun_prop

private structure SmoothBox (T : ℝ≥0) (R : ℝ) (F : ℝ × ℝ → ℝ) where
  r₀ : ℝ
  hr₀_pos : 0 < r₀
  B : ℝ
  hB_eq : B = Real.sqrt R + r₀
  hB_pos : 0 < B
  hQ_smooth : ∀ p ∈ Icc (0 : ℝ) (T : ℝ) ×ˢ Icc (-B) B, ContDiffAt ℝ 2 F (p.1, p.2 ^ 2)
  hG_smooth : ∀ p ∈ Icc (0 : ℝ) (T : ℝ) ×ˢ Icc (-B) B, ContDiffAt ℝ 2 (q113 F) p
  hGgen_eq : ∀ p ∈ Icc (0 : ℝ) (T : ℝ) ×ˢ Icc (-B) B,
    q117 F p = generator squareCoef F p.1 (p.2 ^ 2)
  hG_cont : ContinuousOn (q113 F) (Icc (0 : ℝ) (T : ℝ) ×ˢ Icc (-B) B)
  hGu_cont : ContinuousOn (q114 F) (Icc (0 : ℝ) (T : ℝ) ×ˢ Icc (-B) B)
  hGb_cont : ContinuousOn (q115 F) (Icc (0 : ℝ) (T : ℝ) ×ˢ Icc (-B) B)
  hGbb_cont : ContinuousOn (q116 F) (Icc (0 : ℝ) (T : ℝ) ×ˢ Icc (-B) B)
  hGgen_cont : ContinuousOn (q117 F) (Icc (0 : ℝ) (T : ℝ) ×ˢ Icc (-B) B)
  MG : ℝ
  ML : ℝ
  Mb : ℝ
  Mbb : ℝ
  hMG0 : 0 ≤ MG
  hML0 : 0 ≤ ML
  hMb0 : 0 ≤ Mb
  hMbb0 : 0 ≤ Mbb
  hGcl_cont : Continuous (q120 T B F)
  hGbcl_cont : Continuous (q121 T B F)
  hGbbcl_cont : Continuous (q122 T B F)
  hGLcl_cont : Continuous (q123 T B F)
  hGcl_bound : ∀ p : ℝ × ℝ, ‖q120 T B F p‖ ≤ MG
  hGbcl_bound : ∀ p : ℝ × ℝ, ‖q121 T B F p‖ ≤ Mb
  hGbbcl_bound : ∀ p : ℝ × ℝ, ‖q122 T B F p‖ ≤ Mbb
  hGLcl_bound : ∀ p : ℝ × ℝ, ‖q123 T B F p‖ ≤ ML

private lemma q129 (T : ℝ≥0) {R : ℝ} (hR : 0 < R) (F : ℝ × ℝ → ℝ)
    (hF : ∀ s ∈ Icc (0 : ℝ) (T : ℝ), ∀ x ∈ Icc (0 : ℝ) R, ContDiffAt ℝ 2 F (s, x)) :
    Nonempty (SmoothBox T R F) := by
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) (T : ℝ) ×ˢ Icc (0 : ℝ) R
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hF_open : IsOpen {p : ℝ × ℝ | ContDiffAt ℝ 2 F p} := by
    rw [isOpen_iff_eventually]
    intro p hp
    exact (show ContDiffAt ℝ 2 F p from hp).eventually (by decide)
  have hK_sub : K ⊆ {p : ℝ × ℝ | ContDiffAt ℝ 2 F p} := fun ⟨s, x⟩ ⟨hs, hx⟩ => hF s hs x hx
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := hK_comp.exists_thickening_subset_open hF_open hK_sub
  let δ₁ : ℝ := δ₀ / 2
  have hδ₁_pos : 0 < δ₁ := half_pos hδ₀_pos
  have hbox_smooth : ∀ u ∈ Icc (0 : ℝ) (T : ℝ), ∀ x ∈ Icc (0 : ℝ) (R + δ₁),
      ContDiffAt ℝ 2 F (u, x) := by
    intro u hu x hx
    apply hδ₀_sub
    rw [Metric.mem_thickening_iff]
    refine ⟨(u, min x R), ⟨hu, ⟨le_min hx.1 hR.le, min_le_right x R⟩⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
    by_cases hxR : x ≤ R
    · rw [min_eq_left hxR, sub_self, abs_zero]; exact hδ₀_pos
    · push Not at hxR
      rw [min_eq_right hxR.le, abs_of_nonneg (by linarith)]
      have hx2 : x ≤ R + δ₀ / 2 := hx.2
      linarith
  let r₀ : ℝ := min 1 (δ₁ / (2 * Real.sqrt R + 2))
  have hr₀_pos : 0 < r₀ := lt_min one_pos (div_pos hδ₁_pos (by positivity))
  let B : ℝ := Real.sqrt R + r₀
  have hB_pos : 0 < B := add_pos (Real.sqrt_pos.mpr hR) hr₀_pos
  have hB_sq : B ^ 2 ≤ R + δ₁ := by
    have hr1 : r₀ ≤ 1 := min_le_left _ _
    have hr2 : r₀ ≤ δ₁ / (2 * Real.sqrt R + 2) := min_le_right _ _
    have hden : (0 : ℝ) < 2 * Real.sqrt R + 2 := by positivity
    have hmul : r₀ * (2 * Real.sqrt R + 2) ≤ δ₁ := (le_div_iff₀ hden).mp hr2
    have hsqR : (Real.sqrt R) ^ 2 = R := Real.sq_sqrt hR.le
    dsimp [B]
    nlinarith [sq_nonneg r₀]
  let Q : Set (ℝ × ℝ) := Icc (0 : ℝ) (T : ℝ) ×ˢ Icc (-B) B
  have hQ_comp : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hQ_smooth : ∀ p ∈ Q, ContDiffAt ℝ 2 F (p.1, p.2 ^ 2) := by
    rintro ⟨u, b⟩ ⟨hu, hb⟩
    have hbsq : b ^ 2 ≤ B ^ 2 := by
      have habs : |b| ≤ B := abs_le.mpr hb
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg b) habs 2
    exact hbox_smooth u hu (b ^ 2) ⟨sq_nonneg b, hbsq.trans hB_sq⟩
  have hG_smooth : ∀ p ∈ Q, ContDiffAt ℝ 2 (q113 F) p := fun p hp =>
    (hQ_smooth p hp).comp p (contDiffAt_fst.prodMk (contDiffAt_snd.pow 2))
  have hGgen_eq : ∀ p ∈ Q, q117 F p = generator squareCoef F p.1 (p.2 ^ 2) :=
    fun p hp => q107 (hQ_smooth p hp)
  have hG_cont : ContinuousOn (q113 F) Q := fun p hp => (hG_smooth p hp).continuousAt.continuousWithinAt
  have hGu_cont : ContinuousOn (q114 F) Q := by
    intro p hp
    have hcd := hG_smooth p hp
    have hev : q114 F =ᶠ[𝓝 p] fun q => fderiv ℝ (q113 F) q (1, 0) := by
      filter_upwards [hcd.eventually (by decide)] with q hq
      have hlin : HasDerivAt (fun v : ℝ => (v, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 :=
        (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
      exact ((hq.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt q.1 hlin).deriv
    have hc : ContinuousAt (fun q => fderiv ℝ (q113 F) q (1, 0)) p :=
      (hcd.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
    exact (hc.congr hev.symm).continuousWithinAt
  have hGb_cont : ContinuousOn (q115 F) Q := by
    intro p hp
    have hcd := hG_smooth p hp
    have hev : q115 F =ᶠ[𝓝 p] fun q => fderiv ℝ (q113 F) q (0, 1) := by
      filter_upwards [hcd.eventually (by decide)] with q hq
      have hlin : HasDerivAt (fun z : ℝ => (q.1, z)) ((0 : ℝ), (1 : ℝ)) q.2 :=
        (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
      exact ((hq.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt q.2 hlin).deriv
    have hc : ContinuousAt (fun q => fderiv ℝ (q113 F) q (0, 1)) p :=
      (hcd.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
    exact (hc.congr hev.symm).continuousWithinAt
  have hGbb_cont : ContinuousOn (q116 F) Q := by
    intro p hp
    have hcd := hG_smooth p hp
    have hev : q116 F =ᶠ[𝓝 p] fun q =>
        (iteratedFDeriv ℝ 2 (q113 F) q) ![((0 : ℝ), (1 : ℝ)), ((0 : ℝ), (1 : ℝ))] := by
      filter_upwards [hcd.eventually (by decide)] with q hq
      have h1 : ∀ᶠ z in 𝓝 q.2, deriv (fun w => q113 F (q.1, w)) z = fderiv ℝ (q113 F) (q.1, z) (0, 1) := by
        have hcont_z : ContinuousAt (fun z : ℝ => (q.1, z)) q.2 := by fun_prop
        filter_upwards [hcont_z.eventually (hq.eventually (by decide))] with z hz
        have hlin : HasDerivAt (fun w : ℝ => (q.1, w)) ((0 : ℝ), (1 : ℝ)) z :=
          (hasDerivAt_const z q.1).prodMk (hasDerivAt_id z)
        exact ((hz.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt z hlin).deriv
      dsimp only [q116]
      rw [Filter.EventuallyEq.deriv_eq h1]
      have hf2 : HasFDerivAt (fderiv ℝ (q113 F)) (fderiv ℝ (fderiv ℝ (q113 F)) q) q :=
        ((hq.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
      have hlin : HasDerivAt (fun z : ℝ => (q.1, z)) ((0 : ℝ), (1 : ℝ)) q.2 :=
        (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
      have hcomp : HasDerivAt (fun z => fderiv ℝ (q113 F) (q.1, z) (0, 1))
          ((fderiv ℝ (fderiv ℝ (q113 F)) q (0, 1)) (0, 1)) q.2 := by
        have hclm := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt (x := fderiv ℝ (q113 F) q)
        exact (hclm.comp q hf2).comp_hasDerivAt q.2 hlin
      rw [hcomp.deriv, iteratedFDeriv_two_apply]
      rfl
    have hc : ContinuousAt (fun q =>
        (iteratedFDeriv ℝ 2 (q113 F) q) ![((0 : ℝ), (1 : ℝ)), ((0 : ℝ), (1 : ℝ))]) p :=
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℝ × ℝ) ℝ
        ![((0 : ℝ), (1 : ℝ)), ((0 : ℝ), (1 : ℝ))]).continuous.continuousAt).comp
        (hcd.continuousAt_iteratedFDeriv (by norm_num))
    exact (hc.congr hev.symm).continuousWithinAt
  have hGgen_cont : ContinuousOn (q117 F) Q :=
    hGu_cont.add (continuousOn_const.mul hGbb_cont)
  have hQ_zero : ((0 : ℝ), (0 : ℝ)) ∈ Q := ⟨⟨le_rfl, T.coe_nonneg⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨MG, hMG⟩ := hQ_comp.exists_bound_of_continuousOn hG_cont
  obtain ⟨ML, hML⟩ := hQ_comp.exists_bound_of_continuousOn hGgen_cont
  obtain ⟨Mb, hMb⟩ := hQ_comp.exists_bound_of_continuousOn hGb_cont
  obtain ⟨Mbb, hMbb⟩ := hQ_comp.exists_bound_of_continuousOn hGbb_cont
  have hcl_mem : ∀ p : ℝ × ℝ, (q118 T p.1, q119 B p.2) ∈ Q := fun p =>
    ⟨q124 T p.1, q126 hB_pos.le p.2⟩
  exact ⟨{
    r₀ := r₀
    hr₀_pos := hr₀_pos
    B := B
    hB_eq := rfl
    hB_pos := hB_pos
    hQ_smooth := hQ_smooth
    hG_smooth := hG_smooth
    hGgen_eq := hGgen_eq
    hG_cont := hG_cont
    hGu_cont := hGu_cont
    hGb_cont := hGb_cont
    hGbb_cont := hGbb_cont
    hGgen_cont := hGgen_cont
    MG := MG
    ML := ML
    Mb := Mb
    Mbb := Mbb
    hMG0 := le_trans (norm_nonneg _) (hMG (0, 0) hQ_zero)
    hML0 := le_trans (norm_nonneg _) (hML (0, 0) hQ_zero)
    hMb0 := le_trans (norm_nonneg _) (hMb (0, 0) hQ_zero)
    hMbb0 := le_trans (norm_nonneg _) (hMbb (0, 0) hQ_zero)
    hGcl_cont := hG_cont.comp_continuous (q128 T B) hcl_mem
    hGbcl_cont := hGb_cont.comp_continuous (q128 T B) hcl_mem
    hGbbcl_cont := hGbb_cont.comp_continuous (q128 T B) hcl_mem
    hGLcl_cont := hGgen_cont.comp_continuous (q128 T B) hcl_mem
    hGcl_bound := fun p => hMG _ (hcl_mem p)
    hGbcl_bound := fun p => hMb _ (hcl_mem p)
    hGbbcl_bound := fun p => hMbb _ (hcl_mem p)
    hGLcl_bound := fun p => hML _ (hcl_mem p)
  }⟩

-- ### 6. Discrete grid definitions, one-step error bound, and dominated convergence

private def q130 (s T : ℝ≥0) (N : ℕ) : ℝ≥0 := (T - s) / ((N : ℝ≥0) + 1)

private def q131 (s T : ℝ≥0) (N k : ℕ) : ℝ≥0 := s + (k : ℝ≥0) * q130 s T N

private def q132 (T : ℝ≥0) (B : ℝ) (F : ℝ × ℝ → ℝ) (s : ℝ≥0) (N k : ℕ) (w : Paths) : ℝ :=
  q120 T B F ((q131 s T N (k + 1) : ℝ), w (q131 s T N (k + 1))) -
    q120 T B F ((q131 s T N k : ℝ), w (q131 s T N k)) -
    (q130 s T N : ℝ) * q123 T B F ((q131 s T N k : ℝ), w (q131 s T N k))

private lemma q133 {s T : ℝ≥0} (hs : s ≤ T) (N : ℕ) :
    (q130 s T N : ℝ) = ((T : ℝ) - (s : ℝ)) / ((N : ℝ) + 1) := by
  unfold q130
  rw [NNReal.coe_div, NNReal.coe_sub hs, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]

private lemma q134 {s T : ℝ≥0} (hs : s ≤ T) (N k : ℕ) (hk : k ≤ N + 1) :
    q131 s T N k ≤ T := by
  unfold q131 q130
  have hmul : (k : ℝ≥0) * ((T - s) / ((N : ℝ≥0) + 1)) ≤ T - s := by
    have hk' : (k : ℝ≥0) ≤ (N : ℝ≥0) + 1 := by exact_mod_cast hk
    calc (k : ℝ≥0) * ((T - s) / ((N : ℝ≥0) + 1))
        ≤ ((N : ℝ≥0) + 1) * ((T - s) / ((N : ℝ≥0) + 1)) := mul_le_mul_of_nonneg_right hk' zero_le
      _ = T - s := mul_div_cancel₀ _ (by positivity)
  calc s + (k : ℝ≥0) * ((T - s) / ((N : ℝ≥0) + 1)) ≤ s + (T - s) := add_le_add le_rfl hmul
    _ = T := add_tsub_cancel_of_le hs

private lemma q135 {s T : ℝ≥0} (hs : s ≤ T) (N : ℕ) : q131 s T N (N + 1) = T := by
  unfold q131 q130
  rw [Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ (by positivity), add_tsub_cancel_of_le hs]

private lemma q136 (s T : ℝ≥0) (N k : ℕ) :
    q131 s T N (k + 1) = q131 s T N k + q130 s T N := by
  unfold q131
  push_cast
  ring

private lemma q137 {W : Measure Paths} {Δ : Paths → ℝ} {v : ℝ≥0}
    (hlaw : HasLaw Δ (gaussianReal 0 v) W) {g : ℝ → ℝ} (hg : Integrable g (gaussianReal 0 v)) :
    Integrable (fun w => g (Δ w)) W := by
  have hg' : Integrable g (W.map Δ) := by rwa [hlaw.map_eq]
  exact (integrable_map_measure hg'.aestronglyMeasurable hlaw.aemeasurable).mp hg'

private lemma q138 {W : Measure Paths} {Δ : Paths → ℝ} {v : ℝ≥0}
    (hlaw : HasLaw Δ (gaussianReal 0 v) W) {g : ℝ → ℝ} (hg : AEStronglyMeasurable g (gaussianReal 0 v)) :
    ∫ w, g (Δ w) ∂W = ∫ x, g x ∂gaussianReal 0 v :=
  hlaw.integral_comp hg

private lemma q139 {W : Measure Paths} (hW : wiener W)
    {T s : ℝ≥0} (hs_lt : s < T) {R : ℝ} (hR : 0 < R) {F : ℝ × ℝ → ℝ} (sb : SmoothBox T R F)
    {A' : Set Paths} (hA'_past : @MeasurableSet Paths (past s) A')
    (hA'_zero : ∀ w ∈ A', w 0 = 0)
    {ε δu δb δ : ℝ} (hε : 0 < ε) (hδ_pos : 0 < δ) (hδ_le_r₀ : δ ≤ sb.r₀)
    (hδ_lt_u : δ < δu) (hδ_lt_b : δ < δb)
    (hδu : ∀ p ∈ Icc (0 : ℝ) (T : ℝ) ×ˢ Icc (-sb.B) sb.B,
      ∀ q ∈ Icc (0 : ℝ) (T : ℝ) ×ˢ Icc (-sb.B) sb.B,
      dist p q < δu → dist (q114 F p) (q114 F q) < ε)
    (hδb : ∀ p ∈ Icc (0 : ℝ) (T : ℝ) ×ˢ Icc (-sb.B) sb.B,
      ∀ q ∈ Icc (0 : ℝ) (T : ℝ) ×ˢ Icc (-sb.B) sb.B,
      dist p q < δb → dist (q116 F p) (q116 F q) < ε)
    (N : ℕ) (hhδ : (q130 s T N : ℝ) ≤ δ) (k : ℕ) (hk : k ∈ Finset.range (N + 1)) :
    |∫ w, (A' ∩ {w : Paths | q131 s T N k < halt T R (squarePath w)}).indicator
        (q132 T sb.B F s N k) w ∂W| ≤
      2 * ε * (q130 s T N : ℝ) +
        ((2 * sb.MG + ((T : ℝ) - (s : ℝ)) * sb.ML + ((T : ℝ) - (s : ℝ)) * sb.Mbb) * q97 / δ ^ 4 +
          (sb.Mbb / 2) * q97 / δ ^ 2) * (q130 s T N : ℝ) ^ 2 := by
  have : IsProbabilityMeasure W := hW.isGaussianProcess.isProbabilityMeasure
  have hs : s ≤ T := hs_lt.le
  have hL_pos : (0 : ℝ) < (T : ℝ) - (s : ℝ) := sub_pos.mpr (by exact_mod_cast hs_lt)
  let Q : Set (ℝ × ℝ) := Icc (0 : ℝ) (T : ℝ) ×ˢ Icc (-sb.B) sb.B
  let E : Set Paths := A' ∩ {w : Paths | q131 s T N k < halt T R (squarePath w)}
  have hE_past : @MeasurableSet Paths (past (q131 s T N k)) E :=
    (q88 (le_self_add : s ≤ q131 s T N k) A' hA'_past).inter
      ((q94 T (q131 s T N k) R).preimage (q90 _))
  have hE_borel : MeasurableSet E := q87 _ _ hE_past
  have hk_le : k ≤ N + 1 := (Finset.mem_range.mp hk).le
  have hk1_le : k + 1 ≤ N + 1 := Finset.mem_range.mp hk
  let u₀ : ℝ := (q131 s T N k : ℝ)
  let u₁ : ℝ := (q131 s T N (k + 1) : ℝ)
  let h : ℝ := (q130 s T N : ℝ)
  have hh_pos : 0 < h := by
    dsimp [h]; rw [q133 hs]; exact div_pos hL_pos (by positivity)
  have hu_diff : u₁ - u₀ = h := by
    dsimp [u₁, u₀, h]; rw [q136 s T N k, NNReal.coe_add]; ring
  have hu₀_mem : u₀ ∈ Icc (0 : ℝ) (T : ℝ) :=
    ⟨(q131 s T N k).coe_nonneg, by exact_mod_cast q134 hs N k hk_le⟩
  have hu₁_mem : u₁ ∈ Icc (0 : ℝ) (T : ℝ) :=
    ⟨(q131 s T N (k + 1)).coe_nonneg, by exact_mod_cast q134 hs N (k + 1) hk1_le⟩
  let Δ : Paths → ℝ := fun w => w (q131 s T N k + q130 s T N) - w (q131 s T N k)
  let b : Paths → ℝ := fun w => w (q131 s T N k)
  let f1 : Paths → ℝ := fun w => E.indicator (fun w => q121 T sb.B F (u₁, b w)) w
  let g1 : ℝ → ℝ := fun x => ({y : ℝ | |y| ≤ δ}).indicator (fun y => y) x
  let f2 : Paths → ℝ := fun w => E.indicator (fun w => (1 / 2) * q122 T sb.B F (u₀, b w)) w
  let g2 : ℝ → ℝ := fun x => x ^ 2 - h
  have hf1_past : @Measurable Paths ℝ (past (q131 s T N k)) inferInstance f1 :=
    (sb.hGbcl_cont.measurable.comp (measurable_const.prodMk (q89 le_rfl))).indicator hE_past
  have hf2_past : @Measurable Paths ℝ (past (q131 s T N k)) inferInstance f2 :=
    (measurable_const.mul (sb.hGbbcl_cont.measurable.comp
      (measurable_const.prodMk (q89 le_rfl)))).indicator hE_past
  have hg1_meas : Measurable g1 :=
    measurable_id.indicator (measurableSet_le measurable_abs measurable_const)
  have hg2_meas : Measurable g2 := (measurable_id.pow_const 2).sub measurable_const
  have hlawΔ : HasLaw Δ (gaussianReal 0 (q130 s T N)) W := q109 hW (q131 s T N k) (q130 s T N)
  have hΔ_meas : Measurable Δ := (continuous_eval_const _).measurable.sub (continuous_eval_const _).measurable
  have hmart1 : ∫ w, f1 w * g1 (Δ w) ∂W = 0 := by
    have hind := q108 hW (h := q130 s T N) hf1_past hg1_meas
    have hf1_m : AEStronglyMeasurable f1 W := (hf1_past.mono (q87 _) le_rfl).aestronglyMeasurable
    have hg1_m : AEStronglyMeasurable (fun w => g1 (Δ w)) W := (hg1_meas.comp hΔ_meas).aestronglyMeasurable
    rw [hind.integral_fun_mul_eq_mul_integral hf1_m hg1_m]
    have h0 : ∫ w, g1 (Δ w) ∂W = 0 := by
      rw [q138 hlawΔ hg1_meas.aestronglyMeasurable]
      exact q102 (q130 s T N) δ
    rw [h0, mul_zero]
  have hmart2 : ∫ w, f2 w * g2 (Δ w) ∂W = 0 := by
    have hind := q108 hW (h := q130 s T N) hf2_past hg2_meas
    have hf2_m : AEStronglyMeasurable f2 W := (hf2_past.mono (q87 _) le_rfl).aestronglyMeasurable
    have hg2_m : AEStronglyMeasurable (fun w => g2 (Δ w)) W := (hg2_meas.comp hΔ_meas).aestronglyMeasurable
    rw [hind.integral_fun_mul_eq_mul_integral hf2_m hg2_m]
    have h0 : ∫ w, g2 (Δ w) ∂W = 0 := by
      rw [q138 hlawΔ hg2_meas.aestronglyMeasurable]
      dsimp [g2]
      have hsq : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 (q130 s T N)) :=
        (memLp_id_gaussianReal 2).integrable_sq
      rw [integral_sub hsq (integrable_const h),
        q101, integral_const, probReal_univ, one_smul, sub_self]
    rw [h0, mul_zero]
  have hint_step : Integrable (E.indicator (q132 T sb.B F s N k)) W := by
    have hm : Measurable (q132 T sb.B F s N k) := by
      unfold q132
      exact ((sb.hGcl_cont.measurable.comp (measurable_const.prodMk (continuous_eval_const _).measurable)).sub
        (sb.hGcl_cont.measurable.comp (measurable_const.prodMk (continuous_eval_const _).measurable))).sub
        (measurable_const.mul (sb.hGLcl_cont.measurable.comp (measurable_const.prodMk (continuous_eval_const _).measurable)))
    refine (Integrable.of_bound hm.aestronglyMeasurable (2 * sb.MG + h * sb.ML) (ae_of_all _ fun w => ?_)).indicator hE_borel
    have h1 := sb.hGcl_bound ((q131 s T N (k + 1) : ℝ), w (q131 s T N (k + 1)))
    have h2 := sb.hGcl_bound ((q131 s T N k : ℝ), w (q131 s T N k))
    have h3 := sb.hGLcl_bound ((q131 s T N k : ℝ), w (q131 s T N k))
    calc ‖q132 T sb.B F s N k w‖
        ≤ ‖q120 T sb.B F ((q131 s T N (k + 1) : ℝ), w (q131 s T N (k + 1))) -
            q120 T sb.B F ((q131 s T N k : ℝ), w (q131 s T N k))‖ +
          ‖h * q123 T sb.B F ((q131 s T N k : ℝ), w (q131 s T N k))‖ := norm_sub_le _ _
      _ ≤ (sb.MG + sb.MG) + h * sb.ML := by
          gcongr
          · exact (norm_sub_le _ _).trans (add_le_add h1 h2)
          · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hh_pos.le]
            exact mul_le_mul_of_nonneg_left h3 hh_pos.le
      _ = 2 * sb.MG + h * sb.ML := by ring
  have hint_m1 : Integrable (fun w => f1 w * g1 (Δ w)) W := by
    have hm : Measurable (fun w => f1 w * g1 (Δ w)) :=
      (hf1_past.mono (q87 _) le_rfl).mul (hg1_meas.comp hΔ_meas)
    refine Integrable.of_bound hm.aestronglyMeasurable (sb.Mb * δ) (ae_of_all _ fun w => ?_)
    rw [norm_mul]
    have hf1b : ‖f1 w‖ ≤ sb.Mb := by
      by_cases hw : w ∈ E
      · simp only [f1, Set.indicator_of_mem hw]; exact sb.hGbcl_bound _
      · simp only [f1, Set.indicator_of_notMem hw, norm_zero]; exact sb.hMb0
    have hg1b : ‖g1 (Δ w)‖ ≤ δ := by
      rw [Real.norm_eq_abs]
      by_cases hx : |Δ w| ≤ δ
      · dsimp [g1]
        rw [Set.indicator_of_mem (show Δ w ∈ {y : ℝ | |y| ≤ δ} from hx)]
        exact hx
      · dsimp [g1]
        rw [Set.indicator_of_notMem (show Δ w ∉ {y : ℝ | |y| ≤ δ} from hx), abs_zero]
        exact hδ_pos.le
    exact mul_le_mul hf1b hg1b (norm_nonneg _) sb.hMb0
  have hΔ2_int : Integrable (fun w => (Δ w) ^ 2) W :=
    q137 hlawΔ (memLp_id_gaussianReal 2).integrable_sq
  have hint_m2 : Integrable (fun w => f2 w * g2 (Δ w)) W := by
    have hm : Measurable (fun w => f2 w * g2 (Δ w)) :=
      (hf2_past.mono (q87 _) le_rfl).mul (hg2_meas.comp hΔ_meas)
    have hdom : Integrable (fun w => (sb.Mbb / 2) * ((Δ w) ^ 2 + h)) W :=
      (hΔ2_int.add (integrable_const h)).const_mul (sb.Mbb / 2)
    refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [norm_mul]
    have hf2b : ‖f2 w‖ ≤ sb.Mbb / 2 := by
      by_cases hw : w ∈ E
      · simp only [f2, Set.indicator_of_mem hw, norm_mul, Real.norm_eq_abs,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have := sb.hGbbcl_bound (u₀, b w)
        rw [Real.norm_eq_abs] at this
        linarith
      · simp only [f2, Set.indicator_of_notMem hw, norm_zero]; have := sb.hMbb0; positivity
    have hg2b : ‖g2 (Δ w)‖ ≤ (Δ w) ^ 2 + h := by
      calc ‖(Δ w) ^ 2 - h‖ ≤ ‖(Δ w) ^ 2‖ + ‖h‖ := norm_sub_le _ _
        _ = (Δ w) ^ 2 + h := by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_of_nonneg hh_pos.le]
    exact mul_le_mul hf2b hg2b (norm_nonneg _) (by have := sb.hMbb0; positivity)
  have heq_sub : ∫ w, E.indicator (q132 T sb.B F s N k) w ∂W =
      ∫ w, (E.indicator (q132 T sb.B F s N k) w - f1 w * g1 (Δ w) - f2 w * g2 (Δ w)) ∂W := by
    have h12 : Integrable (fun w => E.indicator (q132 T sb.B F s N k) w - f1 w * g1 (Δ w)) W :=
      hint_step.sub hint_m1
    rw [integral_sub h12 hint_m2, integral_sub hint_step hint_m1,
      hmart1, hmart2, sub_zero, sub_zero]
  let K₀ : ℝ := 2 * sb.MG + ((T : ℝ) - (s : ℝ)) * sb.ML + ((T : ℝ) - (s : ℝ)) * sb.Mbb
  have hK0_nn : 0 ≤ K₀ := by
    have := sb.hMG0; have := sb.hML0; have := sb.hMbb0; dsimp [K₀]; positivity
  let U : Paths → ℝ := fun w =>
    ε * h + ε * (Δ w) ^ 2 +
      K₀ * ({y : ℝ | δ < |y|}).indicator (fun _ => (1 : ℝ)) (Δ w) +
      (sb.Mbb / 2) * ({y : ℝ | δ < |y|}).indicator (fun y => y ^ 2) (Δ w)
  have hpt_bound : ∀ w : Paths,
      |E.indicator (q132 T sb.B F s N k) w - f1 w * g1 (Δ w) - f2 w * g2 (Δ w)| ≤ U w := by
    intro w
    by_cases hw : w ∈ E
    · have hw_tau : q131 s T N k < halt T R (squarePath w) := hw.2
      have hw0 : w 0 = 0 := hA'_zero w hw.1
      have hy0 : squarePath w 0 < R := by change w 0 * w 0 < R; rw [hw0, mul_zero]; exact hR
      have hbw_sq : (b w) ^ 2 ≤ R := by
        simpa [b, sq, squarePath] using q93 hy0 hw_tau.le
      have hbw_abs : |b w| ≤ Real.sqrt R := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hbw_sq
      have hbw_B : |b w| ≤ sb.B := by rw [sb.hB_eq]; linarith [sb.hr₀_pos]
      have hwt1 : w (q131 s T N (k + 1)) = b w + Δ w := by
        dsimp [b, Δ]; rw [q136 s T N k]; ring
      simp only [Set.indicator_of_mem hw, f1, f2, g1, g2]
      by_cases hΔ : |Δ w| ≤ δ
      · have hbwΔ_B : |b w + Δ w| ≤ sb.B := by
          calc |b w + Δ w| ≤ |b w| + |Δ w| := abs_add_le _ _
            _ ≤ Real.sqrt R + sb.r₀ := add_le_add hbw_abs (hΔ.trans hδ_le_r₀)
            _ = sb.B := sb.hB_eq.symm
        have hGcl1 : q120 T sb.B F (u₁, w (q131 s T N (k + 1))) = q113 F (u₁, b w + Δ w) := by
          rw [hwt1]; simp [q120, q125 hu₁_mem.1 hu₁_mem.2, q127 hbwΔ_B]
        have hGcl0 : q120 T sb.B F (u₀, b w) = q113 F (u₀, b w) := by
          simp [q120, q125 hu₀_mem.1 hu₀_mem.2, q127 hbw_B]
        have hGLcl0 : q123 T sb.B F (u₀, b w) = q114 F (u₀, b w) + (1 / 2) * q116 F (u₀, b w) := by
          simp [q123, q117, q125 hu₀_mem.1 hu₀_mem.2, q127 hbw_B]
        have hGbcl1 : q121 T sb.B F (u₁, b w) = q115 F (u₁, b w) := by
          simp [q121, q125 hu₁_mem.1 hu₁_mem.2, q127 hbw_B]
        have hGbbcl0 : q122 T sb.B F (u₀, b w) = q116 F (u₀, b w) := by
          simp [q122, q125 hu₀_mem.1 hu₀_mem.2, q127 hbw_B]
        have htime_bound : |q113 F (u₁, b w) - q113 F (u₀, b w) - h * q114 F (u₀, b w)| ≤ ε * h := by
          have hderiv_v : ∀ v ∈ uIcc u₀ u₁, HasDerivAt (fun x => q113 F (x, b w)) (q114 F (v, b w)) v := by
            intro v hv
            rw [uIcc_of_le (by linarith : u₀ ≤ u₁)] at hv
            have hvQ : (v, b w) ∈ Q := ⟨⟨hu₀_mem.1.trans hv.1, hv.2.trans hu₁_mem.2⟩, abs_le.mp hbw_B⟩
            have hcd := (sb.hG_smooth (v, b w) hvQ).comp v (contDiffAt_id.prodMk contDiffAt_const)
            exact (hcd.differentiableAt (by norm_num)).hasDerivAt
          have hcont_v : ContinuousOn (fun v => q114 F (v, b w)) (uIcc u₀ u₁) := by
            rw [uIcc_of_le (by linarith : u₀ ≤ u₁)]
            exact sb.hGu_cont.comp (continuousOn_id.prodMk continuousOn_const) fun v hv =>
              ⟨⟨hu₀_mem.1.trans hv.1, hv.2.trans hu₁_mem.2⟩, abs_le.mp hbw_B⟩
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_v hcont_v.intervalIntegrable
          have hsub_eq : q113 F (u₁, b w) - q113 F (u₀, b w) - h * q114 F (u₀, b w) =
              ∫ v in u₀..u₁, (q114 F (v, b w) - q114 F (u₀, b w)) := by
            rw [intervalIntegral.integral_sub hcont_v.intervalIntegrable intervalIntegrable_const,
              hftc, intervalIntegral.integral_const, smul_eq_mul, hu_diff]
          rw [hsub_eq, ← Real.norm_eq_abs]
          have hnb := intervalIntegral.norm_integral_le_of_norm_le_const (a := u₀) (b := u₁)
            (C := ε) (f := fun v => q114 F (v, b w) - q114 F (u₀, b w)) fun v hv => by
              rw [uIoc_of_le (by linarith : u₀ ≤ u₁)] at hv
              have hvQ : (v, b w) ∈ Q := ⟨⟨hu₀_mem.1.trans hv.1.le, hv.2.trans hu₁_mem.2⟩, abs_le.mp hbw_B⟩
              have huQ : (u₀, b w) ∈ Q := ⟨hu₀_mem, abs_le.mp hbw_B⟩
              have hdist : dist (v, b w) (u₀, b w) < δu := by
                rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
                  abs_of_nonneg (by linarith [hv.1])]
                linarith [hv.2, hu_diff, hhδ, hδ_lt_u]
              simpa [Real.norm_eq_abs, Real.dist_eq] using (hδu _ hvQ _ huQ hdist).le
          rw [hu_diff, abs_of_nonneg hh_pos.le] at hnb
          exact hnb
        have hspace_bound : |q113 F (u₁, b w + Δ w) - q113 F (u₁, b w) - Δ w * q115 F (u₁, b w) -
            (1 / 2) * (Δ w) ^ 2 * q116 F (u₁, b w)| ≤ (ε / 2) * (Δ w) ^ 2 := by
          have hseg_mem : ∀ t ∈ Icc (0 : ℝ) 1, (u₁, b w + t * Δ w) ∈ Q := fun t ht => by
            have hseg_B : |b w + t * Δ w| ≤ sb.B := by
              calc |b w + t * Δ w| ≤ |b w| + |t * Δ w| := abs_add_le _ _
                _ = |b w| + t * |Δ w| := by rw [abs_mul, abs_of_nonneg ht.1]
                _ ≤ Real.sqrt R + 1 * sb.r₀ := add_le_add hbw_abs
                    (mul_le_mul ht.2 (hΔ.trans hδ_le_r₀) (abs_nonneg _) zero_le_one)
                _ = sb.B := by rw [sb.hB_eq]; ring
            exact ⟨hu₁_mem, abs_le.mp hseg_B⟩
          have hcd_seg : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (fun z => q113 F (u₁, z)) (b w + t * Δ w) :=
            fun t ht => (sb.hG_smooth _ (hseg_mem t ht)).comp _ (contDiffAt_const.prodMk contDiffAt_id)
          have htay := q106 hcd_seg
          change |q113 F (u₁, b w + Δ w) - q113 F (u₁, b w) - Δ w * deriv (fun z => q113 F (u₁, z)) (b w) -
            (1 / 2) * (Δ w) ^ 2 * deriv (deriv (fun z => q113 F (u₁, z))) (b w)| ≤ _
          rw [htay, abs_mul, abs_of_nonneg (sq_nonneg _)]
          have hint_le : |∫ t in (0 : ℝ)..(1 : ℝ),
              (1 - t) * (deriv (deriv (fun z => q113 F (u₁, z))) (b w + t * Δ w) -
                deriv (deriv (fun z => q113 F (u₁, z))) (b w))| ≤ ε / 2 := by
            have hcont_t : ContinuousOn (fun t : ℝ =>
                (1 - t) * (deriv (deriv (fun z => q113 F (u₁, z))) (b w + t * Δ w) -
                  deriv (deriv (fun z => q113 F (u₁, z))) (b w))) (Icc 0 1) := by
              have h1 : ContinuousOn (fun t : ℝ => q116 F (u₁, b w + t * Δ w)) (Icc 0 1) :=
                sb.hGbb_cont.comp (continuousOn_const.prodMk
                  (continuousOn_const.add (continuousOn_id.mul continuousOn_const))) hseg_mem
              exact (continuousOn_const.sub continuousOn_id).mul (h1.sub continuousOn_const)
            have hhalf : ∫ t in (0 : ℝ)..(1 : ℝ), (1 - t) * ε = ε / 2 := by
              have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := (1 : ℝ))
                (f := fun t : ℝ => (t - t ^ 2 / 2) * ε) (f' := fun t : ℝ => (1 - t) * ε)
                (fun t _ => (((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).mul_const ε).congr_deriv (by ring))
                (((continuousOn_const.sub continuousOn_id).mul continuousOn_const).intervalIntegrable)
              linarith [show ((1 : ℝ) - 1 ^ 2 / 2) * ε - ((0 : ℝ) - 0 ^ 2 / 2) * ε = ε / 2 by ring]
            rw [← Real.norm_eq_abs, ← hhalf]
            refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0 : ℝ) ≤ 1)).trans ?_
            apply intervalIntegral.integral_mono_on (by norm_num)
              (hcont_t.norm.intervalIntegrable_of_Icc (by norm_num))
              (((continuousOn_const.sub continuousOn_id).mul continuousOn_const).intervalIntegrable)
            intro t ht
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [ht.2])]
            apply mul_le_mul_of_nonneg_left _ (by linarith [ht.2])
            have hp1 : (u₁, b w + t * Δ w) ∈ Q := hseg_mem t ht
            have hp2 : (u₁, b w) ∈ Q := ⟨hu₁_mem, abs_le.mp hbw_B⟩
            have hdist : dist (u₁, b w + t * Δ w) (u₁, b w) < δb := by
              rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
              have : |b w + t * Δ w - b w| = t * |Δ w| := by
                rw [show b w + t * Δ w - b w = t * Δ w by ring, abs_mul, abs_of_nonneg ht.1]
              rw [this]
              calc t * |Δ w| ≤ 1 * δ := mul_le_mul ht.2 hΔ (abs_nonneg _) zero_le_one
                _ = δ := one_mul δ
                _ < δb := hδ_lt_b
            simpa [q116, Real.dist_eq] using (hδb _ hp1 _ hp2 hdist).le
          calc (Δ w) ^ 2 * |∫ t in (0 : ℝ)..(1 : ℝ), _| ≤ (Δ w) ^ 2 * (ε / 2) :=
                mul_le_mul_of_nonneg_left hint_le (sq_nonneg _)
            _ = (ε / 2) * (Δ w) ^ 2 := by ring
        have hbb_shift : |q116 F (u₁, b w) - q116 F (u₀, b w)| ≤ ε := by
          have hp1 : (u₁, b w) ∈ Q := ⟨hu₁_mem, abs_le.mp hbw_B⟩
          have hp2 : (u₀, b w) ∈ Q := ⟨hu₀_mem, abs_le.mp hbw_B⟩
          have hdist : dist (u₁, b w) (u₀, b w) < δb := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, hu_diff,
              abs_of_nonneg hh_pos.le]
            exact lt_of_le_of_lt hhδ hδ_lt_b
          simpa [Real.dist_eq] using (hδb _ hp1 _ hp2 hdist).le
        dsimp [q132, u₀, u₁, h] at hGcl1 hGcl0 hGLcl0 hGbcl1 hGbbcl0 ⊢
        rw [Set.indicator_of_mem (show Δ w ∈ {y : ℝ | |y| ≤ δ} from hΔ),
          hGcl1, hGcl0, hGLcl0, hGbcl1, hGbbcl0]
        have hdecomp : q113 F (u₁, b w + Δ w) - q113 F (u₀, b w) -
            h * (q114 F (u₀, b w) + 1 / 2 * q116 F (u₀, b w)) -
            q115 F (u₁, b w) * Δ w - 1 / 2 * q116 F (u₀, b w) * ((Δ w) ^ 2 - h) =
            (q113 F (u₁, b w) - q113 F (u₀, b w) - h * q114 F (u₀, b w)) +
            (q113 F (u₁, b w + Δ w) - q113 F (u₁, b w) - Δ w * q115 F (u₁, b w) -
              1 / 2 * (Δ w) ^ 2 * q116 F (u₁, b w)) +
            (1 / 2) * (Δ w) ^ 2 * (q116 F (u₁, b w) - q116 F (u₀, b w)) := by ring
        rw [hdecomp]
        have hU_ge : ε * h + ε * (Δ w) ^ 2 ≤ U w := by
          dsimp [U]
          have h1 : 0 ≤ K₀ * ({y : ℝ | δ < |y|}).indicator (fun _ => (1 : ℝ)) (Δ w) :=
            mul_nonneg hK0_nn (Set.indicator_apply_nonneg fun _ => zero_le_one)
          have h2 : 0 ≤ (sb.Mbb / 2) * ({y : ℝ | δ < |y|}).indicator (fun y => y ^ 2) (Δ w) :=
            mul_nonneg (by have := sb.hMbb0; positivity) (Set.indicator_apply_nonneg fun _ => sq_nonneg _)
          linarith
        refine le_trans ?_ hU_ge
        have h3 : |(1 / 2) * (Δ w) ^ 2 * (q116 F (u₁, b w) - q116 F (u₀, b w))| ≤ (ε / 2) * (Δ w) ^ 2 := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          calc 1 / 2 * (Δ w) ^ 2 * |q116 F (u₁, b w) - q116 F (u₀, b w)|
              ≤ 1 / 2 * (Δ w) ^ 2 * ε := mul_le_mul_of_nonneg_left hbb_shift (by positivity)
            _ = (ε / 2) * (Δ w) ^ 2 := by ring
        have htri1 := abs_add_le
          ((q113 F (u₁, b w) - q113 F (u₀, b w) - h * q114 F (u₀, b w)) +
            (q113 F (u₁, b w + Δ w) - q113 F (u₁, b w) - Δ w * q115 F (u₁, b w) -
              1 / 2 * (Δ w) ^ 2 * q116 F (u₁, b w)))
          ((1 / 2) * (Δ w) ^ 2 * (q116 F (u₁, b w) - q116 F (u₀, b w)))
        have htri2 := abs_add_le
          (q113 F (u₁, b w) - q113 F (u₀, b w) - h * q114 F (u₀, b w))
          (q113 F (u₁, b w + Δ w) - q113 F (u₁, b w) - Δ w * q115 F (u₁, b w) -
            1 / 2 * (Δ w) ^ 2 * q116 F (u₁, b w))
        linarith
      · have hΔ_gt : δ < |Δ w| := lt_of_not_ge hΔ
        rw [Set.indicator_of_notMem (show Δ w ∉ {y : ℝ | |y| ≤ δ} from hΔ), mul_zero, sub_zero]
        dsimp [q132, U]
        rw [Set.indicator_of_mem (show Δ w ∈ {y : ℝ | δ < |y|} from hΔ_gt),
          Set.indicator_of_mem (show Δ w ∈ {y : ℝ | δ < |y|} from hΔ_gt), mul_one]
        have h1 : |q120 T sb.B F (u₁, w (q131 s T N (k + 1)))| ≤ sb.MG := by
          simpa [Real.norm_eq_abs] using sb.hGcl_bound (u₁, w (q131 s T N (k + 1)))
        have h2 : |q120 T sb.B F (u₀, b w)| ≤ sb.MG := by
          simpa [Real.norm_eq_abs] using sb.hGcl_bound (u₀, b w)
        have h3 : |q123 T sb.B F (u₀, b w)| ≤ sb.ML := by
          simpa [Real.norm_eq_abs] using sb.hGLcl_bound (u₀, b w)
        have h4 : |q122 T sb.B F (u₀, b w)| ≤ sb.Mbb := by
          simpa [Real.norm_eq_abs] using sb.hGbbcl_bound (u₀, b w)
        have hh_le_L : h ≤ (T : ℝ) - (s : ℝ) := by
          dsimp [h]; rw [q133 hs]
          exact div_le_self hL_pos.le (by linarith)
        have htri : |q120 T sb.B F (u₁, w (q131 s T N (k + 1))) - q120 T sb.B F (u₀, b w) -
            h * q123 T sb.B F (u₀, b w) - (1 / 2) * q122 T sb.B F (u₀, b w) * ((Δ w) ^ 2 - h)| ≤
            |q120 T sb.B F (u₁, w (q131 s T N (k + 1)))| + |q120 T sb.B F (u₀, b w)| +
            h * |q123 T sb.B F (u₀, b w)| +
            (1 / 2) * |q122 T sb.B F (u₀, b w)| * (Δ w) ^ 2 +
            (1 / 2) * |q122 T sb.B F (u₀, b w)| * h := by
          have heq : q120 T sb.B F (u₁, w (q131 s T N (k + 1))) - q120 T sb.B F (u₀, b w) -
              h * q123 T sb.B F (u₀, b w) - (1 / 2) * q122 T sb.B F (u₀, b w) * ((Δ w) ^ 2 - h) =
              (q120 T sb.B F (u₁, w (q131 s T N (k + 1))) + (-q120 T sb.B F (u₀, b w))) +
              ((-h * q123 T sb.B F (u₀, b w)) +
                ((-(1 / 2) * q122 T sb.B F (u₀, b w) * (Δ w) ^ 2) +
                  (1 / 2) * q122 T sb.B F (u₀, b w) * h)) := by ring
          rw [heq]
          have t1 := abs_add_le
            (q120 T sb.B F (u₁, w (q131 s T N (k + 1))) + (-q120 T sb.B F (u₀, b w)))
            ((-h * q123 T sb.B F (u₀, b w)) +
              ((-(1 / 2) * q122 T sb.B F (u₀, b w) * (Δ w) ^ 2) +
                (1 / 2) * q122 T sb.B F (u₀, b w) * h))
          have t2 := abs_add_le (q120 T sb.B F (u₁, w (q131 s T N (k + 1)))) (-q120 T sb.B F (u₀, b w))
          have t3 := abs_add_le (-h * q123 T sb.B F (u₀, b w))
            ((-(1 / 2) * q122 T sb.B F (u₀, b w) * (Δ w) ^ 2) +
              (1 / 2) * q122 T sb.B F (u₀, b w) * h)
          have t4 := abs_add_le (-(1 / 2) * q122 T sb.B F (u₀, b w) * (Δ w) ^ 2)
            ((1 / 2) * q122 T sb.B F (u₀, b w) * h)
          simp only [abs_neg, abs_mul, abs_of_nonneg hh_pos.le,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg (sq_nonneg (Δ w))] at t2 t3 t4
          linarith
        have hK : |q120 T sb.B F (u₁, w (q131 s T N (k + 1)))| + |q120 T sb.B F (u₀, b w)| +
            h * |q123 T sb.B F (u₀, b w)| + (1 / 2) * |q122 T sb.B F (u₀, b w)| * h ≤ K₀ := by
          have hm1 : h * |q123 T sb.B F (u₀, b w)| ≤ ((T : ℝ) - (s : ℝ)) * sb.ML :=
            mul_le_mul hh_le_L h3 (abs_nonneg _) hL_pos.le
          have hm2 : |q122 T sb.B F (u₀, b w)| * h ≤ sb.Mbb * ((T : ℝ) - (s : ℝ)) :=
            mul_le_mul h4 hh_le_L hh_pos.le sb.hMbb0
          have hm3 : 0 ≤ ((T : ℝ) - (s : ℝ)) * sb.Mbb := mul_nonneg hL_pos.le sb.hMbb0
          dsimp [K₀]
          linarith only [h1, h2, hm1, hm2, hm3]
        have hsqb : (1 / 2) * |q122 T sb.B F (u₀, b w)| * (Δ w) ^ 2 ≤ (sb.Mbb / 2) * (Δ w) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith only [h4]) (sq_nonneg (Δ w))
        have hpos_eps : 0 ≤ ε * h + ε * (Δ w) ^ 2 := by positivity
        linarith only [htri, hK, hsqb, hpos_eps]
    · simp only [Set.indicator_of_notMem hw, f1, f2, zero_mul, sub_self, abs_zero]
      dsimp [U]
      have h1 : 0 ≤ K₀ * ({y : ℝ | δ < |y|}).indicator (fun _ => (1 : ℝ)) (Δ w) :=
        mul_nonneg hK0_nn (Set.indicator_apply_nonneg fun _ => zero_le_one)
      have h2 : 0 ≤ (sb.Mbb / 2) * ({y : ℝ | δ < |y|}).indicator (fun y => y ^ 2) (Δ w) :=
        mul_nonneg (by have := sb.hMbb0; positivity) (Set.indicator_apply_nonneg fun _ => sq_nonneg _)
      have h3 : 0 ≤ ε * h + ε * (Δ w) ^ 2 := by positivity
      linarith
  have hi1 : Integrable (fun w => ({y : ℝ | δ < |y|}).indicator (fun _ => (1 : ℝ)) (Δ w)) W :=
    q137 hlawΔ
      ((integrable_const 1).indicator (measurableSet_lt measurable_const measurable_abs))
  have hi2 : Integrable (fun w => ({y : ℝ | δ < |y|}).indicator (fun y => y ^ 2) (Δ w)) W :=
    q137 hlawΔ
      ((memLp_id_gaussianReal 2).integrable_sq.indicator (measurableSet_lt measurable_const measurable_abs))
  have hU_int : Integrable U W :=
    (((integrable_const (ε * h)).add (hΔ2_int.const_mul ε)).add (hi1.const_mul K₀)).add
      (hi2.const_mul (sb.Mbb / 2))
  rw [heq_sub]
  calc |∫ w, (E.indicator (q132 T sb.B F s N k) w - f1 w * g1 (Δ w) - f2 w * g2 (Δ w)) ∂W|
      ≤ ∫ w, |E.indicator (q132 T sb.B F s N k) w - f1 w * g1 (Δ w) - f2 w * g2 (Δ w)| ∂W :=
        abs_integral_le_integral_abs
    _ ≤ ∫ w, U w ∂W :=
        integral_mono ((hint_step.sub hint_m1).sub hint_m2).abs hU_int hpt_bound
    _ ≤ 2 * ε * h + (K₀ * q97 / δ ^ 4 + (sb.Mbb / 2) * q97 / δ ^ 2) * h ^ 2 := by
        have hU1 : ∫ w, U w ∂W =
            (∫ w, (ε * h + ε * (Δ w) ^ 2 + K₀ * ({y : ℝ | δ < |y|}).indicator (fun _ => (1 : ℝ)) (Δ w)) ∂W) +
            ∫ w, (sb.Mbb / 2) * ({y : ℝ | δ < |y|}).indicator (fun y => y ^ 2) (Δ w) ∂W :=
          integral_add (((integrable_const (ε * h)).add (hΔ2_int.const_mul ε)).add (hi1.const_mul K₀))
            (hi2.const_mul (sb.Mbb / 2))
        have hU2 : ∫ w, (ε * h + ε * (Δ w) ^ 2 + K₀ * ({y : ℝ | δ < |y|}).indicator (fun _ => (1 : ℝ)) (Δ w)) ∂W =
            (∫ w, (ε * h + ε * (Δ w) ^ 2) ∂W) +
            ∫ w, K₀ * ({y : ℝ | δ < |y|}).indicator (fun _ => (1 : ℝ)) (Δ w) ∂W :=
          integral_add ((integrable_const (ε * h)).add (hΔ2_int.const_mul ε)) (hi1.const_mul K₀)
        have hU3 : ∫ w, (ε * h + ε * (Δ w) ^ 2) ∂W =
            (∫ _w, (ε * h) ∂W) + ∫ w, ε * (Δ w) ^ 2 ∂W :=
          integral_add (integrable_const (ε * h)) (hΔ2_int.const_mul ε)
        rw [hU1, hU2, hU3, integral_const, probReal_univ, one_smul,
          integral_const_mul, integral_const_mul, integral_const_mul]
        have hIΔ2 : ∫ w, (Δ w) ^ 2 ∂W = h := by
          rw [q138 hlawΔ (g := fun x : ℝ => x ^ 2) (continuous_pow 2).aestronglyMeasurable]
          exact q101 (q130 s T N)
        have hI1 : ∫ w, ({y : ℝ | δ < |y|}).indicator (fun _ => (1 : ℝ)) (Δ w) ∂W ≤ q97 * h ^ 2 / δ ^ 4 := by
          rw [q138 hlawΔ (g := ({y : ℝ | δ < |y|}).indicator (fun _ => (1 : ℝ)))
            ((measurable_const.indicator (measurableSet_lt measurable_const measurable_abs)).aestronglyMeasurable)]
          exact q103 (q130 s T N) hδ_pos
        have hI2 : ∫ w, ({y : ℝ | δ < |y|}).indicator (fun y => y ^ 2) (Δ w) ∂W ≤ q97 * h ^ 2 / δ ^ 2 := by
          rw [q138 hlawΔ (g := ({y : ℝ | δ < |y|}).indicator (fun y => y ^ 2))
            (((measurable_id.pow_const 2).indicator (measurableSet_lt measurable_const measurable_abs)).aestronglyMeasurable)]
          exact q104 (q130 s T N) hδ_pos
        rw [hIΔ2]
        have hM1 := mul_le_mul_of_nonneg_left hI1 hK0_nn
        have hM2 := mul_le_mul_of_nonneg_left hI2 (by have := sb.hMbb0; positivity : (0 : ℝ) ≤ sb.Mbb / 2)
        have hring : K₀ * (q97 * h ^ 2 / δ ^ 4) + (sb.Mbb / 2) * (q97 * h ^ 2 / δ ^ 2) =
            (K₀ * q97 / δ ^ 4 + (sb.Mbb / 2) * q97 / δ ^ 2) * h ^ 2 := by ring
        linarith only [hM1, hM2, hring]

private lemma q140 {W : Measure Paths} (hW : wiener W)
    {T s : ℝ≥0} (hs_lt : s < T) {R : ℝ} {F : ℝ × ℝ → ℝ} (sb : SmoothBox T R F)
    {A' : Set Paths} (hA'_borel : MeasurableSet A') :
    Tendsto (fun N : ℕ => ∫ w,
        (∑ k ∈ Finset.range (N + 1),
          (A' ∩ {w : Paths | q131 s T N k < halt T R (squarePath w)}).indicator
            (q132 T sb.B F s N k) w) ∂W)
      atTop (𝓝 (∫ w in A',
        ((q120 T sb.B F ((halt T R (squarePath w) : ℝ), w (halt T R (squarePath w))) -
          q120 T sb.B F ((halt s R (squarePath w) : ℝ), w (halt s R (squarePath w)))) -
        ∫ u in (halt s R (squarePath w) : ℝ)..(halt T R (squarePath w) : ℝ),
          q123 T sb.B F (u, w u.toNNReal)) ∂W)) := by
  have : IsProbabilityMeasure W := hW.isGaussianProcess.isProbabilityMeasure
  have hs : s ≤ T := hs_lt.le
  have hL_pos : (0 : ℝ) < (T : ℝ) - (s : ℝ) := sub_pos.mpr (by exact_mod_cast hs_lt)
  let E : ℕ → ℕ → Set Paths := fun N k => A' ∩ {w : Paths | q131 s T N k < halt T R (squarePath w)}
  let SN : ℕ → Paths → ℝ := fun N w =>
    ∑ k ∈ Finset.range (N + 1), (E N k).indicator (q132 T sb.B F s N k) w
  let D : Paths → ℝ := fun w =>
    (q120 T sb.B F ((halt T R (squarePath w) : ℝ), w (halt T R (squarePath w))) -
      q120 T sb.B F ((halt s R (squarePath w) : ℝ), w (halt s R (squarePath w)))) -
    ∫ u in (halt s R (squarePath w) : ℝ)..(halt T R (squarePath w) : ℝ),
      q123 T sb.B F (u, w u.toNNReal)
  have hE_borel : ∀ N k, MeasurableSet (E N k) := fun N k =>
    hA'_borel.inter ((q87 _ _ (q94 T (q131 s T N k) R)).preimage q86)
  have hfilt_eq : ∀ (N : ℕ) (τ : ℝ≥0),
      (Finset.range (N + 1)).filter (fun k : ℕ => q131 s T N k < τ) =
        Finset.range ((Finset.range (N + 1)).filter (fun k : ℕ => q131 s T N k < τ)).card := by
    intro N τ
    refine q111 (N + 1) (fun k : ℕ => q131 s T N k < τ) fun k₁ k₂ hlt hk2 => ?_
    have hle : q131 s T N k₁ ≤ q131 s T N k₂ := by
      unfold q131
      have hk12 : (k₁ : ℝ≥0) ≤ (k₂ : ℝ≥0) := by exact_mod_cast hlt.le
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hk12 zero_le)
    exact lt_of_le_of_lt hle hk2
  rw [← integral_indicator hA'_borel]
  apply tendsto_integral_of_dominated_convergence (fun _ => 2 * sb.MG + ((T : ℝ) - (s : ℝ)) * sb.ML)
  · intro N
    have hmeas_SN : Measurable (SN N) := by
      apply Finset.measurable_sum
      intro k _
      have hm : Measurable (q132 T sb.B F s N k) := by
        unfold q132
        exact ((sb.hGcl_cont.measurable.comp (measurable_const.prodMk (continuous_eval_const _).measurable)).sub
          (sb.hGcl_cont.measurable.comp (measurable_const.prodMk (continuous_eval_const _).measurable))).sub
          (measurable_const.mul (sb.hGLcl_cont.measurable.comp (measurable_const.prodMk (continuous_eval_const _).measurable)))
      exact hm.indicator (hE_borel N k)
    exact hmeas_SN.aestronglyMeasurable
  · exact integrable_const _
  · intro N
    filter_upwards with w
    change ‖SN N w‖ ≤ 2 * sb.MG + ((T : ℝ) - (s : ℝ)) * sb.ML
    by_cases hwA : w ∈ A'
    · let τ := halt T R (squarePath w)
      let m := ((Finset.range (N + 1)).filter (fun k : ℕ => q131 s T N k < τ)).card
      have hfilt := hfilt_eq N τ
      have hSN_eq : SN N w =
          (q120 T sb.B F ((q131 s T N m : ℝ), w (q131 s T N m)) -
            q120 T sb.B F ((q131 s T N 0 : ℝ), w (q131 s T N 0))) -
          ∑ k ∈ Finset.range m, (q130 s T N : ℝ) * q123 T sb.B F ((q131 s T N k : ℝ), w (q131 s T N k)) := by
        have h1 : SN N w = ∑ k ∈ Finset.range m, q132 T sb.B F s N k w := by
          dsimp [SN]
          have hmem : ∀ k ∈ Finset.range (N + 1),
              (E N k).indicator (q132 T sb.B F s N k) w = if q131 s T N k < τ then q132 T sb.B F s N k w else 0 := by
            intro k _
            by_cases hlt : q131 s T N k < τ
            · rw [Set.indicator_of_mem (show w ∈ E N k from ⟨hwA, hlt⟩), if_pos hlt]
            · rw [Set.indicator_of_notMem (fun h => hlt h.2), if_neg hlt]
          rw [Finset.sum_congr rfl hmem, ← Finset.sum_filter, hfilt]
        rw [h1]
        dsimp [q132]
        rw [Finset.sum_sub_distrib,
          Finset.sum_range_sub (fun k => q120 T sb.B F ((q131 s T N k : ℝ), w (q131 s T N k)))]
      rw [hSN_eq]
      have hm_le : m ≤ N + 1 := by
        have : Finset.range m ⊆ Finset.range (N + 1) := by rw [← hfilt]; exact Finset.filter_subset _ _
        simpa using Finset.card_le_card this
      have hnorm1 : ‖q120 T sb.B F ((q131 s T N m : ℝ), w (q131 s T N m)) -
          q120 T sb.B F ((q131 s T N 0 : ℝ), w (q131 s T N 0))‖ ≤ 2 * sb.MG := by
        calc _ ≤ ‖q120 T sb.B F ((q131 s T N m : ℝ), w (q131 s T N m))‖ +
              ‖q120 T sb.B F ((q131 s T N 0 : ℝ), w (q131 s T N 0))‖ := norm_sub_le _ _
          _ ≤ sb.MG + sb.MG := add_le_add (sb.hGcl_bound _) (sb.hGcl_bound _)
          _ = 2 * sb.MG := by ring
      have hnorm2 : ‖∑ k ∈ Finset.range m, (q130 s T N : ℝ) * q123 T sb.B F ((q131 s T N k : ℝ), w (q131 s T N k))‖ ≤
          ((T : ℝ) - (s : ℝ)) * sb.ML := by
        calc _ ≤ ∑ k ∈ Finset.range m, ‖(q130 s T N : ℝ) * q123 T sb.B F ((q131 s T N k : ℝ), w (q131 s T N k))‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _k ∈ Finset.range m, (q130 s T N : ℝ) * sb.ML := by
              apply Finset.sum_le_sum
              intro k _
              rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (q130 s T N).coe_nonneg]
              exact mul_le_mul_of_nonneg_left (sb.hGLcl_bound _) (q130 s T N).coe_nonneg
          _ = (m : ℝ) * ((q130 s T N : ℝ) * sb.ML) := by simp
          _ ≤ ((N : ℝ) + 1) * ((q130 s T N : ℝ) * sb.ML) := by
              have hmr : (m : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hm_le
              exact mul_le_mul_of_nonneg_right hmr (mul_nonneg (q130 s T N).coe_nonneg sb.hML0)
          _ = ((T : ℝ) - (s : ℝ)) * sb.ML := by rw [q133 hs]; field_simp
      exact (norm_sub_le _ _).trans (add_le_add hnorm1 hnorm2)
    · have h0 : SN N w = 0 := Finset.sum_eq_zero fun k _ => Set.indicator_of_notMem (fun h => hwA h.1) _
      rw [h0, norm_zero]
      have := sb.hMG0; have := sb.hML0; positivity
  · filter_upwards with w
    change Tendsto (fun N => SN N w) atTop (𝓝 (A'.indicator D w))
    by_cases hwA : w ∈ A'
    · rw [Set.indicator_of_mem hwA]
      let τ := halt T R (squarePath w)
      have hτs : halt s R (squarePath w) = min s τ := q92 hs
      by_cases hτ_le : τ ≤ s
      · have hSN0 : ∀ N, SN N w = 0 := fun N => Finset.sum_eq_zero fun k _ => by
          apply Set.indicator_of_notMem
          intro h
          have hsk : s ≤ q131 s T N k := le_self_add
          exact not_lt_of_ge (hτ_le.trans hsk) h.2
        have hD0 : D w = 0 := by
          dsimp [D]
          rw [hτs, min_eq_right hτ_le, sub_self, intervalIntegral.integral_same, sub_zero]
        simp_rw [hSN0, hD0]
        exact tendsto_const_nhds
      · have hs_lt_τ : s < τ := lt_of_not_ge hτ_le
        have hτ_le_T : τ ≤ T := q0 T R (squarePath w)
        have hD_eq : D w =
            (q120 T sb.B F ((τ : ℝ), w τ) - q120 T sb.B F ((s : ℝ), w s)) -
            ∫ u in (s : ℝ)..(τ : ℝ), q123 T sb.B F (u, w u.toNNReal) := by
          dsimp [D]; rw [hτs, min_eq_left hs_lt_τ.le]
        rw [hD_eq]
        let mN : ℕ → ℕ := fun N => ((Finset.range (N + 1)).filter (fun k : ℕ => q131 s T N k < τ)).card
        have hSN_split : ∀ N, SN N w =
            (q120 T sb.B F ((q131 s T N (mN N) : ℝ), w (q131 s T N (mN N))) -
              q120 T sb.B F ((s : ℝ), w s)) -
            ∑ k ∈ Finset.range (N + 1),
              if (s : ℝ) + (k : ℝ) * (((T : ℝ) - (s : ℝ)) / ((N : ℝ) + 1)) < (τ : ℝ)
              then (((T : ℝ) - (s : ℝ)) / ((N : ℝ) + 1)) *
                q123 T sb.B F ((s : ℝ) + (k : ℝ) * (((T : ℝ) - (s : ℝ)) / ((N : ℝ) + 1)),
                  w ((s : ℝ) + (k : ℝ) * (((T : ℝ) - (s : ℝ)) / ((N : ℝ) + 1))).toNNReal)
              else 0 := by
          intro N
          have hfilt := hfilt_eq N τ
          have h1 : SN N w = ∑ k ∈ Finset.range (mN N), q132 T sb.B F s N k w := by
            dsimp [SN]
            have hmem : ∀ k ∈ Finset.range (N + 1),
                (E N k).indicator (q132 T sb.B F s N k) w = if q131 s T N k < τ then q132 T sb.B F s N k w else 0 := by
              intro k _
              by_cases hlt : q131 s T N k < τ
              · rw [Set.indicator_of_mem (show w ∈ E N k from ⟨hwA, hlt⟩), if_pos hlt]
              · rw [Set.indicator_of_notMem (fun h => hlt h.2), if_neg hlt]
            rw [Finset.sum_congr rfl hmem, ← Finset.sum_filter, hfilt]
          rw [h1]
          dsimp [q132]
          rw [Finset.sum_sub_distrib,
            Finset.sum_range_sub (fun k => q120 T sb.B F ((q131 s T N k : ℝ), w (q131 s T N k)))]
          have ht0 : q131 s T N 0 = s := by simp [q131]
          rw [ht0]
          congr 1
          rw [← hfilt, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro k _
          have hcoe_tk : (q131 s T N k : ℝ) = (s : ℝ) + (k : ℝ) * (((T : ℝ) - (s : ℝ)) / ((N : ℝ) + 1)) := by
            unfold q131
            rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, q133 hs]
          have hlt_iff : q131 s T N k < τ ↔ (s : ℝ) + (k : ℝ) * (((T : ℝ) - (s : ℝ)) / ((N : ℝ) + 1)) < (τ : ℝ) := by
            rw [← hcoe_tk]; exact_mod_cast Iff.rfl
          by_cases hlt : q131 s T N k < τ
          · rw [if_pos hlt, if_pos (hlt_iff.mp hlt), q133 hs, ← hcoe_tk, Real.toNNReal_coe]
          · rw [if_neg hlt, if_neg (mt hlt_iff.mpr hlt)]
        simp_rw [hSN_split]
        have hlim_tau : Tendsto (fun N => q131 s T N (mN N)) atTop (𝓝 τ) := by
          rw [← NNReal.tendsto_coe, tendsto_iff_norm_sub_tendsto_zero]
          refine squeeze_zero (g := fun N : ℕ => (q130 s T N : ℝ)) (fun _ => norm_nonneg _) (fun N => ?_) ?_
          · have hfilt := hfilt_eq N τ
            have hm_pos : 0 < mN N := by
              have h0 : 0 ∈ Finset.range (mN N) := by
                rw [← hfilt, Finset.mem_filter, Finset.mem_range]
                exact ⟨Nat.succ_pos N, by simpa [q131] using hs_lt_τ⟩
              exact Finset.mem_range.mp h0
            have hm_le : mN N ≤ N + 1 := by
              have : Finset.range (mN N) ⊆ Finset.range (N + 1) := by rw [← hfilt]; exact Finset.filter_subset _ _
              simpa using Finset.card_le_card this
            have hlo : q131 s T N (mN N - 1) < τ := by
              have hmem : mN N - 1 ∈ Finset.range (mN N) := Finset.mem_range.mpr (by omega)
              rw [← hfilt, Finset.mem_filter] at hmem
              exact hmem.2
            have hhi : τ ≤ q131 s T N (mN N) := by
              by_cases hfull : mN N = N + 1
              · rw [hfull, q135 hs N]; exact hτ_le_T
              · have hnot : mN N ∉ Finset.range (mN N) := by simp
                rw [← hfilt, Finset.mem_filter, Finset.mem_range] at hnot
                push Not at hnot
                exact hnot (by omega)
            have hstep : (q131 s T N (mN N) : ℝ) - (q131 s T N (mN N - 1) : ℝ) = (q130 s T N : ℝ) := by
              set k := mN N - 1
              have hm1 : mN N = k + 1 := by omega
              rw [hm1, q136 s T N k, NNReal.coe_add]; ring
            rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hhi))]
            have hlo' : (q131 s T N (mN N - 1) : ℝ) < (τ : ℝ) := by exact_mod_cast hlo
            linarith
          · simp_rw [q133 hs]
            have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
            simpa [div_eq_mul_inv] using h1.const_mul ((T : ℝ) - (s : ℝ))
        have hlim1 : Tendsto (fun N => q120 T sb.B F ((q131 s T N (mN N) : ℝ), w (q131 s T N (mN N))) -
            q120 T sb.B F ((s : ℝ), w s))
            atTop (𝓝 (q120 T sb.B F ((τ : ℝ), w τ) - q120 T sb.B F ((s : ℝ), w s))) := by
          have hc : Continuous (fun u : ℝ≥0 => q120 T sb.B F ((u : ℝ), w u)) :=
            sb.hGcl_cont.comp (NNReal.continuous_coe.prodMk w.continuous)
          exact (hc.continuousAt.tendsto.comp hlim_tau).sub tendsto_const_nhds
        have hlim2 := q112
          (f := fun u : ℝ => q123 T sb.B F (u, w u.toNNReal))
          (sb.hGLcl_cont.comp (continuous_id.prodMk (w.continuous.comp continuous_real_toNNReal)))
          (by exact_mod_cast hs_lt_τ.le) (by exact_mod_cast hτ_le_T) (by exact_mod_cast hs_lt)
        exact hlim1.sub hlim2
    · rw [Set.indicator_of_notMem hwA]
      have h0 : ∀ N, SN N w = 0 := fun N => Finset.sum_eq_zero fun k _ =>
        Set.indicator_of_notMem (fun h => hwA h.1) _
      simp_rw [h0]
      exact tendsto_const_nhds

-- ### 7. Main theorem: `solves (W.map squarePath) 0 squareCoef`

private lemma q141 {T r : ℝ≥0} (hr : r ≤ T) {R : ℝ} (hR : 0 < R)
    {F : ℝ × ℝ → ℝ} (sb : SmoothBox T R F) {w : Paths} (hw0 : w 0 = 0) :
    terminal r R F (squarePath w) =
      q120 T sb.B F ((halt r R (squarePath w) : ℝ), w (halt r R (squarePath w))) := by
  have hy0 : squarePath w 0 < R := by change w 0 * w 0 < R; rw [hw0, mul_zero]; exact hR
  have htau_le : (halt r R (squarePath w) : ℝ) ≤ (T : ℝ) := by
    exact_mod_cast (q0 r R (squarePath w)).trans hr
  have hw_le : (w (halt r R (squarePath w))) ^ 2 ≤ R := by
    simpa [sq, squarePath] using q93 hy0 (le_refl (halt r R (squarePath w)))
  have habs_le : |w (halt r R (squarePath w))| ≤ sb.B := by
    have h1 : |w (halt r R (squarePath w))| ≤ Real.sqrt R := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hw_le
    rw [sb.hB_eq]; linarith [sb.hr₀_pos]
  simp only [terminal, q120, q113, q125 (halt r R (squarePath w)).coe_nonneg htau_le,
    q127 habs_le]
  change F ((halt r R (squarePath w) : ℝ), w (halt r R (squarePath w)) * w (halt r R (squarePath w))) = _
  rw [sq]

private lemma q142 {T r : ℝ≥0} (hr : r ≤ T) {R : ℝ} (hR : 0 < R)
    {F : ℝ × ℝ → ℝ} (sb : SmoothBox T R F) {w : Paths} (hw0 : w 0 = 0) :
    accumulated squareCoef F r R (squarePath w) =
      ∫ u in (0 : ℝ)..(halt r R (squarePath w) : ℝ), q123 T sb.B F (u, w u.toNNReal) := by
  have hy0 : squarePath w 0 < R := by change w 0 * w 0 < R; rw [hw0, mul_zero]; exact hR
  have htau_le : (halt r R (squarePath w) : ℝ) ≤ (T : ℝ) := by
    exact_mod_cast (q0 r R (squarePath w)).trans hr
  unfold accumulated
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le (halt r R (squarePath w)).coe_nonneg] at hu
  have hu_le : u.toNNReal ≤ halt r R (squarePath w) := by rw [Real.toNNReal_le_iff_le_coe]; exact hu.2
  have hw_le : (w u.toNNReal) ^ 2 ≤ R := by
    simpa [sq, squarePath] using q93 hy0 hu_le
  have habs_le : |w u.toNNReal| ≤ sb.B := by
    have h1 : |w u.toNNReal| ≤ Real.sqrt R := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hw_le
    rw [sb.hB_eq]; linarith [sb.hr₀_pos]
  have huT : u ≤ (T : ℝ) := hu.2.trans htau_le
  simp only [q123, q125 hu.1 huT, q127 habs_le]
  rw [sb.hGgen_eq (u, w u.toNNReal) ⟨⟨hu.1, huT⟩, abs_le.mp habs_le⟩]
  change generator squareCoef F u (w u.toNNReal * w u.toNNReal) = _
  rw [sq]

private lemma q143 {W : Measure Paths} (hW : wiener W) :
    solves (W.map squarePath) 0 squareCoef := by
  have : IsProbabilityMeasure W := hW.isGaussianProcess.isProbabilityMeasure
  have hprob_sq : IsProbabilityMeasure (W.map squarePath) :=
    Measure.isProbabilityMeasure_map q86.aemeasurable
  have hgood_map : ∀ᵐ y ∂(W.map squarePath), y 0 = 0 ∧ ∀ s : ℝ≥0, 0 ≤ y s := by
    have h0 : ∀ᵐ w ∂W, w 0 = 0 := hW.eval_zero_ae_eq_zero
    rw [ae_map_iff q86.aemeasurable]
    · filter_upwards [h0] with w hw
      refine ⟨?_, fun s => ?_⟩
      · change w 0 * w 0 = 0; rw [hw, mul_zero]
      · change 0 ≤ w s * w s; exact mul_self_nonneg (w s)
    · have h1 : MeasurableSet {y : Paths | y 0 = 0} :=
        measurableSet_eq_fun (continuous_eval_const 0).measurable measurable_const
      obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
      have h2_eq : {y : Paths | ∀ s : ℝ≥0, 0 ≤ y s} = ⋂ s ∈ D, {y : Paths | 0 ≤ y s} := by
        ext y
        simp only [mem_ofPred_eq, mem_iInter]
        constructor
        · intro h s _; exact h s
        · intro h s
          have hclosed : IsClosed {t : ℝ≥0 | 0 ≤ y t} := isClosed_le continuous_const y.continuous
          have hcl : closure D ⊆ {t : ℝ≥0 | 0 ≤ y t} := closure_minimal (fun t ht => h t ht) hclosed
          exact hcl (by rw [hD_dense.closure_eq]; trivial)
      have h2 : MeasurableSet {y : Paths | ∀ s : ℝ≥0, 0 ≤ y s} := by
        rw [h2_eq]
        exact MeasurableSet.biInter hD_cnt fun s _ =>
          measurableSet_le measurable_const (continuous_eval_const s).measurable
      exact h1.inter h2
  refine ⟨hprob_sq, hgood_map, ?_⟩
  intro T R _ hR F hF
  obtain ⟨sb⟩ := q129 T hR F hF
  have hterm_map_int : ∀ s : ℝ≥0, s ≤ T → Integrable (terminal s R F) (W.map squarePath) := by
    intro s hs
    have hmeas_y : Measurable (fun y : Paths => q120 T sb.B F ((halt s R y : ℝ), Real.sqrt (max 0 (y (halt s R y))))) := by
      have ht := q95 s R
      have hev := continuous_eval.measurable.comp (measurable_id.prodMk ht)
      exact sb.hGcl_cont.measurable.comp ((NNReal.continuous_coe.measurable.comp ht).prodMk
        (Real.continuous_sqrt.measurable.comp (measurable_const.max hev)))
    have hae : (fun y : Paths => q120 T sb.B F ((halt s R y : ℝ), Real.sqrt (max 0 (y (halt s R y))))) =ᵐ[W.map squarePath]
        terminal s R F := by
      filter_upwards [hgood_map] with y ⟨hy0, hynonneg⟩
      have h0lt : y 0 < R := by rw [hy0]; exact hR
      have htau_le : (halt s R y : ℝ) ≤ (T : ℝ) := by exact_mod_cast (q0 s R y).trans hs
      have hy_le : y (halt s R y) ≤ R := q93 h0lt le_rfl
      have hy_nn : 0 ≤ y (halt s R y) := hynonneg _
      have hsqrt_le : |Real.sqrt (max 0 (y (halt s R y)))| ≤ sb.B := by
        rw [abs_of_nonneg (Real.sqrt_nonneg _), max_eq_right hy_nn]
        have : Real.sqrt (y (halt s R y)) ≤ Real.sqrt R := Real.sqrt_le_sqrt hy_le
        rw [sb.hB_eq]; linarith [sb.hr₀_pos]
      dsimp only [q120, q113, terminal]
      rw [q125 (halt s R y).coe_nonneg htau_le, q127 hsqrt_le,
        max_eq_right hy_nn, Real.sq_sqrt hy_nn]
    exact (Integrable.of_bound hmeas_y.aestronglyMeasurable sb.MG (ae_of_all _ fun y => sb.hGcl_bound _)).congr hae
  have hacc_map_int : ∀ s : ℝ≥0, s ≤ T → Integrable (accumulated squareCoef F s R) (W.map squarePath) := by
    intro s hs
    let g_y : Paths → ℝ := fun y =>
      ∫ u in (0 : ℝ)..(halt s R y : ℝ), q123 T sb.B F (u, Real.sqrt (max 0 (y u.toNNReal)))
    have hmeas_y : Measurable g_y := by
      have ht := q95 s R
      let rsum : ℕ → Paths → ℝ := fun N y =>
        let τ := (halt s R y : ℝ)
        let h := τ / ((N : ℝ) + 1)
        ∑ k ∈ Finset.range (N + 1), h * q123 T sb.B F ((k : ℝ) * h, Real.sqrt (max 0 (y ((k : ℝ) * h).toNNReal)))
      have hrsum_meas : ∀ N, Measurable (rsum N) := by
        intro N
        apply Finset.measurable_sum
        intro k _
        have hτ : Measurable (fun y : Paths => (halt s R y : ℝ)) := NNReal.continuous_coe.measurable.comp ht
        have hh := hτ.div_const ((N : ℝ) + 1)
        have harg : Measurable (fun y : Paths => (k : ℝ) * ((halt s R y : ℝ) / ((N : ℝ) + 1))) :=
          measurable_const.mul hh
        have harg_nn := continuous_real_toNNReal.measurable.comp harg
        have hev := continuous_eval.measurable.comp (measurable_id.prodMk harg_nn)
        exact hh.mul (sb.hGLcl_cont.measurable.comp
          (harg.prodMk (Real.continuous_sqrt.measurable.comp (measurable_const.max hev))))
      refine measurable_of_tendsto_metrizable hrsum_meas (tendsto_pi_nhds.mpr fun y => ?_)
      have hf : Continuous (fun u : ℝ => q123 T sb.B F (u, Real.sqrt (max 0 (y u.toNNReal)))) :=
        sb.hGLcl_cont.comp (continuous_id.prodMk
          (Real.continuous_sqrt.comp (continuous_const.max (y.continuous.comp continuous_real_toNNReal))))
      simpa [rsum, g_y] using q110 hf (halt s R y).coe_nonneg
    have hae : g_y =ᵐ[W.map squarePath] accumulated squareCoef F s R := by
      filter_upwards [hgood_map] with y ⟨hy0, hynonneg⟩
      have h0lt : y 0 < R := by rw [hy0]; exact hR
      have htau_le : (halt s R y : ℝ) ≤ (T : ℝ) := by exact_mod_cast (q0 s R y).trans hs
      dsimp [g_y, accumulated]
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (halt s R y).coe_nonneg] at hu
      have hu_le : u.toNNReal ≤ halt s R y := by rw [Real.toNNReal_le_iff_le_coe]; exact hu.2
      have hy_le : y u.toNNReal ≤ R := q93 h0lt hu_le
      have hy_nn : 0 ≤ y u.toNNReal := hynonneg _
      have huT : u ≤ (T : ℝ) := hu.2.trans htau_le
      have hsqrt_le : |Real.sqrt (max 0 (y u.toNNReal))| ≤ sb.B := by
        rw [abs_of_nonneg (Real.sqrt_nonneg _), max_eq_right hy_nn]
        have : Real.sqrt (y u.toNNReal) ≤ Real.sqrt R := Real.sqrt_le_sqrt hy_le
        rw [sb.hB_eq]; linarith [sb.hr₀_pos]
      simp only [q123, q125 hu.1 huT, q127 hsqrt_le]
      rw [sb.hGgen_eq (u, Real.sqrt (max 0 (y u.toNNReal))) ⟨⟨hu.1, huT⟩, abs_le.mp hsqrt_le⟩,
        max_eq_right hy_nn, Real.sq_sqrt hy_nn]
    have hbound : ∀ y : Paths, ‖g_y y‖ ≤ sb.ML * (T : ℝ) := by
      intro y
      have htau_le : (halt s R y : ℝ) ≤ (T : ℝ) := by exact_mod_cast (q0 s R y).trans hs
      calc ‖g_y y‖ ≤ sb.ML * |(halt s R y : ℝ) - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => sb.hGLcl_bound _
        _ = sb.ML * (halt s R y : ℝ) := by rw [sub_zero, abs_of_nonneg (halt s R y).coe_nonneg]
        _ ≤ sb.ML * (T : ℝ) := mul_le_mul_of_nonneg_left htau_le sb.hML0
    exact (Integrable.of_bound hmeas_y.aestronglyMeasurable (sb.ML * (T : ℝ)) (ae_of_all _ hbound)).congr hae
  refine ⟨hterm_map_int T le_rfl, hacc_map_int T le_rfl, ?_⟩
  intro s hs A hA
  by_cases hsT : s = T
  · subst hsT; rfl
  have hs_lt : s < T := lt_of_le_of_ne hs hsT
  have hL_pos : (0 : ℝ) < (T : ℝ) - (s : ℝ) := sub_pos.mpr (by exact_mod_cast hs_lt)
  have hA_borel : MeasurableSet A := q87 s A hA
  have hpull : ∀ r : ℝ≥0, r ≤ T →
      (∫ y in A, terminal r R F y - accumulated squareCoef F r R y ∂W.map squarePath) =
      ∫ w in squarePath ⁻¹' A,
        (q120 T sb.B F ((halt r R (squarePath w) : ℝ), w (halt r R (squarePath w))) -
          ∫ u in (0 : ℝ)..(halt r R (squarePath w) : ℝ), q123 T sb.B F (u, w u.toNNReal)) ∂W := by
    intro r hr
    have hint_sub : Integrable (fun y => terminal r R F y - accumulated squareCoef F r R y)
        (W.map squarePath) := (hterm_map_int r hr).sub (hacc_map_int r hr)
    rw [setIntegral_map hA_borel hint_sub.aestronglyMeasurable q86.aemeasurable]
    apply setIntegral_congr_ae (hA_borel.preimage q86)
    filter_upwards [hW.eval_zero_ae_eq_zero] with w hw0 _
    rw [q141 hr hR sb hw0, q142 hr hR sb hw0]
  rw [hpull T le_rfl, hpull s hs]
  let A' : Set Paths := squarePath ⁻¹' A ∩ {w : Paths | w 0 = 0}
  have hA'_past : @MeasurableSet Paths (past s) A' :=
    (hA.preimage (q90 s)).inter
      (measurableSet_eq_fun (q89 zero_le) measurable_const)
  have hA'_borel : MeasurableSet A' := q87 s A' hA'_past
  let D : Paths → ℝ := fun w =>
    (q120 T sb.B F ((halt T R (squarePath w) : ℝ), w (halt T R (squarePath w))) -
      q120 T sb.B F ((halt s R (squarePath w) : ℝ), w (halt s R (squarePath w)))) -
    ∫ u in (halt s R (squarePath w) : ℝ)..(halt T R (squarePath w) : ℝ),
      q123 T sb.B F (u, w u.toNNReal)
  have hgoal_eq : (∫ w in squarePath ⁻¹' A,
        (q120 T sb.B F ((halt T R (squarePath w) : ℝ), w (halt T R (squarePath w))) -
          ∫ u in (0 : ℝ)..(halt T R (squarePath w) : ℝ), q123 T sb.B F (u, w u.toNNReal)) ∂W) -
      (∫ w in squarePath ⁻¹' A,
        (q120 T sb.B F ((halt s R (squarePath w) : ℝ), w (halt s R (squarePath w))) -
          ∫ u in (0 : ℝ)..(halt s R (squarePath w) : ℝ), q123 T sb.B F (u, w u.toNNReal)) ∂W) =
      ∫ w in A', D w ∂W := by
    have hint_r : ∀ r : ℝ≥0, r ≤ T → IntegrableOn (fun w : Paths =>
        q120 T sb.B F ((halt r R (squarePath w) : ℝ), w (halt r R (squarePath w))) -
          ∫ u in (0 : ℝ)..(halt r R (squarePath w) : ℝ), q123 T sb.B F (u, w u.toNNReal))
        (squarePath ⁻¹' A) W := by
      intro r hr
      have h1 : Integrable (fun w : Paths => terminal r R F (squarePath w) -
          accumulated squareCoef F r R (squarePath w)) W :=
        ((hterm_map_int r hr).sub (hacc_map_int r hr)).comp_measurable q86
      have hae : (fun w : Paths => terminal r R F (squarePath w) -
            accumulated squareCoef F r R (squarePath w)) =ᵐ[W]
          (fun w : Paths =>
            q120 T sb.B F ((halt r R (squarePath w) : ℝ), w (halt r R (squarePath w))) -
              ∫ u in (0 : ℝ)..(halt r R (squarePath w) : ℝ), q123 T sb.B F (u, w u.toNNReal)) := by
        filter_upwards [hW.eval_zero_ae_eq_zero] with w hw0
        rw [q141 hr hR sb hw0, q142 hr hR sb hw0]
      exact (h1.congr hae).integrableOn
    rw [← integral_sub (hint_r T le_rfl) (hint_r s hs)]
    have hset_eq : (squarePath ⁻¹' A : Set Paths) =ᵐ[W] A' := by
      filter_upwards [hW.eval_zero_ae_eq_zero] with w hw0
      change (w ∈ squarePath ⁻¹' A) = (w ∈ squarePath ⁻¹' A ∧ w 0 = 0)
      simp [hw0]
    rw [setIntegral_congr_set hset_eq]
    apply setIntegral_congr_fun hA'_borel
    intro w _
    have hcont_w : Continuous (fun u : ℝ => q123 T sb.B F (u, w u.toNNReal)) :=
      sb.hGLcl_cont.comp (continuous_id.prodMk (w.continuous.comp continuous_real_toNNReal))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := (0 : ℝ)) (b := (halt s R (squarePath w) : ℝ)) (c := (halt T R (squarePath w) : ℝ))
      (hcont_w.intervalIntegrable _ _) (hcont_w.intervalIntegrable _ _)
    dsimp [D]
    linarith
  suffices hzero : ∫ w in A', D w ∂W = 0 by linarith
  refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε' hε' => ?_) (abs_nonneg _))
  rw [zero_add]
  let ε : ℝ := ε' / (2 * ((T : ℝ) - (s : ℝ)))
  have hε : 0 < ε := div_pos hε' (by positivity)
  have hQ_comp : IsCompact (Icc (0 : ℝ) (T : ℝ) ×ˢ Icc (-sb.B) sb.B) := isCompact_Icc.prod isCompact_Icc
  have hGu_uc := hQ_comp.uniformContinuousOn_of_continuous sb.hGu_cont
  have hGbb_uc := hQ_comp.uniformContinuousOn_of_continuous sb.hGbb_cont
  rw [Metric.uniformContinuousOn_iff] at hGu_uc hGbb_uc
  obtain ⟨δu, hδu_pos, hδu⟩ := hGu_uc ε hε
  obtain ⟨δb, hδb_pos, hδb⟩ := hGbb_uc ε hε
  let δ : ℝ := min sb.r₀ (min (δu / 2) (δb / 2))
  have hδ_pos : 0 < δ := lt_min sb.hr₀_pos (lt_min (half_pos hδu_pos) (half_pos hδb_pos))
  have hδ_le_r₀ : δ ≤ sb.r₀ := min_le_left _ _
  have hδ_lt_u : δ < δu := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hδu_pos)
  have hδ_lt_b : δ < δb := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hδb_pos)
  let Cδ : ℝ := (2 * sb.MG + ((T : ℝ) - (s : ℝ)) * sb.ML + ((T : ℝ) - (s : ℝ)) * sb.Mbb) * q97 / δ ^ 4 +
    (sb.Mbb / 2) * q97 / δ ^ 2
  have hSN_lim := q140 hW hs_lt sb hA'_borel
  have hlim_abs : Tendsto (fun N : ℕ => |∫ w,
      (∑ k ∈ Finset.range (N + 1),
        (A' ∩ {w : Paths | q131 s T N k < halt T R (squarePath w)}).indicator
          (q132 T sb.B F s N k) w) ∂W|)
      atTop (𝓝 |∫ w in A', D w ∂W|) :=
    continuous_abs.continuousAt.tendsto.comp hSN_lim
  have hlim_bound : Tendsto (fun N : ℕ =>
      2 * ε * ((T : ℝ) - (s : ℝ)) + Cδ * ((T : ℝ) - (s : ℝ)) ^ 2 / ((N : ℝ) + 1))
      atTop (𝓝 (2 * ε * ((T : ℝ) - (s : ℝ)))) := by
    have h0 : Tendsto (fun N : ℕ => Cδ * ((T : ℝ) - (s : ℝ)) ^ 2 / ((N : ℝ) + 1)) atTop (𝓝 0) := by
      have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa [div_eq_mul_inv] using h1.const_mul (Cδ * ((T : ℝ) - (s : ℝ)) ^ 2)
    simpa using tendsto_const_nhds.add h0
  have hev_le : ∀ᶠ N in atTop,
      |∫ w, (∑ k ∈ Finset.range (N + 1),
        (A' ∩ {w : Paths | q131 s T N k < halt T R (squarePath w)}).indicator
          (q132 T sb.B F s N k) w) ∂W| ≤
        2 * ε * ((T : ℝ) - (s : ℝ)) + Cδ * ((T : ℝ) - (s : ℝ)) ^ 2 / ((N : ℝ) + 1) := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (((T : ℝ) - (s : ℝ)) / δ)
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have hhδ : (q130 s T N : ℝ) ≤ δ := by
      rw [q133 hs]
      have hN' : ((T : ℝ) - (s : ℝ)) / δ < (N : ℝ) + 1 := by
        have : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      exact ((div_le_iff₀ (by positivity)).mpr (by
        have := (div_lt_iff₀ hδ_pos).mp hN'
        linarith))
    have hint_k : ∀ k ∈ Finset.range (N + 1),
        Integrable ((A' ∩ {w : Paths | q131 s T N k < halt T R (squarePath w)}).indicator
          (q132 T sb.B F s N k)) W := by
      intro k _
      have hm : Measurable (q132 T sb.B F s N k) := by
        unfold q132
        exact ((sb.hGcl_cont.measurable.comp (measurable_const.prodMk (continuous_eval_const _).measurable)).sub
          (sb.hGcl_cont.measurable.comp (measurable_const.prodMk (continuous_eval_const _).measurable))).sub
          (measurable_const.mul (sb.hGLcl_cont.measurable.comp (measurable_const.prodMk (continuous_eval_const _).measurable)))
      have hEb : MeasurableSet (A' ∩ {w : Paths | q131 s T N k < halt T R (squarePath w)}) :=
        hA'_borel.inter ((q87 _ _ (q94 T (q131 s T N k) R)).preimage q86)
      refine (Integrable.of_bound hm.aestronglyMeasurable (2 * sb.MG + (q130 s T N : ℝ) * sb.ML) (ae_of_all _ fun w => ?_)).indicator hEb
      have h1 := sb.hGcl_bound ((q131 s T N (k + 1) : ℝ), w (q131 s T N (k + 1)))
      have h2 := sb.hGcl_bound ((q131 s T N k : ℝ), w (q131 s T N k))
      have h3 := sb.hGLcl_bound ((q131 s T N k : ℝ), w (q131 s T N k))
      calc ‖q132 T sb.B F s N k w‖
          ≤ ‖q120 T sb.B F ((q131 s T N (k + 1) : ℝ), w (q131 s T N (k + 1))) -
              q120 T sb.B F ((q131 s T N k : ℝ), w (q131 s T N k))‖ +
            ‖(q130 s T N : ℝ) * q123 T sb.B F ((q131 s T N k : ℝ), w (q131 s T N k))‖ := norm_sub_le _ _
        _ ≤ (sb.MG + sb.MG) + (q130 s T N : ℝ) * sb.ML := by
            gcongr
            · exact (norm_sub_le _ _).trans (add_le_add h1 h2)
            · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (q130 s T N).coe_nonneg]
              exact mul_le_mul_of_nonneg_left h3 (q130 s T N).coe_nonneg
        _ = 2 * sb.MG + (q130 s T N : ℝ) * sb.ML := by ring
    rw [integral_finsetSum _ hint_k]
    calc |∑ k ∈ Finset.range (N + 1), ∫ w, (A' ∩ {w : Paths | q131 s T N k < halt T R (squarePath w)}).indicator
            (q132 T sb.B F s N k) w ∂W|
        ≤ ∑ k ∈ Finset.range (N + 1), |∫ w, (A' ∩ {w : Paths | q131 s T N k < halt T R (squarePath w)}).indicator
            (q132 T sb.B F s N k) w ∂W| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range (N + 1), (2 * ε * (q130 s T N : ℝ) + Cδ * (q130 s T N : ℝ) ^ 2) :=
          Finset.sum_le_sum fun k hk =>
            q139 hW hs_lt hR sb hA'_past (fun _ hw => hw.2) hε hδ_pos hδ_le_r₀ hδ_lt_u hδ_lt_b hδu hδb N hhδ k hk
      _ = ((N : ℝ) + 1) * (2 * ε * (q130 s T N : ℝ) + Cδ * (q130 s T N : ℝ) ^ 2) := by
          simp [Nat.cast_add, Nat.cast_one]; ring
      _ = 2 * ε * ((T : ℝ) - (s : ℝ)) + Cδ * ((T : ℝ) - (s : ℝ)) ^ 2 / ((N : ℝ) + 1) := by
          rw [q133 hs]; field_simp
  have hle_lim := le_of_tendsto_of_tendsto hlim_abs hlim_bound hev_le
  have h2ε : 2 * ε * ((T : ℝ) - (s : ℝ)) = ε' := by dsimp [ε]; field_simp
  linarith

end

end MO103755H2Proof

theorem OMA.solution : type_of% @OMA.S_mo_103755.main :=
  OMAR1mo103755.main
    ⟨MO103755H1Proof.q50.map MO103755H1Proof.q74, MO103755H1Proof.q84⟩
    (fun _ hW => MO103755H2Proof.q143 hW)
