import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Erdos114UnivMobiusH1
open Polynomial MeasureTheory Filter Topology Set
open Erdos114 (lemniscateLength lemniscate)
open scoped ENNReal NNReal Pointwise Real Complex
private lemma D0 {w : ℂ} (hw:‖w - 1‖ < 1):w ∈ Complex.slitPlane:=by
  rw [Complex.mem_slitPlane_iff];left;have h1:1 - w.re ≤ ‖w - 1‖:=(by have h0:(1 - w).re ≤ ‖1 - w‖:=Complex.re_le_norm (1 - w);rw [norm_sub_rev] at h0;simpa [Complex.sub_re] using h0);linarith
private lemma D1 {n : ℕ} (hn:1 ≤ n) {p : ℂ[X]} (hp:p.Monic) (hdp:p.natDegree=n) {z : ℂ} (hz:1 ≤ ‖z‖):‖p.eval z / z^n - 1‖ ≤ (∑ k ∈ Finset.range n,‖p.coeff k‖) / ‖z‖:=by
  have hz_pos:0 < ‖z‖:=by linarith
  have h0:z ≠ 0:=norm_ne_zero_iff.mp hz_pos.ne';have h1:z^n ≠ 0:=pow_ne_zero n h0
  have h2:p.eval z=(∑ k ∈ Finset.range n,p.coeff k*z^k)+z^n:=by
    rw [eval_eq_sum_range,hdp,Finset.sum_range_succ];have h3:p.coeff n=1:=(by simpa [leadingCoeff,hdp] using hp.leadingCoeff);rw [h3,one_mul]
  have h4:p.eval z / z^n - 1=(∑ k ∈ Finset.range n,p.coeff k*z^k) / z^n:=(by rw [h2,add_div,div_self h1,add_sub_cancel_right]);rw [h4,norm_div,norm_pow]
  have h5:‖∑ k ∈ Finset.range n,p.coeff k*z^k‖ ≤ (∑ k ∈ Finset.range n,‖p.coeff k‖)*‖z‖^(n - 1):=by
    calc ‖∑ k ∈ Finset.range n,p.coeff k*z^k‖
        ≤ ∑ k ∈ Finset.range n,‖p.coeff k*z^k‖:=norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range n,‖p.coeff k‖*‖z‖^(n - 1):=by
          refine Finset.sum_le_sum fun k hk=>?_;rw [norm_mul,norm_pow];have h6:k ≤ n - 1:=(by have:=Finset.mem_range.mp hk;omega);exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz h6) (norm_nonneg _)
      _ = (∑ k ∈ Finset.range n,‖p.coeff k‖)*‖z‖^(n - 1):=by
          rw [Finset.sum_mul]
  have h7:‖z‖^n=‖z‖^(n - 1)*‖z‖:=by
    conv_lhs=>rw [show n=(n - 1)+1 by omega,pow_succ]
  calc ‖∑ k ∈ Finset.range n,p.coeff k*z^k‖ / ‖z‖^n
      ≤ ((∑ k ∈ Finset.range n,‖p.coeff k‖)*‖z‖^(n - 1)) / (‖z‖^(n - 1)*‖z‖):=by rw [← h7];exact div_le_div_of_nonneg_right h5 (pow_nonneg hz_pos.le n)
    _ = (∑ k ∈ Finset.range n,‖p.coeff k‖) / ‖z‖:=by
        have h8:‖z‖^(n - 1) ≠ 0:=pow_ne_zero _ hz_pos.ne';field_simp [h8,hz_pos.ne']
private lemma D2 {s:Set ℂ} (hs:s.Finite):(μH[1]:Measure ℂ) s=0:=by have:NullSingletonClass (μH[1]:Measure ℂ):=Measure.nullSingletonClass_hausdorff ℂ one_pos;exact hs.measure_zero _
private lemma D3 {f : ℝ → ℂ} {s:Set ℝ} {c : ℝ} (hc:0 ≤ c) (hf:∀ x ∈ s,∀ y ∈ s,‖f x - f y‖ ≤ c*‖x - y‖):(μH[1]:Measure ℂ) (f '' s) ≤ ENNReal.ofReal c*volume s:=by
  have hlip:LipschitzOnWith (Real.toNNReal c) f s:=(by refine LipschitzOnWith.of_dist_le_mul fun x hx y hy=>?_;simpa [dist_eq_norm,Real.coe_toNNReal c hc] using hf x hx y hy);have h:=hlip.hausdorffMeasure_image_le zero_le_one;rw [ENNReal.rpow_one,hausdorffMeasure_real] at h;exact h
private lemma D4 {a b : ℝ} (hab:a ≤ b)
    {γ γ' : ℝ → ℂ} (hinj:InjOn γ (Icc a b))
    (hd:∀ t ∈ Icc a b,HasDerivAt γ (γ' t) t) (hc:ContinuousOn γ' (Icc a b)) :
    (μH[1]:Measure ℂ) (γ '' Icc a b)=ENNReal.ofReal (∫ t in a..b,‖γ' t‖):=by
  let arc (x y : ℝ):=γ '' Icc x y;let L (t : ℝ):=(μH[1]:Measure ℂ).real (arc a t);have cont:ContinuousOn γ (Icc a b):=fun t ht=>(hd t ht).continuousAt.continuousWithinAt
  have upper {x y : ℝ} (sub:Icc x y ⊆ Icc a b) {C : ℝ} (hC:0 ≤ C) (h:∀ t ∈ Icc x y,‖γ' t‖ ≤ C):(μH[1]:Measure ℂ) (arc x y) ≤ ENNReal.ofReal C*ENNReal.ofReal (y - x):=by
    rw [← Real.volume_Icc];apply D3 hC;intro u hu v hv
    exact (convex_Icc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht=>(hd t (sub ht)).hasDerivWithinAt) h hv hu
  obtain ⟨u,_,h0⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hc.norm;have finite {x y : ℝ} (sub:Icc x y ⊆ Icc a b):(μH[1]:Measure ℂ) (arc x y) ≠ ⊤:=ne_top_of_le_ne_top (by finiteness) (upper sub (norm_nonneg _) (fun t ht=>h0 (sub ht)))
  have inc {x y : ℝ} (hx:a ≤ x) (hxy:x ≤ y) (hy:y ≤ b):L y - L x=(μH[1]:Measure ℂ).real (arc x y):=by
    have S:=Icc_subset_Icc hx hy;have A:Icc a x ⊆ Icc a b:=Icc_subset_Icc_right (hxy.trans hy);have null:(μH[1]:Measure ℂ) (arc a x ∩ arc x y)=0:=(by apply measure_mono_null _ (D2 (Set.finite_singleton (γ x)));rintro _ ⟨⟨v,hv,rfl⟩,w,hw,eqn⟩;obtain rfl:=hinj (S hw) (A hv) eqn;rw [le_antisymm hv.2 hw.1];rfl)
    have add:=measure_union_add_inter (μ:=(μH[1]:Measure ℂ)) (arc a x) (isCompact_Icc.image_of_continuousOn (cont.mono S)).measurableSet
    rw [null,add_zero,show arc a x ∪ arc x y=arc a y by
      simp only [arc,← image_union,Icc_union_Icc_eq_Icc hx hxy]] at add
    change (μH[1]:Measure ℂ) (arc a y)=(μH[1]:Measure ℂ) (arc a x)+(μH[1]:Measure ℂ) (arc x y) at add;exact sub_eq_iff_eq_add'.mpr (by simp only [L,Measure.real,add,ENNReal.toReal_add (finite A) (finite S)])
  have ub {x y : ℝ} (hx:a ≤ x) (hxy:x ≤ y) (hy:y ≤ b) {C : ℝ} (hC:0 ≤ C) (h:∀ t ∈ Icc x y,‖γ' t‖ ≤ C):L y - L x ≤ C*(y - x):=by
    rw [inc hx hxy hy]
    simpa only [Measure.real,ENNReal.toReal_mul,ENNReal.toReal_ofReal hC,ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)] using
      ENNReal.toReal_mono (by finiteness) (upper (Icc_subset_Icc hx hy) hC h)
  have LC:ContinuousOn L (Icc a b):=by
    apply LipschitzOnWith.continuousOn (K:=‖γ' u‖₊);apply LipschitzOnWith.of_le_add_mul;intro x hx y hy;change L x ≤ L y+‖γ' u‖*dist x y
    rcases le_total x y with h | h
    · rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr h)]
      have:=inc hx.1 h hy.2;rw [neg_sub];linarith [show 0 ≤ (μH[1]:Measure ℂ).real (arc x y) from MeasureTheory.measureReal_nonneg,mul_nonneg (norm_nonneg (γ' u)) (sub_nonneg.mpr h)]
    · have H:=ub hy.1 h hx.2 (norm_nonneg _) (fun t ht=>h0 (Icc_subset_Icc hy.1 hx.2 ht))
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)];linarith
  have right (x : ℝ) (hx:x ∈ Ioo a b):HasDerivWithinAt L ‖γ' x‖ (Ioi x) x:=by
    rw [hasDerivWithinAt_iff_tendsto_slope' (s:=Ioi x) (lt_irrefl x)];have S:=Ioo_subset_Icc_self hx
    have chord:=((hasDerivWithinAt_iff_tendsto_slope' (s:=Ioi x) (lt_irrefl x)).mp
      ((hd x S).hasDerivWithinAt (s:=Ioi x))).norm
    apply Metric.tendsto_nhds.mpr;intro ε hε
    have localBound:=((hc.norm.continuousAt (Icc_mem_nhds hx.1 hx.2)).eventually_lt_const
      (lt_add_of_pos_right _ (half_pos hε)))
    obtain ⟨δ,hδ,B⟩:=Metric.mem_nhds_iff.mp localBound
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx.2),mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hδ),Metric.tendsto_nhds.mp chord ε hε]
      with y (hxy:x < y) (hy:y < b) hball hch
    have pos:=sub_pos.mpr hxy
    have UP:=ub hx.1.le hxy.le hy.le (by positivity:0 ≤ ‖γ' x‖+ε / 2) (fun t ht=>B (by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
      rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg pos.le] at hball;linarith [ht.2]) |>.le)
    have im:=intermediate_value_Icc hxy.le
      ((LipschitzWith.dist_left (γ x)).continuous.comp_continuousOn (cont.mono (Icc_subset_Icc hx.1.le hy.le)))
    change Icc (dist (γ x) (γ x)) (dist (γ y) (γ x)) ⊆ ((fun z=>dist z (γ x)) ∘ γ) '' Icc x y at im;rw [dist_self,Set.image_comp] at im
    have lower:ENNReal.ofReal (dist (γ y) (γ x)) ≤ (μH[1]:Measure ℂ) (arc x y):=by
      have H:=measure_mono (μ:=volume) im;rw [Real.volume_Icc,sub_zero,← hausdorffMeasure_real] at H;apply H.trans
      simpa only [ENNReal.coe_one,ENNReal.rpow_one,one_mul] using
        (LipschitzWith.dist_left (γ x)).hausdorffMeasure_image_le (d:=1) zero_le_one (arc x y)
    have lo:=ENNReal.toReal_mono (finite (Icc_subset_Icc hx.1.le hy.le)) lower;rw [ENNReal.toReal_ofReal dist_nonneg] at lo;change _ ≤ (μH[1]:Measure ℂ).real (arc x y) at lo;rw [← inc hx.1.le hxy.le hy.le,dist_eq_norm] at lo;rw [slope_def_module,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos pos,Real.dist_eq,abs_lt] at hch;rw [slope_def_field,Real.dist_eq,abs_lt];constructor
    · have h:=mul_le_mul_of_nonneg_left lo (inv_nonneg.mpr pos.le)
      rw [div_eq_mul_inv];linarith [hch.1]
    · linarith [(div_le_iff₀ pos).mpr UP]
  have eqn:=intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab LC right
    (hc.norm.intervalIntegrable_of_Icc hab)
  have zero:L a=0:=(by simp [L,arc,Measure.real,D2 (Set.finite_singleton (γ a))]);rw [eqn,zero,sub_zero];exact (ENNReal.ofReal_toReal (finite Subset.rfl)).symm
private lemma D5 {a b : ℝ} {γ γ' : ℝ → ℂ} (hinj:InjOn γ (Icc a b)) (hd:∀ t ∈ Icc a b,HasDerivAt γ (γ' t) t) (hc:ContinuousOn γ' (Icc a b))
    {T:Set ℝ} (hm:MeasurableSet T) (hT:T ⊆ Icc a b) :
    (μH[1]:Measure ℂ) (γ '' T)=∫⁻ t in T,ENNReal.ofReal ‖γ' t‖:=by
  let I:=Icc a b;let f:I → ℂ:=fun x=>γ x.val
  have hf:Continuous f:=continuousOn_iff_continuous_domRestrict.mp
    (show ContinuousOn γ I from fun x hx=>(hd x hx).continuousAt.continuousWithinAt)
  have:CompactSpace I:=isCompact_iff_compactSpace.mp isCompact_Icc;have he:=hf.measurableEmbedding hinj.injective;let μ : Measure ℝ:=((μH[1]:Measure ℂ).comap f).map ((↑):I → ℝ);let ν : Measure ℝ:=(volume.withDensity (fun t=>ENNReal.ofReal ‖γ' t‖)).restrict I
  have hμ {S:Set ℝ} (hs:MeasurableSet S) : μ S=(μH[1]:Measure ℂ) (γ '' (I ∩ S)):=by
    rw [show μ S=_ from Measure.map_apply measurable_subtype_coe hs,Measure.comap_apply f he.injective (fun s h=>he.measurableSet_image.mpr h) _
        (hs.preimage measurable_subtype_coe)]
    simp only [f,← image_comp,Function.comp_def,← Subtype.image_preimage_coe I S]
  have hν {S:Set ℝ} (hs:MeasurableSet S) : ν S=∫⁻ t in I ∩ S,ENNReal.ofReal ‖γ' t‖:=(by dsimp only [ν];rw [Measure.restrict_apply hs,withDensity_apply _ (hs.inter measurableSet_Icc),inter_comm])
  have hI (x y : ℝ) (hxy:Icc x y ⊆ I):(μH[1]:Measure ℂ) (γ '' Icc x y)=∫⁻ t in Icc x y,ENNReal.ofReal ‖γ' t‖:=by
    by_cases hh:x ≤ y
    · rw [D4 hh (hinj.mono hxy) (fun t ht=>hd t (hxy ht)) (hc.mono hxy),intervalIntegral.integral_of_le hh,← integral_Icc_eq_integral_Ioc,MeasureTheory.ofReal_integral_eq_lintegral_ofReal ((hc.mono hxy).norm.integrableOn_compact isCompact_Icc) (Eventually.of_forall fun _=>norm_nonneg _)]
    · simp [Icc_eq_empty_of_lt (lt_of_not_ge hh)]
  have h0:(μH[1]:Measure ℂ) (γ '' I) ≠ ⊤:=by
    by_cases h:a ≤ b
    · rw [D4 h hinj hd hc];exact ENNReal.ofReal_ne_top
    · simp [I,Icc_eq_empty_of_lt (lt_of_not_ge h)]
  have h1 : μ=ν:=by
    apply Measure.ext_of_Icc'
    · intro x y _
      rw [hμ measurableSet_Icc];exact ((measure_mono (image_mono inter_subset_left)).trans_lt (lt_top_iff_ne_top.mpr h0)).ne
    · intro x y _
      rw [hμ measurableSet_Icc,hν measurableSet_Icc];have hs:I ∩ Icc x y ⊆ I:=inter_subset_left;dsimp only [I] at hs ⊢;rw [Icc_inter_Icc] at hs ⊢;exact hI _ _ hs
  have h:=(hμ hm).symm.trans ((congrArg (fun m:Measure ℝ=>m T) h1).trans (hν hm))
  rwa [inter_eq_right.mpr (show T ⊆ I from hT)] at h
private lemma D6 {a b : ℝ} (hab:a ≤ b) {γ γ' : ℝ → ℂ} (hinj:InjOn γ (Icc a b)) (hd:∀ t ∈ Icc a b,HasDerivAt γ (γ' t) t) (hc:ContinuousOn γ' (Icc a b))
    {T:Set ℝ} (hm:MeasurableSet T) (hT:T ⊆ Icc a b)
    {w : ℂ → ℝ} (hw_cont:ContinuousOn w (γ '' Icc a b)) (hw_nn:∀ z,0 ≤ w z) :
    ∫ z in γ '' T,w z ∂(μH[1]:Measure ℂ)=∫ t in T,w (γ t)*‖γ' t‖:=by
  let I:=Icc a b;have cont:ContinuousOn γ I:=fun t ht=>(hd t ht).continuousAt.continuousWithinAt;have hK_cpt:IsCompact (γ '' I):=isCompact_Icc.image_of_continuousOn cont;let γ₀ : ℝ → ℂ:=fun t=>γ (Set.projIcc a b hab t);have hγ₀_cont:Continuous γ₀:=(continuousOn_iff_continuous_domRestrict.mp cont).comp continuous_projIcc;let f₀ : ℝ → ℝ≥0∞:=fun t=>ENNReal.ofReal ‖γ' (Set.projIcc a b hab t)‖;have hf₀_cont:Continuous f₀:=ENNReal.continuous_ofReal.comp ((continuousOn_iff_continuous_domRestrict.mp hc).comp continuous_projIcc).norm;have h0:Measurable f₀:=hf₀_cont.measurable;let ν : Measure ℝ:=(volume.withDensity f₀).restrict T
  have hγ₀_mem:∀ t ∈ T,γ₀ t=γ t:=fun t ht=>by
    dsimp only [γ₀];rw [Set.projIcc_of_mem hab (hT ht)]
  have h1:∀ t ∈ I,f₀ t=ENNReal.ofReal ‖γ' t‖:=fun t ht=>by
    dsimp only [f₀];rw [Set.projIcc_of_mem hab ht]
  have h2:(μH[1]:Measure ℂ).restrict (γ '' T)=Measure.map γ₀ ν:=by
    refine Measure.ext fun A hA=>?_;rw [Measure.restrict_apply hA,Measure.map_apply hγ₀_cont.measurable hA]
    have h3:(γ '' T) ∩ A=γ '' (T ∩ γ₀ ⁻¹' A):=by
      ext z;simp only [mem_inter_iff,mem_image,mem_preimage];constructor
      · rintro ⟨⟨t,ht,rfl⟩,hzA⟩
        exact ⟨t,⟨ht,by rwa [hγ₀_mem t ht]⟩,rfl⟩
      · rintro ⟨t,⟨ht,htz⟩,rfl⟩
        exact ⟨⟨t,ht,rfl⟩,by rwa [← hγ₀_mem t ht]⟩
    have h4:MeasurableSet (T ∩ γ₀ ⁻¹' A):=hm.inter (hA.preimage hγ₀_cont.measurable);rw [Set.inter_comm,h3,D5 hinj hd hc h4 (inter_subset_left.trans hT)];dsimp only [ν];rw [Measure.restrict_apply (hA.preimage hγ₀_cont.measurable),Set.inter_comm (γ₀ ⁻¹' A) T,withDensity_apply _ h4];refine setLIntegral_congr_fun h4 (fun t ht=>?_);exact (h1 t (hT ht.1)).symm
  have h5:(μH[1]:Measure ℂ) (γ '' T) ≠ ⊤:=by
    have h6:(μH[1]:Measure ℂ) (γ '' I) ≠ ⊤:=(by rw [D4 hab hinj hd hc];exact ENNReal.ofReal_ne_top);exact ((measure_mono (image_mono hT)).trans_lt (lt_top_iff_ne_top.mpr h6)).ne
  have h7:AEStronglyMeasurable w ((μH[1]:Measure ℂ).restrict (γ '' T)):=(by have ha:AEStronglyMeasurable w ((μH[1]:Measure ℂ).restrict (γ '' I)):=hw_cont.aestronglyMeasurable hK_cpt.isClosed.measurableSet;exact ha.mono_measure (Measure.restrict_mono (image_mono hT) le_rfl))
  obtain ⟨M,hM⟩:=hK_cpt.exists_bound_of_continuousOn hw_cont;have:IsFiniteMeasure ((μH[1]:Measure ℂ).restrict (γ '' T)):=⟨by rw [Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr h5⟩
  have h8:IntegrableOn w (γ '' T) (μH[1]):=by
    refine (integrable_const M).mono' h7 ?_;have hf:Continuous (fun x:I=>γ x.val):=continuousOn_iff_continuous_domRestrict.mp cont;have:CompactSpace I:=isCompact_iff_compactSpace.mp isCompact_Icc;have he:=hf.measurableEmbedding hinj.injective;let T':Set I:=(↑) ⁻¹' T;have h9:MeasurableSet T':=hm.preimage measurable_subtype_coe
    have hγT_meas:MeasurableSet (γ '' T):=by
      have h10 : γ '' T=(fun x:I=>γ x.val) '' T':=by
        ext z;constructor
        · rintro ⟨t,ht,rfl⟩;exact ⟨⟨t,hT ht⟩,ht,rfl⟩
        · rintro ⟨⟨t,_⟩,ht,rfl⟩;exact ⟨t,ht,rfl⟩
      rw [h10];exact he.measurableSet_image.mpr h9
    rw [ae_restrict_iff' hγT_meas];exact Eventually.of_forall fun z hz=>hM z (image_mono hT hz)
  have h11:IntegrableOn (fun t=>w (γ t)*‖γ' t‖) T:=(by have hcont_r:ContinuousOn (fun t=>w (γ t)*‖γ' t‖) I:=(hw_cont.comp cont (mapsTo_image γ I)).mul hc.norm;exact (hcont_r.integrableOn_compact isCompact_Icc).mono_set hT)
  have h12:∫⁻ z in γ '' T,ENNReal.ofReal (w z) ∂(μH[1]:Measure ℂ)=∫⁻ t in T,ENNReal.ofReal (w (γ t)*‖γ' t‖):=by
    have hw_aesm':AEStronglyMeasurable w (Measure.map γ₀ ν):=h2 ▸ h7;rw [h2,lintegral_map' (hw_aesm'.aemeasurable.ennreal_ofReal) hγ₀_cont.measurable.aemeasurable]
    have h13:Measurable (fun t : ℝ=>ENNReal.ofReal (w (γ₀ t))):=by
      have h14:Continuous (fun t : ℝ=>w (γ₀ t)):=(continuousOn_iff_continuous_domRestrict.mp
          (hw_cont.comp cont (mapsTo_image γ I))).comp continuous_projIcc
      exact ENNReal.continuous_ofReal.comp h14 |>.measurable
    dsimp only [ν];rw [setLIntegral_withDensity_eq_setLIntegral_mul volume h0 h13 hm];refine setLIntegral_congr_fun hm (fun t ht=>?_);dsimp only [Pi.mul_apply];rw [h1 t (hT ht),hγ₀_mem t ht,← ENNReal.ofReal_mul (norm_nonneg _),mul_comm]
  have h15:0 ≤ ∫ z in γ '' T,w z ∂(μH[1]:Measure ℂ):=setIntegral_nonneg (by
      have hf:Continuous (fun x:I=>γ x.val):=continuousOn_iff_continuous_domRestrict.mp cont;have:CompactSpace I:=isCompact_iff_compactSpace.mp isCompact_Icc;have he:=hf.measurableEmbedding hinj.injective
      have h10 : γ '' T=(fun x:I=>γ x.val) '' ((↑) ⁻¹' T):=by
        ext z;constructor
        · rintro ⟨t,ht,rfl⟩;exact ⟨⟨t,hT ht⟩,ht,rfl⟩
        · rintro ⟨⟨t,_⟩,ht,rfl⟩;exact ⟨t,ht,rfl⟩
      rw [h10]
      exact he.measurableSet_image.mpr (hm.preimage measurable_subtype_coe))
      fun z _=>hw_nn z
  have h16:0 ≤ ∫ t in T,w (γ t)*‖γ' t‖:=setIntegral_nonneg hm fun t _=>mul_nonneg (hw_nn _) (norm_nonneg _)
  rw [← ENNReal.ofReal_eq_ofReal_iff h15 h16,MeasureTheory.ofReal_integral_eq_lintegral_ofReal h8 (Eventually.of_forall hw_nn),MeasureTheory.ofReal_integral_eq_lintegral_ofReal h11
      (Eventually.of_forall fun t=>mul_nonneg (hw_nn _) (norm_nonneg _))]
  exact h12
private lemma D7 {p : ℂ[X]} {n : ℕ} (hn:0 < n) (hp:p.Monic) (hd:p.natDegree=n) (hc:p.coeff (n - 1)=0):∃ G : ℂ → ℂ,AnalyticAt ℂ G 0 ∧ G 0=1 ∧ HasDerivAt G 0 0 ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),p.eval (G t / t)=t⁻¹^n:=by
  let q:=p.reverse
  have hq:q.eval 0=1:=by rw [← coeff_zero_eq_eval_zero,coeff_zero_reverse,hp.leadingCoeff]
  have hq':q.derivative.eval 0=0:=(by rw [← coeff_zero_eq_eval_zero,coeff_derivative];simpa [q,coeff_one_reverse,nextCoeff,hd,hn.ne'] using hc);let B (u : ℂ) : ℂ:=(q.eval u)^((n : ℂ)⁻¹)
  have h0:B 0=1:=by simp [B,hq]
  have h1:q.eval 0 ∈ Complex.slitPlane:=by simp [hq]
  have hqA:AnalyticAt ℂ q.eval 0:=q.differentiable.analyticAt _;have h2:AnalyticAt ℂ B 0:=hqA.cpow analyticAt_const h1;have h3:HasDerivAt B 0 0:=(by simpa [B,hq'] using (q.hasDerivAt 0).cpow_const (c:=(n : ℂ)⁻¹) h1)
  let F (u : ℂ) : ℂ:=u / B u
  have h4:F 0=0:=by simp [F]
  have hFA:AnalyticAt ℂ F 0:=analyticAt_id.div h2 (by simp [h0])
  have hFD:HasDerivAt F 1 0:=(by simpa [F,h0,Pi.div_def,id_def] using (hasDerivAt_id (0 : ℂ)).div h3 (by simp [h0]));have h5:deriv F 0 ≠ 0:=hFD.deriv.trans_ne one_ne_zero;let H:=hFA.hasStrictDerivAt.localInverse F _ 0 h5
  have h6:H 0=0:=by
    have h:H (F 0)=0:=HasStrictFDerivAt.localInverse_apply_image ..
    rwa [h4] at h
  have hHA:AnalyticAt ℂ H 0:=h4 ▸ hFA.analyticAt_localInverse h5;have hInv:∀ᶠ t in 𝓝 (0 : ℂ),F (H t)=t:=(by simpa only [h4] using (hFA.hasStrictDerivAt.eventually_right_inverse h5))
  let G (t : ℂ) : ℂ:=(B (H t))⁻¹
  have hBA':AnalyticAt ℂ B (H 0):=by rw [h6];exact h2
  have hBD':HasDerivAt B 0 (H 0):=by rw [h6];exact h3
  have h7:B (H 0)=1:=by rw [h6,h0]
  refine ⟨G,(hBA'.comp hHA).inv (by simpa only [Function.comp_apply,h7] using one_ne_zero),
    by simp [G,h7],?_,?_⟩
  · simpa [G,Pi.inv_def,Function.comp_def] using (hBD'.comp 0 hHA.differentiableAt.hasDerivAt).inv (by simp [h7])
  filter_upwards [hInv.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht ht0
  have h8:t ≠ 0:=ht0
  have hu:H t ≠ 0:=by intro h;rw [h,h4] at ht;exact h8 ht.symm
  have h9:B (H t) ≠ 0:=(by intro h;change H t / B (H t)=t at ht;rw [h,div_zero] at ht;exact h8 ht.symm);have h10:B (H t)^n=q.eval (H t):=(by dsimp [B];rw [← Complex.cpow_mul_nat,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'),Complex.cpow_one])
  have hid:G t / t=(H t)⁻¹:=by
    change (B (H t))⁻¹ / t=_
    conv_lhs=>arg 2;rw [← ht]
    dsimp [F];field_simp
  rw [hid]
  letI:Invertible (H t)⁻¹:=invertibleOfNonzero (inv_ne_zero hu)
  have hev:=p.eval₂_reverse_mul_pow (RingHom.id ℂ) (H t)⁻¹;simp only [invOf_eq_inv,inv_inv,eval₂_id,hd] at hev;rw [← hev,← h10,← mul_pow];congr 1;change H t / B (H t)=t at ht
  conv_rhs=>rw [← ht,inv_div]
  exact (div_eq_mul_inv _ _).symm
private lemma D8 {p : ℂ[X]} {n : ℕ} (hn:0 < n) (hcrit:∀ z,p.derivative.eval z=0 → ‖p.eval z‖ ≤ 1)
    {R : ℝ} (g : ℂ → ℂ) (hg:ContinuousOn g {w | R ≤ ‖w‖})
    (hpg:∀ w,R ≤ ‖w‖ → p.eval (g w)=w^n) :
    ∃ φ : ℂ → ℂ,AnalyticOnNhd ℂ φ {w | 1 < ‖w‖} ∧ (∀ w,1 < ‖w‖ → p.eval (φ w)=w^n) ∧ ∀ w,1 < ‖w‖ → R ≤ ‖w‖ → φ w=g w:=by
  let D:Set ℂ:={w : ℂ | 1 < ‖w‖};let P:=D.restrictPreimage p.eval
  have hc:IsCoveringMap P:=(p.isCoveringMapOn_eval.mono (s:=_) (t:=D) (by
    rintro _ h ⟨z,hz,rfl⟩;exact (not_lt_of_ge (hcrit z hz)) h)).isCoveringMap_restrictPreimage
  let h1 (w:D) : ℝ:=max 1 (R / ‖(w : ℂ)‖);have h2 (w:D):0 < ‖(w : ℂ)‖:=zero_lt_one.trans w.property
  have h3:Continuous h1:=continuous_const.max
    (continuous_const.div (continuous_norm.comp continuous_subtype_val) fun w=>(h2 w).ne')
  let m (v:unitInterval × D) : ℝ:=1+(1 - (v.1 : ℝ))*(h1 v.2 - 1);let T (v:unitInterval × D) : ℂ:=(m v : ℂ)*(v.2 : ℂ);have hm (v:unitInterval × D):1 ≤ m v:=(by have h:=mul_nonneg (sub_nonneg.mpr v.1.property.2) (sub_nonneg.mpr (le_max_left 1 (R / ‖(v.2 : ℂ)‖)));dsimp [m,h1];linarith)
  have hT:Continuous T:=by dsimp [T,m];fun_prop
  have h4 (v:unitInterval × D):‖T v‖=m v*‖(v.2 : ℂ)‖:=(by simp [T,abs_of_pos (zero_lt_one.trans_le (hm v))]);have hD (v:unitInterval × D):T v^n ∈ D:=(by change 1 < ‖T v^n‖;rw [norm_pow,h4];exact one_lt_pow₀ (v.2.property.trans_le (le_mul_of_one_le_left (h2 v.2).le (hm v))) hn.ne');have hR (w:D):R ≤ ‖T (0,w)‖:=(by rw [h4,show m (0,w)=h1 w by simp [m]];exact (div_le_iff₀ (h2 w)).mp (le_max_right _ _));let H:C(unitInterval × D,D):=⟨fun v=>⟨T v^n,hD v⟩,(hT.pow n).subtype_mk _⟩
  let f (w:D):p.eval ⁻¹' D:=⟨g (T (0,w)),by
    change p.eval (g _) ∈ D;rw [hpg _ (hR w)];exact hD _⟩
  have hf:Continuous f:=(by apply Continuous.subtype_mk;exact hg.comp_continuous (hT.comp (continuous_const.prodMk continuous_id)) hR);let f':C(D,p.eval ⁻¹' D):=⟨f,hf⟩;have h0 (w:D):H (0,w)=P (f' w):=Subtype.ext (hpg _ (hR w)).symm;let L:=hc.liftHomotopy H f' h0;have hl (v:unitInterval × D):P (L v)=H v:=congr_fun (hc.liftHomotopy_lifts H f' h0) v;let Φ (w:D) : ℂ:=L (1,w);have hΦ : Continuous Φ:=continuous_subtype_val.comp (L.continuous.comp (continuous_const.prodMk continuous_id));let φ : ℂ → ℂ:=fun w=>if h:w ∈ D then Φ ⟨w,h⟩ else 0;have hφ (w:D) : φ w=Φ w:=dif_pos w.property
  have hCt:ContinuousOn φ D:=continuousOn_iff_continuous_domRestrict.mpr (by
    convert hΦ using 1;ext w;exact hφ w)
  have h5 (w : ℂ) (hw:w ∈ D):p.eval (φ w)=w^n:=(by rw [← Subtype.coe_mk w hw,hφ];simpa [P,H,T,m,Φ] using congrArg Subtype.val (hl (1,⟨w,hw⟩)));refine ⟨φ,?_,h5,?_⟩
  · intro w hw
    have hop:IsOpen D:=isOpen_lt continuous_const continuous_norm;have h6:p.derivative.eval (φ w) ≠ 0:=(by intro h;have h':=hcrit _ h;rw [h5 w hw,norm_pow] at h';exact (one_lt_pow₀ hw hn.ne').not_ge h')
    have hA:AnalyticAt ℂ p.eval (φ w):=p.differentiable.analyticAt _;have h7:deriv p.eval (φ w) ≠ 0:=(p.hasDerivAt _).deriv.trans_ne h6;let j:=hA.hasStrictDerivAt.localInverse p.eval _ _ h7;have hj:AnalyticAt ℂ j (w^n):=h5 w hw ▸ hA.analyticAt_localInverse h7;have h8:AnalyticAt ℂ (fun u : ℂ=>u^n) w:=analyticAt_id.pow n;apply (hj.comp (f:=fun u : ℂ=>u^n) h8).congr
    filter_upwards [hop.mem_nhds hw,(hCt.continuousAt (hop.mem_nhds hw)).eventually
      (hA.hasStrictDerivAt.eventually_left_inverse h7)] with u hu hinv
    change j (u^n)=φ u
    rwa [← h5 u hu]
  · intro w hw hRw
    let u:D:=⟨w,hw⟩;have h9:h1 u=1:=max_eq_left ((div_le_one (h2 u)).mpr hRw)
    have hTu (t:unitInterval):T (t,u)=w:=by simp [T,m,h9,u]
    have eq:=hc.const_of_comp (g:=fun t:unitInterval=>L (t,u)) (L.continuous.comp (continuous_id.prodMk continuous_const)) (fun a b=>by
        rw [hl,hl];apply Subtype.ext;change T (a,u)^n=T (b,u)^n;rw [hTu,hTu]) 1 0
    change φ u=g w;rw [hφ];change (L (1,u)).val=g w;rw [eq,show L (0,u)=f' u from hc.liftHomotopy_zero ..];exact congrArg g (hTu 0)
private lemma D9 {p : ℂ[X]} {n : ℕ} (hn:0 < n) (hp:p.Monic) (hd:p.natDegree=n) (hc:p.coeff (n - 1)=0) (hcrit:∀ z,p.derivative.eval z=0 → ‖p.eval z‖ ≤ 1):∃ φ G : ℂ → ℂ,AnalyticOnNhd ℂ φ {w | 1 < ‖w‖} ∧ (∀ w,1 < ‖w‖ → p.eval (φ w)=w^n) ∧ AnalyticAt ℂ G 0 ∧ G 0=1 ∧ HasDerivAt G 0 0 ∧ ∀ᶠ w in Bornology.cobounded ℂ,φ w=w*G w⁻¹:=by
  obtain ⟨G,hG,h4,h5,h6⟩:=D7 hn hp hd hc;let g (w : ℂ):=w*G w⁻¹
  have h0:∀ᶠ w in Bornology.cobounded ℂ,ContinuousAt g w ∧ p.eval (g w)=w^n:=by
    filter_upwards [tendsto_inv₀_cobounded.eventually hG.eventually_continuousAt,tendsto_inv₀_cobounded'.eventually h6,eventually_cobounded_le_norm (E:=ℂ) 1]
      with w h1 h2 hw
    have h3:=norm_pos_iff.mp (zero_lt_one.trans_le hw)
    exact ⟨continuousAt_id.mul (h1.comp (continuousAt_inv₀ h3)),by
      simpa [g,div_eq_mul_inv,mul_comm] using h2⟩
  obtain ⟨R,_,hR⟩:=hasBasis_cobounded_norm.eventually_iff.mp h0;obtain ⟨φ,hφ,he,hφg⟩:=D8 hn hcrit g (R:=R) (fun w hw=>(hR hw).1.continuousWithinAt) (fun w hw=>(hR hw).2);refine ⟨φ,G,hφ,he,hG,h4,h5,?_⟩
  filter_upwards [eventually_cobounded_le_norm (E:=ℂ) 2,eventually_cobounded_le_norm (E:=ℂ) R]
    with w hw hwR using hφg w (by linarith) hwR
private lemma D10 {p : ℂ[X]} {n : ℕ} (hn:0 < n) (hcrit:∀ z,p.derivative.eval z=0 → ‖p.eval z‖ ≤ 1)
    {φ G : ℂ → ℂ} (hc:ContinuousOn φ {w | 1 < ‖w‖})
    (he:∀ w,1 < ‖w‖ → p.eval (φ w)=w^n)
    (hG:ContinuousAt G 0) (hG0:G 0=1)
    (hinfty:∀ᶠ w in Bornology.cobounded ℂ,φ w=w*G w⁻¹) :
    InjOn φ {w | 1 < ‖w‖}:=by
  let D:Set ℂ:={w : ℂ | 1 < ‖w‖}
  have cov:IsCoveringMap (D.restrictPreimage p.eval):=(p.isCoveringMapOn_eval.mono (t:=D) (by
      rintro _ h ⟨z,hz,rfl⟩;exact (not_lt_of_ge (hcrit z hz)) h)).isCoveringMap_restrictPreimage
  let J:=Ici (1 : ℝ);have:PreconnectedSpace J:=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici;let W (w : ℂ) (r : ℝ) : ℂ:=(r : ℂ)*w;have h0 (w:D) (r:J):W w r ∈ D:=(by change 1 < ‖(r.val : ℂ)*w.val‖;rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le r.property)];exact w.property.trans_le (le_mul_of_one_le_left (norm_nonneg _) r.property))
  let F (w:D) (r:J):p.eval ⁻¹' D:=⟨φ (W w r),by
    change 1 < ‖p.eval (φ _)‖;rw [he _ (h0 w r),norm_pow];exact one_lt_pow₀ (h0 w r) hn.ne'⟩
  have hF (w:D):Continuous (F w):=(by apply Continuous.subtype_mk;apply hc.comp_continuous _ (h0 w);dsimp [W];fun_prop)
  have h1 (w:D):Tendsto (fun r : ℝ=>φ (W w r) / (r : ℂ)) atTop (𝓝 w.val):=by
    have hW:Tendsto (W w) atTop (Bornology.cobounded ℂ):=by
      apply tendsto_norm_atTop_iff_cobounded.mp;apply (tendsto_id.atTop_mul_const (zero_lt_one.trans w.property)).congr'
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      simp [W,abs_of_nonneg hr]
    have hGli:=hG.tendsto.comp (tendsto_inv₀_cobounded.comp hW)
    have H:Tendsto (fun r=>w.val*G (W w r)⁻¹) atTop (𝓝 w.val):=by simpa [hG0] using hGli.const_mul w.val
    apply H.congr'
    filter_upwards [hW.eventually hinfty,eventually_gt_atTop (0 : ℝ)] with r hr hr0
    rw [hr,eq_div_iff (Complex.ofReal_ne_zero.mpr hr0.ne')];dsimp [W];ring
  intro x hx y hy hxy;let u:D:=⟨x,hx⟩;let v:D:=⟨y,hy⟩;have h2:x^n=y^n:=(he x hx).symm.trans ((congrArg p.eval hxy).trans (he y hy))
  have h3:F u=F v:=by
    apply cov.eq_of_comp_eq (hF u) (hF v) _ (⟨1,show (1 : ℝ) ≤ 1 from le_rfl⟩:J)
    · apply Subtype.ext;simpa [F,W,u,v] using hxy
    · funext r;apply Subtype.ext
      change p.eval (φ (W u r))=p.eval (φ (W v r));rw [he _ (h0 u r),he _ (h0 v r)];simp [W,u,v,mul_pow,h2]
  apply tendsto_nhds_unique_of_eventuallyEq (h1 u) (h1 v)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  exact congrArg (fun a:p.eval ⁻¹' D=>a.val / (r : ℂ)) (congrFun h3 ⟨r,hr⟩)
private lemma D11 {p : ℂ[X]} {n : ℕ} (hd:p.natDegree=n) (hn:0 < n) {φ : ℂ → ℂ} (hi:InjOn φ {w | 1 < ‖w‖}) (he:∀ w,1 < ‖w‖ → p.eval (φ w)=w^n):SurjOn φ {w | 1 < ‖w‖} {z | 1 < ‖p.eval z‖}:=by
  classical
  intro z hz;let b:=p.eval z;have hb:1 < ‖b‖:=hz;have h0:=norm_pos_iff.mp (zero_lt_one.trans hb);let T:=(nthRoots n b).toFinset;let U:=(p - C b).roots.toFinset;have hpri:=Complex.isPrimitiveRoot_exp n hn.ne'
  have hc:T.card=n:=by
    rw [show T.card=(nthRoots n b).card from Multiset.toFinset_card_of_nodup (hpri.nthRoots_nodup h0)]
    rw [hpri.card_nthRoots,if_pos ⟨b^((n : ℂ)⁻¹),by
      rw [← Complex.cpow_mul_nat,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'),Complex.cpow_one]⟩]
  have h1 {w} (hw:w ∈ T):w^n=b:=(mem_nthRoots hn).mp (Multiset.mem_toFinset.mp hw)
  have hD {w} (hw:w ∈ T):1 < ‖w‖:=by
    by_contra! h
    have H:=pow_le_one₀ (norm_nonneg w) h (n:=n);rw [← norm_pow,h1 hw] at H;exact hb.not_ge H
  have h2:(p - C b).natDegree=n:=by rw [Polynomial.natDegree_sub_C,hd]
  have h3:p - C b ≠ 0:=by intro h;rw [h,Polynomial.natDegree_zero] at h2;omega
  have h4 (y : ℂ):y ∈ U ↔ p.eval y=b:=(by simp [U,Polynomial.mem_roots h3,Polynomial.IsRoot,sub_eq_zero]);have h5:T.image φ ⊆ U:=(by intro a ha;obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp ha;exact (h4 _).mpr ((he _ (hD hw)).trans (h1 hw)));have h6:U.card ≤ (T.image φ).card:=(by rw [Finset.card_image_of_injOn (hi.mono (fun w hw=>hD hw)),hc];exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans_eq h2));have heq:=Finset.eq_of_subset_of_card_le h5 h6;obtain ⟨w,hw,h7⟩:=Finset.mem_image.mp (heq.symm ▸ (h4 z).mpr rfl);exact ⟨w,hD hw,h7⟩
private lemma D12 {p : ℂ[X]} {n : ℕ} (hn:0 < n) (hp:p.Monic) (hd:p.natDegree=n) (hc:p.coeff (n - 1)=0) (hcrit:∀ z,p.derivative.eval z=0 → ‖p.eval z‖ ≤ 1):∃ φ G : ℂ → ℂ,AnalyticOnNhd ℂ φ {w | 1 < ‖w‖} ∧ BijOn φ {w | 1 < ‖w‖} {z | 1 < ‖p.eval z‖} ∧ (∀ w,1 < ‖w‖ → p.eval (φ w)=w^n) ∧ AnalyticAt ℂ G 0 ∧ G 0=1 ∧ HasDerivAt G 0 0 ∧ ∀ᶠ w in Bornology.cobounded ℂ,φ w=w*G w⁻¹:=by obtain ⟨φ,G,hφ,he,hG,h0,h1,h2⟩:=D9 hn hp hd hc hcrit;have hi:=D10 hn hcrit hφ.continuousOn he hG.continuousAt h0 h2;refine ⟨φ,G,hφ,⟨?_,hi,D11 hd hn hi he⟩,he,hG,h0,h1,h2⟩;intro w hw;change 1 < ‖p.eval (φ w)‖;rw [he _ hw,norm_pow];exact one_lt_pow₀ hw hn.ne'
private lemma D13 {p : ℂ[X]} {n : ℕ} (hn:0 < n) {φ : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ {w | 1 < ‖w‖}) (hb:BijOn φ {w | 1 < ‖w‖} {z | 1 < ‖p.eval z‖}) (he:∀ w,1 < ‖w‖ → p.eval (φ w)=w^n) {r : ℝ} (hr:1 < r)
    {w : ℂ → ℝ} (hw_cont:Continuous w) (hw_nn:∀ z,0 ≤ w z) :
    ∫ z in {z : ℂ | ‖p.eval z‖=r^n},w z ∂(μH[1]:Measure ℂ)=∫ θ in (0 : ℝ)..(2*π),w (φ (circleMap 0 r θ))*(r*‖deriv φ (circleMap 0 r θ)‖):=by
  let W:=circleMap 0 r;let γ (θ : ℝ):=φ (W θ);let v (θ : ℝ):=deriv φ (W θ)*(W θ*Complex.I);have hrp:=zero_lt_one.trans hr
  have hW (θ : ℝ):‖W θ‖=r:=by simp [W,circleMap_zero,abs_of_pos hrp]
  have h0 (θ : ℝ):1 < ‖W θ‖:=hr.trans_eq (hW θ).symm;have hd (θ : ℝ):HasDerivAt γ (v θ) θ:=((hφ (W θ) (h0 θ)).differentiableAt.hasDerivAt).comp θ (hasDerivAt_circleMap 0 r θ)
  have hv:Continuous v:=by
    apply continuous_iff_continuousAt.mpr;intro θ
    exact (((hφ _ (h0 θ)).deriv.continuousAt.comp
      (hasDerivAt_circleMap 0 r θ).continuousAt)).mul
        ((hasDerivAt_circleMap 0 r θ).continuousAt.mul continuousAt_const)
  have h1 : γ '' Ioc 0 (2*π)={z : ℂ | ‖p.eval z‖=r^n}:=by
    rw [show γ '' Ioc 0 (2*π)=φ '' (W '' Ioc 0 (2*π)) from (image_image ..).symm,show W '' Ioc 0 (2*π)=Metric.sphere 0 r from
        (image_circleMap_Ioc 0 r).trans (by rw [abs_of_pos hrp])]
    ext z;constructor
    · rintro ⟨w,hw,rfl⟩
      have h:‖w‖=r:=by simpa using hw
      change ‖p.eval (φ w)‖=r^n;rw [he _ (h.symm ▸ hr),norm_pow,h]
    · intro hz
      change ‖p.eval z‖=r^n at hz;obtain ⟨w,hw,rfl⟩:=hb.surjOn (show 1 < ‖p.eval z‖ from (one_lt_pow₀ hr hn.ne').trans_eq hz.symm);rw [he w hw,norm_pow] at hz;exact ⟨w,by simpa using (pow_left_inj₀ (norm_nonneg _) hrp.le hn.ne').mp hz,rfl⟩
  have h2 {x y : ℝ} (h : γ x=γ y):W x=W y:=hb.injOn (h0 x) (h0 y) h;have hg:Continuous γ:=continuous_iff_continuousAt.mpr fun θ=>(hd θ).continuousAt;have hi:InjOn γ (Ioc 0 (2*π)):=(by rintro x ⟨hx1,hx2⟩ y ⟨hy1,hy2⟩ h;exact eq_of_circleMap_eq hrp.ne' (abs_lt.mpr ⟨by linarith,by linarith⟩) (h2 h))
  have piece {a b : ℝ} (hab:a ≤ b) (hba:b - a < 2*π):∫ z in γ '' Ioc a b,w z ∂(μH[1]:Measure ℂ)=∫ θ in Ioc a b,w (γ θ)*‖v θ‖:=by
    have hinj_ab:InjOn γ (Icc a b):=(by rintro x ⟨hx1,hx2⟩ y ⟨hy1,hy2⟩ h;exact eq_of_circleMap_eq hrp.ne' (abs_lt.mpr ⟨by linarith,by linarith⟩) (h2 h))
    exact D6 hab hinj_ab (fun t _=>hd t) hv.continuousOn
      measurableSet_Ioc Ioc_subset_Icc_self hw_cont.continuousOn hw_nn
  let A:=Ioc (0 : ℝ) π;let B:=Ioc π (2*π);have h3:A ∪ B=Ioc 0 (2*π):=Ioc_union_Ioc_eq_Ioc Real.pi_pos.le (by linarith [Real.pi_pos]);have hA:A ⊆ Ioc 0 (2*π):=h3 ▸ subset_union_left;have hB:B ⊆ Ioc 0 (2*π):=h3 ▸ subset_union_right;have h4:Disjoint A B:=disjoint_left.mpr fun _ h k=>k.1.not_ge h.2
  have hdis':Disjoint (γ '' A) (γ '' B):=(by apply disjoint_left.mpr;rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,heq⟩;exact disjoint_left.mp h4 hx ((hi (hB hy) (hA hx) heq) ▸ hy));have h5:MeasurableSet (γ '' A):=measurableSet_Ioc.image_of_continuousOn_injOn hg.continuousOn (hi.mono hA);have h6:MeasurableSet (γ '' B):=measurableSet_Ioc.image_of_continuousOn_injOn hg.continuousOn (hi.mono hB)
  have h7:∀ (a b : ℝ),a ≤ b → b - a < 2*π → IntegrableOn w (γ '' Ioc a b) (μH[1]:Measure ℂ):=by
    intro a b hab hba;have hinj_ab:InjOn γ (Icc a b):=(by rintro x ⟨hx1,hx2⟩ y ⟨hy1,hy2⟩ h;exact eq_of_circleMap_eq hrp.ne' (abs_lt.mpr ⟨by linarith,by linarith⟩) (h2 h));have hK_cpt:IsCompact (γ '' Icc a b):=isCompact_Icc.image_of_continuousOn hg.continuousOn;obtain ⟨M,hM⟩:=hK_cpt.exists_bound_of_continuousOn hw_cont.continuousOn;have h8:(μH[1]:Measure ℂ) (γ '' Ioc a b) < ⊤:=(by refine (measure_mono (image_mono Ioc_subset_Icc_self)).trans_lt ?_;rw [D4 hab hinj_ab (fun t _=>hd t) hv.continuousOn];exact ENNReal.ofReal_lt_top)
    have:IsFiniteMeasure ((μH[1]:Measure ℂ).restrict (γ '' Ioc a b)):=⟨by rw [Measure.restrict_apply_univ];exact h8⟩
    refine (integrable_const M).mono'
      (hw_cont.aestronglyMeasurable.mono_measure (Measure.restrict_mono (subset_univ _) le_rfl)) ?_
    have h9:MeasurableSet (γ '' Ioc a b):=measurableSet_Ioc.image_of_continuousOn_injOn hg.continuousOn (hinj_ab.mono Ioc_subset_Icc_self);rw [ae_restrict_iff' h9];exact Eventually.of_forall fun z hz=>hM z (image_mono Ioc_subset_Icc_self hz)
  have h10:=h7 0 π Real.pi_pos.le (by linarith [Real.pi_pos]);have h11:=h7 π (2*π) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]);have h12:IntegrableOn (fun θ=>w (γ θ)*‖v θ‖) A:=((hw_cont.comp hg).mul hv.norm).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self;have h13:IntegrableOn (fun θ=>w (γ θ)*‖v θ‖) B:=((hw_cont.comp hg).mul hv.norm).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self;rw [← h1,← h3,image_union,setIntegral_union hdis' h6 h10 h11,piece Real.pi_pos.le (by linarith [Real.pi_pos]),piece (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),← setIntegral_union h4 measurableSet_Ioc h12 h13,h3,← intervalIntegral.integral_of_le Real.two_pi_pos.le];refine intervalIntegral.integral_congr fun θ _=>?_;simp only [γ,v,norm_mul,hW,Complex.norm_I,mul_one];ring
private lemma D14 {b : ℕ → ℂ} (hb:Summable (fun k=>‖b k‖))
    {g : ℂ → ℂ} (hg:∀ z : ℂ,‖z‖=1 → HasSum (fun k : ℕ=>b k*z^k) (g z)) :
    HasSum (fun k=>‖b k‖^2) (Real.circleAverage (fun z=>‖g z‖^2) 0 1):=by
  classical
  let P (N : ℕ) : ℂ[X]:=∑ k ∈ Finset.range N,Polynomial.monomial k (b k);have h0 (N k : ℕ):(P N).coeff k=if k < N then b k else 0:=(by simp [P,Polynomial.coeff_monomial,Finset.sum_ite_eq'])
  have h1 (N : ℕ) (z : ℂ):(P N).eval z=∑ k ∈ Finset.range N,b k*z^k:=(by simp [P,Polynomial.eval_finsetSum])
  have h2 (N : ℕ):Real.circleAverage (fun z=>‖(P N).eval z‖^2) 0 1=∑ k ∈ Finset.range N,‖b k‖^2:=by
    rw [← Polynomial.sum_sq_norm_coeff_eq_circleAverage];have hs:(P N).support ⊆ Finset.range N:=(by intro k hk;by_contra h;exact (Polynomial.mem_support_iff.mp hk) (by simp [h0,Finset.mem_range.mpr.mt h]))
    calc ∑ k ∈ (P N).support,‖(P N).coeff k‖^2
        = ∑ k ∈ Finset.range N,‖(P N).coeff k‖^2:=Finset.sum_subset hs
          (fun k _ hk=>by simp [Polynomial.notMem_support_iff.mp hk])
      _ = ∑ k ∈ Finset.range N,‖b k‖^2:=Finset.sum_congr rfl (fun k hk=>by rw [h0,if_pos (Finset.mem_range.mp hk)])
  let W:=circleMap 0 1;let μ:=volume.restrict (Ioc (0 : ℝ) (2*π))
  have hw (t : ℝ):‖W t‖=1:=by simp [W,circleMap_zero]
  have hc (N : ℕ):Continuous (fun t : ℝ=>‖(P N).eval (W t)‖^2):=by dsimp [W];fun_prop
  have h3 (N : ℕ) (t : ℝ):‖(P N).eval (W t)‖ ≤ ∑' k,‖b k‖:=(by rw [h1];apply (norm_sum_le ..).trans;simpa [norm_mul,norm_pow,hw] using hb.sum_le_tsum (Finset.range N) (fun k _=>norm_nonneg _))
  have H:Tendsto (fun N=>∫ t,‖(P N).eval (W t)‖^2 ∂μ) atTop
      (𝓝 (∫ t,‖g (W t)‖^2 ∂μ)):=by
    apply MeasureTheory.tendsto_integral_of_dominated_convergence (fun _=>(∑' k,‖b k‖)^2) (fun N=>(hc N).aestronglyMeasurable) (integrable_const _)
    · intro N;exact ae_of_all μ fun t=>by simp;gcongr;exact h3 N t
    · exact ae_of_all μ fun t=>by
        simpa only [h1] using ((hg (W t) (hw t)).tendsto_sum_nat.norm.pow 2)
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun k=>sq_nonneg _) _).mpr;simp_rw [← h2]
  simpa only [Real.circleAverage,intervalIntegral.integral_of_le Real.two_pi_pos.le,smul_eq_mul] using
    H.const_mul (2*π)⁻¹
private lemma D15 {p : ℂ[X]} {n : ℕ} (hn:0 < n) {φ : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ {w | 1 < ‖w‖}) (he:∀ w,1 < ‖w‖ → p.eval (φ w)=w^n) {w : ℂ} (hw:1 < ‖w‖):p.derivative.eval (φ w)*deriv φ w=(n : ℂ)*w^(n - 1):=by
  have hop:IsOpen {z : ℂ | 1 < ‖z‖}:=isOpen_lt continuous_const continuous_norm;have hd1:HasDerivAt (fun z=>p.eval (φ z)) (p.derivative.eval (φ w)*deriv φ w) w:=(p.hasDerivAt (φ w)).comp w (hφ w hw).differentiableAt.hasDerivAt;have hd2:HasDerivAt (fun z : ℂ=>z^n) ((n : ℂ)*w^(n - 1)) w:=(by simpa using hasDerivAt_pow n w)
  exact hd1.unique (hd2.congr_of_eventuallyEq
    (Eventually.mono (hop.mem_nhds hw) fun u hu=>he u hu))
private lemma D16 {p : ℂ[X]} {n : ℕ} (hn:0 < n) {φ : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ {w | 1 < ‖w‖}) (he:∀ w,1 < ‖w‖ → p.eval (φ w)=w^n) {w : ℂ} (hw:1 < ‖w‖):deriv φ w ≠ 0:=by have hmul:=D15 hn hφ he hw;have h1:w ≠ 0:=norm_ne_zero_iff.mp (zero_lt_one.trans hw).ne';have h2:(n : ℂ)*w^(n - 1) ≠ 0:=mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ h1);intro h0;rw [h0,mul_zero] at hmul;exact h2 hmul.symm
private lemma D17 {p : ℂ[X]} {n : ℕ} (hn:0 < n) {φ G : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ {w | 1 < ‖w‖}) (he:∀ w,1 < ‖w‖ → p.eval (φ w)=w^n) (hG:AnalyticAt ℂ G 0) (hG0:G 0=1) (hG':HasDerivAt G 0 0) (hinfty:∀ᶠ w in Bornology.cobounded ℂ,φ w=w*G w⁻¹):∃ g : ℂ → ℂ,AnalyticOnNhd ℂ g {w | 1 < ‖w‖} ∧ (∀ w,1 < ‖w‖ → g w^2=deriv φ w) ∧ Tendsto g (Bornology.cobounded ℂ) (𝓝 1):=by
  let D:Set ℂ:={w : ℂ | 1 < ‖w‖};have h0:IsOpen D:=isOpen_lt continuous_const continuous_norm;let F : ℂ → ℂ:=deriv φ;have h3:AnalyticOnNhd ℂ F D:=fun w hw=>(hφ w hw).deriv;have h4:∀ w ∈ D,F w ≠ 0:=fun w hw=>D16 hn hφ he hw
  have hF_lim:Tendsto F (Bornology.cobounded ℂ) (𝓝 1):=by
    have hev_an:∀ᶠ w in Bornology.cobounded ℂ,AnalyticAt ℂ G w⁻¹:=tendsto_inv₀_cobounded.eventually hG.eventually_analyticAt
    obtain ⟨R₀,_,hR₀⟩:=hasBasis_cobounded_norm.eventually_iff.mp
      (hinfty.and (hev_an.and (eventually_cobounded_le_norm (E:=ℂ) 2)))
    have hEq:∀ᶠ w in Bornology.cobounded ℂ,F w=G w⁻¹ - w⁻¹*deriv G w⁻¹:=by
      filter_upwards [eventually_cobounded_le_norm (E:=ℂ) (R₀+1)] with w hw
      have hopen:IsOpen {z : ℂ | R₀ < ‖z‖}:=isOpen_lt continuous_const continuous_norm;have h5:R₀ < ‖w‖:=lt_of_lt_of_le (lt_add_one R₀) hw
      have h6:w ≠ 0:=norm_ne_zero_iff.mp (by
        have:=(hR₀ (le_of_lt h5)).2.2;linarith)
      have h7 : φ =ᶠ[𝓝 w] fun z=>z*G z⁻¹:=by
        filter_upwards [hopen.mem_nhds h5] with z hz
        exact (hR₀ (le_of_lt hz)).1
      have hGa:=(hR₀ (le_of_lt h5)).2.1.differentiableAt.hasDerivAt;have h8:HasDerivAt (fun z : ℂ=>z⁻¹) (-(w^2)⁻¹) w:=hasDerivAt_inv h6;have hd_prod:HasDerivAt (fun z : ℂ=>z*G z⁻¹) (1*G w⁻¹+w*(deriv G w⁻¹ * -(w^2)⁻¹)) w:=(hasDerivAt_id w).mul (hGa.comp w h8);have h9:F w=1*G w⁻¹+w*(deriv G w⁻¹ * -(w^2)⁻¹):=(hd_prod.congr_of_eventuallyEq h7).deriv;rw [h9];field_simp [h6];ring
    have hG_lim:Tendsto (fun w : ℂ=>G w⁻¹) (Bornology.cobounded ℂ) (𝓝 1):=(by rw [← hG0];exact hG.continuousAt.tendsto.comp tendsto_inv₀_cobounded);have h10:Tendsto (fun w : ℂ=>deriv G w⁻¹) (Bornology.cobounded ℂ) (𝓝 0):=(by have hGa_deriv:ContinuousAt (deriv G) 0:=hG.deriv.continuousAt;rw [← hG'.deriv];exact hGa_deriv.tendsto.comp tendsto_inv₀_cobounded);have h_rhs:Tendsto (fun w : ℂ=>G w⁻¹ - w⁻¹*deriv G w⁻¹) (Bornology.cobounded ℂ) (𝓝 1):=(by simpa using hG_lim.sub (tendsto_inv₀_cobounded.mul h10));exact h_rhs.congr' (hEq.mono fun _ h=>h.symm)
  obtain ⟨R₁_raw,_,h53⟩:=hasBasis_cobounded_norm.eventually_iff.mp
    (hF_lim.eventually (Metric.ball_mem_nhds 1 (by norm_num:(0 : ℝ) < 1 / 2)))
  let R₁ : ℝ:=max R₁_raw 2;have h11:1 < R₁:=lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have h12:∀ w,R₁ ≤ ‖w‖ → ‖F w - 1‖ < 1 / 2:=fun w hw=>by
    simpa only [Complex.dist_eq] using Metric.mem_ball.mp (h53 ((le_max_left R₁_raw 2).trans hw))
  have h13:∀ w,R₁ ≤ ‖w‖ → F w ∈ Complex.slitPlane:=fun w hw =>
    D0 ((h12 w hw).trans (by norm_num))
  let K : ℝ:=R₁+1
  have hK_gt:1 < K:=by dsimp [K];linarith
  let q : ℂ → ℂ:=fun z=>deriv F z / F z
  have hq_an:AnalyticOnNhd ℂ q D:=fun z hz =>
    (h3 z hz).deriv.div (h3 z hz) (h4 z hz)
  have hq_cont:ContinuousOn q D:=hq_an.continuousOn;have hqd_cont:ContinuousOn (deriv q) D:=AnalyticOnNhd.continuousOn (fun z hz=>(hq_an z hz).deriv)
  let L : ℂ → ℂ:=fun w =>
    Complex.log (F ((K : ℂ)*w)) - ∫ t in (1 : ℝ)..K,w*q ((t : ℂ)*w)
  have h14:∀ w₀ ∈ D,HasDerivAt L (q w₀) w₀:=by
    intro w₀ hw₀;have h15:1 < ‖w₀‖:=hw₀;let δ : ℝ:=(‖w₀‖ - 1) / 2
    have hδ : 0 < δ:=by dsimp [δ];linarith
    let s:Set ℂ:=Metric.closedBall w₀ δ
    have h16:s ⊆ D:=by
      intro w hw;change 1 < ‖w‖;have hd:‖w₀ - w‖ ≤ δ:=(by simpa [dist_eq_norm,norm_sub_rev] using Metric.mem_closedBall.mp hw);have:=norm_sub_norm_le w₀ w;dsimp [δ] at hd ⊢;linarith [h15]
    have h17:∀ t ∈ Icc (1 : ℝ) K,∀ w ∈ s,(t : ℂ)*w ∈ D:=(by intro t ht w hw;change 1 < ‖(t : ℂ)*w‖;rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le ht.1)];exact (h16 hw).trans_le (le_mul_of_one_le_left (norm_nonneg _) ht.1));let h18:Set (ℝ × ℂ):=Icc (1 : ℝ) K ×ˢ s;have hKset_cpt:IsCompact h18:=isCompact_Icc.prod (isCompact_closedBall w₀ δ);let ψ : ℝ × ℂ → ℝ:=fun p=>‖q ((p.1 : ℂ)*p.2)+(p.1 : ℂ)*p.2*deriv q ((p.1 : ℂ)*p.2)‖
    have hψ_cont:ContinuousOn ψ h18:=by
      have hmap:ContinuousOn (fun p : ℝ × ℂ=>(p.1 : ℂ)*p.2) h18:=(by refine Continuous.continuousOn ?_;fun_prop);have h19:MapsTo (fun p : ℝ × ℂ=>(p.1 : ℂ)*p.2) h18 D:=fun p hp=>h17 p.1 hp.1 p.2 hp.2;exact ((hq_cont.comp hmap h19).add (hmap.mul (hqd_cont.comp hmap h19))).norm
    obtain ⟨M,hM⟩:=hKset_cpt.exists_bound_of_continuousOn hψ_cont;let h20 : ℂ → ℝ → ℂ:=fun w t=>w*q ((t : ℂ)*w);let h21 : ℂ → ℝ → ℂ:=fun w t=>q ((t : ℂ)*w)+(t : ℂ)*w*deriv q ((t : ℂ)*w)
    have h22:∀ x ∈ s,ContinuousOn (fun t : ℝ=>h20 x t) (Icc 1 K):=by
      intro x hx;have hmap:ContinuousOn (fun t : ℝ=>(t : ℂ)*x) (Icc 1 K):=(by refine Continuous.continuousOn ?_;fun_prop);have h19:MapsTo (fun t : ℝ=>(t : ℂ)*x) (Icc 1 K) D:=fun t ht=>h17 t ht x hx;exact continuousOn_const.mul (hq_cont.comp hmap h19)
    have h23:s ∈ 𝓝 w₀:=Metric.closedBall_mem_nhds w₀ hδ
    have h24:∀ᶠ x in 𝓝 w₀,AEStronglyMeasurable (h20 x) (volume.restrict (uIoc 1 K)):=by
      filter_upwards [h23] with x hx
      rw [uIoc_of_le hK_gt.le];exact ((h22 x hx).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have h25:IntervalIntegrable (h20 w₀) volume 1 K:=(h22 w₀ (Metric.mem_closedBall_self hδ.le)).intervalIntegrable_of_Icc hK_gt.le
    have h26:AEStronglyMeasurable (h21 w₀) (volume.restrict (uIoc 1 K)):=by
      rw [uIoc_of_le hK_gt.le]
      have hcont':ContinuousOn (h21 w₀) (Icc 1 K):=by
        intro t ht;have:=hψ_cont ⟨t,w₀⟩ ⟨ht,Metric.mem_closedBall_self hδ.le⟩;have hmap:ContinuousOn (fun τ : ℝ=>(τ : ℂ)*w₀) (Icc 1 K):=(by refine Continuous.continuousOn ?_;fun_prop);have h19:MapsTo (fun τ : ℝ=>(τ : ℂ)*w₀) (Icc 1 K) D:=fun τ hτ=>h17 τ hτ w₀ (Metric.mem_closedBall_self hδ.le);exact ((hq_cont.comp hmap h19).add (hmap.mul (hqd_cont.comp hmap h19))) t ht
      exact (hcont'.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have h28:∀ᵐ t ∂volume,t ∈ uIoc 1 K → ∀ x ∈ s,‖h21 x t‖ ≤ M:=(by refine Eventually.of_forall fun t ht x hx=>?_;rw [uIoc_of_le hK_gt.le] at ht;have h:=hM (t,x) ⟨Ioc_subset_Icc_self ht,hx⟩;rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at h;exact h)
    have h29:∀ᵐ t ∂volume,t ∈ uIoc 1 K → ∀ x ∈ s,HasDerivAt (fun w=>h20 w t) (h21 x t) x:=by
      refine Eventually.of_forall fun t ht x hx=>?_;rw [uIoc_of_le hK_gt.le] at ht;have hmx:=h17 t (Ioc_subset_Icc_self ht) x hx;have hqd:=(hq_an ((t : ℂ)*x) hmx).differentiableAt.hasDerivAt;have h31:HasDerivAt (fun w : ℂ=>(t : ℂ)*w) (t : ℂ) x:=(by simpa using (hasDerivAt_id x).const_mul (t : ℂ))
      have hcomp:=hqd.comp x h31;exact ((hasDerivAt_id x).mul hcomp).congr_deriv (by dsimp [h21];ring)
    have h32:=(intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      h23 h24 h25 h26 h28 intervalIntegrable_const h29).2
    have hFTC:∫ t in (1 : ℝ)..K,h21 w₀ t=(K : ℂ)*q ((K : ℂ)*w₀) - q w₀:=by
      have h33:∀ t ∈ uIcc 1 K,HasDerivAt (fun τ : ℝ=>(τ : ℂ)*q ((τ : ℂ)*w₀)) (h21 w₀ t) t:=by
        intro t ht;rw [uIcc_of_le hK_gt.le] at ht;have hmt:=h17 t ht w₀ (Metric.mem_closedBall_self hδ.le);have hqd:=(hq_an ((t : ℂ)*w₀) hmt).differentiableAt.hasDerivAt
        have h35:HasDerivAt (fun τ : ℝ=>q ((τ : ℂ)*w₀)) (deriv q ((t : ℂ)*w₀)*w₀) t:=by
          have h1:HasDerivAt (fun z : ℂ=>z*w₀) w₀ (t : ℂ):=(by simpa using (hasDerivAt_id (t : ℂ)).mul_const w₀);exact (hqd.comp (t : ℂ) h1).comp_ofReal
        exact ((Complex.ofRealCLM.hasDerivAt).mul h35).congr_deriv (by dsimp [h21];ring)
      have h36:IntervalIntegrable (h21 w₀) volume 1 K:=by
        have hmap:ContinuousOn (fun τ : ℝ=>(τ : ℂ)*w₀) (Icc 1 K):=(by refine Continuous.continuousOn ?_;fun_prop);have h19:MapsTo (fun τ : ℝ=>(τ : ℂ)*w₀) (Icc 1 K) D:=fun τ hτ=>h17 τ hτ w₀ (Metric.mem_closedBall_self hδ.le);exact ((hq_cont.comp hmap h19).add (hmap.mul (hqd_cont.comp hmap h19))).intervalIntegrable_of_Icc hK_gt.le
      have heq:=intervalIntegral.integral_eq_sub_of_hasDerivAt h33 h36;simpa using heq
    rw [hFTC] at h32;have h38:R₁ ≤ ‖(K : ℂ)*w₀‖:=(by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans hK_gt)];nlinarith [h15]);have h39:(K : ℂ)*w₀ ∈ D:=(by change 1 < ‖(K : ℂ)*w₀‖;linarith)
    have hlog_d:HasDerivAt (fun w : ℂ=>Complex.log (F ((K : ℂ)*w))) ((K : ℂ)*q ((K : ℂ)*w₀)) w₀:=by
      have hlog:=Complex.hasDerivAt_log (h13 _ h38);have hF':=(h3 _ h39).differentiableAt.hasDerivAt;have hmul':HasDerivAt (fun w : ℂ=>(K : ℂ)*w) (K : ℂ) w₀:=(by simpa using (hasDerivAt_id w₀).const_mul (K : ℂ))
      have hcomp:HasDerivAt (fun w : ℂ=>Complex.log (F ((K : ℂ)*w))) ((F ((K : ℂ)*w₀))⁻¹*(deriv F ((K : ℂ)*w₀)*(K : ℂ))) w₀:=hlog.comp_of_eq w₀ (hF'.comp_of_eq w₀ hmul' rfl) rfl;exact hcomp.congr_deriv (by dsimp [q];ring)
    exact (hlog_d.sub h32).congr_deriv (by ring)
  let H : ℂ → ℂ:=fun w=>F w*cexp (-L w);have h41:∀ w ∈ D,HasDerivAt H 0 w:=(by intro w hw;have hFd:=(h3 w hw).differentiableAt.hasDerivAt;have hLd:=h14 w hw;have hEd:=hLd.neg.cexp;exact (hFd.mul hEd).congr_deriv (by dsimp [q];field_simp [h4 w hw];ring))
  have h43:∀ w,R₁ ≤ ‖w‖ → L w=Complex.log (F w):=by
    intro w hw
    have h33:∀ t ∈ uIcc 1 K,HasDerivAt (fun τ : ℝ=>Complex.log (F ((τ : ℂ)*w))) (w*q ((t : ℂ)*w)) t:=by
      intro t ht;rw [uIcc_of_le hK_gt.le] at ht;have htn:R₁ ≤ ‖(t : ℂ)*w‖:=(by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le ht.1)];exact hw.trans (le_mul_of_one_le_left (norm_nonneg _) ht.1))
      have htd:(t : ℂ)*w ∈ D:=by change 1 < ‖(t : ℂ)*w‖;linarith
      have hF':=(h3 _ htd).differentiableAt.hasDerivAt;have h31:HasDerivAt (fun τ : ℝ=>(τ : ℂ)*w) w t:=(by simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).mul_const w)
      have hlog:=Complex.hasDerivAt_log (h13 _ htn)
      exact (hlog.comp t ((hF'.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h31)).congr_deriv
        (by dsimp [q];ring)
    have h36:IntervalIntegrable (fun τ : ℝ=>w*q ((τ : ℂ)*w)) volume 1 K:=by
      have hmap:ContinuousOn (fun τ : ℝ=>(τ : ℂ)*w) (Icc 1 K):=(by refine Continuous.continuousOn ?_;fun_prop)
      have h19:MapsTo (fun τ : ℝ=>(τ : ℂ)*w) (Icc 1 K) D:=by
        intro τ hτ;change 1 < ‖(τ : ℂ)*w‖;rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le hτ.1)]
        have h1:1 < ‖w‖:=by linarith
        exact h1.trans_le (le_mul_of_one_le_left (norm_nonneg _) hτ.1)
      exact (continuousOn_const.mul (hq_cont.comp hmap h19)).intervalIntegrable_of_Icc hK_gt.le
    have hFTC:=intervalIntegral.integral_eq_sub_of_hasDerivAt h33 h36;dsimp [L];rw [hFTC];simp
  have h46:∀ w,R₁ ≤ ‖w‖ → H w=1:=(by intro w hw;dsimp [H];rw [h43 w hw,Complex.exp_neg,Complex.exp_log (h4 w (by change 1 < ‖w‖;linarith))];exact mul_inv_cancel₀ (h4 w (by change 1 < ‖w‖;linarith)))
  have h47:∀ w ∈ D,H w=1:=by
    intro w hw
    by_cases hwr:R₁ ≤ ‖w‖
    · exact h46 w hwr
    push_neg at hwr
    have hw_pos:0 < ‖w‖:=zero_lt_one.trans hw;let u : ℂ:=((‖w‖ : ℂ)⁻¹)*w;have h48:‖u‖=1:=(by dsimp [u];rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hw_pos,inv_mul_cancel₀ hw_pos.ne'])
    have h49:∀ t ∈ uIcc ‖w‖ R₁,HasDerivAt (fun τ : ℝ=>H ((τ : ℂ)*u)) 0 t:=by
      intro t ht;rw [uIcc_of_le hwr.le] at ht;have htd:(t : ℂ)*u ∈ D:=(by change 1 < ‖(t : ℂ)*u‖;rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,h48,mul_one,abs_of_pos (hw_pos.trans_le ht.1)];exact hw.trans_le ht.1);have h1:HasDerivAt (fun z : ℂ=>z*u) u (t : ℂ):=(by simpa using (hasDerivAt_id (t : ℂ)).mul_const u);simpa using ((h41 _ htd).comp (t : ℂ) h1).comp_ofReal
    have hFTC:=intervalIntegral.integral_eq_sub_of_hasDerivAt h49 (intervalIntegrable_const);simp only [intervalIntegral.integral_zero] at hFTC;have huR:‖(R₁ : ℂ)*u‖=R₁:=(by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans h11),h48,mul_one])
    have huw:(‖w‖ : ℂ)*u=w:=(by dsimp [u];rw [← mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hw_pos.ne'),one_mul]);rw [huw] at hFTC;have hR:=h46 ((R₁ : ℂ)*u) (le_of_eq huR.symm);rw [hR] at hFTC;exact (sub_eq_zero.mp hFTC.symm).symm
  let g : ℂ → ℂ:=fun w=>cexp (L w / 2);refine ⟨g,?_,?_,?_⟩
  · have hL_diff:DifferentiableOn ℂ L D:=fun w hw=>(h14 w hw).differentiableAt.differentiableWithinAt
    have h51:AnalyticOnNhd ℂ L D:=hL_diff.analyticOnNhd h0;exact fun w hw=>((h51 w hw).div analyticAt_const two_ne_zero).cexp
  · intro w hw
    dsimp [g];rw [← Complex.exp_nat_mul,show (2 : ℕ)*(L w / 2)=L w by ring];have h1:=h47 w hw;dsimp [H] at h1;rw [Complex.exp_neg] at h1
    have h2:F w=cexp (L w):=by
      calc F w=F w*((cexp (L w))⁻¹*cexp (L w)):=by
            rw [inv_mul_cancel₀ (Complex.exp_ne_zero _),mul_one]
        _ = (F w*(cexp (L w))⁻¹)*cexp (L w):=(mul_assoc _ _ _).symm
        _ = 1*cexp (L w):=by rw [h1]
        _ = cexp (L w):=one_mul _
    exact h2.symm
  · have hg_lim:Tendsto (fun w : ℂ=>cexp (Complex.log (F w) / 2)) (Bornology.cobounded ℂ) (𝓝 1):=by
      have hlog_cont:ContinuousAt Complex.log 1:=(Complex.hasDerivAt_log Complex.one_mem_slitPlane).continuousAt;have hlog_lim:Tendsto (fun w : ℂ=>Complex.log (F w)) (Bornology.cobounded ℂ) (𝓝 0):=(by rw [← Complex.log_one];exact hlog_cont.tendsto.comp hF_lim)
      simpa using (hlog_lim.div_const 2).cexp
    refine hg_lim.congr' ?_
    filter_upwards [eventually_cobounded_le_norm (E:=ℂ) R₁] with w hw
    dsimp [g];rw [h43 w hw]
private noncomputable def D18 (a b : ℝ) (M k : ℕ) : ℝ:=a+((k : ℝ) / (M : ℝ))*(b - a)
private lemma D19 (a b : ℝ) (M : ℕ):D18 a b M 0=a:=by simp [D18]
private lemma D20 (a b : ℝ) {M : ℕ} (hM:0 < M):D18 a b M M=b:=by simp [D18,div_self (Nat.cast_ne_zero.mpr hM.ne':(M : ℝ) ≠ 0)]
private lemma D21 {a b : ℝ} (hab:a < b) {M k : ℕ} (hM:0 < M):D18 a b M k < D18 a b M (k+1):=by
  dsimp [D18];have h0:(0 : ℝ) < (M : ℝ):=Nat.cast_pos.mpr hM;have h1:0 < b - a:=sub_pos.mpr hab
  have hk:((k : ℝ) / (M : ℝ)) < (((k+1 : ℕ) : ℝ) / (M : ℝ)):=by
    apply div_lt_div_of_pos_right _ h0
    exact_mod_cast Nat.lt_succ_self k
  nlinarith
private lemma D22 {a b : ℝ} (hab:a ≤ b) (M : ℕ) {k l : ℕ} (hkl:k ≤ l):D18 a b M k ≤ D18 a b M l:=by
  rcases eq_or_lt_of_le (Nat.zero_le M) with hM0 | hMpos
  · simp [D18,← hM0]
  · dsimp [D18]
    have hM_pos:(0 : ℝ) < (M : ℝ):=Nat.cast_pos.mpr hMpos;have hk:((k : ℝ) / (M : ℝ)) ≤ ((l : ℝ) / (M : ℝ)):=div_le_div_of_nonneg_right (Nat.cast_le.mpr hkl) hM_pos.le;nlinarith [sub_nonneg.mpr hab]
private lemma D23 {a b : ℝ} (hab:a ≤ b) {M k : ℕ} (hM:0 < M) (hk:k ≤ M):D18 a b M k ∈ Icc a b:=⟨calc a=D18 a b M 0:=(D19 a b M).symm
     _ ≤ D18 a b M k:=D22 hab M (Nat.zero_le k),
   calc D18 a b M k ≤ D18 a b M M:=D22 hab M hk
     _ = b:=D20 a b hM⟩
private lemma D24 (a b : ℝ) {M k : ℕ} (hM:0 < M):D18 a b M (k+1) - D18 a b M k=(b - a) / (M : ℝ):=by dsimp [D18];have h0:(M : ℝ) ≠ 0:=Nat.cast_ne_zero.mpr hM.ne';push_cast;field_simp [h0];ring
private lemma D25 {a b : ℝ} (hab:a ≤ b) {M : ℕ} (hM:0 < M):Ioc a b=⋃ k ∈ Finset.range M,Ioc (D18 a b M k) (D18 a b M (k+1)):=by
  ext t;simp only [mem_Ioc,mem_iUnion,Finset.mem_range,exists_prop];constructor
  · rintro ⟨hat,htb⟩
    have h0:0 ≤ (t - a) / ((b - a) / (M : ℝ)):=(by have h3:0 < b - a:=sub_pos.mpr (hat.trans_le htb);have hM_pos:(0 : ℝ) < (M : ℝ):=Nat.cast_pos.mpr hM;positivity);let N : ℕ:=Nat.ceil ((t - a) / ((b - a) / (M : ℝ)));have h3:0 < b - a:=sub_pos.mpr (hat.trans_le htb);have hM_pos:(0 : ℝ) < (M : ℝ):=Nat.cast_pos.mpr hM;have h4:0 < (b - a) / (M : ℝ):=div_pos h3 hM_pos;have h5:0 < (t - a) / ((b - a) / (M : ℝ)):=div_pos (sub_pos.mpr hat) h4;have h6:0 < N:=Nat.ceil_pos.mpr h5
    have h7:N ≤ M:=(by refine Nat.ceil_le.mpr ?_;rw [div_div_eq_mul_div,div_le_iff₀ h3];have h1:t - a ≤ b - a:=sub_le_sub_right htb a;nlinarith);refine ⟨N - 1,by omega,?_,?_⟩
    · have h8:((N - 1 : ℕ) : ℝ) < (t - a) / ((b - a) / (M : ℝ)):=by
        have:=Nat.lt_ceil.mp (by omega:N - 1 < N);exact this
      dsimp [D18];rw [lt_div_iff₀ h4] at h8;have h9:(M : ℝ) ≠ 0:=hM_pos.ne';have h10:((N - 1 : ℕ) : ℝ)*((b - a) / (M : ℝ))=((N - 1 : ℕ) : ℝ) / (M : ℝ)*(b - a):=(by ring);linarith
    · have h11:(t - a) / ((b - a) / (M : ℝ)) ≤ (N : ℝ):=Nat.le_ceil _
      rw [show N - 1+1=N by omega];dsimp [D18];rw [div_le_iff₀ h4] at h11
      have h10:(N : ℝ)*((b - a) / (M : ℝ))=(N : ℝ) / (M : ℝ)*(b - a):=by ring
      linarith
  · rintro ⟨k,hk,h1,h2⟩
    refine ⟨lt_of_le_of_lt (calc a=D18 a b M 0:=(D19 a b M).symm
      _ ≤ D18 a b M k:=D22 hab M (Nat.zero_le k)) h1,?_⟩
    exact h2.trans (calc D18 a b M (k+1) ≤ D18 a b M M:=D22 hab M (Nat.succ_le_of_lt hk)
      _ = b:=D20 a b hM)
private lemma D26 (a b : ℝ) (M : ℕ):Pairwise fun i j : ℕ=>Disjoint (Ioc (D18 a b M i) (D18 a b M (i+1))) (Ioc (D18 a b M j) (D18 a b M (j+1))):=by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · apply disjoint_left.mpr
    intro t hi hj
    have h0:D18 a b M (i+1) ≤ D18 a b M j:=by
      rcases le_total a b with hab | hba
      · exact D22 hab M (Nat.succ_le_of_lt hlt)
      · exact absurd (hi.1.trans_le hi.2) (not_lt_of_ge (by
          rcases eq_or_lt_of_le (Nat.zero_le M) with hM0 | hMpos
          · simp [D18,← hM0]
          · dsimp [D18]
            have hM_pos:(0 : ℝ) < (M : ℝ):=Nat.cast_pos.mpr hMpos;have hk:((i : ℝ) / (M : ℝ)) ≤ (((i+1 : ℕ) : ℝ) / (M : ℝ)):=(by apply div_le_div_of_nonneg_right _ hM_pos.le;exact_mod_cast Nat.le_succ i)
            nlinarith [sub_nonpos.mpr hba]))
    exact (le_trans hi.2 h0).not_gt hj.1
  · exact absurd rfl hij
  · apply disjoint_left.mpr
    intro t hi hj
    have h0:D18 a b M (j+1) ≤ D18 a b M i:=by
      rcases le_total a b with hab | hba
      · exact D22 hab M (Nat.succ_le_of_lt hgt)
      · exact absurd (hi.1.trans_le hi.2) (not_lt_of_ge (by
          rcases eq_or_lt_of_le (Nat.zero_le M) with hM0 | hMpos
          · simp [D18,← hM0]
          · dsimp [D18]
            have hM_pos:(0 : ℝ) < (M : ℝ):=Nat.cast_pos.mpr hMpos;have hk:((i : ℝ) / (M : ℝ)) ≤ (((i+1 : ℕ) : ℝ) / (M : ℝ)):=(by apply div_le_div_of_nonneg_right _ hM_pos.le;exact_mod_cast Nat.le_succ i)
            nlinarith [sub_nonpos.mpr hba]))
    exact (le_trans hj.2 h0).not_gt hi.1
private lemma D27 {a b : ℝ} (hba:b - a ≤ 2*π):InjOn (fun t : ℝ=>cexp ((t : ℂ)*Complex.I)) (Ioo a b):=by
  intro x hx y hy hxy;have h0:circleMap 0 1 x=circleMap 0 1 y:=(by simpa [circleMap] using hxy);exact eq_of_circleMap_eq one_ne_zero (abs_lt.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩) h0
private lemma D28 {w : ℂ} (hw:‖w‖=1):∃ t ∈ Ico (0 : ℝ) (2*π),cexp ((t : ℂ)*Complex.I)=w:=by
  have h0:w ∈ Metric.sphere (0 : ℂ) 1:=by simpa using hw
  have h1:circleMap 0 1 '' Ioc (0 : ℝ) (2*π)=Metric.sphere (0 : ℂ) 1:=(by simp);obtain ⟨θ,hθ,hθ_eq⟩:=h1 ▸ h0
  rcases eq_or_lt_of_le hθ.2 with rfl | hlt
  · refine ⟨0,⟨le_rfl,Real.two_pi_pos⟩,?_⟩
    simpa [circleMap] using hθ_eq
  · refine ⟨θ,⟨hθ.1.le,hlt⟩,?_⟩
    simpa [circleMap] using hθ_eq
private lemma D29 (p : ℂ[X]) (hp:0 < p.natDegree) (w : ℂ) :
    {z : ℂ | p.eval z=w}.Finite:=by
  have h0:(p - C w).natDegree=p.natDegree:=Polynomial.natDegree_sub_C;have h1:p - C w ≠ 0:=(by intro h;rw [h,Polynomial.natDegree_zero] at h0;omega)
  refine ((p - C w).roots.toFinset.finite_toSet).subset fun z hz=>?_;simpa [Polynomial.mem_roots h1,Polynomial.IsRoot,sub_eq_zero] using hz
private def D30 (p : ℂ[X]) (S:Set ℝ):Set ℂ :=
  {z : ℂ | ∃ t ∈ S,p.eval z=cexp ((t : ℂ)*Complex.I)}
private lemma D31 {p : ℂ[X]} {S:Set ℝ} (hS:IsClosed S) (hS_bdd:Bornology.IsBounded S):IsClosed (D30 p S):=by
  rw [Metric.isBounded_iff_subset_closedBall 0] at hS_bdd;obtain ⟨R,hR⟩:=hS_bdd;have hS_cpt:IsCompact S:=(isCompact_closedBall 0 R).of_isClosed_subset hS hR;have h0:D30 p S=p.eval ⁻¹' ((fun t : ℝ=>cexp ((t : ℂ)*Complex.I)) '' S):=(by ext z;simp [D30,mem_preimage,mem_image,eq_comm]);rw [h0];refine (hS_cpt.image (by fun_prop)).isClosed.preimage p.continuous
private lemma D32 {p : ℂ[X]} {n : ℕ} (hn:1 ≤ n) (hp:p.Monic) (hdp:p.natDegree=n) (y : ℝ):∃ F:Finset ℂ,F.card ≤ 2*n ∧ {z : ℂ | ‖p.eval z‖=1 ∧ z.re=y} ⊆ (F:Set ℂ):=by
  let q₁ : ℂ[X]:=C (y : ℂ)+C Complex.I*X;let q₂ : ℂ[X]:=C (y : ℂ) - C Complex.I*X;let A_poly : ℂ[X]:=p.comp q₁;let B_poly : ℂ[X]:=(p.map (starRingEnd ℂ)).comp q₂;let P_poly : ℂ[X]:=A_poly*B_poly - 1
  have h2:∀ t : ℝ,P_poly.eval (t : ℂ)=(‖p.eval ((y : ℂ)+(t : ℂ)*Complex.I)‖^2 : ℝ) - 1:=by
    intro t;have hA:A_poly.eval (t : ℂ)=p.eval ((y : ℂ)+(t : ℂ)*Complex.I):=(by simp only [A_poly,q₁,eval_comp,eval_add,eval_mul,eval_C,eval_X];ring)
    have hB:B_poly.eval (t : ℂ)=starRingEnd ℂ (p.eval ((y : ℂ)+(t : ℂ)*Complex.I)):=by
      have h3:q₂.eval (t : ℂ)=starRingEnd ℂ ((y : ℂ)+(t : ℂ)*Complex.I):=(by simp only [q₂,Polynomial.eval_sub,eval_mul,eval_C,eval_X,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I];ring);have h4:Polynomial.eval₂ (starRingEnd ℂ) (starRingEnd ℂ ((y : ℂ)+(t : ℂ)*Complex.I)) p=starRingEnd ℂ (p.eval ((y : ℂ)+(t : ℂ)*Complex.I)):=(Polynomial.hom_eval₂ p (RingHom.id ℂ) (starRingEnd ℂ) ((y : ℂ)+(t : ℂ)*Complex.I)).symm
      rw [show B_poly.eval (t : ℂ)=(p.map (starRingEnd ℂ)).eval (q₂.eval (t : ℂ)) from
        eval_comp ..,h3,Polynomial.eval_map,h4]
    dsimp [P_poly];rw [Polynomial.eval_sub,eval_mul,Polynomial.eval_one,hA,hB,Complex.mul_conj',Complex.ofReal_pow]
  have h5:P_poly ≠ 0:=by
    intro h0;let S : ℝ:=∑ k ∈ Finset.range n,‖p.coeff k‖;let T : ℝ:=2*S+3;have h6:2 ≤ T:=(by dsimp [T];linarith [Finset.sum_nonneg (s:=Finset.range n) (fun k _=>norm_nonneg (p.coeff k))])
    have h7:T ≤ ‖(y : ℂ)+(T : ℂ)*Complex.I‖:=by
      calc T=|((y : ℂ)+(T : ℂ)*Complex.I).im|:=by
            simp [abs_of_pos (by linarith:0 < T)]
        _ ≤ ‖(y : ℂ)+(T : ℂ)*Complex.I‖:=Complex.abs_im_le_norm _
    have h8:1 ≤ ‖(y : ℂ)+(T : ℂ)*Complex.I‖:=by linarith [h6,h7]
    have h1:=D1 hn hp hdp h8
    have h9:0 < ‖(y : ℂ)+(T : ℂ)*Complex.I‖:=by linarith
    have h10:S / ‖(y : ℂ)+(T : ℂ)*Complex.I‖ ≤ 1 / 2:=(div_le_iff₀ h9).mpr (by dsimp [T] at h7;linarith)
    have h11:1 / 2 ≤ ‖p.eval ((y : ℂ)+(T : ℂ)*Complex.I) / ((y : ℂ)+(T : ℂ)*Complex.I)^n‖:=(by have:=norm_sub_norm_le 1 (p.eval ((y : ℂ)+(T : ℂ)*Complex.I) / ((y : ℂ)+(T : ℂ)*Complex.I)^n);rw [norm_one,norm_sub_rev] at this;linarith);rw [norm_div,norm_pow,le_div_iff₀ (pow_pos h9 n)] at h11;have hzn:(3 : ℝ) ≤ ‖(y : ℂ)+(T : ℂ)*Complex.I‖^n:=(by dsimp [T] at h7;linarith [Finset.sum_nonneg (s:=Finset.range n) (fun k _=>norm_nonneg (p.coeff k))]:(3 : ℝ) ≤ ‖(y : ℂ)+(T : ℂ)*Complex.I‖).trans (le_self_pow₀ h8 (by omega))
    have h13:1 < ‖p.eval ((y : ℂ)+(T : ℂ)*Complex.I)‖:=by nlinarith
    have h14:=congrArg (fun f : ℂ[X]=>f.eval (T : ℂ)) h0;rw [Polynomial.eval_zero,h2 T] at h14;have h15:(‖p.eval ((y : ℂ)+(T : ℂ)*Complex.I)‖^2 : ℝ) - 1=0:=(by exact_mod_cast h14)
    nlinarith
  have h16:P_poly.natDegree ≤ 2*n:=by
    have h17:(C Complex.I*X).natDegree ≤ 1:=(Polynomial.natDegree_mul_le).trans (by simp);have hq1:q₁.natDegree ≤ 1:=(Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_C _).le.trans zero_le_one) h17);have hq2:q₂.natDegree ≤ 1:=(Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_C _).le.trans zero_le_one) h17);have h20:A_poly.natDegree ≤ n:=(natDegree_comp_le).trans (by rw [hdp];exact (Nat.mul_le_mul_left n hq1).trans_eq (mul_one n))
    have h21:B_poly.natDegree ≤ n:=(natDegree_comp_le).trans (by
        have hm:(p.map (starRingEnd ℂ)).natDegree ≤ n:=Polynomial.natDegree_map_le.trans_eq hdp
        exact (Nat.mul_le_mul hm hq2).trans_eq (mul_one n))
    have h22:(A_poly*B_poly).natDegree ≤ 2*n:=(Polynomial.natDegree_mul_le).trans (by omega);exact (Polynomial.natDegree_sub_le _ _).trans (by simp [h22])
  let F:=P_poly.roots.toFinset.image (fun t : ℂ=>(y : ℂ)+t*Complex.I);refine ⟨F,?_,?_⟩
  · exact (Finset.card_image_le).trans ((Multiset.toFinset_card_le _).trans ((card_roots' P_poly).trans h16))
  · rintro z ⟨hz_n,hz_re⟩
    have hz_eq:z=(y : ℂ)+(z.im : ℂ)*Complex.I:=(by apply Complex.ext <;> simp [hz_re]);have h23:(z.im : ℂ) ∈ P_poly.roots.toFinset:=(by rw [Multiset.mem_toFinset,Polynomial.mem_roots h5,Polynomial.IsRoot,h2 z.im];rw [← hz_eq,hz_n];simp);exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(z.im : ℂ),h23,hz_eq.symm⟩)
private lemma D33 {p : ℂ[X]} {n : ℕ} (hn:1 ≤ n) (hp:p.Monic) (hdp:p.natDegree=n) (y : ℝ):∃ F:Finset ℂ,F.card ≤ 2*n ∧ {z : ℂ | ‖p.eval z‖=1 ∧ z.im=y} ⊆ (F:Set ℂ):=by
  let q₁ : ℂ[X]:=X+C ((y : ℂ)*Complex.I);let q₂ : ℂ[X]:=X - C ((y : ℂ)*Complex.I);let A_poly : ℂ[X]:=p.comp q₁;let B_poly : ℂ[X]:=(p.map (starRingEnd ℂ)).comp q₂;let P_poly : ℂ[X]:=A_poly*B_poly - 1
  have h2:∀ t : ℝ,P_poly.eval (t : ℂ)=(‖p.eval ((t : ℂ)+(y : ℂ)*Complex.I)‖^2 : ℝ) - 1:=by
    intro t;have hA:A_poly.eval (t : ℂ)=p.eval ((t : ℂ)+(y : ℂ)*Complex.I):=(by simp only [A_poly,q₁,eval_comp,eval_add,eval_C,eval_X])
    have hB:B_poly.eval (t : ℂ)=starRingEnd ℂ (p.eval ((t : ℂ)+(y : ℂ)*Complex.I)):=by
      have h3:q₂.eval (t : ℂ)=starRingEnd ℂ ((t : ℂ)+(y : ℂ)*Complex.I):=(by simp only [q₂,Polynomial.eval_sub,eval_mul,eval_C,eval_X,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I];ring);have h4:Polynomial.eval₂ (starRingEnd ℂ) (starRingEnd ℂ ((t : ℂ)+(y : ℂ)*Complex.I)) p=starRingEnd ℂ (p.eval ((t : ℂ)+(y : ℂ)*Complex.I)):=(Polynomial.hom_eval₂ p (RingHom.id ℂ) (starRingEnd ℂ) ((t : ℂ)+(y : ℂ)*Complex.I)).symm
      rw [show B_poly.eval (t : ℂ)=(p.map (starRingEnd ℂ)).eval (q₂.eval (t : ℂ)) from
        eval_comp ..,h3,Polynomial.eval_map,h4]
    dsimp [P_poly];rw [Polynomial.eval_sub,eval_mul,Polynomial.eval_one,hA,hB,Complex.mul_conj',Complex.ofReal_pow]
  have h5:P_poly ≠ 0:=by
    intro h0;let S : ℝ:=∑ k ∈ Finset.range n,‖p.coeff k‖;let T : ℝ:=2*S+3;have h6:2 ≤ T:=(by dsimp [T];linarith [Finset.sum_nonneg (s:=Finset.range n) (fun k _=>norm_nonneg (p.coeff k))])
    have h7:T ≤ ‖(T : ℂ)+(y : ℂ)*Complex.I‖:=by
      calc T=|((T : ℂ)+(y : ℂ)*Complex.I).re|:=by
            simp [abs_of_pos (by linarith:0 < T)]
        _ ≤ ‖(T : ℂ)+(y : ℂ)*Complex.I‖:=Complex.abs_re_le_norm _
    have h8:1 ≤ ‖(T : ℂ)+(y : ℂ)*Complex.I‖:=by linarith [h6,h7]
    have h1:=D1 hn hp hdp h8
    have h9:0 < ‖(T : ℂ)+(y : ℂ)*Complex.I‖:=by linarith
    have h10:S / ‖(T : ℂ)+(y : ℂ)*Complex.I‖ ≤ 1 / 2:=(div_le_iff₀ h9).mpr (by dsimp [T] at h7;linarith)
    have h11:1 / 2 ≤ ‖p.eval ((T : ℂ)+(y : ℂ)*Complex.I) / ((T : ℂ)+(y : ℂ)*Complex.I)^n‖:=(by have:=norm_sub_norm_le 1 (p.eval ((T : ℂ)+(y : ℂ)*Complex.I) / ((T : ℂ)+(y : ℂ)*Complex.I)^n);rw [norm_one,norm_sub_rev] at this;linarith);rw [norm_div,norm_pow,le_div_iff₀ (pow_pos h9 n)] at h11;have hzn:(3 : ℝ) ≤ ‖(T : ℂ)+(y : ℂ)*Complex.I‖^n:=(by dsimp [T] at h7;linarith [Finset.sum_nonneg (s:=Finset.range n) (fun k _=>norm_nonneg (p.coeff k))]:(3 : ℝ) ≤ ‖(T : ℂ)+(y : ℂ)*Complex.I‖).trans (le_self_pow₀ h8 (by omega))
    have h13:1 < ‖p.eval ((T : ℂ)+(y : ℂ)*Complex.I)‖:=by nlinarith
    have h14:=congrArg (fun f : ℂ[X]=>f.eval (T : ℂ)) h0;rw [Polynomial.eval_zero,h2 T] at h14;have h15:(‖p.eval ((T : ℂ)+(y : ℂ)*Complex.I)‖^2 : ℝ) - 1=0:=(by exact_mod_cast h14)
    nlinarith
  have h16:P_poly.natDegree ≤ 2*n:=by
    have hq1:q₁.natDegree ≤ 1:=(Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_le ((Polynomial.natDegree_C _).le.trans zero_le_one));have hq2:q₂.natDegree ≤ 1:=(Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_le ((Polynomial.natDegree_C _).le.trans zero_le_one));have h19:A_poly.natDegree ≤ n:=(natDegree_comp_le).trans (by rw [hdp];exact (Nat.mul_le_mul_left n hq1).trans_eq (mul_one n))
    have h20:B_poly.natDegree ≤ n:=(natDegree_comp_le).trans (by
        have hm:(p.map (starRingEnd ℂ)).natDegree ≤ n:=Polynomial.natDegree_map_le.trans_eq hdp
        exact (Nat.mul_le_mul hm hq2).trans_eq (mul_one n))
    have h21:(A_poly*B_poly).natDegree ≤ 2*n:=(Polynomial.natDegree_mul_le).trans (by omega);exact (Polynomial.natDegree_sub_le _ _).trans (by simp [h21])
  let F:=P_poly.roots.toFinset.image (fun t : ℂ=>t+(y : ℂ)*Complex.I);refine ⟨F,?_,?_⟩
  · exact (Finset.card_image_le).trans ((Multiset.toFinset_card_le _).trans ((card_roots' P_poly).trans h16))
  · rintro z ⟨hz_n,hz_im⟩
    have hz_eq:z=(z.re : ℂ)+(y : ℂ)*Complex.I:=(by apply Complex.ext <;> simp [hz_im]);have h22:(z.re : ℂ) ∈ P_poly.roots.toFinset:=(by rw [Multiset.mem_toFinset,Polynomial.mem_roots h5,Polynomial.IsRoot,h2 z.re];rw [← hz_eq,hz_n];simp);exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(z.re : ℂ),h22,hz_eq.symm⟩)
private lemma D34 {p : ℂ[X]} {n : ℕ} (hn:1 ≤ n) (hp:p.Monic) (hdp:p.natDegree=n) (z w : ℂ):∃ r ∈ (p - C w).roots.toFinset,‖z - r‖^n ≤ ‖p.eval z - w‖:=by
  have h1:(p - C w).natDegree=n:=by rw [Polynomial.natDegree_sub_C,hdp]
  have hmon:(p - C w).Monic:=(by rw [Polynomial.Monic,leadingCoeff,h1,Polynomial.coeff_sub,Polynomial.coeff_C,if_neg (by omega:n ≠ 0),sub_zero];simpa [leadingCoeff,hdp] using hp.leadingCoeff);have hspl:(p - C w).Splits:=IsAlgClosed.splits _
  have h2:(p - C w).roots.card=n:=by rw [← h1];exact IsAlgClosed.card_roots_eq_natDegree
  have h3:(p - C w).roots ≠ 0:=by intro h0;rw [h0,Multiset.card_zero] at h2;omega
  have h4:p - C w=((p - C w).roots.map fun r=>X - C r).prod:=(by have h:=hspl.eq_prod_roots;rw [hmon.leadingCoeff,Polynomial.C_1,one_mul] at h;exact h)
  have h5:p.eval z - w=((p - C w).roots.map fun r=>z - r).prod:=by
    calc p.eval z - w=(p - C w).eval z:=by simp
      _ = ((p - C w).roots.map fun r=>z - r).prod:=by
        conv_lhs=>rw [h4]
        rw [eval_multiset_prod,Multiset.map_map];simp only [Function.comp_def,Polynomial.eval_sub,eval_X,eval_C]
  have h6:(p - C w).roots.toFinset.Nonempty:=(by obtain ⟨r,hr⟩:=Multiset.exists_mem_of_ne_zero h3;exact ⟨r,Multiset.mem_toFinset.mpr hr⟩);obtain ⟨r₀,h11,h12⟩:=(p - C w).roots.toFinset.exists_min_image (fun r : ℂ=>‖z - r‖) h6;have h7:r₀ ∈ (p - C w).roots:=Multiset.mem_toFinset.mp h11
  have h8:∀ r ∈ (p - C w).roots,‖z - r₀‖ ≤ ‖z - r‖:=fun r hr =>
    h12 r (Multiset.mem_toFinset.mpr hr)
  refine ⟨r₀,Multiset.mem_toFinset.mpr h7,?_⟩
  have h9:∀ m:Multiset ℂ,‖m.prod‖=(m.map norm).prod:=by
    intro m;induction m using Multiset.induction_on with
    | empty=>simp
    | cons a s ih=>simp [ih]
  rw [h5,h9,Multiset.map_map]
  calc ‖z - r₀‖^n
      = ‖z - r₀‖^(p - C w).roots.card:=by rw [h2]
    _ = ((p - C w).roots.map fun _=>‖z - r₀‖).prod:=by simp
    _ ≤ ((p - C w).roots.map (fun r=>‖z - r‖)).prod:=by
        have hpr:∀ s:Multiset ℂ,(∀ r ∈ s,‖z - r₀‖ ≤ ‖z - r‖) → (s.map fun _=>‖z - r₀‖).prod ≤ (s.map fun r=>‖z - r‖).prod:=by
          intro s;induction s using Multiset.induction_on with
          | empty=>intro _;simp
          | cons a s ih =>
            intro h;simp only [Multiset.map_cons,Multiset.prod_cons]
            exact mul_le_mul (h a (Multiset.mem_cons_self a s)) (ih fun r hr=>h r (Multiset.mem_cons_of_mem hr)) (Multiset.prod_nonneg fun x hx=>by
                rcases Multiset.mem_map.mp hx with ⟨_,_,rfl⟩;exact norm_nonneg _)
              (norm_nonneg _)
        exact hpr _ h8
private lemma D35 {a b : ℝ} (hab:a < b) {f f' : ℝ → ℝ} (hd:∀ t ∈ Icc a b,HasDerivAt f (f' t) t) (hc:ContinuousOn f' (Icc a b))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ,0 < K₀ ∧ ∀ K : ℕ,K₀ ≤ K → ∫ t in a..b,|f' t| ≤ (∑ r ∈ Finset.range K,|f (D18 a b K (r+1)) - f (D18 a b K r)|)+ε:=by
  have hba:0 < b - a:=sub_pos.mpr hab;have h0:=isCompact_Icc.uniformContinuousOn_of_continuous hc;obtain ⟨δ,hδ,hδ_unif⟩:=Metric.uniformContinuousOn_iff.mp h0 (ε / (b - a)) (div_pos hε hba);let K₀ : ℕ:=Nat.ceil ((b - a) / δ)+1;refine ⟨K₀,Nat.succ_pos _,fun K hK=>?_⟩;have hK_pos:0 < K:=lt_of_lt_of_le (Nat.succ_pos _) hK
  have h3:(b - a) / (K : ℝ) < δ:=by
    have h4:(b - a) / δ < (K : ℝ):=(by have h1:(b - a) / δ ≤ Nat.ceil ((b - a) / δ):=Nat.le_ceil _;have h2:(K₀ : ℝ) ≤ (K : ℝ):=Nat.cast_le.mpr hK;dsimp [K₀] at h2;push_cast at h2;linarith);rw [div_lt_iff₀ (Nat.cast_pos.mpr hK_pos)];rw [div_lt_iff₀ hδ] at h4;linarith
  have h5:∫ t in a..b,|f' t|=∑ r ∈ Finset.range K,∫ t in (D18 a b K r)..(D18 a b K (r+1)),|f' t|:=by
    have h6:∀ r < K,IntervalIntegrable (fun t=>|f' t|) volume (D18 a b K r) (D18 a b K (r+1)):=fun r hr =>
        (hc.abs.mono (Icc_subset_Icc (D23 hab.le hK_pos (Nat.le_of_lt hr)).1
          (D23 hab.le hK_pos hr).2)).intervalIntegrable_of_Icc
          (D22 hab.le K (Nat.le_succ r))
    have hsplit:=intervalIntegral.sum_integral_adjacent_intervals h6;rw [D19 a b K,D20 a b hK_pos] at hsplit;exact hsplit.symm
  have h7:∀ r ∈ Finset.range K,∫ t in (D18 a b K r)..(D18 a b K (r+1)),|f' t| ≤ |f (D18 a b K (r+1)) - f (D18 a b K r)|+ε / (K : ℝ):=by
    intro r hr;have hr_lt:r < K:=Finset.mem_range.mp hr;let yr:=D18 a b K r;let yr1:=D18 a b K (r+1);have h8:yr ≤ yr1:=D22 hab.le K (Nat.le_succ r);have h9:Icc yr yr1 ⊆ Icc a b:=Icc_subset_Icc (D23 hab.le hK_pos hr_lt.le).1 (D23 hab.le hK_pos hr_lt).2;have h10:∀ t ∈ uIcc yr yr1,HasDerivAt f (f' t) t:=(by intro t ht;rw [uIcc_of_le h8] at ht;exact hd t (h9 ht));have hint_f':IntervalIntegrable f' volume yr yr1:=(hc.mono h9).intervalIntegrable_of_Icc h8;have h13:=intervalIntegral.integral_eq_sub_of_hasDerivAt h10 hint_f'
    by_cases h14:∀ t ∈ Icc yr yr1,0 ≤ f' t
    · have h15:∫ t in yr..yr1,|f' t|=∫ t in yr..yr1,f' t:=by
        refine intervalIntegral.integral_congr_ae ?_
        exact Eventually.of_forall fun t ht=>by
          rw [uIoc_of_le h8] at ht;exact abs_of_nonneg (h14 t (Ioc_subset_Icc_self ht))
      rw [h15,h13];linarith [le_abs_self (f yr1 - f yr),show (0 : ℝ) ≤ ε / (K : ℝ) by positivity]
    · by_cases h16:∀ t ∈ Icc yr yr1,f' t ≤ 0
      · have h15:∫ t in yr..yr1,|f' t|=∫ t in yr..yr1,-f' t:=by
          refine intervalIntegral.integral_congr_ae ?_
          exact Eventually.of_forall fun t ht=>by
            rw [uIoc_of_le h8] at ht;exact abs_of_nonpos (h16 t (Ioc_subset_Icc_self ht))
        rw [h15,intervalIntegral.integral_neg,h13];linarith [neg_le_abs (f yr1 - f yr),show (0 : ℝ) ≤ ε / (K : ℝ) by positivity]
      · push_neg at h14 h16
        obtain ⟨t₁,ht₁,ht₁_lt⟩:=h14;obtain ⟨t₂,ht₂,ht₂_gt⟩:=h16
        obtain ⟨t₀,ht₀,h24⟩:∃ t₀ ∈ Icc yr yr1,f' t₀=0:=by
          rcases le_total t₁ t₂ with h12 | h21
          · have h17:(0 : ℝ) ∈ Icc (f' t₁) (f' t₂):=⟨ht₁_lt.le,ht₂_gt.le⟩
            obtain ⟨t₀,ht₀',h25⟩:=intermediate_value_Icc h12 (hc.mono (Icc_subset_Icc (h9 ht₁).1 (h9 ht₂).2)) h17;exact ⟨t₀,⟨ht₁.1.trans ht₀'.1,ht₀'.2.trans ht₂.2⟩,h25⟩
          · have h17:(0 : ℝ) ∈ Icc (f' t₁) (f' t₂):=⟨ht₁_lt.le,ht₂_gt.le⟩
            obtain ⟨t₀,ht₀',h25⟩:=intermediate_value_Icc' h21 (hc.mono (Icc_subset_Icc (h9 ht₂).1 (h9 ht₁).2)) h17;exact ⟨t₀,⟨ht₂.1.trans ht₀'.1,ht₀'.2.trans ht₁.2⟩,h25⟩
        have h18:∀ t ∈ Icc yr yr1,|f' t| ≤ ε / (b - a):=by
          intro t ht
          have h19:dist t t₀ < δ:=by
            rw [Real.dist_eq]
            have h1:|t - t₀| ≤ yr1 - yr:=abs_le.mpr ⟨by linarith [ht.1,ht₀.2],by linarith [ht.2,ht₀.1]⟩
            have h20:yr1 - yr=(b - a) / (K : ℝ):=D24 a b hK_pos;linarith
          have hlt:=hδ_unif t (h9 ht) t₀ (h9 ht₀) h19;rw [Real.dist_eq,h24,sub_zero] at hlt;exact hlt.le
        have h22:∫ t in yr..yr1,|f' t| ≤ ∫ _ in yr..yr1,(ε / (b - a)):=intervalIntegral.integral_mono_on h8 ((hc.abs.mono h9).intervalIntegrable_of_Icc h8)
            intervalIntegrable_const h18
        rw [intervalIntegral.integral_const,smul_eq_mul,D24 a b hK_pos] at h22;have h23:((b - a) / (K : ℝ))*(ε / (b - a))=ε / (K : ℝ):=(by field_simp [hba.ne',(Nat.cast_pos.mpr hK_pos).ne']);rw [h23] at h22;linarith [abs_nonneg (f yr1 - f yr)]
  rw [h5]
  calc ∑ r ∈ Finset.range K,∫ t in (D18 a b K r)..(D18 a b K (r+1)),|f' t|
      ≤ ∑ r ∈ Finset.range K,(|f (D18 a b K (r+1)) - f (D18 a b K r)|+ε / (K : ℝ)):=Finset.sum_le_sum h7
    _ = (∑ r ∈ Finset.range K,|f (D18 a b K (r+1)) - f (D18 a b K r)|)+(K : ℝ)*(ε / (K : ℝ)):=by
        rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    _ = (∑ r ∈ Finset.range K,|f (D18 a b K (r+1)) - f (D18 a b K r)|)+ε:=by
        rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hK_pos.ne')]
private noncomputable def D36 (p : ℂ[X]):Finset ℂ :=
  by classical exact p.derivative.roots.toFinset.image p.eval
private lemma D37 {p : ℂ[X]} (hp':p.derivative ≠ 0) {w : ℂ}:w ∈ D36 p ↔ ∃ z : ℂ,p.derivative.eval z=0 ∧ p.eval z=w:=by
  classical
  simp [D36,Polynomial.mem_roots hp',Polynomial.IsRoot]
private noncomputable def D38 (p : ℂ[X]):Finset ℝ:=by
  classical
  exact ((D36 p).image fun w : ℂ =>
    if hw:‖w‖=1 then (D28 hw).choose else 0).filter
      fun t : ℝ=>0 < t ∧ t < 2*π
private lemma D39 (p : ℂ[X]):∀ t ∈ D38 p,t ∈ Ioo 0 (2*π):=by
  classical
  intro t ht;exact (Finset.mem_filter.mp ht).2
private lemma D40 {p : ℂ[X]} {t : ℝ} (ht_in:t ∈ Ioo 0 (2*π)) (ht_not:t ∉ D38 p):cexp ((t : ℂ)*Complex.I) ∉ D36 p:=by
  classical
  intro h0;have h1:‖cexp ((t : ℂ)*Complex.I)‖=1:=Complex.norm_exp_ofReal_mul_I t;let t₀:=(D28 h1).choose;have ht₀_spec:=(D28 h1).choose_spec
  have h2:t₀=t:=by
    have h3:circleMap 0 1 t₀=circleMap 0 1 t:=(by simpa [circleMap,t₀] using ht₀_spec.2)
    exact eq_of_circleMap_eq one_ne_zero
      (abs_lt.mpr ⟨by linarith [ht₀_spec.1.1,ht_in.2],by linarith [ht₀_spec.1.2,ht_in.1]⟩) h3
  apply ht_not;refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨cexp ((t : ℂ)*Complex.I),h0,?_⟩,ht_in⟩;simp only [dif_pos h1];exact h2
private lemma D41 {p : ℂ[X]} {n : ℕ} (hn:1 ≤ n) (hp:p.Monic) (hdp:p.natDegree=n)
    {w₀ : ℂ} (hreg:∀ z : ℂ,p.eval z=w₀ → p.derivative.eval z ≠ 0) :
    ∃ (δ ρ : ℝ) (z_rt:Fin n → ℂ) (g:Fin n → ℂ → ℂ),0 < δ ∧ 0 < ρ ∧ (∀ j:Fin n,p.eval (z_rt j)=w₀) ∧ Pairwise (fun i j=>Disjoint (Metric.ball (z_rt i) ρ) (Metric.ball (z_rt j) ρ)) ∧ (∀ z : ℂ,p.eval z ∈ Metric.ball w₀ δ → ∃ j:Fin n,z ∈ Metric.ball (z_rt j) ρ) ∧ (∀ j:Fin n,MapsTo (g j) (Metric.ball w₀ δ) (Metric.ball (z_rt j) ρ)) ∧ (∀ j:Fin n,∀ w ∈ Metric.ball w₀ δ,p.eval (g j w)=w) ∧
      (∀ j:Fin n,∀ z ∈ Metric.ball (z_rt j) ρ,p.eval z ∈ Metric.ball w₀ δ → g j (p.eval z)=z) ∧
      (∀ j:Fin n,ContinuousOn (g j) (Metric.ball w₀ δ)) ∧
      (∀ j:Fin n,∀ w ∈ Metric.ball w₀ δ,HasDerivAt (g j) ((p.derivative.eval (g j w))⁻¹) w):=by
  classical
  let f : ℂ[X]:=p - C w₀
  have h4:f.natDegree=n:=by dsimp [f];rw [Polynomial.natDegree_sub_C,hdp]
  have hf_mon:f.Monic:=(by rw [Polynomial.Monic,leadingCoeff,h4,Polynomial.coeff_sub,Polynomial.coeff_C,if_neg (by omega:n ≠ 0),sub_zero];simpa [leadingCoeff,hdp] using hp.leadingCoeff);have hf_spl:f.Splits:=IsAlgClosed.splits f
  have h5:f.roots.card=n:=by rw [← h4];exact IsAlgClosed.card_roots_eq_natDegree
  have h6:f.roots.Nodup:=by
    rw [Multiset.nodup_iff_count_le_one];intro z
    by_contra! hgt
    have h7:z ∈ f.roots:=Multiset.count_pos.mp (by omega);let s₁:=f.roots.erase z;have h8:f.roots=z ::ₘ s₁:=(Multiset.cons_erase h7).symm
    have h9:z ∈ s₁:=(by have hc1:s₁.count z=f.roots.count z - 1:=Multiset.count_erase_self z f.roots;exact Multiset.count_pos.mp (by omega));let s₂:=s₁.erase z;have hs₂:s₁=z ::ₘ s₂:=(Multiset.cons_erase h9).symm
    have h12:f=(f.roots.map fun r=>X - C r).prod:=(by have h:=hf_spl.eq_prod_roots;rw [hf_mon.leadingCoeff,Polynomial.C_1,one_mul] at h;exact h);rw [h8,hs₂,Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons] at h12;let Q:=(s₂.map (fun r=>X - C r)).prod
    have hfd:f.derivative=(X - C z)*Q+(X - C z)*((X - C z)*Q).derivative:=(by rw [h12];simp [Q,Polynomial.derivative_mul,Polynomial.derivative_sub,derivative_X,derivative_C]);have h14:p.eval z=w₀:=(by have:f.eval z=0:=(Polynomial.mem_roots hf_mon.ne_zero).mp h7;simpa [f,sub_eq_zero] using this)
    have h15:p.derivative.eval z=0:=by
      have h16:f.derivative=p.derivative:=by dsimp [f];simp
      rw [← h16,hfd];simp
    exact hreg z h14 h15
  have h17:f.roots.toFinset.card=n:=(by rw [Multiset.toFinset_card_of_nodup h6,h5])
  let eqv:=(Fintype.equivFinOfCardEq (by simpa using h17:Fintype.card f.roots.toFinset=n)).symm;let z_rt:Fin n → ℂ:=fun j=>(eqv j).1
  have h18:∀ j:Fin n,p.eval (z_rt j)=w₀:=fun j=>by
    have hm:=Multiset.mem_toFinset.mp (eqv j).2;simpa [f,sub_eq_zero] using (Polynomial.mem_roots hf_mon.ne_zero).mp hm
  have h19:Function.Injective z_rt:=fun i j hij =>
    eqv.injective (Subtype.ext hij)
  have h_e:∀ j:Fin n,∃ e:OpenPartialHomeomorph ℂ ℂ,(e : ℂ → ℂ)=p.eval ∧ z_rt j ∈ e.source ∧ w₀ ∈ e.target:=(by intro j;have hpd:p.derivative.eval (z_rt j) ≠ 0:=hreg (z_rt j) (h18 j);have hstrict:=(p.hasStrictDerivAt (z_rt j)).hasStrictFDerivAt_equiv hpd;refine ⟨hstrict.toOpenPartialHomeomorph p.eval,rfl,hstrict.mem_toOpenPartialHomeomorph_source,?_⟩;simpa [h18 j] using hstrict.image_mem_toOpenPartialHomeomorph_target)
  choose e he_coe he_src he_tgt using h_e
  have h22:∃ ρ > 0,(∀ i j:Fin n,i ≠ j → 2*ρ < dist (z_rt i) (z_rt j)) ∧ (∀ j:Fin n,Metric.ball (z_rt j) ρ ⊆ (e j).source) ∧ (∀ j:Fin n,∀ z ∈ Metric.ball (z_rt j) ρ,p.derivative.eval z ≠ 0):=by
    have h23:∀ j:Fin n,∃ ρ_j > 0,Metric.ball (z_rt j) ρ_j ⊆ (e j).source ∧ ∀ z ∈ Metric.ball (z_rt j) ρ_j,p.derivative.eval z ≠ 0:=(by intro j;have h24:IsOpen ((e j).source ∩ {z | p.derivative.eval z ≠ 0}):=(e j).open_source.inter (isOpen_ne.preimage p.derivative.continuous);have h25:z_rt j ∈ (e j).source ∩ {z | p.derivative.eval z ≠ 0}:=⟨he_src j,hreg (z_rt j) (h18 j)⟩;obtain ⟨ρ_j,hρ_j,h53⟩:=Metric.isOpen_iff.mp h24 (z_rt j) h25;exact ⟨ρ_j,hρ_j,fun z hz=>(h53 hz).1,fun z hz=>(h53 hz).2⟩)
    choose ρ_j hρ_j_pos hρ_j_src hρ_j_pd using h23
    let ρ_min_src : ℝ:=(Finset.univ.image ρ_j).min' ⟨ρ_j ⟨0,hn⟩,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩;have hρ_min_pos:0 < ρ_min_src:=(by refine (Finset.lt_min'_iff _ _).mpr ?_;intro x hx;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hx;exact hρ_j_pos j)
    let offDiag:=Finset.univ.filter fun p:Fin n × Fin n=>p.1 ≠ p.2
    by_cases hne_off:offDiag.Nonempty
    · let h26 : ℝ:=(offDiag.image fun p:Fin n × Fin n=>dist (z_rt p.1) (z_rt p.2)).min'
        (hne_off.image _)
      have h27:0 < h26:=(by rw [Finset.lt_min'_iff];intro x hx;obtain ⟨ij,hij,rfl⟩:=Finset.mem_image.mp hx;have hne:ij.1 ≠ ij.2:=(Finset.mem_filter.mp hij).2;exact dist_pos.mpr (fun heq=>hne (h19 heq)))
      let ρ:=min ρ_min_src (h26 / 3);have hρ_pos:0 < ρ:=lt_min hρ_min_pos (by positivity);refine ⟨ρ,hρ_pos,?_,?_,?_⟩
      · intro i j hij
        have h29:(i,j) ∈ offDiag:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩;have hle:h26 ≤ dist (z_rt i) (z_rt j):=Finset.min'_le _ _ (Finset.mem_image_of_mem _ h29);have h1 : ρ ≤ h26 / 3:=min_le_right _ _;linarith
      · intro j
        have h1 : ρ ≤ ρ_j j:=(min_le_left _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)));exact (Metric.ball_subset_ball h1).trans (hρ_j_src j)
      · intro j z hz
        have h1 : ρ ≤ ρ_j j:=(min_le_left _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)));exact hρ_j_pd j z (Metric.ball_subset_ball h1 hz)
    · refine ⟨ρ_min_src,hρ_min_pos,?_,?_,?_⟩
      · intro i j hij
        exfalso;exact hne_off ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩⟩
      · intro j
        have h1 : ρ_min_src ≤ ρ_j j:=Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j));exact (Metric.ball_subset_ball h1).trans (hρ_j_src j)
      · intro j z hz
        have h1 : ρ_min_src ≤ ρ_j j:=Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j));exact hρ_j_pd j z (Metric.ball_subset_ball h1 hz)
  obtain ⟨ρ,hρ_pos,hρ_dist,hρ_src,hρ_pd⟩:=h22;let R₀ : ℝ:=2*(1+‖w₀‖+∑ k ∈ Finset.range n,‖p.coeff k‖)+1
  have h31:∀ z : ℂ,p.eval z ∈ Metric.ball w₀ 1 → z ∈ Metric.closedBall (0 : ℂ) R₀:=by
    intro z hz;rw [Metric.mem_closedBall,dist_zero_right]
    by_contra! hgt
    have h7:1 ≤ ‖z‖:=by
      have:1 ≤ R₀:=by dsimp [R₀];linarith [norm_nonneg w₀,Finset.sum_nonneg (s:=Finset.range n) fun k _=>norm_nonneg (p.coeff k)]
      linarith
    have h32:0 < ‖z‖:=by linarith
    have h33:=D1 hn hp hdp h7;let S:=∑ k ∈ Finset.range n,‖p.coeff k‖
    have h34:S / ‖z‖ < 1 / 2:=by
      rw [div_lt_iff₀ h32]
      have hgt':2*(1+‖w₀‖+S)+1 < ‖z‖:=by dsimp [R₀,S] at hgt;linarith
      have:=norm_nonneg w₀;nlinarith [Finset.sum_nonneg (s:=Finset.range n) fun k _=>norm_nonneg (p.coeff k)]
    have h36:1 / 2 < ‖p.eval z / z^n‖:=(by have:=norm_sub_norm_le 1 (p.eval z / z^n);rw [norm_one,norm_sub_rev] at this;linarith);rw [norm_div,norm_pow,lt_div_iff₀ (pow_pos h32 n)] at h36;have hzn:‖z‖ ≤ ‖z‖^n:=le_self_pow₀ h7 (by omega:n ≠ 0)
    have h38:‖z‖ / 2 < ‖p.eval z‖:=by nlinarith
    have h39:‖p.eval z‖ ≤ ‖w₀‖+1:=by
      have h1:‖p.eval z - w₀‖ < 1:=by simpa [Metric.mem_ball,dist_eq_norm] using hz
      have:=norm_sub_norm_le (p.eval z) w₀;linarith
    have hgt':2*(1+‖w₀‖+S)+1 < ‖z‖:=hgt;have:0 ≤ S:=Finset.sum_nonneg fun _ _=>norm_nonneg _;linarith
  let K:Set ℂ:=Metric.closedBall (0 : ℂ) R₀ \ ⋃ j:Fin n,Metric.ball (z_rt j) ρ;have hK_cpt:IsCompact K:=(isCompact_closedBall 0 R₀).diff (isOpen_iUnion fun j=>Metric.isOpen_ball)
  have h40:∃ δ_K > 0,∀ z : ℂ,p.eval z ∈ Metric.ball w₀ δ_K → ∃ j:Fin n,z ∈ Metric.ball (z_rt j) ρ:=by
    by_cases h41:K.Nonempty
    · obtain ⟨z_m,hz_m_in,h55⟩:=hK_cpt.exists_isMinOn h41 (p.continuous.sub continuous_const).norm.continuousOn
      have h42:p.eval z_m - w₀ ≠ 0:=by
        intro h0;have hm:z_m ∈ f.roots.toFinset:=(by rw [Multiset.mem_toFinset,Polynomial.mem_roots hf_mon.ne_zero,Polynomial.IsRoot];simpa [f] using h0);obtain ⟨j,hj⟩:=eqv.surjective ⟨z_m,hm⟩;have h43:z_rt j=z_m:=congrArg Subtype.val hj;exact hz_m_in.2 (mem_iUnion.mpr ⟨j,h43 ▸ Metric.mem_ball_self hρ_pos⟩)
      let δ_K:=min 1 ‖p.eval z_m - w₀‖;have hδ_K:0 < δ_K:=lt_min one_pos (norm_pos_iff.mpr h42);refine ⟨δ_K,hδ_K,fun z hz=>?_⟩;have h44:p.eval z ∈ Metric.ball w₀ 1:=Metric.ball_subset_ball (min_le_left _ _) hz;have h45:=h31 z h44
      by_contra hnot
      have h46:z ∈ K:=⟨h45,by simpa using hnot⟩
      have h47:=h55 h46;have hlt:‖p.eval z - w₀‖ < ‖p.eval z_m - w₀‖:=lt_of_lt_of_le (by simpa only [Metric.mem_ball,Complex.dist_eq] using hz) (min_le_right _ _);exact hlt.not_ge h47
    · rw [Set.not_nonempty_iff_eq_empty] at h41
      refine ⟨1,one_pos,fun z hz=>?_⟩;have h45:=h31 z hz
      by_contra hnot
      have h46:z ∈ K:=⟨h45,by simpa using hnot⟩
      rw [h41] at h46;exact h46
  obtain ⟨δ_K,hδ_K,h56⟩:=h40
  have h48:∃ δ > 0,δ ≤ δ_K ∧ (∀ j:Fin n,Metric.ball w₀ δ ⊆ (e j).target) ∧ (∀ j:Fin n,MapsTo (e j).symm (Metric.ball w₀ δ) (Metric.ball (z_rt j) ρ)):=by
    have h23:∀ j:Fin n,∃ δ_j > 0,Metric.ball w₀ δ_j ⊆ (e j).target ∧ MapsTo (e j).symm (Metric.ball w₀ δ_j) (Metric.ball (z_rt j) ρ):=by
      intro j;have h49:(e j).symm w₀=z_rt j:=(by simpa [he_coe j,h18 j] using (e j).left_inv (he_src j));have h50:IsOpen ((e j).target ∩ (e j).symm ⁻¹' Metric.ball (z_rt j) ρ):=(e j).continuousOn_symm.isOpen_inter_preimage (e j).open_target Metric.isOpen_ball;have h25:w₀ ∈ (e j).target ∩ (e j).symm ⁻¹' Metric.ball (z_rt j) ρ:=(by refine ⟨he_tgt j,?_⟩;rw [Set.mem_preimage,h49];exact Metric.mem_ball_self hρ_pos);obtain ⟨δ_j,hδ_j,h53⟩:=Metric.isOpen_iff.mp h50 w₀ h25;exact ⟨δ_j,hδ_j,fun w hw=>(h53 hw).1,fun w hw=>(h53 hw).2⟩
    choose δ_j hδ_j_pos hδ_j_tgt hδ_j_map using h23
    let δ_min:=(Finset.univ.image δ_j).min' ⟨δ_j ⟨0,hn⟩,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩;have hδ_min_pos:0 < δ_min:=(by refine (Finset.lt_min'_iff _ _).mpr ?_;intro x hx;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hx;exact hδ_j_pos j)
    let δ:=min δ_K δ_min;refine ⟨δ,lt_min hδ_K hδ_min_pos,min_le_left _ _,?_,?_⟩
    · intro j
      have h1 : δ ≤ δ_j j:=(min_le_right _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)));exact (Metric.ball_subset_ball h1).trans (hδ_j_tgt j)
    · intro j
      have h1 : δ ≤ δ_j j:=(min_le_right _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)));exact (hδ_j_map j).mono_left (Metric.ball_subset_ball h1)
  obtain ⟨δ,hδ_pos,hδ_le_K,hδ_tgt,hδ_map⟩:=h48;refine ⟨δ,ρ,z_rt,fun j=>(e j).symm,hδ_pos,hρ_pos,h18,?_,?_,hδ_map,?_,?_,?_,?_⟩
  · intro i j hij
    apply disjoint_left.mpr;intro z hzi hzj;have h1:dist (z_rt i) (z_rt j) ≤ dist (z_rt i) z+dist z (z_rt j):=dist_triangle _ _ _
    have h2:dist (z_rt i) z < ρ:=by simpa [dist_comm] using hzi
    have h3:dist z (z_rt j) < ρ:=hzj;linarith [hρ_dist i j hij]
  · exact fun z hz=>h56 z (Metric.ball_subset_ball hδ_le_K hz)
  · intro j w hw
    simpa [he_coe j] using (e j).right_inv (hδ_tgt j hw)
  · intro j z hz _
    simpa [he_coe j] using (e j).left_inv (hρ_src j hz)
  · intro j
    exact (e j).continuousOn_symm.mono (hδ_tgt j)
  · intro j w hw
    have h51:=hδ_map j hw
    have h52:∀ᶠ x in 𝓝 ((e j).symm w),(e j).symm (p.eval x)=x:=Eventually.mono (Metric.isOpen_ball.mem_nhds h51) fun x hx=>by
        simpa [he_coe j] using (e j).left_inv (hρ_src j hx)
    have h1:=(p.hasStrictDerivAt ((e j).symm w)).to_local_left_inverse (hρ_pd j _ h51) h52;rw [show p.eval ((e j).symm w)=w by simpa [he_coe j] using (e j).right_inv (hδ_tgt j hw)] at h1
    exact h1.hasDerivAt
private noncomputable def D42 (p : ℂ[X]) (r : ℝ) : ℂ[X]:=C ((r : ℂ)⁻¹^p.natDegree)*p.comp (C (r : ℂ)*X)
private lemma D43 {p : ℂ[X]} {n : ℕ} (hn:1 ≤ n) (hp:p.Monic) (hdp:p.natDegree=n)
    {r : ℝ} (hr:1 ≤ r) :
    let Q_r:=D42 p r
    Q_r.Monic ∧ Q_r.natDegree=n ∧ (∀ w : ℂ,p.eval ((r : ℂ)*w)=(r : ℂ)^n*Q_r.eval w) ∧ (∑ k ∈ Finset.range n,‖Q_r.coeff k‖ ≤ ∑ k ∈ Finset.range n,‖p.coeff k‖):=by
  intro Q_r;have hr_pos:0 < r:=zero_lt_one.trans_le hr;have h1:(r : ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr hr_pos.ne';have h2:∀ w : ℂ,p.eval ((r : ℂ)*w)=(r : ℂ)^n*Q_r.eval w:=(by intro w;dsimp [Q_r,D42];rw [eval_mul,eval_C,eval_comp,eval_mul,eval_C,eval_X,hdp,← mul_assoc,← mul_pow,mul_inv_cancel₀ h1,one_pow,one_mul])
  have hq_comp_deg:(p.comp (C (r : ℂ)*X)).natDegree=n:=by
    have h3:(C (r : ℂ)*X).natDegree=1:=by simp [h1]
    rw [natDegree_comp,hdp,h3,mul_one]
  have h4:∀ k : ℕ,Q_r.coeff k=(r : ℂ)⁻¹^(n - k)*p.coeff k:=by
    intro k;dsimp [Q_r,D42];rw [hdp,Polynomial.coeff_C_mul]
    have h5:(p.comp (C (r : ℂ)*X)).coeff k=(r : ℂ)^k*p.coeff k:=by
      have h6:p.comp (C (r : ℂ)*X)=∑ j ∈ Finset.range (n+1),C (p.coeff j*(r : ℂ)^j)*X^j:=by
        conv_lhs=>rw [Polynomial.as_sum_range_C_mul_X_pow p,hdp]
        simp only [Polynomial.sum_comp,Polynomial.mul_comp,Polynomial.C_comp,Polynomial.pow_comp,Polynomial.X_comp,mul_pow,C_mul,C_pow,mul_assoc]
      rw [h6,Polynomial.finsetSum_coeff];simp only [Polynomial.coeff_C_mul_X_pow]
      by_cases hk:k ∈ Finset.range (n+1)
      · rw [Finset.sum_eq_single k (fun j _ hjk=>if_neg hjk.symm) (fun h=>absurd hk h),if_pos rfl,mul_comm]
      · have h0:∑ j ∈ Finset.range (n+1),(if k=j then p.coeff j*(r : ℂ)^j else 0)=0:=Finset.sum_eq_zero fun j hj=>if_neg (fun heq=>by subst heq;exact hk hj)
        rw [h0]
        have h7:p.natDegree < k:=by rw [hdp];have:=Finset.mem_range.not.mp hk;omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt h7,mul_zero]
    rw [h5]
    by_cases hk:k ≤ n
    · have h8:(r : ℂ)⁻¹^n=(r : ℂ)⁻¹^(n - k)*(r : ℂ)⁻¹^k:=by
        rw [← pow_add,Nat.sub_add_cancel hk]
      calc (r : ℂ)⁻¹^n*((r : ℂ)^k*p.coeff k)
          = ((r : ℂ)⁻¹^(n - k)*(r : ℂ)⁻¹^k)*((r : ℂ)^k*p.coeff k):=by rw [h8]
        _ = (r : ℂ)⁻¹^(n - k)*(((r : ℂ)⁻¹*(r : ℂ))^k*p.coeff k):=by rw [mul_pow];ring
        _ = (r : ℂ)⁻¹^(n - k)*p.coeff k:=by rw [inv_mul_cancel₀ h1,one_pow,one_mul]
    · have h7:p.natDegree < k:=by rw [hdp];omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt h7]
  have hQ_coeff_n:Q_r.coeff n=1:=(by rw [h4 n,Nat.sub_self,pow_zero,one_mul];simpa [leadingCoeff,hdp] using hp.leadingCoeff);have h9:Q_r.natDegree ≤ n:=(by dsimp [Q_r,D42];exact (Polynomial.natDegree_C_mul_le _ _).trans hq_comp_deg.le);have h10:Q_r.natDegree=n:=le_antisymm h9 (Polynomial.le_natDegree_of_ne_zero (hQ_coeff_n.trans_ne one_ne_zero));have h11:Q_r.Monic:=(by rw [Polynomial.Monic,leadingCoeff,h10];exact hQ_coeff_n);refine ⟨h11,h10,h2,?_⟩;refine Finset.sum_le_sum fun k _=>?_;rw [h4 k,norm_mul,norm_pow,norm_inv,Complex.norm_real,Real.norm_of_nonneg hr_pos.le];have h12:r⁻¹^(n - k) ≤ 1:=pow_le_one₀ (inv_nonneg.mpr hr_pos.le) (inv_le_one_of_one_le₀ hr);exact mul_le_of_le_one_left (norm_nonneg _) h12
private lemma D44 {p : ℂ[X]} {n : ℕ} (hn:1 ≤ n) (hp:p.Monic) (hdp:p.natDegree=n) {u v : ℝ} (huv:u ≤ v) (hvu:v - u < 2*π) (hreg:∀ t ∈ Icc u v,cexp ((t : ℂ)*Complex.I) ∉ D36 p):(μH[1]:Measure ℂ) (D30 p (Icc u v)) ≤ ENNReal.ofReal (8*(n : ℝ)^2*(v - u)^(1 / (n : ℝ))):=by
  rcases eq_or_lt_of_le huv with rfl | huv_lt
  · have h3:D30 p (Icc u u)={z : ℂ | p.eval z=cexp ((u : ℂ)*Complex.I)}:=by
      ext z;simp [D30]
    rw [h3,D2 (D29 p (by omega) _)];positivity
  have h4:p.derivative ≠ 0:=by
    intro h0;have hc:=congrArg (fun f : ℂ[X]=>f.coeff (n - 1)) h0;rw [Polynomial.coeff_derivative,show n - 1+1=n by omega,show p.coeff n=1 from by simpa [leadingCoeff,hdp] using hp.leadingCoeff] at hc;simp only [Polynomial.coeff_zero,one_mul] at hc
    have:((n - 1 : ℕ) : ℂ)+1=(n : ℂ):=by exact_mod_cast (by omega:n - 1+1=n)
    rw [this] at hc;exact Nat.cast_ne_zero.mpr (show n ≠ 0 by omega) hc
  have h5:∀ t ∈ Icc u v,∃ (η : ℝ) (δ ρ : ℝ) (z_rt:Fin n → ℂ) (g:Fin n → ℂ → ℂ),0 < η ∧ 0 < δ ∧ 0 < ρ ∧ (∀ τ ∈ Metric.ball t η,cexp ((τ : ℂ)*Complex.I) ∈ Metric.ball (cexp ((t : ℂ)*Complex.I)) δ) ∧ Pairwise (fun i j=>Disjoint (Metric.ball (z_rt i) ρ) (Metric.ball (z_rt j) ρ)) ∧ (∀ z : ℂ,p.eval z ∈ Metric.ball (cexp ((t : ℂ)*Complex.I)) δ → ∃ j:Fin n,z ∈ Metric.ball (z_rt j) ρ) ∧
      (∀ j:Fin n,MapsTo (g j) (Metric.ball (cexp ((t : ℂ)*Complex.I)) δ) (Metric.ball (z_rt j) ρ)) ∧
      (∀ j:Fin n,∀ w ∈ Metric.ball (cexp ((t : ℂ)*Complex.I)) δ,p.eval (g j w)=w) ∧
      (∀ j:Fin n,∀ z ∈ Metric.ball (z_rt j) ρ,p.eval z ∈ Metric.ball (cexp ((t : ℂ)*Complex.I)) δ → g j (p.eval z)=z) ∧
      (∀ j:Fin n,ContinuousOn (g j) (Metric.ball (cexp ((t : ℂ)*Complex.I)) δ)) ∧
      (∀ j:Fin n,∀ w ∈ Metric.ball (cexp ((t : ℂ)*Complex.I)) δ,HasDerivAt (g j) ((p.derivative.eval (g j w))⁻¹) w):=by
    intro t ht;have h6:∀ z : ℂ,p.eval z=cexp ((t : ℂ)*Complex.I) → p.derivative.eval z ≠ 0:=(by intro z hz hpd;exact hreg t ht ((D37 h4).mpr ⟨z,hpd,hz⟩));obtain ⟨δ,ρ,z_rt,g,hδ,hρ,_,h59,h75,h76,h77,h78,hgc,hgd⟩:=D41 hn hp hdp h6;refine ⟨δ / 2,δ,ρ,z_rt,g,half_pos hδ,hδ,hρ,?_,h59,h75,h76,h77,h78,hgc,hgd⟩;intro τ hτ;rw [Metric.mem_ball,dist_eq_norm] at hτ ⊢
    have hlip:‖cexp ((τ : ℂ)*Complex.I) - cexp ((t : ℂ)*Complex.I)‖ ≤ ‖τ - t‖:=by
      have hd:∀ s ∈ Icc (min τ t) (max τ t),HasDerivAt (fun s : ℝ=>cexp ((s : ℂ)*Complex.I)) (Complex.I*cexp ((s : ℂ)*Complex.I)) s:=fun s _=>by
        have h1:HasDerivAt (fun s : ℝ=>(s : ℂ)*Complex.I) (1*Complex.I) s:=Complex.ofRealCLM.hasDerivAt.mul_const Complex.I;exact ((Complex.hasDerivAt_exp _).comp s h1).congr_deriv (by ring)
      have hle:=(convex_Icc (min τ t) (max τ t)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs=>(hd s hs).hasDerivWithinAt)
        (fun s _=>by rw [norm_mul,Complex.norm_I,Complex.norm_exp_ofReal_mul_I,mul_one])
        (⟨min_le_right _ _,le_max_right _ _⟩:t ∈ Icc (min τ t) (max τ t))
        (⟨min_le_left _ _,le_max_left _ _⟩:τ ∈ Icc (min τ t) (max τ t))
      simpa using hle
    exact hlip.trans_lt (by linarith)
  let h7:Set ℝ → ℝ:=fun _=>0
  have h8:Icc u v ⊆ ⋃ t:Icc u v,Metric.ball t.1 (h5 t.1 t.2).choose:=fun t ht =>
    mem_iUnion.mpr ⟨⟨t,ht⟩,Metric.mem_ball_self (h5 t ht).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1⟩
  obtain ⟨η,hη_pos,hη_sub⟩:=lebesgue_number_lemma_of_metric isCompact_Icc
    (fun (_:Icc u v)=>Metric.isOpen_ball) h8
  let M : ℕ:=Nat.ceil ((v - u) / η)+1;have hM_pos:0 < M:=Nat.succ_pos _
  have h9:(v - u) / (M : ℝ) < η:=by
    have h1:(v - u) / η < (M : ℝ):=(by have h2:=Nat.le_ceil ((v - u) / η);dsimp [M];push_cast;linarith)
    have h1':=(div_lt_iff₀ hη_pos).mp h1;exact (div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)).mpr (by linarith)
  have h10:∀ k ∈ Finset.range M,∃ (w₀ : ℂ) (δ ρ : ℝ) (z_rt:Fin n → ℂ) (g:Fin n → ℂ → ℂ),0 < δ ∧ 0 < ρ ∧ (∀ t ∈ Icc (D18 u v M k) (D18 u v M (k+1)),cexp ((t : ℂ)*Complex.I) ∈ Metric.ball w₀ δ) ∧ Pairwise (fun i j=>Disjoint (Metric.ball (z_rt i) ρ) (Metric.ball (z_rt j) ρ)) ∧ (∀ z : ℂ,p.eval z ∈ Metric.ball w₀ δ → ∃ j:Fin n,z ∈ Metric.ball (z_rt j) ρ) ∧ (∀ j:Fin n,MapsTo (g j) (Metric.ball w₀ δ) (Metric.ball (z_rt j) ρ)) ∧
        (∀ j:Fin n,∀ w ∈ Metric.ball w₀ δ,p.eval (g j w)=w) ∧
        (∀ j:Fin n,∀ z ∈ Metric.ball (z_rt j) ρ,p.eval z ∈ Metric.ball w₀ δ → g j (p.eval z)=z) ∧
        (∀ j:Fin n,ContinuousOn (g j) (Metric.ball w₀ δ)) ∧
        (∀ j:Fin n,∀ w ∈ Metric.ball w₀ δ,HasDerivAt (g j) ((p.derivative.eval (g j w))⁻¹) w):=by
    intro k hk;have hk_lt:k < M:=Finset.mem_range.mp hk;have h11:D18 u v M k ∈ Icc u v:=D23 huv_lt.le hM_pos hk_lt.le;obtain ⟨t₀,h80⟩:=hη_sub (D18 u v M k) h11;let spec:=h5 t₀.1 t₀.2;obtain ⟨δ,ρ,z_rt,g,hη0,hδ,hρ,h81,h59,h75,h76,h77,h78,hgc,hgd⟩:=spec.choose_spec;refine ⟨cexp ((t₀.1 : ℂ)*Complex.I),δ,ρ,z_rt,g,hδ,hρ,?_,h59,h75,h76,h77,h78,hgc,hgd⟩;intro t ht;apply h81;apply h80;rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)];have hle:t - D18 u v M k ≤ D18 u v M (k+1) - D18 u v M k:=sub_le_sub_right ht.2 _;rw [D24 u v hM_pos] at hle;exact hle.trans_lt h9
  choose w₀ δ_k ρ_k z_rt_k g_k hδ_k hρ_k hexp_k hdisj_k hcont_k hmaps_k hright_k hleft_k hgc_k hgd_k
    using fun k:Fin M=>h10 k.1 (Finset.mem_range.mpr k.2)
  let γ (k:Fin M) (j:Fin n) (t : ℝ) : ℂ:=g_k k j (cexp ((t : ℂ)*Complex.I));let γ' (k:Fin M) (j:Fin n) (t : ℝ) : ℂ:=(p.derivative.eval (γ k j t))⁻¹*(Complex.I*cexp ((t : ℂ)*Complex.I))
  have hγ_deriv:∀ (k:Fin M) (j:Fin n) (t : ℝ),t ∈ Icc (D18 u v M k.1) (D18 u v M (k.1+1)) → HasDerivAt (γ k j) (γ' k j t) t:=by
    intro k j t ht;have h12:=hexp_k k t ht;have hgd':=hgd_k k j _ h12;have h14:HasDerivAt (fun s : ℝ=>cexp ((s : ℂ)*Complex.I)) (Complex.I*cexp ((t : ℂ)*Complex.I)) t:=(by have h1:HasDerivAt (fun s : ℝ=>(s : ℂ)*Complex.I) (1*Complex.I) t:=Complex.ofRealCLM.hasDerivAt.mul_const Complex.I;exact ((Complex.hasDerivAt_exp _).comp t h1).congr_deriv (by ring));exact hgd'.comp t h14
  have hγ'_cont:∀ (k:Fin M) (j:Fin n),ContinuousOn (γ' k j) (Icc (D18 u v M k.1) (D18 u v M (k.1+1))):=by
    intro k j;have hγc:ContinuousOn (γ k j) (Icc (D18 u v M k.1) (D18 u v M (k.1+1))):=(hgc_k k j).comp (by fun_prop) fun t ht=>hexp_k k t ht
    have h15:∀ t ∈ Icc (D18 u v M k.1) (D18 u v M (k.1+1)),p.derivative.eval (γ k j t) ≠ 0:=by
      intro t ht hpd
      have ht_in:t ∈ Icc u v:=(Icc_subset_Icc (D23 huv_lt.le hM_pos k.2.le).1
          (D23 huv_lt.le hM_pos k.2).2) ht
      exact hreg t ht_in ((D37 h4).mpr
        ⟨γ k j t,hpd,hright_k k j _ (hexp_k k t ht)⟩)
    exact ((p.derivative.continuous.continuousOn.comp hγc (mapsTo_univ _ _)).inv₀ h15).mul
      (by fun_prop)
  have hγ_inj:∀ (k:Fin M) (j:Fin n),InjOn (γ k j) (Icc (D18 u v M k.1) (D18 u v M (k.1+1))):=by
    intro k j t₁ ht₁ t₂ ht₂ heq;have h1:=hright_k k j _ (hexp_k k t₁ ht₁);have h2:=hright_k k j _ (hexp_k k t₂ ht₂);have h16:cexp ((t₁ : ℂ)*Complex.I)=cexp ((t₂ : ℂ)*Complex.I):=(by rw [← h1,← h2];exact congrArg p.eval heq)
    have ht1_in:t₁ ∈ Icc u v:=(Icc_subset_Icc (D23 huv_lt.le hM_pos k.2.le).1
        (D23 huv_lt.le hM_pos k.2).2) ht₁
    have ht2_in:t₂ ∈ Icc u v:=(Icc_subset_Icc (D23 huv_lt.le hM_pos k.2.le).1
        (D23 huv_lt.le hM_pos k.2).2) ht₂
    exact eq_of_circleMap_eq (c:=0) one_ne_zero (abs_lt.mpr ⟨by linarith [ht1_in.1,ht2_in.2],
      by linarith [ht1_in.2,ht2_in.1]⟩) (by simpa [circleMap] using h16)
  have h17:D30 p (Icc u v) ⊆
      ⋃ k:Fin M,⋃ j:Fin n,γ k j '' Icc (D18 u v M k.1) (D18 u v M (k.1+1)):=by
    intro z hz;obtain ⟨t,ht,hpz⟩:=hz
    have h18:∃ k:Fin M,t ∈ Icc (D18 u v M k.1) (D18 u v M (k.1+1)):=by
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · exact ⟨⟨0,hM_pos⟩,⟨(D19 u v M).le,by simpa [D19] using D22 huv_lt.le M (Nat.zero_le 1)⟩⟩
      · have h19:t ∈ Ioc u v:=⟨hgt,ht.2⟩
        rw [D25 huv_lt.le hM_pos] at h19;simp only [mem_iUnion,Finset.mem_range,exists_prop] at h19;obtain ⟨k,hk,htk⟩:=h19;exact ⟨⟨k,hk⟩,Ioc_subset_Icc_self htk⟩
    obtain ⟨k,htk⟩:=h18;have h20:p.eval z ∈ Metric.ball (w₀ k) (δ_k k):=hpz.symm ▸ hexp_k k t htk;obtain ⟨j,hj⟩:=hcont_k k z h20;refine mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨j,t,htk,?_⟩⟩;dsimp [γ];rw [← hpz];exact hleft_k k j z hj h20
  have hmeas_union:(μH[1]:Measure ℂ) (D30 p (Icc u v)) ≤ ENNReal.ofReal (∑ k:Fin M,∑ j:Fin n,∫ t in (D18 u v M k.1)..(D18 u v M (k.1+1)),‖γ' k j t‖):=by
    refine (measure_mono h17).trans ?_;refine (measure_iUnion_le _).trans ?_;have hsum_k:(∑' k:Fin M,(μH[1]:Measure ℂ) (⋃ j:Fin n,γ k j '' Icc (D18 u v M k.1) (D18 u v M (k.1+1)))) ≤ ∑ k:Fin M,∑ j:Fin n,ENNReal.ofReal (∫ t in (D18 u v M k.1)..(D18 u v M (k.1+1)),‖γ' k j t‖):=(by rw [tsum_fintype];refine Finset.sum_le_sum fun k _=>?_;refine (measure_iUnion_le _).trans ?_;rw [tsum_fintype];refine Finset.sum_le_sum fun j _=>?_;have h21:D18 u v M k.1 ≤ D18 u v M (k.1+1):=D22 huv_lt.le M (Nat.le_succ _);rw [D4 h21 (hγ_inj k j) (hγ_deriv k j) (hγ'_cont k j)]);refine hsum_k.trans_eq ?_
    simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ =>
      intervalIntegral.integral_nonneg (D22 huv_lt.le M (Nat.le_succ _)) fun _ _=>norm_nonneg _)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _=>Finset.sum_nonneg fun j _ =>
      intervalIntegral.integral_nonneg (D22 huv_lt.le M (Nat.le_succ _)) fun _ _=>norm_nonneg _)]
  let h22 : ℝ:=∑ k:Fin M,∑ j:Fin n,∫ t in (D18 u v M k.1)..(D18 u v M (k.1+1)),‖γ' k j t‖
  have h23:h22 ≤ 8*(n : ℝ)^2*(v - u)^(1 / (n : ℝ)):=by
    refine le_of_forall_pos_le_add fun ε hε=>?_;let ε₁:=ε / (2*(M : ℝ)*(n : ℝ))
    have hε₁_pos:0 < ε₁:=by positivity
    have h24:∀ k:Fin M,∀ j:Fin n,∃ K₀ : ℕ,0 < K₀ ∧ ∀ K ≥ K₀,∫ t in (D18 u v M k.1)..(D18 u v M (k.1+1)),|(γ' k j t).re| ≤ (∑ r ∈ Finset.range K,|(γ k j (D18 (D18 u v M k.1) (D18 u v M (k.1+1)) K (r+1))).re - (γ k j (D18 (D18 u v M k.1) (D18 u v M (k.1+1)) K r)).re|)+ε₁:=(by intro k j;exact D35 (D21 huv_lt hM_pos) (fun t ht=>Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hγ_deriv k j t ht)) (Complex.continuous_re.comp_continuousOn (hγ'_cont k j)) hε₁_pos);have h25:∀ k:Fin M,∀ j:Fin n,∃ K₀ : ℕ,0 < K₀ ∧ ∀ K ≥ K₀,∫ t in (D18 u v M k.1)..(D18 u v M (k.1+1)),|(γ' k j t).im| ≤ (∑ r ∈ Finset.range K,|(γ k j (D18 (D18 u v M k.1) (D18 u v M (k.1+1)) K (r+1))).im - (γ k j (D18 (D18 u v M k.1) (D18 u v M (k.1+1)) K r)).im|)+ε₁:=(by intro k j;exact D35 (D21 huv_lt hM_pos) (fun t ht=>Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hγ_deriv k j t ht)) (Complex.continuous_im.comp_continuousOn (hγ'_cont k j)) hε₁_pos)
    choose K₀_re _ hK₀_re using h24
    choose K₀_im _ hK₀_im using h25
    let K : ℕ:=max 1 (max (Finset.univ.sup fun p:Fin M × Fin n=>K₀_re p.1 p.2) (Finset.univ.sup fun p:Fin M × Fin n=>K₀_im p.1 p.2));have h26:0 < K:=lt_of_lt_of_le one_pos (le_max_left _ _)
    have h27:∀ k j,K₀_re k j ≤ K:=fun k j =>
      (Finset.le_sup (f:=fun p:Fin M × Fin n=>K₀_re p.1 p.2) (Finset.mem_univ (k,j))).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    have h28:∀ k j,K₀_im k j ≤ K:=fun k j =>
      (Finset.le_sup (f:=fun p:Fin M × Fin n=>K₀_im p.1 p.2) (Finset.mem_univ (k,j))).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    let h29 (k:Fin M) (r : ℕ) : ℝ:=D18 (D18 u v M k.1) (D18 u v M (k.1+1)) K r;let w_u : ℂ:=cexp ((u : ℂ)*Complex.I);let rad : ℝ:=(v - u)^(1 / (n : ℝ));have h30:0 ≤ rad:=Real.rpow_nonneg (sub_nonneg.mpr huv_lt.le) _
    have h31:∀ (k:Fin M) (j:Fin n) (t : ℝ),t ∈ Icc (D18 u v M k.1) (D18 u v M (k.1+1)) → ∃ r₀ ∈ (p - C w_u).roots.toFinset,‖γ k j t - r₀‖ ≤ rad:=by
      intro k j t ht
      have ht_in:t ∈ Icc u v:=(Icc_subset_Icc (D23 huv_lt.le hM_pos k.2.le).1
          (D23 huv_lt.le hM_pos k.2).2) ht
      have h32:p.eval (γ k j t)=cexp ((t : ℂ)*Complex.I):=hright_k k j _ (hexp_k k t ht);obtain ⟨r₀,hr₀,h84⟩:=D34 hn hp hdp (γ k j t) w_u;refine ⟨r₀,hr₀,?_⟩
      have h33:‖cexp ((t : ℂ)*Complex.I) - w_u‖ ≤ t - u:=by
        have hd:∀ s ∈ Icc u v,HasDerivAt (fun s : ℝ=>cexp ((s : ℂ)*Complex.I)) (Complex.I*cexp ((s : ℂ)*Complex.I)) s:=fun s _=>by
          have h1:HasDerivAt (fun s : ℝ=>(s : ℂ)*Complex.I) (1*Complex.I) s:=Complex.ofRealCLM.hasDerivAt.mul_const Complex.I;exact ((Complex.hasDerivAt_exp _).comp s h1).congr_deriv (by ring)
        have hle:=(convex_Icc u v).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun s hs=>(hd s hs).hasDerivWithinAt)
          (fun s _=>by rw [norm_mul,Complex.norm_I,Complex.norm_exp_ofReal_mul_I,mul_one])
          ⟨le_rfl,huv_lt.le⟩ ht_in
        simpa [w_u,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht_in.1)] using hle
      have h34:‖γ k j t - r₀‖^n ≤ v - u:=by
        calc ‖γ k j t - r₀‖^n ≤ ‖p.eval (γ k j t) - w_u‖:=h84
          _ = ‖cexp ((t : ℂ)*Complex.I) - w_u‖:=by rw [h32]
          _ ≤ t - u:=h33
          _ ≤ v - u:=sub_le_sub_right ht_in.2 u
      have h1:(‖γ k j t - r₀‖^n)^(1 / (n : ℝ)) ≤ rad:=Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) h34 (by positivity);rw [← Real.rpow_natCast,← Real.rpow_mul (norm_nonneg _),mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega:n ≠ 0)),Real.rpow_one] at h1;exact h1
    have h35:∀ (coord : ℂ → ℝ) (hcoord_cont:Continuous coord) (hcoord_lip:∀ z w : ℂ,|coord z - coord w| ≤ ‖z - w‖) (hcoord_fin:∀ y : ℝ,∃ F:Finset ℂ,F.card ≤ 2*n ∧ {z : ℂ | ‖p.eval z‖=1 ∧ coord z=y} ⊆ (F:Set ℂ)),(∑ k:Fin M,∑ j:Fin n,∑ r ∈ Finset.range K,|coord (γ k j (h29 k (r+1))) - coord (γ k j (h29 k r))|) ≤ 4*(n : ℝ)^2*rad:=by
      intro coord hcoord_cont hcoord_lip hcoord_fin;let I_triples:Finset (Fin M × Fin n × Fin K):=Finset.univ;let lo (p3:Fin M × Fin n × Fin K) : ℝ:=min (coord (γ p3.1 p3.2.1 (h29 p3.1 p3.2.2.1))) (coord (γ p3.1 p3.2.1 (h29 p3.1 (p3.2.2.1+1))));let hi (p3:Fin M × Fin n × Fin K) : ℝ:=max (coord (γ p3.1 p3.2.1 (h29 p3.1 p3.2.2.1))) (coord (γ p3.1 p3.2.1 (h29 p3.1 (p3.2.2.1+1))));let ind (p3:Fin M × Fin n × Fin K) : ℝ → ℝ:=(Ioo (lo p3) (hi p3)).indicator (fun _=>(1 : ℝ))
      have h36:∀ p3,Integrable (ind p3):=fun p3 =>
        (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const (by simp [Real.volume_Ioo]))
      have h37:∀ p3:Fin M × Fin n × Fin K,(∫ y : ℝ,ind p3 y)=|coord (γ p3.1 p3.2.1 (h29 p3.1 (p3.2.2.1+1))) - coord (γ p3.1 p3.2.1 (h29 p3.1 p3.2.2.1))|:=(by intro p3;dsimp [ind,lo,hi];rw [integral_indicator measurableSet_Ioo,setIntegral_const,smul_eq_mul,mul_one,Measure.real,Real.volume_Ioo,ENNReal.toReal_ofReal (sub_nonneg.mpr min_le_max),max_sub_min_eq_abs,abs_sub_comm])
      have h38:(∑ k:Fin M,∑ j:Fin n,∑ r ∈ Finset.range K,|coord (γ k j (h29 k (r+1))) - coord (γ k j (h29 k r))|)=∫ y : ℝ,(∑ p3 ∈ I_triples,ind p3 y):=by
        rw [MeasureTheory.integral_finsetSum _ (fun p3 _=>h36 p3)];simp_rw [h37];have h1:(∑ k:Fin M,∑ j:Fin n,∑ r:Fin K,|coord (γ k j (h29 k (r.1+1))) - coord (γ k j (h29 k r.1))|)=∑ p3 ∈ I_triples,|coord (γ p3.1 p3.2.1 (h29 p3.1 (p3.2.2.1+1))) - coord (γ p3.1 p3.2.1 (h29 p3.1 p3.2.2.1))|:=(by dsimp [I_triples];simp only [Fintype.sum_prod_type]);rw [← h1];refine Finset.sum_congr rfl fun k _=>Finset.sum_congr rfl fun j _=>?_
        exact (Fin.sum_univ_eq_sum_range (fun r =>
          |coord (γ k j (h29 k (r+1))) - coord (γ k j (h29 k r))|) K).symm
      let S_supp:Set ℝ:=⋃ r₀ ∈ (p - C w_u).roots.toFinset,Icc (coord r₀ - rad) (coord r₀+rad);have h39:MeasurableSet S_supp:=Finset.measurableSet_biUnion _ fun _ _=>measurableSet_Icc
      have h40:volume S_supp ≤ ENNReal.ofReal (2*(n : ℝ)*rad):=by
        refine (measure_biUnion_finset_le _ _).trans ?_
        have hcard_le:(p - C w_u).roots.toFinset.card ≤ n:=by
          have h41:(p - C w_u).natDegree=n:=by rw [Polynomial.natDegree_sub_C,hdp]
          exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans_eq h41)
        calc ∑ r₀ ∈ (p - C w_u).roots.toFinset,volume (Icc (coord r₀ - rad) (coord r₀+rad))
            = ∑ _r₀ ∈ (p - C w_u).roots.toFinset,ENNReal.ofReal (2*rad):=by refine Finset.sum_congr rfl fun r₀ _=>?_;rw [Real.volume_Icc];congr 1;ring
          _ = ((p - C w_u).roots.toFinset.card : ℝ≥0∞)*ENNReal.ofReal (2*rad):=by simp
          _ ≤ (n : ℝ≥0∞)*ENNReal.ofReal (2*rad):=by gcongr
          _ = ENNReal.ofReal (2*(n : ℝ)*rad):=by
                rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)];congr 1;ring
      have h42:∀ y : ℝ,(∑ p3 ∈ I_triples,ind p3 y) ≤ S_supp.indicator (fun _=>(2*(n : ℝ))) y:=by
        intro y;let active:=I_triples.filter fun p3=>y ∈ Ioo (lo p3) (hi p3);have h43:(∑ p3 ∈ I_triples,ind p3 y)=(active.card : ℝ):=(by simp_rw [ind,Set.indicator_apply];rw [← Finset.sum_filter (p:=fun p3=>y ∈ Ioo (lo p3) (hi p3))];simp [active]);rw [h43]
        by_cases h44:active.Nonempty
        · have h45:∀ p3 ∈ active,∃ t ∈ Ioo (h29 p3.1 p3.2.2.1) (h29 p3.1 (p3.2.2.1+1)),coord (γ p3.1 p3.2.1 t)=y:=by
            intro p3 hp3;have h46:=(Finset.mem_filter.mp hp3).2;have hy_lt:h29 p3.1 p3.2.2.1 < h29 p3.1 (p3.2.2.1+1):=D21 (D21 huv_lt hM_pos) h26
            have h47:Icc (h29 p3.1 p3.2.2.1) (h29 p3.1 (p3.2.2.1+1)) ⊆
                Icc (D18 u v M p3.1.1) (D18 u v M (p3.1.1+1)) :=
              Icc_subset_Icc (D23 (D22 huv_lt.le M (Nat.le_succ _)) h26 p3.2.2.2.le).1
                (D23 (D22 huv_lt.le M (Nat.le_succ _)) h26 p3.2.2.2).2
            have h48:ContinuousOn (fun t=>coord (γ p3.1 p3.2.1 t)) (Icc (h29 p3.1 p3.2.2.1) (h29 p3.1 (p3.2.2.1+1))):=hcoord_cont.comp_continuousOn
                (fun t ht=>(hγ_deriv p3.1 p3.2.1 t (h47 ht)).continuousAt.continuousWithinAt)
            rcases le_total (coord (γ p3.1 p3.2.1 (h29 p3.1 p3.2.2.1))) (coord (γ p3.1 p3.2.1 (h29 p3.1 (p3.2.2.1+1)))) with hle | hge
            · have h49:y ∈ Ioo (coord (γ p3.1 p3.2.1 (h29 p3.1 p3.2.2.1))) (coord (γ p3.1 p3.2.1 (h29 p3.1 (p3.2.2.1+1)))):=by
                simpa [lo,hi,min_eq_left hle,max_eq_right hle] using h46
              exact intermediate_value_Ioo hy_lt.le h48 h49
            · have h49:y ∈ Ioo (coord (γ p3.1 p3.2.1 (h29 p3.1 (p3.2.2.1+1)))) (coord (γ p3.1 p3.2.1 (h29 p3.1 p3.2.2.1))):=by
                simpa [lo,hi,min_eq_right hge,max_eq_left hge] using h46
              exact intermediate_value_Ioo' hy_lt.le h48 h49
          choose t_of ht_in_of ht_eq_of using h45
          obtain ⟨p₀,hp₀⟩:=h44
          have h50:y ∈ S_supp:=by
            have h51:t_of p₀ hp₀ ∈ Icc (D18 u v M p₀.1.1) (D18 u v M (p₀.1.1+1)):=(Icc_subset_Icc (D23 (D22 huv_lt.le M (Nat.le_succ _)) h26 p₀.2.2.2.le).1
                (D23 (D22 huv_lt.le M (Nat.le_succ _)) h26 p₀.2.2.2).2)
                (Ioo_subset_Icc_self (ht_in_of p₀ hp₀))
            obtain ⟨r₀,hr₀,h86⟩:=h31 p₀.1 p₀.2.1 (t_of p₀ hp₀) h51;refine mem_biUnion hr₀ ⟨?_,?_⟩
            · have:=abs_le.mp ((hcoord_lip _ _).trans h86)
              rw [ht_eq_of p₀ hp₀] at this;linarith [this.1]
            · have:=abs_le.mp ((hcoord_lip _ _).trans h86)
              rw [ht_eq_of p₀ hp₀] at this;linarith [this.2]
          rw [Set.indicator_of_mem h50];obtain ⟨F_y,h87,h88⟩:=hcoord_fin y
          have hcard_le:active.card ≤ F_y.card:=by
            let h52:(p3:Fin M × Fin n × Fin K) → p3 ∈ active → ℂ:=fun p3 hp3 =>
              γ p3.1 p3.2.1 (t_of p3 hp3)
            refine Finset.card_le_card_of_injOn (fun p3=>if hp3:p3 ∈ active then h52 p3 hp3 else 0) ?_ ?_
            · intro p3 hp3
              dsimp only;rw [dif_pos (Finset.mem_coe.mp hp3)];apply h88
              have h47:t_of p3 hp3 ∈ Icc (D18 u v M p3.1.1) (D18 u v M (p3.1.1+1)):=(Icc_subset_Icc (D23 (D22 huv_lt.le M (Nat.le_succ _)) h26 p3.2.2.2.le).1
                  (D23 (D22 huv_lt.le M (Nat.le_succ _)) h26 p3.2.2.2).2)
                  (Ioo_subset_Icc_self (ht_in_of p3 hp3))
              refine ⟨?_,ht_eq_of p3 hp3⟩;rw [hright_k p3.1 p3.2.1 _ (hexp_k p3.1 _ h47),Complex.norm_exp_ofReal_mul_I]
            · intro p₁ hp₁ p₂ hp₂ heq
              dsimp only at heq;rw [dif_pos (Finset.mem_coe.mp hp₁),dif_pos (Finset.mem_coe.mp hp₂)] at heq
              have hsub1:t_of p₁ hp₁ ∈ Icc (D18 u v M p₁.1.1) (D18 u v M (p₁.1.1+1)):=(Icc_subset_Icc (D23 (D22 huv_lt.le M (Nat.le_succ _)) h26 p₁.2.2.2.le).1
                  (D23 (D22 huv_lt.le M (Nat.le_succ _)) h26 p₁.2.2.2).2)
                  (Ioo_subset_Icc_self (ht_in_of p₁ hp₁))
              have hsub2:t_of p₂ hp₂ ∈ Icc (D18 u v M p₂.1.1) (D18 u v M (p₂.1.1+1)):=(Icc_subset_Icc (D23 (D22 huv_lt.le M (Nat.le_succ _)) h26 p₂.2.2.2.le).1
                  (D23 (D22 huv_lt.le M (Nat.le_succ _)) h26 p₂.2.2.2).2)
                  (Ioo_subset_Icc_self (ht_in_of p₂ hp₂))
              have h16:cexp ((t_of p₁ hp₁ : ℂ)*Complex.I)=cexp ((t_of p₂ hp₂ : ℂ)*Complex.I):=(by rw [← hright_k p₁.1 p₁.2.1 _ (hexp_k p₁.1 _ hsub1),← hright_k p₂.1 p₂.2.1 _ (hexp_k p₂.1 _ hsub2)];exact congrArg p.eval heq)
              have h53:t_of p₁ hp₁ ∈ Ioo u v:=by
                have h54:u < t_of p₁ hp₁:=((D23 huv_lt.le hM_pos p₁.1.2.le).1.trans
                    (D23 (D22 huv_lt.le M (Nat.le_succ _)) h26 p₁.2.2.2.le).1).trans_lt
                    (ht_in_of p₁ hp₁).1
                have h55:t_of p₁ hp₁ < v:=(ht_in_of p₁ hp₁).2.trans_le
                  ((D23 (D22 huv_lt.le M (Nat.le_succ _)) h26 p₁.2.2.2).2.trans
                    (D23 huv_lt.le hM_pos p₁.1.2).2)
                exact ⟨h54,h55⟩
              have h56:t_of p₂ hp₂ ∈ Ioo u v:=by
                have h54:u < t_of p₂ hp₂:=((D23 huv_lt.le hM_pos p₂.1.2.le).1.trans
                    (D23 (D22 huv_lt.le M (Nat.le_succ _)) h26 p₂.2.2.2.le).1).trans_lt
                    (ht_in_of p₂ hp₂).1
                have h55:t_of p₂ hp₂ < v:=(ht_in_of p₂ hp₂).2.trans_le
                  ((D23 (D22 huv_lt.le M (Nat.le_succ _)) h26 p₂.2.2.2).2.trans
                    (D23 huv_lt.le hM_pos p₂.1.2).2)
                exact ⟨h54,h55⟩
              have h57:t_of p₁ hp₁=t_of p₂ hp₂:=D27 hvu.le h53 h56 h16
              have h58:p₁.1=p₂.1:=by
                by_contra hkne
                have h59:=D26 u v M (Fin.val_ne_iff.mpr hkne)
                have h60:t_of p₁ hp₁ ∈ Ioc (D18 u v M p₁.1.1) (D18 u v M (p₁.1.1+1)):=⟨(D23 (D22 huv_lt.le M (Nat.le_succ _)) h26 p₁.2.2.2.le).1.trans_lt
                    (ht_in_of p₁ hp₁).1,hsub1.2⟩
                have h61:t_of p₂ hp₂ ∈ Ioc (D18 u v M p₂.1.1) (D18 u v M (p₂.1.1+1)):=⟨(D23 (D22 huv_lt.le M (Nat.le_succ _)) h26 p₂.2.2.2.le).1.trans_lt
                    (ht_in_of p₂ hp₂).1,hsub2.2⟩
                exact disjoint_left.mp h59 h60 (h57 ▸ h61)
              have h62:p₁.2.2=p₂.2.2:=by
                by_contra hrne
                have h59:=D26 (D18 u v M p₁.1.1) (D18 u v M (p₁.1.1+1)) K
                  (Fin.val_ne_iff.mpr hrne)
                have h60:t_of p₁ hp₁ ∈ Ioc (h29 p₁.1 p₁.2.2.1) (h29 p₁.1 (p₁.2.2.1+1)):=Ioo_subset_Ioc_self (ht_in_of p₁ hp₁);have h61:t_of p₂ hp₂ ∈ Ioc (h29 p₁.1 p₂.2.2.1) (h29 p₁.1 (p₂.2.2.1+1)):=(by rw [h58];exact Ioo_subset_Ioc_self (ht_in_of p₂ hp₂))
                exact disjoint_left.mp h59 h60 (h57 ▸ h61)
              have h63:p₁.2.1=p₂.2.1:=by
                by_contra hjne
                have h59:=hdisj_k p₁.1 hjne;have h64:h52 p₁ hp₁ ∈ Metric.ball (z_rt_k p₁.1 p₁.2.1) (ρ_k p₁.1):=hmaps_k p₁.1 p₁.2.1 (hexp_k p₁.1 _ hsub1);have h65:h52 p₂ hp₂ ∈ Metric.ball (z_rt_k p₁.1 p₂.2.1) (ρ_k p₁.1):=(by rw [h58];exact hmaps_k p₂.1 p₂.2.1 (hexp_k p₂.1 _ hsub2))
                exact disjoint_left.mp h59 h64 (heq ▸ h65)
              exact Prod.ext h58 (Prod.ext h63 h62)
          exact_mod_cast hcard_le.trans h87
        · rw [Finset.not_nonempty_iff_eq_empty] at h44
          rw [h44,Finset.card_empty,Nat.cast_zero]
          exact Set.indicator_nonneg (fun _ _=>by positivity) _
      rw [h38]
      have h66:Integrable (S_supp.indicator (fun _ : ℝ=>(2*(n : ℝ)))):=(integrable_indicator_iff h39).mpr
          (integrableOn_const (lt_of_le_of_lt h40 ENNReal.ofReal_lt_top).ne)
      have hmono:=MeasureTheory.integral_mono
        (integrable_finsetSum _ fun p3 _=>h36 p3) h66 h42
      refine hmono.trans ?_;rw [integral_indicator_const _ h39,smul_eq_mul,mul_comm]
      have h67:volume.real S_supp ≤ 2*(n : ℝ)*rad:=by
        rw [Measure.real]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h40).trans_eq
          (ENNReal.toReal_ofReal (by positivity:0 ≤ 2*(n : ℝ)*rad))
      nlinarith [show (0 : ℝ) ≤ 2*(n : ℝ) by positivity]
    have h68:=h35 Complex.re Complex.continuous_re
      (fun z w=>by rw [← Complex.sub_re];exact Complex.abs_re_le_norm _)
      (D32 hn hp hdp)
    have h69:=h35 Complex.im Complex.continuous_im
      (fun z w=>by rw [← Complex.sub_im];exact Complex.abs_im_le_norm _)
      (D33 hn hp hdp)
    have h70:h22 ≤ (∑ k:Fin M,∑ j:Fin n,∫ t in (D18 u v M k.1)..(D18 u v M (k.1+1)),|(γ' k j t).re|)+(∑ k:Fin M,∑ j:Fin n,∫ t in (D18 u v M k.1)..(D18 u v M (k.1+1)),|(γ' k j t).im|):=(by rw [← Finset.sum_add_distrib];refine Finset.sum_le_sum fun k _=>?_;rw [← Finset.sum_add_distrib];refine Finset.sum_le_sum fun j _=>?_;have h21:D18 u v M k.1 ≤ D18 u v M (k.1+1):=D22 huv_lt.le M (Nat.le_succ _);have h1:IntervalIntegrable (fun t=>|(γ' k j t).re|) volume (D18 u v M k.1) (D18 u v M (k.1+1)):=(Complex.continuous_re.comp_continuousOn (hγ'_cont k j)).abs.intervalIntegrable_of_Icc h21;have h2:IntervalIntegrable (fun t=>|(γ' k j t).im|) volume (D18 u v M k.1) (D18 u v M (k.1+1)):=(Complex.continuous_im.comp_continuousOn (hγ'_cont k j)).abs.intervalIntegrable_of_Icc h21;rw [← intervalIntegral.integral_add h1 h2];refine intervalIntegral.integral_mono_on h21 ((hγ'_cont k j).norm.intervalIntegrable_of_Icc h21) (h1.add h2) fun t _=>Complex.norm_le_abs_re_add_abs_im _)
    have h71:(∑ k:Fin M,∑ j:Fin n,∫ t in (D18 u v M k.1)..(D18 u v M (k.1+1)),|(γ' k j t).re|) ≤ 4*(n : ℝ)^2*rad+ε / 2:=by
      have h1:(∑ k:Fin M,∑ j:Fin n,∫ t in (D18 u v M k.1)..(D18 u v M (k.1+1)),|(γ' k j t).re|) ≤ (∑ k:Fin M,∑ j:Fin n,(∑ r ∈ Finset.range K,|(γ k j (h29 k (r+1))).re - (γ k j (h29 k r)).re|+ε₁)):=(by refine Finset.sum_le_sum fun k _=>Finset.sum_le_sum fun j _=>hK₀_re k j K (h27 k j));have h72:(∑ _k:Fin M,∑ _j:Fin n,ε₁)=ε / 2:=(by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,ε₁];have h73:(M : ℝ)*(n : ℝ) ≠ 0:=mul_ne_zero (Nat.cast_ne_zero.mpr hM_pos.ne') (Nat.cast_ne_zero.mpr (by omega:n ≠ 0));field_simp [h73] <;> ring);rw [Finset.sum_congr rfl (fun k _=>Finset.sum_add_distrib),Finset.sum_add_distrib,h72] at h1;linarith
    have h74:(∑ k:Fin M,∑ j:Fin n,∫ t in (D18 u v M k.1)..(D18 u v M (k.1+1)),|(γ' k j t).im|) ≤ 4*(n : ℝ)^2*rad+ε / 2:=by
      have h1:(∑ k:Fin M,∑ j:Fin n,∫ t in (D18 u v M k.1)..(D18 u v M (k.1+1)),|(γ' k j t).im|) ≤ (∑ k:Fin M,∑ j:Fin n,(∑ r ∈ Finset.range K,|(γ k j (h29 k (r+1))).im - (γ k j (h29 k r)).im|+ε₁)):=(by refine Finset.sum_le_sum fun k _=>Finset.sum_le_sum fun j _=>hK₀_im k j K (h28 k j));have h72:(∑ _k:Fin M,∑ _j:Fin n,ε₁)=ε / 2:=(by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,ε₁];have h73:(M : ℝ)*(n : ℝ) ≠ 0:=mul_ne_zero (Nat.cast_ne_zero.mpr hM_pos.ne') (Nat.cast_ne_zero.mpr (by omega:n ≠ 0));field_simp [h73] <;> ring);rw [Finset.sum_congr rfl (fun k _=>Finset.sum_add_distrib),Finset.sum_add_distrib,h72] at h1;linarith
    linarith
  exact hmeas_union.trans (ENNReal.ofReal_le_ofReal h23)
private lemma D45 {p : ℂ[X]} {n : ℕ} (hn:1 ≤ n) (hp:p.Monic) (hdp:p.natDegree=n) {a b : ℝ} (hab:a ≤ b) (hba:b - a < 2*π) (hreg:∀ t ∈ Ioo a b,cexp ((t : ℂ)*Complex.I) ∉ D36 p):(μH[1]:Measure ℂ) (D30 p (Ioo a b)) ≤ ENNReal.ofReal (8*(n : ℝ)^2*(b - a)^(1 / (n : ℝ))):=by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp [D30]
  let u_m (m : ℕ) : ℝ:=a+(b - a) / ((m+3 : ℕ) : ℝ);let v_m (m : ℕ) : ℝ:=b - (b - a) / ((m+3 : ℕ) : ℝ)
  have h0:∀ m : ℕ,Icc (u_m m) (v_m m) ⊆ Ioo a b:=fun m t ht=>by
    have h2:0 < (b - a) / ((m+3 : ℕ) : ℝ):=div_pos (sub_pos.mpr hab_lt) (by positivity);exact ⟨by dsimp [u_m] at ht;linarith [ht.1],by dsimp [v_m] at ht;linarith [ht.2]⟩
  have hIoo_eq:Ioo a b=⋃ m : ℕ,Icc (u_m m) (v_m m):=by
    ext t;simp only [mem_Ioo,mem_iUnion,mem_Icc];constructor
    · rintro ⟨hat,htb⟩
      let d:=min (t - a) (b - t);have h3:0 < d:=lt_min (sub_pos.mpr hat) (sub_pos.mpr htb);obtain ⟨m,hm⟩:=exists_nat_gt ((b - a) / d);refine ⟨m,?_,?_⟩
      · have h4:(b - a) / d < ((m+3 : ℕ) : ℝ):=hm.trans (by push_cast;linarith)
        have h5:(b - a) / ((m+3 : ℕ) : ℝ) < d:=(div_lt_comm₀ h3 (by positivity:(0 : ℝ) < ((m+3 : ℕ) : ℝ))).mp h4;dsimp [u_m];linarith [min_le_left (t - a) (b - t)]
      · have h4:(b - a) / d < ((m+3 : ℕ) : ℝ):=hm.trans (by push_cast;linarith)
        have h5:(b - a) / ((m+3 : ℕ) : ℝ) < d:=(div_lt_comm₀ h3 (by positivity:(0 : ℝ) < ((m+3 : ℕ) : ℝ))).mp h4;dsimp [v_m];linarith [min_le_right (t - a) (b - t)]
    · rintro ⟨m,hm⟩
      exact h0 m hm
  have h6:D30 p (Ioo a b)=⋃ m : ℕ,D30 p (Icc (u_m m) (v_m m)):=by
    ext z;simp only [D30,mem_setOf_eq,mem_iUnion];constructor
    · rintro ⟨t,ht,hpz⟩
      rw [hIoo_eq,mem_iUnion] at ht;obtain ⟨m,hm⟩:=ht;exact ⟨m,t,hm,hpz⟩
    · rintro ⟨m,t,hm,hpz⟩
      exact ⟨t,hIoo_eq.symm ▸ mem_iUnion.mpr ⟨m,hm⟩,hpz⟩
  have hmono:Monotone fun m : ℕ=>D30 p (Icc (u_m m) (v_m m)):=by
    intro m₁ m₂ hm z ⟨t,ht,hpz⟩;refine ⟨t,⟨?_,?_⟩,hpz⟩
    · have h1:(b - a) / ((m₂+3 : ℕ) : ℝ) ≤ (b - a) / ((m₁+3 : ℕ) : ℝ):=by
        apply div_le_div_of_nonneg_left (sub_nonneg.mpr hab_lt.le) (by positivity)
        exact_mod_cast Nat.add_le_add_right hm 3
      dsimp [u_m] at ht ⊢;linarith [ht.1]
    · have h1:(b - a) / ((m₂+3 : ℕ) : ℝ) ≤ (b - a) / ((m₁+3 : ℕ) : ℝ):=by
        apply div_le_div_of_nonneg_left (sub_nonneg.mpr hab_lt.le) (by positivity)
        exact_mod_cast Nat.add_le_add_right hm 3
      dsimp [v_m] at ht ⊢;linarith [ht.2]
  rw [h6,hmono.measure_iUnion];refine iSup_le fun m=>?_
  have h7:u_m m ≤ v_m m:=by
    dsimp [u_m,v_m]
    have h4:(2 : ℝ) ≤ ((m+3 : ℕ) : ℝ):=by exact_mod_cast (by omega:2 ≤ m+3)
    have h8:(b - a) / ((m+3 : ℕ) : ℝ) ≤ (b - a) / 2:=div_le_div_of_nonneg_left (sub_nonneg.mpr hab_lt.le) (by norm_num) h4;linarith
  have hle:=D44 hn hp hdp h7
    (by
      have h2:0 < (b - a) / ((m+3 : ℕ) : ℝ):=div_pos (sub_pos.mpr hab_lt) (by positivity)
      dsimp [u_m,v_m];linarith)
    (fun t ht=>hreg t (h0 m ht))
  refine hle.trans (ENNReal.ofReal_le_ofReal ?_);have h9:v_m m - u_m m ≤ b - a:=(by have h2:0 < (b - a) / ((m+3 : ℕ) : ℝ):=div_pos (sub_pos.mpr hab_lt) (by positivity);dsimp [u_m,v_m];linarith);gcongr
private lemma D46 {Q : ℂ[X]} {n : ℕ} (hn:0 < n) (hQ:Q.Monic) (hdQ:Q.natDegree=n) (hcQ:Q.coeff (n - 1)=0) (hcrit:∀ z : ℂ,Q.derivative.eval z=0 → ‖Q.eval z‖ ≤ 1)
    {φ G g : ℂ → ℂ}
    (hφ : AnalyticOnNhd ℂ φ {w | 1 < ‖w‖})
    (hb:BijOn φ {w | 1 < ‖w‖} {z | 1 < ‖Q.eval z‖})
    (he:∀ w,1 < ‖w‖ → Q.eval (φ w)=w^n)
    (hG:AnalyticAt ℂ G 0) (hG0:G 0=1)
    (hinfty:∀ᶠ w in Bornology.cobounded ℂ,φ w=w*G w⁻¹)
    (hg_an:AnalyticOnNhd ℂ g {w | 1 < ‖w‖})
    (hg_sq:∀ w,1 < ‖w‖ → g w^2=deriv φ w)
    (hg_lim:Tendsto g (Bornology.cobounded ℂ) (𝓝 1))
    {r : ℝ} (hr:1 < r) (A : ℂ[X]) (d : ℕ) (hAd:A.natDegree ≤ d) :
    2*π*‖A.coeff d‖^2 ≤ ∫ z in {z : ℂ | ‖Q.eval z‖=r^n},‖A.eval z‖^2 ∂(μH[1]:Measure ℂ):=by
  have hrp:0 < r:=zero_lt_one.trans hr;let r₀ : ℝ:=(1+r) / 2
  have hr₀_gt1:1 < r₀:=by dsimp [r₀];linarith
  have h0:r₀ < r:=by dsimp [r₀];linarith
  have hr₀_pos:0 < r₀:=zero_lt_one.trans hr₀_gt1;let h : ℂ → ℂ:=fun w=>w⁻¹^d*A.eval (φ w)*g w;let K : ℂ → ℂ:=fun u=>if u=0 then A.coeff d else h u⁻¹
  have h2:ContinuousAt K 0:=by
    rw [Metric.continuousAt_iff];intro ε hε;let L₀ : ℂ:=A.coeff d
    let h3 : ℂ → ℂ:=fun u =>
      ∑ k ∈ Finset.range (d+1),A.coeff k*u^(d - k)*(G u)^k
    have hP_cont:ContinuousAt h3 0:=by
      dsimp only [h3]
      exact tendsto_finset_sum _ fun k _ =>
        (continuousAt_const.mul (continuousAt_id.pow (d - k))).mul (hG.continuousAt.pow k)
    have h4:h3 0=L₀:=by
      dsimp only [h3,L₀];rw [Finset.sum_range_succ];have h5:∑ k ∈ Finset.range d,A.coeff k*(0 : ℂ)^(d - k)*(G 0)^k=0:=(by refine Finset.sum_eq_zero fun k hk=>?_;have hkd:0 < d - k:=Nat.sub_pos_of_lt (Finset.mem_range.mp hk);simp [zero_pow hkd.ne']);rw [h5,zero_add,Nat.sub_self,pow_zero,mul_one,hG0,one_pow,mul_one]
    let h6 : ℂ → ℂ:=fun u=>h3 u*(if u=0 then 1 else g u⁻¹)
    have h7:ContinuousAt (fun u=>if u=0 then (1 : ℂ) else g u⁻¹) 0:=by
      rw [Metric.continuousAt_iff];intro δ₀ hδ₀
      obtain ⟨R₁,_,hR₁⟩:=hasBasis_cobounded_norm.eventually_iff.mp
        (Metric.tendsto_nhds.mp hg_lim δ₀ hδ₀)
      let R₁' : ℝ:=max R₁ 1;refine ⟨R₁'⁻¹,inv_pos.mpr (by positivity),fun {u} hu=>?_⟩;rw [Complex.dist_eq,sub_zero] at hu
      by_cases h8:u=0
      · subst h8;simp [hδ₀]
      · have h9:0 < ‖u‖:=norm_pos_iff.mpr h8
        have h10:R₁ ≤ ‖u⁻¹‖:=(by rw [norm_inv];have h1:R₁' < ‖u‖⁻¹:=(lt_inv_comm₀ h9 (by positivity)).mp hu;exact (le_max_left R₁ 1).trans h1.le);simpa [h8,Complex.dist_eq] using hR₁ h10
    have h11:ContinuousAt h6 0:=hP_cont.mul h7
    have h12:h6 0=K 0:=by simp [h6,h4,K,L₀]
    obtain ⟨h13,_,h53⟩:=hasBasis_cobounded_norm.eventually_iff.mp hinfty;let Rinf' : ℝ:=max h13 2;obtain ⟨δ₁,hδ₁,h54⟩:=Metric.continuousAt_iff.mp h11 ε hε;refine ⟨min δ₁ Rinf'⁻¹,lt_min hδ₁ (inv_pos.mpr (by positivity)),fun {u} hu=>?_⟩
    by_cases h8:u=0
    · subst h8;simp [K,hε]
    · have hu_δ₁:dist u 0 < δ₁:=hu.trans_le (min_le_left _ _)
      have h14:dist u 0 < Rinf'⁻¹:=hu.trans_le (min_le_right _ _);rw [Complex.dist_eq,sub_zero] at h14;have h9:0 < ‖u‖:=norm_pos_iff.mpr h8;have h10:h13 ≤ ‖u⁻¹‖:=(by rw [norm_inv];have h1:Rinf' < ‖u‖⁻¹:=(lt_inv_comm₀ h9 (by positivity)).mp h14;exact (le_max_left h13 2).trans h1.le)
      have hφ_eq : φ u⁻¹=u⁻¹*G u:=by simpa [inv_inv] using h53 h10
      have h15:K u=h6 u:=by
        simp only [K,if_neg h8,h,inv_inv,h6,if_neg h8,h3];have h16:A.eval (φ u⁻¹)=∑ k ∈ Finset.range (d+1),A.coeff k*(u⁻¹)^k*(G u)^k:=(by rw [eval_eq_sum_range' (Nat.lt_succ_of_le hAd)];refine Finset.sum_congr rfl fun k _=>?_;rw [hφ_eq,mul_pow];ring);rw [h16,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul];refine Finset.sum_congr rfl fun k hk=>?_;congr 1;have hkd:k ≤ d:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk);have h17:u^d*(u⁻¹)^k=u^(d - k):=(by rw [inv_pow];exact (pow_sub₀ u h8 hkd).symm)
        calc u^d*(A.coeff k*(u⁻¹)^k*(G u)^k)
            = A.coeff k*(u^d*(u⁻¹)^k)*(G u)^k:=by ring
          _ = A.coeff k*u^(d - k)*(G u)^k:=by rw [h17]
      rw [h15,← h12];exact h54 hu_δ₁
  have h18:DifferentiableOn ℂ K (Metric.ball (0 : ℂ) r₀⁻¹ \ {0}):=by
    intro u hu;have h19:u ∈ Metric.ball (0 : ℂ) r₀⁻¹:=hu.1
    have h8:u ≠ 0:=by simpa using hu.2
    rw [Metric.mem_ball,dist_zero_right] at h19;have h10:r₀ < ‖u⁻¹‖:=(by rw [norm_inv];exact (lt_inv_comm₀ hr₀_pos (norm_pos_iff.mpr h8)).mpr h19);have h20:1 < ‖u⁻¹‖:=hr₀_gt1.trans h10;have h21:DifferentiableAt ℂ (fun x : ℂ=>x⁻¹) u:=differentiableAt_inv h8;have hd_φ : DifferentiableAt ℂ (fun x : ℂ=>φ x⁻¹) u:=(hφ u⁻¹ h20).differentiableAt.comp u h21;have h22:DifferentiableAt ℂ (fun x : ℂ=>g x⁻¹) u:=(hg_an u⁻¹ h20).differentiableAt.comp u h21;have h23:DifferentiableAt ℂ (fun x : ℂ=>A.eval (φ x⁻¹)) u:=(A.differentiable.differentiableAt).comp u hd_φ
    have hd_h:DifferentiableAt ℂ (fun x : ℂ=>h x⁻¹) u:=by
      have:(fun x : ℂ=>h x⁻¹)=fun x=>x^d*A.eval (φ x⁻¹)*g x⁻¹:=(by ext x;simp [h]);rw [this];exact (((differentiableAt_id.pow d).mul h23).mul h22)
    exact (hd_h.congr_of_eventuallyEq ((eventually_ne_nhds h8).mono fun x hx=>by
      simp [K,hx])).differentiableWithinAt
  have h24:DifferentiableOn ℂ K (Metric.ball (0 : ℂ) r₀⁻¹):=(Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (inv_pos.mpr hr₀_pos)))).mp
      ⟨h18,h2⟩
  let b : ℕ → ℂ:=fun m=>(m.factorial : ℂ)⁻¹*iteratedDeriv m K 0*(r : ℂ)⁻¹^m
  have hb0:b 0=A.coeff d:=by simp [b,K]
  have h26:(r : ℂ)⁻¹ ∈ Metric.ball (0 : ℂ) r₀⁻¹:=(by rw [Metric.mem_ball,dist_zero_right,norm_inv,Complex.norm_real,Real.norm_of_nonneg hrp.le];exact inv_strictAnti₀ hr₀_pos h0)
  have h27:Summable (fun m=>‖b m‖):=by
    let r' : ℝ:=(r₀+r) / 2
    have h28:r₀ < r':=by dsimp [r'];linarith
    have h29:r' < r:=by dsimp [r'];linarith
    have hr'p:0 < r':=hr₀_pos.trans h28;have h30:(r' : ℂ)⁻¹ ∈ Metric.ball (0 : ℂ) r₀⁻¹:=(by rw [Metric.mem_ball,dist_zero_right,norm_inv,Complex.norm_real,Real.norm_of_nonneg hr'p.le];exact inv_strictAnti₀ hr₀_pos h28)
    have hs:=(Complex.hasSum_taylorSeries_on_ball h24 h30).summable
    have h31:Tendsto (fun m : ℕ =>
        (m.factorial : ℂ)⁻¹*iteratedDeriv m K 0*(r' : ℂ)⁻¹^m) atTop (𝓝 0):=by
      simpa only [sub_zero,smul_eq_mul,mul_assoc,mul_left_comm,mul_comm] using
        hs.tendsto_atTop_zero
    obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp h31 1 one_pos
    let M₀ : ℝ:=(Finset.range (N+1)).sup' ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      (fun m=>‖(m.factorial : ℂ)⁻¹*iteratedDeriv m K 0*(r' : ℂ)⁻¹^m‖)
    let M : ℝ:=max M₀ 1
    have hbd:∀ m : ℕ,‖b m‖ ≤ M*(r' / r)^m:=fun m=>by
      have h1:‖(m.factorial : ℂ)⁻¹*iteratedDeriv m K 0*(r' : ℂ)⁻¹^m‖ ≤ M:=by
        by_cases hm:m < N+1
        · exact (Finset.le_sup' (fun m=>‖(m.factorial : ℂ)⁻¹*iteratedDeriv m K 0*(r' : ℂ)⁻¹^m‖) (Finset.mem_range.mpr hm)).trans (le_max_left M₀ 1)
        · have hm':=hN m (by omega)
          rw [dist_zero_right] at hm';exact hm'.le.trans (le_max_right _ _)
      have h33:‖b m‖=‖(m.factorial : ℂ)⁻¹*iteratedDeriv m K 0*(r' : ℂ)⁻¹^m‖*(r' / r)^m:=by
        dsimp only [b];have hnr:‖(r : ℂ)⁻¹^m‖=(r^m)⁻¹:=(by rw [norm_pow,norm_inv,Complex.norm_real,Real.norm_of_nonneg hrp.le,inv_pow]);have hnr':‖(r' : ℂ)⁻¹^m‖=(r'^m)⁻¹:=(by rw [norm_pow,norm_inv,Complex.norm_real,Real.norm_of_nonneg hr'p.le,inv_pow]);rw [norm_mul,norm_mul _ ((r' : ℂ)⁻¹^m),hnr,hnr',div_pow r' r,mul_assoc,mul_div_assoc',inv_mul_cancel₀ (pow_pos hr'p m).ne',one_div]
      rw [h33];exact mul_le_mul_of_nonneg_right h1 (by positivity)
    exact ((summable_geometric_of_lt_one (by positivity) ((div_lt_one hrp).mpr h29)).mul_left M).of_norm_bounded
      (fun k=>by rw [norm_norm];exact hbd k)
  have h37:∀ z : ℂ,‖z‖=1 → HasSum (fun m : ℕ=>b m*z^m) (K ((r : ℂ)⁻¹*z)):=by
    intro z hz;have h38:(r : ℂ)⁻¹*z ∈ Metric.ball (0 : ℂ) r₀⁻¹:=(by rw [Metric.mem_ball,dist_zero_right,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hrp.le,hz,mul_one];exact inv_strictAnti₀ hr₀_pos h0);have hs:=Complex.hasSum_taylorSeries_on_ball h24 h38;refine hs.congr_fun fun m=>?_;dsimp only [b];rw [sub_zero,smul_eq_mul,smul_eq_mul,mul_pow];ring
  have henergy:=D14 h27 h37;have h39:‖b 0‖^2 ≤ Real.circleAverage (fun z=>‖K ((r : ℂ)⁻¹*z)‖^2) 0 1:=(by rw [← henergy.tsum_eq];exact henergy.summable.le_tsum 0 (fun _ _=>sq_nonneg _))
  rw [hb0] at h39
  have h40:Real.circleAverage (fun z=>‖K ((r : ℂ)⁻¹*z)‖^2) 0 1=(2*π)⁻¹*∫ θ in (0 : ℝ)..(2*π),‖h (circleMap 0 r θ)‖^2:=by
    rw [Real.circleAverage,smul_eq_mul];congr 1
    have h5:∫ θ in (0 : ℝ)..(2*π),‖K ((r : ℂ)⁻¹*circleMap 0 1 θ)‖^2=∫ θ in (0 : ℝ)..(2*π),‖K ((r : ℂ)⁻¹*circleMap 0 1 (2*π - θ))‖^2:=by
      have h:=intervalIntegral.integral_comp_sub_left
        (fun θ=>‖K ((r : ℂ)⁻¹*circleMap 0 1 θ)‖^2) (2*π) (a:=(0 : ℝ)) (b:=2*π)
      simp only [sub_self,sub_zero] at h;exact h.symm
    rw [h5];refine intervalIntegral.integral_congr fun θ _=>?_
    have h41:(r : ℂ)⁻¹*circleMap 0 1 (2*π - θ)=(circleMap 0 r θ)⁻¹:=by
      rw [circleMap_zero,circleMap_zero,Complex.ofReal_one,one_mul]
      have hce:cexp (((2*π - θ : ℝ) : ℂ)*Complex.I)=(cexp ((θ : ℂ)*Complex.I))⁻¹:=by
        rw [← Complex.exp_neg];have h43:(((2*π - θ : ℝ) : ℂ)*Complex.I)=-((θ : ℂ)*Complex.I)+((1 : ℕ) : ℂ)*(2*π*Complex.I):=(by push_cast;ring);rw [h43,Complex.exp_add,Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow,mul_one]
      rw [hce,mul_inv]
    have h44:(circleMap 0 r θ)⁻¹ ≠ 0:=(by simp [circleMap_zero,hrp.ne',Complex.exp_ne_zero]);rw [h41];simp [K,h44]
  have h45:2*π*‖A.coeff d‖^2 ≤ ∫ θ in (0 : ℝ)..(2*π),‖h (circleMap 0 r θ)‖^2:=by
    rw [h40] at h39;have:=mul_le_mul_of_nonneg_left h39 Real.two_pi_pos.le
    rwa [← mul_assoc,mul_inv_cancel₀ Real.two_pi_pos.ne',one_mul] at this
  have h46:∀ θ : ℝ,‖h (circleMap 0 r θ)‖^2=(r^(2*d+1))⁻¹*(‖A.eval (φ (circleMap 0 r θ))‖^2*(r*‖deriv φ (circleMap 0 r θ)‖)):=by
    intro θ
    have hW:‖circleMap 0 r θ‖=r:=by simp [circleMap_zero,abs_of_pos hrp]
    have h47:1 < ‖circleMap 0 r θ‖:=hr.trans_eq hW.symm;dsimp only [h];have hg2:‖g (circleMap 0 r θ)‖^2=‖deriv φ (circleMap 0 r θ)‖:=(by rw [← norm_pow,hg_sq _ h47])
    rw [norm_mul,norm_mul,mul_pow,mul_pow,norm_pow,norm_inv,hW,← pow_mul,inv_pow,hg2];rw [show r^(2*d+1)=r^(d*2)*r by rw [pow_succ,mul_comm 2 d],mul_inv];field_simp
  have hlevel:=D13 hn hφ hb he hr
    (A.continuous.norm.pow 2) (fun _=>sq_nonneg _)
  have h49:1 ≤ r^(2*d+1):=one_le_pow₀ hr.le;have hpow_pos:0 < r^(2*d+1):=pow_pos hrp _;have h50:∫ θ in (0 : ℝ)..(2*π),‖h (circleMap 0 r θ)‖^2=(r^(2*d+1))⁻¹*∫ z in {z : ℂ | ‖Q.eval z‖=r^n},‖A.eval z‖^2 ∂(μH[1]:Measure ℂ):=(by simp_rw [h46,intervalIntegral.integral_const_mul];congr 1;exact hlevel.symm)
  rw [h50] at h45
  have h51:r^(2*d+1)*(2*π*‖A.coeff d‖^2) ≤ ∫ z in {z : ℂ | ‖Q.eval z‖=r^n},‖A.eval z‖^2 ∂(μH[1]:Measure ℂ):=by
    calc r^(2*d+1)*(2*π*‖A.coeff d‖^2)
        ≤ r^(2*d+1)*((r^(2*d+1))⁻¹*∫ z in {z : ℂ | ‖Q.eval z‖=r^n},‖A.eval z‖^2 ∂(μH[1]:Measure ℂ)):=mul_le_mul_of_nonneg_left h45 hpow_pos.le
      _ = ∫ z in {z : ℂ | ‖Q.eval z‖=r^n},‖A.eval z‖^2 ∂(μH[1]:Measure ℂ):=by
          rw [← mul_assoc,mul_inv_cancel₀ hpow_pos.ne',one_mul]
  have h1_le:2*π*‖A.coeff d‖^2 ≤ r^(2*d+1)*(2*π*‖A.coeff d‖^2):=le_mul_of_one_le_left (by positivity) h49;exact h1_le.trans h51
private lemma D47 {c : ℕ → ℝ} {a b : ℝ} {N : ℕ} (hc0:c 0=a) (hcN:c N=b) (hmono:StrictMonoOn c (Icc 0 N)) {s : ℕ} (hs:s < N):a ≤ c s ∧ c (s+1) ≤ b:=by
  refine ⟨hc0 ▸ (if h0:s=0 then h0 ▸ le_rfl else
      (hmono ⟨le_rfl,Nat.zero_le _⟩ ⟨Nat.zero_le _,by omega⟩ (Nat.pos_of_ne_zero h0)).le),
    hcN ▸ (if h1:s+1=N then h1 ▸ le_rfl else
      (hmono ⟨Nat.zero_le _,by omega⟩ ⟨Nat.zero_le _,le_rfl⟩ (by omega)).le)⟩
private lemma D48 {a b : ℝ} (hab:a < b) (S:Finset ℝ):∃ (N : ℕ) (c : ℕ → ℝ),0 < N ∧ N ≤ S.card+1 ∧ c 0=a ∧ c N=b ∧ StrictMonoOn c (Icc 0 N) ∧ (∀ s < N,(Ioo (c s) (c (s+1))) ∩ (S:Set ℝ)=∅) ∧ (Ioo a b \ (S:Set ℝ))=⋃ s ∈ Finset.range N,Ioo (c s) (c (s+1)):=by
  classical
  let S₀:Finset ℝ:=S.filter (fun x=>x ∈ Ioo a b)
  have h0:∀ (T:Finset ℝ),(∀ x ∈ T,x ∈ Ioo a b) → ∃ (N : ℕ) (c : ℕ → ℝ),0 < N ∧ N ≤ T.card+1 ∧ c 0=a ∧ c N=b ∧ StrictMonoOn c (Icc 0 N) ∧ (∀ s < N,(Ioo (c s) (c (s+1))) ∩ (T:Set ℝ)=∅) ∧ (Ioo a b \ (T:Set ℝ))=⋃ s ∈ Finset.range N,Ioo (c s) (c (s+1)):=by
    intro T hT
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨1,fun k=>if k=0 then a else b,one_pos,by simp,rfl,rfl,fun i hi j hj hij=>by have:=hi.2;have:=hj.2;simp [show i=0 by omega,show j=1 by omega,hab],fun s _=>by simp,by simp⟩
    | @insert x T hx ih =>
      obtain ⟨N,c,hN,hN_card,hc0,hcN,h13,h14,h15⟩:=ih fun y hy=>hT y (Finset.mem_insert_of_mem hy);have h4:x ∈ Ioo a b \ (T:Set ℝ):=⟨hT x (Finset.mem_insert_self x T),fun h=>hx (Finset.mem_coe.mp h)⟩;rw [h15] at h4
      obtain ⟨s₀,hs₀,hx_s₀⟩:=by simpa only [mem_iUnion,Finset.mem_range,exists_prop] using h4
      let c' : ℕ → ℝ:=fun k=>if k ≤ s₀ then c k else if k=s₀+1 then x else c (k - 1)
      have h5:∀ k < N+1,c' k < c' (k+1):=fun k hk=>by
        by_cases h1:k < s₀
        · dsimp [c'];simp only [if_pos h1.le,if_pos (show k+1 ≤ s₀ from h1)]
          exact h13 ⟨Nat.zero_le _,by omega⟩ ⟨Nat.zero_le _,by omega⟩ (Nat.lt_succ_self k)
        · by_cases h2:k=s₀
          · subst h2;dsimp [c'];simp only [le_refl,↓reduceIte,show ¬ k+1 ≤ k by omega];exact hx_s₀.1
          · by_cases h3:k=s₀+1
            · subst h3;dsimp [c'];simp only [show ¬ s₀+1 ≤ s₀ by omega,↓reduceIte,show ¬ s₀+1+1 ≤ s₀ by omega,show s₀+1+1 ≠ s₀+1 by omega,Nat.add_sub_cancel];exact hx_s₀.2
            · dsimp [c'];simp only [if_neg (show ¬ k ≤ s₀ by omega),if_neg h3,if_neg (show ¬ k+1 ≤ s₀ by omega),if_neg (show k+1 ≠ s₀+1 by omega),show k+1 - 1=(k - 1)+1 by omega]
              exact h13 ⟨Nat.zero_le _,by omega⟩ ⟨Nat.zero_le _,by omega⟩ (by omega)
      have hc'_mono:StrictMonoOn c' (Icc 0 (N+1)):=fun i hi j hj hij=>by
        have h6:∀ d m : ℕ,m+d ≤ N+1 → 0 < d → c' m < c' (m+d):=by
          intro d;induction d with
          | zero=>intro _ _ hd;omega
          | succ d ihd=>
            intro m hmd _;rcases Nat.eq_zero_or_pos d with rfl | hdp
            · simpa using h5 m (by omega)
            · exact (ihd m (by omega) hdp).trans (h5 (m+d) (by omega))
        simpa [Nat.add_sub_cancel' hij.le] using h6 (j - i) i (by have:=hj.2;omega) (Nat.sub_pos_of_lt hij)
      have h7:c' 0=a:=by dsimp [c'];simp [hc0]
      have h8:c' (N+1)=b:=(by dsimp only [c'];split_ifs <;> first | omega | exact hcN)
      have h9:∀ s < N+1,∃ s' < N,Ioo (c' s) (c' (s+1)) ⊆ Ioo (c s') (c (s'+1)):=fun s hs=>by
        by_cases h1:s < s₀
        · exact ⟨s,by omega,fun u hu=>by dsimp [c'] at hu;simpa [show s ≤ s₀ by omega,show s+1 ≤ s₀ by omega] using hu⟩
        · by_cases h2:s=s₀
          · exact ⟨s₀,hs₀,fun u hu=>by
              dsimp [c'] at hu;simp only [h2,le_refl,↓reduceIte,show ¬ s₀+1 ≤ s₀ by omega] at hu;exact ⟨hu.1,hu.2.trans hx_s₀.2⟩⟩
          · by_cases h3:s=s₀+1
            · exact ⟨s₀,hs₀,fun u hu=>by
                dsimp [c'] at hu;simp only [h3,show ¬ s₀+1 ≤ s₀ by omega,↓reduceIte,show ¬ s₀+1+1 ≤ s₀ by omega,show s₀+1+1 ≠ s₀+1 by omega,Nat.add_sub_cancel] at hu;exact ⟨hx_s₀.1.trans hu.1,hu.2⟩⟩
            · exact ⟨s - 1,by omega,fun u hu=>by
                dsimp [c'] at hu
                simp only [if_neg (show ¬ s ≤ s₀ by omega),if_neg h3,if_neg (show ¬ s+1 ≤ s₀ by omega),if_neg (show s+1 ≠ s₀+1 by omega),show s+1 - 1=(s - 1)+1 by omega] at hu;rwa [show s - 1+1=s by omega]⟩
      have h10:∀ s < N+1,x ∉ Ioo (c' s) (c' (s+1)):=fun s hs hmem=>by
        rw [show x=c' (s₀+1) by dsimp [c'];simp [show ¬ s₀+1 ≤ s₀ by omega]] at hmem
        rcases lt_or_ge s (s₀+1) with h1 | h1
        · exact (hc'_mono.le_iff_le ⟨Nat.zero_le _,by omega⟩ ⟨Nat.zero_le _,by omega⟩ |>.mpr (by omega:s+1 ≤ s₀+1)).not_gt hmem.2
        · exact (hc'_mono.le_iff_le ⟨Nat.zero_le _,by omega⟩ ⟨Nat.zero_le _,by omega⟩ |>.mpr h1).not_gt hmem.1
      refine ⟨N+1,c',Nat.succ_pos N,by rw [Finset.card_insert_of_notMem hx];omega,h7,h8,hc'_mono,fun s hs=>?_,?_⟩
      · ext t;simp only [mem_inter_iff,Finset.coe_insert,mem_insert_iff,Finset.mem_coe,mem_empty_iff_false,iff_false,not_and]
        rintro hts (rfl | htT)
        · exact h10 s hs hts
        · obtain ⟨s',hs',h18⟩:=h9 s hs
          have hm:t ∈ Ioo (c s') (c (s'+1)) ∩ (T:Set ℝ):=⟨h18 hts,htT⟩
          rwa [h14 s' hs'] at hm
      · ext t;simp only [mem_diff,Finset.coe_insert,mem_insert_iff,Finset.mem_coe,not_or,mem_iUnion,Finset.mem_range,exists_prop]
        constructor
        · rintro ⟨ht_ab,ht_nex,ht_nT⟩
          have h19:t ∈ Ioo a b \ (T:Set ℝ):=⟨ht_ab,ht_nT⟩;rw [h15] at h19;obtain ⟨s,hs,ht_s⟩:=by simpa only [mem_iUnion,Finset.mem_range,exists_prop] using h19
          by_cases h1:s < s₀
          · refine ⟨s,by omega,?_⟩;dsimp [c'];simpa [show s ≤ s₀ by omega,show s+1 ≤ s₀ by omega] using ht_s
          · by_cases h2:s=s₀
            · subst h2;rcases lt_trichotomy t x with hlt | rfl | hgt
              · refine ⟨s,by omega,?_⟩;dsimp [c'];simp only [le_refl,↓reduceIte,show ¬ s+1 ≤ s by omega];exact ⟨ht_s.1,hlt⟩
              · exact absurd rfl ht_nex
              · refine ⟨s+1,by omega,?_⟩;dsimp [c'];simp only [show ¬ s+1 ≤ s by omega,↓reduceIte,show ¬ s+1+1 ≤ s by omega,show s+1+1 ≠ s+1 by omega,Nat.add_sub_cancel];exact ⟨hgt,ht_s.2⟩
            · refine ⟨s+1,by omega,?_⟩;dsimp [c']
              simp only [if_neg (show ¬ s+1 ≤ s₀ by omega),if_neg (show s+1 ≠ s₀+1 by omega),if_neg (show ¬ s+1+1 ≤ s₀ by omega),if_neg (show s+1+1 ≠ s₀+1 by omega),Nat.add_sub_cancel];exact ht_s
        · rintro ⟨s,hs,ht_s⟩
          have hb:=D47 h7 h8 hc'_mono hs;refine ⟨⟨hb.1.trans_lt ht_s.1,ht_s.2.trans_le hb.2⟩,fun h=>h10 s hs (h ▸ ht_s),fun htT=>?_⟩;obtain ⟨s',hs',h18⟩:=h9 s hs;have hm:t ∈ Ioo (c s') (c (s'+1)) ∩ (T:Set ℝ):=⟨h18 ht_s,htT⟩
          rwa [h14 s' hs'] at hm
  obtain ⟨N,c,hN,hN_card,hc0,hcN,h13,h14,h15⟩:=h0 S₀ fun _ hx=>(Finset.mem_filter.mp hx).2;refine ⟨N,c,hN,hN_card.trans (Nat.succ_le_succ (Finset.card_filter_le _ _)),hc0,hcN,h13,fun s hs=>?_,?_⟩
  · ext t;simp only [mem_inter_iff,Finset.mem_coe,mem_empty_iff_false,iff_false,not_and]
    intro ht_s htS;have hb:=D47 hc0 hcN h13 hs;have hm:t ∈ Ioo (c s) (c (s+1)) ∩ (S₀:Set ℝ):=⟨ht_s,Finset.mem_filter.mpr ⟨htS,hb.1.trans_lt ht_s.1,ht_s.2.trans_le hb.2⟩⟩
    rwa [h14 s hs] at hm
  · ext t;simp only [mem_diff,Finset.mem_coe]
    exact ⟨fun ⟨h1,h2⟩=>h15 ▸ ⟨h1,fun h=>h2 (Finset.mem_filter.mp h).1⟩,fun h=>by rw [← h15] at h;exact ⟨h.1,fun hs=>h.2 (Finset.mem_filter.mpr ⟨hs,h.1⟩)⟩⟩
private lemma D49 {p : ℂ[X]} {n : ℕ} (hn:1 ≤ n) (hp:p.Monic) (hdp:p.natDegree=n) {a b : ℝ} (hab:a ≤ b) (ha0:0 ≤ a) (hb2pi:b ≤ 2*π) (hba:b - a < 2*π):(μH[1]:Measure ℂ) (D30 p (Ioo a b)) ≤ ENNReal.ofReal (8*(n : ℝ)^3*(b - a)^(1 / (n : ℝ))):=by
  classical
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp [D30]
  let S:Finset ℝ:=D38 p
  have h1:S.card ≤ n - 1:=by
    have h2:p.derivative.natDegree ≤ n - 1:=(by rw [← hdp];exact Polynomial.natDegree_derivative_le p);have h3:S.card ≤ (D36 p).card:=(Finset.card_filter_le _ _).trans Finset.card_image_le;have h4:(D36 p).card ≤ p.derivative.roots.toFinset.card:=Finset.card_image_le;have h5:p.derivative.roots.toFinset.card ≤ p.derivative.roots.card:=Multiset.toFinset_card_le _
    have h6:p.derivative ≠ 0:=by
      intro h0;have hc:=congrArg (fun f : ℂ[X]=>f.coeff (n - 1)) h0;rw [Polynomial.coeff_derivative,show n - 1+1=n by omega,show p.coeff n=1 from by simpa [leadingCoeff,hdp] using hp.leadingCoeff] at hc;simp only [Polynomial.coeff_zero,one_mul] at hc
      have:((n - 1 : ℕ) : ℂ)+1=(n : ℂ):=by exact_mod_cast (by omega:n - 1+1=n)
      rw [this] at hc;exact Nat.cast_ne_zero.mpr (show n ≠ 0 by omega) hc
    have h7:p.derivative.roots.card ≤ p.derivative.natDegree:=card_roots' _;omega
  obtain ⟨N,c,h23,h24,hc0,hcN,h27,h28,h29⟩:=D48 hab_lt S
  have h8:N ≤ n:=by omega
  let h9:Set ℂ:=⋃ t ∈ S,{z : ℂ | p.eval z=cexp ((t : ℂ)*Complex.I)}
  have h10:(μH[1]:Measure ℂ) h9=0:=(measure_biUnion_null_iff S.countable_toSet).mpr fun t _ =>
      D2 (D29 p (by rw [hdp];exact hn) _)
  have h11:D30 p (Ioo a b) ⊆
      (⋃ s ∈ Finset.range N,D30 p (Ioo (c s) (c (s+1)))) ∪ h9:=by
    rintro z ⟨t,ht_ab,hzt⟩
    by_cases htS:t ∈ S
    · exact Or.inr (mem_biUnion htS hzt)
    · have h13:t ∈ Ioo a b \ (S:Set ℝ):=⟨ht_ab,htS⟩
      rw [h29] at h13;simp only [mem_iUnion,Finset.mem_range,exists_prop] at h13;obtain ⟨s,hs,hts⟩:=h13;exact Or.inl (mem_biUnion (Finset.mem_range.mpr hs) ⟨t,hts,hzt⟩)
  have h14:∀ s ∈ Finset.range N,(μH[1]:Measure ℂ) (D30 p (Ioo (c s) (c (s+1)))) ≤ ENNReal.ofReal (8*(n : ℝ)^2*(b - a)^(1 / (n : ℝ))):=by
    intro s hs;have h15:s < N:=Finset.mem_range.mp hs
    have hcs_lt:c s < c (s+1):=h27 ⟨Nat.zero_le _,by omega⟩ ⟨Nat.zero_le _,by omega⟩ (Nat.lt_succ_self s)
    have h16:a ≤ c s:=by
      rcases Nat.eq_zero_or_pos s with rfl | hs0
      · rw [hc0]
      · exact hc0 ▸ (h27 ⟨le_rfl,Nat.zero_le _⟩ ⟨Nat.zero_le _,by omega⟩ hs0).le
    have hcs1_le_b:c (s+1) ≤ b:=by
      by_cases hsn:s+1=N
      · rw [hsn,hcN]
      · exact hcN ▸ (h27 ⟨Nat.zero_le _,by omega⟩ ⟨Nat.zero_le _,le_rfl⟩ (by omega)).le
    have h18:Ioo (c s) (c (s+1)) ⊆ Ioo 0 (2*π):=fun t ht =>
      ⟨lt_of_le_of_lt (ha0.trans h16) ht.1,lt_of_lt_of_le ht.2 (hcs1_le_b.trans hb2pi)⟩
    have h19:∀ t ∈ Ioo (c s) (c (s+1)),cexp ((t : ℂ)*Complex.I) ∉ D36 p:=(by intro t ht;refine D40 (h18 ht) fun hmem=>?_;have hm:t ∈ Ioo (c s) (c (s+1)) ∩ (S:Set ℝ):=⟨ht,Finset.mem_coe.mpr hmem⟩;rw [h28 s h15] at hm;exact hm)
    have hle:=D45 hn hp hdp hcs_lt.le (by linarith) h19;refine hle.trans (ENNReal.ofReal_le_ofReal ?_)
    have h20:c (s+1) - c s ≤ b - a:=by linarith
    gcongr
  calc (μH[1]:Measure ℂ) (D30 p (Ioo a b))
      ≤ (μH[1]:Measure ℂ) ((⋃ s ∈ Finset.range N,D30 p (Ioo (c s) (c (s+1)))) ∪ h9):=measure_mono h11
    _ ≤ (μH[1]:Measure ℂ) (⋃ s ∈ Finset.range N,D30 p (Ioo (c s) (c (s+1)))) +
          (μH[1]:Measure ℂ) h9:=measure_union_le _ _
    _ = (μH[1]:Measure ℂ) (⋃ s ∈ Finset.range N,D30 p (Ioo (c s) (c (s+1)))):=by
        rw [h10,add_zero]
    _ ≤ ∑ s ∈ Finset.range N,(μH[1]:Measure ℂ) (D30 p (Ioo (c s) (c (s+1)))) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ Finset.range N,ENNReal.ofReal (8*(n : ℝ)^2*(b - a)^(1 / (n : ℝ))) :=
        Finset.sum_le_sum h14
    _ = ENNReal.ofReal ((N : ℝ)*(8*(n : ℝ)^2*(b - a)^(1 / (n : ℝ)))):=by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← ENNReal.ofReal_natCast N,← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    _ ≤ ENNReal.ofReal (8*(n : ℝ)^3*(b - a)^(1 / (n : ℝ))):=by
        refine ENNReal.ofReal_le_ofReal ?_;have h21:(N : ℝ) ≤ (n : ℝ):=Nat.cast_le.mpr h8;have h22:0 ≤ (b - a)^(1 / (n : ℝ)):=Real.rpow_nonneg (sub_nonneg.mpr hab) _
        calc (N : ℝ)*(8*(n : ℝ)^2*(b - a)^(1 / (n : ℝ)))
            ≤ (n : ℝ)*(8*(n : ℝ)^2*(b - a)^(1 / (n : ℝ))):=by gcongr
          _ = 8*(n : ℝ)^3*(b - a)^(1 / (n : ℝ)):=by ring
private lemma D50 {p : ℂ[X]} {n : ℕ} (hn:1 ≤ n) (hp:p.Monic) (hdp:p.natDegree=n):lemniscateLength p ≠ ⊤:=by
  let h0:Set ℂ:={z : ℂ | p.eval z=1} ∪ {z : ℂ | p.eval z=-1};have h3:(μH[1]:Measure ℂ) h0=0:=(by rw [measure_union_null_iff];exact ⟨D2 (D29 p (by rw [hdp];exact hn) 1),D2 (D29 p (by rw [hdp];exact hn) (-1))⟩)
  have h4:lemniscate p ⊆
      D30 p (Ioo 0 π) ∪ D30 p (Ioo π (2*π)) ∪ h0:=by
    intro z hz;obtain ⟨t,ht,htz⟩:=D28 hz
    rcases lt_trichotomy t π with hlt | rfl | hgt
    · rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · exact Or.inr (Or.inl (by simpa using htz.symm))
      · exact Or.inl (Or.inl ⟨t,⟨ht0,hlt⟩,htz.symm⟩)
    · exact Or.inr (Or.inr (by simpa using htz.symm))
    · exact Or.inl (Or.inr ⟨t,⟨hgt,ht.2⟩,htz.symm⟩)
  have h1:(μH[1]:Measure ℂ) (D30 p (Ioo 0 π)) < ⊤:=(D49 hn hp hdp Real.pi_pos.le le_rfl (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).trans_lt ENNReal.ofReal_lt_top
  have h2:(μH[1]:Measure ℂ) (D30 p (Ioo π (2*π))) < ⊤:=(D49 hn hp hdp (by linarith [Real.pi_pos]) Real.pi_pos.le le_rfl
      (by linarith [Real.pi_pos])).trans_lt ENNReal.ofReal_lt_top
  have hlt:lemniscateLength p < ⊤:=(by refine (measure_mono h4).trans_lt ?_;refine (measure_union_le _ _).trans_lt ?_;rw [h3,add_zero];exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨h1,h2⟩));exact hlt.ne
private lemma D51 (t₁ t₂ : ℝ):‖cexp ((t₁ : ℂ)*Complex.I) - cexp ((t₂ : ℂ)*Complex.I)‖ ≤ |t₁ - t₂|:=by
  have hd:∀ s ∈ Icc (min t₁ t₂) (max t₁ t₂),HasDerivAt (fun s : ℝ=>cexp ((s : ℂ)*Complex.I)) (Complex.I*cexp ((s : ℂ)*Complex.I)) s:=fun s _=>by
    have h1:HasDerivAt (fun τ : ℝ=>(τ : ℂ)*Complex.I) (1*Complex.I) s:=Complex.ofRealCLM.hasDerivAt.mul_const Complex.I;exact ((Complex.hasDerivAt_exp _).comp s h1).congr_deriv (by ring)
  have h0:=(convex_Icc (min t₁ t₂) (max t₁ t₂)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs=>(hd s hs).hasDerivWithinAt)
    (fun s _=>by rw [norm_mul,Complex.norm_I,Complex.norm_exp_ofReal_mul_I,mul_one])
    (⟨min_le_right _ _,le_max_right _ _⟩:t₂ ∈ Icc (min t₁ t₂) (max t₁ t₂))
    (⟨min_le_left _ _,le_max_left _ _⟩:t₁ ∈ Icc (min t₁ t₂) (max t₁ t₂))
  simpa [Real.norm_eq_abs] using h0
private lemma D52 {p : ℂ[X]} {n : ℕ} (hn:1 ≤ n) (hp:p.Monic) (hdp:p.natDegree=n) {M R : ℝ} (hM:∑ m ∈ Finset.range n,‖p.coeff m‖ ≤ M) (hM_nn:0 ≤ M) (hR:2+M < R) (hR_ge1:1 ≤ R) {z : ℂ} (hz:‖p.eval z‖=1):z ∈ Metric.closedBall (0 : ℂ) R:=by
  rw [Metric.mem_closedBall,dist_zero_right]
  by_contra! hgt
  have h0:1 ≤ ‖z‖:=hR_ge1.trans hgt.le
  have h3:=(D1 hn hp hdp h0).trans
    (div_le_div_of_nonneg_right hM (by positivity))
  have h4:2+M < ‖z‖:=hR.trans hgt
  have hz_pos:0 < ‖z‖:=by positivity
  have h5:2 < ‖z‖ - M:=by linarith
  have hdiff':1 - M / ‖z‖ ≤ 1 / ‖z‖^n:=(by have h1:=norm_sub_norm_le 1 (p.eval z / z^n);rw [norm_one,norm_sub_rev,norm_div,norm_pow,hz] at h1;linarith)
  have h6:2 / ‖z‖ < 1 / ‖z‖^n:=by
    have hlt:2 / ‖z‖ < 1 - M / ‖z‖:=by
      have:1 - M / ‖z‖=(‖z‖ - M) / ‖z‖:=by field_simp [hz_pos.ne']
      rw [this];exact div_lt_div_of_pos_right h5 hz_pos
    exact hlt.trans_le hdiff'
  have h7:2*‖z‖^(n - 1) < 1:=by
    have hpow_pos:0 < ‖z‖^n:=pow_pos hz_pos n;have h1:=mul_lt_mul_of_pos_right h6 hpow_pos
    have h8:2 / ‖z‖*‖z‖^n=2*‖z‖^(n - 1):=by
      have h9:n=n - 1+1:=(Nat.sub_add_cancel hn).symm
      conv_lhs=>rw [h9,pow_succ]
      field_simp [hz_pos.ne']
    have h2:=div_mul_cancel₀ (1 : ℝ) hpow_pos.ne';linarith
  have h10:1 ≤ ‖z‖^(n - 1):=one_le_pow₀ (by linarith);linarith
private lemma D53 {r_poly p : ℂ[X]} {z₀ : ℂ} {ρ m_deriv : ℝ} (hm:0 < m_deriv) (hc₀:m_deriv ≤ ‖p.derivative.eval z₀‖) (hbd:∀ z ∈ Metric.ball z₀ ρ,‖r_poly.derivative.eval z - p.derivative.eval z₀‖ < ‖p.derivative.eval z₀‖ / 2)
    {z₁ z₂ : ℂ} (hz₁:z₁ ∈ Metric.ball z₀ ρ) (hz₂:z₂ ∈ Metric.ball z₀ ρ) :
    m_deriv / 2 ≤ ‖r_poly.derivative.eval z₁‖ ∧
    (m_deriv / 2)*‖z₂ - z₁‖ ≤ ‖r_poly.eval z₂ - r_poly.eval z₁‖:=by
  let c₀ : ℂ:=p.derivative.eval z₀
  refine ⟨by
    have h1:=norm_sub_norm_le c₀ (r_poly.derivative.eval z₁);rw [norm_sub_rev] at h1;dsimp [c₀] at h1
    linarith [hbd z₁ hz₁,hc₀],?_⟩
  let seg : ℝ → ℂ:=fun s=>z₁+(s : ℂ)*(z₂ - z₁)
  have h2:∀ s ∈ Icc (0 : ℝ) 1,seg s ∈ Metric.ball z₀ ρ:=fun s hs=>by
    rw [Metric.mem_ball,Complex.dist_eq] at hz₁ hz₂ ⊢
    have h3:seg s - z₀=(1 - (s : ℂ))*(z₁ - z₀)+(s : ℂ)*(z₂ - z₀):=by dsimp [seg];ring
    rw [h3]
    calc ‖(1 - (s : ℂ))*(z₁ - z₀)+(s : ℂ)*(z₂ - z₀)‖
        ≤ (1 - s)*‖z₁ - z₀‖+s*‖z₂ - z₀‖:=by refine (norm_add_le _ _).trans ?_;rw [norm_mul,norm_mul,show (1 : ℂ) - (s : ℂ)=((1 - s : ℝ) : ℂ) by push_cast;ring,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (by linarith [hs.2]),Real.norm_of_nonneg hs.1]
      _ < (1 - s)*ρ+s*ρ:=by
          rcases eq_or_lt_of_le hs.1 with rfl | hs0
          · simp [hz₁]
          · rcases eq_or_lt_of_le hs.2 with rfl | hs1
            · simp [hz₂]
            · exact add_lt_add (mul_lt_mul_of_pos_left hz₁ (by linarith)) (mul_lt_mul_of_pos_left hz₂ hs0)
      _ = ρ:=by ring
  have hcont_seg:Continuous (fun s : ℝ=>(r_poly.derivative.eval (seg s) - c₀)*(z₂ - z₁)):=((r_poly.derivative.continuous.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).sub continuous_const).mul continuous_const
  have hc2:Continuous (fun s : ℝ=>r_poly.derivative.eval (seg s)*(z₂ - z₁)):=(r_poly.derivative.continuous.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).mul continuous_const
  have h4:∫ s in (0 : ℝ)..1,r_poly.derivative.eval (seg s)*(z₂ - z₁)=r_poly.eval z₂ - r_poly.eval z₁:=by
    have hd:∀ s ∈ uIcc (0 : ℝ) 1,HasDerivAt (fun s : ℝ=>r_poly.eval (seg s)) (r_poly.derivative.eval (seg s)*(z₂ - z₁)) s:=fun s _=>by
      have h:=(r_poly.hasDerivAt (seg s)).comp (s : ℂ) (((hasDerivAt_id (s : ℂ)).mul_const (z₂ - z₁)).const_add z₁);rw [one_mul] at h;exact h.comp_ofReal
    simpa [seg] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc2.intervalIntegrable 0 1)
  have h5:‖∫ s in (0 : ℝ)..1,(r_poly.derivative.eval (seg s) - c₀)*(z₂ - z₁)‖ ≤ (‖c₀‖ / 2)*‖z₂ - z₁‖:=by
    have h6:∀ s ∈ uIoc (0 : ℝ) 1,‖(r_poly.derivative.eval (seg s) - c₀)*(z₂ - z₁)‖ ≤ (‖c₀‖ / 2)*‖z₂ - z₁‖:=(by intro s hs;rw [uIoc_of_le zero_le_one] at hs;rw [norm_mul];exact mul_le_mul_of_nonneg_right (hbd _ (h2 s (Ioc_subset_Icc_self hs))).le (norm_nonneg _));simpa using intervalIntegral.norm_integral_le_of_norm_le_const h6
  have h7:r_poly.eval z₂ - r_poly.eval z₁=c₀*(z₂ - z₁)+∫ s in (0 : ℝ)..1,(r_poly.derivative.eval (seg s) - c₀)*(z₂ - z₁):=by
    rw [← h4,← (by simp [intervalIntegral.integral_const]:∫ _ in (0 : ℝ)..1,c₀*(z₂ - z₁)=c₀*(z₂ - z₁)),← intervalIntegral.integral_add intervalIntegrable_const (hcont_seg.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun s _=>by ring
  have h8:‖c₀‖*‖z₂ - z₁‖ ≤ ‖r_poly.eval z₂ - r_poly.eval z₁‖+(‖c₀‖ / 2)*‖z₂ - z₁‖:=by
    have h1:c₀*(z₂ - z₁)=(r_poly.eval z₂ - r_poly.eval z₁) - ∫ s in (0 : ℝ)..1,(r_poly.derivative.eval (seg s) - c₀)*(z₂ - z₁):=by linear_combination -h7
    calc ‖c₀‖*‖z₂ - z₁‖=‖c₀*(z₂ - z₁)‖:=(norm_mul _ _).symm
      _ ≤ ‖r_poly.eval z₂ - r_poly.eval z₁‖+‖∫ s in (0 : ℝ)..1,(r_poly.derivative.eval (seg s) - c₀)*(z₂ - z₁)‖:=by
          rw [h1];exact norm_sub_le _ _
      _ ≤ ‖r_poly.eval z₂ - r_poly.eval z₁‖+(‖c₀‖ / 2)*‖z₂ - z₁‖:=add_le_add_right h5 _
  linarith [mul_le_mul_of_nonneg_right hc₀ (norm_nonneg (z₂ - z₁))]
private lemma D54 {r_poly p : ℂ[X]} {γ : ℝ → ℂ} {z₀ : ℂ} {ρ m_deriv a b t₀ : ℝ} (hm:0 < m_deriv) (hc₀:m_deriv ≤ ‖p.derivative.eval z₀‖) (hbd:∀ z ∈ Metric.ball z₀ ρ,‖r_poly.derivative.eval z - p.derivative.eval z₀‖ < ‖p.derivative.eval z₀‖ / 2) (ht₀:t₀ ∈ Ioo a b) (hopen:∀ t ∈ Ioo a b,γ t ∈ Metric.ball z₀ ρ ∧ r_poly.eval (γ t)=cexp ((t : ℂ)*Complex.I)):m_deriv / 2 ≤ ‖r_poly.derivative.eval (γ t₀)‖ ∧
    HasDerivAt γ (Complex.I*cexp ((t₀ : ℂ)*Complex.I) / r_poly.derivative.eval (γ t₀)) t₀:=by
  have h0:=(hopen t₀ ht₀).1;have h3:=(hopen t₀ ht₀).2;have h4:=(D53 hm hc₀ hbd h0 h0).1;have h5:r_poly.derivative.eval (γ t₀) ≠ 0:=norm_pos_iff.mp (lt_of_lt_of_le (by positivity) h4);refine ⟨h4,?_⟩
  have h6:∀ t ∈ Ioo a b,‖γ t - γ t₀‖ ≤ (2 / m_deriv)*|t - t₀|:=fun t ht=>by
    have hlo:=(D53 hm hc₀ hbd h0 (hopen t ht).1).2;rw [(hopen t ht).2,h3] at hlo
    calc ‖γ t - γ t₀‖=(2 / m_deriv)*((m_deriv / 2)*‖γ t - γ t₀‖):=by field_simp [hm.ne']
      _ ≤ (2 / m_deriv)*|t - t₀|:=mul_le_mul_of_nonneg_left (hlo.trans (D51 t t₀)) (by positivity)
  rw [hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff];intro c hc;let D:=r_poly.derivative.eval (γ t₀);have h7:0 < ‖D‖:=norm_pos_iff.mpr h5;let c₁ : ℝ:=c*‖D‖ / (2*(2 / m_deriv+1))
  have hc₁_pos:0 < c₁:=by positivity
  obtain ⟨δ₁,hδ₁_pos,hδ₁⟩:=Metric.eventually_nhds_iff.mp ((Asymptotics.isLittleO_iff.mp (r_poly.hasDerivAt (γ t₀)).isLittleO) hc₁_pos);have hexp_d:HasDerivAt (fun s : ℝ=>cexp ((s : ℂ)*Complex.I)) (Complex.I*cexp ((t₀ : ℂ)*Complex.I)) t₀:=(by have h1:HasDerivAt (fun s : ℝ=>(s : ℂ)*Complex.I) (1*Complex.I) t₀:=Complex.ofRealCLM.hasDerivAt.mul_const Complex.I;exact ((Complex.hasDerivAt_exp _).comp t₀ h1).congr_deriv (by ring))
  obtain ⟨δ₂,hδ₂_pos,hδ₂⟩:=Metric.eventually_nhds_iff.mp ((Asymptotics.isLittleO_iff.mp hexp_d.isLittleO) (show 0 < c*‖D‖ / 2 by positivity))
  let δ_lim : ℝ:=min (min (t₀ - a) (b - t₀)) (min (δ₁ / (2 / m_deriv+1)) δ₂);rw [Metric.eventually_nhds_iff];refine ⟨δ_lim,lt_min (lt_min (sub_pos.mpr ht₀.1) (sub_pos.mpr ht₀.2)) (lt_min (div_pos hδ₁_pos (by positivity)) hδ₂_pos),fun {h} hh=>?_⟩;rw [Real.dist_eq,sub_zero] at hh
  have h8:t₀+h ∈ Ioo a b:=(by have h1:=hh.trans_le ((min_le_left _ _).trans (min_le_left _ _));have h2:=hh.trans_le ((min_le_left _ _).trans (min_le_right _ _));rw [abs_lt] at h1 h2;exact ⟨by linarith,by linarith⟩)
  have hlip_h:‖γ (t₀+h) - γ t₀‖ ≤ (2 / m_deriv)*‖h‖:=by simpa [Real.norm_eq_abs] using h6 (t₀+h) h8
  have h9:dist (γ (t₀+h)) (γ t₀) < δ₁:=by
    rw [Complex.dist_eq];have h1:(2 / m_deriv+1)*‖h‖ < δ₁:=(lt_div_iff₀' (by positivity)).mp (hh.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    calc ‖γ (t₀+h) - γ t₀‖ ≤ (2 / m_deriv)*‖h‖:=hlip_h
      _ ≤ (2 / m_deriv+1)*‖h‖:=mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < δ₁:=h1
  have he1:=hδ₁ h9;have he2:=hδ₂ (y:=t₀+h) (by simpa [Real.dist_eq] using hh.trans_le ((min_le_right _ _).trans (min_le_right _ _)));rw [add_sub_cancel_left] at he2;rw [(hopen (t₀+h) h8).2,h3] at he1
  have hid:D*(γ (t₀+h) - γ t₀ - h • (Complex.I*cexp ((t₀ : ℂ)*Complex.I) / D))=(cexp (((t₀+h : ℝ) : ℂ)*Complex.I) - cexp ((t₀ : ℂ)*Complex.I) - h • (Complex.I*cexp ((t₀ : ℂ)*Complex.I))) - (cexp (((t₀+h : ℝ) : ℂ)*Complex.I) - cexp ((t₀ : ℂ)*Complex.I) - (γ (t₀+h) - γ t₀) • D):=(by simp only [smul_eq_mul,Algebra.smul_def,Complex.coe_algebraMap];have hD:D ≠ 0:=h5;field_simp;try ring)
  have h12:‖D‖*‖γ (t₀+h) - γ t₀ - h • (Complex.I*cexp ((t₀ : ℂ)*Complex.I) / D)‖ ≤ (c*‖D‖)*‖h‖:=by
    rw [← norm_mul,hid]
    have h13:‖cexp (((t₀+h : ℝ) : ℂ)*Complex.I) - cexp ((t₀ : ℂ)*Complex.I) - (γ (t₀+h) - γ t₀) • D‖ ≤ (c*‖D‖ / 2)*‖h‖:=by
      have h14:c₁*((2 / m_deriv+1)*‖h‖)=(c*‖D‖ / 2)*‖h‖:=(by dsimp [c₁];field_simp [show 2 / m_deriv+1 ≠ 0 by positivity]);exact he1.trans ((mul_le_mul_of_nonneg_left (hlip_h.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))) hc₁_pos.le).trans_eq h14)
    exact (norm_sub_le _ _).trans ((add_le_add he2 h13).trans_eq (by ring))
  exact (mul_le_mul_iff_of_pos_left h7).mp (by linarith)
private lemma D55 {q p : ℂ[X]} {n : ℕ} (hn:1 ≤ n) (hq:q.Monic) (hqd:q.natDegree=n) (hp:p.Monic) (hdp:p.natDegree=n)
    {R δ : ℝ} (hR:1 ≤ R) (hc:∀ m < n,‖q.coeff m - p.coeff m‖ ≤ δ) (hδ : 0 ≤ δ)
    {z : ℂ} (hz:z ∈ Metric.closedBall (0 : ℂ) R) :
    ‖q.eval z - p.eval z‖ ≤ δ*(n : ℝ)*R^n ∧
    ‖q.derivative.eval z - p.derivative.eval z‖ ≤ δ*(n : ℝ)^2*R^n:=by
  rw [Metric.mem_closedBall,dist_zero_right] at hz
  have h0:q.coeff n=1:=by simpa [leadingCoeff,hqd] using hq.leadingCoeff
  have h1:p.coeff n=1:=by simpa [leadingCoeff,hdp] using hp.leadingCoeff
  have h2:q - p=∑ m ∈ Finset.range n,C (q.coeff m - p.coeff m)*X^m:=by
    apply Polynomial.ext;intro m;rw [Polynomial.coeff_sub,Polynomial.finsetSum_coeff];simp_rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hm:m < n
    · rw [Finset.sum_eq_single m (fun j _ hjm=>if_neg hjm.symm) (fun h=>absurd (Finset.mem_range.mpr hm) h),if_pos rfl]
    · rw [Finset.sum_eq_zero (fun j hj=>if_neg (fun heq=>by subst heq;exact hm (Finset.mem_range.mp hj)))]
      by_cases h3:m=n
      · subst h3;rw [h0,h1,sub_self]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show q.natDegree < m by omega),Polynomial.coeff_eq_zero_of_natDegree_lt (show p.natDegree < m by omega),sub_self]
  have hsub':q.derivative - p.derivative=∑ m ∈ Finset.range (n - 1),C (((m+1 : ℕ) : ℂ)*(q.coeff (m+1) - p.coeff (m+1)))*X^m:=by
    apply Polynomial.ext;intro m;rw [Polynomial.coeff_sub,Polynomial.coeff_derivative,Polynomial.coeff_derivative,Polynomial.finsetSum_coeff];simp_rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hm:m < n - 1
    · rw [Finset.sum_eq_single m (fun j _ hjm=>if_neg hjm.symm) (fun h=>absurd (Finset.mem_range.mpr hm) h),if_pos rfl];simp only [Nat.cast_add,Nat.cast_one];ring
    · rw [Finset.sum_eq_zero (fun j hj=>if_neg (fun heq=>by subst heq;exact hm (Finset.mem_range.mp hj)))]
      by_cases h3:m=n - 1
      · subst h3;rw [show n - 1+1=n by omega,h0,h1];simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show q.natDegree < m+1 by omega),Polynomial.coeff_eq_zero_of_natDegree_lt (show p.natDegree < m+1 by omega)];simp
  refine ⟨?_,?_⟩
  · calc ‖q.eval z - p.eval z‖=‖(q - p).eval z‖:=by simp
      _ ≤ ∑ m ∈ Finset.range n,‖q.coeff m - p.coeff m‖*R^m:=by
          rw [h2,Polynomial.eval_finsetSum];refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _=>?_);simp only [eval_mul,eval_C,Polynomial.eval_pow,eval_X,norm_mul,norm_pow];exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz m) (norm_nonneg _)
      _ ≤ ∑ _ ∈ Finset.range n,(δ*R^n):=Finset.sum_le_sum fun m hm =>
          mul_le_mul (hc m (Finset.mem_range.mp hm)) (pow_le_pow_right₀ hR (Finset.mem_range.mp hm).le) (by positivity) hδ
      _ = δ*(n : ℝ)*R^n:=by simp [Finset.sum_const,nsmul_eq_mul];ring
  · calc ‖q.derivative.eval z - p.derivative.eval z‖=‖(q.derivative - p.derivative).eval z‖:=by simp
      _ ≤ ∑ m ∈ Finset.range (n - 1),((m+1 : ℕ) : ℝ)*‖q.coeff (m+1) - p.coeff (m+1)‖*R^m:=by
          rw [hsub',Polynomial.eval_finsetSum];refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _=>?_);simp only [eval_mul,eval_C,Polynomial.eval_pow,eval_X,norm_mul,norm_pow,Complex.norm_natCast];exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz m) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
      _ ≤ ∑ _ ∈ Finset.range (n - 1),((n : ℝ)*δ*R^n):=Finset.sum_le_sum fun m hm=>by
          have hm':=Finset.mem_range.mp hm
          have h4:((m+1 : ℕ) : ℝ) ≤ (n : ℝ):=by exact_mod_cast (by omega:m+1 ≤ n)
          have h5:=hc (m+1) (by omega);have h6:R^m ≤ R^n:=pow_le_pow_right₀ hR (by omega);exact mul_le_mul (mul_le_mul h4 h5 (norm_nonneg _) (Nat.cast_nonneg _)) h6 (by positivity) (by positivity)
      _ ≤ (n : ℝ)*((n : ℝ)*δ*R^n):=by
          rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul];exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) (by positivity)
      _ = δ*(n : ℝ)^2*R^n:=by ring
private lemma D56 {r_poly : ℂ[X]} {u v m_deriv : ℝ} {M n : ℕ} (huv:u < v) (hvu:v - u < 2*π) (hM_pos:0 < M) (hm:0 < m_deriv) (z_rt_k:Fin M → Fin n → ℂ) (ρ_k:Fin M → ℝ) (hdisj_balls:∀ k:Fin M,Pairwise (fun i j=>Disjoint (Metric.ball (z_rt_k k i) (ρ_k k)) (Metric.ball (z_rt_k k j) (ρ_k k)))) (γ : Fin M → Fin n → ℝ → ℂ) (hγ_prop:∀ k:Fin M,∀ j:Fin n,∀ t ∈ Icc (D18 u v M k.1) (D18 u v M (k.1+1)),γ k j t ∈ Metric.ball (z_rt_k k j) (ρ_k k) ∧
      r_poly.eval (γ k j t)=cexp ((t : ℂ)*Complex.I) ∧
      m_deriv / 2 ≤ ‖r_poly.derivative.eval (γ k j t)‖ ∧
      HasDerivAt (γ k j) (Complex.I*cexp ((t : ℂ)*Complex.I) / r_poly.derivative.eval (γ k j t)) t)
    (harc_k_eq:∀ k:Fin M,D30 r_poly (Ioc (D18 u v M k.1) (D18 u v M (k.1+1)))=⋃ j:Fin n,γ k j '' Ioc (D18 u v M k.1) (D18 u v M (k.1+1))) :
    (μH[1] (D30 r_poly (Ioc u v))).toReal=∑ k:Fin M,∑ j:Fin n,∫ t in (D18 u v M k.1)..(D18 u v M (k.1+1)),‖r_poly.derivative.eval (γ k j t)‖⁻¹:=by
  have h0:D30 r_poly (Ioc u v)=⋃ k:Fin M,D30 r_poly (Ioc (D18 u v M k.1) (D18 u v M (k.1+1))):=(by rw [D25 huv.le hM_pos];ext z;simp only [D30,mem_setOf_eq,mem_iUnion,Finset.mem_range,exists_prop];exact ⟨fun ⟨t,⟨k,hk,htk⟩,hzt⟩=>⟨⟨k,hk⟩,t,htk,hzt⟩,fun ⟨k,t,htk,hzt⟩=>⟨t,⟨k.1,k.2,htk⟩,hzt⟩⟩)
  have h3:((Finset.univ:Finset (Fin M)):Set (Fin M)).PairwiseDisjoint
      (fun k:Fin M=>D30 r_poly (Ioc (D18 u v M k.1) (D18 u v M (k.1+1)))):=by
    intro k₁ _ k₂ _ hk;apply disjoint_left.mpr;rintro z ⟨t₁,ht1,hz1⟩ ⟨t₂,ht2,hz2⟩;have ht1_in:t₁ ∈ Ioc u v:=D25 huv.le hM_pos ▸ mem_biUnion (Finset.mem_range.mpr k₁.2) ht1;have ht2_in:t₂ ∈ Ioc u v:=D25 huv.le hM_pos ▸ mem_biUnion (Finset.mem_range.mpr k₂.2) ht2;have h4:circleMap (0 : ℂ) 1 t₁=circleMap (0 : ℂ) 1 t₂:=(by simpa [circleMap] using hz1.symm.trans hz2)
    have h5:t₁=t₂:=eq_of_circleMap_eq one_ne_zero
      (abs_lt.mpr ⟨by linarith [ht1_in.1,ht2_in.2],by linarith [ht1_in.2,ht2_in.1]⟩)
      h4
    exact disjoint_left.mp (D26 u v M (Fin.val_ne_iff.mpr hk)) ht1 (h5 ▸ ht2)
  have h6:∀ k:Fin M,∀ j:Fin n,MeasurableSet (γ k j '' Ioc (D18 u v M k.1) (D18 u v M (k.1+1))) ∧ (μH[1]:Measure ℂ) (γ k j '' Ioc (D18 u v M k.1) (D18 u v M (k.1+1)))=ENNReal.ofReal (∫ t in (D18 u v M k.1)..(D18 u v M (k.1+1)),‖r_poly.derivative.eval (γ k j t)‖⁻¹):=by
    intro k j;have h7:D18 u v M k.1 ≤ D18 u v M (k.1+1):=D22 huv.le M (Nat.le_succ k.1)
    have h8:InjOn (γ k j) (Icc (D18 u v M k.1) (D18 u v M (k.1+1))):=by
      intro t₁ ht₁ t₂ ht₂ heq;have ht1_uv:t₁ ∈ Icc u v:=Icc_subset_Icc (D23 huv.le hM_pos k.2.le).1 (D23 huv.le hM_pos k.2).2 ht₁;have ht2_uv:t₂ ∈ Icc u v:=Icc_subset_Icc (D23 huv.le hM_pos k.2.le).1 (D23 huv.le hM_pos k.2).2 ht₂;have h4:circleMap (0 : ℂ) 1 t₁=circleMap (0 : ℂ) 1 t₂:=(by simpa [circleMap] using (hγ_prop k j t₁ ht₁).2.1.symm.trans ((congrArg r_poly.eval heq).trans (hγ_prop k j t₂ ht₂).2.1))
      exact eq_of_circleMap_eq one_ne_zero
        (abs_lt.mpr ⟨by linarith [ht1_uv.1,ht2_uv.2],by linarith [ht1_uv.2,ht2_uv.1]⟩)
        h4
    have h9:∀ t ∈ Icc (D18 u v M k.1) (D18 u v M (k.1+1)),HasDerivAt (γ k j) (Complex.I*cexp ((t : ℂ)*Complex.I) / r_poly.derivative.eval (γ k j t)) t:=fun t ht=>(hγ_prop k j t ht).2.2.2;have hγ_cont:ContinuousOn (γ k j) (Icc (D18 u v M k.1) (D18 u v M (k.1+1))):=fun t ht=>(h9 t ht).continuousAt.continuousWithinAt
    have h10:ContinuousOn (fun t : ℝ=>Complex.I*cexp ((t : ℂ)*Complex.I) / r_poly.derivative.eval (γ k j t)) (Icc (D18 u v M k.1) (D18 u v M (k.1+1))):=(continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).continuousOn.div
        (r_poly.derivative.continuous.comp_continuousOn hγ_cont)
        (fun t ht=>norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hγ_prop k j t ht).2.2.1))
    have h11 : γ k j '' Ioc (D18 u v M k.1) (D18 u v M (k.1+1))=(γ k j '' Icc (D18 u v M k.1) (D18 u v M (k.1+1))) \ {γ k j (D18 u v M k.1)}:=by
      ext z;simp only [mem_image,mem_Ioc,mem_diff,mem_Icc,mem_singleton_iff];constructor
      · rintro ⟨t,⟨h1,h2⟩,rfl⟩
        exact ⟨⟨t,⟨h1.le,h2⟩,rfl⟩,fun heq=>by linarith [h8 ⟨h1.le,h2⟩ (left_mem_Icc.mpr h7) heq]⟩
      · rintro ⟨⟨t,⟨h1,h2⟩,rfl⟩,hne⟩
        exact ⟨t,⟨lt_of_le_of_ne h1 (fun heq=>hne (by rw [heq])),h2⟩,rfl⟩
    have h12:MeasurableSet (γ k j '' Ioc (D18 u v M k.1) (D18 u v M (k.1+1))):=h11 ▸ (isCompact_Icc.image_of_continuousOn hγ_cont).isClosed.measurableSet.diff (measurableSet_singleton _)
    have h13:(μH[1]:Measure ℂ) (γ k j '' Ioc (D18 u v M k.1) (D18 u v M (k.1+1)))=(μH[1]:Measure ℂ) (γ k j '' Icc (D18 u v M k.1) (D18 u v M (k.1+1))):=by
      refine le_antisymm (measure_mono (image_mono Ioc_subset_Icc_self)) ?_
      have h14 : γ k j '' Icc (D18 u v M k.1) (D18 u v M (k.1+1)) ⊆
          (γ k j '' Ioc (D18 u v M k.1) (D18 u v M (k.1+1))) ∪ {γ k j (D18 u v M k.1)}:=by
        rintro _ ⟨t,ht,rfl⟩
        rcases eq_or_lt_of_le ht.1 with rfl | h1
        · exact Or.inr rfl
        · exact Or.inl ⟨t,⟨h1,ht.2⟩,rfl⟩
      exact (measure_mono h14).trans ((measure_union_le _ _).trans_eq
        (by rw [D2 (Set.finite_singleton _),add_zero]))
    rw [h13,D4 h7 h8 h9 h10]
    exact ⟨h12,congrArg ENNReal.ofReal (intervalIntegral.integral_congr fun t _=>by
      rw [norm_div,norm_mul,Complex.norm_I,one_mul,Complex.norm_exp_ofReal_mul_I,one_div])⟩
  have h15:∀ k:Fin M,MeasurableSet (D30 r_poly (Ioc (D18 u v M k.1) (D18 u v M (k.1+1)))) ∧ (μH[1]:Measure ℂ) (D30 r_poly (Ioc (D18 u v M k.1) (D18 u v M (k.1+1))))=∑ j:Fin n,ENNReal.ofReal (∫ t in (D18 u v M k.1)..(D18 u v M (k.1+1)),‖r_poly.derivative.eval (γ k j t)‖⁻¹):=by
    intro k;have h16:D30 r_poly (Ioc (D18 u v M k.1) (D18 u v M (k.1+1)))=⋃ j ∈ (Finset.univ:Finset (Fin n)),γ k j '' Ioc (D18 u v M k.1) (D18 u v M (k.1+1)):=(by rw [harc_k_eq k];simp)
    have h17:((Finset.univ:Finset (Fin n)):Set (Fin n)).PairwiseDisjoint
        (fun j:Fin n=>γ k j '' Ioc (D18 u v M k.1) (D18 u v M (k.1+1))):=by
      intro j₁ _ j₂ _ hj;refine (hdisj_balls k hj).mono ?_ ?_
      · rintro _ ⟨t,ht,rfl⟩;exact (hγ_prop k j₁ t (Ioc_subset_Icc_self ht)).1
      · rintro _ ⟨t,ht,rfl⟩;exact (hγ_prop k j₂ t (Ioc_subset_Icc_self ht)).1
    have h18:∀ j ∈ (Finset.univ:Finset (Fin n)),MeasurableSet (γ k j '' Ioc (D18 u v M k.1) (D18 u v M (k.1+1))):=fun j _=>(h6 k j).1;refine ⟨h16 ▸ Finset.measurableSet_biUnion _ h18,?_⟩;rw [h16,measure_biUnion_finset (by simpa using h17) h18];exact Finset.sum_congr rfl fun j _=>(h6 k j).2
  have h19:(μH[1]:Measure ℂ) (D30 r_poly (Ioc u v))=∑ k:Fin M,∑ j:Fin n,ENNReal.ofReal (∫ t in (D18 u v M k.1)..(D18 u v M (k.1+1)),‖r_poly.derivative.eval (γ k j t)‖⁻¹):=(by rw [h0,show (⋃ k:Fin M,D30 r_poly (Ioc (D18 u v M k.1) (D18 u v M (k.1+1))))=⋃ k ∈ (Finset.univ:Finset (Fin M)),D30 r_poly (Ioc (D18 u v M k.1) (D18 u v M (k.1+1))) by simp];rw [measure_biUnion_finset (by simpa using h3) (fun k _=>(h15 k).1)];exact Finset.sum_congr rfl fun k _=>(h15 k).2)
  have h20:∀ k ∈ (Finset.univ:Finset (Fin M)),(∑ j:Fin n,ENNReal.ofReal (∫ t in (D18 u v M k.1)..(D18 u v M (k.1+1)),‖r_poly.derivative.eval (γ k j t)‖⁻¹)) ≠ ⊤:=fun k _ =>
    ENNReal.sum_ne_top.mpr fun j _=>ENNReal.ofReal_ne_top
  rw [h19,ENNReal.toReal_sum h20];refine Finset.sum_congr rfl fun k _=>?_;rw [ENNReal.toReal_sum (fun j _=>ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun j _=>ENNReal.toReal_ofReal
    (intervalIntegral.integral_nonneg (D22 huv.le M (Nat.le_succ k.1)) fun _ _=>by positivity)
private lemma D57 {p r_poly : ℂ[X]} {n M : ℕ} (hn:1 ≤ n) (hM_pos:0 < M)
    {u v m_deriv R_src δ_ev ε_q'_half : ℝ} (huv:u < v) (hvu:v - u < 2*π)
    (hm_deriv_pos:0 < m_deriv) (hε_le : ε_q'_half < m_deriv / 4)
    (hr_mon:r_poly.Monic) (hr_deg:r_poly.natDegree=n)
    (w₀_k:Fin M → ℂ) (δ_k ρ_k:Fin M → ℝ) (z_rt_k:Fin M → Fin n → ℂ)
    (hδ_k:∀ k:Fin M,0 < δ_k k) (hδ_ev_le:∀ k:Fin M,δ_ev ≤ δ_k k / 4)
    (hexp_k:∀ k:Fin M,∀ t ∈ Icc (D18 u v M k.1) (D18 u v M (k.1+1)),cexp ((t : ℂ)*Complex.I) ∈ Metric.ball (w₀_k k) (δ_k k / 2))
    (hpd_ge:∀ (k:Fin M) (j:Fin n),m_deriv ≤ ‖p.derivative.eval (z_rt_k k j)‖)
    (hdisj_k:∀ k:Fin M,Pairwise (fun i j=>Disjoint (Metric.ball (z_rt_k k i) (ρ_k k)) (Metric.ball (z_rt_k k j) (ρ_k k))))
    (hcont_k:∀ (k:Fin M) (z : ℂ),p.eval z ∈ Metric.ball (w₀_k k) (δ_k k) → ∃ j,z ∈ Metric.ball (z_rt_k k j) (ρ_k k))
    (hbd_k:∀ (k:Fin M) (j:Fin n),∀ z ∈ Metric.ball (z_rt_k k j) (ρ_k k),‖p.derivative.eval z - p.derivative.eval (z_rt_k k j)‖ ≤ ‖p.derivative.eval (z_rt_k k j)‖ / 4)
    (hball_sub_src:∀ (k:Fin M) (j:Fin n),Metric.ball (z_rt_k k j) (ρ_k k) ⊆ Metric.closedBall (0 : ℂ) R_src)
    (hr_ev:∀ z ∈ Metric.closedBall (0 : ℂ) R_src,‖r_poly.eval z - p.eval z‖ < δ_ev)
    (hr_der:∀ z ∈ Metric.closedBall (0 : ℂ) R_src,‖r_poly.derivative.eval z - p.derivative.eval z‖ < ε_q'_half)
    (hr_src:∀ z : ℂ,‖r_poly.eval z‖=1 → z ∈ Metric.closedBall (0 : ℂ) R_src) :
    ∃ γ : Fin M → Fin n → ℝ → ℂ,(∀ k:Fin M,∀ j:Fin n,∀ t ∈ Icc (D18 u v M k.1) (D18 u v M (k.1+1)),γ k j t ∈ Metric.ball (z_rt_k k j) (ρ_k k) ∧ r_poly.eval (γ k j t)=cexp ((t : ℂ)*Complex.I) ∧ m_deriv / 2 ≤ ‖r_poly.derivative.eval (γ k j t)‖ ∧ HasDerivAt (γ k j) (Complex.I*cexp ((t : ℂ)*Complex.I) / r_poly.derivative.eval (γ k j t)) t) ∧ (μH[1] (D30 r_poly (Ioc u v))).toReal=∑ k:Fin M,∑ j:Fin n,∫ t in (D18 u v M k.1)..(D18 u v M (k.1+1)),
          ‖r_poly.derivative.eval (γ k j t)‖⁻¹:=by
  classical
  have h4:∀ k j,∀ z ∈ Metric.ball (z_rt_k k j) (ρ_k k),‖r_poly.derivative.eval z - p.derivative.eval (z_rt_k k j)‖ < ‖p.derivative.eval (z_rt_k k j)‖ / 2:=(by intro k j z hz;have h1:=hr_der z (hball_sub_src k j hz);have h2:=hbd_k k j z hz;linarith [hpd_ge k j,norm_sub_le_norm_sub_add_norm_sub (r_poly.derivative.eval z) (p.derivative.eval z) (p.derivative.eval (z_rt_k k j))])
  have h5:∀ (k:Fin M) (j:Fin n),∀ z₁ ∈ Metric.ball (z_rt_k k j) (ρ_k k),∀ z₂ ∈ Metric.ball (z_rt_k k j) (ρ_k k),m_deriv / 2 ≤ ‖r_poly.derivative.eval z₁‖ ∧ (m_deriv / 2)*‖z₂ - z₁‖ ≤ ‖r_poly.eval z₂ - r_poly.eval z₁‖:=fun k j z₁ hz₁ z₂ hz₂ =>
    D53 hm_deriv_pos (hpd_ge k j) (h4 k j) hz₁ hz₂
  have h6:∀ (k:Fin M) (w : ℂ),‖w‖=1 → w ∈ Metric.ball (w₀_k k) (3*δ_k k / 4) → ∀ j:Fin n,∃! z : ℂ,z ∈ Metric.ball (z_rt_k k j) (ρ_k k) ∧ r_poly.eval z=w:=by
    intro k w hw_norm hw_ball j;let f : ℂ[X]:=r_poly - C w
    have h7:f.natDegree=n:=by dsimp [f];rw [Polynomial.natDegree_sub_C,hr_deg]
    have hf_mon:f.Monic:=hr_mon.sub_of_left
      (Polynomial.degree_C_le.trans_lt (by rw [Polynomial.degree_eq_natDegree hr_mon.ne_zero,hr_deg];exact_mod_cast hn))
    have hf_spl:f.Splits:=IsAlgClosed.splits f
    have h8:f.roots.card=n:=by rw [← h7];exact IsAlgClosed.card_roots_eq_natDegree
    have h9:∀ z : ℂ,r_poly.eval z=w → ∃ j':Fin n,z ∈ Metric.ball (z_rt_k k j') (ρ_k k):=by
      intro z hz
      have h10:‖p.eval z - w₀_k k‖ < δ_k k:=by
        have h1:=hr_ev z (hr_src z (by rw [hz,hw_norm]))
        have h3:‖w - w₀_k k‖ < 3*δ_k k / 4:=by simpa [Metric.mem_ball,Complex.dist_eq] using hw_ball
        calc ‖p.eval z - w₀_k k‖=‖(p.eval z - r_poly.eval z)+(w - w₀_k k)‖:=by rw [hz];ring_nf
          _ ≤ ‖p.eval z - r_poly.eval z‖+‖w - w₀_k k‖:=norm_add_le _ _
          _ = ‖r_poly.eval z - p.eval z‖+‖w - w₀_k k‖:=by rw [norm_sub_rev]
          _ < δ_k k / 4+3*δ_k k / 4:=add_lt_add (h1.trans_le (hδ_ev_le k)) h3
          _ = δ_k k:=by ring
      exact hcont_k k z (by simpa [Metric.mem_ball,Complex.dist_eq] using h10)
    have h11:f.roots.Nodup:=by
      rw [Multiset.nodup_iff_count_le_one];intro z
      by_contra! hgt
      have hz1:z ∈ f.roots:=Multiset.count_pos.mp (by omega);let s₁:=f.roots.erase z;have hs₁:f.roots=z ::ₘ s₁:=(Multiset.cons_erase hz1).symm
      have hz2:z ∈ s₁:=(by have hc1:s₁.count z=f.roots.count z - 1:=Multiset.count_erase_self z f.roots;exact Multiset.count_pos.mp (by omega));let s₂:=s₁.erase z;have hs₂:s₁=z ::ₘ s₂:=(Multiset.cons_erase hz2).symm
      have h17:f=(f.roots.map fun r=>X - C r).prod:=(by have h:=hf_spl.eq_prod_roots;rw [hf_mon.leadingCoeff,Polynomial.C_1,one_mul] at h;exact h);rw [hs₁,hs₂,Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons] at h17;let Q:=(s₂.map (fun r=>X - C r)).prod
      have hfd:f.derivative=(X - C z)*Q+(X - C z)*((X - C z)*Q).derivative:=(by rw [h17];simp [Q,Polynomial.derivative_mul,Polynomial.derivative_sub,derivative_X,derivative_C]);have h19:r_poly.eval z=w:=(by have:f.eval z=0:=(Polynomial.mem_roots hf_mon.ne_zero).mp hz1;simpa [f,sub_eq_zero] using this);obtain ⟨j',hj'⟩:=h9 z h19
      have hdz:f.derivative.eval z ≠ 0:=(by rw [show f.derivative=r_poly.derivative by simp [f]];exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (h5 k j' z hj' z hj').1))
      have h21:f.derivative.eval z=0:=by rw [hfd];simp
      exact hdz h21
    have h22:f.roots.toFinset.card=n:=by rw [Multiset.toFinset_card_of_nodup h11,h8]
    have h23:∀ z:f.roots.toFinset,r_poly.eval z.1=w:=fun z=>by
      simpa [f,sub_eq_zero] using (Polynomial.mem_roots hf_mon.ne_zero).mp (Multiset.mem_toFinset.mp z.2)
    let h24:f.roots.toFinset → Fin n:=fun z=>(h9 z.1 (h23 z)).choose;have h25:∀ z:f.roots.toFinset,z.1 ∈ Metric.ball (z_rt_k k (h24 z)) (ρ_k k):=fun z=>(h9 z.1 (h23 z)).choose_spec
    have h26:Function.Injective h24:=fun z₁ z₂ heq=>by
      have hlo:=(h5 k (h24 z₁) z₁.1 (h25 z₁) z₂.1 (heq ▸ h25 z₂)).2;rw [h23 z₁,h23 z₂,sub_self,norm_zero] at hlo
      have h28:0 < m_deriv / 2:=by positivity
      have h0:‖z₂.1 - z₁.1‖=0:=le_antisymm (by nlinarith [norm_nonneg (z₂.1 - z₁.1)]) (norm_nonneg _);exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
    obtain ⟨z₀,hz₀⟩:=((Fintype.bijective_iff_injective_and_card h24).mpr ⟨h26,by simp [h22]⟩).2 j
    refine ⟨z₀.1,⟨hz₀ ▸ h25 z₀,h23 z₀⟩,fun z ⟨hz_b,h19⟩=>?_⟩;have hlo:=(h5 k j z₀.1 (hz₀ ▸ h25 z₀) z hz_b).2;rw [h23 z₀,h19,sub_self,norm_zero] at hlo
    have h28:0 < m_deriv / 2:=by positivity
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (z - z₀.1)]) (norm_nonneg _)))
  have h29:∀ (k:Fin M) (t : ℝ),t ∈ Ioo (D18 u v M k.1 - δ_k k / 8) (D18 u v M (k.1+1)+δ_k k / 8) → cexp ((t : ℂ)*Complex.I) ∈ Metric.ball (w₀_k k) (3*δ_k k / 4):=by
    intro k t ht;have h30:D18 u v M k.1 ≤ D18 u v M (k.1+1):=D22 huv.le M (Nat.le_succ k.1);let t' : ℝ:=min (max t (D18 u v M k.1)) (D18 u v M (k.1+1));have h31:t' ∈ Icc (D18 u v M k.1) (D18 u v M (k.1+1)):=⟨le_min (le_max_right _ _) h30,min_le_right _ _⟩
    have h32:|t - t'| < δ_k k / 8:=by
      dsimp [t'];rw [abs_lt]
      rcases le_total t (D18 u v M k.1) with h1 | h1
      · rw [max_eq_right h1,min_eq_left h30];constructor <;> linarith [ht.1,hδ_k k]
      · rcases le_total t (D18 u v M (k.1+1)) with h2 | h2
        · rw [max_eq_left h1,min_eq_left h2,sub_self];constructor <;> linarith [hδ_k k]
        · rw [max_eq_left h1,min_eq_right h2];constructor <;> linarith [ht.2,hδ_k k]
    have h33:=hexp_k k t' h31;rw [Metric.mem_ball,Complex.dist_eq] at h33 ⊢
    calc ‖cexp ((t : ℂ)*Complex.I) - w₀_k k‖
        ≤ ‖cexp ((t : ℂ)*Complex.I) - cexp ((t' : ℂ)*Complex.I)‖+‖cexp ((t' : ℂ)*Complex.I) - w₀_k k‖:=norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < δ_k k / 8+δ_k k / 2:=add_lt_add ((D51 t t').trans_lt h32) h33
      _ < 3*δ_k k / 4:=by linarith [hδ_k k]
  let γ : Fin M → Fin n → ℝ → ℂ:=fun k j t =>
    if h:t ∈ Ioo (D18 u v M k.1 - δ_k k / 8) (D18 u v M (k.1+1)+δ_k k / 8) then
      (h6 k (cexp ((t : ℂ)*Complex.I)) (Complex.norm_exp_ofReal_mul_I t) (h29 k t h) j).choose
    else 0
  have hγ_open:∀ (k:Fin M) (j:Fin n),∀ t ∈ Ioo (D18 u v M k.1 - δ_k k / 8) (D18 u v M (k.1+1)+δ_k k / 8),γ k j t ∈ Metric.ball (z_rt_k k j) (ρ_k k) ∧ r_poly.eval (γ k j t)=cexp ((t : ℂ)*Complex.I):=fun k j t ht=>by
    simp only [γ,dif_pos ht];exact (h6 k _ (Complex.norm_exp_ofReal_mul_I t) (h29 k t ht) j).choose_spec.1
  have hγ_icc_sub:∀ k:Fin M,Icc (D18 u v M k.1) (D18 u v M (k.1+1)) ⊆
      Ioo (D18 u v M k.1 - δ_k k / 8) (D18 u v M (k.1+1)+δ_k k / 8):=fun k t ht =>
    ⟨by linarith [ht.1,hδ_k k],by linarith [ht.2,hδ_k k]⟩
  have hγ_prop:∀ (k:Fin M) (j:Fin n),∀ t ∈ Icc (D18 u v M k.1) (D18 u v M (k.1+1)),γ k j t ∈ Metric.ball (z_rt_k k j) (ρ_k k) ∧ r_poly.eval (γ k j t)=cexp ((t : ℂ)*Complex.I) ∧ m_deriv / 2 ≤ ‖r_poly.derivative.eval (γ k j t)‖ ∧ HasDerivAt (γ k j) (Complex.I*cexp ((t : ℂ)*Complex.I) / r_poly.derivative.eval (γ k j t)) t:=(by intro k j t ht;have hd:=D54 hm_deriv_pos (hpd_ge k j) (h4 k j) (hγ_icc_sub k ht) (hγ_open k j);exact ⟨(hγ_open k j t (hγ_icc_sub k ht)).1,(hγ_open k j t (hγ_icc_sub k ht)).2,hd.1,hd.2⟩)
  have h34:∀ k:Fin M,D30 r_poly (Ioc (D18 u v M k.1) (D18 u v M (k.1+1)))=⋃ j:Fin n,γ k j '' Ioc (D18 u v M k.1) (D18 u v M (k.1+1)):=by
    intro k;ext z;simp only [D30,mem_setOf_eq,mem_iUnion,mem_image];constructor
    · rintro ⟨t,ht,hzt⟩
      have h35:=h29 k t (hγ_icc_sub k (Ioc_subset_Icc_self ht))
      have h10:‖p.eval z - w₀_k k‖ < δ_k k:=by
        have h1:=hr_ev z (hr_src z (by rw [hzt,Complex.norm_exp_ofReal_mul_I]))
        have h3:‖cexp ((t : ℂ)*Complex.I) - w₀_k k‖ < 3*δ_k k / 4:=(by simpa [Metric.mem_ball,Complex.dist_eq] using h35)
        calc ‖p.eval z - w₀_k k‖=‖(p.eval z - r_poly.eval z)+(cexp ((t : ℂ)*Complex.I) - w₀_k k)‖:=by rw [hzt];ring_nf
          _ ≤ ‖p.eval z - r_poly.eval z‖+‖cexp ((t : ℂ)*Complex.I) - w₀_k k‖:=norm_add_le _ _
          _ = ‖r_poly.eval z - p.eval z‖+‖cexp ((t : ℂ)*Complex.I) - w₀_k k‖:=by rw [norm_sub_rev]
          _ < δ_k k / 4+3*δ_k k / 4:=add_lt_add (h1.trans_le (hδ_ev_le k)) h3
          _ = δ_k k:=by ring
      obtain ⟨j,hj⟩:=hcont_k k z (by simpa [Metric.mem_ball,Complex.dist_eq] using h10)
      have hu:=(h6 k _ (Complex.norm_exp_ofReal_mul_I t) h35 j).unique ⟨hj,hzt⟩
        ⟨(hγ_open k j t (hγ_icc_sub k (Ioc_subset_Icc_self ht))).1,(hγ_open k j t (hγ_icc_sub k (Ioc_subset_Icc_self ht))).2⟩
      exact ⟨j,t,ht,hu.symm⟩
    · rintro ⟨j,t,ht,rfl⟩;exact ⟨t,ht,(hγ_open k j t (hγ_icc_sub k (Ioc_subset_Icc_self ht))).2⟩
  exact ⟨γ,hγ_prop,D56 huv hvu hM_pos hm_deriv_pos z_rt_k ρ_k hdisj_k γ hγ_prop h34⟩
private lemma D58 {p : ℂ[X]} {n : ℕ} (hn:1 ≤ n) (hp:p.Monic) (hdp:p.natDegree=n) {u v : ℝ} (huv:u < v) (hreg:∀ t ∈ Icc u v,cexp ((t : ℂ)*Complex.I) ∉ D36 p):∃ (M : ℕ) (w₀_k:Fin M → ℂ) (δ_k ρ_k:Fin M → ℝ) (z_rt_k:Fin M → Fin n → ℂ),0 < M ∧ (∀ k,0 < δ_k k) ∧ (∀ k,0 < ρ_k k) ∧ (∀ k:Fin M,∀ t ∈ Icc (D18 u v M k.1) (D18 u v M (k.1+1)),cexp ((t : ℂ)*Complex.I) ∈ Metric.ball (w₀_k k) (δ_k k / 2)) ∧
      (∀ k (j:Fin n),p.eval (z_rt_k k j)=w₀_k k) ∧ (∀ k (j:Fin n),p.derivative.eval (z_rt_k k j) ≠ 0) ∧
      (∀ k,Pairwise (fun i j=>Disjoint (Metric.ball (z_rt_k k i) (ρ_k k)) (Metric.ball (z_rt_k k j) (ρ_k k)))) ∧
      (∀ k (z : ℂ),p.eval z ∈ Metric.ball (w₀_k k) (δ_k k) → ∃ j:Fin n,z ∈ Metric.ball (z_rt_k k j) (ρ_k k)) ∧
      (∀ k (j:Fin n),∀ z ∈ Metric.ball (z_rt_k k j) (ρ_k k),‖p.derivative.eval z - p.derivative.eval (z_rt_k k j)‖ ≤ ‖p.derivative.eval (z_rt_k k j)‖ / 4):=by
  classical
  have h3:p.derivative ≠ 0:=(by intro h0;have hc:=congrArg (fun f : ℂ[X]=>f.coeff (n - 1)) h0;rw [Polynomial.coeff_derivative,show n - 1+1=n by omega,show p.coeff n=1 from by simpa [leadingCoeff,hdp] using hp.leadingCoeff,Polynomial.coeff_zero,one_mul,show ((n - 1 : ℕ) : ℂ)+1=(n : ℂ) by exact_mod_cast (by omega:n - 1+1=n)] at hc;exact Nat.cast_ne_zero.mpr (show n ≠ 0 by omega) hc)
  have h4:∀ t ∈ Icc u v,∃ η > 0,∃ (δ ρ' : ℝ) (z_rt:Fin n → ℂ),0 < δ ∧ 0 < ρ' ∧ (∀ τ ∈ Metric.ball t η,cexp ((τ : ℂ)*Complex.I) ∈ Metric.ball (cexp ((t : ℂ)*Complex.I)) (δ / 2)) ∧ (∀ j:Fin n,p.eval (z_rt j)=cexp ((t : ℂ)*Complex.I)) ∧ (∀ j:Fin n,p.derivative.eval (z_rt j) ≠ 0) ∧ Pairwise (fun i j=>Disjoint (Metric.ball (z_rt i) ρ') (Metric.ball (z_rt j) ρ')) ∧ (∀ z : ℂ,p.eval z ∈ Metric.ball (cexp ((t : ℂ)*Complex.I)) δ → ∃ j:Fin n,z ∈ Metric.ball (z_rt j) ρ') ∧
      (∀ j:Fin n,∀ z ∈ Metric.ball (z_rt j) ρ',‖p.derivative.eval z - p.derivative.eval (z_rt j)‖ ≤ ‖p.derivative.eval (z_rt j)‖ / 4):=by
    intro t ht;have h5:∀ z : ℂ,p.eval z=cexp ((t : ℂ)*Complex.I) → p.derivative.eval z ≠ 0:=fun z hz hpd=>hreg t ht ((D37 h3).mpr ⟨z,hpd,hz⟩);obtain ⟨δ₀,ρ₀,z_rt,g,hδ₀,hρ₀,h11,hdisj,h12,_,_,h13,hgc,_⟩:=D41 hn hp hdp h5;have h6:∀ j:Fin n,p.derivative.eval (z_rt j) ≠ 0:=fun j=>h5 (z_rt j) (h11 j)
    have hρj_ex:∀ j:Fin n,∃ ρj > 0,ρj ≤ ρ₀ ∧ ∀ z ∈ Metric.ball (z_rt j) ρj,‖p.derivative.eval z - p.derivative.eval (z_rt j)‖ ≤ ‖p.derivative.eval (z_rt j)‖ / 4:=fun j=>by
      obtain ⟨ρj,h1,h2⟩:=Metric.continuousAt_iff.mp (p.derivative.continuous.continuousAt (x:=z_rt j)) (‖p.derivative.eval (z_rt j)‖ / 4) (div_pos (norm_pos_iff.mpr (h6 j)) (by norm_num))
      exact ⟨min ρj ρ₀,lt_min h1 hρ₀,min_le_right _ _,fun z hz=>by
        rw [← Complex.dist_eq];exact (h2 (hz.trans_le (min_le_left _ _))).le⟩
    choose ρj hρj_pos hρj_le hρj_bd using hρj_ex
    let ρ' : ℝ:=(Finset.univ:Finset (Fin n)).inf' ⟨⟨0,hn⟩,Finset.mem_univ _⟩ ρj;have hρ'_pos:0 < ρ':=(Finset.lt_inf'_iff _).mpr fun j _=>hρj_pos j;have hρ'_le : ρ' ≤ ρ₀:=(Finset.inf'_le _ (Finset.mem_univ ⟨0,hn⟩)).trans (hρj_le _)
    have hδj_ex:∀ j:Fin n,∃ δj > 0,δj ≤ δ₀ ∧ ∀ w ∈ Metric.ball (cexp ((t : ℂ)*Complex.I)) δj,g j w ∈ Metric.ball (z_rt j) ρ':=fun j=>by
      have h7:g j (cexp ((t : ℂ)*Complex.I))=z_rt j:=(by have hin:=h13 j (z_rt j) (Metric.mem_ball_self hρ₀) (by rw [h11 j];exact Metric.mem_ball_self hδ₀);simpa [h11 j] using hin);obtain ⟨δj,h1,h2⟩:=Metric.continuousAt_iff.mp ((hgc j).continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₀))) ρ' hρ'_pos
      exact ⟨min δj δ₀,lt_min h1 hδ₀,min_le_right _ _,fun w hw=>by rw [Metric.mem_ball,← h7];exact h2 (hw.trans_le (min_le_left _ _))⟩
    choose δj hδj_pos hδj_le hδj_maps using hδj_ex
    let δ : ℝ:=(Finset.univ:Finset (Fin n)).inf' ⟨⟨0,hn⟩,Finset.mem_univ _⟩ δj;have hδ_pos:0 < δ:=(Finset.lt_inf'_iff _).mpr fun j _=>hδj_pos j;have hδ_le : δ ≤ δ₀:=(Finset.inf'_le _ (Finset.mem_univ ⟨0,hn⟩)).trans (hδj_le _)
    refine ⟨δ / 2,half_pos hδ_pos,δ,ρ',z_rt,hδ_pos,hρ'_pos,fun τ hτ=>by
        rw [Metric.mem_ball,dist_eq_norm] at hτ ⊢;exact (D51 τ t).trans_lt (by simpa [Real.norm_eq_abs] using hτ),
      h11,h6,hdisj.mono (fun i j hij=>hij.mono (Metric.ball_subset_ball hρ'_le) (Metric.ball_subset_ball hρ'_le)),
      fun z hz=>by obtain ⟨j,hj⟩:=h12 z (Metric.ball_subset_ball hδ_le hz);exact ⟨j,(h13 j z hj (Metric.ball_subset_ball hδ_le hz)) ▸ hδj_maps j _ (Metric.ball_subset_ball (Finset.inf'_le _ (Finset.mem_univ j)) hz)⟩,
      fun j z hz=>hρj_bd j z (Metric.ball_subset_ball (Finset.inf'_le _ (Finset.mem_univ j)) hz)⟩
  obtain ⟨η,hη_pos,hη_sub⟩:=lebesgue_number_lemma_of_metric isCompact_Icc
    (fun (t:Icc u v)=>Metric.isOpen_ball (x:=t.1) (ε:=(h4 t.1 t.2).choose))
    (fun t ht=>mem_iUnion.mpr ⟨⟨t,ht⟩,Metric.mem_ball_self (h4 t ht).choose_spec.1⟩)
  let M : ℕ:=Nat.ceil ((v - u) / η)+1;have h8:0 < M:=Nat.succ_pos _;have h9:(v - u) / (M : ℝ) < η:=(by rw [div_lt_iff₀ (Nat.cast_pos.mpr h8)];have h1:=Nat.le_ceil ((v - u) / η);dsimp [M];push_cast;rw [div_le_iff₀ hη_pos] at h1;nlinarith [hη_pos])
  have h10:∀ k:Fin M,∃ (w₀ : ℂ) (δ ρ' : ℝ) (z_rt:Fin n → ℂ),0 < δ ∧ 0 < ρ' ∧ (∀ t ∈ Icc (D18 u v M k.1) (D18 u v M (k.1+1)),cexp ((t : ℂ)*Complex.I) ∈ Metric.ball w₀ (δ / 2)) ∧ (∀ j:Fin n,p.eval (z_rt j)=w₀) ∧ (∀ j:Fin n,p.derivative.eval (z_rt j) ≠ 0) ∧ Pairwise (fun i j=>Disjoint (Metric.ball (z_rt i) ρ') (Metric.ball (z_rt j) ρ')) ∧ (∀ z : ℂ,p.eval z ∈ Metric.ball w₀ δ → ∃ j:Fin n,z ∈ Metric.ball (z_rt j) ρ') ∧
      (∀ j:Fin n,∀ z ∈ Metric.ball (z_rt j) ρ',‖p.derivative.eval z - p.derivative.eval (z_rt j)‖ ≤ ‖p.derivative.eval (z_rt j)‖ / 4):=fun k=>by
    obtain ⟨t₀,h15⟩:=hη_sub (D18 u v M k) (D23 huv.le h8 k.2.le);obtain ⟨_,δ,ρ',z_rt,hδ,hρ',h16,h11,h6,hdisj,h12,hbd⟩:=(h4 t₀.1 t₀.2).choose_spec
    exact ⟨cexp ((t₀.1 : ℂ)*Complex.I),δ,ρ',z_rt,hδ,hρ',fun t ht=>h16 t (h15 (by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
      exact ((sub_le_sub_right ht.2 _).trans_eq (D24 u v h8)).trans_lt h9)),h11,h6,hdisj,h12,hbd⟩
  choose w₀_k δ_k ρ_k z_rt_k hδ_k hρ_k hexp_k hz_k hpd_ne_k hdisj_k hcont_k hbd_k using h10
  exact ⟨M,w₀_k,δ_k,ρ_k,z_rt_k,h8,hδ_k,hρ_k,hexp_k,hz_k,hpd_ne_k,hdisj_k,hcont_k,hbd_k⟩
private lemma D59 {p : ℂ[X]} {n : ℕ} (hn:1 ≤ n) (hp:p.Monic) (hdp:p.natDegree=n) {u v : ℝ} (huv:u < v) (hvu:v - u < 2*π) (hreg:∀ t ∈ Icc u v,cexp ((t : ℂ)*Complex.I) ∉ D36 p) {ε : ℝ} (hε : 0 < ε):∃ δ_q > 0,∀ q : ℂ[X],q.Monic → q.natDegree=n → (∀ m < n,‖q.coeff m - p.coeff m‖ < δ_q) → |(μH[1] (D30 q (Ioc u v))).toReal - (μH[1] (D30 p (Ioc u v))).toReal| < ε:=by
  classical
  obtain ⟨M,w₀_k,δ_k,ρ_k,z_rt_k,hM_pos,hδ_k,_,h33,_,h34,h35,h36,h37⟩:=D58 hn hp hdp huv hreg;let δ_min : ℝ:=(Finset.univ.image δ_k).min' ⟨δ_k ⟨0,hM_pos⟩,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩;have hδ_min_pos:0 < δ_min:=(by refine (Finset.lt_min'_iff _ _).mpr ?_;intro x hx;obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp hx;exact hδ_k k)
  let h0 : ℝ:=(Finset.univ:Finset (Fin M × Fin n)).inf' ⟨(⟨0,hM_pos⟩,⟨0,hn⟩),Finset.mem_univ _⟩
    (fun kj=>‖p.derivative.eval (z_rt_k kj.1 kj.2)‖)
  have h3:0 < h0:=(Finset.lt_inf'_iff _).mpr fun kj _=>norm_pos_iff.mpr (h34 kj.1 kj.2)
  let h4 : ℝ:=(Finset.univ:Finset (Fin M × Fin n)).sup' ⟨(⟨0,hM_pos⟩,⟨0,hn⟩),Finset.mem_univ _⟩
    (fun kj=>‖z_rt_k kj.1 kj.2‖+ρ_k kj.1)
  let S_p : ℝ:=∑ m ∈ Finset.range n,‖p.coeff m‖;let h5 : ℝ:=max (2+S_p+(n : ℝ)+1) (h4+1)
  have h6:1 ≤ h5:=by linarith [le_max_left (2+S_p+(n : ℝ)+1) (h4+1),show (0 : ℝ) ≤ S_p by positivity,show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
  let h7 : ℝ:=(n : ℝ)*h5^n+1;let h8 : ℝ:=(n : ℝ)^2*h5^n+1;let ε_int : ℝ:=ε / (4*(M : ℝ)*(n : ℝ)*(v - u)+1)
  have hε_int_pos:0 < ε_int:=by positivity
  let ε_q'_target : ℝ:=min (h0 / 4) (ε_int*(h0^2 / 4));have hε_q'_pos:0 < ε_q'_target:=lt_min (by positivity) (by positivity)
  obtain ⟨δ_p',hδ_p'_pos,hδ_p'⟩:=Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : ℂ) h5).uniformContinuousOn_of_continuous p.derivative.continuous.continuousOn)
    (ε_q'_target / 2) (half_pos hε_q'_pos)
  let δ_ev : ℝ:=min (δ_min / 4) ((h0 / 2)*(δ_p' / 2));let ε_q'_half : ℝ:=ε_q'_target / 2;have hδ_ev_pos:0 < δ_ev:=lt_min (by positivity) (by positivity);have hε_q'_half_pos:0 < ε_q'_half:=half_pos hε_q'_pos;let δ_q : ℝ:=min 1 (min (δ_ev / h7) (ε_q'_half / h8));have hδ_q_pos:0 < δ_q:=lt_min one_pos (lt_min (div_pos hδ_ev_pos (by positivity)) (div_pos hε_q'_half_pos (by positivity)))
  have hδ_ev_le:∀ k:Fin M,δ_ev ≤ δ_k k / 4:=fun k=>(min_le_left _ _).trans
    (div_le_div_of_nonneg_right (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))) (by norm_num))
  have h9:∀ k j,h0 ≤ ‖p.derivative.eval (z_rt_k k j)‖:=fun k j =>
    Finset.inf'_le (fun kj:Fin M × Fin n=>‖p.derivative.eval (z_rt_k kj.1 kj.2)‖) (Finset.mem_univ (k,j))
  have h10:∀ k j,Metric.ball (z_rt_k k j) (ρ_k k) ⊆ Metric.closedBall (0 : ℂ) h5:=fun k j z hz=>by
    rw [Metric.mem_ball,Complex.dist_eq] at hz;rw [Metric.mem_closedBall,dist_zero_right];have h1:‖z_rt_k k j‖+ρ_k k ≤ h4:=Finset.le_sup' (fun kj:Fin M × Fin n=>‖z_rt_k kj.1 kj.2‖+ρ_k kj.1) (Finset.mem_univ (k,j));have h2:h4+1 ≤ h5:=le_max_right _ _
    calc ‖z‖ ≤ ‖z - z_rt_k k j‖+‖z_rt_k k j‖:=by simpa using norm_add_le (z - z_rt_k k j) (z_rt_k k j)
      _ ≤ h5:=by linarith
  have hε_lt_m : ε_q'_half < h0 / 4:=by have:=min_le_left (h0 / 4) (ε_int*(h0^2 / 4));dsimp [ε_q'_half];linarith
  refine ⟨δ_q,hδ_q_pos,fun q hq hqd hcoeff=>?_⟩
  have h11:∀ z ∈ Metric.closedBall (0 : ℂ) h5,‖q.eval z - p.eval z‖ < δ_ev:=fun z hz=>by
    have hbd:=(D55 hn hq hqd hp hdp h6 (fun m hm=>(hcoeff m hm).le) hδ_q_pos.le hz).1;have h13 : δ_q*(n : ℝ)*h5^n ≤ (δ_ev / h7)*((n : ℝ)*h5^n):=(by simpa [mul_assoc] using mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by positivity))
    have hlt:(δ_ev / h7)*((n : ℝ)*h5^n) < δ_ev:=(by rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity:0 < h7)];exact mul_lt_mul_of_pos_left (by dsimp [h7];linarith) hδ_ev_pos);linarith
  have h15:∀ z ∈ Metric.closedBall (0 : ℂ) h5,‖q.derivative.eval z - p.derivative.eval z‖ < ε_q'_half:=fun z hz=>by
    have hbd:=(D55 hn hq hqd hp hdp h6 (fun m hm=>(hcoeff m hm).le) hδ_q_pos.le hz).2;have h13 : δ_q*(n : ℝ)^2*h5^n ≤ (ε_q'_half / h8)*((n : ℝ)^2*h5^n):=(by simpa [mul_assoc] using mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by positivity))
    have hlt:(ε_q'_half / h8)*((n : ℝ)^2*h5^n) < ε_q'_half:=(by rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity:0 < h8)];exact mul_lt_mul_of_pos_left (by dsimp [h8];linarith) hε_q'_half_pos);linarith
  have h16:∑ m ∈ Finset.range n,‖q.coeff m‖ ≤ S_p+(n : ℝ):=by
    calc ∑ m ∈ Finset.range n,‖q.coeff m‖
        ≤ ∑ m ∈ Finset.range n,(‖p.coeff m‖+1):=Finset.sum_le_sum fun m hm=>by
          have h1:=(hcoeff m (Finset.mem_range.mp hm)).le.trans (min_le_left _ _)
          calc ‖q.coeff m‖=‖p.coeff m+(q.coeff m - p.coeff m)‖:=by ring_nf
            _ ≤ ‖p.coeff m‖+‖q.coeff m - p.coeff m‖:=norm_add_le _ _
            _ ≤ ‖p.coeff m‖+1:=add_le_add le_rfl h1
      _ = S_p+(n : ℝ):=by rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  have h17:2+(S_p+(n : ℝ)) < h5:=by linarith [le_max_left (2+S_p+(n : ℝ)+1) (h4+1)]
  have h18:∀ z : ℂ,‖q.eval z‖=1 → z ∈ Metric.closedBall (0 : ℂ) h5:=fun z hz =>
    D52 hn hq hqd h16 (by positivity) h17 h6 hz
  have h19:∀ z : ℂ,‖p.eval z‖=1 → z ∈ Metric.closedBall (0 : ℂ) h5:=fun z hz =>
    D52 hn hp hdp (le_trans (le_refl _) (by dsimp [S_p];linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity])) (by positivity) h17 h6 hz
  obtain ⟨γ_q,hγ_q_prop,h38⟩:=D57 hn hM_pos huv hvu h3 hε_lt_m hq hqd
    w₀_k δ_k ρ_k z_rt_k hδ_k hδ_ev_le h33 h9 h35 h36 h37 h10 h11 h15 h18
  obtain ⟨γ_p,hγ_p_prop,h39⟩:=D57 hn hM_pos huv hvu h3 hε_lt_m hp hdp
    w₀_k δ_k ρ_k z_rt_k hδ_k hδ_ev_le h33 h9 h35 h36 h37 h10
    (fun _ _=>by simpa using hδ_ev_pos) (fun _ _=>by simpa using hε_q'_half_pos) h19
  rw [h38,h39,← Finset.sum_sub_distrib]
  have h20:∀ (k:Fin M) (j:Fin n),|(∫ t in (D18 u v M k.1)..(D18 u v M (k.1+1)),‖q.derivative.eval (γ_q k j t)‖⁻¹) - ∫ t in (D18 u v M k.1)..(D18 u v M (k.1+1)),‖p.derivative.eval (γ_p k j t)‖⁻¹| ≤ 2*ε_int*((v - u) / (M : ℝ)):=by
    intro k j;have h21:D18 u v M k.1 ≤ D18 u v M (k.1+1):=D22 huv.le M (Nat.le_succ k.1)
    have hcont_q:ContinuousOn (fun t=>‖q.derivative.eval (γ_q k j t)‖⁻¹) (Icc (D18 u v M k.1) (D18 u v M (k.1+1))):=(q.derivative.continuous.comp_continuousOn fun t ht=>(hγ_q_prop k j t ht).2.2.2.continuousAt.continuousWithinAt).norm.inv₀
        fun t ht=>(lt_of_lt_of_le (by positivity) (hγ_q_prop k j t ht).2.2.1).ne'
    have hcont_p:ContinuousOn (fun t=>‖p.derivative.eval (γ_p k j t)‖⁻¹) (Icc (D18 u v M k.1) (D18 u v M (k.1+1))):=(p.derivative.continuous.comp_continuousOn fun t ht=>(hγ_p_prop k j t ht).2.2.2.continuousAt.continuousWithinAt).norm.inv₀
        fun t ht=>(lt_of_lt_of_le (by positivity) (hγ_p_prop k j t ht).2.2.1).ne'
    have h22:IntervalIntegrable (fun t=>‖q.derivative.eval (γ_q k j t)‖⁻¹) volume (D18 u v M k.1) (D18 u v M (k.1+1)):=hcont_q.intervalIntegrable_of_Icc h21;have h23:IntervalIntegrable (fun t=>‖p.derivative.eval (γ_p k j t)‖⁻¹) volume (D18 u v M k.1) (D18 u v M (k.1+1)):=hcont_p.intervalIntegrable_of_Icc h21;rw [← intervalIntegral.integral_sub h22 h23]
    have hpt:∀ t ∈ uIoc (D18 u v M k.1) (D18 u v M (k.1+1)),‖‖q.derivative.eval (γ_q k j t)‖⁻¹ - ‖p.derivative.eval (γ_p k j t)‖⁻¹‖ ≤ 2*ε_int:=by
      intro t ht;rw [uIoc_of_le h21] at ht;have hqp:=hγ_q_prop k j t (Ioc_subset_Icc_self ht);have hpp:=hγ_p_prop k j t (Ioc_subset_Icc_self ht)
      have h25:∀ z ∈ Metric.ball (z_rt_k k j) (ρ_k k),‖p.derivative.eval z - p.derivative.eval (z_rt_k k j)‖ < ‖p.derivative.eval (z_rt_k k j)‖ / 2:=fun z hz=>by
        linarith [h37 k j z hz,h9 k j,h3]
      have h26:=(D53 h3 (h9 k j) h25 hpp.1 hqp.1).2
      have hγ_dist:‖γ_q k j t - γ_p k j t‖ < δ_p':=by
        have h27:‖p.eval (γ_q k j t) - p.eval (γ_p k j t)‖ < δ_ev:=(by rw [hpp.2.1,← hqp.2.1,norm_sub_rev];exact h11 _ (h10 k j hqp.1))
        have h28:(h0 / 2)*‖γ_q k j t - γ_p k j t‖ < (h0 / 2)*δ_p':=by
          calc (h0 / 2)*‖γ_q k j t - γ_p k j t‖ ≤ ‖p.eval (γ_q k j t) - p.eval (γ_p k j t)‖:=h26
            _ < δ_ev:=h27
            _ ≤ (h0 / 2)*(δ_p' / 2):=min_le_right _ _
            _ < (h0 / 2)*δ_p':=mul_lt_mul_of_pos_left (half_lt_self hδ_p'_pos) (by positivity)
        exact lt_of_mul_lt_mul_left h28 (by positivity)
      have h29:=hδ_p' (γ_q k j t) (h10 k j hqp.1) (γ_p k j t) (h10 k j hpp.1) (by simpa [Complex.dist_eq] using hγ_dist)
      have hderiv_diff:‖q.derivative.eval (γ_q k j t) - p.derivative.eval (γ_p k j t)‖ < ε_q'_target:=by
        rw [Complex.dist_eq] at h29
        calc ‖q.derivative.eval (γ_q k j t) - p.derivative.eval (γ_p k j t)‖
            ≤ ‖q.derivative.eval (γ_q k j t) - p.derivative.eval (γ_q k j t)‖+‖p.derivative.eval (γ_q k j t) - p.derivative.eval (γ_p k j t)‖:=norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ < ε_q'_half+ε_q'_target / 2:=add_lt_add (h15 _ (h10 k j hqp.1)) h29
          _ = ε_q'_target:=by dsimp [ε_q'_half];ring
      have hq_pos:0 < ‖q.derivative.eval (γ_q k j t)‖:=lt_of_lt_of_le (by positivity) hqp.2.2.1;have hp_pos:0 < ‖p.derivative.eval (γ_p k j t)‖:=lt_of_lt_of_le (by positivity) hpp.2.2.1
      have h30:|‖q.derivative.eval (γ_q k j t)‖⁻¹ - ‖p.derivative.eval (γ_p k j t)‖⁻¹| ≤ ‖q.derivative.eval (γ_q k j t) - p.derivative.eval (γ_p k j t)‖ / ((h0 / 2)^2):=(by rw [inv_sub_inv hq_pos.ne' hp_pos.ne',abs_div,abs_of_pos (mul_pos hq_pos hp_pos)];exact div_le_div₀ (norm_nonneg _) (by rw [norm_sub_rev];exact abs_norm_sub_norm_le _ _) (by positivity) (by rw [sq];exact mul_le_mul hqp.2.2.1 hpp.2.2.1 (by positivity) hq_pos.le))
      have hε_le : ε_q'_target / ((h0 / 2)^2) ≤ ε_int:=(div_le_iff₀ (by positivity)).mpr (by linarith [min_le_right (h0 / 4) (ε_int*(h0^2 / 4)),show ε_int*(h0^2 / 4)=ε_int*((h0 / 2)^2) by ring])
      rw [Real.norm_eq_abs];linarith [h30,div_le_div_of_nonneg_right hderiv_diff.le (by positivity:(0 : ℝ) ≤ (h0 / 2)^2),hε_le,hε_int_pos]
    have hle:=intervalIntegral.norm_integral_le_of_norm_le_const hpt;rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h21),D24 u v hM_pos] at hle;exact hle
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  calc _ ≤ ∑ k:Fin M,∑ j:Fin n,(2*ε_int*((v - u) / (M : ℝ))):=Finset.sum_le_sum fun k _=>by
        rw [← Finset.sum_sub_distrib];exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _=>h20 k j)
    _ = 2*ε_int*(n : ℝ)*(v - u):=by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];field_simp
    _ < ε:=by
        have h32:0 < 4*(M : ℝ)*(n : ℝ)*(v - u)+1:=by positivity
        have h33:ε_int*(4*(M : ℝ)*(n : ℝ)*(v - u)+1)=ε:=div_mul_cancel₀ _ h32.ne'
        have h34:0 < ε_int*((n : ℝ)*(v - u)):=mul_pos hε_int_pos (mul_pos (by exact_mod_cast hn) (sub_pos.mpr huv))
        nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM_pos) h34.le]
private lemma D60 {r_poly : ℂ[X]} {n N : ℕ} (hn:1 ≤ n) (hr_mon:r_poly.Monic) (hr_deg:r_poly.natDegree=n) (S_bad:Finset ℝ) (c u_s v_s : ℕ → ℝ) (hN_pos:0 < N) (hc0:c 0=0) (hcN:c N=2*π) (hc_mono:StrictMonoOn c (Icc 0 N)) (hc_cov:(Ioo 0 (2*π) \ (S_bad:Set ℝ))=⋃ s ∈ Finset.range N,Ioo (c s) (c (s+1)))
    {η ε : ℝ} (hη_pos:0 < η) (hε : 0 < ε) (hη_gap:∀ s < N,4*η < c (s+1) - c s)
    (hu_def:∀ s,u_s s=c s+η) (hv_def:∀ s,v_s s=c (s+1) - η)
    (hc_sub_Ioo:∀ s < N,Icc (u_s s) (v_s s) ⊆ Ioo 0 (2*π))
    (hsmall_bd:8*(n : ℝ)^3*(2*η)^(1 / (n : ℝ)) ≤ ε / (16*(N : ℝ))) :
    ∃ tail_err : ℝ,0 ≤ tail_err ∧ tail_err ≤ ε / 4 ∧ (lemniscateLength r_poly).toReal=(∑ s:Fin N,(μH[1] (D30 r_poly (Ioc (u_s s) (v_s s)))).toReal)+tail_err:=by
  classical
  have hN_real:(0 : ℝ) < (N : ℝ):=Nat.cast_pos.mpr hN_pos;let F_angles:Finset ℝ:=insert 0 (S_bad ∪ Finset.image (fun s:Fin N=>u_s s.1) Finset.univ ∪ Finset.image (fun s:Fin N=>v_s s.1) Finset.univ);let h2:Set ℂ:=⋃ θ ∈ F_angles,{z : ℂ | r_poly.eval z=cexp ((θ : ℂ)*Complex.I)}
  have h3:(μH[1]:Measure ℂ) h2=0:=(measure_biUnion_null_iff F_angles.countable_toSet).mpr fun θ _ =>
      D2 (D29 r_poly (by rw [hr_deg];omega) _)
  let h4:Set ℂ:=⋃ s:Fin N,D30 r_poly (Ioc (u_s s) (v_s s));let h5:Fin N → Set ℂ:=fun s=>D30 r_poly (Ioo (c s) (u_s s));let h6:Fin N → Set ℂ:=fun s=>D30 r_poly (Ioo (v_s s) (c (s+1)));let h7:Set ℂ:=(⋃ s:Fin N,h5 s) ∪ (⋃ s:Fin N,h6 s)
  have h8:lemniscate r_poly ⊆ h4 ∪ h7 ∪ h2:=by
    intro z hz;obtain ⟨t,ht_ico,htz⟩:=D28 hz
    by_cases h9:t ∈ F_angles
    · exact Or.inr (mem_biUnion h9 htz.symm)
    · have h10:t ∈ Ioo 0 (2*π) \ (S_bad:Set ℝ):=⟨⟨lt_of_le_of_ne ht_ico.1 (fun h0:0=t=>h9 (h0 ▸ Finset.mem_insert_self 0 _)),ht_ico.2⟩,fun hS=>h9 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hS)))⟩
      rw [hc_cov] at h10
      obtain ⟨s,hs,ht_s⟩:=by simpa only [mem_iUnion,Finset.mem_range,exists_prop] using h10
      have h11:t ≠ u_s s:=fun hu=>h9 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨⟨s,hs⟩,Finset.mem_univ _,hu.symm⟩))))
      have h13:t ≠ v_s s:=fun hv=>h9 (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨⟨s,hs⟩,Finset.mem_univ _,hv.symm⟩)))
      rcases lt_or_gt_of_ne h11 with hL | hgt_u
      · exact Or.inl (Or.inr (Or.inl (mem_iUnion.mpr ⟨⟨s,hs⟩,t,⟨ht_s.1,hL⟩,htz.symm⟩)))
      · rcases lt_or_gt_of_ne h13 with hmid | hR
        · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨s,hs⟩,t,⟨hgt_u,hmid.le⟩,htz.symm⟩))
        · exact Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨s,hs⟩,t,⟨hR,ht_s.2⟩,htz.symm⟩)))
  have h14:((Finset.univ:Finset (Fin N)):Set (Fin N)).PairwiseDisjoint (fun s:Fin N=>D30 r_poly (Ioc (u_s s.1) (v_s s.1))):=by
    intro s₁ _ s₂ _ hne;apply disjoint_left.mpr;rintro z ⟨t₁,ht1,hp1⟩ ⟨t₂,ht2,hp2⟩;have h15:=D27 (by linarith [Real.pi_pos]:2*π - 0 ≤ 2*π) (hc_sub_Ioo s₁.1 s₁.2 (Ioc_subset_Icc_self ht1)) (hc_sub_Ioo s₂.1 s₂.2 (Ioc_subset_Icc_self ht2)) (hp1.symm.trans hp2);subst h15
    have h16:∀ {a b:Fin N},a.1 < b.1 → t₁ ∈ Ioc (u_s a) (v_s a) → t₁ ∈ Ioc (u_s b) (v_s b) → False:=fun {a b} hab ha hb=>by
      have hle:c (a.1+1) ≤ c b.1:=if he:a.1+1=b.1 then he ▸ le_rfl else
        (hc_mono ⟨Nat.zero_le _,by omega⟩ ⟨Nat.zero_le _,by omega⟩ (by omega)).le
      have:=ha.2;have:=hb.1;rw [hu_def,hv_def] at *;linarith [hη_gap a.1 a.2]
    rcases lt_trichotomy s₁.1 s₂.1 with h12 | heq | h21
    · exact h16 h12 ht1 ht2
    · exact hne (Fin.ext heq)
    · exact h16 h21 ht2 ht1
  have h18:∀ s:Fin N,MeasurableSet (D30 r_poly (Ioc (u_s s) (v_s s))):=fun s=>by
    have huv_s:u_s s < v_s s:=by rw [hu_def,hv_def];linarith [hη_gap s.1 s.2]
    have heq:D30 r_poly (Ioc (u_s s) (v_s s))=D30 r_poly (Icc (u_s s) (v_s s)) \ {z : ℂ | r_poly.eval z=cexp ((u_s s : ℂ)*Complex.I)}:=by
      ext z;simp only [D30,mem_setOf_eq,mem_diff];constructor
      · rintro ⟨t,ht,htz⟩;refine ⟨⟨t,Ioc_subset_Icc_self ht,htz⟩,fun hz0=>?_⟩
        have:=D27 (by linarith [Real.pi_pos]:2*π - 0 ≤ 2*π) (hc_sub_Ioo s.1 s.2 (Ioc_subset_Icc_self ht)) (hc_sub_Ioo s.1 s.2 (left_mem_Icc.mpr huv_s.le)) (htz.symm.trans hz0);linarith [ht.1]
      · rintro ⟨⟨t,ht,htz⟩,hne⟩;exact ⟨t,⟨lt_of_le_of_ne ht.1 (fun he=>hne (htz.trans (congrArg (fun x : ℝ=>cexp ((x : ℂ)*Complex.I)) he.symm))),ht.2⟩,htz⟩
    exact heq ▸ (D31 isClosed_Icc isCompact_Icc.isBounded).measurableSet.diff (isClosed_eq r_poly.continuous continuous_const).measurableSet
  have h20:MeasurableSet h4:=(by rw [show h4=⋃ s ∈ (Finset.univ:Finset (Fin N)),D30 r_poly (Ioc (u_s s) (v_s s)) by simp [h4]];exact Finset.measurableSet_biUnion _ (fun s _=>h18 s));have h22:(μH[1]:Measure ℂ) h4=∑ s:Fin N,(μH[1]:Measure ℂ) (D30 r_poly (Ioc (u_s s) (v_s s))):=(by rw [show h4=⋃ s ∈ (Finset.univ:Finset (Fin N)),D30 r_poly (Ioc (u_s s) (v_s s)) by simp [h4]];exact measure_biUnion_finset (by simpa using h14) (fun s _=>h18 s))
  have h23:h4 ⊆ lemniscate r_poly:=fun z hz=>by
    obtain ⟨s,t,_,htz⟩:=mem_iUnion.mp hz;simp only [lemniscate,mem_setOf_eq,htz,Complex.norm_exp_ofReal_mul_I]
  have h24:(μH[1]:Measure ℂ) h4 ≠ ⊤:=((measure_mono h23).trans_lt (lt_top_iff_ne_top.mpr (D50 hn hr_mon hr_deg))).ne
  have h25:∀ a₁ b₁,a₁ ≤ b₁ → 0 ≤ a₁ → b₁ ≤ 2*π → b₁ - a₁ ≤ 2*η → (μH[1]:Measure ℂ) (D30 r_poly (Ioo a₁ b₁)) ≤ ENNReal.ofReal (ε / (16*(N : ℝ))):=fun a₁ b₁ hab ha0 hb2pi hdiff =>
    have hb0:=D47 hc0 hcN hc_mono hN_pos
    (D49 hn hr_mon hr_deg hab ha0 hb2pi (by linarith [Real.pi_pos,hdiff,hη_gap 0 hN_pos,hb0.1,hb0.2])).trans (ENNReal.ofReal_le_ofReal
        ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.mpr hab) hdiff (by positivity)) (by positivity)).trans hsmall_bd))
  have h26:(μH[1]:Measure ℂ) h7 ≤ ENNReal.ofReal (ε / 4):=by
    have hL:∀ s:Fin N,(μH[1]:Measure ℂ) (h5 s) ≤ ENNReal.ofReal (ε / (16*(N : ℝ))):=fun s=>by
      have hb:=D47 hc0 hcN hc_mono s.2
      exact h25 (c s) (u_s s) (by rw [hu_def];linarith [hη_gap s.1 s.2]) hb.1
        (by rw [hu_def];linarith [hη_gap s.1 s.2,hb.2]) (by rw [hu_def];linarith)
    have hR:∀ s:Fin N,(μH[1]:Measure ℂ) (h6 s) ≤ ENNReal.ofReal (ε / (16*(N : ℝ))):=fun s=>by
      have hb:=D47 hc0 hcN hc_mono s.2;exact h25 (v_s s) (c (s+1)) (by rw [hv_def];linarith [hη_gap s.1 s.2]) (by rw [hv_def];linarith [hη_gap s.1 s.2,hb.1]) hb.2 (by rw [hv_def];linarith)
    calc (μH[1]:Measure ℂ) h7
        ≤ ∑ s:Fin N,(μH[1]:Measure ℂ) (h5 s)+∑ s:Fin N,(μH[1]:Measure ℂ) (h6 s):=(measure_union_le _ _).trans (add_le_add ((measure_iUnion_le _).trans (by rw [tsum_fintype])) ((measure_iUnion_le _).trans (by rw [tsum_fintype])))
      _ ≤ ∑ _:Fin N,ENNReal.ofReal (ε / (16*(N : ℝ)))+∑ _:Fin N,ENNReal.ofReal (ε / (16*(N : ℝ))) :=
          add_le_add (Finset.sum_le_sum fun s _=>hL s) (Finset.sum_le_sum fun s _=>hR s)
      _ = ENNReal.ofReal (ε / 16)+ENNReal.ofReal (ε / 16):=by
          simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← ENNReal.ofReal_natCast N,← ENNReal.ofReal_mul (Nat.cast_nonneg N)];congr 1 <;> field_simp
      _ ≤ ENNReal.ofReal (ε / 4):=by
          rw [← ENNReal.ofReal_add (by positivity:(0 : ℝ) ≤ ε / 16) (by positivity:(0 : ℝ) ≤ ε / 16)];exact ENNReal.ofReal_le_ofReal (by linarith)
  have hdiff_fin:(μH[1]:Measure ℂ) (lemniscate r_poly \ h4) ≤ ENNReal.ofReal (ε / 4):=by
    refine (measure_mono (show lemniscate r_poly \ h4 ⊆ h7 ∪ h2 from fun z hz=>?_)).trans ((measure_union_le _ _).trans (by rw [h3,add_zero];exact h26))
    rcases h8 hz.1 with (hg | ht) | he <;> [exact absurd hg hz.2;exact Or.inl ht;exact Or.inr he]
  have h27:lemniscateLength r_poly=(μH[1]:Measure ℂ) h4+(μH[1]:Measure ℂ) (lemniscate r_poly \ h4):=(by have h1:=measure_inter_add_diff (lemniscate r_poly) h20 (μ:=(μH[1]:Measure ℂ));rw [inter_eq_right.mpr h23] at h1;exact h1.symm);refine ⟨((μH[1]:Measure ℂ) (lemniscate r_poly \ h4)).toReal,ENNReal.toReal_nonneg,ENNReal.toReal_le_of_le_ofReal (by positivity) hdiff_fin,?_⟩
  rw [h27,ENNReal.toReal_add h24 (hdiff_fin.trans_lt ENNReal.ofReal_lt_top).ne,h22,ENNReal.toReal_sum fun s _=>((measure_mono (subset_iUnion (fun s:Fin N=>D30 r_poly (Ioc (u_s s) (v_s s))) s)).trans_lt
      (lt_top_iff_ne_top.mpr h24)).ne]
private lemma D61 {p : ℂ[X]} {n : ℕ} (hn:1 ≤ n) (hp:p.Monic) (hdp:p.natDegree=n) {ε : ℝ} (hε : 0 < ε):∃ δ > 0,∀ q : ℂ[X],q.Monic → q.natDegree=n → (∀ m < n,‖q.coeff m - p.coeff m‖ < δ) → |(lemniscateLength q).toReal - (lemniscateLength p).toReal| < ε:=by
  classical
  let h0:Finset ℝ:=insert π (D38 p);obtain ⟨N,c,h13,_,hc0,hcN,h16,h17,h18⟩:=D48 (by linarith [Real.pi_pos]:(0 : ℝ) < 2*π) h0;have hN_real:(0 : ℝ) < (N : ℝ):=Nat.cast_pos.mpr h13
  have h3:∀ s < N,c s < c (s+1):=fun s hs =>
    h16 ⟨Nat.zero_le _,by omega⟩ ⟨Nat.zero_le _,by omega⟩ (Nat.lt_succ_self s)
  let h4 : ℝ:=(Finset.univ:Finset (Fin N)).inf' ⟨⟨0,h13⟩,Finset.mem_univ _⟩ (fun s=>(c (s+1) - c s) / 4)
  have h5:0 < h4:=(Finset.lt_inf'_iff _).mpr fun s _=>by have:=h3 s.1 s.2;positivity
  let α_sm : ℝ:=(ε / (16*(N : ℝ)*(8*(n : ℝ)^3+1)))^n;let η : ℝ:=min (h4 / 2) (min (α_sm / 2) (1 / 4));have hη_pos:0 < η:=lt_min (half_pos h5) (lt_min (half_pos (pow_pos (by positivity) n)) (by norm_num))
  have hη_gap:∀ s < N,4*η < c (s+1) - c s:=fun s hs=>by
    have h2:h4 ≤ (c (s+1) - c s) / 4:=Finset.inf'_le _ (Finset.mem_univ (⟨s,hs⟩:Fin N));linarith [min_le_left (h4 / 2) (min (α_sm / 2) (1 / 4))]
  have h6:8*(n : ℝ)^3*(2*η)^(1 / (n : ℝ)) ≤ ε / (16*(N : ℝ)):=by
    have h2η_le:2*η ≤ α_sm:=(by have h1 : η ≤ min (α_sm / 2) (1 / 4):=min_le_right (h4 / 2) (min (α_sm / 2) (1 / 4));have h2:min (α_sm / 2) (1 / 4) ≤ α_sm / 2:=min_le_left (α_sm / 2) (1 / 4);linarith)
    have hrpow:=Real.rpow_le_rpow (by positivity) h2η_le (by positivity:0 ≤ 1 / (n : ℝ))
    have hα : α_sm^(1 / (n : ℝ))=ε / (16*(N : ℝ)*(8*(n : ℝ)^3+1)):=(by dsimp [α_sm];rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity),mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)),Real.rpow_one])
    calc 8*(n : ℝ)^3*(2*η)^(1 / (n : ℝ))
        ≤ (8*(n : ℝ)^3+1)*(ε / (16*(N : ℝ)*(8*(n : ℝ)^3+1))):=mul_le_mul (by linarith) (hrpow.trans_eq hα) (by positivity) (by positivity)
      _ = ε / (16*(N : ℝ)):=by field_simp [hN_real.ne',(by positivity:8*(n : ℝ)^3+1 ≠ 0)]
  let u_s : ℕ → ℝ:=fun s=>c s+η;let v_s : ℕ → ℝ:=fun s=>c (s+1) - η
  have h7:∀ s < N,u_s s < v_s s:=fun s hs=>by dsimp [u_s,v_s];linarith [hη_gap s hs]
  have h8:∀ s < N,Icc (u_s s) (v_s s) ⊆ Ioo 0 (2*π):=fun s hs t ht=>by
    have hb:=D47 hc0 hcN h16 hs;exact ⟨by linarith [hb.1,hη_pos,show c s+η ≤ t from ht.1],by linarith [hb.2,hη_pos,show t ≤ c (s+1) - η from ht.2]⟩
  have h9:∀ s < N,v_s s - u_s s < 2*π:=fun s hs=>by
    have h1:=h8 s hs ⟨le_rfl,(h7 s hs).le⟩;have h2:=h8 s hs ⟨(h7 s hs).le,le_rfl⟩;linarith [h1.1,h2.2]
  have h10:∀ s < N,∀ t ∈ Icc (u_s s) (v_s s),cexp ((t : ℂ)*Complex.I) ∉ D36 p:=fun s hs t ht =>
    D40 (h8 s hs ht) fun hmem=>by
      have hm:t ∈ Ioo (c s) (c (s+1)) ∩ (h0:Set ℝ):=⟨⟨by dsimp [u_s] at ht;linarith [ht.1],by dsimp [v_s] at ht;linarith [ht.2]⟩,Finset.mem_coe.mpr (Finset.mem_insert_of_mem hmem)⟩
      rwa [h17 s hs] at hm
  choose δ_f hδ_pos hδ_bd using fun s:Fin N=>D59 hn hp hdp (h7 s.1 s.2) (h9 s.1 s.2) (h10 s.1 s.2) (by positivity:0 < ε / (4*(N : ℝ)))
  refine ⟨(Finset.univ:Finset (Fin N)).inf' ⟨⟨0,h13⟩,Finset.mem_univ _⟩ δ_f,(Finset.lt_inf'_iff _).mpr (fun s _=>hδ_pos s),fun q hq hqd hcoeff=>?_⟩;obtain ⟨err_q,h19,h20,h21⟩:=D60 hn hq hqd h0 c u_s v_s h13 hc0 hcN h16 h18 hη_pos hε hη_gap (fun _=>rfl) (fun _=>rfl) h8 h6;obtain ⟨err_p,h22,h23,h24⟩:=D60 hn hp hdp h0 c u_s v_s h13 hc0 hcN h16 h18 hη_pos hε hη_gap (fun _=>rfl) (fun _=>rfl) h8 h6
  have h11:|∑ s:Fin N,(μH[1] (D30 q (Ioc (u_s s) (v_s s)))).toReal - ∑ s:Fin N,(μH[1] (D30 p (Ioc (u_s s) (v_s s)))).toReal| < ε / 4:=by
    rw [← Finset.sum_sub_distrib];have h12:∀ s:Fin N,|(μH[1] (D30 q (Ioc (u_s s) (v_s s)))).toReal - (μH[1] (D30 p (Ioc (u_s s) (v_s s)))).toReal| < ε / (4*(N : ℝ)):=fun s=>hδ_bd s q hq hqd fun m hm=>(hcoeff m hm).trans_le (Finset.inf'_le _ (Finset.mem_univ s))
    calc |∑ s:Fin N,((μH[1] (D30 q (Ioc (u_s s) (v_s s)))).toReal - (μH[1] (D30 p (Ioc (u_s s) (v_s s)))).toReal)|
        ≤ ∑ s:Fin N,|(μH[1] (D30 q (Ioc (u_s s) (v_s s)))).toReal - (μH[1] (D30 p (Ioc (u_s s) (v_s s)))).toReal|:=Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _:Fin N,(ε / (4*(N : ℝ))):=Finset.sum_lt_sum (fun s _=>(h12 s).le) ⟨⟨0,h13⟩,Finset.mem_univ _,h12 _⟩
      _ = ε / 4:=by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];field_simp
  rw [h21,h24,abs_lt] at *;constructor <;> linarith
section MobiusFamilyBase
open Matrix DualNumber TrivSqZeroExt Metric
section PolyAndCompanion
noncomputable def polyOf {n : ℕ} (a:Fin (n - 1) → ℂ) : ℂ[X]:=X^n+∑ k:Fin (n - 1),C (a k)*X^(k : ℕ)
def coeffsOf (n : ℕ) (p : ℂ[X]):Fin (n - 1) → ℂ:=fun k=>p.coeff k
lemma D62 {n : ℕ} (hn:2 ≤ n) (a:Fin (n - 1) → ℂ) (k : ℕ):(polyOf a).coeff k=if k=n then 1
      else if h:k < n - 1 then a ⟨k,h⟩
      else 0:=by
  unfold polyOf;rw [coeff_add,coeff_X_pow,finsetSum_coeff];simp_rw [coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
  by_cases h0:k=n
  · have h1:(∑ x:Fin (n - 1),if k=(x : ℕ) then a x else 0)=0:=by
      apply Finset.sum_eq_zero;intro x _
      have h2:k ≠ (x : ℕ):=by omega
      simp [h2]
    rw [if_pos h0,h1,add_zero,if_pos h0]
  · by_cases hk:k < n - 1
    · have h1:(∑ x:Fin (n - 1),if k=(x : ℕ) then a x else 0)=a ⟨k,hk⟩:=by
        rw [Finset.sum_eq_single ⟨k,hk⟩]
        · simp
        · intro x _ hx
          have h2:k ≠ (x : ℕ):=fun h=>hx (Fin.ext h.symm);simp [h2]
        · intro h;exact absurd (Finset.mem_univ _) h
      rw [if_neg h0,zero_add,h1,if_neg h0,dif_pos hk]
    · have h1:(∑ x:Fin (n - 1),if k=(x : ℕ) then a x else 0)=0:=by
        apply Finset.sum_eq_zero;intro x _
        have h2:k ≠ (x : ℕ):=by omega
        simp [h2]
      rw [if_neg h0,zero_add,h1,if_neg h0,dif_neg hk]
lemma D63 {n : ℕ} (hn:2 ≤ n) (a:Fin (n - 1) → ℂ):(polyOf a).natDegree=n:=by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk;rw [D62 hn]
    have h1:k ≠ n:=by omega
    have h2:¬ k < n - 1:=by omega
    simp [h1,h2]
  · apply le_natDegree_of_ne_zero
    rw [D62 hn];simp
lemma D64 {n : ℕ} (hn:2 ≤ n) (a:Fin (n - 1) → ℂ):(polyOf a).Monic:=by rw [Monic,leadingCoeff,D63 hn,D62 hn];simp
lemma D65 {n : ℕ} (hn:2 ≤ n) (a:Fin (n - 1) → ℂ):(polyOf a).coeff (n - 1)=0:=by
  rw [D62 hn]
  have h1:n - 1 ≠ n:=by omega
  simp [h1]
lemma D66 {n : ℕ} (hn:2 ≤ n) {p : ℂ[X]} (hm:p.Monic) (hd:p.natDegree=n) (hc:p.coeff (n - 1)=0):polyOf (coeffsOf n p)=p:=by
  apply Polynomial.ext;intro k;rw [D62 hn]
  by_cases h0:k=n
  · subst h0
    simp [← hd,hm.coeff_natDegree]
  · by_cases hk:k < n - 1
    · simp [h0,hk,coeffsOf]
    · by_cases h1:k=n - 1
      · subst h1
        simp [h0,hc]
      · have h2:p.natDegree < k:=by omega
        simp [h0,hk,coeff_eq_zero_of_natDegree_lt h2]
lemma D67 {n : ℕ} (hn:2 ≤ n) (a:Fin (n - 1) → ℂ):coeffsOf n (polyOf a)=a:=by
  ext k;simp only [coeffsOf,D62 hn]
  have h1:(k : ℕ) ≠ n:=by omega
  simp [h1,k.isLt]
noncomputable def monicDeriv (n : ℕ) (p : ℂ[X]) : ℂ[X]:=C ((n : ℂ)⁻¹)*derivative p
lemma D68 {n : ℕ} (hn:2 ≤ n) {p : ℂ[X]} (hm:p.Monic) (hd:p.natDegree=n):(derivative p).natDegree=n - 1:=by
  apply le_antisymm
  · rw [← hd];exact natDegree_derivative_le p
  · apply le_natDegree_of_ne_zero
    rw [coeff_derivative,Nat.sub_add_cancel (by omega:1 ≤ n),← hd,hm.coeff_natDegree,one_mul];rw [hd]
    have h0:((n - 1 : ℕ) : ℂ)+1=(n : ℂ):=by
      have:(n - 1)+1=n:=by omega
      exact_mod_cast this
    rw [h0];exact Nat.cast_ne_zero.mpr (by omega)
lemma D69 {n : ℕ} (hn:2 ≤ n) {p : ℂ[X]} (hm:p.Monic) (hd:p.natDegree=n):(derivative p).leadingCoeff=(n : ℂ):=by
  rw [leadingCoeff,D68 hn hm hd,coeff_derivative,Nat.sub_add_cancel (by omega:1 ≤ n),← hd,hm.coeff_natDegree,one_mul,hd]
  have:(n - 1)+1=n:=by omega
  exact_mod_cast this
lemma D70 {n : ℕ} (hn:2 ≤ n) {p : ℂ[X]} (hm:p.Monic) (hd:p.natDegree=n):monicDeriv n p=derivative p*C (derivative p).leadingCoeff⁻¹:=by rw [monicDeriv,D69 hn hm hd,mul_comm]
lemma D71 {n : ℕ} (hn:2 ≤ n) {p : ℂ[X]} (hm:p.Monic) (hd:p.natDegree=n):(monicDeriv n p).Monic:=by
  rw [D70 hn hm hd];have h0:derivative p ≠ 0:=(by intro h;have hlc:=D69 hn hm hd;rw [h,leadingCoeff_zero] at hlc;exact (Nat.cast_ne_zero.mpr (by omega:n ≠ 0)) hlc.symm);exact monic_mul_leadingCoeff_inv h0
lemma D72 {n : ℕ} (hn:2 ≤ n) {p : ℂ[X]} (hm:p.Monic) (hd:p.natDegree=n):(monicDeriv n p).natDegree=n - 1:=by rw [monicDeriv,natDegree_C_mul (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega:n ≠ 0)))];exact D68 hn hm hd
lemma D73 {n : ℕ} (p : ℂ[X]) (k : ℕ):(monicDeriv n p).coeff k=(n : ℂ)⁻¹*(p.coeff (k+1)*((k+1 : ℕ) : ℂ)):=by
  rw [monicDeriv,coeff_C_mul,coeff_derivative];push_cast
  rfl
def companion {R:Type*} [CommRing R] (m : ℕ) (g:R[X]):Matrix (Fin m) (Fin m) R:=Matrix.of fun i j =>
    if (j : ℕ)+1=m then -g.coeff i
    else if (i : ℕ)=(j : ℕ)+1 then 1
    else 0
lemma D74 {R:Type*} [CommRing R] {m : ℕ} (g:R[X]) (k : ℕ) (hk:k+1 < m):companion m g *ᵥ Pi.single ⟨k,by omega⟩ (1:R)=Pi.single ⟨k+1,hk⟩ 1:=by
  ext i;simp only [mulVec,dotProduct,companion,of_apply,Pi.single_apply];rw [Finset.sum_eq_single ⟨k,by omega⟩]
  · have h0:k+1 ≠ m:=by omega
    simp only [h0,ite_false,ite_true,mul_one]
    by_cases hi:(i : ℕ)=k+1
    · have h1:i=⟨k+1,hk⟩:=Fin.ext hi
      subst h1;simp
    · have h1:i ≠ ⟨k+1,hk⟩:=fun h=>hi (congr_arg Fin.val h)
      simp [hi,h1]
  · intro j _ hj;simp [hj]
  · intro h;exact absurd (Finset.mem_univ _) h
lemma D75 {R:Type*} [CommRing R] {m : ℕ} (hm:0 < m) (g:R[X]):∀ (k : ℕ) (hk:k < m),(companion m g^k) *ᵥ Pi.single ⟨0,hm⟩ (1:R)=Pi.single ⟨k,hk⟩ 1:=by
  intro k
  induction k with
  | zero =>
    intro _;rw [pow_zero,one_mulVec]
  | succ k ih =>
    intro hk;rw [pow_succ',← mulVec_mulVec,ih (by omega)];exact D74 g k hk
lemma D76 {R:Type*} [CommRing R] {m : ℕ} (hm:0 < m) (g:R[X]):(companion m g^m) *ᵥ Pi.single ⟨0,hm⟩ (1:R)=fun i:Fin m=>-g.coeff i:=by
  have h0:companion m g^m=companion m g*companion m g^(m - 1):=(by rw [← pow_succ',Nat.sub_add_cancel hm]);rw [h0,← mulVec_mulVec,D75 hm g (m - 1) (by omega)];ext i;simp only [mulVec,dotProduct,companion,of_apply,Pi.single_apply];rw [Finset.sum_eq_single ⟨m - 1,by omega⟩]
  · have h1:m - 1+1=m:=by omega
    simp [h1]
  · intro j _ hj;simp [hj]
  · intro h;exact absurd (Finset.mem_univ _) h
lemma D77 {R:Type*} [CommRing R] {m : ℕ} (hm:0 < m)
    {g:R[X]} (hg_monic:g.Monic) (hg_deg:g.natDegree=m) :
    (aeval (companion m g) g) *ᵥ Pi.single ⟨0,hm⟩ (1:R)=0:=by
  have h0:g=X^m+∑ k:Fin m,C (g.coeff k)*X^(k : ℕ):=by
    apply Polynomial.ext;intro k;rw [coeff_add,coeff_X_pow,finsetSum_coeff];simp_rw [coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
    by_cases h2:k=m
    · have h3:(∑ x:Fin m,if k=(x : ℕ) then g.coeff x else 0)=0:=by
        apply Finset.sum_eq_zero;intro x _;simp [show k ≠ (x : ℕ) by omega]
      rw [h3,add_zero,if_pos h2,h2,← hg_deg,hg_monic.coeff_natDegree]
    · by_cases hk:k < m
      · have h3:(∑ x:Fin m,if k=(x : ℕ) then g.coeff x else 0)=g.coeff k:=by
          rw [Finset.sum_eq_single ⟨k,hk⟩]
          · simp
          · intro x _ hx;simp [show k ≠ (x : ℕ) by intro h;exact hx (Fin.ext h.symm)]
          · intro h;exact absurd (Finset.mem_univ _) h
        rw [if_neg h2,zero_add,h3]
      · have h3:(∑ x:Fin m,if k=(x : ℕ) then g.coeff x else 0)=0:=by
          apply Finset.sum_eq_zero;intro x _;simp [show k ≠ (x : ℕ) by omega]
        rw [h3,add_zero,if_neg h2,coeff_eq_zero_of_natDegree_lt (by omega)]
  have h1:=congr_arg (fun q=>aeval (companion m g) q *ᵥ Pi.single ⟨0,hm⟩ (1:R)) h0;rw [h1];simp only [map_add,map_pow,aeval_X,map_sum,map_mul,aeval_C];rw [add_mulVec,sum_mulVec];rw [D76 hm g];ext i;simp only [Pi.add_apply,Finset.sum_apply,Pi.zero_apply]
  have h4:∀ k:Fin m,((algebraMap R (Matrix (Fin m) (Fin m) R) (g.coeff k)*companion m g^(k : ℕ)) *ᵥ
        Pi.single ⟨0,hm⟩ (1:R)) i=if i=k then g.coeff k else 0:=by
    intro k;rw [← mulVec_mulVec,D75 hm g k k.isLt];rw [Algebra.algebraMap_eq_smul_one,smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul]
    by_cases h5:i=k
    · subst h5;simp
    · simp [h5]
  simp_rw [h4];simp
lemma D78 {R:Type*} [CommRing R] {m : ℕ} (hm:0 < m) (g:R[X]) {r:R[X]} (hr:r.natDegree < m):(aeval (companion m g) r) *ᵥ Pi.single ⟨0,hm⟩ (1:R)=fun i:Fin m=>r.coeff i:=by
  have h0:r=∑ k:Fin m,C (r.coeff k)*X^(k : ℕ):=by
    apply Polynomial.ext;intro k;rw [finsetSum_coeff];simp_rw [coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
    by_cases hk:k < m
    · rw [Finset.sum_eq_single ⟨k,hk⟩]
      · simp
      · intro x _ hx;simp [show k ≠ (x : ℕ) by intro h;exact hx (Fin.ext h.symm)]
      · intro h;exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
      · intro x _;simp [show k ≠ (x : ℕ) by omega]
  have h1:=congr_arg (fun q=>aeval (companion m g) q *ᵥ Pi.single ⟨0,hm⟩ (1:R)) h0;rw [h1];simp only [map_sum,map_mul,aeval_C,map_pow,aeval_X];rw [sum_mulVec];ext i;simp only [Finset.sum_apply]
  have h2:∀ k:Fin m,((algebraMap R (Matrix (Fin m) (Fin m) R) (r.coeff k)*companion m g^(k : ℕ)) *ᵥ
        Pi.single ⟨0,hm⟩ (1:R)) i=if i=k then r.coeff k else 0:=by
    intro k;rw [← mulVec_mulVec,D75 hm g k k.isLt];rw [Algebra.algebraMap_eq_smul_one,smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul]
    by_cases h3:i=k
    · subst h3;simp
    · simp [h3]
  simp_rw [h2];simp
lemma D79 {R:Type*} [CommRing R] [Nontrivial R] {m : ℕ} (hm:0 < m)
    {g:R[X]} (hg_monic:g.Monic) (hg_deg:g.natDegree=m) (h:R[X]) (k:Fin m) :
    (h %ₘ g).coeff k=(aeval (companion m g) h) k ⟨0,hm⟩:=by
  have h1:=(modByMonic_add_div h g).symm
  have h0:(aeval (companion m g) h) *ᵥ Pi.single ⟨0,hm⟩ (1:R)=(aeval (companion m g) (h %ₘ g)) *ᵥ Pi.single ⟨0,hm⟩ (1:R):=by
    conv_lhs=>rw [h1]
    rw [map_add,map_mul,add_mulVec];have h2:aeval (companion m g) g*aeval (companion m g) (h /ₘ g)=aeval (companion m g) (h /ₘ g)*aeval (companion m g) g:=(by rw [← map_mul,← map_mul,mul_comm]);rw [h2,← mulVec_mulVec,D77 hm hg_monic hg_deg,mulVec_zero,add_zero]
  have h3:(h %ₘ g).natDegree < m:=by
    by_cases h4:h %ₘ g=0
    · rw [h4,natDegree_zero];exact hm
    · have h5:(h %ₘ g).degree < g.degree:=degree_modByMonic_lt h hg_monic
      rw [← hg_deg];exact (natDegree_lt_iff_degree_lt h4).mpr (by rwa [← degree_eq_natDegree hg_monic.ne_zero])
  rw [D78 hm g h3] at h0;have hk:=congr_fun h0 k;simp only [mulVec,dotProduct,Pi.single_apply] at hk;rw [Finset.sum_eq_single ⟨0,hm⟩] at hk
  · simpa using hk.symm
  · intro j _ hj;simp [hj]
  · intro h6;exact absurd (Finset.mem_univ _) h6
lemma D80 {R:Type*} [CommRing R] {m : ℕ} (c:Fin m → R) (g:R[X]) (hg_monic:g.Monic) (hg_deg:g.natDegree=m) (hroot:∀ i:Fin m,g.eval (c i)=0):vandermonde c*companion m g=diagonal c*vandermonde c:=by
  ext i j;rw [mul_apply,diagonal_mul,vandermonde_apply]
  by_cases hj:(j : ℕ)+1=m
  · have h0:(∑ k:Fin m,vandermonde c i k*companion m g k j)=-∑ k:Fin m,g.coeff k*c i^(k : ℕ):=by
      rw [← Finset.sum_neg_distrib];apply Finset.sum_congr rfl;intro k _;simp [vandermonde_apply,companion,hj,mul_comm]
    rw [h0];have h1:g.eval (c i)=c i^m+∑ k:Fin m,g.coeff k*c i^(k : ℕ):=(by rw [eval_eq_sum_range,hg_deg,Finset.sum_range_succ,← hg_deg,hg_monic.coeff_natDegree,one_mul,add_comm,hg_deg,Fin.sum_univ_eq_sum_range (fun k=>g.coeff k*c i^k)]);rw [hroot i] at h1
    have h2 : -(∑ k:Fin m,g.coeff k*c i^(k : ℕ))=c i^m:=by
      calc -(∑ k:Fin m,g.coeff k*c i^(k : ℕ))
          = c i^m - (c i^m+∑ k:Fin m,g.coeff k*c i^(k : ℕ)):=by ring
        _ = c i^m - 0:=by rw [← h1]
        _ = c i^m:=sub_zero _
    rw [h2,show c i^m=c i^((j : ℕ)+1) by rw [hj],pow_succ']
  · have h3:(j : ℕ)+1 < m:=by omega
    rw [Finset.sum_eq_single ⟨(j : ℕ)+1,h3⟩]
    · simp [vandermonde_apply,companion,hj,pow_succ']
    · intro k _ hk
      have h4:(k : ℕ) ≠ (j : ℕ)+1:=fun h=>hk (Fin.ext h);simp [companion,hj,h4]
    · intro h;exact absurd (Finset.mem_univ _) h
lemma D81 {R:Type*} [CommRing R] {m : ℕ} (c:Fin m → R) (g:R[X]) (hg_monic:g.Monic) (hg_deg:g.natDegree=m) (hroot:∀ i:Fin m,g.eval (c i)=0) (p:R[X]):vandermonde c*aeval (companion m g) p=diagonal (fun i=>p.eval (c i))*vandermonde c:=by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [map_add,mul_add,eval_add];rw [ih₁,ih₂,← diagonal_add,add_mul]
  | monomial k a =>
    simp only [aeval_monomial,eval_monomial]
    have h0:∀ k : ℕ,vandermonde c*companion m g^k=diagonal (fun i=>c i^k)*vandermonde c:=by
      intro k
      induction k with
      | zero=>simp
      | succ k ih =>
        rw [pow_succ,← mul_assoc,ih,mul_assoc,D80 c g hg_monic hg_deg hroot,← mul_assoc,diagonal_mul_diagonal];simp_rw [← pow_succ]
    rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,mul_smul_comm,h0 k];ext i j;simp [diagonal_mul,mul_assoc]
lemma D82 {R:Type*} [CommRing R] {m : ℕ} (c:Fin m → R) (g:R[X]) (hg_monic:g.Monic) (hg_deg:g.natDegree=m) (hroot:∀ i:Fin m,g.eval (c i)=0) (hV:IsUnit (vandermonde c).det) (p:R[X]):(aeval (companion m g) p).charpoly=∏ i:Fin m,(X - C (p.eval (c i))):=by
  obtain ⟨U,hU⟩:=(Matrix.isUnit_iff_isUnit_det (vandermonde c)).mpr hV;have h0:(↑(U⁻¹):Matrix (Fin m) (Fin m) R)*(↑U:Matrix (Fin m) (Fin m) R)=1:=(by exact_mod_cast U.inv_mul)
  have hUinv':(↑U:Matrix (Fin m) (Fin m) R)*(↑(U⁻¹):Matrix (Fin m) (Fin m) R)=1:=(by exact_mod_cast U.mul_inv)
  have h2:aeval (companion m g) p=(↑(U⁻¹):Matrix (Fin m) (Fin m) R)*(diagonal (fun i=>p.eval (c i))*(↑U:Matrix (Fin m) (Fin m) R)):=by
    have h1:=D81 c g hg_monic hg_deg hroot p;rw [← hU] at h1
    calc aeval (companion m g) p
        = 1*aeval (companion m g) p:=(one_mul _).symm
      _ = ((↑(U⁻¹):Matrix (Fin m) (Fin m) R)*(↑U:Matrix (Fin m) (Fin m) R))*aeval (companion m g) p:=by
            rw [h0]
      _ = (↑(U⁻¹):Matrix (Fin m) (Fin m) R)*((↑U:Matrix (Fin m) (Fin m) R)*aeval (companion m g) p):=by
            rw [mul_assoc]
      _ = (↑(U⁻¹):Matrix (Fin m) (Fin m) R)*(diagonal (fun i=>p.eval (c i))*(↑U:Matrix (Fin m) (Fin m) R)):=by
            rw [h1]
  rw [h2,Matrix.charpoly_mul_comm,mul_assoc,hUinv',mul_one,Matrix.charpoly_diagonal]
end PolyAndCompanion
section CriticalPolyAndDualIdentity
noncomputable def D83 (n : ℕ) (p : ℂ[X]) : ℂ[X]:=(aeval (companion (n - 1) (monicDeriv n p)) p).charpoly
noncomputable def critPoly {n : ℕ} (a:Fin (n - 1) → ℂ) : ℂ[X]:=D83 n (polyOf a)
noncomputable def remCoeffs {n : ℕ} (a:Fin (n - 1) → ℂ):Fin (n - 1) → ℂ:=fun k=>((polyOf a)^2 % derivative (polyOf a)).coeff k
lemma D84 {n : ℕ} (hn:2 ≤ n) (a:Fin (n - 1) → ℂ) (k:Fin (n - 1)):remCoeffs a k=(aeval (companion (n - 1) (monicDeriv n (polyOf a))) ((polyOf a)^2)) k ⟨0,by omega⟩:=by unfold remCoeffs;rw [Polynomial.mod_def];rw [← D70 hn (D64 hn a) (D63 hn a)];exact D79 (by omega) (D71 hn (D64 hn a) (D63 hn a)) (D72 hn (D64 hn a) (D63 hn a)) ((polyOf a)^2) k
lemma D85 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p q:E → ℂ[X]} (hp:∀ k,ContDiff ℂ 2 (fun x=>(p x).coeff k))
    (hq:∀ k,ContDiff ℂ 2 (fun x=>(q x).coeff k)) (k : ℕ) :
    ContDiff ℂ 2 (fun x=>(p x*q x).coeff k):=by
  simp_rw [coeff_mul];exact ContDiff.sum fun ij _=>(hp ij.1).mul (hq ij.2)
lemma D86 {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s:Finset ι) {p : ι → E → ℂ[X]}
    (hp:∀ i ∈ s,∀ k,ContDiff ℂ 2 (fun x=>(p i x).coeff k)) :
    ∀ k,ContDiff ℂ 2 (fun x=>(∏ i ∈ s,p i x).coeff k):=by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k;simp only [Finset.prod_empty,coeff_one];exact contDiff_const
  | insert a s ha ih =>
    intro k;have h0:(fun x=>(∏ i ∈ insert a s,p i x).coeff k)=fun x=>(p a x*∏ i ∈ s,p i x).coeff k:=(by ext x;rw [Finset.prod_insert ha]);rw [h0];exact D85 (hp a (Finset.mem_insert_self a s)) (ih fun i hi=>hp i (Finset.mem_insert_of_mem hi)) k
lemma D87 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {M:E → Matrix (Fin m) (Fin m) ℂ}
    (hM:∀ i j,ContDiff ℂ 2 (fun x=>M x i j)) (k : ℕ) :
    ContDiff ℂ 2 (fun x=>(M x).charpoly.coeff k):=by
  have h0:(fun x=>(M x).charpoly.coeff k)=fun x=>∑ σ : Equiv.Perm (Fin m),((Equiv.Perm.sign σ : ℤ) : ℂ)*(∏ i:Fin m,(charmatrix (M x)) (σ i) i).coeff k:=(by ext x;rw [Matrix.charpoly,Matrix.det_apply,finsetSum_coeff];apply Finset.sum_congr rfl;intro σ _;rw [Units.smul_def,coeff_smul,zsmul_eq_mul]);rw [h0];refine ContDiff.sum fun σ _=>contDiff_const.mul ?_;refine D86 Finset.univ (fun i _ r=>?_) k
  by_cases h : σ i=i
  · have h1:(fun x=>(charmatrix (M x) (σ i) i).coeff r)=fun x=>(X - C (M x (σ i) i)).coeff r:=by
      ext x;simp [charmatrix,h]
    rw [h1];simp_rw [coeff_sub,coeff_X,coeff_C];exact contDiff_const.sub (by split_ifs <;> [exact hM (σ i) i;exact contDiff_const])
  · have h1:(fun x=>(charmatrix (M x) (σ i) i).coeff r)=fun x=>(-C (M x (σ i) i)).coeff r:=by
      ext x;simp [charmatrix,h]
    rw [h1];simp_rw [coeff_neg,coeff_C]
    have hdiff:ContDiff ℂ 2 (fun x=>if r=0 then M x (σ i) i else 0):=by
      split_ifs
      · exact hM (σ i) i
      · exact contDiff_const
    exact hdiff.neg
lemma D88 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {A B:E → Matrix (Fin m) (Fin m) ℂ}
    (hA:∀ i j,ContDiff ℂ 2 (fun x=>A x i j))
    (hB:∀ i j,ContDiff ℂ 2 (fun x=>B x i j)) :
    ∀ i j,ContDiff ℂ 2 (fun x=>(A x*B x) i j):=by
  intro i j;have h0:(fun x=>(A x*B x) i j)=fun x=>∑ k:Fin m,A x i k*B x k j:=(by ext x;rw [Matrix.mul_apply]);rw [h0];exact ContDiff.sum fun k _=>(hA i k).mul (hB k j)
lemma D89 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {A:E → Matrix (Fin m) (Fin m) ℂ}
    (hA:∀ i j,ContDiff ℂ 2 (fun x=>A x i j)) :
    ∀ (d : ℕ) (i j:Fin m),ContDiff ℂ 2 (fun x=>(A x^d) i j):=by
  intro d
  induction d with
  | zero =>
    intro i j;simp only [pow_zero];exact contDiff_const
  | succ d ih =>
    intro i j;simp_rw [pow_succ];exact D88 ih hA i j
lemma D90 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m N : ℕ} {A:E → Matrix (Fin m) (Fin m) ℂ} {p:E → ℂ[X]}
    (hA:∀ i j,ContDiff ℂ 2 (fun x=>A x i j))
    (hp:∀ k,ContDiff ℂ 2 (fun x=>(p x).coeff k))
    (hdeg:∀ x,(p x).natDegree ≤ N) :
    ∀ i j,ContDiff ℂ 2 (fun x=>(aeval (A x) (p x)) i j):=by
  intro i j
  have h0:(fun x=>(aeval (A x) (p x)) i j)=fun x=>∑ k ∈ Finset.range (N+1),(p x).coeff k*(A x^k) i j:=by
    ext x
    have h2:p x=∑ k ∈ Finset.range (N+1),C ((p x).coeff k)*X^k:=by
      apply Polynomial.ext;intro r;rw [finsetSum_coeff];simp_rw [coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
      by_cases hr:r < N+1
      · rw [Finset.sum_eq_single r]
        · simp
        · intro b _ hb;simp [Ne.symm hb]
        · intro h;exact absurd (Finset.mem_range.mpr hr) h
      · rw [Finset.sum_eq_zero]
        · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg x) (by omega))
        · intro b hb;simp [show r ≠ b by have:=Finset.mem_range.mp hb;omega]
    have h1:=congr_arg (fun q=>(aeval (A x) q) i j) h2;rw [h1];simp only [map_sum,map_mul,aeval_C,map_pow,aeval_X,Matrix.sum_apply,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,Matrix.smul_apply,smul_eq_mul]
  rw [h0];exact ContDiff.sum fun k _=>(hp k).mul (D89 hA k i j)
lemma D91 {n : ℕ} (hn:2 ≤ n) (i j:Fin (n - 1)):ContDiff ℂ 2 (fun a:Fin (n - 1) → ℂ =>
      companion (n - 1) (monicDeriv n (polyOf a)) i j):=by
  simp only [companion,of_apply]
  split_ifs
  · simp_rw [D73,D62 hn]
    have hcoeff:ContDiff ℂ 2 (fun a:Fin (n - 1) → ℂ =>
        if (i : ℕ)+1=n then (1 : ℂ)
        else if h:(i : ℕ)+1 < n - 1 then a ⟨(i : ℕ)+1,h⟩
        else 0):=by
      split_ifs
      · exact contDiff_const
      · exact contDiff_apply ℂ ℂ _
      · exact contDiff_const
    exact (contDiff_const.mul (hcoeff.mul contDiff_const)).neg
  · exact contDiff_const
  · exact contDiff_const
lemma D92 {n : ℕ} (hn:2 ≤ n) (k : ℕ):ContDiff ℂ 2 (fun a:Fin (n - 1) → ℂ=>(polyOf a).coeff k):=by
  simp_rw [D62 hn]
  split_ifs
  · exact contDiff_const
  · exact contDiff_apply ℂ ℂ _
  · exact contDiff_const
lemma D93 {n : ℕ} (hn:2 ≤ n) (k : ℕ):ContDiff ℂ 2 (fun a:Fin (n - 1) → ℂ=>(critPoly a).coeff k):=by
  apply D87
  exact D90
    (D91 hn)
    (D92 hn)
    (fun a=>le_of_eq (D63 hn a))
lemma D94 {n : ℕ} (hn:2 ≤ n) (k : ℕ):Differentiable ℂ (fun a:Fin (n - 1) → ℂ=>(critPoly a).coeff k):=(D93 hn k).differentiable (by simp)
lemma D95 {n : ℕ} (hn:2 ≤ n):ContDiff ℂ 2 (fun a:Fin (n - 1) → ℂ=>remCoeffs a):=by
  rw [contDiff_pi];intro k;simp_rw [D84 hn,sq]
  exact D90
    (D91 hn)
    (fun r=>D85 (D92 hn) (D92 hn) r)
    (fun a=>by
      have:=natDegree_mul_le (p:=polyOf a) (q:=polyOf a)
      exact le_trans this (by rw [D63 hn a]))
    k ⟨0,by omega⟩
lemma D96 {n : ℕ} (hn:2 ≤ n):Differentiable ℂ (fun a:Fin (n - 1) → ℂ=>remCoeffs a):=(D95 hn).differentiable (by simp)
lemma D97 {n : ℕ} (hn:2 ≤ n):ContDiff ℂ 1 (fun a:Fin (n - 1) → ℂ=>remCoeffs a):=(D95 hn).of_le (by norm_num)
def D98 (f : ℝ → ℂ) (d:DualNumber ℂ):Prop:=f 0=d.fst ∧ HasDerivAt f d.snd 0
lemma D99 (c : ℂ):D98 (fun _=>c) (inl c):=⟨rfl,hasDerivAt_const 0 c⟩
lemma D100 (x v : ℂ):D98 (fun t : ℝ=>x+(t : ℂ)*v) (inl x+inr v):=by
  constructor
  · simp
  · have h1:HasDerivAt (fun t : ℝ=>(t : ℂ)) 1 0:=Complex.ofRealCLM.hasDerivAt
    have h2:HasDerivAt (fun t : ℝ=>(t : ℂ)*v) (1*v) 0:=h1.mul_const v;simpa [one_mul] using h2.const_add x
lemma D101 {f g : ℝ → ℂ} {d₁ d₂:DualNumber ℂ} (hf:D98 f d₁) (hg:D98 g d₂):D98 (fun t=>f t+g t) (d₁+d₂):=⟨by simp [hf.1,hg.1],hf.2.add hg.2⟩
lemma D102 {f : ℝ → ℂ} {d:DualNumber ℂ} (hf:D98 f d):D98 (fun t=>-f t) (-d):=⟨by simp [hf.1],hf.2.neg⟩
lemma D103 {f g : ℝ → ℂ} {d₁ d₂:DualNumber ℂ} (hf:D98 f d₁) (hg:D98 g d₂):D98 (fun t=>f t - g t) (d₁ - d₂):=⟨by simp [hf.1,hg.1],hf.2.sub hg.2⟩
lemma D104 {f g : ℝ → ℂ} {d₁ d₂:DualNumber ℂ} (hf:D98 f d₁) (hg:D98 g d₂):D98 (fun t=>f t*g t) (d₁*d₂):=by
  constructor
  · simp [hf.1,hg.1]
  · have h:HasDerivAt (fun t=>f t*g t) (d₁.snd*g 0+f 0*d₂.snd) 0:=hf.2.mul hg.2
    rw [hf.1,hg.1] at h;refine h.congr_deriv ?_;rw [DualNumber.snd_mul];ring
lemma D105 {ι : Type*} (s:Finset ι) {f : ι → ℝ → ℂ} {d : ι → DualNumber ℂ} (h:∀ i ∈ s,D98 (f i) (d i)):D98 (fun t=>∑ i ∈ s,f i t) (∑ i ∈ s,d i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using D99 0
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha];exact D101 (h a (Finset.mem_insert_self a s)) (ih fun i hi=>h i (Finset.mem_insert_of_mem hi))
lemma D106 {p q : ℝ → ℂ[X]} {pd qd:(DualNumber ℂ)[X]} (hp:∀ k,D98 (fun t=>(p t).coeff k) (pd.coeff k)) (hq:∀ k,D98 (fun t=>(q t).coeff k) (qd.coeff k)) (k : ℕ):D98 (fun t=>(p t*q t).coeff k) ((pd*qd).coeff k):=by simp_rw [coeff_mul];exact D105 _ fun ij _=>D104 (hp ij.1) (hq ij.2)
lemma D107 {ι : Type*} (s:Finset ι) {p : ι → ℝ → ℂ[X]}
    {pd : ι → (DualNumber ℂ)[X]}
    (hp:∀ i ∈ s,∀ k,D98 (fun t=>(p i t).coeff k) ((pd i).coeff k)) :
    ∀ k,D98 (fun t=>(∏ i ∈ s,p i t).coeff k) ((∏ i ∈ s,pd i).coeff k):=by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k;simp only [Finset.prod_empty,coeff_one]
    split_ifs <;> [exact D99 1;exact D99 0]
  | insert a s ha ih =>
    intro k;simp_rw [Finset.prod_insert ha];exact D106 (hp a (Finset.mem_insert_self a s)) (ih fun i hi=>hp i (Finset.mem_insert_of_mem hi)) k
lemma D108 {m : ℕ} {M : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {Md:Matrix (Fin m) (Fin m) (DualNumber ℂ)}
    (hM:∀ i j,D98 (fun t=>M t i j) (Md i j)) (k : ℕ) :
    D98 (fun t=>(M t).charpoly.coeff k) ((Md.charpoly).coeff k):=by
  have hL:(fun t=>(M t).charpoly.coeff k)=fun t=>∑ σ : Equiv.Perm (Fin m),((Equiv.Perm.sign σ : ℤ) : ℂ)*(∏ i:Fin m,(charmatrix (M t)) (σ i) i).coeff k:=(by ext t;rw [Matrix.charpoly,Matrix.det_apply,finsetSum_coeff];apply Finset.sum_congr rfl;intro σ _;rw [Units.smul_def,coeff_smul,zsmul_eq_mul])
  have hR:(Md.charpoly).coeff k=∑ σ : Equiv.Perm (Fin m),inl ((Equiv.Perm.sign σ : ℤ) : ℂ)*(∏ i:Fin m,(charmatrix Md) (σ i) i).coeff k:=by
    rw [Matrix.charpoly,Matrix.det_apply,finsetSum_coeff];apply Finset.sum_congr rfl;intro σ _;rw [Units.smul_def,coeff_smul,zsmul_eq_mul];have h0:((Equiv.Perm.sign σ : ℤ):DualNumber ℂ)=inl ((Equiv.Perm.sign σ : ℤ) : ℂ):=(by rw [← map_intCast (inlHom ℂ ℂ)];rfl);rw [h0]
  rw [hL,hR];refine D105 Finset.univ fun σ _=>D104 (D99 _) ?_;refine D107 Finset.univ (fun i _ r=>?_) k
  by_cases h : σ i=i
  · have h1:(fun t=>(charmatrix (M t) (σ i) i).coeff r)=fun t=>(X - C (M t (σ i) i)).coeff r:=by ext t;simp [charmatrix,h]
    have h2:(charmatrix Md (σ i) i).coeff r=(X - C (Md (σ i) i)).coeff r:=(by simp [charmatrix,h]);rw [h1,h2];simp_rw [coeff_sub,coeff_X,coeff_C];refine D103 ?_ ?_
    · split_ifs <;> [exact D99 1;exact D99 0]
    · split_ifs <;> [exact hM (σ i) i;exact D99 0]
  · have h1:(fun t=>(charmatrix (M t) (σ i) i).coeff r)=fun t=>(-C (M t (σ i) i)).coeff r:=by ext t;simp [charmatrix,h]
    have h2:(charmatrix Md (σ i) i).coeff r=(-C (Md (σ i) i)).coeff r:=(by simp [charmatrix,h]);rw [h1,h2];simp_rw [coeff_neg,coeff_C];exact D102 (by split_ifs <;> [exact hM (σ i) i;exact D99 0])
lemma D109 {m : ℕ} {A B : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {Ad Bd:Matrix (Fin m) (Fin m) (DualNumber ℂ)}
    (hA:∀ i j,D98 (fun t=>A t i j) (Ad i j))
    (hB:∀ i j,D98 (fun t=>B t i j) (Bd i j)) :
    ∀ i j,D98 (fun t=>(A t*B t) i j) ((Ad*Bd) i j):=by
  intro i j;simp_rw [Matrix.mul_apply];exact D105 Finset.univ fun k _=>D104 (hA i k) (hB k j)
lemma D110 {m : ℕ} {A : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {Ad:Matrix (Fin m) (Fin m) (DualNumber ℂ)}
    (hA:∀ i j,D98 (fun t=>A t i j) (Ad i j)) :
    ∀ (d : ℕ) (i j:Fin m),D98 (fun t=>(A t^d) i j) ((Ad^d) i j):=by
  intro d
  induction d with
  | zero =>
    intro i j;simp only [pow_zero,Matrix.one_apply]
    split_ifs <;> [exact D99 1;exact D99 0]
  | succ d ih =>
    intro i j;simp_rw [pow_succ];exact D109 ih hA i j
lemma D111 {m N : ℕ} {A : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {Ad:Matrix (Fin m) (Fin m) (DualNumber ℂ)}
    {p : ℝ → ℂ[X]} {pd:(DualNumber ℂ)[X]}
    (hA:∀ i j,D98 (fun t=>A t i j) (Ad i j))
    (hp:∀ k,D98 (fun t=>(p t).coeff k) (pd.coeff k))
    (hdeg:∀ t,(p t).natDegree ≤ N) (hdegd:pd.natDegree ≤ N) :
    ∀ i j,D98 (fun t=>(aeval (A t) (p t)) i j) ((aeval Ad pd) i j):=by
  intro i j
  have h0:∀ t,(aeval (A t) (p t)) i j=∑ k ∈ Finset.range (N+1),(p t).coeff k*(A t^k) i j:=by
    intro t
    have h1:p t=∑ k ∈ Finset.range (N+1),C ((p t).coeff k)*X^k:=by
      apply Polynomial.ext;intro r;rw [finsetSum_coeff];simp_rw [coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
      by_cases hr:r < N+1
      · rw [Finset.sum_eq_single r];· simp
        · intro b _ hb;simp [Ne.symm hb]
        · intro h;exact absurd (Finset.mem_range.mpr hr) h
      · rw [Finset.sum_eq_zero]
        · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg t) (by omega))
        · intro b hb;simp [show r ≠ b by have:=Finset.mem_range.mp hb;omega]
    have h2:=congr_arg (fun q=>(aeval (A t) q) i j) h1;rw [h2];simp only [map_sum,map_mul,aeval_C,map_pow,aeval_X,Matrix.sum_apply,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,Matrix.smul_apply,smul_eq_mul]
  have h3:(aeval Ad pd) i j=∑ k ∈ Finset.range (N+1),pd.coeff k*(Ad^k) i j:=by
    have h1:pd=∑ k ∈ Finset.range (N+1),C (pd.coeff k)*X^k:=by
      apply Polynomial.ext;intro r;rw [finsetSum_coeff];simp_rw [coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
      by_cases hr:r < N+1
      · rw [Finset.sum_eq_single r];· simp
        · intro b _ hb;simp [Ne.symm hb]
        · intro h;exact absurd (Finset.mem_range.mpr hr) h
      · rw [Finset.sum_eq_zero]
        · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegd (by omega))
        · intro b hb;simp [show r ≠ b by have:=Finset.mem_range.mp hb;omega]
    have h2:=congr_arg (fun q=>(aeval Ad q) i j) h1;rw [h2];simp only [map_sum,map_mul,aeval_C,map_pow,aeval_X,Matrix.sum_apply,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,Matrix.smul_apply,smul_eq_mul]
  simp_rw [h0,h3]
  exact D105 (Finset.range (N+1)) fun k _ =>
    D104 (hp k) (D110 hA k i j)
lemma D112 (q : ℂ[X]) (x y : ℂ):(q.map (inlHom ℂ ℂ)).eval (inl x+inr y)=inl (q.eval x)+inr (y*q.derivative.eval x):=by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [Polynomial.map_add,eval_add,derivative_add,ih₁,ih₂];ext <;> simp [mul_add]
  | monomial k a =>
    simp only [Polynomial.map_monomial,eval_monomial,derivative_monomial,inlHom_apply]
    have h0:∀ k : ℕ,(inl x+inr y:DualNumber ℂ)^k=inl (x^k)+inr ((k : ℂ)*x^(k - 1)*y):=by
      intro k
      induction k with
      | zero=>simp
      | succ k ih =>
        rw [pow_succ,ih]
        ext
        · simp [pow_succ]
        · simp only [DualNumber.snd_mul,fst_add,fst_inl,fst_inr,add_zero,snd_add,snd_inl,snd_inr,zero_add]
          cases k with
          | zero=>simp
          | succ k =>
            simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ];ring
    rw [h0 k]
    ext
    · simp
    · simp only [DualNumber.snd_mul,fst_inl,snd_inl,fst_add,fst_inr,add_zero,snd_add,snd_inr,zero_add,zero_mul]
      cases k with
      | zero=>simp
      | succ k =>
        simp only [Nat.add_sub_cancel];ring
lemma D113 (q : ℂ[X]) (x y : ℂ):(C (eps:DualNumber ℂ)*q.map (inlHom ℂ ℂ)).eval (inl x+inr y)=inr (q.eval x):=by
  rw [eval_mul,eval_C,D112]
  ext
  · simp
  · simp
lemma D114 {m : ℕ} (c:Fin m → ℂ):∃ N : ℕ,∀ k ≥ N,Function.Injective (fun i:Fin m =>
        c i+((1 / ((k+1 : ℕ) : ℝ) : ℝ) : ℂ)*((i : ℂ) - ((m - 1 : ℕ) : ℂ) / 2)):=by
  let bad:Set ℕ:={k : ℕ | ∃ i j:Fin m,i ≠ j ∧ c i+((1 / ((k+1 : ℕ) : ℝ) : ℝ) : ℂ)*((i : ℂ) - ((m - 1 : ℕ) : ℂ) / 2)=c j+((1 / ((k+1 : ℕ) : ℝ) : ℝ) : ℂ)*((j : ℂ) - ((m - 1 : ℕ) : ℂ) / 2)}
  have hfin:bad.Finite:=by
    have h0:bad ⊆ ⋃ p ∈ (Finset.univ.offDiag:Finset (Fin m × Fin m)),
        {k : ℕ | c p.1+((1 / ((k+1 : ℕ) : ℝ) : ℝ) : ℂ)*((p.1 : ℂ) - ((m - 1 : ℕ) : ℂ) / 2)=c p.2+((1 / ((k+1 : ℕ) : ℝ) : ℝ) : ℂ)*((p.2 : ℂ) - ((m - 1 : ℕ) : ℂ) / 2)}:=by
      intro k hk
      rcases hk with ⟨i,j,h5,heq⟩
      exact Set.mem_biUnion (x:=(i,j)) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ i,Finset.mem_univ j,h5⟩) heq
    refine Set.Finite.subset ?_ h0;refine Set.Finite.biUnion (Finset.finite_toSet _) fun p hp=>?_;have h5:p.1 ≠ p.2:=(Finset.mem_offDiag.mp hp).2.2;have h6:((p.1 : ℂ) - (p.2 : ℂ)) ≠ 0:=(by intro h;have h1:(p.1 : ℂ)=(p.2 : ℂ):=sub_eq_zero.mp h;exact h5 (Fin.ext (Nat.cast_injective h1)));refine Set.Subsingleton.finite fun k₁ hk₁ k₂ hk₂=>?_;dsimp only [Set.mem_ofPred_eq] at hk₁ hk₂;have h1:(((1 / ((k₁+1 : ℕ) : ℝ) : ℝ) : ℂ) - ((1 / ((k₂+1 : ℕ) : ℝ) : ℝ) : ℂ))*((p.1 : ℂ) - (p.2 : ℂ))=0:=(by linear_combination hk₁ - hk₂);have h2:((1 / ((k₁+1 : ℕ) : ℝ) : ℝ) : ℂ)=((1 / ((k₂+1 : ℕ) : ℝ) : ℝ) : ℂ):=sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right h6);have h3:(1 : ℝ) / ((k₁+1 : ℕ) : ℝ)=1 / ((k₂+1 : ℕ) : ℝ):=Complex.ofReal_injective h2;have h4:((k₁+1 : ℕ) : ℝ)=((k₂+1 : ℕ) : ℝ):=(by have:=congr_arg Inv.inv h3;simpa using this);exact Nat.succ_injective (Nat.cast_injective h4)
  obtain ⟨N,hN⟩:=hfin.bddAbove;refine ⟨N+1,fun k hk i j h5=>?_⟩
  by_contra hne
  have h7:k ∈ bad:=⟨i,j,hne,h5⟩;have h8:=hN h7;omega
lemma D115 {R:Type*} [CommMonoid R] (L:List R):L.prod=∏ i:Fin L.length,L[i]:=by
  induction L with
  | nil=>simp
  | cons a L ih =>
    rw [List.prod_cons,ih]
    symm
    exact Fin.prod_univ_succ (fun i:Fin (L.length+1)=>(a :: L)[i])
lemma D116 {m : ℕ} {g : ℂ[X]} (hg_monic:g.Monic) (hg_deg:g.natDegree=m):∃ c:Fin m → ℂ,g=∏ i:Fin m,(X - C (c i)):=by
  have hsp:g.Splits:=IsAlgClosed.splits g
  have h0:g.roots.card=m:=by rw [← hg_deg];exact hsp.natDegree_eq_card_roots.symm
  let L:=g.roots.toList
  have hlen:L.length=m:=by rw [Multiset.length_toList,h0]
  refine ⟨fun i=>L[i.cast hlen.symm],?_⟩;have h1:=hsp.eq_prod_roots_of_monic hg_monic
  conv_lhs=>rw [h1]
  have h2:g.roots=Multiset.ofList L:=(Multiset.coe_toList g.roots).symm
  conv_lhs=>rw [h2]
  rw [Multiset.map_coe,Multiset.prod_coe,D115];refine Finset.prod_equiv (finCongr (by simp [hlen])) (by simp) fun i _=>?_;simp
lemma D117 {n : ℕ} (_hn:2 ≤ n) {p : ℂ[X]} (_hm:p.Monic) (_hd:p.natDegree=n)
    {c:Fin (n - 1) → ℂ} (hg:monicDeriv n p=∏ i:Fin (n - 1),(X - C (c i))) :
    D83 n p=∏ i:Fin (n - 1),(X - C (p.eval (c i))):=by
  obtain ⟨N,hN⟩:=D114 c
  let h2 : ℕ → Fin (n - 1) → ℂ:=fun k i =>
    c i+((1 / ((k+1 : ℕ) : ℝ) : ℝ) : ℂ)*((i : ℂ) - ((n - 1 - 1 : ℕ) : ℂ) / 2)
  let h3 : ℕ → ℂ[X]:=fun k=>∏ i:Fin (n - 1),(X - C (h2 k i))
  have h4:∀ i:Fin (n - 1),Filter.Tendsto (fun k : ℕ=>h2 k i) Filter.atTop (nhds (c i)):=by
    intro i;have h0:Filter.Tendsto (fun k : ℕ=>(1 : ℝ) / ((k+1 : ℕ) : ℝ)) Filter.atTop (nhds 0):=(by have h:=tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ);simpa [Nat.cast_add,Nat.cast_one] using h);have h1:Filter.Tendsto (fun k : ℕ=>((1 / ((k+1 : ℕ) : ℝ) : ℝ) : ℂ)) Filter.atTop (nhds 0):=(by have h:=(Complex.continuous_ofReal.tendsto 0).comp h0;simpa [Function.comp_def] using h);simpa [h2] using tendsto_const_nhds.add (h1.mul tendsto_const_nhds)
  have h5:∀ k ≥ N,(aeval (companion (n - 1) (h3 k)) p).charpoly=∏ i:Fin (n - 1),(X - C (p.eval (h2 k i))):=by
    intro k hk;have h6:(h3 k).Monic:=monic_prod_of_monic _ _ fun i _=>monic_X_sub_C _;have h7:(h3 k).natDegree=n - 1:=(by rw [natDegree_prod_of_monic _ _ (fun i _=>monic_X_sub_C _)];simp);have h8:∀ i:Fin (n - 1),(h3 k).eval (h2 k i)=0:=(by intro i;rw [eval_prod];exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp));have hV:IsUnit (vandermonde (h2 k)).det:=isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr (hN k hk));exact D82 (h2 k) (h3 k) h6 h7 h8 hV p
  apply Polynomial.ext;intro r
  have hLHS:Filter.Tendsto (fun k=>((aeval (companion (n - 1) (h3 k)) p).charpoly).coeff r)
      Filter.atTop (nhds ((D83 n p).coeff r)):=by
    have hcont:Continuous (fun v:Fin (n - 1) → ℂ =>
        ((aeval (companion (n - 1) (∏ i:Fin (n - 1),(X - C (v i)))) p).charpoly).coeff r):=by
      refine (D87 (m:=n - 1) ?_ r).continuous;refine D90 ?_ (fun _=>contDiff_const) (fun _=>le_rfl);intro i j;simp only [companion,of_apply]
      split_ifs
      · refine (D86 Finset.univ (fun l _ s=>?_) i).neg
        simp_rw [coeff_sub,coeff_X,coeff_C]
        exact contDiff_const.sub
          (by split_ifs <;> [exact contDiff_apply ℂ ℂ l;exact contDiff_const])
      · exact contDiff_const
      · exact contDiff_const
    have h9:Filter.Tendsto h2 Filter.atTop (nhds c):=tendsto_pi_nhds.mpr h4;have h10:=(hcont.tendsto c).comp h9;have h11:((aeval (companion (n - 1) (∏ i:Fin (n - 1),(X - C (c i)))) p).charpoly).coeff r=(D83 n p).coeff r:=(by unfold D83;rw [← hg])
    rwa [h11] at h10
  have h12:Filter.Tendsto (fun k=>(∏ i:Fin (n - 1),(X - C (p.eval (h2 k i)))).coeff r)
      Filter.atTop (nhds ((∏ i:Fin (n - 1),(X - C (p.eval (c i)))).coeff r)):=by
    have h13:∀ q : ℂ[X],ContDiff ℂ 2 (fun z : ℂ=>q.eval z):=by
      intro q
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂=>simp_rw [eval_add];exact ih₁.add ih₂
      | monomial k a=>simp_rw [eval_monomial];exact contDiff_const.mul (contDiff_id.pow k)
    have hcont:Continuous (fun v:Fin (n - 1) → ℂ =>
        (∏ i:Fin (n - 1),(X - C (p.eval (v i)))).coeff r):=by
      refine (D86 Finset.univ (fun l _ s=>?_) r).continuous;simp_rw [coeff_sub,coeff_X,coeff_C];refine contDiff_const.sub ?_
      split_ifs
      · exact (h13 p).comp (contDiff_apply ℂ ℂ l)
      · exact contDiff_const
    exact (hcont.tendsto c).comp (tendsto_pi_nhds.mpr h4)
  have hLHS':Filter.Tendsto (fun k=>(∏ i:Fin (n - 1),(X - C (p.eval (h2 k i)))).coeff r)
      Filter.atTop (nhds ((D83 n p).coeff r)):=by
    refine hLHS.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N] with k hk
    rw [h5 k hk]
  exact tendsto_nhds_unique hLHS' h12
noncomputable def D118 (m : ℕ) (P : ℂ[X]) : ℂ[X]:=-(X^2*derivative P)+(C (m : ℂ)*X - C (P.coeff (m - 1)))*P
lemma D119 {ι : Type*} (s:Finset ι) (v : ι → ℂ) (hs:1 ≤ s.card):(∏ i ∈ s,(X - C (v i))).coeff (s.card - 1)=-∑ i ∈ s,v i:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp at hs
  | insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha,Finset.card_insert_of_notMem ha];simp only [Nat.add_sub_cancel]
    by_cases h0:s=∅
    · subst h0
      simp
    · have h1:1 ≤ s.card:=Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
      have hmon:(∏ i ∈ s,(X - C (v i))).Monic:=monic_prod_of_monic _ _ fun i _=>monic_X_sub_C _;have h2:(∏ i ∈ s,(X - C (v i))).natDegree=s.card:=(by rw [natDegree_prod_of_monic _ _ (fun i _=>monic_X_sub_C _)];simp)
      rw [sub_mul,coeff_sub,coeff_C_mul]
      have hX:(X*∏ i ∈ s,(X - C (v i))).coeff s.card=(∏ i ∈ s,(X - C (v i))).coeff (s.card - 1):=by
        conv_lhs=>rw [show s.card=(s.card - 1)+1 by omega]
        rw [coeff_X_mul]
      have h3:(∏ i ∈ s,(X - C (v i))).coeff s.card=1:=(by rw [← h2];exact hmon.coeff_natDegree);rw [hX,ih h1,h3,mul_one];ring
lemma D120 {ι : Type*} (s:Finset ι) (v : ι → ℂ):∏ i ∈ s,(X - C (inl (v i)+inr ((v i)^2)))=(∏ i ∈ s,(X - C (v i))).map (inlHom ℂ ℂ)+C (eps:DualNumber ℂ)*(-(X^2*derivative (∏ i ∈ s,(X - C (v i))))+(C (s.card : ℂ)*X+C (∑ i ∈ s,v i))*(∏ i ∈ s,(X - C (v i)))).map
            (inlHom ℂ ℂ):=by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.prod_insert ha,Finset.sum_insert ha,Finset.card_insert_of_notMem ha,ih]
    set P : ℂ[X]:=∏ i ∈ s,(X - C (v i))
    set S : ℂ:=∑ i ∈ s,v i
    set R : ℂ[X]:=-(X^2*derivative P)+(C (s.card : ℂ)*X+C S)*P
    have h0:X - C (inl (v a)+inr ((v a)^2))=(X - C (v a)).map (inlHom ℂ ℂ) - C (eps:DualNumber ℂ)*(C ((v a)^2)).map (inlHom ℂ ℂ):=by
      simp only [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,inlHom_apply,C_add,← C_mul];have h5:inr ((v a)^2)=(eps:DualNumber ℂ)*inl ((v a)^2):=(by ext <;> simp);rw [h5];ring
    have h6:(C (eps:DualNumber ℂ))*C (eps:DualNumber ℂ)=0:=by
      rw [← C_mul]
      have:(eps:DualNumber ℂ)*eps=0:=by ext <;> simp
      rw [this,map_zero]
    rw [h0]
    set A:(DualNumber ℂ)[X]:=(X - C (v a)).map (inlHom ℂ ℂ)
    set B:(DualNumber ℂ)[X]:=(C ((v a)^2)).map (inlHom ℂ ℂ)
    set E:(DualNumber ℂ)[X]:=C (eps:DualNumber ℂ)
    set P':(DualNumber ℂ)[X]:=P.map (inlHom ℂ ℂ)
    set R':(DualNumber ℂ)[X]:=R.map (inlHom ℂ ℂ)
    have h7:(A - E*B)*(P'+E*R')=((X - C (v a))*P).map (inlHom ℂ ℂ)+E*((X - C (v a))*R - C ((v a)^2)*P).map (inlHom ℂ ℂ):=by
      have h1:(A - E*B)*(P'+E*R')=A*P'+E*(A*R' - B*P') - (E*E)*(B*R'):=by
        rw [sub_mul,mul_add,mul_add,mul_sub];have h2:E*B*(E*R')=(E*E)*(B*R'):=(by rw [mul_assoc,mul_left_comm B E,← mul_assoc])
        have h3:A*(E*R')=E*(A*R'):=by rw [← mul_assoc,mul_comm A E,mul_assoc]
        have h4:E*B*P'=E*(B*P'):=by rw [mul_assoc]
        rw [h2,h3,h4]
        abel
      rw [h1,h6,zero_mul,sub_zero];simp only [A,B,P',R',Polynomial.map_mul,Polynomial.map_sub]
    rw [h7];congr 2;apply congr_arg (Polynomial.map (inlHom ℂ ℂ));have h8:derivative ((X - C (v a))*P)=P+(X - C (v a))*derivative P:=(by rw [derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul]);rw [h8];simp only [R,Nat.cast_add,Nat.cast_one,map_add,map_one,map_pow];ring
lemma D121 {n : ℕ} (hn:2 ≤ n) (a:Fin (n - 1) → ℂ)
    {c:Fin (n - 1) → ℂ} (hc_inj:Function.Injective c)
    (hg:monicDeriv n (polyOf a)=∏ i:Fin (n - 1),(X - C (c i))) :
    let p:=polyOf a;let R:=p^2 % derivative p;let pd:(DualNumber ℂ)[X]:=p.map (inlHom ℂ ℂ)+C eps*R.map (inlHom ℂ ℂ);let gd:(DualNumber ℂ)[X]:=(monicDeriv n p).map (inlHom ℂ ℂ)+C eps*(monicDeriv n R).map (inlHom ℂ ℂ)
    ∀ k : ℕ,(((aeval (companion (n - 1) gd) pd).charpoly).coeff k).snd=(D118 (n - 1) (critPoly a)).coeff k:=by
  intro p R pd gd k
  set g:=monicDeriv n p
  have hg_mon:g.Monic:=D71 hn (D64 hn a) (D63 hn a);have h0:g.natDegree=n - 1:=D72 hn (D64 hn a) (D63 hn a);have h3:R=p^2 %ₘ g:=(by dsimp only [R,g,p];rw [Polynomial.mod_def,← D70 hn (D64 hn a) (D63 hn a)])
  have h4:R.natDegree < n - 1:=by
    rw [h3]
    by_cases h5:p^2 %ₘ g=0
    · rw [h5,natDegree_zero];omega
    · have h6:(p^2 %ₘ g).degree < g.degree:=degree_modByMonic_lt (p^2) hg_mon
      rw [← h0];exact (natDegree_lt_iff_degree_lt h5).mpr (by rwa [← degree_eq_natDegree hg_mon.ne_zero])
  have h7:(monicDeriv n R).natDegree < n - 1:=by
    have h1:(monicDeriv n R).natDegree ≤ (derivative R).natDegree:=(by rw [monicDeriv];exact natDegree_C_mul_le _ _);have h2:(derivative R).natDegree ≤ R.natDegree - 1:=natDegree_derivative_le R;omega
  have h8:Function.Injective (inlHom ℂ ℂ):=TrivSqZeroExt.inl_injective
  have h9:gd.Monic:=by
    have hgm:(g.map (inlHom ℂ ℂ)).natDegree=n - 1:=(by rw [natDegree_map_eq_of_injective h8 _,h0])
    have h6:(C (eps:DualNumber ℂ)*(monicDeriv n R).map (inlHom ℂ ℂ)).natDegree < (g.map (inlHom ℂ ℂ)).natDegree:=by
      rw [hgm]
      calc (C (eps:DualNumber ℂ)*(monicDeriv n R).map (inlHom ℂ ℂ)).natDegree
          ≤ ((monicDeriv n R).map (inlHom ℂ ℂ)).natDegree:=natDegree_C_mul_le _ _
        _ = (monicDeriv n R).natDegree:=natDegree_map_eq_of_injective h8 _
        _ < n - 1:=h7
    exact (hg_mon.map (inlHom ℂ ℂ)).add_of_left (degree_lt_degree h6)
  have h11:gd.natDegree=n - 1:=by
    have hgm:(g.map (inlHom ℂ ℂ)).natDegree=n - 1:=(by rw [natDegree_map_eq_of_injective h8 _,h0])
    have h6:(C (eps:DualNumber ℂ)*(monicDeriv n R).map (inlHom ℂ ℂ)).natDegree < (g.map (inlHom ℂ ℂ)).natDegree:=by
      rw [hgm]
      calc (C (eps:DualNumber ℂ)*(monicDeriv n R).map (inlHom ℂ ℂ)).natDegree
          ≤ ((monicDeriv n R).map (inlHom ℂ ℂ)).natDegree:=natDegree_C_mul_le _ _
        _ = (monicDeriv n R).natDegree:=natDegree_map_eq_of_injective h8 _
        _ < n - 1:=h7
    dsimp only [gd];rw [natDegree_add_eq_left_of_natDegree_lt h6,hgm]
  have h12:∀ i:Fin (n - 1),g.eval (c i)=0:=(by intro i;rw [show g=∏ j:Fin (n - 1),(X - C (c j)) from hg,eval_prod];exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp))
  have h13:∀ i:Fin (n - 1),g.derivative.eval (c i) ≠ 0:=by
    intro i;rw [show g=∏ j:Fin (n - 1),(X - C (c j)) from hg,derivative_prod_finset,eval_finsetSum];rw [Finset.sum_eq_single i]
    · simp only [derivative_sub,derivative_X,derivative_C,sub_zero,mul_one,eval_prod]
      rw [Finset.prod_ne_zero_iff];intro j hj;have hji:j ≠ i:=(Finset.mem_erase.mp hj).1;simp only [eval_sub,eval_X,eval_C];exact sub_ne_zero.mpr (fun h=>hji (hc_inj h.symm))
    · intro j _ hji
      rw [eval_mul,eval_prod];have h14:i ∈ Finset.univ.erase j:=Finset.mem_erase.mpr ⟨hji.symm,Finset.mem_univ i⟩;have hz:∏ l ∈ Finset.univ.erase j,(X - C (c l)).eval (c i)=0:=Finset.prod_eq_zero h14 (by simp);rw [hz,zero_mul]
    · intro h;exact absurd (Finset.mem_univ i) h
  let δ : Fin (n - 1) → ℂ:=fun i=>-((monicDeriv n R).eval (c i) / g.derivative.eval (c i));let cd:Fin (n - 1) → DualNumber ℂ:=fun i=>inl (c i)+inr (δ i)
  have h15:∀ i:Fin (n - 1),gd.eval (cd i)=0:=by
    intro i;dsimp only [gd,cd];rw [eval_add,D112,D113,h12 i]
    ext
    · simp
    · simp only [snd_add,snd_inl,snd_inr,zero_add,δ,snd_zero]
      rw [neg_mul,div_mul_cancel₀ _ (h13 i),neg_add_cancel]
  have h16:IsUnit (vandermonde cd).det:=by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    have h17:fst (vandermonde cd).det=(vandermonde c).det:=by
      have h18:(vandermonde cd).map (TrivSqZeroExt.fstHom ℂ ℂ ℂ)=vandermonde c:=(by ext i j;simp only [Matrix.map_apply,vandermonde_apply,map_pow,fstHom_apply,cd,fst_add,fst_inl,fst_inr,add_zero]);rw [← h18];exact AlgHom.map_det (TrivSqZeroExt.fstHom ℂ ℂ ℂ) (vandermonde cd)
    rw [h17];exact isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hc_inj)
  have h19:=D82 cd gd h9 h11 h15 h16 pd
  have h20:∀ i:Fin (n - 1),pd.eval (cd i)=inl (p.eval (c i))+inr ((p.eval (c i))^2):=by
    intro i;dsimp only [pd,cd];rw [eval_add,D112,D113];have h21:p.derivative.eval (c i)=0:=(by have h1:=h12 i;dsimp only [g,monicDeriv] at h1;rw [eval_mul,eval_C] at h1;exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))));have h22:R.eval (c i)=(p.eval (c i))^2:=(by have h23:=modByMonic_add_div (p^2) g;have he:=congr_arg (eval (c i)) h23;rw [eval_add,eval_mul,h12 i,zero_mul,add_zero,eval_pow] at he;rw [h3,he]);rw [h21,mul_zero,h22];ext <;> simp
  simp_rw [h20] at h19;rw [h19,D120];have hcp:critPoly a=∏ i:Fin (n - 1),(X - C (p.eval (c i))):=D117 hn (D64 hn a) (D63 hn a) hg;rw [hcp];have h25:(∏ i:Fin (n - 1),(X - C (p.eval (c i)))).coeff (n - 1 - 1)=-∑ i:Fin (n - 1),p.eval (c i):=(by have:=D119 Finset.univ (fun i:Fin (n - 1)=>p.eval (c i)) (by simp;omega);simpa using this);rw [coeff_add,coeff_map,coeff_C_mul,coeff_map];simp only [inlHom_apply,snd_add,snd_inl,zero_add,DualNumber.snd_mul,fst_eps,snd_eps,zero_mul,one_mul,fst_inl,Finset.card_univ,Fintype.card_fin];simp only [D118,h25,map_neg,sub_neg_eq_add]
lemma D122 {n : ℕ} (hn:2 ≤ n) (a:Fin (n - 1) → ℂ) (k : ℕ):fderiv ℂ (fun x:Fin (n - 1) → ℂ=>(critPoly x).coeff k) a (remCoeffs a)=(D118 (n - 1) (critPoly a)).coeff k:=by
  obtain ⟨c,hc⟩:=D116
    (D71 hn (D64 hn a) (D63 hn a))
    (D72 hn (D64 hn a) (D63 hn a))
  obtain ⟨N,hN⟩:=D114 c
  let h4 : ℕ → Fin (n - 1) → ℂ:=fun j i =>
    c i+((1 / ((j+1 : ℕ) : ℝ) : ℝ) : ℂ)*((i : ℂ) - ((n - 1 - 1 : ℕ) : ℂ) / 2)
  let h5 : ℕ → ℂ[X]:=fun j=>∏ i:Fin (n - 1),(X - C (h4 j i))
  let h6 : ℕ → Fin (n - 1) → ℂ:=fun j r =>
    if (r : ℕ)=0 then a ⟨0,by omega⟩
    else (n : ℂ) / ((r : ℕ) : ℂ)*(h5 j).coeff ((r : ℕ) - 1)
  have h7:∑ i:Fin (n - 1),((i : ℂ) - ((n - 1 - 1 : ℕ) : ℂ) / 2)=0:=by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have h8:(∑ i:Fin (n - 1),(i : ℂ))=((n - 1 : ℕ) : ℂ)*((n - 1 - 1 : ℕ) : ℂ) / 2:=by
      have h:=Finset.sum_range_id (n - 1);have h2:2*(∑ i ∈ Finset.range (n - 1),i)=(n - 1)*(n - 1 - 1):=(by rw [h,Nat.mul_div_cancel' (Nat.even_mul_pred_self (n - 1)).two_dvd])
      have h3:(2 : ℂ)*(∑ i:Fin (n - 1),(i : ℂ))=((n - 1 : ℕ) : ℂ)*((n - 1 - 1 : ℕ) : ℂ):=by
        rw [Fin.sum_univ_eq_sum_range (fun i=>(i : ℂ))]
        have h9:((2*∑ i ∈ Finset.range (n - 1),i : ℕ) : ℂ)=(((n - 1)*(n - 1 - 1) : ℕ) : ℂ) :=
          congr_arg Nat.cast h2
        push_cast at h9;exact h9
      linear_combination h3 / 2
    rw [h8];ring
  have h10:∑ i:Fin (n - 1),c i=0:=(by have h1:=D119 Finset.univ c (by simp;omega);simp only [Finset.card_univ,Fintype.card_fin] at h1;rw [← hc,D73,Nat.sub_add_cancel (by omega:1 ≤ n - 1)] at h1;have h2:(polyOf a).coeff (n - 1)=0:=D65 hn a;rw [h2,zero_mul,mul_zero] at h1;exact neg_eq_zero.mp h1.symm)
  have h11:∀ j,(h5 j).coeff (n - 1 - 1)=0:=by
    intro j;have h1:=D119 Finset.univ (h4 j) (by simp;omega);simp only [Finset.card_univ,Fintype.card_fin] at h1;rw [h1];have h12:∑ i:Fin (n - 1),h4 j i=0:=(by simp only [h4,Finset.sum_add_distrib,← Finset.mul_sum,h10,h7,mul_zero,add_zero]);rw [h12,neg_zero]
  have h13:∀ j,monicDeriv n (polyOf (h6 j))=h5 j:=by
    intro j;have hg_mon:(h5 j).Monic:=monic_prod_of_monic _ _ fun i _=>monic_X_sub_C _;have h14:(h5 j).natDegree=n - 1:=(by rw [natDegree_prod_of_monic _ _ (fun i _=>monic_X_sub_C _)];simp);apply Polynomial.ext;intro r;rw [D73,D62 hn]
    by_cases hr:r+1=n
    · have hrm:r=n - 1:=by omega
      subst hrm
      have h1:(n - 1+1 : ℕ)=n:=by omega
      have hn0:(n : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega);simp only [h1,ite_true,one_mul,inv_mul_cancel₀ hn0];rw [← h14,hg_mon.coeff_natDegree]
    · by_cases hr1:r+1 < n - 1
      · simp only [hr,hr1,dite_true,ite_false,h6]
        have h18:r+1 ≠ 0:=Nat.succ_ne_zero r;simp only [h18,ite_false,Nat.add_sub_cancel];have hn0:(n : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega);have hr0:((r+1 : ℕ) : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr h18;field_simp
      · by_cases h20:r=n - 1 - 1
        · subst h20
          simp only [hr,hr1,dite_false,ite_false,zero_mul,mul_zero];exact (h11 j).symm
        · have hgt:(h5 j).natDegree < r:=by omega
          simp only [hr,hr1,dite_false,ite_false,zero_mul,mul_zero];exact (coeff_eq_zero_of_natDegree_lt hgt).symm
  have h22:∀ i:Fin (n - 1),Filter.Tendsto (fun j : ℕ=>h4 j i) Filter.atTop (nhds (c i)):=by
    intro i;have h0:Filter.Tendsto (fun j : ℕ=>(1 : ℝ) / ((j+1 : ℕ) : ℝ)) Filter.atTop (nhds 0):=(by have h:=tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ);simpa [Nat.cast_add,Nat.cast_one] using h);have h1:Filter.Tendsto (fun j : ℕ=>((1 / ((j+1 : ℕ) : ℝ) : ℝ) : ℂ)) Filter.atTop (nhds 0):=(by have h:=(Complex.continuous_ofReal.tendsto 0).comp h0;simpa [Function.comp_def] using h);simpa [h4] using tendsto_const_nhds.add (h1.mul tendsto_const_nhds)
  have h23:∀ r : ℕ,Filter.Tendsto (fun j : ℕ=>(h5 j).coeff r) Filter.atTop
      (nhds ((monicDeriv n (polyOf a)).coeff r)):=by
    intro r
    have hcont:Continuous (fun v:Fin (n - 1) → ℂ=>(∏ i:Fin (n - 1),(X - C (v i))).coeff r):=by
      refine (D86 Finset.univ (fun l _ s=>?_) r).continuous;simp_rw [coeff_sub,coeff_X,coeff_C]
      exact contDiff_const.sub
        (by split_ifs <;> [exact contDiff_apply ℂ ℂ l;exact contDiff_const])
    have h24:=(hcont.tendsto c).comp (tendsto_pi_nhds.mpr h22)
    rwa [← hc] at h24
  have h25:Filter.Tendsto h6 Filter.atTop (nhds a):=by
    rw [tendsto_pi_nhds];intro r
    by_cases hr0:(r : ℕ)=0
    · have hr':r=⟨0,by omega⟩:=Fin.ext hr0
      rw [hr'];simp only [h6,ite_true];exact tendsto_const_nhds
    · simp only [h6,hr0,ite_false]
      have h24:=(tendsto_const_nhds (x:=(n : ℂ) / ((r : ℕ) : ℂ))).mul (h23 ((r : ℕ) - 1))
      have h26:(n : ℂ) / ((r : ℕ) : ℂ)*(monicDeriv n (polyOf a)).coeff ((r : ℕ) - 1)=a r:=by
        rw [D73,Nat.sub_add_cancel (by omega:1 ≤ (r : ℕ)),D62 hn]
        have h1:(r : ℕ) ≠ n:=by omega
        simp only [h1,ite_false,r.isLt,dite_true,Fin.eta];have hn0:(n : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega);have hr0':((r : ℕ) : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr hr0;field_simp
      rwa [h26] at h24
  have h27:∀ b:Fin (n - 1) → ℂ,
      let pb:=polyOf b;let Rb:=pb^2 % derivative pb;let pbd:(DualNumber ℂ)[X]:=pb.map (inlHom ℂ ℂ)+C eps*Rb.map (inlHom ℂ ℂ);let gbd:(DualNumber ℂ)[X]:=(monicDeriv n pb).map (inlHom ℂ ℂ)+C eps*(monicDeriv n Rb).map (inlHom ℂ ℂ)
      (((aeval (companion (n - 1) gbd) pbd).charpoly).coeff k).snd=fderiv ℂ (fun x:Fin (n - 1) → ℂ=>(critPoly x).coeff k) b (remCoeffs b):=by
    intro b pb Rb pbd gbd;have h28:Function.Injective (inlHom ℂ ℂ):=TrivSqZeroExt.inl_injective
    have h29:Rb.natDegree < n - 1:=by
      have h30:Rb=pb^2 %ₘ monicDeriv n pb:=(by dsimp only [Rb,pb];rw [Polynomial.mod_def,← D70 hn (D64 hn b) (D63 hn b)]);rw [h30]
      by_cases h31:pb^2 %ₘ monicDeriv n pb=0
      · rw [h31,natDegree_zero];omega
      · have hmon:=D71 hn (D64 hn b) (D63 hn b)
        have h32:=D72 hn (D64 hn b) (D63 hn b);have hlt:(pb^2 %ₘ monicDeriv n pb).degree < (monicDeriv n pb).degree:=degree_modByMonic_lt (pb^2) hmon;rw [← h32];exact (natDegree_lt_iff_degree_lt h31).mpr (by rwa [← degree_eq_natDegree hmon.ne_zero])
    have h34:∀ r : ℕ,Rb.coeff r=if h:r < n - 1 then remCoeffs b ⟨r,h⟩ else 0:=by
      intro r
      split_ifs with h
      · rfl
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
    have h35:∀ r : ℕ,D98 (fun t : ℝ=>(polyOf (b+(t : ℂ) • remCoeffs b)).coeff r) (pbd.coeff r):=by
      intro r;dsimp only [pbd,pb];rw [coeff_add,coeff_map,coeff_C_mul,coeff_map,inlHom_apply,h34,D62 hn];simp_rw [D62 hn]
      by_cases h1:r=n
      · have h2':¬ n < n - 1:=by omega
        simp only [h1,ite_true,h2',dite_false,map_zero,mul_zero,add_zero];exact D99 1
      · by_cases h2:r < n - 1
        · simp only [h1,ite_false,h2,dite_true,Pi.add_apply,Pi.smul_apply,smul_eq_mul,inlHom_apply]
          have heq:inl (b ⟨r,h2⟩)+eps*inl (remCoeffs b ⟨r,h2⟩)=inl (b ⟨r,h2⟩)+inr (remCoeffs b ⟨r,h2⟩):=(by ext <;> simp);rw [heq];exact D100 (b ⟨r,h2⟩) (remCoeffs b ⟨r,h2⟩)
        · simp only [h1,ite_false,h2,dite_false,map_zero,mul_zero,add_zero]
          exact D99 0
    have h37:∀ i j:Fin (n - 1),D98 (fun t : ℝ=>companion (n - 1) (monicDeriv n (polyOf (b+(t : ℂ) • remCoeffs b))) i j) (companion (n - 1) gbd i j):=by
      intro i j;simp only [companion,of_apply]
      split_ifs
      · refine D102 ?_
        dsimp only [gbd,pb];rw [coeff_add,coeff_map,coeff_C_mul,coeff_map];simp_rw [D73];have h38:=D104 (D99 (n : ℂ)⁻¹) (D104 (h35 ((i : ℕ)+1)) (D99 (((i : ℕ)+1 : ℕ) : ℂ)));have heq:inl (n : ℂ)⁻¹*(pbd.coeff ((i : ℕ)+1)*inl (((i : ℕ)+1 : ℕ) : ℂ))=inlHom ℂ ℂ ((n : ℂ)⁻¹*((polyOf b).coeff ((i : ℕ)+1)*(((i : ℕ)+1 : ℕ) : ℂ)))+eps*inlHom ℂ ℂ ((n : ℂ)⁻¹*(Rb.coeff ((i : ℕ)+1)*(((i : ℕ)+1 : ℕ) : ℂ))):=(by dsimp only [pbd,pb];rw [coeff_add,coeff_map,coeff_C_mul,coeff_map];ext <;> simp [inlHom_apply])
        rwa [heq] at h38
      · exact D99 1
      · exact D99 0
    have h39:pbd.natDegree ≤ n:=by
      calc pbd.natDegree
          ≤ max (pb.map (inlHom ℂ ℂ)).natDegree
              (C (eps:DualNumber ℂ)*Rb.map (inlHom ℂ ℂ)).natDegree:=natDegree_add_le _ _
        _ ≤ n:=by
            apply max_le
            · rw [natDegree_map_eq_of_injective h28 _,D63 hn b]
            · calc (C (eps:DualNumber ℂ)*Rb.map (inlHom ℂ ℂ)).natDegree
                  ≤ (Rb.map (inlHom ℂ ℂ)).natDegree:=natDegree_C_mul_le _ _
                _ = Rb.natDegree:=natDegree_map_eq_of_injective h28 _
                _ ≤ n:=by omega
    have hlift_cp:=D108
      (D111 h37 h35 (fun t=>le_of_eq (D63 hn _)) h39) k
    have hderiv_line:HasDerivAt (fun t : ℝ=>(critPoly (b+(t : ℂ) • remCoeffs b)).coeff k) (((aeval (companion (n - 1) gbd) pbd).charpoly).coeff k).snd 0:=hlift_cp.2
    have h40:HasDerivAt (fun t : ℝ=>(critPoly (b+(t : ℂ) • remCoeffs b)).coeff k) (fderiv ℂ (fun x:Fin (n - 1) → ℂ=>(critPoly x).coeff k) b (remCoeffs b)) 0:=by
      have hfd:=((D94 hn k b).hasFDerivAt).restrictScalars ℝ;have h41:HasDerivAt (fun t : ℝ=>b+(t : ℂ) • remCoeffs b) (remCoeffs b) 0:=(by have h1:HasDerivAt (fun t : ℝ=>(t : ℂ)) 1 0:=Complex.ofRealCLM.hasDerivAt;have h2:HasDerivAt (fun t : ℝ=>(t : ℂ) • remCoeffs b) ((1 : ℂ) • remCoeffs b) 0:=h1.smul_const (remCoeffs b);simpa [one_smul] using h2.const_add b)
      have hb0:b+((0 : ℝ) : ℂ) • remCoeffs b=b:=by simp
      rw [← hb0] at hfd;have h43:=hfd.comp_hasDerivAt 0 h41;rw [hb0] at h43;exact h43
    exact hderiv_line.unique h40
  have hcont_LHS:Continuous (fun b:Fin (n - 1) → ℂ =>
      fderiv ℂ (fun x:Fin (n - 1) → ℂ=>(critPoly x).coeff k) b (remCoeffs b)):=by
    have hdiff_cp:ContDiff ℂ 1 (fun x:Fin (n - 1) → ℂ=>(critPoly x).coeff k):=(D93 hn k).of_le (by norm_num)
    have h44:Continuous (fun b:Fin (n - 1) → ℂ =>
        fderiv ℂ (fun x:Fin (n - 1) → ℂ=>(critPoly x).coeff k) b) :=
      hdiff_cp.continuous_fderiv (by simp)
    exact Continuous.clm_apply h44 (D96 hn).continuous
  have hcont_RHS:Continuous (fun b:Fin (n - 1) → ℂ=>(D118 (n - 1) (critPoly b)).coeff k):=by
    have h1:∀ r,Continuous (fun b:Fin (n - 1) → ℂ=>(critPoly b).coeff r):=fun r=>(D94 hn r).continuous
    have h45:(fun b:Fin (n - 1) → ℂ=>(D118 (n - 1) (critPoly b)).coeff k)=fun b =>
          -((X^2*derivative (critPoly b)).coeff k) +
          ((C ((n - 1 : ℕ) : ℂ)*X - C ((critPoly b).coeff (n - 1 - 1)))*critPoly b).coeff k:=by
      ext b;simp [D118]
    rw [h45];have h46:∀ r,Continuous (fun b:Fin (n - 1) → ℂ=>(derivative (critPoly b)).coeff r):=(by intro r;simp_rw [coeff_derivative];exact (h1 (r+1)).mul continuous_const);have h38:∀ {p q:(Fin (n - 1) → ℂ) → ℂ[X]},(∀ r,Continuous (fun b=>(p b).coeff r)) → (∀ r,Continuous (fun b=>(q b).coeff r)) → ∀ r,Continuous (fun b=>(p b*q b).coeff r):=(by intro p q hp hq r;simp_rw [coeff_mul];exact continuous_finsetSum _ fun ij _=>(hp ij.1).mul (hq ij.2));refine (h38 (fun _=>continuous_const) h46 k).neg.add (h38 (fun r=>?_) h1 k);simp_rw [coeff_sub,coeff_C_mul,coeff_X,coeff_C];exact continuous_const.sub (by split_ifs <;> [exact h1 (n - 1 - 1);exact continuous_const])
  have hLimL:=(hcont_LHS.tendsto a).comp h25;have h47:=(hcont_RHS.tendsto a).comp h25
  have hLimL':Filter.Tendsto (fun j=>(D118 (n - 1) (critPoly (h6 j))).coeff k)
      Filter.atTop (nhds (fderiv ℂ (fun x=>(critPoly x).coeff k) a (remCoeffs a))):=by
    refine hLimL.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N] with j hj
    dsimp only [Function.comp_def];rw [← h27 (h6 j)];exact D121 hn (h6 j) (hN j hj) (h13 j) k
  exact tendsto_nhds_unique hLimL' h47
end CriticalPolyAndDualIdentity
lemma D123 {p : ℂ[X]} (hp:p ≠ 0) {ξ : ℂ} (hpos:1 ≤ p.rootMultiplicity ξ):p.derivative.rootMultiplicity ξ=p.rootMultiplicity ξ - 1:=by
  set k:=p.rootMultiplicity ξ
  obtain ⟨q,h4,h5⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp ξ;have h0:q.eval ξ ≠ 0:=(by intro h;exact h5 (dvd_iff_isRoot.mpr h))
  have hp':p.derivative=(X - C ξ)^(k - 1)*(C (k : ℂ)*q+(X - C ξ)*q.derivative):=by
    rw [h4,derivative_mul,derivative_pow,derivative_sub,derivative_X,derivative_C,sub_zero,mul_one];have h1:(X - C ξ)^k=(X - C ξ)^(k - 1)*(X - C ξ):=(by rw [← pow_succ,Nat.sub_add_cancel hpos])
    conv_lhs=>rw [h1]
    ring
  have h2:(C (k : ℂ)*q+(X - C ξ)*q.derivative).eval ξ ≠ 0:=(by simp only [eval_add,eval_mul,eval_C,eval_sub,eval_X,sub_self,zero_mul,add_zero];exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) h0);have h3:C (k : ℂ)*q+(X - C ξ)*q.derivative ≠ 0:=(by intro h;rw [h,eval_zero] at h2;exact h2 rfl);rw [hp',rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero ξ)) h3),rootMultiplicity_X_sub_C_pow,rootMultiplicity_eq_zero_iff.mpr (fun hr=>absurd hr h2),add_zero]
lemma D124 {n : ℕ} (hn:2 ≤ n) {p : ℂ[X]} (hm:p.Monic) (hd:p.natDegree=n) (hc:p.coeff (n - 1)=0) (hcv:∀ c : ℂ,p.derivative.IsRoot c → p.eval c=0):p=X^n:=by
  have h2:p ≠ 0:=hm.ne_zero;have h3:p.derivative.natDegree=n - 1:=D68 hn hm hd;have h4:p.derivative ≠ 0:=(by intro h;rw [h,natDegree_zero] at h3;omega)
  have hsp:p.Splits:=IsAlgClosed.splits p;have hsp':p.derivative.Splits:=IsAlgClosed.splits p.derivative;let S:Finset ℂ:=p.roots.toFinset;have h5:∑ ξ ∈ S,p.rootMultiplicity ξ=n:=(by have h1:∑ ξ ∈ S,Multiset.count ξ p.roots=p.roots.card:=Multiset.toFinset_sum_count_eq p.roots;simp_rw [count_roots] at h1;rw [h1,← hd];exact hsp.natDegree_eq_card_roots.symm)
  have h6:p.derivative.roots.toFinset ⊆ S:=(by intro c hc';rw [Multiset.mem_toFinset,mem_roots h4] at hc';rw [Multiset.mem_toFinset,mem_roots h2];exact hcv c hc')
  have hsum_p':∑ ξ ∈ S,p.derivative.rootMultiplicity ξ=n - 1:=by
    have h1:∑ ξ ∈ p.derivative.roots.toFinset,p.derivative.rootMultiplicity ξ=n - 1:=(by have h0:∑ ξ ∈ p.derivative.roots.toFinset,Multiset.count ξ p.derivative.roots=p.derivative.roots.card:=Multiset.toFinset_sum_count_eq p.derivative.roots;simp_rw [count_roots] at h0;rw [h0,← h3];exact hsp'.natDegree_eq_card_roots.symm);rw [← h1];apply (Finset.sum_subset h6 _).symm;intro ξ _ h14;rw [Multiset.mem_toFinset,mem_roots h4] at h14;exact rootMultiplicity_eq_zero_iff.mpr (fun hr=>absurd hr h14)
  have h7:∀ ξ ∈ S,1 ≤ p.rootMultiplicity ξ:=(by intro ξ hξ;rw [Multiset.mem_toFinset,mem_roots h2] at hξ;exact Nat.pos_of_ne_zero (fun h=>h2 (rootMultiplicity_eq_zero_iff.mp h hξ)));have h8:∑ ξ ∈ S,p.derivative.rootMultiplicity ξ+S.card=∑ ξ ∈ S,p.rootMultiplicity ξ:=(by have h9:∑ ξ ∈ S,p.derivative.rootMultiplicity ξ=∑ ξ ∈ S,(p.rootMultiplicity ξ - 1):=Finset.sum_congr rfl fun ξ hξ=>D123 h2 (h7 ξ hξ);rw [h9];have h10:∑ ξ ∈ S,((p.rootMultiplicity ξ - 1)+1)=∑ ξ ∈ S,p.rootMultiplicity ξ:=Finset.sum_congr rfl fun ξ hξ=>Nat.sub_add_cancel (h7 ξ hξ);rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one] at h10;exact h10);rw [hsum_p',h5] at h8
  have h11:S.card=1:=by omega
  obtain ⟨ξ,hS⟩:=Finset.card_eq_one.mp h11;have h12:p.rootMultiplicity ξ=n:=(by rw [hS,Finset.sum_singleton] at h5;exact h5)
  have h13:p.roots=Multiset.replicate n ξ:=by
    ext z;rw [count_roots,Multiset.count_replicate]
    by_cases hz:z=ξ
    · subst hz;simp [h12]
    · have h14:z ∉ S:=by rw [hS,Finset.mem_singleton];exact hz
      rw [Multiset.mem_toFinset,mem_roots h2] at h14;simp [Ne.symm hz,rootMultiplicity_eq_zero_iff.mpr (fun hr=>absurd hr h14)]
  have h15:p=(X - C ξ)^n:=(by rw [hsp.eq_prod_roots_of_monic hm,h13,Multiset.map_replicate,Multiset.prod_replicate]);have h16:((X - C ξ)^n).coeff (n - 1)=-(n : ℂ)*ξ:=(by have h1:=D119 (Finset.univ:Finset (Fin n)) (fun _=>ξ) (by simp;omega);simp only [Finset.prod_const,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h1;rw [h1];ring);rw [h15,h16] at hc
  have hξ0 : ξ=0:=(by have hne : -(n : ℂ) ≠ 0:=neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega));exact (mul_eq_zero.mp hc).resolve_left hne);rw [h15,hξ0,map_zero,sub_zero]
lemma D125 {n : ℕ} (hn:2 ≤ n) {M : ℝ} (hM:0 ≤ M):∃ R : ℝ,0 < R ∧ ∀ a:Fin (n - 1) → ℂ,(∀ c : ℂ,(polyOf a).derivative.IsRoot c → ‖(polyOf a).eval c‖ ≤ M) → ‖a‖ ≤ R:=by
  by_contra hcontra
  push Not at hcontra
  have h3:∀ k : ℕ,∃ a:Fin (n - 1) → ℂ,(∀ c : ℂ,(polyOf a).derivative.IsRoot c → ‖(polyOf a).eval c‖ ≤ M) ∧ ((k+1 : ℕ) : ℝ)^n < ‖a‖:=(by intro k;exact hcontra (((k+1 : ℕ) : ℝ)^n) (by positivity))
  choose aseq ha_cv ha_norm using h3
  have h4:(Finset.univ:Finset (Fin (n - 1))).Nonempty:=⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  let h5 : ℕ → ℝ:=fun k =>
    Finset.univ.sup' h4 (fun j:Fin (n - 1)=>‖aseq k j‖^(1 / ((n - (j : ℕ) : ℕ) : ℝ)))
  have h6:∀ k : ℕ,((k+1 : ℕ) : ℝ) < h5 k:=by
    intro k
    have h7:∃ j:Fin (n - 1),((k+1 : ℕ) : ℝ)^n < ‖aseq k j‖:=by
      by_contra hall
      push Not at hall
      have h8:‖aseq k‖ ≤ ((k+1 : ℕ) : ℝ)^n:=(pi_norm_le_iff_of_nonneg (by positivity)).mpr hall;linarith [ha_norm k]
    obtain ⟨j,hj⟩:=h7;have h9:‖aseq k j‖^(1 / ((n - (j : ℕ) : ℕ) : ℝ)) ≤ h5 k:=Finset.le_sup' (fun j:Fin (n - 1)=>‖aseq k j‖^(1 / ((n - (j : ℕ) : ℕ) : ℝ))) (Finset.mem_univ j)
    have h10:(1 : ℝ) ≤ ((k+1 : ℕ) : ℝ):=by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have h11:((k+1 : ℕ) : ℝ)^(n - (j : ℕ)) ≤ ((k+1 : ℕ) : ℝ)^n:=pow_le_pow_right₀ h10 (Nat.sub_le n j);have h12:((k+1 : ℕ) : ℝ)^(n - (j : ℕ)) < ‖aseq k j‖:=lt_of_le_of_lt h11 hj
    have h13:(0 : ℝ) < 1 / ((n - (j : ℕ) : ℕ) : ℝ):=by
      have:0 < n - (j : ℕ):=by omega
      positivity
    have h14:(((k+1 : ℕ) : ℝ)^(n - (j : ℕ)))^(1 / ((n - (j : ℕ) : ℕ) : ℝ)) < ‖aseq k j‖^(1 / ((n - (j : ℕ) : ℕ) : ℝ)):=Real.rpow_lt_rpow (by positivity) h12 h13
    have h15:(((k+1 : ℕ) : ℝ)^(n - (j : ℕ)))^(1 / ((n - (j : ℕ) : ℕ) : ℝ))=((k+1 : ℕ) : ℝ):=(by rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)];have h16:((n - (j : ℕ) : ℕ) : ℝ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega);rw [mul_one_div_cancel h16,Real.rpow_one]);rw [h15] at h14;exact lt_of_lt_of_le h14 h9
  have h17:∀ k : ℕ,0 < h5 k:=fun k=>lt_trans (by positivity) (h6 k)
  let h18 : ℕ → Fin (n - 1) → ℂ:=fun k j =>
    (((h5 k^(n - (j : ℕ)))⁻¹ : ℝ) : ℂ)*aseq k j
  have h19:∀ k : ℕ,h18 k ∈ Metric.sphere (0:Fin (n - 1) → ℂ) 1:=by
    intro k;rw [mem_sphere_zero_iff_norm];apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j;simp only [h18,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pow_pos (h17 k) _))];have h9:‖aseq k j‖^(1 / ((n - (j : ℕ) : ℕ) : ℝ)) ≤ h5 k:=Finset.le_sup' (fun j:Fin (n - 1)=>‖aseq k j‖^(1 / ((n - (j : ℕ) : ℕ) : ℝ))) (Finset.mem_univ j)
      have h20:‖aseq k j‖ ≤ h5 k^(n - (j : ℕ)):=by
        have h1:=Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) h9
          (Nat.cast_nonneg (n - (j : ℕ)))
        rw [← Real.rpow_mul (norm_nonneg _),Real.rpow_natCast] at h1;have h16:((n - (j : ℕ) : ℕ) : ℝ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega)
        rwa [one_div_mul_cancel h16,Real.rpow_one] at h1
      rw [inv_mul_le_iff₀ (pow_pos (h17 k) _),mul_one];exact h20
    · obtain ⟨j₀,_,hj₀⟩:=Finset.exists_mem_eq_sup' h4
        (fun j:Fin (n - 1)=>‖aseq k j‖^(1 / ((n - (j : ℕ) : ℕ) : ℝ)))
      have h21:‖h18 k j₀‖=1:=by
        simp only [h18,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pow_pos (h17 k) _))]
        have h20:‖aseq k j₀‖=h5 k^(n - (j₀ : ℕ)):=by
          have h1:(‖aseq k j₀‖^(1 / ((n - (j₀ : ℕ) : ℕ) : ℝ)))^((n - (j₀ : ℕ) : ℕ) : ℝ)=h5 k^((n - (j₀ : ℕ) : ℕ) : ℝ):=by rw [← hj₀]
          rw [← Real.rpow_mul (norm_nonneg _),Real.rpow_natCast] at h1;have h16:((n - (j₀ : ℕ) : ℕ) : ℝ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega)
          rwa [one_div_mul_cancel h16,Real.rpow_one] at h1
        rw [h20,inv_mul_cancel₀ (ne_of_gt (pow_pos (h17 k) _))]
      rw [← h21];exact norm_le_pi_norm (h18 k) j₀
  obtain ⟨b,h47,φ,hφ_mono,hφ_tend⟩:=(isCompact_sphere (0:Fin (n - 1) → ℂ) 1).tendsto_subseq h19
  have h22:∀ k : ℕ,∀ c : ℂ,(polyOf (h18 k)).derivative.IsRoot c → ‖(polyOf (h18 k)).eval c‖ ≤ (h5 k^n)⁻¹*M:=by
    intro k c hc
    have h23:∀ z : ℂ,(polyOf (h18 k)).eval z=((h5 k : ℂ)^n)⁻¹*(polyOf (aseq k)).eval ((h5 k : ℂ)*z):=by
      intro z;simp only [polyOf,eval_add,eval_pow,eval_X,eval_finsetSum,eval_mul,eval_C,mul_pow,mul_add,Finset.mul_sum];have hK0:(h5 k : ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr (ne_of_gt (h17 k));congr 1
      · field_simp
      · apply Finset.sum_congr rfl
        intro j _;simp only [h18,Complex.ofReal_inv,Complex.ofReal_pow]
        have h25:n=(n - (j : ℕ))+(j : ℕ):=by omega
        calc ((h5 k : ℂ)^(n - (j : ℕ)))⁻¹*aseq k j*z^(j : ℕ)
            = ((h5 k : ℂ)^(n - (j : ℕ))*(h5 k : ℂ)^(j : ℕ))⁻¹*(aseq k j*((h5 k : ℂ)^(j : ℕ)*z^(j : ℕ))):=by field_simp
          _ = ((h5 k : ℂ)^n)⁻¹*(aseq k j*((h5 k : ℂ)^(j : ℕ)*z^(j : ℕ))):=by
                rw [← pow_add,← h25]
    have h26:∀ z : ℂ,(polyOf (h18 k)).derivative.eval z=((h5 k : ℂ)^(n - 1))⁻¹*(polyOf (aseq k)).derivative.eval ((h5 k : ℂ)*z):=by
      intro z;have hK0:(h5 k : ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr (ne_of_gt (h17 k));have hd1:HasDerivAt (fun w : ℂ=>(polyOf (h18 k)).eval w) ((polyOf (h18 k)).derivative.eval z) z:=Polynomial.hasDerivAt (polyOf (h18 k)) z;have hd2:HasDerivAt (fun w : ℂ=>((h5 k : ℂ)^n)⁻¹*(polyOf (aseq k)).eval ((h5 k : ℂ)*w)) (((h5 k : ℂ)^n)⁻¹*((polyOf (aseq k)).derivative.eval ((h5 k : ℂ)*z)*(h5 k : ℂ))) z:=(by have h28:HasDerivAt (fun w : ℂ=>(h5 k : ℂ)*w) ((h5 k : ℂ)*1) z:=(hasDerivAt_id z).const_mul (h5 k : ℂ);rw [mul_one] at h28;exact ((Polynomial.hasDerivAt (polyOf (aseq k)) ((h5 k : ℂ)*z)).comp z h28).const_mul _)
      have h29:(fun w : ℂ=>(polyOf (h18 k)).eval w)=fun w : ℂ=>((h5 k : ℂ)^n)⁻¹*(polyOf (aseq k)).eval ((h5 k : ℂ)*w) :=
        funext h23
      rw [h29] at hd1;have h30:=hd1.unique hd2;rw [h30];have h20:(h5 k : ℂ)^n=(h5 k : ℂ)^(n - 1)*(h5 k : ℂ):=(by rw [← pow_succ,Nat.sub_add_cancel (by omega:1 ≤ n)]);rw [h20];field_simp
    have h31:(polyOf (aseq k)).derivative.IsRoot ((h5 k : ℂ)*c):=(by rw [IsRoot] at hc ⊢;rw [h26 c] at hc;have h16:((h5 k : ℂ)^(n - 1))⁻¹ ≠ 0:=inv_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (ne_of_gt (h17 k))));exact (mul_eq_zero.mp hc).resolve_left h16);rw [h23 c,norm_mul,norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg (le_of_lt (h17 k))];exact mul_le_mul_of_nonneg_left (ha_cv k _ h31) (inv_nonneg.mpr (pow_nonneg (le_of_lt (h17 k)) _))
  have h32:critPoly b=X^(n - 1):=by
    apply Polynomial.ext;intro r
    have h33:Filter.Tendsto (fun k=>(critPoly (h18 (φ k))).coeff r) Filter.atTop
        (nhds ((critPoly b).coeff r)) :=
      ((D94 hn r).continuous.tendsto b).comp hφ_tend
    have h34:Filter.Tendsto (fun k=>(critPoly (h18 (φ k))).coeff r) Filter.atTop
        (nhds ((X^(n - 1) : ℂ[X]).coeff r)):=by
      have h35:∀ k : ℕ,∃ v:Fin (n - 1) → ℂ,critPoly (h18 (φ k))=∏ i:Fin (n - 1),(X - C (v i)) ∧ ∀ i,‖v i‖ ≤ (((φ k+1 : ℕ) : ℝ)^n)⁻¹*M:=by
        intro k
        obtain ⟨c,hc⟩:=D116
          (D71 hn (D64 hn (h18 (φ k))) (D63 hn (h18 (φ k))))
          (D72 hn (D64 hn (h18 (φ k))) (D63 hn (h18 (φ k))))
        refine ⟨fun i=>(polyOf (h18 (φ k))).eval (c i),D117 hn (D64 hn _) (D63 hn _) hc,fun i=>?_⟩
        have h36:(polyOf (h18 (φ k))).derivative.IsRoot (c i):=by
          have h1:(monicDeriv n (polyOf (h18 (φ k)))).eval (c i)=0:=(by rw [hc,eval_prod];exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp));rw [monicDeriv,eval_mul,eval_C] at h1;exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
        refine le_trans (h22 (φ k) (c i) h36) ?_;apply mul_le_mul_of_nonneg_right _ hM;exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (le_of_lt (h6 (φ k))) n)
      choose v hv_eq hv_bound using h35
      have h37:Filter.Tendsto v Filter.atTop (nhds 0):=by
        rw [tendsto_pi_nhds];intro i;change Filter.Tendsto (fun k=>v k i) Filter.atTop (nhds 0);rw [tendsto_zero_iff_norm_tendsto_zero];refine squeeze_zero (fun k=>norm_nonneg _) (fun k=>hv_bound k i) ?_
        have h0:Filter.Tendsto (fun k : ℕ=>(((φ k+1 : ℕ) : ℝ)^n)⁻¹*M) Filter.atTop (nhds (0*M)):=by
          refine Filter.Tendsto.mul_const M ?_;have h1:Filter.Tendsto (fun k : ℕ=>((k+1 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0):=(by have h:=tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ);simpa [one_div,Nat.cast_add,Nat.cast_one] using h)
          have h2:Filter.Tendsto (fun k : ℕ=>(((φ k+1 : ℕ) : ℝ)⁻¹)^n) Filter.atTop (nhds (0^n)):=(h1.comp hφ_mono.tendsto_atTop).pow n;rw [zero_pow (by omega:n ≠ 0)] at h2;simpa [inv_pow] using h2
        simpa using h0
      have hcont:Continuous (fun w:Fin (n - 1) → ℂ=>(∏ i:Fin (n - 1),(X - C (w i))).coeff r):=by
        refine (D86 Finset.univ (fun l _ s=>?_) r).continuous;simp_rw [coeff_sub,coeff_X,coeff_C]
        exact contDiff_const.sub
          (by split_ifs <;> [exact contDiff_apply ℂ ℂ l;exact contDiff_const])
      have h38:=(hcont.tendsto 0).comp h37;have h39:(∏ i:Fin (n - 1),(X - C ((0:Fin (n - 1) → ℂ) i)))=X^(n - 1):=(by simp)
      rw [h39] at h38;simpa [Function.comp_def,hv_eq] using h38
    exact tendsto_nhds_unique h33 h34
  have h40:∀ c : ℂ,(polyOf b).derivative.IsRoot c → (polyOf b).eval c=0:=by
    intro c hc
    obtain ⟨cs,hcs⟩:=D116
      (D71 hn (D64 hn b) (D63 hn b))
      (D72 hn (D64 hn b) (D63 hn b))
    have h41:∃ i:Fin (n - 1),c=cs i:=by
      have h1:(monicDeriv n (polyOf b)).eval c=0:=(by rw [monicDeriv,eval_mul,eval_C,hc,mul_zero]);rw [hcs,eval_prod,Finset.prod_eq_zero_iff] at h1;obtain ⟨i,_,hi⟩:=h1;exact ⟨i,sub_eq_zero.mp (by simpa using hi)⟩
    obtain ⟨i,rfl⟩:=h41;have h42:=D117 hn (D64 hn b) (D63 hn b) hcs;have hev:(critPoly b).eval ((polyOf b).eval (cs i))=0:=(by change (D83 n (polyOf b)).eval _ = 0;rw [h42,eval_prod];exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp))
    rw [h32,eval_pow,eval_X] at hev;exact eq_zero_of_pow_eq_zero hev
  have h44:polyOf b=X^n:=D124 hn (D64 hn b) (D63 hn b) (D65 hn b) h40
  have h45:b=0:=by
    rw [← D67 hn b,h44];ext j;simp only [coeffsOf,coeff_X_pow,Pi.zero_apply]
    have h4:(j : ℕ) ≠ n:=by omega
    simp [h4]
  rw [mem_sphere_zero_iff_norm,h45,norm_zero] at h47;norm_num at h47
noncomputable def D126 (m : ℕ) (y:Fin m → ℂ) : ℂ[X]:=X^m+∑ k:Fin m,C (y k)*X^(k : ℕ)
lemma D127 (m : ℕ) (y:Fin m → ℂ) (k : ℕ):(D126 m y).coeff k=if k=m then 1
      else if h:k < m then y ⟨k,h⟩
      else 0:=by
  unfold D126;rw [coeff_add,coeff_X_pow,finsetSum_coeff];simp_rw [coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
  by_cases h0:k=m
  · have h1:(∑ x:Fin m,if k=(x : ℕ) then y x else 0)=0:=by
      apply Finset.sum_eq_zero;intro x _;simp [show k ≠ (x : ℕ) by omega]
    rw [if_pos h0,h1,add_zero,if_pos h0]
  · by_cases hk:k < m
    · have h1:(∑ x:Fin m,if k=(x : ℕ) then y x else 0)=y ⟨k,hk⟩:=by
        rw [Finset.sum_eq_single ⟨k,hk⟩]
        · simp
        · intro x _ hx;simp [show k ≠ (x : ℕ) by intro h;exact hx (Fin.ext h.symm)]
        · intro h;exact absurd (Finset.mem_univ _) h
      rw [if_neg h0,zero_add,h1,if_neg h0,dif_pos hk]
    · have h1:(∑ x:Fin m,if k=(x : ℕ) then y x else 0)=0:=by
        apply Finset.sum_eq_zero;intro x _;simp [show k ≠ (x : ℕ) by omega]
      rw [if_neg h0,zero_add,h1,if_neg h0,dif_neg hk]
lemma D128 {m : ℕ} {P : ℂ[X]} (hm:P.Monic) (hd:P.natDegree=m):D126 m (fun k:Fin m=>P.coeff k)=P:=by
  apply Polynomial.ext;intro k;rw [D127]
  by_cases h0:k=m
  · subst h0;simp [← hd,hm.coeff_natDegree]
  · by_cases hk:k < m
    · simp [h0,hk]
    · have h1:P.natDegree < k:=by omega
      simp [h0,hk,coeff_eq_zero_of_natDegree_lt h1]
lemma D129 {E F:Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f:E → F} (hf:ContDiff ℂ 1 f) (x₀:E) (R : ℝ) :
    ∃ K:NNReal,LipschitzOnWith K f (closedBall x₀ R):=by
  have hcd:ContDiff ℝ 1 f:=hf.restrict_scalars ℝ;have h0:ContinuousOn (fun x=>‖fderiv ℝ f x‖) (closedBall x₀ R):=(hcd.continuous_fderiv (by simp)).norm.continuousOn;obtain ⟨C,hC⟩:=(isCompact_closedBall x₀ R).exists_bound_of_continuousOn h0;let K:NNReal:=⟨max C 0,le_max_right _ _⟩
  refine ⟨K,(convex_closedBall x₀ R).lipschitzOnWith_of_nnnorm_fderiv_le
    (fun x _=>hcd.differentiable (by simp) x) (fun x hx=>?_)⟩
  have h1:‖fderiv ℝ f x‖ ≤ C:=by
    have:=hC x hx
    rwa [Real.norm_of_nonneg (norm_nonneg _)] at this
  exact NNReal.coe_le_coe.mp (le_trans h1 (le_max_left _ _))
lemma D130 {ι : Type*} (s_set:Finset ι)
    {w : ι → ℝ → ℂ} {c : ℂ} {s : ℝ}
    (hw:∀ j ∈ s_set,HasDerivAt (w j) (c*(w j s)^2) s) :
    ∀ k : ℕ,HasDerivAt (fun t=>(∏ j ∈ s_set,(X - C (w j t))).coeff k) (c*(-(X^2*derivative (∏ j ∈ s_set,(X - C (w j s))))+(C (s_set.card : ℂ)*X+C (∑ j ∈ s_set,w j s))*(∏ j ∈ s_set,(X - C (w j s)))).coeff k) s:=by
  classical
  induction s_set using Finset.induction_on with
  | empty =>
    intro k;simp only [Finset.prod_empty,Finset.card_empty,Nat.cast_zero,map_zero,zero_mul,Finset.sum_empty,add_zero,derivative_one,mul_zero,neg_zero,coeff_zero,coeff_one];exact hasDerivAt_const s _
  | insert a t ha ih =>
    intro k;have hwa:=hw a (Finset.mem_insert_self a t);have h0:=ih (fun j hj=>hw j (Finset.mem_insert_of_mem hj));have h1:(fun u=>(∏ j ∈ insert a t,(X - C (w j u))).coeff k)=fun u=>((X - C (w a u))*∏ j ∈ t,(X - C (w j u))).coeff k:=(by ext u;rw [Finset.prod_insert ha]);rw [h1]
    set P : ℝ → ℂ[X]:=fun u=>∏ j ∈ t,(X - C (w j u))
    set S : ℂ:=∑ j ∈ t,w j s
    set R : ℂ[X]:=-(X^2*derivative (P s))+(C (t.card : ℂ)*X+C S)*P s
    have h2:∀ r : ℕ,HasDerivAt (fun u=>(X - C (w a u)).coeff r) (c*(-C ((w a s)^2)).coeff r) s:=by
      intro r;simp_rw [coeff_sub,coeff_X,coeff_C,coeff_neg,coeff_C]
      by_cases h3:r=0
      · subst h3
        simp only [one_ne_zero,ite_false,ite_true,zero_sub];have hneg:HasDerivAt (fun u=>-w a u) (-(c*w a s^2)) s:=hwa.neg;refine hneg.congr_deriv ?_;ring
      · simp only [h3,ite_false,sub_zero,neg_zero,mul_zero]
        exact hasDerivAt_const s _
    have hsum_deriv:HasDerivAt (fun u=>((X - C (w a u))*P u).coeff k) (c*((X - C (w a s))*R - C ((w a s)^2)*P s).coeff k) s:=(by simp_rw [coeff_mul];refine (HasDerivAt.fun_sum fun ij _=>(h2 ij.1).mul (h0 ij.2)).congr_deriv ?_;rw [coeff_sub,coeff_mul,coeff_mul,mul_sub,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib];apply Finset.sum_congr rfl;intro ij _;simp only [coeff_neg];ring);refine hsum_deriv.congr_deriv ?_;congr 1;apply congr_arg (fun q : ℂ[X]=>q.coeff k);rw [Finset.prod_insert ha,Finset.sum_insert ha,Finset.card_insert_of_notMem ha]
    have h4:derivative ((X - C (w a s))*P s)=P s+(X - C (w a s))*derivative (P s):=(by rw [derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul]);rw [h4];dsimp only [P,R,S];simp only [Nat.cast_add,Nat.cast_one,map_add,map_one,map_pow];ring
section ComplexMobiusGeneral
noncomputable def mobiusValC (β v : ℂ) (s : ℝ) : ℂ:=v / (1 - (s : ℂ)*β*v)
lemma D131 {R₀ : ℝ} (hR₀:R₀ < 1) {β : ℂ} (hβ:‖β‖ ≤ R₀)
    {v : ℂ} (hv:‖v‖ ≤ 1) {s : ℝ} (hs:s ∈ Icc (0 : ℝ) 1) :
    1 - (s : ℂ)*β*v ≠ 0:=by
  have h2:‖(s : ℂ)‖ ≤ 1:=(by rw [Complex.norm_real,Real.norm_of_nonneg hs.1];exact hs.2)
  have h3:‖(s : ℂ)*β*v‖ ≤ R₀:=by
    rw [norm_mul,norm_mul];have h4:0 ≤ R₀:=(norm_nonneg β).trans hβ
    calc ‖(s : ℂ)‖*‖β‖*‖v‖ ≤ 1*R₀*1:=by gcongr
      _ = R₀:=by ring
  intro h0;have h1:(1 : ℂ)=(s : ℂ)*β*v:=sub_eq_zero.mp h0
  have hn:‖(1 : ℂ)‖ ≤ R₀:=by rw [h1];exact h3
  rw [norm_one] at hn;linarith
lemma D132 {R₀ : ℝ} (hR₀:R₀ < 1) {β : ℂ} (hβ:‖β‖ ≤ R₀)
    {v : ℂ} (hv:‖v‖ ≤ 1) {s : ℝ} (hs:s ∈ Icc (0 : ℝ) 1) :
    ‖mobiusValC β v s‖ ≤ (1 - R₀)⁻¹:=by
  have h0:‖(s : ℂ)‖ ≤ 1:=(by rw [Complex.norm_real,Real.norm_of_nonneg hs.1];exact hs.2)
  have h1:1 - R₀ ≤ ‖1 - (s : ℂ)*β*v‖:=by
    have h2:=norm_sub_norm_le (1 : ℂ) ((s : ℂ)*β*v);rw [norm_one] at h2
    have h3:‖(s : ℂ)*β*v‖ ≤ R₀:=by
      rw [norm_mul,norm_mul];have h4:0 ≤ R₀:=(norm_nonneg β).trans hβ
      calc ‖(s : ℂ)‖*‖β‖*‖v‖ ≤ 1*R₀*1:=by gcongr
        _ = R₀:=by ring
    linarith
  have h5:0 < 1 - R₀:=by linarith
  dsimp only [mobiusValC];rw [norm_div]
  calc ‖v‖ / ‖1 - (s : ℂ)*β*v‖
      ≤ 1 / (1 - R₀):=div_le_div₀ zero_le_one hv h5 h1
    _ = (1 - R₀)⁻¹:=one_div _
lemma D133 {R₀ : ℝ} (hR₀:R₀ < 1) {β : ℂ} (hβ:‖β‖ ≤ R₀)
    {v : ℂ} (hv:‖v‖ ≤ 1) {s : ℝ} (hs:s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ=>mobiusValC β v t) (β*(mobiusValC β v s)^2) s:=by
  have h0:1 - (s : ℂ)*β*v ≠ 0:=D131 hR₀ hβ hv hs;have h2:HasDerivAt (fun t : ℝ=>(1 : ℂ) - (t : ℂ)*β*v) (-β*v) s:=(by have ht:HasDerivAt (fun t : ℝ=>(t : ℂ)) 1 s:=Complex.ofRealCLM.hasDerivAt;have h1:=((ht.mul_const β).mul_const v).const_sub (1 : ℂ);exact h1.congr_deriv (by ring))
  have hdiv:=(hasDerivAt_const s v).div h2 h0
  exact hdiv.congr_deriv (by
    dsimp only [mobiusValC];field_simp [h0]
    ring)
noncomputable def D134 (m : ℕ) (β : ℂ) (y:Fin m → ℂ):Fin m → ℂ:=fun k=>β*(D118 m (D126 m y)).coeff k
lemma D135 (m : ℕ) (β : ℂ):ContDiff ℂ 1 (D134 m β):=by
  have h2:ContDiff ℂ 2 (D134 m β):=by
    rw [contDiff_pi];intro k;unfold D134;refine contDiff_const.mul ?_
    have h1:∀ r,ContDiff ℂ 2 (fun y:Fin m → ℂ=>(D126 m y).coeff r):=by
      intro r;simp_rw [D127]
      split_ifs
      · exact contDiff_const
      · exact contDiff_apply ℂ ℂ _
      · exact contDiff_const
    have h0:∀ r,ContDiff ℂ 2 (fun y:Fin m → ℂ=>(derivative (D126 m y)).coeff r):=(by intro r;simp_rw [coeff_derivative];exact (h1 (r+1)).mul contDiff_const);have h3:(fun y:Fin m → ℂ=>(D118 m (D126 m y)).coeff k)=fun y=>-((X^2*derivative (D126 m y)).coeff k)+((C (m : ℂ)*X - C ((D126 m y).coeff (m - 1)))*D126 m y).coeff k:=(by ext y;simp [D118]);rw [h3]
    refine (D85 (fun _=>contDiff_const) h0 k).neg.add
      (D85 (fun r=>?_) h1 k)
    simp_rw [coeff_sub,coeff_C_mul,coeff_X,coeff_C]
    exact contDiff_const.sub
      (by split_ifs <;> [exact h1 (m - 1);exact contDiff_const])
  exact h2.of_le (by norm_num)
lemma D136 {n : ℕ} (hn:2 ≤ n) (β : ℂ)
    {γ : ℝ → Fin (n - 1) → ℂ} {S:Set ℝ} {s : ℝ}
    (hγ : HasDerivWithinAt γ (β • remCoeffs (γ s)) S s) (k : ℕ) :
    HasDerivWithinAt (fun t=>(critPoly (γ t)).coeff k) (β*(D118 (n - 1) (critPoly (γ s))).coeff k) S s:=by
  have hfd:=((D94 hn k (γ s)).hasFDerivAt).restrictScalars ℝ;have h0:=hfd.comp_hasDerivWithinAt s hγ
  have h1:(fderiv ℂ (fun x:Fin (n - 1) → ℂ=>(critPoly x).coeff k) (γ s)).restrictScalars ℝ
      (β • remCoeffs (γ s)) =
      β*(D118 (n - 1) (critPoly (γ s))).coeff k:=by
    change fderiv ℂ (fun x:Fin (n - 1) → ℂ=>(critPoly x).coeff k) (γ s) (β • remCoeffs (γ s))=_;rw [map_smul,smul_eq_mul,D122 hn (γ s) k]
  simpa [Function.comp_def,h1] using h0
lemma D137 {n : ℕ} (hn:2 ≤ n) {R₀ : ℝ} (hR₀:R₀ < 1)
    {β : ℂ} (hβ:‖β‖ ≤ R₀)
    {b : ℝ} (hb0:0 ≤ b) (hb1:b ≤ 1)
    {α : ℝ → Fin (n - 1) → ℂ}
    (hα_cont:ContinuousOn α (Icc 0 b))
    (hα_ode:∀ s ∈ Icc (0 : ℝ) b,HasDerivWithinAt α (β • remCoeffs (α s)) (Icc 0 b) s)
    {v:Fin (n - 1) → ℂ} (hv:∀ j:Fin (n - 1),‖v j‖ ≤ 1)
    (hinit:critPoly (α 0)=∏ j:Fin (n - 1),(X - C (mobiusValC β (v j) 0))) :
    ∀ s ∈ Icc (0 : ℝ) b,critPoly (α s)=∏ j:Fin (n - 1),(X - C (mobiusValC β (v j) s)):=by
  let h2 : ℝ → ℂ[X]:=fun s=>∏ j:Fin (n - 1),(X - C (mobiusValC β (v j) s));let h3 : ℝ → Fin (n - 1) → ℂ:=fun s k=>(critPoly (α s)).coeff k;let h4 : ℝ → Fin (n - 1) → ℂ:=fun s k=>(h2 s).coeff k;have h5:∀ s,(critPoly (α s)).Monic:=fun s=>Matrix.charpoly_monic _
  have h6:∀ s,(critPoly (α s)).natDegree=n - 1:=fun s=>by
    rw [critPoly,D83,Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]
  have h7:∀ s,(h2 s).Monic:=fun s =>
    monic_prod_of_monic _ _ (fun j _=>monic_X_sub_C _)
  have h8:∀ s,(h2 s).natDegree=n - 1:=fun s=>by
    dsimp only [h2];rw [natDegree_prod_of_monic _ _ (fun j _=>monic_X_sub_C _)];simp [natDegree_X_sub_C]
  have h9:∀ s ∈ Icc (0 : ℝ) b,HasDerivWithinAt h3 (D134 (n - 1) β (h3 s)) (Icc 0 b) s:=by
    intro s hs;rw [hasDerivWithinAt_pi];intro k;have hk:=D136 hn β (hα_ode s hs) k;have hcp:D126 (n - 1) (h3 s)=critPoly (α s):=D128 (h5 s) (h6 s);refine hk.congr_deriv ?_;simp only [D134,hcp]
    try rfl
  have h11:∀ s ∈ Icc (0 : ℝ) b,HasDerivWithinAt h4 (D134 (n - 1) β (h4 s)) (Icc 0 b) s:=by
    intro s hs;have h12:s ∈ Icc (0 : ℝ) 1:=⟨hs.1,hs.2.trans hb1⟩;rw [hasDerivWithinAt_pi];intro k;have h1:=D130 Finset.univ (w:=fun j=>mobiusValC β (v j)) (c:=β) (s:=s) (fun j _=>D133 hR₀ hβ (hv j) h12) k;have hmp:D126 (n - 1) (h4 s)=h2 s:=D128 (h7 s) (h8 s);have h14:(h2 s).coeff (n - 1 - 1)=-∑ j:Fin (n - 1),mobiusValC β (v j) s:=(by have:=D119 Finset.univ (fun j:Fin (n - 1)=>mobiusValC β (v j) s) (by simp;omega);simpa [h2] using this);refine (h1.hasDerivWithinAt (s:=Icc 0 b)).congr_deriv ?_;simp only [D134,hmp,D118,Finset.card_univ,Fintype.card_fin,h14,map_neg,sub_neg_eq_add,h2]
    try rfl
  have h15:ContinuousOn h3 (Icc 0 b):=fun s hs=>(h9 s hs).continuousWithinAt;have h16:ContinuousOn h4 (Icc 0 b):=fun s hs=>(h11 s hs).continuousWithinAt;obtain ⟨B₁,hB₁⟩:=isCompact_Icc.exists_bound_of_continuousOn h15;obtain ⟨B₂,hB₂⟩:=isCompact_Icc.exists_bound_of_continuousOn h16;let B : ℝ:=max (max B₁ B₂) 1
  obtain ⟨K,hK⟩:=D129
    (D135 (n - 1) β) (0:Fin (n - 1) → ℂ) B
  have h17:∀ t ∈ Ico (0 : ℝ) b,h3 t ∈ closedBall (0:Fin (n - 1) → ℂ) B:=fun t ht=>by
    rw [mem_closedBall_zero_iff];exact le_trans (hB₁ t (Ico_subset_Icc_self ht)) (le_trans (le_max_left _ _) (le_max_left _ _))
  have h18:∀ t ∈ Ico (0 : ℝ) b,h4 t ∈ closedBall (0:Fin (n - 1) → ℂ) B:=fun t ht=>by
    rw [mem_closedBall_zero_iff];exact le_trans (hB₂ t (Ico_subset_Icc_self ht)) (le_trans (le_max_right _ _) (le_max_left _ _))
  have h19:∀ t ∈ Ico (0 : ℝ) b,HasDerivWithinAt h3 (D134 (n - 1) β (h3 t)) (Ici t) t:=by
    intro t ht;have h20:Icc (0 : ℝ) b ∈ nhdsWithin t (Ici t):=(by refine mem_nhdsWithin.mpr ⟨Iio b,isOpen_Iio,ht.2,?_⟩;rintro u ⟨hu1,hu2⟩;exact ⟨le_trans ht.1 hu2,le_of_lt hu1⟩);exact (h9 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin h20
  have h21:∀ t ∈ Ico (0 : ℝ) b,HasDerivWithinAt h4 (D134 (n - 1) β (h4 t)) (Ici t) t:=by
    intro t ht;have h20:Icc (0 : ℝ) b ∈ nhdsWithin t (Ici t):=(by refine mem_nhdsWithin.mpr ⟨Iio b,isOpen_Iio,ht.2,?_⟩;rintro u ⟨hu1,hu2⟩;exact ⟨le_trans ht.1 hu2,le_of_lt hu1⟩);exact (h11 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin h20
  have h22:dist (h3 0) (h4 0) ≤ 0:=by
    have h0:h3 0=h4 0:=(by ext k;simp only [h3,h4,h2,hinit]);rw [h0,dist_self]
  have h23:=dist_le_of_trajectories_ODE_of_mem (v:=fun _ y=>D134 (n - 1) β y) (s:=fun _=>closedBall 0 B) (fun _ _=>hK) h15 h19 h17 h16 h21 h18 h22;intro s hs;have h24:h3 s=h4 s:=dist_le_zero.mp (by simpa only [zero_mul] using h23 s hs);change critPoly (α s)=h2 s;rw [← D128 (h5 s) (h6 s),← D128 (h7 s) (h8 s)];exact congr_arg (D126 (n - 1)) h24
lemma D138 {n : ℕ} (hn:2 ≤ n) (F : ℂ[X]) (hFm:F.Monic) (hFd:F.natDegree=n) (hFc:F.coeff (n - 1)=0) (hFcv:∀ x : ℂ,F.derivative.IsRoot x → ‖F.eval x‖ ≤ 1):∃ (cF:Fin (n - 1) → ℂ) (v:Fin (n - 1) → ℂ),(∀ j:Fin (n - 1),F.derivative.IsRoot (cF j) ∧ v j=F.eval (cF j) ∧ ‖v j‖ ≤ 1) ∧ ∀ β : ℂ,critPoly (coeffsOf n F)=∏ j:Fin (n - 1),(X - C (mobiusValC β (v j) 0)):=by
  have h0:polyOf (coeffsOf n F)=F:=D66 hn hFm hFd hFc
  obtain ⟨cF,h4⟩:=D116
    (D71 hn hFm hFd) (D72 hn hFm hFd)
  let v:Fin (n - 1) → ℂ:=fun i=>F.eval (cF i)
  have h2:∀ i:Fin (n - 1),F.derivative.IsRoot (cF i):=fun i=>by
    have h1:(monicDeriv n F).eval (cF i)=0:=(by rw [h4,eval_prod];exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp));rw [monicDeriv,eval_mul,eval_C] at h1;exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
  refine ⟨cF,v,fun j=>⟨h2 j,rfl,hFcv (cF j) (h2 j)⟩,fun β=>?_⟩;have h3:=D117 hn (D64 hn (coeffsOf n F)) (D63 hn (coeffsOf n F)) (by rwa [h0]);change D83 n (polyOf (coeffsOf n F))=_;rw [h3];refine Finset.prod_congr rfl fun j _=>?_;rw [h0];simp [mobiusValC,v]
lemma D139 {n : ℕ} (hn:2 ≤ n) {R₀ : ℝ} (hR₀:R₀ < 1)
    {β : ℂ} (hβ:‖β‖ ≤ R₀)
    {a:Fin (n - 1) → ℂ} {v:Fin (n - 1) → ℂ} (hv:∀ j,‖v j‖ ≤ 1)
    {s : ℝ} (hs:s ∈ Icc (0 : ℝ) 1)
    (hcp:critPoly a=∏ j:Fin (n - 1),(X - C (mobiusValC β (v j) s))) :
    ∀ x : ℂ,(polyOf a).derivative.IsRoot x → ‖(polyOf a).eval x‖ ≤ (1 - R₀)⁻¹:=by
  intro x hx;have hm:=D64 hn a;have hd:=D63 hn a;have hc:=D65 hn a
  obtain ⟨cA,h5⟩:=D116
    (D71 hn hm hd) (D72 hn hm hd)
  have h0:=D117 hn hm hd h5;have h1:(monicDeriv n (polyOf a)).eval x=0:=(by rw [monicDeriv,eval_mul,eval_C,hx,mul_zero])
  rw [h5,eval_prod,Finset.prod_eq_zero_iff] at h1;obtain ⟨j₀,_,h6⟩:=h1;have h2:x=cA j₀:=sub_eq_zero.mp (by simpa using h6);have h3:(critPoly a).eval ((polyOf a).eval x)=0:=(by change (D83 n (polyOf a)).eval _ = 0;rw [h0,eval_prod];exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [h2]));rw [hcp,eval_prod,Finset.prod_eq_zero_iff] at h3;obtain ⟨k₀,_,h7⟩:=h3;have h4:(polyOf a).eval x=mobiusValC β (v k₀) s:=sub_eq_zero.mp (by simpa using h7);rw [h4];exact D132 hR₀ hβ (hv k₀) hs
lemma D140 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {vf : ℝ → E → E} {a m b : ℝ} (ham:a ≤ m) (hmb:m ≤ b)
    (hfg:f m=g m)
    (hf:∀ s ∈ Icc a m,HasDerivWithinAt f (vf s (f s)) (Icc a m) s)
    (hg:∀ s ∈ Icc m b,HasDerivWithinAt g (vf s (g s)) (Icc m b) s) :
    let h:=fun s=>if s ≤ m then f s else g s
    ∀ s ∈ Icc a b,HasDerivWithinAt h (vf s (h s)) (Icc a b) s:=by
  intro h s hs;have h0:Icc a b=Icc a m ∪ Icc m b:=(Icc_union_Icc_eq_Icc ham hmb).symm;have h1:EqOn h f (Icc a m):=fun t ht=>if_pos ht.2
  have h2:EqOn h g (Icc m b):=fun t ht=>by
    by_cases h3:t ≤ m
    · have h4:t=m:=le_antisymm h3 ht.1
      subst h4;simp [h,hfg]
    · simp [h,h3]
  rcases lt_trichotomy s m with hsm | rfl | hms
  · have h5:Icc a m ∈ 𝓝[Icc a b] s:=by
      refine mem_nhdsWithin.mpr ⟨Iio m,isOpen_Iio,hsm,?_⟩;intro t ⟨ht1,ht2⟩;exact ⟨ht2.1,le_of_lt ht1⟩
    have hf':=(hf s ⟨hs.1,hsm.le⟩).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun t ht=>h1 ht) (h1 ⟨hs.1,hsm.le⟩)
    rw [← h1 ⟨hs.1,hsm.le⟩] at hf';exact hf'.mono_of_mem_nhdsWithin h5
  · have hf':=(hf s ⟨ham,le_rfl⟩).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun t ht=>h1 ht) (h1 ⟨ham,le_rfl⟩)
    have hg':=(hg s ⟨le_rfl,hmb⟩).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun t ht=>h2 ht) (h2 ⟨le_rfl,hmb⟩)
    have h6:vf s (f s)=vf s (h s):=by simp [h]
    have h7:vf s (g s)=vf s (h s):=by simp [h,hfg]
    rw [h6] at hf';rw [h7] at hg';rw [h0];exact hf'.union hg'
  · have h5:Icc m b ∈ 𝓝[Icc a b] s:=by
      refine mem_nhdsWithin.mpr ⟨Ioi m,isOpen_Ioi,hms,?_⟩;intro t ⟨ht1,ht2⟩;exact ⟨le_of_lt ht1,ht2.2⟩
    have hg':=(hg s ⟨hms.le,hs.2⟩).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun t ht=>h2 ht) (h2 ⟨hms.le,hs.2⟩)
    rw [← h2 ⟨hms.le,hs.2⟩] at hg';exact hg'.mono_of_mem_nhdsWithin h5
lemma D141 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (v:E) (s : ℝ) :
    HasDerivWithinAt f v (Icc 0 (0 : ℝ)) s:=by
  by_cases hs:s=0
  · subst hs
    have h0:Icc (0 : ℝ) 0 \ {0}=∅:=(by ext x;simp only [mem_diff,mem_Icc,mem_singleton_iff,mem_empty_iff_false,iff_false,not_and];intro h1 h2;exact h2 (le_antisymm h1.2 h1.1));rw [hasDerivWithinAt_iff_tendsto_slope,h0,nhdsWithin_empty];exact tendsto_bot
  · have h3:(∅ : Set ℝ) ∈ 𝓝[Icc (0 : ℝ) 0 \ {s}] s:=by
      rw [mem_nhdsWithin];refine ⟨{0}ᶜ,isClosed_singleton.isOpen_compl,hs,?_⟩;intro x ⟨hx0,hxIcc,_⟩;exact absurd (le_antisymm hxIcc.2 hxIcc.1) hx0
    have h4 : 𝓝[Icc (0 : ℝ) 0 \ {s}] s=⊥:=Filter.empty_mem_iff_bot.mp h3;rw [hasDerivWithinAt_iff_tendsto_slope,h4];exact tendsto_bot
lemma D142 {n : ℕ} (hn:2 ≤ n) (F : ℂ[X]) (hFm:F.Monic) (hFd:F.natDegree=n) (hFc:F.coeff (n - 1)=0) (hFcv:∀ x : ℂ,F.derivative.IsRoot x → ‖F.eval x‖ ≤ 1)
    {R₀ : ℝ} (hR₀_pos:0 < R₀) (hR₀_lt1:R₀ < 1) :
    ∃ R_coeff : ℝ,0 < R_coeff ∧ ∀ β ∈ closedBall (0 : ℂ) R₀,∃ y : ℝ → Fin (n - 1) → ℂ,y 0=coeffsOf n F ∧ (∀ s ∈ Icc (0 : ℝ) 1,‖y s‖ ≤ R_coeff) ∧ (∀ s ∈ Icc (0 : ℝ) 1,HasDerivWithinAt y (β • remCoeffs (y s)) (Icc 0 1) s):=by
  have h0:0 ≤ (1 - R₀)⁻¹:=inv_nonneg.mpr (sub_pos.mpr hR₀_lt1).le;obtain ⟨R_coeff,h29,h30⟩:=D125 hn (M:=(1 - R₀)⁻¹) h0;obtain ⟨_,v,h31,h32⟩:=D138 hn F hFm hFd hFc hFcv;have h2:∀ j,‖v j‖ ≤ 1:=fun j=>(h31 j).2.2
  have h3:‖coeffsOf n F‖ ≤ R_coeff:=by
    apply h30;have h4:=h32 0
    have h5:‖(0 : ℂ)‖ ≤ R₀:=by simpa using hR₀_pos.le
    intro x hx
    exact D139 hn hR₀_lt1 h5 h2
      (left_mem_Icc.mpr zero_le_one) h4 x hx
  let h6 : ℝ:=R_coeff+1;have hrem_cont:Continuous (remCoeffs (n:=n)):=(D96 hn).continuous
  obtain ⟨L_raw,h33⟩:=(isCompact_closedBall (0:Fin (n - 1) → ℂ) h6).exists_bound_of_continuousOn
    hrem_cont.continuousOn
  obtain ⟨K_vf,hK_vf⟩:=D129
    (D97 hn) (0:Fin (n - 1) → ℂ) h6
  let h7 : ℝ≥0:=⟨max L_raw 1,by positivity⟩
  let N : ℕ:=Nat.ceil (h7 : ℝ)+1
  have hN_pos:0 < N:=by positivity
  have h8:(h7 : ℝ) ≤ N:=le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_succ _);refine ⟨R_coeff,h29,fun β hβ=>?_⟩;rw [mem_closedBall_zero_iff] at hβ
  have h9:∀ k : ℕ,k ≤ N → ∃ y : ℝ → Fin (n - 1) → ℂ,y 0=coeffsOf n F ∧ (∀ s ∈ Icc (0 : ℝ) ((k : ℝ) / (N : ℝ)),‖y s‖ ≤ R_coeff) ∧ (∀ s ∈ Icc (0 : ℝ) ((k : ℝ) / (N : ℝ)),HasDerivWithinAt y (β • remCoeffs (y s)) (Icc 0 ((k : ℝ) / (N : ℝ))) s):=by
    intro k hkN
    induction k with
    | zero =>
      refine ⟨fun _=>coeffsOf n F,rfl,fun _ _=>h3,fun s hs=>?_⟩;simp only [Nat.cast_zero,zero_div] at hs ⊢;have hs0:s=0:=le_antisymm hs.2 hs.1;subst hs0;exact D141 _ _ 0
    | succ k ih =>
      obtain ⟨y_prev,hy0,h35,h36⟩:=ih (Nat.le_of_succ_le hkN);let h11 : ℝ:=(k : ℝ) / (N : ℝ);let h12 : ℝ:=((k+1 : ℕ) : ℝ) / (N : ℝ);have h13:h11 ≤ h12:=div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (Nat.cast_nonneg N);have h14:(0 : ℝ) ≤ h11:=div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N)
      have h15:h12 ≤ 1:=by
        dsimp only [h12];rw [div_le_one (by positivity)]
        exact_mod_cast hkN
      let t₀:Icc h11 h12:=⟨h11,left_mem_Icc.mpr h13⟩;let x₀:Fin (n - 1) → ℂ:=y_prev h11;have h16:‖x₀‖ ≤ R_coeff:=h35 h11 ⟨h14,le_rfl⟩
      have h17:closedBall x₀ ((1 : ℝ≥0) : ℝ) ⊆ closedBall (0:Fin (n - 1) → ℂ) h6:=by
        intro z hz;rw [mem_closedBall_iff_norm] at hz;rw [mem_closedBall_zero_iff]
        calc ‖z‖ ≤ ‖z - x₀‖+‖x₀‖:=by simpa using norm_add_le (z - x₀) x₀
          _ ≤ 1+R_coeff:=add_le_add hz h16
          _ = h6:=by dsimp [h6];ring
      let vf : ℝ → (Fin (n - 1) → ℂ) → (Fin (n - 1) → ℂ):=fun _ x=>β • remCoeffs x
      have hPL:IsPicardLindelof vf t₀ x₀ 1 0 h7 K_vf:={
        lipschitzOnWith:=fun _ _=>by
          refine LipschitzOnWith.of_dist_le_mul fun x hx y hy=>?_;rw [dist_eq_norm,dist_eq_norm];dsimp only [vf];rw [← smul_sub,norm_smul]
          have hβ1:‖β‖ ≤ 1:=by linarith
          have hl:=hK_vf.dist_le_mul x (h17 hx) y (h17 hy);rw [dist_eq_norm,dist_eq_norm] at hl
          calc ‖β‖*‖remCoeffs x - remCoeffs y‖
              ≤ 1*((K_vf : ℝ)*‖x - y‖):=mul_le_mul hβ1 hl (norm_nonneg _) zero_le_one
            _ = (K_vf : ℝ)*‖x - y‖:=one_mul _
        continuousOn:=fun _ _=>continuousOn_const
        norm_le:=fun _ _ x hx=>by
          dsimp only [vf];rw [norm_smul]
          have hβ1:‖β‖ ≤ 1:=by linarith
          have hr1:‖remCoeffs x‖ ≤ L_raw:=h33 x (h17 hx)
          calc ‖β‖*‖remCoeffs x‖ ≤ 1*(h7 : ℝ) :=
                mul_le_mul hβ1 (hr1.trans (le_max_left _ _)) (norm_nonneg _) zero_le_one
            _ = (h7 : ℝ):=one_mul _
        mul_max_le:=by
          have h19:max (h12 - t₀) (t₀ - h11)=1 / (N : ℝ):=by
            dsimp only [t₀,h11,h12];have h1:((k+1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ)=1 / (N : ℝ):=(by push_cast;ring);rw [h1,sub_self,max_eq_left (by positivity)]
          rw [h19]
          have hN0:(0 : ℝ) < (N : ℝ):=by exact_mod_cast hN_pos
          calc (h7 : ℝ)*(1 / (N : ℝ))=(h7 : ℝ) / (N : ℝ):=by ring
            _ ≤ 1:=(div_le_one hN0).mpr h8
            _ = ((1 : ℝ≥0) : ℝ) - ((0 : ℝ≥0) : ℝ):=by norm_num
      }
      obtain ⟨α,hα0,hα_ode⟩:=hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀;let h21 : ℝ → Fin (n - 1) → ℂ:=fun s=>if s ≤ h11 then y_prev s else α s;have h22:=D140 h14 h13 (hα0.symm) h36 hα_ode;have h23:ContinuousOn h21 (Icc 0 h12):=fun s hs=>(h22 s hs).continuousWithinAt;have h24:h21 0=coeffsOf n F:=(by dsimp only [h21];rw [if_pos h14,hy0])
      have h25:critPoly (h21 0)=∏ j:Fin (n - 1),(X - C (mobiusValC β (v j) 0)):=(by rw [h24];exact h32 β)
      have h26:=D137 hn hR₀_lt1 hβ (le_trans h14 h13) h15
        h23 h22 h2 h25
      have h27:∀ s ∈ Icc (0 : ℝ) h12,‖h21 s‖ ≤ R_coeff:=by
        intro s hs;apply h30;intro x hx
        exact D139 hn hR₀_lt1 hβ h2 ⟨hs.1,hs.2.trans h15⟩
          (h26 s hs) x hx
      exact ⟨h21,h24,h27,h22⟩
  obtain ⟨y,hy0,h35,h36⟩:=h9 N le_rfl;have hNN:(N : ℝ) / (N : ℝ)=1:=div_self (Nat.cast_ne_zero.mpr hN_pos.ne');rw [hNN] at h35 h36;exact ⟨y,hy0,h35,h36⟩
lemma D143 {n : ℕ} (hn:2 ≤ n) {β : ℂ} (hβ:‖β‖ ≤ 1)
    {b : ℝ} (hb0:0 ≤ b)
    {y₁ y₂ : ℝ → Fin (n - 1) → ℂ}
    (h1_0:y₁ 0=y₂ 0)
    (h1_ode:∀ s ∈ Icc (0 : ℝ) b,HasDerivWithinAt y₁ (β • remCoeffs (y₁ s)) (Icc 0 b) s)
    (h2_ode:∀ s ∈ Icc (0 : ℝ) b,HasDerivWithinAt y₂ (β • remCoeffs (y₂ s)) (Icc 0 b) s) :
    ∀ s ∈ Icc (0 : ℝ) b,y₁ s=y₂ s:=by
  have h0:ContinuousOn y₁ (Icc 0 b):=fun s hs=>(h1_ode s hs).continuousWithinAt;have h1:ContinuousOn y₂ (Icc 0 b):=fun s hs=>(h2_ode s hs).continuousWithinAt;obtain ⟨B₁,h9⟩:=isCompact_Icc.exists_bound_of_continuousOn h0;obtain ⟨B₂,hB₂⟩:=isCompact_Icc.exists_bound_of_continuousOn h1;let B : ℝ:=max (max B₁ B₂) 1
  obtain ⟨K,hK⟩:=D129
    (D97 hn) (0:Fin (n - 1) → ℂ) B
  have hK':LipschitzOnWith K (fun x:Fin (n - 1) → ℂ=>β • remCoeffs (n:=n) x) (closedBall (0:Fin (n - 1) → ℂ) B):=by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy=>?_;rw [dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul];have hl:=hK.dist_le_mul x hx y hy;rw [dist_eq_norm,dist_eq_norm] at hl
    calc ‖β‖*‖remCoeffs x - remCoeffs y‖ ≤ 1*((K : ℝ)*‖x - y‖) :=
          mul_le_mul hβ hl (norm_nonneg _) zero_le_one
      _ = (K : ℝ)*‖x - y‖:=one_mul _
  have h2:∀ t ∈ Ico (0 : ℝ) b,y₁ t ∈ closedBall (0:Fin (n - 1) → ℂ) B:=fun t ht=>by
    rw [mem_closedBall_zero_iff];exact le_trans (h9 t (Ico_subset_Icc_self ht)) (le_trans (le_max_left _ _) (le_max_left _ _))
  have h3:∀ t ∈ Ico (0 : ℝ) b,y₂ t ∈ closedBall (0:Fin (n - 1) → ℂ) B:=fun t ht=>by
    rw [mem_closedBall_zero_iff];exact le_trans (hB₂ t (Ico_subset_Icc_self ht)) (le_trans (le_max_right _ _) (le_max_left _ _))
  have h4:∀ t ∈ Ico (0 : ℝ) b,HasDerivWithinAt y₁ (β • remCoeffs (y₁ t)) (Ici t) t:=by
    intro t ht;have h5:Icc (0 : ℝ) b ∈ 𝓝[Ici t] t:=(by refine mem_nhdsWithin.mpr ⟨Iio b,isOpen_Iio,ht.2,?_⟩;rintro u ⟨hu1,hu2⟩;exact ⟨le_trans ht.1 hu2,le_of_lt hu1⟩);exact (h1_ode t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin h5
  have h6:∀ t ∈ Ico (0 : ℝ) b,HasDerivWithinAt y₂ (β • remCoeffs (y₂ t)) (Ici t) t:=by
    intro t ht;have h5:Icc (0 : ℝ) b ∈ 𝓝[Ici t] t:=(by refine mem_nhdsWithin.mpr ⟨Iio b,isOpen_Iio,ht.2,?_⟩;rintro u ⟨hu1,hu2⟩;exact ⟨le_trans ht.1 hu2,le_of_lt hu1⟩);exact (h2_ode t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin h5
  have h7:=dist_le_of_trajectories_ODE_of_mem (v:=fun _ (y:Fin (n - 1) → ℂ)=>β • remCoeffs (n:=n) y) (s:=fun _=>closedBall (0:Fin (n - 1) → ℂ) B) (fun _ _=>hK') h0 h4 h2 h1 h6 h3 (by rw [h1_0,dist_self]);intro s hs
  rcases hs.2.eq_or_lt' with rfl | hsb
  · rcases eq_or_lt_of_le hb0 with rfl | hb_pos
    · exact h1_0
    · haveI:(𝓝[Ico (0 : ℝ) b] b).NeBot:=mem_closure_iff_nhdsWithin_neBot.mp (by
        rw [closure_Ico hb_pos.ne];exact right_mem_Icc.mpr hb0)
      exact tendsto_nhds_unique
        ((h0 b (right_mem_Icc.mpr hb0)).mono_left (nhdsWithin_mono _ Ico_subset_Icc_self))
        (((h1 b (right_mem_Icc.mpr hb0)).mono_left (nhdsWithin_mono _ Ico_subset_Icc_self)).congr'
          (eventually_nhdsWithin_of_forall fun t ht=>(dist_le_zero.mp (by simpa only [zero_mul] using h7 t (Ico_subset_Icc_self ht))).symm))
  · exact dist_le_zero.mp (by simpa only [zero_mul] using h7 s ⟨hs.1,hsb.le⟩)
lemma D144 {n : ℕ} (hn:2 ≤ n) (β : ℂ)
    {y : ℝ → Fin (n - 1) → ℂ} (hy_cont:ContinuousOn y (Icc 0 1)) :
    ∃ z : ℝ → Fin (n - 1) → ℂ,z 0=0 ∧ (∀ s ∈ Icc (0 : ℝ) 1,HasDerivWithinAt z
        (remCoeffs (y s)+β • (fderiv ℂ remCoeffs (y s) (z s))) (Icc 0 1) s):=by
  let h0 : ℝ → (Fin (n - 1) → ℂ) →L[ℂ] (Fin (n - 1) → ℂ):=fun s =>
    β • fderiv ℂ (remCoeffs (n:=n)) (y s)
  let c₀ : ℝ → (Fin (n - 1) → ℂ):=fun s=>remCoeffs (y s);have hrem_cd:ContDiff ℂ 2 (remCoeffs (n:=n)):=D95 hn;have hfderiv_cont:Continuous (fun x:Fin (n - 1) → ℂ=>fderiv ℂ (remCoeffs (n:=n)) x):=hrem_cd.continuous_fderiv (by simp)
  have hL_cont:ContinuousOn (fun s=>h0 s) (Icc 0 1):=(by dsimp only [h0];exact (continuousOn_const (c:=β)).smul (hfderiv_cont.continuousOn.comp hy_cont (mapsTo_univ _ _)));have hc₀_cont:ContinuousOn c₀ (Icc 0 1):=(D96 hn).continuous.continuousOn.comp hy_cont (mapsTo_univ _ _);obtain ⟨K_op,h22⟩:=isCompact_Icc.exists_bound_of_continuousOn hL_cont;obtain ⟨C₀,hC₀⟩:=isCompact_Icc.exists_bound_of_continuousOn hc₀_cont
  let Knn : ℝ≥0:=⟨max K_op 1,by positivity⟩
  let vf : ℝ → (Fin (n - 1) → ℂ) → (Fin (n - 1) → ℂ):=fun s z=>c₀ s+h0 s z;let N : ℕ:=2*Nat.ceil (Knn : ℝ)+2
  have hN_pos:0 < N:=by positivity
  have h3:2*(Knn : ℝ) ≤ N:=by
    have h1:(Knn : ℝ) ≤ Nat.ceil (Knn : ℝ):=Nat.le_ceil _;have h2:(2 : ℝ)*Nat.ceil (Knn : ℝ) ≤ N:=(by exact_mod_cast (by omega:2*Nat.ceil (Knn : ℝ) ≤ 2*Nat.ceil (Knn : ℝ)+2))
    linarith
  have h4:∀ k : ℕ,k ≤ N → ∃ z : ℝ → Fin (n - 1) → ℂ,z 0=0 ∧ ∀ s ∈ Icc (0 : ℝ) ((k : ℝ) / (N : ℝ)),HasDerivWithinAt z (vf s (z s)) (Icc 0 ((k : ℝ) / (N : ℝ))) s:=by
    intro k hkN
    induction k with
    | zero =>
      refine ⟨fun _=>0,rfl,fun s hs=>?_⟩;simp only [Nat.cast_zero,zero_div] at hs ⊢;have h5:s=0:=le_antisymm hs.2 hs.1;subst h5;exact D141 _ _ 0
    | succ k ih =>
      obtain ⟨z_prev,hz0,h25⟩:=ih (Nat.le_of_succ_le hkN);let h6 : ℝ:=(k : ℝ) / (N : ℝ);let h7 : ℝ:=((k+1 : ℕ) : ℝ) / (N : ℝ);have h8:h6 ≤ h7:=div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (Nat.cast_nonneg N);have h9:(0 : ℝ) ≤ h6:=div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N)
      have h10:h7 ≤ 1:=(by dsimp only [h7];rw [div_le_one (by positivity)];exact_mod_cast hkN);let t₀:Icc h6 h7:=⟨h6,left_mem_Icc.mpr h8⟩;let x₀:Fin (n - 1) → ℂ:=z_prev h6;let C₁ : ℝ:=max C₀ 0+(Knn : ℝ)*‖x₀‖
      let R_step : ℝ≥0:=⟨max (2*C₁ / (N : ℝ)) 1,by positivity⟩
      let h11 : ℝ≥0:=⟨C₁+(Knn : ℝ)*(R_step : ℝ),by positivity⟩
      have hPL:IsPicardLindelof vf t₀ x₀ R_step 0 h11 Knn:={
        lipschitzOnWith:=fun s hs=>by
          have h12:s ∈ Icc (0 : ℝ) 1:=⟨le_trans h9 hs.1,hs.2.trans h10⟩;refine LipschitzOnWith.of_dist_le_mul fun x _ y _=>?_;rw [dist_eq_norm,dist_eq_norm];dsimp only [vf];rw [add_sub_add_left_eq_sub,← map_sub]
          exact (ContinuousLinearMap.le_opNorm (h0 s) (x - y)).trans
            (mul_le_mul_of_nonneg_right ((h22 s h12).trans (le_max_left _ _)) (norm_nonneg _))
        continuousOn:=fun x _=>by
          have h13:Icc h6 h7 ⊆ Icc (0 : ℝ) 1:=fun s hs=>⟨le_trans h9 hs.1,hs.2.trans h10⟩;refine (hc₀_cont.mono h13).add ?_;exact (hL_cont.mono h13).clm_apply continuousOn_const
        norm_le:=fun s hs x hx=>by
          have h12:s ∈ Icc (0 : ℝ) 1:=⟨le_trans h9 hs.1,hs.2.trans h10⟩;rw [mem_closedBall_iff_norm] at hx
          have h14:‖x‖ ≤ ‖x₀‖+(R_step : ℝ):=by
            calc ‖x‖=‖(x - x₀)+x₀‖:=by ring_nf
              _ ≤ ‖x - x₀‖+‖x₀‖:=norm_add_le _ _
              _ ≤ (R_step : ℝ)+‖x₀‖:=add_le_add hx le_rfl
              _ = ‖x₀‖+(R_step : ℝ):=by ring
          dsimp only [vf]
          calc ‖c₀ s+(h0 s) x‖ ≤ ‖c₀ s‖+‖(h0 s) x‖:=norm_add_le _ _
            _ ≤ C₀+‖h0 s‖*‖x‖:=add_le_add (hC₀ s h12) (ContinuousLinearMap.le_opNorm _ _)
            _ ≤ max C₀ 0+(Knn : ℝ)*(‖x₀‖+(R_step : ℝ)):=by
                refine add_le_add (le_max_left _ _) ?_;exact mul_le_mul ((h22 s h12).trans (le_max_left _ _)) h14 (norm_nonneg _) (by positivity)
            _ = (h11 : ℝ):=by change _ = C₁+(Knn : ℝ)*(R_step : ℝ);dsimp only [C₁];ring
        mul_max_le:=by
          have h13:max (h7 - t₀) (t₀ - h6)=1 / (N : ℝ):=by
            dsimp only [t₀,h6,h7]
            have h1:((k+1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ)=1 / (N : ℝ):=by push_cast;ring
            rw [h1,sub_self,max_eq_left (by positivity)]
          rw [h13]
          have hN0:(0 : ℝ) < (N : ℝ):=by exact_mod_cast hN_pos
          have h1:C₁*(1 / (N : ℝ)) ≤ (R_step : ℝ) / 2:=(by have hle:2*C₁ / (N : ℝ) ≤ (R_step : ℝ):=le_max_left _ _;linarith [show C₁*(1 / (N : ℝ))=(2*C₁ / (N : ℝ)) / 2 by ring])
          have h2:(Knn : ℝ)*(R_step : ℝ)*(1 / (N : ℝ)) ≤ (R_step : ℝ) / 2:=by
            have hKN:(Knn : ℝ) / (N : ℝ) ≤ 1 / 2:=(by rw [div_le_div_iff₀ hN0 zero_lt_two];linarith)
            calc (Knn : ℝ)*(R_step : ℝ)*(1 / (N : ℝ))=((Knn : ℝ) / (N : ℝ))*(R_step : ℝ):=by ring
              _ ≤ (1 / 2)*(R_step : ℝ):=mul_le_mul_of_nonneg_right hKN (R_step.2)
              _ = (R_step : ℝ) / 2:=by ring
          calc (h11 : ℝ)*(1 / (N : ℝ))
              = C₁*(1 / (N : ℝ))+(Knn : ℝ)*(R_step : ℝ)*(1 / (N : ℝ)):=by rw [show (h11 : ℝ)=C₁+(Knn : ℝ)*(R_step : ℝ) from rfl];ring
            _ ≤ (R_step : ℝ) / 2+(R_step : ℝ) / 2:=add_le_add h1 h2
            _ = ((R_step : ℝ≥0) : ℝ) - ((0 : ℝ≥0) : ℝ):=by norm_num
      }
      obtain ⟨α,hα0,hα_ode⟩:=hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀;let h18 : ℝ → Fin (n - 1) → ℂ:=fun s=>if s ≤ h6 then z_prev s else α s;have h19:=D140 h9 h8 (hα0.symm) h25 hα_ode
      have h20:h18 0=0:=by dsimp only [h18];rw [if_pos h9,hz0]
      exact ⟨h18,h20,h19⟩
  obtain ⟨z,hz0,h25⟩:=h4 N le_rfl;have hNN:(N : ℝ) / (N : ℝ)=1:=div_self (Nat.cast_ne_zero.mpr hN_pos.ne');rw [hNN] at h25
  exact ⟨z,hz0,fun s hs=>by
    have hd:=h25 s hs
    simpa [vf,c₀,h0] using hd⟩
lemma D145 {n : ℕ} (hn:2 ≤ n) (F : ℂ[X]) (hFm:F.Monic) (hFd:F.natDegree=n) (hFc:F.coeff (n - 1)=0) (hFcv:∀ x : ℂ,F.derivative.IsRoot x → ‖F.eval x‖ ≤ 1)
    {R₀ : ℝ} (hR₀_pos:0 < R₀) (hR₀_lt1:R₀ < 1) :
    ∃ (R_coeff : ℝ) (a : ℂ → Fin (n - 1) → ℂ) (cF v:Fin (n - 1) → ℂ),0 < R_coeff ∧ (∀ j:Fin (n - 1),F.derivative.IsRoot (cF j) ∧ v j=F.eval (cF j) ∧ ‖v j‖ ≤ 1) ∧ a 0=coeffsOf n F ∧ (∀ β ∈ closedBall (0 : ℂ) R₀,‖a β‖ ≤ R_coeff) ∧ (∀ β ∈ closedBall (0 : ℂ) R₀,critPoly (a β)=∏ j:Fin (n - 1),(X - C (mobiusValC β (v j) 1))) ∧ polyOf (a 0)=F ∧ DifferentiableOn ℂ a (ball (0 : ℂ) R₀) ∧ (∀ β ∈ closedBall (0 : ℂ) R₀,∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t : ℝ=>a ((t : ℂ)*β)) (β • remCoeffs (a ((s : ℂ)*β))) (Icc 0 1) s) ∧
      (∀ β ∈ ball (0 : ℂ) R₀,∀ k:Fin (n - 1),HasDerivAt (fun w=>a w k) (remCoeffs (a β) k) β):=by
  classical
  obtain ⟨R_coeff,h57,hex⟩:=D142 hn F hFm hFd hFc hFcv hR₀_pos hR₀_lt1;obtain ⟨cF,v,h59,h60⟩:=D138 hn F hFm hFd hFc hFcv;let h0 : ℂ → ℝ → Fin (n - 1) → ℂ:=fun β=>if h:β ∈ closedBall (0 : ℂ) R₀ then (hex β h).choose else fun _=>coeffsOf n F
  have h3:∀ β (hβ:β ∈ closedBall (0 : ℂ) R₀),h0 β 0=coeffsOf n F ∧ (∀ s ∈ Icc (0 : ℝ) 1,‖h0 β s‖ ≤ R_coeff) ∧ (∀ s ∈ Icc (0 : ℝ) 1,HasDerivWithinAt (h0 β) (β • remCoeffs (h0 β s)) (Icc 0 1) s):=fun β hβ=>by dsimp only [h0];rw [dif_pos hβ];exact (hex β hβ).choose_spec
  let a : ℂ → Fin (n - 1) → ℂ:=fun β=>h0 β 1;have h4:(0 : ℂ) ∈ closedBall (0 : ℂ) R₀:=mem_closedBall_zero_iff.mpr (by rw [norm_zero];exact hR₀_pos.le)
  have h5:a 0=coeffsOf n F:=D143 (y₂:=fun _ => coeffsOf n F) hn (by simp) zero_le_one (h3 0 h4).1 (h3 0 h4).2.2
      (fun s _=>by rw [zero_smul];exact hasDerivWithinAt_const s _ _) 1 (right_mem_Icc.mpr zero_le_one)
  have h6:∀ β ∈ closedBall (0 : ℂ) R₀,critPoly (a β)=∏ j:Fin (n - 1),(X - C (mobiusValC β (v j) 1)):=fun β hβ =>
    D137 hn hR₀_lt1 (mem_closedBall_zero_iff.mp hβ) zero_le_one le_rfl
      (fun s hs=>((h3 β hβ).2.2 s hs).continuousWithinAt) (h3 β hβ).2.2 (fun j=>(h59 j).2.2)
      (by rw [(h3 β hβ).1];exact h60 β) 1 (right_mem_Icc.mpr zero_le_one)
  have hrem_cont:Continuous (remCoeffs (n:=n)):=(D96 hn).continuous;obtain ⟨L_rem,h61⟩:=(isCompact_closedBall (0:Fin (n - 1) → ℂ) R_coeff).exists_bound_of_continuousOn hrem_cont.continuousOn;obtain ⟨K_rem,hK_rem⟩:=D129 (D97 hn) (0:Fin (n - 1) → ℂ) R_coeff;have hfd_cont:Continuous (fun x:Fin (n - 1) → ℂ=>fderiv ℂ (remCoeffs (n:=n)) x):=(D95 hn).continuous_fderiv (by simp);have h7:ContDiff ℂ 1 (fun x:Fin (n - 1) → ℂ=>fderiv ℂ (remCoeffs (n:=n)) x):=(D95 hn).fderiv_right (by norm_num);obtain ⟨K_fd,hK_fd⟩:=D129 h7 (0:Fin (n - 1) → ℂ) R_coeff;obtain ⟨M_fd,h62⟩:=(isCompact_closedBall (0:Fin (n - 1) → ℂ) R_coeff).exists_bound_of_continuousOn hfd_cont.continuousOn
  have h8:∀ {t : ℝ},t ∈ Ico (0 : ℝ) 1 → Icc (0 : ℝ) 1 ∈ 𝓝[Ici t] t:=fun ht =>
    mem_nhdsWithin.mpr ⟨Iio 1,isOpen_Iio,ht.2,fun u hu=>⟨le_trans ht.1 hu.2,le_of_lt hu.1⟩⟩
  have h9:∀ β₁ ∈ closedBall (0 : ℂ) R₀,∀ β₂ ∈ closedBall (0 : ℂ) R₀,∀ s ∈ Icc (0 : ℝ) 1,‖h0 β₁ s - h0 β₂ s‖ ≤ gronwallBound 0 K_rem (max L_rem 0*‖β₁ - β₂‖) s:=by
    intro β₁ hβ₁ β₂ hβ₂ s hs;have hp1:=h3 β₁ hβ₁;have hp2:=h3 β₂ hβ₂
    have hK':LipschitzOnWith K_rem (fun x:Fin (n - 1) → ℂ=>β₁ • remCoeffs (n:=n) x) (closedBall (0:Fin (n - 1) → ℂ) R_coeff):=LipschitzOnWith.of_dist_le_mul fun x hx y hy=>by
      rw [dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul];have hl:=hK_rem.dist_le_mul x hx y hy;rw [dist_eq_norm,dist_eq_norm] at hl;exact (mul_le_mul (by rw [mem_closedBall_zero_iff] at hβ₁;linarith) hl (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h10:=dist_le_of_approx_trajectories_ODE_of_mem
      (v:=fun _ (x:Fin (n - 1) → ℂ)=>β₁ • remCoeffs (n:=n) x)
      (s:=fun _=>closedBall (0:Fin (n - 1) → ℂ) R_coeff)
      (fun _ _=>hK')
      (fun t ht=>(hp1.2.2 t ht).continuousWithinAt) (fun t ht=>(hp1.2.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (h8 ht))
      (fun _ _=>by rw [dist_self]) (fun t ht=>mem_closedBall_zero_iff.mpr (hp1.2.1 t (Ico_subset_Icc_self ht)))
      (fun t ht=>(hp2.2.2 t ht).continuousWithinAt) (fun t ht=>(hp2.2.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (h8 ht))
      (fun t ht=>by
        rw [dist_eq_norm,← sub_smul,norm_smul,norm_sub_rev]
        exact (mul_le_mul_of_nonneg_left ((h61 _ (mem_closedBall_zero_iff.mpr (hp2.2.1 t (Ico_subset_Icc_self ht)))).trans (le_max_left L_rem 0)) (norm_nonneg _)).trans_eq (mul_comm _ _))
      (fun t ht=>mem_closedBall_zero_iff.mpr (hp2.2.1 t (Ico_subset_Icc_self ht))) (by rw [hp1.1,hp2.1,dist_self])
    have h11:=h10 s hs;rwa [dist_eq_norm,sub_zero,zero_add] at h11
  have ha_diff:DifferentiableOn ℂ a (ball (0 : ℂ) R₀):=by
    intro β₀ hβ₀;have h12:=ball_subset_closedBall hβ₀;have hp0:=h3 β₀ h12;have hc0:ContinuousOn (h0 β₀) (Icc 0 1):=fun s hs=>(hp0.2.2 s hs).continuousWithinAt;obtain ⟨z,hz0,h64⟩:=D144 hn β₀ hc0
    let h14 : ℝ≥0:=⟨max M_fd 0,by positivity⟩
    let h15 : ℝ:=if (K_rem : ℝ)=0 then max L_rem 0 else max L_rem 0 / (K_rem : ℝ)*(Real.exp (K_rem : ℝ) - 1)
    have h16:0 ≤ h15:=by
      dsimp [h15];split_ifs with hK0
      · exact le_max_right _ _
      · have:0 < (K_rem : ℝ):=lt_of_le_of_ne K_rem.2 (Ne.symm hK0)
        have:0 ≤ Real.exp (K_rem : ℝ) - 1:=sub_nonneg.mpr (Real.one_le_exp (by positivity));positivity
    have h17:∀ β ∈ ball (0 : ℂ) R₀,∀ s ∈ Icc (0 : ℝ) 1,‖h0 β s - h0 β₀ s‖ ≤ h15*‖β - β₀‖:=fun β hβ s hs=>by
      have h1:=h9 β (ball_subset_closedBall hβ) β₀ h12 s hs
      by_cases hK0:(K_rem : ℝ)=0
      · simp only [gronwallBound_K0,hK0,zero_add,h15,↓reduceIte] at h1 ⊢
        exact h1.trans ((mul_le_mul_of_nonneg_left hs.2 (by positivity)).trans_eq (mul_one _))
      · simp only [gronwallBound_of_K_ne_0 hK0,zero_mul,zero_add,h15,hK0,↓reduceIte] at h1 ⊢
        have h19:0 < (K_rem : ℝ):=lt_of_le_of_ne K_rem.2 (Ne.symm hK0)
        have h20:Real.exp ((K_rem : ℝ)*s) - 1 ≤ Real.exp (K_rem : ℝ) - 1:=by gcongr;nlinarith [hs.2]
        exact (h1.trans (mul_le_mul_of_nonneg_left h20 (by positivity))).trans_eq (by ring)
    let h21 : ℝ:=(K_rem : ℝ)*h15+(K_fd : ℝ)*h15^2;let h22 : ℝ:=if (h14 : ℝ)=0 then h21 else h21 / (h14 : ℝ)*(Real.exp (h14 : ℝ) - 1)
    have h23:0 ≤ h21:=by positivity
    have h24:∀ β ∈ ball (0 : ℂ) R₀,‖a β - a β₀ - (β - β₀) • z 1‖ ≤ h22*‖β - β₀‖^2:=fun β hβ=>by
      let h : ℂ:=β - β₀;let E : ℝ → Fin (n - 1) → ℂ:=fun s=>(h0 β s - h0 β₀ s) - h • z s;have hpβ:=h3 β (ball_subset_closedBall hβ);let h25 : ℝ → (Fin (n - 1) → ℂ) → (Fin (n - 1) → ℂ):=fun s w=>β₀ • fderiv ℂ (remCoeffs (n:=n)) (h0 β₀ s) w
      have h26:∀ t ∈ Ico (0 : ℝ) 1,LipschitzOnWith h14 (h25 t) univ:=fun t ht=>LipschitzOnWith.of_dist_le_mul fun w₁ _ w₂ _=>by
        rw [dist_eq_norm,dist_eq_norm];dsimp [h25];rw [← smul_sub,norm_smul,← map_sub];have hfd_n:=h62 _ (mem_closedBall_zero_iff.mpr (hp0.2.1 t (Ico_subset_Icc_self ht)))
        exact (mul_le_mul (by rw [mem_closedBall_zero_iff] at h12;linarith) (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) zero_le_one).trans
          (by rw [one_mul];exact mul_le_mul_of_nonneg_right (hfd_n.trans (le_max_left _ _)) (norm_nonneg _))
      let E' : ℝ → Fin (n - 1) → ℂ:=fun s=>(β • remCoeffs (h0 β s) - β₀ • remCoeffs (h0 β₀ s)) - h • (remCoeffs (h0 β₀ s)+β₀ • fderiv ℂ (remCoeffs (n:=n)) (h0 β₀ s) (z s))
      have h27:∀ t ∈ Ico (0 : ℝ) 1,HasDerivWithinAt E (E' t) (Ici t) t:=fun t ht =>
        (((hpβ.2.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (h8 ht)).sub
          ((hp0.2.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (h8 ht))).sub
          (((h64 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (h8 ht)).const_smul h)
      have h28:∀ t ∈ Ico (0 : ℝ) 1,dist (E' t) (h25 t (E t)) ≤ h21*‖h‖^2:=fun t ht=>by
        have ht1:=Ico_subset_Icc_self ht
        have heq:E' t - h25 t (E t)=h • (remCoeffs (h0 β t) - remCoeffs (h0 β₀ t))+β₀ • (remCoeffs (h0 β t) - remCoeffs (h0 β₀ t) - fderiv ℂ (remCoeffs (n:=n)) (h0 β₀ t) (h0 β t - h0 β₀ t)):=(by dsimp [E',h25,E,h];ext k;simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ContinuousLinearMap.map_sub,ContinuousLinearMap.map_smul];ring)
        rw [dist_eq_norm,heq];have h31:h0 β t ∈ closedBall (0:Fin (n - 1) → ℂ) R_coeff:=mem_closedBall_zero_iff.mpr (hpβ.2.1 t ht1);have h32:h0 β₀ t ∈ closedBall (0:Fin (n - 1) → ℂ) R_coeff:=mem_closedBall_zero_iff.mpr (hp0.2.1 t ht1);have h33:=h17 β hβ t ht1;have hT1:‖h • (remCoeffs (h0 β t) - remCoeffs (h0 β₀ t))‖ ≤ (K_rem : ℝ)*h15*‖h‖^2:=(by rw [norm_smul];have hl:=hK_rem.dist_le_mul (h0 β t) h31 (h0 β₀ t) h32;rw [dist_eq_norm,dist_eq_norm] at hl;exact (mul_le_mul_of_nonneg_left (hl.trans (mul_le_mul_of_nonneg_left h33 K_rem.2)) (norm_nonneg _)).trans_eq (by ring))
        have hT2:‖β₀ • (remCoeffs (h0 β t) - remCoeffs (h0 β₀ t) - fderiv ℂ (remCoeffs (n:=n)) (h0 β₀ t) (h0 β t - h0 β₀ t))‖ ≤ (K_fd : ℝ)*h15^2*‖h‖^2:=by
          rw [norm_smul];let y₀:=h0 β₀ t;let y₁:=h0 β t;let seg:=segment ℝ y₀ y₁;have h36:=(convex_closedBall (0:Fin (n - 1) → ℂ) R_coeff).segment_subset h32 h31;let h37:(Fin (n - 1) → ℂ) → (Fin (n - 1) → ℂ):=fun x=>remCoeffs x - fderiv ℂ (remCoeffs (n:=n)) y₀ x
          have h38:∀ x ∈ seg,HasFDerivWithinAt h37
              ((fderiv ℂ (remCoeffs (n:=n)) x - fderiv ℂ (remCoeffs (n:=n)) y₀).restrictScalars ℝ) seg x:=fun x _ =>
            (((D96 hn x).hasFDerivAt.restrictScalars ℝ).sub
              ((fderiv ℂ (remCoeffs (n:=n)) y₀).hasFDerivAt.restrictScalars ℝ)).hasFDerivWithinAt
          have h39:∀ x ∈ seg,‖(fderiv ℂ (remCoeffs (n:=n)) x - fderiv ℂ (remCoeffs (n:=n)) y₀).restrictScalars ℝ‖ ≤ (K_fd : ℝ)*‖y₁ - y₀‖:=fun x hx=>by
            change ‖fderiv ℂ (remCoeffs (n:=n)) x - fderiv ℂ (remCoeffs (n:=n)) y₀‖ ≤ _;have hl:=hK_fd.dist_le_mul x (h36 hx) y₀ h32;rw [dist_eq_norm,dist_eq_norm] at hl
            have h40:‖x - y₀‖ ≤ ‖y₁ - y₀‖:=by
              rcases hx with ⟨a₁,b₁,ha₁,hb₁,hab₁,rfl⟩
              have h41:(a₁ • y₀+b₁ • y₁) - y₀=b₁ • (y₁ - y₀):=by
                conv_lhs=>rhs;rw [← one_smul ℝ y₀,← hab₁]
                simp only [add_smul,smul_sub];abel
              rw [h41,norm_smul,Real.norm_of_nonneg hb₁];exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
            exact hl.trans (mul_le_mul_of_nonneg_left h40 K_fd.2)
          have hmv:=(convex_segment y₀ y₁).norm_image_sub_le_of_norm_hasFDerivWithin_le h38 h39
            (left_mem_segment ℝ y₀ y₁) (right_mem_segment ℝ y₀ y₁)
          have h43:h37 y₁ - h37 y₀=remCoeffs y₁ - remCoeffs y₀ - fderiv ℂ (remCoeffs (n:=n)) y₀ (y₁ - y₀):=(by dsimp only [h37];rw [map_sub];abel)
          rw [h43] at hmv
          have h44:‖β₀‖ ≤ 1:=by rw [mem_closedBall_zero_iff] at h12;linarith
          have hsq:‖y₁ - y₀‖*‖y₁ - y₀‖ ≤ (h15*‖h‖)^2:=by rw [← sq];exact pow_le_pow_left₀ (norm_nonneg _) h33 2
          calc ‖β₀‖*‖remCoeffs y₁ - remCoeffs y₀ - fderiv ℂ (remCoeffs (n:=n)) y₀ (y₁ - y₀)‖
              ≤ 1*((K_fd : ℝ)*‖y₁ - y₀‖*‖y₁ - y₀‖):=mul_le_mul h44 hmv (norm_nonneg _) zero_le_one
            _ ≤ (K_fd : ℝ)*(h15*‖h‖)^2:=by rw [one_mul,mul_assoc];exact mul_le_mul_of_nonneg_left hsq K_fd.2
            _ = (K_fd : ℝ)*h15^2*‖h‖^2:=by ring
        exact (norm_add_le _ _).trans (by linarith [hT1,hT2])
      have h46:ContinuousOn E (Icc 0 1):=((ContinuousOn.sub (fun s hs=>(hpβ.2.2 s hs).continuousWithinAt) hc0).sub
          ((continuousOn_const (c:=h)).smul (fun s hs=>(h64 s hs).continuousWithinAt)))
      have h1:=(dist_le_of_approx_trajectories_ODE_of_mem (δ:=0) (v:=h25) (s:=fun _=>univ) h26 h46
        h27 h28 (fun _ _=>trivial) continuousOn_const (fun t _=>hasDerivWithinAt_const t (Ici t) (0:Fin (n - 1) → ℂ))
        (fun t _=>by dsimp only [h25];rw [map_zero,smul_zero,dist_self]) (fun _ _=>trivial)
        (by dsimp [E];rw [hpβ.1,hp0.1,hz0,sub_self,smul_zero,sub_self];exact (dist_self _).le)) 1 (right_mem_Icc.mpr zero_le_one)
      dsimp only [E] at h1;rw [dist_zero_right] at h1;change ‖a β - a β₀ - h • z 1‖ ≤ _ at h1
      by_cases hK0:(h14 : ℝ)=0
      · simp only [gronwallBound_K0,hK0,zero_add,add_zero,sub_zero,mul_one,h22,↓reduceIte] at h1 ⊢;simpa [h] using h1
      · simp only [gronwallBound_of_K_ne_0 hK0,zero_mul,zero_add,add_zero,sub_zero,mul_one,h22,hK0,↓reduceIte] at h1 ⊢
        exact h1.trans_eq (by ring)
    have hhas:HasDerivAt a (z 1) β₀:=by
      rw [hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff];intro c hc;rw [Metric.eventually_nhds_iff];refine ⟨min (R₀ - ‖β₀‖) (c / (max h22 1)),lt_min (sub_pos.mpr (mem_ball_zero_iff.mp hβ₀)) (div_pos hc (by positivity)),fun {h} hh=>?_⟩;rw [dist_zero_right] at hh;have hbd:=h24 (β₀+h) (mem_ball_zero_iff.mpr ((norm_add_le β₀ h).trans_lt (by linarith [hh.trans_le (min_le_left _ _)])));simp only [add_sub_cancel_left] at hbd
      have h47:h22*‖h‖ ≤ c:=(mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans
        ((le_div_iff₀' (by positivity:0 < max h22 1)).mp (hh.trans_le (min_le_right _ _)).le)
      exact hbd.trans ((by rw [mul_assoc,sq]:h22*‖h‖^2=(h22*‖h‖)*‖h‖).le.trans (mul_le_mul_of_nonneg_right h47 (norm_nonneg _)))
    exact hhas.differentiableAt.differentiableWithinAt
  have h48:∀ β ∈ closedBall (0 : ℂ) R₀,∀ s ∈ Icc (0 : ℝ) 1,h0 β s=a ((s : ℂ)*β):=fun β hβ s₀ hs₀=>by
    have h49:(s₀ : ℂ)*β ∈ closedBall (0 : ℂ) R₀:=(by rw [mem_closedBall_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs₀.1];exact (mul_le_mul hs₀.2 (mem_closedBall_zero_iff.mp hβ) (norm_nonneg _) zero_le_one).trans_eq (one_mul _));have h1:=h3 β hβ;have h2:=h3 ((s₀ : ℂ)*β) h49;let u₁ : ℝ → Fin (n - 1) → ℂ:=fun t=>h0 β (s₀*t)
    have h50:∀ t ∈ Icc (0 : ℝ) 1,HasDerivWithinAt u₁ (((s₀ : ℂ)*β) • remCoeffs (u₁ t)) (Icc 0 1) t:=fun t ht=>by
      have hcomp:=(h1.2.2 (s₀*t) ⟨mul_nonneg hs₀.1 ht.1,mul_le_one₀ hs₀.2 ht.1 ht.2⟩).scomp t
        (((hasDerivAt_id t).const_mul s₀).hasDerivWithinAt.congr_deriv (by ring))
        (fun x (hx:x ∈ Icc (0 : ℝ) 1)=>⟨mul_nonneg hs₀.1 hx.1,mul_le_one₀ hs₀.2 hx.1 hx.2⟩)
      refine hcomp.congr_deriv ?_;dsimp [u₁];rw [mul_smul,Complex.coe_smul]
    simpa [u₁,a] using D143 hn (by rw [mem_closedBall_zero_iff] at h49;linarith) zero_le_one
      (by simp [u₁,h1.1,h2.1]) h50 h2.2.2 1 (right_mem_Icc.mpr zero_le_one)
  have h51:∀ β ∈ closedBall (0 : ℂ) R₀,∀ s ∈ Icc (0 : ℝ) 1,HasDerivWithinAt (fun t : ℝ=>a ((t : ℂ)*β)) (β • remCoeffs (a ((s : ℂ)*β))) (Icc 0 1) s:=fun β hβ s hs=>by
    have h2:=((h3 β hβ).2.2 s hs).congr (fun t ht=>(h48 β hβ t ht).symm) (h48 β hβ s hs).symm
    rwa [h48 β hβ s hs] at h2
  have h52:∀ β ∈ ball (0 : ℂ) R₀,∀ k:Fin (n - 1),HasDerivAt (fun w=>a w k) (remCoeffs (a β) k) β:=by
    intro β hβ k;have hda:=(differentiableAt_pi.mp (ha_diff.differentiableAt (isOpen_ball.mem_nhds hβ))) k
    have h53:∀ w ∈ ball (0 : ℂ) R₀,w ≠ 0 → deriv (fun u=>a u k) w=remCoeffs (a w) k:=fun w hw hw0=>by
      have hw_da:=(differentiableAt_pi.mp (ha_diff.differentiableAt (isOpen_ball.mem_nhds hw))) k;have h54:=(hasDerivWithinAt_pi.mp (h51 w (ball_subset_closedBall hw) 1 (right_mem_Icc.mpr zero_le_one))) k
      have hF:=hw_da.hasDerivAt.hasFDerivAt.restrictScalars ℝ;have e1:((1:ℝ):ℂ)*w=w:=by simp
      rw [← e1] at hF
      have hchain:=hF.comp_hasDerivWithinAt 1
        (((Complex.ofRealCLM.hasDerivAt (x:=(1 : ℝ))).mul_const w).hasDerivWithinAt (s:=Icc (0:ℝ) 1))
      have hchain':HasDerivWithinAt (fun t : ℝ=>a ((t : ℂ)*w) k) (w*deriv (fun u=>a u k) w) (Icc 0 1) 1:=hchain.congr_deriv (by simp [ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,mul_comm]);exact mul_left_cancel₀ hw0 ((uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.mpr zero_le_one)).eq_deriv _ hchain' (by simpa using h54))
    have h55:deriv (fun w=>a w k) β=remCoeffs (a β) k:=by
      by_cases hβ0:β=0
      · subst hβ0
        have hcontL:=(((differentiableOn_pi.mp ha_diff k).analyticOnNhd isOpen_ball) 0 (mem_ball_self hR₀_pos)).deriv.continuousAt;have hcontR:=((continuous_apply k).comp hrem_cont).continuousAt.comp (ha_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hR₀_pos)))
        have hev:∀ᶠ w in 𝓝[≠] (0 : ℂ),deriv (fun u=>a u k) w=remCoeffs (a w) k:=by
          filter_upwards [eventually_nhdsWithin_of_eventually_nhds (isOpen_ball.mem_nhds (mem_ball_self hR₀_pos)),self_mem_nhdsWithin] with w hw hw0
          exact h53 w hw hw0
        exact tendsto_nhds_unique_of_frequently_eq hcontL.continuousWithinAt hcontR.continuousWithinAt hev.frequently
      · exact h53 β hβ hβ0
    exact h55 ▸ hda.hasDerivAt
  exact ⟨R_coeff,a,cF,v,h57,h59,h5,fun β hβ=>(h3 β hβ).2.1 1 (right_mem_Icc.mpr zero_le_one),h6,by rw [h5];exact D66 hn hFm hFd hFc,ha_diff,h51,h52⟩
lemma D146 {β v : ℂ} (hβ:‖β‖ < 1) (hv:‖v‖ ≤ 1):1 - β*v ≠ 0 ∧ ‖(v - starRingEnd ℂ β) / (1 - β*v)‖ ≤ 1:=by
  have h2:‖β*v‖ < 1:=by
    rw [norm_mul]
    calc ‖β‖*‖v‖ ≤ ‖β‖*1:=mul_le_mul_of_nonneg_left hv (norm_nonneg _)
      _ < 1:=by linarith
  have h3:1 - β*v ≠ 0:=by
    intro h0;have h1:(1 : ℂ)=β*v:=sub_eq_zero.mp h0
    have hn:‖(1 : ℂ)‖ < 1:=by rw [h1];exact h2
    simp at hn
  refine ⟨h3,?_⟩;rw [norm_div,div_le_one (norm_pos_iff.mpr h3)];rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq];have h4:Complex.normSq (1 - β*v) - Complex.normSq (v - starRingEnd ℂ β)=(1 - Complex.normSq β)*(1 - Complex.normSq v):=(by simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im];ring);have h5:0 ≤ 1 - Complex.normSq β:=(by rw [Complex.normSq_eq_norm_sq];nlinarith [norm_nonneg β]);have h6:0 ≤ 1 - Complex.normSq v:=(by rw [Complex.normSq_eq_norm_sq];nlinarith [norm_nonneg v]);linarith [mul_nonneg h5 h6]
end ComplexMobiusGeneral
end MobiusFamilyBase
section QuotFlowAndTaylor
open Matrix Metric Set Filter Topology
section QuotPolySection
noncomputable def D147 (n : ℕ) (a:Fin (n - 1) → ℂ) : ℕ → ℂ[X]
  | 0=>0
  | k+1 =>
      let m:=n+1 - k;let c:=(n : ℂ)⁻¹*((polyOf a^2 - (polyOf a).derivative*D147 n a k).coeff (n - 1+m))
      D147 n a k+C c*X^m
noncomputable def quotPoly (n : ℕ) (p : ℂ[X]) : ℂ[X]:=C (n : ℂ)⁻¹*(p^2 /ₘ monicDeriv n p)
lemma D148 {n : ℕ} (a:Fin (n - 1) → ℂ):∀ k : ℕ,(D147 n a k).natDegree ≤ n+1:=by
  intro k
  induction k with
  | zero=>simp [D147]
  | succ k ih =>
    dsimp only [D147];refine (natDegree_add_le _ _).trans (max_le ih ?_);refine (natDegree_C_mul_X_pow_le _ _).trans (by omega)
lemma D149 {n : ℕ} (hn:2 ≤ n) (a:Fin (n - 1) → ℂ):∀ k : ℕ,k ≤ n+2 → ∀ j : ℕ,2*n+1 ≤ j+k → (polyOf a^2 - (polyOf a).derivative*D147 n a k).coeff j=0:=by
  intro k hk;have hp_m:=D64 hn a;have h0:=D63 hn a;have h2:(n : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega)
  have h3:(polyOf a).derivative.natDegree=n - 1:=by
    have h4:=D72 hn hp_m h0
    rwa [D70 hn hp_m h0,D69 hn hp_m h0,natDegree_mul_C (inv_ne_zero h2)] at h4
  have h5:(polyOf a).derivative.coeff (n - 1)=(n : ℂ):=by
    rw [coeff_derivative,show n - 1+1=n by omega];have h6:(polyOf a).coeff n=1:=(by simpa [leadingCoeff,h0] using hp_m.leadingCoeff);rw [h6,one_mul]
    norm_cast
    omega
  induction k with
  | zero =>
    intro j hj;simp only [D147,mul_zero,sub_zero];apply coeff_eq_zero_of_natDegree_lt
    have h7:(polyOf a^2).natDegree ≤ 2*n:=by
      calc (polyOf a^2).natDegree ≤ 2*(polyOf a).natDegree:=natDegree_pow_le
        _ = 2*n:=by rw [h0]
    omega
  | succ k ih =>
    intro j hj;dsimp only [D147];let m : ℕ:=n+1 - k;let c : ℂ:=(n : ℂ)⁻¹*((polyOf a^2 - (polyOf a).derivative*D147 n a k).coeff (n - 1+m))
    have h8:polyOf a^2 - (polyOf a).derivative*(D147 n a k+C c*X^m)=(polyOf a^2 - (polyOf a).derivative*D147 n a k) - C c*((polyOf a).derivative*X^m):=by ring
    rw [h8,coeff_sub,coeff_C_mul,coeff_mul_X_pow']
    have h9:2*n+1 ≤ (j+1)+k:=by omega
    by_cases hgt:2*n - k < j
    · have h11:2*n+1 ≤ j+k:=by omega
      have h1:=ih (by omega) j h11
      have h12:¬ m ≤ j ∨ (j - m > n - 1):=by
        by_cases hmj:m ≤ j
        · right;dsimp only [m];omega
        · left;exact hmj
      rcases h12 with hmj | hgt_d
      · simp [hmj,h1]
      · have hc0:(polyOf a).derivative.coeff (j - m)=0:=coeff_eq_zero_of_natDegree_lt (by omega)
        have hmj':m ≤ j:=by omega
        simp [hmj',hc0,h1]
    · have h15:j=2*n - k:=by omega
      have h16:m ≤ j:=by dsimp only [m];omega
      have hjm:j - m=n - 1:=by dsimp only [m];omega
      have hnm:n - 1+m=j:=by dsimp only [m];omega
      simp only [h16,↓reduceIte,hjm,h5,hnm];dsimp only [c];rw [hnm,mul_assoc,mul_comm _ (n:ℂ),← mul_assoc,inv_mul_cancel₀ h2,one_mul,sub_self]
lemma D150 {n : ℕ} (hn:2 ≤ n) (a:Fin (n - 1) → ℂ):quotPoly n (polyOf a)=D147 n a (n+2) ∧ polyOf a^2=(polyOf a).derivative*quotPoly n (polyOf a)+(polyOf a^2 %ₘ monicDeriv n (polyOf a)) ∧ ∀ z : ℂ,(polyOf a^2 %ₘ monicDeriv n (polyOf a)).eval z=∑ k:Fin (n - 1),remCoeffs a k*z^(k : ℕ):=by
  have h1:=D64 hn a;have h2:=D63 hn a;have hmd_m:=D71 hn h1 h2;have h3:=D72 hn h1 h2;have h4:(n : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega);let Q:=D147 n a (n+2);let R:=polyOf a^2 - (polyOf a).derivative*Q
  have h5:∀ j,n - 1 ≤ j → R.coeff j=0:=fun j hj =>
    D149 hn a (n+2) le_rfl j (by omega)
  have h6:R.degree < (monicDeriv n (polyOf a)).degree:=(by rw [degree_eq_natDegree hmd_m.ne_zero,h3];rw [degree_lt_iff_coeff_zero];exact h5)
  have hmul_id:R+monicDeriv n (polyOf a)*(C (n : ℂ)*Q)=polyOf a^2:=by
    have h7:monicDeriv n (polyOf a)=C (n : ℂ)⁻¹*(polyOf a).derivative:=(by rw [D70 hn h1 h2,D69 hn h1 h2,mul_comm]);dsimp only [R];rw [h7]
    have h8:C (n : ℂ)⁻¹*C (n : ℂ)=1:=by rw [← C_mul,inv_mul_cancel₀ h4,C_1]
    calc polyOf a^2 - (polyOf a).derivative*Q+C (n : ℂ)⁻¹*(polyOf a).derivative*(C (n : ℂ)*Q)
        = polyOf a^2 - (polyOf a).derivative*Q+(C (n : ℂ)⁻¹*C (n : ℂ))*((polyOf a).derivative*Q):=by ring
      _ = polyOf a^2:=by rw [h8,one_mul];ring
  obtain ⟨h12,h13⟩:=div_modByMonic_unique (C (n : ℂ)*Q) R hmd_m ⟨hmul_id,h6⟩;have h9:quotPoly n (polyOf a)=Q:=(by unfold quotPoly;rw [h12,← mul_assoc,← C_mul,inv_mul_cancel₀ h4,C_1,one_mul])
  refine ⟨h9,?_,?_⟩
  · have h7:monicDeriv n (polyOf a)=C (n : ℂ)⁻¹*(polyOf a).derivative:=by
      rw [D70 hn h1 h2,D69 hn h1 h2,mul_comm]
    calc polyOf a^2
        = R+monicDeriv n (polyOf a)*(C (n : ℂ)*Q):=hmul_id.symm
      _ = (polyOf a^2 %ₘ monicDeriv n (polyOf a)) +
            (C (n : ℂ)⁻¹*(polyOf a).derivative)*(C (n : ℂ)*quotPoly n (polyOf a)):=by
            rw [h13,h7,h9]
      _ = (C (n : ℂ)⁻¹*C (n : ℂ))*((polyOf a).derivative*quotPoly n (polyOf a)) +
            (polyOf a^2 %ₘ monicDeriv n (polyOf a)):=by ring
      _ = (polyOf a).derivative*quotPoly n (polyOf a)+(polyOf a^2 %ₘ monicDeriv n (polyOf a)):=by
            rw [← C_mul,inv_mul_cancel₀ h4,C_1,one_mul]
  · intro z
    rw [h13,eval_eq_sum_range]
    have h10:R.natDegree < n - 1 ∨ R=0:=by
      by_cases h0:R=0
      · exact Or.inr h0
      · left
        exact (natDegree_lt_iff_degree_lt h0).mpr (by rw [degree_eq_natDegree hmd_m.ne_zero,h3] at h6;exact h6)
    have h11:∑ j ∈ Finset.range (R.natDegree+1),R.coeff j*z^j=∑ j ∈ Finset.range (n - 1),R.coeff j*z^j:=by
      rcases h10 with hlt | hR0
      · refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
        intro j _ hjn;rw [Finset.mem_range] at hjn;rw [coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]
      · rw [hR0];simp
    rw [h11,← Fin.sum_univ_eq_sum_range (fun k=>R.coeff k*z^k)];refine Finset.sum_congr rfl fun k _=>?_;congr 1;rw [← h13];dsimp only [remCoeffs];rw [Polynomial.mod_def];rw [← D70 hn h1 h2]
lemma D151 {n : ℕ} (hn:2 ≤ n) (a:Fin (n - 1) → ℂ):(quotPoly n (polyOf a)).natDegree ≤ n+1 ∧ (quotPoly n (polyOf a)).coeff (n+1)=(n : ℂ)⁻¹ ∧ (quotPoly n (polyOf a)).coeff n=0:=by
  have hq:=(D150 hn a).1;rw [hq]
  have h3:∀ k : ℕ,2 ≤ k → k ≤ n+2 → ∀ r,n ≤ r → (D147 n a k).coeff r=(D147 n a 2).coeff r:=by
    intro k hk2 hk r hr
    induction k with
    | zero=>omega
    | succ k ih =>
      by_cases h4:k < 2
      · have:k=1:=by omega
        subst this
        rfl
      · rw [D147,coeff_add,coeff_C_mul_X_pow,ih (by omega:2 ≤ k) (by omega),if_neg (by omega:r ≠ n+1 - k),add_zero]
  have h5:∀ r,n ≤ r → (D147 n a (n+2)).coeff r=(D147 n a 2).coeff r:=h3 (n+2) (by omega) le_rfl
  have h6:D147 n a 1=C (n : ℂ)⁻¹*X^(n+1):=by
    have hp_m:=D64 hn a;have hp_d:=D63 hn a;have h7:(polyOf a).coeff n=1:=(by simpa [leadingCoeff,hp_d] using hp_m.leadingCoeff)
    have h8:(polyOf a^2).coeff (2*n)=1:=by
      rw [sq,coeff_mul,Finset.sum_eq_single (n,n)]
      · rw [h7,mul_one]
      · intro ij hij h9
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
        by_cases h1:n < ij.1
        · rw [coeff_eq_zero_of_natDegree_lt (hp_d.symm ▸ h1),zero_mul]
        · have hne':ij.1 ≠ n ∨ ij.2 ≠ n:=by by_contra hc;push_neg at hc;exact h9 (Prod.ext hc.1 hc.2)
          have h2:n < ij.2:=by omega
          have h0:(polyOf a).coeff ij.2=0:=coeff_eq_zero_of_natDegree_lt (hp_d.symm ▸ h2);rw [h0,mul_zero]
      · intro h;exact absurd (by simp [Finset.HasAntidiagonal.mem_antidiagonal];omega) h
    rw [D147,D147,mul_zero,sub_zero,zero_add,Nat.sub_zero,show n - 1+(n+1)=2*n by omega,h8,mul_one]
  have h10:(polyOf a^2 - (polyOf a).derivative*D147 n a 1).coeff (2*n - 1)=0:=by
    rw [h6,coeff_sub,mul_left_comm,coeff_C_mul,coeff_mul_X_pow'];have hp_d:=D63 hn a;have h11:(polyOf a).coeff (n - 1)=0:=D65 hn a
    have h12:(polyOf a^2).coeff (2*n - 1)=0:=by
      rw [sq,coeff_mul];refine Finset.sum_eq_zero fun ij hij=>?_;rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      by_cases h1:ij.1=n
      · have h2:ij.2=n - 1:=by omega
        rw [h2,h11,mul_zero]
      · by_cases h2:ij.2=n
        · have h1':ij.1=n - 1:=by omega
          rw [h1',h11,zero_mul]
        · by_cases h13:n < ij.1
          · rw [coeff_eq_zero_of_natDegree_lt (hp_d.symm ▸ h13),zero_mul]
          · have h14:n < ij.2:=by omega
            have h0:(polyOf a).coeff ij.2=0:=coeff_eq_zero_of_natDegree_lt (hp_d.symm ▸ h14);rw [h0,mul_zero]
    have h15:(polyOf a).derivative.coeff (2*n - 1 - (n+1))=0:=(by rw [show 2*n - 1 - (n+1)=n - 2 by omega,coeff_derivative,show n - 2+1=n - 1 by omega,h11,zero_mul])
    have h16:n+1 ≤ 2*n - 1:=by omega
    simp [h12,h16,h15]
  have h17:D147 n a 2=C (n : ℂ)⁻¹*X^(n+1):=(by change D147 n a (1+1)=_;rw [D147,show n - 1+(n+1 - 1)=2*n - 1 by omega,h10,mul_zero,C_0,zero_mul,add_zero,h6]);refine ⟨D148 a (n+2),?_,?_⟩
  · rw [h5 (n+1) (by omega),h17,coeff_C_mul_X_pow]
    simp
  · rw [h5 n le_rfl,h17,coeff_C_mul_X_pow]
    simp [show n ≠ n+1 by omega]
lemma D152 {n : ℕ} (hn:2 ≤ n):∀ k r : ℕ,ContDiff ℂ 2 (fun a:Fin (n - 1) → ℂ=>(D147 n a k).coeff r):=by
  intro k
  induction k with
  | zero =>
    intro r;simpa [D147] using contDiff_const
  | succ k ih =>
    intro r;dsimp only [D147];have h0:∀ d,ContDiff ℂ 2 (fun a:Fin (n - 1) → ℂ=>(polyOf a).coeff d):=D92 hn;have h1:∀ d,ContDiff ℂ 2 (fun a:Fin (n - 1) → ℂ=>(polyOf a^2).coeff d):=(by intro d;simp_rw [sq,coeff_mul];exact ContDiff.sum fun ij _=>(h0 ij.1).mul (h0 ij.2));have h2:∀ d,ContDiff ℂ 2 (fun a:Fin (n - 1) → ℂ=>(polyOf a).derivative.coeff d):=(by intro d;simp_rw [coeff_derivative];exact (h0 (d+1)).mul contDiff_const);have h3:∀ d,ContDiff ℂ 2 (fun a:Fin (n - 1) → ℂ=>((polyOf a).derivative*D147 n a k).coeff d):=(by intro d;simp_rw [coeff_mul];exact ContDiff.sum fun ij _=>(h2 ij.1).mul (ih ij.2))
    have h4:ContDiff ℂ 2 (fun a:Fin (n - 1) → ℂ =>
        (n : ℂ)⁻¹*((polyOf a^2 - (polyOf a).derivative*D147 n a k).coeff (n - 1+(n+1 - k)))):=by
      simp_rw [coeff_sub];exact contDiff_const.mul ((h1 _).sub (h3 _))
    simp_rw [coeff_add,coeff_C_mul_X_pow];refine (ih r).add ?_
    split_ifs
    · exact h4
    · exact contDiff_const
lemma D153 {n : ℕ} (hn:2 ≤ n) (r : ℕ):ContDiff ℂ 2 (fun a:Fin (n - 1) → ℂ=>(quotPoly n (polyOf a)).coeff r):=by
  have h0:(fun a:Fin (n - 1) → ℂ=>(quotPoly n (polyOf a)).coeff r)=fun a=>(D147 n a (n+2)).coeff r:=funext fun a=>by rw [(D150 hn a).1]
  rw [h0];exact D152 hn (n+2) r
lemma D154 {n : ℕ} (hn:2 ≤ n):ContDiff ℂ 2 (fun p:(Fin (n - 1) → ℂ) × ℂ=>(quotPoly n (polyOf p.1)).eval p.2):=by
  have h0:(fun p:(Fin (n - 1) → ℂ) × ℂ=>(quotPoly n (polyOf p.1)).eval p.2)=fun p=>∑ r ∈ Finset.range (n+2),(quotPoly n (polyOf p.1)).coeff r*p.2^r:=by
    ext ⟨a,z⟩;rw [eval_eq_sum_range];have h1:=(D151 hn a).1
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h1)) ?_;intro r _ hrn;rw [Finset.mem_range] at hrn;rw [coeff_eq_zero_of_natDegree_lt (Nat.not_lt.mp hrn),zero_mul]
  rw [h0];refine ContDiff.sum fun r _=>?_;exact ((D153 hn r).comp contDiff_fst).mul (contDiff_snd.pow r)
end QuotPolySection
section ClampedRetraction
noncomputable def D155 (R : ℝ) (x : ℂ) : ℂ:=if ‖x‖ ≤ R then x else ((R / ‖x‖ : ℝ) : ℂ)*x
lemma D156 {R : ℝ} (hR:0 ≤ R) (x : ℂ):‖D155 R x‖ ≤ R:=by
  dsimp only [D155]
  split_ifs with hx
  · exact hx
  · have hx_pos:0 < ‖x‖:=hR.trans_lt (lt_of_not_ge hx)
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (div_nonneg hR hx_pos.le),div_mul_cancel₀ _ hx_pos.ne']
lemma D157 {R : ℝ} {x : ℂ} (hx:‖x‖ ≤ R):D155 R x=x:=by simp [D155,hx]
lemma D158 {R : ℝ} (hR:0 ≤ R):LipschitzWith 2 (D155 R):=by
  refine LipschitzWith.of_dist_le_mul fun x y=>?_;rw [dist_eq_norm,dist_eq_norm,NNReal.coe_ofNat]
  have h1:∀ a b : ℂ,‖a‖ ≤ R → R < ‖b‖ → ‖a - ((R / ‖b‖ : ℝ) : ℂ)*b‖ ≤ 2*‖a - b‖:=by
    intro a b ha hb;have hb_pos:0 < ‖b‖:=hR.trans_lt hb
    have h0:‖(1 - ((R / ‖b‖ : ℝ) : ℂ))*b‖=‖b‖ - R:=by
      have h3:(1 : ℂ) - ((R / ‖b‖ : ℝ) : ℂ)=(((1 - R / ‖b‖ : ℝ)) : ℂ):=by push_cast;ring
      rw [h3,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hb_pos).mpr hb.le))];field_simp [hb_pos.ne']
    have h4:‖b‖ - R ≤ ‖a - b‖:=(by have h2:=norm_sub_norm_le b a;rw [norm_sub_rev] at h2;linarith)
    calc ‖a - ((R / ‖b‖ : ℝ) : ℂ)*b‖
        = ‖(a - b)+(1 - ((R / ‖b‖ : ℝ) : ℂ))*b‖:=by ring_nf
      _ ≤ ‖a - b‖+‖(1 - ((R / ‖b‖ : ℝ) : ℂ))*b‖:=norm_add_le _ _
      _ = ‖a - b‖+(‖b‖ - R):=by rw [h0]
      _ ≤ ‖a - b‖+‖a - b‖:=by linarith [h4]
      _ = 2*‖a - b‖:=by ring
  dsimp only [D155]
  split_ifs with hx hy hy
  · linarith [norm_nonneg (x - y)]
  · exact h1 x y hx (lt_of_not_ge hy)
  · rw [norm_sub_rev,norm_sub_rev x y]
    exact h1 y x hy (lt_of_not_ge hx)
  · have hx_pos:0 < ‖x‖:=hR.trans_lt (lt_of_not_ge hx)
    have hy_pos:0 < ‖y‖:=hR.trans_lt (lt_of_not_ge hy);have h5:((R / ‖x‖ : ℝ) : ℂ)*x - ((R / ‖y‖ : ℝ) : ℂ)*y=((R / ‖x‖ : ℝ) : ℂ)*(x - y)+(((R / ‖x‖ - R / ‖y‖ : ℝ) : ℂ))*y:=(by push_cast;ring)
    have h6:‖((R / ‖x‖ : ℝ) : ℂ)*(x - y)‖ ≤ ‖x - y‖:=(by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (div_nonneg hR hx_pos.le)];exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hx_pos).mpr (le_of_not_ge hx)))
    have h7:‖(((R / ‖x‖ - R / ‖y‖ : ℝ) : ℂ))*y‖ ≤ ‖x - y‖:=by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs];have hd:R / ‖x‖ - R / ‖y‖=R*(‖y‖ - ‖x‖) / (‖x‖*‖y‖):=(by field_simp [hx_pos.ne',hy_pos.ne']);rw [hd,abs_div,abs_mul,abs_of_nonneg hR,abs_of_pos (mul_pos hx_pos hy_pos)];have h8:|‖y‖ - ‖x‖| ≤ ‖x - y‖:=(by rw [abs_sub_comm];exact abs_norm_sub_norm_le x y)
      calc R*|‖y‖ - ‖x‖| / (‖x‖*‖y‖)*‖y‖
          = (R / ‖x‖)*|‖y‖ - ‖x‖|:=by field_simp [hx_pos.ne',hy_pos.ne']
        _ ≤ 1*‖x - y‖:=mul_le_mul ((div_le_one hx_pos).mpr (le_of_not_ge hx)) h8 (abs_nonneg _) zero_le_one
        _ = ‖x - y‖:=one_mul _
    rw [h5]
    calc ‖((R / ‖x‖ : ℝ) : ℂ)*(x - y)+(((R / ‖x‖ - R / ‖y‖ : ℝ) : ℂ))*y‖
        ≤ ‖((R / ‖x‖ : ℝ) : ℂ)*(x - y)‖+‖(((R / ‖x‖ - R / ‖y‖ : ℝ) : ℂ))*y‖:=norm_add_le _ _
      _ ≤ ‖x - y‖+‖x - y‖:=add_le_add h6 h7
      _ = 2*‖x - y‖:=by ring
end ClampedRetraction
section SourceFlowSection
lemma D159 {n : ℕ} (hn:2 ≤ n) (R_coeff R_q K_q : ℝ) (hRq:0 ≤ R_q) (hK_q:∀ p ∈ closedBall (0:Fin (n - 1) → ℂ) R_coeff ×ˢ closedBall (0 : ℂ) R_q,‖fderiv ℂ (fun q:(Fin (n - 1) → ℂ) × ℂ=>(quotPoly n (polyOf q.1)).eval q.2) p‖ ≤ K_q)
    {a₀:Fin (n - 1) → ℂ} (ha₀:a₀ ∈ closedBall (0:Fin (n - 1) → ℂ) R_coeff) (u v : ℂ) :
    ‖(quotPoly n (polyOf a₀)).eval (D155 R_q u) - (quotPoly n (polyOf a₀)).eval (D155 R_q v)‖ ≤ 2*max K_q 0*‖u - v‖:=by
  let h0:((Fin (n - 1) → ℂ) × ℂ) → ℂ:=fun p=>(quotPoly n (polyOf p.1)).eval p.2;have hf_cd:ContDiff ℂ 2 h0:=D154 hn;have h1:∀ x ∈ closedBall (0 : ℂ) R_q,HasFDerivWithinAt (fun w=>h0 (a₀,w)) (((fderiv ℂ h0 (a₀,x)).comp (ContinuousLinearMap.inr ℂ (Fin (n - 1) → ℂ) ℂ)).restrictScalars ℝ) (closedBall 0 R_q) x:=(by intro x _;have hp:HasFDerivAt (fun w : ℂ=>(a₀,w)) (ContinuousLinearMap.inr ℂ (Fin (n - 1) → ℂ) ℂ) x:=(hasFDerivAt_const a₀ x).prodMk (hasFDerivAt_id x);exact (((hf_cd.differentiable (by simp)) _).hasFDerivAt.comp x hp |>.restrictScalars ℝ).hasFDerivWithinAt)
  have h2:∀ x ∈ closedBall (0 : ℂ) R_q,‖((fderiv ℂ h0 (a₀,x)).comp (ContinuousLinearMap.inr ℂ (Fin (n - 1) → ℂ) ℂ)).restrictScalars ℝ‖ ≤ max K_q 0:=by
    intro x hx;change ‖(fderiv ℂ h0 (a₀,x)).comp (ContinuousLinearMap.inr ℂ (Fin (n - 1) → ℂ) ℂ)‖ ≤ _
    calc ‖(fderiv ℂ h0 (a₀,x)).comp (ContinuousLinearMap.inr ℂ (Fin (n - 1) → ℂ) ℂ)‖
        ≤ ‖fderiv ℂ h0 (a₀,x)‖*‖ContinuousLinearMap.inr ℂ (Fin (n - 1) → ℂ) ℂ‖:=ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℂ h0 (a₀,x)‖*1:=by
          gcongr
          exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z=>by
            simpa [Prod.norm_def] using le_max_right (0 : ℝ) ‖z‖
      _ = ‖fderiv ℂ h0 (a₀,x)‖:=mul_one _
      _ ≤ max K_q 0:=(hK_q _ ⟨ha₀,hx⟩).trans (le_max_left _ _)
  have h3:=(convex_closedBall (0 : ℂ) R_q).norm_image_sub_le_of_norm_hasFDerivWithin_le
    h1 h2 (mem_closedBall_zero_iff.mpr (D156 hRq v))
    (mem_closedBall_zero_iff.mpr (D156 hRq u))
  have h4:=(D158 hRq).dist_le_mul u v;rw [dist_eq_norm,dist_eq_norm,NNReal.coe_ofNat] at h4
  calc ‖h0 (a₀,D155 R_q u) - h0 (a₀,D155 R_q v)‖
      ≤ max K_q 0*‖D155 R_q u - D155 R_q v‖:=h3
    _ ≤ max K_q 0*(2*‖u - v‖):=mul_le_mul_of_nonneg_left h4 (le_max_right _ _)
    _ = 2*max K_q 0*‖u - v‖:=by ring
lemma D160 {n : ℕ} (hn:2 ≤ n) (R₀ R_coeff R_q K_q : ℝ) (hR₀:0 ≤ R₀) (hRq:0 ≤ R_q) (hK_q:∀ p ∈ closedBall (0:Fin (n - 1) → ℂ) R_coeff ×ˢ closedBall (0 : ℂ) R_q,‖fderiv ℂ (fun q:(Fin (n - 1) → ℂ) × ℂ=>(quotPoly n (polyOf q.1)).eval q.2) p‖ ≤ K_q)
    {β₀ : ℂ} (hβ₀:‖β₀‖ ≤ R₀) {a₀:Fin (n - 1) → ℂ} (ha₀:a₀ ∈ closedBall (0:Fin (n - 1) → ℂ) R_coeff) :
    LipschitzOnWith ⟨2*R₀*max K_q 0+1,by positivity⟩
      (fun w=>β₀*(quotPoly n (polyOf a₀)).eval (D155 R_q w)) univ:=by
  refine LipschitzOnWith.of_dist_le_mul fun u _ v _=>?_;rw [dist_eq_norm,dist_eq_norm,← mul_sub,norm_mul];have h1:=D159 hn R_coeff R_q K_q hRq hK_q ha₀ u v
  calc ‖β₀‖*‖(quotPoly n (polyOf a₀)).eval (D155 R_q u) - (quotPoly n (polyOf a₀)).eval (D155 R_q v)‖
      ≤ R₀*(2*max K_q 0*‖u - v‖):=mul_le_mul hβ₀ h1 (norm_nonneg _) hR₀
    _ ≤ (2*R₀*max K_q 0+1)*‖u - v‖:=by nlinarith [norm_nonneg (u - v)]
lemma D161 {H : ℂ → ℂ → ℂ} {y : ℂ → ℂ}
    {x₀ D_x D_y : ℂ} (hDy:D_y ≠ 0)
    (hH:HasFDerivAt (fun p : ℂ × ℂ=>H p.1 p.2) (D_x • ContinuousLinearMap.fst ℂ ℂ ℂ+D_y • ContinuousLinearMap.snd ℂ ℂ ℂ) (x₀,y x₀))
    {δ C : ℝ} (hδ : 0 < δ) (hC:0 ≤ C)
    (hlip:∀ x ∈ ball x₀ δ,‖y x - y x₀‖ ≤ C*‖x - x₀‖)
    (hzero:∀ x ∈ ball x₀ δ,H x (y x)=0) :
    HasDerivAt y (-D_x / D_y) x₀:=by
  rw [hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff];intro c hc;let M : ℝ:=max 1 C;have hM_pos:0 < M:=lt_of_lt_of_le zero_lt_one (le_max_left _ _);have h0:0 < ‖D_y‖:=norm_pos_iff.mpr hDy;have h1:=hH.isLittleO;rw [Asymptotics.isLittleO_iff] at h1;let c' : ℝ:=c*‖D_y‖ / M;have hc':0 < c':=div_pos (mul_pos hc h0) hM_pos;obtain ⟨δ₁,hδ₁_pos,hδ₁⟩:=Metric.eventually_nhds_iff.mp (h1 hc');let h2 : ℝ:=min δ (δ₁ / M);have h3:0 < h2:=lt_min hδ (div_pos hδ₁_pos hM_pos);rw [Metric.eventually_nhds_iff];refine ⟨h2,h3,fun {h} hh=>?_⟩;rw [dist_zero_right] at hh;have h4:x₀+h ∈ ball x₀ δ:=(by rw [mem_ball,Complex.dist_eq,add_sub_cancel_left];exact hh.trans_le (min_le_left _ _));have hy_lip:‖y (x₀+h) - y x₀‖ ≤ C*‖h‖:=(by simpa [add_sub_cancel_left] using hlip (x₀+h) h4);let Δp : ℂ × ℂ:=(h,y (x₀+h) - y x₀);have hΔp_norm:‖Δp‖ ≤ M*‖h‖:=(by rw [Prod.norm_def];exact max_le (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)) (hy_lip.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))))
  have hΔp_ball : Δp ∈ ball (0 : ℂ × ℂ) δ₁:=by
    rw [mem_ball_zero_iff];have h5:‖h‖ < δ₁ / M:=hh.trans_le (min_le_right _ _)
    have hlt':M*‖h‖ < δ₁:=by rw [← lt_div_iff₀' hM_pos];exact h5
    exact hΔp_norm.trans_lt hlt'
  have h6:=hδ₁ (y:=(x₀,y x₀)+Δp) (by rw [dist_eq_norm,add_sub_cancel_left];exact mem_ball_zero_iff.mp hΔp_ball)
  rw [add_sub_cancel_left] at h6
  have h7:(x₀,y x₀)+Δp=(x₀+h,y (x₀+h)):=by ext <;> simp [Δp]
  rw [h7] at h6;have h8:H (x₀+h) (y (x₀+h))=0:=hzero (x₀+h) h4;have h9:H x₀ (y x₀)=0:=hzero x₀ (mem_ball_self hδ);rw [h8,h9,sub_self,zero_sub,norm_neg] at h6;have hL:(D_x • ContinuousLinearMap.fst ℂ ℂ ℂ+D_y • ContinuousLinearMap.snd ℂ ℂ ℂ) Δp=D_x*h+D_y*(y (x₀+h) - y x₀):=(by simp [Δp,smul_eq_mul]);rw [hL] at h6;have hid:D_y*(y (x₀+h) - y x₀ - h • (-D_x / D_y))=D_x*h+D_y*(y (x₀+h) - y x₀):=(by rw [smul_eq_mul];field_simp [hDy];ring)
  have h11:‖D_y‖*‖y (x₀+h) - y x₀ - h • (-D_x / D_y)‖ ≤ (c*‖D_y‖)*‖h‖:=by
    rw [← norm_mul,hid]
    calc ‖D_x*h+D_y*(y (x₀+h) - y x₀)‖
        ≤ c'*‖Δp‖:=h6
      _ ≤ c'*(M*‖h‖):=mul_le_mul_of_nonneg_left hΔp_norm hc'.le
      _ = (c*‖D_y‖)*‖h‖:=by dsimp only [c'];field_simp [hM_pos.ne']
  have h12:=(mul_le_mul_iff_of_pos_left h0).mp (by
    calc ‖D_y‖*‖y (x₀+h) - y x₀ - h • (-D_x / D_y)‖
        ≤ ‖D_y‖*(c*‖h‖):=by linarith)
  simpa [add_sub_cancel_left] using h12
lemma D162 {n : ℕ} (hn:2 ≤ n) (R₀ R_coeff R_w : ℝ) (hR₀_pos:0 < R₀) (hRw_pos:0 ≤ R_w) (a : ℂ → Fin (n - 1) → ℂ) (ha_cont:ContinuousOn a (closedBall 0 R₀)) (ha_bd:∀ β ∈ closedBall (0 : ℂ) R₀,‖a β‖ ≤ R_coeff):∀ β ∈ closedBall (0 : ℂ) R₀,∀ z : ℂ,∃ w : ℝ → ℂ,w 0=z ∧ ∀ s ∈ Icc (0 : ℝ) 1,HasDerivWithinAt w
        (β*(quotPoly n (polyOf (a ((s : ℂ)*β)))).eval (D155 (R_w+1) (w s))) (Icc 0 1) s:=by
  let R_q : ℝ:=R_w+1;have hRq_pos:0 < R_q:=by positivity
  let h0:Set ((Fin (n - 1) → ℂ) × ℂ):=closedBall 0 R_coeff ×ˢ closedBall 0 R_q;let h1:((Fin (n - 1) → ℂ) × ℂ) → ℂ:=fun p=>(quotPoly n (polyOf p.1)).eval p.2;have hf_cd:ContDiff ℂ 2 h1:=D154 hn;have hK_cpt:IsCompact h0:=(isCompact_closedBall _ _).prod (isCompact_closedBall _ _);obtain ⟨M_q,h15⟩:=hK_cpt.exists_bound_of_continuousOn hf_cd.continuous.continuousOn;obtain ⟨K_q,h16⟩:=hK_cpt.exists_bound_of_continuousOn (hf_cd.continuous_fderiv (by simp)).continuousOn;intro β hβ z;have h2:‖β‖ ≤ R₀:=mem_closedBall_zero_iff.mp hβ
  have h3:∀ {s : ℝ},s ∈ Icc (0 : ℝ) 1 → (s : ℂ)*β ∈ closedBall 0 R₀:=fun hs=>by
    rw [mem_closedBall_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.1];exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans h2
  let vf : ℝ → ℂ → ℂ:=fun s w=>β*h1 (a ((s : ℂ)*β),D155 R_q w)
  let h4 : ℝ≥0:=⟨2*R₀*max K_q 0+1,by positivity⟩
  let h5 : ℝ≥0:=⟨R₀*max M_q 0+1,by positivity⟩
  let N : ℕ:=Nat.ceil (h5 : ℝ)+1;have hN_pos:0 < N:=by positivity
  have h6:(h5 : ℝ) ≤ N:=(Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have h7:∀ k : ℕ,k ≤ N → ∃ w : ℝ → ℂ,w 0=z ∧ ∀ s ∈ Icc (0 : ℝ) ((k : ℝ) / (N : ℝ)),HasDerivWithinAt w (vf s (w s)) (Icc 0 ((k : ℝ) / (N : ℝ))) s:=by
    intro k hkN;induction k with
    | zero=>refine ⟨fun _=>z,rfl,fun s hs=>by simp only [Nat.cast_zero,zero_div] at hs ⊢;obtain rfl:=le_antisymm hs.2 hs.1;exact D141 _ _ 0⟩
    | succ k ih =>
      obtain ⟨w_prev,hw0,h18⟩:=ih (Nat.le_of_succ_le hkN);let h8 : ℝ:=(k : ℝ) / (N : ℝ);let h9 : ℝ:=((k+1 : ℕ) : ℝ) / (N : ℝ);have h10:h8 ≤ h9:=div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (Nat.cast_nonneg N);have h11:(0 : ℝ) ≤ h8:=div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N)
      have h12:h9 ≤ 1:=by dsimp [h9];rw [div_le_one (by positivity)];exact_mod_cast hkN
      let t₀:Icc h8 h9:=⟨h8,left_mem_Icc.mpr h10⟩;have ha_s:ContinuousOn (fun s : ℝ=>a ((s : ℂ)*β)) (Icc 0 1):=ha_cont.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn fun _ hs=>h3 hs
      have hPL:IsPicardLindelof vf t₀ (w_prev h8) 1 0 h5 h4:={
        lipschitzOnWith:=fun s hs=>(D160 hn R₀ R_coeff R_q K_q hR₀_pos.le hRq_pos.le h16 h2
          (mem_closedBall_zero_iff.mpr (ha_bd _ (h3 ⟨le_trans h11 hs.1,hs.2.trans h12⟩)))).mono (subset_univ _)
        continuousOn:=fun x _=>continuousOn_const.mul (hf_cd.continuous.continuousOn.comp
          ((ha_s.mono fun s hs=>⟨le_trans h11 hs.1,hs.2.trans h12⟩).prodMk continuousOn_const) (mapsTo_univ _ _))
        norm_le:=fun s hs x _=>by
          dsimp [vf];rw [norm_mul];have h13:(a ((s : ℂ)*β),D155 R_q x) ∈ h0:=⟨mem_closedBall_zero_iff.mpr (ha_bd _ (h3 ⟨le_trans h11 hs.1,hs.2.trans h12⟩)),mem_closedBall_zero_iff.mpr (D156 hRq_pos.le x)⟩
          exact (mul_le_mul h2 ((h15 _ h13).trans (le_max_left _ _)) (norm_nonneg _) hR₀_pos.le).trans
            (by change R₀*max M_q 0 ≤ R₀*max M_q 0+1;linarith)
        mul_max_le:=by
          have h14:max (h9 - t₀) (t₀ - h8)=1 / (N : ℝ):=(by dsimp [t₀,h8,h9];rw [show ((k+1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ)=1 / (N : ℝ) by push_cast;ring,sub_self,max_eq_left (by positivity)])
          rw [h14];calc (h5 : ℝ)*(1 / (N : ℝ))=(h5 : ℝ) / (N : ℝ):=by ring
            _ ≤ 1:=(div_le_one (by exact_mod_cast hN_pos)).mpr h6
            _ = ((1 : ℝ≥0) : ℝ) - ((0 : ℝ≥0) : ℝ):=by norm_num }
      obtain ⟨α,hα0,hα_ode⟩:=hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀;exact ⟨fun s=>if s ≤ h8 then w_prev s else α s,by dsimp;rw [if_pos h11,hw0],D140 h11 h10 hα0.symm h18 hα_ode⟩
  obtain ⟨w,hw0,h18⟩:=h7 N le_rfl;rw [div_self (Nat.cast_ne_zero.mpr hN_pos.ne')] at h18;exact ⟨w,hw0,h18⟩
lemma D163 {n : ℕ} (hn:2 ≤ n) (R₀ R_coeff R_w : ℝ) (hR₀_pos:0 < R₀) (hRw_pos:0 ≤ R_w) (a : ℂ → Fin (n - 1) → ℂ) (ha_bd:∀ β ∈ closedBall (0 : ℂ) R₀,‖a β‖ ≤ R_coeff)
    {β : ℂ} (hβ:β ∈ closedBall 0 R₀) {b : ℝ} (hb0:0 ≤ b) (hb1:b ≤ 1)
    {w₁ w₂ : ℝ → ℂ} (h0:w₁ 0=w₂ 0)
    (h1:∀ s ∈ Icc 0 b,HasDerivWithinAt w₁ (β*(quotPoly n (polyOf (a ((s : ℂ)*β)))).eval (D155 (R_w+1) (w₁ s))) (Icc 0 b) s)
    (h2:∀ s ∈ Icc 0 b,HasDerivWithinAt w₂ (β*(quotPoly n (polyOf (a ((s : ℂ)*β)))).eval (D155 (R_w+1) (w₂ s))) (Icc 0 b) s) :
    ∀ s ∈ Icc 0 b,w₁ s=w₂ s:=by
  let R_q : ℝ:=R_w+1;have hRq_pos:0 < R_q:=by positivity
  let h3:((Fin (n - 1) → ℂ) × ℂ) → ℂ:=fun p=>(quotPoly n (polyOf p.1)).eval p.2
  obtain ⟨K_q,h10⟩:=((isCompact_closedBall (0:Fin (n - 1) → ℂ) R_coeff).prod (isCompact_closedBall (0 : ℂ) R_q)).exists_bound_of_continuousOn
    ((D154 hn).continuous_fderiv (by simp)).continuousOn
  have h4:‖β‖ ≤ R₀:=mem_closedBall_zero_iff.mp hβ;let vf : ℝ → ℂ → ℂ:=fun s w=>β*h3 (a ((s : ℂ)*β),D155 R_q w)
  let h5 : ℝ≥0:=⟨2*R₀*max K_q 0+1,by positivity⟩
  have h6:∀ t ∈ Ico (0 : ℝ) b,LipschitzOnWith h5 (vf t) univ:=fun t ht =>
    D160 hn R₀ R_coeff R_q K_q hR₀_pos.le hRq_pos.le h10 h4 (mem_closedBall_zero_iff.mpr (ha_bd _ (by
      rw [mem_closedBall_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ht.2.le.trans hb1)).trans h4)))
  have h7:∀ {t : ℝ},t ∈ Ico (0 : ℝ) b → Icc 0 b ∈ 𝓝[Ici t] t:=fun ht =>
    mem_nhdsWithin.mpr ⟨Iio b,isOpen_Iio,ht.2,fun u ⟨hu1,hu2⟩=>⟨le_trans ht.1 hu2,le_of_lt hu1⟩⟩
  have h8:=dist_le_of_approx_trajectories_ODE_of_mem h6
    (fun s hs=>(h1 s hs).continuousWithinAt) (fun t ht=>(h1 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (h7 ht))
    (fun _ _=>by rw [dist_self]) (fun _ _=>trivial)
    (fun s hs=>(h2 s hs).continuousWithinAt) (fun t ht=>(h2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (h7 ht))
    (fun _ _=>by rw [dist_self]) (fun _ _=>trivial) (by rw [h0,dist_self])
  intro s hs;have h9:=h8 s hs;simp only [gronwallBound,zero_add,zero_div,zero_mul,ite_self,dist_eq_norm] at h9;exact eq_of_sub_eq_zero (norm_le_zero_iff.mp h9)
lemma D164 {n : ℕ} (hn:2 ≤ n) (R_coeff M_bd : ℝ) (hR_nn:0 ≤ R_coeff) (hM_nn:0 ≤ M_bd) :
    let R_w : ℝ:=max 2 (2*((n : ℝ)*R_coeff+M_bd+2))
    ∀ a:Fin (n - 1) → ℂ,‖a‖ ≤ R_coeff → ∀ w : ℂ,‖(polyOf a).eval w‖ ≤ M_bd → ‖w‖ ≤ R_w:=by
  intro R_w a ha w hw;by_contra! hgt
  have h0:1 ≤ ‖w‖:=by linarith [le_max_left (2 : ℝ) (2*((n : ℝ)*R_coeff+M_bd+2))]
  have h1:∑ k ∈ Finset.range n,‖(polyOf a).coeff k‖ ≤ (n : ℝ)*R_coeff :=
    calc ∑ k ∈ Finset.range n,‖(polyOf a).coeff k‖
        ≤ ∑ _k ∈ Finset.range n,R_coeff:=Finset.sum_le_sum fun k hk=>by
          rw [Finset.mem_range] at hk
          by_cases h2:k=n - 1
          · rw [h2,D65 hn a,norm_zero];exact hR_nn
          · have hc:(polyOf a).coeff k=a ⟨k,by omega⟩:=by
              rw [D62 hn,if_neg (by omega),dif_pos (by omega)]
            rw [hc];exact (norm_le_pi_norm a ⟨k,by omega⟩).trans ha
      _ = (n : ℝ)*R_coeff:=by simp [Finset.sum_const,nsmul_eq_mul]
  have h3:0 < R_w:=by linarith [le_max_left (2 : ℝ) (2*((n : ℝ)*R_coeff+M_bd+2))]
  have h4:‖(polyOf a).eval w / w^n - 1‖ < 1 / 2:=(D1 (by omega:1 ≤ n) (D64 hn a) (D63 hn a) h0).trans_lt (by
    calc (∑ k ∈ Finset.range n,‖(polyOf a).coeff k‖) / ‖w‖ ≤ (n : ℝ)*R_coeff / R_w:=by gcongr
      _ < 1 / 2:=by rw [div_lt_div_iff₀ h3 zero_lt_two];nlinarith [le_max_right (2 : ℝ) (2*((n : ℝ)*R_coeff+M_bd+2))])
  have h5:1 / 2 < ‖(polyOf a).eval w / w^n‖:=by have:=norm_sub_norm_le 1 ((polyOf a).eval w / w^n);rw [norm_one,norm_sub_rev] at this;linarith
  have h6:R_w ≤ ‖w‖^n:=hgt.le.trans ((pow_one _).symm.le.trans (pow_le_pow_right₀ h0 (by omega)));rw [norm_div,norm_pow,lt_div_iff₀ (pow_pos (by linarith) n)] at h5;nlinarith [le_max_right (2 : ℝ) (2*((n : ℝ)*R_coeff+M_bd+2)),show (0 : ℝ) ≤ (n : ℝ)*R_coeff by positivity]
private lemma D165 {n : ℕ} {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u:E → Fin (n - 1) → ℂ) (v:E → ℂ) (x₀:E) (du:Fin (n - 1) → E →L[ℂ] ℂ) (dv:E →L[ℂ] ℂ)
    (hu:∀ k,HasFDerivAt (fun x=>u x k) (du k) x₀) (hv:HasFDerivAt v dv x₀) :
    HasFDerivAt (fun x:E=>(polyOf (u x)).eval (v x)) ((∑ k:Fin (n - 1),(v x₀^(k : ℕ)) • du k)+((polyOf (u x₀)).derivative.eval (v x₀)) • dv) x₀:=by
  have h0:(fun x:E=>(polyOf (u x)).eval (v x))=fun x=>v x^n+∑ k:Fin (n - 1),u x k*v x^(k : ℕ):=(by ext x;simp [polyOf,eval_finset_sum])
  have h1:HasFDerivAt (fun x:E=>v x^n) (((n : ℂ)*v x₀^(n - 1)) • dv) x₀ :=
    by simpa only [nsmul_eq_mul] using hv.pow n
  have h2:∀ k:Fin (n - 1),HasFDerivAt (fun x:E=>u x k*v x^(k : ℕ)) ((v x₀^(k : ℕ)) • du k+(u x₀ k*(((k : ℕ) : ℂ)*v x₀^((k : ℕ) - 1))) • dv) x₀:=fun k=>by
    have hk:=(hu k).mul (hv.pow (k : ℕ));refine hk.congr_fderiv ?_;ext dx;simp [smul_eq_mul];ring
  rw [h0];refine (h1.add (HasFDerivAt.fun_sum fun k _=>h2 k)).congr_fderiv ?_;ext dx;simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.coe_sum',Finset.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  have h3:(polyOf (u x₀)).derivative.eval (v x₀)=(n : ℂ)*v x₀^(n - 1)+∑ k:Fin (n - 1),u x₀ k*(((k : ℕ) : ℂ)*v x₀^((k : ℕ) - 1)):=by
    simp only [polyOf,derivative_add,derivative_X_pow,derivative_sum,derivative_C_mul_X_pow,eval_add,eval_mul,eval_C,eval_natCast,eval_X_pow,eval_finsetSum]
    refine congrArg _ (Finset.sum_congr rfl fun k _=>by ring)
  rw [h3,add_mul,Finset.sum_mul,Finset.sum_add_distrib];ring
lemma D166 {n : ℕ} (hn:2 ≤ n) (Q : ℂ[X]) (hQm:Q.Monic) (hQd:Q.natDegree=n) (hQc:Q.coeff (n - 1)=0) (R₀ R_coeff s : ℝ) (hR₀_pos:0 < R₀) (hR₀_lt1:R₀ < 1) (hs_gt1:1 < s) (hRs:R₀*s < 1) (a : ℂ → Fin (n - 1) → ℂ) (ha0:a 0=coeffsOf n Q) (ha_bd:∀ β ∈ closedBall (0 : ℂ) R₀,‖a β‖ ≤ R_coeff) (ha_ray:∀ β ∈ closedBall (0 : ℂ) R₀,∀ t ∈ Icc (0 : ℝ) 1,HasDerivWithinAt (fun u : ℝ=>a ((u : ℂ)*β)) (β • remCoeffs (a ((t : ℂ)*β))) (Icc 0 1) t) :
    let M_bd : ℝ:=s / (1 - R₀*s);let R_w : ℝ:=max 2 (2*((n : ℝ)*R_coeff+M_bd+2))
    ∀ {β : ℂ},β ∈ closedBall 0 R₀ → ∀ {z : ℂ},‖Q.eval z‖ < s → ∀ {w : ℝ → ℂ},w 0=z → (∀ t ∈ Icc (0 : ℝ) 1,HasDerivWithinAt w
          (β*(quotPoly n (polyOf (a ((t : ℂ)*β)))).eval (D155 (R_w+1) (w t))) (Icc 0 1) t) →
        (∀ t ∈ Icc (0 : ℝ) 1,‖w t‖ ≤ R_w ∧ (polyOf (a ((t : ℂ)*β))).eval (w t)=Q.eval z / (1 - (t : ℂ)*β*Q.eval z)):=by
  intro M_bd R_w β hβ z hz w hw0 hw_ode;have h1:‖β‖ ≤ R₀:=mem_closedBall_zero_iff.mp hβ;have h2:0 ≤ R_coeff:=(norm_nonneg _).trans (ha_bd β hβ);have h3:0 ≤ M_bd:=div_nonneg (by positivity) (by linarith);have h4:2 ≤ R_w:=le_max_left _ _
  have h5:∀ {t : ℝ},t ∈ Icc (0 : ℝ) 1 → (t : ℂ)*β ∈ closedBall 0 R₀:=fun {t} ht=>by
    rw [mem_closedBall_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1];exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans h1
  have h6:∀ {t : ℝ},t ∈ Icc (0 : ℝ) 1 → ‖(t : ℂ)*β*Q.eval z‖ ≤ R₀*s:=fun {t} ht=>by
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1]
    calc t*‖β‖*‖Q.eval z‖ ≤ 1*R₀*s:=by gcongr;exact ht.2
      _ = R₀*s:=by ring
  have h7:∀ t ∈ Icc (0 : ℝ) 1,1 - (t : ℂ)*β*Q.eval z ≠ 0:=fun t ht h0=>by
    have h8:‖(1 : ℂ)‖ ≤ R₀*s:=(sub_eq_zero.mp h0) ▸ h6 ht;rw [norm_one] at h8;linarith
  let m : ℝ → ℂ:=fun t=>Q.eval z / (1 - (t : ℂ)*β*Q.eval z)
  have h9:∀ t ∈ Icc (0 : ℝ) 1,‖m t‖ ≤ M_bd:=fun t ht=>by
    have h10:1 - R₀*s ≤ ‖1 - (t : ℂ)*β*Q.eval z‖:=(by have h11:=norm_sub_norm_le (1 : ℂ) ((t : ℂ)*β*Q.eval z);rw [norm_one] at h11;linarith [h6 ht]);dsimp only [m,M_bd];rw [norm_div];exact div_le_div₀ (by positivity:(0 : ℝ) ≤ s) hz.le (by linarith) h10
  have h12:∀ t ∈ Icc (0 : ℝ) 1,HasDerivWithinAt m (β*(m t)^2) (Icc 0 1) t:=fun t ht=>by
    have h13:=h7 t ht;have h14:HasDerivAt (fun u : ℝ=>(1 : ℂ) - (u : ℂ)*β*Q.eval z) (-β*Q.eval z) t:=(((Complex.ofRealCLM.hasDerivAt.mul_const β).mul_const (Q.eval z)).const_sub 1).congr_deriv (by simp);exact ((hasDerivAt_const t (Q.eval z)).div h14 h13).hasDerivWithinAt.congr_deriv (by dsimp [m];field_simp [h13];ring)
  have h15:∀ T ∈ Icc (0 : ℝ) 1,(∀ t ∈ Icc 0 T,‖w t‖ ≤ R_w+1) → ∀ t ∈ Icc 0 T,(polyOf (a ((t : ℂ)*β))).eval (w t)=m t:=by
    intro T hT hw_ball;let u : ℝ → ℂ:=fun t=>(polyOf (a ((t : ℂ)*β))).eval (w t);have hu0:u 0=m 0:=(by dsimp only [u,m];rw [Complex.ofReal_zero,zero_mul,ha0,D66 hn hQm hQd hQc,hw0];simp)
    have h17:∀ t ∈ Icc 0 T,HasDerivWithinAt u (β*(u t)^2) (Icc 0 T) t:=fun t ht=>by
      have h18:t ∈ Icc (0 : ℝ) 1:=⟨ht.1,ht.2.trans hT.2⟩;have h11:Icc (0 : ℝ) T ⊆ Icc (0 : ℝ) 1:=fun x hx=>⟨hx.1,hx.2.trans hT.2⟩;have h19:=(hw_ode t h18).mono h11;rw [D157 (hw_ball t ht)] at h19;have hG_fd:=D165 Prod.fst Prod.snd (a ((t : ℂ)*β),w t) (fun k=>(ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℂ (Fin (n - 1) → ℂ) ℂ)) (ContinuousLinearMap.snd ℂ (Fin (n - 1) → ℂ) ℂ) (fun k=>((ContinuousLinearMap.proj (R:=ℂ) k).comp (ContinuousLinearMap.fst ℂ (Fin (n - 1) → ℂ) ℂ)).hasFDerivAt) (hasFDerivAt_snd (𝕜:=ℂ))
      have hcomp:=(hG_fd.restrictScalars ℝ).comp_hasDerivWithinAt t
        (((ha_ray β hβ t h18).mono h11).prodMk h19)
      refine hcomp.congr_deriv ?_;simp only [ContinuousLinearMap.coe_restrictScalars',ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',ContinuousLinearMap.coe_sum',Finset.sum_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.proj_apply,smul_eq_mul,Pi.smul_apply];obtain ⟨_,h49,h50⟩:=D150 hn (a ((t : ℂ)*β));have h20:∑ k:Fin (n - 1),w t^(k : ℕ)*(β*remCoeffs (a ((t : ℂ)*β)) k)=β*((polyOf (a ((t : ℂ)*β))^2 %ₘ monicDeriv n (polyOf (a ((t : ℂ)*β)))).eval (w t)):=(by rw [h50 (w t),Finset.mul_sum];exact Finset.sum_congr rfl fun k _=>by ring)
      have h21:=congrArg (fun p : ℂ[X]=>p.eval (w t)) h49;simp only [eval_pow,eval_add,eval_mul] at h21;rw [h20];dsimp only [u];rw [h21];ring
    have h22:∀ t ∈ Icc 0 T,HasDerivWithinAt m (β*(m t)^2) (Icc 0 T) t:=fun t ht=>(h12 t ⟨ht.1,ht.2.trans hT.2⟩).mono (fun x hx=>⟨hx.1,hx.2.trans hT.2⟩);obtain ⟨B_u,h51⟩:=isCompact_Icc.exists_bound_of_continuousOn fun t ht=>(h17 t ht).continuousWithinAt
    let B : ℝ:=max (max B_u M_bd) 1;let h23 : ℝ≥0:=⟨2*R₀*B+1,by positivity⟩
    have h24:∀ t ∈ Ico 0 T,LipschitzOnWith h23 (fun x : ℂ=>β*x^2) (closedBall 0 B):=fun t _ =>
      LipschitzOnWith.of_dist_le_mul fun x hx y hy=>by
        rw [dist_eq_norm,dist_eq_norm,← mul_sub,norm_mul];have hsq:‖x^2 - y^2‖ ≤ (2*B)*‖x - y‖:=(by rw [show x^2 - y^2=(x+y)*(x - y) by ring,norm_mul];exact mul_le_mul_of_nonneg_right ((norm_add_le x y).trans (by linarith [mem_closedBall_zero_iff.mp hx,mem_closedBall_zero_iff.mp hy])) (norm_nonneg _));exact (mul_le_mul h1 hsq (norm_nonneg _) hR₀_pos.le).trans (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right (show 2*R₀*B ≤ (h23:ℝ) by change 2*R₀*B ≤ 2*R₀*B+1;linarith) (norm_nonneg _)))
    have h26:∀ {t : ℝ},t ∈ Ico 0 T → Icc 0 T ∈ 𝓝[Ici t] t:=fun {t} ht =>
      mem_nhdsWithin.mpr ⟨Iio T,isOpen_Iio,ht.2,fun x hx=>⟨le_trans ht.1 hx.2,le_of_lt hx.1⟩⟩
    have h27:=dist_le_of_approx_trajectories_ODE_of_mem (εf:=0) (εg:=0) h24
      (fun t ht=>(h17 t ht).continuousWithinAt)
      (fun t ht=>(h17 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (h26 ht))
      (fun _ _=>by simp [dist_self])
      (fun t ht=>mem_closedBall_zero_iff.mpr ((h51 t (Ico_subset_Icc_self ht)).trans ((le_max_left _ _).trans (le_max_left _ _))))
      (fun t ht=>(h22 t ht).continuousWithinAt)
      (fun t ht=>(h22 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (h26 ht))
      (fun _ _=>by simp [dist_self])
      (fun t ht=>mem_closedBall_zero_iff.mpr ((h9 t ⟨ht.1,(Ico_subset_Icc_self ht).2.trans hT.2⟩).trans ((le_max_right _ _).trans (le_max_left _ _))))
      (by rw [hu0,dist_self])
    intro t ht;have hle:=h27 t ht;simp only [gronwallBound,zero_add,zero_div,zero_mul,ite_self,dist_eq_norm] at hle;exact eq_of_sub_eq_zero (norm_le_zero_iff.mp hle)
  have h29:‖z‖ ≤ R_w:=by
    have h30:‖Q.eval z‖ ≤ M_bd:=hz.le.trans (by
      simpa using div_le_div_of_nonneg_left (by positivity:(0 : ℝ) ≤ s) (by linarith) (by nlinarith:1 - R₀*s ≤ 1))
    rw [← D66 hn hQm hQd hQc] at h30;exact D164 hn R_coeff M_bd h2 h3 (a 0) (ha_bd 0 (mem_closedBall_zero_iff.mpr (by rw [norm_zero];exact hR₀_pos.le))) z (by simpa [ha0] using h30)
  let h31:Set ℝ:={T ∈ Icc (0 : ℝ) 1 | ∀ t ∈ Icc 0 T,‖w t‖ ≤ R_w+1}
  have hS0:(0 : ℝ) ∈ h31:=⟨left_mem_Icc.mpr zero_le_one,fun t ht=>by
    have ht0:t=0:=le_antisymm ht.2 ht.1;subst ht0;rw [hw0];linarith⟩
  have h34:BddAbove h31:=⟨1,fun _ h=>h.1.2⟩;let T₀ : ℝ:=sSup h31;have hT₀_mem_Icc:T₀ ∈ Icc (0 : ℝ) 1:=⟨le_csSup h34 hS0,csSup_le ⟨0,hS0⟩ fun _ h=>h.1.2⟩;have h35:ContinuousOn w (Icc 0 1):=fun t ht=>(hw_ode t ht).continuousWithinAt
  have h36:∀ t ∈ Icc 0 T₀,‖w t‖ ≤ R_w+1:=fun t ht=>by
    rcases eq_or_lt_of_le ht.2 with heq | ht_lt
    · rw [heq]
      by_cases h0:T₀=0
      · rw [h0,hw0];linarith
      · have h37:0 < T₀:=lt_of_le_of_ne hT₀_mem_Icc.1 (Ne.symm h0)
        choose T_k hTk_mem hTk_gt using fun k : ℕ =>
          exists_lt_of_lt_csSup ⟨0,hS0⟩ (sub_lt_self T₀ (one_div_pos.mpr (by positivity:(0 : ℝ) < (k+1 : ℕ))))
        have h38:Tendsto T_k atTop (𝓝 T₀):=tendsto_of_tendsto_of_tendsto_of_le_of_le
          (by simpa only [sub_zero,one_div,Nat.cast_add,Nat.cast_one] using (tendsto_const_nhds (x:=T₀)).sub tendsto_one_div_add_atTop_nhds_zero_nat)
          tendsto_const_nhds (fun k=>(hTk_gt k).le) (fun k=>le_csSup h34 (hTk_mem k))
        have h39:Tendsto (fun k=>‖w (T_k k)‖) atTop (𝓝 ‖w T₀‖):=((continuous_norm.continuousAt.comp_continuousWithinAt (h35 T₀ hT₀_mem_Icc)).tendsto).comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h38
              (Eventually.of_forall fun k=>⟨(hTk_mem k).1.1,(le_csSup h34 (hTk_mem k)).trans hT₀_mem_Icc.2⟩))
        exact le_of_tendsto h39 (Eventually.of_forall fun k=>(hTk_mem k).2 (T_k k) ⟨(hTk_mem k).1.1,le_rfl⟩)
    · obtain ⟨T,hT_mem,hT_gt⟩:=exists_lt_of_lt_csSup ⟨0,hS0⟩ ht_lt
      exact hT_mem.2 t ⟨ht.1,hT_gt.le⟩
  have h40:‖w T₀‖ ≤ R_w:=(by have heq:=h15 T₀ hT₀_mem_Icc h36 T₀ ⟨hT₀_mem_Icc.1,le_rfl⟩;have h42:=h9 T₀ hT₀_mem_Icc;rw [← heq] at h42;exact D164 hn R_coeff M_bd h2 h3 (a ((T₀ : ℂ)*β)) (ha_bd _ (h5 hT₀_mem_Icc)) (w T₀) h42)
  have h43:T₀=1:=by
    by_contra hne
    have h44:T₀ < 1:=lt_of_le_of_ne hT₀_mem_Icc.2 hne;have h45:=(Metric.continuousWithinAt_iff.mp (h35 T₀ hT₀_mem_Icc)) (1 : ℝ) zero_lt_one;obtain ⟨δ,hδ_pos,hδ⟩:=h45;let T₁ : ℝ:=min 1 (T₀+δ / 2)
    have h46:T₁ ∈ h31:=⟨⟨hT₀_mem_Icc.1.trans (lt_min h44 (by linarith)).le,min_le_left _ _⟩,fun t ht=>by
      by_cases h47:t ≤ T₀
      · exact h36 t ⟨ht.1,h47⟩
      · have hwt:=hδ ⟨ht.1,ht.2.trans (min_le_left _ _)⟩ (by rw [Real.dist_eq,abs_of_nonneg (by linarith)];linarith [ht.2.trans (min_le_right _ _)])
        rw [Complex.dist_eq] at hwt
        calc ‖w t‖=‖(w t - w T₀)+w T₀‖:=by ring_nf
          _ ≤ ‖w t - w T₀‖+‖w T₀‖:=norm_add_le _ _
          _ ≤ R_w+1:=by linarith [hwt.le,h40]⟩
    have:=le_csSup h34 h46;dsimp [T₁] at this;linarith [lt_min h44 (by linarith:T₀ < T₀+δ / 2)]
  rw [h43] at h36;have h48:=h15 1 (right_mem_Icc.mpr zero_le_one) h36;intro t ht;exact ⟨D164 hn R_coeff M_bd h2 h3 (a ((t : ℂ)*β)) (ha_bd _ (h5 ht)) (w t) ((h48 t ht).symm ▸ h9 t ht),h48 t ht⟩
lemma D167 {n : ℕ} (hn:2 ≤ n) (R₀ R_coeff R_w : ℝ) (hR₀_pos:0 < R₀) (hRw_pos:0 ≤ R_w) (a : ℂ → Fin (n - 1) → ℂ) (ha_bd:∀ β ∈ closedBall (0 : ℂ) R₀,‖a β‖ ≤ R_coeff)
    {β : ℂ} (hβ:β ∈ closedBall 0 R₀)
    {w₁ w₂ : ℝ → ℂ}
    (h1:∀ s ∈ Icc (0 : ℝ) 1,HasDerivWithinAt w₁
      (β*(quotPoly n (polyOf (a ((s : ℂ)*β)))).eval (D155 (R_w+1) (w₁ s))) (Icc 0 1) s)
    (h2:∀ s ∈ Icc (0 : ℝ) 1,HasDerivWithinAt w₂
      (β*(quotPoly n (polyOf (a ((s : ℂ)*β)))).eval (D155 (R_w+1) (w₂ s))) (Icc 0 1) s)
    (h1_eq:w₁ 1=w₂ 1) :
    w₁ 0=w₂ 0:=by
  let R_q : ℝ:=R_w+1
  have hRq_pos:0 < R_q:=by positivity
  let h0:Set ((Fin (n - 1) → ℂ) × ℂ):=closedBall 0 R_coeff ×ˢ closedBall 0 R_q;let h3:((Fin (n - 1) → ℂ) × ℂ) → ℂ:=fun p=>(quotPoly n (polyOf p.1)).eval p.2;have hf_cd:ContDiff ℂ 2 h3:=D154 hn;have hK_cpt:IsCompact h0:=(isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨K_q,h20⟩:=hK_cpt.exists_bound_of_continuousOn
    (hf_cd.continuous_fderiv (by simp)).continuousOn
  have h4:‖β‖ ≤ R₀:=by simpa [mem_closedBall_zero_iff] using hβ
  let vf : ℝ → ℂ → ℂ:=fun t w=>-β*h3 (a (((1 - t : ℝ) : ℂ)*β),D155 R_q w)
  let h5 : ℝ≥0:=⟨2*R₀*max K_q 0+1,by positivity⟩
  have h6:∀ t ∈ Ico (0 : ℝ) 1,LipschitzOnWith h5 (vf t) univ:=fun t ht=>by
    have ht01:1 - t ∈ Icc (0 : ℝ) 1:=⟨sub_nonneg.mpr ht.2.le,sub_le_self _ ht.1⟩;have h7:((1 - t : ℝ) : ℂ)*β ∈ closedBall 0 R₀:=(by rw [mem_closedBall_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht01.1];exact (mul_le_of_le_one_left (norm_nonneg _) ht01.2).trans h4)
    exact D160 hn R₀ R_coeff R_q K_q hR₀_pos.le hRq_pos.le h20 (by simpa [norm_neg] using h4) (mem_closedBall_zero_iff.mpr (ha_bd _ h7))
  let v₁ : ℝ → ℂ:=fun t=>w₁ (1 - t);let v₂ : ℝ → ℂ:=fun t=>w₂ (1 - t)
  have h8:∀ w : ℝ → ℂ,(∀ s ∈ Icc (0 : ℝ) 1,HasDerivWithinAt w
        (β*(quotPoly n (polyOf (a ((s : ℂ)*β)))).eval (D155 R_q (w s))) (Icc 0 1) s) →
      ∀ t ∈ Icc (0 : ℝ) 1,HasDerivWithinAt (fun u=>w (1 - u)) (vf t (w (1 - t))) (Icc 0 1) t:=by
    intro w hw t ht;have h9:1 - t ∈ Icc (0 : ℝ) 1:=⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩;have h10:HasDerivWithinAt (fun u : ℝ=>1 - u) (-1) (Icc 0 1) t:=((hasDerivAt_id t).const_sub 1).hasDerivWithinAt.congr_deriv (by ring);have hcomp:=(hw (1 - t) h9).scomp t h10 (fun u hu=>⟨sub_nonneg.mpr hu.2,sub_le_self _ hu.1⟩);refine hcomp.congr_deriv ?_;simp only [vf,h3,neg_smul,one_smul];ring
  have hv1:=h8 w₁ h1;have hv2:=h8 w₂ h2;have hc1:ContinuousOn v₁ (Icc 0 1):=fun t ht=>(hv1 t ht).continuousWithinAt;have hc2:ContinuousOn v₂ (Icc 0 1):=fun t ht=>(hv2 t ht).continuousWithinAt
  have hd1:∀ t ∈ Ico 0 1,HasDerivWithinAt v₁ (vf t (v₁ t)) (Ici t) t:=fun t ht =>
    (hv1 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Iio 1,isOpen_Iio,ht.2,fun u hu=>⟨le_trans ht.1 hu.2,le_of_lt hu.1⟩⟩)
  have hd2:∀ t ∈ Ico 0 1,HasDerivWithinAt v₂ (vf t (v₂ t)) (Ici t) t:=fun t ht =>
    (hv2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Iio 1,isOpen_Iio,ht.2,fun u hu=>⟨le_trans ht.1 hu.2,le_of_lt hu.1⟩⟩)
  have h17:=dist_le_of_approx_trajectories_ODE_of_mem h6
    hc1 hd1 (fun _ _=>by dsimp only [v₁];rw [dist_self]) (fun _ _=>trivial)
    hc2 hd2 (fun _ _=>by dsimp only [v₂];rw [dist_self]) (fun _ _=>trivial)
    (by dsimp only [v₁,v₂];rw [sub_zero,h1_eq,dist_self])
  have h18:=h17 1 (right_mem_Icc.mpr zero_le_one);simp only [gronwallBound,zero_add,zero_div,zero_mul,ite_self,dist_eq_norm] at h18;have h19:v₁ 1=v₂ 1:=eq_of_sub_eq_zero (norm_le_zero_iff.mp h18);simpa [v₁,v₂] using h19
end SourceFlowSection
section TaylorAndParsevalSection
lemma D168 {f : ℂ → ℂ} {c_seq : ℕ → ℂ} {R : ℝ} (hR:0 < R) (hsum:∀ β ∈ ball (0 : ℂ) R,HasSum (fun m=>c_seq m*β^m) (f β)):∀ k : ℕ,iteratedDeriv k f 0=(k.factorial : ℂ)*c_seq k:=by
  intro k
  induction k generalizing f c_seq R with
  | zero =>
    rw [iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,one_mul];have h0:=hsum 0 (mem_ball_self hR)
    have h1:HasSum (fun m=>c_seq m*(0 : ℂ)^m) (c_seq 0):=by
      have hsingle:HasSum (fun m=>if m=0 then c_seq 0 else 0) (c_seq 0):=hasSum_ite_eq 0 (c_seq 0);refine hsingle.congr_fun fun m=>?_
      cases m with
      | zero=>simp
      | succ m=>simp [zero_pow (Nat.succ_ne_zero m)]
    exact h0.unique h1
  | succ k ih =>
    let r₂ : ℝ:=3*R / 4
    have hr₂_pos:0 < r₂:=by dsimp [r₂];linarith
    have h2:(r₂ : ℂ) ∈ ball (0 : ℂ) R:=(by rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_of_nonneg hr₂_pos.le];dsimp [r₂];linarith);have hs_r2:Summable (fun m=>c_seq m*(r₂ : ℂ)^m):=(hsum r₂ h2).summable
    have htend:Tendsto (fun m=>‖c_seq m*(r₂ : ℂ)^m‖) atTop (𝓝 0) :=
      by simpa only [norm_zero] using hs_r2.tendsto_atTop_zero.norm
    obtain ⟨M,hM⟩:=htend.bddAbove_range;let M' : ℝ:=max M 1;let c' : ℕ → ℂ:=fun m=>((m+1 : ℕ) : ℂ)*c_seq (m+1);let F : ℕ → ℂ → ℂ:=fun m β=>c_seq m*β^m
    have h3:∀ m,DifferentiableOn ℂ (F m) (ball 0 (R / 2)):=fun m =>
      (differentiable_const _ |>.mul (differentiable_id.pow m)).differentiableOn
    let u : ℕ → ℝ:=fun m=>M'*(2 / 3 : ℝ)^m;have h4:Summable u:=(summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left M'
    have h5:∀ m (β : ℂ),β ∈ ball (0 : ℂ) (R / 2) → ‖F m β‖ ≤ u m:=by
      intro m β hβ;rw [mem_ball_zero_iff] at hβ;have h6:‖c_seq m‖*r₂^m ≤ M':=(by have hle:‖c_seq m*(r₂ : ℂ)^m‖ ≤ M:=hM (Set.mem_range_self m);rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr₂_pos.le] at hle;exact hle.trans (le_max_left _ _));dsimp only [F,u];rw [norm_mul,norm_pow];have h7:‖β‖^m ≤ (R / 2)^m:=pow_le_pow_left₀ (norm_nonneg _) hβ.le m;have h8:(R / 2)^m=r₂^m*(2 / 3 : ℝ)^m:=(by rw [← mul_pow];congr 1;dsimp [r₂];field_simp [hR.ne'];ring)
      calc ‖c_seq m‖*‖β‖^m ≤ ‖c_seq m‖*(R / 2)^m :=
            mul_le_mul_of_nonneg_left h7 (norm_nonneg _)
        _ = (‖c_seq m‖*r₂^m)*(2 / 3 : ℝ)^m:=by rw [h8,mul_assoc]
        _ ≤ M'*(2 / 3 : ℝ)^m:=mul_le_mul_of_nonneg_right h6 (by positivity)
    have h9:∀ β ∈ ball (0 : ℂ) (R / 2),HasSum (fun m=>c' m*β^m) (deriv f β):=by
      intro β hβ;have hd:=Complex.hasSum_deriv_of_summable_norm h4 h3 isOpen_ball h5 hβ
      have h10:deriv (fun w=>∑' m,F m w) β=deriv f β:=by
        refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [isOpen_ball.mem_nhds (ball_subset_ball (show R/2 ≤ R by linarith) hβ)] with w hw
        exact (hsum w hw).tsum_eq
      rw [h10] at hd;have hshift:=(hasSum_nat_add_iff' (k:=1) (f:=fun m=>deriv (F m) β) (g:=deriv f β)).mpr hd;simp only [Finset.sum_range_one] at hshift
      have h0:deriv (F 0) β=0:=by simp [F]
      rw [h0,sub_zero] at hshift;refine hshift.congr_fun fun m=>?_;dsimp only [F,c']
      have hdd:HasDerivAt (fun w : ℂ=>c_seq (m+1)*w^(m+1)) (((m+1 : ℕ) : ℂ)*c_seq (m+1)*β^m) β:=by
        simpa [mul_assoc,mul_comm,mul_left_comm] using
          ((hasDerivAt_pow (m+1) β).const_mul (c_seq (m+1)))
      exact hdd.deriv.symm
    rw [iteratedDeriv_succ',ih (half_pos hR) h9];dsimp only [c'];rw [Nat.factorial_succ,Nat.cast_mul];ring
set_option maxHeartbeats 3200000 in
lemma D169 {f g : ℂ → ℂ} {R : ℝ} (hR:0 < R) (hf:DifferentiableOn ℂ f (ball 0 R)) (hg:DifferentiableOn ℂ g (ball 0 R)) (k : ℕ):(k.factorial : ℂ)⁻¹*iteratedDeriv k (fun w=>f w*g w) 0=∑ i ∈ Finset.range (k+1),((i.factorial : ℂ)⁻¹*iteratedDeriv i f 0)*(((k - i).factorial : ℂ)⁻¹*iteratedDeriv (k - i) g 0):=by
  let cf : ℕ → ℂ:=fun m=>(m.factorial : ℂ)⁻¹*iteratedDeriv m f 0;let cg : ℕ → ℂ:=fun m=>(m.factorial : ℂ)⁻¹*iteratedDeriv m g 0
  have h0:∀ β ∈ ball (0 : ℂ) R,HasSum (fun m=>cf m*β^m) (f β):=fun β hβ=>by
    have h:=Complex.hasSum_taylorSeries_on_ball hf hβ;refine h.congr_fun fun m=>?_;dsimp only [cf];rw [sub_zero,smul_eq_mul,smul_eq_mul];ring
  have h2:∀ β ∈ ball (0 : ℂ) R,HasSum (fun m=>cg m*β^m) (g β):=fun β hβ=>by
    have h:=Complex.hasSum_taylorSeries_on_ball hg hβ;refine h.congr_fun fun m=>?_;dsimp only [cg];rw [sub_zero,smul_eq_mul,smul_eq_mul];ring
  let r₂ : ℝ:=3*R / 4
  have hr₂_pos:0 < r₂:=by dsimp [r₂];linarith
  have h3:(r₂ : ℂ) ∈ ball (0 : ℂ) R:=(by rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_of_nonneg hr₂_pos.le];dsimp [r₂];linarith)
  have h4:∀ β ∈ ball (0 : ℂ) (R / 2),Summable (fun m=>‖cf m*β^m‖):=by
    intro β hβ;rw [mem_ball_zero_iff] at hβ;have hs:=(h0 r₂ h3).summable.norm;obtain ⟨M,hM⟩:=hs.tendsto_atTop_zero.bddAbove_range
    refine ((summable_geometric_of_lt_one (by positivity) (by norm_num:(2 / 3 : ℝ) < 1)).mul_left (max M 1)).of_norm_bounded
      (fun m=>?_)
    rw [norm_norm,norm_mul,norm_pow];have h5:‖cf m‖*r₂^m ≤ max M 1:=(by have h1:‖cf m*(r₂ : ℂ)^m‖ ≤ M:=hM (Set.mem_range_self m);rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr₂_pos.le] at h1;exact h1.trans (le_max_left _ _));have h6:(R / 2)^m=r₂^m*(2 / 3 : ℝ)^m:=(by rw [← mul_pow];congr 1;dsimp [r₂];field_simp [hR.ne'];ring)
    calc ‖cf m‖*‖β‖^m ≤ ‖cf m‖*(R / 2)^m:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hβ.le m) (norm_nonneg _)
      _ = (‖cf m‖*r₂^m)*(2 / 3 : ℝ)^m:=by rw [h6,mul_assoc]
      _ ≤ max M 1*(2 / 3 : ℝ)^m:=mul_le_mul_of_nonneg_right h5 (by positivity)
  have h7:∀ β ∈ ball (0 : ℂ) (R / 2),Summable (fun m=>‖cg m*β^m‖):=by
    intro β hβ;rw [mem_ball_zero_iff] at hβ;have hs:=(h2 r₂ h3).summable.norm;obtain ⟨M,hM⟩:=hs.tendsto_atTop_zero.bddAbove_range
    refine ((summable_geometric_of_lt_one (by positivity) (by norm_num:(2 / 3 : ℝ) < 1)).mul_left (max M 1)).of_norm_bounded
      (fun m=>?_)
    rw [norm_norm,norm_mul,norm_pow];have h5:‖cg m‖*r₂^m ≤ max M 1:=(by have h1:‖cg m*(r₂ : ℂ)^m‖ ≤ M:=hM (Set.mem_range_self m);rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr₂_pos.le] at h1;exact h1.trans (le_max_left _ _));have h6:(R / 2)^m=r₂^m*(2 / 3 : ℝ)^m:=(by rw [← mul_pow];congr 1;dsimp [r₂];field_simp [hR.ne'];ring)
    calc ‖cg m‖*‖β‖^m ≤ ‖cg m‖*(R / 2)^m:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hβ.le m) (norm_nonneg _)
      _ = (‖cg m‖*r₂^m)*(2 / 3 : ℝ)^m:=by rw [h6,mul_assoc]
      _ ≤ max M 1*(2 / 3 : ℝ)^m:=mul_le_mul_of_nonneg_right h5 (by positivity)
  have h8:∀ β ∈ ball (0 : ℂ) (R / 2),HasSum (fun m=>(∑ i ∈ Finset.range (m+1),cf i*cg (m - i))*β^m) (f β*g β):=by
    intro β hβ;have h9:β ∈ ball (0 : ℂ) R:=ball_subset_ball (by linarith) hβ;have hs1:=(h0 β h9).summable;have hs2:=(h2 β h9).summable;have hsn1:=h4 β hβ;have h11:=h7 β hβ;have h12:Summable (fun p : ℕ × ℕ=>(cf p.1*β^p.1)*(cg p.2*β^p.2)):=Summable.of_norm (by simpa only [norm_mul] using hsn1.mul_of_nonneg h11 (fun _=>norm_nonneg _) (fun _=>norm_nonneg _));have hcp:=hs1.tsum_mul_tsum_eq_tsum_sum_range hs2 h12;rw [(h0 β h9).tsum_eq,(h2 β h9).tsum_eq] at hcp;have hsum_range:=summable_sum_mul_range_of_summable_mul (f:=fun n=>cf n*β^n) (g:=fun n=>cg n*β^n) h12
    have h14:(fun m=>∑ i ∈ Finset.range (m+1),(cf i*β^i)*(cg (m - i)*β^(m - i)))=fun m=>(∑ i ∈ Finset.range (m+1),cf i*cg (m - i))*β^m:=by
      ext m;rw [Finset.sum_mul];refine Finset.sum_congr rfl fun i hi=>?_;rw [Finset.mem_range] at hi
      calc (cf i*β^i)*(cg (m - i)*β^(m - i))
          = (cf i*cg (m - i))*(β^i*β^(m - i)):=by ring
        _ = (cf i*cg (m - i))*β^(i+(m - i)):=by rw [← pow_add]
        _ = (cf i*cg (m - i))*β^m:=by rw [Nat.add_sub_of_le (by omega)]
    rw [hcp,← h14];simpa only [h14] using hsum_range.hasSum
  have hid:=D168 (half_pos hR) h8 k;have hfk:(k.factorial : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k);rw [hid,← mul_assoc,inv_mul_cancel₀ hfk,one_mul]
noncomputable def D170 : ℕ → (ℕ → ℂ[X]) → ℕ → ℂ[X]
  | 0,_,k=>if k=0 then 1 else 0
  | m+1,p,k=>∑ i ∈ Finset.range (k+1),p i*D170 m p (k - i)
lemma D171 {w : ℂ → ℂ} {p : ℕ → ℂ[X]} {z : ℂ} {R : ℝ} (hR:0 < R) (hw:DifferentiableOn ℂ w (ball 0 R)):∀ m k : ℕ,(∀ j ≤ k,(j.factorial : ℂ)⁻¹*iteratedDeriv j w 0=(p j).eval z) → (k.factorial : ℂ)⁻¹*iteratedDeriv k (fun β=>w β^m) 0=(D170 m p k).eval z:=by
  intro m
  induction m with
  | zero =>
    intro k _;simp only [pow_zero,D170]
    cases k with
    | zero=>simp
    | succ k =>
      simp only [Nat.succ_ne_zero,↓reduceIte,eval_zero];rw [iteratedDeriv_const,if_neg (Nat.succ_ne_zero k),mul_zero]
  | succ m ih =>
    intro k hcoeff
    have h0:(fun β=>w β^(m+1))=fun β=>w β*(w β^m):=by ext β;rw [pow_succ']
    rw [h0];have h1:=D169 (f:=w) (g:=fun β=>w β^m) hR hw (hw.pow m) k;rw [h1];simp only [D170,eval_finsetSum,eval_mul];refine Finset.sum_congr rfl fun i hi=>?_;rw [Finset.mem_range] at hi;rw [hcoeff i (by omega),ih (k - i) (fun j hj=>hcoeff j (by omega))]
noncomputable def pochC (a : ℂ) : ℕ → ℂ
  | 0=>1
  | k+1=>pochC a k*(a+(k : ℂ))
lemma D172 (a : ℂ) (k : ℕ):pochC a k=∏ i ∈ Finset.range k,(a+(i : ℂ)):=by
  induction k with
  | zero=>simp [pochC]
  | succ k ih=>rw [pochC,Finset.prod_range_succ,ih]
lemma D173 (n k : ℕ) (hn:0 < n):((n*k+1 : ℕ) : ℂ)*pochC (1 / (n : ℂ)) k=pochC (1+1 / (n : ℂ)) k:=by
  have h0:(n : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr hn.ne'
  induction k with
  | zero=>simp [pochC]
  | succ k ih =>
    rw [pochC,pochC];have h1:((n*(k+1)+1 : ℕ) : ℂ)*(1 / (n : ℂ)+(k : ℂ))=(1+1 / (n : ℂ)+(k : ℂ))*((n*k+1 : ℕ) : ℂ):=(by push_cast;field_simp [h0];ring)
    calc ((n*(k+1)+1 : ℕ) : ℂ)*(pochC (1 / (n : ℂ)) k*(1 / (n : ℂ)+(k : ℂ)))
        = pochC (1 / (n : ℂ)) k*(((n*(k+1)+1 : ℕ) : ℂ)*(1 / (n : ℂ)+(k : ℂ))):=by ring
      _ = pochC (1 / (n : ℂ)) k*((1+1 / (n : ℂ)+(k : ℂ))*((n*k+1 : ℕ) : ℂ)):=by rw [h1]
      _ = (((n*k+1 : ℕ) : ℂ)*pochC (1 / (n : ℂ)) k)*(1+1 / (n : ℂ)+(k : ℂ)):=by ring
      _ = pochC (1+1 / (n : ℂ)) k*(1+1 / (n : ℂ)+(k : ℂ)):=by rw [ih]
lemma D174 (a b : ℂ) (k : ℕ):∑ i ∈ Finset.range (k+1),(pochC a i / (i.factorial : ℂ))*(pochC b (k - i) / ((k - i).factorial : ℂ))=pochC (a+b) k / (k.factorial : ℂ):=by
  induction k with
  | zero=>simp [pochC]
  | succ k ih =>
    have h0:∀ n' : ℕ,∀ x y : ℂ,∑ i ∈ Finset.range (n'+1),((n'.choose i : ℂ))*pochC x i*pochC y (n' - i)=pochC (x+y) n':=by
      intro n'
      induction n' with
      | zero=>intro x y;simp [pochC]
      | succ m ihm =>
        intro x y
        have h1:pochC (x+y) (m+1)=∑ i ∈ Finset.range (m+1),((m.choose i : ℂ))*pochC x i*pochC y (m - i)*((x+(i : ℂ))+(y+((m - i : ℕ) : ℂ))):=by
          rw [pochC]
          have h2:∀ i ∈ Finset.range (m+1),(x+y+(m : ℂ))=(x+(i : ℂ))+(y+((m - i : ℕ) : ℂ)):=by
            intro i hi;rw [Finset.mem_range] at hi
            have h3:(i : ℂ)+((m - i : ℕ) : ℂ)=(m : ℂ):=by exact_mod_cast Nat.add_sub_of_le (by omega)
            rw [← h3];ring
          calc pochC (x+y) m*(x+y+(m : ℂ))
              = (∑ i ∈ Finset.range (m+1),(m.choose i : ℂ)*pochC x i*pochC y (m - i))*(x+y+(m : ℂ)):=by rw [ihm x y]
            _ = ∑ i ∈ Finset.range (m+1),
                  (m.choose i : ℂ)*pochC x i*pochC y (m - i)*(x+y+(m : ℂ)):=Finset.sum_mul _ _ _
            _ = _:=Finset.sum_congr rfl fun i hi=>by rw [h2 i hi]
        rw [h1];have h4:∀ i,(m.choose i : ℂ)*pochC x i*pochC y (m - i)*((x+(i : ℂ))+(y+((m - i : ℕ) : ℂ)))=(m.choose i : ℂ)*pochC x i*pochC y (m - i)*(x+(i : ℂ))+(m.choose i : ℂ)*pochC x i*pochC y (m - i)*(y+((m - i : ℕ) : ℂ)):=fun i=>mul_add _ _ _;simp_rw [h4];rw [Finset.sum_add_distrib];have h5:∑ i ∈ Finset.range (m+1),(m.choose i : ℂ)*pochC x i*pochC y (m - i)*(x+(i : ℂ))=∑ i ∈ Finset.range (m+1),(m.choose i : ℂ)*pochC x (i+1)*pochC y (m - i):=(by refine Finset.sum_congr rfl fun i _=>?_;rw [pochC];ring);have h6:∑ i ∈ Finset.range (m+1),(m.choose i : ℂ)*pochC x i*pochC y (m - i)*(y+((m - i : ℕ) : ℂ))=∑ i ∈ Finset.range (m+1),(m.choose i : ℂ)*pochC x i*pochC y (m - i+1):=(by refine Finset.sum_congr rfl fun i _=>?_;rw [pochC];ring);rw [h5,h6,Finset.sum_range_succ' _ (m+1)]
        have h7:∑ i ∈ Finset.range (m+1),((m+1).choose (i+1) : ℂ)*pochC x (i+1)*pochC y (m+1 - (i+1))=∑ i ∈ Finset.range (m+1),((m.choose i : ℂ)+(m.choose (i+1) : ℂ))*pochC x (i+1)*pochC y (m - i):=(by refine Finset.sum_congr rfl fun i _=>?_;rw [Nat.succ_sub_succ,Nat.choose_succ_succ,Nat.cast_add]);rw [h7];simp_rw [add_mul];rw [Finset.sum_add_distrib]
        have h8:∑ i ∈ Finset.range (m+1),(m.choose i : ℂ)*pochC x i*pochC y (m - i+1)=((m+1).choose 0 : ℂ)*pochC x 0*pochC y (m+1 - 0)+∑ i ∈ Finset.range (m+1),(m.choose (i+1) : ℂ)*pochC x (i+1)*pochC y (m - i):=by
          rw [Finset.sum_range_succ' (fun i=>(m.choose i : ℂ)*pochC x i*pochC y (m - i+1)) m]
          rw [Finset.sum_range_succ (fun i=>(m.choose (i+1) : ℂ)*pochC x (i+1)*pochC y (m - i)) m]
          simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m),Nat.cast_zero,zero_mul,add_zero]
          have hh:∑ i ∈ Finset.range m,(m.choose (i+1) : ℂ)*pochC x (i+1)*pochC y (m - (i+1)+1)=∑ i ∈ Finset.range m,(m.choose (i+1) : ℂ)*pochC x (i+1)*pochC y (m - i):=Finset.sum_congr rfl fun i hi=>by
            rw [Finset.mem_range] at hi;rw [show m - (i+1)+1=m - i by omega]
          rw [hh];simp only [Nat.choose_zero_right,Nat.sub_zero,Nat.cast_one];ring
        rw [h8];ring
    have hcv:=h0 (k+1) a b;have hfk:(((k+1).factorial : ℕ) : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _);rw [eq_div_iff hfk,Finset.sum_mul];rw [← hcv];refine Finset.sum_congr rfl fun i hi=>?_;rw [Finset.mem_range] at hi;have hfi:(i.factorial : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i);have h16:(((k+1 - i).factorial : ℕ) : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _);have h17:((k+1).choose i : ℂ)*(i.factorial : ℂ)*(((k+1 - i).factorial : ℕ) : ℂ)=(((k+1).factorial : ℕ) : ℂ):=(by exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega:i ≤ k+1))
    calc (pochC a i / (i.factorial : ℂ))*(pochC b (k+1 - i) / ((k+1 - i).factorial : ℂ))*(((k+1).factorial : ℕ) : ℂ)
        = pochC a i*pochC b (k+1 - i)*((((k+1).factorial : ℕ) : ℂ) / ((i.factorial : ℂ)*((k+1 - i).factorial : ℂ))):=by ring
      _ = pochC a i*pochC b (k+1 - i)*((k+1).choose i : ℂ):=by
            rw [← h17];field_simp [hfi,h16]
      _ = ((k+1).choose i : ℂ)*pochC a i*pochC b (k+1 - i):=by ring
lemma D175 {R:Type*} [CommSemiring R] {p q:R[X]} {d₁ d₂ : ℕ} (hp:p.natDegree ≤ d₁) (hq:q.natDegree ≤ d₂):(p*q).coeff (d₁+d₂)=p.coeff d₁*q.coeff d₂:=by
  rw [coeff_mul,Finset.sum_eq_single (d₁,d₂)]
  · intro ij hij h3
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    by_cases h1:d₁ < ij.1
    · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt h1),zero_mul]
    · have hne':ij.1 ≠ d₁ ∨ ij.2 ≠ d₂:=by by_contra hc;push_neg at hc;exact h3 (Prod.ext hc.1 hc.2)
      have h2:d₂ < ij.2:=by omega
      have h0:q.coeff ij.2=0:=coeff_eq_zero_of_natDegree_lt (hq.trans_lt h2);rw [h0,mul_zero]
  · simp
noncomputable def D176 (m : ℕ) (L : ℕ → ℂ) (k : ℕ) : ℂ:=match m with
  | 0=>if k=0 then 1 else 0
  | m+1=>∑ i ∈ Finset.range (k+1),L i*D176 m L (k - i)
lemma D177 {n : ℕ} (p : ℕ → ℂ[X]) (L : ℕ → ℂ) (hp_deg:∀ k,(p k).natDegree ≤ n*k+1) (hp_coeff:∀ k,(p k).coeff (n*k+1)=L k):∀ m k : ℕ,(D170 m p k).natDegree ≤ n*k+m ∧ (D170 m p k).coeff (n*k+m)=D176 m L k:=by
  intro m
  induction m with
  | zero =>
    intro k
    cases k <;> simp [D170,D176]
  | succ m ih =>
    intro k;simp only [D170,D176]
    have h0:∀ i ∈ Finset.range (k+1),(p i*D170 m p (k - i)).natDegree ≤ n*k+(m+1):=by
      intro i hi;rw [Finset.mem_range] at hi;refine (natDegree_mul_le).trans ?_;have h1:=hp_deg i;have h2:=(ih (k - i)).1;have h3:n*i+n*(k - i)=n*k:=(by rw [← mul_add,Nat.add_sub_of_le (by omega)]);omega
    refine ⟨(natDegree_sum_le _ _).trans (Finset.sup_le fun i hi=>h0 i hi),?_⟩;rw [finsetSum_coeff];refine Finset.sum_congr rfl fun i hi=>?_;rw [Finset.mem_range] at hi;have h4:=hp_deg i;have h5:=(ih (k - i)).1
    have h6:(n*i+1)+(n*(k - i)+m)=n*k+(m+1):=by
      have h3:n*i+n*(k - i)=n*k:=(by rw [← mul_add,Nat.add_sub_of_le (by omega)]);omega
    rw [← h6,D175 h4 h5,hp_coeff i,(ih (k - i)).2]
lemma D178 (a : ℂ) (m k : ℕ):D176 m (fun i=>pochC a i / (i.factorial : ℂ)) k=pochC ((m : ℂ)*a) k / (k.factorial : ℂ):=by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero=>simp [D176,pochC]
    | succ k =>
      simp only [D176,Nat.cast_zero,zero_mul,D172,zero_add];rw [Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos k)) (by simp),zero_div];simp
  | succ m ih =>
    simp only [D176]
    have h0:∑ i ∈ Finset.range (k+1),(pochC a i / (i.factorial : ℂ))*D176 m (fun j=>pochC a j / (j.factorial : ℂ)) (k - i)=∑ i ∈ Finset.range (k+1),(pochC a i / (i.factorial : ℂ))*(pochC ((m : ℂ)*a) (k - i) / ((k - i).factorial : ℂ)):=Finset.sum_congr rfl fun i _=>by rw [ih (k - i)]
    rw [h0,D174 a ((m : ℂ)*a) k];congr 2;push_cast;ring
lemma D179 {ι : Type*} (s:Finset ι) (f : ι → ℂ → ℂ) (k : ℕ) (x : ℂ) (hf:∀ i ∈ s,ContDiffAt ℂ k (f i) x):iteratedDeriv k (fun z=>∑ i ∈ s,f i z) x=∑ i ∈ s,iteratedDeriv k (f i) x:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [iteratedDeriv_const]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha];have h0:ContDiffAt ℂ k (f a) x:=hf a (Finset.mem_insert_self a s);have h1:ContDiffAt ℂ k (fun z=>∑ i ∈ s,f i z) x:=ContDiffAt.sum fun i hi=>hf i (Finset.mem_insert_of_mem hi);rw [iteratedDeriv_fun_add h0 h1,ih (fun i hi=>hf i (Finset.mem_insert_of_mem hi))]
noncomputable def D180 (n : ℕ) (c_q : ℕ → ℕ → ℂ) (p : ℕ → ℂ[X]) (k : ℕ) : ℂ[X]:=C (((k+1 : ℕ) : ℂ)⁻¹)*(C (n : ℂ)⁻¹*D170 (n+1) p k+∑ d ∈ Finset.range n,∑ i ∈ Finset.range (k+1),C (c_q d i)*D170 d p (k - i))
noncomputable def D181 (n : ℕ) (c_q : ℕ → ℕ → ℂ) : ℕ → (ℕ → ℂ[X])
  | 0=>fun _=>X
  | k+1=>fun j=>if j ≤ k then D181 n c_q k j else D180 n c_q (D181 n c_q k) k
noncomputable def D182 (n : ℕ) (c_q : ℕ → ℕ → ℂ) (k : ℕ) : ℂ[X]:=D181 n c_q k k
lemma D183 (n : ℕ) (c_q : ℕ → ℕ → ℂ):∀ k j : ℕ,j ≤ k → D181 n c_q k j=D182 n c_q j:=by
  intro k
  induction k with
  | zero =>
    intro j hj;have:j=0:=Nat.le_zero.mp hj;subst this;rfl
  | succ k ih =>
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · have h0:j ≤ k:=Nat.lt_succ_iff.mp hlt
      dsimp only [D181];rw [if_pos h0,ih j h0]
    · rfl
lemma D184 {m : ℕ} {p₁ p₂ : ℕ → ℂ[X]} {k : ℕ} (h:∀ j ≤ k,p₁ j=p₂ j):D170 m p₁ k=D170 m p₂ k:=by
  induction m generalizing k with
  | zero=>simp [D170]
  | succ m ih =>
    simp only [D170];refine Finset.sum_congr rfl fun i hi=>?_;rw [Finset.mem_range] at hi;rw [h i (by omega),ih (fun j hj=>h j (by omega))]
lemma D185 (n : ℕ) (c_q : ℕ → ℕ → ℂ):D182 n c_q 0=X:=rfl
lemma D186 (n : ℕ) (c_q : ℕ → ℕ → ℂ) (k : ℕ):D182 n c_q (k+1)=D180 n c_q (D182 n c_q) k:=by
  dsimp only [D182,D181];rw [if_neg (Nat.not_succ_le_self k)];dsimp only [D180];have h0:∀ j ≤ k,D181 n c_q k j=D182 n c_q j:=D183 n c_q k;congr 1;congr 1
  · congr 1;exact D184 h0
  · refine Finset.sum_congr rfl fun d _=>Finset.sum_congr rfl fun i hi=>?_
    rw [Finset.mem_range] at hi;congr 1;exact D184 (fun j hj=>h0 j (by omega))
noncomputable def D187 (φ_p : ℕ → ℂ[X]) : ℕ → (ℕ → ℂ[X])
  | 0=>fun _=>1
  | k+1=>fun j=>if j ≤ k then D187 φ_p k j else
      C (1 / 2 : ℂ)*((φ_p (k+1)).derivative - ∑ i ∈ Finset.Ioo 0 (k+1),D187 φ_p k i*D187 φ_p k (k+1 - i))
noncomputable def D188 (φ_p : ℕ → ℂ[X]) (k : ℕ) : ℂ[X]:=D187 φ_p k k
lemma D189 (φ_p : ℕ → ℂ[X]):∀ k j : ℕ,j ≤ k → D187 φ_p k j=D188 φ_p j:=by
  intro k
  induction k with
  | zero =>
    intro j hj;have:j=0:=Nat.le_zero.mp hj;subst this;rfl
  | succ k ih =>
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · have h0:j ≤ k:=Nat.lt_succ_iff.mp hlt
      dsimp only [D187];rw [if_pos h0,ih j h0]
    · rfl
lemma D190 (φ_p : ℕ → ℂ[X]):D188 φ_p 0=1:=rfl
lemma D191 (φ_p : ℕ → ℂ[X]) (k : ℕ):D188 φ_p (k+1)=C (1 / 2 : ℂ)*((φ_p (k+1)).derivative - ∑ i ∈ Finset.Ioo 0 (k+1),D188 φ_p i*D188 φ_p (k+1 - i)):=by
  change D187 φ_p (k+1) (k+1)=_;dsimp only [D187];rw [if_neg (Nat.not_succ_le_self k)];have h0:=D189 φ_p k
  exact congrArg (fun S=>C (1 / 2 : ℂ)*((φ_p (k+1)).derivative - S)) (Finset.sum_congr rfl fun i hi=>by
      rw [Finset.mem_Ioo] at hi
      rw [h0 i (by omega),h0 (k+1 - i) (by omega)])
private lemma D192 {R₀ : ℝ} (hR₀_pos:0 < R₀) {g : ℂ → ℂ} (hg_diff:DifferentiableOn ℂ g (ball 0 R₀)) (hg_ne:∀ β ∈ ball (0 : ℂ) R₀,g β ≠ 0) (hg0:g 0=1):∃ S : ℂ → ℂ,ContinuousOn S (ball 0 R₀) ∧ DifferentiableOn ℂ S (ball 0 R₀) ∧ S 0=1 ∧ ∀ β,S β^2=g β:=by
  have h2:IsSimplyConnected (ball (0 : ℂ) R₀):=by
    haveI:ContractibleSpace (ball (0 : ℂ) R₀):=(convex_ball (0 : ℂ) R₀).contractibleSpace (Metric.nonempty_ball.mpr hR₀_pos)
    exact SimplyConnectedSpace.ofContractible (ball (0 : ℂ) R₀)
  obtain ⟨S_raw,hS_raw_cont,h9⟩:=Complex.exists_continuousOn_pow_eq h2 isOpen_ball
    hg_diff.continuousOn (by rintro ⟨β,hβ,heq⟩;exact hg_ne β hβ heq) (by norm_num:2 ≠ 0)
  have h3:S_raw 0^2=1:=by rw [h9 0,hg0]
  let S : ℂ → ℂ:=fun β=>if S_raw 0=1 then S_raw β else -S_raw β
  have hS_cont:ContinuousOn S (ball 0 R₀):=by dsimp only [S];split_ifs <;> [exact hS_raw_cont;exact hS_raw_cont.neg]
  have h4:∀ β,S β^2=g β:=fun β=>by dsimp only [S];split_ifs <;> simp [h9 β]
  have h5:S 0=1:=by dsimp only [S];rcases sq_eq_one_iff.mp h3 with h1 | h1 <;> simp [h1]
  have h6:DifferentiableOn ℂ S (ball 0 R₀):=fun β₀ hβ₀=>by
    have hg_da:DifferentiableAt ℂ g β₀:=hg_diff.differentiableAt (isOpen_ball.mem_nhds hβ₀);have hS_ca:ContinuousAt S β₀:=hS_cont.continuousAt (isOpen_ball.mem_nhds hβ₀);have h7:S β₀ ≠ 0:=fun h0=>hg_ne β₀ hβ₀ (by simpa [h0] using (h4 β₀).symm)
    have htend_sum:Tendsto (fun β=>S β+S β₀) (𝓝[≠] β₀) (𝓝 (2*S β₀)):=(by simpa [two_mul] using (hS_ca.tendsto.mono_left nhdsWithin_le_nhds).add tendsto_const_nhds)
    have hdiv:=(hasDerivAt_iff_tendsto_slope.mp hg_da.hasDerivAt).div htend_sum (mul_ne_zero (by norm_num) h7)
    have h8:Tendsto (slope S β₀) (𝓝[≠] β₀) (𝓝 (deriv g β₀ / (2*S β₀))):=by
      refine hdiv.congr' ?_
      filter_upwards [htend_sum.eventually_ne (mul_ne_zero (by norm_num) h7),self_mem_nhdsWithin] with β hsumβ hneβ
      simp only [Pi.div_apply,slope_def_field];rw [← h4 β,← h4 β₀,show S β^2 - S β₀^2=(S β - S β₀)*(S β+S β₀) by ring];field_simp [sub_ne_zero.mpr hneβ,hsumβ]
    exact (hasDerivAt_iff_tendsto_slope.mpr h8).differentiableAt.differentiableWithinAt
  exact ⟨S,hS_cont,h6,h5,h4⟩
private lemma D193 {n : ℕ} (hn:2 ≤ n) (c_q : ℕ → ℕ → ℂ):∀ k : ℕ,(D182 n c_q k).natDegree ≤ n*k+1 ∧ (D182 n c_q k).coeff (n*k+1)=pochC (1 / (n : ℂ)) k / (k.factorial : ℂ):=by
  let φ_p:=D182 n c_q;let L_φ : ℕ → ℂ:=fun k=>pochC (1 / (n : ℂ)) k / (k.factorial : ℂ);intro k;induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero=>simp [φ_p,D185,L_φ,pochC]
    | succ k =>
      have h0:∀ j ≤ k,(φ_p j).natDegree ≤ n*j+1 ∧ (φ_p j).coeff (n*j+1)=L_φ j:=fun j hj=>ih j (Nat.lt_succ_of_le hj);let h1 : ℕ → ℂ[X]:=fun j=>if j ≤ k then φ_p j else (L_φ j) • X^(n*j+1)
      have h2:∀ j,(h1 j).natDegree ≤ n*j+1:=fun j=>by
        dsimp only [h1];split_ifs with hj <;> [exact (h0 j hj).1;exact (natDegree_smul_le _ _).trans (natDegree_X_pow_le _)]
      have h3:∀ j,(h1 j).coeff (n*j+1)=L_φ j:=fun j=>by
        dsimp only [h1];split_ifs with hj <;> [exact (h0 j hj).2;simp [coeff_smul,coeff_X_pow]]
      have h4:∀ m r,r ≤ k → D170 m φ_p r=D170 m h1 r:=fun m r hr =>
        D184 fun j hj=>by simp [h1,hj.trans hr]
      have h5:=D177 h1 L_φ h2 h3;have h6:(C (n : ℂ)⁻¹*D170 (n+1) φ_p k).natDegree ≤ n*(k+1)+1:=(by rw [h4 (n+1) k le_rfl];exact (natDegree_C_mul_le _ _).trans ((h5 (n+1) k).1.trans (le_of_eq (by ring))))
      have hsum_tail_deg:(∑ d ∈ Finset.range n,∑ i ∈ Finset.range (k+1),C (c_q d i)*D170 d φ_p (k - i)).natDegree < n*(k+1)+1:=by
        refine (natDegree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (Nat.succ_pos _)).mpr fun d hd=>?_);refine (natDegree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (Nat.succ_pos _)).mpr fun i hi=>?_);rw [Finset.mem_range] at hd hi;rw [Function.comp_apply,h4 d (k - i) (by omega)];refine (natDegree_C_mul_le _ _).trans_lt ((h5 d (k - i)).1.trans_lt ?_)
        have:=Nat.mul_le_mul_left n (show k - i ≤ k by omega);rw [Nat.mul_succ];omega
      rw [show D182 n c_q (k+1)=D180 n c_q φ_p k from D186 n c_q k];dsimp only [D180];refine ⟨(natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le h6 hsum_tail_deg.le)),?_⟩;rw [coeff_C_mul,coeff_add,coeff_eq_zero_of_natDegree_lt hsum_tail_deg,add_zero,coeff_C_mul,h4 (n+1) k le_rfl,show n*(k+1)+1=n*k+(n+1) by ring,(h5 (n+1) k).2,D178];have h7:(n : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega);have h8:(k.factorial : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k);rw [show ((n+1 : ℕ) : ℂ)*(1 / (n : ℂ))=1+1 / (n : ℂ) by push_cast;field_simp [h7],← D173 n k (by omega)];rw [pochC,Nat.factorial_succ,Nat.cast_mul];push_cast;field_simp [h7,h8];ring
private lemma D193a (p : ℕ → ℂ[X]) (m : ℕ):D170 1 p m=p m:=by
  simp only [D170]
  rw [Finset.sum_eq_single m (fun j hj hjm=>by
    rw [Finset.mem_range] at hj
    simp [show m - j ≠ 0 by omega])
    (fun h=>absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h)];simp
private lemma D194 (φ_p : ℕ → ℂ[X]) (hφ0 : φ_p 0=X):∀ k : ℕ,D170 2 (D188 φ_p) k=(φ_p k).derivative:=by
  let A_p:=D188 φ_p;intro k;cases k with
  | zero=>simp [D170,A_p,D190,hφ0]
  | succ k =>
    change ∑ i ∈ Finset.range (k+2),A_p i*D170 1 A_p (k+1 - i)=(φ_p (k+1)).derivative
    simp_rw [D193a];rw [Finset.sum_range_succ,Finset.sum_range_succ'];simp only [Nat.sub_zero,Nat.sub_self,show A_p 0=1 from D190 φ_p,one_mul,mul_one]
    have h1:∑ i ∈ Finset.range k,A_p (i+1)*A_p (k+1 - (i+1))=∑ i ∈ Finset.Ioo 0 (k+1),A_p i*A_p (k+1 - i):=by
      symm;refine Finset.sum_bij (fun i _=>i - 1) ?_ ?_ ?_ ?_
      · intro i hi;rw [Finset.mem_Ioo] at hi;rw [Finset.mem_range];omega
      · intro i hi j hj hij;rw [Finset.mem_Ioo] at hi hj;omega
      · intro j hj;rw [Finset.mem_range] at hj;exact ⟨j+1,Finset.mem_Ioo.mpr ⟨by omega,by omega⟩,by simp⟩
      · intro i hi;rw [Finset.mem_Ioo] at hi;rw [show i - 1+1=i by omega]
    rw [h1,show A_p (k+1)=C (1 / 2 : ℂ)*((φ_p (k+1)).derivative - ∑ i ∈ Finset.Ioo 0 (k+1),A_p i*A_p (k+1 - i)) from D191 φ_p k]
    have h2:C (1 / 2 : ℂ)+C (1 / 2 : ℂ)=1:=by rw [← C_add];norm_num
    calc _ = (C (1 / 2 : ℂ)+C (1 / 2 : ℂ))*((φ_p (k+1)).derivative -
              ∑ i ∈ Finset.Ioo 0 (k+1),A_p i*A_p (k+1 - i)) +
            ∑ i ∈ Finset.Ioo 0 (k+1),A_p i*A_p (k+1 - i):=by ring
      _ = (φ_p (k+1)).derivative:=by rw [h2,one_mul];ring
private lemma D195 {n : ℕ} (hn:2 ≤ n) (φ_p : ℕ → ℂ[X]) (hφ_deg:∀ k : ℕ,(φ_p k).natDegree ≤ n*k+1 ∧ (φ_p k).coeff (n*k+1)=pochC (1 / (n : ℂ)) k / (k.factorial : ℂ)):∀ k : ℕ,(D188 φ_p k).natDegree ≤ n*k ∧ (D188 φ_p k).coeff (n*k)=pochC ((1+1 / (n : ℂ)) / 2) k / (k.factorial : ℂ):=by
  let A_p:=D188 φ_p;let a_c : ℂ:=(1+1 / (n : ℂ)) / 2;let L_A : ℕ → ℂ:=fun k=>pochC a_c k / (k.factorial : ℂ);intro k;induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero=>simp [A_p,D190,L_A,pochC]
    | succ k =>
      have h0:∀ j ≤ k,(A_p j).natDegree ≤ n*j ∧ (A_p j).coeff (n*j)=L_A j:=fun j hj=>ih j (Nat.lt_succ_of_le hj);have h1:((φ_p (k+1)).derivative).natDegree ≤ n*(k+1):=(natDegree_derivative_le (φ_p (k+1))).trans (by have:=(hφ_deg (k+1)).1;omega)
      have h2:(∑ i ∈ Finset.Ioo 0 (k+1),A_p i*A_p (k+1 - i)).natDegree ≤ n*(k+1):=by
        refine (natDegree_sum_le _ _).trans (Finset.sup_le fun i hi=>natDegree_mul_le.trans ?_);rw [Finset.mem_Ioo] at hi;have d1:=(h0 i (by omega)).1;have d2:=(h0 (k+1 - i) (by omega)).1
        have h3:n*i+n*(k+1 - i)=n*(k+1):=by rw [← mul_add,Nat.add_sub_of_le (by omega)]
        omega
      have h4:A_p (k+1)=C (1 / 2 : ℂ)*((φ_p (k+1)).derivative - ∑ i ∈ Finset.Ioo 0 (k+1),A_p i*A_p (k+1 - i)):=D191 φ_p k;refine ⟨by change (A_p (k+1)).natDegree ≤ n*(k+1);rw [h4];exact (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le h1 h2)),?_⟩;change (A_p (k+1)).coeff (n*(k+1))=_;rw [h4,coeff_C_mul,coeff_sub,coeff_derivative,(hφ_deg (k+1)).2,finsetSum_coeff]
      have h5:∑ i ∈ Finset.Ioo 0 (k+1),(A_p i*A_p (k+1 - i)).coeff (n*(k+1))=∑ i ∈ Finset.Ioo 0 (k+1),L_A i*L_A (k+1 - i):=Finset.sum_congr rfl fun i hi=>by
        rw [Finset.mem_Ioo] at hi
        have h3:n*i+n*(k+1 - i)=n*(k+1):=by rw [← mul_add,Nat.add_sub_of_le (by omega)]
        rw [← h3,D175 (h0 i (by omega)).1 (h0 (k+1 - i) (by omega)).1,(h0 i (by omega)).2,(h0 (k+1 - i) (by omega)).2]
      have h6:=D174 a_c a_c (k+1);rw [show a_c+a_c=2*a_c by ring,Finset.sum_range_succ,Finset.sum_range_succ'] at h6
      have h7:∑ i ∈ Finset.range k,(pochC a_c (i+1) / ((i+1).factorial : ℂ))*(pochC a_c (k+1 - (i+1)) / ((k+1 - (i+1)).factorial : ℂ))=∑ i ∈ Finset.Ioo 0 (k+1),L_A i*L_A (k+1 - i):=by
        symm;refine Finset.sum_bij (fun i _=>i - 1) ?_ ?_ ?_ ?_
        · intro i hi;rw [Finset.mem_Ioo] at hi;rw [Finset.mem_range];omega
        · intro i hi j hj hij;rw [Finset.mem_Ioo] at hi hj;omega
        · intro j hj;rw [Finset.mem_range] at hj;exact ⟨j+1,Finset.mem_Ioo.mpr ⟨by omega,by omega⟩,by simp⟩
        · intro i hi;rw [Finset.mem_Ioo] at hi;rw [show i - 1+1=i by omega]
      have h8:pochC (2*a_c) (k+1) / ((k+1).factorial : ℂ)=2*L_A (k+1)+∑ i ∈ Finset.Ioo 0 (k+1),L_A i*L_A (k+1 - i):=(by rw [← h6,← h7];dsimp only [L_A];simp only [Nat.sub_zero,Nat.sub_self,Nat.factorial_zero,Nat.cast_one,div_one,pochC,one_mul,mul_one];ring);have h9:(pochC (1 / (n : ℂ)) (k+1) / ((k+1).factorial : ℂ))*(((n*(k+1) : ℕ) : ℂ)+1)=pochC (2*a_c) (k+1) / ((k+1).factorial : ℂ):=(by dsimp only [a_c];rw [show 2*((1+1 / (n : ℂ)) / 2)=1+1 / (n : ℂ) by ring,← D173 n (k+1) (by omega)];push_cast;ring);rw [h5,h9,h8];ring
private lemma D196 {R₀ : ℝ} (hR₀_pos:0 < R₀)
    {g : ℂ → ℂ} {φ_p A_p : ℕ → ℂ[X]} (z : ℂ)
    (hg_diff:DifferentiableOn ℂ g (ball 0 R₀)) (hg_ne:∀ β ∈ ball (0 : ℂ) R₀,g β ≠ 0) (hg0:g 0=1)
    (hA_pow2:∀ k,D170 2 A_p k=(φ_p k).derivative) (hA0:A_p 0=1)
    (hderiv_hasSum:∀ β ∈ ball (0 : ℂ) R₀,HasSum (fun k=>(φ_p k).derivative.eval z*β^k) (g β))
    {r : ℝ} (hr_pos:0 < r) (hr_lt:r < R₀) :
    HasSum (fun k : ℕ=>‖(A_p k).eval z‖^2*(r^2)^k) ((2*π)⁻¹*∫ t in (0 : ℝ)..(2*π),‖g ((r : ℂ)*cexp ((t : ℂ)*Complex.I))‖):=by
  obtain ⟨S,_,h17,h18,h19⟩:=D192 hR₀_pos hg_diff hg_ne hg0;let h0 : ℕ → ℂ:=fun k=>(k.factorial : ℂ)⁻¹*iteratedDeriv k S 0
  have h2:∀ k : ℕ,h0 k=(A_p k).eval z:=by
    intro k;induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero=>simp [h0,h18,hA0]
      | succ k =>
        have h3:=D168 (f:=fun β=>S β^2) hR₀_pos
          (fun β hβ=>by rw [h19 β];exact hderiv_hasSum β hβ) (k+1)
        have h4:=D169 hR₀_pos h17 h17 (k+1);have h5:(((k+1).factorial : ℕ) : ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _);have h6:((((k+1).factorial : ℕ) : ℂ)⁻¹)*iteratedDeriv (k+1) (fun w=>S w*S w) 0=(D170 2 A_p (k+1)).eval z:=(by simp_rw [← sq];rw [h3,← mul_assoc,inv_mul_cancel₀ h5,one_mul,hA_pow2 (k+1)])
        rw [h6,show (D170 2 A_p (k+1)).eval z=∑ i ∈ Finset.range (k+1+1),(A_p i).eval z*(A_p (k+1 - i)).eval z by rw [D170,eval_finsetSum];simp_rw [D193a,eval_mul]] at h4;change _=∑ i ∈ Finset.range (k+1+1),h0 i*h0 (k+1 - i) at h4;rw [Finset.sum_range_succ,Finset.sum_range_succ',Finset.sum_range_succ,Finset.sum_range_succ'] at h4
        have h7:h0 0=1:=by simp [h0,h18]
        have h8:(A_p 0).eval z=1:=by simp [hA0]
        simp only [Nat.sub_zero,Nat.sub_self,h7,h8,one_mul,mul_one] at h4
        have h9:∑ i ∈ Finset.range k,h0 (i+1)*h0 (k+1 - (i+1))=∑ i ∈ Finset.range k,(A_p (i+1)).eval z*(A_p (k+1 - (i+1))).eval z:=Finset.sum_congr rfl fun i hi=>by rw [Finset.mem_range] at hi;rw [ih (i+1) (by omega),ih (k+1 - (i+1)) (by omega)]
        rw [h9] at h4;linear_combination -h4 / 2
  have h10:∀ u : ℂ,‖u‖=1 → HasSum (fun k : ℕ=>((A_p k).eval z*(r : ℂ)^k)*u^k) (S ((r : ℂ)*u)):=fun u hu=>by
    have h11:(r : ℂ)*u ∈ ball (0 : ℂ) R₀:=(by rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr_pos.le,hu,mul_one];exact hr_lt);refine (Complex.hasSum_taylorSeries_on_ball h17 h11).congr_fun fun k=>?_;rw [sub_zero,smul_eq_mul,smul_eq_mul,mul_pow,← h2 k];dsimp only [h0];ring
  have h12:Summable (fun k : ℕ=>‖(A_p k).eval z*(r : ℂ)^k‖):=by
    let r' : ℝ:=(r+R₀) / 2
    have hr'_pos:0 < r':=by dsimp [r'];linarith
    have h13:(r' : ℂ) ∈ ball (0 : ℂ) R₀:=(by rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_of_nonneg hr'_pos.le];dsimp [r'];linarith)
    obtain ⟨M,hM⟩:=(Complex.hasSum_taylorSeries_on_ball h17 h13).summable.norm.tendsto_atTop_zero.bddAbove_range;refine ((summable_geometric_of_lt_one (div_nonneg hr_pos.le hr'_pos.le) ((div_lt_one hr'_pos).mpr (by dsimp [r'];linarith))).mul_left (max M 1)).of_norm_bounded fun k=>?_;rw [norm_norm]
    have h14:‖(A_p k).eval z‖*r'^k ≤ max M 1:=by
      have h1:=hM (Set.mem_range_self k);have h15:‖(k.factorial : ℂ)⁻¹ • ((r' : ℂ) - 0)^k • iteratedDeriv k S 0‖=‖(A_p k).eval z‖*r'^k:=(by rw [sub_zero,smul_eq_mul,smul_eq_mul,← h2 k];dsimp only [h0];rw [show (k.factorial : ℂ)⁻¹*((r' : ℂ)^k*iteratedDeriv k S 0)=((k.factorial : ℂ)⁻¹*iteratedDeriv k S 0)*(r' : ℂ)^k by ring,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr'_pos.le])
      exact (h15 ▸ h1).trans (le_max_left _ _)
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr_pos.le]
    calc ‖(A_p k).eval z‖*r^k=(‖(A_p k).eval z‖*r'^k)*(r / r')^k:=by rw [mul_assoc,← mul_pow,mul_div_cancel₀ _ hr'_pos.ne']
      _ ≤ max M 1*(r / r')^k:=mul_le_mul_of_nonneg_right h14 (by positivity)
  have henergy:=D14 h12 h10
  have h16:Real.circleAverage (fun u=>‖S ((r : ℂ)*u)‖^2) 0 1=(2*π)⁻¹*∫ t in (0 : ℝ)..(2*π),‖g ((r : ℂ)*cexp ((t : ℂ)*Complex.I))‖:=by
    rw [Real.circleAverage,smul_eq_mul];congr 1
    exact intervalIntegral.integral_congr fun t _=>by rw [circleMap_zero,Complex.ofReal_one,one_mul,← norm_pow,h19]
  rw [h16] at henergy
  exact henergy.congr_fun fun k=>by
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr_pos.le,mul_pow,← pow_mul,← pow_mul,mul_comm k 2]
set_option maxHeartbeats 3200000 in
private lemma D197 {n : ℕ} (hn:3 ≤ n) {R₀ R_coeff R_w : ℝ} (hR₀_pos:0 < R₀) (hRw_pos:0 ≤ R_w) (a : ℂ → Fin (n - 1) → ℂ) (ha_bd:∀ β ∈ closedBall (0 : ℂ) R₀,‖a β‖ ≤ R_coeff) (ha_deriv_cb:∀ β ∈ closedBall (0 : ℂ) R₀,∀ k:Fin (n - 1),HasDerivAt (fun w=>a w k) (remCoeffs (a β) k) β) (w_flow : ℂ → ℂ → ℝ → ℂ) (hw_prop:∀ {β : ℂ},β ∈ closedBall (0 : ℂ) R₀ → ∀ z : ℂ,w_flow β z 0=z ∧ ∀ t ∈ Icc (0 : ℝ) 1,HasDerivWithinAt (w_flow β z)
        (β*(quotPoly n (polyOf (a ((t : ℂ)*β)))).eval (D155 (R_w+1) (w_flow β z t))) (Icc 0 1) t) :
    ∃ (C_z C_β : ℝ),0 ≤ C_z ∧ 0 ≤ C_β ∧ (∀ β ∈ closedBall (0 : ℂ) R₀,∀ z₁ z₂ : ℂ,‖w_flow β z₁ 1 - w_flow β z₂ 1‖ ≤ C_z*‖z₁ - z₂‖) ∧ (∀ β₁ ∈ closedBall (0 : ℂ) R₀,∀ β₂ ∈ closedBall (0 : ℂ) R₀,∀ z : ℂ,‖w_flow β₁ z 1 - w_flow β₂ z 1‖ ≤ C_β*‖β₁ - β₂‖):=by
  let R_q : ℝ:=R_w+1;have hRq_pos:0 < R_q:=by positivity
  let h0:Set ((Fin (n - 1) → ℂ) × ℂ):=closedBall 0 R_coeff ×ˢ closedBall 0 R_q;let h2:((Fin (n - 1) → ℂ) × ℂ) → ℂ:=fun p=>(quotPoly n (polyOf p.1)).eval p.2;have hf_cd:ContDiff ℂ 2 h2:=D154 (by omega);have hK_cpt:IsCompact h0:=(isCompact_closedBall _ _).prod (isCompact_closedBall _ _);obtain ⟨K_q,h21⟩:=hK_cpt.exists_bound_of_continuousOn (hf_cd.continuous_fderiv (by simp)).continuousOn;obtain ⟨M_q,h22⟩:=hK_cpt.exists_bound_of_continuousOn hf_cd.continuous.continuousOn
  let h3 : ℝ≥0:=⟨2*R₀*max K_q 0+1,by positivity⟩
  have hL_vf_pos:0 < (h3 : ℝ):=by change 0 < 2*R₀*max K_q 0+1;positivity
  have h4:∀ {t : ℝ},t ∈ Ico (0 : ℝ) 1 → ∀ {β : ℂ},‖β‖ ≤ R₀ → (t : ℂ)*β ∈ closedBall 0 R₀:=fun {_} ht {_} hβ=>by
    rw [mem_closedBall_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1];exact (mul_le_of_le_one_left (norm_nonneg _) ht.2.le).trans hβ
  have h5:∀ {β : ℂ},β ∈ closedBall (0 : ℂ) R₀ → ∀ t ∈ Ico (0 : ℝ) 1,LipschitzOnWith h3 (fun w=>β*h2 (a ((t : ℂ)*β),D155 R_q w)) univ:=fun {β} hβ t ht =>
    D160 (by omega) R₀ R_coeff R_q K_q hR₀_pos.le hRq_pos.le h21 (mem_closedBall_zero_iff.mp hβ) (mem_closedBall_zero_iff.mpr (ha_bd _ (h4 ht (mem_closedBall_zero_iff.mp hβ))))
  have h6:∀ {t : ℝ},t ∈ Ico (0 : ℝ) 1 → Icc (0 : ℝ) 1 ∈ 𝓝[Ici t] t:=fun ht =>
    mem_nhdsWithin.mpr ⟨Iio 1,isOpen_Iio,ht.2,fun u hu=>⟨le_trans ht.1 hu.2,le_of_lt hu.1⟩⟩
  have h7:∀ β ∈ closedBall (0 : ℂ) R₀,∀ z₁ z₂ : ℂ,‖w_flow β z₁ 1 - w_flow β z₂ 1‖ ≤ Real.exp (h3 : ℝ)*‖z₁ - z₂‖:=fun β hβ z₁ z₂=>by
    have hp1:=hw_prop hβ z₁;have hp2:=hw_prop hβ z₂
    have h8:=dist_le_of_trajectories_ODE_of_mem (h5 hβ) (fun t ht=>(hp1.2 t ht).continuousWithinAt) (fun t ht=>(hp1.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (h6 ht)) (fun _ _=>trivial) (fun t ht=>(hp2.2 t ht).continuousWithinAt) (fun t ht=>(hp2.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (h6 ht)) (fun _ _=>trivial) (by rw [hp1.1,hp2.1,dist_eq_norm])
    have h1:=h8 1 (right_mem_Icc.mpr zero_le_one);rwa [sub_zero,mul_one,dist_eq_norm,mul_comm] at h1
  obtain ⟨L_rem,h23⟩:=(isCompact_closedBall (0:Fin (n - 1) → ℂ) R_coeff).exists_bound_of_continuousOn
    ((D96 (by omega)).continuous.continuousOn)
  have h9:∀ β₁ ∈ closedBall (0 : ℂ) R₀,∀ β₂ ∈ closedBall (0 : ℂ) R₀,‖a β₁ - a β₂‖ ≤ max L_rem 0*‖β₁ - β₂‖:=fun β₁ _ β₂ _=>by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (le_max_right _ _) (norm_nonneg _))];intro k;have h10:∀ w ∈ closedBall (0 : ℂ) R₀,HasFDerivWithinAt (fun u=>a u k) (((remCoeffs (a w) k) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) (closedBall 0 R₀) w:=fun w hw=>(((ha_deriv_cb w hw k).hasFDerivAt.congr_fderiv (by ext z;simp [smul_eq_mul])).restrictScalars ℝ).hasFDerivWithinAt
    have h11:∀ w ∈ closedBall (0 : ℂ) R₀,‖(((remCoeffs (a w) k) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)‖ ≤ max L_rem 0:=fun w hw=>by
      change ‖(remCoeffs (a w) k) • ContinuousLinearMap.id ℂ ℂ‖ ≤ _;rw [norm_smul,ContinuousLinearMap.norm_id,mul_one];exact ((norm_le_pi_norm (remCoeffs (a w)) k).trans (h23 (a w) (mem_closedBall_zero_iff.mpr (ha_bd w hw)))).trans (le_max_left _ _)
    simpa [sub_eq_add_neg] using (convex_closedBall (0 : ℂ) R₀).norm_image_sub_le_of_norm_hasFDerivWithin_le h10 h11 ‹_› ‹_›
  let C_Φβ : ℝ:=(max M_q 0+R₀*max K_q 0*max L_rem 0) / (h3 : ℝ)*(Real.exp (h3 : ℝ) - 1)
  have hC_Φβ_nn:0 ≤ C_Φβ:=by have:0 ≤ Real.exp (h3 : ℝ) - 1:=sub_nonneg.mpr (Real.one_le_exp hL_vf_pos.le);positivity
  refine ⟨Real.exp (h3 : ℝ),C_Φβ,(Real.exp_pos _).le,hC_Φβ_nn,h7,fun β₁ hβ₁ β₂ hβ₂ z=>?_⟩;have h12:=mem_closedBall_zero_iff.mp hβ₁;have h13:=mem_closedBall_zero_iff.mp hβ₂;have hp1:=hw_prop hβ₁ z;have hp2:=hw_prop hβ₂ z;let eps : ℝ:=(max M_q 0+R₀*max K_q 0*max L_rem 0)*‖β₁ - β₂‖
  have h14:∀ t ∈ Ico (0 : ℝ) 1,dist (β₂*h2 (a ((t : ℂ)*β₂),D155 R_q (w_flow β₂ z t))) (β₁*h2 (a ((t : ℂ)*β₁),D155 R_q (w_flow β₂ z t))) ≤ eps:=fun t ht=>by
    let wc:=D155 R_q (w_flow β₂ z t);have h15:wc ∈ closedBall (0 : ℂ) R_q:=mem_closedBall_zero_iff.mpr (D156 hRq_pos.le _);have h16:a ((t : ℂ)*β₁) ∈ closedBall (0:Fin (n - 1) → ℂ) R_coeff:=mem_closedBall_zero_iff.mpr (ha_bd _ (h4 ht h12));have h17:a ((t : ℂ)*β₂) ∈ closedBall (0:Fin (n - 1) → ℂ) R_coeff:=mem_closedBall_zero_iff.mpr (ha_bd _ (h4 ht h13));have h18:‖h2 (a ((t : ℂ)*β₂),wc)‖ ≤ max M_q 0:=(h22 _ ⟨h17,h15⟩).trans (le_max_left _ _)
    have hf_diff_a:‖h2 (a ((t : ℂ)*β₂),wc) - h2 (a ((t : ℂ)*β₁),wc)‖ ≤ max K_q 0*‖a ((t : ℂ)*β₂) - a ((t : ℂ)*β₁)‖:=by
      have hd:∀ x ∈ closedBall (0:Fin (n - 1) → ℂ) R_coeff,HasFDerivWithinAt (fun a₀=>h2 (a₀,wc)) (((fderiv ℂ h2 (x,wc)).comp (ContinuousLinearMap.inl ℂ (Fin (n - 1) → ℂ) ℂ)).restrictScalars ℝ) (closedBall 0 R_coeff) x:=fun x _ =>
        (((hf_cd.differentiable (by simp)) _).hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const _ x)) |>.restrictScalars ℝ).hasFDerivWithinAt
      have hbd:∀ x ∈ closedBall (0:Fin (n - 1) → ℂ) R_coeff,‖((fderiv ℂ h2 (x,wc)).comp (ContinuousLinearMap.inl ℂ (Fin (n - 1) → ℂ) ℂ)).restrictScalars ℝ‖ ≤ max K_q 0:=fun x hx=>by
        change ‖(fderiv ℂ h2 (x,wc)).comp (ContinuousLinearMap.inl ℂ (Fin (n - 1) → ℂ) ℂ)‖ ≤ _
        calc ‖(fderiv ℂ h2 (x,wc)).comp (ContinuousLinearMap.inl ℂ (Fin (n - 1) → ℂ) ℂ)‖
            ≤ ‖fderiv ℂ h2 (x,wc)‖*‖ContinuousLinearMap.inl ℂ (Fin (n - 1) → ℂ) ℂ‖:=ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖fderiv ℂ h2 (x,wc)‖*1:=by
              gcongr
              exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u=>by
                simpa [Prod.norm_def] using le_max_left ‖u‖ (0 : ℝ)
          _ ≤ max K_q 0:=by rw [mul_one];exact (h21 _ ⟨hx,h15⟩).trans (le_max_left _ _)
      exact (convex_closedBall (0:Fin (n - 1) → ℂ) R_coeff).norm_image_sub_le_of_norm_hasFDerivWithin_le hd hbd h16 h17
    have h20:‖a ((t : ℂ)*β₂) - a ((t : ℂ)*β₁)‖ ≤ max L_rem 0*‖β₁ - β₂‖:=by
      calc ‖a ((t : ℂ)*β₂) - a ((t : ℂ)*β₁)‖
          ≤ max L_rem 0*‖(t : ℂ)*β₂ - (t : ℂ)*β₁‖:=h9 _ (h4 ht h13) _ (h4 ht h12)
        _ = max L_rem 0*(t*‖β₂ - β₁‖):=by rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1]
        _ ≤ max L_rem 0*(1*‖β₁ - β₂‖):=by rw [norm_sub_rev];gcongr;exact ht.2.le
        _ = max L_rem 0*‖β₁ - β₂‖:=by ring
    rw [dist_eq_norm]
    calc ‖β₂*h2 (a ((t : ℂ)*β₂),wc) - β₁*h2 (a ((t : ℂ)*β₁),wc)‖
        = ‖(β₂ - β₁)*h2 (a ((t : ℂ)*β₂),wc)+β₁*(h2 (a ((t : ℂ)*β₂),wc) - h2 (a ((t : ℂ)*β₁),wc))‖:=by ring_nf
      _ ≤ ‖β₂ - β₁‖*‖h2 (a ((t : ℂ)*β₂),wc)‖+‖β₁‖*‖h2 (a ((t : ℂ)*β₂),wc) - h2 (a ((t : ℂ)*β₁),wc)‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul,norm_mul])
      _ ≤ ‖β₁ - β₂‖*max M_q 0+R₀*(max K_q 0*(max L_rem 0*‖β₁ - β₂‖)):=by
          rw [norm_sub_rev β₂ β₁];exact add_le_add (mul_le_mul_of_nonneg_left h18 (norm_nonneg _)) (mul_le_mul h12 (hf_diff_a.trans (mul_le_mul_of_nonneg_left h20 (le_max_right _ _))) (norm_nonneg _) hR₀_pos.le)
      _ = eps:=by dsimp [eps];ring
  have h1:=(dist_le_of_approx_trajectories_ODE_of_mem (h5 hβ₁) (fun t ht=>(hp1.2 t ht).continuousWithinAt) (fun t ht=>(hp1.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (h6 ht)) (fun _ _=>(dist_self _).le) (fun _ _=>trivial) (fun t ht=>(hp2.2 t ht).continuousWithinAt) (fun t ht=>(hp2.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (h6 ht))
    h14 (fun _ _=>trivial) (by rw [hp1.1,hp2.1,dist_self])) 1 (right_mem_Icc.mpr zero_le_one)
  simp only [gronwallBound_of_K_ne_0 hL_vf_pos.ne',sub_zero,mul_one,dist_eq_norm] at h1;exact h1.trans_eq (by dsimp only [eps,C_Φβ];ring)
private lemma D198 {n : ℕ} (hn:3 ≤ n) (Q : ℂ[X]) (hQcv:∀ z : ℂ,Q.derivative.IsRoot z → ‖Q.eval z‖ ≤ 1)
    {R₀ s C_z C_β : ℝ} (hR₀_pos:0 < R₀) (hs_gt1:1 < s) (hRs:R₀*s < 1) (hCz_nn:0 ≤ C_z) (hCβ_nn:0 ≤ C_β)
    (a : ℂ → Fin (n - 1) → ℂ) (ha_diff:DifferentiableOn ℂ a (ball 0 R₀)) (ha_cont:ContinuousOn a (closedBall 0 R₀))
    (ha_deriv_cb:∀ β ∈ closedBall (0 : ℂ) R₀,∀ k:Fin (n - 1),HasDerivAt (fun w=>a w k) (remCoeffs (a β) k) β)
    (hcrit_w:∀ β ∈ closedBall (0 : ℂ) R₀,∀ y : ℂ,(polyOf (a β)).derivative.IsRoot y → ∃ z : ℂ,Q.derivative.IsRoot z ∧ (polyOf (a β)).eval y=Q.eval z / (1 - β*Q.eval z))
    (Φ : ℂ → ℂ → ℂ)
    (hΦ_eval:∀ β ∈ closedBall (0 : ℂ) R₀,∀ z : ℂ,‖Q.eval z‖ < s → (polyOf (a β)).eval (Φ β z)=Q.eval z / (1 - β*Q.eval z))
    (hΦ_zero:∀ z : ℂ,‖Q.eval z‖ < s → Φ 0 z=z)
    (hPhi_lip_z:∀ β ∈ closedBall (0 : ℂ) R₀,∀ z₁ z₂ : ℂ,‖Φ β z₁ - Φ β z₂‖ ≤ C_z*‖z₁ - z₂‖)
    (hPhi_lip_beta:∀ β₁ ∈ closedBall (0 : ℂ) R₀,∀ β₂ ∈ closedBall (0 : ℂ) R₀,∀ z : ℂ,‖Φ β₁ z - Φ β₂ z‖ ≤ C_β*‖β₁ - β₂‖) :
    let U_ext:Set ℂ:={z : ℂ | 1 < ‖Q.eval z‖ ∧ ‖Q.eval z‖ < s}
    (∀ β ∈ ball (0 : ℂ) R₀,∀ z ∈ U_ext,DifferentiableAt ℂ (Φ β) z) ∧
    ContinuousOn (fun p : ℂ × ℂ=>deriv (Φ p.1) p.2) (ball (0 : ℂ) R₀ ×ˢ U_ext) ∧
    (∀ z ∈ U_ext,∀ β₀ ∈ ball (0 : ℂ) R₀,HasDerivAt (fun β=>Φ β z) ((quotPoly n (polyOf (a β₀))).eval (Φ β₀ z)) β₀) ∧
    (∀ z ∈ U_ext,DifferentiableOn ℂ (fun β=>Φ β z) (ball 0 R₀)) ∧
    (∀ z ∈ U_ext,DifferentiableOn ℂ (fun β=>deriv (Φ β) z) (ball 0 R₀)) ∧
    (∀ z ∈ U_ext,∀ β ∈ ball (0 : ℂ) R₀,deriv (Φ β) z ≠ 0) ∧
    (∀ z ∈ U_ext,deriv (Φ 0) z=1):=by
  intro U_ext;have hU_open:IsOpen U_ext:=isOpen_Ioo.preimage Q.continuous.norm
  have h3:∀ β ∈ closedBall (0 : ℂ) R₀,∀ z ∈ U_ext,1 - β*Q.eval z ≠ 0:=fun β hβ z hz h0=>by
    have h1:(1 : ℂ)=β*Q.eval z:=sub_eq_zero.mp h0
    have h4:‖β*Q.eval z‖ < R₀*s:=by
      rw [norm_mul];by_cases h5:‖β‖=0
      · rw [h5,zero_mul];exact mul_pos hR₀_pos (by linarith)
      · exact (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hβ) (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_left hz.2 hR₀_pos)
    rw [← h1,norm_one] at h4;linarith
  have h6:∀ β ∈ closedBall (0 : ℂ) R₀,∀ z ∈ U_ext,(polyOf (a β)).derivative.eval (Φ β z) ≠ 0:=fun β hβ z hz hd0=>by
    obtain ⟨c,h29,h30⟩:=hcrit_w β hβ (Φ β z) hd0;rw [hΦ_eval β hβ z hz.2] at h30
    have h7:1 - β*Q.eval c ≠ 0:=fun h0=>by
      have h1:(1 : ℂ)=β*Q.eval c:=sub_eq_zero.mp h0;have h4:‖β*Q.eval c‖ ≤ R₀:=(by rw [norm_mul];exact (mul_le_mul (mem_closedBall_zero_iff.mp hβ) (hQcv c h29) (norm_nonneg _) hR₀_pos.le).trans_eq (mul_one _))
      rw [← h1,norm_one] at h4;linarith [mul_lt_mul_of_pos_left hs_gt1 hR₀_pos]
    have h8:=(div_eq_div_iff (h3 β hβ z hz) h7).mp h30
    have h9:Q.eval z=Q.eval c:=by linear_combination h8
    linarith [hz.1,h9 ▸ hQcv c h29]
  have h10:∀ z ∈ U_ext,Q.derivative.eval z ≠ 0:=fun z hz hd0=>by linarith [hQcv z hd0,hz.1]
  have h11:∀ β ∈ closedBall (0 : ℂ) R₀,∀ z ∈ U_ext,HasDerivAt (Φ β) (Q.derivative.eval z / ((1 - β*Q.eval z)^2*(polyOf (a β)).derivative.eval (Φ β z))) z:=by
    intro β hβ z₀ hz₀;obtain ⟨δ,hδ_pos,hδ_sub⟩:=Metric.isOpen_iff.mp hU_open z₀ hz₀;let D_z : ℂ:=-(Q.derivative.eval z₀ / (1 - β*Q.eval z₀)^2);let D_w : ℂ:=(polyOf (a β)).derivative.eval (Φ β z₀);have h12:1 - β*Q.eval z₀ ≠ 0:=h3 β hβ z₀ hz₀
    have h13:HasFDerivAt (fun p : ℂ × ℂ=>(polyOf (a β)).eval p.2 - Q.eval p.1 / (1 - β*Q.eval p.1)) (D_z • ContinuousLinearMap.fst ℂ ℂ ℂ+D_w • ContinuousLinearMap.snd ℂ ℂ ℂ) (z₀,Φ β z₀):=by
      have h1:HasFDerivAt (fun p : ℂ × ℂ=>(polyOf (a β)).eval p.2) (D_w • ContinuousLinearMap.snd ℂ ℂ ℂ) (z₀,Φ β z₀):=((polyOf (a β)).hasDerivAt (Φ β z₀)).comp_hasFDerivAt (f:=Prod.snd) (z₀,Φ β z₀) hasFDerivAt_snd;have hM_deriv:HasDerivAt (fun z=>Q.eval z / (1 - β*Q.eval z)) (Q.derivative.eval z₀ / (1 - β*Q.eval z₀)^2) z₀:=((Q.hasDerivAt z₀).div (((Q.hasDerivAt z₀).const_mul β).const_sub 1) h12).congr_deriv (by field_simp [h12];ring)
      have h2:HasFDerivAt (fun p : ℂ × ℂ=>Q.eval p.1 / (1 - β*Q.eval p.1)) ((-D_z) • ContinuousLinearMap.fst ℂ ℂ ℂ) (z₀,Φ β z₀):=(hM_deriv.comp_hasFDerivAt (f:=Prod.fst) (z₀,Φ β z₀) hasFDerivAt_fst).congr_fderiv (by simp [D_z]);exact (h1.sub h2).congr_fderiv (by ext ⟨dz,dw⟩ <;> simp [D_z,smul_eq_mul])
    exact (D161 (H:=fun z w=>(polyOf (a β)).eval w - Q.eval z / (1 - β*Q.eval z)) (h6 β hβ z₀ hz₀) h13 hδ_pos hCz_nn
      (fun z _=>hPhi_lip_z β hβ z z₀) (fun z hz=>by rw [hΦ_eval β hβ z (hδ_sub hz).2,sub_self])).congr_deriv (by dsimp only [D_z,D_w];rw [neg_neg,div_div])
  have h14:∀ z ∈ U_ext,∀ β₀ ∈ ball (0 : ℂ) R₀,HasDerivAt (fun β=>Φ β z) ((quotPoly n (polyOf (a β₀))).eval (Φ β₀ z)) β₀:=by
    intro z hz β₀ hβ₀;rw [mem_ball_zero_iff] at hβ₀;let δ : ℝ:=R₀ - ‖β₀‖;have hδ_pos:0 < δ:=sub_pos.mpr hβ₀
    have hδ_sub:ball β₀ δ ⊆ closedBall (0 : ℂ) R₀:=fun β hβ=>by
      rw [mem_ball,Complex.dist_eq] at hβ;rw [mem_closedBall_zero_iff]
      calc ‖β‖=‖(β - β₀)+β₀‖:=by ring_nf
        _ ≤ ‖β - β₀‖+‖β₀‖:=norm_add_le _ _
        _ ≤ R₀:=by linarith [hβ.le.trans_eq (rfl:δ=R₀ - ‖β₀‖)]
    have h15:β₀ ∈ closedBall (0 : ℂ) R₀:=mem_closedBall_zero_iff.mpr hβ₀.le;let w₀ : ℂ:=Φ β₀ z;let D_w : ℂ:=(polyOf (a β₀)).derivative.eval w₀;have h16:D_w ≠ 0:=h6 β₀ h15 z hz;have h12:1 - β₀*Q.eval z ≠ 0:=h3 β₀ h15 z hz;let h17 : ℂ:=∑ k:Fin (n - 1),remCoeffs (a β₀) k*w₀^(k : ℕ);let D_β : ℂ:=h17 - (Q.eval z / (1 - β₀*Q.eval z))^2
    have h13:HasFDerivAt (fun p : ℂ × ℂ=>(polyOf (a p.1)).eval p.2 - Q.eval z / (1 - p.1*Q.eval z)) (D_β • ContinuousLinearMap.fst ℂ ℂ ℂ+D_w • ContinuousLinearMap.snd ℂ ℂ ℂ) (β₀,w₀):=(by have hpoly_fd:=D165 (fun p : ℂ × ℂ=>a p.1) Prod.snd (β₀,w₀) (fun k=>(remCoeffs (a β₀) k) • ContinuousLinearMap.fst ℂ ℂ ℂ) (ContinuousLinearMap.snd ℂ ℂ ℂ) (fun k=>(ha_deriv_cb β₀ h15 k).comp_hasFDerivAt (f:=Prod.fst) (β₀,w₀) hasFDerivAt_fst) hasFDerivAt_snd;have hM_deriv:HasDerivAt (fun β=>Q.eval z / (1 - β*Q.eval z)) ((Q.eval z / (1 - β₀*Q.eval z))^2) β₀:=((hasDerivAt_const β₀ (Q.eval z)).div ((hasDerivAt_mul_const (Q.eval z)).const_sub 1) h12).congr_deriv (by rw [div_pow];ring);have h18:HasFDerivAt (fun p : ℂ × ℂ=>Q.eval z / (1 - p.1*Q.eval z)) (((Q.eval z / (1 - β₀*Q.eval z))^2) • ContinuousLinearMap.fst ℂ ℂ ℂ) (β₀,w₀):=hM_deriv.comp_hasFDerivAt (f:=Prod.fst) (β₀,w₀) hasFDerivAt_fst;exact (hpoly_fd.sub h18).congr_fderiv (by ext ⟨dβ,dw⟩ <;> simp [h17,D_β,D_w,smul_eq_mul,Finset.sum_mul] <;> ring))
    refine (D161 (H:=fun β w=>(polyOf (a β)).eval w - Q.eval z / (1 - β*Q.eval z)) (y:=fun β=>Φ β z) h16 h13 hδ_pos hCβ_nn
      (fun β hβ=>hPhi_lip_beta β (hδ_sub hβ) β₀ h15 z)
      (fun β hβ=>by rw [hΦ_eval β (hδ_sub hβ) z hz.2,sub_self])).congr_deriv ?_
    obtain ⟨_,h31,h32⟩:=D150 (by omega:2 ≤ n) (a β₀);have h19:=congrArg (fun p : ℂ[X]=>p.eval w₀) h31;simp only [eval_pow,eval_add,eval_mul] at h19
    have hDb : -D_β=D_w*(quotPoly n (polyOf (a β₀))).eval w₀:=(by dsimp only [D_β,D_w];rw [show h17=(polyOf (a β₀)^2 %ₘ monicDeriv n (polyOf (a β₀))).eval w₀ from (h32 w₀).symm,← hΦ_eval β₀ h15 z hz.2];dsimp only [w₀] at h19 ⊢;linear_combination h19);rw [hDb,mul_div_cancel_left₀ _ h16]
  have hPhi_joint_cont:ContinuousOn (fun p : ℂ × ℂ=>Φ p.1 p.2) (closedBall (0 : ℂ) R₀ ×ˢ univ):=by
    rw [Metric.continuousOn_iff];intro ⟨β₀,z₀⟩ hmem ε hε
    let h21 : ℝ:=2*max C_z C_β+1;have hL_tot_pos:0 < h21:=by positivity
    refine ⟨ε / h21,div_pos hε hL_tot_pos,fun ⟨β,z⟩ hmem' hdist=>?_⟩;rw [Prod.dist_eq,max_lt_iff] at hdist;simp only [Complex.dist_eq] at hdist ⊢
    calc ‖Φ β z - Φ β₀ z₀‖=‖(Φ β z - Φ β z₀)+(Φ β z₀ - Φ β₀ z₀)‖:=by ring_nf
      _ ≤ ‖Φ β z - Φ β z₀‖+‖Φ β z₀ - Φ β₀ z₀‖:=norm_add_le _ _
      _ ≤ C_z*‖z - z₀‖+C_β*‖β - β₀‖:=add_le_add (hPhi_lip_z β hmem'.1 z z₀) (hPhi_lip_beta β hmem'.1 β₀ hmem.1 z₀)
      _ ≤ max C_z C_β*(ε / h21)+max C_z C_β*(ε / h21) :=
          add_le_add (mul_le_mul (le_max_left _ _) hdist.2.le (norm_nonneg _) (by positivity)) (mul_le_mul (le_max_right _ _) hdist.1.le (norm_nonneg _) (by positivity))
      _ < h21*(ε / h21):=by rw [← add_mul];exact mul_lt_mul_of_pos_right (by dsimp only [h21];linarith) (div_pos hε hL_tot_pos)
      _ = ε:=mul_div_cancel₀ _ hL_tot_pos.ne'
  have h22:∀ β ∈ closedBall (0 : ℂ) R₀,∀ z ∈ U_ext,deriv (Φ β) z=Q.derivative.eval z / ((1 - β*Q.eval z)^2*(polyOf (a β)).derivative.eval (Φ β z)):=fun β hβ z hz=>(h11 β hβ z hz).deriv
  have h23:∀ β w : ℂ,(polyOf (a β)).derivative.eval w=∑ r ∈ Finset.range n,((r+1 : ℕ) : ℂ)*(polyOf (a β)).coeff (r+1)*w^r:=fun β w=>by
    have hd:=natDegree_derivative_le (polyOf (a β));rw [D63 (by omega:2 ≤ n) (a β)] at hd;rw [eval_eq_sum_range]
    exact (Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hrn=>by rw [Finset.mem_range] at hrn;rw [coeff_eq_zero_of_natDegree_lt (not_lt.mp hrn),zero_mul]).trans (Finset.sum_congr rfl fun r _=>by rw [coeff_derivative];push_cast;ring)
  have h24:∀ z ∈ U_ext,DifferentiableOn ℂ (fun β=>Φ β z) (ball 0 R₀):=fun z hz β hβ=>(h14 z hz β hβ).differentiableAt.differentiableWithinAt
  have h25:ContinuousOn (fun p : ℂ × ℂ=>(polyOf (a p.1)).derivative.eval (Φ p.1 p.2)) (ball (0 : ℂ) R₀ ×ˢ U_ext):=by
    rw [show (fun p : ℂ × ℂ=>(polyOf (a p.1)).derivative.eval (Φ p.1 p.2))=fun p=>∑ r ∈ Finset.range n,((r+1 : ℕ) : ℂ)*(polyOf (a p.1)).coeff (r+1)*(Φ p.1 p.2)^r from by ext ⟨β,z⟩;exact h23 β (Φ β z)]
    exact continuousOn_finset_sum _ fun r _=>(continuousOn_const.mul ((D92 (by omega:2 ≤ n) (r+1)).continuous.continuousOn.comp
      (ha_cont.comp continuous_fst.continuousOn fun p hp=>ball_subset_closedBall hp.1) (mapsTo_univ _ _))).mul
      ((hPhi_joint_cont.mono (Set.prod_mono ball_subset_closedBall (subset_univ _))).pow r)
  have h26:ContinuousOn (fun p : ℂ × ℂ=>deriv (Φ p.1) p.2) (ball (0 : ℂ) R₀ ×ˢ U_ext):=ContinuousOn.congr ((Q.derivative.continuous.continuousOn.comp continuous_snd.continuousOn (mapsTo_univ _ _)).div
      (((continuousOn_const.sub (continuous_fst.continuousOn.mul (Q.continuous.continuousOn.comp continuous_snd.continuousOn (mapsTo_univ _ _)))).pow 2).mul h25)
      fun ⟨β,z⟩ hp=>mul_ne_zero (pow_ne_zero 2 (h3 β (ball_subset_closedBall hp.1) z hp.2)) (h6 β (ball_subset_closedBall hp.1) z hp.2))
      fun ⟨β,z⟩ hp=>h22 β (ball_subset_closedBall hp.1) z hp.2
  have h27:∀ z ∈ U_ext,DifferentiableOn ℂ (fun β=>deriv (Φ β) z) (ball 0 R₀):=fun z hz=>by
    have h28:DifferentiableOn ℂ (fun β=>(polyOf (a β)).derivative.eval (Φ β z)) (ball 0 R₀):=(by rw [show (fun β=>(polyOf (a β)).derivative.eval (Φ β z))=fun β=>∑ r ∈ Finset.range n,((r+1 : ℕ) : ℂ)*(polyOf (a β)).coeff (r+1)*(Φ β z)^r from by ext β;exact h23 β (Φ β z)];exact DifferentiableOn.fun_sum fun r _=>(differentiableOn_const _ |>.mul (((D92 (by omega:2 ≤ n) (r+1)).differentiable (by simp)).comp_differentiableOn ha_diff)).mul ((h24 z hz).pow r))
    exact ((differentiableOn_const _).div (((differentiable_const _ |>.sub (differentiable_id.mul_const _)).pow 2).differentiableOn.mul h28)
      fun β hβ=>mul_ne_zero (pow_ne_zero 2 (h3 β (ball_subset_closedBall hβ) z hz)) (h6 β (ball_subset_closedBall hβ) z hz)).congr
      fun β hβ=>h22 β (ball_subset_closedBall hβ) z hz
  exact ⟨fun β hβ z hz=>(h11 β (ball_subset_closedBall hβ) z hz).differentiableAt,h26,h14,h24,h27,fun z hz β hβ=>by rw [h22 β (ball_subset_closedBall hβ) z hz];exact div_ne_zero (h10 z hz) (mul_ne_zero (pow_ne_zero 2 (h3 β (ball_subset_closedBall hβ) z hz)) (h6 β (ball_subset_closedBall hβ) z hz)),fun z hz=>by rw [Filter.EventuallyEq.deriv_eq (f:=id) (eventually_of_mem (hU_open.mem_nhds hz) fun w hw=>hΦ_zero w hw.2),deriv_id]⟩
private lemma D199 {n : ℕ} (hn:3 ≤ n) (Q : ℂ[X])
    {R₀ s R_w : ℝ} (hR₀_pos:0 < R₀)
    (a : ℂ → Fin (n - 1) → ℂ) (ha_diff:DifferentiableOn ℂ a (ball 0 R₀)) (Φ : ℂ → ℂ → ℂ)
    (hΦ_bd:∀ β ∈ closedBall (0 : ℂ) R₀,∀ z : ℂ,‖Q.eval z‖ < s → ‖Φ β z‖ ≤ R_w)
    (hΦ_zero:∀ z : ℂ,‖Q.eval z‖ < s → Φ 0 z=z)
    (hPhi_beta_deriv:∀ z ∈ {z : ℂ | 1 < ‖Q.eval z‖ ∧ ‖Q.eval z‖ < s},∀ β₀ ∈ ball (0 : ℂ) R₀,HasDerivAt (fun β=>Φ β z) ((quotPoly n (polyOf (a β₀))).eval (Φ β₀ z)) β₀)
    (hPhi_beta_diff:∀ z ∈ {z : ℂ | 1 < ‖Q.eval z‖ ∧ ‖Q.eval z‖ < s},DifferentiableOn ℂ (fun β=>Φ β z) (ball 0 R₀))
    (hderiv_Phi_beta_diff:∀ z ∈ {z : ℂ | 1 < ‖Q.eval z‖ ∧ ‖Q.eval z‖ < s},DifferentiableOn ℂ (fun β=>deriv (Φ β) z) (ball 0 R₀))
    (hderiv_Phi_ne:∀ z ∈ {z : ℂ | 1 < ‖Q.eval z‖ ∧ ‖Q.eval z‖ < s},∀ β ∈ ball (0 : ℂ) R₀,deriv (Φ β) z ≠ 0)
    (hderiv_Phi_zero:∀ z ∈ {z : ℂ | 1 < ‖Q.eval z‖ ∧ ‖Q.eval z‖ < s},deriv (Φ 0) z=1) :
    ∃ A_poly : ℕ → ℂ[X],(∀ k : ℕ,(A_poly k).natDegree ≤ n*k ∧ (A_poly k).coeff (n*k)=pochC ((1+1 / (n : ℂ)) / 2) k / (k.factorial : ℂ)) ∧ (∀ {r : ℝ},0 < r → r < R₀ → ∀ z : ℂ,1 < ‖Q.eval z‖ → ‖Q.eval z‖ < s → HasSum (fun k : ℕ=>‖(A_poly k).eval z‖^2*(r^2)^k) ((2*π)⁻¹*∫ t in (0 : ℝ)..(2*π),‖deriv (Φ ((r : ℂ)*cexp ((t : ℂ)*Complex.I))) z‖)):=by
  let h0:Set ℂ:={z : ℂ | 1 < ‖Q.eval z‖ ∧ ‖Q.eval z‖ < s};have hU_open:IsOpen h0:=isOpen_Ioo.preimage Q.continuous.norm;let h1 : ℕ → ℂ → ℂ:=fun d β=>(quotPoly n (polyOf (a β))).coeff d
  have h2:∀ d : ℕ,DifferentiableOn ℂ (h1 d) (ball 0 R₀):=fun d =>
    ((D153 (by omega:2 ≤ n) d).differentiable (by simp)).comp_differentiableOn ha_diff
  let φ_p : ℕ → ℂ[X]:=D182 n (fun d i=>(i.factorial : ℂ)⁻¹*iteratedDeriv i (h1 d) 0);let A_p : ℕ → ℂ[X]:=D188 φ_p
  have hφ_eval_id:∀ z ∈ h0,∀ k : ℕ,(k.factorial : ℂ)⁻¹*iteratedDeriv k (fun β=>Φ β z) 0=(φ_p k).eval z:=fun z hz k=>by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero=>rw [Nat.factorial_zero,Nat.cast_one,inv_one,one_mul,iteratedDeriv_zero,hΦ_zero z hz.2];simp [φ_p,D185]
      | succ k =>
        have hw_diff:=hPhi_beta_diff z hz
        have h3:∀ β ∈ ball (0 : ℂ) R₀,deriv (fun u=>Φ u z) β=(n : ℂ)⁻¹*(Φ β z)^(n+1)+∑ d ∈ Finset.range n,h1 d β*(Φ β z)^d:=fun β hβ=>by
          rw [(hPhi_beta_deriv z hz β hβ).deriv];obtain ⟨hnd,h14,h15⟩:=D151 (by omega:2 ≤ n) (a β)
          rw [eval_eq_sum_range,Finset.sum_subset (Finset.range_mono (by omega:(quotPoly n (polyOf (a β))).natDegree+1 ≤ n+2))
            fun r _ hrn=>by rw [Finset.mem_range] at hrn;rw [coeff_eq_zero_of_natDegree_lt (by omega),zero_mul],
            Finset.sum_range_succ,Finset.sum_range_succ,h14,h15,zero_mul,add_zero]
          ring
        have h4:iteratedDeriv (k+1) (fun u=>Φ u z) 0=iteratedDeriv k (fun β=>(n : ℂ)⁻¹*(Φ β z)^(n+1)+∑ d ∈ Finset.range n,h1 d β*(Φ β z)^d) 0:=(by rw [iteratedDeriv_succ'];exact (Filter.EventuallyEq.iteratedDeriv (eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hR₀_pos)) h3) k).eq_of_nhds)
        have h5:∀ m : ℕ,ContDiffAt ℂ k (fun β=>(Φ β z)^m) 0:=fun m =>
          ((hw_diff.pow m).analyticOnNhd isOpen_ball 0 (mem_ball_self hR₀_pos)).contDiffAt
        have h6:∀ d ∈ Finset.range n,ContDiffAt ℂ k (fun β=>h1 d β*(Φ β z)^d) 0:=fun d _ =>
          (((h2 d).analyticOnNhd isOpen_ball 0 (mem_ball_self hR₀_pos)).contDiffAt).mul (h5 d)
        have h7:∀ m j,j ≤ k → (j.factorial : ℂ)⁻¹*iteratedDeriv j (fun β=>(Φ β z)^m) 0=(D170 m φ_p j).eval z:=fun m j hj=>D171 hR₀_pos hw_diff m j (fun i hi=>ih i (Nat.lt_succ_of_le (hi.trans hj)))
        rw [Nat.factorial_succ,Nat.cast_mul,mul_inv,mul_assoc,h4,iteratedDeriv_fun_add (contDiffAt_const.mul (h5 (n+1))) (ContDiffAt.sum h6),D179 _ _ k 0 h6,iteratedDeriv_const_mul_field,mul_add,← mul_assoc ((k.factorial : ℂ)⁻¹),mul_comm ((k.factorial : ℂ)⁻¹) ((n : ℂ)⁻¹),mul_assoc ((n : ℂ)⁻¹),h7 (n+1) k le_rfl,Finset.mul_sum]
        simp only [φ_p,D186,D180,eval_mul,eval_C,eval_add,eval_finset_sum]
        congr 2;refine Finset.sum_congr rfl fun d _=>?_;rw [D169 (g:=fun β=>Φ β z^d) hR₀_pos (h2 d) (hw_diff.pow d) k];refine Finset.sum_congr rfl fun i hi=>?_;rw [Finset.mem_range] at hi;rw [h7 d (k - i) (by omega)]
  have hφ_deg_lead:=D193 (by omega:2 ≤ n) (fun d i=>(i.factorial : ℂ)⁻¹*iteratedDeriv i (h1 d) 0)
  have hφ_cauchy:∀ {R₁ : ℝ},0 < R₁ → R₁ < R₀ → ∀ z ∈ h0,∀ k : ℕ,‖(φ_p k).eval z‖ ≤ R_w / R₁^k:=fun {R₁} hR₁_pos hR₁_lt z hz k=>by
    have h8:=Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR₁_pos
      ⟨(hPhi_beta_diff z hz).mono (ball_subset_ball hR₁_lt.le),(hPhi_beta_diff z hz).continuousOn.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hR₁_lt))⟩
      fun β hβ=>hΦ_bd β (mem_closedBall_zero_iff.mpr (by rw [mem_sphere_zero_iff_norm] at hβ;linarith)) z hz.2
    have h9:iteratedDeriv k (fun β=>Φ β z) 0=(k.factorial : ℂ)*(φ_p k).eval z:=(by rw [← hφ_eval_id z hz k,← mul_assoc,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)),one_mul]);rw [h9,norm_mul,Complex.norm_natCast,mul_div_assoc] at h8;exact le_of_mul_le_mul_left h8 (by positivity)
  have h10:∀ β ∈ ball (0 : ℂ) R₀,∀ z ∈ h0,HasSum (fun k : ℕ=>(φ_p k).derivative.eval z*β^k) (deriv (Φ β) z):=by
    intro β hβ z hz;rw [mem_ball_zero_iff] at hβ
    let R₁ : ℝ:=(‖β‖+R₀) / 2;have hR₁_pos:0 < R₁:=by dsimp [R₁];linarith [norm_nonneg β]
    let h11 : ℕ → ℂ → ℂ:=fun k w=>(φ_p k).eval w*β^k
    have hd_sum:=Complex.hasSum_deriv_of_summable_norm
      ((summable_geometric_of_lt_one (div_nonneg (norm_nonneg β) hR₁_pos.le) ((div_lt_one hR₁_pos).mpr (by dsimp [R₁];linarith))).mul_left R_w)
      (fun k=>((φ_p k).differentiable.mul_const (β^k)).differentiableOn) hU_open
      (fun k w hw=>by
        rw [norm_mul,norm_pow,div_pow]
        exact (mul_le_mul_of_nonneg_right (hφ_cauchy hR₁_pos (by dsimp [R₁];linarith) w hw k) (by positivity)).trans_eq (by ring)) hz
    have h12:deriv (fun w=>∑' k,h11 k w) z=deriv (Φ β) z:=Filter.EventuallyEq.deriv_eq (by
      filter_upwards [hU_open.mem_nhds hz] with w hw
      exact ((Complex.hasSum_taylorSeries_on_ball (hPhi_beta_diff w hw) (mem_ball_zero_iff.mpr hβ)).congr_fun
        fun k=>by dsimp [h11];rw [sub_zero,mul_left_comm,hφ_eval_id w hw k,mul_comm]).tsum_eq)
    rw [h12] at hd_sum;exact hd_sum.congr_fun fun k=>(((φ_p k).hasDerivAt z).mul_const (β^k)).deriv.symm
  exact ⟨A_p,D195 (by omega:2 ≤ n) φ_p hφ_deg_lead,fun {r} hr0 hrR z hz1 hzs =>
    D196 hR₀_pos z (hderiv_Phi_beta_diff z ⟨hz1,hzs⟩) (hderiv_Phi_ne z ⟨hz1,hzs⟩) (hderiv_Phi_zero z ⟨hz1,hzs⟩) (D194 φ_p (D185 n _)) (D190 φ_p) (fun β hβ=>h10 β hβ z ⟨hz1,hzs⟩) hr0 hrR⟩
lemma D200 {n : ℕ} (hn:3 ≤ n) (Q : ℂ[X]) (hQm:Q.Monic) (hQd:Q.natDegree=n) (hQc:Q.coeff (n - 1)=0) (hQcv:∀ z : ℂ,Q.derivative.IsRoot z → ‖Q.eval z‖ ≤ 1)
    {R₀ : ℝ} (hR₀_pos:0 < R₀) (hR₀_lt1:R₀ < 1) :
    let s : ℝ:=(1+R₀⁻¹) / 2
    ∃ (a : ℂ → Fin (n - 1) → ℂ) (Φ : ℂ → ℂ → ℂ) (A_poly : ℕ → ℂ[X]),DifferentiableOn ℂ a (ball 0 R₀) ∧ ContinuousOn a (closedBall 0 R₀) ∧ (∀ β ∈ closedBall (0 : ℂ) R₀,∀ y : ℂ,(polyOf (a β)).derivative.IsRoot y → ∃ z : ℂ,Q.derivative.IsRoot z ∧ (polyOf (a β)).eval y=Q.eval z / (1 - β*Q.eval z)) ∧ (∀ β ∈ closedBall (0 : ℂ) R₀,InjOn (Φ β) {z : ℂ | ‖Q.eval z‖ < s}) ∧ (∀ β ∈ closedBall (0 : ℂ) R₀,∀ z : ℂ,‖Q.eval z‖ < s → (polyOf (a β)).eval (Φ β z)=Q.eval z / (1 - β*Q.eval z)) ∧
      (∀ β ∈ ball (0 : ℂ) R₀,∀ z : ℂ,1 < ‖Q.eval z‖ → ‖Q.eval z‖ < s → DifferentiableAt ℂ (Φ β) z) ∧
      ContinuousOn (fun p : ℂ × ℂ=>deriv (Φ p.1) p.2) (ball (0 : ℂ) R₀ ×ˢ {z : ℂ | 1 < ‖Q.eval z‖ ∧ ‖Q.eval z‖ < s}) ∧
      (∀ k : ℕ,(A_poly k).natDegree ≤ n*k ∧ (A_poly k).coeff (n*k)=pochC ((1+1 / (n : ℂ)) / 2) k / (k.factorial : ℂ)) ∧
      (∀ {r : ℝ},0 < r → r < R₀ → ∀ z : ℂ,1 < ‖Q.eval z‖ → ‖Q.eval z‖ < s → HasSum (fun k : ℕ=>‖(A_poly k).eval z‖^2*(r^2)^k) ((2*π)⁻¹*∫ t in (0 : ℝ)..(2*π),‖deriv (Φ ((r : ℂ)*cexp ((t : ℂ)*Complex.I))) z‖)):=by
  classical
  intro s;let h3 : ℝ:=(R₀+1) / 2;obtain ⟨R_coeff,a,cF,v,_,h20,ha0,h22,h23,_,ha_diff_big,h24,h25⟩:=D145 (by omega) Q hQm hQd hQc hQcv (R₀:=h3) (hR₀_pos.trans (by dsimp [h3];linarith)) (by dsimp [h3];linarith);have hcb_sub_ball:closedBall (0 : ℂ) R₀ ⊆ ball (0 : ℂ) h3:=closedBall_subset_ball (by dsimp [h3];linarith);have h4:closedBall (0 : ℂ) R₀ ⊆ closedBall (0 : ℂ) h3:=hcb_sub_ball.trans ball_subset_closedBall;have h5:DifferentiableOn ℂ a (ball 0 R₀):=ha_diff_big.mono (ball_subset_ball (by dsimp [h3];linarith));have h6:ContinuousOn a (closedBall 0 R₀):=ha_diff_big.continuousOn.mono hcb_sub_ball;have h7:∀ β ∈ closedBall (0 : ℂ) R₀,‖a β‖ ≤ R_coeff:=fun β hβ=>h22 β (h4 hβ);have h8:∀ β ∈ closedBall (0 : ℂ) R₀,∀ k:Fin (n - 1),HasDerivAt (fun w=>a w k) (remCoeffs (a β) k) β:=fun β hβ=>h25 β (hcb_sub_ball hβ)
  have h9:1 < s:=by have:1 < R₀⁻¹:=(one_lt_inv₀ hR₀_pos).mpr hR₀_lt1;dsimp [s];linarith
  have hRs:R₀*s < 1:=by have h11:R₀*s=(R₀+1) / 2:=(by dsimp [s];field_simp [hR₀_pos.ne']);rw [h11];linarith
  let R_w : ℝ:=max 2 (2*((n : ℝ)*R_coeff+s / (1 - R₀*s)+2));have h12:0 ≤ R_w:=le_trans (by norm_num) (le_max_left 2 _);have h13:=D162 (by omega) R₀ R_coeff R_w hR₀_pos h12 a h6 h7;let h14 : ℂ → ℂ → ℝ → ℂ:=fun β z=>if h:β ∈ closedBall (0 : ℂ) R₀ then (h13 β h z).choose else fun _=>z
  have h15:∀ {β : ℂ},β ∈ closedBall (0 : ℂ) R₀ → ∀ z : ℂ,h14 β z 0=z ∧ ∀ t ∈ Icc (0 : ℝ) 1,HasDerivWithinAt (h14 β z) (β*(quotPoly n (polyOf (a ((t : ℂ)*β)))).eval (D155 (R_w+1) (h14 β z t))) (Icc 0 1) t:=fun {β} hβ z=>by have e:h14 β z=(h13 β hβ z).choose:=dif_pos hβ;rw [e];exact (h13 β hβ z).choose_spec
  have h16:∀ {β : ℂ},β ∈ closedBall (0 : ℂ) R₀ → ∀ {z : ℂ},‖Q.eval z‖ < s → ∀ t ∈ Icc (0 : ℝ) 1,‖h14 β z t‖ ≤ R_w ∧ (polyOf (a ((t : ℂ)*β))).eval (h14 β z t)=Q.eval z / (1 - (t : ℂ)*β*Q.eval z):=fun {β} hβ {z} hz=>by
      exact D166 (by omega) Q hQm hQd hQc R₀ R_coeff s hR₀_pos hR₀_lt1 h9 hRs a ha0 h7 (fun β hβ=>h24 β (h4 hβ)) hβ hz (h15 hβ z).1 (h15 hβ z).2
  let Φ : ℂ → ℂ → ℂ:=fun β z=>h14 β z 1
  have hΦ_eval:∀ β ∈ closedBall (0 : ℂ) R₀,∀ z : ℂ,‖Q.eval z‖ < s → (polyOf (a β)).eval (Φ β z)=Q.eval z / (1 - β*Q.eval z):=fun β hβ z hz=>by simpa [Φ] using (h16 hβ hz 1 (right_mem_Icc.mpr zero_le_one)).2
  have hΦ_zero:∀ z : ℂ,‖Q.eval z‖ < s → Φ 0 z=z:=fun z _=>by
    have h0:(0 : ℂ) ∈ closedBall 0 R₀:=mem_closedBall_zero_iff.mpr (by rw [norm_zero];exact hR₀_pos.le)
    exact D163 (by omega) R₀ R_coeff R_w hR₀_pos h12 a h7 h0 zero_le_one le_rfl (h15 h0 z).1
      (h15 h0 z).2 (fun t _=>by simpa using hasDerivWithinAt_const t (Icc (0 : ℝ) 1) z) 1 (right_mem_Icc.mpr zero_le_one)
  have h17:∀ β ∈ closedBall (0 : ℂ) R₀,∀ y : ℂ,(polyOf (a β)).derivative.IsRoot y → ∃ z : ℂ,Q.derivative.IsRoot z ∧ (polyOf (a β)).eval y=Q.eval z / (1 - β*Q.eval z):=fun β hβ y hy=>by
    have hm:=D64 (by omega:2 ≤ n) (a β);have hd:=D63 (by omega:2 ≤ n) (a β);obtain ⟨cA,hcA⟩:=D116 (D71 (by omega:2 ≤ n) hm hd) (D72 (by omega:2 ≤ n) hm hd)
    have h18:(monicDeriv n (polyOf (a β))).eval y=0:=by rw [monicDeriv,eval_mul,eval_C,hy,mul_zero]
    rw [hcA,eval_prod,Finset.prod_eq_zero_iff] at h18;obtain ⟨j₀,_,hj₀⟩:=h18;have h19:(critPoly (a β)).eval ((polyOf (a β)).eval y)=0:=(by change (D83 n (polyOf (a β))).eval _ = 0;rw [D117 (by omega:2 ≤ n) hm hd hcA,eval_prod];exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [sub_eq_zero.mp (by simpa using hj₀)]));rw [h23 β (h4 hβ),eval_prod,Finset.prod_eq_zero_iff] at h19;obtain ⟨k₀,_,hk₀⟩:=h19;refine ⟨cF k₀,(h20 k₀).1,?_⟩;simp only [eval_sub,eval_X,eval_C] at hk₀;rw [sub_eq_zero.mp hk₀,mobiusValC,Complex.ofReal_one,one_mul,(h20 k₀).2.1]
  have hΦ_inj:∀ β ∈ closedBall (0 : ℂ) R₀,InjOn (Φ β) {z : ℂ | ‖Q.eval z‖ < s}:=fun β hβ z₁ _ z₂ _ heq=>by
    have h1:=h15 hβ z₁;have h2:=h15 hβ z₂;simpa [h1.1,h2.1] using D167 (by omega) R₀ R_coeff R_w hR₀_pos h12 a h7 hβ h1.2 h2.2 heq
  obtain ⟨C_z,C_β,h29,h30,h31,h32⟩:=D197 hn hR₀_pos h12 a h7 h8 h14 h15;obtain ⟨h33,h34,h35,h36,h37,h38,h39⟩:=D198 hn Q hQcv hR₀_pos h9 hRs h29 h30 a h5 h6 h8 h17 Φ hΦ_eval hΦ_zero h31 h32
  obtain ⟨A_p,h40,h41⟩:=D199 hn Q hR₀_pos a h5 Φ
    (fun β hβ z hz=>(h16 hβ hz 1 (right_mem_Icc.mpr zero_le_one)).1)
    hΦ_zero h35 h36 h37 h38 h39
  exact ⟨a,Φ,A_p,h5,h6,h17,hΦ_inj,hΦ_eval,fun β hβ z hz1 hzs=>h33 β hβ z ⟨hz1,hzs⟩,h34,h40,h41⟩
end TaylorAndParsevalSection
end QuotFlowAndTaylor
section MainUniversalMobiusH1
open MeasureTheory Metric Set Filter Topology
lemma D201 {E:Type*} [PseudoMetricSpace E]
    {F : ℝ → E → ℝ} {K:Set E} (hK:IsCompact K)
    (hF:ContinuousOn (fun p : ℝ × E=>F p.1 p.2) (Icc (0 : ℝ) (2*π) ×ˢ K)) :
    ContinuousOn (fun z=>∫ t in (0 : ℝ)..(2*π),F t z) K:=by
  rw [Metric.continuousOn_iff];intro z₀ hz₀ ε hε;have h0:=(isCompact_Icc.prod hK).uniformContinuousOn_of_continuous hF;rw [Metric.uniformContinuousOn_iff] at h0;obtain ⟨δ,hδ_pos,hδ⟩:=h0 (ε / (2*(2*π))) (by positivity);refine ⟨δ,hδ_pos,fun z hz hdist=>?_⟩
  have h1:∀ t ∈ uIoc (0 : ℝ) (2*π),‖F t z - F t z₀‖ ≤ ε / (2*(2*π)):=by
    intro t ht;rw [uIoc_of_le Real.two_pi_pos.le] at ht;have h2:dist (t,z) (t,z₀) < δ:=(by rw [Prod.dist_eq,dist_self,max_eq_right (dist_nonneg)];exact hdist);exact (hδ (t,z) ⟨Ioc_subset_Icc_self ht,hz⟩ (t,z₀) ⟨Ioc_subset_Icc_self ht,hz₀⟩ h2).le
  have hcz:ContinuousOn (fun t=>F t z) (Icc 0 (2*π)):=hF.comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht=>⟨ht,hz⟩);have hcz0:ContinuousOn (fun t=>F t z₀) (Icc 0 (2*π)):=hF.comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht=>⟨ht,hz₀⟩);rw [Real.dist_eq,← intervalIntegral.integral_sub (hcz.intervalIntegrable_of_Icc Real.two_pi_pos.le) (hcz0.intervalIntegrable_of_Icc Real.two_pi_pos.le)];have h3:=intervalIntegral.norm_integral_le_of_norm_le_const h1;rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg Real.two_pi_pos.le] at h3
  calc |∫ t in (0 : ℝ)..(2*π),F t z - F t z₀|
      ≤ ε / (2*(2*π))*(2*π):=h3
    _ = ε / 2:=by field_simp [Real.two_pi_pos.ne']
    _ < ε:=half_lt_self hε
lemma D202 (p : ℂ[X]) (σ : ℂ) (m : ℕ):(p.comp (C σ*X)).coeff m=p.coeff m*σ^m:=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [add_comp,coeff_add,hp,hq,add_mul]
  | monomial d a =>
    simp only [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,mul_pow,← C_pow,← mul_assoc,← C_mul];simp only [coeff_C_mul_X_pow]
    by_cases h:m=d <;> simp [h]
lemma D203 {κ r : ℝ} (hκ : 1 < κ) (hr0:0 < r) (hrκ : r*κ < 1)
    {β w : ℂ} (hβ:‖β‖=r) (hw:‖w‖=κ) :
    let u:=starRingEnd ℂ β;let c_R : ℂ:=(((κ^2 - 1) / (1 - r^2*κ^2) : ℝ) : ℂ)*u;let ρ_R : ℝ:=κ*(1 - r^2) / (1 - r^2*κ^2)
    1 - β*w ≠ 0 ∧ ‖(w - u) / (1 - β*w) - c_R‖=ρ_R:=by
  intro u c_R ρ_R
  have h2:‖β*w‖=r*κ:=by rw [norm_mul,hβ,hw]
  have h3:1 - β*w ≠ 0:=by
    intro h0;have h1:(1 : ℂ)=β*w:=sub_eq_zero.mp h0
    have hn:‖(1 : ℂ)‖=r*κ:=by rw [h1,h2]
    rw [norm_one] at hn;linarith
  refine ⟨h3,?_⟩;have h1rk_pos:0 < 1 - r^2*κ^2:=(by nlinarith [mul_pos hr0 (zero_lt_one.trans hκ)]);have h4:(1 - r^2*κ^2 : ℝ) ≠ 0:=h1rk_pos.ne'
  have h1r2_pos:0 < 1 - r^2:=by nlinarith [hrκ,hκ]
  have h5:β*u=((r^2 : ℝ) : ℂ):=(by dsimp only [u];rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hβ])
  have h6:(w - u) / (1 - β*w) - c_R=(((1 - r^2) / (1 - r^2*κ^2) : ℝ) : ℂ)*((w - ((κ^2 : ℝ) : ℂ)*u) / (1 - β*w)):=by
    dsimp only [c_R];have h7:((1 - r^2*κ^2 : ℝ) : ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr h4
    have h1:((1 - r^2*κ^2 : ℝ) : ℂ)*(w - u) - ((κ^2 - 1 : ℝ) : ℂ)*u*(1 - β*w)=((1 - r^2 : ℝ) : ℂ)*(w - ((κ^2 : ℝ) : ℂ)*u):=by
      calc ((1 - r^2*κ^2 : ℝ) : ℂ)*(w - u) - ((κ^2 - 1 : ℝ) : ℂ)*u*(1 - β*w)
          = ((1 - r^2*κ^2 : ℝ) : ℂ)*(w - u) - ((κ^2 - 1 : ℝ) : ℂ)*u+((κ^2 - 1 : ℝ) : ℂ)*w*(β*u):=by ring
        _ = ((1 - r^2*κ^2 : ℝ) : ℂ)*(w - u) - ((κ^2 - 1 : ℝ) : ℂ)*u +
              ((κ^2 - 1 : ℝ) : ℂ)*w*((r^2 : ℝ) : ℂ):=by rw [h5]
        _ = ((1 - r^2 : ℝ) : ℂ)*(w - ((κ^2 : ℝ) : ℂ)*u):=by push_cast;ring
    push_cast at h1 h7 ⊢;have h3':1 - w*β ≠ 0:=by rwa [mul_comm]
    have h7':(1:ℂ) - (κ:ℂ)^2*(r:ℂ)^2 ≠ 0:=by rw [mul_comm];exact h7
    field_simp
    linear_combination h1
  have h8:‖(w - ((κ^2 : ℝ) : ℂ)*u) / (1 - β*w)‖=κ:=by
    rw [norm_div,div_eq_iff (norm_ne_zero_iff.mpr h3),← sq_eq_sq₀ (norm_nonneg _) (by positivity),mul_pow,← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq];have h9:w.re^2+w.im^2=κ^2:=(by have h:=Complex.normSq_eq_norm_sq w;rw [Complex.normSq_apply,hw,← sq,← sq] at h;exact h);have h10:β.re^2+β.im^2=r^2:=(by have h:=Complex.normSq_eq_norm_sq β;rw [Complex.normSq_apply,hβ,← sq,← sq] at h;exact h);dsimp only [u];simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im]
    calc (w.re - (κ^2*β.re - 0 * -β.im))*(w.re - (κ^2*β.re - 0 * -β.im)) +
          (w.im - (κ^2 * -β.im+0*β.re))*(w.im - (κ^2 * -β.im+0*β.re))
        = (w.re^2+w.im^2)+κ^4*(β.re^2+β.im^2) - 2*κ^2*(β.re*w.re - β.im*w.im):=by ring
      _ = κ^2+κ^4*r^2 - 2*κ^2*(β.re*w.re - β.im*w.im):=by rw [h9,h10]
      _ = κ^2*(1 - 2*(β.re*w.re - β.im*w.im)+(β.re^2+β.im^2)*(w.re^2+w.im^2)):=by
            rw [h9,h10];ring
      _ = κ^2*((1 - (β.re*w.re - β.im*w.im))*(1 - (β.re*w.re - β.im*w.im)) +
            (0 - (β.re*w.im+β.im*w.re))*(0 - (β.re*w.im+β.im*w.re))):=by ring
  rw [h6,norm_mul,h8,Complex.norm_real,Real.norm_of_nonneg (div_nonneg h1r2_pos.le h1rk_pos.le)];dsimp only [ρ_R];ring
private lemma D204 {P : ℂ[X]} {n : ℕ} (hn:0 < n) (hPm:P.Monic) (hPd:P.natDegree=n) (c : ℂ):(P - C c).Monic ∧ (P - C c).natDegree=n:=by
  have h0:(C c).degree < P.degree:=(by rw [Polynomial.degree_eq_natDegree hPm.ne_zero,hPd];exact lt_of_le_of_lt degree_C_le (by exact_mod_cast hn));have hm:(P - C c).Monic:=hPm.sub_of_left h0
  have h1:(P - C c).degree=P.degree:=(by rw [sub_eq_add_neg,degree_add_eq_left_of_degree_lt];rw [degree_neg,Polynomial.degree_eq_natDegree hPm.ne_zero,hPd];exact lt_of_le_of_lt degree_C_le (by exact_mod_cast hn));exact ⟨hm,by rw [natDegree_sub_C,hPd]⟩
private lemma D205 {P : ℂ[X]} {n m : ℕ} (hn:0 < n) (hm:m < n) (hPm:P.Monic) (hPd:P.natDegree=n) {σ : ℝ} (hσ : 0 < σ) (c : ℂ):(D42 (P - C c) σ).coeff m=(P.coeff m - (if m=0 then c else 0))*((σ⁻¹^(n - m) : ℝ) : ℂ):=by
  have h0:=(D204 hn hPm hPd c).2;dsimp only [D42];rw [h0,coeff_C_mul,D202,coeff_sub,coeff_C]
  have h1:((σ : ℂ)⁻¹^n)*((σ : ℂ)^m)=((σ⁻¹^(n - m) : ℝ) : ℂ):=by
    push_cast;have h2:(σ : ℂ)^n=(σ : ℂ)^(n - m)*(σ : ℂ)^m:=(by rw [← pow_add,Nat.sub_add_cancel hm.le]);have hσc:(σ : ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr hσ.ne';rw [inv_pow,inv_pow,h2];field_simp [hσc]
  calc ((σ : ℂ)⁻¹^n)*((P.coeff m - (if m=0 then c else 0))*(σ : ℂ)^m)
      = (P.coeff m - (if m=0 then c else 0))*(((σ : ℂ)⁻¹^n)*(σ : ℂ)^m):=by ring
    _ = (P.coeff m - (if m=0 then c else 0))*((σ⁻¹^(n - m) : ℝ) : ℂ):=by rw [h1]
private lemma D206 {P : ℂ[X]} {n : ℕ} (hn:1 ≤ n) (hPm:P.Monic) (hPd:P.natDegree=n) {σ : ℝ} (hσ : 1 ≤ σ) (c : ℂ) :
    {y : ℂ | ‖P.eval y - c‖=σ^n}=(σ : ℂ) • lemniscate (D42 (P - C c) σ) ∧
    (μH[1]:Measure ℂ) {y : ℂ | ‖P.eval y - c‖=σ^n}=ENNReal.ofReal σ*lemniscateLength (D42 (P - C c) σ):=by
  have hσ_pos:0 < σ:=zero_lt_one.trans_le hσ;have ⟨hcm,hcd⟩:=D204 hn hPm hPd c;have hres:=D43 hn hcm hcd hσ
  have h0:{y : ℂ | ‖P.eval y - c‖=σ^n}=(σ : ℂ) • lemniscate (D42 (P - C c) σ):=by
    ext y;rw [Set.mem_smul_set];constructor
    · intro hy;refine ⟨(σ : ℂ)⁻¹*y,?_,by simp [smul_eq_mul,Complex.ofReal_ne_zero.mpr hσ_pos.ne']⟩
      change ‖(D42 (P - C c) σ).eval ((σ : ℂ)⁻¹*y)‖=1;have he:=hres.2.2.1 ((σ : ℂ)⁻¹*y);rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hσ_pos.ne'),eval_sub,eval_C] at he;rw [mem_setOf_eq] at hy;rw [he,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hσ_pos.le] at hy;exact mul_left_cancel₀ (pow_pos hσ_pos n).ne' (hy.trans (mul_one _).symm)
    · rintro ⟨w,hw,rfl⟩;rw [mem_setOf_eq]
      have he:=hres.2.2.1 w;rw [eval_sub,eval_C] at he;change ‖(D42 (P - C c) σ).eval w‖=1 at hw;simp only [smul_eq_mul];rw [he,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hσ_pos.le,hw,mul_one]
  refine ⟨h0,?_⟩;rw [h0,Measure.hausdorffMeasure_smul₀ zero_le_one (Complex.ofReal_ne_zero.mpr hσ_pos.ne')];simp only [smul_eq_mul,ENNReal.smul_def,NNReal.rpow_one,Complex.nnnorm_real,Real.nnnorm_of_nonneg hσ_pos.le,ENNReal.ofReal_eq_coe_nnreal hσ_pos.le,lemniscateLength]
private lemma D207 {γ γ' : ℝ → ℂ} {a b : ℝ} (hab:a ≤ b) (hinj:InjOn γ (Icc a b)) (hderiv:∀ t ∈ Icc a b,HasDerivAt γ (γ' t) t) (hcont:ContinuousOn γ' (Icc a b)):(μH[1]:Measure ℂ) (γ '' Ico a b)=ENNReal.ofReal (∫ t in a..b,‖γ' t‖):=by
  rw [← D4 hab hinj hderiv hcont];refine le_antisymm (measure_mono (image_mono Ico_subset_Icc_self)) ?_
  have h0 : γ '' Icc a b ⊆ (γ '' Ico a b) ∪ {γ b}:=by
    rintro _ ⟨t,ht,rfl⟩
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact Or.inr rfl
    · exact Or.inl ⟨t,⟨ht.1,hlt⟩,rfl⟩
  exact (measure_mono h0).trans ((measure_union_le _ _).trans_eq
    (by rw [D2 (Set.finite_singleton _),add_zero]))
private lemma D208 {n : ℕ} (hn:3 ≤ n) (Q : ℂ[X]) (hQcv:∀ z : ℂ,Q.derivative.IsRoot z → ‖Q.eval z‖ ≤ 1)
    {r R₀ ρ_r : ℝ} (hr:r ∈ Ioo (0 : ℝ) 1) (hρr_pos:0 < ρ_r) (hρr_pow : ρ_r^n=1 - r^2)
    {a_r : ℂ → Fin (n - 1) → ℂ} (ha_cont:ContinuousOn a_r (closedBall 0 R₀))
    (hβ_mem_cb:∀ t : ℝ,(r : ℂ)*cexp ((t : ℂ)*Complex.I) ∈ closedBall (0 : ℂ) R₀)
    (hcrit_w:∀ β ∈ closedBall (0 : ℂ) R₀,∀ y : ℂ,(polyOf (a_r β)).derivative.IsRoot y → ∃ z : ℂ,Q.derivative.IsRoot z ∧ (polyOf (a_r β)).eval y=Q.eval z / (1 - β*Q.eval z))
    (P : ℝ → ℂ[X])
    (hP_eq:∀ t : ℝ,P t=C ((1 - r^2 : ℝ) : ℂ)*(polyOf (a_r ((r : ℂ)*cexp ((t : ℂ)*Complex.I)))).comp (C ((ρ_r : ℝ)⁻¹ : ℂ)*X) - C (starRingEnd ℂ ((r : ℂ)*cexp ((t : ℂ)*Complex.I)))) :
    (∀ t : ℝ,(P t).Monic ∧ (P t).natDegree=n ∧ (∀ y : ℂ,(P t).derivative.IsRoot y → ‖(P t).eval y‖ ≤ 1) ∧ (∀ y : ℂ,(P t).derivative.IsRoot y → ∃ z : ℂ,Q.derivative.IsRoot z ∧ (P t).eval y=(Q.eval z - (r : ℂ)*cexp (-(t : ℂ)*Complex.I)) / (1 - (r : ℂ)*cexp ((t : ℂ)*Complex.I)*Q.eval z))) ∧
    (∀ m : ℕ,Continuous (fun t : ℝ=>(P t).coeff m)):=by
  have h1:0 < n:=by omega
  have h1r2_pos:0 < 1 - r^2:=by nlinarith [hr.1,hr.2]
  have hσ_ne:((ρ_r : ℝ)⁻¹ : ℂ) ≠ 0:=inv_ne_zero (Complex.ofReal_ne_zero.mpr hρr_pos.ne');have hlam_ne:((1 - r^2 : ℝ) : ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr h1r2_pos.ne';have hlamσ : ((1 - r^2 : ℝ) : ℂ)*((ρ_r : ℝ)⁻¹ : ℂ)^n=1:=(by rw [inv_pow,← Complex.ofReal_pow,hρr_pow];exact mul_inv_cancel₀ hlam_ne)
  refine ⟨fun t=>?_,fun m=>?_⟩
  · let β_t : ℂ:=(r : ℂ)*cexp ((t : ℂ)*Complex.I);let F_t : ℂ[X]:=polyOf (a_r β_t)
    have hFm:=D64 (by omega:2 ≤ n) (a_r β_t);have h2:=D63 (by omega:2 ≤ n) (a_r β_t)
    have h3:F_t=X^n+∑ m ∈ Finset.range n,C (F_t.coeff m)*X^m:=by
      apply Polynomial.ext;intro k;rw [coeff_add,coeff_X_pow,finsetSum_coeff];simp_rw [coeff_C_mul_X_pow]
      by_cases hk:k < n
      · rw [if_neg hk.ne,zero_add,Finset.sum_eq_single k (fun j _ hj=>if_neg hj.symm) (fun h=>absurd (Finset.mem_range.mpr hk) h),if_pos rfl]
      · rw [Finset.sum_eq_zero (fun j hj=>if_neg fun (heq:k=j)=>hk (by rw [heq];exact Finset.mem_range.mp hj)),add_zero]
        by_cases h4:k=n
        · subst h4;rw [if_pos rfl];simpa [leadingCoeff,h2] using hFm.leadingCoeff
        · rw [if_neg h4];exact coeff_eq_zero_of_natDegree_lt (by rw [show F_t.natDegree=n from h2];omega)
    have h5:P t=X^n+(C ((1 - r^2 : ℝ) : ℂ)*(∑ m ∈ Finset.range n,C (F_t.coeff m*((ρ_r : ℝ)⁻¹ : ℂ)^m)*X^m) - C (starRingEnd ℂ β_t)):=by
      rw [hP_eq t]
      have h6:F_t.comp (C ((ρ_r : ℝ)⁻¹ : ℂ)*X)=C (((ρ_r : ℝ)⁻¹ : ℂ)^n)*X^n+∑ m ∈ Finset.range n,C (F_t.coeff m*((ρ_r : ℝ)⁻¹ : ℂ)^m)*X^m:=by
        conv_lhs=>rw [h3]
        simp only [add_comp,pow_comp,X_comp,mul_pow,← C_pow,sum_comp,mul_comp,C_comp,← mul_assoc,← C_mul]
      rw [h6,mul_add,← mul_assoc,← C_mul,hlamσ,C_1,one_mul];ring
    have h7:(C ((1 - r^2 : ℝ) : ℂ)*(∑ m ∈ Finset.range n,C (F_t.coeff m*((ρ_r : ℝ)⁻¹ : ℂ)^m)*X^m) - C (starRingEnd ℂ β_t)).natDegree < n:=(natDegree_sub_le _ _).trans_lt (max_lt ((natDegree_C_mul_le _ _).trans_lt ((natDegree_sum_le _ _).trans_lt
        ((Finset.sup_lt_iff h1).mpr fun m hm=>(natDegree_C_mul_X_pow_le _ _).trans_lt (Finset.mem_range.mp hm)))) (by rw [natDegree_C];omega))
    have htail_deg':(C ((1 - r^2 : ℝ) : ℂ)*(∑ m ∈ Finset.range n,C (F_t.coeff m*((ρ_r : ℝ)⁻¹ : ℂ)^m)*X^m) - C (starRingEnd ℂ β_t)).degree < (X^n : ℂ[X]).degree:=by
      rw [degree_X_pow]
      by_cases h0:C ((1 - r^2 : ℝ) : ℂ)*(∑ m ∈ Finset.range n,C (F_t.coeff m*((ρ_r : ℝ)⁻¹ : ℂ)^m)*X^m) - C (starRingEnd ℂ β_t)=0
      · rw [h0,degree_zero];exact WithBot.bot_lt_coe n
      · rw [degree_eq_natDegree h0];exact Nat.cast_lt.mpr h7
    have h8:starRingEnd ℂ β_t=(r : ℂ)*cexp (-(t : ℂ)*Complex.I):=(by dsimp [β_t];rw [map_mul,Complex.conj_ofReal,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I];congr 1;congr 1;ring)
    have h9:‖β_t‖=r:=by simp [β_t,Complex.norm_real,Real.norm_of_nonneg hr.1.le,Complex.norm_exp_ofReal_mul_I]
    have h10:∀ y : ℂ,(P t).derivative.IsRoot y → ∃ z : ℂ,Q.derivative.IsRoot z ∧ (P t).eval y=(Q.eval z - (r : ℂ)*cexp (-(t : ℂ)*Complex.I)) / (1 - (r : ℂ)*cexp ((t : ℂ)*Complex.I)*Q.eval z):=fun y hy=>by
      have h11:(P t).derivative=C (((1 - r^2 : ℝ) : ℂ)*((ρ_r : ℝ)⁻¹ : ℂ))*F_t.derivative.comp (C ((ρ_r : ℝ)⁻¹ : ℂ)*X):=(by rw [hP_eq t,derivative_sub,derivative_C,sub_zero,derivative_C_mul,derivative_comp,derivative_mul,derivative_C,zero_mul,zero_add,derivative_X,mul_one,← mul_assoc,← C_mul]);rw [IsRoot,h11,eval_mul,eval_C,eval_comp,eval_mul,eval_C,eval_X] at hy;obtain ⟨z,h17,h18⟩:=hcrit_w β_t (hβ_mem_cb t) (((ρ_r : ℝ)⁻¹ : ℂ)*y) ((mul_eq_zero.mp hy).resolve_left (mul_ne_zero hlam_ne hσ_ne));refine ⟨z,h17,?_⟩
      have h12:(P t).eval y=((1 - r^2 : ℝ) : ℂ)*F_t.eval (((ρ_r : ℝ)⁻¹ : ℂ)*y) - starRingEnd ℂ β_t:=(by rw [hP_eq t,eval_sub,eval_mul,eval_C,eval_comp,eval_mul,eval_C,eval_X,eval_C])
      have h13:1 - β_t*Q.eval z ≠ 0:=fun h0=>by
        have hn1:‖(1 : ℂ)‖ < 1:=by rw [sub_eq_zero.mp h0,norm_mul,h9];exact (mul_le_mul_of_nonneg_left (hQcv z h17) hr.1.le).trans_lt (by linarith [hr.2])
        simp at hn1
      have h15:β_t*((r : ℂ)*cexp (-(t : ℂ)*Complex.I))=((r^2 : ℝ) : ℂ):=by
        calc β_t*((r : ℂ)*cexp (-(t : ℂ)*Complex.I))
            = ((r : ℂ)^2)*(cexp ((t : ℂ)*Complex.I)*cexp (-(t : ℂ)*Complex.I)):=by dsimp [β_t];ring
          _ = ((r^2 : ℝ) : ℂ):=by rw [← Complex.exp_add,show (t : ℂ)*Complex.I+-(t : ℂ)*Complex.I=0 by ring,Complex.exp_zero];push_cast;ring
      rw [h12,h18,h8];dsimp [β_t] at h13 h15 ⊢;rw [eq_div_iff h13,sub_mul,mul_assoc (((1 - r^2 : ℝ) : ℂ)),div_mul_cancel₀ _ h13]
      calc ((1 - r^2 : ℝ) : ℂ)*Q.eval z - (r : ℂ)*cexp (-(t : ℂ)*Complex.I)*(1 - (r : ℂ)*cexp ((t : ℂ)*Complex.I)*Q.eval z)
          = (1 - ((r^2 : ℝ) : ℂ))*Q.eval z - (r : ℂ)*cexp (-(t : ℂ)*Complex.I)+(β_t*((r : ℂ)*cexp (-(t : ℂ)*Complex.I)))*Q.eval z:=by dsimp [β_t];push_cast;ring
        _ = Q.eval z - (r : ℂ)*cexp (-(t : ℂ)*Complex.I):=by rw [h15];ring
    refine ⟨by rw [h5];exact (monic_X_pow n).add_of_left htail_deg',
      by rw [h5,add_comm,natDegree_add_eq_right_of_degree_lt htail_deg',natDegree_X_pow],
      fun y hy=>?_,h10⟩
    obtain ⟨z,h17,h19⟩:=h10 y hy;rw [h19,← h8];exact (D146 (by rw [h9];exact hr.2) (hQcv z h17)).2
  · rw [show (fun t : ℝ=>(P t).coeff m)=fun t : ℝ=>((1 - r^2 : ℝ) : ℂ)*((polyOf (a_r ((r : ℂ)*cexp ((t : ℂ)*Complex.I)))).coeff m*((ρ_r : ℝ)⁻¹ : ℂ)^m) - (if m=0 then starRingEnd ℂ ((r : ℂ)*cexp ((t : ℂ)*Complex.I)) else 0) from by ext t;rw [hP_eq t,coeff_sub,coeff_C_mul,D202,coeff_C]]
    have h16:Continuous (fun t : ℝ=>(r : ℂ)*cexp ((t : ℂ)*Complex.I)):=continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const));refine (continuous_const.mul (((D92 (by omega:2 ≤ n) m).continuous.comp (ha_cont.comp_continuous h16 hβ_mem_cb)).mul continuous_const)).sub ?_
    split_ifs <;> [exact Complex.continuous_conj.comp h16;exact continuous_const]
private lemma D209 {n : ℕ} (hn1:1 ≤ n) (P : ℝ → ℂ[X]) (hP_md:∀ t : ℝ,(P t).Monic ∧ (P t).natDegree=n) (hP_coeff_cont:∀ m : ℕ,Continuous (fun t : ℝ=>(P t).coeff m))
    {ρ_r ε : ℝ} (hρr_pos:0 < ρ_r) (hε : 0 < ε) :
    ∃ δ_unif > 0,∀ t ∈ Icc (0 : ℝ) (2*π),∀ q : ℂ[X],q.Monic → q.natDegree=n → (∀ m < n,‖q.coeff m - (P t).coeff m‖ < δ_unif) → |(lemniscateLength q).toReal - (lemniscateLength (P t)).toReal| < ρ_r*(ε / 4):=by
  have h0:0 < n:=by omega
  have hδ_t:∀ t : ℝ,∃ δ > 0,∀ q : ℂ[X],q.Monic → q.natDegree=n → (∀ m < n,‖q.coeff m - (P t).coeff m‖ < δ) → |(lemniscateLength q).toReal - (lemniscateLength (P t)).toReal| < ρ_r*(ε / 8):=fun t=>D61 hn1 (hP_md t).1 (hP_md t).2 (by positivity:0 < ρ_r*(ε / 8))
  have hη_t:∀ t:Icc (0 : ℝ) (2*π),∃ η > 0,∃ δ_h > 0,(∀ τ ∈ Metric.ball t.1 η,∀ m < n,‖(P τ).coeff m - (P t.1).coeff m‖ < δ_h / 2) ∧ (∀ q : ℂ[X],q.Monic → q.natDegree=n → (∀ m < n,‖q.coeff m - (P t.1).coeff m‖ < δ_h) → |(lemniscateLength q).toReal - (lemniscateLength (P t.1)).toReal| < ρ_r*(ε / 8)):=fun t=>by
    obtain ⟨δ_h,hδh_pos,hδh⟩:=hδ_t t.1
    choose η_m hηm_pos hηm using fun m:Fin n=>Metric.continuousAt_iff.mp (hP_coeff_cont m.1).continuousAt (δ_h / 2) (half_pos hδh_pos)
    let η : ℝ:=(Finset.univ:Finset (Fin n)).inf' ⟨⟨0,h0⟩,Finset.mem_univ _⟩ η_m
    refine ⟨η,(Finset.lt_inf'_iff _).mpr (fun m _=>hηm_pos m),δ_h,hδh_pos,fun τ hτ m hm=>by
        have h3:=hηm ⟨m,hm⟩ ((Metric.mem_ball.mp hτ).trans_le (Finset.inf'_le η_m (Finset.mem_univ (⟨m,hm⟩:Fin n))))
        simpa [Complex.dist_eq] using h3,hδh⟩
  obtain ⟨α,hα_pos,hα_cov⟩:=lebesgue_number_lemma_of_metric isCompact_Icc (fun (t:Icc (0 : ℝ) (2*π))=>Metric.isOpen_ball (x:=t.1) (ε:=(hη_t t).choose)) (fun t ht=>mem_iUnion.mpr ⟨(⟨t,ht⟩:Icc (0 : ℝ) (2*π)),Metric.mem_ball_self (hη_t ⟨t,ht⟩).choose_spec.1⟩);let h4 : ℕ:=Nat.ceil ((2*π) / α)+1;have h5:0 < h4:=Nat.succ_pos _
  choose t_cov htcov_sub using fun k:Fin h4=>hα_cov (D18 0 (2*π) h4 k) (D23 Real.two_pi_pos.le h5 k.2.le)
  let δ_cov:Fin h4 → ℝ:=fun k=>(hη_t (t_cov k)).choose_spec.2.choose;refine ⟨(Finset.univ:Finset (Fin h4)).inf' ⟨⟨0,h5⟩,Finset.mem_univ _⟩ δ_cov / 2,half_pos ((Finset.lt_inf'_iff _).mpr fun k _=>(hη_t (t_cov k)).choose_spec.2.choose_spec.1),fun t ht q hqm hqd hq_bd=>?_⟩
  have h6:(2*π - 0) / (h4 : ℝ) < α:=(div_lt_comm₀ (Nat.cast_pos.mpr h5) hα_pos).mpr
    (by have:=Nat.le_ceil ((2*π) / α);dsimp [h4];push_cast;rw [sub_zero];linarith)
  have h7:∃ k:Fin h4,t ∈ Icc (D18 0 (2*π) h4 k.1) (D18 0 (2*π) h4 (k.1+1)):=by
    let S_idx:Finset ℕ:=(Finset.range h4).filter fun j=>D18 0 (2*π) h4 j ≤ t
    have h8:0 ∈ S_idx:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h5,by rw [D19];exact ht.1⟩
    let k0 : ℕ:=S_idx.max' ⟨0,h8⟩;have hk0_mem:=Finset.mem_filter.mp (S_idx.max'_mem ⟨0,h8⟩);have h9:k0 < h4:=Finset.mem_range.mp hk0_mem.1;refine ⟨⟨k0,h9⟩,hk0_mem.2,?_⟩
    by_cases h10:k0+1=h4
    · rw [h10,D20 0 (2*π) h5];exact ht.2
    · by_contra! hgt;exact absurd (Finset.le_max' S_idx (k0+1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hgt.le⟩)) (by omega)
  obtain ⟨k,hk_icc⟩:=h7
  have h11:=htcov_sub k (by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hk_icc.1)]
    exact ((sub_le_sub_right hk_icc.2 _).trans_eq (D24 0 (2*π) h5)).trans_lt (by simpa using h6))
  have hs:=(hη_t (t_cov k)).choose_spec.2.choose_spec;have h12:=hs.2.1;have h13:=hs.2.2;have h1:=h13 (P t) (hP_md t).1 (hP_md t).2 (fun m hm=>(h12 t h11 m hm).trans (half_lt_self hs.1))
  have h2:=h13 q hqm hqd fun m hm=>by
    calc ‖q.coeff m - (P (t_cov k).1).coeff m‖
        ≤ ‖q.coeff m - (P t).coeff m‖+‖(P t).coeff m - (P (t_cov k).1).coeff m‖:=norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < δ_cov k / 2+δ_cov k / 2:=add_lt_add
          ((hq_bd m hm).trans_le (div_le_div_of_nonneg_right (Finset.inf'_le δ_cov (Finset.mem_univ k)) (by norm_num))) (h12 t h11 m hm)
      _ = δ_cov k:=by ring
  have h3:=abs_sub_le (lemniscateLength q).toReal (lemniscateLength (P (t_cov k).1)).toReal (lemniscateLength (P t)).toReal
  rw [abs_sub_comm (lemniscateLength (P (t_cov k).1)).toReal] at h3;linarith
private lemma D210 {n : ℕ} (hn1:1 ≤ n) (Q P_t : ℂ[X]) (hPm:P_t.Monic) (hPd:P_t.natDegree=n)
    {r s R ρ_r ρ_R ρ_R_root ε M_L' δ_ρ : ℝ} (hr:r ∈ Ioo (0 : ℝ) 1)
    (hR_gt1:1 < R) (hκ_gt1:1 < R^n) (hκ_lt_s:R^n < s) (hrκ : r*R^n < 1)
    (hρr_pos:0 < ρ_r) (hρR_gt1:1 < ρ_R) (hρR_def:ρ_R=R^n*(1 - r^2) / (1 - r^2*(R^n)^2)) (hρR_root_eq : ρ_R_root=ρ_R^(1 / (n : ℝ)))
    (hρ_close : ρ_R_root - 1 < δ_ρ) (hM_L'_pos:0 < M_L')
    (hδρ_def : δ_ρ=(ρ_r*(ε / 4)) / (M_L'+ρ_r*(ε / 4)+1)) (hPt_ub:(lemniscateLength P_t).toReal ≤ M_L')
    (hε : 0 < ε) (β_t c_R : ℂ) (hβ_norm:‖β_t‖=r)
    (hc_R_def:c_R=((((R^n)^2 - 1) / (1 - r^2*(R^n)^2) : ℝ) : ℂ)*starRingEnd ℂ β_t)
    (φ_Q Φ_t : ℂ → ℂ)
    (hφQ_an:∀ w,1 < ‖w‖ → AnalyticAt ℂ φ_Q w) (hφQ_bij:Set.BijOn φ_Q {w | 1 < ‖w‖} {z | 1 < ‖Q.eval z‖})
    (hφQ_eval:∀ w,1 < ‖w‖ → Q.eval (φ_Q w)=w^n)
    (hΦ_inj:InjOn Φ_t {z : ℂ | ‖Q.eval z‖ < s})
    (hΦ_eval:∀ z : ℂ,‖Q.eval z‖ < s → P_t.eval ((ρ_r : ℂ)*Φ_t z)=(Q.eval z - starRingEnd ℂ β_t) / (1 - β_t*Q.eval z))
    (hΦ_diff:∀ z ∈ {z : ℂ | 1 < ‖Q.eval z‖ ∧ ‖Q.eval z‖ < s},DifferentiableAt ℂ Φ_t z)
    (hΦ'_cont:ContinuousOn (fun θ=>deriv Φ_t (φ_Q (circleMap 0 R θ))) univ)
    (hP_tilde_close:|(lemniscateLength (D42 (P_t - C c_R) ρ_R_root)).toReal - (lemniscateLength P_t).toReal| < ρ_r*(ε / 4)) :
    ∫ θ in (0 : ℝ)..(2*π),‖deriv Φ_t (φ_Q (circleMap 0 R θ))‖*(R*‖deriv φ_Q (circleMap 0 R θ)‖) ≤ ρ_r⁻¹*(lemniscateLength P_t).toReal+ε / 2:=by
  have hn0:0 < n:=by omega
  have hR_pos:0 < R:=zero_lt_one.trans hR_gt1;have hρR_pos:0 < ρ_R:=zero_lt_one.trans hρR_gt1;have hρR_root_gt1:1 < ρ_R_root:=hρR_root_eq ▸ Real.one_lt_rpow hρR_gt1 (by positivity);have hρR_root_pos:0 < ρ_R_root:=zero_lt_one.trans hρR_root_gt1
  have hρR_pow : ρ_R_root^n=ρ_R:=(by rw [hρR_root_eq,← Real.rpow_natCast,← Real.rpow_mul hρR_pos.le,one_div_mul_cancel (Nat.cast_ne_zero.mpr hn0.ne'),Real.rpow_one]);let γ : ℝ → ℂ:=fun θ=>(ρ_r : ℂ)*Φ_t (φ_Q (circleMap 0 R θ));let γ' : ℝ → ℂ:=fun θ=>(ρ_r : ℂ)*deriv Φ_t (φ_Q (circleMap 0 R θ))*deriv φ_Q (circleMap 0 R θ)*(circleMap 0 R θ*Complex.I)
  have h0:∀ θ : ℝ,1 < ‖circleMap 0 R θ‖:=fun θ=>by simpa [circleMap_zero,abs_of_pos hR_pos] using hR_gt1
  have hφ_Uext:∀ θ : ℝ,1 < ‖Q.eval (φ_Q (circleMap 0 R θ))‖ ∧ ‖Q.eval (φ_Q (circleMap 0 R θ))‖ < s:=fun θ=>by
    rw [hφQ_eval _ (h0 θ),norm_pow,circleMap_zero,norm_mul,Complex.norm_real,Real.norm_of_nonneg hR_pos.le,Complex.norm_exp_ofReal_mul_I,mul_one];exact ⟨hκ_gt1,hκ_lt_s⟩
  have hγ_deriv:∀ θ : ℝ,HasDerivAt γ (γ' θ) θ:=fun θ=>by
    have h3:HasDerivAt (circleMap 0 R) (circleMap 0 R θ*Complex.I) θ:=hasDerivAt_circleMap 0 R θ;have hcomp_c:=(hΦ_diff _ (hφ_Uext θ)).hasDerivAt.comp (circleMap 0 R θ) (hφQ_an (circleMap 0 R θ) (h0 θ)).differentiableAt.hasDerivAt;exact ((hcomp_c.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ h3).const_mul (ρ_r : ℂ) |>.congr_deriv (by dsimp [γ,γ'];ring)
  have hc_cm:Continuous (fun θ : ℝ=>circleMap 0 R θ):=continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))
  have hγ'_cont:Continuous γ':=((continuous_const.mul (continuousOn_univ.mp hΦ'_cont)).mul
      (continuous_iff_continuousAt.mpr fun θ=>(hφQ_an (circleMap 0 R θ) (h0 θ)).deriv.continuousAt.comp hc_cm.continuousAt)).mul
      (hc_cm.mul continuous_const)
  have hγ_inj:∀ S:Set ℝ,(∀ θ₁ ∈ S,∀ θ₂ ∈ S,|θ₁ - θ₂| < 2*π) → InjOn γ S:=fun S hS θ₁ hθ₁ θ₂ hθ₂ heq =>
    eq_of_circleMap_eq hR_pos.ne' (hS θ₁ hθ₁ θ₂ hθ₂) (hφQ_bij.injOn (h0 θ₁) (h0 θ₂) (hΦ_inj (hφ_Uext θ₁).2 (hφ_Uext θ₂).2 (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hρr_pos.ne') heq)))
  have hγ_inj_half:∀ a b : ℝ,b - a < 2*π → InjOn γ (Icc a b):=fun a b hba =>
    hγ_inj _ fun θ₁ h1 θ₂ h2=>abs_lt.mpr ⟨by linarith [h1.1,h2.2],by linarith [h1.2,h2.1]⟩
  have hγ_inj_Ico:InjOn γ (Ico 0 (2*π)):=hγ_inj _ fun θ₁ h1 θ₂ h2=>abs_lt.mpr ⟨by linarith [h1.1,h2.2],by linarith [h1.2,h2.1]⟩
  have hnorm_γ':∀ θ : ℝ,‖γ' θ‖=ρ_r*(‖deriv Φ_t (φ_Q (circleMap 0 R θ))‖*(R*‖deriv φ_Q (circleMap 0 R θ)‖)):=fun θ=>by
    dsimp [γ'];rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hρr_pos.le,norm_mul,Complex.norm_I,mul_one,circleMap_zero,norm_mul,Complex.norm_real,Real.norm_of_nonneg hR_pos.le,Complex.norm_exp_ofReal_mul_I,mul_one];ring
  have h4:=D207 Real.pi_pos.le (hγ_inj_half 0 π (by linarith [Real.pi_pos])) (fun θ _=>hγ_deriv θ) hγ'_cont.continuousOn;have h5:=D207 (by linarith [Real.pi_pos]) (hγ_inj_half π (2*π) (by linarith [Real.pi_pos])) (fun θ _=>hγ_deriv θ) hγ'_cont.continuousOn
  have h6:Disjoint (γ '' Ico 0 π) (γ '' Ico π (2*π)):=Set.disjoint_iff.mpr fun y hy=>
    by obtain ⟨⟨θ₁,h1,h1y⟩,⟨θ₂,h2,h2y⟩⟩:=hy;have heq:=h2y.trans h1y.symm;exfalso;linarith [h1.2,h2.1,hγ_inj_Ico ⟨h1.1,h1.2.trans (by linarith [Real.pi_pos])⟩ ⟨Real.pi_pos.le.trans h2.1,h2.2⟩ heq.symm]
  have h7:MeasurableSet (γ '' Ico 0 π):=by
    have h8 : γ '' Ico 0 π=(γ '' Icc 0 π) \ {γ π}:=by
      ext y;simp only [mem_image,mem_Ico,mem_diff,mem_Icc,mem_singleton_iff];constructor
      · rintro ⟨θ,⟨h1,h2⟩,rfl⟩;exact ⟨⟨θ,⟨h1,h2.le⟩,rfl⟩,fun heq=>by linarith [hγ_inj_half 0 π (by linarith [Real.pi_pos]) ⟨h1,h2.le⟩ (right_mem_Icc.mpr Real.pi_pos.le) heq]⟩
      · rintro ⟨⟨θ,⟨h1,h2⟩,rfl⟩,hne⟩;exact ⟨θ,⟨h1,lt_of_le_of_ne h2 fun heq=>hne (by rw [heq])⟩,rfl⟩
    rw [h8];exact (isCompact_Icc.image_of_continuousOn fun θ _=>(hγ_deriv θ).continuousAt.continuousWithinAt).isClosed.measurableSet.diff (measurableSet_singleton _)
  let h9:Set ℂ:={y : ℂ | ‖P_t.eval y - c_R‖=ρ_R}
  have hlen_union:ENNReal.ofReal (∫ θ in (0 : ℝ)..(2*π),‖γ' θ‖) ≤ (μH[1]:Measure ℂ) h9:=by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hγ'_cont.norm.intervalIntegrable 0 π) (hγ'_cont.norm.intervalIntegrable π (2*π)),ENNReal.ofReal_add (intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _=>norm_nonneg _) (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _=>norm_nonneg _),← h4,← h5,← measure_union' h6 h7];refine measure_mono ?_;rintro y (⟨θ,_,rfl⟩ | ⟨θ,_,rfl⟩) <;>
    · rw [mem_setOf_eq,hΦ_eval _ (hφ_Uext θ).2,hc_R_def]
      exact (D203 hκ_gt1 hr.1 hrκ hβ_norm (w:=Q.eval (φ_Q (circleMap 0 R θ))) (by rw [hφQ_eval _ (h0 θ),norm_pow,circleMap_zero,norm_mul,Complex.norm_real,Real.norm_of_nonneg hR_pos.le,Complex.norm_exp_ofReal_mul_I,mul_one])).2.trans hρR_def.symm
  let P_tilde:=D42 (P_t - C c_R) ρ_R_root;have ⟨hPc_monic,hPc_nd⟩:=D204 hn0 hPm hPd c_R;have hPtilde_props:=D43 hn1 hPc_monic hPc_nd hρR_root_gt1.le;have htoReal_le:=ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (D50 hn1 hPtilde_props.1 hPtilde_props.2.1)) (hlen_union.trans_eq (by simpa [h9,hρR_pow] using (D206 hn1 hPm hPd hρR_root_gt1.le c_R).2))
  rw [ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _=>norm_nonneg _),ENNReal.toReal_mul,ENNReal.toReal_ofReal hρR_root_pos.le,show ∫ θ in (0 : ℝ)..(2*π),‖γ' θ‖=ρ_r*∫ θ in (0 : ℝ)..(2*π),‖deriv Φ_t (φ_Q (circleMap 0 R θ))‖*(R*‖deriv φ_Q (circleMap 0 R θ)‖)
      from by simp_rw [hnorm_γ',intervalIntegral.integral_const_mul]] at htoReal_le
  have h10:(lemniscateLength P_tilde).toReal ≤ (lemniscateLength P_t).toReal+ρ_r*(ε / 4):=by linarith [abs_lt.mp hP_tilde_close]
  have h11 : ρ_R_root*(lemniscateLength P_tilde).toReal ≤ (lemniscateLength P_t).toReal+ρ_r*(ε / 2):=by
    have h1:(ρ_R_root - 1)*(lemniscateLength P_tilde).toReal ≤ ρ_r*(ε / 4):=(mul_le_mul hρ_close.le (show (lemniscateLength P_tilde).toReal ≤ M_L'+ρ_r*(ε / 4)+1 by linarith) ENNReal.toReal_nonneg (by rw [hδρ_def];positivity)).trans_eq
        (by rw [hδρ_def];field_simp [(by positivity:M_L'+ρ_r*(ε / 4)+1 ≠ 0)])
    nlinarith
  have hdiv_r:=mul_le_mul_of_nonneg_left (htoReal_le.trans h11) (inv_nonneg.mpr hρr_pos.le);rw [← mul_assoc,inv_mul_cancel₀ hρr_pos.ne',one_mul] at hdiv_r;exact hdiv_r.trans_eq (by rw [mul_add,← mul_assoc,inv_mul_cancel₀ hρr_pos.ne',one_mul])
set_option maxHeartbeats 1600000 in
private lemma D211 {n : ℕ} (hn:3 ≤ n) (Q : ℂ[X]) (hQm:Q.Monic) (hQd:Q.natDegree=n) (hQc:Q.coeff (n - 1)=0) (hQcv:∀ z : ℂ,Q.derivative.IsRoot z → ‖Q.eval z‖ ≤ 1)
    {r R₀ s ρ_r : ℝ} (hr:r ∈ Ioo (0 : ℝ) 1) (hR₀_pos:0 < R₀) (hr_lt_R₀:r < R₀) (hs_gt1:1 < s) (hRs:R₀*s < 1)
    (hρr_pos:0 < ρ_r) (hρr_pow : ρ_r^n=1 - r^2)
    (Φ_r : ℂ → ℂ → ℂ) (A_poly : ℕ → ℂ[X]) (P : ℝ → ℂ[X])
    (hP_props:∀ t : ℝ,(P t).Monic ∧ (P t).natDegree=n)
    (hP_coeff_cont:∀ m : ℕ,Continuous (fun t : ℝ=>(P t).coeff m))
    (hlen_P_cont:Continuous (fun t : ℝ=>(lemniscateLength (P t)).toReal))
    (hP_eval_eq:∀ t : ℝ,∀ z : ℂ,‖Q.eval z‖ < s → (P t).eval ((ρ_r : ℂ)*Φ_r ((r : ℂ)*cexp ((t : ℂ)*Complex.I)) z)=(Q.eval z - starRingEnd ℂ ((r : ℂ)*cexp ((t : ℂ)*Complex.I))) / (1 - ((r : ℂ)*cexp ((t : ℂ)*Complex.I))*Q.eval z))
    (hΦ_inj:∀ β ∈ closedBall (0 : ℂ) R₀,InjOn (Φ_r β) {z : ℂ | ‖Q.eval z‖ < s})
    (hΦ_diff:∀ β ∈ ball (0 : ℂ) R₀,∀ z : ℂ,1 < ‖Q.eval z‖ → ‖Q.eval z‖ < s → DifferentiableAt ℂ (Φ_r β) z)
    (hderiv_Phi_cont:ContinuousOn (fun p : ℂ × ℂ=>deriv (Φ_r p.1) p.2) (ball (0 : ℂ) R₀ ×ˢ {z : ℂ | 1 < ‖Q.eval z‖ ∧ ‖Q.eval z‖ < s}))
    (hA_deg_lead:∀ k : ℕ,(A_poly k).natDegree ≤ n*k)
    (term_a : ℕ → ℝ) (hterm_coeff_eq:∀ j : ℕ,‖(A_poly j).coeff (n*j)‖^2=term_a j)
    (hA0_eq1:A_poly 0=1)
    (hparseval_z:∀ z : ℂ,1 < ‖Q.eval z‖ → ‖Q.eval z‖ < s → HasSum (fun k : ℕ=>‖(A_poly k).eval z‖^2*(r^2)^k) ((2*π)⁻¹*∫ t in (0 : ℝ)..(2*π),‖deriv (Φ_r ((r : ℂ)*cexp ((t : ℂ)*Complex.I))) z‖))
    (K : ℕ) :
    (lemniscateLength Q).toReal+2*π*(∑ k ∈ Finset.Ico 1 (K+1),term_a k*(r^2)^k) ≤ (1 - r^2)^(-(1 / (n : ℝ)))*((1 / (2*π))*∫ t in Ioo 0 (2*π),(lemniscateLength (P t)).toReal):=by
  have hn0:0 < n:=by omega
  have h0:1 ≤ n:=by omega
  have h1r2_pos:0 < 1 - r^2:=by nlinarith [hr.1,hr.2]
  let β_fn : ℝ → ℂ:=fun t=>(r : ℂ)*cexp ((t : ℂ)*Complex.I);have hβ_cont:Continuous β_fn:=continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
  have h3:∀ t : ℝ,β_fn t ∈ ball (0 : ℂ) R₀:=fun t=>by
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.1.le,Complex.norm_exp_ofReal_mul_I,mul_one];exact hr_lt_R₀
  refine le_of_forall_pos_le_add fun ε hε=>?_;obtain ⟨φ_Q,G_Q,hφQ_an,hφQ_bij,hφQ_eval,h49,h50,h51,hφQ_inf⟩:=D12 hn0 hQm hQd hQc hQcv;obtain ⟨g_Q,h52,h53,h54⟩:=D17 hn0 hφQ_an hφQ_eval h49 h50 h51 hφQ_inf;obtain ⟨δ_unif,hδ_unif_pos,h55⟩:=D209 h0 P hP_props hP_coeff_cont hρr_pos hε
  choose M_m hM_m using fun m:Fin n=>isCompact_Icc.exists_bound_of_continuousOn (hP_coeff_cont m).continuousOn
  let M_P : ℝ:=max 1 ((Finset.univ:Finset (Fin n)).sup' ⟨⟨0,hn0⟩,Finset.mem_univ _⟩ M_m)
  have h4:∀ t ∈ Icc (0 : ℝ) (2*π),∀ m < n,‖(P t).coeff m‖ ≤ M_P:=fun t ht m hm =>
    (hM_m ⟨m,hm⟩ t ht).trans ((Finset.le_sup' M_m (Finset.mem_univ ⟨m,hm⟩)).trans (le_max_right _ _))
  obtain ⟨M_L,h56⟩:=isCompact_Icc.exists_bound_of_continuousOn hlen_P_cont.continuousOn
  let M_L' : ℝ:=max 1 M_L;have h5:0 < M_L':=by positivity
  obtain ⟨δ_Q,hδQ_pos,h57⟩:=D61 h0 hQm hQd (half_pos hε);let M_Q : ℝ:=max 1 ((Finset.univ:Finset (Fin n)).sup' ⟨⟨0,hn0⟩,Finset.mem_univ _⟩ fun m:Fin n=>‖Q.coeff m‖)
  have h6:∀ m < n,‖Q.coeff m‖ ≤ M_Q:=fun m hm =>
    (Finset.le_sup' (fun m:Fin n=>‖Q.coeff m‖) (Finset.mem_univ ⟨m,hm⟩)).trans (le_max_right _ _)
  let ρ_R_fn : ℝ → ℝ:=fun R=>(R^n)*(1 - r^2) / (1 - r^2*(R^n)^2);let ρ_R_root_fn : ℝ → ℝ:=fun R=>(ρ_R_fn R)^(1 / (n : ℝ));let h7 : ℝ → ℝ → ℂ:=fun R t=>((((R^n)^2 - 1) / (1 - r^2*(R^n)^2) : ℝ) : ℂ)*starRingEnd ℂ (β_fn t);have htend_κ : Tendsto (fun R : ℝ=>R^n) (𝓝[>] (1 : ℝ)) (𝓝 1):=(((continuous_pow n).tendsto' (1 : ℝ) 1 (one_pow n)).mono_left nhdsWithin_le_nhds)
  have htend_ρR:Tendsto ρ_R_fn (𝓝[>] (1 : ℝ)) (𝓝 1):=(by have h:=(htend_κ.mul_const (1 - r^2)).div ((tendsto_const_nhds (x:=(1 : ℝ))).sub ((tendsto_const_nhds (x:=r^2)).mul (htend_κ.pow 2))) (by simpa using h1r2_pos.ne');have e:(1 : ℝ)*(1 - r^2) / (1 - r^2*1^2)=1:=(by simp [h1r2_pos.ne']);rw [e] at h;exact h);have htend_ρR_root:Tendsto ρ_R_root_fn (𝓝[>] (1 : ℝ)) (𝓝 1):=(by have h:=(Real.continuousAt_rpow_const (1 : ℝ) (1 / (n : ℝ)) (Or.inl one_ne_zero)).tendsto.comp htend_ρR;rw [Real.one_rpow] at h;exact h)
  have hev_s:∀ᶠ R in 𝓝[>] (1 : ℝ),1 < R ∧ R < s^(1 / (n : ℝ)):=(eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ hR=>hR)).and (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (Real.one_lt_rpow hs_gt1 (by positivity))))
  have hev_ρ_gt1:∀ᶠ R in 𝓝[>] (1 : ℝ),1 < ρ_R_fn R:=hev_s.mono fun R ⟨hR1,hRs_lt⟩=>by
    have hκ : 1 < R^n:=one_lt_pow₀ hR1 hn0.ne'
    have hκ_lt:R^n < s:=(pow_lt_pow_left₀ hRs_lt (by positivity) hn0.ne').trans_eq
      (by rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity),one_div_mul_cancel (Nat.cast_ne_zero.mpr hn0.ne'),Real.rpow_one])
    have hrκ : r*R^n < 1:=(mul_lt_mul hr_lt_R₀ hκ_lt.le (zero_lt_one.trans hκ) hR₀_pos.le).trans hRs
    have h8:0 < 1 - r^2*(R^n)^2:=by nlinarith [mul_pos hr.1 (zero_lt_one.trans hκ)]
    dsimp [ρ_R_fn];rw [one_lt_div h8];nlinarith [mul_pos (sub_pos.mpr hκ) (add_pos one_pos (mul_pos (pow_pos hr.1 2) (zero_lt_one.trans hκ)))]
  have hev_Q:∀ᶠ R in 𝓝[>] (1 : ℝ),∀ m < n,‖(D42 Q R).coeff m - Q.coeff m‖ < δ_Q:=by
    have h9:∀ m:Fin n,∀ᶠ R in 𝓝[>] (1 : ℝ),|R⁻¹^(n - (m : ℕ)) - 1| * M_Q < δ_Q:=fun m=>by
      have ht:Tendsto (fun R : ℝ=>|R⁻¹^(n - (m : ℕ)) - 1| * M_Q) (𝓝[>] (1 : ℝ)) (𝓝 0):=(by have h0:Tendsto (fun R : ℝ=>R) (𝓝[>] (1 : ℝ)) (𝓝 1):=tendsto_nhdsWithin_of_tendsto_nhds tendsto_id;simpa using (((h0.inv₀ one_ne_zero).pow (n - (m : ℕ))).sub_const 1).abs.mul_const M_Q)
      exact (Metric.tendsto_nhds.mp ht δ_Q hδQ_pos).mono fun R hR=>by
        rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (abs_nonneg _) (zero_le_one.trans (le_max_left 1 _)))] at hR;exact hR
    filter_upwards [Filter.eventually_all.mpr h9,eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ hR=>hR)] with R hm hR1 m hm_lt
    have h10:=D205 hn0 hm_lt hQm hQd (zero_lt_one.trans hR1) 0;simp only [C_0,sub_zero,ite_self] at h10;rw [h10,← mul_sub_one,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs];exact (mul_le_mul_of_nonneg_right (h6 m hm_lt) (abs_nonneg _)).trans_lt (by rw [mul_comm];exact hm ⟨m,hm_lt⟩)
  have hev_P_coeff:∀ᶠ R in 𝓝[>] (1 : ℝ),∀ t ∈ Icc (0 : ℝ) (2*π),∀ m < n,‖(D42 (P t - C (h7 R t)) (ρ_R_root_fn R)).coeff m - (P t).coeff m‖ < δ_unif:=by
    have h11:∀ m:Fin n,∀ᶠ R in 𝓝[>] (1 : ℝ),|(ρ_R_root_fn R)⁻¹^(n - (m : ℕ)) - 1| * M_P+|(ρ_R_fn R)⁻¹| * (r*|((R^n)^2 - 1)| / |1 - r^2*(R^n)^2|) < δ_unif:=fun m=>by
      have ht1:Tendsto (fun R : ℝ=>|(ρ_R_root_fn R)⁻¹^(n - (m : ℕ)) - 1| * M_P) (𝓝[>] (1 : ℝ)) (𝓝 0):=(by simpa using (((htend_ρR_root.inv₀ one_ne_zero).pow (n - (m : ℕ))).sub_const 1).abs.mul_const M_P)
      have ht2:Tendsto (fun R : ℝ=>|(ρ_R_fn R)⁻¹| * (r*|((R^n)^2 - 1)| / |1 - r^2*(R^n)^2|)) (𝓝[>] (1 : ℝ)) (𝓝 0):=by
        have a1:Tendsto (fun R : ℝ=>|(ρ_R_fn R)⁻¹|) (𝓝[>] (1 : ℝ)) (𝓝 1):=by simpa using (htend_ρR.inv₀ one_ne_zero).abs
        have a2:Tendsto (fun R : ℝ=>r*|(R^n)^2 - 1|) (𝓝[>] (1 : ℝ)) (𝓝 0):=by simpa using ((htend_κ.pow 2).sub_const 1).abs.const_mul r
        have a3:Tendsto (fun R : ℝ=>|1 - r^2*(R^n)^2|) (𝓝[>] (1 : ℝ)) (𝓝 |1 - r^2|):=by simpa using (((htend_κ.pow 2).const_mul (r^2)).const_sub 1).abs
        simpa using a1.mul (a2.div a3 (abs_pos.mpr h1r2_pos.ne').ne')
      exact (Metric.tendsto_nhds.mp (by simpa only [add_zero] using ht1.add ht2) δ_unif hδ_unif_pos).mono fun R hR=>by
        rw [Real.dist_eq,sub_zero,abs_of_nonneg (add_nonneg (mul_nonneg (abs_nonneg _) (zero_le_one.trans (le_max_left _ _))) (mul_nonneg (abs_nonneg _) (div_nonneg (mul_nonneg hr.1.le (abs_nonneg _)) (abs_nonneg _))))] at hR;exact hR
    filter_upwards [Filter.eventually_all.mpr h11,hev_ρ_gt1] with R hm hρR_gt1 t ht m hm_lt
    have hρR_pos:0 < ρ_R_fn R:=zero_lt_one.trans hρR_gt1;have hρR_root_pos:0 < ρ_R_root_fn R:=Real.rpow_pos_of_pos hρR_pos _;have hρR_root_pow:(ρ_R_root_fn R)^n=ρ_R_fn R:=(by dsimp [ρ_R_root_fn];rw [← Real.rpow_natCast,← Real.rpow_mul hρR_pos.le,one_div_mul_cancel (Nat.cast_ne_zero.mpr hn0.ne'),Real.rpow_one])
    rw [D205 hn0 hm_lt (hP_props t).1 (hP_props t).2 hρR_root_pos (h7 R t)];have h13:((P t).coeff m - (if m=0 then h7 R t else 0))*(((ρ_R_root_fn R)⁻¹^(n - m) : ℝ) : ℂ) - (P t).coeff m=(P t).coeff m*(((ρ_R_root_fn R)⁻¹^(n - m) - 1 : ℝ) : ℂ) - (if m=0 then h7 R t*(((ρ_R_root_fn R)⁻¹^(n - m) : ℝ) : ℂ) else 0):=(by split_ifs <;> push_cast <;> ring)
    have h14:‖if m=0 then h7 R t*(((ρ_R_root_fn R)⁻¹^(n - m) : ℝ) : ℂ) else 0‖ ≤ |(ρ_R_fn R)⁻¹| * (r*|((R^n)^2 - 1)| / |1 - r^2*(R^n)^2|):=by
      split_ifs with hm0
      · subst hm0;rw [Nat.sub_zero,norm_mul,Complex.norm_real,inv_pow,hρR_root_pow]
        dsimp [h7];rw [norm_mul,Complex.norm_real,Complex.norm_conj,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.1.le,Complex.norm_exp_ofReal_mul_I,mul_one,Real.norm_eq_abs,abs_div];exact le_of_eq (by ring)
      · rw [norm_zero];exact mul_nonneg (abs_nonneg _) (div_nonneg (mul_nonneg hr.1.le (abs_nonneg _)) (abs_nonneg _))
    have h15:‖(P t).coeff m*(((ρ_R_root_fn R)⁻¹^(n - m) - 1 : ℝ) : ℂ)‖ ≤ |(ρ_R_root_fn R)⁻¹^(n - m) - 1| * M_P:=(by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm];exact mul_le_mul_of_nonneg_left (h4 t ht m hm_lt) (abs_nonneg _));rw [h13];exact (norm_sub_le _ _).trans_lt ((add_le_add h15 h14).trans_lt (hm ⟨m,hm_lt⟩))
  let δ_ρ : ℝ:=(ρ_r*(ε / 4)) / (M_L'+ρ_r*(ε / 4)+1)
  have hev_ρ_close:∀ᶠ R in 𝓝[>] (1 : ℝ),ρ_R_root_fn R - 1 < δ_ρ:=(Metric.tendsto_nhds.mp (show Tendsto (fun R=>ρ_R_root_fn R - 1) (𝓝[>] (1 : ℝ)) (𝓝 0) by simpa using htend_ρR_root.sub_const 1) δ_ρ (by dsimp [δ_ρ];positivity)).mono fun R hR=>by
      rw [Real.dist_eq,sub_zero] at hR;exact (le_abs_self _).trans_lt hR
  obtain ⟨R,⟨hR_gt1,h58⟩,hρR_gt1,hQ_near,hP_near,hρ_close⟩:=(hev_s.and (hev_ρ_gt1.and (hev_Q.and (hev_P_coeff.and hev_ρ_close)))).exists;have hR_pos:0 < R:=zero_lt_one.trans hR_gt1;let κ : ℝ:=R^n;have hκ_gt1:1 < κ:=one_lt_pow₀ hR_gt1 hn0.ne'
  have hκ_lt_s : κ < s:=(pow_lt_pow_left₀ h58 (by positivity) hn0.ne').trans_eq
    (by rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity),one_div_mul_cancel (Nat.cast_ne_zero.mpr hn0.ne'),Real.rpow_one])
  have hrκ : r*κ < 1:=(mul_lt_mul hr_lt_R₀ hκ_lt_s.le (zero_lt_one.trans hκ_gt1) hR₀_pos.le).trans hRs;let S_Q:Set ℂ:={z : ℂ | ‖Q.eval z‖=κ}
  have h16:∀ z ∈ S_Q,1 < ‖Q.eval z‖ ∧ ‖Q.eval z‖ < s:=fun z hz=>by rw [mem_setOf_eq] at hz;rw [hz];exact ⟨hκ_gt1,hκ_lt_s⟩
  have h17:MeasurableSet S_Q:=(isClosed_eq Q.continuous.norm continuous_const).measurableSet;have hQR_props:=D43 h0 hQm hQd hR_gt1.le;have h18:(μH[1]:Measure ℂ) S_Q=ENNReal.ofReal R*lemniscateLength (D42 Q R):=(by simpa [S_Q] using (D206 h0 hQm hQd hR_gt1.le 0).2)
  have h19:(μH[1]:Measure ℂ) S_Q ≠ ⊤:=h18 ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (D50 h0 hQR_props.1 hQR_props.2.1)
  have h20:(lemniscateLength Q).toReal - ε / 2 ≤ ((μH[1]:Measure ℂ) S_Q).toReal:=by
    have h1:=h57 (D42 Q R) hQR_props.1 hQR_props.2.1 hQ_near;rw [h18,ENNReal.toReal_mul,ENNReal.toReal_ofReal hR_pos.le]
    exact (by linarith [abs_lt.mp h1]:(lemniscateLength Q).toReal - ε / 2 ≤ (lemniscateLength (D42 Q R)).toReal).trans
      (le_mul_of_one_le_left ENNReal.toReal_nonneg hR_gt1.le)
  have hSQ_cpt:IsCompact S_Q:=isCompact_iff_isClosed_bounded.mpr ⟨isClosed_eq Q.continuous.norm continuous_const,by
    let h21 : ℝ:=∑ m ∈ Finset.range n,‖Q.coeff m‖;let h22 : ℝ:=max 1 (2*(h21+κ+1));refine isBounded_iff_forall_norm_le.mpr ⟨h22,fun z hz=>?_⟩
    by_contra! hgt;have hz1:1 ≤ ‖z‖:=(le_max_left _ _).trans hgt.le
    have h24:‖Q.eval z / z^n - 1‖ < 1 / 2:=(D1 h0 hQm hQd hz1).trans_lt (by
      rw [div_lt_iff₀ (by linarith),mul_comm];have:=le_max_right (1 : ℝ) (2*(h21+κ+1));nlinarith [show (0 : ℝ) ≤ h21 by positivity])
    have h25:1 / 2 < ‖Q.eval z / z^n‖:=by have:=norm_sub_norm_le 1 (Q.eval z / z^n);rw [norm_one,norm_sub_rev] at this;linarith
    rw [mem_setOf_eq] at hz;have h26:h22 ≤ ‖z‖^n:=hgt.le.trans ((pow_one _).symm.le.trans (pow_le_pow_right₀ hz1 h0));rw [norm_div,norm_pow,hz,lt_div_iff₀ (pow_pos (by linarith) n)] at h25
    nlinarith [le_max_right (1 : ℝ) (2*(h21+κ+1)),show (0 : ℝ) ≤ h21 by positivity]⟩
  haveI:IsFiniteMeasure ((μH[1]:Measure ℂ).restrict S_Q):=⟨by rw [Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr h19⟩
  have h27:∀ f : ℂ → ℝ,ContinuousOn f S_Q → IntegrableOn f S_Q (μH[1]:Measure ℂ):=fun f hf=>by
    obtain ⟨M_f,h59⟩:=hSQ_cpt.exists_bound_of_continuousOn hf;refine (integrable_const M_f).mono' (hf.aestronglyMeasurable h17) ?_
    rw [ae_restrict_iff' h17];exact Eventually.of_forall fun z hz=>by simpa [Real.norm_eq_abs] using h59 z hz
  let g_z : ℂ → ℝ:=fun z=>(2*π)⁻¹*∫ t in (0 : ℝ)..(2*π),‖deriv (Φ_r (β_fn t)) z‖;have hU_ext_open:IsOpen {z : ℂ | 1 < ‖Q.eval z‖ ∧ ‖Q.eval z‖ < s}:=isOpen_Ioo.preimage Q.continuous.norm
  have hgz_cont_U:ContinuousOn g_z {z : ℂ | 1 < ‖Q.eval z‖ ∧ ‖Q.eval z‖ < s}:=by
    rw [Metric.continuousOn_iff];intro z₀ hz₀ ε_g hε_g;obtain ⟨δ₀,hδ₀_pos,hδ₀_sub⟩:=Metric.isOpen_iff.mp hU_ext_open z₀ hz₀;let δ₁ : ℝ:=δ₀ / 2;have hδ₁_pos:0 < δ₁:=half_pos hδ₀_pos
    have h28:ContinuousOn (fun p : ℝ × ℂ=>‖deriv (Φ_r (β_fn p.1)) p.2‖) (Icc (0 : ℝ) (2*π) ×ˢ closedBall z₀ δ₁):=(hderiv_Phi_cont.comp ((hβ_cont.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun ⟨t,z⟩ hp=>⟨h3 t,hδ₀_sub (mem_ball.mpr ((mem_closedBall.mp hp.2).trans_lt (half_lt_self hδ₀_pos)))⟩).norm
    obtain ⟨δ₂,hδ₂_pos,hδ₂⟩:=Metric.continuousOn_iff.mp (D201 (F:=fun t z=>‖deriv (Φ_r (β_fn t)) z‖) (isCompact_closedBall z₀ δ₁) h28)
      z₀ (mem_closedBall_self hδ₁_pos.le) (ε_g*(2*π)) (mul_pos hε_g Real.two_pi_pos)
    refine ⟨min δ₁ δ₂,lt_min hδ₁_pos hδ₂_pos,fun z _ hdist=>?_⟩;have h2:=hδ₂ z (mem_closedBall.mpr (hdist.le.trans (min_le_left _ _))) (hdist.trans_le (min_le_right _ _));dsimp [g_z];rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_nonneg (by positivity)];rw [Real.dist_eq] at h2;exact (mul_lt_mul_of_pos_left h2 (by positivity)).trans_eq (by field_simp [Real.two_pi_pos.ne'])
  have hparseval_SQ:(lemniscateLength Q).toReal - ε / 2+2*π*(∑ k ∈ Finset.Ico 1 (K+1),term_a k*(r^2)^k) ≤ ∫ z in S_Q,g_z z ∂(μH[1]:Measure ℂ):=by
    have h29:((μH[1]:Measure ℂ) S_Q).toReal=∫ z in S_Q,(‖(A_poly 0).eval z‖^2*(r^2)^0) ∂(μH[1]:Measure ℂ):=(by simp [hA0_eq1,setIntegral_const,Measure.real_def])
    have h30:∀ k ∈ Finset.Ico 1 (K+1),2*π*term_a k*(r^2)^k ≤ ∫ z in S_Q,(‖(A_poly k).eval z‖^2*(r^2)^k) ∂(μH[1]:Measure ℂ):=fun k _=>by
      have hparse:=D46 hn0 hQm hQd hQc (fun z hz=>hQcv z hz)
        hφQ_an hφQ_bij hφQ_eval h49 h50 hφQ_inf h52 h53 h54 hR_gt1 (A_poly k) (n*k) (hA_deg_lead k)
      rw [hterm_coeff_eq k] at hparse;rw [MeasureTheory.integral_mul_const];exact mul_le_mul_of_nonneg_right hparse (by positivity)
    have h31:((μH[1]:Measure ℂ) S_Q).toReal+2*π*(∑ k ∈ Finset.Ico 1 (K+1),term_a k*(r^2)^k) ≤ ∑ k ∈ Finset.range (K+1),∫ z in S_Q,(‖(A_poly k).eval z‖^2*(r^2)^k) ∂(μH[1]:Measure ℂ):=by
      rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos K),← h29,Finset.mul_sum]
      exact add_le_add le_rfl (Finset.sum_le_sum fun k hk=>by linarith [h30 k hk])
    have h32:∀ k ∈ Finset.range (K+1),IntegrableOn (fun z=>‖(A_poly k).eval z‖^2*(r^2)^k) S_Q (μH[1]:Measure ℂ):=fun k _=>h27 _ (((A_poly k).continuous.norm.pow 2).mul continuous_const).continuousOn
    have h33:=setIntegral_mono_on (MeasureTheory.integrable_finset_sum _ h32) (h27 g_z (hgz_cont_U.mono h16)) h17
      fun z hz=>by
        have hhs:=hparseval_z z (h16 z hz).1 (h16 z hz).2
        exact (hhs.summable.sum_le_tsum (Finset.range (K+1)) (fun _ _=>by positivity)).trans_eq hhs.tsum_eq
    linarith [h20,h31,(integral_finset_sum _ h32).symm,h33]
  let u₁ : ℝ:=(1+κ) / 2;let u₂ : ℝ:=(κ+s) / 2;let ψ : ℝ → ℝ:=fun u=>max 0 (min 1 (min ((u - u₁) / (κ - u₁)) ((u₂ - u) / (u₂ - κ))));let h34 : ℂ → ℝ:=fun z=>if 1 < ‖Q.eval z‖ ∧ ‖Q.eval z‖ < s then ψ ‖Q.eval z‖*g_z z else 0
  have hψ_cont:Continuous ψ:=continuous_const.max (continuous_const.min
    (((continuous_id.sub continuous_const).div_const _).min ((continuous_const.sub continuous_id).div_const _)))
  have h35:Continuous h34:=by
    have hw_on_U:ContinuousOn h34 {z : ℂ | 1 < ‖Q.eval z‖ ∧ ‖Q.eval z‖ < s}:=((hψ_cont.comp Q.continuous.norm).continuousOn.mul hgz_cont_U).congr fun z hz=>by dsimp only [h34];rw [if_pos (show 1 < ‖Q.eval z‖ ∧ ‖Q.eval z‖ < s from hz)];try rfl
    have hw_on_V:ContinuousOn h34 {z : ℂ | ‖Q.eval z‖ < u₁ ∨ u₂ < ‖Q.eval z‖}:=continuousOn_const.congr fun z hz=>by
      have hψ0 : ψ ‖Q.eval z‖=0:=by
        dsimp [ψ];rcases hz with hlt | hgt
        · exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by dsimp [u₁];linarith))))
        · exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by dsimp [u₂];linarith))))
      dsimp [h34];split_ifs <;> [rw [hψ0,zero_mul];rfl]
    rw [continuous_iff_continuousAt];intro z
    by_cases hzU:1 < ‖Q.eval z‖ ∧ ‖Q.eval z‖ < s
    · exact hw_on_U.continuousAt (hU_ext_open.mem_nhds hzU)
    · refine hw_on_V.continuousAt ((isOpen_Iio.union isOpen_Ioi).preimage Q.continuous.norm |>.mem_nhds ?_)
      by_cases h1:‖Q.eval z‖ ≤ 1
      · left;show ‖Q.eval z‖ < (1+κ) / 2;linarith
      · right;push_neg at h1;show (κ+s) / 2 < ‖Q.eval z‖;linarith [not_lt.mp fun hlt=>hzU ⟨h1,hlt⟩]
  have h37:∀ z,0 ≤ h34 z:=fun z=>by
    dsimp [h34];split_ifs
    · exact mul_nonneg (le_max_left _ _) (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _=>norm_nonneg _))
    · exact le_rfl
  have h38:EqOn h34 g_z S_Q:=fun z hz=>by
    have hzU:=h16 z hz;rw [mem_setOf_eq] at hz
    have hψκ : ψ κ=1:=by dsimp [ψ];rw [div_self (by dsimp [u₁];linarith),div_self (by dsimp [u₂];linarith)];norm_num
    dsimp only [h34];rw [if_pos hzU,hz,hψκ,one_mul]
  have h39:∀ θ : ℝ,1 < ‖circleMap 0 R θ‖:=fun θ=>by simpa [circleMap_zero,abs_of_pos hR_pos] using hR_gt1
  have hc_cm:Continuous (fun θ : ℝ=>circleMap 0 R θ):=continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)));have hφ_c:Continuous (fun θ : ℝ=>φ_Q (circleMap 0 R θ)):=continuous_iff_continuousAt.mpr fun θ=>(hφQ_an (circleMap 0 R θ) (h39 θ)).continuousAt.comp hc_cm.continuousAt;have hφ'_c:Continuous (fun θ : ℝ=>R*‖deriv φ_Q (circleMap 0 R θ)‖):=continuous_const.mul ((continuous_iff_continuousAt.mpr fun θ=>(hφQ_an (circleMap 0 R θ) (h39 θ)).deriv.continuousAt.comp hc_cm.continuousAt).norm);let K_fn : ℝ → ℝ → ℝ:=fun θ t=>‖deriv (Φ_r (β_fn t)) (φ_Q (circleMap 0 R θ))‖*(R*‖deriv φ_Q (circleMap 0 R θ)‖)
  have hK_cont:ContinuousOn K_fn.uncurry (Icc 0 (2*π) ×ˢ Icc 0 (2*π)):=by
    have h40:MapsTo (fun p : ℝ × ℝ=>(β_fn p.2,φ_Q (circleMap 0 R p.1))) (Icc 0 (2*π) ×ˢ Icc 0 (2*π)) (ball (0 : ℂ) R₀ ×ˢ {z : ℂ | 1 < ‖Q.eval z‖ ∧ ‖Q.eval z‖ < s}):=fun ⟨θ,t⟩ _=>⟨h3 t,by
      rw [mem_setOf_eq,hφQ_eval _ (h39 θ),norm_pow,circleMap_zero,norm_mul,Complex.norm_real,Real.norm_of_nonneg hR_pos.le,Complex.norm_exp_ofReal_mul_I,mul_one];exact ⟨hκ_gt1,hκ_lt_s⟩⟩
    exact (hderiv_Phi_cont.comp ((hβ_cont.comp continuous_snd).prodMk
      (hφ_c.comp continuous_fst)).continuousOn h40).norm.mul (hφ'_c.comp continuous_fst).continuousOn
  have h41:∫ z in S_Q,g_z z ∂(μH[1]:Measure ℂ)=(2*π)⁻¹*∫ t in (0 : ℝ)..(2*π),∫ θ in (0 : ℝ)..(2*π),K_fn θ t:=by
    rw [setIntegral_congr_fun h17 fun z hz=>(h38 hz).symm,D13 hn0 hφQ_an hφQ_bij hφQ_eval hR_gt1 h35 h37]
    have h42:∀ θ : ℝ,h34 (φ_Q (circleMap 0 R θ))=g_z (φ_Q (circleMap 0 R θ)):=fun θ=>h38 (by
      change ‖Q.eval (φ_Q (circleMap 0 R θ))‖=κ
      rw [hφQ_eval _ (h39 θ),norm_pow,circleMap_zero,norm_mul,Complex.norm_real,Real.norm_of_nonneg hR_pos.le,Complex.norm_exp_ofReal_mul_I,mul_one])
    simp_rw [h42,g_z,show ∀ θ : ℝ,((2*π)⁻¹*∫ t in (0 : ℝ)..(2*π),‖deriv (Φ_r (β_fn t)) (φ_Q (circleMap 0 R θ))‖)*(R*‖deriv φ_Q (circleMap 0 R θ)‖)=(2*π)⁻¹*∫ t in (0 : ℝ)..(2*π),K_fn θ t from fun θ=>by rw [mul_assoc,← intervalIntegral.integral_mul_const],intervalIntegral.integral_const_mul]
    congr 1;exact intervalIntegral_intervalIntegral_swap ((hK_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono (by rw [uIoc_of_le Real.two_pi_pos.le];exact Ioc_subset_Icc_self) (by rw [uIoc_of_le Real.two_pi_pos.le];exact Ioc_subset_Icc_self)))
  have h43:∀ t ∈ Icc (0 : ℝ) (2*π),∫ θ in (0 : ℝ)..(2*π),K_fn θ t ≤ ρ_r⁻¹*(lemniscateLength (P t)).toReal+ε / 2:=fun t ht=>by
    have h44:‖β_fn t‖=r:=by simp [β_fn,Complex.norm_real,Real.norm_of_nonneg hr.1.le,Complex.norm_exp_ofReal_mul_I]
    have hΦ'_cont:ContinuousOn (fun θ=>deriv (Φ_r (β_fn t)) (φ_Q (circleMap 0 R θ))) univ:=hderiv_Phi_cont.comp (continuous_const.prodMk hφ_c).continuousOn fun θ _=>⟨h3 t,by
        rw [mem_setOf_eq,hφQ_eval _ (h39 θ),norm_pow,circleMap_zero,norm_mul,Complex.norm_real,Real.norm_of_nonneg hR_pos.le,Complex.norm_exp_ofReal_mul_I,mul_one];exact ⟨hκ_gt1,hκ_lt_s⟩⟩
    have ⟨hPcm,hPcd⟩:=D204 hn0 (hP_props t).1 (hP_props t).2 (h7 R t);have hPtilde_props:=D43 h0 hPcm hPcd (Real.one_lt_rpow hρR_gt1 (show (0 : ℝ) < 1 / (n : ℝ) by positivity)).le
    exact D210 h0 Q (P t) (hP_props t).1 (hP_props t).2 hr hR_gt1 hκ_gt1 hκ_lt_s hrκ hρr_pos hρR_gt1
      rfl rfl hρ_close h5 rfl (le_trans (le_of_eq (Real.norm_of_nonneg ENNReal.toReal_nonneg).symm) ((h56 t ht).trans (le_max_right _ _))) hε (β_fn t) (h7 R t) h44 rfl φ_Q (Φ_r (β_fn t))
      hφQ_an hφQ_bij hφQ_eval (hΦ_inj (β_fn t) (ball_subset_closedBall (h3 t))) (hP_eval_eq t) (fun z hz=>hΦ_diff (β_fn t) (h3 t) z hz.1 hz.2) hΦ'_cont
      (h55 t ht _ hPtilde_props.1 hPtilde_props.2.1 (hP_near t ht))
  have h45:∫ z in S_Q,g_z z ∂(μH[1]:Measure ℂ) ≤ ρ_r⁻¹*((1 / (2*π))*∫ t in (0 : ℝ)..(2*π),(lemniscateLength (P t)).toReal)+ε / 2:=(by rw [h41];have h46:IntervalIntegrable (fun t=>∫ θ in (0 : ℝ)..(2*π),K_fn θ t) volume 0 (2*π):=(D201 (F:=K_fn) isCompact_Icc hK_cont).intervalIntegrable_of_Icc Real.two_pi_pos.le;have h47:IntervalIntegrable (fun t=>ρ_r⁻¹*(lemniscateLength (P t)).toReal+ε / 2) volume 0 (2*π):=((hlen_P_cont.continuousOn.const_mul ρ_r⁻¹).add continuousOn_const).intervalIntegrable_of_Icc Real.two_pi_pos.le;have hmono2:=mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on Real.two_pi_pos.le h46 h47 h43) (by positivity:0 ≤ (2*π)⁻¹);refine hmono2.trans_eq ?_;rw [intervalIntegral.integral_add ((hlen_P_cont.continuousOn.const_mul ρ_r⁻¹).intervalIntegrable_of_Icc Real.two_pi_pos.le) (continuousOn_const.intervalIntegrable_of_Icc Real.two_pi_pos.le),intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul,sub_zero];field_simp [Real.two_pi_pos.ne']);have h48:=hparseval_SQ.trans h45
  rw [show (1 - r^2)^(-(1 / (n : ℝ)))=ρ_r⁻¹ from by
      rw [← hρr_pow,← Real.rpow_natCast,← Real.rpow_mul hρr_pos.le,mul_neg,mul_one_div_cancel (Nat.cast_ne_zero.mpr hn0.ne'),Real.rpow_neg_one],
    intervalIntegral.integral_of_le Real.two_pi_pos.le,integral_Ioc_eq_integral_Ioo] at *;linarith
lemma erdos_114_universal_mobius_h1:∀ n : ℕ,3 ≤ n → let x : ℝ:=1 / n;let a_par : ℝ:=(1+x) / 2;
    ∀ Q : ℂ[X],Q.Monic → Q.natDegree=n → Q.coeff (n - 1)=0 → (∀ z : ℂ,Q.derivative.IsRoot z → ‖Q.eval z‖ ≤ 1) → ∃ P : ℝ → ℝ → ℂ[X],lemniscateLength Q ≠ ⊤ ∧ (∀ r ∈ Ioo (0 : ℝ) 1,(∀ t : ℝ,(P r t).Monic ∧ (P r t).natDegree=n ∧ (∀ y : ℂ,(P r t).derivative.IsRoot y → ‖(P r t).eval y‖ ≤ 1) ∧ (∀ y : ℂ,(P r t).derivative.IsRoot y → ∃ z : ℂ,Q.derivative.IsRoot z ∧ (P r t).eval y=(Q.eval z - (r : ℂ)*cexp (-(t : ℂ)*Complex.I)) / (1 - (r : ℂ)*cexp ((t : ℂ)*Complex.I)*Q.eval z))) ∧
          IntegrableOn (fun t=>(lemniscateLength (P r t)).toReal) (Ioo 0 (2*π)) ∧
          (lemniscateLength Q).toReal ≤ 2*π+(1 - r^2)^(-x)*((1 / (2*π))*∫ t in Ioo 0 (2*π),(lemniscateLength (P r t)).toReal) - 2*π*∑' j : ℕ,((∏ i ∈ Finset.range j,(a_par+(i : ℝ))) / (j.factorial : ℝ))^2*(r^2)^j):=by
  classical
  intro n hn x a_par Q hQm hQd hQc hQcv
  have h3:1 ≤ n:=by omega
  have hn0:0 < n:=by omega
  let h4 (r : ℝ) (hr:r ∈ Ioo (0 : ℝ) 1):=D200 hn Q hQm hQd hQc hQcv (show 0 < (r+1) / 2 by linarith [hr.1]) (show (r+1) / 2 < 1 by linarith [hr.2])
  let P : ℝ → ℝ → ℂ[X]:=fun r t =>
    if hr:r ∈ Ioo (0 : ℝ) 1 then
      let a_r:=(h4 r hr).choose;let ρ_r : ℝ:=(1 - r^2)^(1 / (n : ℝ));let β_t : ℂ:=(r : ℂ)*cexp ((t : ℂ)*Complex.I)
      C ((1 - r^2 : ℝ) : ℂ)*(polyOf (a_r β_t)).comp (C ((ρ_r : ℝ)⁻¹ : ℂ)*X) - C (starRingEnd ℂ β_t)
    else X^n
  refine ⟨P,D50 h3 hQm hQd,fun r hr=>?_⟩;let R₀ : ℝ:=(r+1) / 2
  have hR₀_pos:0 < R₀:=by dsimp [R₀];linarith [hr.1]
  have hr_lt_R₀:r < R₀:=by dsimp [R₀];linarith [hr.2]
  let s : ℝ:=(1+R₀⁻¹) / 2
  have h5:1 < s:=by have:1 < R₀⁻¹:=(one_lt_inv₀ hR₀_pos).mpr (by dsimp [R₀];linarith [hr.2]);dsimp [s];linarith
  have h6:R₀*s < 1:=by have:R₀*s=(R₀+1) / 2:=(by dsimp [s];field_simp [hR₀_pos.ne']);linarith [show R₀ < 1 by dsimp [R₀];linarith [hr.2]]
  let a_r:=(h4 r hr).choose;let Φ_r:=(h4 r hr).choose_spec.choose;let h7:=(h4 r hr).choose_spec.choose_spec.choose;obtain ⟨_,h25,h26,hΦ_inj,hΦ_eval,hΦ_diff,h27,h28,h29⟩:=(h4 r hr).choose_spec.choose_spec.choose_spec
  let ρ_r : ℝ:=(1 - r^2)^(1 / (n : ℝ));have h1r2_pos:0 < 1 - r^2:=by nlinarith [hr.1,hr.2]
  have hρr_pos:0 < ρ_r:=Real.rpow_pos_of_pos h1r2_pos _
  have hρr_pow : ρ_r^n=1 - r^2:=by dsimp [ρ_r];rw [← Real.rpow_natCast,← Real.rpow_mul h1r2_pos.le,one_div_mul_cancel (Nat.cast_ne_zero.mpr hn0.ne'),Real.rpow_one]
  have h8:∀ t : ℝ,(r : ℂ)*cexp ((t : ℂ)*Complex.I) ∈ closedBall (0 : ℂ) R₀:=fun t=>by
    rw [mem_closedBall_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.1.le,Complex.norm_exp_ofReal_mul_I,mul_one];exact hr_lt_R₀.le
  have ⟨hP_props,hP_coeff_cont⟩:=D208 hn Q hQcv hr hρr_pos hρr_pow h25 h8 h26 (P r) (fun t=>by simp only [P,dif_pos hr];try rfl)
  have hlen_P_cont:Continuous (fun t : ℝ=>(lemniscateLength (P r t)).toReal):=by
    rw [continuous_iff_continuousAt];intro t₀;rw [Metric.continuousAt_iff];intro ε hε;obtain ⟨δ,hδ_pos,hδ⟩:=D61 h3 (hP_props t₀).1 (hP_props t₀).2.1 hε
    choose η_m hη_pos hη_bd using fun m:Fin n=>Metric.continuousAt_iff.mp (hP_coeff_cont m).continuousAt δ hδ_pos
    refine ⟨(Finset.univ:Finset (Fin n)).inf' ⟨⟨0,hn0⟩,Finset.mem_univ _⟩ η_m,(Finset.lt_inf'_iff _).mpr (fun m _=>hη_pos m),fun {t} ht=>?_⟩
    rw [Real.dist_eq];exact hδ (P r t) (hP_props t).1 (hP_props t).2.1 fun m hm=>by
      simpa [Complex.dist_eq] using hη_bd ⟨m,hm⟩ (ht.trans_le (Finset.inf'_le η_m (Finset.mem_univ (⟨m,hm⟩ : Fin n))))
  refine ⟨hP_props,(hlen_P_cont.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self,?_⟩;let h9 : ℕ → ℝ:=fun j=>((∏ i ∈ Finset.range j,(a_par+(i : ℝ))) / (j.factorial : ℝ))^2
  have h10:∀ j : ℕ,‖(h7 j).coeff (n*j)‖^2=h9 j:=fun j=>by
    rw [(h28 j).2,show pochC ((1+1 / (n : ℂ)) / 2) j=(((∏ i ∈ Finset.range j,(a_par+(i : ℝ))) : ℝ) : ℂ) from by
        rw [D172];push_cast;exact Finset.prod_congr rfl fun i _=>by dsimp [a_par,x];push_cast;ring,
      norm_div,Complex.norm_real,Complex.norm_natCast,Real.norm_of_nonneg (Finset.prod_nonneg fun i _=>by dsimp [a_par,x];positivity)]
  have h11:∀ j : ℕ,0 ≤ h9 j ∧ h9 j ≤ 1:=fun j=>⟨sq_nonneg _,by
    rw [sq_le_one_iff_abs_le_one,abs_of_nonneg (div_nonneg (Finset.prod_nonneg fun i _=>by dsimp [a_par,x];positivity) (Nat.cast_nonneg _)),div_le_one (by positivity)]
    have h12:a_par ≤ 1:=by dsimp [a_par,x];linarith [div_le_div_of_nonneg_left zero_le_one (by norm_num:(0 : ℝ) < 3) (by exact_mod_cast hn:(3 : ℝ) ≤ (n : ℝ))]
    induction j with
    | zero=>simp
    | succ m ih =>
      rw [Finset.prod_range_succ,Nat.factorial_succ,Nat.cast_mul]
      exact (mul_le_mul ih (show a_par + (m : ℝ) ≤ (m : ℝ) + 1 by linarith) (by dsimp [a_par,x];positivity) (Nat.cast_nonneg _)).trans_eq (by push_cast;ring)⟩
  have htsum_summable:Summable (fun j=>h9 j*(r^2)^j):=by
    have h13:0 ≤ r^2:=sq_nonneg r;have h14:r^2 < 1:=by nlinarith [hr.1,hr.2]
    exact (summable_geometric_of_lt_one h13 h14).of_norm_bounded fun j=>by
      rw [Real.norm_of_nonneg (mul_nonneg (h11 j).1 (pow_nonneg h13 j))];exact mul_le_of_le_one_left (pow_nonneg h13 j) (h11 j).2
  have h15:h7 0=1:=by
    have h1:=eq_C_of_natDegree_le_zero (by simpa using (h28 0).1);have h2:=(h28 0).2;rw [mul_zero,pochC,Nat.factorial_zero,Nat.cast_one,div_one] at h2
    rwa [h2,C_1] at h1
  have h16:∀ t : ℝ,∀ z : ℂ,‖Q.eval z‖ < s → (P r t).eval ((ρ_r : ℂ)*Φ_r ((r : ℂ)*cexp ((t : ℂ)*Complex.I)) z)=(Q.eval z - starRingEnd ℂ ((r : ℂ)*cexp ((t : ℂ)*Complex.I))) / (1 - ((r : ℂ)*cexp ((t : ℂ)*Complex.I))*Q.eval z):=fun t z hz=>by
    let β_t : ℂ:=(r : ℂ)*cexp ((t : ℂ)*Complex.I)
    have h17:‖β_t‖=r:=by simp [β_t,Complex.norm_real,Real.norm_of_nonneg hr.1.le,Complex.norm_exp_ofReal_mul_I]
    simp only [P,dif_pos hr,eval_sub,eval_mul,eval_C,eval_comp,eval_X];rw [← mul_assoc ((ρ_r : ℝ) : ℂ)⁻¹,show ((ρ_r : ℝ) : ℂ)⁻¹*((ρ_r : ℝ) : ℂ)=1 from inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hρr_pos.ne'),one_mul,hΦ_eval β_t (h8 t) z hz]
    have h18:1 - β_t*Q.eval z ≠ 0:=fun h0=>by
      have h19:‖β_t*Q.eval z‖ < 1:=(by rw [norm_mul,h17];exact (mul_le_mul_of_nonneg_right hr_lt_R₀.le (norm_nonneg _)).trans_lt ((mul_lt_mul_of_pos_left hz hR₀_pos).trans h6));rw [← sub_eq_zero.mp h0,norm_one] at h19;linarith
    have hbu:β_t*starRingEnd ℂ β_t=((r^2 : ℝ) : ℂ):=by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h17]
    rw [eq_div_iff h18,sub_mul,mul_assoc (((1 - r^2 : ℝ) : ℂ)),div_mul_cancel₀ _ h18]
    calc ((1 - r^2 : ℝ) : ℂ)*Q.eval z - starRingEnd ℂ β_t*(1 - β_t*Q.eval z)
        = Q.eval z - ((r^2 : ℝ) : ℂ)*Q.eval z - starRingEnd ℂ β_t+(β_t*starRingEnd ℂ β_t)*Q.eval z:=by push_cast;ring
      _ = Q.eval z - starRingEnd ℂ β_t:=by rw [hbu];ring
  have h21:∀ K : ℕ,(lemniscateLength Q).toReal+2*π*(∑ k ∈ Finset.Ico 1 (K+1),h9 k*(r^2)^k) ≤ (1 - r^2)^(-x)*((1 / (2*π))*∫ t in Ioo 0 (2*π),(lemniscateLength (P r t)).toReal):=D211 hn Q hQm hQd hQc hQcv hr hR₀_pos hr_lt_R₀ h5 h6 hρr_pos hρr_pow Φ_r h7 (P r) (fun t=>⟨(hP_props t).1,(hP_props t).2.1⟩) hP_coeff_cont hlen_P_cont h16 hΦ_inj hΦ_diff h27
      (fun k=>(h28 k).1) h9 h10 h15 (fun z hz1 hzs=>h29 hr.1 hr_lt_R₀ z hz1 hzs)
  have h22:∀ K : ℕ,(lemniscateLength Q).toReal+2*π*(∑ j ∈ Finset.range (K+1),h9 j*(r^2)^j) ≤ 2*π+(1 - r^2)^(-x)*((1 / (2*π))*∫ t in Ioo 0 (2*π),(lemniscateLength (P r t)).toReal):=fun K=>by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos K),show h9 0*(r^2)^0=1 by simp [h9],mul_add,mul_one];linarith [h21 K]
  have h23:Tendsto (fun K : ℕ=>(lemniscateLength Q).toReal+2*π*(∑ j ∈ Finset.range (K+1),h9 j*(r^2)^j))
      atTop (𝓝 ((lemniscateLength Q).toReal+2*π*∑' j : ℕ,h9 j*(r^2)^j)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul ((htsum_summable.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)))
  have h24:=le_of_tendsto h23 (Eventually.of_forall h22);dsimp only [h9] at h24;linarith
end MainUniversalMobiusH1
end Erdos114UnivMobiusH1
theorem OMA.solution :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hn x a Q hQm hQd hQc hQcv
  obtain ⟨P, hfin, hP⟩ := Erdos114UnivMobiusH1.erdos_114_universal_mobius_h1 n (by omega)
    Q hQm hQd hQc (fun z hz => (hQcv z hz).le)
  exact ⟨P, hfin, fun r hr =>
    ⟨fun t => ⟨((hP r hr).1 t).1, ((hP r hr).1 t).2.1, ((hP r hr).1 t).2.2.2⟩,
     (hP r hr).2.1, (hP r hr).2.2⟩⟩
