import OMAStatements.S_arxiv_1805_08065

-- The pinned-distance section adapts OpenAI, The weak pinned planar distance theorem
-- (September 2026), https://github.com/openai/math/tree/main/lean/OAI/Geometry/PinnedDistances
-- SPDX-License-Identifier: Apache-2.0
-- Some names and spacing were shortened to fit the single-file limit.

open _root_ renaming Fintype.card → uY, Finset.univ → uZ, Finset → u0, mul_le_mul_of_nonneg_left → va, Real → vb, Finset.sum_congr → vc
open _root_ renaming Fintype → vd, Finset.sum_le_sum → ve, Function.Injective → vf, Finset.sum_add_distrib → vg, DecidableEq → vh, Finset.mul_sum → vi
open _root_ renaming Real.log → vj, mul_nonneg → vk, MeasureTheory.ProbabilityMeasure → vl, Finset.mem_filter → vm, MeasureTheory.IsProbabilityMeasure → vn, Filter.Tendsto → vo
open _root_ renaming Finset.sum_nonneg → vp, Measurable → vq, Filter.Eventually.of_forall → vr, MeasureTheory.Measure → vs, MeasurableSpace → vt, mul_le_mul_of_nonneg_right → vu
open _root_ renaming MeasureTheory.integrable_finsetSum → vv, Filter.atTop → vw, NumberField.InfinitePlace → vx, Finset.sum_sub_distrib → vy, Finset.sum_mul → vz, MeasureTheory.Integrable → vA
open _root_ renaming Real.exp → vB, Finset.sum_comm → vC, NumberField → vD, measurable_const → vE, Real.norm_eq_abs → vF, Finset.mem_univ → vG
open _root_ renaming MeasureTheory.integral_const_mul → vH, MeasureTheory.integral_finsetSum → vI, Finset.mem_image → vJ, Finset.card_univ → vK, Finset.mem_inter → vL, MeasureTheory.integrable_const → vM
open _root_ renaming sub_ne_zero → vN, MeasureTheory.NullSingletonClass → vO, Finset.card_image_of_injective → vP, NumberField.FinitePlace → vQ, TopologicalSpace.PseudoMetrizableSpace → vR, abs_of_nonneg → vS
open _root_ renaming ENNReal.ofReal → vT, abs_nonneg → vU, div_le_div_of_nonneg_right → vV, measurable_fst → vW, measurable_of_finite → vX, tendsto_const_nhds → vY
open _root_ renaming Finset.card_le_card → vZ, MeasurableSingletonClass → v0, MeasureTheory.integral_add → v1, OnePoint.some → v2, div_le_iff₀ → v3, Finset.sum_const → v4
open _root_ renaming Filter.eventually_ge_atTop → v5, MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto → v6, Finset.univ_inter → v7, measurable_snd → v8, MulZeroClass.mul_zero → v9, Finset.card_pos → wa
open _root_ renaming Nat.cast_nonneg → wb, Fintype.sum_prod_type → wc, Finset.sum_filter → wd, TopologicalSpace → we, inferInstance → wf, BorelSpace → wg
open _root_ renaming Fintype.card_pos_iff → wh, Real.rpow_le_rpow_of_exponent_le → wi, Finset.sum_const_zero → wj, Finset.abs_sum_le_sum_abs → wk, Finset.card_le_univ → wl, MeasureTheory.Measure.map_prod_map → wm
open _root_ renaming lt_of_not_ge → wn, Finset.univ_nonempty_iff → wo, MeasureTheory.ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous → wp, le_div_iff₀ → wq, Function.comp_def → wr, Finset.sum_eq_zero → ws
open _root_ renaming Subtype.val_injective → wt, Subtype.val → wu, Finset.not_nonempty_iff_eq_empty → wv, HasOuterApproxClosed → ww, MeasurableSet.iInter → wx, le_add_of_nonneg_right → wy
open _root_ renaming nsmul_eq_mul → wz, Finset.sum_le_sum_of_subset_of_nonneg → wA, mul_add → wB, congrArg → wC, intervalIntegral.integral_of_le → wD, ENNReal.toReal_ofReal → wE
open _root_ renaming rfl → wF, Pi.add_apply → wG, if_pos → wH, Finset.disjoint_left → wI, Real.rpow_pos_of_pos → wJ, measurableSet_eq_fun → wK
open _root_ renaming MvPolynomial → wL, one_mul → wM, Finset.card_erase_of_mem → wN, ENNReal.ofReal_ne_top → wO, MeasureTheory.integral_mono → wP, add_zero → wQ
open _root_ renaming tendsto_natCast_atTop_atTop → wR, MulZeroClass.zero_mul → wS, SecondCountableTopology → wT, Finset.mem_product → wU, AlgebraicClosure → wV, if_neg → wW
open _root_ renaming true_and → wX, MeasureTheory.integral_congr_ae → wY, div_nonneg → wZ, le_antisymm → w0, mul_assoc → w1, Finset.sum_div → w2
open _root_ renaming MeasurableSet → w3, Module.finrank → w4, OnePoint.infty → w5, div_eq_mul_inv → w6, le_of_not_gt → w7, mul_one → w8
open _root_ renaming MeasureTheory.integrable_zero → w9, Finset.mem_erase → xa, Prod.fst → xb, ite_true → xc, MeasureTheory.Measure.ae_prod_iff_ae_ae → xd, MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero → xe
open _root_ renaming div_lt_iff₀ → xf, Set.Ioc → xg, continuous_snd → xh, measurableSet_Ioc → xi, MeasurableEmbedding → xj, Set.indicator_apply → xk
open _root_ renaming MeasureTheory.integral_map_of_stronglyMeasurable → xl, le_of_lt → xm, mul_comm → xn, add_le_add → xo, eventually_lt_nhds → xp, measurableSet_le → xq
open _root_ renaming reduceIte → xr, le_max_right → xs, measurable_id → xt, MeasureTheory.integral_const → xu, Classical.propDecidable → xv, measurableSet_setOfPred → xw
open _root_ renaming OnePoint.isOpenEmbedding_coe → xx, add_nonneg → xz, MeasureTheory.integral_nonneg → xA, Filter.eventually_gt_atTop → xB, sub_self → xC, Real.exp_pos → xD
open _root_ renaming Real.log_pos → xE, Field → xF, le_max_left → xG, max_eq_left → xH, MeasureTheory.integrableOn_const → xI, Finset.mem_biUnion → xJ
open _root_ renaming Finset.one_lt_card → xK, Finset.subset_univ → xL, MeasureTheory.integrable_indicator_iff → xM, Prod.snd → xN, continuous_fst → xO, le_rfl → xP
open _root_ renaming Real.volume_Ioc → xQ, Finset.sum_singleton → xR, Function.Periodic → xS, Nat.cast_sub → xT, Set.Icc → xU, abs_sub_comm → xV
open _root_ renaming max_eq_right → xW, zero_add → xX, ENNReal.ofReal_le_ofReal → xY, Real.rpow_one → xZ, MeasureTheory.ofReal_integral_eq_lintegral_ofReal → x0, mul_pos → x1
open _root_ renaming Real.exp_ne_zero → x2, abs_zero → x3, mul_nonpos_of_nonneg_of_nonpos → x4, sub_eq_add_neg → x5, MeasureTheory.integral_indicator → x6, MeasureTheory.measure_ne_top → x7
open _root_ renaming smul_eq_mul → x8, Finset.sum_ite_mem → x9, Real.log_mul → ya, abs_mul → yb, mul_le_mul_iff_left₀ → yc, sub_nonneg → yd
open _root_ renaming tendsto_rpow_atTop → ye, MeasureTheory.IsFiniteMeasure → yf, ite_false → yg, MeasureTheory.IntegrableOn → yh, Set.mem_ofPred_eq → yi, div_le_div_iff₀ → yj
open _root_ renaming Set.range → yk, Finset.filter_mem_eq_inter → yl, Finset.mem_singleton → ym, Finset.single_le_sum → yn, Int.lt_floor_add_one → yo, min_le_left → yp
open _root_ renaming MvPolynomial.aeval → yq, Finset.mem_union → yr, MeasureTheory.norm_integral_le_integral_norm → ys, Real.dist_eq → yt, Real.exp_log → yu, Real.rpow_nonneg → yv
open _root_ renaming sq_nonneg → yw, isClosed_iUnion_of_finite → yx, MeasureTheory.ae_map_iff → yy, Prod.map → yz, Topology.IsOpenEmbedding → yA, Real.log_le_log → yB
open _root_ renaming isClosed_iInter → yC, mul_sub → yD, Continuous → yE, MeasureTheory.Measure.map_map → yF, Subtype.ext → yG, measurable_of_countable → yH
open _root_ renaming IntermediateField → yI, Metric.closedBall → yJ, Nat.cast_one → yK, Ne.symm → yL, Or.inr → yM, Real.tendsto_log_atTop → yN
open _root_ renaming Set.ofPred_forall → yO, measurableSet_Icc → yP, not_false_eq_true → yQ, tendsto_inv_atTop_zero → yR, tendsto_rpow_neg_atTop → yS, NumberField.InfinitePlace.norm_embedding_eq → yT
open _root_ renaming Finset.eq_of_subset_of_card_le → yU, MeasureTheory.integral_sub → yV, abs_le → yW, MeasureTheory.probReal_univ → yX, sub_pos → yY, Finset.sum_eq_single → yZ
open _root_ renaming Max.max → y0, sub_zero → y1, ENNReal.ofReal_sum_of_nonneg → y2, MeasureTheory.integrable_comp_sub_left → y3, Int.toNat_of_nonpos → y4, MeasureTheory.measureReal_def → y5
open _root_ renaming measurable_pi_apply → y6, ContinuousAt → y7, MeasureTheory.integral_mul_const → y8, OnePoint.rec → y9, Real.log_exp → za, le_of_not_ge → zb
open _root_ renaming norm_pos_iff → zc, squeeze_zero → zd, ENNReal.ofReal_mul → ze, Finset.one_le_card → zf, Measurable.ite → zg, MeasurableSet.univ → zh
open _root_ renaming false_or → zi, measure_Icc_lt_top → zj, not_le → zk, MvPolynomial.mem_vanishingIdeal_singleton_iff → zl, ENNReal.ofReal_coe_nnreal → zm, Finset.subset_union_right → zn
open _root_ renaming div_le_div_of_nonneg_left → zo, Complex.exp → zp, Complex.norm_real → zq, Finset.sum_subset → zr, Real.rpow_le_rpow → zs, Set.ofPred_exists → zt
open _root_ renaming le_abs_self → zu, measurableSet_Iic → zv, mul_ne_zero → zx, Finset.inter_subset_left → zy, Finset.subset_union_left → zz, Finset.sum_compl_add_sum → zA
open _root_ renaming HasOuterApproxClosed.tendsto_lintegral_apprSeq → zB, Real.rpow_add → zC, Set.indicator → zD, sub_sub_sub_cancel_right → zE, MeasureTheory.IntegrableOn.of_bound → zF, Complex.I → zG
open _root_ renaming Finset.exists_max_image → zH, Finset.mem_of_mem_erase → zI, Finset.prod_ne_zero_iff → zJ, Prod.ext → zK, continuous_const → zL, CompactSpace → zM
open _root_ renaming ENNReal.toReal_ofReal' → zN, Int.floor_le → zO, MeasureTheory.Integrable.const_mul → zP, Real.exp_add → zQ, add_mul → zR, min_le_right → zS
open _root_ renaming zpow_natCast → zT, MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto → zU, Real.exp_le_exp → zV, Real.volume_Icc → zW, borel → zX, ENNReal.ofReal_toReal → zY
open _root_ renaming Finset.exists_card_eq → zZ, le_add_of_nonneg_left → z0, Finset.sum_ite_irrel → z1, IsClosed → z2, MeasurableSet.iUnion → z3, MeasureTheory.Measure.infinitePi_map_eval → z4
open _root_ renaming MeasureTheory.ProbabilityMeasure.le_liminf_measure_open_of_tendsto → z5, Or.inl → z6, Real.cos → z7, Real.sin → z8, Set.mem_Ioc → z9, Set.ofPred_and → Aa
open _root_ renaming gt_mem_nhds → Ac, le_trans → Ad, norm_nonneg → Ae, one_smul → Af, Decidable → Ag, Filter.eventually_atTop → Ah
open _root_ renaming abs_neg → Ai, dist_self → Aj, eq_comm → Ak, le_refl → Al, ENNReal.toReal_mono → Am, tendsto_nhds_unique → An
open _root_ renaming AbsoluteValue → Ao, DecidablePred → Ap, Real.exp_zero → Aq, div_le_div₀ → Ar, mul_div_assoc → As, sq_pos_of_pos → At
open _root_ renaming False.elim → Au, Finset.card_le_one → Av, MeasureTheory.integral_sub_left_eq_self → Aw, abs_of_pos → Ax, sub_nonpos → Ay, MeasureTheory.Measure.map_apply → Az
open _root_ renaming Prod.instMeasurableSingletonClass → AA, tendsto_zero_iff_abs_tendsto_zero → AB, Disjoint → AC, Finset.range → AD, MeasureTheory.Measure.dirac → AE, Pi.div_apply → AF
open _root_ renaming Set.Ioi → AG, le_csSup → AH, map_sub → AI, measurableSet_Ioi → AJ, measurable_pi_iff → AK, ne_of_gt → AL
open _root_ renaming not_true_eq_false → AM, zero_sub → AN, Dist.dist → AO, MeasureTheory.MeasureSpace.volume → AP, OnePoint.infty_notMem_image_coe → AQ, OnePoint.isOpen_compl_image_coe → AR
open _root_ renaming intervalIntegral.integral_const → AS, Finset.mem_compl → AT, Fintype.card_coe → AU, MeasureTheory.Integrable.mono' → AV, MeasureTheory.Measure.ae_smul_measure → AW, MeasureTheory.Measure.finsetSum_apply → AX
open _root_ renaming Multiset.map_add → AY, Multiset.map_map → AZ, Multiset.sum_add → A0, Real.one_le_rpow → A1, norm_ne_zero_iff → A2, ENNReal.toReal_eq_toReal_iff' → A3
open _root_ renaming False → A4, MeasureTheory.NullSingletonClass.measure_singleton → A5, neg_one_mul → A6, sub_eq_zero → A7, MeasureTheory.Measure.real → A8, Real.exp_nonneg → A9
open _root_ renaming mul_ite → Ba, BddAbove → Bb, Finite → Bc, Finset.ext → Bd, IsClosed.inter → Be, MeasureTheory.integral_smul_measure → Bf
open _root_ renaming Metric.isClosed_closedBall → Bg, NNReal.coe_one → Bh, abs_abs_sub_abs_le_abs_sub → Bi, abs_sub_le → Bj, le_total → Bk, sub_neg_eq_add → Bl
open _root_ renaming ENNReal.ofReal_div_of_pos → Bm, Finset.inter_subset_right → Bn, Min.min → Bo, OnePoint.isOpen_image_coe → Bp, LipschitzWith → Bq, MeasureTheory.integral_zero → Br
open _root_ renaming OnePoint.compl_range_coe → Bs, Prod.mk.injEq → Bt, Real.log_zpow → Bu, abs_of_nonpos → Bv, continuous_id → Bw, integrableOn_exp_mul_Ioi → Bx
open _root_ renaming le_of_tendsto_of_tendsto → By, lt_div_iff₀ → Bz, measurable_to_countable' → BA, one_div_le_one_div_of_le → BB, tendsto_order → BC, Finset.exists_min_image → BD
open _root_ renaming MeasureTheory.Measure.prod.instIsProbabilityMeasure → BE, OnePoint.continuous_coe → BF, smul_smul → BG, Complex.abs_im_le_norm → BH, Complex.abs_re_le_norm → BI, Filter.tendsto_atTop_add_const_right → BJ
open _root_ renaming Finset.ne_of_mem_erase → BK, Pi.sub_apply → BL, Real.exp_sub → BM, Real.pi → BN, Real.sin_sq_add_cos_sq → BO, Set.Nonempty → BP
open _root_ renaming abs_sub → BQ, dist_eq_norm → BR, ite_mul → BS, le_min → BT, map_mul → BU, mul_lt_mul_of_pos_left → BV
open _root_ renaming not_lt → BW, not_lt_of_ge → BX, one_div → BY, Filter.eventually_all → BZ, Finset.measurable_sum → B0, MeasureTheory.integral_prod → B1
open _root_ renaming Metric.mem_closedBall → B2, measurable_finset_iff → B3, Finset.add_sum_erase → B4, Finset.card → B5, Finset.filter_subset → B6, MeasureTheory.Measure.restrict_eq_self_of_ae_mem → B7
open _root_ renaming MeasureTheory.Measure.smul_apply → B8, MeasureTheory.ProbabilityMeasure.continuous_prod → B9, Set → Ca, add_sub_cancel_right → Cb, integral_exp_mul_Ioi → Cc, isClosed_le → Cd
open _root_ renaming min_eq_left → Ce, mul_one_div → Cf, norm_mul → Cg, zero_le_one → Ch, Filter.eventually_lt_of_limsup_lt → Ci, Finset.card_ne_zero → Cj
open _root_ renaming Finset.offDiag_card → Ck, Function.comp_apply → Cl, MeasurableSet.const → Cm, MeasurableSet.inter → Cn, exists_mem_Ico_zpow → Co, ENNReal.coe_ne_top → Cp
open _root_ renaming ENNReal.ofReal_one → Cq, ENNReal.toReal_inv → Cr, Filter.isCoboundedUnder_le_of_le → Cs, Finset.mem_offDiag → Ct, MeasureTheory.SFinite → Cu, MeasureTheory.integral_map → Cv
open _root_ renaming MeasureTheory.measure_eq_measure_of_null_sdiff → Cw, Module.finrank_pos → Cx, abs_add_le → Cy, div_le_one → Cz, lt_min → CA, neg_abs_le → CB
open _root_ renaming neg_le_neg → CC, not_and_or → CD, sq_abs → CE, sub_le_iff_le_add' → CF, Finset.card_compl → CG, Finset.sum_nonpos → CH
open _root_ renaming Set.mem_compl_iff → CI, Set.mem_inter_iff → CJ, Set.ofPred_mem_eq → CK, measurableSet_Ico → CL, measurableSet_Ioo → CM, mul_max_of_nonneg → CN
open _root_ renaming propext → CO, sub_mul → CP, Finset.mem_range → CQ, Finset.sum_boole → CR, Finset.sum_empty → CS, Fintype.ofFinite → CT
open _root_ renaming Int.floor_eq_iff → CU, MeasureTheory.lintegral_eq_lintegral_meas_lt → CV, Multiset.mem_map → CW, add_le_add_right → CX, eq_sub_of_add_eq → CY, measurableSet_lt → CZ

noncomputable section
namespace OAI
open scoped BigOperators Topology
-- Model
section
section
open Filter
namespace WeakPinned
abbrev Plane:= EuclideanSpace vb (Fin 2)
def distanceFiber (P:u0 Plane) (x y:Plane) :u0 Plane:=
  (P.erase x).filter (fun z=> AO z x=AO y x)
def k (P:u0 Plane) (x y:Plane) :ℕ:=
  (distanceFiber P x y).card
def richPairs (P:u0 Plane) (s:vb) :u0 (Plane × Plane) :=
  (P ×ˢ P).filter (fun xy=> xy.1≠xy.2 ∧
    (P.card:vb) ^s≤ (k P xy.1 xy.2:vb))
def pairFraction (P:u0 Plane) (s:vb) :vb:=
  (richPairs P s).card/ ((P.card:vb) * ((P.card:vb) - 1))
def F (n:ℕ) (s:vb) :vb:=
  if 2≤n then sSup {a:vb | ∃ P:u0 Plane,P.card=n ∧ a=pairFraction P s}
  else 0
def MainStatement:Prop:=
  ∀ s:vb,0 < s → vo (fun n:ℕ=> F n s) vw (nhds 0)
end WeakPinned
end
end
-- FiniteLaw
section
universe u1 u2 u3
section
section
open scoped ENNReal
open Filter MeasureTheory
namespace WeakPinned.aF
variable {I:Type u1} {X:Type u2} [vd I] [vt X] [v0 X]
def a5 (w:I → vb) (U:I → X) :vs X:=
  ∑ i,vT (w i) • AE (U i)
omit [v0 X] in
lemma rm (w:I → vb) (U:I → X) (hw: ∀ i,0≤w i) :
    a5 w U Set.univ=vT (∑ i,w i) := by
  simp [a5,AX,y2 (fun i _=> hw i)]
omit [v0 X] in
lemma dR (w:I → vb) (U:I → X)
    (hw: ∀ i,0≤w i) (hW: ∑ i,w i=1) :vn (a5 w U) := by
  constructor
  rw [rm w U hw,hW,Cq]
lemma dM (w:I → vb) (U:I → X) (hw: ∀ i,0≤w i) (f:X → vb) :
    ∫ x,f x ∂ a5 w U=∑ i,w i*f (U i) := by
  rw [a5,integral_finsetSum_measure]
  · simp only [Bf,integral_dirac,wE (hw _),x8]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure wO
lemma sG (w:I → vb) (U:I → X) {p:X → Prop}
    (hp: ∀ i,w i≠0 → p (U i)) : ∀ᵐ x ∂ a5 w U,p x:= by
  rw [a5,ae_finsetSum_measure_iff]
  intro i _
  by_cases h:w i=0
  · simp [h]
  · exact AW (by simpa only [ae_dirac_eq,Filter.eventually_pure] using hp i h) _
omit [v0 X] in
lemma j5 {Y:Type u3} [vt Y] (w:I → vb) (U:I → X)
    (f:X → Y) (hf:vq f) : (a5 w U).map f=a5 w (f ∘ U) := by
  simp only [a5,Measure.map_finset_sum' hf.aemeasurable,
    Measure.map_smul,Measure.map_dirac' hf,wr]
def jJ (w:I → vb) (U:I → X) (hw: ∀ i,0≤w i) (hW: ∑ i,w i=1) :
    vl X:= ⟨a5 w U,dR w U hw hW⟩
end WeakPinned.aF
end
end
end
-- ConditionalIntegral
section
universe u1 u2 u3 u4 u5
section
section
open MeasureTheory Filter
namespace WeakPinned.aF
lemma e7 {X:Type u1} [vt X] (μ:vs X) [yf μ]
    (f:X → vb) (hf:vq f) (hbound: ∀ x,‖f x‖≤1) :vA f μ:= by
  exact (vM (1:vb)).mono' hf.aestronglyMeasurable (vr hbound)
variable {Ω:Type u2} {E:Type u3} {X:Type u4} {Y:Type u5} [vt Ω] [vt E]
  [vt X] [vt Y]
lemma fN (Q:vs E) (μ:vs X)
    [vn Q] [vn μ]
    (f:E × X → vb) (hf:vq f) (hbound: ∀ p,‖f p‖≤1)
    (s:Ca E) (hs:w3 s) :
    (∫ e in s, ∫ x,f (e,x) ∂ μ ∂ Q)=
      ∫ p,(s ×ˢ Set.univ).indicator f p ∂ Q.prod μ:= by
  have hi:= e7 (Q.prod μ) f hf hbound
  rw [B1 _ (hi.indicator (hs.prod zh))]
  rw [← x6 hs]
  apply wY
  filter_upwards [] with e
  by_cases he:e∈s
  · simp [Set.indicator_of_mem,he]
  · simp [Set.indicator_of_notMem,he]
lemma kp
    (R:vs Ω) (Q:vs E) (μ:vs X) (ν:vs Y)
    [vn R] [vn Q]
    [vn μ] [vn ν]
    (e:Ω → E) (z:Ω → X) (w:Ω → Y)
    (he:vq e) (hz:vq z) (hw:vq w)
    (hmz:R.map (fun r=> (e r,z r))=Q.prod μ)
    (hmw:R.map (fun r=> (e r,w r))=Q.prod ν)
    (f:E × X → vb) (g:E × Y → vb)
    (hf:vq f) (hg:vq g)
    (hfb: ∀ p,‖f p‖≤1) (hgb: ∀ p,‖g p‖≤1)
    (heq: ∀ᵐ r ∂ R,f (e r,z r)=g (e r,w r)) :
    ∀ᵐ a ∂ Q,(∫ x,f (a,x) ∂ μ)=(∫ y,g (a,y) ∂ ν) := by
  apply Integrable.ae_eq_of_forall_setIntegral_eq
  · exact (e7 (Q.prod μ) f hf hfb).integral_prod_left
  · exact (e7 (Q.prod ν) g hg hgb).integral_prod_left
  · intro s hs _
    rw [fN Q μ f hf hfb s hs,
      fN Q ν g hg hgb s hs,← hmz,← hmw]
    rw [xl (he.prodMk hz)
      (hf.indicator (hs.prod zh)).stronglyMeasurable,
      xl (he.prodMk hw)
      (hg.indicator (hs.prod zh)).stronglyMeasurable]
    apply wY
    filter_upwards [heq] with r hr
    by_cases h:e r∈s <;> simp [h,hr]
end WeakPinned.aF
end
end
end
-- MobiusObstruction
section
section
section
open Filter MeasureTheory
open scoped ENNReal
namespace WeakPinned.aF
def b0 (a c:ℂ) (zw:ℂ × ℂ) :vb:=
  Bo 1 ‖(c - a) * (zw.2 - zw.1) / ((zw.1 - a) * (c - zw.2))‖
def b6 (d:ℂ) (zw:ℂ × ℂ) :vb:=
  Bo 1 ‖(zw.1 - zw.2) / (zw.2 - d)‖
def cM (μ:vs ℂ) (a c:ℂ) :vb:=
  ∫ zw,b0 a c zw ∂ μ.prod μ
def cy (ν:vs ℂ) (d:ℂ) :vb:=
  ∫ zw,b6 d zw ∂ ν.prod ν
lemma lm (a c:ℂ) :vq (b0 a c) := by
  unfold b0
  fun_prop
lemma kH (d:ℂ) :vq (b6 d) := by
  unfold b6
  fun_prop
lemma i0 (a c:ℂ) (zw:ℂ × ℂ) :0≤b0 a c zw:= by
  exact BT Ch (Ae _)
lemma iZ (a c:ℂ) (zw:ℂ × ℂ) :b0 a c zw≤1:=
  yp _ _
lemma ec (d:ℂ) (zw:ℂ × ℂ) :0≤b6 d zw:= by
  exact BT Ch (Ae _)
lemma iF (d:ℂ) (zw:ℂ × ℂ) :b6 d zw≤1:=
  yp _ _
lemma kA (ν:vs ℂ) [yf ν] (d:ℂ) :
    vA (b6 d) (ν.prod ν) := by
  apply AV (vM (1:vb))
    (kH d).aestronglyMeasurable
  exact vr fun zw=> by
    rw [vF,vS (ec d zw)]
    exact iF d zw
lemma nd (c:ℂ) (zw:ℂ × ℂ)
    (hz:zw.1≠c) (hw:zw.2≠c) :
    vo (fun a=> b0 a c zw) (nhds c) (nhds 0) := by
  have hd: (zw.1 - c) * (c - zw.2) ≠0:=
    zx (vN.mpr hz) (vN.mpr hw.symm)
  have hc:y7 (fun a:ℂ=> b0 a c zw) c:= by
    unfold b0
    fun_prop
  simpa [b0] using hc.tendsto
lemma kZ (μ:vs ℂ) [vO μ] [Cu μ] (c:ℂ) :
    ∀ᵐ zw ∂ μ.prod μ,zw.1≠c ∧ zw.2≠c:= by
  rw [xd]
  · filter_upwards [μ.ae_ne c] with z hz
    filter_upwards [μ.ae_ne c] with w hw
    exact ⟨hz,hw⟩
  · exact ((wK vW vE).compl).inter
      ((wK v8 vE).compl)
lemma nc (μ:vs ℂ) [yf μ] [vO μ] (c:ℂ) :
    vo (fun a=> cM μ a c) (nhds c) (nhds 0) := by
  have h:= tendsto_integral_filter_of_dominated_convergence
    (μ:= μ.prod μ) (l:= nhds c) (F:= fun a zw=> b0 a c zw)
    (f:= fun _=> (0:vb)) (fun _=> (1:vb))
    (vr fun a=> (lm a c).aestronglyMeasurable)
    (vr fun a=> vr fun zw=> by
      rw [vF,vS (i0 a c zw)]
      exact iZ a c zw)
    (vM (1:vb))
    ((kZ μ c).mono fun zw hzw=> nd c zw hzw.1 hzw.2)
  simpa [cM] using h
lemma kg (μ:vs ℂ) [vO μ] [Cu μ] :
    ∀ᵐ zw ∂ μ.prod μ,zw.1≠zw.2:= by
  apply (xd (p:= fun zw:ℂ × ℂ=> zw.1≠zw.2)
    (wK vW v8).compl).mpr
  exact vr fun z=>
    (μ.ae_ne z).mono fun w hw=> hw.symm
lemma qd (ν:vs ℂ) [vn ν] [vO ν]
    (d:ℂ) :0 < cy ν d:= by
  have hp: ∀ᵐ zw ∂ ν.prod ν,0 < b6 d zw:= by
    filter_upwards [kg ν,kZ ν d] with zw hzw hd
    exact CA zero_lt_one (zc.mpr
      (div_ne_zero (vN.mpr hzw) (vN.mpr hd.2)))
  have hn:0≤cy ν d:= xA (ec d)
  apply lt_of_le_of_ne hn
  intro he
  have hz:b6 d=ᵐ[ν.prod ν] 0:=
    (integral_eq_zero_iff_of_nonneg (ec d)
      (kA ν d)).mp he.symm
  have hf: ∀ᵐ zw ∂ ν.prod ν,A4:= hp.and hz |>.mono fun zw h=> by
    simpa [h.2] using h.1
  simpa using (ae_iff.mp hf)
lemma pW (μ ν:vs ℂ) [vn μ]
    [vn ν] [vO μ] [vO ν]
    (c d:ℂ) (hc:c∈μ.support) :
    ¬ (∀ᵐ a ∂ μ,cM μ a c=cy ν d) := by
  intro he
  have ht:= qd ν d
  have hn: {a | cM μ a c < cy ν d} ∈nhds c:=
    (nc μ c).eventually (xp ht)
  have hpos:= (Measure.mem_support_iff_forall c).mp hc _ hn
  have hzero:μ {a | cM μ a c < cy ν d} =0:= by
    have hnot: ∀ᵐ a ∂ μ, ¬ cM μ a c < cy ν d:=
      he.mono fun a ha=> by simp [ha]
    simpa only [ae_iff,not_not,CK] using hnot
  exact (AL hpos) hzero
lemma ll (μ:vs ℂ) [Cu μ] :
    vq (fun ac:ℂ × ℂ=> cM μ ac.1 ac.2) := by
  have hm:vq (fun v: (ℂ × ℂ) × (ℂ × ℂ) =>
      b0 v.1.1 v.1.2 v.2) := by
    unfold b0
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable
lemma kG (ν:vs ℂ) [Cu ν] :
    vq (cy ν) := by
  have hm:vq (fun v:ℂ × (ℂ × ℂ) => b6 v.1 v.2) := by
    unfold b6
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable
def ls (a b c d z:ℂ) :ℂ:= b+ (c - a) * (d - b) / (z - a)
lemma o6 (a b c d z:ℂ) (hz:z≠a) :
    ls a b c d z - d= (d - b) * (c - z) / (z - a) := by
  unfold ls
  field_simp
  ring
lemma r1 (a b c d:ℂ) (zw:ℂ × ℂ) (hbd:b≠d)
    (hz:zw.1≠a) (hw:zw.2≠a) (hwc:zw.2≠c) :
    b6 d (ls a b c d zw.1,ls a b c d zw.2) =
      b0 a c zw:= by
  unfold b6 b0
  congr 2
  have hma:= vN.mpr hz
  have hwa:= vN.mpr hw
  have hc:= vN.mpr hwc.symm
  have hdb:= vN.mpr hbd.symm
  rw [o6 a b c d zw.2 hw]
  unfold ls
  field_simp
  ring
lemma kF (μ ν:vs ℂ) [Cu μ] [Cu ν] :
    w3 {v:ℂ × (ℂ × ℂ) |
      cM μ v.1 v.2.1=cy ν v.2.2} := by
  let p:ℂ × (ℂ × ℂ) → ℂ × ℂ:= fun v=> (v.1,v.2.1)
  let q:ℂ × (ℂ × ℂ) → ℂ:= fun v=> v.2.2
  have hp:vq p:= vW.prodMk (vW.comp v8)
  have hq:vq q:= v8.comp v8
  change w3 {v | ((fun w:ℂ × ℂ=> cM μ w.1 w.2) ∘ p) v=
    (cy ν ∘ q) v}
  exact wK ((ll μ).comp hp)
    ((kG ν).comp hq)
abbrev ag:= OnePoint ℂ
local instance:vt ag:= zX ag
local instance:wg ag:= ⟨wF⟩
lemma ax:xj ((↑) :ℂ → ag) :=
  xx.measurableEmbedding
def gF (a b c d:ℂ) :ag → ag:=
  y9 (b:ag) (fun z=> if z=a then w5
    else (ls a b c d z:ag))
@[simp] lemma tK (a b c d z:ℂ) (hz:z≠a) :
    gF a b c d (z:ag) = (ls a b c d z:ag) := by
  simp [gF,y9,hz]
@[simp] lemma tE (a b c d:ℂ) :
    gF a b c d (a:ag) =w5:= by
  simp [gF,y9]
@[simp] lemma ty (a b c d:ℂ) :
    gF a b c d w5= (b:ag) := wF
end WeakPinned.aF
namespace WeakPinned.aF
open TopologicalSpace
local instance:vt ag:= zX ag
local instance:wg ag:= ⟨wF⟩
instance sW:wT ag:= by
  let B:Ca (Ca ag) :=
    (fun U:Ca ℂ=> v2 '' U) '' countableBasis ℂ∪
      yk (fun n:ℕ=> (v2 '' yJ (0:ℂ) (n:vb))ᶜ)
  have hcount:B.Countable:= (countable_countableBasis ℂ).image _ |>.union (Set.countable_range _)
  have hbase:IsTopologicalBasis B:= by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · intro U hU
      rcases hU with ⟨V,hV,rfl⟩ | ⟨n,rfl⟩
      · exact Bp.mpr ((isBasis_countableBasis ℂ).isOpen hV)
      · exact AR.mpr ⟨Bg,isCompact_closedBall _ _⟩
    · intro a U ha hU
      induction a using y9 with
      | coe a=>
        have hp:IsOpen (v2 ⁻¹' U:Ca ℂ) := hU.preimage BF
        obtain ⟨V,hV,haV,uO⟩ := (isBasis_countableBasis ℂ).mem_nhds_iff.mp (hp.mem_nhds ha)
        refine ⟨v2 '' V,z6 ⟨V,hV,wF⟩,⟨a,haV,wF⟩,?_⟩
        rintro z ⟨w,hw,rfl⟩
        exact uO hw
      | infty=>
        have hc:= ((OnePoint.isOpen_iff_of_mem ha).mp hU).2
        obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall (0:ℂ)
        obtain ⟨n,hn⟩ := exists_nat_gt R
        refine ⟨(v2 '' yJ (0:ℂ) (n:vb))ᶜ,yM ⟨n,wF⟩,?_,?_⟩
        · exact AQ
        · intro z hz
          induction z using y9 with
          | infty=> exact ha
          | coe z=>
            by_contra hnot
            have hzR:= hR hnot
            have hzn:= Metric.closedBall_subset_closedBall hn.le hzR
            exact hz ⟨z,hzn,wF⟩
  exact hbase.secondCountableTopology hcount
lemma q0 {α:ℕ → vl ag} {β:vl ag}
    (hT:vo α vw (𝓝 β)) {U:Ca ag} (hU:IsOpen U) (b:ℝ≥0∞)
    (hbound: ∀ᶠ n in vw, (α n:vs ag) U≤b) :
    (β:vs ag) U≤b:= by
  have hp:= z5 hT hU
  exact hp.trans (liminf_le_of_frequently_le hbound.frequently)
lemma nK {α:ℕ → vl ag} {β:vl ag}
    (hT:vo α vw (𝓝 β)) (z:ag)
    (hsmall: ∀ ε:vb,0 < ε → ∃ U:Ca ag,IsOpen U ∧ z∈U ∧
      ∀ᶠ n in vw, (α n:vs ag) U≤vT ε) :
    (β:vs ag) {z}=0:= by
  apply w0 _ zero_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε hεtop
  have hεR: (0:vb) < ε:= by exact_mod_cast hε
  obtain ⟨U,hU,hz,hB⟩ := hsmall (ε:vb) hεR
  have hb:= q0 hT hU (vT (ε:vb)) hB
  rw [zm] at hb
  simpa only [xX] using (measure_mono (Set.singleton_subset_iff.mpr hz)).trans hb
theorem m5 {α:ℕ → vl ag} {β:vl ag}
    (hT:vo α vw (𝓝 β))
    (htail: ∀ ε:vb,0 < ε → ∃ R:vb, ∀ᶠ n in vw,
      (α n:vs ag) (v2 '' yJ (0:ℂ) R)ᶜ ≤vT ε)
    (hball: ∀ z:ℂ, ∀ ε:vb,0 < ε → ∃ r:vb,0 < r ∧ ∀ᶠ n in vw,
      (α n:vs ag) (v2 '' Metric.ball z r) ≤vT ε) :
    vO (β:vs ag) := by
  constructor
  intro z
  apply nK hT z
  intro ε hε
  induction z using y9 with
  | infty=>
    obtain ⟨R,hR⟩ := htail ε hε
    exact ⟨_,AR.mpr ⟨Bg,isCompact_closedBall _ _⟩,
      AQ,hR⟩
  | coe z=>
    obtain ⟨r,hr,hR⟩ := hball z ε hε
    exact ⟨_,Bp.mpr Metric.isOpen_ball,⟨z,Metric.mem_ball_self hr,wF⟩,hR⟩
def e3 (β:vl ag) :vs ℂ:=
  Measure.comap ((↑) :ℂ → ag) (β:vs ag)
lemma go (β:vl ag)
    (hinfty: (β:vs ag) {w5}=0) :vn (e3 β) := by
  constructor
  rw [e3,ax.comap_apply,Set.image_univ]
  have hh: (β:vs ag) (yk ((↑) :ℂ → ag))ᶜ=0:= by
    simpa only [Bs] using hinfty
  exact Cw (Set.subset_univ _) (by simpa only [← Set.compl_eq_univ_sdiff] using hh) |>.trans (measure_univ)
lemma g0 (β:vl ag) [vO (β:vs ag)] :
    vO (e3 β) := by
  constructor
  intro z
  rw [e3,ax.comap_apply,Set.image_singleton,A5]
lemma mz (β:vl ag)
    (hinfty: (β:vs ag) {w5}=0) :
    (e3 β).map ((↑) :ℂ → ag)=(β:vs ag) := by
  rw [e3,ax.map_comap]
  apply B7
  rw [ae_iff]
  change (β:vs ag) (yk ((↑) :ℂ → ag))ᶜ=0
  simpa only [Bs] using hinfty
end WeakPinned.aF
end
end
end
-- EnergyLaw
section
universe u1 u2
section
section
open MeasureTheory Filter
namespace WeakPinned.aF
abbrev dy (X:Type u1) := X × X × X × X
abbrev bK (X:Type u2) := dy X × ((X × X) × (X × X))
lemma r9 (μ ν:vs ℂ) [vn μ]
    [vn ν] [vO μ] [vO ν]
    (Q:vs (dy ℂ)) [vn Q]
    (hind:Q.map (fun q=> (q.1,q.2.2))=μ.prod (Q.map (fun q=> q.2.2)))
    (hsupp: ∀ᵐ q ∂ Q,q.2.2.1∈μ.support)
    (he: ∀ᵐ q ∂ Q,cM μ q.1 q.2.2.1=cy ν q.2.2.2) :A4:= by
  let τ:vs (ℂ × ℂ) := Q.map (fun q=> q.2.2)
  have:vn τ:= Measure.isProbabilityMeasure_map (by fun_prop)
  have hp:= kF μ ν
  have he': ∀ᵐ v ∂ μ.prod τ,cM μ v.1 v.2.1=cy ν v.2.2:= by
    rw [← hind]
    exact (yy (by fun_prop) hp).mpr he
  have hf: ∀ᵐ cd ∂ τ,∀ᵐ a ∂ μ,cM μ a cd.1=cy ν cd.2:=
    (Measure.ae_ae_comm hp).mp ((xd hp).mp he')
  have hs: ∀ᵐ cd ∂ τ,cd.1∈μ.support:=
    (yy (by fun_prop) (μ.isClosed_support.measurableSet.preimage vW)).mpr hsupp
  obtain ⟨cd,hc,hcd⟩ := (hs.and hf).exists
  exact pW μ ν cd.1 cd.2 hc hcd
lemma jQ (a b c d z v:ℂ) (hz:z≠a)
    (hp: (z-a)*(v-b)=(c-a)*(d-b)) :v=ls a b c d z:= by
  unfold ls
  have hh:v-b=(c-a)*(d-b)/(z-a) := (eq_div_iff (vN.mpr hz)).mpr (by simpa [xn] using hp)
  linear_combination hh
lemma n4 (μ ν:vs ℂ) [vn μ]
    [vn ν] [vO μ]
    (Q:vs (dy ℂ)) (R:vs (bK ℂ))
    [vn Q] [vn R]
    (he:R.map xb=Q)
    (hm:R.map (fun r=> (r.1,(r.2.1.1,r.2.2.1)))=Q.prod (μ.prod μ))
    (hbd: ∀ᵐ q ∂ Q,q.2.1≠q.2.2.2)
    (hz: ∀ᵐ r ∂ R,(r.2.1.1-r.1.1)*(r.2.1.2-r.1.2.1)=
      (r.1.2.2.1-r.1.1)*(r.1.2.2.2-r.1.2.1))
    (hw: ∀ᵐ r ∂ R,(r.2.2.1-r.1.1)*(r.2.2.2-r.1.2.1)=
      (r.1.2.2.1-r.1.1)*(r.1.2.2.2-r.1.2.1)) :
    ∀ᵐ r ∂ R,b0 r.1.1 r.1.2.2.1 (r.2.1.1,r.2.2.1)=
      b6 r.1.2.2.2 (r.2.1.2,r.2.2.2) := by
  have hpred:w3 {p:dy ℂ × (ℂ × ℂ) |
      p.2.1≠p.1.1 ∧ p.2.2≠p.1.1 ∧ p.2.2≠p.1.2.2.1} := by
    measurability
  have hpair: ∀ᵐ p ∂ Q.prod (μ.prod μ),
      p.2.1≠p.1.1 ∧ p.2.2≠p.1.1 ∧ p.2.2≠p.1.2.2.1:= by
    rw [xd hpred]
    exact vr fun e=> by
      filter_upwards [kZ μ e.1,kZ μ e.2.2.1] with zw ha hc
      exact ⟨ha.1,ha.2,hc.2⟩
  rw [← hm] at hpair
  have hp:= (yy (by fun_prop) hpred).mp hpair
  have hd: ∀ᵐ r ∂ R,r.1.2.1≠r.1.2.2.2:= by
    rw [← he] at hbd
    exact (yy vW.aemeasurable (by measurability)).mp hbd
  filter_upwards [hp,hd,hz,hw] with r hp hd hz hw
  have hz':= jQ r.1.1 r.1.2.1 r.1.2.2.1 r.1.2.2.2 _ _ hp.1 hz
  have hw':= jQ r.1.1 r.1.2.1 r.1.2.2.1 r.1.2.2.2 _ _ hp.2.1 hw
  have hh:= (r1 r.1.1 r.1.2.1 r.1.2.2.1 r.1.2.2.2
    (r.2.1.1,r.2.2.1) hd hp.1 hp.2.1 hp.2.2).symm
  simpa only [← hz',← hw'] using hh
lemma n3 (μ ν:vs ℂ) [vn μ]
    [vn ν] (Q:vs (dy ℂ)) (R:vs (bK ℂ))
    [vn Q] [vn R]
    (hm₁:R.map (fun r=> (r.1,(r.2.1.1,r.2.2.1)))=Q.prod (μ.prod μ))
    (hm₂:R.map (fun r=> (r.1,(r.2.1.2,r.2.2.2)))=Q.prod (ν.prod ν))
    (hk: ∀ᵐ r ∂ R,b0 r.1.1 r.1.2.2.1 (r.2.1.1,r.2.2.1)=
      b6 r.1.2.2.2 (r.2.1.2,r.2.2.2)) :
    ∀ᵐ q ∂ Q,cM μ q.1 q.2.2.1=cy ν q.2.2.2:= by
  apply kp R Q (μ.prod μ) (ν.prod ν) xb
    (fun r=> (r.2.1.1,r.2.2.1)) (fun r=> (r.2.1.2,r.2.2.2))
    (by fun_prop) (by fun_prop) (by fun_prop) hm₁ hm₂
    (fun p=> b0 p.1.1 p.1.2.2.1 p.2)
    (fun p=> b6 p.1.2.2.2 p.2) ?_ ?_ ?_ ?_ hk
  · unfold b0; fun_prop
  · unfold b6; fun_prop
  · intro p
    rw [vF,vS (i0 _ _ _)]
    exact iZ _ _ _
  · intro p
    rw [vF,vS (ec _ _)]
    exact iF _ _
end WeakPinned.aF
end
end
end
-- MixtureLaw
section
universe u1 u2 u3
section
section
open MeasureTheory Filter
namespace WeakPinned.aF
variable {I:Type u1} {V:Type u2} {X:Type u3} [vd I] [vd V]
def ci (w:I → vb) (p:I → V → vb) (r:I × V) :vb:= w r.1*p r.1 r.2
def b8 (w:I → vb) (p:I → V → vb) (r:I × V × V × V) :vb:=
  w r.1*p r.1 r.2.1*p r.1 r.2.2.1*p r.1 r.2.2.2
lemma m2 (w:I → vb) (p:I → V → vb)
    (hw: ∑ i,w i=1) (hp: ∀ i,∑ x,p i x=1) : ∑ r,ci w p r=1:= by
  simp only [ci,wc,← vi,hp,w8,hw]
lemma qc (w:I → vb) (p:I → V → vb)
    (hw: ∑ i,w i=1) (hp: ∀ i,∑ x,p i x=1) : ∑ r,b8 w p r=1:= by
  simp only [b8,wc,← vi,hp,w8,hw]
def f7 (s:I → V) (bl bt:V → X) (r:I × V) :dy X:=
  (bl (s r.1),bt (s r.1),bl r.2,bt r.2)
def ey (s:I → V) (bl bt:V → X) (r:I × V × V × V) :bK X:=
  (f7 s bl bt (r.1,r.2.1),((bl r.2.2.1,bt r.2.2.1),(bl r.2.2.2,bt r.2.2.2)))
lemma qW (w:I → vb) (p:I → V → vb) (F:I → V → vb) (g h:V → vb) :
    (∑ r,b8 w p r*(F r.1 r.2.1*g r.2.2.1*h r.2.2.2))=
      ∑ i,w i*(∑ y,p i y*F i y)*(∑ z,p i z*g z)*(∑ z,p i z*h z) := by
  simp only [b8,wc]
  apply vc wF
  intro i _
  calc
    _= ∑ y,∑ z,∑ t,(w i*p i y*F i y)*(p i z*g z)*(p i t*h t) := by
      apply vc wF; intro y _
      apply vc wF; intro z _
      apply vc wF; intro t _
      ring
    _= (∑ y,w i*(p i y*F i y))*(∑ z,p i z*g z)*(∑ t,p i t*h t) := by
      simp only [← vi,← vz]
      simp only [w1]
      rw [← vi]
      ring
    _=_:= by rw [← vi]
lemma fF (p:V → vb) (f:V → vb) (H:vb)
    (hp: ∀ x,0≤p x) (hpsum: ∑ x,p x=1) (hf: ∀ x,|f x|≤H) :
    |∑ x,p x*f x|≤H:= by
  calc
    _≤ ∑ x,|p x*f x| := wk _ _
    _= ∑ x,p x*|f x| := by simp only [yb,vS (hp _)]
    _≤ ∑ x,p x*H:= ve (fun x _=> va (hf x) (hp x))
    _=H:= by rw [← vz,hpsum,wM]
lemma qK (gS o7 lU oI q5 rP:vb) (hm₂: |o7|≤rP) (hA₁: |lU|≤q5) :
    |gS*o7-lU*oI|≤rP*|gS-lU|+q5*|o7-oI| := by
  calc
    _= |(gS-lU)*o7+lU*(o7-oI)| := by congr 1; ring
    _≤ |(gS-lU)*o7|+|lU*(o7-oI)| := Cy _ _
    _≤_:= by rw [yb,yb]; nlinarith [vU (gS-lU),vU (o7-oI)]
lemma kI (w:I → vb) (p:I → V → vb) (F:I → V → vb)
    (g h:V → vb) (lU oI C q5 rP:vb)
    (hw: ∀ i,0≤w i) (hp: ∀ i x,0≤p i x) (hpsum: ∀ i,∑ x,p i x=1)
    (hC:0≤C) (hF: ∀ i x,|F i x|≤C) (hh: ∀ x,|h x|≤rP)
    (hA₁: |lU|≤q5) :
    |(∑ r,b8 w p r*(F r.1 r.2.1*g r.2.2.1*h r.2.2.2))-
      (∑ r,ci w p r*F r.1 r.2)*lU*oI|≤
      C*(rP*(∑ i,w i*|(∑ z,p i z*g z)-lU|)+q5*(∑ i,w i*|(∑ z,p i z*h z)-oI|)) := by
  let M:= fun i=> ∑ y,p i y*F i y
  let G:= fun i=> ∑ z,p i z*g z
  let H:= fun i=> ∑ z,p i z*h z
  have uD (i) : |M i|≤C:= fF _ _ _ (hp i) (hpsum i) (hF i)
  rw [qW]
  have he: (∑ r,ci w p r*F r.1 r.2)=∑ i,w i*M i:= by
    simp only [ci,wc,M,vi,w1]
  rw [he]
  change |(∑ i,w i*M i*G i*H i)-(∑ i,w i*M i)*lU*oI|≤_
  simp only [vz,← vy]
  calc
    _≤ ∑ i,|w i*M i*G i*H i-w i*M i*lU*oI| := wk _ _
    _= ∑ i,w i*|M i| *|G i*H i-lU*oI| := by
      apply vc wF; intro i _
      rw [show w i*M i*G i*H i-w i*M i*lU*oI=w i*M i*(G i*H i-lU*oI) by ring]
      rw [yb,yb,vS (hw i)]
    _≤ ∑ i,w i*C*(rP*|G i-lU|+q5*|H i-oI|) := by
      apply ve
      intro i _
      apply mul_le_mul
      · exact va (uD i) (hw i)
      · exact qK _ _ _ _ _ _ (fF _ _ _ (hp i) (hpsum i) hh) hA₁
      · exact vU _
      · exact vk (hw i) hC
    _=_:= by simp only [vi,← vg,G,H]; apply vc wF; intros; ring
end WeakPinned.aF
end
end
section
end
end
-- ProductFormula
section
universe u1 u2 u3 u4
section
section
open NumberField
namespace WeakPinned.aT
variable {K:Type u1} [xF K]
variable [vD K]
lemma nq (z:K) (hz:z≠0) :
    (∑ v:vx K, (v.mult:vb) *vj (v z)) +
      ∑ᶠ v:vQ K,vj (v z) =0:= by
  have hi: ∀ v:vx K,0 < v z:= fun _=> InfinitePlace.pos_iff.mpr hz
  have hf: ∀ v:vQ K,0 < v z:= fun _=> FinitePlace.pos_iff.mpr hz
  have h:= wC vj (NumberField.prod_abs_eq_one hz)
  rw [ya (zJ.mpr fun v _=> pow_ne_zero _ (hi v).ne')
    (finprod_ne_zero fun v=> (hf v).ne'),Real.log_prod (fun v _=> pow_ne_zero _ (hi v).ne'),
    Real.log_finprod hf,Real.log_one] at h
  simpa only [Real.log_pow] using h
def bs (v:vx K) :vb:=
  (v.mult:vb) /w4 ℚ K
lemma jl: ∑ v:vx K,bs v=1:= by
  classical
  unfold bs
  rw [← w2, ← Nat.cast_sum,InfinitePlace.sum_mult_eq,div_self]
  exact_mod_cast (Cx (R:= ℚ) (M:= K)).ne'
lemma eT (v:vx K) :0≤bs v:= by
  unfold bs
  positivity
lemma l1 {ι:Type u2} [Bc ι] (z:ι → K)
    (hz: ∀ i,z i≠0) :
    {v:vQ K | ∃ i,v (z i) ≠1}.Finite:= by
  have he: {v:vQ K | ∃ i,v (z i) ≠1} =
      ⋃ i,Function.mulSupport (fun v:vQ K=> v (z i)) := by
    ext v
    simp
  rw [he]
  exact Set.finite_iUnion (fun i=> FinitePlace.hasFiniteMulSupport (hz i))
omit [vD K] in
lemma f0 (v:Ao K vb) (a b:K) (ha:a≠0) (hb:b≠0) :
    -vj (v a) + -vj (v b) = -vj (v (a*b)) := by
  rw [BU,ya (v.pos ha).ne' (v.pos hb).ne']
  ring
lemma jR {F:Type u3} [xF F] (a b c d t:F)
    (ha:c≠a) (h: (c-a)*(d-b)=t) :d=b+t/(c-a) := by
  have h':d-b=t/(c-a) := (eq_div_iff (vN.mpr ha)).mpr
    (by simpa [xn] using h)
  rw [← h']
  ring
lemma pb {F:Type u4} [xF F] (a b c d z w t:F)
    (hc:c≠a) (hz:z≠a)
    (hcd: (c-a)*(d-b)=t) (hzw: (z-a)*(w-b)=t) :
    w-d=t* (c-z) / ((z-a)*(c-a)) := by
  rw [jR a b c d t hc hcd,jR a b z w t hz hzw]
  field_simp
  ring
lemma pH (v:vQ K) {x y z:K}
    (_hxy:x≠y) (_hyz:y≠z) (hxz:x≠z) :
    Bo (-vj (v (x-y))) (-vj (v (y-z))) ≤ -vj (v (x-z)) := by
  have h:= v.add_le (x-y) (y-z)
  rw [sub_add_sub_cancel] at h
  have hp:0 < v (x-z) := FinitePlace.pos_iff.mpr (vN.mpr hxz)
  have hl:= yB hp h
  by_cases hc:v (x-y) ≤v (y-z)
  · rw [xW hc] at hl
    exact (zS _ _).trans (CC hl)
  · rw [xH (zb hc)] at hl
    exact (yp _ _).trans (CC hl)
lemma gT (z:K) (hz:z≠0) :
    (∑ v:vx K,bs v* (-vj (v z))) +
      (w4 ℚ K:vb)⁻¹ * ∑ᶠ v:vQ K, -vj (v z) =0:= by
  have hh:= nq z hz
  simp only [bs,w6]
  rw [finsum_neg_distrib]
  have he: (∑ v:vx K, (v.mult:vb) * (w4 ℚ K:vb)⁻¹ * (-vj (v z))) =
      -(w4 ℚ K:vb)⁻¹ * ∑ v:vx K, (v.mult:vb) *vj (v z) := by
    rw [vi]
    apply vc wF
    intro v _
    ring
  rw [he]
  linear_combination -(w4 ℚ K:vb)⁻¹ *hh
end WeakPinned.aT
end
end
end
-- az
section
universe u1 u2 u3
section
section
open NumberField
section
open MeasureTheory
namespace WeakPinned.az
variable {P:Type u1} [vd P] [vh P]
structure ap (P:Type u2) where
  au:P → P → vb
  symm: ∀ x y,au x y=au y x
  th: ∀ x y z,x≠y → y≠z → x≠z →
    Bo (au x y) (au y z) ≤au x z
namespace ap
variable (d:ap P)
def cr (r:vb) (x y:P) :Prop:= x=y ∨ r≤d.au x y
instance (r:vb) (x y:P) :Ag (d.cr r x y) := xv _
omit [vd P] [vh P] in
lemma lA (r:vb) (x:P) :d.cr r x x:= z6 wF
omit [vd P] [vh P] in
lemma rG {r:vb} {x y:P} (h:d.cr r x y) :d.cr r y x:= by
  rcases h with h | h
  · exact z6 h.symm
  · exact yM (by simpa only [d.symm y x] using h)
omit [vd P] in
lemma qq {r:vb} {x y z:P} (hxy:d.cr r x y) (hyz:d.cr r y z) :
    d.cr r x z:= by
  by_cases ai:x=y
  · subst y; exact hyz
  by_cases aj:y=z
  · subst z; exact hxy
  by_cases tR:x=z
  · exact z6 tR
  exact yM ((BT (hxy.resolve_left ai) (hyz.resolve_left aj)).trans
    (d.th x y z ai aj tR))
omit [vd P] [vh P] in
lemma rF {r t:vb} (htr:t≤r) {x y:P} (h:d.cr r x y) :
    d.cr t x y:= h.imp_right (htr.trans ·)
def bq (r:vb) (x:P) :u0 P:= uZ.filter (d.cr r x)
omit [vh P] in
@[simp] lemma cl (r:vb) (x y:P) :y∈d.bq r x ↔ d.cr r x y:= by
  simp [bq]
omit [vh P] in
@[simp] lemma c0 (r:vb) (x:P) :x∈d.bq r x:= by
  simp [lA]
lemma ed {r:vb} {x y:P} (h:d.cr r x y) :d.bq r x=d.bq r y:= by
  ext z
  simp only [cl]
  exact ⟨fun hz=> d.qq (d.rG h) hz,fun hz=> d.qq h hz⟩
omit [vh P] in
lemma iU {r t:vb} (htr:t≤r) (x:P) :d.bq r x⊆d.bq t x:= by
  intro z hz
  exact (d.cl t x z).mpr (d.rF htr ((d.cl r x z).mp hz))
def bH (r:vb) :u0 (u0 P) := uZ.image (d.bq r)
@[simp] lemma iV (r:vb) (C:u0 P) :C∈d.bH r ↔ ∃ x,d.bq r x=C:= by
  simp [bH]
lemma c2 (r:vb) (x:P) :d.bq r x∈d.bH r:= by simp
lemma cL {r:vb} {C:u0 P} (hC:C∈d.bH r) {x:P} (hx:x∈C) :
    C=d.bq r x:= by
  obtain ⟨z,rfl⟩ := (d.iV r C).mp hC
  exact d.ed ((d.cl r z x).mp hx)
lemma rb {r:vb} {C D:u0 P} (hC:C∈d.bH r)
    (hD:D∈d.bH r) (hne:C≠D) :AC C D:= by
  apply wI.mpr
  intro x hx hd
  exact hne ((d.cL hC hx).trans (d.cL hD hd).symm)
lemma rc (r:vb) (x y:P) :
    (∑ C∈d.bH r, (if x∈C ∧ y∈C then (1:vb) else 0)) =
      if d.cr r x y then 1 else 0:= by
  have h: ∀ C∈d.bH r, (if x∈C ∧ y∈C then (1:vb) else 0) =
      if C=d.bq r x then (if d.cr r x y then 1 else 0) else 0:= by
    intro C hC
    by_cases hx:x∈C
    · rw [d.cL hC hx]
      simp [d.lA]
    · have hne:C≠d.bq r x:= by intro he; apply hx; simpa [he] using d.c0 r x
      simp [hx,hne]
  rw [vc wF h]
  simp [d.c2 r x]
def bo (r:vb) :u0 (u0 P) :=
  (d.bH r).filter (fun C=> uY P < 2*C.card)
@[simp] lemma dh (r:vb) (C:u0 P) :C∈d.bo r ↔
    C∈d.bH r ∧ uY P < 2*C.card:= by simp [bo]
lemma gU {r:vb} {C D:u0 P} (hC:C∈d.bo r)
    (hD:D∈d.bo r) :C=D:= by
  rw [d.dh] at hC hD
  by_contra hne
  have hd:= d.rb hC.1 hD.1 hne
  have hc:= wl (C∪D)
  rw [Finset.card_union_of_disjoint hd] at hc
  omega
def fJ (r:vb) :u0 P:= (d.bo r).biUnion id
lemma g1 {r:vb} {C:u0 P} (hC:C∈d.bo r) :d.fJ r=C:= by
  have he:d.bo r= {C} := Bd fun D=> by
    simp only [ym]
    exact ⟨fun hd=> d.gU hd hC,fun hd=> hd ▸ hC⟩
  simp [fJ,he]
def ex (r:vb) :Multiset (u0 P) :=
  ((d.bH r).filter (fun C=> ¬uY P < 2*C.card)).val+
  ((d.bo r).val.map (fun C=> Cᶜ))
def cz (f:u0 P → vb) (r:vb) :vb:= ((d.ex r).map f).sum
def bc (r:vb) (x y:P) :vb:=
  d.cz (fun C=> if x∈C ∧ y∈C then 1 else 0) r
def cb (r:vb) :vb:= if (d.bo r).Nonempty then 1 else 0
def al (r:vb) (x:P) :vb:=
  if (d.bo r).Nonempty ∧ x∉d.fJ r then 1 else 0
lemma kR (f:u0 P → vb) (r:vb) :
    d.cz f r= (∑ C∈d.bH r,f C) +
      ∑ C∈d.bo r, (f Cᶜ - f C) := by
  classical
  simp only [cz,ex,AY,A0,
    AZ,Finset.sum,wr]
  change (∑ C∈ (d.bH r).filter (fun C=> ¬uY P < 2*C.card),f C) +
    (∑ C∈d.bo r,f Cᶜ) = (∑ C∈d.bH r,f C) +
      ∑ C∈d.bo r, (f Cᶜ - f C)
  rw [vy]
  have hh:= Finset.sum_filter_add_sum_filter_not (d.bH r)
    (fun C=> uY P < 2*C.card) f
  change (∑ C∈d.bo r,f C) +_=_ at hh
  linarith
lemma cD (r:vb) (x y:P) :
    d.bc r x y= (if d.cr r x y then 1 else 0) -
      d.cb r+d.al r x+d.al r y:= by
  unfold bc
  rw [d.kR,d.rc]
  unfold cb al
  by_cases hg: (d.bo r).Nonempty
  · obtain ⟨G,hG⟩ := hg
    have he:d.bo r= {G} := Bd fun C=> by
      simp only [ym]
      exact ⟨fun hc=> d.gU hc hG,fun hc=> hc ▸ hG⟩
    rw [d.g1 hG]
    have hg: (d.bo r).Nonempty:= ⟨G,hG⟩
    simp only [he,xR,AT]
    by_cases hx:x∈G <;> by_cases hy:y∈G <;> simp [hx,hy]
    ring
  · have he:d.bo r= ∅ := wv.mp hg
    simp [he]
lemma iw (r:vb) : (d.bo r).Nonempty ↔
    ∃ x:P, ∃ C:u0 P,uY P < 2*C.card ∧ ∀ y∈C,d.cr r x y:= by
  constructor
  · rintro ⟨C,hC⟩
    obtain ⟨hC,hc⟩ := (d.dh r C).mp hC
    obtain ⟨x,rfl⟩ := (d.iV r C).mp hC
    exact ⟨x,d.bq r x,hc,fun y hy=> (d.cl r x y).mp hy⟩
  · rintro ⟨x,C,hc,hC⟩
    have hsub:C⊆d.bq r x:= fun y hy=> (d.cl r x y).mpr (hC y hy)
    refine ⟨d.bq r x, (d.dh r _).mpr ⟨d.c2 r x, ?_⟩⟩
    have:= vZ hsub
    omega
lemma s4 {r t:vb} (htr:t≤r) (hr: (d.bo r).Nonempty) :
    (d.bo t).Nonempty:= by
  rw [d.iw] at hr ⊢
  obtain ⟨x,C,hc,hC⟩ := hr
  exact ⟨x,C,hc,fun y hy=> d.rF htr (hC y hy)⟩
lemma qF:z2 {r:vb | (d.bo r).Nonempty} := by
  simp_rw [d.iw,zt]
  apply yx
  intro x
  apply yx
  intro C
  simp only [Aa]
  apply Be
  · by_cases h:uY P < 2*C.card <;> simp [h]
  · simp_rw [yO]
    apply yC
    intro y
    apply yC
    intro hy
    by_cases hxy:x=y
    · simp [cr,hxy]
    · simp only [cr,hxy,zi]
      exact Cd Bw zL
def bF:vb:= ∑ x, ∑ y, |d.au x y|
omit [vh P] in
lemma fP:0≤d.bF:= by unfold bF; positivity
omit [vh P] in
lemma b1 (x y:P) : |d.au x y| ≤d.bF:= by
  have hx: (∑ y, |d.au x y|) ≤d.bF:=
    yn (fun z _=> vp (fun w _=> vU (d.au z w)))
      (vG x)
  exact (yn (fun z _=> vU (d.au x z)) (vG y)).trans hx
omit [vh P] in
lemma e1 {r:vb} (hr:r≤ -d.bF) (x:P) :d.bq r x=uZ:= by
  ext y
  simp only [cl,vG,iff_true]
  exact yM (hr.trans (yW.mp (d.b1 x y)).1)
omit [vh P] in
lemma gh {r:vb} (hr:d.bF < r) (x:P) :d.bq r x= {x} := by
  ext y
  simp only [cl,cr,ym]
  have hh: ¬r≤d.au x y:= zk.mpr ((yW.mp (d.b1 x y)).2.trans_lt hr)
  simp [hh,Ak]
lemma j7 (hn:2≤uY P) {r:vb} (hr:r≤ -d.bF) :
    (d.bo r).Nonempty:= by
  have:Nonempty P:= wh.mp (by omega)
  obtain ⟨x⟩ := ‹Nonempty P›
  refine ⟨uZ, (d.dh r _).mpr ⟨?_, ?_⟩⟩
  · exact (d.iV r _).mpr ⟨x,d.e1 hr x⟩
  · simp only [vK]
    omega
lemma ek (hn:2≤uY P) {r:vb} (hr: (d.bo r).Nonempty) :
    r≤d.bF:= by
  by_contra! h
  obtain ⟨C,hC⟩ := hr
  obtain ⟨hC,hc⟩ := (d.dh r C).mp hC
  obtain ⟨x,rfl⟩ := (d.iV r C).mp hC
  rw [d.gh h x,Finset.card_singleton] at hc
  omega
def M:vb:= sSup {r:vb | (d.bo r).Nonempty}
lemma fK (hn:2≤uY P) (r:vb) :
    (d.bo r).Nonempty ↔ r≤d.M:= by
  have hne:BP {t:vb | (d.bo t).Nonempty} := ⟨-d.bF,d.j7 hn xP⟩
  have hbd:Bb {t:vb | (d.bo t).Nonempty} := ⟨d.bF,fun t ht=> d.ek hn ht⟩
  exact ⟨fun hr=> AH hbd hr,fun hr=>
    d.s4 hr (d.qF.csSup_mem hne hbd)⟩
lemma q6 (hn:2≤uY P) : -d.bF≤d.M ∧ d.M≤d.bF:= by
  constructor
  · exact (d.fK hn _).mp (d.j7 hn xP)
  · exact d.ek hn ((d.fK hn _).mpr xP)
omit [vh P] in
lemma eJ (x:P) :vq (fun r:vb=> d.bq r x) := by
  apply B3.mpr
  intro y
  simp only [cl,cr]
  exact vE.or (xw.mp (xq xt vE))
lemma gR:vq d.bH:= by
  have hm:vq (fun r:vb=> fun x:P=> d.bq r x) :=
    AK.mpr (d.eJ)
  exact (vX (fun f:P → u0 P=> uZ.image f)).comp hm
lemma eV:vq d.bo:=
  (vX (fun s:u0 (u0 P) =>
    s.filter (fun C:u0 P=> uY P < 2*C.card))).comp d.gR
lemma pS:vq d.fJ:=
  (vX (fun s:u0 (u0 P) => s.biUnion id)).comp d.eV
lemma jA:vq d.cb:=
  (vX (fun s:u0 (u0 P) => if s.Nonempty then (1:vb) else 0)).comp
    d.eV
lemma dF (x:P) :vq (fun r=> d.al r x) := by
  have hm:vq (fun r:vb=> (d.bo r,d.fJ r)) :=
    d.eV.prodMk d.pS
  exact (vX
    (fun st:u0 (u0 P) × u0 P=> if st.1.Nonempty ∧ x∉st.2 then (1:vb) else 0)).comp hm
lemma lp (x y:P) :vq (fun r=> d.bc r x y) := by
  have hm:vq (fun r:vb=> if d.cr r x y then (1:vb) else 0) := by
    apply zg _ vE vE
    apply xw.mpr
    exact vE.or (xw.mp (xq xt vE))
  have ht:vq (fun r=>
      (if d.cr r x y then (1:vb) else 0) - d.cb r+
        d.al r x+d.al r y) :=
    ((hm.sub d.jA).add (d.dF x)).add
      (d.dF y)
  simpa only [cD] using ht
lemma bP (r:vb) (x:P) :
    0≤d.al r x ∧ d.al r x≤1:= by
  unfold al
  split_ifs <;> norm_num
lemma di (r:vb) (x y:P) :
    0≤d.bc r x y ∧ d.bc r x y≤2:= by
  have lo:0≤d.bc r x y:= by
    unfold bc cz
    apply Multiset.sum_nonneg
    intro t ht
    obtain ⟨C,hC,rfl⟩ := CW.mp ht
    split_ifs <;> norm_num
  refine ⟨lo, ?_⟩
  rw [cD]
  have hx:= (d.bP r x).2
  have hy:= (d.bP r y).2
  by_cases hg: (d.bo r).Nonempty
  · simp only [cb,hg,xr]
    split_ifs <;> linarith
  · simp [cb,al,hg]
    split_ifs <;> norm_num
lemma fw (hn:2≤uY P) {r:vb} (hr:r≤ -d.bF)
    (x:P) :d.al r x=0:= by
  have hg:uZ∈d.bo r:= (d.dh r _).mpr ⟨
    (d.iV r _).mpr ⟨x,d.e1 hr x⟩,by simp only [vK]; omega⟩
  simp [al,d.g1 hg]
lemma fa (hn:2≤uY P) {r:vb} (hr:d.bF < r)
    (x:P) :d.al r x=0:= by
  have hg: ¬(d.bo r).Nonempty:= fun hg=> zk.mpr hr (d.ek hn hg)
  simp [al,hg]
lemma mW (hn:2≤uY P) {r:vb} (hr:r≤ -d.bF)
    (x y:P) :d.bc r x y=0:= by
  have hxy:d.cr r x y:= yM (hr.trans (yW.mp (d.b1 x y)).1)
  simp [cD,cb,d.j7 hn hr,
    d.fw hn hr,hxy]
lemma mc (hn:2≤uY P) {r:vb} (hr:d.bF < r)
    (x y:P) (hxy:x≠y) :d.bc r x y=0:= by
  have hg: ¬(d.bo r).Nonempty:= fun hg=> zk.mpr hr (d.ek hn hg)
  have hs: ¬d.cr r x y:= by
    simp only [cr,hxy,zi]
    exact zk.mpr ((yW.mp (d.b1 x y)).2.trans_lt hr)
  simp [cD,cb,hg,hs,d.fa hn hr]
def ao (x:P) :vb:= ∫ r:vb,d.al r x
def aY (x y:P) (_:x≠y) :vb:= ∫ r:vb,d.bc r x y
lemma cm {f:vb → vb} {a b C:vb}
    (hm:vq f) (hb: ∀ r, ‖f r‖ ≤C)
    (hz: ∀ r∉xU a b,f r=0) :vA f:= by
  have hi:yh f (xU a b) :=
    zF zj hm.aestronglyMeasurable C
      (vr hb)
  have he: (xU a b).indicator f=f:= by
    apply Set.indicator_eq_self.mpr
    intro r hr
    by_contra hn
    exact hr (hz r hn)
  simpa only [he] using hi.integrable_indicator yP
lemma cV (hn:2≤uY P) (x:P) :
    ∀ r∉xU (-d.bF) d.bF,d.al r x=0:= by
  intro r hr
  by_cases hlo:r≤ -d.bF
  · exact d.fw hn hlo x
  · exact d.fa hn
      (wn (fun hhi=> hr ⟨zb hlo,hhi⟩)) x
lemma eC (hn:2≤uY P) (x y:P) (hxy:x≠y) :
    ∀ r∉xU (-d.bF) d.bF,d.bc r x y=0:= by
  intro r hr
  by_cases hlo:r≤ -d.bF
  · exact d.mW hn hlo x y
  · exact d.mc hn
      (wn (fun hhi=> hr ⟨zb hlo,hhi⟩)) x y hxy
lemma bm (hn:2≤uY P) (x:P) :
    vA (fun r=> d.al r x) := by
  apply cm (d.dF x) (C:= 1)
  · intro r
    rw [vF,vS (d.bP r x).1]
    exact (d.bP r x).2
  · exact d.cV hn x
lemma c3 (hn:2≤uY P) (x y:P) (hxy:x≠y) :
    vA (fun r=> d.bc r x y) := by
  apply cm (d.lp x y) (C:= 2)
  · intro r
    rw [vF,vS (d.di r x y).1]
    exact (d.di r x y).2
  · exact d.eC hn x y hxy
lemma lO {R a:vb} (hR:0≤R) (ha:a∈xU (-R) R) :
    (∫ r:vb in xU (-R) R,if r≤a then (1:vb) else 0) =a+R:= by
  rw [integral_Icc_eq_integral_Ioc, ← wD (by linarith: -R≤R)]
  change (∫ r:vb in (-R)..R, {r:vb | r≤a}.indicator (fun _=> (1:vb)) r) =a+R
  rw [intervalIntegral.integral_indicator ha,AS]
  simp
lemma eg (hn:2≤uY P) (x y:P) (hxy:x≠y) :
    d.au x y=d.M+d.aY x y hxy - d.ao x - d.ao y:= by
  let I:= xU (-d.bF) d.bF
  have hoc:yh (fun r:vb=> if r≤d.au x y then (1:vb) else 0) I:= by
    apply zF zj
      ((vE.ite (xq xt vE)
        vE).aestronglyMeasurable) 1
    exact vr (fun r=> by split_ifs <;> norm_num)
  have hgc:yh (fun r:vb=> if r≤d.M then (1:vb) else 0) I:= by
    apply zF zj
      ((vE.ite (xq xt vE)
        vE).aestronglyMeasurable) 1
    exact vr (fun r=> by split_ifs <;> norm_num)
  have hs:yh (fun r:vb=> (if r≤d.au x y then (1:vb) else 0) -
      (if r≤d.M then (1:vb) else 0)) I:= hoc.sub hgc
  have hx:= (d.bm hn x).integrableOn (s:= I)
  have hy:= (d.bm hn y).integrableOn (s:= I)
  have ha:yh (fun r:vb=> (if r≤d.au x y then (1:vb) else 0) -
      (if r≤d.M then (1:vb) else 0) +d.al r x) I:= hs.add hx
  have he: (∫ r in I,d.bc r x y) =
      (∫ r in I,if r≤d.au x y then (1:vb) else 0) -
      (∫ r in I,if r≤d.M then (1:vb) else 0) +
      (∫ r in I,d.al r x) + (∫ r in I,d.al r y) := by
    calc
      _= ∫ r in I, ((if r≤d.au x y then (1:vb) else 0) -
          (if r≤d.M then 1 else 0) +d.al r x+d.al r y) := by
        apply setIntegral_congr_fun yP
        intro r _
        simp only [cD,cr,hxy,zi,cb,
          d.fK hn]
      _=_:= by rw [v1 ha hy,v1 hs hx,yV hoc hgc]
  rw [xe (d.eC hn x y hxy)] at he
  rw [xe (d.cV hn x),
    xe (d.cV hn y)] at he
  change d.aY x y hxy=_ at he
  dsimp only [I] at he
  rw [lO d.fP (yW.mp (d.b1 x y)),
    lO d.fP (d.q6 hn)] at he
  change d.aY x y hxy=_ - _+d.ao x+d.ao y at he
  linarith
lemma bS (x:P) :0≤d.ao x:=
  xA (fun r=> (d.bP r x).1)
lemma fb (x y:P) (hxy:x≠y) :0≤d.aY x y hxy:=
  xA (fun r=> (d.di r x y).1)
lemma d7 {f:vb → vb} {R C:vb} (hR:0≤R)
    (hi:vA f) (hb: ∀ r,f r≤C)
    (hz: ∀ r∉xU (-R) R,f r=0) : (∫ r,f r) ≤2*R*C:= by
  rw [← xe hz]
  have hh:= wP (hi.integrableOn (s:= xU (-R) R))
    (xI (s:= xU (-R) R) (μ:= AP)
      (C:= C) (zj.ne)) (fun r=> hb r)
  rw [setIntegral_const] at hh
  simp only [A8,zW,Bl,
    wE (by linarith:0≤R+R),x8] at hh
  nlinarith
lemma pf (hn:2≤uY P) (x:P) :d.ao x≤2*d.bF:= by
  have hh:= d7 d.fP (d.bm hn x)
    (fun r=> (d.bP r x).2) (d.cV hn x)
  change d.ao x≤_ at hh
  simpa only [w8] using hh
lemma kL (hn:2≤uY P) (x y:P) (hxy:x≠y) :
    d.aY x y hxy≤4*d.bF:= by
  have hh:= d7 d.fP (d.c3 hn x y hxy)
    (fun r=> (d.di r x y).2) (d.eC hn x y hxy)
  change d.aY x y hxy≤_ at hh
  linarith
lemma qt (hn:2≤uY P) (hzero: ∀ x y,d.au x y=0) :
    d.M=0 ∧ (∀ x,d.ao x=0) ∧
      (∀ x y (hxy:x≠y),d.aY x y hxy=0) := by
  have hr:d.bF=0:= by simp [bF,hzero]
  refine ⟨?_, ?_, ?_⟩
  · have:= d.q6 hn
    rw [hr] at this
    linarith [this.1,this.2]
  · intro x
    have:= d.pf hn x
    rw [hr] at this
    linarith [d.bS x]
  · intro x y hxy
    have:= d.kL hn x y hxy
    rw [hr] at this
    linarith [d.fb x y hxy]
section Param
variable {Ω:Type u3} [vt Ω] (D:Ω → ap P)
  (hD: ∀ x y,vq (fun ω=> (D ω).au x y))
  (R:Ω → vb) (hR:vq R)
include hD hR
omit [vh P] in
lemma l9 (x:P) :vq (fun ω=> (D ω).bq (R ω) x) := by
  apply B3.mpr
  intro y
  simp only [cl,cr]
  exact vE.or (xw.mp (xq hR (hD x y)))
lemma eA:vq (fun ω=> (D ω).bH (R ω)) := by
  have hm:vq (fun ω=> fun x:P=> (D ω).bq (R ω) x) :=
    AK.mpr (l9 D hD R hR)
  exact (vX (fun f:P → u0 P=> uZ.image f)).comp hm
lemma ds:vq (fun ω=> (D ω).bo (R ω)) :=
  (vX (fun s:u0 (u0 P) =>
    s.filter (fun C:u0 P=> uY P < 2*C.card))).comp
      (eA D hD R hR)
lemma ln:vq (fun ω=> (D ω).fJ (R ω)) :=
  (vX (fun s:u0 (u0 P) => s.biUnion id)).comp
    (ds D hD R hR)
lemma gI:vq (fun ω=> (D ω).cb (R ω)) :=
  (vX (fun s:u0 (u0 P) => if s.Nonempty then (1:vb) else 0)).comp
    (ds D hD R hR)
lemma cX (x:P) :vq (fun ω=> (D ω).al (R ω) x) := by
  have hm:= (ds D hD R hR).prodMk (ln D hD R hR)
  exact (vX
    (fun st:u0 (u0 P) × u0 P=> if st.1.Nonempty ∧ x∉st.2 then (1:vb) else 0)).comp hm
lemma ig (x y:P) :vq (fun ω=> (D ω).bc (R ω) x y) := by
  have hm:vq (fun ω=> if (D ω).cr (R ω) x y then (1:vb) else 0) := by
    apply zg _ vE vE
    apply xw.mpr
    exact vE.or (xw.mp (xq hR (hD x y)))
  have hh:vq (fun ω=> (if (D ω).cr (R ω) x y then (1:vb) else 0) -
      (D ω).cb (R ω) + (D ω).al (R ω) x+ (D ω).al (R ω) y) :=
    ((hm.sub (gI D hD R hR)).add
    (cX D hD R hR x)).add
    (cX D hD R hR y)
  simpa only [cD,wG,BL] using hh
omit hR
lemma dN (x:P) :vq (fun ω=> (D ω).ao x) := by
  have hm:vq (fun p:Ω × vb=> (D p.1).al p.2 x) :=
    cX (P:= P) (Ω:= Ω × vb) (fun p:Ω × vb=> D p.1)
      (fun x y=> (hD x y).comp vW) xN v8 x
  simpa only [ao] using hm.stronglyMeasurable.integral_prod_right.measurable
lemma en (x y:P) (hxy:x≠y) :
    vq (fun ω=> (D ω).aY x y hxy) := by
  have hm:vq (fun p:Ω × vb=> (D p.1).bc p.2 x y) :=
    ig (P:= P) (Ω:= Ω × vb) (fun p:Ω × vb=> D p.1)
      (fun x y=> (hD x y).comp vW) xN v8 x y
  simpa only [aY] using hm.stronglyMeasurable.integral_prod_right.measurable
lemma oh (hn:2≤uY P) :vq (fun ω=> (D ω).M) := by
  obtain ⟨x,hx,y,hy,hxy⟩ := xK.mp (show 1 < (uZ:u0 P).card by simpa using (show 1 < uY P by omega))
  have hh:= (((hD x y).sub (en D hD x y hxy)).add
    (dN D hD x)).add (dN D hD y)
  have he: (fun ω=> (D ω).au x y - (D ω).aY x y hxy+
      (D ω).ao x+ (D ω).ao y) = (fun ω=> (D ω).M) := by
    funext ω
    have:= (D ω).eg hn x y hxy
    linarith
  change vq (fun ω=> (D ω).au x y - (D ω).aY x y hxy+
      (D ω).ao x+ (D ω).ao y) at hh
  rwa [he] at hh
variable {μ:vs Ω} (hi: ∀ x y,vA (fun ω=> (D ω).au x y) μ)
include hi
omit [vh P] in
omit hD in
lemma dq:vA (fun ω=> (D ω).bF) μ:= by
  unfold bF
  exact vv _ (fun x _=> vv _ (fun y _=> (hi x y).abs))
lemma cc (hn:2≤uY P) (x:P) :
    vA (fun ω=> (D ω).ao x) μ:= by
  apply AV ((dq D hi).const_mul 2)
    (dN D hD x).aestronglyMeasurable
  filter_upwards with ω
  rw [vF,vS ((D ω).bS x)]
  exact (D ω).pf hn x
lemma em (hn:2≤uY P) (x y:P) (hxy:x≠y) :
    vA (fun ω=> (D ω).aY x y hxy) μ:= by
  apply AV ((dq D hi).const_mul 4)
    (en D hD x y hxy).aestronglyMeasurable
  filter_upwards with ω
  rw [vF,vS ((D ω).fb x y hxy)]
  exact (D ω).kL hn x y hxy
lemma ob (hn:2≤uY P) :vA (fun ω=> (D ω).M) μ:= by
  apply AV (dq D hi) (oh D hD hn).aestronglyMeasurable
  filter_upwards with ω
  rw [vF]
  exact yW.mpr ((D ω).q6 hn)
lemma kB (hn:2≤uY P) (x y:P) (hxy:x≠y) :
    (∫ ω, (D ω).au x y ∂μ) =
      (∫ ω, (D ω).M ∂μ) + (∫ ω, (D ω).aY x y hxy ∂μ) -
      (∫ ω, (D ω).ao x ∂μ) - (∫ ω, (D ω).ao y ∂μ) := by
  have hiM:= ob D hD hi hn
  have hiL:= em D hD hi hn x y hxy
  have hix:= cc D hD hi hn x
  have hiy:= cc D hD hi hn y
  calc
    _= ∫ ω, (D ω).M+ (D ω).aY x y hxy - (D ω).ao x - (D ω).ao y ∂μ:= by
      apply wY
      exact vr (fun ω=> (D ω).eg hn x y hxy)
    _=_:= by
      have ai:vA (fun ω=> (D ω).M+ (D ω).aY x y hxy) μ:= hiM.add hiL
      have aj:vA (fun ω=> (D ω).M+ (D ω).aY x y hxy - (D ω).ao x) μ:= ai.sub hix
      rw [yV aj hiy,yV ai hix,v1 hiM hiL]
end Param
end ap
end WeakPinned.az
end
end
end
end
-- RandomGrids
section
universe u1 u2 u3
section
section
open NumberField
section
open MeasureTheory
section
open MeasureTheory
open scoped ENNReal
namespace WeakPinned.a6
def jr (l s x:vb) :ℤ:= ⌊(x-s)/l⌋
def dO (l s x y:vb) :vb:= if jr l s x=jr l s y then 1 else 0
lemma tn {l:vb} (hl:0 < l) (s x:vb) :
    jr l (s+l) x=jr l s x - 1:= by
  unfold jr
  rw [show (x-(s+l))/l= (x-s)/l - 1 by field_simp; ring]
  exact Int.floor_sub_one _
lemma nR {l:vb} (hl:0 < l) (x y:vb) :
    xS (fun s=> dO l s x y) l:= by
  intro s
  simp [dO,tn hl]
lemma tf (l s x y:vb) :dO l s x y=dO l s y x:= by
  simp only [dO,Ak]
lemma gu (l x y:vb) :vq (fun s=> dO l s x y) := by
  apply zg _ vE vE
  exact wK
    (((vE.sub xt).div_const l).floor)
    (((vE.sub xt).div_const l).floor)
lemma qx {l x s:vb} (hl:0 < l) (hs:s∈xg x (x+l)) :
    jr l s x= -1:= by
  apply CU.mpr
  constructor
  · apply (wq hl).mpr
    norm_num
    linarith [hs.2]
  · apply (xf hl).mpr
    norm_num
    linarith [hs.1]
lemma ov {l x y s:vb} (hl:0 < l) (hxy:x≤y)
    (hs:s∈xg x (x+l)) :dO l s x y=if y < s then 1 else 0:= by
  have he:jr l s y= -1 ↔ y < s:= by
    simp only [jr,CU]
    constructor
    · intro h
      have:= (xf hl).mp h.2
      norm_num at this
      linarith
    · intro h
      constructor
      · apply (wq hl).mpr
        norm_num
        linarith [hs.2]
      · apply (xf hl).mpr
        norm_num
        linarith
  simp only [dO,qx hl hs,Ak (a:= (-1:ℤ))]
  simp only [he]
lemma lT {l:vb} (hl:0 < l) (x y:vb) :
    (∫ s:vb in xg 0 l,dO l s x y) =y0 0 (l-|x-y|) := by
  wlog hxy:x≤y
  · simpa only [tf l _ x y,xV x y] using this hl y x (zb hxy)
  have hp:= (nR hl x y).intervalIntegral_add_eq 0 x
  simp only [xX] at hp
  rw [wD hl.le,
    wD (by linarith:x≤x+l)] at hp
  rw [hp]
  have he: (∫ s:vb in xg x (x+l),dO l s x y) =
      ∫ s:vb in xg x (x+l),if y < s then (1:vb) else 0:= by
    apply setIntegral_congr_fun xi
    intro s hs
    exact ov hl hxy hs
  rw [he]
  change (∫ s:vb in xg x (x+l), (AG y).indicator (fun _=> (1:vb)) s) =_
  rw [setIntegral_indicator AJ]
  rw [show xg x (x+l) ∩AG y=xg y (x+l) by
    ext s; simp only [CJ,z9,Set.mem_Ioi]; constructor
    · rintro ⟨⟨ai,aj⟩,tR⟩; exact ⟨tR,aj⟩
    · intro h; exact ⟨⟨hxy.trans_lt h.1,h.2⟩,h.1⟩]
  rw [setIntegral_const]
  simp only [A8,xQ,x8,w8,zN]
  rw [Bv (Ay.mpr hxy)]
  rw [max_comm]
  congr 1
  ring
lemma iD (l x y a b:vb) :
    yh (fun s=> dO l s x y) (xg a b) := by
  apply zF measure_Ioc_lt_top (gu l x y).aestronglyMeasurable 1
  exact vr (fun s=> by unfold dO; split_ifs <;> norm_num)
lemma jg {l:vb} (hl:0 < l) {s x y:vb}
    (h:jr l s x=jr l s y) : |x-y| < l:= by
  have hx:= zO ((x-s)/l)
  have hy:= yo ((y-s)/l)
  have hx':= zO ((y-s)/l)
  have hy':= yo ((x-s)/l)
  change (jr l s x:vb) ≤ (x-s)/l at hx
  change (y-s)/l < (jr l s y:vb) +1 at hy
  change (jr l s y:vb) ≤ (y-s)/l at hx'
  change (x-s)/l < (jr l s x:vb) +1 at hy'
  rw [h] at hx hy'
  rw [abs_lt]
  constructor
  · have: (y-s)/l < (x-s)/l+1:= by linarith
    have hh:= (xf hl).mp this
    field_simp at hh
    linarith
  · have: (x-s)/l < (y-s)/l+1:= by linarith
    have hh:= (xf hl).mp this
    field_simp at hh
    linarith
lemma q9 {l:vb} (hl:0 < l) (s x:vb) (b:ℤ) :
    jr (2*l) (s+b*l) x= (jr l s x-b)/2:= by
  unfold jr
  rw [show (x-(s+b*l))/(2*l) = ((x-s)/l-b)/2 by field_simp; ring]
  have hh:= Int.floor_div_natCast (((x-s)/l)-(b:vb)) 2
  norm_num only [Nat.cast_ofNat,Int.floor_sub_intCast] at hh
  exact hh
lemma mR {l:vb} (hl:0 < l) (s x y:vb) (b:ℤ)
    (h:jr l s x=jr l s y) :jr (2*l) (s+b*l) x=jr (2*l) (s+b*l) y:= by
  rw [q9 hl,q9 hl,h]
def aQ (l:vb) :vs vb:=
  (vT l)⁻¹ • AP.restrict (xg 0 l)
lemma cW {l:vb} (hl:0 < l) :
    vn (aQ l) := by
  constructor
  simp only [aQ,B8,Measure.restrict_apply zh,
    Set.univ_inter,xQ,y1,x8]
  exact ENNReal.inv_mul_cancel (AL (ENNReal.ofReal_pos.mpr hl)) wO
instance sU (l:vb) :yf (aQ l) := by
  by_cases hl:0 < l
  · let:= cW hl
    infer_instance
  · have hz:aQ l=0:= by
      simp [aQ,Set.Ioc_eq_empty_of_le (BW.mp hl)]
    rw [hz]
    infer_instance
lemma lD (l:vb) :
    (AP.restrict (xg 0 l)).map (fun x=> x+l) =
      AP.restrict (xg l (l+l)) := by
  have hh:= (measurePreserving_add_right AP l).restrict_preimage
    (xi (a:= l) (b:= l+l))
  have he: (fun x:vb=> x+l) ⁻¹' xg l (l+l) =xg 0 l:= by
    ext x
    simp only [Set.mem_preimage,z9]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  rw [he] at hh
  exact hh.map_eq
open ProbabilityTheory in
def fU (l:vb) :vs vb:= bernoulliMeasure 0 l ⟨1/2,by norm_num⟩
instance k6 (l:vb) :vn (fU l) := by
  unfold fU
  infer_instance
lemma nN (l:vb) :
    fU l= (2:ℝ≥0∞)⁻¹ • AE 0+ (2:ℝ≥0∞)⁻¹ • AE l:= by
  simp only [fU,ProbabilityTheory.bernoulliMeasure_def]
  rw [← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul]
  congr 2
  · rw [← zm]
    change vT ((1:vb)/2) =_
    rw [Bm (by norm_num)]
    norm_num
  · rw [← zm]
    change vT (1-(1:vb)/2) =_
    norm_num only [show (1-(1:vb)/2) =1/2 by norm_num]
    rw [Bm (by norm_num)]
    norm_num
lemma rN {l:vb} (hl:0 < l) :
    (aQ l).conv (fU l) =aQ (2*l) := by
  rw [nN,Measure.conv_add,Measure.conv_smul_right,
    Measure.conv_smul_right,Measure.conv_dirac_zero,Measure.conv_dirac]
  rw [aQ,Measure.map_smul,lD]
  have hu:xg 0 l∪xg l (l+l) =xg 0 (2*l) := by
    rw [Set.Ioc_union_Ioc_eq_Ioc hl.le (by linarith)]
    congr 1; linarith
  have hd:AC (xg 0 l) (xg l (l+l)) :=
    Set.disjoint_left.mpr (by intro x ai aj; exact (BX ai.2) aj.1)
  rw [BG,BG, ← smul_add, ← Measure.restrict_union hd xi,hu]
  congr 1
  rw [ze (by norm_num: (0:ℝ) ≤2)]
  norm_num [ENNReal.mul_inv]
def d2:ℕ → vs vb
  | 0=> aQ 1
  | n+1=> fU (2^n)
instance rZ (n:ℕ) :vn (d2 n) := by
  cases n with
  | zero=> exact cW zero_lt_one
  | succ n=> exact k6 _
def dZ:vs (ℕ → vb) := Measure.infinitePi d2
instance tk:vn dZ:= by
  unfold dZ
  infer_instance
def eY (n:ℕ) (ω:ℕ → vb) :vb:= ∑ i∈AD (n+1),ω i
lemma ce (n:ℕ) :vq (eY n) := by
  exact B0 _ (fun i _=> y6 i)
lemma tx (ω:ℕ → vb) :eY 0 ω=ω 0:= by simp [eY]
lemma ow (n:ℕ) (ω:ℕ → vb) :
    eY (n+1) ω=eY n ω+ω (n+1) := by simp [eY,Finset.sum_range_succ]
lemma ss (n:ℕ) :dZ.map (eY n) =aQ (2^n) := by
  induction n with
  | zero=>
      simp only [pow_zero]
      rw [show eY 0= (fun ω=> ω 0) by funext ω; exact tx ω]
      exact z4 d2 0
  | succ n ih=>
      have hind:= ProbabilityTheory.iIndepFun_infinitePi
        (P:= d2) (X:= fun _=> id) (fun _=> xt)
      have hi:= hind.indepFun_finsetSum_of_notMem
        (fun i=> y6 i) (s:= AD (n+1)) (i:= n+1) (by simp)
      have he: (∑ j∈AD (n+1), (fun ω:ℕ → vb=> id (ω j))) =eY n:= by
        funext ω
        simp [eY]
      rw [he] at hi
      have hm:= hi.map_add_eq_map_conv_map₀ (ce n).aemeasurable
        (y6 (n+1)).aemeasurable
      change dZ.map (fun ω=> eY n ω+ω (n+1)) =_ at hm
      simp only [← ow] at hm
      change dZ.map (eY (n+1)) = (dZ.map (eY n)).conv ((Measure.infinitePi d2).map (fun f=> f (n+1))) at hm
      rw [ih,z4 d2 (n+1)] at hm
      rw [d2,rN (by positivity)] at hm
      simpa only [pow_succ,xn (2^n) (2:vb)] using hm
lemma kD {l:vb} (hl:0 < l) (x y:vb) :
    (∫ s,dO l s x y ∂aQ l) =y0 0 (1-|x-y|/l) := by
  rw [aQ,Bf,lT hl]
  simp only [Cr,wE hl.le,x8]
  rw [CN _ _ (inv_nonneg.mpr hl.le),v9]
  congr 1
  field_simp
lemma l4 (n:ℕ) (x y:vb) :
    (∫ ω,dO (2^n) (eY n ω) x y ∂dZ) =
      y0 0 (1-|x-y|/(2^n)) := by
  rw [← Cv (ce n).aemeasurable
    (gu (2^n) x y).aestronglyMeasurable,ss]
  exact kD (by positivity) x y
lemma iP {l:vb} (hl:0 < l) (k:ℕ) (x y:vb) :
    (∫ s in xg 0 (k*l),dO l s x y) = (k:vb)*y0 0 (l-|x-y|) := by
  have hh:= (nR hl x y).intervalIntegral_add_zsmul_eq (k:ℤ) 0
    (fun a b=> ⟨iD l x y a b,iD l x y b a⟩)
  simp only [xX,zsmul_eq_mul,Int.cast_natCast,
    wD (by positivity: (0:ℝ) ≤k*l),
    wD hl.le,lT hl] at hh
  exact hh
lemma mE (n:ℕ) (x y:vb) :
    (∫ ω,dO ((2:vb)^(- (n:ℤ))) (eY 0 ω) x y ∂dZ) =
      y0 0 (1-|x-y|/((2:vb)^(- (n:ℤ)))) := by
  rw [← Cv (ce 0).aemeasurable
    (gu _ x y).aestronglyMeasurable,ss]
  simp only [pow_zero,aQ,Cq,inv_one,Af]
  have hl:0 < (2:vb)^(-(n:ℤ)) := by positivity
  have he: ((2^n:ℕ):vb)*(2:vb)^(-(n:ℤ)) =1:= by
    simp [zpow_neg,zT]
  have hh:= iP hl (2^n) x y
  rw [he] at hh
  rw [hh,CN _ _ (by positivity: (0:ℝ) ≤ ((2^n:ℕ):ℝ)),v9]
  congr 1
  simp only [Nat.cast_pow,Nat.cast_ofNat,zpow_neg,zT,div_inv_eq_mul]
  field_simp
lemma rR (l:vb) : ∀ᵐ x ∂fU l,x=0 ∨ x=l:= by
  rw [nN]
  simp only [ae_add_measure_iff]
  constructor
  · apply AW
    exact (ae_dirac_iff (by measurability)).mpr (z6 wF)
  · apply AW
    exact (ae_dirac_iff (by measurability)).mpr (yM wF)
lemma oO (n:ℕ) :
    ∀ᵐ ω ∂dZ,ω (n+1) =0 ∨ ω (n+1) = (2:vb)^n:= by
  have hh: ∀ᵐ x ∂d2 (n+1),x=0 ∨ x= (2:vb)^n:= rR _
  apply ae_of_ae_map (μ:= dZ) (f:= fun ω:ℕ → vb=> ω (n+1))
    (p:= fun x:vb=> x=0 ∨ x= (2:vb)^n) (y6 (n+1)).aemeasurable
  simpa only [dZ,z4] using hh
lemma ra (n:ℕ) (x y:vb) :
    ∀ᵐ ω ∂dZ,jr (2^n) (eY n ω) x=jr (2^n) (eY n ω) y →
      jr (2^(n+1)) (eY (n+1) ω) x=jr (2^(n+1)) (eY (n+1) ω) y:= by
  filter_upwards [oO n] with ω hω
  intro h
  rcases hω with hω | hω
  · simpa only [ow,hω,pow_succ,xn (2^n) (2:vb),
      Int.cast_zero,wS,wQ] using mR (by positivity) (eY n ω) x y 0 h
  · simpa only [ow,hω,pow_succ,xn (2^n) (2:vb),
      Int.cast_one,wM] using mR (by positivity) (eY n ω) x y 1 h
abbrev bB:= (ℕ → vb) × (ℕ → vb)
def aE:vs bB:= dZ.prod dZ
instance sX:vn aE:= by
  unfold aE
  infer_instance
def dj (m:ℤ) (ω:ℕ → vb) :vb:= eY m.toNat ω
def aM (m:ℤ) (ω:bB) (x y:vb × vb) :Prop:=
  jr ((2:vb)^m) (dj m ω.1) x.1=jr ((2:vb)^m) (dj m ω.1) y.1 ∧
  jr ((2:vb)^m) (dj m ω.2) x.2=jr ((2:vb)^m) (dj m ω.2) y.2
lemma de (m:ℤ) (x y:vb × vb) :
    w3 {ω | aM m ω x y} := by
  unfold aM jr dj
  apply Cn
  · exact wK
      (((vE.sub ((ce _).comp vW)).div_const _).floor)
      (((vE.sub ((ce _).comp vW)).div_const _).floor)
  · exact wK
      (((vE.sub ((ce _).comp v8)).div_const _).floor)
      (((vE.sub ((ce _).comp v8)).div_const _).floor)
lemma gq (m:ℤ) (x y:vb) :
    (∫ ω,dO ((2:vb)^m) (dj m ω) x y ∂dZ) =
      y0 0 (1-|x-y|/((2:vb)^m)) := by
  cases m with
  | ofNat n=>
      change (∫ ω,dO ((2:vb)^(n:ℤ)) (eY n ω) x y ∂dZ) =
        y0 0 (1-|x-y|/((2:vb)^(n:ℤ)))
      simpa only [zT] using l4 n x y
  | negSucc n=>
      simpa [dj,Int.negSucc_eq,y4] using
        mE (n+1) x y
lemma iE (m:ℤ) (x y:vb × vb) :
    aE.real {ω | aM m ω x y} =
      y0 0 (1-|x.1-y.1|/((2:vb)^m)) *y0 0 (1-|x.2-y.2|/((2:vb)^m)) := by
  rw [← integral_indicator_one (de m x y)]
  have he: (fun ω:bB=> zD {ω | aM m ω x y} 1 ω) =
      (fun ω=> dO ((2:vb)^m) (dj m ω.1) x.1 y.1*
        dO ((2:vb)^m) (dj m ω.2) x.2 y.2) := by
    funext ω
    simp only [zD,yi,aM,dO,Pi.one_apply]
    by_cases ai:jr ((2:vb)^m) (dj m ω.1) x.1=jr ((2:vb)^m) (dj m ω.1) y.1 <;>
      by_cases aj:jr ((2:vb)^m) (dj m ω.2) x.2=jr ((2:vb)^m) (dj m ω.2) y.2 <;>
      simp [ai,aj]
  rw [he,aE,integral_prod_mul (fun ω:ℕ → vb=> dO ((2:vb)^m) (dj m ω) x.1 y.1)
    (fun ω:ℕ → vb=> dO ((2:vb)^m) (dj m ω) x.2 y.2),
    gq,gq]
lemma o3 {a b:vb} (ha:0≤a) (hb:0≤b) :
    1 - y0 0 (1-a) *y0 0 (1-b) ≤a+b:= by
  by_cases ha':a≤1
  · by_cases hb':b≤1
    · rw [xW (by linarith),xW (by linarith)]
      nlinarith [vk ha hb]
    · rw [xH (show 1-b≤0 by linarith)]
      nlinarith
  · rw [xH (by linarith)]
    nlinarith
lemma fy (m:ℤ) (x y:vb × vb) :
    aE.real {ω | ¬ aM m ω x y} ≤
      (|x.1-y.1|+|x.2-y.2|)/((2:vb)^m) := by
  change aE.real {ω | aM m ω x y}ᶜ ≤_
  rw [measureReal_compl (de m x y),yX,
    iE,add_div]
  exact o3 (by positivity) (by positivity)
lemma cS (x y:vb × vb) :
    ∀ᵐ ω ∂aE, ∃ n:ℕ,aM n ω x y:= by
  rw [ae_iff]
  apply (measureReal_eq_zero_iff).mp
  apply w0 _ (measureReal_nonneg)
  have hb (n:ℕ) :aE.real {ω | ¬ ∃ n:ℕ,aM n ω x y} ≤
      (|x.1-y.1|+|x.2-y.2|)/((2:vb)^n) := by
    refine (measureReal_mono (s₂:= {ω | ¬ aM (n:ℤ) ω x y})
      (by intro ω h hn; exact h ⟨n,hn⟩)).trans ?_
    simpa only [zT] using fy (n:ℤ) x y
  exact le_of_tendsto_of_tendsto' vY
    (vY.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num: (1:ℝ)<2))) hb
lemma lH (m:ℤ) (x y:vb) :
    ∀ᵐ ω ∂dZ,jr ((2:vb)^m) (dj m ω) x=jr ((2:vb)^m) (dj m ω) y →
      jr ((2:vb)^(m+1)) (dj (m+1) ω) x=jr ((2:vb)^(m+1)) (dj (m+1) ω) y:= by
  by_cases hm:0≤ m
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [show (n:ℤ)+1= ((n+1:ℕ):ℤ) by omega]
    simpa only [dj,Int.toNat_natCast,zT] using ra n x y
  · have hm':m+1≤0:= by omega
    filter_upwards with ω
    intro h
    simp only [dj,y4 (by omega:m≤0)] at h
    have hh:= mR (by positivity:0 < (2:ℝ)^m) (eY 0 ω) x y 0
    simpa only [dj,y4 (by omega:m≤0),
      y4 hm',zpow_add₀ (by norm_num: (2:ℝ)≠0),zpow_one,
      xn ((2:vb)^m) (2:vb),Int.cast_zero,wS,wQ] using hh h
lemma eX (m:ℤ) (x y:vb × vb) :
    ∀ᵐ ω ∂aE,aM m ω x y → aM (m+1) ω x y:= by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (lH m x.1 y.1),
    Measure.quasiMeasurePreserving_snd.ae (lH m x.2 y.2)] with ω hx hy
  exact fun h=> ⟨hx h.1,hy h.2⟩
lemma sQ (m:ℤ) (ω:bB) (x y:vb × vb) :
    aM m ω x y ↔ aM m ω y x:= by simp [aM,Ak]
lemma sj (m:ℤ) (ω:bB) (x y z:vb × vb)
    (hxy:aM m ω x y) (hyz:aM m ω y z) :aM m ω x z:=
  ⟨hxy.1.trans hyz.1,hxy.2.trans hyz.2⟩
lemma kQ (ω:bB) {x y:vb × vb} (hxy:x≠y) :
    BddBelow {m:ℤ | aM m ω x y} := by
  have bound {a b:vb} (h:a≠b) (f:ℤ → vb) :
      BddBelow {m:ℤ | jr ((2:vb)^m) (f m) a=jr ((2:vb)^m) (f m) b} := by
    obtain ⟨k,hk⟩ := Co (abs_pos.mpr (vN.mpr h)) (by norm_num: (1:ℝ)<2)
    refine ⟨k,fun m hm=> ?_⟩
    have hh:= jg (by positivity:0 < (2:ℝ)^m) hm
    exact (zpow_le_zpow_iff_right₀ (by norm_num: (1:ℝ)<2)).mp (hk.1.trans hh.le)
  by_cases ai:x.1=y.1
  · have aj:x.2≠y.2:= fun aj=> hxy (zK ai aj)
    exact (bound aj (fun m=> dj m ω.2)).mono (fun _ h=> h.2)
  · exact (bound ai (fun m=> dj m ω.1)).mono (fun _ h=> h.1)
def bg (ω:bB) (x y:vb × vb) :ℤ:= sInf {m | aM m ω x y}
def aW (ω:bB) (x y:vb × vb) :vb:=
  -(bg ω x y:vb) *vj 2
lemma r7 (ω:bB) (x y:vb × vb) :
    bg ω x y=bg ω y x:= by
  unfold bg
  congr 1
  ext m
  exact sQ m ω x y
lemma lr {ω:bB} {x y:vb × vb} (hxy:x≠y)
    (he: ∃ m,aM m ω x y) :aM (bg ω x y) ω x y:=
  Int.csInf_mem he (kQ ω hxy)
lemma g6 {ω:bB} {x y:vb × vb} (hxy:x≠y)
    {m:ℤ} (hm:aM m ω x y) :bg ω x y≤ m:=
  csInf_le (kQ ω hxy) hm
lemma dv {ω:bB} {x y:vb × vb} (hxy:x≠y)
    (he: ∃ m,aM m ω x y)
    (hn: ∀ m,aM m ω x y → aM (m+1) ω x y) (m:ℤ) :
    aM m ω x y ↔ bg ω x y≤ m:= by
  constructor
  · exact g6 hxy
  · intro hm
    have hmono:Monotone (fun k=> aM k ω x y) := monotone_int_of_le_succ hn
    exact hmono hm (lr hxy he)
lemma lQ {ω:bB} {x y:vb × vb} (hxy:x≠y) (m:ℤ) :
    bg ω x y=m ↔
      (aM m ω x y ∧ ∀ k:ℤ,k < m → ¬ aM k ω x y) ∨
      (m=0 ∧ ¬ ∃ k:ℤ,aM k ω x y) := by
  by_cases he: ∃ k,aM k ω x y
  · have hs:= lr hxy he
    constructor
    · intro h
      left
      rw [h] at hs
      refine ⟨hs,fun k hk hks=> ?_⟩
      have hh:= g6 hxy hks
      omega
    · rintro (⟨hm,hmin⟩ | ⟨_,hn⟩)
      · apply w0 (g6 hxy hm)
        by_contra h
        exact hmin _ (by omega) hs
      · exact Au (hn he)
  · have hz:bg ω x y=0:= by
      unfold bg
      rw [show {m | aM m ω x y} = ∅ by ext m; simp only [yi,Set.mem_empty_iff_false]; exact iff_false_intro (fun h=> he ⟨m,h⟩)]
      exact Int.csInf_empty
    simp only [hz]
    constructor
    · intro hm
      exact yM ⟨hm.symm,he⟩
    · rintro (⟨hm,_⟩ | ⟨rfl,_⟩)
      · exact Au (he ⟨m,hm⟩)
      · rfl
lemma b3 {x y:vb × vb} (hxy:x≠y) :
    vq (fun ω=> bg ω x y) := by
  apply BA
  intro m
  change w3 {ω | bg ω x y=m}
  have he: {ω:bB | bg ω x y=m} =
      ({ω | aM m ω x y} ∩ {ω | ∀ k < m, ¬aM k ω x y}) ∪
      ({ω | m=0} ∩ {ω | ¬∃ k,aM k ω x y}) := by
    ext ω
    exact lQ hxy m
  rw [he]
  apply MeasurableSet.union
  · apply (de m x y).inter
    have he: {ω:bB | ∀ k < m, ¬aM k ω x y} =
        ⋂ k:ℤ, ⋂ (_:k < m), {ω:bB | aM k ω x y}ᶜ := by
      ext ω
      simp
    rw [he]
    exact wx fun k=>
      wx fun (_:k < m) => (de k x y).compl
  · apply (Cm (m=0)).inter
    have he: {ω:bB | ¬∃ k,aM k ω x y} =
        (⋃ k:ℤ, {ω:bB | aM k ω x y})ᶜ := by
      ext ω
      simp
    rw [he]
    exact (z3 fun k=> de k x y).compl
lemma g5 {x y:vb × vb} (hxy:x≠y) :
    vq (fun ω=> aW ω x y) := by
  exact (((yH (fun n:ℤ=> (n:vb))).comp (b3 hxy)).neg).mul_const _
lemma n8 {x y z:vb × vb} (hxy:x≠y) (hyz:y≠z) (hxz:x≠z) :
    ∀ᵐ ω ∂aE,Bo (aW ω x y) (aW ω y z) ≤aW ω x z:= by
  have hn: ∀ᵐ ω ∂aE, ∀ m:ℤ,
      (aM m ω x y → aM (m+1) ω x y) ∧
      (aM m ω y z → aM (m+1) ω y z) := by
    rw [ae_all_iff]
    intro m
    filter_upwards [eX m x y,eX m y z] with ω ai aj using ⟨ai,aj⟩
  filter_upwards [cS x y,cS y z,hn] with ω ai aj hn
  have ub: ∃ m:ℤ,aM m ω x y:= by obtain ⟨n,hn⟩ := ai; exact ⟨n,hn⟩
  have uc: ∃ m:ℤ,aM m ω y z:= by obtain ⟨n,hn⟩ := aj; exact ⟨n,hn⟩
  have hm:bg ω x z≤y0 (bg ω x y) (bg ω y z) := by
    apply g6 hxz
    apply sj _ ω x y z
    · exact (dv hxy ub (fun m=> (hn m).1) _).mpr (xG _ _)
    · exact (dv hyz uc (fun m=> (hn m).2) _).mpr (xs _ _)
  have hlog:0 < vj 2:= xE (by norm_num)
  unfold aW
  have hm': (bg ω x z:vb) ≤y0 (bg ω x y:vb) (bg ω y z:vb) := by exact_mod_cast hm
  by_cases hl: (bg ω x y:vb) ≤bg ω y z
  · rw [xW hl] at hm'
    apply (zS _ _).trans
    nlinarith
  · rw [xH (zb hl)] at hm'
    apply (yp _ _).trans
    nlinarith
lemma ri {x y:vb × vb} (hxy:x≠y) {R:vb} (hR:0 < R)
    (hgap:R≤ |x.1-y.1|+|x.2-y.2|) :
    ∀ᵐ ω ∂aE,aW ω x y+vj R≤vj 2:= by
  filter_upwards [cS x y] with ω he
  obtain ⟨n,hn⟩ := he
  have hs:= lr hxy ⟨n,hn⟩
  have ai:= jg (by positivity:0 < (2:ℝ)^(bg ω x y)) hs.1
  have aj:= jg (by positivity:0 < (2:ℝ)^(bg ω x y)) hs.2
  have hr:R≤2*(2:vb)^(bg ω x y) := by linarith
  have hh:= yB hR hr
  rw [ya (by norm_num: (2:ℝ)≠0) (by positivity),Bu] at hh
  unfold aW
  linarith
lemma pA {x y:vb × vb} (hxy:x≠y) {R:vb} (hR:0 < R)
    (hgap: |x.1-y.1|+|x.2-y.2| ≤2*R) (u:vb) :
    aE.real {ω | aW ω x y+vj R < -u} ≤4*vB (-u) := by
  obtain ⟨m,hm⟩ := Co (x1 hR (xD u))
    (by norm_num: (1:ℝ)<2)
  have hl:0 < vj 2:= xE (by norm_num)
  have hm₁: (m:vb)*vj 2≤vj R+u:= by
    have hh:= yB (by positivity:0 < (2:ℝ)^m) hm.1
    rw [Bu,ya hR.ne' (x2 _),za] at hh
    exact hh
  have hsub: {ω | aW ω x y+vj R < -u} ⊆
      {ω | ¬aM m ω x y} := by
    intro ω hω hs
    have hk: (bg ω x y:vb) ≤ (m:vb) := by exact_mod_cast g6 hxy hs
    have:= vu hk hl.le
    change aW ω x y+vj R < -u at hω
    unfold aW at hω
    linarith
  refine (measureReal_mono hsub).trans ((fy m x y).trans ?_)
  have hpow:0 < (2:vb)^m:= by positivity
  have hm₂:R*vB u < 2*(2:vb)^m:= by
    simpa only [zpow_add₀ (by norm_num: (2:ℝ)≠0),zpow_one,xn] using hm.2
  apply (v3 hpow).mpr
  have hex:vB u*vB (-u) =1:= by rw [← zQ]; simp
  have hh:= vu hm₂.le (A9 (-u))
  nlinarith
lemma mt {x y:vb × vb} (hxy:x≠y) {R:vb} (hR:0 < R)
    (hgap₁:R≤ |x.1-y.1|+|x.2-y.2|)
    (hgap₂: |x.1-y.1|+|x.2-y.2| ≤2*R) {u:vb} (_hu:0≤u) :
    aE.real {ω | u < |aW ω x y+vj R|} ≤4*vB (-u) := by
  by_cases hsmall:u≤vj 2
  · have hp:aE.real {ω | u < |aW ω x y+vj R|} ≤1:=
      measureReal_le_one
    have hex: (1:vb)/2≤vB (-u) := by
      have:= zV.mpr (CC hsmall)
      rw [Real.exp_neg,yu (by norm_num: (0:ℝ)<2)] at this
      simpa only [BY] using this
    linarith
  · have hle:aE.real {ω | u < |aW ω x y+vj R|} ≤
        aE.real {ω | aW ω x y+vj R < -u} := by
      apply Am (x7 _ _)
      apply measure_mono_ae
      filter_upwards [ri hxy hR hgap₁] with ω hω
      intro hh
      rcases lt_abs.mp hh with hh | hh
      · exact Au (hsmall (hh.le.trans hω))
      · change aW ω x y+vj R < -u; linarith only [hh]
    exact hle.trans (pA hxy hR hgap₂ u)
lemma gl {x y:vb × vb} (hxy:x≠y) {R:vb} (hR:0 < R)
    (hgap₁:R≤ |x.1-y.1|+|x.2-y.2|)
    (hgap₂: |x.1-y.1|+|x.2-y.2| ≤2*R) :
    (∫⁻ ω,vT |aW ω x y+vj R| ∂aE) ≤vT 4:= by
  rw [CV aE
    (by filter_upwards with ω; exact vU _)
    (((g5 hxy).add_const _).abs.aemeasurable)]
  have he:yh (fun u:vb=> 4*vB (-u)) (AG 0) AP:= by
    change vA (fun u:vb=> 4*vB (-u)) (AP.restrict (AG 0))
    simpa only [A6] using (Bx (by norm_num: (-1:ℝ)<0) 0).const_mul 4
  calc
    _≤ ∫⁻ u:vb in AG 0,vT (4*vB (-u)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem AJ] with u hu
      rw [← zY (x7 aE _)]
      exact xY (mt hxy hR hgap₁ hgap₂ hu.le)
    _=vT 4:= by
      rw [← x0 he (by filter_upwards with u; positivity)]
      congr 1
      rw [vH]
      have hi:= Cc (by norm_num: (-1:ℝ)<0) (0:vb)
      simp only [A6,v9,Aq,neg_div_neg_eq,div_one] at hi
      rw [hi]
      norm_num
lemma gO {x y:vb × vb} (hxy:x≠y) {R:vb} (hR:0 < R)
    (hgap₁:R≤ |x.1-y.1|+|x.2-y.2|)
    (hgap₂: |x.1-y.1|+|x.2-y.2| ≤2*R) :
    vA (fun ω=> aW ω x y+vj R) aE:= by
  have hm:AEStronglyMeasurable (fun ω=> aW ω x y+vj R) aE:=
    ((g5 hxy).add_const (vj R)).aestronglyMeasurable
  apply (integrable_norm_iff hm).mp
  refine ⟨hm.norm, ?_⟩
  apply (hasFiniteIntegral_iff_ofReal (by filter_upwards with ω; exact Ae _)).mpr
  simpa only [vF] using
    (gl hxy hR hgap₁ hgap₂).trans_lt ENNReal.ofReal_lt_top
lemma jO {x y:vb × vb} (hxy:x≠y) {R:vb} (hR:0 < R)
    (hgap₁:R≤ |x.1-y.1|+|x.2-y.2|)
    (hgap₂: |x.1-y.1|+|x.2-y.2| ≤2*R) :
    (∫ ω, |aW ω x y+vj R| ∂aE) ≤4:= by
  have hi:= (gO hxy hR hgap₁ hgap₂).abs
  have hh:= gl hxy hR hgap₁ hgap₂
  rw [← x0 hi (by filter_upwards with ω; exact vU _)] at hh
  have hh':= Am (by simp:ENNReal.ofReal (4:ℝ) ≠ ⊤) hh
  simpa only [wE (xA fun ω=> vU _),
    wE (by norm_num: (0:ℝ)≤4)] using hh'
lemma iR {x y:vb × vb} (hxy:x≠y) (m:ℤ) :
    aE.real {ω | bg ω x y≤ m} =
      y0 0 (1-|x.1-y.1|/((2:vb)^m)) *y0 0 (1-|x.2-y.2|/((2:vb)^m)) := by
  have hn: ∀ᵐ ω ∂aE, ∀ k:ℤ,aM k ω x y → aM (k+1) ω x y:= by
    rw [ae_all_iff]
    exact fun k=> eX k x y
  have he: {ω | bg ω x y≤ m} =ᵐ[aE] {ω | aM m ω x y} := by
    filter_upwards [cS x y,hn] with ω he hn
    apply CO
    obtain ⟨n,hn'⟩ := he
    exact (dv hxy ⟨n,hn'⟩ hn m).symm
  rw [y5,measure_congr he]
  exact iE m x y
lemma lq {x y x' y':vb × vb} (hxy:x≠y) (hxy':x'≠y')
    (ai: |x.1-y.1| = |x'.1-y'.1|) (aj: |x.2-y.2| = |x'.2-y'.2|) :
    Measure.map (fun ω=> bg ω x y) aE=
      Measure.map (fun ω=> bg ω x' y') aE:= by
  apply Measure.ext_of_Iic
  intro m
  rw [Az (b3 hxy) zv,
    Az (b3 hxy') zv]
  apply (A3 (x7 _ _) (x7 _ _)).mp
  change aE.real {ω | bg ω x y≤ m} =aE.real {ω | bg ω x' y'≤ m}
  rw [iR hxy,iR hxy',ai,aj]
lemma mJ {x y x' y':vb × vb} (hxy:x≠y) (hxy':x'≠y')
    (ai: |x.1-y.1| = |x'.1-y'.1|) (aj: |x.2-y.2| = |x'.2-y'.2|) :
    (∫ ω,aW ω x y ∂aE) = ∫ ω,aW ω x' y' ∂aE:= by
  have hf:vq (fun n:ℤ=> -(n:vb)*vj 2) := yH _
  unfold aW
  rw [← Cv (b3 hxy).aemeasurable hf.aestronglyMeasurable,
      ← Cv (b3 hxy').aemeasurable hf.aestronglyMeasurable,
      lq hxy hxy' ai aj]
lemma nr {x y:vb × vb} (hxy:x≠y) :
    Measure.map (fun ω=> bg ω (2*x.1,2*x.2) (2*y.1,2*y.2)) aE=
      Measure.map (fun ω=> bg ω x y+1) aE:= by
  have hd: (2*x.1,2*x.2) ≠ (2*y.1,2*y.2) := by
    intro h
    apply hxy
    have ai:= wC xb h
    have aj:= wC xN h
    apply zK <;> dsimp at ai aj ⊢ <;> linarith
  apply Measure.ext_of_Iic
  intro m
  rw [Az (b3 hd) zv,
    Az ((b3 hxy).add_const 1) zv]
  apply (A3 (x7 _ _) (x7 _ _)).mp
  change aE.real {ω | bg ω (2*x.1,2*x.2) (2*y.1,2*y.2) ≤ m} =
    aE.real {ω | bg ω x y+1≤ m}
  rw [show {ω | bg ω x y+1≤ m} = {ω | bg ω x y≤ m-1} by ext ω; simp only [yi]; omega,
    iR hd,iR hxy]
  have hpow: (2:vb)^(m-1) = (2:vb)^m/2:= by rw [zpow_sub₀ (by norm_num),zpow_one]
  have hq (a b:vb) : |2*a-2*b| / (2:vb)^m= |a-b| / ((2:vb)^m/2) := by
    rw [← yD,yb]
    norm_num
    ring
  rw [hpow,hq x.1 y.1,hq x.2 y.2]
lemma e5 {x y:vb × vb} (hxy:x≠y) :
    vA (fun ω=> aW ω x y) aE:= by
  let R:= |x.1-y.1|+|x.2-y.2|
  have hR:0 < R:= by
    by_cases ai:x.1=y.1
    · have aj:x.2≠y.2:= fun aj=> hxy (zK ai aj)
      exact add_pos_of_nonneg_of_pos (vU _) (abs_pos.mpr (vN.mpr aj))
    · exact add_pos_of_pos_of_nonneg (abs_pos.mpr (vN.mpr ai)) (vU _)
  have hi:= gO hxy hR (Al R) (by linarith:R≤2*R)
  have hh:= hi.sub (vM (vj R))
  change vA (fun ω=> (aW ω x y+vj R) - vj R) aE at hh
  simpa only [Cb] using hh
lemma o4 {x y:vb × vb} (hxy:x≠y) :
    (∫ ω,aW ω (2*x.1,2*x.2) (2*y.1,2*y.2) ∂aE) =
      (∫ ω,aW ω x y ∂aE) - vj 2:= by
  have hd: (2*x.1,2*x.2) ≠ (2*y.1,2*y.2) := by
    intro h
    apply hxy
    have ai:= wC xb h
    have aj:= wC xN h
    apply zK <;> dsimp at ai aj ⊢ <;> linarith
  have hid:ProbabilityTheory.IdentDistrib
      (fun ω=> bg ω (2*x.1,2*x.2) (2*y.1,2*y.2))
      (fun ω=> bg ω x y+1) aE aE:=
    ⟨(b3 hd).aemeasurable,
      ((b3 hxy).add_const 1).aemeasurable,nr hxy⟩
  have hh:= (hid.comp (yH (fun n:ℤ=> -(n:vb)*vj 2))).integral_eq
  change (∫ ω,aW ω (2*x.1,2*x.2) (2*y.1,2*y.2) ∂aE) =_ at hh
  rw [hh]
  calc
    _= ∫ ω,aW ω x y - vj 2 ∂aE:= by
      apply wY
      filter_upwards with ω
      simp [aW]
      ring
    _=_:= by rw [yV (e5 hxy) (vM _)]; simp
lemma cU {T:Type u1} [vt T]
    {W:T → bB} {X Y:T → vb × vb}
    (hW:vq W) (hX:vq X) (hY:vq Y) (m:ℤ) :
    w3 {t | aM m (W t) (X t) (Y t)} := by
  unfold aM jr dj
  apply Cn
  · exact wK
      ((hX.fst.sub ((ce _).comp hW.fst)).div_const _).floor
      ((hY.fst.sub ((ce _).comp hW.fst)).div_const _).floor
  · exact wK
      ((hX.snd.sub ((ce _).comp hW.snd)).div_const _).floor
      ((hY.snd.sub ((ce _).comp hW.snd)).div_const _).floor
lemma jB {T:Type u2} [vt T]
    {W:T → bB} {X Y:T → vb × vb}
    (hW:vq W) (hX:vq X) (hY:vq Y) (hne: ∀ t,X t≠Y t) :
    vq (fun t=> bg (W t) (X t) (Y t)) := by
  apply BA
  intro m
  change w3 {t | bg (W t) (X t) (Y t) =m}
  have he: {t | bg (W t) (X t) (Y t) =m} =
      ({t | aM m (W t) (X t) (Y t)} ∩
        ⋂ k:ℤ, ⋂ (_:k < m), {t | aM k (W t) (X t) (Y t)}ᶜ) ∪
      ({t | m=0} ∩ (⋃ k:ℤ, {t | aM k (W t) (X t) (Y t)})ᶜ) := by
    ext t
    simp only [yi,Set.mem_union,CJ,Set.mem_iInter,
      CI,Set.mem_iUnion]
    exact lQ (hne t) m
  rw [he]
  exact ((cU hW hX hY m).inter
    (wx fun k=> wx fun (_:k < m) =>
      (cU hW hX hY k).compl)).union
    ((Cm (m=0)).inter (z3 fun k=>
      cU hW hX hY k).compl)
lemma e9 {T:Type u3} [vt T]
    {W:T → bB} {X Y:T → vb × vb}
    (hW:vq W) (hX:vq X) (hY:vq Y) (hne: ∀ t,X t≠Y t) :
    vq (fun t=> aW (W t) (X t) (Y t)) := by
  exact (((yH (fun n:ℤ=> (n:vb))).comp
    (jB hW hX hY hne)).neg).mul_const _
def ch (t θ:vb) :vb × vb:= (vB t*z7 θ,vB t*z8 θ)
def c7 (t θ:vb) :vb:=
  (∫ ω,aW ω (0,0) (ch t θ) ∂aE) +t
lemma d5 (t θ:vb) : (0,0) ≠ch t θ:= by
  intro h
  have he:vB t≠0:= x2 t
  have ai:z7 θ=0:= (mul_eq_zero.mp (wC xb h).symm).resolve_left he
  have aj:z8 θ=0:= (mul_eq_zero.mp (wC xN h).symm).resolve_left he
  have hh:= BO θ
  rw [ai,aj] at hh
  norm_num at hh
lemma rD (t θ:vb) :
    vB t≤ |(ch t θ).1|+|(ch t θ).2| ∧
    |(ch t θ).1|+|(ch t θ).2| ≤2*vB t:= by
  have hsum:1≤ |z7 θ|+|z8 θ| := by
    have hsq:= BO θ
    have hpos:= vk (vU (z7 θ)) (vU (z8 θ))
    have hc:= vU (z7 θ)
    have hs:= vU (z8 θ)
    nlinarith [CE (z7 θ),CE (z8 θ)]
  have hsum': |z7 θ|+|z8 θ| ≤2:= by
    linarith [Real.abs_cos_le_one θ,Real.abs_sin_le_one θ]
  simp only [ch,yb,Ax (xD t)]
  constructor
  · nlinarith [va hsum (A9 t)]
  · nlinarith [va hsum' (A9 t)]
lemma oq (t θ:vb) :
    c7 t θ= ∫ ω,aW ω (0,0) (ch t θ) +t ∂aE:= by
  rw [v1 (e5 (d5 t θ)) (vM _)]
  simp [c7]
lemma qM (t θ:vb) : |c7 t θ| ≤4:= by
  rw [oq]
  have hg:= rD t θ
  have hh:= jO (d5 t θ) (xD t)
    (by simpa only [AN,Ai] using hg.1)
    (by simpa only [AN,Ai] using hg.2)
  rw [za] at hh
  have hb: |∫ ω,aW ω (0,0) (ch t θ) +t ∂aE| ≤
      ∫ ω, |aW ω (0,0) (ch t θ) +t| ∂aE:= by
    simpa only [vF] using (ys
      (f:= fun ω=> aW ω (0,0) (ch t θ) +t) (μ:= aE))
  exact hb.trans hh
lemma mN:vq (fun p:vb × vb=> ch p.1 p.2) := by
  exact (vW.exp.mul v8.cos).prodMk
    (vW.exp.mul v8.sin)
lemma mM:vq (fun p:vb × vb=> c7 p.1 p.2) := by
  have hm:vq (fun p: (vb × vb) × bB=>
      aW p.2 (0,0) (ch p.1.1 p.1.2)) :=
    e9 v8 vE
      (mN.comp vW) (fun p=> d5 _ _)
  have hi:StronglyMeasurable (fun p:vb × vb=> ∫ ω,
      aW ω (0,0) (ch p.1 p.2) ∂aE) :=
    hm.stronglyMeasurable.integral_prod_right
  exact hi.measurable.add vW
lemma p2 (t θ:vb) :ch (t+vj 2) θ=
    (2*(ch t θ).1,2*(ch t θ).2) := by
  simp only [ch,zQ,yu (by norm_num: (0:ℝ)<2)]
  congr 1 <;> ring
lemma lx (θ:vb) :xS (fun t=> c7 t θ) (vj 2) := by
  intro t
  have hm:= o4 (d5 t θ)
  simp only [v9] at hm
  simp only [c7,p2,hm]
  ring
lemma lw (t:vb) :xS (c7 t) (2*BN) := by
  intro θ
  simp only [c7,ch,Real.cos_periodic θ,Real.sin_periodic θ]
lemma fS {l:vb} (hl:0 < l) (f:vb → vb) :
    (∫ x,f x ∂aQ l) =l⁻¹ * ∫ x in (0:vb)..l,f x:= by
  rw [aQ,Bf,Cr,
    wE hl.le,x8,wD hl.le]
lemma eK {l:vb} (hl:0 < l) {f:vb → vb}
    (hf:xS f l) (a:vb) :
    (∫ x,f (x+a) ∂aQ l) = ∫ x,f x ∂aQ l:= by
  rw [fS hl,fS hl,
    intervalIntegral.integral_comp_add_right]
  congr 1
  simpa only [xX,add_comm l a] using hf.intervalIntegral_add_eq a 0
lemma jo {l:vb} (hl:0 < l) {f:vb → vb}
    (hf:xS f l) (a:vb) :
    (∫ x,f (a-x) ∂aQ l) = ∫ x,f (-x) ∂aQ l:= by
  have hp:xS (fun x=> f (-x)) l:= by
    intro x
    simpa only [neg_add,x5] using hf.sub_eq (-x)
  have hh:= eK hl hp (-a)
  simpa only [neg_add,neg_neg,x5,add_comm] using hh
def rq:vb:= ∫ ξ, ∫ θ,c7 (-ξ) θ
  ∂aQ (2*BN) ∂aQ (vj 2)
lemma ly (t φ:vb) :
    (∫ ξ, ∫ θ,c7 (t-ξ) (θ+φ)
      ∂aQ (2*BN) ∂aQ (vj 2)) =rq:= by
  simp_rw [eK (by positivity:0 < 2*Real.pi)
    (lw _) φ]
  have hp:xS
      (fun t=> ∫ θ,c7 t θ ∂aQ (2*BN)) (vj 2) := by
    intro x
    apply wY
    filter_upwards with θ
    exact lx θ x
  exact jo (xE (by norm_num)) hp t
def dU (ξ θ:vb) (z:ℂ) :ℂ:=
  (vB (-ξ) :ℂ) *zp ((θ:ℂ)*zG) *z
def ay (ξ θ:vb) (z:ℂ) :vb × vb:=
  ((dU ξ θ z).re, (dU ξ θ z).im)
lemma g8 (ξ θ:vb) (z w:ℂ) :
    dU ξ θ (z-w) =dU ξ θ z - dU ξ θ w:= by
  exact yD _ _ _
lemma iS (ξ θ:vb) (z:ℂ) :
    ‖dU ξ θ z‖ =vB (-ξ) * ‖z‖ := by
  simp only [dU,Cg,zq,vF,
    Ax (xD _),Complex.norm_exp_ofReal_mul_I,w8]
lemma cZ (ξ θ:vb) {z w:ℂ} (hne:z≠w) :
    ay ξ θ z≠ay ξ θ w:= by
  intro he
  have h:dU ξ θ z=dU ξ θ w:= Complex.ext
    (wC xb he) (wC xN he)
  have hn:= iS ξ θ (z-w)
  rw [g8,h,xC,norm_zero] at hn
  have hz: ‖z-w‖ ≠0:= A2.mpr (vN.mpr hne)
  exact (zx (x2 _) hz) hn.symm
lemma dC (ξ θ:vb) (z w:ℂ) :
    vB (-ξ)*‖z-w‖ ≤
      |(ay ξ θ z).1-(ay ξ θ w).1| +
      |(ay ξ θ z).2-(ay ξ θ w).2| ∧
    |(ay ξ θ z).1-(ay ξ θ w).1| +
      |(ay ξ θ z).2-(ay ξ θ w).2| ≤2*(vB (-ξ)*‖z-w‖) := by
  have hh:= Complex.norm_le_abs_re_add_abs_im (dU ξ θ (z-w))
  have hr:= BI (dU ξ θ (z-w))
  have hi:= BH (dU ξ θ (z-w))
  rw [iS,g8] at hh hr hi
  simp only [Complex.sub_re,Complex.sub_im] at hh hr hi
  exact ⟨hh,by dsimp only [ay]; linarith⟩
lemma si (ξ θ:vb) {z:ℂ} (hz:z≠0) :
    dU ξ θ z= (vB (vj ‖z‖-ξ) :ℂ) *
      zp (((θ+z.arg:vb) :ℂ)*zG) := by
  rw [Complex.ofReal_add,zR,Complex.exp_add,
    BM,yu (zc.mpr hz),
    w6, ← Real.exp_neg,Complex.ofReal_mul]
  calc
    _= (vB (-ξ) :ℂ) *zp ((θ:ℂ)*zG) *
        ((‖z‖:ℂ) *zp ((z.arg:ℂ)*zG)) := by
      rw [Complex.norm_mul_exp_arg_mul_I]
      rfl
    _=_:= by ring
lemma rW (t θ:vb) :
    ((vB t:ℂ) *zp ((θ:ℂ)*zG)).re= (ch t θ).1 ∧
    ((vB t:ℂ) *zp ((θ:ℂ)*zG)).im= (ch t θ).2:= by
  simp [ch,Complex.mul_re,Complex.mul_im,Complex.exp_re,Complex.exp_im]
lemma sO (ξ θ:vb) {z w:ℂ} (hne:z≠w) :
    (∫ ω,aW ω (ay ξ θ z) (ay ξ θ w) ∂aE)
      - ξ+vj ‖z-w‖ =c7 (vj ‖z-w‖-ξ) (θ+(z-w).arg) := by
  have hp:= rW (vj ‖z-w‖-ξ) (θ+(z-w).arg)
  rw [← si ξ θ (vN.mpr hne),g8] at hp
  have hm:= mJ (cZ ξ θ hne)
    (d5 (vj ‖z-w‖-ξ) (θ+(z-w).arg))
    (by dsimp only [ay]; simp only [AN,Ai, ← hp.1]; rfl)
    (by dsimp only [ay]; simp only [AN,Ai, ← hp.2]; rfl)
  rw [hm,c7]
  ring
abbrev a8:= (vb × vb) × bB
def kM:vs (vb × vb) :=
  (aQ (vj 2)).prod (aQ (2*BN))
def aN:vs a8:= kM.prod aE
instance tb:vn kM:= by
  let:= cW (xE (by norm_num: (1:ℝ) < 2))
  let:= cW (by positivity:0 < 2*Real.pi)
  exact BE _ _
instance tl:vn aN:= by
  exact BE _ _
def eG (ω:a8) (z w:ℂ) :vb:=
  aW ω.2 (ay ω.1.1 ω.1.2 z) (ay ω.1.1 ω.1.2 w) - ω.1.1
def cH (ω:a8) (z w:ℂ) :vb:= eG ω z w+vj ‖z-w‖
lemma dS (z:ℂ) :vq (fun p:vb × vb=> ay p.1 p.2 z) := by
  unfold ay dU
  fun_prop
lemma cP {z w:ℂ} (hne:z≠w) :vq (fun ω=> eG ω z w) := by
  unfold eG
  exact (e9 v8
    ((dS z).comp vW)
    ((dS w).comp vW)
    (fun p=> cZ _ _ hne)).sub vW.fst
lemma fk {z w:ℂ} (hne:z≠w) :vq (fun ω=> cH ω z w) :=
  (cP hne).add_const _
lemma gm {z w:ℂ} (hne:z≠w) (p:vb × vb) (ω:bB) :
    cH (p,ω) z w=aW ω (ay p.1 p.2 z) (ay p.1 p.2 w) +
      vj (vB (-p.1)*‖z-w‖) := by
  rw [ya (x2 _) (A2.mpr (vN.mpr hne)),za]
  simp only [cH,eG]
  ring
lemma ld {z w:ℂ} (hne:z≠w) (p:vb × vb) :
    vA (fun ω=> cH (p,ω) z w) aE:= by
  simp_rw [gm hne p]
  exact gO (cZ _ _ hne)
    (x1 (xD _) (zc.mpr (vN.mpr hne)))
    (dC _ _ _ _).1 (dC _ _ _ _).2
lemma g4 {z w:ℂ} (hne:z≠w) (p:vb × vb) :
    (∫ ω, |cH (p,ω) z w| ∂aE) ≤4:= by
  simp_rw [gm hne p]
  exact jO (cZ _ _ hne)
    (x1 (xD _) (zc.mpr (vN.mpr hne)))
    (dC _ _ _ _).1 (dC _ _ _ _).2
lemma bn {z w:ℂ} (hne:z≠w) :
    vA (fun ω=> cH ω z w) aN:= by
  apply (integrable_prod_iff (fk hne).aestronglyMeasurable).mpr
  constructor
  · exact vr (ld hne)
  · apply Integrable.of_bound ((fk hne).norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable) 4
    filter_upwards with p
    rw [vF,vS (xA (fun _=> Ae _))]
    simpa only [vF] using g4 hne p
lemma pP {z w:ℂ} (hne:z≠w) (p:vb × vb) :
    (∫ ω,cH (p,ω) z w ∂aE) =
      c7 (vj ‖z-w‖-p.1) (p.2+(z-w).arg) := by
  have hi:vA (fun ω=> aW ω (ay p.1 p.2 z) (ay p.1 p.2 w)) aE:=
    e5 (cZ _ _ hne)
  have his:vA (fun ω=> aW ω (ay p.1 p.2 z) (ay p.1 p.2 w) - p.1) aE:=
    hi.sub (vM p.1)
  simp only [cH,eG]
  rw [v1 his (vM (vj ‖z-w‖)),yV hi (vM p.1)]
  simp only [xu,yX,Af]
  exact sO _ _ hne
lemma ij (t φ:vb) :
    vq (fun p:vb × vb=> c7 (t-p.1) (p.2+φ)) := by
  have ai:vq (fun p:vb × vb=> t-p.1) := vE.sub vW
  have aj:vq (fun p:vb × vb=> p.2+φ) := v8.add_const φ
  change vq ((fun p:vb × vb=> c7 p.1 p.2) ∘
    (fun p:vb × vb=> (t-p.1,p.2+φ)))
  apply Measurable.comp mM
  exact ai.prodMk aj
lemma qI {z w:ℂ} (hne:z≠w) :
    (∫ ω,cH ω z w ∂aN) =rq:= by
  rw [aN,B1 _ (bn hne)]
  simp_rw [pP hne]
  have hm:= ij (vj ‖z-w‖) (z-w).arg
  have hi:= Integrable.of_bound (μ:= kM) hm.aestronglyMeasurable 4
    (vr (fun p=> by simpa only [vF] using qM _ _))
  rw [kM,B1 _ hi]
  exact ly _ _
lemma m8 {z w:ℂ} (hne:z≠w) {u:vb} (hu:0≤u) :
    aN.real {ω | u < |cH ω z w|} ≤4*vB (-u) := by
  have hs:w3 {ω:a8 | u < |cH ω z w|} :=
    CZ vE (fk hne).abs
  have hb:aN {ω | u < |cH ω z w|} ≤vT (4*vB (-u)) := by
    rw [aN,Measure.prod_apply hs]
    calc
      _≤ ∫⁻ _p,vT (4*vB (-u)) ∂kM:= by
        apply lintegral_mono
        intro p
        have he:aE.real {ω | u < |cH (p,ω) z w|} ≤4*vB (-u) := by
          simp_rw [gm hne p]
          exact mt (cZ _ _ hne)
            (x1 (xD _) (zc.mpr (vN.mpr hne)))
            (dC _ _ _ _).1 (dC _ _ _ _).2 hu
        have hh:= xY he
        rw [y5,zY (x7 _ _)] at hh
        exact hh
      _=_:= by simp
  have hh:= Am wO hb
  rw [y5]
  simpa only [wE (by positivity:0≤4*Real.exp (-u))] using hh
lemma eb {z w:ℂ} (hne:z≠w) :
    (∫ ω, |cH ω z w| ∂aN) ≤4:= by
  rw [aN,B1 _ (bn hne).abs]
  calc
    _≤ ∫ _p, (4:vb) ∂kM:= wP
      (bn hne).abs.integral_prod_left (vM _)
      (g4 hne)
    _=_:= by simp
lemma tr (ω:a8) (z w:ℂ) :eG ω z w=eG ω w z:= by
  simp only [eG,aW,r7 ω.2 (ay ω.1.1 ω.1.2 z)
    (ay ω.1.1 ω.1.2 w)]
lemma rh {x y z:ℂ} (hxy:x≠y) (hyz:y≠z) (hxz:x≠z) :
    ∀ᵐ ω ∂aN,Bo (eG ω x y) (eG ω y z) ≤eG ω x z:= by
  have hs:w3 {ω:a8 | Bo (eG ω x y) (eG ω y z) ≤eG ω x z} :=
    xq ((cP hxy).min (cP hyz)) (cP hxz)
  apply (xd hs).mpr
  filter_upwards with p
  filter_upwards [n8 (cZ p.1 p.2 hxy)
    (cZ p.1 p.2 hyz) (cZ p.1 p.2 hxz)] with ω hh
  simpa only [eG,min_sub_sub_right,sub_le_sub_iff_right] using hh
end WeakPinned.a6
end
end
end
end
end
-- ArithmeticHierarchy
section
universe u1 u2 u3 u4
section
section
open NumberField
section
open MeasureTheory
section
open MeasureTheory
open scoped ENNReal
section
open MeasureTheory NumberField
namespace WeakPinned.bA
open az
variable {P:Type u1} [vd P] [vh P]
variable {K:Type u2} [xF K] [vD K]
variable (Z:P → K) (hZ:vf Z)
include hZ
def sH (v:vx K) (ω:a6.a8) :Prop:=
  ∀ x y z:P,x≠y → y≠z → x≠z →
    Bo (a6.eG ω (v.embedding (Z x)) (v.embedding (Z y)))
      (a6.eG ω (v.embedding (Z y)) (v.embedding (Z z))) ≤
        a6.eG ω (v.embedding (Z x)) (v.embedding (Z z))
omit [vd P] [vh P] [vD K] in
lemma bN (v:vx K) {x y:P} (hne:x≠y) :
    v.embedding (Z x) ≠v.embedding (Z y) :=
  fun hh=> hne (hZ (v.embedding.injective hh))
omit [vh P] [vD K] in
lemma og (v:vx K) :w3 {ω | sH Z v ω} := by
  simp only [sH,yO]
  apply wx
  intro x
  apply wx
  intro y
  apply wx
  intro z
  apply wx
  intro hxy
  apply wx
  intro hyz
  apply wx
  intro hxz
  exact xq
    ((a6.cP (bN Z hZ v hxy)).min
      (a6.cP (bN Z hZ v hyz)))
    (a6.cP (bN Z hZ v hxz))
omit [vh P] [vD K] in
lemma sI (v:vx K) : ∀ᵐ ω ∂a6.aN,sH Z v ω:= by
  simp only [sH,BZ]
  intro x y z hxy hyz hxz
  exact a6.rh (bN Z hZ v hxy)
    (bN Z hZ v hyz) (bN Z hZ v hxz)
instance tQ (v:vx K) (ω:a6.a8) :Ag (sH Z v ω) :=
  xv _
def bu (v:vx K) (ω:a6.a8) :ap P where
  au x y:= if sH Z v ω ∧ x≠y then a6.eG ω (v.embedding (Z x)) (v.embedding (Z y)) else 0
  symm x y:= by
    by_cases h:sH Z v ω
    · by_cases hxy:x=y
      · subst y; rfl
      · simp [h,hxy,yL hxy,a6.tr]
    · simp [h]
  th x y z hxy hyz hxz:= by
    by_cases h:sH Z v ω
    · simpa [h,hxy,hyz,hxz] using h x y z hxy hyz hxz
    · simp [h]
omit [vD K] in
lemma dH (v:vx K) {x y:P} (hxy:x≠y) :
    (fun ω=> (bu Z v ω).au x y) =ᵐ[a6.aN]
      (fun ω=> a6.eG ω (v.embedding (Z x)) (v.embedding (Z y))) := by
  filter_upwards [sI Z hZ v] with ω h
  simp [bu,h,hxy]
omit [vD K] in
lemma bG (v:vx K) (x y:P) :
    vq (fun ω=> (bu Z v ω).au x y) := by
  by_cases hxy:x=y
  · subst y
    simpa only [bu,ne_eq,AM,and_false,xr] using
      (vE:vq (fun _:a6.a8=> (0:vb)))
  · simpa [bu,hxy] using (a6.cP (bN Z hZ v hxy)).ite
      (og Z hZ v) (vE:vq (fun _:a6.a8=> (0:vb)))
omit [vD K] in
lemma aU (v:vx K) (x y:P) :
    vA (fun ω=> (bu Z v ω).au x y) a6.aN:= by
  by_cases hxy:x=y
  · subst y
    simpa only [bu,ne_eq,AM,and_false,xr] using
      (vM (0:vb) :vA (fun _:a6.a8=> (0:vb)) a6.aN)
  · have hi:= (a6.bn (bN Z hZ v hxy)).sub
      (vM (vj ‖v.embedding (Z x) - v.embedding (Z y)‖))
    have he: (fun ω=> a6.cH ω (v.embedding (Z x)) (v.embedding (Z y)) -
        vj ‖v.embedding (Z x) - v.embedding (Z y)‖) =
        (fun ω=> a6.eG ω (v.embedding (Z x)) (v.embedding (Z y))) := by
      funext ω; simp only [a6.cH,Cb]
    change vA (fun ω=> a6.cH ω (v.embedding (Z x)) (v.embedding (Z y)) -
        vj ‖v.embedding (Z x) - v.embedding (Z y)‖) a6.aN at hi
    rw [he] at hi
    exact hi.congr (dH Z hZ v hxy).symm
lemma tF (v:vx K) (x y:P) (hxy:x≠y) :
    (∫ ω, (bu Z v ω).au x y ∂a6.aN) = -vj (v (Z x-Z y)) +a6.rq:= by
  rw [wY (dH Z hZ v hxy)]
  have hh:= a6.qI (bN Z hZ v hxy)
  have hi:= (aU Z hZ v x y).congr (dH Z hZ v hxy)
  simp only [a6.cH] at hh
  rw [v1 hi (vM _)] at hh
  simp only [xu,yX,Af] at hh
  rw [← AI,yT] at hh
  linarith
def bb (v:vQ K) :ap P where
  au x y:= if x=y then 0 else -vj (v (Z x-Z y))
  symm x y:= by
    by_cases hxy:x=y
    · subst y; rfl
    · simp only [hxy,yL hxy,xr]
      rw [← neg_sub (Z x) (Z y),map_neg_eq_map]
  th x y z hxy hyz hxz:= by
    simp only [hxy,hyz,hxz,xr]
    exact aT.pH v (hZ.ne hxy) (hZ.ne hyz) (hZ.ne hxz)
abbrev tN:= {p:P × P//p.1≠p.2}
def bO:u0 (vQ K) :=
  (aT.l1 (fun p:tN (P:= P) => Z p.1.1 - Z p.1.2)
    (fun p=> vN.mpr (hZ.ne p.2))).toFinset
omit [vh P] in
lemma nM (v:vQ K) :v∈bO Z hZ ↔ ∃ x y,x≠y ∧ v (Z x-Z y) ≠1:= by
  simp only [bO,Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨⟨⟨x,y⟩,hne⟩,hh⟩
    exact ⟨x,y,hne,hh⟩
  · rintro ⟨x,y,hne,hh⟩
    exact ⟨⟨(x,y),hne⟩,hh⟩
lemma pI (x y:P) (hxy:x≠y) :
    (∑ v∈bO Z hZ, (bb Z hZ v).au x y) =
      ∑ᶠ v:vQ K, -vj (v (Z x-Z y)) := by
  simp only [bb,hxy,xr]
  symm
  apply finsum_eq_sum_of_support_subset
  intro v hv
  apply (nM Z hZ v).mpr
  refine ⟨x,y,hxy,?_⟩
  intro hh
  exact hv (by simp [hh])
def S (x:P) :vb:=
  (∑ v:vx K,aT.bs v* ∫ ω, (bu Z v ω).ao x ∂a6.aN) +
    (w4 ℚ K:vb)⁻¹ * ∑ v∈bO Z hZ, (bb Z hZ v).ao x
def L (x y:P) (hxy:x≠y) :vb:=
  (∑ v:vx K,aT.bs v* ∫ ω, (bu Z v ω).aY x y hxy ∂a6.aN) +
    (w4 ℚ K:vb)⁻¹ * ∑ v∈bO Z hZ, (bb Z hZ v).aY x y hxy
def M:vb:=
  (∑ v:vx K,aT.bs v* ∫ ω, (bu Z v ω).M ∂a6.aN) +
    (w4 ℚ K:vb)⁻¹ * ∑ v∈bO Z hZ, (bb Z hZ v).M
lemma eU (hn:2≤uY P) (x y:P) (hxy:x≠y) :
    L Z hZ x y hxy=a6.rq - M Z hZ+S Z hZ x+S Z hZ y:= by
  have harch: (∑ v:vx K,aT.bs v*
      (∫ ω, (bu Z v ω).M ∂a6.aN)) +
      (∑ v:vx K,aT.bs v*
      (∫ ω, (bu Z v ω).aY x y hxy ∂a6.aN)) -
      (∑ v:vx K,aT.bs v*
      (∫ ω, (bu Z v ω).ao x ∂a6.aN)) -
      (∑ v:vx K,aT.bs v*
      (∫ ω, (bu Z v ω).ao y ∂a6.aN)) =
      (∑ v:vx K,aT.bs v* (-vj (v (Z x-Z y)))) +a6.rq:= by
    rw [← vg, ← vy, ← vy]
    have he: ∀ v:vx K,
        aT.bs v* (∫ ω, (bu Z v ω).M ∂a6.aN) +
        aT.bs v* (∫ ω, (bu Z v ω).aY x y hxy ∂a6.aN) -
        aT.bs v* (∫ ω, (bu Z v ω).ao x ∂a6.aN) -
        aT.bs v* (∫ ω, (bu Z v ω).ao y ∂a6.aN) =
        aT.bs v* (-vj (v (Z x-Z y))) +aT.bs v*a6.rq:= by
      intro v
      have hh:= ap.kB (bu Z v) (bG Z hZ v)
        (aU Z hZ v) hn x y hxy
      rw [tF Z hZ v x y hxy] at hh
      linear_combination -aT.bs v*hh
    simp_rw [he]
    rw [vg, ← vz,aT.jl,wM]
  have hfin: (∑ v∈bO Z hZ, (bb Z hZ v).M) +
      (∑ v∈bO Z hZ, (bb Z hZ v).aY x y hxy) -
      (∑ v∈bO Z hZ, (bb Z hZ v).ao x) -
      (∑ v∈bO Z hZ, (bb Z hZ v).ao y) =
      ∑ᶠ v:vQ K, -vj (v (Z x-Z y)) := by
    rw [← pI Z hZ x y hxy, ← vg,
      ← vy, ← vy]
    apply vc wF
    intro v _
    exact ((bb Z hZ v).eg hn x y hxy).symm
  have hprod:= aT.gT (Z x-Z y) (vN.mpr (hZ.ne hxy))
  dsimp only [L,M,S]
  linear_combination harch+ (w4 ℚ K:vb)⁻¹ *hfin+hprod
lemma sZ (x:P) :0≤S Z hZ x:= by
  apply xz
  · exact vp (fun v _=> vk (aT.eT v)
      (xA (fun ω=> (bu Z v ω).bS x)))
  · exact vk (by positivity) (vp (fun v _=> (bb Z hZ v).bS x))
end WeakPinned.bA
namespace WeakPinned.az.ap
open MeasureTheory
variable {P:Type u3} [vd P] [vh P]
variable (d:ap P)
def count (r:vb) (C:u0 P) :vb:= (d.ex r).count C
def av (C:u0 P) :vb:= if 2≤C.card then ∫ r,d.count r C else 0
lemma sl (m:Multiset (u0 P)) (f:u0 P → vb) :
    (m.map f).sum= ∑ C, (m.count C:vb) *f C:= by
  induction m using Multiset.induction_on with
  | empty=> simp
  | @cons a m ih=>
      simp only [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.count_cons]
      simp_rw [Nat.cast_add,zR]
      rw [vg]
      simp [add_comm]
lemma fd (f:u0 P → vb) (r:vb) :
    d.cz f r= ∑ C,d.count r C*f C:= sl _ _
lemma iI (r:vb) (C:u0 P) :0≤d.count r C:= wb _
lemma kr (r:vb) (C:u0 P) (x y:P) (hx:x∈C) (hy:y∈C) :
    d.count r C≤d.bc r x y:= by
  rw [bc,d.fd]
  calc
    d.count r C=d.count r C* (if x∈C ∧ y∈C then (1:vb) else 0) := by simp [hx,hy]
    _≤_:= yn (f:= fun D=> d.count r D* (if x∈D ∧ y∈D then (1:vb) else 0)) (fun D _=> vk (d.iI r D) (by positivity)) (vG C)
lemma pQ (C:u0 P) :vq (fun r=> d.count r C) := by
  let F:u0 (u0 P) × u0 (u0 P) → vb:= fun st=>
    (((st.1.filter (fun D=> ¬uY P < 2*D.card)).val+
       st.2.val.map (fun D=> Dᶜ)).count C:vb)
  have hh:vq (fun r=> F (d.bH r,d.bo r)) :=
    (vX F).comp (d.gR.prodMk d.eV)
  change vq (fun r=> F (d.bH r,d.bo r))
  exact hh
lemma gP (hn:2≤uY P) (C:u0 P) (hC:2≤C.card) :
    vA (fun r=> d.count r C) := by
  obtain ⟨x,hx,y,hy,hxy⟩ := xK.mp hC
  apply (d.c3 hn x y hxy).mono' (d.pQ C).aestronglyMeasurable
  filter_upwards with r
  simpa only [vF,vS (d.iI r C)] using d.kr r C x y hx hy
lemma bp (C:u0 P) :0≤d.av C:= by
  unfold av
  split_ifs
  · exact xA (fun r=> d.iI r C)
  · rfl
lemma rx (C:u0 P) (hC:C.card≤1) :d.av C=0:= by
  simp [av,show ¬2≤C.card by omega]
lemma lP (hn:2≤uY P) (C:u0 P) (x y:P)
    (hxy:x≠y) (hx:x∈C) (hy:y∈C) :
    d.av C≤d.aY x y hxy:= by
  have hC:2≤C.card:= xK.mpr ⟨x,hx,y,hy,hxy⟩
  rw [av,wH hC,aY]
  exact wP (d.gP hn C hC) (d.c3 hn x y hxy)
    (fun r=> d.kr r C x y hx hy)
lemma dr (hn:2≤uY P) (f:u0 P → vb)
    (hf: ∀ C,C.card≤1 → f C=0) :
    (∫ r,d.cz f r) = ∑ C,d.av C*f C:= by
  have hi (C:u0 P) :vA (fun r=> d.count r C*f C) := by
    by_cases hC:2≤C.card
    · exact (d.gP hn C hC).mul_const _
    · simp [hf C (by omega)]
  simp_rw [d.fd]
  rw [vI _ (fun C _=> hi C)]
  apply vc wF
  intro C _
  by_cases hC:2≤C.card
  · simp [av,hC,y8]
  · simp [av,hC,hf C (by omega)]
lemma gt (hn:2≤uY P) (x y:P) (hxy:x≠y) :
    (∑ C,d.av C* (if x∈C ∧ y∈C then (1:vb) else 0)) =
      d.aY x y hxy:= by
  symm
  apply d.dr hn
  intro C hC
  have hh: ¬(x∈C ∧ y∈C) := by
    rintro ⟨hx,hy⟩
    have:= xK.mpr ⟨x,hx,y,hy,hxy⟩
    omega
  simp [hh]
section Param
variable {Ω:Type u4} [vt Ω] (D:Ω → ap P)
    (hD: ∀ x y,vq (fun ω=> (D ω).au x y))
include hD
lemma lk (C:u0 P) :
    vq (fun p:Ω × vb=> (D p.1).count p.2 C) := by
  let F:u0 (u0 P) × u0 (u0 P) → vb:= fun st=>
    (((st.1.filter (fun E=> ¬uY P < 2*E.card)).val+
       st.2.val.map (fun E=> Eᶜ)).count C:vb)
  have hm:vq (fun p:Ω×vb=> ((D p.1).bH p.2, (D p.1).bo p.2)) :=
    (eA (P:=P) (Ω:=Ω×vb) (fun p:Ω×vb=> D p.1)
      (fun x y=> (hD x y).comp vW) xN v8).prodMk
    (ds (P:=P) (Ω:=Ω×vb) (fun p:Ω×vb=> D p.1)
      (fun x y=> (hD x y).comp vW) xN v8)
  have hh:vq (fun p:Ω×vb=> F ((D p.1).bH p.2, (D p.1).bo p.2)) :=
    (vX F).comp hm
  change vq (fun p:Ω×vb=> F ((D p.1).bH p.2, (D p.1).bo p.2))
  exact hh
lemma ma (C:u0 P) :vq (fun ω=> (D ω).av C) := by
  unfold av
  split_ifs with hC
  · exact (lk D hD C).stronglyMeasurable.integral_prod_right.measurable
  · exact vE
lemma db {μ:vs Ω}
    (hi: ∀ x y,vA (fun ω=> (D ω).au x y) μ)
    (hn:2≤uY P) (C:u0 P) :
    vA (fun ω=> (D ω).av C) μ:= by
  by_cases hC:2≤C.card
  · obtain ⟨x,hx,y,hy,hxy⟩ := xK.mp hC
    apply (em D hD hi hn x y hxy).mono'
      (ma D hD C).aestronglyMeasurable
    filter_upwards with ω
    simpa only [vF,vS ((D ω).bp C)] using
      (D ω).lP hn C x y hxy hx hy
  · simp only [av,hC,xr]
    exact w9 _ _ _
lemma lY {μ:vs Ω}
    (hi: ∀ x y,vA (fun ω=> (D ω).au x y) μ)
    (hn:2≤uY P) (x y:P) (hxy:x≠y) :
    (∑ C, (∫ ω, (D ω).av C ∂μ) * (if x∈C ∧ y∈C then (1:vb) else 0)) =
      ∫ ω, (D ω).aY x y hxy ∂μ:= by
  simp_rw [← y8]
  rw [← vI _ (fun C _=> (db D hD hi hn C).mul_const _)]
  exact wY (vr (fun ω=> (D ω).gt hn x y hxy))
end Param
end WeakPinned.az.ap
end
end
end
end
end
end
-- aC
section
universe u1 u2 u3 u4 u5
section
section
open NumberField
section
open MeasureTheory
section
open MeasureTheory
open scoped ENNReal
section
open MeasureTheory NumberField
section
open MeasureTheory
namespace WeakPinned.aC
variable {P:Type u1} [vd P] [vh P]
def aB (B:u0 P) (x:P) :vb:= if x∈B then 1/B.card else 0
def aS (B:u0 P) (x y:P) :vb:=
  if x∈B ∧ y∈B ∧ x≠y then 1/ ((B.card:vb) * (B.card - 1)) else 0
def gc (B:u0 P) (x y:P) :vb:=
  if x∈B ∧ x≠y then
    if y∈B then 1/ ((uY P:vb) * (B.card - 1))
    else 1/ ((uY P:vb) *B.card)
  else 0
lemma bY (B:u0 P) (hB:B.Nonempty) : ∑ x,aB B x=1:= by
  classical
  rw [show (∑ x,aB B x) = ∑ x∈B,1/ (B.card:vb) by simp [aB]]
  simp [hB.card_ne_zero]
lemma cx (B:u0 P) (hB:2≤B.card) (x:P) :
    ∑ y,aS B x y=aB B x:= by
  classical
  by_cases hx:x∈B
  · have hk: (B.card:vb) ≠0:= by exact_mod_cast (by omega:B.card≠0)
    have hk1: (B.card:vb) - 1≠0:= by
      have: (2:vb) ≤B.card:= by exact_mod_cast hB
      linarith
    have he: ∀ y,aS B x y=if y∈B.erase x then
        1/ ((B.card:vb) * (B.card - 1)) else 0:= by
      intro y
      simp only [aS,hx,wX,xa,ne_comm (a:= y)]
      simp only [and_comm]
    simp_rw [he]
    simp only [x9,v7,v4,
      wz,wN hx]
    rw [xT (by omega)]
    simp only [yK,aB,hx,xr]
    field_simp
  · simp [aS,aB,hx]
omit [vd P] in
lemma eM (B:u0 P) (x y:P) :aS B x y=aS B y x:= by
  simp only [aS,and_left_comm,ne_comm]
omit [vd P] in
lemma ke (B:u0 P) (x:P) :aS B x x=0:= by
  simp [aS]
omit [vh P] in
lemma cB (B:u0 P) (hB:2≤B.card) :
    2≤uY P:= hB.trans (wl B)
lemma fD (B:u0 P) (hB:2≤B.card) (x y:P) :
    gc B x y= (B.card:vb) /uY P*aS B x y+
      aB B x/uY P* (if y∈B then 0 else 1) := by
  have hk: (B.card:vb) ≠0:= by exact_mod_cast (by omega:B.card≠0)
  have hn: (uY P:vb) ≠0:= by
    exact_mod_cast (by have:= cB B hB; omega:Fintype.card P≠0)
  have hk1: (B.card:vb) - 1≠0:= by
    have: (2:vb) ≤B.card:= by exact_mod_cast hB
    linarith
  by_cases hx:x∈B <;> by_cases hy:y∈B <;> by_cases hxy:x=y
  all_goals simp_all [gc,aS,aB]
  all_goals field_simp
lemma sm (B:u0 P) (hB:2≤B.card) (x:P) :
    ∑ y,gc B x y=aB B x:= by
  have hn: (uY P:vb) ≠0:= by
    exact_mod_cast (by have:= cB B hB; omega:Fintype.card P≠0)
  have hout: (∑ y:P, (if y∈B then (0:vb) else 1)) =
      uY P - (B.card:vb) := by
    have he: ∀ y:P, (if y∈B then (0:vb) else 1) =
        if y∈Bᶜ then 1 else 0:= by intro y; simp
    simp_rw [he]
    simp only [x9,v7,v4,
      wz,w8,CG,
      xT (wl B)]
  simp_rw [fD B hB,vg,
    ← vi,cx B hB,hout]
  field_simp
  ring
lemma oD (B:u0 P) (hB:2≤B.card) (y:P) :
    ∑ x,gc B x y=1/uY P:= by
  have hk: (B.card:vb) ≠0:= by exact_mod_cast (by omega:B.card≠0)
  have hne:B.Nonempty:= wa.mp (by omega)
  simp_rw [fD B hB,vg,
    ← vi,eM B _ y,cx B hB,
    ← vz, ← w2,bY B hne]
  by_cases hy:y∈B <;> simp [aB,hy]
  field_simp
lemma mQ (B:u0 P) (x:P) :gc B x x=0:= by
  simp [gc]
def c5 (B:u0 P) (x y:P) :vb:=
  aS B x y - 2*gc B x y+aS uZ x y
lemma qO (B:u0 P) (x:P) :c5 B x x=0:= by
  simp [c5,ke,mQ]
lemma mY (B:u0 P) (hB:2≤B.card) (x:P) :
    (∑ y,c5 B x y) =1/uY P - aB B x:= by
  have hP:2≤ (uZ:u0 P).card:= cB B hB
  simp_rw [c5,vg,vy,
    ← vi,cx B hB,sm B hB,
    cx uZ hP]
  simp only [aB,vG,xr,vK]
  ring
lemma rH (B:u0 P) (hB:2≤B.card) (y:P) :
    (∑ x,c5 B x y) =aB B y - 1/uY P:= by
  have hP:2≤ (uZ:u0 P).card:= cB B hB
  simp_rw [c5,vg,vy,
    ← vi,oD B hB,eM B _ y,
    eM uZ _ y,cx B hB,
    cx uZ hP]
  simp only [aB,vG,xr,vK]
  ring
lemma qv (H L:P → P → vb) (b:vb) (S:P → vb)
    (hdiag: ∀ x,H x x=0)
    (hmass: (∑ x, ∑ y,H x y) =0)
    (hmarg: ∀ x, (∑ y,H x y) + ∑ y,H y x=0)
    (hL: ∀ x y,x≠y → L x y=b+S x+S y) :
    (∑ x, ∑ y,H x y*L x y) =0:= by
  have hterm (x y:P) :H x y*L x y=H x y* (b+S x+S y) := by
    by_cases h:x=y
    · subst y; simp [hdiag]
    · rw [hL x y h]
  simp_rw [hterm,wB,vg]
  have hb: (∑ x, ∑ y,H x y*b) = (∑ x, ∑ y,H x y) *b:= by
    simp_rw [vz]
  rw [hb,hmass,wS,xX]
  have ai: (∑ x, ∑ y,H x y*S x) = ∑ x, (∑ y,H x y) *S x:= by
    simp_rw [vz]
  have aj: (∑ x, ∑ y,H x y*S y) = ∑ x, (∑ y,H y x) *S x:= by
    rw [vC]
    simp_rw [vz]
  rw [ai,aj, ← vg]
  apply ws
  intro x _
  rw [← zR,hmarg,wS]
lemma qY (B:u0 P) (hB:2≤B.card)
    (L:P → P → vb) (b:vb) (S:P → vb)
    (hL: ∀ x y,x≠y → L x y=b+S x+S y) :
    (∑ x, ∑ y,c5 B x y*L x y) =0:= by
  apply qv _ _ b S (qO B) _ _ hL
  · simp_rw [mY B hB,vy]
    have hn: (uY P:vb) ≠0:= by
      exact_mod_cast (by have:= cB B hB; omega:Fintype.card P≠0)
    rw [bY B (wa.mp (by omega))]
    simp [hn]
  · intro x
    rw [mY B hB,rH B hB]
    ring
def aq (B C:u0 P) :vb:= ∑ x∈C, ∑ y∈C,aS B x y
def fl (B C:u0 P) :vb:= ∑ x∈C, ∑ y∈C,gc B x y
def af (B C:u0 P) :vb:= ((B∩C).card:vb) /B.card
omit [vd P] in
lemma cn (B C:u0 P) : ∑ x∈C,aB B x=af B C:= by
  simp only [aB,x9,v4,wz,Cf,
    af,Finset.inter_comm]
omit [vd P] in
lemma er (B C:u0 P) :
    aq B C= ((B∩C).card:vb) * ((B∩C).card - 1) /
      ((B.card:vb) * (B.card - 1)) := by
  classical
  unfold aq aS
  rw [← Finset.sum_product C C (fun xy:P × P=>
    if xy.1∈B ∧ xy.2∈B ∧ xy.1≠xy.2 then
      1/ ((B.card:vb) * (B.card - 1)) else 0), ← wd]
  have hf: (C ×ˢ C).filter (fun xy=> xy.1∈B ∧ xy.2∈B ∧ xy.1≠xy.2) =
      (B∩C).offDiag:= by
    ext ⟨x,y⟩
    simp only [vm,wU,Ct,vL]
    tauto
  rw [hf,v4,wz,Ck, ← Nat.mul_sub_one]
  by_cases hb: (B∩C).card=0
  · simp [hb]
  · rw [Nat.cast_mul,xT (by omega),yK]
    ring
omit [vd P] in
lemma qb (B C:u0 P) :
    (∑ y∈C,if y∈B then (0:vb) else 1) =
      (C.card:vb) - (B∩C).card:= by
  have he: ∀ y, (if y∈B then (0:vb) else 1) =
      if y∉B then 1 else 0:= by intro y; split_ifs <;> rfl
  simp_rw [he]
  rw [← wd]
  rw [show C.filter (fun y=> y∉B) =C \ B by ext y; simp]
  simp only [v4,wz,w8,Finset.card_sdiff,
    xT (vZ Bn)]
lemma o5 (B C:u0 P) (hB:2≤B.card) :
    fl B C= (B.card:vb) /uY P*aq B C+
      af B C/uY P* ((C.card:vb) - (B∩C).card) := by
  unfold fl
  simp_rw [fD B hB,vg, ← vi,
    qb B C, ← vz, ← w2,cn B C]
  rfl
omit [vd P] in
lemma bf (B C:u0 P) :0≤af B C:= by
  unfold af
  positivity
omit [vd P] in
lemma dz (B C:u0 P) :af B C≤1:= by
  unfold af
  apply div_le_one_of_le₀
  · exact_mod_cast vZ (zy (s₂:= C))
  · positivity
omit [vd P] in
lemma bR (B C:u0 P) :0≤aq B C:= by
  unfold aq aS
  apply vp
  intro x _
  apply vp
  intro y _
  split_ifs with h
  · have:2≤B.card:= xK.mpr ⟨x,h.1,y,h.2.1,h.2.2⟩
    have: (2:vb) ≤B.card:= by exact_mod_cast this
    have:0≤ (B.card:vb) - 1:= by linarith
    positivity
  · rfl
private lemma pair_fraction (k b:vb) (hk:k≠0) (hk1:k - 1≠0) :
    b* (b-1) / (k*(k-1)) = (b/k)^2 - (b/k)*(1-b/k)/(k-1) := by
  field_simp
  ring
omit [vd P] in
lemma gw (B C:u0 P) (hB:2≤B.card) :
    aq B C= (af B C)^2 - af B C* (1-af B C) /
      ((B.card:vb) - 1) := by
  have hk: (B.card:vb) ≠0:= by exact_mod_cast (by omega:B.card≠0)
  have hk1: (B.card:vb) - 1≠0:= by
    have: (2:vb) ≤B.card:= by exact_mod_cast hB
    linarith
  rw [er,af,pair_fraction _ _ hk hk1]
lemma je (B C:u0 P) (hB:2≤B.card) :
    fl B C=af uZ C*af B C -
      (B.card:vb) /uY P*
        (af B C* (1-af B C) / ((B.card:vb)-1)) := by
  have hk: (B.card:vb) ≠0:= by exact_mod_cast (by omega:B.card≠0)
  rw [o5 B C hB,gw B C hB]
  simp only [af,v7,vK]
  field_simp
  ring
lemma mP (B C:u0 P) (hB:2≤B.card) :
    fl B C≤af uZ C*af B C:= by
  rw [je B C hB]
  have hp:= bf B C
  have hp1:= dz B C
  have hk: (2:vb) ≤B.card:= by exact_mod_cast hB
  have hk0:0≤ (B.card:vb) - 1:= by linarith
  have hp10:0≤1-af B C:= yd.mpr hp1
  have hh:0≤ (B.card:vb) /uY P*
      (af B C* (1-af B C) / ((B.card:vb)-1)) := by positivity
  linarith
lemma ox (B C:u0 P) (hB:2≤B.card) :
    (∑ x∈C, ∑ y∈C,c5 B x y) =
      (af B C - af uZ C)^2+
      (2* (B.card:vb) /uY P - 1) *
        (af B C* (1-af B C) / ((B.card:vb)-1)) -
      af uZ C* (1-af uZ C) /
        ((uY P:vb)-1) := by
  have hP:2≤ (uZ:u0 P).card:= cB B hB
  simp_rw [c5,vg,vy, ← vi]
  change aq B C - 2*fl B C+aq uZ C=_
  rw [gw B C hB,je B C hB,
    gw uZ C hP]
  simp only [vK]
  ring
private lemma pair_fraction_bounds (n m:vb) (hm:2≤ m) (hmn:m≤n) :
    (1/2) * (m/n)^2≤ m*(m-1)/(n*(n-1)) ∧
      m*(m-1)/(n*(n-1)) ≤ (m/n)^2:= by
  have hn:0 < n:= by linarith
  have hn1:0 < n-1:= by linarith
  have hmn0:0≤ m/n:= wZ (by linarith) hn.le
  have hlow:m/(2*n) ≤ (m-1)/(n-1) := by
    apply (yj (by positivity) hn1).mpr
    nlinarith [vk hn.le (show 0≤ m-2 by linarith)]
  have hupp: (m-1)/(n-1) ≤ m/n:= by
    apply (yj hn1 hn).mpr
    nlinarith
  have he:m*(m-1)/(n*(n-1)) = (m/n)*((m-1)/(n-1)) := by
    field_simp
  rw [he]
  constructor
  · calc
      (1/2) * (m/n)^2= (m/n)*(m/(2*n)) := by ring
      _≤_:= va hlow hmn0
  · simpa only [sq] using va hupp hmn0
lemma cu (C:u0 P) (hC:2≤C.card) :
    (1/2) * (af uZ C)^2≤aq uZ C ∧
      aq uZ C≤ (af uZ C)^2:= by
  rw [er]
  simp only [af,v7,vK]
  apply pair_fraction_bounds
  · exact_mod_cast hC
  · exact_mod_cast wl C
omit [vd P] in
lemma pE (B C:u0 P) (hB:2≤B.card) :
    (1/2) * (if 2/ (B.card:vb) ≤af B C then (af B C)^2 else 0) ≤
      aq B C:= by
  split_ifs with hp
  · have hk:0 < (B.card:vb) := by exact_mod_cast (by omega:0 < B.card)
    have hb: (2:vb) ≤ (B∩C).card:=
      (div_le_div_iff_of_pos_right hk).mp hp
    rw [er,af]
    exact (pair_fraction_bounds _ _ hb
      (by exact_mod_cast vZ (zy (s₂:= C)))).1
  · simpa only [v9] using bR B C
omit [vd P] in
lemma dP (B C:u0 P) (hC:C.card≤1) :aq B C=0:= by
  unfold aq
  apply ws
  intro x hx
  apply ws
  intro y hy
  have:x=y:= Av.mp hC x hx y hy
  subst y
  exact ke B x
lemma nD (B C:u0 P) (hC:C.card≤1) :fl B C=0:= by
  unfold fl
  apply ws
  intro x hx
  apply ws
  intro y hy
  have:x=y:= Av.mp hC x hx y hy
  subst y
  exact mQ B x
omit [vd P] in
lemma hJ (B C:u0 P) (hB:2≤B.card) (hC:C.card≤1) :
    (if 2/ (B.card:vb) ≤af B C then (af B C)^2 else 0) =0:= by
  have hk:0 < (B.card:vb) := by exact_mod_cast (by omega:0 < B.card)
  have hi: (B∩C).card≤1:= (vZ Bn).trans hC
  have hiR: ((B∩C).card:vb) < 2:= by exact_mod_cast (by omega: (B∩C).card < 2)
  have hp:af B C < 2/ (B.card:vb) :=
    (div_lt_div_iff_of_pos_right hk).mpr hiR
  simp only [zk.mpr hp,xr]
def cE (B C:u0 P) :vb:= aq B C - 2*fl B C+
    aq uZ C
lemma nS (B C:u0 P) :
    cE B C= ∑ x∈C, ∑ y∈C,c5 B x y:= by
  simp only [cE,aq,fl,c5,
    vg,vy,vi]
lemma mZ (B C:u0 P) (hC:C.card≤1) :cE B C=0:= by
  simp [cE,dP _ _ hC,nD _ _ hC]
private lemma correction_bound (p k ε:vb) (hp:0≤p) (hp1:p≤1)
    (hk:0 < k-1) (he:1/(k-1) ≤ε) :
    0≤p*(1-p)/(k-1) ∧ p*(1-p)/(k-1) ≤ε*p:= by
  have hε:0≤ε:= (by positivity:0≤1/(k-1)).trans he
  constructor
  · exact wZ (vk hp (yd.mpr hp1)) hk.le
  · calc
      p*(1-p)/(k-1) ≤p/(k-1) := by
        apply vV _ hk.le
        nlinarith [yw p]
      _=p* (1/(k-1)) := by ring
      _≤p*ε:= va he hp
      _=_:= xn _ _
lemma p6 (B C:u0 P) (hB:2≤B.card) (ε:vb)
    (hk:1/ ((B.card:vb)-1) ≤ε)
    (hn:1/ ((uY P:vb)-1) ≤ε) :
    (af B C - af uZ C)^2 -
      ε* (af B C+af uZ C) ≤cE B C:= by
  have hkr: (2:vb) ≤B.card:= by exact_mod_cast hB
  have hnr: (2:vb) ≤uY P:= by exact_mod_cast cB B hB
  have hp:= correction_bound (af B C) (B.card:vb) ε
    (bf B C) (dz B C) (by linarith) hk
  have ha:= correction_bound (af uZ C) (uY P:vb) ε
    (bf _ C) (dz _ C) (by linarith) hn
  rw [nS,ox B C hB]
  have hc:0≤2* (B.card:vb) /uY P:= by positivity
  nlinarith [vk hc hp.1]
section Family
variable {I:Type u2} [vd I]
variable (w:I → vb) (B:I → u0 P)
lemma ie (C:u0 P) (M:vb)
    (hdom: ∀ x, (∑ i,w i*aB (B i) x) ≤M*aB uZ x) :
    (∑ i,w i*af (B i) C) ≤M*af uZ C:= by
  simp_rw [← cn,vi]
  rw [vC]
  exact ve fun x _=> hdom x
lemma pC (C:u0 P) (M ε:vb)
    (hw: ∀ i,0≤w i) (hW: (∑ i,w i) ≤1) (hε:0≤ε)
    (hB: ∀ i,2≤ (B i).card)
    (hk: ∀ i,1/ (((B i).card:vb)-1) ≤ε)
    (hn:1/ ((uY P:vb)-1) ≤ε)
    (hmean: (∑ i,w i*af (B i) C) ≤M*af uZ C) :
    (∑ i,w i* (af (B i) C - af uZ C)^2) -
      ε*(M+1)*af uZ C≤ (∑ i,w i*cE (B i) C) := by
  let a:= af uZ C
  have ha:0≤a:= bf _ _
  have hc: (∑ i,w i*af (B i) C) + (∑ i,w i)*a≤ (M+1)*a:= by
    have:= vu hW ha
    dsimp [a] at*
    linarith
  calc
    _≤ (∑ i,w i* (af (B i) C - a)^2) -
        ε*((∑ i,w i*af (B i) C)+(∑ i,w i)*a) := by
      have:= va hc hε
      dsimp [a] at*
      nlinarith
    _= ∑ i,w i* ((af (B i) C - a)^2 - ε*(af (B i) C+a)) := by
      simp only [wB,vi,vz]
      rw [sub_add_eq_sub_sub, ← vy, ← vy]
      apply vc wF
      intro i _
      ring
    _≤_:= ve fun i _=> va
      (p6 (B i) C (hB i) ε (hk i) hn) (hw i)
lemma sE (C:u0 P) (M ε τ:vb)
    (hw: ∀ i,0≤w i) (hW: (∑ i,w i) ≤1) (hM:0≤M) (hε:0≤ε)
    (hτ:0 < τ) (hC:2≤C.card) (ha:τ≤af uZ C)
    (hB: ∀ i,2≤ (B i).card)
    (hk: ∀ i,1/ (((B i).card:vb)-1) ≤ε)
    (hn:1/ ((uY P:vb)-1) ≤ε)
    (hmean: (∑ i,w i*af (B i) C) ≤M*af uZ C) :
    (∑ i,w i* (af (B i) C - af uZ C)^2) -
      (2*ε*(M+1)/τ)*aq uZ C≤ (∑ i,w i*cE (B i) C) := by
  have hcomp:= (cu C hC).1
  have ha0:= bf (uZ:u0 P) C
  have hmass:af uZ C≤2*aq uZ C/τ:= by
    apply (wq hτ).mpr
    nlinarith [vu ha ha0]
  have herr:= va hmass (show 0≤ε*(M+1) by positivity)
  have h:= pC w B C M ε hw hW hε hB hk hn hmean
  have he:ε*(M+1)*(2*aq uZ C/τ) =
      (2*ε*(M+1)/τ)*aq uZ C:= by ring
  rw [he] at herr
  linarith
lemma sF (C:u0 P) (M:vb)
    (hw: ∀ i,0≤w i) (hM:0≤M) (hC:2≤C.card)
    (hB: ∀ i,2≤ (B i).card)
    (hmean: (∑ i,w i*af (B i) C) ≤M*af uZ C) :
    (1/2) * (∑ i,w i* (if 2/ ((B i).card:vb) ≤af (B i) C then
      (af (B i) C)^2 else 0)) - 4*M*aq uZ C≤
      (∑ i,w i*cE (B i) C) := by
  let a:= af uZ C
  have ha0:0≤a:= bf _ _
  have hp0:= bR (uZ:u0 P) C
  have hc:= (cu C hC).1
  have hterm (i:I) :
      (1/2)*(if 2/ ((B i).card:vb) ≤af (B i) C then
        (af (B i) C)^2 else 0) - 2*a*af (B i) C≤cE (B i) C:= by
    have ai:= pE (B i) C (hB i)
    have aj:= mP (B i) C (hB i)
    dsimp [cE,a] at*
    linarith
  have hs:= ve (s:= uZ) (fun i _=>
    va (hterm i) (hw i))
  have he: (∑ i,w i* ((1/2)*(if 2/ ((B i).card:vb) ≤af (B i) C then
        (af (B i) C)^2 else 0) - 2*a*af (B i) C)) =
      (1/2)*(∑ i,w i* (if 2/ ((B i).card:vb) ≤af (B i) C then
        (af (B i) C)^2 else 0)) - 2*a*(∑ i,w i*af (B i) C) := by
    rw [vi,vi, ← vy]
    apply vc wF
    intro i _
    ring
  rw [he] at hs
  have hmean':= va hmean (show 0≤2*a by positivity)
  have hcomp:= va hc (show 0≤4*M by positivity)
  dsimp [a] at*
  nlinarith
end Family
section CellIntegral
variable {Ω:Type u3} [vt Ω]
local instance:vt (u0 P) := ⊤
local instance:DiscreteMeasurableSpace (u0 P) := ⟨fun _=> trivial⟩
section Quantitative
variable {I:Type u5} [vd I]
def ar (w:I → vb) (B:I → u0 P) (T:vb) (D:u0 P) :vb:=
  if T < D.card then
    ∑ i,w i* (af (B i) D - af uZ D)^2
  else (1/2) * ∑ i,w i*
    (if 2/ ((B i).card:vb) ≤af (B i) D then (af (B i) D)^2 else 0)
lemma eF (w:I → vb) (B:I → u0 P) (T:vb)
    (hT:1≤T) (hB: ∀ i,2≤ (B i).card) (D:u0 P) (hD:D.card≤1) :
    ar w B T D=0:= by
  have hd: (D.card:vb) ≤T:= (by exact_mod_cast hD: (D.card:ℝ) ≤1).trans hT
  simp [ar,BW.mpr hd,hJ _ _ (hB _) hD]
lemma oF (w:I → vb) (B:I → u0 P) (T M ε τ:vb)
    (hw: ∀ i,0≤w i) (hW: (∑ i,w i) ≤1)
    (hT:1≤T) (hM:0≤M) (hε:0≤ε) (hτ:0 < τ)
    (hscale:τ*uY P≤T)
    (hB: ∀ i,2≤ (B i).card)
    (hk: ∀ i,1/ (((B i).card:vb)-1) ≤ε)
    (hn:1/ ((uY P:vb)-1) ≤ε)
    (hdom: ∀ x, (∑ i,w i*aB (B i) x) ≤M*aB uZ x)
    (D:u0 P) :
    ar w B T D≤ (∑ i,w i*cE (B i) D) +
      (2*ε*(M+1)/τ)*aq uZ D+
      4*M*(if (D.card:vb) ≤T then aq uZ D else 0) := by
  have hmean:= ie w B D M hdom
  have herr:0≤ (2*ε*(M+1)/τ)*aq uZ D:= by
    exact vk (wZ (vk (vk (by norm_num) hε)
      (by linarith)) hτ.le) (bR _ _)
  by_cases hD:T < (D.card:vb)
  · have hd2:2≤D.card:= by
      have: (1:vb) < D.card:= hT.trans_lt hD
      exact_mod_cast (show 1 < D.card by exact_mod_cast this)
    have hnp:0 < (uY P:vb) := by
      exact_mod_cast (show 0 < uY P by have:= wl D; omega)
    have ha:τ≤af uZ D:= by
      simp only [af,v7,vK]
      exact (wq hnp).mpr (hscale.trans hD.le)
    have hh:= sE w B D M ε τ hw hW hM hε hτ hd2 ha hB hk hn hmean
    simp only [ar,hD,xr,zk.mpr hD,v9,wQ]
    linarith
  · simp only [ar,hD,xr,BW.mp hD]
    by_cases hd2:2≤D.card
    · have hh:= sF w B D M hw hM hd2 hB hmean
      linarith
    · have hd1:D.card≤1:= by omega
      simp [hJ _ _ (hB _) hd1,mZ _ _ hd1,
        dP _ _ hd1]
end Quantitative
end CellIntegral
end WeakPinned.aC
end
end
end
end
end
end
end
-- ArithmeticVariance
section
universe u1 u2 u3 u4 u5 u6 u7
section
section
open NumberField
section
open MeasureTheory
section
open MeasureTheory
open scoped ENNReal
section
open MeasureTheory NumberField
section
open MeasureTheory
namespace WeakPinned.bA
open az
variable {P:Type u1} [vd P] [vh P]
variable {K:Type u2} [xF K] [vD K]
variable (Z:P → K) (hZ:vf Z)
def da (C:u0 P) :vb:=
  (∑ v:vx K,aT.bs v* ∫ ω, (bu Z v ω).av C ∂a6.aN) +
    (w4 ℚ K:vb)⁻¹ * ∑ v∈bO Z hZ, (bb Z hZ v).av C
lemma lI (C:u0 P) :0≤da Z hZ C:= by
  exact xz
    (vp (fun v _=> vk (aT.eT v)
      (xA (fun ω=> (bu Z v ω).bp C))))
    (vk (by positivity) (vp (fun v _=> (bb Z hZ v).bp C)))
lemma kn (hn:2≤uY P) (x y:P) (hxy:x≠y) :
    (∑ C,da Z hZ C* (if x∈C ∧ y∈C then (1:vb) else 0)) =L Z hZ x y hxy:= by
  simp only [da,zR,vg,vz,
    w1,L]
  rw [← vi]
  congr 1
  · rw [vC]
    apply vc wF
    intro v _
    rw [← vi,ap.lY (bu Z v) (bG Z hZ v)
      (aU Z hZ v) hn x y hxy]
  · congr 1
    rw [vC]
    apply vc wF
    intro v _
    exact (bb Z hZ v).gt hn x y hxy
end WeakPinned.bA
namespace WeakPinned.aC
variable {P:Type u3} [vd P] [vh P]
def aa (m:u0 P → vb) (f:u0 P → vb) :vb:= ∑ C,m C*f C
def aK (m:u0 P → vb) (x y:P) :vb:=
  aa m (fun C=> if x∈C ∧ y∈C then 1 else 0)
lemma q1 (m:u0 P → vb) (b:vb) (S:P → vb)
    (hL: ∀ x y,x≠y → aK m x y=b+S x+S y)
    (B:u0 P) (hB:2≤B.card) :aa m (cE B) =0:= by
  have he:aa m (cE B) =
      ∑ x, ∑ y,c5 B x y*aK m x y:= by
    simp only [aa,nS]
    have hc (C:u0 P) : (∑ x∈C, ∑ y∈C,c5 B x y) =
        ∑ x, ∑ y,c5 B x y* (if x∈C ∧ y∈C then (1:vb) else 0) := by
      simp only [Ba,w8,v9,ite_and]
      simp only [z1,wj]
      simp
    simp_rw [hc,vi]
    rw [vC]
    apply vc wF
    intro x _
    rw [vC]
    apply vc wF
    intro y _
    simp only [aK,aa,vi]
    apply vc wF
    intro C _
    ring
  rw [he]
  exact qY B hB _ b S hL
lemma pq {I:Type u4} [vd I]
    (m:u0 P → vb) (hm: ∀ C,0≤ m C) (b:vb) (S:P → vb)
    (hL: ∀ x y,x≠y → aK m x y=b+S x+S y)
    (w:I → vb) (B:I → u0 P) (T M ε τ:vb)
    (hw: ∀ i,0≤w i) (hW: (∑ i,w i) ≤1)
    (hT:1≤T) (hM:0≤M) (hε:0≤ε) (hτ:0 < τ)
    (hscale:τ*uY P≤T)
    (hB: ∀ i,2≤ (B i).card)
    (hk: ∀ i,1/ (((B i).card:vb)-1) ≤ε)
    (hn:1/ ((uY P:vb)-1) ≤ε)
    (hdom: ∀ x, (∑ i,w i*aB (B i) x) ≤M*aB uZ x) :
    aa m (ar w B T) ≤
      (2*ε*(M+1)/τ)*aa m (aq uZ) +
      4*M*aa m (fun C=> if (C.card:vb) ≤T then aq uZ C else 0) := by
  have hh:= ve (s:= uZ) (fun C _=>
    va
      (oF w B T M ε τ hw hW hT hM hε hτ hscale hB hk hn hdom C) (hm C))
  simp only [wB,vg] at hh
  have hz: (∑ C,m C* ∑ i,w i*cE (B i) C) =0:= by
    simp_rw [vi]
    rw [vC]
    have hi (i:I) : (∑ C,m C* (w i*cE (B i) C)) =0:= by
      calc
        _=w i*aa m (cE (B i)) := by
          simp only [aa,vi]
          apply vc wF
          intro C _
          ring
        _=0:= by rw [q1 m b S hL _ (hB i),v9]
    simp_rw [hi]
    exact wj
  rw [hz,xX] at hh
  simp only [← wB] at hh
  change aa m (ar w B T) ≤_ at hh
  have he₁: (∑ C,m C* (2*ε*(M+1)/τ*aq uZ C)) =
      (2*ε*(M+1)/τ)*aa m (aq uZ) := by
    simp only [aa,vi]
    apply vc wF
    intro C _
    ring
  have he₂: (∑ C,m C* (4*M*(if (C.card:vb) ≤T then aq uZ C else 0))) =
      4*M*aa m (fun C=> if (C.card:vb) ≤T then aq uZ C else 0) := by
    simp only [aa,vi]
    apply vc wF
    intro C _
    ring
  rwa [he₁,he₂] at hh
end WeakPinned.aC
namespace WeakPinned.bA
open az aC
variable {P:Type u5} [vd P] [vh P]
variable {K:Type u6} [xF K] [vD K]
variable (ab ad:P → K) (ai:vf ab) (aj:vf ad)
def a0 (C:u0 P) :vb:= da ab ai C+da ad aj C
def bM (x:P) :vb:= S ab ai x+S ad aj x
def gg:vb:= 2*a6.rq - M ab ai - M ad aj
lemma bk (C:u0 P) :0≤a0 ab ad ai aj C:=
  xz (lI ab ai C) (lI ad aj C)
lemma eS (x:P) :0≤bM ab ad ai aj x:=
  xz (sZ ab ai x) (sZ ad aj x)
lemma eZ (hn:2≤uY P) (x y:P) (hxy:x≠y) :
    aK (a0 ab ad ai aj) x y=
      gg ab ad ai aj+bM ab ad ai aj x+bM ab ad ai aj y:= by
  simp only [aK,aa,a0,zR,vg]
  rw [kn ab ai hn x y hxy,kn ad aj hn x y hxy,
    eU ab ai hn x y hxy,eU ad aj hn x y hxy]
  simp only [gg,bM]
  ring
theorem na {I:Type u7} [vd I]
    (hnP:2≤uY P)
    (w:I → vb) (B:I → u0 P) (T js ε τ:vb)
    (hw: ∀ i,0≤w i) (hW: (∑ i,w i) ≤1)
    (hT:1≤T) (hM:0≤js) (hε:0≤ε) (hτ:0 < τ)
    (hscale:τ*uY P≤T)
    (hB: ∀ i,2≤ (B i).card)
    (hk: ∀ i,1/ (((B i).card:vb)-1) ≤ε)
    (hn:1/ ((uY P:vb)-1) ≤ε)
    (hdom: ∀ x, (∑ i,w i*aB (B i) x) ≤js*aB uZ x) :
    aa (a0 ab ad ai aj) (ar w B T) ≤
      (2*ε*(js+1)/τ)*aa (a0 ab ad ai aj) (aq uZ) +
      4*js*aa (a0 ab ad ai aj)
        (fun C=> if (C.card:vb) ≤T then aq uZ C else 0) :=
  pq _ (bk ab ad ai aj) _ _
    (eZ ab ad ai aj hnP) w B T js ε τ hw hW hT hM hε hτ hscale hB hk hn hdom
end WeakPinned.bA
end
end
end
end
end
end
end
-- SmallCells
section
universe u1 u2 u3 u4 u5 u6 u7 u8 u9
section
section
open NumberField
section
open MeasureTheory
section
open MeasureTheory
open scoped ENNReal
section
open MeasureTheory NumberField
section
open MeasureTheory
namespace WeakPinned.az.ap
open MeasureTheory
variable {P:Type u1} [vd P] [vh P]
variable (d:ap P)
def aP (x:P) (r:vb) :Prop:= uY P < 2*(d.bq r x).card
instance (x:P) (r:vb) :Ag (d.aP x r) := xv _
omit [vh P] in
lemma p9 (x:P) {r t:vb} (htr:t≤r) (hr:d.aP x r) :
    d.aP x t:= by
  classical
  have hc:= vZ (d.iU htr x)
  unfold aP at*
  omega
omit [vh P] in
lemma qQ (x:P) (r:vb) :d.aP x r ↔
    ∃ C:u0 P,uY P < 2*C.card ∧ ∀ y∈C,d.cr r x y:= by
  classical
  constructor
  · intro h; exact ⟨d.bq r x,h,fun y hy=> (d.cl r x y).mp hy⟩
  · rintro ⟨C,hc,hC⟩
    have hsub:C⊆d.bq r x:= fun y hy=> (d.cl r x y).mpr (hC y hy)
    have:= vZ hsub
    unfold aP
    omega
lemma mG (x:P) :z2 {r:vb | d.aP x r} := by
  classical
  simp_rw [d.qQ,zt]
  apply yx
  intro C
  simp only [Aa]
  apply Be
  · by_cases h:uY P < 2*C.card <;> simp [h]
  · simp_rw [yO]
    apply yC
    intro y
    apply yC
    intro hy
    by_cases hxy:x=y
    · simp [cr,hxy]
    · simp only [cr,hxy,zi]
      exact Cd Bw zL
def jU (x:P) :vb:= sSup {r:vb | d.aP x r}
lemma jj (hn:2≤uY P) (x:P) (r:vb) :
    d.aP x r ↔ r≤d.jU x:= by
  classical
  have hlo:d.aP x (-d.bF) := by
    classical
    unfold aP
    rw [d.e1 xP,vK]
    omega
  have hle: ∀ t,d.aP x t → t≤d.bF:= by
    classical
    intro t ht
    exact d.ek hn ⟨d.bq t x, (d.dh t _).mpr ⟨d.c2 t x,ht⟩⟩
  have hne:BP {t:vb | d.aP x t} := ⟨-d.bF,hlo⟩
  have hbd:Bb {t:vb | d.aP x t} := ⟨d.bF,fun t ht=> hle t ht⟩
  have hmem:d.aP x (d.jU x) := (d.mG x).csSup_mem hne hbd
  exact ⟨fun hr=> AH hbd hr,fun hr=> d.p9 x hr hmem⟩
lemma gL (x:P) (r:vb) :
    d.aP x r ↔ (d.bo r).Nonempty ∧ x∈d.fJ r:= by
  classical
  constructor
  · intro hs
    have hc:d.bq r x∈d.bo r:= (d.dh r _).mpr ⟨d.c2 r x,hs⟩
    exact ⟨⟨_,hc⟩,by rw [d.g1 hc]; exact d.c0 r x⟩
  · rintro ⟨⟨G,hG⟩,hx⟩
    rw [d.g1 hG] at hx
    obtain ⟨uz,uA⟩ := (d.dh r G).mp hG
    rwa [d.cL uz hx] at uA
lemma pn (hn:2≤uY P) (x:P) (h H:vb) (hH:0≤H) :
    (∫ r:vb,if d.aP x (h-r-H) ∧ ¬d.aP x (h-r+H) then (1:vb) else 0) =2*H:= by
  classical
  have he: (fun r:vb=> if d.aP x (h-r-H) ∧ ¬d.aP x (h-r+H) then (1:vb) else 0) =
      (Set.Ico (h-H-d.jU x) (h+H-d.jU x)).indicator (fun _=> (1:vb)) := by
    classical
    funext r
    simp only [d.jj hn,zk,xk,Set.mem_Ico]
    congr 1
    apply CO
    constructor <;> rintro ⟨ai,aj⟩ <;> constructor <;> linarith
  rw [he,x6 CL]
  rw [integral_Ico_eq_integral_Ioc, ← wD (by linarith:h-H-d.jU x≤h+H-d.jU x),AS]
  simp
  ring
def jh (y:P) (T:vb) :u0 (u0 P) := by
  classical
  exact uZ.filter (fun C=> ∃ r:vb,C=d.bq r y ∧ (C.card:vb) < T)
def a9 (y:P) (T:vb) :u0 P:= (d.jh y T).biUnion id
omit [vh P] in
lemma p7 (y:P) (T:vb) {C E:u0 P}
    (hC:C∈d.jh y T) (hE:E∈d.jh y T) :C⊆E ∨ E⊆C:= by
  classical
  obtain ⟨r,rfl,hr⟩ := (vm.mp hC).2
  obtain ⟨t,rfl,ht⟩ := (vm.mp hE).2
  rcases Bk t r with h | h
  · exact z6 (d.iU h y)
  · exact yM (d.iU h y)
lemma nE (y:P) (T:vb) (hT:0 < T) :
    ((d.a9 y T).card:vb) < T:= by
  classical
  by_cases hne: (d.jh y T).Nonempty
  · obtain ⟨C,hC,hmax⟩ := zH (d.jh y T) B5 hne
    have he:d.a9 y T=C:= by
      classical
      apply Finset.Subset.antisymm
      · intro x hx
        obtain ⟨E,hE,hx⟩ := xJ.mp hx
        change x∈E at hx
        rcases d.p7 y T hE hC with h | h
        · exact h hx
        · have he:C=E:= yU h (hmax E hE)
          simpa only [he] using hx
      · intro x hx
        exact xJ.mpr ⟨C,hC,hx⟩
    rw [he]
    obtain ⟨r,hr,ht⟩ := (vm.mp hC).2
    exact ht
  · rw [a9,wv.mp hne]
    simpa using hT
lemma jE (y x:P) (r T:vb)
    (hxy:y∈d.bq r x) (hT: ((d.bq r x).card:vb) < T) :
    x∈d.a9 y T:= by
  classical
  have he:= d.ed ((d.cl r x y).mp hxy)
  apply xJ.mpr
  refine ⟨d.bq r y, ?_, (d.cl r y x).mpr (d.rG ((d.cl r x y).mp hxy))⟩
  apply vm.mpr
  exact ⟨vG _,r,wF,by rwa [← he]⟩
end WeakPinned.az.ap
namespace WeakPinned.az.ap
open MeasureTheory
variable {P:Type u2} [vd P] [vh P]
variable (d:ap P)
lemma nF (y:P) (T:vb) (hne: (d.a9 y T).Nonempty) :
    y∈d.a9 y T:= by
  classical
  obtain ⟨x,hx⟩ := hne
  obtain ⟨C,hC,hx⟩ := xJ.mp hx
  obtain ⟨r,rfl,hr⟩ := (vm.mp hC).2
  apply xJ.mpr
  exact ⟨d.bq r y,hC,d.c0 r y⟩
lemma ji (hn:2≤uY P) (y:P)
    (τ:vb) (hτ:0 < τ) (hτ1:τ≤1) :
    ((d.a9 y (τ*uY P)).erase y).card≤τ*((uY P:vb)-1) := by
  classical
  have hn0:0 < (uY P:vb) := by exact_mod_cast (show 0 < uY P by omega)
  have hn1:0≤ (uY P:vb)-1:= by
    have: (2:vb) ≤uY P:= by exact_mod_cast hn
    linarith
  by_cases hne: (d.a9 y (τ*uY P)).Nonempty
  · have hy:= d.nF y _ hne
    have hc:= d.nE y (τ*uY P) (x1 hτ hn0)
    rw [wN hy,xT (zf.mpr hne),yK]
    nlinarith
  · rw [wv.mp hne]
    simp only [Finset.erase_empty,Finset.card_empty,Nat.cast_zero]
    exact vk hτ.le hn1
end WeakPinned.az.ap
namespace WeakPinned.a2
open MeasureTheory
variable {P:Type u3} [vd P] [vh P]
def av (p:P → vb) (C:u0 P) :vb:= ∑ y∈C,p y
omit [vd P] [vh P] in
lemma bp {p:P → vb} (hp: ∀ y,0≤p y) (C:u0 P) :0≤av p C:=
  vp (fun y _=> hp y)
omit [vd P] [vh P] in
lemma tJ {p:P → vb} (hp: ∀ y,0≤p y) {C D:u0 P} (h:C⊆D) :
    av p C≤av p D:= wA h (fun y _ _=> hp y)
omit [vh P] in
lemma s9 {p:P → vb} (hp: ∀ y,0≤p y) (h1: ∑ y,p y=1) (C:u0 P) :
    av p C≤1:= by rw [← h1]; exact tJ hp (xL C)
omit [vd P] in
lemma qH (p:P → vb) (C D:u0 P) :
    av p C=av p (C \ D) +av p (C∩D) := by
  classical
  symm
  have hh:= Finset.sum_sdiff (f:=p) (zy (s₁:=C) (s₂:=D))
  have he:C \ (C∩D) =C \ D:= by ext y; simp
  rw [he] at hh
  exact hh
lemma tv (p:P → vb) (hp: ∀ y,0≤p y) (h1: ∑ y,p y=1)
    (C D:u0 P) :1≤av p C+av p D+av p (C∪D)ᶜ := by
  classical
  rw [← h1]
  have he:= zA (C∪D) p
  have hu:= (Finset.sum_union_inter (s₁:=C) (s₂:=D) (f:=p))
  have hn:= bp hp (C∩D)
  unfold av at*
  linarith
lemma rJ (p:P → vb) (hp: ∀ y,0≤p y) (h1: ∑ y,p y=1)
    (C D:u0 P) (lam:vb) (hlam:0≤lam) (hlam2:lam≤1/2)
    (hC:av p C≤lam) :
    av p C≤2*lam*av p D+av p (C∪D)ᶜ := by
  classical
  have hc:= tv p hp h1 C D
  have hnC:= bp hp C
  have hnD:= bp hp D
  have hnE:= bp hp (C∪D)ᶜ
  have hp2:av p C≤1/2:= hC.trans hlam2
  nlinarith
end WeakPinned.a2
namespace WeakPinned.az.ap
open MeasureTheory
variable {P:Type u4} [vd P] [vh P]
variable (d:ap P)
lemma lt {r:vb} {x y:P} (hg: ¬ d.aP x r)
    (hy:y∈d.bq r x) :1≤d.bc r x y:= by
  classical
  have hs:= (d.cl r x y).mp hy
  rw [d.cD,wH hs]
  by_cases he: (d.bo r).Nonempty
  · have hx:x∉d.fJ r:= by
      intro hx
      exact hg ((d.gL x r).mpr ⟨he,hx⟩)
    have hy':y∉d.fJ r:= by
      intro hy'
      have hgy:= (d.gL y r).mpr ⟨he,hy'⟩
      exact hg (by simpa only [aP,d.ed hs] using hgy)
    simp [cb,al,he,hx,hy']
  · simp [cb,al,he]
end WeakPinned.az.ap
namespace WeakPinned.a2
open MeasureTheory az
variable {P:Type u5} [vd P] [vh P]
lemma ew (p:P → vb) (C:u0 P) :
    av p C= ∑ y,if y∈C then p y else 0:= by
  classical
  simp [av]
lemma qG (p:P → vb) (x:P) (hx:p x=0) (C:u0 P) :
    av p C= ∑ y,if x≠y ∧ y∈C then p y else 0:= by
  classical
  rw [ew]
  apply vc wF
  intro y _
  by_cases hxy:x=y
  · subst y; simp [hx]
  · simp [hxy]
lemma nu (d:ap P) (p:P → vb) (hp: ∀ y,0≤p y)
    (x:P) (r:vb) :
    (if ¬d.aP x r then av p (d.bq r x) else 0) ≤
      ∑ y,p y*d.bc r x y:= by
  classical
  by_cases hg:d.aP x r
  · simp only [hg,AM,yg]
    exact vp (fun y _=> vk (hp y) (d.di r x y).1)
  · simp only [hg,yQ,xc]
    rw [ew]
    apply ve
    intro y _
    by_cases hy:y∈d.bq r x
    · simp only [hy,xc]
      nlinarith [d.lt hg hy,hp y]
    · simpa only [hy,yg] using vk (hp y) (d.di r x y).1
lemma lj (a b:vb) :
    (∫ r:vb,if a < r ∧ r < b then (1:vb) else 0) =y0 (b-a) 0:= by
  have he: (fun r:vb=> if a < r ∧ r < b then (1:vb) else 0) =
      (Set.Ioo a b).indicator (fun _:vb=> (1:vb)) := by
    funext r; simp [xk]
  rw [he,x6 CM]
  simp [xu,y5,Real.volume_Ioo,zN]
lemma j9 (a b:vb) :
    (∫ r:vb,if a≤r ∧ r≤b then (1:vb) else 0) =y0 (b-a) 0:= by
  have he: (fun r:vb=> if a≤r ∧ r≤b then (1:vb) else 0) =
      (xU a b).indicator (fun _:vb=> (1:vb)) := by
    funext r; simp [xk]
  rw [he,x6 yP]
  simp [xu,y5,zW,zN]
lemma fL (a b:vb) :
    vA (fun r:vb=> if a < r ∧ r < b then (1:vb) else 0) := by
  have he: (fun r:vb=> if a < r ∧ r < b then (1:vb) else 0) =
      (Set.Ioo a b).indicator (fun _:vb=> (1:vb)) := by
    funext r; simp [xk]
  rw [he,xM CM]
  exact xI (by rw [Real.volume_Ioo]; exact wO)
lemma e6 (a b:vb) :
    vA (fun r:vb=> if a≤r ∧ r≤b then (1:vb) else 0) := by
  have he: (fun r:vb=> if a≤r ∧ r≤b then (1:vb) else 0) =
      (xU a b).indicator (fun _:vb=> (1:vb)) := by
    funext r; simp [xk]
  rw [he,xM yP]
  exact xI (by rw [zW]; exact wO)
def eB (d d':ap P) (p:P → vb) (x:P) (h H r:vb) :vb:=
  av p (d.bq r x∪d'.bq (h-r-H) x)ᶜ
def fn (d d':ap P) (p:P → vb) (x:P) (h H r:vb) :vb:=
  av p (d.bq r x∩d'.bq (h-r+H) x)
lemma jd (d d':ap P) (p:P → vb) (x:P) (hx:p x=0)
    (h H r:vb) :
    eB d d' p x h H r= ∑ y,p y*
      (if d.au x y < r ∧ r < h-H-d'.au x y then (1:vb) else 0) := by
  classical
  rw [eB,ew]
  apply vc wF
  intro y _
  by_cases hxy:x=y
  · subst y; simp [hx]
  · simp only [AT,yr,ap.cl,ap.cr,hxy,zi,not_or,zk]
    have he: (d.au x y < r ∧ d'.au x y < h-r-H) ↔
        d.au x y < r ∧ r < h-H-d'.au x y:= by constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
    simp only [he]
    split_ifs <;> simp
lemma jS (d d':ap P) (p:P → vb) (x:P) (hx:p x=0)
    (h H r:vb) :
    fn d d' p x h H r= ∑ y,p y*
      (if h+H-d'.au x y≤r ∧ r≤d.au x y then (1:vb) else 0) := by
  classical
  rw [fn,ew]
  apply vc wF
  intro y _
  by_cases hxy:x=y
  · subst y; simp [hx]
  · simp only [vL,ap.cl,ap.cr,hxy,zi]
    have he: (r≤d.au x y ∧ h-r+H≤d'.au x y) ↔
        h+H-d'.au x y≤r ∧ r≤d.au x y:= by constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
    simp only [he]
    split_ifs <;> simp
lemma gK (d d':ap P) (p:P → vb) (x:P) (hx:p x=0)
    (h H:vb) :vA (eB d d' p x h H) := by
  change vA (fun r=> eB d d' p x h H r)
  simp_rw [jd d d' p x hx]
  exact vv _ (fun y _=> (fL _ _).const_mul (p y))
lemma g7 (d d':ap P) (p:P → vb) (x:P) (hx:p x=0)
    (h H:vb) :vA (fn d d' p x h H) := by
  change vA (fun r=> fn d d' p x h H r)
  simp_rw [jS d d' p x hx]
  exact vv _ (fun y _=> (e6 _ _).const_mul (p y))
lemma ns (d d':ap P) (p:P → vb) (x:P) (hx:p x=0)
    (h H:vb) : (∫ r,eB d d' p x h H r) =
      ∑ y,p y*y0 (h-d.au x y-d'.au x y-H) 0:= by
  simp_rw [jd d d' p x hx]
  rw [vI _ (fun y _=> (fL _ _).const_mul (p y))]
  simp_rw [vH,lj]
  apply vc wF
  intro y _
  congr 2; ring
lemma op (d d':ap P) (p:P → vb) (x:P) (hx:p x=0)
    (h H:vb) : (∫ r,fn d d' p x h H r) =
      ∑ y,p y*y0 (d.au x y+d'.au x y-h-H) 0:= by
  simp_rw [jS d d' p x hx]
  rw [vI _ (fun y _=> (e6 _ _).const_mul (p y))]
  simp_rw [vH,j9]
  apply vc wF
  intro y _
  congr 2; ring
lemma qX (a H:vb) (hH:0≤H) :
    y0 (-a-H) 0+y0 (a-H) 0=y0 (|a|-H) 0:= by
  rcases Bk 0 a with ha | ha
  · rw [vS ha,xW (by linarith: -a-H≤0),xX]
  · rw [Bv ha,xW (by linarith:a-H≤0),wQ]
lemma qC (d d':ap P) (p:P → vb) (x:P) (hx:p x=0)
    (h H:vb) (hH:0≤H) :
    (∫ r,eB d d' p x h H r+fn d d' p x h H r) =
      ∑ y,p y*y0 (|d.au x y+d'.au x y-h|-H) 0:= by
  rw [v1 (gK d d' p x hx h H) (g7 d d' p x hx h H),
    ns d d' p x hx,op d d' p x hx,← vg]
  apply vc wF
  intro y _
  have he:h-d.au x y-d'.au x y-H= -(d.au x y+d'.au x y-h)-H:= by ring
  rw [he,← wB,qX _ H hH]
end WeakPinned.a2
namespace WeakPinned.a2
open MeasureTheory az
variable {P:Type u6} [vd P] [vh P]
def c1 (d:ap P) (p:P → vb) (x:P) (T lam r:vb) :vb:= by
  classical
  exact if ¬d.aP x r ∧ ((d.bq r x).card:vb) < T ∧ av p (d.bq r x) < lam
    then av p (d.bq r x) else 0
def b4 (d:ap P) (p:P → vb) (x:P) (r:vb) :vb:=
  if ¬d.aP x r then av p (d.bq r x) else 0
def fR (d:ap P) (x:P) (h H r:vb) :vb:=
  if d.aP x (h-r-H) ∧ ¬d.aP x (h-r+H) then 1 else 0
def dG (d d':ap P) (p:P → vb) (x:P) (T t:vb) :vb:= by
  classical
  exact ∑ y,p y* (if x∈ (d.a9 y T).erase y then d'.al t y else 0)
lemma nt (d d':ap P) (p:P → vb) (hp: ∀ y,0≤p y)
    (x:P) (T t:vb) :0≤dG d d' p x T t:= by
  classical
  exact vp (fun y _=> vk (hp y) (by split_ifs; exact (d'.bP t y).1; rfl))
omit [vh P] in
lemma iy (d:ap P) (p:P → vb) (hp: ∀ y,0≤p y)
    (x:P) (r:vb) :0≤b4 d p x r:= by
  unfold b4
  split_ifs <;> first | exact bp hp _ | rfl
lemma pw (d d':ap P) (p:P → vb) (hp: ∀ y,0≤p y)
    (x:P) (hx:p x=0) (r t T:vb)
    (hT: ((d.bq r x).card:vb) < T) (hg:d'.aP x t) :
    av p (d.bq r x \ d'.bq t x) ≤dG d d' p x T t:= by
  classical
  rw [qG p x hx]
  unfold dG
  apply ve
  intro y _
  by_cases hy:x≠y ∧ y∈d.bq r x \ d'.bq t x
  · obtain ⟨hxy,hyD⟩ := hy
    obtain ⟨hyU,hyV⟩ := Finset.mem_sdiff.mp hyD
    have hn:x∈ (d.a9 y T).erase y:=
      xa.mpr ⟨hxy,d.jE y x r T hyU hT⟩
    have hG:d'.bq t x∈d'.bo t:= (d'.dh t _).mpr ⟨d'.c2 t x,hg⟩
    have he: (d'.bo t).Nonempty:= ⟨_,hG⟩
    have hyo:y∉d'.fJ t:= by rwa [d'.g1 hG]
    simp [hxy,hyD,hn,ap.al,he,hyo]
  · simp only [hy,yg]
    exact vk (hp y) (by split_ifs; exact (d'.bP t y).1; rfl)
lemma pt (d d':ap P) (p:P → vb) (hp: ∀ y,0≤p y)
    (h1: ∑ y,p y=1) (x:P) (hx:p x=0) (h H T lam r:vb)
    (hlam:0≤lam) (hlam2:lam≤1/2) :
    c1 d p x T lam r≤
      2*lam*b4 d' p x (h-r-H) +lam*fR d' x h H r+
      eB d d' p x h H r+fn d d' p x h H r+
      dG d d' p x T (h-r+H) := by
  classical
  have hminus:0≤eB d d' p x h H r:= bp hp _
  have hplus:0≤fn d d' p x h H r:= bp hp _
  have hnbr:= nt d d' p hp x T (h-r+H)
  have hng:= iy d' p hp x (h-r-H)
  have hstr:0≤fR d' x h H r:= by unfold fR; split_ifs <;> norm_num
  unfold c1
  split_ifs with ha
  · obtain ⟨haG,haT,haP⟩ := ha
    by_cases hg:d'.aP x (h-r-H)
    · by_cases hg':d'.aP x (h-r+H)
      · have hthree:= pw d d' p hp x hx r (h-r+H) T haT hg'
        have he:= qH p (d.bq r x) (d'.bq (h-r+H) x)
        change av p (d.bq r x) =_+fn d d' p x h H r at he
        nlinarith
      · have hs:fR d' x h H r=1:= by simp [fR,hg,hg']
        rw [hs]
        nlinarith
    · have hone:= rJ p hp h1 (d.bq r x) (d'.bq (h-r-H) x) lam hlam hlam2 haP.le
      have hnge:b4 d' p x (h-r-H) =av p (d'.bq (h-r-H) x) := by
        simp [b4,hg]
      rw [hnge]
      change av p (d.bq r x) ≤_+eB d d' p x h H r at hone
      nlinarith
  · positivity
omit [vh P] in
lemma kK (d:ap P) (p:P → vb) (x:P) :
    vq (b4 d p x) := by
  classical
  let f:u0 P → vb:= fun C=> if ¬uY P < 2*C.card then av p C else 0
  have h:= (vX f).comp (d.eJ x)
  have he:b4 d p x=f ∘ (fun r=> d.bq r x) := by
    funext r
    by_cases hg:uY P < 2*(d.bq r x).card
    · simp [b4,f,ap.aP,hg]
    · simp [b4,f,ap.aP,hg]
  rw [he]
  exact h
omit [vh P] in
lemma lV (d:ap P) (p:P → vb) (x:P) (T lam:vb) :
    vq (c1 d p x T lam) := by
  classical
  let f:u0 P → vb:= fun C=> if ¬uY P < 2*C.card ∧ (C.card:vb) < T ∧ av p C < lam
      then av p C else 0
  have h:= (vX f).comp (d.eJ x)
  have he:c1 d p x T lam=f ∘ (fun r=> d.bq r x) := by
    funext r
    by_cases hg:uY P < 2*(d.bq r x).card
    · simp [c1,f,ap.aP,hg]
    · simp [c1,f,ap.aP,hg,Nat.not_lt.mp hg]
  rw [he]
  exact h
omit [vh P] in
lemma eo (d:ap P) (hn:2≤uY P)
    (p:P → vb) (hp: ∀ y,0≤p y) (h1: ∑ y,p y=1) (x:P) (hx:p x=0) :
    vA (b4 d p x) := by
  classical
  apply ap.cm (kK d p x) (a:=-d.bF) (b:=d.bF) (C:=1)
  · intro r
    rw [vF,vS (iy d p hp x r)]
    unfold b4
    split_ifs <;> first | exact s9 hp h1 _ | norm_num
  · intro r hr
    by_cases hlo:r≤ -d.bF
    · have hG:d.aP x r:= by
        unfold ap.aP
        rw [d.e1 hlo x,vK]
        omega
      simp [b4,hG]
    · have hhi:d.bF < r:= by
        by_contra! hhi
        exact hr ⟨(zk.mp hlo).le,hhi⟩
      simp only [b4]
      rw [d.gh hhi x]
      have he:av p {x} =0:= by simp [av,hx]
      split_ifs <;> simp [he]
omit [vh P] in
lemma eN (d:ap P) (hn:2≤uY P)
    (p:P → vb) (hp: ∀ y,0≤p y) (h1: ∑ y,p y=1) (x:P) (hx:p x=0)
    (T lam:vb) :vA (c1 d p x T lam) := by
  classical
  apply (eo d hn p hp h1 x hx).mono'
    (lV d p x T lam).aestronglyMeasurable
  filter_upwards with r
  unfold c1 b4
  split_ifs <;> simp_all [vS (bp hp (d.bq r x)),bp hp]
lemma nH (d:ap P) (hn:2≤uY P) (x:P) (h H:vb) :
    vA (fR d x h H) := by
  classical
  have he:fR d x h H=
      (Set.Ico (h-H-d.jU x) (h+H-d.jU x)).indicator (fun _:vb=> (1:vb)) := by
    funext r
    simp only [fR,d.jj hn,zk,xk,Set.mem_Ico]
    congr 1
    apply CO
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  rw [he,xM CL]
  exact xI (by rw [Real.volume_Ico]; exact wO)
lemma kJ (d d':ap P) (hn:2≤uY P)
    (p:P → vb) (x:P) (T:vb) :vA (dG d d' p x T) := by
  classical
  unfold dG
  apply vv
  intro y _
  apply zP
  by_cases h:x∈ (d.a9 y T).erase y
  · simpa only [h,xc] using d'.bm hn y
  · simp only [h,yg]
    exact w9 _ _ _
lemma mb (d d':ap P) (hn:2≤uY P)
    (p:P → vb) (x:P) (T:vb) :
    (∫ r,dG d d' p x T r) =
      ∑ y,p y* (if x∈ (d.a9 y T).erase y then d'.ao y else 0) := by
  classical
  unfold dG
  rw [vI]
  · apply vc wF
    intro y _
    rw [vH]
    by_cases hh:x∈ (d.a9 y T).erase y
    · simp only [hh,xc,ap.ao]
    · simp only [hh,yg,Br]
  · intro y _
    apply zP
    by_cases hh:x∈ (d.a9 y T).erase y
    · simpa only [hh,xc] using d'.bm hn y
    · simp only [hh,yg]; exact w9 _ _ _
end WeakPinned.a2
namespace WeakPinned.a2
open MeasureTheory az
variable {P:Type u7} [vd P] [vh P]
lemma nx (d:ap P) (hn:2≤uY P)
    (p:P → vb) (x:P) (hx:p x=0) :
    vA (fun r=> ∑ y,p y*d.bc r x y) := by
  apply vv
  intro y _
  by_cases hxy:x=y
  · subst y; simp only [hx,wS]; exact w9 _ _ _
  · exact (d.c3 hn x y hxy).const_mul _
lemma iO (d:ap P) (hn:2≤uY P)
    (p:P → vb) (hp: ∀ y,0≤p y) (h1: ∑ y,p y=1) (x:P) (hx:p x=0) :
    (∫ r,b4 d p x r) ≤ ∑ y,p y* ∫ r,d.bc r x y:= by
  calc
    _≤ ∫ r:vb, ∑ y,p y*d.bc r x y:=
      wP (eo d hn p hp h1 x hx) (nx d hn p x hx)
        (fun r=> nu d p hp x r)
    _=_:= by
      rw [vI]
      · exact vc wF (fun y _=> vH (p y) _)
      · intro y _
        by_cases hxy:x=y
        · subst y; simp only [hx,wS]; exact w9 _ _ _
        · exact (d.c3 hn x y hxy).const_mul _
lemma qu (d d':ap P) (hn:2≤uY P)
    (p:P → vb) (hp: ∀ y,0≤p y) (h1: ∑ y,p y=1)
    (x:P) (hx:p x=0) (h H T lam:vb)
    (hH:0≤H) (hlam:0≤lam) (hlam2:lam≤1/2) :
    (∫ r,c1 d p x T lam r) ≤
      2*lam*(∑ y,p y* ∫ r,d'.bc r x y) +2*lam*H+
      (∑ y,p y*y0 (|d.au x y+d'.au x y-h|-H) 0) +
      ∑ y,p y* (if x∈ (d.a9 y T).erase y then d'.ao y else 0) := by
  classical
  have hshift₁ (r:vb) :h-r-H= (h-H)-r:= by ring
  have hshift₂ (r:vb) :h-r+H= (h+H)-r:= by ring
  have hi₁:vA (fun r=> 2*lam*b4 d' p x (h-r-H)) := by
    simp_rw [hshift₁]
    exact ((y3 _ (h-H)).mpr (eo d' hn p hp h1 x hx)).const_mul _
  have hi₂:vA (fun r=> lam*fR d' x h H r) :=
    (nH d' hn x h H).const_mul _
  have hi₃:= (gK d d' p x hx h H).add (g7 d d' p x hx h H)
  have hi₄:vA (fun r=> dG d d' p x T (h-r+H)) := by
    simp_rw [hshift₂]
    exact (y3 _ (h+H)).mpr (kJ d d' hn p x T)
  have hb:= wP (eN d hn p hp h1 x hx T lam)
    (((hi₁.add hi₂).add hi₃).add hi₄) (fun r=> by
      have hh:= pt d d' p hp h1 x hx h H T lam r hlam hlam2
      dsimp only [wG]
      linarith)
  simp only [wG] at hb
  have he₁:= v1 ((hi₁.add hi₂).add hi₃) hi₄
  have he₂:= v1 (hi₁.add hi₂) hi₃
  have he₃:= v1 hi₁ hi₂
  simp only [wG] at he₁ he₂ he₃
  rw [he₁,he₂,he₃] at hb
  rw [vH,vH] at hb
  simp_rw [hshift₁,hshift₂] at hb
  rw [Aw,Aw,
    mb d d' hn p x T,qC d d' p x hx h H hH] at hb
  have hs: (∫ r,fR d' x h H r) =2*H:= d'.pn hn x h H hH
  rw [hs] at hb
  have hng:= va (iO d' hn p hp h1 x hx)
    (show 0≤2*lam by positivity)
  linarith
def aV {I:Type u8} [vd I] (w:I → vb) (p:I → P → vb) (x:I → P) (a b:P) :vb:=
  ∑ i,if x i=a then w i*p i b else 0
lemma my {I:Type u9} [vd I]
    (d d':ap P) (hn:2≤uY P)
    (w:I → vb) (p:I → P → vb) (x:I → P)
    (B τ:vb) (hB:0≤B) (hτ:0 < τ) (hτ1:τ≤1)
    (hdom: ∀ a b,a≠b → aV w p x a b≤B/((uY P:vb)*((uY P:vb)-1))) :
    (∑ i,w i* ∑ y,p i y*
      (if x i∈ (d.a9 y (τ*uY P)).erase y then d'.ao y else 0)) ≤
      B*τ/uY P* ∑ y,d'.ao y:= by
  classical
  have hn0:0 < (uY P:vb) := by exact_mod_cast (show 0 < uY P by omega)
  have hn1:0 < (uY P:vb)-1:= by
    have: (2:vb) ≤uY P:= by exact_mod_cast hn
    linarith
  have hid (y:P) :
      (∑ i,w i* (p i y* (if x i∈ (d.a9 y (τ*uY P)).erase y then d'.ao y else 0))) =
      (∑ a∈ (d.a9 y (τ*uY P)).erase y,aV w p x a y) *d'.ao y:= by
    rw [vz]
    simp only [aV,vz]
    rw [vC]
    apply vc wF
    intro i _
    rw [← vz]
    have he: (∑ a∈ (d.a9 y (τ*uY P)).erase y,
        if x i=a then w i*p i y else 0) =
        if x i∈ (d.a9 y (τ*uY P)).erase y then w i*p i y else 0:= by
      simp [Ak]
    rw [he]
    split_ifs <;> ring
  simp_rw [vi]
  rw [vC]
  simp_rw [hid]
  have hb (y:P) : (∑ a∈ (d.a9 y (τ*uY P)).erase y,aV w p x a y) ≤B*τ/uY P:= by
    calc
      _≤ ((d.a9 y (τ*uY P)).erase y).card*
          (B/((uY P:vb)*((uY P:vb)-1))) := by
        calc
          _≤ ∑ a∈ (d.a9 y (τ*uY P)).erase y,
              B/((uY P:vb)*((uY P:vb)-1)) :=
            ve (fun a ha=> hdom a y (BK ha))
          _=_:= by simp
      _≤ (τ*((uY P:vb)-1)) * (B/((uY P:vb)*((uY P:vb)-1))) :=
        vu (d.ji hn y τ hτ hτ1) (by positivity)
      _=_:= by field_simp
  exact ve (fun y _=> vu (hb y) (d'.bS y))
end WeakPinned.a2
end
end
end
end
end
end
end
-- FiberOverlap
section
universe u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
section
section
open NumberField
section
open MeasureTheory
section
open MeasureTheory
open scoped ENNReal
section
open MeasureTheory NumberField
section
open MeasureTheory
namespace WeakPinned.a2
open MeasureTheory az aC
variable {P:Type u1} {I:Type u2} [vd P] [vh P] [vd I]
def dw (w:I → vb) (p:I → P → vb) (x:I → P) (lam:vb) (C:u0 P) :vb:=
  ∑ i,w i* (if x i∈C ∧ av (p i) C < lam then av (p i) C else 0)
def cG (w:I → vb) (p:I → P → vb) (x:I → P) (C:u0 P) :vb:=
  ∑ a∈C, ∑ b∈C,aV w p x a b
omit [vd P] in
lemma eh (w:I → vb) (p:I → P → vb) (x:I → P) (C:u0 P) :
    cG w p x C= ∑ i,w i* (if x i∈C then av (p i) C else 0) := by
  classical
  unfold cG aV
  calc
    _= ∑ a∈C, ∑ i, ∑ b∈C,if x i=a then w i*p i b else 0:= by
      apply vc wF
      intro a _
      exact vC
    _= ∑ i, ∑ a∈C, ∑ b∈C,if x i=a then w i*p i b else 0:= vC
    _=_:= by
      apply vc wF
      intro i _
      have he (a:P) : (∑ b∈C,if x i=a then w i*p i b else 0) =
          if x i=a then w i*av (p i) C else 0:= by
        by_cases h:x i=a <;> simp [h,av,vi]
      simp_rw [he]
      by_cases h:x i∈C <;> simp [h,Ak]
omit [vd P] in
lemma pk (w:I → vb) (p:I → P → vb) (x:I → P)
    (hw: ∀ i,0≤w i) (hp: ∀ i y,0≤p i y) (lam:vb) (C:u0 P) :
    dw w p x lam C≤cG w p x C:= by
  rw [eh]
  apply ve
  intro i _
  apply va _ (hw i)
  split_ifs <;> simp_all [bp (hp i)]
omit [vd P] in
lemma sR (w:I → vb) (p:I → P → vb) (x:I → P)
    (hw: ∀ i,0≤w i) (hW: ∑ i,w i=1) (lam:vb) (hlam:0≤lam) (C:u0 P) :
    dw w p x lam C≤lam:= by
  calc
    _≤ ∑ i,w i*lam:= by
      apply ve
      intro i _
      apply va _ (hw i)
      split_ifs with h
      · exact h.2.le
      · exact hlam
    _=_:= by rw [← vz,hW,wM]
omit [vd P] in
lemma iK (w:I → vb) (p:I → P → vb) (x:I → P)
    (hx: ∀ i,p i (x i) =0) (a:P) :aV w p x a a=0:= by
  classical
  apply ws
  intro i _
  by_cases h:x i=a
  · rw [wH h,← h,hx i,v9]
  · simp [h]
lemma oU (w:I → vb) (p:I → P → vb) (x:I → P)
    (hx: ∀ i,p i (x i) =0) (B:vb)
    (hdom: ∀ a b,a≠b → aV w p x a b≤B/((uY P:vb)*((uY P:vb)-1)))
    (C:u0 P) :cG w p x C≤B*aq uZ C:= by
  classical
  simp only [aq,vi,cG]
  apply ve
  intro a _
  apply ve
  intro b _
  by_cases hab:a=b
  · subst b; simp [iK w p x hx,ke]
  · simpa [aS,hab,w6] using hdom a b hab
omit [vd P] in
lemma io (w:I → vb) (p:I → P → vb) (x:I → P)
    (hx: ∀ i,p i (x i) =0) (lam:vb) (C:u0 P) (hC:C.card≤1) :
    dw w p x lam C=0:= by
  classical
  apply ws
  intro i _
  by_cases hi:x i∈C
  · have he:C= {x i} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hi,fun y hy=> (Av.mp hC y hy (x i) hi)⟩
    simp [he,av,hx]
  · simp [hi]
lemma jM (w:I → vb) (p:I → P → vb) (x:I → P)
    (hw: ∀ i,0≤w i) (hW: ∑ i,w i=1) (hn:2≤uY P)
    (lam τ:vb) (hlam:0≤lam) (hτ:0 < τ)
    (hτn:2≤τ*(uY P:vb)) (C:u0 P)
    (hC:τ*(uY P:vb) ≤C.card) :
    dw w p x lam C≤ (2*lam/τ^2)*aq uZ C:= by
  have hn0:0 < (uY P:vb) := by exact_mod_cast (show 0 < uY P by omega)
  have hm:2≤C.card:= by exact_mod_cast hτn.trans hC
  have hcomp:= (cu C hm).1
  have ha:τ≤af uZ C:= by
    simpa [af] using (wq hn0).mpr hC
  have hτsq:τ^2≤ (af uZ C)^2:= sq_le_sq₀ hτ.le (hτ.le.trans ha) |>.mpr ha
  have hlow:τ^2≤2*aq uZ C:= by linarith
  have hmul:= va hlow hlam
  have he:lam≤ (2*lam/τ^2)*aq uZ C:= by
    rw [div_mul_eq_mul_div]
    apply (wq (At hτ)).mpr
    nlinarith
  exact (sR w p x hw hW lam hlam C).trans he
lemma pm (w:I → vb) (p:I → P → vb) (x:I → P)
    (hw: ∀ i,0≤w i) (hp: ∀ i y,0≤p i y) (hx: ∀ i,p i (x i) =0)
    (B τ lam:vb) (hB:0≤B) (hτ:0≤τ)
    (hdom: ∀ a b,a≠b → aV w p x a b≤B/((uY P:vb)*((uY P:vb)-1)))
    (C:u0 P) (hC: (C.card:vb) < τ*uY P) :
    dw w p x lam C≤B*τ*af uZ C:= by
  by_cases hm:2≤C.card
  · have hn:0 < (uY P:vb) := by exact_mod_cast (show 0 < uY P from lt_of_lt_of_le (by omega) (wl C))
    have ha:af uZ C≤τ:= by
      simpa [af] using (v3 hn).mpr hC.le
    have ha0:0≤af (uZ:u0 P) C:= bf _ _
    calc
      _≤B*aq uZ C:= (pk w p x hw hp lam C).trans (oU w p x hx B hdom C)
      _≤B*(af uZ C)^2:= va (cu C hm).2 hB
      _≤B*τ*af uZ C:= by nlinarith [vk hB (vk ha0 (yd.mpr ha))]
  · rw [io w p x hx lam C (by omega)]
    exact vk (vk hB hτ) (bf _ _)
end WeakPinned.a2
namespace WeakPinned.az.ap
variable {P:Type u3} [vd P] [vh P]
variable (d:ap P)
lemma qU (f:u0 P → vb) (r:vb) (x:P) :
    (∑ C∈d.bH r,if x∈C then f C else 0) =f (d.bq r x) := by
  classical
  have he: ∀ C∈d.bH r, (if x∈C then f C else 0) =
      if C=d.bq r x then f (d.bq r x) else 0:= by
    intro C hC
    by_cases hx:x∈C
    · rw [d.cL hC hx]; simp [d.lA]
    · have hn:C≠d.bq r x:= by intro h; apply hx; rw [h]; exact d.c0 r x
      simp [hx,hn]
  rw [vc wF he]
  simp [d.c2 r x]
lemma jk (f:u0 P → vb) (r:vb) :
    d.cz f r=
      (∑ C∈d.bH r,if ¬uY P < 2*C.card then f C else 0) +
      ∑ C∈d.bo r,f Cᶜ := by
  classical
  simp only [cz,ex,AY,A0,
    AZ,wr]
  change (∑ C∈ (d.bH r).filter (fun C=> ¬uY P < 2*C.card),f C) +_=_
  rw [wd]
  rfl
lemma nI (r:vb) :
    (∑ C∈d.bo r,aC.af uZ Cᶜ) =
      (∑ y,d.al r y)/(uY P:vb) := by
  classical
  by_cases hg: (d.bo r).Nonempty
  · obtain ⟨G,hG⟩ := hg
    have hs:d.bo r= {G} := Bd fun C=> by
      simp only [ym]
      exact ⟨fun hC=> d.gU hC hG,fun h=> h ▸ hG⟩
    have hne: (d.bo r).Nonempty:= ⟨G,hG⟩
    have hi (y:P) :d.al r y=if y∈Gᶜ then 1 else 0:= by
      simp [al,hne,d.g1 hG]
    simp_rw [hi]
    rw [x9]
    simp only [v7,v4,wz,w8]
    simp [hs,aC.af]
  · simp [wv.mp hg,al]
end WeakPinned.az.ap
namespace WeakPinned.a2
open MeasureTheory az aC
variable {P:Type u4} {I:Type u5} [vd P] [vh P] [vd I]
lemma mS (d:ap P) (w:I → vb) (p:I → P → vb) (x:I → P)
    (T lam r:vb) :
    (∑ C∈d.bH r,if ¬uY P < 2*C.card ∧ (C.card:vb) < T then dw w p x lam C else 0) =
      ∑ i,w i*c1 d (p i) (x i) T lam r:= by
  classical
  have he (C:u0 P) :
      (if ¬uY P < 2*C.card ∧ (C.card:vb) < T then dw w p x lam C else 0) =
      ∑ i,w i* (if x i∈C then
        (if ¬uY P < 2*C.card ∧ (C.card:vb) < T ∧ av (p i) C < lam then av (p i) C else 0) else 0) := by
    by_cases h: ¬uY P < 2*C.card ∧ (C.card:vb) < T
    · simp only [h,dw]
      apply vc wF
      intro i _
      by_cases hx:x i∈C <;> simp [hx]
    · simp only [h,yg]
      symm
      apply ws
      intro i _
      split_ifs with hx hh
      · exact Au (h ⟨hh.1,hh.2.1⟩)
      · exact v9 _
      · exact v9 _
  simp_rw [he]
  rw [vC]
  apply vc wF
  intro i _
  rw [←vi,d.qU]
  congr 1
  unfold c1 ap.aP
  split_ifs <;> rfl
lemma qL (d:ap P) (w:I → vb) (p:I → P → vb) (x:I → P)
    (hw: ∀ i,0≤w i) (hW: ∑ i,w i=1) (hp: ∀ i y,0≤p i y)
    (hx: ∀ i,p i (x i) =0) (hn:2≤uY P)
    (B τ lam r:vb) (hB:0≤B) (hlam:0≤lam) (hτ:0 < τ)
    (hτn:2≤τ*(uY P:vb))
    (hdom: ∀ a b,a≠b → aV w p x a b≤B/((uY P:vb)*((uY P:vb)-1))) :
    d.cz (dw w p x lam) r≤
      (2*lam/τ^2)*d.cz (aq uZ) r+
      B*τ/(uY P:vb)*(∑ y,d.al r y) +
      ∑ i,w i*c1 d (p i) (x i) (τ*uY P) lam r:= by
  classical
  have hcoef:0≤2*lam/τ^2:= by positivity
  have hnng: ∀ C:u0 P,0≤ (2*lam/τ^2)*aq uZ C:=
    fun C=> vk hcoef (bR _ _)
  have hactual:
      (∑ C∈d.bH r,if ¬uY P < 2*C.card then dw w p x lam C else 0) ≤
      (2*lam/τ^2)*(∑ C∈d.bH r,if ¬uY P < 2*C.card then aq uZ C else 0) +
      ∑ i,w i*c1 d (p i) (x i) (τ*uY P) lam r:= by
    rw [←mS,vi,←vg]
    apply ve
    intro C _
    by_cases hg: ¬uY P < 2*C.card
    · by_cases hc: (C.card:vb) < τ*uY P
      · simp only [hg,hc,yQ,wX,xc]
        linarith [hnng C]
      · simp only [hg,hc,yQ,wX,xc,yg,wQ]
        exact jM w p x hw hW hn lam τ hlam hτ hτn C (w7 hc)
    · simp [hg]
  have hgiant: (∑ C∈d.bo r,dw w p x lam Cᶜ) ≤
      (2*lam/τ^2)*(∑ C∈d.bo r,aq uZ Cᶜ) +
      B*τ*(∑ C∈d.bo r,af uZ Cᶜ) := by
    simp only [vi,←vg]
    apply ve
    intro C _
    by_cases hc: (Cᶜ.card:vb) < τ*uY P
    · exact (pm w p x hw hp hx B τ lam hB hτ.le hdom Cᶜ hc).trans (z0 (hnng Cᶜ))
    · exact (jM w p x hw hW hn lam τ hlam hτ hτn Cᶜ (w7 hc)).trans
        (wy (vk (vk hB hτ.le) (bf _ _)))
  rw [d.nI] at hgiant
  rw [d.jk,d.jk]
  have he:B*τ*((∑ y,d.al r y)/(uY P:vb)) =
      B*τ/(uY P:vb)*(∑ y,d.al r y) := by ring
  rw [he] at hgiant
  linarith
end WeakPinned.a2
namespace WeakPinned.az.ap
open MeasureTheory
variable {P:Type u6} [vd P] [vh P]
variable (d:ap P)
lemma ea (hn:2≤uY P) (f:u0 P → vb)
    (hf: ∀ C,C.card≤1 → f C=0) :vA (d.cz f) := by
  change vA (fun r=> d.cz f r)
  simp_rw [d.fd]
  apply vv
  intro C _
  by_cases hC:2≤C.card
  · exact (d.gP hn C hC).mul_const _
  · simp only [hf C (by omega),v9]
    exact w9 _ _ _
end WeakPinned.az.ap
namespace WeakPinned.a2
open MeasureTheory az aC
variable {P:Type u7} {I:Type u8} [vd P] [vh P] [vd I]
lemma rp (d:ap P) (w:I → vb) (p:I → P → vb) (x:I → P)
    (hw: ∀ i,0≤w i) (hW: ∑ i,w i=1) (hp: ∀ i y,0≤p i y)
    (hp1: ∀ i, ∑ y,p i y=1) (hx: ∀ i,p i (x i) =0) (hn:2≤uY P)
    (B τ lam:vb) (hB:0≤B) (hlam:0≤lam) (hτ:0 < τ)
    (hτn:2≤τ*(uY P:vb))
    (hdom: ∀ a b,a≠b → aV w p x a b≤B/((uY P:vb)*((uY P:vb)-1))) :
    (∑ C,d.av C*dw w p x lam C) ≤
      (2*lam/τ^2)*(∑ C,d.av C*aq uZ C) +
      B*τ/(uY P:vb)*(∑ y,d.ao y) +
      ∑ i,w i*(∫ r,c1 d (p i) (x i) (τ*uY P) lam r) := by
  classical
  have hi₁:= (d.ea hn (aq uZ) (dP _)).const_mul (2*lam/τ^2)
  have hi₂:= (vv (s:=uZ) (fun y _=> d.bm hn y)).const_mul (B*τ/uY P)
  have hi₃:= vv (s:=uZ) (fun i _=>
    (eN d hn (p i) (hp i) (hp1 i) (x i) (hx i) (τ*uY P) lam).const_mul (w i))
  have hb:= wP (d.ea hn _ (io w p x hx lam))
    ((hi₁.add hi₂).add hi₃) (fun r=> qL d w p x hw hW hp hx hn B τ lam r hB hlam hτ hτn hdom)
  have ha:= v1 (hi₁.add hi₂) hi₃
  have hb':= v1 hi₁ hi₂
  simp only [wG] at hb ha hb'
  rw [ha,hb',vH,vH,
    d.dr hn _ (dP _),
    d.dr hn _ (io w p x hx lam),
    vI _ (fun y _=> d.bm hn y),
    vI _ (fun i _=>
      (eN d hn (p i) (hp i) (hp1 i) (x i) (hx i) (τ*uY P) lam).const_mul (w i))] at hb
  simpa only [vH,ap.ao] using hb
lemma o2 (d d':ap P) (w:I → vb) (p:I → P → vb) (x:I → P)
    (hw: ∀ i,0≤w i) (hW: ∑ i,w i=1) (hp: ∀ i y,0≤p i y)
    (hp1: ∀ i, ∑ y,p i y=1) (hx: ∀ i,p i (x i) =0) (hn:2≤uY P)
    (h:I → vb) (B τ lam H:vb) (hB:0≤B) (hlam:0≤lam) (hlam2:lam≤1/2)
    (hτ:0 < τ) (hτ1:τ≤1) (hτn:2≤τ*(uY P:vb)) (hH:0≤H)
    (hdom: ∀ a b,a≠b → aV w p x a b≤B/((uY P:vb)*((uY P:vb)-1))) :
    (∑ C,d.av C*dw w p x lam C) ≤
      (2*lam/τ^2)*(∑ C,d.av C*aq uZ C) +
      B*τ/(uY P:vb)*((∑ y,d.ao y)+(∑ y,d'.ao y)) +
      2*lam*(∑ i,w i*∑ y,p i y*∫ r,d'.bc r (x i) y) +2*lam*H+
      ∑ i,w i*∑ y,p i y*y0 (|d.au (x i) y+d'.au (x i) y-h i|-H) 0:= by
  have hb:= rp d w p x hw hW hp hp1 hx hn B τ lam hB hlam hτ hτn hdom
  have ha:= ve (s:=uZ) (fun i _=> va
    (qu d d' hn (p i) (hp i) (hp1 i) (x i) (hx i) (h i) H (τ*uY P) lam hH hlam hlam2) (hw i))
  have hnbr:= my d d' hn w p x B τ hB hτ hτ1 hdom
  simp only [wB,vg] at ha
  have hc: (∑ i,w i*(2*lam*H)) =2*lam*H:= by rw [←vz,hW,wM]
  have hi: (∑ i,w i*(2*lam*(∑ y,p i y*∫ r,d'.bc r (x i) y))) =
      2*lam*(∑ i,w i*(∑ y,p i y*∫ r,d'.bc r (x i) y)) := by
    rw [vi]
    exact vc wF (fun i _=> by ring)
  rw [hc,hi] at ha
  linarith
end WeakPinned.a2
namespace WeakPinned.a2
open MeasureTheory az aC
variable {P:Type u9} {I:Type u10} [vd P] [vh P] [vd I]
lemma lv (d:ap P) (hn:2≤uY P)
    (w:I → vb) (p:I → P → vb) (x:I → P) (hx: ∀ i,p i (x i) =0) :
    (∑ i,w i*∑ y,p i y* ∫ r,d.bc r (x i) y) =
      ∑ C,d.av C*cG w p x C:= by
  classical
  have hpair (i:I) (y:P) :
      p i y* (∫ r,d.bc r (x i) y) =
      ∑ C,d.av C* (if x i∈C ∧ y∈C then p i y else 0) := by
    by_cases hxy:x i=y
    · subst y; simp [hx]
    · have h:= d.gt hn (x i) y hxy
      dsimp [ap.aY] at h
      rw [← h,vi]
      apply vc wF
      intro C _
      split_ifs <;> ring
  simp_rw [hpair,vi]
  conv_lhs=> arg 2; ext i; rw [vC]
  rw [vC]
  apply vc wF
  intro C _
  rw [eh,vi]
  apply vc wF
  intro i _
  by_cases hi:x i∈C
  · simp only [hi,wX,xc,ew,vi]
    apply vc wF
    intro y _
    split_ifs <;> ring
  · simp [hi]
lemma fv (d d':ap P) (w:I → vb) (p:I → P → vb) (x:I → P)
    (hw: ∀ i,0≤w i) (hW: ∑ i,w i=1) (hp: ∀ i y,0≤p i y)
    (hp1: ∀ i, ∑ y,p i y=1) (hx: ∀ i,p i (x i) =0) (hn:2≤uY P)
    (h:I → vb) (B τ lam H:vb) (hB:0≤B) (hlam:0≤lam) (hlam2:lam≤1/2)
    (hτ:0 < τ) (hτ1:τ≤1) (hτn:2≤τ*(uY P:vb)) (hH:0≤H)
    (hdom: ∀ a b,a≠b → aV w p x a b≤B/((uY P:vb)*((uY P:vb)-1))) :
    (∑ C,d.av C*dw w p x lam C) ≤
      (2*lam/τ^2)*(∑ C,d.av C*aq uZ C) +
      B*τ/(uY P:vb)*((∑ y,d.ao y)+(∑ y,d'.ao y)) +
      2*lam*B*(∑ C,d'.av C*aq uZ C) +2*lam*H+
      ∑ i,w i*∑ y,p i y*y0 (|d.au (x i) y+d'.au (x i) y-h i|-H) 0:= by
  have hb:= o2 d d' w p x hw hW hp hp1 hx hn h B τ lam H hB hlam hlam2 hτ hτ1 hτn hH hdom
  rw [lv d' hn w p x hx] at hb
  have hd: (∑ C,d'.av C*cG w p x C) ≤B*∑ C,d'.av C*aq uZ C:= by
    rw [vi]
    apply ve
    intro C _
    calc
      _≤d'.av C*(B*aq uZ C) := va (oU w p x hx B hdom C) (d'.bp C)
      _=_:= by ring
  have hh:= va hd (show 0≤2*lam by positivity)
  nlinarith
end WeakPinned.a2
end
end
end
end
end
end
end
-- GlobalOverlap
section
universe u1 u2 u3
section
section
open NumberField
section
open MeasureTheory
section
open MeasureTheory
open scoped ENNReal
section
open MeasureTheory NumberField
section
open MeasureTheory
namespace WeakPinned.a6
open MeasureTheory
lemma dQ {z w:ℂ} (hne:z≠w) (t:vb) :
    vA (fun ω=> y0 (|cH ω z w|-t) 0) aN:=
  (((bn hne).abs.sub (vM t)).sup (w9 _ _ _))
lemma hO {z w:ℂ} (hne:z≠w) {t:vb} (ht:0≤t) :
    (∫ ω,y0 (|cH ω z w|-t) 0 ∂aN) ≤4*vB (-t) := by
  have hm:vq (fun ω=> y0 (|cH ω z w|-t) 0) :=
    ((fk hne).abs.sub_const t).max vE
  have hn (ω:a8) :0≤y0 (|cH ω z w|-t) 0:= xs _ _
  have hi:= dQ hne t
  have he:yh (fun u:vb=> (4*vB (-t))*vB (-u)) (AG 0) AP:= by
    simpa only [A6,yh] using
      (Bx (by norm_num: (-1:ℝ)<0) 0).const_mul (4*vB (-t))
  have hb: (∫⁻ ω,vT (y0 (|cH ω z w|-t) 0) ∂aN) ≤
      vT (4*vB (-t)) := by
    rw [CV aN
      (vr hn) hm.aemeasurable]
    calc
      _≤ ∫⁻ u:vb in AG 0,vT ((4*vB (-t))*vB (-u)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem AJ] with u hu
        have hu0:0 < u:= hu
        have hs: {ω:a8 | u < y0 (|cH ω z w|-t) 0} =
            {ω:a8 | u+t < |cH ω z w|} := by
          ext ω
          simp only [yi,lt_max_iff]
          constructor
          · rintro (h | h) <;> linarith
          · intro h; exact z6 (by linarith)
        rw [hs, ← zY (x7 aN _)]
        have hh:= m8 hne (xz hu.le ht)
        apply xY
        calc
          _≤4*vB (-(u+t)) := hh
          _=_:= by rw [neg_add,zQ]; ring
      _=vT (4*vB (-t)) := by
        rw [← x0 he (by filter_upwards with u; positivity)]
        congr 1
        rw [vH]
        have hz:= Cc (by norm_num: (-1:ℝ)<0) (0:vb)
        simp only [A6,v9,Aq,neg_div_neg_eq,div_one] at hz
        rw [hz,w8]
  rw [← x0 hi (vr hn)] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb
lemma nJ (a b H:vb) :
    y0 (|a+b|-H) 0≤2*y0 (|a|-H/2) 0+2*y0 (|b|-H/2) 0:= by
  apply max_le
  · have ht:= Cy a b
    have ai:= xG (|a|-H/2) 0
    have aj:= xG (|b|-H/2) 0
    have tR:= xs (|a|-H/2) 0
    have uR:= xs (|b|-H/2) 0
    linarith
  · positivity
lemma pd {q3 tV rO tW:ℂ} (ai:q3≠tV) (aj:rO≠tW)
    {H:vb} (hH:0≤H) :
    (∫ ω,y0 (|cH ω q3 tV+cH ω rO tW|-H) 0 ∂aN) ≤
      16*vB (-H/2) := by
  have hi:vA (fun ω=> y0 (|cH ω q3 tV+cH ω rO tW|-H) 0) aN:= by
    exact Integrable.sup (((bn ai).add (bn aj)).abs.sub
      (vM H)) (w9 _ _ _)
  have hia:= dQ ai (H/2)
  have hib:= dQ aj (H/2)
  have hh:= wP hi ((hia.const_mul 2).add (hib.const_mul 2))
    (fun ω=> nJ (cH ω q3 tV) (cH ω rO tW) H)
  simp only [wG] at hh
  rw [v1 (hia.const_mul 2) (hib.const_mul 2)] at hh
  simp only [vH] at hh
  have hta:= hO ai (wZ hH (by norm_num: (0:ℝ)≤2))
  have htb:= hO aj (wZ hH (by norm_num: (0:ℝ)≤2))
  rw [neg_div'] at hta htb
  linarith
end WeakPinned.a6
namespace WeakPinned.bA
open az aC a2
variable {P:Type u1} {I:Type u2} [vd P] [vh P] [vd I]
variable {K:Type u3} [xF K] [vD K]
variable (ab ad:P → K) (ai:vf ab) (aj:vf ad)
include ai aj
lemma oM (v:vx K) (a b:P) (hab:a≠b) (t:K)
    (ht: (ab a-ab b)*(ad a-ad b)=t) :
    (fun ω=> (bu ab v ω).au a b+(bu ad v ω).au a b+vj (v t)) =ᵐ[a6.aN]
      (fun ω=> a6.cH ω (v.embedding (ab a)) (v.embedding (ab b))+
        a6.cH ω (v.embedding (ad a)) (v.embedding (ad b))) := by
  have he:= aT.f0 v.val (ab a-ab b) (ad a-ad b)
    (vN.mpr (ai.ne hab)) (vN.mpr (aj.ne hab))
  rw [ht] at he
  change -vj (v (ab a-ab b)) + -vj (v (ad a-ad b)) = -vj (v t) at he
  filter_upwards [dH ab ai v hab,dH ad aj v hab] with ω hA hB
  rw [hA,hB]
  simp only [a6.cH,← AI,yT]
  linarith
lemma pu (v:vx K) (a b:P) (hab:a≠b) (t:K)
    (ht: (ab a-ab b)*(ad a-ad b)=t) (H:vb) (hH:0≤H) :
    (∫ ω,y0 (|(bu ab v ω).au a b+(bu ad v ω).au a b+vj (v t)|-H) 0 ∂a6.aN) ≤
      16*vB (-H/2) := by
  have he:= oM ab ad ai aj v a b hab t ht
  have he': (fun ω=> y0 (|(bu ab v ω).au a b+(bu ad v ω).au a b+vj (v t)|-H) 0) =ᵐ[a6.aN]
      (fun ω=> y0 (|a6.cH ω (v.embedding (ab a)) (v.embedding (ab b))+
        a6.cH ω (v.embedding (ad a)) (v.embedding (ad b))|-H) 0) := by
    filter_upwards [he] with ω hh
    rw [hh]
  rw [wY he']
  exact a6.pd (bN ab ai v hab) (bN ad aj v hab) hH
lemma gW (v:vx K) (w:I → vb) (p:I → P → vb)
    (x:I → P) (t:I → K) (hw: ∀ i,0≤w i) (hW: ∑ i,w i=1)
    (hp: ∀ i y,0≤p i y) (hp1: ∀ i, ∑ y,p i y=1) (hx: ∀ i,p i (x i)=0)
    (ht: ∀ i y,p i y≠0 → (ab (x i)-ab y)*(ad (x i)-ad y)=t i)
    (H:vb) (hH:0≤H) :
    (∫ ω, ∑ i,w i*∑ y,p i y*y0 (|(bu ab v ω).au (x i) y+
      (bu ad v ω).au (x i) y+vj (v (t i))|-H) 0 ∂a6.aN) ≤16*vB (-H/2) := by
  have hi (i:I) (y:P) :vA (fun ω=> y0 (|(bu ab v ω).au (x i) y+
      (bu ad v ω).au (x i) y+vj (v (t i))|-H) 0) a6.aN:=
    ((((aU ab ai v _ _).add (aU ad aj v _ _)).add (vM _)).abs.sub
      (vM H)).sup (w9 _ _ _)
  rw [vI _ (fun i _=> (vv (s:=uZ)
    (fun y _=> (hi i y).const_mul _)).const_mul _)]
  simp_rw [vH,vI _ (fun y _=> (hi _ y).const_mul _),vH]
  calc
    _≤ ∑ i,w i* ∑ y,p i y*(16*vB (-H/2)) := by
      apply ve
      intro i _
      apply va _ (hw i)
      apply ve
      intro y _
      by_cases hy:p i y=0
      · simp [hy]
      · have hxy:x i≠y:= by intro he; rw [← he,hx i] at hy; exact hy wF
        exact va (pu ab ad ai aj v _ _ hxy _ (ht i y hy) H hH) (hp i y)
    _=_:= by simp only [← vz,hp1,wM,hW]
lemma pv (hn:2≤uY P) (v:vx K)
    (w:I → vb) (p:I → P → vb) (x:I → P) (t:I → K)
    (hw: ∀ i,0≤w i) (hW: ∑ i,w i=1) (hp: ∀ i y,0≤p i y)
    (hp1: ∀ i, ∑ y,p i y=1) (hx: ∀ i,p i (x i)=0)
    (ht: ∀ i y,p i y≠0 → (ab (x i)-ab y)*(ad (x i)-ad y)=t i)
    (B τ lam H:vb) (hB:0≤B) (hlam:0≤lam) (hlam2:lam≤1/2)
    (hτ:0 < τ) (hτ1:τ≤1) (hτn:2≤τ*(uY P:vb)) (hH:0≤H)
    (hdom: ∀ a b,a≠b → aV w p x a b≤B/((uY P:vb)*((uY P:vb)-1))) :
    (∑ C, (∫ ω, (bu ab v ω).av C ∂a6.aN)*dw w p x lam C) ≤
      (2*lam/τ^2)*(∑ C, (∫ ω, (bu ab v ω).av C ∂a6.aN)*aq uZ C) +
      B*τ/(uY P:vb)*((∑ y, ∫ ω, (bu ab v ω).ao y ∂a6.aN)+
        (∑ y, ∫ ω, (bu ad v ω).ao y ∂a6.aN)) +
      2*lam*B*(∑ C, (∫ ω, (bu ad v ω).av C ∂a6.aN)*aq uZ C) +2*lam*H+
      16*vB (-H/2) := by
  have hiM₁ (C:u0 P) := ap.db (bu ab v) (bG ab ai v)
    (aU ab ai v) hn C
  have hiM₂ (C:u0 P) := ap.db (bu ad v) (bG ad aj v)
    (aU ad aj v) hn C
  have hiS₁ (y:P) := ap.cc (bu ab v) (bG ab ai v)
    (aU ab ai v) hn y
  have hiS₂ (y:P) := ap.cc (bu ad v) (bG ad aj v)
    (aU ad aj v) hn y
  have hiE (i:I) (y:P) :vA (fun ω=> y0 (|(bu ab v ω).au (x i) y+
      (bu ad v ω).au (x i) y+vj (v (t i))|-H) 0) a6.aN:= by
    have hd:= ((aU ab ai v (x i) y).add (aU ad aj v (x i) y)).add
      (vM (vj (v (t i))))
    exact (hd.abs.sub (vM H)).sup (w9 _ _ _)
  have hA:= (vv (s:=uZ) (fun C _=> (hiM₁ C).mul_const (aq uZ C))).const_mul (2*lam/τ^2)
  have hS:= ((vv (s:=uZ) (fun y _=> hiS₁ y)).add
    (vv (s:=uZ) (fun y _=> hiS₂ y))).const_mul (B*τ/uY P)
  have t9:= (vv (s:=uZ) (fun C _=> (hiM₂ C).mul_const (aq uZ C))).const_mul (2*lam*B)
  have hE:= vv (s:=uZ) (fun i _=>
    (vv (s:=uZ) (fun y _=> (hiE i y).const_mul (p i y))).const_mul (w i))
  have hb:= wP (vv (s:=uZ) (fun C _=> (hiM₁ C).mul_const (dw w p x lam C)))
    ((((hA.add hS).add t9).add (vM (2*lam*H))).add hE)
    (fun ω=> by
      simpa only [wG,Bl] using
        (fv (bu ab v ω) (bu ad v ω) w p x hw hW hp hp1 hx hn
          (fun i=> -vj (v (t i))) B τ lam H hB hlam hlam2 hτ hτ1 hτn hH hdom))
  have hI₁:= v1 (((hA.add hS).add t9).add (vM (2*lam*H))) hE
  have hI₂:= v1 ((hA.add hS).add t9) (vM (2*lam*H))
  have hI₃:= v1 (hA.add hS) t9
  have hI₄:= v1 hA hS
  have hI₅:= v1 (vv (s:=uZ) (fun y _=> hiS₁ y))
    (vv (s:=uZ) (fun y _=> hiS₂ y))
  simp only [wG] at hb hI₁ hI₂ hI₃ hI₄ hI₅
  rw [hI₁,hI₂,hI₃,hI₄] at hb
  simp only [xu,yX,Af,vH] at hb
  rw [hI₅] at hb
  rw [vI _ (fun C _=> (hiM₁ C).mul_const (dw w p x lam C)),
    vI _ (fun C _=> (hiM₁ C).mul_const (aq uZ C)),
    vI _ (fun C _=> (hiM₂ C).mul_const (aq uZ C)),
    vI _ (fun y _=> hiS₁ y),vI _ (fun y _=> hiS₂ y)] at hb
  simp only [y8] at hb
  have he:= gW ab ad ai aj v w p x t hw hW hp hp1 hx ht H hH
  linarith
lemma n6 (hn:2≤uY P) (v:vQ K)
    (w:I → vb) (p:I → P → vb) (x:I → P) (t:I → K)
    (hw: ∀ i,0≤w i) (hW: ∑ i,w i=1) (hp: ∀ i y,0≤p i y)
    (hp1: ∀ i, ∑ y,p i y=1) (hx: ∀ i,p i (x i)=0)
    (ht: ∀ i y,p i y≠0 → (ab (x i)-ab y)*(ad (x i)-ad y)=t i)
    (B τ lam:vb) (hB:0≤B) (hlam:0≤lam) (hlam2:lam≤1/2)
    (hτ:0 < τ) (hτ1:τ≤1) (hτn:2≤τ*(uY P:vb))
    (hdom: ∀ a b,a≠b → aV w p x a b≤B/((uY P:vb)*((uY P:vb)-1))) :
    (∑ C, (bb ab ai v).av C*dw w p x lam C) ≤
      (2*lam/τ^2)*(∑ C, (bb ab ai v).av C*aq uZ C) +
      B*τ/(uY P:vb)*((∑ y, (bb ab ai v).ao y)+(∑ y, (bb ad aj v).ao y)) +
      2*lam*B*(∑ C, (bb ad aj v).av C*aq uZ C) := by
  have hb:= fv (bb ab ai v) (bb ad aj v) w p x hw hW hp hp1 hx hn
    (fun i=> -vj (v (t i))) B τ lam 0 hB hlam hlam2 hτ hτ1 hτn (Al _) hdom
  have he (i:I) (y:P) :p i y*y0 (|(bb ab ai v).au (x i) y+
      (bb ad aj v).au (x i) y- -vj (v (t i))|-0) 0=0:= by
    by_cases hy:p i y=0
    · simp [hy]
    · have hxy:x i≠y:= by intro he; rw [← he,hx i] at hy; exact hy wF
      have hh:= aT.f0 v.val (ab (x i)-ab y) (ad (x i)-ad y)
        (vN.mpr (ai.ne hxy)) (vN.mpr (aj.ne hxy))
      change -vj (v (ab (x i)-ab y)) + -vj (v (ad (x i)-ad y)) =
        -vj (v ((ab (x i)-ab y)*(ad (x i)-ad y))) at hh
      rw [ht i y hy] at hh
      simp only [bb,hxy,xr,hh,xC,x3,max_self,v9]
  simpa only [he,wj,v9,wQ] using hb
omit ai aj in
lemma iv {Z:P → K} (hZ:vf Z) (v:vQ K)
    (hv:v∉bO Z hZ) : ∀ a b, (bb Z hZ v).au a b=0:= by
  intro a b
  by_cases hab:a=b
  · simp [bb,hab]
  · have hunit:v (Z a-Z b)=1:= by
      by_contra h
      exact hv ((nM Z hZ v).mpr ⟨a,b,hab,h⟩)
    simp [bb,hab,hunit]
omit ai aj in
lemma pG {Z:P → K} (hZ:vf Z) (hn:2≤uY P)
    (v:vQ K) (hv:v∉bO Z hZ) (C:u0 P) : (bb Z hZ v).av C=0:= by
  have hz:= (bb Z hZ v).qt hn (iv hZ v hv)
  by_cases hC:C.card≤1
  · exact (bb Z hZ v).rx C hC
  · obtain ⟨a,ha,b,hb,hab⟩ := xK.mp (by omega:1<C.card)
    have hl:= (bb Z hZ v).lP hn C a b hab ha hb
    rw [hz.2.2 a b hab] at hl
    exact w0 hl ((bb Z hZ v).bp C)
omit ai aj in
lemma ip {Z:P → K} (hZ:vf Z) (hn:2≤uY P)
    (V:u0 (vQ K)) (hV:bO Z hZ⊆V) (C:u0 P) :
    (∑ v∈V, (bb Z hZ v).av C) = ∑ v∈bO Z hZ, (bb Z hZ v).av C:= by
  symm
  exact zr hV (fun v _ hv=> pG hZ hn v hv C)
omit ai aj in
lemma fe {Z:P → K} (hZ:vf Z) (hn:2≤uY P)
    (V:u0 (vQ K)) (hV:bO Z hZ⊆V) (a:P) :
    (∑ v∈V, (bb Z hZ v).ao a) = ∑ v∈bO Z hZ, (bb Z hZ v).ao a:= by
  symm
  exact zr hV (fun v _ hv=>
    ((bb Z hZ v).qt hn (iv hZ v hv)).2.1 a)
omit ai aj in
def bX (V:u0 (vQ K)) (A:vx K → vb) (F:vQ K → vb) :vb:=
  (∑ v,aT.bs v*A v) + (w4 ℚ K:vb)⁻¹ * ∑ v∈V,F v
omit ai aj in
lemma gy (V:u0 (vQ K)) {A A':vx K → vb} {F F':vQ K → vb}
    (hA: ∀ v,A v≤A' v) (hF: ∀ v∈V,F v≤F' v) :bX V A F≤bX V A' F':= by
  apply xo
  · exact ve (fun v _=> va (hA v) (aT.eT v))
  · exact va (ve hF) (by positivity)
omit ai aj in
lemma p0 (V:u0 (vQ K)) (A A':vx K → vb) (F F':vQ K → vb) :
    bX V (fun v=> A v+A' v) (fun v=> F v+F' v) =bX V A F+bX V A' F':= by
  simp only [bX,wB,vg]
  ring
omit ai aj in
lemma p1 (V:u0 (vQ K)) (a:vb) (A:vx K → vb) (F:vQ K → vb) :
    bX V (fun v=> a*A v) (fun v=> a*F v) =a*bX V A F:= by
  simp only [bX,vi,wB]
  congr 1
  · exact vc wF (fun v _=> by ring)
  · exact vc wF (fun v _=> by ring)
omit ai aj in
lemma es (V:u0 (vQ K)) (a:vb) :
    bX V (fun _=> a) (fun _=> 0) =a:= by
  simp only [bX,wj,v9,wQ,← vz,aT.jl,wM]
omit ai aj in
lemma dV {Z:P → K} (hZ:vf Z) (hn:2≤uY P)
    (V:u0 (vQ K)) (hV:bO Z hZ⊆V) (f:u0 P → vb) :
    aa (da Z hZ) f=bX V
      (fun v=> ∑ C, (∫ ω, (bu Z v ω).av C ∂a6.aN)*f C)
      (fun v=> ∑ C, (bb Z hZ v).av C*f C) := by
  simp only [aa,da,bX,zR,vg]
  congr 1
  · simp_rw [vi,vz]
    rw [vC]
    apply vc wF
    intro v _
    exact vc wF (fun C _=> by ring)
  · rw [vC (s:=V)]
    simp_rw [← vz,ip hZ hn V hV,vi]
    exact vc wF (fun C _=> by rw [← vi]; ring)
omit ai aj in
lemma et {Z:P → K} (hZ:vf Z) (hn:2≤uY P)
    (V:u0 (vQ K)) (hV:bO Z hZ⊆V) :
    (∑ y,S Z hZ y) =bX V
      (fun v=> ∑ y, ∫ ω, (bu Z v ω).ao y ∂a6.aN)
      (fun v=> ∑ y, (bb Z hZ v).ao y) := by
  simp only [S,bX,vg]
  congr 1
  · simp_rw [vi]
    rw [vC]
  · rw [vC (s:=V)]
    simp_rw [fe hZ hn V hV,vi]
lemma e0 (hn:2≤uY P)
    (w:I → vb) (p:I → P → vb) (x:I → P) (t:I → K)
    (hw: ∀ i,0≤w i) (hW: ∑ i,w i=1) (hp: ∀ i y,0≤p i y)
    (hp1: ∀ i, ∑ y,p i y=1) (hx: ∀ i,p i (x i)=0)
    (ht: ∀ i y,p i y≠0 → (ab (x i)-ab y)*(ad (x i)-ad y)=t i)
    (B τ lam H:vb) (hB:0≤B) (hlam:0≤lam) (hlam2:lam≤1/2)
    (hτ:0 < τ) (hτ1:τ≤1) (hτn:2≤τ*(uY P:vb)) (hH:0≤H)
    (hdom: ∀ a b,a≠b → aV w p x a b≤B/((uY P:vb)*((uY P:vb)-1))) :
    aa (da ab ai) (dw w p x lam) ≤
      (2*lam/τ^2)*aa (da ab ai) (aq uZ) +
      B*τ/(uY P:vb)*((∑ y,S ab ai y)+(∑ y,S ad aj y)) +
      2*lam*B*aa (da ad aj) (aq uZ) +2*lam*H+
      16*vB (-H/2) := by
  classical
  let V:= bO ab ai∪bO ad aj
  have hV₁:bO ab ai⊆V:= zz
  have hV₂:bO ad aj⊆V:= zn
  have hf (v:vQ K) : (∑ C, (bb ab ai v).av C*dw w p x lam C) ≤
      (2*lam/τ^2)*(∑ C, (bb ab ai v).av C*aq uZ C) +
      B*τ/(uY P:vb)*((∑ y, (bb ab ai v).ao y)+(∑ y, (bb ad aj v).ao y)) +
      2*lam*B*(∑ C, (bb ad aj v).av C*aq uZ C) +0+0:= by
    simpa only [wQ] using n6 ab ad ai aj hn v w p x t hw hW hp hp1 hx ht B τ lam hB hlam hlam2 hτ hτ1 hτn hdom
  have hb:= gy V
    (fun v=> pv ab ad ai aj hn v w p x t hw hW hp hp1 hx ht B τ lam H hB hlam hlam2 hτ hτ1 hτn hH hdom)
    (fun v _=> hf v)
  simp only [p0,p1,es] at hb
  rw [← dV ai hn V hV₁,← dV ai hn V hV₁,
    ← dV aj hn V hV₂,← et ai hn V hV₁,
    ← et aj hn V hV₂] at hb
  exact hb
lemma k2 (hn:2≤uY P)
    (w:I → vb) (p:I → P → vb) (x:I → P) (t:I → K)
    (hw: ∀ i,0≤w i) (hW: ∑ i,w i=1) (hp: ∀ i y,0≤p i y)
    (hp1: ∀ i, ∑ y,p i y=1) (hx: ∀ i,p i (x i)=0)
    (ht: ∀ i y,p i y≠0 → (ab (x i)-ab y)*(ad (x i)-ad y)=t i)
    (B τ lam H:vb) (hB:0≤B) (hlam:0≤lam) (hlam2:lam≤1/2)
    (hτ:0 < τ) (hτ1:τ≤1) (hτn:2≤τ*(uY P:vb)) (hH:0≤H)
    (hdom: ∀ a b,a≠b → aV w p x a b≤B/((uY P:vb)*((uY P:vb)-1))) :
    aa (a0 ab ad ai aj) (dw w p x lam) ≤
      (2*lam/τ^2+2*lam*B)*aa (a0 ab ad ai aj) (aq uZ) +
      2*B*τ/(uY P:vb)*(∑ y,bM ab ad ai aj y) +4*lam*H+
      32*vB (-H/2) := by
  have hA:= e0 ab ad ai aj hn w p x t hw hW hp hp1 hx ht B τ lam H hB hlam hlam2 hτ hτ1 hτn hH hdom
  have ht': ∀ i y,p i y≠0 → (ad (x i)-ad y)*(ab (x i)-ab y)=t i:= by
    intro i y hy
    rw [xn]
    exact ht i y hy
  have ul:= e0 ad ab aj ai hn w p x t hw hW hp hp1 hx ht' B τ lam H hB hlam hlam2 hτ hτ1 hτn hH hdom
  simp only [aa,a0,bM,zR,vg] at hA ul ⊢
  linear_combination hA+ul
end WeakPinned.bA
section
open Filter
end
end
end
end
end
end
end
end
-- ExtremalFractions
section
section
section
open NumberField
section
open MeasureTheory
section
open MeasureTheory
open scoped ENNReal
section
open MeasureTheory NumberField
section
open MeasureTheory
section
open Filter
namespace WeakPinned
open Filter
lemma richPairs_subset_offDiag (P:u0 Plane) (s:vb) :richPairs P s⊆P.offDiag:= by
  intro xy h
  obtain ⟨hP,hh,_⟩ := vm.mp h
  exact Ct.mpr ⟨(wU.mp hP).1,(wU.mp hP).2,hh⟩
lemma d4 (P:u0 Plane) (s:vb) : (richPairs P s).card≤P.card*(P.card-1) := by
  calc
    _≤P.offDiag.card:= vZ (richPairs_subset_offDiag P s)
    _=_:= by rw [Ck,Nat.mul_sub_one]
lemma nw (P:u0 Plane) (s:vb) :0≤pairFraction P s:= by
  by_cases hn:1≤P.card
  · exact wZ (wb _) (vk (wb _) (yd.mpr (by exact_mod_cast hn)))
  · have hz:P.card=0:= by omega
    simp [pairFraction,hz]
lemma iz (P:u0 Plane) (s:vb) :pairFraction P s≤1:= by
  by_cases hn:2≤P.card
  · have hd:0 < (P.card:vb)*((P.card:vb)-1) := by
      have: (2:vb) ≤P.card:= by exact_mod_cast hn
      nlinarith
    rw [pairFraction,Cz hd]
    have hh:= d4 P s
    have h1:1≤P.card:= by omega
    exact_mod_cast (show (richPairs P s).card≤P.card*(P.card-1) from hh)
  · have hc:P.card=0 ∨ P.card=1:= by omega
    rcases hc with hc | hc <;> simp [pairFraction,hc]
lemma fI (n:ℕ) (s:vb) :
    ({a:vb | ∃ P:u0 Plane,P.card=n ∧ a=pairFraction P s}).Nonempty:= by
  obtain ⟨P,hP⟩ := zZ (α:=Plane) n
  exact ⟨_,P,hP,wF⟩
lemma j6 (n:ℕ) (s:vb) :
    Bb {a:vb | ∃ P:u0 Plane,P.card=n ∧ a=pairFraction P s} := by
  refine ⟨1,?_⟩
  rintro a ⟨P,_,rfl⟩
  exact iz P s
lemma fraction_le_F (P:u0 Plane) (s:vb) (hn:2≤P.card) :pairFraction P s≤F P.card s:= by
  rw [F,wH hn]
  exact AH (j6 _ _) ⟨P,wF,wF⟩
lemma q4 (n:ℕ) (s:vb) :0≤F n s:= by
  by_cases hn:2≤n
  · obtain ⟨P,hP⟩ := zZ (α:=Plane) n
    rw [← hP] at hn ⊢
    exact (nw P s).trans (fraction_le_F P s hn)
  · simp [F,hn]
lemma tO (n:ℕ) (s:vb) :F n s≤1:= by
  unfold F
  split_ifs
  · exact csSup_le (fI _ _) (by rintro a ⟨P,_,rfl⟩; exact iz P s)
  · norm_num
lemma nU (n:ℕ) (hn:2≤n) (s:vb) :
    ∃ P:u0 Plane,P.card=n ∧ F n s=pairFraction P s:= by
  classical
  let A:u0 ℕ:= (AD (n*(n-1)+1)).filter (fun k=> ∃ P:u0 Plane,P.card=n ∧ (richPairs P s).card=k)
  obtain ⟨P,hP⟩ := zZ (α:=Plane) n
  have hA: (richPairs P s).card∈A:= by
    simp only [A,vm,CQ]
    refine ⟨?_,P,hP,wF⟩
    have hh:= d4 P s
    rw [hP] at hh
    omega
  obtain ⟨k,hk,hmax⟩ := zH A id ⟨_,hA⟩
  obtain ⟨Q,hQ,hkQ⟩ := (vm.mp hk).2
  refine ⟨Q,hQ,w0 ?_ ?_⟩
  · rw [F,wH hn]
    apply csSup_le (fI _ _)
    rintro a ⟨R,hR,rfl⟩
    have hm: (richPairs R s).card∈A:= by
      simp only [A,vm,CQ]
      refine ⟨?_,R,hR,wF⟩
      have hh:= d4 R s
      rw [hR] at hh
      omega
    have hh:= hmax _ hm
    change (richPairs R s).card≤k at hh
    simp only [pairFraction,hR,hQ]
    exact vV (by exact_mod_cast (hkQ ▸ hh)) (by
      have: (2:vb) ≤n:= by exact_mod_cast hn
      nlinarith)
  · rw [← hQ]
    exact fraction_le_F Q s (hQ ▸ hn)
lemma tH {P:u0 Plane} {x y:Plane} (hx:x∈P) :k P x y < P.card:= by
  calc
    _≤ (P.erase x).card:= vZ (B6 _ _)
    _ < P.card:= Finset.card_erase_lt_of_mem hx
lemma os {P:u0 Plane} (hn:1≤P.card) {s t:vb} (hst:s≤t) :
    richPairs P t⊆richPairs P s:= by
  intro xy h
  obtain ⟨hP,hne,hk⟩ := vm.mp h
  apply vm.mpr
  refine ⟨hP,hne,?_⟩
  exact (wi (by exact_mod_cast hn) hst).trans hk
lemma oZ {P:u0 Plane} (hn:2≤P.card) :Antitone (pairFraction P) := by
  intro s t hst
  unfold pairFraction
  apply vV
  · exact_mod_cast vZ (os (by omega) hst)
  · have: (2:vb) ≤P.card:= by exact_mod_cast hn
    nlinarith
lemma tm (n:ℕ) :Antitone (F n) := by
  intro s t hst
  by_cases hn:2≤n
  · obtain ⟨P,hP,hF⟩ := nU n hn t
    rw [hF]
    have ur:2≤P.card:= hP ▸ hn
    calc
      _≤pairFraction P s:= oZ ur hst
      _≤F n s:= by simpa [hP] using fraction_le_F P s ur
  · simp [F,hn]
lemma m7 (n:ℕ) {s:vb} (hs:1≤ s) :F n s=0:= by
  by_cases hn:2≤n
  · obtain ⟨P,hP,hF⟩ := nU n hn s
    have hz:richPairs P s=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro xy hh
      obtain ⟨hxy,_,hk⟩ := vm.mp hh
      have hlt:= tH (x:=xy.1) (y:=xy.2) (wU.mp hxy).1
      have h1: (1:vb) ≤P.card:= by rw [hP]; exact_mod_cast (show 1≤n by omega)
      have hr:= wi h1 hs
      rw [xZ] at hr
      have hlt': (k P xy.1 xy.2:vb) < P.card:= by exact_mod_cast hlt
      linarith
    rw [hF,pairFraction,hz]
    simp
  · simp [F,hn]
end WeakPinned
end
end
end
end
end
end
end
end
-- ExtremalCore
section
universe u1 u2 u3 u4 u5 u6
section
section
open NumberField
section
open MeasureTheory
section
open MeasureTheory
open scoped ENNReal
section
open MeasureTheory NumberField
section
open MeasureTheory
section
open Filter
section
namespace WeakPinned.ct
variable {V:Type u1} {I:Type u2} [vd V] [vd I] [vh V]
structure Fibers (V:Type u3) (I:Type u4) [vh V] where
  aw:I → V
  ah:I → u0 V
  fm: ∀ e,aw e∉ah e
  kt: ∀ e f,e≠f → aw e=aw f → AC (ah e) (ah f)
namespace Fibers
variable (G:Fibers V I)
def c6 (C:u0 V) (e:I) :ℕ:= (G.ah e∩C).card
def b2 (K:vb) (C:u0 V) (e:I) :vb:=
  if G.aw e∈C then y0 ((G.c6 C e:vb)-K) 0 else 0
def iC (K:vb) (C:u0 V) :vb:= ∑ e,G.b2 K C e
def cA (K:vb) (C:u0 V) (e:I) :Prop:=
  G.aw e∈C ∧ K < (G.c6 C e:vb)
instance (K:vb) (C:u0 V) (e:I) :Ag (G.cA K C e) := xv _
def kv (K:vb) (C:u0 V) (x y:V) :Prop:=
  ∃ e,G.cA K C e ∧ G.aw e=x ∧ y∈G.ah e∩C
instance (K:vb) (C:u0 V) (x y:V) :Ag (G.kv K C x y) := xv _
def eQ (K:vb) (C:u0 V) (v:V) :vb:=
  (uZ.filter (G.kv K C v)).card+ (uZ.filter (fun x=> G.kv K C x v)).card
def f9 (K:vb) (C:u0 V) (v:V) (e:I) :vb:=
  if G.cA K C e then
    (if G.aw e=v then (G.c6 C e:vb) else 0) +
    (if v∈G.ah e∩C then 1 else 0)
  else 0
omit [vd V] [vd I] in
lemma rI (C:u0 V) (v:V) (e:I) :
    G.c6 (C.erase v) e=G.c6 C e - if v∈G.ah e∩C then 1 else 0:= by
  have he:G.ah e∩C.erase v=(G.ah e∩C).erase v:= by
    ext z
    simp only [vL,xa]
    tauto
  change (G.ah e∩C.erase v).card=_
  rw [he]
  by_cases hv:v∈G.ah e∩C
  · simp [c6,hv,wN hv]
  · simp [c6,hv]
omit [vd V] [vd I] in
lemma nb (K:vb) (C:u0 V) (e:I) :0≤G.b2 K C e:= by
  unfold b2
  split_ifs <;> positivity
omit [vd V] [vd I] in
lemma kq (K:vb) (hK:0≤K) (C:u0 V) (v:V) (e:I) :
    G.b2 K C e-G.b2 K (C.erase v) e≤G.f9 K C v e:= by
  by_cases ha:G.cA K C e
  · obtain ⟨hs,hk⟩ := ha
    rw [f9,wH ⟨hs,hk⟩]
    by_cases hv:G.aw e=v
    · have hno:v∉G.ah e∩C:= by
        intro hh
        exact G.fm e (hv ▸ (vL.mp hh).1)
      have he1:G.b2 K C e=(G.c6 C e:vb)-K:= by
        simp [b2,hs,xH (xm (yY.mpr hk))]
      have he0:G.b2 K (C.erase v) e=0:= by simp [b2,hv]
      rw [he1,he0,wH hv,wW hno]
      linarith
    · have hse:G.aw e∈C.erase v:= xa.mpr ⟨hv,hs⟩
      simp only [b2,wH hs,wH hse,wW hv,xX,
        xH (xm (yY.mpr hk))]
      by_cases hm:v∈G.ah e∩C
      · rw [wH hm,G.rI,wH hm]
        have hpos:1≤G.c6 C e:= zf.mpr ⟨v,hm⟩
        rw [xT hpos]
        have hh:= xG ((G.c6 C e:vb)-1-K) 0
        norm_num only [yK]
        linarith
      · rw [wW hm,G.rI,wW hm,Nat.sub_zero,xH (xm (yY.mpr hk))]
        simp
  · have hz:G.b2 K C e=0:= by
      unfold b2
      by_cases hs:G.aw e∈C
      · rw [wH hs,xW]
        exact Ay.mpr (w7 (fun hk=> ha ⟨hs,hk⟩))
      · rw [wW hs]
    rw [hz,f9,wW ha,AN]
    exact neg_nonpos.mpr (G.nb K _ e)
omit [vd V] [vd I] in
lemma sB (K:vb) (C:u0 V) (v:V) : ¬G.kv K C v v:= by
  rintro ⟨e,_,he,hv⟩
  exact G.fm e (he ▸ (vL.mp hv).1)
omit [vd V] [vd I] in
lemma qn (_K:vb) (_C:u0 V) (x y:V) {e f:I}
    (he:G.aw e=x) (hf:G.aw f=x) (hye:y∈G.ah e) (hyf:y∈G.ah f) :e=f:= by
  by_contra hn
  exact wI.mp (G.kt e f hn (he.trans hf.symm)) hye hyf
lemma qT (K:vb) (C:u0 V) (v:V) :
    (∑ e,G.f9 K C v e)=G.eQ K C v:= by
  classical
  have hout (e:I) : (if G.cA K C e then (if G.aw e=v then (G.c6 C e:vb) else 0) else 0)=
      ∑ y:V,if G.cA K C e ∧ G.aw e=v ∧ y∈G.ah e∩C then (1:vb) else 0:= by
    by_cases ha:G.cA K C e <;> by_cases hs:G.aw e=v <;>
      simp [ha,hs,c6]
    congr 1
    ext y
    simp
  have hin (e:I) : (if G.cA K C e then (if v∈G.ah e∩C then (1:vb) else 0) else 0)=
      ∑ x:V,if G.cA K C e ∧ G.aw e=x ∧ v∈G.ah e∩C then (1:vb) else 0:= by
    by_cases ha:G.cA K C e <;> by_cases hv:v∈G.ah e∩C <;> simp [ha,hv]
  have hone (x y:V) : (∑ e,if G.cA K C e ∧ G.aw e=x ∧ y∈G.ah e∩C then (1:vb) else 0)=
      if G.kv K C x y then 1 else 0:= by
    by_cases hh:G.kv K C x y
    · obtain ⟨e,he,hs,hy⟩ := hh
      rw [wH ⟨e,he,hs,hy⟩]
      rw [yZ e]
      · simp [he,hs,hy]
      · intro f _ hfe
        rw [wW]
        rintro ⟨_,hfs,hfy⟩
        exact hfe (G.qn K C x y hfs hs (vL.mp hfy).1 (vL.mp hy).1)
      · simp
    · have hn: ∀ e, ¬(G.cA K C e ∧ G.aw e=x ∧ y∈G.ah e∩C) :=
        fun e he=> hh ⟨e,he⟩
      simp only [wW (hn _),wj,wW hh]
  have hs (e:I) :G.f9 K C v e=
      (if G.cA K C e then (if G.aw e=v then (G.c6 C e:vb) else 0) else 0)+
      (if G.cA K C e then (if v∈G.ah e∩C then (1:vb) else 0) else 0) := by
    unfold f9
    split_ifs <;> ring
  simp_rw [hs,hout,hin]
  rw [vg,vC,vC (s:=uZ) (t:=uZ) (f:=fun e x=> if G.cA K C e ∧ G.aw e=x ∧ v∈G.ah e∩C then (1:vb) else 0)]
  simp only [hone,eQ,← wd,v4,wz,w8]
lemma p3 (K:vb) (hK:0≤K) (C:u0 V) (v:V) :
    G.iC K C-G.iC K (C.erase v) ≤G.eQ K C v:= by
  rw [iC,iC,← vy,← G.qT K C v]
  exact ve (fun e _=> G.kq K hK C v e)
def pe (a:vb) (C:u0 V) :vb:= a*(C.card:vb)*((C.card:vb)-1)
def eq (K a:vb) (C:u0 V) :vb:= G.iC K C-pe a C
theorem s3 (K a U:vb) (hK:0≤K) (fX:ℕ) (hm:fX < uY V)
    (hboundary: ∀ C:u0 V,C.card=fX → G.iC K C≤U*(fX:vb)*((fX:vb)-1))
    (hgap: (U-a)*(fX:vb)*((fX:vb)-1) < G.eq K a uZ) :
    ∃ C:u0 V,fX < C.card ∧ G.eq K a uZ≤G.eq K a C ∧
      ∀ v∈C,2*a*((C.card:vb)-1) ≤G.eQ K C v:= by
  classical
  let S:u0 (u0 V) := uZ.filter (fun C=> fX≤C.card)
  have hu: (uZ:u0 V) ∈S:= by simp [S,xm hm]
  obtain ⟨C,hC,hmax⟩ := zH S (G.eq K a) ⟨_,hu⟩
  have hmc:fX≤C.card:= (vm.mp hC).2
  have hge:= hmax _ hu
  have hlt:fX < C.card:= by
    by_contra hh
    have he:C.card=fX:= w0 (w7 hh) hmc
    have hb:= hboundary C he
    unfold eq pe at hge hgap
    rw [he] at hge
    nlinarith
  refine ⟨C,hlt,hge,?_⟩
  intro v hv
  have hce:C.erase v∈S:= by
    simp only [S,vm,vG,wX,wN hv]
    omega
  have hh:= hmax _ hce
  have hl:= G.p3 K hK C v
  have hn:1≤C.card:= zf.mpr ⟨v,hv⟩
  unfold eq pe at hh
  rw [wN hv,xT hn] at hh
  norm_num at hh
  nlinarith
end Fibers
end WeakPinned.ct
namespace WeakPinned.ct.Fibers
variable {V:Type u5} {I:Type u6} [vd V] [vd I] [vh V]
variable (G:Fibers V I)
def cT (K:vb) (C:u0 V) :u0 (V × V) :=
  uZ.filter (fun xy=> G.kv K C xy.1 xy.2)
omit [vd V] in
lemma ms (K:vb) (C:u0 V) (x y:V) :
    (∑ e,if G.cA K C e ∧ G.aw e=x ∧ y∈G.ah e∩C then (1:vb) else 0)=
      if G.kv K C x y then 1 else 0:= by
  classical
  by_cases hh:G.kv K C x y
  · obtain ⟨e,he,hs,hy⟩ := hh
    rw [wH ⟨e,he,hs,hy⟩,yZ e]
    · simp [he,hs,hy]
    · intro f _ hfe
      rw [wW]
      rintro ⟨_,hfs,hfy⟩
      exact hfe (G.qn K C x y hfs hs (vL.mp hfy).1 (vL.mp hy).1)
    · simp
  · have hn: ∀ e, ¬(G.cA K C e ∧ G.aw e=x ∧ y∈G.ah e∩C) :=
      fun e he=> hh ⟨e,he⟩
    simp only [wW (hn _),wj,wW hh]
lemma iL (K:vb) (C:u0 V) :
    ((G.cT K C).card:vb)=∑ e,if G.cA K C e then (G.c6 C e:vb) else 0:= by
  classical
  have he (e:I) : (∑ xy:V × V,if G.cA K C e ∧ G.aw e=xy.1 ∧ xy.2∈G.ah e∩C then (1:vb) else 0)=
      if G.cA K C e then (G.c6 C e:vb) else 0:= by
    by_cases ha:G.cA K C e
    · simp only [ha,wX,wc]
      rw [yZ (G.aw e)]
      · simp only [wX]
        rw [← wd]
        simp only [v4,wz,w8]
        change ((uZ.filter (fun y=> y∈G.ah e∩C)).card:vb) = (G.c6 C e:vb)
        simp only [c6,vL]
        congr 2
        ext y
        simp
      · intro x _ hx
        simp [yL hx]
      · simp
    · simp [ha]
  change ((uZ.filter (fun xy:V × V=> G.kv K C xy.1 xy.2)).card:vb)=_
  rw [← CR]
  simp_rw [← G.ms K C]
  rw [vC]
  exact vc wF (fun e _=> he e)
omit [vd V] [vd I] in
lemma mm (K:vb) (C:u0 V) (e:I) :
    G.b2 K C e=if G.cA K C e then (G.c6 C e:vb)-K else 0:= by
  unfold b2 cA
  by_cases hs:G.aw e∈C
  · by_cases hk:K < (G.c6 C e:vb)
    · simp [hs,hk,xH (xm (yY.mpr hk))]
    · simp [hs,hk,xW (Ay.mpr (w7 hk))]
  · simp [hs]
lemma kP (K:vb) (hK:0≤K) (C:u0 V) :
    G.iC K C≤ (G.cT K C).card:= by
  rw [iC,G.iL]
  apply ve
  intro e _
  rw [G.mm]
  split_ifs <;> linarith
lemma p4 (K:vb) :
    (∑ e, (G.ah e).card:vb)-K*(uY I:vb) ≤G.iC K uZ:= by
  have hh: ∀ e, (G.ah e).card-K≤G.b2 K uZ e:= by
    intro e
    simp [b2,c6]
  have hs:= ve (s:=uZ) (fun e _=> hh e)
  simpa [vy,iC,xn] using hs
lemma fA (K:vb) (h: ∀ e,K < ((G.ah e).card:vb)) :
    (∑ e, ((G.ah e).card:vb))=(G.cT K uZ).card:= by
  rw [G.iL]
  apply vc wF
  intro e _
  have ha:G.cA K uZ e:= by simp [cA,c6,h e]
  simp [ha,c6]
lemma sa (L K:vb) (uk:K < L)
    (hL: ∀ e,L≤ ((G.ah e).card:vb)) :
    (uY I:vb)*L≤ (G.cT K uZ).card:= by
  rw [← G.fA K (fun e=> uk.trans_le (hL e))]
  simpa using ve (s:=uZ) (fun e _=> hL e)
end WeakPinned.ct.Fibers
namespace WeakPinned
open WeakPinned.ct
def cI (P:u0 Plane) (s:vb) :u0 (Plane × vb) :=
  (richPairs P s).image (fun xy=> (xy.1,AO xy.2 xy.1))
lemma pM (P:u0 Plane) (s:vb) (e:cI P s) :e.val.1∈P:= by
  obtain ⟨xy,hxy,he⟩ := vJ.mp e.property
  obtain ⟨hP,_,_⟩ := vm.mp hxy
  rw [← he]
  exact (wU.mp hP).1
lemma el (P:u0 Plane) (s:vb) (e:cI P s) :0 < e.val.2:= by
  obtain ⟨xy,hxy,he⟩ := vJ.mp e.property
  obtain ⟨_,hne,_⟩ := vm.mp hxy
  rw [← he]
  exact dist_pos.mpr hne.symm
def am (P:u0 Plane) (s:vb) :ct.Fibers P (cI P s) where
  aw e:= ⟨e.val.1,pM P s e⟩
  ah e:= uZ.filter (fun y:P=> AO y.val e.val.1=e.val.2)
  fm e:= by
    simp only [vm,vG,wX,Aj]
    exact (el P s e).ne
  kt e f hef hsrc:= by
    apply wI.mpr
    intro y hye hyf
    have hs:e.val.1=f.val.1:= wC wu hsrc
    have he:= (vm.mp hye).2
    have hf:= (vm.mp hyf).2
    apply hef
    apply yG
    apply zK hs
    rw [← he,← hf,hs]
lemma bI (P:u0 Plane) (s:vb) (e:cI P s) (y:P) :
    y∈ (am P s).ah e ↔ AO y.val e.val.1=e.val.2:= by
  simp [am]
lemma eW (P:u0 Plane) (s:vb) (e:cI P s) :
    (P.card:vb)^s≤ ((am P s).ah e).card:= by
  obtain ⟨xy,hxy,he⟩ := vJ.mp e.property
  obtain ⟨hP,hne,hk⟩ := vm.mp hxy
  have hsrc:e.val.1=xy.1:= (wC xb he).symm
  have hrad:e.val.2=AO xy.2 xy.1:= (wC xN he).symm
  have hi:vf (fun y:P=> y.val) := wt
  have heq: ((am P s).ah e).image (fun y:P=> y.val)=distanceFiber P xy.1 xy.2:= by
    ext y
    simp only [vJ,distanceFiber,vm,xa]
    constructor
    · rintro ⟨z,hz,rfl⟩
      have hz':= (bI P s e z).mp hz
      rw [hsrc,hrad] at hz'
      refine ⟨⟨?_,z.property⟩,hz'⟩
      intro hh
      rw [hh,Aj] at hz'
      exact (dist_pos.mpr hne.symm).ne hz'
    · rintro ⟨⟨_,hy⟩,hd⟩
      refine ⟨⟨y,hy⟩,?_,wF⟩
      apply (bI _ _ _ _).mpr
      simpa [hsrc,hrad] using hd
  have hc: ((am P s).ah e).card=k P xy.1 xy.2:= by
    rw [← vP _ hi,heq]
    rfl
  rw [hc]
  exact hk
def cQ (P:u0 Plane) (C:u0 P) :u0 Plane:= C.image wu
lemma cR (P:u0 Plane) (C:u0 P) : (cQ P C).card=C.card:=
  vP _ wt
lemma fx (P:u0 Plane) (s:vb) (C:u0 P)
    (e:cI P s) (y:P) (hy:y∈ (am P s).ah e) :
    (((am P s).ah e∩C).image wu) ⊆
      distanceFiber (cQ P C) e.val.1 y.val:= by
  intro z hz
  obtain ⟨w,hw,he⟩ := vJ.mp hz
  subst z
  obtain ⟨hzt,hzC⟩ := vL.mp hw
  apply vm.mpr
  refine ⟨xa.mpr ⟨?_,vJ.mpr ⟨w,hzC,wF⟩⟩,?_⟩
  · intro hh
    have hd:= (bI P s e w).mp hzt
    rw [hh,Aj] at hd
    exact (el P s e).ne hd
  · rw [(bI _ _ _ _).mp hzt,(bI _ _ _ _).mp hy]
lemma rd (P:u0 Plane) (s K r:vb) (C:u0 P)
    (hK: (C.card:vb)^r≤K) (x y:P)
    (hxy: (am P s).kv K C x y) :
    (x.val,y.val) ∈richPairs (cQ P C) r:= by
  obtain ⟨e,⟨hs,hsize⟩,hsrc,hy⟩ := hxy
  have hxC:x∈C:= hsrc ▸ hs
  have hyC:= (vL.mp hy).2
  have hyT:= (vL.mp hy).1
  have hne:x≠y:= by
    intro hh
    exact (am P s).fm e (hsrc ▸ hh ▸ hyT)
  have hsrc':e.val.1=x.val:= wC wu hsrc
  apply vm.mpr
  refine ⟨wU.mpr ⟨vJ.mpr ⟨x,hxC,wF⟩,
    vJ.mpr ⟨y,hyC,wF⟩⟩,?_,?_⟩
  · exact fun hh=> hne (yG hh)
  · rw [cR]
    have hc:= vZ (fx P s C e y hyT)
    rw [vP _ wt,hsrc'] at hc
    have hc': ((am P s).c6 C e:vb) ≤k (cQ P C) x.val y.val:= by
      exact_mod_cast hc
    exact hK.trans ((xm hsize).trans hc')
end WeakPinned
namespace WeakPinned
lemma eE (P:u0 Plane) :
    vf (fun xy:P × P=> (xy.1.val,xy.2.val)) := by
  intro x y h
  apply zK <;> apply yG
  · exact wC xb h
  · exact wC xN h
lemma mn (P:u0 Plane) (s K r:vb) (C:u0 P)
    (hK: (C.card:vb)^r≤K) :
    ((am P s).cT K C).card≤ (richPairs (cQ P C) r).card:= by
  rw [← vP _ (eE P)]
  apply vZ
  intro z hz
  obtain ⟨xy,he,hval⟩ := vJ.mp hz
  subst z
  exact rd P s K r C hK xy.1 xy.2 (vm.mp he).2
lemma px (P:u0 Plane) (s K r:vb) (C:u0 P)
    (t8:0≤K) (hK: (C.card:vb)^r≤K) (hn:2≤C.card) :
    (am P s).iC K C≤F C.card r*(C.card:vb)*((C.card:vb)-1) := by
  have hQ:= fraction_le_F (cQ P C) r (by simpa [cR] using hn)
  have hpos:0 < (C.card:vb)*((C.card:vb)-1) := by
    have hh: (2:vb) ≤C.card:= by exact_mod_cast hn
    nlinarith
  rw [pairFraction,cR,v3 hpos] at hQ
  calc
    _≤ (((am P s).cT K C).card:vb) := (am P s).kP K t8 C
    _≤ ((richPairs (cQ P C) r).card:vb) := by exact_mod_cast mn P s K r C hK
    _≤_:= by simpa only [w1] using hQ
lemma n9 (P:u0 Plane) (s K:vb) (hK:K < (P.card:vb)^s) :
    ((am P s).cT K uZ).image (fun xy:P × P=> (xy.1.val,xy.2.val)) =
      richPairs P s:= by
  ext xy
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := vJ.mp h
    obtain ⟨e,_,hsrc,hy⟩ := (vm.mp hxy).2
    have hyT:= (vL.mp hy).1
    have hsrc':e.val.1=x.val:= wC wu hsrc
    have hr:AO y.val e.val.1=e.val.2:= (bI P s e y).mp hyT
    have hne:x.val≠y.val:= by
      intro hh
      rw [hsrc',hh,Aj] at hr
      exact (el P s e).ne hr
    apply vm.mpr
    refine ⟨wU.mpr ⟨x.property,y.property⟩,hne,?_⟩
    have hc:= eW P s e
    have heq: ((am P s).ah e).image wu=distanceFiber P x.val y.val:= by
      ext z
      constructor
      · intro hz
        obtain ⟨w,hw,rfl⟩ := vJ.mp hz
        have hd:= (bI P s e w).mp hw
        rw [hsrc'] at hd hr
        apply vm.mpr
        refine ⟨xa.mpr ⟨?_,w.property⟩,hd.trans hr.symm⟩
        intro hh
        rw [hh,Aj] at hd
        exact (el P s e).ne hd
      · intro hz
        obtain ⟨hz,hd⟩ := vm.mp hz
        have hzP:= (xa.mp hz).2
        refine vJ.mpr ⟨⟨z,hzP⟩,?_,wF⟩
        apply (bI P s e _).mpr
        simpa [hsrc'] using hd.trans (by simpa [hsrc'] using hr)
    have hcard: ((am P s).ah e).card=k P x.val y.val:= by
      rw [← vP _ wt,heq]
      rfl
    simpa only [hcard] using hc
  · intro hxy
    obtain ⟨hP,hne,hk⟩ := vm.mp hxy
    obtain ⟨hx,hy⟩ := wU.mp hP
    let x:P:= ⟨xy.1,hx⟩
    let y:P:= ⟨xy.2,hy⟩
    let e:cI P s:= ⟨(xy.1,AO xy.2 xy.1),vJ.mpr ⟨xy,hxy,wF⟩⟩
    refine vJ.mpr ⟨(x,y),vm.mpr ⟨vG _,?_⟩,wF⟩
    refine ⟨e,⟨vG _,?_⟩,wF,vL.mpr ⟨?_,vG _⟩⟩
    · simpa only [ct.Fibers.c6,Finset.inter_univ] using hK.trans_le (eW P s e)
    · exact (bI P s e y).mpr wF
lemma jL (P:u0 Plane) (s K:vb) (hK:K < (P.card:vb)^s) :
    ((am P s).cT K uZ).card=(richPairs P s).card:= by
  rw [← vP _ (eE P),n9 P s K hK]
lemma nn (P:u0 Plane) (s K:vb) (hK:K < (P.card:vb)^s) :
    (richPairs P s).card-K*(uY (cI P s) :vb) ≤
      (am P s).iC K uZ:= by
  have hh:= (am P s).p4 K
  rw [(am P s).fA K (fun e=> hK.trans_le (eW P s e)),
    jL P s K hK] at hh
  exact hh
lemma pL (P:u0 Plane) (s K:vb) (hK:K < (P.card:vb)^s) :
    (uY (cI P s) :vb)*(P.card:vb)^s≤ (richPairs P s).card:= by
  have hh:= (am P s).sa ((P.card:vb)^s) K hK (eW P s)
  simpa only [jL P s K hK] using hh
end WeakPinned
namespace WeakPinned
lemma oa (P:u0 Plane) (s K ρ:vb)
    (hρ:0≤ρ) (hK:K < (P.card:vb)^s) (uk:K≤ρ*(P.card:vb)^s) :
    (richPairs P s).card-ρ*((P.card:vb)*((P.card:vb)-1)) ≤
      (am P s).iC K uZ:= by
  have hf:= pL P s K hK
  have hc: ((richPairs P s).card:vb) ≤ (P.card:vb)*((P.card:vb)-1) := by
    by_cases hn:1≤P.card
    · have hh:= d4 P s
      have hc': ((richPairs P s).card:vb) ≤ (P.card*(P.card-1) :ℕ) := by exact_mod_cast hh
      simpa only [Nat.cast_mul,xT hn,yK] using hc'
    · have hz:P.card=0:= by omega
      have hzero: (richPairs P s).card=0:= by
        have hh:= d4 P s
        rw [hz] at hh
        simpa using hh
      simp [hz,hzero]
  have hi0:0≤ (uY (cI P s) :vb) := wb _
  have h1:= vu uk hi0
  have h2:= va hf hρ
  have h3:= va hc hρ
  have h4:= nn P s K hK
  nlinarith
theorem mA (P:u0 Plane) (s r K θ η:vb) (fX:ℕ)
    (hn:2≤P.card) (hm0:2≤fX) (hm:fX < P.card)
    (hη:0 < η) (t8:0≤K) (hK:K < (P.card:vb)^s)
    (hloss:K≤ (η/8)*(P.card:vb)^s)
    (hinit:θ-η/8≤pairFraction P s)
    (hboundary: (fX:vb)*((fX:vb)-1) ≤ (P.card:vb)*((P.card:vb)-1)/2)
    (hthreshold: ∀ m:ℕ,fX≤ m → m≤P.card → (m:vb)^r≤K)
    (hext: ∀ m:ℕ,fX≤ m → m≤P.card → F m r≤θ+η/8) :
    ∃ C:u0 P,fX < C.card ∧
      (θ-η)*(C.card:vb)*((C.card:vb)-1) ≤ ((am P s).cT K C).card ∧
      (((am P s).cT K C).card:vb) ≤ (θ+η/8)*(C.card:vb)*((C.card:vb)-1) ∧
      (∀ x∈C,2*(θ-η)*((C.card:vb)-1) ≤ (am P s).eQ K C x) := by
  let G:= am P s
  let A:vb:= (P.card:vb)*((P.card:vb)-1)
  have hA:0 < A:= by
    have hh: (2:vb) ≤P.card:= by exact_mod_cast hn
    dsimp [A]
    nlinarith
  have hinit': (θ-η/8)*A≤ (richPairs P s).card:= by
    simpa only [pairFraction,A,wq hA] using hinit
  have hscore:= oa P s K (η/8) (by positivity) hK hloss
  have hscore': (θ-η/4)*A≤G.iC K uZ:= by
    change (richPairs P s).card-η/8*A≤G.iC K uZ at hscore
    nlinarith
  have hobj:3*η/4*A≤G.eq K (θ-η) uZ:= by
    simp only [ct.Fibers.eq,ct.Fibers.pe,vK,AU]
    unfold A at hscore' ⊢
    nlinarith
  obtain ⟨C,hC,hge,hdeg⟩ := G.s3 K (θ-η) (θ+η/8) t8 fX
    (by simpa using hm) (fun C t5=> by
      have hc:= px P s K r C t8 (t5 ▸ hthreshold fX xP (xm hm)) (by omega)
      rw [t5] at hc
      have hmR: (1:vb) ≤fX:= by exact_mod_cast (show 1≤fX by omega)
      have he:= vu (hext fX xP (xm hm))
        (vk (wb fX) (yd.mpr hmR))
      dsimp [G]
      nlinarith) (by
      have hh:= va hboundary (show 0≤9*η/8 by positivity)
      change _ < G.eq K (θ-η) uZ
      unfold A at hobj
      have hηA:= x1 hη hA
      unfold A at hηA
      nlinarith)
  have t1:C.card≤P.card:= by simpa using wl C
  have t5:fX≤C.card:= xm hC
  have ut: (1:vb) ≤C.card:= by exact_mod_cast (show 1≤C.card by omega)
  have hprod:0≤ (C.card:vb)*((C.card:vb)-1) := vk (wb _) (yd.mpr ut)
  have hscore0: (θ-η)*(C.card:vb)*((C.card:vb)-1) ≤G.iC K C:= by
    have hh:0≤G.eq K (θ-η) uZ:= (xm (by positivity:0 < 3*η/4*A)).trans hobj
    unfold ct.Fibers.eq ct.Fibers.pe at hge hh
    linarith
  have hedge:= mn P s K r C (hthreshold C.card t5 t1)
  have hQ:= fraction_le_F (cQ P C) r (by simpa [cR] using (show 2≤C.card by omega))
  rw [pairFraction,cR] at hQ
  have hp:0 < (C.card:vb)*((C.card:vb)-1) := by
    have h2: (2:vb) ≤C.card:= by exact_mod_cast (show 2≤C.card by omega)
    nlinarith
  rw [v3 hp] at hQ
  have he:= vu (hext C.card t5 t1) hprod
  refine ⟨C,hC,hscore0.trans (G.kP K t8 C),?_,hdeg⟩
  have he': (((am P s).cT K C).card:vb) ≤ (richPairs (cQ P C) r).card:= by exact_mod_cast hedge
  nlinarith
end WeakPinned
end
end
end
end
end
end
end
end
end
-- UniformCore
section
universe u1 u2
section
section
open NumberField
section
open MeasureTheory
section
open MeasureTheory
open scoped ENNReal
section
open MeasureTheory NumberField
section
open MeasureTheory
section
open Filter
section
namespace WeakPinned.ct.Fibers
variable {V:Type u1} {I:Type u2} [vd V] [vd I] [vh V]
variable (G:Fibers V I)
def gA (D:u0 V) (Q:I → Prop) [Ap Q] :Fibers V I where
  aw:= G.aw
  ah e:= if Q e then G.ah e∩D else ∅
  fm e:= by
    split_ifs
    · exact fun h=> G.fm e (vL.mp h).1
    · simp
  kt e f hef hs:= by
    apply wI.mpr
    intro y hy hf
    by_cases he:Q e <;> by_cases hh:Q f
    · simp only [he,hh,wH] at hy hf
      exact (wI.mp (G.kt e f hef hs))
        (vL.mp hy).1 (vL.mp hf).1
    all_goals simp [he,hh] at hy hf
lemma sg (D:u0 V) (Q:I → Prop) [Ap Q] :
    (((G.gA D Q).cT (-1) D).card:vb) =
      ∑ e,if Q e ∧ G.aw e∈D then (G.c6 D e:vb) else 0:= by
  rw [iL]
  apply vc wF
  intro e _
  have hsize: (G.gA D Q).c6 D e=if Q e then G.c6 D e else 0:= by
    by_cases hq:Q e <;> simp [c6,gA,hq]
  have ha: (G.gA D Q).cA (-1) D e ↔ G.aw e∈D:= by
    change (G.aw e∈D ∧ (-1:vb)<((G.gA D Q).c6 D e:vb)) ↔ _
    have hh: (-1:vb)<((G.gA D Q).c6 D e:vb) := by have hh:= wb (α:=vb) ((G.gA D Q).c6 D e); linarith
    simp [hh]
  simp only [ha,hsize]
  by_cases hq:Q e <;> by_cases hs:G.aw e∈D <;> simp [hq,hs]
end WeakPinned.ct.Fibers
namespace WeakPinned
def ez (P:u0 Plane) (s K lam:vb) (C D:u0 P)
    (e:cI P s) :Prop:=
  (am P s).cA K C e ∧
    lam*((am P s).c6 C e:vb) ≤ (am P s).c6 D e
instance (P:u0 Plane) (s K lam:vb) (C D:u0 P) :
    Ap (ez P s K lam C D) := Classical.decPred _
lemma l2 (P:u0 Plane) (s K lam r:vb) (C D:u0 P)
    (hlam:0≤lam) (hK: (D.card:vb)^r≤lam*K) (x y:P)
    (hxy: ((am P s).gA D (ez P s K lam C D)).kv (-1) D x y) :
    (x.val,y.val) ∈richPairs (cQ P D) r:= by
  obtain ⟨e,ha,hsrc,hy⟩ := hxy
  have hxD:x∈D:= hsrc ▸ ha.1
  have hyD:= (vL.mp hy).2
  have hyT:= (vL.mp hy).1
  change y∈ (if ez P s K lam C D e then (am P s).ah e∩D else ∅) at hyT
  split_ifs at hyT with he
  · obtain ⟨hactive,hheavy⟩ := he
    have hsz: (D.card:vb)^r≤ ((am P s).c6 D e:vb) :=
      hK.trans ((va (xm hactive.2) hlam).trans hheavy)
    have hyT':= (vL.mp hyT).1
    have hsrc':e.val.1=x.val:= wC wu hsrc
    have hne:x.val≠y.val:= by
      intro hh
      have hd:= (bI P s e y).mp hyT'
      rw [hsrc',hh,Aj] at hd
      exact (el P s e).ne hd
    apply vm.mpr
    refine ⟨wU.mpr ⟨vJ.mpr ⟨x,hxD,wF⟩,
      vJ.mpr ⟨y,hyD,wF⟩⟩,hne,?_⟩
    rw [cR]
    have hc:= vZ (fx P s D e y hyT')
    rw [vP _ wt,hsrc'] at hc
    exact hsz.trans (by exact_mod_cast hc)
  · simp at hyT
theorem o1 (P:u0 Plane) (s K lam r:vb) (C D:u0 P)
    (hlam:0≤lam) (hK: (D.card:vb)^r≤lam*K) :
    (∑ e,if ez P s K lam C D e ∧ (am P s).aw e∈D
      then ((am P s).c6 D e:vb) else 0) ≤
      (richPairs (cQ P D) r).card:= by
  rw [← (am P s).sg]
  suffices h: (((am P s).gA D (ez P s K lam C D)).cT (-1) D).card≤
      (richPairs (cQ P D) r).card by exact_mod_cast h
  rw [← vP _ (eE P)]
  apply vZ
  intro z hz
  obtain ⟨xy,he,rfl⟩ := vJ.mp hz
  exact l2 P s K lam r C D hlam hK xy.1 xy.2 (vm.mp he).2
end WeakPinned
namespace WeakPinned
open Filter
def Theta (s:vb) :vb:= limsup (fun n:ℕ=> F n s) vw
lemma sY (s:vb) :IsBoundedUnder (· ≤ ·) vw (fun n:ℕ=> F n s) :=
  isBoundedUnder_of_eventually_le (vr (fun n=> tO n s))
lemma tC (s:vb) :IsCoboundedUnder (· ≤ ·) vw (fun n:ℕ=> F n s) :=
  Cs vw (fun n=> q4 n s)
lemma kX (s:vb) :0≤Theta s:= by
  have hh:= limsup_le_limsup (f:=vw) (u:=fun _:ℕ=> (0:vb)) (v:=fun n=> F n s)
    (vr (fun n=> q4 n s)) (Cs vw (fun _=> Al (0:vb))) (sY s)
  change 0≤limsup (fun n:ℕ=> F n s) vw
  simpa only [limsup_const] using hh
lemma mi:Antitone Theta:= by
  intro s t hst
  exact limsup_le_limsup (vr (fun n=> tm n hst)) (tC t) (sY s)
lemma f3 {s:vb} (hs:1≤ s) :Theta s=0:= by
  simp [Theta,m7 _ hs]
lemma ge {s:vb} (hs:Theta s=0) :vo (fun n:ℕ=> F n s) vw (𝓝 0) := by
  apply BC.mpr
  constructor
  · intro a ha
    exact vr (fun n=> ha.trans_le (q4 n s))
  · intro a ha
    exact Ci (by change Theta s < a; simpa [hs] using ha) (sY s)
def a1:vb:= sSup {s:vb | 0 < s ∧ 0 < Theta s}
lemma gz:Bb {s:vb | 0 < s ∧ 0 < Theta s} := by
  refine ⟨1,?_⟩
  intro s hs
  by_contra hn
  have hz:= f3 (xm (wn hn))
  linarith [hs.2]
lemma e2 (h: ¬ MainStatement) : {s:vb | 0 < s ∧ 0 < Theta s}.Nonempty:= by
  by_contra hn
  apply h
  intro s hs
  apply ge
  have hnp: ¬0 < Theta s:= fun hp=> hn ⟨s,hs,hp⟩
  exact w0 (w7 hnp) (kX s)
lemma k8 (h: ¬ MainStatement) :0 < a1:= by
  obtain ⟨s,hs,hθ⟩ := e2 h
  exact hs.trans_le (AH gz ⟨hs,hθ⟩)
lemma lL (h: ¬ MainStatement) :a1≤1:=
  csSup_le (e2 h) (fun s hs=> by
    by_contra hn
    have hz:= f3 (xm (wn hn))
    linarith [hs.2])
lemma jX (h: ¬ MainStatement) {s:vb} (hs:s < a1) :0 < Theta s:= by
  obtain ⟨t,ht,hst⟩ := exists_lt_of_lt_csSup (e2 h) hs
  exact ht.2.trans_le (mi (xm hst))
lemma jt (h: ¬ MainStatement) {s:vb} (hs:a1 < s) :Theta s=0:= by
  apply w0 _ (kX s)
  by_contra hn
  have hp:0 < Theta s:= wn hn
  have hs0:= (k8 h).trans hs
  have hh:s≤a1:= AH gz ⟨hs0,hp⟩
  linarith
theorem nj (h: ¬ MainStatement) :
    ∃ c s γ:vb,0 < c ∧ c < a1/3 ∧
      y0 c ((1-c)*a1) < s ∧ s < a1 ∧
      c < γ ∧ γ < s ∧ y7 Theta s ∧ 0 < Theta s:= by
  let c:= a1/4
  have hp:= k8 h
  have h1:= lL h
  have hc0:0 < c:= by dsimp [c]; linarith
  have hc3:c < a1/3:= by dsimp [c]; linarith
  have hcm:c < a1:= by dsimp [c]; linarith
  have hm: (1-c)*a1 < a1:= by nlinarith
  have hmax:y0 c ((1-c)*a1) < a1:= max_lt hcm hm
  have hd:= (mi.countable_not_continuousAt).dense_compl vb
  obtain ⟨s,hs,hr⟩ := hd.exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.mpr hmax)
  have hcs:c < s:= (xG _ _).trans_lt hr.1
  refine ⟨c,s,(c+s)/2,hc0,hc3,hr.1,hr.2,?_,?_,?_,jX h hr.2⟩
  · linarith
  · linarith
  · simpa only [CI,yi,not_not] using hs
lemma mw (s:vb) :
    ∃ N:ℕ → ℕ,vo N vw vw ∧ vo (fun i=> F (N i) s) vw (𝓝 (Theta s)) := by
  obtain ⟨N,hN,hT⟩ := exists_seq_tendsto_limsup (tC s) (sY s)
  exact ⟨N,hT,hN⟩
end WeakPinned
namespace WeakPinned
open Filter
def ck (s:vb) (N:ℕ) :vb:= (N:vb)^s/vj N
lemma iM {s r:vb} (hrs:r < s) :
    ∀ᶠ N:ℕ in vw, (N:vb)^r≤ck s N:= by
  have ho:= (isLittleO_log_rpow_atTop (yY.mpr hrs)).bound (show (0:vb)<1 by norm_num)
  have hn:vo (fun N:ℕ=> (N:vb)) vw vw:= wR
  filter_upwards [hn.eventually ho,hn.eventually (xB 1)] with N hN hp
  have hlog:0 < vj N:= xE hp
  have hpow:0≤ (N:vb)^(s-r) := yv (by linarith) _
  simp only [vF,vS hlog.le,vS hpow,wM] at hN
  unfold ck
  apply (wq hlog).mpr
  calc
    (N:vb)^r*vj N≤ (N:vb)^r*(N:vb)^(s-r) :=
      va hN (yv (by linarith) _)
    _= (N:vb)^s:= by rw [← zC (by linarith: (0:ℝ)<N)]; congr 1; ring
lemma mu (s η:vb) (hη:0 < η) :
    ∀ᶠ N:ℕ in vw,0≤ck s N ∧ ck s N < (N:vb)^s ∧
      ck s N≤ (η/8)*(N:vb)^s:= by
  have hn:vo (fun N:ℕ=> (N:vb)) vw vw:= wR
  have hl:= yN.comp hn
  filter_upwards [hl.eventually (xB (y0 1 (8/η))),
    hn.eventually (xB 1)] with N hlog hN
  have hlog1:1 < vj N:= (xG _ _).trans_lt hlog
  have hlogη:8/η < vj N:= (xs _ _).trans_lt hlog
  have hp:0 < (N:vb)^s:= wJ (by linarith) _
  have hi: (1:vb)/vj N≤η/8:= by
    apply (v3 (by linarith:0 < Real.log N)).mpr
    have hh:8 < vj N*η:= (xf hη).mp hlogη
    nlinarith
  refine ⟨wZ hp.le (by linarith),?_,?_⟩
  · exact (xf (by linarith:0 < Real.log N)).mpr (by nlinarith)
  · unfold ck
    calc
      (N:vb)^s/vj N= (1/vj N)*(N:vb)^s:= by ring
      _≤ (η/8)*(N:vb)^s:= vu hi hp.le
lemma gZ {s γ ε:vb} (hγ:γ < s) (hε:0 < ε)
    (hs:y7 Theta s) :
    ∃ r:vb,γ < r ∧ r < s ∧ ∃ gS:ℕ, ∀ m:ℕ,gS≤ m → F m r≤Theta s+ε:= by
  obtain ⟨δ,hδ,hcont⟩ := Metric.continuousAt_iff.mp hs (ε/2) (by linarith)
  obtain ⟨r,hrlo,hrhi⟩ := exists_between (show y0 γ (s-δ) < s by exact max_lt hγ (by linarith))
  have hγr:γ < r:= (xG _ _).trans_lt hrlo
  have hdist:AO r s < δ:= by
    rw [yt,abs_of_neg (sub_neg.mpr hrhi)]
    have hh:= (xs γ (s-δ)).trans_lt hrlo
    linarith
  have ht:Theta r < Theta s+ε:= by
    have hh:= (abs_lt.mp (show |Theta r-Theta s| < ε/2 from by simpa only [yt] using hcont hdist)).2
    linarith
  obtain ⟨gS,hm⟩ := Ah.mp (Ci ht (sY r))
  exact ⟨r,hγr,hrhi,gS,fun m hm₁=> (hm m hm₁).le⟩
lemma rX (N:ℕ) (hN:4≤N) :
    let fX:= (N+1)/2
    2≤fX ∧ fX < N ∧
      (fX:vb)*((fX:vb)-1) ≤ (N:vb)*((N:vb)-1)/2:= by
  dsimp
  have hm:2≤ (N+1)/2:= by omega
  have hlt: (N+1)/2 < N:= by omega
  refine ⟨hm,hlt,?_⟩
  have h2:2*((N+1)/2) ≤N+1:= by omega
  have h2R: (2:vb)*((N+1)/2:ℕ) ≤ (N:vb)+1:= by exact_mod_cast h2
  have uV: (4:vb) ≤N:= by exact_mod_cast hN
  have hmR: (2:vb) ≤ ((N+1)/2:ℕ) := by exact_mod_cast hm
  nlinarith
theorem k0 {s γ:vb} (hγ:0 < γ) (hγs:γ < s)
    (hs:y7 Theta s) (η:vb) (hη:0 < η) (M:ℕ) :
    ∃ (P:u0 Plane) (C:u0 P),M < C.card ∧
      (P.card+1)/2 < C.card ∧ (C.card:vb)^γ≤ck s P.card ∧
      (Theta s-η)*(C.card:vb)*((C.card:vb)-1) ≤ ((am P s).cT (ck s P.card) C).card ∧
      (((am P s).cT (ck s P.card) C).card:vb) ≤
        (Theta s+η/8)*(C.card:vb)*((C.card:vb)-1) ∧
      (∀ x∈C,2*(Theta s-η)*((C.card:vb)-1) ≤
        (am P s).eQ (ck s P.card) C x) := by
  obtain ⟨r,hγr,hrs,gS,hm₁⟩ := gZ hγs (show 0 < η/8 by positivity) hs
  obtain ⟨N,hN,hF⟩ := mw s
  have hlarge: ∀ᶠ i in vw,4+2*M+2*gS≤N i:= hN.eventually (v5 _)
  have happrox: ∀ᶠ i in vw,Theta s-η/8≤F (N i) s:=
    (hF.eventually_const_lt (by linarith:Theta s-η/8 < Theta s)).mono (fun _ h=> h.le)
  obtain ⟨i,hi,hcut,hpow,hinit⟩ := (hlarge.and ((hN.eventually (mu s η hη)).and
    ((hN.eventually (iM hrs)).and happrox))).exists
  obtain ⟨P,hP,uE⟩ := nU (N i) (by omega) s
  have hn:4≤P.card:= by omega
  obtain ⟨hm0,hm,hbd⟩ := rX P.card hn
  have hm1:gS≤ (P.card+1)/2:= by omega
  have hη8:= hcut.2.2
  have hpowP: (P.card:vb)^r≤ck s P.card:= by simpa [hP] using hpow
  have hthreshold: ∀ m:ℕ, (P.card+1)/2≤ m → m≤P.card → (m:vb)^r≤ck s P.card:= by
    intro m _ hmP
    exact (zs (wb m) (by exact_mod_cast hmP) (by linarith)).trans hpowP
  obtain ⟨C,hC,hlo,hhi,hdeg⟩ := mA P s r (ck s P.card) (Theta s) η ((P.card+1)/2)
    (by omega) hm0 hm hη (by simpa [hP] using hcut.1) (by simpa [hP] using hcut.2.1)
    (by simpa [hP] using hη8) (by simpa [uE] using hinit) hbd hthreshold
    (fun m hm _=> hm₁ m (hm1.trans hm))
  have t1:C.card≤P.card:= by simpa using wl C
  have t6: (1:vb) ≤C.card:= by exact_mod_cast (show 1≤C.card by omega)
  refine ⟨P,C,by omega,hC,?_,hlo,hhi,hdeg⟩
  exact (wi t6 hγr.le).trans
    (hthreshold C.card hC.le t1)
end WeakPinned
namespace WeakPinned
lemma kN (P:u0 Plane) (s:vb) (D:u0 P)
    (e:cI P s) (hs: (am P s).aw e∈D) :
    (am P s).c6 D e < D.card:= by
  have hh: (am P s).ah e∩D⊆D.erase ((am P s).aw e) := by
    intro y hy
    obtain ⟨hyT,hyD⟩ := vL.mp hy
    refine xa.mpr ⟨?_,hyD⟩
    intro he
    subst y
    exact (am P s).fm e hyT
  have hc:= vZ hh
  rw [wN hs] at hc
  have hp:= wa.mpr ⟨_,hs⟩
  change (am P s).c6 D e≤D.card-1 at hc
  omega
lemma pK (P:u0 Plane) (s K lam:vb) (C D:u0 P)
    (hlam:0≤lam) (hsmall: (D.card:vb) ≤lam*K) :
    (∑ e,if ez P s K lam C D e ∧ (am P s).aw e∈D
      then ((am P s).c6 D e:vb) else 0) =0:= by
  apply ws
  intro e _
  rw [wW]
  rintro ⟨⟨ha,hh⟩,hs⟩
  have hk:= va (xm ha.2) hlam
  have hm: ((am P s).c6 D e:vb) < D.card:= by
    exact_mod_cast kN P s D e hs
  linarith
theorem ix (P:u0 Plane) (s K lam r B:vb) (C D:u0 P)
    (hlam:0≤lam) (hB:0≤B) (gS:ℕ) (hm1:2≤gS)
    (hT: (gS:vb) ≤lam*K)
    (hthreshold: (D.card:vb)^r≤lam*K)
    (hext: ∀ m:ℕ,gS≤ m → m≤P.card → F m r≤B) :
    (∑ e,if ez P s K lam C D e ∧ (am P s).aw e∈D
      then ((am P s).c6 D e:vb) else 0) ≤
      B*(D.card:vb)*((D.card:vb)-1) := by
  by_cases hm:D.card < gS
  · have uv: (D.card:vb) ≤gS:= by exact_mod_cast hm.le
    rw [pK P s K lam C D hlam (uv.trans hT)]
    by_cases hzero:D.card=0
    · simp [hzero]
    · have hh: (1:vb) ≤D.card:= by exact_mod_cast (show 1≤D.card by omega)
      positivity
  · have hmge:gS≤D.card:= by omega
    have ui:D.card≤P.card:= by simpa using wl D
    have hh: (2:vb) ≤D.card:= by exact_mod_cast hm1.trans hmge
    have hp:0 < (D.card:vb)*((D.card:vb)-1) := by nlinarith
    have hf:= fraction_le_F (cQ P D) r (by simpa [cR] using hm1.trans hmge)
    rw [pairFraction,cR,v3 hp] at hf
    have hc:= o1 P s K lam r C D hlam hthreshold
    have he:= vu (hext D.card hmge ui) hp.le
    nlinarith
lemma ej {s r:vb} (hrs:r < s) :
    ∀ᶠ N:ℕ in vw,
      (N:vb)^r≤ck s N/vj N:= by
  have ho:= (isLittleO_log_rpow_rpow_atTop (2:vb) (yY.mpr hrs)).bound (show (0:vb)<1 by norm_num)
  have hn:vo (fun N:ℕ=> (N:vb)) vw vw:= wR
  filter_upwards [hn.eventually ho,hn.eventually (xB 1)] with N hN hp
  have hlog:0 < vj N:= xE hp
  have hpow:0≤ (N:vb)^(s-r) := yv (by linarith) _
  simp only [vF,Real.rpow_two,wM,vS (yw (vj (N:vb))),vS hpow] at hN
  unfold ck
  rw [div_div]
  apply (wq (x1 hlog hlog)).mpr
  calc
    (N:vb)^r*(vj N*vj N) ≤ (N:vb)^r*(N:vb)^(s-r) := by
      apply va _ (yv (by linarith) _)
      nlinarith
    _= (N:vb)^s:= by rw [← zC (by linarith: (0:ℝ)<N)]; congr 1; ring
end WeakPinned
namespace WeakPinned
open Filter
def cC (P:u0 Plane) (s K lam:vb) (C D:u0 P) :vb:=
  ∑ e,if ez P s K lam C D e ∧ (am P s).aw e∈D
    then ((am P s).c6 D e:vb) else 0
structure PreparedCore (s γ c η:vb) (P:u0 Plane) (C:u0 P) :Prop where
  tP:2≤C.card
  uQ: (P.card+1)/2 < C.card
  s6: (C.card:vb)^γ≤ck s P.card
  rv: (Theta s-η)*(C.card:vb)*((C.card:vb)-1) ≤
    ((am P s).cT (ck s P.card) C).card
  tU: (((am P s).cT (ck s P.card) C).card:vb) ≤
    (Theta s+η/8)*(C.card:vb)*((C.card:vb)-1)
  eQ: ∀ x∈C,2*(Theta s-η)*((C.card:vb)-1) ≤
    (am P s).eQ (ck s P.card) C x
  tz: ∀ D:u0 P,
    cC P s (ck s P.card) (1/vj C.card) C D≤
      (Theta s+η)*(D.card:vb)*((D.card:vb)-1)
  tS: ∀ D:u0 P, (D.card:vb) ≤ (C.card:vb)^(1-c) →
    cC P s (ck s P.card) (1/vj C.card) C D≤
      η*(D.card:vb)*((D.card:vb)-1)
lemma lZ (hfail: ¬ MainStatement) {s c:vb}
    (hc:c < 1) (hsc: (1-c)*a1 < s) :
    ∃ t:vb,a1 < t ∧ (1-c)*t < s ∧ 0 < t:= by
  have hp:0 < 1-c:= by linarith
  have hb:a1 < s/(1-c) := (Bz hp).mpr (by nlinarith)
  obtain ⟨t,ht,hst⟩ := exists_between hb
  refine ⟨t,ht,?_,(k8 hfail).trans ht⟩
  have hh:= (Bz hp).mp hst
  nlinarith
lemma l5 {N n:ℕ} {s:vb} (hn:2≤n) (hnN:n≤N) :
    ck s N/vj N≤ (1/vj n)*ck s N:= by
  have hnr: (1:vb)<n:= by exact_mod_cast (show 1<n by omega)
  have hlog:= xE hnr
  have hlogs:vj n≤vj N:= yB (by linarith) (by exact_mod_cast hnN)
  calc
    ck s N/vj N≤ck s N/vj n:= by
      apply zo _ hlog hlogs
      exact wZ (yv (wb N) _) (hlog.le.trans hlogs)
    _= (1/vj n)*ck s N:= by ring
theorem iW (hfail: ¬ MainStatement) {s γ c:vb}
    (hγ:0 < γ) (hγs:γ < s) (_hc:0 < c) (hc1:c < 1)
    (hsc: (1-c)*a1 < s) (hs:y7 Theta s)
    (η:vb) (hη:0 < η) (M:ℕ) :
    ∃ (P:u0 Plane) (C:u0 P),M < C.card ∧ PreparedCore s γ c η P C:= by
  obtain ⟨r,hγr,hrs,gS,hm₁⟩ := gZ hγs hη hs
  obtain ⟨t,ht,hst,ht0⟩ := lZ hfail hc1 hsc
  obtain ⟨o7,hm₂⟩ := Ah.mp
    ((ge (jt hfail ht)).eventually_lt_const hη)
  let m:= y0 2 (y0 gS o7)
  have hm2:2≤ m:= xG _ _
  have hmr:gS≤ m:= (xG _ _).trans (xs _ _)
  have hmt:o7≤ m:= (xs _ _).trans (xs _ _)
  have hr0:0 < r:= hγ.trans hγr
  have hbig: ∀ᶠ N:ℕ in vw, (m:vb) ≤ (N:vb)^r:=
    ((ye hr0).comp wR).eventually (v5 _)
  obtain ⟨t2,hN₀⟩ := Ah.mp
    (hbig.and ((ej hrs).and (ej hst)))
  obtain ⟨P,C,hC,hhalf,hpow,hlo,hhi,hdeg⟩ :=
    k0 hγ hγs hs η hη (y0 (y0 M t2) 2)
  have hn:2≤C.card:= by omega
  have t1:C.card≤P.card:= by simpa using wl C
  have hg:t2≤P.card:= by omega
  obtain ⟨hbigP,hpr,hpt⟩ := hN₀ P.card hg
  have hcomp:= l5 (s:=s) hn t1
  have hlam:0≤1/vj (C.card:vb) := by
    have hh:= xE (show (1:vb)<C.card by exact_mod_cast (show 1<C.card by omega))
    positivity
  have hT: (m:vb) ≤ (1/vj (C.card:vb))*ck s P.card:= hbigP.trans (hpr.trans hcomp)
  refine ⟨P,C,by omega,hn,hhalf,hpow,hlo,hhi,hdeg,?_,?_⟩
  · intro D
    have ui:D.card≤P.card:= by simpa using wl D
    have uh: (D.card:vb)^r≤ (P.card:vb)^r:=
      zs (wb _) (by exact_mod_cast ui) hr0.le
    exact ix P s (ck s P.card) (1/vj C.card) r (Theta s+η) C D hlam
      (by linarith [kX s]) m hm2 hT (uh.trans (hpr.trans hcomp))
      (fun j hj _=> hm₁ j (hmr.trans hj))
  · intro D hD
    have uh: (D.card:vb)^t≤ (P.card:vb)^((1-c)*t) := by
      calc
        (D.card:vb)^t≤ ((C.card:vb)^(1-c))^t:=
          zs (wb _) hD ht0.le
        _= (C.card:vb)^((1-c)*t) := (Real.rpow_mul (wb _) _ _).symm
        _≤ (P.card:vb)^((1-c)*t) :=
          zs (wb _) (by exact_mod_cast t1) (by positivity)
    exact ix P s (ck s P.card) (1/vj C.card) t η C D hlam hη.le
      m hm2 hT (uh.trans (hpt.trans hcomp)) (fun j hj _=> (hm₂ j (hmt.trans hj)).le)
end WeakPinned
end
end
end
end
end
end
end
end
end
-- IncomingFibers
section
universe u1 u2 u3 u4 u5 u6 u7 u8
section
section
open NumberField
section
open MeasureTheory
section
open MeasureTheory
open scoped ENNReal
section
open MeasureTheory NumberField
section
open MeasureTheory
section
open Filter
section
namespace WeakPinned.ct.Fibers
open aC
variable {V:Type u1} {I:Type u2} [vd V] [vd I] [vh V]
variable (G:Fibers V I)
def kw:u0 (V × V) := G.cT (-1) uZ
def aD:vb:= G.kw.card
def aV (x y:V) :vb:= if (x,y) ∈G.kw then 1/G.aD else 0
def ak (e:I) :vb:= (G.ah e).card/G.aD
def cq (y:V) :u0 V:= uZ.filter (fun x=> (x,y) ∈G.kw)
def aH (y:V) :vb:= (G.cq y).card/G.aD
omit [vd I] in
lemma fB (e:I) :G.cA (-1) uZ e:= by
  refine ⟨vG _,?_⟩
  have h:= wb (α:=vb) (G.c6 uZ e)
  linarith
lemma sA:G.aD= ∑ e, ((G.ah e).card:vb) := by
  unfold aD kw
  rw [iL]
  simp [G.fB,c6]
omit [vd I] in
lemma mr (x y:V) :0≤G.aV x y:= by
  unfold aV aD
  split_ifs <;> positivity
omit [vd I] in
lemma iK (x:V) :G.aV x x=0:= by
  have hh: (x,x) ∉G.kw:= by
    intro h
    exact G.sB (-1) uZ x (vm.mp h).2
  simp [aV,hh]
omit [vd I] in
lemma aX (e:I) :0≤G.ak e:= by
  unfold ak aD
  positivity
lemma bJ (hG:0 < G.aD) : ∑ e,G.ak e=1:= by
  simp only [ak,← w2,← G.sA,div_self hG.ne']
omit [vd I] in
lemma pD (e:I) (y:V) :
    G.ak e*aB (G.ah e) y=if y∈G.ah e then 1/G.aD else 0:= by
  by_cases hy:y∈G.ah e
  · have hk: ((G.ah e).card:vb) ≠0:= by
      exact_mod_cast (Cj.mpr ⟨y,hy⟩)
    simp only [ak,aB,wH hy]
    field_simp
  · simp [aB,hy]
lemma gC (x y:V) :
    (∑ e,if G.aw e=x then G.ak e*aB (G.ah e) y else 0) =
      G.aV x y:= by
  have he:= G.ms (-1) uZ x y
  simp only [G.fB,wX,vL,vG,and_true] at he
  have hh: (∑ e,if G.aw e=x then G.ak e*aB (G.ah e) y else 0) =
      (∑ e,if G.aw e=x ∧ y∈G.ah e then (1:vb) else 0)/G.aD:= by
    simp only [w2,G.pD]
    apply vc wF
    intro e _
    by_cases hs:G.aw e=x <;> by_cases hy:y∈G.ah e <;> simp [hs,hy]
  rw [hh,he]
  by_cases he:G.kv (-1) uZ x y <;> simp [aV,kw,cT,he]
lemma i5 (y:V) :
    (∑ e,G.ak e*aB (G.ah e) y) = ∑ x,G.aV x y:= by
  simp_rw [← G.gC]
  rw [vC]
  apply vc wF
  intro e _
  simp
omit [vd I] in
lemma gp (y:V) : ∑ x,G.aV x y=G.aH y:= by
  simp only [aV,aH,cq,← wd,v4,wz]
  simp only [Cf]
omit [vd I] in
lemma gD (x y:V) :
    G.aH y*aB (G.cq y) x=G.aV x y:= by
  by_cases he: (x,y) ∈G.kw
  · have hm:x∈G.cq y:= by simp [cq,he]
    have hk: ((G.cq y).card:vb) ≠0:= by exact_mod_cast (Cj.mpr ⟨x,hm⟩)
    simp only [aH,aB,wH hm,aV,wH he]
    field_simp
  · have hm:x∉G.cq y:= by simp [cq,he]
    simp [aB,hm,aV,he]
omit [vd I] in
lemma m1 (hG:0 < G.aD) : (∑ x, ∑ y,G.aV x y)=1:= by
  rw [← wc (f:=fun xy:V × V=> G.aV xy.1 xy.2)]
  simp only [aV,← wd,v4,wz]
  have he:uZ.filter (fun xy:V × V=> xy∈G.kw)=G.kw:= by simp
  rw [he]
  change G.aD*(1/G.aD)=1
  field_simp
omit [vd I] in
lemma jm (hG:0 < G.aD) : ∑ y,G.aH y=1:= by
  simp_rw [← G.gp]
  rw [vC,G.m1 hG]
lemma fj (B:vb) (hdom: ∀ x y,G.aV x y≤B*aS uZ x y)
    (hn:2≤uY V) (y:V) :
    (∑ e,G.ak e*aB (G.ah e) y) ≤B*aB uZ y:= by
  rw [G.i5]
  have hh:= ve (s:=uZ) (fun x _=> hdom x y)
  simpa only [← vi,eM _ _ y,cx uZ (by simpa using hn)] using hh
omit [vd I] in
lemma nl (B:vb) (hdom: ∀ x y,G.aV x y≤B*aS uZ x y)
    (hn:2≤uY V) (x:V) :
    (∑ y,G.aH y*aB (G.cq y) x) ≤B*aB uZ x:= by
  simp_rw [G.gD]
  have hh:= ve (s:=uZ) (fun y _=> hdom x y)
  simpa only [← vi,cx uZ (by simpa using hn)] using hh
omit [vd I] in
lemma nG (T:vb) (hT:0≤T) :
    (∑ y,if ((G.cq y).card:vb)<T then G.aH y else 0) ≤
      (uY V:vb)*T/G.aD:= by
  have hn:0≤G.aD:= by unfold aD; positivity
  have hh: ∀ y, (if ((G.cq y).card:vb)<T then G.aH y else 0) ≤T/G.aD:= by
    intro y
    split_ifs with hy
    · exact vV hy.le hn
    · exact wZ hT hn
  have hs:= ve (s:=uZ) (fun y _=> hh y)
  simpa only [v4,vK,wz,As] using hs
end WeakPinned.ct.Fibers
namespace WeakPinned.ct.Fibers
variable {V:Type u3} {I:Type u4} [vd V] [vd I] [vh V]
variable (G:Fibers V I)
abbrev h6 (K:vb) (C:u0 V) := {e:I//G.cA K C e}
instance (K:vb) (C:u0 V) :vd (G.h6 K C) := by
  classical
  exact CT _
def ik (K:vb) (C:u0 V) :Fibers C (G.h6 K C) where
  aw e:= ⟨G.aw e.val,e.property.1⟩
  ah e:= uZ.filter (fun y:C=> y.val∈G.ah e.val)
  fm e:= by simpa using G.fm e.val
  kt e f hef hs:= by
    apply wI.mpr
    intro y hye hyf
    have hne:e.val≠f.val:= fun h=> hef (yG h)
    have hs':G.aw e.val=G.aw f.val:= wC wu hs
    exact wI.mp (G.kt _ _ hne hs')
      (vm.mp hye).2 (vm.mp hyf).2
omit [vd V] [vd I] in
lemma rA (K:vb) (C:u0 V) (e:G.h6 K C) :
    ((G.ik K C).ah e).image wu=G.ah e.val∩C:= by
  ext y
  simp only [ik,vJ,vm,vG,wX,vL]
  constructor
  · rintro ⟨z,hz,rfl⟩; exact ⟨hz,z.property⟩
  · rintro ⟨hy,hC⟩; exact ⟨⟨y,hC⟩,hy,wF⟩
omit [vd V] [vd I] in
lemma qo (K:vb) (C:u0 V) (e:G.h6 K C) :
    ((G.ik K C).ah e).card=G.c6 C e.val:= by
  rw [← vP _ wt,G.rA,c6]
omit [vd I] in
omit [vd V] in
lemma mU (K:vb) (C:u0 V) (x y:C) :
    (G.ik K C).kv (-1) uZ x y ↔ G.kv K C x.val y.val:= by
  simp only [kv,fB,wX,vL,vG,and_true]
  constructor
  · rintro ⟨e,hs,hy⟩
    refine ⟨e.val,e.property,wC wu hs,?_⟩
    exact ⟨(vm.mp hy).2,y.property⟩
  · rintro ⟨e,ha,hs,hy⟩
    exact ⟨⟨e,ha⟩,yG hs,vm.mpr ⟨vG _,hy.1⟩⟩
omit [vd I] in
lemma ol (K:vb) (C:u0 V) :
    ((G.ik K C).kw).image (fun xy:C × C=> (xy.1.val,xy.2.val))=G.cT K C:= by
  ext xy
  simp only [kw,cT,vJ,vm,vG,wX]
  constructor
  · rintro ⟨⟨x,y⟩,hxy,rfl⟩
    exact (G.mU K C x y).mp hxy
  · intro hxy
    obtain ⟨e,ha,hs,hy⟩ := hxy
    have hxC:xy.1∈C:= hs ▸ ha.1
    have hyC:xy.2∈C:= (vL.mp hy).2
    refine ⟨(⟨xy.1,hxC⟩,⟨xy.2,hyC⟩),?_,wF⟩
    exact (G.mU K C _ _).mpr ⟨e,ha,hs,hy⟩
omit [vd I] in
lemma ta (K:vb) (C:u0 V) :
    ((G.ik K C).kw).card=(G.cT K C).card:= by
  rw [← G.ol]
  apply (vP _ _).symm
  intro a b h
  exact zK (yG (wC xb h)) (yG (wC xN h))
omit [vd I] in
lemma sd (K:vb) (C:u0 V) (x:C) :
    (G.ik K C).eQ (-1) uZ x=G.eQ K C x.val:= by
  simp only [eQ,G.mU]
  have hsum (f:V → vb) (hf: ∀ y,y∉C → f y=0) : (∑ y:C,f y.val)=∑ y,f y:= by
    rw [Finset.sum_coe_sort]
    apply zr (xL _) (fun y _ hy=> hf y hy)
  simp only [← CR,← vg]
  apply hsum (fun y=> (if G.kv K C x.val y then 1 else 0)+(if G.kv K C y x.val then 1 else 0))
  intro y hy
  have h1: ¬ G.kv K C x.val y:= by
    rintro ⟨e,ha,hs,he⟩
    exact hy (vL.mp he).2
  have h2: ¬ G.kv K C y x.val:= by
    rintro ⟨e,ha,hs,he⟩
    exact hy (hs ▸ ha.1)
  simp [h1,h2]
end WeakPinned.ct.Fibers
namespace WeakPinned.ct.Fibers
variable {V:Type u5} {I:Type u6} [vd V] [vd I] [vh V]
variable (G:Fibers V I)
omit [vd V] [vd I] in
lemma om (K:vb) (C:u0 V) (D:u0 C) (e:G.h6 K C) :
    (G.ik K C).c6 D e=G.c6 (D.image wu) e.val:= by
  unfold c6
  rw [← vP _ wt]
  congr 1
  ext y
  simp only [vJ,vL]
  constructor
  · rintro ⟨z,⟨hz,hd⟩,rfl⟩
    exact ⟨(vm.mp hz).2,⟨z,hd,wF⟩⟩
  · rintro ⟨hy,z,hz,rfl⟩
    exact ⟨z,⟨vm.mpr ⟨vG _,hy⟩,hz⟩,wF⟩
def cC (lam:vb) (D:u0 V) :vb:=
  ∑ e,if lam*((G.ah e).card:vb) ≤ (G.c6 D e:vb) ∧ G.aw e∈D
    then (G.c6 D e:vb) else 0
omit [vd V] in
lemma o9 (K lam:vb) (C:u0 V) (D:u0 C) :
    (G.ik K C).cC lam D=
      ∑ e,if G.cA K C e ∧ lam*(G.c6 C e:vb) ≤ (G.c6 (D.image wu) e:vb) ∧
        G.aw e∈D.image wu then (G.c6 (D.image wu) e:vb) else 0:= by
  classical
  unfold cC
  simp_rw [G.om,G.qo]
  have hs (e:G.h6 K C) : (G.ik K C).aw e∈D ↔ G.aw e.val∈D.image wu:= by
    constructor
    · intro h; exact vJ.mpr ⟨_,h,wF⟩
    · intro h
      obtain ⟨y,hy,he⟩ := vJ.mp h
      have hh:y=(G.ik K C).aw e:= yG he
      simpa only [hh] using hy
  simp_rw [hs]
  rw [← Finset.sum_subtype (p:=G.cA K C) (uZ.filter (G.cA K C)) (by simp)
    (fun e=> if lam*(G.c6 C e:vb) ≤ (G.c6 (D.image wu) e:vb) ∧
      G.aw e∈D.image wu then (G.c6 (D.image wu) e:vb) else 0),wd]
  apply vc wF
  intro e _
  by_cases he:G.cA K C e <;> simp [he]
omit [vd I] in
lemma qz (x:V) : (∑ y,G.aV x y)+(∑ y,G.aV y x)=
    G.eQ (-1) uZ x/G.aD:= by
  simp only [aV,kw,cT,vm,vG,wX,
    ← wd,v4,wz,eQ,add_div,Cf]
end WeakPinned.ct.Fibers
namespace WeakPinned
open WeakPinned.ct
abbrev dg (P:u0 Plane) (s:vb) (C:u0 P) :=
  (am P s).ik (ck s P.card) C
lemma lK (P:u0 Plane) (s lam:vb) (C:u0 P) (D:u0 C) :
    (dg P s C).cC lam D=cC P s (ck s P.card) lam C (D.image wu) := by
  rw [(am P s).o9]
  unfold cC ez
  apply vc wF
  intro e _
  simp only [and_assoc]
structure PreparedGraph (V:Type u7) (I:Type u8) [vd V] [vd I] [vh V]
    (G:Fibers V I) (θ γ c η:vb) :Prop where
  c9:2≤uY V
  rv: (θ-η)*(uY V:vb)*((uY V:vb)-1) ≤G.aD
  tU:G.aD≤ (θ+η/8)*(uY V:vb)*((uY V:vb)-1)
  eQ: ∀ x,2*(θ-η)*((uY V:vb)-1) ≤G.eQ (-1) uZ x
  oX: ∀ e, (uY V:vb)^γ < ((G.ah e).card:vb)
  tz: ∀ D,G.cC (1/vj (uY V:vb)) D≤ (θ+η)*(D.card:vb)*((D.card:vb)-1)
  tS: ∀ D, (D.card:ℝ) ≤ (uY V:vb)^(1-c) →
    G.cC (1/vj (uY V:vb)) D≤η*(D.card:vb)*((D.card:vb)-1)
lemma PreparedCore.t3 {s γ c η:vb} {P:u0 Plane} {C:u0 P}
    (h:PreparedCore s γ c η P C) :
    PreparedGraph C ((am P s).h6 (ck s P.card) C) (dg P s C) (Theta s) γ c η:= by
  have hn:uY C=C.card:= AU C
  have he: (dg P s C).aD= ((am P s).cT (ck s P.card) C).card:= by
    unfold ct.Fibers.aD
    rw [(am P s).ta]
  refine ⟨by simpa only [hn] using h.tP,?_,?_,?_,?_,?_,?_⟩
  · simpa only [he,hn] using h.rv
  · simpa only [he,hn] using h.tU
  · intro x
    simpa only [hn,(am P s).sd] using h.eQ x.val x.property
  · intro e
    rw [(am P s).qo,hn]
    exact h.s6.trans_lt e.property.2
  · intro D
    rw [hn,lK]
    simpa only [vP _ wt] using h.tz (D.image wu)
  · intro D hD
    rw [hn,lK]
    have hc: (D.image wu).card=D.card:= vP _ wt
    simpa only [hc] using h.tS (D.image wu) (by simpa only [hc,hn] using hD)
theorem kh (hfail: ¬ MainStatement) {s γ c:vb}
    (hγ:0<γ) (hγs:γ<s) (hc:0<c) (hc1:c<1)
    (hsc: (1-c)*a1<s) (hs:y7 Theta s)
    (η:vb) (hη:0<η) (M:ℕ) :
    ∃ (P:u0 Plane) (C:u0 P),M<C.card ∧
      PreparedGraph C ((am P s).h6 (ck s P.card) C) (dg P s C) (Theta s) γ c η:= by
  obtain ⟨P,C,hM,hC⟩ := iW hfail hγ hγs hc hc1 hsc hs η hη M
  exact ⟨P,C,hM,hC.t3⟩
end WeakPinned
end
end
end
end
end
end
end
end
end
-- ArithmeticGraphs
section
universe u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
universe u13 u14 u15
section
section
open NumberField
section
open MeasureTheory
section
open MeasureTheory
open scoped ENNReal
section
open MeasureTheory NumberField
section
open MeasureTheory
section
open Filter
section
namespace WeakPinned
open aC
variable {V:Type u1} {I:Type u2} [vd V] [vd I] [vh V]
variable {G:ct.Fibers V I} {θ γ c η:vb}
lemma PreparedGraph.cY (h:PreparedGraph V I G θ γ c η) (hη:η<θ) :0<G.aD:= by
  have hnR: (2:vb)≤uY V:= by exact_mod_cast h.c9
  have hp:0<(θ-η)*(uY V:vb)*((uY V:vb)-1) :=
    x1 (x1 (yY.mpr hη) (by linarith)) (by linarith)
  exact hp.trans_le h.rv
lemma PreparedGraph.lM (h:PreparedGraph V I G θ γ c η) (hη:η<θ) (x y:V) :
    G.aV x y≤ (1/(θ-η))*aS uZ x y:= by
  have hnR: (2:vb)≤uY V:= by exact_mod_cast h.c9
  have hden:0<(uY V:vb)*((uY V:vb)-1) := x1 (by linarith) (by linarith)
  by_cases hxy:x=y
  · subst y; simp [G.iK,aS]
  · have he:aS uZ x y=1/((uY V:vb)*((uY V:vb)-1)) := by simp [aS,hxy]
    rw [he]
    unfold ct.Fibers.aV
    split_ifs
    · have hh:= BB (x1 (yY.mpr hη) hden) (by simpa only [w1] using h.rv)
      calc
        1/G.aD≤1/ ((θ-η)*((uY V:vb)*((uY V:vb)-1))) := hh
        _=_:= by rw [one_div_mul_one_div]
    · positivity
lemma PreparedGraph.tq (h:PreparedGraph V I G θ γ c η) (hη:η<θ) (hη0:0≤η) (x:V) :
    2*((θ-η)/(θ+η/8))*aB uZ x≤ (∑ y,G.aV x y)+(∑ y,G.aV y x) := by
  rw [G.qz]
  have hnR: (2:vb)≤uY V:= by exact_mod_cast h.c9
  have hn0: (0:vb)<uY V:= by linarith
  have hnm:0<(uY V:vb)-1:= by linarith
  have hθ:0<θ+η/8:= by linarith
  have hd:= h.eQ x
  have hu:= h.tU
  have hh: (2*(θ-η)*((uY V:vb)-1))/((θ+η/8)*(uY V:vb)*((uY V:vb)-1)) ≤
      G.eQ (-1) uZ x/G.aD:= by
    apply Ar _ hd (h.cY hη) hu
    exact (vk (vk (by norm_num) (yd.mpr hη.le)) hnm.le).trans hd
  have he: (2*(θ-η)*((uY V:vb)-1))/((θ+η/8)*(uY V:vb)*((uY V:vb)-1)) =
      2*((θ-η)/(θ+η/8))*aB uZ x:= by
    simp only [aB,vG,xc,vK]
    field_simp
  rwa [he] at hh
lemma PreparedGraph.s5 (h:PreparedGraph V I G θ γ c η) (hη:η<θ) (hη0:0≤η) (D:u0 V) :
    G.cC (1/vj (uY V:vb)) D/G.aD≤
      ((θ+η)/(θ-η))*aq uZ D:= by
  have hnR: (2:vb)≤uY V:= by exact_mod_cast h.c9
  have hden:0<(uY V:vb)*((uY V:vb)-1) := x1 (by linarith) (by linarith)
  have hD:0≤ (D.card:vb)*((D.card:vb)-1) := by
    by_cases hz:D.card=0
    · simp [hz]
    · have hh: (1:vb)≤D.card:= by exact_mod_cast (show 1≤D.card by omega)
      positivity
  have hb:= h.tz D
  have hcmp:G.cC (1/vj (uY V:vb)) D/G.aD≤
      ((θ+η)*(D.card:vb)*((D.card:vb)-1))/((θ-η)*(uY V:vb)*((uY V:vb)-1)) := by
    apply Ar _ hb (x1 (x1 (yY.mpr hη) (by linarith)) (by linarith)) h.rv
    simpa only [w1] using vk (show 0≤θ+η by linarith) hD
  convert hcmp using 1
  rw [er]
  simp only [v7,vK]
  field_simp
lemma PreparedGraph.pl (h:PreparedGraph V I G θ γ c η) (hη:η<θ) (hη0:0≤η)
    (D:u0 V) (uj: (D.card:vb)≤(uY V:vb)^(1-c)) :
    G.cC (1/vj (uY V:vb)) D/G.aD≤
      (η/(θ-η))*aq uZ D:= by
  have hnR: (2:vb)≤uY V:= by exact_mod_cast h.c9
  have hD:0≤ (D.card:vb)*((D.card:vb)-1) := by
    by_cases hz:D.card=0
    · simp [hz]
    · have hh: (1:vb)≤D.card:= by exact_mod_cast (show 1≤D.card by omega)
      positivity
  have hcmp:G.cC (1/vj (uY V:vb)) D/G.aD≤
      (η*(D.card:vb)*((D.card:vb)-1))/((θ-η)*(uY V:vb)*((uY V:vb)-1)) := by
    apply Ar _ (h.tS D uj) (x1 (x1 (yY.mpr hη) (by linarith)) (by linarith)) h.rv
    simpa only [w1] using vk hη0 hD
  convert hcmp using 1
  rw [er]
  simp only [v7,vK]
  field_simp
end WeakPinned
namespace WeakPinned.ct.Fibers
open aC a2
variable {V:Type u3} {I:Type u4} [vd V] [vd I] [vh V]
variable (G:Fibers V I)
def jT (C:u0 V) :vb:= ∑ x∈C, ∑ y∈C,G.aV x y
lemma rE (C:u0 V) :G.jT C=a2.cG G.ak (fun e=> aB (G.ah e)) G.aw C:= by
  unfold jT a2.cG a2.aV
  simp_rw [G.gC]
omit [vd V] in
omit [vd I] in
lemma tt (e:I) (C:u0 V) :av (aB (G.ah e)) C=(G.c6 C e:vb)/(G.ah e).card:= by
  rw [av,cn]
  rfl
lemma td (hne: ∀ e, (G.ah e).Nonempty) (lam:vb) (C:u0 V) :
    G.jT C=dw G.ak (fun e=> aB (G.ah e)) G.aw lam C+G.cC lam C/G.aD:= by
  classical
  rw [G.rE,eh]
  unfold dw cC
  simp only [w2,← vg]
  apply vc wF
  intro e _
  have hk: (0:vb)<(G.ah e).card:= by exact_mod_cast wa.mpr (hne e)
  have hm:= G.tt e C
  have hprod:G.ak e*av (aB (G.ah e)) C=(G.c6 C e:vb)/G.aD:= by
    rw [hm,ak]
    field_simp
  have hcmp:lam*((G.ah e).card:vb) ≤ (G.c6 C e:vb) ↔ lam≤av (aB (G.ah e)) C:= by
    rw [hm,wq hk]
  simp only [hcmp]
  by_cases hx:G.aw e∈C <;> by_cases hp:av (aB (G.ah e)) C<lam
  · simp [hx,hp,zk.mpr hp]
  · simp [hx,hp,w7 hp,hprod]
  · simp [hx]
  · simp [hx]
omit [vd I] in
lemma tc {B:vb} (hdom: ∀ x y,G.aV x y≤B*aS uZ x y) (C:u0 V) :
    G.jT C≤B*aq uZ C:= by
  unfold jT aq
  simp only [vi]
  exact ve (fun x _=> ve (fun y _=> hdom x y))
end WeakPinned.ct.Fibers
namespace WeakPinned.aC
variable {V:Type u5} [vd V] [vh V]
lemma kf (m:u0 V → vb) (q:V → V → vb) :
    aa m (fun C=> ∑ x∈C, ∑ y∈C,q x y)=
      ∑ x, ∑ y,q x y*aK m x y:= by
  have hc (C:u0 V) : (∑ x∈C, ∑ y∈C,q x y)=
      ∑ x, ∑ y,q x y*(if x∈C ∧ y∈C then (1:vb) else 0) := by
    simp only [Ba,w8,v9,ite_and,z1,wj]
    simp
  simp only [aa,hc,vi]
  rw [vC]
  apply vc wF
  intro x _
  rw [vC]
  apply vc wF
  intro y _
  simp only [aK,aa,vi]
  apply vc wF
  intro C _
  ring
lemma jW (m:u0 V → vb) (b:vb) (S:V → vb)
    (hL: ∀ x y,x≠y → aK m x y=b+S x+S y)
    (q:V → V → vb) (hdiag: ∀ x,q x x=0) (h1: (∑ x, ∑ y,q x y)=1) :
    aa m (fun C=> ∑ x∈C, ∑ y∈C,q x y)=
      b+∑ x, ((∑ y,q x y)+(∑ y,q y x))*S x:= by
  rw [kf]
  have hp (x y:V) :q x y*aK m x y=q x y*(b+S x+S y) := by
    by_cases hxy:x=y
    · subst y; simp [hdiag]
    · rw [hL x y hxy]
  simp_rw [hp,wB,vg]
  have hb: (∑ x, ∑ y,q x y*b)=b:= by
    simp only [← vz,h1,wM]
  rw [hb]
  simp only [← vz,zR,vg]
  rw [vC (f:=fun x y=> q x y*S y)]
  simp only [← vz]
  ring
lemma kV (m:u0 V → vb) (b:vb) (S:V → vb)
    (hL: ∀ x y,x≠y → aK m x y=b+S x+S y) (hn:2≤uY V) :
    aa m (aq uZ)=b+2*(∑ x,aB uZ x*S x) := by
  have hsum: (∑ x:V, ∑ y:V,aS uZ x y)=1:= by
    simp_rw [cx uZ (by simpa using hn)]
    exact bY uZ (wa.mp (by simpa using (show 0<uY V by omega)))
  have hh:= jW m b S hL (aS uZ) (by intro x; simp [aS]) hsum
  change aa m (fun C=> ∑ x∈C, ∑ y∈C,aS uZ x y) =_
  rw [hh]
  simp_rw [eM uZ _ _,cx uZ (by simpa using hn)]
  simp only [vi]
  congr 1
  apply vc wF
  intro x _
  ring
end WeakPinned.aC
namespace WeakPinned
open aC a2
variable {V:Type u6} {I:Type u7} [vd V] [vd I] [vh V]
variable {G:ct.Fibers V I} {θ γ c η:vb}
lemma PreparedGraph.nQ (h:PreparedGraph V I G θ γ c η) (hη:η<θ) (hη0:0≤η)
    (m:u0 V → vb) (b:vb) (S:V → vb) (hS: ∀ x,0≤S x)
    (hL: ∀ x y,x≠y → aK m x y=b+S x+S y) :
    aa m (aq uZ) -
      (2-2*((θ-η)/(θ+η/8)))*(∑ x,aB uZ x*S x) ≤aa m G.jT:= by
  change _≤aa m (fun C=> ∑ x∈C, ∑ y∈C,G.aV x y)
  rw [jW m b S hL G.aV G.iK (G.m1 (h.cY hη)),
    kV m b S hL h.c9]
  have hh:= ve (s:=uZ) (fun x _=>
    vu (h.tq hη hη0 x) (hS x))
  have he: (∑ x:V,2*((θ-η)/(θ+η/8))*aB uZ x*S x)=
      (2*((θ-η)/(θ+η/8)))*(∑ x:V,aB uZ x*S x) := by
    simp only [vi,w1]
  rw [he] at hh
  linarith
lemma PreparedGraph.sk (h:PreparedGraph V I G θ γ c η) (hη:η<θ) (hη0:0≤η)
    (m:u0 V → vb) (hm: ∀ C,0≤ m C) (b:vb) (S:V → vb) (hS: ∀ x,0≤S x)
    (hL: ∀ x y,x≠y → aK m x y=b+S x+S y) :
    (θ/(θ-η))*aa m (fun C=> if (C.card:vb)≤(uY V:vb)^(1-c)
      then aq uZ C else 0) ≤
      aa m (dw G.ak (fun e=> aB (G.ah e)) G.aw (1/vj (uY V:vb))) +
      ((θ+η)/(θ-η)-1)*aa m (aq uZ) +
      (2-2*((θ-η)/(θ+η/8)))*(∑ x,aB uZ x*S x) := by
  have hlo:= h.nQ hη hη0 m b S hS hL
  have hne: ∀ e, (G.ah e).Nonempty:= by
    intro e
    have hn: (0:vb)<uY V:= by exact_mod_cast (show 0<uY V by have:= h.c9; omega)
    exact wa.mp (by exact_mod_cast ((wJ hn γ).trans (h.oX e)))
  have hpoint (C:u0 V) :G.jT C≤
      dw G.ak (fun e=> aB (G.ah e)) G.aw (1/vj (uY V:vb)) C+
      ((θ+η)/(θ-η))*aq uZ C -
      (θ/(θ-η))*(if (C.card:vb)≤(uY V:vb)^(1-c) then aq uZ C else 0) := by
    rw [G.td hne (1/vj (uY V:vb)) C]
    by_cases hC: (C.card:vb)≤(uY V:vb)^(1-c)
    · rw [wH hC]
      have hh:= h.pl hη hη0 C hC
      have he: (θ+η)/(θ-η)-θ/(θ-η)=η/(θ-η) := by ring
      calc
        _≤dw G.ak (fun e=> aB (G.ah e)) G.aw (1/vj (uY V:vb)) C+ (η/(θ-η))*aq uZ C:= CX hh _
        _=_:= by rw [← he]; ring
    · simp only [wW hC,v9,y1]
      exact CX (h.s5 hη hη0 C) _
  have hint:= ve (s:=uZ) (fun C _=> va (hpoint C) (hm C))
  change aa m G.jT≤_ at hint
  simp only [yD,wB,vy,vg] at hint
  have hcomm (a:vb) (f:u0 V → vb) : (∑ C,m C*(a*f C))=a*aa m f:= by
    simp only [aa,vi]
    exact vc wF (fun C _=> by ring)
  simp only [hcomm] at hint
  change aa m G.jT≤aa m _+_ - _ at hint
  nlinarith
end WeakPinned
namespace WeakPinned
open aC a2 bA
variable {V:Type u8} {I:Type u9} [vd V] [vd I] [vh V]
variable {G:ct.Fibers V I} {θ γ c η:vb}
variable {K:Type u10} [xF K] [vD K]
variable (ab ad:V → K) (ai:vf ab) (aj:vf ad)
def aO:vb:= aa (a0 ab ad ai aj) (aq uZ)
def aI:vb:= ∑ x,aB uZ x*bM ab ad ai aj x
def dx (c:vb) :vb:= aa (a0 ab ad ai aj)
  (fun C=> if (C.card:vb) ≤ (uY V:vb)^(1-c) then aq uZ C else 0)
lemma b5:0≤aO ab ad ai aj:= by
  exact vp (fun C _=> vk (bk ab ad ai aj C) (bR _ _))
lemma bw:0≤aI ab ad ai aj:= by
  apply vp
  intro x _
  apply vk _ (eS ab ad ai aj x)
  simp only [aB,vG,xc]
  positivity
lemma fQ (c:vb) :0≤dx ab ad ai aj c:= by
  apply vp
  intro C _
  apply vk (bk ab ad ai aj C)
  dsimp only
  split_ifs
  · exact bR _ _
  · exact Al _
lemma PreparedGraph.kk (h:PreparedGraph V I G θ γ c η) (hη:η < θ)
    (t:I → K) (ht: ∀ e y,y∈G.ah e → (ab (G.aw e)-ab y)*(ad (G.aw e)-ad y)=t e)
    (τ lam H:vb) (hlam:0≤lam) (hlam2:lam≤1/2)
    (hτ:0 < τ) (hτ1:τ≤1) (hτn:2≤τ*(uY V:vb)) (hH:0≤H) :
    aa (a0 ab ad ai aj) (dw G.ak (fun e=> aB (G.ah e)) G.aw lam) ≤
      (2*lam/τ^2+2*lam/(θ-η))*aO ab ad ai aj+
      (2*τ/(θ-η))*aI ab ad ai aj+4*lam*H+32*vB (-H/2) := by
  have hne: ∀ e, (G.ah e).Nonempty:= by
    intro e
    have hn: (0:vb)<uY V:= by exact_mod_cast (show 0<uY V by have:= h.c9; omega)
    exact wa.mp (by exact_mod_cast ((wJ hn γ).trans (h.oX e)))
  have hp: ∀ e y,0≤aB (G.ah e) y:= by intro e y; unfold aB; split_ifs <;> positivity
  have hx: ∀ e,aB (G.ah e) (G.aw e)=0:= by intro e; simp [aB,G.fm]
  have ht': ∀ e y,aB (G.ah e) y≠0 → (ab (G.aw e)-ab y)*(ad (G.aw e)-ad y)=t e:= by
    intro e y hy
    apply ht e y
    by_contra hn
    exact hy (by simp [aB,hn])
  have hdom: ∀ a b,a≠b → a2.aV G.ak (fun e=> aB (G.ah e)) G.aw a b≤
      (1/(θ-η))/((uY V:vb)*((uY V:vb)-1)) := by
    intro a b hab
    have hh:= h.lM hη a b
    simpa [a2.aV,G.gC,aS,hab,w6,w1,xn,mul_left_comm] using hh
  have hh:= k2 ab ad ai aj h.c9 G.ak (fun e=> aB (G.ah e)) G.aw t
    G.aX (G.bJ (h.cY hη)) hp (fun e=> bY _ (hne e)) hx ht'
    (1/(θ-η)) τ lam H (by positivity) hlam hlam2 hτ hτ1 hτn hH hdom
  have he: (∑ x:V,bM ab ad ai aj x)/(uY V:vb) =aI ab ad ai aj:= by
    simp only [aI,aB,vG,xc,vK,w2]
    exact vc wF (fun x _=> by ring)
  have ha:2*(1/(θ-η))*τ/(uY V:vb)*(∑ x,bM ab ad ai aj x) =
      (2*τ/(θ-η))*aI ab ad ai aj:= by rw [← he]; ring
  rw [ha] at hh
  convert hh using 1; unfold aO; ring
lemma PreparedGraph.j0 (h:PreparedGraph V I G θ γ c η) (hη:η < θ) (hη0:0≤η)
    (t:I → K) (ht: ∀ e y,y∈G.ah e → (ab (G.aw e)-ab y)*(ad (G.aw e)-ad y)=t e)
    (τ H:vb) (hlam:0≤1/vj (uY V:vb)) (hlam2:1/vj (uY V:vb) ≤1/2)
    (hτ:0 < τ) (hτ1:τ≤1) (hτn:2≤τ*(uY V:vb)) (hH:0≤H) :
    dx ab ad ai aj c≤
      (2*(1/vj (uY V:vb))/τ^2+2*(1/vj (uY V:vb))/(θ-η)+((θ+η)/(θ-η)-1))*aO ab ad ai aj+
      (2*τ/(θ-η)+(2-2*((θ-η)/(θ+η/8))))*aI ab ad ai aj+
      4*(1/vj (uY V:vb))*H+32*vB (-H/2) := by
  have hs:= h.sk hη hη0 (a0 ab ad ai aj) (bk ab ad ai aj)
    (gg ab ad ai aj) (bM ab ad ai aj) (eS ab ad ai aj)
    (eZ ab ad ai aj h.c9)
  have htS:= h.kk ab ad ai aj hη t ht τ (1/vj (uY V:vb)) H hlam hlam2 hτ hτ1 hτn hH
  have hf:1≤θ/(θ-η) := (one_le_div (yY.mpr hη)).mpr (by linarith)
  have he:= vu hf (fQ ab ad ai aj c)
  change (θ/(θ-η))*dx ab ad ai aj c≤_ at hs
  change _≤_+ ((θ+η)/(θ-η)-1)*aO ab ad ai aj+
    (2-2*((θ-η)/(θ+η/8)))*aI ab ad ai aj at hs
  nlinarith
end WeakPinned
namespace WeakPinned.aC
variable {P:Type u11} {I:Type u12} [vd P] [vh P] [vd I]
lemma bz (w:I → vb) (B:I → u0 P) (T:vb)
    (hw: ∀ i,0≤w i) (C:u0 P) :0≤ar w B T C:= by
  unfold ar
  split_ifs
  · exact vp (fun i _=> vk (hw i) (yw _))
  · apply vk (by norm_num)
    apply vp
    intro i _
    apply vk (hw i)
    split_ifs <;> positivity
lemma gd {n k:vb} (hn:2≤n) (hnk:n≤k) :
    1/(k-1) ≤2/n:= by
  apply (yj (by linarith:0<k-1) (by linarith:0<n)).mpr
  nlinarith
end WeakPinned.aC
namespace WeakPinned
open Filter aC bA
variable {V:ℕ → Type u13} {I:ℕ → Type u14} {K:ℕ → Type u15} [∀ j,vd (V j)] [∀ j,vd (I j)] [∀ j,vh (V j)]
  [∀ j,xF (K j)] [∀ j,vD (K j)]
variable (ab ad: ∀ j,V j → K j) (ai: ∀ j,vf (ab j)) (aj: ∀ j,vf (ad j))
theorem fE (w: ∀ j,I j → vb) (B: ∀ j,I j → u0 (V j))
    (γ c js:vb) (hγ:0<γ) (hγ1:γ<1) (hcγ:c<γ) (_hc1:c<1) (hM:0≤js)
    (hn:vo (fun j=> (uY (V j):vb)) vw vw)
    (hw: ∀ j i,0≤w j i) (hW: ∀ j, (∑ i,w j i)≤1)
    (hsize: ∀ᶠ j in vw, ∀ i, (uY (V j):vb)^γ≤ ((B j i).card:vb))
    (hdom: ∀ᶠ j in vw, ∀ x, (∑ i,w j i*aB (B j i) x)≤js*aB uZ x)
    (hsmall:vo (fun j=> dx (ab j) (ad j) (ai j) (aj j) c/
      (aO (ab j) (ad j) (ai j) (aj j)+aI (ab j) (ad j) (ai j) (aj j)+1)) vw (𝓝 0)) :
    vo (fun j=> aa (a0 (ab j) (ad j) (ai j) (aj j))
      (ar (w j) (B j) ((uY (V j):vb)^(1-c))) /
      (aO (ab j) (ad j) (ai j) (aj j)+aI (ab j) (ad j) (ai j) (aj j)+1)) vw (𝓝 0) := by
  let n:= fun j=> (uY (V j):vb)
  let U:= fun j=> aO (ab j) (ad j) (ai j) (aj j)
  let A:= fun j=> aI (ab j) (ad j) (ai j) (aj j)
  let D:= fun j=> dx (ab j) (ad j) (ai j) (aj j) c
  have hU (j) :0≤U j:= b5 _ _ _ _
  have hA (j) :0≤A j:= bw _ _ _ _
  have hden (j) :0<U j+A j+1:= by linarith [hU j,hA j]
  have hNγ:vo (fun j=> n j^γ) vw vw:= (ye hγ).comp hn
  have hcT:vo (fun j=> n j^(c-γ)) vw (𝓝 0) :=
    by
    have h:= (yS (by linarith:0<γ-c)).comp hn
    convert h using 1; funext j; congr 1; ring
  have hlim:vo (fun j=> 4*(js+1)*n j^(c-γ)+4*js*(D j/(U j+A j+1))) vw (𝓝 0) := by
    convert (hcT.const_mul (4*(js+1))).add (hsmall.const_mul (4*js)) using 1; simp
  apply squeeze_zero' _ _ hlim
  · exact vr fun j=> wZ
      (vp fun C _=> vk (bk _ _ _ _ C)
        (bz _ _ _ (hw j) C)) (hden j).le
  · filter_upwards [hn.eventually (v5 (2:vb)),
      hNγ.eventually (v5 (2:vb)),hsize,hdom] with j hjn hjγ hjs hjd
    have hnpos:0<n j:= by linarith
    have hnγpos:0<n j^γ:= wJ hnpos _
    have hnP:2≤uY (V j) := by exact_mod_cast hjn
    have hbs: ∀ i,2≤(B j i).card:= fun i=> by exact_mod_cast (hjγ.trans (hjs i))
    have hbn:n j^γ≤n j:= by
      simpa only [xZ] using wi (show 1≤n j by linarith) hγ1.le
    have hk: ∀ i,1/(((B j i).card:vb)-1)≤2/(n j^γ) := fun i=> gd hjγ (hjs i)
    have hnerr:1/(n j-1)≤2/(n j^γ) := gd hjγ hbn
    have hT:1≤n j^(1-c) := A1 (by linarith) (by linarith)
    have hτ:0<n j^(-c) := wJ hnpos _
    have hscale:n j^(-c)*n j≤n j^(1-c) := by
      calc
        _=n j^(-c)*n j^(1:vb) := by rw [xZ]
        _=n j^((-c)+1) := (zC hnpos _ _).symm
        _=n j^(1-c) := by congr 1;ring
        _≤n j^(1-c) := xP
    have hv:= na (ab j) (ad j) (ai j) (aj j) hnP (w j) (B j)
      (n j^(1-c)) js (2/(n j^γ)) (n j^(-c)) (hw j) (hW j) hT hM
      (by positivity) hτ hscale hbs hk hnerr hjd
    have he:2*(2/(n j^γ))*(js+1)/(n j^(-c))=4*(js+1)*n j^(c-γ) := by
      rw [Real.rpow_sub hnpos,Real.rpow_neg hnpos.le]
      field_simp
      ring
    rw [he] at hv
    change _≤4*(js+1)*n j^(c-γ)*U j+4*js*D j at hv
    have hratio:U j/(U j+A j+1)≤1:= (Cz (hden j)).mpr (by linarith [hA j])
    have hcoeff:0≤4*(js+1)*n j^(c-γ) := by positivity
    calc
      _≤ (4*(js+1)*n j^(c-γ)*U j+4*js*D j)/(U j+A j+1) := vV hv (hden j).le
      _= (4*(js+1)*n j^(c-γ))*(U j/(U j+A j+1))+4*js*(D j/(U j+A j+1)) := by ring
      _≤_:= by nlinarith [va hratio hcoeff]
end WeakPinned
section
open Filter
end
end
end
end
end
end
end
end
end
end
-- OverlapRates
section
universe u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
section
section
open NumberField
section
open MeasureTheory
section
open MeasureTheory
open scoped ENNReal
section
open MeasureTheory NumberField
section
open MeasureTheory
section
open Filter
section
section
open Filter
namespace WeakPinned
theorem oz (n η U A D:ℕ → vb) (θ:vb) (hθ:0 < θ)
    (hn:vo n vw vw) (hη:vo η vw (𝓝 0))
    (hη0: ∀ j,0≤η j) (hU: ∀ j,0≤U j) (hA: ∀ j,0≤A j) (hD: ∀ j,0≤D j)
    (hbound: ∀ τ H:vb,0 < τ → τ≤1 → 0≤H → ∀ᶠ j in vw,
      D j≤ (2*(1/vj (n j))/τ^2+2*(1/vj (n j))/(θ-η j)+((θ+η j)/(θ-η j)-1))*U j+
        (2*τ/(θ-η j)+(2-2*((θ-η j)/(θ+η j/8))))*A j+
        4*(1/vj (n j))*H+32*vB (-H/2)) :
    vo (fun j=> D j/(U j+A j+1)) vw (𝓝 0) := by
  have hlamT:vo (fun j=> 1/vj (n j)) vw (𝓝 0) :=
    vY.div_atTop (yN.comp hn)
  apply BC.mpr
  constructor
  · intro a ha
    exact vr fun j=> ha.trans_le (wZ (hD j) (by linarith [hU j,hA j]))
  · intro ε hε
    let τ:= Bo 1 (ε*θ/16)
    have hτ:0 < τ:= CA (by norm_num) (by positivity)
    have hτ1:τ≤1:= yp _ _
    have hτb:2*τ/θ≤ε/8:= by
      apply (v3 hθ).mpr
      have:= zS (1:vb) (ε*θ/16)
      dsimp [τ] at ⊢
      linarith
    have htExp:vo (fun H:vb=> 32*vB (-H/2)) vw (𝓝 0) := by
      have hd:vo (fun H:vb=> H/2) vw vw:= by
        simpa only [w6,xn,id_eq,wM] using
          (tendsto_const_mul_atTop_of_pos (by norm_num: (0:ℝ)<1/2)).mpr tendsto_id
      simpa only [wr,neg_div,v9] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp hd).const_mul 32
    obtain ⟨H,hH,uU⟩ := (v5 (0:vb) |>.and (htExp.eventually (xp (show (0:vb)<ε/8 by linarith)))).exists
    let a:= fun j=> 2*(1/vj (n j))/τ^2+2*(1/vj (n j))/(θ-η j)+((θ+η j)/(θ-η j)-1)
    let b:= fun j=> 2*τ/(θ-η j)+(2-2*((θ-η j)/(θ+η j/8)))
    let e:= fun j=> 4*(1/vj (n j))*H+32*vB (-H/2)
    have hθm:vo (fun j=> θ-η j) vw (𝓝 θ) := by
      simpa using (vY (x:=θ)).sub hη
    have hθp:vo (fun j=> θ+η j) vw (𝓝 θ) := by
      simpa using (vY (x:=θ)).add hη
    have hθp8:vo (fun j=> θ+η j/8) vw (𝓝 θ) := by
      simpa using (vY (x:=θ)).add (hη.div_const 8)
    have ha:vo a vw (𝓝 0) := by
      have ha1:vo (fun j=> 2*(1/vj (n j))/τ^2) vw (𝓝 0) := by
        simpa using (hlamT.const_mul 2).div_const (τ^2)
      have ha2:vo (fun j=> 2*(1/vj (n j))/(θ-η j)) vw (𝓝 0) := by
        convert (hlamT.const_mul 2).div hθm hθ.ne' using 1
        · funext j; rfl
        · simp
      have ha3:vo (fun j=> (θ+η j)/(θ-η j)-1) vw (𝓝 0) := by
        simpa [hθ.ne',AF] using (hθp.div hθm hθ.ne').sub (vY (x:=1))
      simpa [a] using (ha1.add ha2).add ha3
    have hb:vo b vw (𝓝 (2*τ/θ)) := by
      have hb1:= (vY (x:=2*τ)).div hθm hθ.ne'
      have hb2:vo (fun j=> 2-2*((θ-η j)/(θ+η j/8))) vw (𝓝 0) := by
        simpa [hθ.ne',AF] using (vY (x:= (2:vb))).sub ((hθm.div hθp8 hθ.ne').const_mul 2)
      simpa [b,AF] using hb1.add hb2
    have he:vo e vw (𝓝 (32*vB (-H/2))) := by
      simpa [e] using ((hlamT.const_mul 4).mul_const H).add (vY (x:=32*vB (-H/2)))
    have hlt:2*τ/θ+32*vB (-H/2)<ε:= by linarith
    have hsum:= (ha.add hb |>.add he).eventually (xp (by simpa using hlt))
    filter_upwards [hbound τ H hτ hτ1 hH,hsum,hη.eventually (xp hθ),
      (yN.comp hn).eventually (xB (0:vb))] with j hj hjlt hjη hjlog
    have ha0:0≤a j:= by
      have hr:1≤ (θ+η j)/(θ-η j) := (one_le_div (yY.mpr hjη)).mpr (by linarith [hη0 j])
      dsimp [a]
      positivity
    have hb0:0≤b j:= by
      have hr: (θ-η j)/(θ+η j/8) ≤1:= (Cz (by linarith [hη0 j] :0<θ+η j/8)).mpr (by linarith [hη0 j])
      have hr0:0≤2-2*((θ-η j)/(θ+η j/8)) := by linarith
      dsimp [b]
      positivity
    have he0:0≤e j:= by dsimp [e]; positivity
    have hden:0 < U j+A j+1:= by linarith [hU j,hA j]
    have hupper:D j≤ (a j+b j+e j)*(U j+A j+1) := by
      have hj':D j≤a j*U j+b j*A j+e j:= by
        simpa only [a,b,e,add_assoc] using hj
      nlinarith only [hj',hU j,hA j,ha0,hb0,he0,vk ha0 (hA j),vk hb0 (hU j),vk he0 (hU j),vk he0 (hA j)]
    exact (v3 hden).mpr hupper |>.trans_lt hjlt
end WeakPinned
namespace WeakPinned
open Filter
open bA
variable (V:ℕ → Type u1) (I:ℕ → Type u2) (K:ℕ → Type u3) [∀ j,vd (V j)] [∀ j,vd (I j)] [∀ j,vh (V j)]
  [∀ j,xF (K j)] [∀ j,vD (K j)]
variable (G: ∀ j,ct.Fibers (V j) (I j)) (θ γ c:vb) (η:ℕ → vb)
  (ab ad: ∀ j,V j → K j) (ai: ∀ j,vf (ab j)) (aj: ∀ j,vf (ad j))
theorem gY (hθ:0<θ)
    (hn:vo (fun j=> (uY (V j) :vb)) vw vw)
    (hη:vo η vw (𝓝 0)) (hη0: ∀ j,0≤η j)
    (hG: ∀ j,PreparedGraph (V j) (I j) (G j) θ γ c (η j))
    (t: ∀ j,I j → K j)
    (ht: ∀ j e y,y∈ (G j).ah e →
      (ab j ((G j).aw e)-ab j y)*(ad j ((G j).aw e)-ad j y)=t j e) :
    vo (fun j=> dx (ab j) (ad j) (ai j) (aj j) c/
      (aO (ab j) (ad j) (ai j) (aj j)+aI (ab j) (ad j) (ai j) (aj j)+1))
      vw (𝓝 0) := by
  apply oz (fun j=> (uY (V j):vb)) η _ _ _ θ hθ hn hη hη0
    (fun j=> b5 _ _ _ _) (fun j=> bw _ _ _ _)
    (fun j=> fQ _ _ _ _ c)
  intro τ H hτ hτ1 hH
  filter_upwards [hη.eventually (xp hθ),
    (yN.comp hn).eventually (v5 (2:vb)),
    hn.eventually (v5 (2/τ))] with j hjη hjlog hjn
  have hlog:0≤1/vj (uY (V j):vb) := by positivity
  have hlog2:1/vj (uY (V j):vb) ≤1/2:= by
    exact BB (by norm_num) hjlog
  have hτn:2≤τ*(uY (V j):vb) := by
    have:= (v3 hτ).mp hjn
    nlinarith
  exact (hG j).j0 (ab j) (ad j) (ai j) (aj j) hjη (hη0 j)
    (t j) (ht j) τ H hlog hlog2 hτ hτ1 hτn hH
end WeakPinned
namespace WeakPinned.ct.Fibers
open aC
variable {V:Type u4} {I:Type u5} [vd V] [vd I] [vh V]
variable (G:Fibers V I)
def aJ (T:vb) (y:V) :vb:= if T≤((G.cq y).card:vb) then G.aH y else 0
def aL (T:vb) (y:V) :u0 V:= if T≤((G.cq y).card:vb) then G.cq y else uZ
omit [vd I] in
lemma df (T:vb) (y:V) :0≤G.aJ T y:= by
  unfold aJ aH aD
  split_ifs <;> positivity
omit [vd I] in
lemma pg (T:vb) (y:V) :G.aJ T y≤G.aH y:= by
  unfold aJ
  split_ifs
  · exact xP
  · unfold aH aD; positivity
omit [vd I] in
lemma f1 (T:vb) (hG:0<G.aD) : (∑ y,G.aJ T y)≤1:= by
  rw [← G.jm hG]
  exact ve (fun y _=> G.pg T y)
omit [vd I] in
lemma fo (T:vb) (hT:T≤uY V) (y:V) :T≤((G.aL T y).card:vb) := by
  unfold aL
  split_ifs with h
  · exact h
  · simpa using hT
omit [vd I] in
lemma iB (T M:vb) (hdom: ∀ x y,G.aV x y≤M*aS uZ x y)
    (hn:2≤uY V) (x:V) :
    (∑ y,G.aJ T y*aB (G.aL T y) x)≤M*aB uZ x:= by
  refine Ad (ve (fun y _=> ?_)) (G.nl M hdom hn x)
  unfold aJ aL
  split_ifs
  · exact xP
  · simp only [wS]
    unfold aH aD aB
    split_ifs <;> positivity
end WeakPinned.ct.Fibers
namespace WeakPinned
open Filter aC bA
variable {V:ℕ → Type u6} {I:ℕ → Type u7} {K:ℕ → Type u8} [∀ j,vd (V j)] [∀ j,vd (I j)] [∀ j,vh (V j)]
  [∀ j,xF (K j)] [∀ j,vD (K j)]
variable (G: ∀ j,ct.Fibers (V j) (I j)) (θ γ c:vb) (η:ℕ → vb)
  (ab ad: ∀ j,V j → K j) (ai: ∀ j,vf (ab j)) (aj: ∀ j,vf (ad j))
lemma PreparedGraph.f2 {V:Type u9} {I:Type u10} [vd V] [vd I] [vh V]
    {G:ct.Fibers V I} {θ γ c η:vb} (h:PreparedGraph V I G θ γ c η) (hθ:0<θ)
    (hη:η≤θ/2) (x y:V) :G.aV x y≤(2/θ)*aS uZ x y:= by
  have hh:η<θ:= by linarith
  refine (h.lM hh x y).trans (vu ?_ (by
    unfold aS
    split_ifs
    · have hn: (2:vb)≤uY V:= by exact_mod_cast h.c9
      simp only [vK]
      exact wZ (by norm_num) (vk (by positivity) (by linarith))
    · exact xP))
  apply (yj (by linarith:0<θ-η) hθ).mpr
  linarith
def eL (j:ℕ) :vb:= aa (a0 (ab j) (ad j) (ai j) (aj j))
  (ar (G j).ak (G j).ah ((uY (V j):vb)^(1-c)))
def ky (j:ℕ) :vb:= aa (a0 (ab j) (ad j) (ai j) (aj j))
  (ar ((G j).aJ ((uY (V j):vb)^γ))
    ((G j).aL ((uY (V j):vb)^γ)) ((uY (V j):vb)^(1-c)))
theorem du (hθ:0<θ) (hγ:0<γ) (hγ1:γ<1) (hcγ:c<γ)
    (hn:vo (fun j=> (uY (V j):vb)) vw vw)
    (hη:vo η vw (𝓝 0)) (hη0: ∀ j,0≤η j) (hηb: ∀ j,η j≤θ/2)
    (hG: ∀ j,PreparedGraph (V j) (I j) (G j) θ γ c (η j))
    (t: ∀ j,I j → K j) (ht: ∀ j e y,y∈ (G j).ah e →
      (ab j ((G j).aw e)-ab j y)*(ad j ((G j).aw e)-ad j y)=t j e) :
    vo (fun j=> eL G c ab ad ai aj j/
      (aO (ab j) (ad j) (ai j) (aj j)+aI (ab j) (ad j) (ai j) (aj j)+1)) vw (𝓝 0) ∧
    vo (fun j=> ky G γ c ab ad ai aj j/
      (aO (ab j) (ad j) (ai j) (aj j)+aI (ab j) (ad j) (ai j) (aj j)+1)) vw (𝓝 0) := by
  have hsmall:= gY V I K G θ γ c η ab ad ai aj hθ hn hη hη0 hG t ht
  have hηlt (j) :η j<θ:= by linarith [hηb j]
  have hpos (j) :0<(G j).aD:= (hG j).cY (hηlt j)
  have hdom (j x y) := (hG j).f2 hθ (hηb j) x y
  constructor
  · exact fE ab ad ai aj (fun j=> (G j).ak) (fun j=> (G j).ah)
      γ c (2/θ) hγ hγ1 hcγ (hcγ.trans hγ1) (by positivity) hn
      (fun j=> (G j).aX) (fun j=> (G j).bJ (hpos j) |>.le)
      (vr fun j e=> (hG j).oX e |>.le)
      (vr fun j x=> (G j).fj _ (hdom j) (hG j).c9 x) hsmall
  · apply fE ab ad ai aj
      (fun j=> (G j).aJ ((uY (V j):vb)^γ))
      (fun j=> (G j).aL ((uY (V j):vb)^γ)) γ c (2/θ)
      hγ hγ1 hcγ (hcγ.trans hγ1) (by positivity) hn
      (fun j y=> (G j).df _ y)
      (fun j=> (G j).f1 _ (hpos j)) _ _ hsmall
    · apply vr
      intro j y
      apply (G j).fo
      have hn1: (1:vb)≤uY (V j) := by exact_mod_cast (by have:= (hG j).c9; omega:1≤Fintype.card (V j))
      simpa only [xZ] using wi hn1 hγ1.le
    · exact vr fun j x=> (G j).iB _ _ (hdom j) (hG j).c9 x
end WeakPinned
end
end
end
end
end
end
end
end
end
end
-- MinPotentials
section
universe u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
section
section
open NumberField
section
open MeasureTheory
section
open MeasureTheory
open scoped ENNReal
section
open MeasureTheory NumberField
section
open MeasureTheory
section
open Filter
section
section
open Filter
namespace WeakPinned.aC
variable {P:Type u1} {I:Type u2} [vd P] [vh P] [vd I]
lemma nZ (w:I → vb) (B:I → u0 P) (T M κ:vb)
    (hw: ∀ i,0≤w i) (hW: (∑ i,w i)≤1) (hT:1≤T) (hκ:0≤κ)
    (hk: ∀ i,2/((B i).card:vb)≤κ)
    (hdom: ∀ x, (∑ i,w i*aB (B i) x)≤M*aB uZ x) (C:u0 P) :
    (∑ i,w i*(af (B i) C)^2) ≤
      2*ar w B T C+4*aq uZ C+κ*M*af uZ C:= by
  have hmean:= ie w B C M hdom
  have hm:0≤M*af uZ C:= (vp (fun i _=> vk (hw i) (bf _ _))).trans hmean
  unfold ar
  split_ifs with hlarge
  · have hmC:2≤C.card:= by have: (1:vb)<C.card:= hT.trans_lt hlarge; exact_mod_cast this
    have hcomp:= (cu C hmC).1
    have hb: (∑ i,w i*(af uZ C)^2) ≤ (af uZ C)^2:= by
      rw [← vz]
      nlinarith [yw (af uZ C)]
    have hh: (∑ i,w i*(af (B i) C)^2) ≤
        2*(∑ i,w i*(af (B i) C-af uZ C)^2) +
        2*(∑ i,w i*(af uZ C)^2) := by
      simp only [vi,← vg]
      apply ve
      intro i _
      have h:= va (show (af (B i) C)^2≤
        2*(af (B i) C-af uZ C)^2+2*(af uZ C)^2 by
          nlinarith [yw (af (B i) C-2*af uZ C)]) (hw i)
      nlinarith
    nlinarith [vk hκ hm]
  · have hh: (∑ i,w i*(af (B i) C)^2) ≤
        (∑ i,w i*(if 2/((B i).card:vb)≤af (B i) C then (af (B i) C)^2 else 0)) +
        κ*(∑ i,w i*af (B i) C) := by
      simp only [vi,← vg]
      apply ve
      intro i _
      split_ifs with hi
      · nlinarith [vk hκ (vk (hw i) (bf (B i) C))]
      · have hp:af (B i) C≤κ:= (xm (wn hi)).trans (hk i)
        have h:= va hp (vk (hw i) (bf (B i) C))
        nlinarith
    have hκmean:= va hmean hκ
    nlinarith [bR uZ C]
lemma p8 {w:I → vb} {B:I → u0 P} (src:I → P) (T δ:vb)
    (hw: ∀ i,0≤w i) (hδ:0<δ) (hk: ∀ i,2/((B i).card:vb)≤2*δ)
    (C:u0 P) (hC:af uZ C≤δ) :
    (∑ i,w i*(if src i∈C then af (B i) C else 0)) ≤
      (∑ i,w i*(if src i∈C ∧ af (B i) C<2*δ then af (B i) C else 0)) +
      (2/δ)*ar w B T C:= by
  let err:= fun i=> if T<C.card then (af (B i) C-af uZ C)^2
    else (1/2)*(if 2/((B i).card:vb)≤af (B i) C then (af (B i) C)^2 else 0)
  have he:ar w B T C=∑ i,w i*err i:= by
    unfold ar err
    split_ifs <;> simp only [vi]
    apply vc wF
    intro i _
    ring
  have hnon (i) :0≤err i:= by dsimp [err]; split_ifs <;> positivity
  have hpoint (i) : (if src i∈C then af (B i) C else 0) ≤
      (if src i∈C ∧ af (B i) C<2*δ then af (B i) C else 0)+(2/δ)*err i:= by
    by_cases hs:src i∈C
    · by_cases hsmall:af (B i) C<2*δ
      · simp only [hs,hsmall,wX,xc]
        exact wy (vk (by positivity) (hnon i))
      · have hp2:2*δ≤af (B i) C:= w7 hsmall
        simp only [hs,hsmall,wX,xc,yg,xX]
        rw [show (2/δ)*err i=2*err i/δ by ring]
        apply (wq hδ).mpr
        dsimp [err]
        split_ifs with hl hp
        · have hd:δ≤af (B i) C-af uZ C:= by linarith
          have hp:= bf (B i) C
          nlinarith [vk (by linarith:0≤af (B i) C-2*af Finset.univ C)
            (by linarith:0≤af (B i) C-af Finset.univ C),
            vk hp (yd.mpr hd)]
        · nlinarith [vk (bf (B i) C)
            (by linarith:0≤af (B i) C-δ)]
        · exact Au (hp ((hk i).trans hp2))
    · simp only [hs,false_and,yg,xX]
      exact vk (by positivity) (hnon i)
  rw [he,vi,← vg]
  apply ve
  intro i _
  have hh:= va (hpoint i) (hw i)
  convert hh using 1; ring
end WeakPinned.aC
namespace WeakPinned.az.ap
open MeasureTheory
variable {P:Type u3} [vd P] [vh P] (d:ap P)
lemma fW (r:vb) (x:P) :
    x∈d.fJ r ↔ uY P < 2*(d.bq r x).card:= by
  constructor
  · intro hx
    obtain ⟨C,hC,hx⟩ := xJ.mp hx
    have hc:= (d.dh r C).mp hC
    simpa only [d.cL hc.1 hx] using hc.2
  · intro hx
    have hc:d.bq r x∈d.bo r:= (d.dh r _).mpr ⟨d.c2 _ _,hx⟩
    rw [d.g1 hc]
    exact d.c0 r x
lemma pT (r:vb) (x:P) :
    x∈d.fJ r ↔ ∃ C:u0 P,uY P < 2*C.card ∧ ∀ y∈C,d.cr r x y:= by
  rw [d.fW]
  constructor
  · intro hc
    exact ⟨d.bq r x,hc,fun y hy=> (d.cl r x y).mp hy⟩
  · rintro ⟨C,hc,hs⟩
    have hsub:C⊆d.bq r x:= fun y hy=> (d.cl r x y).mpr (hs y hy)
    have:= vZ hsub
    omega
lemma rz {r t:vb} (htr:t≤r) {x:P} (hx:x∈d.fJ r) :x∈d.fJ t:= by
  rw [d.fW] at hx ⊢
  have:= vZ (d.iU htr x)
  omega
lemma oc (x:P) :z2 {r:vb | x∈d.fJ r} := by
  simp_rw [d.pT,zt]
  apply yx
  intro C
  simp only [Aa]
  apply Be
  · by_cases h:uY P < 2*C.card <;> simp [h]
  · simp_rw [yO]
    apply yC
    intro y
    apply yC
    intro hy
    by_cases hxy:x=y
    · simp [cr,hxy]
    · simp only [cr,hxy,zi]
      exact Cd Bw zL
lemma r6 (hn:2≤uY P) (x:P) :x∈d.fJ (-d.bF) := by
  rw [d.fW,d.e1 xP,vK]
  omega
lemma mO (hn:2≤uY P) {r:vb} {x:P} (hx:x∈d.fJ r) :r≤d.M:= by
  obtain ⟨C,hC,_⟩ := xJ.mp hx
  exact (d.fK hn r).mp ⟨C,hC⟩
def f6 (x:P) :vb:= sSup {r:vb | x∈d.fJ r}
lemma ks (hn:2≤uY P) (x:P) (r:vb) :
    x∈d.fJ r ↔ r≤d.f6 x:= by
  have hne:BP {t:vb | x∈d.fJ t} := ⟨-d.bF,d.r6 hn x⟩
  have hbd:Bb {t:vb | x∈d.fJ t} := ⟨d.M,fun t ht=> d.mO hn ht⟩
  exact ⟨fun hx=> AH hbd hx,fun hr=> d.rz hr ((d.oc x).csSup_mem hne hbd)⟩
lemma i3 (hn:2≤uY P) (x:P) :d.f6 x≤d.M:=
  d.mO hn ((d.ks hn x _).mpr xP)
lemma gv (hn:2≤uY P) (x:P) :
    (fun r=> d.al r x) = (xg (d.f6 x) d.M).indicator (fun _=> (1:vb)) := by
  funext r
  simp only [al,d.fK hn,d.ks hn,zk,zD,z9]
  congr 1
  exact CO and_comm
lemma kC {a b:vb} (hab:a≤b) :
    (∫ r:vb, (xg a b).indicator (fun _=> (1:vb)) r)=b-a:= by
  rw [x6 xi,xu]
  simp [A8,xQ,wE (yd.mpr hab)]
lemma iA (hn:2≤uY P) (x:P) :d.ao x=d.M-d.f6 x:= by
  unfold ao
  rw [d.gv hn x,kC (d.i3 hn x)]
lemma lR (hn:2≤uY P) (x y:P) :
    (fun r=> d.al r x*d.al r y) =
      (xg (y0 (d.f6 x) (d.f6 y)) d.M).indicator (fun _=> (1:vb)) := by
  funext r
  rw [congrFun (d.gv hn x) r,congrFun (d.gv hn y) r]
  simp only [zD,z9,max_lt_iff]
  split_ifs <;> simp_all
lemma r8 (hn:2≤uY P) (x y:P) :
    Bo (d.ao x) (d.ao y) = ∫ r,d.al r x*d.al r y:= by
  rw [d.lR hn x y,kC (max_le (d.i3 hn x) (d.i3 hn y)),
    d.iA hn x,d.iA hn y]
  exact min_sub_sub_left d.M (d.f6 x) (d.f6 y)
end WeakPinned.az.ap
section
open MeasureTheory
namespace WeakPinned.fh
variable {P:Type u4} [vd P]
def fp (a:vb) :vb → vb:= (xg 0 a).indicator (fun _=> 1)
lemma ia (a:vb) :vA (fp a) := by
  rw [fp,xM xi]
  exact xI (by rw [xQ]; exact wO)
lemma tT (a b:vb) : (fun r=> fp a r*fp b r)=fp (Bo a b) := by
  funext r
  simp only [fp,zD,z9,le_min_iff]
  split_ifs <;> simp_all
lemma r0 (a:vb) (ha:0≤a) : (∫ r,fp a r)=a:= by
  rw [fp,x6 xi]
  simp [xu,A8,xQ,wE ha]
def sT (p a:P → vb) (r:vb) :vb:= ∑ x,p x*fp (a x) r
def ei (p a b:P → vb) :vb:= ∑ x, ∑ y,p x*p y*Bo (a x) (b y)
lemma pp (p a b:P → vb) :
    (fun r=> sT p a r*sT p b r) =fun r=> ∑ x, ∑ y, (p x*p y)*fp (Bo (a x) (b y)) r:= by
  funext r
  simp only [sT]
  rw [vz]
  simp only [vi]
  apply vc wF
  intro x _
  apply vc wF
  intro y _
  rw [← congrFun (tT (a x) (b y)) r]
  ring
lemma cO (p a b:P → vb) :vA (fun r=> sT p a r*sT p b r) := by
  rw [pp]
  exact vv _ fun x _=> vv _ fun y _=>
    (ia _).const_mul _
lemma h9 (p a b:P → vb) (ha: ∀ x,0≤a x) (hb: ∀ x,0≤b x) :
    ei p a b= ∫ r,sT p a r*sT p b r:= by
  rw [pp,vI _ (fun x _=> vv _ fun y _=> (ia _).const_mul _)]
  simp_rw [vI _ (fun y _=> (ia _).const_mul _),vH]
  simp only [r0 _ (BT (ha _) (hb _)),ei]
lemma oV (p a b:P → vb) (ha: ∀ x,0≤a x) (hb: ∀ x,0≤b x) :
    2*ei p a b≤ei p a a+ei p b b:= by
  rw [h9 p a b ha hb,h9 p a a ha ha,h9 p b b hb hb]
  rw [← vH,← v1 (cO p a a) (cO p b b)]
  apply wP ((cO p a b).const_mul 2)
    ((cO p a a).add (cO p b b))
  intro r
  simp only [wG]
  nlinarith [yw (sT p a r-sT p b r)]
lemma sN (a b c d:vb) (ha:0≤a) (hb:0≤b) (hc:0≤c) (hd:0≤d) :
    Bo (a+b) (c+d) ≤Bo a c+Bo a d+Bo b c+Bo b d:= by
  simp only [min_def]
  split_ifs <;> linarith
lemma ts (p a b:P → vb) (hp: ∀ x,0≤p x) (ha: ∀ x,0≤a x) (hb: ∀ x,0≤b x) :
    ei p (a+b) (a+b) ≤2*(ei p a a+ei p b b) := by
  have hh:ei p (a+b) (a+b) ≤ei p a a+ei p a b+ei p b a+ei p b b:= by
    unfold ei
    simp only [← vg]
    apply ve
    intro x _
    apply ve
    intro y _
    have h:= va (sN (a x) (b x) (a y) (b y) (ha x) (hb x) (ha y) (hb y))
      (vk (hp x) (hp y))
    simpa only [wG,wB] using h
  nlinarith [oV p a b ha hb,oV p b a hb ha]
end WeakPinned.fh
namespace WeakPinned.az.ap
open MeasureTheory
variable {P:Type u5} [vd P] [vh P]
variable (d:ap P)
def bE (p:P → vb) (r:vb) :vb:= ∑ x,p x*d.al r x
lemma dK (hn:2≤uY P) (x y:P) :
    vA (fun r=> d.al r x*d.al r y) := by
  rw [d.lR hn x y,xM xi]
  exact xI (by rw [xQ]; exact wO)
lemma jf (p:P → vb) (r:vb) :
    (d.bE p r)^2= ∑ x, ∑ y,p x*p y*(d.al r x*d.al r y) := by
  unfold bE
  rw [pow_two,vz]
  simp only [vi]
  apply vc wF
  intro x _
  apply vc wF
  intro y _
  ring
lemma jK (hn:2≤uY P) (p:P → vb) :
    fh.ei p d.ao d.ao= ∫ r, (d.bE p r)^2:= by
  simp only [d.jf]
  rw [vI _ (fun x _=> vv _ fun y _=> (d.dK hn x y).const_mul _)]
  simp_rw [vI _ (fun y _=> (d.dK hn _ y).const_mul _),vH]
  simp only [fh.ei,d.r8 hn]
theorem lg (d':ap P) (hn:2≤uY P)
    (p:P → vb) (hp: ∀ x,0≤p x) :
    (∑ x, ∑ y,p x*p y*Bo (d.ao x+d'.ao x) (d.ao y+d'.ao y)) ≤
      2*((∫ r, (d.bE p r)^2)+(∫ r, (d'.bE p r)^2)) := by
  rw [← d.jK hn p,← d'.jK hn p]
  exact fh.ts p d.ao d'.ao hp d.bS d'.bS
end WeakPinned.az.ap
namespace WeakPinned.az.ap
open MeasureTheory aC
variable {P:Type u6} {I:Type u7} [vd P] [vh P] [vd I]
variable (d:ap P)
lemma pX (B:u0 P) {r:vb} {G:u0 P} (hG:G∈d.bo r) :
    d.bE (aB B) r=af B Gᶜ := by
  have hne: (d.bo r).Nonempty:= ⟨G,hG⟩
  have he (x) :aB B x*d.al r x=if x∈Gᶜ then aB B x else 0:= by
    simp only [al,hne,d.g1 hG,wX]
    by_cases hx:x∈G <;> simp [hx]
  simp only [bE,he,x9,v7,cn]
lemma pY (p:P → vb) {r:vb} (hG: ¬(d.bo r).Nonempty) :d.bE p r=0:= by
  simp [bE,al,hG]
lemma qS (f:u0 P → vb) (hf: ∀ C,0≤f C) (r:vb) :0≤d.cz f r:= by
  rw [d.fd]
  exact vp (fun C _=> vk (by unfold count; positivity) (hf C))
lemma k7 (f:u0 P → vb) (hf: ∀ C,0≤f C) {r:vb} {G:u0 P}
    (hG:G∈d.bo r) :f Gᶜ≤d.cz f r:= by
  have hs:d.bo r={G} := Bd fun C=> by
    simp only [ym]
    exact ⟨fun hC=> d.gU hC hG,fun h=> h ▸ hG⟩
  rw [d.jk,hs,xR]
  exact z0 (vp (fun C _=> by split_ifs <;> simp_all only [Al]))
lemma mV (w:I → vb) (B:I → u0 P) (T M κ:vb)
    (hw: ∀ i,0≤w i) (hW: (∑ i,w i)≤1) (hT:1≤T) (hκ:0≤κ)
    (hk: ∀ i,2/((B i).card:vb)≤κ)
    (hdom: ∀ x, (∑ i,w i*aB (B i) x)≤M*aB uZ x) (r:vb) :
    (∑ i,w i*(d.bE (aB (B i)) r)^2) ≤
      d.cz (fun C=> 2*ar w B T C+4*aq uZ C) r+
      κ*M*d.bE (aB uZ) r:= by
  have hf (C:u0 P) :0≤2*ar w B T C+4*aq uZ C:=
    xz (vk (by norm_num) (bz w B T hw C))
      (vk (by norm_num) (bR _ _))
  by_cases hg: (d.bo r).Nonempty
  · obtain ⟨G,hG⟩ := hg
    simp_rw [d.pX _ hG]
    exact (nZ w B T M κ hw hW hT hκ hk hdom Gᶜ).trans
      (xo (d.k7 _ hf hG) xP)
  · simp only [d.pY _ hg,zero_pow (by norm_num:2≠0),v9,wj,wQ]
    exact d.qS _ hf r
lemma eu (hn:2≤uY P) (p:P → vb) :
    vA (fun r=> (d.bE p r)^2) := by
  simp only [d.jf]
  exact vv _ fun x _=> vv _ fun y _=>
    (d.dK hn x y).const_mul _
lemma mF (hn:2≤uY P) (p:P → vb) :
    (∫ r,d.bE p r)=∑ x,p x*d.ao x:= by
  simp only [bE]
  rw [vI _ (fun x _=> (d.bm hn x).const_mul _)]
  simp only [vH,ao]
theorem fu (hn:2≤uY P)
    (w:I → vb) (B:I → u0 P) (T M κ:vb)
    (hw: ∀ i,0≤w i) (hW: (∑ i,w i)≤1) (hT:1≤T) (hκ:0≤κ)
    (hB: ∀ i,2≤(B i).card) (hk: ∀ i,2/((B i).card:vb)≤κ)
    (hdom: ∀ x, (∑ i,w i*aB (B i) x)≤M*aB uZ x) :
    (∑ i,w i*(∫ r, (d.bE (aB (B i)) r)^2)) ≤
      2*aa d.av (ar w B T) +
      4*aa d.av (aq uZ) +
      κ*M*(∑ x,aB uZ x*d.ao x) := by
  let f:= fun C=> 2*ar w B T C+4*aq uZ C
  have hf: ∀ C,C.card≤1 → f C=0:= by
    intro C hC
    simp [f,eF w B T hT hB C hC,dP uZ C hC]
  have hi₁:vA (fun r=> ∑ i,w i*(d.bE (aB (B i)) r)^2) :=
    vv _ (fun i _=> (d.eu hn _).const_mul _)
  have hi₂:vA (fun r=> d.cz f r) := d.ea hn f hf
  have hi₃:vA (fun r=> κ*M*d.bE (aB uZ) r) :=
    (vv _ (fun x _=> (d.bm hn x).const_mul _)).const_mul _
  have hh:= wP hi₁ (hi₂.add hi₃) (d.mV w B T M κ hw hW hT hκ hk hdom)
  simp only [wG] at hh
  rw [vI _ (fun i _=> (d.eu hn _).const_mul _),
    v1 hi₂ hi₃,vH,d.mF hn _,d.dr hn f hf] at hh
  try simp only [vH] at hh
  have he: (∑ C,d.av C*f C)=
      2*aa d.av (ar w B T)+4*aa d.av (aq uZ) := by
    simp only [aa,f,wB,vg,vi]
    apply congrArg₂ (·+·)
    · apply vc wF; intro C _; ring
    · apply vc wF; intro C _; ring
  rwa [he] at hh
end WeakPinned.az.ap
namespace WeakPinned.fh
variable {P:Type u8} [vd P]
lemma sC (p S L E:P → vb) (c:vb)
    (hp: ∀ x,0≤p x) (hsum: (∑ x,p x)=1)
    (hL: ∀ x,0≤L x)
    (hS: ∀ x,p x≠0 → S x=c+L x-E x) :
    (∑ x,p x*S x)-(∑ x,p x*L x)-(∑ x,p x*|E x|)≤ei p S S:= by
  have hpair (x y:P) :
      p x*p y*((S x+S y)/2-(L x+L y+|E x|+|E y|)/2) ≤
        p x*p y*Bo (S x) (S y) := by
    by_cases hx:p x=0
    · simp [hx]
    by_cases hy:p y=0
    · simp [hy]
    apply va _ (vk (hp x) (hp y))
    have hxS:= hS x hx
    have hyS:= hS y hy
    apply BT <;> linarith [hL x,hL y,zu (E x),zu (E y),CB (E x),CB (E y)]
  have hh:= ve (s:=uZ) (fun x _=>
    ve (s:=uZ) (fun y _=> hpair x y))
  change _≤ei p S S at hh
  have he: (∑ x, ∑ y,p x*p y*((S x+S y)/2-(L x+L y+|E x|+|E y|)/2))=
      (∑ x,p x*S x)-(∑ x,p x*L x)-(∑ x,p x*|E x|) := by
    have hform (x y:P) :p x*p y*((S x+S y)/2-(L x+L y+|E x|+|E y|)/2)=
        (p x*S x)*p y/2+p x*(p y*S y)/2-
        ((p x*L x)*p y/2+p x*(p y*L y)/2+(p x*|E x|)*p y/2+p x*(p y*|E y|)/2) := by ring
    simp_rw [hform,vy,vg,← w2,
      ← vi,← vz,hsum,w8,wM]
    ring
  rwa [he] at hh
end WeakPinned.fh
namespace WeakPinned.az.ap
open MeasureTheory aC
variable {P:Type u9} {I:Type u10} [vd P] [vh P] [vd I]
lemma pU (d d':ap P) (hn:2≤uY P)
    (w:I → vb) (B:I → u0 P) (T M κ:vb)
    (hw: ∀ i,0≤w i) (hW: (∑ i,w i)≤1) (hT:1≤T) (hκ:0≤κ)
    (hB: ∀ i,2≤(B i).card) (hk: ∀ i,2/((B i).card:vb)≤κ)
    (hdom: ∀ x, (∑ i,w i*aB (B i) x)≤M*aB uZ x) :
    (∑ i,w i*fh.ei (aB (B i)) (d.ao+d'.ao) (d.ao+d'.ao)) ≤
      4*(aa d.av (ar w B T)+aa d'.av (ar w B T))+
      8*(aa d.av (aq uZ)+aa d'.av (aq uZ))+
      2*κ*M*(∑ x,aB uZ x*(d.ao x+d'.ao x)) := by
  have hm (i) := d.lg d' hn (aB (B i))
    (fun x=> by unfold aB; split_ifs <;> positivity)
  have hsum:= ve (s:=uZ) (fun i _=> va (hm i) (hw i))
  change (∑ i,w i*fh.ei (aB (B i)) (d.ao+d'.ao) (d.ao+d'.ao))≤_ at hsum
  have ai:= d.fu hn w B T M κ hw hW hT hκ hB hk hdom
  have aj:= d'.fu hn w B T M κ hw hW hT hκ hB hk hdom
  have hr: (∑ i,w i*(2*((∫ r, (d.bE (aB (B i)) r)^2)+
      (∫ r, (d'.bE (aB (B i)) r)^2))))=
      2*((∑ i,w i*(∫ r, (d.bE (aB (B i)) r)^2))+
      (∑ i,w i*(∫ r, (d'.bE (aB (B i)) r)^2))) := by
    simp only [vi,← vg]
    apply vc wF; intro i _; ring
  rw [hr] at hsum
  simp only [wB,vg]
  linarith
lemma iQ (d d':ap P) (hn:2≤uY P)
    (w:I → vb) (B:I → u0 P) (src:I → P) (t:I → vb) (T M κ:vb)
    (hw: ∀ i,0≤w i) (hW: (∑ i,w i)≤1) (hT:1≤T) (hκ:0≤κ)
    (hB: ∀ i,2≤(B i).card) (hk: ∀ i,2/((B i).card:vb)≤κ)
    (hsrc: ∀ i,src i∉B i)
    (hdom: ∀ x, (∑ i,w i*aB (B i) x)≤M*aB uZ x) :
    (∑ i,w i*∑ y,aB (B i) y*(d.ao y+d'.ao y)) ≤
      4*(aa d.av (ar w B T)+aa d'.av (ar w B T))+
      8*(aa d.av (aq uZ)+aa d'.av (aq uZ))+
      2*κ*M*(∑ x,aB uZ x*(d.ao x+d'.ao x))+
      (∑ i,w i*∑ y,aB (B i) y*(aK d.av (src i) y+aK d'.av (src i) y))+
      (∑ i,w i*∑ y,aB (B i) y*|d.au (src i) y+d'.au (src i) y-t i|) := by
  have hp (i:I) (y:P) :0≤aB (B i) y:= by unfold aB; split_ifs <;> positivity
  have hL (dd:ap P) (x y:P) :0≤aK dd.av x y:= by
    apply vp; intro C _
    exact vk (dd.bp C) (by dsimp; split_ifs <;> norm_num)
  have hs (i:I) (y:P) (hy:aB (B i) y≠0) :y∈B i:= by
    by_contra hh; exact hy (by simp [aB,hh])
  have hv (dd:ap P) (i:I) (y:P) (hy:aB (B i) y≠0) :
      aK dd.av (src i) y=dd.aY (src i) y (fun he=> hsrc i (he ▸ hs i y hy)) :=
    dd.gt hn _ _ _
  have he (i:I) := fh.sC (aB (B i))
    (d.ao+d'.ao)
    (fun y=> aK d.av (src i) y+aK d'.av (src i) y)
    (fun y=> d.au (src i) y+d'.au (src i) y-t i)
    (d.M+d'.M-d.ao (src i)-d'.ao (src i)-t i)
    (hp i) (bY (B i) (wa.mp (by have:= hB i; omega)))
    (fun y=> xz (hL d _ _) (hL d' _ _)) (by
      intro y hy
      have hxy:src i≠y:= fun h=> hsrc i (h ▸ hs i y hy)
      have hx:= d.eg hn (src i) y hxy
      have hx':= d'.eg hn (src i) y hxy
      rw [hv d i y hy,hv d' i y hy]
      simp only [wG]
      linarith)
  have hh:= ve (s:=uZ) (fun i _=> va (he i) (hw i))
  have hu:= pU d d' hn w B T M κ hw hW hT hκ hB hk hdom
  simp only [wG,yD,vy] at hh
  linarith
end WeakPinned.az.ap
section
end
end
end
end
end
end
end
end
end
end
end
end
-- GlobalPotentials
section
universe u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
universe u13 u14 u15 u16
section
section
open NumberField
section
open MeasureTheory
section
open MeasureTheory
open scoped ENNReal
section
open MeasureTheory NumberField
section
open MeasureTheory
section
open Filter
section
section
open Filter
section
open MeasureTheory
section
namespace WeakPinned.bA
open az MeasureTheory aC
variable {P:Type u1} [vd P] [vh P]
variable {K:Type u2} [xF K] [vD K]
variable (ab ad:P → K) (ai:vf ab) (aj:vf ad)
def fY:u0 (vQ K) := by
  classical
  exact bO ab ai∪bO ad aj
def bC (f:ap P → ap P → vb) :vb:=
  (∑ v:vx K,aT.bs v*
    ∫ ω,f (bu ab v ω) (bu ad v ω) ∂a6.aN) +
  (w4 ℚ K:vb)⁻¹ * ∑ v∈fY ab ad ai aj,
    f (bb ab ai v) (bb ad aj v)
def aZ (f:ap P → ap P → vb) :Prop:=
  ∀ v:vx K,
    vA (fun ω=> f (bu ab v ω) (bu ad v ω)) a6.aN
lemma sw {f g:ap P → ap P → vb}
    (hi:aZ ab ad f) (hj:aZ ab ad g)
    (hfg: ∀ d d',f d d'≤g d d') :
    bC ab ad ai aj f≤bC ab ad ai aj g:= by
  classical
  apply xo
  · apply ve
    intro v _
    exact va (wP (hi v) (hj v) (fun ω=> hfg _ _))
      (aT.eT v)
  · apply va _ (by positivity)
    exact ve (fun v _=> hfg _ _)
lemma dm {f g:ap P → ap P → vb}
    (hi:aZ ab ad f) (hj:aZ ab ad g) :
    bC ab ad ai aj (fun d d'=> f d d'+g d d')=
      bC ab ad ai aj f+bC ab ad ai aj g:= by
  classical
  unfold bC
  simp only [v1 (hi _) (hj _),wB,vg]
  ring
lemma f4 (f:ap P → ap P → vb) (c:vb) :
    bC ab ad ai aj (fun d d'=> c*f d d')=c*bC ab ad ai aj f:= by
  classical
  unfold bC
  simp only [vH,vi,wB]
  congr 1 <;> apply vc wF <;> intro v _ <;> ring
lemma jH {J:Type u3} [vd J] (f:J → ap P → ap P → vb)
    (hi: ∀ j,aZ ab ad (f j)) :
    bC ab ad ai aj (fun d d'=> ∑ j,f j d d')=
      ∑ j,bC ab ad ai aj (f j) := by
  classical
  unfold bC
  simp_rw [vI _ (fun j _=> hi j _),vi]
  rw [vC,vC (s:=fY ab ad ai aj)]
  simp only [vg]
lemma k3 (hn:2≤uY P) (x:P) :
    bC ab ad ai aj (fun d _=> d.ao x)=S ab ai x:= by
  classical
  unfold bC S
  congr 2
  exact fe ai hn _ zz x
lemma kl (hn:2≤uY P) (x:P) :
    bC ab ad ai aj (fun _ d'=> d'.ao x)=S ad aj x:= by
  classical
  unfold bC S
  congr 2
  exact fe aj hn _ zn x
lemma jG (hn:2≤uY P) (C:u0 P) :
    bC ab ad ai aj (fun d _=> d.av C)=da ab ai C:= by
  classical
  unfold bC da
  congr 2
  exact ip ai hn _ zz C
lemma iY (hn:2≤uY P) (C:u0 P) :
    bC ab ad ai aj (fun _ d'=> d'.av C)=da ad aj C:= by
  classical
  unfold bC da
  congr 2
  exact ip aj hn _ zn C
omit [vD K] in
include ai in
lemma dW (hn:2≤uY P) (x:P) :
    aZ ab ad (fun d _=> d.ao x) :=
  fun v=> ap.cc (bu ab v) (bG ab ai v)
    (aU ab ai v) hn x
omit [vD K] in
include aj in
lemma dL (hn:2≤uY P) (x:P) :
    aZ ab ad (fun _ d'=> d'.ao x) :=
  fun v=> ap.cc (bu ad v) (bG ad aj v)
    (aU ad aj v) hn x
omit [vD K] in
include ai in
lemma dn (hn:2≤uY P) (C:u0 P) :
    aZ ab ad (fun d _=> d.av C) :=
  fun v=> ap.db (bu ab v) (bG ab ai v)
    (aU ab ai v) hn C
omit [vD K] in
include aj in
lemma dc (hn:2≤uY P) (C:u0 P) :
    aZ ab ad (fun _ d'=> d'.av C) :=
  fun v=> ap.db (bu ad v) (bG ad aj v)
    (aU ad aj v) hn C
end WeakPinned.bA
namespace WeakPinned.bA
open az MeasureTheory aC
variable {P:Type u4} [vd P] [vh P]
variable {K:Type u5} [xF K] [vD K]
variable (ab ad:P → K) (ai:vf ab) (aj:vf ad)
omit ab ad ai aj in
def cw (p:P → vb) (d d':ap P) :vb:= ∑ y,p y*(d.ao y+d'.ao y)
omit ab ad ai aj in
def bv (q:u0 P → vb) (d d':ap P) :vb:=
  aa d.av q+aa d'.av q
omit [vD K] in
include ai aj in
lemma dk (hn:2≤uY P) (p:P → vb) :
    aZ ab ad (cw p) := by
  intro v
  exact vv (s:=uZ) (fun y _=>
    ((dW ab ad ai hn y v).add
      (dL ab ad aj hn y v)).const_mul (p y))
omit [vD K] in
include ai aj in
lemma co (hn:2≤uY P) (q:u0 P → vb) :
    aZ ab ad (bv q) := by
  intro v
  exact (vv (s:=uZ) (fun C _=>
      (dn ab ad ai hn C v).mul_const (q C))).add
    (vv (s:=uZ) (fun C _=>
      (dc ab ad aj hn C v).mul_const (q C)))
lemma eO (hn:2≤uY P) (p:P → vb) :
    bC ab ad ai aj (cw p)=∑ y,p y*bM ab ad ai aj y:= by
  unfold cw
  rw [jH ab ad ai aj _ (fun y v=>
    ((dW ab ad ai hn y v).add
      (dL ab ad aj hn y v)).const_mul (p y))]
  apply vc wF
  intro y _
  rw [f4,dm ab ad ai aj
    (dW ab ad ai hn y) (dL ab ad aj hn y),
    k3 ab ad ai aj hn,kl ab ad ai aj hn]
  rfl
lemma gN (hn:2≤uY P) (q:u0 P → vb) :
    bC ab ad ai aj (bv q)=aa (a0 ab ad ai aj) q:= by
  have he:bv q=(fun d d'=> ∑ C,q C*(d.av C+d'.av C)) := by
    funext d d'
    simp only [bv,aa,wB,vg]
    congr 1 <;> apply vc wF <;> intro C _ <;> ring
  rw [he,jH ab ad ai aj _ (fun C v=>
    ((dn ab ad ai hn C v).add
      (dc ab ad aj hn C v)).const_mul (q C))]
  apply vc wF
  intro C _
  rw [f4,dm ab ad ai aj
    (dn ab ad ai hn C) (dc ab ad aj hn C),
    jG ab ad ai aj hn,iY ab ad ai aj hn]
  simp only [a0]; ring
omit ab ad ai aj in
lemma r5 {I:Type u6} [vd I] (w:I → vb) (p:I → P → vb) (x:I → P)
    (d d':ap P) :
    bv (a2.cG w p x) d d'=
      ∑ i,w i*∑ y,p i y*(aK d.av (x i) y+aK d'.av (x i) y) := by
  have he (m:u0 P → vb) :aa m (a2.cG w p x)=
      ∑ i,w i*∑ y,p i y*aK m (x i) y:= by
    unfold a2.cG
    rw [kf]
    unfold a2.aV
    simp only [vz]
    calc
      _= ∑ a, ∑ i, ∑ y, (if x i=a then w i*p i y else 0)*aK m a y:= by
        apply vc wF
        intro a _
        exact vC
      _= ∑ i, ∑ a, ∑ y, (if x i=a then w i*p i y else 0)*aK m a y:= vC
      _=_:= by
        simp only [BS,wS,z1,wj]
        simp [vi,w1]
  simp only [bv,he,wB,vg]
end WeakPinned.bA
namespace WeakPinned.bA
open az MeasureTheory aC
variable {P:Type u7} {I:Type u8} [vd P] [vh P] [vd I]
variable {K:Type u9} [xF K] [vD K]
variable (ab ad:P → K) (ai:vf ab) (aj:vf ad)
omit ab ad ai aj in
lemma me (w:I → vb) (p:I → P → vb) (d d':ap P) :
    cw (fun y=> ∑ i,w i*p i y) d d'=∑ i,w i*∑ y,p i y*(d.ao y+d'.ao y) := by
  simp only [cw,vz,vi,w1]
  exact vC
lemma s1 {f g:ap P → ap P → vb}
    (hi:aZ ab ad f) (hj:aZ ab ad g) :
    bC ab ad ai aj (fun d d'=> f d d'-g d d')=
      bC ab ad ai aj f-bC ab ad ai aj g:= by
  classical
  unfold bC
  simp only [yV (hi _) (hj _),yD,vy]
  ring
lemma gf (hn:2≤uY P)
    (w:I → vb) (B:I → u0 P) (src:I → P) (t:I → K) (T M κ:vb)
    (hw: ∀ i,0≤w i) (hW: (∑ i,w i)=1) (hT:1≤T) (hκ:0≤κ)
    (hB: ∀ i,2≤(B i).card) (hk: ∀ i,2/((B i).card:vb)≤κ)
    (hsrc: ∀ i,src i∉B i)
    (hdom: ∀ x, (∑ i,w i*aB (B i) x)≤M*aB uZ x)
    (ht: ∀ i y,y∈B i → (ab (src i)-ab y)*(ad (src i)-ad y)=t i) :
    (∑ y, (∑ i,w i*aB (B i) y)*bM ab ad ai aj y) ≤
      4*aa (a0 ab ad ai aj) (ar w B T)+
      8*aO ab ad ai aj+
      2*κ*M*aI ab ad ai aj+
      aa (a0 ab ad ai aj) (a2.cG w (fun i=> aB (B i)) src)+16:= by
  classical
  let p:I → P → vb:= fun i=> aB (B i)
  let r:P → vb:= fun y=> ∑ i,w i*p i y
  let q:= a2.cG w p src
  let vcell:= ar w B T
  let pc:= aq (uZ:u0 P)
  let unif:= aB (uZ:u0 P)
  let R:ap P → ap P → vb:= fun d d'=>
    4*bv vcell d d'+8*bv pc d d'+2*κ*M*cw unif d d'+bv q d d'
  let f:ap P → ap P → vb:= fun d d'=> cw r d d'-R d d'
  have hp (i y) :0≤p i y:= by dsimp [p,aB]; split_ifs <;> positivity
  have hp1 (i) : ∑ y,p i y=1:= bY (B i) (wa.mp (by have:= hB i; omega))
  have hx (i) :p i (src i)=0:= by simp [p,aB,hsrc i]
  have ht' (i y) (hy:p i y≠0) : (ab (src i)-ab y)*(ad (src i)-ad y)=t i:= by
    apply ht i y
    by_contra hn'; exact hy (by simp [p,aB,hn'])
  have hL:= dk ab ad ai aj hn r
  have hV:= co ab ad ai aj hn vcell
  have hP:= co ab ad ai aj hn pc
  have hA:= dk ab ad ai aj hn unif
  have hQ:= co ab ad ai aj hn q
  have hR:aZ ab ad R:= fun v=>
    ((((hV v).const_mul 4).add ((hP v).const_mul 8)).add ((hA v).const_mul (2*κ*M))).add (hQ v)
  have hf:aZ ab ad f:= fun v=> (hL v).sub (hR v)
  have hb (d d':ap P) (a:I → vb) :
      f d d'≤∑ i,w i*∑ y,p i y*|d.au (src i) y+d'.au (src i) y-a i| := by
    have hh:= d.iQ d' hn w B src a T M κ hw hW.le hT hκ hB hk hsrc hdom
    rw [← me,← r5] at hh
    change cw r d d'≤R d d'+_ at hh
    exact CF.mpr hh
  have ha (v:vx K) :
      (∫ ω,f (bu ab v ω) (bu ad v ω) ∂a6.aN)≤16:= by
    let E:a6.a8 → vb:= fun ω=> ∑ i,w i*∑ y,p i y*
      |(bu ab v ω).au (src i) y+(bu ad v ω).au (src i) y+vj (v (t i))|
    have hi:vA E a6.aN:= vv (s:=uZ) (fun i _=>
      (vv (s:=uZ) (fun y _=>
        ((((aU ab ai v _ _).add (aU ad aj v _ _)).add
          (vM _)).abs.const_mul (p i y)))).const_mul (w i))
    have hu: (∫ ω,E ω ∂a6.aN)≤16:= by
      simpa only [E,y1,xH (vU (_:vb)),neg_zero,zero_div,Aq,w8]
        using gW ab ad ai aj v w p src t hw hW hp hp1 hx ht' 0 (by norm_num)
    exact (wP (hf v) hi (fun ω=> by
      simpa only [Bl] using hb (bu ab v ω) (bu ad v ω) (fun i=> -vj (v (t i))))).trans hu
  have hv (v:vQ K) :f (bb ab ai v) (bb ad aj v)≤0:= by
    have he (i y) :p i y*|(bb ab ai v).au (src i) y+
        (bb ad aj v).au (src i) y-(-vj (v (t i)))|=0:= by
      by_cases hy:p i y=0
      · simp [hy]
      · have hxy:src i≠y:= by intro hh; exact hsrc i (hh ▸ (by
          by_contra hm; exact hy (by simp [p,aB,hm])))
        have hh:= aT.f0 v.val (ab (src i)-ab y) (ad (src i)-ad y)
          (vN.mpr (ai.ne hxy)) (vN.mpr (aj.ne hxy))
        rw [ht' i y hy] at hh
        change -vj (v (ab (src i)-ab y)) + -vj (v (ad (src i)-ad y)) = -vj (v (t i)) at hh
        simp only [bb,wW hxy,hh,xC,x3,v9]
    simpa only [he,wj,v9] using
      hb (bb ab ai v) (bb ad aj v) (fun i=> -vj (v (t i)))
  have hg:bC ab ad ai aj f≤16:= by
    change bX (fY ab ad ai aj) _ _≤16
    have hh:= gy (fY ab ad ai aj) ha (fun v _=> hv v)
    rwa [es] at hh
  have uH:bC ab ad ai aj R=
      4*aa (a0 ab ad ai aj) vcell+
      8*aa (a0 ab ad ai aj) pc+
      2*κ*M*(∑ y,unif y*bM ab ad ai aj y)+
      aa (a0 ab ad ai aj) q:= by
    unfold R
    rw [dm ab ad ai aj (fun v=> (((hV v).const_mul 4).add ((hP v).const_mul 8)).add ((hA v).const_mul (2*κ*M))) hQ,
      dm ab ad ai aj (fun v=> ((hV v).const_mul 4).add ((hP v).const_mul 8)) (fun v=> (hA v).const_mul (2*κ*M)),
      dm ab ad ai aj (fun v=> (hV v).const_mul 4) (fun v=> (hP v).const_mul 8)]
    simp only [f4,gN ab ad ai aj hn,eO ab ad ai aj hn]
  change bC ab ad ai aj (fun d d'=> cw r d d'-R d d')≤16 at hg
  rw [s1 ab ad ai aj hL hR,eO ab ad ai aj hn,uH] at hg
  exact CF.mp hg
end WeakPinned.bA
namespace WeakPinned.aC
variable {P:Type u10} [vd P] [vh P]
lemma md (m:u0 P → vb) (b:vb) (S:P → vb)
    (hm: ∀ C:u0 P, (0:vb) ≤ m C) (hL: ∀ x y,x≠y → aK m x y=b+S x+S y)
    (hn:3≤uY P) (x:P) :
    (∑ y,aB uZ y*S y)-2*aa m (aq uZ)≤S x:= by
  let n:vb:= uY P
  have hn3:3≤n:= by dsimp [n]; exact_mod_cast hn
  have hn0:n≠0:= by linarith
  let A:vb:= (∑ y,aB uZ y*S y)
  let W:vb:= aa m (aq uZ)
  have hW:0≤W:= vp (fun C _=> vk (hm C) (bR _ _))
  have hu:W=b+2*A:= kV m b S hL (by omega)
  have hs: (∑ y,S y)=n*A:= by
    dsimp [A,aB,n]
    simp only [vG,xc]
    rw [← vi]
    have hn0': (uY P:vb) ≠0:= hn0
    field_simp
  have hnn:0≤ ∑ y∈uZ.erase x, (b+S x+S y) := by
    apply vp
    intro y hy
    rw [← hL x y (BK hy).symm]
    exact vp (fun C _=> vk (hm C) (by dsimp; split_ifs <;> norm_num))
  have hsx: (∑ y∈uZ.erase x,S y)=(∑ y,S y)-S x:= by
    exact CY (Finset.sum_erase_add uZ S (vG x))
  have hcount: ((uZ.erase x).card:vb)=n-1:= by
    rw [wN (vG x),vK,xT (by omega),yK]
  simp only [vg,v4,wz,hcount,hsx,hs] at hnn
  change A-2*W≤S x
  nlinarith [vk (by linarith:0≤n-3) hW]
end WeakPinned.aC
namespace WeakPinned
open bA aC
variable {P:Type u11} {I:Type u12} [vd P] [vd I] [vh P]
variable {K:Type u13} [xF K] [vD K]
theorem jZ (G:ct.Fibers P I)
    (ab ad:P → K) (ai:vf ab) (aj:vf ad)
    (hn:3≤uY P) (hG:0<G.aD)
    (T M κ:vb) (hT:1≤T) (hκ:0≤κ)
    (hB: ∀ i,2≤(G.ah i).card) (hk: ∀ i,2/((G.ah i).card:vb)≤κ)
    (hdom: ∀ x y,G.aV x y≤M*aS uZ x y)
    (t:I → K) (ht: ∀ i y,y∈G.ah i →
      (ab (G.aw i)-ab y)*(ad (G.aw i)-ad y)=t i) :
    (1-2*κ*M)*aI ab ad ai aj≤
      4*aa (a0 ab ad ai aj) (ar G.ak G.ah T)+
      (10+M)*aO ab ad ai aj+16:= by
  have hn2:2≤uY P:= by omega
  have hh:= gf ab ad ai aj hn2 G.ak G.ah G.aw t T M κ
    G.aX (G.bJ hG) hT hκ hB hk G.fm
    (G.fj M hdom hn2) ht
  let m:= a0 ab ad ai aj
  let S:= bM ab ad ai aj
  let r:P → vb:= fun y=> ∑ i,G.ak i*aB (G.ah i) y
  have hr0 (y) :0≤r y:= by
    apply vp
    intro i _
    apply vk (G.aX i)
    unfold aB; split_ifs <;> positivity
  have hr1: ∑ y,r y=1:= by
    dsimp [r]
    rw [vC]
    have hp1 (i:I) : ∑ y,aB (G.ah i) y=1:=
      bY (G.ah i) (wa.mp (by have:= hB i; omega))
    simp_rw [← vi,hp1,w8]
    exact G.bJ hG
  have hl:aI ab ad ai aj-2*aO ab ad ai aj≤∑ y,r y*S y:= by
    have hlo (y) := md m (gg ab ad ai aj) S
      (bk ab ad ai aj) (eZ ab ad ai aj hn2) hn y
    have hu:= ve (s:=uZ) (fun y _=> va (hlo y) (hr0 y))
    simpa only [← vz,hr1,wM,aI,aO,m,S] using hu
  have he:a2.cG G.ak (fun i=> aB (G.ah i)) G.aw=G.jT:= by
    funext C; exact (G.rE C).symm
  have hq:aa m G.jT≤M*aO ab ad ai aj:= by
    simp only [aa,vi,aO]
    calc
      _≤ ∑ C,m C*(M*aq uZ C) := ve (fun C _=>
        va (G.tc hdom C) (bk ab ad ai aj C))
      _=_:= by apply vc wF; intro C _; dsimp [m]; ring
  rw [he] at hh
  change (∑ y,r y*S y)≤_ at hh
  change aa (a0 ab ad ai aj) G.jT≤_ at hq
  nlinarith
end WeakPinned
namespace WeakPinned
open Filter
lemma ou (W A V δ:ℕ → vb) (B:vb) (hB:0≤B)
    (hW: ∀ j,0≤W j) (hA: ∀ j,0≤A j)
    (hδ:vo δ vw (𝓝 0))
    (hV:vo (fun j=> V j/(W j+A j+1)) vw (𝓝 0))
    (hbal: ∀ᶠ j in vw, (1-δ j)*A j≤4*V j+(10+B)*W j+16) :
    ∀ᶠ j in vw,A j≤(64+4*B)*(W j+1) := by
  filter_upwards [hbal,hδ.eventually (xp (by norm_num: (0:ℝ)<1/4)),
    hV.eventually (xp (by norm_num: (0:ℝ)<1/16))] with j hb hd hv
  have hden:0<W j+A j+1:= by linarith [hW j,hA j]
  have hv':= (xf hden).mp hv
  nlinarith [hW j,hA j,vk (hW j) hB]
end WeakPinned
namespace WeakPinned
open bA aC Filter
variable {V:ℕ → Type u14} {I:ℕ → Type u15} {K:ℕ → Type u16} [∀ j,vd (V j)] [∀ j,vd (I j)] [∀ j,vh (V j)]
  [∀ j,xF (K j)] [∀ j,vD (K j)]
variable (G: ∀ j,ct.Fibers (V j) (I j)) (θ γ c:vb) (η:ℕ → vb)
  (ab ad: ∀ j,V j → K j) (ai: ∀ j,vf (ab j)) (aj: ∀ j,vf (ad j))
theorem dD (hθ:0<θ) (hγ:0<γ) (hγ1:γ<1) (hcγ:c<γ)
    (hn:vo (fun j=> (uY (V j):vb)) vw vw)
    (hη:vo η vw (𝓝 0)) (hη0: ∀ j,0≤η j) (hηb: ∀ j,η j≤θ/2)
    (hG: ∀ j,PreparedGraph (V j) (I j) (G j) θ γ c (η j))
    (t: ∀ j,I j → K j) (ht: ∀ j e y,y∈ (G j).ah e →
      (ab j ((G j).aw e)-ab j y)*(ad j ((G j).aw e)-ad j y)=t j e) :
    ∀ᶠ j in vw,aI (ab j) (ad j) (ai j) (aj j) ≤
      (64+8/θ)*(aO (ab j) (ad j) (ai j) (aj j)+1) := by
  let n:ℕ → vb:= fun j=> uY (V j)
  let κ:ℕ → vb:= fun j=> 2/(n j)^γ
  have hnγ:vo (fun j=> (n j)^γ) vw vw:= (ye hγ).comp hn
  have hκ:vo κ vw (𝓝 0) := by
    simpa only [κ,w6,v9,wr] using vY.mul (yR.comp hnγ)
  have hv:= (du G θ γ c η ab ad ai aj hθ hγ hγ1 hcγ hn hη hη0 hηb hG t ht).1
  have hs:= ou
    (fun j=> aO (ab j) (ad j) (ai j) (aj j))
    (fun j=> aI (ab j) (ad j) (ai j) (aj j))
    (eL G c ab ad ai aj) (fun j=> 2*κ j*(2/θ)) (2/θ) (by positivity)
    (fun j=> b5 _ _ _ _) (fun j=> bw _ _ _ _)
    (by simpa using (vY.mul hκ).mul_const (2/θ)) hv
  have hb: ∀ᶠ j in vw,
      (1-2*κ j*(2/θ))*aI (ab j) (ad j) (ai j) (aj j) ≤
      4*eL G c ab ad ai aj j+(10+2/θ)*aO (ab j) (ad j) (ai j) (aj j)+16:= by
    filter_upwards [hn.eventually (v5 (3:vb)),hnγ.eventually (v5 (2:vb))] with j hj hjγ
    have hn3:3≤uY (V j) := by exact_mod_cast hj
    have hne:0<(G j).aD:= (hG j).cY (by linarith [hηb j])
    have hn0:0<n j:= by change (0:vb)<uY (V j); linarith
    have um (i) : (n j)^γ≤((G j).ah i).card:= (hG j).oX i |>.le
    have ue (i) :2≤((G j).ah i).card:= by exact_mod_cast hjγ.trans (um i)
    have hk (i) :2/(((G j).ah i).card:vb)≤κ j:=
      zo (by norm_num) (wJ hn0 _) (um i)
    have hT:1≤(n j)^(1-c) := A1 (by linarith) (by linarith)
    exact jZ (G j) (ab j) (ad j) (ai j) (aj j) hn3 hne
      ((n j)^(1-c)) (2/θ) (κ j) hT (by dsimp [κ]; positivity) ue hk
      ((hG j).f2 hθ (hηb j)) (t j) (ht j)
  have hh:= hs hb
  convert hh using 1; ring_nf
end WeakPinned
end
end
end
end
end
end
end
end
end
end
end
end
-- CutApproximation
section
universe u1 u2 u3 u4 u5 u6 u7 u8 u9
section
section
open NumberField
section
open MeasureTheory
section
open MeasureTheory
open scoped ENNReal
section
open MeasureTheory NumberField
section
open MeasureTheory
section
open Filter
section
section
open Filter
section
open MeasureTheory
section
namespace WeakPinned.bZ
def cs (δ u:vb) :vb:= y0 0 (Bo (u-δ) (1-δ-u))
lemma dI (δ u:vb) :0≤cs δ u:= xG _ _
lemma kS (δ u:vb) :cs δ (1-u)=cs δ u:= by
  unfold cs
  rw [show 1-u-δ=1-δ-u by ring,show 1-δ-(1-u)=u-δ by ring,min_comm]
lemma cf {δ u:vb} (hu:u≤δ) :cs δ u=0:= by
  unfold cs
  exact xH ((yp _ _).trans (Ay.mpr hu))
lemma dY {δ u:vb} (hu:1-δ≤u) :cs δ u=0:= by
  rw [← kS]
  exact cf (by linarith)
lemma qs {δ u:vb} (hδ:0≤δ) (hu:u≤1) :cs δ u≤1:= by
  exact max_le (by norm_num) ((yp _ _).trans (by linarith))
lemma m3 (δ u v:vb) : |cs δ u-cs δ v|≤|u-v| := by
  have hm:= abs_max_sub_max_le_max (0:vb) (Bo (u-δ) (1-δ-u)) 0 (Bo (v-δ) (1-δ-v))
  have hn:= abs_min_sub_min_le_max (u-δ) (1-δ-u) (v-δ) (1-δ-v)
  have he:1-δ-u-(1-δ-v)=-(u-v) := by ring
  have hf:u-δ-(v-δ)=u-v:= by ring
  simp only [he,hf,Ai,max_self] at hn
  exact hm.trans (max_le (by simp [vU]) hn)
lemma nT {δ u:vb} (hu:0<cs δ u) :δ<u ∧ u<1-δ:= by
  have h:0 < Bo (u-δ) (1-δ-u) := (lt_max_iff.mp hu).resolve_left (lt_irrefl _)
  have:= lt_min_iff.mp h
  constructor <;> linarith
lemma tA {δ u:vb} (hu:2*δ≤u) (hu':u≤1-2*δ) :δ≤cs δ u:= by
  exact le_max_iff.mpr (yM (BT (by linarith) (by linarith)))
def cF (δ p a:vb) :vb:= |cs δ p-cs δ a|+cs δ a*|p-a|
lemma h8 (δ p a:vb) :0≤cF δ p a:=
  xz (vU _) (vk (dI _ _) (vU _))
lemma rT (δ p a:vb) :cF δ (1-p) (1-a)=cF δ p a:= by
  simp only [cF,kS,show 1-p-(1-a)=-(p-a) by ring,Ai]
lemma s2 {δ p a:vb} (hδ:0≤δ) (ha:a≤1) :cF δ p a≤2*|p-a| := by
  have:= m3 δ p a
  have:= vu (qs hδ ha) (vU (p-a))
  unfold cF
  linarith
lemma rf {δ p a ε:vb} (hδ:0≤δ) (ha:a≤1) (hε:0<ε) :
    cF δ p a≤ε+(p-a)^2/ε:= by
  apply (s2 hδ ha).trans
  apply (yc hε).mp
  have he: (ε+(p-a)^2/ε)*ε=ε^2+(p-a)^2:= by field_simp
  rw [he]
  nlinarith [yw (|p-a|-ε),CE (p-a)]
lemma nO {δ p a:vb} (hδ:0<δ) (ha:a<δ/2) (hp:p≤1) :
    cF δ p a≤(4/δ^2)*(p-a)^2 ∧ cF δ p a≤(4/δ^2)*(p^2/2) := by
  have hz:cs δ a=0:= cf (by linarith)
  rw [cF,hz,y1,vS (dI _ _),wS,wQ]
  by_cases hh:cs δ p=0
  · rw [hh]; constructor <;> positivity
  · have ht:0<cs δ p:= lt_of_le_of_ne (dI _ _) (yL hh)
    have hpd:= (nT ht).1
    have ht1:= qs hδ.le hp
    have hd2:0<δ^2:= At hδ
    constructor
    · apply ht1.trans
      apply (yc hd2).mp
      have he: ((4/δ^2)*(p-a)^2)*δ^2=4*(p-a)^2:= by field_simp
      rw [he]
      nlinarith [yw (p-a-δ/2),vk (by linarith:0≤p-a-δ/2) hδ.le]
    · apply ht1.trans
      apply (yc hd2).mp
      have he: ((4/δ^2)*(p^2/2))*δ^2=2*p^2:= by field_simp; ring
      rw [he]
      nlinarith [yw (p-δ),vk (by linarith:0≤p-δ) hδ.le]
end WeakPinned.bZ
namespace WeakPinned.aC
open bZ
variable {P:Type u1} {I:Type u2} [vd P] [vd I] [vh P]
def br (w:I → vb) (B:I → u0 P) (δ:vb) (C:u0 P) :vb:=
  ∑ i,w i*cF δ (af (B i) C) (af uZ C)
lemma mx (w:I → vb) (B:I → u0 P) (T δ ε:vb)
    (hw: ∀ i,0≤w i) (hW: (∑ i,w i)≤1) (hδ:0<δ) (hε:0<ε)
    (hk: ∀ i,2/((B i).card:vb)≤δ) (C:u0 P)
    (hlarge:δ/2≤af uZ C → T<C.card)
    (hpair:δ/2≤af uZ C → 1≤(8/δ^2)*aq uZ C) :
    br w B δ C≤(8*ε/δ^2)*aq uZ C+
      (1/ε+4/δ^2)*ar w B T C:= by
  have hv:0≤ar w B T C:= bz w B T hw C
  by_cases ha:δ/2≤af uZ C
  · have he:= ve (s:=uZ) (fun i _=>
      va (rf (p:=af (B i) C) hδ.le (dz (uZ:u0 P) C) hε) (hw i))
    change br w B δ C≤_ at he
    simp only [wB,vg,← vz,← As,← w2] at he
    have hvf:ar w B T C=∑ i,w i*(af (B i) C-af uZ C)^2:= by
      simp only [ar,wH (hlarge ha)]
    rw [← hvf] at he
    have he2: (∑ i,w i)*ε≤ε:= by nlinarith
    have he3:ε≤(8*ε/δ^2)*aq uZ C:= by
      have hh:= va (hpair ha) hε.le
      calc
        ε=ε*1:= by ring
        _≤ε*((8/δ^2)*aq uZ C) := hh
        _=_:= by ring
    have hx:0≤(4/δ^2)*ar w B T C:= vk (by positivity) hv
    have hh:ar w B T C/ε=(1/ε)*ar w B T C:= by ring
    rw [hh] at he
    nlinarith
  · have hat:af uZ C<δ/2:= wn ha
    have hb:br w B δ C≤(4/δ^2)*ar w B T C:= by
      unfold br ar
      split_ifs with hl
      · rw [vi]
        apply ve
        intro i _
        have hh:= (nO hδ hat (dz (B i) C)).1
        have hm:= va hh (hw i)
        convert hm using 1; ring
      · simp only [vi]
        apply ve
        intro i _
        by_cases hpk:2/((B i).card:vb)≤af (B i) C
        · rw [wH hpk]
          have hh:= (nO hδ hat (dz (B i) C)).2
          have hm:= va hh (hw i)
          convert hm using 1; ring
        · rw [wW hpk]
          have hp:af (B i) C≤δ:= (xm (wn hpk)).trans (hk i)
          simp only [cF,cf hp,cf (show af uZ C≤δ by linarith),
            xC,x3,wS,wQ,v9]
          norm_num
    have hx:0≤(8*ε/δ^2)*aq uZ C:= vk (by positivity) (bR _ _)
    have hy:0≤(1/ε)*ar w B T C:= vk (by positivity) hv
    nlinarith
end WeakPinned.aC
namespace WeakPinned.aC
variable {P:Type u3} {I:Type u4} [vd P] [vd I] [vh P]
lemma nY (δ:vb) (hδ:0<δ) (hn:4≤δ*(uY P:vb))
    (C:u0 P) (ha:δ/2≤af uZ C) :2≤C.card:= by
  have hn0: (0:vb)<uY P:= by
    by_contra! h
    have:= x4 hδ.le h
    linarith
  simp only [af,v7,vK] at ha
  have hh:= (wq hn0).mp ha
  exact_mod_cast (show (2:vb)≤C.card by nlinarith)
lemma nX (δ:vb) (hδ:0<δ) (hn:4≤δ*(uY P:vb))
    (C:u0 P) (ha:δ/2≤af uZ C) :
    1≤(8/δ^2)*aq uZ C:= by
  have hpair:= (cu C (nY δ hδ hn C ha)).1
  have han:= bf (uZ:u0 P) C
  have hh:δ^2≤8*aq uZ C:= by nlinarith
  have he: (8/δ^2)*aq uZ C=(8*aq uZ C)/δ^2:= by ring
  rw [he]
  exact (wq (At hδ)).mpr (by simpa using hh)
lemma jq (m:u0 P → vb) (hm: ∀ C,0≤ m C)
    (w:I → vb) (B:I → u0 P) (T δ ε:vb)
    (hw: ∀ i,0≤w i) (hW: (∑ i,w i)≤1) (hδ:0<δ) (hε:0<ε)
    (hn:4≤δ*(uY P:vb)) (hT:T<δ*(uY P:vb)/2)
    (hk: ∀ i,2/((B i).card:vb)≤δ) :
    aa m (br w B δ)≤
      (8*ε/δ^2)*aa m (aq uZ)+
      (1/ε+4/δ^2)*aa m (ar w B T) := by
  have hn0: (0:vb)<uY P:= by
    by_contra! h
    have:= x4 hδ.le h
    linarith
  have hpoint (C:u0 P) := mx w B T δ ε hw hW hδ hε hk C
    (fun ha=> by
      simp only [af,v7,vK] at ha
      have hh:= (wq hn0).mp ha
      linarith) (nX δ hδ hn C)
  have hh:= ve (s:=uZ) (fun C _=>
    va (hpoint C) (hm C))
  change aa m (br w B δ)≤_ at hh
  convert hh using 1
  simp only [aa,wB,vg,vi]
  congr 1 <;> apply vc wF <;> intro C _ <;> ring
end WeakPinned.aC
namespace WeakPinned
open Filter
lemma k9 (E V W D:ℕ → vb) (δ K:vb) (hδ:0<δ) (hK:0<K)
    (hE: ∀ j,0≤E j) (hD: ∀ j,0<D j)
    (hW: ∀ᶠ j in vw,W j≤K*D j)
    (hV:vo (fun j=> V j/D j) vw (𝓝 0))
    (hb: ∀ ε:vb,0<ε → ∀ᶠ j in vw,
      E j≤(8*ε/δ^2)*W j+(1/ε+4/δ^2)*V j) :
    vo (fun j=> E j/D j) vw (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ζ hζ
  let ε:vb:= ζ*δ^2/(32*K)
  have hε:0<ε:= by dsimp [ε]; positivity
  have heq: (8*ε/δ^2)*K=ζ/4:= by dsimp [ε]; field_simp; ring
  have hc:0<1/ε+4/δ^2:= by positivity
  have hh: ∀ᶠ j in vw, |(1/ε+4/δ^2)*(V j/D j)|<ζ/2:= by
    have hh0:vo (fun j=> (1/ε+4/δ^2)*(V j/D j)) vw (𝓝 0) := by
      simpa only [v9] using hV.const_mul (1/ε+4/δ^2)
    exact (hh0.eventually (Metric.ball_mem_nhds (0:vb) (half_pos hζ))).mono
      (fun j hj=> by simpa only [Metric.mem_ball,yt,y1] using hj)
  have hh': ∀ᶠ j in vw, |E j/D j-0|<ζ:= by
    filter_upwards [hb ε hε,hW,hh] with j hj hjw hjv
    have hn:= wZ (hE j) (hD j).le
    rw [y1,vS hn]
    have hp:= va hjw (show 0≤8*ε/δ^2 by positivity)
    have hle:E j/D j≤(8*ε/δ^2)*K+(1/ε+4/δ^2)*(V j/D j) := by
      apply (v3 (hD j)).mpr
      have he: ((8*ε/δ^2)*K+(1/ε+4/δ^2)*(V j/D j))*D j=
        (8*ε/δ^2)*(K*D j)+(1/ε+4/δ^2)*V j:= by field_simp [AL (hD j)]
      rw [he]
      linarith
    rw [heq] at hle
    have:= (zu _).trans_lt hjv
    linarith
  obtain ⟨N,hN⟩ := Ah.mp hh'
  exact ⟨N,fun j hj=> by simpa only [yt] using hN j hj⟩
end WeakPinned
namespace WeakPinned
open Filter aC bA
variable {P:ℕ → Type u5} {I:ℕ → Type u6} [∀ j,vd (P j)] [∀ j,vd (I j)] [∀ j,vh (P j)]
lemma h5 (m: ∀ j,u0 (P j) → vb) (hm: ∀ j C,0≤ m j C)
    (w: ∀ j,I j → vb) (B: ∀ j,I j → u0 (P j)) (D:ℕ → vb) (γ c δ:vb)
    (hD: ∀ j,0<D j) (hδ:0<δ) (hγ:0<γ) (hc:0<c)
    (hn:vo (fun j=> (uY (P j):vb)) vw vw)
    (hw: ∀ j i,0≤w j i) (hW: ∀ j, (∑ i,w j i)≤1)
    (hsize: ∀ j i, (uY (P j):vb)^γ≤((B j i).card:vb))
    (ua: ∀ j,aa (m j) (aq uZ)≤D j)
    (hV:vo (fun j=> aa (m j)
      (ar (w j) (B j) ((uY (P j):vb)^(1-c)))/D j) vw (𝓝 0)) :
    vo (fun j=> aa (m j) (br (w j) (B j) δ)/D j) vw (𝓝 0) := by
  let n:= fun j=> (uY (P j):vb)
  have hnγ:vo (fun j=> n j^γ) vw vw:= (ye hγ).comp hn
  have hnc:vo (fun j=> n j^(-c)) vw (𝓝 0) := (yS hc).comp hn
  apply k9 _ _ (fun j=> aa (m j) (aq uZ)) D δ 1 hδ (by norm_num)
    (fun j=> vp (fun C _=> vk (hm j C)
      (vp (fun i _=> vk (hw j i) (bZ.h8 _ _ _))))) hD
    (vr (fun j=> by simpa using ua j)) hV
  intro ε hε
  filter_upwards [hn.eventually (xB (4/δ)),
    hnγ.eventually (v5 (2/δ)),hnc.eventually (Ac (half_pos hδ))] with j hj hjγ hjc
  have hn0:0<n j:= (by positivity:0<4/δ).trans hj
  have hnj:4≤δ*n j:= by
    have hh:= (xf hδ).mp hj
    nlinarith
  have hT:n j^(1-c)<δ*n j/2:= by
    rw [x5,zC hn0,xZ]
    nlinarith
  have hk (i) :2/((B j i).card:vb)≤δ:= by
    have hbs:0<((B j i).card:vb) := (wJ hn0 γ).trans_le (hsize j i)
    apply (v3 hbs).mpr
    have hh:= (v3 hδ).mp (hjγ.trans (hsize j i))
    nlinarith
  exact jq (m j) (hm j) (w j) (B j) (n j^(1-c)) δ ε
    (hw j) (hW j) hδ hε hnj hT hk
end WeakPinned
namespace WeakPinned
open Filter aC bA
variable {V:ℕ → Type u7} {I:ℕ → Type u8} {K:ℕ → Type u9} [∀ j,vd (V j)] [∀ j,vd (I j)] [∀ j,vh (V j)]
  [∀ j,xF (K j)] [∀ j,vD (K j)]
variable (G: ∀ j,ct.Fibers (V j) (I j)) (θ γ c:vb) (η:ℕ → vb)
  (ab ad: ∀ j,V j → K j) (ai: ∀ j,vf (ab j)) (aj: ∀ j,vf (ad j))
theorem gB (δ:vb) (hδ:0<δ) (hθ:0<θ)
    (hγ:0<γ) (hγ1:γ<1) (hc:0<c) (hcγ:c<γ)
    (hn:vo (fun j=> (uY (V j):vb)) vw vw)
    (hη:vo η vw (𝓝 0)) (hη0: ∀ j,0≤η j) (hηb: ∀ j,η j≤θ/2)
    (hG: ∀ j,PreparedGraph (V j) (I j) (G j) θ γ c (η j))
    (t: ∀ j,I j → K j) (ht: ∀ j e y,y∈ (G j).ah e →
      (ab j ((G j).aw e)-ab j y)*(ad j ((G j).aw e)-ad j y)=t j e) :
    vo (fun j=> aa (a0 (ab j) (ad j) (ai j) (aj j))
        (br (G j).ak (G j).ah δ)/
      (aO (ab j) (ad j) (ai j) (aj j)+aI (ab j) (ad j) (ai j) (aj j)+1)) vw (𝓝 0) ∧
    vo (fun j=> aa (a0 (ab j) (ad j) (ai j) (aj j))
        (br ((G j).aJ ((uY (V j):vb)^γ))
          ((G j).aL ((uY (V j):vb)^γ)) δ)/
      (aO (ab j) (ad j) (ai j) (aj j)+aI (ab j) (ad j) (ai j) (aj j)+1)) vw (𝓝 0) := by
  have hv:= du G θ γ c η ab ad ai aj hθ hγ hγ1 hcγ hn hη hη0 hηb hG t ht
  let m:= fun j=> a0 (ab j) (ad j) (ai j) (aj j)
  let D:= fun j=> aO (ab j) (ad j) (ai j) (aj j)+aI (ab j) (ad j) (ai j) (aj j)+1
  have hD (j) :0<D j:= by dsimp [D]; linarith [b5 (ab j) (ad j) (ai j) (aj j),bw (ab j) (ad j) (ai j) (aj j)]
  have ua (j) :aa (m j) (aq uZ)≤D j:= by
    change aO (ab j) (ad j) (ai j) (aj j)≤_
    dsimp [D]
    linarith [bw (ab j) (ad j) (ai j) (aj j)]
  have hpos (j) :0<(G j).aD:= (hG j).cY (by linarith [hηb j])
  constructor
  · exact h5 m (fun j=> bk _ _ _ _)
      (fun j=> (G j).ak) (fun j=> (G j).ah) D γ c δ hD hδ hγ hc hn
      (fun j=> (G j).aX) (fun j=> ((G j).bJ (hpos j)).le)
      (fun j i=> ((hG j).oX i).le) ua hv.1
  · apply h5 m (fun j=> bk _ _ _ _)
      (fun j=> (G j).aJ ((uY (V j):vb)^γ))
      (fun j=> (G j).aL ((uY (V j):vb)^γ)) D γ c δ hD hδ hγ hc hn
      (fun j=> (G j).df _) (fun j=> (G j).f1 _ (hpos j)) _ ua hv.2
    intro j y
    apply (G j).fo
    have hn1: (1:vb)≤uY (V j) := by exact_mod_cast (by have:= (hG j).c9; omega:1≤Fintype.card (V j))
    simpa only [xZ] using wi hn1 hγ1.le
end WeakPinned
end
end
end
end
end
end
end
end
end
end
end
end
-- TreeTransport
section
universe u1
section
section
open NumberField
section
open MeasureTheory
section
open MeasureTheory
open scoped ENNReal
section
open MeasureTheory NumberField
section
open MeasureTheory
section
open Filter
section
section
open Filter
section
open MeasureTheory
section
section
namespace WeakPinned.bZ
variable {P:Type u1} [vd P] [vh P]
def fg (s:u0 (u0 P)) :Prop:=
  ∀ A∈s, ∀ B∈s,A⊆B ∨ B⊆A ∨ AC A B
def au (s:u0 (u0 P)) (d:u0 P → vb) (a:vb) (x:P) :vb:=
  a+ ∑ C∈s,if x∈C then d C else 0
def av (b:P → vb) (C:u0 P) :vb:= ∑ x∈C,b x
omit [vd P] in
lemma r2 {s:u0 (u0 P)} (hs:fg s) (C:u0 P) :fg (s.erase C) :=
  fun _ hA _ hB=> hs _ (zI hA) _ (zI hB)
omit [vd P] in
lemma pV {s:u0 (u0 P)} (hs:fg s)
    (C:u0 P) (hC:C∈s) (hmin: ∀ D∈s,C.card≤D.card)
    (d:u0 P → vb) (a:vb) :
    ∀ x∈C,au (s.erase C) d a x=a+∑ D∈s.erase C,if C⊆D then d D else 0:= by
  intro x hx
  unfold au
  congr 1
  apply vc wF
  intro D hD
  have up:= zI hD
  have ug:D≠C:= (xa.mp hD).1
  have hnot: ¬D⊆C:= by
    intro hh
    exact ug (yU hh (hmin D up))
  by_cases t0:C⊆D
  · simp [t0,t0 hx]
  · have hd:AC C D:= (hs C hC D up).resolve_left t0 |>.resolve_left hnot
    have hxD:x∉D:= fun hxD=> wI.mp hd hx hxD
    simp [t0,hxD]
omit [vd P] in
lemma ti {s:u0 (u0 P)} (C:u0 P) (hC:C∈s)
    (d:u0 P → vb) (a:vb) (x:P) :
    au s d a x=au (s.erase C) d a x+ (if x∈C then d C else 0) := by
  unfold au
  rw [← B4 _ _ hC]
  ring
lemma gE (s:u0 (u0 P)) (hs:fg s)
    (b:P → vb) (hb: ∑ x,b x=0) (d:u0 P → vb) (a:vb)
    (g:vb → vb) (hg: ∀ u v, |g u-g v| ≤ |u-v|) :
    |∑ x,b x*g (au s d a x)| ≤ ∑ C∈s, |d C| * |av b C| := by
  induction s using Finset.strongInductionOn with
  | _ s ih=>
    by_cases hsn:s.Nonempty
    · obtain ⟨C,hC,hmin⟩ := BD s B5 hsn
      let q:= a+∑ D∈s.erase C,if C⊆D then d D else 0
      let Δ:= g (q+d C)-g q
      have hΔ: |Δ| ≤ |d C| := by
        simpa only [Δ,add_sub_cancel_left] using hg (q+d C) q
      have he (x:P) :g (au s d a x) =
          g (au (s.erase C) d a x)+(if x∈C then Δ else 0) := by
        rw [ti C hC]
        by_cases hx:x∈C
        · rw [wH hx,wH hx,pV hs C hC hmin d a x hx]
          dsimp only [Δ,q]
          ring
        · simp [hx]
      have hi:= ih (s.erase C) (Finset.erase_ssubset hC) (r2 hs C)
      have he': (∑ x,b x*g (au s d a x)) =
          (∑ x,b x*g (au (s.erase C) d a x))+Δ*av b C:= by
        simp_rw [he,wB,vg]
        congr 1
        simp only [Ba,v9,av,vi]
        simp only [← wd,yl,v7]
        exact vc wF (fun x _=> by ring)
      rw [he',← B4 _ _ hC]
      calc
        _≤ |∑ x,b x*g (au (s.erase C) d a x)|+|Δ*av b C| := Cy _ _
        _≤ (∑ D∈s.erase C, |d D| * |av b D|)+|d C| * |av b C| := by
          apply xo hi
          rw [yb]
          exact vu hΔ (vU _)
        _=_:= by ring
    · have hs0:= wv.mp hsn
      simp only [hs0,au,CS,wQ,← vz,hb,wS,x3,Al]
def i7 (C:u0 P) (x:P) :vb:= if x∈C then 1 else 0
def aG (s:u0 (u0 P)) (l:u0 P → vb) (x y:P) :vb:=
  ∑ C∈s,l C*|i7 C x-i7 C y|
def a7 (s:u0 (u0 P)) (l:u0 P → vb) (y:P) :vb:=
  ∑ C∈s,l C*i7 C y
def ko (l:u0 P → vb) (y:P) (C:u0 P) :vb:=
  if y∈C then -l C else l C
def fi (s:u0 (u0 P)) (l:u0 P → vb) (p q:P → vb) :vb:=
  ∑ C∈s,l C*|av p C-av q C|
omit [vd P] in
lemma nP (s:u0 (u0 P)) (l:u0 P → vb) (x y:P) :
    aG s l x y=aG s l y x:= by
  simp only [aG,xV]
omit [vd P] in
lemma qA (s:u0 (u0 P)) (l:u0 P → vb) (hl: ∀ C∈s,0≤l C)
    (x y:P) :0≤aG s l x y:=
  vp (fun C hC=> vk (hl C hC) (vU _))
omit [vd P] in
lemma gk (s:u0 (u0 P)) (l:u0 P → vb) (x y:P) :
    aG s l x y=au s (ko l y) (a7 s l y) x:= by
  simp only [aG,au,a7,← vg]
  apply vc wF
  intro C _
  by_cases hx:x∈C <;> by_cases hy:y∈C <;> simp [i7,ko,hx,hy]
omit [vd P] in
lemma ps (l:u0 P → vb) (y:P) (C:u0 P) (hC:0≤l C) :
    |ko l y C|=l C:= by
  unfold ko
  split_ifs <;> simp [vS hC]
lemma o0 (s:u0 (u0 P)) (hs:fg s)
    (l:u0 P → vb) (hl: ∀ C∈s,0≤l C) (p q:P → vb)
    (hpq: ∑ x,p x=∑ x,q x) (y:P) (g:vb → vb)
    (hg: ∀ u v, |g u-g v| ≤ |u-v|) :
    |(∑ x,p x*g (aG s l x y))-(∑ x,q x*g (aG s l x y))| ≤fi s l p q:= by
  have hb: (∑ x, (p x-q x))=0:= by rw [vy,hpq,xC]
  have hh:= gE s hs (fun x=> p x-q x) hb (ko l y) (a7 s l y) g hg
  simp only [← gk,CP,vy,av] at hh
  simp only [fi,av]
  convert hh using 1
  exact vc wF (fun C hC=> by rw [ps l y C (hl C hC)])
lemma e4 (s:u0 (u0 P)) (hs:fg s)
    (l:u0 P → vb) (hl: ∀ C∈s,0≤l C) (p q:P → vb)
    (hpq: ∑ x,p x=∑ x,q x) (x' y:P) :
    |(∑ x,p x*|aG s l x y-aG s l x' y|)-
      (∑ x,q x*|aG s l x y-aG s l x' y|)| ≤fi s l p q:= by
  apply o0 s hs l hl p q hpq y (fun u=> |u-aG s l x' y|)
  intro u v
  simpa only [zE] using Bi (u-aG s l x' y) (v-aG s l x' y)
omit [vd P] in
lemma tL (s:u0 (u0 P)) (d e:u0 P → vb) (a b:vb) (x:P) :
    au s d a x-au s e b x=au s (fun C=> d C-e C) (a-b) x:= by
  simp only [au]
  have he: (∑ C∈s,if x∈C then d C-e C else 0) =
      (∑ C∈s,if x∈C then d C else 0)-(∑ C∈s,if x∈C then e C else 0) := by
    rw [← vy]
    exact vc wF (fun C _=> by split_ifs <;> ring)
  rw [he]
  ring
lemma jx (s:u0 (u0 P)) (hs:fg s)
    (l:u0 P → vb) (hl: ∀ C∈s,0≤l C) (p q:P → vb)
    (hpq: ∑ x,p x=∑ x,q x) (x x':P) :
    |(∑ y,p y*|aG s l x y-aG s l x' y|)-
      (∑ y,q y*|aG s l x y-aG s l x' y|)| ≤2*fi s l p q:= by
  have hb: (∑ y, (p y-q y))=0:= by rw [vy,hpq,xC]
  have hh:= gE s hs (fun y=> p y-q y) hb
    (fun C=> ko l x C-ko l x' C) (a7 s l x-a7 s l x') abs Bi
  have he (y:P) :au s (fun C=> ko l x C-ko l x' C) (a7 s l x-a7 s l x') y=
      aG s l x y-aG s l x' y:= by
    rw [← tL,← gk,← gk,nP s l y x,nP s l y x']
  simp only [he,CP,vy,av] at hh
  refine hh.trans ?_
  simp only [fi,av,vi]
  apply ve
  intro C hC
  have hc: |ko l x C-ko l x' C| ≤2*l C:= by
    calc
      _≤ |ko l x C|+|ko l x' C| := BQ _ _
      _=_:= by rw [ps l x C (hl C hC),ps l x' C (hl C hC)]; ring
  calc
    _≤ (2*l C)*|∑ y∈C,p y-∑ y∈C,q y| := vu hc (vU _)
    _=_:= by ring
omit [vd P] [vh P] in
lemma bp (p:P → vb) (hp: ∀ x,0≤p x) (C:u0 P) :0≤av p C:=
  vp (fun x _=> hp x)
lemma sD (p:P → vb) (hp: ∑ x,p x=1) (C:u0 P) (y:P) :
    (∑ x,p x*|i7 C x-i7 C y|) =if y∈C then 1-av p C else av p C:= by
  by_cases hy:y∈C
  · have he (x:P) :p x*|i7 C x-i7 C y|=p x-(if x∈C then p x else 0) := by
      by_cases hx:x∈C <;> simp [i7,hx,hy]
    simp_rw [he]
    simp only [vy,hp,← wd,
      yl,v7,wH hy,av]
  · have he (x:P) :p x*|i7 C x-i7 C y|=if x∈C then p x else 0:= by
      by_cases hx:x∈C <;> simp [i7,hx,hy]
    simp_rw [he]
    simp only [← wd,yl,v7,wW hy,av]
lemma mv (s:u0 (u0 P)) (l:u0 P → vb)
    (hl: ∀ C∈s,0≤l C) (p:P → vb) (hp: ∑ x,p x=1) (η:vb)
    (hbal: ∀ C∈s,0 < l C → η≤av p C ∧ η≤1-av p C) (y:P) :
    η*(∑ C∈s,l C) ≤ ∑ x,p x*aG s l x y:= by
  simp only [aG,vi]
  rw [vC]
  apply ve
  intro C hC
  have he: (∑ x,p x*(l C*|i7 C x-i7 C y|)) =
      l C*(∑ x,p x*|i7 C x-i7 C y|) := by
    rw [vi]
    exact vc wF (fun x _=> by ring)
  rw [he,sD p hp]
  by_cases hpos:0 < l C
  · rcases hbal C hC hpos with ⟨h1,h2⟩
    have hh:η≤ if y∈C then 1-av p C else av p C:= by split_ifs <;> assumption
    simpa [xn] using va hh (hl C hC)
  · have hz:l C=0:= w0 (w7 hpos) (hl C hC)
    simp [hz]
omit [vd P] in
lemma pB (s:u0 (u0 P)) (hs:fg s)
    (l:u0 P → vb) (hl: ∀ C∈s,0≤l C)
    (hn: (s.filter (fun C=> 0 < l C)).Nonempty) :
    ∃ C∈s,0 < l C ∧ ∀ x∈C, ∀ y∈C,aG s l x y=0:= by
  obtain ⟨C,hC,hmin⟩ := BD (s.filter (fun C=> 0 < l C)) B5 hn
  rcases vm.mp hC with ⟨uo,uf⟩
  refine ⟨C,uo,uf,?_⟩
  intro x hx y hy
  unfold aG
  apply ws
  intro D hD
  by_cases hd:0 < l D
  · have hcD:C.card≤D.card:= hmin D (vm.mpr ⟨hD,hd⟩)
    rcases hs C uo D hD with t0 | ug | hdis
    · simp [i7,t0 hx,t0 hy]
    · have he:C=D:= (yU ug hcD).symm
      simp [i7,← he,hx,hy]
    · have hxD:x∉D:= fun h=> wI.mp hdis hx h
      have hyD:y∉D:= fun h=> wI.mp hdis hy h
      simp [i7,hxD,hyD]
  · have hz:l D=0:= w0 (w7 hd) (hl D hD)
    simp [hz]
lemma oY (s:u0 (u0 P)) (hs:fg s)
    (l:u0 P → vb) (hl: ∀ C∈s,0≤l C) (p:P → vb)
    (hp0: ∀ x,0≤p x) (hp: ∑ x,p x=1) (η:vb) (hη:0≤η)
    (hbal: ∀ C∈s,0 < l C → η≤av p C ∧ η≤1-av p C) :
    η^3*(∑ C∈s,l C) ≤
      ∑ y,p y*∑ x',p x'*∑ x,p x*|aG s l x y-aG s l x' y| := by
  let L:= ∑ C∈s,l C
  have hL:0≤L:= vp hl
  have hf0 (y x':P) :0≤ ∑ x,p x*|aG s l x y-aG s l x' y| :=
    vp (fun x _=> vk (hp0 x) (vU _))
  by_cases hn: (s.filter (fun C=> 0 < l C)).Nonempty
  · obtain ⟨C,hC,uf,hzero⟩ := pB s hs l hl hn
    have hm:η≤av p C:= (hbal C hC uf).1
    have hc0:= bp p hp0 C
    have hy (y:P) (hy:y∈C) :av p C*(η*L) ≤
        ∑ x',p x'*∑ x,p x*|aG s l x y-aG s l x' y| := by
      calc
        _= ∑ x'∈C,p x'*(η*L) := by simp only [av,vz]
        _≤ ∑ x'∈C,p x'*∑ x,p x*|aG s l x y-aG s l x' y| := by
          apply ve
          intro x' hx'
          apply va _ (hp0 x')
          simp only [hzero x' hx' y hy,y1,vS (qA s l hl _ _)]
          exact mv s l hl p hp η hbal y
        _≤_:= wA (xL C)
          (fun x' _ _=> vk (hp0 x') (hf0 y x'))
    calc
      _≤av p C*(av p C*(η*L)) := by
        have hsq:η*η≤av p C*av p C:= mul_le_mul hm hm hη hc0
        have hmL:= vu hsq (vk hη hL)
        dsimp only [L] at hmL
        nlinarith only [hmL]
      _= ∑ y∈C,p y*(av p C*(η*L)) := by simp only [av,vz]
      _≤ ∑ y∈C,p y*∑ x',p x'*∑ x,p x*|aG s l x y-aG s l x' y| :=
        ve (fun y hyC=> va (hy y hyC) (hp0 y))
      _≤_:= wA (xL C)
        (fun y _ _=> vk (hp0 y) (vp (fun x' _=> vk (hp0 x') (hf0 y x'))))
  · have hz: ∑ C∈s,l C=0:= by
      apply ws
      intro C hC
      have hnot: ¬0 < l C:= fun hc=> hn ⟨C,vm.mpr ⟨hC,hc⟩⟩
      exact w0 (w7 hnot) (hl C hC)
    rw [hz,v9]
    exact vp (fun y _=> vk (hp0 y)
      (vp (fun x' _=> vk (hp0 x') (hf0 y x'))))
omit [vd P] [vh P] in
lemma sn (s:u0 (u0 P)) (l:u0 P → vb) (p q:P → vb) :
    fi s l p q=fi s l q p:= by simp only [fi,xV]
def bV (s:u0 (u0 P)) (l:u0 P → vb) (x x' y:P) :vb:=
  |aG s l x y-aG s l x' y|
def dA (s:u0 (u0 P)) (l:u0 P → vb) (p:P → vb) (y:P) :vb:=
  ∑ x',p x'*∑ x,p x*bV s l x x' y
omit [vd P] in
lemma pJ (s:u0 (u0 P)) (l:u0 P → vb) (x x' y:P) :
    bV s l x x' y=bV s l x' x y:= xV _ _
lemma gG {a b c:vb} (h: |a-b| ≤c) :a≤b+c:=
  by have:= (yW.mp h).2; linarith
lemma nh (s:u0 (u0 P)) (hs:fg s)
    (l:u0 P → vb) (hl: ∀ C∈s,0≤l C) (p q:P → vb)
    (hp0: ∀ x,0≤p x) (hq0: ∀ x,0≤q x)
    (hp: ∑ x,p x=1) (hq: ∑ x,q x=1) (y:P) :
    dA s l p y≤dA s l q y+2*fi s l p q:= by
  have h1 (x':P) : (∑ x,p x*bV s l x x' y) ≤
      (∑ x,q x*bV s l x x' y)+fi s l p q:=
    gG (e4 s hs l hl p q (hp.trans hq.symm) x' y)
  have h2 (x:P) : (∑ x',p x'*bV s l x x' y) ≤
      (∑ x',q x'*bV s l x x' y)+fi s l p q:= by
    simpa only [bV,xV] using
      gG (e4 s hs l hl p q (hp.trans hq.symm) x y)
  calc
    _≤ ∑ x',p x'*((∑ x,q x*bV s l x x' y)+fi s l p q) :=
      ve (fun x' _=> va (h1 x') (hp0 x'))
    _= (∑ x,q x*∑ x',p x'*bV s l x x' y)+fi s l p q:= by
      simp only [wB,vg,← vz,hp,wM]
      congr 1
      simp only [vi]
      rw [vC]
      exact vc wF (fun x _=> vc wF (fun x' _=> by ring))
    _≤ (∑ x,q x*((∑ x',q x'*bV s l x x' y)+fi s l p q))+fi s l p q:= by
      exact xo (ve (fun x _=> va (h2 x) (hq0 x))) xP
    _=dA s l q y+2*fi s l p q:= by
      simp only [dA,wB,vg,← vz,hq,wM]
      rw [show (∑ x,q x*∑ x',q x'*bV s l x x' y) =
          ∑ x,q x*∑ x',q x'*bV s l x' x y from by simp_rw [pJ s l _ _ y]]
      ring
lemma pz (s:u0 (u0 P)) (l:u0 P → vb) (p:P → vb)
    (hp0: ∀ x,0≤p x) (hp: ∑ x,p x=1) (y:P) (R:vb) :
    dA s l p y≤2*∑ x,p x*|aG s l x y-R| := by
  have ht (x x':P) :bV s l x x' y≤
      |aG s l x y-R|+|aG s l x' y-R| := by
    simpa only [bV,xV (R:vb)] using Bj (aG s l x y) R (aG s l x' y)
  calc
    _≤ ∑ x',p x'*∑ x,p x*(|aG s l x y-R|+|aG s l x' y-R|) := by
      apply ve
      intro x' _
      apply va _ (hp0 x')
      exact ve (fun x _=> va (ht x x') (hp0 x))
    _=_:= by
      simp only [wB,vg,← vz,hp,wM]
      ring
lemma kb (s:u0 (u0 P)) (hs:fg s)
    (l:u0 P → vb) (hl: ∀ C∈s,0≤l C) (a p q:P → vb)
    (ha0: ∀ x,0≤a x) (ha: ∑ x,a x=1) (hpq: ∑ x,p x=∑ x,q x) :
    (∑ y,p y*dA s l a y) ≤
      (∑ y,q y*dA s l a y)+2*fi s l p q:= by
  have ht (x x':P) : (∑ y,p y*bV s l x x' y) ≤
      (∑ y,q y*bV s l x x' y)+2*fi s l p q:=
    gG (jx s hs l hl p q hpq x x')
  have he (b:P → vb) : (∑ y,b y*dA s l a y) =
      ∑ x',a x'*∑ x,a x*∑ y,b y*bV s l x x' y:= by
    simp only [dA,vi]
    rw [vC]
    apply vc wF
    intro x' _
    rw [vC]
    apply vc wF
    intro x _
    exact vc wF (fun y _=> by ring)
  rw [he p,he q]
  calc
    _≤ ∑ x',a x'*∑ x,a x*((∑ y,q y*bV s l x x' y)+2*fi s l p q) := by
      apply ve
      intro x' _
      apply va _ (ha0 x')
      exact ve (fun x _=> va (ht x x') (ha0 x))
    _=_:= by simp only [wB,vg,← vz,ha,wM]
lemma sJ (s:u0 (u0 P)) (hs:fg s)
    (l:u0 P → vb) (hl: ∀ C∈s,0≤l C) (a t:P → vb) (ρ:P → P → vb)
    (ha0: ∀ x,0≤a x) (ht0: ∀ y,0≤t y) (hρ0: ∀ y x,0≤ρ y x)
    (ha: ∑ x,a x=1) (ht: ∑ y,t y=1) (hρ: ∀ y, ∑ x,ρ y x=1) (R:P → vb) :
    (∑ y,a y*dA s l a y) ≤
      2*(∑ y,t y*∑ x,ρ y x*|aG s l x y-R y|)+
      2*(∑ y,t y*fi s l (ρ y) a)+2*fi s l t a:= by
  have hlast:= kb s hs l hl a a t ha0 ha (ha.trans ht.symm)
  rw [sn s l a t] at hlast
  have hy (y:P) :dA s l a y≤
      2*(∑ x,ρ y x*|aG s l x y-R y|)+2*fi s l (ρ y) a:= by
    have h1:= nh s hs l hl a (ρ y) ha0 (hρ0 y) ha (hρ y) y
    rw [sn s l a (ρ y)] at h1
    exact h1.trans (xo (pz s l (ρ y) (hρ0 y) (hρ y) y (R y)) xP)
  have hsum:= ve (s:= uZ) (fun y _=> va (hy y) (ht0 y))
  have he: (∑ y,t y*(2*(∑ x,ρ y x*|aG s l x y-R y|)+2*fi s l (ρ y) a)) =
      2*(∑ y,t y*∑ x,ρ y x*|aG s l x y-R y|)+2*(∑ y,t y*fi s l (ρ y) a) := by
    simp only [wB,vg]
    rw [vi,vi]
    congr 1 <;> exact vc wF (fun y _=> by ring)
  rw [he] at hsum
  linarith
end WeakPinned.bZ
end
end
end
end
end
end
end
end
end
end
end
end
end
-- CutGeometry
section
universe u1 u2 u3 u4 u5 u6 u7 u8 u9
section
section
open NumberField
section
open MeasureTheory
section
open MeasureTheory
open scoped ENNReal
section
open MeasureTheory NumberField
section
open MeasureTheory
section
open Filter
section
section
open Filter
section
open MeasureTheory
section
section
namespace WeakPinned.az.ap
open MeasureTheory
variable {P:Type u1} [vd P] [vh P]
variable (d:ap P)
def aR:u0 (u0 P) := by
  classical
  exact uZ.filter (fun C=> ∃ r:vb,C∈d.bH r)
lemma jP (C:u0 P) :C∈d.aR ↔ ∃ r:vb,C∈d.bH r:= by
  classical
  simp [aR]
lemma ml (r:vb) :d.bH r⊆d.aR:=
  fun C hC=> (d.jP C).mpr ⟨r,hC⟩
lemma lG:bZ.fg d.aR:= by
  intro C hC B hB
  obtain ⟨r,hr⟩ := (d.jP C).mp hC
  obtain ⟨t,ht⟩ := (d.jP B).mp hB
  by_cases hi:AC C B
  · exact yM (yM hi)
  · obtain ⟨x,hxC,hxB⟩ := Finset.not_disjoint_iff.mp hi
    rw [d.cL hr hxC,d.cL ht hxB]
    rcases Bk t r with h | h
    · exact z6 (d.iU h x)
    · exact yM (z6 (d.iU h x))
def ir (f:u0 P → vb) (C:u0 P) (r:vb) :vb:=
  if C∈d.bH r then f C else 0
def aA (f:u0 P → vb) (C:u0 P) :vb:= ∫ r,d.ir f C r
lemma pR (f:u0 P → vb) (C:u0 P) :vq (d.ir f C) :=
  (vX (fun s:u0 (u0 P) => if C∈s then f C else 0)).comp d.gR
lemma qm (f:u0 P → vb) (C:u0 P) (r:vb) : ‖d.ir f C r‖ ≤ |f C| := by
  unfold ir
  split_ifs <;> simp [vF,vU]
lemma oR (f:u0 P → vb) (hfu:f uZ=0)
    (hfs: ∀ x,f {x}=0) (C:u0 P) (r:vb) (hr:r∉xU (-d.bF) d.bF) :
    d.ir f C r=0:= by
  unfold ir
  split_ifs with hc
  · obtain ⟨x,rfl⟩ := (d.iV r C).mp hc
    rcases CD.mp hr with hlo | hhi
    · rw [d.e1 (xm (wn hlo)),hfu]
    · rw [d.gh (wn hhi),hfs]
  · rfl
lemma dJ (f:u0 P → vb) (hfu:f uZ=0)
    (hfs: ∀ x,f {x}=0) (C:u0 P) :vA (d.ir f C) := by
  exact cm (d.pR f C) (d.qm f C)
    (d.oR f hfu hfs C)
lemma ef (f:u0 P → vb) (hf: ∀ C,0≤f C) (C:u0 P) :
    0≤d.aA f C:= by
  apply xA
  intro r
  unfold ir
  split_ifs
  · exact hf C
  · exact xP
lemma oS (f:u0 P → vb) (C:u0 P) (hC:f C=0) :
    d.aA f C=0:= by simp [aA,ir,hC]
lemma oT (f:u0 P → vb) (C:u0 P) (hC:C∉d.aR) :
    d.aA f C=0:= by
  have hh (r:vb) :C∉d.bH r:= fun hc=> hC ((d.jP C).mpr ⟨r,hc⟩)
  simp [aA,ir,hh]
lemma gQ (f:u0 P → vb) (hfu:f uZ=0)
    (hfs: ∀ x,f {x}=0) (g:u0 P → vb) :
    (∫ r, ∑ C∈d.bH r,f C*g C) = ∑ C∈d.aR,d.aA f C*g C:= by
  have he (r:vb) : (∑ C∈d.bH r,f C*g C) =
      ∑ C∈d.aR,d.ir f C r*g C:= by
    simp only [ir,BS,wS,← wd]
    congr 1
    ext C
    simp only [vm]
    exact ⟨fun hc=> ⟨d.ml r hc,hc⟩,fun hc=> hc.2⟩
  simp only [he]
  rw [vI _ (fun C _=> (d.dJ f hfu hfs C).mul_const (g C))]
  exact vc wF (fun C _=> by rw [y8]; rfl)
lemma ff (hn:2≤uY P) (f:u0 P → vb)
    (hfs: ∀ C,C.card≤1 → f C=0) (hsym: ∀ C,f Cᶜ=f C) :
    (∑ C,d.av C*f C) = ∑ C∈d.aR,d.aA f C:= by
  have hu:f uZ=0:= by simpa using (hsym ∅).trans (hfs ∅ (by simp))
  rw [← d.dr hn f hfs]
  have he (r:vb) :d.cz f r=∑ C∈d.bH r,f C:= by
    simp only [d.kR,hsym,xC,wj,wQ]
  simp only [he]
  simpa using d.gQ f hu (fun x=> hfs {x} (by simp)) (fun _=> 1)
lemma n0 (p:P → vb) (w:vb → vb) (η:vb)
    (hws: ∀ u, ¬(η≤u ∧ η≤1-u) → w u=0) (C:u0 P)
    (hC:0 < d.aA (fun B=> w (bZ.av p B)) C) :
    η≤bZ.av p C ∧ η≤1-bZ.av p C:= by
  by_contra hn
  have hz:= d.oS (fun B=> w (bZ.av p B)) C (hws _ hn)
  linarith
lemma kY (p:P → vb) (hp0: ∀ x,0≤p x) (hp: ∑ x,p x=1)
    (w:vb → vb) (hw: ∀ u,0≤w u) (η:vb) (hη:0≤η)
    (hws: ∀ u, ¬(η≤u ∧ η≤1-u) → w u=0) :
    η^3*(∑ C∈d.aR,d.aA (fun B=> w (bZ.av p B)) C) ≤
      ∑ y,p y*bZ.dA d.aR (d.aA (fun B=> w (bZ.av p B))) p y:= by
  exact bZ.oY d.aR d.lG _
    (fun C _=> d.ef _ (fun C=> hw _) C) p hp0 hp η hη
    (fun C _ hC=> d.n0 p w η hws C hC)
end WeakPinned.az.ap
namespace WeakPinned.az.ap
open MeasureTheory
variable {P:Type u2} [vd P] [vh P]
variable (d:ap P)
omit [vd P] [vh P] in
lemma gH (x y z:P) (hxy:x≠y) (hyz:y≠z) (hxz:x≠z)
    (hlt:d.au x y < d.au y z) :d.au x z=d.au x y:= by
  have h1:= d.th x y z hxy hyz hxz
  rw [Ce (xm hlt)] at h1
  apply w0 _ h1
  by_contra! hn
  have h2:= d.th x z y hxz hyz.symm hxy
  rw [d.symm z y] at h2
  exact (CA hn hlt).not_ge h2
def bT (x y:P) (u:vb) :u0 P:=
  uZ.filter (fun z=> z=y ∨ (z≠x ∧ u≤d.au y z-d.au x z))
lemma n2 (x y:P) (hxy:x≠y) (u:vb) (hu:0 < u) :
    d.bT x y u=d.bq (d.au x y+u) y:= by
  ext z
  simp only [bT,vm,vG,wX,cl,cr]
  by_cases hzy:z=y
  · simp [hzy]
  by_cases hzx:z=x
  · subst z
    have hlt: ¬d.au x y+u≤d.au y x:= by rw [d.symm y x]; linarith
    simp [hxy,hxy.symm,hlt]
  · simp only [hzx,ne_eq,zi,yQ,wX,Ak (a:=y) (b:=z),hzy]
    constructor
    · intro h
      have hlt:d.au x z < d.au z y:= by rw [d.symm z y]; linarith
      have he:= d.gH x z y (yL hzx) hzy hxy hlt
      linarith
    · intro h
      have hlt:d.au x y < d.au y z:= by linarith
      rw [d.gH x y z hxy (yL hzy) (yL hzx) hlt]
      linarith
lemma j3 (x y:P) (hxy:x≠y) (u:vb) (hu:u < 0)
    (hne: ∀ z,u≠d.au x y-d.au x z) :
    (d.bT x y u)ᶜ=d.bq (d.au x y-u) x:= by
  ext z
  simp only [AT,bT,vm,vG,wX,cl,cr]
  by_cases hzx:z=x
  · subst z
    simp [hxy]
  by_cases hzy:z=y
  · subst z
    have hlt: ¬d.au x y-u≤d.au x y:= by linarith
    simp [hxy,hxy.symm,hlt]
  · simp only [hzy,zi,ne_eq,yQ,wX,Ak (a:=x) (b:=z),hzx,zk]
    constructor
    · intro h
      have hlt:d.au y z < d.au z x:= by rw [d.symm z x]; linarith
      have he:= d.gH y z x (yL hzy) hzx hxy.symm hlt
      rw [d.symm y x] at he
      linarith
    · intro h
      have hlt:d.au y x < d.au x z:= by rw [d.symm y x]; linarith
      have he:= d.gH y x z hxy.symm (yL hzx) (yL hzy) hlt
      rw [d.symm y x] at he
      have hn:= hne z
      rw [he]
      rcases lt_or_eq_of_le h with h | h
      · linarith
      · exfalso
        apply hn
        linarith
lemma tu (p:P → vb) (hp: ∑ x,p x=1) (C:u0 P) :
    bZ.av p Cᶜ=1-bZ.av p C:= by
  have hh:= Finset.sum_add_sum_compl C p
  simp only [bZ.av]
  rw [hp] at hh
  linarith
lemma fq (p:P → vb) (hp: ∑ x,p x=1) (w:vb → vb)
    (hw: ∀ u,w (1-u)=w u) (x y:P) (hxy:x≠y) :
    ∀ᵐ u:vb,w (bZ.av p (d.bT x y u)) =
      (if d.au x y < d.au x y+u then w (bZ.av p (d.bq (d.au x y+u) y)) else 0)+
      (if d.au x y < d.au x y-u then w (bZ.av p (d.bq (d.au x y-u) x)) else 0) := by
  have hn: ∀ᵐ u:vb, ∀ z:P,u≠d.au x y-d.au x z:=
    ae_all_iff.mpr (fun z=> AP.ae_ne _)
  filter_upwards [hn,AP.ae_ne (0:vb)] with u hne hu
  rcases lt_or_gt_of_ne hu with hu | hu
  · have he:= d.j3 x y hxy u hu hne
    have hm:= tu p hp (d.bT x y u)
    rw [he] at hm
    rw [wW (by linarith),wH (by linarith),xX,hm,hw]
  · rw [d.n2 x y hxy u hu,wH (by linarith),wW (by linarith),wQ]
end WeakPinned.az.ap
namespace WeakPinned.az.ap
open MeasureTheory
variable {P:Type u3} [vd P] [vh P]
variable (d:ap P)
def cK (f:u0 P → vb) (a:vb) (x:P) (r:vb) :vb:=
  if a < r then f (d.bq r x) else 0
omit [vh P] in
lemma mK (f:u0 P → vb) (a:vb) (x:P) :
    vq (d.cK f a x) := by
  apply zg (CZ vE xt)
  · exact (vX f).comp (d.eJ x)
  · exact vE
omit [vh P] in
lemma d3 (f:u0 P → vb) (hfs: ∀ x,f {x}=0)
    (a:vb) (ha: -d.bF≤a) (x:P) :vA (d.cK f a x) := by
  apply cm (d.mK f a x)
      (C:=∑ C:u0 P, |f C|) (a:= -d.bF) (b:=d.bF)
  · intro r
    unfold cK
    split_ifs
    · simpa only [vF] using (yn (s:=uZ) (f:=fun C:u0 P=> |f C|)
        (fun _ _=> vU _) (vG (d.bq r x)))
    · simpa using vp (fun C (_:C∈ (uZ:u0 (u0 P))) => vU (f C))
  · intro r hr
    rcases CD.mp hr with hlo | hhi
    · have hh: ¬a < r:= by have:= wn hlo; linarith
      simp [cK,hh]
    · simp [cK,d.gh (wn hhi) x,hfs]
lemma oC (f:u0 P → vb) (r:vb) (x y:P) (hxy:x≠y) :
    (∑ C∈d.bH r,f C*|bZ.i7 C x-bZ.i7 C y|) =
      d.cK f (d.au x y) x r+d.cK f (d.au x y) y r:= by
  have hmem (z:P) (C:u0 P) (hC:C∈d.bH r) :z∈C ↔ C=d.bq r z:=
    ⟨fun hz=> d.cL hC hz,fun he=> by rw [he]; exact d.c0 r z⟩
  by_cases hr:r≤d.au x y
  · have hce:d.bq r x=d.bq r y:= d.ed (yM hr)
    have hz: ∑ C∈d.bH r,f C*|bZ.i7 C x-bZ.i7 C y|=0:= by
      apply ws
      intro C hC
      have hm:x∈C ↔ y∈C:= by rw [hmem x C hC,hmem y C hC,hce]
      simp only [bZ.i7,hm,xC,x3,v9]
    simp [hz,cK,BW.mpr hr]
  · have hlt:d.au x y < r:= wn hr
    have hns: ¬d.cr r x y:= by simpa [cr,hxy] using hr
    have he (C:u0 P) (hC:C∈d.bH r) :
        f C*|bZ.i7 C x-bZ.i7 C y| =
          (if C=d.bq r x then f (d.bq r x) else 0)+
          (if C=d.bq r y then f (d.bq r y) else 0) := by
      by_cases hx:x∈C <;> by_cases hy:y∈C
      · have hc:= d.cL hC hx
        have hh:d.cr r x y:= by rwa [hc,d.cl] at hy
        exact (hns hh).elim
      · have hc:= (hmem x C hC).mp hx
        have hn:C≠d.bq r y:= fun h=> hy ((hmem y C hC).mpr h)
        simp only [bZ.i7,wH hx,wW hy,y1,abs_one,w8,wH hc,wW hn,wQ]
        rw [hc]
      · have hc:= (hmem y C hC).mp hy
        have hn:C≠d.bq r x:= fun h=> hx ((hmem x C hC).mpr h)
        simp only [bZ.i7,wW hx,wH hy,AN,Ai,abs_one,w8,wH hc,wW hn,xX]
        rw [hc]
      · have hn1:C≠d.bq r x:= fun h=> hx ((hmem x C hC).mpr h)
        have hn2:C≠d.bq r y:= fun h=> hy ((hmem y C hC).mpr h)
        simp [bZ.i7,hx,hy,hn1,hn2]
    rw [vc wF he,vg]
    simp [d.c2,cK,hlt]
lemma i2 (f:u0 P → vb) (hfu:f uZ=0)
    (hfs: ∀ x,f {x}=0) (x y:P) (hxy:x≠y) :
    bZ.aG d.aR (d.aA f) x y=
      (∫ r,d.cK f (d.au x y) x r)+(∫ r,d.cK f (d.au x y) y r) := by
  rw [bZ.aG,← d.gQ f hfu hfs (fun C=> |bZ.i7 C x-bZ.i7 C y|)]
  simp only [d.oC f _ x y hxy]
  exact v1 (d.d3 f hfs _ (yW.mp (d.b1 x y)).1 x)
    (d.d3 f hfs _ (yW.mp (d.b1 x y)).1 y)
end WeakPinned.az.ap
namespace WeakPinned.az.ap
open MeasureTheory
variable {P:Type u4} [vd P] [vh P]
variable (d:ap P)
lemma rg (p:P → vb) (hp: ∑ x,p x=1) (w:vb → vb)
    (hwu:w 1=0) (hws: ∀ x,w (p x)=0) (hwsym: ∀ u,w (1-u)=w u)
    (x y:P) (hxy:x≠y) :
    bZ.aG d.aR (d.aA (fun C=> w (bZ.av p C))) x y=
      ∫ u,w (bZ.av p (d.bT x y u)) := by
  let f:u0 P → vb:= fun C=> w (bZ.av p C)
  have hfu:f uZ=0:= by simpa [f,bZ.av,hp] using hwu
  have hfs: ∀ z,f {z}=0:= by intro z; simpa [f,bZ.av] using hws z
  have hi (z:P) := d.d3 f hfs (d.au x y)
    (yW.mp (d.b1 x y)).1 z
  have hiY:vA (fun u=> d.cK f (d.au x y) y (d.au x y+u)) := by
    exact ((measurePreserving_add_left AP (d.au x y)).integrable_comp (hi y).aestronglyMeasurable).mpr (hi y)
  have hiX:vA (fun u=> d.cK f (d.au x y) x (d.au x y-u)) :=
    (y3 _ _).mpr (hi x)
  rw [d.i2 f hfu hfs x y hxy]
  have he:= wY (d.fq p hp w hwsym x y hxy)
  change (∫ u,w (bZ.av p (d.bT x y u))) =
    ∫ u,d.cK f (d.au x y) y (d.au x y+u)+d.cK f (d.au x y) x (d.au x y-u) at he
  rw [he,v1 hiY hiX,integral_add_left_eq_self,Aw]
  exact add_comm _ _
end WeakPinned.az.ap
namespace WeakPinned.nV
open MeasureTheory
open scoped NNReal
variable {P:Type u5} [vd P]
def fp (a u:vb) :vb:= if u≤a then 1 else 0
def sr (b:vb) (p:P → vb) (f:P → vb) (u:vb) :vb:= b+∑ z,p z*fp (f z) u
lemma qJ (a:vb) :vq (fp a) := by
  exact zg (xq xt vE) vE vE
lemma mL (b:vb) (p f:P → vb) :vq (sr b p f) :=
  vE.add (B0 _ (fun _z _=> vE.mul (qJ _)))
lemma qR (a b u:vb) : |fp a u-fp b u| =
    if Bo a b < u ∧ u≤y0 a b then 1 else 0:= by
  unfold fp
  rcases Bk a b with h | h
  · rw [Ce h,xW h]
    by_cases hua:u≤a
    · have hub:u≤b:= hua.trans h
      simp [hua,hub,BW.mpr hua]
    · have hau:a < u:= wn hua
      by_cases hub:u≤b <;> simp [hua,hub,hau]
  · rw [min_eq_right h,xH h]
    by_cases hub:u≤b
    · have hua:u≤a:= hub.trans h
      simp [hua,hub,BW.mpr hub]
    · have hbu:b < u:= wn hub
      by_cases hua:u≤a <;> simp [hua,hub,hbu]
lemma fz (a b:vb) : (fun u=> |fp a u-fp b u|) =
    (xg (Bo a b) (y0 a b)).indicator (fun _:vb=> 1) := by
  funext u
  simp [qR,xk]
lemma e8 (a b:vb) :vA (fun u=> |fp a u-fp b u|) := by
  rw [fz,xM xi]
  exact xI (by rw [xQ]; exact wO)
lemma ka (a b:vb) : (∫ u, |fp a u-fp b u|) = |a-b| := by
  rw [fz,x6 xi]
  simp only [xu,Measure.restrict_apply_univ,x8,w8,y5,xQ]
  rw [wE (yd.mpr (min_le_max (a:=a) (b:=b)))]
  rcases Bk a b with hh | hh
  · simp [xW hh,Ce hh,Bv (Ay.mpr hh)]
  · simp [xH hh,min_eq_right hh,vS (yd.mpr hh)]
lemma mH (b:vb) (p f g:P → vb) (hp: ∀ z,0≤p z) (u:vb) :
    |sr b p f u-sr b p g u| ≤ ∑ z,p z*|fp (f z) u-fp (g z) u| := by
  have he:sr b p f u-sr b p g u=∑ z,p z*(fp (f z) u-fp (g z) u) := by
    simp only [sr,yD,vy]
    ring
  rw [he]
  calc
    _≤ ∑ z, |p z*(fp (f z) u-fp (g z) u)| := wk _ _
    _=_:= by simp only [yb,vS (hp _)]
lemma mI (b:vb) (p f g:P → vb) (hp: ∀ z,0≤p z)
    (w:vb → vb) (Λ:ℝ≥0) (hw:Bq Λ w) :
    (∫ u, |w (sr b p f u)-w (sr b p g u)|) ≤ (Λ:vb)*∑ z,p z*|f z-g z| := by
  let h:vb → vb:= fun u=> (Λ:vb)*∑ z,p z*|fp (f z) u-fp (g z) u|
  have hi:vA h:= (vv (s:=uZ)
    (fun z _=> (e8 (f z) (g z)).const_mul (p z))).const_mul _
  have hb (u:vb) : |w (sr b p f u)-w (sr b p g u)| ≤h u:= by
    have hh:= hw.norm_sub_le (sr b p f u) (sr b p g u)
    simp only [vF] at hh
    exact hh.trans (va (mH b p f g hp u) Λ.coe_nonneg)
  have hm:vq (fun u=> |w (sr b p f u)-w (sr b p g u)|) :=
    ((hw.continuous.measurable.comp (mL b p f)).sub
      (hw.continuous.measurable.comp (mL b p g))).abs
  have hi':= hi.mono' hm.aestronglyMeasurable (vr (fun u=> by
    simpa only [vF,abs_abs] using hb u))
  calc
    _≤ ∫ u,h u:= wP hi' hi hb
    _=_:= by
      simp only [h,vH]
      rw [vI _ (fun z _=> (e8 (f z) (g z)).const_mul (p z))]
      simp only [vH,ka]
end WeakPinned.nV
namespace WeakPinned.az.ap
open MeasureTheory
variable {P:Type u6} [vd P] [vh P]
variable (d:ap P)
omit [vh P] in
lemma l3 (f:u0 P → vb) (hfu:f uZ=0)
    (hfs: ∀ x,f {x}=0) (x:P) :vA (fun r=> f (d.bq r x)) := by
  apply cm ((vX f).comp (d.eJ x))
    (C:=∑ C:u0 P, |f C|) (a:= -d.bF) (b:=d.bF)
  · intro r
    simpa only [wr,vF] using (yn (s:=uZ) (f:=fun C:u0 P=> |f C|)
      (fun _ _=> vU _) (vG (d.bq r x)))
  · intro r hr
    change f (d.bq r x)=0
    rcases CD.mp hr with hlo | hhi
    · rw [d.e1 (xm (wn hlo)),hfu]
    · rw [d.gh (wn hhi),hfs]
lemma ng (f:u0 P → vb) (hfu:f uZ=0)
    (hfs: ∀ x,f {x}=0) (y:P) :
    bZ.a7 d.aR (d.aA f) y= ∫ r,f (d.bq r y) := by
  rw [bZ.a7,← d.gQ f hfu hfs (fun C=> bZ.i7 C y)]
  apply wY
  apply vr
  intro r
  have he (C:u0 P) (hC:C∈d.bH r) :f C*bZ.i7 C y=
      if C=d.bq r y then f (d.bq r y) else 0:= by
    by_cases hy:y∈C
    · have hc:= d.cL hC hy
      subst C
      simp [bZ.i7,d.c0]
    · have hn:C≠d.bq r y:= fun h=> hy (h ▸ d.c0 r y)
      simp [bZ.i7,hy,hn]
  change (∑ C∈d.bH r,f C*bZ.i7 C y)=f (d.bq r y)
  rw [vc wF he]
  simp [d.c2]
lemma jw (p:P → vb) (hp: ∑ x,p x=1) (w:vb → vb)
    (hws: ∀ x,w (p x)=0) (hwsym: ∀ u,w (1-u)=w u)
    (x y:P) (hxy:x≠y) :vA (fun u=> w (bZ.av p (d.bT x y u))) := by
  let f:u0 P → vb:= fun C=> w (bZ.av p C)
  have hfs: ∀ z,f {z}=0:= by intro z; simpa [f,bZ.av] using hws z
  have hi (z:P) := d.d3 f hfs (d.au x y)
    (yW.mp (d.b1 x y)).1 z
  have hiY:vA (fun u=> d.cK f (d.au x y) y (d.au x y+u)) :=
    ((measurePreserving_add_left AP (d.au x y)).integrable_comp (hi y).aestronglyMeasurable).mpr (hi y)
  have hiX:vA (fun u=> d.cK f (d.au x y) x (d.au x y-u)) :=
    (y3 _ _).mpr (hi x)
  apply (hiY.add hiX).congr
  filter_upwards [d.fq p hp w hwsym x y hxy] with u hu
  exact hu.symm
end WeakPinned.az.ap
namespace WeakPinned.nV
open MeasureTheory az
open scoped NNReal
variable {P:Type u7} [vd P] [vh P]
def dp (p:P → vb) (x y z:P) :vb:= if z=x ∨ z=y then 0 else p z
omit [vd P] in
lemma sb (p:P → vb) (hp: ∀ z,0≤p z) (x y z:P) :0≤dp p x y z:= by
  unfold dp
  split_ifs <;> simp [hp]
lemma ew (p:P → vb) (C:u0 P) :bZ.av p C=∑ z,if z∈C then p z else 0:= by
  simp [bZ.av]
lemma i4 (d:ap P) (p:P → vb) (x y:P) (hxy:x≠y) (u:vb) :
    bZ.av p (d.bT x y u)=
      sr (p y) (dp p x y) (fun z=> d.au y z-d.au x z) u:= by
  rw [ew]
  have he (z:P) : (if z∈d.bT x y u then p z else 0)=
      (if z=y then p y else 0)+dp p x y z*fp (d.au y z-d.au x z) u:= by
    by_cases hy:z=y
    · subst z; simp [ap.bT,dp]
    by_cases hx:z=x
    · subst z; simp [ap.bT,dp,hxy]
    · simp [ap.bT,dp,fp,hx,hy,Ba]
  simp only [he,vg]
  simp [sr]
lemma ph (d:ap P) (p:P → vb) (x y:P) (hx:p x=0) (hxy:x≠y) (c u:vb) :
    bZ.av p (d.bq (u-c) y)=sr (p y) (dp p x y) (fun z=> d.au y z+c) u:= by
  rw [ew]
  have he (z:P) : (if z∈d.bq (u-c) y then p z else 0)=
      (if z=y then p y else 0)+dp p x y z*fp (d.au y z+c) u:= by
    by_cases hy:z=y
    · subst z; simp [dp,d.c0]
    by_cases hz:z=x
    · subst z; simp [dp,hx,hxy]
    · have hh:u-c≤d.au y z ↔ u≤d.au y z+c:= by constructor <;> intro hh <;> linarith
      simp [ap.cl,ap.cr,dp,fp,hz,hy,yL hy,hh,Ba]
  simp only [he,vg]
  simp [sr]
lemma lN (d d':ap P) (p:P → vb) (hp0: ∀ z,0≤p z) (hp: ∑ z,p z=1)
    (w:vb → vb) (Λ:ℝ≥0) (hw:Bq Λ w)
    (hwu:w 1=0) (hws: ∀ z,w (p z)=0) (hwsym: ∀ u,w (1-u)=w u)
    (x y:P) (hpx:p x=0) (hxy:x≠y) (c:vb) :
    |bZ.aG d.aR (d.aA (fun C=> w (bZ.av p C))) x y-
      bZ.a7 d'.aR (d'.aA (fun C=> w (bZ.av p C))) y| ≤
      (Λ:vb)*∑ z,dp p x y z*|d.au y z-d.au x z-(d'.au y z+c)| := by
  let f:u0 P → vb:= fun C=> w (bZ.av p C)
  have hfu:f uZ=0:= by simpa [f,bZ.av,hp] using hwu
  have hfs: ∀ z,f {z}=0:= by intro z; simpa [f,bZ.av] using hws z
  let a:= sr (p y) (dp p x y) (fun z=> d.au y z-d.au x z)
  let b:= sr (p y) (dp p x y) (fun z=> d'.au y z+c)
  have hia:vA (fun u=> w (a u)) := by
    simpa only [i4 d p x y hxy] using
      d.jw p hp w hws hwsym x y hxy
  have hib0:= d'.l3 f hfu hfs y
  have hib:vA (fun u=> w (b u)) := by
    have hh:= ((measurePreserving_add_right AP (-c)).integrable_comp hib0.aestronglyMeasurable).mpr hib0
    simpa only [wr,f,← x5,ph d' p x y hpx hxy c] using hh
  have he: (∫ u,w (b u))=bZ.a7 d'.aR (d'.aA f) y:= by
    rw [d'.ng f hfu hfs y]
    have hh:= integral_add_right_eq_self (μ:=AP) (fun r=> f (d'.bq r y)) (-c)
    simpa only [f,← x5,ph d' p x y hpx hxy c] using hh
  rw [d.rg p hp w hwu hws hwsym x y hxy,← he]
  simp only [i4 d p x y hxy]
  change |(∫ u,w (a u))-(∫ u,w (b u))| ≤_
  rw [← yV hia hib]
  calc
    _≤ ∫ u, |w (a u)-w (b u)| := by simpa only [vF] using ys (fun u=> w (a u)-w (b u))
    _≤_:= mI (p y) (dp p x y) _ _ (sb p hp0 x y) w Λ hw
end WeakPinned.nV
namespace WeakPinned.aT
variable {K:Type u8} [xF K]
lemma tw (v:Ao K vb) (a b c d z w t:K)
    (hc:c≠a) (hz:z≠a) (hcz:c≠z) (ht:t≠0)
    (hcd: (c-a)*(d-b)=t) (hzw: (z-a)*(w-b)=t) :
    -vj (v (w-d)) = -vj (v (c-z))+vj (v (z-a))-
      vj (v t)+vj (v (c-a)) := by
  rw [pb a b c d z w t hc hz hcd hzw,
    map_div₀,BU,BU,
    Real.log_div (zx (v.pos ht).ne' (v.pos (vN.mpr hcz)).ne')
      (zx (v.pos (vN.mpr hz)).ne' (v.pos (vN.mpr hc)).ne'),
    ya (v.pos ht).ne' (v.pos (vN.mpr hcz)).ne',
    ya (v.pos (vN.mpr hz)).ne' (v.pos (vN.mpr hc)).ne']
  ring
lemma h7 (v:Ao K vb) (a b:K) :v (a-b)=v (b-a) := by
  rw [← neg_sub b a,map_neg_eq_map]
lemma lS {P:Type u9} (ab ad:P → K) (ai:vf ab)
    (aj:vf ad) (v:Ao K vb) (x y z:P)
    (hxy:x≠y) (hxz:x≠z) (hyz:y≠z) (t:K)
    (hy: (ab x-ab y)*(ad x-ad y)=t)
    (hz: (ab x-ab z)*(ad x-ad z)=t) :
    -vj (v (ad y-ad z)) = -vj (v (ab y-ab z))-
      (-vj (v (ab x-ab z)))-vj (v t)-(-vj (v (ab x-ab y))) := by
  have ht:t≠0:= by rw [← hy]; exact zx (vN.mpr (ai.ne hxy)) (vN.mpr (aj.ne hxy))
  have hh:= tw v (ab x) (ad x) (ab y) (ad y) (ab z) (ad z) t
    (ai.ne hxy.symm) (ai.ne hxz.symm) (ai.ne hyz) ht
    (by convert hy using 1; ring) (by convert hz using 1; ring)
  rw [h7 v (ad z) (ad y),h7 v (ab z) (ab x),
    h7 v (ab y) (ab x)] at hh
  linarith
end WeakPinned.aT
end
end
end
end
end
end
end
end
end
end
end
end
end
-- FiberTransport
section
universe u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
section
section
open NumberField
section
open MeasureTheory
section
open MeasureTheory
open scoped ENNReal
section
open MeasureTheory NumberField
section
open MeasureTheory
section
open Filter
section
section
open Filter
section
open MeasureTheory
section
section
namespace WeakPinned.az.ap
open MeasureTheory bZ
variable {P:Type u1} [vd P] [vh P]
variable (d:ap P)
lemma qy (f:u0 P → vb) (hfu:f uZ=0)
    (hfs: ∀ x,f {x}=0) (C:u0 P) :
    |d.aA f C|≤2*d.bF*|f C| := by
  rw [← vF,aA]
  apply (ys _).trans
  exact d7 d.fP (d.dJ f hfu hfs C).norm
    (d.qm f C) (fun r hr=> by rw [d.oR f hfu hfs C r hr,norm_zero])
lemma oB (f:u0 P → vb) (g:u0 P → vb) :
    (∑ C∈d.aR,d.aA f C*g C)=∑ C,d.aA f C*g C:= by
  exact zr (xL _) (fun C _ hC=> by rw [d.oT f C hC,wS])
lemma rU (f g:u0 P → vb) (C:u0 P) :
    d.aA (fun B=> f B*g B) C=d.aA f C*g C:= by
  unfold aA
  rw [← y8]
  congr 1
  funext r
  simp only [ir,BS,wS]
lemma f5 (f g:u0 P → vb)
    (hfu:f uZ=0) (hfs: ∀ x,f {x}=0)
    (hgu:g uZ=0) (hgs: ∀ x,g {x}=0) (C:u0 P) :
    |d.aA f C-d.aA g C|≤d.aA (fun B=> |f B-g B|) C:= by
  rw [aA,aA,← yV (d.dJ f hfu hfs C) (d.dJ g hgu hgs C)]
  rw [← vF]
  apply (ys _).trans_eq
  congr 1
  funext r
  simp only [ir,vF]
  split_ifs <;> simp
lemma ku (f g:u0 P → vb)
    (hfu:f uZ=0) (hfs: ∀ x,f {x}=0)
    (hgu:g uZ=0) (hgs: ∀ x,g {x}=0) (x y:P) :
    |aG d.aR (d.aA f) x y-aG d.aR (d.aA g) x y|≤
      ∑ C∈d.aR,d.aA (fun B=> |f B-g B|) C:= by
  unfold aG
  rw [← vy]
  apply (wk _ _).trans
  apply ve
  intro C hC
  rw [← CP,yb,abs_abs]
  have hi: |i7 C x-i7 C y|≤1:= by unfold i7; split_ifs <;> norm_num
  have h1:= vu (d.f5 f g hfu hfs hgu hgs C) (vU (i7 C x-i7 C y))
  exact h1.trans (by simpa using va hi (d.ef _ (fun B=> vU _) C))
lemma nB (f g:u0 P → vb)
    (hfu:f uZ=0) (hfs: ∀ x,f {x}=0)
    (hgu:g uZ=0) (hgs: ∀ x,g {x}=0) (y:P) :
    |a7 d.aR (d.aA f) y-a7 d.aR (d.aA g) y|≤
      ∑ C∈d.aR,d.aA (fun B=> |f B-g B|) C:= by
  unfold a7
  rw [← vy]
  apply (wk _ _).trans
  apply ve
  intro C hC
  rw [← CP,yb]
  have hi: |i7 C y|≤1:= by unfold i7; split_ifs <;> norm_num
  have h1:= vu (d.f5 f g hfu hfs hgu hgs C) (vU (i7 C y))
  exact h1.trans (by simpa using va hi (d.ef _ (fun B=> vU _) C))
lemma py (f:u0 P → vb) (p a:P → vb) :
    fi d.aR (d.aA f) p a=
      ∑ C∈d.aR,d.aA (fun B=> f B*|bZ.av p B-bZ.av a B|) C:= by
  simp only [fi,d.rU]
variable {Ω:Type u2} [vt Ω] (D:Ω → ap P)
    (hD: ∀ x y,vq (fun ω=> (D ω).au x y))
include hD
lemma jc (f:u0 P → vb) (C:u0 P) :
    vq (fun ω=> (D ω).aA f C) := by
  have hm:vq (fun p:Ω×vb=> (D p.1).ir f C p.2) :=
    (vX (fun s:u0 (u0 P) => if C∈s then f C else 0)).comp
    (eA (P:=P) (Ω:=Ω×vb) (fun p:Ω×vb=> D p.1)
      (fun x y=> (hD x y).comp vW) xN v8)
  exact hm.stronglyMeasurable.integral_prod_right.measurable
lemma i8 {μ:vs Ω}
    (hi: ∀ x y,vA (fun ω=> (D ω).au x y) μ)
    (f:u0 P → vb) (hfu:f uZ=0) (hfs: ∀ x,f {x}=0) (C:u0 P) :
    vA (fun ω=> (D ω).aA f C) μ:= by
  apply (((dq D hi).const_mul 2).mul_const |f C|).mono'
    (jc D hD f C).aestronglyMeasurable
  exact vr (fun ω=> (D ω).qy f hfu hfs C)
lemma gb {μ:vs Ω}
    (hi: ∀ x y,vA (fun ω=> (D ω).au x y) μ)
    (f g:u0 P → vb) (hfu:f uZ=0) (hfs: ∀ x,f {x}=0) :
    vA (fun ω=> ∑ C∈ (D ω).aR, (D ω).aA f C*g C) μ:= by
  simp only [oB]
  exact vv _ (fun C _=> (i8 D hD hi f hfu hfs C).mul_const (g C))
lemma eH {μ:vs Ω}
    (hi: ∀ x y,vA (fun ω=> (D ω).au x y) μ)
    (f:u0 P → vb) (hfu:f uZ=0) (hfs: ∀ x,f {x}=0) (x y:P) :
    vA (fun ω=> aG (D ω).aR ((D ω).aA f) x y) μ:=
  gb D hD hi f (fun B=> |i7 B x-i7 B y|) hfu hfs
lemma ev {μ:vs Ω}
    (hi: ∀ x y,vA (fun ω=> (D ω).au x y) μ)
    (f:u0 P → vb) (hfu:f uZ=0) (hfs: ∀ x,f {x}=0) (y:P) :
    vA (fun ω=> a7 (D ω).aR ((D ω).aA f) y) μ:=
  gb D hD hi f (fun B=> i7 B y) hfu hfs
end WeakPinned.az.ap
namespace WeakPinned.bZ
lemma jn (δ:vb) :Bq 1 (cs δ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simpa only [yt,Bh,wM] using m3 δ x y
end WeakPinned.bZ
namespace WeakPinned.bA
open az MeasureTheory aC bZ
variable {P:Type u3} [vd P] [vh P]
variable {K:Type u4} [xF K] [vD K]
variable (ab ad:P → K) (ai:vf ab) (aj:vf ad)
include ai aj
lemma oL (v:vx K) (x y z:P)
    (hxy:x≠y) (hxz:x≠z) (hyz:y≠z) (t:K)
    (hy: (ab x-ab y)*(ad x-ad y)=t) (hz: (ab x-ab z)*(ad x-ad z)=t) :
    (fun ω=> (bu ab v ω).au y z-(bu ab v ω).au x z-
      ((bu ad v ω).au y z+(vj (v t)-vj (v (ab x-ab y))))) =ᵐ[a6.aN]
    (fun ω=> a6.cH ω (v.embedding (ab y)) (v.embedding (ab z))-
      a6.cH ω (v.embedding (ab x)) (v.embedding (ab z))-
      a6.cH ω (v.embedding (ad y)) (v.embedding (ad z))) := by
  have he:= aT.lS ab ad ai aj v.val x y z hxy hxz hyz t hy hz
  filter_upwards [dH ab ai v hyz,dH ab ai v hxz,dH ad aj v hyz] with ω ha hb hc
  rw [ha,hb,hc]
  simp only [a6.cH,← AI,yT]
  change -vj (v (ad y-ad z)) = -vj (v (ab y-ab z)) -
    -vj (v (ab x-ab z)) - vj (v t) - -vj (v (ab x-ab y)) at he
  linarith
lemma k1 (v:vx K) (x y z:P)
    (hxy:x≠y) (hxz:x≠z) (hyz:y≠z) (t:K)
    (hy: (ab x-ab y)*(ad x-ad y)=t) (hz: (ab x-ab z)*(ad x-ad z)=t) :
    (∫ ω, |(bu ab v ω).au y z-(bu ab v ω).au x z-
      ((bu ad v ω).au y z+(vj (v t)-vj (v (ab x-ab y))))| ∂a6.aN)≤12:= by
  have ux:= oL ab ad ai aj v x y z hxy hxz hyz t hy hz
  have heq:= wY (ux.fun_comp (abs:vb → vb))
  dsimp only [wr] at heq
  rw [heq]
  have ha:= a6.bn (bN ab ai v hyz)
  have hb:= a6.bn (bN ab ai v hxz)
  have hc:= a6.bn (bN ad aj v hyz)
  have hh:= wP ((ha.sub hb).sub hc).abs ((ha.abs.add hb.abs).add hc.abs) (fun ω=>
    (BQ _ _).trans (xo (BQ _ _) xP))
  dsimp only [BL,wG] at hh
  have t4:= v1 (ha.abs.add hb.abs) hc.abs
  have tX:= v1 ha.abs hb.abs
  dsimp only [wG] at t4 tX
  rw [t4,tX] at hh
  have h1:= a6.eb (bN ab ai v hyz)
  have h2:= a6.eb (bN ab ai v hxz)
  have h3:= a6.eb (bN ad aj v hyz)
  linarith
lemma q8 (v:vx K) (p:P → vb)
    (hp0: ∀ z,0≤p z) (hp: ∑ z,p z=1) (x y:P) (hpx:p x=0) (hpy:p y≠0)
    (t:K) (ht: ∀ z,p z≠0 → (ab x-ab z)*(ad x-ad z)=t)
    (δ:vb) (hδ:0≤δ) (hps: ∀ z,p z≤δ) :
    (∫ ω, |aG (bu ab v ω).aR ((bu ab v ω).aA (fun C=> cs δ (av p C))) x y-
      a7 (bu ad v ω).aR ((bu ad v ω).aA (fun C=> cs δ (av p C))) y| ∂a6.aN)≤12:= by
  have hxy:x≠y:= fun hh=> hpy (hh ▸ hpx)
  let f:u0 P → vb:= fun C=> cs δ (av p C)
  have hfu:f uZ=0:= by simp only [f,av,hp]; exact dY (by linarith)
  have hfs (z) :f {z}=0:= by simp only [f,av,xR]; exact cf (hps z)
  have hl:= ap.eH (bu ab v) (bG ab ai v) (aU ab ai v) f hfu hfs x y
  have hr:= ap.ev (bu ad v) (bG ad aj v) (aU ad aj v) f hfu hfs y
  let c:= vj (v t)-vj (v (ab x-ab y))
  let E:a6.a8 → vb:= fun ω=> ∑ z,nV.dp p x y z*
    |(bu ab v ω).au y z-(bu ab v ω).au x z-((bu ad v ω).au y z+c)|
  have uq (z:P) :vA (fun ω=> nV.dp p x y z*
    |(bu ab v ω).au y z-(bu ab v ω).au x z-((bu ad v ω).au y z+c)|) a6.aN:=
    ((((aU ab ai v y z).sub (aU ab ai v x z)).sub
      ((aU ad aj v y z).add (vM c))).abs.const_mul _)
  have hi:vA E a6.aN:= vv _ (fun z _=> uq z)
  have hh:= wP (hl.sub hr).abs hi (fun ω=> by
    simpa only [f,E,BL,Bh,wM] using nV.lN
      (bu ab v ω) (bu ad v ω) p hp0 hp (cs δ) 1 (jn δ)
      (dY (by linarith)) (fun z=> cf (hps z)) (kS δ) x y hpx hxy c)
  apply hh.trans
  unfold E
  rw [vI uZ (fun z _=> uq z)]
  simp only [vH]
  apply Ad (ve (fun z _=> show nV.dp p x y z*_≤12*p z from ?_))
    (by rw [← vi,hp,w8])
  by_cases hzx:z=x
  · subst z; simp [nV.dp,hpx]
  by_cases hzy:z=y
  · subst z; simp only [nV.dp,or_true,xr,wS]; exact vk (by norm_num) (hp0 y)
  by_cases hpz:p z=0
  · simp [nV.dp,hzx,hzy,hpz]
  · simp only [nV.dp,hzx,hzy,or_self,xr]
    have he:= k1 ab ad ai aj v x y z hxy (yL hzx) (yL hzy) t (ht y hpy) (ht z hpz)
    dsimp [c]
    simpa [xn] using va he (hp0 z)
end WeakPinned.bA
section
namespace WeakPinned.bA
open az MeasureTheory aC bZ
variable {P:Type u5} [vd P] [vh P]
variable {K:Type u6} [xF K] [vD K]
variable (ab ad:P → K) (ai:vf ab) (aj:vf ad)
include ai aj
lemma pF (v:vQ K) (p:P → vb)
    (hp0: ∀ z,0≤p z) (hp: ∑ z,p z=1) (x y:P) (hpx:p x=0) (hpy:p y≠0)
    (t:K) (ht: ∀ z,p z≠0 → (ab x-ab z)*(ad x-ad z)=t)
    (δ:vb) (hδ:0≤δ) (hps: ∀ z,p z≤δ) :
    |aG (bb ab ai v).aR ((bb ab ai v).aA (fun C=> cs δ (av p C))) x y-
      a7 (bb ad aj v).aR ((bb ad aj v).aA (fun C=> cs δ (av p C))) y|≤0:= by
  have hxy:x≠y:= fun hh=> hpy (hh ▸ hpx)
  let c:= vj (v t)-vj (v (ab x-ab y))
  have hh:= nV.lN (bb ab ai v) (bb ad aj v) p hp0 hp (cs δ) 1
    (jn δ) (dY (by linarith)) (fun z=> cf (hps z))
    (kS δ) x y hpx hxy c
  simp only [Bh,wM] at hh
  apply hh.trans
  apply le_of_eq
  apply ws
  intro z _
  by_cases hxz:x=z
  · subst z; simp [nV.dp]
  by_cases hyz:y=z
  · subst z; simp [nV.dp]
  by_cases hpz:p z=0
  · simp [nV.dp,hpz]
  · have he:= aT.lS ab ad ai aj v.val x y z hxy hxz hyz t (ht y hpy) (ht z hpz)
    change -vj (v (ad y-ad z)) = -vj (v (ab y-ab z)) -
      -vj (v (ab x-ab z)) - vj (v t) - -vj (v (ab x-ab y)) at he
    suffices (bb ab ai v).au y z-(bb ab ai v).au x z-
      ((bb ad aj v).au y z+c)=0 by rw [this,x3,v9]
    simp only [bb,wW hyz,wW hxz,c]
    linarith
omit [vD K] in
lemma fs (v:vx K) (p:P → vb)
    (δ:vb) (hpu:cs δ (av p uZ)=0) (hps: ∀ x,cs δ (av p {x})=0)
    (x y:P) :
    vA (fun ω=> |aG (bu ab v ω).aR ((bu ab v ω).aA (fun C=> cs δ (av p C))) x y-
      a7 (bu ad v ω).aR ((bu ad v ω).aA (fun C=> cs δ (av p C))) y|) a6.aN:= by
  exact ((ap.eH (bu ab v) (bG ab ai v)
    (aU ab ai v) _ hpu hps x y).sub
    (ap.ev (bu ad v) (bG ad aj v)
      (aU ad aj v) _ hpu hps y)).abs
variable {I:Type u7} [vd I]
omit ab ad ai aj in
def bx (w:I → vb) (p:I → P → vb) (src:I → P) (δ:vb) (d d':ap P) :vb:=
  ∑ i,w i*∑ y,p i y*|aG d.aR (d.aA (fun C=> cs δ (av (p i) C))) (src i) y-
    a7 d'.aR (d'.aA (fun C=> cs δ (av (p i) C))) y|
omit [vD K] in
lemma d1 (w:I → vb) (p:I → P → vb) (src:I → P)
    (hp: ∀ i, ∑ z,p i z=1) (δ:vb) (hδ:0≤δ) (hps: ∀ i z,p i z≤δ) :
    aZ ab ad (bx w p src δ) := by
  intro v
  apply vv
  intro i _
  apply zP
  apply vv
  intro y _
  apply zP
  exact fs ab ad ai aj v (p i) δ
    (by simp only [av,hp]; exact dY (by linarith))
    (fun z=> by simp only [av,xR]; exact cf (hps i z)) (src i) y
lemma gX (w:I → vb) (p:I → P → vb) (src:I → P) (t:I → K)
    (hw: ∀ i,0≤w i) (hW: ∑ i,w i=1) (hp0: ∀ i z,0≤p i z)
    (hp: ∀ i, ∑ z,p i z=1) (hpx: ∀ i,p i (src i)=0)
    (ht: ∀ i z,p i z≠0 → (ab (src i)-ab z)*(ad (src i)-ad z)=t i)
    (δ:vb) (hδ:0≤δ) (hps: ∀ i z,p i z≤δ) :
    bC ab ad ai aj (bx w p src δ)≤12:= by
  classical
  have hi (v:vx K) (i:I) (y:P) :=
    fs ab ad ai aj v (p i) δ
      (by simp only [av,hp]; exact dY (by linarith))
      (fun z=> by simp only [av,xR]; exact cf (hps i z)) (src i) y
  have ha (v:vx K) :
      (∫ ω,bx w p src δ (bu ab v ω) (bu ad v ω) ∂a6.aN)≤12:= by
    unfold bx
    rw [vI _ (fun i _=> (vv _ (fun y _=> (hi v i y).const_mul (p i y))).const_mul (w i))]
    simp only [vH]
    have he (i:I) : (∫ ω, ∑ y,p i y*|aG (bu ab v ω).aR
        ((bu ab v ω).aA (fun C=> cs δ (av (p i) C))) (src i) y-
        a7 (bu ad v ω).aR ((bu ad v ω).aA (fun C=> cs δ (av (p i) C))) y| ∂a6.aN)≤12:= by
      rw [vI _ (fun y _=> (hi v i y).const_mul (p i y))]
      simp only [vH]
      calc
        _≤ ∑ y,p i y*12:= ve (fun y _=> by
          by_cases hy:p i y=0
          · simp [hy]
          · exact va (q8 ab ad ai aj v (p i) (hp0 i) (hp i)
              (src i) y (hpx i) hy (t i) (ht i) δ hδ (hps i)) (hp0 i y))
        _=12:= by rw [← vz,hp,wM]
    exact (ve (fun i _=> va (he i) (hw i))).trans_eq
      (by rw [← vz,hW,wM])
  have hv (v:vQ K) :
      bx w p src δ (bb ab ai v) (bb ad aj v)≤0:= by
    apply CH
    intro i _
    apply x4 (hw i)
    apply CH
    intro y _
    by_cases hy:p i y=0
    · simp [hy]
    · exact x4 (hp0 i y) (pF ab ad ai aj v
        (p i) (hp0 i) (hp i) (src i) y (hpx i) hy (t i) (ht i) δ hδ (hps i))
  change bX (fY ab ad ai aj) _ _≤12
  have hh:= gy (fY ab ad ai aj) ha (fun v _=> hv v)
  rwa [es] at hh
end WeakPinned.bA
section
namespace WeakPinned.bZ
open MeasureTheory az aC
variable {P:Type u8} [vd P] [vh P]
lemma ic (p:P → vb) (hp: ∑ x,p x=1) (C:u0 P) :av p Cᶜ=1-av p C:= by
  have hh:= zA C p
  rw [hp] at hh
  exact CY hh
omit [vd P] [vh P] in
lemma od (p:P → vb) (δ:vb) (hδ:0≤δ) (hp: ∀ x,p x≤δ)
    (C:u0 P) (hC:C.card≤1) :av p C≤δ:= by
  have hh:= ve (s:=C) (fun x _=> hp x)
  simp only [v4,wz] at hh
  have hc: (C.card:vb)≤1:= by exact_mod_cast hC
  exact hh.trans (by nlinarith)
omit [vd P] [vh P] in
lemma gj (p a:P → vb) (δ:vb) (hδ:0≤δ)
    (hp: ∀ x,p x≤δ) (ha: ∀ x,a x≤δ) (C:u0 P) (hC:C.card≤1) :
    cF δ (av p C) (av a C)=0:= by
  simp only [cF,cf (od p δ hδ hp C hC),
    cf (od a δ hδ ha C hC),xC,x3,wS,wQ]
lemma nf (p a:P → vb) (hp: ∑ x,p x=1) (ha: ∑ x,a x=1)
    (δ:vb) (C:u0 P) :
    cF δ (av p Cᶜ) (av a Cᶜ)=cF δ (av p C) (av a C) := by
  rw [ic p hp,ic a ha,rT]
def ee (d:ap P) (δ:vb) (p a:P → vb) :vb:=
  ∑ C∈d.aR,d.aA (fun B=> cF δ (av p B) (av a B)) C
lemma oQ (d:ap P) (hn:2≤uY P) (δ:vb) (hδ:0≤δ)
    (p a:P → vb) (hp: ∑ x,p x=1) (ha: ∑ x,a x=1)
    (hps: ∀ x,p x≤δ) (has: ∀ x,a x≤δ) :
    ee d δ p a=aa d.av (fun C=> cF δ (av p C) (av a C)) := by
  symm
  exact d.ff hn _ (gj p a δ hδ hps has)
    (nf p a hp ha δ)
omit [vh P] in
lemma bL (p:P → vb) (hp: ∑ x,p x=1) (δ:vb) (hδ:0≤δ) :
    cs δ (av p uZ)=0:= by
  simp only [av,hp]
  exact dY (by linarith)
omit [vd P] [vh P] in
lemma b7 (p:P → vb) (δ:vb) (hp: ∀ x,p x≤δ) (x:P) :
    cs δ (av p {x})=0:= by
  simp only [av,xR]
  exact cf (hp x)
end WeakPinned.bZ
namespace WeakPinned.az.ap
open bZ MeasureTheory
variable {P:Type u9} [vd P] [vh P]
lemma i1 (d:ap P) (f g:u0 P → vb)
    (hf:f uZ=0) (hfs: ∀ x,f {x}=0) (hg:g uZ=0) (hgs: ∀ x,g {x}=0)
    (hfg: ∀ C,f C≤g C) (C:u0 P) :d.aA f C≤d.aA g C:= by
  apply wP (d.dJ f hf hfs C) (d.dJ g hg hgs C)
  intro r
  simp only [ir]
  split_ifs
  · exact hfg C
  · rfl
end WeakPinned.az.ap
namespace WeakPinned.bZ
open MeasureTheory az aC
variable {P:Type u10} [vd P] [vh P]
lemma la (d:ap P) (δ:vb) (hδ:0≤δ) (p a:P → vb)
    (hp: ∑ x,p x=1) (ha: ∑ x,a x=1) (hps: ∀ x,p x≤δ) (has: ∀ x,a x≤δ) (x y:P) :
    |aG d.aR (d.aA (fun C=> cs δ (av p C))) x y-
      aG d.aR (d.aA (fun C=> cs δ (av a C))) x y|≤ee d δ p a:= by
  apply (d.ku _ _ (bL p hp δ hδ) (b7 p δ hps)
    (bL a ha δ hδ) (b7 a δ has) x y).trans
  apply ve
  intro C _
  apply d.i1
  · simp only [bL p hp δ hδ,bL a ha δ hδ,xC,x3]
  · intro z; simp only [b7 p δ hps,b7 a δ has,xC,x3]
  · simp only [cF,bL p hp δ hδ,bL a ha δ hδ,xC,x3,wS,wQ]
  · intro z; exact gj p a δ hδ hps has _ (by simp)
  · intro C; exact wy (vk (dI _ _) (vU _))
lemma ot (d:ap P) (δ:vb) (hδ:0≤δ) (p a:P → vb)
    (hp: ∑ x,p x=1) (ha: ∑ x,a x=1) (hps: ∀ x,p x≤δ) (has: ∀ x,a x≤δ) (y:P) :
    |a7 d.aR (d.aA (fun C=> cs δ (av p C))) y-
      a7 d.aR (d.aA (fun C=> cs δ (av a C))) y|≤ee d δ p a:= by
  apply (d.nB _ _ (bL p hp δ hδ) (b7 p δ hps)
    (bL a ha δ hδ) (b7 a δ has) y).trans
  apply ve
  intro C _
  apply d.i1
  · simp only [bL p hp δ hδ,bL a ha δ hδ,xC,x3]
  · intro z; simp only [b7 p δ hps,b7 a δ has,xC,x3]
  · simp only [cF,bL p hp δ hδ,bL a ha δ hδ,xC,x3,wS,wQ]
  · intro z; exact gj p a δ hδ hps has _ (by simp)
  · intro C; exact wy (vk (dI _ _) (vU _))
lemma mq (d:ap P) (δ:vb) (hδ:0≤δ) (p a:P → vb)
    (hp: ∑ x,p x=1) (ha: ∑ x,a x=1) (hps: ∀ x,p x≤δ) (has: ∀ x,a x≤δ) :
    fi d.aR (d.aA (fun C=> cs δ (av a C))) p a≤ee d δ p a:= by
  rw [d.py]
  apply ve
  intro C _
  apply d.i1
  · simp only [bL a ha δ hδ,wS]
  · intro z; simp only [b7 a δ has,wS]
  · simp only [cF,bL p hp δ hδ,bL a ha δ hδ,xC,x3,wS,wQ]
  · intro z; exact gj p a δ hδ hps has _ (by simp)
  · intro C; exact z0 (vU _)
end WeakPinned.bZ
section
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
-- TreeContradiction
section
universe u1 u2 u3 u4
section
section
open NumberField
section
open MeasureTheory
section
open MeasureTheory
open scoped ENNReal
section
open MeasureTheory NumberField
section
open MeasureTheory
section
open Filter
section
section
open Filter
section
open MeasureTheory
section
section
section
section
section
namespace WeakPinned.bZ
open MeasureTheory az aC
variable {P:Type u1} {I:Type u2} [vd P] [vh P] [vd I]
omit [vd P] [vh P] in
lemma sz (s:u0 (u0 P)) (l:u0 P → vb) (hl: ∀ C∈s,0≤l C)
    (w:I → vb) (p:I → P → vb) (a:P → vb) (hw: ∀ i,0≤w i) (hW: ∑ i,w i=1) :
    fi s l (fun y=> ∑ i,w i*p i y) a≤∑ i,w i*fi s l (p i) a:= by
  have hm (C:u0 P) :av (fun y=> ∑ i,w i*p i y) C-av a C=
      ∑ i,w i*(av (p i) C-av a C) := by
    simp only [av,yD,vy,← vz,hW,wM]
    rw [vC]
    simp only [vi]
  unfold fi
  simp only [hm]
  calc
    _≤ ∑ C∈s,l C*∑ i,w i*|av (p i) C-av a C| := by
      apply ve
      intro C hC
      apply va _ (hl C hC)
      convert wk (s:=uZ) (fun i=> w i*(av (p i) C-av a C)) using 1
      simp only [yb,vS (hw _)]
    _=_:= by
      simp only [vi]
      rw [vC]
      exact vc wF (fun i _=> vc wF (fun C _=> by ring))
omit [vh P] in
lemma ry (p:P → vb) (hp0: ∀ x,0≤p x) (hp: ∑ x,p x=1) (C:u0 P) :av p C≤1:=
  (wA (xL _) (fun x _ _=> hp0 x)).trans_eq hp
omit [vh P] in
lemma tp (s:u0 (u0 P)) (l:u0 P → vb) (hl: ∀ C∈s,0≤l C)
    (p a:P → vb) (hp0: ∀ x,0≤p x) (ha0: ∀ x,0≤a x)
    (hp: ∑ x,p x=1) (ha: ∑ x,a x=1) :fi s l p a≤∑ C∈s,l C:= by
  apply ve
  intro C hC
  have hh: |av p C-av a C|≤1:= yW.mpr ⟨by linarith [bp p hp0 C,ry a ha0 ha C],
    by linarith [bp a ha0 C,ry p hp0 hp C]⟩
  simpa using va hh (hl C hC)
lemma lz (d d':ap P) (δ:vb) (hδ:0≤δ) (p a:P → vb)
    (hp: ∑ x,p x=1) (ha: ∑ x,a x=1) (hps: ∀ x,p x≤δ) (has: ∀ x,a x≤δ) (x y:P) :
    |aG d.aR (d.aA (fun C=> cs δ (av a C))) x y-
        a7 d'.aR (d'.aA (fun C=> cs δ (av a C))) y|≤
      |aG d.aR (d.aA (fun C=> cs δ (av p C))) x y-
        a7 d'.aR (d'.aA (fun C=> cs δ (av p C))) y|+
      ee d δ p a+ee d' δ p a:= by
  have h1:= la d δ hδ p a hp ha hps has x y
  have h2:= ot d' δ hδ p a hp ha hps has y
  let A:= aG d.aR (d.aA (fun C=> cs δ (av a C))) x y
  let B:= a7 d'.aR (d'.aA (fun C=> cs δ (av a C))) y
  let C:= aG d.aR (d.aA (fun C=> cs δ (av p C))) x y
  let D:= a7 d'.aR (d'.aA (fun C=> cs δ (av p C))) y
  change |C-A|≤ee d δ p a at h1
  change |D-B|≤ee d' δ p a at h2
  change |A-B|≤|C-D|+ee d δ p a+ee d' δ p a
  have hh1: |A-B|≤|A-C|+|C-B| := Bj A C B
  have hh2: |C-B|≤|C-D|+|D-B| := Bj C D B
  have hh3: |A-C|=|C-A| := xV A C
  rw [hh3] at hh1
  linarith only [hh1,hh2,h1,h2]
lemma fH (d:ap P) (hn:2≤uY P) (w:I → vb)
    (B:I → u0 P) (hB: ∀ i, (B i).Nonempty) (δ:vb) (hδ:0≤δ)
    (hp: ∀ i x,aB (B i) x≤δ) (ha: ∀ x,aB (uZ:u0 P) x≤δ) :
    (∑ i,w i*ee d δ (aB (B i)) (aB uZ))=
      aa d.av (br w B δ) := by
  have ha1: ∑ x,aB (uZ:u0 P) x=1:= bY _ (by
    apply wo.mpr
    exact wh.mp (by omega))
  simp only [oQ d hn δ hδ _ _ (bY _ (hB _)) ha1 (hp _) ha]
  simp only [aa,vi,br]
  rw [vC]
  apply vc wF
  intro C _
  apply vc wF
  intro i _
  simp only [av,cn]
  ring
lemma sL (d d':ap P) (δ:vb) (hδ:0≤δ)
    (a t:P → vb) (ρ:P → P → vb) (w:I → vb) (p:I → P → vb) (src:I → P)
    (ha0: ∀ x,0≤a x) (ht0: ∀ y,0≤t y) (hρ0: ∀ y x,0≤ρ y x) (hw: ∀ i,0≤w i)
    (ha: ∑ x,a x=1) (ht: ∑ y,t y=1) (hρ: ∀ y, ∑ x,ρ y x=1) (hW: ∑ i,w i=1)
    (hp: ∀ i, ∑ y,p i y=1) (hp0: ∀ i y,0≤p i y)
    (has: ∀ x,a x≤δ) (hps: ∀ i x,p i x≤δ)
    (htm:t=fun y=> ∑ i,w i*p i y)
    (hedge: ∀ F:P → P → vb, (∑ y,t y*∑ x,ρ y x*F x y)=∑ i,w i*∑ y,p i y*F (src i) y) :
    δ^3*(∑ C∈d.aR,d.aA (fun B=> cs δ (av a B)) C)≤
      2*bA.bx w p src δ d d'+
      4*(∑ i,w i*ee d δ (p i) a)+2*(∑ i,w i*ee d' δ (p i) a)+
      2*(∑ y,t y*fi d.aR (d.aA (fun B=> cs δ (av a B))) (ρ y) a) := by
  let l:= d.aA (fun B=> cs δ (av a B))
  have hl (C) (_:C∈d.aR) :0≤l C:= d.ef _ (fun C=> dI _ _) C
  have hlow:= d.kY a ha0 ha (cs δ) (dI δ) δ hδ (fun u hn=> by
    apply w0 _ (dI δ u)
    by_contra hh
    have hu:= nT (wn hh)
    exact hn ⟨hu.1.le,by linarith [hu.2]⟩)
  have hupper:= sJ d.aR d.lG l hl a t ρ ha0 ht0 hρ0 ha ht hρ
    (a7 d'.aR (d'.aA (fun B=> cs δ (av a B))))
  rw [hedge] at hupper
  have hproj: (∑ i,w i*∑ y,p i y*
      |aG d.aR l (src i) y-a7 d'.aR (d'.aA (fun B=> cs δ (av a B))) y|)≤
      bA.bx w p src δ d d'+∑ i,w i*ee d δ (p i) a+∑ i,w i*ee d' δ (p i) a:= by
    have hh:= ve (s:=uZ) (fun i _=> va
      (ve (s:=uZ) (fun y _=> va
        (lz d d' δ hδ (p i) a (hp i) ha (hps i) has (src i) y) (hp0 i y))) (hw i))
    simpa only [bA.bx,wB,vg,← vz,hp,wM,l] using hh
  have hcost:fi d.aR l t a≤∑ i,w i*ee d δ (p i) a:= by
    rw [htm]
    exact (sz d.aR l hl w p a hw hW).trans (ve (fun i _=>
      va (mq d δ hδ (p i) a (hp i) ha (hps i) has) (hw i)))
  dsimp only [l] at hupper hproj hcost
  linarith
end WeakPinned.bZ
section
namespace WeakPinned.ct.Fibers
open MeasureTheory az aC bZ
variable {V:Type u3} {I:Type u4} [vd V] [vd I] [vh V]
variable (G:Fibers V I)
omit [vd V] in
lemma eD (B:u0 V) (x:V) :0≤aB B x:= by
  unfold aB
  split_ifs <;> positivity
def a3 (y:V) :V → vb:=
  if (G.cq y).Nonempty then aB (G.cq y) else aB uZ
omit [vd I] in
lemma d6 (y x:V) :0≤G.a3 y x:= by
  unfold a3
  split_ifs <;> exact eD _ _
omit [vd I] in
lemma eP (hn:2≤uY V) (y:V) : ∑ x,G.a3 y x=1:= by
  unfold a3
  split_ifs with h
  · exact bY _ h
  · exact bY _ (wo.mpr (wh.mp (by omega)))
omit [vd I] in
lemma cp (y:V) :0≤G.aH y:= by unfold aH aD; positivity
omit [vd I] in
lemma g9 (y x:V) :G.aH y*G.a3 y x=G.aV x y:= by
  by_cases h: (G.cq y).Nonempty
  · simpa only [a3,wH h] using G.gD x y
  · have he:G.cq y=∅ := wv.mp h
    have hh:= G.gD x y
    have hw:G.aH y=0:= by simp [aH,he]
    simp only [hw,wS] at hh ⊢
    exact hh
lemma j8 (F:V → V → vb) :
    (∑ y,G.aH y*∑ x,G.a3 y x*F x y)=
      ∑ e,G.ak e*∑ y,aB (G.ah e) y*F (G.aw e) y:= by
  simp only [vi,← w1,G.g9,← G.gC,vz]
  conv_lhs=>
    arg 2
    ext y
    rw [vC]
  rw [vC]
  apply vc wF
  intro e _
  apply vc wF
  intro y _
  simp only [BS,wS]
  simp
lemma rY:G.aH=fun y=> ∑ e,G.ak e*aB (G.ah e) y:= by
  funext y
  rw [G.i5,G.gp]
def bW (T:vb) :vb:= ∑ y,if ((G.cq y).card:vb)<T then G.aH y else 0
omit [vd I] in
lemma ok (T:vb) :0≤G.bW T:= by
  apply vp
  intro y _
  split_ifs
  · exact G.cp y
  · rfl
omit [vd I] in
lemma sh (d:ap V) (δ T:vb) (hδ:0≤δ) (hT:0<T)
    (has: ∀ x,aB (uZ:u0 V) x≤δ)
    (hrs: ∀ y x,aB (G.aL T y) x≤δ)
    (hrn: ∀ y, (G.aL T y).Nonempty) (hn:2≤uY V) :
    (∑ y,G.aH y*fi d.aR (d.aA (fun B=> cs δ (av (aB uZ) B)))
      (G.a3 y) (aB uZ))≤
      (∑ y,G.aJ T y*ee d δ (aB (G.aL T y)) (aB uZ))+
      G.bW T*(∑ C∈d.aR,d.aA (fun B=> cs δ (av (aB uZ) B)) C) := by
  have ha: ∑ x,aB (uZ:u0 V) x=1:=
    bY _ (wo.mpr (wh.mp (by omega)))
  unfold bW
  rw [vz,← vg]
  apply ve
  intro y _
  by_cases hs:T≤((G.cq y).card:vb)
  · have hy: (G.cq y).Nonempty:= wa.mp (by exact_mod_cast hT.trans_le hs)
    have he:G.aL T y=G.cq y:= by simp only [aL,wH hs]
    have hh:= mq d δ hδ (aB (G.aL T y)) (aB uZ)
      (bY _ (hrn y)) ha (hrs y) has
    simp only [he] at hh
    simpa only [aJ,wH hs,a3,wH hy,BX hs,yg,wS,wQ,he]
      using va hh (G.cp y)
  · have hh:= tp d.aR (d.aA (fun B=> cs δ (av (aB uZ) B)))
      (fun C _=> d.ef _ (fun B=> dI _ _) C)
      (G.a3 y) (aB uZ) (G.d6 y) (eD _)
      (G.eP hn y) ha
    simpa only [aJ,wW hs,wn hs,xc,wS,xX] using
      va hh (G.cp y)
lemma i6 (d d':ap V) (δ T:vb) (hδ:0≤δ) (hT:0<T)
    (hn:2≤uY V) (hG:0<G.aD)
    (has: ∀ x,aB (uZ:u0 V) x≤δ)
    (hps: ∀ e x,aB (G.ah e) x≤δ) (hpn: ∀ e, (G.ah e).Nonempty)
    (hrs: ∀ y x,aB (G.aL T y) x≤δ) (hrn: ∀ y, (G.aL T y).Nonempty) :
    δ^3*(∑ C∈d.aR,d.aA (fun B=> cs δ (av (aB uZ) B)) C)≤
      2*bA.bx G.ak (fun e=> aB (G.ah e)) G.aw δ d d'+
      4*(∑ e,G.ak e*ee d δ (aB (G.ah e)) (aB uZ))+
      2*(∑ e,G.ak e*ee d' δ (aB (G.ah e)) (aB uZ))+
      2*(∑ y,G.aJ T y*ee d δ (aB (G.aL T y)) (aB uZ))+
      2*G.bW T*(∑ C∈d.aR,d.aA (fun B=> cs δ (av (aB uZ) B)) C) := by
  have ha: ∑ x,aB (uZ:u0 V) x=1:=
    bY _ (wo.mpr (wh.mp (by omega)))
  have hh:= sL d d' δ hδ (aB uZ) G.aH G.a3 G.ak
    (fun e=> aB (G.ah e)) G.aw (eD _) G.cp G.d6
    G.aX ha (G.jm hG) (G.eP hn) (G.bJ hG)
    (fun e=> bY _ (hpn e)) (fun e=> eD _) has hps G.rY G.j8
  have hc:= G.sh d δ T hδ hT has hrs hrn hn
  linarith
end WeakPinned.ct.Fibers
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
-- UnboundedContradiction
section
universe u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
universe u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23
section
namespace WeakPinned.az.ap
open MeasureTheory
variable {P:Type u1} [vd P] [vh P]
variable (d:ap P)
lemma qf (r:vb) (C:u0 P) (hC:C∈d.ex r) :
    2*C.card≤uY P:= by
  rw [ex,Multiset.mem_add] at hC
  rcases hC with hC | hC
  · exact Nat.le_of_not_gt (vm.mp hC).2
  · obtain ⟨B,hB,uT⟩ := CW.mp hC
    have hh:= (d.dh r B).mp hB
    subst C
    rw [CG]
    have:= wl B
    omega
lemma tI (C:u0 P) (hC:uY P<2*C.card) :d.av C=0:= by
  have hz (r:vb) :d.count r C=0:= by
    unfold count
    have hh:C∉d.ex r:= fun hc=> hC.not_ge (d.qf r C hc)
    simp [Multiset.count_eq_zero.mpr hh]
  simp [av,hz]
end WeakPinned.az.ap
namespace WeakPinned.bA
open az
variable {P:Type u2} [vd P] [vh P]
variable {K:Type u3} [xF K] [vD K]
variable (Z:P → K) (hZ:vf Z)
lemma rS (C:u0 P) (hC:uY P<2*C.card) :da Z hZ C=0:= by
  simp only [da,ap.tI _ C hC,Br,v9,wj,wQ]
lemma rL (ad:P → K) (aj:vf ad)
    (C:u0 P) (hC:1/2<aC.af uZ C) :
    a0 Z ad hZ aj C=0:= by
  have hn0: (0:vb)<uY P:= by
    by_contra! hn
    have hz:uY P=0:= by exact_mod_cast (w0 hn (wb _))
    simp [aC.af,hz] at hC
    linarith
  have hh:uY P<2*C.card:= by
    simp only [aC.af,v7,vK] at hC
    have hl:= (Bz hn0).mp hC
    exact_mod_cast (show (uY P:vb)<2*C.card by linarith)
  simp only [a0,rS _ _ C hh,wQ]
end WeakPinned.bA
namespace WeakPinned.aC
open bZ a2
variable {P:Type u4} {I:Type u5} [vd P] [vd I] [vh P]
omit [vd P] in
lemma m4 (w:I → vb) (B:I → u0 P) (src:I → P) (lam:vb)
    (hw: ∀ i,0≤w i) (C:u0 P) :0≤dw w (fun i=> aB (B i)) src lam C:= by
  unfold dw
  exact vp (fun i _=> vk (hw i) (by
    split_ifs
    · simp only [a2.av,cn]; exact bf _ _
    · exact xP))
omit [vd P] in
lemma qB (w:I → vb) (B:I → u0 P) (src:I → P)
    (hw: ∀ i,0≤w i) (hW: (∑ i,w i)≤1) (C:u0 P) :
    cG w (fun i=> aB (B i)) src C≤1:= by
  rw [eh]
  apply Ad _ hW
  apply ve
  intro i _
  by_cases hi:src i∈C
  · simp only [wH hi,a2.av,cn]
    nlinarith [va (dz (B i) C) (hw i)]
  · simp [hi,hw i]
lemma j2 (m:u0 P → vb) (hm: ∀ C,0≤ m C)
    (hhalf: ∀ C,1/2<af uZ C → m C=0)
    (w:I → vb) (B:I → u0 P) (src:I → P) (T δ:vb)
    (hw: ∀ i,0≤w i) (hW: (∑ i,w i)≤1) (hδ:0<δ) (_hδ4:δ≤1/4)
    (hk: ∀ i,2/((B i).card:vb)≤4*δ) :
    aa m (cG w (fun i=> aB (B i)) src)≤
      aa m (dw w (fun i=> aB (B i)) src (4*δ))+
      (1/δ)*aa m (ar w B T)+
      (1/δ)*aa m (fun C=> cs δ (af uZ C)) := by
  have hpoint (C:u0 P) :
      m C*cG w (fun i=> aB (B i)) src C≤
        m C*(dw w (fun i=> aB (B i)) src (4*δ) C+
          (1/δ)*ar w B T C+(1/δ)*cs δ (af uZ C)) := by
    by_cases hh:1/2<af uZ C
    · rw [hhalf C hh]; simp
    have ha:af uZ C≤1/2:= w7 hh
    apply va _ (hm C)
    by_cases hs:af uZ C≤2*δ
    · have hx:= p8 (B:= B) src T (2*δ) hw (by positivity) (fun i=> by nlinarith [hk i]) C hs
      have he: (∑ i,w i*(if src i∈C then af (B i) C else 0)) =
          cG w (fun i=> aB (B i)) src C:= by
        rw [eh]; simp only [a2.av,cn]
      have hf: (∑ i,w i*(if src i∈C ∧ af (B i) C<2*(2*δ) then af (B i) C else 0)) =
          dw w (fun i=> aB (B i)) src (4*δ) C:= by
        unfold dw
        simp only [a2.av,cn,show (2:vb)*(2*δ)=4*δ by ring]
      rw [he,hf,show (2:vb)/(2*δ)=1/δ by ring] at hx
      exact hx.trans (wy (vk (by positivity) (dI _ _)))
    · have htent:δ≤cs δ (af uZ C) := tA (zb hs) (by linarith)
      have hh:1≤(1/δ)*cs δ (af uZ C) := by
        have:= va htent (show 0≤1/δ by positivity)
        simpa [AL hδ] using this
      have he:= (qB w B src hw hW C).trans hh
      have hn:= m4 w B src (4*δ) hw C
      have hv:= vk (show 0≤1/δ by positivity) (bz w B T hw C)
      linarith
  have hh:= ve (s:=uZ) (fun C _=> hpoint C)
  change aa m (cG w (fun i=> aB (B i)) src)≤_ at hh
  convert hh using 1
  simp only [aa,wB,vg,vi]
  have hcomm (f:u0 P → vb) :
      (1/δ) * ∑ C,m C*f C= ∑ C,m C* ((1/δ)*f C) := by
    rw [vi]
    apply vc wF
    intro C _
    ring
  simp only [vi] at hcomm
  rw [hcomm,hcomm]
end WeakPinned.aC
namespace WeakPinned
open Filter aC bA bZ
lemma gi (W A X:ℕ → vb) (C:vb) (hC:0<C)
    (hW: ∀ j,0≤W j) (hA: ∀ j,0≤A j) (hX: ∀ j,0≤X j)
    (mD:vo W vw vw)
    (hcomp: ∀ᶠ j in vw,A j≤C*(W j+1))
    (hrate:vo (fun j=> X j/(W j+A j+1)) vw (𝓝 0)) :
    vo (fun j=> X j/W j) vw (𝓝 0) := by
  have hb: ∀ᶠ j in vw,X j/W j≤(2+2*C)*(X j/(W j+A j+1)) := by
    filter_upwards [mD.eventually (v5 (1:vb)),hcomp] with j hj hc
    have hw:0<W j:= by linarith
    have hd:0<W j+A j+1:= by linarith [hA j]
    apply (v3 hw).mpr
    have hbound:W j+A j+1≤(2+2*C)*W j:= by nlinarith
    have hh:= va hbound (hX j)
    convert (vV hh hd.le) using 1 <;> field_simp
  exact squeeze_zero' (vr (fun j=> wZ (hX j) (hW j))) hb
    (by simpa using hrate.const_mul (2+2*C))
lemma j1 (W A V L Q S a:ℕ → vb) (C δ b:vb)
    (hC:0<C) (hδ:0<δ) (hb:0≤b) (hbC:2*b*C≤1/8)
    (hW: ∀ j,0≤W j) (hA: ∀ j,0≤A j) (hV: ∀ j,0≤V j)
    (mD:vo W vw vw)
    (hcomp: ∀ᶠ j in vw,A j≤C*(W j+1))
    (ha:vo a vw (𝓝 0))
    (hvar:vo (fun j=> V j/(W j+A j+1)) vw (𝓝 0))
    (hQ: ∀ᶠ j in vw,W j-a j*A j≤Q j)
    (hS: ∀ᶠ j in vw,S j≤W j/8+b*A j+32)
    (hext: ∀ᶠ j in vw,Q j≤S j+V j/δ+L j/δ) :
    ∀ᶠ j in vw, (δ/4)*W j≤L j:= by
  have hv:= gi W A V C hC hW hA hV mD hcomp hvar
  have ha0:vo (fun j=> |a j|) vw (𝓝 0) := by simpa using ha.abs
  filter_upwards [mD.eventually (v5 (256:vb)),hcomp,
    ha0.eventually (Ac (show 0<1/(8*C) by positivity)),
    hv.eventually (Ac (show 0<δ/8 by positivity)),hQ,hS,hext] with j hw hc ha hv hq hs he
  have hw0:0<W j:= by linarith
  have hac:A j≤2*C*W j:= by nlinarith
  have ha':a j*A j≤W j/4:= by
    have hh:= vu (Ad (zu (a j)) ha.le) (hA j)
    have hh':= va hac (show 0≤1/(8*C) by positivity)
    have hz: (1/(8*C))*(2*C*W j)=W j/4:= by field_simp; ring
    rw [hz] at hh'
    exact hh.trans hh'
  have hbA:b*A j≤W j/8:= by
    have h1:= va hac hb
    have h2:= vu hbC hw0.le
    nlinarith
  have hv':V j/δ≤W j/8:= by
    have hh:= (xf hw0).mp hv
    apply (v3 hδ).mpr
    nlinarith
  have hL:W j/4≤L j/δ:= by linarith
  have:= (wq hδ).mp hL
  nlinarith
end WeakPinned
namespace WeakPinned
open Filter aC bA bZ a2
variable {V:ℕ → Type u6} {I:ℕ → Type u7} {K:ℕ → Type u8} [∀ j,vd (V j)] [∀ j,vd (I j)] [∀ j,vh (V j)]
  [∀ j,xF (K j)] [∀ j,vD (K j)]
variable (G: ∀ j,ct.Fibers (V j) (I j)) (θ γ c:vb) (η:ℕ → vb)
  (ab ad: ∀ j,V j → K j) (ai: ∀ j,vf (ab j)) (aj: ∀ j,vf (ad j))
theorem iX (hθ:0<θ) (hγ:0<γ) (hγ1:γ<1) (hcγ:c<γ)
    (hn:vo (fun j=> (uY (V j):vb)) vw vw)
    (hη:vo η vw (𝓝 0)) (hη0: ∀ j,0≤η j) (hηb: ∀ j,η j≤θ/2)
    (hG: ∀ j,PreparedGraph (V j) (I j) (G j) θ γ c (η j))
    (t: ∀ j,I j → K j) (ht: ∀ j e y,y∈ (G j).ah e →
      (ab j ((G j).aw e)-ab j y)*(ad j ((G j).aw e)-ad j y)=t j e)
    (mD:vo (fun j=> aO (ab j) (ad j) (ai j) (aj j)) vw vw) :
    ∃ δ:vb,0<δ ∧ δ≤1/8 ∧ ∀ᶠ j in vw,
      (δ/4)*aO (ab j) (ad j) (ai j) (aj j) ≤
        aa (a0 (ab j) (ad j) (ai j) (aj j))
          (fun C=> cs δ (af uZ C)) := by
  let C:vb:= 64+8/θ
  have hC:0<C:= by dsimp [C]; positivity
  let τ:vb:= Bo 1 (θ/(64*C))
  have hτ:0<τ:= CA (by norm_num) (by positivity)
  have hτ1:τ≤1:= yp _ _
  have hτC:64*τ*C≤θ:= by
    have hh:= (wq (show 0<64*C by positivity)).mp (zS (1:vb) (θ/(64*C)))
    dsimp [τ]
    nlinarith
  let b:vb:= 4*τ/θ
  have hb:0≤b:= by dsimp [b]; positivity
  have hbC:2*b*C≤1/8:= by
    dsimp [b]
    apply (yc hθ).mp
    field_simp
    nlinarith
  let R:vb:= 8/τ^2+16/θ
  have hR:0<R:= by dsimp [R]; positivity
  let δ:vb:= Bo (1/8) ((1/8)/R)
  have hδ:0<δ:= CA (by norm_num) (by positivity)
  have hδ8:δ≤1/8:= yp _ _
  have hδR:δ*R≤1/8:= (wq hR).mp (zS _ _)
  refine ⟨δ,hδ,hδ8,?_⟩
  let W:= fun j=> aO (ab j) (ad j) (ai j) (aj j)
  let A:= fun j=> aI (ab j) (ad j) (ai j) (aj j)
  let m:= fun j=> a0 (ab j) (ad j) (ai j) (aj j)
  let Q:= fun j=> aa (m j) (G j).jT
  let S:= fun j=> aa (m j) (dw (G j).ak
    (fun e=> aB ((G j).ah e)) (G j).aw (4*δ))
  let a:= fun j=> 2-2*((θ-η j)/(θ+η j/8))
  have ha:vo a vw (𝓝 0) := by
    have hh:= (vY (x:=(2:vb))).sub ((vY (x:=(2:vb))).mul
      (((vY (x:=θ)).sub hη).div (vY.add (hη.div_const 8))
      (show θ+(0:vb)/8≠0 by simpa using hθ.ne')))
    simpa [a,AF,hθ.ne'] using hh
  have hcomp:= dD G θ γ c η ab ad ai aj hθ hγ hγ1 hcγ hn hη hη0 hηb hG t ht
  apply j1 W A (eL G c ab ad ai aj) _ Q S a C δ b hC hδ hb hbC
    (fun j=> b5 _ _ _ _) (fun j=> bw _ _ _ _)
    (fun j=> vp (fun B _=> vk (bk _ _ _ _ B)
      (bz _ _ _ (G j).aX B))) mD hcomp ha
    (du G θ γ c η ab ad ai aj hθ hγ hγ1 hcγ hn hη hη0 hηb hG t ht).1
  · exact vr (fun j=> (hG j).nQ (by linarith [hηb j]) (hη0 j)
      (m j) (gg (ab j) (ad j) (ai j) (aj j))
      (bM (ab j) (ad j) (ai j) (aj j)) (eS _ _ _ _)
      (eZ _ _ _ _ (hG j).c9))
  · filter_upwards [hn.eventually (v5 (2/τ))] with j hj
    have hh:= (hG j).kk (ab j) (ad j) (ai j) (aj j)
      (by linarith [hηb j]) (t j) (ht j) τ (4*δ) 0 (by positivity) (by linarith) hτ hτ1
      (by have:= (v3 hτ).mp hj; nlinarith) (by norm_num)
    have hi:1/(θ-η j)≤2/θ:= by
      apply (yj (by linarith [hηb j] :0<θ-η j) hθ).mpr
      linarith [hηb j]
    have h1:2*(4*δ)/τ^2+2*(4*δ)/(θ-η j)≤1/8:= by
      have hh':= va hi (show 0≤8*δ by positivity)
      dsimp [R] at hδR
      simp only [w6] at hδR hh' ⊢
      nlinarith
    have h2:2*τ/(θ-η j)≤b:= by
      have hh':= va hi (show 0≤2*τ by positivity)
      dsimp [b]
      simp only [w6] at hh' ⊢
      nlinarith
    have uP:= b5 (ab j) (ad j) (ai j) (aj j)
    have us:= bw (ab j) (ad j) (ai j) (aj j)
    have h1':= vu h1 uP
    have h2':= vu h2 us
    simp only [neg_zero,zero_div,Aq,v9,wQ,w8] at hh
    dsimp [S,W,A]
    linarith
  · have hnγ:= (ye hγ).comp hn
    filter_upwards [hnγ.eventually (v5 (2/(4*δ)))] with j hj
    have hk (i:I j) :2/(((G j).ah i).card:vb)≤4*δ:= by
      have hsize:= (hG j).oX i
      have hn0:0<(((G j).ah i).card:vb) := (show 0<2/(4*δ) by positivity).trans_le (hj.trans hsize.le)
      apply (v3 hn0).mpr
      have hh:= (v3 (show 0<4*δ by positivity)).mp (hj.trans hsize.le)
      nlinarith
    have hh:= j2 (m j) (bk _ _ _ _)
      (rL _ _ _ _) (G j).ak (G j).ah (G j).aw
      ((uY (V j):vb)^(1-c)) δ (G j).aX
      ((G j).bJ ((hG j).cY (by linarith [hηb j]))).le hδ (by linarith) hk
    dsimp [Q,S,eL]
    have he: (G j).jT=cG (G j).ak (fun e=> aB ((G j).ah e)) (G j).aw:= funext (G j).rE
    rw [←he] at hh
    simpa only [m,BY,xn,w6,wM] using hh
end WeakPinned
section
namespace WeakPinned.bZ
open az aC
variable {P:Type u9} [vd P] [vh P]
lemma lC (d:ap P) (hn:2≤uY P) (δ:vb) (hδ:0≤δ)
    (has: ∀ x,aB (uZ:u0 P) x≤δ) :
    (∑ C∈d.aR,d.aA (fun B=> cs δ (av (aB uZ) B)) C)=
      aa d.av (fun C=> cs δ (af uZ C)) := by
  have ha: ∑ x,aB (uZ:u0 P) x=1:=
    bY _ (wo.mpr (wh.mp (by omega)))
  symm
  simp only [← cn]
  change aa d.av (fun C=> cs δ (av (aB uZ) C))=_
  exact d.ff hn _ (fun C hC=> cf (od _ δ hδ has C hC))
    (fun C=> by rw [ic _ ha,kS])
end WeakPinned.bZ
namespace WeakPinned.bA
open az aC bZ MeasureTheory
variable {P:Type u10} [vd P] [vh P]
variable {K:Type u11} [xF K] [vD K]
variable (ab ad:P → K) (ai:vf ab) (aj:vf ad)
lemma sx (f:ap P → ap P → vb) :
    bC ad ab aj ai f=bC ab ad ai aj (fun d d'=> f d' d) := by
  classical
  unfold bC fY
  rw [Finset.union_comm (bO ad aj)]
omit [vD K] in
include ai in
lemma fM (hn:2≤uY P) (f:u0 P → vb) :
    aZ ab ad (fun d _=> aa d.av f) := by
  intro v
  apply vv
  intro C _
  exact (dn ab ad ai hn C v).mul_const (f C)
omit [vD K] in
include aj in
lemma ft (hn:2≤uY P) (f:u0 P → vb) :
    aZ ab ad (fun _ d'=> aa d'.av f) := by
  intro v
  apply vv
  intro C _
  exact (dc ab ad aj hn C v).mul_const (f C)
lemma lX (hn:2≤uY P) (f:u0 P → vb) :
    bC ab ad ai aj (fun d _=> aa d.av f)=aa (da ab ai) f:= by
  simp only [aa,xn _ (f _)]
  rw [jH ab ad ai aj _ (fun C v=> (dn ab ad ai hn C v).const_mul (f C))]
  simp_rw [f4,jG ab ad ai aj hn]
lemma k5 (hn:2≤uY P) (f:u0 P → vb) :
    bC ab ad ai aj (fun _ d'=> aa d'.av f)=aa (da ad aj) f:= by
  simp only [aa,xn _ (f _)]
  rw [jH ab ad ai aj _ (fun C v=> (dc ab ad aj hn C v).const_mul (f C))]
  simp_rw [f4,iY ab ad ai aj hn]
def cJ (f:u0 P → vb) (d d':ap P) :vb:=
  aa d.av f+aa d'.av f
omit [vD K] in
include ai aj in
lemma dX (hn:2≤uY P) (f:u0 P → vb) :
    aZ ab ad (cJ f) := fun v=>
  (fM ab ad ai hn f v).add (ft ab ad aj hn f v)
lemma k4 (hn:2≤uY P) (f:u0 P → vb) :
    bC ab ad ai aj (cJ f)=aa (a0 ab ad ai aj) f:= by
  change bC ab ad ai aj (fun d d'=> aa d.av f+aa d'.av f)=_
  rw [dm ab ad ai aj (fM ab ad ai hn f)
    (ft ab ad aj hn f),lX ab ad ai aj hn,
    k5 ab ad ai aj hn]
  simp only [aa,a0,zR,vg]
end WeakPinned.bA
namespace WeakPinned.ct.Fibers
open az aC bZ bA
variable {V:Type u12} {I:Type u13} [vd V] [vd I] [vh V]
variable (G:Fibers V I)
lemma qg (d d':ap V) (δ T:vb) (hδ:0≤δ) (hT:0<T)
    (hn:2≤uY V) (hG:0<G.aD)
    (has: ∀ x,aB (uZ:u0 V) x≤δ)
    (hps: ∀ e x,aB (G.ah e) x≤δ) (hpn: ∀ e, (G.ah e).Nonempty)
    (hrs: ∀ y x,aB (G.aL T y) x≤δ) (hrn: ∀ y, (G.aL T y).Nonempty) :
    δ^3*cJ (fun C=> cs δ (af uZ C)) d d'≤
      2*(bx G.ak (fun e=> aB (G.ah e)) G.aw δ d d'+
        bx G.ak (fun e=> aB (G.ah e)) G.aw δ d' d)+
      6*cJ (br G.ak G.ah δ) d d'+
      2*cJ (br (G.aJ T) (G.aL T) δ) d d'+
      2*G.bW T*cJ (fun C=> cs δ (af uZ C)) d d':= by
  have h1:= G.i6 d d' δ T hδ hT hn hG has hps hpn hrs hrn
  have h2:= G.i6 d' d δ T hδ hT hn hG has hps hpn hrs hrn
  simp only [lC _ hn δ hδ has,
    fH _ hn G.ak G.ah hpn δ hδ hps has,
    fH _ hn (G.aJ T) (G.aL T) hrn δ hδ hrs has] at h1 h2
  dsimp only [cJ]
  linarith
end WeakPinned.ct.Fibers
namespace WeakPinned.bA
open az aC bZ MeasureTheory
variable {V:Type u14} {I:Type u15} [vd V] [vd I] [vh V]
variable {K:Type u16} [xF K] [vD K]
variable (G:ct.Fibers V I) (ab ad:V → K) (ai:vf ab) (aj:vf ad)
lemma ki (t:I → K) (ht: ∀ e y,y∈G.ah e →
      (ab (G.aw e)-ab y)*(ad (G.aw e)-ad y)=t e)
    (δ T:vb) (hδ:0≤δ) (hT:0<T) (hn:2≤uY V) (hG:0<G.aD)
    (has: ∀ x,aB (uZ:u0 V) x≤δ)
    (hps: ∀ e x,aB (G.ah e) x≤δ) (hpn: ∀ e, (G.ah e).Nonempty)
    (hrs: ∀ y x,aB (G.aL T y) x≤δ) (hrn: ∀ y, (G.aL T y).Nonempty) :
    δ^3*aa (a0 ab ad ai aj) (fun C=> cs δ (af uZ C))≤
      48+6*aa (a0 ab ad ai aj) (br G.ak G.ah δ)+
      2*aa (a0 ab ad ai aj) (br (G.aJ T) (G.aL T) δ)+
      2*G.bW T*aa (a0 ab ad ai aj) (fun C=> cs δ (af uZ C)) := by
  have hL:= dX ab ad ai aj hn (fun C=> cs δ (af uZ C))
  have hF:= dX ab ad ai aj hn (br G.ak G.ah δ)
  have hR:= dX ab ad ai aj hn (br (G.aJ T) (G.aL T) δ)
  have hp:= fun e=> bY (G.ah e) (hpn e)
  have hD:= d1 ab ad ai aj G.ak (fun e=> aB (G.ah e)) G.aw hp δ hδ hps
  have t7:= d1 ad ab aj ai G.ak (fun e=> aB (G.ah e)) G.aw hp δ hδ hps
  have hh:= sw ab ad ai aj (fun v=> (hL v).const_mul (δ^3))
    (fun v=> (((((hD v).add (t7 v)).const_mul 2).add ((hF v).const_mul 6)).add
      ((hR v).const_mul 2)).add ((hL v).const_mul (2*G.bW T)))
    (fun d d'=> G.qg d d' δ T hδ hT hn hG has hps hpn hrs hrn)
  rw [dm ab ad ai aj
    (fun v=> ((((hD v).add (t7 v)).const_mul 2).add ((hF v).const_mul 6)).add ((hR v).const_mul 2))
    (fun v=> (hL v).const_mul (2*G.bW T))] at hh
  rw [dm ab ad ai aj
    (fun v=> (((hD v).add (t7 v)).const_mul 2).add ((hF v).const_mul 6))
    (fun v=> (hR v).const_mul 2)] at hh
  rw [dm ab ad ai aj
    (fun v=> ((hD v).add (t7 v)).const_mul 2) (fun v=> (hF v).const_mul 6)] at hh
  simp only [f4] at hh
  have hpx (e) :aB (G.ah e) (G.aw e)=0:= by simp [aB,G.fm e]
  have hte (e) (z) (hz:aB (G.ah e) z≠0) :
      (ab (G.aw e)-ab z)*(ad (G.aw e)-ad z)=t e:= by
    apply ht
    by_contra h
    exact hz (by simp [aB,h])
  have hd:= gX ab ad ai aj G.ak (fun e=> aB (G.ah e)) G.aw t
    G.aX (G.bJ hG) (fun e=> ct.Fibers.eD (G.ah e)) hp hpx hte δ hδ hps
  have hd':= gX ad ab aj ai G.ak (fun e=> aB (G.ah e)) G.aw t
    G.aX (G.bJ hG) (fun e=> ct.Fibers.eD (G.ah e)) hp hpx
    (fun e z hz=> by rw [xn]; exact hte e z hz) δ hδ hps
  rw [sx] at hd'
  rw [dm ab ad ai aj hD (fun v=> t7 v)] at hh
  simp only [k4 ab ad ai aj hn] at hh
  linarith
end WeakPinned.bA
section
namespace WeakPinned
open Filter aC ct.Fibers
variable {V:Type u17} {I:Type u18} [vd V] [vd I] [vh V]
omit [vd V] in
lemma fZ (B:u0 V) (δ:vb) (hδ:0<δ) (hB:1/δ≤(B.card:vb)) :
    B.Nonempty ∧ ∀ x,aB B x≤δ:= by
  have hb:0<(B.card:vb) := (one_div_pos.mpr hδ).trans_le hB
  refine ⟨wa.mp (by exact_mod_cast hb),?_⟩
  intro x
  unfold aB
  split_ifs
  · exact (v3 hb).mpr (by have:= (v3 hδ).mp hB; nlinarith)
  · exact hδ.le
lemma PreparedGraph.sc {G:ct.Fibers V I} {θ γ c η:vb}
    (hG:PreparedGraph V I G θ γ c η) (hθ:0<θ) (hη:η≤θ/2) :
    G.bW ((uY V:vb)^γ) ≤ (4/θ)*(uY V:vb)^(γ-1) := by
  let n:vb:= uY V
  have hn:2≤n:= by dsimp only [n]; exact_mod_cast hG.c9
  have hn0:0<n:= by linarith
  have hE:= hG.cY (by linarith)
  have uw: (θ/4)*n^2≤G.aD:= by
    have hp:0≤(n-1)*n:= vk (by linarith) hn0.le
    have hh:= vk (show 0≤θ-η-θ/2 by linarith) hp
    have hh':= vk (show 0≤θ/4 by positivity) (show 0≤n*(n-2) by positivity)
    dsimp [n] at*
    nlinarith [hG.rv]
  apply (G.nG _ (yv hn0.le γ)).trans
  change n*n^γ/G.aD≤(4/θ)*n^(γ-1)
  rw [Real.rpow_sub hn0,xZ]
  apply (v3 hE).mpr
  have hh:= va uw (show 0≤(4/θ)*(n^γ/n) by positivity)
  have he: (4/θ)*(n^γ/n)*((θ/4)*n^2)=n*n^γ:= by field_simp
  rw [he] at hh
  exact hh
variable {Vn:ℕ → Type u19} {In:ℕ → Type u20} [∀ j,vd (Vn j)] [∀ j,vd (In j)] [∀ j,vh (Vn j)]
lemma o8 (G: ∀ j,ct.Fibers (Vn j) (In j)) (θ γ c:vb) (η:ℕ → vb)
    (hθ:0<θ) (hγ1:γ<1) (hη: ∀ j,η j≤θ/2)
    (hn:vo (fun j=> (uY (Vn j):vb)) vw vw)
    (hG: ∀ j,PreparedGraph (Vn j) (In j) (G j) θ γ c (η j)) :
    vo (fun j=> (G j).bW ((uY (Vn j):vb)^γ)) vw (𝓝 0) := by
  apply zd (fun j=> (G j).ok _) (fun j=> (hG j).sc hθ (hη j))
  have hh:= (yS (show 0<1-γ by linarith)).comp hn
  have he: -(1-γ)=γ-1:= by ring
  rw [he] at hh
  simpa using hh.const_mul (4/θ)
lemma jC (G: ∀ j,ct.Fibers (Vn j) (In j)) (θ γ c:vb) (η:ℕ → vb)
    (γ0:0<γ) (γ1:γ<1) (δ:vb) (hδ:0<δ)
    (hn:vo (fun j=> (uY (Vn j):vb)) vw vw)
    (hG: ∀ j,PreparedGraph (Vn j) (In j) (G j) θ γ c (η j)) :
    ∀ᶠ j in vw,
      (∀ x,aB (uZ:u0 (Vn j)) x≤δ) ∧
      (∀ e, ((G j).ah e).Nonempty) ∧ (∀ e x,aB ((G j).ah e) x≤δ) ∧
      (∀ y, ((G j).aL ((uY (Vn j):vb)^γ) y).Nonempty) ∧
      (∀ y x,aB ((G j).aL ((uY (Vn j):vb)^γ) y) x≤δ) := by
  have hpow:= (ye γ0).comp hn
  filter_upwards [hn.eventually (v5 (1/δ)),hpow.eventually (v5 (1/δ))] with j hnδ hnγ
  have hn1: (1:vb)≤uY (Vn j) := by exact_mod_cast (show 1≤uY (Vn j) by have:= (hG j).c9; omega)
  have hs: (uY (Vn j):vb)^γ≤uY (Vn j) := by
    simpa using wi hn1 γ1.le
  have hf (e) := fZ ((G j).ah e) δ hδ (hnγ.trans ((hG j).oX e).le)
  have hr (y) := fZ ((G j).aL ((uY (Vn j):vb)^γ) y) δ hδ
    (hnγ.trans ((G j).fo _ hs y))
  exact ⟨(fZ uZ δ hδ (by simpa using hnδ)).2,
    fun e=> (hf e).1,fun e=> (hf e).2,fun y=> (hr y).1,fun y=> (hr y).2⟩
end WeakPinned
section
namespace WeakPinned
open Filter aC bA bZ
lemma jy (W F R L o:ℕ → vb) (δ b:vb) (hδ:0<δ) (hb:0<b)
    (hW:vo W vw vw)
    (hF:vo (fun j=> F j/W j) vw (𝓝 0))
    (hR:vo (fun j=> R j/W j) vw (𝓝 0))
    (ho:vo o vw (𝓝 0))
    (hlow: ∀ᶠ j in vw,b*W j≤L j)
    (hupp: ∀ᶠ j in vw,δ^3*L j≤48+6*F j+2*R j+2*o j*L j) :A4:= by
  have h48:vo (fun j=> (48:vb)/W j) vw (𝓝 0) := by
    simpa only [w6,v9,Cl] using (yR.comp hW).const_mul 48
  have he:vo (fun j=> (48+6*F j+2*R j)/W j) vw (𝓝 0) := by
    convert (h48.add (hF.const_mul 6)).add (hR.const_mul 2) using 1
    · ext j; ring
    · norm_num
  have hbound:= ho.eventually (Ac (show 0<δ^3/4 by positivity))
  have hsmall:= he.eventually (Ac (show 0<δ^3*b/2 by positivity))
  obtain ⟨j,hjW,hjo,hje,hjl,hju⟩ := (hW.eventually (xB (0:vb)) |>.and
    (hbound.and (hsmall.and (hlow.and hupp)))).exists
  have hl0:0<L j:= (x1 hb hjW).trans_le hjl
  have hopen:= vu hjo.le hl0.le
  have he':= (xf hjW).mp hje
  have hl':= va hjl (show 0≤δ^3/2 by positivity)
  nlinarith
variable {V:ℕ → Type u21} {I:ℕ → Type u22} {K:ℕ → Type u23} [∀ j,vd (V j)] [∀ j,vd (I j)] [∀ j,vh (V j)]
  [∀ j,xF (K j)] [∀ j,vD (K j)]
variable (G: ∀ j,ct.Fibers (V j) (I j)) (θ γ c:vb) (η:ℕ → vb)
  (ab ad: ∀ j,V j → K j) (ai: ∀ j,vf (ab j)) (aj: ∀ j,vf (ad j))
theorem kj (hθ:0<θ) (hγ:0<γ) (hγ1:γ<1) (hc:0<c) (hcγ:c<γ)
    (hn:vo (fun j=> (uY (V j):vb)) vw vw)
    (hη:vo η vw (𝓝 0)) (hη0: ∀ j,0≤η j) (hηb: ∀ j,η j≤θ/2)
    (hG: ∀ j,PreparedGraph (V j) (I j) (G j) θ γ c (η j))
    (t: ∀ j,I j → K j) (ht: ∀ j e y,y∈(G j).ah e →
      (ab j ((G j).aw e)-ab j y)*(ad j ((G j).aw e)-ad j y)=t j e)
    (mD:vo (fun j=> aO (ab j) (ad j) (ai j) (aj j)) vw vw) :A4:= by
  obtain ⟨δ,hδ,_,hlow⟩ := iX G θ γ c η ab ad ai aj hθ hγ hγ1 hcγ hn hη hη0 hηb hG t ht mD
  let W:= fun j=> aO (ab j) (ad j) (ai j) (aj j)
  let A:= fun j=> aI (ab j) (ad j) (ai j) (aj j)
  let m:= fun j=> a0 (ab j) (ad j) (ai j) (aj j)
  let F:= fun j=> aa (m j) (br (G j).ak (G j).ah δ)
  let R:= fun j=> aa (m j) (br
    ((G j).aJ ((uY (V j):vb)^γ)) ((G j).aL ((uY (V j):vb)^γ)) δ)
  have uy (j) :0≤F j:= vp (fun C _=> vk (bk _ _ _ _ C)
    (vp (fun e _=> vk ((G j).aX e) (h8 _ _ _))))
  have uG (j) :0≤R j:= vp (fun C _=> vk (bk _ _ _ _ C)
    (vp (fun y _=> vk ((G j).df _ y) (h8 _ _ _))))
  have hcomp:= dD G θ γ c η ab ad ai aj hθ hγ hγ1 hcγ hn hη hη0 hηb hG t ht
  have hcut:= gB G θ γ c η ab ad ai aj δ hδ hθ hγ hγ1 hc hcγ hn hη hη0 hηb hG t ht
  have hf:= gi W A F (64+8/θ) (by positivity)
    (fun j=> b5 _ _ _ _) (fun j=> bw _ _ _ _) uy mD hcomp hcut.1
  have hr:= gi W A R (64+8/θ) (by positivity)
    (fun j=> b5 _ _ _ _) (fun j=> bw _ _ _ _) uG mD hcomp hcut.2
  apply jy W F R (fun j=> aa (m j) (fun C=> cs δ (af uZ C)))
    (fun j=> (G j).bW ((uY (V j):vb)^γ)) δ (δ/4) hδ (by positivity)
    mD hf hr (o8 G θ γ c η hθ hγ1 hηb hn hG) hlow
  filter_upwards [jC G θ γ c η hγ hγ1 δ hδ hn hG] with j hj
  exact ki (G j) (ab j) (ad j) (ai j) (aj j) (t j) (ht j) δ
    ((uY (V j):vb)^γ) hδ.le (wJ (by exact_mod_cast (show 0<uY (V j) by have:= (hG j).c9; omega)) γ)
    (hG j).c9 ((hG j).cY (by linarith [hηb j])) hj.1 hj.2.2.1 hj.2.1 hj.2.2.2.2 hj.2.2.2.1
end WeakPinned
end
end
end
end
end
-- WeightedSelection
section
universe u1 u2 u3
section
section
open Filter MeasureTheory
namespace WeakPinned.aF
lemma q2 {J:Type u1} [vd J] (w T V:J → vb) (C ε:vb)
    (hw: ∀ j,0 < w j) (hW: ∑ j,w j=1)
    (hT: ∀ j,0≤T j) (hV: ∀ j,0≤V j)
    (hC:0≤C) (hε:0 < ε)
    (uX: ∑ j,w j*T j≤C) (uN: ∑ j,w j*V j≤ε) :
    ∃ j,T j≤2*C+1 ∧ V j≤2*ε:= by
  have hne: (uZ:u0 J).Nonempty:= by
    by_contra h
    rw [wv.mp h,CS] at hW
    norm_num at hW
  have hs: ∑ j,w j*(T j+(C+1)/ε*V j) ≤ ∑ j,w j*(2*C+1) := by
    simp only [wB,vg, ← vz]
    rw [hW,wM]
    have hv:= va uN (show 0≤(C+1)/ε by positivity)
    have he: (∑ j,w j*((C+1)/ε*V j)) = (C+1)/ε*(∑ j,w j*V j) := by
      simp only [vi]; apply vc wF; intros; ring
    rw [he]
    have he': (C+1)/ε*ε=C+1:= by field_simp
    rw [he'] at hv
    linarith
  obtain ⟨j,_,hj⟩ := Finset.exists_le_of_sum_le hne hs
  have hj':T j+(C+1)/ε*V j≤2*C+1:= (mul_le_mul_iff_right₀ (hw j)).mp hj
  refine ⟨j, (wy (vk (by positivity) (hV j))).trans hj', ?_⟩
  have hv': (C+1)/ε*V j≤2*C+1:= by linarith [hT j]
  have he: (C+1)/ε*(2*ε) =2*(C+1) := by field_simp
  by_contra h
  have hh:= BV (wn h) (show 0 < (C+1)/ε by positivity)
  rw [he] at hh
  linarith
end WeakPinned.aF
namespace WeakPinned.aF
open az aC bA NumberField
variable {P:Type u2} [vd P] [vh P]
variable {K:Type u3} [xF K] [vD K]
variable (ab ad:P → K) (ai:vf ab) (aj:vf ad)
omit ab ad ai aj in
lemma eI (q:u0 P → vb) (hq: ∀ C,0≤q C) (d d':ap P) :
    0≤bv q d d':= by
  exact xz (vp (fun C _=> vk (d.bp C) (hq C)))
    (vp (fun C _=> vk (d'.bp C) (hq C)))
omit ab ad ai aj in
def c8 (d d':ap P) :vb:=
  bv (aq uZ) d d'+cw (aB uZ) d d'
omit ab ad ai aj in
lemma kO (d d':ap P) :0≤c8 d d':= by
  apply xz (eI _ (fun C=> bR _ _) _ _)
  apply vp
  intro x _
  apply vk _ (xz (d.bS x) (d'.bS x))
  simp only [aB,vG,xc]; positivity
omit [vD K] in
include ai aj in
lemma g2 (hn:2≤uY P) :
    aZ ab ad (c8 (P:=P)) := by
  intro v
  exact (co ab ad ai aj hn _ v).add
    (dk ab ad ai aj hn _ v)
lemma oN (hn:2≤uY P) :
    bC ab ad ai aj c8=aO ab ad ai aj+aI ab ad ai aj:= by
  unfold c8
  rw [dm ab ad ai aj
    (co ab ad ai aj hn _) (dk ab ad ai aj hn _),
    gN ab ad ai aj hn,eO ab ad ai aj hn]
  rfl
def ca (f:ap P → ap P → vb) (v:vx K) :vb:=
  ∫ ω,f (bu ab v ω) (bu ad v ω) ∂ a6.aN
omit [vd P] [vD K] in
lemma fT (f:ap P → ap P → vb) (hf: ∀ d d',0≤f d d')
    (v:vx K) :0≤ca ab ad f v:= xA (fun _=> hf _ _)
lemma iq (f:ap P → ap P → vb) (hf: ∀ d d',0≤f d d') :
    (∑ v,aT.bs v*ca ab ad f v) ≤bC ab ad ai aj f:= by
  apply wy
  exact vk (by positivity) (vp (fun v _=> hf _ _))
omit ab ad ai aj in
lemma q7 (v:vx K) :0<aT.bs v:= by
  unfold aT.bs
  apply div_pos
  · exact_mod_cast (InfinitePlace.mult_pos (w:= v))
  · exact_mod_cast Cx (R:=ℚ) (M:=K)
lemma te (hn:2≤uY P) (q:u0 P → vb) (hq: ∀ C,0≤q C)
    (C ε:vb) (hC:0≤C) (hε:0<ε)
    (hscale:aO ab ad ai aj+aI ab ad ai aj≤C)
    (hvar:aa (a0 ab ad ai aj) q≤ε) :
    ∃ v:vx K,
      ca ab ad c8 v≤2*C+1 ∧ ca ab ad (bv q) v≤2*ε:= by
  apply q2 aT.bs _ _ C ε q7 aT.jl
    (fT ab ad _ kO)
    (fT ab ad _ (eI q hq)) hC hε
  · exact (iq ab ad ai aj _ kO).trans
      (by rw [oN ab ad ai aj hn]; exact hscale)
  · exact (iq ab ad ai aj _ (eI q hq)).trans
      (by rw [gN ab ad ai aj hn]; exact hvar)
end WeakPinned.aF
end
end
end
-- LogBounds
section
universe u1 u2 u3 u4 u5 u6
section
section
namespace WeakPinned.aF
variable {P:Type u1} [vd P] [vh P]
def dE (u:P → ℂ) (x y:P) :vb:=
  if x=y then 0 else |vj ‖u x-u y‖|
def dB (u:P → ℂ) :vb:=
  (∑ x, ∑ y,dE u x y)/((uY P:vb)*((uY P:vb)-1))
omit [vd P] in
lemma ja (u:P → ℂ) (x y:P) :0≤dE u x y:= by
  unfold dE; split_ifs <;> positivity
lemma g3 (u:P → ℂ) (C:vb) (hn:2≤uY P)
    (hC:dB u≤C) :
    (∑ x, ∑ y,dE u x y) ≤C*(uY P:vb)*((uY P:vb)-1) := by
  have hnR: (2:vb) ≤uY P:= by exact_mod_cast hn
  have hp:0 < (uY P:vb)*((uY P:vb)-1) := x1 (by linarith) (by linarith)
  simpa only [w1] using (v3 hp).mp hC
lemma jN (u:P → ℂ) (hn:2≤uY P) :0≤dB u:= by
  have hnR: (2:vb) ≤uY P:= by exact_mod_cast hn
  exact wZ (vp (fun _ _=> vp (fun _ _=> ja _ _ _))) (vk (by linarith) (by linarith))
lemma rs (u:P → ℂ) (C:vb) (hn:2≤uY P) (hC:dB u≤C) :
    ∃ x:P, (∑ y,dE u x y) ≤C*(uY P:vb) := by
  have hnR: (2:vb) ≤uY P:= by exact_mod_cast hn
  have un:0≤C:= (jN u hn).trans hC
  have hsum:= g3 u C hn hC
  by_contra hnot
  push Not at hnot
  have hpos:uZ.Nonempty (α:=P) := wa.mp (by simpa using (show 0<uY P by omega))
  have hs:= Finset.sum_lt_sum_of_nonempty hpos (fun x _=> hnot x)
  simp only [v4,vK,wz] at hs
  nlinarith
omit [vd P] in
lemma ru (u:P → ℂ) (R:vb) (hR:1 < R) (x y:P) (hxy:R < ‖u x-u y‖) :
    vj R≤dE u x y:= by
  have hne:x≠y:= by intro he; subst y; simp at hxy; linarith
  rw [dE,wW hne]
  have hl:= yB (by linarith:0<R) hxy.le
  exact hl.trans (zu _)
lemma mT (u:P → ℂ) (C:vb) (x:P)
    (hx: (∑ y,dE u x y) ≤C*(uY P:vb))
    (hn:2≤uY P) (R:vb) (hR:1 < R) :
    ((uZ.filter (fun y=> R < ‖u y-u x‖)).card:vb)/(uY P:vb) ≤C/vj R:= by
  let A:= uZ.filter (fun y=> R < ‖u y-u x‖)
  have hlog:= xE hR
  have hn0: (0:vb)<uY P:= by exact_mod_cast (show 0<uY P by omega)
  have hs: (A.card:vb)*vj R≤ ∑ y,dE u x y:= by
    calc
      (A.card:vb)*vj R= ∑ y∈A,vj R:= by simp
      _≤ ∑ y∈A,dE u x y:= by
        apply ve
        intro y hy
        apply ru u R hR x y
        simpa only [norm_sub_rev] using (vm.mp hy).2
      _≤ ∑ y,dE u x y:= wA
        (xL _) (fun y _ _=> ja u x y)
  apply (yj hn0 hlog).mpr
  nlinarith
omit [vd P] in
lemma rt (u:P → ℂ) (hu:vf u) (z:ℂ) (r:vb)
    (_hr:0<r) (_hr2:r<1/2) (x y:P) (hx: ‖u x-z‖<r) (hy: ‖u y-z‖<r) (hxy:x≠y) :
    -vj (2*r) ≤dE u x y:= by
  have hne:u x-u y≠0:= vN.mpr (fun h=> hxy (hu h))
  have hp:= zc.mpr hne
  have hd: ‖u x-u y‖<2*r:= by
    have hh:= norm_sub_le_norm_sub_add_norm_sub (u x) z (u y)
    rw [norm_sub_rev z] at hh
    linarith
  have hh:= yB hp hd.le
  rw [dE,wW hxy]
  have habs:= neg_le_abs (vj ‖u x-u y‖)
  linarith
lemma qP (u:P → ℂ) (hu:vf u) (C:vb)
    (hn:2≤uY P) (hC:dB u≤C) (z:ℂ) (r:vb)
    (hr:0<r) (hr2:r<1/2) :
    (((uZ.filter (fun x=> ‖u x-z‖<r)).card:vb)/(uY P:vb))^2≤
      1/(uY P:vb)+C/(-vj (2*r)) := by
  let A:= uZ.filter (fun x=> ‖u x-z‖<r)
  let T:= -vj (2*r)
  have hT:0<T:= by dsimp [T]; exact neg_pos.mpr (Real.log_neg (by positivity) (by linarith))
  have hnR: (2:vb) ≤uY P:= by exact_mod_cast hn
  have hn0: (0:vb)<uY P:= by linarith
  have un:0≤C:= (jN u hn).trans hC
  have ha: (A.card:vb) ≤uY P:= by exact_mod_cast wl A
  have ha0: (0:vb) ≤A.card:= wb _
  have hsum:= g3 u C hn hC
  have hpoint: ∀ x y:P, (if x∈A ∧ y∈A ∧ x≠y then T else 0) ≤dE u x y:= by
    intro x y
    split_ifs with h
    · exact rt u hu z r hr hr2 x y (vm.mp h.1).2
        (vm.mp h.2.1).2 h.2.2
    · exact ja _ _ _
  have hs:= ve (s:=uZ) (fun x _=>
    ve (s:=uZ) (fun y _=> hpoint x y))
  have heq: (∑ x:P, ∑ y:P,if x∈A ∧ y∈A ∧ x≠y then T else 0) =
      (A.card:vb)*((A.card:vb)-1)*T:= by
    have hrw (x:P) : (∑ y:P,if x∈A ∧ y∈A ∧ x≠y then T else 0) =
        if x∈A then ((A.card:vb)-1)*T else 0:= by
      by_cases hx:x∈A
      · simp only [hx,wX,wH]
        have hf:uZ.filter (fun y=> y∈A ∧ x≠y)=A.erase x:= by
          ext y; simp [ne_comm,and_comm]
        rw [← wd,hf,v4,wN hx,wz]
        rw [xT (zf.mpr ⟨x,hx⟩),yK]
      · simp [hx]
    simp_rw [hrw]
    rw [← wd]
    simp only [yl,v7,v4,wz]
    ring
  rw [heq] at hs
  have hcub: (A.card:vb)^2*T≤ (uY P:vb)*T+C*(uY P:vb)^2:= by
    have uu:= vk un hn0.le
    have uS:= vu ha hT.le
    nlinarith
  change ((A.card:vb)/(uY P:vb))^2≤1/(uY P:vb)+C/T
  rw [div_pow]
  apply (v3 (At hn0)).mpr
  apply (yc hT).mp
  have he: (1/(uY P:vb)+C/T)*(uY P:vb)^2*T=
      (uY P:vb)*T+C*(uY P:vb)^2:= by field_simp [AL hn0,AL hT]
  rw [he]
  exact hcub
end WeakPinned.aF
namespace WeakPinned.aF
open az aC bA NumberField MeasureTheory
lemma oH {J:Type u2} [vd J] (p f:J → vb) (a:vb)
    (hp: ∀ j,0≤p j) (hs: ∑ j,p j=1) :
    (∑ j,p j*|f j-∑ k,p k*f k|) ≤2*∑ j,p j*|f j-a| := by
  have hm: |a-∑ j,p j*f j| ≤ ∑ j,p j*|f j-a| := by
    have he:a-(∑ j,p j*f j) = ∑ j,p j*(a-f j) := by
      simp only [yD,vy,← vz,hs,wM]
    rw [he]
    refine (wk _ _).trans ?_
    apply ve
    intro j _
    rw [yb,vS (hp j),xV]
  calc
    _≤ ∑ j,p j*(|f j-a|+|a-∑ k,p k*f k|) := by
      apply ve
      intro j _
      exact va (Bj (f j) a _) (hp j)
    _= (∑ j,p j*|f j-a|)+|a-∑ k,p k*f k| := by
      simp only [wB,vg,← vz,hs,wM]
    _≤_:= by linarith
variable {P:Type u3} [vd P] [vh P]
def a4 (f:P → P → vb) :vb:= ∑ x, ∑ y,aS uZ x y*f x y
lemma gx (hn:2≤uY P) (x y:P) :0≤aS uZ x y:= by
  have hn': (2:vb)≤uY P:= by exact_mod_cast hn
  simp only [aS,vG,wX,vK]
  split_ifs
  · exact wZ Ch (vk (by positivity) (by linarith))
  · exact xP
lemma pa (hn:2≤uY P) :a4 (fun _ _:P=> 1)=1:= by
  simp only [a4,w8,cx uZ (by simpa using hn)]
  apply bY
  exact wa.mp (by simpa using (show 0<uY P by omega))
lemma kd (hn:2≤uY P) {f g:P → P → vb}
    (h: ∀ x y,x≠y → f x y≤g x y) :a4 f≤a4 g:= by
  apply ve
  intro x _
  apply ve
  intro y _
  by_cases hxy:x=y
  · subst y; simp [aS]
  · exact va (h x y hxy) (gx hn x y)
lemma lu (f g:P → P → vb) :a4 (fun x y=> f x y+g x y)=a4 f+a4 g:= by
  simp only [a4,wB,vg]
lemma se (hn:2≤uY P) (f:P → vb) :
    a4 (fun x _=> f x)=∑ x,aB uZ x*f x:= by
  simp only [a4,← vz,cx uZ (by simpa using hn)]
lemma rB (hn:2≤uY P) (f:P → vb) :
    a4 (fun _ y=> f y)=∑ y,aB uZ y*f y:= by
  rw [a4,vC]
  simp_rw [eM uZ _ _,← vz,cx uZ (by simpa using hn)]
lemma oo (hn:2≤uY P) (f:P → P → vb) (a:vb) :
    a4 (fun x y=> |f x y-a4 f|)≤2*a4 (fun x y=> |f x y-a|) := by
  have h:= oH (fun z:P×P=> aS uZ z.1 z.2)
    (fun z=> f z.1 z.2) a (fun z=> gx hn z.1 z.2)
    (by simpa only [wc,a4,w8] using pa (P:=P) hn)
  simpa only [wc,a4] using h
lemma pZ (d:ap P) (_hn:2≤uY P) :
    a4 (aK d.av)=aa d.av (aq uZ) := by
  exact (kf d.av (aS uZ)).symm
lemma n1 (d:ap P) (hn:2≤uY P) :
    a4 (fun x y=> |d.au x y-d.M|) ≤aa d.av (aq uZ)+
      2*(∑ x,aB uZ x*d.ao x) := by
  calc
    _≤a4 (fun x y=> aK d.av x y+d.ao x+d.ao y) := by
      apply kd hn
      intro x y hxy
      rw [show aK d.av x y=d.aY x y hxy from d.gt hn x y hxy,
        d.eg hn x y hxy]
      have hL:= d.fb x y hxy
      have hx:= d.bS x
      have hy:= d.bS y
      exact yW.mpr ⟨by linarith,by linarith⟩
    _=_:= by rw [lu,lu,pZ d hn,se hn,rB hn]; ring
end WeakPinned.aF
namespace WeakPinned.aF
open az aC bA NumberField MeasureTheory
variable {P:Type u4} [vd P] [vh P]
def fc (d:ap P) :vb:=
  aa d.av (aq uZ)+∑ x,aB uZ x*d.ao x
lemma oy (d:ap P) :0≤fc d:= by
  refine xz (vp (fun C _=> vk (d.bp C) (bR _ _))) ?_
  apply vp
  intro x _
  apply vk _ (d.bS x)
  simp only [aB,vG,xc]; positivity
lemma sP (d d':ap P) :c8 d d'=fc d+fc d':= by
  simp only [c8,fc,bv,cw,wB,vg]; ring
lemma nC (d d':ap P) :fc d≤c8 d d':= by
  rw [sP]; exact wy (oy d')
def cv (u:P → ℂ) (x y:P) :vb:= -vj ‖u x-u y‖
def cg (u:P → ℂ) (ω:a6.a8) (x y:P) :vb:=
  if x=y then 0 else |a6.cH ω (u x) (u y)|
lemma mf (u:P → ℂ) (d:ap P) (ω:a6.a8)
    (hn:2≤uY P) (hd: ∀ x y,x≠y → d.au x y=a6.eG ω (u x) (u y)) :
    a4 (fun x y=> |cv u x y-a4 (cv u)|) ≤
      4*fc d+2*a4 (cg u ω) := by
  have h1:= oo hn (cv u) d.M
  have h2:a4 (fun x y=> |cv u x y-d.M|) ≤
      a4 (fun x y=> |d.au x y-d.M|)+a4 (cg u ω) := by
    rw [← lu]
    apply kd hn
    intro x y hxy
    simp only [cg,wW hxy]
    have he:cv u x y-d.M=(d.au x y-d.M)-a6.cH ω (u x) (u y) := by
      rw [hd x y hxy]; simp only [cv,a6.cH]; ring
    rw [he]
    exact BQ _ _
  have h3:= n1 d hn
  have hL:0≤aa d.av (aq uZ) :=
    vp (fun C _=> vk (d.bp C) (bR _ _))
  unfold fc
  linarith
lemma fO (u:P → ℂ) (hu:vf u) :
    vA (fun ω=> a4 (cg u ω)) a6.aN:= by
  apply vv
  intro x _
  apply vv
  intro y _
  by_cases hxy:x=y
  · simp only [cg,hxy,xc,v9]; exact w9 _ _ _
  · simpa only [cg,wW hxy] using
      ((a6.bn (hu.ne hxy)).abs.const_mul (aS uZ x y))
lemma oe (u:P → ℂ) (hu:vf u) (hn:2≤uY P) :
    (∫ ω,a4 (cg u ω) ∂ a6.aN)≤4:= by
  have hi (x y:P) :vA (fun ω=> aS uZ x y*cg u ω x y) a6.aN:= by
    by_cases hxy:x=y
    · simp only [cg,hxy,xc,v9]; exact w9 _ _ _
    · simpa only [cg,wW hxy] using
        ((a6.bn (hu.ne hxy)).abs.const_mul (aS uZ x y))
  simp only [a4]
  rw [vI _ (fun x _=> vv _ (fun y _=> hi x y))]
  simp_rw [vI _ (fun y _=> hi _ y),vH]
  calc
    _≤ ∑ x,∑ y,aS uZ x y*4:= by
      apply ve; intro x _
      apply ve; intro y _
      apply va _ (gx hn x y)
      by_cases hxy:x=y
      · simp only [cg,hxy,xc,Br]; norm_num
      · simpa only [cg,wW hxy] using a6.eb (hu.ne hxy)
    _=4:= by
      have h:= pa (P:=P) hn
      simp only [a4,w8] at h
      simp only [← vz,h,wM]
variable {K:Type u5} [xF K] [vD K]
variable (ab ad:P → K) (ai:vf ab) (aj:vf ad)
omit [vD K] in
include ai aj in
lemma gJ (hn:2≤uY P) (v:vx K) :
    a4 (fun x y=> |cv (fun x=> v.embedding (ab x)) x y-
      a4 (cv (fun x=> v.embedding (ab x)))|) ≤4*ca ab ad c8 v+8:= by
  let u:P → ℂ:= fun x=> v.embedding (ab x)
  let L:= a4 (fun x y=> |cv u x y-a4 (cv u)|)
  have hu:vf u:= v.embedding.injective.comp ai
  have he:= oe u hu hn
  have hbound: ∀ᵐ ω ∂ a6.aN,L≤4*c8 (bu ab v ω) (bu ad v ω)+2*a4 (cg u ω) := by
    filter_upwards [sI ab ai v] with ω hgood
    have h:= mf u (bu ab v ω) ω hn (fun x y hxy=> by simp [bu,hgood,hxy,u])
    have hs:= nC (bu ab v ω) (bu ad v ω)
    dsimp only [L]
    linarith
  have hh:= integral_mono_ae (vM L)
    (((g2 ab ad ai aj hn v).const_mul 4).add ((fO u hu).const_mul 2)) hbound
  simp only [wG] at hh
  rw [v1 ((g2 ab ad ai aj hn v).const_mul 4)
    ((fO u hu).const_mul 2),vH,vH] at hh
  simp only [xu,yX,Af] at hh
  change L≤4*ca ab ad c8 v+8
  change L≤4*ca ab ad c8 v+2*(∫ ω,a4 (cg u ω) ∂ a6.aN) at hh
  linarith
end WeakPinned.aF
namespace WeakPinned.aF
open aC
variable {P:Type u6} [vd P] [vh P]
def c4 (u:P → ℂ) (x:P) :ℂ:= (vB (a4 (cv u)) :ℂ)*u x
lemma gr (u:P → ℂ) (hu:vf u) :
    vf (c4 u) := by
  intro x y h
  apply hu
  exact mul_left_cancel₀ (by exact_mod_cast (x2 (a4 (cv u)))) h
lemma np (u:P → ℂ) :
    dB u=a4 (fun x y=> |vj ‖u x-u y‖|) := by
  unfold dB a4
  simp only [w2]
  apply vc wF; intro x _
  apply vc wF; intro y _
  by_cases hxy:x=y
  · simp [aS,dE,hxy]
  · simp [aS,dE,hxy,w6,xn]
lemma pO (u:P → ℂ) (hu:vf u) (x y:P) (hxy:x≠y) :
    vj ‖c4 u x-c4 u y‖=a4 (cv u)+vj ‖u x-u y‖ := by
  have hz: ‖u x-u y‖≠0:= A2.mpr (vN.mpr (hu.ne hxy))
  simp only [c4,← yD,Cg,zq,vF,
    Ax (xD _)]
  rw [ya (x2 _) hz,za]
lemma jb (u:P → ℂ) (hu:vf u) (hn:2≤uY P) :
    dB (c4 u)=a4 (fun x y=> |cv u x y-a4 (cv u)|) := by
  rw [np]
  apply w0
  all_goals
    apply kd hn
    intro x y hxy
    rw [pO u hu x y hxy]
    have he: |a4 (cv u)+vj ‖u x-u y‖|=|cv u x y-a4 (cv u)| := by
      rw [← Ai]; congr 1; unfold cv; ring
    rw [he]
end WeakPinned.aF
end
end
end
-- EmpiricalCompactness
section
universe u1 u2 u3 u4
section
section
open MeasureTheory Filter Set
open scoped ENNReal
namespace WeakPinned.aF
local instance (p:Prop) :Ag p:= xv p
local instance:vt ag:= zX ag
local instance:wg ag:= ⟨wF⟩
variable {V:Type u1} {X:Type u2} [vd V] [vt X] [v0 X]
def bQ (U:V → X) :vs X:= a5 (fun _=> (uY V:vb)⁻¹) U
omit [v0 X] in
lemma lE (U:V → X) (hn:0<uY V) :vn (bQ U) := by
  apply dR
  · intro; positivity
  · simp only [v4,vK,wz]
    exact mul_inv_cancel₀ (by exact_mod_cast hn.ne')
def bh (U:V → X) (hn:0<uY V) :vl X:=
  ⟨bQ U,lE U hn⟩
lemma kU (U:V → X) (s:Ca X) [Ap (fun x=> U x∈s)] :
    bQ U s=vT (((uZ.filter (fun x=> U x∈s)).card:vb)/(uY V:vb)) := by
  simp only [bQ,a5,AX,B8,
    x8,Measure.dirac_apply,xk,Pi.one_apply,Ba,w8,v9]
  rw [← wd,v4,wz]
  rw [w6,ze (wb _),ENNReal.ofReal_natCast]
variable {P:ℕ → Type u4} [∀ n,vd (P n)] [∀ n,vh (P n)]
lemma ep (u: ∀ n,P n → ℂ) (x: ∀ n,P n)
    (hu: ∀ n,vf (u n)) (hn: ∀ n,2≤uY (P n))
    (hcard:vo (fun n=> (uY (P n):vb)) vw vw)
    (C:vb) (hC:0≤C) (hlog: ∀ n,dB (u n)≤C)
    (hx: ∀ n,(∑ y,dE (u n) (x n) y)≤C*(uY (P n):vb))
    (β:vl ag)
    (ht:vo (fun n=> bh (fun y=> ((u n y-u n (x n)):ag))
      (by have:= hn n; omega)) vw (𝓝 β)) :
    vO (β:vs ag) := by
  apply m5 ht
  · intro ε hε
    let R:= vB (C/ε+1)
    have hR:1<R:= by dsimp [R]; rw [Real.one_lt_exp_iff]; positivity
    refine ⟨R,vr (fun n=> ?_)⟩
    change bQ (fun y=> ((u n y-u n (x n)):ag)) _≤_
    rw [kU]
    apply xY
    have hh:= mT (u n) C (x n) (hx n) (hn n) R hR
    have hs: (uZ.filter (fun y=> (((u n y-u n (x n)):ag))∈
        (v2 '' yJ (0:ℂ) R)ᶜ))=
        uZ.filter (fun y=> R<‖u n y-u n (x n)‖) := by
      ext y
      simp [B2,BR]
    change (((uZ.filter (fun y=> (((u n y-u n (x n)):ag))∈
      (v2 '' yJ (0:ℂ) R)ᶜ)).card:vb)/(uY (P n):vb))≤ε
    rw [hs]
    apply hh.trans
    rw [show vj R=C/ε+1 by simp [R]]
    apply (v3 (by positivity:0<C/ε+1)).mpr
    have he:ε*(C/ε+1)=C+ε:= by field_simp
    rw [he]
    linarith
  · intro z ε hε
    let T:= 2*C/ε^2+1
    let r:= vB (-T)/2
    have hT:0<T:= by dsimp [T]; positivity
    have hr:0<r:= by dsimp [r]; positivity
    have hr2:r<1/2:= by dsimp [r]; have hh:= Real.exp_lt_one_iff.mpr (neg_neg_of_pos hT); linarith
    have hsmall:vo (fun n=> 1/(uY (P n):vb)) vw (𝓝 0) := by simpa only [BY,wr] using (yR.comp hcard)
    have hsmall': ∀ᶠ n in vw,1/(uY (P n):vb)≤ε^2/2:=
      hsmall.eventually_le_const (by positivity)
    refine ⟨r,hr,hsmall'.mono (fun n hn'=> ?_)⟩
    change bQ (fun y=> ((u n y-u n (x n)):ag)) _≤_
    rw [kU]
    apply xY
    have hs: (uZ.filter (fun y=> (((u n y-u n (x n)):ag))∈
        v2 '' Metric.ball z r))=
        uZ.filter (fun y=> ‖u n y-(z+u n (x n))‖<r) := by
      ext y
      simp only [vm,vG,wX,Set.mem_image,OnePoint.coe_eq_coe,exists_eq_right,
        Metric.mem_ball,BR]
      ring_nf
    rw [hs]
    have hh:= qP (u n) (hu n) C (hn n) (hlog n) (z+u n (x n)) r hr hr2
    have hl: -vj (2*r)=T:= by
      rw [show 2*r=vB (-T) by dsimp [r]; ring,za,neg_neg]
    rw [hl] at hh
    have uu:C/T≤ε^2/2:= by
      apply (v3 hT).mpr
      have he:ε^2/2*T=C+ε^2/2:= by dsimp [T]; field_simp
      rw [he]
      linarith [yw ε]
    nlinarith
end WeakPinned.aF
end
end
end
-- FiniteMixtures
section
universe u1 u2 u3 u4 u5 u6 u7
section
section
open MeasureTheory Filter
open scoped ENNReal
namespace WeakPinned.aF
variable {I:Type u1} {V:Type u2} {X:Type u3} {Y:Type u4} [vd I] [vd V]
  [vt X] [vt Y]
lemma rM (w:I → vb) (p:I → V → vb) (U:I × V → X)
    (hw: ∀ i,0≤w i) (hp: ∀ i x,0≤p i x) (hpsum: ∀ i,∑ x,p i x=1) :
    a5 (b8 w p) (fun r=> U (r.1,r.2.1))=a5 (ci w p) U:= by
  unfold a5 b8 ci
  simp only [wc]
  apply vc wF
  intro i _
  apply vc wF
  intro x _
  rw [show (∑ z,∑ t,vT (w i*p i x*p i z*p i t) • AE (U (i,x))) =
    ∑ z,vT (w i*p i x*p i z) • AE (U (i,x)) by
      apply vc wF
      intro z _
      rw [← Finset.sum_smul,← y2 (fun t _=> vk (vk (vk (hw i) (hp i x)) (hp i z)) (hp i t)),
        ← vi,hpsum,w8]]
  rw [← Finset.sum_smul,← y2 (fun z _=> vk (vk (hw i) (hp i x)) (hp i z)),
    ← vi,hpsum,w8]
lemma rj (w v:I → vb) (U:I → X) (hle: ∀ i,w i≤v i) :
    a5 w U≤a5 v U:= by
  apply Measure.le_iff.mpr
  intro s hs
  simp only [a5,AX,B8,x8]
  apply ve
  intro i _
  gcongr
  exact hle i
lemma rk (w:I → vb) (v:V → vb) (U:I → X) (W:V → Y)
    (hw: ∀ i,0≤w i) :
    (a5 w U).prod (a5 v W)=
      a5 (fun r:I × V=> w r.1*v r.2) (fun r=> (U r.1,W r.2)) := by
  simp only [a5,← Measure.sum_fintype,Measure.prod_sum,
    Measure.prod_smul_left,Measure.prod_smul_right,Measure.dirac_prod_dirac,
    BG,ze (hw _),xn]
lemma rl (w:I → vb) (U:I → X) (c:vb) (hc:0≤c) :
    a5 (fun i=> c*w i) U=vT c •a5 w U:= by
  simp only [a5,ze hc,Finset.smul_sum,BG]
end WeakPinned.aF
end
end
section
section
open MeasureTheory Filter
open scoped ENNReal
namespace WeakPinned.aF
open aC
variable {V:Type u5} {I:Type u6} {X:Type u7} [vd V] [vh V] [vd I]
  [vt X] [v0 X]
  [we X] [wg X] [ww X]
variable (G:ct.Fibers V I)
lemma qD (F:V → V → vb) :
    (∑ e,G.ak e*∑ y,aB (G.ah e) y*F (G.aw e) y)=
      ∑ x,∑ y,G.aV x y*F x y:= by
  rw [← G.j8]
  simp only [vi,← w1,G.g9]
  exact vC
lemma mB (U:V → V → X) (hG:0<G.aD)
    (hB: ∀ e,(G.ah e).Nonempty) :
    a5 (ci G.ak (fun e=> aB (G.ah e)))
      (fun r=> U (G.aw r.1) r.2)=
    a5 (fun r:V × V=> G.aV r.1 r.2) (fun r=> U r.1 r.2) := by
  have hw (r:I × V) :0≤ci G.ak (fun e=> aB (G.ah e)) r:=
    vk (G.aX _) (ct.Fibers.eD _ _)
  let:vn (a5 (ci G.ak (fun e=> aB (G.ah e)))
      (fun r=> U (G.aw r.1) r.2)) := dR _ _ hw
        (m2 _ _ (G.bJ hG) (fun e=> bY _ (hB e)))
  let:vn (a5 (fun r:V × V=> G.aV r.1 r.2) (fun r=> U r.1 r.2)) :=
    dR _ _ (fun r=> G.mr _ _)
      (by simpa only [wc] using G.m1 hG)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [dM _ _ hw,dM _ _ (fun r=> G.mr _ _)]
  simp only [ci,wc,w1,← vi]
  exact qD G (fun x y=> f (U x y))
omit G in
lemma ny (hn:2≤uY V) (x y:V) :
    aS uZ x y≤2*(uY V:vb)⁻¹*(uY V:vb)⁻¹ := by
  have hnR: (2:vb)≤uY V:= by exact_mod_cast hn
  have hn0: (0:vb)<uY V:= by linarith
  simp only [aS,vG,wX,vK]
  split_ifs
  · field_simp
    apply (v3 (by linarith:0<(Fintype.card V:ℝ)-1)).mpr
    nlinarith
  · positivity
omit [vd I] [v0 X] [we X] [wg X] [ww X] in
lemma kx (U:V → X) (hn:2≤uY V) (M:vb) (hM:0≤M)
    (hdom: ∀ x y,G.aV x y≤M*aS uZ x y) :
    a5 (fun r:V × V=> G.aV r.1 r.2) (fun r=> (U r.1,U r.2))≤
      vT (2*M) • (bQ U).prod (bQ U) := by
  rw [bQ,rk _ _ _ _ (fun _=> by positivity),← rl _ _ _ (by positivity)]
  apply rj
  intro r
  calc
    _≤M*aS uZ r.1 r.2:= hdom _ _
    _≤M*(2*(uY V:vb)⁻¹*(uY V:vb)⁻¹) :=
      va (ny hn _ _) hM
    _=_:= by ring
end WeakPinned.aF
end
end
end
-- ChartLimits
section
universe u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
section
section
open MeasureTheory Filter Set
namespace WeakPinned.aF
variable {X:Type u1} {Y:Type u2} [vt X] [vt Y]
lemma jI (j:X → Y) (hj:xj j)
    (μ:vs Y) [vn μ] (hfin: ∀ᵐ y ∂ μ,y∈yk j) :
    vn (μ.comap j) := by
  constructor
  rw [hj.comap_apply,image_univ]
  exact Cw (subset_univ _) (by
    convert ae_iff.mp hfin using 2
    ext y
    simp) |>.trans measure_univ
lemma lJ (j:X → Y) (hj:xj j)
    (μ:vs Y) (hfin: ∀ᵐ y ∂ μ,y∈yk j) : (μ.comap j).map j=μ:= by
  rw [hj.map_comap]
  exact B7 hfin
lemma sy (j:X → Y) (hj:xj j) (μ:vs Y)
    {s:Ca X} : (∀ᵐ x ∂ μ.comap j,x∈s) ↔ μ (j '' sᶜ)=0:= by
  rw [ae_iff,hj.comap_apply]
  rfl
variable [we X] [we Y] [wg X] [wg Y]
lemma jV (j:X → Y) (hj:yA j)
    [ww Y] (α:ℕ → vl Y) (β:vl Y)
    (ht:vo α vw (𝓝 β)) (s:Ca X) (hs:z2 s)
    (hα: ∀ n,(α n:vs Y) (j '' sᶜ)=0) :
    ∀ᵐ x ∂ (β:vs Y).comap j,x∈s:= by
  rw [sy j hj.measurableEmbedding]
  apply w0 _ zero_le
  apply (z5 ht
    (hj.isOpenMap _ hs.isOpen_compl)).trans
  apply liminf_le_of_frequently_le'
  exact (vr (fun n=> le_of_eq (hα n))).frequently
end WeakPinned.aF
end
end
section
section
open MeasureTheory Filter Set
namespace WeakPinned.aF
lemma gV {A:Type u3} {B:Type u4} {X:Type u5} {Y:Type u6} [vt A] [vt B]
    [vt X] [vt Y] (j:A → X) (k:B → Y)
    (hj:vq j) (hk:xj k)
    (f:A → B) (g:X → Y) (hf:vq f) (hg:vq g)
    (μ:vs A) (ν:vs B) (hcomm:k ∘ f=g ∘ j)
    (hm: (μ.map j).map g=ν.map k) :μ.map f=ν:= by
  apply hk.map_injective
  rw [yF hk.measurable hf,hcomm,← yF hg hj]
  exact hm
lemma s8 {A:Type u7} {B:Type u8} [vt A] [vt B]
    (j:A → B) (hj:xj j) (μ ν:vs A)
    (h:μ.map j ≪ ν.map j) :μ≪ν:= by
  intro s hs
  have hν:ν.map j (j '' s)=0:= by
    rw [hj.map_apply,hj.injective.preimage_image]
    exact hs
  have hμ:= h hν
  rwa [hj.map_apply,hj.injective.preimage_image] at hμ
lemma gs {A:Type u9} {B:Type u10} [vt A] [vt B]
    (j:A → B) (hj:xj j) (μ:vs A) :
    ∀ᵐ x ∂ μ.map j,x∈yk j:= by
  apply (yy hj.measurable.aemeasurable hj.measurableSet_range).mpr
  exact vr (fun _=> mem_range_self _)
abbrev dT:ℂ × ℂ → ag × ag:= yz v2 v2
abbrev dt:dy ℂ → dy ag:= yz v2
  (yz v2 dT)
abbrev bU:bK ℂ → bK ag:= yz dt (yz dT dT)
lemma bD:yA dT:=
  xx.prodMap xx
lemma cj:yA dt:=
  xx.prodMap (xx.prodMap bD)
lemma cN:yA bU:=
  cj.prodMap (bD.prodMap bD)
end WeakPinned.aF
end
end
section
section
open MeasureTheory Filter
open scoped ENNReal
namespace WeakPinned.aF
open aC
variable {V:Type u11} {I:Type u12} [vd V] [vh V] [vd I]
variable (G:ct.Fibers V I)
local instance:vt ag:= zX ag
local instance:wg ag:= ⟨wF⟩
omit [vd I] in
lemma ga (r:I × V) :
    0≤ci G.ak (fun e=> aB (G.ah e)) r:=
  vk (G.aX _) (ct.Fibers.eD _ _)
omit [vd I] in
lemma fr (r:I × V × V × V) :
    0≤b8 G.ak (fun e=> aB (G.ah e)) r:=
  vk (vk (vk (G.aX _) (ct.Fibers.eD _ _))
    (ct.Fibers.eD _ _)) (ct.Fibers.eD _ _)
def ba (bl bt:V → ag) (hG:0<G.aD)
    (hB: ∀ e,(G.ah e).Nonempty) :vl (dy ag) :=
  jJ (ci G.ak (fun e=> aB (G.ah e)))
    (f7 G.aw bl bt) (ga G)
      (m2 _ _ (G.bJ hG) (fun e=> bY _ (hB e)))
def bj (bl bt:V → ag) (hG:0<G.aD)
    (hB: ∀ e,(G.ah e).Nonempty) :vl (bK ag) :=
  jJ (b8 G.ak (fun e=> aB (G.ah e)))
    (ey G.aw bl bt) (fr G)
      (qc _ _ (G.bJ hG) (fun e=> bY _ (hB e)))
lemma j4 (bl bt:V → ag) (hG:0<G.aD)
    (hB: ∀ e,(G.ah e).Nonempty) :
    (bj G bl bt hG hB:vs (bK ag)).map xb=
      (ba G bl bt hG hB:vs (dy ag)) := by
  change (a5 _ _).map _=a5 _ _
  rw [j5 _ _ _ vW]
  exact rM G.ak (fun e=> aB (G.ah e)) (f7 G.aw bl bt) G.aX (fun e=> ct.Fibers.eD _) (fun e=> bY _ (hB e))
lemma lb (bl bt:V → ag) (hG:0<G.aD)
    (hB: ∀ e,(G.ah e).Nonempty) (hn:2≤uY V) (M:vb) (hM:0≤M)
    (hdom: ∀ x y,G.aV x y≤M*aS uZ x y) :
    (ba G bl bt hG hB:vs (dy ag)).map (fun q=> (q.1,q.2.2.1))≤
      vT (2*M) • (bQ bl).prod (bQ bl) := by
  change (a5 (ci G.ak (fun e=> aB (G.ah e)))
    (f7 G.aw bl bt)).map (fun q=> (q.1,q.2.2.1))≤_
  rw [j5 _ _ (fun q:dy ag=> (q.1,q.2.2.1)) (by fun_prop)]
  change a5 (ci G.ak (fun e=> aB (G.ah e))) (fun r=> (bl (G.aw r.1),bl r.2))≤_
  rw [mB G (fun x y=> (bl x,bl y)) hG hB]
  exact kx G bl hn M hM hdom
lemma lc (bl bt:V → ag) (hG:0<G.aD)
    (hB: ∀ e,(G.ah e).Nonempty) (hn:2≤uY V) (M:vb) (hM:0≤M)
    (hdom: ∀ x y,G.aV x y≤M*aS uZ x y) :
    (ba G bl bt hG hB:vs (dy ag)).map (fun q=> (q.2.1,q.2.2.2))≤
      vT (2*M) • (bQ bt).prod (bQ bt) := by
  change (a5 (ci G.ak (fun e=> aB (G.ah e)))
    (f7 G.aw bl bt)).map (fun q=> (q.2.1,q.2.2.2))≤_
  rw [j5 _ _ (fun q:dy ag=> (q.2.1,q.2.2.2)) (by fun_prop)]
  change a5 (ci G.ak (fun e=> aB (G.ah e))) (fun r=> (bt (G.aw r.1),bt r.2))≤_
  rw [mB G (fun x y=> (bt x,bt y)) hG hB]
  exact kx G bt hn M hM hdom
end WeakPinned.aF
end
end
end
-- GridBounds
section
universe u1 u2 u3
section
section
open Filter MeasureTheory
namespace WeakPinned.a6
def i9 (ω:a8) (r:vb) :ℤ:= ⌊(-r-ω.1.1)/vj 2⌋
def d9 (ω:a8) (r:vb) (z:ℂ) :ℤ × ℤ:=
  (jr ((2:vb)^i9 ω r) (dj (i9 ω r) ω.2.1) (ay ω.1.1 ω.1.2 z).1,
   jr ((2:vb)^i9 ω r) (dj (i9 ω r) ω.2.2) (ay ω.1.1 ω.1.2 z).2)
lemma qN (z w:ℂ) :
    ∀ᵐ ω ∂ aN,
      (∃ m,aM m ω.2 (ay ω.1.1 ω.1.2 z) (ay ω.1.1 ω.1.2 w)) ∧
      (∀ m,aM m ω.2 (ay ω.1.1 ω.1.2 z) (ay ω.1.1 ω.1.2 w) →
        aM (m+1) ω.2 (ay ω.1.1 ω.1.2 z) (ay ω.1.1 ω.1.2 w)) := by
  have hm (m:ℤ) :w3 {ω:a8 | aM m ω.2
      (ay ω.1.1 ω.1.2 z) (ay ω.1.1 ω.1.2 w)} :=
    cU v8
      ((dS z).comp vW) ((dS w).comp vW) m
  have hs:w3 {ω:a8 |
      (∃ m,aM m ω.2 (ay ω.1.1 ω.1.2 z) (ay ω.1.1 ω.1.2 w)) ∧
      (∀ m,aM m ω.2 (ay ω.1.1 ω.1.2 z) (ay ω.1.1 ω.1.2 w) →
        aM (m+1) ω.2 (ay ω.1.1 ω.1.2 z) (ay ω.1.1 ω.1.2 w))} := by
    simp only [Aa,zt,yO]
    refine (z3 hm).inter (wx (fun m=> ?_))
    convert (hm m).compl.union (hm (m+1)) using 1
    ext ω
    exact imp_iff_not_or
  apply (xd hs).mpr
  filter_upwards with p
  have hn: ∀ᵐ ω ∂ aE, ∀ m,aM m ω (ay p.1 p.2 z) (ay p.1 p.2 w) →
      aM (m+1) ω (ay p.1 p.2 z) (ay p.1 p.2 w) := by
    exact eventually_countable_forall.mpr (fun m=> eX m _ _)
  filter_upwards [cS (ay p.1 p.2 z) (ay p.1 p.2 w),hn] with ω he hn
  obtain ⟨n,he⟩ := he
  exact ⟨⟨(n:ℤ),he⟩,hn⟩
lemma sK {ω:a8} {z w:ℂ} (hzw:z≠w)
    (he: ∃ m,aM m ω.2 (ay ω.1.1 ω.1.2 z) (ay ω.1.1 ω.1.2 w))
    (hn: ∀ m,aM m ω.2 (ay ω.1.1 ω.1.2 z) (ay ω.1.1 ω.1.2 w) →
      aM (m+1) ω.2 (ay ω.1.1 ω.1.2 z) (ay ω.1.1 ω.1.2 w)) (r:vb) :
    d9 ω r z=d9 ω r w ↔ r≤eG ω z w:= by
  rw [show d9 ω r z=d9 ω r w ↔ aM (i9 ω r) ω.2
    (ay ω.1.1 ω.1.2 z) (ay ω.1.1 ω.1.2 w) by simp only [d9,Bt,aM]]
  rw [dv (cZ _ _ hzw) he hn]
  unfold i9 eG aW
  rw [Int.le_floor,wq (xE (by norm_num: (1:ℝ)<2))]
  constructor <;> intro h <;> linarith
def mg (ω:a8) (r m:vb) :vb:= vB (m+ω.1.1)*(2:vb)^i9 ω r
lemma tg (ω:a8) (r m:vb) :0< mg ω r m:= by unfold mg; positivity
lemma s7 (ω:a8) (r m:vb) :
    vj (mg ω r m)=m+ω.1.1+(i9 ω r:vb)*vj 2:= by
  unfold mg
  rw [ya (x2 _) (by positivity),za,Bu]
lemma qr (ω:a8) (r m:vb) :
    vB (m-r)/2 < mg ω r m ∧ mg ω r m≤vB (m-r) := by
  have hl:= zO ((-r-ω.1.1)/vj 2)
  have hu:= yo ((-r-ω.1.1)/vj 2)
  have hp:0<vj 2:= xE (by norm_num)
  have hl':= (wq hp).mp hl
  have hu':= (xf hp).mp hu
  change (i9 ω r:vb)*vj 2≤ -r-ω.1.1 at hl'
  change -r-ω.1.1<((i9 ω r:vb)+1)*vj 2 at hu'
  constructor
  · rw [← yu (by norm_num: (0:ℝ)<2),← BM]
    rw [← yu (tg ω r m),Real.exp_lt_exp,s7]
    nlinarith
  · rw [← yu (tg ω r m),zV,s7]
    linarith
lemma rr {ω:a8} {r m:vb} {z w:ℂ}
    (h:d9 ω r z=d9 ω r w) :
    ‖(vB m:ℂ)*z-(vB m:ℂ)*w‖ < 2*mg ω r m:= by
  have ai:= jg (by positivity:0<(2:ℝ)^i9 ω r) (wC xb h)
  have aj:= jg (by positivity:0<(2:ℝ)^i9 ω r) (wC xN h)
  have hh:= (dC ω.1.1 ω.1.2 z w).1
  have hm:= BV (show vB (-ω.1.1)*‖z-w‖ < 2*(2:vb)^i9 ω r by linarith)
    (xD (m+ω.1.1))
  have he:vB (m+ω.1.1)*vB (-ω.1.1)=vB m:= by rw [← zQ]; congr 1; ring
  rw [← yD,Cg,zq,vF,Ax (xD _)]
  unfold mg
  rw [← w1,he] at hm
  nlinarith
end WeakPinned.a6
namespace WeakPinned.bA
open NumberField az
variable {P:Type u1} {K:Type u2} [vd P] [vh P] [xF K] [vD K]
variable (Z:P → K) (hZ:vf Z) (v:vx K)
omit [vD K] in
include hZ in
lemma rQ: ∀ᵐ ω ∂ a6.aN, ∀ r x y,
    (bu Z v ω).cr r x y ↔ a6.d9 ω r (v.embedding (Z x))=a6.d9 ω r (v.embedding (Z y)) := by
  have hr: ∀ᵐ ω ∂ a6.aN, ∀ x y,
      (∃ m,a6.aM m ω.2 (a6.ay ω.1.1 ω.1.2 (v.embedding (Z x))) (a6.ay ω.1.1 ω.1.2 (v.embedding (Z y)))) ∧
      (∀ m,a6.aM m ω.2 (a6.ay ω.1.1 ω.1.2 (v.embedding (Z x))) (a6.ay ω.1.1 ω.1.2 (v.embedding (Z y))) →
        a6.aM (m+1) ω.2 (a6.ay ω.1.1 ω.1.2 (v.embedding (Z x))) (a6.ay ω.1.1 ω.1.2 (v.embedding (Z y)))) := by
    simp only [BZ]
    exact fun x y=> a6.qN _ _
  filter_upwards [sI Z hZ v,hr] with ω hg hr
  intro r x y
  by_cases hxy:x=y
  · subst y; simp [ap.cr]
  · rw [ap.cr,or_iff_right hxy]
    change (r≤ if sH Z v ω ∧ x≠y then a6.eG ω (v.embedding (Z x)) (v.embedding (Z y)) else 0) ↔ _
    rw [wH ⟨hg,hxy⟩]
    exact (a6.sK (bN Z hZ v hxy) (hr x y).1 (hr x y).2 r).symm
end WeakPinned.bA
end
end
section
section
open Filter MeasureTheory
namespace WeakPinned.a6
lemma tD {l:vb} (hl:0<l) (s x y:vb) :
    |(jr l s x:vb)-(jr l s y:vb)| < |x-y|/l+1:= by
  have hx:= zO ((x-s)/l)
  have hy:= yo ((y-s)/l)
  have hx':= yo ((x-s)/l)
  have hy':= zO ((y-s)/l)
  have hh: (x-s)/l-(y-s)/l=(x-y)/l:= by ring
  have hle:= vV (zu (x-y)) hl.le
  have hge:= vV (CB (x-y)) hl.le
  rw [neg_div] at hge
  unfold jr
  apply abs_lt.mpr
  constructor <;> linarith
lemma pj (ω:a8) (r m:vb) (z w:ℂ) :
    vB (-ω.1.1)*‖z-w‖/(2:vb)^i9 ω r=
      ‖(vB m:ℂ)*z-(vB m:ℂ)*w‖/mg ω r m:= by
  rw [← yD,Cg,zq,vF,Ax (xD _)]
  unfold mg
  have he:vB (-ω.1.1)*vB (m+ω.1.1)=vB m:= by
    rw [← zQ]; congr 1; ring
  field_simp
  nlinarith [wC (fun t:vb=> ‖z-w‖*t) he]
lemma sp (ω:a8) (r m:vb) (z w:ℂ) :
    |((d9 ω r z).1:vb)-((d9 ω r w).1:vb)| <
      ‖(vB m:ℂ)*z-(vB m:ℂ)*w‖/mg ω r m+1 ∧
    |((d9 ω r z).2:vb)-((d9 ω r w).2:vb)| <
      ‖(vB m:ℂ)*z-(vB m:ℂ)*w‖/mg ω r m+1:= by
  have ai: |(ay ω.1.1 ω.1.2 z).1-(ay ω.1.1 ω.1.2 w).1|≤
      vB (-ω.1.1)*‖z-w‖ := by
    simpa only [← iS ω.1.1 ω.1.2 (z-w),g8,ay,Complex.sub_re] using
      BI (dU ω.1.1 ω.1.2 z-dU ω.1.1 ω.1.2 w)
  have aj: |(ay ω.1.1 ω.1.2 z).2-(ay ω.1.1 ω.1.2 w).2|≤
      vB (-ω.1.1)*‖z-w‖ := by
    simpa only [← iS ω.1.1 ω.1.2 (z-w),g8,ay,Complex.sub_im] using
      BH (dU ω.1.1 ω.1.2 z-dU ω.1.1 ω.1.2 w)
  have hp:0<(2:vb)^i9 ω r:= by positivity
  constructor
  · exact (tD hp _ _ _).trans_le (xo
      ((vV ai hp.le).trans_eq (pj ω r m z w)) xP)
  · exact (tD hp _ _ _).trans_le (xo
      ((vV aj hp.le).trans_eq (pj ω r m z w)) xP)
lemma oP {P:Type u3} [vh P] (A:u0 P) (u:P → ℂ)
    (ω:a8) (r m:vb) (b:ℂ) (R L:vb) (M:ℕ)
    (hR:0≤R) (hL:0<L) (hside:L≤ mg ω r m)
    (hM:2*R/L+1≤M)
    (hA: ∀ x∈A, ‖(vB m:ℂ)*u x+b‖≤R) :
    (A.image (fun x=> d9 ω r (u x))).card≤ (2*M+1)^2:= by
  classical
  rcases A.eq_empty_or_nonempty with h | ⟨tM,hx₀⟩
  · simp [h]
  let r3:= d9 ω r (u tM)
  have hd (x:P) (hx:x∈A) :
      ‖(vB m:ℂ)*u x-(vB m:ℂ)*u tM‖≤2*R:= by
    rw [show (vB m:ℂ)*u x-(vB m:ℂ)*u tM=
      ((vB m:ℂ)*u x+b)-((vB m:ℂ)*u tM+b) by ring]
    exact (norm_sub_le _ _).trans (by linarith [hA x hx,hA tM hx₀])
  have hg (x:P) (hx:x∈A) :
      |((d9 ω r (u x)).1:vb)-(r3.1:vb)|≤M ∧
      |((d9 ω r (u x)).2:vb)-(r3.2:vb)|≤M:= by
    have hb: ‖(vB m:ℂ)*u x-(vB m:ℂ)*u tM‖/mg ω r m+1≤M:= by
      apply Ad _ hM
      apply xo _ xP
      exact Ar (by positivity) (hd x hx) hL hside
    exact ⟨(sp ω r m _ _).1.le.trans hb,(sp ω r m _ _).2.le.trans hb⟩
  have hs:A.image (fun x=> d9 ω r (u x)) ⊆
      (Finset.Icc (r3.1-(M:ℤ)) (r3.1+(M:ℤ))) ×ˢ
      (Finset.Icc (r3.2-(M:ℤ)) (r3.2+(M:ℤ))) := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := vJ.mp hp
    have hh:= hg x hx
    rcases yW.mp hh.1 with ⟨ha,hb⟩
    rcases yW.mp hh.2 with ⟨hc,hd⟩
    simp only [wU,Finset.mem_Icc]
    constructor
    · constructor
      · exact_mod_cast (show (r3.1:vb)-(M:vb)≤((d9 ω r (u x)).1:vb) by linarith)
      · exact_mod_cast (show ((d9 ω r (u x)).1:vb)≤(r3.1:vb)+(M:vb) by linarith)
    · constructor
      · exact_mod_cast (show (r3.2:vb)-(M:vb)≤((d9 ω r (u x)).2:vb) by linarith)
      · exact_mod_cast (show ((d9 ω r (u x)).2:vb)≤(r3.2:vb)+(M:vb) by linarith)
  calc
    _≤_:= vZ hs
    _= (2*M+1)^2:= by
      rw [Finset.card_product,Int.card_Icc,Int.card_Icc]
      have he (z:ℤ) : (z+(M:ℤ)+1-(z-(M:ℤ))).toNat=2*M+1:= by omega
      rw [he,he,pow_two]
end WeakPinned.a6
end
end
end
-- PartitionIntegrals
section
universe u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
section
section
open Filter MeasureTheory
namespace WeakPinned.az.ap
variable {P:Type u1} [vd P] [vh P]
variable (d:ap P)
lemma sS (r:vb) (f:P → vb) :
    (∑ C∈d.bH r, ∑ x∈C,f x)=∑ x,f x:= by
  have hh (x:P) : (∑ C∈d.bH r,if x∈C then f x else 0)=f x:= by
    rw [yZ (d.bq r x)]
    · simp [d.lA]
    · intro C hC hne
      rw [wW]
      exact fun hx=> hne (d.cL hC hx)
    · simp
  calc
    _= ∑ C∈d.bH r, ∑ x,if x∈C then f x else 0:= by simp
    _= ∑ x, ∑ C∈d.bH r,if x∈C then f x else 0:= vC
    _=_:= by simp_rw [hh]
lemma m0 (r:vb) (p:P → vb) (v:u0 P → vb) :
    (∑ x,p x*v (d.bq r x))=∑ C∈d.bH r,v C*(∑ x∈C,p x) := by
  rw [← d.sS r (fun x=> p x*v (d.bq r x))]
  apply vc wF
  intro C hC
  rw [vi]
  apply vc wF
  intro x hx
  rw [← d.cL hC hx]
  ring
end WeakPinned.az.ap
namespace WeakPinned.aF
open az aC
variable {P:Type u2} [vd P] [vh P]
omit [vh P] in
lemma iH (p f g:P → vb) (hp: ∀ x,0≤p x) (h1: ∑ x,p x=1)
    (η:vb) (hfg: ∀ x,|f x-g x| ≤η) :
    |(∑ x,p x*f x)-(∑ x,p x*g x)| ≤η:= by
  rw [← vy]
  calc
    _≤ ∑ x, |p x*f x-p x*g x| := wk _ _
    _= ∑ x,p x*|f x-g x| := by simp_rw [← yD,yb,vS (hp _)]
    _≤ ∑ x,p x*η:= ve (fun x _=> va (hfg x) (hp x))
    _=η:= by rw [← vz,h1,wM]
lemma mX (d:ap P) (r:vb) (p a f:P → vb)
    (hp: ∀ x,0≤p x) (ha: ∀ x,0≤a x) (hp1: ∑ x,p x=1) (ha1: ∑ x,a x=1)
    (A:u0 (u0 P)) (hA:A⊆d.bH r) (v:u0 P → vb) (η H:vb)
    (hf: ∀ x,|f x-v (d.bq r x)| ≤η)
    (hv: ∀ C∈d.bH r, |v C| ≤ if C∈A then H else 0) :
    |(∑ x,p x*f x)-(∑ x,a x*f x)| ≤
      2*η+H*(∑ C∈A, |(∑ x∈C,p x)-(∑ x∈C,a x)|) := by
  have hpa: |(∑ x,p x*v (d.bq r x))-(∑ x,a x*v (d.bq r x))| ≤
      H*(∑ C∈A,|(∑ x∈C,p x)-(∑ x∈C,a x)|) := by
    rw [d.m0,d.m0,← vy]
    calc
      _≤ ∑ C∈d.bH r, |v C*(∑ x∈C,p x)-v C*(∑ x∈C,a x)| := wk _ _
      _≤ ∑ C∈d.bH r,if C∈A then H*|(∑ x∈C,p x)-(∑ x∈C,a x)| else 0:= by
        apply ve
        intro C hC
        rw [← yD,yb]
        simpa only [BS,wS] using vu (hv C hC) (vU _)
      _=_:= by rw [x9,Finset.inter_eq_right.mpr hA,vi]
  have ai:= iH p f (fun x=> v (d.bq r x)) hp hp1 η hf
  have aj:= iH a f (fun x=> v (d.bq r x)) ha ha1 η hf
  have hh:= abs_add_three ((∑ x,p x*f x)-(∑ x,p x*v (d.bq r x)))
    ((∑ x,p x*v (d.bq r x))-(∑ x,a x*v (d.bq r x)))
    ((∑ x,a x*v (d.bq r x))-(∑ x,a x*f x))
  rw [xV (∑ x,a x*v (d.bq r x))] at hh
  convert Ad hh (by linarith:_≤2*η+H*(∑ C∈A, |(∑ x∈C,p x)-(∑ x∈C,a x)|)) using 1
  congr 1
  ring
lemma mj (B C:u0 P) (hB:B.Nonempty) :
    af B Cᶜ=1-af B C:= by
  rw [← cn,← cn,← bY B hB]
  have hh:= zA C (aB B)
  linarith
variable {I:Type u3} [vd I]
def b9 (w:I → vb) (B:I → u0 P) (C:u0 P) :vb:=
  ∑ i,w i*|af (B i) C-af uZ C|
lemma l6 (w:I → vb) (B:I → u0 P) (hB: ∀ i,(B i).Nonempty)
    (hn:0<uY P) (C:u0 P) :
    b9 w B Cᶜ=b9 w B C:= by
  unfold b9
  apply vc wF
  intro i _
  rw [mj _ _ (hB i),mj _ _ (wo.mpr (wh.mp hn)),
    sub_sub_sub_cancel_left,xV]
lemma l7 (w:I → vb) (B:I → u0 P) (M:vb)
    (hw: ∀ i,0≤w i) (hW: ∑ i,w i≤1)
    (hdom: ∀ x,(∑ i,w i*aB (B i) x) ≤M*aB uZ x) (C:u0 P) :
    b9 w B C≤ (M+1)*af uZ C:= by
  have hmean:= ie w B C M hdom
  calc
    _≤ ∑ i,w i*(af (B i) C+af uZ C) := by
      apply ve
      intro i _
      exact va (abs_sub_le_iff.mpr ⟨by linarith [bf (uZ:u0 P) C],by linarith [bf (B i) C]⟩) (hw i)
    _= (∑ i,w i*af (B i) C)+(∑ i,w i)*af uZ C:= by simp [wB,vg,vz]
    _≤ (M+1)*af uZ C:= by nlinarith [vu hW (bf (uZ:u0 P) C)]
lemma l8 (w:I → vb) (B:I → u0 P) (M T δ:vb)
    (hw: ∀ i,0≤w i) (hW: ∑ i,w i≤1) (hM:0≤M) (hT:0≤T) (hδ:0<δ)
    (hdom: ∀ x,(∑ i,w i*aB (B i) x) ≤M*aB uZ x)
    (C:u0 P) :
    b9 w B C≤ar w B T C/δ+δ+(M+1)*T/uY P:= by
  by_cases hC:T<(C.card:vb)
  · have hy (t:vb) : |t| ≤t^2/δ+δ:= by
      have hh: |t| *δ≤t^2+δ*δ:= by nlinarith [yw (|t| -δ),CE t]
      calc
        |t| = (|t| *δ)/δ:= by field_simp
        _≤ (t^2+δ*δ)/δ:= vV hh hδ.le
        _=_:= by field_simp
    have hh:b9 w B C≤ar w B T C/δ+δ:= by
      rw [ar,wH hC]
      calc
        _≤ ∑ i,w i*((af (B i) C-af uZ C)^2/δ+δ) :=
          ve (fun i _=> va (hy _) (hw i))
        _= (∑ i,w i*(af (B i) C-af uZ C)^2)/δ+(∑ i,w i)*δ:= by
          simp only [wB,← As,vg,← w2,← vz]
        _≤_:= by nlinarith [vu hW hδ.le]
    exact hh.trans (wy (by positivity))
  · have hh:= l7 w B M hw hW hdom C
    have hc:af (uZ:u0 P) C≤T/uY P:= by
      simp only [af,v7,vK]
      exact vV (w7 hC) (by positivity)
    have hv:= bz w B T hw C
    have hm:= va hc (show 0≤M+1 by linarith)
    rw [← As] at hm
    linarith [wZ hv hδ.le]
end WeakPinned.aF
end
end
section
section
open Filter MeasureTheory
namespace WeakPinned.az.ap
variable {P:Type u4} [vd P] [vh P]
variable (d:ap P)
def dl (C:u0 P) :u0 P:= if uY P<2*C.card then Cᶜ else C
lemma po (r:vb) (f:u0 P → vb) :
    (∑ C∈d.bH r,f (dl C))=d.cz f r:= by
  classical
  simp only [cz,ex,AY,A0,AZ,
    wr,dl]
  simp_rw [apply_ite f]
  rw [Finset.sum_ite]
  change (∑ C∈(d.bH r).filter (fun C=> uY P<2*C.card),f Cᶜ)+
    (∑ C∈(d.bH r).filter (fun C=> ¬uY P<2*C.card),f C) =
    (∑ C∈(d.bH r).filter (fun C=> ¬uY P<2*C.card),f C)+
    (∑ C∈(d.bH r).filter (fun C=> uY P<2*C.card),f Cᶜ)
  ring
end WeakPinned.az.ap
namespace WeakPinned.aF
open az aC
variable {P:Type u5} {I:Type u6} [vd P] [vh P] [vd I]
lemma jz (w:I → vb) (B:I → u0 P) (hB: ∀ i,(B i).Nonempty)
    (hn:0<uY P) (C:u0 P) :
    b9 w B (ap.dl C)=b9 w B C:= by
  unfold ap.dl
  split_ifs
  · exact l6 w B hB hn C
  · rfl
lemma jY (d:ap P) (r:vb) (A:u0 (u0 P))
    (N M T δ:vb) (w:I → vb) (B:I → u0 P)
    (hn:0<uY P) (hA:A⊆d.bH r) (hN: (A.card:vb) ≤N)
    (hw: ∀ i,0≤w i) (hW: ∑ i,w i≤1) (hB: ∀ i,(B i).Nonempty)
    (hM:0≤M) (hT:0≤T) (hδ:0<δ)
    (hdom: ∀ x,(∑ i,w i*aB (B i) x) ≤M*aB uZ x) :
    (∑ C∈A,b9 w B C) ≤
      d.cz (ar w B T) r/δ+N*(δ+(M+1)*T/uY P) := by
  have hv (C) :0≤ar w B T C:= bz w B T hw C
  calc
    _= ∑ C∈A,b9 w B (ap.dl C) := by
      simp_rw [jz w B hB hn]
    _≤ ∑ C∈A,(ar w B T (ap.dl C)/δ+(δ+(M+1)*T/uY P)) := by
      apply ve
      intro C _
      simpa only [add_assoc] using l8 w B M T δ hw hW hM hT hδ hdom (ap.dl C)
    _= (∑ C∈A,ar w B T (ap.dl C))/δ+
        (A.card:vb)*(δ+(M+1)*T/uY P) := by
      simp [vg,w2]
      ring
    _≤ (∑ C∈d.bH r,ar w B T (ap.dl C))/δ+
        N*(δ+(M+1)*T/uY P) := by
      apply xo
      · exact vV (wA hA (fun C _ _=> hv _)) hδ.le
      · apply vu hN
        positivity
    _=_:= by rw [d.po]
def bd (w:I → vb) (B:I → u0 P) (f:P → vb) :vb:=
  ∑ i,w i*|(∑ x,aB (B i) x*f x)-(∑ x,aB uZ x*f x)|
lemma oE (w:I → vb) (B:I → u0 P) (f:P → vb) (hw: ∀ i,0≤w i) :
    0≤bd w B f:= vp (fun i _=> vk (hw i) (vU _))
lemma iN (d:ap P) (r:vb) (A:u0 (u0 P))
    (N M T δ η H:vb) (w:I → vb) (B:I → u0 P)
    (hn:0<uY P) (hA:A⊆d.bH r) (hN: (A.card:vb) ≤N)
    (hw: ∀ i,0≤w i) (hW: ∑ i,w i≤1) (hB: ∀ i,(B i).Nonempty)
    (hM:0≤M) (hT:0≤T) (hδ:0<δ) (hη:0≤η) (hH:0≤H)
    (hdom: ∀ x,(∑ i,w i*aB (B i) x) ≤M*aB uZ x)
    (f:P → vb) (v:u0 P → vb)
    (hf: ∀ x,|f x-v (d.bq r x)| ≤η)
    (hv: ∀ C∈d.bH r,|v C| ≤ if C∈A then H else 0) :
    bd w B f≤2*η+H*(d.cz (ar w B T) r/δ+
      N*(δ+(M+1)*T/uY P)) := by
  have hp (S:u0 P) (x:P) :0≤aB S x:= by unfold aB; split_ifs <;> positivity
  have hh (i:I) := mX d r (aB (B i)) (aB uZ) f
    (hp _) (hp _) (bY _ (hB i))
    (bY _ (wo.mpr (wh.mp hn))) A hA v η H hf hv
  simp only [cn] at hh
  have hmean:= jY d r A N M T δ w B hn hA hN hw hW hB hM hT hδ hdom
  calc
    _≤ ∑ i,w i*(2*η+H*(∑ C∈A,|af (B i) C-af uZ C|)) :=
      ve (fun i _=> va (hh i) (hw i))
    _= (∑ i,w i)*(2*η)+H*(∑ C∈A,b9 w B C) := by
      simp only [wB,vg,← vz]
      congr 1
      simp only [b9,vi]
      rw [vC]
      apply vc wF
      intro C _
      apply vc wF
      intro i _
      ring
    _≤_:= xo (by simpa only [wM] using vu hW (show 0≤2*η by positivity))
      (va hmean hH)
end WeakPinned.aF
end
end
section
section
open Filter MeasureTheory
namespace WeakPinned.aF
open az
variable {P:Type u7} [vd P] [vh P]
lemma rn (d:ap P) (u:P → ℂ) (ω:a6.a8) (r m:vb) (b:ℂ)
    (hn:0<uY P)
    (hshare: ∀ x y,d.cr r x y ↔ a6.d9 ω r (u x)=a6.d9 ω r (u y))
    (R L η H ε:vb) (M:ℕ) (hR:0≤R) (hL:0<L)
    (hside:L≤a6.mg ω r m) (hupper:a6.mg ω r m≤ε)
    (hM:2*R/L+1≤M)
    (f:ℂ → vb) (hbound: ∀ z,|f z|≤H)
    (hcont: ∀ z w,‖z-w‖<2*ε → |f z-f w|≤η)
    (hout: ∀ z,R<‖z‖ → |f z|≤η) :
    ∃ A:u0 (u0 P), ∃ v:u0 P → vb,
      A⊆d.bH r ∧ A.card≤(2*M+1)^2 ∧
      (∀ x,|f ((vB m:ℂ)*u x+b)-v (d.bq r x)|≤η) ∧
      (∀ C∈d.bH r,|v C|≤ if C∈A then H else 0) := by
  classical
  let:Nonempty P:= wh.mp hn
  let D:u0 P:= uZ.filter (fun x=> ‖(vB m:ℂ)*u x+b‖≤R)
  let A:= D.image (d.bq r)
  let rep (C:u0 P) :P:= if h:C∈A then (vJ.mp h).choose else Classical.arbitrary P
  have hr (C:u0 P) (hC:C∈A) :rep C∈D ∧ d.bq r (rep C)=C:= by
    simpa only [rep,dif_pos hC] using (vJ.mp hC).choose_spec
  have ud:A⊆d.bH r:= Finset.image_subset_image (B6 _ _)
  have hcount:A.card≤(2*M+1)^2:= by
    apply Ad (Finset.card_le_card_of_injOn (fun C=> a6.d9 ω r (u (rep C)))
      (t:=D.image (fun x=> a6.d9 ω r (u x))) ?_ ?_)
    · apply a6.oP D u ω r m b R L M hR hL hside hM
      intro x hx
      exact (vm.mp hx).2
    · intro C hC
      exact vJ.mpr ⟨rep C,(hr C hC).1,wF⟩
    · intro C hC E hE he
      rw [← (hr C hC).2,← (hr E hE).2]
      exact d.ed ((hshare _ _).mpr he)
  let v (C:u0 P) := if C∈A then f ((vB m:ℂ)*u (rep C)+b) else 0
  refine ⟨A,v,ud,hcount,?_,?_⟩
  · intro x
    by_cases hx:d.bq r x∈A
    · simp only [v,wH hx]
      apply hcont
      have he:d.cr r x (rep (d.bq r x)) := by
        rw [← d.cl]
        have hmem:= d.c0 r (rep (d.bq r x))
        rwa [(hr _ hx).2] at hmem
      have hd:= a6.rr (m:=m) ((hshare _ _).mp he)
      have heq: ((vB m:ℂ)*u x+b)-((vB m:ℂ)*u (rep (d.bq r x))+b)=
          (vB m:ℂ)*u x-(vB m:ℂ)*u (rep (d.bq r x)) := by ring
      rw [heq]
      exact hd.trans_le (by linarith)
    · simp only [v,wW hx,y1]
      apply hout
      by_contra hh
      have hxD:x∈D:= vm.mpr ⟨vG x,w7 hh⟩
      exact hx (vJ.mpr ⟨x,hxD,wF⟩)
  · intro C _
    by_cases hC:C∈A
    · simpa only [v,wH hC] using hbound ((vB m:ℂ)*u (rep C)+b)
    · simp only [v,wW hC,x3,Al]
end WeakPinned.aF
end
end
section
section
open Filter MeasureTheory
namespace WeakPinned.aF
lemma pN (g:vb → vb) (hg:vA g) (hg0: ∀ r,0≤g r)
    (t D a b:vb) (hb:0≤b) (h: ∀ r∈xU t (t+1),D≤a+b*g r) :
    D≤a+b*(∫ r,g r) := by
  have hi (c:vb) :yh (fun _:vb=> c) (xU t (t+1)) :=
    xI isCompact_Icc.measure_lt_top.ne
  have hv: (AP (xU t (t+1))).toReal=1:= by simp [zW]
  have hc (c:vb) : (∫ r in xU t (t+1),c)=c:= by
    rw [xu]
    simp only [A8,Measure.restrict_apply_univ,hv,Af]
  have hh:= setIntegral_mono_on (hi D) ((hi a).add (hg.integrableOn.const_mul b)) yP h
  simp only [wG] at hh
  rw [v1 (hi a) (hg.integrableOn.const_mul b),hc D,hc a,vH] at hh
  exact hh.trans (xo xP (va
    (setIntegral_le_integral hg (ae_of_all _ hg0)) hb))
end WeakPinned.aF
namespace WeakPinned.a6
lemma p5 (ω:a8) (m ε r:vb) (hε:0<ε)
    (hr:r∈xU (m-vj ε) (m-vj ε+1)) :
    ε/(2*vB 1) ≤ mg ω r m ∧ mg ω r m≤ε:= by
  have he:vB (vj ε-1)/2=ε/(2*vB 1) := by
    rw [BM,yu hε]
    ring
  constructor
  · rw [← he]
    exact (vV (zV.mpr (by linarith [hr.2])) (by norm_num)).trans
      (qr ω r m).1.le
  · exact (qr ω r m).2.trans (by rw [← yu hε]; exact zV.mpr (by linarith [hr.1]))
end WeakPinned.a6
end
end
section
section
open Filter MeasureTheory
namespace WeakPinned.aF
open az aC bA NumberField
variable {P:Type u8} {I:Type u9} [vd P] [vh P] [vd I]
lemma mC (d:ap P) (u:P → ℂ) (ω:a6.a8) (m:vb) (b:ℂ)
    (hn:2≤uY P)
    (hshare: ∀ r x y,d.cr r x y ↔ a6.d9 ω r (u x)=a6.d9 ω r (u y))
    (R ε η H M T δ:vb) (N:ℕ) (hR:0≤R) (hε:0<ε)
    (hN:2*R/(ε/(2*vB 1))+1≤N)
    (hη:0≤η) (hH:0≤H) (hM:0≤M) (hT:1≤T) (hδ:0<δ)
    (w:I → vb) (B:I → u0 P)
    (hw: ∀ i,0≤w i) (hW: ∑ i,w i≤1) (hB: ∀ i,2≤ (B i).card)
    (hdom: ∀ x, (∑ i,w i*aB (B i) x)≤M*aB uZ x)
    (f:ℂ → vb) (hbound: ∀ z,|f z|≤H)
    (hcont: ∀ z z',‖z-z'‖<2*ε → |f z-f z'|≤η)
    (hout: ∀ z,R<‖z‖ → |f z|≤η) :
    bd w B (fun x=> f ((vB m:ℂ)*u x+b)) ≤
      2*η+H*(aa d.av (ar w B T)/δ+
        ((2*N+1)^2:ℕ)*(δ+(M+1)*T/uY P)) := by
  have hq (C) :0≤ar w B T C:= bz w B T hw C
  have hi:= d.ea hn _ (eF w B T hT hB)
  have hsum (r) :0≤d.cz (ar w B T) r:= by
    rw [d.fd]
    exact vp (fun C _=> vk (d.iI r C) (hq C))
  let a:= 2*η+H*((((2*N+1)^2:ℕ):vb)*(δ+(M+1)*T/uY P))
  have hh:= pN _ hi hsum (m-vj ε)
    (bd w B (fun x=> f ((vB m:ℂ)*u x+b))) a (H/δ) (by positivity) ?_
  · rw [d.dr hn _ (eF w B T hT hB)] at hh
    convert hh using 1; simp only [a,aa]; ring
  · intro r hr
    have hs:= a6.p5 ω m ε r hε hr
    obtain ⟨A,v,hA,ud,hf,hv⟩ := rn d u ω r m b (by omega) (hshare r)
      R (ε/(2*vB 1)) η H ε N hR (by positivity) hs.1 hs.2 hN f hbound hcont hout
    have h:= iN d r A (((2*N+1)^2:ℕ):vb) M T δ η H w B
      (by omega) hA (by exact_mod_cast ud) hw hW
      (fun i=> wa.mp (by have:= hB i; omega)) hM (by linarith) hδ hη hH hdom _ v hf hv
    convert h using 1; simp only [a]; ring
variable {K:Type u10} [xF K] [vD K]
omit [vD K] in
lemma qw (ab ad:P → K) (ai:vf ab) (aj:vf ad)
    (v:vx K) (m:vb) (b:ℂ) (hn:2≤uY P)
    (R ε η H M T δ:vb) (N:ℕ) (hR:0≤R) (hε:0<ε)
    (hN:2*R/(ε/(2*vB 1))+1≤N)
    (hη:0≤η) (hH:0≤H) (hM:0≤M) (hT:1≤T) (hδ:0<δ)
    (w:I → vb) (B:I → u0 P)
    (hw: ∀ i,0≤w i) (hW: ∑ i,w i≤1) (hB: ∀ i,2≤ (B i).card)
    (hdom: ∀ x, (∑ i,w i*aB (B i) x)≤M*aB uZ x)
    (f:ℂ → vb) (hbound: ∀ z,|f z|≤H)
    (hcont: ∀ z z',‖z-z'‖<2*ε → |f z-f z'|≤η)
    (hout: ∀ z,R<‖z‖ → |f z|≤η) :
    bd w B (fun x=> f ((vB m:ℂ)*v.embedding (ab x)+b)) ≤
      2*η+H*(ca ab ad (bv (ar w B T)) v/δ+
        ((2*N+1)^2:ℕ)*(δ+(M+1)*T/uY P)) := by
  let D:= bd w B (fun x=> f ((vB m:ℂ)*v.embedding (ab x)+b))
  let a:= 2*η+H*((((2*N+1)^2:ℕ):vb)*(δ+(M+1)*T/uY P))
  let q:= ar w B T
  have hq (C) :0≤q C:= bz w B T hw C
  have hi:= co ab ad ai aj hn q v
  have hh: ∀ᵐ ω ∂ a6.aN,D≤a+(H/δ)*bv q (bu ab v ω) (bu ad v ω) := by
    filter_upwards [rQ ab ai v] with ω hω
    have hh:= mC (bu ab v ω) (fun x=> v.embedding (ab x)) ω m b hn hω
      R ε η H M T δ N hR hε hN hη hH hM hT hδ w B hw hW hB hdom f hbound hcont hout
    have hmass:aa (bu ab v ω).av q≤bv q (bu ab v ω) (bu ad v ω) := by
      apply wy
      exact vp (fun C _=> vk ((bu ad v ω).bp C) (hq C))
    have he:2*η+H*(aa (bu ab v ω).av q/δ+
        ((2*N+1)^2:ℕ)*(δ+(M+1)*T/uY P))=a+(H/δ)*aa (bu ab v ω).av q:= by
      simp only [a]; ring
    rw [show ar w B T=q from wF,he] at hh
    exact hh.trans (xo xP (va hmass (by positivity)))
  have hh':= integral_mono_ae (vM D) ((vM a).add (hi.const_mul (H/δ))) hh
  simp only [wG] at hh'
  rw [v1 (vM a) (hi.const_mul (H/δ)),vH] at hh'
  simp only [xu,yX,Af] at hh'
  calc
    _≤a+(H/δ)*ca ab ad (bv q) v:= hh'
    _=_:= by dsimp only [a,q]; ring
end WeakPinned.aF
end
end
end
-- VarianceRates
section
universe u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11
section
section
open scoped ZeroAtInfty
open Filter MeasureTheory
namespace WeakPinned.aF
lemma qV (D V A:ℕ → vb) (H M:vb)
    (hD: ∀ n,0≤D n) (hH:0≤H)
    (hV:vo V vw (𝓝 0)) (hA:vo A vw (𝓝 0))
    (h: ∀ η,0<η → ∃ N:vb,0≤N ∧ ∀ δ,0<δ →
      ∀ n,D n≤2*η+H*(V n/δ+N*(δ+(M+1)*A n))) :
    vo D vw (𝓝 0) := by
  apply BC.mpr
  constructor
  · intro a ha
    exact vr (fun n=> ha.trans_le (hD n))
  · intro b hb
    obtain ⟨N,hN,h⟩ := h (b/8) (by positivity)
    let δ:= b/(4*(H*N+1))
    have hδ:0<δ:= by dsimp [δ]; positivity
    have he: (H*N+1)*δ=b/4:= by dsimp [δ]; field_simp
    have uW:H*N*δ≤b/4:= by nlinarith
    have hlt:2*(b/8)+H*(0/δ+N*(δ+(M+1)*0))<b:= by simp only [zero_div,v9,wQ]; nlinarith
    have ht:= (vY.add ((hV.div_const δ).add
      ((vY.add (hA.const_mul (M+1))).const_mul N) |>.const_mul H)).eventually
      (xp hlt)
    exact ht.mono (fun n hn=> (h δ hδ n).trans_lt hn)
lemma ql (f:C₀(ℂ,vb)) (η:vb) (hη:0<η) :
    ∃ R:vb,0≤R ∧ ∀ z,R<‖z‖ → |f z|≤η:= by
  have hf:= (Metric.tendsto_nhds.mp (zero_at_infty f) η hη)
  obtain ⟨K,hK,hsub⟩ := mem_cocompact.mp hf
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0:ℂ)
  refine ⟨y0 R 0,xs _ _,?_⟩
  intro z hz
  have hzK:z∉K:= by
    intro hzK
    have hh:= B2.mp (hR hzK)
    simp only [dist_zero_right] at hh
    exact (not_le_of_gt (lt_of_le_of_lt (xG _ _) hz)) hh
  simpa only [yt,y1] using (show AO (f z) 0<η from hsub hzK).le
lemma nL (f:C₀(ℂ,vb)) (η:vb) (hη:0<η) :
    ∃ ε:vb,0<ε ∧ ∀ z w,‖z-w‖<2*ε → |f z-f w|≤η:= by
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp (ZeroAtInftyContinuousMap.uniformContinuous f) η hη
  refine ⟨δ/2,by positivity,?_⟩
  intro z w hzw
  have hh:= hd (show AO z w<δ by rw [BR]; linarith)
  exact (by simpa only [yt] using hh.le)
local instance:vt ag:= zX ag
local instance:wg ag:= ⟨wF⟩
def rK (f:C(ag,vb)) :C₀(ℂ,vb) where
  toFun:= fun z=> f (z:ag)-f w5
  continuous_toFun:= (f.continuous.comp BF).sub zL
  zero_at_infty':= by
    have hco:vo ((↑) :ℂ → ag) (cocompact ℂ) (𝓝 w5) :=
      OnePoint.tendsto_coe_infty.mono_left cocompact_le_coclosedCompact
    simpa using ((f.continuous.tendsto w5).comp hco).sub_const (f w5)
lemma qa (f:C(ag,vb)) (z:ℂ) : |rK f z|≤2*‖f‖ := by
  have ai:= f.norm_coe_le_norm (z:ag)
  have aj:= f.norm_coe_le_norm w5
  change |f (z:ag)-f w5|≤2*‖f‖
  simpa only [vF,two_mul] using
    (norm_sub_le (f (z:ag)) (f w5)).trans (xo ai aj)
end WeakPinned.aF
end
end
section
section
open scoped ZeroAtInfty
open Filter MeasureTheory
namespace WeakPinned.aF
open az aC bA NumberField
variable {P:Type u1} {I:Type u2} [vd P] [vh P] [vd I]
lemma mh (w:I → vb) (B:I → u0 P) (f:P → vb) (c:vb)
    (hn:0<uY P) (hB: ∀ i,(B i).Nonempty) :
    bd w B (fun x=> f x-c)=bd w B f:= by
  have hh (S:u0 P) (hS:S.Nonempty) :
      (∑ x,aB S x*(f x-c))=(∑ x,aB S x*f x)-c:= by
    simp_rw [yD]
    rw [vy,← vz,bY S hS,wM]
  unfold bd
  simp_rw [hh _ (hB _),hh uZ (wo.mpr (wh.mp hn))]
  simp only [zE]
variable {V:ℕ → Type u3} {J:ℕ → Type u4} {K:ℕ → Type u5}
  [∀ n,vd (V n)] [∀ n,vh (V n)] [∀ n,vd (J n)]
  [∀ n,xF (K n)] [∀ n,vD (K n)]
omit [∀ (n:ℕ),vD (K n)] in
lemma oJ (ab ad: ∀ n,V n → K n)
    (ai: ∀ n,vf (ab n)) (aj: ∀ n,vf (ad n))
    (v: ∀ n,vx (K n)) (m:ℕ → vb) (b:ℕ → ℂ)
    (w: ∀ n,J n → vb) (B: ∀ n,J n → u0 (V n)) (T:ℕ → vb) (M H:vb)
    (hn: ∀ n,2≤uY (V n)) (hT: ∀ n,1≤T n) (hM:0≤M) (hH:0≤H)
    (hw: ∀ n i,0≤w n i) (hW: ∀ n,∑ i,w n i≤1) (hB: ∀ n i,2≤ (B n i).card)
    (hdom: ∀ n x,(∑ i,w n i*aB (B n i) x)≤M*aB uZ x)
    (hvar:vo (fun n=> ca (ab n) (ad n) (bv (ar (w n) (B n) (T n))) (v n)) vw (𝓝 0))
    (hsmall:vo (fun n=> T n/uY (V n)) vw (𝓝 0))
    (f:C₀(ℂ,vb)) (hbound: ∀ z,|f z|≤H) :
    vo (fun n=> bd (w n) (B n)
      (fun x=> f ((vB (m n):ℂ)*(v n).embedding (ab n x)+b n))) vw (𝓝 0) := by
  apply qV _ _ _ H M (fun n=> oE _ _ _ (hw n)) hH hvar hsmall
  intro η hη
  obtain ⟨R,hR,hout⟩ := ql f η hη
  obtain ⟨ε,hε,hcont⟩ := nL f η hη
  obtain ⟨N,hN⟩ := exists_nat_ge (2*R/(ε/(2*vB 1))+1)
  refine ⟨((2*N+1)^2:ℕ),by positivity,?_⟩
  intro δ hδ n
  have hh:= qw (ab n) (ad n) (ai n) (aj n) (v n) (m n) (b n) (hn n)
    R ε η H M (T n) δ N hR hε hN hη.le hH hM (hT n) hδ
    (w n) (B n) (hw n) (hW n) (hB n) (hdom n) f hbound hcont hout
  convert hh using 1
  ring
local instance:vt ag:= zX ag
local instance:wg ag:= ⟨wF⟩
omit [∀ (n:ℕ),vD (K n)] in
lemma eR (ab ad: ∀ n,V n → K n)
    (ai: ∀ n,vf (ab n)) (aj: ∀ n,vf (ad n))
    (v: ∀ n,vx (K n)) (m:ℕ → vb) (b:ℕ → ℂ)
    (w: ∀ n,J n → vb) (B: ∀ n,J n → u0 (V n)) (T:ℕ → vb) (M:vb)
    (hn: ∀ n,2≤uY (V n)) (hT: ∀ n,1≤T n) (hM:0≤M)
    (hw: ∀ n i,0≤w n i) (hW: ∀ n,∑ i,w n i≤1) (hB: ∀ n i,2≤ (B n i).card)
    (hdom: ∀ n x,(∑ i,w n i*aB (B n i) x)≤M*aB uZ x)
    (hvar:vo (fun n=> ca (ab n) (ad n) (bv (ar (w n) (B n) (T n))) (v n)) vw (𝓝 0))
    (hsmall:vo (fun n=> T n/uY (V n)) vw (𝓝 0))
    (f:C(ag,vb)) :
    vo (fun n=> bd (w n) (B n)
      (fun x=> f (((vB (m n):ℂ)*(v n).embedding (ab n x)+b n):ag))) vw (𝓝 0) := by
  have ht:= oJ ab ad ai aj v m b w B T M (2*‖f‖) hn hT hM (by positivity)
    hw hW hB hdom hvar hsmall (rK f) (qa f)
  convert ht using 1
  funext n
  symm
  apply mh _ _ _ _ (by have:= hn n; omega)
  intro i
  exact wa.mp (by have:= hB n i; omega)
end WeakPinned.aF
end
end
section
section
open MeasureTheory Filter
namespace WeakPinned.aF
open aC
variable {V:Type u6} {I:Type u7} [vd V] [vh V] [vd I]
variable (G:ct.Fibers V I)
omit [vd I] in
lemma lh (T H:vb) (hT:0<T) (hn:2≤uY V)
    (f:V → vb) (hf: ∀ x,|f x|≤H) :
    (∑ y,G.aH y*|(∑ x,G.a3 y x*f x)-∑ x,aB uZ x*f x|)≤
      bd (G.aJ T) (G.aL T) f+2*H*G.bW T:= by
  have hA: |∑ x,aB (uZ:u0 V) x*f x|≤H:=
    fF _ _ _ (ct.Fibers.eD _) (bY _
      (wo.mpr (wh.mp (by omega)))) hf
  unfold bd ct.Fibers.bW
  rw [vi,← vg]
  apply ve
  intro y _
  by_cases hy:T≤((G.cq y).card:vb)
  · have hne: (G.cq y).Nonempty:= wa.mp (by exact_mod_cast hT.trans_le hy)
    simp only [ct.Fibers.aJ,ct.Fibers.aL,ct.Fibers.a3,
      wH hy,wH hne,BX hy,yg,v9,wQ]
    exact xP
  · have hbound: |(∑ x,G.a3 y x*f x)-∑ x,aB uZ x*f x|≤2*H:= by
      have hh:= fF _ _ _ (G.d6 y) (G.eP hn y) hf
      exact (BQ _ _).trans (by linarith)
    simp only [ct.Fibers.aJ,wW hy,wn hy,xc,wS,xX]
    nlinarith [va hbound (G.cp y)]
lemma nm (T H C:vb) (hT:0<T) (hn:2≤uY V)
    (f g:V → vb) (hf: ∀ x,|f x|≤H) (hg: ∀ y,|g y|≤C) :
    |(∑ e,G.ak e*∑ y,aB (G.ah e) y*(f (G.aw e)*g y))-
      (∑ x,aB uZ x*f x)*(∑ y,G.aH y*g y)|≤
      C*(bd (G.aJ T) (G.aL T) f+2*H*G.bW T) := by
  have hC:0≤C:= (vU (g (Classical.choice (wh.mp (by omega))))).trans (hg _)
  rw [← G.j8 (fun x y=> f x*g y)]
  have he: (∑ y,G.aH y*∑ x,G.a3 y x*(f x*g y))-
      (∑ x,aB uZ x*f x)*(∑ y,G.aH y*g y)=
      ∑ y,G.aH y*((∑ x,G.a3 y x*f x)-∑ x,aB uZ x*f x)*g y:= by
    simp only [vi,vz,← vy]
    apply vc wF
    intro y _
    apply vc wF
    intro x _
    ring
  rw [he]
  calc
    _≤ ∑ y,|G.aH y*((∑ x,G.a3 y x*f x)-∑ x,aB uZ x*f x)*g y| :=
      wk _ _
    _≤C*(∑ y,G.aH y*|(∑ x,G.a3 y x*f x)-∑ x,aB uZ x*f x|) := by
      rw [vi]
      apply ve
      intro y _
      rw [yb,yb,vS (G.cp y)]
      nlinarith [va (hg y) (vk (G.cp y) (vU ((∑ x,G.a3 y x*f x)-∑ x,aB uZ x*f x)))]
    _≤_:= va (lh G T H hT hn f hf) hC
end WeakPinned.aF
end
end
section
section
open MeasureTheory Filter
open scoped BoundedContinuousFunction
namespace WeakPinned.aF
open aC
local instance:vt ag:= zX ag
local instance:wg ag:= ⟨wF⟩
local instance:v0 (dy ag) := wf
local instance:v0 ((ag × ag) × (ag × ag)) := wf
local instance:v0 (bK ag) := AA
variable {V:Type u8} {I:Type u9} [vd V] [vh V] [vd I]
variable (G:ct.Fibers V I)
omit G [vd I] in
lemma fC (U:V → ag) (f:ag → vb) :
    (∫ z,f z ∂ bQ U)=∑ x,aB uZ x*f (U x) := by
  rw [bQ,dM _ _ (fun _=> inv_nonneg.mpr (wb _))]
  simp only [aB,vG,xc,vK,BY]
lemma d8 (bl bt:V → ag) (hG:0<G.aD)
    (hB: ∀ e,(G.ah e).Nonempty) (f:dy ag → vb) :
    (∫ q,f q ∂ (ba G bl bt hG hB:vs (dy ag)))=
      ∑ e,G.ak e*∑ y,aB (G.ah e) y*f (f7 G.aw bl bt (e,y)) := by
  change (∫ q,f q ∂ a5 _ _)=_
  rw [dM _ _ (ga G)]
  simp only [ci,wc,w1,← vi]
lemma ib (bl bt:V → ag) (hG:0<G.aD)
    (hB: ∀ e,(G.ah e).Nonempty) (f:bK ag → vb) :
    (∫ r,f r ∂ (bj G bl bt hG hB:vs (bK ag)))=
      ∑ r,b8 G.ak (fun e=> aB (G.ah e)) r*f (ey G.aw bl bt r) := by
  change (∫ r,f r ∂ a5 (b8 G.ak (fun e=> aB (G.ah e))) (ey G.aw bl bt))=_
  exact dM _ _ (fr G) f
lemma ni (bl bt:V → ag) (hG:0<G.aD)
    (hB: ∀ e,(G.ah e).Nonempty) (hn:2≤uY V)
    (π:ag × ag → ag) (f:dy ag → vb) (g h:ag → vb) (C q5 rP:vb)
    (hC:0≤C) (hf: ∀ q,|f q|≤C) (hg: ∀ z,|g z|≤q5) (hh: ∀ z,|h z|≤rP) :
    |(∫ r,f r.1*g (π r.2.1)*h (π r.2.2) ∂ (bj G bl bt hG hB:vs (bK ag)))-
      (∫ q,f q ∂ (ba G bl bt hG hB:vs (dy ag)))*
        (∫ z,g z ∂ bQ (fun x=> π (bl x,bt x)))*(∫ z,h z ∂ bQ (fun x=> π (bl x,bt x)))|≤
      C*(rP*bd G.ak G.ah (fun x=> g (π (bl x,bt x)))+
        q5*bd G.ak G.ah (fun x=> h (π (bl x,bt x)))) := by
  rw [ib,d8,fC,fC]
  have hA: |∑ x,aB (uZ:u0 V) x*g (π (bl x,bt x))|≤q5:= by
    exact fF _ _ _ (ct.Fibers.eD _) (bY _
      (wo.mpr (wh.mp (by omega)))) (fun x=> hg _)
  have hb:= kI G.ak (fun e=> aB (G.ah e))
    (fun e y=> f (f7 G.aw bl bt (e,y))) (fun x=> g (π (bl x,bt x))) (fun x=> h (π (bl x,bt x)))
    (∑ x,aB uZ x*g (π (bl x,bt x))) (∑ x,aB uZ x*h (π (bl x,bt x)))
    C q5 rP G.aX (fun e=> ct.Fibers.eD _) (fun e=> bY _ (hB e))
    hC (fun e y=> hf _) (fun x=> hh _) hA
  simpa only [ey,bd,ci,wc,w1,← vi] using hb
lemma qE (bl bt:V → ag) (hG:0<G.aD)
    (hB: ∀ e,(G.ah e).Nonempty) (g:ag × ag → vb) :
    (∫ q,g q.2.2 ∂ (ba G bl bt hG hB:vs (dy ag)))=
      ∑ y,G.aH y*g (bl y,bt y) := by
  rw [d8]
  simp only [f7,vi,← w1]
  rw [vC]
  apply vc wF
  intro y _
  rw [← vz,G.i5,G.gp]
lemma kz (bl bt:V → ag) (hG:0<G.aD)
    (hB: ∀ e,(G.ah e).Nonempty) (hn:2≤uY V) (T H C:vb) (hT:0<T)
    (f:ag → vb) (g:ag × ag → vb) (hf: ∀ z,|f z|≤H) (hg: ∀ z,|g z|≤C) :
    |(∫ q,f q.1*g q.2.2 ∂ (ba G bl bt hG hB:vs (dy ag)))-
      (∫ z,f z ∂ bQ bl)*(∫ q,g q.2.2 ∂ (ba G bl bt hG hB:vs (dy ag)))|≤
      C*(bd (G.aJ T) (G.aL T) (fun x=> f (bl x))+2*H*G.bW T) := by
  rw [qE,d8,fC]
  exact nm G T H C hT hn (fun x=> f (bl x)) (fun x=> g (bl x,bt x))
    (fun x=> hf _) (fun x=> hg _)
end WeakPinned.aF
end
end
section
section
open MeasureTheory Filter
open scoped BoundedContinuousFunction
namespace WeakPinned.aF
local instance:vt ag:= zX ag
local instance:wg ag:= ⟨wF⟩
variable {V:ℕ → Type u10} {I:ℕ → Type u11} [∀ n,vd (V n)] [∀ n,vh (V n)] [∀ n,vd (I n)]
variable (G: ∀ n,ct.Fibers (V n) (I n)) (bl bt: ∀ n,V n → ag)
  (hG: ∀ n,0<(G n).aD) (hB: ∀ n e,((G n).ah e).Nonempty)
  (hn: ∀ n,2≤uY (V n))
include hn
lemma n5 (π:ag × ag → ag)
    (hd: ∀ f:C(ag,vb),vo (fun n=> bd (G n).ak (G n).ah
      (fun x=> f (π (bl n x,bt n x)))) vw (𝓝 0))
    (f:dy ag →ᵇ vb) (g h:ag →ᵇ vb) :
    vo (fun n=> (∫ r,f r.1*g (π r.2.1)*h (π r.2.2)
      ∂ (bj (G n) (bl n) (bt n) (hG n) (hB n):vs (bK ag)))-
      (∫ q,f q ∂ (ba (G n) (bl n) (bt n) (hG n) (hB n):vs (dy ag)))*
        (∫ z,g z ∂ bQ (fun x=> π (bl n x,bt n x)))*
        (∫ z,h z ∂ bQ (fun x=> π (bl n x,bt n x)))) vw (𝓝 0) := by
  apply (AB _).mpr
  have ht:= ((hd g.toContinuousMap).const_mul ‖h‖ |>.add
    ((hd h.toContinuousMap).const_mul ‖g‖)).const_mul ‖f‖
  simp only [v9,xX] at ht
  apply zd (fun n=> vU _) (fun n=> ?_) ht
  exact ni (G n) (bl n) (bt n) (hG n) (hB n) (hn n) π f g h
    ‖f‖ ‖g‖ ‖h‖ (Ae _) (fun q=> by simpa only [vF] using f.norm_coe_le_norm q)
    (fun z=> by simpa only [vF] using g.norm_coe_le_norm z)
    (fun z=> by simpa only [vF] using h.norm_coe_le_norm z)
lemma li (T:ℕ → vb) (hT: ∀ n,0<T n)
    (hd: ∀ f:C(ag,vb),vo (fun n=> bd ((G n).aJ (T n))
      ((G n).aL (T n)) (fun x=> f (bl n x))) vw (𝓝 0))
    (ho:vo (fun n=> (G n).bW (T n)) vw (𝓝 0))
    (f:ag →ᵇ vb) (g:ag × ag →ᵇ vb) :
    vo (fun n=> (∫ q,f q.1*g q.2.2 ∂ (ba (G n) (bl n) (bt n) (hG n) (hB n):vs (dy ag)))-
      (∫ z,f z ∂ bQ (bl n))*(∫ q,g q.2.2 ∂ (ba (G n) (bl n) (bt n) (hG n) (hB n):vs (dy ag))))
      vw (𝓝 0) := by
  apply (AB _).mpr
  have ht:= ((hd f.toContinuousMap).add (ho.const_mul (2*‖f‖))).const_mul ‖g‖
  simp only [v9,xX] at ht
  apply zd (fun n=> vU _) (fun n=> ?_) ht
  exact kz (G n) (bl n) (bt n) (hG n) (hB n) (hn n) (T n) ‖f‖ ‖g‖ (hT n) f g
    (fun z=> by simpa only [vF] using f.norm_coe_le_norm z)
    (fun z=> by simpa only [vF] using g.norm_coe_le_norm z)
end WeakPinned.aF
end
end
end
-- ProductLimits
section
universe u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
universe u13 u14
section
section
open MeasureTheory Filter
open scoped BoundedContinuousFunction
namespace WeakPinned.aF
variable {E:Type u1} {X:Type u2} {J:Type u3} [vt E] [vt X]
  [we E] [we X] [wg E] [wg X]
  [wT E] [wT X]
  [ww E] [ww X] [vd J]
omit [wT E] in
lemma oG
    (Rn:ℕ → vl (E × (J → X))) (R:vl (E × (J → X)))
    (Qn:ℕ → vl E) (Q:vl E)
    (αn:ℕ → J → vl X) (β:J → vl X)
    (hR:vo Rn vw (𝓝 R)) (hQ:vo Qn vw (𝓝 Q))
    (hα: ∀ j,vo (fun n=> αn n j) vw (𝓝 (β j)))
    (herr: ∀ (f:E →ᵇ vb) (g:J → X →ᵇ vb),
      vo (fun n=> (∫ p,f p.1*(∏ j,g j (p.2 j)) ∂ (Rn n:vs (E × (J → X))))-
        (∫ e,f e ∂ (Qn n:vs E))*(∏ j,∫ x,g j x ∂ (αn n j:vs X))) vw (𝓝 0)) :
    (R:vs (E × (J → X)))=(Q:vs E).prod (Measure.pi (fun j=> (β j:vs X))) := by
  apply Measure.eq_prod_of_integral_mul_prod_boundedContinuousFunction
  intro f g
  let F:E × (J → X) →ᵇ vb:=
    f.compContinuous ⟨xb,xO⟩ *
      ∏ j,(g j).compContinuous ⟨fun p:E × (J → X) => p.2 j,by fun_prop⟩
  have uI:= v6.mp hR F
  have uF:= v6.mp hQ f
  have hβg (j) := v6.mp (hα j) (g j)
  have ht:= uI.sub (uF.mul (tendsto_finsetProd uZ (fun j _=> hβg j)))
  have hF (p:E × (J → X)) :F p=f p.1* ∏ j,g j (p.2 j) := by simp [F]
  simp only [hF] at ht
  have he:= An ht (herr f g)
  rw [integral_fintype_prod_eq_prod]
  exact A7.mp he
end WeakPinned.aF
end
end
section
section
open MeasureTheory Filter
open scoped BoundedContinuousFunction
namespace WeakPinned.aF
lemma kW {X:Type u4} {Y:Type u5} [vt X] [vt Y]
    [we X] [we Y] [wg X] [wg Y]
    [ww X] [ww Y]
    [wT X] [wT Y]
    (Rn:ℕ → vl (X × Y)) (R:vl (X × Y))
    (μn:ℕ → vl X) (μ:vl X)
    (νn:ℕ → vl Y) (ν:vl Y)
    (hR:vo Rn vw (𝓝 R)) (hμ:vo μn vw (𝓝 μ)) (hν:vo νn vw (𝓝 ν))
    (herr: ∀ (f:X →ᵇ vb) (g:Y →ᵇ vb),
      vo (fun n=> (∫ p,f p.1*g p.2 ∂ (Rn n:vs (X × Y)))-
        (∫ x,f x ∂ (μn n:vs X))*(∫ y,g y ∂ (νn n:vs Y))) vw (𝓝 0)) :
    (R:vs (X × Y))=(μ:vs X).prod (ν:vs Y) := by
  apply Measure.eq_prod_of_integral_mul_boundedContinuousFunction
  intro f g
  let F:X × Y →ᵇ vb:= f.compContinuous ⟨xb,xO⟩ *
    g.compContinuous ⟨xN,xh⟩
  have ht:= (v6.mp hR F).sub
    ((v6.mp hμ f).mul
      (v6.mp hν g))
  exact A7.mp (An ht (herr f g))
lemma rC {T:Type u6} {E:Type u7} {X:Type u8} [vt T] [vt E] [vt X]
    (R:vs T) (Q:vs E) (μ:vs X) [Cu Q] [yf μ]
    (e:T → E) (z w:T → X) (he:vq e) (hz:vq z) (hw:vq w)
    (hm:R.map (fun r=> (e r,![z r,w r]))=Q.prod (Measure.pi (fun _:Fin 2=> μ))) :
    R.map (fun r=> (e r,(z r,w r)))=Q.prod (μ.prod μ) := by
  have hp:vq (fun r=> (e r,![z r,w r])) := by
    apply he.prodMk
    apply AK.mpr
    intro j
    fin_cases j
    · exact hz
    · exact hw
  let hme:= MeasurableEquiv.finTwoArrow (α:=X)
  have hm2:vq (yz (id:E → E) hme) := xt.prodMap hme.measurable
  have hh:= wC (fun m:vs (E × (Fin 2 → X)) => m.map (yz id hme)) hm
  rw [yF hm2 hp,← wm _ _ xt hme.measurable,
    Measure.map_id,(measurePreserving_finTwoArrow μ).map_eq] at hh
  exact hh
end WeakPinned.aF
end
end
section
section
open MeasureTheory Filter
open scoped BoundedContinuousFunction
namespace WeakPinned.aF
variable {E:Type u9} {X:Type u10} {T:Type u11} [vt E] [vt X] [vt T]
  [we E] [we X] [we T]
  [wg E] [wg X] [wg T]
  [wT E] [wT X]
  [ww E] [ww X]
lemma jF (Rn:ℕ → vl T) (R:vl T)
    (Qn:ℕ → vl E) (Q:vl E)
    (αn:ℕ → vl X) (β:vl X)
    (e:T → E) (z w:T → X) (he:yE e) (hz:yE z) (hw:yE w)
    (hR:vo Rn vw (𝓝 R)) (hQ:vo Qn vw (𝓝 Q)) (hα:vo αn vw (𝓝 β))
    (herr: ∀ (f:E →ᵇ vb) (g h:X →ᵇ vb),
      vo (fun n=> (∫ r,f (e r)*g (z r)*h (w r) ∂ (Rn n:vs T))-
        (∫ q,f q ∂ (Qn n:vs E))*(∫ x,g x ∂ (αn n:vs X))*
          (∫ x,h x ∂ (αn n:vs X))) vw (𝓝 0)) :
    (R:vs T).map (fun r=> (e r,(z r,w r)))=(Q:vs E).prod ((β:vs X).prod β) := by
  let k:T → E × (Fin 2 → X) := fun r=> (e r,![z r,w r])
  have hk:yE k:= by
    apply he.prodMk
    apply continuous_pi
    intro i
    fin_cases i
    · exact hz
    · exact hw
  have uJ:= wp Rn R hR hk
  have hh:= oG (fun n=> (Rn n).map hk.measurable.aemeasurable)
    (R.map hk.measurable.aemeasurable) Qn Q (fun n _=> αn n) (fun _:Fin 2=> β) uJ hQ (fun _=> hα) ?_
  · exact rC (R:vs T) (Q:vs E) (β:vs X) e z w he.measurable hz.measurable hw.measurable hh
  · intro f g
    have hl:= herr f (g 0) (g 1)
    convert hl using 1
    funext n
    rw [show ((Rn n).map hk.measurable.aemeasurable:vs (E × (Fin 2 → X)))=(Rn n:vs T).map k from wF]
    rw [xl hk.measurable (by fun_prop)]
    simp only [Fin.prod_univ_two,k,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,w1]
end WeakPinned.aF
end
end
section
section
open MeasureTheory Filter
open scoped ENNReal NNReal BoundedContinuousFunction
namespace WeakPinned.aF
variable {X:Type u12} [vt X] [we X] [wg X]
  [vR X]
lemma fV (μ ν:vs X) [yf μ] [yf ν]
    (h: ∀ f:X →ᵇ ℝ≥0,(∫⁻ x,f x ∂ μ)≤∫⁻ x,f x ∂ ν) :μ≤ν:= by
  have hclosed (K:Ca X) (hK:z2 K) :μ K≤ν K:= by
    exact By
      (zB hK μ)
      (zB hK ν)
      (vr (fun n=> h (hK.apprSeq n)))
  apply Measure.le_iff.mpr
  intro s hs
  rw [hs.measure_eq_iSup_isClosed_of_ne_top (x7 μ s)]
  exact iSup_le (fun K=> iSup_le (fun uC=> iSup_le (fun hK=> (hclosed K hK).trans (measure_mono uC))))
lemma qZ (μn νn:ℕ → vl X) (μ ν:vl X)
    (hμ:vo μn vw (𝓝 μ)) (hν:vo νn vw (𝓝 ν)) (c:ℝ≥0)
    (hle: ∀ n,(μn n:vs X)≤(c:ℝ≥0∞) • (νn n:vs X)) :
    (μ:vs X)≤(c:ℝ≥0∞) • (ν:vs X) := by
  have:yf ((c:ℝ≥0∞) • (ν:vs X)) := (ν:vs X).smul_finite Cp
  apply fV
  intro f
  have hμf:= zU.mp hμ f
  have hνf:= zU.mp hν f
  rw [lintegral_smul_measure]
  apply By hμf
    (ENNReal.Tendsto.const_mul hνf (yM Cp))
  filter_upwards [] with n
  simpa only [lintegral_smul_measure,x8] using lintegral_mono' (hle n) (Al (fun x=> (f x:ℝ≥0∞)))
end WeakPinned.aF
end
end
section
section
open MeasureTheory Filter
open scoped NNReal ENNReal
namespace WeakPinned.aF
variable {X:Type u13} {Y:Type u14} [vt X] [vt Y]
  [we X] [we Y] [wg X] [wg Y]
  [ww Y]
lemma tj (αn:ℕ → vl X) (α:vl X)
    (βn:ℕ → vl Y) (β:vl Y)
    (f:X → Y) (hf:yE f) (hα:vo αn vw (𝓝 α))
    (hβ:vo βn vw (𝓝 β)) (hm: ∀ n,(αn n:vs X).map f=(βn n:vs Y)) :
    (α:vs X).map f=(β:vs Y) := by
  have he (n) : (αn n).map hf.measurable.aemeasurable=βn n:= ProbabilityMeasure.toMeasure_injective (hm n)
  have hl:= wp αn α hα hf
  simp only [he] at hl
  exact wC ProbabilityMeasure.toMeasure (An hl hβ)
omit [ww Y] in
lemma iG [vR Y]
    (αn:ℕ → vl X) (α:vl X)
    (βn:ℕ → vl Y) (β:vl Y)
    (f:X → Y) (hf:yE f) (hα:vo αn vw (𝓝 α))
    (hβ:vo βn vw (𝓝 β)) (c:ℝ≥0)
    (hm: ∀ n,(αn n:vs X).map f≤(c:ℝ≥0∞) • (βn n:vs Y)) :
    (α:vs X).map f≪(β:vs Y) := by
  have hl:= qZ (fun n=> (αn n).map hf.measurable.aemeasurable)
    βn (α.map hf.measurable.aemeasurable) β
    (wp αn α hα hf) hβ c hm
  exact Measure.absolutelyContinuous_of_le_smul hl
end WeakPinned.aF
end
end
end
-- MeasureLimits
section
universe u1 u2 u3 u4 u5 u6
section
section
open MeasureTheory Filter
open scoped BoundedContinuousFunction NNReal ENNReal
namespace WeakPinned.aF
local instance:vt ag:= zX ag
local instance:wg ag:= ⟨wF⟩
variable {V:ℕ → Type u1} {I:ℕ → Type u2} [∀ n,vd (V n)] [∀ n,vh (V n)] [∀ n,vd (I n)]
variable (G: ∀ n,ct.Fibers (V n) (I n)) (bl bt: ∀ n,V n → ag)
  (hG: ∀ n,0<(G n).aD) (hB: ∀ n e,((G n).ah e).Nonempty)
  (hn: ∀ n,2≤uY (V n))
lemma f8 (π:ag × ag → ag) (hπ:yE π)
    (β:vl ag) (Q:vl (dy ag))
    (R:vl (bK ag))
    (hα:vo (fun n=> bh (fun x=> π (bl n x,bt n x)) (by have:=hn n;omega)) vw (𝓝 β))
    (hQ:vo (fun n=> ba (G n) (bl n) (bt n) (hG n) (hB n)) vw (𝓝 Q))
    (hR:vo (fun n=> bj (G n) (bl n) (bt n) (hG n) (hB n)) vw (𝓝 R))
    (hd: ∀ f:C(ag,vb),vo (fun n=> bd (G n).ak (G n).ah
      (fun x=> f (π (bl n x,bt n x)))) vw (𝓝 0)) :
    (R:vs (bK ag)).map (fun r=> (r.1,(π r.2.1,π r.2.2)))=
      (Q:vs (dy ag)).prod ((β:vs ag).prod β) := by
  apply jF (fun n=> bj (G n) (bl n) (bt n) (hG n) (hB n)) R
    (fun n=> ba (G n) (bl n) (bt n) (hG n) (hB n)) Q
    (fun n=> bh (fun x=> π (bl n x,bt n x)) (by have:=hn n;omega)) β
    xb (fun r=> π r.2.1) (fun r=> π r.2.2) xO
    (hπ.comp (xO.comp xh)) (hπ.comp (xh.comp xh)) hR hQ hα
  exact n5 G bl bt hG hB hn π hd
lemma ro (T:ℕ → vb) (hT: ∀ n,0<T n)
    (β:vl ag) (Q:vl (dy ag))
    (hα:vo (fun n=> bh (bl n) (by have:=hn n;omega)) vw (𝓝 β))
    (hQ:vo (fun n=> ba (G n) (bl n) (bt n) (hG n) (hB n)) vw (𝓝 Q))
    (hd: ∀ f:C(ag,vb),vo (fun n=> bd ((G n).aJ (T n))
      ((G n).aL (T n)) (fun x=> f (bl n x))) vw (𝓝 0))
    (ho:vo (fun n=> (G n).bW (T n)) vw (𝓝 0)) :
    (Q:vs (dy ag)).map (fun q=> (q.1,q.2.2))=
      (β:vs ag).prod ((Q:vs (dy ag)).map (fun q=> q.2.2)) := by
  let Qn:= fun n=> ba (G n) (bl n) (bt n) (hG n) (hB n)
  have hc:yE (fun q:dy ag=> (q.1,q.2.2)) := by fun_prop
  have ht:yE (fun q:dy ag=> q.2.2) := by fun_prop
  apply kW (fun n=> (Qn n).map hc.measurable.aemeasurable)
    (Q.map hc.measurable.aemeasurable)
    (fun n=> bh (bl n) (by have:=hn n;omega)) β
    (fun n=> (Qn n).map ht.measurable.aemeasurable) (Q.map ht.measurable.aemeasurable)
    (wp Qn Q hQ hc) hα
    (wp Qn Q hQ ht)
  intro f g
  have hh:= li G bl bt hG hB hn T hT hd ho f g
  convert hh using 1
  funext n
  change (∫ q,f q.1*g q.2 ∂ (Qn n:vs (dy ag)).map (fun q=> (q.1,q.2.2)))-
    (∫ z,f z ∂ bQ (bl n))*(∫ p,g p ∂ (Qn n:vs (dy ag)).map (fun q=> q.2.2))=_
  rw [xl hc.measurable (by fun_prop),
    xl ht.measurable g.continuous.stronglyMeasurable]
lemma rV (β₁ β₂:vl ag) (Q:vl (dy ag))
    (hα₁:vo (fun n=> bh (bl n) (by have:=hn n;omega)) vw (𝓝 β₁))
    (hα₂:vo (fun n=> bh (bt n) (by have:=hn n;omega)) vw (𝓝 β₂))
    (hQ:vo (fun n=> ba (G n) (bl n) (bt n) (hG n) (hB n)) vw (𝓝 Q))
    (M:vb) (hM:0≤M) (hdom: ∀ n x y,(G n).aV x y≤M*aC.aS uZ x y) :
    (Q:vs (dy ag)).map (fun q=> (q.1,q.2.2.1))≪(β₁:vs ag).prod β₁ ∧
    (Q:vs (dy ag)).map (fun q=> (q.2.1,q.2.2.2))≪(β₂:vs ag).prod β₂:= by
  let c:ℝ≥0:= ⟨2*M,by positivity⟩
  have hc: (c:ℝ≥0∞)=vT (2*M) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]
    rfl
  constructor
  · apply iG
      (fun n=> ba (G n) (bl n) (bt n) (hG n) (hB n)) Q
      (fun n=> (bh (bl n) (by have:=hn n;omega)).prod
        (bh (bl n) (by have:=hn n;omega))) (β₁.prod β₁)
      (fun q=> (q.1,q.2.2.1)) (by fun_prop) hQ
      (B9.tendsto (β₁,β₁) |>.comp (hα₁.prodMk_nhds hα₁)) c
    intro n
    rw [hc]
    exact lb (G n) (bl n) (bt n) (hG n) (hB n) (hn n) M hM (hdom n)
  · apply iG
      (fun n=> ba (G n) (bl n) (bt n) (hG n) (hB n)) Q
      (fun n=> (bh (bt n) (by have:=hn n;omega)).prod
        (bh (bt n) (by have:=hn n;omega))) (β₂.prod β₂)
      (fun q=> (q.2.1,q.2.2.2)) (by fun_prop) hQ
      (B9.tendsto (β₂,β₂) |>.comp (hα₂.prodMk_nhds hα₂)) c
    intro n
    rw [hc]
    exact lc (G n) (bl n) (bt n) (hG n) (hB n) (hn n) M hM (hdom n)
end WeakPinned.aF
end
end
section
section
open MeasureTheory Filter Set
namespace WeakPinned.aF
local instance:vt ag:= zX ag
local instance:wg ag:= ⟨wF⟩
lemma sf (q:dy ag)
    (ai: (q.1,q.2.2.1)∈yk dT) (aj: (q.2.1,q.2.2.2)∈yk dT) :
    q∈yk dt:= by
  obtain ⟨⟨a,c⟩,ha⟩ := ai
  obtain ⟨⟨b,d⟩,hb⟩ := aj
  exact ⟨(a,b,c,d),by ext <;> simp_all [dT,dt,Bt]⟩
lemma oW (r:bK ag)
    (ai: (r.1,(r.2.1.1,r.2.2.1))∈yk (yz dt dT))
    (aj: (r.1,(r.2.1.2,r.2.2.2))∈yk (yz dt dT)) :
    r∈yk bU:= by
  obtain ⟨⟨q,z,w⟩,hz⟩ := ai
  obtain ⟨⟨q',v,t⟩,hv⟩ := aj
  refine ⟨(q,((z,v),(w,t))),?_⟩
  have he:dt q=r.1:= wC xb hz
  have hz':= wC xN hz
  have hv':= wC xN hv
  apply zK he
  dsimp [bU]
  ext <;> simp_all [dT,Bt]
lemma kE {A:Type u3} {B:Type u4} {X:Type u5} {Y:Type u6} [vt A] [vt B]
    [vt X] [vt Y] (j:A → X) (k:B → Y)
    (hj:vq j) (hk:xj k)
    (f:A → B) (g:X → Y) (hf:vq f) (hg:vq g)
    (μ:vs A) (ν:vs B) (hcomm:k ∘ f=g ∘ j)
    (hm: (μ.map j).map g≪ν.map k) :μ.map f≪ν:= by
  apply s8 k hk
  rw [yF hk.measurable hf,hcomm,← yF hg hj]
  exact hm
lemma oA (μ ν:vs ℂ) [vn μ] [vn ν]
    (Q:vs (dy ag))
    (ai:Q.map (fun q=> (q.1,q.2.2.1))≪(μ.map v2).prod (μ.map v2))
    (aj:Q.map (fun q=> (q.2.1,q.2.2.2))≪(ν.map v2).prod (ν.map v2)) :
    ∀ᵐ q ∂ Q,q∈yk dt:= by
  have hpμ:= gs dT bD.measurableEmbedding (μ.prod μ)
  have hpν:= gs dT bD.measurableEmbedding (ν.prod ν)
  rw [← wm _ _ ax.measurable
    ax.measurable] at hpμ hpν
  have hq₁:= (yy (by fun_prop) bD.measurableEmbedding.measurableSet_range).mp
    (ai.ae_le hpμ)
  have hq₂:= (yy (by fun_prop) bD.measurableEmbedding.measurableSet_range).mp
    (aj.ae_le hpν)
  exact (hq₁.and hq₂).mono (fun q h=> sf q h.1 h.2)
lemma lB (μ ν:vs ℂ) [vn μ] [vn ν]
    (Q:vs (dy ℂ)) (R:vs (bK ag)) [vn Q]
    (ai:R.map (fun r=> (r.1,(r.2.1.1,r.2.2.1)))=
      (Q.map dt).prod ((μ.map v2).prod (μ.map v2)))
    (aj:R.map (fun r=> (r.1,(r.2.1.2,r.2.2.2)))=
      (Q.map dt).prod ((ν.map v2).prod (ν.map v2))) :
    ∀ᵐ r ∂ R,r∈yk bU:= by
  have hj:= cj.measurableEmbedding.prodMap bD.measurableEmbedding
  have hpμ:= gs _ hj (Q.prod (μ.prod μ))
  have hpν:= gs _ hj (Q.prod (ν.prod ν))
  rw [← wm _ _ cj.measurableEmbedding.measurable
    bD.measurableEmbedding.measurable,
    ← wm _ _ ax.measurable
    ax.measurable,← ai] at hpμ
  rw [← wm _ _ cj.measurableEmbedding.measurable
    bD.measurableEmbedding.measurable,
    ← wm _ _ ax.measurable
    ax.measurable,← aj] at hpν
  have hq₁:= (yy (by fun_prop) hj.measurableSet_range).mp hpμ
  have hq₂:= (yy (by fun_prop) hj.measurableSet_range).mp hpν
  exact (hq₁.and hq₂).mono (fun r h=> oW r h.1 h.2)
end WeakPinned.aF
end
end
end
-- FiniteObstruction
section
universe u1 u2
section
section
open MeasureTheory Filter
namespace WeakPinned.aF
lemma oi (μ ν:vs ℂ) [vn μ] [vn ν]
    [vO μ] [vO ν]
    (Q:vs (dy ℂ)) (R:vs (bK ℂ))
    [vn Q] [vn R]
    (he:R.map xb=Q)
    (hm₁:R.map (fun r=> (r.1,(r.2.1.1,r.2.2.1)))=Q.prod (μ.prod μ))
    (hm₂:R.map (fun r=> (r.1,(r.2.1.2,r.2.2.2)))=Q.prod (ν.prod ν))
    (hind:Q.map (fun q=> (q.1,q.2.2))=μ.prod (Q.map (fun q=> q.2.2)))
    (hac₁:Q.map (fun q=> (q.1,q.2.2.1))≪μ.prod μ)
    (hac₂:Q.map (fun q=> (q.2.1,q.2.2.2))≪ν.prod ν)
    (hz: ∀ᵐ r ∂ R,(r.2.1.1-r.1.1)*(r.2.1.2-r.1.2.1)=
      (r.1.2.2.1-r.1.1)*(r.1.2.2.2-r.1.2.1))
    (hw: ∀ᵐ r ∂ R,(r.2.2.1-r.1.1)*(r.2.2.2-r.1.2.1)=
      (r.1.2.2.1-r.1.1)*(r.1.2.2.2-r.1.2.1)) :A4:= by
  have hbd: ∀ᵐ q ∂ Q,q.2.1≠q.2.2.2:=
    (yy (μ:=Q) (f:=fun q=> (q.2.1,q.2.2.2)) (p:=fun p:ℂ × ℂ=> p.1≠p.2) (by fun_prop)
      (wK vW v8).compl).mp (hac₂.ae_le (kg ν))
  have hsupp: ∀ᵐ q ∂ Q,q.2.2.1∈μ.support:= by
    have hs: ∀ᵐ p ∂ μ.prod μ,p.2∈μ.support:= by
      rw [xd (μ.isClosed_support.measurableSet.preimage v8)]
      exact vr (fun _=> μ.support_mem_ae)
    exact (yy (μ:=Q) (f:=fun q=> (q.1,q.2.2.1)) (p:=fun p:ℂ × ℂ=> p.2∈μ.support) (by fun_prop)
      (μ.isClosed_support.measurableSet.preimage v8)).mp (hac₁.ae_le hs)
  exact r9 μ ν Q hind hsupp
    (n3 μ ν Q R hm₁ hm₂ (n4 μ ν Q R he hm₁ hbd hz hw))
end WeakPinned.aF
end
end
section
section
open MeasureTheory Filter Set
namespace WeakPinned.aF
local instance:vt ag:= zX ag
local instance:wg ag:= ⟨wF⟩
lemma oj (β₁ β₂:vl ag)
    [vO (β₁:vs ag)] [vO (β₂:vs ag)]
    (Q:vs (dy ag)) (R:vs (bK ag))
    [vn Q] [vn R]
    (he:R.map xb=Q)
    (hm₁:R.map (fun r=> (r.1,(r.2.1.1,r.2.2.1)))=Q.prod ((β₁:vs ag).prod β₁))
    (hm₂:R.map (fun r=> (r.1,(r.2.1.2,r.2.2.2)))=Q.prod ((β₂:vs ag).prod β₂))
    (hind:Q.map (fun q=> (q.1,q.2.2))=(β₁:vs ag).prod (Q.map (fun q=> q.2.2)))
    (hac₁:Q.map (fun q=> (q.1,q.2.2.1))≪(β₁:vs ag).prod β₁)
    (hac₂:Q.map (fun q=> (q.2.1,q.2.2.2))≪(β₂:vs ag).prod β₂)
    (hz: ∀ᵐ r ∂ R.comap bU,(r.2.1.1-r.1.1)*(r.2.1.2-r.1.2.1)=
      (r.1.2.2.1-r.1.1)*(r.1.2.2.2-r.1.2.1))
    (hw: ∀ᵐ r ∂ R.comap bU,(r.2.2.1-r.1.1)*(r.2.2.2-r.1.2.1)=
      (r.1.2.2.1-r.1.1)*(r.1.2.2.2-r.1.2.1)) :A4:= by
  let μ:= e3 β₁
  let ν:= e3 β₂
  have hμ:μ.map v2=(β₁:vs ag) := mz β₁ (A5 _)
  have hν:ν.map v2=(β₂:vs ag) := mz β₂ (A5 _)
  let:vn μ:= go β₁ (A5 _)
  let:vn ν:= go β₂ (A5 _)
  let:vO μ:= g0 β₁
  let:vO ν:= g0 β₂
  have tY: ∀ᵐ q ∂ Q,q∈yk dt:= oA μ ν Q
    (by simpa only [hμ] using hac₁) (by simpa only [hν] using hac₂)
  let Qc:= Q.comap dt
  let:vn Qc:= jI _ cj.measurableEmbedding Q tY
  have hQ:Qc.map dt=Q:= lJ _ cj.measurableEmbedding Q tY
  have tZ: ∀ᵐ r ∂ R,r∈yk bU:= lB μ ν Qc R
    (by simpa only [hQ,hμ] using hm₁) (by simpa only [hQ,hν] using hm₂)
  let Rc:= R.comap bU
  let:vn Rc:= jI _ cN.measurableEmbedding R tZ
  have hR:Rc.map bU=R:= lJ _ cN.measurableEmbedding R tZ
  have hec:Rc.map xb=Qc:= by
    apply gV bU dt cN.measurableEmbedding.measurable
      cj.measurableEmbedding xb xb vW vW Rc Qc wF
    rw [hR,hQ,he]
  have hm₁c:Rc.map (fun r=> (r.1,(r.2.1.1,r.2.2.1)))=Qc.prod (μ.prod μ) := by
    apply gV bU (yz dt dT)
      cN.measurableEmbedding.measurable
      (cj.measurableEmbedding.prodMap bD.measurableEmbedding)
      (fun r=> (r.1,(r.2.1.1,r.2.2.1))) (fun r=> (r.1,(r.2.1.1,r.2.2.1)))
      (by fun_prop) (by fun_prop) Rc (Qc.prod (μ.prod μ)) wF
    rw [hR,hm₁,← wm _ _ cj.measurableEmbedding.measurable
      bD.measurableEmbedding.measurable,← wm _ _
      ax.measurable ax.measurable,hQ,hμ]
  have hm₂c:Rc.map (fun r=> (r.1,(r.2.1.2,r.2.2.2)))=Qc.prod (ν.prod ν) := by
    apply gV bU (yz dt dT)
      cN.measurableEmbedding.measurable
      (cj.measurableEmbedding.prodMap bD.measurableEmbedding)
      (fun r=> (r.1,(r.2.1.2,r.2.2.2))) (fun r=> (r.1,(r.2.1.2,r.2.2.2)))
      (by fun_prop) (by fun_prop) Rc (Qc.prod (ν.prod ν)) wF
    rw [hR,hm₂,← wm _ _ cj.measurableEmbedding.measurable
      bD.measurableEmbedding.measurable,← wm _ _
      ax.measurable ax.measurable,hQ,hν]
  have htarget: (Qc.map (fun q=> q.2.2)).map dT=Q.map (fun q=> q.2.2) := by
    rw [yF bD.measurableEmbedding.measurable (by fun_prop)]
    change Qc.map ((fun q:dy ag=> q.2.2) ∘ dt)=_
    rw [← yF (by fun_prop) cj.measurableEmbedding.measurable,hQ]
  have hindc:Qc.map (fun q=> (q.1,q.2.2))=μ.prod (Qc.map (fun q=> q.2.2)) := by
    apply gV dt (yz v2 dT)
      cj.measurableEmbedding.measurable
      (ax.prodMap bD.measurableEmbedding)
      (fun q=> (q.1,q.2.2)) (fun q=> (q.1,q.2.2))
      (by fun_prop) (by fun_prop) Qc (μ.prod (Qc.map (fun q=> q.2.2))) wF
    rw [hQ,hind,← wm _ _ ax.measurable
      bD.measurableEmbedding.measurable,hμ,htarget]
  have hac₁c:Qc.map (fun q=> (q.1,q.2.2.1))≪μ.prod μ:= by
    apply kE dt dT cj.measurableEmbedding.measurable
      bD.measurableEmbedding (fun q=> (q.1,q.2.2.1)) (fun q=> (q.1,q.2.2.1))
      (by fun_prop) (by fun_prop) Qc (μ.prod μ) wF
    rw [hQ,← wm _ _ ax.measurable
      ax.measurable,hμ]
    exact hac₁
  have hac₂c:Qc.map (fun q=> (q.2.1,q.2.2.2))≪ν.prod ν:= by
    apply kE dt dT cj.measurableEmbedding.measurable
      bD.measurableEmbedding (fun q=> (q.2.1,q.2.2.2)) (fun q=> (q.2.1,q.2.2.2))
      (by fun_prop) (by fun_prop) Qc (ν.prod ν) wF
    rw [hQ,← wm _ _ ax.measurable
      ax.measurable,hν]
    exact hac₂
  exact oi μ ν Qc Rc hec hm₁c hm₂c hindc hac₁c hac₂c hz hw
end WeakPinned.aF
end
end
section
section
open MeasureTheory Filter Set
namespace WeakPinned.aF
open aC
local instance:vt ag:= zX ag
local instance:wg ag:= ⟨wF⟩
local instance:v0 (dy ag) := wf
local instance:v0 ((ag × ag) × (ag × ag)) := wf
local instance:v0 (bK ag) := AA
variable {V:Type u1} {I:Type u2} [vd V] [vh V] [vd I]
variable (G:ct.Fibers V I)
def qj:Ca (bK ℂ) := {r | (r.2.1.1-r.1.1)*(r.2.1.2-r.1.2.1)=
    (r.1.2.2.1-r.1.1)*(r.1.2.2.2-r.1.2.1)}
def qh:Ca (bK ℂ) := {r | (r.2.2.1-r.1.1)*(r.2.2.2-r.1.2.1)=
    (r.1.2.2.1-r.1.1)*(r.1.2.2.2-r.1.2.1)}
lemma qk:z2 qj:= isClosed_eq (by fun_prop) (by fun_prop)
lemma qi:z2 qh:= isClosed_eq (by fun_prop) (by fun_prop)
omit [vd I] in
lemma kT {r:I × V × V × V}
    (hr:b8 G.ak (fun e=> aB (G.ah e)) r≠0) :
    r.2.1∈G.ah r.1 ∧ r.2.2.1∈G.ah r.1 ∧ r.2.2.2∈G.ah r.1:= by
  refine ⟨?_,?_,?_⟩
  all_goals
    by_contra h
    simp [b8,aB,h] at hr
lemma iu (bl bt:V → ℂ) (hG:0<G.aD)
    (hB: ∀ e,(G.ah e).Nonempty)
    (hrel: ∀ e y z,y∈G.ah e → z∈G.ah e →
      (bl y-bl (G.aw e))*(bt y-bt (G.aw e))=
      (bl z-bl (G.aw e))*(bt z-bt (G.aw e))) :
    (bj G (fun x=> (bl x:ag)) (fun x=> (bt x:ag)) hG hB:
      vs (bK ag)) (bU '' qjᶜ)=0 ∧
    (bj G (fun x=> (bl x:ag)) (fun x=> (bt x:ag)) hG hB:
      vs (bK ag)) (bU '' qhᶜ)=0:= by
  have hzero (s:Ca (bK ℂ))
      (hs: ∀ r,b8 G.ak (fun e=> aB (G.ah e)) r≠0 →
        ey G.aw bl bt r∈s) :
      (bj G (fun x=> (bl x:ag)) (fun x=> (bt x:ag)) hG hB:
        vs (bK ag)) (bU '' sᶜ)=0:= by
    have hh: ∀ᵐ r ∂ a5 (b8 G.ak (fun e=> aB (G.ah e)))
        (ey G.aw (fun x=> (bl x:ag)) (fun x=> (bt x:ag))),
        r∉bU '' sᶜ := by
      apply sG
      intro r hr
      rintro ⟨q,hq,hqe⟩
      have he:q=ey G.aw bl bt r:= cN.injective hqe
      subst q
      exact hq (hs r hr)
    change (a5 (b8 G.ak (fun e=> aB (G.ah e)))
      (ey G.aw (fun x=> (bl x:ag)) (fun x=> (bt x:ag)))) (bU '' sᶜ)=0
    simpa only [not_not,CK] using ae_iff.mp hh
  constructor
  · apply hzero
    intro r hr
    have hm:= kT G hr
    exact hrel r.1 r.2.2.1 r.2.1 hm.2.1 hm.1
  · apply hzero
    intro r hr
    have hm:= kT G hr
    exact hrel r.1 r.2.2.2 r.2.1 hm.2.2 hm.1
end WeakPinned.aF
end
end
end
-- LimitObstruction
section
universe u1 u2
section
section
open MeasureTheory Filter Set
namespace WeakPinned.aF
local instance:vt ag:= zX ag
local instance:wg ag:= ⟨wF⟩
variable {V:ℕ → Type u1} {I:ℕ → Type u2} [∀ n,vd (V n)] [∀ n,vh (V n)] [∀ n,vd (I n)]
theorem lf
    (G: ∀ n,ct.Fibers (V n) (I n)) (bl bt: ∀ n,V n → ℂ)
    (hG: ∀ n,0<(G n).aD) (hB: ∀ n e,((G n).ah e).Nonempty)
    (hn: ∀ n,2≤uY (V n))
    (β₁ β₂:vl ag) (Q:vl (dy ag))
    (R:vl (bK ag))
    [vO (β₁:vs ag)] [vO (β₂:vs ag)]
    (hα₁:vo (fun n=> bh (fun x=> (bl n x:ag)) (by have:=hn n;omega)) vw (𝓝 β₁))
    (hα₂:vo (fun n=> bh (fun x=> (bt n x:ag)) (by have:=hn n;omega)) vw (𝓝 β₂))
    (hQ:vo (fun n=> ba (G n) (fun x=> (bl n x:ag))
      (fun x=> (bt n x:ag)) (hG n) (hB n)) vw (𝓝 Q))
    (hR:vo (fun n=> bj (G n) (fun x=> (bl n x:ag))
      (fun x=> (bt n x:ag)) (hG n) (hB n)) vw (𝓝 R))
    (hd₁: ∀ f:C(ag,vb),vo (fun n=> bd (G n).ak (G n).ah
      (fun x=> f (bl n x:ag))) vw (𝓝 0))
    (hd₂: ∀ f:C(ag,vb),vo (fun n=> bd (G n).ak (G n).ah
      (fun x=> f (bt n x:ag))) vw (𝓝 0))
    (T:ℕ → vb) (hT: ∀ n,0<T n)
    (hdR: ∀ f:C(ag,vb),vo (fun n=> bd ((G n).aJ (T n))
      ((G n).aL (T n)) (fun x=> f (bl n x:ag))) vw (𝓝 0))
    (ho:vo (fun n=> (G n).bW (T n)) vw (𝓝 0))
    (M:vb) (hM:0≤M) (hdom: ∀ n x y,(G n).aV x y≤M*aC.aS uZ x y)
    (hrel: ∀ n e y z,y∈(G n).ah e → z∈(G n).ah e →
      (bl n y-bl n ((G n).aw e))*(bt n y-bt n ((G n).aw e))=
      (bl n z-bl n ((G n).aw e))*(bt n z-bt n ((G n).aw e))) :A4:= by
  let:vR ag:= wf
  let:vR (dy ag) := wf
  let:vR (ag × ag) := wf
  let:vR (bK ag) := wf
  let su:= fun n x=> (bl n x:ag)
  let sv:= fun n x=> (bt n x:ag)
  have hm₁:= f8 G su sv hG hB hn xb xO β₁ Q R hα₁ hQ hR hd₁
  have hm₂:= f8 G su sv hG hB hn xN xh β₂ Q R hα₂ hQ hR hd₂
  have he:= tj
    (fun n=> bj (G n) (su n) (sv n) (hG n) (hB n)) R
    (fun n=> ba (G n) (su n) (sv n) (hG n) (hB n)) Q
    xb xO hR hQ
    (fun n=> j4 (G n) (su n) (sv n) (hG n) (hB n))
  have hi:= ro G su sv hG hB hn T hT β₁ Q hα₁ hQ hdR ho
  have hac:= rV G su sv hG hB hn β₁ β₂ Q hα₁ hα₂ hQ M hM hdom
  have hz:= jV bU cN
    (fun n=> bj (G n) (su n) (sv n) (hG n) (hB n)) R hR
    qj qk
    (fun n=> (iu (G n) (bl n) (bt n) (hG n) (hB n) (hrel n)).1)
  have hw:= jV bU cN
    (fun n=> bj (G n) (su n) (sv n) (hG n) (hB n)) R hR
    qh qi
    (fun n=> (iu (G n) (bl n) (bt n) (hG n) (hB n) (hrel n)).2)
  exact oj β₁ β₂ Q R he hm₁ hm₂ hi hac.1 hac.2 hz hw
end WeakPinned.aF
end
end
end
-- NormalizedGraphs
section
universe u1 u2
section
section
open MeasureTheory Filter Set
namespace WeakPinned.aF
local instance:vt ag:= zX ag
local instance:wg ag:= ⟨wF⟩
variable {V:ℕ → Type u1} {I:ℕ → Type u2} [∀ n,vd (V n)] [∀ n,vh (V n)] [∀ n,vd (I n)]
theorem iT
    (G: ∀ n,ct.Fibers (V n) (I n)) (jp lF: ∀ n,V n → ℂ)
    (sV tB: ∀ n,V n) (hu₁: ∀ n,vf (jp n)) (hu₂: ∀ n,vf (lF n))
    (hG: ∀ n,0<(G n).aD) (hB: ∀ n e,((G n).ah e).Nonempty)
    (hn: ∀ n,2≤uY (V n))
    (hcard:vo (fun n=> (uY (V n):vb)) vw vw)
    (C:vb) (hC:0≤C) (hlog₁: ∀ n,dB (jp n)≤C) (hlog₂: ∀ n,dB (lF n)≤C)
    (hx₁: ∀ n,(∑ y,dE (jp n) (sV n) y)≤C*(uY (V n):vb))
    (hx₂: ∀ n,(∑ y,dE (lF n) (tB n) y)≤C*(uY (V n):vb))
    (hd₁: ∀ f:C(ag,vb),vo (fun n=> bd (G n).ak (G n).ah
      (fun x=> f ((jp n x-jp n (sV n)):ag))) vw (𝓝 0))
    (hd₂: ∀ f:C(ag,vb),vo (fun n=> bd (G n).ak (G n).ah
      (fun x=> f ((lF n x-lF n (tB n)):ag))) vw (𝓝 0))
    (T:ℕ → vb) (hT: ∀ n,0<T n)
    (hdR: ∀ f:C(ag,vb),vo (fun n=> bd ((G n).aJ (T n))
      ((G n).aL (T n)) (fun x=> f ((jp n x-jp n (sV n)):ag))) vw (𝓝 0))
    (ho:vo (fun n=> (G n).bW (T n)) vw (𝓝 0))
    (M:vb) (hM:0≤M) (hdom: ∀ n x y,(G n).aV x y≤M*aC.aS uZ x y)
    (hrel: ∀ n e y z,y∈(G n).ah e → z∈(G n).ah e →
      (jp n y-jp n ((G n).aw e))*(lF n y-lF n ((G n).aw e))=
      (jp n z-jp n ((G n).aw e))*(lF n z-lF n ((G n).aw e))) :A4:= by
  let:vR ag:= wf
  let:vR (dy ag) := wf
  let:vR (ag × ag) := wf
  let:vR (bK ag) := wf
  let:we (vl ag) := wf
  let:we (vl (dy ag)) := wf
  let:we (vl (bK ag)) := wf
  let:zM (dy ag) := wf
  let:zM (bK ag) := wf
  let:zM (vl ag) := wf
  let:zM (vl (dy ag)) := wf
  let:zM (vl (bK ag)) := wf
  let bl:= fun n x=> jp n x-jp n (sV n)
  let bt:= fun n x=> lF n x-lF n (tB n)
  let α₁:= fun n=> bh (fun x=> (bl n x:ag)) (by have:=hn n;omega)
  let α₂:= fun n=> bh (fun x=> (bt n x:ag)) (by have:=hn n;omega)
  let Qn:= fun n=> ba (G n) (fun x=> (bl n x:ag))
    (fun x=> (bt n x:ag)) (hG n) (hB n)
  let Rn:= fun n=> bj (G n) (fun x=> (bl n x:ag))
    (fun x=> (bt n x:ag)) (hG n) (hB n)
  let L:= fun n=> (α₁ n,α₂ n,Qn n,Rn n)
  obtain ⟨l,_,φ,hφ,hl⟩ := isCompact_univ.tendsto_subseq (fun n=> mem_univ (L n))
  have ha₁:vo (α₁ ∘ φ) vw (𝓝 l.1) := xO.tendsto l |>.comp hl
  have ha₂:vo (α₂ ∘ φ) vw (𝓝 l.2.1) :=
    (xO.comp xh).tendsto l |>.comp hl
  have hq:vo (Qn ∘ φ) vw (𝓝 l.2.2.1) :=
    (xO.comp (xh.comp xh)).tendsto l |>.comp hl
  have hr:vo (Rn ∘ φ) vw (𝓝 l.2.2.2) :=
    (xh.comp (xh.comp xh)).tendsto l |>.comp hl
  let:vO (l.1:vs ag) := ep
    (fun n=> jp (φ n)) (fun n=> sV (φ n)) (fun n=> hu₁ (φ n)) (fun n=> hn (φ n))
    (hcard.comp hφ.tendsto_atTop) C hC (fun n=> hlog₁ (φ n)) (fun n=> hx₁ (φ n)) l.1 ha₁
  let:vO (l.2.1:vs ag) := ep
    (fun n=> lF (φ n)) (fun n=> tB (φ n)) (fun n=> hu₂ (φ n)) (fun n=> hn (φ n))
    (hcard.comp hφ.tendsto_atTop) C hC (fun n=> hlog₂ (φ n)) (fun n=> hx₂ (φ n)) l.2.1 ha₂
  apply lf (fun n=> G (φ n)) (fun n=> bl (φ n)) (fun n=> bt (φ n))
    (fun n=> hG (φ n)) (fun n=> hB (φ n)) (fun n=> hn (φ n))
    l.1 l.2.1 l.2.2.1 l.2.2.2 ha₁ ha₂ hq hr
    (fun f=> (hd₁ f).comp hφ.tendsto_atTop) (fun f=> (hd₂ f).comp hφ.tendsto_atTop)
    (T ∘ φ) (fun n=> hT (φ n)) (fun f=> (hdR f).comp hφ.tendsto_atTop)
    (ho.comp hφ.tendsto_atTop) M hM (fun n=> hdom (φ n))
  intro n e y z hy hz
  simpa only [bl,bt,zE] using hrel (φ n) e y z hy hz
end WeakPinned.aF
end
end
end
-- BoundedRates
section
universe u1 u2 u3 u4
section
section
open MeasureTheory Filter
namespace WeakPinned.aF
open az bA aC NumberField
lemma fG (x w:ℕ → vb) (C:vb)
    (hx: ∀ n,0≤x n) (hw: ∀ n,0≤w n) (hC: ∀ n,w n≤C)
    (ht:vo (fun n=> x n/(w n+1)) vw (𝓝 0)) :
    vo x vw (𝓝 0) := by
  apply zd hx _ (by simpa only [v9] using vY.mul ht (a:=C+1))
  intro n
  have hp:0<w n+1:= by linarith [hw n]
  calc
    x n= (w n+1)*(x n/(w n+1)) := by field_simp
    _≤ (C+1)*(x n/(w n+1)) :=
      vu (by linarith [hC n]) (wZ (hx n) hp.le)
variable {P:Type u1} [vd P] [vh P]
variable {K:Type u2} [xF K] [vD K]
lemma sM (q r:u0 P → vb) (d d':ap P) :
    bv (fun C=> q C+r C) d d'=bv q d d'+bv r d d':= by
  simp only [bv,aa,wB,vg]
  ring
omit [vD K] in
lemma oK (ab ad:P → K) (ai:vf ab) (aj:vf ad)
    (hn:2≤uY P) (q r:u0 P → vb) (v:vx K) :
    ca ab ad (bv (fun C=> q C+r C)) v=
      ca ab ad (bv q) v+ca ab ad (bv r) v:= by
  unfold ca
  simp only [sM]
  exact v1 (co ab ad ai aj hn q v)
    (co ab ad ai aj hn r v)
omit [vD K] in
lemma nW (ab ad:P → K) (q:u0 P → vb) (v:vx K) :
    ca ad ab (bv q) v=ca ab ad (bv q) v:= by
  unfold ca
  congr 1
  funext ω
  exact add_comm _ _
omit [vD K] in
lemma m9 (ab ad:P → K) (v:vx K) :
    ca ad ab c8 v=ca ab ad c8 v:= by
  unfold ca
  congr 1
  funext ω
  simp only [c8,bv,cw]
  congr 1
  · exact add_comm _ _
  · apply vc wF
    intro x _
    rw [add_comm ((bu ad v ω).ao x)]
omit [vh P] in
lemma m6 (m q r:u0 P → vb) :
    aa m (fun C=> q C+r C)=aa m q+aa m r:= by
  simp only [aa,wB,vg]
variable {V:ℕ → Type u3} {L:ℕ → Type u4} [∀ n,vd (V n)] [∀ n,vh (V n)]
  [∀ n,xF (L n)] [∀ n,vD (L n)]
lemma km (ab ad: ∀ n,V n → L n)
    (ai: ∀ n,vf (ab n)) (aj: ∀ n,vf (ad n))
    (hn: ∀ n,2≤uY (V n)) (q r: ∀ n,u0 (V n) → vb)
    (hq: ∀ n C,0≤q n C) (hr: ∀ n C,0≤r n C)
    (C:vb) (hC:0≤C)
    (hscale: ∀ n,aO (ab n) (ad n) (ai n) (aj n)+
      aI (ab n) (ad n) (ai n) (aj n)≤C)
    (hqt:vo (fun n=> aa (a0 (ab n) (ad n) (ai n) (aj n)) (q n)) vw (𝓝 0))
    (hrt:vo (fun n=> aa (a0 (ab n) (ad n) (ai n) (aj n)) (r n)) vw (𝓝 0)) :
    ∃ v: ∀ n,vx (L n),
      (∀ n,ca (ab n) (ad n) c8 (v n)≤2*C+1) ∧
      vo (fun n=> ca (ab n) (ad n) (bv (q n)) (v n)) vw (𝓝 0) ∧
      vo (fun n=> ca (ab n) (ad n) (bv (r n)) (v n)) vw (𝓝 0) := by
  let m:= fun n=> a0 (ab n) (ad n) (ai n) (aj n)
  let ε:= fun n=> aa (m n) (q n)+aa (m n) (r n)+1/((n:vb)+1)
  have hq0 (n) :0≤aa (m n) (q n) :=
    vp (fun D _=> vk (bk _ _ _ _ _) (hq n D))
  have hr0 (n) :0≤aa (m n) (r n) :=
    vp (fun D _=> vk (bk _ _ _ _ _) (hr n D))
  have he (n) :0<ε n:= by
    have hh:0<1/((n:vb)+1) := by positivity
    dsimp only [ε]
    linarith [hq0 n,hr0 n]
  have het:vo ε vw (𝓝 0) := by
    have hi:vo (fun n:ℕ=> 1/((n:vb)+1)) vw (𝓝 0) := by
      simpa only [BY,wr] using yR.comp (BJ _ _ wR)
    simpa only [wQ] using (hqt.add hrt).add hi
  have hs (n) := te (ab n) (ad n) (ai n) (aj n) (hn n)
    (fun D=> q n D+r n D) (fun D=> xz (hq n D) (hr n D)) C (ε n) hC (he n) (hscale n)
    (by rw [m6]; dsimp [ε,m]; linarith [show 0≤1/((n:vb)+1) by positivity])
  choose v hvscale hv using hs
  have hvq (n) :0≤ca (ab n) (ad n) (bv (q n)) (v n) :=
    fT _ _ _ (eI _ (hq n)) _
  have hvr (n) :0≤ca (ab n) (ad n) (bv (r n)) (v n) :=
    fT _ _ _ (eI _ (hr n)) _
  have hsum (n) := hv n
  simp only [oK _ _ (ai _) (aj _) (hn _)] at hsum
  refine ⟨v,hvscale,?_,?_⟩
  · apply zd hvq _ (by simpa only [v9] using het.const_mul 2)
    intro n
    linarith [hsum n,hvr n]
  · apply zd hvr _ (by simpa only [v9] using het.const_mul 2)
    intro n
    linarith [hsum n,hvq n]
lemma nA (n:ℕ → vb) (hn: ∀ j,0<n j)
    (ht:vo n vw vw) (c:vb) (hc:0<c) :
    vo (fun j=> (n j)^(1-c)/n j) vw (𝓝 0) := by
  have hh:= (yS hc).comp ht
  convert hh using 1
  funext j
  rw [show 1-c=1+(-c) by ring,zC (hn j),xZ]
  simp only [Cl]
  exact mul_div_cancel_left₀ _ (hn j).ne'
end WeakPinned.aF
end
end
end
-- BoundedContradiction
section
universe u1 u2 u3
section
section
open Filter MeasureTheory
namespace WeakPinned
open aF bA aC az NumberField
variable {V:ℕ → Type u1} {I:ℕ → Type u2} {K:ℕ → Type u3} [∀ j,vd (V j)] [∀ j,vd (I j)] [∀ j,vh (V j)]
  [∀ j,xF (K j)] [∀ j,vD (K j)]
variable (G: ∀ j,ct.Fibers (V j) (I j)) (θ γ c:vb) (η:ℕ → vb)
  (ab ad: ∀ j,V j → K j) (ai: ∀ j,vf (ab j)) (aj: ∀ j,vf (ad j))
theorem lW (hθ:0<θ) (hγ:0<γ) (hγ1:γ<1) (hc:0<c) (hcγ:c<γ)
    (hn:vo (fun j=> (uY (V j):vb)) vw vw)
    (hη:vo η vw (𝓝 0)) (hη0: ∀ j,0≤η j) (hηb: ∀ j,η j≤θ/2)
    (hG: ∀ j,PreparedGraph (V j) (I j) (G j) θ γ c (η j))
    (t: ∀ j,I j → K j) (ht: ∀ j e y,y∈(G j).ah e →
      (ab j ((G j).aw e)-ab j y)*(ad j ((G j).aw e)-ad j y)=t j e)
    (C:vb) (hC:0≤C) (hscale: ∀ j,aO (ab j) (ad j) (ai j) (aj j)+
      aI (ab j) (ad j) (ai j) (aj j)≤C) :A4:= by
  let n:= fun j=> (uY (V j):vb)
  let T:= fun j=> n j^(1-c)
  let S:= fun j=> n j^γ
  let q:= fun j=> ar (G j).ak (G j).ah (T j)
  let r:= fun j=> ar ((G j).aJ (S j)) ((G j).aL (S j)) (T j)
  have hq (j D) :0≤q j D:= bz _ _ _ (G j).aX D
  have hr (j D) :0≤r j D:= bz _ _ _ ((G j).df _) D
  have h2 (j) :2≤uY (V j) := (hG j).c9
  have hn2 (j) : (2:vb)≤n j:= by dsimp only [n]; exact_mod_cast h2 j
  have hn0 (j) :0<n j:= by linarith [hn2 j]
  have hpos (j) :0<(G j).aD:= (hG j).cY (by linarith [hηb j])
  have hdom (j x y) := (hG j).f2 hθ (hηb j) x y
  have hT (j) :1≤T j:= A1 (by linarith [hn2 j]) (by linarith)
  have hS (j) :1<S j:= Real.one_lt_rpow (by linarith [hn2 j]) hγ
  have uK (j) :S j≤n j:= by
    simpa only [xZ] using wi (show 1≤n j by linarith [hn2 j]) hγ1.le
  have hB (j e) :2≤((G j).ah e).card:= by
    have hh:= (hS j).trans ((hG j).oX e)
    exact_mod_cast hh
  have hR (j y) :2≤((G j).aL (S j) y).card:= by
    have hh:= (hS j).trans_le ((G j).fo (S j) (uK j) y)
    exact_mod_cast hh
  have hvar:= du G θ γ c η ab ad ai aj hθ hγ hγ1 hcγ hn hη hη0 hηb hG t ht
  let W:= fun j=> aO (ab j) (ad j) (ai j) (aj j)+aI (ab j) (ad j) (ai j) (aj j)
  have hW (j) :0≤W j:= xz (b5 _ _ _ _) (bw _ _ _ _)
  have hf0 (j) :0≤eL G c ab ad ai aj j:=
    vp (fun D _=> vk (bk _ _ _ _ D) (hq j D))
  have hr0 (j) :0≤ky G γ c ab ad ai aj j:=
    vp (fun D _=> vk (bk _ _ _ _ D) (hr j D))
  have hft:= fG _ W C hf0 hW hscale hvar.1
  have hrt:= fG _ W C hr0 hW hscale hvar.2
  obtain ⟨v,hv,hvf,hvr⟩ := km ab ad ai aj h2 q r hq hr C hC hscale hft hrt
  let q3:= fun j x=> (v j).embedding (ab j x)
  let rO:= fun j x=> (v j).embedding (ad j x)
  have hz₁ (j) :vf (q3 j) := (v j).embedding.injective.comp (ai j)
  have hz₂ (j) :vf (rO j) := (v j).embedding.injective.comp (aj j)
  let jp:= fun j=> c4 (q3 j)
  let lF:= fun j=> c4 (rO j)
  let D:vb:= 4*(2*C+1)+8
  have hD:0≤D:= by dsimp [D]; positivity
  have hlog₁ (j) :dB (jp j)≤D:= by
    rw [jb _ (hz₁ j) (h2 j)]
    exact (gJ (ab j) (ad j) (ai j) (aj j) (h2 j) (v j)).trans (by dsimp [D]; linarith [hv j])
  have hlog₂ (j) :dB (lF j)≤D:= by
    rw [jb _ (hz₂ j) (h2 j)]
    have hh:= gJ (ad j) (ab j) (aj j) (ai j) (h2 j) (v j)
    rw [m9] at hh
    exact hh.trans (by dsimp [D]; linarith [hv j])
  choose sV hx₁ using (fun j=> rs (jp j) D (h2 j) (hlog₁ j))
  choose tB hx₂ using (fun j=> rs (lF j) D (h2 j) (hlog₂ j))
  have hsmall:= nA n hn0 hn c hc
  let gS:= fun j=> a4 (cv (q3 j))
  let o7:= fun j=> a4 (cv (rO j))
  have hd₁:= eR ab ad ai aj v gS (fun j=> -jp j (sV j))
    (fun j=> (G j).ak) (fun j=> (G j).ah) T (2/θ) h2 hT (by positivity)
    (fun j=> (G j).aX) (fun j=> (G j).bJ (hpos j) |>.le) hB
    (fun j=> (G j).fj _ (hdom j) (h2 j)) hvf hsmall
  have hvf₂:vo (fun j=> ca (ad j) (ab j) (bv (q j)) (v j)) vw (𝓝 0) := by
    simpa only [nW] using hvf
  have hd₂:= eR ad ab aj ai v o7 (fun j=> -lF j (tB j))
    (fun j=> (G j).ak) (fun j=> (G j).ah) T (2/θ) h2 hT (by positivity)
    (fun j=> (G j).aX) (fun j=> (G j).bJ (hpos j) |>.le) hB
    (fun j=> (G j).fj _ (hdom j) (h2 j)) hvf₂ hsmall
  have hdR:= eR ab ad ai aj v gS (fun j=> -jp j (sV j))
    (fun j=> (G j).aJ (S j)) (fun j=> (G j).aL (S j)) T (2/θ) h2 hT (by positivity)
    (fun j=> (G j).df _) (fun j=> (G j).f1 _ (hpos j)) hR
    (fun j=> (G j).iB _ _ (hdom j) (h2 j)) hvr hsmall
  apply iT G jp lF sV tB
    (fun j=> gr _ (hz₁ j)) (fun j=> gr _ (hz₂ j))
    hpos (fun j e=> wa.mp (by have:= hB j e; omega)) h2 hn D hD hlog₁ hlog₂ hx₁ hx₂
    (by simpa only [x5,jp,c4,q3,gS] using hd₁)
    (by simpa only [x5,lF,c4,rO,o7] using hd₂)
    S (fun j=> wJ (hn0 j) γ)
    (by simpa only [x5,jp,c4,q3,gS] using hdR)
    (o8 G θ γ c η hθ hγ1 hηb hn hG) (2/θ) (by positivity) hdom
  intro j e y z hy hz
  have he:= (ht j e y hy).trans (ht j e z hz).symm
  have hem:= wC (v j).embedding he
  simp only [BU,AI] at hem
  dsimp only [jp,lF,c4,q3,rO]
  linear_combination (vB (a4 (cv (q3 j))):ℂ)*
    (vB (a4 (cv (rO j))):ℂ)*hem
end WeakPinned
end
end
end
-- ArithmeticContradiction
section
universe u1 u2 u3
section
section
open Filter
namespace WeakPinned
lemma il (W:ℕ → vb) (hW: ¬vo W vw vw)
    (p:ℕ → Prop) (hp: ∀ᶠ n in vw,p n) :
    ∃ (φ:ℕ → ℕ) (C:vb),vo φ vw vw ∧ 0≤C ∧ ∀ n,W (φ n)≤C ∧ p (φ n) := by
  rw [tendsto_atTop] at hW
  push Not at hW
  obtain ⟨C,hC⟩ := hW
  obtain ⟨φ,hφ,hφC⟩ := exists_seq_forall_of_frequently (hC.and_eventually hp)
  exact ⟨φ,y0 C 0,hφ,xs _ _,fun n=> ⟨(hφC n).1.le.trans (xG _ _),(hφC n).2⟩⟩
end WeakPinned
end
end
section
section
open Filter
namespace WeakPinned
open bA
variable {V:ℕ → Type u1} {I:ℕ → Type u2} {K:ℕ → Type u3} [∀ j,vd (V j)] [∀ j,vd (I j)] [∀ j,vh (V j)]
  [∀ j,xF (K j)] [∀ j,vD (K j)]
theorem gM
    (G: ∀ j,ct.Fibers (V j) (I j)) (θ γ c:vb) (η:ℕ → vb)
    (ab ad: ∀ j,V j → K j) (ai: ∀ j,vf (ab j)) (aj: ∀ j,vf (ad j))
    (hθ:0<θ) (hγ:0<γ) (hγ1:γ<1) (hc:0<c) (hcγ:c<γ)
    (hn:vo (fun j=> (uY (V j):vb)) vw vw)
    (hη:vo η vw (𝓝 0)) (hη0: ∀ j,0≤η j) (hηb: ∀ j,η j≤θ/2)
    (hG: ∀ j,PreparedGraph (V j) (I j) (G j) θ γ c (η j))
    (t: ∀ j,I j → K j) (ht: ∀ j e y,y∈(G j).ah e →
      (ab j ((G j).aw e)-ab j y)*(ad j ((G j).aw e)-ad j y)=t j e) :A4:= by
  let W:= fun j=> aO (ab j) (ad j) (ai j) (aj j)
  let A:= fun j=> aI (ab j) (ad j) (ai j) (aj j)
  by_cases htop:vo W vw vw
  · exact kj G θ γ c η ab ad ai aj hθ hγ hγ1 hc hcγ hn hη hη0 hηb hG t ht htop
  have hcomp:= dD G θ γ c η ab ad ai aj hθ hγ hγ1 hcγ hn hη hη0 hηb hG t ht
  obtain ⟨φ,C,hφ,hC,hbound⟩ := il W htop
    (fun j=> A j≤(64+8/θ)*(W j+1)) hcomp
  apply lW (fun j=> G (φ j)) θ γ c (η ∘ φ)
    (fun j=> ab (φ j)) (fun j=> ad (φ j)) (fun j=> ai (φ j)) (fun j=> aj (φ j))
    hθ hγ hγ1 hc hcγ (hn.comp hφ) (hη.comp hφ) (fun j=> hη0 (φ j)) (fun j=> hηb (φ j))
    (fun j=> hG (φ j)) (fun j=> t (φ j)) (fun j=> ht (φ j))
    (C+(64+8/θ)*(C+1)) (by positivity)
  intro j
  change W (φ j)+A (φ j)≤_
  have hA:= (hbound j).2.trans (va
    (show W (φ j)+1≤C+1 by linarith [(hbound j).1]) (by positivity:0≤64+8/θ))
  linarith [(hbound j).1]
end WeakPinned
end
end
end
-- ArithmeticSequence
section
universe u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11
section
section
namespace WeakPinned
open Filter
theorem jv (hfail: ¬ MainStatement) :
    ∃ c s γ:vb,0<c ∧ c<γ ∧ γ<s ∧ s<1 ∧ 0<Theta s ∧
      ∃ (P:ℕ → u0 Plane) (C: ∀ j,u0 (P j)),
        (∀ j,j<(C j).card) ∧
        ∀ j,PreparedGraph (C j) ((am (P j) s).h6 (ck s (P j).card) (C j))
          (dg (P j) s (C j)) (Theta s) γ c (Theta s/(j+2)) := by
  classical
  obtain ⟨c,s,γ,hc,hc3,hcs,hs,hcγ,hγs,hct,hθ⟩ := nj hfail
  have hcrit:= lL hfail
  have hsc: (1-c)*a1<s:= (xs _ _).trans_lt hcs
  have hc1:c<1:= by linarith
  have hγ0:0<γ:= hc.trans hcγ
  have hex (j:ℕ) := kh hfail hγ0 hγs hc hc1 hsc hct
    (Theta s/(j+2)) (div_pos hθ (by positivity)) j
  choose P C hC hG using hex
  exact ⟨c,s,γ,hc,hcγ,hγs,hs.trans_le hcrit,hθ,P,C,hC,hG⟩
lemma n7 {P:ℕ → u0 Plane} {C: ∀ j,u0 (P j)}
    (hC: ∀ j,j<(C j).card) :vo (fun j=> (C j).card) vw vw:=
  tendsto_atTop_mono (fun j=> (hC j).le) tendsto_id
lemma nk (θ:vb) :vo (fun j:ℕ=> θ/((j:vb)+2)) vw (𝓝 0) := by
  have ht:vo (fun j:ℕ=> (j:vb)+2) vw vw:= BJ _ _ wR
  exact vY.div_atTop ht
end WeakPinned
section
namespace WeakPinned.s0
open MvPolynomial
theorem tG {ι:Type u1} [Bc ι]
    (S:Ca (wL ι ℚ)) (x:ι → ℂ)
    (hx: ∀ p∈S,yq x p=0) :
    ∃ y:ι → wV ℚ, ∀ p∈S,yq y p=0:= by
  let I:Ideal (wL ι ℚ) := vanishingIdeal ℚ {x}
  have hI:I≠ ⊤ := by
    intro h
    have h1: (1:wL ι ℚ) ∈I:= by rw [h]; trivial
    have hz:= (zl x 1).mp h1
    simp at hz
  obtain ⟨M,hM,uB⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨y,hy⟩ := eq_vanishingIdeal_singleton_of_isMaximal (wV ℚ) hM
  refine ⟨y,fun p hp=> ?_⟩
  apply (zl y p).mp
  rw [← hy]
  exact uB ((zl x p).mpr (hx p hp))
theorem ju {ι:Type u2} [Bc ι]
    (S:Ca (wL ι ℚ)) (T:u0 (wL ι ℚ)) (x:ι → ℂ)
    (hx: ∀ p∈S,yq x p=0) (hT: ∀ p∈T,yq x p≠0) :
    ∃ y:ι → wV ℚ,
      (∀ p∈S,yq y p=0) ∧ (∀ p∈T,yq y p≠0) := by
  let q:wL ι ℚ:= ∏ p∈T,p
  let r:wL (Option ι) ℚ:= X none*rename some q - 1
  let S':Ca (wL (Option ι) ℚ) := (rename some) '' S∪ {r}
  let x':Option ι → ℂ:= fun j=> j.elim (yq x q)⁻¹ x
  have hq:yq x q≠0:= by
    simpa [q] using zJ.mpr hT
  have hl (p:wL ι ℚ) :yq x' (rename some p) =yq x p:= by
    simp [aeval_rename,wr,x']
  have hx': ∀ p∈S',yq x' p=0:= by
    intro p hp
    rcases hp with ⟨p,hp,rfl⟩ | rfl
    · rw [hl]
      exact hx p hp
    · simp [r,hl,x',hq]
  obtain ⟨y',hy'⟩ := tG S' x' hx'
  let y:ι → wV ℚ:= fun i=> y' (some i)
  have hl' (p:wL ι ℚ) :yq y' (rename some p) =yq y p:= by
    simp [aeval_rename,wr,y]
  refine ⟨y, ?_, ?_⟩
  · intro p hp
    rw [← hl']
    exact hy' _ (z6 ⟨p,hp,wF⟩)
  · have hr:= hy' r (yM wF)
    have hq':yq y q≠0:= by
      intro hz
      simp [r,hl',hz] at hr
    have hprod: (∏ p∈T,yq y p) ≠0:= by simpa [q] using hq'
    exact zJ.mp hprod
theorem nv {ι:Type u3} [Bc ι]
    (S:Ca (wL ι ℚ)) (T:u0 (wL ι ℚ)) (x:ι → ℂ)
    (hx: ∀ p∈S,yq x p=0) (hT: ∀ p∈T,yq x p≠0) :
    ∃ K:yI ℚ (wV ℚ),vD K ∧
      ∃ y:ι → K, (∀ p∈S,yq y p=0) ∧ (∀ p∈T,yq y p≠0) := by
  obtain ⟨y,hy,uL⟩ := ju S T x hx hT
  let K:= IntermediateField.adjoin ℚ (yk y)
  have:Bc (yk y) := (Set.finite_range y).to_subtype
  have:Algebra.IsAlgebraic ℚ (wV ℚ) := AlgebraicClosure.isAlgebraic ℚ
  have:Algebra.IsIntegral ℚ (wV ℚ) := Algebra.IsAlgebraic.isIntegral
  have hfd:FiniteDimensional ℚ K:=
    IntermediateField.finiteDimensional_adjoin (fun z _=> Algebra.IsIntegral.isIntegral z)
  have hnf:vD K:= { to_charZero:= wf,to_finiteDimensional:= hfd }
  let z:ι → K:= fun i=> ⟨y i,IntermediateField.subset_adjoin ℚ (yk y) ⟨i,wF⟩⟩
  have he (p:wL ι ℚ) :K.val (yq z p) =yq y p:=
    comp_aeval_apply z K.val p
  refine ⟨K,hnf,z, ?_, ?_⟩
  · intro p hp
    apply K.val.injective
    change K.val (yq z p) =K.val 0
    rw [he,map_zero,hy p hp]
  · intro p hp hz
    apply uL p hp
    rw [← he,hz,map_zero]
theorem kc {ι:Type u4} [Bc ι]
    (T:u0 (wL ι ℚ)) (x:ι → ℂ) :
    ∃ K:yI ℚ (wV ℚ),vD K ∧
      ∃ y:ι → K, ∀ p∈T,yq y p=0 ↔ yq x p=0:= by
  classical
  let S:Ca (wL ι ℚ) := {p | p∈T ∧ yq x p=0}
  let U:= T.filter (fun p=> yq x p≠0)
  obtain ⟨K,hK,y,hy,uM⟩ := nv S U x
    (fun _ hp=> hp.2) (fun p hp=> (vm.mp hp).2)
  refine ⟨K,hK,y,fun p hp=> ⟨?_, ?_⟩⟩
  · intro h
    by_contra h'
    exact uM p (vm.mpr ⟨hp,h'⟩) h
  · intro h
    exact hy p ⟨hp,h⟩
abbrev Plane:= EuclideanSpace vb (Fin 2)
abbrev pr (ι:Type u5) := Option (Bool × ι)
def qp (b:Bool) (z:Plane) :ℂ:=
  if b then ⟨z 0, -z 1⟩ else ⟨z 0,z 1⟩
def d0 {ι:Type u6} (x:ι → Plane) :pr ι → ℂ:=
  fun j=> j.elim zG (fun bi=> qp bi.1 (x bi.2))
def iJ {ι:Type u7} (a b:ι) :wL (pr ι) ℚ:=
  (X (some (false,a)) - X (some (false,b))) *
  (X (some (true,a)) - X (some (true,b)))
lemma gn {ι:Type u8} (x:ι → Plane) (a b:ι) :
    yq (d0 x) (iJ a b) = ((AO (x a) (x b)) ^2:vb) := by
  simp only [iJ,BU,AI,aeval_X,d0,
    Option.elim_some,qp,Bool.false_eq_true,xr]
  rw [EuclideanSpace.dist_sq_eq]
  simp only [Fin.sum_univ_two,yt,CE]
  apply Complex.ext <;> simp [-Complex.ofReal_pow] <;> ring
theorem nz {ι:Type u9} [Bc ι]
    (x:ι → Plane) (hx:vf x) :
    ∃ K:yI ℚ (wV ℚ),vD K ∧
      ∃ (ii:K) (ab ad:ι → K),ii^2= -1 ∧
        vf ab ∧ vf ad ∧
        ∀ a b c d, (ab a - ab b) * (ad a - ad b) =
          (ab c - ab d) * (ad c - ad d) ↔ AO (x a) (x b) =AO (x c) (x d) := by
  classical
  let:= CT ι
  let D:= @iJ ι
  let root:wL (pr ι) ℚ:= X none^2+1
  let pairs:= uZ.image (fun t:ι × ι=> D t.1 t.2)
  let quadruples:= uZ.image (fun t: (ι × ι) × (ι × ι) =>
    D t.1.1 t.1.2 - D t.2.1 t.2.2)
  let T:= pairs∪quadruples∪ {root}
  obtain ⟨K,hK,y,hy⟩ := kc T (d0 x)
  let ab:ι → K:= fun a=> y (some (false,a))
  let ad:ι → K:= fun a=> y (some (true,a))
  have he (a b:ι) :yq y (D a b) = (ab a - ab b) * (ad a - ad b) := by
    simp [D,iJ,ab,ad]
  have hp (a b:ι) :D a b∈T:= by
    apply yr.mpr
    left
    apply yr.mpr
    left
    exact vJ.mpr ⟨(a,b),vG _,wF⟩
  have h0 (a b:ι) : (ab a - ab b) * (ad a - ad b) =0 ↔ a=b:= by
    rw [← he,hy _ (hp a b),gn]
    simp [hx.eq_iff]
  have hdist (a b c d:ι) :D a b - D c d∈T:= by
    apply yr.mpr
    left
    apply yr.mpr
    right
    exact vJ.mpr ⟨((a,b),(c,d)),vG _,wF⟩
  have hroot:y none^2+1=0:= by
    have hm:root∈T:= yr.mpr (yM (Finset.mem_singleton_self _))
    have hc:yq (d0 x) root=0:= by
      simp [root,d0,Complex.I_sq]
    simpa [root] using (hy root hm).mpr hc
  refine ⟨K,hK,y none,ab,ad,eq_neg_of_add_eq_zero_left hroot, ?_, ?_, ?_⟩
  · intro a b hab
    apply (h0 a b).mp
    rw [hab,xC,wS]
  · intro a b hab
    apply (h0 a b).mp
    rw [hab,xC,v9]
  · intro a b c d
    rw [← he, ← he]
    have h:= hy _ (hdist a b c d)
    rw [AI,A7,AI,A7,gn,
      gn,Complex.ofReal_inj] at h
    exact h.trans (sq_eq_sq₀ dist_nonneg dist_nonneg)
end WeakPinned.s0
namespace WeakPinned
theorem l0 (P:u0 Plane) (s:vb) (C:u0 P)
    (hne: ∀ e, ((dg P s C).ah e).Nonempty) :
    ∃ K:yI ℚ (wV ℚ),vD K ∧
      ∃ (ii:K) (ab ad:C → K) (t: (am P s).h6 (ck s P.card) C → K),
        ii^2= -1 ∧ vf ab ∧ vf ad ∧
        (∀ e,t e≠0) ∧
        (∀ e y,y∈ (dg P s C).ah e →
          (ab ((dg P s C).aw e)-ab y)*(ad ((dg P s C).aw e)-ad y)=t e) ∧
        (∀ a b c d:C, (ab a-ab b)*(ad a-ad b)=(ab c-ab d)*(ad c-ad d) ↔
          AO a.val.val b.val.val=AO c.val.val d.val.val) := by
  classical
  let x:C → Plane:= fun a=> a.val.val
  have hx:vf x:= wt.comp wt
  obtain ⟨K,hK,ii,ab,ad,hii,ai,aj,hpat⟩ := s0.nz x hx
  choose y hy using hne
  let G:= dg P s C
  let t:= fun e=> (ab (G.aw e)-ab (y e))*(ad (G.aw e)-ad (y e))
  refine ⟨K,hK,ii,ab,ad,t,hii,ai,aj,?_,?_,hpat⟩
  · intro e
    have hxy:G.aw e≠y e:= by intro he; exact G.fm e (he ▸ hy e)
    exact zx (vN.mpr (ai.ne hxy)) (vN.mpr (aj.ne hxy))
  · intro e z hz
    apply (hpat _ _ _ _).mpr
    have hz':= (vm.mp hz).2
    have hy':= (vm.mp (hy e)).2
    have hzdist:= (bI P s e.val z.val).mp hz'
    have hydist:= (bI P s e.val (y e).val).mp hy'
    change AO e.val.val.1 z.val.val=AO e.val.val.1 (y e).val.val
    rw [dist_comm,dist_comm e.val.val.1,hzdist,hydist]
lemma PreparedGraph.qe {V:Type u10} {I:Type u11} [vd V] [vd I] [vh V]
    {G:ct.Fibers V I} {θ γ c η:vb} (h:PreparedGraph V I G θ γ c η) :
    ∀ e, (G.ah e).Nonempty:= by
  intro e
  have hn: (0:vb)<uY V:= by exact_mod_cast (show 0<uY V by have:= h.c9; omega)
  have hh: (0:vb)<(G.ah e).card:= (wJ hn γ).trans (h.oX e)
  exact wa.mp (by exact_mod_cast hh)
theorem jD (hfail: ¬ MainStatement) :
    ∃ c s γ:vb,0<c ∧ c<γ ∧ γ<s ∧ s<1 ∧ 0<Theta s ∧
      ∃ (P:ℕ → u0 Plane) (C: ∀ j,u0 (P j)),
        (∀ j,j<(C j).card) ∧
        (∀ j,PreparedGraph (C j) ((am (P j) s).h6 (ck s (P j).card) (C j))
          (dg (P j) s (C j)) (Theta s) γ c (Theta s/(j+2))) ∧
        ∀ j, ∃ K:yI ℚ (wV ℚ),vD K ∧
          ∃ (ii:K) (ab ad:C j → K) (t: (am (P j) s).h6 (ck s (P j).card) (C j) → K),
            ii^2= -1 ∧ vf ab ∧ vf ad ∧
            (∀ e,t e≠0) ∧
            (∀ e y,y∈ (dg (P j) s (C j)).ah e →
              (ab ((dg (P j) s (C j)).aw e)-ab y)*(ad ((dg (P j) s (C j)).aw e)-ad y)=t e) := by
  obtain ⟨c,s,γ,hc,hcγ,hγs,hs,hθ,P,C,hC,hG⟩ := jv hfail
  refine ⟨c,s,γ,hc,hcγ,hγs,hs,hθ,P,C,hC,hG,?_⟩
  intro j
  obtain ⟨K,hK,ii,ab,ad,t,hii,ai,aj,ht,hfiber,_⟩ :=
    l0 (P j) s (C j) (hG j).qe
  exact ⟨K,hK,ii,ab,ad,t,hii,ai,aj,ht,hfiber⟩
end WeakPinned
end
end
end
end
-- Main
section
section
section
open Filter
namespace WeakPinned
theorem r4:MainStatement:= by
  classical
  by_contra hfail
  obtain ⟨c,s,γ,hc,hcγ,hγs,hs,hθ,P,C,hcard,hG,hmodels⟩ := jD hfail
  choose L hL ii ab ad t hii ai aj ht0 ht using hmodels
  let K:= fun j=> L j
  let (j:ℕ) :vD (K j) := hL j
  have hn:vo (fun j=> (uY (C j):vb)) vw vw:= by
    simpa only [AU,wr] using wR.comp (n7 hcard)
  apply gM (fun j=> dg (P j) s (C j)) (Theta s) γ c
    (fun j=> Theta s/((j:vb)+2)) ab ad ai aj hθ (hc.trans hcγ) (hγs.trans hs) hc hcγ hn
    (nk (Theta s)) (fun j=> by positivity) _ hG t ht
  intro j
  apply zo hθ.le (by norm_num: (0:ℝ)<2)
  have:0≤ (j:vb) := wb j
  linarith
theorem main (s:vb) (hs:0<s) :vo (fun n:ℕ=> F n s) vw (𝓝 0) :=
  r4 s hs
end WeakPinned
end
end
end
end OAI
end


namespace PlanarGraphCounting

open OMA.S_arxiv_1805_08065
open scoped BigOperators

noncomputable def radii (E : Finset Plane) (p : Plane) : Finset ℝ := by
  classical exact E.image (dist p)

theorem radii_mono {E F : Finset Plane} (h : E ⊆ F) (p : Plane) :
    radii E p ⊆ radii F p := by
  classical
  exact Finset.image_subset_image h

noncomputable def mask {k : ℕ} (G : SimpleGraph (Fin (k+1))) (S : Finset (Fin (k+1)))
    (x : Fin (k+1) → Plane) (i j : Fin (k+1)) : ℝ :=
  if i ∈ S ∧ j ∈ S then graphDistance G x i j else 0

noncomputable def patterns {k : ℕ} (G : SimpleGraph (Fin (k+1))) (S : Finset (Fin (k+1)))
    (E : Finset Plane) : Finset (Fin (k+1) → Fin (k+1) → ℝ) := by
  classical exact Finset.univ.image (fun x : Fin (k+1) → ↥E => mask G S (fun i => x i))

lemma mem_patterns {k : ℕ} {G : SimpleGraph (Fin (k+1))} {S : Finset (Fin (k+1))}
    {E : Finset Plane} {y : Fin (k+1) → Fin (k+1) → ℝ} :
    y ∈ patterns G S E ↔ ∃ x : Fin (k+1) → Plane, (∀ i, x i ∈ E) ∧ mask G S x = y := by
  classical
  constructor
  · intro hy
    rcases Finset.mem_image.mp hy with ⟨x, _, h⟩
    exact ⟨fun i => x i, fun i => (x i).property, h⟩
  · rintro ⟨x, hx, h⟩
    exact Finset.mem_image.mpr ⟨fun i => ⟨x i, hx i⟩, Finset.mem_univ _, h⟩

lemma patterns_univ {k : ℕ} (G : SimpleGraph (Fin (k+1))) (E : Finset Plane) :
    (patterns G Finset.univ E : Set _) = graphDistanceSet G E := by
  ext y
  have hm (x : Fin (k+1) → Plane) : mask G Finset.univ x = graphDistance G x := by
    funext i j
    simp [mask]
  simp only [Finset.mem_coe, mem_patterns, hm, graphDistanceSet, Set.mem_image, Set.mem_ofPred_eq]

lemma exists_crossing_walk {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {u v : V} (w : G.Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ a ∈ S, ∃ b ∉ S, G.Adj a b := by
  induction w with
  | nil => exact (hv hu).elim
  | @cons u a v ha _ ih =>
    by_cases h : a ∈ S
    · exact ih h hv
    · exact ⟨u, hu, a, h, ha⟩

lemma patterns_extend {k : ℕ} (G : SimpleGraph (Fin (k+1))) (S : Finset (Fin (k+1)))
    (E F : Finset Plane) (hEF : E ⊆ F) {a b : Fin (k+1)}
    (ha : a ∈ S) (hb : b ∉ S) (hab : G.Adj a b) {d : ℝ}
    (hpin : ∀ p ∈ E, d ≤ ((radii F p).card : ℝ)) :
    (patterns G S E).card * d ≤ ((patterns G (insert b S) F).card : ℝ) := by
  classical
  let P := patterns G S E
  have hRep (u : ↥P) : ∃ f : Fin (k+1) → Plane, (∀ i, f i ∈ E) ∧ mask G S f = u :=
    mem_patterns.mp u.property
  choose rep hrep hre using hRep
  let D (u : ↥P) := radii F (rep u a)
  have hPt (u : ↥P) (r : ↥(D u)) : ∃ p ∈ F, dist (rep u a) p = r :=
    Finset.mem_image.mp r.property
  choose pt hpt hdist using hPt
  let T := Σ u : ↥P, ↥(D u)
  let place (z : T) := Function.update (rep z.1) b (pt z.1 z.2)
  have hplace (z : T) (i : Fin (k+1)) : place z i ∈ F := by
    by_cases hi : i = b
    · subst i
      simpa [place] using hpt z.1 z.2
    · simpa [place, hi] using hEF (hrep z.1 i)
  let out (z : T) : ↥(patterns G (insert b S) F) :=
    ⟨mask G (insert b S) (place z), mem_patterns.mpr ⟨place z, hplace z, rfl⟩⟩
  have held (z : T) {i j : Fin (k+1)} (hi : i ∈ S) (hj : j ∈ S) :
      (out z : Fin (k+1) → Fin (k+1) → ℝ) i j = (z.1 : Fin (k+1) → Fin (k+1) → ℝ) i j := by
    have hib : i ≠ b := fun e => hb (e ▸ hi)
    have hjb : j ≠ b := fun e => hb (e ▸ hj)
    rw [← hre z.1]
    simp [out, mask, place, graphDistance, hi, hj, hib, hjb,
      Finset.mem_insert_of_mem hi, Finset.mem_insert_of_mem hj]
  have hnew (z : T) :
      (out z : Fin (k+1) → Fin (k+1) → ℝ) a b = (z.2 : ℝ) := by
    simpa [out, mask, graphDistance, place, hab, hab.ne, Finset.mem_insert_of_mem ha]
      using hdist z.1 z.2
  have hinj : Function.Injective out := by
    rintro ⟨u, r⟩ ⟨v, t⟩ h
    have huv : u = v := by
      apply Subtype.ext
      funext i j
      by_cases hij : i ∈ S ∧ j ∈ S
      · rw [← held ⟨u, r⟩ hij.1 hij.2, ← held ⟨v, t⟩ hij.1 hij.2, h]
      · rw [← hre u, ← hre v]
        simp [mask, hij]
    subst v
    have hrt : r = t := Subtype.ext (by rw [← hnew ⟨u, r⟩, ← hnew ⟨u, t⟩, h])
    subst t
    rfl
  have hcard := Fintype.card_le_of_injective out hinj
  have hcount : (∑ u : ↥P, (D u).card) ≤ (patterns G (insert b S) F).card := by
    simpa [T, Fintype.card_sigma] using hcard
  calc
    (patterns G S E).card * d = ∑ _ : ↥P, d := by simp [P, nsmul_eq_mul]
    _ ≤ ∑ u : ↥P, ((D u).card : ℝ) := Finset.sum_le_sum (fun u _ => hpin (rep u a) (hrep u a))
    _ ≤ ((patterns G (insert b S) F).card : ℝ) := by exact_mod_cast hcount

-- Grow a connected set of vertices one at a time.
lemma graph_count_from_layers {k : ℕ} (G : SimpleGraph (Fin (k+1))) (hG : G.Connected)
    (F : ℕ → Finset Plane) (h0 : (F 0).Nonempty)
    (hsub : ∀ j < k, F j ⊆ F (j+1)) {d : ℝ} (hd : 0 ≤ d)
    (hpin : ∀ j < k, ∀ p ∈ F j, d ≤ ((radii (F (j+1)) p).card : ℝ)) :
    d ^ k ≤ ((graphDistanceSet G (F k)).ncard : ℝ) := by
  classical
  have step (j : ℕ) (hj : j ≤ k) : ∃ S : Finset (Fin (k+1)), S.card = j+1 ∧
      d ^ j ≤ ((patterns G S (F j)).card : ℝ) := by
    induction j with
    | zero =>
      obtain ⟨p, hp⟩ := h0
      let S : Finset (Fin (k+1)) := {0}
      have hh : (patterns G S (F 0)).Nonempty :=
        ⟨_, mem_patterns.mpr ⟨fun _ => p, fun _ => hp, rfl⟩⟩
      exact ⟨S, by simp [S], by simpa using (show (1 : ℝ) ≤ (patterns G S (F 0)).card by exact_mod_cast hh.card_pos)⟩
    | succ j ih =>
      have hj' : j < k := by omega
      obtain ⟨S, hS, hcs⟩ := ih (by omega)
      have hSpos : S.Nonempty := Finset.card_pos.mp (by omega)
      have hfull : S ≠ Finset.univ := by
        intro h
        rw [h] at hS
        simp at hS
        omega
      obtain ⟨u, hu⟩ := hSpos
      obtain ⟨v, hv⟩ : ∃ v, v ∉ S := by
        contrapose! hfull
        exact Finset.eq_univ_of_forall hfull
      obtain ⟨w⟩ := hG u v
      obtain ⟨a, ha, b, hb, hab⟩ := exists_crossing_walk w hu hv
      refine ⟨insert b S, by rw [Finset.card_insert_of_notMem hb, hS], ?_⟩
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right hcs hd).trans
        (patterns_extend G S (F j) (F (j+1)) (hsub j hj') ha hb hab (hpin j hj'))
  obtain ⟨S, hS, hs⟩ := step k le_rfl
  have hU : S = Finset.univ := (Finset.card_eq_iff_eq_univ S).mp (by simpa using hS)
  rw [hU] at hs
  rw [← patterns_univ, Set.ncard_coe_finset]
  exact hs

-- Light pairs with the same first endpoint and the same radius have bounded multiplicity.
lemma pin_of_light_pairs (Q : Finset Plane) (hQ : 2 ≤ Q.card)
    (L : Finset (Plane × Plane)) (hL : L ⊆ Q.offDiag)
    (hsize : (Q.card : ℝ) * (Q.card - 1) / 2 < (L.card : ℝ))
    (r : ℝ) (hr : 0 < r)
    (hfiber : ∀ {p y}, (p, y) ∈ L →
      (((Q.erase p).filter (fun z => dist p z = dist p y)).card : ℝ) ≤ r) :
    ∃ p ∈ Q, (Q.card : ℝ) / (4*r) ≤ ((radii Q p).card : ℝ) := by
  classical
  let row (p : Plane) := Q.filter (fun y => (p,y) ∈ L)
  let embed (p : Plane) : Plane ↪ Plane × Plane := ⟨Prod.mk p, fun _ _ h => congrArg Prod.snd h⟩
  have hsub : L ⊆ Q.biUnion (fun p => (row p).map (embed p)) := by
    rintro ⟨p,y⟩ hy
    have hp := Finset.mem_offDiag.mp (hL hy)
    exact Finset.mem_biUnion.mpr ⟨p,hp.1,
      Finset.mem_map.mpr ⟨y, Finset.mem_filter.mpr ⟨hp.2.1, hy⟩, rfl⟩⟩
  have nR : (2:ℝ) ≤ Q.card := by exact_mod_cast hQ
  have hsum : L.card ≤ ∑ p ∈ Q, (row p).card := by
    exact (Finset.card_le_card hsub).trans (by simpa using
      (Finset.card_biUnion_le (s := Q) (t := fun p => (row p).map (embed p))))
  obtain ⟨p, hp, hpmax⟩ := Finset.exists_max_image Q (fun p => (row p).card)
    (Finset.card_pos.mp (by omega : 0 < Q.card))
  have hmax : L.card ≤ Q.card * (row p).card := by
    refine hsum.trans ?_
    simpa using Finset.sum_le_sum (fun p' hp' => hpmax p' hp')
  have hrow : ((Q.card : ℝ) - 1)/2 < ((row p).card : ℝ) := by
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg Q.card)
    calc
      (Q.card : ℝ) * ((Q.card - 1)/2) = (Q.card : ℝ) * (Q.card - 1)/2 := by ring
      _ < (L.card : ℝ) := hsize
      _ ≤ (Q.card : ℝ) * (row p).card := by exact_mod_cast hmax
  have hrepl : (row p).card = ∑ a ∈ radii Q p, ((row p).filter (fun y => dist p y = a)).card :=
    Finset.card_eq_sum_card_fiberwise (fun y hy => Finset.mem_image_of_mem _ (Finset.mem_filter.mp hy).1)
  have hbound (a : ℝ) : (((row p).filter (fun y => dist p y = a)).card : ℝ) ≤ r := by
    by_cases h : ((row p).filter (fun y => dist p y = a)).Nonempty
    · obtain ⟨y, hy⟩ := h
      obtain ⟨hyrow, hyEq⟩ := Finset.mem_filter.mp hy
      refine le_trans ?_ (hfiber (Finset.mem_filter.mp hyrow).2)
      exact_mod_cast Finset.card_le_card (fun z hz => by
        obtain ⟨hzrow, hzEq⟩ := Finset.mem_filter.mp hz
        obtain ⟨_, hzQ, hne⟩ := Finset.mem_offDiag.mp (hL (Finset.mem_filter.mp hzrow).2)
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne.symm, hzQ⟩, hzEq.trans hyEq.symm⟩)
    · simp [Finset.not_nonempty_iff_eq_empty.mp h, hr.le]
  have hcard : ((row p).card : ℝ) ≤ (radii Q p).card * r := by
    rw [hrepl, Nat.cast_sum]
    calc
      _ ≤ ∑ _ ∈ radii Q p, r := Finset.sum_le_sum (fun a _ => hbound a)
      _ = _ := by simp [nsmul_eq_mul]
  refine ⟨p, hp, (div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith

noncomputable def good (d : ℝ) (Q : Finset Plane) : Finset Plane := by
  classical exact Q.filter (fun p => d ≤ ((radii Q p).card : ℝ))

lemma mem_good {d : ℝ} {Q : Finset Plane} {p : Plane} :
    p ∈ good d Q ↔ p ∈ Q ∧ d ≤ ((radii Q p).card : ℝ) := by
  classical
  exact Finset.mem_filter

lemma card_good (d : ℝ) (Q : Finset Plane)
    (h : ∀ B ⊆ Q, (Q.card : ℝ)/2 ≤ B.card → ∃ p ∈ B, d ≤ ((radii B p).card : ℝ)) :
    (Q.card : ℝ)/2 ≤ (good d Q).card := by
  classical
  by_contra! hn
  let B := Q.filter (fun p => ¬d ≤ ((radii Q p).card : ℝ))
  have hB : B ⊆ Q := Finset.filter_subset _ _
  have hc : (good d Q).card + B.card = Q.card := Finset.card_filter_add_card_filter_not _
  have hcR : ((good d Q).card : ℝ) + B.card = Q.card := by exact_mod_cast hc
  obtain ⟨p, hp, hd⟩ := h B hB (by linarith)
  exact (Finset.mem_filter.mp hp).2 (hd.trans (by exact_mod_cast Finset.card_le_card (radii_mono hB p)))

noncomputable def shrink (d : ℝ) (E : Finset Plane) : ℕ → Finset Plane
  | 0 => E
  | j+1 => good d (shrink d E j)

lemma shrink_subset (d : ℝ) (E : Finset Plane) (j : ℕ) : shrink d E j ⊆ E := by
  induction j with
  | zero => exact fun _ h => h
  | succ j ih => exact fun _ h => ih (mem_good.mp h).1

-- Iosevich–Passant (arXiv:1805.08065), and Proposition 2 of arXiv:2611.32669.
lemma graph_count_of_pins {k : ℕ} (G : SimpleGraph (Fin (k+1))) (hG : G.Connected)
    (E : Finset Plane) (hE : E.Nonempty) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ Q ⊆ E, (E.card : ℝ)/2^k ≤ Q.card → ∃ p ∈ Q, d ≤ ((radii Q p).card : ℝ)) :
    d ^ k ≤ ((graphDistanceSet G E).ncard : ℝ) := by
  have hcards (j : ℕ) (hj : j ≤ k) : (E.card : ℝ)/2^j ≤ (shrink d E j).card := by
    induction j with
    | zero => simp [shrink]
    | succ j ih =>
      rw [pow_succ, ← div_div]
      refine (div_le_div_of_nonneg_right (ih (by omega)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
      apply card_good
      intro B hB hcard
      have hh : (E.card : ℝ)/2^k ≤ (shrink d E j).card/2 := by
        refine le_trans ?_ (div_le_div_of_nonneg_right (ih (by omega)) (by norm_num))
        rw [div_div, ← pow_succ]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
          (pow_le_pow_right₀ (by norm_num) hj)
      exact h B (hB.trans (shrink_subset d E j)) (hh.trans hcard)
  let F (j : ℕ) := shrink d E (k-j)
  have h0 : (F 0).Nonempty := by
    have hh : (0:ℝ) < (F 0).card := by
      simpa [F] using (lt_of_lt_of_le
        (div_pos (Nat.cast_pos.mpr hE.card_pos) (by positivity)) (hcards k le_rfl))
    exact Finset.card_pos.mp (by exact_mod_cast hh)
  have hstep (j : ℕ) (hj : j < k) : F j = good d (F (j+1)) := by
    dsimp [F]
    rw [show k-j = k-(j+1)+1 by omega]
    rfl
  simpa [F, shrink] using graph_count_from_layers G hG F h0
    (fun j hj p hp => (mem_good.mp ((hstep j hj) ▸ hp)).1) hd
    (fun j hj p hp => (mem_good.mp ((hstep j hj) ▸ hp)).2)


-- Grow the observed graph patterns from a uniform bound for individual pins.
lemma graph_bound_from_weak_pins
    (pins : ∀ s : ℝ, 0 < s → ∃ A : ℝ, 0 < A ∧ ∀ Q : Finset Plane, Q.Nonempty →
      ∃ p ∈ Q, (Q.card : ℝ) ≤ A * (Q.card : ℝ) ^ s * (radii Q p).card) :
    ∀ k : ℕ, 1 ≤ k → ∀ G : SimpleGraph (Fin (k + 1)), G.Connected →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ E : Finset Plane,
        (E.card : ℝ) ^ k ≤ C * (E.card : ℝ) ^ ε * ((graphDistanceSet G E).ncard : ℝ) := by
  intro k hk G hG ε hε
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  let s := ε / (k : ℝ)
  have hs : 0 < s := div_pos hε hkR
  obtain ⟨A, hA, hA'⟩ := pins s hs
  let B := A * (2 : ℝ)^k
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B^k, pow_pos hB _, fun E => ?_⟩
  by_cases hE : E.Nonempty
  · have hn : (0 : ℝ) < E.card := by exact_mod_cast hE.card_pos
    have hD : 0 < B * (E.card : ℝ)^s := by positivity
    let d := (E.card : ℝ) / (B * (E.card : ℝ)^s)
    have hpin (Q : Finset Plane) (hQE : Q ⊆ E)
        (hQ : (E.card : ℝ)/2^k ≤ Q.card) :
        ∃ p ∈ Q, d ≤ ((radii Q p).card : ℝ) := by
      have hq : (0 : ℝ) < Q.card := (div_pos hn (by positivity)).trans_le hQ
      obtain ⟨p, hp, h⟩ := hA' Q (Finset.card_pos.mp (by exact_mod_cast hq))
      refine ⟨p, hp, (div_le_iff₀ hD).2 ?_⟩
      have hpow : (Q.card : ℝ)^s ≤ (E.card : ℝ)^s :=
        Real.rpow_le_rpow hq.le (by exact_mod_cast Finset.card_le_card hQE) hs.le
      calc
        (E.card : ℝ) ≤ (Q.card : ℝ) * 2^k := (div_le_iff₀ (by positivity)).1 hQ
        _ ≤ (A * (Q.card : ℝ)^s * (radii Q p).card) * 2^k := by gcongr
        _ ≤ (A * (E.card : ℝ)^s * (radii Q p).card) * 2^k := by gcongr
        _ = (radii Q p).card * (B * (E.card : ℝ)^s) := by dsimp [B]; ring
    have hcnt := graph_count_of_pins G hG E hE (d := d) (div_nonneg hn.le hD.le) hpin
    have hsk : s * (k : ℝ) = ε := div_mul_cancel₀ _ hkR.ne'
    dsimp [d] at hcnt
    rw [div_pow, mul_pow, ← Real.rpow_mul_natCast hn.le, hsk] at hcnt
    exact (div_le_iff₀ (by positivity)).mp hcnt |>.trans_eq (by ring)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hE, Finset.card_empty, Nat.cast_zero,
      zero_pow (by omega : k ≠ 0)]
    positivity

end PlanarGraphCounting

namespace PlanarGraphCounting
open OMA.S_arxiv_1805_08065 Filter
open scoped Topology

-- OpenAI, The weak pinned planar distance theorem (2026), on the fraction of rich pairs.
lemma weak_pins (s : ℝ) (hs : 0 < s) :
    ∃ A : ℝ, 0 < A ∧ ∀ Q : Finset Plane, Q.Nonempty →
      ∃ p ∈ Q, (Q.card : ℝ) ≤ A * (Q.card : ℝ)^s * (radii Q p).card := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((OAI.WeakPinned.main s hs).eventually
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1/2)))
  let M := max N 2
  let A : ℝ := max 4 (M : ℝ)
  have hA : (4 : ℝ) ≤ A := le_max_left _ _
  refine ⟨A, (by norm_num : (0:ℝ) < 4).trans_le hA, fun Q hQ => ?_⟩
  have hq1 : (1 : ℝ) ≤ Q.card := by exact_mod_cast hQ.card_pos
  by_cases hM : M ≤ Q.card
  · have h2 : 2 ≤ Q.card := (le_max_right N 2).trans hM
    have h2r : (2 : ℝ) ≤ Q.card := by exact_mod_cast h2
    let R := OAI.WeakPinned.richPairs Q s
    let L := Q.offDiag \ R
    have hR : R ⊆ Q.offDiag := OAI.WeakPinned.richPairs_subset_offDiag Q s
    have hd : 0 < (Q.card : ℝ) * ((Q.card : ℝ) - 1) :=
      mul_pos (by linarith) (by linarith)
    have hh := (OAI.WeakPinned.fraction_le_F Q s h2).trans_lt
      (hN _ ((le_max_left N 2).trans hM))
    change ((R.card : ℝ) / ((Q.card : ℝ) * (Q.card - 1))) < 1/2 at hh
    have hr := (div_lt_iff₀ hd).mp hh
    have hf : (Q.offDiag.card : ℝ) = (Q.card : ℝ) * (Q.card - 1) := by
      rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
      ring
    have hc : (Q.card : ℝ) * (Q.card - 1) / 2 < (L.card : ℝ) := by
      have hsd := Finset.card_sdiff_of_subset hR
      dsimp [L]
      rw [hsd, Nat.cast_sub (Finset.card_le_card hR), hf]
      linarith
    have hrad : 0 < (Q.card : ℝ)^s := Real.rpow_pos_of_pos (by positivity) _
    obtain ⟨p, hp, hpin⟩ := pin_of_light_pairs Q h2 L Finset.sdiff_subset hc _ hrad (by
      intro p y hy
      have hmem := Finset.mem_sdiff.mp hy
      obtain ⟨hp, hy, hne⟩ := Finset.mem_offDiag.mp hmem.1
      have hnot : ¬ (Q.card : ℝ)^s ≤ (OAI.WeakPinned.k Q p y : ℝ) :=
        fun h => hmem.2 (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hy⟩, hne, h⟩)
      simpa only [OAI.WeakPinned.k, OAI.WeakPinned.distanceFiber, dist_comm p] using
        (lt_of_not_ge hnot).le)
    refine ⟨p, hp, ?_⟩
    calc
      (Q.card : ℝ) ≤ (radii Q p).card * (4 * (Q.card : ℝ)^s) :=
        (div_le_iff₀ (by positivity)).mp hpin
      _ = 4 * (Q.card : ℝ)^s * (radii Q p).card := by ring
      _ ≤ A * (Q.card : ℝ)^s * (radii Q p).card := by gcongr
  · obtain ⟨p,hp⟩ := hQ
    have hr : (1 : ℝ) ≤ (radii Q p).card := by
      exact_mod_cast (Finset.card_pos.mpr
        ⟨dist p p, Finset.mem_image_of_mem (dist p) hp⟩ : 0 < (radii Q p).card)
    have hs' := Real.one_le_rpow hq1 hs.le
    refine ⟨p,hp, ?_⟩
    calc
      (Q.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_of_lt (not_le.mp hM))
      _ ≤ A := le_max_right _ _
      _ = A * 1 * 1 := by ring
      _ ≤ A * (Q.card : ℝ)^s * (radii Q p).card := by gcongr

end PlanarGraphCounting

-- Problem: arxiv-1805.08065
-- Credit: @apullin
theorem OMA.solution : type_of% @OMA.S_arxiv_1805_08065.main := by
  exact PlanarGraphCounting.graph_bound_from_weak_pins PlanarGraphCounting.weak_pins
