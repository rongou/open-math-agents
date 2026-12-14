import FormalConjectures.ErdosProblems.«604»
import Mathlib

/-! The Katz–Tardos bound follows from uniform decay of large pinned distance classes. -/

-- Problem: Erdos604.erdos_604.variants.katz_tardos (known)
-- Credit: @apullin
--
-- Planar estimate adapted from OpenAI, The weak pinned planar distance theorem (2026).
-- https://github.com/openai/math/tree/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Geometry/PinnedDistances
-- Lean 4.33.1 compatibility: MendozaLab/erdos-experiments, revision 09f72c57ed2d98906b9cf03bff2091f6fe73807f.
-- Copyright OpenAI and contributors, Apache License, Version 2.0.
-- The planar proof uses shortened names to fit the standalone file size limit.

open _root_ renaming Real → xR, Complex → xC

noncomputable section

open Classical renaming propDecidable → Jb
open Complex renaming norm_real → qB,
 exp → q3,
 I → wp,
 abs_re_le_norm → wL,
 abs_im_le_norm → wM,
 sub_re → WG,
 sub_im → WH
open ENNReal renaming ofReal → zU,
 toReal_ofReal → jq,
 ofReal_ne_top → jA,
 ofReal_le_ofReal → j7,
 ofReal_sum_of_nonneg → JT,
 ofReal_coe_nnreal → J7,
 ofReal_mul → qn,
 toReal_ofReal' → qv,
 ofReal_toReal → qK,
 toReal_eq_toReal_iff' → qP,
 toReal_mono → q2,
 ofReal_div_of_pos → wh,
 ofReal_one → Wc,
 toReal_inv → Wh,
 coe_ne_top → Wl
open False renaming elim → wW
open Filter renaming Tendsto → zv,
 atTop → zG,
 eventually_ge_atTop → z1,
 eventually_gt_atTop → Jo,
 eventually_atTop → qR,
 tendsto_atTop_add_const_right → qS,
 eventually_lt_of_limsup_lt → q7,
 isCoboundedUnder_le_of_le → wj,
 eventually_all → wU
open Filter.Eventually renaming of_forall → zH
open Finset renaming univ → zb,
 sum_congr → ze,
 sum_le_sum → zf,
 sum_add_distrib → zh,
 mul_sum → zl,
 mem_filter → zp,
 sum_nonneg → zq,
 sum_sub_distrib → zy,
 sum_mul → zz,
 sum_comm → zA,
 mem_univ → zJ,
 mem_image → zL,
 card_univ → zN,
 mem_inter → zO,
 card_image_of_injective → zP,
 card_le_card → z0,
 sum_const → z4,
 univ_inter → z5,
 card_pos → z9,
 sum_filter → ja,
 abs_sum_le_sum_abs → jc,
 sum_const_zero → jd,
 univ_nonempty_iff → je,
 card_le_univ → jf,
 sum_le_sum_of_subset_of_nonneg → jg,
 not_nonempty_iff_eq_empty → jh,
 sum_eq_zero → jm,
 disjoint_left → jw,
 card_erase_of_mem → jy,
 mem_product → jF,
 sum_div → jJ,
 mem_erase → jL,
 one_lt_card → j6,
 mem_biUnion → j8,
 subset_univ → j9,
 sum_singleton → Ja,
 filter_mem_eq_inter → Jp,
 sum_ite_mem → Jt,
 mem_singleton → JA,
 single_le_sum → JB,
 eq_of_subset_of_card_le → JJ,
 mem_union → JN,
 sum_eq_single → J6,
 subset_union_right → J9,
 inter_subset_left → qf,
 sum_compl_add_sum → qg,
 subset_union_left → qh,
 prod_ne_zero_iff → ql,
 exists_max_image → qo,
 one_le_card → qp,
 mem_of_mem_erase → qq,
 sum_subset → qC,
 exists_card_eq → qM,
 sum_ite_irrel → qU,
 card_le_one → we,
 inter_subset_right → wi,
 exists_min_image → wC,
 mem_compl → wG,
 ne_of_mem_erase → wN,
 range → wR,
 measurable_sum → wS,
 filter_subset → wZ,
 add_sum_erase → w0,
 offDiag_card → w7,
 card_ne_zero → w8,
 ext → Wn,
 card_compl → Wq,
 sum_nonpos → Wr,
 mem_range → Wy,
 sum_boole → Wz,
 sum_empty → WB,
 card → WD,
 sum_smul → WF
open Fintype renaming card → za,
 sum_prod_type → z6,
 card_pos_iff → jb,
 card_coe → wI,
 ofFinite → WA
open Function renaming Injective → zg,
 comp_def → jk,
 Periodic → Ji,
 comp_apply → Wa
open HasOuterApproxClosed renaming tendsto_lintegral_apprSeq → Jz
open Int renaming lt_floor_add_one → JD,
 toNat_of_nonpos → qc,
 floor_le → wb
open IsClosed renaming inter → w1
open Measurable renaming ite → qE
open MeasurableSet renaming iInter → jp,
 univ → qk,
 iUnion → qT,
 inter → w4,
 const → w5
open MeasureTheory renaming ProbabilityMeasure → zj,
 Measure → zm,
 IsProbabilityMeasure → zo,
 integrable_finsetSum → zt,
 Integrable → zx,
 integral_const_mul → zI,
 integral_finsetSum → zK,
 integrable_const → zM,
 NullSingletonClass → zR,
 setIntegral_eq_integral_of_forall_compl_eq_zero → jr,
 integral_map_of_stronglyMeasurable → jC,
 integral_congr_ae → jD,
 integrable_zero → jG,
 ofReal_integral_eq_lintegral_ofReal → jN,
 integrable_indicator_iff → jQ,
 integral_const → jT,
 integral_nonneg → jV,
 integrableOn_const → jY,
 norm_integral_le_integral_norm → j3,
 integral_indicator → j5,
 measure_ne_top → Jg,
 IsFiniteMeasure → Jj,
 integrable_comp_sub_left → JG,
 integral_mul_const → JU,
 measureReal_def → JZ,
 integral_sub_left_eq_self → J8,
 measure_eq_measure_of_null_sdiff → qu,
 integral_smul_measure → qF,
 lintegral_eq_lintegral_meas_lt → qJ,
 measurePreserving_add_right → q0,
 measurePreserving_add_left → q9,
 lintegral_smul_measure → wP,
 SFinite → Wm
open Metric renaming closedBall → J2,
 isClosed_closedBall → q6,
 mem_ball → WE
open Module renaming finrank → jI,
 finrank_pos → We
open Multiset renaming map_add → wD,
 sum_add → wE,
 map_map → wF,
 mem_map → Wx
open NNReal renaming coe_one → w3
open Nat renaming cast_nonneg → z8,
 cast_sub → Ju,
 cast_one → qe
open Ne renaming symm → qQ
open NumberField renaming InfinitePlace → zC,
 FinitePlace → JM
open OnePoint renaming some → z3,
 isOpenEmbedding_coe → jS,
 infty → Jd,
 isOpen_compl_image_coe → qw,
 infty_notMem_image_coe → qx,
 isOpen_image_coe → wf,
 compl_range_coe → wk,
 continuous_coe → wu,
 rec → Ws
open Or renaming inr → qY,
 inl → Wd
open Pi renaming add_apply → jB,
 sub_apply → Wu,
 div_apply → Ww
open Prod renaming fst → j0,
 snd → JC,
 map → qr,
 instMeasurableSingletonClass → qs,
 ext → ww
open Prod.mk renaming injEq → Wk
open Real renaming log → zn,
 exp → zB,
 norm_eq_abs → zF,
 rpow_le_rpow_of_exponent_le → z7,
 rpow_pos_of_pos → jx,
 log_pos → Je,
 exp_pos → Jf,
 volume_Ioc → Jm,
 exp_ne_zero → Jq,
 rpow_one → Jv,
 log_mul → JI,
 rpow_nonneg → JO,
 tendsto_log_atTop → JQ,
 log_le_log → JW,
 exp_log → JY,
 dist_eq → J1,
 rpow_le_rpow → qD,
 log_exp → qI,
 rpow_add → qW,
 volume_Icc → qZ,
 exp_le_exp → q1,
 exp_add → wd,
 exp_zero → wx,
 one_le_rpow → wJ,
 sin_sq_add_cos_sq → wK,
 exp_nonneg → wT,
 cos → wX,
 sin → wY,
 log_zpow → Wi,
 pi → Wp,
 exp_sub → Wv
open Set renaming indicator_apply → jO,
 Ioc → Jc,
 mem_ofPred_eq → JF,
 Icc → JP,
 ofPred_forall → J3,
 ofPred_exists → qy,
 indicator → qV,
 ofPred_and → wg,
 mem_Ioc → wv,
 range → wQ,
 Ioi → Wo,
 Nonempty → Wt
open Subtype renaming val_injective → jj,
 val → js,
 ext → qd
open TopologicalSpace renaming PseudoMetrizableSpace → zQ
open Topology renaming IsOpenEmbedding → JH
open _root_ renaming mul_le_mul_of_nonneg_left → zc,
 Finset → zd,
 DecidableEq → zi,
 Fintype → zk,
 Measurable → zr,
 mul_le_mul_of_nonneg_right → zs,
 MeasurableSpace → zu,
 NumberField → zD,
 measurable_const → zE,
 div_le_div_of_nonneg_right → zS,
 sub_ne_zero → zT,
 measurable_of_finite → zV,
 abs_of_nonneg → zW,
 tendsto_const_nhds → zX,
 measurable_fst → zY,
 MeasurableSingletonClass → zZ,
 measurable_snd → z2,
 div_le_iff₀ → ji,
 le_add_of_nonneg_right → jn,
 lt_of_not_ge → jo,
 BorelSpace → jt,
 nsmul_eq_mul → ju,
 measurableSet_eq_fun → jv,
 tendsto_natCast_atTop_atTop → jz,
 le_div_iff₀ → jE,
 MeasurableSet → jH,
 div_eq_mul_inv → jK,
 le_antisymm → jM,
 measurableSet_Ioc → jP,
 le_of_not_gt → jR,
 continuous_snd → jU,
 eventually_lt_nhds → jW,
 measurableSet_setOfPred → jX,
 measurableSet_le → jZ,
 measurable_id → j1,
 le_max_right → j2,
 mul_nonpos_of_nonneg_of_nonpos → j4,
 continuous_fst → Jh,
 max_eq_left → Jk,
 div_lt_iff₀ → Jl,
 le_max_left → Jn,
 max_eq_right → Jr,
 abs_sub_comm → Js,
 tendsto_rpow_atTop → Jw,
 isClosed_iUnion_of_finite → Jx,
 sub_eq_add_neg → Jy,
 mul_le_mul_iff_left₀ → JE,
 smul_eq_mul → JK,
 measurable_of_countable → JL,
 tendsto_rpow_neg_atTop → JR,
 tendsto_inv_atTop_zero → JS,
 min_le_left → JV,
 isClosed_iInter → JX,
 div_le_div_iff₀ → J0,
 measurableSet_Icc → J4,
 not_false_eq_true → J5,
 div_le_div_of_nonneg_left → qa,
 measurable_pi_apply → qb,
 sub_sub_sub_cancel_right → qi,
 Continuous → qj,
 measure_Icc_lt_top → qm,
 tendsto_zero_iff_abs_tendsto_zero → qt,
 measurableSet_Iic → qA,
 norm_pos_iff → qG,
 le_of_not_ge → qH,
 le_add_of_nonneg_left → qL,
 squeeze_zero → qN,
 continuous_const → qO,
 mul_ne_zero → qX,
 le_abs_self → q4,
 tendsto_nhds_unique → q5,
 abs_abs_sub_abs_le_abs_sub → q8,
 min_le_right → wa,
 zpow_natCast → wc,
 measurable_pi_iff → wl,
 measurableSet_Ioi → wm,
 measurable_to_countable' → wn,
 integrableOn_exp_mul_Ioi → wo,
 not_true_eq_false → wq,
 one_div_le_one_div_of_le → wr,
 le_of_tendsto_of_tendsto → ws,
 norm_nonneg → wt,
 sq_pos_of_pos → wy,
 DecidablePred → wz,
 mul_div_assoc → wA,
 gt_mem_nhds → wB,
 norm_ne_zero_iff → wH,
 mul_lt_mul_of_pos_left → wO,
 IsClosed → wV,
 sub_neg_eq_add → w2,
 neg_one_mul → w6,
 div_le_div₀ → w9,
 sub_eq_zero → Wb,
 continuous_id → Wf,
 abs_of_nonpos → Wg,
 tendsto_order → Wj,
 BddAbove → WC
open intervalIntegral renaming integral_of_le → jl,
 integral_const → qz

-- Planar distance estimate adapted from OpenAI, The weak pinned planar distance theorem (2026).
-- https://github.com/openai/math/tree/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Geometry/PinnedDistances
-- Lean 4.33 compatibility work: MendozaLab/erdos-experiments, commit 09f72c57ed2d98906b9cf03bff2091f6fe73807f.
-- Copyright OpenAI and contributors. Licensed under the Apache License, Version 2.0.

section
namespace OAI

open Filter
open scoped Topology

namespace WeakPinned
abbrev Plane:=EuclideanSpace xR (Fin 2)

def distanceFiber (P: zd Plane) (x y: Plane): zd Plane:=
 (P.erase x).filter (fun z=>dist z x=dist y x)

def k (P: zd Plane) (x y: Plane): ℕ:=
 (distanceFiber P x y).card

def richPairs (P: zd Plane) (s: xR): zd (Plane × Plane):=
 (P ×ˢ P).filter (fun xy=>xy.1≠xy.2∧
  (P.card: xR) ^ s<=(k P xy.1 xy.2: xR))

def pairFraction (P: zd Plane) (s: xR): xR:=
 (richPairs P s).card/((P.card: xR)*((P.card: xR) - 1))

def F (n: ℕ) (s: xR): xR:=
 if 2<=n then sSup {a: xR | ∃ P: zd Plane,P.card=n∧a=pairFraction P s}
 else 0

def distances (P: zd Plane) (x: Plane): zd xR:=
 (P.erase x).image (fun y=>dist y x)

def badPins (P: zd Plane) (ε: xR): zd Plane:=
 P.filter (fun x=>((distances P x).card: xR)<(P.card: xR) ^ (1 - ε))

def badPinFraction (P: zd Plane) (ε: xR): xR:=
 (badPins P ε).card/(P.card: xR)

def B (n: ℕ) (ε: xR): xR:=
 if 0<n then sSup {a: xR | ∃ P: zd Plane,P.card=n∧a=badPinFraction P ε}
 else 0


def MainStatement: Prop:=
 ∀ s: xR,0<s → zv (fun n: ℕ=>F n s) zG (nhds 0)

end WeakPinned

end OAI
end

section
namespace OAI

universe u1 u2 u3

open scoped BigOperators Topology ENNReal
open Filter MeasureTheory
namespace WeakPinned.Bounded

variable {I: Type u1} {X: Type u2} [zk I] [zu X] [zZ X]

def YS (w: I → xR) (U: I → X): zm X:=
 ∑ i,zU (w i) • zm.dirac (U i)

omit [zZ X] in
lemma finiteLaw_univ (w: I → xR) (U: I → X) (hw: ∀ i,0<=w i):
  YS w U Set.univ=zU (∑ i,w i):=by
 simp [YS,zm.finsetSum_apply,JT (fun i _=>hw i)]

omit [zZ X] in
lemma QS (w: I → xR) (U: I → X)
  (hw: ∀ i,0<=w i) (hW: ∑ i,w i=1): zo (YS w U):=by
 constructor
 rw [finiteLaw_univ w U hw,hW,Wc]

lemma QL (w: I → xR) (U: I → X) (hw: ∀ i,0<=w i) (f: X → xR):
   ∫ x,f x ∂ YS w U=∑ i,w i*f (U i):=by
 rw [YS,integral_finsetSum_measure]
 · simp only [qF,integral_dirac,jq (hw _),JK]
 · intro i _
   exact (integrable_dirac (by simp)).smul_measure jA

lemma finiteLaw_ae (w: I → xR) (U: I → X) {p: X → Prop}
   (hp: ∀ i,w i≠0 → p (U i)): ∀ᵐ x ∂ YS w U,p x:=by
 rw [YS,ae_finsetSum_measure_iff]
 intro i _
 by_cases h: w i=0
 · simp [h]
 · exact zm.ae_smul_measure (by simpa only [ae_dirac_eq,Filter.eventually_pure] using hp i h) _

omit [zZ X] in
lemma zd9 {Y: Type u3} [zu Y] (w: I → xR) (U: I → X)
  (f: X → Y) (hf: zr f): (YS w U).map f=YS w (f ∘ U):=by
 simp only [YS,zm.map_finset_sum' hf.aemeasurable,
  zm.map_smul,zm.map_dirac' hf,jk]

def zdS (w: I → xR) (U: I → X) (hw: ∀ i,0<=w i) (hW: ∑ i,w i=1):
 zj X:=⟨YS w U,QS w U hw hW⟩

end WeakPinned.Bounded

end OAI
end

section
namespace OAI

universe u1 u2 u3 u4 u5

open MeasureTheory Filter
open scoped Topology
namespace WeakPinned.Bounded

lemma zaV {X: Type u1} [zu X] (μ: zm X) [Jj μ]
  (f: X → xR) (hf: zr f) (hbound: ∀ x,‖f x‖<=1): zx f μ:=by
 exact (zM (1:xR)).mono' hf.aestronglyMeasurable (zH hbound)

variable {Ω: Type u2} {E: Type u3} {X: Type u4} {Y: Type u5} [zu Ω] [zu E]
 [zu X] [zu Y]

lemma zby (Q: zm E) (μ: zm X)
   [zo Q] [zo μ]
   (f: E × X → xR) (hf: zr f) (hbound: ∀ p,‖f p‖<=1)
   (s: Set E) (hs: jH s):
   (∫ e in s,∫ x,f (e,x) ∂ μ ∂ Q)=
    ∫ p,(s ×ˢ Set.univ).indicator f p ∂ Q.prod μ:=by
 have hi:=zaV (Q.prod μ) f hf hbound
 rw [integral_prod _ (hi.indicator (hs.prod qk))]
 rw [← j5 hs]
 apply jD
 filter_upwards [] with e
 by_cases he: e∈s
 · simp [Set.indicator_of_mem,he]
 · simp [Set.indicator_of_notMem,he]

lemma conditional_integral_eq
   (R: zm Ω) (Q: zm E) (μ: zm X) (ν: zm Y)
   [zo R] [zo Q]
   [zo μ] [zo ν]
   (e: Ω → E) (z: Ω → X) (w: Ω → Y)
   (he: zr e) (hz: zr z) (hw: zr w)
   (hmz: R.map (fun r=>(e r,z r))=Q.prod μ)
   (hmw: R.map (fun r=>(e r,w r))=Q.prod ν)
   (f: E × X → xR) (g: E × Y → xR)
   (hf: zr f) (hg: zr g)
   (hfb: ∀ p,‖f p‖<=1) (hgb: ∀ p,‖g p‖<=1)
   (heq: ∀ᵐ r ∂ R,f (e r,z r)=g (e r,w r)):
   ∀ᵐ a ∂ Q,(∫ x,f (a,x) ∂ μ)=(∫ y,g (a,y) ∂ ν):=by
 apply zx.ae_eq_of_forall_setIntegral_eq
 · exact (zaV (Q.prod μ) f hf hfb).integral_prod_left
 · exact (zaV (Q.prod ν) g hg hgb).integral_prod_left
 · intro s hs _
   rw [zby Q μ f hf hfb s hs,
    zby Q ν g hg hgb s hs,← hmz,← hmw]
   rw [jC (he.prodMk hz)
    (hf.indicator (hs.prod qk)).stronglyMeasurable,
    jC (he.prodMk hw)
    (hg.indicator (hs.prod qk)).stronglyMeasurable]
   apply jD
   filter_upwards [heq] with r hr
   by_cases h: e r∈s<;>simp [h,hr]

end WeakPinned.Bounded

end OAI
end

section
namespace OAI



open Filter MeasureTheory
open scoped Topology ENNReal

namespace WeakPinned.Bounded

def ZD (a c: xC) (zw: xC × xC): xR:=
 min 1 ‖(c - a)*(zw.2 - zw.1)/((zw.1 - a)*(c - zw.2))‖

def ZE (d: xC) (zw: xC × xC): xR:=
 min 1 ‖(zw.1 - zw.2)/(zw.2 - d)‖

def Qd (μ: zm xC) (a c: xC): xR:=
 ∫ zw,ZD a c zw ∂ μ.prod μ

def WO (ν: zm xC) (d: xC): xR:=
 ∫ zw,ZE d zw ∂ ν.prod ν

lemma measurable_crossKernel (a c: xC): zr (ZD a c):=by
 unfold ZD
 fun_prop

lemma measurable_targetKernel (d: xC): zr (ZE d):=by
 unfold ZE
 fun_prop

lemma zdv (a c: xC) (zw: xC × xC): 0<=ZD a c zw:=by
 exact le_min zero_le_one (wt _)

lemma zdw (a c: xC) (zw: xC × xC): ZD a c zw<=1:=
 JV _ _

lemma zaa (d: xC) (zw: xC × xC): 0<=ZE d zw:=by
 exact le_min zero_le_one (wt _)

lemma zc8 (d: xC) (zw: xC × xC): ZE d zw<=1:=
 JV _ _

lemma integrable_targetKernel (ν: zm xC) [Jj ν] (d: xC):
  zx (ZE d) (ν.prod ν):=by
 apply zx.mono' (zM (1: xR))
  (measurable_targetKernel d).aestronglyMeasurable
 exact zH fun zw=>by
  rw [zF,zW (zaa d zw)]
  exact zc8 d zw

lemma crossKernel_tendsto (c: xC) (zw: xC × xC)
  (hz: zw.1≠c) (hw: zw.2≠c):
  zv (fun a=>ZD a c zw) (nhds c) (nhds 0):=by
 have hd: (zw.1 - c)*(c - zw.2)≠0:=
  qX (zT.mpr hz) (zT.mpr hw.symm)
 have hc: ContinuousAt (fun a: xC=>ZD a c zw) c:=by
  unfold ZD
  fun_prop
 simpa [ZD] using hc.tendsto

lemma zeA (μ: zm xC) [zR μ] [Wm μ] (c: xC):
   ∀ᵐ zw ∂ μ.prod μ,zw.1≠c∧zw.2≠c:=by
 rw [zm.ae_prod_iff_ae_ae]
 · filter_upwards [μ.ae_ne c] with z hz
   filter_upwards [μ.ae_ne c] with w hw
   exact ⟨hz,hw⟩
 · exact ((jv zY zE).compl).inter
    ((jv z2 zE).compl)

lemma crossEnergy_tendsto (μ: zm xC) [Jj μ] [zR μ] (c: xC):
  zv (fun a=>Qd μ a c) (nhds c) (nhds 0):=by
 have h:=tendsto_integral_filter_of_dominated_convergence
  (μ:=μ.prod μ) (l:=nhds c) (F:=fun a zw=>ZD a c zw)
  (f:=fun _=>(0: xR)) (fun _=>(1: xR))
  (zH fun a=>(measurable_crossKernel a c).aestronglyMeasurable)
  (zH fun a=>zH fun zw=>by
   rw [zF,zW (zdv a c zw)]
   exact zdw a c zw)
  (zM (1: xR))
  ((zeA μ c).mono fun zw hzw=>crossKernel_tendsto c zw hzw.1 hzw.2)
 simpa [Qd] using h

lemma zef (μ: zm xC) [zR μ] [Wm μ]:
  ∀ᵐ zw ∂ μ.prod μ,zw.1≠zw.2:=by
 apply (zm.ae_prod_iff_ae_ae (p:=fun zw: xC × xC=>zw.1≠zw.2)
  (jv zY z2).compl).mpr
 exact zH fun z=>
  (μ.ae_ne z).mono fun w hw=>hw.symm

lemma targetEnergy_pos (ν: zm xC) [zo ν] [zR ν]
  (d: xC): 0<WO ν d:=by
 have hp: ∀ᵐ zw ∂ ν.prod ν,0<ZE d zw:=by
  filter_upwards [zef ν,zeA ν d] with zw hzw hd
  exact lt_min zero_lt_one (qG.mpr
   (div_ne_zero (zT.mpr hzw) (zT.mpr hd.2)))
 have hn: 0<=WO ν d:=jV (zaa d)
 apply lt_of_le_of_ne hn
 intro he
 have hz: ZE d=ᵐ[ν.prod ν] 0:=
  (integral_eq_zero_iff_of_nonneg (zaa d)
   (integrable_targetKernel ν d)).mp he.symm
 have hf: ∀ᵐ zw ∂ ν.prod ν,False:=hp.and hz |>.mono fun zw h=>by
  simpa [h.2] using h.1
 simpa using (ae_iff.mp hf)

lemma not_ae_energy_eq (μ ν: zm xC) [zo μ]
  [zo ν] [zR μ] [zR ν]
  (c d: xC) (hc: c ∈ μ.support):
  ¬ (∀ᵐ a ∂ μ,Qd μ a c=WO ν d):=by
 intro he
 have ht:=targetEnergy_pos ν d
 have hn: {a | Qd μ a c<WO ν d} ∈ nhds c:=
  (crossEnergy_tendsto μ c).eventually (jW ht)
 have hpos:=(zm.mem_support_iff_forall c).mp hc _ hn
 have hzero: μ {a | Qd μ a c<WO ν d} =0:=by
  have hnot: ∀ᵐ a ∂ μ,¬ Qd μ a c<WO ν d:=
   he.mono fun a ha=>by simp [ha]
  simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using hnot
 exact (ne_of_gt hpos) hzero

lemma measurable_crossEnergy (μ: zm xC) [Wm μ]:
  zr (fun ac: xC × xC=>Qd μ ac.1 ac.2):=by
 have hm: zr (fun v: (xC × xC) × (xC × xC)=>
   ZD v.1.1 v.1.2 v.2):=by
  unfold ZD
  fun_prop
 exact hm.stronglyMeasurable.integral_prod_right'.measurable

lemma measurable_targetEnergy (ν: zm xC) [Wm ν]:
  zr (WO ν):=by
 have hm: zr (fun v: xC × (xC × xC)=>ZE v.1 v.2):=by
  unfold ZE
  fun_prop
 exact hm.stronglyMeasurable.integral_prod_right'.measurable

def zfn (a b c d z: xC): xC:=b+(c - a)*(d - b)/(z - a)

lemma mobius_sub_target (a b c d z: xC) (hz: z≠a):
  zfn a b c d z - d=(d - b)*(c - z)/(z - a):=by
 unfold zfn
 field_simp
 ring

lemma kernel_mobius (a b c d: xC) (zw: xC × xC) (hbd: b≠d)
  (hz: zw.1≠a) (hw: zw.2≠a) (hwc: zw.2≠c):
  ZE d (zfn a b c d zw.1,zfn a b c d zw.2)=
   ZD a c zw:=by
 unfold ZE ZD
 congr 2
 have hma:=zT.mpr hz
 have hwa:=zT.mpr hw
 have hc:=zT.mpr hwc.symm
 have hdb:=zT.mpr hbd.symm
 rw [mobius_sub_target a b c d zw.2 hw]
 unfold zfn
 field_simp
 ring

lemma energy_eq_measurable_aux {A: Type*} [zu A] {f: A × A → xR} {g: A → xR}
  (hf: zr f) (hg: zr g):
  jH {p: A × (A × A) | f (p.1,p.2.1)=g p.2.2} :=
 jv
  (hf.comp (zY.prodMk (zY.comp z2)))
  (hg.comp (z2.comp z2))

lemma measurableSet_energy_eq (μ ν: zm xC) [Wm μ] [Wm ν]:
    jH {v: xC × (xC × xC) |
      Qd μ v.1 v.2.1=WO ν v.2.2} :=by
  with_reducible exact energy_eq_measurable_aux (measurable_crossEnergy μ) (measurable_targetEnergy ν)


abbrev Sphere:=OnePoint xC
local instance: zu Sphere:=borel Sphere
local instance: jt Sphere:=⟨rfl⟩

lemma Yl: MeasurableEmbedding ((↑): xC → Sphere):=
 jS.measurableEmbedding



end WeakPinned.Bounded

namespace WeakPinned.Bounded
open TopologicalSpace
local instance: zu Sphere:=borel Sphere
local instance: jt Sphere:=⟨rfl⟩


instance sphereSecondCountable: SecondCountableTopology Sphere:=by
 let B: Set (Set Sphere):=
  (fun U: Set xC=>z3 '' U) '' countableBasis xC ∪
    wQ (fun n: ℕ=>(z3 '' J2 (0:xC) (n:xR))ᶜ)
 have hcount: B.Countable:=(countable_countableBasis xC).image _ |>.union (Set.countable_range _)
 have hbase: IsTopologicalBasis B:=by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · intro U hU
    rcases hU with ⟨V,hV,rfl⟩ | ⟨n,rfl⟩
    · exact wf.mpr ((isBasis_countableBasis xC).isOpen hV)
    · exact qw.mpr ⟨q6,isCompact_closedBall _ _⟩
  · intro a U ha hU
    induction a using Ws with
    | coe a=>
      have hp: IsOpen (z3 ⁻¹' U: Set xC):=hU.preimage wu
      obtain ⟨V,hV,haV,hVU⟩ :=(isBasis_countableBasis xC).mem_nhds_iff.mp (hp.mem_nhds ha)
      refine ⟨z3 '' V,Wd ⟨V,hV,rfl⟩,⟨a,haV,rfl⟩,?_⟩
      rintro z ⟨w,hw,rfl⟩
      exact hVU hw
    | infty=>
      have hc:=((OnePoint.isOpen_iff_of_mem ha).mp hU).2
      obtain ⟨R,hR⟩ :=hc.isBounded.subset_closedBall (0:xC)
      obtain ⟨n,hn⟩ :=exists_nat_gt R
      refine ⟨(z3 '' J2 (0:xC) (n:xR))ᶜ,qY ⟨n,rfl⟩,?_,?_⟩
      · exact qx
      · intro z hz
        induction z using Ws with
        | infty=>exact ha
        | coe z=>
          by_contra hnot
          have hzR:=hR hnot
          have hzn:=Metric.closedBall_subset_closedBall hn.le hzR
          exact hz ⟨z,hzn,rfl⟩
 exact hbase.secondCountableTopology hcount

lemma weak_open_bound {α: ℕ → zj Sphere} {β: zj Sphere}
    (hT: zv α zG (𝓝 β)) {U: Set Sphere} (hU: IsOpen U) (b: ℝ≥0∞)
    (hbound: ∀ᶠ n in zG,(α n: zm Sphere) U<=b):
    (β: zm Sphere) U<=b:=by
  have hp:=zj.le_liminf_measure_open_of_tendsto hT hU
  exact hp.trans (liminf_le_of_frequently_le hbound.frequently)


lemma weak_singleton_zero {α: ℕ → zj Sphere} {β: zj Sphere}
  (hT: zv α zG (𝓝 β)) (z: Sphere)
  (hsmall: ∀ ε: xR,0<ε → ∃ U: Set Sphere,IsOpen U∧z ∈ U∧
   ∀ᶠ n in zG,(α n: zm Sphere) U<=zU ε):
  (β: zm Sphere) {z}=0:=by
 apply jM _ zero_le
 apply ENNReal.le_of_forall_pos_le_add
 intro ε hε hεtop
 have hεR: (0:xR)<ε:=by exact_mod_cast hε
 obtain ⟨U,hU,hz,hB⟩ :=hsmall (ε:xR) hεR
 have hb:=weak_open_bound hT hU (zU (ε:xR)) hB
 rw [J7] at hb
 simpa only [zero_add] using (measure_mono (Set.singleton_subset_iff.mpr hz)).trans hb

theorem weak_limit_nonatomic {α: ℕ → zj Sphere} {β: zj Sphere}
   (hT: zv α zG (𝓝 β))
   (htail: ∀ ε: xR,0<ε → ∃ R: xR,∀ᶠ n in zG,
    (α n: zm Sphere) (z3 '' J2 (0:xC) R)ᶜ<=zU ε)
   (hball: ∀ z: xC,∀ ε: xR,0<ε → ∃ r: xR,0<r∧ ∀ᶠ n in zG,
    (α n: zm Sphere) (z3 '' Metric.ball z r)<=zU ε):
   zR (β: zm Sphere):=by
 constructor
 intro z
 apply weak_singleton_zero hT z
 intro ε hε
 induction z using Ws with
 | infty=>
   obtain ⟨R,hR⟩ :=htail ε hε
   exact ⟨_,qw.mpr ⟨q6,isCompact_closedBall _ _⟩,
    qx,hR⟩
 | coe z=>
   obtain ⟨r,hr,hR⟩ :=hball z ε hε
   exact ⟨_,wf.mpr Metric.isOpen_ball,⟨z,Metric.mem_ball_self hr,rfl⟩,hR⟩

def zaW (β: zj Sphere): zm xC:=
 zm.comap ((↑): xC → Sphere) (β: zm Sphere)

lemma zb7 (β: zj Sphere)
  (hinfty: (β: zm Sphere) {Jd}=0): zo (zaW β):=by
 constructor
 rw [zaW,Yl.comap_apply,Set.image_univ]
 have hh: (β: zm Sphere) (wQ ((↑): xC → Sphere))ᶜ=0:=by
  simpa only [wk] using hinfty
 exact qu (Set.subset_univ _) (by simpa only [← Set.compl_eq_univ_sdiff] using hh) |>.trans (measure_univ)

lemma zcH (β: zj Sphere) [zR (β: zm Sphere)]:
  zR (zaW β):=by
 constructor
 intro z
 rw [zaW,Yl.comap_apply,Set.image_singleton,measure_singleton]

lemma zeW (β: zj Sphere)
  (hinfty: (β: zm Sphere) {Jd}=0):
  (zaW β).map ((↑): xC → Sphere)=(β: zm Sphere):=by
 rw [zaW,Yl.map_comap]
 apply zm.restrict_eq_self_of_ae_mem
 rw [ae_iff]
 change (β: zm Sphere) (wQ ((↑): xC → Sphere))ᶜ=0
 simpa only [wk] using hinfty

end WeakPinned.Bounded

end OAI
end

section
namespace OAI

universe u1 u2

open MeasureTheory Filter
open scoped Topology
namespace WeakPinned.Bounded

abbrev Qz (X: Type u1):=X × X × X × X
abbrev Expanded (X: Type u2):=Qz X × ((X × X) × (X × X))

lemma no_energy_law (μ ν: zm xC) [zo μ]
  [zo ν] [zR μ] [zR ν]
  (Q: zm (Qz xC)) [zo Q]
  (hind: Q.map (fun q=>(q.1,q.2.2))=μ.prod (Q.map (fun q=>q.2.2)))
  (hsupp: ∀ᵐ q ∂ Q,q.2.2.1∈μ.support)
  (he: ∀ᵐ q ∂ Q,Qd μ q.1 q.2.2.1=WO ν q.2.2.2): False:=by
 let τ: zm (xC × xC):=Q.map (fun q=>q.2.2)
 have: zo τ:=
  Q.isProbabilityMeasure_map (z2.comp z2).aemeasurable
 have hp:=measurableSet_energy_eq μ ν
 have he' : ∀ᵐ v ∂ μ.prod τ,Qd μ v.1 v.2.1=WO ν v.2.2:=by
  rw [← hind]
  exact (ae_map_iff (by fun_prop) hp).mpr he
 have hf: ∀ᵐ cd ∂ τ,∀ᵐ a ∂ μ,Qd μ a cd.1=WO ν cd.2:=
  (zm.ae_ae_comm hp).mp ((zm.ae_prod_iff_ae_ae hp).mp he')
 have hs: ∀ᵐ cd ∂ τ,cd.1∈μ.support:=
  (ae_map_iff (by fun_prop) (μ.isClosed_support.measurableSet.preimage zY)).mpr hsupp
 obtain ⟨cd,hc,hcd⟩ :=(hs.and hf).exists
 exact not_ae_energy_eq μ ν cd.1 cd.2 hc hcd

lemma zdT (a b c d z v: xC) (hz: z≠a)
  (hp: (z-a)*(v-b)=(c-a)*(d-b)): v=zfn a b c d z:=by
 unfold zfn
 have hh: v-b=(c-a)*(d-b)/(z-a):=(eq_div_iff (zT.mpr hz)).mpr (by simpa [mul_comm] using hp)
 linear_combination hh

lemma expanded_kernel_eq (μ ν: zm xC) [zo μ]
  [zo ν] [zR μ]
  (Q: zm (Qz xC)) (R: zm (Expanded xC))
  [zo Q] [zo R]
  (he: R.map j0=Q)
  (hm: R.map (fun r=>(r.1,(r.2.1.1,r.2.2.1)))=Q.prod (μ.prod μ))
  (hbd: ∀ᵐ q ∂ Q,q.2.1≠q.2.2.2)
  (hz: ∀ᵐ r ∂ R,(r.2.1.1-r.1.1)*(r.2.1.2-r.1.2.1)=
   (r.1.2.2.1-r.1.1)*(r.1.2.2.2-r.1.2.1))
  (hw: ∀ᵐ r ∂ R,(r.2.2.1-r.1.1)*(r.2.2.2-r.1.2.1)=
   (r.1.2.2.1-r.1.1)*(r.1.2.2.2-r.1.2.1)):
  ∀ᵐ r ∂ R,ZD r.1.1 r.1.2.2.1 (r.2.1.1,r.2.2.1)=
   ZE r.1.2.2.2 (r.2.1.2,r.2.2.2):=by
 have hpred: jH {p: Qz xC × (xC × xC) |
   p.2.1≠p.1.1∧p.2.2≠p.1.1∧p.2.2≠p.1.2.2.1} :=by
  measurability
 have hpair: ∀ᵐ p ∂ Q.prod (μ.prod μ),
   p.2.1≠p.1.1∧p.2.2≠p.1.1∧p.2.2≠p.1.2.2.1:=by
  rw [zm.ae_prod_iff_ae_ae hpred]
  exact zH fun e=>by
   filter_upwards [zeA μ e.1,zeA μ e.2.2.1] with zw ha hc
   exact ⟨ha.1,ha.2,hc.2⟩
 rw [← hm] at hpair
 have hp:=(ae_map_iff (by fun_prop) hpred).mp hpair
 have hd: ∀ᵐ r ∂ R,r.1.2.1≠r.1.2.2.2:=by
  rw [← he] at hbd
  exact (ae_map_iff zY.aemeasurable (by measurability)).mp hbd
 filter_upwards [hp,hd,hz,hw] with r hp hd hz hw
 have hz' :=zdT r.1.1 r.1.2.1 r.1.2.2.1 r.1.2.2.2 _ _ hp.1 hz
 have hw' :=zdT r.1.1 r.1.2.1 r.1.2.2.1 r.1.2.2.2 _ _ hp.2.1 hw
 have hh:=(kernel_mobius r.1.1 r.1.2.1 r.1.2.2.1 r.1.2.2.2
  (r.2.1.1,r.2.2.1) hd hp.1 hp.2.1 hp.2.2).symm
 simpa only [← hz',← hw'] using hh

lemma expanded_energy_eq (μ ν: zm xC) [zo μ]
   [zo ν] (Q: zm (Qz xC)) (R: zm (Expanded xC))
   [zo Q] [zo R]
   (zc9: R.map (fun r=>(r.1,(r.2.1.1,r.2.2.1)))=Q.prod (μ.prod μ))
   (zeg: R.map (fun r=>(r.1,(r.2.1.2,r.2.2.2)))=Q.prod (ν.prod ν))
   (hk: ∀ᵐ r ∂ R,ZD r.1.1 r.1.2.2.1 (r.2.1.1,r.2.2.1)=
    ZE r.1.2.2.2 (r.2.1.2,r.2.2.2)):
   ∀ᵐ q ∂ Q,Qd μ q.1 q.2.2.1=WO ν q.2.2.2:=by
 apply conditional_integral_eq R Q (μ.prod μ) (ν.prod ν) j0
   (fun r=>(r.2.1.1,r.2.2.1)) (fun r=>(r.2.1.2,r.2.2.2))
   (by fun_prop) (by fun_prop) (by fun_prop) zc9 zeg
   (fun p=>ZD p.1.1 p.1.2.2.1 p.2)
   (fun p=>ZE p.1.2.2.2 p.2) ?_ ?_ ?_ ?_ hk
 · unfold ZD; fun_prop
 · unfold ZE; fun_prop
 · intro p
   rw [zF,zW (zdv _ _ _)]
   exact zdw _ _ _
 · intro p
   rw [zF,zW (zaa _ _)]
   exact zc8 _ _

end WeakPinned.Bounded

end OAI
end

section
namespace OAI

universe u1 u2 u3

section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace WeakPinned.Bounded

variable {I: Type u1} {V: Type u2} {X: Type u3} [zk I] [zk V]

def ZU (w: I → xR) (p: I → V → xR) (r: I × V): xR:=w r.1*p r.1 r.2

def ZF (w: I → xR) (p: I → V → xR) (r: I × V × V × V): xR:=
 w r.1*p r.1 r.2.1*p r.1 r.2.2.1*p r.1 r.2.2.2

lemma zeX (w: I → xR) (p: I → V → xR)
  (hw: ∑ i,w i=1) (hp: ∀ i,∑ x,p i x=1): ∑ r,ZU w p r=1:=by
 simp only [ZU,z6,← zl,hp,mul_one,hw]

lemma sum_tripleWeight (w: I → xR) (p: I → V → xR)
  (hw: ∑ i,w i=1) (hp: ∀ i,∑ x,p i x=1): ∑ r,ZF w p r=1:=by
 simp only [ZF,z6,← zl,hp,mul_one,hw]

def zbV (s: I → V) (U1 U2: V → X) (r: I × V): Qz X:=
 (U1 (s r.1),U2 (s r.1),U1 r.2,U2 r.2)

def zat (s: I → V) (U1 U2: V → X) (r: I × V × V × V): Expanded X:=
 (zbV s U1 U2 (r.1,r.2.1),((U1 r.2.2.1,U2 r.2.2.1),(U1 r.2.2.2,U2 r.2.2.2)))

lemma triple_integral (w: I → xR) (p: I → V → xR) (F: I → V → xR) (g h: V → xR):
  (∑ r,ZF w p r*(F r.1 r.2.1*g r.2.2.1*h r.2.2.2))=
   ∑ i,w i*(∑ y,p i y*F i y)*(∑ z,p i z*g z)*(∑ z,p i z*h z):=by
 simp only [ZF,z6]
 apply ze rfl
 intro i _
 calc
  _= ∑ y,∑ z,∑ t,(w i*p i y*F i y)*(p i z*g z)*(p i t*h t):=by
   apply ze rfl; intro y _
   apply ze rfl; intro z _
   apply ze rfl; intro t _
   ring
  _=(∑ y,w i*(p i y*F i y))*(∑ z,p i z*g z)*(∑ t,p i t*h t):=by
   simp only [← zl,← zz]
   simp only [mul_assoc]
   rw [← zl]
   ring
  _=_:=by rw [← zl]

lemma zbz (p: V → xR) (f: V → xR) (H: xR)
  (hp: ∀ x,0<=p x) (hpsum: ∑ x,p x=1) (hf: ∀ x,|f x|<=H):
  |∑ x,p x*f x|<=H:=by
 calc
  _<= ∑ x,|p x*f x| :=jc _ _
  _= ∑ x,p x*|f x| :=by simp only [abs_mul,zW (hp _)]
  _<= ∑ x,p x*H:=zf (fun x _=>zc (hf x) (hp x))
  _=H:=by rw [← zz,hpsum,one_mul]

lemma pair_test_error (m1 m2 A1 A2 H1 H2: xR) (zeg: |m2|<=H2) (hA₁: |A1|<=H1):
  |m1*m2-A1*A2|<=H2*|m1-A1|+H1*|m2-A2| :=by
 calc
  _= |(m1-A1)*m2+A1*(m2-A2)| :=by congr 1; ring
  _<= |(m1-A1)*m2|+|A1*(m2-A2)| :=abs_add_le _ _
  _<=_:=by rw [abs_mul,abs_mul]; nlinarith [abs_nonneg (m1-A1),abs_nonneg (m2-A2)]

lemma mixture_pair_test_bound (w: I → xR) (p: I → V → xR) (F: I → V → xR)
  (g h: V → xR) (A1 A2 C H1 H2: xR)
  (hw: ∀ i,0<=w i) (hp: ∀ i x,0<=p i x) (hpsum: ∀ i,∑ x,p i x=1)
  (hC: 0<=C) (hF: ∀ i x,|F i x|<=C) (hh: ∀ x,|h x|<=H2)
  (hA₁: |A1|<=H1):
  |(∑ r,ZF w p r*(F r.1 r.2.1*g r.2.2.1*h r.2.2.2))-
   (∑ r,ZU w p r*F r.1 r.2)*A1*A2|<=
   C*(H2*(∑ i,w i*|(∑ z,p i z*g z)-A1|)+H1*(∑ i,w i*|(∑ z,p i z*h z)-A2|)):=by
 let M:=fun i=> ∑ y,p i y*F i y
 let G:=fun i=> ∑ z,p i z*g z
 let H:=fun i=> ∑ z,p i z*h z
 have hMC (i): |M i|<=C:=zbz _ _ _ (hp i) (hpsum i) (hF i)
 rw [triple_integral]
 have he: (∑ r,ZU w p r*F r.1 r.2)=∑ i,w i*M i:=by
  simp only [ZU,z6,M,zl,mul_assoc]
 rw [he]
 change |(∑ i,w i*M i*G i*H i)-(∑ i,w i*M i)*A1*A2|<=_
 simp only [zz,← zy]
 calc
  _<= ∑ i,|w i*M i*G i*H i-w i*M i*A1*A2| :=jc _ _
  _= ∑ i,w i*|M i| *|G i*H i-A1*A2| :=by
   apply ze rfl; intro i _
   rw [show w i*M i*G i*H i-w i*M i*A1*A2=w i*M i*(G i*H i-A1*A2) by ring]
   rw [abs_mul,abs_mul,zW (hw i)]
  _<= ∑ i,w i*C*(H2*|G i-A1|+H1*|H i-A2|):=by
   apply zf
   intro i _
   apply mul_le_mul
   · exact zc (hMC i) (hw i)
   · exact pair_test_error _ _ _ _ _ _ (zbz _ _ _ (hp i) (hpsum i) hh) hA₁
   · exact abs_nonneg _
   · exact mul_nonneg (hw i) hC
  _=_:=by simp only [zl,← zh,G,H]; apply ze rfl; intros; ring

end WeakPinned.Bounded

end

end OAI
end

section
namespace OAI

universe u1 u2 u3 u4

open NumberField
open scoped BigOperators

namespace WeakPinned.YH

variable {K: Type u1} [Field K]

variable [zD K]

lemma log_product_formula (z: K) (hz: z≠0):
  (∑ v: zC K,(v.mult: xR)*zn (v z))+
   ∑ᶠ v: FinitePlace K,zn (v z)=0:=by
 have hi: ∀ v: zC K,0<v z:=fun _=>zC.pos_iff.mpr hz
 have hf: ∀ v: FinitePlace K,0<v z:=fun _=>FinitePlace.pos_iff.mpr hz
 have h:=congrArg zn (zD.prod_abs_eq_one hz)
 rw [JI (ql.mpr fun v _=>pow_ne_zero _ (hi v).ne')
  (finprod_ne_zero fun v=>(hf v).ne'),Real.log_prod (fun v _=>pow_ne_zero _ (hi v).ne'),
  Real.log_finprod hf,Real.log_one] at h
 simpa only [Real.log_pow] using h

def Za (v: zC K): xR:=
 (v.mult: xR)/jI ℚ K

lemma zdx: ∑ v: zC K,Za v=1:=by
 classical
 unfold Za
 rw [← jJ,← Nat.cast_sum,zC.sum_mult_eq,div_self]
 exact_mod_cast (We (R:=ℚ) (M:=K)).ne'

lemma zaP (v: zC K): 0<=Za v:=by
  unfold Za
  positivity


lemma finite_nonunit_places {ι: Type u2} [Finite ι] (z: ι → K)
  (hz: ∀ i,z i≠0):
  {v: FinitePlace K | ∃ i,v (z i)≠1}.Finite:=by
 have he: {v: FinitePlace K | ∃ i,v (z i)≠1} =
   ⋃ i,Function.mulSupport (fun v: FinitePlace K=>v (z i)):=by
  ext v
  simp
 rw [he]
 exact Set.finite_iUnion (fun i=>FinitePlace.hasFiniteMulSupport (hz i))

omit [zD K] in

lemma zbO (v: AbsoluteValue K xR) (a b: K) (ha: a≠0) (hb: b≠0):
  -zn (v a)+ -zn (v b)= -zn (v (a*b)):=by
 rw [map_mul,JI (v.pos ha).ne' (v.pos hb).ne']
 ring

lemma zdU {F: Type u3} [Field F] (a b c d t: F)
  (ha: c≠a) (h: (c-a)*(d-b)=t): d=b+t/(c-a):=by
 have h' : d-b=t/(c-a):=(eq_div_iff (zT.mpr ha)).mpr
  (by simpa [mul_comm] using h)
 rw [← h']
 ring

lemma paired_difference {F: Type u4} [Field F] (a b c d z w t: F)
  (hc: c≠a) (hz: z≠a)
  (hcd: (c-a)*(d-b)=t) (hzw: (z-a)*(w-b)=t):
  w-d=t*(c-z)/((z-a)*(c-a)):=by
 rw [zdU a b c d t hc hcd,zdU a b z w t hz hzw]
 field_simp
 ring

lemma finite_raw_ultra (v: FinitePlace K) {x y z: K}
   (_hxy: x≠y) (_hyz: y≠z) (hxz: x≠z):
   min (-zn (v (x-y))) (-zn (v (y-z)))<= -zn (v (x-z)):=by
 have h:=v.add_le (x-y) (y-z)
 rw [sub_add_sub_cancel] at h
 have hp: 0<v (x-z):=FinitePlace.pos_iff.mpr (zT.mpr hxz)
 have hl:=JW hp h
 by_cases hc: v (x-y)<=v (y-z)
 · rw [Jr hc] at hl
   exact (wa _ _).trans (neg_le_neg hl)
 · rw [Jk (qH hc)] at hl
   exact (JV _ _).trans (neg_le_neg hl)

lemma normalized_log_product_formula (z: K) (hz: z≠0):
  (∑ v: zC K,Za v*(-zn (v z)))+
   (jI ℚ K: xR)⁻¹* ∑ᶠ v: FinitePlace K,-zn (v z)=0:=by
 have hh:=log_product_formula z hz
 simp only [Za,jK]
 rw [finsum_neg_distrib]
 have he: (∑ v: zC K,(v.mult:xR)*(jI ℚ K: xR)⁻¹*(-zn (v z)))=
   -(jI ℚ K: xR)⁻¹* ∑ v: zC K,(v.mult:xR)*zn (v z):=by
  rw [zl]
  apply ze rfl
  intro v _
  ring
 rw [he]
 linear_combination -(jI ℚ K: xR)⁻¹*hh

end WeakPinned.YH

end OAI
end

section
namespace OAI

universe u1 u2 u3

open NumberField
open scoped BigOperators



open MeasureTheory
open scoped Topology

namespace WeakPinned.Yn
variable {P: Type u1} [zk P] [zi P]

structure Yi (P: Type u2) where
 value: P → P → xR
 symm: ∀ x y,value x y=value y x
 ultra: ∀ x y z,x≠y → y≠z → x≠z →
  min (value x y) (value y z)<=value x z

namespace Yi

variable (d: Yi P)

def share (r: xR) (x y: P): Prop:=x=y∨r<=d.value x y
instance (r: xR) (x y: P): Decidable (d.share r x y):=Jb _

omit [zk P] [zi P] in
lemma zeB (r: xR) (x: P): d.share r x x:=Wd rfl
omit [zk P] [zi P] in
lemma zfN {r: xR} {x y: P} (h: d.share r x y): d.share r y x:=by
 rcases h with h | h
 · exact Wd h.symm
 · exact qY (by simpa only [d.symm y x] using h)
omit [zk P] in
lemma zfC {r: xR} {x y z: P} (hxy: d.share r x y) (hyz: d.share r y z):
   d.share r x z:=by
 by_cases Yc: x=y
 · subst y; exact hyz
 by_cases Yd: y=z
 · subst z; exact hxy
 by_cases h₃: x=z
 · exact Wd h₃
 exact qY ((le_min (hxy.resolve_left Yc) (hyz.resolve_left Yd)).trans
   (d.ultra x y z Yc Yd h₃))
omit [zk P] [zi P] in
lemma zfO {r t: xR} (htr: t<=r) {x y: P} (h: d.share r x y):
 d.share t x y:=h.imp_right (htr.trans ·)

def cell (r: xR) (x: P): zd P:=zb.filter (d.share r x)
omit [zi P] in
@[simp] lemma mem_cell (r: xR) (x y: P): y ∈ d.cell r x ↔ d.share r x y:=by
 simp [cell]
omit [zi P] in
@[simp] lemma self_mem_cell (r: xR) (x: P): x ∈ d.cell r x:=by
 simp [zeB]

lemma zad {r: xR} {x y: P} (h: d.share r x y): d.cell r x=d.cell r y:=by
 ext z
 simp only [mem_cell]
 exact ⟨fun hz=>d.zfC (d.zfN h) hz,fun hz=>d.zfC h hz⟩

omit [zi P] in
lemma zdu {r t: xR} (htr: t<=r) (x: P): d.cell r x ⊆ d.cell t x:=by
 intro z hz
 exact (d.mem_cell t x z).mpr (d.zfO htr ((d.mem_cell r x z).mp hz))

def cells (r: xR): zd (zd P):=zb.image (d.cell r)
@[simp] lemma mem_cells (r: xR) (C: zd P): C ∈ d.cells r ↔ ∃ x,d.cell r x=C:=by
 simp [cells]
lemma W5 (r: xR) (x: P): d.cell r x ∈ d.cells r:=by simp

lemma WR {r: xR} {C: zd P} (hC: C ∈ d.cells r) {x: P} (hx: x ∈ C):
  C=d.cell r x:=by
 obtain ⟨z,rfl⟩ :=(d.mem_cells r C).mp hC
 exact d.zad ((d.mem_cell r z x).mp hx)

lemma cells_disjoint {r: xR} {C D: zd P} (hC: C ∈ d.cells r)
  (hD: D ∈ d.cells r) (hne: C≠D): Disjoint C D:=by
 apply jw.mpr
 intro x hx hd
 exact hne ((d.WR hC hx).trans (d.WR hD hd).symm)

lemma cells_pair_sum (r: xR) (x y: P):
  (∑ C ∈ d.cells r,(if x ∈ C∧y ∈ C then (1: xR) else 0))=
    if d.share r x y then 1 else 0:=by
 have h: ∀ C ∈ d.cells r,(if x ∈ C∧y ∈ C then (1: xR) else 0)=
    if C=d.cell r x then (if d.share r x y then 1 else 0) else 0:=by
  intro C hC
  by_cases hx: x ∈ C
  · rw [d.WR hC hx]
    simp [d.zeB]
  · have hne: C≠d.cell r x:=by intro he; apply hx; simpa [he] using d.self_mem_cell r x
    simp [hx,hne]
 rw [ze rfl h]
 simp [d.W5 r x]

def Y7 (r: xR): zd (zd P):=
 (d.cells r).filter (fun C=>za P<2*C.card)

@[simp] lemma mem_giants (r: xR) (C: zd P): C ∈ d.Y7 r ↔
 C ∈ d.cells r∧za P<2*C.card:=by simp [Y7]

lemma zcF {r: xR} {C D: zd P} (hC: C ∈ d.Y7 r)
  (hD: D ∈ d.Y7 r): C=D:=by
 rw [d.mem_giants] at hC hD
 by_contra hne
 have hd:=d.cells_disjoint hC.1 hD.1 hne
 have hc:=jf (C ∪ D)
 rw [zd.card_union_of_disjoint hd] at hc
 omega

def zbA (r: xR): zd P:=(d.Y7 r).biUnion id

lemma zcI {r: xR} {C: zd P} (hC: C ∈ d.Y7 r): d.zbA r=C:=by
 have he: d.Y7 r= {C} :=Wn fun D=>by
  simp only [JA]
  exact ⟨fun hd=>d.zcF hd hC,fun hd=>hd ▸ hC⟩
 simp [zbA,he]

def transformed (r: xR): Multiset (zd P):=
 ((d.cells r).filter (fun C=> ¬za P<2*C.card)).val+
 ((d.Y7 r).val.map (fun C=>Cᶜ))

def Z8 (f: zd P → xR) (r: xR): xR:=((d.transformed r).map f).sum

def YY (r: xR) (x y: P): xR:=
 d.Z8 (fun C=>if x ∈ C∧y ∈ C then 1 else 0) r

def ZN (r: xR): xR:=if (d.Y7 r).Nonempty then 1 else 0

def Yf (r: xR) (x: P): xR:=
 if (d.Y7 r).Nonempty∧x ∉ d.zbA r then 1 else 0

lemma zeh (f: zd P → xR) (r: xR):
  d.Z8 f r=(∑ C ∈ d.cells r,f C)+
   ∑ C ∈ d.Y7 r,(f Cᶜ - f C):=by
 classical
 simp only [Z8,transformed,wD,wE,
  wF,zd.sum,jk]
 change (∑ C ∈ (d.cells r).filter (fun C=> ¬za P<2*C.card),f C)+
  (∑ C ∈ d.Y7 r,f Cᶜ)=(∑ C ∈ d.cells r,f C)+
   ∑ C ∈ d.Y7 r,(f Cᶜ - f C)
 rw [zy]
 have hh:=zd.sum_filter_add_sum_filter_not (d.cells r)
  (fun C=>za P<2*C.card) f
 change (∑ C ∈ d.Y7 r,f C)+_=_ at hh
 linarith

lemma Z9 (r: xR) (x y: P):
   d.YY r x y=(if d.share r x y then 1 else 0) -
    d.ZN r+d.Yf r x+d.Yf r y:=by
 unfold YY
 rw [d.zeh,d.cells_pair_sum]
 unfold ZN Yf
 by_cases hg: (d.Y7 r).Nonempty
 · obtain ⟨G,hG⟩ :=hg
   have he: d.Y7 r= {G} :=Wn fun C=>by
    simp only [JA]
    exact ⟨fun hc=>d.zcF hc hG,fun hc=>hc ▸ hG⟩
   rw [d.zcI hG]
   have hg: (d.Y7 r).Nonempty:=⟨G,hG⟩
   simp only [he,Ja,wG]
   by_cases hx: x ∈ G<;>by_cases hy: y ∈ G<;>simp [hx,hy]
   ring
 · have he: d.Y7 r= ∅ :=jh.mp hg
   simp [he]

lemma zda (r: xR): (d.Y7 r).Nonempty ↔
   ∃ x: P,∃ C: zd P,za P<2*C.card∧ ∀ y ∈ C,d.share r x y:=by
 constructor
 · rintro ⟨C,hC⟩
   obtain ⟨hC,hc⟩ :=(d.mem_giants r C).mp hC
   obtain ⟨x,rfl⟩ :=(d.mem_cells r C).mp hC
   exact ⟨x,d.cell r x,hc,fun y hy=>(d.mem_cell r x y).mp hy⟩
 · rintro ⟨x,C,hc,hC⟩
   have hsub: C ⊆ d.cell r x:=fun y hy=>(d.mem_cell r x y).mpr (hC y hy)
   refine ⟨d.cell r x,(d.mem_giants r _).mpr ⟨d.W5 r x,?_⟩⟩
   have:=z0 hsub
   omega

lemma giants_mono {r t: xR} (htr: t<=r) (hr: (d.Y7 r).Nonempty):
  (d.Y7 t).Nonempty:=by
 rw [d.zda] at hr ⊢
 obtain ⟨x,C,hc,hC⟩ :=hr
 exact ⟨x,C,hc,fun y hy=>d.zfO htr (hC y hy)⟩

lemma isClosed_giants: wV {r: xR | (d.Y7 r).Nonempty} :=by
 simp_rw [d.zda,qy]
 apply Jx
 intro x
 apply Jx
 intro C
 simp only [wg]
 apply w1
 · by_cases h: za P<2*C.card<;>simp [h]
 · simp_rw [J3]
   apply JX
   intro y
   apply JX
   intro hy
   by_cases hxy: x=y
   · simp [share,hxy]
   · simp only [share,hxy,false_or]
     exact isClosed_le Wf qO

def radius: xR:= ∑ x,∑ y,|d.value x y|

omit [zi P] in
lemma zbB: 0<=d.radius:=by unfold radius; positivity

omit [zi P] in
lemma ZG (x y: P): |d.value x y| <=d.radius:=by
 have hx: (∑ y,|d.value x y|)<=d.radius:=
  JB (fun z _=>zq (fun w _=>abs_nonneg (d.value z w)))
   (zJ x)
 exact (JB (fun z _=>abs_nonneg (d.value x z)) (zJ y)).trans hx

omit [zi P] in
lemma zaX {r: xR} (hr: r<= -d.radius) (x: P): d.cell r x=zb:=by
 ext y
 simp only [mem_cell,zJ,iff_true]
 exact qY (hr.trans (abs_le.mp (d.ZG x y)).1)

omit [zi P] in
lemma zb8 {r: xR} (hr: d.radius<r) (x: P): d.cell r x= {x} :=by
 ext y
 simp only [mem_cell,share,JA]
 have hh: ¬r<=d.value x y:=not_le.mpr ((abs_le.mp (d.ZG x y)).2.trans_lt hr)
 simp [hh,eq_comm]

lemma zea (hn: 2<=za P) {r: xR} (hr: r<= -d.radius):
   (d.Y7 r).Nonempty:=by
 have: Nonempty P:=jb.mp (by omega)
 obtain ⟨x⟩ := ‹Nonempty P›
 refine ⟨zb,(d.mem_giants r _).mpr ⟨?_,?_⟩⟩
 · exact (d.mem_cells r _).mpr ⟨x,d.zaX hr x⟩
 · simp only [zN]
   omega

lemma zae (hn: 2<=za P) {r: xR} (hr: (d.Y7 r).Nonempty):
    r<=d.radius:=by
  by_contra! h
  obtain ⟨C,hC⟩ :=hr
  obtain ⟨hC,hc⟩ :=(d.mem_giants r C).mp hC
  obtain ⟨x,rfl⟩ :=(d.mem_cells r C).mp hC
  rw [d.zb8 h x,zd.card_singleton] at hc
  omega


def M: xR:=sSup {r: xR | (d.Y7 r).Nonempty}

lemma zbC (hn: 2<=za P) (r: xR):
  (d.Y7 r).Nonempty ↔ r<=d.M:=by
 have hne: Wt {t: xR | (d.Y7 t).Nonempty} :=⟨-d.radius,d.zea hn le_rfl⟩
 have hbd: WC {t: xR | (d.Y7 t).Nonempty} :=⟨d.radius,fun t ht=>d.zae hn ht⟩
 exact ⟨fun hr=>le_csSup hbd hr,fun hr=>
  d.giants_mono hr (d.isClosed_giants.csSup_mem hne hbd)⟩

lemma zfP (hn: 2<=za P): -d.radius<=d.M∧d.M<=d.radius:=by
 constructor
 · exact (d.zbC hn _).mp (d.zea hn le_rfl)
 · exact d.zae hn ((d.zbC hn _).mpr le_rfl)

omit [zi P] in
lemma zaE (x: P): zr (fun r: xR=>d.cell r x):=by
 apply measurable_finset_iff.mpr
 intro y
 simp only [mem_cell,share]
 exact zE.or (jX.mp (jZ j1 zE))

lemma zcA: zr d.cells:=by
 have hm: zr (fun r: xR=>fun x: P=>d.cell r x):=
  wl.mpr (d.zaE)
 exact (zV (fun f: P → zd P=>zb.image f)).comp hm

lemma zaQ: zr d.Y7:=
 (zV (fun s: zd (zd P)=>
  s.filter (fun C: zd P=>za P<2*C.card))).comp d.zcA

lemma measurable_giant: zr d.zbA:=
 (zV (fun s: zd (zd P)=>s.biUnion id)).comp d.zaQ

lemma measurable_giantIndicator: zr d.ZN:=
 (zV (fun s: zd (zd P)=>if s.Nonempty then (1: xR) else 0)).comp
  d.zaQ

lemma QE (x: P): zr (fun r=>d.Yf r x):=by
 have hm: zr (fun r: xR=>(d.Y7 r,d.zbA r)):=
  d.zaQ.prodMk d.measurable_giant
 exact (zV
  (fun st: zd (zd P) × zd P=>if st.1.Nonempty∧x ∉ st.2 then (1: xR) else 0)).comp hm

lemma measurable_pairOverlap (x y: P): zr (fun r=>d.YY r x y):=by
 have hm: zr (fun r: xR=>if d.share r x y then (1: xR) else 0):=by
  apply qE _ zE zE
  apply jX.mpr
  exact zE.or (jX.mp (jZ j1 zE))
 have ht: zr (fun r=>
   (if d.share r x y then (1: xR) else 0) - d.ZN r+
    d.Yf r x+d.Yf r y):=
  ((hm.sub d.measurable_giantIndicator).add (d.QE x)).add
   (d.QE y)
 simpa only [Z9] using ht

lemma Zr (r: xR) (x: P):
  0<=d.Yf r x∧d.Yf r x<=1:=by
 unfold Yf
 split_ifs<;>norm_num

lemma Qj (r: xR) (x y: P):
   0<=d.YY r x y∧d.YY r x y<=2:=by
 have lo: 0<=d.YY r x y:=by
   unfold YY Z8
   apply Multiset.sum_nonneg
   intro t ht
   obtain ⟨C,hC,rfl⟩ :=Wx.mp ht
   split_ifs<;>norm_num
 refine ⟨lo,?_⟩
 rw [Z9]
 have hx:=(d.Zr r x).2
 have hy:=(d.Zr r y).2
 by_cases hg: (d.Y7 r).Nonempty
 · simp only [ZN,hg,reduceIte]
   split_ifs<;>linarith
 · simp [ZN,Yf,hg]
   split_ifs<;>norm_num

lemma zbj (hn: 2<=za P) {r: xR} (hr: r<= -d.radius)
  (x: P): d.Yf r x=0:=by
 have hg: zb ∈ d.Y7 r:=(d.mem_giants r _).mpr ⟨
  (d.mem_cells r _).mpr ⟨x,d.zaX hr x⟩,by simp only [zN]; omega⟩
 simp [Yf,d.zcI hg]

lemma zaY (hn: 2<=za P) {r: xR} (hr: d.radius<r)
  (x: P): d.Yf r x=0:=by
 have hg: ¬(d.Y7 r).Nonempty:=fun hg=>not_le.mpr hr (d.zae hn hg)
 simp [Yf,hg]

lemma pairOverlap_zero_low (hn: 2<=za P) {r: xR} (hr: r<= -d.radius)
  (x y: P): d.YY r x y=0:=by
 have hxy: d.share r x y:=qY (hr.trans (abs_le.mp (d.ZG x y)).1)
 simp [Z9,ZN,d.zea hn hr,
  d.zbj hn hr,hxy]

lemma pairOverlap_zero_high (hn: 2<=za P) {r: xR} (hr: d.radius<r)
  (x y: P) (hxy: x≠y): d.YY r x y=0:=by
 have hg: ¬(d.Y7 r).Nonempty:=fun hg=>not_le.mpr hr (d.zae hn hg)
 have hs: ¬d.share r x y:=by
  simp only [share,hxy,false_or]
  exact not_le.mpr ((abs_le.mp (d.ZG x y)).2.trans_lt hr)
 simp [Z9,ZN,hg,hs,d.zaY hn hr]

def Yh (x: P): xR:= ∫ r: xR,d.Yf r x

def YM (x y: P) (_: x≠y): xR:= ∫ r: xR,d.YY r x y

lemma ZX {f: xR → xR} {a b C: xR}
  (hm: zr f) (hb: ∀ r,‖f r‖ <=C)
  (hz: ∀ r ∉ JP a b,f r=0): zx f:=by
 have hi: IntegrableOn f (JP a b):=
  IntegrableOn.of_bound qm hm.aestronglyMeasurable C
   (zH hb)
 have he: (JP a b).indicator f=f:=by
  apply Set.indicator_eq_self.mpr
  intro r hr
  by_contra hn
  exact hr (hz r hn)
 simpa only [he] using hi.integrable_indicator J4

lemma WZ (hn: 2<=za P) (x: P):
   ∀ r ∉ JP (-d.radius) d.radius,d.Yf r x=0:=by
 intro r hr
 by_cases hlo: r<= -d.radius
 · exact d.zbj hn hlo x
 · exact d.zaY hn
    (jo (fun hhi=>hr ⟨qH hlo,hhi⟩)) x

lemma zax (hn: 2<=za P) (x y: P) (hxy: x≠y):
   ∀ r ∉ JP (-d.radius) d.radius,d.YY r x y=0:=by
 intro r hr
 by_cases hlo: r<= -d.radius
 · exact d.pairOverlap_zero_low hn hlo x y
 · exact d.pairOverlap_zero_high hn
    (jo (fun hhi=>hr ⟨qH hlo,hhi⟩)) x y hxy

lemma Y5 (hn: 2<=za P) (x: P):
   zx (fun r=>d.Yf r x):=by
 apply ZX (d.QE x) (C:=1)
 · intro r
   rw [zF,zW (d.Zr r x).1]
   exact (d.Zr r x).2
 · exact d.WZ hn x

lemma W6 (hn: 2<=za P) (x y: P) (hxy: x≠y):
   zx (fun r=>d.YY r x y):=by
 apply ZX (d.measurable_pairOverlap x y) (C:=2)
 · intro r
   rw [zF,zW (d.Qj r x y).1]
   exact (d.Qj r x y).2
 · exact d.zax hn x y hxy

lemma zeI {R a: xR} (hR: 0<=R) (ha: a ∈ JP (-R) R):
  (∫ r: xR in JP (-R) R,if r<=a then (1: xR) else 0)=a+R:=by
 rw [integral_Icc_eq_integral_Ioc,← jl (by linarith: -R<=R)]
 change (∫ r: xR in (-R)..R,{r: xR | r<=a}.indicator (fun _=>(1: xR)) r)=a+R
 rw [intervalIntegral.integral_indicator ha,qz]
 simp

lemma zaf (hn: 2<=za P) (x y: P) (hxy: x≠y):
  d.value x y=d.M+d.YM x y hxy - d.Yh x - d.Yh y:=by
 let I:=JP (-d.radius) d.radius
 have hoc: IntegrableOn (fun r: xR=>if r<=d.value x y then (1: xR) else 0) I:=by
  apply IntegrableOn.of_bound qm
   ((zE.ite (jZ j1 zE)
    zE).aestronglyMeasurable) 1
  exact zH (fun r=>by split_ifs<;>norm_num)
 have hgc: IntegrableOn (fun r: xR=>if r<=d.M then (1: xR) else 0) I:=by
  apply IntegrableOn.of_bound qm
   ((zE.ite (jZ j1 zE)
    zE).aestronglyMeasurable) 1
  exact zH (fun r=>by split_ifs<;>norm_num)
 have hs: IntegrableOn (fun r: xR=>(if r<=d.value x y then (1: xR) else 0) -
   (if r<=d.M then (1: xR) else 0)) I:=hoc.sub hgc
 have hx:=(d.Y5 hn x).integrableOn (s:=I)
 have hy:=(d.Y5 hn y).integrableOn (s:=I)
 have ha: IntegrableOn (fun r: xR=>(if r<=d.value x y then (1: xR) else 0) -
   (if r<=d.M then (1: xR) else 0)+d.Yf r x) I:=hs.add hx
 have he: (∫ r in I,d.YY r x y)=
   (∫ r in I,if r<=d.value x y then (1: xR) else 0) -
   (∫ r in I,if r<=d.M then (1: xR) else 0)+
   (∫ r in I,d.Yf r x)+(∫ r in I,d.Yf r y):=by
  calc
   _= ∫ r in I,((if r<=d.value x y then (1: xR) else 0) -
     (if r<=d.M then 1 else 0)+d.Yf r x+d.Yf r y):=by
    apply setIntegral_congr_fun J4
    intro r _
    simp only [Z9,share,hxy,false_or,ZN,
     d.zbC hn]
   _=_:=by rw [integral_add ha hy,integral_add hs hx,integral_sub hoc hgc]
 rw [jr (d.zax hn x y hxy)] at he
 rw [jr (d.WZ hn x),
  jr (d.WZ hn y)] at he
 change d.YM x y hxy=_ at he
 dsimp only [I] at he
 rw [zeI d.zbB (abs_le.mp (d.ZG x y)),
  zeI d.zbB (d.zfP hn)] at he
 change d.YM x y hxy=_ - _+d.Yh x+d.Yh y at he
 linarith

lemma Zu (x: P): 0<=d.Yh x:=
 jV (fun r=>(d.Zr r x).1)

lemma zaZ (x y: P) (hxy: x≠y): 0<=d.YM x y hxy:=
 jV (fun r=>(d.Qj r x y).1)

lemma Q7 {f: xR → xR} {R C: xR} (hR: 0<=R)
  (hi: zx f) (hb: ∀ r,f r<=C)
  (hz: ∀ r ∉ JP (-R) R,f r=0): (∫ r,f r)<=2*R*C:=by
 rw [← jr hz]
 have hh:=integral_mono (hi.integrableOn (s:=JP (-R) R))
  (jY (s:=JP (-R) R) (μ:=volume)
   (C:=C) (qm.ne)) (fun r=>hb r)
 rw [setIntegral_const] at hh
 simp only [zm.real,qZ,w2,
  jq (by linarith: 0<=R+R),JK] at hh
 nlinarith

lemma zfr (hn: 2<=za P) (x: P): d.Yh x<=2*d.radius:=by
 have hh:=Q7 d.zbB (d.Y5 hn x)
  (fun r=>(d.Zr r x).2) (d.WZ hn x)
 change d.Yh x<=_ at hh
 simpa only [mul_one] using hh

lemma zei (hn: 2<=za P) (x y: P) (hxy: x≠y):
  d.YM x y hxy<=4*d.radius:=by
 have hh:=Q7 d.zbB (d.W6 hn x y hxy)
  (fun r=>(d.Qj r x y).2) (d.zax hn x y hxy)
 change d.YM x y hxy<=_ at hh
 linarith

lemma zfD (hn: 2<=za P) (hzero: ∀ x y,d.value x y=0):
    d.M=0∧(∀ x,d.Yh x=0)∧
      (∀ x y (hxy: x≠y),d.YM x y hxy=0):=by
  have hr: d.radius=0:=by simp [radius,hzero]
  refine ⟨?_,?_,?_⟩
  · have:=d.zfP hn
    rw [hr] at this
    linarith [this.1,this.2]
  · intro x
    have:=d.zfr hn x
    rw [hr] at this
    linarith [d.Zu x]
  · intro x y hxy
    have:=d.zei hn x y hxy
    rw [hr] at this
    linarith [d.zaZ x y hxy]


variable {Ω: Type u3} [zu Ω] (D: Ω → Yi P)
 (hD: ∀ x y,zr (fun ω=>(D ω).value x y))
 (R: Ω → xR) (hR: zr R)
include hD hR

omit [zi P] in
lemma measurable_cell_param (x: P): zr (fun ω=>(D ω).cell (R ω) x):=by
 apply measurable_finset_iff.mpr
 intro y
 simp only [mem_cell,share]
 exact zE.or (jX.mp (jZ hR (hD x y)))

lemma zay: zr (fun ω=>(D ω).cells (R ω)):=by
 have hm: zr (fun ω=>fun x: P=>(D ω).cell (R ω) x):=
  wl.mpr (measurable_cell_param D hD R hR)
 exact (zV (fun f: P → zd P=>zb.image f)).comp hm

lemma Qs: zr (fun ω=>(D ω).Y7 (R ω)):=
 (zV (fun s: zd (zd P)=>
  s.filter (fun C: zd P=>za P<2*C.card))).comp
   (zay D hD R hR)

lemma measurable_giant_param: zr (fun ω=>(D ω).zbA (R ω)):=
 (zV (fun s: zd (zd P)=>s.biUnion id)).comp
  (Qs D hD R hR)

lemma measurable_giantIndicator_param: zr (fun ω=>(D ω).ZN (R ω)):=
 (zV (fun s: zd (zd P)=>if s.Nonempty then (1: xR) else 0)).comp
  (Qs D hD R hR)

lemma W2 (x: P): zr (fun ω=>(D ω).Yf (R ω) x):=by
 have hm:=(Qs D hD R hR).prodMk (measurable_giant_param D hD R hR)
 exact (zV
  (fun st: zd (zd P) × zd P=>if st.1.Nonempty∧x ∉ st.2 then (1: xR) else 0)).comp hm

lemma measurable_pairOverlap_param (x y: P): zr (fun ω=>(D ω).YY (R ω) x y):=by
 have hm: zr (fun ω=>if (D ω).share (R ω) x y then (1:xR) else 0):=by
  apply qE _ zE zE
  apply jX.mpr
  exact zE.or (jX.mp (jZ hR (hD x y)))
 have hh: zr (fun ω=>(if (D ω).share (R ω) x y then (1:xR) else 0) -
   (D ω).ZN (R ω)+(D ω).Yf (R ω) x+(D ω).Yf (R ω) y):=
  ((hm.sub (measurable_giantIndicator_param D hD R hR)).add
  (W2 D hD R hR x)).add
  (W2 D hD R hR y)
 simpa only [Z9,jB,Wu] using hh

omit hR
lemma QM (x: P): zr (fun ω=>(D ω).Yh x):=by
 have hm: zr (fun p: Ω × xR=>(D p.1).Yf p.2 x):=
  W2 (P:=P) (Ω:=Ω × xR) (fun p: Ω × xR=>D p.1)
   (fun x y=>(hD x y).comp zY) JC z2 x
 simpa only [Yh] using hm.stronglyMeasurable.integral_prod_right.measurable

lemma zag (x y: P) (hxy: x≠y):
  zr (fun ω=>(D ω).YM x y hxy):=by
 have hm: zr (fun p: Ω × xR=>(D p.1).YY p.2 x y):=
  measurable_pairOverlap_param (P:=P) (Ω:=Ω × xR) (fun p: Ω × xR=>D p.1)
   (fun x y=>(hD x y).comp zY) JC z2 x y
 simpa only [YM] using hm.stronglyMeasurable.integral_prod_right.measurable

lemma measurable_M_param (hn: 2<=za P): zr (fun ω=>(D ω).M):=by
 obtain ⟨x,hx,y,hy,hxy⟩ :=j6.mp (show 1<(zb: zd P).card by simpa using (show 1<za P by omega))
 have hh:=(((hD x y).sub (zag D hD x y hxy)).add
  (QM D hD x)).add (QM D hD y)
 have he: (fun ω=>(D ω).value x y - (D ω).YM x y hxy+
   (D ω).Yh x+(D ω).Yh y)=(fun ω=>(D ω).M):=by
  funext ω
  have:=(D ω).zaf hn x y hxy
  linarith
 change zr (fun ω=>(D ω).value x y - (D ω).YM x y hxy+
   (D ω).Yh x+(D ω).Yh y) at hh
 rwa [he] at hh

variable {μ: zm Ω} (hi: ∀ x y,zx (fun ω=>(D ω).value x y) μ)
include hi

omit [zi P] in
omit hD in
lemma Qt: zx (fun ω=>(D ω).radius) μ:=by
 unfold radius
 exact zt _ (fun x _=>zt _ (fun y _=>(hi x y).abs))

lemma ZO (hn: 2<=za P) (x: P):
  zx (fun ω=>(D ω).Yh x) μ:=by
 apply zx.mono' ((Qt D hi).const_mul 2)
  (QM D hD x).aestronglyMeasurable
 filter_upwards with ω
 rw [zF,zW ((D ω).Zu x)]
 exact (D ω).zfr hn x

lemma zah (hn: 2<=za P) (x y: P) (hxy: x≠y):
  zx (fun ω=>(D ω).YM x y hxy) μ:=by
 apply zx.mono' ((Qt D hi).const_mul 4)
  (zag D hD x y hxy).aestronglyMeasurable
 filter_upwards with ω
 rw [zF,zW ((D ω).zaZ x y hxy)]
 exact (D ω).zei hn x y hxy

lemma integrable_M_param (hn: 2<=za P): zx (fun ω=>(D ω).M) μ:=by
 apply zx.mono' (Qt D hi) (measurable_M_param D hD hn).aestronglyMeasurable
 filter_upwards with ω
 rw [zF]
 exact abs_le.mpr ((D ω).zfP hn)

lemma integral_depth_identity (hn: 2<=za P) (x y: P) (hxy: x≠y):
  (∫ ω,(D ω).value x y ∂μ)=
   (∫ ω,(D ω).M ∂μ)+(∫ ω,(D ω).YM x y hxy ∂μ) -
   (∫ ω,(D ω).Yh x ∂μ) - (∫ ω,(D ω).Yh y ∂μ):=by
 have hiM:=integrable_M_param D hD hi hn
 have hiL:=zah D hD hi hn x y hxy
 have hix:=ZO D hD hi hn x
 have hiy:=ZO D hD hi hn y
 calc
  _= ∫ ω,(D ω).M+(D ω).YM x y hxy - (D ω).Yh x - (D ω).Yh y ∂μ:=by
   apply jD
   exact zH (fun ω=>(D ω).zaf hn x y hxy)
  _=_:=by
   have Yc: zx (fun ω=>(D ω).M+(D ω).YM x y hxy) μ:=hiM.add hiL
   have Yd: zx (fun ω=>(D ω).M+(D ω).YM x y hxy - (D ω).Yh x) μ:=Yc.sub hix
   rw [integral_sub Yd hiy,integral_sub Yc hix,integral_add hiM hiL]

end Yi
end WeakPinned.Yn

end OAI
end

section
namespace OAI

universe u1 u2 u3

open NumberField
open scoped BigOperators
open MeasureTheory
open scoped Topology



open MeasureTheory
open scoped Topology ENNReal
namespace WeakPinned.YT

def zdR (l s x: xR): ℤ:= ⌊(x-s)/l⌋
def QN (l s x y: xR): xR:=if zdR l s x=zdR l s y then 1 else 0

lemma bin_period {l: xR} (hl: 0<l) (s x: xR):
  zdR l (s+l) x=zdR l s x - 1:=by
 unfold zdR
 rw [show (x-(s+l))/l=(x-s)/l - 1 by field_simp; ring]
 exact Int.floor_sub_one _

lemma zff {l: xR} (hl: 0<l) (x y: xR):
  Ji (fun s=>QN l s x y) l:=by
 intro s
 simp [QN,bin_period hl]

lemma shares_symm (l s x y: xR): QN l s x y=QN l s y x:=by
 simp only [QN,eq_comm]

lemma zb9 (l x y: xR): zr (fun s=>QN l s x y):=by
 apply qE _ zE zE
 exact jv
  (((zE.sub j1).div_const l).floor)
  (((zE.sub j1).div_const l).floor)

lemma bin_small_shift {l x s: xR} (hl: 0<l) (hs: s ∈ Jc x (x+l)):
   zdR l s x= -1:=by
 apply Int.floor_eq_iff.mpr
 constructor
 · apply (jE hl).mpr
   norm_num
   linarith [hs.2]
 · apply (Jl hl).mpr
   norm_num
   linarith [hs.1]

lemma shares_small_shift {l x y s: xR} (hl: 0<l) (hxy: x<=y)
  (hs: s ∈ Jc x (x+l)): QN l s x y=if y<s then 1 else 0:=by
 have he: zdR l s y= -1 ↔ y<s:=by
  simp only [zdR,Int.floor_eq_iff]
  constructor
  · intro h
    have:=(Jl hl).mp h.2
    norm_num at this
    linarith
  · intro h
    constructor
    · apply (jE hl).mpr
      norm_num
      linarith [hs.2]
    · apply (Jl hl).mpr
      norm_num
      linarith
 simp only [QN,bin_small_shift hl hs,eq_comm (a:=(-1: ℤ))]
 simp only [he]

lemma zeJ {l: xR} (hl: 0<l) (x y: xR):
   (∫ s: xR in Jc 0 l,QN l s x y)=max 0 (l-|x-y|):=by
 wlog hxy: x<=y
 · simpa only [shares_symm l _ x y,Js x y] using this hl y x (qH hxy)
 have hp:=(zff hl x y).intervalIntegral_add_eq 0 x
 simp only [zero_add] at hp
 rw [jl hl.le,
   jl (by linarith: x<=x+l)] at hp
 rw [hp]
 have he: (∫ s: xR in Jc x (x+l),QN l s x y)=
     ∫ s: xR in Jc x (x+l),if y<s then (1: xR) else 0:=by
   apply setIntegral_congr_fun jP
   intro s hs
   exact shares_small_shift hl hxy hs
 rw [he]
 change (∫ s: xR in Jc x (x+l),(Wo y).indicator (fun _=>(1: xR)) s)=_
 rw [setIntegral_indicator wm]
 rw [show Jc x (x+l) ∩ Wo y=Jc y (x+l) by
   ext s; simp only [Set.mem_inter_iff,wv,Set.mem_Ioi]; constructor
   · rintro ⟨⟨Yc,Yd⟩,h₃⟩; exact ⟨h₃,Yd⟩
   · intro h; exact ⟨⟨hxy.trans_lt h.1,h.2⟩,h.1⟩]
 rw [setIntegral_const]
 simp only [zm.real,Jm,JK,mul_one,qv]
 rw [Wg (sub_nonpos.mpr hxy)]
 rw [max_comm]
 congr 1
 ring

lemma zdb (l x y a b: xR):
  IntegrableOn (fun s=>QN l s x y) (Jc a b):=by
 apply IntegrableOn.of_bound measure_Ioc_lt_top (zb9 l x y).aestronglyMeasurable 1
 exact zH (fun s=>by unfold QN; split_ifs<;>norm_num)

lemma zdy {l: xR} (hl: 0<l) {s x y: xR}
   (h: zdR l s x=zdR l s y): |x-y| <l:=by
 have hx:=wb ((x-s)/l)
 have hy:=JD ((y-s)/l)
 have hx' :=wb ((y-s)/l)
 have hy' :=JD ((x-s)/l)
 change (zdR l s x: xR)<=(x-s)/l at hx
 change (y-s)/l<(zdR l s y: xR)+1 at hy
 change (zdR l s y: xR)<=(y-s)/l at hx'
 change (x-s)/l<(zdR l s x: xR)+1 at hy'
 rw [h] at hx hy'
 rw [abs_lt]
 constructor
 · have: (y-s)/l<(x-s)/l+1:=by linarith
   have hh:=(Jl hl).mp this
   field_simp at hh
   linarith
 · have: (x-s)/l<(y-s)/l+1:=by linarith
   have hh:=(Jl hl).mp this
   field_simp at hh
   linarith

lemma zfQ {l: xR} (hl: 0<l) (s x: xR) (b: ℤ):
  zdR (2*l) (s+b*l) x=(zdR l s x-b)/2:=by
 unfold zdR
 rw [show (x-(s+b*l))/(2*l)=((x-s)/l-b)/2 by field_simp; ring]
 have hh:=Int.floor_div_natCast (((x-s)/l)-(b:xR)) 2
 norm_num only [Nat.cast_ofNat,Int.floor_sub_intCast] at hh
 exact hh

lemma zeY {l: xR} (hl: 0<l) (s x y: xR) (b: ℤ)
    (h: zdR l s x=zdR l s y): zdR (2*l) (s+b*l) x=zdR (2*l) (s+b*l) y:=by
  rw [zfQ hl,zfQ hl,h]


def YC (l: xR): zm xR:=
 (zU l)⁻¹ • volume.restrict (Jc 0 l)

lemma W0 {l: xR} (hl: 0<l):
  zo (YC l):=by
 constructor
 simp only [YC,zm.smul_apply,zm.restrict_apply qk,
  Set.univ_inter,Jm,sub_zero,JK]
 exact ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hl)) jA

instance uniformInterval_finite (l: xR): Jj (YC l):=by
 by_cases hl: 0<l
 · let:=W0 hl
   infer_instance
 · have hz: YC l=0:=by
    simp [YC,Set.Ioc_eq_empty_of_le (not_lt.mp hl)]
   rw [hz]
   infer_instance

lemma translate_restrict_Ioc (l: xR):
  (volume.restrict (Jc 0 l)).map (fun x=>x+l)=
   volume.restrict (Jc l (l+l)):=by
 have hh:=(q0 volume l).restrict_preimage
  (jP (a:=l) (b:=l+l))
 have he: (fun x: xR=>x+l) ⁻¹' Jc l (l+l)=Jc 0 l:=by
  ext x
  simp only [Set.mem_preimage,wv]
  constructor<;>intro h<;>constructor<;>linarith [h.1,h.2]
 rw [he] at hh
 exact hh.map_eq

open ProbabilityTheory in

def zbP (l: xR): zm xR:=bernoulliMeasure 0 l ⟨1/2,by norm_num⟩

instance binaryStep_probability (l: xR): zo (zbP l):=by
 unfold zbP
 infer_instance

lemma zfg (l: xR):
   zbP l=(2: ℝ≥0∞)⁻¹ • zm.dirac 0+(2: ℝ≥0∞)⁻¹ • zm.dirac l:=by
 simp only [zbP,ProbabilityTheory.bernoulliMeasure_def]
 rw [← zm.coe_nnreal_smul,← zm.coe_nnreal_smul]
 congr 2
 · rw [← J7]
   change zU ((1:xR)/2)=_
   rw [wh (by norm_num)]
   norm_num
 · rw [← J7]
   change zU (1-(1:xR)/2)=_
   norm_num only [show (1-(1:xR)/2)=1/2 by norm_num]
   rw [wh (by norm_num)]
   norm_num

lemma uniform_double {l: xR} (hl: 0<l):
  (YC l).conv (zbP l)=YC (2*l):=by
 rw [zfg,zm.conv_add,zm.conv_smul_right,
  zm.conv_smul_right,zm.conv_dirac_zero,zm.conv_dirac]
 rw [YC,zm.map_smul,translate_restrict_Ioc]
 have hu: Jc 0 l ∪ Jc l (l+l)=Jc 0 (2*l):=by
  rw [Set.Ioc_union_Ioc_eq_Ioc hl.le (by linarith)]
  congr 1; linarith
 have hd: Disjoint (Jc 0 l) (Jc l (l+l)):=
  Set.disjoint_left.mpr (by intro x Yc Yd; exact (not_lt_of_ge Yc.2) Yd.1)
 rw [smul_smul,smul_smul,← smul_add,← zm.restrict_union hd jP,hu]
 congr 1
 rw [qn (by norm_num: (0:xR)<=2)]
 norm_num [ENNReal.mul_inv]

def Q0: ℕ → zm xR
 | 0=>YC 1
 | n+1=>zbP (2^n)

instance incrementLaw_probability (n: ℕ): zo (Q0 n):=by
 cases n with
 | zero=>exact W0 zero_lt_one
 | succ n=>exact binaryStep_probability _

def Q1: zm (ℕ → xR):=zm.infinitePi Q0
instance axisLaw_probability: zo Q1:=by
 unfold Q1
 infer_instance

def shift (n: ℕ) (ω: ℕ → xR): xR:= ∑ i ∈ wR (n+1),ω i

lemma ZP (n: ℕ): zr (shift n):=by
 exact wS _ (fun i _=>qb i)

lemma shift_zero (ω: ℕ → xR): shift 0 ω=ω 0:=by simp [shift]
lemma zfo (n: ℕ) (ω: ℕ → xR):
 shift (n+1) ω=shift n ω+ω (n+1):=by simp [shift,zd.sum_range_succ]

lemma map_shift (n: ℕ): Q1.map (shift n)=YC (2^n):=by
 induction n with
 | zero=>
    simp only [pow_zero]
    rw [show shift 0=(fun ω=>ω 0) by funext ω; exact shift_zero ω]
    exact zm.infinitePi_map_eval Q0 0
 | succ n ih=>
    have hind:=ProbabilityTheory.iIndepFun_infinitePi
     (P:=Q0) (X:=fun _=>id) (fun _=>j1)
    have hi:=hind.indepFun_finsetSum_of_notMem
     (fun i=>qb i) (s:=wR (n+1)) (i:=n+1) (by simp)
    have he: (∑ j ∈ wR (n+1),(fun ω: ℕ → xR=>id (ω j)))=shift n:=by
     funext ω
     simp [shift]
    rw [he] at hi
    have hm:=hi.map_add_eq_map_conv_map₀ (ZP n).aemeasurable
     (qb (n+1)).aemeasurable
    change Q1.map (fun ω=>shift n ω+ω (n+1))=_ at hm
    simp only [← zfo] at hm
    change Q1.map (shift (n+1))=(Q1.map (shift n)).conv ((zm.infinitePi Q0).map (fun f=>f (n+1))) at hm
    rw [ih,zm.infinitePi_map_eval Q0 (n+1)] at hm
    rw [Q0,uniform_double (by positivity)] at hm
    simpa only [pow_succ,mul_comm (2^n) (2:xR)] using hm

lemma integral_uniform_shares {l: xR} (hl: 0<l) (x y: xR):
  (∫ s,QN l s x y ∂YC l)=max 0 (1-|x-y|/l):=by
 rw [YC,qF,zeJ hl]
 simp only [Wh,jq hl.le,JK]
 rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr hl.le),mul_zero]
 congr 1
 field_simp

lemma integral_shift_shares (n: ℕ) (x y: xR):
  (∫ ω,QN (2^n) (shift n ω) x y ∂Q1)=
   max 0 (1-|x-y|/(2^n)):=by
 rw [← integral_map (ZP n).aemeasurable
  (zb9 (2^n) x y).aestronglyMeasurable,map_shift]
 exact integral_uniform_shares (by positivity) x y

lemma integral_shares_nat_periods {l: xR} (hl: 0<l) (k: ℕ) (x y: xR):
  (∫ s in Jc 0 (k*l),QN l s x y)=(k:xR)*max 0 (l-|x-y|):=by
 have hh:=(zff hl x y).intervalIntegral_add_zsmul_eq (k:ℤ) 0
  (fun a b=>⟨zdb l x y a b,zdb l x y b a⟩)
 simp only [zero_add,zsmul_eq_mul,Int.cast_natCast,
  jl (by positivity: (0:xR)<=k*l),
  jl hl.le,zeJ hl] at hh
 exact hh

lemma integral_fine_shares (n: ℕ) (x y: xR):
  (∫ ω,QN ((2:xR)^(- (n:ℤ))) (shift 0 ω) x y ∂Q1)=
   max 0 (1-|x-y|/((2:xR)^(- (n:ℤ)))):=by
 rw [← integral_map (ZP 0).aemeasurable
  (zb9 _ x y).aestronglyMeasurable,map_shift]
 simp only [pow_zero,YC,Wc,inv_one,one_smul]
 have hl: 0<(2:xR)^(-(n:ℤ)):=by positivity
 have he: ((2^n:ℕ):xR)*(2:xR)^(-(n:ℤ))=1:=by
  simp [zpow_neg,wc]
 have hh:=integral_shares_nat_periods hl (2^n) x y
 rw [he] at hh
 rw [hh,mul_max_of_nonneg _ _ (by positivity: (0:xR)<=((2^n:ℕ):xR)),mul_zero]
 congr 1
 simp only [Nat.cast_pow,Nat.cast_ofNat,zpow_neg,wc,div_inv_eq_mul]
 field_simp

lemma binaryStep_ae (l: xR): ∀ᵐ x ∂zbP l,x=0∨x=l:=by
 rw [zfg]
 simp only [ae_add_measure_iff]
 constructor
 · apply zm.ae_smul_measure
   exact (ae_dirac_iff (by measurability)).mpr (Wd rfl)
 · apply zm.ae_smul_measure
   exact (ae_dirac_iff (by measurability)).mpr (qY rfl)

lemma axis_increment_ae (n: ℕ):
  ∀ᵐ ω ∂Q1,ω (n+1)=0∨ω (n+1)=(2:xR)^n:=by
 have hh: ∀ᵐ x ∂Q0 (n+1),x=0∨x=(2:xR)^n:=binaryStep_ae _
 apply ae_of_ae_map (μ:=Q1) (f:=fun ω: ℕ → xR=>ω (n+1))
  (p:=fun x: xR=>x=0∨x=(2:xR)^n) (qb (n+1)).aemeasurable
 simpa only [Q1,zm.infinitePi_map_eval] using hh

lemma bins_nested_ae (n: ℕ) (x y: xR):
    ∀ᵐ ω ∂Q1,zdR (2^n) (shift n ω) x=zdR (2^n) (shift n ω) y →
      zdR (2^(n+1)) (shift (n+1) ω) x=zdR (2^(n+1)) (shift (n+1) ω) y:=by
  filter_upwards [axis_increment_ae n] with ω hω
  intro h
  rcases hω with hω | hω
  · simpa only [zfo,hω,pow_succ,mul_comm (2^n) (2:xR),
      Int.cast_zero,zero_mul,add_zero] using zeY (by positivity) (shift n ω) x y 0 h
  · simpa only [zfo,hω,pow_succ,mul_comm (2^n) (2:xR),
      Int.cast_one,one_mul] using zeY (by positivity) (shift n ω) x y 1 h


abbrev Zh:=(ℕ → xR) × (ℕ → xR)
def Yt: zm Zh:=Q1.prod Q1
instance squareLaw_probability: zo Yt:=by
 unfold Yt
 infer_instance

def Qk (m: ℤ) (ω: ℕ → xR): xR:=shift m.toNat ω

def Yz (m: ℤ) (ω: Zh) (x y: xR × xR): Prop:=
 zdR ((2:xR)^m) (Qk m ω.1) x.1=zdR ((2:xR)^m) (Qk m ω.1) y.1∧
 zdR ((2:xR)^m) (Qk m ω.2) x.2=zdR ((2:xR)^m) (Qk m ω.2) y.2

lemma Qe (m: ℤ) (x y: xR × xR):
   jH {ω | Yz m ω x y} :=by
 unfold Yz zdR Qk
 apply w4
 · exact jv
    (((zE.sub ((ZP _).comp zY)).div_const _).floor)
    (((zE.sub ((ZP _).comp zY)).div_const _).floor)
 · exact jv
    (((zE.sub ((ZP _).comp z2)).div_const _).floor)
    (((zE.sub ((ZP _).comp z2)).div_const _).floor)

lemma zca (m: ℤ) (x y: xR):
   (∫ ω,QN ((2:xR)^m) (Qk m ω) x y ∂Q1)=
    max 0 (1-|x-y|/((2:xR)^m)):=by
 cases m with
 | ofNat n=>
    change (∫ ω,QN ((2:xR)^(n:ℤ)) (shift n ω) x y ∂Q1)=
     max 0 (1-|x-y|/((2:xR)^(n:ℤ)))
    simpa only [wc] using integral_shift_shares n x y
 | negSucc n=>
    simpa [Qk,Int.negSucc_eq,qc] using
     integral_fine_shares (n+1) x y

lemma zdc (m: ℤ) (x y: xR × xR):
  Yt.real {ω | Yz m ω x y} =
   max 0 (1-|x.1-y.1|/((2:xR)^m))*max 0 (1-|x.2-y.2|/((2:xR)^m)):=by
 rw [← integral_indicator_one (Qe m x y)]
 have he: (fun ω: Zh=>qV {ω | Yz m ω x y} 1 ω)=
   (fun ω=>QN ((2:xR)^m) (Qk m ω.1) x.1 y.1*
    QN ((2:xR)^m) (Qk m ω.2) x.2 y.2):=by
  funext ω
  simp only [qV,JF,Yz,QN,Pi.one_apply]
  by_cases Yc: zdR ((2:xR)^m) (Qk m ω.1) x.1=zdR ((2:xR)^m) (Qk m ω.1) y.1<;>
   by_cases Yd: zdR ((2:xR)^m) (Qk m ω.2) x.2=zdR ((2:xR)^m) (Qk m ω.2) y.2<;>
   simp [Yc,Yd]
 rw [he,Yt,integral_prod_mul (fun ω: ℕ → xR=>QN ((2:xR)^m) (Qk m ω) x.1 y.1)
  (fun ω: ℕ → xR=>QN ((2:xR)^m) (Qk m ω) x.2 y.2),
  zca,zca]

lemma max_sharing_bound {a b: xR} (ha: 0<=a) (hb: 0<=b):
   1 - max 0 (1-a)*max 0 (1-b)<=a+b:=by
 by_cases ha' : a<=1
 · by_cases hb' : b<=1
   · rw [Jr (by linarith),Jr (by linarith)]
     nlinarith [mul_nonneg ha hb]
   · rw [Jk (show 1-b<=0 by linarith)]
     nlinarith
 · rw [Jk (by linarith)]
   nlinarith

lemma zbk (m: ℤ) (x y: xR × xR):
  Yt.real {ω | ¬ Yz m ω x y} <=
   (|x.1-y.1|+|x.2-y.2|)/((2:xR)^m):=by
 change Yt.real {ω | Yz m ω x y}ᶜ<=_
 rw [measureReal_compl (Qe m x y),probReal_univ,
  zdc,add_div]
 exact max_sharing_bound (by positivity) (by positivity)

lemma WS (x y: xR × xR):
  ∀ᵐ ω ∂Yt,∃ n: ℕ,Yz n ω x y:=by
 rw [ae_iff]
 apply (measureReal_eq_zero_iff).mp
 apply jM _ (measureReal_nonneg)
 have hb (n: ℕ): Yt.real {ω | ¬ ∃ n: ℕ,Yz n ω x y} <=
   (|x.1-y.1|+|x.2-y.2|)/((2:xR)^n):=by
  refine (measureReal_mono (s₂:= {ω | ¬ Yz (n:ℤ) ω x y})
   (by intro ω h hn; exact h ⟨n,hn⟩)).trans ?_
  simpa only [wc] using zbk (n:ℤ) x y
 exact le_of_tendsto_of_tendsto' zX
  (zX.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num: (1:xR)<2))) hb

lemma zeK (m: ℤ) (x y: xR):
   ∀ᵐ ω ∂Q1,zdR ((2:xR)^m) (Qk m ω) x=zdR ((2:xR)^m) (Qk m ω) y →
    zdR ((2:xR)^(m+1)) (Qk (m+1) ω) x=zdR ((2:xR)^(m+1)) (Qk (m+1) ω) y:=by
 by_cases hm: 0<=m
 · obtain ⟨n,rfl⟩ :=Int.eq_ofNat_of_zero_le hm
   rw [show (n:ℤ)+1=((n+1:ℕ):ℤ) by omega]
   simpa only [Qk,Int.toNat_natCast,wc] using bins_nested_ae n x y
 · have hm' : m+1<=0:=by omega
   filter_upwards with ω
   intro h
   simp only [Qk,qc (by omega: m<=0)] at h
   have hh:=zeY (by positivity: 0<(2:xR)^m) (shift 0 ω) x y 0
   simpa only [Qk,qc (by omega: m<=0),
    qc hm',zpow_add₀ (by norm_num: (2:xR)≠0),zpow_one,
    mul_comm ((2:xR)^m) (2:xR),Int.cast_zero,zero_mul,add_zero] using hh h

lemma zaR (m: ℤ) (x y: xR × xR):
  ∀ᵐ ω ∂Yt,Yz m ω x y → Yz (m+1) ω x y:=by
 filter_upwards [zm.quasiMeasurePreserving_fst.ae (zeK m x.1 y.1),
  zm.quasiMeasurePreserving_snd.ae (zeK m x.2 y.2)] with ω hx hy
 exact fun h=>⟨hx h.1,hy h.2⟩

lemma shareAt_symm (m: ℤ) (ω: Zh) (x y: xR × xR):
 Yz m ω x y ↔ Yz m ω y x:=by simp [Yz,eq_comm]
lemma shareAt_trans (m: ℤ) (ω: Zh) (x y z: xR × xR)
  (hxy: Yz m ω x y) (hyz: Yz m ω y z): Yz m ω x z:=
 ⟨hxy.1.trans hyz.1,hxy.2.trans hyz.2⟩

lemma zej (ω: Zh) {x y: xR × xR} (hxy: x≠y):
   BddBelow {m: ℤ | Yz m ω x y} :=by
 have bound {a b: xR} (h: a≠b) (f: ℤ → xR):
    BddBelow {m: ℤ | zdR ((2:xR)^m) (f m) a=zdR ((2:xR)^m) (f m) b} :=by
   obtain ⟨k,hk⟩ :=exists_mem_Ico_zpow (abs_pos.mpr (zT.mpr h)) (by norm_num: (1:xR)<2)
   refine ⟨k,fun m hm=> ?_⟩
   have hh:=zdy (by positivity: 0<(2:xR)^m) hm
   exact (zpow_le_zpow_iff_right₀ (by norm_num: (1:xR)<2)).mp (hk.1.trans hh.le)
 by_cases Yc: x.1=y.1
 · have Yd: x.2≠y.2:=fun Yd=>hxy (ww Yc Yd)
   exact (bound Yd (fun m=>Qk m ω.2)).mono (fun _ h=>h.2)
 · exact (bound Yc (fun m=>Qk m ω.1)).mono (fun _ h=>h.1)

def Y1 (ω: Zh) (x y: xR × xR): ℤ:=sInf {m | Yz m ω x y}

def YK (ω: Zh) (x y: xR × xR): xR:=
 -(Y1 ω x y: xR)*zn 2

lemma minScale_symm (ω: Zh) (x y: xR × xR):
  Y1 ω x y=Y1 ω y x:=by
 unfold Y1
 congr 1
 ext m
 exact shareAt_symm m ω x y

lemma zeC {ω: Zh} {x y: xR × xR} (hxy: x≠y)
  (he: ∃ m,Yz m ω x y): Yz (Y1 ω x y) ω x y:=
 Int.csInf_mem he (zej ω hxy)

lemma zcJ {ω: Zh} {x y: xR × xR} (hxy: x≠y)
  {m: ℤ} (hm: Yz m ω x y): Y1 ω x y<=m:=
 csInf_le (zej ω hxy) hm

lemma Qu {ω: Zh} {x y: xR × xR} (hxy: x≠y)
   (he: ∃ m,Yz m ω x y)
   (hn: ∀ m,Yz m ω x y → Yz (m+1) ω x y) (m: ℤ):
   Yz m ω x y ↔ Y1 ω x y<=m:=by
 constructor
 · exact zcJ hxy
 · intro hm
   have hmono: Monotone (fun k=>Yz k ω x y):=monotone_int_of_le_succ hn
   exact hmono hm (zeC hxy he)

lemma zeL {ω : Zh} {x y : xR × xR} (hxy : x ≠ y) (m : ℤ) :
   Y1 ω x y = m ↔
     (Yz m ω x y ∧ ∀ k : ℤ, k < m → ¬ Yz k ω x y) ∨
     (m = 0 ∧ ¬ ∃ k : ℤ, Yz k ω x y) := by
 by_cases he : ∃ k, Yz k ω x y
 · have hs := zeC hxy he
   constructor
   · intro h
     left
     rw [h] at hs
     refine ⟨hs, fun k hk hks => ?_⟩
     have hh := zcJ hxy hks
     omega
   · rintro (⟨hm,hmin⟩ | ⟨_,hn⟩)
     · apply jM (zcJ hxy hm)
       by_contra h
       exact hmin _ (by omega) hs
     · exact wW (hn he)
 · have hz : Y1 ω x y = 0 := by
     unfold Y1
     rw [show {m | Yz m ω x y} = ∅ by ext m; simp only [JF, Set.mem_empty_iff_false]; exact iff_false_intro (fun h => he ⟨m,h⟩)]
     exact Int.csInf_empty
   simp only [hz]
   constructor
   · intro hm
     exact qY ⟨hm.symm,he⟩
   · rintro (⟨hm,_⟩ | ⟨rfl,_⟩)
     · exact wW (he ⟨m,hm⟩)
     · rfl

lemma ZH {x y : xR × xR} (hxy : x ≠ y) :
   zr (fun ω => Y1 ω x y) := by
 apply wn
 intro m
 change jH {ω | Y1 ω x y = m}
 have he : {ω : Zh | Y1 ω x y = m} =
    ({ω | Yz m ω x y} ∩ {ω | ∀ k < m, ¬Yz k ω x y}) ∪
    ({ω | m = 0} ∩ {ω | ¬∃ k, Yz k ω x y}) := by
   ext ω
   exact zeL hxy m
 rw [he]
 apply jH.union
 · apply (Qe m x y).inter
   have he : {ω : Zh | ∀ k < m, ¬Yz k ω x y} =
     ⋂ k : ℤ, ⋂ (_ : k < m), {ω : Zh | Yz k ω x y}ᶜ := by
    ext ω
    simp
   rw [he]
   exact jp fun k =>
    jp fun (_ : k < m) => (Qe k x y).compl
 · apply (w5 (m = 0)).inter
   have he : {ω : Zh | ¬∃ k, Yz k ω x y} =
     (⋃ k : ℤ, {ω : Zh | Yz k ω x y})ᶜ := by
    ext ω
    simp
   rw [he]
   exact (qT fun k => Qe k x y).compl

lemma zcK {x y: xR × xR} (hxy: x≠y):
  zr (fun ω=>YK ω x y):=by
 exact (((JL (fun n: ℤ=>(n:xR))).comp (ZH hxy)).neg).mul_const _

lemma gridDepth_ultra_ae {x y z: xR × xR} (hxy: x≠y) (hyz: y≠z) (hxz: x≠z):
   ∀ᵐ ω ∂Yt,min (YK ω x y) (YK ω y z)<=YK ω x z:=by
 have hn: ∀ᵐ ω ∂Yt,∀ m: ℤ,
     (Yz m ω x y → Yz (m+1) ω x y)∧
     (Yz m ω y z → Yz (m+1) ω y z):=by
   rw [ae_all_iff]
   intro m
   filter_upwards [zaR m x y,zaR m y z] with ω Yc Yd using ⟨Yc,Yd⟩
 filter_upwards [WS x y,WS y z,hn] with ω Yc Yd hn
 have e₁: ∃ m: ℤ,Yz m ω x y:=by obtain ⟨n,hn⟩ :=Yc; exact ⟨n,hn⟩
 have e₂: ∃ m: ℤ,Yz m ω y z:=by obtain ⟨n,hn⟩ :=Yd; exact ⟨n,hn⟩
 have hm: Y1 ω x z<=max (Y1 ω x y) (Y1 ω y z):=by
   apply zcJ hxz
   apply shareAt_trans _ ω x y z
   · exact (Qu hxy e₁ (fun m=>(hn m).1) _).mpr (Jn _ _)
   · exact (Qu hyz e₂ (fun m=>(hn m).2) _).mpr (j2 _ _)
 have hlog: 0<zn 2:=Je (by norm_num)
 unfold YK
 have hm' : (Y1 ω x z: xR)<=max (Y1 ω x y: xR) (Y1 ω y z: xR):=by exact_mod_cast hm
 by_cases hl: (Y1 ω x y: xR)<=Y1 ω y z
 · rw [Jr hl] at hm'
   apply (wa _ _).trans
   nlinarith
 · rw [Jk (qH hl)] at hm'
   apply (JV _ _).trans
   nlinarith

lemma error_upper_ae {x y: xR × xR} (hxy: x≠y) {R: xR} (hR: 0<R)
  (hgap: R<= |x.1-y.1|+|x.2-y.2|):
  ∀ᵐ ω ∂Yt,YK ω x y+zn R<=zn 2:=by
 filter_upwards [WS x y] with ω he
 obtain ⟨n,hn⟩ :=he
 have hs:=zeC hxy ⟨n,hn⟩
 have Yc:=zdy (by positivity: 0<(2:xR)^(Y1 ω x y)) hs.1
 have Yd:=zdy (by positivity: 0<(2:xR)^(Y1 ω x y)) hs.2
 have hr: R<=2*(2:xR)^(Y1 ω x y):=by linarith
 have hh:=JW hR hr
 rw [JI (by norm_num: (2:xR)≠0) (by positivity),Wi] at hh
 unfold YK
 linarith

lemma error_lower_tail {x y: xR × xR} (hxy: x≠y) {R: xR} (hR: 0<R)
  (hgap: |x.1-y.1|+|x.2-y.2| <=2*R) (u: xR):
  Yt.real {ω | YK ω x y+zn R< -u} <=4*zB (-u):=by
 obtain ⟨m,hm⟩ :=exists_mem_Ico_zpow (mul_pos hR (Jf u))
  (by norm_num: (1:xR)<2)
 have hl: 0<zn 2:=Je (by norm_num)
 have zc9: (m:xR)*zn 2<=zn R+u:=by
  have hh:=JW (by positivity: 0<(2:xR)^m) hm.1
  rw [Wi,JI hR.ne' (Jq _),qI] at hh
  exact hh
 have hsub: {ω | YK ω x y+zn R< -u} ⊆
   {ω | ¬Yz m ω x y} :=by
  intro ω hω hs
  have hk: (Y1 ω x y: xR)<=(m:xR):=by exact_mod_cast zcJ hxy hs
  have:=zs hk hl.le
  change YK ω x y+zn R< -u at hω
  unfold YK at hω
  linarith
 refine (measureReal_mono hsub).trans ((zbk m x y).trans ?_)
 have hpow: 0<(2:xR)^m:=by positivity
 have zeg: R*zB u<2*(2:xR)^m:=by
  simpa only [zpow_add₀ (by norm_num: (2:xR)≠0),zpow_one,mul_comm] using hm.2
 apply (ji hpow).mpr
 have hex: zB u*zB (-u)=1:=by rw [← wd]; simp
 have hh:=zs zeg.le (wT (-u))
 nlinarith

lemma zeZ {x y: xR × xR} (hxy: x≠y) {R: xR} (hR: 0<R)
   (hgap1: R<= |x.1-y.1|+|x.2-y.2|)
   (hgap2: |x.1-y.1|+|x.2-y.2| <=2*R) {u: xR} (_hu: 0<=u):
   Yt.real {ω | u< |YK ω x y+zn R|} <=4*zB (-u):=by
 by_cases hsmall: u<=zn 2
 · have hp: Yt.real {ω | u< |YK ω x y+zn R|} <=1:=
    measureReal_le_one
   have hex: (1:xR)/2<=zB (-u):=by
    have:=q1.mpr (neg_le_neg hsmall)
    rw [Real.exp_neg,JY (by norm_num: (0:xR)<2)] at this
    simpa only [one_div] using this
   linarith
 · have hle: Yt.real {ω | u< |YK ω x y+zn R|} <=
      Yt.real {ω | YK ω x y+zn R< -u} :=by
    apply q2 (Jg _ _)
    apply measure_mono_ae
    filter_upwards [error_upper_ae hxy hR hgap1] with ω hω
    intro hh
    rcases lt_abs.mp hh with hh | hh
    · exact wW (hsmall (hh.le.trans hω))
    · change YK ω x y+zn R< -u
      linarith
   exact hle.trans (error_lower_tail hxy hR hgap2 u)

lemma zcb {x y: xR × xR} (hxy: x≠y) {R: xR} (hR: 0<R)
  (hgap1: R<= |x.1-y.1|+|x.2-y.2|)
  (hgap2: |x.1-y.1|+|x.2-y.2| <=2*R):
  (∫⁻ ω,zU |YK ω x y+zn R| ∂Yt)<=zU 4:=by
 rw [qJ Yt
  (by filter_upwards with ω; exact abs_nonneg _)
  (((zcK hxy).add_const _).abs.aemeasurable)]
 have he: IntegrableOn (fun u: xR=>4*zB (-u)) (Wo 0) volume:=by
  change zx (fun u: xR=>4*zB (-u)) (volume.restrict (Wo 0))
  simpa only [w6] using (wo (by norm_num: (-1:xR)<0) 0).const_mul 4
 calc
  _<= ∫⁻ u: xR in Wo 0,zU (4*zB (-u)):=by
   apply lintegral_mono_ae
   filter_upwards [ae_restrict_mem wm] with u hu
   rw [← qK (Jg Yt _)]
   exact j7 (zeZ hxy hR hgap1 hgap2 hu.le)
  _=zU 4:=by
   rw [← jN he (by filter_upwards with u; positivity)]
   congr 1
   rw [zI]
   have hi:=integral_exp_mul_Ioi (by norm_num: (-1:xR)<0) (0:xR)
   simp only [w6,mul_zero,wx,neg_div_neg_eq,div_one] at hi
   rw [hi]
   norm_num

lemma zcB {x y: xR × xR} (hxy: x≠y) {R: xR} (hR: 0<R)
  (hgap1: R<= |x.1-y.1|+|x.2-y.2|)
  (hgap2: |x.1-y.1|+|x.2-y.2| <=2*R):
  zx (fun ω=>YK ω x y+zn R) Yt:=by
 have hm: AEStronglyMeasurable (fun ω=>YK ω x y+zn R) Yt:=
  ((zcK hxy).add_const (zn R)).aestronglyMeasurable
 apply (integrable_norm_iff hm).mp
 refine ⟨hm.norm,?_⟩
 apply (hasFiniteIntegral_iff_ofReal (by filter_upwards with ω; exact wt _)).mpr
 simpa only [zF] using
  (zcb hxy hR hgap1 hgap2).trans_lt ENNReal.ofReal_lt_top

lemma zdV {x y: xR × xR} (hxy: x≠y) {R: xR} (hR: 0<R)
  (hgap1: R<= |x.1-y.1|+|x.2-y.2|)
  (hgap2: |x.1-y.1|+|x.2-y.2| <=2*R):
  (∫ ω,|YK ω x y+zn R| ∂Yt)<=4:=by
 have hi:=(zcB hxy hR hgap1 hgap2).abs
 have hh:=zcb hxy hR hgap1 hgap2
 rw [← jN hi (by filter_upwards with ω; exact abs_nonneg _)] at hh
 have hh' :=q2 (by simp: zU (4:xR)≠ ⊤) hh
 simpa only [jq (jV fun ω=>abs_nonneg _),
  jq (by norm_num: (0:xR)<=4)] using hh'

lemma zdo {x y: xR × xR} (hxy: x≠y) (m: ℤ):
  Yt.real {ω | Y1 ω x y<=m} =
   max 0 (1-|x.1-y.1|/((2:xR)^m))*max 0 (1-|x.2-y.2|/((2:xR)^m)):=by
 have hn: ∀ᵐ ω ∂Yt,∀ k: ℤ,Yz k ω x y → Yz (k+1) ω x y:=by
  rw [ae_all_iff]
  exact fun k=>zaR k x y
 have he: {ω | Y1 ω x y<=m} =ᵐ[Yt] {ω | Yz m ω x y} :=by
  filter_upwards [WS x y,hn] with ω he hn
  apply propext
  obtain ⟨n,hn'⟩ :=he
  exact (Qu hxy ⟨n,hn'⟩ hn m).symm
 rw [JZ,measure_congr he]
 exact zdc m x y

lemma minScale_law_same_gaps {x y x' y' : xR × xR} (hxy: x≠y) (hxy' : x' ≠y')
  (Yc: |x.1-y.1| = |x'.1-y'.1|) (Yd: |x.2-y.2| = |x'.2-y'.2|):
  zm.map (fun ω=>Y1 ω x y) Yt=
   zm.map (fun ω=>Y1 ω x' y') Yt:=by
 apply zm.ext_of_Iic
 intro m
 rw [zm.map_apply (ZH hxy) qA,
  zm.map_apply (ZH hxy') qA]
 apply (qP (Jg _ _) (Jg _ _)).mp
 change Yt.real {ω | Y1 ω x y<=m} =Yt.real {ω | Y1 ω x' y' <=m}
 rw [zdo hxy,zdo hxy',Yc,Yd]

lemma mean_depth_same_gaps {x y x' y' : xR × xR} (hxy: x≠y) (hxy' : x' ≠y')
  (Yc: |x.1-y.1| = |x'.1-y'.1|) (Yd: |x.2-y.2| = |x'.2-y'.2|):
  (∫ ω,YK ω x y ∂Yt)= ∫ ω,YK ω x' y' ∂Yt:=by
 have hf: zr (fun n: ℤ=> -(n:xR)*zn 2):=JL _
 unfold YK
 rw [← integral_map (ZH hxy).aemeasurable hf.aestronglyMeasurable,
   ← integral_map (ZH hxy').aemeasurable hf.aestronglyMeasurable,
   minScale_law_same_gaps hxy hxy' Yc Yd]

lemma minScale_law_double {x y: xR × xR} (hxy: x≠y):
  zm.map (fun ω=>Y1 ω (2*x.1,2*x.2) (2*y.1,2*y.2)) Yt=
   zm.map (fun ω=>Y1 ω x y+1) Yt:=by
 have hd: (2*x.1,2*x.2)≠(2*y.1,2*y.2):=by
  intro h
  apply hxy
  have Yc:=congrArg j0 h
  have Yd:=congrArg JC h
  apply ww<;>dsimp at Yc Yd ⊢ <;>linarith
 apply zm.ext_of_Iic
 intro m
 rw [zm.map_apply (ZH hd) qA,
  zm.map_apply ((ZH hxy).add_const 1) qA]
 apply (qP (Jg _ _) (Jg _ _)).mp
 change Yt.real {ω | Y1 ω (2*x.1,2*x.2) (2*y.1,2*y.2)<=m} =
  Yt.real {ω | Y1 ω x y+1<=m}
 rw [show {ω | Y1 ω x y+1<=m} = {ω | Y1 ω x y<=m-1} by ext ω; simp only [JF]; omega,
  zdo hd,zdo hxy]
 have hpow: (2:xR)^(m-1)=(2:xR)^m/2:=by rw [zpow_sub₀ (by norm_num),zpow_one]
 have hq (a b: xR): |2*a-2*b| /(2:xR)^m= |a-b| /((2:xR)^m/2):=by
  rw [← mul_sub,abs_mul]
  norm_num
  ring
 rw [hpow,hq x.1 y.1,hq x.2 y.2]

lemma za0 {x y: xR × xR} (hxy: x≠y):
  zx (fun ω=>YK ω x y) Yt:=by
 let R:= |x.1-y.1|+|x.2-y.2|
 have hR: 0<R:=by
  by_cases Yc: x.1=y.1
  · have Yd: x.2≠y.2:=fun Yd=>hxy (ww Yc Yd)
    exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr (zT.mpr Yd))
  · exact add_pos_of_pos_of_nonneg (abs_pos.mpr (zT.mpr Yc)) (abs_nonneg _)
 have hi:=zcB hxy hR (le_refl R) (by linarith: R<=2*R)
 have hh:=hi.sub (zM (zn R))
 change zx (fun ω=>(YK ω x y+zn R) - zn R) Yt at hh
 simpa only [add_sub_cancel_right] using hh

lemma mean_depth_double {x y: xR × xR} (hxy: x≠y):
    (∫ ω,YK ω (2*x.1,2*x.2) (2*y.1,2*y.2) ∂Yt)=
      (∫ ω,YK ω x y ∂Yt) - zn 2:=by
  have hd: (2*x.1,2*x.2)≠(2*y.1,2*y.2):=by
    intro h
    apply hxy
    have Yc:=congrArg j0 h
    have Yd:=congrArg JC h
    apply ww<;>dsimp at Yc Yd ⊢ <;>linarith
  have hid: ProbabilityTheory.IdentDistrib
      (fun ω=>Y1 ω (2*x.1,2*x.2) (2*y.1,2*y.2))
      (fun ω=>Y1 ω x y+1) Yt Yt:=
    ⟨(ZH hd).aemeasurable,
      ((ZH hxy).add_const 1).aemeasurable,minScale_law_double hxy⟩
  have hh:=(hid.comp (JL (fun n: ℤ=> -(n:xR)*zn 2))).integral_eq
  change (∫ ω,YK ω (2*x.1,2*x.2) (2*y.1,2*y.2) ∂Yt)=_ at hh
  rw [hh]
  calc
    _= ∫ ω,YK ω x y - zn 2 ∂Yt:=by
      apply jD
      filter_upwards with ω
      simp [YK]
      ring
    _=_:=by rw [integral_sub (za0 hxy) (zM _)]; simp


lemma W1 {T: Type u1} [zu T]
   {W: T → Zh} {X Y: T → xR × xR}
   (hW: zr W) (hX: zr X) (hY: zr Y) (m: ℤ):
   jH {t | Yz m (W t) (X t) (Y t)} :=by
 unfold Yz zdR Qk
 apply w4
 · exact jv
    ((hX.fst.sub ((ZP _).comp hW.fst)).div_const _).floor
    ((hY.fst.sub ((ZP _).comp hW.fst)).div_const _).floor
 · exact jv
    ((hX.snd.sub ((ZP _).comp hW.snd)).div_const _).floor
    ((hY.snd.sub ((ZP _).comp hW.snd)).div_const _).floor

lemma measurable_minScale_param {T : Type u2} [zu T]
  {W : T → Zh} {X Y : T → xR × xR}
  (hW : zr W) (hX : zr X) (hY : zr Y) (hne : ∀ t, X t ≠ Y t) :
  zr (fun t => Y1 (W t) (X t) (Y t)) := by
 apply wn
 intro m
 change jH {t | Y1 (W t) (X t) (Y t) = m}
 have he : {t | Y1 (W t) (X t) (Y t) = m} =
   ({t | Yz m (W t) (X t) (Y t)} ∩
    ⋂ k : ℤ, ⋂ (_ : k < m), {t | Yz k (W t) (X t) (Y t)}ᶜ) ∪
   ({t | m = 0} ∩ (⋃ k : ℤ, {t | Yz k (W t) (X t) (Y t)})ᶜ) := by
  ext t
  simp only [JF, Set.mem_union, Set.mem_inter_iff, Set.mem_iInter,
   Set.mem_compl_iff, Set.mem_iUnion]
  exact zeL (hne t) m
 rw [he]
 exact ((W1 hW hX hY m).inter
  (jp fun k => jp fun (_ : k < m) =>
   (W1 hW hX hY k).compl)).union
  ((w5 (m = 0)).inter (qT fun k =>
   W1 hW hX hY k).compl)

lemma za1 {T: Type u3} [zu T]
  {W: T → Zh} {X Y: T → xR × xR}
  (hW: zr W) (hX: zr X) (hY: zr Y) (hne: ∀ t,X t≠Y t):
  zr (fun t=>YK (W t) (X t) (Y t)):=by
 exact (((JL (fun n: ℤ=>(n:xR))).comp
  (measurable_minScale_param hW hX hY hne)).neg).mul_const _

def ZT (t θ: xR): xR × xR:=(zB t*wX θ,zB t*wY θ)

def Qa (t θ: xR): xR:=
 (∫ ω,YK ω (0,0) (ZT t θ) ∂Yt)+t

lemma Q2 (t θ: xR): (0,0)≠ZT t θ:=by
 intro h
 have he: zB t≠0:=Jq t
 have Yc: wX θ=0:=(mul_eq_zero.mp (congrArg j0 h).symm).resolve_left he
 have Yd: wY θ=0:=(mul_eq_zero.mp (congrArg JC h).symm).resolve_left he
 have hh:=wK θ
 rw [Yc,Yd] at hh
 norm_num at hh

lemma polarPair_gaps (t θ: xR):
   zB t<= |(ZT t θ).1|+|(ZT t θ).2| ∧
   |(ZT t θ).1|+|(ZT t θ).2| <=2*zB t:=by
 have hsum: 1<= |wX θ|+|wY θ| :=by
   have hsq:=wK θ
   have hpos:=mul_nonneg (abs_nonneg (wX θ)) (abs_nonneg (wY θ))
   have hc:=abs_nonneg (wX θ)
   have hs:=abs_nonneg (wY θ)
   nlinarith [sq_abs (wX θ),sq_abs (wY θ)]
 have hsum' : |wX θ|+|wY θ| <=2:=by
   linarith [Real.abs_cos_le_one θ,Real.abs_sin_le_one θ]
 simp only [ZT,abs_mul,abs_of_pos (Jf t)]
 constructor
 · nlinarith [zc hsum (wT t)]
 · nlinarith [zc hsum' (wT t)]

lemma polarMean_integral (t θ: xR):
  Qa t θ= ∫ ω,YK ω (0,0) (ZT t θ)+t ∂Yt:=by
 rw [integral_add (za0 (Q2 t θ)) (zM _)]
 simp [Qa]

lemma polarMean_bound (t θ: xR): |Qa t θ| <=4:=by
 rw [polarMean_integral]
 have hg:=polarPair_gaps t θ
 have hh:=zdV (Q2 t θ) (Jf t)
  (by simpa only [zero_sub,abs_neg] using hg.1)
  (by simpa only [zero_sub,abs_neg] using hg.2)
 rw [qI] at hh
 have hb: |∫ ω,YK ω (0,0) (ZT t θ)+t ∂Yt| <=
   ∫ ω,|YK ω (0,0) (ZT t θ)+t| ∂Yt:=by
  simpa only [zF] using (j3
   (f:=fun ω=>YK ω (0,0) (ZT t θ)+t) (μ:=Yt))
 exact hb.trans hh

lemma measurable_polarPair: zr (fun p: xR × xR=>ZT p.1 p.2):=by
 exact (zY.exp.mul z2.cos).prodMk
  (zY.exp.mul z2.sin)

lemma measurable_polarMean: zr (fun p: xR × xR=>Qa p.1 p.2):=by
 have hm: zr (fun p: (xR × xR) × Zh=>
   YK p.2 (0,0) (ZT p.1.1 p.1.2)):=
  za1 z2 zE
   (measurable_polarPair.comp zY) (fun p=>Q2 _ _)
 have hi: StronglyMeasurable (fun p: xR × xR=> ∫ ω,
   YK ω (0,0) (ZT p.1 p.2) ∂Yt):=
  hm.stronglyMeasurable.integral_prod_right
 exact hi.measurable.add zY

lemma polarPair_double (t θ: xR): ZT (t+zn 2) θ=
  (2*(ZT t θ).1,2*(ZT t θ).2):=by
 simp only [ZT,wd,JY (by norm_num: (0:xR)<2)]
 congr 1<;>ring

lemma polarMean_period_phase (θ: xR): Ji (fun t=>Qa t θ) (zn 2):=by
 intro t
 have hm:=mean_depth_double (Q2 t θ)
 simp only [mul_zero] at hm
 simp only [Qa,polarPair_double,hm]
 ring

lemma polarMean_period_angle (t: xR): Ji (Qa t) (2*Wp):=by
 intro θ
 simp only [Qa,ZT,Real.cos_periodic θ,Real.sin_periodic θ]

lemma zbD {l: xR} (hl: 0<l) (f: xR → xR):
  (∫ x,f x ∂YC l)=l⁻¹* ∫ x in (0:xR)..l,f x:=by
 rw [YC,qF,Wh,
  jq hl.le,JK,jl hl.le]

lemma zaF {l: xR} (hl: 0<l) {f: xR → xR}
  (hf: Ji f l) (a: xR):
  (∫ x,f (x+a) ∂YC l)= ∫ x,f x ∂YC l:=by
 rw [zbD hl,zbD hl,
  intervalIntegral.integral_comp_add_right]
 congr 1
 simpa only [zero_add,add_comm l a] using hf.intervalIntegral_add_eq a 0

lemma uniformInterval_period_sub {l: xR} (hl: 0<l) {f: xR → xR}
    (hf: Ji f l) (a: xR):
    (∫ x,f (a-x) ∂YC l)= ∫ x,f (-x) ∂YC l:=by
  have hp: Ji (fun x=>f (-x)) l:=by
    intro x
    simpa only [neg_add,Jy] using hf.sub_eq (-x)
  have hh:=zaF hl hp (-a)
  simpa only [neg_add,neg_neg,Jy,add_comm] using hh


def zfR: xR:= ∫ ξ,∫ θ,Qa (-ξ) θ
 ∂YC (2*Wp) ∂YC (zn 2)

lemma polar_average_constant (t φ: xR):
  (∫ ξ,∫ θ,Qa (t-ξ) (θ+φ)
   ∂YC (2*Wp) ∂YC (zn 2))=zfR:=by
 simp_rw [zaF (by positivity: 0<2*Wp)
  (polarMean_period_angle _) φ]
 have hp: Ji
   (fun t=> ∫ θ,Qa t θ ∂YC (2*Wp)) (zn 2):=by
  intro x
  apply jD
  filter_upwards with θ
  exact polarMean_period_phase θ x
 exact uniformInterval_period_sub (Je (by norm_num)) hp t

def QT (ξ θ: xR) (z: xC): xC:=
 (zB (-ξ): xC)*q3 ((θ: xC)*wp)*z

def Ym (ξ θ: xR) (z: xC): xR × xR:=
 ((QT ξ θ z).re,(QT ξ θ z).im)

lemma zcL (ξ θ: xR) (z w: xC):
  QT ξ θ (z-w)=QT ξ θ z - QT ξ θ w:=by
 exact mul_sub _ _ _

lemma zdp (ξ θ: xR) (z: xC):
  ‖QT ξ θ z‖ =zB (-ξ)* ‖z‖ :=by
 simp only [QT,norm_mul,qB,zF,
  abs_of_pos (Jf _),Complex.norm_exp_ofReal_mul_I,mul_one]

lemma W3 (ξ θ: xR) {z w: xC} (hne: z≠w):
  Ym ξ θ z≠Ym ξ θ w:=by
 intro he
 have h: QT ξ θ z=QT ξ θ w:=Complex.ext
  (congrArg j0 he) (congrArg JC he)
 have hn:=zdp ξ θ (z-w)
 rw [zcL,h,sub_self,norm_zero] at hn
 have hz: ‖z-w‖ ≠0:=wH.mpr (zT.mpr hne)
 exact (qX (Jq _) hz) hn.symm

lemma QA (ξ θ: xR) (z w: xC):
  zB (-ξ)*‖z-w‖ <=
   |(Ym ξ θ z).1-(Ym ξ θ w).1| +
   |(Ym ξ θ z).2-(Ym ξ θ w).2| ∧
  |(Ym ξ θ z).1-(Ym ξ θ w).1| +
   |(Ym ξ θ z).2-(Ym ξ θ w).2| <=2*(zB (-ξ)*‖z-w‖):=by
 have hh:=Complex.norm_le_abs_re_add_abs_im (QT ξ θ (z-w))
 have hr:=wL (QT ξ θ (z-w))
 have hi:=wM (QT ξ θ (z-w))
 rw [zdp,zcL] at hh hr hi
 simp only [WG,WH] at hh hr hi
 exact ⟨hh,by dsimp only [Ym]; linarith⟩

lemma rotateC_polar (ξ θ: xR) {z: xC} (hz: z≠0):
  QT ξ θ z=(zB (zn ‖z‖-ξ): xC)*
   q3 (((θ+z.arg: xR): xC)*wp):=by
 rw [Complex.ofReal_add,add_mul,Complex.exp_add,
  Wv,JY (qG.mpr hz),
  jK,← Real.exp_neg,Complex.ofReal_mul]
 calc
  _=(zB (-ξ): xC)*q3 ((θ:xC)*wp)*
    ((‖z‖:xC)*q3 ((z.arg:xC)*wp)):=by
   rw [Complex.norm_mul_exp_arg_mul_I]
   rfl
  _=_:=by ring

lemma exp_polarPair (t θ: xR):
  ((zB t: xC)*q3 ((θ:xC)*wp)).re=(ZT t θ).1∧
  ((zB t: xC)*q3 ((θ:xC)*wp)).im=(ZT t θ).2:=by
 simp [ZT,Complex.mul_re,Complex.mul_im,Complex.exp_re,Complex.exp_im]

lemma rotated_mean (ξ θ: xR) {z w: xC} (hne: z≠w):
  (∫ ω,YK ω (Ym ξ θ z) (Ym ξ θ w) ∂Yt)
   - ξ+zn ‖z-w‖ =Qa (zn ‖z-w‖-ξ) (θ+(z-w).arg):=by
 have hp:=exp_polarPair (zn ‖z-w‖-ξ) (θ+(z-w).arg)
 rw [← rotateC_polar ξ θ (zT.mpr hne),zcL] at hp
 have hm:=mean_depth_same_gaps (W3 ξ θ hne)
  (Q2 (zn ‖z-w‖-ξ) (θ+(z-w).arg))
  (by dsimp only [Ym]; simp only [zero_sub,abs_neg,← hp.1]; rfl)
  (by dsimp only [Ym]; simp only [zero_sub,abs_neg,← hp.2]; rfl)
 rw [hm,Qa]
 ring

abbrev YV:=(xR × xR) × Zh

def zek: zm (xR × xR):=
 (YC (zn 2)).prod (YC (2*Wp))

def YA: zm YV:=zek.prod Yt

instance phaseLaw_probability: zo zek:=by
 let:=W0 (Je (by norm_num: (1:xR)<2))
 let:=W0 (by positivity: 0<2*Wp)
 exact zm.prod.instIsProbabilityMeasure _ _

instance fullLaw_probability: zo YA:=by
  exact zm.prod.instIsProbabilityMeasure _ _


def depth (ω: YV) (z w: xC): xR:=
 YK ω.2 (Ym ω.1.1 ω.1.2 z) (Ym ω.1.1 ω.1.2 w) - ω.1.1

def error (ω: YV) (z w: xC): xR:=depth ω z w+zn ‖z-w‖

lemma QU (z: xC): zr (fun p: xR × xR=>Ym p.1 p.2 z):=by
 unfold Ym QT
 fun_prop

lemma WT {z w: xC} (hne: z≠w): zr (fun ω=>depth ω z w):=by
 unfold depth
 exact (za1 z2
  ((QU z).comp zY)
  ((QU w).comp zY)
  (fun p=>W3 _ _ hne)).sub zY.fst

lemma zbb {z w: xC} (hne: z≠w): zr (fun ω=>error ω z w):=
 (WT hne).add_const _

lemma zcc {z w: xC} (hne: z≠w) (p: xR × xR) (ω: Zh):
  error (p,ω) z w=YK ω (Ym p.1 p.2 z) (Ym p.1 p.2 w)+
   zn (zB (-p.1)*‖z-w‖):=by
 rw [JI (Jq _) (wH.mpr (zT.mpr hne)),qI]
 simp only [error,depth]
 ring

lemma error_integrable_fixed {z w: xC} (hne: z≠w) (p: xR × xR):
  zx (fun ω=>error (p,ω) z w) Yt:=by
 simp_rw [zcc hne p]
 exact zcB (W3 _ _ hne)
  (mul_pos (Jf _) (qG.mpr (zT.mpr hne)))
  (QA _ _ _ _).1 (QA _ _ _ _).2

lemma zcM {z w: xC} (hne: z≠w) (p: xR × xR):
  (∫ ω,|error (p,ω) z w| ∂Yt)<=4:=by
 simp_rw [zcc hne p]
 exact zdV (W3 _ _ hne)
  (mul_pos (Jf _) (qG.mpr (zT.mpr hne)))
  (QA _ _ _ _).1 (QA _ _ _ _).2

lemma Y6 {z w: xC} (hne: z≠w):
   zx (fun ω=>error ω z w) YA:=by
 apply (integrable_prod_iff (zbb hne).aestronglyMeasurable).mpr
 constructor
 · exact zH (error_integrable_fixed hne)
 · apply zx.of_bound ((zbb hne).norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable) 4
   filter_upwards with p
   rw [zF,zW (jV (fun _=>wt _))]
   simpa only [zF] using zcM hne p

lemma mean_error_fixed {z w: xC} (hne: z≠w) (p: xR × xR):
  (∫ ω,error (p,ω) z w ∂Yt)=
   Qa (zn ‖z-w‖-p.1) (p.2+(z-w).arg):=by
 have hi: zx (fun ω=>YK ω (Ym p.1 p.2 z) (Ym p.1 p.2 w)) Yt:=
  za0 (W3 _ _ hne)
 have his: zx (fun ω=>YK ω (Ym p.1 p.2 z) (Ym p.1 p.2 w) - p.1) Yt:=
  hi.sub (zM p.1)
 simp only [error,depth]
 rw [integral_add his (zM (zn ‖z-w‖)),integral_sub hi (zM p.1)]
 simp only [jT,probReal_univ,one_smul]
 exact rotated_mean _ _ hne

lemma measurable_shifted_polarMean (t φ: xR):
  zr (fun p: xR × xR=>Qa (t-p.1) (p.2+φ)):=by
 have Yc: zr (fun p: xR × xR=>t-p.1):=zE.sub zY
 have Yd: zr (fun p: xR × xR=>p.2+φ):=z2.add_const φ
 change zr ((fun p: xR × xR=>Qa p.1 p.2) ∘
  (fun p: xR × xR=>(t-p.1,p.2+φ)))
 apply zr.comp measurable_polarMean
 exact Yc.prodMk Yd

lemma mean_error_full {z w: xC} (hne: z≠w):
  (∫ ω,error ω z w ∂YA)=zfR:=by
 rw [YA,integral_prod _ (Y6 hne)]
 simp_rw [mean_error_fixed hne]
 have hm:=measurable_shifted_polarMean (zn ‖z-w‖) (z-w).arg
 have hi:=zx.of_bound (μ:=zek) hm.aestronglyMeasurable 4
  (zH (fun p=>by simpa only [zF] using polarMean_bound _ _))
 rw [zek,integral_prod _ hi]
 exact polar_average_constant _ _

lemma abs_error_tail_full {z w: xC} (hne: z≠w) {u: xR} (hu: 0<=u):
  YA.real {ω | u< |error ω z w|} <=4*zB (-u):=by
 have hs: jH {ω: YV | u< |error ω z w|} :=
  measurableSet_lt zE (zbb hne).abs
 have hb: YA {ω | u< |error ω z w|} <=zU (4*zB (-u)):=by
  rw [YA,zm.prod_apply hs]
  calc
   _<= ∫⁻ _p,zU (4*zB (-u)) ∂zek:=by
    apply lintegral_mono
    intro p
    have he: Yt.real {ω | u< |error (p,ω) z w|} <=4*zB (-u):=by
     simp_rw [zcc hne p]
     exact zeZ (W3 _ _ hne)
      (mul_pos (Jf _) (qG.mpr (zT.mpr hne)))
      (QA _ _ _ _).1 (QA _ _ _ _).2 hu
    have hh:=j7 he
    rw [JZ,qK (Jg _ _)] at hh
    exact hh
   _=_:=by simp
 have hh:=q2 jA hb
 rw [JZ]
 simpa only [jq (by positivity: 0<=4*zB (-u))] using hh

lemma zab {z w: xC} (hne: z≠w):
  (∫ ω,|error ω z w| ∂YA)<=4:=by
 rw [YA,integral_prod _ (Y6 hne).abs]
 calc
  _<= ∫ _p,(4:xR) ∂zek:=integral_mono
   (Y6 hne).abs.integral_prod_left (zM _)
   (zcM hne)
  _=_:=by simp

lemma depth_symm (ω: YV) (z w: xC): depth ω z w=depth ω w z:=by
 simp only [depth,YK,minScale_symm ω.2 (Ym ω.1.1 ω.1.2 z)
  (Ym ω.1.1 ω.1.2 w)]

lemma depth_ultra_ae {x y z: xC} (hxy: x≠y) (hyz: y≠z) (hxz: x≠z):
  ∀ᵐ ω ∂YA,min (depth ω x y) (depth ω y z)<=depth ω x z:=by
 have hs: jH {ω: YV | min (depth ω x y) (depth ω y z)<=depth ω x z} :=
  jZ ((WT hxy).min (WT hyz)) (WT hxz)
 apply (zm.ae_prod_iff_ae_ae hs).mpr
 filter_upwards with p
 filter_upwards [gridDepth_ultra_ae (W3 p.1 p.2 hxy)
  (W3 p.1 p.2 hyz) (W3 p.1 p.2 hxz)] with ω hh
 simpa only [depth,min_sub_sub_right,sub_le_sub_iff_right] using hh

end WeakPinned.YT

end OAI
end

section
namespace OAI

universe u1 u2 u3 u4

open NumberField
open scoped BigOperators
open MeasureTheory
open scoped Topology
open MeasureTheory
open scoped Topology ENNReal

open MeasureTheory NumberField
open scoped BigOperators
namespace WeakPinned.Zi
open Yn
variable {P: Type u1} [zk P] [zi P]
variable {K: Type u2} [Field K] [zD K]
variable (Z: P → K) (hZ: zg Z)
include hZ

def good (v: zC K) (ω: YT.YV): Prop:=
 ∀ x y z: P,x≠y → y≠z → x≠z →
  min (YT.depth ω (v.embedding (Z x)) (v.embedding (Z y)))
   (YT.depth ω (v.embedding (Z y)) (v.embedding (Z z)))<=
    YT.depth ω (v.embedding (Z x)) (v.embedding (Z z))

omit [zk P] [zi P] [zD K] in
lemma Zq (v: zC K) {x y: P} (hne: x≠y):
  v.embedding (Z x)≠v.embedding (Z y):=
 fun hh=>hne (hZ (v.embedding.injective hh))

omit [zi P] [zD K] in
lemma measurableSet_good (v: zC K): jH {ω | good Z v ω} :=by
 simp only [good,J3]
 apply jp
 intro x
 apply jp
 intro y
 apply jp
 intro z
 apply jp
 intro hxy
 apply jp
 intro hyz
 apply jp
 intro hxz
 exact jZ
  ((YT.WT (Zq Z hZ v hxy)).min
   (YT.WT (Zq Z hZ v hyz)))
  (YT.WT (Zq Z hZ v hxz))

omit [zi P] [zD K] in
lemma good_ae (v: zC K): ∀ᵐ ω ∂YT.YA,good Z v ω:=by
 simp only [good,wU]
 intro x y z hxy hyz hxz
 exact YT.depth_ultra_ae (Zq Z hZ v hxy)
  (Zq Z hZ v hyz) (Zq Z hZ v hxz)

instance good_decidable (v: zC K) (ω: YT.YV): Decidable (good Z v ω):=
 Jb _

def arch (v: zC K) (ω: YT.YV): Yi P where
 value x y:=if good Z v ω∧x≠y then YT.depth ω (v.embedding (Z x)) (v.embedding (Z y)) else 0
 symm x y:=by
  by_cases h: good Z v ω
  · by_cases hxy: x=y
    · subst y; rfl
    · simp [h,hxy,qQ hxy,YT.depth_symm]
  · simp [h]
 ultra x y z hxy hyz hxz:=by
  by_cases h: good Z v ω
  · simpa [h,hxy,hyz,hxz] using h x y z hxy hyz hxz
  · simp [h]

omit [zD K] in
lemma QI (v: zC K) {x y: P} (hxy: x≠y):
  (fun ω=>(arch Z v ω).value x y)=ᵐ[YT.YA]
   (fun ω=>YT.depth ω (v.embedding (Z x)) (v.embedding (Z y))):=by
 filter_upwards [good_ae Z hZ v] with ω h
 simp [arch,h,hxy]

omit [zD K] in
lemma Zl (v: zC K) (x y: P):
   zr (fun ω=>(arch Z v ω).value x y):=by
 by_cases hxy: x=y
 · subst y
   simpa only [arch,ne_eq,wq,and_false,reduceIte] using
    (zE: zr (fun _: YT.YV=>(0:xR)))
 · simpa [arch,hxy] using (YT.WT (Zq Z hZ v hxy)).ite
    (measurableSet_good Z hZ v) (zE: zr (fun _: YT.YV=>(0:xR)))

omit [zD K] in
lemma YI (v: zC K) (x y: P):
   zx (fun ω=>(arch Z v ω).value x y) YT.YA:=by
 by_cases hxy: x=y
 · subst y
   simpa only [arch,ne_eq,wq,and_false,reduceIte] using
    (zM (0:xR): zx (fun _: YT.YV=>(0:xR)) YT.YA)
 · have hi:=(YT.Y6 (Zq Z hZ v hxy)).sub
    (zM (zn ‖v.embedding (Z x) - v.embedding (Z y)‖))
   have he: (fun ω=>YT.error ω (v.embedding (Z x)) (v.embedding (Z y)) -
     zn ‖v.embedding (Z x) - v.embedding (Z y)‖)=
     (fun ω=>YT.depth ω (v.embedding (Z x)) (v.embedding (Z y))):=by
    funext ω; simp only [YT.error,add_sub_cancel_right]
   change zx (fun ω=>YT.error ω (v.embedding (Z x)) (v.embedding (Z y)) -
     zn ‖v.embedding (Z x) - v.embedding (Z y)‖) YT.YA at hi
   rw [he] at hi
   exact hi.congr (QI Z hZ v hxy).symm

lemma arch_mean (v: zC K) (x y: P) (hxy: x≠y):
  (∫ ω,(arch Z v ω).value x y ∂YT.YA)= -zn (v (Z x-Z y))+YT.zfR:=by
 rw [jD (QI Z hZ v hxy)]
 have hh:=YT.mean_error_full (Zq Z hZ v hxy)
 have hi:=(YI Z hZ v x y).congr (QI Z hZ v hxy)
 simp only [YT.error] at hh
 rw [integral_add hi (zM _)] at hh
 simp only [jT,probReal_univ,one_smul] at hh
 rw [← map_sub,zC.norm_embedding_eq] at hh
 linarith

def finite (v: FinitePlace K): Yi P where
 value x y:=if x=y then 0 else -zn (v (Z x-Z y))
 symm x y:=by
  by_cases hxy: x=y
  · subst y; rfl
  · simp only [hxy,qQ hxy,reduceIte]
    rw [← neg_sub (Z x) (Z y),map_neg_eq_map]
 ultra x y z hxy hyz hxz:=by
  simp only [hxy,hyz,hxz,reduceIte]
  exact YH.finite_raw_ultra v (hZ.ne hxy) (hZ.ne hyz) (hZ.ne hxz)

abbrev DiffPair:= {p: P × P//p.1≠p.2}

def Zs: zd (FinitePlace K):=
 (YH.finite_nonunit_places (fun p: DiffPair (P:=P)=>Z p.1.1 - Z p.1.2)
  (fun p=>zT.mpr (hZ.ne p.2))).toFinset

omit [zi P] in
lemma zfh (v: FinitePlace K): v ∈ Zs Z hZ ↔ ∃ x y,x≠y∧v (Z x-Z y)≠1:=by
 simp only [Zs,Set.Finite.mem_toFinset]
 constructor
 · rintro ⟨⟨⟨x,y⟩,hne⟩,hh⟩
   exact ⟨x,y,hne,hh⟩
 · rintro ⟨x,y,hne,hh⟩
   exact ⟨⟨(x,y),hne⟩,hh⟩

lemma finite_value_sum (x y: P) (hxy: x≠y):
  (∑ v ∈ Zs Z hZ,(finite Z hZ v).value x y)=
   ∑ᶠ v: FinitePlace K,-zn (v (Z x-Z y)):=by
 simp only [finite,hxy,reduceIte]
 symm
 apply finsum_eq_sum_of_support_subset
 intro v hv
 apply (zfh Z hZ v).mpr
 refine ⟨x,y,hxy,?_⟩
 intro hh
 exact hv (by simp [hh])

def S (x: P): xR:=
 (∑ v: zC K,YH.Za v* ∫ ω,(arch Z v ω).Yh x ∂YT.YA)+
  (jI ℚ K: xR)⁻¹* ∑ v ∈ Zs Z hZ,(finite Z hZ v).Yh x

def L (x y: P) (hxy: x≠y): xR:=
 (∑ v: zC K,YH.Za v* ∫ ω,(arch Z v ω).YM x y hxy ∂YT.YA)+
  (jI ℚ K: xR)⁻¹* ∑ v ∈ Zs Z hZ,(finite Z hZ v).YM x y hxy

def M: xR:=
 (∑ v: zC K,YH.Za v* ∫ ω,(arch Z v ω).M ∂YT.YA)+
  (jI ℚ K: xR)⁻¹* ∑ v ∈ Zs Z hZ,(finite Z hZ v).M

lemma zaS (hn: 2<=za P) (x y: P) (hxy: x≠y):
  L Z hZ x y hxy=YT.zfR - M Z hZ+S Z hZ x+S Z hZ y:=by
 have harch: (∑ v: zC K,YH.Za v*
   (∫ ω,(arch Z v ω).M ∂YT.YA))+
   (∑ v: zC K,YH.Za v*
   (∫ ω,(arch Z v ω).YM x y hxy ∂YT.YA)) -
   (∑ v: zC K,YH.Za v*
   (∫ ω,(arch Z v ω).Yh x ∂YT.YA)) -
   (∑ v: zC K,YH.Za v*
   (∫ ω,(arch Z v ω).Yh y ∂YT.YA))=
   (∑ v: zC K,YH.Za v*(-zn (v (Z x-Z y))))+YT.zfR:=by
  rw [← zh,← zy,← zy]
  have he: ∀ v: zC K,
    YH.Za v*(∫ ω,(arch Z v ω).M ∂YT.YA)+
    YH.Za v*(∫ ω,(arch Z v ω).YM x y hxy ∂YT.YA) -
    YH.Za v*(∫ ω,(arch Z v ω).Yh x ∂YT.YA) -
    YH.Za v*(∫ ω,(arch Z v ω).Yh y ∂YT.YA)=
    YH.Za v*(-zn (v (Z x-Z y)))+YH.Za v*YT.zfR:=by
   intro v
   have hh:=Yi.integral_depth_identity (arch Z v) (Zl Z hZ v)
    (YI Z hZ v) hn x y hxy
   rw [arch_mean Z hZ v x y hxy] at hh
   linear_combination -YH.Za v*hh
  simp_rw [he]
  rw [zh,← zz,YH.zdx,one_mul]
 have hfin: (∑ v ∈ Zs Z hZ,(finite Z hZ v).M)+
   (∑ v ∈ Zs Z hZ,(finite Z hZ v).YM x y hxy) -
   (∑ v ∈ Zs Z hZ,(finite Z hZ v).Yh x) -
   (∑ v ∈ Zs Z hZ,(finite Z hZ v).Yh y)=
   ∑ᶠ v: FinitePlace K,-zn (v (Z x-Z y)):=by
  rw [← finite_value_sum Z hZ x y hxy,← zh,
   ← zy,← zy]
  apply ze rfl
  intro v _
  exact ((finite Z hZ v).zaf hn x y hxy).symm
 have hprod:=YH.normalized_log_product_formula (Z x-Z y) (zT.mpr (hZ.ne hxy))
 dsimp only [L,M,S]
 linear_combination harch+(jI ℚ K: xR)⁻¹*hfin+hprod

lemma S_nonneg (x: P): 0<=S Z hZ x:=by
 apply add_nonneg
 · exact zq (fun v _=>mul_nonneg (YH.zaP v)
    (jV (fun ω=>(arch Z v ω).Zu x)))
 · exact mul_nonneg (by positivity) (zq (fun v _=>(finite Z hZ v).Zu x))

end WeakPinned.Zi

namespace WeakPinned.Yn.Yi
open MeasureTheory
variable {P: Type u3} [zk P] [zi P]
variable (d: Yi P)

def count (r: xR) (C: zd P): xR:=(d.transformed r).count C

def mass (C: zd P): xR:=if 2<=C.card then ∫ r,d.count r C else 0

lemma sum_map_count (m: Multiset (zd P)) (f: zd P → xR):
   (m.map f).sum= ∑ C,(m.count C: xR)*f C:=by
 induction m using Multiset.induction_on with
 | empty=>simp
 | @cons a m ih=>
    simp only [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.count_cons]
    simp_rw [Nat.cast_add,add_mul]
    rw [zh]
    simp [add_comm]

lemma za2 (f: zd P → xR) (r: xR):
 d.Z8 f r= ∑ C,d.count r C*f C:=sum_map_count _ _

lemma zdq (r: xR) (C: zd P): 0<=d.count r C:=z8 _

lemma zel (r: xR) (C: zd P) (x y: P) (hx: x ∈ C) (hy: y ∈ C):
  d.count r C<=d.YY r x y:=by
 rw [YY,d.za2]
 calc
  d.count r C=d.count r C*(if x ∈ C∧y ∈ C then (1: xR) else 0):=by simp [hx,hy]
  _<=_:=JB (f:=fun D=>d.count r D*(if x ∈ D∧y ∈ D then (1: xR) else 0)) (fun D _=>mul_nonneg (d.zdq r D) (by positivity)) (zJ C)

lemma measurable_count (C: zd P): zr (fun r=>d.count r C):=by
 let F: zd (zd P) × zd (zd P) → xR:=fun st=>
  (((st.1.filter (fun D=> ¬za P<2*D.card)).val+
   st.2.val.map (fun D=>Dᶜ)).count C: xR)
 have hh: zr (fun r=>F (d.cells r,d.Y7 r)):=
  (zV F).comp (d.zcA.prodMk d.zaQ)
 change zr (fun r=>F (d.cells r,d.Y7 r))
 exact hh

lemma zcC (hn: 2<=za P) (C: zd P) (hC: 2<=C.card):
  zx (fun r=>d.count r C):=by
 obtain ⟨x,hx,y,hy,hxy⟩ :=j6.mp hC
 apply (d.W6 hn x y hxy).mono' (d.measurable_count C).aestronglyMeasurable
 filter_upwards with r
 simpa only [zF,zW (d.zdq r C)] using d.zel r C x y hx hy

lemma Y8 (C: zd P): 0<=d.mass C:=by
 unfold mass
 split_ifs
 · exact jV (fun r=>d.zdq r C)
 · rfl

lemma mass_singleton (C: zd P) (hC: C.card<=1): d.mass C=0:=by
 simp [mass,show ¬2<=C.card by omega]

lemma zeM (hn: 2<=za P) (C: zd P) (x y: P)
  (hxy: x≠y) (hx: x ∈ C) (hy: y ∈ C):
  d.mass C<=d.YM x y hxy:=by
 have hC: 2<=C.card:=j6.mpr ⟨x,hx,y,hy,hxy⟩
 rw [mass,if_pos hC,YM]
 exact integral_mono (d.zcC hn C hC) (d.W6 hn x y hxy)
  (fun r=>d.zel r C x y hx hy)

lemma Qv (hn: 2<=za P) (f: zd P → xR)
   (hf: ∀ C,C.card<=1 → f C=0):
   (∫ r,d.Z8 f r)= ∑ C,d.mass C*f C:=by
 have hi (C: zd P): zx (fun r=>d.count r C*f C):=by
   by_cases hC: 2<=C.card
   · exact (d.zcC hn C hC).mul_const _
   · simp [hf C (by omega)]
 simp_rw [d.za2]
 rw [zK _ (fun C _=>hi C)]
 apply ze rfl
 intro C _
 by_cases hC: 2<=C.card
 · simp [mass,hC,JU]
 · simp [mass,hC,hf C (by omega)]

lemma zcd (hn: 2<=za P) (x y: P) (hxy: x≠y):
  (∑ C,d.mass C*(if x ∈ C∧y ∈ C then (1: xR) else 0))=
   d.YM x y hxy:=by
 symm
 apply d.Qv hn
 intro C hC
 have hh: ¬(x ∈ C∧y ∈ C):=by
  rintro ⟨hx,hy⟩
  have:=j6.mpr ⟨x,hx,y,hy,hxy⟩
  omega
 simp [hh]

variable {Ω: Type u4} [zu Ω] (D: Ω → Yi P)
 (hD: ∀ x y,zr (fun ω=>(D ω).value x y))
include hD
lemma measurable_count_param (C: zd P):
  zr (fun p: Ω × xR=>(D p.1).count p.2 C):=by
 let F: zd (zd P) × zd (zd P) → xR:=fun st=>
  (((st.1.filter (fun E=> ¬za P<2*E.card)).val+
    st.2.val.map (fun E=>Eᶜ)).count C: xR)
 have hm: zr (fun p: Ω×xR=>((D p.1).cells p.2,(D p.1).Y7 p.2)):=
  (zay (P:=P) (Ω:=Ω×xR) (fun p: Ω×xR=>D p.1)
   (fun x y=>(hD x y).comp zY) JC z2).prodMk
  (Qs (P:=P) (Ω:=Ω×xR) (fun p: Ω×xR=>D p.1)
   (fun x y=>(hD x y).comp zY) JC z2)
 have hh: zr (fun p: Ω×xR=>F ((D p.1).cells p.2,(D p.1).Y7 p.2)):=
  (zV F).comp hm
 change zr (fun p: Ω×xR=>F ((D p.1).cells p.2,(D p.1).Y7 p.2))
 exact hh

lemma measurable_mass_param (C: zd P): zr (fun ω=>(D ω).mass C):=by
 unfold mass
 split_ifs with hC
 · exact (measurable_count_param D hD C).stronglyMeasurable.integral_prod_right.measurable
 · exact zE

lemma Qf {μ: zm Ω}
   (hi: ∀ x y,zx (fun ω=>(D ω).value x y) μ)
   (hn: 2<=za P) (C: zd P):
   zx (fun ω=>(D ω).mass C) μ:=by
 by_cases hC: 2<=C.card
 · obtain ⟨x,hx,y,hy,hxy⟩ :=j6.mp hC
   apply (zah D hD hi hn x y hxy).mono'
    (measurable_mass_param D hD C).aestronglyMeasurable
   filter_upwards with ω
   simpa only [zF,zW ((D ω).Y8 C)] using
    (D ω).zeM hn C x y hxy hx hy
 · simp only [mass,hC,reduceIte]
   exact jG _ _ _

lemma averaged_mass_overlap {μ: zm Ω}
  (hi: ∀ x y,zx (fun ω=>(D ω).value x y) μ)
  (hn: 2<=za P) (x y: P) (hxy: x≠y):
  (∑ C,(∫ ω,(D ω).mass C ∂μ)*(if x ∈ C∧y ∈ C then (1: xR) else 0))=
   ∫ ω,(D ω).YM x y hxy ∂μ:=by
 simp_rw [← JU]
 rw [← zK _ (fun C _=>(Qf D hD hi hn C).mul_const _)]
 exact jD (zH (fun ω=>(D ω).zcd hn x y hxy))
end WeakPinned.Yn.Yi

end OAI
end

section
namespace OAI

universe u1 u2 u3 u4 u5

open NumberField
open scoped BigOperators
open MeasureTheory
open scoped Topology
open MeasureTheory
open scoped Topology ENNReal
open MeasureTheory NumberField
open scoped BigOperators

open scoped BigOperators
open MeasureTheory
namespace WeakPinned.Yq

variable {P: Type u1} [zk P] [zi P]

def Yp (B: zd P) (x: P): xR:=if x ∈ B then 1/B.card else 0

def YG (B: zd P) (x y: P): xR:=
 if x ∈ B∧y ∈ B∧x≠y then 1/((B.card: xR)*(B.card - 1)) else 0

def zbW (B: zd P) (x y: P): xR:=
 if x ∈ B∧x≠y then
  if y ∈ B then 1/((za P: xR)*(B.card - 1))
  else 1/((za P: xR)*B.card)
 else 0

lemma Zw (B: zd P) (hB: B.Nonempty): ∑ x,Yp B x=1:=by
 classical
 rw [show (∑ x,Yp B x)= ∑ x ∈ B,1/(B.card: xR) by simp [Yp]]
 simp [hB.card_ne_zero]

lemma Z7 (B: zd P) (hB: 2<=B.card) (x: P):
   ∑ y,YG B x y=Yp B x:=by
 classical
 by_cases hx: x ∈ B
 · have hk: (B.card: xR)≠0:=by exact_mod_cast (by omega: B.card≠0)
   have hk1: (B.card: xR) - 1≠0:=by
    have: (2: xR)<=B.card:=by exact_mod_cast hB
    linarith
   have he: ∀ y,YG B x y=if y ∈ B.erase x then
     1/((B.card: xR)*(B.card - 1)) else 0:=by
    intro y
    simp only [YG,hx,true_and,jL,ne_comm (a:=y)]
    simp only [and_comm]
   simp_rw [he]
   simp only [Jt,z5,z4,
    ju,jy hx]
   rw [Ju (by omega)]
   simp only [qe,Yp,hx,reduceIte]
   field_simp
 · simp [YG,Yp,hx]

omit [zk P] in
lemma zaI (B: zd P) (x y: P): YG B x y=YG B y x:=by
 simp only [YG,and_left_comm,ne_comm]

omit [zk P] in
lemma zeb (B: zd P) (x: P): YG B x x=0:=by
 simp [YG]

omit [zi P] in
lemma WI (B: zd P) (hB: 2<=B.card):
 2<=za P:=hB.trans (jf B)

lemma zbu (B: zd P) (hB: 2<=B.card) (x y: P):
  zbW B x y=(B.card: xR)/za P*YG B x y+
   Yp B x/za P*(if y ∈ B then 0 else 1):=by
 have hk: (B.card: xR)≠0:=by exact_mod_cast (by omega: B.card≠0)
 have hn: (za P: xR)≠0:=by
  exact_mod_cast (by have:=WI B hB; omega: za P≠0)
 have hk1: (B.card: xR) - 1≠0:=by
  have: (2: xR)<=B.card:=by exact_mod_cast hB
  linarith
 by_cases hx: x ∈ B<;>by_cases hy: y ∈ B<;>by_cases hxy: x=y
 all_goals simp_all [zbW,YG,Yp]
 all_goals field_simp

lemma sum_mixedProb (B: zd P) (hB: 2<=B.card) (x: P):
  ∑ y,zbW B x y=Yp B x:=by
 have hn: (za P: xR)≠0:=by
  exact_mod_cast (by have:=WI B hB; omega: za P≠0)
 have hout: (∑ y: P,(if y ∈ B then (0: xR) else 1))=
   za P - (B.card: xR):=by
  have he: ∀ y: P,(if y ∈ B then (0: xR) else 1)=
    if y ∈ Bᶜ then 1 else 0:=by intro y; simp
  simp_rw [he]
  simp only [Jt,z5,z4,
   ju,mul_one,Wq,
   Ju (jf B)]
 simp_rw [zbu B hB,zh,
  ← zl,Z7 B hB,hout]
 field_simp
 ring

lemma sum_mixedProb_left (B: zd P) (hB: 2<=B.card) (y: P):
  ∑ x,zbW B x y=1/za P:=by
 have hk: (B.card: xR)≠0:=by exact_mod_cast (by omega: B.card≠0)
 have hne: B.Nonempty:=z9.mp (by omega)
 simp_rw [zbu B hB,zh,
  ← zl,zaI B _ y,Z7 B hB,
  ← zz,← jJ,Zw B hne]
 by_cases hy: y ∈ B<;>simp [Yp,hy]
 field_simp

lemma ze0 (B: zd P) (x: P): zbW B x x=0:=by
 simp [zbW]

def W7 (B: zd P) (x y: P): xR:=
 YG B x y - 2*zbW B x y+YG zb x y

lemma signedPair_diag (B: zd P) (x: P): W7 B x x=0:=by
 simp [W7,zeb,ze0]

lemma ze1 (B: zd P) (hB: 2<=B.card) (x: P):
  (∑ y,W7 B x y)=1/za P - Yp B x:=by
 have hP: 2<=(zb: zd P).card:=WI B hB
 simp_rw [W7,zh,zy,
  ← zl,Z7 B hB,sum_mixedProb B hB,
  Z7 zb hP]
 simp only [Yp,zJ,reduceIte,zN]
 ring

lemma signedPair_col (B: zd P) (hB: 2<=B.card) (y: P):
  (∑ x,W7 B x y)=Yp B y - 1/za P:=by
 have hP: 2<=(zb: zd P).card:=WI B hB
 simp_rw [W7,zh,zy,
  ← zl,sum_mixedProb_left B hB,zaI B _ y,
  zaI zb _ y,Z7 B hB,
  Z7 zb hP]
 simp only [Yp,zJ,reduceIte,zN]
 ring

lemma additive_cancel (H L: P → P → xR) (b: xR) (S: P → xR)
  (hdiag: ∀ x,H x x=0)
  (hmass: (∑ x,∑ y,H x y)=0)
  (hmarg: ∀ x,(∑ y,H x y)+ ∑ y,H y x=0)
  (hL: ∀ x y,x≠y → L x y=b+S x+S y):
  (∑ x,∑ y,H x y*L x y)=0:=by
 have hterm (x y: P): H x y*L x y=H x y*(b+S x+S y):=by
  by_cases h: x=y
  · subst y; simp [hdiag]
  · rw [hL x y h]
 simp_rw [hterm,mul_add,zh]
 have hb: (∑ x,∑ y,H x y*b)=(∑ x,∑ y,H x y)*b:=by
  simp_rw [zz]
 rw [hb,hmass,zero_mul,zero_add]
 have Yc: (∑ x,∑ y,H x y*S x)= ∑ x,(∑ y,H x y)*S x:=by
  simp_rw [zz]
 have Yd: (∑ x,∑ y,H x y*S y)= ∑ x,(∑ y,H y x)*S x:=by
  rw [zA]
  simp_rw [zz]
 rw [Yc,Yd,← zh]
 apply jm
 intro x _
 rw [← add_mul,hmarg,zero_mul]

lemma variance_cancel (B: zd P) (hB: 2<=B.card)
    (L: P → P → xR) (b: xR) (S: P → xR)
    (hL: ∀ x y,x≠y → L x y=b+S x+S y):
    (∑ x,∑ y,W7 B x y*L x y)=0:=by
  apply additive_cancel _ _ b S (signedPair_diag B) _ _ hL
  · simp_rw [ze1 B hB,zy]
    have hn: (za P: xR)≠0:=by
      exact_mod_cast (by have:=WI B hB; omega: za P≠0)
    rw [Zw B (z9.mp (by omega))]
    simp [hn]
  · intro x
    rw [ze1 B hB,signedPair_col B hB]
    ring


def Yj (B C: zd P): xR:= ∑ x ∈ C,∑ y ∈ C,YG B x y

def zbc (B C: zd P): xR:= ∑ x ∈ C,∑ y ∈ C,zbW B x y

def Yb (B C: zd P): xR:=((B ∩ C).card: xR)/B.card

omit [zk P] in
lemma ZY (B C: zd P): ∑ x ∈ C,Yp B x=Yb B C:=by
 simp only [Yp,Jt,z4,ju,mul_one_div,
  Yb,zd.inter_comm]

omit [zk P] in
lemma zai (B C: zd P):
   Yj B C=((B ∩ C).card: xR)*((B ∩ C).card - 1)/
    ((B.card: xR)*(B.card - 1)):=by
 classical
 unfold Yj YG
 rw [← zd.sum_product C C (fun xy: P × P=>
   if xy.1 ∈ B∧xy.2 ∈ B∧xy.1≠xy.2 then
    1/((B.card: xR)*(B.card - 1)) else 0),← ja]
 have hf: (C ×ˢ C).filter (fun xy=>xy.1 ∈ B∧xy.2 ∈ B∧xy.1≠xy.2)=
    (B ∩ C).offDiag:=by
   ext ⟨x,y⟩
   simp only [zp,jF,zd.mem_offDiag,zO]
   tauto
 rw [hf,z4,ju,w7,← Nat.mul_sub_one]
 by_cases hb: (B ∩ C).card=0
 · simp [hb]
 · rw [Nat.cast_mul,Ju (by omega),qe]
   ring

omit [zk P] in
lemma sum_outside_cell (B C: zd P):
  (∑ y ∈ C,if y ∈ B then (0: xR) else 1)=
   (C.card: xR) - (B ∩ C).card:=by
 have he: ∀ y,(if y ∈ B then (0: xR) else 1)=
   if y ∉ B then 1 else 0:=by intro y; split_ifs<;>rfl
 simp_rw [he]
 rw [← ja]
 rw [show C.filter (fun y=>y ∉ B)=C \ B by ext y; simp]
 simp only [z4,ju,mul_one,zd.card_sdiff,
  Ju (z0 wi)]

lemma mixedCell_formula (B C: zd P) (hB: 2<=B.card):
  zbc B C=(B.card: xR)/za P*Yj B C+
   Yb B C/za P*((C.card: xR) - (B ∩ C).card):=by
 unfold zbc
 simp_rw [zbu B hB,zh,← zl,
  sum_outside_cell B C,← zz,← jJ,ZY B C]
 rfl

omit [zk P] in
lemma Y0 (B C: zd P): 0<=Yb B C:=by
 unfold Yb
 positivity

omit [zk P] in
lemma QB (B C: zd P): Yb B C<=1:=by
 unfold Yb
 apply div_le_one_of_le₀
 · exact_mod_cast z0 (qf (s₂:=C))
 · positivity

omit [zk P] in
lemma Zv (B C: zd P): 0<=Yj B C:=by
 unfold Yj YG
 apply zq
 intro x _
 apply zq
 intro y _
 split_ifs with h
 · have: 2<=B.card:=j6.mpr ⟨x,h.1,y,h.2.1,h.2.2⟩
   have: (2: xR)<=B.card:=by exact_mod_cast this
   have: 0<=(B.card: xR) - 1:=by linarith
   positivity
 · rfl

private lemma pair_fraction (k b: xR) (hk: k≠0) (hk1: k - 1≠0):
  b*(b-1)/(k*(k-1))=(b/k)^2 - (b/k)*(1-b/k)/(k-1):=by
 field_simp
 ring

omit [zk P] in
lemma zce (B C: zd P) (hB: 2<=B.card):
  Yj B C=(Yb B C)^2 - Yb B C*(1-Yb B C)/
   ((B.card: xR) - 1):=by
 have hk: (B.card: xR)≠0:=by exact_mod_cast (by omega: B.card≠0)
 have hk1: (B.card: xR) - 1≠0:=by
  have: (2: xR)<=B.card:=by exact_mod_cast hB
  linarith
 rw [zai,Yb,pair_fraction _ _ hk hk1]

lemma zdz (B C: zd P) (hB: 2<=B.card):
  zbc B C=Yb zb C*Yb B C -
   (B.card: xR)/za P*
    (Yb B C*(1-Yb B C)/((B.card: xR)-1)):=by
 have hk: (B.card: xR)≠0:=by exact_mod_cast (by omega: B.card≠0)
 rw [mixedCell_formula B C hB,zce B C hB]
 simp only [Yb,z5,zN]
 field_simp
 ring

lemma mixedCell_le_product (B C: zd P) (hB: 2<=B.card):
  zbc B C<=Yb zb C*Yb B C:=by
 rw [zdz B C hB]
 have hp:=Y0 B C
 have hp1:=QB B C
 have hk: (2: xR)<=B.card:=by exact_mod_cast hB
 have hk0: 0<=(B.card: xR) - 1:=by linarith
 have hp10: 0<=1-Yb B C:=sub_nonneg.mpr hp1
 have hh: 0<=(B.card: xR)/za P*
   (Yb B C*(1-Yb B C)/((B.card: xR)-1)):=by positivity
 linarith

lemma signedCell_formula (B C: zd P) (hB: 2<=B.card):
  (∑ x ∈ C,∑ y ∈ C,W7 B x y)=
   (Yb B C - Yb zb C)^2+
   (2*(B.card: xR)/za P - 1)*
    (Yb B C*(1-Yb B C)/((B.card: xR)-1)) -
   Yb zb C*(1-Yb zb C)/
    ((za P: xR)-1):=by
 have hP: 2<=(zb: zd P).card:=WI B hB
 simp_rw [W7,zh,zy,← zl]
 change Yj B C - 2*zbc B C+Yj zb C=_
 rw [zce B C hB,zdz B C hB,
  zce zb C hP]
 simp only [zN]
 ring

private lemma zcN (n m: xR) (hm: 2<=m) (hmn: m<=n):
   (1/2)*(m/n)^2<=m*(m-1)/(n*(n-1))∧
    m*(m-1)/(n*(n-1))<=(m/n)^2:=by
 have hn: 0<n:=by linarith
 have hn1: 0<n-1:=by linarith
 have hmn0: 0<=m/n:=div_nonneg (by linarith) hn.le
 have hlow: m/(2*n)<=(m-1)/(n-1):=by
   apply (J0 (by positivity) hn1).mpr
   nlinarith [mul_nonneg hn.le (show 0<=m-2 by linarith)]
 have hupp: (m-1)/(n-1)<=m/n:=by
   apply (J0 hn1 hn).mpr
   nlinarith
 have he: m*(m-1)/(n*(n-1))=(m/n)*((m-1)/(n-1)):=by
   field_simp
 rw [he]
 constructor
 · calc
    (1/2)*(m/n)^2=(m/n)*(m/(2*n)):=by ring
    _<=_:=zc hlow hmn0
 · simpa only [sq] using zc hupp hmn0

lemma Z4 (C: zd P) (hC: 2<=C.card):
   (1/2)*(Yb zb C)^2<=Yj zb C∧
    Yj zb C<=(Yb zb C)^2:=by
 rw [zai]
 simp only [Yb,z5,zN]
 apply zcN
 · exact_mod_cast hC
 · exact_mod_cast jf C

omit [zk P] in
lemma fiber_pair_lower (B C: zd P) (hB: 2<=B.card):
   (1/2)*(if 2/(B.card: xR)<=Yb B C then (Yb B C)^2 else 0)<=
    Yj B C:=by
 split_ifs with hp
 · have hk: 0<(B.card: xR):=by exact_mod_cast (by omega: 0<B.card)
   have hb: (2: xR)<=(B ∩ C).card:=
    (div_le_div_iff_of_pos_right hk).mp hp
   rw [zai,Yb]
   exact (zcN _ _ hb
    (by exact_mod_cast z0 (qf (s₂:=C)))).1
 · simpa only [mul_zero] using Zv B C

omit [zk P] in
lemma QO (B C: zd P) (hC: C.card<=1): Yj B C=0:=by
 unfold Yj
 apply jm
 intro x hx
 apply jm
 intro y hy
 have: x=y:=we.mp hC x hx y hy
 subst y
 exact zeb B x

lemma singleton_mixedCell (B C: zd P) (hC: C.card<=1): zbc B C=0:=by
 unfold zbc
 apply jm
 intro x hx
 apply jm
 intro y hy
 have: x=y:=we.mp hC x hx y hy
 subst y
 exact ze0 B x

omit [zk P] in
lemma zcO (B C: zd P) (hB: 2<=B.card) (hC: C.card<=1):
  (if 2/(B.card: xR)<=Yb B C then (Yb B C)^2 else 0)=0:=by
 have hk: 0<(B.card: xR):=by exact_mod_cast (by omega: 0<B.card)
 have hi: (B ∩ C).card<=1:=(z0 wi).trans hC
 have hiR: ((B ∩ C).card: xR)<2:=by exact_mod_cast (by omega: (B ∩ C).card<2)
 have hp: Yb B C<2/(B.card: xR):=
  (div_lt_div_iff_of_pos_right hk).mpr hiR
 simp only [not_le.mpr hp,reduceIte]

def WJ (B C: zd P): xR:=Yj B C - 2*zbc B C+
 Yj zb C

lemma zfi (B C: zd P):
  WJ B C= ∑ x ∈ C,∑ y ∈ C,W7 B x y:=by
 simp only [WJ,Yj,zbc,W7,
  zh,zy,zl]

lemma singleton_signedCell (B C: zd P) (hC: C.card<=1): WJ B C=0:=by
 simp [WJ,QO _ _ hC,singleton_mixedCell _ _ hC]

private lemma zem (p k ε: xR) (hp: 0<=p) (hp1: p<=1)
    (hk: 0<k-1) (he: 1/(k-1)<=ε):
    0<=p*(1-p)/(k-1)∧p*(1-p)/(k-1)<=ε*p:=by
  have hε: 0<=ε:=(by positivity: 0<=1/(k-1)).trans he
  constructor
  · exact div_nonneg (mul_nonneg hp (sub_nonneg.mpr hp1)) hk.le
  · calc
      p*(1-p)/(k-1)<=p/(k-1):=by
        apply zS _ hk.le
        nlinarith [sq_nonneg p]
      _=p*(1/(k-1)):=by ring
      _<=p*ε:=zc he hp
      _=_:=mul_comm _ _


lemma signedCell_lower (B C: zd P) (hB: 2<=B.card) (ε: xR)
  (hk: 1/((B.card: xR)-1)<=ε)
  (hn: 1/((za P: xR)-1)<=ε):
  (Yb B C - Yb zb C)^2 -
   ε*(Yb B C+Yb zb C)<=WJ B C:=by
 have hkr: (2: xR)<=B.card:=by exact_mod_cast hB
 have hnr: (2: xR)<=za P:=by exact_mod_cast WI B hB
 have hp:=zem (Yb B C) (B.card: xR) ε
  (Y0 B C) (QB B C) (by linarith) hk
 have ha:=zem (Yb zb C) (za P: xR) ε
  (Y0 _ C) (QB _ C) (by linarith) hn
 rw [zfi,signedCell_formula B C hB]
 have hc: 0<=2*(B.card: xR)/za P:=by positivity
 nlinarith [mul_nonneg hc hp.1]

section Family
variable {I: Type u2} [zk I]
variable (w: I → xR) (B: I → zd P)

lemma zcY (C: zd P) (M: xR)
  (hdom: ∀ x,(∑ i,w i*Yp (B i) x)<=M*Yp zb x):
  (∑ i,w i*Yb (B i) C)<=M*Yb zb C:=by
 simp_rw [← ZY,zl]
 rw [zA]
 exact zf fun x _=>hdom x

lemma family_large_raw (C: zd P) (M ε: xR)
  (hw: ∀ i,0<=w i) (hW: (∑ i,w i)<=1) (hε: 0<=ε)
  (hB: ∀ i,2<=(B i).card)
  (hk: ∀ i,1/(((B i).card: xR)-1)<=ε)
  (hn: 1/((za P: xR)-1)<=ε)
  (hmean: (∑ i,w i*Yb (B i) C)<=M*Yb zb C):
  (∑ i,w i*(Yb (B i) C - Yb zb C)^2) -
   ε*(M+1)*Yb zb C<=(∑ i,w i*WJ (B i) C):=by
 let a:=Yb zb C
 have ha: 0<=a:=Y0 _ _
 have hc: (∑ i,w i*Yb (B i) C)+(∑ i,w i)*a<=(M+1)*a:=by
  have:=zs hW ha
  dsimp [a] at*
  linarith
 calc
  _<=(∑ i,w i*(Yb (B i) C - a)^2) -
    ε*((∑ i,w i*Yb (B i) C)+(∑ i,w i)*a):=by
   have:=zc hc hε
   dsimp [a] at*
   nlinarith
  _= ∑ i,w i*((Yb (B i) C - a)^2 - ε*(Yb (B i) C+a)):=by
   simp only [mul_add,zl,zz]
   rw [sub_add_eq_sub_sub,← zy,← zy]
   apply ze rfl
   intro i _
   ring
  _<=_:=zf fun i _=>zc
   (signedCell_lower (B i) C (hB i) ε (hk i) hn) (hw i)

lemma family_large (C: zd P) (M ε τ: xR)
  (hw: ∀ i,0<=w i) (hW: (∑ i,w i)<=1) (hM: 0<=M) (hε: 0<=ε)
  (hτ: 0<τ) (hC: 2<=C.card) (ha: τ<=Yb zb C)
  (hB: ∀ i,2<=(B i).card)
  (hk: ∀ i,1/(((B i).card: xR)-1)<=ε)
  (hn: 1/((za P: xR)-1)<=ε)
  (hmean: (∑ i,w i*Yb (B i) C)<=M*Yb zb C):
  (∑ i,w i*(Yb (B i) C - Yb zb C)^2) -
   (2*ε*(M+1)/τ)*Yj zb C<=(∑ i,w i*WJ (B i) C):=by
 have hcomp:=(Z4 C hC).1
 have ha0:=Y0 (zb: zd P) C
 have hmass: Yb zb C<=2*Yj zb C/τ:=by
  apply (jE hτ).mpr
  nlinarith [zs ha ha0]
 have herr:=zc hmass (show 0<=ε*(M+1) by positivity)
 have h:=family_large_raw w B C M ε hw hW hε hB hk hn hmean
 have he: ε*(M+1)*(2*Yj zb C/τ)=
   (2*ε*(M+1)/τ)*Yj zb C:=by ring
 rw [he] at herr
 linarith

lemma family_small (C: zd P) (M: xR)
  (hw: ∀ i,0<=w i) (hM: 0<=M) (hC: 2<=C.card)
  (hB: ∀ i,2<=(B i).card)
  (hmean: (∑ i,w i*Yb (B i) C)<=M*Yb zb C):
  (1/2)*(∑ i,w i*(if 2/((B i).card: xR)<=Yb (B i) C then
   (Yb (B i) C)^2 else 0)) - 4*M*Yj zb C<=
   (∑ i,w i*WJ (B i) C):=by
 let a:=Yb zb C
 have ha0: 0<=a:=Y0 _ _
 have hp0:=Zv (zb: zd P) C
 have hc:=(Z4 C hC).1
 have hterm (i: I):
   (1/2)*(if 2/((B i).card: xR)<=Yb (B i) C then
    (Yb (B i) C)^2 else 0) - 2*a*Yb (B i) C<=WJ (B i) C:=by
  have Yc:=fiber_pair_lower (B i) C (hB i)
  have Yd:=mixedCell_le_product (B i) C (hB i)
  dsimp [WJ,a] at*
  linarith
 have hs:=zf (s:=zb) (fun i _=>
  zc (hterm i) (hw i))
 have he: (∑ i,w i*((1/2)*(if 2/((B i).card: xR)<=Yb (B i) C then
    (Yb (B i) C)^2 else 0) - 2*a*Yb (B i) C))=
   (1/2)*(∑ i,w i*(if 2/((B i).card: xR)<=Yb (B i) C then
    (Yb (B i) C)^2 else 0)) - 2*a*(∑ i,w i*Yb (B i) C):=by
  rw [zl,zl,← zy]
  apply ze rfl
  intro i _
  ring
 rw [he] at hs
 have hmean' :=zc hmean (show 0<=2*a by positivity)
 have hcomp:=zc hc (show 0<=4*M by positivity)
 dsimp [a] at*
 nlinarith

end Family



variable {Ω: Type u3} [zu Ω]

variable {I: Type u5} [zk I]

def Yk (w: I → xR) (B: I → zd P) (T: xR) (D: zd P): xR:=
 if T<D.card then
  ∑ i,w i*(Yb (B i) D - Yb zb D)^2
 else (1/2)* ∑ i,w i*
  (if 2/((B i).card: xR)<=Yb (B i) D then (Yb (B i) D)^2 else 0)

lemma zaz (w: I → xR) (B: I → zd P) (T: xR)
  (hT: 1<=T) (hB: ∀ i,2<=(B i).card) (D: zd P) (hD: D.card<=1):
  Yk w B T D=0:=by
 have hd: (D.card: xR)<=T:=(by exact_mod_cast hD: (D.card: xR)<=1).trans hT
 simp [Yk,not_lt.mpr hd,zcO _ _ (hB _) hD]

lemma varianceCell_bound (w: I → xR) (B: I → zd P) (T M ε τ: xR)
   (hw: ∀ i,0<=w i) (hW: (∑ i,w i)<=1)
   (hT: 1<=T) (hM: 0<=M) (hε: 0<=ε) (hτ: 0<τ)
   (hscale: τ*za P<=T)
   (hB: ∀ i,2<=(B i).card)
   (hk: ∀ i,1/(((B i).card: xR)-1)<=ε)
   (hn: 1/((za P: xR)-1)<=ε)
   (hdom: ∀ x,(∑ i,w i*Yp (B i) x)<=M*Yp zb x)
   (D: zd P):
   Yk w B T D<=(∑ i,w i*WJ (B i) D)+
     (2*ε*(M+1)/τ)*Yj zb D+
     4*M*(if (D.card: xR)<=T then Yj zb D else 0):=by
 have hmean:=zcY w B D M hdom
 have herr: 0<=(2*ε*(M+1)/τ)*Yj zb D:=by
   exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hε)
     (by linarith)) hτ.le) (Zv _ _)
 by_cases hD: T<(D.card: xR)
 · have hd2: 2<=D.card:=by
     have: (1: xR)<D.card:=hT.trans_lt hD
     exact_mod_cast (show 1<D.card by exact_mod_cast this)
   have hnp: 0<(za P: xR):=by
     exact_mod_cast (show 0<za P by have:=jf D; omega)
   have ha: τ<=Yb zb D:=by
     simp only [Yb,z5,zN]
     exact (jE hnp).mpr (hscale.trans hD.le)
   have hh:=family_large w B D M ε τ hw hW hM hε hτ hd2 ha hB hk hn hmean
   simp only [Yk,hD,reduceIte,not_le.mpr hD,mul_zero,add_zero]
   linarith
 · simp only [Yk,hD,reduceIte,not_lt.mp hD]
   by_cases hd2: 2<=D.card
   · have hh:=family_small w B D M hw hM hd2 hB hmean
     linarith
   · have hd1: D.card<=1:=by omega
     simp [zcO _ _ (hB _) hd1,singleton_signedCell _ _ hd1,
      QO _ _ hd1]

end WeakPinned.Yq

end OAI
end

section
namespace OAI

universe u1 u2 u3 u4 u5 u6 u7

open NumberField
open scoped BigOperators
open MeasureTheory
open scoped Topology
open MeasureTheory
open scoped Topology ENNReal
open MeasureTheory NumberField
open scoped BigOperators
open scoped BigOperators
open MeasureTheory

namespace WeakPinned.Zi
open Yn
variable {P: Type u1} [zk P] [zi P]
variable {K: Type u2} [Field K] [zD K]
variable (Z: P → K) (hZ: zg Z)

def Qg (C: zd P): xR:=
 (∑ v: zC K,YH.Za v* ∫ ω,(arch Z v ω).mass C ∂YT.YA)+
  (jI ℚ K: xR)⁻¹* ∑ v ∈ Zs Z hZ,(finite Z hZ v).mass C

lemma zeN (C: zd P): 0<=Qg Z hZ C:=by
 exact add_nonneg
  (zq (fun v _=>mul_nonneg (YH.zaP v)
   (jV (fun ω=>(arch Z v ω).Y8 C))))
  (mul_nonneg (by positivity) (zq (fun v _=>(finite Z hZ v).Y8 C)))

lemma zen (hn: 2<=za P) (x y: P) (hxy: x≠y):
   (∑ C,Qg Z hZ C*(if x ∈ C∧y ∈ C then (1: xR) else 0))=L Z hZ x y hxy:=by
 simp only [Qg,add_mul,zh,zz,
   mul_assoc,L]
 rw [← zl]
 congr 1
 · rw [zA]
   apply ze rfl
   intro v _
   rw [← zl,Yi.averaged_mass_overlap (arch Z v) (Zl Z hZ v)
    (YI Z hZ v) hn x y hxy]
 · congr 1
   rw [zA]
   apply ze rfl
   intro v _
   exact (finite Z hZ v).zcd hn x y hxy

end WeakPinned.Zi

namespace WeakPinned.Yq
variable {P: Type u3} [zk P] [zi P]

def Ya (m: zd P → xR) (f: zd P → xR): xR:= ∑ C,m C*f C

def Yx (m: zd P → xR) (x y: P): xR:=
 Ya m (fun C=>if x ∈ C∧y ∈ C then 1 else 0)

lemma weighted_cancel (m: zd P → xR) (b: xR) (S: P → xR)
  (hL: ∀ x y,x≠y → Yx m x y=b+S x+S y)
  (B: zd P) (hB: 2<=B.card): Ya m (WJ B)=0:=by
 have he: Ya m (WJ B)=
   ∑ x,∑ y,W7 B x y*Yx m x y:=by
  simp only [Ya,zfi]
  have hc (C: zd P): (∑ x ∈ C,∑ y ∈ C,W7 B x y)=
    ∑ x,∑ y,W7 B x y*(if x ∈ C∧y ∈ C then (1:xR) else 0):=by
   simp only [mul_ite,mul_one,mul_zero,ite_and]
   simp only [qU,jd]
   simp
  simp_rw [hc,zl]
  rw [zA]
  apply ze rfl
  intro x _
  rw [zA]
  apply ze rfl
  intro y _
  simp only [Yx,Ya,zl]
  apply ze rfl
  intro C _
  ring
 rw [he]
 exact variance_cancel B hB _ b S hL

lemma weighted_variance {I: Type u4} [zk I]
  (m: zd P → xR) (hm: ∀ C,0<=m C) (b: xR) (S: P → xR)
  (hL: ∀ x y,x≠y → Yx m x y=b+S x+S y)
  (w: I → xR) (B: I → zd P) (T M ε τ: xR)
  (hw: ∀ i,0<=w i) (hW: (∑ i,w i)<=1)
  (hT: 1<=T) (hM: 0<=M) (hε: 0<=ε) (hτ: 0<τ)
  (hscale: τ*za P<=T)
  (hB: ∀ i,2<=(B i).card)
  (hk: ∀ i,1/(((B i).card: xR)-1)<=ε)
  (hn: 1/((za P: xR)-1)<=ε)
  (hdom: ∀ x,(∑ i,w i*Yp (B i) x)<=M*Yp zb x):
  Ya m (Yk w B T)<=
   (2*ε*(M+1)/τ)*Ya m (Yj zb)+
   4*M*Ya m (fun C=>if (C.card: xR)<=T then Yj zb C else 0):=by
 have hh:=zf (s:=zb) (fun C _=>
  zc
   (varianceCell_bound w B T M ε τ hw hW hT hM hε hτ hscale hB hk hn hdom C) (hm C))
 simp only [mul_add,zh] at hh
 have hz: (∑ C,m C* ∑ i,w i*WJ (B i) C)=0:=by
  simp_rw [zl]
  rw [zA]
  have hi (i: I): (∑ C,m C*(w i*WJ (B i) C))=0:=by
   calc
    _=w i*Ya m (WJ (B i)):=by
     simp only [Ya,zl]
     apply ze rfl
     intro C _
     ring
    _=0:=by rw [weighted_cancel m b S hL _ (hB i),mul_zero]
  simp_rw [hi]
  exact jd
 rw [hz,zero_add] at hh
 simp only [← mul_add] at hh
 change Ya m (Yk w B T)<=_ at hh
 have he₁: (∑ C,m C*(2*ε*(M+1)/τ*Yj zb C))=
   (2*ε*(M+1)/τ)*Ya m (Yj zb):=by
  simp only [Ya,zl]
  apply ze rfl
  intro C _
  ring
 have he₂: (∑ C,m C*(4*M*(if (C.card: xR)<=T then Yj zb C else 0)))=
   4*M*Ya m (fun C=>if (C.card: xR)<=T then Yj zb C else 0):=by
  simp only [Ya,zl]
  apply ze rfl
  intro C _
  ring
 rwa [he₁,he₂] at hh
end WeakPinned.Yq

namespace WeakPinned.Zi
open Yn Yq
variable {P: Type u5} [zk P] [zi P]
variable {K: Type u6} [Field K] [zD K]
variable (Z1 Z2: P → K) (Yc: zg Z1) (Yd: zg Z2)

def totalMass (C: zd P): xR:=Qg Z1 Yc C+Qg Z2 Yd C

def Zo (x: P): xR:=S Z1 Yc x+S Z2 Yd x

def zcf: xR:=2*YT.zfR - M Z1 Yc - M Z2 Yd

lemma Y4 (C: zd P): 0<=totalMass Z1 Z2 Yc Yd C:=
 add_nonneg (zeN Z1 Yc C) (zeN Z2 Yd C)

lemma zaK (x: P): 0<=Zo Z1 Z2 Yc Yd x:=
 add_nonneg (S_nonneg Z1 Yc x) (S_nonneg Z2 Yd x)

lemma zaT (hn: 2<=za P) (x y: P) (hxy: x≠y):
  Yx (totalMass Z1 Z2 Yc Yd) x y=
   zcf Z1 Z2 Yc Yd+Zo Z1 Z2 Yc Yd x+Zo Z1 Z2 Yc Yd y:=by
 simp only [Yx,Ya,totalMass,add_mul,zh]
 rw [zen Z1 Yc hn x y hxy,zen Z2 Yd hn x y hxy,
  zaS Z1 Yc hn x y hxy,zaS Z2 Yd hn x y hxy]
 simp only [zcf,Zo]
 ring

theorem arithmetic_variance {I: Type u7} [zk I]
  (hnP: 2<=za P)
  (w: I → xR) (B: I → zd P) (T M0 ε τ: xR)
  (hw: ∀ i,0<=w i) (hW: (∑ i,w i)<=1)
  (hT: 1<=T) (hM: 0<=M0) (hε: 0<=ε) (hτ: 0<τ)
  (hscale: τ*za P<=T)
  (hB: ∀ i,2<=(B i).card)
  (hk: ∀ i,1/(((B i).card: xR)-1)<=ε)
  (hn: 1/((za P: xR)-1)<=ε)
  (hdom: ∀ x,(∑ i,w i*Yp (B i) x)<=M0*Yp zb x):
  Ya (totalMass Z1 Z2 Yc Yd) (Yk w B T)<=
   (2*ε*(M0+1)/τ)*Ya (totalMass Z1 Z2 Yc Yd) (Yj zb)+
   4*M0*Ya (totalMass Z1 Z2 Yc Yd)
    (fun C=>if (C.card: xR)<=T then Yj zb C else 0):=
 weighted_variance _ (Y4 Z1 Z2 Yc Yd) _ _
  (zaT Z1 Z2 Yc Yd hnP) w B T M0 ε τ hw hW hT hM hε hτ hscale hB hk hn hdom
end WeakPinned.Zi

end OAI
end

section
namespace OAI

universe u1 u2 u3 u4 u5 u6 u7 u8 u9

open NumberField
open scoped BigOperators
open MeasureTheory
open scoped Topology
open MeasureTheory
open scoped Topology ENNReal
open MeasureTheory NumberField
open scoped BigOperators
open scoped BigOperators
open MeasureTheory

namespace WeakPinned.Yn.Yi
open MeasureTheory
variable {P: Type u1} [zk P] [zi P]
variable (d: Yi P)

def YD (x: P) (r: xR): Prop:=za P<2*(d.cell r x).card
instance (x: P) (r: xR): Decidable (d.YD x r):=Jb _

omit [zi P] in
lemma sourceGiant_mono (x: P) {r t: xR} (htr: t<=r) (hr: d.YD x r):
  d.YD x t:=by
 classical
 have hc:=z0 (d.zdu htr x)
 unfold YD at*
 omega

omit [zi P] in
lemma sourceGiant_iff (x: P) (r: xR): d.YD x r ↔
   ∃ C: zd P,za P<2*C.card∧ ∀ y ∈ C,d.share r x y:=by
 classical
 constructor
 · intro h; exact ⟨d.cell r x,h,fun y hy=>(d.mem_cell r x y).mp hy⟩
 · rintro ⟨C,hc,hC⟩
   have hsub: C ⊆ d.cell r x:=fun y hy=>(d.mem_cell r x y).mpr (hC y hy)
   have:=z0 hsub
   unfold YD
   omega

lemma isClosed_sourceGiant (x: P): wV {r: xR | d.YD x r} :=by
 classical
 simp_rw [d.sourceGiant_iff,qy]
 apply Jx
 intro C
 simp only [wg]
 apply w1
 · by_cases h: za P<2*C.card<;>simp [h]
 · simp_rw [J3]
   apply JX
   intro y
   apply JX
   intro hy
   by_cases hxy: x=y
   · simp [share,hxy]
   · simp only [share,hxy,false_or]
     exact isClosed_le Wf qO

def zdW (x: P): xR:=sSup {r: xR | d.YD x r}

lemma zdA (hn: 2<=za P) (x: P) (r: xR):
  d.YD x r ↔ r<=d.zdW x:=by
 classical
 have hlo: d.YD x (-d.radius):=by
  classical
  unfold YD
  rw [d.zaX le_rfl,zN]
  omega
 have hle: ∀ t,d.YD x t → t<=d.radius:=by
  classical
  intro t ht
  exact d.zae hn ⟨d.cell t x,(d.mem_giants t _).mpr ⟨d.W5 t x,ht⟩⟩
 have hne: Wt {t: xR | d.YD x t} :=⟨-d.radius,hlo⟩
 have hbd: WC {t: xR | d.YD x t} :=⟨d.radius,fun t ht=>hle t ht⟩
 have hmem: d.YD x (d.zdW x):=(d.isClosed_sourceGiant x).csSup_mem hne hbd
 exact ⟨fun hr=>le_csSup hbd hr,fun hr=>d.sourceGiant_mono x hr hmem⟩

lemma zcx (x: P) (r: xR):
   d.YD x r ↔ (d.Y7 r).Nonempty∧x ∈ d.zbA r:=by
 classical
 constructor
 · intro hs
   have hc: d.cell r x ∈ d.Y7 r:=(d.mem_giants r _).mpr ⟨d.W5 r x,hs⟩
   exact ⟨⟨_,hc⟩,by rw [d.zcI hc]; exact d.self_mem_cell r x⟩
 · rintro ⟨⟨G,hG⟩,hx⟩
   rw [d.zcI hG] at hx
   obtain ⟨hGc,hGm⟩ :=(d.mem_giants r G).mp hG
   rwa [d.WR hGc hx] at hGm



lemma straddle_integral (hn: 2<=za P) (x: P) (h H: xR) (hH: 0<=H):
  (∫ r: xR,if d.YD x (h-r-H)∧ ¬d.YD x (h-r+H) then (1:xR) else 0)=2*H:=by
 classical
 have he: (fun r: xR=>if d.YD x (h-r-H)∧ ¬d.YD x (h-r+H) then (1:xR) else 0)=
   (Set.Ico (h-H-d.zdW x) (h+H-d.zdW x)).indicator (fun _=>(1:xR)):=by
  classical
  funext r
  simp only [d.zdA hn,not_le,jO,Set.mem_Ico]
  congr 1
  apply propext
  constructor<;>rintro ⟨Yc,Yd⟩ <;>constructor<;>linarith
 rw [he,j5 measurableSet_Ico]
 rw [integral_Ico_eq_integral_Ioc,← jl (by linarith: h-H-d.zdW x<=h+H-d.zdW x),qz]
 simp
 ring

def zdB (y: P) (T: xR): zd (zd P):=by
 classical
 exact zb.filter (fun C=> ∃ r: xR,C=d.cell r y∧(C.card: xR)<T)

def YW (y: P) (T: xR): zd P:=(d.zdB y T).biUnion id

omit [zi P] in
lemma smallCells_chain (y: P) (T: xR) {C E: zd P}
   (hC: C ∈ d.zdB y T) (hE: E ∈ d.zdB y T): C ⊆ E∨E ⊆ C:=by
 classical
 obtain ⟨r,rfl,hr⟩ :=(zp.mp hC).2
 obtain ⟨t,rfl,ht⟩ :=(zp.mp hE).2
 rcases le_total t r with h | h
 · exact Wd (d.zdu h y)
 · exact qY (d.zdu h y)

lemma smallNeighbors_card (y: P) (T: xR) (hT: 0<T):
   ((d.YW y T).card: xR)<T:=by
 classical
 by_cases hne: (d.zdB y T).Nonempty
 · obtain ⟨C,hC,hmax⟩ :=qo (d.zdB y T) WD hne
   have he: d.YW y T=C:=by
    classical
    apply zd.Subset.antisymm
    · intro x hx
      obtain ⟨E,hE,hx⟩ :=j8.mp hx
      change x ∈ E at hx
      rcases d.smallCells_chain y T hE hC with h | h
      · exact h hx
      · have he: C=E:=JJ h (hmax E hE)
        simpa only [he] using hx
    · intro x hx
      exact j8.mpr ⟨C,hC,hx⟩
   rw [he]
   obtain ⟨r,hr,ht⟩ :=(zp.mp hC).2
   exact ht
 · rw [YW,jh.mp hne]
   simpa using hT

lemma source_mem_smallNeighbors (y x: P) (r T: xR)
  (hxy: y ∈ d.cell r x) (hT: ((d.cell r x).card: xR)<T):
  x ∈ d.YW y T:=by
 classical
 have he:=d.zad ((d.mem_cell r x y).mp hxy)
 apply j8.mpr
 refine ⟨d.cell r y,?_,(d.mem_cell r y x).mpr (d.zfN ((d.mem_cell r x y).mp hxy))⟩
 apply zp.mpr
 exact ⟨zJ _,r,rfl,by rwa [← he]⟩
end WeakPinned.Yn.Yi

namespace WeakPinned.Yn.Yi
open MeasureTheory
variable {P: Type u2} [zk P] [zi P]
variable (d: Yi P)

lemma smallNeighbors_self (y: P) (T: xR) (hne: (d.YW y T).Nonempty):
  y ∈ d.YW y T:=by
 classical
 obtain ⟨x,hx⟩ :=hne
 obtain ⟨C,hC,hx⟩ :=j8.mp hx
 obtain ⟨r,rfl,hr⟩ :=(zp.mp hC).2
 apply j8.mpr
 exact ⟨d.cell r y,hC,d.self_mem_cell r y⟩

lemma smallNeighbors_erase_bound (hn: 2<=za P) (y: P)
   (τ: xR) (hτ: 0<τ) (hτ1: τ<=1):
   ((d.YW y (τ*za P)).erase y).card<=τ*((za P: xR)-1):=by
 classical
 have hn0: 0<(za P: xR):=by exact_mod_cast (show 0<za P by omega)
 have hn1: 0<=(za P: xR)-1:=by
   have: (2:xR)<=za P:=by exact_mod_cast hn
   linarith
 by_cases hne: (d.YW y (τ*za P)).Nonempty
 · have hy:=d.smallNeighbors_self y _ hne
   have hc:=d.smallNeighbors_card y (τ*za P) (mul_pos hτ hn0)
   rw [jy hy,Ju (qp.mpr hne),qe]
   nlinarith
 · rw [jh.mp hne]
   simp only [zd.erase_empty,zd.card_empty,Nat.cast_zero]
   exact mul_nonneg hτ.le hn1

end WeakPinned.Yn.Yi

namespace WeakPinned.YP
open MeasureTheory
variable {P: Type u3} [zk P] [zi P]

def mass (p: P → xR) (C: zd P): xR:= ∑ y ∈ C,p y

omit [zk P] [zi P] in
lemma Y8 {p: P → xR} (hp: ∀ y,0<=p y) (C: zd P): 0<=mass p C:=
 zq (fun y _=>hp y)

omit [zk P] [zi P] in
lemma mass_mono {p: P → xR} (hp: ∀ y,0<=p y) {C D: zd P} (h: C ⊆ D):
 mass p C<=mass p D:=jg h (fun y _ _=>hp y)

omit [zi P] in
lemma mass_le_one {p: P → xR} (hp: ∀ y,0<=p y) (h1: ∑ y,p y=1) (C: zd P):
 mass p C<=1:=by rw [← h1]; exact mass_mono hp (j9 C)

omit [zk P] in
lemma mass_diff_inter (p: P → xR) (C D: zd P):
  mass p C=mass p (C \ D)+mass p (C ∩ D):=by
 classical
 symm
 have hh:=zd.sum_sdiff (f:=p) (qf (s₁:=C) (s₂:=D))
 have he: C \ (C ∩ D)=C \ D:=by ext y; simp
 rw [he] at hh
 exact hh

lemma mass_cover (p: P → xR) (hp: ∀ y,0<=p y) (h1: ∑ y,p y=1)
  (C D: zd P): 1<=mass p C+mass p D+mass p (C ∪ D)ᶜ:=by
 classical
 rw [← h1]
 have he:=qg (C ∪ D) p
 have hu:=(zd.sum_union_inter (s₁:=C) (s₂:=D) (f:=p))
 have hn:=Y8 hp (C ∩ D)
 unfold mass at*
 linarith

lemma small_case_one (p: P → xR) (hp: ∀ y,0<=p y) (h1: ∑ y,p y=1)
  (C D: zd P) (lam: xR) (hlam: 0<=lam) (hlam2: lam<=1/2)
  (hC: mass p C<=lam):
  mass p C<=2*lam*mass p D+mass p (C ∪ D)ᶜ:=by
 classical
 have hc:=mass_cover p hp h1 C D
 have hnC:=Y8 hp C
 have hnD:=Y8 hp D
 have hnE:=Y8 hp (C∪D)ᶜ
 have hp2: mass p C<=1/2:=hC.trans hlam2
 nlinarith

end WeakPinned.YP

namespace WeakPinned.Yn.Yi
open MeasureTheory
variable {P: Type u4} [zk P] [zi P]
variable (d: Yi P)

lemma nongiant_share_overlap {r: xR} {x y: P} (hg: ¬ d.YD x r)
   (hy: y ∈ d.cell r x): 1<=d.YY r x y:=by
 classical
 have hs:=(d.mem_cell r x y).mp hy
 rw [d.Z9,if_pos hs]
 by_cases he: (d.Y7 r).Nonempty
 · have hx: x ∉ d.zbA r:=by
    intro hx
    exact hg ((d.zcx x r).mpr ⟨he,hx⟩)
   have hy' : y ∉ d.zbA r:=by
    intro hy'
    have hgy:=(d.zcx y r).mpr ⟨he,hy'⟩
    exact hg (by simpa only [YD,d.zad hs] using hgy)
   simp [ZN,Yf,he,hx,hy']
 · simp [ZN,Yf,he]

end WeakPinned.Yn.Yi

namespace WeakPinned.YP
open MeasureTheory Yn
variable {P: Type u5} [zk P] [zi P]

lemma zau (p: P → xR) (C: zd P):
  mass p C= ∑ y,if y ∈ C then p y else 0:=by
 classical
 simp [mass]

lemma mass_as_sum_off (p: P → xR) (x: P) (hx: p x=0) (C: zd P):
   mass p C= ∑ y,if x≠y∧y ∈ C then p y else 0:=by
 classical
 rw [zau]
 apply ze rfl
 intro y _
 by_cases hxy: x=y
 · subst y; simp [hx]
 · simp [hxy]

lemma nongiant_mass_bound (d: Yi P) (p: P → xR) (hp: ∀ y,0<=p y)
   (x: P) (r: xR):
   (if ¬d.YD x r then mass p (d.cell r x) else 0)<=
     ∑ y,p y*d.YY r x y:=by
 classical
 by_cases hg: d.YD x r
 · simp only [hg,wq,ite_false]
   exact zq (fun y _=>mul_nonneg (hp y) (d.Qj r x y).1)
 · simp only [hg,J5,ite_true]
   rw [zau]
   apply zf
   intro y _
   by_cases hy: y ∈ d.cell r x
   · simp only [hy,ite_true]
     nlinarith [d.nongiant_share_overlap hg hy,hp y]
   · simpa only [hy,ite_false] using mul_nonneg (hp y) (d.Qj r x y).1

lemma integral_open_interval (a b: xR):
  (∫ r: xR,if a<r∧r<b then (1:xR) else 0)=max (b-a) 0:=by
 have he: (fun r: xR=>if a<r∧r<b then (1:xR) else 0)=
   (Set.Ioo a b).indicator (fun _: xR=>(1:xR)):=by
  funext r; simp [jO]
 rw [he,j5 measurableSet_Ioo]
 simp [jT,JZ,Real.volume_Ioo,qv]

lemma integral_closed_interval (a b: xR):
  (∫ r: xR,if a<=r∧r<=b then (1:xR) else 0)=max (b-a) 0:=by
 have he: (fun r: xR=>if a<=r∧r<=b then (1:xR) else 0)=
   (JP a b).indicator (fun _: xR=>(1:xR)):=by
  funext r; simp [jO]
 rw [he,j5 J4]
 simp [jT,JZ,qZ,qv]

lemma zbE (a b: xR):
  zx (fun r: xR=>if a<r∧r<b then (1:xR) else 0):=by
 have he: (fun r: xR=>if a<r∧r<b then (1:xR) else 0)=
   (Set.Ioo a b).indicator (fun _: xR=>(1:xR)):=by
  funext r; simp [jO]
 rw [he,jQ measurableSet_Ioo]
 exact jY (by rw [Real.volume_Ioo]; exact jA)

lemma za3 (a b: xR):
  zx (fun r: xR=>if a<=r∧r<=b then (1:xR) else 0):=by
 have he: (fun r: xR=>if a<=r∧r<=b then (1:xR) else 0)=
   (JP a b).indicator (fun _: xR=>(1:xR)):=by
  funext r; simp [jO]
 rw [he,jQ J4]
 exact jY (by rw [qZ]; exact jA)

def zaA (d d' : Yi P) (p: P → xR) (x: P) (h H r: xR): xR:=
 mass p (d.cell r x ∪ d'.cell (h-r-H) x)ᶜ

def zbd (d d' : Yi P) (p: P → xR) (x: P) (h H r: xR): xR:=
 mass p (d.cell r x ∩ d'.cell (h-r+H) x)

lemma zdC (d d' : Yi P) (p: P → xR) (x: P) (hx: p x=0)
   (h H r: xR):
   zaA d d' p x h H r= ∑ y,p y*
    (if d.value x y<r∧r<h-H-d'.value x y then (1:xR) else 0):=by
 classical
 rw [zaA,zau]
 apply ze rfl
 intro y _
 by_cases hxy: x=y
 · subst y; simp [hx]
 · simp only [wG,JN,Yi.mem_cell,Yi.share,hxy,false_or,not_or,not_le]
   have he: (d.value x y<r∧d'.value x y<h-r-H) ↔
     d.value x y<r∧r<h-H-d'.value x y:=by constructor<;>rintro ⟨a,b⟩ <;>constructor<;>linarith
   simp only [he]
   split_ifs<;>simp

lemma zdX (d d' : Yi P) (p: P → xR) (x: P) (hx: p x=0)
   (h H r: xR):
   zbd d d' p x h H r= ∑ y,p y*
    (if h+H-d'.value x y<=r∧r<=d.value x y then (1:xR) else 0):=by
 classical
 rw [zbd,zau]
 apply ze rfl
 intro y _
 by_cases hxy: x=y
 · subst y; simp [hx]
 · simp only [zO,Yi.mem_cell,Yi.share,hxy,false_or]
   have he: (r<=d.value x y∧h-r+H<=d'.value x y) ↔
     h+H-d'.value x y<=r∧r<=d.value x y:=by constructor<;>rintro ⟨a,b⟩ <;>constructor<;>linarith
   simp only [he]
   split_ifs<;>simp

lemma zcy (d d' : Yi P) (p: P → xR) (x: P) (hx: p x=0)
  (h H: xR): zx (zaA d d' p x h H):=by
 change zx (fun r=>zaA d d' p x h H r)
 simp_rw [zdC d d' p x hx]
 exact zt _ (fun y _=>(zbE _ _).const_mul (p y))

lemma zcP (d d' : Yi P) (p: P → xR) (x: P) (hx: p x=0)
  (h H: xR): zx (zbd d d' p x h H):=by
 change zx (fun r=>zbd d d' p x h H r)
 simp_rw [zdX d d' p x hx]
 exact zt _ (fun y _=>(za3 _ _).const_mul (p y))

lemma minusError_integral (d d' : Yi P) (p: P → xR) (x: P) (hx: p x=0)
  (h H: xR): (∫ r,zaA d d' p x h H r)=
   ∑ y,p y*max (h-d.value x y-d'.value x y-H) 0:=by
 simp_rw [zdC d d' p x hx]
 rw [zK _ (fun y _=>(zbE _ _).const_mul (p y))]
 simp_rw [zI,integral_open_interval]
 apply ze rfl
 intro y _
 congr 2; ring

lemma plusError_integral (d d' : Yi P) (p: P → xR) (x: P) (hx: p x=0)
  (h H: xR): (∫ r,zbd d d' p x h H r)=
   ∑ y,p y*max (d.value x y+d'.value x y-h-H) 0:=by
 simp_rw [zdX d d' p x hx]
 rw [zK _ (fun y _=>(za3 _ _).const_mul (p y))]
 simp_rw [zI,integral_closed_interval]
 apply ze rfl
 intro y _
 congr 2; ring

lemma two_truncations (a H: xR) (hH: 0<=H):
   max (-a-H) 0+max (a-H) 0=max (|a|-H) 0:=by
 rcases le_total 0 a with ha | ha
 · rw [zW ha,Jr (by linarith: -a-H<=0),zero_add]
 · rw [Wg ha,Jr (by linarith: a-H<=0),add_zero]

lemma errors_integral (d d' : Yi P) (p: P → xR) (x: P) (hx: p x=0)
  (h H: xR) (hH: 0<=H):
  (∫ r,zaA d d' p x h H r+zbd d d' p x h H r)=
   ∑ y,p y*max (|d.value x y+d'.value x y-h|-H) 0:=by
 rw [integral_add (zcy d d' p x hx h H) (zcP d d' p x hx h H),
  minusError_integral d d' p x hx,plusError_integral d d' p x hx,← zh]
 apply ze rfl
 intro y _
 have he: h-d.value x y-d'.value x y-H= -(d.value x y+d'.value x y-h)-H:=by ring
 rw [he,← mul_add,two_truncations _ H hH]

end WeakPinned.YP

namespace WeakPinned.YP
open MeasureTheory Yn
variable {P: Type u6} [zk P] [zi P]


def W8 (d: Yi P) (p: P → xR) (x: P) (T lam r: xR): xR:=by
 classical
 exact if ¬d.YD x r∧((d.cell r x).card: xR)<T∧mass p (d.cell r x)<lam
  then mass p (d.cell r x) else 0

def ZI (d: Yi P) (p: P → xR) (x: P) (r: xR): xR:=
 if ¬d.YD x r then mass p (d.cell r x) else 0

def zbF (d: Yi P) (x: P) (h H r: xR): xR:=
 if d.YD x (h-r-H)∧ ¬d.YD x (h-r+H) then 1 else 0

def QF (d d' : Yi P) (p: P → xR) (x: P) (T t: xR): xR:=by
 classical
 exact ∑ y,p y*(if x ∈ (d.YW y T).erase y then d'.Yf t y else 0)

lemma neighborMass_nonneg (d d' : Yi P) (p: P → xR) (hp: ∀ y,0<=p y)
  (x: P) (T t: xR): 0<=QF d d' p x T t:=by
 classical
 exact zq (fun y _=>mul_nonneg (hp y) (by split_ifs; exact (d'.Zr t y).1; rfl))

omit [zi P] in
lemma zdd (d: Yi P) (p: P → xR) (hp: ∀ y,0<=p y)
  (x: P) (r: xR): 0<=ZI d p x r:=by
 unfold ZI
 split_ifs<;>first | exact Y8 hp _ | rfl

lemma case_three_bound (d d' : Yi P) (p: P → xR) (hp: ∀ y,0<=p y)
   (x: P) (hx: p x=0) (r t T: xR)
   (hT: ((d.cell r x).card: xR)<T) (hg: d'.YD x t):
   mass p (d.cell r x \ d'.cell t x)<=QF d d' p x T t:=by
 classical
 rw [mass_as_sum_off p x hx]
 unfold QF
 apply zf
 intro y _
 by_cases hy: x≠y∧y ∈ d.cell r x \ d'.cell t x
 · obtain ⟨hxy,hyD⟩ :=hy
   obtain ⟨hyU,hyV⟩ :=zd.mem_sdiff.mp hyD
   have hn: x ∈ (d.YW y T).erase y:=
    jL.mpr ⟨hxy,d.source_mem_smallNeighbors y x r T hyU hT⟩
   have hG: d'.cell t x ∈ d'.Y7 t:=(d'.mem_giants t _).mpr ⟨d'.W5 t x,hg⟩
   have he: (d'.Y7 t).Nonempty:=⟨_,hG⟩
   have hyo: y ∉ d'.zbA t:=by rwa [d'.zcI hG]
   simp [hxy,hyD,hn,Yi.Yf,he,hyo]
 · simp only [hy,ite_false]
   exact mul_nonneg (hp y) (by split_ifs; exact (d'.Zr t y).1; rfl)

lemma active_pointwise (d d' : Yi P) (p: P → xR) (hp: ∀ y,0<=p y)
   (h1: ∑ y,p y=1) (x: P) (hx: p x=0) (h H T lam r: xR)
   (hlam: 0<=lam) (hlam2: lam<=1/2):
   W8 d p x T lam r<=
     2*lam*ZI d' p x (h-r-H)+lam*zbF d' x h H r+
     zaA d d' p x h H r+zbd d d' p x h H r+
     QF d d' p x T (h-r+H):=by
 classical
 have hminus: 0<=zaA d d' p x h H r:=Y8 hp _
 have hplus: 0<=zbd d d' p x h H r:=Y8 hp _
 have hnbr:=neighborMass_nonneg d d' p hp x T (h-r+H)
 have hng:=zdd d' p hp x (h-r-H)
 have hstr: 0<=zbF d' x h H r:=by unfold zbF; split_ifs<;>norm_num
 unfold W8
 split_ifs with ha
 · obtain ⟨haG,haT,haP⟩ :=ha
   by_cases hg: d'.YD x (h-r-H)
   · by_cases hg' : d'.YD x (h-r+H)
     · have hthree:=case_three_bound d d' p hp x hx r (h-r+H) T haT hg'
       have he:=mass_diff_inter p (d.cell r x) (d'.cell (h-r+H) x)
       change mass p (d.cell r x)=_+zbd d d' p x h H r at he
       nlinarith
     · have hs: zbF d' x h H r=1:=by simp [zbF,hg,hg']
       rw [hs]
       nlinarith
   · have hone:=small_case_one p hp h1 (d.cell r x) (d'.cell (h-r-H) x) lam hlam hlam2 haP.le
     have hnge: ZI d' p x (h-r-H)=mass p (d'.cell (h-r-H) x):=by
       simp [ZI,hg]
     rw [hnge]
     change mass p (d.cell r x)<=_+zaA d d' p x h H r at hone
     nlinarith
 · positivity

omit [zi P] in
lemma nongiantMass_measurable (d: Yi P) (p: P → xR) (x: P):
  zr (ZI d p x):=by
 classical
 let f: zd P → xR:=fun C=>if ¬za P<2*C.card then mass p C else 0
 have h:=(zV f).comp (d.zaE x)
 have he: ZI d p x=f ∘ (fun r=>d.cell r x):=by
  funext r
  by_cases hg: za P<2*(d.cell r x).card
  · simp [ZI,f,Yi.YD,hg]
  · simp [ZI,f,Yi.YD,hg]
 rw [he]
 exact h

omit [zi P] in
lemma activeMass_measurable (d: Yi P) (p: P → xR) (x: P) (T lam: xR):
  zr (W8 d p x T lam):=by
 classical
 let f: zd P → xR:=fun C=>if ¬za P<2*C.card∧(C.card: xR)<T∧mass p C<lam
    then mass p C else 0
 have h:=(zV f).comp (d.zaE x)
 have he: W8 d p x T lam=f ∘ (fun r=>d.cell r x):=by
  funext r
  by_cases hg: za P<2*(d.cell r x).card
  · simp [W8,f,Yi.YD,hg]
  · simp [W8,f,Yi.YD,hg,Nat.not_lt.mp hg]
 rw [he]
 exact h

omit [zi P] in
lemma zaj (d: Yi P) (hn: 2<=za P)
   (p: P → xR) (hp: ∀ y,0<=p y) (h1: ∑ y,p y=1) (x: P) (hx: p x=0):
   zx (ZI d p x):=by
 classical
 apply Yi.ZX (nongiantMass_measurable d p x) (a:=-d.radius) (b:=d.radius) (C:=1)
 · intro r
   rw [zF,zW (zdd d p hp x r)]
   unfold ZI
   split_ifs<;>first | exact mass_le_one hp h1 _ | norm_num
 · intro r hr
   by_cases hlo: r<= -d.radius
   · have hG: d.YD x r:=by
      unfold Yi.YD
      rw [d.zaX hlo x,zN]
      omega
     simp [ZI,hG]
   · have hhi: d.radius<r:=by
      by_contra! hhi
      exact hr ⟨(not_le.mp hlo).le,hhi⟩
     simp only [ZI]
     rw [d.zb8 hhi x]
     have he: mass p {x} =0:=by simp [mass,hx]
     split_ifs<;>simp [he]

omit [zi P] in
lemma zaL (d: Yi P) (hn: 2<=za P)
  (p: P → xR) (hp: ∀ y,0<=p y) (h1: ∑ y,p y=1) (x: P) (hx: p x=0)
  (T lam: xR): zx (W8 d p x T lam):=by
 classical
 apply (zaj d hn p hp h1 x hx).mono'
  (activeMass_measurable d p x T lam).aestronglyMeasurable
 filter_upwards with r
 unfold W8 ZI
 split_ifs<;>simp_all [zW (Y8 hp (d.cell r x)),Y8 hp]

lemma straddle_integrable (d: Yi P) (hn: 2<=za P) (x: P) (h H: xR):
  zx (zbF d x h H):=by
 classical
 have he: zbF d x h H=
   (Set.Ico (h-H-d.zdW x) (h+H-d.zdW x)).indicator (fun _: xR=>(1:xR)):=by
  funext r
  simp only [zbF,d.zdA hn,not_le,jO,Set.mem_Ico]
  congr 1
  apply propext
  constructor<;>rintro ⟨a,b⟩ <;>constructor<;>linarith
 rw [he,jQ measurableSet_Ico]
 exact jY (by rw [Real.volume_Ico]; exact jA)

lemma neighborMass_integrable (d d' : Yi P) (hn: 2<=za P)
   (p: P → xR) (x: P) (T: xR): zx (QF d d' p x T):=by
 classical
 unfold QF
 apply zt
 intro y _
 apply zx.const_mul
 by_cases h: x ∈ (d.YW y T).erase y
 · simpa only [h,ite_true] using d'.Y5 hn y
 · simp only [h,ite_false]
   exact jG _ _ _

lemma neighborMass_integral (d d' : Yi P) (hn: 2<=za P)
   (p: P → xR) (x: P) (T: xR):
   (∫ r,QF d d' p x T r)=
     ∑ y,p y*(if x ∈ (d.YW y T).erase y then d'.Yh y else 0):=by
 classical
 unfold QF
 rw [zK]
 · apply ze rfl
   intro y _
   rw [zI]
   by_cases hh: x ∈ (d.YW y T).erase y
   · simp only [hh,ite_true,Yi.Yh]
   · simp only [hh,ite_false,integral_zero]
 · intro y _
   apply zx.const_mul
   by_cases hh: x ∈ (d.YW y T).erase y
   · simpa only [hh,ite_true] using d'.Y5 hn y
   · simp only [hh,ite_false]; exact jG _ _ _

end WeakPinned.YP

namespace WeakPinned.YP
open MeasureTheory Yn
variable {P: Type u7} [zk P] [zi P]

lemma pairMass_integrable (d: Yi P) (hn: 2<=za P)
   (p: P → xR) (x: P) (hx: p x=0):
   zx (fun r=> ∑ y,p y*d.YY r x y):=by
 apply zt
 intro y _
 by_cases hxy: x=y
 · subst y; simp only [hx,zero_mul]; exact jG _ _ _
 · exact (d.W6 hn x y hxy).const_mul _

lemma integral_nongiantMass_bound (d: Yi P) (hn: 2<=za P)
  (p: P → xR) (hp: ∀ y,0<=p y) (h1: ∑ y,p y=1) (x: P) (hx: p x=0):
  (∫ r,ZI d p x r)<= ∑ y,p y* ∫ r,d.YY r x y:=by
 calc
  _<= ∫ r: xR,∑ y,p y*d.YY r x y:=
   integral_mono (zaj d hn p hp h1 x hx) (pairMass_integrable d hn p x hx)
     (fun r=>nongiant_mass_bound d p hp x r)
  _=_:=by
   rw [zK]
   · exact ze rfl (fun y _=>zI (p y) _)
   · intro y _
     by_cases hxy: x=y
     · subst y; simp only [hx,zero_mul]; exact jG _ _ _
     · exact (d.W6 hn x y hxy).const_mul _

lemma active_integral (d d' : Yi P) (hn: 2<=za P)
  (p: P → xR) (hp: ∀ y,0<=p y) (h1: ∑ y,p y=1)
  (x: P) (hx: p x=0) (h H T lam: xR)
  (hH: 0<=H) (hlam: 0<=lam) (hlam2: lam<=1/2):
  (∫ r,W8 d p x T lam r)<=
   2*lam*(∑ y,p y* ∫ r,d'.YY r x y)+2*lam*H+
   (∑ y,p y*max (|d.value x y+d'.value x y-h|-H) 0)+
   ∑ y,p y*(if x ∈ (d.YW y T).erase y then d'.Yh y else 0):=by
 classical
 have hshift₁ (r: xR): h-r-H=(h-H)-r:=by ring
 have hshift₂ (r: xR): h-r+H=(h+H)-r:=by ring
 have hi1: zx (fun r=>2*lam*ZI d' p x (h-r-H)):=by
  simp_rw [hshift₁]
  exact ((JG _ (h-H)).mpr (zaj d' hn p hp h1 x hx)).const_mul _
 have hi2: zx (fun r=>lam*zbF d' x h H r):=
  (straddle_integrable d' hn x h H).const_mul _
 have hi3:=(zcy d d' p x hx h H).add (zcP d d' p x hx h H)
 have hi₄: zx (fun r=>QF d d' p x T (h-r+H)):=by
  simp_rw [hshift₂]
  exact (JG _ (h+H)).mpr (neighborMass_integrable d d' hn p x T)
 have hb:=integral_mono (zaL d hn p hp h1 x hx T lam)
  (((hi1.add hi2).add hi3).add hi₄) (fun r=>by
   have hh:=active_pointwise d d' p hp h1 x hx h H T lam r hlam hlam2
   dsimp only [jB]
   linarith)
 simp only [jB] at hb
 have he₁:=integral_add ((hi1.add hi2).add hi3) hi₄
 have he₂:=integral_add (hi1.add hi2) hi3
 have he₃:=integral_add hi1 hi2
 simp only [jB] at he₁ he₂ he₃
 rw [he₁,he₂,he₃] at hb
 rw [zI,zI] at hb
 simp_rw [hshift₁,hshift₂] at hb
 rw [J8,J8,
  neighborMass_integral d d' hn p x T,errors_integral d d' p x hx h H hH] at hb
 have hs: (∫ r,zbF d' x h H r)=2*H:=d'.straddle_integral hn x h H hH
 rw [hs] at hb
 have hng:=zc (integral_nongiantMass_bound d' hn p hp h1 x hx)
  (show 0<=2*lam by positivity)
 linarith

def YJ {I: Type u8} [zk I] (w: I → xR) (p: I → P → xR) (x: I → P) (a b: P): xR:=
 ∑ i,if x i=a then w i*p i b else 0

lemma fiber_neighbor_bound {I: Type u9} [zk I]
  (d d' : Yi P) (hn: 2<=za P)
  (w: I → xR) (p: I → P → xR) (x: I → P)
  (B τ: xR) (hB: 0<=B) (hτ: 0<τ) (hτ1: τ<=1)
  (hdom: ∀ a b,a≠b → YJ w p x a b<=B/((za P:xR)*((za P:xR)-1))):
  (∑ i,w i* ∑ y,p i y*
   (if x i ∈ (d.YW y (τ*za P)).erase y then d'.Yh y else 0))<=
   B*τ/za P* ∑ y,d'.Yh y:=by
 classical
 have hn0: 0<(za P:xR):=by exact_mod_cast (show 0<za P by omega)
 have hn1: 0<(za P:xR)-1:=by
  have: (2:xR)<=za P:=by exact_mod_cast hn
  linarith
 have hid (y: P):
   (∑ i,w i*(p i y*(if x i ∈ (d.YW y (τ*za P)).erase y then d'.Yh y else 0)))=
   (∑ a ∈ (d.YW y (τ*za P)).erase y,YJ w p x a y)*d'.Yh y:=by
  rw [zz]
  simp only [YJ,zz]
  rw [zA]
  apply ze rfl
  intro i _
  rw [← zz]
  have he: (∑ a ∈ (d.YW y (τ*za P)).erase y,
    if x i=a then w i*p i y else 0)=
    if x i ∈ (d.YW y (τ*za P)).erase y then w i*p i y else 0:=by
   simp [eq_comm]
  rw [he]
  split_ifs<;>ring
 simp_rw [zl]
 rw [zA]
 simp_rw [hid]
 have hb (y: P): (∑ a ∈ (d.YW y (τ*za P)).erase y,YJ w p x a y)<=B*τ/za P:=by
  calc
   _<=((d.YW y (τ*za P)).erase y).card*
     (B/((za P:xR)*((za P:xR)-1))):=by
    calc
     _<= ∑ a ∈ (d.YW y (τ*za P)).erase y,
       B/((za P:xR)*((za P:xR)-1)):=
      zf (fun a ha=>hdom a y (wN ha))
     _=_:=by simp
   _<=(τ*((za P:xR)-1))*(B/((za P:xR)*((za P:xR)-1))):=
    zs (d.smallNeighbors_erase_bound hn y τ hτ hτ1) (by positivity)
   _=_:=by field_simp
 exact zf (fun y _=>zs (hb y) (d'.Zu y))

end WeakPinned.YP

end OAI
end

section
namespace OAI

universe u1 u2 u3 u4 u5 u6 u7 u8 u9 u10

open NumberField
open scoped BigOperators
open MeasureTheory
open scoped Topology
open MeasureTheory
open scoped Topology ENNReal
open MeasureTheory NumberField
open scoped BigOperators
open scoped BigOperators
open MeasureTheory

namespace WeakPinned.YP
open MeasureTheory Yn Yq
variable {P: Type u1} {I: Type u2} [zk P] [zi P] [zk I]

def slice (w: I → xR) (p: I → P → xR) (x: I → P) (lam: xR) (C: zd P): xR:=
 ∑ i,w i*(if x i ∈ C∧mass (p i) C<lam then mass (p i) C else 0)

def WM (w: I → xR) (p: I → P → xR) (x: I → P) (C: zd P): xR:=
 ∑ a ∈ C,∑ b ∈ C,YJ w p x a b

omit [zk P] in
lemma zak (w: I → xR) (p: I → P → xR) (x: I → P) (C: zd P):
  WM w p x C= ∑ i,w i*(if x i ∈ C then mass (p i) C else 0):=by
 classical
 unfold WM YJ
 calc
  _= ∑ a ∈ C,∑ i,∑ b ∈ C,if x i=a then w i*p i b else 0:=by
   apply ze rfl
   intro a _
   exact zA
  _= ∑ i,∑ a ∈ C,∑ b ∈ C,if x i=a then w i*p i b else 0:=zA
  _=_:=by
   apply ze rfl
   intro i _
   have he (a: P): (∑ b ∈ C,if x i=a then w i*p i b else 0)=
     if x i=a then w i*mass (p i) C else 0:=by
    by_cases h: x i=a<;>simp [h,mass,zl]
   simp_rw [he]
   by_cases h: x i ∈ C<;>simp [h,eq_comm]

omit [zk P] in
lemma slice_le_edgeCell (w: I → xR) (p: I → P → xR) (x: I → P)
  (hw: ∀ i,0<=w i) (hp: ∀ i y,0<=p i y) (lam: xR) (C: zd P):
  slice w p x lam C<=WM w p x C:=by
 rw [zak]
 apply zf
 intro i _
 apply zc _ (hw i)
 split_ifs<;>simp_all [Y8 (hp i)]

omit [zk P] in
lemma slice_le_lam (w: I → xR) (p: I → P → xR) (x: I → P)
  (hw: ∀ i,0<=w i) (hW: ∑ i,w i=1) (lam: xR) (hlam: 0<=lam) (C: zd P):
  slice w p x lam C<=lam:=by
 calc
  _<= ∑ i,w i*lam:=by
   apply zf
   intro i _
   apply zc _ (hw i)
   split_ifs with h
   · exact h.2.le
   · exact hlam
  _=_:=by rw [← zz,hW,one_mul]

omit [zk P] in
lemma zdr (w: I → xR) (p: I → P → xR) (x: I → P)
   (hx: ∀ i,p i (x i)=0) (a: P): YJ w p x a a=0:=by
 classical
 apply jm
 intro i _
 by_cases h: x i=a
 · rw [if_pos h,← h,hx i,mul_zero]
 · simp [h]

lemma zfs (w: I → xR) (p: I → P → xR) (x: I → P)
   (hx: ∀ i,p i (x i)=0) (B: xR)
   (hdom: ∀ a b,a≠b → YJ w p x a b<=B/((za P:xR)*((za P:xR)-1)))
   (C: zd P): WM w p x C<=B*Yj zb C:=by
 classical
 simp only [Yj,zl,WM]
 apply zf
 intro a _
 apply zf
 intro b _
 by_cases hab: a=b
 · subst b; simp [zdr w p x hx,zeb]
 · simpa [YG,hab,jK] using hdom a b hab

omit [zk P] in
lemma zcZ (w: I → xR) (p: I → P → xR) (x: I → P)
   (hx: ∀ i,p i (x i)=0) (lam: xR) (C: zd P) (hC: C.card<=1):
   slice w p x lam C=0:=by
 classical
 apply jm
 intro i _
 by_cases hi: x i ∈ C
 · have he: C= {x i} :=zd.eq_singleton_iff_unique_mem.mpr
    ⟨hi,fun y hy=>(we.mp hC y hy (x i) hi)⟩
   simp [he,mass,hx]
 · simp [hi]

lemma zdY (w: I → xR) (p: I → P → xR) (x: I → P)
  (hw: ∀ i,0<=w i) (hW: ∑ i,w i=1) (hn: 2<=za P)
  (lam τ: xR) (hlam: 0<=lam) (hτ: 0<τ)
  (hτn: 2<=τ*(za P:xR)) (C: zd P)
  (hC: τ*(za P:xR)<=C.card):
  slice w p x lam C<=(2*lam/τ^2)*Yj zb C:=by
 have hn0: 0<(za P:xR):=by exact_mod_cast (show 0<za P by omega)
 have hm: 2<=C.card:=by exact_mod_cast hτn.trans hC
 have hcomp:=(Z4 C hm).1
 have ha: τ<=Yb zb C:=by
  simpa [Yb] using (jE hn0).mpr hC
 have hτsq: τ^2<=(Yb zb C)^2:=sq_le_sq₀ hτ.le (hτ.le.trans ha) |>.mpr ha
 have hlow: τ^2<=2*Yj zb C:=by linarith
 have hmul:=zc hlow hlam
 have he: lam<=(2*lam/τ^2)*Yj zb C:=by
  rw [div_mul_eq_mul_div]
  apply (jE (wy hτ)).mpr
  nlinarith
 exact (slice_le_lam w p x hw hW lam hlam C).trans he

lemma small_slice_bound (w: I → xR) (p: I → P → xR) (x: I → P)
   (hw: ∀ i,0<=w i) (hp: ∀ i y,0<=p i y) (hx: ∀ i,p i (x i)=0)
   (B τ lam: xR) (hB: 0<=B) (hτ: 0<=τ)
   (hdom: ∀ a b,a≠b → YJ w p x a b<=B/((za P:xR)*((za P:xR)-1)))
   (C: zd P) (hC: (C.card:xR)<τ*za P):
   slice w p x lam C<=B*τ*Yb zb C:=by
 by_cases hm: 2<=C.card
 · have hn: 0<(za P:xR):=by exact_mod_cast (show 0<za P from lt_of_lt_of_le (by omega) (jf C))
   have ha: Yb zb C<=τ:=by
    simpa [Yb] using (ji hn).mpr hC.le
   have ha0: 0<=Yb (zb: zd P) C:=Y0 _ _
   calc
    _<=B*Yj zb C:=(slice_le_edgeCell w p x hw hp lam C).trans (zfs w p x hx B hdom C)
    _<=B*(Yb zb C)^2:=zc (Z4 C hm).2 hB
    _<=B*τ*Yb zb C:=by nlinarith [mul_nonneg hB (mul_nonneg ha0 (sub_nonneg.mpr ha))]
 · rw [zcZ w p x hx lam C (by omega)]
   exact mul_nonneg (mul_nonneg hB hτ) (Y0 _ _)

end WeakPinned.YP

namespace WeakPinned.Yn.Yi
variable {P: Type u3} [zk P] [zi P]
variable (d: Yi P)
lemma sum_source_cell (f: zd P → xR) (r: xR) (x: P):
  (∑ C ∈ d.cells r,if x ∈ C then f C else 0)=f (d.cell r x):=by
 classical
 have he: ∀ C ∈ d.cells r,(if x ∈ C then f C else 0)=
    if C=d.cell r x then f (d.cell r x) else 0:=by
  intro C hC
  by_cases hx: x ∈ C
  · rw [d.WR hC hx]; simp [d.zeB]
  · have hn: C≠d.cell r x:=by intro h; apply hx; rw [h]; exact d.self_mem_cell r x
    simp [hx,hn]
 rw [ze rfl he]
 simp [d.W5 r x]

lemma zdD (f: zd P → xR) (r: xR):
  d.Z8 f r=
   (∑ C ∈ d.cells r,if ¬za P<2*C.card then f C else 0)+
   ∑ C ∈ d.Y7 r,f Cᶜ:=by
 classical
 simp only [Z8,transformed,wD,wE,
  wF,jk]
 change (∑ C ∈ (d.cells r).filter (fun C=> ¬za P<2*C.card),f C)+_=_
 rw [ja]
 rfl

lemma sum_complement_prob (r: xR):
   (∑ C ∈ d.Y7 r,Yq.Yb zb Cᶜ)=
    (∑ y,d.Yf r y)/(za P:xR):=by
 classical
 by_cases hg: (d.Y7 r).Nonempty
 · obtain ⟨G,hG⟩ :=hg
   have hs: d.Y7 r= {G} :=Wn fun C=>by
    simp only [JA]
    exact ⟨fun hC=>d.zcF hC hG,fun h=>h ▸ hG⟩
   have hne: (d.Y7 r).Nonempty:=⟨G,hG⟩
   have hi (y: P): d.Yf r y=if y ∈ Gᶜ then 1 else 0:=by
    simp [Yf,hne,d.zcI hG]
   simp_rw [hi]
   rw [Jt]
   simp only [z5,z4,ju,mul_one]
   simp [hs,Yq.Yb]
 · simp [jh.mp hg,Yf]
end WeakPinned.Yn.Yi

namespace WeakPinned.YP
open MeasureTheory Yn Yq
variable {P: Type u4} {I: Type u5} [zk P] [zi P] [zk I]

lemma nongiant_small_slice (d: Yi P) (w: I → xR) (p: I → P → xR) (x: I → P)
  (T lam r: xR):
  (∑ C ∈ d.cells r,if ¬za P<2*C.card∧(C.card:xR)<T then slice w p x lam C else 0)=
    ∑ i,w i*W8 d (p i) (x i) T lam r:=by
 classical
 have he (C: zd P):
    (if ¬za P<2*C.card∧(C.card:xR)<T then slice w p x lam C else 0)=
    ∑ i,w i*(if x i ∈ C then
      (if ¬za P<2*C.card∧(C.card:xR)<T∧mass (p i) C<lam then mass (p i) C else 0) else 0):=by
  by_cases h: ¬za P<2*C.card∧(C.card:xR)<T
  · simp only [h,slice]
    apply ze rfl
    intro i _
    by_cases hx: x i ∈ C<;>simp [hx]
  · simp only [h,ite_false]
    symm
    apply jm
    intro i _
    split_ifs with hx hh
    · exact wW (h ⟨hh.1,hh.2.1⟩)
    · exact mul_zero _
    · exact mul_zero _
 simp_rw [he]
 rw [zA]
 apply ze rfl
 intro i _
 rw [←zl,d.sum_source_cell]
 congr 1
 unfold W8 Yi.YD
 split_ifs<;>rfl

lemma pointwise_split (d: Yi P) (w: I → xR) (p: I → P → xR) (x: I → P)
  (hw: ∀ i,0<=w i) (hW: ∑ i,w i=1) (hp: ∀ i y,0<=p i y)
  (hx: ∀ i,p i (x i)=0) (hn: 2<=za P)
  (B τ lam r: xR) (hB: 0<=B) (hlam: 0<=lam) (hτ: 0<τ)
  (hτn: 2<=τ*(za P:xR))
  (hdom: ∀ a b,a≠b → YJ w p x a b<=B/((za P:xR)*((za P:xR)-1))):
  d.Z8 (slice w p x lam) r<=
    (2*lam/τ^2)*d.Z8 (Yj zb) r+
    B*τ/(za P:xR)*(∑ y,d.Yf r y)+
    ∑ i,w i*W8 d (p i) (x i) (τ*za P) lam r:=by
 classical
 have hcoef: 0<=2*lam/τ^2:=by positivity
 have hnng: ∀ C: zd P,0<=(2*lam/τ^2)*Yj zb C:=
  fun C=>mul_nonneg hcoef (Zv _ _)
 have hactual:
    (∑ C ∈ d.cells r,if ¬za P<2*C.card then slice w p x lam C else 0)<=
    (2*lam/τ^2)*(∑ C ∈ d.cells r,if ¬za P<2*C.card then Yj zb C else 0)+
    ∑ i,w i*W8 d (p i) (x i) (τ*za P) lam r:=by
  rw [←nongiant_small_slice,zl,←zh]
  apply zf
  intro C _
  by_cases hg: ¬za P<2*C.card
  · by_cases hc: (C.card:xR)<τ*za P
    · simp only [hg,hc,J5,true_and,ite_true]
      linarith [hnng C]
    · simp only [hg,hc,J5,true_and,ite_true,ite_false,add_zero]
      exact zdY w p x hw hW hn lam τ hlam hτ hτn C (jR hc)
  · simp [hg]
 have hgiant: (∑ C ∈ d.Y7 r,slice w p x lam Cᶜ)<=
    (2*lam/τ^2)*(∑ C ∈ d.Y7 r,Yj zb Cᶜ)+
    B*τ*(∑ C ∈ d.Y7 r,Yb zb Cᶜ):=by
  simp only [zl,←zh]
  apply zf
  intro C _
  by_cases hc: (Cᶜ.card:xR)<τ*za P
  · exact (small_slice_bound w p x hw hp hx B τ lam hB hτ.le hdom Cᶜ hc).trans (qL (hnng Cᶜ))
  · exact (zdY w p x hw hW hn lam τ hlam hτ hτn Cᶜ (jR hc)).trans
      (jn (mul_nonneg (mul_nonneg hB hτ.le) (Y0 _ _)))
 rw [d.sum_complement_prob] at hgiant
 rw [d.zdD,d.zdD]
 have he: B*τ*((∑ y,d.Yf r y)/(za P:xR))=
    B*τ/(za P:xR)*(∑ y,d.Yf r y):=by ring
 rw [he] at hgiant
 linarith

end WeakPinned.YP

namespace WeakPinned.Yn.Yi
open MeasureTheory
variable {P: Type u6} [zk P] [zi P]
variable (d: Yi P)
lemma zac (hn: 2<=za P) (f: zd P → xR)
   (hf: ∀ C,C.card<=1 → f C=0): zx (d.Z8 f):=by
 change zx (fun r=>d.Z8 f r)
 simp_rw [d.za2]
 apply zt
 intro C _
 by_cases hC: 2<=C.card
 · exact (d.zcC hn C hC).mul_const _
 · simp only [hf C (by omega),mul_zero]
   exact jG _ _ _
end WeakPinned.Yn.Yi

namespace WeakPinned.YP
open MeasureTheory Yn Yq
variable {P: Type u7} {I: Type u8} [zk P] [zi P] [zk I]

lemma integral_split (d: Yi P) (w: I → xR) (p: I → P → xR) (x: I → P)
  (hw: ∀ i,0<=w i) (hW: ∑ i,w i=1) (hp: ∀ i y,0<=p i y)
  (hp1: ∀ i,∑ y,p i y=1) (hx: ∀ i,p i (x i)=0) (hn: 2<=za P)
  (B τ lam: xR) (hB: 0<=B) (hlam: 0<=lam) (hτ: 0<τ)
  (hτn: 2<=τ*(za P:xR))
  (hdom: ∀ a b,a≠b → YJ w p x a b<=B/((za P:xR)*((za P:xR)-1))):
  (∑ C,d.mass C*slice w p x lam C)<=
   (2*lam/τ^2)*(∑ C,d.mass C*Yj zb C)+
   B*τ/(za P:xR)*(∑ y,d.Yh y)+
   ∑ i,w i*(∫ r,W8 d (p i) (x i) (τ*za P) lam r):=by
 classical
 have hi1:=(d.zac hn (Yj zb) (QO _)).const_mul (2*lam/τ^2)
 have hi2:=(zt (s:=zb) (fun y _=>d.Y5 hn y)).const_mul (B*τ/za P)
 have hi3:=zt (s:=zb) (fun i _=>
  (zaL d hn (p i) (hp i) (hp1 i) (x i) (hx i) (τ*za P) lam).const_mul (w i))
 have hb:=integral_mono (d.zac hn _ (zcZ w p x hx lam))
  ((hi1.add hi2).add hi3) (fun r=>pointwise_split d w p x hw hW hp hx hn B τ lam r hB hlam hτ hτn hdom)
 have ha:=integral_add (hi1.add hi2) hi3
 have hb' :=integral_add hi1 hi2
 simp only [jB] at hb ha hb'
 rw [ha,hb',zI,zI,
  d.Qv hn _ (QO _),
  d.Qv hn _ (zcZ w p x hx lam),
  zK _ (fun y _=>d.Y5 hn y),
  zK _ (fun i _=>
   (zaL d hn (p i) (hp i) (hp1 i) (x i) (hx i) (τ*za P) lam).const_mul (w i))] at hb
 simpa only [zI,Yi.Yh] using hb

lemma local_small_fiber (d d' : Yi P) (w: I → xR) (p: I → P → xR) (x: I → P)
  (hw: ∀ i,0<=w i) (hW: ∑ i,w i=1) (hp: ∀ i y,0<=p i y)
  (hp1: ∀ i,∑ y,p i y=1) (hx: ∀ i,p i (x i)=0) (hn: 2<=za P)
  (h: I → xR) (B τ lam H: xR) (hB: 0<=B) (hlam: 0<=lam) (hlam2: lam<=1/2)
  (hτ: 0<τ) (hτ1: τ<=1) (hτn: 2<=τ*(za P:xR)) (hH: 0<=H)
  (hdom: ∀ a b,a≠b → YJ w p x a b<=B/((za P:xR)*((za P:xR)-1))):
  (∑ C,d.mass C*slice w p x lam C)<=
   (2*lam/τ^2)*(∑ C,d.mass C*Yj zb C)+
   B*τ/(za P:xR)*((∑ y,d.Yh y)+(∑ y,d'.Yh y))+
   2*lam*(∑ i,w i*∑ y,p i y*∫ r,d'.YY r (x i) y)+2*lam*H+
   ∑ i,w i*∑ y,p i y*max (|d.value (x i) y+d'.value (x i) y-h i|-H) 0:=by
 have hb:=integral_split d w p x hw hW hp hp1 hx hn B τ lam hB hlam hτ hτn hdom
 have ha:=zf (s:=zb) (fun i _=>zc
  (active_integral d d' hn (p i) (hp i) (hp1 i) (x i) (hx i) (h i) H (τ*za P) lam hH hlam hlam2) (hw i))
 have hnbr:=fiber_neighbor_bound d d' hn w p x B τ hB hτ hτ1 hdom
 simp only [mul_add,zh] at ha
 have hc: (∑ i,w i*(2*lam*H))=2*lam*H:=by rw [←zz,hW,one_mul]
 have hi: (∑ i,w i*(2*lam*(∑ y,p i y*∫ r,d'.YY r (x i) y)))=
   2*lam*(∑ i,w i*(∑ y,p i y*∫ r,d'.YY r (x i) y)):=by
  rw [zl]
  exact ze rfl (fun i _=>by ring)
 rw [hc,hi] at ha
 linarith

end WeakPinned.YP

namespace WeakPinned.YP
open MeasureTheory Yn Yq
variable {P: Type u9} {I: Type u10} [zk P] [zi P] [zk I]

lemma pair_integral_edgeCell (d: Yi P) (hn: 2<=za P)
   (w: I → xR) (p: I → P → xR) (x: I → P) (hx: ∀ i,p i (x i)=0):
   (∑ i,w i*∑ y,p i y* ∫ r,d.YY r (x i) y)=
     ∑ C,d.mass C*WM w p x C:=by
 classical
 have hpair (i: I) (y: P):
     p i y*(∫ r,d.YY r (x i) y)=
     ∑ C,d.mass C*(if x i ∈ C∧y ∈ C then p i y else 0):=by
   by_cases hxy: x i=y
   · subst y; simp [hx]
   · have h:=d.zcd hn (x i) y hxy
     dsimp [Yi.YM] at h
     rw [← h,zl]
     apply ze rfl
     intro C _
     split_ifs<;>ring
 simp_rw [hpair,zl]
 conv_lhs=>arg 2; ext i; rw [zA]
 rw [zA]
 apply ze rfl
 intro C _
 rw [zak,zl]
 apply ze rfl
 intro i _
 by_cases hi: x i ∈ C
 · simp only [hi,true_and,ite_true,zau,zl]
   apply ze rfl
   intro y _
   split_ifs<;>ring
 · simp [hi]

lemma zbl (d d' : Yi P) (w: I → xR) (p: I → P → xR) (x: I → P)
  (hw: ∀ i,0<=w i) (hW: ∑ i,w i=1) (hp: ∀ i y,0<=p i y)
  (hp1: ∀ i,∑ y,p i y=1) (hx: ∀ i,p i (x i)=0) (hn: 2<=za P)
  (h: I → xR) (B τ lam H: xR) (hB: 0<=B) (hlam: 0<=lam) (hlam2: lam<=1/2)
  (hτ: 0<τ) (hτ1: τ<=1) (hτn: 2<=τ*(za P:xR)) (hH: 0<=H)
  (hdom: ∀ a b,a≠b → YJ w p x a b<=B/((za P:xR)*((za P:xR)-1))):
  (∑ C,d.mass C*slice w p x lam C)<=
   (2*lam/τ^2)*(∑ C,d.mass C*Yj zb C)+
   B*τ/(za P:xR)*((∑ y,d.Yh y)+(∑ y,d'.Yh y))+
   2*lam*B*(∑ C,d'.mass C*Yj zb C)+2*lam*H+
   ∑ i,w i*∑ y,p i y*max (|d.value (x i) y+d'.value (x i) y-h i|-H) 0:=by
 have hb:=local_small_fiber d d' w p x hw hW hp hp1 hx hn h B τ lam H hB hlam hlam2 hτ hτ1 hτn hH hdom
 rw [pair_integral_edgeCell d' hn w p x hx] at hb
 have hd: (∑ C,d'.mass C*WM w p x C)<=B*∑ C,d'.mass C*Yj zb C:=by
  rw [zl]
  apply zf
  intro C _
  calc
   _<=d'.mass C*(B*Yj zb C):=zc (zfs w p x hx B hdom C) (d'.Y8 C)
   _=_:=by ring
 have hh:=zc hd (show 0<=2*lam by positivity)
 nlinarith
end WeakPinned.YP

end OAI
end

section
namespace OAI

universe u1 u2 u3

open NumberField
open scoped BigOperators
open MeasureTheory
open scoped Topology
open MeasureTheory
open scoped Topology ENNReal
open MeasureTheory NumberField
open scoped BigOperators
open scoped BigOperators
open MeasureTheory

namespace WeakPinned.YT
open MeasureTheory

lemma QP {z w: xC} (hne: z≠w) (t: xR):
  zx (fun ω=>max (|error ω z w|-t) 0) YA:=
 (((Y6 hne).abs.sub (zM t)).sup (jG _ _ _))

lemma zcQ {z w : xC} (hne : z ≠ w) {t : xR} (ht : 0 <= t) :
  (∫ ω, max (|error ω z w|-t) 0 ∂YA) <= 4*zB (-t) := by
 have hm : zr (fun ω => max (|error ω z w|-t) 0) :=
  ((zbb hne).abs.sub_const t).max zE
 have hn (ω : YV) : 0 <= max (|error ω z w|-t) 0 := j2 _ _
 have hi := QP hne t
 have he : IntegrableOn (fun u : xR => (4*zB (-t))*zB (-u)) (Wo 0) volume := by
  simpa only [w6, IntegrableOn] using
   (wo (by norm_num : (-1:xR)<0) 0).const_mul (4*zB (-t))
 have hb : (∫⁻ ω, zU (max (|error ω z w|-t) 0) ∂YA) <=
   zU (4*zB (-t)) := by
  rw [qJ YA
   (zH hn) hm.aemeasurable]
  calc
   _ <= ∫⁻ u : xR in Wo 0, zU ((4*zB (-t))*zB (-u)) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem wm] with u hu
    have hu0 : 0 < u := hu
    have hs : {ω : YV | u < max (|error ω z w|-t) 0} =
       {ω : YV | u+t < |error ω z w|} := by
     ext ω
     simp only [JF,lt_max_iff]
     constructor
     · rintro (h | h) <;> linarith
     · intro h; exact Wd (by linarith)
    rw [hs, ← qK (Jg YA _)]
    have hh := abs_error_tail_full hne (add_nonneg hu.le ht)
    apply j7
    calc
     _ <= 4*zB (-(u+t)) := hh
     _ = _ := by rw [neg_add,wd]; ring
   _ = zU (4*zB (-t)) := by
    rw [← jN he (by filter_upwards with u; positivity)]
    congr 1
    rw [zI]
    have hz := integral_exp_mul_Ioi (by norm_num : (-1:xR)<0) (0:xR)
    simp only [w6,mul_zero,wx,neg_div_neg_eq,div_one] at hz
    rw [hz,mul_one]
 rw [← jN hi (zH hn)] at hb
 exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb

lemma truncated_sum_bound (a b H: xR):
   max (|a+b|-H) 0<=2*max (|a|-H/2) 0+2*max (|b|-H/2) 0:=by
 apply max_le
 · have ht:=abs_add_le a b
   have Yc:=Jn (|a|-H/2) 0
   have Yd:=Jn (|b|-H/2) 0
   have h₃:=j2 (|a|-H/2) 0
   have h₄:=j2 (|b|-H/2) 0
   linarith
 · positivity

lemma paired_error_mean {zfK w₁ zfS w₂: xC} (Yc: zfK≠w₁) (Yd: zfS≠w₂)
  {H: xR} (hH: 0<=H):
  (∫ ω,max (|error ω zfK w₁+error ω zfS w₂|-H) 0 ∂YA)<=
   16*zB (-H/2):=by
 have hi: zx (fun ω=>max (|error ω zfK w₁+error ω zfS w₂|-H) 0) YA:=by
  exact zx.sup (((Y6 Yc).add (Y6 Yd)).abs.sub
   (zM H)) (jG _ _ _)
 have hia:=QP Yc (H/2)
 have hib:=QP Yd (H/2)
 have hh:=integral_mono hi ((hia.const_mul 2).add (hib.const_mul 2))
  (fun ω=>truncated_sum_bound (error ω zfK w₁) (error ω zfS w₂) H)
 simp only [jB] at hh
 rw [integral_add (hia.const_mul 2) (hib.const_mul 2)] at hh
 simp only [zI] at hh
 have hta:=zcQ Yc (div_nonneg hH (by norm_num: (0:xR)<=2))
 have htb:=zcQ Yd (div_nonneg hH (by norm_num: (0:xR)<=2))
 rw [neg_div'] at hta htb
 linarith

end WeakPinned.YT

namespace WeakPinned.Zi
open Yn Yq YP
variable {P: Type u1} {I: Type u2} [zk P] [zi P] [zk I]
variable {K: Type u3} [Field K] [zD K]
variable (Z1 Z2: P → K) (Yc: zg Z1) (Yd: zg Z2)
include Yc Yd

lemma arch_fiber_defect (v: zC K) (a b: P) (hab: a≠b) (t: K)
  (ht: (Z1 a-Z1 b)*(Z2 a-Z2 b)=t):
  (fun ω=>(arch Z1 v ω).value a b+(arch Z2 v ω).value a b+zn (v t))=ᵐ[YT.YA]
   (fun ω=>YT.error ω (v.embedding (Z1 a)) (v.embedding (Z1 b))+
    YT.error ω (v.embedding (Z2 a)) (v.embedding (Z2 b))):=by
 have he:=YH.zbO v.val (Z1 a-Z1 b) (Z2 a-Z2 b)
  (zT.mpr (Yc.ne hab)) (zT.mpr (Yd.ne hab))
 rw [ht] at he
 change -zn (v (Z1 a-Z1 b))+ -zn (v (Z2 a-Z2 b))= -zn (v t) at he
 filter_upwards [QI Z1 Yc v hab,QI Z2 Yd v hab] with ω hA hB
 rw [hA,hB]
 simp only [YT.error,← map_sub,zC.norm_embedding_eq]
 linarith

lemma arch_defect_mean (v: zC K) (a b: P) (hab: a≠b) (t: K)
  (ht: (Z1 a-Z1 b)*(Z2 a-Z2 b)=t) (H: xR) (hH: 0<=H):
  (∫ ω,max (|(arch Z1 v ω).value a b+(arch Z2 v ω).value a b+zn (v t)|-H) 0 ∂YT.YA)<=
   16*zB (-H/2):=by
 have he:=arch_fiber_defect Z1 Z2 Yc Yd v a b hab t ht
 have he' : (fun ω=>max (|(arch Z1 v ω).value a b+(arch Z2 v ω).value a b+zn (v t)|-H) 0)=ᵐ[YT.YA]
   (fun ω=>max (|YT.error ω (v.embedding (Z1 a)) (v.embedding (Z1 b))+
    YT.error ω (v.embedding (Z2 a)) (v.embedding (Z2 b))|-H) 0):=by
  filter_upwards [he] with ω hh
  rw [hh]
 rw [jD he']
 exact YT.paired_error_mean (Zq Z1 Yc v hab) (Zq Z2 Yd v hab) hH

lemma zcR (v: zC K) (w: I → xR) (p: I → P → xR)
  (x: I → P) (t: I → K) (hw: ∀ i,0<=w i) (hW: ∑ i,w i=1)
  (hp: ∀ i y,0<=p i y) (hp1: ∀ i,∑ y,p i y=1) (hx: ∀ i,p i (x i)=0)
  (ht: ∀ i y,p i y≠0 → (Z1 (x i)-Z1 y)*(Z2 (x i)-Z2 y)=t i)
  (H: xR) (hH: 0<=H):
  (∫ ω,∑ i,w i*∑ y,p i y*max (|(arch Z1 v ω).value (x i) y+
   (arch Z2 v ω).value (x i) y+zn (v (t i))|-H) 0 ∂YT.YA)<=16*zB (-H/2):=by
 have hi (i: I) (y: P): zx (fun ω=>max (|(arch Z1 v ω).value (x i) y+
   (arch Z2 v ω).value (x i) y+zn (v (t i))|-H) 0) YT.YA:=
  ((((YI Z1 Yc v _ _).add (YI Z2 Yd v _ _)).add (zM _)).abs.sub
   (zM H)).sup (jG _ _ _)
 rw [zK _ (fun i _=>(zt (s:=zb)
  (fun y _=>(hi i y).const_mul _)).const_mul _)]
 simp_rw [zI,zK _ (fun y _=>(hi _ y).const_mul _),zI]
 calc
  _<= ∑ i,w i* ∑ y,p i y*(16*zB (-H/2)):=by
   apply zf
   intro i _
   apply zc _ (hw i)
   apply zf
   intro y _
   by_cases hy: p i y=0
   · simp [hy]
   · have hxy: x i≠y:=by intro he; rw [← he,hx i] at hy; exact hy rfl
     exact zc (arch_defect_mean Z1 Z2 Yc Yd v _ _ hxy _ (ht i y hy) H hH) (hp i y)
  _=_:=by simp only [← zz,hp1,one_mul,hW]

lemma arch_small_fiber (hn: 2<=za P) (v: zC K)
  (w: I → xR) (p: I → P → xR) (x: I → P) (t: I → K)
  (hw: ∀ i,0<=w i) (hW: ∑ i,w i=1) (hp: ∀ i y,0<=p i y)
  (hp1: ∀ i,∑ y,p i y=1) (hx: ∀ i,p i (x i)=0)
  (ht: ∀ i y,p i y≠0 → (Z1 (x i)-Z1 y)*(Z2 (x i)-Z2 y)=t i)
  (B τ lam H: xR) (hB: 0<=B) (hlam: 0<=lam) (hlam2: lam<=1/2)
  (hτ: 0<τ) (hτ1: τ<=1) (hτn: 2<=τ*(za P:xR)) (hH: 0<=H)
  (hdom: ∀ a b,a≠b → YJ w p x a b<=B/((za P:xR)*((za P:xR)-1))):
  (∑ C,(∫ ω,(arch Z1 v ω).mass C ∂YT.YA)*slice w p x lam C)<=
   (2*lam/τ^2)*(∑ C,(∫ ω,(arch Z1 v ω).mass C ∂YT.YA)*Yj zb C)+
   B*τ/(za P:xR)*((∑ y,∫ ω,(arch Z1 v ω).Yh y ∂YT.YA)+
    (∑ y,∫ ω,(arch Z2 v ω).Yh y ∂YT.YA))+
   2*lam*B*(∑ C,(∫ ω,(arch Z2 v ω).mass C ∂YT.YA)*Yj zb C)+2*lam*H+
   16*zB (-H/2):=by
 have hiM₁ (C: zd P):=Yi.Qf (arch Z1 v) (Zl Z1 Yc v)
  (YI Z1 Yc v) hn C
 have hiM₂ (C: zd P):=Yi.Qf (arch Z2 v) (Zl Z2 Yd v)
  (YI Z2 Yd v) hn C
 have hiS₁ (y: P):=Yi.ZO (arch Z1 v) (Zl Z1 Yc v)
  (YI Z1 Yc v) hn y
 have hiS₂ (y: P):=Yi.ZO (arch Z2 v) (Zl Z2 Yd v)
  (YI Z2 Yd v) hn y
 have hiE (i: I) (y: P): zx (fun ω=>max (|(arch Z1 v ω).value (x i) y+
   (arch Z2 v ω).value (x i) y+zn (v (t i))|-H) 0) YT.YA:=by
  have hd:=((YI Z1 Yc v (x i) y).add (YI Z2 Yd v (x i) y)).add
   (zM (zn (v (t i))))
  exact (hd.abs.sub (zM H)).sup (jG _ _ _)
 have hA:=(zt (s:=zb) (fun C _=>(hiM₁ C).mul_const (Yj zb C))).const_mul (2*lam/τ^2)
 have hS:=((zt (s:=zb) (fun y _=>hiS₁ y)).add
  (zt (s:=zb) (fun y _=>hiS₂ y))).const_mul (B*τ/za P)
 have hA' :=(zt (s:=zb) (fun C _=>(hiM₂ C).mul_const (Yj zb C))).const_mul (2*lam*B)
 have hE:=zt (s:=zb) (fun i _=>
  (zt (s:=zb) (fun y _=>(hiE i y).const_mul (p i y))).const_mul (w i))
 have hb:=integral_mono (zt (s:=zb) (fun C _=>(hiM₁ C).mul_const (slice w p x lam C)))
  ((((hA.add hS).add hA').add (zM (2*lam*H))).add hE)
  (fun ω=>by
   simpa only [jB,w2] using
    (zbl (arch Z1 v ω) (arch Z2 v ω) w p x hw hW hp hp1 hx hn
     (fun i=> -zn (v (t i))) B τ lam H hB hlam hlam2 hτ hτ1 hτn hH hdom))
 have hI₁:=integral_add (((hA.add hS).add hA').add (zM (2*lam*H))) hE
 have hI₂:=integral_add ((hA.add hS).add hA') (zM (2*lam*H))
 have hI₃:=integral_add (hA.add hS) hA'
 have hI₄:=integral_add hA hS
 have hI₅:=integral_add (zt (s:=zb) (fun y _=>hiS₁ y))
  (zt (s:=zb) (fun y _=>hiS₂ y))
 simp only [jB] at hb hI₁ hI₂ hI₃ hI₄ hI₅
 rw [hI₁,hI₂,hI₃,hI₄] at hb
 simp only [jT,probReal_univ,one_smul,zI] at hb
 rw [hI₅] at hb
 rw [zK _ (fun C _=>(hiM₁ C).mul_const (slice w p x lam C)),
  zK _ (fun C _=>(hiM₁ C).mul_const (Yj zb C)),
  zK _ (fun C _=>(hiM₂ C).mul_const (Yj zb C)),
  zK _ (fun y _=>hiS₁ y),zK _ (fun y _=>hiS₂ y)] at hb
 simp only [JU] at hb
 have he:=zcR Z1 Z2 Yc Yd v w p x t hw hW hp hp1 hx ht H hH
 linarith

lemma finite_small_fiber (hn: 2<=za P) (v: FinitePlace K)
  (w: I → xR) (p: I → P → xR) (x: I → P) (t: I → K)
  (hw: ∀ i,0<=w i) (hW: ∑ i,w i=1) (hp: ∀ i y,0<=p i y)
  (hp1: ∀ i,∑ y,p i y=1) (hx: ∀ i,p i (x i)=0)
  (ht: ∀ i y,p i y≠0 → (Z1 (x i)-Z1 y)*(Z2 (x i)-Z2 y)=t i)
  (B τ lam: xR) (hB: 0<=B) (hlam: 0<=lam) (hlam2: lam<=1/2)
  (hτ: 0<τ) (hτ1: τ<=1) (hτn: 2<=τ*(za P:xR))
  (hdom: ∀ a b,a≠b → YJ w p x a b<=B/((za P:xR)*((za P:xR)-1))):
  (∑ C,(finite Z1 Yc v).mass C*slice w p x lam C)<=
    (2*lam/τ^2)*(∑ C,(finite Z1 Yc v).mass C*Yj zb C)+
    B*τ/(za P:xR)*((∑ y,(finite Z1 Yc v).Yh y)+(∑ y,(finite Z2 Yd v).Yh y))+
    2*lam*B*(∑ C,(finite Z2 Yd v).mass C*Yj zb C):=by
 have hb:=zbl (finite Z1 Yc v) (finite Z2 Yd v) w p x hw hW hp hp1 hx hn
  (fun i=> -zn (v (t i))) B τ lam 0 hB hlam hlam2 hτ hτ1 hτn (le_refl _) hdom
 have he (i: I) (y: P): p i y*max (|(finite Z1 Yc v).value (x i) y+
    (finite Z2 Yd v).value (x i) y- -zn (v (t i))|-0) 0=0:=by
  by_cases hy: p i y=0
  · simp [hy]
  · have hxy: x i≠y:=by intro he; rw [← he,hx i] at hy; exact hy rfl
    have hh:=YH.zbO v.val (Z1 (x i)-Z1 y) (Z2 (x i)-Z2 y)
     (zT.mpr (Yc.ne hxy)) (zT.mpr (Yd.ne hxy))
    change -zn (v (Z1 (x i)-Z1 y))+ -zn (v (Z2 (x i)-Z2 y))=
     -zn (v ((Z1 (x i)-Z1 y)*(Z2 (x i)-Z2 y))) at hh
    rw [ht i y hy] at hh
    simp only [finite,hxy,reduceIte,hh,sub_self,abs_zero,max_self,mul_zero]
 simpa only [he,jd,mul_zero,add_zero] using hb

omit Yc Yd in
lemma zde {Z: P → K} (hZ: zg Z) (v: FinitePlace K)
   (hv: v ∉ Zs Z hZ): ∀ a b,(finite Z hZ v).value a b=0:=by
 intro a b
 by_cases hab: a=b
 · simp [finite,hab]
 · have hunit: v (Z a-Z b)=1:=by
    by_contra h
    exact hv ((zfh Z hZ v).mpr ⟨a,b,hab,h⟩)
   simp [finite,hab,hunit]

omit Yc Yd in
lemma finite_mass_zero {Z: P → K} (hZ: zg Z) (hn: 2<=za P)
   (v: FinitePlace K) (hv: v ∉ Zs Z hZ) (C: zd P): (finite Z hZ v).mass C=0:=by
 have hz:=(finite Z hZ v).zfD hn (zde hZ v hv)
 by_cases hC: C.card<=1
 · exact (finite Z hZ v).mass_singleton C hC
 · obtain ⟨a,ha,b,hb,hab⟩ :=j6.mp (by omega: 1<C.card)
   have hl:=(finite Z hZ v).zeM hn C a b hab ha hb
   rw [hz.2.2 a b hab] at hl
   exact jM hl ((finite Z hZ v).Y8 C)

omit Yc Yd in
lemma zc0 {Z: P → K} (hZ: zg Z) (hn: 2<=za P)
  (V: zd (FinitePlace K)) (hV: Zs Z hZ ⊆ V) (C: zd P):
  (∑ v ∈ V,(finite Z hZ v).mass C)= ∑ v ∈ Zs Z hZ,(finite Z hZ v).mass C:=by
 symm
 exact qC hV (fun v _ hv=>finite_mass_zero hZ hn v hv C)

omit Yc Yd in
lemma za4 {Z: P → K} (hZ: zg Z) (hn: 2<=za P)
  (V: zd (FinitePlace K)) (hV: Zs Z hZ ⊆ V) (a: P):
  (∑ v ∈ V,(finite Z hZ v).Yh a)= ∑ v ∈ Zs Z hZ,(finite Z hZ v).Yh a:=by
 symm
 exact qC hV (fun v _ hv=>
  ((finite Z hZ v).zfD hn (zde hZ v hv)).2.1 a)

omit Yc Yd in
def Zx (V: zd (FinitePlace K)) (A: zC K → xR) (F: FinitePlace K → xR): xR:=
 (∑ v,YH.Za v*A v)+(jI ℚ K:xR)⁻¹* ∑ v ∈ V,F v

omit Yc Yd in
lemma zcg (V: zd (FinitePlace K)) {A A' : zC K → xR} {F F' : FinitePlace K → xR}
   (hA: ∀ v,A v<=A' v) (hF: ∀ v ∈ V,F v<=F' v): Zx V A F<=Zx V A' F' :=by
 apply add_le_add
 · exact zf (fun v _=>zc (hA v) (YH.zaP v))
 · exact zc (zf hF) (by positivity)

omit Yc Yd in
lemma placeAverage_add (V: zd (FinitePlace K)) (A A' : zC K → xR) (F F' : FinitePlace K → xR):
  Zx V (fun v=>A v+A' v) (fun v=>F v+F' v)=Zx V A F+Zx V A' F' :=by
 simp only [Zx,mul_add,zh]
 ring

omit Yc Yd in
lemma placeAverage_mul (V: zd (FinitePlace K)) (a: xR) (A: zC K → xR) (F: FinitePlace K → xR):
   Zx V (fun v=>a*A v) (fun v=>a*F v)=a*Zx V A F:=by
 simp only [Zx,zl,mul_add]
 congr 1
 · exact ze rfl (fun v _=>by ring)
 · exact ze rfl (fun v _=>by ring)

omit Yc Yd in
lemma zal (V: zd (FinitePlace K)) (a: xR):
  Zx V (fun _=>a) (fun _=>0)=a:=by
 simp only [Zx,jd,mul_zero,add_zero,← zz,YH.zdx,one_mul]

omit Yc Yd in
lemma QW {Z: P → K} (hZ: zg Z) (hn: 2<=za P)
   (V: zd (FinitePlace K)) (hV: Zs Z hZ ⊆ V) (f: zd P → xR):
   Ya (Qg Z hZ) f=Zx V
    (fun v=> ∑ C,(∫ ω,(arch Z v ω).mass C ∂YT.YA)*f C)
    (fun v=> ∑ C,(finite Z hZ v).mass C*f C):=by
 simp only [Ya,Qg,Zx,add_mul,zh]
 congr 1
 · simp_rw [zl,zz]
   rw [zA]
   apply ze rfl
   intro v _
   exact ze rfl (fun C _=>by ring)
 · rw [zA (s:=V)]
   simp_rw [← zz,zc0 hZ hn V hV,zl]
   exact ze rfl (fun C _=>by rw [← zl]; ring)

omit Yc Yd in
lemma zam {Z: P → K} (hZ: zg Z) (hn: 2<=za P)
   (V: zd (FinitePlace K)) (hV: Zs Z hZ ⊆ V):
   (∑ y,S Z hZ y)=Zx V
    (fun v=> ∑ y,∫ ω,(arch Z v ω).Yh y ∂YT.YA)
    (fun v=> ∑ y,(finite Z hZ v).Yh y):=by
 simp only [S,Zx,zh]
 congr 1
 · simp_rw [zl]
   rw [zA]
 · rw [zA (s:=V)]
   simp_rw [za4 hZ hn V hV,zl]

lemma za5 (hn: 2<=za P)
  (w: I → xR) (p: I → P → xR) (x: I → P) (t: I → K)
  (hw: ∀ i,0<=w i) (hW: ∑ i,w i=1) (hp: ∀ i y,0<=p i y)
  (hp1: ∀ i,∑ y,p i y=1) (hx: ∀ i,p i (x i)=0)
  (ht: ∀ i y,p i y≠0 → (Z1 (x i)-Z1 y)*(Z2 (x i)-Z2 y)=t i)
  (B τ lam H: xR) (hB: 0<=B) (hlam: 0<=lam) (hlam2: lam<=1/2)
  (hτ: 0<τ) (hτ1: τ<=1) (hτn: 2<=τ*(za P:xR)) (hH: 0<=H)
  (hdom: ∀ a b,a≠b → YJ w p x a b<=B/((za P:xR)*((za P:xR)-1))):
  Ya (Qg Z1 Yc) (slice w p x lam)<=
   (2*lam/τ^2)*Ya (Qg Z1 Yc) (Yj zb)+
   B*τ/(za P:xR)*((∑ y,S Z1 Yc y)+(∑ y,S Z2 Yd y))+
   2*lam*B*Ya (Qg Z2 Yd) (Yj zb)+2*lam*H+
   16*zB (-H/2):=by
 classical
 let V:=Zs Z1 Yc ∪ Zs Z2 Yd
 have hV₁: Zs Z1 Yc ⊆ V:=qh
 have hV₂: Zs Z2 Yd ⊆ V:=J9
 have hf (v: FinitePlace K): (∑ C,(finite Z1 Yc v).mass C*slice w p x lam C)<=
   (2*lam/τ^2)*(∑ C,(finite Z1 Yc v).mass C*Yj zb C)+
   B*τ/(za P:xR)*((∑ y,(finite Z1 Yc v).Yh y)+(∑ y,(finite Z2 Yd v).Yh y))+
   2*lam*B*(∑ C,(finite Z2 Yd v).mass C*Yj zb C)+0+0:=by
  simpa only [add_zero] using finite_small_fiber Z1 Z2 Yc Yd hn v w p x t hw hW hp hp1 hx ht B τ lam hB hlam hlam2 hτ hτ1 hτn hdom
 have hb:=zcg V
  (fun v=>arch_small_fiber Z1 Z2 Yc Yd hn v w p x t hw hW hp hp1 hx ht B τ lam H hB hlam hlam2 hτ hτ1 hτn hH hdom)
  (fun v _=>hf v)
 simp only [placeAverage_add,placeAverage_mul,zal] at hb
 rw [← QW Yc hn V hV₁,← QW Yc hn V hV₁,
  ← QW Yd hn V hV₂,← zam Yc hn V hV₁,
  ← zam Yd hn V hV₂] at hb
 exact hb



lemma arithmetic_small_fiber (hn: 2<=za P)
  (w: I → xR) (p: I → P → xR) (x: I → P) (t: I → K)
  (hw: ∀ i,0<=w i) (hW: ∑ i,w i=1) (hp: ∀ i y,0<=p i y)
  (hp1: ∀ i,∑ y,p i y=1) (hx: ∀ i,p i (x i)=0)
  (ht: ∀ i y,p i y≠0 → (Z1 (x i)-Z1 y)*(Z2 (x i)-Z2 y)=t i)
  (B τ lam H: xR) (hB: 0<=B) (hlam: 0<=lam) (hlam2: lam<=1/2)
  (hτ: 0<τ) (hτ1: τ<=1) (hτn: 2<=τ*(za P:xR)) (hH: 0<=H)
  (hdom: ∀ a b,a≠b → YJ w p x a b<=B/((za P:xR)*((za P:xR)-1))):
  Ya (totalMass Z1 Z2 Yc Yd) (slice w p x lam)<=
   (2*lam/τ^2+2*lam*B)*Ya (totalMass Z1 Z2 Yc Yd) (Yj zb)+
   2*B*τ/(za P:xR)*(∑ y,Zo Z1 Z2 Yc Yd y)+4*lam*H+
   32*zB (-H/2):=by
 have hA:=za5 Z1 Z2 Yc Yd hn w p x t hw hW hp hp1 hx ht B τ lam H hB hlam hlam2 hτ hτ1 hτn hH hdom
 have ht' : ∀ i y,p i y≠0 → (Z2 (x i)-Z2 y)*(Z1 (x i)-Z1 y)=t i:=by
  intro i y hy
  rw [mul_comm]
  exact ht i y hy
 have hB' :=za5 Z2 Z1 Yd Yc hn w p x t hw hW hp hp1 hx ht' B τ lam H hB hlam hlam2 hτ hτ1 hτn hH hdom
 simp only [Ya,totalMass,Zo,add_mul,zh] at hA hB' ⊢
 linear_combination hA+hB'

end WeakPinned.Zi

open Filter
open scoped Topology

end OAI
end

section
namespace OAI

open NumberField
open scoped BigOperators
open MeasureTheory
open scoped Topology
open MeasureTheory
open scoped Topology ENNReal
open MeasureTheory NumberField
open scoped BigOperators
open scoped BigOperators
open MeasureTheory
open Filter
open scoped Topology

namespace WeakPinned
open Filter
open scoped Topology

lemma richPairs_subset_offDiag (P: zd Plane) (s: xR): richPairs P s ⊆ P.offDiag:=by
 intro xy h
 obtain ⟨hP,hh,_⟩ :=zp.mp h
 exact zd.mem_offDiag.mpr ⟨(jF.mp hP).1,(jF.mp hP).2,hh⟩

lemma Q3 (P: zd Plane) (s: xR): (richPairs P s).card<=P.card*(P.card-1):=by
 calc
  _<=P.offDiag.card:=z0 (richPairs_subset_offDiag P s)
  _=_:=by rw [w7,Nat.mul_sub_one]

lemma pairFraction_nonneg (P: zd Plane) (s: xR): 0<=pairFraction P s:=by
 by_cases hn: 1<=P.card
 · exact div_nonneg (z8 _) (mul_nonneg (z8 _) (sub_nonneg.mpr (by exact_mod_cast hn)))
 · have hz: P.card=0:=by omega
   simp [pairFraction,hz]

lemma zdf (P: zd Plane) (s: xR): pairFraction P s<=1:=by
 by_cases hn: 2<=P.card
 · have hd: 0<(P.card: xR)*((P.card: xR)-1):=by
    have: (2:xR)<=P.card:=by exact_mod_cast hn
    nlinarith
   rw [pairFraction,div_le_one hd]
   have hh:=Q3 P s
   have h1: 1<=P.card:=by omega
   exact_mod_cast (show (richPairs P s).card<=P.card*(P.card-1) from hh)
 · have hc: P.card=0∨P.card=1:=by omega
   rcases hc with hc | hc<;>simp [pairFraction,hc]

lemma zbG (n: ℕ) (s: xR):
  ({a: xR | ∃ P: zd Plane,P.card=n∧a=pairFraction P s}).Nonempty:=by
 obtain ⟨P,hP⟩ :=qM (α:=Plane) n
 exact ⟨_,P,hP,rfl⟩

lemma fraction_values_bddAbove (n: ℕ) (s: xR):
  WC {a: xR | ∃ P: zd Plane,P.card=n∧a=pairFraction P s} :=by
 refine ⟨1,?_⟩
 rintro a ⟨P,_,rfl⟩
 exact zdf P s

lemma fraction_le_F (P: zd Plane) (s: xR) (hn: 2<=P.card): pairFraction P s<=F P.card s:=by
 rw [F,if_pos hn]
 exact le_csSup (fraction_values_bddAbove _ _) ⟨P,rfl,rfl⟩

lemma zfT (n: ℕ) (s: xR): 0<=F n s:=by
 by_cases hn: 2<=n
 · obtain ⟨P,hP⟩ :=qM (α:=Plane) n
   rw [← hP] at hn ⊢
   exact (pairFraction_nonneg P s).trans (fraction_le_F P s hn)
 · simp [F,hn]

lemma F_le_one (n: ℕ) (s: xR): F n s<=1:=by
 unfold F
 split_ifs
 · exact csSup_le (zbG _ _) (by rintro a ⟨P,_,rfl⟩; exact zdf P s)
 · norm_num

lemma zfp (n: ℕ) (hn: 2<=n) (s: xR):
   ∃ P: zd Plane,P.card=n∧F n s=pairFraction P s:=by
 classical
 let A: zd ℕ:=(wR (n*(n-1)+1)).filter (fun k=> ∃ P: zd Plane,P.card=n∧(richPairs P s).card=k)
 obtain ⟨P,hP⟩ :=qM (α:=Plane) n
 have hA: (richPairs P s).card ∈ A:=by
   simp only [A,zp,Wy]
   refine ⟨?_,P,hP,rfl⟩
   have hh:=Q3 P s
   rw [hP] at hh
   omega
 obtain ⟨k,hk,hmax⟩ :=qo A id ⟨_,hA⟩
 obtain ⟨Q,hQ,hkQ⟩ :=(zp.mp hk).2
 refine ⟨Q,hQ,jM ?_ ?_⟩
 · rw [F,if_pos hn]
   apply csSup_le (zbG _ _)
   rintro a ⟨R,hR,rfl⟩
   have hm: (richPairs R s).card ∈ A:=by
    simp only [A,zp,Wy]
    refine ⟨?_,R,hR,rfl⟩
    have hh:=Q3 R s
    rw [hR] at hh
    omega
   have hh:=hmax _ hm
   change (richPairs R s).card<=k at hh
   simp only [pairFraction,hR,hQ]
   exact zS (by exact_mod_cast (hkQ ▸ hh)) (by
    have: (2:xR)<=n:=by exact_mod_cast hn
    nlinarith)
 · rw [← hQ]
   exact fraction_le_F Q s (hQ ▸ hn)

lemma k_lt_card {P: zd Plane} {x y: Plane} (hx: x ∈ P): k P x y<P.card:=by
 calc
  _<=(P.erase x).card:=z0 (wZ _ _)
  _<P.card:=zd.card_erase_lt_of_mem hx

lemma richPairs_antitone {P: zd Plane} (hn: 1<=P.card) {s t: xR} (hst: s<=t):
  richPairs P t ⊆ richPairs P s:=by
 intro xy h
 obtain ⟨hP,hne,hk⟩ :=zp.mp h
 apply zp.mpr
 refine ⟨hP,hne,?_⟩
 exact (z7 (by exact_mod_cast hn) hst).trans hk

lemma fraction_antitone {P: zd Plane} (hn: 2<=P.card): Antitone (pairFraction P):=by
 intro s t hst
 unfold pairFraction
 apply zS
 · exact_mod_cast z0 (richPairs_antitone (by omega) hst)
 · have: (2:xR)<=P.card:=by exact_mod_cast hn
   nlinarith

lemma F_antitone (n: ℕ): Antitone (F n):=by
 intro s t hst
 by_cases hn: 2<=n
 · obtain ⟨P,hP,hF⟩ :=zfp n hn t
   rw [hF]
   have hPn: 2<=P.card:=hP ▸ hn
   calc
    _<=pairFraction P s:=fraction_antitone hPn hst
    _<=F n s:=by simpa [hP] using fraction_le_F P s hPn
 · simp [F,hn]

lemma F_eq_zero_of_one_le (n: ℕ) {s: xR} (hs: 1<=s): F n s=0:=by
 by_cases hn: 2<=n
 · obtain ⟨P,hP,hF⟩ :=zfp n hn s
   have hz: richPairs P s=∅ :=by
    apply zd.eq_empty_iff_forall_notMem.mpr
    intro xy hh
    obtain ⟨hxy,_,hk⟩ :=zp.mp hh
    have hlt:=k_lt_card (x:=xy.1) (y:=xy.2) (jF.mp hxy).1
    have h1: (1:xR)<=P.card:=by rw [hP]; exact_mod_cast (show 1<=n by omega)
    have hr:=z7 h1 hs
    rw [Jv] at hr
    have hlt' : (k P xy.1 xy.2: xR)<P.card:=by exact_mod_cast hlt
    linarith
   rw [hF,pairFraction,hz]
   simp
 · simp [F,hn]

end WeakPinned

end OAI
end

section
namespace OAI

universe u1 u2 u3 u4 u5 u6

open NumberField
open scoped BigOperators
open MeasureTheory
open scoped Topology
open MeasureTheory
open scoped Topology ENNReal
open MeasureTheory NumberField
open scoped BigOperators
open scoped BigOperators
open MeasureTheory
open Filter
open scoped Topology

open scoped BigOperators
namespace WeakPinned.Core
variable {V: Type u1} {I: Type u2} [zk V] [zk I] [zi V]

structure YF (V: Type u3) (I: Type u4) [zi V] where
 source: I → V
 targets: I → zd V
 no_loop: ∀ e,source e ∉ targets e
 disjoint: ∀ e f,e≠f → source e=source f → Disjoint (targets e) (targets f)

namespace YF
variable (G: YF V I)

def size (C: zd V) (e: I): ℕ:=(G.targets e ∩ C).card

def ZJ (K: xR) (C: zd V) (e: I): xR:=
 if G.source e ∈ C then max ((G.size C e: xR)-K) 0 else 0

def score (K: xR) (C: zd V): xR:= ∑ e,G.ZJ K C e

def WK (K: xR) (C: zd V) (e: I): Prop:=
 G.source e ∈ C∧K<(G.size C e: xR)

instance (K: xR) (C: zd V) (e: I): Decidable (G.WK K C e):=Jb _

def edge (K: xR) (C: zd V) (x y: V): Prop:=
 ∃ e,G.WK K C e∧G.source e=x∧y ∈ G.targets e ∩ C

instance (K: xR) (C: zd V) (x y: V): Decidable (G.edge K C x y):=Jb _

def degree (K: xR) (C: zd V) (v: V): xR:=
 (zb.filter (G.edge K C v)).card+(zb.filter (fun x=>G.edge K C x v)).card

def zbX (K: xR) (C: zd V) (v: V) (e: I): xR:=
 if G.WK K C e then
  (if G.source e=v then (G.size C e: xR) else 0)+
  (if v ∈ G.targets e ∩ C then 1 else 0)
 else 0

omit [zk V] [zk I] in
lemma size_erase (C: zd V) (v: V) (e: I):
   G.size (C.erase v) e=G.size C e - if v ∈ G.targets e ∩ C then 1 else 0:=by
 have he: G.targets e ∩ C.erase v=(G.targets e ∩ C).erase v:=by
   ext z
   simp only [zO,jL]
   tauto
 change (G.targets e ∩ C.erase v).card=_
 rw [he]
 by_cases hv: v ∈ G.targets e ∩ C
 · simp [size,hv,jy hv]
 · simp [size,hv]

omit [zk V] [zk I] in
lemma contribution_nonneg (K: xR) (C: zd V) (e: I): 0<=G.ZJ K C e:=by
 unfold ZJ
 split_ifs<;>positivity

omit [zk V] [zk I] in
lemma contribution_erase_loss (K: xR) (hK: 0<=K) (C: zd V) (v: V) (e: I):
   G.ZJ K C e-G.ZJ K (C.erase v) e<=G.zbX K C v e:=by
 by_cases ha: G.WK K C e
 · obtain ⟨hs,hk⟩ :=ha
   rw [zbX,if_pos ⟨hs,hk⟩]
   by_cases hv: G.source e=v
   · have hno: v ∉ G.targets e ∩ C:=by
       intro hh
       exact G.no_loop e (hv ▸ (zO.mp hh).1)
     have he1: G.ZJ K C e=(G.size C e: xR)-K:=by
       simp [ZJ,hs,Jk (le_of_lt (sub_pos.mpr hk))]
     have he0: G.ZJ K (C.erase v) e=0:=by simp [ZJ,hv]
     rw [he1,he0,if_pos hv,if_neg hno]
     linarith
   · have hse: G.source e ∈ C.erase v:=jL.mpr ⟨hv,hs⟩
     simp only [ZJ,if_pos hs,if_pos hse,if_neg hv,zero_add,
       Jk (le_of_lt (sub_pos.mpr hk))]
     by_cases hm: v ∈ G.targets e ∩ C
     · rw [if_pos hm,G.size_erase,if_pos hm]
       have hpos: 1<=G.size C e:=qp.mpr ⟨v,hm⟩
       rw [Ju hpos]
       have hh:=Jn ((G.size C e: xR)-1-K) 0
       norm_num only [qe]
       linarith
     · rw [if_neg hm,G.size_erase,if_neg hm,Nat.sub_zero,Jk (le_of_lt (sub_pos.mpr hk))]
       simp
 · have hz: G.ZJ K C e=0:=by
     unfold ZJ
     by_cases hs: G.source e ∈ C
     · rw [if_pos hs,Jr]
       exact sub_nonpos.mpr (jR (fun hk=>ha ⟨hs,hk⟩))
     · rw [if_neg hs]
   rw [hz,zbX,if_neg ha,zero_sub]
   exact neg_nonpos.mpr (G.contribution_nonneg K _ e)

omit [zk V] [zk I] in
lemma edge_no_loop (K: xR) (C: zd V) (v: V): ¬G.edge K C v v:=by
 rintro ⟨e,_,he,hv⟩
 exact G.no_loop e (he ▸ (zO.mp hv).1)

omit [zk V] [zk I] in
lemma zfE (_K: xR) (_C: zd V) (x y: V) {e f: I}
  (he: G.source e=x) (hf: G.source f=x) (hye: y ∈ G.targets e) (hyf: y ∈ G.targets f): e=f:=by
 by_contra hn
 exact jw.mp (G.disjoint e f hn (he.trans hf.symm)) hye hyf

lemma sum_fiberDegree (K: xR) (C: zd V) (v: V):
  (∑ e,G.zbX K C v e)=G.degree K C v:=by
 classical
 have hout (e: I): (if G.WK K C e then (if G.source e=v then (G.size C e: xR) else 0) else 0)=
    ∑ y: V,if G.WK K C e∧G.source e=v∧y ∈ G.targets e ∩ C then (1:xR) else 0:=by
  by_cases ha: G.WK K C e<;>by_cases hs: G.source e=v<;>
    simp [ha,hs,size]
  congr 1
  ext y
  simp
 have hin (e: I): (if G.WK K C e then (if v ∈ G.targets e ∩ C then (1:xR) else 0) else 0)=
    ∑ x: V,if G.WK K C e∧G.source e=x∧v ∈ G.targets e ∩ C then (1:xR) else 0:=by
  by_cases ha: G.WK K C e<;>by_cases hv: v ∈ G.targets e ∩ C<;>simp [ha,hv]
 have hone (x y: V): (∑ e,if G.WK K C e∧G.source e=x∧y ∈ G.targets e ∩ C then (1:xR) else 0)=
    if G.edge K C x y then 1 else 0:=by
  by_cases hh: G.edge K C x y
  · obtain ⟨e,he,hs,hy⟩ :=hh
    rw [if_pos ⟨e,he,hs,hy⟩]
    rw [J6 e]
    · simp [he,hs,hy]
    · intro f _ hfe
      rw [if_neg]
      rintro ⟨_,hfs,hfy⟩
      exact hfe (G.zfE K C x y hfs hs (zO.mp hfy).1 (zO.mp hy).1)
    · simp
  · have hn: ∀ e,¬(G.WK K C e∧G.source e=x∧y ∈ G.targets e ∩ C):=
      fun e he=>hh ⟨e,he⟩
    simp only [if_neg (hn _),jd,if_neg hh]
 have hs (e: I): G.zbX K C v e=
    (if G.WK K C e then (if G.source e=v then (G.size C e: xR) else 0) else 0)+
    (if G.WK K C e then (if v ∈ G.targets e ∩ C then (1:xR) else 0) else 0):=by
  unfold zbX
  split_ifs<;>ring
 simp_rw [hs,hout,hin]
 rw [zh,zA,zA (s:=zb) (t:=zb) (f:=fun e x=>if G.WK K C e∧G.source e=x∧v ∈ G.targets e ∩ C then (1:xR) else 0)]
 simp only [hone,degree,← ja,z4,ju,mul_one]

lemma score_erase_loss (K: xR) (hK: 0<=K) (C: zd V) (v: V):
  G.score K C-G.score K (C.erase v)<=G.degree K C v:=by
 rw [score,score,← zy,← G.sum_fiberDegree K C v]
 exact zf (fun e _=>G.contribution_erase_loss K hK C v e)

def penalty (a: xR) (C: zd V): xR:=a*(C.card: xR)*((C.card: xR)-1)

def zan (K a: xR) (C: zd V): xR:=G.score K C-penalty a C

theorem exists_core (K a U: xR) (hK: 0<=K) (m0: ℕ) (hm: m0<za V)
  (hboundary: ∀ C: zd V,C.card=m0 → G.score K C<=U*(m0: xR)*((m0: xR)-1))
  (hgap: (U-a)*(m0: xR)*((m0: xR)-1)<G.zan K a zb):
  ∃ C: zd V,m0<C.card∧G.zan K a zb<=G.zan K a C∧
   ∀ v ∈ C,2*a*((C.card: xR)-1)<=G.degree K C v:=by
 classical
 let S: zd (zd V):=zb.filter (fun C=>m0<=C.card)
 have hu: (zb: zd V) ∈ S:=by simp [S,le_of_lt hm]
 obtain ⟨C,hC,hmax⟩ :=qo S (G.zan K a) ⟨_,hu⟩
 have hmc: m0<=C.card:=(zp.mp hC).2
 have hge:=hmax _ hu
 have hlt: m0<C.card:=by
  by_contra hh
  have he: C.card=m0:=jM (jR hh) hmc
  have hb:=hboundary C he
  unfold zan penalty at hge hgap
  rw [he] at hge
  nlinarith
 refine ⟨C,hlt,hge,?_⟩
 intro v hv
 have hce: C.erase v ∈ S:=by
  simp only [S,zp,zJ,true_and,jy hv]
  omega
 have hh:=hmax _ hce
 have hl:=G.score_erase_loss K hK C v
 have hn: 1<=C.card:=qp.mpr ⟨v,hv⟩
 unfold zan penalty at hh
 rw [jy hv,Ju hn] at hh
 norm_num at hh
 nlinarith

end YF
end WeakPinned.Core

namespace WeakPinned.Core.YF
open scoped BigOperators
variable {V: Type u5} {I: Type u6} [zk V] [zk I] [zi V]
variable (G: YF V I)

def edgeSet (K: xR) (C: zd V): zd (V × V):=
 zb.filter (fun xy=>G.edge K C xy.1 xy.2)

omit [zk V] in
lemma ze2 (K: xR) (C: zd V) (x y: V):
   (∑ e,if G.WK K C e∧G.source e=x∧y ∈ G.targets e ∩ C then (1:xR) else 0)=
     if G.edge K C x y then 1 else 0:=by
 classical
 by_cases hh: G.edge K C x y
 · obtain ⟨e,he,hs,hy⟩ :=hh
   rw [if_pos ⟨e,he,hs,hy⟩,J6 e]
   · simp [he,hs,hy]
   · intro f _ hfe
     rw [if_neg]
     rintro ⟨_,hfs,hfy⟩
     exact hfe (G.zfE K C x y hfs hs (zO.mp hfy).1 (zO.mp hy).1)
   · simp
 · have hn: ∀ e,¬(G.WK K C e∧G.source e=x∧y ∈ G.targets e ∩ C):=
     fun e he=>hh ⟨e,he⟩
   simp only [if_neg (hn _),jd,if_neg hh]

lemma zds (K: xR) (C: zd V):
  ((G.edgeSet K C).card: xR)=∑ e,if G.WK K C e then (G.size C e: xR) else 0:=by
 classical
 have he (e: I): (∑ xy: V × V,if G.WK K C e∧G.source e=xy.1∧xy.2 ∈ G.targets e ∩ C then (1:xR) else 0)=
    if G.WK K C e then (G.size C e: xR) else 0:=by
  by_cases ha: G.WK K C e
  · simp only [ha,true_and,z6]
    rw [J6 (G.source e)]
    · simp only [true_and]
      rw [← ja]
      simp only [z4,ju,mul_one]
      change ((zb.filter (fun y=>y ∈ G.targets e ∩ C)).card: xR)=(G.size C e: xR)
      simp only [size,zO]
      congr 2
      ext y
      simp
    · intro x _ hx
      simp [qQ hx]
    · simp
  · simp [ha]
 change ((zb.filter (fun xy: V × V=>G.edge K C xy.1 xy.2)).card: xR)=_
 rw [← Wz]
 simp_rw [← G.ze2 K C]
 rw [zA]
 exact ze rfl (fun e _=>he e)

omit [zk V] [zk I] in
lemma contribution_formula (K: xR) (C: zd V) (e: I):
   G.ZJ K C e=if G.WK K C e then (G.size C e: xR)-K else 0:=by
 unfold ZJ WK
 by_cases hs: G.source e ∈ C
 · by_cases hk: K<(G.size C e: xR)
   · simp [hs,hk,Jk (le_of_lt (sub_pos.mpr hk))]
   · simp [hs,hk,Jr (sub_nonpos.mpr (jR hk))]
 · simp [hs]

lemma zeo (K: xR) (hK: 0<=K) (C: zd V):
  G.score K C<=(G.edgeSet K C).card:=by
 rw [score,G.zds]
 apply zf
 intro e _
 rw [G.contribution_formula]
 split_ifs<;>linarith

lemma score_univ_lower (K: xR):
  (∑ e,(G.targets e).card: xR)-K*(za I: xR)<=G.score K zb:=by
 have hh: ∀ e,(G.targets e).card-K<=G.ZJ K zb e:=by
  intro e
  simp [ZJ,size]
 have hs:=zf (s:=zb) (fun e _=>hh e)
 simpa [zy,score,mul_comm] using hs

lemma zbm (K: xR) (h: ∀ e,K<((G.targets e).card: xR)):
  (∑ e,((G.targets e).card: xR))=(G.edgeSet K zb).card:=by
 rw [G.zds]
 apply ze rfl
 intro e _
 have ha: G.WK K zb e:=by simp [WK,size,h e]
 simp [ha,size]

lemma number_fibers (L K: xR) (hKL: K<L)
  (hL: ∀ e,L<=((G.targets e).card: xR)):
  (za I: xR)*L<=(G.edgeSet K zb).card:=by
 rw [← G.zbm K (fun e=>hKL.trans_le (hL e))]
 simpa using zf (s:=zb) (fun e _=>hL e)

end WeakPinned.Core.YF

namespace WeakPinned
open WeakPinned.Core

def WP (P: zd Plane) (s: xR): zd (Plane × xR):=
 (richPairs P s).image (fun xy=>(xy.1,dist xy.2 xy.1))

lemma index_source_mem (P: zd Plane) (s: xR) (e: WP P s): e.val.1 ∈ P:=by
 obtain ⟨xy,hxy,he⟩ :=zL.mp e.property
 obtain ⟨hP,_,_⟩ :=zp.mp hxy
 rw [← he]
 exact (jF.mp hP).1

lemma zao (P: zd Plane) (s: xR) (e: WP P s): 0<e.val.2:=by
 obtain ⟨xy,hxy,he⟩ :=zL.mp e.property
 obtain ⟨_,hne,_⟩ :=zp.mp hxy
 rw [← he]
 exact dist_pos.mpr hne.symm

def Yg (P: zd Plane) (s: xR): Core.YF P (WP P s) where
 source e:=⟨e.val.1,index_source_mem P s e⟩
 targets e:=zb.filter (fun y: P=>dist y.val e.val.1=e.val.2)
 no_loop e:=by
  simp only [zp,zJ,true_and,dist_self]
  exact (zao P s e).ne
 disjoint e f hef hsrc:=by
  apply jw.mpr
  intro y hye hyf
  have hs: e.val.1=f.val.1:=congrArg js hsrc
  have he:=(zp.mp hye).2
  have hf:=(zp.mp hyf).2
  apply hef
  apply qd
  apply ww hs
  rw [← he,← hf,hs]

lemma Zm (P: zd Plane) (s: xR) (e: WP P s) (y: P):
  y ∈ (Yg P s).targets e ↔ dist y.val e.val.1=e.val.2:=by
 simp [Yg]

lemma zaU (P: zd Plane) (s: xR) (e: WP P s):
  (P.card: xR)^s<=((Yg P s).targets e).card:=by
 obtain ⟨xy,hxy,he⟩ :=zL.mp e.property
 obtain ⟨hP,hne,hk⟩ :=zp.mp hxy
 have hsrc: e.val.1=xy.1:=(congrArg j0 he).symm
 have hrad: e.val.2=dist xy.2 xy.1:=(congrArg JC he).symm
 have hi: zg (fun y: P=>y.val):=jj
 have heq: ((Yg P s).targets e).image (fun y: P=>y.val)=distanceFiber P xy.1 xy.2:=by
  ext y
  simp only [zL,distanceFiber,zp,jL]
  constructor
  · rintro ⟨z,hz,rfl⟩
    have hz' :=(Zm P s e z).mp hz
    rw [hsrc,hrad] at hz'
    refine ⟨⟨?_,z.property⟩,hz'⟩
    intro hh
    rw [hh,dist_self] at hz'
    exact (dist_pos.mpr hne.symm).ne hz'
  · rintro ⟨⟨_,hy⟩,hd⟩
    refine ⟨⟨y,hy⟩,?_,rfl⟩
    apply (Zm _ _ _ _).mpr
    simpa [hsrc,hrad] using hd
 have hc: ((Yg P s).targets e).card=k P xy.1 xy.2:=by
  rw [← zP _ hi,heq]
  rfl
 rw [hc]
 exact hk

def WU (P: zd Plane) (C: zd P): zd Plane:=C.image js

lemma WV (P: zd Plane) (C: zd P): (WU P C).card=C.card:=
 zP _ jj

lemma zbn (P: zd Plane) (s: xR) (C: zd P)
   (e: WP P s) (y: P) (hy: y ∈ (Yg P s).targets e):
   (((Yg P s).targets e ∩ C).image js) ⊆
    distanceFiber (WU P C) e.val.1 y.val:=by
 intro z hz
 obtain ⟨w,hw,he⟩ :=zL.mp hz
 subst z
 obtain ⟨hzt,hzC⟩ :=zO.mp hw
 apply zp.mpr
 refine ⟨jL.mpr ⟨?_,zL.mpr ⟨w,hzC,rfl⟩⟩,?_⟩
 · intro hh
   have hd:=(Zm P s e w).mp hzt
   rw [hh,dist_self] at hd
   exact (zao P s e).ne hd
 · rw [(Zm _ _ _ _).mp hzt,(Zm _ _ _ _).mp hy]

lemma core_edge_rich (P: zd Plane) (s K r: xR) (C: zd P)
   (hK: (C.card: xR)^r<=K) (x y: P)
   (hxy: (Yg P s).edge K C x y):
   (x.val,y.val) ∈ richPairs (WU P C) r:=by
 obtain ⟨e,⟨hs,hsize⟩,hsrc,hy⟩ :=hxy
 have hxC: x ∈ C:=hsrc ▸ hs
 have hyC:=(zO.mp hy).2
 have hyT:=(zO.mp hy).1
 have hne: x≠y:=by
   intro hh
   exact (Yg P s).no_loop e (hsrc ▸ hh ▸ hyT)
 have hsrc' : e.val.1=x.val:=congrArg js hsrc
 apply zp.mpr
 refine ⟨jF.mpr ⟨zL.mpr ⟨x,hxC,rfl⟩,
   zL.mpr ⟨y,hyC,rfl⟩⟩,?_,?_⟩
 · exact fun hh=>hne (qd hh)
 · rw [WV]
   have hc:=z0 (zbn P s C e y hyT)
   rw [zP _ jj,hsrc'] at hc
   have hc' : ((Yg P s).size C e: xR)<=k (WU P C) x.val y.val:=by
    exact_mod_cast hc
   exact hK.trans ((le_of_lt hsize).trans hc')

end WeakPinned

namespace WeakPinned
open scoped BigOperators

lemma zaB (P: zd Plane):
   zg (fun xy: P × P=>(xy.1.val,xy.2.val)):=by
 intro x y h
 apply ww<;>apply qd
 · exact congrArg j0 h
 · exact congrArg JC h

lemma ze3 (P: zd Plane) (s K r: xR) (C: zd P)
  (hK: (C.card: xR)^r<=K):
  ((Yg P s).edgeSet K C).card<=(richPairs (WU P C) r).card:=by
 rw [← zP _ (zaB P)]
 apply z0
 intro z hz
 obtain ⟨xy,he,hval⟩ :=zL.mp hz
 subst z
 exact core_edge_rich P s K r C hK xy.1 xy.2 (zp.mp he).2

lemma core_score_bound (P: zd Plane) (s K r: xR) (C: zd P)
  (hK0: 0<=K) (hK: (C.card: xR)^r<=K) (hn: 2<=C.card):
  (Yg P s).score K C<=F C.card r*(C.card: xR)*((C.card: xR)-1):=by
 have hQ:=fraction_le_F (WU P C) r (by simpa [WV] using hn)
 have hpos: 0<(C.card: xR)*((C.card: xR)-1):=by
  have hh: (2:xR)<=C.card:=by exact_mod_cast hn
  nlinarith
 rw [pairFraction,WV,ji hpos] at hQ
 calc
  _<=(((Yg P s).edgeSet K C).card: xR):=(Yg P s).zeo K hK0 C
  _<=((richPairs (WU P C) r).card: xR):=by exact_mod_cast ze3 P s K r C hK
  _<=_:=by simpa only [mul_assoc] using hQ

lemma initial_edge_image (P: zd Plane) (s K: xR) (hK: K<(P.card: xR)^s):
   ((Yg P s).edgeSet K zb).image (fun xy: P × P=>(xy.1.val,xy.2.val))=
     richPairs P s:=by
 ext xy
 constructor
 · intro h
   obtain ⟨⟨x,y⟩,hxy,rfl⟩ :=zL.mp h
   obtain ⟨e,_,hsrc,hy⟩ :=(zp.mp hxy).2
   have hyT:=(zO.mp hy).1
   have hsrc' : e.val.1=x.val:=congrArg js hsrc
   have hr: dist y.val e.val.1=e.val.2:=(Zm P s e y).mp hyT
   have hne: x.val≠y.val:=by
     intro hh
     rw [hsrc',hh,dist_self] at hr
     exact (zao P s e).ne hr
   apply zp.mpr
   refine ⟨jF.mpr ⟨x.property,y.property⟩,hne,?_⟩
   have hc:=zaU P s e
   have heq: ((Yg P s).targets e).image js=distanceFiber P x.val y.val:=by
     ext z
     constructor
     · intro hz
       obtain ⟨w,hw,rfl⟩ :=zL.mp hz
       have hd:=(Zm P s e w).mp hw
       rw [hsrc'] at hd hr
       apply zp.mpr
       refine ⟨jL.mpr ⟨?_,w.property⟩,hd.trans hr.symm⟩
       intro hh
       rw [hh,dist_self] at hd
       exact (zao P s e).ne hd
     · intro hz
       obtain ⟨hz,hd⟩ :=zp.mp hz
       have hzP:=(jL.mp hz).2
       refine zL.mpr ⟨⟨z,hzP⟩,?_,rfl⟩
       apply (Zm P s e _).mpr
       simpa [hsrc'] using hd.trans (by simpa [hsrc'] using hr)
   have hcard: ((Yg P s).targets e).card=k P x.val y.val:=by
     rw [← zP _ jj,heq]
     rfl
   simpa only [hcard] using hc
 · intro hxy
   obtain ⟨hP,hne,hk⟩ :=zp.mp hxy
   obtain ⟨hx,hy⟩ :=jF.mp hP
   let x: P:=⟨xy.1,hx⟩
   let y: P:=⟨xy.2,hy⟩
   let e: WP P s:=⟨(xy.1,dist xy.2 xy.1),zL.mpr ⟨xy,hxy,rfl⟩⟩
   refine zL.mpr ⟨(x,y),zp.mpr ⟨zJ _,?_⟩,rfl⟩
   refine ⟨e,⟨zJ _,?_⟩,rfl,zO.mpr ⟨?_,zJ _⟩⟩
   · simpa only [Core.YF.size,zd.inter_univ] using hK.trans_le (zaU P s e)
   · exact (Zm P s e y).mpr rfl

lemma zdZ (P: zd Plane) (s K: xR) (hK: K<(P.card: xR)^s):
  ((Yg P s).edgeSet K zb).card=(richPairs P s).card:=by
 rw [← zP _ (zaB P),initial_edge_image P s K hK]

lemma initial_score_lower (P: zd Plane) (s K: xR) (hK: K<(P.card: xR)^s):
  (richPairs P s).card-K*(za (WP P s): xR)<=
   (Yg P s).score K zb:=by
 have hh:=(Yg P s).score_univ_lower K
 rw [(Yg P s).zbm K (fun e=>hK.trans_le (zaU P s e)),
  zdZ P s K hK] at hh
 exact hh

lemma index_card_bound (P: zd Plane) (s K: xR) (hK: K<(P.card: xR)^s):
  (za (WP P s): xR)*(P.card: xR)^s<=(richPairs P s).card:=by
 have hh:=(Yg P s).number_fibers ((P.card: xR)^s) K hK (zaU P s)
 simpa only [zdZ P s K hK] using hh

end WeakPinned

namespace WeakPinned
open scoped BigOperators

lemma initial_score_rate (P: zd Plane) (s K ρ: xR)
  (hρ: 0<=ρ) (hK: K<(P.card: xR)^s) (hKL: K<=ρ*(P.card: xR)^s):
  (richPairs P s).card-ρ*((P.card: xR)*((P.card: xR)-1))<=
    (Yg P s).score K zb:=by
 have hf:=index_card_bound P s K hK
 have hc: ((richPairs P s).card: xR)<=(P.card: xR)*((P.card: xR)-1):=by
  by_cases hn: 1<=P.card
  · have hh:=Q3 P s
    have hc' : ((richPairs P s).card: xR)<=(P.card*(P.card-1): ℕ):=by exact_mod_cast hh
    simpa only [Nat.cast_mul,Ju hn,qe] using hc'
  · have hz: P.card=0:=by omega
    have hzero: (richPairs P s).card=0:=by
     have hh:=Q3 P s
     rw [hz] at hh
     simpa using hh
    simp [hz,hzero]
 have hi0: 0<=(za (WP P s): xR):=z8 _
 have h1:=zs hKL hi0
 have h2:=zc hf hρ
 have h3:=zc hc hρ
 have h4:=initial_score_lower P s K hK
 nlinarith

theorem finite_extremal_core (P: zd Plane) (s r K θ η: xR) (m0: ℕ)
  (hn: 2<=P.card) (hm0: 2<=m0) (hm: m0<P.card)
  (hη: 0<η) (hK0: 0<=K) (hK: K<(P.card: xR)^s)
  (hloss: K<=(η/8)*(P.card: xR)^s)
  (hinit: θ-η/8<=pairFraction P s)
  (hboundary: (m0: xR)*((m0: xR)-1)<=(P.card: xR)*((P.card: xR)-1)/2)
  (hthreshold: ∀ m: ℕ,m0<=m → m<=P.card → (m: xR)^r<=K)
  (hext: ∀ m: ℕ,m0<=m → m<=P.card → F m r<=θ+η/8):
  ∃ C: zd P,m0<C.card∧
   (θ-η)*(C.card: xR)*((C.card: xR)-1)<=((Yg P s).edgeSet K C).card∧
   (((Yg P s).edgeSet K C).card: xR)<=(θ+η/8)*(C.card: xR)*((C.card: xR)-1)∧
   (∀ x ∈ C,2*(θ-η)*((C.card: xR)-1)<=(Yg P s).degree K C x):=by
 let G:=Yg P s
 let A: xR:=(P.card: xR)*((P.card: xR)-1)
 have hA: 0<A:=by
  have hh: (2:xR)<=P.card:=by exact_mod_cast hn
  dsimp [A]
  nlinarith
 have hinit' : (θ-η/8)*A<=(richPairs P s).card:=by
  simpa only [pairFraction,A,jE hA] using hinit
 have hscore:=initial_score_rate P s K (η/8) (by positivity) hK hloss
 have hscore' : (θ-η/4)*A<=G.score K zb:=by
  change (richPairs P s).card-η/8*A<=G.score K zb at hscore
  nlinarith
 have hobj: 3*η/4*A<=G.zan K (θ-η) zb:=by
  simp only [Core.YF.zan,Core.YF.penalty,zN,wI]
  unfold A at hscore' ⊢
  nlinarith
 obtain ⟨C,hC,hge,hdeg⟩ :=G.exists_core K (θ-η) (θ+η/8) hK0 m0
  (by simpa using hm) (fun C hCm=>by
   have hc:=core_score_bound P s K r C hK0 (hCm ▸ hthreshold m0 le_rfl (le_of_lt hm)) (by omega)
   rw [hCm] at hc
   have hmR: (1:xR)<=m0:=by exact_mod_cast (show 1<=m0 by omega)
   have he:=zs (hext m0 le_rfl (le_of_lt hm))
    (mul_nonneg (z8 m0) (sub_nonneg.mpr hmR))
   dsimp [G]
   nlinarith) (by
   have hh:=zc hboundary (show 0<=9*η/8 by positivity)
   change _<G.zan K (θ-η) zb
   unfold A at hobj
   have hηA:=mul_pos hη hA
   unfold A at hηA
   nlinarith)
 have hCn: C.card<=P.card:=by simpa using jf C
 have hCm: m0<=C.card:=le_of_lt hC
 have hC1: (1:xR)<=C.card:=by exact_mod_cast (show 1<=C.card by omega)
 have hprod: 0<=(C.card: xR)*((C.card: xR)-1):=mul_nonneg (z8 _) (sub_nonneg.mpr hC1)
 have hscore0: (θ-η)*(C.card: xR)*((C.card: xR)-1)<=G.score K C:=by
  have hh: 0<=G.zan K (θ-η) zb:=(le_of_lt (by positivity: 0<3*η/4*A)).trans hobj
  unfold Core.YF.zan Core.YF.penalty at hge hh
  linarith
 have hedge:=ze3 P s K r C (hthreshold C.card hCm hCn)
 have hQ:=fraction_le_F (WU P C) r (by simpa [WV] using (show 2<=C.card by omega))
 rw [pairFraction,WV] at hQ
 have hp: 0<(C.card: xR)*((C.card: xR)-1):=by
  have h2: (2:xR)<=C.card:=by exact_mod_cast (show 2<=C.card by omega)
  nlinarith
 rw [ji hp] at hQ
 have he:=zs (hext C.card hCm hCn) hprod
 refine ⟨C,hC,hscore0.trans (G.zeo K hK0 C),?_,hdeg⟩
 have he' : (((Yg P s).edgeSet K C).card: xR)<=(richPairs (WU P C) r).card:=by exact_mod_cast hedge
 nlinarith

end WeakPinned

end OAI
end

section
namespace OAI

universe u1 u2

open NumberField
open scoped BigOperators
open MeasureTheory
open scoped Topology
open MeasureTheory
open scoped Topology ENNReal
open MeasureTheory NumberField
open scoped BigOperators
open scoped BigOperators
open MeasureTheory
open Filter
open scoped Topology
open scoped BigOperators

namespace WeakPinned.Core.YF
open scoped BigOperators
variable {V: Type u1} {I: Type u2} [zk V] [zk I] [zi V]
variable (G: YF V I)

def zch (D: zd V) (Q: I → Prop) [wz Q]: YF V I where
 source:=G.source
 targets e:=if Q e then G.targets e ∩ D else ∅
 no_loop e:=by
  split_ifs
  · exact fun h=>G.no_loop e (zO.mp h).1
  · simp
 disjoint e f hef hs:=by
  apply jw.mpr
  intro y hy hf
  by_cases he: Q e<;>by_cases hh: Q f
  · simp only [he,hh,if_pos] at hy hf
    exact (jw.mp (G.disjoint e f hef hs))
     (zO.mp hy).1 (zO.mp hf).1
  all_goals simp [he,hh] at hy hf

lemma retained_card (D: zd V) (Q: I → Prop) [wz Q]:
  (((G.zch D Q).edgeSet (-1) D).card: xR)=
   ∑ e,if Q e∧G.source e ∈ D then (G.size D e: xR) else 0:=by
 rw [zds]
 apply ze rfl
 intro e _
 have hsize: (G.zch D Q).size D e=if Q e then G.size D e else 0:=by
  by_cases hq: Q e<;>simp [size,zch,hq]
 have ha: (G.zch D Q).WK (-1) D e ↔ G.source e ∈ D:=by
  change (G.source e ∈ D∧(-1:xR)<((G.zch D Q).size D e: xR)) ↔ _
  have hh: (-1:xR)<((G.zch D Q).size D e: xR):=by have hh:=z8 (α:=xR) ((G.zch D Q).size D e); linarith
  simp [hh]
 simp only [ha,hsize]
 by_cases hq: Q e<;>by_cases hs: G.source e ∈ D<;>simp [hq,hs]

end WeakPinned.Core.YF

namespace WeakPinned
open scoped BigOperators

def zaC (P: zd Plane) (s K lam: xR) (C D: zd P)
  (e: WP P s): Prop:=
 (Yg P s).WK K C e∧
  lam*((Yg P s).size C e: xR)<=(Yg P s).size D e

instance (P: zd Plane) (s K lam: xR) (C D: zd P):
 wz (zaC P s K lam C D):=Classical.decPred _

lemma heavySubset_edge_rich (P: zd Plane) (s K lam r: xR) (C D: zd P)
   (hlam: 0<=lam) (hK: (D.card: xR)^r<=lam*K) (x y: P)
   (hxy: ((Yg P s).zch D (zaC P s K lam C D)).edge (-1) D x y):
   (x.val,y.val) ∈ richPairs (WU P D) r:=by
 obtain ⟨e,ha,hsrc,hy⟩ :=hxy
 have hxD: x ∈ D:=hsrc ▸ ha.1
 have hyD:=(zO.mp hy).2
 have hyT:=(zO.mp hy).1
 change y ∈ (if zaC P s K lam C D e then (Yg P s).targets e ∩ D else ∅) at hyT
 split_ifs at hyT with he
 · obtain ⟨hactive,hheavy⟩ :=he
   have hsz: (D.card: xR)^r<=((Yg P s).size D e: xR):=
    hK.trans ((zc (le_of_lt hactive.2) hlam).trans hheavy)
   have hyT' :=(zO.mp hyT).1
   have hsrc' : e.val.1=x.val:=congrArg js hsrc
   have hne: x.val≠y.val:=by
    intro hh
    have hd:=(Zm P s e y).mp hyT'
    rw [hsrc',hh,dist_self] at hd
    exact (zao P s e).ne hd
   apply zp.mpr
   refine ⟨jF.mpr ⟨zL.mpr ⟨x,hxD,rfl⟩,
    zL.mpr ⟨y,hyD,rfl⟩⟩,hne,?_⟩
   rw [WV]
   have hc:=z0 (zbn P s D e y hyT')
   rw [zP _ jj,hsrc'] at hc
   exact hsz.trans (by exact_mod_cast hc)
 · simp at hyT

theorem heavySubset_count (P: zd Plane) (s K lam r: xR) (C D: zd P)
  (hlam: 0<=lam) (hK: (D.card: xR)^r<=lam*K):
  (∑ e,if zaC P s K lam C D e∧(Yg P s).source e ∈ D
   then ((Yg P s).size D e: xR) else 0)<=
   (richPairs (WU P D) r).card:=by
 rw [← (Yg P s).retained_card]
 suffices h: (((Yg P s).zch D (zaC P s K lam C D)).edgeSet (-1) D).card<=
   (richPairs (WU P D) r).card by exact_mod_cast h
 rw [← zP _ (zaB P)]
 apply z0
 intro z hz
 obtain ⟨xy,he,rfl⟩ :=zL.mp hz
 exact heavySubset_edge_rich P s K lam r C D hlam hK xy.1 xy.2 (zp.mp he).2

end WeakPinned

namespace WeakPinned
open Filter
open scoped Topology

def Z1 (s: xR): xR:=limsup (fun n: ℕ=>F n s) zG

lemma F_bdd (s: xR): IsBoundedUnder (· <= ·) zG (fun n: ℕ=>F n s):=
 isBoundedUnder_of_eventually_le (zH (fun n=>F_le_one n s))
lemma F_cobdd (s: xR): IsCoboundedUnder (· <= ·) zG (fun n: ℕ=>F n s):=
 wj zG (fun n=>zfT n s)

lemma zeD (s: xR): 0<=Z1 s:=by
 have hh:=limsup_le_limsup (f:=zG) (u:=fun _: ℕ=>(0:xR)) (v:=fun n=>F n s)
  (zH (fun n=>zfT n s)) (wj zG (fun _=>le_refl (0:xR))) (F_bdd s)
 change 0<=limsup (fun n: ℕ=>F n s) zG
 simpa only [limsup_const] using hh

lemma ze4: Antitone Z1:=by
 intro s t hst
 exact limsup_le_limsup (zH (fun n=>F_antitone n hst)) (F_cobdd t) (F_bdd s)

lemma zbY {s: xR} (hs: 1<=s): Z1 s=0:=by
 simp [Z1,F_eq_zero_of_one_le _ hs]

lemma zbZ {s: xR} (hs: Z1 s=0): zv (fun n: ℕ=>F n s) zG (𝓝 0):=by
 apply Wj.mpr
 constructor
 · intro a ha
   exact zH (fun n=>ha.trans_le (zfT n s))
 · intro a ha
   exact q7 (by change Z1 s<a; simpa [hs] using ha) (F_bdd s)

def YO: xR:=sSup {s: xR | 0<s∧0<Z1 s}

lemma zci: WC {s: xR | 0<s∧0<Z1 s} :=by
 refine ⟨1,?_⟩
 intro s hs
 by_contra hn
 have hz:=zbY (le_of_lt (jo hn))
 linarith [hs.2]

lemma za6 (h: ¬ MainStatement): {s: xR | 0<s∧0<Z1 s}.Nonempty:=by
 by_contra hn
 apply h
 intro s hs
 apply zbZ
 have hnp: ¬0<Z1 s:=fun hp=>hn ⟨s,hs,hp⟩
 exact jM (jR hnp) (zeD s)

lemma zeE (h: ¬ MainStatement): 0<YO:=by
 obtain ⟨s,hs,hθ⟩ :=za6 h
 exact hs.trans_le (le_csSup zci ⟨hs,hθ⟩)

lemma zeO (h: ¬ MainStatement): YO<=1:=
 csSup_le (za6 h) (fun s hs=>by
  by_contra hn
  have hz:=zbY (le_of_lt (jo hn))
  linarith [hs.2])

lemma Theta_pos_below_critical (h: ¬ MainStatement) {s: xR} (hs: s<YO): 0<Z1 s:=by
 obtain ⟨t,ht,hst⟩ :=exists_lt_of_lt_csSup (za6 h) hs
 exact ht.2.trans_le (ze4 (le_of_lt hst))

lemma Theta_zero_above_critical (h: ¬ MainStatement) {s: xR} (hs: YO<s): Z1 s=0:=by
 apply jM _ (zeD s)
 by_contra hn
 have hp: 0<Z1 s:=jo hn
 have hs0:=(zeE h).trans hs
 have hh: s<=YO:=le_csSup zci ⟨hs0,hp⟩
 linarith



theorem extremal_parameters (h: ¬ MainStatement):
   ∃ c s γ: xR,0<c∧c<YO/3∧
    max c ((1-c)*YO)<s∧s<YO∧
    c<γ∧γ<s∧ContinuousAt Z1 s∧0<Z1 s:=by
 let c:=YO/4
 have hp:=zeE h
 have h1:=zeO h
 have hc0: 0<c:=by dsimp [c]; linarith
 have hc3: c<YO/3:=by dsimp [c]; linarith
 have hcm: c<YO:=by dsimp [c]; linarith
 have hm: (1-c)*YO<YO:=by nlinarith
 have hmax: max c ((1-c)*YO)<YO:=max_lt hcm hm
 have hd:=(ze4.countable_not_continuousAt).dense_compl xR
 obtain ⟨s,hs,hr⟩ :=hd.exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.mpr hmax)
 have hcs: c<s:=(Jn _ _).trans_lt hr.1
 refine ⟨c,s,(c+s)/2,hc0,hc3,hr.1,hr.2,?_,?_,?_,Theta_pos_below_critical h hr.2⟩
 · linarith
 · linarith
 · simpa only [Set.mem_compl_iff,JF,not_not] using hs

lemma extremal_subsequence (s: xR):
  ∃ N: ℕ → ℕ,zv N zG zG∧zv (fun i=>F (N i) s) zG (𝓝 (Z1 s)):=by
 obtain ⟨N,hN,hT⟩ :=exists_seq_tendsto_limsup (F_cobdd s) (F_bdd s)
 exact ⟨N,hT,hN⟩

end WeakPinned

namespace WeakPinned
open Filter
open scoped Topology

def ZW (s: xR) (N: ℕ): xR:=(N: xR)^s/zn N

lemma eventual_power_below_cutoff {s r: xR} (hrs: r<s):
  ∀ᶠ N: ℕ in zG,(N: xR)^r<=ZW s N:=by
 have ho:=(isLittleO_log_rpow_atTop (sub_pos.mpr hrs)).bound (show (0:xR)<1 by norm_num)
 have hn: zv (fun N: ℕ=>(N: xR)) zG zG:=jz
 filter_upwards [hn.eventually ho,hn.eventually (Jo 1)] with N hN hp
 have hlog: 0<zn N:=Je hp
 have hpow: 0<=(N: xR)^(s-r):=JO (by linarith) _
 simp only [zF,zW hlog.le,zW hpow,one_mul] at hN
 unfold ZW
 apply (jE hlog).mpr
 calc
  (N: xR)^r*zn N<=(N: xR)^r*(N: xR)^(s-r):=
   zc hN (JO (by linarith) _)
  _=(N: xR)^s:=by rw [← qW (by linarith: (0:xR)<N)]; congr 1; ring

lemma eventual_cutoff_loss (s η: xR) (hη: 0<η):
   ∀ᶠ N: ℕ in zG,0<=ZW s N∧ZW s N<(N: xR)^s∧
    ZW s N<=(η/8)*(N: xR)^s:=by
 have hn: zv (fun N: ℕ=>(N: xR)) zG zG:=jz
 have hl:=JQ.comp hn
 filter_upwards [hl.eventually (Jo (max 1 (8/η))),
   hn.eventually (Jo 1)] with N hlog hN
 have hlog1: 1<zn N:=(Jn _ _).trans_lt hlog
 have hlogη: 8/η<zn N:=(j2 _ _).trans_lt hlog
 have hp: 0<(N: xR)^s:=jx (by linarith) _
 have hi: (1:xR)/zn N<=η/8:=by
   apply (ji (by linarith: 0<zn N)).mpr
   have hh: 8<zn N*η:=(Jl hη).mp hlogη
   nlinarith
 refine ⟨div_nonneg hp.le (by linarith),?_,?_⟩
 · exact (Jl (by linarith: 0<zn N)).mpr (by nlinarith)
 · unfold ZW
   calc
    (N: xR)^s/zn N=(1/zn N)*(N: xR)^s:=by ring
    _<=(η/8)*(N: xR)^s:=zs hi hp.le

lemma zcS {s γ ε: xR} (hγ: γ<s) (hε: 0<ε)
  (hs: ContinuousAt Z1 s):
  ∃ r: xR,γ<r∧r<s∧ ∃ m1: ℕ,∀ m: ℕ,m1<=m → F m r<=Z1 s+ε:=by
 obtain ⟨δ,hδ,hcont⟩ :=Metric.continuousAt_iff.mp hs (ε/2) (by linarith)
 obtain ⟨r,hrlo,hrhi⟩ :=exists_between (show max γ (s-δ)<s by exact max_lt hγ (by linarith))
 have hγr: γ<r:=(Jn _ _).trans_lt hrlo
 have hdist: dist r s<δ:=by
  rw [J1,abs_of_neg (sub_neg.mpr hrhi)]
  have hh:=(j2 γ (s-δ)).trans_lt hrlo
  linarith
 have ht: Z1 r<Z1 s+ε:=by
  have hh:=(abs_lt.mp (show |Z1 r-Z1 s| <ε/2 from by simpa only [J1] using hcont hdist)).2
  linarith
 obtain ⟨m1,hm⟩ :=qR.mp (q7 ht (F_bdd r))
 exact ⟨r,hγr,hrhi,m1,fun m zc9=>(hm m zc9).le⟩

lemma half_boundary (N: ℕ) (hN: 4<=N):
  let m0:=(N+1)/2
  2<=m0∧m0<N∧
   (m0: xR)*((m0: xR)-1)<=(N: xR)*((N: xR)-1)/2:=by
 dsimp
 have hm: 2<=(N+1)/2:=by omega
 have hlt: (N+1)/2<N:=by omega
 refine ⟨hm,hlt,?_⟩
 have h2: 2*((N+1)/2)<=N+1:=by omega
 have h2R: (2:xR)*((N+1)/2: ℕ)<=(N: xR)+1:=by exact_mod_cast h2
 have hNR: (4:xR)<=N:=by exact_mod_cast hN
 have hmR: (2:xR)<=((N+1)/2: ℕ):=by exact_mod_cast hm
 nlinarith

theorem arbitrarily_large_core {s γ: xR} (hγ: 0<γ) (hγs: γ<s)
  (hs: ContinuousAt Z1 s) (η: xR) (hη: 0<η) (M: ℕ):
  ∃ (P: zd Plane) (C: zd P),M<C.card∧
   (P.card+1)/2<C.card∧(C.card: xR)^γ<=ZW s P.card∧
   (Z1 s-η)*(C.card: xR)*((C.card: xR)-1)<=((Yg P s).edgeSet (ZW s P.card) C).card∧
   (((Yg P s).edgeSet (ZW s P.card) C).card: xR)<=
    (Z1 s+η/8)*(C.card: xR)*((C.card: xR)-1)∧
   (∀ x ∈ C,2*(Z1 s-η)*((C.card: xR)-1)<=
    (Yg P s).degree (ZW s P.card) C x):=by
 obtain ⟨r,hγr,hrs,m1,zc9⟩ :=zcS hγs (show 0<η/8 by positivity) hs
 obtain ⟨N,hN,hF⟩ :=extremal_subsequence s
 have hlarge: ∀ᶠ i in zG,4+2*M+2*m1<=N i:=hN.eventually (z1 _)
 have happrox: ∀ᶠ i in zG,Z1 s-η/8<=F (N i) s:=
  (hF.eventually_const_lt (by linarith: Z1 s-η/8<Z1 s)).mono (fun _ h=>h.le)
 obtain ⟨i,hi,hcut,hpow,hinit⟩ :=(hlarge.and ((hN.eventually (eventual_cutoff_loss s η hη)).and
  ((hN.eventually (eventual_power_below_cutoff hrs)).and happrox))).exists
 obtain ⟨P,hP,hPF⟩ :=zfp (N i) (by omega) s
 have hn: 4<=P.card:=by omega
 obtain ⟨hm0,hm,hbd⟩ :=half_boundary P.card hn
 have hm1: m1<=(P.card+1)/2:=by omega
 have hη8:=hcut.2.2
 have hpowP: (P.card: xR)^r<=ZW s P.card:=by simpa [hP] using hpow
 have hthreshold: ∀ m: ℕ,(P.card+1)/2<=m → m<=P.card → (m: xR)^r<=ZW s P.card:=by
  intro m _ hmP
  exact (qD (z8 m) (by exact_mod_cast hmP) (by linarith)).trans hpowP
 obtain ⟨C,hC,hlo,hhi,hdeg⟩ :=finite_extremal_core P s r (ZW s P.card) (Z1 s) η ((P.card+1)/2)
  (by omega) hm0 hm hη (by simpa [hP] using hcut.1) (by simpa [hP] using hcut.2.1)
  (by simpa [hP] using hη8) (by simpa [hPF] using hinit) hbd hthreshold
  (fun m hm _=>zc9 m (hm1.trans hm))
 have hCn: C.card<=P.card:=by simpa using jf C
 have hCpos: (1:xR)<=C.card:=by exact_mod_cast (show 1<=C.card by omega)
 refine ⟨P,C,by omega,hC,?_,hlo,hhi,hdeg⟩
 exact (z7 hCpos hγr.le).trans
  (hthreshold C.card hC.le hCn)

end WeakPinned

namespace WeakPinned
open scoped BigOperators

lemma restricted_size_lt_card (P: zd Plane) (s: xR) (D: zd P)
  (e: WP P s) (hs: (Yg P s).source e ∈ D):
  (Yg P s).size D e<D.card:=by
 have hh: (Yg P s).targets e ∩ D ⊆ D.erase ((Yg P s).source e):=by
  intro y hy
  obtain ⟨hyT,hyD⟩ :=zO.mp hy
  refine jL.mpr ⟨?_,hyD⟩
  intro he
  subst y
  exact (Yg P s).no_loop e hyT
 have hc:=z0 hh
 rw [jy hs] at hc
 have hp:=z9.mpr ⟨_,hs⟩
 change (Yg P s).size D e<=D.card-1 at hc
 omega

lemma heavySubset_zero (P: zd Plane) (s K lam: xR) (C D: zd P)
  (hlam: 0<=lam) (hsmall: (D.card: xR)<=lam*K):
  (∑ e,if zaC P s K lam C D e∧(Yg P s).source e ∈ D
   then ((Yg P s).size D e: xR) else 0)=0:=by
 apply jm
 intro e _
 rw [if_neg]
 rintro ⟨⟨ha,hh⟩,hs⟩
 have hk:=zc (le_of_lt ha.2) hlam
 have hm: ((Yg P s).size D e: xR)<D.card:=by
  exact_mod_cast restricted_size_lt_card P s D e hs
 linarith

theorem zdg (P : zd Plane) (s K lam r B : xR) (C D : zd P)
   (hlam : 0 <= lam) (hB : 0 <= B) (m1 : ℕ) (hm1 : 2 <= m1)
   (hT : (m1 : xR) <= lam*K)
   (hthreshold : (D.card : xR)^r <= lam*K)
   (hext : ∀ m : ℕ, m1 <= m → m <= P.card → F m r <= B) :
   (∑ e, if zaC P s K lam C D e ∧ (Yg P s).source e ∈ D
     then ((Yg P s).size D e : xR) else 0) <=
     B*(D.card : xR)*((D.card : xR)-1) := by
 by_cases hm : D.card < m1
 · have hDm : (D.card : xR) <= m1 := by exact_mod_cast hm.le
   rw [heavySubset_zero P s K lam C D hlam (hDm.trans hT)]
   by_cases hzero : D.card=0
   · simp [hzero]
   · have hh : (1:xR) <= D.card := by exact_mod_cast (show 1 <= D.card by omega)
     positivity
 · have hmge : m1 <= D.card := by omega
   have hDn : D.card <= P.card := by simpa using jf D
   have hh : (2:xR) <= D.card := by exact_mod_cast hm1.trans hmge
   have hp : 0 < (D.card : xR)*((D.card : xR)-1) := by nlinarith
   have hf := fraction_le_F (WU P D) r (by simpa [WV] using hm1.trans hmge)
   rw [pairFraction,WV,ji hp] at hf
   have hc := heavySubset_count P s K lam r C D hlam hthreshold
   have he := zs (hext D.card hmge hDn) hp.le
   nlinarith

lemma zap {s r: xR} (hrs: r<s):
  ∀ᶠ N: ℕ in zG,
   (N: xR)^r<=ZW s N/zn N:=by
 have ho:=(isLittleO_log_rpow_rpow_atTop (2:xR) (sub_pos.mpr hrs)).bound (show (0:xR)<1 by norm_num)
 have hn: zv (fun N: ℕ=>(N: xR)) zG zG:=jz
 filter_upwards [hn.eventually ho,hn.eventually (Jo 1)] with N hN hp
 have hlog: 0<zn N:=Je hp
 have hpow: 0<=(N: xR)^(s-r):=JO (by linarith) _
 simp only [zF,Real.rpow_two,one_mul,zW (sq_nonneg (zn (N: xR))),zW hpow] at hN
 unfold ZW
 rw [div_div]
 apply (jE (mul_pos hlog hlog)).mpr
 calc
  (N: xR)^r*(zn N*zn N)<=(N: xR)^r*(N: xR)^(s-r):=by
   apply zc _ (JO (by linarith) _)
   nlinarith
  _=(N: xR)^s:=by rw [← qW (by linarith: (0:xR)<N)]; congr 1; ring

end WeakPinned

namespace WeakPinned
open Filter
open scoped Topology BigOperators

def WL (P: zd Plane) (s K lam: xR) (C D: zd P): xR:=
 ∑ e,if zaC P s K lam C D e∧(Yg P s).source e ∈ D
  then ((Yg P s).size D e: xR) else 0


structure zeF (s γ c η: xR) (P: zd Plane) (C: zd P): Prop where
 card_two: 2<=C.card
 half: (P.card+1)/2<C.card
 large_fiber: (C.card: xR)^γ<=ZW s P.card
 lower: (Z1 s-η)*(C.card: xR)*((C.card: xR)-1)<=
  ((Yg P s).edgeSet (ZW s P.card) C).card
 upper: (((Yg P s).edgeSet (ZW s P.card) C).card: xR)<=
  (Z1 s+η/8)*(C.card: xR)*((C.card: xR)-1)
 degree: ∀ x ∈ C,2*(Z1 s-η)*((C.card: xR)-1)<=
  (Yg P s).degree (ZW s P.card) C x
 subset: ∀ D: zd P,
  WL P s (ZW s P.card) (1/zn C.card) C D<=
   (Z1 s+η)*(D.card: xR)*((D.card: xR)-1)
 small: ∀ D: zd P,(D.card: xR)<=(C.card: xR)^(1-c) →
  WL P s (ZW s P.card) (1/zn C.card) C D<=
   η*(D.card: xR)*((D.card: xR)-1)

lemma choose_above_critical (hfail: ¬ MainStatement) {s c: xR}
  (hc: c<1) (hsc: (1-c)*YO<s):
  ∃ t: xR,YO<t∧(1-c)*t<s∧0<t:=by
 have hp: 0<1-c:=by linarith
 have hb: YO<s/(1-c):=(lt_div_iff₀ hp).mpr (by nlinarith)
 obtain ⟨t,ht,hst⟩ :=exists_between hb
 refine ⟨t,ht,?_,(zeE hfail).trans ht⟩
 have hh:=(lt_div_iff₀ hp).mp hst
 nlinarith

lemma log_cutoff_comparison {N n: ℕ} {s: xR} (hn: 2<=n) (hnN: n<=N):
  ZW s N/zn N<=(1/zn n)*ZW s N:=by
 have hnr: (1:xR)<n:=by exact_mod_cast (show 1<n by omega)
 have hlog:=Je hnr
 have hlogs: zn n<=zn N:=JW (by linarith) (by exact_mod_cast hnN)
 calc
  ZW s N/zn N<=ZW s N/zn n:=by
   apply qa _ hlog hlogs
   exact div_nonneg (JO (z8 N) _) (hlog.le.trans hlogs)
  _=(1/zn n)*ZW s N:=by ring

theorem arbitrarily_large_prepared (hfail: ¬ MainStatement) {s γ c: xR}
   (hγ: 0<γ) (hγs: γ<s) (_hc: 0<c) (hc1: c<1)
   (hsc: (1-c)*YO<s) (hs: ContinuousAt Z1 s)
   (η: xR) (hη: 0<η) (M: ℕ):
   ∃ (P: zd Plane) (C: zd P),M<C.card∧zeF s γ c η P C:=by
 obtain ⟨r,hγr,hrs,m1,zc9⟩ :=zcS hγs hη hs
 obtain ⟨t,ht,hst,ht0⟩ :=choose_above_critical hfail hc1 hsc
 obtain ⟨m2,zeg⟩ :=qR.mp
   ((zbZ (Theta_zero_above_critical hfail ht)).eventually_lt_const hη)
 let m:=max 2 (max m1 m2)
 have hm2: 2<=m:=Jn _ _
 have hmr: m1<=m:=(Jn _ _).trans (j2 _ _)
 have hmt: m2<=m:=(j2 _ _).trans (j2 _ _)
 have hr0: 0<r:=hγ.trans hγr
 have hbig: ∀ᶠ N: ℕ in zG,(m: xR)<=(N: xR)^r:=
   ((Jw hr0).comp jz).eventually (z1 _)
 obtain ⟨N₀,hN₀⟩ :=qR.mp
   (hbig.and ((zap hrs).and (zap hst)))
 obtain ⟨P,C,hC,hhalf,hpow,hlo,hhi,hdeg⟩ :=
   arbitrarily_large_core hγ hγs hs η hη (max (max M N₀) 2)
 have hn: 2<=C.card:=by omega
 have hCn: C.card<=P.card:=by simpa using jf C
 have hg: N₀<=P.card:=by omega
 obtain ⟨hbigP,hpr,hpt⟩ :=hN₀ P.card hg
 have hcomp:=log_cutoff_comparison (s:=s) hn hCn
 have hlam: 0<=1/zn (C.card: xR):=by
   have hh:=Je (show (1:xR)<C.card by exact_mod_cast (show 1<C.card by omega))
   positivity
 have hT: (m: xR)<=(1/zn (C.card: xR))*ZW s P.card:=hbigP.trans (hpr.trans hcomp)
 refine ⟨P,C,by omega,hn,hhalf,hpow,hlo,hhi,hdeg,?_,?_⟩
 · intro D
   have hDn: D.card<=P.card:=by simpa using jf D
   have hDP: (D.card: xR)^r<=(P.card: xR)^r:=
    qD (z8 _) (by exact_mod_cast hDn) hr0.le
   exact zdg P s (ZW s P.card) (1/zn C.card) r (Z1 s+η) C D hlam
    (by linarith [zeD s]) m hm2 hT (hDP.trans (hpr.trans hcomp))
    (fun j hj _=>zc9 j (hmr.trans hj))
 · intro D hD
   have hDP: (D.card: xR)^t<=(P.card: xR)^((1-c)*t):=by
    calc
     (D.card: xR)^t<=((C.card: xR)^(1-c))^t:=
      qD (z8 _) hD ht0.le
     _=(C.card: xR)^((1-c)*t):=(Real.rpow_mul (z8 _) _ _).symm
     _<=(P.card: xR)^((1-c)*t):=
      qD (z8 _) (by exact_mod_cast hCn) (by positivity)
   exact zdg P s (ZW s P.card) (1/zn C.card) t η C D hlam hη.le
    m hm2 hT (hDP.trans (hpt.trans hcomp)) (fun j hj _=>(zeg j (hmt.trans hj)).le)

end WeakPinned

end OAI
end

section
namespace OAI

universe u1 u2 u3 u4 u5 u6 u7 u8

open NumberField
open scoped BigOperators
open MeasureTheory
open scoped Topology
open MeasureTheory
open scoped Topology ENNReal
open MeasureTheory NumberField
open scoped BigOperators
open scoped BigOperators
open MeasureTheory
open Filter
open scoped Topology
open scoped BigOperators

namespace WeakPinned.Core.YF
open scoped BigOperators
open Yq
variable {V: Type u1} {I: Type u2} [zk V] [zk I] [zi V]
variable (G: YF V I)

def edges: zd (V × V):=G.edgeSet (-1) zb

def Yr: xR:=G.edges.card

def YJ (x y: V): xR:=if (x,y) ∈ G.edges then 1/G.Yr else 0

def Ye (e: I): xR:=(G.targets e).card/G.Yr

def Z2 (y: V): zd V:=zb.filter (fun x=>(x,y) ∈ G.edges)

def Yu (y: V): xR:=(G.Z2 y).card/G.Yr

omit [zk I] in
lemma zbv (e: I): G.WK (-1) zb e:=by
 refine ⟨zJ _,?_⟩
 have h:=z8 (α:=xR) (G.size zb e)
 linarith

lemma edgeCount_eq: G.Yr= ∑ e,((G.targets e).card: xR):=by
 unfold Yr edges
 rw [zds]
 simp [G.zbv,size]

omit [zk I] in
lemma ze5 (x y: V): 0<=G.YJ x y:=by
 unfold YJ Yr
 split_ifs<;>positivity

omit [zk I] in
lemma zdr (x: V): G.YJ x x=0:=by
 have hh: (x,x) ∉ G.edges:=by
  intro h
  exact G.edge_no_loop (-1) zb x (zp.mp h).2
 simp [YJ,hh]

omit [zk I] in
lemma YL (e: I): 0<=G.Ye e:=by
 unfold Ye Yr
 positivity

lemma Zn (hG: 0<G.Yr): ∑ e,G.Ye e=1:=by
 simp only [Ye,← jJ,← G.edgeCount_eq,div_self hG.ne']

omit [zk I] in
lemma fiberWeight_prob (e: I) (y: V):
   G.Ye e*Yp (G.targets e) y=if y ∈ G.targets e then 1/G.Yr else 0:=by
 by_cases hy: y ∈ G.targets e
 · have hk: ((G.targets e).card: xR)≠0:=by
    exact_mod_cast (w8.mpr ⟨y,hy⟩)
   simp only [Ye,Yp,if_pos hy]
   field_simp
 · simp [Yp,hy]

lemma zcj (x y: V):
  (∑ e,if G.source e=x then G.Ye e*Yp (G.targets e) y else 0)=
   G.YJ x y:=by
 have he:=G.ze2 (-1) zb x y
 simp only [G.zbv,true_and,zO,zJ,and_true] at he
 have hh: (∑ e,if G.source e=x then G.Ye e*Yp (G.targets e) y else 0)=
   (∑ e,if G.source e=x∧y ∈ G.targets e then (1:xR) else 0)/G.Yr:=by
  simp only [jJ,G.fiberWeight_prob]
  apply ze rfl
  intro e _
  by_cases hs: G.source e=x<;>by_cases hy: y ∈ G.targets e<;>simp [hs,hy]
 rw [hh,he]
 by_cases he: G.edge (-1) zb x y<;>simp [YJ,edges,edgeSet,he]

lemma zdE (y: V):
  (∑ e,G.Ye e*Yp (G.targets e) y)= ∑ x,G.YJ x y:=by
 simp_rw [← G.zcj]
 rw [zA]
 apply ze rfl
 intro e _
 simp

omit [zk I] in
lemma zck (y: V): ∑ x,G.YJ x y=G.Yu y:=by
 simp only [YJ,Yu,Z2,← ja,z4,ju]
 simp only [mul_one_div]

omit [zk I] in
lemma zcl (x y: V):
   G.Yu y*Yp (G.Z2 y) x=G.YJ x y:=by
 by_cases he: (x,y) ∈ G.edges
 · have hm: x ∈ G.Z2 y:=by simp [Z2,he]
   have hk: ((G.Z2 y).card: xR)≠0:=by exact_mod_cast (w8.mpr ⟨x,hm⟩)
   simp only [Yu,Yp,if_pos hm,YJ,if_pos he]
   field_simp
 · have hm: x ∉ G.Z2 y:=by simp [Z2,he]
   simp [Yp,hm,YJ,he]

omit [zk I] in
lemma ze6 (hG: 0<G.Yr): (∑ x,∑ y,G.YJ x y)=1:=by
 rw [← z6 (f:=fun xy: V × V=>G.YJ xy.1 xy.2)]
 simp only [YJ,← ja,z4,ju]
 have he: zb.filter (fun xy: V × V=>xy ∈ G.edges)=G.edges:=by simp
 rw [he]
 change G.Yr*(1/G.Yr)=1
 field_simp

omit [zk I] in
lemma zdF (hG: 0<G.Yr): ∑ y,G.Yu y=1:=by
 simp_rw [← G.zck]
 rw [zA,G.ze6 hG]

lemma zbe (B: xR) (hdom: ∀ x y,G.YJ x y<=B*YG zb x y)
  (hn: 2<=za V) (y: V):
  (∑ e,G.Ye e*Yp (G.targets e) y)<=B*Yp zb y:=by
 rw [G.zdE]
 have hh:=zf (s:=zb) (fun x _=>hdom x y)
 simpa only [← zl,zaI _ _ y,Z7 zb (by simpa using hn)] using hh

omit [zk I] in
lemma incoming_domination (B: xR) (hdom: ∀ x y,G.YJ x y<=B*YG zb x y)
  (hn: 2<=za V) (x: V):
  (∑ y,G.Yu y*Yp (G.Z2 y) x)<=B*Yp zb x:=by
 simp_rw [G.zcl]
 have hh:=zf (s:=zb) (fun y _=>hdom x y)
 simpa only [← zl,Z7 zb (by simpa using hn)] using hh

omit [zk I] in

lemma small_incoming_mass (T: xR) (hT: 0<=T):
  (∑ y,if ((G.Z2 y).card: xR)<T then G.Yu y else 0)<=
    (za V: xR)*T/G.Yr:=by
 have hn: 0<=G.Yr:=by unfold Yr; positivity
 have hh: ∀ y,(if ((G.Z2 y).card: xR)<T then G.Yu y else 0)<=T/G.Yr:=by
  intro y
  split_ifs with hy
  · exact zS hy.le hn
  · exact div_nonneg hT hn
 have hs:=zf (s:=zb) (fun y _=>hh y)
 simpa only [z4,zN,ju,wA] using hs

end WeakPinned.Core.YF

namespace WeakPinned.Core.YF
open scoped BigOperators
variable {V: Type u3} {I: Type u4} [zk V] [zk I] [zi V]
variable (G: YF V I)

abbrev zc1 (K: xR) (C: zd V):= {e: I//G.WK K C e}

instance (K: xR) (C: zd V): zk (G.zc1 K C):=by
 classical
 exact WA _

def zc2 (K: xR) (C: zd V): YF C (G.zc1 K C) where
 source e:=⟨G.source e.val,e.property.1⟩
 targets e:=zb.filter (fun y: C=>y.val ∈ G.targets e.val)
 no_loop e:=by simpa using G.no_loop e.val
 disjoint e f hef hs:=by
  apply jw.mpr
  intro y hye hyf
  have hne: e.val≠f.val:=fun h=>hef (qd h)
  have hs' : G.source e.val=G.source f.val:=congrArg js hs
  exact jw.mp (G.disjoint _ _ hne hs')
   (zp.mp hye).2 (zp.mp hyf).2

omit [zk V] [zk I] in
lemma onCore_targets (K: xR) (C: zd V) (e: G.zc1 K C):
   ((G.zc2 K C).targets e).image js=G.targets e.val ∩ C:=by
 ext y
 simp only [zc2,zL,zp,zJ,true_and,zO]
 constructor
 · rintro ⟨z,hz,rfl⟩; exact ⟨hz,z.property⟩
 · rintro ⟨hy,hC⟩; exact ⟨⟨y,hC⟩,hy,rfl⟩

omit [zk V] [zk I] in
lemma zfF (K: xR) (C: zd V) (e: G.zc1 K C):
  ((G.zc2 K C).targets e).card=G.size C e.val:=by
 rw [← zP _ jj,G.onCore_targets,size]

omit [zk I] in
omit [zk V] in
lemma ze7 (K: xR) (C: zd V) (x y: C):
   (G.zc2 K C).edge (-1) zb x y ↔ G.edge K C x.val y.val:=by
 simp only [edge,zbv,true_and,zO,zJ,and_true]
 constructor
 · rintro ⟨e,hs,hy⟩
   refine ⟨e.val,e.property,congrArg js hs,?_⟩
   exact ⟨(zp.mp hy).2,y.property⟩
 · rintro ⟨e,ha,hs,hy⟩
   exact ⟨⟨e,ha⟩,qd hs,zp.mpr ⟨zJ _,hy.1⟩⟩

omit [zk I] in
lemma onCore_edges_image (K: xR) (C: zd V):
   ((G.zc2 K C).edges).image (fun xy: C × C=>(xy.1.val,xy.2.val))=G.edgeSet K C:=by
 ext xy
 simp only [edges,edgeSet,zL,zp,zJ,true_and]
 constructor
 · rintro ⟨⟨x,y⟩,hxy,rfl⟩
   exact (G.ze7 K C x y).mp hxy
 · intro hxy
   obtain ⟨e,ha,hs,hy⟩ :=hxy
   have hxC: xy.1 ∈ C:=hs ▸ ha.1
   have hyC: xy.2 ∈ C:=(zO.mp hy).2
   refine ⟨(⟨xy.1,hxC⟩,⟨xy.2,hyC⟩),?_,rfl⟩
   exact (G.ze7 K C _ _).mpr ⟨e,ha,hs,hy⟩

omit [zk I] in
lemma onCore_card (K: xR) (C: zd V):
  ((G.zc2 K C).edges).card=(G.edgeSet K C).card:=by
 rw [← G.onCore_edges_image]
 apply (zP _ _).symm
 intro a b h
 exact ww (qd (congrArg j0 h)) (qd (congrArg JC h))

omit [zk I] in
lemma onCore_degree (K: xR) (C: zd V) (x: C):
  (G.zc2 K C).degree (-1) zb x=G.degree K C x.val:=by
 simp only [degree,G.ze7]
 have hsum (f: V → xR) (hf: ∀ y,y ∉ C → f y=0): (∑ y: C,f y.val)=∑ y,f y:=by
  rw [zd.sum_coe_sort]
  apply qC (j9 _) (fun y _ hy=>hf y hy)
 simp only [← Wz,← zh]
 apply hsum (fun y=>(if G.edge K C x.val y then 1 else 0)+(if G.edge K C y x.val then 1 else 0))
 intro y hy
 have h1: ¬ G.edge K C x.val y:=by
  rintro ⟨e,ha,hs,he⟩
  exact hy (zO.mp he).2
 have h2: ¬ G.edge K C y x.val:=by
  rintro ⟨e,ha,hs,he⟩
  exact hy (hs ▸ ha.1)
 simp [h1,h2]

end WeakPinned.Core.YF

namespace WeakPinned.Core.YF
open scoped BigOperators
variable {V: Type u5} {I: Type u6} [zk V] [zk I] [zi V]
variable (G: YF V I)

omit [zk V] [zk I] in
lemma onCore_size_subset (K: xR) (C: zd V) (D: zd C) (e: G.zc1 K C):
   (G.zc2 K C).size D e=G.size (D.image js) e.val:=by
 unfold size
 rw [← zP _ jj]
 congr 1
 ext y
 simp only [zL,zO]
 constructor
 · rintro ⟨z,⟨hz,hd⟩,rfl⟩
   exact ⟨(zp.mp hz).2,⟨z,hd,rfl⟩⟩
 · rintro ⟨hy,z,hz,rfl⟩
   exact ⟨z,⟨zp.mpr ⟨zJ _,hy⟩,hz⟩,rfl⟩

def WL (lam: xR) (D: zd V): xR:=
 ∑ e,if lam*((G.targets e).card: xR)<=(G.size D e: xR)∧G.source e ∈ D
  then (G.size D e: xR) else 0

omit [zk V] in
lemma onCore_heavyCount (K lam: xR) (C: zd V) (D: zd C):
  (G.zc2 K C).WL lam D=
    ∑ e,if G.WK K C e∧lam*(G.size C e: xR)<=(G.size (D.image js) e: xR)∧
     G.source e ∈ D.image js then (G.size (D.image js) e: xR) else 0:=by
 classical
 unfold WL
 simp_rw [G.onCore_size_subset,G.zfF]
 have hs (e: G.zc1 K C): (G.zc2 K C).source e ∈ D ↔ G.source e.val ∈ D.image js:=by
  constructor
  · intro h; exact zL.mpr ⟨_,h,rfl⟩
  · intro h
    obtain ⟨y,hy,he⟩ :=zL.mp h
    have hh: y=(G.zc2 K C).source e:=qd he
    simpa only [hh] using hy
 simp_rw [hs]
 rw [← zd.sum_subtype (p:=G.WK K C) (zb.filter (G.WK K C)) (by simp)
  (fun e=>if lam*(G.size C e: xR)<=(G.size (D.image js) e: xR)∧
    G.source e ∈ D.image js then (G.size (D.image js) e: xR) else 0),ja]
 apply ze rfl
 intro e _
 by_cases he: G.WK K C e<;>simp [he]

omit [zk I] in
lemma degree_marginal (x: V): (∑ y,G.YJ x y)+(∑ y,G.YJ y x)=
  G.degree (-1) zb x/G.Yr:=by
 simp only [YJ,edges,edgeSet,zp,zJ,true_and,
  ← ja,z4,ju,degree,add_div,mul_one_div]

end WeakPinned.Core.YF

namespace WeakPinned
open scoped BigOperators
open WeakPinned.Core

abbrev Ql (P: zd Plane) (s: xR) (C: zd P):=
 (Yg P s).zc2 (ZW s P.card) C

lemma zeP (P: zd Plane) (s lam: xR) (C: zd P) (D: zd C):
  (Ql P s C).WL lam D=WL P s (ZW s P.card) lam C (D.image js):=by
 rw [(Yg P s).onCore_heavyCount]
 unfold WL zaC
 apply ze rfl
 intro e _
 simp only [and_assoc]

structure Ys (V: Type u7) (I: Type u8) [zk V] [zk I] [zi V]
  (G: YF V I) (θ γ c η: xR): Prop where
 card_ge: 2<=za V
 lower: (θ-η)*(za V: xR)*((za V: xR)-1)<=G.Yr
 upper: G.Yr<=(θ+η/8)*(za V: xR)*((za V: xR)-1)
 degree: ∀ x,2*(θ-η)*((za V: xR)-1)<=G.degree (-1) zb x
 fiber: ∀ e,(za V: xR)^γ<((G.targets e).card: xR)
 subset: ∀ D,G.WL (1/zn (za V: xR)) D<=(θ+η)*(D.card: xR)*((D.card: xR)-1)
 small: ∀ D,(D.card: xR)<=(za V: xR)^(1-c) →
  G.WL (1/zn (za V: xR)) D<=η*(D.card: xR)*((D.card: xR)-1)

lemma zeF.graph {s γ c η: xR} {P: zd Plane} {C: zd P}
   (h: zeF s γ c η P C):
   Ys C ((Yg P s).zc1 (ZW s P.card) C) (Ql P s C) (Z1 s) γ c η:=by
 have hn: za C=C.card:=wI C
 have he: (Ql P s C).Yr=((Yg P s).edgeSet (ZW s P.card) C).card:=by
   unfold Core.YF.Yr
   rw [(Yg P s).onCore_card]
 refine ⟨by simpa only [hn] using h.card_two,?_,?_,?_,?_,?_,?_⟩
 · simpa only [he,hn] using h.lower
 · simpa only [he,hn] using h.upper
 · intro x
   simpa only [hn,(Yg P s).onCore_degree] using h.degree x.val x.property
 · intro e
   rw [(Yg P s).zfF,hn]
   exact h.large_fiber.trans_lt e.property.2
 · intro D
   rw [hn,zeP]
   simpa only [zP _ jj] using h.subset (D.image js)
 · intro D hD
   rw [hn,zeP]
   have hc: (D.image js).card=D.card:=zP _ jj
   simpa only [hc] using h.small (D.image js) (by simpa only [hc,hn] using hD)

theorem arbitrarily_large_graph (hfail: ¬ MainStatement) {s γ c: xR}
  (hγ: 0<γ) (hγs: γ<s) (hc: 0<c) (hc1: c<1)
  (hsc: (1-c)*YO<s) (hs: ContinuousAt Z1 s)
  (η: xR) (hη: 0<η) (M: ℕ):
  ∃ (P: zd Plane) (C: zd P),M<C.card∧
   Ys C ((Yg P s).zc1 (ZW s P.card) C) (Ql P s C) (Z1 s) γ c η:=by
 obtain ⟨P,C,hM,hC⟩ :=arbitrarily_large_prepared hfail hγ hγs hc hc1 hsc hs η hη M
 exact ⟨P,C,hM,hC.graph⟩

end WeakPinned

end OAI
end

section
namespace OAI

universe u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
universe u13 u14 u15

open NumberField
open scoped BigOperators
open MeasureTheory
open scoped Topology
open MeasureTheory
open scoped Topology ENNReal
open MeasureTheory NumberField
open scoped BigOperators
open scoped BigOperators
open MeasureTheory
open Filter
open scoped Topology
open scoped BigOperators

namespace WeakPinned
open scoped BigOperators
open Yq
variable {V: Type u1} {I: Type u2} [zk V] [zk I] [zi V]
variable {G: Core.YF V I} {θ γ c η: xR}

lemma Ys.W4 (h: Ys V I G θ γ c η) (hη: η<θ): 0<G.Yr:=by
 have hnR: (2:xR)<=za V:=by exact_mod_cast h.card_ge
 have hp: 0<(θ-η)*(za V: xR)*((za V: xR)-1):=
  mul_pos (mul_pos (sub_pos.mpr hη) (by linarith)) (by linarith)
 exact hp.trans_le h.lower

lemma Ys.zeQ (h: Ys V I G θ γ c η) (hη: η<θ) (x y: V):
   G.YJ x y<=(1/(θ-η))*YG zb x y:=by
 have hnR: (2:xR)<=za V:=by exact_mod_cast h.card_ge
 have hden: 0<(za V: xR)*((za V: xR)-1):=mul_pos (by linarith) (by linarith)
 by_cases hxy: x=y
 · subst y; simp [G.zdr,YG]
 · have he: YG zb x y=1/((za V: xR)*((za V: xR)-1)):=by simp [YG,hxy]
   rw [he]
   unfold Core.YF.YJ
   split_ifs
   · have hh:=wr (mul_pos (sub_pos.mpr hη) hden) (by simpa only [mul_assoc] using h.lower)
     calc
      1/G.Yr<=1/((θ-η)*((za V: xR)*((za V: xR)-1))):=hh
      _=_:=by rw [one_div_mul_one_div]
   · positivity

lemma Ys.degree_law (h: Ys V I G θ γ c η) (hη: η<θ) (hη0: 0<=η) (x: V):
  2*((θ-η)/(θ+η/8))*Yp zb x<=(∑ y,G.YJ x y)+(∑ y,G.YJ y x):=by
 rw [G.degree_marginal]
 have hnR: (2:xR)<=za V:=by exact_mod_cast h.card_ge
 have hn0: (0:xR)<za V:=by linarith
 have hnm: 0<(za V: xR)-1:=by linarith
 have hθ: 0<θ+η/8:=by linarith
 have hd:=h.degree x
 have hu:=h.upper
 have hh: (2*(θ-η)*((za V: xR)-1))/((θ+η/8)*(za V: xR)*((za V: xR)-1))<=
   G.degree (-1) zb x/G.Yr:=by
  apply w9 _ hd (h.W4 hη) hu
  exact (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hη.le)) hnm.le).trans hd
 have he: (2*(θ-η)*((za V: xR)-1))/((θ+η/8)*(za V: xR)*((za V: xR)-1))=
   2*((θ-η)/(θ+η/8))*Yp zb x:=by
  simp only [Yp,zJ,ite_true,zN]
  field_simp
 rwa [he] at hh

lemma Ys.heavy_bound (h: Ys V I G θ γ c η) (hη: η<θ) (hη0: 0<=η) (D: zd V):
  G.WL (1/zn (za V: xR)) D/G.Yr<=
    ((θ+η)/(θ-η))*Yj zb D:=by
 have hnR: (2:xR)<=za V:=by exact_mod_cast h.card_ge
 have hden: 0<(za V: xR)*((za V: xR)-1):=mul_pos (by linarith) (by linarith)
 have hD: 0<=(D.card: xR)*((D.card: xR)-1):=by
  by_cases hz: D.card=0
  · simp [hz]
  · have hh: (1:xR)<=D.card:=by exact_mod_cast (show 1<=D.card by omega)
    positivity
 have hb:=h.subset D
 have hcmp: G.WL (1/zn (za V: xR)) D/G.Yr<=
    ((θ+η)*(D.card: xR)*((D.card: xR)-1))/((θ-η)*(za V: xR)*((za V: xR)-1)):=by
  apply w9 _ hb (mul_pos (mul_pos (sub_pos.mpr hη) (by linarith)) (by linarith)) h.lower
  simpa only [mul_assoc] using mul_nonneg (show 0<=θ+η by linarith) hD
 convert hcmp using 1
 rw [zai]
 simp only [z5,zN]
 field_simp

lemma Ys.small_heavy_bound (h: Ys V I G θ γ c η) (hη: η<θ) (hη0: 0<=η)
  (D: zd V) (hDsz: (D.card: xR)<=(za V: xR)^(1-c)):
  G.WL (1/zn (za V: xR)) D/G.Yr<=
    (η/(θ-η))*Yj zb D:=by
 have hnR: (2:xR)<=za V:=by exact_mod_cast h.card_ge
 have hD: 0<=(D.card: xR)*((D.card: xR)-1):=by
  by_cases hz: D.card=0
  · simp [hz]
  · have hh: (1:xR)<=D.card:=by exact_mod_cast (show 1<=D.card by omega)
    positivity
 have hcmp: G.WL (1/zn (za V: xR)) D/G.Yr<=
    (η*(D.card: xR)*((D.card: xR)-1))/((θ-η)*(za V: xR)*((za V: xR)-1)):=by
  apply w9 _ (h.small D hDsz) (mul_pos (mul_pos (sub_pos.mpr hη) (by linarith)) (by linarith)) h.lower
  simpa only [mul_assoc] using mul_nonneg hη0 hD
 convert hcmp using 1
 rw [zai]
 simp only [z5,zN]
 field_simp

end WeakPinned

namespace WeakPinned.Core.YF
open scoped BigOperators
open Yq YP
variable {V: Type u3} {I: Type u4} [zk V] [zk I] [zi V]
variable (G: YF V I)

def zd0 (C: zd V): xR:= ∑ x ∈ C,∑ y ∈ C,G.YJ x y

lemma zfU (C: zd V): G.zd0 C=YP.WM G.Ye (fun e=>Yp (G.targets e)) G.source C:=by
 unfold zd0 YP.WM YP.YJ
 simp_rw [G.zcj]

omit [zk V] in
omit [zk I] in
lemma fiber_mass (e: I) (C: zd V): mass (Yp (G.targets e)) C=(G.size C e: xR)/(G.targets e).card:=by
 rw [mass,ZY]
 rfl

lemma qCell_split (hne: ∀ e,(G.targets e).Nonempty) (lam: xR) (C: zd V):
   G.zd0 C=slice G.Ye (fun e=>Yp (G.targets e)) G.source lam C+G.WL lam C/G.Yr:=by
 classical
 rw [G.zfU,zak]
 unfold slice WL
 simp only [jJ,← zh]
 apply ze rfl
 intro e _
 have hk: (0:xR)<(G.targets e).card:=by exact_mod_cast z9.mpr (hne e)
 have hm:=G.fiber_mass e C
 have hprod: G.Ye e*mass (Yp (G.targets e)) C=(G.size C e: xR)/G.Yr:=by
   rw [hm,Ye]
   field_simp
 have hcmp: lam*((G.targets e).card: xR)<=(G.size C e: xR) ↔ lam<=mass (Yp (G.targets e)) C:=by
   rw [hm,jE hk]
 simp only [hcmp]
 by_cases hx: G.source e ∈ C<;>by_cases hp: mass (Yp (G.targets e)) C<lam
 · simp [hx,hp,not_le.mpr hp]
 · simp [hx,hp,jR hp,hprod]
 · simp [hx]
 · simp [hx]

omit [zk I] in
lemma qCell_bound {B: xR} (hdom: ∀ x y,G.YJ x y<=B*YG zb x y) (C: zd V):
  G.zd0 C<=B*Yj zb C:=by
 unfold zd0 Yj
 simp only [zl]
 exact zf (fun x _=>zf (fun y _=>hdom x y))

end WeakPinned.Core.YF

namespace WeakPinned.Yq
open scoped BigOperators
variable {V: Type u5} [zk V] [zi V]

lemma zec (m: zd V → xR) (q: V → V → xR):
  Ya m (fun C=> ∑ x ∈ C,∑ y ∈ C,q x y)=
   ∑ x,∑ y,q x y*Yx m x y:=by
 have hc (C: zd V): (∑ x ∈ C,∑ y ∈ C,q x y)=
   ∑ x,∑ y,q x y*(if x∈C∧y∈C then (1:xR) else 0):=by
  simp only [mul_ite,mul_one,mul_zero,ite_and,qU,jd]
  simp
 simp only [Ya,hc,zl]
 rw [zA]
 apply ze rfl
 intro x _
 rw [zA]
 apply ze rfl
 intro y _
 simp only [Yx,Ya,zl]
 apply ze rfl
 intro C _
 ring

lemma zd1 (m: zd V → xR) (b: xR) (S: V → xR)
  (hL: ∀ x y,x≠y → Yx m x y=b+S x+S y)
  (q: V → V → xR) (hdiag: ∀ x,q x x=0) (h1: (∑ x,∑ y,q x y)=1):
  Ya m (fun C=> ∑ x ∈ C,∑ y ∈ C,q x y)=
    b+∑ x,((∑ y,q x y)+(∑ y,q y x))*S x:=by
 rw [zec]
 have hp (x y: V): q x y*Yx m x y=q x y*(b+S x+S y):=by
  by_cases hxy: x=y
  · subst y; simp [hdiag]
  · rw [hL x y hxy]
 simp_rw [hp,mul_add,zh]
 have hb: (∑ x,∑ y,q x y*b)=b:=by
  simp only [← zz,h1,one_mul]
 rw [hb]
 simp only [← zz,add_mul,zh]
 rw [zA (f:=fun x y=>q x y*S y)]
 simp only [← zz]
 ring

lemma zep (m: zd V → xR) (b: xR) (S: V → xR)
  (hL: ∀ x y,x≠y → Yx m x y=b+S x+S y) (hn: 2<=za V):
  Ya m (Yj zb)=b+2*(∑ x,Yp zb x*S x):=by
 have hsum: (∑ x: V,∑ y: V,YG zb x y)=1:=by
  simp_rw [Z7 zb (by simpa using hn)]
  exact Zw zb (z9.mp (by simpa using (show 0<za V by omega)))
 have hh:=zd1 m b S hL (YG zb) (by intro x; simp [YG]) hsum
 change Ya m (fun C=> ∑ x ∈ C,∑ y ∈ C,YG zb x y)=_
 rw [hh]
 simp_rw [zaI zb _ _,Z7 zb (by simpa using hn)]
 simp only [zl]
 congr 1
 apply ze rfl
 intro x _
 ring

end WeakPinned.Yq

namespace WeakPinned
open scoped BigOperators
open Yq YP
variable {V: Type u6} {I: Type u7} [zk V] [zk I] [zi V]
variable {G: Core.YF V I} {θ γ c η: xR}

lemma Ys.zfj (h: Ys V I G θ γ c η) (hη: η<θ) (hη0: 0<=η)
  (m: zd V → xR) (b: xR) (S: V → xR) (hS: ∀ x,0<=S x)
  (hL: ∀ x y,x≠y → Yx m x y=b+S x+S y):
  Ya m (Yj zb) -
   (2-2*((θ-η)/(θ+η/8)))*(∑ x,Yp zb x*S x)<=Ya m G.zd0:=by
 change _<=Ya m (fun C=> ∑ x ∈ C,∑ y ∈ C,G.YJ x y)
 rw [zd1 m b S hL G.YJ G.zdr (G.ze6 (h.W4 hη)),
  zep m b S hL h.card_ge]
 have hh:=zf (s:=zb) (fun x _=>
  zs (h.degree_law hη hη0 x) (hS x))
 have he: (∑ x: V,2*((θ-η)/(θ+η/8))*Yp zb x*S x)=
   (2*((θ-η)/(θ+η/8)))*(∑ x: V,Yp zb x*S x):=by
  simp only [zl,mul_assoc]
 rw [he] at hh
 linarith

lemma Ys.small_overlap (h: Ys V I G θ γ c η) (hη: η<θ) (hη0: 0<=η)
  (m: zd V → xR) (hm: ∀ C,0<=m C) (b: xR) (S: V → xR) (hS: ∀ x,0<=S x)
  (hL: ∀ x y,x≠y → Yx m x y=b+S x+S y):
  (θ/(θ-η))*Ya m (fun C=>if (C.card: xR)<=(za V: xR)^(1-c)
    then Yj zb C else 0)<=
    Ya m (slice G.Ye (fun e=>Yp (G.targets e)) G.source (1/zn (za V: xR)))+
    ((θ+η)/(θ-η)-1)*Ya m (Yj zb)+
    (2-2*((θ-η)/(θ+η/8)))*(∑ x,Yp zb x*S x):=by
 have hlo:=h.zfj hη hη0 m b S hS hL
 have hne: ∀ e,(G.targets e).Nonempty:=by
  intro e
  have hn: (0:xR)<za V:=by exact_mod_cast (show 0<za V by have:=h.card_ge; omega)
  exact z9.mp (by exact_mod_cast ((jx hn γ).trans (h.fiber e)))
 have hpoint (C: zd V): G.zd0 C<=
    slice G.Ye (fun e=>Yp (G.targets e)) G.source (1/zn (za V: xR)) C+
    ((θ+η)/(θ-η))*Yj zb C -
    (θ/(θ-η))*(if (C.card: xR)<=(za V: xR)^(1-c) then Yj zb C else 0):=by
  rw [G.qCell_split hne (1/zn (za V: xR)) C]
  by_cases hC: (C.card: xR)<=(za V: xR)^(1-c)
  · rw [if_pos hC]
    have hh:=h.small_heavy_bound hη hη0 C hC
    have he: (θ+η)/(θ-η)-θ/(θ-η)=η/(θ-η):=by ring
    calc
     _<=slice G.Ye (fun e=>Yp (G.targets e)) G.source (1/zn (za V: xR)) C+(η/(θ-η))*Yj zb C:=add_le_add_right hh _
     _=_:=by rw [← he]; ring
  · simp only [if_neg hC,mul_zero,sub_zero]
    exact add_le_add_right (h.heavy_bound hη hη0 C) _
 have hint:=zf (s:=zb) (fun C _=>zc (hpoint C) (hm C))
 change Ya m G.zd0<=_ at hint
 simp only [mul_sub,mul_add,zy,zh] at hint
 have hcomm (a: xR) (f: zd V → xR): (∑ C,m C*(a*f C))=a*Ya m f:=by
  simp only [Ya,zl]
  exact ze rfl (fun C _=>by ring)
 simp only [hcomm] at hint
 change Ya m G.zd0<=Ya m _+_ - _ at hint
 nlinarith

end WeakPinned

namespace WeakPinned
open scoped BigOperators
open Yq YP Zi
variable {V: Type u8} {I: Type u9} [zk V] [zk I] [zi V]
variable {G: Core.YF V I} {θ γ c η: xR}
variable {K: Type u10} [Field K] [zD K]
variable (Z1 Z2: V → K) (Yc: zg Z1) (Yd: zg Z2)

def YB: xR:=Ya (totalMass Z1 Z2 Yc Yd) (Yj zb)
def Yv: xR:= ∑ x,Yp zb x*Zo Z1 Z2 Yc Yd x

def Qw (c: xR): xR:=Ya (totalMass Z1 Z2 Yc Yd)
 (fun C=>if (C.card: xR)<=(za V: xR)^(1-c) then Yj zb C else 0)

lemma ZK: 0<=YB Z1 Z2 Yc Yd:=by
 exact zq (fun C _=>mul_nonneg (Y4 Z1 Z2 Yc Yd C) (Zv _ _))

lemma Ze: 0<=Yv Z1 Z2 Yc Yd:=by
 apply zq
 intro x _
 apply mul_nonneg _ (zaK Z1 Z2 Yc Yd x)
 simp only [Yp,zJ,ite_true]
 positivity

lemma zbH (c: xR): 0<=Qw Z1 Z2 Yc Yd c:=by
 apply zq
 intro C _
 apply mul_nonneg (Y4 Z1 Z2 Yc Yd C)
 dsimp only
 split_ifs
 · exact Zv _ _
 · exact le_refl _

lemma Ys.zeq (h: Ys V I G θ γ c η) (hη: η<θ)
  (t: I → K) (ht: ∀ e y,y ∈ G.targets e → (Z1 (G.source e)-Z1 y)*(Z2 (G.source e)-Z2 y)=t e)
  (τ lam H: xR) (hlam: 0<=lam) (hlam2: lam<=1/2)
  (hτ: 0<τ) (hτ1: τ<=1) (hτn: 2<=τ*(za V:xR)) (hH: 0<=H):
  Ya (totalMass Z1 Z2 Yc Yd) (slice G.Ye (fun e=>Yp (G.targets e)) G.source lam)<=
   (2*lam/τ^2+2*lam/(θ-η))*YB Z1 Z2 Yc Yd+
   (2*τ/(θ-η))*Yv Z1 Z2 Yc Yd+4*lam*H+32*zB (-H/2):=by
 have hne: ∀ e,(G.targets e).Nonempty:=by
  intro e
  have hn: (0:xR)<za V:=by exact_mod_cast (show 0<za V by have:=h.card_ge; omega)
  exact z9.mp (by exact_mod_cast ((jx hn γ).trans (h.fiber e)))
 have hp: ∀ e y,0<=Yp (G.targets e) y:=by intro e y; unfold Yp; split_ifs<;>positivity
 have hx: ∀ e,Yp (G.targets e) (G.source e)=0:=by intro e; simp [Yp,G.no_loop]
 have ht' : ∀ e y,Yp (G.targets e) y≠0 → (Z1 (G.source e)-Z1 y)*(Z2 (G.source e)-Z2 y)=t e:=by
  intro e y hy
  apply ht e y
  by_contra hn
  exact hy (by simp [Yp,hn])
 have hdom: ∀ a b,a≠b → YP.YJ G.Ye (fun e=>Yp (G.targets e)) G.source a b<=
   (1/(θ-η))/((za V:xR)*((za V:xR)-1)):=by
  intro a b hab
  have hh:=h.zeQ hη a b
  simpa [YP.YJ,G.zcj,YG,hab,jK,mul_assoc,mul_comm,mul_left_comm] using hh
 have hh:=arithmetic_small_fiber Z1 Z2 Yc Yd h.card_ge G.Ye (fun e=>Yp (G.targets e)) G.source t
  G.YL (G.Zn (h.W4 hη)) hp (fun e=>Zw _ (hne e)) hx ht'
  (1/(θ-η)) τ lam H (by positivity) hlam hlam2 hτ hτ1 hτn hH hdom
 have he: (∑ x: V,Zo Z1 Z2 Yc Yd x)/(za V:xR)=Yv Z1 Z2 Yc Yd:=by
  simp only [Yv,Yp,zJ,ite_true,zN,jJ]
  exact ze rfl (fun x _=>by ring)
 have ha: 2*(1/(θ-η))*τ/(za V:xR)*(∑ x,Zo Z1 Z2 Yc Yd x)=
   (2*τ/(θ-η))*Yv Z1 Z2 Yc Yd:=by rw [← he]; ring
 rw [ha] at hh
 convert hh using 1; unfold YB; ring

lemma Ys.arithmetic_small_overlap (h: Ys V I G θ γ c η) (hη: η<θ) (hη0: 0<=η)
  (t: I → K) (ht: ∀ e y,y ∈ G.targets e → (Z1 (G.source e)-Z1 y)*(Z2 (G.source e)-Z2 y)=t e)
  (τ H: xR) (hlam: 0<=1/zn (za V:xR)) (hlam2: 1/zn (za V:xR)<=1/2)
  (hτ: 0<τ) (hτ1: τ<=1) (hτn: 2<=τ*(za V:xR)) (hH: 0<=H):
  Qw Z1 Z2 Yc Yd c<=
   (2*(1/zn (za V:xR))/τ^2+2*(1/zn (za V:xR))/(θ-η)+((θ+η)/(θ-η)-1))*YB Z1 Z2 Yc Yd+
   (2*τ/(θ-η)+(2-2*((θ-η)/(θ+η/8))))*Yv Z1 Z2 Yc Yd+
   4*(1/zn (za V:xR))*H+32*zB (-H/2):=by
 have hs:=h.small_overlap hη hη0 (totalMass Z1 Z2 Yc Yd) (Y4 Z1 Z2 Yc Yd)
  (zcf Z1 Z2 Yc Yd) (Zo Z1 Z2 Yc Yd) (zaK Z1 Z2 Yc Yd)
  (zaT Z1 Z2 Yc Yd h.card_ge)
 have htS:=h.zeq Z1 Z2 Yc Yd hη t ht τ (1/zn (za V:xR)) H hlam hlam2 hτ hτ1 hτn hH
 have hf: 1<=θ/(θ-η):=(one_le_div (sub_pos.mpr hη)).mpr (by linarith)
 have he:=zs hf (zbH Z1 Z2 Yc Yd c)
 change (θ/(θ-η))*Qw Z1 Z2 Yc Yd c<=_ at hs
 change _<=_+((θ+η)/(θ-η)-1)*YB Z1 Z2 Yc Yd+
  (2-2*((θ-η)/(θ+η/8)))*Yv Z1 Z2 Yc Yd at hs
 nlinarith
end WeakPinned

namespace WeakPinned.Yq
open scoped BigOperators
variable {P: Type u11} {I: Type u12} [zk P] [zi P] [zk I]
lemma Zf (w: I → xR) (B: I → zd P) (T: xR)
   (hw: ∀ i,0<=w i) (C: zd P): 0<=Yk w B T C:=by
 unfold Yk
 split_ifs
 · exact zq (fun i _=>mul_nonneg (hw i) (sq_nonneg _))
 · apply mul_nonneg (by norm_num)
   apply zq
   intro i _
   apply mul_nonneg (hw i)
   split_ifs<;>positivity

lemma zb0 {n k: xR} (hn: 2<=n) (hnk: n<=k):
  1/(k-1)<=2/n:=by
 apply (J0 (by linarith: 0<k-1) (by linarith: 0<n)).mpr
 nlinarith

end WeakPinned.Yq

namespace WeakPinned
open scoped BigOperators Topology
open Filter Yq Zi
variable {V: ℕ → Type u13} {I: ℕ → Type u14} {K: ℕ → Type u15} [∀ j,zk (V j)] [∀ j,zk (I j)] [∀ j,zi (V j)]
 [∀ j,Field (K j)] [∀ j,zD (K j)]
variable (Z1 Z2: ∀ j,V j → K j) (Yc: ∀ j,zg (Z1 j)) (Yd: ∀ j,zg (Z2 j))

theorem zbI (w: ∀ j,I j → xR) (B: ∀ j,I j → zd (V j))
   (γ c M0: xR) (hγ: 0<γ) (hγ1: γ<1) (hcγ: c<γ) (_hc1: c<1) (hM: 0<=M0)
   (hn: zv (fun j=>(za (V j):xR)) zG zG)
   (hw: ∀ j i,0<=w j i) (hW: ∀ j,(∑ i,w j i)<=1)
   (hsize: ∀ᶠ j in zG,∀ i,(za (V j):xR)^γ<=((B j i).card:xR))
   (hdom: ∀ᶠ j in zG,∀ x,(∑ i,w j i*Yp (B j i) x)<=M0*Yp zb x)
   (hsmall: zv (fun j=>Qw (Z1 j) (Z2 j) (Yc j) (Yd j) c/
    (YB (Z1 j) (Z2 j) (Yc j) (Yd j)+Yv (Z1 j) (Z2 j) (Yc j) (Yd j)+1)) zG (𝓝 0)):
   zv (fun j=>Ya (totalMass (Z1 j) (Z2 j) (Yc j) (Yd j))
    (Yk (w j) (B j) ((za (V j):xR)^(1-c)))/
    (YB (Z1 j) (Z2 j) (Yc j) (Yd j)+Yv (Z1 j) (Z2 j) (Yc j) (Yd j)+1)) zG (𝓝 0):=by
 let n:=fun j=>(za (V j):xR)
 let U:=fun j=>YB (Z1 j) (Z2 j) (Yc j) (Yd j)
 let A:=fun j=>Yv (Z1 j) (Z2 j) (Yc j) (Yd j)
 let D:=fun j=>Qw (Z1 j) (Z2 j) (Yc j) (Yd j) c
 have hU (j): 0<=U j:=ZK _ _ _ _
 have hA (j): 0<=A j:=Ze _ _ _ _
 have hden (j): 0<U j+A j+1:=by linarith [hU j,hA j]
 have hNγ: zv (fun j=>n j^γ) zG zG:=(Jw hγ).comp hn
 have hcT: zv (fun j=>n j^(c-γ)) zG (𝓝 0):=
   by
   have h:=(JR (by linarith: 0<γ-c)).comp hn
   convert h using 1; funext j; congr 1; ring
 have hlim: zv (fun j=>4*(M0+1)*n j^(c-γ)+4*M0*(D j/(U j+A j+1))) zG (𝓝 0):=by
   convert (hcT.const_mul (4*(M0+1))).add (hsmall.const_mul (4*M0)) using 1; simp
 apply squeeze_zero' _ _ hlim
 · exact zH fun j=>div_nonneg
    (zq fun C _=>mul_nonneg (Y4 _ _ _ _ C)
     (Zf _ _ _ (hw j) C)) (hden j).le
 · filter_upwards [hn.eventually (z1 (2:xR)),
    hNγ.eventually (z1 (2:xR)),hsize,hdom] with j hjn hjγ hjs hjd
   have hnpos: 0<n j:=by linarith
   have hnγpos: 0<n j^γ:=jx hnpos _
   have hnP: 2<=za (V j):=by exact_mod_cast hjn
   have hbs: ∀ i,2<=(B j i).card:=fun i=>by exact_mod_cast (hjγ.trans (hjs i))
   have hbn: n j^γ<=n j:=by
    simpa only [Jv] using z7 (show 1<=n j by linarith) hγ1.le
   have hk: ∀ i,1/(((B j i).card:xR)-1)<=2/(n j^γ):=fun i=>zb0 hjγ (hjs i)
   have hnerr: 1/(n j-1)<=2/(n j^γ):=zb0 hjγ hbn
   have hT: 1<=n j^(1-c):=wJ (by linarith) (by linarith)
   have hτ: 0<n j^(-c):=jx hnpos _
   have hscale: n j^(-c)*n j<=n j^(1-c):=by
    calc
     _=n j^(-c)*n j^(1:xR):=by rw [Jv]
     _=n j^((-c)+1):=(qW hnpos _ _).symm
     _=n j^(1-c):=by congr 1;ring
     _<=n j^(1-c):=le_rfl
   have hv:=arithmetic_variance (Z1 j) (Z2 j) (Yc j) (Yd j) hnP (w j) (B j)
    (n j^(1-c)) M0 (2/(n j^γ)) (n j^(-c)) (hw j) (hW j) hT hM
    (by positivity) hτ hscale hbs hk hnerr hjd
   have he: 2*(2/(n j^γ))*(M0+1)/(n j^(-c))=4*(M0+1)*n j^(c-γ):=by
    rw [Real.rpow_sub hnpos,Real.rpow_neg hnpos.le]
    field_simp
    ring
   rw [he] at hv
   change _<=4*(M0+1)*n j^(c-γ)*U j+4*M0*D j at hv
   have hratio: U j/(U j+A j+1)<=1:=(div_le_one (hden j)).mpr (by linarith [hA j])
   have hcoeff: 0<=4*(M0+1)*n j^(c-γ):=by positivity
   calc
    _<=(4*(M0+1)*n j^(c-γ)*U j+4*M0*D j)/(U j+A j+1):=zS hv (hden j).le
    _=(4*(M0+1)*n j^(c-γ))*(U j/(U j+A j+1))+4*M0*(D j/(U j+A j+1)):=by ring
    _<=_:=by nlinarith [zc hratio hcoeff]
end WeakPinned
open Filter
open scoped Topology

end OAI
end

section
namespace OAI

universe u1 u2 u3 u4 u5 u6 u7 u8 u9 u10

open NumberField
open scoped BigOperators
open MeasureTheory
open scoped Topology
open MeasureTheory
open scoped Topology ENNReal
open MeasureTheory NumberField
open scoped BigOperators
open scoped BigOperators
open MeasureTheory
open Filter
open scoped Topology
open scoped BigOperators
open Filter
open scoped Topology

namespace WeakPinned



theorem small_overlap_rate (n η U A D: ℕ → xR) (θ: xR) (hθ: 0<θ)
   (hn: zv n zG zG) (hη: zv η zG (𝓝 0))
   (hη0: ∀ j,0<=η j) (hU: ∀ j,0<=U j) (hA: ∀ j,0<=A j) (hD: ∀ j,0<=D j)
   (hbound: ∀ τ H: xR,0<τ → τ<=1 → 0<=H → ∀ᶠ j in zG,
    D j<=(2*(1/zn (n j))/τ^2+2*(1/zn (n j))/(θ-η j)+((θ+η j)/(θ-η j)-1))*U j+
     (2*τ/(θ-η j)+(2-2*((θ-η j)/(θ+η j/8))))*A j+
     4*(1/zn (n j))*H+32*zB (-H/2)):
   zv (fun j=>D j/(U j+A j+1)) zG (𝓝 0):=by
 have hlamT: zv (fun j=>1/zn (n j)) zG (𝓝 0):=
   zX.div_atTop (JQ.comp hn)
 apply Wj.mpr
 constructor
 · intro a ha
   exact zH fun j=>ha.trans_le (div_nonneg (hD j) (by linarith [hU j,hA j]))
 · intro ε hε
   let τ:=min 1 (ε*θ/16)
   have hτ: 0<τ:=lt_min (by norm_num) (by positivity)
   have hτ1: τ<=1:=JV _ _
   have hτb: 2*τ/θ<=ε/8:=by
    apply (ji hθ).mpr
    have:=wa (1:xR) (ε*θ/16)
    dsimp [τ] at ⊢
    linarith
   have htExp: zv (fun H: xR=>32*zB (-H/2)) zG (𝓝 0):=by
    have hd: zv (fun H: xR=>H/2) zG zG:=by
     simpa only [jK,mul_comm,id_eq,one_mul] using
       (tendsto_const_mul_atTop_of_pos (by norm_num: (0:xR)<1/2)).mpr tendsto_id
    simpa only [jk,neg_div,mul_zero] using
     (Real.tendsto_exp_neg_atTop_nhds_zero.comp hd).const_mul 32
   obtain ⟨H,hH,hHb⟩ :=(z1 (0:xR) |>.and (htExp.eventually (jW (show (0:xR)<ε/8 by linarith)))).exists
   let a:=fun j=>2*(1/zn (n j))/τ^2+2*(1/zn (n j))/(θ-η j)+((θ+η j)/(θ-η j)-1)
   let b:=fun j=>2*τ/(θ-η j)+(2-2*((θ-η j)/(θ+η j/8)))
   let e:=fun j=>4*(1/zn (n j))*H+32*zB (-H/2)
   have hθm: zv (fun j=>θ-η j) zG (𝓝 θ):=by
    simpa using (zX (x:=θ)).sub hη
   have hθp: zv (fun j=>θ+η j) zG (𝓝 θ):=by
    simpa using (zX (x:=θ)).add hη
   have hθp8: zv (fun j=>θ+η j/8) zG (𝓝 θ):=by
    simpa using (zX (x:=θ)).add (hη.div_const 8)
   have ha: zv a zG (𝓝 0):=by
    have ha1: zv (fun j=>2*(1/zn (n j))/τ^2) zG (𝓝 0):=by
     simpa using (hlamT.const_mul 2).div_const (τ^2)
    have ha2: zv (fun j=>2*(1/zn (n j))/(θ-η j)) zG (𝓝 0):=by
     convert (hlamT.const_mul 2).div hθm hθ.ne' using 1
     · ext j
       rfl
     · simp
    have ha3: zv (fun j=>(θ+η j)/(θ-η j)-1) zG (𝓝 0):=by
     simpa [hθ.ne',Ww] using (hθp.div hθm hθ.ne').sub (zX (x:=1))
    simpa [a] using (ha1.add ha2).add ha3
   have hb: zv b zG (𝓝 (2*τ/θ)):=by
    have hb1:=(zX (x:=2*τ)).div hθm hθ.ne'
    have hb2: zv (fun j=>2-2*((θ-η j)/(θ+η j/8))) zG (𝓝 0):=by
     simpa [hθ.ne',Ww] using (zX (x:=(2:xR))).sub ((hθm.div hθp8 hθ.ne').const_mul 2)
    simpa [b,Ww] using hb1.add hb2
   have he: zv e zG (𝓝 (32*zB (-H/2))):=by
    simpa [e] using ((hlamT.const_mul 4).mul_const H).add (zX (x:=32*zB (-H/2)))
   have hlt: 2*τ/θ+32*zB (-H/2)<ε:=by linarith
   have hsum:=(ha.add hb |>.add he).eventually (jW (by simpa using hlt))
   filter_upwards [hbound τ H hτ hτ1 hH,hsum,hη.eventually (jW hθ),
    (JQ.comp hn).eventually (Jo (0:xR))] with j hj hjlt hjη hjlog
   have ha0: 0<=a j:=by
    have hr: 1<=(θ+η j)/(θ-η j):=(one_le_div (sub_pos.mpr hjη)).mpr (by linarith [hη0 j])
    dsimp [a]
    positivity
   have hb0: 0<=b j:=by
    have hr: (θ-η j)/(θ+η j/8)<=1:=(div_le_one (by linarith [hη0 j]: 0<θ+η j/8)).mpr (by linarith [hη0 j])
    have hr0: 0<=2-2*((θ-η j)/(θ+η j/8)):=by linarith
    dsimp [b]
    positivity
   have he0: 0<=e j:=by dsimp [e]; positivity
   have hden: 0<U j+A j+1:=by linarith [hU j,hA j]
   have hupper: D j<=(a j+b j+e j)*(U j+A j+1):=by
    have hj' : D j<=a j*U j+b j*A j+e j:=by
     simpa only [a,b,e,add_assoc] using hj
    nlinarith only [hj',hU j,hA j,ha0,hb0,he0,mul_nonneg ha0 (hA j),mul_nonneg hb0 (hU j),mul_nonneg he0 (hU j),mul_nonneg he0 (hA j)]
   exact (ji hden).mpr hupper |>.trans_lt hjlt
end WeakPinned

namespace WeakPinned
open Filter
open scoped Topology
open Zi
variable (V: ℕ → Type u1) (I: ℕ → Type u2) (K: ℕ → Type u3) [∀ j,zk (V j)] [∀ j,zk (I j)] [∀ j,zi (V j)]
 [∀ j,Field (K j)] [∀ j,zD (K j)]
variable (G: ∀ j,Core.YF (V j) (I j)) (θ γ c: xR) (η: ℕ → xR)
 (Z1 Z2: ∀ j,V j → K j) (Yc: ∀ j,zg (Z1 j)) (Yd: ∀ j,zg (Z2 j))

theorem arithmetic_small_overlap_rate (hθ: 0<θ)
  (hn: zv (fun j=>(za (V j): xR)) zG zG)
  (hη: zv η zG (𝓝 0)) (hη0: ∀ j,0<=η j)
  (hG: ∀ j,Ys (V j) (I j) (G j) θ γ c (η j))
  (t: ∀ j,I j → K j)
  (ht: ∀ j e y,y ∈ (G j).targets e →
   (Z1 j ((G j).source e)-Z1 j y)*(Z2 j ((G j).source e)-Z2 j y)=t j e):
  zv (fun j=>Qw (Z1 j) (Z2 j) (Yc j) (Yd j) c/
   (YB (Z1 j) (Z2 j) (Yc j) (Yd j)+Yv (Z1 j) (Z2 j) (Yc j) (Yd j)+1))
   zG (𝓝 0):=by
 apply small_overlap_rate (fun j=>(za (V j):xR)) η _ _ _ θ hθ hn hη hη0
  (fun j=>ZK _ _ _ _) (fun j=>Ze _ _ _ _)
  (fun j=>zbH _ _ _ _ c)
 intro τ H hτ hτ1 hH
 filter_upwards [hη.eventually (jW hθ),
  (JQ.comp hn).eventually (z1 (2:xR)),
  hn.eventually (z1 (2/τ))] with j hjη hjlog hjn
 have hlog: 0<=1/zn (za (V j):xR):=by positivity
 have hlog2: 1/zn (za (V j):xR)<=1/2:=by
  exact wr (by norm_num) hjlog
 have hτn: 2<=τ*(za (V j):xR):=by
  have:=(ji hτ).mp hjn
  nlinarith
 exact (hG j).arithmetic_small_overlap (Z1 j) (Z2 j) (Yc j) (Yd j) hjη (hη0 j)
  (t j) (ht j) τ H hlog hlog2 hτ hτ1 hτn hH

end WeakPinned

namespace WeakPinned.Core.YF
open scoped BigOperators
open Yq
variable {V: Type u4} {I: Type u5} [zk V] [zk I] [zi V]
variable (G: YF V I)

def Yw (T: xR) (y: V): xR:=if T<=((G.Z2 y).card:xR) then G.Yu y else 0

def Yy (T: xR) (y: V): zd V:=if T<=((G.Z2 y).card:xR) then G.Z2 y else zb

omit [zk I] in
lemma Qh (T: xR) (y: V): 0<=G.Yw T y:=by
 unfold Yw Yu Yr
 split_ifs<;>positivity

omit [zk I] in
lemma retainedWeight_le (T: xR) (y: V): G.Yw T y<=G.Yu y:=by
 unfold Yw
 split_ifs
 · exact le_rfl
 · unfold Yu Yr; positivity

omit [zk I] in
lemma zbQ (T: xR) (hG: 0<G.Yr): (∑ y,G.Yw T y)<=1:=by
 rw [← G.zdF hG]
 exact zf (fun y _=>G.retainedWeight_le T y)

omit [zk I] in
lemma zbf (T: xR) (hT: T<=za V) (y: V): T<=((G.Yy T y).card:xR):=by
 unfold Yy
 split_ifs with h
 · exact h
 · simpa using hT

omit [zk I] in
lemma zdh (T M: xR) (hdom: ∀ x y,G.YJ x y<=M*YG zb x y)
   (hn: 2<=za V) (x: V):
   (∑ y,G.Yw T y*Yp (G.Yy T y) x)<=M*Yp zb x:=by
 refine le_trans (zf (fun y _=> ?_)) (G.incoming_domination M hdom hn x)
 unfold Yw Yy
 split_ifs
 · exact le_rfl
 · simp only [zero_mul]
   unfold Yu Yr Yp
   split_ifs<;>positivity
end WeakPinned.Core.YF

namespace WeakPinned
open Filter Yq Zi
open scoped Topology BigOperators
variable {V: ℕ → Type u6} {I: ℕ → Type u7} {K: ℕ → Type u8} [∀ j,zk (V j)] [∀ j,zk (I j)] [∀ j,zi (V j)]
 [∀ j,Field (K j)] [∀ j,zD (K j)]
variable (G: ∀ j,Core.YF (V j) (I j)) (θ γ c: xR) (η: ℕ → xR)
 (Z1 Z2: ∀ j,V j → K j) (Yc: ∀ j,zg (Z1 j)) (Yd: ∀ j,zg (Z2 j))

lemma Ys.zbR {V: Type u9} {I: Type u10} [zk V] [zk I] [zi V]
  {G: Core.YF V I} {θ γ c η: xR} (h: Ys V I G θ γ c η) (hθ: 0<θ)
  (hη: η<=θ/2) (x y: V): G.YJ x y<=(2/θ)*YG zb x y:=by
 have hh: η<θ:=by linarith
 refine (h.zeQ hh x y).trans (zs ?_ (by
  unfold YG
  split_ifs
  · have hn: (2:xR)<=za V:=by exact_mod_cast h.card_ge
    simp only [zN]
    exact div_nonneg (by norm_num) (mul_nonneg (by positivity) (by linarith))
  · exact le_rfl))
 apply (J0 (by linarith: 0<θ-η) hθ).mpr
 linarith

def zaJ (j: ℕ): xR:=Ya (totalMass (Z1 j) (Z2 j) (Yc j) (Yd j))
 (Yk (G j).Ye (G j).targets ((za (V j):xR)^(1-c)))

def zer (j: ℕ): xR:=Ya (totalMass (Z1 j) (Z2 j) (Yc j) (Yd j))
 (Yk ((G j).Yw ((za (V j):xR)^γ))
  ((G j).Yy ((za (V j):xR)^γ)) ((za (V j):xR)^(1-c)))

theorem Qx (hθ: 0<θ) (hγ: 0<γ) (hγ1: γ<1) (hcγ: c<γ)
   (hn: zv (fun j=>(za (V j):xR)) zG zG)
   (hη: zv η zG (𝓝 0)) (hη0: ∀ j,0<=η j) (hηb: ∀ j,η j<=θ/2)
   (hG: ∀ j,Ys (V j) (I j) (G j) θ γ c (η j))
   (t: ∀ j,I j → K j) (ht: ∀ j e y,y ∈ (G j).targets e →
     (Z1 j ((G j).source e)-Z1 j y)*(Z2 j ((G j).source e)-Z2 j y)=t j e):
   zv (fun j=>zaJ G c Z1 Z2 Yc Yd j/
     (YB (Z1 j) (Z2 j) (Yc j) (Yd j)+Yv (Z1 j) (Z2 j) (Yc j) (Yd j)+1)) zG (𝓝 0)∧
   zv (fun j=>zer G γ c Z1 Z2 Yc Yd j/
     (YB (Z1 j) (Z2 j) (Yc j) (Yd j)+Yv (Z1 j) (Z2 j) (Yc j) (Yd j)+1)) zG (𝓝 0):=by
 have hsmall:=arithmetic_small_overlap_rate V I K G θ γ c η Z1 Z2 Yc Yd hθ hn hη hη0 hG t ht
 have hηlt (j): η j<θ:=by linarith [hηb j]
 have hpos (j): 0<(G j).Yr:=(hG j).W4 (hηlt j)
 have hdom (j x y):=(hG j).zbR hθ (hηb j) x y
 constructor
 · exact zbI Z1 Z2 Yc Yd (fun j=>(G j).Ye) (fun j=>(G j).targets)
     γ c (2/θ) hγ hγ1 hcγ (hcγ.trans hγ1) (by positivity) hn
     (fun j=>(G j).YL) (fun j=>(G j).Zn (hpos j) |>.le)
     (zH fun j e=>(hG j).fiber e |>.le)
     (zH fun j x=>(G j).zbe _ (hdom j) (hG j).card_ge x) hsmall
 · apply zbI Z1 Z2 Yc Yd
     (fun j=>(G j).Yw ((za (V j):xR)^γ))
     (fun j=>(G j).Yy ((za (V j):xR)^γ)) γ c (2/θ)
     hγ hγ1 hcγ (hcγ.trans hγ1) (by positivity) hn
     (fun j y=>(G j).Qh _ y)
     (fun j=>(G j).zbQ _ (hpos j)) _ _ hsmall
   · apply zH
     intro j y
     apply (G j).zbf
     have hn1: (1:xR)<=za (V j):=by exact_mod_cast (by have:=(hG j).card_ge; omega: 1<=za (V j))
     simpa only [Jv] using z7 hn1 hγ1.le
   · exact zH fun j x=>(G j).zdh _ _ (hdom j) (hG j).card_ge x

end WeakPinned

end OAI
end

section
namespace OAI

universe u1 u2 u3 u4 u5 u6 u7 u8 u9 u10

open NumberField
open scoped BigOperators
open MeasureTheory
open scoped Topology
open MeasureTheory
open scoped Topology ENNReal
open MeasureTheory NumberField
open scoped BigOperators
open scoped BigOperators
open MeasureTheory
open Filter
open scoped Topology
open scoped BigOperators
open Filter
open scoped Topology

namespace WeakPinned.Yq
open scoped BigOperators
variable {P: Type u1} {I: Type u2} [zk P] [zi P] [zk I]

lemma cell_second_moment (w: I → xR) (B: I → zd P) (T M κ: xR)
    (hw: ∀ i,0<=w i) (hW: (∑ i,w i)<=1) (hT: 1<=T) (hκ: 0<=κ)
    (hk: ∀ i,2/((B i).card:xR)<=κ)
    (hdom: ∀ x,(∑ i,w i*Yp (B i) x)<=M*Yp zb x) (C: zd P):
    (∑ i,w i*(Yb (B i) C)^2)<=
      2*Yk w B T C+4*Yj zb C+κ*M*Yb zb C:=by
  have hmean:=zcY w B C M hdom
  have hm: 0<=M*Yb zb C:=(zq (fun i _=>mul_nonneg (hw i) (Y0 _ _))).trans hmean
  unfold Yk
  split_ifs with hlarge
  · have hmC: 2<=C.card:=by have: (1:xR)<C.card:=hT.trans_lt hlarge; exact_mod_cast this
    have hcomp:=(Z4 C hmC).1
    have hb: (∑ i,w i*(Yb zb C)^2)<=(Yb zb C)^2:=by
      rw [← zz]
      nlinarith [sq_nonneg (Yb zb C)]
    have hh: (∑ i,w i*(Yb (B i) C)^2)<=
        2*(∑ i,w i*(Yb (B i) C-Yb zb C)^2)+
        2*(∑ i,w i*(Yb zb C)^2):=by
      simp only [zl,← zh]
      apply zf
      intro i _
      have h:=zc (show (Yb (B i) C)^2<=
        2*(Yb (B i) C-Yb zb C)^2+2*(Yb zb C)^2 by
          nlinarith [sq_nonneg (Yb (B i) C-2*Yb zb C)]) (hw i)
      nlinarith
    nlinarith [mul_nonneg hκ hm]
  · have hh: (∑ i,w i*(Yb (B i) C)^2)<=
        (∑ i,w i*(if 2/((B i).card:xR)<=Yb (B i) C then (Yb (B i) C)^2 else 0))+
        κ*(∑ i,w i*Yb (B i) C):=by
      simp only [zl,← zh]
      apply zf
      intro i _
      split_ifs with hi
      · nlinarith [mul_nonneg hκ (mul_nonneg (hw i) (Y0 (B i) C))]
      · have hp: Yb (B i) C<=κ:=(le_of_lt (jo hi)).trans (hk i)
        have h:=zc hp (mul_nonneg (hw i) (Y0 (B i) C))
        nlinarith
    have hκmean:=zc hmean hκ
    nlinarith [Zv zb C]


lemma small_mass_qCell {w: I → xR} {B: I → zd P} (src: I → P) (T δ: xR)
  (hw: ∀ i,0<=w i) (hδ: 0<δ) (hk: ∀ i,2/((B i).card:xR)<=2*δ)
  (C: zd P) (hC: Yb zb C<=δ):
  (∑ i,w i*(if src i ∈ C then Yb (B i) C else 0))<=
    (∑ i,w i*(if src i ∈ C∧Yb (B i) C<2*δ then Yb (B i) C else 0))+
    (2/δ)*Yk w B T C:=by
 let err:=fun i=>if T<C.card then (Yb (B i) C-Yb zb C)^2
  else (1/2)*(if 2/((B i).card:xR)<=Yb (B i) C then (Yb (B i) C)^2 else 0)
 have he: Yk w B T C=∑ i,w i*err i:=by
  unfold Yk err
  split_ifs<;>simp only [zl]
  apply ze rfl
  intro i _
  ring
 have hnon (i): 0<=err i:=by dsimp [err]; split_ifs<;>positivity
 have hpoint (i): (if src i ∈ C then Yb (B i) C else 0)<=
    (if src i ∈ C∧Yb (B i) C<2*δ then Yb (B i) C else 0)+(2/δ)*err i:=by
  by_cases hs: src i ∈ C
  · by_cases hsmall: Yb (B i) C<2*δ
    · simp only [hs,hsmall,true_and,ite_true]
      exact jn (mul_nonneg (by positivity) (hnon i))
    · have hp2: 2*δ<=Yb (B i) C:=jR hsmall
      simp only [hs,hsmall,true_and,ite_true,ite_false,zero_add]
      rw [show (2/δ)*err i=2*err i/δ by ring]
      apply (jE hδ).mpr
      dsimp [err]
      split_ifs with hl hp
      · have hd: δ<=Yb (B i) C-Yb zb C:=by linarith
        have hp:=Y0 (B i) C
        nlinarith [mul_nonneg (by linarith: 0<=Yb (B i) C-2*Yb zb C)
         (by linarith: 0<=Yb (B i) C-Yb zb C),
         mul_nonneg hp (sub_nonneg.mpr hd)]
      · nlinarith [mul_nonneg (Y0 (B i) C)
         (by linarith: 0<=Yb (B i) C-δ)]
      · exact wW (hp ((hk i).trans hp2))
  · simp only [hs,false_and,ite_false,zero_add]
    exact mul_nonneg (by positivity) (hnon i)
 rw [he,zl,← zh]
 apply zf
 intro i _
 have hh:=zc (hpoint i) (hw i)
 convert hh using 1; ring

end WeakPinned.Yq

namespace WeakPinned.Yn.Yi
open MeasureTheory
open scoped BigOperators
variable {P: Type u3} [zk P] [zi P] (d: Yi P)

lemma zbS (r: xR) (x: P):
   x ∈ d.zbA r ↔ za P<2*(d.cell r x).card:=by
 constructor
 · intro hx
   obtain ⟨C,hC,hx⟩ :=j8.mp hx
   have hc:=(d.mem_giants r C).mp hC
   simpa only [d.WR hc.1 hx] using hc.2
 · intro hx
   have hc: d.cell r x ∈ d.Y7 r:=(d.mem_giants r _).mpr ⟨d.W5 _ _,hx⟩
   rw [d.zcI hc]
   exact d.self_mem_cell r x

lemma mem_giant_exists (r: xR) (x: P):
   x ∈ d.zbA r ↔ ∃ C: zd P,za P<2*C.card∧ ∀ y ∈ C,d.share r x y:=by
 rw [d.zbS]
 constructor
 · intro hc
   exact ⟨d.cell r x,hc,fun y hy=>(d.mem_cell r x y).mp hy⟩
 · rintro ⟨C,hc,hs⟩
   have hsub: C ⊆ d.cell r x:=fun y hy=>(d.mem_cell r x y).mpr (hs y hy)
   have:=z0 hsub
   omega

lemma mem_giant_mono {r t: xR} (htr: t<=r) {x: P} (hx: x ∈ d.zbA r): x ∈ d.zbA t:=by
 rw [d.zbS] at hx ⊢
 have:=z0 (d.zdu htr x)
 omega

lemma isClosed_mem_giant (x: P): wV {r: xR | x ∈ d.zbA r} :=by
 simp_rw [d.mem_giant_exists,qy]
 apply Jx
 intro C
 simp only [wg]
 apply w1
 · by_cases h: za P<2*C.card<;>simp [h]
 · simp_rw [J3]
   apply JX
   intro y
   apply JX
   intro hy
   by_cases hxy: x=y
   · simp [share,hxy]
   · simp only [share,hxy,false_or]
     exact isClosed_le Wf qO

lemma mem_giant_low (hn: 2<=za P) (x: P): x ∈ d.zbA (-d.radius):=by
 rw [d.zbS,d.zaX le_rfl,zN]
 omega

lemma ze8 (hn: 2<=za P) {r: xR} {x: P} (hx: x ∈ d.zbA r): r<=d.M:=by
  obtain ⟨C,hC,_⟩ :=j8.mp hx
  exact (d.zbC hn r).mp ⟨C,hC⟩


def zb1 (x: P): xR:=sSup {r: xR | x ∈ d.zbA r}

lemma zes (hn: 2<=za P) (x: P) (r: xR):
  x ∈ d.zbA r ↔ r<=d.zb1 x:=by
 have hne: Wt {t: xR | x ∈ d.zbA t} :=⟨-d.radius,d.mem_giant_low hn x⟩
 have hbd: WC {t: xR | x ∈ d.zbA t} :=⟨d.M,fun t ht=>d.ze8 hn ht⟩
 exact ⟨fun hx=>le_csSup hbd hx,fun hr=>d.mem_giant_mono hr ((d.isClosed_mem_giant x).csSup_mem hne hbd)⟩

lemma zdG (hn: 2<=za P) (x: P): d.zb1 x<=d.M:=
 d.ze8 hn ((d.zes hn x _).mpr le_rfl)

lemma zcm (hn: 2<=za P) (x: P):
  (fun r=>d.Yf r x)=(Jc (d.zb1 x) d.M).indicator (fun _=>(1:xR)):=by
 funext r
 simp only [Yf,d.zbC hn,d.zes hn,not_le,qV,wv]
 congr 1
 exact propext and_comm

lemma zet {a b: xR} (hab: a<=b):
  (∫ r: xR,(Jc a b).indicator (fun _=>(1:xR)) r)=b-a:=by
 rw [j5 jP,jT]
 simp [zm.real,Jm,jq (sub_nonneg.mpr hab)]

lemma zdi (hn: 2<=za P) (x: P): d.Yh x=d.M-d.zb1 x:=by
 unfold Yh
 rw [d.zcm hn x,zet (d.zdG hn x)]

lemma zeR (hn: 2<=za P) (x y: P):
    (fun r=>d.Yf r x*d.Yf r y)=
      (Jc (max (d.zb1 x) (d.zb1 y)) d.M).indicator (fun _=>(1:xR)):=by
  funext r
  rw [congrFun (d.zcm hn x) r,congrFun (d.zcm hn y) r]
  simp only [qV,wv,max_lt_iff]
  split_ifs<;>simp_all


lemma min_potential (hn: 2<=za P) (x y: P):
  min (d.Yh x) (d.Yh y)= ∫ r,d.Yf r x*d.Yf r y:=by
 rw [d.zeR hn x y,zet (max_le (d.zdG hn x) (d.zdG hn y)),
  d.zdi hn x,d.zdi hn y]
 exact min_sub_sub_left d.M (d.zb1 x) (d.zb1 y)

end WeakPinned.Yn.Yi

open MeasureTheory
open scoped BigOperators
namespace WeakPinned.zbg
variable {P: Type u4} [zk P]

def step (a: xR): xR → xR:=(Jc 0 a).indicator (fun _=>1)

lemma zc3 (a: xR): zx (step a):=by
 rw [step,jQ jP]
 exact jY (by rw [Jm]; exact jA)

lemma step_mul (a b: xR): (fun r=>step a r*step b r)=step (min a b):=by
 funext r
 simp only [step,qV,wv,le_min_iff]
 split_ifs<;>simp_all

lemma integral_step (a: xR) (ha: 0<=a): (∫ r,step a r)=a:=by
 rw [step,j5 jP]
 simp [jT,zm.real,Jm,jq ha]

def tail (p a: P → xR) (r: xR): xR:= ∑ x,p x*step (a x) r

def energy (p a b: P → xR): xR:= ∑ x,∑ y,p x*p y*min (a x) (b y)

lemma zft (p a b: P → xR):
  (fun r=>tail p a r*tail p b r)=fun r=> ∑ x,∑ y,(p x*p y)*step (min (a x) (b y)) r:=by
 funext r
 simp only [tail]
 rw [zz]
 simp only [zl]
 apply ze rfl
 intro x _
 apply ze rfl
 intro y _
 rw [← congrFun (step_mul (a x) (b y)) r]
 ring

lemma WW (p a b: P → xR): zx (fun r=>tail p a r*tail p b r):=by
 rw [zft]
 exact zt _ fun x _=>zt _ fun y _=>
  (zc3 _).const_mul _

lemma zc4 (p a b: P → xR) (ha: ∀ x,0<=a x) (hb: ∀ x,0<=b x):
  energy p a b= ∫ r,tail p a r*tail p b r:=by
 rw [zft,zK _ (fun x _=>zt _ fun y _=>(zc3 _).const_mul _)]
 simp_rw [zK _ (fun y _=>(zc3 _).const_mul _),zI]
 simp only [integral_step _ (le_min (ha _) (hb _)),energy]

lemma zfu (p a b: P → xR) (ha: ∀ x,0<=a x) (hb: ∀ x,0<=b x):
  2*energy p a b<=energy p a a+energy p b b:=by
 rw [zc4 p a b ha hb,zc4 p a a ha ha,zc4 p b b hb hb]
 rw [← zI,← integral_add (WW p a a) (WW p b b)]
 apply integral_mono ((WW p a b).const_mul 2)
  ((WW p a a).add (WW p b b))
 intro r
 simp only [jB]
 nlinarith [sq_nonneg (tail p a r-tail p b r)]

lemma min_add_four (a b c d: xR) (ha: 0<=a) (hb: 0<=b) (hc: 0<=c) (hd: 0<=d):
  min (a+b) (c+d)<=min a c+min a d+min b c+min b d:=by
 simp only [min_def]
 split_ifs<;>linarith

lemma energy_sum (p a b: P → xR) (hp: ∀ x,0<=p x) (ha: ∀ x,0<=a x) (hb: ∀ x,0<=b x):
  energy p (a+b) (a+b)<=2*(energy p a a+energy p b b):=by
 have hh: energy p (a+b) (a+b)<=energy p a a+energy p a b+energy p b a+energy p b b:=by
  unfold energy
  simp only [← zh]
  apply zf
  intro x _
  apply zf
  intro y _
  have h:=zc (min_add_four (a x) (b x) (a y) (b y) (ha x) (hb x) (ha y) (hb y))
   (mul_nonneg (hp x) (hp y))
  simpa only [jB,mul_add] using h
 nlinarith [zfu p a b ha hb,zfu p b a hb ha]
end WeakPinned.zbg

namespace WeakPinned.Yn.Yi
open MeasureTheory
open scoped BigOperators
variable {P: Type u5} [zk P] [zi P]
variable (d: Yi P)

def Zk (p: P → xR) (r: xR): xR:= ∑ x,p x*d.Yf r x

lemma QQ (hn: 2<=za P) (x y: P):
  zx (fun r=>d.Yf r x*d.Yf r y):=by
 rw [d.zeR hn x y,jQ jP]
 exact jY (by rw [Jm]; exact jA)

lemma zdH (p: P → xR) (r: xR):
  (d.Zk p r)^2= ∑ x,∑ y,p x*p y*(d.Yf r x*d.Yf r y):=by
 unfold Zk
 rw [pow_two,zz]
 simp only [zl]
 apply ze rfl
 intro x _
 apply ze rfl
 intro y _
 ring

lemma zd2 (hn: 2<=za P) (p: P → xR):
  zbg.energy p d.Yh d.Yh= ∫ r,(d.Zk p r)^2:=by
 simp only [d.zdH]
 rw [zK _ (fun x _=>zt _ fun y _=>(d.QQ hn x y).const_mul _)]
 simp_rw [zK _ (fun y _=>(d.QQ hn _ y).const_mul _),zI]
 simp only [zbg.energy,d.min_potential hn]



theorem iid_min_two_potentials (d' : Yi P) (hn: 2<=za P)
  (p: P → xR) (hp: ∀ x,0<=p x):
  (∑ x,∑ y,p x*p y*min (d.Yh x+d'.Yh x) (d.Yh y+d'.Yh y))<=
   2*((∫ r,(d.Zk p r)^2)+(∫ r,(d'.Zk p r)^2)):=by
 rw [← d.zd2 hn p,← d'.zd2 hn p]
 exact zbg.energy_sum p d.Yh d'.Yh hp d.Zu d'.Zu
end WeakPinned.Yn.Yi

namespace WeakPinned.Yn.Yi
open MeasureTheory Yq
open scoped BigOperators
variable {P: Type u6} {I: Type u7} [zk P] [zi P] [zk I]
variable (d: Yi P)

lemma outsideMass_prob (B: zd P) {r: xR} {G: zd P} (hG: G∈d.Y7 r):
  d.Zk (Yp B) r=Yb B Gᶜ:=by
 have hne: (d.Y7 r).Nonempty:=⟨G,hG⟩
 have he (x): Yp B x*d.Yf r x=if x∈Gᶜ then Yp B x else 0:=by
  simp only [Yf,hne,d.zcI hG,true_and]
  by_cases hx: x∈G<;>simp [hx]
 simp only [Zk,he,Jt,z5,ZY]

lemma outsideMass_zero (p: P → xR) {r: xR} (hG: ¬(d.Y7 r).Nonempty): d.Zk p r=0:=by
 simp [Zk,Yf,hG]

lemma sumCells_nonneg (f: zd P → xR) (hf: ∀ C,0<=f C) (r: xR): 0<=d.Z8 f r:=by
 rw [d.za2]
 exact zq (fun C _=>mul_nonneg (by unfold count; positivity) (hf C))

lemma complement_le_sumCells (f: zd P → xR) (hf: ∀ C,0<=f C) {r: xR} {G: zd P}
  (hG: G∈d.Y7 r): f Gᶜ<=d.Z8 f r:=by
 have hs: d.Y7 r={G} :=Wn fun C=>by
  simp only [JA]
  exact ⟨fun hC=>d.zcF hC hG,fun h=>h ▸ hG⟩
 rw [d.zdD,hs,Ja]
 exact qL (zq (fun C _=>by split_ifs<;>simp_all only [le_refl]))

lemma outside_square_bound (w: I → xR) (B: I → zd P) (T M κ: xR)
   (hw: ∀ i,0<=w i) (hW: (∑ i,w i)<=1) (hT: 1<=T) (hκ: 0<=κ)
   (hk: ∀ i,2/((B i).card:xR)<=κ)
   (hdom: ∀ x,(∑ i,w i*Yp (B i) x)<=M*Yp zb x) (r: xR):
   (∑ i,w i*(d.Zk (Yp (B i)) r)^2)<=
    d.Z8 (fun C=>2*Yk w B T C+4*Yj zb C) r+
    κ*M*d.Zk (Yp zb) r:=by
 have hf (C: zd P): 0<=2*Yk w B T C+4*Yj zb C:=
   add_nonneg (mul_nonneg (by norm_num) (Zf w B T hw C))
    (mul_nonneg (by norm_num) (Zv _ _))
 by_cases hg: (d.Y7 r).Nonempty
 · obtain ⟨G,hG⟩ :=hg
   simp_rw [d.outsideMass_prob _ hG]
   exact (cell_second_moment w B T M κ hw hW hT hκ hk hdom Gᶜ).trans
    (add_le_add (d.complement_le_sumCells _ hf hG) le_rfl)
 · simp only [d.outsideMass_zero _ hg,zero_pow (by norm_num: 2≠0),mul_zero,jd,add_zero]
   exact d.sumCells_nonneg _ hf r

lemma zav (hn: 2<=za P) (p: P → xR):
  zx (fun r=>(d.Zk p r)^2):=by
 simp only [d.zdH]
 exact zt _ fun x _=>zt _ fun y _=>
  (d.QQ hn x y).const_mul _

lemma integral_outsideMass (hn: 2<=za P) (p: P → xR):
  (∫ r,d.Zk p r)=∑ x,p x*d.Yh x:=by
 simp only [Zk]
 rw [zK _ (fun x _=>(d.Y5 hn x).const_mul _)]
 simp only [zI,Yh]

theorem zbo (hn: 2<=za P)
  (w: I → xR) (B: I → zd P) (T M κ: xR)
  (hw: ∀ i,0<=w i) (hW: (∑ i,w i)<=1) (hT: 1<=T) (hκ: 0<=κ)
  (hB: ∀ i,2<=(B i).card) (hk: ∀ i,2/((B i).card:xR)<=κ)
  (hdom: ∀ x,(∑ i,w i*Yp (B i) x)<=M*Yp zb x):
  (∑ i,w i*(∫ r,(d.Zk (Yp (B i)) r)^2))<=
    2*Ya d.mass (Yk w B T)+
    4*Ya d.mass (Yj zb)+
    κ*M*(∑ x,Yp zb x*d.Yh x):=by
 let f:=fun C=>2*Yk w B T C+4*Yj zb C
 have hf: ∀ C,C.card<=1 → f C=0:=by
  intro C hC
  simp [f,zaz w B T hT hB C hC,QO zb C hC]
 have hi1: zx (fun r=> ∑ i,w i*(d.Zk (Yp (B i)) r)^2):=
  zt _ (fun i _=>(d.zav hn _).const_mul _)
 have hi2: zx (fun r=>d.Z8 f r):=d.zac hn f hf
 have hi3: zx (fun r=>κ*M*d.Zk (Yp zb) r):=
  (zt _ (fun x _=>(d.Y5 hn x).const_mul _)).const_mul _
 have hh:=integral_mono hi1 (hi2.add hi3) (d.outside_square_bound w B T M κ hw hW hT hκ hk hdom)
 simp only [jB] at hh
 rw [zK _ (fun i _=>(d.zav hn _).const_mul _),
  integral_add hi2 hi3,zI,d.integral_outsideMass hn _,d.Qv hn f hf] at hh
 try simp only [zI] at hh
 have he: (∑ C,d.mass C*f C)=
    2*Ya d.mass (Yk w B T)+4*Ya d.mass (Yj zb):=by
  simp only [Ya,f,mul_add,zh,zl]
  apply congrArg₂ (·+·)
  · apply ze rfl; intro C _; ring
  · apply ze rfl; intro C _; ring
 rwa [he] at hh

end WeakPinned.Yn.Yi

namespace WeakPinned.zbg
open scoped BigOperators
variable {P: Type u8} [zk P]

lemma energy_lower (p S L E: P → xR) (c: xR)
  (hp: ∀ x,0<=p x) (hsum: (∑ x,p x)=1)
  (hL: ∀ x,0<=L x)
  (hS: ∀ x,p x≠0 → S x=c+L x-E x):
  (∑ x,p x*S x)-(∑ x,p x*L x)-(∑ x,p x*|E x|)<=energy p S S:=by
 have hpair (x y: P):
    p x*p y*((S x+S y)/2-(L x+L y+|E x|+|E y|)/2)<=
     p x*p y*min (S x) (S y):=by
  by_cases hx: p x=0
  · simp [hx]
  by_cases hy: p y=0
  · simp [hy]
  apply zc _ (mul_nonneg (hp x) (hp y))
  have hxS:=hS x hx
  have hyS:=hS y hy
  apply le_min<;>linarith [hL x,hL y,q4 (E x),q4 (E y),neg_abs_le (E x),neg_abs_le (E y)]
 have hh:=zf (s:=zb) (fun x _=>
  zf (s:=zb) (fun y _=>hpair x y))
 change _<=energy p S S at hh
 have he: (∑ x,∑ y,p x*p y*((S x+S y)/2-(L x+L y+|E x|+|E y|)/2))=
    (∑ x,p x*S x)-(∑ x,p x*L x)-(∑ x,p x*|E x|):=by
  have hform (x y: P): p x*p y*((S x+S y)/2-(L x+L y+|E x|+|E y|)/2)=
     (p x*S x)*p y/2+p x*(p y*S y)/2-
     ((p x*L x)*p y/2+p x*(p y*L y)/2+(p x*|E x|)*p y/2+p x*(p y*|E y|)/2):=by ring
  simp_rw [hform,zy,zh,← jJ,
    ← zl,← zz,hsum,mul_one,one_mul]
  ring
 rwa [he] at hh
end WeakPinned.zbg

namespace WeakPinned.Yn.Yi
open MeasureTheory Yq
open scoped BigOperators
variable {P: Type u9} {I: Type u10} [zk P] [zi P] [zk I]

lemma min_upper_family (d d' : Yi P) (hn: 2<=za P)
  (w: I → xR) (B: I → zd P) (T M κ: xR)
  (hw: ∀ i,0<=w i) (hW: (∑ i,w i)<=1) (hT: 1<=T) (hκ: 0<=κ)
  (hB: ∀ i,2<=(B i).card) (hk: ∀ i,2/((B i).card:xR)<=κ)
  (hdom: ∀ x,(∑ i,w i*Yp (B i) x)<=M*Yp zb x):
  (∑ i,w i*zbg.energy (Yp (B i)) (d.Yh+d'.Yh) (d.Yh+d'.Yh))<=
   4*(Ya d.mass (Yk w B T)+Ya d'.mass (Yk w B T))+
   8*(Ya d.mass (Yj zb)+Ya d'.mass (Yj zb))+
   2*κ*M*(∑ x,Yp zb x*(d.Yh x+d'.Yh x)):=by
 have hm (i):=d.iid_min_two_potentials d' hn (Yp (B i))
  (fun x=>by unfold Yp; split_ifs<;>positivity)
 have hsum:=zf (s:=zb) (fun i _=>zc (hm i) (hw i))
 change (∑ i,w i*zbg.energy (Yp (B i)) (d.Yh+d'.Yh) (d.Yh+d'.Yh))<=_ at hsum
 have Yc:=d.zbo hn w B T M κ hw hW hT hκ hB hk hdom
 have Yd:=d'.zbo hn w B T M κ hw hW hT hκ hB hk hdom
 have hr: (∑ i,w i*(2*((∫ r,(d.Zk (Yp (B i)) r)^2)+
   (∫ r,(d'.Zk (Yp (B i)) r)^2))))=
   2*((∑ i,w i*(∫ r,(d.Zk (Yp (B i)) r)^2))+
   (∑ i,w i*(∫ r,(d'.Zk (Yp (B i)) r)^2))):=by
  simp only [zl,← zh]
  apply ze rfl; intro i _; ring
 rw [hr] at hsum
 simp only [mul_add,zh]
 linarith

lemma local_potential_fiber_bound (d d' : Yi P) (hn: 2<=za P)
  (w: I → xR) (B: I → zd P) (src: I → P) (t: I → xR) (T M κ: xR)
  (hw: ∀ i,0<=w i) (hW: (∑ i,w i)<=1) (hT: 1<=T) (hκ: 0<=κ)
  (hB: ∀ i,2<=(B i).card) (hk: ∀ i,2/((B i).card:xR)<=κ)
  (hsrc: ∀ i,src i∉B i)
  (hdom: ∀ x,(∑ i,w i*Yp (B i) x)<=M*Yp zb x):
  (∑ i,w i*∑ y,Yp (B i) y*(d.Yh y+d'.Yh y))<=
   4*(Ya d.mass (Yk w B T)+Ya d'.mass (Yk w B T))+
   8*(Ya d.mass (Yj zb)+Ya d'.mass (Yj zb))+
   2*κ*M*(∑ x,Yp zb x*(d.Yh x+d'.Yh x))+
   (∑ i,w i*∑ y,Yp (B i) y*(Yx d.mass (src i) y+Yx d'.mass (src i) y))+
   (∑ i,w i*∑ y,Yp (B i) y*|d.value (src i) y+d'.value (src i) y-t i|):=by
 have hp (i: I) (y: P): 0<=Yp (B i) y:=by unfold Yp; split_ifs<;>positivity
 have hL (dd: Yi P) (x y: P): 0<=Yx dd.mass x y:=by
  apply zq; intro C _
  exact mul_nonneg (dd.Y8 C) (by dsimp; split_ifs<;>norm_num)
 have hs (i: I) (y: P) (hy: Yp (B i) y≠0): y∈B i:=by
  by_contra hh; exact hy (by simp [Yp,hh])
 have hv (dd: Yi P) (i: I) (y: P) (hy: Yp (B i) y≠0):
   Yx dd.mass (src i) y=dd.YM (src i) y (fun he=>hsrc i (he ▸ hs i y hy)):=
  dd.zcd hn _ _ _
 have he (i: I):=zbg.energy_lower (Yp (B i))
  (d.Yh+d'.Yh)
  (fun y=>Yx d.mass (src i) y+Yx d'.mass (src i) y)
  (fun y=>d.value (src i) y+d'.value (src i) y-t i)
  (d.M+d'.M-d.Yh (src i)-d'.Yh (src i)-t i)
  (hp i) (Zw (B i) (z9.mp (by have:=hB i; omega)))
  (fun y=>add_nonneg (hL d _ _) (hL d' _ _)) (by
   intro y hy
   have hxy: src i≠y:=fun h=>hsrc i (h ▸ hs i y hy)
   have hx:=d.zaf hn (src i) y hxy
   have hx' :=d'.zaf hn (src i) y hxy
   rw [hv d i y hy,hv d' i y hy]
   simp only [jB]
   linarith)
 have hh:=zf (s:=zb) (fun i _=>zc (he i) (hw i))
 have hu:=min_upper_family d d' hn w B T M κ hw hW hT hκ hB hk hdom
 simp only [jB,mul_sub,zy] at hh
 linarith

end WeakPinned.Yn.Yi

end OAI
end

section
namespace OAI

universe u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
universe u13 u14 u15 u16

open NumberField
open scoped BigOperators
open MeasureTheory
open scoped Topology
open MeasureTheory
open scoped Topology ENNReal
open MeasureTheory NumberField
open scoped BigOperators
open scoped BigOperators
open MeasureTheory
open Filter
open scoped Topology
open scoped BigOperators
open Filter
open scoped Topology
open MeasureTheory
open scoped BigOperators

namespace WeakPinned.Zi
open Yn MeasureTheory Yq
open scoped BigOperators
variable {P: Type u1} [zk P] [zi P]
variable {K: Type u2} [Field K] [zD K]
variable (Z1 Z2: P → K) (Yc: zg Z1) (Yd: zg Z2)

def zbT: zd (JM K):=by
 classical
 exact Zs Z1 Yc ∪ Zs Z2 Yd

def average (f: Yi P → Yi P → xR): xR:=
 (∑ v: zC K,YH.Za v*
  ∫ ω,f (arch Z1 v ω) (arch Z2 v ω) ∂YT.YA)+
 (jI ℚ K: xR)⁻¹* ∑ v ∈ zbT Z1 Z2 Yc Yd,
  f (finite Z1 Yc v) (finite Z2 Yd v)

def YN (f: Yi P → Yi P → xR): Prop:=
 ∀ v: zC K,
  zx (fun ω=>f (arch Z1 v ω) (arch Z2 v ω)) YT.YA

lemma average_mono {f g: Yi P → Yi P → xR}
   (hi: YN Z1 Z2 f) (hj: YN Z1 Z2 g)
   (hfg: ∀ d d',f d d'<=g d d'):
   average Z1 Z2 Yc Yd f<=average Z1 Z2 Yc Yd g:=by
 classical
 apply add_le_add
 · apply zf
   intro v _
   exact zc (integral_mono (hi v) (hj v) (fun ω=>hfg _ _))
    (YH.zaP v)
 · apply zc _ (by positivity)
   exact zf (fun v _=>hfg _ _)

lemma Qp {f g: Yi P → Yi P → xR}
  (hi: YN Z1 Z2 f) (hj: YN Z1 Z2 g):
  average Z1 Z2 Yc Yd (fun d d' =>f d d'+g d d')=
   average Z1 Z2 Yc Yd f+average Z1 Z2 Yc Yd g:=by
 classical
 unfold average
 simp only [integral_add (hi _) (hj _),mul_add,zh]
 ring

lemma zb2 (f: Yi P → Yi P → xR) (c: xR):
  average Z1 Z2 Yc Yd (fun d d' =>c*f d d')=c*average Z1 Z2 Yc Yd f:=by
 classical
 unfold average
 simp only [zI,zl,mul_add]
 congr 1<;>apply ze rfl<;>intro v _<;>ring

lemma zd3 {J: Type u3} [zk J] (f: J → Yi P → Yi P → xR)
  (hi: ∀ j,YN Z1 Z2 (f j)):
  average Z1 Z2 Yc Yd (fun d d' => ∑ j,f j d d')=
   ∑ j,average Z1 Z2 Yc Yd (f j):=by
 classical
 unfold average
 simp_rw [zK _ (fun j _=>hi j _),zl]
 rw [zA,zA (s:=zbT Z1 Z2 Yc Yd)]
 simp only [zh]

lemma average_potential_left (hn: 2<=za P) (x: P):
  average Z1 Z2 Yc Yd (fun d _=>d.Yh x)=S Z1 Yc x:=by
 classical
 unfold average S
 congr 2
 exact za4 Yc hn _ qh x

lemma average_potential_right (hn: 2<=za P) (x: P):
  average Z1 Z2 Yc Yd (fun _ d' =>d'.Yh x)=S Z2 Yd x:=by
 classical
 unfold average S
 congr 2
 exact za4 Yd hn _ J9 x

lemma zd4 (hn: 2<=za P) (C: zd P):
  average Z1 Z2 Yc Yd (fun d _=>d.mass C)=Qg Z1 Yc C:=by
 classical
 unfold average Qg
 congr 2
 exact zc0 Yc hn _ qh C

lemma zdI (hn: 2<=za P) (C: zd P):
  average Z1 Z2 Yc Yd (fun _ d' =>d'.mass C)=Qg Z2 Yd C:=by
 classical
 unfold average Qg
 congr 2
 exact zc0 Yd hn _ J9 C

omit [zD K] in
include Yc in
lemma QX (hn: 2<=za P) (x: P):
  YN Z1 Z2 (fun d _=>d.Yh x):=
 fun v=>Yi.ZO (arch Z1 v) (Zl Z1 Yc v)
  (YI Z1 Yc v) hn x

omit [zD K] in
include Yd in
lemma QR (hn: 2<=za P) (x: P):
  YN Z1 Z2 (fun _ d' =>d'.Yh x):=
 fun v=>Yi.ZO (arch Z2 v) (Zl Z2 Yd v)
  (YI Z2 Yd v) hn x

omit [zD K] in
include Yc in
lemma Qq (hn: 2<=za P) (C: zd P):
  YN Z1 Z2 (fun d _=>d.mass C):=
 fun v=>Yi.Qf (arch Z1 v) (Zl Z1 Yc v)
  (YI Z1 Yc v) hn C

omit [zD K] in
include Yd in
lemma Qi (hn: 2<=za P) (C: zd P):
  YN Z1 Z2 (fun _ d' =>d'.mass C):=
 fun v=>Yi.Qf (arch Z2 v) (Zl Z2 Yd v)
  (YI Z2 Yd v) hn C

end WeakPinned.Zi

namespace WeakPinned.Zi
open Yn MeasureTheory Yq
open scoped BigOperators
variable {P: Type u4} [zk P] [zi P]
variable {K: Type u5} [Field K] [zD K]
variable (Z1 Z2: P → K) (Yc: zg Z1) (Yd: zg Z2)

omit Z1 Z2 Yc Yd in
def Z6 (p: P → xR) (d d' : Yi P): xR:= ∑ y,p y*(d.Yh y+d'.Yh y)
omit Z1 Z2 Yc Yd in
def Zd (q: zd P → xR) (d d' : Yi P): xR:=
 Ya d.mass q+Ya d'.mass q

omit [zD K] in
include Yc Yd in
lemma Qm (hn: 2<=za P) (p: P → xR):
  YN Z1 Z2 (Z6 p):=by
 intro v
 exact zt (s:=zb) (fun y _=>
  ((QX Z1 Z2 Yc hn y v).add
   (QR Z1 Z2 Yd hn y v)).const_mul (p y))

omit [zD K] in
include Yc Yd in
lemma ZZ (hn: 2<=za P) (q: zd P → xR):
  YN Z1 Z2 (Zd q):=by
 intro v
 exact (zt (s:=zb) (fun C _=>
   (Qq Z1 Z2 Yc hn C v).mul_const (q C))).add
  (zt (s:=zb) (fun C _=>
   (Qi Z1 Z2 Yd hn C v).mul_const (q C)))

lemma zaM (hn: 2<=za P) (p: P → xR):
  average Z1 Z2 Yc Yd (Z6 p)=∑ y,p y*Zo Z1 Z2 Yc Yd y:=by
 unfold Z6
 rw [zd3 Z1 Z2 Yc Yd _ (fun y v=>
  ((QX Z1 Z2 Yc hn y v).add
   (QR Z1 Z2 Yd hn y v)).const_mul (p y))]
 apply ze rfl
 intro y _
 rw [zb2,Qp Z1 Z2 Yc Yd
  (QX Z1 Z2 Yc hn y) (QR Z1 Z2 Yd hn y),
  average_potential_left Z1 Z2 Yc Yd hn,average_potential_right Z1 Z2 Yc Yd hn]
 rfl

lemma zcD (hn: 2<=za P) (q: zd P → xR):
  average Z1 Z2 Yc Yd (Zd q)=Ya (totalMass Z1 Z2 Yc Yd) q:=by
 have he: Zd q=(fun d d' => ∑ C,q C*(d.mass C+d'.mass C)):=by
  funext d d'
  simp only [Zd,Ya,mul_add,zh]
  congr 1<;>apply ze rfl<;>intro C _<;>ring
 rw [he,zd3 Z1 Z2 Yc Yd _ (fun C v=>
  ((Qq Z1 Z2 Yc hn C v).add
   (Qi Z1 Z2 Yd hn C v)).const_mul (q C))]
 apply ze rfl
 intro C _
 rw [zb2,Qp Z1 Z2 Yc Yd
  (Qq Z1 Z2 Yc hn C) (Qi Z1 Z2 Yd hn C),
  zd4 Z1 Z2 Yc Yd hn,zdI Z1 Z2 Yc Yd hn]
 simp only [totalMass]; ring

omit Z1 Z2 Yc Yd in
lemma massEval_edge {I: Type u6} [zk I] (w: I → xR) (p: I → P → xR) (x: I → P)
  (d d' : Yi P):
  Zd (YP.WM w p x) d d'=
   ∑ i,w i*∑ y,p i y*(Yx d.mass (x i) y+Yx d'.mass (x i) y):=by
 have he (m: zd P → xR): Ya m (YP.WM w p x)=
   ∑ i,w i*∑ y,p i y*Yx m (x i) y:=by
  unfold YP.WM
  rw [zec]
  unfold YP.YJ
  simp only [zz]
  calc
   _= ∑ a,∑ i,∑ y,(if x i=a then w i*p i y else 0)*Yx m a y:=by
    apply ze rfl
    intro a _
    exact zA
   _= ∑ i,∑ a,∑ y,(if x i=a then w i*p i y else 0)*Yx m a y:=zA
   _=_:=by
    simp only [ite_mul,zero_mul,qU,jd]
    simp [zl,mul_assoc]

 simp only [Zd,he,mul_add,zh]
end WeakPinned.Zi

namespace WeakPinned.Zi
open Yn MeasureTheory Yq
open scoped BigOperators
variable {P: Type u7} {I: Type u8} [zk P] [zi P] [zk I]
variable {K: Type u9} [Field K] [zD K]
variable (Z1 Z2: P → K) (Yc: zg Z1) (Yd: zg Z2)

omit Z1 Z2 Yc Yd in
lemma potentialEval_mixture (w: I → xR) (p: I → P → xR) (d d' : Yi P):
  Z6 (fun y=> ∑ i,w i*p i y) d d'=∑ i,w i*∑ y,p i y*(d.Yh y+d'.Yh y):=by
 simp only [Z6,zz,zl,mul_assoc]
 exact zA

lemma average_sub {f g: Yi P → Yi P → xR}
  (hi: YN Z1 Z2 f) (hj: YN Z1 Z2 g):
  average Z1 Z2 Yc Yd (fun d d' =>f d d'-g d d')=
   average Z1 Z2 Yc Yd f-average Z1 Z2 Yc Yd g:=by
 classical
 unfold average
 simp only [integral_sub (hi _) (hj _),mul_sub,zy]
 ring

lemma arithmetic_potential_fiber_bound (hn: 2<=za P)
  (w: I → xR) (B: I → zd P) (src: I → P) (t: I → K) (T M κ: xR)
  (hw: ∀ i,0<=w i) (hW: (∑ i,w i)=1) (hT: 1<=T) (hκ: 0<=κ)
  (hB: ∀ i,2<=(B i).card) (hk: ∀ i,2/((B i).card:xR)<=κ)
  (hsrc: ∀ i,src i∉B i)
  (hdom: ∀ x,(∑ i,w i*Yp (B i) x)<=M*Yp zb x)
  (ht: ∀ i y,y∈B i → (Z1 (src i)-Z1 y)*(Z2 (src i)-Z2 y)=t i):
  (∑ y,(∑ i,w i*Yp (B i) y)*Zo Z1 Z2 Yc Yd y)<=
   4*Ya (totalMass Z1 Z2 Yc Yd) (Yk w B T)+
   8*YB Z1 Z2 Yc Yd+
   2*κ*M*Yv Z1 Z2 Yc Yd+
   Ya (totalMass Z1 Z2 Yc Yd) (YP.WM w (fun i=>Yp (B i)) src)+16:=by
 classical
 let p: I → P → xR:=fun i=>Yp (B i)
 let r: P → xR:=fun y=> ∑ i,w i*p i y
 let q:=YP.WM w p src
 let vcell:=Yk w B T
 let pc:=Yj (zb: zd P)
 let unif:=Yp (zb: zd P)
 let R: Yi P → Yi P → xR:=fun d d' =>
  4*Zd vcell d d'+8*Zd pc d d'+2*κ*M*Z6 unif d d'+Zd q d d'
 let f: Yi P → Yi P → xR:=fun d d' =>Z6 r d d'-R d d'
 have hp (i y): 0<=p i y:=by dsimp [p,Yp]; split_ifs<;>positivity
 have hp1 (i): ∑ y,p i y=1:=Zw (B i) (z9.mp (by have:=hB i; omega))
 have hx (i): p i (src i)=0:=by simp [p,Yp,hsrc i]
 have ht' (i y) (hy: p i y≠0): (Z1 (src i)-Z1 y)*(Z2 (src i)-Z2 y)=t i:=by
  apply ht i y
  by_contra hn'; exact hy (by simp [p,Yp,hn'])
 have hL:=Qm Z1 Z2 Yc Yd hn r
 have hV:=ZZ Z1 Z2 Yc Yd hn vcell
 have hP:=ZZ Z1 Z2 Yc Yd hn pc
 have hA:=Qm Z1 Z2 Yc Yd hn unif
 have hQ:=ZZ Z1 Z2 Yc Yd hn q
 have hR: YN Z1 Z2 R:=fun v=>
  ((((hV v).const_mul 4).add ((hP v).const_mul 8)).add ((hA v).const_mul (2*κ*M))).add (hQ v)
 have hf: YN Z1 Z2 f:=fun v=>(hL v).sub (hR v)
 have hb (d d' : Yi P) (a: I → xR):
   f d d'<=∑ i,w i*∑ y,p i y*|d.value (src i) y+d'.value (src i) y-a i| :=by
  have hh:=d.local_potential_fiber_bound d' hn w B src a T M κ hw hW.le hT hκ hB hk hsrc hdom
  rw [← potentialEval_mixture,← massEval_edge] at hh
  change Z6 r d d'<=R d d'+_ at hh
  exact sub_le_iff_le_add'.mpr hh
 have ha (v: zC K):
   (∫ ω,f (arch Z1 v ω) (arch Z2 v ω) ∂YT.YA)<=16:=by
  let E: YT.YV → xR:=fun ω=> ∑ i,w i*∑ y,p i y*
   |(arch Z1 v ω).value (src i) y+(arch Z2 v ω).value (src i) y+zn (v (t i))|
  have hi: zx E YT.YA:=zt (s:=zb) (fun i _=>
   (zt (s:=zb) (fun y _=>
     ((((YI Z1 Yc v _ _).add (YI Z2 Yd v _ _)).add
      (zM _)).abs.const_mul (p i y)))).const_mul (w i))
  have hu: (∫ ω,E ω ∂YT.YA)<=16:=by
   simpa only [E,sub_zero,Jk (abs_nonneg (_: xR)),neg_zero,zero_div,wx,mul_one]
     using zcR Z1 Z2 Yc Yd v w p src t hw hW hp hp1 hx ht' 0 (by norm_num)
  exact (integral_mono (hf v) hi (fun ω=>by
   simpa only [w2] using hb (arch Z1 v ω) (arch Z2 v ω) (fun i=> -zn (v (t i))))).trans hu
 have hv (v: JM K): f (finite Z1 Yc v) (finite Z2 Yd v)<=0:=by
  have he (i y): p i y*|(finite Z1 Yc v).value (src i) y+
     (finite Z2 Yd v).value (src i) y-(-zn (v (t i)))|=0:=by
   by_cases hy: p i y=0
   · simp [hy]
   · have hxy: src i≠y:=by intro hh; exact hsrc i (hh ▸ (by
      by_contra hm; exact hy (by simp [p,Yp,hm])))
     have hh:=YH.zbO v.val (Z1 (src i)-Z1 y) (Z2 (src i)-Z2 y)
      (zT.mpr (Yc.ne hxy)) (zT.mpr (Yd.ne hxy))
     rw [ht' i y hy] at hh
     change -zn (v (Z1 (src i)-Z1 y))+ -zn (v (Z2 (src i)-Z2 y))= -zn (v (t i)) at hh
     simp only [finite,if_neg hxy,hh,sub_self,abs_zero,mul_zero]
  simpa only [he,jd,mul_zero] using
   hb (finite Z1 Yc v) (finite Z2 Yd v) (fun i=> -zn (v (t i)))
 have hg: average Z1 Z2 Yc Yd f<=16:=by
  change Zx (zbT Z1 Z2 Yc Yd) _ _<=16
  have hh:=zcg (zbT Z1 Z2 Yc Yd) ha (fun v _=>hv v)
  rwa [zal] at hh
 have hRe: average Z1 Z2 Yc Yd R=
   4*Ya (totalMass Z1 Z2 Yc Yd) vcell+
   8*Ya (totalMass Z1 Z2 Yc Yd) pc+
   2*κ*M*(∑ y,unif y*Zo Z1 Z2 Yc Yd y)+
   Ya (totalMass Z1 Z2 Yc Yd) q:=by
  unfold R
  rw [Qp Z1 Z2 Yc Yd (fun v=>(((hV v).const_mul 4).add ((hP v).const_mul 8)).add ((hA v).const_mul (2*κ*M))) hQ,
   Qp Z1 Z2 Yc Yd (fun v=>((hV v).const_mul 4).add ((hP v).const_mul 8)) (fun v=>(hA v).const_mul (2*κ*M)),
   Qp Z1 Z2 Yc Yd (fun v=>(hV v).const_mul 4) (fun v=>(hP v).const_mul 8)]
  simp only [zb2,zcD Z1 Z2 Yc Yd hn,zaM Z1 Z2 Yc Yd hn]
 change average Z1 Z2 Yc Yd (fun d d' =>Z6 r d d'-R d d')<=16 at hg
 rw [average_sub Z1 Z2 Yc Yd hL hR,zaM Z1 Z2 Yc Yd hn,hRe] at hg
 exact sub_le_iff_le_add'.mp hg
end WeakPinned.Zi

namespace WeakPinned.Yq
open scoped BigOperators
variable {P: Type u10} [zk P] [zi P]

lemma point_potential_lower (m: zd P → xR) (b: xR) (S: P → xR)
  (hm: ∀ C: zd P,(0: xR)<=m C) (hL: ∀ x y,x≠y → Yx m x y=b+S x+S y)
  (hn: 3<=za P) (x: P):
  (∑ y,Yp zb y*S y)-2*Ya m (Yj zb)<=S x:=by
 let n: xR:=za P
 have hn3: 3<=n:=by dsimp [n]; exact_mod_cast hn
 have hn0: n≠0:=by linarith
 let A: xR:=(∑ y,Yp zb y*S y)
 let W: xR:=Ya m (Yj zb)
 have hW: 0<=W:=zq (fun C _=>mul_nonneg (hm C) (Zv _ _))
 have hu: W=b+2*A:=zep m b S hL (by omega)
 have hs: (∑ y,S y)=n*A:=by
  dsimp [A,Yp,n]
  simp only [zJ,ite_true]
  rw [← zl]
  have hn0' : (za P: xR)≠0:=hn0
  field_simp
 have hnn: 0<= ∑ y ∈ zb.erase x,(b+S x+S y):=by
  apply zq
  intro y hy
  rw [← hL x y (wN hy).symm]
  exact zq (fun C _=>mul_nonneg (hm C) (by dsimp; split_ifs<;>norm_num))
 have hsx: (∑ y ∈ zb.erase x,S y)=(∑ y,S y)-S x:=by
  exact eq_sub_of_add_eq (zd.sum_erase_add zb S (zJ x))
 have hcount: ((zb.erase x).card:xR)=n-1:=by
  rw [jy (zJ x),zN,Ju (by omega),qe]
 simp only [zh,z4,ju,hcount,hsx,hs] at hnn
 change A-2*W<=S x
 nlinarith [mul_nonneg (by linarith: 0<=n-3) hW]

end WeakPinned.Yq

namespace WeakPinned
open Zi Yq
open scoped BigOperators
variable {P: Type u11} {I: Type u12} [zk P] [zk I] [zi P]
variable {K: Type u13} [Field K] [zD K]



theorem arithmetic_scale_balance (G: Core.YF P I)
  (Z1 Z2: P → K) (Yc: zg Z1) (Yd: zg Z2)
  (hn: 3<=za P) (hG: 0<G.Yr)
  (T M κ: xR) (hT: 1<=T) (hκ: 0<=κ)
  (hB: ∀ i,2<=(G.targets i).card) (hk: ∀ i,2/((G.targets i).card:xR)<=κ)
  (hdom: ∀ x y,G.YJ x y<=M*YG zb x y)
  (t: I → K) (ht: ∀ i y,y∈G.targets i →
   (Z1 (G.source i)-Z1 y)*(Z2 (G.source i)-Z2 y)=t i):
  (1-2*κ*M)*Yv Z1 Z2 Yc Yd<=
   4*Ya (totalMass Z1 Z2 Yc Yd) (Yk G.Ye G.targets T)+
   (10+M)*YB Z1 Z2 Yc Yd+16:=by
 have hn2: 2<=za P:=by omega
 have hh:=arithmetic_potential_fiber_bound Z1 Z2 Yc Yd hn2 G.Ye G.targets G.source t T M κ
  G.YL (G.Zn hG) hT hκ hB hk G.no_loop
  (G.zbe M hdom hn2) ht
 let m:=totalMass Z1 Z2 Yc Yd
 let S:=Zo Z1 Z2 Yc Yd
 let r: P → xR:=fun y=> ∑ i,G.Ye i*Yp (G.targets i) y
 have hr0 (y): 0<=r y:=by
  apply zq
  intro i _
  apply mul_nonneg (G.YL i)
  unfold Yp; split_ifs<;>positivity
 have hr1: ∑ y,r y=1:=by
  dsimp [r]
  rw [zA]
  have hp1 (i: I): ∑ y,Yp (G.targets i) y=1:=
   Zw (G.targets i) (z9.mp (by have:=hB i; omega))
  simp_rw [← zl,hp1,mul_one]
  exact G.Zn hG
 have hl: Yv Z1 Z2 Yc Yd-2*YB Z1 Z2 Yc Yd<=∑ y,r y*S y:=by
  have hlo (y):=point_potential_lower m (zcf Z1 Z2 Yc Yd) S
   (Y4 Z1 Z2 Yc Yd) (zaT Z1 Z2 Yc Yd hn2) hn y
  have hu:=zf (s:=zb) (fun y _=>zc (hlo y) (hr0 y))
  simpa only [← zz,hr1,one_mul,Yv,YB,m,S] using hu
 have he: YP.WM G.Ye (fun i=>Yp (G.targets i)) G.source=G.zd0:=by
  funext C; exact (G.zfU C).symm
 have hq: Ya m G.zd0<=M*YB Z1 Z2 Yc Yd:=by
  simp only [Ya,zl,YB]
  calc
   _<= ∑ C,m C*(M*Yj zb C):=zf (fun C _=>
    zc (G.qCell_bound hdom C) (Y4 Z1 Z2 Yc Yd C))
   _=_:=by apply ze rfl; intro C _; dsimp [m]; ring
 rw [he] at hh
 change (∑ y,r y*S y)<=_ at hh
 change Ya (totalMass Z1 Z2 Yc Yd) G.zd0<=_ at hq
 nlinarith
end WeakPinned

namespace WeakPinned
open Filter
open scoped Topology


lemma scale_balance_rate (W A V δ: ℕ → xR) (B: xR) (hB: 0<=B)
  (hW: ∀ j,0<=W j) (hA: ∀ j,0<=A j)
  (hδ: zv δ zG (𝓝 0))
  (hV: zv (fun j=>V j/(W j+A j+1)) zG (𝓝 0))
  (hbal: ∀ᶠ j in zG,(1-δ j)*A j<=4*V j+(10+B)*W j+16):
  ∀ᶠ j in zG,A j<=(64+4*B)*(W j+1):=by
 filter_upwards [hbal,hδ.eventually (jW (by norm_num: (0:xR)<1/4)),
  hV.eventually (jW (by norm_num: (0:xR)<1/16))] with j hb hd hv
 have hden: 0<W j+A j+1:=by linarith [hW j,hA j]
 have hv' :=(Jl hden).mp hv
 nlinarith [hW j,hA j,mul_nonneg (hW j) hB]
end WeakPinned

namespace WeakPinned
open Zi Yq Filter
open scoped Topology BigOperators
variable {V: ℕ → Type u14} {I: ℕ → Type u15} {K: ℕ → Type u16} [∀ j,zk (V j)] [∀ j,zk (I j)] [∀ j,zi (V j)]
 [∀ j,Field (K j)] [∀ j,zD (K j)]
variable (G: ∀ j,Core.YF (V j) (I j)) (θ γ c: xR) (η: ℕ → xR)
 (Z1 Z2: ∀ j,V j → K j) (Yc: ∀ j,zg (Z1 j)) (Yd: ∀ j,zg (Z2 j))

theorem QG (hθ: 0<θ) (hγ: 0<γ) (hγ1: γ<1) (hcγ: c<γ)
  (hn: zv (fun j=>(za (V j):xR)) zG zG)
  (hη: zv η zG (𝓝 0)) (hη0: ∀ j,0<=η j) (hηb: ∀ j,η j<=θ/2)
  (hG: ∀ j,Ys (V j) (I j) (G j) θ γ c (η j))
  (t: ∀ j,I j → K j) (ht: ∀ j e y,y ∈ (G j).targets e →
   (Z1 j ((G j).source e)-Z1 j y)*(Z2 j ((G j).source e)-Z2 j y)=t j e):
  ∀ᶠ j in zG,Yv (Z1 j) (Z2 j) (Yc j) (Yd j)<=
   (64+8/θ)*(YB (Z1 j) (Z2 j) (Yc j) (Yd j)+1):=by
 let n: ℕ → xR:=fun j=>za (V j)
 let κ: ℕ → xR:=fun j=>2/(n j)^γ
 have hnγ: zv (fun j=>(n j)^γ) zG zG:=(Jw hγ).comp hn
 have hκ: zv κ zG (𝓝 0):=by
  simpa only [κ,jK,mul_zero,jk] using zX.mul (JS.comp hnγ)
 have hv:=(Qx G θ γ c η Z1 Z2 Yc Yd hθ hγ hγ1 hcγ hn hη hη0 hηb hG t ht).1
 have hs:=scale_balance_rate
  (fun j=>YB (Z1 j) (Z2 j) (Yc j) (Yd j))
  (fun j=>Yv (Z1 j) (Z2 j) (Yc j) (Yd j))
  (zaJ G c Z1 Z2 Yc Yd) (fun j=>2*κ j*(2/θ)) (2/θ) (by positivity)
  (fun j=>ZK _ _ _ _) (fun j=>Ze _ _ _ _)
  (by simpa using (zX.mul hκ).mul_const (2/θ)) hv
 have hb: ∀ᶠ j in zG,
   (1-2*κ j*(2/θ))*Yv (Z1 j) (Z2 j) (Yc j) (Yd j)<=
   4*zaJ G c Z1 Z2 Yc Yd j+(10+2/θ)*YB (Z1 j) (Z2 j) (Yc j) (Yd j)+16:=by
  filter_upwards [hn.eventually (z1 (3:xR)),hnγ.eventually (z1 (2:xR))] with j hj hjγ
  have hn3: 3<=za (V j):=by exact_mod_cast hj
  have hne: 0<(G j).Yr:=(hG j).W4 (by linarith [hηb j])
  have hn0: 0<n j:=by change (0:xR)<za (V j); linarith
  have hBk (i): (n j)^γ<=((G j).targets i).card:=(hG j).fiber i |>.le
  have hBk2 (i): 2<=((G j).targets i).card:=by exact_mod_cast hjγ.trans (hBk i)
  have hk (i): 2/(((G j).targets i).card:xR)<=κ j:=
   qa (by norm_num) (jx hn0 _) (hBk i)
  have hT: 1<=(n j)^(1-c):=wJ (by linarith) (by linarith)
  exact arithmetic_scale_balance (G j) (Z1 j) (Z2 j) (Yc j) (Yd j) hn3 hne
   ((n j)^(1-c)) (2/θ) (κ j) hT (by dsimp [κ]; positivity) hBk2 hk
   ((hG j).zbR hθ (hηb j)) (t j) (ht j)
 have hh:=hs hb
 convert hh using 1; ring_nf
end WeakPinned

end OAI
end

section
namespace OAI

universe u1 u2 u3 u4 u5 u6 u7 u8 u9

open NumberField
open scoped BigOperators
open MeasureTheory
open scoped Topology
open MeasureTheory
open scoped Topology ENNReal
open MeasureTheory NumberField
open scoped BigOperators
open scoped BigOperators
open MeasureTheory
open Filter
open scoped Topology
open scoped BigOperators
open Filter
open scoped Topology
open MeasureTheory
open scoped BigOperators

namespace WeakPinned.ZC
open scoped BigOperators

def Z3 (δ u: xR): xR:=max 0 (min (u-δ) (1-δ-u))
lemma QJ (δ u: xR): 0<=Z3 δ u:=Jn _ _
lemma zeu (δ u: xR): Z3 δ (1-u)=Z3 δ u:=by
 unfold Z3
 rw [show 1-u-δ=1-δ-u by ring,show 1-δ-(1-u)=u-δ by ring,min_comm]
lemma ZQ {δ u: xR} (hu: u<=δ): Z3 δ u=0:=by
 unfold Z3
 exact Jk ((JV _ _).trans (sub_nonpos.mpr hu))
lemma QZ {δ u: xR} (hu: 1-δ<=u): Z3 δ u=0:=by
 rw [← zeu]
 exact ZQ (by linarith)
lemma zfG {δ u: xR} (hδ: 0<=δ) (hu: u<=1): Z3 δ u<=1:=by
 exact max_le (by norm_num) ((JV _ _).trans (by linarith))
lemma ze9 (δ u v: xR): |Z3 δ u-Z3 δ v|<=|u-v| :=by
 have hm:=abs_max_sub_max_le_max (0:xR) (min (u-δ) (1-δ-u)) 0 (min (v-δ) (1-δ-v))
 have hn:=abs_min_sub_min_le_max (u-δ) (1-δ-u) (v-δ) (1-δ-v)
 have he: 1-δ-u-(1-δ-v)=-(u-v):=by ring
 have hf: u-δ-(v-δ)=u-v:=by ring
 simp only [he,hf,abs_neg,max_self] at hn
 exact hm.trans (max_le (by simp [abs_nonneg]) hn)
lemma zfk {δ u : xR} (hu : 0<Z3 δ u) : δ<u ∧ u<1-δ := by
 have h : 0 < min (u-δ) (1-δ-u) := (lt_max_iff.mp hu).resolve_left (lt_irrefl _)
 have := lt_min_iff.mp h
 constructor <;> linarith
lemma tent_lower {δ u: xR} (hu: 2*δ<=u) (hu' : u<=1-2*δ): δ<=Z3 δ u:=by
 exact le_max_iff.mpr (qY (le_min (by linarith) (by linarith)))

def WN (δ p a: xR): xR:= |Z3 δ p-Z3 δ a|+Z3 δ a*|p-a|
lemma zc5 (δ p a: xR): 0<=WN δ p a:=
 add_nonneg (abs_nonneg _) (mul_nonneg (QJ _ _) (abs_nonneg _))
lemma cutError_symm (δ p a: xR): WN δ (1-p) (1-a)=WN δ p a:=by
 simp only [WN,zeu,show 1-p-(1-a)=-(p-a) by ring,abs_neg]
lemma cutError_le {δ p a: xR} (hδ: 0<=δ) (ha: a<=1): WN δ p a<=2*|p-a| :=by
 have:=ze9 δ p a
 have:=zs (zfG hδ ha) (abs_nonneg (p-a))
 unfold WN
 linarith
lemma cutError_young {δ p a ε: xR} (hδ: 0<=δ) (ha: a<=1) (hε: 0<ε):
  WN δ p a<=ε+(p-a)^2/ε:=by
 apply (cutError_le hδ ha).trans
 apply (JE hε).mp
 have he: (ε+(p-a)^2/ε)*ε=ε^2+(p-a)^2:=by field_simp
 rw [he]
 nlinarith [sq_nonneg (|p-a|-ε),sq_abs (p-a)]

lemma zfl {δ p a: xR} (hδ: 0<δ) (ha: a<δ/2) (hp: p<=1):
   WN δ p a<=(4/δ^2)*(p-a)^2∧WN δ p a<=(4/δ^2)*(p^2/2):=by
 have hz: Z3 δ a=0:=ZQ (by linarith)
 rw [WN,hz,sub_zero,zW (QJ _ _),zero_mul,add_zero]
 by_cases hh: Z3 δ p=0
 · rw [hh]; constructor<;>positivity
 · have ht: 0<Z3 δ p:=lt_of_le_of_ne (QJ _ _) (qQ hh)
   have hpd:=(zfk ht).1
   have ht1:=zfG hδ.le hp
   have hd2: 0<δ^2:=wy hδ
   constructor
   · apply ht1.trans
     apply (JE hd2).mp
     have he: ((4/δ^2)*(p-a)^2)*δ^2=4*(p-a)^2:=by field_simp
     rw [he]
     nlinarith [sq_nonneg (p-a-δ/2),mul_nonneg (by linarith: 0<=p-a-δ/2) hδ.le]
   · apply ht1.trans
     apply (JE hd2).mp
     have he: ((4/δ^2)*(p^2/2))*δ^2=2*p^2:=by field_simp; ring
     rw [he]
     nlinarith [sq_nonneg (p-δ),mul_nonneg (by linarith: 0<=p-δ) hδ.le]
end WeakPinned.ZC

namespace WeakPinned.Yq
open scoped BigOperators
open ZC
variable {P: Type u1} {I: Type u2} [zk P] [zk I] [zi P]

noncomputable def Y9 (w: I → xR) (B: I → zd P) (δ: xR) (C: zd P): xR:=
 ∑ i,w i*WN δ (Yb (B i) C) (Yb zb C)

lemma familyCutError_bound (w: I → xR) (B: I → zd P) (T δ ε: xR)
   (hw: ∀ i,0<=w i) (hW: (∑ i,w i)<=1) (hδ: 0<δ) (hε: 0<ε)
   (hk: ∀ i,2/((B i).card:xR)<=δ) (C: zd P)
   (hlarge: δ/2<=Yb zb C → T<C.card)
   (hpair: δ/2<=Yb zb C → 1<=(8/δ^2)*Yj zb C):
   Y9 w B δ C<=(8*ε/δ^2)*Yj zb C+
    (1/ε+4/δ^2)*Yk w B T C:=by
 have hv: 0<=Yk w B T C:=Zf w B T hw C
 by_cases ha: δ/2<=Yb zb C
 · have he:=zf (s:=zb) (fun i _=>
    zc (cutError_young (p:=Yb (B i) C) hδ.le (QB (zb: zd P) C) hε) (hw i))
   change Y9 w B δ C<=_ at he
   simp only [mul_add,zh,← zz,← wA,← jJ] at he
   have hvf: Yk w B T C=∑ i,w i*(Yb (B i) C-Yb zb C)^2:=by
    simp only [Yk,if_pos (hlarge ha)]
   rw [← hvf] at he
   have he2: (∑ i,w i)*ε<=ε:=by nlinarith
   have he3: ε<=(8*ε/δ^2)*Yj zb C:=by
    have hh:=zc (hpair ha) hε.le
    calc
      ε=ε*1:=by ring
      _<=ε*((8/δ^2)*Yj zb C):=hh
      _=_:=by ring
   have hx: 0<=(4/δ^2)*Yk w B T C:=mul_nonneg (by positivity) hv
   have hh: Yk w B T C/ε=(1/ε)*Yk w B T C:=by ring
   rw [hh] at he
   nlinarith
 · have hat: Yb zb C<δ/2:=jo ha
   have hb: Y9 w B δ C<=(4/δ^2)*Yk w B T C:=by
    unfold Y9 Yk
    split_ifs with hl
    · rw [zl]
      apply zf
      intro i _
      have hh:=(zfl hδ hat (QB (B i) C)).1
      have hm:=zc hh (hw i)
      convert hm using 1; ring
    · simp only [zl]
      apply zf
      intro i _
      by_cases hpk: 2/((B i).card:xR)<=Yb (B i) C
      · rw [if_pos hpk]
        have hh:=(zfl hδ hat (QB (B i) C)).2
        have hm:=zc hh (hw i)
        convert hm using 1; ring
      · rw [if_neg hpk]
        have hp: Yb (B i) C<=δ:=(le_of_lt (jo hpk)).trans (hk i)
        simp only [WN,ZQ hp,ZQ (show Yb zb C<=δ by linarith),
         sub_self,abs_zero,zero_mul,add_zero,mul_zero]
        norm_num
   have hx: 0<=(8*ε/δ^2)*Yj zb C:=mul_nonneg (by positivity) (Zv _ _)
   have hy: 0<=(1/ε)*Yk w B T C:=mul_nonneg (by positivity) hv
   nlinarith
end WeakPinned.Yq

namespace WeakPinned.Yq
open scoped BigOperators
variable {P: Type u3} {I: Type u4} [zk P] [zk I] [zi P]

lemma balanced_cell_size (δ: xR) (hδ: 0<δ) (hn: 4<=δ*(za P:xR))
  (C: zd P) (ha: δ/2<=Yb zb C): 2<=C.card:=by
 have hn0: (0:xR)<za P:=by
  by_contra! h
  have:=j4 hδ.le h
  linarith
 simp only [Yb,z5,zN] at ha
 have hh:=(jE hn0).mp ha
 exact_mod_cast (show (2:xR)<=C.card by nlinarith)

lemma balanced_cell_pair (δ: xR) (hδ: 0<δ) (hn: 4<=δ*(za P:xR))
  (C: zd P) (ha: δ/2<=Yb zb C):
  1<=(8/δ^2)*Yj zb C:=by
 have hpair:=(Z4 C (balanced_cell_size δ hδ hn C ha)).1
 have han:=Y0 (zb: zd P) C
 have hh: δ^2<=8*Yj zb C:=by nlinarith
 have he: (8/δ^2)*Yj zb C=(8*Yj zb C)/δ^2:=by ring
 rw [he]
 exact (jE (wy hδ)).mpr (by simpa using hh)

lemma weighted_cut_approximation (m: zd P → xR) (hm: ∀ C,0<=m C)
  (w: I → xR) (B: I → zd P) (T δ ε: xR)
  (hw: ∀ i,0<=w i) (hW: (∑ i,w i)<=1) (hδ: 0<δ) (hε: 0<ε)
  (hn: 4<=δ*(za P:xR)) (hT: T<δ*(za P:xR)/2)
  (hk: ∀ i,2/((B i).card:xR)<=δ):
  Ya m (Y9 w B δ)<=
   (8*ε/δ^2)*Ya m (Yj zb)+
   (1/ε+4/δ^2)*Ya m (Yk w B T):=by
 have hn0: (0:xR)<za P:=by
  by_contra! h
  have:=j4 hδ.le h
  linarith
 have hpoint (C: zd P):=familyCutError_bound w B T δ ε hw hW hδ hε hk C
  (fun ha=>by
   simp only [Yb,z5,zN] at ha
   have hh:=(jE hn0).mp ha
   linarith) (balanced_cell_pair δ hδ hn C)
 have hh:=zf (s:=zb) (fun C _=>
  zc (hpoint C) (hm C))
 change Ya m (Y9 w B δ)<=_ at hh
 convert hh using 1
 simp only [Ya,mul_add,zh,zl]
 congr 1<;>apply ze rfl<;>intro C _<;>ring

end WeakPinned.Yq

namespace WeakPinned
open Filter
open scoped Topology

lemma cut_approximation_rate (E V W D: ℕ → xR) (δ K: xR) (hδ: 0<δ) (hK: 0<K)
  (hE: ∀ j,0<=E j) (hD: ∀ j,0<D j)
  (hW: ∀ᶠ j in zG,W j<=K*D j)
  (hV: zv (fun j=>V j/D j) zG (𝓝 0))
  (hb: ∀ ε: xR,0<ε → ∀ᶠ j in zG,
   E j<=(8*ε/δ^2)*W j+(1/ε+4/δ^2)*V j):
  zv (fun j=>E j/D j) zG (𝓝 0):=by
 apply Metric.tendsto_atTop.mpr
 intro ζ hζ
 let ε: xR:=ζ*δ^2/(32*K)
 have hε: 0<ε:=by dsimp [ε]; positivity
 have heq: (8*ε/δ^2)*K=ζ/4:=by dsimp [ε]; field_simp; ring
 have hc: 0<1/ε+4/δ^2:=by positivity
 have hh: ∀ᶠ j in zG,|(1/ε+4/δ^2)*(V j/D j)|<ζ/2:=by
  have hh0: zv (fun j=>(1/ε+4/δ^2)*(V j/D j)) zG (𝓝 0):=by
   simpa only [mul_zero] using hV.const_mul (1/ε+4/δ^2)
  exact (hh0.eventually (Metric.ball_mem_nhds (0:xR) (half_pos hζ))).mono
   (fun j hj=>by simpa only [WE,J1,sub_zero] using hj)
 have hh' : ∀ᶠ j in zG,|E j/D j-0|<ζ:=by
  filter_upwards [hb ε hε,hW,hh] with j hj hjw hjv
  have hn:=div_nonneg (hE j) (hD j).le
  rw [sub_zero,zW hn]
  have hp:=zc hjw (show 0<=8*ε/δ^2 by positivity)
  have hle: E j/D j<=(8*ε/δ^2)*K+(1/ε+4/δ^2)*(V j/D j):=by
   apply (ji (hD j)).mpr
   have he: ((8*ε/δ^2)*K+(1/ε+4/δ^2)*(V j/D j))*D j=
    (8*ε/δ^2)*(K*D j)+(1/ε+4/δ^2)*V j:=by field_simp [ne_of_gt (hD j)]
   rw [he]
   linarith
  rw [heq] at hle
  have:=(q4 _).trans_lt hjv
  linarith
 obtain ⟨N,hN⟩ :=qR.mp hh'
 exact ⟨N,fun j hj=>by simpa only [J1] using hN j hj⟩
end WeakPinned

namespace WeakPinned
open Filter Yq Zi
open scoped Topology BigOperators
variable {P: ℕ → Type u5} {I: ℕ → Type u6} [∀ j,zk (P j)] [∀ j,zk (I j)] [∀ j,zi (P j)]

lemma zcT (m: ∀ j,zd (P j) → xR) (hm: ∀ j C,0<=m j C)
  (w: ∀ j,I j → xR) (B: ∀ j,I j → zd (P j)) (D: ℕ → xR) (γ c δ: xR)
  (hD: ∀ j,0<D j) (hδ: 0<δ) (hγ: 0<γ) (hc: 0<c)
  (hn: zv (fun j=>(za (P j):xR)) zG zG)
  (hw: ∀ j i,0<=w j i) (hW: ∀ j,(∑ i,w j i)<=1)
  (hsize: ∀ j i,(za (P j):xR)^γ<=((B j i).card:xR))
  (hWD: ∀ j,Ya (m j) (Yj zb)<=D j)
  (hV: zv (fun j=>Ya (m j)
   (Yk (w j) (B j) ((za (P j):xR)^(1-c)))/D j) zG (𝓝 0)):
  zv (fun j=>Ya (m j) (Y9 (w j) (B j) δ)/D j) zG (𝓝 0):=by
 let n:=fun j=>(za (P j):xR)
 have hnγ: zv (fun j=>n j^γ) zG zG:=(Jw hγ).comp hn
 have hnc: zv (fun j=>n j^(-c)) zG (𝓝 0):=(JR hc).comp hn
 apply cut_approximation_rate _ _ (fun j=>Ya (m j) (Yj zb)) D δ 1 hδ (by norm_num)
  (fun j=>zq (fun C _=>mul_nonneg (hm j C)
   (zq (fun i _=>mul_nonneg (hw j i) (ZC.zc5 _ _ _))))) hD
  (zH (fun j=>by simpa using hWD j)) hV
 intro ε hε
 filter_upwards [hn.eventually (Jo (4/δ)),
  hnγ.eventually (z1 (2/δ)),hnc.eventually (wB (half_pos hδ))] with j hj hjγ hjc
 have hn0: 0<n j:=(by positivity: 0<4/δ).trans hj
 have hnj: 4<=δ*n j:=by
  have hh:=(Jl hδ).mp hj
  nlinarith
 have hT: n j^(1-c)<δ*n j/2:=by
  rw [Jy,qW hn0,Jv]
  nlinarith
 have hk (i): 2/((B j i).card:xR)<=δ:=by
  have hbs: 0<((B j i).card:xR):=(jx hn0 γ).trans_le (hsize j i)
  apply (ji hbs).mpr
  have hh:=(ji hδ).mp (hjγ.trans (hsize j i))
  nlinarith
 exact weighted_cut_approximation (m j) (hm j) (w j) (B j) (n j^(1-c)) δ ε
  (hw j) (hW j) hδ hε hnj hT hk

end WeakPinned

namespace WeakPinned
open Filter Yq Zi
open scoped Topology BigOperators
variable {V: ℕ → Type u7} {I: ℕ → Type u8} {K: ℕ → Type u9} [∀ j,zk (V j)] [∀ j,zk (I j)] [∀ j,zi (V j)]
 [∀ j,Field (K j)] [∀ j,zD (K j)]
variable (G: ∀ j,Core.YF (V j) (I j)) (θ γ c: xR) (η: ℕ → xR)
 (Z1 Z2: ∀ j,V j → K j) (Yc: ∀ j,zg (Z1 j)) (Yd: ∀ j,zg (Z2 j))

theorem sampling_cut_approximation_rates (δ: xR) (hδ: 0<δ) (hθ: 0<θ)
   (hγ: 0<γ) (hγ1: γ<1) (hc: 0<c) (hcγ: c<γ)
   (hn: zv (fun j=>(za (V j):xR)) zG zG)
   (hη: zv η zG (𝓝 0)) (hη0: ∀ j,0<=η j) (hηb: ∀ j,η j<=θ/2)
   (hG: ∀ j,Ys (V j) (I j) (G j) θ γ c (η j))
   (t: ∀ j,I j → K j) (ht: ∀ j e y,y ∈ (G j).targets e →
    (Z1 j ((G j).source e)-Z1 j y)*(Z2 j ((G j).source e)-Z2 j y)=t j e):
   zv (fun j=>Ya (totalMass (Z1 j) (Z2 j) (Yc j) (Yd j))
     (Y9 (G j).Ye (G j).targets δ)/
    (YB (Z1 j) (Z2 j) (Yc j) (Yd j)+Yv (Z1 j) (Z2 j) (Yc j) (Yd j)+1)) zG (𝓝 0)∧
   zv (fun j=>Ya (totalMass (Z1 j) (Z2 j) (Yc j) (Yd j))
     (Y9 ((G j).Yw ((za (V j):xR)^γ))
      ((G j).Yy ((za (V j):xR)^γ)) δ)/
    (YB (Z1 j) (Z2 j) (Yc j) (Yd j)+Yv (Z1 j) (Z2 j) (Yc j) (Yd j)+1)) zG (𝓝 0):=by
 have hv:=Qx G θ γ c η Z1 Z2 Yc Yd hθ hγ hγ1 hcγ hn hη hη0 hηb hG t ht
 let m:=fun j=>totalMass (Z1 j) (Z2 j) (Yc j) (Yd j)
 let D:=fun j=>YB (Z1 j) (Z2 j) (Yc j) (Yd j)+Yv (Z1 j) (Z2 j) (Yc j) (Yd j)+1
 have hD (j): 0<D j:=by dsimp [D]; linarith [ZK (Z1 j) (Z2 j) (Yc j) (Yd j),Ze (Z1 j) (Z2 j) (Yc j) (Yd j)]
 have hWD (j): Ya (m j) (Yj zb)<=D j:=by
   change YB (Z1 j) (Z2 j) (Yc j) (Yd j)<=_
   dsimp [D]
   linarith [Ze (Z1 j) (Z2 j) (Yc j) (Yd j)]
 have hpos (j): 0<(G j).Yr:=(hG j).W4 (by linarith [hηb j])
 constructor
 · exact zcT m (fun j=>Y4 _ _ _ _)
    (fun j=>(G j).Ye) (fun j=>(G j).targets) D γ c δ hD hδ hγ hc hn
    (fun j=>(G j).YL) (fun j=>((G j).Zn (hpos j)).le)
    (fun j i=>((hG j).fiber i).le) hWD hv.1
 · apply zcT m (fun j=>Y4 _ _ _ _)
    (fun j=>(G j).Yw ((za (V j):xR)^γ))
    (fun j=>(G j).Yy ((za (V j):xR)^γ)) D γ c δ hD hδ hγ hc hn
    (fun j=>(G j).Qh _) (fun j=>(G j).zbQ _ (hpos j)) _ hWD hv.2
   intro j y
   apply (G j).zbf
   have hn1: (1:xR)<=za (V j):=by exact_mod_cast (by have:=(hG j).card_ge; omega: 1<=za (V j))
   simpa only [Jv] using z7 hn1 hγ1.le
end WeakPinned

end OAI
end

section
namespace OAI

universe u1

open NumberField
open scoped BigOperators
open MeasureTheory
open scoped Topology
open MeasureTheory
open scoped Topology ENNReal
open MeasureTheory NumberField
open scoped BigOperators
open scoped BigOperators
open MeasureTheory
open Filter
open scoped Topology
open scoped BigOperators
open Filter
open scoped Topology
open MeasureTheory
open scoped BigOperators



open scoped BigOperators
namespace WeakPinned.ZC
variable {P: Type u1} [zk P] [zi P]

def zbh (s: zd (zd P)): Prop:=
 ∀ A ∈ s,∀ B ∈ s,A ⊆ B∨B ⊆ A∨Disjoint A B

def value (s: zd (zd P)) (d: zd P → xR) (a: xR) (x: P): xR:=
 a+ ∑ C ∈ s,if x ∈ C then d C else 0

def mass (b: P → xR) (C: zd P): xR:= ∑ x ∈ C,b x

omit [zk P] in
lemma laminar_erase {s: zd (zd P)} (hs: zbh s) (C: zd P): zbh (s.erase C):=
 fun _ hA _ hB=>hs _ (qq hA) _ (qq hB)

omit [zk P] in
lemma minimal_constant {s: zd (zd P)} (hs: zbh s)
   (C: zd P) (hC: C ∈ s) (hmin: ∀ D ∈ s,C.card<=D.card)
   (d: zd P → xR) (a: xR):
   ∀ x ∈ C,value (s.erase C) d a x=a+∑ D ∈ s.erase C,if C ⊆ D then d D else 0:=by
 intro x hx
 unfold value
 congr 1
 apply ze rfl
 intro D hD
 have hDs:=qq hD
 have hDC: D≠C:=(jL.mp hD).1
 have hnot: ¬D ⊆ C:=by
   intro hh
   exact hDC (JJ hh (hmin D hDs))
 by_cases hCD: C ⊆ D
 · simp [hCD,hCD hx]
 · have hd: Disjoint C D:=(hs C hC D hDs).resolve_left hCD |>.resolve_left hnot
   have hxD: x ∉ D:=fun hxD=>jw.mp hd hx hxD
   simp [hCD,hxD]

omit [zk P] in
lemma value_erase {s: zd (zd P)} (C: zd P) (hC: C ∈ s)
  (d: zd P → xR) (a: xR) (x: P):
  value s d a x=value (s.erase C) d a x+(if x ∈ C then d C else 0):=by
 unfold value
 rw [← w0 _ _ hC]
 ring

lemma zcn (s: zd (zd P)) (hs: zbh s)
   (b: P → xR) (hb: ∑ x,b x=0) (d: zd P → xR) (a: xR)
   (g: xR → xR) (hg: ∀ u v,|g u-g v| <= |u-v|):
   |∑ x,b x*g (value s d a x)| <= ∑ C ∈ s,|d C| * |mass b C| :=by
 induction s using zd.strongInductionOn with
 | _ s ih=>
   by_cases hsn: s.Nonempty
   · obtain ⟨C,hC,hmin⟩ :=wC s WD hsn
     let q:=a+∑ D ∈ s.erase C,if C ⊆ D then d D else 0
     let Δ:=g (q+d C)-g q
     have hΔ: |Δ| <= |d C| :=by
      simpa only [Δ,add_sub_cancel_left] using hg (q+d C) q
     have he (x: P): g (value s d a x)=
        g (value (s.erase C) d a x)+(if x ∈ C then Δ else 0):=by
      rw [value_erase C hC]
      by_cases hx: x ∈ C
      · rw [if_pos hx,if_pos hx,minimal_constant hs C hC hmin d a x hx]
        dsimp only [Δ,q]
        ring
      · simp [hx]
     have hi:=ih (s.erase C) (zd.erase_ssubset hC) (laminar_erase hs C)
     have he' : (∑ x,b x*g (value s d a x))=
        (∑ x,b x*g (value (s.erase C) d a x))+Δ*mass b C:=by
      simp_rw [he,mul_add,zh]
      congr 1
      simp only [mul_ite,mul_zero,mass,zl]
      simp only [← ja,Jp,z5]
      exact ze rfl (fun x _=>by ring)
     rw [he',← w0 _ _ hC]
     calc
      _<= |∑ x,b x*g (value (s.erase C) d a x)|+|Δ*mass b C| :=abs_add_le _ _
      _<=(∑ D ∈ s.erase C,|d D| * |mass b D|)+|d C| * |mass b C| :=by
        apply add_le_add hi
        rw [abs_mul]
        exact zs hΔ (abs_nonneg _)
      _=_:=by ring
   · have hs0:=jh.mp hsn
     simp only [hs0,value,WB,add_zero,← zz,hb,zero_mul,abs_zero,le_refl]

def zdJ (C: zd P) (x: P): xR:=if x ∈ C then 1 else 0

def distance (s: zd (zd P)) (l: zd P → xR) (x y: P): xR:=
 ∑ C ∈ s,l C*|zdJ C x-zdJ C y|

def YU (s: zd (zd P)) (l: zd P → xR) (y: P): xR:=
 ∑ C ∈ s,l C*zdJ C y

def coeff (l: zd P → xR) (y: P) (C: zd P): xR:=
 if y ∈ C then -l C else l C

def zbi (s: zd (zd P)) (l: zd P → xR) (p q: P → xR): xR:=
 ∑ C ∈ s,l C*|mass p C-mass q C|

omit [zk P] in
lemma zfm (s: zd (zd P)) (l: zd P → xR) (x y: P):
  distance s l x y=distance s l y x:=by
 simp only [distance,Js]

omit [zk P] in
lemma distance_nonneg (s: zd (zd P)) (l: zd P → xR) (hl: ∀ C ∈ s,0<=l C)
  (x y: P): 0<=distance s l x y:=
 zq (fun C hC=>mul_nonneg (hl C hC) (abs_nonneg _))

omit [zk P] in
lemma zco (s: zd (zd P)) (l: zd P → xR) (x y: P):
  distance s l x y=value s (coeff l y) (YU s l y) x:=by
 simp only [distance,value,YU,← zh]
 apply ze rfl
 intro C _
 by_cases hx: x ∈ C<;>by_cases hy: y ∈ C<;>simp [zdJ,coeff,hx,hy]

omit [zk P] in
lemma zfA (l: zd P → xR) (y: P) (C: zd P) (hC: 0<=l C):
  |coeff l y C|=l C:=by
 unfold coeff
 split_ifs<;>simp [zW hC]

lemma function_transfer (s: zd (zd P)) (hs: zbh s)
  (l: zd P → xR) (hl: ∀ C ∈ s,0<=l C) (p q: P → xR)
  (hpq: ∑ x,p x=∑ x,q x) (y: P) (g: xR → xR)
  (hg: ∀ u v,|g u-g v| <= |u-v|):
  |(∑ x,p x*g (distance s l x y))-(∑ x,q x*g (distance s l x y))| <=zbi s l p q:=by
 have hb: (∑ x,(p x-q x))=0:=by rw [zy,hpq,sub_self]
 have hh:=zcn s hs (fun x=>p x-q x) hb (coeff l y) (YU s l y) g hg
 simp only [← zco,sub_mul,zy,mass] at hh
 simp only [zbi,mass]
 convert hh using 1
 exact ze rfl (fun C hC=>by rw [zfA l y C (hl C hC)])

lemma za7 (s: zd (zd P)) (hs: zbh s)
  (l: zd P → xR) (hl: ∀ C ∈ s,0<=l C) (p q: P → xR)
  (hpq: ∑ x,p x=∑ x,q x) (x' y: P):
  |(∑ x,p x*|distance s l x y-distance s l x' y|)-
   (∑ x,q x*|distance s l x y-distance s l x' y|)| <=zbi s l p q:=by
 apply function_transfer s hs l hl p q hpq y (fun u=> |u-distance s l x' y|)
 intro u v
 simpa only [qi] using q8 (u-distance s l x' y) (v-distance s l x' y)

omit [zk P] in
lemma value_sub (s: zd (zd P)) (d e: zd P → xR) (a b: xR) (x: P):
  value s d a x-value s e b x=value s (fun C=>d C-e C) (a-b) x:=by
 simp only [value]
 have he: (∑ C ∈ s,if x ∈ C then d C-e C else 0)=
   (∑ C ∈ s,if x ∈ C then d C else 0)-(∑ C ∈ s,if x ∈ C then e C else 0):=by
  rw [← zy]
  exact ze rfl (fun C _=>by split_ifs<;>ring)
 rw [he]
 ring

lemma last_fluctuation_transfer (s: zd (zd P)) (hs: zbh s)
  (l: zd P → xR) (hl: ∀ C ∈ s,0<=l C) (p q: P → xR)
  (hpq: ∑ x,p x=∑ x,q x) (x x' : P):
  |(∑ y,p y*|distance s l x y-distance s l x' y|)-
   (∑ y,q y*|distance s l x y-distance s l x' y|)| <=2*zbi s l p q:=by
 have hb: (∑ y,(p y-q y))=0:=by rw [zy,hpq,sub_self]
 have hh:=zcn s hs (fun y=>p y-q y) hb
  (fun C=>coeff l x C-coeff l x' C) (YU s l x-YU s l x') abs q8
 have he (y: P): value s (fun C=>coeff l x C-coeff l x' C) (YU s l x-YU s l x') y=
   distance s l x y-distance s l x' y:=by
  rw [← value_sub,← zco,← zco,zfm s l y x,zfm s l y x']
 simp only [he,sub_mul,zy,mass] at hh
 refine hh.trans ?_
 simp only [zbi,mass,zl]
 apply zf
 intro C hC
 have hc: |coeff l x C-coeff l x' C| <=2*l C:=by
  calc
   _<= |coeff l x C|+|coeff l x' C| :=abs_sub _ _
   _=_:=by rw [zfA l x C (hl C hC),zfA l x' C (hl C hC)]; ring
 calc
  _<=(2*l C)*|∑ y ∈ C,p y-∑ y ∈ C,q y| :=zs hc (abs_nonneg _)
  _=_:=by ring

omit [zk P] [zi P] in
lemma Y8 (p: P → xR) (hp: ∀ x,0<=p x) (C: zd P): 0<=mass p C:=
 zq (fun x _=>hp x)

lemma expected_cut (p: P → xR) (hp: ∑ x,p x=1) (C: zd P) (y: P):
   (∑ x,p x*|zdJ C x-zdJ C y|)=if y ∈ C then 1-mass p C else mass p C:=by
 by_cases hy: y ∈ C
 · have he (x: P): p x*|zdJ C x-zdJ C y|=p x-(if x ∈ C then p x else 0):=by
    by_cases hx: x ∈ C<;>simp [zdJ,hx,hy]
   simp_rw [he]
   simp only [zy,hp,← ja,
    Jp,z5,if_pos hy,mass]
 · have he (x: P): p x*|zdJ C x-zdJ C y|=if x ∈ C then p x else 0:=by
    by_cases hx: x ∈ C<;>simp [zdJ,hx,hy]
   simp_rw [he]
   simp only [← ja,Jp,z5,if_neg hy,mass]

lemma expected_distance_ge (s: zd (zd P)) (l: zd P → xR)
   (hl: ∀ C ∈ s,0<=l C) (p: P → xR) (hp: ∑ x,p x=1) (η: xR)
   (hbal: ∀ C ∈ s,0<l C → η<=mass p C∧η<=1-mass p C) (y: P):
   η*(∑ C ∈ s,l C)<= ∑ x,p x*distance s l x y:=by
 simp only [distance,zl]
 rw [zA]
 apply zf
 intro C hC
 have he: (∑ x,p x*(l C*|zdJ C x-zdJ C y|))=
    l C*(∑ x,p x*|zdJ C x-zdJ C y|):=by
   rw [zl]
   exact ze rfl (fun x _=>by ring)
 rw [he,expected_cut p hp]
 by_cases hpos: 0<l C
 · rcases hbal C hC hpos with ⟨h1,h2⟩
   have hh: η<=if y ∈ C then 1-mass p C else mass p C:=by split_ifs<;>assumption
   simpa [mul_comm] using zc hh (hl C hC)
 · have hz: l C=0:=jM (jR hpos) (hl C hC)
   simp [hz]

omit [zk P] in
lemma exists_zero_cell (s: zd (zd P)) (hs: zbh s)
   (l: zd P → xR) (hl: ∀ C ∈ s,0<=l C)
   (hn: (s.filter (fun C=>0<l C)).Nonempty):
   ∃ C ∈ s,0<l C∧ ∀ x ∈ C,∀ y ∈ C,distance s l x y=0:=by
 obtain ⟨C,hC,hmin⟩ :=wC (s.filter (fun C=>0<l C)) WD hn
 rcases zp.mp hC with ⟨hCs,hCl⟩
 refine ⟨C,hCs,hCl,?_⟩
 intro x hx y hy
 unfold distance
 apply jm
 intro D hD
 by_cases hd: 0<l D
 · have hcD: C.card<=D.card:=hmin D (zp.mpr ⟨hD,hd⟩)
   rcases hs C hCs D hD with hCD | hDC | hdis
   · simp [zdJ,hCD hx,hCD hy]
   · have he: C=D:=(JJ hDC hcD).symm
     simp [zdJ,← he,hx,hy]
   · have hxD: x ∉ D:=fun h=>jw.mp hdis hx h
     have hyD: y ∉ D:=fun h=>jw.mp hdis hy h
     simp [zdJ,hxD,hyD]
 · have hz: l D=0:=jM (jR hd) (hl D hD)
   simp [hz]

lemma fluctuation_lower (s: zd (zd P)) (hs: zbh s)
   (l: zd P → xR) (hl: ∀ C ∈ s,0<=l C) (p: P → xR)
   (hp0: ∀ x,0<=p x) (hp: ∑ x,p x=1) (η: xR) (hη: 0<=η)
   (hbal: ∀ C ∈ s,0<l C → η<=mass p C∧η<=1-mass p C):
   η^3*(∑ C ∈ s,l C)<=
    ∑ y,p y*∑ x',p x'*∑ x,p x*|distance s l x y-distance s l x' y| :=by
 let L:= ∑ C ∈ s,l C
 have hL: 0<=L:=zq hl
 have hf0 (y x' : P): 0<= ∑ x,p x*|distance s l x y-distance s l x' y| :=
   zq (fun x _=>mul_nonneg (hp0 x) (abs_nonneg _))
 by_cases hn: (s.filter (fun C=>0<l C)).Nonempty
 · obtain ⟨C,hC,hCl,hzero⟩ :=exists_zero_cell s hs l hl hn
   have hm: η<=mass p C:=(hbal C hC hCl).1
   have hc0:=Y8 p hp0 C
   have hy (y: P) (hy: y ∈ C): mass p C*(η*L)<=
     ∑ x',p x'*∑ x,p x*|distance s l x y-distance s l x' y| :=by
    calc
     _= ∑ x' ∈ C,p x'*(η*L):=by simp only [mass,zz]
     _<= ∑ x' ∈ C,p x'*∑ x,p x*|distance s l x y-distance s l x' y| :=by
      apply zf
      intro x' hx'
      apply zc _ (hp0 x')
      simp only [hzero x' hx' y hy,sub_zero,zW (distance_nonneg s l hl _ _)]
      exact expected_distance_ge s l hl p hp η hbal y
     _<=_:=jg (j9 C)
      (fun x' _ _=>mul_nonneg (hp0 x') (hf0 y x'))
   calc
    _<=mass p C*(mass p C*(η*L)):=by
     have hsq: η*η<=mass p C*mass p C:=mul_le_mul hm hm hη hc0
     have hmL:=zs hsq (mul_nonneg hη hL)
     dsimp only [L] at hmL
     nlinarith only [hmL]
    _= ∑ y ∈ C,p y*(mass p C*(η*L)):=by simp only [mass,zz]
    _<= ∑ y ∈ C,p y*∑ x',p x'*∑ x,p x*|distance s l x y-distance s l x' y| :=
     zf (fun y hyC=>zc (hy y hyC) (hp0 y))
    _<=_:=jg (j9 C)
     (fun y _ _=>mul_nonneg (hp0 y) (zq (fun x' _=>mul_nonneg (hp0 x') (hf0 y x'))))
 · have hz: ∑ C ∈ s,l C=0:=by
    apply jm
    intro C hC
    have hnot: ¬0<l C:=fun hc=>hn ⟨C,zp.mpr ⟨hC,hc⟩⟩
    exact jM (jR hnot) (hl C hC)
   rw [hz,mul_zero]
   exact zq (fun y _=>mul_nonneg (hp0 y)
    (zq (fun x' _=>mul_nonneg (hp0 x') (hf0 y x'))))

omit [zk P] [zi P] in
lemma cost_symm (s: zd (zd P)) (l: zd P → xR) (p q: P → xR):
 zbi s l p q=zbi s l q p:=by simp only [zbi,Js]

def Zy (s: zd (zd P)) (l: zd P → xR) (x x' y: P): xR:=
 |distance s l x y-distance s l x' y|

def QC (s: zd (zd P)) (l: zd P → xR) (p: P → xR) (y: P): xR:=
 ∑ x',p x'*∑ x,p x*Zy s l x x' y

omit [zk P] in
lemma fluctuation_symm (s: zd (zd P)) (l: zd P → xR) (x x' y: P):
 Zy s l x x' y=Zy s l x' x y:=Js _ _

lemma zcp {a b c: xR} (h: |a-b| <=c): a<=b+c:=
 by have:=(abs_le.mp h).2; linarith

lemma doubleMean_transfer (s: zd (zd P)) (hs: zbh s)
  (l: zd P → xR) (hl: ∀ C ∈ s,0<=l C) (p q: P → xR)
  (hp0: ∀ x,0<=p x) (hq0: ∀ x,0<=q x)
  (hp: ∑ x,p x=1) (hq: ∑ x,q x=1) (y: P):
  QC s l p y<=QC s l q y+2*zbi s l p q:=by
 have h1 (x' : P): (∑ x,p x*Zy s l x x' y)<=
   (∑ x,q x*Zy s l x x' y)+zbi s l p q:=
  zcp (za7 s hs l hl p q (hp.trans hq.symm) x' y)
 have h2 (x: P): (∑ x',p x'*Zy s l x x' y)<=
   (∑ x',q x'*Zy s l x x' y)+zbi s l p q:=by
  simpa only [Zy,Js] using
   zcp (za7 s hs l hl p q (hp.trans hq.symm) x y)
 calc
  _<= ∑ x',p x'*((∑ x,q x*Zy s l x x' y)+zbi s l p q):=
   zf (fun x' _=>zc (h1 x') (hp0 x'))
  _=(∑ x,q x*∑ x',p x'*Zy s l x x' y)+zbi s l p q:=by
   simp only [mul_add,zh,← zz,hp,one_mul]
   congr 1
   simp only [zl]
   rw [zA]
   exact ze rfl (fun x _=>ze rfl (fun x' _=>by ring))
  _<=(∑ x,q x*((∑ x',q x'*Zy s l x x' y)+zbi s l p q))+zbi s l p q:=by
   exact add_le_add (zf (fun x _=>zc (h2 x) (hq0 x))) le_rfl
  _=QC s l q y+2*zbi s l p q:=by
   simp only [QC,mul_add,zh,← zz,hq,one_mul]
   rw [show (∑ x,q x*∑ x',q x'*Zy s l x x' y)=
    ∑ x,q x*∑ x',q x'*Zy s l x' x y from by simp_rw [fluctuation_symm s l _ _ y]]
   ring

lemma doubleMean_fiber (s: zd (zd P)) (l: zd P → xR) (p: P → xR)
  (hp0: ∀ x,0<=p x) (hp: ∑ x,p x=1) (y: P) (R: xR):
  QC s l p y<=2*∑ x,p x*|distance s l x y-R| :=by
 have ht (x x' : P): Zy s l x x' y<=
   |distance s l x y-R|+|distance s l x' y-R| :=by
  simpa only [Zy,Js (R: xR)] using abs_sub_le (distance s l x y) R (distance s l x' y)
 calc
  _<= ∑ x',p x'*∑ x,p x*(|distance s l x y-R|+|distance s l x' y-R|):=by
   apply zf
   intro x' _
   apply zc _ (hp0 x')
   exact zf (fun x _=>zc (ht x x') (hp0 x))
  _=_:=by
   simp only [mul_add,zh,← zz,hp,one_mul]
   ring

lemma last_doubleMean_transfer (s: zd (zd P)) (hs: zbh s)
  (l: zd P → xR) (hl: ∀ C ∈ s,0<=l C) (a p q: P → xR)
  (ha0: ∀ x,0<=a x) (ha: ∑ x,a x=1) (hpq: ∑ x,p x=∑ x,q x):
  (∑ y,p y*QC s l a y)<=
   (∑ y,q y*QC s l a y)+2*zbi s l p q:=by
 have ht (x x' : P): (∑ y,p y*Zy s l x x' y)<=
   (∑ y,q y*Zy s l x x' y)+2*zbi s l p q:=
  zcp (last_fluctuation_transfer s hs l hl p q hpq x x')
 have he (b: P → xR): (∑ y,b y*QC s l a y)=
   ∑ x',a x'*∑ x,a x*∑ y,b y*Zy s l x x' y:=by
  simp only [QC,zl]
  rw [zA]
  apply ze rfl
  intro x' _
  rw [zA]
  apply ze rfl
  intro x _
  exact ze rfl (fun y _=>by ring)
 rw [he p,he q]
 calc
  _<= ∑ x',a x'*∑ x,a x*((∑ y,q y*Zy s l x x' y)+2*zbi s l p q):=by
   apply zf
   intro x' _
   apply zc _ (ha0 x')
   exact zf (fun x _=>zc (ht x x') (ha0 x))
  _=_:=by simp only [mul_add,zh,← zz,ha,one_mul]



lemma iid_transfer (s: zd (zd P)) (hs: zbh s)
  (l: zd P → xR) (hl: ∀ C ∈ s,0<=l C) (a t: P → xR) (ρ: P → P → xR)
  (ha0: ∀ x,0<=a x) (ht0: ∀ y,0<=t y) (hρ0: ∀ y x,0<=ρ y x)
  (ha: ∑ x,a x=1) (ht: ∑ y,t y=1) (hρ: ∀ y,∑ x,ρ y x=1) (R: P → xR):
  (∑ y,a y*QC s l a y)<=
   2*(∑ y,t y*∑ x,ρ y x*|distance s l x y-R y|)+
   2*(∑ y,t y*zbi s l (ρ y) a)+2*zbi s l t a:=by
 have hlast:=last_doubleMean_transfer s hs l hl a a t ha0 ha (ha.trans ht.symm)
 rw [cost_symm s l a t] at hlast
 have hy (y: P): QC s l a y<=
   2*(∑ x,ρ y x*|distance s l x y-R y|)+2*zbi s l (ρ y) a:=by
  have h1:=doubleMean_transfer s hs l hl a (ρ y) ha0 (hρ0 y) ha (hρ y) y
  rw [cost_symm s l a (ρ y)] at h1
  exact h1.trans (add_le_add (doubleMean_fiber s l (ρ y) (hρ0 y) (hρ y) y (R y)) le_rfl)
 have hsum:=zf (s:=zb) (fun y _=>zc (hy y) (ht0 y))
 have he: (∑ y,t y*(2*(∑ x,ρ y x*|distance s l x y-R y|)+2*zbi s l (ρ y) a))=
   2*(∑ y,t y*∑ x,ρ y x*|distance s l x y-R y|)+2*(∑ y,t y*zbi s l (ρ y) a):=by
  simp only [mul_add,zh]
  rw [zl,zl]
  congr 1<;>exact ze rfl (fun y _=>by ring)
 rw [he] at hsum
 linarith

end WeakPinned.ZC

end OAI
end

section
namespace OAI

universe u1 u2 u3 u4 u5 u6 u7 u8 u9

open NumberField
open scoped BigOperators
open MeasureTheory
open scoped Topology
open MeasureTheory
open scoped Topology ENNReal
open MeasureTheory NumberField
open scoped BigOperators
open scoped BigOperators
open MeasureTheory
open Filter
open scoped Topology
open scoped BigOperators
open Filter
open scoped Topology
open MeasureTheory
open scoped BigOperators
open scoped BigOperators

namespace WeakPinned.Yn.Yi
open MeasureTheory
variable {P: Type u1} [zk P] [zi P]
variable (d: Yi P)

def YE: zd (zd P):=by
 classical
 exact zb.filter (fun C=> ∃ r: xR,C ∈ d.cells r)

lemma zd5 (C: zd P): C ∈ d.YE ↔ ∃ r: xR,C ∈ d.cells r:=by
 classical
 simp [YE]

lemma cells_subset_allCuts (r: xR): d.cells r ⊆ d.YE:=
 fun C hC=>(d.zd5 C).mpr ⟨r,hC⟩

lemma zeS: ZC.zbh d.YE:=by
 intro C hC B hB
 obtain ⟨r,hr⟩ :=(d.zd5 C).mp hC
 obtain ⟨t,ht⟩ :=(d.zd5 B).mp hB
 by_cases hi: Disjoint C B
 · exact qY (qY hi)
 · obtain ⟨x,hxC,hxB⟩ :=zd.not_disjoint_iff.mp hi
   rw [d.WR hr hxC,d.WR ht hxB]
   rcases le_total t r with h | h
   · exact Wd (d.zdu h x)
   · exact qY (Wd (d.zdu h x))

def zdj (f: zd P → xR) (C: zd P) (r: xR): xR:=
 if C ∈ d.cells r then f C else 0

def Yo (f: zd P → xR) (C: zd P): xR:= ∫ r,d.zdj f C r

lemma measurable_cutAt (f: zd P → xR) (C: zd P): zr (d.zdj f C):=
 (zV (fun s: zd (zd P)=>if C ∈ s then f C else 0)).comp d.zcA

lemma zfH (f: zd P → xR) (C: zd P) (r: xR): ‖d.zdj f C r‖ <= |f C| :=by
 unfold zdj
 split_ifs<;>simp [zF,abs_nonneg]

lemma zfv (f: zd P → xR) (hfu: f zb=0)
   (hfs: ∀ x,f {x}=0) (C: zd P) (r: xR) (hr: r ∉ JP (-d.radius) d.radius):
   d.zdj f C r=0:=by
 unfold zdj
 split_ifs with hc
 · obtain ⟨x,rfl⟩ :=(d.mem_cells r C).mp hc
   rcases not_and_or.mp hr with hlo | hhi
   · rw [d.zaX (le_of_lt (jo hlo)),hfu]
   · rw [d.zb8 (jo hhi),hfs]
 · rfl

lemma QK (f: zd P → xR) (hfu: f zb=0)
  (hfs: ∀ x,f {x}=0) (C: zd P): zx (d.zdj f C):=by
 exact ZX (d.measurable_cutAt f C) (d.zfH f C)
  (d.zfv f hfu hfs C)

lemma zaq (f: zd P → xR) (hf: ∀ C,0<=f C) (C: zd P):
   0<=d.Yo f C:=by
 apply jV
 intro r
 unfold zdj
 split_ifs
 · exact hf C
 · exact le_rfl

lemma cutLength_eq_zero (f: zd P → xR) (C: zd P) (hC: f C=0):
 d.Yo f C=0:=by simp [Yo,zdj,hC]

lemma cutLength_outside (f: zd P → xR) (C: zd P) (hC: C ∉ d.YE):
  d.Yo f C=0:=by
 have hh (r: xR): C ∉ d.cells r:=fun hc=>hC ((d.zd5 C).mpr ⟨r,hc⟩)
 simp [Yo,zdj,hh]

lemma zcE (f: zd P → xR) (hfu: f zb=0)
  (hfs: ∀ x,f {x}=0) (g: zd P → xR):
  (∫ r,∑ C ∈ d.cells r,f C*g C)= ∑ C ∈ d.YE,d.Yo f C*g C:=by
 have he (r: xR): (∑ C ∈ d.cells r,f C*g C)=
   ∑ C ∈ d.YE,d.zdj f C r*g C:=by
  simp only [zdj,ite_mul,zero_mul,← ja]
  congr 1
  ext C
  simp only [zp]
  exact ⟨fun hc=>⟨d.cells_subset_allCuts r hc,hc⟩,fun hc=>hc.2⟩
 simp only [he]
 rw [zK _ (fun C _=>(d.QK f hfu hfs C).mul_const (g C))]
 exact ze rfl (fun C _=>by rw [JU]; rfl)

lemma za8 (hn: 2<=za P) (f: zd P → xR)
  (hfs: ∀ C,C.card<=1 → f C=0) (hsym: ∀ C,f Cᶜ=f C):
  (∑ C,d.mass C*f C)= ∑ C ∈ d.YE,d.Yo f C:=by
 have hu: f zb=0:=by simpa using (hsym ∅).trans (hfs ∅ (by simp))
 rw [← d.Qv hn f hfs]
 have he (r: xR): d.Z8 f r=∑ C ∈ d.cells r,f C:=by
  simp only [d.zeh,hsym,sub_self,jd,add_zero]
 simp only [he]
 simpa using d.zcE f hu (fun x=>hfs {x} (by simp)) (fun _=>1)

lemma cutLength_balanced (p: P → xR) (w: xR → xR) (η: xR)
  (hws: ∀ u,¬(η<=u∧η<=1-u) → w u=0) (C: zd P)
  (hC: 0<d.Yo (fun B=>w (ZC.mass p B)) C):
  η<=ZC.mass p C∧η<=1-ZC.mass p C:=by
 by_contra hn
 have hz:=d.cutLength_eq_zero (fun B=>w (ZC.mass p B)) C (hws _ hn)
 linarith

lemma actual_cut_fluctuation (p: P → xR) (hp0: ∀ x,0<=p x) (hp: ∑ x,p x=1)
  (w: xR → xR) (hw: ∀ u,0<=w u) (η: xR) (hη: 0<=η)
  (hws: ∀ u,¬(η<=u∧η<=1-u) → w u=0):
  η^3*(∑ C ∈ d.YE,d.Yo (fun B=>w (ZC.mass p B)) C)<=
   ∑ y,p y*ZC.QC d.YE (d.Yo (fun B=>w (ZC.mass p B))) p y:=by
 exact ZC.fluctuation_lower d.YE d.zeS _
  (fun C _=>d.zaq _ (fun C=>hw _) C) p hp0 hp η hη
  (fun C _ hC=>d.cutLength_balanced p w η hws C hC)

end WeakPinned.Yn.Yi

namespace WeakPinned.Yn.Yi
open MeasureTheory
variable {P: Type u2} [zk P] [zi P]
variable (d: Yi P)

omit [zk P] [zi P] in
lemma zcq (x y z: P) (hxy: x≠y) (hyz: y≠z) (hxz: x≠z)
  (hlt: d.value x y<d.value y z): d.value x z=d.value x y:=by
 have h1:=d.ultra x y z hxy hyz hxz
 rw [min_eq_left (le_of_lt hlt)] at h1
 apply jM _ h1
 by_contra! hn
 have h2:=d.ultra x z y hxz hyz.symm hxy
 rw [d.symm z y] at h2
 exact (lt_min hn hlt).not_ge h2

def Zz (x y: P) (u: xR): zd P:=
 zb.filter (fun z=>z=y∨(z≠x∧u<=d.value y z-d.value x z))

lemma differenceTail_pos (x y: P) (hxy: x≠y) (u: xR) (hu: 0<u):
   d.Zz x y u=d.cell (d.value x y+u) y:=by
 ext z
 simp only [Zz,zp,zJ,true_and,mem_cell,share]
 by_cases hzy: z=y
 · simp [hzy]
 by_cases hzx: z=x
 · subst z
   have hlt: ¬d.value x y+u<=d.value y x:=by rw [d.symm y x]; linarith
   simp [hxy,hxy.symm,hlt]
 · simp only [hzx,ne_eq,false_or,J5,true_and,eq_comm (a:=y) (b:=z),hzy]
   constructor
   · intro h
     have hlt: d.value x z<d.value z y:=by rw [d.symm z y]; linarith
     have he:=d.zcq x z y (qQ hzx) hzy hxy hlt
     linarith
   · intro h
     have hlt: d.value x y<d.value y z:=by linarith
     rw [d.zcq x y z hxy (qQ hzy) (qQ hzx) hlt]
     linarith

lemma differenceTail_neg_compl (x y: P) (hxy: x≠y) (u: xR) (hu: u<0)
   (hne: ∀ z,u≠d.value x y-d.value x z):
   (d.Zz x y u)ᶜ=d.cell (d.value x y-u) x:=by
 ext z
 simp only [wG,Zz,zp,zJ,true_and,mem_cell,share]
 by_cases hzx: z=x
 · subst z
   simp [hxy]
 by_cases hzy: z=y
 · subst z
   have hlt: ¬d.value x y-u<=d.value x y:=by linarith
   simp [hxy,hxy.symm,hlt]
 · simp only [hzy,false_or,ne_eq,J5,true_and,eq_comm (a:=x) (b:=z),hzx,not_le]
   constructor
   · intro h
     have hlt: d.value y z<d.value z x:=by rw [d.symm z x]; linarith
     have he:=d.zcq y z x (qQ hzy) hzx hxy.symm hlt
     rw [d.symm y x] at he
     linarith
   · intro h
     have hlt: d.value y x<d.value x z:=by rw [d.symm y x]; linarith
     have he:=d.zcq y x z hxy.symm (qQ hzx) (qQ hzy) hlt
     rw [d.symm y x] at he
     have hn:=hne z
     rw [he]
     rcases lt_or_eq_of_le h with h | h
     · linarith
     · exfalso
       apply hn
       linarith

lemma mass_compl (p: P → xR) (hp: ∑ x,p x=1) (C: zd P):
  ZC.mass p Cᶜ=1-ZC.mass p C:=by
 have hh:=zd.sum_add_sum_compl C p
 simp only [ZC.mass]
 rw [hp] at hh
 linarith

lemma zbp (p: P → xR) (hp: ∑ x,p x=1) (w: xR → xR)
   (hw: ∀ u,w (1-u)=w u) (x y: P) (hxy: x≠y):
   ∀ᵐ u: xR,w (ZC.mass p (d.Zz x y u))=
    (if d.value x y<d.value x y+u then w (ZC.mass p (d.cell (d.value x y+u) y)) else 0)+
    (if d.value x y<d.value x y-u then w (ZC.mass p (d.cell (d.value x y-u) x)) else 0):=by
 have hn: ∀ᵐ u: xR,∀ z: P,u≠d.value x y-d.value x z:=
   ae_all_iff.mpr (fun z=>volume.ae_ne _)
 filter_upwards [hn,volume.ae_ne (0: xR)] with u hne hu
 rcases lt_or_gt_of_ne hu with hu | hu
 · have he:=d.differenceTail_neg_compl x y hxy u hu hne
   have hm:=mass_compl p hp (d.Zz x y u)
   rw [he] at hm
   rw [if_neg (by linarith),if_pos (by linarith),zero_add,hm,hw]
 · rw [d.differenceTail_pos x y hxy u hu,if_pos (by linarith),if_neg (by linarith),add_zero]

end WeakPinned.Yn.Yi

namespace WeakPinned.Yn.Yi
open MeasureTheory
variable {P: Type u3} [zk P] [zi P]
variable (d: Yi P)

def WX (f: zd P → xR) (a: xR) (x: P) (r: xR): xR:=
 if a<r then f (d.cell r x) else 0

omit [zi P] in
lemma measurable_aboveCell (f: zd P → xR) (a: xR) (x: P):
   zr (d.WX f a x):=by
 apply qE (measurableSet_lt zE j1)
 · exact (zV f).comp (d.zaE x)
 · exact zE

omit [zi P] in
lemma Q4 (f: zd P → xR) (hfs: ∀ x,f {x}=0)
   (a: xR) (ha: -d.radius<=a) (x: P): zx (d.WX f a x):=by
 apply ZX (d.measurable_aboveCell f a x)
     (C:=∑ C: zd P,|f C|) (a:= -d.radius) (b:=d.radius)
 · intro r
   unfold WX
   split_ifs
   · simpa only [zF] using (JB (s:=zb) (f:=fun C: zd P=> |f C|)
      (fun _ _=>abs_nonneg _) (zJ (d.cell r x)))
   · simpa using zq (fun C (_: C ∈ (zb: zd (zd P)))=>abs_nonneg (f C))
 · intro r hr
   rcases not_and_or.mp hr with hlo | hhi
   · have hh: ¬a<r:=by have:=jo hlo; linarith
     simp [WX,hh]
   · simp [WX,d.zb8 (jo hhi) x,hfs]

lemma sum_cut_separation (f: zd P → xR) (r: xR) (x y: P) (hxy: x≠y):
   (∑ C ∈ d.cells r,f C*|ZC.zdJ C x-ZC.zdJ C y|)=
    d.WX f (d.value x y) x r+d.WX f (d.value x y) y r:=by
 have hmem (z: P) (C: zd P) (hC: C ∈ d.cells r): z ∈ C ↔ C=d.cell r z:=
   ⟨fun hz=>d.WR hC hz,fun he=>by rw [he]; exact d.self_mem_cell r z⟩
 by_cases hr: r<=d.value x y
 · have hce: d.cell r x=d.cell r y:=d.zad (qY hr)
   have hz: ∑ C ∈ d.cells r,f C*|ZC.zdJ C x-ZC.zdJ C y|=0:=by
    apply jm
    intro C hC
    have hm: x ∈ C ↔ y ∈ C:=by rw [hmem x C hC,hmem y C hC,hce]
    simp only [ZC.zdJ,hm,sub_self,abs_zero,mul_zero]
   simp [hz,WX,not_lt.mpr hr]
 · have hlt: d.value x y<r:=jo hr
   have hns: ¬d.share r x y:=by simpa [share,hxy] using hr
   have he (C: zd P) (hC: C ∈ d.cells r):
      f C*|ZC.zdJ C x-ZC.zdJ C y| =
       (if C=d.cell r x then f (d.cell r x) else 0)+
       (if C=d.cell r y then f (d.cell r y) else 0):=by
    by_cases hx: x ∈ C<;>by_cases hy: y ∈ C
    · have hc:=d.WR hC hx
      have hh: d.share r x y:=by rwa [hc,d.mem_cell] at hy
      exact (hns hh).elim
    · have hc:=(hmem x C hC).mp hx
      have hn: C≠d.cell r y:=fun h=>hy ((hmem y C hC).mpr h)
      simp only [ZC.zdJ,if_pos hx,if_neg hy,sub_zero,abs_one,mul_one,if_pos hc,if_neg hn,add_zero]
      rw [hc]
    · have hc:=(hmem y C hC).mp hy
      have hn: C≠d.cell r x:=fun h=>hx ((hmem x C hC).mpr h)
      simp only [ZC.zdJ,if_neg hx,if_pos hy,zero_sub,abs_neg,abs_one,mul_one,if_pos hc,if_neg hn,zero_add]
      rw [hc]
    · have hn1: C≠d.cell r x:=fun h=>hx ((hmem x C hC).mpr h)
      have hn2: C≠d.cell r y:=fun h=>hy ((hmem y C hC).mpr h)
      simp [ZC.zdJ,hx,hy,hn1,hn2]
   rw [ze rfl he,zh]
   simp [d.W5,WX,hlt]

lemma cut_distance_two_integrals (f: zd P → xR) (hfu: f zb=0)
  (hfs: ∀ x,f {x}=0) (x y: P) (hxy: x≠y):
  ZC.distance d.YE (d.Yo f) x y=
   (∫ r,d.WX f (d.value x y) x r)+(∫ r,d.WX f (d.value x y) y r):=by
 rw [ZC.distance,← d.zcE f hfu hfs (fun C=> |ZC.zdJ C x-ZC.zdJ C y|)]
 simp only [d.sum_cut_separation f _ x y hxy]
 exact integral_add (d.Q4 f hfs _ (abs_le.mp (d.ZG x y)).1 x)
  (d.Q4 f hfs _ (abs_le.mp (d.ZG x y)).1 y)

end WeakPinned.Yn.Yi

namespace WeakPinned.Yn.Yi
open MeasureTheory
variable {P: Type u4} [zk P] [zi P]
variable (d: Yi P)

lemma cut_projection (p: P → xR) (hp: ∑ x,p x=1) (w: xR → xR)
  (hwu: w 1=0) (hws: ∀ x,w (p x)=0) (hwsym: ∀ u,w (1-u)=w u)
  (x y: P) (hxy: x≠y):
  ZC.distance d.YE (d.Yo (fun C=>w (ZC.mass p C))) x y=
   ∫ u,w (ZC.mass p (d.Zz x y u)):=by
 let f: zd P → xR:=fun C=>w (ZC.mass p C)
 have hfu: f zb=0:=by simpa [f,ZC.mass,hp] using hwu
 have hfs: ∀ z,f {z}=0:=by intro z; simpa [f,ZC.mass] using hws z
 have hi (z: P):=d.Q4 f hfs (d.value x y)
  (abs_le.mp (d.ZG x y)).1 z
 have hiY: zx (fun u=>d.WX f (d.value x y) y (d.value x y+u)):=by
  exact ((q9 volume (d.value x y)).integrable_comp (hi y).aestronglyMeasurable).mpr (hi y)
 have hiX: zx (fun u=>d.WX f (d.value x y) x (d.value x y-u)):=
  (JG _ _).mpr (hi x)
 rw [d.cut_distance_two_integrals f hfu hfs x y hxy]
 have he:=jD (d.zbp p hp w hwsym x y hxy)
 change (∫ u,w (ZC.mass p (d.Zz x y u)))=
  ∫ u,d.WX f (d.value x y) y (d.value x y+u)+d.WX f (d.value x y) x (d.value x y-u) at he
 rw [he,integral_add hiY hiX,integral_add_left_eq_self,J8]
 exact add_comm _ _

end WeakPinned.Yn.Yi

namespace WeakPinned.Tail
open MeasureTheory
open scoped NNReal
variable {P: Type u5} [zk P]

def step (a u: xR): xR:=if u<=a then 1 else 0

def law (b: xR) (p: P → xR) (f: P → xR) (u: xR): xR:=b+∑ z,p z*step (f z) u

lemma measurable_step (a: xR): zr (step a):=by
 exact qE (jZ j1 zE) zE zE

lemma zfa (b: xR) (p f: P → xR): zr (law b p f):=
 zE.add (wS _ (fun _z _=>zE.mul (measurable_step _)))

lemma step_difference (a b u: xR): |step a u-step b u| =
   if min a b<u∧u<=max a b then 1 else 0:=by
 unfold step
 rcases le_total a b with h | h
 · rw [min_eq_left h,Jr h]
   by_cases hua: u<=a
   · have hub: u<=b:=hua.trans h
     simp [hua,hub,not_lt.mpr hua]
   · have hau: a<u:=jo hua
     by_cases hub: u<=b<;>simp [hua,hub,hau]
 · rw [min_eq_right h,Jk h]
   by_cases hub: u<=b
   · have hua: u<=a:=hub.trans h
     simp [hua,hub,not_lt.mpr hub]
   · have hbu: b<u:=jo hub
     by_cases hua: u<=a<;>simp [hua,hub,hbu]

lemma zbq (a b: xR): (fun u=> |step a u-step b u|)=
  (Jc (min a b) (max a b)).indicator (fun _: xR=>1):=by
 funext u
 simp [step_difference,jO]

lemma za9 (a b: xR): zx (fun u=> |step a u-step b u|):=by
 rw [zbq,jQ jP]
 exact jY (by rw [Jm]; exact jA)

lemma integral_step_difference (a b: xR): (∫ u,|step a u-step b u|)= |a-b| :=by
 rw [zbq,j5 jP]
 simp only [jT,zm.restrict_apply_univ,JK,mul_one,JZ,Jm]
 rw [jq (sub_nonneg.mpr (min_le_max (a:=a) (b:=b)))]
 rcases le_total a b with hh | hh
 · simp [Jr hh,min_eq_left hh,Wg (sub_nonpos.mpr hh)]
 · simp [Jk hh,min_eq_right hh,zW (sub_nonneg.mpr hh)]

lemma law_difference_bound (b: xR) (p f g: P → xR) (hp: ∀ z,0<=p z) (u: xR):
  |law b p f u-law b p g u| <= ∑ z,p z*|step (f z) u-step (g z) u| :=by
 have he: law b p f u-law b p g u=∑ z,p z*(step (f z) u-step (g z) u):=by
  simp only [law,mul_sub,zy]
  ring
 rw [he]
 calc
  _<= ∑ z,|p z*(step (f z) u-step (g z) u)| :=jc _ _
  _=_:=by simp only [abs_mul,zW (hp _)]

lemma lipschitz_tail_bound (b: xR) (p f g: P → xR) (hp: ∀ z,0<=p z)
  (w: xR → xR) (Λ: ℝ≥0) (hw: LipschitzWith Λ w):
  (∫ u,|w (law b p f u)-w (law b p g u)|)<=(Λ:xR)*∑ z,p z*|f z-g z| :=by
 let h: xR → xR:=fun u=>(Λ:xR)*∑ z,p z*|step (f z) u-step (g z) u|
 have hi: zx h:=(zt (s:=zb)
  (fun z _=>(za9 (f z) (g z)).const_mul (p z))).const_mul _
 have hb (u: xR): |w (law b p f u)-w (law b p g u)| <=h u:=by
  have hh:=hw.norm_sub_le (law b p f u) (law b p g u)
  simp only [zF] at hh
  exact hh.trans (zc (law_difference_bound b p f g hp u) Λ.coe_nonneg)
 have hm: zr (fun u=> |w (law b p f u)-w (law b p g u)|):=
  ((hw.continuous.measurable.comp (zfa b p f)).sub
   (hw.continuous.measurable.comp (zfa b p g))).abs
 have hi' :=hi.mono' hm.aestronglyMeasurable (zH (fun u=>by
  simpa only [zF,abs_abs] using hb u))
 calc
  _<= ∫ u,h u:=integral_mono hi' hi hb
  _=_:=by
   simp only [h,zI]
   rw [zK _ (fun z _=>(za9 (f z) (g z)).const_mul (p z))]
   simp only [zI,integral_step_difference]

end WeakPinned.Tail

namespace WeakPinned.Yn.Yi
open MeasureTheory
variable {P: Type u6} [zk P] [zi P]
variable (d: Yi P)

omit [zi P] in
lemma integrable_cellWeight (f: zd P → xR) (hfu: f zb=0)
   (hfs: ∀ x,f {x}=0) (x: P): zx (fun r=>f (d.cell r x)):=by
 apply ZX ((zV f).comp (d.zaE x))
   (C:=∑ C: zd P,|f C|) (a:= -d.radius) (b:=d.radius)
 · intro r
   simpa only [jk,zF] using (JB (s:=zb) (f:=fun C: zd P=> |f C|)
     (fun _ _=>abs_nonneg _) (zJ (d.cell r x)))
 · intro r hr
   change f (d.cell r x)=0
   rcases not_and_or.mp hr with hlo | hhi
   · rw [d.zaX (le_of_lt (jo hlo)),hfu]
   · rw [d.zb8 (jo hhi),hfs]

lemma cut_root_projection (f: zd P → xR) (hfu: f zb=0)
  (hfs: ∀ x,f {x}=0) (y: P):
  ZC.YU d.YE (d.Yo f) y= ∫ r,f (d.cell r y):=by
 rw [ZC.YU,← d.zcE f hfu hfs (fun C=>ZC.zdJ C y)]
 apply jD
 apply zH
 intro r
 have he (C: zd P) (hC: C ∈ d.cells r): f C*ZC.zdJ C y=
    if C=d.cell r y then f (d.cell r y) else 0:=by
  by_cases hy: y ∈ C
  · have hc:=d.WR hC hy
    subst C
    simp [ZC.zdJ,d.self_mem_cell]
  · have hn: C≠d.cell r y:=fun h=>hy (h ▸ d.self_mem_cell r y)
    simp [ZC.zdJ,hy,hn]
 change (∑ C ∈ d.cells r,f C*ZC.zdJ C y)=f (d.cell r y)
 rw [ze rfl he]
 simp [d.W5]

lemma integrable_differenceTail (p: P → xR) (hp: ∑ x,p x=1) (w: xR → xR)
  (hws: ∀ x,w (p x)=0) (hwsym: ∀ u,w (1-u)=w u)
  (x y: P) (hxy: x≠y): zx (fun u=>w (ZC.mass p (d.Zz x y u))):=by
 let f: zd P → xR:=fun C=>w (ZC.mass p C)
 have hfs: ∀ z,f {z}=0:=by intro z; simpa [f,ZC.mass] using hws z
 have hi (z: P):=d.Q4 f hfs (d.value x y)
  (abs_le.mp (d.ZG x y)).1 z
 have hiY: zx (fun u=>d.WX f (d.value x y) y (d.value x y+u)):=
  ((q9 volume (d.value x y)).integrable_comp (hi y).aestronglyMeasurable).mpr (hi y)
 have hiX: zx (fun u=>d.WX f (d.value x y) x (d.value x y-u)):=
  (JG _ _).mpr (hi x)
 apply (hiY.add hiX).congr
 filter_upwards [d.zbp p hp w hwsym x y hxy] with u hu
 exact hu.symm

end WeakPinned.Yn.Yi

namespace WeakPinned.Tail
open MeasureTheory Yn
open scoped NNReal
variable {P: Type u7} [zk P] [zi P]

def Qr (p: P → xR) (x y z: P): xR:=if z=x∨z=y then 0 else p z

omit [zk P] in
lemma offTwo_nonneg (p: P → xR) (hp: ∀ z,0<=p z) (x y z: P): 0<=Qr p x y z:=by
 unfold Qr
 split_ifs<;>simp [hp]

lemma zau (p: P → xR) (C: zd P): ZC.mass p C=∑ z,if z ∈ C then p z else 0:=by
 simp [ZC.mass]

lemma zdK (d: Yi P) (p: P → xR) (x y: P) (hxy: x≠y) (u: xR):
  ZC.mass p (d.Zz x y u)=
    law (p y) (Qr p x y) (fun z=>d.value y z-d.value x z) u:=by
 rw [zau]
 have he (z: P): (if z ∈ d.Zz x y u then p z else 0)=
    (if z=y then p y else 0)+Qr p x y z*step (d.value y z-d.value x z) u:=by
  by_cases hy: z=y
  · subst z; simp [Yi.Zz,Qr]
  by_cases hx: z=x
  · subst z; simp [Yi.Zz,Qr,hxy]
  · simp [Yi.Zz,Qr,step,hx,hy,mul_ite]
 simp only [he,zh]
 simp [law]

lemma zfw (d: Yi P) (p: P → xR) (x y: P) (hx: p x=0) (hxy: x≠y) (c u: xR):
  ZC.mass p (d.cell (u-c) y)=law (p y) (Qr p x y) (fun z=>d.value y z+c) u:=by
 rw [zau]
 have he (z: P): (if z ∈ d.cell (u-c) y then p z else 0)=
    (if z=y then p y else 0)+Qr p x y z*step (d.value y z+c) u:=by
  by_cases hy: z=y
  · subst z; simp [Qr,d.self_mem_cell]
  by_cases hz: z=x
  · subst z; simp [Qr,hx,hxy]
  · have hh: u-c<=d.value y z ↔ u<=d.value y z+c:=by constructor<;>intro hh<;>linarith
    simp [Yi.mem_cell,Yi.share,Qr,step,hz,hy,qQ hy,hh,mul_ite]
 simp only [he,zh]
 simp [law]

lemma zeT (d d' : Yi P) (p: P → xR) (hp0: ∀ z,0<=p z) (hp: ∑ z,p z=1)
  (w: xR → xR) (Λ: ℝ≥0) (hw: LipschitzWith Λ w)
  (hwu: w 1=0) (hws: ∀ z,w (p z)=0) (hwsym: ∀ u,w (1-u)=w u)
  (x y: P) (hpx: p x=0) (hxy: x≠y) (c: xR):
  |ZC.distance d.YE (d.Yo (fun C=>w (ZC.mass p C))) x y-
   ZC.YU d'.YE (d'.Yo (fun C=>w (ZC.mass p C))) y| <=
   (Λ:xR)*∑ z,Qr p x y z*|d.value y z-d.value x z-(d'.value y z+c)| :=by
 let f: zd P → xR:=fun C=>w (ZC.mass p C)
 have hfu: f zb=0:=by simpa [f,ZC.mass,hp] using hwu
 have hfs: ∀ z,f {z}=0:=by intro z; simpa [f,ZC.mass] using hws z
 let a:=law (p y) (Qr p x y) (fun z=>d.value y z-d.value x z)
 let b:=law (p y) (Qr p x y) (fun z=>d'.value y z+c)
 have hia: zx (fun u=>w (a u)):=by
  simpa only [zdK d p x y hxy] using
   d.integrable_differenceTail p hp w hws hwsym x y hxy
 have hib0:=d'.integrable_cellWeight f hfu hfs y
 have hib: zx (fun u=>w (b u)):=by
  have hh:=((q0 volume (-c)).integrable_comp hib0.aestronglyMeasurable).mpr hib0
  simpa only [jk,f,← Jy,zfw d' p x y hpx hxy c] using hh
 have he: (∫ u,w (b u))=ZC.YU d'.YE (d'.Yo f) y:=by
  rw [d'.cut_root_projection f hfu hfs y]
  have hh:=integral_add_right_eq_self (μ:=volume) (fun r=>f (d'.cell r y)) (-c)
  simpa only [f,← Jy,zfw d' p x y hpx hxy c] using hh
 rw [d.cut_projection p hp w hwu hws hwsym x y hxy,← he]
 simp only [zdK d p x y hxy]
 change |(∫ u,w (a u))-(∫ u,w (b u))| <=_
 rw [← integral_sub hia hib]
 calc
  _<= ∫ u,|w (a u)-w (b u)| :=by simpa only [zF] using j3 (fun u=>w (a u)-w (b u))
  _<=_:=lipschitz_tail_bound (p y) (Qr p x y) _ _ (offTwo_nonneg p hp0 x y) w Λ hw

end WeakPinned.Tail

namespace WeakPinned.YH
variable {K: Type u8} [Field K]

lemma paired_log (v: AbsoluteValue K xR) (a b c d z w t: K)
  (hc: c≠a) (hz: z≠a) (hcz: c≠z) (ht: t≠0)
  (hcd: (c-a)*(d-b)=t) (hzw: (z-a)*(w-b)=t):
  -zn (v (w-d))= -zn (v (c-z))+zn (v (z-a))-
   zn (v t)+zn (v (c-a)):=by
 rw [paired_difference a b c d z w t hc hz hcd hzw,
  map_div₀,map_mul,map_mul,
  Real.log_div (qX (v.pos ht).ne' (v.pos (zT.mpr hcz)).ne')
   (qX (v.pos (zT.mpr hz)).ne' (v.pos (zT.mpr hc)).ne'),
  JI (v.pos ht).ne' (v.pos (zT.mpr hcz)).ne',
  JI (v.pos (zT.mpr hz)).ne' (v.pos (zT.mpr hc)).ne']
 ring

lemma zc6 (v: AbsoluteValue K xR) (a b: K): v (a-b)=v (b-a):=by
 rw [← neg_sub b a,map_neg_eq_map]

lemma zeU {P: Type u9} (Z1 Z2: P → K) (Yc: zg Z1)
  (Yd: zg Z2) (v: AbsoluteValue K xR) (x y z: P)
  (hxy: x≠y) (hxz: x≠z) (hyz: y≠z) (t: K)
  (hy: (Z1 x-Z1 y)*(Z2 x-Z2 y)=t)
  (hz: (Z1 x-Z1 z)*(Z2 x-Z2 z)=t):
  -zn (v (Z2 y-Z2 z))= -zn (v (Z1 y-Z1 z))-
   (-zn (v (Z1 x-Z1 z)))-zn (v t)-(-zn (v (Z1 x-Z1 y))):=by
 have ht: t≠0:=by rw [← hy]; exact qX (zT.mpr (Yc.ne hxy)) (zT.mpr (Yd.ne hxy))
 have hh:=paired_log v (Z1 x) (Z2 x) (Z1 y) (Z2 y) (Z1 z) (Z2 z) t
  (Yc.ne hxy.symm) (Yc.ne hxz.symm) (Yc.ne hyz) ht
  (by convert hy using 1; ring) (by convert hz using 1; ring)
 rw [zc6 v (Z2 z) (Z2 y),zc6 v (Z1 z) (Z1 x),
  zc6 v (Z1 y) (Z1 x)] at hh
 linarith
end WeakPinned.YH

end OAI
end

section
namespace OAI

universe u1 u2 u3 u4 u5 u6 u7 u8 u9 u10

open NumberField
open scoped BigOperators
open MeasureTheory
open scoped Topology
open MeasureTheory
open scoped Topology ENNReal
open MeasureTheory NumberField
open scoped BigOperators
open scoped BigOperators
open MeasureTheory
open Filter
open scoped Topology
open scoped BigOperators
open Filter
open scoped Topology
open MeasureTheory
open scoped BigOperators
open scoped BigOperators

namespace WeakPinned.Yn.Yi
open MeasureTheory ZC
open scoped BigOperators
variable {P: Type u1} [zk P] [zi P]
variable (d: Yi P)

lemma cutLength_bound (f: zd P → xR) (hfu: f zb=0)
  (hfs: ∀ x,f {x}=0) (C: zd P):
  |d.Yo f C|<=2*d.radius*|f C| :=by
 rw [← zF,Yo]
 apply (j3 _).trans
 exact Q7 d.zbB (d.QK f hfu hfs C).norm
  (d.zfH f C) (fun r hr=>by rw [d.zfv f hfu hfs C r hr,norm_zero])

lemma sum_cutLength_univ (f: zd P → xR) (g: zd P → xR):
  (∑ C ∈ d.YE,d.Yo f C*g C)=∑ C,d.Yo f C*g C:=by
 exact qC (j9 _) (fun C _ hC=>by rw [d.cutLength_outside f C hC,zero_mul])

lemma cutLength_mul (f g: zd P → xR) (C: zd P):
  d.Yo (fun B=>f B*g B) C=d.Yo f C*g C:=by
 unfold Yo
 rw [← JU]
 congr 1
 funext r
 simp only [zdj,ite_mul,zero_mul]

lemma zb3 (f g: zd P → xR)
  (hfu: f zb=0) (hfs: ∀ x,f {x}=0)
  (hgu: g zb=0) (hgs: ∀ x,g {x}=0) (C: zd P):
  |d.Yo f C-d.Yo g C|<=d.Yo (fun B=> |f B-g B|) C:=by
 rw [Yo,Yo,← integral_sub (d.QK f hfu hfs C) (d.QK g hgu hgs C)]
 rw [← zF]
 apply (j3 _).trans_eq
 congr 1
 funext r
 simp only [zdj,zF]
 split_ifs<;>simp

lemma distance_cut_difference (f g: zd P → xR)
  (hfu: f zb=0) (hfs: ∀ x,f {x}=0)
  (hgu: g zb=0) (hgs: ∀ x,g {x}=0) (x y: P):
  |distance d.YE (d.Yo f) x y-distance d.YE (d.Yo g) x y|<=
   ∑ C ∈ d.YE,d.Yo (fun B=> |f B-g B|) C:=by
 unfold distance
 rw [← zy]
 apply (jc _ _).trans
 apply zf
 intro C hC
 rw [← sub_mul,abs_mul,abs_abs]
 have hi: |zdJ C x-zdJ C y|<=1:=by unfold zdJ; split_ifs<;>norm_num
 have h1:=zs (d.zb3 f g hfu hfs hgu hgs C) (abs_nonneg (zdJ C x-zdJ C y))
 exact h1.trans (by simpa using zc hi (d.zaq _ (fun B=>abs_nonneg _) C))

lemma root_cut_difference (f g: zd P → xR)
  (hfu: f zb=0) (hfs: ∀ x,f {x}=0)
  (hgu: g zb=0) (hgs: ∀ x,g {x}=0) (y: P):
  |YU d.YE (d.Yo f) y-YU d.YE (d.Yo g) y|<=
   ∑ C ∈ d.YE,d.Yo (fun B=> |f B-g B|) C:=by
 unfold YU
 rw [← zy]
 apply (jc _ _).trans
 apply zf
 intro C hC
 rw [← sub_mul,abs_mul]
 have hi: |zdJ C y|<=1:=by unfold zdJ; split_ifs<;>norm_num
 have h1:=zs (d.zb3 f g hfu hfs hgu hgs C) (abs_nonneg (zdJ C y))
 exact h1.trans (by simpa using zc hi (d.zaq _ (fun B=>abs_nonneg _) C))

lemma cost_cut_formula (f: zd P → xR) (p a: P → xR):
  zbi d.YE (d.Yo f) p a=
   ∑ C ∈ d.YE,d.Yo (fun B=>f B*|ZC.mass p B-ZC.mass a B|) C:=by
 simp only [zbi,d.cutLength_mul]

variable {Ω: Type u2} [zu Ω] (D: Ω → Yi P)
 (hD: ∀ x y,zr (fun ω=>(D ω).value x y))
include hD
lemma measurable_cutLength_param (f: zd P → xR) (C: zd P):
  zr (fun ω=>(D ω).Yo f C):=by
 have hm: zr (fun p: Ω×xR=>(D p.1).zdj f C p.2):=
  (zV (fun s: zd (zd P)=>if C ∈ s then f C else 0)).comp
  (zay (P:=P) (Ω:=Ω×xR) (fun p: Ω×xR=>D p.1)
   (fun x y=>(hD x y).comp zY) JC z2)
 exact hm.stronglyMeasurable.integral_prod_right.measurable

lemma integrable_cutLength_param {μ: zm Ω}
  (hi: ∀ x y,zx (fun ω=>(D ω).value x y) μ)
  (f: zd P → xR) (hfu: f zb=0) (hfs: ∀ x,f {x}=0) (C: zd P):
  zx (fun ω=>(D ω).Yo f C) μ:=by
 apply (((Qt D hi).const_mul 2).mul_const |f C|).mono'
  (measurable_cutLength_param D hD f C).aestronglyMeasurable
 exact zH (fun ω=>(D ω).cutLength_bound f hfu hfs C)

lemma zb4 {μ: zm Ω}
  (hi: ∀ x y,zx (fun ω=>(D ω).value x y) μ)
  (f g: zd P → xR) (hfu: f zb=0) (hfs: ∀ x,f {x}=0):
  zx (fun ω=> ∑ C ∈ (D ω).YE,(D ω).Yo f C*g C) μ:=by
 simp only [sum_cutLength_univ]
 exact zt _ (fun C _=>(integrable_cutLength_param D hD hi f hfu hfs C).mul_const (g C))

lemma zaG {μ: zm Ω}
  (hi: ∀ x y,zx (fun ω=>(D ω).value x y) μ)
  (f: zd P → xR) (hfu: f zb=0) (hfs: ∀ x,f {x}=0) (x y: P):
  zx (fun ω=>distance (D ω).YE ((D ω).Yo f) x y) μ:=
 zb4 D hD hi f (fun B=> |zdJ B x-zdJ B y|) hfu hfs

lemma zaw {μ: zm Ω}
  (hi: ∀ x y,zx (fun ω=>(D ω).value x y) μ)
  (f: zd P → xR) (hfu: f zb=0) (hfs: ∀ x,f {x}=0) (y: P):
  zx (fun ω=>YU (D ω).YE ((D ω).Yo f) y) μ:=
 zb4 D hD hi f (fun B=>zdJ B y) hfu hfs
end WeakPinned.Yn.Yi

namespace WeakPinned.ZC
lemma zdL (δ: xR): LipschitzWith 1 (Z3 δ):=by
 rw [lipschitzWith_iff_dist_le_mul]
 intro x y
 simpa only [J1,w3,one_mul] using ze9 δ x y
end WeakPinned.ZC

namespace WeakPinned.Zi
open Yn MeasureTheory Yq ZC
open scoped BigOperators
variable {P: Type u3} [zk P] [zi P]
variable {K: Type u4} [Field K] [zD K]
variable (Z1 Z2: P → K) (Yc: zg Z1) (Yd: zg Z2)
include Yc Yd

lemma arch_cross_defect (v: zC K) (x y z: P)
  (hxy: x≠y) (hxz: x≠z) (hyz: y≠z) (t: K)
  (hy: (Z1 x-Z1 y)*(Z2 x-Z2 y)=t) (hz: (Z1 x-Z1 z)*(Z2 x-Z2 z)=t):
  (fun ω=>(arch Z1 v ω).value y z-(arch Z1 v ω).value x z-
   ((arch Z2 v ω).value y z+(zn (v t)-zn (v (Z1 x-Z1 y)))))=ᵐ[YT.YA]
  (fun ω=>YT.error ω (v.embedding (Z1 y)) (v.embedding (Z1 z))-
   YT.error ω (v.embedding (Z1 x)) (v.embedding (Z1 z))-
   YT.error ω (v.embedding (Z2 y)) (v.embedding (Z2 z))):=by
 have he:=YH.zeU Z1 Z2 Yc Yd v.val x y z hxy hxz hyz t hy hz
 filter_upwards [QI Z1 Yc v hyz,QI Z1 Yc v hxz,QI Z2 Yd v hyz] with ω ha hb hc
 rw [ha,hb,hc]
 simp only [YT.error,← map_sub,zC.norm_embedding_eq]
 change -zn (v (Z2 y-Z2 z))= -zn (v (Z1 y-Z1 z)) -
  -zn (v (Z1 x-Z1 z)) - zn (v t) - -zn (v (Z1 x-Z1 y)) at he
 linarith

lemma arch_cross_defect_mean (v: zC K) (x y z: P)
  (hxy: x≠y) (hxz: x≠z) (hyz: y≠z) (t: K)
  (hy: (Z1 x-Z1 y)*(Z2 x-Z2 y)=t) (hz: (Z1 x-Z1 z)*(Z2 x-Z2 z)=t):
  (∫ ω,|(arch Z1 v ω).value y z-(arch Z1 v ω).value x z-
   ((arch Z2 v ω).value y z+(zn (v t)-zn (v (Z1 x-Z1 y))))| ∂YT.YA)<=12:=by
 have hEq:=arch_cross_defect Z1 Z2 Yc Yd v x y z hxy hxz hyz t hy hz
 have heq:=jD (hEq.fun_comp (abs: xR → xR))
 dsimp only [jk] at heq
 rw [heq]
 have ha:=YT.Y6 (Zq Z1 Yc v hyz)
 have hb:=YT.Y6 (Zq Z1 Yc v hxz)
 have hc:=YT.Y6 (Zq Z2 Yd v hyz)
 have hh:=integral_mono ((ha.sub hb).sub hc).abs ((ha.abs.add hb.abs).add hc.abs) (fun ω=>
  (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl))
 dsimp only [Wu,jB] at hh
 have hAdd:=integral_add (ha.abs.add hb.abs) hc.abs
 have hAdd2:=integral_add ha.abs hb.abs
 dsimp only [jB] at hAdd hAdd2
 rw [hAdd,hAdd2] at hh
 have h1:=YT.zab (Zq Z1 Yc v hyz)
 have h2:=YT.zab (Zq Z1 Yc v hxz)
 have h3:=YT.zab (Zq Z2 Yd v hyz)
 linarith

lemma arch_fiber_cut (v: zC K) (p: P → xR)
   (hp0: ∀ z,0<=p z) (hp: ∑ z,p z=1) (x y: P) (hpx: p x=0) (hpy: p y≠0)
   (t: K) (ht: ∀ z,p z≠0 → (Z1 x-Z1 z)*(Z2 x-Z2 z)=t)
   (δ: xR) (hδ: 0<=δ) (hps: ∀ z,p z<=δ):
   (∫ ω,|distance (arch Z1 v ω).YE ((arch Z1 v ω).Yo (fun C=>Z3 δ (mass p C))) x y-
    YU (arch Z2 v ω).YE ((arch Z2 v ω).Yo (fun C=>Z3 δ (mass p C))) y| ∂YT.YA)<=12:=by
 have hxy: x≠y:=fun hh=>hpy (hh ▸ hpx)
 let f: zd P → xR:=fun C=>Z3 δ (mass p C)
 have hfu: f zb=0:=by simp only [f,mass,hp]; exact QZ (by linarith)
 have hfs (z): f {z}=0:=by simp only [f,mass,Ja]; exact ZQ (hps z)
 have hl:=Yi.zaG (arch Z1 v) (Zl Z1 Yc v) (YI Z1 Yc v) f hfu hfs x y
 have hr:=Yi.zaw (arch Z2 v) (Zl Z2 Yd v) (YI Z2 Yd v) f hfu hfs y
 let c:=zn (v t)-zn (v (Z1 x-Z1 y))
 let E: YT.YV → xR:=fun ω=> ∑ z,Tail.Qr p x y z*
   |(arch Z1 v ω).value y z-(arch Z1 v ω).value x z-((arch Z2 v ω).value y z+c)|
 have hEi (z: P): zx (fun ω=>Tail.Qr p x y z*
   |(arch Z1 v ω).value y z-(arch Z1 v ω).value x z-((arch Z2 v ω).value y z+c)|) YT.YA:=
   ((((YI Z1 Yc v y z).sub (YI Z1 Yc v x z)).sub
    ((YI Z2 Yd v y z).add (zM c))).abs.const_mul _)
 have hi: zx E YT.YA:=zt _ (fun z _=>hEi z)
 have hh:=integral_mono (hl.sub hr).abs hi (fun ω=>by
   simpa only [f,E,Wu,w3,one_mul] using Tail.zeT
    (arch Z1 v ω) (arch Z2 v ω) p hp0 hp (Z3 δ) 1 (zdL δ)
    (QZ (by linarith)) (fun z=>ZQ (hps z)) (zeu δ) x y hpx hxy c)
 apply hh.trans
 unfold E
 rw [zK zb (fun z _=>hEi z)]
 simp only [zI]
 apply le_trans (zf (fun z _=>show Tail.Qr p x y z*_<=12*p z from ?_))
   (by rw [← zl,hp,mul_one])
 by_cases hzx: z=x
 · subst z; simp [Tail.Qr,hpx]
 by_cases hzy: z=y
 · subst z; simp only [Tail.Qr,or_true,reduceIte,zero_mul]; exact mul_nonneg (by norm_num) (hp0 y)
 by_cases hpz: p z=0
 · simp [Tail.Qr,hzx,hzy,hpz]
 · simp only [Tail.Qr,hzx,hzy,or_self,reduceIte]
   have he:=arch_cross_defect_mean Z1 Z2 Yc Yd v x y z hxy (qQ hzx) (qQ hzy) t (ht y hpy) (ht z hpz)
   dsimp [c]
   simpa [mul_comm] using zc he (hp0 z)

end WeakPinned.Zi

namespace WeakPinned.Zi
open Yn MeasureTheory Yq ZC
open scoped BigOperators
variable {P: Type u5} [zk P] [zi P]
variable {K: Type u6} [Field K] [zD K]
variable (Z1 Z2: P → K) (Yc: zg Z1) (Yd: zg Z2)
include Yc Yd

lemma finite_fiber_cut (v: JM K) (p: P → xR)
   (hp0: ∀ z,0<=p z) (hp: ∑ z,p z=1) (x y: P) (hpx: p x=0) (hpy: p y≠0)
   (t: K) (ht: ∀ z,p z≠0 → (Z1 x-Z1 z)*(Z2 x-Z2 z)=t)
   (δ: xR) (hδ: 0<=δ) (hps: ∀ z,p z<=δ):
   |distance (finite Z1 Yc v).YE ((finite Z1 Yc v).Yo (fun C=>Z3 δ (mass p C))) x y-
    YU (finite Z2 Yd v).YE ((finite Z2 Yd v).Yo (fun C=>Z3 δ (mass p C))) y|<=0:=by
 have hxy: x≠y:=fun hh=>hpy (hh ▸ hpx)
 let c:=zn (v t)-zn (v (Z1 x-Z1 y))
 have hh:=Tail.zeT (finite Z1 Yc v) (finite Z2 Yd v) p hp0 hp (Z3 δ) 1
   (zdL δ) (QZ (by linarith)) (fun z=>ZQ (hps z))
   (zeu δ) x y hpx hxy c
 simp only [w3,one_mul] at hh
 apply hh.trans
 apply le_of_eq
 apply jm
 intro z _
 by_cases hxz: x=z
 · subst z; simp [Tail.Qr]
 by_cases hyz: y=z
 · subst z; simp [Tail.Qr]
 by_cases hpz: p z=0
 · simp [Tail.Qr,hpz]
 · have he:=YH.zeU Z1 Z2 Yc Yd v.val x y z hxy hxz hyz t (ht y hpy) (ht z hpz)
   change -zn (v (Z2 y-Z2 z))= -zn (v (Z1 y-Z1 z)) -
    -zn (v (Z1 x-Z1 z)) - zn (v t) - -zn (v (Z1 x-Z1 y)) at he
   suffices (finite Z1 Yc v).value y z-(finite Z1 Yc v).value x z-
    ((finite Z2 Yd v).value y z+c)=0 by rw [this,abs_zero,mul_zero]
   simp only [finite,if_neg hyz,if_neg hxz,c]
   linarith

omit [zD K] in
lemma zbr (v: zC K) (p: P → xR)
  (δ: xR) (hpu: Z3 δ (mass p zb)=0) (hps: ∀ x,Z3 δ (mass p {x})=0)
  (x y: P):
  zx (fun ω=> |distance (arch Z1 v ω).YE ((arch Z1 v ω).Yo (fun C=>Z3 δ (mass p C))) x y-
   YU (arch Z2 v ω).YE ((arch Z2 v ω).Yo (fun C=>Z3 δ (mass p C))) y|) YT.YA:=by
 exact ((Yi.zaG (arch Z1 v) (Zl Z1 Yc v)
  (YI Z1 Yc v) _ hpu hps x y).sub
  (Yi.zaw (arch Z2 v) (Zl Z2 Yd v)
   (YI Z2 Yd v) _ hpu hps y)).abs

variable {I: Type u7} [zk I]
omit Z1 Z2 Yc Yd in
def Zg (w: I → xR) (p: I → P → xR) (src: I → P) (δ: xR) (d d' : Yi P): xR:=
 ∑ i,w i*∑ y,p i y*|distance d.YE (d.Yo (fun C=>Z3 δ (mass (p i) C))) (src i) y-
  YU d'.YE (d'.Yo (fun C=>Z3 δ (mass (p i) C))) y|

omit [zD K] in
lemma Q5 (w: I → xR) (p: I → P → xR) (src: I → P)
  (hp: ∀ i,∑ z,p i z=1) (δ: xR) (hδ: 0<=δ) (hps: ∀ i z,p i z<=δ):
  YN Z1 Z2 (Zg w p src δ):=by
 intro v
 apply zt
 intro i _
 apply zx.const_mul
 apply zt
 intro y _
 apply zx.const_mul
 exact zbr Z1 Z2 Yc Yd v (p i) δ
  (by simp only [mass,hp]; exact QZ (by linarith))
  (fun z=>by simp only [mass,Ja]; exact ZQ (hps i z)) (src i) y

lemma zcU (w: I → xR) (p: I → P → xR) (src: I → P) (t: I → K)
  (hw: ∀ i,0<=w i) (hW: ∑ i,w i=1) (hp0: ∀ i z,0<=p i z)
  (hp: ∀ i,∑ z,p i z=1) (hpx: ∀ i,p i (src i)=0)
  (ht: ∀ i z,p i z≠0 → (Z1 (src i)-Z1 z)*(Z2 (src i)-Z2 z)=t i)
  (δ: xR) (hδ: 0<=δ) (hps: ∀ i z,p i z<=δ):
  average Z1 Z2 Yc Yd (Zg w p src δ)<=12:=by
 classical
 have hi (v: zC K) (i: I) (y: P):=
  zbr Z1 Z2 Yc Yd v (p i) δ
    (by simp only [mass,hp]; exact QZ (by linarith))
    (fun z=>by simp only [mass,Ja]; exact ZQ (hps i z)) (src i) y
 have ha (v: zC K):
    (∫ ω,Zg w p src δ (arch Z1 v ω) (arch Z2 v ω) ∂YT.YA)<=12:=by
  unfold Zg
  rw [zK _ (fun i _=>(zt _ (fun y _=>(hi v i y).const_mul (p i y))).const_mul (w i))]
  simp only [zI]
  have he (i: I): (∫ ω,∑ y,p i y*|distance (arch Z1 v ω).YE
     ((arch Z1 v ω).Yo (fun C=>Z3 δ (mass (p i) C))) (src i) y-
     YU (arch Z2 v ω).YE ((arch Z2 v ω).Yo (fun C=>Z3 δ (mass (p i) C))) y| ∂YT.YA)<=12:=by
    rw [zK _ (fun y _=>(hi v i y).const_mul (p i y))]
    simp only [zI]
    calc
     _<= ∑ y,p i y*12:=zf (fun y _=>by
      by_cases hy: p i y=0
      · simp [hy]
      · exact zc (arch_fiber_cut Z1 Z2 Yc Yd v (p i) (hp0 i) (hp i)
         (src i) y (hpx i) hy (t i) (ht i) δ hδ (hps i)) (hp0 i y))
     _=12:=by rw [← zz,hp,one_mul]
  exact (zf (fun i _=>zc (he i) (hw i))).trans_eq
    (by rw [← zz,hW,one_mul])
 have hv (v: JM K):
    Zg w p src δ (finite Z1 Yc v) (finite Z2 Yd v)<=0:=by
  apply Wr
  intro i _
  apply j4 (hw i)
  apply Wr
  intro y _
  by_cases hy: p i y=0
  · simp [hy]
  · exact j4 (hp0 i y) (finite_fiber_cut Z1 Z2 Yc Yd v
     (p i) (hp0 i) (hp i) (src i) y (hpx i) hy (t i) (ht i) δ hδ (hps i))
 change Zx (zbT Z1 Z2 Yc Yd) _ _<=12
 have hh:=zcg (zbT Z1 Z2 Yc Yd) ha (fun v _=>hv v)
 rwa [zal] at hh
end WeakPinned.Zi
namespace WeakPinned.ZC
open MeasureTheory Yn Yq
open scoped BigOperators
variable {P: Type u8} [zk P] [zi P]

lemma zc7 (p: P → xR) (hp: ∑ x,p x=1) (C: zd P): mass p Cᶜ=1-mass p C:=by
 have hh:=qg C p
 rw [hp] at hh
 exact eq_sub_of_add_eq hh

omit [zk P] [zi P] in
lemma zfq (p: P → xR) (δ: xR) (hδ: 0<=δ) (hp: ∀ x,p x<=δ)
  (C: zd P) (hC: C.card<=1): mass p C<=δ:=by
 have hh:=zf (s:=C) (fun x _=>hp x)
 simp only [z4,ju] at hh
 have hc: (C.card:xR)<=1:=by exact_mod_cast hC
 exact hh.trans (by nlinarith)

omit [zk P] [zi P] in
lemma zcr (p a: P → xR) (δ: xR) (hδ: 0<=δ)
  (hp: ∀ x,p x<=δ) (ha: ∀ x,a x<=δ) (C: zd P) (hC: C.card<=1):
  WN δ (mass p C) (mass a C)=0:=by
 simp only [WN,ZQ (zfq p δ hδ hp C hC),
  ZQ (zfq a δ hδ ha C hC),sub_self,abs_zero,zero_mul,add_zero]

lemma cutError_complement (p a: P → xR) (hp: ∑ x,p x=1) (ha: ∑ x,a x=1)
  (δ: xR) (C: zd P):
  WN δ (mass p Cᶜ) (mass a Cᶜ)=WN δ (mass p C) (mass a C):=by
 rw [zc7 p hp,zc7 a ha,cutError_symm]

def zar (d: Yi P) (δ: xR) (p a: P → xR): xR:=
 ∑ C ∈ d.YE,d.Yo (fun B=>WN δ (mass p B) (mass a B)) C

lemma charge_occurrence (d: Yi P) (hn: 2<=za P) (δ: xR) (hδ: 0<=δ)
  (p a: P → xR) (hp: ∑ x,p x=1) (ha: ∑ x,a x=1)
  (hps: ∀ x,p x<=δ) (has: ∀ x,a x<=δ):
  zar d δ p a=Ya d.mass (fun C=>WN δ (mass p C) (mass a C)):=by
 symm
 exact d.za8 hn _ (zcr p a δ hδ hps has)
  (cutError_complement p a hp ha δ)

omit [zi P] in
lemma Zp (p: P → xR) (hp: ∑ x,p x=1) (δ: xR) (hδ: 0<=δ):
  Z3 δ (mass p zb)=0:=by
 simp only [mass,hp]
 exact QZ (by linarith)
omit [zk P] [zi P] in
lemma ZL (p: P → xR) (δ: xR) (hp: ∀ x,p x<=δ) (x: P):
  Z3 δ (mass p {x})=0:=by
 simp only [mass,Ja]
 exact ZQ (hp x)

end WeakPinned.ZC
namespace WeakPinned.Yn.Yi
open ZC MeasureTheory
variable {P: Type u9} [zk P] [zi P]
lemma zdM (d: Yi P) (f g: zd P → xR)
   (hf: f zb=0) (hfs: ∀ x,f {x}=0) (hg: g zb=0) (hgs: ∀ x,g {x}=0)
   (hfg: ∀ C,f C<=g C) (C: zd P): d.Yo f C<=d.Yo g C:=by
 apply integral_mono (d.QK f hf hfs C) (d.QK g hg hgs C)
 intro r
 simp only [zdj]
 split_ifs
 · exact hfg C
 · rfl
end WeakPinned.Yn.Yi

namespace WeakPinned.ZC
open MeasureTheory Yn Yq
variable {P: Type u10} [zk P] [zi P]
lemma distance_change_charge (d: Yi P) (δ: xR) (hδ: 0<=δ) (p a: P → xR)
   (hp: ∑ x,p x=1) (ha: ∑ x,a x=1) (hps: ∀ x,p x<=δ) (has: ∀ x,a x<=δ) (x y: P):
   |distance d.YE (d.Yo (fun C=>Z3 δ (mass p C))) x y-
    distance d.YE (d.Yo (fun C=>Z3 δ (mass a C))) x y|<=zar d δ p a:=by
 apply (d.distance_cut_difference _ _ (Zp p hp δ hδ) (ZL p δ hps)
   (Zp a ha δ hδ) (ZL a δ has) x y).trans
 apply zf
 intro C _
 apply d.zdM
 · simp only [Zp p hp δ hδ,Zp a ha δ hδ,sub_self,abs_zero]
 · intro z; simp only [ZL p δ hps,ZL a δ has,sub_self,abs_zero]
 · simp only [WN,Zp p hp δ hδ,Zp a ha δ hδ,sub_self,abs_zero,zero_mul,add_zero]
 · intro z; exact zcr p a δ hδ hps has _ (by simp)
 · intro C; exact jn (mul_nonneg (QJ _ _) (abs_nonneg _))

lemma root_change_charge (d: Yi P) (δ: xR) (hδ: 0<=δ) (p a: P → xR)
   (hp: ∑ x,p x=1) (ha: ∑ x,a x=1) (hps: ∀ x,p x<=δ) (has: ∀ x,a x<=δ) (y: P):
   |YU d.YE (d.Yo (fun C=>Z3 δ (mass p C))) y-
    YU d.YE (d.Yo (fun C=>Z3 δ (mass a C))) y|<=zar d δ p a:=by
 apply (d.root_cut_difference _ _ (Zp p hp δ hδ) (ZL p δ hps)
   (Zp a ha δ hδ) (ZL a δ has) y).trans
 apply zf
 intro C _
 apply d.zdM
 · simp only [Zp p hp δ hδ,Zp a ha δ hδ,sub_self,abs_zero]
 · intro z; simp only [ZL p δ hps,ZL a δ has,sub_self,abs_zero]
 · simp only [WN,Zp p hp δ hδ,Zp a ha δ hδ,sub_self,abs_zero,zero_mul,add_zero]
 · intro z; exact zcr p a δ hδ hps has _ (by simp)
 · intro C; exact jn (mul_nonneg (QJ _ _) (abs_nonneg _))

lemma zfb (d: Yi P) (δ: xR) (hδ: 0<=δ) (p a: P → xR)
   (hp: ∑ x,p x=1) (ha: ∑ x,a x=1) (hps: ∀ x,p x<=δ) (has: ∀ x,a x<=δ):
   zbi d.YE (d.Yo (fun C=>Z3 δ (mass a C))) p a<=zar d δ p a:=by
 rw [d.cost_cut_formula]
 apply zf
 intro C _
 apply d.zdM
 · simp only [Zp a ha δ hδ,zero_mul]
 · intro z; simp only [ZL a δ has,zero_mul]
 · simp only [WN,Zp p hp δ hδ,Zp a ha δ hδ,sub_self,abs_zero,zero_mul,add_zero]
 · intro z; exact zcr p a δ hδ hps has _ (by simp)
 · intro C; exact qL (abs_nonneg _)
end WeakPinned.ZC

end OAI
end

section
namespace OAI

universe u1 u2 u3 u4

open NumberField
open scoped BigOperators
open MeasureTheory
open scoped Topology
open MeasureTheory
open scoped Topology ENNReal
open MeasureTheory NumberField
open scoped BigOperators
open scoped BigOperators
open MeasureTheory
open Filter
open scoped Topology
open scoped BigOperators
open Filter
open scoped Topology
open MeasureTheory
open scoped BigOperators
open scoped BigOperators

namespace WeakPinned.ZC
open MeasureTheory Yn Yq
open scoped BigOperators
variable {P: Type u1} {I: Type u2} [zk P] [zi P] [zk I]

omit [zk P] [zi P] in
lemma cost_mixture (s: zd (zd P)) (l: zd P → xR) (hl: ∀ C ∈ s,0<=l C)
  (w: I → xR) (p: I → P → xR) (a: P → xR) (hw: ∀ i,0<=w i) (hW: ∑ i,w i=1):
  zbi s l (fun y=> ∑ i,w i*p i y) a<=∑ i,w i*zbi s l (p i) a:=by
 have hm (C: zd P): mass (fun y=> ∑ i,w i*p i y) C-mass a C=
   ∑ i,w i*(mass (p i) C-mass a C):=by
  simp only [mass,mul_sub,zy,← zz,hW,one_mul]
  rw [zA]
  simp only [zl]
 unfold zbi
 simp only [hm]
 calc
  _<= ∑ C ∈ s,l C*∑ i,w i*|mass (p i) C-mass a C| :=by
   apply zf
   intro C hC
   apply zc _ (hl C hC)
   convert jc (s:=zb) (fun i=>w i*(mass (p i) C-mass a C)) using 1
   simp only [abs_mul,zW (hw _)]
  _=_:=by
   simp only [zl]
   rw [zA]
   exact ze rfl (fun i _=>ze rfl (fun C _=>by ring))

omit [zi P] in
lemma zfV (p: P → xR) (hp0: ∀ x,0<=p x) (hp: ∑ x,p x=1) (C: zd P): mass p C<=1:=
 (jg (j9 _) (fun x _ _=>hp0 x)).trans_eq hp

omit [zi P] in
lemma cost_bound (s: zd (zd P)) (l: zd P → xR) (hl: ∀ C ∈ s,0<=l C)
  (p a: P → xR) (hp0: ∀ x,0<=p x) (ha0: ∀ x,0<=a x)
  (hp: ∑ x,p x=1) (ha: ∑ x,a x=1): zbi s l p a<=∑ C ∈ s,l C:=by
 apply zf
 intro C hC
 have hh: |mass p C-mass a C|<=1:=abs_le.mpr ⟨by linarith [Y8 p hp0 C,zfV a ha0 ha C],
  by linarith [Y8 a ha0 C,zfV p hp0 hp C]⟩
 simpa using zc hh (hl C hC)

lemma projection_replacement (d d' : Yi P) (δ: xR) (hδ: 0<=δ) (p a: P → xR)
  (hp: ∑ x,p x=1) (ha: ∑ x,a x=1) (hps: ∀ x,p x<=δ) (has: ∀ x,a x<=δ) (x y: P):
  |distance d.YE (d.Yo (fun C=>Z3 δ (mass a C))) x y-
    YU d'.YE (d'.Yo (fun C=>Z3 δ (mass a C))) y|<=
   |distance d.YE (d.Yo (fun C=>Z3 δ (mass p C))) x y-
    YU d'.YE (d'.Yo (fun C=>Z3 δ (mass p C))) y|+
   zar d δ p a+zar d' δ p a:=by
 have h1:=distance_change_charge d δ hδ p a hp ha hps has x y
 have h2:=root_change_charge d' δ hδ p a hp ha hps has y
 let A:=distance d.YE (d.Yo (fun C=>Z3 δ (mass a C))) x y
 let B:=YU d'.YE (d'.Yo (fun C=>Z3 δ (mass a C))) y
 let C:=distance d.YE (d.Yo (fun C=>Z3 δ (mass p C))) x y
 let D:=YU d'.YE (d'.Yo (fun C=>Z3 δ (mass p C))) y
 change |C-A|<=zar d δ p a at h1
 change |D-B|<=zar d' δ p a at h2
 change |A-B|<=|C-D|+zar d δ p a+zar d' δ p a
 have hh1: |A-B|<=|A-C|+|C-B| :=abs_sub_le A C B
 have hh2: |C-B|<=|C-D|+|D-B| :=abs_sub_le C D B
 have hh3: |A-C|=|C-A| :=Js A C
 rw [hh3] at hh1
 linarith only [hh1,hh2,h1,h2]

lemma zbJ (d: Yi P) (hn: 2<=za P) (w: I → xR)
  (B: I → zd P) (hB: ∀ i,(B i).Nonempty) (δ: xR) (hδ: 0<=δ)
  (hp: ∀ i x,Yp (B i) x<=δ) (ha: ∀ x,Yp (zb: zd P) x<=δ):
  (∑ i,w i*zar d δ (Yp (B i)) (Yp zb))=
   Ya d.mass (Y9 w B δ):=by
 have ha1: ∑ x,Yp (zb: zd P) x=1:=Zw _ (by
  apply je.mpr
  exact jb.mp (by omega))
 simp only [charge_occurrence d hn δ hδ _ _ (Zw _ (hB _)) ha1 (hp _) ha]
 simp only [Ya,zl,Y9]
 rw [zA]
 apply ze rfl
 intro C _
 apply ze rfl
 intro i _
 simp only [mass,ZY]
 ring

lemma length_upper (d d' : Yi P) (δ: xR) (hδ: 0<=δ)
  (a t: P → xR) (ρ: P → P → xR) (w: I → xR) (p: I → P → xR) (src: I → P)
  (ha0: ∀ x,0<=a x) (ht0: ∀ y,0<=t y) (hρ0: ∀ y x,0<=ρ y x) (hw: ∀ i,0<=w i)
  (ha: ∑ x,a x=1) (ht: ∑ y,t y=1) (hρ: ∀ y,∑ x,ρ y x=1) (hW: ∑ i,w i=1)
  (hp: ∀ i,∑ y,p i y=1) (hp0: ∀ i y,0<=p i y)
  (has: ∀ x,a x<=δ) (hps: ∀ i x,p i x<=δ)
  (htm: t=fun y=> ∑ i,w i*p i y)
  (hedge: ∀ F: P → P → xR,(∑ y,t y*∑ x,ρ y x*F x y)=∑ i,w i*∑ y,p i y*F (src i) y):
  δ^3*(∑ C ∈ d.YE,d.Yo (fun B=>Z3 δ (mass a B)) C)<=
   2*Zi.Zg w p src δ d d'+
   4*(∑ i,w i*zar d δ (p i) a)+2*(∑ i,w i*zar d' δ (p i) a)+
   2*(∑ y,t y*zbi d.YE (d.Yo (fun B=>Z3 δ (mass a B))) (ρ y) a):=by
 let l:=d.Yo (fun B=>Z3 δ (mass a B))
 have hl (C) (_: C∈d.YE): 0<=l C:=d.zaq _ (fun C=>QJ _ _) C
 have hlow:=d.actual_cut_fluctuation a ha0 ha (Z3 δ) (QJ δ) δ hδ (fun u hn=>by
  apply jM _ (QJ δ u)
  by_contra hh
  have hu:=zfk (jo hh)
  exact hn ⟨hu.1.le,by linarith [hu.2]⟩)
 have hupper:=iid_transfer d.YE d.zeS l hl a t ρ ha0 ht0 hρ0 ha ht hρ
  (YU d'.YE (d'.Yo (fun B=>Z3 δ (mass a B))))
 rw [hedge] at hupper
 have hproj: (∑ i,w i*∑ y,p i y*
   |distance d.YE l (src i) y-YU d'.YE (d'.Yo (fun B=>Z3 δ (mass a B))) y|)<=
   Zi.Zg w p src δ d d'+∑ i,w i*zar d δ (p i) a+∑ i,w i*zar d' δ (p i) a:=by
  have hh:=zf (s:=zb) (fun i _=>zc
   (zf (s:=zb) (fun y _=>zc
    (projection_replacement d d' δ hδ (p i) a (hp i) ha (hps i) has (src i) y) (hp0 i y))) (hw i))
  simpa only [Zi.Zg,mul_add,zh,← zz,hp,one_mul,l] using hh
 have hcost: zbi d.YE l t a<=∑ i,w i*zar d δ (p i) a:=by
  rw [htm]
  exact (cost_mixture d.YE l hl w p a hw hW).trans (zf (fun i _=>
   zc (zfb d δ hδ (p i) a (hp i) ha (hps i) has) (hw i)))
 dsimp only [l] at hupper hproj hcost
 linarith
end WeakPinned.ZC
namespace WeakPinned.Core.YF
open MeasureTheory Yn Yq ZC
open scoped BigOperators
variable {V: Type u3} {I: Type u4} [zk V] [zk I] [zi V]
variable (G: YF V I)

omit [zk V] in
lemma zaD (B: zd V) (x: V): 0<=Yp B x:=by
 unfold Yp
 split_ifs<;>positivity

def YQ (y: V): V → xR:=
 if (G.Z2 y).Nonempty then Yp (G.Z2 y) else Yp zb

omit [zk I] in
lemma Q8 (y x: V): 0<=G.YQ y x:=by
 unfold YQ
 split_ifs<;>exact zaD _ _

omit [zk I] in
lemma zaN (hn: 2<=za V) (y: V): ∑ x,G.YQ y x=1:=by
 unfold YQ
 split_ifs with h
 · exact Zw _ h
 · exact Zw _ (je.mpr (jb.mp (by omega)))

omit [zk I] in
lemma Z0 (y: V): 0<=G.Yu y:=by unfold Yu Yr; positivity

omit [zk I] in
lemma zcV (y x: V): G.Yu y*G.YQ y x=G.YJ x y:=by
 by_cases h: (G.Z2 y).Nonempty
 · simpa only [YQ,if_pos h] using G.zcl x y
 · have he: G.Z2 y=∅ :=jh.mp h
   have hh:=G.zcl x y
   have hw: G.Yu y=0:=by simp [Yu,he]
   simp only [hw,zero_mul] at hh ⊢
   exact hh

lemma zed (F: V → V → xR):
  (∑ y,G.Yu y*∑ x,G.YQ y x*F x y)=
   ∑ e,G.Ye e*∑ y,Yp (G.targets e) y*F (G.source e) y:=by
 simp only [zl,← mul_assoc,G.zcV,← G.zcj,zz]
 conv_lhs=>
  arg 2
  ext y
  rw [zA]
 rw [zA]
 apply ze rfl
 intro e _
 apply ze rfl
 intro y _
 simp only [ite_mul,zero_mul]
 simp

lemma incoming_repr: G.Yu=fun y=> ∑ e,G.Ye e*Yp (G.targets e) y:=by
 funext y
 rw [G.zdE,G.zck]

def ZA (T: xR): xR:= ∑ y,if ((G.Z2 y).card:xR)<T then G.Yu y else 0

omit [zk I] in
lemma omittedMass_nonneg (T: xR): 0<=G.ZA T:=by
 apply zq
 intro y _
 split_ifs
 · exact G.Z0 y
 · rfl

omit [zk I] in
lemma retained_cost (d: Yi V) (δ T: xR) (hδ: 0<=δ) (hT: 0<T)
   (has: ∀ x,Yp (zb: zd V) x<=δ)
   (hrs: ∀ y x,Yp (G.Yy T y) x<=δ)
   (hrn: ∀ y,(G.Yy T y).Nonempty) (hn: 2<=za V):
   (∑ y,G.Yu y*zbi d.YE (d.Yo (fun B=>Z3 δ (mass (Yp zb) B)))
    (G.YQ y) (Yp zb))<=
    (∑ y,G.Yw T y*zar d δ (Yp (G.Yy T y)) (Yp zb))+
    G.ZA T*(∑ C ∈ d.YE,d.Yo (fun B=>Z3 δ (mass (Yp zb) B)) C):=by
 have ha: ∑ x,Yp (zb: zd V) x=1:=
   Zw _ (je.mpr (jb.mp (by omega)))
 unfold ZA
 rw [zz,← zh]
 apply zf
 intro y _
 by_cases hs: T<=((G.Z2 y).card:xR)
 · have hy: (G.Z2 y).Nonempty:=z9.mp (by exact_mod_cast hT.trans_le hs)
   have he: G.Yy T y=G.Z2 y:=by simp only [Yy,if_pos hs]
   have hh:=zfb d δ hδ (Yp (G.Yy T y)) (Yp zb)
    (Zw _ (hrn y)) ha (hrs y) has
   simp only [he] at hh
   simpa only [Yw,if_pos hs,YQ,if_pos hy,not_lt_of_ge hs,ite_false,zero_mul,add_zero,he]
    using zc hh (G.Z0 y)
 · have hh:=cost_bound d.YE (d.Yo (fun B=>Z3 δ (mass (Yp zb) B)))
    (fun C _=>d.zaq _ (fun B=>QJ _ _) C)
    (G.YQ y) (Yp zb) (G.Q8 y) (zaD _)
    (G.zaN hn y) ha
   simpa only [Yw,if_neg hs,jo hs,ite_true,zero_mul,zero_add] using
    zc hh (G.Z0 y)

lemma zdN (d d' : Yi V) (δ T: xR) (hδ: 0<=δ) (hT: 0<T)
  (hn: 2<=za V) (hG: 0<G.Yr)
  (has: ∀ x,Yp (zb: zd V) x<=δ)
  (hps: ∀ e x,Yp (G.targets e) x<=δ) (hpn: ∀ e,(G.targets e).Nonempty)
  (hrs: ∀ y x,Yp (G.Yy T y) x<=δ) (hrn: ∀ y,(G.Yy T y).Nonempty):
  δ^3*(∑ C ∈ d.YE,d.Yo (fun B=>Z3 δ (mass (Yp zb) B)) C)<=
   2*Zi.Zg G.Ye (fun e=>Yp (G.targets e)) G.source δ d d'+
   4*(∑ e,G.Ye e*zar d δ (Yp (G.targets e)) (Yp zb))+
   2*(∑ e,G.Ye e*zar d' δ (Yp (G.targets e)) (Yp zb))+
   2*(∑ y,G.Yw T y*zar d δ (Yp (G.Yy T y)) (Yp zb))+
   2*G.ZA T*(∑ C ∈ d.YE,d.Yo (fun B=>Z3 δ (mass (Yp zb) B)) C):=by
 have ha: ∑ x,Yp (zb: zd V) x=1:=
  Zw _ (je.mpr (jb.mp (by omega)))
 have hh:=length_upper d d' δ hδ (Yp zb) G.Yu G.YQ G.Ye
  (fun e=>Yp (G.targets e)) G.source (zaD _) G.Z0 G.Q8
  G.YL ha (G.zdF hG) (G.zaN hn) (G.Zn hG)
  (fun e=>Zw _ (hpn e)) (fun e=>zaD _) has hps G.incoming_repr G.zed
 have hc:=G.retained_cost d δ T hδ hT has hrs hrn hn
 linarith
end WeakPinned.Core.YF

end OAI
end

section
namespace OAI

universe u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
universe u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23

namespace WeakPinned.Yn.Yi
open MeasureTheory
variable {P: Type u1} [zk P] [zi P]
variable (d: Yi P)

lemma transformed_half (r: xR) (C: zd P) (hC: C ∈ d.transformed r):
   2*C.card<=za P:=by
 rw [transformed,Multiset.mem_add] at hC
 rcases hC with hC | hC
 · exact Nat.le_of_not_gt (zp.mp hC).2
 · obtain ⟨B,hB,hBC⟩ :=Wx.mp hC
   have hh:=(d.mem_giants r B).mp hB
   subst C
   rw [Wq]
   have:=jf B
   omega

lemma mass_half (C: zd P) (hC: za P<2*C.card): d.mass C=0:=by
 have hz (r: xR): d.count r C=0:=by
  unfold count
  have hh: C ∉ d.transformed r:=fun hc=>hC.not_ge (d.transformed_half r C hc)
  simp [Multiset.count_eq_zero.mpr hh]
 simp [mass,hz]
end WeakPinned.Yn.Yi

namespace WeakPinned.Zi
open Yn
variable {P: Type u2} [zk P] [zi P]
variable {K: Type u3} [Field K] [zD K]
variable (Z: P → K) (hZ: zg Z)
lemma cellMass_half (C: zd P) (hC: za P<2*C.card): Qg Z hZ C=0:=by
 simp only [Qg,Yi.mass_half _ C hC,MeasureTheory.integral_zero,mul_zero,jd,add_zero]

lemma totalMass_half (Z2: P → K) (Yd: zg Z2)
  (C: zd P) (hC: 1/2<Yq.Yb zb C):
  totalMass Z Z2 hZ Yd C=0:=by
 have hn0: (0:xR)<za P:=by
  by_contra! hn
  have hz: za P=0:=by exact_mod_cast (jM hn (z8 _))
  simp [Yq.Yb,hz] at hC
  linarith
 have hh: za P<2*C.card:=by
  simp only [Yq.Yb,z5,zN] at hC
  have hl:=(lt_div_iff₀ hn0).mp hC
  exact_mod_cast (show (za P:xR)<2*C.card by linarith)
 simp only [totalMass,cellMass_half _ _ C hh,add_zero]
end WeakPinned.Zi

namespace WeakPinned.Yq
open scoped BigOperators
open ZC YP
variable {P: Type u4} {I: Type u5} [zk P] [zk I] [zi P]

omit [zk P] in
lemma uniform_slice_nonneg (w: I → xR) (B: I → zd P) (src: I → P) (lam: xR)
  (hw: ∀ i,0<=w i) (C: zd P): 0<=slice w (fun i=>Yp (B i)) src lam C:=by
 unfold slice
 exact zq (fun i _=>mul_nonneg (hw i) (by
  split_ifs
  · simp only [YP.mass,ZY]; exact Y0 _ _
  · exact le_rfl))

omit [zk P] in
lemma edgeCell_le_one (w: I → xR) (B: I → zd P) (src: I → P)
   (hw: ∀ i,0<=w i) (hW: (∑ i,w i)<=1) (C: zd P):
   WM w (fun i=>Yp (B i)) src C<=1:=by
 rw [zak]
 apply le_trans _ hW
 apply zf
 intro i _
 by_cases hi: src i ∈ C
 · simp only [if_pos hi,YP.mass,ZY]
   nlinarith [zc (QB (B i) C) (hw i)]
 · simp [hi,hw i]

lemma balanced_mass_extraction (m: zd P → xR) (hm: ∀ C,0<=m C)
  (hhalf: ∀ C,1/2<Yb zb C → m C=0)
  (w: I → xR) (B: I → zd P) (src: I → P) (T δ: xR)
  (hw: ∀ i,0<=w i) (hW: (∑ i,w i)<=1) (hδ: 0<δ) (_hδ4: δ<=1/4)
  (hk: ∀ i,2/((B i).card:xR)<=4*δ):
  Ya m (WM w (fun i=>Yp (B i)) src)<=
    Ya m (slice w (fun i=>Yp (B i)) src (4*δ))+
    (1/δ)*Ya m (Yk w B T)+
    (1/δ)*Ya m (fun C=>Z3 δ (Yb zb C)):=by
 have hpoint (C: zd P):
    m C*WM w (fun i=>Yp (B i)) src C<=
     m C*(slice w (fun i=>Yp (B i)) src (4*δ) C+
      (1/δ)*Yk w B T C+(1/δ)*Z3 δ (Yb zb C)):=by
  by_cases hh: 1/2<Yb zb C
  · rw [hhalf C hh]; simp
  have ha: Yb zb C<=1/2:=jR hh
  apply zc _ (hm C)
  by_cases hs: Yb zb C<=2*δ
  · have hx:=small_mass_qCell (B:=B) src T (2*δ) hw (by positivity) (fun i=>by nlinarith [hk i]) C hs
    have he: (∑ i,w i*(if src i ∈ C then Yb (B i) C else 0))=
      WM w (fun i=>Yp (B i)) src C:=by
     rw [zak]; simp only [YP.mass,ZY]
    have hf: (∑ i,w i*(if src i ∈ C∧Yb (B i) C<2*(2*δ) then Yb (B i) C else 0))=
      slice w (fun i=>Yp (B i)) src (4*δ) C:=by
     unfold slice
     simp only [YP.mass,ZY,show (2:xR)*(2*δ)=4*δ by ring]
    rw [he,hf,show (2:xR)/(2*δ)=1/δ by ring] at hx
    exact hx.trans (jn (mul_nonneg (by positivity) (QJ _ _)))
  · have htent: δ<=Z3 δ (Yb zb C):=tent_lower (qH hs) (by linarith)
    have hh: 1<=(1/δ)*Z3 δ (Yb zb C):=by
     have:=zc htent (show 0<=1/δ by positivity)
     simpa [ne_of_gt hδ] using this
    have he:=(edgeCell_le_one w B src hw hW C).trans hh
    have hn:=uniform_slice_nonneg w B src (4*δ) hw C
    have hv:=mul_nonneg (show 0<=1/δ by positivity) (Zf w B T hw C)
    linarith
 have hh:=zf (s:=zb) (fun C _=>hpoint C)
 change Ya m (WM w (fun i=>Yp (B i)) src)<=_ at hh
 convert hh using 1
 simp only [Ya,mul_add,zh,zl]
 have hcomm (f: zd P → xR):
    (1/δ)* ∑ C,m C*f C= ∑ C,m C*((1/δ)*f C):=by
  rw [zl]
  apply ze rfl
  intro C _
  ring
 simp only [zl] at hcomm
 rw [hcomm,hcomm]
end WeakPinned.Yq

namespace WeakPinned
open Filter Yq Zi ZC
open scoped Topology BigOperators

lemma zcs (W A X: ℕ → xR) (C: xR) (hC: 0<C)
  (hW: ∀ j,0<=W j) (hA: ∀ j,0<=A j) (hX: ∀ j,0<=X j)
  (hWtop: zv W zG zG)
  (hcomp: ∀ᶠ j in zG,A j<=C*(W j+1))
  (hrate: zv (fun j=>X j/(W j+A j+1)) zG (𝓝 0)):
  zv (fun j=>X j/W j) zG (𝓝 0):=by
 have hb: ∀ᶠ j in zG,X j/W j<=(2+2*C)*(X j/(W j+A j+1)):=by
  filter_upwards [hWtop.eventually (z1 (1:xR)),hcomp] with j hj hc
  have hw: 0<W j:=by linarith
  have hd: 0<W j+A j+1:=by linarith [hA j]
  apply (ji hw).mpr
  have hbound: W j+A j+1<=(2+2*C)*W j:=by nlinarith
  have hh:=zc hbound (hX j)
  convert (zS hh hd.le) using 1<;>field_simp
 exact squeeze_zero' (zH (fun j=>div_nonneg (hX j) (hW j))) hb
  (by simpa using hrate.const_mul (2+2*C))

lemma balanced_extraction_rate (W A V L Q S a: ℕ → xR) (C δ b: xR)
  (hC: 0<C) (hδ: 0<δ) (hb: 0<=b) (hbC: 2*b*C<=1/8)
  (hW: ∀ j,0<=W j) (hA: ∀ j,0<=A j) (hV: ∀ j,0<=V j)
  (hWtop: zv W zG zG)
  (hcomp: ∀ᶠ j in zG,A j<=C*(W j+1))
  (ha: zv a zG (𝓝 0))
  (hvar: zv (fun j=>V j/(W j+A j+1)) zG (𝓝 0))
  (hQ: ∀ᶠ j in zG,W j-a j*A j<=Q j)
  (hS: ∀ᶠ j in zG,S j<=W j/8+b*A j+32)
  (hext: ∀ᶠ j in zG,Q j<=S j+V j/δ+L j/δ):
  ∀ᶠ j in zG,(δ/4)*W j<=L j:=by
 have hv:=zcs W A V C hC hW hA hV hWtop hcomp hvar
 have ha0: zv (fun j=> |a j|) zG (𝓝 0):=by simpa using ha.abs
 filter_upwards [hWtop.eventually (z1 (256:xR)),hcomp,
  ha0.eventually (wB (show 0<1/(8*C) by positivity)),
  hv.eventually (wB (show 0<δ/8 by positivity)),hQ,hS,hext] with j hw hc ha hv hq hs he
 have hw0: 0<W j:=by linarith
 have hac: A j<=2*C*W j:=by nlinarith
 have ha' : a j*A j<=W j/4:=by
  have hh:=zs (le_trans (q4 (a j)) ha.le) (hA j)
  have hh' :=zc hac (show 0<=1/(8*C) by positivity)
  have hz: (1/(8*C))*(2*C*W j)=W j/4:=by field_simp; ring
  rw [hz] at hh'
  exact hh.trans hh'
 have hbA: b*A j<=W j/8:=by
  have h1:=zc hac hb
  have h2:=zs hbC hw0.le
  nlinarith
 have hv' : V j/δ<=W j/8:=by
  have hh:=(Jl hw0).mp hv
  apply (ji hδ).mpr
  nlinarith
 have hL: W j/4<=L j/δ:=by linarith
 have:=(jE hδ).mp hL
 nlinarith

end WeakPinned

namespace WeakPinned
open Filter Yq Zi ZC YP
open scoped Topology BigOperators
variable {V: ℕ → Type u6} {I: ℕ → Type u7} {K: ℕ → Type u8} [∀ j,zk (V j)] [∀ j,zk (I j)] [∀ j,zi (V j)]
 [∀ j,Field (K j)] [∀ j,zD (K j)]
variable (G: ∀ j,Core.YF (V j) (I j)) (θ γ c: xR) (η: ℕ → xR)
 (Z1 Z2: ∀ j,V j → K j) (Yc: ∀ j,zg (Z1 j)) (Yd: ∀ j,zg (Z2 j))

theorem arithmetic_balanced_length (hθ: 0<θ) (hγ: 0<γ) (hγ1: γ<1) (hcγ: c<γ)
   (hn: zv (fun j=>(za (V j):xR)) zG zG)
   (hη: zv η zG (𝓝 0)) (hη0: ∀ j,0<=η j) (hηb: ∀ j,η j<=θ/2)
   (hG: ∀ j,Ys (V j) (I j) (G j) θ γ c (η j))
   (t: ∀ j,I j → K j) (ht: ∀ j e y,y ∈ (G j).targets e →
     (Z1 j ((G j).source e)-Z1 j y)*(Z2 j ((G j).source e)-Z2 j y)=t j e)
   (hWtop: zv (fun j=>YB (Z1 j) (Z2 j) (Yc j) (Yd j)) zG zG):
   ∃ δ: xR,0<δ∧δ<=1/8∧ ∀ᶠ j in zG,
     (δ/4)*YB (Z1 j) (Z2 j) (Yc j) (Yd j)<=
      Ya (totalMass (Z1 j) (Z2 j) (Yc j) (Yd j))
       (fun C=>Z3 δ (Yb zb C)):=by
 let C: xR:=64+8/θ
 have hC: 0<C:=by dsimp [C]; positivity
 let τ: xR:=min 1 (θ/(64*C))
 have hτ: 0<τ:=lt_min (by norm_num) (by positivity)
 have hτ1: τ<=1:=JV _ _
 have hτC: 64*τ*C<=θ:=by
   have hh:=(jE (show 0<64*C by positivity)).mp (wa (1:xR) (θ/(64*C)))
   dsimp [τ]
   nlinarith
 let b: xR:=4*τ/θ
 have hb: 0<=b:=by dsimp [b]; positivity
 have hbC: 2*b*C<=1/8:=by
   dsimp [b]
   apply (JE hθ).mp
   field_simp
   nlinarith
 let R: xR:=8/τ^2+16/θ
 have hR: 0<R:=by dsimp [R]; positivity
 let δ: xR:=min (1/8) ((1/8)/R)
 have hδ: 0<δ:=lt_min (by norm_num) (by positivity)
 have hδ8: δ<=1/8:=JV _ _
 have hδR: δ*R<=1/8:=(jE hR).mp (wa _ _)
 refine ⟨δ,hδ,hδ8,?_⟩
 let W:=fun j=>YB (Z1 j) (Z2 j) (Yc j) (Yd j)
 let A:=fun j=>Yv (Z1 j) (Z2 j) (Yc j) (Yd j)
 let m:=fun j=>totalMass (Z1 j) (Z2 j) (Yc j) (Yd j)
 let Q:=fun j=>Ya (m j) (G j).zd0
 let S:=fun j=>Ya (m j) (slice (G j).Ye
   (fun e=>Yp ((G j).targets e)) (G j).source (4*δ))
 let a:=fun j=>2-2*((θ-η j)/(θ+η j/8))
 have ha: zv a zG (𝓝 0):=by
   have hh:=(zX (x:=(2:xR))).sub ((zX (x:=(2:xR))).mul
     (((zX (x:=θ)).sub hη).div (zX.add (hη.div_const 8))
     (show θ+(0:xR)/8≠0 by simpa using hθ.ne')))
   convert hh using 1
   · ext j
     rfl
   · simp [hθ.ne']
 have hcomp:=QG G θ γ c η Z1 Z2 Yc Yd hθ hγ hγ1 hcγ hn hη hη0 hηb hG t ht
 apply balanced_extraction_rate W A (zaJ G c Z1 Z2 Yc Yd) _ Q S a C δ b hC hδ hb hbC
   (fun j=>ZK _ _ _ _) (fun j=>Ze _ _ _ _)
   (fun j=>zq (fun B _=>mul_nonneg (Y4 _ _ _ _ B)
     (Zf _ _ _ (G j).YL B))) hWtop hcomp ha
   (Qx G θ γ c η Z1 Z2 Yc Yd hθ hγ hγ1 hcγ hn hη hη0 hηb hG t ht).1
 · exact zH (fun j=>(hG j).zfj (by linarith [hηb j]) (hη0 j)
     (m j) (zcf (Z1 j) (Z2 j) (Yc j) (Yd j))
     (Zo (Z1 j) (Z2 j) (Yc j) (Yd j)) (zaK _ _ _ _)
     (zaT _ _ _ _ (hG j).card_ge))
 · filter_upwards [hn.eventually (z1 (2/τ))] with j hj
   have hh:=(hG j).zeq (Z1 j) (Z2 j) (Yc j) (Yd j)
     (by linarith [hηb j]) (t j) (ht j) τ (4*δ) 0 (by positivity) (by linarith) hτ hτ1
     (by have:=(ji hτ).mp hj; nlinarith) (by norm_num)
   have hi: 1/(θ-η j)<=2/θ:=by
     apply (J0 (by linarith [hηb j]: 0<θ-η j) hθ).mpr
     linarith [hηb j]
   have h1: 2*(4*δ)/τ^2+2*(4*δ)/(θ-η j)<=1/8:=by
     have hh' :=zc hi (show 0<=8*δ by positivity)
     dsimp [R] at hδR
     simp only [jK] at hδR hh' ⊢
     nlinarith
   have h2: 2*τ/(θ-η j)<=b:=by
     have hh' :=zc hi (show 0<=2*τ by positivity)
     dsimp [b]
     simp only [jK] at hh' ⊢
     nlinarith
   have hW0:=ZK (Z1 j) (Z2 j) (Yc j) (Yd j)
   have hA0:=Ze (Z1 j) (Z2 j) (Yc j) (Yd j)
   have h1' :=zs h1 hW0
   have h2' :=zs h2 hA0
   simp only [neg_zero,zero_div,wx,mul_zero,add_zero,mul_one] at hh
   dsimp [S,W,A]
   linarith
 · have hnγ:=(Jw hγ).comp hn
   filter_upwards [hnγ.eventually (z1 (2/(4*δ)))] with j hj
   have hk (i: I j): 2/(((G j).targets i).card:xR)<=4*δ:=by
     have hsize:=(hG j).fiber i
     have hn0: 0<(((G j).targets i).card:xR):=(show 0<2/(4*δ) by positivity).trans_le (hj.trans hsize.le)
     apply (ji hn0).mpr
     have hh:=(ji (show 0<4*δ by positivity)).mp (hj.trans hsize.le)
     nlinarith
   have hh:=balanced_mass_extraction (m j) (Y4 _ _ _ _)
     (totalMass_half _ _ _ _) (G j).Ye (G j).targets (G j).source
     ((za (V j):xR)^(1-c)) δ (G j).YL
     ((G j).Zn ((hG j).W4 (by linarith [hηb j]))).le hδ (by linarith) hk
   dsimp [Q,S,zaJ]
   have he: (G j).zd0=WM (G j).Ye (fun e=>Yp ((G j).targets e)) (G j).source:=funext (G j).zfU
   rw [←he] at hh
   simpa only [m,one_div,mul_comm,jK,one_mul] using hh
end WeakPinned
namespace WeakPinned.ZC
open Yn Yq
variable {P: Type u9} [zk P] [zi P]
lemma tent_length_occurrence (d: Yi P) (hn: 2<=za P) (δ: xR) (hδ: 0<=δ)
  (has: ∀ x,Yp (zb: zd P) x<=δ):
  (∑ C ∈ d.YE,d.Yo (fun B=>Z3 δ (mass (Yp zb) B)) C)=
   Ya d.mass (fun C=>Z3 δ (Yb zb C)):=by
 have ha: ∑ x,Yp (zb: zd P) x=1:=
  Zw _ (je.mpr (jb.mp (by omega)))
 symm
 simp only [← ZY]
 change Ya d.mass (fun C=>Z3 δ (mass (Yp zb) C))=_
 exact d.za8 hn _ (fun C hC=>ZQ (zfq _ δ hδ has C hC))
  (fun C=>by rw [zc7 _ ha,zeu])
end WeakPinned.ZC

namespace WeakPinned.Zi
open Yn Yq ZC MeasureTheory
open scoped BigOperators
variable {P: Type u10} [zk P] [zi P]
variable {K: Type u11} [Field K] [zD K]
variable (Z1 Z2: P → K) (Yc: zg Z1) (Yd: zg Z2)

lemma average_swap (f: Yi P → Yi P → xR):
  average Z2 Z1 Yd Yc f=average Z1 Z2 Yc Yd (fun d d' =>f d' d):=by
 classical
 unfold average zbT
 rw [zd.union_comm (Zs Z2 Yd)]

omit [zD K] in
include Yc in
lemma zbK (hn: 2<=za P) (f: zd P → xR):
  YN Z1 Z2 (fun d _=>Ya d.mass f):=by
 intro v
 apply zt
 intro C _
 exact (Qq Z1 Z2 Yc hn C v).mul_const (f C)

omit [zD K] in
include Yd in
lemma zbs (hn: 2<=za P) (f: zd P → xR):
  YN Z1 Z2 (fun _ d' =>Ya d'.mass f):=by
 intro v
 apply zt
 intro C _
 exact (Qi Z1 Z2 Yd hn C v).mul_const (f C)

lemma average_weighted_left (hn: 2<=za P) (f: zd P → xR):
  average Z1 Z2 Yc Yd (fun d _=>Ya d.mass f)=Ya (Qg Z1 Yc) f:=by
 simp only [Ya,mul_comm _ (f _)]
 rw [zd3 Z1 Z2 Yc Yd _ (fun C v=>(Qq Z1 Z2 Yc hn C v).const_mul (f C))]
 simp_rw [zb2,zd4 Z1 Z2 Yc Yd hn]

lemma average_weighted_right (hn: 2<=za P) (f: zd P → xR):
  average Z1 Z2 Yc Yd (fun _ d' =>Ya d'.mass f)=Ya (Qg Z2 Yd) f:=by
 simp only [Ya,mul_comm _ (f _)]
 rw [zd3 Z1 Z2 Yc Yd _ (fun C v=>(Qi Z1 Z2 Yd hn C v).const_mul (f C))]
 simp_rw [zb2,zdI Z1 Z2 Yc Yd hn]

def WQ (f: zd P → xR) (d d' : Yi P): xR:=
 Ya d.mass f+Ya d'.mass f

omit [zD K] in
include Yc Yd in
lemma QY (hn: 2<=za P) (f: zd P → xR):
  YN Z1 Z2 (WQ f):=fun v=>
 (zbK Z1 Z2 Yc hn f v).add (zbs Z1 Z2 Yd hn f v)

lemma average_total_integral (hn: 2<=za P) (f: zd P → xR):
  average Z1 Z2 Yc Yd (WQ f)=Ya (totalMass Z1 Z2 Yc Yd) f:=by
 change average Z1 Z2 Yc Yd (fun d d' =>Ya d.mass f+Ya d'.mass f)=_
 rw [Qp Z1 Z2 Yc Yd (zbK Z1 Z2 Yc hn f)
  (zbs Z1 Z2 Yd hn f),average_weighted_left Z1 Z2 Yc Yd hn,
  average_weighted_right Z1 Z2 Yc Yd hn]
 simp only [Ya,totalMass,add_mul,zh]

end WeakPinned.Zi

namespace WeakPinned.Core.YF
open Yn Yq ZC Zi
variable {V: Type u12} {I: Type u13} [zk V] [zk I] [zi V]
variable (G: YF V I)
lemma two_length_upper (d d' : Yi V) (δ T: xR) (hδ: 0<=δ) (hT: 0<T)
  (hn: 2<=za V) (hG: 0<G.Yr)
  (has: ∀ x,Yp (zb: zd V) x<=δ)
  (hps: ∀ e x,Yp (G.targets e) x<=δ) (hpn: ∀ e,(G.targets e).Nonempty)
  (hrs: ∀ y x,Yp (G.Yy T y) x<=δ) (hrn: ∀ y,(G.Yy T y).Nonempty):
  δ^3*WQ (fun C=>Z3 δ (Yb zb C)) d d'<=
   2*(Zg G.Ye (fun e=>Yp (G.targets e)) G.source δ d d'+
    Zg G.Ye (fun e=>Yp (G.targets e)) G.source δ d' d)+
   6*WQ (Y9 G.Ye G.targets δ) d d'+
   2*WQ (Y9 (G.Yw T) (G.Yy T) δ) d d'+
   2*G.ZA T*WQ (fun C=>Z3 δ (Yb zb C)) d d' :=by
 have h1:=G.zdN d d' δ T hδ hT hn hG has hps hpn hrs hrn
 have h2:=G.zdN d' d δ T hδ hT hn hG has hps hpn hrs hrn
 simp only [tent_length_occurrence _ hn δ hδ has,
  zbJ _ hn G.Ye G.targets hpn δ hδ hps has,
  zbJ _ hn (G.Yw T) (G.Yy T) hrn δ hδ hrs has] at h1 h2
 dsimp only [WQ]
 linarith
end WeakPinned.Core.YF

namespace WeakPinned.Zi
open Yn Yq ZC MeasureTheory
variable {V: Type u14} {I: Type u15} [zk V] [zk I] [zi V]
variable {K: Type u16} [Field K] [zD K]
variable (G: Core.YF V I) (Z1 Z2: V → K) (Yc: zg Z1) (Yd: zg Z2)

lemma arithmetic_length_upper (t: I → K) (ht: ∀ e y,y∈G.targets e →
   (Z1 (G.source e)-Z1 y)*(Z2 (G.source e)-Z2 y)=t e)
  (δ T: xR) (hδ: 0<=δ) (hT: 0<T) (hn: 2<=za V) (hG: 0<G.Yr)
  (has: ∀ x,Yp (zb: zd V) x<=δ)
  (hps: ∀ e x,Yp (G.targets e) x<=δ) (hpn: ∀ e,(G.targets e).Nonempty)
  (hrs: ∀ y x,Yp (G.Yy T y) x<=δ) (hrn: ∀ y,(G.Yy T y).Nonempty):
  δ^3*Ya (totalMass Z1 Z2 Yc Yd) (fun C=>Z3 δ (Yb zb C))<=
   48+6*Ya (totalMass Z1 Z2 Yc Yd) (Y9 G.Ye G.targets δ)+
   2*Ya (totalMass Z1 Z2 Yc Yd) (Y9 (G.Yw T) (G.Yy T) δ)+
   2*G.ZA T*Ya (totalMass Z1 Z2 Yc Yd) (fun C=>Z3 δ (Yb zb C)):=by
 have hL:=QY Z1 Z2 Yc Yd hn (fun C=>Z3 δ (Yb zb C))
 have hF:=QY Z1 Z2 Yc Yd hn (Y9 G.Ye G.targets δ)
 have hR:=QY Z1 Z2 Yc Yd hn (Y9 (G.Yw T) (G.Yy T) δ)
 have hp:=fun e=>Zw (G.targets e) (hpn e)
 have hD:=Q5 Z1 Z2 Yc Yd G.Ye (fun e=>Yp (G.targets e)) G.source hp δ hδ hps
 have hD' :=Q5 Z2 Z1 Yd Yc G.Ye (fun e=>Yp (G.targets e)) G.source hp δ hδ hps
 have hh:=average_mono Z1 Z2 Yc Yd (fun v=>(hL v).const_mul (δ^3))
  (fun v=>(((((hD v).add (hD' v)).const_mul 2).add ((hF v).const_mul 6)).add
   ((hR v).const_mul 2)).add ((hL v).const_mul (2*G.ZA T)))
  (fun d d' =>G.two_length_upper d d' δ T hδ hT hn hG has hps hpn hrs hrn)
 rw [Qp Z1 Z2 Yc Yd
  (fun v=>((((hD v).add (hD' v)).const_mul 2).add ((hF v).const_mul 6)).add ((hR v).const_mul 2))
  (fun v=>(hL v).const_mul (2*G.ZA T))] at hh
 rw [Qp Z1 Z2 Yc Yd
  (fun v=>(((hD v).add (hD' v)).const_mul 2).add ((hF v).const_mul 6))
  (fun v=>(hR v).const_mul 2)] at hh
 rw [Qp Z1 Z2 Yc Yd
  (fun v=>((hD v).add (hD' v)).const_mul 2) (fun v=>(hF v).const_mul 6)] at hh
 simp only [zb2] at hh
 have hpx (e): Yp (G.targets e) (G.source e)=0:=by simp [Yp,G.no_loop e]
 have hte (e) (z) (hz: Yp (G.targets e) z≠0):
   (Z1 (G.source e)-Z1 z)*(Z2 (G.source e)-Z2 z)=t e:=by
  apply ht
  by_contra h
  exact hz (by simp [Yp,h])
 have hd:=zcU Z1 Z2 Yc Yd G.Ye (fun e=>Yp (G.targets e)) G.source t
  G.YL (G.Zn hG) (fun e=>Core.YF.zaD (G.targets e)) hp hpx hte δ hδ hps
 have hd' :=zcU Z2 Z1 Yd Yc G.Ye (fun e=>Yp (G.targets e)) G.source t
  G.YL (G.Zn hG) (fun e=>Core.YF.zaD (G.targets e)) hp hpx
  (fun e z hz=>by rw [mul_comm]; exact hte e z hz) δ hδ hps
 rw [average_swap] at hd'
 rw [Qp Z1 Z2 Yc Yd hD (fun v=>hD' v)] at hh
 simp only [average_total_integral Z1 Z2 Yc Yd hn] at hh
 linarith
end WeakPinned.Zi
namespace WeakPinned
open Filter Yq Core.YF
open scoped Topology
variable {V: Type u17} {I: Type u18} [zk V] [zk I] [zi V]

omit [zk V] in
lemma zbU (B: zd V) (δ: xR) (hδ: 0<δ) (hB: 1/δ<=(B.card:xR)):
   B.Nonempty∧ ∀ x,Yp B x<=δ:=by
 have hb: 0<(B.card:xR):=(one_div_pos.mpr hδ).trans_le hB
 refine ⟨z9.mp (by exact_mod_cast hb),?_⟩
 intro x
 unfold Yp
 split_ifs
 · exact (ji hb).mpr (by have:=(ji hδ).mp hB; nlinarith)
 · exact hδ.le

lemma Ys.omitted_bound {G: Core.YF V I} {θ γ c η: xR}
  (hG: Ys V I G θ γ c η) (hθ: 0<θ) (hη: η<=θ/2):
  G.ZA ((za V:xR)^γ)<=(4/θ)*(za V:xR)^(γ-1):=by
 let n: xR:=za V
 have hn: 2<=n:=by dsimp only [n]; exact_mod_cast hG.card_ge
 have hn0: 0<n:=by linarith
 have hE:=hG.W4 (by linarith)
 have hEl: (θ/4)*n^2<=G.Yr:=by
  have hp: 0<=(n-1)*n:=mul_nonneg (by linarith) hn0.le
  have hh:=mul_nonneg (show 0<=θ-η-θ/2 by linarith) hp
  have hh' :=mul_nonneg (show 0<=θ/4 by positivity) (show 0<=n*(n-2) by positivity)
  dsimp [n] at*
  nlinarith [hG.lower]
 apply (G.small_incoming_mass _ (JO hn0.le γ)).trans
 change n*n^γ/G.Yr<=(4/θ)*n^(γ-1)
 rw [Real.rpow_sub hn0,Jv]
 apply (ji hE).mpr
 have hh:=zc hEl (show 0<=(4/θ)*(n^γ/n) by positivity)
 have he: (4/θ)*(n^γ/n)*((θ/4)*n^2)=n*n^γ:=by field_simp
 rw [he] at hh
 exact hh

variable {Vn: ℕ → Type u19} {In: ℕ → Type u20} [∀ j,zk (Vn j)] [∀ j,zk (In j)] [∀ j,zi (Vn j)]
lemma zfx (G: ∀ j,Core.YF (Vn j) (In j)) (θ γ c: xR) (η: ℕ → xR)
  (hθ: 0<θ) (hγ1: γ<1) (hη: ∀ j,η j<=θ/2)
  (hn: zv (fun j=>(za (Vn j):xR)) zG zG)
  (hG: ∀ j,Ys (Vn j) (In j) (G j) θ γ c (η j)):
  zv (fun j=>(G j).ZA ((za (Vn j):xR)^γ)) zG (𝓝 0):=by
 apply qN (fun j=>(G j).omittedMass_nonneg _) (fun j=>(hG j).omitted_bound hθ (hη j))
 have hh:=(JR (show 0<1-γ by linarith)).comp hn
 have he: -(1-γ)=γ-1:=by ring
 rw [he] at hh
 simpa using hh.const_mul (4/θ)

lemma sampling_atoms_eventually (G: ∀ j,Core.YF (Vn j) (In j)) (θ γ c: xR) (η: ℕ → xR)
  (γ0: 0<γ) (γ1: γ<1) (δ: xR) (hδ: 0<δ)
  (hn: zv (fun j=>(za (Vn j):xR)) zG zG)
  (hG: ∀ j,Ys (Vn j) (In j) (G j) θ γ c (η j)):
  ∀ᶠ j in zG,
   (∀ x,Yp (zb: zd (Vn j)) x<=δ)∧
   (∀ e,((G j).targets e).Nonempty)∧(∀ e x,Yp ((G j).targets e) x<=δ)∧
   (∀ y,((G j).Yy ((za (Vn j):xR)^γ) y).Nonempty)∧
   (∀ y x,Yp ((G j).Yy ((za (Vn j):xR)^γ) y) x<=δ):=by
 have hpow:=(Jw γ0).comp hn
 filter_upwards [hn.eventually (z1 (1/δ)),hpow.eventually (z1 (1/δ))] with j hnδ hnγ
 have hn1: (1:xR)<=za (Vn j):=by exact_mod_cast (show 1<=za (Vn j) by have:=(hG j).card_ge; omega)
 have hs: (za (Vn j):xR)^γ<=za (Vn j):=by
  simpa using z7 hn1 γ1.le
 have hf (e):=zbU ((G j).targets e) δ hδ (hnγ.trans ((hG j).fiber e).le)
 have hr (y):=zbU ((G j).Yy ((za (Vn j):xR)^γ) y) δ hδ
  (hnγ.trans ((G j).zbf _ hs y))
 exact ⟨(zbU zb δ hδ (by simpa using hnδ)).2,
  fun e=>(hf e).1,fun e=>(hf e).2,fun y=>(hr y).1,fun y=>(hr y).2⟩
end WeakPinned
namespace WeakPinned
open Filter Yq Zi ZC
open scoped Topology BigOperators

lemma length_rate_contradiction (W F R L o: ℕ → xR) (δ b: xR) (hδ: 0<δ) (hb: 0<b)
  (hW: zv W zG zG)
  (hF: zv (fun j=>F j/W j) zG (𝓝 0))
  (hR: zv (fun j=>R j/W j) zG (𝓝 0))
  (ho: zv o zG (𝓝 0))
  (hlow: ∀ᶠ j in zG,b*W j<=L j)
  (hupp: ∀ᶠ j in zG,δ^3*L j<=48+6*F j+2*R j+2*o j*L j): False:=by
 have h48: zv (fun j=>(48:xR)/W j) zG (𝓝 0):=by
  simpa only [jK,mul_zero,Wa] using (JS.comp hW).const_mul 48
 have he: zv (fun j=>(48+6*F j+2*R j)/W j) zG (𝓝 0):=by
  convert (h48.add (hF.const_mul 6)).add (hR.const_mul 2) using 1
  · ext j; ring
  · norm_num
 have hbound:=ho.eventually (wB (show 0<δ^3/4 by positivity))
 have hsmall:=he.eventually (wB (show 0<δ^3*b/2 by positivity))
 obtain ⟨j,hjW,hjo,hje,hjl,hju⟩ :=(hW.eventually (Jo (0:xR)) |>.and
  (hbound.and (hsmall.and (hlow.and hupp)))).exists
 have hl0: 0<L j:=(mul_pos hb hjW).trans_le hjl
 have hopen:=zs hjo.le hl0.le
 have he' :=(Jl hjW).mp hje
 have hl' :=zc hjl (show 0<=δ^3/2 by positivity)
 nlinarith

variable {V: ℕ → Type u21} {I: ℕ → Type u22} {K: ℕ → Type u23} [∀ j,zk (V j)] [∀ j,zk (I j)] [∀ j,zi (V j)]
 [∀ j,Field (K j)] [∀ j,zD (K j)]
variable (G: ∀ j,Core.YF (V j) (I j)) (θ γ c: xR) (η: ℕ → xR)
 (Z1 Z2: ∀ j,V j → K j) (Yc: ∀ j,zg (Z1 j)) (Yd: ∀ j,zg (Z2 j))

theorem arithmetic_no_unbounded (hθ: 0<θ) (hγ: 0<γ) (hγ1: γ<1) (hc: 0<c) (hcγ: c<γ)
  (hn: zv (fun j=>(za (V j):xR)) zG zG)
  (hη: zv η zG (𝓝 0)) (hη0: ∀ j,0<=η j) (hηb: ∀ j,η j<=θ/2)
  (hG: ∀ j,Ys (V j) (I j) (G j) θ γ c (η j))
  (t: ∀ j,I j → K j) (ht: ∀ j e y,y∈(G j).targets e →
   (Z1 j ((G j).source e)-Z1 j y)*(Z2 j ((G j).source e)-Z2 j y)=t j e)
  (hWtop: zv (fun j=>YB (Z1 j) (Z2 j) (Yc j) (Yd j)) zG zG): False:=by
 obtain ⟨δ,hδ,_,hlow⟩ :=arithmetic_balanced_length G θ γ c η Z1 Z2 Yc Yd hθ hγ hγ1 hcγ hn hη hη0 hηb hG t ht hWtop
 let W:=fun j=>YB (Z1 j) (Z2 j) (Yc j) (Yd j)
 let A:=fun j=>Yv (Z1 j) (Z2 j) (Yc j) (Yd j)
 let m:=fun j=>totalMass (Z1 j) (Z2 j) (Yc j) (Yd j)
 let F:=fun j=>Ya (m j) (Y9 (G j).Ye (G j).targets δ)
 let R:=fun j=>Ya (m j) (Y9
  ((G j).Yw ((za (V j):xR)^γ)) ((G j).Yy ((za (V j):xR)^γ)) δ)
 have hF0 (j): 0<=F j:=zq (fun C _=>mul_nonneg (Y4 _ _ _ _ C)
  (zq (fun e _=>mul_nonneg ((G j).YL e) (zc5 _ _ _))))
 have hR0 (j): 0<=R j:=zq (fun C _=>mul_nonneg (Y4 _ _ _ _ C)
  (zq (fun y _=>mul_nonneg ((G j).Qh _ y) (zc5 _ _ _))))
 have hcomp:=QG G θ γ c η Z1 Z2 Yc Yd hθ hγ hγ1 hcγ hn hη hη0 hηb hG t ht
 have hcut:=sampling_cut_approximation_rates G θ γ c η Z1 Z2 Yc Yd δ hδ hθ hγ hγ1 hc hcγ hn hη hη0 hηb hG t ht
 have hf:=zcs W A F (64+8/θ) (by positivity)
  (fun j=>ZK _ _ _ _) (fun j=>Ze _ _ _ _) hF0 hWtop hcomp hcut.1
 have hr:=zcs W A R (64+8/θ) (by positivity)
  (fun j=>ZK _ _ _ _) (fun j=>Ze _ _ _ _) hR0 hWtop hcomp hcut.2
 apply length_rate_contradiction W F R (fun j=>Ya (m j) (fun C=>Z3 δ (Yb zb C)))
  (fun j=>(G j).ZA ((za (V j):xR)^γ)) δ (δ/4) hδ (by positivity)
  hWtop hf hr (zfx G θ γ c η hθ hγ1 hηb hn hG) hlow
 filter_upwards [sampling_atoms_eventually G θ γ c η hγ hγ1 δ hδ hn hG] with j hj
 exact arithmetic_length_upper (G j) (Z1 j) (Z2 j) (Yc j) (Yd j) (t j) (ht j) δ
  ((za (V j):xR)^γ) hδ.le (jx (by exact_mod_cast (show 0<za (V j) by have:=(hG j).card_ge; omega)) γ)
  (hG j).card_ge ((hG j).W4 (by linarith [hηb j])) hj.1 hj.2.2.1 hj.2.1 hj.2.2.2.2 hj.2.2.2.1
end WeakPinned

end OAI
end

section
namespace OAI

universe u1 u2 u3

open scoped BigOperators Topology
open Filter MeasureTheory
namespace WeakPinned.Bounded

lemma weighted_select {J: Type u1} [zk J] (w T V: J → xR) (C ε: xR)
  (hw: ∀ j,0<w j) (hW: ∑ j,w j=1)
  (hT: ∀ j,0<=T j) (hV: ∀ j,0<=V j)
  (hC: 0<=C) (hε: 0<ε)
  (hTC: ∑ j,w j*T j<=C) (hVE: ∑ j,w j*V j<=ε):
  ∃ j,T j<=2*C+1∧V j<=2*ε:=by
 have hne: (zb: zd J).Nonempty:=by
  by_contra h
  rw [jh.mp h,WB] at hW
  norm_num at hW
 have hs: ∑ j,w j*(T j+(C+1)/ε*V j)<= ∑ j,w j*(2*C+1):=by
  simp only [mul_add,zh,← zz]
  rw [hW,one_mul]
  have hv:=zc hVE (show 0<=(C+1)/ε by positivity)
  have he: (∑ j,w j*((C+1)/ε*V j))=(C+1)/ε*(∑ j,w j*V j):=by
   simp only [zl]; apply ze rfl; intros; ring
  rw [he]
  have he' : (C+1)/ε*ε=C+1:=by field_simp
  rw [he'] at hv
  linarith
 obtain ⟨j,_,hj⟩ :=zd.exists_le_of_sum_le hne hs
 have hj' : T j+(C+1)/ε*V j<=2*C+1:=(mul_le_mul_iff_right₀ (hw j)).mp hj
 refine ⟨j,(jn (mul_nonneg (by positivity) (hV j))).trans hj',?_⟩
 have hv' : (C+1)/ε*V j<=2*C+1:=by linarith [hT j]
 have he: (C+1)/ε*(2*ε)=2*(C+1):=by field_simp
 by_contra h
 have hh:=wO (jo h) (show 0<(C+1)/ε by positivity)
 rw [he] at hh
 linarith

end WeakPinned.Bounded

namespace WeakPinned.Bounded
open Yn Yq Zi NumberField
variable {P: Type u2} [zk P] [zi P]
variable {K: Type u3} [Field K] [zD K]
variable (Z1 Z2: P → K) (Yc: zg Z1) (Yd: zg Z2)

omit Z1 Z2 Yc Yd in
lemma zaH (q: zd P → xR) (hq: ∀ C,0<=q C) (d d' : Yi P):
  0<=Zd q d d' :=by
 exact add_nonneg (zq (fun C _=>mul_nonneg (d.Y8 C) (hq C)))
  (zq (fun C _=>mul_nonneg (d'.Y8 C) (hq C)))

omit Z1 Z2 Yc Yd in
def Qb (d d' : Yi P): xR:=
 Zd (Yj zb) d d' +Z6 (Yp zb) d d'

omit Z1 Z2 Yc Yd in
lemma zev (d d' : Yi P): 0<=Qb d d' :=by
 apply add_nonneg (zaH _ (fun C=>Zv _ _) _ _)
 apply zq
 intro x _
 apply mul_nonneg _ (add_nonneg (d.Zu x) (d'.Zu x))
 simp only [Yp,zJ,ite_true]; positivity

omit [zD K] in
include Yc Yd in
lemma zcW (hn: 2<=za P):
  YN Z1 Z2 (Qb (P:=P)):=by
 intro v
 exact (ZZ Z1 Z2 Yc Yd hn _ v).add
  (Qm Z1 Z2 Yc Yd hn _ v)

lemma average_scaleEval (hn: 2<=za P):
  average Z1 Z2 Yc Yd Qb=YB Z1 Z2 Yc Yd+Yv Z1 Z2 Yc Yd:=by
 unfold Qb
 rw [Qp Z1 Z2 Yc Yd
  (ZZ Z1 Z2 Yc Yd hn _) (Qm Z1 Z2 Yc Yd hn _),
  zcD Z1 Z2 Yc Yd hn,zaM Z1 Z2 Yc Yd hn]
 rfl

def ZR (f: Yi P → Yi P → xR) (v: zC K): xR:=
 ∫ ω,f (arch Z1 v ω) (arch Z2 v ω) ∂ YT.YA

omit [zk P] [zD K] in
lemma zbN (f: Yi P → Yi P → xR) (hf: ∀ d d',0<=f d d')
 (v: zC K): 0<=ZR Z1 Z2 f v:=jV (fun _=>hf _ _)

lemma zdk (f: Yi P → Yi P → xR) (hf: ∀ d d',0<=f d d'):
  (∑ v,YH.Za v*ZR Z1 Z2 f v)<=average Z1 Z2 Yc Yd f:=by
 apply jn
 exact mul_nonneg (by positivity) (zq (fun v _=>hf _ _))

omit Z1 Z2 Yc Yd in
lemma archWeight_pos (v: zC K): 0<YH.Za v:=by
 unfold YH.Za
 apply div_pos
 · exact_mod_cast (zC.mult_pos (w:=v))
 · exact_mod_cast We (R:=ℚ) (M:=K)

lemma select_arch (hn: 2<=za P) (q: zd P → xR) (hq: ∀ C,0<=q C)
   (C ε: xR) (hC: 0<=C) (hε: 0<ε)
   (hscale: YB Z1 Z2 Yc Yd+Yv Z1 Z2 Yc Yd<=C)
   (hvar: Ya (totalMass Z1 Z2 Yc Yd) q<=ε):
   ∃ v: zC K,
    ZR Z1 Z2 Qb v<=2*C+1∧ZR Z1 Z2 (Zd q) v<=2*ε:=by
 apply weighted_select YH.Za _ _ C ε archWeight_pos YH.zdx
   (zbN Z1 Z2 _ zev)
   (zbN Z1 Z2 _ (zaH q hq)) hC hε
 · exact (zdk Z1 Z2 Yc Yd _ zev).trans
    (by rw [average_scaleEval Z1 Z2 Yc Yd hn]; exact hscale)
 · exact (zdk Z1 Z2 Yc Yd _ (zaH q hq)).trans
    (by rw [zcD Z1 Z2 Yc Yd hn]; exact hvar)

end WeakPinned.Bounded

end OAI
end

section
namespace OAI

universe u1 u2 u3 u4 u5 u6

open scoped BigOperators
namespace WeakPinned.Bounded
variable {P: Type u1} [zk P] [zi P]

def QH (u: P → xC) (x y: P): xR:=
 if x=y then 0 else |zn ‖u x-u y‖|

def QD (u: P → xC): xR:=
 (∑ x,∑ y,QH u x y)/((za P: xR)*((za P: xR)-1))

omit [zk P] in
lemma zdO (u: P → xC) (x y: P): 0<=QH u x y:=by
 unfold QH; split_ifs<;>positivity

lemma zcX (u: P → xC) (C: xR) (hn: 2<=za P)
  (hC: QD u<=C):
  (∑ x,∑ y,QH u x y)<=C*(za P: xR)*((za P: xR)-1):=by
 have hnR: (2:xR)<=za P:=by exact_mod_cast hn
 have hp: 0<(za P: xR)*((za P: xR)-1):=mul_pos (by linarith) (by linarith)
 simpa only [mul_assoc] using (ji hp).mp hC

lemma zd6 (u: P → xC) (hn: 2<=za P): 0<=QD u:=by
 have hnR: (2:xR)<=za P:=by exact_mod_cast hn
 exact div_nonneg (zq (fun _ _=>zq (fun _ _=>zdO _ _ _))) (mul_nonneg (by linarith) (by linarith))

lemma zfW (u: P → xC) (C: xR) (hn: 2<=za P) (hC: QD u<=C):
  ∃ x: P,(∑ y,QH u x y)<=C*(za P: xR):=by
 have hnR: (2:xR)<=za P:=by exact_mod_cast hn
 have hC0: 0<=C:=(zd6 u hn).trans hC
 have hsum:=zcX u C hn hC
 by_contra hnot
 push Not at hnot
 have hpos: zb.Nonempty (α:=P):=z9.mp (by simpa using (show 0<za P by omega))
 have hs:=zd.sum_lt_sum_of_nonempty hpos (fun x _=>hnot x)
 simp only [z4,zN,ju] at hs
 nlinarith

omit [zk P] in
lemma log_cost_large (u: P → xC) (R: xR) (hR: 1<R) (x y: P) (hxy: R< ‖u x-u y‖):
    zn R<=QH u x y:=by
  have hne: x≠y:=by intro he; subst y; simp at hxy; linarith
  rw [QH,if_neg hne]
  have hl:=JW (by linarith: 0<R) hxy.le
  exact hl.trans (q4 _)


lemma normalized_tail_card (u: P → xC) (C: xR) (x: P)
  (hx: (∑ y,QH u x y)<=C*(za P: xR))
  (hn: 2<=za P) (R: xR) (hR: 1<R):
  ((zb.filter (fun y=>R< ‖u y-u x‖)).card: xR)/(za P: xR)<=C/zn R:=by
 let A:=zb.filter (fun y=>R< ‖u y-u x‖)
 have hlog:=Je hR
 have hn0: (0:xR)<za P:=by exact_mod_cast (show 0<za P by omega)
 have hs: (A.card: xR)*zn R<= ∑ y,QH u x y:=by
  calc
   (A.card: xR)*zn R= ∑ y ∈ A,zn R:=by simp
   _<= ∑ y ∈ A,QH u x y:=by
    apply zf
    intro y hy
    apply log_cost_large u R hR x y
    simpa only [norm_sub_rev] using (zp.mp hy).2
   _<= ∑ y,QH u x y:=jg
    (j9 _) (fun y _ _=>zdO u x y)
 apply (J0 hn0 hlog).mpr
 nlinarith

omit [zk P] in
lemma log_cost_close (u: P → xC) (hu: zg u) (z: xC) (r: xR)
  (_hr: 0<r) (_hr2: r<1/2) (x y: P) (hx: ‖u x-z‖<r) (hy: ‖u y-z‖<r) (hxy: x≠y):
  -zn (2*r)<=QH u x y:=by
 have hne: u x-u y≠0:=zT.mpr (fun h=>hxy (hu h))
 have hp:=qG.mpr hne
 have hd: ‖u x-u y‖<2*r:=by
  have hh:=norm_sub_le_norm_sub_add_norm_sub (u x) z (u y)
  rw [norm_sub_rev z] at hh
  linarith
 have hh:=JW hp hd.le
 rw [QH,if_neg hxy]
 have habs:=neg_le_abs (zn ‖u x-u y‖)
 linarith

lemma small_ball_card (u: P → xC) (hu: zg u) (C: xR)
  (hn: 2<=za P) (hC: QD u<=C) (z: xC) (r: xR)
  (hr: 0<r) (hr2: r<1/2):
  (((zb.filter (fun x=> ‖u x-z‖<r)).card: xR)/(za P: xR))^2<=
    1/(za P: xR)+C/(-zn (2*r)):=by
 let A:=zb.filter (fun x=> ‖u x-z‖<r)
 let T:= -zn (2*r)
 have hT: 0<T:=by dsimp [T]; exact neg_pos.mpr (Real.log_neg (by positivity) (by linarith))
 have hnR: (2:xR)<=za P:=by exact_mod_cast hn
 have hn0: (0:xR)<za P:=by linarith
 have hC0: 0<=C:=(zd6 u hn).trans hC
 have ha: (A.card: xR)<=za P:=by exact_mod_cast jf A
 have ha0: (0:xR)<=A.card:=z8 _
 have hsum:=zcX u C hn hC
 have hpoint: ∀ x y: P,(if x∈A∧y∈A∧x≠y then T else 0)<=QH u x y:=by
  intro x y
  split_ifs with h
  · exact log_cost_close u hu z r hr hr2 x y (zp.mp h.1).2
      (zp.mp h.2.1).2 h.2.2
  · exact zdO _ _ _
 have hs:=zf (s:=zb) (fun x _=>
  zf (s:=zb) (fun y _=>hpoint x y))
 have heq: (∑ x: P,∑ y: P,if x∈A∧y∈A∧x≠y then T else 0)=
    (A.card: xR)*((A.card: xR)-1)*T:=by
  have hrw (x: P): (∑ y: P,if x∈A∧y∈A∧x≠y then T else 0)=
      if x∈A then ((A.card: xR)-1)*T else 0:=by
    by_cases hx: x∈A
    · simp only [hx,true_and,if_pos]
      have hf: zb.filter (fun y=>y∈A∧x≠y)=A.erase x:=by
       ext y; simp [ne_comm,and_comm]
      rw [← ja,hf,z4,jy hx,ju]
      rw [Ju (qp.mpr ⟨x,hx⟩),qe]
    · simp [hx]
  simp_rw [hrw]
  rw [← ja]
  simp only [Jp,z5,z4,ju]
  ring
 rw [heq] at hs
 have hcub: (A.card: xR)^2*T<=(za P: xR)*T+C*(za P: xR)^2:=by
  have hCT:=mul_nonneg hC0 hn0.le
  have hAT:=zs ha hT.le
  nlinarith
 change ((A.card: xR)/(za P: xR))^2<=1/(za P: xR)+C/T
 rw [div_pow]
 apply (ji (wy hn0)).mpr
 apply (JE hT).mp
 have he: (1/(za P: xR)+C/T)*(za P: xR)^2*T=
    (za P: xR)*T+C*(za P: xR)^2:=by field_simp [ne_of_gt hn0,ne_of_gt hT]
 rw [he]
 exact hcub

end WeakPinned.Bounded

namespace WeakPinned.Bounded
open Yn Yq Zi NumberField MeasureTheory
open scoped BigOperators

lemma weighted_deviation {J: Type u2} [zk J] (p f: J → xR) (a: xR)
  (hp: ∀ j,0<=p j) (hs: ∑ j,p j=1):
  (∑ j,p j*|f j-∑ k,p k*f k|)<=2*∑ j,p j*|f j-a| :=by
 have hm: |a-∑ j,p j*f j| <= ∑ j,p j*|f j-a| :=by
  have he: a-(∑ j,p j*f j)= ∑ j,p j*(a-f j):=by
   simp only [mul_sub,zy,← zz,hs,one_mul]
  rw [he]
  refine (jc _ _).trans ?_
  apply zf
  intro j _
  rw [abs_mul,zW (hp j),Js]
 calc
  _<= ∑ j,p j*(|f j-a|+|a-∑ k,p k*f k|):=by
   apply zf
   intro j _
   exact zc (abs_sub_le (f j) a _) (hp j)
  _=(∑ j,p j*|f j-a|)+|a-∑ k,p k*f k| :=by
   simp only [mul_add,zh,← zz,hs,one_mul]
  _<=_:=by linarith

variable {P: Type u3} [zk P] [zi P]

def YR (f: P → P → xR): xR:= ∑ x,∑ y,YG zb x y*f x y

lemma zct (hn: 2<=za P) (x y: P): 0<=YG zb x y:=by
 have hn' : (2:xR)<=za P:=by exact_mod_cast hn
 simp only [YG,zJ,true_and,zN]
 split_ifs
 · exact div_nonneg zero_le_one (mul_nonneg (by positivity) (by linarith))
 · exact le_rfl

lemma zfy (hn: 2<=za P): YR (fun _ _: P=>1)=1:=by
 simp only [YR,mul_one,Z7 zb (by simpa using hn)]
 apply Zw
 exact z9.mp (by simpa using (show 0<za P by omega))

lemma zee (hn: 2<=za P) {f g: P → P → xR}
   (h: ∀ x y,x≠y → f x y<=g x y): YR f<=YR g:=by
 apply zf
 intro x _
 apply zf
 intro y _
 by_cases hxy: x=y
 · subst y; simp [YG]
 · exact zc (h x y hxy) (zct hn x y)

lemma zeG (f g: P → P → xR): YR (fun x y=>f x y+g x y)=YR f+YR g:=by
 simp only [YR,mul_add,zh]

lemma pairMean_left (hn: 2<=za P) (f: P → xR):
  YR (fun x _=>f x)=∑ x,Yp zb x*f x:=by
 simp only [YR,← zz,Z7 zb (by simpa using hn)]

lemma pairMean_right (hn: 2<=za P) (f: P → xR):
  YR (fun _ y=>f y)=∑ y,Yp zb y*f y:=by
 rw [YR,zA]
 simp_rw [zaI zb _ _,← zz,Z7 zb (by simpa using hn)]

lemma pairMean_deviation (hn: 2<=za P) (f: P → P → xR) (a: xR):
  YR (fun x y=> |f x y-YR f|)<=2*YR (fun x y=> |f x y-a|):=by
 have h:=weighted_deviation (fun z: P×P=>YG zb z.1 z.2)
  (fun z=>f z.1 z.2) a (fun z=>zct hn z.1 z.2)
  (by simpa only [z6,YR,mul_one] using zfy (P:=P) hn)
 simpa only [z6,YR] using h

lemma pairMean_overlap (d: Yi P) (_hn: 2<=za P):
  YR (Yx d.mass)=Ya d.mass (Yj zb):=by
 exact (zec d.mass (YG zb)).symm

lemma depth_center_bound (d: Yi P) (hn: 2<=za P):
  YR (fun x y=> |d.value x y-d.M|)<=Ya d.mass (Yj zb)+
   2*(∑ x,Yp zb x*d.Yh x):=by
 calc
  _<=YR (fun x y=>Yx d.mass x y+d.Yh x+d.Yh y):=by
   apply zee hn
   intro x y hxy
   rw [show Yx d.mass x y=d.YM x y hxy from d.zcd hn x y hxy,
    d.zaf hn x y hxy]
   have hL:=d.zaZ x y hxy
   have hx:=d.Zu x
   have hy:=d.Zu y
   exact abs_le.mpr ⟨by linarith,by linarith⟩
  _=_:=by rw [zeG,zeG,pairMean_overlap d hn,pairMean_left hn,pairMean_right hn]; ring

end WeakPinned.Bounded

namespace WeakPinned.Bounded
open Yn Yq Zi NumberField MeasureTheory
open scoped BigOperators
variable {P: Type u4} [zk P] [zi P]

def zba (d: Yi P): xR:=
 Ya d.mass (Yj zb)+∑ x,Yp zb x*d.Yh x

lemma singleScale_nonneg (d: Yi P): 0<=zba d:=by
 refine add_nonneg (zq (fun C _=>mul_nonneg (d.Y8 C) (Zv _ _))) ?_
 apply zq
 intro x _
 apply mul_nonneg _ (d.Zu x)
 simp only [Yp,zJ,ite_true]; positivity

lemma scaleEval_eq (d d' : Yi P): Qb d d'=zba d+zba d' :=by
 simp only [Qb,zba,Zd,Z6,mul_add,zh]; ring

lemma singleScale_le_left (d d' : Yi P): zba d<=Qb d d' :=by
 rw [scaleEval_eq]; exact jn (singleScale_nonneg d')

def Z5 (u: P → xC) (x y: P): xR:= -zn ‖u x-u y‖
def ZS (u: P → xC) (ω: YT.YV) (x y: P): xR:=
 if x=y then 0 else |YT.error ω (u x) (u y)|

lemma raw_center_grid_bound (u: P → xC) (d: Yi P) (ω: YT.YV)
  (hn: 2<=za P) (hd: ∀ x y,x≠y → d.value x y=YT.depth ω (u x) (u y)):
  YR (fun x y=> |Z5 u x y-YR (Z5 u)|)<=
   4*zba d+2*YR (ZS u ω):=by
 have h1:=pairMean_deviation hn (Z5 u) d.M
 have h2: YR (fun x y=> |Z5 u x y-d.M|)<=
   YR (fun x y=> |d.value x y-d.M|)+YR (ZS u ω):=by
  rw [← zeG]
  apply zee hn
  intro x y hxy
  simp only [ZS,if_neg hxy]
  have he: Z5 u x y-d.M=(d.value x y-d.M)-YT.error ω (u x) (u y):=by
   rw [hd x y hxy]; simp only [Z5,YT.error]; ring
  rw [he]
  exact abs_sub _ _
 have h3:=depth_center_bound d hn
 have hL: 0<=Ya d.mass (Yj zb):=
  zq (fun C _=>mul_nonneg (d.Y8 C) (Zv _ _))
 unfold zba
 linarith

lemma zbL (u: P → xC) (hu: zg u):
   zx (fun ω=>YR (ZS u ω)) YT.YA:=by
 apply zt
 intro x _
 apply zt
 intro y _
 by_cases hxy: x=y
 · simp only [ZS,hxy,ite_true,mul_zero]; exact jG _ _ _
 · simpa only [ZS,if_neg hxy] using
    ((YT.Y6 (hu.ne hxy)).abs.const_mul (YG zb x y))

lemma mean_pairGridError (u: P → xC) (hu: zg u) (hn: 2<=za P):
  (∫ ω,YR (ZS u ω) ∂ YT.YA)<=4:=by
 have hi (x y: P): zx (fun ω=>YG zb x y*ZS u ω x y) YT.YA:=by
  by_cases hxy: x=y
  · simp only [ZS,hxy,ite_true,mul_zero]; exact jG _ _ _
  · simpa only [ZS,if_neg hxy] using
      ((YT.Y6 (hu.ne hxy)).abs.const_mul (YG zb x y))
 simp only [YR]
 rw [zK _ (fun x _=>zt _ (fun y _=>hi x y))]
 simp_rw [zK _ (fun y _=>hi _ y),zI]
 calc
  _<= ∑ x,∑ y,YG zb x y*4:=by
    apply zf; intro x _
    apply zf; intro y _
    apply zc _ (zct hn x y)
    by_cases hxy: x=y
    · simp only [ZS,hxy,ite_true,integral_zero]; norm_num
    · simpa only [ZS,if_neg hxy] using YT.zab (hu.ne hxy)
  _=4:=by
    have h:=zfy (P:=P) hn
    simp only [YR,mul_one] at h
    simp only [← zz,h,one_mul]

variable {K: Type u5} [Field K] [zD K]
variable (Z1 Z2: P → K) (Yc: zg Z1) (Yd: zg Z2)

omit [zD K] in
include Yc Yd in
lemma zcz (hn: 2<=za P) (v: zC K):
  YR (fun x y=> |Z5 (fun x=>v.embedding (Z1 x)) x y-
   YR (Z5 (fun x=>v.embedding (Z1 x)))|)<=4*ZR Z1 Z2 Qb v+8:=by
 let u: P → xC:=fun x=>v.embedding (Z1 x)
 let L:=YR (fun x y=> |Z5 u x y-YR (Z5 u)|)
 have hu: zg u:=v.embedding.injective.comp Yc
 have he:=mean_pairGridError u hu hn
 have hbound: ∀ᵐ ω ∂ YT.YA,L<=4*Qb (arch Z1 v ω) (arch Z2 v ω)+2*YR (ZS u ω):=by
  filter_upwards [good_ae Z1 Yc v] with ω hgood
  have h:=raw_center_grid_bound u (arch Z1 v ω) ω hn (fun x y hxy=>by simp [arch,hgood,hxy,u])
  have hs:=singleScale_le_left (arch Z1 v ω) (arch Z2 v ω)
  dsimp only [L]
  linarith
 have hh:=integral_mono_ae (zM L)
  (((zcW Z1 Z2 Yc Yd hn v).const_mul 4).add ((zbL u hu).const_mul 2)) hbound
 simp only [jB] at hh
 rw [integral_add ((zcW Z1 Z2 Yc Yd hn v).const_mul 4)
  ((zbL u hu).const_mul 2),zI,zI] at hh
 simp only [jT,MeasureTheory.probReal_univ,one_smul] at hh
 change L<=4*ZR Z1 Z2 Qb v+8
 change L<=4*ZR Z1 Z2 Qb v+2*(∫ ω,YR (ZS u ω) ∂ YT.YA) at hh
 linarith

end WeakPinned.Bounded

namespace WeakPinned.Bounded
open Yq
variable {P: Type u6} [zk P] [zi P]

def W9 (u: P → xC) (x: P): xC:=(zB (YR (Z5 u)): xC)*u x

lemma zcu (u: P → xC) (hu: zg u):
  zg (W9 u):=by
 intro x y h
 apply hu
 exact mul_left_cancel₀ (by exact_mod_cast (Jq (YR (Z5 u)))) h

lemma logAverage_pairMean (u: P → xC):
   QD u=YR (fun x y=> |zn ‖u x-u y‖|):=by
 unfold QD YR
 simp only [jJ]
 apply ze rfl; intro x _
 apply ze rfl; intro y _
 by_cases hxy: x=y
 · simp [YG,QH,hxy]
 · simp [YG,QH,hxy,jK,mul_comm]

lemma logNormalize_log (u: P → xC) (hu: zg u) (x y: P) (hxy: x≠y):
  zn ‖W9 u x-W9 u y‖=YR (Z5 u)+zn ‖u x-u y‖ :=by
 have hz: ‖u x-u y‖≠0:=wH.mpr (zT.mpr (hu.ne hxy))
 simp only [W9,← mul_sub,norm_mul,qB,zF,
  abs_of_pos (Jf _)]
 rw [JI (Jq _) hz,qI]

lemma zdP (u: P → xC) (hu: zg u) (hn: 2<=za P):
  QD (W9 u)=YR (fun x y=> |Z5 u x y-YR (Z5 u)|):=by
 rw [logAverage_pairMean]
 apply jM
 all_goals
  apply zee hn
  intro x y hxy
  rw [logNormalize_log u hu x y hxy]
  have he: |YR (Z5 u)+zn ‖u x-u y‖|=|Z5 u x y-YR (Z5 u)| :=by
   rw [← abs_neg]; congr 1; unfold Z5; ring
  rw [he]

end WeakPinned.Bounded

end OAI
end

section
namespace OAI

universe u1 u2 u3 u4

open MeasureTheory Filter Set
open scoped Topology BigOperators ENNReal
namespace WeakPinned.Bounded
open scoped Classical
local instance: zu Sphere:=borel Sphere
local instance: jt Sphere:=⟨rfl⟩

variable {V: Type u1} {X: Type u2} [zk V] [zu X] [zZ X]

def Zt (U: V → X): zm X:=YS (fun _=>(za V:xR)⁻¹) U

omit [zZ X] in
lemma uniformLaw_probability (U: V → X) (hn: 0<za V): zo (Zt U):=by
 apply QS
 · intro; positivity
 · simp only [z4,zN,ju]
   exact mul_inv_cancel₀ (by exact_mod_cast hn.ne')

def Y2 (U: V → X) (hn: 0<za V): zj X:=
 ⟨Zt U,uniformLaw_probability U hn⟩

lemma zew (U: V → X) (s: Set X) [wz (fun x=>U x∈s)]:
  Zt U s=zU (((zb.filter (fun x=>U x∈s)).card:xR)/(za V:xR)):=by
 simp only [Zt,YS,zm.finsetSum_apply,zm.smul_apply,
  JK,zm.dirac_apply,jO,Pi.one_apply,mul_ite,mul_one,mul_zero]
 rw [← ja,z4,ju]
 rw [jK,qn (z8 _),ENNReal.ofReal_natCast]

variable {P: ℕ → Type u4} [∀ n,zk (P n)] [∀ n,zi (P n)]

lemma zas (u: ∀ n,P n → xC) (x: ∀ n,P n)
   (hu: ∀ n,zg (u n)) (hn: ∀ n,2<=za (P n))
   (hcard: zv (fun n=>(za (P n):xR)) zG zG)
   (C: xR) (hC: 0<=C) (hlog: ∀ n,QD (u n)<=C)
   (hx: ∀ n,(∑ y,QH (u n) (x n) y)<=C*(za (P n):xR))
   (β: zj Sphere)
   (ht: zv (fun n=>Y2 (fun y=>((u n y-u n (x n)):Sphere))
    (by have:=hn n; omega)) zG (𝓝 β)):
   zR (β:zm Sphere):=by
 apply weak_limit_nonatomic ht
 · intro ε hε
   let R:=zB (C/ε+1)
   have hR: 1<R:=by dsimp [R]; rw [Real.one_lt_exp_iff]; positivity
   refine ⟨R,zH (fun n=> ?_)⟩
   change Zt (fun y=>((u n y-u n (x n)):Sphere)) _<=_
   rw [zew]
   apply j7
   have hh:=normalized_tail_card (u n) C (x n) (hx n) (hn n) R hR
   have hs: (zb.filter (fun y=>(((u n y-u n (x n)):Sphere))∈
     (z3 '' J2 (0:xC) R)ᶜ))=
     zb.filter (fun y=>R<‖u n y-u n (x n)‖):=by
    ext y
    simp [Metric.mem_closedBall,dist_eq_norm]
   change (((zb.filter (fun y=>(((u n y-u n (x n)):Sphere))∈
    (z3 '' J2 (0:xC) R)ᶜ)).card:xR)/(za (P n):xR))<=ε
   rw [hs]
   apply hh.trans
   rw [show zn R=C/ε+1 by simp [R]]
   apply (ji (by positivity: 0<C/ε+1)).mpr
   have he: ε*(C/ε+1)=C+ε:=by field_simp
   rw [he]
   linarith
 · intro z ε hε
   let T:=2*C/ε^2+1
   let r:=zB (-T)/2
   have hT: 0<T:=by dsimp [T]; positivity
   have hr: 0<r:=by dsimp [r]; positivity
   have hr2: r<1/2:=by dsimp [r]; have hh:=Real.exp_lt_one_iff.mpr (neg_neg_of_pos hT); linarith
   have hsmall: zv (fun n=>1/(za (P n):xR)) zG (𝓝 0):=by simpa only [one_div,jk] using (JS.comp hcard)
   have hsmall' : ∀ᶠ n in zG,1/(za (P n):xR)<=ε^2/2:=
    hsmall.eventually_le_const (by positivity)
   refine ⟨r,hr,hsmall'.mono (fun n hn' => ?_)⟩
   change Zt (fun y=>((u n y-u n (x n)):Sphere)) _<=_
   rw [zew]
   apply j7
   have hs: (zb.filter (fun y=>(((u n y-u n (x n)):Sphere))∈
     z3 '' Metric.ball z r))=
     zb.filter (fun y=> ‖u n y-(z+u n (x n))‖<r):=by
    ext y
    simp only [zp,zJ,true_and,Set.mem_image,OnePoint.coe_eq_coe,exists_eq_right,
     WE,dist_eq_norm]
    ring_nf
   rw [hs]
   have hh:=small_ball_card (u n) (hu n) C (hn n) (hlog n) (z+u n (x n)) r hr hr2
   have hl: -zn (2*r)=T:=by
    rw [show 2*r=zB (-T) by dsimp [r]; ring,qI,neg_neg]
   rw [hl] at hh
   have hCT: C/T<=ε^2/2:=by
    apply (ji hT).mpr
    have he: ε^2/2*T=C+ε^2/2:=by dsimp [T]; field_simp
    rw [he]
    linarith [sq_nonneg ε]
   nlinarith

end WeakPinned.Bounded

end OAI
end

section
namespace OAI

universe u1 u2 u3 u4 u5 u6 u7

section
open MeasureTheory Filter
open scoped BigOperators Topology ENNReal
namespace WeakPinned.Bounded

variable {I: Type u1} {V: Type u2} {X: Type u3} {Y: Type u4} [zk I] [zk V]
 [zu X] [zu Y]

lemma tripleLaw_edge (w: I → xR) (p: I → V → xR) (U: I × V → X)
  (hw: ∀ i,0<=w i) (hp: ∀ i x,0<=p i x) (hpsum: ∀ i,∑ x,p i x=1):
  YS (ZF w p) (fun r=>U (r.1,r.2.1))=YS (ZU w p) U:=by
 unfold YS ZF ZU
 simp only [z6]
 apply ze rfl
 intro i _
 apply ze rfl
 intro x _
 rw [show (∑ z,∑ t,zU (w i*p i x*p i z*p i t) • zm.dirac (U (i,x)))=
  ∑ z,zU (w i*p i x*p i z) • zm.dirac (U (i,x)) by
   apply ze rfl
   intro z _
   rw [← WF,← JT (fun t _=>mul_nonneg (mul_nonneg (mul_nonneg (hw i) (hp i x)) (hp i z)) (hp i t)),
    ← zl,hpsum,mul_one]]
 rw [← WF,← JT (fun z _=>mul_nonneg (mul_nonneg (hw i) (hp i x)) (hp i z)),
  ← zl,hpsum,mul_one]

lemma finiteLaw_mono (w v: I → xR) (U: I → X) (hle: ∀ i,w i<=v i):
  YS w U<=YS v U:=by
 apply zm.le_iff.mpr
 intro s hs
 simp only [YS,zm.finsetSum_apply,zm.smul_apply,JK]
 apply zf
 intro i _
 gcongr
 exact hle i

lemma finiteLaw_prod (w: I → xR) (v: V → xR) (U: I → X) (W: V → Y)
  (hw: ∀ i,0<=w i):
  (YS w U).prod (YS v W)=
   YS (fun r: I × V=>w r.1*v r.2) (fun r=>(U r.1,W r.2)):=by
 simp only [YS,← zm.sum_fintype,zm.prod_sum,
  zm.prod_smul_left,zm.prod_smul_right,zm.dirac_prod_dirac,
  smul_smul,qn (hw _),mul_comm]

lemma finiteLaw_smul (w: I → xR) (U: I → X) (c: xR) (hc: 0<=c):
  YS (fun i=>c*w i) U=zU c •YS w U:=by
 simp only [YS,qn hc,zd.smul_sum,smul_smul]

end WeakPinned.Bounded

end
open MeasureTheory Filter
open scoped BigOperators Topology ENNReal
namespace WeakPinned.Bounded
open Yq
variable {V: Type u5} {I: Type u6} {X: Type u7} [zk V] [zi V] [zk I]
 [zu X] [zZ X]
 [TopologicalSpace X] [jt X] [HasOuterApproxClosed X]
variable (G: Core.YF V I)

lemma graph_edge_eval (F: V → V → xR):
  (∑ e,G.Ye e*∑ y,Yp (G.targets e) y*F (G.source e) y)=
   ∑ x,∑ y,G.YJ x y*F x y:=by
 rw [← G.zed]
 simp only [zl,← mul_assoc,G.zcV]
 exact zA

lemma zfc (U: V → V → X) (hG: 0<G.Yr)
  (hB: ∀ e,(G.targets e).Nonempty):
  YS (ZU G.Ye (fun e=>Yp (G.targets e)))
   (fun r=>U (G.source r.1) r.2)=
  YS (fun r: V × V=>G.YJ r.1 r.2) (fun r=>U r.1 r.2):=by
 have hw (r: I × V): 0<=ZU G.Ye (fun e=>Yp (G.targets e)) r:=
  mul_nonneg (G.YL _) (Core.YF.zaD _ _)
 let: zo (YS (ZU G.Ye (fun e=>Yp (G.targets e)))
   (fun r=>U (G.source r.1) r.2)):=QS _ _ hw
    (zeX _ _ (G.Zn hG) (fun e=>Zw _ (hB e)))
 let: zo (YS (fun r: V × V=>G.YJ r.1 r.2) (fun r=>U r.1 r.2)):=
  QS _ _ (fun r=>G.ze5 _ _)
   (by simpa only [z6] using G.ze6 hG)
 apply ext_of_forall_integral_eq_of_IsFiniteMeasure
 intro f
 rw [QL _ _ hw,QL _ _ (fun r=>G.ze5 _ _)]
 simp only [ZU,z6,mul_assoc,← zl]
 exact graph_edge_eval G (fun x y=>f (U x y))

omit G in
lemma pairProb_le_uniform (hn: 2<=za V) (x y: V):
   YG zb x y<=2*(za V:xR)⁻¹*(za V:xR)⁻¹:=by
 have hnR: (2:xR)<=za V:=by exact_mod_cast hn
 have hn0: (0:xR)<za V:=by linarith
 simp only [YG,zJ,true_and,zN]
 split_ifs
 · field_simp
   apply (ji (by linarith: 0<(za V:xR)-1)).mpr
   nlinarith
 · positivity

omit [zk I] [zZ X] [TopologicalSpace X] [jt X] [HasOuterApproxClosed X] in
lemma zex (U: V → X) (hn: 2<=za V) (M: xR) (hM: 0<=M)
  (hdom: ∀ x y,G.YJ x y<=M*YG zb x y):
  YS (fun r: V × V=>G.YJ r.1 r.2) (fun r=>(U r.1,U r.2))<=
   zU (2*M) • (Zt U).prod (Zt U):=by
 rw [Zt,finiteLaw_prod _ _ _ _ (fun _=>by positivity),← finiteLaw_smul _ _ _ (by positivity)]
 apply finiteLaw_mono
 intro r
 calc
  _<=M*YG zb r.1 r.2:=hdom _ _
  _<=M*(2*(za V:xR)⁻¹*(za V:xR)⁻¹):=
   zc (pairProb_le_uniform hn _ _) hM
  _=_:=by ring

end WeakPinned.Bounded

end OAI
end

section
namespace OAI

universe u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12

section
open MeasureTheory Filter Set
open scoped Topology
namespace WeakPinned.Bounded

variable {X: Type u1} {Y: Type u2} [zu X] [zu Y]

lemma zd7 (j: X → Y) (hj: MeasurableEmbedding j)
  (μ: zm Y) [zo μ] (hfin: ∀ᵐ y ∂  μ,y∈range j):
  zo (μ.comap j):=by
 constructor
 rw [hj.comap_apply,image_univ]
 exact qu (subset_univ _) (by
  convert ae_iff.mp hfin using 2
  ext y
  simp) |>.trans measure_univ

lemma zeV (j: X → Y) (hj: MeasurableEmbedding j)
  (μ: zm Y) (hfin: ∀ᵐ y ∂  μ,y∈range j): (μ.comap j).map j=μ:=by
 rw [hj.map_comap]
 exact zm.restrict_eq_self_of_ae_mem hfin

lemma chart_ae_iff (j: X → Y) (hj: MeasurableEmbedding j) (μ: zm Y)
  {s: Set X} : (∀ᵐ x ∂  μ.comap j,x∈s) ↔ μ (j '' sᶜ)=0:=by
 rw [ae_iff,hj.comap_apply]
 rfl

variable [TopologicalSpace X] [TopologicalSpace Y] [jt X] [jt Y]

lemma zd8 (j: X → Y) (hj: JH j)
  [HasOuterApproxClosed Y] (α: ℕ → zj Y) (β: zj Y)
  (ht: zv α zG (𝓝 β)) (s: Set X) (hs: wV s)
  (hα: ∀ n,(α n: zm Y) (j '' sᶜ)=0):
  ∀ᵐ x ∂  (β: zm Y).comap j,x∈s:=by
 rw [chart_ae_iff j hj.measurableEmbedding]
 apply jM _ zero_le
 apply (zj.le_liminf_measure_open_of_tendsto ht
  (hj.isOpenMap _ hs.isOpen_compl)).trans
 apply liminf_le_of_frequently_le'
 exact (zH (fun n=>le_of_eq (hα n))).frequently

end WeakPinned.Bounded

end
section
open MeasureTheory Filter Set
open scoped Topology
namespace WeakPinned.Bounded

lemma zcG {A: Type u3} {B: Type u4} {X: Type u5} {Y: Type u6} [zu A] [zu B]
  [zu X] [zu Y] (j: A → X) (k: B → Y)
  (hj: zr j) (hk: MeasurableEmbedding k)
  (f: A → B) (g: X → Y) (hf: zr f) (hg: zr g)
  (μ: zm A) (ν: zm B) (hcomm: k ∘ f=g ∘ j)
  (hm: (μ.map j).map g=ν.map k): μ.map f=ν:=by
 apply hk.map_injective
 rw [zm.map_map hk.measurable hf,hcomm,← zm.map_map hg hj]
 exact hm

lemma map_pull_ac {A: Type u7} {B: Type u8} [zu A] [zu B]
  (j: A → B) (hj: MeasurableEmbedding j) (μ ν: zm A)
  (h: μ.map j ≪ ν.map j): μ≪ν:=by
 intro s hs
 have hν: ν.map j (j '' s)=0:=by
  rw [hj.map_apply,hj.injective.preimage_image]
  exact hs
 have hμ:=h hν
 rwa [hj.map_apply,hj.injective.preimage_image] at hμ

lemma zcv {A: Type u9} {B: Type u10} [zu A] [zu B]
  (j: A → B) (hj: MeasurableEmbedding j) (μ: zm A):
  ∀ᵐ x ∂ μ.map j,x∈range j:=by
 apply (ae_map_iff hj.measurable.aemeasurable hj.measurableSet_range).mpr
 exact zH (fun _=>mem_range_self _)

abbrev QV: xC × xC → Sphere × Sphere:=qr z3 z3
abbrev Qy: Qz xC → Qz Sphere:=qr z3
 (qr z3 QV)
abbrev ZB: Expanded xC → Expanded Sphere:=qr Qy (qr QV QV)

lemma Zj: JH QV:=
 jS.prodMap jS

lemma ZV: JH Qy:=
 jS.prodMap (jS.prodMap Zj)

lemma WY: JH ZB:=
 ZV.prodMap (Zj.prodMap Zj)

end WeakPinned.Bounded

end
open MeasureTheory Filter
open scoped BigOperators Topology ENNReal
namespace WeakPinned.Bounded
open Yq
variable {V: Type u11} {I: Type u12} [zk V] [zi V] [zk I]
variable (G: Core.YF V I)
local instance: zu Sphere:=borel Sphere
local instance: jt Sphere:=⟨rfl⟩

omit [zk I] in
lemma zb5 (r: I × V):
  0<=ZU G.Ye (fun e=>Yp (G.targets e)) r:=
 mul_nonneg (G.YL _) (Core.YF.zaD _ _)

omit [zk I] in
lemma zbt (r: I × V × V × V):
  0<=ZF G.Ye (fun e=>Yp (G.targets e)) r:=
 mul_nonneg (mul_nonneg (mul_nonneg (G.YL _) (Core.YF.zaD _ _))
  (Core.YF.zaD _ _)) (Core.YF.zaD _ _)

def YX (U1 U2: V → Sphere) (hG: 0<G.Yr)
  (hB: ∀ e,(G.targets e).Nonempty): zj (Qz Sphere):=
 zdS (ZU G.Ye (fun e=>Yp (G.targets e)))
  (zbV G.source U1 U2) (zb5 G)
   (zeX _ _ (G.Zn hG) (fun e=>Zw _ (hB e)))

def Y3 (U1 U2: V → Sphere) (hG: 0<G.Yr)
  (hB: ∀ e,(G.targets e).Nonempty): zj (Expanded Sphere):=
 zdS (ZF G.Ye (fun e=>Yp (G.targets e)))
  (zat G.source U1 U2) (zbt G)
   (sum_tripleWeight _ _ (G.Zn hG) (fun e=>Zw _ (hB e)))

lemma expandedProbability_edge (U1 U2: V → Sphere) (hG: 0<G.Yr)
  (hB: ∀ e,(G.targets e).Nonempty):
  (Y3 G U1 U2 hG hB:zm (Expanded Sphere)).map j0=
   (YX G U1 U2 hG hB:zm (Qz Sphere)):=by
 change (YS _ _).map _=YS _ _
 rw [zd9 _ _ _ zY]
 exact tripleLaw_edge G.Ye (fun e=>Yp (G.targets e)) (zbV G.source U1 U2) G.YL (fun e=>Core.YF.zaD _) (fun e=>Zw _ (hB e))

lemma edgeProbability_dom₁ (U1 U2: V → Sphere) (hG: 0<G.Yr)
  (hB: ∀ e,(G.targets e).Nonempty) (hn: 2<=za V) (M: xR) (hM: 0<=M)
  (hdom: ∀ x y,G.YJ x y<=M*YG zb x y):
  (YX G U1 U2 hG hB:zm (Qz Sphere)).map (fun q=>(q.1,q.2.2.1))<=
   zU (2*M) • (Zt U1).prod (Zt U1):=by
 change (YS (ZU G.Ye (fun e=>Yp (G.targets e)))
  (zbV G.source U1 U2)).map (fun q=>(q.1,q.2.2.1))<=_
 rw [zd9 _ _ (fun q: Qz Sphere=>(q.1,q.2.2.1)) (by fun_prop)]
 change YS (ZU G.Ye (fun e=>Yp (G.targets e))) (fun r=>(U1 (G.source r.1),U1 r.2))<=_
 rw [zfc G (fun x y=>(U1 x,U1 y)) hG hB]
 exact zex G U1 hn M hM hdom

lemma edgeProbability_dom₂ (U1 U2: V → Sphere) (hG: 0<G.Yr)
  (hB: ∀ e,(G.targets e).Nonempty) (hn: 2<=za V) (M: xR) (hM: 0<=M)
  (hdom: ∀ x y,G.YJ x y<=M*YG zb x y):
  (YX G U1 U2 hG hB:zm (Qz Sphere)).map (fun q=>(q.2.1,q.2.2.2))<=
   zU (2*M) • (Zt U2).prod (Zt U2):=by
 change (YS (ZU G.Ye (fun e=>Yp (G.targets e)))
  (zbV G.source U1 U2)).map (fun q=>(q.2.1,q.2.2.2))<=_
 rw [zd9 _ _ (fun q: Qz Sphere=>(q.2.1,q.2.2.2)) (by fun_prop)]
 change YS (ZU G.Ye (fun e=>Yp (G.targets e))) (fun r=>(U2 (G.source r.1),U2 r.2))<=_
 rw [zfc G (fun x y=>(U2 x,U2 y)) hG hB]
 exact zex G U2 hn M hM hdom

end WeakPinned.Bounded

end OAI
end

section
namespace OAI

universe u1 u2 u3

section
open scoped BigOperators Topology
open Filter MeasureTheory
namespace WeakPinned.YT

def level (ω: YV) (r: xR): ℤ:= ⌊(-r-ω.1.1)/zn 2⌋

def label (ω: YV) (r: xR) (z: xC): ℤ × ℤ:=
 (zdR ((2:xR)^level ω r) (Qk (level ω r) ω.2.1) (Ym ω.1.1 ω.1.2 z).1,
  zdR ((2:xR)^level ω r) (Qk (level ω r) ω.2.2) (Ym ω.1.1 ω.1.2 z).2)

lemma regular_pair_ae (z w: xC):
  ∀ᵐ ω ∂ YA,
   (∃ m,Yz m ω.2 (Ym ω.1.1 ω.1.2 z) (Ym ω.1.1 ω.1.2 w))∧
   (∀ m,Yz m ω.2 (Ym ω.1.1 ω.1.2 z) (Ym ω.1.1 ω.1.2 w) →
    Yz (m+1) ω.2 (Ym ω.1.1 ω.1.2 z) (Ym ω.1.1 ω.1.2 w)):=by
 have hm (m: ℤ): jH {ω: YV | Yz m ω.2
   (Ym ω.1.1 ω.1.2 z) (Ym ω.1.1 ω.1.2 w)} :=
  W1 z2
   ((QU z).comp zY) ((QU w).comp zY) m
 have hs: jH {ω: YV |
   (∃ m,Yz m ω.2 (Ym ω.1.1 ω.1.2 z) (Ym ω.1.1 ω.1.2 w))∧
   (∀ m,Yz m ω.2 (Ym ω.1.1 ω.1.2 z) (Ym ω.1.1 ω.1.2 w) →
    Yz (m+1) ω.2 (Ym ω.1.1 ω.1.2 z) (Ym ω.1.1 ω.1.2 w))} :=by
  simp only [wg,qy,J3]
  refine (qT hm).inter (jp (fun m=> ?_))
  convert (hm m).compl.union (hm (m+1)) using 1
  ext ω
  exact imp_iff_not_or
 apply (zm.ae_prod_iff_ae_ae hs).mpr
 filter_upwards with p
 have hn: ∀ᵐ ω ∂ Yt,∀ m,Yz m ω (Ym p.1 p.2 z) (Ym p.1 p.2 w) →
   Yz (m+1) ω (Ym p.1 p.2 z) (Ym p.1 p.2 w):=by
  exact eventually_countable_forall.mpr (fun m=>zaR m _ _)
 filter_upwards [WS (Ym p.1 p.2 z) (Ym p.1 p.2 w),hn] with ω he hn
 obtain ⟨n,he⟩ :=he
 exact ⟨⟨(n:ℤ),he⟩,hn⟩

lemma label_eq_iff {ω: YV} {z w: xC} (hzw: z≠w)
    (he: ∃ m,Yz m ω.2 (Ym ω.1.1 ω.1.2 z) (Ym ω.1.1 ω.1.2 w))
    (hn: ∀ m,Yz m ω.2 (Ym ω.1.1 ω.1.2 z) (Ym ω.1.1 ω.1.2 w) →
      Yz (m+1) ω.2 (Ym ω.1.1 ω.1.2 z) (Ym ω.1.1 ω.1.2 w)) (r: xR):
    label ω r z=label ω r w ↔ r<=depth ω z w:=by
  rw [show label ω r z=label ω r w ↔ Yz (level ω r) ω.2
    (Ym ω.1.1 ω.1.2 z) (Ym ω.1.1 ω.1.2 w) by simp only [label,Wk,Yz]]
  rw [Qu (W3 _ _ hzw) he hn]
  unfold level depth YK
  rw [Int.le_floor,jE (Je (by norm_num: (1:xR)<2))]
  constructor<;>intro h<;>linarith


def side (ω: YV) (r m: xR): xR:=zB (m+ω.1.1)*(2:xR)^level ω r

lemma side_pos (ω: YV) (r m: xR): 0<side ω r m:=by unfold side; positivity

lemma log_side (ω: YV) (r m: xR):
  zn (side ω r m)=m+ω.1.1+(level ω r:xR)*zn 2:=by
 unfold side
 rw [JI (Jq _) (by positivity),qI,Wi]

lemma zfI (ω: YV) (r m: xR):
   zB (m-r)/2<side ω r m∧side ω r m<=zB (m-r):=by
 have hl:=wb ((-r-ω.1.1)/zn 2)
 have hu:=JD ((-r-ω.1.1)/zn 2)
 have hp: 0<zn 2:=Je (by norm_num)
 have hl' :=(jE hp).mp hl
 have hu' :=(Jl hp).mp hu
 change (level ω r:xR)*zn 2<= -r-ω.1.1 at hl'
 change -r-ω.1.1<((level ω r:xR)+1)*zn 2 at hu'
 constructor
 · rw [← JY (by norm_num: (0:xR)<2),← Wv]
   rw [← JY (side_pos ω r m),Real.exp_lt_exp,log_side]
   nlinarith
 · rw [← JY (side_pos ω r m),q1,log_side]
   linarith

lemma label_diameter {ω: YV} {r m: xR} {z w: xC}
  (h: label ω r z=label ω r w):
  ‖(zB m:xC)*z-(zB m:xC)*w‖ <2*side ω r m:=by
 have Yc:=zdy (by positivity: 0<(2:xR)^level ω r) (congrArg j0 h)
 have Yd:=zdy (by positivity: 0<(2:xR)^level ω r) (congrArg JC h)
 have hh:=(QA ω.1.1 ω.1.2 z w).1
 have hm:=wO (show zB (-ω.1.1)*‖z-w‖ <2*(2:xR)^level ω r by linarith)
  (Jf (m+ω.1.1))
 have he: zB (m+ω.1.1)*zB (-ω.1.1)=zB m:=by rw [← wd]; congr 1; ring
 rw [← mul_sub,norm_mul,qB,zF,abs_of_pos (Jf _)]
 unfold side
 rw [← mul_assoc,he] at hm
 nlinarith

end WeakPinned.YT

namespace WeakPinned.Zi
open NumberField Yn
variable {P: Type u1} {K: Type u2} [zk P] [zi P] [Field K] [zD K]
variable (Z: P → K) (hZ: zg Z) (v: zC K)

omit [zD K] in
include hZ in
lemma arch_label_ae: ∀ᵐ ω ∂ YT.YA,∀ r x y,
   (arch Z v ω).share r x y ↔ YT.label ω r (v.embedding (Z x))=YT.label ω r (v.embedding (Z y)):=by
 have hr: ∀ᵐ ω ∂ YT.YA,∀ x y,
    (∃ m,YT.Yz m ω.2 (YT.Ym ω.1.1 ω.1.2 (v.embedding (Z x))) (YT.Ym ω.1.1 ω.1.2 (v.embedding (Z y))))∧
    (∀ m,YT.Yz m ω.2 (YT.Ym ω.1.1 ω.1.2 (v.embedding (Z x))) (YT.Ym ω.1.1 ω.1.2 (v.embedding (Z y))) →
     YT.Yz (m+1) ω.2 (YT.Ym ω.1.1 ω.1.2 (v.embedding (Z x))) (YT.Ym ω.1.1 ω.1.2 (v.embedding (Z y)))):=by
   simp only [wU]
   exact fun x y=>YT.regular_pair_ae _ _
 filter_upwards [good_ae Z hZ v,hr] with ω hg hr
 intro r x y
 by_cases hxy: x=y
 · subst y; simp [Yi.share]
 · rw [Yi.share,or_iff_right hxy]
   change (r<=if good Z v ω∧x≠y then YT.depth ω (v.embedding (Z x)) (v.embedding (Z y)) else 0) ↔ _
   rw [if_pos ⟨hg,hxy⟩]
   exact (YT.label_eq_iff (Zq Z hZ v hxy) (hr x y).1 (hr x y).2 r).symm

end WeakPinned.Zi

end
open scoped BigOperators Topology
open Filter MeasureTheory
namespace WeakPinned.YT

lemma bin_gap {l: xR} (hl: 0<l) (s x y: xR):
  |(zdR l s x: xR)-(zdR l s y: xR)| < |x-y|/l+1:=by
 have hx:=wb ((x-s)/l)
 have hy:=JD ((y-s)/l)
 have hx' :=JD ((x-s)/l)
 have hy' :=wb ((y-s)/l)
 have hh: (x-s)/l-(y-s)/l=(x-y)/l:=by ring
 have hle:=zS (q4 (x-y)) hl.le
 have hge:=zS (neg_abs_le (x-y)) hl.le
 rw [neg_div] at hge
 unfold zdR
 apply abs_lt.mpr
 constructor<;>linarith

lemma zfz (ω: YV) (r m: xR) (z w: xC):
  zB (-ω.1.1)*‖z-w‖/(2:xR)^level ω r=
   ‖(zB m:xC)*z-(zB m:xC)*w‖/side ω r m:=by
 rw [← mul_sub,norm_mul,qB,zF,abs_of_pos (Jf _)]
 unfold side
 have he: zB (-ω.1.1)*zB (m+ω.1.1)=zB m:=by
  rw [← wd]; congr 1; ring
 field_simp
 nlinarith [congrArg (fun t: xR=> ‖z-w‖*t) he]

lemma label_gap (ω: YV) (r m: xR) (z w: xC):
   |((label ω r z).1:xR)-((label ω r w).1:xR)| <
    ‖(zB m:xC)*z-(zB m:xC)*w‖/side ω r m+1∧
   |((label ω r z).2:xR)-((label ω r w).2:xR)| <
    ‖(zB m:xC)*z-(zB m:xC)*w‖/side ω r m+1:=by
 have Yc: |(Ym ω.1.1 ω.1.2 z).1-(Ym ω.1.1 ω.1.2 w).1|<=
    zB (-ω.1.1)*‖z-w‖ :=by
   simpa only [← zdp ω.1.1 ω.1.2 (z-w),zcL,Ym,WG] using
    wL (QT ω.1.1 ω.1.2 z-QT ω.1.1 ω.1.2 w)
 have Yd: |(Ym ω.1.1 ω.1.2 z).2-(Ym ω.1.1 ω.1.2 w).2|<=
    zB (-ω.1.1)*‖z-w‖ :=by
   simpa only [← zdp ω.1.1 ω.1.2 (z-w),zcL,Ym,WH] using
    wM (QT ω.1.1 ω.1.2 z-QT ω.1.1 ω.1.2 w)
 have hp: 0<(2:xR)^level ω r:=by positivity
 constructor
 · exact (bin_gap hp _ _ _).trans_le (add_le_add
    ((zS Yc hp.le).trans_eq (zfz ω r m z w)) le_rfl)
 · exact (bin_gap hp _ _ _).trans_le (add_le_add
    ((zS Yd hp.le).trans_eq (zfz ω r m z w)) le_rfl)

lemma card_labels_bound {P: Type u3} [zi P] (A: zd P) (u: P → xC)
   (ω: YV) (r m: xR) (b: xC) (R L: xR) (M: ℕ)
   (hR: 0<=R) (hL: 0<L) (hside: L<=side ω r m)
   (hM: 2*R/L+1<=M)
   (hA: ∀ x∈A,‖(zB m:xC)*u x+b‖<=R):
   (A.image (fun x=>label ω r (u x))).card<=(2*M+1)^2:=by
 classical
 rcases A.eq_empty_or_nonempty with h | ⟨x₀,hx₀⟩
 · simp [h]
 let l0:=label ω r (u x₀)
 have hd (x: P) (hx: x∈A):
     ‖(zB m:xC)*u x-(zB m:xC)*u x₀‖<=2*R:=by
   rw [show (zB m:xC)*u x-(zB m:xC)*u x₀=
     ((zB m:xC)*u x+b)-((zB m:xC)*u x₀+b) by ring]
   exact (norm_sub_le _ _).trans (by linarith [hA x hx,hA x₀ hx₀])
 have hg (x: P) (hx: x∈A):
     |((label ω r (u x)).1:xR)-(l0.1:xR)|<=M∧
     |((label ω r (u x)).2:xR)-(l0.2:xR)|<=M:=by
   have hb: ‖(zB m:xC)*u x-(zB m:xC)*u x₀‖/side ω r m+1<=M:=by
     apply le_trans _ hM
     apply add_le_add _ le_rfl
     exact w9 (by positivity) (hd x hx) hL hside
   exact ⟨(label_gap ω r m _ _).1.le.trans hb,(label_gap ω r m _ _).2.le.trans hb⟩
 have hs: A.image (fun x=>label ω r (u x)) ⊆
     (zd.Icc (l0.1-(M:ℤ)) (l0.1+(M:ℤ))) ×ˢ
     (zd.Icc (l0.2-(M:ℤ)) (l0.2+(M:ℤ))):=by
   intro p hp
   obtain ⟨x,hx,rfl⟩ :=zL.mp hp
   have hh:=hg x hx
   rcases abs_le.mp hh.1 with ⟨ha,hb⟩
   rcases abs_le.mp hh.2 with ⟨hc,hd⟩
   simp only [jF,zd.mem_Icc]
   constructor
   · constructor
     · exact_mod_cast (show (l0.1:xR)-(M:xR)<=((label ω r (u x)).1:xR) by linarith)
     · exact_mod_cast (show ((label ω r (u x)).1:xR)<=(l0.1:xR)+(M:xR) by linarith)
   · constructor
     · exact_mod_cast (show (l0.2:xR)-(M:xR)<=((label ω r (u x)).2:xR) by linarith)
     · exact_mod_cast (show ((label ω r (u x)).2:xR)<=(l0.2:xR)+(M:xR) by linarith)
 calc
   _<=_:=z0 hs
   _=(2*M+1)^2:=by
     rw [zd.card_product,Int.card_Icc,Int.card_Icc]
     have he (z: ℤ): (z+(M:ℤ)+1-(z-(M:ℤ))).toNat=2*M+1:=by omega
     rw [he,he,pow_two]

end WeakPinned.YT

end OAI
end

section
namespace OAI

universe u1 u2 u3 u4 u5 u6 u7 u8 u9 u10

section
open scoped BigOperators Topology
open Filter MeasureTheory
namespace WeakPinned.Yn.Yi
variable {P: Type u1} [zk P] [zi P]
variable (d: Yi P)

lemma sum_by_cells (r: xR) (f: P → xR):
  (∑ C ∈ d.cells r,∑ x∈C,f x)=∑ x,f x:=by
 have hh (x: P): (∑ C ∈ d.cells r,if x∈C then f x else 0)=f x:=by
  rw [J6 (d.cell r x)]
  · simp [d.zeB]
  · intro C hC hne
    rw [if_neg]
    exact fun hx=>hne (d.WR hC hx)
  · simp
 calc
  _= ∑ C ∈ d.cells r,∑ x,if x∈C then f x else 0:=by simp
  _= ∑ x,∑ C ∈ d.cells r,if x∈C then f x else 0:=zA
  _=_:=by simp_rw [hh]

lemma zfd (r: xR) (p: P → xR) (v: zd P → xR):
  (∑ x,p x*v (d.cell r x))=∑ C∈d.cells r,v C*(∑ x∈C,p x):=by
 rw [← d.sum_by_cells r (fun x=>p x*v (d.cell r x))]
 apply ze rfl
 intro C hC
 rw [zl]
 apply ze rfl
 intro x hx
 rw [← d.WR hC hx]
 ring

end WeakPinned.Yn.Yi

namespace WeakPinned.Bounded
open Yn Yq
variable {P: Type u2} [zk P] [zi P]

omit [zi P] in
lemma zdl (p f g: P → xR) (hp: ∀ x,0<=p x) (h1: ∑ x,p x=1)
  (η: xR) (hfg: ∀ x,|f x-g x| <=η):
  |(∑ x,p x*f x)-(∑ x,p x*g x)| <=η:=by
 rw [← zy]
 calc
  _<=  ∑ x,|p x*f x-p x*g x| :=jc _ _
  _= ∑ x,p x*|f x-g x| :=by simp_rw [← mul_sub,abs_mul,zW (hp _)]
  _<=  ∑ x,p x*η:=zf (fun x _=>zc (hfg x) (hp x))
  _=η:=by rw [← zz,h1,one_mul]

lemma partition_test_bound (d: Yi P) (r: xR) (p a f: P → xR)
  (hp: ∀ x,0<=p x) (ha: ∀ x,0<=a x) (hp1: ∑ x,p x=1) (ha1: ∑ x,a x=1)
  (A: zd (zd P)) (hA: A⊆d.cells r) (v: zd P → xR) (η H: xR)
  (hf: ∀ x,|f x-v (d.cell r x)| <=η)
  (hv: ∀ C∈d.cells r,|v C| <=if C∈A then H else 0):
  |(∑ x,p x*f x)-(∑ x,a x*f x)|  <=
   2*η+H*(∑ C∈A,|(∑ x∈C,p x)-(∑ x∈C,a x)|):=by
 have hpa: |(∑ x,p x*v (d.cell r x))-(∑ x,a x*v (d.cell r x))| <=
   H*(∑ C∈A,|(∑ x∈C,p x)-(∑ x∈C,a x)|):=by
  rw [d.zfd,d.zfd,← zy]
  calc
   _<=  ∑ C∈d.cells r,|v C*(∑ x∈C,p x)-v C*(∑ x∈C,a x)| :=jc _ _
   _<=  ∑ C∈d.cells r,if C∈A then H*|(∑ x∈C,p x)-(∑ x∈C,a x)| else 0:=by
    apply zf
    intro C hC
    rw [← mul_sub,abs_mul]
    simpa only [ite_mul,zero_mul] using zs (hv C hC) (abs_nonneg _)
   _=_:=by rw [Jt,zd.inter_eq_right.mpr hA,zl]
 have Yc:=zdl p f (fun x=>v (d.cell r x)) hp hp1 η hf
 have Yd:=zdl a f (fun x=>v (d.cell r x)) ha ha1 η hf
 have hh:=abs_add_three ((∑ x,p x*f x)-(∑ x,p x*v (d.cell r x)))
  ((∑ x,p x*v (d.cell r x))-(∑ x,a x*v (d.cell r x)))
  ((∑ x,a x*v (d.cell r x))-(∑ x,a x*f x))
 rw [Js (∑ x,a x*v (d.cell r x))] at hh
 convert le_trans hh (by linarith: _<=2*η+H*(∑ C∈A,|(∑ x∈C,p x)-(∑ x∈C,a x)|)) using 1
 congr 1
 ring

lemma zfe (B C: zd P) (hB: B.Nonempty):
  Yb B Cᶜ=1-Yb B C:=by
 rw [← ZY,← ZY,← Zw B hB]
 have hh:=qg C (Yp B)
 linarith

variable {I: Type u3} [zk I]

def ZM (w: I → xR) (B: I → zd P) (C: zd P): xR:=
 ∑ i,w i*|Yb (B i) C-Yb zb C|

lemma meanCellDiscrep_compl (w: I → xR) (B: I → zd P) (hB: ∀ i,(B i).Nonempty)
  (hn: 0<za P) (C: zd P):
  ZM w B Cᶜ=ZM w B C:=by
 unfold ZM
 apply ze rfl
 intro i _
 rw [zfe _ _ (hB i),zfe _ _ (je.mpr (jb.mp hn)),
  sub_sub_sub_cancel_left,Js]

lemma meanCellDiscrep_small (w: I → xR) (B: I → zd P) (M: xR)
  (hw: ∀ i,0<=w i) (hW: ∑ i,w i<=1)
  (hdom: ∀ x,(∑ i,w i*Yp (B i) x)<=M*Yp zb x) (C: zd P):
  ZM w B C<=(M+1)*Yb zb C:=by
 have hmean:=zcY w B C M hdom
 calc
  _<=  ∑ i,w i*(Yb (B i) C+Yb zb C):=by
   apply zf
   intro i _
   exact zc (abs_sub_le_iff.mpr ⟨by linarith [Y0 (zb: zd P) C],by linarith [Y0 (B i) C]⟩) (hw i)
  _=(∑ i,w i*Yb (B i) C)+(∑ i,w i)*Yb zb C:=by simp [mul_add,zh,zz]
  _<=(M+1)*Yb zb C:=by nlinarith [zs hW (Y0 (zb: zd P) C)]

lemma meanCellDiscrep_young (w: I → xR) (B: I → zd P) (M T δ: xR)
   (hw: ∀ i,0<=w i) (hW: ∑ i,w i<=1) (hM: 0<=M) (hT: 0<=T) (hδ: 0<δ)
   (hdom: ∀ x,(∑ i,w i*Yp (B i) x)<=M*Yp zb x)
   (C: zd P):
   ZM w B C<=Yk w B T C/δ+δ+(M+1)*T/za P:=by
 by_cases hC: T<(C.card:xR)
 · have hy (t: xR): |t| <=t^2/δ+δ:=by
    have hh: |t| *δ<=t^2+δ*δ:=by nlinarith [sq_nonneg (|t| -δ),sq_abs t]
    calc
     |t| =(|t| *δ)/δ:=by field_simp
     _<=(t^2+δ*δ)/δ:=zS hh hδ.le
     _=_:=by field_simp
   have hh: ZM w B C<=Yk w B T C/δ+δ:=by
    rw [Yk,if_pos hC]
    calc
     _<=  ∑ i,w i*((Yb (B i) C-Yb zb C)^2/δ+δ):=
      zf (fun i _=>zc (hy _) (hw i))
     _=(∑ i,w i*(Yb (B i) C-Yb zb C)^2)/δ+(∑ i,w i)*δ:=by
      simp only [mul_add,← wA,zh,← jJ,← zz]
     _<=_:=by nlinarith [zs hW hδ.le]
   exact hh.trans (jn (by positivity))
 · have hh:=meanCellDiscrep_small w B M hw hW hdom C
   have hc: Yb (zb: zd P) C<=T/za P:=by
    simp only [Yb,z5,zN]
    exact zS (jR hC) (by positivity)
   have hv:=Zf w B T hw C
   have hm:=zc hc (show 0<=M+1 by linarith)
   rw [← wA] at hm
   linarith [div_nonneg hv hδ.le]

end WeakPinned.Bounded

end
section
open scoped BigOperators Topology
open Filter MeasureTheory
namespace WeakPinned.Yn.Yi
variable {P: Type u4} [zk P] [zi P]
variable (d: Yi P)

def Qo (C: zd P): zd P:=if za P<2*C.card then Cᶜ else C

lemma sum_transformCell (r: xR) (f: zd P → xR):
  (∑ C∈d.cells r,f (Qo C))=d.Z8 f r:=by
 classical
 simp only [Z8,transformed,wD,wE,wF,
  jk,Qo]
 simp_rw [apply_ite f]
 rw [zd.sum_ite]
 change (∑ C∈(d.cells r).filter (fun C=>za P<2*C.card),f Cᶜ)+
  (∑ C∈(d.cells r).filter (fun C=> ¬za P<2*C.card),f C)=
  (∑ C∈(d.cells r).filter (fun C=> ¬za P<2*C.card),f C)+
  (∑ C∈(d.cells r).filter (fun C=>za P<2*C.card),f Cᶜ)
 ring

end WeakPinned.Yn.Yi

namespace WeakPinned.Bounded
open Yn Yq
variable {P: Type u5} {I: Type u6} [zk P] [zi P] [zk I]

lemma meanCellDiscrep_transform (w: I → xR) (B: I → zd P) (hB: ∀ i,(B i).Nonempty)
   (hn: 0<za P) (C: zd P):
   ZM w B (Yi.Qo C)=ZM w B C:=by
 unfold Yi.Qo
 split_ifs
 · exact meanCellDiscrep_compl w B hB hn C
 · rfl

lemma active_meanDiscrep_bound (d: Yi P) (r: xR) (A: zd (zd P))
  (N M T δ: xR) (w: I → xR) (B: I → zd P)
  (hn: 0<za P) (hA: A⊆d.cells r) (hN: (A.card:xR)<=N)
  (hw: ∀ i,0<=w i) (hW: ∑ i,w i<=1) (hB: ∀ i,(B i).Nonempty)
  (hM: 0<=M) (hT: 0<=T) (hδ: 0<δ)
  (hdom: ∀ x,(∑ i,w i*Yp (B i) x)<=M*Yp zb x):
  (∑ C∈A,ZM w B C)<=
   d.Z8 (Yk w B T) r/δ+N*(δ+(M+1)*T/za P):=by
 have hv (C): 0<=Yk w B T C:=Zf w B T hw C
 calc
  _= ∑ C∈A,ZM w B (Yi.Qo C):=by
   simp_rw [meanCellDiscrep_transform w B hB hn]
  _<= ∑ C∈A,(Yk w B T (Yi.Qo C)/δ+(δ+(M+1)*T/za P)):=by
   apply zf
   intro C _
   simpa only [add_assoc] using meanCellDiscrep_young w B M T δ hw hW hM hT hδ hdom (Yi.Qo C)
  _=(∑ C∈A,Yk w B T (Yi.Qo C))/δ+
     (A.card:xR)*(δ+(M+1)*T/za P):=by
   simp [zh,jJ]
   ring
  _<=(∑ C∈d.cells r,Yk w B T (Yi.Qo C))/δ+
     N*(δ+(M+1)*T/za P):=by
   apply add_le_add
   · exact zS (jg hA (fun C _ _=>hv _)) hδ.le
   · apply zs hN
     positivity
  _=_:=by rw [d.sum_transformCell]

def YZ (w: I → xR) (B: I → zd P) (f: P → xR): xR:=
 ∑ i,w i*|(∑ x,Yp (B i) x*f x)-(∑ x,Yp zb x*f x)|

lemma testDiscrep_nonneg (w: I → xR) (B: I → zd P) (f: P → xR) (hw: ∀ i,0<=w i):
 0<=YZ w B f:=zq (fun i _=>mul_nonneg (hw i) (abs_nonneg _))

lemma family_partition_test_bound (d: Yi P) (r: xR) (A: zd (zd P))
  (N M T δ η H: xR) (w: I → xR) (B: I → zd P)
  (hn: 0<za P) (hA: A⊆d.cells r) (hN: (A.card:xR)<=N)
  (hw: ∀ i,0<=w i) (hW: ∑ i,w i<=1) (hB: ∀ i,(B i).Nonempty)
  (hM: 0<=M) (hT: 0<=T) (hδ: 0<δ) (hη: 0<=η) (hH: 0<=H)
  (hdom: ∀ x,(∑ i,w i*Yp (B i) x)<=M*Yp zb x)
  (f: P → xR) (v: zd P → xR)
  (hf: ∀ x,|f x-v (d.cell r x)| <=η)
  (hv: ∀ C∈d.cells r,|v C| <=if C∈A then H else 0):
  YZ w B f<=2*η+H*(d.Z8 (Yk w B T) r/δ+
   N*(δ+(M+1)*T/za P)):=by
 have hp (S: zd P) (x: P): 0<=Yp S x:=by unfold Yp; split_ifs<;>positivity
 have hh (i: I):=partition_test_bound d r (Yp (B i)) (Yp zb) f
  (hp _) (hp _) (Zw _ (hB i))
  (Zw _ (je.mpr (jb.mp hn))) A hA v η H hf hv
 simp only [ZY] at hh
 have hmean:=active_meanDiscrep_bound d r A N M T δ w B hn hA hN hw hW hB hM hT hδ hdom
 calc
  _<= ∑ i,w i*(2*η+H*(∑ C∈A,|Yb (B i) C-Yb zb C|)):=
   zf (fun i _=>zc (hh i) (hw i))
  _=(∑ i,w i)*(2*η)+H*(∑ C∈A,ZM w B C):=by
   simp only [mul_add,zh,← zz]
   congr 1
   simp only [ZM,zl]
   rw [zA]
   apply ze rfl
   intro C _
   apply ze rfl
   intro i _
   ring
  _<=_:=add_le_add (by simpa only [one_mul] using zs hW (show 0<=2*η by positivity))
   (zc hmean hH)

end WeakPinned.Bounded

end
section
open scoped BigOperators Topology
open Filter MeasureTheory
namespace WeakPinned.Bounded
open Yn
variable {P: Type u7} [zk P] [zi P]

lemma grid_test_data (d: Yi P) (u: P → xC) (ω: YT.YV) (r m: xR) (b: xC)
   (hn: 0<za P)
   (hshare: ∀ x y,d.share r x y ↔ YT.label ω r (u x)=YT.label ω r (u y))
   (R L η H ε: xR) (M: ℕ) (hR: 0<=R) (hL: 0<L)
   (hside: L<=YT.side ω r m) (hupper: YT.side ω r m<=ε)
   (hM: 2*R/L+1<=M)
   (f: xC → xR) (hbound: ∀ z,|f z|<=H)
   (hcont: ∀ z w,‖z-w‖<2*ε → |f z-f w|<=η)
   (hout: ∀ z,R<‖z‖ → |f z|<=η):
   ∃ A: zd (zd P),∃ v: zd P → xR,
     A⊆d.cells r∧A.card<=(2*M+1)^2∧
     (∀ x,|f ((zB m:xC)*u x+b)-v (d.cell r x)|<=η)∧
     (∀ C∈d.cells r,|v C|<=if C∈A then H else 0):=by
 classical
 let: Nonempty P:=jb.mp hn
 let D: zd P:=zb.filter (fun x=> ‖(zB m:xC)*u x+b‖<=R)
 let A:=D.image (d.cell r)
 let rep (C: zd P): P:=if h: C∈A then (zL.mp h).choose else Classical.arbitrary P
 have hr (C: zd P) (hC: C∈A): rep C∈D∧d.cell r (rep C)=C:=by
   simpa only [rep,dif_pos hC] using (zL.mp hC).choose_spec
 have hAc: A⊆d.cells r:=zd.image_subset_image (wZ _ _)
 have hcount: A.card<=(2*M+1)^2:=by
   apply le_trans (zd.card_le_card_of_injOn (fun C=>YT.label ω r (u (rep C)))
     (t:=D.image (fun x=>YT.label ω r (u x))) ?_ ?_)
   · apply YT.card_labels_bound D u ω r m b R L M hR hL hside hM
     intro x hx
     exact (zp.mp hx).2
   · intro C hC
     exact zL.mpr ⟨rep C,(hr C hC).1,rfl⟩
   · intro C hC E hE he
     rw [← (hr C hC).2,← (hr E hE).2]
     exact d.zad ((hshare _ _).mpr he)
 let v (C: zd P):=if C∈A then f ((zB m:xC)*u (rep C)+b) else 0
 refine ⟨A,v,hAc,hcount,?_,?_⟩
 · intro x
   by_cases hx: d.cell r x∈A
   · simp only [v,if_pos hx]
     apply hcont
     have he: d.share r x (rep (d.cell r x)):=by
      rw [← d.mem_cell]
      have hmem:=d.self_mem_cell r (rep (d.cell r x))
      rwa [(hr _ hx).2] at hmem
     have hd:=YT.label_diameter (m:=m) ((hshare _ _).mp he)
     have heq: ((zB m:xC)*u x+b)-((zB m:xC)*u (rep (d.cell r x))+b)=
       (zB m:xC)*u x-(zB m:xC)*u (rep (d.cell r x)):=by ring
     rw [heq]
     exact hd.trans_le (by linarith)
   · simp only [v,if_neg hx,sub_zero]
     apply hout
     by_contra hh
     have hxD: x∈D:=zp.mpr ⟨zJ x,jR hh⟩
     exact hx (zL.mpr ⟨x,hxD,rfl⟩)
 · intro C _
   by_cases hC: C∈A
   · simpa only [v,if_pos hC] using hbound ((zB m:xC)*u (rep C)+b)
   · simp only [v,if_neg hC,abs_zero,le_refl]

end WeakPinned.Bounded

end
section
open scoped BigOperators Topology
open Filter MeasureTheory
namespace WeakPinned.Bounded

lemma le_unit_integral (g: xR → xR) (hg: zx g) (hg0: ∀ r,0<=g r)
  (t D a b: xR) (hb: 0<=b) (h: ∀ r∈JP t (t+1),D<=a+b*g r):
  D<=a+b*(∫ r,g r):=by
 have hi (c: xR): IntegrableOn (fun _: xR=>c) (JP t (t+1)):=
  jY isCompact_Icc.measure_lt_top.ne
 have hv: (volume (JP t (t+1))).toReal=1:=by simp [qZ]
 have hc (c: xR): (∫ r in JP t (t+1),c)=c:=by
  rw [jT]
  simp only [zm.real,zm.restrict_apply_univ,hv,one_smul]
 have hh:=setIntegral_mono_on (hi D) ((hi a).add (hg.integrableOn.const_mul b)) J4 h
 simp only [jB] at hh
 rw [integral_add (hi a) (hg.integrableOn.const_mul b),hc D,hc a,zI] at hh
 exact hh.trans (add_le_add le_rfl (zc
  (setIntegral_le_integral hg (ae_of_all _ hg0)) hb))

end WeakPinned.Bounded

namespace WeakPinned.YT
lemma side_unit_bounds (ω: YV) (m ε r: xR) (hε: 0<ε)
   (hr: r∈JP (m-zn ε) (m-zn ε+1)):
   ε/(2*zB 1)<=side ω r m∧side ω r m<=ε:=by
 have he: zB (zn ε-1)/2=ε/(2*zB 1):=by
   rw [Wv,JY hε]
   ring
 constructor
 · rw [← he]
   exact (zS (q1.mpr (by linarith [hr.2])) (by norm_num)).trans
    (zfI ω r m).1.le
 · exact (zfI ω r m).2.trans (by rw [← JY hε]; exact q1.mpr (by linarith [hr.1]))
end WeakPinned.YT

end
open scoped BigOperators Topology
open Filter MeasureTheory
namespace WeakPinned.Bounded
open Yn Yq Zi NumberField
variable {P: Type u8} {I: Type u9} [zk P] [zi P] [zk I]

lemma grid_test_integrated (d: Yi P) (u: P → xC) (ω: YT.YV) (m: xR) (b: xC)
   (hn: 2<=za P)
   (hshare: ∀ r x y,d.share r x y ↔ YT.label ω r (u x)=YT.label ω r (u y))
   (R ε η H M T δ: xR) (N: ℕ) (hR: 0<=R) (hε: 0<ε)
   (hN: 2*R/(ε/(2*zB 1))+1<=N)
   (hη: 0<=η) (hH: 0<=H) (hM: 0<=M) (hT: 1<=T) (hδ: 0<δ)
   (w: I → xR) (B: I → zd P)
   (hw: ∀ i,0<=w i) (hW: ∑ i,w i<=1) (hB: ∀ i,2<=(B i).card)
   (hdom: ∀ x,(∑ i,w i*Yp (B i) x)<=M*Yp zb x)
   (f: xC → xR) (hbound: ∀ z,|f z|<=H)
   (hcont: ∀ z z',‖z-z'‖<2*ε → |f z-f z'|<=η)
   (hout: ∀ z,R<‖z‖ → |f z|<=η):
   YZ w B (fun x=>f ((zB m:xC)*u x+b))<=
    2*η+H*(Ya d.mass (Yk w B T)/δ+
     ((2*N+1)^2:ℕ)*(δ+(M+1)*T/za P)):=by
 have hq (C): 0<=Yk w B T C:=Zf w B T hw C
 have hi:=d.zac hn _ (zaz w B T hT hB)
 have hsum (r): 0<=d.Z8 (Yk w B T) r:=by
   rw [d.za2]
   exact zq (fun C _=>mul_nonneg (d.zdq r C) (hq C))
 let a:=2*η+H*((((2*N+1)^2:ℕ):xR)*(δ+(M+1)*T/za P))
 have hh:=le_unit_integral _ hi hsum (m-zn ε)
   (YZ w B (fun x=>f ((zB m:xC)*u x+b))) a (H/δ) (by positivity) ?_
 · rw [d.Qv hn _ (zaz w B T hT hB)] at hh
   convert hh using 1; simp only [a,Ya]; ring
 · intro r hr
   have hs:=YT.side_unit_bounds ω m ε r hε hr
   obtain ⟨A,v,hA,hAc,hf,hv⟩ :=grid_test_data d u ω r m b (by omega) (hshare r)
    R (ε/(2*zB 1)) η H ε N hR (by positivity) hs.1 hs.2 hN f hbound hcont hout
   have h:=family_partition_test_bound d r A (((2*N+1)^2:ℕ):xR) M T δ η H w B
    (by omega) hA (by exact_mod_cast hAc) hw hW
    (fun i=>z9.mp (by have:=hB i; omega)) hM (by linarith) hδ hη hH hdom _ v hf hv
   convert h using 1; simp only [a]; ring

variable {K: Type u10} [Field K] [zD K]

omit [zD K] in
lemma arch_test_bound (Z1 Z2: P → K) (Yc: zg Z1) (Yd: zg Z2)
  (v: zC K) (m: xR) (b: xC) (hn: 2<=za P)
  (R ε η H M T δ: xR) (N: ℕ) (hR: 0<=R) (hε: 0<ε)
  (hN: 2*R/(ε/(2*zB 1))+1<=N)
  (hη: 0<=η) (hH: 0<=H) (hM: 0<=M) (hT: 1<=T) (hδ: 0<δ)
  (w: I → xR) (B: I → zd P)
  (hw: ∀ i,0<=w i) (hW: ∑ i,w i<=1) (hB: ∀ i,2<=(B i).card)
  (hdom: ∀ x,(∑ i,w i*Yp (B i) x)<=M*Yp zb x)
  (f: xC → xR) (hbound: ∀ z,|f z|<=H)
  (hcont: ∀ z z',‖z-z'‖<2*ε → |f z-f z'|<=η)
  (hout: ∀ z,R<‖z‖ → |f z|<=η):
  YZ w B (fun x=>f ((zB m:xC)*v.embedding (Z1 x)+b))<=
   2*η+H*(ZR Z1 Z2 (Zd (Yk w B T)) v/δ+
    ((2*N+1)^2:ℕ)*(δ+(M+1)*T/za P)):=by
 let D:=YZ w B (fun x=>f ((zB m:xC)*v.embedding (Z1 x)+b))
 let a:=2*η+H*((((2*N+1)^2:ℕ):xR)*(δ+(M+1)*T/za P))
 let q:=Yk w B T
 have hq (C): 0<=q C:=Zf w B T hw C
 have hi:=ZZ Z1 Z2 Yc Yd hn q v
 have hh: ∀ᵐ ω ∂ YT.YA,D<=a+(H/δ)*Zd q (arch Z1 v ω) (arch Z2 v ω):=by
  filter_upwards [arch_label_ae Z1 Yc v] with ω hω
  have hh:=grid_test_integrated (arch Z1 v ω) (fun x=>v.embedding (Z1 x)) ω m b hn hω
   R ε η H M T δ N hR hε hN hη hH hM hT hδ w B hw hW hB hdom f hbound hcont hout
  have hmass: Ya (arch Z1 v ω).mass q<=Zd q (arch Z1 v ω) (arch Z2 v ω):=by
   apply jn
   exact zq (fun C _=>mul_nonneg ((arch Z2 v ω).Y8 C) (hq C))
  have he: 2*η+H*(Ya (arch Z1 v ω).mass q/δ+
    ((2*N+1)^2:ℕ)*(δ+(M+1)*T/za P))=a+(H/δ)*Ya (arch Z1 v ω).mass q:=by
   simp only [a]; ring
  rw [show Yk w B T=q from rfl,he] at hh
  exact hh.trans (add_le_add le_rfl (zc hmass (by positivity)))
 have hh' :=integral_mono_ae (zM D) ((zM a).add (hi.const_mul (H/δ))) hh
 simp only [jB] at hh'
 rw [integral_add (zM a) (hi.const_mul (H/δ)),zI] at hh'
 simp only [jT,probReal_univ,one_smul] at hh'
 calc
  _<=a+(H/δ)*ZR Z1 Z2 (Zd q) v:=hh'
  _=_:=by dsimp only [a,q]; ring

end WeakPinned.Bounded

end OAI
end

section
namespace OAI

universe u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11

section
open scoped BigOperators Topology ZeroAtInfty
open Filter MeasureTheory
namespace WeakPinned.Bounded

lemma test_bound_rate (D V A: ℕ → xR) (H M: xR)
   (hD: ∀ n,0<=D n) (hH: 0<=H)
   (hV: zv V zG (𝓝 0)) (hA: zv A zG (𝓝 0))
   (h: ∀ η,0<η → ∃ N: xR,0<=N∧ ∀ δ,0<δ →
    ∀ n,D n<=2*η+H*(V n/δ+N*(δ+(M+1)*A n))):
   zv D zG (𝓝 0):=by
 apply Wj.mpr
 constructor
 · intro a ha
   exact zH (fun n=>ha.trans_le (hD n))
 · intro b hb
   obtain ⟨N,hN,h⟩ :=h (b/8) (by positivity)
   let δ:=b/(4*(H*N+1))
   have hδ: 0<δ:=by dsimp [δ]; positivity
   have he: (H*N+1)*δ=b/4:=by dsimp [δ]; field_simp
   have hNd: H*N*δ<=b/4:=by nlinarith
   have hlt: 2*(b/8)+H*(0/δ+N*(δ+(M+1)*0))<b:=by simp only [zero_div,mul_zero,add_zero]; nlinarith
   have ht:=(zX.add ((hV.div_const δ).add
    ((zX.add (hA.const_mul (M+1))).const_mul N) |>.const_mul H)).eventually
    (jW hlt)
   exact ht.mono (fun n hn=>(h δ hδ n).trans_lt hn)

lemma zeroAtInfty_tail (f: C₀(xC,xR)) (η: xR) (hη: 0<η):
  ∃ R: xR,0<=R∧ ∀ z,R<‖z‖ → |f z|<=η:=by
 have hf:=(Metric.tendsto_nhds.mp (zero_at_infty f) η hη)
 obtain ⟨K,hK,hsub⟩ :=mem_cocompact.mp hf
 obtain ⟨R,hR⟩ :=hK.isBounded.subset_closedBall (0:xC)
 refine ⟨max R 0,j2 _ _,?_⟩
 intro z hz
 have hzK: z∉K:=by
  intro hzK
  have hh:=Metric.mem_closedBall.mp (hR hzK)
  simp only [dist_zero_right] at hh
  exact (not_le_of_gt (lt_of_le_of_lt (Jn _ _) hz)) hh
 simpa only [J1,sub_zero] using (show dist (f z) 0<η from hsub hzK).le

lemma zeroAtInfty_modulus (f: C₀(xC,xR)) (η: xR) (hη: 0<η):
  ∃ ε: xR,0<ε∧ ∀ z w,‖z-w‖<2*ε → |f z-f w|<=η:=by
 obtain ⟨δ,hδ,hd⟩ :=Metric.uniformContinuous_iff.mp (ZeroAtInftyContinuousMap.uniformContinuous f) η hη
 refine ⟨δ/2,by positivity,?_⟩
 intro z w hzw
 have hh:=hd (show dist z w<δ by rw [dist_eq_norm]; linarith)
 exact (by simpa only [J1] using hh.le)

def zfX (f: C(Sphere,xR)): C₀(xC,xR) where
 toFun:=fun z=>f (z:Sphere)-f Jd
 continuous_toFun:=(f.continuous.comp wu).sub qO
 zero_at_infty' :=by
  have hco: zv ((↑): xC → Sphere) (cocompact xC) (𝓝 Jd):=
   OnePoint.tendsto_coe_infty.mono_left cocompact_le_coclosedCompact
  simpa using ((f.continuous.tendsto Jd).comp hco).sub_const (f Jd)

lemma sphereTest_bound (f: C(Sphere,xR)) (z: xC): |zfX f z|<=2*‖f‖ :=by
 have Yc:=f.norm_coe_le_norm (z:Sphere)
 have Yd:=f.norm_coe_le_norm Jd
 change |f (z:Sphere)-f Jd|<=2*‖f‖
 simpa only [zF,two_mul] using
  (norm_sub_le (f (z:Sphere)) (f Jd)).trans (add_le_add Yc Yd)

end WeakPinned.Bounded

end
section
open scoped BigOperators Topology ZeroAtInfty
open Filter MeasureTheory
namespace WeakPinned.Bounded
open Yn Yq Zi NumberField
variable {P: Type u1} {I: Type u2} [zk P] [zi P] [zk I]

lemma testDiscrep_sub_const (w: I → xR) (B: I → zd P) (f: P → xR) (c: xR)
  (hn: 0<za P) (hB: ∀ i,(B i).Nonempty):
  YZ w B (fun x=>f x-c)=YZ w B f:=by
 have hh (S: zd P) (hS: S.Nonempty):
   (∑ x,Yp S x*(f x-c))=(∑ x,Yp S x*f x)-c:=by
  simp_rw [mul_sub]
  rw [zy,← zz,Zw S hS,one_mul]
 unfold YZ
 simp_rw [hh _ (hB _),hh zb (je.mpr (jb.mp hn))]
 simp only [qi]

variable {V: ℕ → Type u3} {J: ℕ → Type u4} {K: ℕ → Type u5}
 [∀ n,zk (V n)] [∀ n,zi (V n)] [∀ n,zk (J n)]
 [∀ n,Field (K n)] [∀ n,zD (K n)]

omit [∀ (n : ℕ), zD (K n)] in
lemma C0_arch_test_rate (Z1 Z2: ∀ n,V n → K n)
  (Yc: ∀ n,zg (Z1 n)) (Yd: ∀ n,zg (Z2 n))
  (v: ∀ n,zC (K n)) (m: ℕ → xR) (b: ℕ → xC)
  (w: ∀ n,J n → xR) (B: ∀ n,J n → zd (V n)) (T: ℕ → xR) (M H: xR)
  (hn: ∀ n,2<=za (V n)) (hT: ∀ n,1<=T n) (hM: 0<=M) (hH: 0<=H)
  (hw: ∀ n i,0<=w n i) (hW: ∀ n,∑ i,w n i<=1) (hB: ∀ n i,2<=(B n i).card)
  (hdom: ∀ n x,(∑ i,w n i*Yp (B n i) x)<=M*Yp zb x)
  (hvar: zv (fun n=>ZR (Z1 n) (Z2 n) (Zd (Yk (w n) (B n) (T n))) (v n)) zG (𝓝 0))
  (hsmall: zv (fun n=>T n/za (V n)) zG (𝓝 0))
  (f: C₀(xC,xR)) (hbound: ∀ z,|f z|<=H):
  zv (fun n=>YZ (w n) (B n)
   (fun x=>f ((zB (m n):xC)*(v n).embedding (Z1 n x)+b n))) zG (𝓝 0):=by
 apply test_bound_rate _ _ _ H M (fun n=>testDiscrep_nonneg _ _ _ (hw n)) hH hvar hsmall
 intro η hη
 obtain ⟨R,hR,hout⟩ :=zeroAtInfty_tail f η hη
 obtain ⟨ε,hε,hcont⟩ :=zeroAtInfty_modulus f η hη
 obtain ⟨N,hN⟩ :=exists_nat_ge (2*R/(ε/(2*zB 1))+1)
 refine ⟨((2*N+1)^2:ℕ),by positivity,?_⟩
 intro δ hδ n
 have hh:=arch_test_bound (Z1 n) (Z2 n) (Yc n) (Yd n) (v n) (m n) (b n) (hn n)
  R ε η H M (T n) δ N hR hε hN hη.le hH hM (hT n) hδ
  (w n) (B n) (hw n) (hW n) (hB n) (hdom n) f hbound hcont hout
 convert hh using 1
 ring

omit [∀ (n : ℕ), zD (K n)] in
lemma zaO (Z1 Z2: ∀ n,V n → K n)
  (Yc: ∀ n,zg (Z1 n)) (Yd: ∀ n,zg (Z2 n))
  (v: ∀ n,zC (K n)) (m: ℕ → xR) (b: ℕ → xC)
  (w: ∀ n,J n → xR) (B: ∀ n,J n → zd (V n)) (T: ℕ → xR) (M: xR)
  (hn: ∀ n,2<=za (V n)) (hT: ∀ n,1<=T n) (hM: 0<=M)
  (hw: ∀ n i,0<=w n i) (hW: ∀ n,∑ i,w n i<=1) (hB: ∀ n i,2<=(B n i).card)
  (hdom: ∀ n x,(∑ i,w n i*Yp (B n i) x)<=M*Yp zb x)
  (hvar: zv (fun n=>ZR (Z1 n) (Z2 n) (Zd (Yk (w n) (B n) (T n))) (v n)) zG (𝓝 0))
  (hsmall: zv (fun n=>T n/za (V n)) zG (𝓝 0))
  (f: C(Sphere,xR)):
  zv (fun n=>YZ (w n) (B n)
   (fun x=>f (((zB (m n):xC)*(v n).embedding (Z1 n x)+b n):Sphere))) zG (𝓝 0):=by
 have ht:=C0_arch_test_rate Z1 Z2 Yc Yd v m b w B T M (2*‖f‖) hn hT hM (by positivity)
  hw hW hB hdom hvar hsmall (zfX f) (sphereTest_bound f)
 convert ht using 1
 funext n
 symm
 apply testDiscrep_sub_const _ _ _ _ (by have:=hn n; omega)
 intro i
 exact z9.mp (by have:=hB n i; omega)

end WeakPinned.Bounded

end
section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace WeakPinned.Bounded
open Yq
variable {V: Type u6} {I: Type u7} [zk V] [zi V] [zk I]
variable (G: Core.YF V I)

omit [zk I] in
lemma incoming_discrep_bound (T H: xR) (hT: 0<T) (hn: 2<=za V)
   (f: V → xR) (hf: ∀ x,|f x|<=H):
   (∑ y,G.Yu y*|(∑ x,G.YQ y x*f x)-∑ x,Yp zb x*f x|)<=
    YZ (G.Yw T) (G.Yy T) f+2*H*G.ZA T:=by
 have hA: |∑ x,Yp (zb: zd V) x*f x|<=H:=
   zbz _ _ _ (Core.YF.zaD _) (Zw _
    (je.mpr (jb.mp (by omega)))) hf
 unfold YZ Core.YF.ZA
 rw [zl,← zh]
 apply zf
 intro y _
 by_cases hy: T<=((G.Z2 y).card:xR)
 · have hne: (G.Z2 y).Nonempty:=z9.mp (by exact_mod_cast hT.trans_le hy)
   simp only [Core.YF.Yw,Core.YF.Yy,Core.YF.YQ,
    if_pos hy,if_pos hne,not_lt_of_ge hy,ite_false,mul_zero,add_zero]
   exact le_rfl
 · have hbound: |(∑ x,G.YQ y x*f x)-∑ x,Yp zb x*f x|<=2*H:=by
    have hh:=zbz _ _ _ (G.Q8 y) (G.zaN hn y) hf
    exact (abs_sub _ _).trans (by linarith)
   simp only [Core.YF.Yw,if_neg hy,jo hy,ite_true,zero_mul,zero_add]
   nlinarith [zc hbound (G.Z0 y)]

lemma incoming_test_bound (T H C: xR) (hT: 0<T) (hn: 2<=za V)
  (f g: V → xR) (hf: ∀ x,|f x|<=H) (hg: ∀ y,|g y|<=C):
  |(∑ e,G.Ye e*∑ y,Yp (G.targets e) y*(f (G.source e)*g y))-
   (∑ x,Yp zb x*f x)*(∑ y,G.Yu y*g y)|<=
   C*(YZ (G.Yw T) (G.Yy T) f+2*H*G.ZA T):=by
 have hC: 0<=C:=(abs_nonneg (g (Classical.choice (jb.mp (by omega))))).trans (hg _)
 rw [← G.zed (fun x y=>f x*g y)]
 have he: (∑ y,G.Yu y*∑ x,G.YQ y x*(f x*g y))-
   (∑ x,Yp zb x*f x)*(∑ y,G.Yu y*g y)=
   ∑ y,G.Yu y*((∑ x,G.YQ y x*f x)-∑ x,Yp zb x*f x)*g y:=by
  simp only [zl,zz,← zy]
  apply ze rfl
  intro y _
  apply ze rfl
  intro x _
  ring
 rw [he]
 calc
  _<= ∑ y,|G.Yu y*((∑ x,G.YQ y x*f x)-∑ x,Yp zb x*f x)*g y| :=
   jc _ _
  _<=C*(∑ y,G.Yu y*|(∑ x,G.YQ y x*f x)-∑ x,Yp zb x*f x|):=by
   rw [zl]
   apply zf
   intro y _
   rw [abs_mul,abs_mul,zW (G.Z0 y)]
   nlinarith [zc (hg y) (mul_nonneg (G.Z0 y) (abs_nonneg ((∑ x,G.YQ y x*f x)-∑ x,Yp zb x*f x)))]
  _<=_:=zc (incoming_discrep_bound G T H hT hn f hf) hC

end WeakPinned.Bounded

end
section
open MeasureTheory Filter
open scoped BigOperators Topology BoundedContinuousFunction
namespace WeakPinned.Bounded
open Yq
local instance: zu Sphere:=borel Sphere
local instance: jt Sphere:=⟨rfl⟩
local instance: zZ (Qz Sphere):=inferInstance
local instance: zZ ((Sphere × Sphere) × (Sphere × Sphere)):=inferInstance
local instance: zZ (Expanded Sphere):=qs
variable {V: Type u8} {I: Type u9} [zk V] [zi V] [zk I]
variable (G: Core.YF V I)

omit G [zk I] in
lemma zbw (U: V → Sphere) (f: Sphere → xR):
  (∫ z,f z ∂  Zt U)=∑ x,Yp zb x*f (U x):=by
 rw [Zt,QL _ _ (fun _=>inv_nonneg.mpr (z8 _))]
 simp only [Yp,zJ,ite_true,zN,one_div]

lemma Q9 (U1 U2: V → Sphere) (hG: 0<G.Yr)
  (hB: ∀ e,(G.targets e).Nonempty) (f: Qz Sphere → xR):
  (∫ q,f q ∂ (YX G U1 U2 hG hB:zm (Qz Sphere)))=
   ∑ e,G.Ye e*∑ y,Yp (G.targets e) y*f (zbV G.source U1 U2 (e,y)):=by
 change (∫ q,f q ∂ YS _ _)=_
 rw [QL _ _ (zb5 G)]
 simp only [ZU,z6,mul_assoc,← zl]

lemma integral_expandedProbability (U1 U2: V → Sphere) (hG: 0<G.Yr)
  (hB: ∀ e,(G.targets e).Nonempty) (f: Expanded Sphere → xR):
  (∫ r,f r ∂ (Y3 G U1 U2 hG hB:zm (Expanded Sphere)))=
   ∑ r,ZF G.Ye (fun e=>Yp (G.targets e)) r*f (zat G.source U1 U2 r):=by
 change (∫ r,f r ∂ YS (ZF G.Ye (fun e=>Yp (G.targets e))) (zat G.source U1 U2))=_
 exact QL _ _ (zbt G) f

lemma expanded_test_bound (U1 U2: V → Sphere) (hG: 0<G.Yr)
  (hB: ∀ e,(G.targets e).Nonempty) (hn: 2<=za V)
  (π: Sphere × Sphere → Sphere) (f: Qz Sphere → xR) (g h: Sphere → xR) (C H1 H2: xR)
  (hC: 0<=C) (hf: ∀ q,|f q|<=C) (hg: ∀ z,|g z|<=H1) (hh: ∀ z,|h z|<=H2):
  |(∫ r,f r.1*g (π r.2.1)*h (π r.2.2) ∂ (Y3 G U1 U2 hG hB:zm (Expanded Sphere)))-
   (∫ q,f q ∂ (YX G U1 U2 hG hB:zm (Qz Sphere)))*
    (∫ z,g z ∂ Zt (fun x=>π (U1 x,U2 x)))*(∫ z,h z ∂ Zt (fun x=>π (U1 x,U2 x)))|<=
   C*(H2*YZ G.Ye G.targets (fun x=>g (π (U1 x,U2 x)))+
    H1*YZ G.Ye G.targets (fun x=>h (π (U1 x,U2 x)))):=by
 rw [integral_expandedProbability,Q9,zbw,zbw]
 have hA: |∑ x,Yp (zb: zd V) x*g (π (U1 x,U2 x))|<=H1:=by
  exact zbz _ _ _ (Core.YF.zaD _) (Zw _
   (je.mpr (jb.mp (by omega)))) (fun x=>hg _)
 have hb:=mixture_pair_test_bound G.Ye (fun e=>Yp (G.targets e))
  (fun e y=>f (zbV G.source U1 U2 (e,y))) (fun x=>g (π (U1 x,U2 x))) (fun x=>h (π (U1 x,U2 x)))
  (∑ x,Yp zb x*g (π (U1 x,U2 x))) (∑ x,Yp zb x*h (π (U1 x,U2 x)))
  C H1 H2 G.YL (fun e=>Core.YF.zaD _) (fun e=>Zw _ (hB e))
  hC (fun e y=>hf _) (fun x=>hh _) hA
 simpa only [zat,YZ,ZU,z6,mul_assoc,← zl] using hb

lemma integral_target (U1 U2: V → Sphere) (hG: 0<G.Yr)
  (hB: ∀ e,(G.targets e).Nonempty) (g: Sphere × Sphere → xR):
  (∫ q,g q.2.2 ∂ (YX G U1 U2 hG hB:zm (Qz Sphere)))=
   ∑ y,G.Yu y*g (U1 y,U2 y):=by
 rw [Q9]
 simp only [zbV,zl,← mul_assoc]
 rw [zA]
 apply ze rfl
 intro y _
 rw [← zz,G.zdE,G.zck]

lemma incoming_law_test_bound (U1 U2: V → Sphere) (hG: 0<G.Yr)
  (hB: ∀ e,(G.targets e).Nonempty) (hn: 2<=za V) (T H C: xR) (hT: 0<T)
  (f: Sphere → xR) (g: Sphere × Sphere → xR) (hf: ∀ z,|f z|<=H) (hg: ∀ z,|g z|<=C):
  |(∫ q,f q.1*g q.2.2 ∂ (YX G U1 U2 hG hB:zm (Qz Sphere)))-
   (∫ z,f z ∂ Zt U1)*(∫ q,g q.2.2 ∂ (YX G U1 U2 hG hB:zm (Qz Sphere)))|<=
   C*(YZ (G.Yw T) (G.Yy T) (fun x=>f (U1 x))+2*H*G.ZA T):=by
 rw [integral_target,Q9,zbw]
 exact incoming_test_bound G T H C hT hn (fun x=>f (U1 x)) (fun x=>g (U1 x,U2 x))
  (fun x=>hf _) (fun x=>hg _)

end WeakPinned.Bounded

end
open MeasureTheory Filter
open scoped BigOperators Topology BoundedContinuousFunction
namespace WeakPinned.Bounded
local instance: zu Sphere:=borel Sphere
variable {V: ℕ → Type u10} {I: ℕ → Type u11} [∀ n,zk (V n)] [∀ n,zi (V n)] [∀ n,zk (I n)]
variable (G: ∀ n,Core.YF (V n) (I n)) (U1 U2: ∀ n,V n → Sphere)
 (hG: ∀ n,0<(G n).Yr) (hB: ∀ n e,((G n).targets e).Nonempty)
 (hn: ∀ n,2<=za (V n))

include hn
lemma expanded_test_rate (π: Sphere × Sphere → Sphere)
  (hd: ∀ f: C(Sphere,xR),zv (fun n=>YZ (G n).Ye (G n).targets
   (fun x=>f (π (U1 n x,U2 n x)))) zG (𝓝 0))
  (f: Qz Sphere →ᵇ xR) (g h: Sphere →ᵇ xR):
  zv (fun n=>(∫ r,f r.1*g (π r.2.1)*h (π r.2.2)
   ∂ (Y3 (G n) (U1 n) (U2 n) (hG n) (hB n):zm (Expanded Sphere)))-
   (∫ q,f q ∂ (YX (G n) (U1 n) (U2 n) (hG n) (hB n):zm (Qz Sphere)))*
    (∫ z,g z ∂ Zt (fun x=>π (U1 n x,U2 n x)))*
    (∫ z,h z ∂ Zt (fun x=>π (U1 n x,U2 n x)))) zG (𝓝 0):=by
 apply (qt _).mpr
 have ht:=((hd g.toContinuousMap).const_mul ‖h‖ |>.add
  ((hd h.toContinuousMap).const_mul ‖g‖)).const_mul ‖f‖
 simp only [mul_zero,zero_add] at ht
 apply qN (fun n=>abs_nonneg _) (fun n=> ?_) ht
 exact expanded_test_bound (G n) (U1 n) (U2 n) (hG n) (hB n) (hn n) π f g h
  ‖f‖ ‖g‖ ‖h‖ (wt _) (fun q=>by simpa only [zF] using f.norm_coe_le_norm q)
  (fun z=>by simpa only [zF] using g.norm_coe_le_norm z)
  (fun z=>by simpa only [zF] using h.norm_coe_le_norm z)

lemma incoming_law_test_rate (T: ℕ → xR) (hT: ∀ n,0<T n)
  (hd: ∀ f: C(Sphere,xR),zv (fun n=>YZ ((G n).Yw (T n))
   ((G n).Yy (T n)) (fun x=>f (U1 n x))) zG (𝓝 0))
  (ho: zv (fun n=>(G n).ZA (T n)) zG (𝓝 0))
  (f: Sphere →ᵇ xR) (g: Sphere × Sphere →ᵇ xR):
  zv (fun n=>(∫ q,f q.1*g q.2.2 ∂ (YX (G n) (U1 n) (U2 n) (hG n) (hB n):zm (Qz Sphere)))-
   (∫ z,f z ∂ Zt (U1 n))*(∫ q,g q.2.2 ∂ (YX (G n) (U1 n) (U2 n) (hG n) (hB n):zm (Qz Sphere))))
   zG (𝓝 0):=by
 apply (qt _).mpr
 have ht:=((hd f.toContinuousMap).add (ho.const_mul (2*‖f‖))).const_mul ‖g‖
 simp only [mul_zero,zero_add] at ht
 apply qN (fun n=>abs_nonneg _) (fun n=> ?_) ht
 exact incoming_law_test_bound (G n) (U1 n) (U2 n) (hG n) (hB n) (hn n) (T n) ‖f‖ ‖g‖ (hT n) f g
  (fun z=>by simpa only [zF] using f.norm_coe_le_norm z)
  (fun z=>by simpa only [zF] using g.norm_coe_le_norm z)

end WeakPinned.Bounded

end OAI
end

section
namespace OAI

universe u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
universe u13 u14

section
open MeasureTheory Filter
open scoped Topology BigOperators BoundedContinuousFunction
namespace WeakPinned.Bounded

variable {E: Type u1} {X: Type u2} {J: Type u3} [zu E] [zu X]
 [TopologicalSpace E] [TopologicalSpace X] [jt E] [jt X]
 [SecondCountableTopology E] [SecondCountableTopology X]
 [HasOuterApproxClosed E] [HasOuterApproxClosed X] [zk J]

omit [SecondCountableTopology E] in
lemma weak_product_limit
  (Rn: ℕ → zj (E × (J → X))) (R: zj (E × (J → X)))
  (Qn: ℕ → zj E) (Q: zj E)
  (αn: ℕ → J → zj X) (β: J → zj X)
  (hR: zv Rn zG (𝓝 R)) (hQ: zv Qn zG (𝓝 Q))
  (hα: ∀ j,zv (fun n=>αn n j) zG (𝓝 (β j)))
  (herr: ∀ (f: E →ᵇ xR) (g: J → X →ᵇ xR),
   zv (fun n=>(∫ p,f p.1*(∏ j,g j (p.2 j)) ∂ (Rn n: zm (E × (J → X))))-
    (∫ e,f e ∂ (Qn n: zm E))*(∏ j,∫ x,g j x ∂ (αn n j: zm X))) zG (𝓝 0)):
  (R: zm (E × (J → X)))=(Q: zm E).prod (zm.pi (fun j=>(β j: zm X))):=by
 apply _root_.Measure.eq_prod_of_integral_mul_prod_boundedContinuousFunction
 intro f g
 let F: E × (J → X) →ᵇ xR:=
  f.compContinuous ⟨j0,Jh⟩ *
   ∏ j,(g j).compContinuous ⟨fun p: E × (J → X)=>p.2 j,by fun_prop⟩
 have hRf:=zj.tendsto_iff_forall_integral_tendsto.mp hR F
 have hQf:=zj.tendsto_iff_forall_integral_tendsto.mp hQ f
 have hβg (j):=zj.tendsto_iff_forall_integral_tendsto.mp (hα j) (g j)
 have ht:=hRf.sub (hQf.mul (tendsto_finsetProd zb (fun j _=>hβg j)))
 have hF (p: E × (J → X)): F p=f p.1* ∏ j,g j (p.2 j):=by simp [F]
 simp only [hF] at ht
 have he:=q5 ht (herr f g)
 rw [integral_fintype_prod_eq_prod]
 exact Wb.mp he

end WeakPinned.Bounded

end
section
open MeasureTheory Filter
open scoped Topology BigOperators BoundedContinuousFunction
namespace WeakPinned.Bounded

lemma weak_pair_product_limit {X: Type u4} {Y: Type u5} [zu X] [zu Y]
  [TopologicalSpace X] [TopologicalSpace Y] [jt X] [jt Y]
  [HasOuterApproxClosed X] [HasOuterApproxClosed Y]
  [SecondCountableTopology X] [SecondCountableTopology Y]
  (Rn: ℕ → zj (X × Y)) (R: zj (X × Y))
  (μn: ℕ → zj X) (μ: zj X)
  (νn: ℕ → zj Y) (ν: zj Y)
  (hR: zv Rn zG (𝓝 R)) (hμ: zv μn zG (𝓝 μ)) (hν: zv νn zG (𝓝 ν))
  (herr: ∀ (f: X →ᵇ xR) (g: Y →ᵇ xR),
   zv (fun n=>(∫ p,f p.1*g p.2 ∂ (Rn n: zm (X × Y)))-
    (∫ x,f x ∂ (μn n: zm X))*(∫ y,g y ∂ (νn n: zm Y))) zG (𝓝 0)):
  (R: zm (X × Y))=(μ: zm X).prod (ν: zm Y):=by
 apply _root_.Measure.eq_prod_of_integral_mul_boundedContinuousFunction
 intro f g
 let F: X × Y →ᵇ xR:=f.compContinuous ⟨j0,Jh⟩ *
  g.compContinuous ⟨JC,jU⟩
 have ht:=(zj.tendsto_iff_forall_integral_tendsto.mp hR F).sub
  ((zj.tendsto_iff_forall_integral_tendsto.mp hμ f).mul
   (zj.tendsto_iff_forall_integral_tendsto.mp hν g))
 exact Wb.mp (q5 ht (herr f g))

lemma pair_of_pi_map {T: Type u6} {E: Type u7} {X: Type u8} [zu T] [zu E] [zu X]
  (R: zm T) (Q: zm E) (μ: zm X) [Wm Q] [Jj μ]
  (e: T → E) (z w: T → X) (he: zr e) (hz: zr z) (hw: zr w)
  (hm: R.map (fun r=>(e r,![z r,w r]))=Q.prod (zm.pi (fun _: Fin 2=>μ))):
  R.map (fun r=>(e r,(z r,w r)))=Q.prod (μ.prod μ):=by
 have hp: zr (fun r=>(e r,![z r,w r])):=by
  apply he.prodMk
  apply wl.mpr
  intro j
  fin_cases j
  · exact hz
  · exact hw
 let hme:=MeasurableEquiv.finTwoArrow (α:=X)
 have hm2: zr (qr (id: E → E) hme):=j1.prodMap hme.measurable
 have hh:=congrArg (fun m: zm (E × (Fin 2 → X))=>m.map (qr id hme)) hm
 rw [zm.map_map hm2 hp,← zm.map_prod_map _ _ j1 hme.measurable,
  zm.map_id,(measurePreserving_finTwoArrow μ).map_eq] at hh
 exact hh

end WeakPinned.Bounded

end
section
open MeasureTheory Filter
open scoped Topology BigOperators BoundedContinuousFunction
namespace WeakPinned.Bounded

variable {E: Type u9} {X: Type u10} {T: Type u11} [zu E] [zu X] [zu T]
 [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace T]
 [jt E] [jt X] [jt T]
 [SecondCountableTopology E] [SecondCountableTopology X]
 [HasOuterApproxClosed E] [HasOuterApproxClosed X]

lemma weak_double_product_limit (Rn: ℕ → zj T) (R: zj T)
   (Qn: ℕ → zj E) (Q: zj E)
   (αn: ℕ → zj X) (β: zj X)
   (e: T → E) (z w: T → X) (he: qj e) (hz: qj z) (hw: qj w)
   (hR: zv Rn zG (𝓝 R)) (hQ: zv Qn zG (𝓝 Q)) (hα: zv αn zG (𝓝 β))
   (herr: ∀ (f: E →ᵇ xR) (g h: X →ᵇ xR),
     zv (fun n=>(∫ r,f (e r)*g (z r)*h (w r) ∂ (Rn n: zm T))-
      (∫ q,f q ∂ (Qn n: zm E))*(∫ x,g x ∂ (αn n: zm X))*
       (∫ x,h x ∂ (αn n: zm X))) zG (𝓝 0)):
   (R:zm T).map (fun r=>(e r,(z r,w r)))=(Q:zm E).prod ((β:zm X).prod β):=by
 let k: T → E × (Fin 2 → X):=fun r=>(e r,![z r,w r])
 have hk: qj k:=by
   apply he.prodMk
   apply continuous_pi
   intro i
   fin_cases i
   · exact hz
   · exact hw
 have hRm:=zj.tendsto_map_of_tendsto_of_continuous Rn R hR hk
 have hh:=weak_product_limit (fun n=>(Rn n).map hk.measurable.aemeasurable)
   (R.map hk.measurable.aemeasurable) Qn Q (fun n _=>αn n) (fun _: Fin 2=>β) hRm hQ (fun _=>hα) ?_
 · exact pair_of_pi_map (R:zm T) (Q:zm E) (β:zm X) e z w he.measurable hz.measurable hw.measurable hh
 · intro f g
   have hl:=herr f (g 0) (g 1)
   convert hl using 1
   funext n
   rw [show ((Rn n).map hk.measurable.aemeasurable: zm (E × (Fin 2 → X)))=
     (Rn n:zm T).map k from rfl]
   rw [jC hk.measurable (by fun_prop)]
   simp only [Fin.prod_univ_two,k,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,mul_assoc]

end WeakPinned.Bounded

end
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace WeakPinned.Bounded

variable {X: Type u12} [zu X] [TopologicalSpace X] [jt X]
 [zQ X]

lemma measure_le_of_continuous_lintegral (μ ν: zm X) [Jj μ] [Jj ν]
  (h: ∀ f: X →ᵇ ℝ≥0,(∫⁻ x,f x ∂ μ)<=∫⁻ x,f x ∂ ν): μ<=ν:=by
 have hclosed (K: Set X) (hK: wV K): μ K<=ν K:=by
  exact ws
   (Jz hK μ)
   (Jz hK ν)
   (zH (fun n=>h (hK.apprSeq n)))
 apply zm.le_iff.mpr
 intro s hs
 rw [hs.measure_eq_iSup_isClosed_of_ne_top (Jg μ s)]
 exact iSup_le (fun K=>iSup_le (fun hKs=>iSup_le (fun hK=>(hclosed K hK).trans (measure_mono hKs))))

lemma weak_domination (μn νn: ℕ → zj X) (μ ν: zj X)
  (hμ: zv μn zG (𝓝 μ)) (hν: zv νn zG (𝓝 ν)) (c: ℝ≥0)
  (hle: ∀ n,(μn n: zm X)<=(c:ℝ≥0∞) • (νn n: zm X)):
  (μ: zm X)<=(c:ℝ≥0∞) • (ν: zm X):=by
 have: Jj ((c:ℝ≥0∞) • (ν:zm X)):=(ν:zm X).smul_finite Wl
 apply measure_le_of_continuous_lintegral
 intro f
 have hμf:=zj.tendsto_iff_forall_lintegral_tendsto.mp hμ f
 have hνf:=zj.tendsto_iff_forall_lintegral_tendsto.mp hν f
 rw [wP]
 apply ws hμf
  (ENNReal.Tendsto.const_mul hνf (qY Wl))
 filter_upwards [] with n
 simpa only [wP,JK] using lintegral_mono' (hle n) (le_refl (fun x=>(f x:ℝ≥0∞)))

end WeakPinned.Bounded

end
open MeasureTheory Filter
open scoped Topology NNReal ENNReal
namespace WeakPinned.Bounded
variable {X: Type u13} {Y: Type u14} [zu X] [zu Y]
 [TopologicalSpace X] [TopologicalSpace Y] [jt X] [jt Y]
 [HasOuterApproxClosed Y]

lemma weak_map_eq (αn: ℕ → zj X) (α: zj X)
  (βn: ℕ → zj Y) (β: zj Y)
  (f: X → Y) (hf: qj f) (hα: zv αn zG (𝓝 α))
  (hβ: zv βn zG (𝓝 β)) (hm: ∀ n,(αn n:zm X).map f=(βn n:zm Y)):
  (α:zm X).map f=(β:zm Y):=by
 have he (n): (αn n).map hf.measurable.aemeasurable=βn n:=
  zj.toMeasure_injective (hm n)
 have hl:=zj.tendsto_map_of_tendsto_of_continuous αn α hα hf
 simp only [he] at hl
 exact congrArg zj.toMeasure (q5 hl hβ)

omit [HasOuterApproxClosed Y] in
lemma zdm [zQ Y]
  (αn: ℕ → zj X) (α: zj X)
  (βn: ℕ → zj Y) (β: zj Y)
  (f: X → Y) (hf: qj f) (hα: zv αn zG (𝓝 α))
  (hβ: zv βn zG (𝓝 β)) (c: ℝ≥0)
  (hm: ∀ n,(αn n:zm X).map f<=(c:ℝ≥0∞) • (βn n:zm Y)):
  (α:zm X).map f≪(β:zm Y):=by
 have hl:=weak_domination (fun n=>(αn n).map hf.measurable.aemeasurable)
  βn (α.map hf.measurable.aemeasurable) β
  (zj.tendsto_map_of_tendsto_of_continuous αn α hα hf) hβ c hm
 exact zm.absolutelyContinuous_of_le_smul hl

end WeakPinned.Bounded

end OAI
end

section
namespace OAI

universe u1 u2 u3 u4 u5 u6

section
open MeasureTheory Filter
open scoped BigOperators Topology BoundedContinuousFunction NNReal ENNReal
namespace WeakPinned.Bounded
local instance: zu Sphere:=borel Sphere
local instance: jt Sphere:=⟨rfl⟩
variable {V: ℕ → Type u1} {I: ℕ → Type u2} [∀ n,zk (V n)] [∀ n,zi (V n)] [∀ n,zk (I n)]
variable (G: ∀ n,Core.YF (V n) (I n)) (U1 U2: ∀ n,V n → Sphere)
 (hG: ∀ n,0<(G n).Yr) (hB: ∀ n e,((G n).targets e).Nonempty)
 (hn: ∀ n,2<=za (V n))

lemma zb6 (π: Sphere × Sphere → Sphere) (hπ: qj π)
  (β: zj Sphere) (Q: zj (Qz Sphere))
  (R: zj (Expanded Sphere))
  (hα: zv (fun n=>Y2 (fun x=>π (U1 n x,U2 n x)) (by have:=hn n;omega)) zG (𝓝 β))
  (hQ: zv (fun n=>YX (G n) (U1 n) (U2 n) (hG n) (hB n)) zG (𝓝 Q))
  (hR: zv (fun n=>Y3 (G n) (U1 n) (U2 n) (hG n) (hB n)) zG (𝓝 R))
  (hd: ∀ f: C(Sphere,xR),zv (fun n=>YZ (G n).Ye (G n).targets
   (fun x=>f (π (U1 n x,U2 n x)))) zG (𝓝 0)):
  (R:zm (Expanded Sphere)).map (fun r=>(r.1,(π r.2.1,π r.2.2)))=
   (Q:zm (Qz Sphere)).prod ((β:zm Sphere).prod β):=by
 apply weak_double_product_limit (fun n=>Y3 (G n) (U1 n) (U2 n) (hG n) (hB n)) R
  (fun n=>YX (G n) (U1 n) (U2 n) (hG n) (hB n)) Q
  (fun n=>Y2 (fun x=>π (U1 n x,U2 n x)) (by have:=hn n;omega)) β
  j0 (fun r=>π r.2.1) (fun r=>π r.2.2) Jh
  (hπ.comp (Jh.comp jU)) (hπ.comp (jU.comp jU)) hR hQ hα
 exact expanded_test_rate G U1 U2 hG hB hn π hd

lemma incoming_limit (T: ℕ → xR) (hT: ∀ n,0<T n)
  (β: zj Sphere) (Q: zj (Qz Sphere))
  (hα: zv (fun n=>Y2 (U1 n) (by have:=hn n;omega)) zG (𝓝 β))
  (hQ: zv (fun n=>YX (G n) (U1 n) (U2 n) (hG n) (hB n)) zG (𝓝 Q))
  (hd: ∀ f: C(Sphere,xR),zv (fun n=>YZ ((G n).Yw (T n))
   ((G n).Yy (T n)) (fun x=>f (U1 n x))) zG (𝓝 0))
  (ho: zv (fun n=>(G n).ZA (T n)) zG (𝓝 0)):
  (Q:zm (Qz Sphere)).map (fun q=>(q.1,q.2.2))=
   (β:zm Sphere).prod ((Q:zm (Qz Sphere)).map (fun q=>q.2.2)):=by
 let Qn:=fun n=>YX (G n) (U1 n) (U2 n) (hG n) (hB n)
 have hc: qj (fun q: Qz Sphere=>(q.1,q.2.2)):=by fun_prop
 have ht: qj (fun q: Qz Sphere=>q.2.2):=by fun_prop
 apply weak_pair_product_limit (fun n=>(Qn n).map hc.measurable.aemeasurable)
  (Q.map hc.measurable.aemeasurable)
  (fun n=>Y2 (U1 n) (by have:=hn n;omega)) β
  (fun n=>(Qn n).map ht.measurable.aemeasurable) (Q.map ht.measurable.aemeasurable)
  (zj.tendsto_map_of_tendsto_of_continuous Qn Q hQ hc) hα
  (zj.tendsto_map_of_tendsto_of_continuous Qn Q hQ ht)
 intro f g
 have hh:=incoming_law_test_rate G U1 U2 hG hB hn T hT hd ho f g
 convert hh using 1
 funext n
 change (∫ q,f q.1*g q.2 ∂ (Qn n:zm (Qz Sphere)).map (fun q=>(q.1,q.2.2)))-
  (∫ z,f z ∂ Zt (U1 n))*(∫ p,g p ∂ (Qn n:zm (Qz Sphere)).map (fun q=>q.2.2))=_
 rw [jC hc.measurable (by fun_prop),
  jC ht.measurable g.continuous.stronglyMeasurable]

lemma edge_ac_limit (β1 β2: zj Sphere) (Q: zj (Qz Sphere))
   (hα1: zv (fun n=>Y2 (U1 n) (by have:=hn n;omega)) zG (𝓝 β1))
   (hα2: zv (fun n=>Y2 (U2 n) (by have:=hn n;omega)) zG (𝓝 β2))
   (hQ: zv (fun n=>YX (G n) (U1 n) (U2 n) (hG n) (hB n)) zG (𝓝 Q))
   (M: xR) (hM: 0<=M) (hdom: ∀ n x y,(G n).YJ x y<=M*Yq.YG zb x y):
   zm.AbsolutelyContinuous ((Q:zm (Qz Sphere)).map (fun q=>(q.1,q.2.2.1))) ((β1:zm Sphere).prod β1)∧
   zm.AbsolutelyContinuous ((Q:zm (Qz Sphere)).map (fun q=>(q.2.1,q.2.2.2))) ((β2:zm Sphere).prod β2):=by
 let c: ℝ≥0:=⟨2*M,by positivity⟩
 have hc: (c:ℝ≥0∞)=zU (2*M):=by
   rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]
   rfl
 constructor
 · apply zdm
    (fun n=>YX (G n) (U1 n) (U2 n) (hG n) (hB n)) Q
    (fun n=>(Y2 (U1 n) (by have:=hn n;omega)).prod
     (Y2 (U1 n) (by have:=hn n;omega))) (β1.prod β1)
    (fun q=>(q.1,q.2.2.1)) (by fun_prop) hQ
    (zj.continuous_prod.tendsto (β1,β1) |>.comp (hα1.prodMk_nhds hα1)) c
   intro n
   rw [hc]
   exact edgeProbability_dom₁ (G n) (U1 n) (U2 n) (hG n) (hB n) (hn n) M hM (hdom n)
 · apply zdm
    (fun n=>YX (G n) (U1 n) (U2 n) (hG n) (hB n)) Q
    (fun n=>(Y2 (U2 n) (by have:=hn n;omega)).prod
     (Y2 (U2 n) (by have:=hn n;omega))) (β2.prod β2)
    (fun q=>(q.2.1,q.2.2.2)) (by fun_prop) hQ
    (zj.continuous_prod.tendsto (β2,β2) |>.comp (hα2.prodMk_nhds hα2)) c
   intro n
   rw [hc]
   exact edgeProbability_dom₂ (G n) (U1 n) (U2 n) (hG n) (hB n) (hn n) M hM (hdom n)

end WeakPinned.Bounded

end
open MeasureTheory Filter Set
open scoped Topology
namespace WeakPinned.Bounded

local instance: zu Sphere:=borel Sphere
local instance: jt Sphere:=⟨rfl⟩

lemma quadCoe_range (q: Qz Sphere)
  (Yc: (q.1,q.2.2.1)∈range QV) (Yd: (q.2.1,q.2.2.2)∈range QV):
  q∈range Qy:=by
 obtain ⟨⟨a,c⟩,ha⟩ :=Yc
 obtain ⟨⟨b,d⟩,hb⟩ :=Yd
 exact ⟨(a,b,c,d),by ext<;>simp_all [QV,Qy,Wk]⟩

lemma expandedCoe_range (r: Expanded Sphere)
  (Yc: (r.1,(r.2.1.1,r.2.2.1))∈range (qr Qy QV))
  (Yd: (r.1,(r.2.1.2,r.2.2.2))∈range (qr Qy QV)):
  r∈range ZB:=by
 obtain ⟨⟨q,z,w⟩,hz⟩ :=Yc
 obtain ⟨⟨q',v,t⟩,hv⟩ :=Yd
 refine ⟨(q,((z,v),(w,t))),?_⟩
 have he: Qy q=r.1:=congrArg j0 hz
 have hz' :=congrArg JC hz
 have hv' :=congrArg JC hv
 apply ww he
 dsimp [ZB]
 ext<;>simp_all [QV,Wk]

lemma zey {A: Type u3} {B: Type u4} {X: Type u5} {Y: Type u6} [zu A] [zu B]
  [zu X] [zu Y] (j: A → X) (k: B → Y)
  (hj: zr j) (hk: MeasurableEmbedding k)
  (f: A → B) (g: X → Y) (hf: zr f) (hg: zr g)
  (μ: zm A) (ν: zm B) (hcomm: k ∘ f=g ∘ j)
  (hm: (μ.map j).map g≪ν.map k): μ.map f≪ν:=by
 apply map_pull_ac k hk
 rw [zm.map_map hk.measurable hf,hcomm,← zm.map_map hg hj]
 exact hm

lemma sphere_quad_finite (μ ν: zm xC) [zo μ] [zo ν]
  (Q: zm (Qz Sphere))
  (Yc: Q.map (fun q=>(q.1,q.2.2.1))≪(μ.map z3).prod (μ.map z3))
  (Yd: Q.map (fun q=>(q.2.1,q.2.2.2))≪(ν.map z3).prod (ν.map z3)):
  ∀ᵐ q ∂ Q,q∈range Qy:=by
 have hpμ:=zcv QV Zj.measurableEmbedding (μ.prod μ)
 have hpν:=zcv QV Zj.measurableEmbedding (ν.prod ν)
 rw [← zm.map_prod_map _ _ Yl.measurable
  Yl.measurable] at hpμ hpν
 have hq₁:=(ae_map_iff (by fun_prop) Zj.measurableEmbedding.measurableSet_range).mp
  (Yc.ae_le hpμ)
 have hq₂:=(ae_map_iff (by fun_prop) Zj.measurableEmbedding.measurableSet_range).mp
  (Yd.ae_le hpν)
 exact (hq₁.and hq₂).mono (fun q h=>quadCoe_range q h.1 h.2)

lemma sphere_expanded_finite (μ ν: zm xC) [zo μ] [zo ν]
  (Q: zm (Qz xC)) (R: zm (Expanded Sphere)) [zo Q]
  (Yc: R.map (fun r=>(r.1,(r.2.1.1,r.2.2.1)))=
   (Q.map Qy).prod ((μ.map z3).prod (μ.map z3)))
  (Yd: R.map (fun r=>(r.1,(r.2.1.2,r.2.2.2)))=
   (Q.map Qy).prod ((ν.map z3).prod (ν.map z3))):
  ∀ᵐ r ∂ R,r∈range ZB:=by
 have hj:=ZV.measurableEmbedding.prodMap Zj.measurableEmbedding
 have hpμ:=zcv _ hj (Q.prod (μ.prod μ))
 have hpν:=zcv _ hj (Q.prod (ν.prod ν))
 rw [← zm.map_prod_map _ _ ZV.measurableEmbedding.measurable
  Zj.measurableEmbedding.measurable,
  ← zm.map_prod_map _ _ Yl.measurable
  Yl.measurable,← Yc] at hpμ
 rw [← zm.map_prod_map _ _ ZV.measurableEmbedding.measurable
  Zj.measurableEmbedding.measurable,
  ← zm.map_prod_map _ _ Yl.measurable
  Yl.measurable,← Yd] at hpν
 have hq₁:=(ae_map_iff (by fun_prop) hj.measurableSet_range).mp hpμ
 have hq₂:=(ae_map_iff (by fun_prop) hj.measurableSet_range).mp hpν
 exact (hq₁.and hq₂).mono (fun r h=>expandedCoe_range r h.1 h.2)

end WeakPinned.Bounded

end OAI
end

section
namespace OAI

universe u1 u2

section
open MeasureTheory Filter
namespace WeakPinned.Bounded
lemma no_finite_expanded (μ ν: zm xC) [zo μ] [zo ν]
  [zR μ] [zR ν]
  (Q: zm (Qz xC)) (R: zm (Expanded xC))
  [zo Q] [zo R]
  (he: R.map j0=Q)
  (zc9: R.map (fun r=>(r.1,(r.2.1.1,r.2.2.1)))=Q.prod (μ.prod μ))
  (zeg: R.map (fun r=>(r.1,(r.2.1.2,r.2.2.2)))=Q.prod (ν.prod ν))
  (hind: Q.map (fun q=>(q.1,q.2.2))=μ.prod (Q.map (fun q=>q.2.2)))
  (hac₁: Q.map (fun q=>(q.1,q.2.2.1))≪μ.prod μ)
  (hac₂: Q.map (fun q=>(q.2.1,q.2.2.2))≪ν.prod ν)
  (hz: ∀ᵐ r ∂  R,(r.2.1.1-r.1.1)*(r.2.1.2-r.1.2.1)=
   (r.1.2.2.1-r.1.1)*(r.1.2.2.2-r.1.2.1))
  (hw: ∀ᵐ r ∂  R,(r.2.2.1-r.1.1)*(r.2.2.2-r.1.2.1)=
   (r.1.2.2.1-r.1.1)*(r.1.2.2.2-r.1.2.1)): False:=by
 have hbd: ∀ᵐ q ∂  Q,q.2.1≠q.2.2.2:=
  (ae_map_iff (μ:=Q) (f:=fun q=>(q.2.1,q.2.2.2)) (p:=fun p: xC × xC=>p.1≠p.2) (by fun_prop)
   (jv zY z2).compl).mp (hac₂.ae_le (zef ν))
 have hsupp: ∀ᵐ q ∂  Q,q.2.2.1∈μ.support:=by
  have hs: ∀ᵐ p ∂  μ.prod μ,p.2∈μ.support:=by
   rw [zm.ae_prod_iff_ae_ae (μ.isClosed_support.measurableSet.preimage z2)]
   exact zH (fun _=>μ.support_mem_ae)
  exact (ae_map_iff (μ:=Q) (f:=fun q=>(q.1,q.2.2.1)) (p:=fun p: xC × xC=>p.2∈μ.support) (by fun_prop)
   (μ.isClosed_support.measurableSet.preimage z2)).mp (hac₁.ae_le hs)
 exact no_energy_law μ ν Q hind hsupp
  (expanded_energy_eq μ ν Q R zc9 zeg (expanded_kernel_eq μ ν Q R he zc9 hbd hz hw))
end WeakPinned.Bounded

end
section
open MeasureTheory Filter Set
open scoped Topology
namespace WeakPinned.Bounded
local instance: zu Sphere:=borel Sphere
local instance: jt Sphere:=⟨rfl⟩

lemma no_sphere_expanded (β1 β2: zj Sphere)
  [zR (β1: zm Sphere)] [zR (β2: zm Sphere)]
  (Q: zm (Qz Sphere)) (R: zm (Expanded Sphere))
  [zo Q] [zo R]
  (he: R.map j0=Q)
  (zc9: R.map (fun r=>(r.1,(r.2.1.1,r.2.2.1)))=Q.prod ((β1:zm Sphere).prod β1))
  (zeg: R.map (fun r=>(r.1,(r.2.1.2,r.2.2.2)))=Q.prod ((β2:zm Sphere).prod β2))
  (hind: Q.map (fun q=>(q.1,q.2.2))=(β1:zm Sphere).prod (Q.map (fun q=>q.2.2)))
  (hac₁: Q.map (fun q=>(q.1,q.2.2.1))≪(β1:zm Sphere).prod β1)
  (hac₂: Q.map (fun q=>(q.2.1,q.2.2.2))≪(β2:zm Sphere).prod β2)
  (hz: ∀ᵐ r ∂ R.comap ZB,(r.2.1.1-r.1.1)*(r.2.1.2-r.1.2.1)=
   (r.1.2.2.1-r.1.1)*(r.1.2.2.2-r.1.2.1))
  (hw: ∀ᵐ r ∂ R.comap ZB,(r.2.2.1-r.1.1)*(r.2.2.2-r.1.2.1)=
   (r.1.2.2.1-r.1.1)*(r.1.2.2.2-r.1.2.1)): False:=by
 let μ:=zaW β1
 let ν:=zaW β2
 have hμ: μ.map z3=(β1:zm Sphere):=zeW β1 (measure_singleton _)
 have hν: ν.map z3=(β2:zm Sphere):=zeW β2 (measure_singleton _)
 let: zo μ:=zb7 β1 (measure_singleton _)
 let: zo ν:=zb7 β2 (measure_singleton _)
 let: zR μ:=zcH β1
 let: zR ν:=zcH β2
 have hQfin: ∀ᵐ q ∂ Q,q∈range Qy:=sphere_quad_finite μ ν Q
  (by simpa only [hμ] using hac₁) (by simpa only [hν] using hac₂)
 let Qc:=Q.comap Qy
 let: zo Qc:=zd7 _ ZV.measurableEmbedding Q hQfin
 have hQ: Qc.map Qy=Q:=zeV _ ZV.measurableEmbedding Q hQfin
 have hRfin: ∀ᵐ r ∂ R,r∈range ZB:=sphere_expanded_finite μ ν Qc R
  (by simpa only [hQ,hμ] using zc9) (by simpa only [hQ,hν] using zeg)
 let Rc:=R.comap ZB
 let: zo Rc:=zd7 _ WY.measurableEmbedding R hRfin
 have hR: Rc.map ZB=R:=zeV _ WY.measurableEmbedding R hRfin
 have hec: Rc.map j0=Qc:=by
  apply zcG ZB Qy WY.measurableEmbedding.measurable
   ZV.measurableEmbedding j0 j0 zY zY Rc Qc rfl
  rw [hR,hQ,he]
 have hm₁c: Rc.map (fun r=>(r.1,(r.2.1.1,r.2.2.1)))=Qc.prod (μ.prod μ):=by
  apply zcG ZB (qr Qy QV)
   WY.measurableEmbedding.measurable
   (ZV.measurableEmbedding.prodMap Zj.measurableEmbedding)
   (fun r=>(r.1,(r.2.1.1,r.2.2.1))) (fun r=>(r.1,(r.2.1.1,r.2.2.1)))
   (by fun_prop) (by fun_prop) Rc (Qc.prod (μ.prod μ)) rfl
  rw [hR,zc9,← zm.map_prod_map _ _ ZV.measurableEmbedding.measurable
   Zj.measurableEmbedding.measurable,← zm.map_prod_map _ _
   Yl.measurable Yl.measurable,hQ,hμ]
 have hm₂c: Rc.map (fun r=>(r.1,(r.2.1.2,r.2.2.2)))=Qc.prod (ν.prod ν):=by
  apply zcG ZB (qr Qy QV)
   WY.measurableEmbedding.measurable
   (ZV.measurableEmbedding.prodMap Zj.measurableEmbedding)
   (fun r=>(r.1,(r.2.1.2,r.2.2.2))) (fun r=>(r.1,(r.2.1.2,r.2.2.2)))
   (by fun_prop) (by fun_prop) Rc (Qc.prod (ν.prod ν)) rfl
  rw [hR,zeg,← zm.map_prod_map _ _ ZV.measurableEmbedding.measurable
   Zj.measurableEmbedding.measurable,← zm.map_prod_map _ _
   Yl.measurable Yl.measurable,hQ,hν]
 have htarget: (Qc.map (fun q=>q.2.2)).map QV=Q.map (fun q=>q.2.2):=by
  rw [zm.map_map Zj.measurableEmbedding.measurable (by fun_prop)]
  change Qc.map ((fun q: Qz Sphere=>q.2.2) ∘ Qy)=_
  rw [← zm.map_map (by fun_prop) ZV.measurableEmbedding.measurable,hQ]
 have hindc: Qc.map (fun q=>(q.1,q.2.2))=μ.prod (Qc.map (fun q=>q.2.2)):=by
  apply zcG Qy (qr z3 QV)
   ZV.measurableEmbedding.measurable
   (Yl.prodMap Zj.measurableEmbedding)
   (fun q=>(q.1,q.2.2)) (fun q=>(q.1,q.2.2))
   (by fun_prop) (by fun_prop) Qc (μ.prod (Qc.map (fun q=>q.2.2))) rfl
  rw [hQ,hind,← zm.map_prod_map _ _ Yl.measurable
   Zj.measurableEmbedding.measurable,hμ,htarget]
 have hac₁c: Qc.map (fun q=>(q.1,q.2.2.1))≪μ.prod μ:=by
  apply zey Qy QV ZV.measurableEmbedding.measurable
   Zj.measurableEmbedding (fun q=>(q.1,q.2.2.1)) (fun q=>(q.1,q.2.2.1))
   (by fun_prop) (by fun_prop) Qc (μ.prod μ) rfl
  rw [hQ,← zm.map_prod_map _ _ Yl.measurable
   Yl.measurable,hμ]
  exact hac₁
 have hac₂c: Qc.map (fun q=>(q.2.1,q.2.2.2))≪ν.prod ν:=by
  apply zey Qy QV ZV.measurableEmbedding.measurable
   Zj.measurableEmbedding (fun q=>(q.2.1,q.2.2.2)) (fun q=>(q.2.1,q.2.2.2))
   (by fun_prop) (by fun_prop) Qc (ν.prod ν) rfl
  rw [hQ,← zm.map_prod_map _ _ Yl.measurable
   Yl.measurable,hν]
  exact hac₂
 exact no_finite_expanded μ ν Qc Rc hec hm₁c hm₂c hindc hac₁c hac₂c hz hw

end WeakPinned.Bounded

end
open MeasureTheory Filter Set
open scoped BigOperators Topology
namespace WeakPinned.Bounded
open Yq
local instance: zu Sphere:=borel Sphere
local instance: jt Sphere:=⟨rfl⟩
local instance: zZ (Qz Sphere):=inferInstance
local instance: zZ ((Sphere × Sphere) × (Sphere × Sphere)):=inferInstance
local instance: zZ (Expanded Sphere):=qs
variable {V: Type u1} {I: Type u2} [zk V] [zi V] [zk I]
variable (G: Core.YF V I)

def zEquation: Set (Expanded xC):= {r | (r.2.1.1-r.1.1)*(r.2.1.2-r.1.2.1)=
 (r.1.2.2.1-r.1.1)*(r.1.2.2.2-r.1.2.1)}
def wEquation: Set (Expanded xC):= {r | (r.2.2.1-r.1.1)*(r.2.2.2-r.1.2.1)=
 (r.1.2.2.1-r.1.1)*(r.1.2.2.2-r.1.2.1)}

lemma zEquation_closed: wV zEquation:=isClosed_eq (by fun_prop) (by fun_prop)
lemma wEquation_closed: wV wEquation:=isClosed_eq (by fun_prop) (by fun_prop)

omit [zk I] in
lemma zez {r: I × V × V × V}
  (hr: ZF G.Ye (fun e=>Yp (G.targets e)) r≠0):
  r.2.1∈G.targets r.1∧r.2.2.1∈G.targets r.1∧r.2.2.2∈G.targets r.1:=by
 refine ⟨?_,?_,?_⟩
 all_goals
  by_contra h
  simp [ZF,Yp,h] at hr

lemma zdn (U1 U2: V → xC) (hG: 0<G.Yr)
   (hB: ∀ e,(G.targets e).Nonempty)
   (hrel: ∀ e y z,y∈G.targets e → z∈G.targets e →
    (U1 y-U1 (G.source e))*(U2 y-U2 (G.source e))=
    (U1 z-U1 (G.source e))*(U2 z-U2 (G.source e))):
   (Y3 G (fun x=>(U1 x:Sphere)) (fun x=>(U2 x:Sphere)) hG hB:
    zm (Expanded Sphere)) (ZB '' zEquationᶜ)=0∧
   (Y3 G (fun x=>(U1 x:Sphere)) (fun x=>(U2 x:Sphere)) hG hB:
    zm (Expanded Sphere)) (ZB '' wEquationᶜ)=0:=by
 have hzero (s: Set (Expanded xC))
    (hs: ∀ r,ZF G.Ye (fun e=>Yp (G.targets e)) r≠0 →
     zat G.source U1 U2 r∈s):
    (Y3 G (fun x=>(U1 x:Sphere)) (fun x=>(U2 x:Sphere)) hG hB:
     zm (Expanded Sphere)) (ZB '' sᶜ)=0:=by
   have hh: ∀ᵐ r ∂  YS (ZF G.Ye (fun e=>Yp (G.targets e)))
     (zat G.source (fun x=>(U1 x:Sphere)) (fun x=>(U2 x:Sphere))),
     r∉ZB '' sᶜ:=by
    apply finiteLaw_ae
    intro r hr
    rintro ⟨q,hq,hqe⟩
    have he: q=zat G.source U1 U2 r:=WY.injective hqe
    subst q
    exact hq (hs r hr)
   change (YS (ZF G.Ye (fun e=>Yp (G.targets e)))
    (zat G.source (fun x=>(U1 x:Sphere)) (fun x=>(U2 x:Sphere)))) (ZB '' sᶜ)=0
   simpa only [not_not,Set.ofPred_mem_eq] using ae_iff.mp hh
 constructor
 · apply hzero
   intro r hr
   have hm:=zez G hr
   exact hrel r.1 r.2.2.1 r.2.1 hm.2.1 hm.1
 · apply hzero
   intro r hr
   have hm:=zez G hr
   exact hrel r.1 r.2.2.2 r.2.1 hm.2.2 hm.1

end WeakPinned.Bounded

end OAI
end

section
namespace OAI

universe u1 u2

open MeasureTheory Filter Set
open scoped Topology
namespace WeakPinned.Bounded
local instance: zu Sphere:=borel Sphere
local instance: jt Sphere:=⟨rfl⟩
variable {V: ℕ → Type u1} {I: ℕ → Type u2} [∀ n,zk (V n)] [∀ n,zi (V n)] [∀ n,zk (I n)]

theorem graph_limit_impossible
  (G: ∀ n,Core.YF (V n) (I n)) (U1 U2: ∀ n,V n → xC)
  (hG: ∀ n,0<(G n).Yr) (hB: ∀ n e,((G n).targets e).Nonempty)
  (hn: ∀ n,2<=za (V n))
  (β1 β2: zj Sphere) (Q: zj (Qz Sphere))
  (R: zj (Expanded Sphere))
  [zR (β1:zm Sphere)] [zR (β2:zm Sphere)]
  (hα1: zv (fun n=>Y2 (fun x=>(U1 n x:Sphere)) (by have:=hn n;omega)) zG (𝓝 β1))
  (hα2: zv (fun n=>Y2 (fun x=>(U2 n x:Sphere)) (by have:=hn n;omega)) zG (𝓝 β2))
  (hQ: zv (fun n=>YX (G n) (fun x=>(U1 n x:Sphere))
   (fun x=>(U2 n x:Sphere)) (hG n) (hB n)) zG (𝓝 Q))
  (hR: zv (fun n=>Y3 (G n) (fun x=>(U1 n x:Sphere))
   (fun x=>(U2 n x:Sphere)) (hG n) (hB n)) zG (𝓝 R))
  (hd₁: ∀ f: C(Sphere,xR),zv (fun n=>YZ (G n).Ye (G n).targets
   (fun x=>f (U1 n x:Sphere))) zG (𝓝 0))
  (hd₂: ∀ f: C(Sphere,xR),zv (fun n=>YZ (G n).Ye (G n).targets
   (fun x=>f (U2 n x:Sphere))) zG (𝓝 0))
  (T: ℕ → xR) (hT: ∀ n,0<T n)
  (hdR: ∀ f: C(Sphere,xR),zv (fun n=>YZ ((G n).Yw (T n))
   ((G n).Yy (T n)) (fun x=>f (U1 n x:Sphere))) zG (𝓝 0))
  (ho: zv (fun n=>(G n).ZA (T n)) zG (𝓝 0))
  (M: xR) (hM: 0<=M) (hdom: ∀ n x y,(G n).YJ x y<=M*Yq.YG zb x y)
  (hrel: ∀ n e y z,y∈(G n).targets e → z∈(G n).targets e →
   (U1 n y-U1 n ((G n).source e))*(U2 n y-U2 n ((G n).source e))=
   (U1 n z-U1 n ((G n).source e))*(U2 n z-U2 n ((G n).source e))): False:=by
 let: zQ Sphere:=inferInstance
 let: zQ (Qz Sphere):=inferInstance
 let: zQ (Sphere × Sphere):=inferInstance
 let: zQ (Expanded Sphere):=inferInstance
 let S₁:=fun n x=>(U1 n x:Sphere)
 let S₂:=fun n x=>(U2 n x:Sphere)
 have zc9:=zb6 G S₁ S₂ hG hB hn j0 Jh β1 Q R hα1 hQ hR hd₁
 have zeg:=zb6 G S₁ S₂ hG hB hn JC jU β2 Q R hα2 hQ hR hd₂
 have he:=weak_map_eq
  (fun n=>Y3 (G n) (S₁ n) (S₂ n) (hG n) (hB n)) R
  (fun n=>YX (G n) (S₁ n) (S₂ n) (hG n) (hB n)) Q
  j0 Jh hR hQ
  (fun n=>expandedProbability_edge (G n) (S₁ n) (S₂ n) (hG n) (hB n))
 have hi:=incoming_limit G S₁ S₂ hG hB hn T hT β1 Q hα1 hQ hdR ho
 have hac:=edge_ac_limit G S₁ S₂ hG hB hn β1 β2 Q hα1 hα2 hQ M hM hdom
 have hz:=zd8 ZB WY
  (fun n=>Y3 (G n) (S₁ n) (S₂ n) (hG n) (hB n)) R hR
  zEquation zEquation_closed
  (fun n=>(zdn (G n) (U1 n) (U2 n) (hG n) (hB n) (hrel n)).1)
 have hw:=zd8 ZB WY
  (fun n=>Y3 (G n) (S₁ n) (S₂ n) (hG n) (hB n)) R hR
  wEquation wEquation_closed
  (fun n=>(zdn (G n) (U1 n) (U2 n) (hG n) (hB n) (hrel n)).2)
 exact no_sphere_expanded β1 β2 Q R he zc9 zeg hi hac.1 hac.2 hz hw

end WeakPinned.Bounded

end OAI
end

section
namespace OAI

universe u1 u2

open MeasureTheory Filter Set
open scoped Topology BigOperators
namespace WeakPinned.Bounded
local instance: zu Sphere:=borel Sphere
local instance: jt Sphere:=⟨rfl⟩
variable {V: ℕ → Type u1} {I: ℕ → Type u2} [∀ n,zk (V n)] [∀ n,zi (V n)] [∀ n,zk (I n)]

theorem normalized_graph_impossible
  (G: ∀ n,Core.YF (V n) (I n)) (zdQ zeH: ∀ n,V n → xC)
  (x₁ x₂: ∀ n,V n) (hu₁: ∀ n,zg (zdQ n)) (hu₂: ∀ n,zg (zeH n))
  (hG: ∀ n,0<(G n).Yr) (hB: ∀ n e,((G n).targets e).Nonempty)
  (hn: ∀ n,2<=za (V n))
  (hcard: zv (fun n=>(za (V n):xR)) zG zG)
  (C: xR) (hC: 0<=C) (zfL: ∀ n,QD (zdQ n)<=C) (zfM: ∀ n,QD (zeH n)<=C)
  (hx₁: ∀ n,(∑ y,QH (zdQ n) (x₁ n) y)<=C*(za (V n):xR))
  (hx₂: ∀ n,(∑ y,QH (zeH n) (x₂ n) y)<=C*(za (V n):xR))
  (hd₁: ∀ f: C(Sphere,xR),zv (fun n=>YZ (G n).Ye (G n).targets
   (fun x=>f ((zdQ n x-zdQ n (x₁ n)):Sphere))) zG (𝓝 0))
  (hd₂: ∀ f: C(Sphere,xR),zv (fun n=>YZ (G n).Ye (G n).targets
   (fun x=>f ((zeH n x-zeH n (x₂ n)):Sphere))) zG (𝓝 0))
  (T: ℕ → xR) (hT: ∀ n,0<T n)
  (hdR: ∀ f: C(Sphere,xR),zv (fun n=>YZ ((G n).Yw (T n))
   ((G n).Yy (T n)) (fun x=>f ((zdQ n x-zdQ n (x₁ n)):Sphere))) zG (𝓝 0))
  (ho: zv (fun n=>(G n).ZA (T n)) zG (𝓝 0))
  (M: xR) (hM: 0<=M) (hdom: ∀ n x y,(G n).YJ x y<=M*Yq.YG zb x y)
  (hrel: ∀ n e y z,y∈(G n).targets e → z∈(G n).targets e →
   (zdQ n y-zdQ n ((G n).source e))*(zeH n y-zeH n ((G n).source e))=
   (zdQ n z-zdQ n ((G n).source e))*(zeH n z-zeH n ((G n).source e))): False:=by
 let: zQ Sphere:=inferInstance
 let: zQ (Qz Sphere):=inferInstance
 let: zQ (Sphere × Sphere):=inferInstance
 let: zQ (Expanded Sphere):=inferInstance
 let: TopologicalSpace (zj Sphere):=inferInstance
 let: TopologicalSpace (zj (Qz Sphere)):=inferInstance
 let: TopologicalSpace (zj (Expanded Sphere)):=inferInstance
 let: CompactSpace (Qz Sphere):=inferInstance
 let: CompactSpace (Expanded Sphere):=inferInstance
 let: CompactSpace (zj Sphere):=inferInstance
 let: CompactSpace (zj (Qz Sphere)):=inferInstance
 let: CompactSpace (zj (Expanded Sphere)):=inferInstance
 let U1:=fun n x=>zdQ n x-zdQ n (x₁ n)
 let U2:=fun n x=>zeH n x-zeH n (x₂ n)
 let α₁:=fun n=>Y2 (fun x=>(U1 n x:Sphere)) (by have:=hn n;omega)
 let α₂:=fun n=>Y2 (fun x=>(U2 n x:Sphere)) (by have:=hn n;omega)
 let Qn:=fun n=>YX (G n) (fun x=>(U1 n x:Sphere))
  (fun x=>(U2 n x:Sphere)) (hG n) (hB n)
 let Rn:=fun n=>Y3 (G n) (fun x=>(U1 n x:Sphere))
  (fun x=>(U2 n x:Sphere)) (hG n) (hB n)
 let L:=fun n=>(α₁ n,α₂ n,Qn n,Rn n)
 obtain ⟨l,_,φ,hφ,hl⟩ :=isCompact_univ.tendsto_subseq (fun n=>mem_univ (L n))
 have ha₁: zv (α₁ ∘ φ) zG (𝓝 l.1):=Jh.tendsto l |>.comp hl
 have ha₂: zv (α₂ ∘ φ) zG (𝓝 l.2.1):=
  (Jh.comp jU).tendsto l |>.comp hl
 have hq: zv (Qn ∘ φ) zG (𝓝 l.2.2.1):=
  (Jh.comp (jU.comp jU)).tendsto l |>.comp hl
 have hr: zv (Rn ∘ φ) zG (𝓝 l.2.2.2):=
  (jU.comp (jU.comp jU)).tendsto l |>.comp hl
 let: zR (l.1:zm Sphere):=zas
  (fun n=>zdQ (φ n)) (fun n=>x₁ (φ n)) (fun n=>hu₁ (φ n)) (fun n=>hn (φ n))
  (hcard.comp hφ.tendsto_atTop) C hC (fun n=>zfL (φ n)) (fun n=>hx₁ (φ n)) l.1 ha₁
 let: zR (l.2.1:zm Sphere):=zas
  (fun n=>zeH (φ n)) (fun n=>x₂ (φ n)) (fun n=>hu₂ (φ n)) (fun n=>hn (φ n))
  (hcard.comp hφ.tendsto_atTop) C hC (fun n=>zfM (φ n)) (fun n=>hx₂ (φ n)) l.2.1 ha₂
 apply graph_limit_impossible (fun n=>G (φ n)) (fun n=>U1 (φ n)) (fun n=>U2 (φ n))
  (fun n=>hG (φ n)) (fun n=>hB (φ n)) (fun n=>hn (φ n))
  l.1 l.2.1 l.2.2.1 l.2.2.2 ha₁ ha₂ hq hr
  (fun f=>(hd₁ f).comp hφ.tendsto_atTop) (fun f=>(hd₂ f).comp hφ.tendsto_atTop)
  (T ∘ φ) (fun n=>hT (φ n)) (fun f=>(hdR f).comp hφ.tendsto_atTop)
  (ho.comp hφ.tendsto_atTop) M hM (fun n=>hdom (φ n))
 intro n e y z hy hz
 simpa only [U1,U2,qi] using hrel (φ n) e y z hy hz

end WeakPinned.Bounded

end OAI
end

section
namespace OAI

universe u1 u2 u3 u4

open MeasureTheory Filter
open scoped Topology BigOperators
namespace WeakPinned.Bounded
open Yn Zi Yq NumberField

lemma zbM (x w: ℕ → xR) (C: xR)
  (hx: ∀ n,0<=x n) (hw: ∀ n,0<=w n) (hC: ∀ n,w n<=C)
  (ht: zv (fun n=>x n/(w n+1)) zG (𝓝 0)):
  zv x zG (𝓝 0):=by
 apply qN hx _ (by simpa only [mul_zero] using zX.mul ht (a:=C+1))
 intro n
 have hp: 0<w n+1:=by linarith [hw n]
 calc
  x n=(w n+1)*(x n/(w n+1)):=by field_simp
  _<=(C+1)*(x n/(w n+1)):=
   zs (by linarith [hC n]) (div_nonneg (hx n) hp.le)

variable {P: Type u1} [zk P] [zi P]
variable {K: Type u2} [Field K] [zD K]

lemma massEval_add (q r: zd P → xR) (d d' : Yi P):
  Zd (fun C=>q C+r C) d d'=Zd q d d'+Zd r d d' :=by
 simp only [Zd,Ya,mul_add,zh]
 ring

omit [zD K] in
lemma archMean_mass_add (Z1 Z2: P → K) (Yc: zg Z1) (Yd: zg Z2)
  (hn: 2<=za P) (q r: zd P → xR) (v: zC K):
  ZR Z1 Z2 (Zd (fun C=>q C+r C)) v=
   ZR Z1 Z2 (Zd q) v+ZR Z1 Z2 (Zd r) v:=by
 unfold ZR
 simp only [massEval_add]
 exact integral_add (ZZ Z1 Z2 Yc Yd hn q v)
  (ZZ Z1 Z2 Yc Yd hn r v)

omit [zD K] in
lemma archMean_mass_swap (Z1 Z2: P → K) (q: zd P → xR) (v: zC K):
  ZR Z2 Z1 (Zd q) v=ZR Z1 Z2 (Zd q) v:=by
 unfold ZR
 congr 1
 funext ω
 exact add_comm _ _

omit [zD K] in
lemma archMean_scale_swap (Z1 Z2: P → K) (v: zC K):
   ZR Z2 Z1 Qb v=ZR Z1 Z2 Qb v:=by
 unfold ZR
 congr 1
 funext ω
 simp only [Qb,Zd,Z6]
 congr 1
 · exact add_comm _ _
 · apply ze rfl
   intro x _
   rw [add_comm ((arch Z2 v ω).Yh x)]

omit [zi P] in
lemma weightedIntegral_add (m q r: zd P → xR):
  Ya m (fun C=>q C+r C)=Ya m q+Ya m r:=by
 simp only [Ya,mul_add,zh]

variable {V: ℕ → Type u3} {L: ℕ → Type u4} [∀ n,zk (V n)] [∀ n,zi (V n)]
 [∀ n,Field (L n)] [∀ n,zD (L n)]

lemma bounded_place_selection (Z1 Z2: ∀ n,V n → L n)
   (Yc: ∀ n,zg (Z1 n)) (Yd: ∀ n,zg (Z2 n))
   (hn: ∀ n,2<=za (V n)) (q r: ∀ n,zd (V n) → xR)
   (hq: ∀ n C,0<=q n C) (hr: ∀ n C,0<=r n C)
   (C: xR) (hC: 0<=C)
   (hscale: ∀ n,YB (Z1 n) (Z2 n) (Yc n) (Yd n)+
    Yv (Z1 n) (Z2 n) (Yc n) (Yd n)<=C)
   (hqt: zv (fun n=>Ya (totalMass (Z1 n) (Z2 n) (Yc n) (Yd n)) (q n)) zG (𝓝 0))
   (hrt: zv (fun n=>Ya (totalMass (Z1 n) (Z2 n) (Yc n) (Yd n)) (r n)) zG (𝓝 0)):
   ∃ v: ∀ n,zC (L n),
    (∀ n,ZR (Z1 n) (Z2 n) Qb (v n)<=2*C+1)∧
    zv (fun n=>ZR (Z1 n) (Z2 n) (Zd (q n)) (v n)) zG (𝓝 0)∧
    zv (fun n=>ZR (Z1 n) (Z2 n) (Zd (r n)) (v n)) zG (𝓝 0):=by
 let m:=fun n=>totalMass (Z1 n) (Z2 n) (Yc n) (Yd n)
 let ε:=fun n=>Ya (m n) (q n)+Ya (m n) (r n)+1/((n:xR)+1)
 have hq0 (n): 0<=Ya (m n) (q n):=
   zq (fun D _=>mul_nonneg (Y4 _ _ _ _ _) (hq n D))
 have hr0 (n): 0<=Ya (m n) (r n):=
   zq (fun D _=>mul_nonneg (Y4 _ _ _ _ _) (hr n D))
 have he (n): 0<ε n:=by
   have hh: 0<1/((n:xR)+1):=by positivity
   dsimp only [ε]
   linarith [hq0 n,hr0 n]
 have het: zv ε zG (𝓝 0):=by
   have hi: zv (fun n: ℕ=>1/((n:xR)+1)) zG (𝓝 0):=by
    simpa only [one_div,jk] using JS.comp (qS _ _ jz)
   simpa only [add_zero] using (hqt.add hrt).add hi
 have hs (n):=select_arch (Z1 n) (Z2 n) (Yc n) (Yd n) (hn n)
   (fun D=>q n D+r n D) (fun D=>add_nonneg (hq n D) (hr n D)) C (ε n) hC (he n) (hscale n)
   (by rw [weightedIntegral_add]; dsimp [ε,m]; linarith [show 0<=1/((n:xR)+1) by positivity])
 choose v hvscale hv using hs
 have hvq (n): 0<=ZR (Z1 n) (Z2 n) (Zd (q n)) (v n):=
   zbN _ _ _ (zaH _ (hq n)) _
 have hvr (n): 0<=ZR (Z1 n) (Z2 n) (Zd (r n)) (v n):=
   zbN _ _ _ (zaH _ (hr n)) _
 have hsum (n):=hv n
 simp only [archMean_mass_add _ _ (Yc _) (Yd _) (hn _)] at hsum
 refine ⟨v,hvscale,?_,?_⟩
 · apply qN hvq _ (by simpa only [mul_zero] using het.const_mul 2)
   intro n
   linarith [hsum n,hvr n]
 · apply qN hvr _ (by simpa only [mul_zero] using het.const_mul 2)
   intro n
   linarith [hsum n,hvq n]

lemma power_fraction_rate (n: ℕ → xR) (hn: ∀ j,0<n j)
  (ht: zv n zG zG) (c: xR) (hc: 0<c):
  zv (fun j=>(n j)^(1-c)/n j) zG (𝓝 0):=by
 have hh:=(JR hc).comp ht
 convert hh using 1
 funext j
 rw [show 1-c=1+(-c) by ring,qW (hn j),Jv]
 simp only [Wa]
 exact mul_div_cancel_left₀ _ (hn j).ne'

end WeakPinned.Bounded

end OAI
end

section
namespace OAI

universe u1 u2 u3

open Filter MeasureTheory
open scoped Topology BigOperators
namespace WeakPinned
open Bounded Zi Yq Yn NumberField

variable {V: ℕ → Type u1} {I: ℕ → Type u2} {K: ℕ → Type u3} [∀ j,zk (V j)] [∀ j,zk (I j)] [∀ j,zi (V j)]
 [∀ j,Field (K j)] [∀ j,zD (K j)]
variable (G: ∀ j,Core.YF (V j) (I j)) (θ γ c: xR) (η: ℕ → xR)
 (Z1 Z2: ∀ j,V j → K j) (Yc: ∀ j,zg (Z1 j)) (Yd: ∀ j,zg (Z2 j))

theorem arithmetic_no_bounded (hθ: 0<θ) (hγ: 0<γ) (hγ1: γ<1) (hc: 0<c) (hcγ: c<γ)
  (hn: zv (fun j=>(za (V j):xR)) zG zG)
  (hη: zv η zG (𝓝 0)) (hη0: ∀ j,0<=η j) (hηb: ∀ j,η j<=θ/2)
  (hG: ∀ j,Ys (V j) (I j) (G j) θ γ c (η j))
  (t: ∀ j,I j → K j) (ht: ∀ j e y,y∈(G j).targets e →
   (Z1 j ((G j).source e)-Z1 j y)*(Z2 j ((G j).source e)-Z2 j y)=t j e)
  (C: xR) (hC: 0<=C) (hscale: ∀ j,YB (Z1 j) (Z2 j) (Yc j) (Yd j)+
   Yv (Z1 j) (Z2 j) (Yc j) (Yd j)<=C): False:=by
 let n:=fun j=>(za (V j):xR)
 let T:=fun j=>n j^(1-c)
 let S:=fun j=>n j^γ
 let q:=fun j=>Yk (G j).Ye (G j).targets (T j)
 let r:=fun j=>Yk ((G j).Yw (S j)) ((G j).Yy (S j)) (T j)
 have hq (j D): 0<=q j D:=Zf _ _ _ (G j).YL D
 have hr (j D): 0<=r j D:=Zf _ _ _ ((G j).Qh _) D
 have h2 (j): 2<=za (V j):=(hG j).card_ge
 have hn2 (j): (2:xR)<=n j:=by dsimp only [n]; exact_mod_cast h2 j
 have hn0 (j): 0<n j:=by linarith [hn2 j]
 have hpos (j): 0<(G j).Yr:=(hG j).W4 (by linarith [hηb j])
 have hdom (j x y):=(hG j).zbR hθ (hηb j) x y
 have hT (j): 1<=T j:=wJ (by linarith [hn2 j]) (by linarith)
 have hS (j): 1<S j:=Real.one_lt_rpow (by linarith [hn2 j]) hγ
 have hSn (j): S j<=n j:=by
  simpa only [Jv] using z7 (show 1<=n j by linarith [hn2 j]) hγ1.le
 have hB (j e): 2<=((G j).targets e).card:=by
  have hh:=(hS j).trans ((hG j).fiber e)
  exact_mod_cast hh
 have hR (j y): 2<=((G j).Yy (S j) y).card:=by
  have hh:=(hS j).trans_le ((G j).zbf (S j) (hSn j) y)
  exact_mod_cast hh
 have hvar:=Qx G θ γ c η Z1 Z2 Yc Yd hθ hγ hγ1 hcγ hn hη hη0 hηb hG t ht
 let W:=fun j=>YB (Z1 j) (Z2 j) (Yc j) (Yd j)+Yv (Z1 j) (Z2 j) (Yc j) (Yd j)
 have hW (j): 0<=W j:=add_nonneg (ZK _ _ _ _) (Ze _ _ _ _)
 have hf0 (j): 0<=zaJ G c Z1 Z2 Yc Yd j:=
  zq (fun D _=>mul_nonneg (Y4 _ _ _ _ D) (hq j D))
 have hr0 (j): 0<=zer G γ c Z1 Z2 Yc Yd j:=
  zq (fun D _=>mul_nonneg (Y4 _ _ _ _ D) (hr j D))
 have hft:=zbM _ W C hf0 hW hscale hvar.1
 have hrt:=zbM _ W C hr0 hW hscale hvar.2
 obtain ⟨v,hv,hvf,hvr⟩ :=bounded_place_selection Z1 Z2 Yc Yd h2 q r hq hr C hC hscale hft hrt
 let zfK:=fun j x=>(v j).embedding (Z1 j x)
 let zfS:=fun j x=>(v j).embedding (Z2 j x)
 have hz₁ (j): zg (zfK j):=(v j).embedding.injective.comp (Yc j)
 have hz₂ (j): zg (zfS j):=(v j).embedding.injective.comp (Yd j)
 let zdQ:=fun j=>W9 (zfK j)
 let zeH:=fun j=>W9 (zfS j)
 let D: xR:=4*(2*C+1)+8
 have hD: 0<=D:=by dsimp [D]; positivity
 have zfL (j): QD (zdQ j)<=D:=by
  rw [zdP _ (hz₁ j) (h2 j)]
  exact (zcz (Z1 j) (Z2 j) (Yc j) (Yd j) (h2 j) (v j)).trans (by dsimp [D]; linarith [hv j])
 have zfM (j): QD (zeH j)<=D:=by
  rw [zdP _ (hz₂ j) (h2 j)]
  have hh:=zcz (Z2 j) (Z1 j) (Yd j) (Yc j) (h2 j) (v j)
  rw [archMean_scale_swap] at hh
  exact hh.trans (by dsimp [D]; linarith [hv j])
 choose x₁ hx₁ using (fun j=>zfW (zdQ j) D (h2 j) (zfL j))
 choose x₂ hx₂ using (fun j=>zfW (zeH j) D (h2 j) (zfM j))
 have hsmall:=power_fraction_rate n hn0 hn c hc
 let m1:=fun j=>YR (Z5 (zfK j))
 let m2:=fun j=>YR (Z5 (zfS j))
 have hd₁:=zaO Z1 Z2 Yc Yd v m1 (fun j=> -zdQ j (x₁ j))
  (fun j=>(G j).Ye) (fun j=>(G j).targets) T (2/θ) h2 hT (by positivity)
  (fun j=>(G j).YL) (fun j=>(G j).Zn (hpos j) |>.le) hB
  (fun j=>(G j).zbe _ (hdom j) (h2 j)) hvf hsmall
 have hvf₂: zv (fun j=>ZR (Z2 j) (Z1 j) (Zd (q j)) (v j)) zG (𝓝 0):=by
  simpa only [archMean_mass_swap] using hvf
 have hd₂:=zaO Z2 Z1 Yd Yc v m2 (fun j=> -zeH j (x₂ j))
  (fun j=>(G j).Ye) (fun j=>(G j).targets) T (2/θ) h2 hT (by positivity)
  (fun j=>(G j).YL) (fun j=>(G j).Zn (hpos j) |>.le) hB
  (fun j=>(G j).zbe _ (hdom j) (h2 j)) hvf₂ hsmall
 have hdR:=zaO Z1 Z2 Yc Yd v m1 (fun j=> -zdQ j (x₁ j))
  (fun j=>(G j).Yw (S j)) (fun j=>(G j).Yy (S j)) T (2/θ) h2 hT (by positivity)
  (fun j=>(G j).Qh _) (fun j=>(G j).zbQ _ (hpos j)) hR
  (fun j=>(G j).zdh _ _ (hdom j) (h2 j)) hvr hsmall
 apply normalized_graph_impossible G zdQ zeH x₁ x₂
  (fun j=>zcu _ (hz₁ j)) (fun j=>zcu _ (hz₂ j))
  hpos (fun j e=>z9.mp (by have:=hB j e; omega)) h2 hn D hD zfL zfM hx₁ hx₂
  (by simpa only [Jy,zdQ,W9,zfK,m1] using hd₁)
  (by simpa only [Jy,zeH,W9,zfS,m2] using hd₂)
  S (fun j=>jx (hn0 j) γ)
  (by simpa only [Jy,zdQ,W9,zfK,m1] using hdR)
  (zfx G θ γ c η hθ hγ1 hηb hn hG) (2/θ) (by positivity) hdom
 intro j e y z hy hz
 have he:=(ht j e y hy).trans (ht j e z hz).symm
 have hem:=congrArg (v j).embedding he
 simp only [map_mul,map_sub] at hem
 dsimp only [zdQ,zeH,W9,zfK,zfS]
 linear_combination (zB (YR (Z5 (zfK j))):xC)*
  (zB (YR (Z5 (zfS j))):xC)*hem

end WeakPinned

end OAI
end

section
namespace OAI

universe u1 u2 u3

section
open Filter
open scoped Topology
namespace WeakPinned

lemma sequence_bounded_subsequence (W: ℕ → xR) (hW: ¬zv W zG zG)
  (p: ℕ → Prop) (hp: ∀ᶠ n in zG,p n):
  ∃ (φ: ℕ → ℕ) (C: xR),zv φ zG zG∧0<=C∧ ∀ n,W (φ n)<=C∧p (φ n):=by
 rw [tendsto_atTop] at hW
 push Not at hW
 obtain ⟨C,hC⟩ :=hW
 obtain ⟨φ,hφ,hφC⟩ :=exists_seq_forall_of_frequently (hC.and_eventually hp)
 exact ⟨φ,max C 0,hφ,j2 _ _,fun n=>⟨(hφC n).1.le.trans (Jn _ _),(hφC n).2⟩⟩

end WeakPinned

end
open Filter
open scoped Topology
namespace WeakPinned
open Zi

variable {V: ℕ → Type u1} {I: ℕ → Type u2} {K: ℕ → Type u3} [∀ j,zk (V j)] [∀ j,zk (I j)] [∀ j,zi (V j)]
 [∀ j,Field (K j)] [∀ j,zD (K j)]


theorem arithmetic_sequence_impossible
   (G: ∀ j,Core.YF (V j) (I j)) (θ γ c: xR) (η: ℕ → xR)
   (Z1 Z2: ∀ j,V j → K j) (Yc: ∀ j,zg (Z1 j)) (Yd: ∀ j,zg (Z2 j))
   (hθ: 0<θ) (hγ: 0<γ) (hγ1: γ<1) (hc: 0<c) (hcγ: c<γ)
   (hn: zv (fun j=>(za (V j):xR)) zG zG)
   (hη: zv η zG (𝓝 0)) (hη0: ∀ j,0<=η j) (hηb: ∀ j,η j<=θ/2)
   (hG: ∀ j,Ys (V j) (I j) (G j) θ γ c (η j))
   (t: ∀ j,I j → K j) (ht: ∀ j e y,y∈(G j).targets e →
    (Z1 j ((G j).source e)-Z1 j y)*(Z2 j ((G j).source e)-Z2 j y)=t j e): False:=by
 let W:=fun j=>YB (Z1 j) (Z2 j) (Yc j) (Yd j)
 let A:=fun j=>Yv (Z1 j) (Z2 j) (Yc j) (Yd j)
 by_cases htop: zv W zG zG
 · exact arithmetic_no_unbounded G θ γ c η Z1 Z2 Yc Yd hθ hγ hγ1 hc hcγ hn hη hη0 hηb hG t ht htop
 have hcomp:=QG G θ γ c η Z1 Z2 Yc Yd hθ hγ hγ1 hcγ hn hη hη0 hηb hG t ht
 obtain ⟨φ,C,hφ,hC,hbound⟩ :=sequence_bounded_subsequence W htop
   (fun j=>A j<=(64+8/θ)*(W j+1)) hcomp
 apply arithmetic_no_bounded (fun j=>G (φ j)) θ γ c (η ∘ φ)
   (fun j=>Z1 (φ j)) (fun j=>Z2 (φ j)) (fun j=>Yc (φ j)) (fun j=>Yd (φ j))
   hθ hγ hγ1 hc hcγ (hn.comp hφ) (hη.comp hφ) (fun j=>hη0 (φ j)) (fun j=>hηb (φ j))
   (fun j=>hG (φ j)) (fun j=>t (φ j)) (fun j=>ht (φ j))
   (C+(64+8/θ)*(C+1)) (by positivity)
 intro j
 change W (φ j)+A (φ j)<=_
 have hA:=(hbound j).2.trans (zc
   (show W (φ j)+1<=C+1 by linarith [(hbound j).1]) (by positivity: 0<=64+8/θ))
 linarith [(hbound j).1]

end WeakPinned

end OAI
end

section
namespace OAI

universe u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11

namespace WeakPinned
open Filter
open scoped Topology BigOperators

theorem graph_sequence_of_failure (hfail: ¬ MainStatement):
  ∃ c s γ: xR,0<c∧c<γ∧γ<s∧s<1∧0<Z1 s∧
   ∃ (P: ℕ → zd Plane) (C: ∀ j,zd (P j)),
    (∀ j,j<(C j).card)∧
    ∀ j,Ys (C j) ((Yg (P j) s).zc1 (ZW s (P j).card) (C j))
     (Ql (P j) s (C j)) (Z1 s) γ c (Z1 s/(j+2)):=by
 classical
 obtain ⟨c,s,γ,hc,hc3,hcs,hs,hcγ,hγs,hct,hθ⟩ :=extremal_parameters hfail
 have hcrit:=zeO hfail
 have hsc: (1-c)*YO<s:=(j2 _ _).trans_lt hcs
 have hc1: c<1:=by linarith
 have hγ0: 0<γ:=hc.trans hcγ
 have hex (j: ℕ):=arbitrarily_large_graph hfail hγ0 hγs hc hc1 hsc hct
  (Z1 s/(j+2)) (div_pos hθ (by positivity)) j
 choose P C hC hG using hex
 exact ⟨c,s,γ,hc,hcγ,hγs,hs.trans_le hcrit,hθ,P,C,hC,hG⟩

lemma graph_card_tendsto {P: ℕ → zd Plane} {C: ∀ j,zd (P j)}
  (hC: ∀ j,j<(C j).card): zv (fun j=>(C j).card) zG zG:=
 tendsto_atTop_mono (fun j=>(hC j).le) tendsto_id

lemma graph_error_tendsto (θ: xR): zv (fun j: ℕ=>θ/((j:xR)+2)) zG (𝓝 0):=by
 have ht: zv (fun j: ℕ=>(j:xR)+2) zG zG:=qS _ _ jz
 exact zX.div_atTop ht

end WeakPinned

namespace WeakPinned.Transfer
open MvPolynomial

theorem equations {ι: Type u1} [Finite ι]
  (S: Set (MvPolynomial ι ℚ)) (x: ι → xC)
  (hx: ∀ p ∈ S,aeval x p=0):
  ∃ y: ι → AlgebraicClosure ℚ,∀ p ∈ S,aeval y p=0:=by
 let I: Ideal (MvPolynomial ι ℚ):=vanishingIdeal ℚ {x}
 have hI: I≠ ⊤ :=by
  intro h
  have h1: (1: MvPolynomial ι ℚ) ∈ I:=by rw [h]; trivial
  have hz:=(mem_vanishingIdeal_singleton_iff x 1).mp h1
  simp at hz
 obtain ⟨M,hM,hIM⟩ :=Ideal.exists_le_maximal I hI
 obtain ⟨y,hy⟩ :=eq_vanishingIdeal_singleton_of_isMaximal (AlgebraicClosure ℚ) hM
 refine ⟨y,fun p hp=> ?_⟩
 apply (mem_vanishingIdeal_singleton_iff y p).mp
 rw [← hy]
 exact hIM ((mem_vanishingIdeal_singleton_iff x p).mpr (hx p hp))

theorem equations_and_inequations {ι: Type u2} [Finite ι]
   (S: Set (MvPolynomial ι ℚ)) (T: zd (MvPolynomial ι ℚ)) (x: ι → xC)
   (hx: ∀ p ∈ S,aeval x p=0) (hT: ∀ p ∈ T,aeval x p≠0):
   ∃ y: ι → AlgebraicClosure ℚ,
     (∀ p ∈ S,aeval y p=0)∧(∀ p ∈ T,aeval y p≠0):=by
 let q: MvPolynomial ι ℚ:= ∏ p ∈ T,p
 let r: MvPolynomial (Option ι) ℚ:=X none*rename some q - 1
 let S' : Set (MvPolynomial (Option ι) ℚ):=(rename some) '' S ∪ {r}
 let x' : Option ι → xC:=fun j=>j.elim (aeval x q)⁻¹ x
 have hq: aeval x q≠0:=by
   simpa [q] using ql.mpr hT
 have hl (p: MvPolynomial ι ℚ): aeval x' (rename some p)=aeval x p:=by
   simp [aeval_rename,jk,x']
 have hx' : ∀ p ∈ S',aeval x' p=0:=by
   intro p hp
   rcases hp with ⟨p,hp,rfl⟩ | rfl
   · rw [hl]
     exact hx p hp
   · simp [r,hl,x',hq]
 obtain ⟨y',hy'⟩ :=equations S' x' hx'
 let y: ι → AlgebraicClosure ℚ:=fun i=>y' (some i)
 have hl' (p: MvPolynomial ι ℚ): aeval y' (rename some p)=aeval y p:=by
   simp [aeval_rename,jk,y]
 refine ⟨y,?_,?_⟩
 · intro p hp
   rw [← hl']
   exact hy' _ (Wd ⟨p,hp,rfl⟩)
 · have hr:=hy' r (qY rfl)
   have hq' : aeval y q≠0:=by
     intro hz
     simp [r,hl',hz] at hr
   have hprod: (∏ p ∈ T,aeval y p)≠0:=by simpa [q] using hq'
   exact ql.mp hprod

theorem numberField_pattern {ι: Type u3} [Finite ι]
   (S: Set (MvPolynomial ι ℚ)) (T: zd (MvPolynomial ι ℚ)) (x: ι → xC)
   (hx: ∀ p ∈ S,aeval x p=0) (hT: ∀ p ∈ T,aeval x p≠0):
   ∃ K: IntermediateField ℚ (AlgebraicClosure ℚ),zD K∧
    ∃ y: ι → K,(∀ p ∈ S,aeval y p=0)∧(∀ p ∈ T,aeval y p≠0):=by
 obtain ⟨y,hy,hTy⟩ :=equations_and_inequations S T x hx hT
 let K:=IntermediateField.adjoin ℚ (wQ y)
 have: Finite (wQ y):=(Set.finite_range y).to_subtype
 have: Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ):=AlgebraicClosure.isAlgebraic ℚ
 have: Algebra.IsIntegral ℚ (AlgebraicClosure ℚ):=Algebra.IsAlgebraic.isIntegral
 have hfd: FiniteDimensional ℚ K:=
   IntermediateField.finiteDimensional_adjoin (fun z _=>Algebra.IsIntegral.isIntegral z)
 have hnf: zD K:= { to_charZero:=inferInstance,to_finiteDimensional:=hfd }
 let z: ι → K:=fun i=>⟨y i,IntermediateField.subset_adjoin ℚ (wQ y) ⟨i,rfl⟩⟩
 have he (p: MvPolynomial ι ℚ): K.val (aeval z p)=aeval y p:=
   comp_aeval_apply z K.val p
 refine ⟨K,hnf,z,?_,?_⟩
 · intro p hp
   apply K.val.injective
   change K.val (aeval z p)=K.val 0
   rw [he,map_zero,hy p hp]
 · intro p hp hz
   apply hTy p hp
   rw [← he,hz,map_zero]

theorem numberField_zero_pattern {ι: Type u4} [Finite ι]
   (T: zd (MvPolynomial ι ℚ)) (x: ι → xC):
   ∃ K: IntermediateField ℚ (AlgebraicClosure ℚ),zD K∧
    ∃ y: ι → K,∀ p ∈ T,aeval y p=0 ↔ aeval x p=0:=by
 classical
 let S: Set (MvPolynomial ι ℚ):= {p | p ∈ T∧aeval x p=0}
 let U:=T.filter (fun p=>aeval x p≠0)
 obtain ⟨K,hK,y,hy,hUy⟩ :=numberField_pattern S U x
   (fun _ hp=>hp.2) (fun p hp=>(zp.mp hp).2)
 refine ⟨K,hK,y,fun p hp=>⟨?_,?_⟩⟩
 · intro h
   by_contra h'
   exact hUy p (zp.mpr ⟨hp,h'⟩) h
 · intro h
   exact hy p ⟨hp,h⟩

abbrev Plane:=EuclideanSpace xR (Fin 2)

abbrev zfB (ι: Type u5):=Option (Bool × ι)

def zfJ (b: Bool) (z: Plane): xC:=
 if b then ⟨z 0,-z 1⟩ else ⟨z 0,z 1⟩

def Q6 {ι: Type u6} (x: ι → Plane): zfB ι → xC:=
 fun j=>j.elim wp (fun bi=>zfJ bi.1 (x bi.2))

def zdt {ι: Type u7} (a b: ι): MvPolynomial (zfB ι) ℚ:=
 (X (some (false,a)) - X (some (false,b)))*
 (X (some (true,a)) - X (some (true,b)))

lemma zcw {ι: Type u8} (x: ι → Plane) (a b: ι):
  aeval (Q6 x) (zdt a b)=((dist (x a) (x b)) ^ 2: xR):=by
 simp only [zdt,map_mul,map_sub,aeval_X,Q6,
  Option.elim_some,zfJ,Bool.false_eq_true,reduceIte]
 rw [EuclideanSpace.dist_sq_eq]
 simp only [Fin.sum_univ_two,J1,sq_abs]
 apply Complex.ext<;>simp [-Complex.ofReal_pow]<;>ring

theorem planar_factor_model {ι: Type u9} [Finite ι]
   (x: ι → Plane) (hx: zg x):
   ∃ K: IntermediateField ℚ (AlgebraicClosure ℚ),zD K∧
    ∃ (ii: K) (Z1 Z2: ι → K),ii ^ 2= -1∧
     zg Z1∧zg Z2∧
     ∀ a b c d,(Z1 a - Z1 b)*(Z2 a - Z2 b)=
      (Z1 c - Z1 d)*(Z2 c - Z2 d) ↔ dist (x a) (x b)=dist (x c) (x d):=by
 classical
 let:=WA ι
 let D:= @zdt ι
 let root: MvPolynomial (zfB ι) ℚ:=X none ^ 2+1
 let pairs:=zb.image (fun t: ι × ι=>D t.1 t.2)
 let quadruples:=zb.image (fun t: (ι × ι) × (ι × ι)=>
   D t.1.1 t.1.2 - D t.2.1 t.2.2)
 let T:=pairs ∪ quadruples ∪ {root}
 obtain ⟨K,hK,y,hy⟩ :=numberField_zero_pattern T (Q6 x)
 let Z1: ι → K:=fun a=>y (some (false,a))
 let Z2: ι → K:=fun a=>y (some (true,a))
 have he (a b: ι): aeval y (D a b)=(Z1 a - Z1 b)*(Z2 a - Z2 b):=by
   simp [D,zdt,Z1,Z2]
 have hp (a b: ι): D a b ∈ T:=by
   apply JN.mpr
   left
   apply JN.mpr
   left
   exact zL.mpr ⟨(a,b),zJ _,rfl⟩
 have h0 (a b: ι): (Z1 a - Z1 b)*(Z2 a - Z2 b)=0 ↔ a=b:=by
   rw [← he,hy _ (hp a b),zcw]
   simp [hx.eq_iff]
 have hdist (a b c d: ι): D a b - D c d ∈ T:=by
   apply JN.mpr
   left
   apply JN.mpr
   right
   exact zL.mpr ⟨((a,b),(c,d)),zJ _,rfl⟩
 have hroot: y none ^ 2+1=0:=by
   have hm: root ∈ T:=JN.mpr (qY (zd.mem_singleton_self _))
   have hc: aeval (Q6 x) root=0:=by
    simp [root,Q6,Complex.I_sq]
   simpa [root] using (hy root hm).mpr hc
 refine ⟨K,hK,y none,Z1,Z2,eq_neg_of_add_eq_zero_left hroot,?_,?_,?_⟩
 · intro a b hab
   apply (h0 a b).mp
   rw [hab,sub_self,zero_mul]
 · intro a b hab
   apply (h0 a b).mp
   rw [hab,sub_self,mul_zero]
 · intro a b c d
   rw [← he,← he]
   have h:=hy _ (hdist a b c d)
   rw [map_sub,Wb,map_sub,Wb,zcw,
    zcw,Complex.ofReal_inj] at h
   exact h.trans (sq_eq_sq₀ dist_nonneg dist_nonneg)

end WeakPinned.Transfer

namespace WeakPinned
open scoped BigOperators

theorem core_arithmetic_model (P: zd Plane) (s: xR) (C: zd P)
   (hne: ∀ e,((Ql P s C).targets e).Nonempty):
   ∃ K: IntermediateField ℚ (AlgebraicClosure ℚ),zD K∧
    ∃ (ii: K) (Z1 Z2: C → K) (t: (Yg P s).zc1 (ZW s P.card) C → K),
     ii^2= -1∧zg Z1∧zg Z2∧
     (∀ e,t e≠0)∧
     (∀ e y,y ∈ (Ql P s C).targets e →
      (Z1 ((Ql P s C).source e)-Z1 y)*(Z2 ((Ql P s C).source e)-Z2 y)=t e)∧
     (∀ a b c d: C,(Z1 a-Z1 b)*(Z2 a-Z2 b)=(Z1 c-Z1 d)*(Z2 c-Z2 d) ↔
      dist a.val.val b.val.val=dist c.val.val d.val.val):=by
 classical
 let x: C → Plane:=fun a=>a.val.val
 have hx: zg x:=jj.comp jj
 obtain ⟨K,hK,ii,Z1,Z2,hii,Yc,Yd,hpat⟩ :=Transfer.planar_factor_model x hx
 choose y hy using hne
 let G:=Ql P s C
 let t:=fun e=>(Z1 (G.source e)-Z1 (y e))*(Z2 (G.source e)-Z2 (y e))
 refine ⟨K,hK,ii,Z1,Z2,t,hii,Yc,Yd,?_,?_,hpat⟩
 · intro e
   have hxy: G.source e≠y e:=by intro he; exact G.no_loop e (he ▸ hy e)
   exact qX (zT.mpr (Yc.ne hxy)) (zT.mpr (Yd.ne hxy))
 · intro e z hz
   apply (hpat _ _ _ _).mpr
   have hz' :=(zp.mp hz).2
   have hy' :=(zp.mp (hy e)).2
   have hzdist:=(Zm P s e.val z.val).mp hz'
   have hydist:=(Zm P s e.val (y e).val).mp hy'
   change dist e.val.val.1 z.val.val=dist e.val.val.1 (y e).val.val
   rw [dist_comm,dist_comm e.val.val.1,hzdist,hydist]

lemma Ys.targets_nonempty {V: Type u10} {I: Type u11} [zk V] [zk I] [zi V]
  {G: Core.YF V I} {θ γ c η: xR} (h: Ys V I G θ γ c η):
  ∀ e,(G.targets e).Nonempty:=by
 intro e
 have hn: (0:xR)<za V:=by exact_mod_cast (show 0<za V by have:=h.card_ge; omega)
 have hh: (0:xR)<(G.targets e).card:=(jx hn γ).trans (h.fiber e)
 exact z9.mp (by exact_mod_cast hh)

theorem sequence_arithmetic_model (hfail: ¬ MainStatement):
  ∃ c s γ: xR,0<c∧c<γ∧γ<s∧s<1∧0<Z1 s∧
   ∃ (P: ℕ → zd Plane) (C: ∀ j,zd (P j)),
    (∀ j,j<(C j).card)∧
    (∀ j,Ys (C j) ((Yg (P j) s).zc1 (ZW s (P j).card) (C j))
     (Ql (P j) s (C j)) (Z1 s) γ c (Z1 s/(j+2)))∧
    ∀ j,∃ K: IntermediateField ℚ (AlgebraicClosure ℚ),zD K∧
     ∃ (ii: K) (Z1 Z2: C j → K) (t: (Yg (P j) s).zc1 (ZW s (P j).card) (C j) → K),
      ii^2= -1∧zg Z1∧zg Z2∧
      (∀ e,t e≠0)∧
      (∀ e y,y ∈ (Ql (P j) s (C j)).targets e →
       (Z1 ((Ql (P j) s (C j)).source e)-Z1 y)*(Z2 ((Ql (P j) s (C j)).source e)-Z2 y)=t e):=by
 obtain ⟨c,s,γ,hc,hcγ,hγs,hs,hθ,P,C,hC,hG⟩ :=graph_sequence_of_failure hfail
 refine ⟨c,s,γ,hc,hcγ,hγs,hs,hθ,P,C,hC,hG,?_⟩
 intro j
 obtain ⟨K,hK,ii,Z1,Z2,t,hii,Yc,Yd,ht,hfiber,_⟩ :=
  core_arithmetic_model (P j) s (C j) (hG j).targets_nonempty
 exact ⟨K,hK,ii,Z1,Z2,t,hii,Yc,Yd,ht,hfiber⟩

end WeakPinned

end OAI
end

section
namespace OAI

open Filter
open scoped Topology
namespace WeakPinned


theorem mainStatement: MainStatement:=by
 classical
 by_contra hfail
 obtain ⟨c,s,γ,hc,hcγ,hγs,hs,hθ,P,C,hcard,hG,hmodels⟩ :=sequence_arithmetic_model hfail
 choose L hL ii coord1 coord2 t hii Yc Yd ht0 ht using hmodels
 let K:=fun j=>L j
 let (j: ℕ): zD (K j):=hL j
 have hn: zv (fun j=>(za (C j):xR)) zG zG:=by
  simpa only [wI,jk] using jz.comp (graph_card_tendsto hcard)
 apply arithmetic_sequence_impossible (fun j=>Ql (P j) s (C j)) (Z1 s) γ c
  (fun j=>Z1 s/((j:xR)+2)) coord1 coord2 Yc Yd hθ (hc.trans hcγ) (hγs.trans hs) hc hcγ hn
  (graph_error_tendsto (Z1 s)) (fun j=>by positivity) _ hG t ht
 intro j
 apply qa hθ.le (by norm_num: (0:xR)<2)
 have: 0<=(j: xR):=z8 j
 linarith

theorem main (s: xR) (hs: 0<s): zv (fun n: ℕ=>F n s) zG (𝓝 0):=
 mainStatement s hs

end WeakPinned

end OAI
end

end

open Filter
open scoped EuclideanGeometry

namespace KatzTardos

theorem exponent_le_one :
    (48 - 14 * Real.exp 1) / (55 - 16 * Real.exp 1) ≤ 1 := by
  have hexp : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  apply (div_le_iff₀ (show 0 < 55 - 16 * Real.exp 1 by linarith)).2
  linarith

theorem pinned_min_attained (n : ℕ) :
    ∃ A : Finset ℝ², A.card = n ∧
      A.sup (distinctDistancesFrom A) = Erdos604.pinnedDistinctDistances n := by
  unfold Erdos604.pinnedDistinctDistances
  obtain ⟨A, hA⟩ := Infinite.exists_subset_card_eq ℝ² n
  have h : {m : ℕ | ∃ B : Finset ℝ², B.card = n ∧
      B.sup (distinctDistancesFrom B) = m}.Nonempty := ⟨_, A, hA, rfl⟩
  exact Nat.sInf_mem h

theorem from_planar_pins
    (hpins : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ A : Finset ℝ², A.card = n →
        ∃ x ∈ A, (n : ℝ) ^ (1 - ε) ≤ (distinctDistancesFrom A x : ℝ)) :
    type_of% @Erdos604.erdos_604.variants.katz_tardos := by
  intro ε hε
  filter_upwards [hpins ε hε, eventually_ge_atTop (1 : ℕ)] with n hn hpos
  obtain ⟨A, hcard, hmin⟩ := pinned_min_attained n
  obtain ⟨x, hx, hdist⟩ := hn A hcard
  have hle := Finset.le_sup (f := distinctDistancesFrom A) hx
  rw [hmin] at hle
  exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpos)
    (sub_le_sub_right exponent_le_one ε)).trans (hdist.trans (by exact_mod_cast hle))

end KatzTardos

open scoped BigOperators Topology
open scoped Classical

namespace KatzTardos

noncomputable section

def multiplicity (P : Finset ℝ²) (x y : ℝ²) : ℕ :=
  ((P.erase x).filter (fun z => dist z x = dist y x)).card

def rich (P : Finset ℝ²) (r : ℝ) : Finset (ℝ² × ℝ²) :=
  (P ×ˢ P).filter (fun p => p.1 ≠ p.2 ∧ r ≤ (multiplicity P p.1 p.2 : ℝ))

theorem small_count (P : Finset ℝ²) (x : ℝ²) {r : ℝ} (hr : 0 ≤ r) :
    (((P.erase x).filter (fun y => (multiplicity P x y : ℝ) < r)).card : ℝ) ≤
      (distinctDistancesFrom P x : ℝ) * r := by
  let d : ℝ² → ℝ := fun y => dist y x
  let S := (P.erase x).filter (fun y => (multiplicity P x y : ℝ) < r)
  change (S.card : ℝ) ≤ _
  rw [Finset.card_eq_sum_card_image d S, Nat.cast_sum]
  calc
    _ ≤ ∑ a ∈ S.image d, r := by
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
      have hsub : S.filter (fun z => d z = d y) ⊆
          (P.erase x).filter (fun z => dist z x = dist y x) := by
        intro z hz
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1,
          (Finset.mem_filter.mp hz).2⟩
      exact (show _ ≤ (multiplicity P x y : ℝ) by
        exact_mod_cast Finset.card_le_card hsub).trans (Finset.mem_filter.mp hy).2.le
    _ = ((S.image d).card : ℝ) * r := by simp
    _ ≤ _ := by
      have hsub : S ⊆ P.erase x := Finset.filter_subset _ _
      have hdist : ((P.erase x).image d).card = distinctDistancesFrom P x := by
        unfold distinctDistancesFrom
        apply congrArg Finset.card
        ext a
        simp [d]
      rw [← hdist]
      exact mul_le_mul_of_nonneg_right (by
        exact_mod_cast Finset.card_le_card (Finset.image_subset_image (f := d) hsub)) hr

theorem rich_count (P : Finset ℝ²) (q r : ℝ) (hr : 0 ≤ r) (hn : 1 ≤ P.card)
    (h : ∀ x ∈ P, (distinctDistancesFrom P x : ℝ) ≤ q) :
    (P.card : ℝ) * ((P.card : ℝ) - 1) ≤ (rich P r).card + (P.card : ℝ) * (q * r) := by
  let E := rich P r
  let R (x : ℝ²) := E.filter (fun p => p.1 = x)
  have hrow : ∀ x ∈ P, (P.card : ℝ) - 1 ≤ ((R x).card : ℝ) + q * r := by
    intro x hx
    let S := (P.erase x).filter (fun y => (multiplicity P x y : ℝ) < r)
    let T := (P.erase x).filter (fun y => r ≤ (multiplicity P x y : ℝ))
    have hST : P.erase x ⊆ S ∪ T := by
      intro y hy
      rcases lt_or_ge (multiplicity P x y : ℝ) r with hlt | hge
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy, hlt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, hge⟩)
    have him : T.image (fun y => (x, y)) = R x := by
      ext ⟨a, b⟩
      simp only [T, R, E, rich, Finset.mem_image, Finset.mem_filter, Finset.mem_erase,
        Finset.mem_product, Prod.mk.injEq]
      constructor
      · rintro ⟨_, ⟨⟨hbx, hb⟩, hb'⟩, rfl, rfl⟩
        exact ⟨⟨⟨hx, hb⟩, hbx.symm, hb'⟩, rfl⟩
      · rintro ⟨⟨⟨_, hb⟩, hab, hb'⟩, rfl⟩
        exact ⟨b, ⟨⟨hab.symm, hb⟩, hb'⟩, rfl, rfl⟩
    have hc : T.card = (R x).card := by
      rw [← him, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h)]
    have hcover := (Finset.card_le_card hST).trans (Finset.card_union_le S T)
    rw [Finset.card_erase_of_mem hx, hc] at hcover
    have hcover' : (P.card : ℝ) - 1 ≤ (S.card : ℝ) + (R x).card := by exact_mod_cast hcover
    have hs : (S.card : ℝ) ≤ q * r :=
      (small_count P x hr).trans (mul_le_mul_of_nonneg_right (h x hx) hr)
    linarith
  have hsum := Finset.sum_le_sum hrow
  have hcount : E.card = ∑ x ∈ P, (R x).card :=
    Finset.card_eq_sum_card_fiberwise (fun p hp =>
      (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
  rw [Finset.sum_add_distrib, ← Nat.cast_sum, ← hcount] at hsum
  simpa only [Finset.sum_const, nsmul_eq_mul] using hsum

theorem pins_from_rich_fraction
    (H : ∀ s : ℝ, 0 < s → ∀ᶠ n : ℕ in atTop,
       ∀ P : Finset ℝ², P.card = n →
       ((rich P ((n : ℝ) ^ s)).card : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) < 1 / 4) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ P : Finset ℝ², P.card = n →
        ∃ x ∈ P, (n : ℝ) ^ (1 - ε) ≤ (distinctDistancesFrom P x : ℝ) := by
  intro ε hε
  have hs := half_pos hε
  have hlim := (tendsto_rpow_neg_atTop hs).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [H (ε / 2) hs, hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    eventually_ge_atTop (2 : ℕ)] with n hrich hpow hn P hP
  subst n
  have hcard : (2 : ℝ) ≤ P.card := by exact_mod_cast hn
  have hp : (0 : ℝ) < P.card := by linarith
  have hd : (0 : ℝ) < (P.card : ℝ) * ((P.card : ℝ) - 1) :=
    mul_pos hp (by linarith)
  by_contra! hb
  have hc := rich_count P ((P.card : ℝ) ^ (1 - ε)) ((P.card : ℝ) ^ (ε / 2))
    (by positivity) (by omega) (fun x hx => (hb x hx).le)
  have hmul : (P.card : ℝ) ^ (1 - ε) * (P.card : ℝ) ^ (ε / 2) =
      (P.card : ℝ) * (P.card : ℝ) ^ (-(ε / 2)) := by
    rw [← Real.rpow_add hp, show 1 - ε + ε / 2 = 1 + -(ε / 2) by ring, Real.rpow_add hp,
      Real.rpow_one]
  rw [hmul] at hc
  have hpow' : (P.card : ℝ) ^ (-(ε / 2)) < 1 / 4 := hpow
  have hq := (div_lt_iff₀ hd).mp (hrich P rfl)
  have hsq := mul_lt_mul_of_pos_left hpow' (mul_pos hp hp)
  nlinarith

/-- A uniform majorant tending to zero suffices for the Katz–Tardos bound. -/
theorem from_rich_majorant (F : ℕ → ℝ → ℝ)
    (hlim : ∀ s : ℝ, 0 < s → Tendsto (fun n => F n s) atTop (𝓝 0))
    (hbound : ∀ (P : Finset ℝ²) (s : ℝ), 2 ≤ P.card →
      ((rich P ((P.card : ℝ) ^ s)).card : ℝ) / ((P.card : ℝ) * ((P.card : ℝ) - 1)) ≤
        F P.card s) :
    type_of% @Erdos604.erdos_604.variants.katz_tardos := by
  refine from_planar_pins (pins_from_rich_fraction ?_)
  intro s hs
  have hsmall := (hlim s hs).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [hsmall, eventually_ge_atTop (2 : ℕ)] with n hn htwo P hcard
  subst n
  exact (hbound P s htwo).trans_lt hn

end
end KatzTardos

theorem OMA.solution : type_of% @Erdos604.erdos_604.variants.katz_tardos :=
  KatzTardos.from_rich_majorant OAI.WeakPinned.F OAI.WeakPinned.main
    OAI.WeakPinned.fraction_le_F
