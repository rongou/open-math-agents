import FormalConjectures.ErdosProblems.«929»
private lemma arith {p:Prop} (h:p:=by linarith):p:=h
private lemma narith {p:Prop} (h:p:=by nlinarith):p:=h
private lemma posR {p:Prop} (h:p:=by positivity):p:=h
private lemma numR {p:Prop} (h:p:=by norm_num):p:=h
private lemma natAr {p:Prop} (h:p:=by omega):p:=h
private lemma ringR {p:Prop} (h:p:=by ring):p:=h
/-! A quantitative prime number lemma and Rosser weights bound a covered interval. -/
noncomputable section
open ArithmeticFunction renaming LSeriesSummable_vonMangoldt → LSeriesSummableVonMangoldt, vonMangoldt → mangoldt, vonMangoldt_le_log → vonMangoldtLeLog, vonMangoldt_nonneg → vonMangoldtNn
open Asymptotics renaming isBigO_iff → bigOIff
open Asymptotics.IsBigO renaming const_mul_left → cstMulL, trans_le → transLe
open Bool renaming false_eq_true → falseEqTrue
open Complex renaming conj_ofReal → conjOfR, continuous_ofReal → contOfR, dist_eq → distEq, ext_iff → extIff, norm_cpow_eq_rpow_re_of_pos → normCpowEqRpRePos, norm_ofNat → normOfN, norm_real → normReal, sq_norm → sqNorm
open ContinuousOn renaming intervalIntegrable → intgOn, rpow → rp
open DifferentiableAt renaming add_const → addCst, const_cpow → cstCpow, differentiableWithinAt → diffWithin
open Filter renaming Tendsto → Tends, atTop → top, eventually_atTop → evTop, eventually_ge_atTop → evGE, eventually_gt_atTop → evGT, mem_atTop → memTop
open Filter.Tendsto renaming const_mul → cstMul
open Finset renaming mem_Icc → memIcc, mem_Ico → memIco, mem_filter → memFilter, mem_range → memRange, mem_sdiff → memSdiff, sum_congr → sumCongr, sum_const → sumCst, sum_le_sum → sumLeSum, sum_le_sum_of_subset_of_nonneg → sumLeSumSubNn, sum_nonneg → sumNn
open Function renaming support_subset_iff → supportSubIff
open MeasureTheory renaming Integrable → Intg, ae_of_all → aeAll, setIntegral_congr_fun → setIntCongr
open MeasureTheory.Integrable renaming bdd_mul → bddMul
open MeasureTheory.IntegrableOn renaming mono_set → monoSet
open MulZeroClass renaming mul_zero → mulZero
open Nat renaming cast_add → castAdd, cast_nonneg → castNn, cast_one → castOne, floor_le → floorLe, floor_natCast → floorNat, le_ceil → leCeil, ofNat_nonneg → ofNNn
open Real renaming exp → expR, exp_add → expAdd, exp_log → expLog, exp_pos → expPos, log → ln, log_le_log → logMono, log_le_sub_one_of_pos → logSubOne, log_mul → logMul, log_nonneg → logNN, log_pos → logPos, log_two_lt_d9 → logTwoLtD9, mul_rpow → mulRp, norm_eq_abs → normEqAbs, norm_of_nonneg → normNn, rpow_add → rpAdd, rpow_def_of_pos → rpDefPos, rpow_le_rpow → rpLeRp, rpow_le_rpow_of_exponent_le → rpowExpLe, rpow_mul → rpMul, rpow_natCast → rpNat, rpow_neg → rpNeg, rpow_nonneg → rpowNN, rpow_one → rpOne, rpow_pos_of_pos → rpowPos, tendsto_log_atTop → tendstoLogTop
open Set renaming mem_ofPred_eq → memPred, mem_singleton_iff → memSingIff, uIcc_of_le → uIccLe
open Summable renaming of_nonneg_of_le → NnLe, tsum_le_tsum → tsumLeTsum
open _root_ renaming Continuous → Cont, ContinuousOn → ContOn, DifferentiableAt → DiffAt, DifferentiableOn → DiffOn, Finset → Fs, HasDerivAt → DerivAt, abs_of_nonneg → absNn, abs_of_pos → absPos, add_le_add → addLeAdd, add_zero → addZero, continuousAt_const → contAtCst, continuousAt_id → contAtId, continuousOn_const → contOnConst, continuousOn_id → contOnId, continuousOn_of_forall_continuousAt → contOnForallContAt, continuous_const → contConst, continuous_id → contId, continuous_sub_right → contSubR, differentiableAt_const → diffAtCst, differentiableAt_fun_id → diffAtFunId, differentiableAt_riemannZeta → diffAtRiemannZeta, div_eq_mul_inv → divEqMulInv, div_le_div_of_nonneg_left → divAntiL, div_le_div_of_nonneg_right → divMonoR, div_le_iff₀ → divLe, div_nonneg → divNN, le_div_iff₀ → leDiv, le_max_left → leMaxL, le_max_right → leMaxR, le_of_lt → leLt, le_rfl → leRfl, le_total → leTotal, le_trans → leTrans, lt_of_le_of_lt → ltLeLt, lt_of_lt_of_le → ltLtLe, max_eq_left → maxEqL, max_eq_right → maxEqR, measurableSet_Ioi → measIoi, min_eq_left → minEqL, min_le_left → minLeL, min_le_right → minLeR, mul_assoc → mulAssoc, mul_comm → mulComm, mul_le_mul → mulLeMul, mul_le_mul_of_nonneg_left → mulMonoL, mul_le_mul_of_nonneg_right → mulMonoR, mul_lt_mul_of_pos_left → mulLtMulPosL, mul_lt_mul_of_pos_right → mulLtMulPosR, mul_nonneg → mulNN, mul_nonpos_of_nonneg_of_nonpos → mulNpNnNp, mul_one → mulOne, ne_of_gt → neGt, neg_mul → negMul, nonneg_of_mul_nonneg_left → nnMulNnL, one_div → oneDiv, one_div_le_one_div_of_le → oneDivLeOneDivLe, one_mul → oneMul, riemannZeta → zeta, sq_nonneg → sqNN, sub_nonneg → subNn, tendsto_natCast_atTop_atTop → tendstoNatTopTop, tendsto_rpow_atTop → tendstoRpTop
open intervalIntegral renaming integral_add → intAdd, integral_add_adjacent_intervals → intAddAdjacentIntervals, integral_comp_neg → intCompNeg, integral_congr → intCongr, integral_const → intCst, integral_const_mul → intCstMul, integral_div → intDiv, integral_eq_sub_of_hasDerivAt → intEqSubHasDerivAt, integral_mono_on → intMonoOn, integral_neg → intNeg, integral_nonneg → intNn, integral_of_le → intLe, intervalIntegral_eq_integral_uIoc → intvlEqIntUIoc, norm_integral_le_of_norm_le_const → normIntLeNormLeCst
section PNT_Support
namespace Function
variable {α:Type*} [Zero α]
lemma support_id:support (id:α→α)={0}ᶜ:=by
 ext;simp
lemma support_id' {α:Type*} [Zero α]:support (fun x:α↦x)={0}ᶜ:=
 support_id
end Function
end PNT_Support
section PNT_Basic
open Filter Real
lemma Real.lim_pow_log_div_pow_atTop (a:ℝ) (b:ℝ) (ha:0<a):
   Tends (fun x↦ln x^b/x^a) top (nhds 0):=by
 apply Asymptotics.isLittleO_iff_tendsto' _|>.mp <| isLittleO_log_rpow_rpow_atTop _ ha
 filter_upwards [evGT 0] with x hx
 intro h
 rw [rpow_eq_zero hx.le ha.ne.symm] at h
 exfalso
 linarith
end PNT_Basic
section PNT_Auxiliary
namespace Complex
lemma zzbr (x:ℝ):DerivAt ofReal 1 x:=
 HasDerivAt.ofReal_comp <| hasDerivAt_id x
lemma zz9n (x:ℝ):DiffAt ℝ ofReal x:=
 (zzbr x).differentiableAt
end Complex
lemma DifferentiableAt.comp_ofReal {e:ℂ→ℂ} {z:ℝ} (hf:DiffAt ℂ e z):
   DiffAt ℝ (fun x:ℝ↦e x) z:=
 hf.hasDerivAt.comp_ofReal.differentiableAt
lemma deriv.comp_ofReal {e:ℂ→ℂ} {z:ℝ} (hf:DiffAt ℂ e z):
   deriv (fun x:ℝ↦e x) z=deriv e z:=
 hf.hasDerivAt.comp_ofReal.deriv
lemma DifferentiableAt.ofReal_comp {z:ℝ} {f:ℝ→ℝ} (hf:DiffAt ℝ f z):
   DiffAt ℝ (fun (y:ℝ)↦(f y:ℂ)) z:=
 hf.hasDerivAt.ofReal_comp.differentiableAt
open Complex ContinuousLinearMap in
lemma HasDerivAt.of_derivAt_ofReal_comp {z:ℝ} {f:ℝ→ℝ} {u:ℂ}
   (hf:DerivAt (fun y↦(f y:ℂ)) u z):
   ∃ u':ℝ,u=u'∧DerivAt f u' z:=by
 lift u to ℝ
 · have H:=(imCLM.hasFDerivAt.comp z hf.hasFDerivAt).hasDerivAt.deriv
   simp only [Function.comp_def,imCLM_apply,ofReal_im,deriv_const] at H
   rwa [eq_comm,comp_apply,imCLM_apply,toSpanSingleton_apply_one] at H
 refine ⟨u,rfl,?_⟩
 convert! (reCLM.hasFDerivAt.comp z hf.hasFDerivAt).hasDerivAt
 rw [comp_apply,toSpanSingleton_apply_one,reCLM_apply,ofReal_re]
lemma DifferentiableAt.ofReal_comp_iff {z:ℝ} {f:ℝ→ℝ}:
   DiffAt ℝ (fun (y:ℝ)↦(f y:ℂ)) z↔DiffAt ℝ f z:=by
 refine ⟨fun H↦?_,ofReal_comp⟩
 obtain ⟨u,_,hu2⟩:=H.hasDerivAt.of_derivAt_ofReal_comp
 exact HasDerivAt.differentiableAt hu2
lemma Differentiable.ofReal_comp_iff {f:ℝ→ℝ}:
   Differentiable ℝ (fun (y:ℝ)↦(f y:ℂ))↔Differentiable ℝ f:=
 forall_congr' fun _↦DifferentiableAt.ofReal_comp_iff
lemma deriv.ofReal_comp {z:ℝ} {f:ℝ→ℝ}:
   deriv (fun (y:ℝ)↦(f y:ℂ)) z=deriv f z:=by
 by_cases hf:DiffAt ℝ f z
 · exact hf.hasDerivAt.ofReal_comp.deriv
 · have hf':=mt DifferentiableAt.ofReal_comp_iff.mp hf
   rw [deriv_zero_of_not_differentiableAt hf,deriv_zero_of_not_differentiableAt hf',
     Complex.ofReal_zero]
end PNT_Auxiliary
section PNT_ZetaConj
open scoped Complex ComplexConjugate
lemma deriv_conj_conj' (f:ℂ→ℂ) (p:ℂ):
   deriv (fun z↦conj (f (conj z))) (conj p)=conj (deriv f p):=by
 trans deriv (conj ∘ f ∘ conj) (conj p)
 · rfl
 simp
lemma zzb4 (s:ℂ):
   deriv zeta (conj s)=conj (deriv zeta s):=by
 simp [← deriv_conj_conj']
lemma zz1k {f:ℝ→ℂ} {a b:ℝ}:
   ∫ (x:ℝ) in a..b,conj (f x)=conj (∫ (x:ℝ) in a..b,f x):=by
 rw [intvlEqIntUIoc,integral_conj,← RCLike.conj_smul,
   ← intvlEqIntUIoc]
end PNT_ZetaConj
section PNT_EulerMaclaurin
open Finset Interval MeasureTheory
variable {𝕜:Type*} [RCLike 𝕜] {f:ℝ→𝕜} {a b:ℝ}
def B1 (x:ℝ):ℝ:=x-⌊x⌋₊-1/2
lemma zz6h:AEStronglyMeasurable B1:=by
 unfold B1
 fun_prop
lemma zzbx {x:ℝ} (hx:0≤x):|B1 x|≤1/2:=by
 unfold B1
 refine abs_le.mpr ⟨?_,?_⟩
 · grind [floorLe hx]
 · grind [Nat.lt_succ_floor x]
lemma zz40 (c:𝕜) (hab:a≤b) (h_int:IntervalIntegrable (deriv f) volume a b)
   (hf_diff:∀ t∈Set.Icc a b,DiffAt ℝ f t):
   ∫ t in a..b,(t+c)*deriv f t=(b+c)*f b-(a+c)*f a-∫ t in a..b,f t:=by
 rw [← uIccLe hab] at hf_diff
 have:∀ t∈[[a,b]],DerivAt (fun (t:ℝ)↦t+c) 1 t:=by
   intro t ht
   simp only [hasDerivAt_add_const_iff]
   convert! ContinuousLinearMap.hasDerivAt (RCLike.ofRealCLM (K:=𝕜)) using 1
   simp
 replace hf_diff:=fun t ht↦(hf_diff t ht).hasDerivAt
 rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul this hf_diff (by simp) h_int]
 simp
lemma zz59 (ha:0≤a) (hab:a≤b) (h_cont:ContOn (deriv f) [[a,b]]):
   IntervalIntegrable (fun t↦deriv f t*B1 t) volume a b:=by
 refine IntervalIntegrable.continuousOn_mul ?_ h_cont
 rw [intervalIntegrable_iff']
 have:=zz6h
 apply MeasureTheory.Measure.integrableOn_of_bounded (by simp) (by fun_prop) (M:=1/2)
 filter_upwards [self_mem_ae_restrict (by measurability)] with x hx
 rw [uIccLe hab,Set.mem_Icc] at hx
 norm_cast
 exact zzbx arith
lemma zz2p (ha:0≤a) (hab:a≤b)
   (hf_diff:∀ t∈Set.Icc a b,DiffAt ℝ f t) (h_cont:ContOn (deriv f) [[a,b]]):
   ∫ t in a..b,deriv f t*(⌊t⌋₊+1)=(b+1/2)*f b-(a+1/2)*f a-(∫ t in a..b,f t)-∫ t in a..b,deriv f t*B1 t:=by
 calc
 _=∫ t in a..b,(deriv f t*(t+1/2) -deriv f t*B1 t):=by
   congr
   ext
   simp only [B1]
   push_cast
   ring
 _=(∫ t in a..b,deriv f t*(t+1/2))-∫ t in a..b,deriv f t*B1 t:=by
   exact intervalIntegral.integral_sub (intgOn (by fun_prop)) (zz59 ha hab h_cont)
 _=_:=by
   conv=> lhs;arg 1;arg 1;ext;rw [mulComm]
   rw [zz40 _ hab h_cont.intervalIntegrable hf_diff]
lemma zz25 (ha:0≤a) (hab:a≤b)
   (hf_diff:∀ t∈Set.Icc a b,DiffAt ℝ f t)
   (h_cont:ContOn (deriv f) [[a,b]]):
   ∑ k∈Ioc ⌊a⌋₊ ⌊b⌋₊,f k=
     f a*B1 a-f b*B1 b+(∫ t in a..b,f t)+∫ t in a..b,deriv f t*B1 t:=by
 have:=sum_mul_eq_sub_sub_integral_mul (fun _↦1) ha hab hf_diff (uIccLe hab ▸ h_cont).integrableOn_Icc
 simp only [mulOne,sumCst,Nat.card_Icc,tsub_zero,nsmul_eq_mul,castAdd,
   castOne] at this
 rw [this,← intLe hab]
 rw [zz2p ha hab hf_diff h_cont]
 unfold B1
 push_cast
 ring
end PNT_EulerMaclaurin
section PNT_Fourier
open Complex
@[simp] lemma deriv_ofReal:deriv ofReal=fun _=> 1:=by
 ext x;exact ((hasDerivAt_id x).ofReal_comp).deriv
end PNT_Fourier
section PNT_Rectangle
open Complex Set Topology
open scoped Interval
def rectEdge (z w:ℂ):Set ℂ:=
 [[z.re,w.re]]×ℂ {z.im}∪{z.re}×ℂ [[z.im,w.im]]∪
   [[z.re,w.re]]×ℂ {w.im}∪{w.re}×ℂ [[z.im,w.im]]
lemma Set.left_not_mem_uIoo {a b:ℝ}:a∉Set.uIoo a b:=
 fun ⟨h1,h2⟩↦(left_lt_sup.mp h2) (le_of_not_ge (inf_lt_left.mp h1))
lemma Set.right_not_mem_uIoo {a b:ℝ}:b∉Set.uIoo a b:=
 fun ⟨h1,h2⟩↦(right_lt_sup.mp h2) (le_of_not_ge (inf_lt_right.mp h1))
lemma Set.ne_left_mem_uIoo {a b c:ℝ} (hc:c∈Set.uIoo a b):c≠a:=
 fun h↦Set.left_not_mem_uIoo (h ▸ hc)
lemma Set.ne_right_mem_uIoo {a b c:ℝ} (hc:c∈Set.uIoo a b):c≠b:=
 fun h↦Set.right_not_mem_uIoo (h ▸ hc)
lemma zz1q (z w:ℂ):rectEdge z w⊆Rectangle z w:=by
 intro x hx
 obtain ⟨⟨h | h⟩ | h⟩ | h:=hx
 · exact ⟨h.1,h.2 ▸ left_mem_uIcc⟩
 · exact ⟨h.1 ▸ left_mem_uIcc,h.2⟩
 · exact ⟨h.1,h.2 ▸ right_mem_uIcc⟩
 · exact ⟨h.1 ▸ right_mem_uIcc,h.2⟩
lemma zz45 {z w p:ℂ}
   (h:p.re≠z.re∧p.re≠w.re∧p.im≠z.im∧p.im≠w.im):
   Disjoint (rectEdge z w) {p}:=by
 refine disjoint_singleton_right.mpr ?_
 simp_rw [rectEdge,Set.mem_union,not_or]
 exact ⟨⟨⟨fun hc↦h.2.2.1 hc.2,fun hc↦h.1 hc.1⟩,fun hc↦h.2.2.2 hc.2⟩,
   fun hc↦h.2.1 hc.1⟩
lemma rect_mem_nhds_iff {z w p:ℂ}:
   Rectangle z w∈𝓝 p↔p∈(Set.uIoo z.re w.re)×ℂ (Set.uIoo z.im w.im):=by
 simp_rw [← mem_interior_iff_mem_nhds,Rectangle,Complex.interior_reProdIm,uIoo,uIcc,
   interior_Icc]
lemma zz2e (z w:ℂ):
   MapsTo (fun (y:ℝ)=> ↑z.re+↑y*I) [[z.im,w.im]] (rectEdge z w):=
 (Set.mapsTo_image _ _).mono subset_rfl fun _↦
   by simp_all [verticalSegment_eq,rectEdge]
lemma zz22 (z w:ℂ):
   MapsTo (fun (y:ℝ)=> ↑w.re+↑y*I) [[z.im,w.im]] (rectEdge z w):=
 (Set.mapsTo_image _ _).mono subset_rfl fun _↦
   by simp_all [verticalSegment_eq,rectEdge]
lemma zz2f (z w:ℂ):
   MapsTo (fun (x:ℝ)=> ↑x+z.im*I) [[z.re,w.re]] (rectEdge z w):=
 (Set.mapsTo_image _ _).mono subset_rfl fun _↦
   by simp_all [horizontalSegment_eq,rectEdge]
lemma zz23 (z w:ℂ):
   MapsTo (fun (x:ℝ)=> ↑x+w.im*I) [[z.re,w.re]] (rectEdge z w):=
 (Set.mapsTo_image _ _).mono subset_rfl fun _↦
   by simp_all [horizontalSegment_eq,rectEdge]
lemma zz0n {z w p:ℂ}
   (hp:Rectangle z w∈𝓝 p):
   p∉rectEdge z w:=by
 refine Set.disjoint_right.mp (zz45 ?_) rfl
 have h1:=rect_mem_nhds_iff.mp hp
 exact ⟨Set.ne_left_mem_uIoo h1.1,Set.ne_right_mem_uIoo h1.1,
   Set.ne_left_mem_uIoo h1.2,Set.ne_right_mem_uIoo h1.2⟩
end PNT_Rectangle
section PNT_ResidueCalcOnRectangles
open Complex BigOperators Nat Classical Real Topology Filter
open Set MeasureTheory intervalIntegral Asymptotics
open scoped Interval
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g:ℂ→E} {z w p c A:ℂ}
 {x x1 x2 y y₁ y2 σ:ℝ}
def hInt (f:ℂ→E) (x1 x2 y:ℝ):E:=
   ∫ x in x1..x2,f (x+y*I)
def vInt (f:ℂ→E) (x y₁ y2:ℝ):E:=
   I • ∫ y in y₁..y2,f (x+y*I)
def rectInt (f:ℂ→E) (z w:ℂ):E:=
   hInt f z.re w.re z.im-hInt f z.re w.re w.im+
   vInt f w.re z.im w.im-vInt f z.re z.im w.im
abbrev rectInt' (f:ℂ→E) (z w:ℂ):E:=
   (1/(2*π*I)) • rectInt f z w
def VerticalIntegral (f:ℂ→E) (σ:ℝ):E:=
   I • ∫ t:ℝ,f (σ+t*I)
abbrev VerticalIntegral' (f:ℂ→E) (σ:ℝ):E:=
   (1/(2*π*I)) • VerticalIntegral f σ
lemma zz3z (a b:ℝ)
   (hf:Intg (fun t:ℝ↦f (σ+t*I))):
   VerticalIntegral f σ=
     I • (∫ t in Iic a,f (σ+t*I))+vInt f σ a b+
     I • ∫ t in Ici b,f (σ+t*I):=by
 simp_rw [VerticalIntegral,vInt,← smul_add]
 congr
 rw [← integral_Iic_sub_Iic hf.restrict hf.restrict,add_sub_cancel,
   integral_Iic_eq_integral_Iio,integral_Iio_add_Ici hf.restrict hf.restrict]
abbrev HoloOn (f:ℂ→E) (s:Set ℂ):Prop:=
   DiffOn ℂ f s
lemma zz27 [CompleteSpace E]
   {s:Set ℂ} {c:ℂ} (hc:s∈nhds c)
   (hd:HoloOn f (s \ {c}))
   (hb:BddAbove (norm ∘ f '' (s \ {c}))):
   ∃ (g:ℂ→E),
     HoloOn g s∧Set.EqOn f g (s \ {c}):=
 ⟨Function.update f c (limUnder (𝓝[{c}ᶜ] c) f),
   differentiableOn_update_limUnder_of_bddAbove hc hd hb,
   fun z hz↦if h:z=c then (hz.2 h).elim
     else by simp [h]⟩
lemma HoloOn.vanishesOnRectangle [CompleteSpace E]
   {U:Set ℂ} (f_holo:HoloOn f U)
   (hU:Rectangle z w⊆U):
   rectInt f z w=0:=
 integral_boundary_rect_eq_zero_of_differentiableOn f z w
   (f_holo.mono hU)
lemma zzc7 (h:Set.EqOn f g (rectEdge z w)):
   rectInt f z w=rectInt g z w:=by
 unfold rectInt vInt
 congrm ?_-?_+I • ?_-I • ?_ <;> refine intCongr fun t ht↦h ?_
 exacts [zz2f z w ht,zz23 z w ht,
   zz22 z w ht,zz2e z w ht]
lemma rectInt'_congr (h:Set.EqOn f g (rectEdge z w)):
   rectInt' f z w=rectInt' g z w:=by
 rw [rectInt',zzc7 h]
def rectEdgeIntg (f:ℂ→E) (z w:ℂ):Prop:=
   IntervalIntegrable (fun x=> f (x+z.im*I)) volume z.re w.re∧
   IntervalIntegrable (fun x=> f (x+w.im*I)) volume z.re w.re∧
   IntervalIntegrable (fun y=> f (w.re+y*I)) volume z.im w.im∧
   IntervalIntegrable (fun y=> f (z.re+y*I)) volume z.im w.im
lemma rectEdgeIntg.add {f g:ℂ→E}
   (hf:rectEdgeIntg f z w) (hg:rectEdgeIntg g z w):
   rectInt (f+g) z w=rectInt f z w+rectInt g z w:=by
 dsimp [rectInt,hInt,vInt]
 have h₁:=intAdd hf.1 hg.1
 have h₂:=intAdd hf.2.1 hg.2.1
 have h₃:=intAdd hf.2.2.1 hg.2.2.1
 have h₄:=intAdd hf.2.2.2 hg.2.2.2
 rw [h₁,h₂,h₃,h₄]
 module
omit [NormedSpace ℂ E] in
lemma ContinuousOn.rectEdge_intg (hf:ContOn f (rectEdge z w)):
   rectEdgeIntg f z w:=
 ⟨(hf.comp (by fun_prop) (zz2f z w)).intervalIntegrable,
   (hf.comp (by fun_prop) (zz23 z w)).intervalIntegrable,
   (hf.comp (by fun_prop) (zz22 z w)).intervalIntegrable,
   (hf.comp (by fun_prop) (zz2e z w)).intervalIntegrable⟩
omit [NormedSpace ℂ E] in
lemma ContinuousOn.intgOnRect (hf:ContOn f (Rectangle z w)):
   rectEdgeIntg f z w:=
 ContinuousOn.rectEdge_intg (hf.mono (zz1q z w))
omit [NormedSpace ℂ E] in
lemma ContinuousOn.rectEdgeNoPIntg
   (hf:ContOn f (Rectangle z w \ {p})) (pNotOnBorder:p∉rectEdge z w):
   rectEdgeIntg f z w:=by
 refine ContinuousOn.rectEdge_intg (hf.mono (Set.subset_sdiff.mpr ?_))
 exact ⟨zz1q z w,disjoint_singleton_right.mpr pNotOnBorder⟩
lemma HoloOn.rectEdgeIntg'
   (hf:HoloOn f (Rectangle z w \ {p})) (hp:Rectangle z w∈nhds p):
   rectEdgeIntg f z w:=
 hf.continuousOn.rectEdgeNoPIntg (zz0n hp)
lemma HoloOn.rectEdgeIntg (hf:HoloOn f (Rectangle z w)):
   rectEdgeIntg f z w:=hf.continuousOn.intgOnRect
lemma rectInt.translate (f:ℂ→E) (z w p:ℂ):
   rectInt (fun s=> f (s-p)) z w=rectInt f (z-p) (w-p):=by
 simp_rw [rectInt,hInt,vInt,sub_re,sub_im,
   ← intervalIntegral.integral_comp_sub_right]
 congr <;> ext <;> congr 1 <;> simp [extIff]
lemma rectInt.translate' (f:ℂ→E) (z w p:ℂ):
   rectInt' (fun s=> f (s-p)) z w=rectInt' f (z-p) (w-p):=by
 simp_rw [rectInt',rectInt.translate]
lemma Complex.inv_re_add_im:(x+y*I)⁻¹=(x-I*y)/(x^2+y^2):=by
 rw [Complex.inv_def,divEqMulInv]
 congr <;> simp [conjOfR,normSq] <;> ring
lemma zz32 (hy:y≠0):x^2+y^2≠0:=by
 linarith [sqNN x,sq_pos_iff.mpr hy]
lemma zz2h (hy:y≠0):
   Cont fun x=> x/(x^2+y^2):=
 contId.div (contId.pow 2 |>.add contConst) (fun _=> zz32 hy)
lemma zz48 (hy:y≠0):
   ∫ x in x1..x2,x/(x^2+y^2)=
   ln (x2^2+y^2)/2-ln (x1^2+y^2)/2:=by
 let f (x:ℝ):ℝ:=ln (x^2+y^2)/2
 have e1 {x}:=HasDerivAt.add_const (y^2) (by simpa using hasDerivAt_pow 2 x)
 have e2 {x}:DerivAt f (x/(x^2+y^2)) x:=by
   convert! (e1.log (zz32 hy)).div_const 2 using 1
   field_simp
 have e3:deriv f=fun x=> x/(x^2+y^2):=funext (fun _=> e2.deriv)
 have e4:Cont (deriv f):=by simpa only [e3] using zz2h hy
 simp_rw [← e2.deriv]
 exact integral_deriv_eq_sub (fun _ _=> e2.differentiableAt) (e4.intervalIntegrable _ _)
lemma zz41 (hy:y≠0):
   ∫ x in x1..x2,y/(x^2+y^2)=Real.arctan (x2/y)-Real.arctan (x1/y):=by
 nth_rewrite 1 [← div_mul_cancel₀ x1 hy,← div_mul_cancel₀ x2 hy]
 simp_rw [← mul_integral_comp_mul_right,← intCstMul,
   ← integral_one_div_one_add_sq]
 exact intCongr fun x _=> by
   field_simp
   ring
lemma zz0e (hy:y≠0):
   ∫ x:ℝ in x1..x2,A/(x+y*I)=
   A*(ln (x2^2+y^2)/2-ln (x1^2+y^2)/2) -
   A*I*(Real.arctan (x2/y)-Real.arctan (x1/y)):=by
 have e1 {x:ℝ}:A/(x+y*I)=A*x/(x^2+y^2)-A*I*y/(x^2+y^2):=by
   ring_nf
   simp_rw [inv_re_add_im]
   ring
 have e2:IntervalIntegrable (fun x↦A*x/(x^2+y^2)) volume x1 x2:=by
   apply Continuous.intervalIntegrable
   simp_rw [mul_div_assoc]
   norm_cast
   exact contConst.mul (contOfR.comp (zz2h hy))
 have e3:IntervalIntegrable (fun x↦A*I*y/(x^2+y^2)) volume x1 x2:=by
   apply Continuous.intervalIntegrable
   refine contConst.div (by fun_prop) (fun x=> ?_)
   norm_cast
   exact zz32 hy
 simp_rw [intCongr (fun _ _=> e1),integral_sub e2 e3,mul_div_assoc]
 norm_cast
 simp_rw [intCstMul,intervalIntegral.integral_ofReal,
   zz48 hy,zz41 hy]
lemma zz10 (hx:x≠0):
   ∫ y:ℝ in y₁..y2,A/(x+y*I)=
   A/I*(ln (y2^2+(-x)^2)/2-ln (y₁^2+(-x)^2)/2) -
   A/I*I*(Real.arctan (y2/ -x)-Real.arctan (y₁/ -x)):=by
 have l1 {y:ℝ}:A/(x+y*I)=A/I/(y+↑(-x)*I):=by
   have e1:x+y*I≠0:=by
     contrapose! hx
     simpa using congr_arg re hx
   have e2:y+I*↑(-x)≠0:=by
     contrapose! hx
     simpa using congr_arg im hx
   field_simp [*]
   push_cast
   ring_nf
   simp
 have l2:-x≠0:=by rwa [neg_ne_zero]
 simp_rw [l1,zz0e l2]
lemma ResidueTheoremAtOrigin' {z w c:ℂ}
   (h1:z.re<0) (h2:z.im<0) (h3:0<w.re) (h4:0<w.im):
   rectInt (fun s=> c/s) z w=2*I*π*c:=by
 simp only [rectInt,hInt,vInt,smul_eq_mul]
 rw [zz10 h1.ne,zz10 h3.ne.symm]
 rw [zz0e h2.ne,zz0e h4.ne.symm]
 have l1:z.im*w.re⁻¹=(w.re*z.im⁻¹)⁻¹:=by group
 have l3:=arctan_inv_of_neg <| mul_neg_of_pos_of_neg h3 <| inv_lt_zero.mpr h2
 have l4:w.im*z.re⁻¹=(z.re*w.im⁻¹)⁻¹:=by group
 have l6:=arctan_inv_of_neg <| mul_neg_of_neg_of_pos h1 <| inv_pos.mpr h4
 have r1:z.im*z.re⁻¹=(z.re*z.im⁻¹)⁻¹:=by group
 have r3:=arctan_inv_of_pos <| mul_pos_of_neg_of_neg h1 <| inv_lt_zero.mpr h2
 have r4:w.im*w.re⁻¹=(w.re*w.im⁻¹)⁻¹:=by group
 have r6:=arctan_inv_of_pos <| mul_pos h3 <| inv_pos.mpr h4
 ring_nf
 simp only [oneDiv,inv_I,mul_neg,negMul,I_sq,neg_neg,arctan_neg,ofReal_neg,
   sub_neg_eq_add]
 rw [l1,l3,l4,l6,r1,r3,r4,r6]
 ring_nf
 simp only [I_sq,ofReal_sub,ofReal_mul,ofReal_ofNat,ofReal_div,ofReal_neg,ofReal_one]
 ring_nf
lemma zz5f
   (zRe_le_wRe:z.re≤w.re) (zIm_le_wIm:z.im≤w.im)
   (pInRectInterior:Rectangle z w∈𝓝 p):
   rectInt' (fun s=> c/(s-p)) z w=c:=by
 simp only [rect_mem_nhds_iff,uIoo_of_le zRe_le_wRe,uIoo_of_le zIm_le_wIm,
   mem_reProdIm,mem_Ioo] at pInRectInterior
 rw [rectInt.translate',rectInt']
 have:1/(2*↑π*I)*(2*I*↑π*c)=c:=by
   field_simp
 rwa [ResidueTheoremAtOrigin']
 all_goals simp [*]
lemma zz1g {f g:ℂ→ℂ} {z w p A:ℂ}
   (zRe_le_wRe:z.re≤w.re) (zIm_le_wIm:z.im≤w.im)
   (pInRectInterior:Rectangle z w∈𝓝 p) (gHolo:HoloOn g (Rectangle z w))
   (principalPart:Set.EqOn (f-fun s↦A/(s-p)) g (Rectangle z w \ {p})):
   rectInt' f z w=A:=by
 have hp:=zz0n pInRectInterior
 have:Set.EqOn f (g+fun s↦A/(s-p)) (rectEdge z w):=fun s hs↦by
   rw [Pi.add_apply,← principalPart ⟨zz1q z w hs,by
     rintro rfl;exact hp hs⟩,Pi.sub_apply,sub_add_cancel]
 have t:HoloOn (fun s↦A/(s-p)) (Rectangle z w \ {p}):=fun s hs↦
   ((diffAtCst A).div (differentiableAt_id.sub_const p)
     (sub_ne_zero.mpr hs.2)).differentiableWithinAt
 rw [rectInt'_congr this,rectInt',rectEdgeIntg.add
   gHolo.rectEdgeIntg (t.rectEdgeIntg' pInRectInterior),smul_add,
   gHolo.vanishesOnRectangle subset_rfl,smul_zero,zero_add]
 exact zz5f zRe_le_wRe zIm_le_wIm pInRectInterior
lemma zz9a {f:ℂ→ℂ} {p:ℂ}
   (f_near_p:f=O[𝓝[≠] p] (1:ℂ→ℂ)):
   ∃ U∈𝓝 p,BddAbove (norm ∘ f '' (U \ {p})):=by
 obtain ⟨c,hc⟩:=f_near_p.bound
 obtain ⟨U,hU,hpU,h⟩:=mem_nhdsWithin.mp hc
 refine ⟨U,hU.mem_nhds hpU,c,?_⟩
 rintro _ ⟨x,hx,rfl⟩
 simpa using h hx
lemma zz43 {z w p:ℂ} {f:ℂ→ℂ}
   (f_cont:ContOn f (Rectangle z w \ {p}))
   (f_near_p:f=O[𝓝[≠] p] (1:ℂ→ℂ)):
   BddAbove (norm ∘ f '' (Rectangle z w \ {p})):=by
 obtain ⟨V,hV,hb⟩:=zz9a f_near_p
 obtain ⟨W,hWV,hW,hpW⟩:=mem_nhds_iff.mp hV
 have hK:IsCompact (Rectangle z w \ W):=(isCompact_uIcc.reProdIm isCompact_uIcc).diff hW
 refine ((hK.bddAbove_image (f_cont.norm.mono fun x hx↦⟨hx.1,by rintro rfl;exact hx.2 hpW⟩)).union
   hb).mono ?_
 rintro _ ⟨x,hx,rfl⟩
 by_cases h:x∈W
 exacts [Or.inr ⟨x,⟨hWV h,hx.2⟩,rfl⟩,Or.inl ⟨x,⟨hx.1,h⟩,rfl⟩]
lemma ResidueTheoremOnRectangleWithSimplePole' {f:ℂ→ℂ} {z w p A:ℂ}
   (zRe_le_wRe:z.re≤w.re) (zIm_le_wIm:z.im≤w.im)
   (pInRectInterior:Rectangle z w∈𝓝 p) (fHolo:HoloOn f (Rectangle z w \ {p}))
   (near_p:(f-(fun s↦A/(s-p)))=O[𝓝[≠] p] (1:ℂ→ℂ)):
   rectInt' f z w=A:=by
 have gHolo:HoloOn (f-fun s↦A/(s-p)) (Rectangle z w \ {p}):=
   fHolo.sub fun s hs↦DifferentiableWithinAt.div (by fun_prop) (by fun_prop) (sub_ne_zero.mpr hs.2)
 obtain ⟨h,hHolo,hEq⟩:=zz27 pInRectInterior gHolo
   (zz43 gHolo.continuousOn near_p)
 exact zz1g zRe_le_wRe zIm_le_wIm pInRectInterior hHolo hEq
end PNT_ResidueCalcOnRectangles
section PNT_ZetaBounds
open Complex Topology Filter Interval Set Asymptotics MeasureTheory
lemma zz0x (a x s:ℂ):a/x^s=a*x^(-s):=by
 rw [divEqMulInv,cpow_neg]
lemma zz5s (x s:ℂ):1/x^s=x^(-s):=by
 convert zz0x 1 x s using 1;simp
lemma zz3v (a x s:ℝ) (hx:0≤x):a/x^s=a*x^(-s):=by
 rw [divEqMulInv,rpNeg hx]
lemma zz0y {x y s:ℝ} (hx:0≤x) (hy:0≤y):
   x^(-s)/y^(-s)=(y/x)^s:=by
 rw [divEqMulInv,rpNeg hx,rpNeg hy,Real.div_rpow hy hx];field_simp
lemma zz5z {x y s:ℝ} (hx:0≤x) (hy:0≤y):
   x^s/y^s=(y/x)^(-s):=by
 convert zz0y (s:=-s) hx hy using 1;simp only [neg_neg]
lemma zzb7 {s:ℂ} (hs1ne:s≠1):
 AnalyticAt ℂ zeta s:=by
 apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
 filter_upwards [eventually_ne_nhds hs1ne] with z hz using diffAtRiemannZeta hz
lemma zz34 {s:ℂ} (hs1ne:s≠1):
   DiffAt ℂ (deriv zeta) s:=by
 exact (zzb7 hs1ne).deriv.differentiableAt
lemma ResidueMult {f g:ℂ→ℂ} {p:ℂ} {U:Set ℂ}
   (g_holc:HoloOn g U) (U_in_nhds:U∈𝓝 p) {A:ℂ}
   (f_near_p:(f-(fun s↦A*(s-p)⁻¹))=O[𝓝[≠] p] (1:ℂ→ℂ)):
   (f*g-(fun s↦A*g p*(s-p)⁻¹))=O[𝓝[≠] p] (1:ℂ→ℂ):=by
 have:(f*g-fun s↦A*g p*(s-p)⁻¹)
     =(f-A • fun s↦(s-p)⁻¹)*g+fun s↦(A*(g s-g p)/(s-p)):=by
   ext;simp;ring
 rw[this]
 have p_in_U:p∈U:=mem_of_mem_nhds U_in_nhds
 refine Asymptotics.IsBigO.add ?_ ?_
 · rw[← mulOne (1:ℂ→ℂ)]
   refine Asymptotics.IsBigO.mul f_near_p ?_
   have g_cont:ContinuousAt g p:=by
     exact (g_holc.continuousOn.continuousWithinAt p_in_U).continuousAt U_in_nhds
   have:=g_cont.norm.isBoundedUnder_le.isBigO_one ℂ
   exact IsBigO.mono this inf_le_left
 ·
   suffices (fun s↦A*((s-p)⁻¹*(g s-g p)))=O[𝓝[≠] p] 1 by
     convert! this using 2
     rw[divEqMulInv]
     ring
   apply cstMulL
   have g_diff:DerivAt g (deriv g p) p:=
       (DifferentiableOn.differentiableAt g_holc U_in_nhds).hasDerivAt
   rw [hasDerivAt_iff_isLittleO] at g_diff
   apply Asymptotics.IsLittleO.isBigO at g_diff
   have:(fun x'↦deriv g p*(x'-p))=O[𝓝 p] fun x'↦x'-p:=by
     apply cstMulL
     exact Asymptotics.isBigO_refl (fun x↦x-p) (𝓝 p)
   have h1:=g_diff.add this
   have h2:(fun x↦g x-g p)=O[𝓝 p] fun x'↦x'-p:=by
     convert! h1 using 2
     simp
     ring
   refine (Asymptotics.isBigO_mul_iff_isBigO_div ?_).mpr ?_
   · filter_upwards [self_mem_nhdsWithin] with x hx
     simp only [mem_compl_iff,memSingIff] at hx
     exact inv_ne_zero (sub_ne_zero.mpr hx)
   · simp only [div_inv_eq_mul]
     refine Asymptotics.IsBigO.mono ?_ inf_le_left
     simpa
lemma zetaExt:∃ g:ℂ→ℂ,Differentiable ℂ g∧g 1=1∧
   ∀ s,s≠1→zeta s=g s/(s-1):=by
 classical
 set g:=Function.update (fun s↦(s-1)*zeta s) 1 1
 have hd (w:ℂ) (hw:w≠1):DiffAt ℂ g w:=
   ((differentiableAt_id.sub_const 1).mul (diffAtRiemannZeta hw)).congr_of_eventuallyEq
     (by filter_upwards [eventually_ne_nhds hw] with x hx;simp [g,hx])
 refine ⟨g,fun w↦?_,by simp [g],fun s hs↦?_⟩
 · rcases eq_or_ne w 1 with rfl | hw
   · exact (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
       (eventually_nhdsWithin_of_forall hd) (continuousAt_update_same.mpr riemannZeta_residue_one)).differentiableAt
   · exact hd w hw
 · simp [g,hs,sub_ne_zero.mpr hs]
lemma zetaLogDerivResidueBigO:
   (-deriv zeta/zeta-fun z↦(z-1)⁻¹)=O[nhdsWithin 1 {1}ᶜ] (1:ℂ→ℂ):=by
 obtain ⟨g,hg,g1,hζ⟩:=zetaExt
 have h0:g 1≠0:=by simp [g1]
 refine (((((hg.analyticAt 1).deriv.continuousAt.div (hg 1).continuousAt h0).neg).norm.isBoundedUnder_le.isBigO_one ℂ).mono nhdsWithin_le_nhds).congr' ?_ EventuallyEq.rfl
 filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds ((hg 1).continuousAt.eventually_ne h0)] with z hz hgz
 have hz:z≠1:=hz
 have hz':z-1≠0:=sub_ne_zero.mpr hz
 have e:zeta=ᶠ[𝓝 z] g/fun w↦w-1:=by
   filter_upwards [eventually_ne_nhds hz] with w hw using hζ w hw
 simp only [Pi.sub_apply,Pi.div_apply,Pi.neg_apply,e.deriv_eq,hζ z hz]
 rw [((hg z).hasDerivAt.div ((hasDerivAt_id' z).sub_const 1) hz').deriv]
 field_simp
 ring
def zeta0 (N:ℕ) (s:ℂ):ℂ:=
 (∑ n∈Finset.range (N+1),1/(n:ℂ)^s)+
 (- N^(1-s))/(1-s)+(- N^(-s))/2
     +s*∫ x in Ioi (N:ℝ),(⌊x⌋+1/2-x)/(x:ℂ)^(s+1)
lemma zeta0_apply (N:ℕ) (s:ℂ):zeta0 N s=
   (∑ n∈Finset.range (N+1),1/(n:ℂ)^s)+
   ((- N^(1-s))/(1-s)+(- N^(-s))/2
     +s*∫ x in Ioi (N:ℝ),(⌊x⌋+1/2-x)*(x:ℂ)^(-(s+1))):=by
 simp_rw [zeta0,zz0x];ring
lemma Real.diffAt_cpow_const_of_ne (s:ℂ) {x:ℝ} (xpos:0<x):
   DiffAt ℝ (fun (x:ℝ)↦(x:ℂ)^s) x:=by
 apply DifferentiableAt.comp_ofReal (e:=fun z↦z^s)
 apply DifferentiableAt.cpow (by simp) (by simp) (by simp [xpos])
lemma Complex.one_div_cpow_eq {s:ℂ} {x:ℝ} (x_ne:x≠0):
   1/(x:ℂ)^s=(x:ℂ)^(-s):=by
 refine (eq_one_div_of_mul_eq_one_left ?_).symm
 rw [← cpow_add _ _ <| mod_cast x_ne,neg_add_cancel,cpow_zero]
lemma zzaf {φ:ℝ→ℂ} {a b:ℝ} (apos:0≤a) (a_lt_b:a<b)
   (φDiff:∀ x∈[[a,b]],DerivAt φ (deriv φ x) x)
   (derivφCont:ContOn (deriv φ) [[a,b]]):
   ∑ n∈Finset.Ioc ⌊a⌋₊ ⌊b⌋₊,φ n=
     (∫ x in a..b,φ x)+(⌊b⌋₊+1/2-b)*φ b-(⌊a⌋₊+1/2-a)*φ a
       - ∫ x in a..b,(⌊x⌋+1/2-x)*deriv φ x:=by
 rw [uIccLe a_lt_b.le] at φDiff
 convert zz25 apos a_lt_b.le (fun t ht↦(φDiff t ht).differentiableAt) derivφCont using 1
 unfold B1
 push_cast
 suffices ∫ (x:ℝ) in a..b,(↑⌊x⌋+1/2-↑x)*deriv φ x=-∫ (t:ℝ) in a..b,deriv φ t*(↑t-↑⌊t⌋₊-1/2) by
   rw [this]
   ring_nf!
 rw [← intNeg]
 refine intCongr fun x hx↦?_
 rw [uIccLe a_lt_b.le,mem_Icc] at hx
 rw [← Int.natCast_floor_eq_floor arith]
 norm_cast
 push_cast
 ring
lemma zz3o {a b:ℕ} (ha:a∈Ioo 0 b) {x:ℝ} (x_in:x∈[[(a:ℝ),b]]):
   0<x:=by
 rw [uIccLe (by exact_mod_cast ha.2.le),mem_Icc] at x_in
 linarith [(by exact_mod_cast ha.1:(0:ℝ)<a)]
lemma zz16₁ {a b:ℕ} {s:ℂ} (hs1ne:s≠1) (ha:a∈Ioo 0 b):
   (∫ (x:ℝ) in a..b,1/(x:ℂ)^s)=
   (b^(1-s)-a^(1-s))/(1-s):=by
 convert integral_cpow (a:=a) (b:=b) (r:=-s) ?_ using 1
 · refine intCongr fun x hx↦one_div_cpow_eq ?_
   exact (zz3o ha hx).ne'
 · norm_cast;ring_nf
 · right;refine ⟨(by grind),?_⟩
   exact fun hx↦(lt_self_iff_false 0).mp <| zz3o ha hx
lemma zz16φDiff {s:ℂ} {x:ℝ} (xpos:0<x):
   DerivAt (fun (t:ℝ)↦1/(t:ℂ)^s) (deriv (fun (t:ℝ)↦1/(t:ℂ)^s) x) x:=by
 exact hasDerivAt_deriv_iff.mpr <|
   DifferentiableAt.div (diffAtCst _)
     (Real.diffAt_cpow_const_of_ne s xpos) (by simp [cpow_eq_zero_iff,xpos.ne'])
lemma zz16φderiv {s:ℂ} (s_ne_zero:s≠0) {x:ℝ} (xpos:0<x):
   deriv (fun (t:ℝ)↦1/(t:ℂ)^s) x=(fun (x:ℝ)↦-s*(x:ℂ)^(-(s+1))) x:=by
 let r:=-s-1
 have r_add1_ne_zero:r+1≠0:=fun hr↦by simp [neg_ne_zero.mpr s_ne_zero,r] at hr
 have r_ne_neg1:r≠-1:=fun hr↦(hr ▸ r_add1_ne_zero) <| by norm_num
 have hasDeriv:=hasDerivAt_ofReal_cpow_const' xpos.ne' r_ne_neg1
 have:=hasDeriv.deriv ▸ deriv_const_mul (-s) (hasDeriv).differentiableAt
 convert! this using 2
 · ext y
   by_cases y_zero:(y:ℂ)=0
   · simp only [y_zero,ne_eq,s_ne_zero,not_false_eq_true,zero_cpow,div_zero,
     r_add1_ne_zero,zero_div,mulZero]
   · have:(y:ℂ)^s≠0:=fun hy↦y_zero ((cpow_eq_zero_iff _ _).mp hy).1
     simp only [oneDiv,sub_add_cancel,cpow_neg,negMul,r]
     field_simp
 · simp only [r]
   ring_nf
lemma ZetaSum_aux1derivφCont {s:ℂ} (s_ne_zero:s≠0) {a b:ℕ} (ha:a∈Ioo 0 b):
   ContOn (deriv (fun (t:ℝ)↦1/(t:ℂ)^s)) [[a,b]]:=by
 have:EqOn _ (fun (t:ℝ)↦-s*(t:ℂ)^(-(s+1))) [[a,b]]:=
   fun x hx↦zz16φderiv s_ne_zero <| zz3o ha hx
 refine contOfR.continuousOn.cpow_const ?_ |>.const_smul (c:=-s) |>.congr this
 exact fun x hx↦ofReal_mem_slitPlane.mpr <| zz3o ha hx
lemma zz16 {a b:ℕ} {s:ℂ} (hs1ne:s≠1) (s_ne_zero:s≠0) (ha:a∈Ioo 0 b):
   ∑ n∈Finset.Ioc a b,1/(n:ℂ)^s=
   (b^(1-s)-a^(1-s))/(1-s)+1/2*(1/b^(s))-1/2*(1/a^s)
     +s*∫ x in a..b,(⌊x⌋+1/2-x)*(x:ℂ)^(-(s+1)):=by
 let φ:=fun (x:ℝ)↦1/(x:ℂ)^s
 let φ':=fun (x:ℝ)↦-s*(x:ℂ)^(-(s+1))
 have xpos:∀ x∈[[(a:ℝ),b]],0<x:=fun x hx↦zz3o ha hx
 have φDiff:∀ x∈[[(a:ℝ),b]],DerivAt φ (deriv φ x) x:=
   fun x hx↦zz16φDiff (xpos x hx)
 have φderiv:∀ x∈[[(a:ℝ),b]],deriv φ x=φ' x:=by
   exact fun x hx↦zz16φderiv s_ne_zero (xpos x hx)
 have derivφCont:ContOn (deriv φ) [[a,b]]:=ZetaSum_aux1derivφCont s_ne_zero ha
 convert zzaf arith (by exact_mod_cast ha.2) φDiff derivφCont using 1
 · congr <;> simp only [floorNat]
 · rw [floorNat,floorNat,← intCstMul]
   simp_rw [mul_div,← mul_div,φ,zz16₁ hs1ne ha]
   conv=> rhs;rw [sub_eq_add_neg]
   congr;any_goals norm_cast;simp only [oneDiv,add_sub_cancel_left]
   rw [← intNeg,intCongr]
   simp only [φ,oneDiv] at φderiv
   intro x hx;simp_rw [φderiv x hx,φ'];ring_nf
lemma ZetaSum_aux1_1' {a b x:ℝ} (apos:0<a) (hx:x∈Icc a b):0<x:=
 ltLtLe apos hx.1
lemma zz5n {a b x:ℝ} (apos:0<a) (a_lt_b:a<b) (hx:x∈[[a,b]]):0<x:=
 ltLtLe apos (uIccLe a_lt_b.le ▸ hx).1
lemma zzc0 {a b:ℝ} {c:ℝ} (apos:0<a) (a_lt_b:a<b)
   (h:c≠0∧0∉[[a,b]]):
   ∫ (x:ℝ) in a..b,1/x^(c+1)=(a^(-c)-b^(-c))/c:=by
 rw [(by ring:(a^(-c)-b^(-c))/c=(b^(-c)-a^(-c))/(-c))]
 have:=integral_rpow (a:=a) (b:=b) (r:=-c-1) (Or.inr ⟨by simp [h.1],h.2⟩)
 simp only [sub_add_cancel] at this
 rw [← this]
 apply intCongr
 intro x hx
 have:0≤x:=(zz5n apos a_lt_b hx).le
 simp [zz3v _ _ _ this,sub_eq_add_neg,add_comm]
lemma zz1e (x:ℝ):‖(⌊x⌋+1/2-x)‖≤1/2:=
 abs_le.mpr ⟨(by linarith [Int.lt_floor_add_one x]),(by linarith [Int.floor_le x])⟩
lemma ZetaSum_aux1_4' (x:ℝ) (hx:0<x) (s:ℂ):
     ‖(⌊x⌋+1/2-(x:ℝ))/(x:ℂ)^(s+1)‖=
     ‖⌊x⌋+1/2-x‖/x^((s+1).re):=by
 simp_rw [norm_div,normCpowEqRpRePos hx,← normReal]
 simp
lemma zzbz {a b:ℝ} (apos:0<a) (a_lt_b:a<b) {s:ℂ}:
 ∫ (x:ℝ) in a..b,‖(↑⌊x⌋+(1:ℝ)/2-↑x)/(x:ℂ)^(s+1)‖=
   ∫ (x:ℝ) in a..b,|⌊x⌋+1/2-x|/x^(s+1).re:=by
 apply intCongr
 exact fun x hx↦ZetaSum_aux1_4' x (zz5n apos a_lt_b hx) s
lemma zzba {a b:ℝ} (apos:0<a) {s:ℂ} (x:ℝ)
 (h:x∈Icc a b):|↑⌊x⌋+1/2-x|/x^(s.re+1)≤1/x^(s.re+1):=by
 apply divMonoR _ _
 · exact leTrans (zz1e x) numR
 · apply rpowNN <| leLt (ZetaSum_aux1_1' apos h)
lemma zz7y {a b:ℝ} (apos:0<a) (a_lt_b:a<b) {s:ℂ} (σpos:0<s.re):
 IntervalIntegrable (fun u↦1/u^(s.re+1)) MeasureTheory.volume a b:=by
 refine contOnConst.div ?_ ?_ |>.intervalIntegrable_of_Icc (leLt a_lt_b)
 · exact contOnId.rpow_const fun x hx↦Or.inl (neGt <| ZetaSum_aux1_1' apos hx)
 · exact fun x hx h↦by rw [Real.rpow_eq_zero] at h <;> linarith [ZetaSum_aux1_1' apos hx]
lemma zz15:Measurable fun (u:ℝ)↦↑⌊u⌋+1/2-u:=by
 refine Measurable.add ?_ measurable_const |>.sub measurable_id
 exact Measurable.comp (by exact fun _ _↦trivial) Int.measurable_floor
lemma zzb9 {a b:ℝ} {s:ℂ}:
   let g:ℝ→ℝ:=fun u↦|↑⌊u⌋+1/2-u|/u^(s.re+1);
   AEStronglyMeasurable g
     (Measure.restrict volume (Ι a b)):=by
 intro
 refine (Measurable.div ?_ <| measurable_id.pow_const _).aestronglyMeasurable
 exact _root_.continuous_abs.measurable.comp zz15
lemma zzb8 {a b:ℝ} (apos:0<a) (a_lt_b:a<b) {s:ℂ} (σpos:0<s.re):
 IntervalIntegrable (fun u↦|↑⌊u⌋+1/2-u|/u^(s.re+1)) MeasureTheory.volume a b:=by
 set g:ℝ→ℝ:=(fun u↦|↑⌊u⌋+1/2-u|/u^(s.re+1))
 apply zz7y apos a_lt_b σpos |>.mono_fun zzb9 ?_
 filter_upwards with x
 simp only [normEqAbs,oneDiv,norm_inv,abs_div,_root_.abs_abs]
 conv=> rw [divEqMulInv,← oneDiv];rhs;rw [← oneMul |x^(s.re+1)|⁻¹]
 refine mulLeMul ?_ (le_refl _) (by simp) <| by norm_num
 exact leTrans (zz1e x) <| by norm_num
lemma zzby {a b:ℝ} (apos:0<a) (a_lt_b:a<b) {s:ℂ} (σpos:0<s.re):
 ∫ (x:ℝ) in a..b,|⌊x⌋+1/2-x|/x^(s.re+1)≤
   ∫ (x:ℝ) in a..b,1/x^(s.re+1):=by
 apply intMonoOn (leLt a_lt_b) ?_ ?_
 · exact zzba apos
 · exact zzb8 apos a_lt_b σpos
 · exact zz7y apos a_lt_b σpos
lemma zzck {a b:ℝ} (apos:0<a) (a_lt_b:a<b) {s:ℂ} (σpos:0<s.re):
   ∫ x in a..b,‖(⌊x⌋+1/2-x)/(x:ℂ)^(s+1)‖≤
     (a^(-s.re)-b^(-s.re))/s.re:=by
 calc
   _=∫ x in a..b,|(⌊x⌋+1/2-x)|/x^(s+1).re:=zzbz apos a_lt_b
   _≤∫ x in a..b,1/x^(s.re+1):=zzby apos a_lt_b σpos
   _=(a^(-s.re)-b^(-s.re))/s.re:=?_
 refine zzc0 (c:=s.re) apos a_lt_b ⟨neGt σpos,?_⟩
 exact fun h↦(lt_self_iff_false 0).mp <| zz5n apos a_lt_b h
lemma Finset.Ioc_eq_Ico (M N:ℕ):Finset.Ioc N M=Finset.Ico (N+1) (M+1):=by
 ext a;simp only [Finset.mem_Ioc,memIco];constructor <;> intro ⟨h₁,h₂⟩ <;> omega
lemma Finset.Icc_eq_Ico (M N:ℕ):Finset.Icc N M=Finset.Ico N (M+1):=by
 ext a;simp only [memIcc,memIco];constructor <;> intro ⟨h₁,h₂⟩ <;> omega
lemma zz93 {N:ℕ} {f:ℕ→ℂ} (hf:Summable f):
   Tends (fun (k:ℕ)↦∑ n∈Finset.Ico N k,f n) top (𝓝 (∑' (n:ℕ),f (n+N))):=by
 have:=Summable.hasSum_iff_tendsto_nat hf (m:=∑' (n:ℕ),f n) |>.mp hf.hasSum
 have const:=tendsto_const_nhds (α:=ℕ) (x:=∑ i∈Finset.range N,f i) (f:=top)
 have:=Filter.Tendsto.sub this const
 rw [← hf.sum_add_tsum_nat_add N,add_comm,add_sub_cancel_right] at this
 apply this.congr'
 filter_upwards [memTop (N+1)]
 intro M hM
 rw [Finset.sum_Ico_eq_sub]
 linarith
lemma Complex.cpow_lim {s:ℂ} (s_re_gt:1<s.re):
   Tends (fun (x:ℕ)↦(x:ℂ)^(1-s)) top (𝓝 0):=by
 have one_sub_s_re_ne:(1-s).re≠0:=by simp only [sub_re,one_re];linarith
 rw [tendsto_zero_iff_norm_tendsto_zero]
 simp_rw [Complex.norm_natCast_cpow_of_re_ne_zero _ (one_sub_s_re_ne)]
 rw [(by simp only [sub_re,one_re,neg_sub]:(1-s).re=-(s-1).re)]
 apply (tendsto_rpow_neg_atTop _).comp tendstoNatTopTop;simp [s_re_gt]
lemma Complex.cpow_inv_lim {s:ℂ} (hs:0<s.re):
   Tends (fun (x:ℕ)↦((x:ℂ)^s)⁻¹) top (𝓝 0):=by
 rw [tendsto_zero_iff_norm_tendsto_zero]
 simp_rw [norm_inv,Complex.norm_natCast_cpow_of_re_ne_zero _ <| neGt hs]
 apply Filter.Tendsto.inv_tendsto_atTop
 exact (tendstoRpTop hs).comp tendstoNatTopTop
lemma zz9q:∃ C,∀ (x:ℝ),‖⌊x⌋+1/2-x‖≤C:=by
 use 1/2;exact zz1e
lemma ZetaSum_aux3 {N:ℕ} {s:ℂ} (s_re_gt:1<s.re):
   Tends (fun k↦∑ n∈Finset.Ioc N k,1/(n:ℂ)^s) top
   (𝓝 (∑' (n:ℕ),1/(n+N+1:ℂ)^s)):=by
 let f:=fun (n:ℕ)↦1/(n:ℂ)^s
 have hf:=summable_one_div_nat_cpow.mpr s_re_gt
 simp_rw [Finset.Ioc_eq_Ico]
 convert zz93 (f:=fun n↦f (n+1)) (N:=N) ?_ using 1
 · ext k
   rw [Finset.sum_Ico_add']
 · congr;ext n;simp only [oneDiv,castAdd,castOne,f]
 · rwa [summable_nat_add_iff (k:=1)]
lemma zz14 {N:ℕ} (N_pos:0<N) {s:ℂ} (s_re_gt:0<s.re):
   MeasureTheory.IntegrableOn (fun (x:ℝ)↦(⌊x⌋+1/2-x)*(x:ℂ)^(-(s+1))) (Ioi N)
   MeasureTheory.volume:=by
 obtain ⟨c,hc⟩:=zz9q
 apply bddMul (c:=c) ?_ ?_
 · apply aeAll
   convert hc;simp only [← normReal];simp
 · apply integrableOn_Ioi_cpow_iff posR |>.mpr (by simp [s_re_gt])
 · refine Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
   exact Measurable.comp (by exact fun _ _↦trivial) Int.measurable_floor
lemma ZetaSum_aux2 {N:ℕ} (N_pos:0<N) {s:ℂ} (s_re_gt:1<s.re):
   ∑' (n:ℕ),1/(n+N+1:ℂ)^s=
   (- N^(1-s))/(1-s)-N^(-s)/2
     +s*∫ x in Ioi (N:ℝ),(⌊x⌋+1/2-x)*(x:ℂ)^(-(s+1)):=by
 have s_ne_zero:s≠0:=fun hs↦by linarith [zero_re ▸ hs ▸ s_re_gt]
 have hs1ne:s≠1:=fun hs↦(lt_self_iff_false _).mp <| one_re ▸ hs ▸ s_re_gt
 apply tendsto_nhds_unique (X:=ℂ) (Y:=ℕ) (l:=top)
   (f:=fun k↦((k:ℂ)^(1-s)-(N:ℂ)^(1-s))/(1-s)+
     1/2*(1/↑k^s)-1/2*(1/↑N^s)
     +s*∫ (x:ℝ) in (N:ℝ)..k,(⌊x⌋+1/2-x)*(x:ℂ)^(-(s+1)))
   (b:=(- N^(1-s))/(1-s)-N^(-s)/2
     +s*∫ x in Ioi (N:ℝ),(⌊x⌋+1/2-x)*(x:ℂ)^(-(s+1)))
 · apply Filter.Tendsto.congr'
     (f₁:=fun (k:ℕ)↦∑ n∈Finset.Ioc N k,1/(n:ℂ)^s) (l₁:=top)
   · apply evTop.mpr
     use N+1
     intro k hk
     exact zz16 (a:=N) (b:=k) hs1ne s_ne_zero ⟨N_pos,hk⟩
   · exact ZetaSum_aux3 s_re_gt
 · apply (Tendsto.sub ?_ ?_).add (cstMul _ ?_)
   · rw [(by ring:-↑N^(1-s)/(1-s)=(0-↑N^(1-s))/(1-s)+0)]
     apply cpow_lim s_re_gt |>.sub_const _ |>.div_const _ |>.add
     simp_rw [mul_comm_div,oneMul,oneDiv,(by congr;ring:𝓝 (0:ℂ)=𝓝 ((0:ℂ)/2))]
     apply Tendsto.div_const <| cpow_inv_lim posR
   · simp_rw [mul_comm_div,oneMul,oneDiv,cpow_neg];exact tendsto_const_nhds
   · exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a:=N)
       (b:=(fun (n:ℕ)↦(n:ℝ)))
       (zz14 N_pos <| by positivity) tendstoNatTopTop
lemma zzcj (N:ℕ) (Npos:1≤N) {σ t:ℝ} (σpos:0<σ):
   ‖∫ x in Ioi (N:ℝ),(⌊x⌋+1/2-x)/(x:ℂ)^((σ+t*I)+1)‖
   ≤N^(-σ)/σ:=by
 apply leTrans (by apply norm_integral_le_integral_norm)
 apply le_of_tendsto (x:=top (α:=ℝ)) (f:=fun (t:ℝ)↦∫ (x:ℝ) in N..t,
   ‖(⌊x⌋+1/2-x)/(x:ℂ)^(σ+t*I+1)‖) ?_ ?_
 · apply intervalIntegral_tendsto_integral_Ioi (μ:=volume) (l:=top) (b:=id)
     (f:=fun (x:ℝ)↦‖(⌊x⌋+1/2-x)/(x:ℂ)^(σ+t*I+1)‖) N ?_ ?_ |>.congr' ?_
   · filter_upwards [memTop ((N:ℝ))]
     intro u hu
     simp only [id_eq,intLe hu,norm_div]
     apply setIntCongr (by simp)
     intro x hx;beta_reduce
     iterate 2 (rw [normCpowEqRpRePos (by linarith [hx.1])])
     simp
   · apply IntegrableOn.integrable ?_ |>.norm
     convert! zz14 (s:=σ+t*I) Npos (by simp [σpos]) using 1
     simp_rw [divEqMulInv,cpow_neg]
   · exact fun ⦃_⦄ a↦a
 · filter_upwards [memTop (N+1:ℝ)] with t ht
   have:(N^(-σ)-t^(-σ))/σ≤N^(-σ)/σ:=
     div_le_div_iff_of_pos_right σpos |>.mpr (by simp [rpowNN arith])
   apply leTrans ?_ this
   convert! zzck (a:=N) (b:=t) posR arith ?_ <;> simp [σpos]
lemma zzad (N:ℕ) (Npos:1≤N) {σ t:ℝ} (hσ:σ∈Ioc 0 2) (ht:2≤|t|):
   ‖(σ+t*I)*∫ x in Ioi (N:ℝ),(⌊x⌋+1/2-x)/(x:ℂ)^((σ+t*I)+1)‖
   ≤2*|t| *N^(-σ)/σ:=by
 rw [norm_mul,mul_div_assoc]
 rw [Set.mem_Ioc] at hσ
 apply mulLeMul ?_ (zzcj N Npos hσ.1) (norm_nonneg _) posR
 refine leTrans (by apply norm_add_le) ?_
 simp only [Complex.norm_of_nonneg hσ.1.le,Complex.norm_mul,normReal,normEqAbs,norm_I,
   mulOne]
 linarith [hσ.2]
lemma isOpen_aux:IsOpen {z:ℂ | z≠1∧0<z.re}:=by
 refine IsOpen.inter isOpen_ne ?_
 exact isOpen_lt (g:=fun (z:ℂ)↦z.re) (by continuity) (by continuity)
lemma zz65 {r:ℝ} (rneg:r<0) {N:ℕ} (Npos:0<N):
   IntegrableOn (fun (x:ℝ)↦‖x^(r-1)‖*‖ln x‖) <| Ioi N:=by
 apply monoSet (hst:=Set.Ioi_subset_Ici <| le_refl (N:ℝ))
 apply LocallyIntegrableOn.integrableOn_of_isBigO_atTop (g:=fun x↦x^(r/2-1))
 · apply ContinuousOn.abs ?_ |>.mul ?_ |>.locallyIntegrableOn (by simp)
   · apply rp (by fun_prop) (by fun_prop)
     intro x hx;left;contrapose! Npos with h;exact_mod_cast h ▸ mem_Ici.mp hx
   · apply contId.continuousOn.log ?_ |>.abs
     intro x hx;simp only [id_eq];contrapose! Npos with h;exact_mod_cast h ▸ mem_Ici.mp hx
 · have:=isLittleO_log_rpow_atTop (r:=-r/2) arith |>.isBigO
   rw [Asymptotics.isBigO_iff_eventually,evTop] at this
   obtain ⟨C,hC⟩:=this
   have hh:=hC C (by simp)
   rw [Asymptotics.isBigO_atTop_iff_eventually_exists]
   have:=evTop.mp hh
   obtain ⟨x0,hx₀⟩:=this
   filter_upwards [hh,memTop x0,memTop 1]
   intro x hx x_gt x_pos
   use C
   intro y hy
   simp only [norm_mul,normEqAbs,_root_.abs_abs]
   simp only [normEqAbs] at hx
   have y_pos:0<y:=arith
   have:y^(r/2-1)=y^(r-1)*y^(-r/2):=by
     rw [← rpAdd y_pos];ring_nf
   rw [this,abs_mul]
   have y_gt:y≥x0:=arith
   have:=hx₀ y y_gt
   simp only [normEqAbs] at this
   rw [← mulAssoc,mulComm C,mulAssoc]
   exact mulMonoL (hbc:=this) (a:=|y^(r-1)|) (ha:=by simp)
 · have:=integrableOn_Ioi_rpow_iff (s:=r/2-1) (t:=N) (by simp [Npos]) |>.mpr
     (by linarith [rneg])
   exact integrableOn_Ioi_iff_integrableAtFilter_atTop_nhdsWithin.mp this |>.1
lemma zz6d {N:ℕ} (Npos:0<N) {s:ℂ} (s_re_gt:0<s.re):
   IntegrableOn (fun (x:ℝ)↦(⌊x⌋+1/2-x)*(x:ℂ)^(-(s+1))*(-ln x)) (Ioi N)
   volume:=by
 simp_rw [mulAssoc]
 obtain ⟨c,hc⟩:=zz9q
 apply bddMul (c:=c) ?_ ?_ ?_
 · simp only [neg_add_rev,mul_neg,add_comm,← sub_eq_add_neg]
   apply integrable_norm_iff ?_ |>.mp ?_ |>.neg
   · apply ContinuousOn.mul ?_ ?_ |>.aestronglyMeasurable (by simp)
     · intro x hx
       apply ContinuousWithinAt.cpow ?_ contConst.continuousWithinAt ?_
       · exact RCLike.continuous_ofReal.continuousWithinAt
       · simp only [ofReal_mem_slitPlane];linarith [mem_Ioi.mp hx]
     · apply RCLike.continuous_ofReal.continuousOn.comp ?_ (mapsTo_image _ _)
       refine contId.continuousOn.log ?_
       intro x hx;simp only [id_eq];linarith [mem_Ioi.mp hx]
   · simp only [norm_mul,normReal]
     have:=zz65 (r:=-s.re) arith Npos
     apply IntegrableOn.congr_fun this ?_ (by simp)
     intro x hx
     simp only [mul_eq_mul_right_iff,norm_eq_zero,Real.log_eq_zero]
     left
     have xpos:0<x:=by linarith [mem_Ioi.mp hx]
     simp [normCpowEqRpRePos xpos,Real.abs_rpow_of_nonneg xpos.le,
       abs_eq_self.mpr xpos.le]
 · apply Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
   exact Measurable.comp (fun _ _↦trivial) Int.measurable_floor
 · apply aeAll
   convert hc with _ x;simp only [← normReal];simp
lemma zz7m {N:ℕ} (Npos:0<N) {s:ℂ} (hs:s∈{s | 0<s.re}):
 DerivAt (fun z↦∫ x in Ioi (N:ℝ),(⌊x⌋+1/2-x)*(x:ℂ)^(-z-1))
   (∫ x in Ioi (N:ℝ),(⌊x⌋+1/2-x)*(x:ℂ)^(- s-1)*(- ln x)) s:=by
 simp only [memPred] at hs
 set f:ℝ→ℂ:=fun x↦(⌊x⌋:ℂ)+1/2-x
 set F:ℂ→ℝ→ℂ:=fun s x↦(x:ℂ)^(- s-1)*f x
 set F':ℂ→ℝ→ℂ:=fun s x↦(x:ℂ)^(- s-1)*(- ln x)*f x
 set ε:=s.re/2
 have hε0:0<ε:=by aesop
 set bound:ℝ→ℝ:=fun x↦|x^(- s.re/2-1)| *|ln x|
 let μ:Measure ℝ:=volume.restrict (Ioi (N:ℝ))
 have hF_meas:∀ᶠ (z:ℂ) in 𝓝 s,AEStronglyMeasurable (F z) μ:=by
   have:{z:ℂ | 0<z.re}∈𝓝 s:=by
     rw [mem_nhds_iff]
     refine ⟨{z | 0<z.re},fun ⦃a⦄ a↦a,isOpen_lt contConst Complex.continuous_re,hs⟩
   filter_upwards [this] with z hz
   convert! zz14 Npos hz |>.aestronglyMeasurable using 1
   simp only [F,f];ext x;ring_nf
 have hF_int:Intg (F s) μ:=by
   convert! zz14 Npos hs |>.integrable using 1
   simp only [F,f];ext x;ring_nf
 have hF'_meas:AEStronglyMeasurable (F' s) μ:=by
   convert! zz6d Npos hs |>.aestronglyMeasurable using 1
   simp only [F',f];ext x;ring_nf
 have IoiSubIoi1:(Ioi (N:ℝ))⊆{x | 1<x}:=
     fun x hx↦ltLeLt (by simp only [Nat.one_le_cast];omega) <| mem_Ioi.mp hx
 have measSetIoi1:MeasurableSet {x:ℝ | 1<x}:=(isOpen_lt' 1).measurableSet
 have h_bound1:
   ∀ᵐ (x:ℝ) ∂volume.restrict {x | 1<x},∀ z∈Metric.ball s ε,‖F' z x‖≤bound x:=by
   filter_upwards [self_mem_ae_restrict measSetIoi1] with x hx
   intro z hz
   simp only [F',f,bound]
   calc _=‖(x:ℂ)^(-z-1)‖*‖-(ln x)‖*‖(⌊x⌋+1/2-x)‖:=by
           simp only [mul_neg,oneDiv,negMul,norm_neg,norm_mul,normReal,normEqAbs,
             ← (by simp:(((⌊x⌋+2⁻¹-x):ℝ):ℂ)=(⌊x⌋:ℂ)+2⁻¹-↑x),
             normReal]
        _=‖x^(-z.re-1)‖*‖-(ln x)‖*‖(⌊x⌋+1/2-x)‖:=?_
        _=|x^(-z.re-1)| *|(ln x)| *|(⌊x⌋+1/2-x)|:=by simp
        _≤_:=?_
   · congr! 2
     simp only [normEqAbs,normCpowEqRpRePos arith,
       sub_re,neg_re,one_re]
     apply abs_eq_self.mpr ?_ |>.symm
     positivity
   · rw [mulComm,← mulAssoc]
     apply mulMonoR ?_ <| abs_nonneg _
     simp only [Metric.mem_ball,ε,distEq] at hz
     apply leTrans (b:=1*|x^(-z.re-1)|)
     · apply mulMonoR (leTrans (zz1e _) numR) <| abs_nonneg _
     · simp_rw [oneMul,Real.abs_rpow_of_nonneg (by linarith:0≤x)]
       apply rpowExpLe <| le_abs.mpr (by left;exact hx.le)
       have:=abs_le.mp <| leTrans (abs_re_le_norm (z-s)) hz.le
       simp only [sub_re,neg_le_sub_iff_le_add,tsub_le_iff_right] at this
       linarith [this.1]
 have h_bound:∀ᵐ x ∂μ,∀ z∈Metric.ball s ε,‖F' z x‖≤bound x:=by
   apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
   exact h_bound1
 have bound_integrable:Intg bound μ:=by
   simp only [bound]
   convert! zz65 (r:=-s.re/2) arith Npos using 0
 have h_diff:∀ᵐ x ∂μ,∀ z∈Metric.ball s ε,DerivAt (fun w↦F w x) (F' z x) z:=by
   simp only [F,F',f]
   apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
   filter_upwards [h_bound1,self_mem_ae_restrict measSetIoi1] with x _ one_lt_x
   intro z hz
   convert! HasDerivAt.mul_const (c:=fun (w:ℂ)↦(x:ℂ)^(-w-1))
     (c':=(x:ℂ)^(-z-1)*-ln x) (d:=(⌊x⌋:ℝ)+1/2-x) ?_ using 1
   convert! HasDerivAt.comp (h:=fun w↦-w-1) (h':=-1) (h₂:=fun w↦x^w)
     (h₂':=x^(-z-1)*ln x) (x:=z) ?_ ?_ using 0
   · simp only [mul_neg,mulOne];congr! 2
   · convert! HasDerivAt.const_cpow (c:=(x:ℂ)) (f:=fun w↦w) (f':=1) (x:=-z-1)
       (hasDerivAt_id _) ?_ using 1
     · simp only [mulOne,mul_eq_mul_left_iff,cpow_eq_zero_iff,ofReal_eq_zero,ne_eq]
       left
       rw [Complex.ofReal_log]
       linarith
     · right
       intro h
       simp only [Metric.mem_ball,ε,distEq,
         neg_eq_iff_eq_neg.mp <| sub_eq_zero.mp h] at hz
       have:=(abs_le.mp <| leTrans (abs_re_le_norm (-1-s)) hz.le).1
       simp only [sub_re,neg_re,one_re,neg_le_sub_iff_le_add,le_neg_add_iff_add_le] at this
       linarith
   · apply hasDerivAt_id _ |>.neg |>.sub_const
 convert! (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=F') (x₀:=s)
   (s:=Metric.ball s ε) (bound:=bound) (μ:=μ) (Metric.ball_mem_nhds s hε0)
   hF_meas hF_int hF'_meas h_bound bound_integrable h_diff).2 using 3
 · ext a;simp only [oneDiv,F,f];ring_nf
 · simp only [oneDiv,mul_neg,negMul,neg_inj,F',f];ring_nf
def ζ₀' (N:ℕ) (s:ℂ):ℂ:=
   ∑ n∈Finset.range (N+1),-1/(n:ℂ)^s*ln n+
   (-N^(1-s)/(1-s)^2+ln N*N^(1-s)/(1-s))+
   ln N*N^(-s)/2+
   (1*(∫ x in Ioi (N:ℝ),(⌊x⌋+1/2-x)*(x:ℂ)^(- s-1))+
   s*∫ x in Ioi (N:ℝ),(⌊x⌋+1/2-x)*(x:ℂ)^(- s-1)*(- ln x))
lemma zz5g {N:ℕ} (Npos:0<N) (s:ℂ):
   DerivAt (fun x:ℂ↦-(N:ℂ)^(-x)/2) (-((- ln N)*(N:ℂ)^(-s))/2) s:=by
 convert! hasDerivAt_neg' s |>.const_cpow (c:=N) (by aesop) |>.neg |>.div_const _ using 1
 simp [mulComm]
lemma zz62 (N:ℕ) {z:ℂ} (z_ne_zero:z≠0):
   DerivAt (fun z↦-(N:ℂ)^z/z)
     (((N:ℂ)^z/z^2)-(ln N*N^z/z)) z:=by
 simp_rw [divEqMulInv]
 convert! HasDerivAt.mul (c:=fun z↦-(N:ℂ)^z) (d:=fun z↦z⁻¹)
   (c':=-(N:ℂ)^z*ln N)
   (d':=-(z^2)⁻¹) ?_ ?_ using 1
 · simp only [natCast_log,negMul,mul_neg,neg_neg]
   ring_nf
 · simp only [natCast_log,negMul]
   apply HasDerivAt.neg
   convert! HasDerivAt.const_cpow (c:=(N:ℂ)) (f:=id) (f':=1) (x:=z) (hasDerivAt_id z)
     (by simp [z_ne_zero]) using 1
   simp only [id_eq,mulOne]
 · exact hasDerivAt_inv z_ne_zero
lemma zz81 {N:ℕ} (Npos:0<N) {s:ℂ} (reS_pos:0<s.re) (hs1ne:s≠1):
   DerivAt (zeta0 N) (ζ₀' N s) s:=by
 unfold zeta0 ζ₀'
 apply HasDerivAt.fun_sum ?_ |>.add ?_ |>.add ?_ |>.add ?_
 · intro n _
   convert! hasDerivAt_neg' s |>.const_cpow (c:=n) (by aesop) using 1
   all_goals (ring_nf;simp [cpow_neg])
 · convert! HasDerivAt.comp (h₂:=fun z↦-(N:ℂ)^z/z) (h:=fun z↦1-z) (h':=-1)
     (h₂':=((N:ℂ)^(1-s)/(1-s)^2-ln (N:ℝ)*(N:ℂ)^(1-s)/(1-s)))
     (x:=s) ?_ ?_ using 1
   · ring_nf
   · exact zz62 N (by rw [sub_ne_zero];exact hs1ne.symm)
   · convert! hasDerivAt_const s _ |>.sub (hasDerivAt_id _) using 1;simp
 · convert! zz5g Npos s using 1;simp only [natCast_log,negMul,neg_neg]
 · simp_rw [zz0x,neg_add,← sub_eq_add_neg]
   convert! hasDerivAt_id s |>.mul <| zz7m Npos reS_pos using 1
lemma HoloOn_zeta0 {N:ℕ} (N_pos:0<N):
   HoloOn (zeta0 N) {s:ℂ | s≠1∧0<s.re}:=
 fun _ ⟨hs₁,hs₂⟩↦(zz81 N_pos hs₂ hs₁).differentiableAt.differentiableWithinAt
lemma HoloOn_zeta:
   HoloOn zeta {s:ℂ | s≠1}:=by
 intro z hz
 simp only [memPred] at hz
 exact (diffAtRiemannZeta hz).differentiableWithinAt
lemma Zeta0EqZeta {N:ℕ} (N_pos:0<N) {s:ℂ} (reS_pos:0<s.re) (hs1ne:s≠1):
   zeta0 N s=zeta s:=by
 let f:=zeta
 let g:=zeta0 N
 let U:={z:ℂ | z≠1∧0<z.re}
 have f_an:AnalyticOnNhd ℂ f U:=by
   apply (HoloOn_zeta.analyticOnNhd isOpen_ne).mono
   simp only [ne_eq,ofPred_subset_ofPred,and_imp,U]
   exact fun a ha _↦ha
 have g_an:AnalyticOnNhd ℂ g U:=(HoloOn_zeta0 N_pos).analyticOnNhd isOpen_aux
 have preconU:IsPreconnected U:=by
   have e:U={z:ℂ | 1<z.re}∪{z | 0<z.re}∩{z | 0<z.im}∪{z | 0<z.re}∩{z | z.im<0}
       ∪{z | 0<z.re}∩{z | z.re<1}:=by
     ext z
     simp only [U,mem_union,mem_inter_iff,memPred,ne_eq,extIff,one_re,one_im]
     constructor
     · rintro ⟨h1,h2⟩
       rcases lt_trichotomy z.re 1 with h | h | h
       · exact Or.inr ⟨h2,h⟩
       · rcases lt_trichotomy z.im 0 with h' | h' | h'
         · exact Or.inl (Or.inr ⟨h2,h'⟩)
         · exact absurd ⟨h,h'⟩ h1
         · exact Or.inl (Or.inl (Or.inr ⟨h2,h'⟩))
       · exact Or.inl (Or.inl (Or.inl h))
     · rintro (((h | h) | h) | h)
       · exact ⟨fun e↦by linarith [e.1],arith⟩
       · exact ⟨fun e↦by linarith [e.2,h.2],h.1⟩
       · exact ⟨fun e↦by linarith [e.2,h.2],h.1⟩
       · exact ⟨fun e↦by linarith [e.1,h.2],h.1⟩
   rw [e]
   exact (((convex_halfSpace_re_gt 1).isPreconnected.union (2+I) numR numR
     ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected).union (2-I)
     numR numR ((convex_halfSpace_re_gt 0).inter
     (convex_halfSpace_im_lt 0)).isPreconnected).union (1/2+I) numR numR
     ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected
 have h2:(2:ℂ)∈U:=by simp [U]
 have s_mem:s∈U:=by simp [U,reS_pos,hs1ne]
 convert (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq f_an g_an preconU h2 ?_ s_mem).symm
 have u_mem:{z:ℂ | 1<z.re}∈𝓝 (2:ℂ):=by
   apply mem_nhds_iff.mpr
   use {z:ℂ | 1<z.re}
   simp only [ofPred_subset_ofPred,imp_self,forall_const,memPred,re_ofNat,
     Nat.one_lt_ofNat,and_true,true_and]
   exact isOpen_lt (by continuity) (by continuity)
 filter_upwards [u_mem]
 intro z hz
 simp only [f,g,zeta_eq_tsum_one_div_nat_cpow hz,zeta0_apply]
 nth_rewrite 2 [neg_div]
 rw [← sub_eq_add_neg,← ZetaSum_aux2 N_pos hz,
   ← (summable_one_div_nat_cpow.mpr hz).sum_add_tsum_nat_add (N+1)]
 norm_cast
lemma zz7o {N:ℕ} (N_pos:0<N) {s:ℂ} (reS_pos:0<s.re)
   (hs1ne:s≠1):
   deriv (zeta0 N) s=deriv zeta s:=by
 let U:={z:ℂ | z≠1∧0<z.re}
 have {x:ℂ} (hx:x∈U):zeta0 N x=zeta x:=by
   simp only [memPred,U] at hx;exact Zeta0EqZeta (N:=N) N_pos hx.2 hx.1
 refine deriv_eqOn isOpen_aux ?_ (by simp [hs1ne,reS_pos])
 intro x hx
 have hζ:=HoloOn_zeta.mono (by aesop)|>.hasDerivAt (s:=U) <|
   isOpen_aux.mem_nhds hx
 exact hζ.hasDerivWithinAt.congr (fun y hy↦this hy) (this hx)
lemma le_trans₄ {α:Type*} [Preorder α] {a b c d:α}:a≤b→b≤c→c≤d→a≤d:=
 fun hab hbc hcd↦leTrans (leTrans hab hbc) hcd
lemma lt_trans₄ {α:Type*} [Preorder α] {a b c d:α}:a<b→b<c→c<d→a<d:=
 fun hab hbc hcd↦lt_trans (lt_trans hab hbc) hcd
lemma norm_add₅_le {E:Type*} [SeminormedAddGroup E] (a:E) (b:E) (c:E) (d:E) (e:E):
   ‖a+b+c+d+e‖≤‖a‖+‖b‖+‖c‖+‖d‖+‖e‖:=by
 apply leTrans <| norm_add_le (a+b+c+d) e
 simp only [add_le_add_iff_right];apply norm_add₄_le
lemma norm_add₆_le {E:Type*} [SeminormedAddGroup E] (a:E) (b:E) (c:E) (d:E) (e:E)
   (f:E):
   ‖a+b+c+d+e+f‖≤‖a‖+‖b‖+‖c‖+‖d‖+‖e‖+‖f‖:=by
 apply leTrans <| norm_add_le (a+b+c+d+e) f
 simp only [add_le_add_iff_right];apply norm_add₅_le
lemma zzac {n:ℕ} {t A σ:ℝ} (Apos:0<A) (σpos:0<σ) (hnt:n≤|t|)
   (σ_ge:(1:ℝ)-A/ln |t|≤σ):
   ‖(n:ℂ)^(-(σ+t*I))‖≤(n:ℝ)⁻¹*expR A:=by
 set s:=σ+t*I
 by_cases n0:n=0
 · simp_rw [n0,CharP.cast_eq_zero,inv_zero,zero_mul]
   rw [Complex.zero_cpow ?_]
   · simp
   · exact fun h↦σpos.ne' <| zero_eq_neg.mp <| zero_re ▸ h ▸ (by simp [s])
 have n_gt_0:0<n:=Nat.pos_of_ne_zero n0
 have n_gt_0':(0:ℝ)<(n:ℝ):=Nat.cast_pos.mpr n_gt_0
 have n_ge_1:1≤(n:ℝ):=Nat.one_le_cast.mpr <| Nat.succ_le_of_lt n_gt_0
 calc
   _=|((n:ℝ)^(-σ))|:=?_
   _≤expR (ln n*-σ):=Real.abs_rpow_le_exp_log_mul (n:ℝ) (-σ)
   _≤expR (ln n*-(1-A/ln t)):=?_
   _≤expR (- ln n+A):=Real.exp_le_exp_of_le ?_
   _≤_:=by rw [expAdd,Real.exp_neg,expLog n_gt_0']
 · have:‖(n:ℂ)^(-s)‖=n^(-s.re):=normCpowEqRpRePos n_gt_0' (-s)
   rw [this,abs_eq_self.mpr <| rpowNN n_gt_0'.le _];simp [s]
 · apply Real.exp_le_exp_of_le <| mulMonoL _ <| logNN n_ge_1
   rw [neg_sub,neg_le_sub_iff_le_add,add_comm,← Real.log_abs];linarith
 · simp only [neg_sub,le_neg_add_iff_add_le]
   ring_nf
   conv=> rw [mulComm,← mulAssoc,← Real.log_abs];rhs;rw [← oneMul A]
   gcongr
   by_cases ht1:|t|=1
   · simp [ht1]
   apply (inv_mul_le_iff₀ ?_).mpr
   · convert! logMono n_gt_0' hnt using 1;rw [mulOne]
   · exact logPos <| lt_of_le_of_ne (leTrans n_ge_1 hnt) <| fun t↦ht1 (t.symm)
lemma logt_gt_one {t:ℝ} (t_ge:3≤t):1<ln t:=
 (Real.lt_log_iff_exp_lt arith).mpr (by linarith [Real.exp_one_lt_d9])
lemma zz1p {A σ t:ℝ} (hA:A∈Ioc 0 (1/2)) (t_gt:3< |t|)
   (σ_ge:1-A/ln |t|≤σ):
   let N:=⌊|t|⌋₊;
   0<N∧N≤|t|∧1<ln |t|∧1-A<σ∧0<σ∧σ+t*I≠1:=by
 intro N
 have Npos:0<N:=Nat.floor_pos.mpr arith
 have hNt:N≤|t|:=floorLe <| abs_nonneg _
 have logt_gt:=logt_gt_one t_gt.le
 have σ_gt:1-A<σ:=by
   apply ltLtLe ((sub_lt_sub_iff_left (a:=1)).mpr ?_) σ_ge
   exact (div_lt_iff₀ arith).mpr <| lt_mul_right hA.1 logt_gt
 refine ⟨Npos,hNt,logt_gt,σ_gt,by linarith [hA.2],?_⟩
 contrapose! t_gt
 simp only [extIff,add_re,ofReal_re,mul_re,I_re,mulZero,ofReal_im,I_im,mulOne,
   sub_self,addZero,one_re,add_im,mul_im,zero_add,one_im] at t_gt
 norm_num [t_gt.2]
lemma zz2u {A σ t:ℝ} (t_ge:3< |t|) (σ_ge:1-A/ln |t|≤σ):
     |t|^(1-σ)≤expR A:=by
 have:|t|^(1-σ)≤|t|^(A/ln |t|):=
   rpowExpLe arith arith
 apply leTrans this ?_
 conv=> lhs;lhs;rw [← expLog (by linarith:0< |t|)]
 rw [divEqMulInv,rpMul posR,← Real.exp_mul,← Real.exp_mul,mulComm,
   ← mulAssoc,inv_mul_cancel₀,oneMul]
 apply Real.log_ne_zero.mpr;split_ands <;> linarith
lemma zzbg (N:ℕ) (Npos:0<N):
   ∑ x∈Finset.Ico 0 N,((x:ℝ))⁻¹=∑ x∈Finset.Ico 1 N,((x:ℝ))⁻¹:=by
 have:Finset.Ico 1 N⊆Finset.Ico 0 N:=by
   intro x hx
   simp only [memIco,Nat.Ico_zero_eq_range,memRange] at hx ⊢
   exact hx.2
 rw [← Finset.sum_sdiff (s₁:=Finset.Ico 1 N) (s₂:=Finset.Ico 0 N) this]
 have:Finset.Ico 0 N \ Finset.Ico 1 N=Finset.range 1:=by
   ext a
   simp only [Nat.Ico_zero_eq_range,memSdiff,memRange,memIco,not_and,
     not_lt,Finset.range_one,Finset.mem_singleton]
   exact ⟨fun _↦by omega,fun ha↦⟨by simp [ha,Npos],natAr⟩⟩
 rw [this];simp
lemma zzcm {A C σ t:ℝ} (hA:A∈Ioc 0 (1/2))
   (σ_ge:1-A/ln |t|≤σ) (t_gt:3< |t|) (hC:2≤C):let N:=⌊|t|⌋₊;
   ‖∑ n∈Finset.range (N+1),(n:ℂ)^(-(σ+t*I))‖≤
     expR A*C*ln |t|:=by
 intro N
 obtain ⟨Npos,hNt,_,_,σPos,_⟩:=zz1p hA t_gt σ_ge
 have logt_gt:=logt_gt_one t_gt.le
 have (n:ℕ) (hn:n∈Finset.range (N+1)):=zzac (n:=n) hA.1 σPos ?_ σ_ge
 · replace:=norm_sum_le_of_le (Finset.range (N+1)) this
   rw [← Finset.sum_mul,mulComm _ (expR A)] at this
   rw [mulAssoc]
   apply leTrans this <| (mul_le_mul_iff_right₀ A.exp_pos).mpr ?_
   have:1+ln (N:ℝ)≤C*ln |t|:=by
     by_cases hN:N=1
     · simp only [hN,castOne,Real.log_one,addZero]
       have:2*1≤C*ln |t|:=mulLeMul hC logt_gt.le arith arith
       linarith
     · rw [(by ring:C*Real.log |t|=Real.log |t|+(C-1)*Real.log |t|),
         ← oneMul <| ln (N:ℝ)]
       apply addLeAdd logt_gt.le
       refine mulLeMul arith ?_ posR arith
       exact logMono posR hNt
   refine leTrans ?_ this
   convert! harmonic_eq_sum_Icc ▸ harmonic_le_one_add_log N
   · simp only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,Finset.range_eq_Ico]
     rw [zzbg (N+1) arith];congr! 1
 · simp only [memRange] at hn
   linarith [(by exact_mod_cast (by omega:n≤N):(n:ℝ)≤N)]
lemma Nat.self_div_floor_bound {t:ℝ} (t_ge:1≤|t|):let N:=⌊|t|⌋₊;
   (|t|/N)∈Icc 1 2:=by
 intro N
 have Npos:0<N:=Nat.floor_pos.mpr arith
 have hNt:N≤|t|:=floorLe <| abs_nonneg _
 constructor
 · apply leDiv (by simp [Npos]) |>.mpr;simp [hNt]
 · apply divLe posR |>.mpr
   suffices |t|<N+1 by linarith [(by exact_mod_cast natAr:1≤(N:ℝ))]
   apply Nat.lt_floor_add_one
lemma zzcl {σ t:ℝ} (t_ge:3< |t|) (σ_le:σ≤2):(|t|/⌊|t|⌋₊)^σ≤4:=by
 obtain ⟨h₁,h₂⟩:=Nat.self_div_floor_bound arith
 calc _≤((|t|/↑⌊|t|⌋₊)^(2:ℝ)):=by gcongr
      _≤(2:ℝ)^(2:ℝ):=by gcongr
      _=4:=numR
lemma zz2t {σ t:ℝ} (t_ge:3< |t|) (hσ:σ∈Ioc (1/2) 2)
   (neOne:σ+t*I≠1) (Npos:0<⌊|t|⌋₊) (hNt:⌊|t|⌋₊≤|t|):
   ⌊|t|⌋₊^(1-σ)/‖1-(σ+t*I)‖≤|t|^(1-σ)*2∧
   ⌊|t|⌋₊^(-σ)/2≤|t|^(1-σ)∧⌊|t|⌋₊^(-σ)/σ≤8*|t|^(-σ):=by
 have bnd:=zzcl t_ge hσ.2
 have bnd':(|t|/⌊|t|⌋₊)^σ≤2*|t|:=arith
 split_ands
 · apply (divLe <| norm_pos_iff.mpr <| sub_ne_zero_of_ne neOne.symm).mpr
   conv=> rw [mulAssoc];rhs;rw [mulComm]
   apply (divLe <| rpowPos arith _).mp
   rw [zz5z posR posR,neg_sub]
   refine le_trans₄ ?_ bnd' ?_
   · exact rpowExpLe (one_le_div posR |>.mpr hNt) (by simp)
   · apply (mul_le_mul_iff_right₀ numR).mpr;simpa using abs_im_le_norm (1-(σ+t*I))
 · apply divLe numR |>.mpr
   rw [Real.rpow_sub arith,rpOne,div_mul_eq_mul_div,mulComm]
   apply divLe posR |>.mp
   convert! bnd' using 1
   rw [← rpNeg arith,zz0y posR posR]
 · apply divLe (by linarith [hσ.1]) |>.mpr
   rw [mulAssoc,mulComm,mulAssoc]
   apply div_le_iff₀' posR |>.mp
   apply leTrans ?_ (by linarith [hσ.1]:4≤σ*8)
   convert! bnd using 1;exact zz0y posR posR
lemma ZetaUpperBnd' {A σ t:ℝ} (hA:A∈Ioc 0 (1/2)) (t_gt:3< |t|)
   (hσ:σ∈Icc (1-A/ln |t|) 2):
   let C:=expR A*(5+8*2);
   let N:=⌊|t|⌋₊;
   let s:=σ+t*I;
   ‖∑ n∈Finset.range (N+1),1/(n:ℂ)^s‖+‖(N:ℂ)^(1-s)/(1-s)‖
   +‖(N:ℂ)^(-s)/2‖
   +‖s*∫ (x:ℝ) in Ioi (N:ℝ),(⌊x⌋+1/2-x)/(x:ℂ)^(s+1)‖
   ≤C*ln |t|:=by
 intros C N s
 obtain ⟨Npos,hNt,logt_gt,σ_gt,σPos,neOne⟩:=zz1p hA t_gt hσ.1
 replace σ_gt:1/2<σ:=by linarith [hA.2]
 calc
   _≤expR A*2*ln |t|+‖N^(1-s)/(1-s)‖+‖(N:ℂ)^(-s)/2‖+
     ‖s*∫ x in Ioi (N:ℝ),(⌊x⌋+1/2-x)/(x:ℂ)^(s+1)‖:=?_
   _≤expR A*2*ln |t|+‖N^(1-s)/(1-s)‖+‖(N:ℂ)^(-s)/2‖+
     2*|t| *N^(-σ)/σ:=?_
   _=expR A*2*ln |t|+N^(1-σ)/‖(1-s)‖+N^(-σ)/2+
     2*|t| *N^(-σ)/σ:=?_
   _≤expR A*2*ln |t|+|t|^(1-σ)*2+
       |t|^(1-σ)+2*|t| *(8*|t|^(-σ)):=?_
   _=expR A*2*ln |t|+(3+8*2)*|t|^(1-σ):=?_
   _≤expR A*2*ln |t|+(3+8*2)*expR A*1:=?_
   _≤expR A*2*ln |t|+(3+8*2)*expR A*ln |t|:=?_
   _=_:=ringR
 · simp only [add_le_add_iff_right,zz5s]
   convert zzcm (C:=2) hA hσ.1 t_gt leRfl using 1
 · simp only [add_le_add_iff_left];exact zzad N arith ⟨σPos,hσ.2⟩ arith
 · simp only [norm_div,RCLike.norm_ofNat,s]
   congr <;> (convert norm_natCast_cpow_of_pos Npos _;simp)
 · have ⟨h₁,h₂,h₃⟩:=zz2t t_gt ⟨σ_gt,hσ.2⟩ neOne Npos hNt
   gcongr
   rw [mul_div_assoc]
   gcongr
 · ring_nf;conv=> lhs;rhs;lhs;rw [mulComm |t|]
   rw [← Real.rpow_add_one posR];ring_nf
 · simp only [Real.log_abs,add_le_add_iff_left,mulOne]
   exact mul_le_mul_iff_right₀ posR |>.mpr <| zz2u t_gt hσ.1
 · simp only [add_le_add_iff_left]
   apply mul_le_mul_iff_right₀ (by norm_num [expPos]) |>.mpr <| logt_gt.le
lemma zzab:
   ∃ (A:ℝ) (_:A∈Ioc 0 (1/2)) (C:ℝ) (_:0<C),∀ (σ:ℝ) (t:ℝ) (_:3< |t|)
   (_:σ∈Icc (1-A/ln |t|) 2),‖zeta (σ+t*I)‖≤C*ln |t|:=by
 let A:=(1/2:ℝ)
 let C:=expR A*(5+8*2)
 refine ⟨A,⟨numR,numR⟩,C,posR,?_⟩
 intro σ t t_gt ⟨σ_ge,σ_le⟩
 obtain ⟨Npos,_,_,_,σPos,neOne⟩:=zz1p ⟨numR,numR⟩ t_gt σ_ge
 rw [← Zeta0EqZeta Npos (by simp [σPos]) neOne]
 apply leTrans (by apply norm_add₄_le) ?_
 convert! ZetaUpperBnd' ⟨numR,leRfl⟩ t_gt ⟨σ_ge,σ_le⟩ using 1;simp
lemma zz1a (n:ℕ):‖(n:ℂ).log‖=(n:ℝ).log:=by
 have:=Complex.ofReal_log (x:=(n:ℝ)) (castNn n)
 rw [(by simp:((n:ℝ):ℂ)=(n:ℂ))] at this
 rw [← this,Complex.norm_of_nonneg]
 exact Real.log_natCast_nonneg n
lemma Finset.Icc0_eq (N:ℕ):Finset.Icc 0 N={0}∪Finset.Icc 1 N:=by
 refine Finset.ext_iff.mpr ?_
 intro a
 cases a
 · simp only [memIcc,le_refl,zero_le,and_self,Finset.mem_union,Finset.mem_singleton,
   nonpos_iff_eq_zero,one_ne_zero,and_true,or_false]
 · simp only [memIcc,le_add_iff_nonneg_left,zero_le,true_and,Finset.mem_union,
   Finset.mem_singleton,add_eq_zero,one_ne_zero,and_false,false_or]
lemma zz5x (N:ℕ):
   ∑ i∈Finset.Icc 0 N,(i:ℝ)⁻¹=∑ i∈Finset.Icc 1 N,(i:ℝ)⁻¹:=by
 rw [Finset.Icc0_eq,Finset.sum_union]
 · simp only [Finset.sum_singleton,CharP.cast_eq_zero,inv_zero,zero_add]
 · simp only [Finset.disjoint_singleton_left,memIcc,nonpos_iff_eq_zero,one_ne_zero,
   zero_le,and_true,not_false_eq_true]
lemma zz89 (N:ℕ):∑ i∈Finset.Icc 0 N,(i:ℝ)⁻¹=(harmonic N:ℝ):=by
 rw [zz5x,harmonic_eq_sum_Icc]
 simp only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
lemma zz9h {A C σ t:ℝ} (hA:A∈Ioc 0 (1/2))
   (σ_ge:1-A/ln |t|≤σ) (t_gt:3< |t|) (hC:2≤C):let N:=⌊|t|⌋₊;
   ‖∑ n∈Finset.range (N+1),-1/(n:ℂ)^(σ+t*I)*(ln n)‖
     ≤expR A*C*(ln |t|)^2:=by
 intro N
 obtain ⟨Npos,hNt,_,_,σPos,_⟩:=zz1p hA t_gt σ_ge
 have logt_gt:=logt_gt_one t_gt.le
 have logN_pos:0≤ln N:=logNN (by norm_cast)
 have fact0 {n:ℕ} (hn:n≤N):n≤|t|:=by linarith [(by exact_mod_cast hn:(n:ℝ)≤N)]
 have fact1 {n:ℕ} (hn:n≤N):
   ‖(n:ℂ)^(-(σ+t*I))‖≤(n:ℝ)⁻¹*A.exp:=zzac hA.1 σPos (fact0 hn) σ_ge
 have fact2 {n:ℕ} (hn:n≤N):ln n≤ln |t|:=by
   cases n
   · simp only [CharP.cast_eq_zero,Real.log_zero];linarith
   · exact logMono (by exact_mod_cast Nat.add_one_pos _) (fact0 hn)
 have fact3 (n:ℕ) (hn:n≤N):
   ‖-1/(n:ℂ)^(σ+t*I)*(ln n)‖≤(n:ℝ)⁻¹*expR A*(ln |t|):=by
   convert! mulLeMul (fact1 hn) (fact2 hn) (Real.log_natCast_nonneg n) posR
   simp only [norm_mul,norm_div,norm_neg,norm_one,oneDiv,natCast_log,← norm_inv,cpow_neg]
   congr;exact zz1a n
 have:=norm_sum_le_of_le (Finset.range (N+1))
   (by simp only [memRange,Nat.lt_succ_iff];exact fact3)
 rw [← Finset.sum_mul,← Finset.sum_mul,mulComm _ A.exp,mulAssoc] at this
 rw [mulAssoc]
 apply leTrans this <| (mul_le_mul_iff_right₀ A.exp_pos).mpr ?_
 rw [pow_two,← mulAssoc,Finset.range_eq_Ico,← Finset.Icc_eq_Ico,zz89]
 apply leTrans (mulLeMul (h₁:=harmonic_le_one_add_log (n:=N)) (le_refl (ln |t|))
   arith arith)
 apply (mul_le_mul_iff_left₀ arith).mpr
 rw [(by ring:C*Real.log |t|=Real.log |t|+(C-1)*Real.log |t|),
     ← oneMul <| ln (N:ℝ)]
 refine addLeAdd logt_gt.le <| mulLeMul arith ?_ posR arith
 exact logMono posR hNt
lemma zz9g {A σ t:ℝ} (t_gt:3< |t|) (hσ:σ∈Icc (1-A/|t|.log) 2):
   let N:=⌊|t|⌋₊;
   let s:=↑σ+↑t*I;
   0<N→↑N≤|t|→s≠1→
   1/2<σ→‖-↑N^(1-s)/(1-s)^2‖≤A.exp*2*(1/3):=by
 intro N s Npos hNt neOne σ_gt
 dsimp only [s]
 simp_rw [norm_div,norm_neg,norm_pow,norm_natCast_cpow_of_pos Npos _,
   sub_re,one_re,add_re,ofReal_re,mul_re,I_re,mulZero,ofReal_im,I_im,
   mulOne,sub_self,addZero]
 have h:=zz2t t_gt ⟨σ_gt,hσ.2⟩ neOne Npos hNt |>.1
 rw [(by ring_nf:N^(1-σ)/‖1-(↑σ+↑t*I)‖^2=
         N^(1-σ)/‖1-(↑σ+↑t*I)‖*1/‖1-(↑σ+↑t*I)‖)]
 apply mulLeMul ?_ ?_ (inv_nonneg.mpr <| norm_nonneg _) ?_
 · rw [mulOne];exact leTrans h (by gcongr;exact zz2u t_gt hσ.1)
 · rw [inv_eq_one_div,divLe <| norm_pos_iff.mpr <| sub_ne_zero_of_ne neOne.symm,
       mulComm,← mul_div_assoc,mulOne,leDiv numR,oneMul]
   apply leTrans t_gt.le ?_
   rw [← abs_neg];convert! abs_im_le_norm (1-(σ+t*I));simp
 · exact mulNN (Real.exp_nonneg _) numR
lemma zz9f {A σ t:ℝ} (t_gt:3< |t|) (hσ:σ∈Icc (1-A/|t|.log) 2):
   let N:=⌊|t|⌋₊;
   let s:=↑σ+↑t*I;
   0<N→↑N≤|t|→s≠1→1/2<σ→
   ‖↑(N:ℝ).log*↑N^(1-s)/(1-s)‖≤A.exp*2*|t|.log:=by
 intro N s Npos hNt neOne σ_gt
 rw [norm_div,norm_mul,mul_div_assoc,mulComm]
 apply mulLeMul ?_ ?_ posR posR
 · have h:=zz2t t_gt ⟨σ_gt,hσ.2⟩ neOne Npos hNt |>.1
   convert leTrans h ?_ using 1
   · simp [s,norm_natCast_cpow_of_pos Npos _,N]
   · gcongr;exact zz2u t_gt hσ.1
 · rw [natCast_log,zz1a]
   exact logMono posR hNt
lemma zz9e {A σ t:ℝ} (t_gt:3< |t|) (hσ:σ∈Icc (1-A/|t|.log) 2):
   let N:=⌊|t|⌋₊;
   let s:=↑σ+↑t*I;
   0<N→↑N≤|t|→s≠1→1/2<σ→
   ‖↑(N:ℝ).log*(N:ℂ)^(-s)/2‖≤A.exp*|t|.log:=by
 intro N s Npos hNt neOne σ_gt
 rw [norm_div,norm_mul,mul_div_assoc,mulComm,RCLike.norm_ofNat]
 apply mulLeMul ?_ ?_ posR posR
 · have h:=zz2t t_gt ⟨σ_gt,hσ.2⟩ neOne Npos hNt |>.2.1
   convert leTrans h (zz2u t_gt hσ.1) using 1
   simp [s,norm_natCast_cpow_of_pos Npos _,N]
 · rw [natCast_log,zz1a]
   exact logMono posR hNt
lemma zz9d {A σ t:ℝ} (t_gt:3< |t|) (hσ:σ∈Icc (1-A/|t|.log) 2):
   let N:=⌊|t|⌋₊;
   let s:=↑σ+↑t*I;
   0<N→1/2<σ→
   ‖1*∫ (x:ℝ) in Ioi (N:ℝ),(↑⌊x⌋+1/2-↑x)*(x:ℂ)^(-s-1)‖≤
   1/3*(2*|t| *↑N^(-σ)/σ):=by
 intro N s Npos σ_gt
 have neZero:s≠0:=by
   contrapose! σ_gt
   simp only [extIff,add_re,ofReal_re,mul_re,I_re,mulZero,ofReal_im,I_im,mulOne,
     sub_self,addZero,zero_re,add_im,mul_im,zero_add,zero_im,s] at σ_gt
   linarith
 have:1=1/s*s:=by field_simp
 nth_rewrite 1 [this]
 rw [mulAssoc,norm_mul]
 apply mulLeMul ?_ ?_ posR posR
 · simp only [s,norm_div,norm_one]
   apply one_div_le_one_div (norm_pos_iff.mpr neZero) numR |>.mpr
   apply leTrans t_gt.le ?_
   convert! abs_im_le_norm (σ+t*I);simp
 · have hσ:σ∈Ioc 0 2:=⟨arith,hσ.2⟩
   simp only [s]
   have:=zzad N natAr hσ arith
   simp only [zz0x] at this
   convert! this using 1;congr;funext x;ring_nf
lemma zz9c {A σ t:ℝ} (t_gt:3< |t|) (hσ:σ∈Icc (1-A/|t|.log) 2):
   let N:=⌊|t|⌋₊;
   0<N→↑N≤|t|→↑σ+↑t*I≠1→1/2<σ→
   2*|t| *↑N^(-σ)/σ≤2*(8*A.exp):=by
 intro N Npos hNt neOne σ_gt
 rw [mul_div_assoc,mulAssoc]
 apply mul_le_mul_iff_right₀ numR |>.mpr
 have h:=zz2t t_gt ⟨σ_gt,hσ.2⟩ neOne Npos hNt |>.2.2
 apply leTrans (mul_le_mul_iff_right₀ (a:=|t|) posR |>.mpr h) ?_
 rw [← mulAssoc,mulComm _ 8,mulAssoc]
 gcongr
 convert! zz2u t_gt hσ.1 using 1
 rw [mulComm,← Real.rpow_add_one posR];ring_nf
lemma zz8f {x σ t:ℝ} (hx:1≤x):
   let s:=↑σ+↑t*I;
   ‖(↑⌊x⌋+1/2-↑x)*(x:ℂ)^(-s-1)*-↑x.log‖=|(↑⌊x⌋+1/2-x)| *x^(-σ-1)*x.log:=by
 have xpos:0<x:=ltLtLe numR hx
 have:‖(x.log:ℂ)‖=x.log:=Complex.norm_of_nonneg <| logNN hx
 simp [← normReal,this,normCpowEqRpRePos xpos,← normEqAbs,← ofReal_ofNat,
   ← ofReal_inv,← ofReal_add,← ofReal_sub,← ofReal_intCast,oneDiv]
lemma zz8e {x σ:ℝ} (hx:1≤x):
   |(↑⌊x⌋+1/2-x)| *x^(-σ-1)*x.log≤x^(-σ-1)*x.log:=by
 rw [← oneMul (x^(-σ-1)*ln x),mulAssoc]
 apply mulMonoR _ (by bound)
 exact leTrans (zz1e x) numR
lemma zz8d {x σ:ℝ} (xpos:0<x) (σnz:σ≠0):
   DerivAt (fun t↦-(1/σ^2*t^(-σ)+1/σ*t^(-σ)*ln t))
     (x^(-σ-1)*ln x) x:=by
 have h1:=Real.hasDerivAt_rpow_const (p:=-σ) (Or.inl xpos.ne.symm)
 have h2:=h1.const_mul (1/σ^2)
 have cancel:1/σ^2*σ=1/σ:=by field_simp
 rw [negMul,mul_neg,← mulAssoc,cancel] at h2
 have h3:=Real.hasDerivAt_log xpos.ne.symm
 have h4:=HasDerivAt.mul (h1.const_mul (1/σ)) h3
 have cancel:=rpAdd xpos (-σ) (-1)
 have:-σ+-1=-σ-1:=by rfl
 rw [← Real.rpow_neg_one x,mulAssoc (1/σ) (x^(-σ)),← cancel,this] at h4
 convert! h2.add h4 |>.neg using 1
 field_simp;ring
lemma DerivUpperBnd_aux7_3' {a σ:ℝ} (apos:0<a) (σnz:σ≠0):
   ∀ x∈Ici a,DerivAt (fun t↦-(1/σ^2*t^(-σ)+1/σ*t^(-σ)*ln t))
     (x^(-σ-1)*ln x) x:=by
 intro x hx
 simp at hx
 exact zz8d arith σnz
lemma zz3g {a σ:ℝ} (ha:1≤a):
   ∀ x∈Ioi a,0≤x^(-σ-1)*ln x:=by
 intro x hx
 simp at hx
 bound
lemma zz2z {σ:ℝ} (σpos:0<σ):
   Tends (fun t↦-(1/σ^2*t^(-σ)+1/σ*t^(-σ)*ln t)) top (nhds 0):=by
 have h1:=tendsto_rpow_neg_atTop σpos
 have h2:=h1.const_mul (1/σ^2)
 have h3:Tends (fun t:ℝ↦t^(-σ)*ln t) top (nhds 0):=by
   have:=Real.lim_pow_log_div_pow_atTop σ 1 σpos
   simp only [rpOne] at this
   apply Tendsto.congr' _ this
   filter_upwards [evGE 0] with x hx
   rw [mulComm]
   apply zz3v _ _ _ hx
 have h4:=h3.const_mul (1/σ)
 have h5:=(h2.add h4).neg
 convert h5 using 1
 · ext;ring
 simp
lemma zz3y {a σ:ℝ} (σpos:0<σ) (ha:1≤a):
   IntegrableOn (fun x↦x^(-σ-1)*ln x) (Ioi a) volume:=by
 apply integrableOn_Ioi_deriv_of_nonneg' (l:=0)
 · exact DerivUpperBnd_aux7_3' arith arith
 · exact zz3g ha
 · exact zz2z σpos
lemma zz8c {a σ:ℝ} (σpos:0<σ) (ha:1≤a):
   IntegrableOn (fun x↦|(↑⌊x⌋+(1:ℝ)/2-x)| *x^(-σ-1)*ln x)
     (Ioi a) volume:=by
 simp_rw [mulAssoc]
 apply bddMul (c:=1/2) <| zz3y σpos ha
 · exact Measurable.aestronglyMeasurable <| Measurable.abs zz15
 apply aeAll
 intro x
 simp only [normEqAbs,_root_.abs_abs]
 exact zz1e x
lemma zz3b {a σ:ℝ} (ha:1≤a) (σpos:0<σ):
   ∫ (x:ℝ) in Ioi a,x^(-σ-1)*ln x=
     1/σ^2*a^(-σ)+1/σ*a^(-σ)*ln a:=by
 convert integral_Ioi_of_hasDerivAt_of_nonneg'
   (DerivUpperBnd_aux7_3' arith arith)
   (zz3g ha) (zz2z σpos) using 1
 ring
lemma zz9b {A σ t:ℝ} (t_gt:3< |t|) (hσ:σ∈Icc (1-A/|t|.log) 2):
   let N:=⌊|t|⌋₊;
   let s:=↑σ+↑t*I;
   0<N→↑N≤|t|→s≠1→1/2<σ→
   ‖s*∫ (x:ℝ) in Ioi (N:ℝ),(↑⌊x⌋+1/2-↑x)*(x:ℂ)^(-s-1)*-↑x.log‖≤
     6*|t| *↑N^(-σ)/σ*|t|.log:=by
 intro N s Npos hNt neOne σ_gt
 have σpos:0<σ:=lt_trans numR σ_gt
 rw [norm_mul,(by ring:6*|t| *↑N^(-σ)/σ*Real.log |t|=(2*|t|)*(3*↑N^(-σ)/σ*Real.log |t|))]
 apply mulLeMul _ _ posR posR
 · apply leTrans (by apply norm_add_le)
   simp [absPos σpos]
   linarith [hσ.2]
 apply leTrans (by apply norm_integral_le_integral_norm)
 calc ∫ (x:ℝ) in Ioi (N:ℝ),‖(↑⌊x⌋+1/2-↑x)*(x:ℂ)^(-s-1)*-↑x.log‖
   _=∫ (x:ℝ) in Ioi (N:ℝ),|(↑⌊x⌋+1/2-x)| *x^(-σ-1)*x.log:=by
     apply setIntCongr (by measurability)
     intro x hx
     simp only [mem_Ioi] at hx
     exact zz8f (ltLeLt (mod_cast Npos) hx).le
   _≤∫ (x:ℝ) in Ioi (N:ℝ),x^(-σ-1)*x.log:=by
     apply setIntegral_mono_on _ _ (by measurability)
     · intro x hx
       exact zz8e (ltLeLt (mod_cast Npos) hx).le
     · apply zz8c σpos (mod_cast Npos)
     apply zz3y σpos (mod_cast Npos)
   _=1/σ^2*N^(-σ)+1/σ*N^(-σ)*ln N:=
     zz3b (mod_cast Npos) σpos
   _≤3*↑N^(-σ)/σ*|t|.log:=by
     have h2:1/σ*↑N^(-σ)*ln ↑N≤↑N^(-σ)/σ*ln |t|:=calc
       _=↑N^(-σ)/σ*ln N:=ringR
       _≤_:=by
         apply mulMonoL _ posR
         exact logMono (mod_cast Npos) hNt
     have:2≤2*ln |t|:=by
       nth_rewrite 1 [← mulOne 2]
       apply mulMonoL _ numR
       exact logt_gt_one t_gt.le |>.le
     have h1:1/σ^2*↑N^(-σ)≤2*↑N^(-σ)/σ*ln |t|:=calc
       1/σ^2*↑N^(-σ)=(↑N^(-σ)/σ)*(1/σ):=ringR
       _≤↑N^(-σ)/σ*(2*ln |t|):=by
         apply mulMonoL _ posR
         apply leTrans _ this
         exact (one_div_le σpos numR).mpr σ_gt.le
       _=_:=ringR
     convert! addLeAdd h1 h2 using 1
     ring
lemma ZetaDerivUpperBnd' {A σ t:ℝ} (hA:A∈Ioc 0 (1/2)) (t_gt:3< |t|)
   (hσ:σ∈Icc (1-A/ln |t|) 2):
   let C:=expR A*59;
   let N:=⌊|t|⌋₊;
   let s:=σ+t*I;
   ‖∑ n∈Finset.range (N+1),-1/(n:ℂ)^s*(ln n)‖+
     ‖-(N:ℂ)^(1-s)/(1-s)^2‖+
     ‖(ln N)*(N:ℂ)^(1-s)/(1-s)‖+
     ‖(ln N)*(N:ℂ)^(-s)/2‖+
     ‖(1*∫ (x:ℝ) in Ioi (N:ℝ),(⌊x⌋+1/2-x)*(x:ℂ)^(-s-1))‖+
     ‖s*∫ (x:ℝ) in Ioi (N:ℝ),
       (⌊x⌋+1/2-x)*(x:ℂ)^(-s-1)*-(ln x)‖
       ≤C*ln |t|^2:=by
 dsimp only
 obtain ⟨Npos,hNt,logt_gt,σ_gt,_,neOne⟩:=zz1p hA t_gt hσ.1
 replace σ_gt:1/2<σ:=by linarith [hA.2]
 have h6:=zz9c t_gt hσ Npos hNt neOne σ_gt
 have e0:=expPos A
 have:=mulMonoR (by linarith [show 6*|t| *↑⌊|t|⌋₊^(-σ)/σ=
   3*(2*|t| *↑⌊|t|⌋₊^(-σ)/σ) by ring]:6*|t| *↑⌊|t|⌋₊^(-σ)/σ≤48*Real.exp A)
   (by linarith:0≤Real.log |t|)
 have:=mulMonoL (by nlinarith:Real.log |t|≤Real.log |t|^2) e0.le
 have:=mulMonoL (by nlinarith:1≤Real.log |t|^2) e0.le
 linarith [zz9h hA hσ.1 t_gt leRfl,zz9g t_gt hσ Npos hNt neOne σ_gt,
   zz9f t_gt hσ Npos hNt neOne σ_gt,zz9e t_gt hσ Npos hNt neOne σ_gt,
   zz9d t_gt hσ Npos σ_gt,zz9b t_gt hσ Npos hNt neOne σ_gt]
lemma zz69:
   ∃ (A:ℝ) (_:A∈Ioc 0 (1/2)) (C:ℝ) (_:0<C),∀ (σ:ℝ) (t:ℝ) (_:3< |t|)
   (_:σ∈Icc (1-A/ln |t|) 2),
   ‖deriv zeta (σ+t*I)‖≤C*ln |t|^2:=by
 obtain ⟨A,hA,_,_,_⟩:=zzab
 let C:=expR A*59
 refine ⟨A,hA,C,posR,?_⟩
 intro σ t t_gt ⟨σ_ge,σ_le⟩
 obtain ⟨Npos,hNt,_,_,σPos,neOne⟩:=zz1p hA t_gt σ_ge
 rw [← zz7o Npos (by simp [σPos]) neOne]
 set N:ℕ:=⌊|t|⌋₊
 rw [(zz81 Npos (s:=σ+t*I) (by simp [σPos]) neOne).deriv]
 dsimp only [ζ₀']
 rw [← add_assoc]
 set aa:=∑ n∈Finset.range (N+1),-1/(n:ℂ)^(σ+t*I)*(ln n)
 set bb:=-(N:ℂ)^(1-(σ+t*I))/(1-(σ+t*I))^2
 set cc:=(ln N)*(N:ℂ)^(1-(σ+t*I))/(1-(σ+t*I))
 set dd:=(ln N)*(N:ℂ)^(-(σ+t*I))/2
 set ee:=1*∫ x in Ioi (N:ℝ),(⌊x⌋+1/2-x)*(x:ℂ)^(-(σ+t*I)-1)
 set ff:=(σ+t*I)*∫ x in Ioi (N:ℝ),(⌊x⌋+1/2-x)*(x:ℂ)^(-(σ+t*I)-1)*-(ln x)
 rw [(by ring:aa+(bb+cc)+dd+ee+ff=aa+bb+cc+dd+ee+ff)]
 apply leTrans (by apply norm_add₆_le) ?_
 convert ZetaDerivUpperBnd' hA t_gt ⟨σ_ge,σ_le⟩
lemma zza3:
   ∃ (c:ℝ) (_:0<c),∀ (σ:ℝ) (_:σ∈Ioc 1 2),‖zeta σ‖≤c/(σ-1):=by
 obtain ⟨g,hg,-,hζ⟩:=zetaExt
 obtain ⟨C,hC⟩:=(isCompact_Icc (a:=(1:ℝ)) (b:=2)).exists_bound_of_continuousOn
   (hg.continuous.comp contOfR).continuousOn
 refine ⟨max C 1,posR,fun σ hσ↦?_⟩
 have h1:(0:ℝ)<σ-1:=by linarith [hσ.1]
 rw [hζ σ (by exact_mod_cast hσ.1.ne'),norm_div,← ofReal_one,← ofReal_sub,normReal,
   normNn h1.le]
 exact divMonoR ((hC σ (Ioc_subset_Icc_self hσ)).trans (leMaxL _ _)) h1.le
lemma zz5t {x:ℝ} (hx:0<x) (y:ℝ):
   ‖zeta (1+x)^3*zeta (1+x+I*y)^4*zeta (1+x+2*I*y)‖≥1:=by
 have h₀:1<(1+x:ℂ).re:=by simp[hx]
 have h₁:1<(1+x+I*y).re:=by simp [hx]
 have h₂:1<(1+x+2*I*y).re:=by simp [hx]
 simpa only [one_pow,norm_mul,norm_pow,DirichletCharacter.LSeries_modOne_eq,
   LSeries_one_eq_riemannZeta,h₀,h₁,h₂] using
   DirichletCharacter.norm_LSeries_product_ge_one (1:DirichletCharacter ℂ 1) hx y
lemma zzci {σ t:ℝ} (σ_gt:1<σ):
   1/‖zeta (σ+t*I)‖≤‖zeta σ‖^((3:ℝ)/4)*‖zeta (σ+2*t*I)‖^((1:ℝ)/4):=by
 apply (divLe ?_).mpr
 · apply (Real.rpow_le_rpow_iff (z:=4) numR ?_ numR).mp
   · simp only [Real.one_rpow]
     rw [mulRp,mulRp,← rpMul,← rpMul]
     · simp only [isUnit_iff_ne_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
         IsUnit.div_mul_cancel,rpOne]
       conv=> rw [mulAssoc];rhs;rhs;rw [mulComm]
       rw [← mulAssoc]
       have:=zz5t (x:=σ-1) arith t
       simp_rw [ge_iff_le,norm_mul,norm_pow,ofReal_sub,ofReal_one,add_sub_cancel,← rpNat] at this
       convert this using 3 <;> ring_nf
     any_goals ring_nf
     any_goals apply norm_nonneg
     any_goals apply rpowNN <| norm_nonneg _
     apply mulNN <;> apply rpowNN <| norm_nonneg _
   · refine mulNN (mulNN ?_ ?_) ?_ <;> simp [rpowNN]
 · have hs1ne:σ+t*I≠1:=by
     contrapose! σ_gt;apply le_of_eq;apply And.left;simpa [extIff] using σ_gt
   simpa using riemannZeta_ne_zero_of_one_le_re (by simp [σ_gt.le])
lemma zzch:
   ∃ C>0,∀ {σ:ℝ} (_:σ∈Ioc 1 2) (t:ℝ) (_:3< |t|),
   1/‖zeta (σ+t*I)‖≤C*(σ-1)^(-(3:ℝ)/4)*(ln |t|)^((1:ℝ)/4):=by
 obtain ⟨A,ha,C,hC,h⟩:=zzab
 obtain ⟨c,hc,h_inv⟩:=zza3
 refine ⟨(2*C)^((1:ℝ)/4)*c^((3:ℝ)/4),posR,fun {σ} hσ t ht↦?_⟩
 have h1:0<σ-1:=by linarith [hσ.1]
 have hL:=logt_gt_one ht.le
 have h2t:3< |2*t|:=by rw [abs_mul,abs_two];linarith
 have h2:ln |2*t|≤2*ln |t|:=by
   rw [abs_mul,abs_two,logMul two_ne_zero (by linarith:(0:ℝ)< |t|).ne']
   linarith [logTwoLtD9]
 have h0:0≤A/ln |2*t|:=divNN ha.1.le (logNN arith)
 have h3:=h σ (2*t) h2t ⟨by linarith [hσ.1],hσ.2⟩
 push_cast at h3
 calc _≤_:=zzci hσ.1
   _≤(c/(σ-1))^((3:ℝ)/4)*(2*C*ln |t|)^((1:ℝ)/4):=
     mulLeMul (rpLeRp (norm_nonneg _) (h_inv σ hσ) numR)
       (rpLeRp (norm_nonneg _) (by linarith [mulMonoL h2 hC.le])
       numR) posR posR
   _=_:=by
     rw [Real.div_rpow hc.le h1.le,mulRp posR arith,neg_div,
       rpNeg h1.le]
     ring
lemma deriv_fun_re {t:ℝ} {f:ℂ→ℂ} (diff:∀ (σ:ℝ),DiffAt ℂ f (↑σ+↑t*I)):
   (deriv fun {σ2:ℝ}↦f (σ2+t*I))=fun (σ:ℝ)↦deriv f (σ+t*I):=by
 ext σ
 have:=deriv_comp (h:=fun (σ:ℝ)↦σ+t*I) (h₂:=f) σ (diff σ) ?_
 · simp only [deriv_add_const',_root_.deriv_ofReal,mulOne] at this
   exact this
 · apply addCst _ <| zz9n σ
lemma zz7n {σ1 σ2 t:ℝ} (t_ne_zero:t≠0):
   (∫ σ in σ1..σ2,deriv zeta (σ+t*I))=zeta (σ2+t*I)-zeta (σ1+t*I):=by
 have diff:∀ (σ:ℝ),DiffAt ℂ zeta (σ+t*I):=by
   intro σ
   refine diffAtRiemannZeta ?_
   contrapose! t_ne_zero;apply And.right;simpa [extIff] using t_ne_zero
 apply intervalIntegral.integral_deriv_eq_sub'
 · exact deriv_fun_re diff
 · intro s _
   apply DifferentiableAt.comp
   · exact (diff s).restrictScalars ℝ
   · exact addCst (c:=t*I) <| zz9n _
 · apply ContinuousOn.comp (g:=deriv zeta) ?_ ?_ (mapsTo_image _ _)
   · apply HasDerivAt.continuousOn (f':=deriv <| deriv zeta)
     intro x hx
     apply hasDerivAt_deriv_iff.mpr
     replace hx:x≠1:=by
       contrapose! hx
       simp only [hx,mem_image,extIff,add_re,ofReal_re,mul_re,I_re,mulZero,ofReal_im,
         I_im,mulOne,sub_self,addZero,one_re,add_im,mul_im,zero_add,one_im,not_exists,
         not_and]
       exact fun _ _ _↦t_ne_zero
     exact zz34 hx
   · exact contOfR.continuousOn.add contOnConst
lemma zzcf:
   ∃ (A:ℝ) (_:A∈Ioc 0 (1/2)) (C:ℝ) (_:0<C),∀ (σ1 σ2:ℝ) (t:ℝ) (_:3< |t|)
   (_:1-A/ln |t|≤σ1) (_:σ2≤2) (_:σ1<σ2),
   ‖zeta (σ2+t*I)-zeta (σ1+t*I)‖≤C*ln |t|^2*(σ2-σ1):=by
 obtain ⟨A,hA,C,Cpos,hC⟩:=zz69
 refine ⟨A,hA,C,Cpos,?_⟩
 intro σ1 σ2 t t_gt σ1_ge σ2_le σ1_lt_σ2
 have t_ne_zero:t≠0:=by contrapose! t_gt;simp only [t_gt,abs_zero,ofNNn]
 rw [← zz7n t_ne_zero]
 convert normIntLeNormLeCst ?_ using 1
 · congr;rw [_root_.abs_of_nonneg arith]
 · intro σ hσ;rw [uIoc_of_le σ1_lt_σ2.le,mem_Ioc] at hσ
   exact hC σ t t_gt ⟨leTrans σ1_ge hσ.1.le,leTrans hσ.2 σ2_le⟩
lemma ZetaInvBnd_aux' {t:ℝ} (logt_gt_one:1<ln |t|):ln |t|<ln |t|^(9:ℝ):=by
 nth_rewrite 1 [← rpOne <| ln |t|]
 exact mod_cast Real.rpow_lt_rpow_left_iff (y:=1) (z:=9) logt_gt_one |>.mpr numR
lemma zz3i {t:ℝ} (logt_gt_one:1<ln |t|):ln |t|≤ln |t|^(9:ℝ):=
   ZetaInvBnd_aux' logt_gt_one |>.le
lemma zzbb {A C1 C2:ℝ} (Apos:0<A) (C₁pos:0<C1) (C₂pos:0<C2)
   (hA:A≤1/2*(C1/(C2*2))^(4:ℝ)):
   0<(C1*A^(3/4:ℝ)-C2*2*A)⁻¹:=by
 simp only [inv_pos,sub_pos]
 apply div_lt_iff₀ posR |>.mp
 rw [divEqMulInv,← rpNeg posR,mulAssoc]
 apply lt_div_iff₀' posR |>.mp
 nth_rewrite 1 [← rpOne A]
 rw [← rpAdd posR]
 norm_num
 apply Real.rpow_lt_rpow_iff (z:=4) posR posR posR |>.mp
 rw [← rpMul posR]
 norm_num
 apply ltLeLt hA
 rw [div_mul_comm,mulOne,Real.rpow_ofNat]
 apply half_lt_self
 positivity
lemma zz7z:
   ∃ (A:ℝ) (_:A∈Ioc 0 (1/2)) (c:ℝ) (_:0<c),∀ (σ:ℝ) (t:ℝ) (_:3< |t|)
   (_:σ∈Ico (1-A/(ln |t|)^(9:ℝ)) (1+A/(ln |t|)^(9:ℝ))),
   c/(ln |t|)^(7:ℝ)≤‖zeta (σ+t*I)‖:=by
 obtain ⟨C',C'pos,hC1⟩:=zzch
 obtain ⟨A',hA',C2,C₂pos,hC2⟩:=zzcf
 set C1:=1/C'
 let A:=min A' <| (1/2:ℝ)*(C1/(C2*2))^(4:ℝ)
 have Apos:0<A:=by have:=hA'.1;positivity
 have Ale:A≤1/2:=by dsimp only [A];apply min_le_iff.mpr;left;exact hA'.2
 set C:=(C1*A^(3/4:ℝ)-C2*2*A)⁻¹
 have Cpos:0<C:=by
   refine zzbb posR posR posR ?_
   apply minLeR
 refine ⟨A,⟨Apos,by linarith [hA'.2]⟩,C⁻¹,inv_pos.mpr Cpos,?_⟩
 intro σ t t_gt hσ
 have logt_gt_one:=logt_gt_one t_gt.le
 have σ_ge:1-A/ln |t|≤σ:=by
   apply leTrans ?_ hσ.1
   suffices A/ln |t|^(9:ℝ)≤A/ln |t| by linarith
   exact div_le_div₀ Apos.le (by rfl) posR <| zz3i logt_gt_one
 obtain ⟨_,_,neOne⟩:=zz1p ⟨Apos,Ale⟩ t_gt σ_ge
 set σ':=1+A/ln |t|^(9:ℝ)
 have σ'_gt:1<σ':=by simp only [σ',lt_add_iff_pos_right];positivity
 have σ'_le:σ'≤2:=by
   simp only [σ']
   suffices A/ln |t|^(9:ℝ)<1 by linarith
   apply div_lt_one posR |>.mpr
   exact lt_trans₄ arith logt_gt_one <| ZetaInvBnd_aux' logt_gt_one
 set s:=σ+t*I
 set s':=σ'+t*I
 have e:C⁻¹/ln |t|^(7:ℝ)=1/(C*ln |t|^(7:ℝ)):=by
   rw [div_mul_eq_div_div,oneDiv]
 rw [e]
 have pos_aux:0<(σ'-1):=arith
 calc
   _≥‖zeta s'‖-‖zeta s-zeta s'‖:=?_
   _≥C1*(σ'-1)^((3:ℝ)/4)*ln |t|^((-1:ℝ)/4)-C2*ln |t|^2*(σ'-σ):=?_
   _≥C1*(A/ln |t|^(9:ℝ))^((3:ℝ)/4)*ln |t|^((-1:ℝ)/4)-C2*ln |t|^(2:ℝ)*2*A/ln |t|^(9:ℝ):=?_
   _≥C1*A^((3:ℝ)/4)*ln |t|^(-7:ℝ)-C2*2*A*ln |t|^(-7:ℝ):=?_
   _=(C1*A^((3:ℝ)/4)-C2*2*A)*ln |t|^(-7:ℝ):=ringR
   _≥_:=?_
 · apply ge_iff_le.mpr
   convert norm_sub_norm_le (a:=zeta s') (b:=zeta s'-zeta s) using 1
   · rw [(by simp:riemannZeta s'-riemannZeta s=-(riemannZeta s-riemannZeta s'))];simp only [norm_neg]
   · simp
 · apply sub_le_sub
   · have:=one_div_le ?_ posR |>.mp <| hC1 ⟨σ'_gt,σ'_le⟩ t t_gt
     · convert this using 1
       rw [oneDiv,mul_inv_rev,mulComm,mul_inv_rev,mulComm _ C'⁻¹]
       simp only [oneDiv C',C1]
       congr <;> (rw [← rpNeg arith,neg_div]);rw [neg_neg]
     · apply norm_pos_iff.mpr <| riemannZeta_ne_zero_of_one_lt_re (by simp [σ'_gt])
   · rw [(by simp:riemannZeta s-riemannZeta s'=-(riemannZeta s'-riemannZeta s)),norm_neg]
     refine hC2 σ σ' t t_gt ?_ σ'_le <| by rw [Set.mem_Ico] at hσ;exact hσ.2
     apply leTrans ?_ hσ.1
     rw [tsub_le_iff_right,← add_sub_right_comm,le_sub_iff_add_le,add_le_add_iff_left]
     exact div_le_div₀ hA'.1.le (by simp [A]) posR <| zz3i logt_gt_one
 · apply sub_le_sub (by simp only [add_sub_cancel_left,σ'];exact_mod_cast leRfl) ?_
   rw [mul_div_assoc,mulAssoc _ 2 _]
   apply mulLeMul (by exact_mod_cast leRfl) ?_ (by linarith [hσ.2]) posR
   suffices h:σ'+(1-A/ln |t|^(9:ℝ))≤(1+A/ln |t|^(9:ℝ))+σ by
     simp only [tsub_le_iff_right]
     convert! le_sub_right_of_add_le h using 1;ring_nf
   exact addLeAdd arith (by linarith [hσ.1])
 · simp_rw [tsub_le_iff_right,divEqMulInv _ (ln |t|^(9:ℝ))]
   rw [← rpNeg posR,mulRp posR posR]
   rw [← rpMul posR]
   ring_nf
   conv=> rhs;lhs;rw [mulAssoc,← rpAdd posR]
   rw [(by ring:C2*Real.log |t|^(2:ℝ)*A*Real.log |t|^(-9:ℝ)*2=C2*(Real.log |t|^(2:ℝ)*Real.log |t|^(-9:ℝ))*A*2)]
   rw [← rpAdd posR];norm_num;group;exact leRfl
 · apply divLe posR |>.mpr
   conv=> rw [mulAssoc];rhs;rhs;rw [mulComm C,← mulAssoc,← rpAdd posR]
   have:=inv_inv C ▸ mul_inv_cancel₀ (a:=C⁻¹) posR |>.symm.le
   simpa [C] using this
lemma ZetaInvBnd:
   ∃ (A:ℝ) (_:A∈Ioc 0 (1/2)) (C:ℝ) (_:0<C),∀ (σ:ℝ) (t:ℝ) (_:3< |t|)
   (_:σ∈Ico (1-A/(ln |t|)^(9:ℝ)) (1+A/(ln |t|)^(9:ℝ))),
   1/‖zeta (σ+t*I)‖≤C*(ln |t|)^(7:ℝ):=by
 obtain ⟨A,hA,c,hc,h⟩:=zz7z
 refine ⟨A,hA,c⁻¹,inv_pos.mpr hc,fun σ t ht hσ↦?_⟩
 have hL:=rpowPos (one_pos.trans (logt_gt_one ht.le)) (7:ℝ)
 have:=h σ t ht hσ
 rw [one_div_le ((div_pos hc hL).trans_le this) (mul_pos (inv_pos.mpr hc) hL)]
 calc 1/(c⁻¹*ln |t|^(7:ℝ))=c/ln |t|^(7:ℝ):=by
       rw [oneDiv,mul_inv,inv_inv,divEqMulInv]
   _≤_:=this
lemma ZetaLowerBnd:
   ∃ (A:ℝ) (_:A∈Ioc 0 (1/2)) (c:ℝ) (_:0<c),
   ∀ (σ:ℝ)
   (t:ℝ) (_:3< |t|)
   (_:σ∈Ico (1-A/(ln |t|)^(9:ℝ)) 1),
   c/(ln |t|)^(7:ℝ)≤‖zeta (σ+t*I)‖:=by
 obtain ⟨A,hA,c,hc,h⟩:=zz7z
 exact ⟨A,hA,c,hc,fun σ t ht hσ↦h σ t ht ⟨hσ.1,hσ.2.trans_le (le_add_of_nonneg_right
   (divNN hA.1.le (rpowNN (logNN arith) _)))⟩⟩
def ZetaZeroFreeGenProp (n:ℝ):Prop:=∃ (A:ℝ) (_:A∈Ioc 0 (1/2)),
   ∀ (σ:ℝ) (t:ℝ) (_:3< |t|) (_:σ∈Ico (1-A/(ln |t|)^n) 1),
   zeta (σ+t*I)≠0
lemma zzcg:ZetaZeroFreeGenProp 9:=by
 obtain ⟨A,hA,c,hc,h_lower⟩:=ZetaLowerBnd
 refine ⟨A,hA,?_⟩
 intro σ t ht hσ h_zero
 have:=h_lower σ t ht hσ
 rw [h_zero,norm_zero] at this
 have pos_bound:0<c/(ln |t|)^(7:ℝ):=by
   apply div_pos hc
   apply rpowPos
   apply logPos
   linarith
 linarith
lemma zetaDBnd:
   ∃ (A:ℝ) (_:A∈Ioc 0 (1/2)) (C:ℝ) (_:0<C),∀ (σ:ℝ) (t:ℝ) (_:3< |t|)
   (_:σ∈Ico (1-A/ln |t|^(9:ℝ)) (1+A/ln |t|^(9:ℝ))),
     ‖deriv zeta (σ+t*I)/zeta (σ+t*I)‖≤C*ln |t|^(9:ℝ):=by
 obtain ⟨A,hA,C,hC,h⟩:=ZetaInvBnd
 obtain ⟨A',hA',C',hC',h'⟩:=zz69
 use min A A',⟨lt_min hA.1 hA'.1,min_le_of_right_le hA'.2⟩,C*C',mul_pos hC hC'
 intro σ t t_gt ⟨σ_ge,σ_lt⟩
 have logt_gt:(1:ℝ)<ln |t|:=logt_gt_one t_gt.le
 have σ_ge':1-A/ln |t|^(9:ℝ)≤σ:=by
   apply leTrans (tsub_le_tsub_left ?_ 1) σ_ge
   apply divMonoR (minLeL A A')
   apply rpowNN
   linarith
 have σ_ge'':1-A'/ln |t|≤σ:=by
   apply leTrans (tsub_le_tsub_left ?_ 1) σ_ge
   apply div_le_div₀ hA'.1.le (minLeR A A') (lt_trans numR logt_gt) ?_
   rw [← rpOne (ln |t|),← rpMul arith,oneMul]
   exact rpowExpLe logt_gt.le Nat.one_le_ofNat
 replace h:=h σ t t_gt ⟨σ_ge',by calc
   σ<1+min A A'/ln |t|^(9:ℝ):=σ_lt
   _≤1+A/ln |t|^(9:ℝ):=by gcongr;simp⟩
 replace h':=h' σ t t_gt ⟨σ_ge'',by
  calc
   σ≤1+min A A'/ln |t|^(9:ℝ):=by linarith [σ_lt]
   _≤1+(1/2)/ln |t|^(9:ℝ):=by gcongr;simp [Set.mem_Ioc] at hA' hA ⊢;simp [hA.2]
   _≤1+(1/2)/1:=by
         gcongr
         calc
           1≤ln |t|:=arith
           _≤(ln |t|)^(9:ℝ):=Real.self_le_rpow_of_one_le arith arith
   _≤2:=arith
   ⟩
 simp only [norm_div]
 convert! mulLeMul h h' (by simp) ?_ using 1 <;> (norm_cast;ring_nf);positivity
lemma zz6z (T:ℝ):
   ∃ (σ:ℝ) (_:σ<1),∀ (t:ℝ) (_:|t|≤T)
   (σ':ℝ) (_:σ'≥σ),zeta (σ'+t*I)≠0:=by
 obtain ⟨g,hg,g1,hζ⟩:=zetaExt
 have hK:(fun t:ℝ↦1+t*I) '' Icc (-T) T⊆g ⁻¹' {0}ᶜ:=by
   rintro _ ⟨t,-,rfl⟩
   simp only [mem_preimage,mem_compl_iff,memSingIff]
   rcases eq_or_ne t 0 with rfl | h0
   · simp [g1]
   · intro e
     exact riemannZeta_ne_zero_of_one_le_re (s:=1+t*I) (by simp)
       (by rw [hζ _ (by simpa using h0),e,zero_div])
 obtain ⟨δ,δ0,hδ⟩:=(isCompact_Icc.image (by fun_prop)).exists_thickening_subset_open
   (isOpen_compl_singleton.preimage hg.continuous) hK
 refine ⟨1-δ/2,arith,fun t ht σ' hσ'↦?_⟩
 rcases le_or_gt 1 σ' with h | h
 · exact riemannZeta_ne_zero_of_one_le_re (by simpa using h)
 have hs:(σ':ℂ)+t*I-1≠0:=fun e↦h.ne (by simpa [sub_eq_zero] using congrArg re e)
 rw [hζ _ (sub_ne_zero.mp hs)]
 refine div_ne_zero (hδ (Metric.mem_thickening_iff.mpr ⟨1+t*I,⟨t,abs_le.mp ht,rfl⟩,?_⟩)) hs
 rw [distEq,add_sub_add_right_eq_sub,← ofReal_one,← ofReal_sub,normReal,
   normEqAbs,abs_of_neg arith]
 linarith
lemma zetaDHoloOn {S:Set ℂ} (hs1ne:1∉S)
   (nonzero:∀ s∈S,zeta s≠0):
   HoloOn (fun s↦deriv zeta s/zeta s) S:=by
 apply DifferentiableOn.div _ _ nonzero <;> intro s hs <;> apply diffWithin
 · apply zz34
   exact ne_of_mem_of_not_mem hs hs1ne
 · apply diffAtRiemannZeta
   exact ne_of_mem_of_not_mem hs hs1ne
lemma zzat:
   ∃ (σ2:ℝ) (_:σ2<1),HoloOn (fun (s:ℂ)↦deriv zeta s/(zeta s))
     (([[σ2,2]]×ℂ [[-3,3]]) \ {1}):=by
 obtain ⟨σ2,hσ2_lt_one,hζ_ne_zero⟩:=zz6z 3
 refine ⟨σ2,hσ2_lt_one,?_⟩
 let U:=([[σ2,2]]×ℂ [[-3,3]]) \ {1}
 have s_in_U_im_le3:∀ s∈U,|s.im|≤3:=by
   intro s hs
   rw [Set.mem_sdiff_singleton] at hs
   rcases hs with ⟨hbox,_hne⟩
   rcases hbox with ⟨hre,him⟩
   simp only [Set.mem_preimage] at him
   obtain ⟨him_lower,him_upper⟩:=him
   apply abs_le.2
   simp only [neg_le_self_iff,ofNNn,inf_of_le_left] at him_lower
   simp only [neg_le_self_iff,ofNNn,sup_of_le_right] at him_upper
   exact ⟨him_lower,him_upper⟩
 have s_in_U_re_ges2:∀ s∈U,σ2≤ s.re:=by
   intro s hs
   rw [Set.mem_sdiff_singleton] at hs
   rcases hs with ⟨hbox,_hne⟩
   rcases hbox with ⟨hre,_him⟩
   simp only [Set.mem_preimage] at hre
   obtain ⟨hre_lower,hre_upper⟩:=hre
   have:min σ2 2=σ2:=by
     apply minEqL
     linarith [hσ2_lt_one]
   rwa [← this]
 apply zetaDHoloOn
 · exact Set.notMem_sdiff_of_mem rfl
 · intro s hs
   rw[← re_add_im s]
   apply hζ_ne_zero
   · apply s_in_U_im_le3 _ hs
   · apply s_in_U_re_ges2 _ hs
lemma zetaDHolcSmallT':∃ (σ2:ℝ)
 (_:σ2∈Ioo 0 1),HoloOn (fun (s:ℂ)↦deriv zeta s/(zeta s))
   (([[σ2,2]]×ℂ [[-3,3]]) \ {1}):=by
 obtain ⟨σ₂',σ₂'_lt_one,holo2'⟩:=zzat
 let σ2:ℝ:=max σ₂' (1/2)
 have σ2_pos:0<σ2:=by bound
 have σ2_lt_one:σ2<1:=by bound
 refine ⟨σ2,⟨σ2_pos,σ2_lt_one⟩,holo2'.mono (fun s hs↦?_)⟩
 simp only [neg_le_self_iff,ofNNn,uIccLe,Set.mem_sdiff,mem_reProdIm,mem_Icc,
   memSingIff] at hs ⊢
 refine ⟨?_,hs.2⟩
 refine ⟨?_,hs.1.2⟩
 rcases hs.1.1 with ⟨left,right⟩
 constructor
 · apply leTrans _ left
   apply min_le_min_right
   apply leMaxL
 · rw [maxEqR arith] at right ⊢
   exact right
def holoHyp (n:ℝ):Prop:=∃ (A:ℝ) (_:A∈Ioc 0 (1/2)),
   ∀ (T:ℝ) (_:3≤T),
   HoloOn (fun (s:ℂ)↦deriv zeta s/(zeta s))
     (((Icc ((1:ℝ)-A/ln T^n) 2)×ℂ (Icc (-T) T)) \ {1})
lemma zz8y {n:ℝ} (ZetaZeroFree:ZetaZeroFreeGenProp n) (n_pos:0<n):
 holoHyp n:=by
 obtain ⟨A,A_inter,restOfZetaZeroFree⟩:=ZetaZeroFree
 obtain ⟨σ1,σ1_lt_one,noZerosInBox⟩:=zz6z 3
 let A0:=min A ((1-σ1)*ln 3^n)
 refine ⟨A0,?_,?_⟩
 · constructor
   · apply lt_min A_inter.1
     bound
   · exact leTrans (minLeL _ _) A_inter.2
 intro T hT
 apply zetaDHoloOn
 · exact Set.notMem_sdiff_of_mem rfl
 intro s hs
 rcases le_or_gt 1 s.re with one_le|lt_one
 · exact riemannZeta_ne_zero_of_one_le_re one_le
 rw [← re_add_im s]
 have:=Complex.mem_reProdIm.mp hs.1
 rcases lt_or_ge 3 |s.im| with gt3|le3
 · apply restOfZetaZeroFree _ _ gt3
   refine ⟨?_,lt_one⟩
   calc
     _≤1-A0/ln T^n:=by
       gcongr
       · exact A_inter.1.le
       · bound
       · bound
       · bound
       · exact abs_le.mpr ⟨this.2.1,this.2.2⟩
     _≤_:=this.1.1
 · apply noZerosInBox _ le3
   calc
     _≥1-A0/ln T^n:=this.1.1
     _≥1-A0/ln 3^n:=by
       gcongr
       apply le_min A_inter.1.le
       bound
     _≥1-(((1-σ1)*ln 3^n))/ln 3^n:=by
       gcongr
       apply minLeR
     _=_:=by field_simp;simp
lemma zzae:holoHyp 9:=by
 apply zz8y zzcg Nat.ofNat_pos'
lemma zz2l (f:ℕ→ℂ)
   (h:Summable f):Summable (fun n↦(f n).re):=by
 rcases h with ⟨s,hs⟩
 exact ⟨s.re,hasSum_re hs⟩
open ArithmeticFunction (vonMangoldt)
open scoped ComplexOrder in
lemma zz03
   (σ0 σ1 t:ℝ) (σ0_gt_one:1<σ0) (σ0_lt_σ1:σ0≤σ1):
   ‖(- deriv zeta (σ1+t*I)/zeta (σ1+t*I))‖≤‖deriv zeta σ0/zeta σ0‖:=by
 let s1:=σ1+t*I
 have s1_re_eq_sigma:s1.re=σ1:=by
   rw [add_re,ofReal_re,mul_I_re,ofReal_im]
   ring
 have s0_re_eq_sigma:(↑σ0:ℂ).re=σ0:=by
   rw [ofReal_re]
 let s0:=σ0
 have σ1_gt_one:1<σ1:=lt_of_le_of_lt' σ0_lt_σ1 σ0_gt_one
 have s0_gt_one:1<(↑σ0:ℂ).re:=σ0_gt_one
 have s1_re_geq_one:1<s1.re:=lt_of_lt_of_eq σ1_gt_one (id (Eq.symm s1_re_eq_sigma))
 rw [← (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div s1_re_geq_one)]
 unfold LSeries
 have summable_von_mangoldt_at_σ₀:Summable (fun i↦LSeries.term (fun n↦↑(mangoldt n)) σ0 i):=by
   exact LSeriesSummableVonMangoldt σ0_gt_one
 have summable_re_von_mangoldt_at_σ₀:
     Summable (fun i↦(LSeries.term (fun n↦↑(mangoldt n)) σ0 i).re):=by
   exact zz2l (LSeries.term (fun n↦↑(mangoldt n)) σ0)
     summable_von_mangoldt_at_σ₀
 have summable_abs_value:Summable (fun i↦‖LSeries.term (fun n↦↑(mangoldt n)) s1 i‖):=by
   rw [summable_norm_iff]
   exact LSeriesSummableVonMangoldt s1_re_geq_one
 apply leTrans <| norm_tsum_le_tsum_norm summable_abs_value
 rw [← norm_neg,← neg_div,← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div s0_gt_one]
 unfold LSeries
 rw [← re_eq_norm.mpr,re_tsum summable_von_mangoldt_at_σ₀]
 · apply Summable.tsum_mono summable_abs_value summable_re_von_mangoldt_at_σ₀
   intro n
   beta_reduce
   apply leTrans <| LSeries.norm_term_le_of_re_le_re (s:=σ0) _ _ _
   · rw [re_eq_norm.mpr]
     apply LSeries.term_nonneg
     exact_mod_cast vonMangoldtNn
   · rwa [s1_re_eq_sigma,s0_re_eq_sigma]
 · apply tsum_nonneg
   intro n
   apply LSeries.term_nonneg
   exact_mod_cast vonMangoldtNn
lemma zz7p:∃C≥0,∀(σ0 t:ℝ),1<σ0→
   ‖- deriv zeta (σ0+t*I)/zeta (σ0+t*I)‖≤(σ0-1)⁻¹+C:=by
 obtain ⟨c,hc⟩:=zetaLogDerivResidueBigO.bound
 obtain ⟨ε,ε0,h⟩:=Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hc)
 have key (σ:ℝ) (h1:1<σ) (h2:σ<1+ε):
     ‖deriv zeta σ/zeta σ‖≤(σ-1)⁻¹+c:=by
   have e:‖((σ:ℂ)-1)⁻¹‖=(σ-1)⁻¹:=by
     rw [norm_inv,← ofReal_one,← ofReal_sub,normReal,normNn arith]
   have:=@h σ (by rw [distEq,← ofReal_one,← ofReal_sub,normReal,
     normNn arith];linarith) (by simpa using h1.ne')
   simp only [Pi.sub_apply,Pi.div_apply,Pi.neg_apply,Pi.one_apply,norm_one,mulOne] at this
   have h3:=norm_sub_norm_le (-deriv zeta σ/zeta σ) ((σ:ℂ)-1)⁻¹
   rw [neg_div] at this h3
   rw [norm_neg,e] at h3
   linarith
 refine ⟨(ε/2)⁻¹+|c|,posR,fun σ0 t hσ↦?_⟩
 have:=le_abs_self c
 rcases le_or_gt σ0 (1+ε/2) with h' | h'
 · linarith [zz03 σ0 σ0 t hσ leRfl,key σ0 hσ arith,
     inv_nonneg.mpr (by linarith:0≤ε/2)]
 · have:=key (1+ε/2) arith arith
   rw [add_sub_cancel_left] at this
   linarith [zz03 (1+ε/2) σ0 t arith h'.le,
     inv_nonneg.mpr (by linarith:0≤σ0-1)]
def derivHyp (n1 n2:ℝ):Prop:=∃ (A:ℝ) (_:A∈Ioc 0 (1/2))
 (C:ℝ) (_:0<C),∀ (σ:ℝ) (t:ℝ) (_:3< |t|)
   (_:σ∈Ici (1-A/ln |t|^n1)),‖deriv zeta (σ+t*I)/zeta (σ+t*I)‖≤
     C*ln |t|^n2
lemma zzbf:derivHyp 9 9:=by
 obtain ⟨A,hA,C,hC,h₁⟩:=zetaDBnd
 obtain ⟨D,hD,h₂⟩:=zz7p
 refine ⟨A,hA,(1+C+D)*A⁻¹,by have:=hA.1;positivity,fun σ t ht hσ↦?_⟩
 have hL:0<ln |t|^(9:ℝ):=
   one_pos.trans ((logt_gt_one ht.le).trans_le (zz3i (logt_gt_one ht.le)))
 have hA1:1≤A⁻¹:=(one_le_inv₀ hA.1).mpr (by linarith [hA.2])
 have hAL:1≤A⁻¹*ln |t|^(9:ℝ):=by
   nlinarith [(logt_gt_one ht.le).trans_le (zz3i (logt_gt_one ht.le))]
 have h5:=mulMonoL (le_mul_of_one_le_left hL.le hA1) hC.le
 have h6:=le_mul_of_one_le_right hD hAL
 rcases lt_or_ge σ (1+A/ln |t|^(9:ℝ)) with h | h
 · linarith [h₁ σ t ht ⟨hσ,h⟩]
 have h3:=h₂ σ t (by linarith [div_pos hA.1 hL])
 rw [neg_div,norm_neg] at h3
 have h4:(σ-1)⁻¹≤A⁻¹*ln |t|^(9:ℝ):=by
   rw [← div_eq_inv_mul,← inv_div];exact inv_anti₀ (div_pos hA.1 hL) arith
 linarith [mul_pos hC (one_pos.trans_le hAL)]
end PNT_ZetaBounds
section PNT_SmoothExistence
open MeasureTheory Set Real
open scoped ContDiff
lemma zz4v {a b c d:ℝ} (h1:a<b) (h3:c<d):
   ∃ Ψ:ℝ→ℝ,(ContDiff ℝ ∞ Ψ)∧(HasCompactSupport Ψ)∧
   Set.indicator (Set.Icc b c) 1≤Ψ∧Ψ≤Set.indicator (Set.Ioo a d) 1∧
   (Function.support Ψ=Set.Ioo a d):=by
 have:=exists_contMDiff_zero_iff_one_iff_of_isClosed (n:=⊤)
   (modelWithCornersSelf ℝ ℝ) (s:=Set.Iic a∪Set.Ici d) (t:=Set.Icc b c)
   (IsClosed.union isClosed_Iic isClosed_Ici) isClosed_Icc
   (by
     simp_rw [Set.disjoint_union_left,Set.disjoint_iff,Set.subset_def,
       Set.mem_inter_iff,Set.mem_Iic,Set.mem_Icc,Set.mem_empty_iff_false,
       and_imp,imp_false,not_le,Set.mem_Ici]
     constructor <;> intros <;> linarith)
 obtain ⟨Ψ,hΨSmooth,hΨrange,hΨ0,hΨ1⟩:=this
 simp only [Set.mem_union,Set.mem_Iic,Set.mem_Ici,Set.mem_Icc] at*
 use Ψ
 simp only [range_subset_iff,mem_Icc] at hΨrange
 refine ⟨ContMDiff.contDiff hΨSmooth,?_,?_,?_,?_⟩
 · apply HasCompactSupport.of_support_subset_isCompact (K:=Set.Icc a d) isCompact_Icc
   simp only [supportSubIff,ne_eq,mem_Icc,← hΨ0,not_or]
   bound
 · apply Set.indicator_le'
   · intro x hx
     rw [hΨ1 x |>.mp,Pi.one_apply]
     simpa using hx
   · exact fun x _↦(hΨrange x).1
 · intro x
   apply Set.le_indicator_apply
   · exact fun _↦(hΨrange x).2
   · intro hx
     rw [← hΨ0 x |>.mp]
     simpa [-not_and,mem_Ioo,not_and_or,not_lt] using hx
 · ext x
   simp only [Function.mem_support,ne_eq,mem_Ioo,← hΨ0,not_or,not_le]
lemma zzbc:
   ∃ (ν:ℝ→ℝ),(ContDiff ℝ ∞ ν)∧(∀ x,0≤ν x)∧
   ν.support⊆Icc (1/2) 2∧∫ x in Ici 0,ν x/x=1:=by
 suffices h:∃ (ν:ℝ→ℝ),(ContDiff ℝ ∞ ν)∧(∀ x,0≤ν x)∧
     ν.support⊆Set.Icc (1/2) 2∧0<∫ x in Set.Ici 0,ν x/x by
   obtain ⟨ν,hν,hνnonneg,hνsupp,hνpos⟩:=h
   let c:=(∫ x in Ici 0,ν x/x)
   use fun y↦ν y/c
   refine ⟨hν.div_const c,fun y↦divNN (hνnonneg y) (leLt hνpos),?_,?_⟩
   · rw [Function.support_div,Function.support_const (ne_of_lt hνpos).symm,inter_univ]
     convert hνsupp
   · simp only [div_right_comm _ c _,integral_div c,div_self <| neGt hνpos,c]
 have:=zz4v (a:=1/2) (b:=1) (c:=3/2) (d:=2)
   arith arith
 obtain ⟨ν,hνContDiff,_,hν0,hν1,hνSupport⟩:=this
 use ν,hνContDiff
 unfold indicator at hν0 hν1
 simp only [mem_Icc,Pi.one_apply,Pi.le_def,mem_Ioo] at hν0 hν1
 simp only [hνSupport,subset_def,mem_Ioo,mem_Icc,and_imp]
 split_ands
 · exact fun x↦leTrans (by simp [apply_ite]) (hν0 x)
 · exact fun y hy hy'↦⟨arith,arith⟩
 · rw [integral_pos_iff_support_of_nonneg]
   · simp only [Function.support_div,measurableSet_Ici,Measure.restrict_apply',
       hνSupport,Function.support_id']
     have:(Ioo (1/2:ℝ) 2∩{0}ᶜ∩Ici 0)=Ioo (1/2) 2:=by
       ext x
       simp only [oneDiv,mem_inter_iff,mem_Ioo,mem_compl_iff,memSingIff,mem_Ici]
       bound
     simp only [this,volume_Ioo,ENNReal.ofReal_pos,sub_pos,gt_iff_lt]
     linarith
   · simp_rw [Pi.le_def,Pi.zero_apply]
     intro y
     by_cases h:y∈Function.support ν
     · apply divNN <| leTrans (by simp [apply_ite]) (hν0 y)
       rw [hνSupport,mem_Ioo] at h
       linarith [h.left]
     · simp only [Function.mem_support,ne_eq,not_not] at h
       simp [h]
   · have:(fun x↦ν x/x).support⊆Icc (1/2) 2:=by
       rw [Function.support_div,hνSupport]
       exact (inter_subset_left).trans Ioo_subset_Icc_self
     apply (integrableOn_iff_integrable_of_support_subset this).mp
     apply ContinuousOn.integrableOn_compact isCompact_Icc
     apply hνContDiff.continuous.continuousOn.div contOnId ?_
     simp only [mem_Icc,ne_eq,and_imp,id_eq]
     intros;linarith
end PNT_SmoothExistence
section PNT_MellinCalculus
open scoped ContDiff
lemma MeasureTheory.setIntegral_integral_swap {α:Type*} {β:Type*} {E:Type*}
   [MeasurableSpace α] [MeasurableSpace β] {μ:MeasureTheory.Measure α}
   {ν:MeasureTheory.Measure β} [NormedAddCommGroup E]
   [MeasureTheory.SigmaFinite ν] [NormedSpace ℝ E] [MeasureTheory.SigmaFinite μ]
   (f:α→β→E) {s:Set α} {t:Set β}
   (hf:IntegrableOn (f.uncurry) (s×ˢ t) (μ.prod ν)):
   (∫ (x:α) in s,∫ (y:β) in t,f x y ∂ν ∂μ)
     =∫ (y:β) in t,∫ (x:α) in s,f x y ∂μ ∂ν:=by
 apply integral_integral_swap
 convert hf.integrable
 exact Measure.prod_restrict s t
open Complex Topology Filter Real MeasureTheory Set
variable {𝕂:Type*} [RCLike 𝕂]
lemma MeasureTheory.integral_comp_mul_right_I0i_haar
   (f:ℝ→𝕂) {a:ℝ} (ha:0<a):
   ∫ (y:ℝ) in Ioi 0,f (y*a)/y=∫ (y:ℝ) in Ioi 0,f y/y:=by
 have:=integral_comp_mul_right_Ioi (fun y↦f y/y) 0 ha
 simp only [RCLike.ofReal_mul,zero_mul,eq_inv_smul_iff₀ (neGt ha)] at this
 rw [← integral_smul] at this
 rw [← this,setIntCongr (by simp)]
 intro _ _
 simp only [RCLike.real_smul_eq_coe_mul]
 rw [mulComm (a:𝕂),div_mul,mul_div_assoc,div_self ?_,mulOne]
 exact (RCLike.ofReal_ne_zero).mpr <| neGt ha
lemma MeasureTheory.integral_comp_mul_left_I0i_haar
   (f:ℝ→𝕂) {a:ℝ} (ha:0<a):
   ∫ (y:ℝ) in Ioi 0,f (a*y)/y=∫ (y:ℝ) in Ioi 0,f y/y:=by
 convert integral_comp_mul_right_I0i_haar f ha using 5;ring
lemma MeasureTheory.integral_comp_rpow_I0i_haar_real (f:ℝ→ℝ) {p:ℝ} (hp:p≠0):
   ∫ (y:ℝ) in Ioi 0,|p| *f (y^p)/y=∫ (y:ℝ) in Ioi 0,f y/y:=by
 rw [← integral_comp_rpow_Ioi (fun y↦f y/y) hp,setIntCongr (by simp)]
 intro y hy
 have ypos:0<y:=mem_Ioi.mp hy
 simp only [rpow_sub_one ypos.ne',smul_eq_mul]
 field_simp
lemma MeasureTheory.integral_comp_inv_I0i_haar (f:ℝ→𝕂):
   ∫ (y:ℝ) in Ioi 0,f (1/y)/y=∫ (y:ℝ) in Ioi 0,f y/y:=by
 have:=integral_comp_rpow_Ioi (fun y↦f y/y) (p:=-1) (by simp)
 rw [← this,setIntCongr (by simp)]
 intro y hy
 have:(y:𝕂)≠0:=(RCLike.ofReal_ne_zero).mpr <| LT.lt.ne' hy
 simp only [abs_neg,abs_one,rpow_neg_one,map_inv₀,div_inv_eq_mul,
   RCLike.real_smul_eq_coe_mul,RCLike.algebraMap_eq_ofReal]
 ring_nf
 simp [field]
lemma MeasureTheory.integral_comp_div_I0i_haar
   (f:ℝ→𝕂) {a:ℝ} (ha:0<a):
   ∫ (y:ℝ) in Ioi 0,f (a/y)/y=∫ (y:ℝ) in Ioi 0,f y/y:=by
 calc
   _=∫ (y:ℝ) in Ioi 0,f (a*y)/y:=?_
   _=_:=integral_comp_mul_left_I0i_haar f ha
 convert (integral_comp_inv_I0i_haar fun y↦f (a*(1/y))).symm using 4
 · rw [mul_one_div]
 · rw [one_div_one_div]
@[simp]
lemma Function.support_abs {α:Type*} (f:α→𝕂):
   (fun x↦‖f x‖).support=f.support:=by
 simp only [support,ne_eq];simp_rw [norm_ne_zero_iff]
@[simp]
lemma Function.support_ofReal {f:ℝ→ℝ}:
   (fun x↦((f x):ℂ)).support=f.support:=by
 apply Function.support_comp_eq (g:=ofReal);simp
lemma Function.support_mul_subset_of_subset {s:Set ℝ} {f g:ℝ→𝕂}
   (fSupp:f.support⊆s):(f*g).support⊆s:=by
 simp_rw [support_mul',inter_subset,subset_union_of_subset_right fSupp]
lemma Function.support_deriv_subset_Icc {a b:ℝ} {f:ℝ→𝕂}
   (fSupp:f.support⊆Set.Icc a b):
   (deriv f).support⊆Set.Icc a b:=by
   have:=support_deriv_subset (f:=fun x↦f x)
   dsimp [tsupport] at this
   have:=subset_trans this <| closure_mono fSupp
   rwa [closure_Icc] at this
lemma SetIntegral.integral_eq_integral_inter_of_support_subset {μ:Measure ℝ}
   {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   {s t:Set ℝ} {f:ℝ→E} (h:f.support⊆t) (ht:MeasurableSet t):
   ∫ x in s,f x ∂μ=∫ x in s∩t,f x ∂μ:=by
 rw [← setIntegral_indicator ht,indicator_eq_self.2 h]
lemma SetIntegral.integral_eq_integral_inter_of_support_subset_Icc {a b} {μ:Measure ℝ}
   {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   {s:Set ℝ} {f:ℝ→E} (h:f.support⊆Icc a b) (hs:Icc a b⊆s):
   ∫ x in s,f x ∂μ=∫ x in Icc a b,f x ∂μ:=by
 rw [SetIntegral.integral_eq_integral_inter_of_support_subset h measurableSet_Icc,
     inter_eq_self_of_subset_right hs]
lemma intervalIntegral.norm_integral_le_of_norm_le_const' {a b C:ℝ}
   {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   {f:ℝ→E} (hab:a≤b) (h:∀ x∈(Icc a b),‖f x‖≤C):
   ‖∫ x in a..b,f x‖≤C*|b-a|:=by
 apply normIntLeNormLeCst
 exact fun x hx↦h x <| mem_Icc_of_Ioc <| uIoc_of_le hab ▸ hx
lemma Filter.TendstoAtZero_of_support_in_Icc {a b:ℝ} (f:ℝ→𝕂) (ha:0<a)
   (fSupp:f.support⊆Set.Icc a b):
   Tends f (𝓝[>]0) (𝓝 0):=by
 apply Tendsto.comp (tendsto_nhds_of_eventually_eq ?_) tendsto_id
 filter_upwards [Ioo_mem_nhdsGT ha] with c hc;replace hc:=(mem_Ioo.mp hc).2
 have h:c∉Icc a b:=fun h↦by linarith [mem_Icc.mp h]
 convert mt (supportSubIff.mp fSupp c) h;simp
lemma Filter.TendstoAtTop_of_support_in_Icc {a b:ℝ} (f:ℝ→𝕂)
   (fSupp:f.support⊆Set.Icc a b):
   Tends f top (𝓝 0):=by
 apply Tendsto.comp (tendsto_nhds_of_eventually_eq ?_) tendsto_id
 filter_upwards [Ioi_mem_atTop b] with c hc;rw [mem_Ioi] at hc
 have h:c∉Icc a b:=fun h↦by linarith [mem_Icc.mp h]
 convert mt (supportSubIff.mp fSupp c) h;simp
lemma Filter.BigO_zero_atZero_of_support_in_Icc {a b:ℝ} (f:ℝ→𝕂) (ha:0<a)
   (fSupp:f.support⊆Set.Icc a b):
   f=O[𝓝[>] 0] fun _↦(0:ℝ):=by
 refine Eventually.isBigO ?_
 filter_upwards [Ioo_mem_nhdsGT (by linarith:(0:ℝ)<a)] with c hc
 refine norm_le_zero_iff.mpr <| Function.support_subset_iff'.mp fSupp c ?_
 exact fun h↦by linarith [mem_Icc.mp h,(mem_Ioo.mp hc).2]
lemma Filter.BigO_zero_atTop_of_support_in_Icc {a b:ℝ} (f:ℝ→𝕂)
   (fSupp:f.support⊆Set.Icc a b):
   f=O[top] fun _↦(0:ℝ):=by
 refine Eventually.isBigO ?_
 filter_upwards [Ioi_mem_atTop b] with c hc;replace hc:=mem_Ioi.mp hc
 refine norm_le_zero_iff.mpr <| Function.support_subset_iff'.mp fSupp c ?_
 exact fun h↦by linarith [mem_Icc.mp h]
lemma deriv.ofReal_comp' {f:ℝ→ℝ}:
   deriv (fun x:ℝ↦(f x:ℂ))=(fun x↦((deriv f) x:ℂ)):=
 funext fun _↦deriv.ofReal_comp
lemma zz99 (f g:ℝ→ℂ)
   (fDiff:DiffOn ℝ f (Ioi 0))
   (gDiff:DiffOn ℝ g (Ioi 0))
   (fDerivgInt:IntegrableOn (f*deriv g) (Ioi 0))
   (gDerivfInt:IntegrableOn (deriv f*g) (Ioi 0))
   (lim_at_zero:Tends (f*g) (𝓝[>] 0) (𝓝 0))
   (lim_at_inf:Tends (f*g) top (𝓝 0)):
   ∫ x in Ioi 0,f x*deriv g x=-∫ x in Ioi 0,deriv f x*g x:=by
 simpa using integral_Ioi_mul_deriv_eq_deriv_mul
   (fun x hx↦fDiff.hasDerivAt (Ioi_mem_nhds hx))
   (fun x hx↦gDiff.hasDerivAt (Ioi_mem_nhds hx))
   fDerivgInt gDerivfInt lim_at_zero lim_at_inf
lemma zz1r {a b:ℝ} (f g:ℝ→ℂ) (ha:0<a)
   (h:a≤b)
   (fSupp:f.support⊆Set.Icc a b)
   (fDiff:DiffOn ℝ f (Ioi 0))
   (gDiff:DiffOn ℝ g (Ioi 0))
   (fderivCont:ContOn (deriv f) (Ioi 0))
   (gderivCont:ContOn (deriv g) (Ioi 0)):
   ∫ x in Ioi 0,f x*deriv g x=-∫ x in Ioi 0,deriv f x*g x:=by
 have Icc_sub:Icc a b⊆Ioi 0:=(Icc_subset_Ioi_iff h).mpr ha
 have fderivSupp:=Function.support_deriv_subset_Icc fSupp
 have fgSupp:(f*g).support⊆Icc a b:=Function.support_mul_subset_of_subset fSupp
 have fDerivgInt:IntegrableOn (f*deriv g) (Ioi 0):=by
   apply (integrableOn_iff_integrable_of_support_subset <|
          Function.support_mul_subset_of_subset fSupp).mp
   exact fDiff.continuousOn.mono Icc_sub |>.mul (gderivCont.mono Icc_sub) |>.integrableOn_Icc
 have gDerivfInt:IntegrableOn (deriv f*g) (Ioi 0):=by
   apply (integrableOn_iff_integrable_of_support_subset <|
          Function.support_mul_subset_of_subset fderivSupp).mp
   exact fderivCont.mono Icc_sub |>.mul (gDiff.continuousOn.mono Icc_sub) |>.integrableOn_Icc
 have lim_at_zero:Tends (f*g) (𝓝[>]0) (𝓝 0):=
   TendstoAtZero_of_support_in_Icc (f*g) ha fgSupp
 have lim_at_inf:Tends (f*g) top (𝓝 0):=TendstoAtTop_of_support_in_Icc (f*g) fgSupp
 apply zz99 f g fDiff gDiff fDerivgInt gDerivfInt lim_at_zero lim_at_inf
def mellinConv (f g:ℝ→𝕂) (x:ℝ):𝕂:=
 ∫ y in Ioi 0,f y*g (x/y)/y
lemma zz4i (f g:ℝ→𝕂) {x:ℝ} (xpos:0<x):
   mellinConv f g x=mellinConv g f x:=by
 unfold mellinConv
 calc
   _=∫ y in Ioi 0,f (y*x)*g (1/y)/y:=?_
   _=_:=?_
 · rw [← integral_comp_mul_right_I0i_haar (fun y↦f y*g (x/y)) xpos]
   simp [div_mul_cancel_right₀ <| neGt xpos]
 · convert (integral_comp_inv_I0i_haar fun y↦f (y*x)*g (1/y)).symm using 3
   rw [one_div_one_div,mulComm,mul_comm_div,oneMul]
lemma zz8q (f g:ℝ→ℂ) (s:ℂ)
   (hf:IntegrableOn (fun x y↦f y*g (x/y)/(y:ℂ)*(x:ℂ)^(s-1)).uncurry
     (Ioi 0×ˢ Ioi 0)):
   mellin (mellinConv f g) s=mellin f s*mellin g s:=by
 dsimp [mellin,mellinConv]
 set f1:ℝ×ℝ→ℂ:=
   fun ⟨x,y⟩↦f y*g (x/y)/(y:ℂ)*(x:ℂ)^(s-1)
 calc
   _=∫ (x:ℝ) in Ioi 0,∫ (y:ℝ) in Ioi 0,f1 (x,y):=?_
   _=∫ (y:ℝ) in Ioi 0,∫ (x:ℝ) in Ioi 0,f1 (x,y):=
       setIntegral_integral_swap _ hf
   _=∫ (y:ℝ) in Ioi 0,∫ (x:ℝ) in Ioi 0,
       f y*g (x/y)/↑y*↑x^(s-1):=rfl
   _=∫ (y:ℝ) in Ioi 0,∫ (x:ℝ) in Ioi 0,
       f y*g (x*y/y)/↑y*↑(x*y)^(s-1)*y:=?_
   _=∫ (y:ℝ) in Ioi 0,∫ (x:ℝ) in Ioi 0,
       f y*↑y^(s-1)*(g x*↑x^(s-1)):=?_
   _=∫ (y:ℝ) in Ioi 0,
       f y*↑y^(s-1)*∫ (x:ℝ) in Ioi 0,g x*↑x^(s-1):=?_
   _=_:=integral_mul_const _ _
 <;> try (rw [setIntCongr (by simp)];intro y hy;simp only [ofReal_mul])
 · simp only [integral_mul_const,f1,mulComm]
 · simp only [integral_mul_const]
   have:=integral_comp_mul_right_Ioi
     (fun x↦f y*g (x/y)/(y:ℂ)*(x:ℂ)^(s-1)) 0 hy
   have y_ne_zeroℂ:(y:ℂ)≠0:=slitPlane_ne_zero (Or.inl hy)
   field_simp at this ⊢
   simp only [ofReal_mul,oneDiv,mulZero,real_smul,ofReal_inv,field] at this ⊢
   rw [← this]
   field_simp
   congr with x
   ring_nf
 · rw [setIntCongr (by simp)]
   intro x hx
   have y_ne_zeroℝ:y≠0:=neGt (mem_Ioi.mp hy)
   have y_ne_zeroℂ:(y:ℂ)≠0:=mod_cast y_ne_zeroℝ
   field_simp
   rw [mul_cpow_ofReal_nonneg hy.le hx.le]
   ring
 · apply integral_const_mul
 · congr <;> ext <;> ring
lemma zzbe {ν:ℝ→ℝ} (diffν:ContDiff ℝ 1 ν)
   (suppν:ν.support⊆Set.Icc (1/2) 2)
   {s:ℂ} (hs:s≠0):
   ∫ (x:ℝ) in Ioi 0,(ν x)*(x:ℂ)^(s-1)=
   - (1/s)*∫ (x:ℝ) in Ioi 0,(deriv ν x)*(x:ℂ)^s:=by
 let g (s:ℂ):=fun (x:ℝ)↦x^s/s
 have gderiv {s:ℂ} (hs:s≠0) {x:ℝ} (hx:x∈Ioi 0):
     deriv (g s) x=x^(s-1):=by
   have:=HasDerivAt.cpow_const (c:=s) (hasDerivAt_id (x:ℂ)) (Or.inl hx)
   simp_rw [mulOne,id_eq] at this
   rw [deriv_div_const,deriv.comp_ofReal (e:=fun x↦x^s)]
   · rw [this.deriv,mul_div_right_comm,div_self hs,oneMul]
   · apply hasDerivAt_deriv_iff.mp
     simp only [this.deriv,this]
 calc
   _=∫ (x:ℝ) in Ioi 0,↑(ν x)*deriv (@g s) x:=?_
   _=-∫ (x:ℝ) in Ioi 0,deriv (fun x↦↑(ν x)) x*@g s x:=?_
   _=-∫ (x:ℝ) in Ioi 0,deriv ν x*@g s x:=?_
   _=-∫ (x:ℝ) in Ioi 0,deriv ν x*x^s/s:=by simp only [mul_div,g]
   _=_:=?_
 · rw [setIntCongr (by simp)]
   intro _ hx
   simp only [gderiv hs hx]
 · apply zz1r (ν ·) (g s)
     (a:=1/2) (b:=2) numR numR
   · simpa only [supportSubIff,ne_eq,ofReal_eq_zero]
   · exact (Differentiable.ofReal_comp_iff.mpr
       (diffν.differentiable numR)).differentiableOn
   · refine DifferentiableOn.div_const ?_ s
     intro a ha
     refine DifferentiableAt.comp_ofReal (e:=fun x↦x^s) ?_ |>.differentiableWithinAt
     apply diffAtFunId.cpow (diffAtCst s) <| by exact Or.inl ha
   · simp only [deriv.ofReal_comp']
     exact contOfR.comp (diffν.continuous_deriv numR) |>.continuousOn
   · apply ContinuousOn.congr (f:=fun (x:ℝ)↦(x:ℂ)^(s-1)) ?_
       fun x hx↦gderiv hs hx
     exact Continuous.continuousOn (by continuity) |>.cpow contOnConst (by simp)
 · congr;funext;congr
   apply (hasDerivAt_deriv_iff.mpr ?_).ofReal_comp.deriv
   exact diffν.contDiffAt.differentiableAt numR
 · simp only [negMul,neg_inj]
   conv=> lhs;rhs;intro;rw [← mul_one_div,mulComm]
   rw [integral_const_mul]
lemma MellinOfPsi {ν:ℝ→ℝ} (diffν:ContDiff ℝ 1 ν)
   (suppν:ν.support⊆Set.Icc (1/2) 2):
   ∃ C>0,∀ (σ1:ℝ) (_:0<σ1) (s:ℂ) (_:σ1≤ s.re) (_:s.re≤2),
   ‖mellin (fun x↦(ν x:ℂ)) s‖≤C*‖s‖⁻¹:=by
 let f:=fun (x:ℝ)↦‖deriv ν x‖
 have cont:ContOn f (Icc (1/2) 2):=
   (Continuous.comp (by continuity) <| diffν.continuous_deriv numR).continuousOn
 obtain ⟨a,_,max⟩:=isCompact_Icc.exists_isMaxOn (f:=f) numR cont
 let σ2:ℝ:=2
 let C:ℝ:=f a*2^σ2*(3/2)
 have mainBnd:∀ (σ1:ℝ),0<σ1→∀ (s:ℂ),σ1≤ s.re→s.re≤2→
     ‖mellin (fun x↦(ν x:ℂ)) s‖≤C*‖s‖⁻¹:=by
   intro σ1 σ₁pos s hs₁ hs₂
   have s_ne_zero:s≠0:=fun h↦by linarith [zero_re ▸ h ▸ hs₁]
   simp only [mellin,f,zzbe diffν suppν s_ne_zero,norm_mul,smul_eq_mul,mulComm]
   gcongr
   · simp
   calc
     _≤∫ (x:ℝ) in Ioi 0,‖(deriv ν x*(x:ℂ)^s)‖:=?_
     _=∫ (x:ℝ) in Icc (1/2) 2,‖(deriv ν x*(x:ℂ)^s)‖:=?_
     _≤‖∫ (x:ℝ) in Icc (1/2) 2,‖(deriv ν x*(x:ℂ)^s)‖‖:=
         le_abs_self _
     _≤_:=?_
   · simp_rw [norm_integral_le_integral_norm]
   · apply SetIntegral.integral_eq_integral_inter_of_support_subset_Icc
     · simp only [Function.support_abs,Function.support_mul,Function.support_ofReal]
       apply subset_trans (by apply inter_subset_left) <| Function.support_deriv_subset_Icc suppν
     · exact (Icc_subset_Ioi_iff numR).mpr numR
   · have:=intervalIntegral.norm_integral_le_of_norm_le_const' (C:=f a*2^σ2)
       (f:=fun x↦f x*‖(x:ℂ)^s‖) (a:=(1/2:ℝ)) (b:=2) numR ?_
     · simp only [normEqAbs,normReal,norm_mul] at this ⊢
       rwa [(by norm_num:|(2:ℝ)-1/2|=3/2),
           intLe numR,← integral_Icc_eq_integral_Ioc] at this
     · intro x hx;
       have f_bound:=isMaxOn_iff.mp max x hx
       have pow_bound:‖(x:ℂ)^s‖≤2^σ2:=by
         rw [normCpowEqRpRePos (by linarith [mem_Icc.mp hx])]
         have xpos:0≤x:=by linarith [(mem_Icc.mp hx).1]
         have h:=rpLeRp xpos (mem_Icc.mp hx).2 (by linarith:0≤ s.re)
         exact leTrans h <| rpowExpLe numR hs₂
       convert! mulLeMul f_bound pow_bound (norm_nonneg _) ?_ using 1 <;> simp [f]
 have Cnonneg:0≤C:=by
   have hh:=mainBnd 1 numR ((3:ℂ)/2) numR numR
   have hhh:0≤‖mellin (fun x↦(ν x:ℂ)) ((3:ℂ)/2)‖:=posR
   have hhhh:0<‖(3:ℂ)/2‖⁻¹:=numR
   have:=hhh.trans hh
   exact (mul_nonneg_iff_of_pos_right hhhh).mp this
 by_cases CeqZero:C=0
 · refine ⟨1,arith,?_⟩
   intro ε εpos s hs₁ hs₂
   have:=mainBnd ε εpos s hs₁ hs₂
   rw [CeqZero,zero_mul] at this
   have:0≤1*‖s‖⁻¹:=posR
   linarith
 · exact ⟨C,lt_of_le_of_ne Cnonneg fun a↦CeqZero (id (Eq.symm a)),mainBnd⟩
def spikeD (ν:ℝ→ℝ) (ε:ℝ):ℝ→ℝ:=
 fun x↦ν (x^(1/ε))/ε
lemma spikeDMass {ν:ℝ→ℝ} (mass1:∫ x in Ioi 0,ν x/x=1) {ε:ℝ}
   (εpos:0<ε):∫ x in Ioi 0,((spikeD ν ε) x)/x=1:=
 calc
   _=∫ (x:ℝ) in Ioi 0,(|1/ε| *x^(1/ε-1)) •
     ((fun z↦(ν z)/z) (x^(1/ε))):=by
     apply setIntegral_congr_ae measIoi
     filter_upwards with x hx
     simp only [smul_eq_mul,absPos (one_div_pos.mpr εpos)]
     symm;calc
       _=(ν (x^(1/ε))/x^(1/ε))*x^(1/ε-1)*(1/ε):=ringR
       _=_:=by rw [rpow_sub hx,rpOne]
       _=(ν (x^(1/ε))/x^(1/ε)*x^(1/ε)/x)*(1/ε):=ringR
       _=_:=by rw [div_mul_cancel₀ _ (neGt (rpowPos hx (1/ε)))]
       _=(ν (x^(1/ε))/ε/x):=ringR
   _=1:=by
     rw [integral_comp_rpow_Ioi (fun z↦(ν z)/z),← mass1]
     simp only [ne_eq,div_eq_zero_iff,one_ne_zero,εpos.ne',or_self,not_false_eq_true]
lemma zz9t {ν:ℝ→ℝ} {ε:ℝ} (εpos:0<ε)
   (suppν:ν.support⊆Icc (1/2) 2):
   (fun x↦if x<0 then 0 else spikeD ν ε x).support⊆Icc (2^(-ε)) (2^ε):=by
 unfold spikeD
 simp only [oneDiv,supportSubIff,ne_eq,ite_eq_left_iff,not_lt,div_eq_zero_iff,
   not_forall,exists_prop,mem_Icc,and_imp]
 intro x hx h;push Not at h
 have:=suppν <| Function.mem_support.mpr h.1
 simp only [oneDiv,mem_Icc] at this
 have hl:=(le_rpow_inv_iff_of_pos numR hx εpos).mp this.1
 rw [inv_rpow numR ε,← rpNeg numR] at hl
 refine ⟨hl,(rpow_inv_le_iff_of_pos ?_ numR εpos).mp this.2⟩
 linarith [(by apply rpowNN numR:0≤(2:ℝ)^(-ε))]
lemma spikeDSupport' {ν:ℝ→ℝ} {ε x:ℝ} (εpos:0<ε) (xnonneg:0≤x)
   (suppν:ν.support⊆Icc (1/2) 2):
   spikeD ν ε x≠0→x∈Icc (2^(-ε)) (2^ε):=by
 intro h
 have:(fun x↦if x<0 then 0 else spikeD ν ε x) x=spikeD ν ε x:=by
   simp [xnonneg]
 rw [← this] at h
 exact (supportSubIff.mp <| zz9t εpos suppν) _ h
lemma zz6n {ν:ℝ→ℝ} {ε x:ℝ} (εpos:0<ε) (xnonneg:0≤x)
   (suppν:ν.support⊆Icc (1/2) 2):
   x∉Icc (2^(-ε)) (2^ε)→spikeD ν ε x=0:=by
 contrapose!;exact spikeDSupport' εpos xnonneg suppν
lemma spikeDCont {ν:ℝ→ℝ} {ε:ℝ} (εpos:0<ε)
   (diffν:ContDiff ℝ 1 ν):Cont (fun x↦spikeD ν ε x):=by
 apply diffν.continuous.comp (g:=ν) _ |>.div_const
 exact contId.rpow_const fun _↦Or.inr <| divNN numR εpos.le
lemma zzag {ν:ℝ→ℝ} {ε:ℝ} (εpos:0<ε)
   (diffν:ContDiff ℝ 1 ν):Cont (fun x↦(spikeD ν ε x:ℂ)):=
 contOfR.comp <| spikeDCont εpos diffν
lemma zzc3 (ν:ℝ→ℝ) {ε:ℝ} (εpos:ε>0) (s:ℂ):
   mellin (fun x↦(spikeD ν ε x:ℂ)) s=mellin (fun x↦(ν x:ℂ)) (ε*s):=by
 unfold spikeD
 push_cast
 rw [mellin_div_const,mellin_comp_rpow (fun x↦(ν x:ℂ)),absNn posR]
 simp only [oneDiv,inv_inv,ofReal_inv,div_inv_eq_mul,real_smul]
 rw [mul_div_cancel_left₀ _ (ne_zero_of_re_pos εpos)]
 ring_nf
lemma zz6l {ν:ℝ→ℝ} (diffν:ContDiff ℝ 1 ν)
   (suppν:ν.support⊆Set.Icc (1/2) 2)
   (mass1:∫ x in Set.Ioi 0,ν x/x=1):
   (fun (ε:ℝ)↦(mellin (fun x↦(ν x:ℂ)) ε)-1)=O[𝓝[>]0] id:=by
 have diff:DifferentiableWithinAt ℝ
     (fun (ε:ℝ)↦mellin (fun x↦(ν x:ℂ)) ε-1) (Ioi 0) 0:=by
   apply diffWithin
   simp only [(diffAtCst _).fun_sub_iff_left]
   refine DifferentiableAt.comp_ofReal ?_
   refine mellin_differentiableAt_of_isBigO_rpow (a:=1) (b:=-1) ?_ ?_ (by simp) ?_ (by simp)
   · apply (Continuous.continuousOn ?_).locallyIntegrableOn (by simp)
     have:=diffν.continuous;continuity
   · apply transLe (g':=fun _↦(0:ℝ)) ?_ (by simp)
     apply BigO_zero_atTop_of_support_in_Icc (a:=1/2) (b:=2)
     rwa [ν.support_ofReal]
   · apply transLe (g':=fun _↦(0:ℝ)) ?_ (by simp)
     apply BigO_zero_atZero_of_support_in_Icc (a:=1/2) (b:=2) (ha:=numR)
     rwa [ν.support_ofReal]
 have:=ofReal_zero ▸ diff.isBigO_sub
 simp only [sub_sub_sub_cancel_right,sub_zero] at this
 convert! this using 1
 simp only [mellin,zero_sub,cpow_neg_one,smul_eq_mul]
 funext ε
 congr 1
 symm
 calc (∫ (t:ℝ) in Ioi 0,(↑t)⁻¹*↑(ν t):ℂ)
     =∫ (t:ℝ) in Ioi 0,((ν t/t:ℝ):ℂ):=
       integral_congr_ae (Filter.Eventually.of_forall fun t=> by push_cast;ring)
   _=((∫ t in Ioi 0,ν t/t:ℝ):ℂ):=integral_ofReal
   _=1:=by rw [mass1,ofReal_one]
lemma MellinOf1 (s:ℂ) (h:s.re>0):
   mellin ((fun x↦if 0<x∧x≤1 then 1 else 0)) s=1/s:=by
 convert (hasMellin_one_Ioc h).right
 congr
 simp [indicator]
def smoothF (ν:ℝ→ℝ) (ε:ℝ):ℝ→ℝ:=
 mellinConv (fun x↦if 0<x∧x≤1 then 1 else 0) (spikeD ν ε)
lemma zz1n {ε:ℝ} (εpos:0<ε):
   (1-2^(-ε))/ε<ln 2:=by
 apply (div_lt_iff₀' εpos).mpr
 have:1-1/(2:ℝ)^ε=((2:ℝ)^ε-1)/(2:ℝ)^ε:=by
   rw [sub_div,div_self posR]
 rw [← Real.log_rpow numR,rpNeg numR,inv_eq_one_div (2^ε),this]
 set c:=(2:ℝ)^ε
 have hc:1<c:=by
   rw [← rpow_zero (2:ℝ)]
   apply Real.rpow_lt_rpow_of_exponent_lt numR εpos
 apply (div_lt_iff₀' posR).mpr <| lt_sub_iff_add_lt'.mp ?_
 let f:=(fun x↦x*ln x-x)
 rw [(by simp [f]:-1=f 1),(by simp [f]:c*Real.log c-c=f c)]
 have mono:StrictMonoOn f <| Ici 1:=by
   refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ ?_
   · apply contOnId.mul (contOnId.log ?_) |>.sub contOnId
     intro x hx;simp only [mem_Ici] at hx;simp only [id_eq,ne_eq];linarith
   · intro x hx;simp only [nonempty_Iio,interior_Ici',mem_Ioi] at hx
     dsimp only [f]
     rw [deriv_fun_sub,deriv_fun_mul,Real.deriv_log,deriv_id'',oneMul,mul_inv_cancel₀]
     · simp [logPos hx]
     · linarith
     · simp only [diffAtFunId]
     · simp only [differentiableAt_log_iff,ne_eq];linarith
     · exact diffAtFunId.mul <| diffAtFunId.log arith
     · simp only [diffAtFunId]
 exact mono (by rw [mem_Ici]) (mem_Ici.mpr <| leLt hc) hc
lemma zz4a {x ε:ℝ} (hx:x≤1-ln 2*ε) (εpos:0<ε):
   x<2^(-ε):=by
 calc
   x≤1-ln 2*ε:=hx
   _<2^(-ε):=?_
 rw [sub_lt_iff_lt_add,add_comm,← sub_lt_iff_lt_add]
 exact (div_lt_iff₀ εpos).mp <| zz1n εpos
lemma zz6j {ν:ℝ→ℝ} (suppν:ν.support⊆Icc (1/2) 2)
   (mass1:∫ x in Ioi 0,ν x/x=1):
   ∃ (c:ℝ),0<c∧c=ln 2∧
     ∀ (ε x) (_:0<ε),0<x→x≤1-c*ε→smoothF ν ε x=1:=by
 set c:=ln 2;use c
 refine ⟨logPos numR,rfl,?_⟩
 intro ε x εpos xpos hx
 have hx2:=zz4a hx εpos
 rewrite [← spikeDMass mass1 εpos]
 unfold smoothF mellinConv
 calc
   _=∫ (y:ℝ) in Ioi 0,
       indicator (Ioc 0 1) (fun y↦spikeD ν ε (x/y)/↑y) y:=?_
   _=∫ (y:ℝ) in Ioi 0,spikeD ν ε (x/y)/y:=?_
   _=_:=integral_comp_div_I0i_haar (fun y↦spikeD ν ε y) xpos
 · rw [setIntCongr (by simp)]
   intro y hy
   by_cases h:y≤1 <;> simp [indicator,mem_Ioi.mp hy,h]
 · rw [setIntCongr (by simp)]
   intro y hy
   have:y≠0:=by
     rintro rfl
     simp at hy
   simp only [indicator_apply_eq_self,mem_Ioc,not_and,not_le,div_eq_zero_iff,this,or_false]
   intro hy2;replace hy2:=hy2 <| mem_Ioi.mp hy
   apply zz6n εpos ?_ suppν
   · simp only [mem_Icc,not_and,not_le];intro
     linarith [(by apply (div_lt_iff₀ arith).mpr;nlinarith:x/y<2^(-ε))]
   · rw [leDiv arith,zero_mul];exact xpos.le
lemma zz4b {x ε:ℝ} (hx:1+(2*ln 2)*ε≤x)
   (hε:ε∈Ioo 0 1):
   2^ε<x:=by
 calc
   x≥1+(2*ln 2)*ε:=hx
   _>2^ε:=?_
 refine lt_add_of_sub_left_lt <| (div_lt_iff₀ hε.1).mp ?_
 calc
   2*ln 2>2*(1-2^(-ε))/ε:=?_
   _>2^ε*(1-2^(-ε))/ε:=?_
   _=(2^ε-1)/ε:=?_
 · field_simp
   exact zz1n hε.1
 · have:(2:ℝ)^ε<2:=by
     have h:=rpow_lt_rpow_of_exponent_lt (x:=2) numR hε.2
     rwa [rpOne] at h
   have pos:0<(1-2^(-ε))/ε:=by
     refine div_pos ?_ hε.1
     rw [sub_pos]
     have h:=rpow_lt_rpow_of_exponent_lt (x:=2) numR (neg_lt_zero.mpr hε.1)
     rwa [Real.rpow_zero] at h
   have:=(mul_lt_mul_iff_left₀ pos).mpr this
   ring_nf at this ⊢
   exact this
 · have:(2:ℝ)^ε*(2:ℝ)^(-ε)=(2:ℝ)^(ε-ε):=by
     rw [← rpAdd numR,add_neg_cancel,sub_self]
   conv=> lhs;lhs;ring_nf;rhs;simp [this]
lemma zz42 {x y ε:ℝ} (hε:ε∈Ioo 0 1) (hy:y∈Ioc 0 1)
 (hx2:2^ε<x):
   2<(x/y)^(1/ε):=by
 obtain ⟨εpos,ε1⟩:=hε
 obtain ⟨ypos,y1⟩:=hy
 calc
   _>(2^ε/y)^(1/ε):=?_
   _=2/y^(1/ε):=?_
   _≥2/y:=?_
   _≥2:=?_
 · rw [gt_iff_lt,div_rpow,div_rpow,lt_div_iff₀,mul_comm_div,div_self,mulOne]
   <;> try positivity
   · exact rpow_lt_rpow posR hx2 posR
   · exact LT.lt.le <| lt_trans posR hx2
 · rw [div_rpow,← rpMul,mul_div_cancel₀ 1 <| neGt εpos,rpOne] <;> positivity
 · have:y^(1/ε)≤y:=by
     nth_rewrite 2 [← rpOne y]
     exact rpow_le_rpow_of_exponent_ge ypos y1 (by linarith [one_lt_one_div εpos ε1])
   have pos:0<y^(1/ε):=rpowPos ypos _
   rw [ge_iff_le,divLe,div_mul_eq_mul_div,le_div_iff₀',mulComm] <;> try linarith
 · rw [ge_iff_le,leDiv <| ypos];exact (mul_le_iff_le_one_right zero_lt_two).mpr y1
lemma zz13 {ν:ℝ→ℝ} (suppν:ν.support⊆Icc (1/2) 2):
   ∃ (c:ℝ),0<c∧c=2*ln 2∧
     ∀ (ε x) (_:ε∈Ioo 0 1),1+c*ε≤x→smoothF ν ε x=0:=by
 set c:=2*ln 2;use c
 constructor
 · simp only [c,zero_lt_two,mul_pos_iff_of_pos_left];exact logPos numR
 constructor
 · rfl
 intro ε x hε hx
 have hx2:=zz4b hx hε
 unfold smoothF mellinConv
 simp only [ite_mul,oneMul,zero_mul,RCLike.ofReal_real_eq_id,id_eq]
 apply setIntegral_eq_zero_of_forall_eq_zero
 intro y hy
 have ypos:=mem_Ioi.mp hy
 by_cases y1:y≤1
 swap
 · simp [ypos,y1]
 simp only [mem_Ioi.mp hy,y1,and_self,↓reduceIte,div_eq_zero_iff];left
 apply zz6n hε.1 ?_ suppν
 on_goal 1=>
   simp only [mem_Icc,not_and,not_le]
 on_goal 2=>
   suffices h:2^ε<x/y by
     linarith [(by apply rpowPos numR:0<(2:ℝ)^ε)]
 all_goals
 try intro
 have:x/y=((x/y)^(1/ε))^ε:=by
   rw [← rpMul]
   simp only [oneDiv,inv_mul_cancel₀ (neGt hε.1),rpOne]
   apply div_nonneg_iff.mpr;left;
   exact ⟨(leTrans (rpowPos numR ε).le) hx2.le,ypos.le⟩
 rw [this]
 refine rpow_lt_rpow numR ?_ hε.1
 exact zz42 hε ⟨ypos,y1⟩ hx2
lemma zz2w {ν:ℝ→ℝ} (νnonneg:∀ x>0,0≤ν x)
    {x ε:ℝ} (xpos:0<x) (εpos:0<ε):
   0≤ spikeD ν ε x:=by
 dsimp [spikeD]
 have:0<x^(1/ε):=posR
 have:0≤ν (x^(1/ε)):=νnonneg _ this
 positivity
lemma zz50 {f g:ℝ→ℝ} (f_nonneg:∀ x>0,0≤f x)
   (g_nn:∀ x>0,0≤g x) {x:ℝ} (xpos:0<x):
   0≤ mellinConv f g x:=by
 dsimp [mellinConv]
 apply MeasureTheory.setIntegral_nonneg
 · exact measIoi
 · intro y ypos;simp only [mem_Ioi] at ypos
   have:0≤f y:=f_nonneg _ ypos
   have:0<x/y:=posR
   have:0≤g (x/y):=g_nn _ this
   positivity
lemma zz6p {ν:ℝ→ℝ} (νnonneg:∀ x>0,0≤ν x) {ε x:ℝ}
   (xpos:0<x) (εpos:0<ε):0≤ smoothF ν ε x:=by
 dsimp [smoothF]
 apply zz50 ?_ ?_ xpos
 · intro y hy;by_cases h:y≤1 <;> simp [h,hy]
 · intro y ypos;exact zz2w νnonneg ypos εpos
lemma zzar {x ε:ℝ} {ν:ℝ→ℝ} (xpos:0<x) (εpos:0<ε)
   (mass1:∫ x in Ioi 0,ν x/x=1):
   ∫ (y:ℝ) in Ioi 0,ν ((x/y)^(1/ε))/ε/y=1:=by
   calc
     _=∫ (y:ℝ) in Ioi 0,(ν (y^(1/ε))/ε)/y:=?_
     _=∫ (y:ℝ) in Ioi 0,ν y/y:=?_
     _=1:=mass1
   · have:=integral_comp_div_I0i_haar (fun y↦ν ((x/y)^(1/ε))/ε) xpos
     convert! this.symm using 1
     congr;funext y;congr;field_simp [mulComm]
   · have:=integral_comp_rpow_I0i_haar_real (fun y↦ν y) (one_div_ne_zero εpos.ne')
     rw [← this,absPos <| one_div_pos.mpr εpos]
     field_simp
lemma zz85 {ν:ℝ→ℝ} (νnonneg:∀ x>0,0≤ν x)
   (mass1:∫ x in Ioi 0,ν x/x=1) {ε:ℝ} (εpos:0<ε) {x:ℝ} (xpos:0<x):
   smoothF ν ε x≤1:=by
 unfold smoothF mellinConv spikeD
 have:=zzar xpos εpos mass1
 calc
   _=∫ (y:ℝ) in Ioi 0,
       (fun y↦if y∈Ioc 0 1 then 1 else 0) y*(ν ((x/y)^(1/ε))/ε/y):=?_
   _≤∫ (y:ℝ) in Ioi 0,(ν ((x/y)^(1/ε))/ε)/y:=?_
   _=1:=this
 · rw [setIntCongr (by simp)]
   simp only [ite_mul,oneMul,zero_mul,RCLike.ofReal_real_eq_id,id_eq,mem_Ioc]
   intro y hy;aesop
 · refine setIntegral_mono_on ?_ (integrable_of_integral_eq_one this) (by simp) ?_
   · refine integrable_of_integral_eq_one this |>.bdd_mul ?_
       (aeAll _ <| by aesop)
     have:(fun x↦if 0<x∧x≤1 then 1 else 0)=
         indicator (Ioc 0 1) (1:ℝ→ℝ):=by
       aesop
     simp only [mem_Ioc,this,measurableSet_Ioc,aestronglyMeasurable_indicator_iff]
     exact aestronglyMeasurable_one
   · simp only [ite_mul,oneMul,zero_mul]
     intro y hy
     by_cases h:y≤1
     · aesop
     field_simp
     simp only [mem_Ioc,h,and_false,↓reduceIte,oneDiv,mulZero]
     simp only [mem_Ioi] at hy
     apply divNN
     · apply νnonneg;exact rpowPos (div_pos xpos <| mem_Ioi.mp hy) _
     · positivity
lemma mellin1a {ν:ℝ→ℝ} (diffν:ContDiff ℝ 1 ν)
   (suppν:ν.support⊆Icc (1/2) 2)
   {ε:ℝ} (εpos:0<ε) {s:ℂ} (hs:0<s.re):
   mellin (fun x↦(smoothF ν ε x:ℂ)) s=
     s⁻¹*mellin (fun x↦(ν x:ℂ)) (ε*s):=by
 let f':ℝ→ℂ:=fun x↦spikeD ν ε x
 let f:ℝ→ℂ:=fun x↦spikeD ν ε x/x
 let g:ℝ→ℂ:=fun x↦if 0<x∧x≤1 then 1 else 0
 let F:ℝ×ℝ→ℂ:=Function.uncurry fun x y↦f y*g (x/y)*(x:ℂ)^(s-1)
 let S:={⟨x,y⟩:ℝ×ℝ | 0<x∧x≤y∧2^(-ε)≤y∧y≤2^ε}
 let F':ℝ×ℝ→ℂ:=piecewise S (fun ⟨x,y⟩↦f y*(x:ℂ)^(s-1))
    (fun _↦0)
 let Tx:=Ioc 0 ((2:ℝ)^ε)
 let Ty:=Icc ((2:ℝ)^(-ε)) ((2:ℝ)^ε)
 have Seq:S=(Tx×ˢ Ty)∩{(x,y):ℝ×ℝ | x≤y}:=by
   ext ⟨x,y⟩;constructor
   · exact fun h↦⟨⟨⟨h.1,leTrans h.2.1 h.2.2.2⟩,⟨h.2.2.1,h.2.2.2⟩⟩,h.2.1⟩
   · exact fun h↦⟨h.1.1.1,⟨h.2,h.1.2.1,h.1.2.2⟩⟩
 have SsubI:S⊆Ioi 0×ˢ Ioi 0:=
   fun z hz↦⟨hz.1,ltLtLe (by apply rpowPos;norm_num) hz.2.2.1⟩
 have SsubT:S⊆Tx×ˢ Ty:=by simp_rw [Seq,inter_subset_left]
 have Smeas:MeasurableSet S:=by
   rw [Seq];apply MeasurableSet.inter ?_ <| measurableSet_le measurable_fst measurable_snd
   simp [measurableSet_prod,Tx,Ty]
 have int_F:IntegrableOn F (Ioi 0×ˢ Ioi 0):=by
   apply IntegrableOn.congr_fun (f:=F') ?_ ?_ (by simp [measurableSet_prod]);swap
   · simp only [F,F',f,g,mul_ite,mulOne,mulZero]
     intro ⟨x,y⟩ hz
     by_cases hS:⟨x,y⟩∈S <;> simp only [hS,piecewise]
     <;> simp only [mem_prod,mem_Ioi,memPred,not_and,not_le,S] at hz hS
     · simp [div_pos hz.1 hz.2,(div_le_one hz.2).mpr hS.2.1]
     · by_cases hxy:x/y≤1
       swap
       · simp [hxy]
       have hy:y∉Icc (2^(-ε)) (2^ε):=by
         simp only [mem_Icc,not_and,not_le];exact hS hz.1 <| (div_le_one hz.2).mp hxy
       simp [zz6n εpos hz.2.le suppν hy]
   · apply Integrable.piecewise Smeas ?_ integrableOn_zero
     simp only [IntegrableOn,Measure.restrict_restrict_of_subset SsubI]
     apply MeasureTheory.Integrable.mono_measure ?_
     · apply MeasureTheory.Measure.restrict_mono' SsubT.eventuallyLE leRfl
     have:volume.restrict (Tx×ˢ Ty)=(volume.restrict Tx).prod (volume.restrict Ty):=by
       rw [Measure.prod_restrict,MeasureTheory.Measure.volume_eq_prod]
     erw [this];conv=> lhs;intro;rw [mulComm]
     apply MeasureTheory.Integrable.mul_prod (f:=fun x↦(x:ℂ)^(s-1))
       (μ:=Measure.restrict volume Tx)
     · simp only [Tx]
       rw [← IntegrableOn,integrableOn_Ioc_iff_integrableOn_Ioo,
         intervalIntegral.integrableOn_Ioo_cpow_iff]
       · simp [hs]
       · apply rpowPos numR
     · apply (ContinuousOn.div ?_ ?_ ?_).integrableOn_compact isCompact_Icc
       · exact (zzag εpos diffν).continuousOn
       · exact contOfR.continuousOn
       · intro x hx;simp only [mem_Icc] at hx;simp only [ofReal_ne_zero]
         linarith [(by apply rpowPos numR:(0:ℝ)<2^(-ε))]
 have:mellin (mellinConv g f') s=mellin g s*mellin f' s:=by
   rw [mulComm,← zz8q f' g s
     (by convert int_F using 1;simp only [f',F,f];field_simp)]
   dsimp [mellin];rw [setIntCongr (by simp)]
   intro x hx;simp_rw [zz4i _ _ <| mem_Ioi.mp hx]
 convert! this using 1
 · congr;funext x;convert! integral_ofReal.symm
   simp only [mellinConv,RCLike.ofReal_div,ite_mul,oneMul,zero_mul,@apply_ite ℝ ℂ,
     algebraMap.coe_zero,g];rfl
 · rw [MellinOf1 s hs,zzc3 ν εpos s]
   simp
lemma mellin1b {ν:ℝ→ℝ} (diffν:ContDiff ℝ 1 ν)
   (suppν:ν.support⊆Set.Icc (1/2) 2):
   ∃ (C:ℝ) (_:0<C),∀ (σ1:ℝ) (_:0<σ1)
   (s) (_:σ1≤ s.re) (_:s.re≤2) (ε:ℝ) (_:0<ε) (_:ε<1),
   ‖mellin (fun x↦(smoothF ν ε x:ℂ)) s‖≤C*(ε*‖s‖^2)⁻¹:=by
 obtain ⟨C,Cpos,hC⟩:=MellinOfPsi diffν suppν
 refine ⟨C,Cpos,?_⟩
 intro σ1 σ₁pos s hs1 hs2 ε εpos hε1
 rw [mellin1a diffν suppν εpos <| lt_of_le_of_lt' hs1 σ₁pos]
 have hh1:ε*σ1≤(ε*s).re:=by
   simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
   nlinarith
 have hh2:(ε*s).re≤2:=by
   simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
   nlinarith
 calc
   ‖s⁻¹*mellin (fun x↦(ν x:ℂ)) (ε*s)‖=
       ‖s⁻¹‖*‖mellin (fun x↦(ν x:ℂ)) (ε*s)‖:=by simp
   _≤‖s⁻¹‖*(C*(ε*‖s‖)⁻¹):=by
     gcongr
     convert! hC (ε*σ1) posR (ε*s) hh1 hh2
     simp [abs_eq_self.mpr εpos.le]
   _=C*(ε*‖s‖^2)⁻¹:=by
     simp only [norm_inv,mul_inv_rev]
     ring
lemma mellin1c {ν:ℝ→ℝ} (diffν:ContDiff ℝ 1 ν)
   (suppν:ν.support⊆Icc (1/2) 2)
   (mass1:∫ x in Ioi 0,ν x/x=1):
   (fun ε↦mellin (fun x↦(smoothF ν ε x:ℂ)) 1-1)=O[𝓝[>]0] id:=by
 have h:=zz6l diffν suppν mass1
 rw [bigOIff] at h ⊢
 obtain ⟨c,hc⟩:=h
 use c
 filter_upwards [hc,Ioo_mem_nhdsGT (by linarith:(0:ℝ)<1)] with ε hε hε'
 rw [mellin1a diffν suppν hε'.1 (s:=1) numR]
 simp only [inv_one,mulOne,oneMul,id_eq,normEqAbs]
 exact hε
lemma zz6q {η:ℝ→ℝ}
   (diffSmoothingF:ContDiff ℝ 1 η)
   (SmoothingFpos:∀ x>0,0≤η x)
   (hηs:η.support⊆Icc (1/2) 2)
   {ε:ℝ} (εpos:0<ε) {y:ℝ} (ypos:0<y):
   ContinuousAt (fun x↦smoothF η ε x) y:=by
 apply ContinuousAt.congr
   (f:=(fun x↦mellinConv (spikeD η ε)
     (fun x↦if 0<x∧x≤1 then 1 else 0) x)) _
 · filter_upwards [lt_mem_nhds ypos] with x hx
   apply zz4i _ _ hx
 apply continuousAt_of_dominated (bound:=(fun x↦2^ε*spikeD η ε x))
 · filter_upwards [lt_mem_nhds ypos] with x hx
   apply Measurable.aestronglyMeasurable
   apply Measurable.mul
   · apply Measurable.mul
     · exact Continuous.measurable <| spikeDCont εpos diffSmoothingF
     · apply Measurable.ite _ (by fun_prop) (by fun_prop)
       apply MeasurableSet.congr (s:=Ici x) (by measurability)
       ext a
       constructor
       · intro ha
         have apos:0<a:=ltLtLe hx ha
         constructor
         · exact div_pos hx apos
         · exact (div_le_one apos).mpr ha
       · intro ha
         have:0<a:=(div_pos_iff_of_pos_left hx).mp ha.1
         exact (div_le_one this).mp ha.2
   · fun_prop
 · filter_upwards [lt_mem_nhds ypos] with x hx
   filter_upwards [ae_restrict_mem (by measurability)] with t ht
   simp only [mul_ite,mulOne,mulZero,RCLike.ofReal_real_eq_id,id_eq,norm_div,normEqAbs]
   by_cases! h:spikeD η ε t=0
   · simp [h]
   have:=spikeDSupport' εpos ht.le hηs h
   have dsnonneg:0≤ spikeD η ε t:=by
     apply zz2w <;> assumption
   calc
     _≤|spikeD η ε t|/|t|:=by
       gcongr
       · split_ifs with h
         · apply le_refl
         · exact dsnonneg
     _≤_:=by
       rw [_root_.abs_of_nonneg dsnonneg,mulComm,div_eq_mul_one_div,_root_.abs_of_pos ht]
       gcongr
       apply (one_div_le ht (by bound)).mpr
       · convert this.1 using 1
         rw [div_eq_iff posR,← rpAdd numR,neg_add_cancel,rpow_zero]
 · apply Integrable.const_mul
   apply (integrable_indicator_iff (by measurability)).mp
   apply (integrableOn_iff_integrable_of_support_subset (s:=Icc (2^(-ε)) (2^ε)) _).mp
   · apply ContinuousOn.integrableOn_compact isCompact_Icc
     apply ContinuousOn.congr (f:=spikeD η ε)
     · apply Continuous.continuousOn
       apply spikeDCont<;> assumption
     · intro x hx
       have:x∈Ioi 0:=by
         apply mem_Ioi.mpr
         apply ltLtLe (by bound) hx.1
       rw [indicator,if_pos this]
   · unfold indicator
     simp_rw [mem_Ioi]
     apply supportSubIff.mpr
     simp only [ne_eq,ite_eq_right_iff,Classical.not_imp,mem_Icc,and_imp]
     intro x hx
     apply spikeDSupport' εpos hx.le hηs
 · have:∀ᵐ (a:ℝ) ∂volume.restrict (Ioi 0),a≠y:=by
     apply ae_iff.mpr
     simp
   filter_upwards [ae_restrict_mem (by measurability),this] with x hx hx2
   simp only [mem_Ioi] at hx
   apply ContinuousAt.div_const
   apply ContinuousAt.mul (by fun_prop)
   have:(fun x_1↦if 0<x_1/x∧x_1/x≤1 then 1 else 0)=
       (Ioc 0 x).indicator (fun _↦(1:ℝ)):=by
     ext t
     unfold indicator
     simp [div_pos_iff_of_pos_right,div_le_one₀,hx]
   rw [this]
   apply ContinuousOn.continuousAt_indicator (by fun_prop)
   simp [frontier_Ioc hx,ypos.ne',hx2.symm]
lemma zz6k {Ψ:ℝ→ℝ} {ε:ℝ} (diffΨ:ContDiff ℝ 1 Ψ)
   (suppΨ:Ψ.support⊆Icc (1/2) 2) (hε:ε∈Ioo 0 1)
   (Ψnonneg:∀ x>0,0≤Ψ x) (mass1:∫ x in Ioi 0,Ψ x/x=1)
   {s:ℂ} (hs:0<s.re):MellinConvergent (fun x↦(smoothF Ψ ε x:ℂ)) s:=by
 apply mellinConvergent_of_isBigO_rpow_exp zero_lt_one _ _ _ hs
 · apply ContinuousOn.locallyIntegrableOn _ (by measurability)
   apply contOnForallContAt
   exact fun x hx↦zz6q diffΨ Ψnonneg suppΨ hε.1 hx |>.ofReal
 · rw [bigOIff]
   use 1
   obtain ⟨c,cpos,ceq,hc⟩:=zz13 suppΨ
   filter_upwards [evGE (1+c*ε)] with x hx
   rw [hc _ _ hε hx]
   simp only [ofReal_zero,norm_zero,negMul,oneMul,normEqAbs,abs_exp]
   bound
 · rw [bigOIff]
   use 1
   filter_upwards [eventually_mem_nhdsWithin] with x hx
   simp only [normReal,normEqAbs,neg_zero,rpow_zero,one_mem,CStarRing.norm_of_mem_unitary,
     mulOne]
   rw [_root_.abs_of_nonneg <| zz6p Ψnonneg hx hε.1]
   exact zz85 Ψnonneg mass1 hε.1 hx
lemma zz02 {Ψ:ℝ→ℝ} {ε:ℝ} (diffΨ:ContDiff ℝ 1 Ψ)
   (suppΨ:Ψ.support⊆Icc (1/2) 2) (hε:ε∈Ioo 0 1)
   (Ψnonneg:∀ x>0,0≤Ψ x) (mass1:∫ x in Ioi 0,Ψ x/x=1)
   {s:ℂ} (hs:0<s.re):
   DiffAt ℂ (mellin (fun x↦(smoothF Ψ ε x:ℂ))) s:=by
 apply mellin_differentiableAt_of_isBigO_rpow_exp zero_lt_one _ _ _ hs
 · apply ContinuousOn.locallyIntegrableOn _ (by measurability)
   apply contOnForallContAt
   exact fun x hx↦zz6q diffΨ Ψnonneg suppΨ hε.1 hx |>.ofReal
 · rw [bigOIff]
   use 1
   obtain ⟨c,cpos,ceq,hc⟩:=zz13 suppΨ
   filter_upwards [evGE (1+c*ε)] with x hx
   rw [hc _ _ hε hx]
   simp only [ofReal_zero,norm_zero,negMul,oneMul,normEqAbs,abs_exp]
   bound
 · rw [bigOIff]
   use 1
   filter_upwards [eventually_mem_nhdsWithin] with x hx
   simp only [normReal,normEqAbs,neg_zero,rpow_zero,one_mem,CStarRing.norm_of_mem_unitary,
     mulOne]
   rw [_root_.abs_of_nonneg <| zz6p Ψnonneg hx hε.1]
   exact zz85 Ψnonneg mass1 hε.1 hx
end PNT_MellinCalculus
section PNT_MediumPNT
open Set Function Filter Complex Real
open ArithmeticFunction (vonMangoldt)
open scoped Chebyshev ArithmeticFunction.vonMangoldt
namespace Chebyshev
lemma psi_eq_sum_range (x:ℝ):
   ψ x=∑ n∈Finset.range (⌊x⌋₊+1),Λ n:=by
 rw [psi_eq_sum_Icc,Nat.range_succ_eq_Icc_zero]
end Chebyshev
lemma dirichletD (s:ℂ) (hs:1<s.re):
   - deriv zeta s/zeta s=∑' n,Λ n/(n:ℂ)^s:=by
 rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
 dsimp [LSeries,LSeries.term]
 nth_rewrite 2 [Summable.tsum_eq_add_tsum_ite (b:=0) ?_]
 · simp
 · have:=LSeriesSummableVonMangoldt hs
   dsimp [LSeriesSummable] at this
   convert! this;rename ℕ=> n
   by_cases h:n=0 <;> simp [LSeries.term,h]
abbrev mellinTerm
   (η:ℝ→ℝ) (ε:ℝ) (X:ℝ):ℂ→ℂ:=
 fun s↦(- deriv zeta s)/zeta s*
   mellin (fun x↦(smoothF η ε x:ℂ)) s*(X:ℂ)^s
def smooth (η:ℝ→ℝ) (ε:ℝ) (X:ℝ):ℂ:=
 VerticalIntegral' (mellinTerm η ε X) ((1:ℝ)+(ln X)⁻¹)
open ComplexConjugate
lemma zz05
   {η:ℝ→ℝ} {ε X:ℝ} (Xpos:0<X) (s:ℂ):
   mellinTerm η ε X (conj s)=
     conj (mellinTerm η ε X s):=by
 unfold mellinTerm
 simp only [map_mul,map_div₀,map_neg]
 congr
 · exact zzb4 s
 · exact riemannZeta_conj s
 · unfold mellin
   rw[← integral_conj]
   apply setIntCongr measIoi
   intro x xpos
   simp only [smul_eq_mul,map_mul,conjOfR]
   congr
   nth_rw 1 [← map_one conj]
   rw[← map_sub,Complex.cpow_conj,conjOfR]
   rw[Complex.arg_ofReal_of_nonneg xpos.le]
   exact Real.pi_ne_zero.symm
 · rw[Complex.cpow_conj,conjOfR]
   rw[Complex.arg_ofReal_of_nonneg Xpos.le]
   exact Real.pi_ne_zero.symm
open MeasureTheory
lemma zz12 {η:ℝ→ℝ}
   (diffSmoothingF:ContDiff ℝ 1 η)
   (SmoothingFpos:∀ x>0,0≤η x)
   (hηs:support η⊆Icc (1/2) 2)
   (mass1:∫ (x:ℝ) in Ioi 0,η x/x=1)
   {ε:ℝ} (εpos:0<ε) (hε1:ε<1) {σ:ℝ} (σ_gt:1<σ) (σ_le:σ≤2):
   Intg
     (fun (y:ℝ)↦mellin (fun x↦(smoothF η ε x:ℂ)) (σ+y*I)):=by
 obtain ⟨c,cpos,hc⟩:=mellin1b diffSmoothingF hηs
 apply Integrable.mono' (g:=(fun t↦c/ε*1/(1+t^2)))
 · apply Integrable.const_mul integrable_inv_one_add_sq
 · apply Continuous.aestronglyMeasurable
   apply continuous_iff_continuousAt.mpr
   intro x
   have:=zz02 diffSmoothingF hηs ⟨εpos,hε1⟩
     SmoothingFpos mass1 (s:=σ+x*I) (by simp only [add_re,ofReal_re,mul_re,I_re,
       mulZero,ofReal_im,I_im,mulOne,sub_self,addZero];linarith) |>.continuousAt
   fun_prop
 · filter_upwards [] with t
   calc
     _≤c/ε*1/(σ^2+t^2):=by
       convert hc (σ/2) arith (σ+t*I) (by simp only [add_re,ofReal_re,mul_re,
         I_re,mulZero,ofReal_im,I_im,mulOne,sub_self,addZero,half_le_self_iff];linarith)
         (by simp only [add_re,ofReal_re,mul_re,I_re,mulZero,ofReal_im,I_im,mulOne,
           sub_self,addZero];linarith) ε εpos hε1 using 1
       simp only [mulOne,sqNorm,normSq_apply,add_re,ofReal_re,mul_re,I_re,
         mulZero,ofReal_im,I_im,sub_self,addZero,add_im,mul_im,zero_add,mul_inv_rev]
       ring_nf
     _≤_:=by
       gcongr;nlinarith
lemma zz2q {η:ℝ→ℝ}
   (diffSmoothingF:ContDiff ℝ 1 η)
   (SmoothingFpos:∀ x>0,0≤η x)
   (hηs:support η⊆Icc (1/2) 2)
   (mass1:∫ (x:ℝ) in Ioi 0,η x/x=1) {X:ℝ}
   (X_pos:0<X) {ε:ℝ} (εpos:0<ε)
   (hε1:ε<1) {σ:ℝ} (σ_gt:1<σ) (σ_le:σ≤2):
   ∫ (t:ℝ),
     ∑' (n:ℕ),(mangoldt n)/(n:ℂ)^(σ+t*I)*
       mellin (fun x↦↑(smoothF η ε x)) (σ+t*I)*(X:ℂ)^(σ+t*I)=
   ∑' (n:ℕ),
     ∫ (t:ℝ),(mangoldt n)/(n:ℂ)^(σ+↑t*I)*
       mellin (fun x↦↑(smoothF η ε x)) (σ+↑t*I)*(X:ℂ)^(σ+t*I):=by
 have cont_mellin_smooth:Cont fun (a:ℝ)↦
     mellin (fun x↦(smoothF η ε x:ℂ)) (σ+↑a*I):=by
   rw [← continuousOn_univ]
   refine ContinuousOn.comp' ?_ ?_ ?_ (t:={z:ℂ | 0<z.re })
   · refine contOnForallContAt ?_
     intro z hz
     exact (zz02 diffSmoothingF hηs ⟨εpos,hε1⟩
       SmoothingFpos mass1 hz).continuousAt
   · fun_prop
   · simp only [mapsTo_univ_iff,memPred,add_re,ofReal_re,mul_re,I_re,mulZero,
       ofReal_im,I_im,mulOne,sub_self,addZero,forall_const];linarith
 have abs_two:∀ a:ℝ,∀ i:ℕ,‖(i:ℂ)^((σ:ℂ)+↑a*I)‖₊=i^σ:=by
   intro a i
   simp_rw [← norm_toNNReal]
   rw [norm_natCast_cpow_of_re_ne_zero _ (by simp only [add_re,ofReal_re,mul_re,I_re,mulZero,
     ofReal_im,I_im,mulOne,sub_self,addZero,ne_eq];linarith)]
   simp only [add_re,ofReal_re,mul_re,I_re,mulZero,ofReal_im,I_im,mulOne,sub_self,
     addZero,Real.toNNReal_of_nonneg <| rpowNN (y:=σ) (x:=i) arith]
   norm_cast
 rw [MeasureTheory.integral_tsum]
 · have x_neq_zero:X≠0:=arith
   intro i
   by_cases i_eq_zero:i=0
   · simpa [i_eq_zero] using aestronglyMeasurable_const
   · have hc (c:ℂ) (hc:c≠0):Cont fun t:ℝ↦c^((σ:ℂ)+t*I):=
       .const_cpow (by fun_prop) (.inl hc)
     exact (((contConst.div₀ (hc _ (by simpa)) fun t↦by simp [i_eq_zero]).mul
       cont_mellin_smooth).mul (hc _ (by simpa))).aestronglyMeasurable
 · rw [← lt_top_iff_ne_top]
   simp_rw [enorm_mul,enorm_eq_nnnorm,nnnorm_div,← norm_toNNReal,
     normCpowEqRpRePos X_pos,norm_toNNReal,abs_two]
   simp only [nnnorm_real,add_re,ofReal_re,mul_re,I_re,mulZero,ofReal_im,I_im,mulOne,
     sub_self,addZero]
   simp_rw [MeasureTheory.lintegral_mul_const' (r:=↑(X^σ).toNNReal) (hr:=by simp),
     ENNReal.tsum_mul_right]
   apply ENNReal.mul_lt_top ?_ ENNReal.coe_lt_top
   conv=>
     arg 1
     arg 1
     intro i
     rw [MeasureTheory.lintegral_const_mul' (hr:=by simp)]
   rw [ENNReal.tsum_mul_right]
   apply ENNReal.mul_lt_top
   · rw [lt_top_iff_ne_top,ENNReal.tsum_coe_ne_top_iff_summable_coe]
     push_cast
     convert (LSeriesSummableVonMangoldt (s:=σ)
       (by simp only [ofReal_re];linarith)).norm
     rw [LSeries.term_def]
     split_ifs with h <;> simp[h]
   · simp_rw [← enorm_eq_nnnorm]
     rw [← MeasureTheory.hasFiniteIntegral_iff_enorm]
     exact zz12 diffSmoothingF SmoothingFpos hηs
           mass1 εpos hε1 σ_gt σ_le |>.hasFiniteIntegral
lemma zzc1 {η:ℝ→ℝ}
   (diffSmoothingF:ContDiff ℝ 1 η)
   (SmoothingFpos:∀ x>0,0≤η x)
   (hηs:Function.support η⊆Icc (1/2) 2)
   (mass1:∫ x in Ioi (0:ℝ),η x/x=1)
   {X:ℝ} (X_gt:3<X) {ε:ℝ} (εpos:0<ε) (hε1:ε<1):
   smooth η ε X=
     ∑' n,mangoldt n*smoothF η ε (n/X):=by
 dsimp [smooth,mellinTerm,VerticalIntegral',VerticalIntegral]
 set σ:ℝ:=1+(ln X)⁻¹
 have log_gt:1<ln X:=logt_gt_one X_gt.le
 have σ_gt:1<σ:=by
   simp only [σ]
   have:0<(ln X)⁻¹:=by
     simp only [inv_pos]
     linarith
   linarith
 have σ_le:σ≤2:=by
   simp only [σ]
   have:(ln X)⁻¹<1:=inv_lt_one_of_one_lt₀ log_gt
   linarith
 calc
   _=1/(2*π*I)*(I*∫ (t:ℝ),∑' n,Λ n/(n:ℂ)^(σ+↑t*I)*
     mellin (fun x↦↑(smoothF η ε x)) (σ+↑t*I)*X^(σ+↑t*I)):=?_
   _=1/(2*π*I)*(I*∑' n,∫ (t:ℝ),Λ n/(n:ℂ)^(σ+↑t*I)*
     mellin (fun x↦↑(smoothF η ε x)) (σ+↑t*I)*X^(σ+↑t*I)):=?_
   _=1/(2*π*I)*(I*∑' n,Λ n*∫ (t:ℝ),
     mellin (fun x↦↑(smoothF η ε x)) (σ+↑t*I)*
       (X/(n:ℂ))^(σ+↑t*I)):=?_
   _=1/(2*π)*(∑' n,Λ n*∫ (t:ℝ),
     mellin (fun x↦↑(smoothF η ε x)) (σ+↑t*I)*
       (X/(n:ℂ))^(σ+↑t*I)):=?_
   _=∑' n,Λ n*(1/(2*π)*∫ (t:ℝ),
     mellin (fun x↦↑(smoothF η ε x)) (σ+↑t*I)*
       (X/(n:ℂ))^(σ+↑t*I)):=?_
   _=∑' n,Λ n*(1/(2*π)*∫ (t:ℝ),
     mellin (fun x↦↑(smoothF η ε x)) (σ+↑t*I)*
       ((n:ℂ)/X)^(-(σ+↑t*I))):=?_
   _=_:=?_
 · congr;ext t
   rw [dirichletD]
   · rw [← tsum_mul_right,← tsum_mul_right]
   · simp [σ_gt]
 · congr
   exact zz2q diffSmoothingF SmoothingFpos
     hηs mass1 arith εpos hε1 σ_gt σ_le
 · field_simp;congr;ext n;rw [← MeasureTheory.integral_const_mul];congr;ext t
   by_cases n_ne_zero:n=0
   · simp [n_ne_zero]
   rw [mul_div_assoc,mulAssoc]
   congr
   rw [(div_eq_iff ?_).mpr]
   · have:=@mul_cpow_ofReal_nonneg (a:=X/(n:ℝ)) (b:=(n:ℝ)) (r:=σ+I*t) ?_ ?_
     · push_cast at this ⊢
       rw [← this,div_mul_cancel₀]
       · simp only [ne_eq,Nat.cast_eq_zero,n_ne_zero,not_false_eq_true]
     · apply divNN (by linarith:0≤X);simp
     · simp
   · simp only [ne_eq,cpow_eq_zero_iff,Nat.cast_eq_zero,n_ne_zero,false_and,
       not_false_eq_true]
 · conv=> rw [← mulAssoc,div_mul];lhs;lhs;rhs;simp
 · simp_rw [← tsum_mul_left,← mulAssoc,mulComm]
 · have ht (t:ℝ):-(σ+t*I)=(-1)*(σ+t*I):=by simp
   have hn (n:ℂ):(n/X)^(-1:ℂ)=X/n:=by simp [cpow_neg_one]
   have (n:ℕ):(log ((n:ℂ)/(X:ℂ))*-1).im=0:=by
     simp [Complex.log_im,arg_eq_zero_iff,divNN (castNn _) (by linarith:0≤X)]
   have h (n:ℕ) (t:ℝ):((n:ℂ)/X)^((-1:ℂ)*(σ+t*I))=
       ((n/X)^(-1:ℂ))^(σ+↑t*I):=by
     rw [cpow_mul] <;> {rw [this n];simp [Real.pi_pos,Real.pi_nonneg]}
   conv=> rhs;lhs;intro n;rhs;rhs;rhs;intro t;rhs;rw [ht t,h n t];lhs;rw [hn]
 · push_cast
   congr
   ext n
   by_cases n_zero:n=0
   · simp [n_zero]
   have n_pos:0<n:=by
     simpa only [n_zero,gt_iff_lt,false_or] using (Nat.eq_zero_or_pos n)
   congr
   have:=mellinInv_mellin_eq σ (f:=fun x↦(smoothF η ε x:ℂ)) (x:=n/X)
     ?_ ?_ ?_ ?_
   · beta_reduce at this
     dsimp [mellinInv,VerticalIntegral] at this
     convert! this using 4
     · norm_cast
     · rw [mulComm]
       norm_cast
   · exact div_pos (by exact_mod_cast n_pos) (by linarith:0<X)
   · apply zz6k diffSmoothingF hηs ⟨εpos,hε1⟩
       SmoothingFpos mass1
     simp only [ofReal_re]
     linarith
   · dsimp [VerticalIntegrable]
     apply zz12 diffSmoothingF SmoothingFpos
       hηs mass1 εpos hε1 σ_gt σ_le
   · refine ContinuousAt.comp (g:=ofReal) RCLike.continuous_ofReal.continuousAt ?_
     exact zz6q diffSmoothingF SmoothingFpos hηs
       εpos posR
lemma zzav {smoothF:(ℝ→ℝ)→ℝ→ℝ→ℝ} (η:ℝ→ℝ)
   (c₁:ℝ) (c1_pos:0<c₁) (c1_lt:c₁<1)
   (c₂:ℝ) (c2_pos:0<c₂) (c2_lt:c₂<2)
   (hc2:∀ (ε x:ℝ),ε∈Ioo 0 1→1+c₂*ε≤x→smoothF η ε x=0)
   (C:ℝ) (C_eq:C=6*(3*c₁+c₂))
   (ε:ℝ) (hε0:0<ε) (hε1:ε<1)
   (X:ℝ) (X_pos:0<X) (X_gt_three:3<X)
   (X_bound_1:1≤X*ε*c₁) (X_bound_2:1≤X*ε*c₂)
   (smooth1BddAbove:∀ (n:ℕ),0<n→smoothF η ε (↑n/X)≤1)
   (smooth1BddBelow:∀ (n:ℕ),0<n→smoothF η ε (↑n/X)≥0)
   (smoothIs1:∀ (n:ℕ),0<n→↑n≤X*(1-c₁*ε)→
     smoothF η ε (↑n/X)=1)
   (smoothIs0:∀ (n:ℕ),1+c₂*ε≤↑n/X→smoothF η ε (↑n/X)=0):
 ‖(↑((∑' (n:ℕ),mangoldt n*smoothF η ε (↑n/X))):ℂ) -
     ψ X‖≤
   C*ε*X*ln X:=by
 norm_cast
 let F:=smoothF η ε
 let n₀:=⌈X*(1-c₁*ε)⌉₊
 have n0_pos:0<n₀:=by
   simp only [Nat.ceil_pos,n₀]
   subst C_eq
   simp_all only [mem_Ioo,and_imp,ge_iff_le,implies_true,mul_pos_iff_of_pos_left,sub_pos]
   exact (mul_le_of_le_one_right c1_pos.le hε1.le).trans_lt c1_lt
 have n0_inside_le_X:X*(1-c₁*ε)≤X:=by
   nth_rewrite 2 [← mulOne X]
   apply mulMonoL _ X_pos.le
   apply sub_le_self
   positivity
 have n0_le:n₀≤X*((1-c₁*ε))+1:=by
   simp only [n₀]
   exact leLt (Nat.ceil_lt_add_one (by bound))
 have n0_gt:X*((1-c₁*ε))≤n₀:=by
   simp only [n₀]
   exact leCeil (X*(1-c₁*ε))
 have sumΛ:Summable (fun (n:ℕ)↦Λ n*F (n/X)):=by
   exact (summable_of_ne_finset_zero fun a s=>mul_eq_zero_of_right _
   (hc2 _ _ (⟨hε0,hε1⟩) ((leDiv X_pos).2 (Nat.ceil_le.1 (not_lt.1
   (s ∘ memRange.2))))))
 have sumΛn₀ (n₀:ℕ):Summable (fun n↦Λ (n+n₀)*F ((n+n₀)/X)):=by
   exact_mod_cast sumΛ.comp_injective fun Q=> by omega
 rw[← Summable.sum_add_tsum_nat_add' (k:=n₀) (mod_cast sumΛn₀ n₀)]
 let n1:=⌊X*(1+c₂*ε)⌋₊
 have n1_pos:0<n1:=by
   dsimp only [n1]
   apply Nat.le_floor
   rw[Nat.succ_eq_add_one,zero_add]
   norm_cast
   apply one_le_mul_of_one_le_of_one_le arith
   apply le_add_of_nonneg_right
   positivity
 have n1_ge:X*(1+c₂*ε)-1≤n1:=by
   simp only [tsub_le_iff_right,n1]
   exact leLt (Nat.lt_floor_add_one (X*(1+c₂*ε)))
 have n1_le:(n1:ℝ)≤X*(1+c₂*ε):=by
   simp only [n1]
   exact floorLe (by bound)
 have n1_ge_n0:n₀≤n1:=by
   exact_mod_cast le_imp_le_of_le_of_le n0_le n1_ge arith
 have n1_sub_n0:(n1:ℝ)-n₀≤X*ε*(c₂+c₁):=by
   calc
     (n1:ℝ)-n₀≤X*(1+c₂*ε)-n₀:=by
                       exact sub_le_sub_right n1_le ↑n₀
      _≤X*(1+c₂*ε)-(X*(1-c₁*ε)):=by
         exact tsub_le_tsub_left n0_gt (X*(1+c₂*ε))
      _=X*ε*(c₂+c₁):=ringR
 rw[show (∑' (n:ℕ),Λ (n+n₀:)*F ((n+n₀:)/X))=
     (∑ n∈Finset.range (n1-n₀),Λ (n+n₀)*F ((n+n₀)/X))+
     (∑' (n:ℕ),Λ (n+n1:)*F ((n+n1:)/X)) by
   rw[← Summable.sum_add_tsum_nat_add' (k:=n1-n₀)]
   · congr! 5
     · simp only [castAdd]
     · omega
     · congr! 1
       norm_cast
       omega
   · convert sumΛn₀ ((n1-n₀)+n₀) using 4
     · omega
     · congr! 1
       norm_cast
       omega]
 rw [show(∑' (n:ℕ),Λ (n+n1)*F (↑(n+n1)/X))=Λ (n1)*F (↑n1/X) by
   have:(∑' (n:ℕ),Λ (n+n1)*F (↑(n+n1)/X))=
       Λ (n1)*F (↑n1/X)+(∑' (n:ℕ),Λ (n+1+n1)*F (↑(n+1+n1)/X)):=by
     let fTemp:=fun n↦Λ (n+n1)*F ((↑n+↑n1)/X)
     have hTemp (n:ℕ):fTemp n=Λ (n+n1)*F (↑(n+n1)/X):=by rw[castAdd]
     rw[← tsum_congr hTemp,← tsum_congr fun n↦(hTemp (n+1))]
     have:Λ n1*F (↑n1/X)=fTemp 0:=by
       dsimp only [fTemp]
       rw[← castAdd,zero_add]
     rw[this]
     exact Summable.tsum_eq_zero_add (sumΛn₀ n1)
   rw[this]
   apply add_eq_left.mpr
   convert tsum_zero with n
   convert mulZero _
   apply smoothIs0
   rw[← mul_le_mul_iff_left₀ X_pos]
   rw [(by field_simp:↑(n+1+n1)/X*X=↑(n+1+n1)),
     (by ring:(1+c₂*ε)*X=1+(X*(1+c₂*ε)-1)),castAdd,castAdd]
   bound]
 have X_le_floor_add_one:X≤↑⌊X+1⌋₊:=by
   rw[Nat.floor_add_one arith,castAdd,castOne]
   apply leTrans <| leCeil X
   exact_mod_cast Nat.ceil_le_floor_add_one X
 have floor_X_add_one_le_self:↑⌊X+1⌋₊≤X+1:=floorLe posR
 rw [show ψ X=
     (∑ x∈Finset.range n₀,Λ x)+
     ∑ x∈Finset.range (⌊X+1⌋₊-n₀),Λ (x+↑n₀) by
   field_simp
   simp only [add_comm _ n₀]
   rw [← Finset.sum_range_add,Nat.add_sub_of_le,Chebyshev.psi_eq_sum_range,
     Nat.floor_add_one X_pos.le]
   dsimp only [n₀]
   exact Nat.ceil_le.mpr arith]
 rw [show ∑ n∈Finset.range n₀,Λ n*F (↑n/X)=
     ∑ n∈Finset.range n₀,Λ n by
   apply sumCongr rfl
   intro n hn
   obtain rfl|n_zero:=eq_or_ne n 0
   · simp only [ArithmeticFunction.map_zero,CharP.cast_eq_zero,zero_div,zero_mul]
   · convert mulOne _
     apply smoothIs1 n (Nat.zero_lt_of_ne_zero n_zero) ?_
     simp only [memRange,n₀] at hn
     exact Nat.lt_ceil.mp hn |>.le]
 have vonBnd1:
   ∀ n∈Finset.range (n1-n₀),‖Λ (n+n₀)‖≤ln (X*(1+c₂*ε)):=by
   intro n hn
   have n_add_n0_le_n1:(n:ℝ)+n₀≤n1:=by
     apply leLt
     rw[memRange] at hn
     rw[← add_lt_add_iff_right (-↑n₀),add_neg_cancel_right,add_comm,← sub_eq_neg_add]
     exact_mod_cast hn
   have inter1:‖ Λ (n+n₀)‖≤ln (↑n+↑n₀):=by
     rw[normNn vonMangoldtNn,← castAdd]
     apply vonMangoldtLeLog
   have inter2:ln (↑n+↑n₀)≤ln (↑n1):=by
     exact_mod_cast logMono posR n_add_n0_le_n1
   have inter3:ln (↑n1)≤ln (X*(1+c₂*ε)):=by
     exact logMono (by bound) arith
   exact le_imp_le_of_le_of_le inter1 inter3 inter2
 have bnd1:
   ∑ n∈Finset.range (n1-n₀),‖Λ (n+n₀)‖*‖F ((↑n+↑n₀)/X)‖
   ≤(n1-n₀)*ln (X*(1+c₂*ε)):=by
   have:(n1-n₀)*ln (X*(1+c₂*ε))=
       (∑ n∈Finset.range (n1-n₀),ln (X*(1+c₂*ε))):=by
     rw[← Nat.cast_sub]
     · nth_rewrite 1 [← Finset.card_range (n1-n₀)]
       rw[Finset.cast_card,sumCst,smul_one_mul]
       exact Eq.symm (sumCst (ln (X*(1+c₂*ε))))
     exact n1_ge_n0
   rw [this]
   apply sumLeSum
   intro n hn
   rw [← mulOne (ln (X*(1+c₂*ε)))]
   apply mulLeMul (vonBnd1 _ hn) _ (norm_nonneg _) (logNN (by bound))
   rw[normNn,← castAdd]
   · dsimp only [F]
     apply smooth1BddAbove
     bound
   rw[← castAdd]
   dsimp only [F]
   apply smooth1BddBelow
   bound
 have bnd2:
   ∑ x∈Finset.range (⌊X+1⌋₊-n₀),‖Λ (x+n₀)‖≤(⌊X+1⌋₊-n₀)*ln (X+1):=by
   have:(⌊X+1⌋₊-n₀)*ln (X+1)=
       (∑ n∈Finset.range (⌊X+1⌋₊-n₀),ln (X+1)):=by
     rw[← Nat.cast_sub]
     · nth_rewrite 1 [← Finset.card_range (⌊X+1⌋₊-n₀)]
       rw[Finset.cast_card,sumCst,smul_one_mul]
       exact Eq.symm (sumCst (ln (X+1)))
     simp only [Nat.ceil_le,n₀]
     exact Preorder.le_trans (X*(1-c₁*ε)) X (↑⌊X+1⌋₊) n0_inside_le_X
       X_le_floor_add_one
   rw[this]
   apply sumLeSum
   intro n hn
   have n_add_n0_le_X_add_one:(n:ℝ)+n₀≤X+1:=by
     rw[memRange] at hn
     rw [← add_le_add_iff_right (-↑n₀),add_assoc,← sub_eq_add_neg,sub_self,addZero,
       ← sub_eq_add_neg]
     have temp:(n:ℝ)<⌊X+1⌋₊-n₀:=by
       rw [← Nat.cast_sub,Nat.cast_lt]
       · exact hn
       simp only [Nat.ceil_le,n₀]
       exact leTrans n0_inside_le_X X_le_floor_add_one
     have:↑⌊X+1⌋₊-↑n₀≤X+1-↑n₀:=by
       apply sub_le_sub_right floor_X_add_one_le_self
     exact leLt (lt_of_le_of_lt' this temp)
   have inter1:‖ Λ (n+n₀)‖≤ln (↑n+↑n₀):=by
     rw[normNn vonMangoldtNn,← castAdd]
     apply vonMangoldtLeLog
   apply leTrans inter1
   exact_mod_cast logMono posR (n_add_n0_le_X_add_one)
 clear vonBnd1
 have inter1:ln (X*(1+c₂*ε))≤ln (3*X):=by
   apply logMono posR
   have const_le_2:1+c₂*ε≤3:=by
     have:(3:ℝ)=1+2:=ringR
     rw[this]
     apply add_le_add_right
     rw[← mulOne 2]
     exact mulLeMul arith arith posR posR
   rw[mulComm]
   exact mulLeMul const_le_2 (by rfl) posR posR
 calc
   _=‖∑ n∈Finset.range (n1-n₀),Λ (n+n₀)*F ((↑n+↑n₀)/X) -
         ∑ x∈Finset.range (⌊X+1⌋₊-n₀),Λ (x+n₀)+Λ n1*F (↑n1/X)‖:=by
     congr 1
     ring
   _≤(∑ n∈Finset.range (n1-n₀),‖Λ (n+n₀)‖*‖F ((↑n+↑n₀)/X)‖)+
       ∑ x∈Finset.range (⌊X+1⌋₊-n₀),‖Λ (x+n₀)‖+
       ‖Λ n1‖*‖F (↑n1/X)‖:=by
     apply norm_add_le_of_le
     · apply norm_sub_le_of_le
       · apply norm_sum_le_of_le
         intro b hb
         exact norm_mul_le_of_le (by rfl) (by rfl)
       apply norm_sum_le_of_le
       intro b hb
       rfl
     exact_mod_cast norm_mul_le_of_le (by rfl) (by rfl)
   _≤2*(X*ε*(3*c₁+c₂))*ln X+ln (3*X):=by
     apply addLeAdd
     · apply leTrans <| addLeAdd bnd1 bnd2
       rw [(by ring:2*(X*ε*(3*c₁+c₂))=2*(X*ε*(c₁+c₂))+4*(X*ε*c₁)),add_mul]
       apply addLeAdd
       · calc
           _≤(X*ε*(c₂+c₁))*(ln (X)+ln (3)):=by
             apply mulLeMul n1_sub_n0 _ (logNN arith) posR
             rw[← logMul posR posR]
             nth_rewrite 3 [mulComm]
             exact inter1
           _≤2*((X*ε*(c₂+c₁))*ln X):=by
             rw[two_mul,mul_add]
             bound
           _=_:=ringR
       calc
         _≤2*(X*ε*c₁)*(ln (X)+ln (3)):=by
           apply mulLeMul _ _ (logNN arith) posR
           · rw [(by ring:2*(X*ε*c₁)=(X*(1+ε*c₁))-(X*(1-ε*c₁)))]
             apply sub_le_sub
             · apply leTrans floor_X_add_one_le_self
               ring_nf
               rw[add_comm,add_le_add_iff_left]
               exact X_bound_1
             nth_rewrite 2 [mulComm]
             exact n0_gt
           rw[← logMul posR numR,mulComm]
           exact logMono posR arith
         _=2*(X*ε*c₁*ln X)+2*(X*ε*c₁*ln 3):=ringR
         _≤2*(X*ε*c₁*ln X)+2*(X*ε*c₁*ln X):=by gcongr
         _=_:=ringR
     · apply leTrans _ inter1
       rw[← mulOne (ln (X*(1+c₂*ε)))]
       apply mulLeMul _ _ (norm_nonneg _) (logNN (by bound))
       · rw[normNn vonMangoldtNn]
         exact leTrans vonMangoldtLeLog <|
           logMono (mod_cast n1_pos) n1_le
       rw[normNn <| smooth1BddBelow _ n1_pos]
       apply smooth1BddAbove _ n1_pos
   _≤2*(X*ε*(3*c₁+c₂))*(ln X+(ln X+ln 3)):=by
     rw [← logMul posR posR,mulComm X 3]
     nth_rewrite 2 [mul_add]
     apply add_le_add_right
     nth_rewrite 1 [← oneMul (ln (3*X))]
     apply mulMonoR _ (logNN arith)
     linarith
   _=4*(X*ε*(3*c₁+c₂))*ln X+
         2*(X*ε*(3*c₁+c₂))*ln 3:=ringR
   _≤4*(X*ε*(3*c₁+c₂))*ln X+
         2*(X*ε*(3*c₁+c₂))*ln X:=by gcongr
   _=_:=by
     rw [C_eq]
     ring
lemma smoothClose {η:ℝ→ℝ}
   (diffSmoothingF:ContDiff ℝ 1 η)
   (hηs:Function.support η⊆Icc (1/2) 2)
   (hηp:∀ x>0,0≤η x)
   (mass1:∫ x in Ioi 0,η x/x=1):
   ∃ C>0,∀ (X:ℝ) (_:3<X) (ε:ℝ) (_:0<ε) (_:ε<1) (_:2<X*ε),
   ‖smooth η ε X-ψ X‖≤C*ε*X*ln X:=by
 obtain ⟨c₁,c1_pos,c1_eq,hc1⟩:=zz6j hηs mass1
 obtain ⟨c₂,c2_pos,c2_eq,hc2⟩:=zz13 hηs
 have c1_lt:c₁<1:=by
   rw[c1_eq]
   exact lt_trans (logTwoLtD9) numR
 have c2_lt:c₂<2:=by
   rw[c2_eq]
   nth_rewrite 3 [← mulOne 2]
   apply mul_lt_mul'
   · rfl
   · exact lt_trans (logTwoLtD9) numR
   · exact logNN numR
   · positivity
 let C:ℝ:=6*(3*c₁+c₂)
 have C_eq:C=6*(3*c₁+c₂):=rfl
 clear_value C
 have Cpos:0<C:=by
   rw [C_eq]
   positivity
 refine ⟨C,Cpos,fun X X_ge_C ε εpos hε1↦?_⟩
 have X_gt_zero:(0:ℝ)<X:=arith
 have n_on_X_pos {n:ℕ} (npos:0<n):
     0<n/X:=by
   have:(0:ℝ)<n:=mod_cast npos
   positivity
 have smooth1BddAbove (n:ℕ) (npos:0<n):
     smoothF η ε (n/X)≤1:=
   zz85 hηp mass1 εpos (n_on_X_pos npos)
 have smooth1BddBelow (n:ℕ) (npos:0<n):
     smoothF η ε (n/X)≥0:=
   zz6p hηp (n_on_X_pos npos) εpos
 have smoothIs1 (n:ℕ) (npos:0<n) (n_le:n≤X*(1-c₁*ε)):
     smoothF η ε (↑n/X)=1:=by
   apply hc1 (ε:=ε) (n/X) εpos (n_on_X_pos npos)
   exact (div_le_iff₀' X_gt_zero).mpr n_le
 have smoothIs0 (n:ℕ) (n_le:(1+c₂*ε)≤n/X):=
   hc2 (ε:=ε) (n/X) ⟨εpos,hε1⟩ n_le
 have hε0:ε>0:=arith
 have X_pos:X>0:=arith
 have X_gt_three:3<X:=arith
 intro X_bound
 have X_bound_1:1≤X*ε*c₁:=by
   rw[c1_eq,← divLe]
   · have:1/ln 2<2:=by
       nth_rewrite 2 [← one_div_one_div 2]
       rw[one_div_lt_one_div]
       · exact ltLeLt numR (Real.log_two_gt_d9)
       · exact logPos numR
       norm_num
     exact leLt (gt_trans X_bound this)
   exact logPos numR
 have X_bound_2:1≤X*ε*c₂:=by
   rw[c2_eq,← divLe]
   · have:1/(2*ln 2)<2:=by
       nth_rewrite 3 [← one_div_one_div 2]
       · rw[one_div_lt_one_div,← oneMul (1/2)]
         · apply mul_lt_mul
           · norm_num
           · apply leLt
             exact lt_trans numR (Real.log_two_gt_d9)
           repeat norm_num
         · norm_num
           exact logPos numR
         · norm_num
     exact leLt (gt_trans X_bound this)
   norm_num
   exact logPos numR
 rw [zzc1 diffSmoothingF hηp hηs
   mass1 arith εpos hε1]
 convert zzav η c₁ c1_pos c1_lt c₂ c2_pos c2_lt hc2 C C_eq ε
   hε0 hε1 X X_pos X_gt_three X_bound_1 X_bound_2 smooth1BddAbove smooth1BddBelow
   smoothIs1 smoothIs0
def zetaDHasBound (n1 n2:ℝ) (A C:ℝ):Prop:=∀ (σ:ℝ) (t:ℝ) (_:3< |t|)
   (_:σ∈Ici (1-A/ln |t|^n1)),‖deriv zeta (σ+t*I)/zeta (σ+t*I)‖≤
   C*ln |t|^n2
def I1 (η:ℝ→ℝ) (ε X T:ℝ):ℂ:=
 (1/(2*π*I))*(I*(∫ t:ℝ in Iic (-T),
     mellinTerm η ε X ((1+(ln X)⁻¹)+t*I)))
def I2 (η:ℝ→ℝ) (ε T X σ1:ℝ):ℂ:=
 (1/(2*π*I))*((∫ σ in σ1..(1+(ln X)⁻¹),
   mellinTerm η ε X (σ-T*I)))
def I37 (η:ℝ→ℝ) (ε T X σ1:ℝ):ℂ:=
 (1/(2*π*I))*(I*(∫ t in (-T)..T,
   mellinTerm η ε X (σ1+t*I)))
def I8 (η:ℝ→ℝ) (ε T X σ1:ℝ):ℂ:=
 (1/(2*π*I))*((∫ σ in σ1..(1+(ln X)⁻¹),
   mellinTerm η ε X (σ+T*I)))
def I9 (η:ℝ→ℝ) (ε X T:ℝ):ℂ:=
 (1/(2*π*I))*(I*(∫ t:ℝ in Ici T,
     mellinTerm η ε X ((1+(ln X)⁻¹)+t*I)))
def I3 (η:ℝ→ℝ) (ε T X σ1:ℝ):ℂ:=
 (1/(2*π*I))*(I*(∫ t in (-T)..(-3),
   mellinTerm η ε X (σ1+t*I)))
def I7 (η:ℝ→ℝ) (ε T X σ1:ℝ):ℂ:=
 (1/(2*π*I))*(I*(∫ t in (3:ℝ)..T,
   mellinTerm η ε X (σ1+t*I)))
def I4 (η:ℝ→ℝ) (ε X σ1 σ2:ℝ):ℂ:=
 (1/(2*π*I))*((∫ σ in σ2..σ1,
   mellinTerm η ε X (σ-3*I)))
def I6 (η:ℝ→ℝ) (ε X σ1 σ2:ℝ):ℂ:=
 (1/(2*π*I))*((∫ σ in σ2..σ1,
   mellinTerm η ε X (σ+3*I)))
def I5 (η:ℝ→ℝ) (ε X σ2:ℝ):ℂ:=
 (1/(2*π*I))*
   (I*(∫ t in (-3)..3,mellinTerm η ε X (σ2+t*I)))
lemma zz11 {f:ℂ→ℂ} (s:ℂ) (hf:DiffAt ℂ f s):
   ContinuousAt (fun (x:ℝ)↦f (s.re+x*I)) s.im:=by
 apply ContinuousAt.comp _ (by fun_prop)
 convert hf.continuousAt
 simp
def zetaDIsHoloSmall (σ2:ℝ):Prop:=
   HoloOn (fun (s:ℂ)↦deriv zeta s/(zeta s))
   (((uIcc σ2 2)×ℂ (uIcc (-3) 3)) \ {1})
lemma zz1d {σ0:ℝ} (σ0_gt:1<σ0):
 ∀(t:ℝ),‖(-deriv zeta (σ0+t*I)/zeta (σ0+t*I))‖≤‖(deriv zeta σ0/zeta σ0)‖:=
 fun _↦zz03 _ _ _ σ0_gt <| le_refl _
lemma zz31 {σ0:ℝ} (σ0_gt:1<σ0):
   ∃ c>0,∀(t:ℝ),‖deriv zeta (σ0+t*I)/zeta (σ0+t*I)‖≤c:=by
 refine ⟨1+‖(deriv zeta σ0/zeta σ0)‖,posR,fun t↦?_⟩
 have:=zz1d σ0_gt t
 rw [neg_div,norm_neg] at this
 exact leTrans this (lt_one_add _).le
lemma zz8i {η:ℝ→ℝ} {ε:ℝ} (hε0:0<ε)
   (hε1:ε<1)
   {X:ℝ} (X_gt:3<X)
   {σ0:ℝ} (σ0_gt:1<σ0) (σ0_le_2:σ0≤2)
   (hηs:support η⊆Icc (1/2) 2)
   (hηp:∀ x>0,0≤η x)
   (mass1:∫ (x:ℝ) in Ioi 0,η x/x=1)
   (hηd:ContDiff ℝ 1 η)
   :
   Intg (fun (t:ℝ)↦
     mellinTerm η ε X (σ0+(t:ℂ)*I)) volume:=by
 obtain ⟨C,C_pos,hC⟩:=zz31 σ0_gt
 let c:ℝ:=C*X^σ0
 have:∀ t,‖(fun (t:ℝ)↦(- deriv zeta (σ0+(t:ℂ)*I))/
   zeta (σ0+(t:ℂ)*I)*
   (X:ℂ)^(σ0+(t:ℂ)*I)) t‖≤c:=by
   intro t
   simp only [Complex.norm_mul,c]
   gcongr
   · convert! hC t using 1
     simp
   · rw [Complex.norm_cpow_eq_rpow_re_of_nonneg]
     · simp
     · linarith
     · simp only [add_re,ofReal_re,mul_re,I_re,mulZero,ofReal_im,I_im,mulOne,sub_self,
         addZero,ne_eq]
       linarith
 convert (zz12 hηd hηp
   hηs mass1 hε0 hε1 σ0_gt σ0_le_2).bdd_mul
     (c:=c) ?_ (aeAll _ this) using 2
 · unfold mellinTerm
   ring
 · apply Continuous.aestronglyMeasurable
   rw [← continuousOn_univ]
   intro t _
   let s:=σ0+(t:ℂ)*I
   have hs1ne:s≠1:=by
     intro h
     have:σ0=1:=by
       have:=congr_arg Complex.re h
       simp only [add_re,ofReal_re,mul_re,I_re,mulZero,ofReal_im,I_im,mulOne,
         sub_self,addZero,one_re,s] at this
       exact this
     linarith [σ0_gt]
   apply ContinuousAt.continuousWithinAt
   apply ContinuousAt.mul
   · have diffζ:=diffAtRiemannZeta hs1ne
     apply ContinuousAt.div
     · apply ContinuousAt.neg
       have:DiffAt ℂ (fun s↦deriv zeta s) s:=
         zz34 hs1ne
       convert zz11 (s:=σ0+(t:ℂ)*I) this <;> simp
     · convert zz11 (s:=σ0+(t:ℂ)*I) diffζ <;> simp
     · apply riemannZeta_ne_zero_of_one_lt_re
       simp [σ0_gt]
   · apply ContinuousAt.comp _ (by fun_prop)
     apply continuousAt_const_cpow
     norm_cast
     linarith
lemma pull1 {η:ℝ→ℝ} {ε:ℝ} (hε0:0<ε)
   (hε1:ε<1)
   (X:ℝ) (X_gt:3<X)
   {T:ℝ} (T_pos:0<T) {σ1:ℝ}
   (σ1_pos:0<σ1) (σ1_lt_one:σ1<1)
   (holoOn:HoloOn (deriv zeta/zeta) ((Icc σ1 2)×ℂ (Icc (-T) T) \ {1}))
   (hηs:Function.support η⊆Icc (1/2) 2)
   (hηp:∀ x>0,0≤η x)
   (mass1:∫ x in Ioi 0,η x/x=1)
   (hηd:ContDiff ℝ 1 η):
   smooth η ε X=
     I1 η ε X T -
     I2 η ε T X σ1+
     I37 η ε T X σ1+
     I8 η ε T X σ1+
     I9 η ε X T
     +mellin (fun x↦(smoothF η ε x:ℂ)) 1*X:=by
 unfold smooth
 unfold VerticalIntegral'
 have X_eq_gt_one:1<1+(ln X)⁻¹:=by
   nth_rewrite 1 [← addZero 1]
   bound
 have X_eq_lt_two:(1+(ln X)⁻¹)<2:=by
   rw[← one_add_one_eq_two]
   gcongr
   exact inv_lt_one_of_one_lt₀ <| logt_gt_one X_gt.le
 have X_eq_le_two:1+(ln X)⁻¹≤2:=X_eq_lt_two.le
 rw [zz3z (a:=-T) (b:=T)]
 swap
 · exact zz8i hε0 hε1 X_gt X_eq_gt_one
     X_eq_le_two hηs hηp mass1 hηd
 · have temp:↑(1+(ln X)⁻¹)=(1:ℂ)+↑(ln X)⁻¹:=by simp
   unfold I1
   simp only [smul_eq_mul,mul_add,temp,sub_eq_add_neg,add_assoc,add_left_cancel_iff]
   unfold I9
   nth_rewrite 6 [add_comm]
   simp only [← add_assoc]
   rw [add_right_cancel_iff,
       ← add_right_inj (1/(2*↑π*I)*
         -vInt (mellinTerm η ε X) (1+(ln X)⁻¹) (-T) T),
       ← mul_add,← sub_eq_neg_add,sub_self,mulZero]
   unfold vInt I2 I37 I8
   simp only [smul_eq_mul,temp,← add_assoc,← mul_neg,← mul_add]
   let fTempRR:ℝ→ℝ→ℂ:=fun x↦fun y↦
     mellinTerm η ε X ((x:ℝ)+(y:ℝ)*I)
   let fTempC:ℂ→ℂ:=fun z↦fTempRR z.re z.im
   have:∫ (y:ℝ) in -T..T,
       mellinTerm η ε X (1+↑(ln X)⁻¹+↑y*I)=
       ∫ (y:ℝ) in -T..T,fTempRR (1+(ln X)⁻¹) y:=by
       unfold fTempRR
       simp only [temp]
   rw[this]
   have:∫ (σ0:ℝ) in σ1..1+(ln X)⁻¹,
       mellinTerm η ε X (↑σ0-↑T*I)=
       ∫ (x:ℝ) in σ1..1+(ln X)⁻¹,fTempRR x (-T):=by
       unfold fTempRR
       simp only [ofReal_neg,negMul,sub_eq_add_neg]
   rw[this]
   have:∫ (t:ℝ) in -T..T,
       mellinTerm η ε X (↑σ1+↑t*I)=
       ∫ (y:ℝ) in -T..T,fTempRR σ1 y:=rfl
   rw[this]
   have:∫ (σ0:ℝ) in σ1..1+(ln X)⁻¹,
       mellinTerm η ε X (↑σ0+↑T*I)=
       ∫ (x:ℝ) in σ1..1+(ln X)⁻¹,fTempRR x T:=rfl
   rw[this]
   have:(((I*-∫ (y:ℝ) in -T..T,fTempRR (1+(ln X)⁻¹) y)+
       -∫ (x:ℝ) in σ1..1+(ln X)⁻¹,fTempRR x (-T))+
       I*∫ (y:ℝ) in -T..T,fTempRR σ1 y)+
       ∫ (x:ℝ) in σ1..1+(ln X)⁻¹,fTempRR x T=
       -(2*↑π*I)*rectInt' fTempC (σ1-T*I) (1+↑(ln X)⁻¹+T*I):=by
       unfold rectInt' rectInt hInt vInt fTempC
       simp only [mul_neg,oneDiv,mul_inv_rev,inv_I,negMul,sub_im,ofReal_im,mul_im,
         ofReal_re,I_im,mulOne,I_re,mulZero,addZero,zero_sub,ofReal_neg,add_re,
         neg_re,mul_re,sub_self,neg_zero,add_im,neg_im,zero_add,sub_re,sub_zero,
         ofReal_inv,one_re,inv_re,normSq_ofReal,div_self_mul_self',one_im,inv_im,
         zero_div,ofReal_add,ofReal_one,smul_eq_mul,neg_neg]
       ring_nf
       simp only [I_sq,negMul,oneMul,ne_eq,ofReal_eq_zero,pi_ne_zero,not_false_eq_true,
         mul_inv_cancel_right₀,sub_neg_eq_add,I_pow_three]
       ring_nf
   rw[this]
   field_simp
   rw[mulComm,eq_comm,neg_add_eq_zero]
   have pInRectangleInterior:
       (Rectangle (σ1-↑T*I) (1+(ln X)⁻¹+T*I)∈nhds 1):=by
     refine rect_mem_nhds_iff.mpr ?_
     refine mem_reProdIm.mpr ?_
     simp only [sub_re,ofReal_re,mul_re,I_re,mulZero,ofReal_im,I_im,mulOne,sub_self,
       sub_zero,ofReal_inv,add_re,one_re,inv_re,normSq_ofReal,div_self_mul_self',addZero,
       sub_im,mul_im,zero_sub,add_im,one_im,inv_im,neg_zero,zero_div,zero_add]
     constructor
     · unfold uIoo
       rw [minEqL arith,maxEqR arith]
       exact mem_Ioo.mpr ⟨σ1_lt_one,arith⟩
     · unfold uIoo
       rw [minEqL arith,maxEqR arith]
       exact mem_Ioo.mpr ⟨arith,arith⟩
   apply ResidueTheoremOnRectangleWithSimplePole'
   · simp;linarith
   · simp;linarith
   · simp only [oneDiv]
     exact pInRectangleInterior
   · apply DifferentiableOn.mul
     · apply DifferentiableOn.mul
       · simp only [re_add_im]
         have:(fun z↦-deriv zeta z/zeta z)=-(deriv zeta/zeta):=by ext;simp;ring
         rw [this]
         apply DifferentiableOn.neg
         apply holoOn.mono
         apply Set.sdiff_subset_sdiff_left
         apply reProdIm_subset_iff'.mpr
         left
         simp only [sub_re,ofReal_re,mul_re,I_re,mulZero,ofReal_im,I_im,mulOne,sub_self,
           sub_zero,oneDiv,ofReal_inv,add_re,one_re,inv_re,normSq_ofReal,
           div_self_mul_self',addZero,sub_im,mul_im,zero_sub,add_im,one_im,inv_im,
           neg_zero,zero_div,zero_add]
         constructor <;> apply uIcc_subset_Icc <;> constructor <;> linarith
       · intro s hs
         apply diffWithin
         simp only [re_add_im]
         apply zz02 hηd hηs ⟨hε0,hε1⟩
           hηp mass1
         have:=mem_reProdIm.mp hs.1 |>.1
         simp only [sub_re,ofReal_re,mul_re,I_re,mulZero,ofReal_im,I_im,mulOne,sub_self,
           sub_zero,oneDiv,ofReal_inv,add_re,one_re,inv_re,normSq_ofReal,
           div_self_mul_self',addZero] at this
         rw [uIccLe arith] at this
         linarith [this.1]
     · intro s hs
       apply diffWithin
       simp only [re_add_im]
       apply cstCpow (by fun_prop)
       left
       norm_cast
       linarith
   · let U:Set ℂ:=Rectangle (σ1-↑T*I) (1+(ln X)⁻¹+T*I)
     let f:ℂ→ℂ:=fun z↦-deriv zeta z/zeta z
     let g:ℂ→ℂ:=fun z↦mellin (fun x↦↑(smoothF η ε x)) z*↑X^z
     unfold fTempC fTempRR mellinTerm
     simp only [re_add_im]
     have g_holc:HoloOn g U:=by
       intro u uInU
       apply diffWithin
       simp only [g]
       apply DifferentiableAt.mul
       · apply zz02 hηd hηs ⟨hε0,hε1⟩
           hηp mass1
         simp only [ofReal_inv,U] at uInU
         unfold Rectangle at uInU
         rw[Complex.mem_reProdIm] at uInU
         have:=uInU.1
         simp only [sub_re,ofReal_re,mul_re,I_re,mulZero,ofReal_im,I_im,mulOne,sub_self,
           sub_zero,add_re,one_re,inv_re,normSq_ofReal,div_self_mul_self',addZero] at this
         rw [uIccLe arith] at this
         linarith [this.1]
       · unfold HPow.hPow instHPow
         apply cstCpow diffAtFunId
         left
         norm_cast
         linarith
     have f_near_p:(f-fun (z:ℂ)=> 1*(z-1)⁻¹)=O[nhdsWithin 1 {1}ᶜ] (1:ℂ→ℂ):=by
       simp only [oneMul,f]
       exact zetaLogDerivResidueBigO
     convert ResidueMult g_holc pInRectangleInterior f_near_p using 1
     ext
     simp [f,g]
     ring
lemma zz4l (r:ℝ) (a b:ℝ) (h1:r∈Set.Icc (min a b) (max a b)) (h2:a<b):
   a≤r∧r≤b:=by
 have min_eq:min a b=a:=minEqL (leLt h2)
 have max_eq:max a b=b:=maxEqR (leLt h2)
 rw [min_eq,max_eq] at h1
 rw [← @mem_Icc]
 exact h1
lemma zz1u {s a b e σ:ℝ} {f:ℂ→ℂ}
   (hf:IntegrableOn (fun t:ℝ↦f (σ+t*I)) (Icc s e))
   (hab:s<a∧a<b∧b<e):
   vInt f σ s e=
   vInt f σ s a+
   vInt f σ a b+
   vInt f σ b e:=by
 dsimp [vInt]
 rw [← intervalIntegrable_iff_integrableOn_Icc_of_le arith] at hf
 rw [← intAddAdjacentIntervals (b:=a),
   ← intAddAdjacentIntervals (a:=a) (b:=b)]
 · ring
 all_goals
   apply IntervalIntegrable.mono_set hf
   apply uIcc_subset_uIcc <;> apply mem_uIcc_of_le <;> linarith
lemma verticalIntegral_split_three_finite' {s a b e σ:ℝ} {f:ℂ→ℂ}
   (hf:IntegrableOn (fun t:ℝ↦f (σ+t*I)) (Icc s e))
   (hab:s<a∧a<b∧b<e):
   (1:ℂ)/(2*π*I)*(vInt f σ s e)=
   (1:ℂ)/(2*π*I)*(vInt f σ s a)+
   (1:ℂ)/(2*π*I)*(vInt f σ a b)+
   (1:ℂ)/(2*π*I)*(vInt f σ b e):=by
 have:(1:ℂ)/(2*π*I)*(vInt f σ s a)+
     (1:ℂ)/(2*π*I)*(vInt f σ a b)+
     (1:ℂ)/(2*π*I)*(vInt f σ b e)=
       (1:ℂ)/(2*π*I)*((vInt f σ s a)+
   (vInt f σ a b)+
   (vInt f σ b e)):=ringR
 rw [this]
 clear this
 rw [← zz1u hf hab]
lemma pull2_aux1 {T σ1:ℝ} (σ₁lt:σ1<1)
 (holoOn:HoloOn (deriv zeta/zeta) (Icc σ1 2×ℂ Icc (-T) T \ {1})):
 ContOn (fun (t:ℝ)↦-deriv zeta (σ1+t*I)/zeta (σ1+t*I)) (Icc (-T) T):=by
 rw [show (fun (t:ℝ)↦-deriv zeta (↑σ1+↑t*I)/zeta (↑σ1+↑t*I))=
     -(deriv zeta/zeta) ∘ (fun (t:ℝ)↦↑σ1+↑t*I) by ext;simp;ring_nf]
 apply ContinuousOn.neg
 apply holoOn.continuousOn.comp (by fun_prop)
 intro t ht
 simp only [Set.mem_sdiff,memSingIff]
 constructor
 · apply mem_reProdIm.mpr
   simp only [add_re,ofReal_re,mul_re,I_re,mulZero,ofReal_im,I_im,mulOne,sub_self,
     addZero,add_im,mul_im,zero_add,left_mem_Icc,ht,and_true]
   linarith
 · intro h
   replace h:=congr_arg re h
   simp at h
   linarith
lemma pull2 {η:ℝ→ℝ} {ε:ℝ} (hε0:0<ε) (hε1:ε<1)
   (X:ℝ) (_:3<X)
   {T:ℝ} (T_pos:3<T) {σ1 σ2:ℝ}
   (σ2_pos:0<σ2) (σ1_lt_one:σ1<1)
   (σ2_lt_σ1:σ2<σ1)
   (holoOn:HoloOn (deriv zeta/zeta) ((Icc σ1 2)×ℂ (Icc (-T) T) \ {1}))
   (holoOn2:HoloOn (mellinTerm η ε X)
     (Icc σ2 2×ℂ Icc (-3) 3 \ {1}))
   (hηs:Function.support η⊆Icc (1/2) 2)
   (hηp:∀ x>0,0≤η x)
   (mass1:∫ x in Ioi 0,η x/x=1)
   (diff_SmoothingF:ContDiff ℝ 1 η):
   I37 η ε T X σ1=
     I3 η ε T X σ1 -
     I4 η ε X σ1 σ2+
     I5 η ε X σ2+
     I6 η ε X σ1 σ2+
     I7 η ε T X σ1:=by
 let z:ℂ:=σ2-3*I
 let w:ℂ:=σ1+3*I
 have σ1_pos:0<σ1:=arith
 have sub:z.Rectangle w⊆Icc σ2 2×ℂ Icc (-3) 3 \ {1}:=by
   intro x hx
   obtain ⟨h1,h2⟩:=zz4l x.re z.re w.re hx.1 (by simpa [z,w] using σ2_lt_σ1)
   obtain ⟨h3,h4⟩:=zz4l x.im z.im w.im hx.2 (by norm_num [z,w])
   simp [z,w] at h1 h2 h3 h4
   exact ⟨⟨⟨h1,arith⟩,h3,h4⟩,fun h↦by rw [memSingIff.1 h] at h2;simp at h2;linarith⟩
 have zero_over_box:=HoloOn.vanishesOnRectangle holoOn2 sub
 have splitting:I37 η ε T X σ1=
   I3 η ε T X σ1+I5 η ε X σ1+I7 η ε T X σ1:=by
   unfold I37 I3 I5 I7
   apply verticalIntegral_split_three_finite'
   · apply ContinuousOn.integrableOn_Icc
     unfold mellinTerm
     apply ContinuousOn.mul
     · apply ContinuousOn.mul
       · apply pull2_aux1 σ1_lt_one holoOn
       · apply contOnForallContAt
         intro t t_mem
         have:=zz02 diff_SmoothingF hηs ⟨hε0,hε1⟩
           hηp mass1 (s:=↑σ1+↑t*I) (by simpa)
         simpa using zz11 _ this
     · apply contOnForallContAt
       intro t t_mem
       apply ContinuousAt.comp
       · refine continuousAt_const_cpow' ?_
         intro h
         have:σ1=0:=by
           have h_real:(↑σ1+↑t*I).re=(0:ℂ).re:=by
             rw [h]
           simp only [add_re,ofReal_re,mul_re,I_re,mulZero,ofReal_im,I_im,mulOne,
             sub_self,addZero,zero_re] at h_real
           exact h_real
         linarith
       ·
         apply ContinuousAt.add
         · exact contAtCst
         · apply ContinuousAt.mul
           · apply contOfR.continuousAt
           · exact contAtCst
   · refine ⟨arith,arith,arith⟩
 calc I37 η ε T X σ1=
       I37 η ε T X σ1-(1/(2*π*I))*(0:ℂ):=by simp
   _=I37 η ε T X σ1-(1/(2*π*I))*
       (rectInt (mellinTerm η ε X) z w):=by rw [← zero_over_box]
   _=I37 η ε T X σ1-(1/(2*π*I))*
       (hInt (mellinTerm η ε X) z.re w.re z.im
       - hInt (mellinTerm η ε X) z.re w.re w.im
       +vInt (mellinTerm η ε X) w.re z.im w.im
       - vInt (mellinTerm η ε X) z.re z.im w.im):=by
     simp [rectInt]
   _=I37 η ε T X σ1 -
       ((1/(2*π*I))*hInt (mellinTerm η ε X) z.re w.re z.im
       - (1/(2*π*I))*hInt (mellinTerm η ε X) z.re w.re w.im
       +(1/(2*π*I))*vInt (mellinTerm η ε X) w.re z.im w.im
       - (1/(2*π*I))*
           vInt (mellinTerm η ε X) z.re z.im w.im):=ringR
   _=I37 η ε T X σ1-(I4 η ε X σ1 σ2
   - (1/(2*π*I))*hInt (mellinTerm η ε X) z.re w.re w.im
   +(1/(2*π*I))*vInt (mellinTerm η ε X) w.re z.im w.im
   - (1/(2*π*I))*vInt (mellinTerm η ε X) z.re z.im w.im):=by
     simp only [oneDiv,mul_inv_rev,inv_I,negMul,hInt,sub_im,ofReal_im,mul_im,
       re_ofNat,I_im,mulOne,im_ofNat,I_re,mulZero,addZero,zero_sub,ofReal_neg,
       ofReal_ofNat,sub_re,ofReal_re,mul_re,sub_self,sub_zero,add_re,add_im,zero_add,
       sub_neg_eq_add,I4,sub_right_inj,add_left_inj,neg_inj,mul_eq_mul_left_iff,mul_eq_zero,
       I_ne_zero,inv_eq_zero,ofReal_eq_zero,OfNat.ofNat_ne_zero,or_false,false_or,z,w]
     left
     rfl
   _=I37 η ε T X σ1-(I4 η ε X σ1 σ2
   - I6 η ε X σ1 σ2
   +(1/(2*π*I))*vInt (mellinTerm η ε X) w.re z.im w.im
   - (1/(2*π*I))*vInt (mellinTerm η ε X) z.re z.im w.im):=by
     simp only [oneDiv,mul_inv_rev,inv_I,negMul,hInt,add_im,ofReal_im,mul_im,
       re_ofNat,I_im,mulOne,im_ofNat,I_re,mulZero,addZero,zero_add,ofReal_ofNat,sub_re,
       ofReal_re,mul_re,sub_self,sub_zero,add_re,sub_neg_eq_add,sub_im,zero_sub,I6,w,z]
   _=I37 η ε T X σ1-(I4 η ε X σ1 σ2
   - I6 η ε X σ1 σ2
   +I5 η ε X σ1
   - (1/(2*π*I))*vInt (mellinTerm η ε X) z.re z.im w.im):=by
     simp only [oneDiv,mul_inv_rev,inv_I,negMul,vInt,add_re,ofReal_re,mul_re,
       re_ofNat,I_re,mulZero,im_ofNat,I_im,mulOne,sub_self,addZero,sub_im,ofReal_im,
       mul_im,zero_sub,add_im,zero_add,smul_eq_mul,sub_re,sub_zero,sub_neg_eq_add,I5,
       w,z]
   _=I37 η ε T X σ1-(I4 η ε X σ1 σ2
   - I6 η ε X σ1 σ2
   +I5 η ε X σ1
   - I5 η ε X σ2):=by
     simp only [I5,oneDiv,mul_inv_rev,inv_I,negMul,vInt,sub_re,ofReal_re,mul_re,
       re_ofNat,I_re,mulZero,im_ofNat,I_im,mulOne,sub_self,sub_zero,sub_im,ofReal_im,
       mul_im,addZero,zero_sub,add_im,zero_add,smul_eq_mul,sub_neg_eq_add,z,w]
   _=I3 η ε T X σ1
   +I5 η ε X σ1
   +I7 η ε T X σ1
   - (I4 η ε X σ1 σ2
   - I6 η ε X σ1 σ2
   +I5 η ε X σ1
   - I5 η ε X σ2):=by
     rw [splitting]
   _=I3 η ε T X σ1
   - I4 η ε X σ1 σ2
   +I5 η ε X σ2
   +I6 η ε X σ1 σ2
   +I7 η ε T X σ1:=by
     ring
lemma zz8p (x:ℝ) (hx:x≠0):
 Intg (fun (t:ℝ)↦(‖x+t*I‖^2)⁻¹):=by
 have h1:∀ t:ℝ,‖x+t*I‖^2=x^2+t^2:=by
   intro t
   rw [← normSq_eq_norm_sq,normSq_add_mul_I]
 simp_rw [h1]
 apply integrable_comp_mul_left_iff _ hx |>.mp
 have:(fun t↦(x^2+(x*t)^2) ⁻¹)=(fun t↦(1/x^2)*(1+t^2) ⁻¹):=by
   ext
   field_simp
 rw [this]
 apply integrable_inv_one_add_sq.const_mul
lemma zz8v (x:ℝ) (T:ℝ) (T_large:3<T):
   ∫ (t:ℝ) in Iic (-T),(‖x+t*I‖^2)⁻¹≤T⁻¹:=by
 have h2:∫ t in Iic (-T),(t^2)⁻¹=T⁻¹:=by
   rw [← integral_comp_neg_Ioi]
   conv=> lhs;arg 2;ext x;rw [show ((-x)^2)⁻¹=x^(-2:ℝ) by simp [zpow_ofNat]]
   rw [integral_Ioi_rpow_of_lt numR arith]
   ring_nf
   rw [rpow_neg_one]
 refine (integral_mono_of_nonneg (aeAll _ fun _↦by positivity)
   (Integrable.of_integral_ne_zero (by rw [h2];positivity))
   (ae_restrict_of_forall_mem measurableSet_Iic fun t ht↦?_)).trans h2.le
 rw [sqNorm,Complex.normSq_add_mul_I]
 exact inv_anti₀ (by nlinarith [mem_Iic.1 ht]) (le_add_of_nonneg_left (sqNN x))
lemma IBound_aux1 (X0:ℝ) (X₀pos:X0>0) {k:ℝ} (k_pos:0<k):∃ C≥1,∀ X≥X0,ln X^k≤C*X:=by
 have ⟨M,hM⟩:=evTop.mp (isLittleO_log_rpow_rpow_atTop k zero_lt_one).eventuallyLE
 let f:=fun X↦ln X^k/X
 set I:=Icc X0 M with defI
 have:0∉I:=notMem_Icc_of_lt X₀pos
 have f_cont:ContOn f (Icc X0 M):=by
   unfold f
   refine ContinuousOn.div₀ (rp (continuousOn_log.mono ?_) contOnConst (fun _ _↦Or.inr k_pos)) (continuousOn_id' _) (fun x hx h↦?_)
   · simp only [subset_compl_singleton_iff,← defI,this,not_false_eq_true]
   · rw [← defI,h] at hx
     exact this hx
 have ⟨C1,hC1⟩:=isCompact_Icc.exists_bound_of_continuousOn f_cont
 use max C1 1,leMaxR C1 1
 intro X hX
 have Xpos:X>0:=ltLtLe X₀pos hX
 by_cases hXM:X≤M
 · rw[← divLe Xpos]
   calc
     f X≤‖f X‖:=le_norm_self _
     _≤C1:=hC1 X ⟨hX,hXM⟩
     _≤ max C1 1:=leMaxL C1 1
 · calc
     ln X^k≤‖ln X^k‖:=le_norm_self _
     _≤‖X^1‖:=mod_cast hM X (by linarith[hXM])
     _=1*X:=by
       rw[pow_one,oneMul]
       apply normNn
       exact Xpos.le
     _≤ max C1 1*X:=by
       rw[mul_le_mul_iff_left₀ Xpos]
       exact leMaxR C1 1
def I1BoundGenProp (η:ℝ→ℝ):Prop:=∃ C>0,∀(ε:ℝ) (_:0<ε)
   (_:ε<1)
   (X:ℝ) (_:3<X)
   {T:ℝ} (_:3<T),
   ‖I1 η ε X T‖≤C*X*ln X/(ε*T)
lemma I1Bound
   {η:ℝ→ℝ}
   (hηs:Function.support η⊆Icc (1/2) 2) (hηd:ContDiff ℝ 1 η)
   (hηp:∀ x>0,0≤η x)
   (mass1:∫ x in Ioi 0,η x/x=1):
   I1BoundGenProp η:=by
 obtain ⟨M,Mpos,hM⟩:=mellin1b hηd hηs
 obtain ⟨K,K0,hK⟩:=zz7p
 refine ⟨(K+1)*M*rexp 1,posR,fun ε hε hε1 X hX T hT↦?_⟩
 have hX0:0<X:=arith
 have hl:1<ln X:=logt_gt_one hX.le
 have hl0:0<ln X:=arith
 set σ:ℝ:=1+(ln X)⁻¹ with hσ
 have hσ1:1<σ:=by linarith [inv_pos.2 hl0]
 have hσ2:σ≤2:=by linarith [inv_lt_one_of_one_lt₀ hl]
 have hb:∀ t:ℝ,‖mellinTerm η ε X (σ+t*I)‖≤
     (K+1)*M*rexp 1*X*ln X/ε*(‖(σ:ℂ)+t*I‖^2)⁻¹:=by
   intro t
   have hz:=hK σ t hσ1
   rw [show (σ-1)⁻¹=ln X by simp [hσ]] at hz
   have hm:=hM σ arith (σ+t*I) (by simp) (by simp;linarith) ε hε hε1
   have hx:‖(X:ℂ)^((σ:ℂ)+t*I)‖=rexp 1*X:=by
     rw [normCpowEqRpRePos hX0,show ((σ:ℂ)+t*I).re=σ by simp,hσ,
       Real.rpow_one_add' hX0.le posR,Real.rpow_inv_log hX0 (neGt arith),mulComm]
   simp only [mellinTerm,norm_mul,norm_div,norm_neg,hx] at hz ⊢
   calc _≤((K+1)*ln X)*(M*(ε*‖(σ:ℂ)+t*I‖^2)⁻¹)*(rexp 1*X):=by
         gcongr
         nlinarith [mulNN K0 (by linarith:(0:ℝ)≤Real.log X-1)]
     _=_:=ringR
 have hint:=(zz8i hε hε1 hX hσ1 hσ2 hηs
   hηp mass1 hηd).restrict (s:=Iic (-T))
 have hpk:=((zz8p σ (by linarith:(0:ℝ)<σ).ne').const_mul
   ((K+1)*M*rexp 1*X*ln X/ε)).restrict (s:=Iic (-T))
 have key:‖∫ t in Iic (-T),mellinTerm η ε X (σ+t*I)‖≤
     (K+1)*M*rexp 1*X*ln X/ε*T⁻¹:=
   (norm_integral_le_integral_norm _).trans <| (integral_mono hint.norm hpk hb).trans <| by
     rw [integral_const_mul];exact mulMonoL (zz8v σ T hT) posR
 unfold I1
 rw [show (1+((ln X)⁻¹:ℝ):ℂ)=(σ:ℂ) by simp [hσ],norm_mul,norm_mul,norm_I,oneMul]
 calc _≤1*((K+1)*M*rexp 1*X*ln X/ε*T⁻¹):=by
       gcongr
       simp only [oneDiv,norm_inv,norm_mul,normOfN,normReal,normEqAbs,
         absPos pi_pos,norm_I,mulOne]
       exact inv_le_one_of_one_le₀ (by nlinarith [pi_gt_three])
   _=_:=ringR
lemma I9I1 {η:ℝ→ℝ} {ε X T:ℝ} (Xpos:0<X):
   I9 η ε X T=conj (I1 η ε X T):=by
 unfold I9 I1
 simp only [map_mul,map_div₀,conj_I,conjOfR,conj_ofNat,map_one]
 rw [negMul,mul_neg,← negMul]
 congr
 · ring
 · rw [← integral_conj,← integral_comp_neg_Ioi,integral_Ici_eq_integral_Ioi]
   apply setIntCongr <| measIoi
   intro t ht
   simp only
   rw[← zz05 Xpos]
   simp
def I9BoundGenProp (η:ℝ→ℝ):Prop:=∃ C>0,∀{ε:ℝ} (_:0<ε)
   (_:ε<1)
   (X:ℝ) (_:3<X)
   {T:ℝ} (_:3<T),
   ‖I9 η ε X T‖≤C*X*ln X/(ε*T)
lemma I9Bound
   {η:ℝ→ℝ}
   (hηs:Function.support η⊆Icc (1/2) 2) (hηd:ContDiff ℝ 1 η)
   (hηp:∀ x>0,0≤η x)
   (mass1:∫ x in Ioi 0,η x/x=1):
   I9BoundGenProp η:=by
 obtain ⟨C,Cpos,bound⟩:=I1Bound hηs hηd hηp mass1
 refine ⟨C,Cpos,?_⟩
 intro ε εpos hε1 X X_gt T T_gt
 specialize bound ε εpos hε1 X X_gt T_gt
 rwa [I9I1 arith,norm_conj]
def I2BoundGenProp (n:ℝ) (η:ℝ→ℝ) (A:ℝ):Prop:=∃ (C:ℝ) (_:0<C),
   ∀(X:ℝ) (_:3<X) {ε:ℝ} (_:0<ε)
   (_:ε<1) {T:ℝ} (_:3<T),
   let σ1:ℝ:=1-A/(ln T)^n
   ‖I2 η ε T X σ1‖≤C*X/(ε*T)
lemma I2GenBound {η:ℝ→ℝ}
   (hηs:Function.support η⊆Icc (1/2) 2)
   (hηd:ContDiff ℝ 1 η)
   {n1 n2:ℝ} (n1_pos:0<n1) (n2_pos:0<n2) {A C2:ℝ} (has_bound:zetaDHasBound n1 n2 A C2) (C₂pos:0<C2) (A_in:A∈Ioc 0 (1/2)):
   I2BoundGenProp n1 η A:=by
 obtain ⟨C1,C₁pos,Mbd⟩:=mellin1b hηd hηs
 obtain ⟨C3,C3_gt,hC3⟩:=IBound_aux1 3 numR n2_pos
 refine ⟨C1*C2*C3*rexp 1,posR,fun X hX ε hε hε1 T hT↦?_⟩
 dsimp only
 have hX0:0<X:=arith
 have hT0:0<T:=arith
 have hl:1<ln X:=logt_gt_one hX.le
 have hL:1<ln T^n1:=Real.one_lt_rpow (logt_gt_one hT.le) n1_pos
 have ha:A/ln T^n1<1/2:=(div_lt_iff₀ arith).2 (by nlinarith [A_in.2])
 have ha0:0<A/ln T^n1:=div_pos A_in.1 arith
 have hi:(ln X)⁻¹<1:=inv_lt_one_of_one_lt₀ hl
 have hi0:0<(ln X)⁻¹:=inv_pos.2 arith
 have hb:∀ σ∈uIoc (1-A/ln T^n1) (1+(ln X)⁻¹),
     ‖mellinTerm η ε X (σ-T*I)‖≤
     C1*C2*C3*rexp 1*X/(ε*T):=by
   intro σ hσ
   rw [uIoc_of_le arith] at hσ
   have hz:=has_bound σ (-T) (by rw [abs_neg,absPos hT0];exact hT)
     (by rw [mem_Ici,abs_neg,absPos hT0];linarith [hσ.1])
   rw [abs_neg,absPos hT0,show (σ:ℂ)+((-T:ℝ):ℂ)*I=σ-T*I by push_cast;ring] at hz
   replace hz:=hz.trans (mulMonoL (hC3 T hT.le) C₂pos.le)
   have hm:=Mbd (1-A/ln T^n1) arith (σ-T*I) (by simp;linarith [hσ.1])
     (by simp;linarith [hσ.2]) ε hε hε1
   have hs:T^2≤‖(σ:ℂ)-T*I‖^2:=by
     rw [sqNorm,show (σ:ℂ)-T*I=σ+(-T:ℝ)*I by push_cast;ring,
       Complex.normSq_add_mul_I];nlinarith
   have hx:‖(X:ℂ)^((σ:ℂ)-T*I)‖≤rexp 1*X:=by
     rw [normCpowEqRpRePos hX0]
     calc _≤X^(1+(ln X)⁻¹):=
           rpowExpLe arith (by simp;linarith [hσ.2])
       _=_:=by rw [Real.rpow_one_add' hX0.le posR,
           Real.rpow_inv_log hX0 (neGt arith),mulComm]
   simp only [mellinTerm,norm_mul,norm_div,norm_neg] at hz ⊢
   calc _≤C2*(C3*T)*(C1*(ε*T^2)⁻¹)*(rexp 1*X):=by
         gcongr
         exact hm.trans (by gcongr)
     _=_:=by field_simp
 have h6:‖1/(2*π*I)‖*|1+(ln X)⁻¹-(1-A/ln T^n1)|≤1:=by
   simp only [oneDiv,norm_inv,norm_mul,normOfN,normReal,normEqAbs,
     absPos pi_pos,norm_I,mulOne]
   rw [absPos arith,inv_mul_le_iff₀ posR]
   linarith [pi_gt_three]
 have hI:=normIntLeNormLeCst hb
 unfold I2
 rw [norm_mul]
 calc _≤‖1/(2*π*I)‖*(C1*C2*C3*rexp 1*X/(ε*T)*
         |1+(ln X)⁻¹-(1-A/ln T^n1)|):=by gcongr
   _=‖1/(2*π*I)‖*|1+(ln X)⁻¹-(1-A/ln T^n1)| *
         (C1*C2*C3*rexp 1*X/(ε*T)):=ringR
   _≤_:=mul_le_of_le_one_left posR h6
lemma I8I2 {η:ℝ→ℝ}
   {X ε T σ1:ℝ} (T_gt:3<T):
   I8 η ε X T σ1=-conj (I2 η ε X T σ1):=by
 unfold I2 I8
 rw[map_mul,← negMul]
 congr
 · simp[conj_ofNat]
 · rw[← zz1k]
   apply intCongr
   intro σ hσ
   simp only []
   rw[← zz05]
   · simp only [map_sub,conjOfR,map_mul,conj_I,mul_neg,sub_neg_eq_add]
   · exact lt_trans numR T_gt
def I8BoundGenProp (n:ℝ) (η:ℝ→ℝ) (A:ℝ):Prop:=∃ (C:ℝ) (_:0<C),
   ∀(X:ℝ) (_:3<X) {ε:ℝ} (_:0<ε)
   (_:ε<1)
   {T:ℝ} (_:3<T),
   let σ1:ℝ:=1-A/(ln T)^n
   ‖I8 η ε T X σ1‖≤C*X/(ε*T)
lemma I8GenBound {η:ℝ→ℝ}
   (hηs:Function.support η⊆Icc (1/2) 2)
   (hηd:ContDiff ℝ 1 η)
   {n1 n2:ℝ} (n1_pos:0<n1) (n2_pos:0<n2) {A C2:ℝ} (has_bound:zetaDHasBound n1 n2 A C2) (C2_pos:0<C2) (A_in:A∈Ioc 0 (1/2)):
   I8BoundGenProp n1 η A:=by
 obtain ⟨C,hC,i2Bound⟩:=I2GenBound hηs hηd n1_pos n2_pos has_bound C2_pos A_in
 use C,hC
 intro X hX ε hε0 hε1 T hT σ1
 let i2Bound:=i2Bound X hX hε0 hε1 hT
 rw[I8I2 hX,norm_neg,norm_conj]
 exact i2Bound
lemma Real.log_le_const_mul_rpow {c x:ℝ} (hc:0<c) (hx:0<x):
   ln x≤c*x^(1/c):=by
 have h:=logSubOne (rpowPos hx (1/c));rw [Real.log_rpow hx] at h
 have h':=mulMonoL h hc.le;field_simp at h'
 nlinarith [rpowPos hx (1/c)]
lemma zz2a:
 ∀ n:ℝ,(n_pos:0<n)→
   ∃ C:ℝ,0<C∧∀ T>3,∫ x in Ioo 3 T,(ln x)^n/x^2<C:=by
 intro n n_pos
 set c:ℝ:=2*n with cDef
 have cpos:0<c:=arith
 set g:ℝ→ℝ:=fun x=> c^n*x^(-(3/2):ℝ) with gDef
 have g_nn:∀ x∈Ioi (3:ℝ),0≤g x:=by
   intro x hx;simp only [mem_Ioi] at hx
   exact mulNN (rpowNN arith _) (rpowNN arith _)
 have gInt_nonneg:0≤∫ x in Ioi (3:ℝ),g x:=setIntegral_nonneg measIoi g_nn
 have g_integrable:IntegrableOn g (Ioi 3):=
   Integrable.const_mul (integrableOn_Ioi_rpow_of_lt arith arith) _
 have g_mono:∀ x∈Ioi (3:ℝ),ln x^n/x^2≤g x:=by
   intro x hx;simp only [mem_Ioi] at hx
   have xpos:0<x:=arith
   have logxPos:0<ln x:=by
     rw [Real.log_pos_iff xpos.le]
     linarith
   have logBnd:=rpLeRp logxPos.le (Real.log_le_const_mul_rpow cpos xpos) n_pos.le
   rw [mulRp cpos.le (rpowNN xpos.le _),← rpMul xpos.le,cDef] at logBnd
   field_simp at logBnd
   have:-((3:ℝ)/2)=(1/2)-2:=numR
   simp only [cDef,gDef,this,Real.rpow_sub xpos,← mul_div_assoc,rpow_ofNat]
   exact (div_le_div_iff_of_pos_right (sq_pos_iff.mpr (neGt xpos))).mpr logBnd
 refine ⟨1+(∫ x in Ioi (3:ℝ),g x),arith,fun T _=> ?_⟩
 calc
   _≤∫ (x:ℝ) in Ioo 3 T,g x:=by
     refine setIntegral_mono_on (monoSet (ContinuousOn.integrableOn_Icc
       (ContinuousOn.div (ContinuousOn.rpow_const (ContinuousOn.log (continuousOn_id' _)
       (fun x hx↦?_)) ?_) (ContinuousOn.fun_pow (continuousOn_id' _) _)
       (fun x hx↦pow_ne_zero _ ?_))) Ioo_subset_Icc_self)
       (monoSet g_integrable Ioo_subset_Ioi_self) measurableSet_Ioo
       (fun x hx↦g_mono x hx.1)
     · linarith [hx.1]
     · simp only [mem_Icc,ne_eq,log_eq_zero,not_or,n_pos.le,or_true,implies_true]
     · linarith [hx.1]
   _≤∫ (x:ℝ) in Ioi 3,g x:=by
     refine setIntegral_mono_set g_integrable ?_ (LE.le.eventuallyLE Ioo_subset_Ioi_self)
     exact MeasureTheory.ae_restrict_of_forall_mem measIoi (fun x hx↦g_nn x hx)
 linarith
def I3BoundGenProp (n:ℝ) (η:ℝ→ℝ) (A:ℝ):Prop:=∃ (C:ℝ) (_:0<C),
   ∀ (X:ℝ) (_:3<X)
     {ε:ℝ} (_:0<ε) (_:ε<1)
     {T:ℝ} (_:3<T),
     let σ1:ℝ:=1-A/(ln T)^n
     ‖I3 η ε T X σ1‖≤C*X*X^(- A/(ln T^n))/ε
lemma I3GenBound {η:ℝ→ℝ}
   (hηs:Function.support η⊆Icc (1/2) 2)
   (hηd:ContDiff ℝ 1 η)
   {n1 n2:ℝ} (n1_pos:0<n1) (n2_pos:0<n2) {A Cζ:ℝ} (hCζ:zetaDHasBound n1 n2 A Cζ) (Cζpos:0<Cζ) (hA:A∈Ioc 0 (1/2)):
   I3BoundGenProp n1 η A:=by
 obtain ⟨CM,CMpos,CMhyp⟩:=mellin1b hηd hηs
 obtain ⟨Cint,Cintpos,Cinthyp⟩:=zz2a n2 n2_pos
 refine ⟨Cint*CM*Cζ,posR,fun X hX ε hε hε1 T hT↦?_⟩
 dsimp only
 have hX0:0<X:=arith
 have hL:1<ln T^n1:=Real.one_lt_rpow (logt_gt_one hT.le) n1_pos
 have ha:A/ln T^n1<1/2:=(div_lt_iff₀ arith).2 (by nlinarith [hA.2])
 have ha0:0<A/ln T^n1:=div_pos hA.1 arith
 have hne:∀ x∈uIcc (-T) (-3),x≠0:=fun x hx↦by
   rw [uIccLe arith] at hx;exact (by linarith [hx.2]:x<0).ne
 have cont:ContOn (fun t:ℝ↦ln |t|^n2/t^2) (uIcc (-T) (-3)):=
   ((continuous_abs.continuousOn.log fun x hx↦abs_ne_zero.2 (hne x hx)).rpow_const
     fun _ _↦Or.inr n2_pos.le).div (continuousOn_pow 2) fun x hx↦pow_ne_zero 2 (hne x hx)
 have hint:∫ t in (-T)..(-3),ln |t|^n2/t^2≤Cint:=by
   rw [← intCompNeg]
   simp only [abs_neg,log_abs,even_two,Even.neg_pow]
   rw [intLe hT.le,integral_Ioc_eq_integral_Ioo]
   exact (Cinthyp T hT).le
 have hb:∀ᵐ t,t∈Ioc (-T) (-3)→‖mellinTerm η ε X
     ((1-A/ln T^n1:ℝ)+t*I)‖≤
     Cζ*CM*X^(1-A/ln T^n1)/ε*(ln |t|^n2/t^2):=by
   filter_upwards [compl_mem_ae_iff.2 (measure_singleton (-3:ℝ))] with t h3 ht
   have ht0:t<0:=by linarith [ht.2]
   have h3t:3< |t|:=by rw [abs_of_neg ht0];linarith [lt_of_le_of_ne ht.2 h3]
   have hlt:0<ln |t|:=by linarith [logt_gt_one h3t.le]
   have hz:=hCζ (1-A/ln T^n1) t h3t (sub_le_sub_left (divAntiL hA.1.le
     (rpowPos hlt _) (rpLeRp hlt.le (logMono arith
     (by rw [abs_of_neg ht0];linarith [ht.1])) n1_pos.le)) 1)
   have hm:=CMhyp (1-A/ln T^n1) arith ((1-A/ln T^n1:ℝ)+t*I)
     (by simp) (by simp;linarith) ε hε hε1
   have hs:t^2≤‖((1-A/ln T^n1:ℝ):ℂ)+t*I‖^2:=by
     rw [sqNorm,Complex.normSq_add_mul_I];nlinarith
   have hx:‖(X:ℂ)^(((1-A/ln T^n1:ℝ):ℂ)+t*I)‖=
       X^(1-A/ln T^n1):=by
     rw [normCpowEqRpRePos hX0];simp
   have ht2:t≠0:=ht0.ne
   simp only [mellinTerm,norm_mul,norm_div,norm_neg,hx] at hz ⊢
   calc _≤Cζ*ln |t|^n2*(CM*(ε*t^2)⁻¹)*X^(1-A/ln T^n1):=by
         gcongr
         exact hm.trans (by gcongr)
     _=_:=ringR
 have hi:=intervalIntegral.norm_integral_le_of_norm_le arith hb
   (cont.intervalIntegrable.const_mul (Cζ*CM*X^(1-A/ln T^n1)/ε))
 rw [intCstMul] at hi
 unfold I3
 rw [norm_mul,norm_mul,norm_I,oneMul]
 calc _≤1*(Cζ*CM*X^(1-A/ln T^n1)/ε*Cint):=by
       gcongr
       · simp only [oneDiv,norm_inv,norm_mul,normOfN,normReal,normEqAbs,
           absPos pi_pos,norm_I,mulOne]
         exact inv_le_one_of_one_le₀ (by nlinarith [pi_gt_three])
       · exact hi.trans (mulMonoL hint posR)
   _=_:=by
       rw [show (1:ℝ)-A/ln T^n1=1+-A/ln T^n1 by ring,rpAdd hX0,
         rpOne]
       ring
lemma I7I3 {η:ℝ→ℝ} {ε X T σ1:ℝ} (Xpos:0<X):
   I7 η ε T X σ1=conj (I3 η ε T X σ1):=by
 unfold I3 I7
 simp only [map_mul,map_div₀,conj_I,conjOfR,conj_ofNat,map_one]
 rw [negMul,mul_neg,← negMul]
 congr
 · ring
 · rw [← zz1k,← intCompNeg]
   apply intCongr
   intro t ht
   simp only
   rw [← zz05 Xpos]
   simp
def I7BoundGenProp (n:ℝ) (η:ℝ→ℝ) (A:ℝ):Prop:=∃ (C:ℝ) (_:0<C),
   ∀ (X:ℝ) (_:3<X)
     {ε:ℝ} (_:0<ε) (_:ε<1)
     {T:ℝ} (_:3<T),
     let σ1:ℝ:=1-A/(ln T)^n
     ‖I7 η ε T X σ1‖≤C*X*X^(- A/(ln T^n))/ε
lemma I7GenBound {η:ℝ→ℝ}
   (hηs:Function.support η⊆Icc (1/2) 2)
   (hηd:ContDiff ℝ 1 η)
   {n1 n2:ℝ} (n1_pos:0<n1) (n2_pos:0<n2) {A Cζ:ℝ} (hCζ:zetaDHasBound n1 n2 A Cζ) (Cζpos:0<Cζ) (hA:A∈Ioc 0 (1/2)):
   I7BoundGenProp n1 η A:=by
 obtain ⟨C,Cpos,bound⟩:=I3GenBound hηs hηd n1_pos n2_pos hCζ Cζpos hA
 refine ⟨C,Cpos,fun X X_gt ε εpos hε1 T T_gt↦?_⟩
 specialize bound X X_gt εpos hε1 T_gt
 intro σ1
 rwa [I7I3 arith,norm_conj]
def I4BoundGenProp (n:ℝ) (η:ℝ→ℝ) (A σ2:ℝ):Prop:=∃ (C:ℝ) (_:0≤C) (Tlb:ℝ) (_:3<Tlb),
   ∀ (X:ℝ) (_:3<X)
   {ε:ℝ} (_:0<ε) (_:ε<1)
   {T:ℝ} (_:Tlb<T),
   let σ1:ℝ:=1-A/(ln T)^n
   ‖I4 η ε X σ1 σ2‖≤C*X*X^(- A/(ln T^n))/ε
lemma I4GenBound {η:ℝ→ℝ}
   (hηs:Function.support η⊆Icc (1/2) 2)
   (hηd:ContDiff ℝ 1 η)
   {σ2:ℝ} (hHolo:zetaDIsHoloSmall σ2) (hσ₂:σ2∈Ioo 0 1)
   {n:ℝ} (n_pos:n>0) {A:ℝ} (hA:A∈Ioc 0 (1/2)):
   I4BoundGenProp n η A σ2:=by
 obtain ⟨σ₂0,σ₂1⟩:=hσ₂
 obtain ⟨K,hK⟩:=isCompact_Icc.exists_bound_of_continuousOn (s:=Icc σ2 1)
   (f:=fun σ:ℝ↦deriv zeta (σ-3*I)/zeta (σ-3*I)) <|
   hHolo.continuousOn.comp (by fun_prop) fun σ hσ↦⟨⟨by
     simpa [uIccLe (σ₂1.le.trans one_le_two)] using ⟨hσ.1,by linarith [hσ.2]⟩,by simp⟩,
     fun h↦by simpa using congr_arg im h⟩
 obtain ⟨D,Dpos,hD⟩:=mellin1b hηd hηs
 refine ⟨|K| *D,posR,max 4 (rexp ((A/(1-σ2))^n⁻¹)),numR,?_⟩
 intro X hX ε hε hε1 T hT
 dsimp only
 have hX0:0<X:=arith
 have hT0:0<T:=by linarith [(leMaxL _ _).trans_lt hT]
 have hL:0<ln T^n:=rpowPos (logPos (by linarith [(leMaxL _ _).trans_lt hT])) n
 have h0:0≤A/(1-σ2):=divNN hA.1.le arith
 have h1:(A/(1-σ2))^n⁻¹<ln T:=
   (Real.lt_log_iff_exp_lt hT0).2 ((leMaxR _ _).trans_lt hT)
 have h2:=Real.rpow_lt_rpow (rpowNN h0 _) h1 n_pos
 rw [Real.rpow_inv_rpow h0 n_pos.ne',div_lt_iff₀ arith] at h2
 have ha0:0<A/ln T^n:=div_pos hA.1 hL
 have ha1:A/ln T^n≤1-σ2:=(divLe hL).2 arith
 rw [neg_div]
 generalize A/ln T^n=a at ha0 ha1 ⊢
 have hb:∀ σ∈uIoc σ2 (1-a),‖mellinTerm η ε X (σ-3*I)‖≤
     |K| *D*X*X^(-a)/ε:=by
   intro σ hσ
   rw [uIoc_of_le arith] at hσ
   have hs:1≤‖(σ:ℂ)-3*I‖^2:=by
     have:=Complex.abs_im_le_norm ((σ:ℂ)-3*I)
     simp only [sub_im,ofReal_im,mul_im,re_ofNat,I_im,mulOne,im_ofNat,I_re,mulZero,
       addZero,zero_sub,abs_neg] at this
     nlinarith [absPos (by norm_num:(0:ℝ)<3)]
   have hm:=hD σ2 σ₂0 (σ-3*I) (by simp;linarith [hσ.1]) (by simp;linarith [hσ.2]) ε hε hε1
   have hx:‖(X:ℂ)^((σ:ℂ)-3*I)‖≤X*X^(-a):=by
     rw [normCpowEqRpRePos hX0,← Real.rpow_one_add' hX0.le (neGt arith)]
     exact rpowExpLe arith (by simp;linarith [hσ.2])
   have hk:=(hK σ ⟨hσ.1.le,by linarith [hσ.2]⟩).trans (le_abs_self K)
   simp only [mellinTerm,norm_mul,norm_div,norm_neg] at hk ⊢
   calc _≤|K| *(D*(ε*1)⁻¹)*(X*X^(-a)):=by
         gcongr
         exact hm.trans (by gcongr)
     _=_:=by field_simp
 unfold I4
 rw [norm_mul]
 calc _≤1*(|K| *D*X*X^(-a)/ε*|1-a-σ2|):=by
       gcongr
       · simp only [oneDiv,norm_inv,norm_mul,normOfN,normReal,normEqAbs,
           absPos pi_pos,norm_I,mulOne]
         exact inv_le_one_of_one_le₀ (by nlinarith [pi_gt_three])
       · exact normIntLeNormLeCst hb
   _≤_:=by
       rw [oneMul,absNn (by linarith:(0:ℝ)≤1-a-σ2)]
       exact mul_le_of_le_one_right posR arith
lemma I6I4 {η:ℝ→ℝ} {ε X σ1 σ2:ℝ} (Xpos:0<X):
   I6 η ε X σ1 σ2=-conj (I4 η ε X σ1 σ2):=by
 unfold I6 I4
 simp only [map_mul,map_div₀,conjOfR,conj_I,map_one,conj_ofNat]
 rw [← negMul]
 congr
 · ring
 · rw [← zz1k]
   apply intCongr
   intro σ hσ
   simp only
   rw[← zz05 Xpos]
   simp [conj_ofNat]
def I6BoundGenProp (n:ℝ) (η:ℝ→ℝ) (A σ2:ℝ):Prop:=∃ (C:ℝ) (_:0≤C) (Tlb:ℝ) (_:3<Tlb),
   ∀ (X:ℝ) (_:3<X)
   {ε:ℝ} (_:0<ε) (_:ε<1)
   {T:ℝ} (_:Tlb<T),
   let σ1:ℝ:=1-A/(ln T)^n
   ‖I6 η ε X σ1 σ2‖≤C*X*X^(- A/(ln T^n))/ε
lemma I6GenBound {η:ℝ→ℝ}
   (hηs:Function.support η⊆Icc (1/2) 2)
   (hηd:ContDiff ℝ 1 η)
   {σ2:ℝ} (hHolo:zetaDIsHoloSmall σ2) (hσ₂:σ2∈Ioo 0 1)
   {n:ℝ} (n_pos:0<n) {A:ℝ} (hA:A∈Ioc 0 (1/2)):
   I6BoundGenProp n η A σ2:=by
 obtain ⟨C,Cpos,Tlb,Tlb_gt,bound⟩:=I4GenBound hηs hηd hHolo hσ₂ n_pos hA
 refine ⟨C,Cpos,Tlb,Tlb_gt,fun X X_gt ε εpos hε1 T T_gt↦?_⟩
 specialize bound X X_gt εpos hε1 T_gt
 intro σ1
 rwa [I6I4 arith,norm_neg,norm_conj]
def I5BoundGenProp (η:ℝ→ℝ) (σ2:ℝ):Prop:=∃ (C:ℝ) (_:0<C),
   ∀ (X:ℝ) (_:3<X) {ε:ℝ} (_:0<ε) (_:ε<1),
   ‖I5 η ε X σ2‖≤C*X^σ2/ε
lemma I5Bound {η:ℝ→ℝ}
   (hηs:Function.support η⊆Icc (1/2) 2)
   (hηd:ContDiff ℝ 1 η)
   {σ2:ℝ} (hHolo:zetaDIsHoloSmall σ2) (hσ₂:σ2∈Ioo 0 1):
   I5BoundGenProp η σ2:=by
 obtain ⟨σ₂0,σ₂1⟩:=hσ₂
 obtain ⟨K,hK⟩:=isCompact_Icc.exists_bound_of_continuousOn (s:=Icc (-3:ℝ) 3)
   (f:=fun t:ℝ↦deriv zeta (σ2+t*I)/zeta (σ2+t*I)) <|
   hHolo.continuousOn.comp (by fun_prop) fun t ht↦⟨⟨by simp,by
     rw [uIccLe numR];simpa using ht⟩,fun h↦by simp [extIff] at h;linarith [h.1]⟩
 obtain ⟨D,Dpos,hD⟩:=mellin1b hηd hηs
 refine ⟨(|K|+1)*D/σ2^2,posR,fun X hX ε hε hε1↦?_⟩
 have hX0:0<X:=arith
 have hb:∀ t∈uIoc (-3:ℝ) 3,‖mellinTerm η ε X (σ2+t*I)‖≤
     (|K|+1)*D/σ2^2*X^σ2/ε:=by
   intro t ht
   rw [uIoc_of_le numR] at ht
   have hs:σ2^2≤‖(σ2:ℂ)+t*I‖^2:=by
     rw [sqNorm,Complex.normSq_add_mul_I];nlinarith [sqNN t]
   have hm:=hD σ2 σ₂0 (σ2+t*I) (by simp) (by simp;linarith) ε hε hε1
   have hx:‖(X:ℂ)^((σ2:ℂ)+t*I)‖≤X^σ2:=by
     rw [normCpowEqRpRePos hX0];simp
   have hk:=(hK t ⟨ht.1.le,ht.2⟩).trans ((le_abs_self K).trans (le_add_of_nonneg_right zero_le_one))
   simp only [mellinTerm,norm_mul,norm_div,norm_neg] at hk ⊢
   calc _≤(|K|+1)*(D*(ε*σ2^2)⁻¹)*X^σ2:=by
         gcongr
         exact hm.trans (by gcongr)
     _=_:=ringR
 have hi:=normIntLeNormLeCst hb
 rw [show |(3:ℝ)- -3|=6 by norm_num] at hi
 have h6:‖1/(2*π*I)‖*6≤1:=by
   simp only [oneDiv,norm_inv,norm_mul,normOfN,normReal,normEqAbs,
     absPos pi_pos,norm_I,mulOne]
   rw [inv_mul_le_iff₀ posR];linarith [pi_gt_three]
 unfold I5
 rw [norm_mul,norm_mul,norm_I,oneMul]
 calc _≤‖1/(2*π*I)‖*((|K|+1)*D/σ2^2*X^σ2/ε*6):=by gcongr
   _=‖1/(2*π*I)‖*6*((|K|+1)*D/σ2^2*X^σ2/ε):=ringR
   _≤_:=mul_le_of_le_one_left posR h6
def stripHyp (n1 n2:ℝ):Prop:=∃ A C:ℝ,0<C∧A∈Ioc 0 (1/2)∧zetaDHasBound n1 n2 A C
   ∧∀ (T:ℝ) (_:3≤T),
   HoloOn (fun (s:ℂ)↦deriv zeta s/(zeta s))
   (((Icc ((1:ℝ)-A/ln T^n1) 2)×ℂ (Icc (-T) T)) \ {1})
lemma zz70 {n1 n2:ℝ}
 (LogDerivZetaBndUnif:derivHyp n1 n2)
 (LogDerivZetaHolcLargeT:holoHyp n1):
 stripHyp n1 n2:=by
 obtain ⟨A1,A1_in,C,C_pos,zeta_bnd⟩:=LogDerivZetaBndUnif
 obtain ⟨A2,A2_in,holo⟩:=LogDerivZetaHolcLargeT
 refine ⟨min A1 A2,C,C_pos,?_,?_,?_⟩
 · exact ⟨lt_min A1_in.1 A2_in.1,leTrans (minLeL _ _) A1_in.2⟩
 · intro σ T hT hσ
   apply zeta_bnd _ _ hT
   apply mem_Ici.mpr (leTrans _ hσ)
   gcongr
   · bound
   · apply minLeL
 · intro T hT
   apply (holo _ hT).mono
   intro s hs
   simp only [Set.mem_sdiff,memSingIff,mem_reProdIm] at hs ⊢
   refine ⟨?_,hs.2⟩
   refine ⟨?_,hs.1.2⟩
   refine ⟨?_,hs.1.1.2⟩
   apply leTrans _ hs.1.1.1
   gcongr
   · bound
   · apply minLeR
lemma zz7b:stripHyp 9 9:=by
 exact zz70 zzbf zzae
lemma zzai {ν:ℝ→ℝ} (diffν:ContDiff ℝ 1 ν)
   (suppν:ν.support⊆Icc (1/2) 2)
   (mass1:∫ x in Ioi 0,ν x/x=1):
   ∃ ε₀ c:ℝ,0<ε₀∧0<c∧
   ∀ ε∈Ioo 0 ε₀,‖mellin (fun x↦(smoothF ν ε x:ℂ)) 1-1‖≤c*ε:=by
 have:=mellin1c diffν suppν mass1
 rw [Asymptotics.isBigO_iff'] at this
 rcases this with ⟨c,cpos,hc⟩
 unfold Filter.Eventually at hc
 rw [mem_nhdsGT_iff_exists_Ioo_subset] at hc
 rcases hc with ⟨ε₀,ε₀pos,h⟩
 refine ⟨ε₀,c,ε₀pos,cpos,fun ε hε↦?_⟩
 specialize h hε
 rw [memPred,id_eq,normNn hε.1.le] at h
 exact h
open Filter Topology
lemma x_ε_to_inf (c:ℝ) {B:ℝ} (B_le:B<1):Tends
   (fun x↦x*expR (-c*(ln x)^B)) top top:=by
 have coeff_to_zero {B:ℝ} (B_le:B<1):
     Tends (fun x↦ln x^(B-1)) top (𝓝 0):=by
   have B_minus_1_neg:B-1<0:=arith
   rw [← Real.zero_rpow (ne_of_lt B_minus_1_neg),
     zero_rpow (ne_of_lt B_minus_1_neg)]
   have one_minus_B_pos:0<1-B:=arith
   rw [show B-1=-(1-B) by ring]
   have:∀ᶠ (x:ℝ) in top,ln x^(-(1-B))=(ln x^((1-B)))⁻¹:=by
     filter_upwards [evGE (1:ℝ)] with x hx
     apply rpNeg
     exact logNN hx
   rw [tendsto_congr' this]
   apply tendsto_inv_atTop_zero.comp
   apply (tendstoRpTop one_minus_B_pos).comp
   exact tendstoLogTop
 have log_sub_log_pow_inf (c:ℝ) {B:ℝ} (B_le:B<1):
     Tends (fun (x:ℝ)↦ln x-c*ln x^B) top top:=by
   have factor_form:∀ x>1,ln x-c*ln x^B=
       ln x*(1-c*ln x^(B-1)):=by
     intro x hx
     ring_nf
     congr! 1
     rw [mulAssoc,mulComm (ln x),mulAssoc]
     congr! 1
     have log_pos:0<ln x:=logPos hx
     rw [(by simp:Real.log x^(-1+B)*Real.log x=
       Real.log x^(-1+B)*(Real.log x)^(1:ℝ))]
     rw [← rpAdd log_pos]
     ring_nf
   have coeff_to_one:Tends (fun x↦1-c*ln x^(B-1)) top (𝓝 1):=by
     specialize coeff_to_zero B_le
     apply cstMul c at coeff_to_zero
     convert (tendsto_const_nhds (x:=(1:ℝ)) (f:=(top:Filter ℝ))).sub coeff_to_zero
     ring
   have eventually_factored:∀ᶠ x in top,ln x-c*ln x^B=
   ln x*(1-c*ln x^(B-1)):=by
     filter_upwards [evGT (1:ℝ)] with x hx
     exact factor_form x hx
   rw [tendsto_congr' eventually_factored]
   apply Tendsto.atTop_mul_pos (by norm_num:(0:ℝ)<1) tendstoLogTop coeff_to_one
 have x_εx_eq (c B:ℝ):∀ᶠ (x:ℝ) in top,x*rexp (-c*ln x^B)=
       rexp (ln x-c*ln x^B):=by
   filter_upwards [evGT 0] with x hx_pos
   conv=>
     enter [1,1]
     rw [(expLog hx_pos).symm]
   rw [← expAdd]
   ring_nf
 rw [tendsto_congr' (x_εx_eq c B)]
 exact tendsto_exp_atTop.comp (log_sub_log_pow_inf c B_le)
lemma zzc4 {n1 n2:ℝ}
 (LogDerivZetaBoundedAndHolo:stripHyp n1 n2)
 (n1_pos:0<n1) (n2_pos:0<n2):∃ c>0,
 (ψ-id)=O[top]
   fun (x:ℝ)↦x*expR (-c*(ln x)^((1:ℝ)/(1+n1))):=by
 have ⟨ν,ContDiffν,ν_nonneg',ν_supp,ν_massOne'⟩:=zzbc
 have ContDiff1ν:ContDiff ℝ 1 ν:=ContDiffν.of_le (by simp)
 have ν_nonneg:∀ x>0,0≤ν x:=fun x _↦ν_nonneg' x
 have ν_massOne:∫ x in Ioi 0,ν x/x=1:=by rwa [← integral_Ici_eq_integral_Ioi]
 obtain ⟨A,C_bnd,C_bnd_pos,A_in_Ioc,zeta_bnd,holo1⟩:=LogDerivZetaBoundedAndHolo
 obtain ⟨σ2,σ₂InIoo,holo2⟩:=zetaDHolcSmallT'
 obtain ⟨c_close,c_close_pos,h_close⟩:=smoothClose ContDiff1ν ν_supp ν_nonneg ν_massOne
 obtain ⟨ε_main,C_main,ε_main_pos,C_main_pos,h_main⟩:=zzai ContDiff1ν ν_supp ν_massOne
 obtain ⟨c₁,c₁pos,hc1⟩:=I1Bound ν_supp ContDiff1ν ν_nonneg ν_massOne
 obtain ⟨c₂,c₂pos,hc2⟩:=I2GenBound ν_supp ContDiff1ν n1_pos n2_pos zeta_bnd C_bnd_pos A_in_Ioc
 obtain ⟨c3,c₃pos,hc3⟩:=I3GenBound ν_supp ContDiff1ν n1_pos n2_pos zeta_bnd C_bnd_pos A_in_Ioc
 obtain ⟨c5,c₅pos,hc5⟩:=I5Bound ν_supp ContDiff1ν holo2 σ₂InIoo
 obtain ⟨c7,c₇pos,hc7⟩:=I7GenBound ν_supp ContDiff1ν n1_pos n2_pos zeta_bnd C_bnd_pos A_in_Ioc
 obtain ⟨c8,c₈pos,hc8⟩:=I8GenBound ν_supp ContDiff1ν n1_pos n2_pos zeta_bnd C_bnd_pos A_in_Ioc
 obtain ⟨c9,c₉pos,hc9⟩:=I9Bound ν_supp ContDiff1ν ν_nonneg ν_massOne
 obtain ⟨c4,c₄pos,Tlb4,Tlb₄bnd,hc4⟩:=I4GenBound ν_supp ContDiff1ν holo2 σ₂InIoo n1_pos A_in_Ioc
 obtain ⟨c6,c₆pos,Tlb6,Tlb₆bnd,hc6⟩:=I6GenBound ν_supp ContDiff1ν holo2 σ₂InIoo n1_pos A_in_Ioc
 let C':=c_close+C_main
 let C'':=c₁+c₂+c8+c9
 let C''':=c3+c4+c6+c7
 have hA0:=A_in_Ioc.1
 let c:ℝ:=A^((1:ℝ)/(1+n1))/4
 have cpos:0<c:=by simp only [c];positivity
 refine ⟨c,cpos,?_⟩
 rw [bigOIff]
 let C:ℝ:=C'+C''+C'''+c5
 refine ⟨C,?_⟩
 let c_εx:ℝ:=A^((1:ℝ)/(1+n1))/2
 have c_εx_pos:0<c_εx:=by simp only [c_εx];positivity
 let c_Tx:ℝ:=A^((1:ℝ)/(1+n1))
 have c_Tx_pos:0<c_Tx:=by simp only [c_Tx];positivity
 let εx:=(fun x↦expR (-c_εx*(ln x)^((1:ℝ)/(1+n1))))
 let Tx:=(fun x↦expR (c_Tx*(ln x)^((1:ℝ)/(1+n1))))
 have one_div_succ_n₁_pos:0<(1:ℝ)/(1+n1):=by
   simp only [oneDiv,inv_pos]
   linarith
 have one_div_succ_n₁_lt_one:(1:ℝ)/(1+n1)<1:=by
   rw [oneDiv,inv_lt_one₀ (one_div_pos.mp one_div_succ_n₁_pos)]
   norm_num [n1_pos]
 have Tx_to_inf:Tends Tx top top:=by
   unfold Tx
   apply tendsto_exp_atTop.comp
   apply Tendsto.pos_mul_atTop c_Tx_pos tendsto_const_nhds
   exact (tendstoRpTop one_div_succ_n₁_pos).comp tendstoLogTop
 have ex_to_zero:Tends εx top (𝓝 0):=by
   unfold εx
   apply Real.tendsto_exp_atBot.comp
   have this (x):-c_εx*ln x^((1:ℝ)/(1+n1))=-(c_εx*ln x^((1:ℝ)/(1+n1))):=by
     ring
   simp_rw [this]
   rw [tendsto_neg_atBot_iff]
   apply Tendsto.const_mul_atTop c_εx_pos
   exact (tendstoRpTop one_div_succ_n₁_pos).comp tendstoLogTop
 have eventually_εx_lt_one:∀ᶠ (x:ℝ) in top,εx x<1:=by
   apply (tendsto_order.mp ex_to_zero).2
   norm_num
 have eventually_2_lt:∀ᶠ (x:ℝ) in top,2<x*εx x:=by
   have:=x_ε_to_inf c_εx one_div_succ_n₁_lt_one
   exact this.eventually_gt_atTop 2
 have eventually_T_gt_3:∀ᶠ (x:ℝ) in top,3<Tx x:=by
   exact Tx_to_inf.eventually_gt_atTop 3
 have eventually_T_gt_Tlb₄:∀ᶠ (x:ℝ) in top,Tlb4<Tx x:=by
   exact Tx_to_inf.eventually_gt_atTop _
 have eventually_T_gt_Tlb₆:∀ᶠ (x:ℝ) in top,Tlb6<Tx x:=by
   exact Tx_to_inf.eventually_gt_atTop _
 have eventually_σ₂_lt_σ₁:∀ᶠ (x:ℝ) in top,σ2<1-A/(ln (Tx x))^n1:=by
   apply (tendsto_order.mp ?_).1
   · exact σ₂InIoo.2
   have:=tendsto_inv_atTop_zero.comp ((tendstoRpTop n1_pos).comp
     (tendstoLogTop.comp Tx_to_inf))
   have:=cstMul (b:=A) this
   convert (tendsto_const_nhds (x:=(1:ℝ))).sub this using 2
   · simp only [comp_apply,divEqMulInv]
   · simp
 have eventually_ε_lt_ε_main:∀ᶠ (x:ℝ) in top,εx x<ε_main:=by
   apply (tendsto_order.mp ex_to_zero).2
   assumption
 have event_logX_ge:∀ᶠ (x:ℝ) in top,1≤ln x:=by
   apply tendstoLogTop.eventually_ge_atTop
 have event_1_aux_1 {const1 const2:ℝ} (const1pos:0<const1) (const2pos:0<const2):
   ∀ᶠ (x:ℝ) in top,
   rexp (-const1*ln x^const2)*ln x≤
   rexp 0:=by
     have:=((isLittleO_log_rpow_atTop const2pos).bound const1pos)
     have:∀ᶠ (x:ℝ) in top,ln (ln x)≤
         const1*(ln x)^const2:=by
       have:=tendstoLogTop.eventually this
       filter_upwards [this,evGT 10] with x hx x_gt
       convert hx using 1
       · rw [normNn]
         exact logNN (logt_gt_one arith).le
       · congr! 1
         rw [normNn]
         apply rpowNN
         apply logNN
         linarith
     have loglogx:∀ᶠ (x:ℝ) in top,
         ln x=rexp (ln (ln x)):=by
       filter_upwards [evGT 3] with x hx
       rw [expLog]
       apply logPos
       linarith
     filter_upwards [loglogx,this] with x loglogx hx
     conv=>
       enter [1,2]
       rw [loglogx]
     rw [← expAdd]
     apply Real.exp_monotone
     grw [hx]
     simp
 have event_1_aux {const1 const1' const2:ℝ} (const1bnds:const1'<const1)
   (const2pos:0<const2):
   ∀ᶠ (x:ℝ) in top,
   rexp (-const1*ln x^const2)*ln x≤
   rexp (-const1'*ln x^const2):=by
     have:0<const1-const1':=arith
     filter_upwards [event_1_aux_1 this const2pos] with x hx
     have:rexp (-const1*ln x^const2)*ln x
       =rexp (-(const1')*ln x^const2)
         *rexp (-(const1-const1')*ln x^const2)*ln x:=by
         congr! 1
         rw [← expAdd]
         congr! 1
         ring
     rw [this,
       mulAssoc]
     grw [hx]
     simp
 have event_1:∀ᶠ (x:ℝ) in top,C'*(εx x)*x*ln x≤
     C'*x*rexp (-c*ln x^((1:ℝ)/(1+n1))):=by
   unfold c εx c_εx
   have const1bnd:(A^((1:ℝ)/(1+n1))/4)<(A^((1:ℝ)/(1+n1))/2):=by
       linarith
   have this (x):
     C'*rexp (-(A^((1:ℝ)/(1+n1))/2)*ln x^((1:ℝ)/(1+n1)))*x*ln x=
     C'*x*(rexp (-(A^((1:ℝ)/(1+n1))/2)*ln x^((1:ℝ)/(1+n1)))*ln x):=ringR
   simp_rw [this]
   filter_upwards [event_1_aux const1bnd one_div_succ_n₁_pos,evGT 3] with x x_bnd x_gt
   grw [x_bnd]
 have event_2:∀ᶠ (x:ℝ) in top,C''*x*ln x/(εx x*Tx x)≤
     C''*x*rexp (-c*ln x^((1:ℝ)/(1+n1))):=by
   unfold c εx c_εx Tx c_Tx
   set const2:ℝ:=1/(1+n1)
   have const2bnd:0<const2:=one_div_succ_n₁_pos
   set const1:=(A^const2/2)
   set const1':=(A^const2/4)
   have this (x):-(-const1*ln x^const2+A^const2*ln x^const2)=
     -(A^const2-const1)*ln x^const2:=ringR
   simp_rw [← expAdd,divEqMulInv,← Real.exp_neg,this]
   have const1bnd:const1'<(A^const2-const1):=by
     unfold const1' const1
     linarith
   filter_upwards [event_1_aux const1bnd const2bnd,evGT 3] with x x_bnd x_gt
   rw [mulAssoc]
   conv=>
     enter [1,2]
     rw [mulComm]
   grw [x_bnd]
 have event_3_aux {const1 const1' const2:ℝ} (const2_eq:const2=1/(1+n1))
   (const1_eq:const1=(A^const2/2)) (const1'_eq:const1'=(A^const2/4)):
   ∀ᶠ (x:ℝ) in top,
     x^(-A/ln (rexp (A^const2*ln x^const2))^(n1:ℝ))*
     rexp (-(-const1*ln x^const2))≤
     rexp (-const1'*ln x^const2):=by
   have:∀ᶠ (x:ℝ) in top,x=rexp (ln x):=by
     filter_upwards [evGT 0] with x hx
     rw [expLog hx]
   filter_upwards [this,evGT 3] with x hx x_gt_3
   have logxpos:0<ln x:=by apply logPos;linarith
   conv=>
     enter [1,1,1]
     rw [hx]
   rw [← Real.exp_mul,Real.log_exp,mulRp]
   · have {y:ℝ} (ypos:0<y):y/(y^const2)^(n1:ℝ)=y^const2:=by
       rw [← rpMul ypos.le,
         divEqMulInv]
       rw [← rpNeg ypos.le]
       conv=>
         enter [1,1]
         rw [← rpOne y]
       rw [← rpAdd ypos,const2_eq]
       field_simp
       ring_nf
     rw [div_mul_eq_div_div,neg_div,this (A_in_Ioc.1),mul_div]
     conv=>
       enter [1,1,1,1]
       rw [mulComm]
     rw [← mul_div,this (y:=ln x) logxpos,← expAdd]
     apply Real.exp_monotone
     have:-A^const2*ln x^const2+-(-const1*ln x^const2)
      =(-(A^const2-const1)*ln x^const2):=ringR
     rw [this]
     gcongr
     rw [const1'_eq,const1_eq]
     have:0≤A^const2:=by
       apply rpowNN A_in_Ioc.1.le
     linarith
   · rw [const2_eq]
     positivity
   · apply rpowNN
     apply logNN
     linarith
 have event_3:∀ᶠ (x:ℝ) in top,C'''*x*x^(-A/ln (Tx x)^n1)/(εx x)≤
     C'''*x*rexp (-c*ln x^((1:ℝ)/(1+n1))):=by
   unfold c Tx c_Tx εx c_εx
   set const2:ℝ:=1/(1+n1) with const2eq
   set const1:=(A^const2/2) with const1eq
   set const1':=(A^const2/4) with const1'eq
   conv=>
     enter [1,x,1]
     rw [divEqMulInv,← Real.exp_neg]
   filter_upwards [event_3_aux const2eq const1eq const1'eq,
     evGT 3] with x x_bnd x_gt
   have this (x):C'''*x*x^(-A/ln (rexp (A^const2*ln x^const2))^n1)
       *rexp (-(-const1*ln x^const2))
     =C'''*x*(x^(-A/ln (rexp (A^const2*ln x^const2))^(n1:ℝ))
       *rexp (-(-const1*ln x^const2))):=by
     ring
   rw [this]
   grw [x_bnd]
 have event_4_aux4 {pow2:ℝ} (pow2_neg:pow2<0) {c:ℝ} (cpos:0<c) (c':ℝ):
     Tends (fun x↦c'*ln x^pow2) top (𝓝 0):=by
   rw [← mulZero c']
   apply cstMul
   have:=tendsto_rpow_neg_atTop (y:=-pow2) arith
   rw [neg_neg] at this
   apply this.comp
   exact tendstoLogTop
 have event_4_aux3 {pow2:ℝ} (pow2_neg:pow2<0) {c:ℝ} (cpos:0<c) (c':ℝ):
     ∀ᶠ (x:ℝ) in top,c'*(ln x)^pow2<c:=by
   apply (event_4_aux4 pow2_neg cpos c').eventually_lt_const
   exact cpos
 have event_4_aux2 {c1:ℝ} (c1pos:0<c1) (c2:ℝ) {pow1:ℝ} (pow1_lt:pow1<1):
     ∀ᶠ (x:ℝ) in top,0≤ln x*(c1-c2*(ln x)^(pow1-1)):=by
   filter_upwards [evGT 3,event_4_aux3 (by linarith:pow1-1<0)
     (by linarith:0<c1/2) c2] with x x_gt hx
   have:0≤ln x:=by
     apply logNN
     linarith
   apply mulNN this
   linarith
 have event_4_aux1 {const1:ℝ} (const1_lt:const1<1) (const2 const3:ℝ)
     {pow1:ℝ} (pow1_lt:pow1<1):∀ᶠ (x:ℝ) in top,
     const1*ln x+const2*ln x^pow1
       ≤ln x-const3*ln x^pow1:=by
   filter_upwards [event_4_aux2 (by linarith:0<1-const1) (const2+const3) pow1_lt,
     evGT 3] with x hx x_gt
   have:
     ln x-const3*ln x^pow1-(const1*ln x+const2*ln x^pow1)
     =(1-const1)*ln x-(const2+const3)*ln x^pow1:=ringR
   rw [← subNn,this]
   convert hx using 1
   ring_nf
   congr! 1
   · have:ln x*const2*ln x^(-1+pow1)
         =const2*ln x^pow1:=by
       rw [mulAssoc,mulComm,mulAssoc]
       congr! 1
       conv=>
         enter [1,2]
         rw [← rpOne (ln x)]
       rw [← rpAdd (logPos arith)]
       ring_nf
     rw [this]
   have:ln x*const3*ln x^(-1+pow1)
       =const3*ln x^pow1:=by
     rw [mulAssoc,mulComm,mulAssoc]
     congr! 1
     conv=>
       enter [1,2]
       rw [← rpOne (ln x)]
     rw [← rpAdd (logPos arith)]
     ring_nf
   rw [this]
 have event_4_aux:∀ᶠ (x:ℝ) in top,
     c5*rexp (σ2*ln x+(A^((1:ℝ)/(1+n1))/2)*ln x^((1:ℝ)/(1+n1)))≤
     c5*rexp (ln x-(A^((1:ℝ)/(1+n1))/4)*ln x^((1:ℝ)/(1+n1))):=by
   filter_upwards [evGT 3,event_4_aux1 σ₂InIoo.2 (A^((1:ℝ)/(1+n1))/2)
     (A^((1:ℝ)/(1+n1))/4) one_div_succ_n₁_lt_one] with x x_gt hx
   rw [mul_le_mul_iff_right₀ c₅pos]
   apply Real.exp_monotone
   convert hx
 have event_4:∀ᶠ (x:ℝ) in top,c5*x^σ2/(εx x)≤
     c5*x*rexp (-c*ln x^((1:ℝ)/(1+n1))):=by
   unfold εx c_εx c
   filter_upwards [event_4_aux,evGT 0] with x hx xpos
   convert hx using 1
   · rw [← mul_div]
     congr! 1
     rw [divEqMulInv,← Real.exp_neg]
     conv=>
       enter [1,1,1]
       rw [← expLog xpos]
     rw [← exp_mul,← expAdd]
     ring_nf
   · rw [mulAssoc]
     congr! 1
     conv=>
       enter [1,1]
       rw [← expLog xpos]
     rw [← expAdd]
     ring_nf
 filter_upwards [evGT 3,eventually_εx_lt_one,eventually_2_lt,
   eventually_T_gt_3,eventually_T_gt_Tlb₄,eventually_T_gt_Tlb₆,
     eventually_σ₂_lt_σ₁,eventually_ε_lt_ε_main,event_logX_ge,event_1,event_2,
     event_3,event_4] with X X_gt_3 hε1 ε_X T_gt_3 T_gt_Tlb₄ T_gt_Tlb₆
     σ2_lt_σ1 ε_lt_ε_main logX_ge event_1 event_2 event_3 event_4
 clear eventually_εx_lt_one eventually_2_lt eventually_T_gt_3 eventually_T_gt_Tlb₄
   eventually_T_gt_Tlb₆ eventually_σ₂_lt_σ₁ eventually_ε_lt_ε_main event_logX_ge
 let ε:ℝ:=εx X
 have hε0:0<ε:=posR
 specialize h_close X X_gt_3 ε hε0 hε1 ε_X
 let ψ_ε_of_X:=smooth ν ε X
 let T:ℝ:=Tx X
 specialize holo1 T T_gt_3.le
 let σ1:ℝ:=1-A/(ln T)^n1
 have σ₁pos:0<σ1:=by calc
   1-A/(ln T)^n1>=1-(1/2)/1^n1:=by
     gcongr
     · exact A_in_Ioc.2
     · exact (logt_gt_one T_gt_3.le).le
   _>0:=numR
 have σ1_lt_one:σ1<1:=by
   apply sub_lt_self
   apply div_pos A_in_Ioc.1
   bound
 rw [uIccLe arith,uIccLe arith] at holo2
 have holo2a:HoloOn (mellinTerm ν ε X)
     (Icc σ2 2×ℂ Icc (-3) 3 \ {1}):=by
   apply DifferentiableOn.mul
   · apply DifferentiableOn.mul
     · rw [(by ext;ring:(fun s↦-deriv riemannZeta s/riemannZeta s)=(fun s↦-(deriv riemannZeta s/riemannZeta s)))]
       apply DifferentiableOn.neg holo2
     · intro s hs
       apply diffWithin
       apply zz02 ContDiff1ν ν_supp ⟨hε0,hε1⟩ ν_nonneg ν_massOne
       linarith [mem_reProdIm.mp hs.1 |>.1.1,σ₂InIoo.1]
   · intro s hs
     apply diffWithin
     apply cstCpow (by fun_prop)
     left
     norm_cast
     linarith
 have ψ_ε_diff:‖ψ_ε_of_X-mellin (fun x↦(smoothF ν ε x:ℂ)) 1*X‖≤‖I1 ν ε X T‖+‖I2 ν ε T X σ1‖
   +‖I3 ν ε T X σ1‖+‖I4 ν ε X σ1 σ2‖+‖I5 ν ε X σ2‖+‖I6 ν ε X σ1 σ2‖+‖I7 ν ε T X σ1‖
   +‖I8 ν ε T X σ1‖+‖I9 ν ε X T‖:=by
   unfold ψ_ε_of_X
   rw [pull1 hε0 hε1 X X_gt_3 (T:=T) arith
     σ₁pos σ1_lt_one holo1 ν_supp ν_nonneg ν_massOne ContDiff1ν]
   rw [pull2 hε0 hε1 X X_gt_3 (T:=T) arith
     σ₂InIoo.1 σ1_lt_one σ2_lt_σ1 holo1 holo2a ν_supp ν_nonneg ν_massOne ContDiff1ν]
   ring_nf
   iterate 5
     apply leTrans (by apply norm_add_le)
     gcongr
   rw [(by ring:I1 ν ε X T-I2 ν ε T X σ1+I3 ν ε T X σ1-I4 ν ε X σ1 σ2=(I1 ν ε X T-I2 ν ε T X σ1)+(I3 ν ε T X σ1-I4 ν ε X σ1 σ2))]
   apply leTrans (by apply norm_add_le)
   rw [(by ring:‖I1 ν ε X T‖+‖I2 ν ε T X σ1‖+‖I3 ν ε T X σ1‖+‖I4 ν ε X σ1 σ2‖=
     (‖I1 ν ε X T‖+‖I2 ν ε T X σ1‖)+(‖I3 ν ε T X σ1‖+‖I4 ν ε X σ1 σ2‖))]
   gcongr <;> apply leTrans (by apply norm_sub_le) <;> rfl
 specialize h_main ε ⟨hε0,ε_lt_ε_main⟩
 have main:‖mellin (fun x↦(smoothF ν ε x:ℂ)) 1*X-X‖≤C_main*ε*X:=by
   nth_rewrite 2 [← oneMul X]
   push_cast
   rw [← sub_mul,norm_mul]
   gcongr
   rw [normReal,normNn arith]
 specialize hc1 ε hε0 hε1 X X_gt_3 T_gt_3
 specialize hc2 X X_gt_3 hε0 hε1 T_gt_3
 specialize hc3 X X_gt_3 hε0 hε1 T_gt_3
 specialize hc5 X X_gt_3 hε0 hε1
 specialize hc7 X X_gt_3 hε0 hε1 T_gt_3
 specialize hc8 X X_gt_3 hε0 hε1 T_gt_3
 specialize hc9 hε0 hε1 X X_gt_3 T_gt_3
 specialize hc4 X X_gt_3 hε0 hε1 T_gt_Tlb₄
 specialize hc6 X X_gt_3 hε0 hε1 T_gt_Tlb₆
 clear ν_nonneg ν_massOne ContDiff1ν ν_supp holo2
 have C'bnd:c_close*ε*X*ln X+C_main*ε*X≤C'*ε*X*ln X:=by
   have:C_main*ε*X*1≤C_main*ε*X*ln X:=by
     gcongr
   linarith
 have C''bnd:c₁*X*ln X/(ε*T)+c₂*X/(ε*T)+c8*X/(ε*T)
   +c9*X*ln X/(ε*T)≤C''*X*ln X/(ε*T):=by
   unfold C''
   rw [(by ring:(c₁+c₂+c8+c9)*X*Real.log X/(ε*T)
     =c₁*X*Real.log X/(ε*T)+c₂*X*Real.log X/(ε*T)
       +c8*X*Real.log X/(ε*T)+c9*X*Real.log X/(ε*T))]
   have:c₂*X/(ε*T)*1≤c₂*X/(ε*T)*ln X:=by
     gcongr
   have:c₂*X/(ε*T)≤c₂*X*ln X/(ε*T):=by
     ring_nf at this ⊢
     linarith
   grw [this]
   have:c8*X/(ε*T)*1≤c8*X/(ε*T)*ln X:=by
     gcongr
   have:c8*X/(ε*T)≤c8*X*ln X/(ε*T):=by
     ring_nf at this ⊢
     linarith
   grw [this]
 have C'''bnd:c3*X*X^(-A/ln T^n1)/ε
                   +c4*X*X^(-A/ln T^n1)/ε
                   +c6*X*X^(-A/ln T^n1)/ε
                   +c7*X*X^(-A/ln T^n1)/ε
                 ≤C'''*X*X^(-A/ln T^n1)/ε:=by
   apply le_of_eq
   ring
 calc
   _=‖(ψ X-ψ_ε_of_X)+(ψ_ε_of_X-X)‖:=by ring_nf;norm_cast
   _≤‖ψ X-ψ_ε_of_X‖+‖ψ_ε_of_X-X‖:=norm_add_le _ _
   _=‖ψ X-ψ_ε_of_X‖+‖(ψ_ε_of_X-mellin (fun x↦(smoothF ν ε x:ℂ)) 1*X)
                 +(mellin (fun x↦(smoothF ν ε x:ℂ)) 1*X-X)‖:=by ring_nf
   _≤‖ψ X-ψ_ε_of_X‖+‖ψ_ε_of_X-mellin (fun x↦(smoothF ν ε x:ℂ)) 1*X‖
                 +‖mellin (fun x↦(smoothF ν ε x:ℂ)) 1*X-X‖:=by
                   rw [add_assoc]
                   gcongr
                   apply norm_add_le
   _=‖ψ X-ψ_ε_of_X‖+‖mellin (fun x↦(smoothF ν ε x:ℂ)) 1*X-X‖
                 +‖ψ_ε_of_X-mellin (fun x↦(smoothF ν ε x:ℂ)) 1*X‖:=ringR
   _≤‖ψ X-ψ_ε_of_X‖+‖mellin (fun x↦(smoothF ν ε x:ℂ)) 1*X-X‖
                 +(‖I1 ν ε X T‖+‖I2 ν ε T X σ1‖+‖I3 ν ε T X σ1‖+‖I4 ν ε X σ1 σ2‖
                 +‖I5 ν ε X σ2‖+‖I6 ν ε X σ1 σ2‖+‖I7 ν ε T X σ1‖+‖I8 ν ε T X σ1‖
                 +‖I9 ν ε X T‖):=by gcongr
   _≤c_close*ε*X*ln X+C_main*ε*X
                 +(c₁*X*ln X/(ε*T)+c₂*X/(ε*T)
                 +c3*X*X^(-A/ln T^n1)/ε
                 +c4*X*X^(-A/ln T^n1)/ε
                 +c5*X^σ2/ε
                 +c6*X*X^(-A/ln T^n1)/ε
                 +c7*X*X^(-A/ln T^n1)/ε
                 +c8*X/(ε*T)
                 +c9*X*ln X/(ε*T)):=by
     gcongr
     convert! h_close using 1
     rw [← norm_neg]
     congr
     ring
   _=(c_close*ε*X*ln X+C_main*ε*X)
                 +((c₁*X*ln X/(ε*T)+c₂*X/(ε*T)
                 +c8*X/(ε*T)
                 +c9*X*ln X/(ε*T))
                 +(c3*X*X^(-A/ln T^n1)/ε
                 +c4*X*X^(-A/ln T^n1)/ε
                 +c6*X*X^(-A/ln T^n1)/ε
                 +c7*X*X^(-A/ln T^n1)/ε)
                 +c5*X^σ2/ε
                 ):=ringR
   _≤C'*ε*X*ln X
                 +(C''*X*ln X/(ε*T)
                 +C'''*X*X^(-A/ln T^n1)/ε
                 +c5*X^σ2/ε
                 ):=by
     gcongr
   _=C'*ε*X*ln X
                 +C''*X*ln X/(ε*T)
                 +C'''*X*X^(-A/ln T^n1)/ε
                 +c5*X^σ2/ε
                   :=ringR
   _≤C'*X*rexp (-c*ln X^((1:ℝ)/(1+n1)))
                 +C''*X*rexp (-c*ln X^((1:ℝ)/(1+n1)))
                 +C'''*X*rexp (-c*ln X^((1:ℝ)/(1+n1)))
                 +c5*X*rexp (-c*ln X^((1:ℝ)/(1+n1)))
                   :=by
     gcongr
   _=C*X*rexp (-c*ln X^((1:ℝ)/(1+n1)))
                   :=ringR
   _=_:=by
     rw [normNn]
     · rw [← mulAssoc]
     · positivity
lemma MediumPNT:∃ c>0,
   (ψ-id)=O[top]
     fun (x:ℝ)↦x*expR (-c*(ln x)^((1:ℝ)/10)):=by
 have:=zzc4 zz7b arith arith;ring_nf at this
 simpa only [gt_iff_lt,oneDiv,negMul] using this
end PNT_MediumPNT
section
lemma ite_eq_left {α:Sort*} {c:Prop} [Decidable c] {a b:α} (h:c):
   (if c then a else b)=a:=if_pos h
lemma zz5h {α:Sort*} {c:Prop} [Decidable c] {a b:α} (h:¬c):
   (if c then a else b)=b:=if_neg h
lemma Finset.prod_le_prod₀ {ι R:Type*} [CommMonoidWithZero R] [Preorder R] [ZeroLEOneClass R]
   [PosMulMono R] {f g:ι→R} {s:Fs ι} (h0:∀ i∈s,0≤f i) (h1:∀ i∈s,f i≤g i):
   ∏ i∈s,f i≤∏ i∈s,g i:=Finset.prod_le_prod h0 h1
lemma Finset.prod_le_one₀ {ι R:Type*} [CommMonoidWithZero R] [Preorder R] [ZeroLEOneClass R]
   [PosMulMono R] {f:ι→R} {s:Fs ι} (h0:∀ i∈s,0≤f i) (h1:∀ i∈s,f i≤1):
   ∏ i∈s,f i≤1:=Finset.prod_le_one h0 h1
end
section
open Real Finset
namespace Sieve
def primes (z:ℝ):Fs ℕ:=Nat.primesBelow ⌈z⌉₊
def gTwo (s:ℝ):ℝ:=3*ln (3/(s-1))+s-4
def gLower (i:ℕ):ℝ:=if Even i then 2 else 3
def shiftKernel (h:ℝ→ℝ) (t:ℝ):ℝ:=h (t-1)/max (t-1) 1
def g:ℕ→ℝ→ℝ
 | 0,_=> 0
 | 1,_=> 0
 | 2,s=> gTwo (max 2 (min s 4))
 | n+3,s=> ∫ t in max s (gLower (n+3))..((n:ℝ)+5),shiftKernel (g (n+2)) t
def fSieve (s:ℝ):ℝ:=∑' n:ℕ,g (2*n+2) s
def FSieve (s:ℝ):ℝ:=∑' n:ℕ,g (2*n+3) s
namespace Delay
def step (k y0 y:ℝ→ℝ) (s:ℝ):ℝ:=
 y0 (min s 3)+∫ x in (3:ℝ)..max s 3,k x*y (x-1)
def iter (k y0:ℝ→ℝ):ℕ→ℝ→ℝ
 | 0=> y0
 | n+1=> step k y0 (iter k y0 n)
def sol (k y0:ℝ→ℝ) (s:ℝ):ℝ:=iter k y0 ⌈s⌉₊ s
end Delay
def delayKer (x:ℝ):ℝ:=max x 3/(max x 3-1)^2
def initW (s:ℝ):ℝ:=1/(max s 2-1)-ln (max s 2-1)
def bigM:ℝ→ℝ:=Delay.sol (fun x=> -delayKer x) (fun s=> 2+initW s)
end Sieve
end
section
open Real
namespace Sieve
def primorial (z:ℝ):ℕ:=∏ p∈primes z,p
def R (z:ℝ):ℝ:=∏ p∈primes z,(1-(p:ℝ)⁻¹)
lemma mem_primes {z:ℝ} {p:ℕ}:p∈primes z↔p.Prime∧(p:ℝ)<z:=by
 simp [primes,Nat.mem_primesBelow,Nat.lt_ceil,and_comm]
lemma R_nn (z:ℝ):0≤R z:=
 Finset.prod_nonneg fun p hp↦subNn.2 <| inv_le_one_of_one_le₀ <| by
   exact_mod_cast (mem_primes.1 hp).1.one_lt.le
lemma R_pos (z:ℝ):0<R z:=
 Finset.prod_pos fun p hp↦sub_pos.2 <| inv_lt_one_of_one_lt₀ <| by
   exact_mod_cast (mem_primes.1 hp).1.one_lt
end Sieve
end
section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace Sieve
section primes
variable {z:ℝ} {p:ℕ}
lemma zz52 (hp:p∈primes z):p<⌈z⌉₊:=
 Nat.lt_of_mem_primesBelow hp
lemma zz00 (hp:p∈primes z):p.Prime:=
 (mem_primes.1 hp).1
lemma zz09 (hp:p∈primes z):(p:ℝ)<z:=
 (mem_primes.1 hp).2
lemma zz0p (hp:p∈primes z):primes p⊆primes z:=by
 intro q hq
 rw [mem_primes] at hq ⊢
 exact ⟨hq.1,hq.2.trans (zz09 hp)⟩
lemma zz2i:p∉primes p:=by
 simp [mem_primes]
lemma zz71 (hp:p∈primes z):primes p⊂primes z:=
 ssubset_of_subset_of_ne (zz0p hp) fun h↦
   zz2i (h ▸ hp)
lemma zz6v (hp:p∈primes z):
   (primes z).filter (·<p)=primes p:=by
 ext q
 simp only [memFilter,mem_primes,Nat.cast_lt]
 constructor
 · rintro ⟨⟨hq,-⟩,hqp⟩
   exact ⟨hq,hqp⟩
 · rintro ⟨hq,hqp⟩
   exact ⟨⟨hq,(Nat.cast_lt.2 hqp).trans (zz09 hp)⟩,hqp⟩
lemma zz3p {P:ℝ→Prop} (h:∀ z,(∀ p∈primes z,P p)→P z) (z:ℝ):
   P z:=by
 suffices ∀ n:ℕ,∀ z:ℝ,⌈z⌉₊=n→P z from this _ z rfl
 intro n
 induction n using Nat.strong_induction_on with
 | _ n ih=>
   rintro z rfl
   exact h z fun p hp↦ih p (by simpa using zz52 hp) p (by simp)
lemma R_eq (z:ℝ):R z=1-∑ p∈primes z,R p/p:=by
 rw [R,prod_one_sub_ordered]
 congr 1
 refine sumCongr rfl fun p hp↦?_
 rw [zz6v hp,R,div_eq_inv_mul]
end primes
def sievePrimes (lo:Bool) (y z:ℝ):Fs ℕ:=
 (primes z).filter fun p↦lo=true∨(p:ℝ)^3<y
def weights (lo:Bool) (y z:ℝ):Fs ℕ:=
 insert 1 ((sievePrimes lo y z).attach.biUnion fun p↦
   (weights (!lo) (y/p.1) p.1).image (p.1*·))
termination_by ⌈z⌉₊
decreasing_by
 rw [Nat.ceil_natCast]
 exact zz52 (memFilter.1 p.2).1
variable {lo:Bool} {y z:ℝ} {p d:ℕ}
lemma zz0l:
   p∈sievePrimes lo y z↔p∈primes z∧(lo=true∨(p:ℝ)^3<y):=
 memFilter
@[simp] lemma zz0s:sievePrimes true y z=primes z:=by
 simp [sievePrimes]
lemma zz63:
   sievePrimes false y z=(primes z).filter fun p:ℕ↦(p:ℝ)^3<y:=by
 simp [sievePrimes]
lemma zz01:sievePrimes lo y z⊆primes z:=
 filter_subset _ _
lemma weights_eq (lo:Bool) (y z:ℝ):
   weights lo y z=insert 1 ((sievePrimes lo y z).biUnion fun p↦
     (weights (!lo) (y/p) p).image (p*·)):=by
 rw [weights]
 ext d
 simp
lemma mem_weights:d∈weights lo y z↔
   d=1∨∃ p∈sievePrimes lo y z,∃ e∈weights (!lo) (y/p) p,d=p*e:=by
 rw [weights_eq]
 simp [eq_comm (a:=d)]
lemma zz0k (hd:d∈weights lo y z):
   Squarefree d∧d.primeFactors⊆primes z:=by
 induction z using zz3p generalizing lo y d with
 | h z ih=>
   rcases mem_weights.1 hd with rfl | ⟨p,hp,e,he,rfl⟩
   · simp
   have hpz:=zz01 hp
   have hpp:=zz00 hpz
   obtain ⟨hse,hpe⟩:=ih p hpz he
   have hne:¬ p∣e:=fun h↦
     zz2i (hpe (Nat.mem_primeFactors.2 ⟨hpp,h,hse.ne_zero⟩))
   refine ⟨Nat.squarefree_mul_iff.2 ⟨(Nat.Prime.coprime_iff_not_dvd hpp).2 hne,
     hpp.squarefree,hse⟩,?_⟩
   rw [Nat.primeFactors_mul hpp.ne_zero hse.ne_zero,hpp.primeFactors]
   exact union_subset (singleton_subset_iff.2 hpz) (hpe.trans (zz0p hpz))
lemma zz08 (hd:d∈weights lo y z):Squarefree d:=
 (zz0k hd).1
lemma zz06 (hd:d∈weights lo y z):
   d.primeFactors⊆primes z:=
 (zz0k hd).2
lemma zz2r (hd:d∈weights lo y z):0<d:=
 Nat.pos_of_ne_zero (zz08 hd).ne_zero
lemma zz1h {q:ℕ} (hq:q.Prime) (hd:d∈weights lo y z)
   (hqd:q∣d):(q:ℝ)<z:=
 zz09 <| zz06 hd <|
   Nat.mem_primeFactors.2 ⟨hq,hqd,(zz2r hd).ne'⟩
lemma zz4h (hp:p.Prime) (hd:d∈weights lo y p):¬ p∣d:=
 fun h↦(lt_irrefl _) (zz1h hp hd h)
lemma zz4o (hp:p.Prime) (hd:d∈weights lo y p):
   p.Coprime d:=
 (Nat.Prime.coprime_iff_not_dvd hp).2 (zz4h hp hd)
lemma zz36 (lo:Bool) (y z:ℝ):
   (sievePrimes lo y z:Set ℕ).PairwiseDisjoint fun p↦
     (weights (!lo) (y/p) p).image (p*·):=by
 intro p hp q hq hpq
 simp only [Function.onFun]
 rw [disjoint_left]
 simp only [mem_image,not_exists,not_and]
 rintro _ ⟨d,hd,rfl⟩ e he hde
 have hp':=zz00 (zz01 hp)
 have hq':=zz00 (zz01 hq)
 have key:∀ {p q d e:ℕ},p.Prime→q.Prime→p≠q→e∈weights (!lo) (y/q) q→
     q*e=p*d→(p:ℝ)<q:=by
   intro p q d e hp hq hpq he h
   have:p∣q*e:=h ▸ dvd_mul_right p d
   rcases (Nat.Prime.dvd_mul hp).1 this with h' | h'
   · exact absurd ((Nat.prime_dvd_prime_iff_eq hp hq).1 h') hpq
   · exact zz1h hp he h'
 exact lt_asymm (key hp' hq' hpq he hde) (key hq' hp' (Ne.symm hpq) hd hde.symm)
lemma zz4w (lo:Bool) (y z:ℝ):
   1∉(sievePrimes lo y z).biUnion fun p↦
     (weights (!lo) (y/p) p).image (p*·):=by
 simp only [mem_biUnion,mem_image,not_exists,not_and]
 intro p hp d _ h
 exact (zz00 (zz01 hp)).one_lt.ne'
   (Nat.eq_one_of_mul_eq_one_right h)
lemma sum_weights {M:Type*} [AddCommMonoid M] (f:ℕ→M) (lo:Bool) (y z:ℝ):
   ∑ d∈weights lo y z,f d=
     f 1+∑ p∈sievePrimes lo y z,∑ d∈weights (!lo) (y/p) p,f (p*d):=by
 rw [weights_eq,sum_insert (zz4w lo y z),
   sum_biUnion (zz36 lo y z)]
 congr 1
 refine sumCongr rfl fun p hp↦?_
 rw [sum_image]
 intro a _ b _ h
 exact Nat.eq_of_mul_eq_mul_left (zz00 (zz01 hp)).pos h
lemma zz2b (hp:p.Prime)
   (hd:d∈weights lo y p):#(p*d).primeFactors=#d.primeFactors+1:=by
 rw [Nat.primeFactors_mul hp.ne_zero (zz2r hd).ne',hp.primeFactors,
   singleton_union,card_insert_of_notMem]
 exact fun h↦zz4h hp hd (Nat.dvd_of_mem_primeFactors h)
def weightSum (lo:Bool) (y z:ℝ):ℝ:=
 ∑ d∈weights lo y z,(μ d:ℝ)/d
lemma zz2d (hp:p.Prime) (hd:d∈weights lo y p):
   μ (p*d)=-μ d:=by
 rw [isMultiplicative_moebius.map_mul_of_coprime (zz4o hp hd),
   moebius_apply_prime hp,neg_one_mul]
lemma zza6 (lo:Bool) (y z:ℝ):
   weightSum lo y z=1-∑ p∈sievePrimes lo y z,weightSum (!lo) (y/p) p/p:=by
 rw [weightSum,sum_weights,sub_eq_add_neg,← sum_neg_distrib]
 simp only [moebius_apply_one,Int.cast_one,castOne,div_one]
 congr 1
 refine sumCongr rfl fun p hp↦?_
 have hp':=zz00 (zz01 hp)
 rw [weightSum,sum_div,← sum_neg_distrib]
 refine sumCongr rfl fun d hd↦?_
 rw [zz2d hp' hd]
 push_cast
 field_simp
def siftIndicator (z:ℝ) (m:ℕ):ℤ:=
 if ∀ p∈primes z,¬ p∣m then 1 else 0
lemma zzah (z:ℝ) (m:ℕ):0≤ siftIndicator z m:=by
 unfold siftIndicator
 split_ifs <;> norm_num
lemma zz6r (z:ℝ) (m:ℕ):
   siftIndicator z m=1-∑ p∈(primes z).filter (·∣m),siftIndicator p m:=by
 set F:=(primes z).filter (·∣m)
 rcases F.eq_empty_or_nonempty with hF | hF
 · rw [hF,sum_empty,sub_zero,siftIndicator,ite_eq_left]
   intro p hp hpm
   have:p∈F:=memFilter.2 ⟨hp,hpm⟩
   simp [hF] at this
 set p0:=F.min' hF
 have hp₀:p0∈F:=F.min'_mem hF
 have hsum:∑ p∈F,siftIndicator p m=∑ p∈F,if p=p0 then 1 else 0:=by
   refine sumCongr rfl fun p hp↦?_
   rw [siftIndicator]
   have hpz:=(memFilter.1 hp).1
   congr 1
   apply propext
   constructor
   · intro h
     refine le_antisymm ?_ (F.min'_le p hp)
     by_contra hlt
     exact h p0 (mem_primes.2 ⟨zz00 (memFilter.1 hp₀).1,
       by exact_mod_cast not_le.1 hlt⟩) (memFilter.1 hp₀).2
   · rintro rfl q hq hqm
     have hqF:q∈F:=memFilter.2 ⟨zz0p hpz hq,hqm⟩
     exact absurd (F.min'_le q hqF) (not_le.2 (by exact_mod_cast zz09 hq))
 rw [hsum,sum_ite_eq' F p0,ite_eq_left hp₀,siftIndicator,zz5h]
 · norm_num
 · push Not
   exact ⟨p0,(memFilter.1 hp₀).1,(memFilter.1 hp₀).2⟩
lemma zz2n {m:ℕ} (hm:m∣primorial z):
   siftIndicator z m=if m=1 then 1 else 0:=by
 rw [siftIndicator]
 congr 1
 apply propext
 constructor
 · intro h
   by_contra hm1
   obtain ⟨q,hq,hqm⟩:=Nat.exists_prime_and_dvd hm1
   have hqP:q∣primorial z:=hqm.trans hm
   obtain ⟨p,hp,hqp⟩:=(Prime.dvd_finsetProd_iff hq.prime _).1 hqP
   rw [(Nat.prime_dvd_prime_iff_eq hq (zz00 hp)).1 hqp] at hqm
   exact h p hp hqm
 · rintro rfl p hp h
   exact (zz00 hp).one_lt.ne' (Nat.dvd_one.1 h)
def rosserSieve (lo:Bool) (y z:ℝ) (m:ℕ):ℤ:=
 ∑ d∈(weights lo y z).filter (·∣m),μ d
lemma zz8h (lo:Bool) (y z:ℝ) (m:ℕ):
   rosserSieve lo y z m=
     1-∑ p∈(sievePrimes lo y z).filter (·∣m),rosserSieve (!lo) (y/p) p m:=by
 rw [rosserSieve,sum_filter,sum_weights,sum_filter,sub_eq_add_neg,← sum_neg_distrib]
 simp only [one_dvd,ite_true,moebius_apply_one]
 congr 1
 refine sumCongr rfl fun p hp↦?_
 have hp':=zz00 (zz01 hp)
 split_ifs with hpm
 · rw [rosserSieve,sum_filter,← sum_neg_distrib]
   refine sumCongr rfl fun d hd↦?_
   have key:p*d∣m↔d∣m:=
     ⟨fun h↦(dvd_mul_left d p).trans h,
       fun h↦Nat.Coprime.mul_dvd_of_dvd_of_dvd (zz4o hp' hd) hpm h⟩
   simp only [key,zz2d hp' hd]
   split_ifs <;> simp
 · refine sum_eq_zero fun d _↦?_
   rw [zz5h]
   exact fun h↦hpm ((dvd_mul_right p d).trans h)
lemma zz30 (y z:ℝ) (m:ℕ):
   rosserSieve true y z m≤ siftIndicator z m∧siftIndicator z m≤rosserSieve false y z m:=by
 induction z using zz3p generalizing y with
 | h z ih=>
   constructor
   · rw [zz8h,zz6r,zz0s]
     refine sub_le_sub_left (sumLeSum fun p hp↦?_) _
     exact (ih p (memFilter.1 hp).1 (y/p)).2
   · rw [zz8h,zz6r]
     refine sub_le_sub_left ?_ _
     calc ∑ p∈(sievePrimes false y z).filter (·∣m),rosserSieve (!false) (y/p) p m
         ≤∑ p∈(sievePrimes false y z).filter (·∣m),siftIndicator p m:=
           sumLeSum fun p hp↦
             (ih p (zz01 (memFilter.1 hp).1) (y/p)).1
       _≤∑ p∈(primes z).filter (·∣m),siftIndicator p m:=
           sumLeSumSubNn (filter_subset_filter _ zz01)
             fun p _ _↦zzah p m
lemma zz35 (y:ℝ) {m:ℕ} (hm:m∣primorial z):
   ∑ d∈(weights true y z).filter (·∣m),μ d≤(if m=1 then 1 else 0)∧
     (if m=1 then 1 else 0)≤∑ d∈(weights false y z).filter (·∣m),μ d:=by
 rw [← zz2n hm]
 exact zz30 y z m
def fail:Bool→ℕ→ℝ→ℝ→ℝ
 | _,0,_,_=> 0
 | true,r+1,y,z=> ∑ p∈primes z,fail false r (y/p) p/p
 | false,r+1,y,z=> ∑ p∈sievePrimes false y z,fail true r (y/p) p/p+
     ∑ p∈(primes z).filter (fun p:ℕ↦¬ (p:ℝ)^3<y),R p/p
@[simp] lemma fail_zero (lo:Bool) (y z:ℝ):fail lo 0 y z=0:=by
 cases lo <;> rfl
lemma zz0w (r:ℕ) (y z:ℝ):
   fail true (r+1) y z=∑ p∈primes z,fail false r (y/p) p/p:=rfl
lemma zz0m (r:ℕ) (y z:ℝ):
   fail false (r+1) y z=∑ p∈sievePrimes false y z,fail true r (y/p) p/p+
     ∑ p∈(primes z).filter (fun p:ℕ↦¬ (p:ℝ)^3<y),R p/p:=rfl
lemma fail_nn (lo:Bool) (r:ℕ) (y z:ℝ):0≤fail lo r y z:=by
 induction r generalizing lo y z with
 | zero=> simp
 | succ r ih=>
   cases lo
   · rw [zz0m]
     exact add_nonneg (sumNn fun p _↦divNN (ih _ _ _) p.cast_nonneg)
       (sumNn fun p _↦divNN (R_nn _) p.cast_nonneg)
   · rw [zz0w]
     exact sumNn fun p _↦divNN (ih _ _ _) p.cast_nonneg
lemma zz95 {r:ℕ} (hr:#(primes z)<r) (y:ℝ):
   fail true r y z=R z-weightSum true y z∧
     fail false r y z=weightSum false y z-R z:=by
 induction r generalizing y z with
 | zero=> simp at hr
 | succ r ih=>
   have ih':∀ p∈primes z,∀ y,fail true r y p=R p-weightSum true y p∧
       fail false r y p=weightSum false y p-R p:=fun p hp y↦
     ih ((card_lt_card (zz71 hp)).trans_le (Nat.lt_succ_iff.1 hr)) y
   constructor
   · rw [zz0w,zza6,R_eq z,zz0s]
     simp only [Bool.not_true]
     rw [sub_sub_sub_cancel_left,← sum_sub_distrib]
     refine sumCongr rfl fun p hp↦?_
     rw [(ih' p hp _).2,sub_div]
   · rw [zz0m,zza6,R_eq z,zz63,
       ← sum_filter_add_sum_filter_not (primes z) (fun p:ℕ↦(p:ℝ)^3<y)
         (fun p↦R p/p)]
     simp only [Bool.not_false,← zz63]
     have:∑ p∈sievePrimes false y z,fail true r (y/p) p/p=
         ∑ p∈sievePrimes false y z,R p/p -
           ∑ p∈sievePrimes false y z,weightSum true (y/p) p/p:=by
       rw [← sum_sub_distrib]
       refine sumCongr rfl fun p hp↦?_
       rw [(ih' p (zz01 hp) _).1,sub_div]
     rw [this]
     ring
end Sieve
end
section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace Sieve
lemma zz37 {T S:Fs ℕ} {r:ℕ} (hT:#T=r) (hS:#S=r)
   (hdown:∀ q∈S,∀ t∈T,q<t→q∈T) (i:Fin r):
   T.orderEmbOfFin hT i≤S.orderEmbOfFin hS i:=by
 by_contra h
 push Not at h
 set t:=T.orderEmbOfFin hT i
 have h1:(Iic i).map (S.orderEmbOfFin hS).toEmbedding⊆T.filter (·<t):=by
   intro u hu
   obtain ⟨j,hj,rfl⟩:=mem_map.1 hu
   have hlt:S.orderEmbOfFin hS j<t:=
     ltLeLt ((S.orderEmbOfFin hS).monotone (mem_Iic.1 hj)) h
   exact memFilter.2 ⟨hdown _ (S.orderEmbOfFin_mem hS j) t (T.orderEmbOfFin_mem hT i) hlt,hlt⟩
 have h2:T.filter (·<t)⊆(Iio i).map (T.orderEmbOfFin hT).toEmbedding:=by
   intro u hu
   obtain ⟨huT,hut⟩:=memFilter.1 hu
   have:u∈Set.range (T.orderEmbOfFin hT):=by
     rw [range_orderEmbOfFin]
     exact huT
   obtain ⟨j,rfl⟩:=this
   exact mem_map.2 ⟨j,mem_Iio.2 ((T.orderEmbOfFin hT).lt_iff_lt.1 hut),rfl⟩
 have:=card_le_card (h1.trans h2)
 simp [Fin.card_Iic,Fin.card_Iio] at this
lemma zzb3 {T S:Fs ℕ} (hcard:#S=#T)
   (hdown:∀ q∈S,∀ t∈T,q<t→q∈T):
   ∃ e:ℕ→ℕ,Set.BijOn e T S∧∀ p∈T,p≤e p:=by
 classical
 let iT:=T.orderIsoOfFin rfl
 let iS:=S.orderIsoOfFin hcard
 refine ⟨fun p↦if hp:p∈T then (iS (iT.symm ⟨p,hp⟩):ℕ) else p,⟨?_,?_,?_⟩,?_⟩
 · intro p hp
   simp only [mem_coe] at hp
   simp only [hp,dite_true,mem_coe]
   exact (iS _).2
 · intro p hp q hq hpq
   simp only [mem_coe] at hp hq
   simp only [hp,hq,dite_true] at hpq
   have:=iT.symm.injective (iS.injective (Subtype.ext hpq))
   exact congrArg Subtype.val this
 · intro q hq
   simp only [mem_coe] at hq
   refine ⟨iT (iS.symm ⟨q,hq⟩),(iT _).2,?_⟩
   simp
 · intro p hp
   simp only [hp,dite_true]
   have h1:p=T.orderEmbOfFin rfl (iT.symm ⟨p,hp⟩):=by
     rw [← coe_orderIsoOfFin_apply]
     simp [iT]
   have h2:(iS (iT.symm ⟨p,hp⟩):ℕ)=S.orderEmbOfFin hcard (iT.symm ⟨p,hp⟩):=
     coe_orderIsoOfFin_apply _ _ _
   conv_lhs=> rw [h1]
   rw [h2]
   exact zz37 rfl hcard hdown _
lemma zz29 {T A:Fs ℕ} (hA:A⊆T) (h:ℕ→ℝ):
   ∑ B∈T.powerset with A⊆B,∏ p∈B,h p=(∏ p∈A,h p)*∏ p∈T \ A,(1+h p):=by
 rw [prod_one_add,mul_sum]
 refine sum_nbij' (fun B↦B \ A) (fun C↦A∪C) ?_ ?_ ?_ ?_ ?_
 · intro B hB
   simp only [memFilter,mem_powerset] at hB ⊢
   exact sdiff_subset_sdiff hB.1 leRfl
 · intro C hC
   simp only [memFilter,mem_powerset] at hC ⊢
   exact ⟨union_subset hA (hC.trans sdiff_subset),subset_union_left⟩
 · intro B hB
   simp only [memFilter,mem_powerset] at hB
   exact union_sdiff_of_subset hB.2
 · intro C hC
   simp only [mem_powerset] at hC
   exact union_sdiff_cancel_left (disjoint_of_subset_right hC disjoint_sdiff)
 · intro B hB
   simp only [memFilter,mem_powerset] at hB
   rw [← prod_union disjoint_sdiff,union_sdiff_of_subset hB.2]
lemma zz3c (T:Fs ℕ) (g:ℕ→ℝ) (hg:∀ p∈T,g p≠0∧g p≠1)
   (w:Fs ℕ→ℝ):
   ∑ A∈T.powerset,w A/∏ p∈A,g p=
     (∏ p∈T,(1-(g p)⁻¹))*
       ∑ B∈T.powerset,(∑ A∈B.powerset,w A)/∏ p∈B,(g p-1):=by
 simp_rw [mul_sum,sum_div,mul_sum,divEqMulInv,← prod_inv_distrib]
 rw [sum_comm' (t':=T.powerset) (s':=fun A↦T.powerset.filter (A⊆·))]
 swap
 · intro B A
   simp only [mem_powerset,memFilter]
   constructor
   · rintro ⟨hB,hA⟩
     exact ⟨⟨hB,hA⟩,hA.trans hB⟩
   · rintro ⟨⟨hB,hA⟩,-⟩
     exact ⟨hB,hA⟩
 refine sumCongr rfl fun A hA↦?_
 rw [mem_powerset] at hA
 rw [← mul_sum,← mul_sum,zz29 hA,mul_left_comm]
 congr 1
 rw [← prod_sdiff hA,show ∀ a b c d:ℝ,a*b*(c*d)=c*b*(a*d) by intros;ring,
   ← prod_mul_distrib,← prod_mul_distrib]
 rw [prod_congr rfl (s₁:=T \ A) (g:=fun _↦(1:ℝ)),prod_const_one,mulOne]
 · refine prod_congr rfl fun p hp↦?_
   obtain ⟨h0,h1⟩:=hg p (hA hp)
   have:g p-1≠0:=sub_ne_zero.2 h1
   field_simp
 · intro p hp
   obtain ⟨h0,h1⟩:=hg p (sdiff_subset hp)
   have:g p-1≠0:=sub_ne_zero.2 h1
   field_simp
   ring
lemma zz6c (T:Fs ℕ) (f g:ℕ→ℝ) (hg:∀ p∈T,1<g p)
   (hgf:∀ p∈T,g p≤f p) (w:Fs ℕ→ℝ)
   (hw:∀ B⊆T,B.Nonempty→∑ A∈B.powerset,w A≤0):
   (∏ p∈T,(1-(f p)⁻¹))*
       ((∑ A∈T.powerset,w A/∏ p∈A,g p)/∏ p∈T,(1-(g p)⁻¹))≤
     ∑ A∈T.powerset,w A/∏ p∈A,f p:=by
 have hf:∀ p∈T,1<f p:=fun p hp↦(hg p hp).trans_le (hgf p hp)
 have hne:∀ {h:ℕ→ℝ},(∀ p∈T,1<h p)→∀ p∈T,h p≠0∧h p≠1:=
   fun hh p hp↦⟨(zero_lt_one.trans (hh p hp)).ne',(hh p hp).ne'⟩
 have hpos:∀ {h:ℕ→ℝ},(∀ p∈T,1<h p)→0<∏ p∈T,(1-(h p)⁻¹):=
   fun hh↦prod_pos fun p hp↦sub_pos.2 (inv_lt_one_of_one_lt₀ (hh p hp))
 rw [zz3c T g (hne hg),zz3c T f (hne hf),
   mul_div_cancel_left₀ _ (hpos hg).ne']
 refine mulMonoL (sumLeSum fun B hB↦?_) (hpos hf).le
 rw [mem_powerset] at hB
 rcases B.eq_empty_or_nonempty with rfl | hBne
 · simp
 have h0:0<∏ p∈B,(g p-1):=prod_pos fun p hp↦sub_pos.2 (hg p (hB hp))
 have h1:∏ p∈B,(g p-1)≤∏ p∈B,(f p-1):=
   prod_le_prod₀ (fun p hp↦(sub_pos.2 (hg p (hB hp))).le)
     fun p hp↦sub_le_sub_right (hgf p (hB hp)) 1
 rw [divEqMulInv,divEqMulInv]
 exact mul_le_mul_of_nonpos_left (inv_anti₀ h0 h1) (hw B hB hBne)
lemma zz44 {M:Type*} [AddCommMonoid M] (lo:Bool) (y z:ℝ)
   (F:Fs ℕ→M):
   ∑ d∈weights lo y z,F d.primeFactors=
     ∑ A∈(primes z).powerset,if ∏ p∈A,p∈weights lo y z then F A else 0:=by
 rw [← sum_filter]
 have hprime:∀ A∈(primes z).powerset,∀ p∈A,p.Prime:=fun A hA p hp↦
   zz00 (mem_powerset.1 hA hp)
 refine sum_nbij' Nat.primeFactors (fun A↦∏ p∈A,p) ?_ ?_ ?_ ?_ ?_
 · intro d hd
   refine memFilter.2 ⟨mem_powerset.2 (zz06 hd),?_⟩
   rwa [Nat.prod_primeFactors_of_squarefree (zz08 hd)]
 · intro A hA
   exact (memFilter.1 hA).2
 · intro d hd
   exact Nat.prod_primeFactors_of_squarefree (zz08 hd)
 · intro A hA
   exact Nat.primeFactors_prod (hprime A (memFilter.1 hA).1)
 · intro d _
   rfl
lemma sum_weights_eq_sum_powerset' {M:Type*} [AddCommMonoid M] (lo:Bool) (y z:ℝ)
   (G:ℕ→M):
   ∑ d∈weights lo y z,G d=
     ∑ A∈(primes z).powerset,
       if ∏ p∈A,p∈weights lo y z then G (∏ p∈A,p) else 0:=by
 rw [← zz44 lo y z (fun A↦G (∏ p∈A,p))]
 refine sumCongr rfl fun d hd↦?_
 rw [Nat.prod_primeFactors_of_squarefree (zz08 hd)]
def rosserWeight (y z:ℝ) (A:Fs ℕ):ℝ:=
 if ∏ p∈A,p∈weights true y z then (μ (∏ p∈A,p):ℝ) else 0
lemma zz2v (y z:ℝ) (F:ℕ→ℝ):
   ∑ d∈weights true y z,(μ d:ℝ)*F d=
     ∑ A∈(primes z).powerset,rosserWeight y z A*F (∏ p∈A,p):=by
 rw [sum_weights_eq_sum_powerset']
 refine sumCongr rfl fun A _↦?_
 rw [rosserWeight]
 split_ifs <;> simp
lemma zz3k (y z:ℝ):
   weightSum true y z=
     ∑ A∈(primes z).powerset,rosserWeight y z A/∏ p∈A,(p:ℝ):=by
 have:=zz2v y z (fun d↦(d:ℝ)⁻¹)
 simp only [Nat.cast_prod] at this
 simp_rw [weightSum,divEqMulInv]
 exact this
lemma zz6a (y z:ℝ):
   ∑ A∈(primes z).powerset,|rosserWeight y z A|≤#(weights true y z):=by
 have:∑ A∈(primes z).powerset,|rosserWeight y z A|=
     ∑ d∈weights true y z,|(μ d:ℝ)|:=by
   rw [sum_weights_eq_sum_powerset']
   refine sumCongr rfl fun A _↦?_
   rw [rosserWeight]
   split_ifs <;> simp
 rw [this,card_eq_sum_ones,Nat.cast_sum,castOne]
 refine sumLeSum fun d _↦?_
 exact_mod_cast abs_moebius_le_one
lemma zz5p {A B:Fs ℕ} (hA:∀ p∈A,p.Prime)
   (hB:∀ p∈B,p.Prime):∏ p∈A,p∣∏ p∈B,p↔A⊆B:=by
 refine ⟨fun h↦?_,fun h↦prod_dvd_prod_of_subset _ _ _ h⟩
 have:=Nat.primeFactors_mono h (prod_ne_zero_iff.2 fun p hp↦(hB p hp).ne_zero)
 rwa [Nat.primeFactors_prod hA,Nat.primeFactors_prod hB] at this
lemma zz1c (y:ℝ) {z:ℝ} {B:Fs ℕ} (hB:B⊆primes z):
   ∑ A∈B.powerset,rosserWeight y z A≤ if B=∅ then 1 else 0:=by
 have hBp:∀ p∈B,p.Prime:=fun p hp↦zz00 (hB hp)
 have h1:∑ A∈B.powerset,rosserWeight y z A=
     ∑ A∈(primes z).powerset,
       rosserWeight y z A*(if ∏ p∈A,p∣∏ p∈B,p then 1 else 0):=by
   have:B.powerset=(primes z).powerset.filter (·⊆B):=by
     ext A
     simp only [mem_powerset,memFilter]
     exact ⟨fun h↦⟨h.trans hB,h⟩,fun h↦h.2⟩
   rw [this,sum_filter]
   refine sumCongr rfl fun A hA↦?_
   simp only [zz5p (fun p hp↦zz00 (mem_powerset.1 hA hp))
     hBp]
   split_ifs <;> simp
 have h2:∑ A∈(primes z).powerset,
       rosserWeight y z A*(if ∏ p∈A,p∣∏ p∈B,p then 1 else 0)=
     ((∑ d∈(weights true y z).filter (·∣∏ p∈B,p),μ d:ℤ):ℝ):=by
   rw [← zz2v y z (fun d↦if d∣∏ p∈B,p then 1 else 0),sum_filter,
     Int.cast_sum]
   refine sumCongr rfl fun d _↦?_
   split_ifs <;> simp
 have h3:=(zz35 (z:=z) y
   (prod_dvd_prod_of_subset _ _ _ hB:∏ p∈B,p∣primorial z)).1
 have h4:(∏ p∈B,p=1)↔B=∅:=by
   constructor
   · intro h
     have:=Nat.primeFactors_prod hBp
     rw [h,Nat.primeFactors_one] at this
     exact this.symm
   · rintro rfl
     simp
 rw [h1,h2]
 simp only [h4] at h3
 exact_mod_cast h3
lemma zz4z (x:ℤ) (X:ℕ) {d:ℕ} (hd:0<d):
   |(#((range X).filter fun k:ℕ↦(d:ℤ)∣x+k):ℝ)-X/d|≤1:=by
 have hcard:#((range X).filter fun k:ℕ↦(d:ℤ)∣x+k)=
     #((Ico x (x+X)).filter ((d:ℤ)∣·)):=by
   refine card_nbij' (fun k↦x+k) (fun t↦(t-x).toNat) ?_ ?_ ?_ ?_
   · intro k hk
     simp only [coe_filter,memRange,memPred,memIco] at hk ⊢
     exact ⟨⟨natAr,natAr⟩,hk.2⟩
   · intro t ht
     simp only [coe_filter,memRange,memPred,memIco] at ht ⊢
     refine ⟨natAr,?_⟩
     rw [Int.toNat_of_nonneg natAr]
     simpa using ht.2
   · intro k _
     simp
   · intro t ht
     simp only [coe_filter,memPred,memIco] at ht
     simp only
     omega
 have h:=Int.Ico_filter_dvd_card x (x+X) (r:=d) (by exact_mod_cast hd)
 set u:ℚ:=x/(d:ℤ)
 set v:ℚ:=(x+X:ℤ)/(d:ℤ)
 have hdq:(0:ℚ)<(d:ℤ):=mod_cast hd
 have hvu:v=u+X/d:=by
   simp only [v,u]
   push_cast
   ring
 have hX:(0:ℚ)≤X/d:=posR
 have hle:⌈u⌉≤⌈v⌉:=Int.ceil_mono (by rw [hvu];linarith)
 rw [maxEqL (subNn.2 hle)] at h
 have hq:|((⌈v⌉-⌈u⌉:ℤ):ℚ)-X/d|≤1:=by
   have h1:=Int.le_ceil v
   have h2:=Int.ceil_lt_add_one v
   have h3:=Int.le_ceil u
   have h4:=Int.ceil_lt_add_one u
   rw [abs_le]
   push_cast
   constructor <;> linarith
 rw [hcard]
 have:(#((Ico x (x+X)).filter ((d:ℤ)∣·)):ℝ)=((⌈v⌉-⌈u⌉:ℤ):ℝ):=by
   exact_mod_cast h
 rw [this]
 have hq':=(Rat.cast_le (K:=ℝ)).2 hq
 push_cast at hq' ⊢
 exact hq'
variable {z:ℝ}
lemma zz7f (y:ℝ) {S:Fs ℕ} {e:ℕ→ℕ}
   (he:Set.BijOn e (primes z) S) (hle:∀ p∈primes z,p≤e p)
   (hS:∀ q∈S,q.Prime) (x:ℤ) (X:ℕ):
   (X:ℝ)*(∏ q∈S,(1-(q:ℝ)⁻¹))*(weightSum true y z/R z) -
       #(weights true y z)≤
     #((range X).filter fun k:ℕ↦∀ q∈S,¬ (q:ℤ)∣x+k):=by
 set T:=primes z
 set w:=rosserWeight y z
 set n:Fs ℕ→ℕ:=fun A↦∏ p∈A,e p
 have heS:∀ p∈T,e p∈S:=fun p hp↦he.mapsTo hp
 have hePrime:∀ p∈T,(e p).Prime:=fun p hp↦hS _ (heS p hp)
 have hn:∀ A∈T.powerset,0<n A:=fun A hA↦
   prod_pos fun p hp↦(hePrime p (mem_powerset.1 hA hp)).pos
 have ha:∀ k:ℕ,∑ A∈T.powerset,w A*(if (n A:ℤ)∣x+k then 1 else 0)≤
     if ∀ q∈S,¬ (q:ℤ)∣x+k then 1 else 0:=by
   intro k
   set B:=T.filter fun p↦(e p:ℤ)∣x+k
   have hB:B⊆T:=filter_subset _ _
   have h1:∀ A∈T.powerset,((n A:ℤ)∣x+k↔A⊆B):=by
     intro A hA
     rw [mem_powerset] at hA
     constructor
     · intro h p hp
       refine memFilter.2 ⟨hA hp,(Int.natCast_dvd_natCast.2 ?_).trans h⟩
       exact dvd_prod_of_mem _ hp
     · intro h
       simp only [n,Nat.cast_prod]
       refine prod_dvd_of_coprime ?_ fun p hp↦(memFilter.1 (h hp)).2
       intro p hp q hq hpq
       refine Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes (hePrime p (hA hp))
         (hePrime q (hA hq))).2 fun h'↦hpq (he.injOn (hA hp) (hA hq) h'))
   have h2:B=∅↔∀ q∈S,¬ (q:ℤ)∣x+k:=by
     rw [filter_eq_empty_iff]
     constructor
     · intro h q hq hqk
       obtain ⟨p,hp,rfl⟩:=he.surjOn hq
       exact h hp hqk
     · intro h p hp
       exact h _ (heS p hp)
   have h3:B.powerset=T.powerset.filter (·⊆B):=by
     ext A
     simp only [mem_powerset,memFilter]
     exact ⟨fun h↦⟨h.trans hB,h⟩,fun h↦h.2⟩
   calc ∑ A∈T.powerset,w A*(if (n A:ℤ)∣x+k then 1 else 0)
       =∑ A∈B.powerset,w A:=by
         rw [h3,sum_filter]
         refine sumCongr rfl fun A hA↦?_
         simp only [h1 A hA]
         split_ifs <;> simp
     _≤ if B=∅ then 1 else 0:=zz1c y hB
     _=_:=by simp only [h2]
 have hb:∑ A∈T.powerset,w A*#((range X).filter fun k:ℕ↦(n A:ℤ)∣x+k)≤
     #((range X).filter fun k:ℕ↦∀ q∈S,¬ (q:ℤ)∣x+k):=by
   simp_rw [natCast_card_filter,mul_sum]
   rw [sum_comm]
   exact sumLeSum fun k _↦ha k
 have hc:∀ A∈T.powerset,w A*X/n A-|w A|≤
     w A*#((range X).filter fun k:ℕ↦(n A:ℤ)∣x+k):=by
   intro A hA
   have h:=zz4z x X (hn A hA)
   have h':|w A*(#((range X).filter fun k:ℕ↦(n A:ℤ)∣x+k)-X/n A)|≤|w A|:=by
     rw [abs_mul]
     exact mul_le_of_le_one_right (abs_nonneg _) h
   have:=neg_abs_le (w A*(#((range X).filter fun k:ℕ↦(n A:ℤ)∣x+k)-X/n A))
   rw [mul_div_assoc]
   linarith [mul_sub (w A) (#((range X).filter fun k:ℕ↦(n A:ℤ)∣x+k):ℝ) (X/n A)]
 have hd:(X:ℝ)*(∏ q∈S,(1-(q:ℝ)⁻¹))*(weightSum true y z/R z)≤
     ∑ A∈T.powerset,w A*X/n A:=by
   have hprodS:∏ q∈S,(1-(q:ℝ)⁻¹)=∏ p∈T,(1-(e p:ℝ)⁻¹):=
     (prod_nbij e heS he.injOn he.surjOn fun p _↦rfl).symm
   have hmain:=zz6c T (fun p↦(e p:ℝ)) (fun p↦(p:ℝ))
     (fun p hp↦by exact_mod_cast (zz00 hp).one_lt)
     (fun p hp↦by exact_mod_cast hle p hp) w
     (fun B hB hBne↦by
       simpa [hBne.ne_empty] using zz1c y hB)
   rw [← zz3k] at hmain
   simp_rw [mul_div_right_comm _ (X:ℝ),← sum_mul,mulComm _ (X:ℝ)]
   rw [mulAssoc,hprodS]
   refine mulMonoL ?_ (castNn X)
   simpa [n,R,T] using hmain
 have he':=zz6a y z
 have hsum:∑ A∈T.powerset,w A*X/n A-∑ A∈T.powerset,|w A|≤
     ∑ A∈T.powerset,w A*#((range X).filter fun k:ℕ↦(n A:ℤ)∣x+k):=by
   rw [← sum_sub_distrib]
   exact sumLeSum hc
 linarith
lemma zz75 {S:Fs ℕ} (hS:∀ q∈S,q.Prime)
   (hcard:#S=#(primes z)):
   ∃ e:ℕ→ℕ,Set.BijOn e (primes z) S∧∀ p∈primes z,p≤e p:=
 zzb3 hcard fun q hq _ ht hqt↦
   mem_primes.2 ⟨hS q hq,(Nat.cast_lt.2 hqt).trans (zz09 ht)⟩
lemma zzcs (y:ℝ) {S:Fs ℕ} (hS:∀ q∈S,q.Prime)
   (hcard:#S=#(primes z)) (x:ℤ) (X:ℕ):
   (X:ℝ)*(∏ q∈S,(1-(q:ℝ)⁻¹))*(weightSum true y z/R z) -
       #(weights true y z)≤
     #((range X).filter fun k:ℕ↦∀ q∈S,¬ (q:ℤ)∣x+k):=by
 obtain ⟨e,he,hle⟩:=zz75 hS hcard
 exact zz7f y he hle hS x X
end Sieve
end
section
open Real Set MeasureTheory intervalIntegral
namespace Sieve
lemma g_two_def (s:ℝ):g 2 s=gTwo (max 2 (min s 4)):=rfl
lemma g_add_three (n:ℕ) (s:ℝ):
   g (n+3) s=∫ t in max s (gLower (n+3))..((n:ℝ)+5),shiftKernel (g (n+2)) t:=rfl
lemma zz4s (i:ℕ):gLower i≤3:=by
 unfold gLower;split_ifs <;> norm_num
lemma zz4c (i:ℕ):2≤gLower i:=by
 unfold gLower;split_ifs <;> norm_num
lemma gLower_even {i:ℕ} (hi:Even i):gLower i=2:=by simp [gLower,hi]
lemma gLower_odd {i:ℕ} (hi:¬ Even i):gLower i=3:=by simp [gLower,hi]
lemma zz0o (h:ℝ→ℝ) {t:ℝ} (ht:2≤t):
   shiftKernel h t=h (t-1)/(t-1):=by
 rw [shiftKernel,maxEqL arith]
lemma zz18 {h:ℝ→ℝ} (hh:Cont h):Cont (shiftKernel h):=
 (hh.comp (contSubR 1)).div ((contSubR 1).max contConst)
   fun _=> (ltLtLe one_pos (leMaxR _ _)).ne'
lemma zz8g {h:ℝ→ℝ} (hh:∀ s,0≤h s) (t:ℝ):0≤ shiftKernel h t:=
 divNN (hh _) (leTrans zero_le_one (leMaxR _ _))
lemma zz97 {k:ℝ→ℝ} (hk:Cont k) (b:ℝ):
   Cont fun u=> ∫ t in u..b,k t:=by
 have:(fun u=> ∫ t in u..b,k t)=fun u=> -∫ t in b..u,k t:=by
   funext u;exact integral_symm _ _
 rw [this]
 exact (continuous_primitive (fun _ _=> hk.intervalIntegrable _ _) b).neg
lemma zz3r:gTwo 4=0:=by norm_num [gTwo]
lemma gTwoFormula_contOn:ContOn gTwo (Icc 2 4):=by
 unfold gTwo
 refine ContinuousOn.sub (ContinuousOn.add (contOnConst.mul ?_) contOnId)
   contOnConst
 refine ContinuousOn.log (contOnConst.div (contOnId.sub contOnConst) ?_) ?_
 · intro x hx;have:=hx.1;linarith
 · intro x hx;have:=hx.1;exact div_ne_zero numR arith
lemma zz2j {u v:ℝ} (hu:2≤u) (huv:u≤v) (hv:v≤4):
   (v-u)*(4-v)/(v-1)≤gTwo u-gTwo v∧
     (u<v→0<gTwo u-gTwo v):=by
 have hu1:0<u-1:=arith
 have hv1:0<v-1:=arith
 have hlog:gTwo u-gTwo v=3*(-ln ((u-1)/(v-1)))-(v-u):=by
   simp only [gTwo]
   rw [log_div numR hu1.ne',log_div numR hv1.ne',
     log_div hu1.ne' hv1.ne']
   ring
 have key:1-(u-1)/(v-1)≤-ln ((u-1)/(v-1)):=by
   linarith [logSubOne (div_pos hu1 hv1),log_inv ((u-1)/(v-1)),
     show ((u-1)/(v-1))⁻¹=(v-1)/(u-1) from inv_div _ _]
 have h1:1-(u-1)/(v-1)=(v-u)/(v-1):=by field_simp;ring
 refine ⟨?_,fun huv'=> ?_⟩
 · rw [hlog]
   have:(v-u)*(4-v)/(v-1)=3*((v-u)/(v-1))-(v-u):=by
     field_simp;ring
   rw [this];linarith
 · rw [hlog]
   have hne:(u-1)/(v-1)≠1:=by
     rw [Ne,div_eq_one_iff_eq hv1.ne'];linarith
   have key':1-(u-1)/(v-1)< -ln ((u-1)/(v-1)):=by
     have:=log_lt_sub_one_of_pos (div_pos hu1 hv1) hne
     linarith
   have:(v-u)≤3*((v-u)/(v-1)):=by
     rw [mul_div_assoc',leDiv hv1];nlinarith
   linarith
lemma zzbq {u:ℝ} (hu:2≤u) (hu4:u≤4):0≤gTwo u:=by
 have:=(zz2j hu hu4 leRfl).1
 rw [zz3r] at this
 simpa using this
lemma zzb0 {u:ℝ} (hu:2≤u) (hu4:u<4):0<gTwo u:=by
 have:=(zz2j hu hu4.le leRfl).2 hu4
 rwa [zz3r,sub_zero] at this
lemma g_two_eq {s:ℝ} (hs:s∈Icc (2:ℝ) 4):g 2 s=3*ln (3/(s-1))+s-4:=by
 rw [g_two_def,minEqL hs.2,maxEqR hs.1];rfl
lemma zz17 {s:ℝ} (hs:4≤ s):g 2 s=0:=by
 rw [g_two_def,min_eq_right hs,maxEqR numR,zz3r]
lemma zz3h (i:ℕ) {s:ℝ} (hs:s≤gLower i):g i s=g i (gLower i):=by
 match i with
 | 0=> rfl
 | 1=> rfl
 | 2=>
   have h2:gLower 2=2:=gLower_even even_two
   rw [h2] at hs ⊢
   rw [g_two_def,g_two_def,minEqL (hs.trans numR),maxEqL hs]
   norm_num
 | n+3=> rw [g_add_three,g_add_three,maxEqR hs,max_self]
lemma zz8l (n:ℕ) {s:ℝ} (hs:gLower (n+3)≤ s):
   g (n+3) s=∫ t in s..((n:ℝ)+5),g (n+2) (t-1)/(t-1):=by
 rw [g_add_three,maxEqL hs]
 refine intCongr fun t ht=> zz0o _ ?_
 have:=zz4c (n+3)
 rcases leTotal s ((n:ℝ)+5) with h | h
 · rw [uIccLe h] at ht;linarith [ht.1]
 · rw [uIcc_of_ge h] at ht;linarith [ht.1,n.cast_nonneg (α:=ℝ)]
lemma cont_g:∀ i,Cont (g i)
 | 0=> contConst
 | 1=> contConst
 | 2=> by
   have:g 2=gTwo ∘ fun s=> max 2 (min s 4):=rfl
   rw [this]
   exact gTwoFormula_contOn.comp_continuous
     (contConst.max (contId.min contConst))
     fun s=> ⟨leMaxL _ _,max_le numR (minLeR _ _)⟩
 | n+3=> by
   have:g (n+3)=(fun u=> ∫ t in u..((n:ℝ)+5),shiftKernel (g (n+2)) t) ∘
       fun s=> max s (gLower (n+3)):=rfl
   rw [this]
   exact (zz97 (zz18 (cont_g (n+2))) _).comp
     (contId.max contConst)
lemma zz1l:∀ (i:ℕ) {s:ℝ},(i:ℝ)+2≤ s→ g i s=0
 | 0,_,_=> rfl
 | 1,_,_=> rfl
 | 2,_,hs=> zz17 (by norm_num at hs ⊢;linarith)
 | n+3,s,hs=> by
   push_cast at hs
   have hc:gLower (n+3)≤ s:=(zz4s _).trans (by linarith [n.cast_nonneg (α:=ℝ)])
   rw [g_add_three,maxEqL hc,intCongr (g:=fun _=> (0:ℝ)),
     intervalIntegral.integral_zero]
   intro t ht
   rw [uIcc_of_ge arith] at ht
   simp only [shiftKernel]
   rw [zz1l (n+2) (by push_cast;linarith [ht.1]),zero_div]
lemma g_nn:∀ (i:ℕ) (s:ℝ),0≤g i s
 | 0,_=> leRfl
 | 1,_=> leRfl
 | 2,_=> zzbq (leMaxL _ _) (max_le numR (minLeR _ _))
 | n+3,s=> by
   rcases le_or_gt ((n:ℝ)+5) s with hs | hs
   · rw [zz1l (n+3) (by push_cast;linarith)]
   · rw [g_add_three]
     exact intNn
       (max_le hs.le (by linarith [zz4s (n+3),n.cast_nonneg (α:=ℝ)]))
       fun t _=> zz8g (g_nn (n+2)) t
lemma g_pos:∀ (i:ℕ),2≤ i→∀ {s:ℝ},s< i+2→0<g i s
 | 0,h,_,_=> by omega
 | 1,h,_,_=> by omega
 | 2,_,s,hs=> by
   norm_num at hs
   exact zzb0 (leMaxL _ _) (max_lt numR ((minLeL _ _).trans_lt hs))
 | n+3,_,s,hs=> by
   push_cast at hs
   rw [g_add_three]
   have hc:=zz4s (n+3)
   have hn:=n.cast_nonneg (α:=ℝ)
   refine intervalIntegral_pos_of_pos_on
     ((zz18 (cont_g _)).intervalIntegrable _ _) (fun t ht=> ?_)
     (max_lt arith arith)
   have ht1:max s (gLower (n+3))<t:=ht.1
   have ht2:t<(n:ℝ)+5:=ht.2
   have h3:2≤t:=by linarith [leMaxR s (gLower (n+3)),zz4c (n+3)]
   rw [zz0o _ h3]
   exact div_pos (g_pos (n+2) natAr (by push_cast;linarith)) arith
lemma g_anti:∀ i,Antitone (g i)
 | 0=> antitone_const
 | 1=> antitone_const
 | 2=> fun u v huv=> by
   rw [g_two_def,g_two_def]
   have h:=(zz2j (leMaxL 2 (min u 4))
     (max_le_max leRfl (min_le_min huv leRfl)) (max_le numR (minLeR v 4))).1
   have h1:0≤ max 2 (min v 4)-max 2 (min u 4):=
     subNn.2 (max_le_max leRfl (min_le_min huv leRfl))
   have h2:0≤4-max 2 (min v 4):=subNn.2 (max_le numR (minLeR v 4))
   have h3:0≤ max 2 (min v 4)-1:=by linarith [leMaxL 2 (min v 4)]
   linarith [divNN (mulNN h1 h2) h3]
 | n+3=> fun u v huv=> by
   rw [g_add_three,g_add_three]
   have hk:=zz18 (cont_g (n+2))
   rw [← intAddAdjacentIntervals (hk.intervalIntegrable (max u (gLower (n+3)))
     (max v (gLower (n+3)))) (hk.intervalIntegrable _ _)]
   have:0≤∫ t in max u (gLower (n+3))..max v (gLower (n+3)),shiftKernel (g (n+2)) t:=
     intNn (max_le_max huv leRfl) fun t _=> zz8g (g_nn (n+2)) t
   linarith
lemma zzaz (n:ℕ) {u v:ℝ} (hu:gLower (n+3)≤u) (hv:gLower (n+3)≤v):
   g (n+3) u-g (n+3) v=∫ t in u..v,shiftKernel (g (n+2)) t:=by
 have hk:=zz18 (cont_g (n+2))
 rw [g_add_three,g_add_three,maxEqL hu,maxEqL hv,
   ← intAddAdjacentIntervals (hk.intervalIntegrable u v) (hk.intervalIntegrable v _)]
 ring
lemma zz0b {h:ℝ→ℝ} {s b:ℝ} (hsb:s≤b)
   (hint:IntegrableOn h (Ioc s b)) (hz:∀ t,b≤t→h t=0):
   IntegrableOn h (Ioi s)∧∫ t in Ioi s,h t=∫ t in s..b,h t:=by
 have hI:IntegrableOn h (Ioi b):=
   integrableOn_zero.congr_fun (fun t ht=> (hz t (leLt ht)).symm) measIoi
 have hI':IntegrableOn h (Ioi s):=by
   rw [← Ioc_union_Ioi_eq_Ioi hsb];exact hint.union hI
 refine ⟨hI',?_⟩
 have:=integral_Ioi_sub_Ioi hI' hsb
 rwa [setIntegral_eq_zero_of_forall_eq_zero (t:=Ioi b) (fun t ht=> hz t (leLt ht)),
   sub_zero] at this
lemma zz53 (n:ℕ) {s:ℝ} (hs:gLower (n+3)≤ s):
   IntegrableOn (fun t=> g (n+2) (t-1)/(t-1)) (Ioi s)∧
     g (n+3) s=∫ t in Ioi s,g (n+2) (t-1)/(t-1):=by
 have h2:=zz4c (n+3)
 have hz:∀ t,(n:ℝ)+5≤t→ g (n+2) (t-1)/(t-1)=0:=fun t ht=> by
   rw [zz1l (n+2) (by push_cast;linarith),zero_div]
 rcases le_or_gt s ((n:ℝ)+5) with hsb | hsb
 · have hcont:ContOn (fun t=> g (n+2) (t-1)/(t-1)) (Icc s ((n:ℝ)+5)):=
     (zz18 (cont_g (n+2))).continuousOn.congr
       fun t ht=> (zz0o _ (by linarith [ht.1])).symm
   obtain ⟨hI,hEq⟩:=zz0b hsb
     ((hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self) hz
   exact ⟨hI,by rw [hEq,zz8l n hs]⟩
 · obtain ⟨hI,hEq⟩:=zz0b leRfl (by simp) fun t ht=> hz t arith
   refine ⟨hI,?_⟩
   rw [hEq,integral_same,zz1l (n+3) (by push_cast;linarith)]
lemma zzc9 (m:ℕ):¬ Even (2*m+3):=by
 rw [Nat.not_even_iff_odd];exact ⟨m+1,ringR⟩
lemma even_even4 (m:ℕ):Even (2*m+4):=⟨m+2,ringR⟩
lemma zz9m (n:ℕ) {s:ℝ} (hs:s≤2):g (2*n+2) s=g (2*n+2) 2:=by
 have h:gLower (2*n+2)=2:=gLower_even ⟨n+1,ringR⟩
 rw [zz3h _ (h ▸ hs),h]
end Sieve
end
section
open Real Set MeasureTheory intervalIntegral
namespace Sieve
lemma zz5w:ln 3-ln 2<5/12:=by
 have h1:=log_three_lt_d9
 have h2:=log_two_gt_d9
 norm_num at h1 h2 ⊢
 linarith
lemma zz3q:1<ln 3:=by
 have:=log_three_gt_d9;norm_num at this ⊢;linarith
lemma zzcd:exp 1^2<2+6*ln 3:=by
 have h1:=exp_one_lt_d9
 have h0:=expPos 1
 have h3:=zz3q
 norm_num at h1
 nlinarith
lemma zz5u {u v:ℝ} (hu:1≤u) (huv:u≤v):
   v*exp (-v)≤u*exp (-u):=by
 have h1:v≤u*exp (v-u):=by
   have:=add_one_le_exp (v-u)
   nlinarith
 have h2:exp (-u)=exp (v-u)*exp (-v):=by rw [← expAdd];ring_nf
 rw [h2]
 have:=expPos (-v)
 nlinarith
def psi (s:ℝ):ℝ:=s⁻¹*exp (s-3)*(1+3*ln (3/(s-1)))
lemma psi_two:psi 2=(1+3*ln 3)/(2*exp 1):=by
 have:exp ((2:ℝ)-3)=(exp 1)⁻¹:=by rw [← exp_neg];norm_num
 rw [psi,this];norm_num;field_simp
lemma zzc8 {x:ℝ} (hx:2<x):
   (x-1)*(1+3*ln (3/(x-1)))≤3*x/(x-1):=by
 set y:=x-1 with hy
 have hy0:0<y:=arith
 have hx':x=y+1:=ringR
 rw [hx']
 have hlog:ln (2/y)≤2/y-1:=logSubOne posR
 rw [log_div numR hy0.ne'] at hlog
 have hL:1+3*ln (3/y)≤-3/4+6/y:=by
   rw [log_div numR hy0.ne']
   have:6/y=3*(2/y):=ringR
   linarith [zz5w]
 have h6:y*(6/y)=6:=by field_simp
 have:y*(1+3*ln (3/y))≤-3/4*y+6:=by
   have:=mulMonoL hL hy0.le
   rw [mul_add y (-3/4),h6] at this;linarith
 rw [leDiv hy0]
 nlinarith [sqNN (y-2)]
lemma derivAt_psi {x:ℝ} (hx:1<x):
   DerivAt psi
     (exp (x-3)*((x-1)*(1+3*ln (3/(x-1)))-3*x/(x-1))/
       x^2) x:=by
 have hx0:x≠0:=posR
 have hx1:x-1≠0:=arith
 have h3:(3:ℝ)/(x-1)≠0:=div_ne_zero numR hx1
 have h:=(((hasDerivAt_id' x).inv hx0).mul ((hasDerivAt_id' x).sub_const 3).exp).mul
   ((((hasDerivAt_const x (3:ℝ)).div ((hasDerivAt_id' x).sub_const 1) hx1).log h3).const_mul
     3 |>.const_add 1)
 convert h using 1 <;> (try with_reducible_and_instances rfl)
 · funext s;simp [psi]
 · simp only [Pi.div_apply,Pi.inv_apply,Pi.mul_apply]
   field_simp
   ring
lemma zzbi {s:ℝ} (hs:s∈Icc (2:ℝ) 4):psi s≤psi 2:=by
 have hanti:AntitoneOn psi (Icc 2 4):=by
   refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 2 4)
     (f':=fun x=> exp (x-3)*((x-1)*(1+3*ln (3/(x-1)))-3*x/(x-1))/
       x^2) ?_ ?_ ?_
   · intro x hx
     exact (derivAt_psi (by linarith [hx.1])).continuousAt.continuousWithinAt
   · intro x hx
     rw [interior_Icc] at hx
     exact (derivAt_psi (by linarith [hx.1])).hasDerivWithinAt
   · intro x hx
     rw [interior_Icc] at hx
     have hx1:0<x-1:=by linarith [hx.1]
     refine div_nonpos_of_nonpos_of_nonneg
       (mulNpNnNp (expPos _).le (sub_nonpos.2 (zzc8 hx.1)))
       posR
 exact hanti ⟨leRfl,numR⟩ hs hs.1
def gLead:ℝ:=sSup ((fun s=> g 2 s*s⁻¹*exp s) '' Icc 2 4)
def gRat:ℝ:=(1+3*ln 3)/6
lemma gRatio_eq:gRat=exp 1/3*psi 2:=by
 rw [psi_two,gRat];field_simp;ring
lemma gRatio_lt:gRat<0.72:=by
 have:=log_three_lt_d9
 rw [gRat];norm_num at this ⊢;linarith
lemma gRatio_pos:0<gRat:=by
 rw [gRat];have:=zz3q;positivity
lemma zz4e:gRat<1:=gRatio_lt.trans numR
lemma zzbv:BddAbove ((fun s=> g 2 s*s⁻¹*exp s) '' Icc 2 4):=
 isCompact_Icc.bddAbove_image <|
   (((cont_g 2).continuousOn.mul (continuousOn_inv₀.mono fun x hx=> by
     simp only [mem_compl_iff,memSingIff];linarith [hx.1])).mul
     continuous_exp.continuousOn)
lemma le_gLead {s:ℝ} (hs:s∈Icc (2:ℝ) 4):g 2 s*s⁻¹*exp s≤gLead:=
 le_csSup zzbv (mem_image_of_mem _ hs)
lemma gLead_nn:0≤gLead:=by
 refine leTrans ?_ (le_gLead (s:=2) ⟨leRfl,numR⟩)
 have:=g_nn 2 2
 positivity
lemma zz9v {h:ℝ→ℝ} (hh:Cont h) {C s b:ℝ} (hC:0≤C)
   (hs:2≤ s) (hsb:s≤b) (hb:∀ u,s-1≤u→h u≤C*u*exp (-u)):
   ∫ t in s..b,h (t-1)/(t-1)≤C*exp (1-s):=by
 have hint1:IntervalIntegrable (fun t=> h (t-1)/(t-1)) volume s b:=by
   refine intgOn ?_
   rw [uIccLe hsb]
   exact (hh.comp (contSubR 1)).continuousOn.div
     (contSubR 1).continuousOn fun t ht=> by linarith [ht.1]
 have hcont:Cont fun t:ℝ=> C*exp (1-t):=
   contConst.mul (continuous_exp.comp (contConst.sub contId))
 calc ∫ t in s..b,h (t-1)/(t-1)≤∫ t in s..b,C*exp (1-t):=by
       refine intMonoOn hsb hint1 (hcont.intervalIntegrable _ _) fun t ht=> ?_
       have ht1:0<t-1:=by linarith [ht.1]
       rw [divLe ht1]
       have:=hb (t-1) (by linarith [ht.1])
       have e:exp (-(t-1))=exp (1-t):=by ring_nf
       rw [e] at this;linarith
   _=C*exp (1-s)-C*exp (1-b):=by
       rw [intEqSubHasDerivAt (f:=fun t=> -(C*exp (1-t))) (fun t _=> ?_)
         (hcont.intervalIntegrable _ _)]
       · ring
       · have:=(((hasDerivAt_id' t).const_sub 1).exp.const_mul C).neg
         convert this using 1 <;> (try with_reducible_and_instances rfl) <;> (try (funext tt;simp only [Pi.neg_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Pi.pow_apply,Function.comp_apply,id_eq];done));ring
   _≤C*exp (1-s):=by
       have:=mulNN hC (expPos (1-b)).le
       linarith
lemma zz8k {n:ℕ} {C s:ℝ} (hC:0≤C) (hs:gLower (n+3)≤ s)
   (hb:∀ u,s-1≤u→ g (n+2) u≤C*u*exp (-u)):g (n+3) s≤C*exp (1-s):=by
 rcases le_or_gt s ((n:ℝ)+5) with hsb | hsb
 · rw [zz8l n hs]
   exact zz9v (cont_g _) hC ((zz4c _).trans hs) hsb hb
 · rw [zz1l (n+3) (by push_cast;linarith)]
   positivity
lemma gLower_odd3 (n:ℕ):gLower (2*n+3)=3:=
 gLower_odd (zzc9 n)
lemma zz5i (n:ℕ):gLower (2*n+1+3)=2:=
 gLower_even (by rw [show 2*n+1+3=2*n+4 by ring];exact even_even4 n)
lemma zz6u (n:ℕ) {s:ℝ} (hs:s∈Icc (2:ℝ) 4):
   g (2*n+4) s=g (2*n+4) 4+g (2*n+3) 3*ln (3/(s-1)):=by
 rw [show 2*n+4=2*n+1+3 by ring]
 have h:=zzaz (2*n+1) (u:=s) (v:=4)
   (by rw [zz5i];exact hs.1) (by rw [zz5i];norm_num)
 have hc:∫ t in s..4,shiftKernel (g (2*n+1+2)) t=
     ∫ t in s..4,g (2*n+3) 3*(1/(t-1)):=by
   refine intCongr fun t ht=> ?_
   rw [uIccLe hs.2] at ht
   rw [zz0o _ (by linarith [ht.1,hs.1]),show 2*n+1+2=2*n+3 by ring,
     zz3h _ (s:=t-1) (by rw [gLower_odd3];linarith [ht.2]),
     gLower_odd3,mul_one_div]
 have hs1:0<s-1:=by linarith [hs.1]
 rw [hc,intCstMul,
   integral_comp_sub_right (fun x=> 1/x),integral_one_div_of_pos hs1 numR] at h
 norm_num at h
 linarith
private lemma zz6t (n:ℕ)
   (H:∀ s,2≤ s→ g (2*n+2) s≤gLead*gRat^n*s*exp (-s)) {s:ℝ} (hs:1≤ s):
   g (2*n+3) s≤gLead*(exp 1/3)*gRat^n*s*exp (-s):=by
 have hC:0≤gLead*gRat^n:=mulNN gLead_nn (pow_nonneg gRatio_pos.le _)
 have h3:∀ s,3≤ s→ g (2*n+3) s≤gLead*gRat^n*exp (1-s):=fun s hs=>
   zz8k hC (by rw [gLower_odd3];exact hs)
     fun u hu=> H u arith
 have key:∀ s,3≤ s→ gLead*gRat^n*exp (1-s)≤
     gLead*(exp 1/3)*gRat^n*s*exp (-s):=fun s hs=> by
   have e:exp (1-s)=exp 1*exp (-s):=by rw [← expAdd];ring_nf
   rw [e]
   have:=mulNN (mulNN (mulNN hC (expPos (-s)).le) (expPos 1).le)
     (subNn.2 hs)
   nlinarith
 rcases leTotal 3 s with hs3 | hs3
 · exact (h3 s hs3).trans (key s hs3)
 · have e:g (2*n+3) s=g (2*n+3) 3:=by
     have:=zz3h (2*n+3) (s:=s) (by rw [gLower_odd3];exact hs3)
     rwa [gLower_odd3] at this
   rw [e]
   refine (h3 3 leRfl).trans ((key 3 leRfl).trans ?_)
   have:=zz5u hs hs3
   have h0:0≤gLead*(exp 1/3)*gRat^n:=by
     have:=expPos 1;have:=gLead_nn;have:=gRatio_pos;positivity
   have:=mulMonoL this h0
   linarith
private lemma zzan (n:ℕ)
   (H:∀ s,1≤ s→ g (2*n+3) s≤gLead*(exp 1/3)*gRat^n*s*exp (-s))
   {s:ℝ} (hs:2≤ s):g (2*n+4) s≤gLead*gRat^(n+1)*s*exp (-s):=by
 have hC:0≤gLead*(exp 1/3)*gRat^n:=by
   have:=expPos 1;have:=gLead_nn;have:=gRatio_pos;positivity
 have h4:∀ s,2≤ s→ g (2*n+4) s≤gLead*(exp 1/3)*gRat^n*exp (1-s):=
   fun s hs=> by
     rw [show 2*n+4=2*n+1+3 by ring]
     exact zz8k hC (by rw [zz5i];exact hs)
       fun u hu=> by rw [show 2*n+1+2=2*n+3 by ring];exact H u arith
 have hA:=gRatio_pos
 have he:=zzcd
 rcases leTotal 4 s with hs4 | hs4
 · refine (h4 s hs).trans ?_
   have e:exp (1-s)=exp 1*exp (-s):=by rw [← expAdd];ring_nf
   rw [e,pow_succ]
   have h1:exp 1^2/3≤gRat*s:=by
     rw [gRat];nlinarith
   have h0:0≤gLead*gRat^n*exp (-s):=
     mulNN (mulNN gLead_nn (pow_nonneg hA.le _)) (expPos _).le
   have:=mulMonoL h1 h0
   nlinarith
 · rw [zz6u n ⟨hs,hs4⟩]
   have hg4:=h4 4 numR
   have hg3:=H 3 numR
   have hlog:0≤ln (3/(s-1)):=
     logNN (by rw [leDiv arith];linarith)
   have hpsi:=zzbi ⟨hs,hs4⟩
   have hpsi':psi s*s*exp (-s)=exp (-3)*(1+3*ln (3/(s-1))):=by
     rw [psi]
     have:exp (s-3)*exp (-s)=exp (-3):=by rw [← expAdd];ring_nf
     rw [← this]
     field_simp
   have e4:exp (1-4)=exp (-3):=by ring_nf
   have hsum:g (2*n+4) 4+g (2*n+3) 3*ln (3/(s-1))≤
       gLead*(exp 1/3)*gRat^n*(psi s*s*exp (-s)):=by
     rw [hpsi']
     rw [e4] at hg4
     have:=mulMonoR hg3 hlog
     nlinarith
   have hs0:0≤ s*exp (-s):=posR
   have:=mulMonoL (mulMonoR hpsi hs0) hC
   calc _≤gLead*(exp 1/3)*gRat^n*(psi 2*(s*exp (-s))):=by
         refine hsum.trans (le_of_eq_of_le ?_ this);ring
     _=gLead*gRat^(n+1)*s*exp (-s):=by rw [pow_succ,gRatio_eq];ring
lemma g_even_le (n:ℕ) {s:ℝ} (hs:2≤ s):
   g (2*n+2) s≤gLead*gRat^n*s*exp (-s):=by
 induction n generalizing s with
 | zero=>
   simp only [mulZero,zero_add,pow_zero,mulOne]
   rcases leTotal s 4 with hs4 | hs4
   · have:=le_gLead ⟨hs,hs4⟩
     have hs0:0<s:=arith
     have e:g 2 s=g 2 s*s⁻¹*exp s*(s*exp (-s)):=by
       rw [exp_neg];field_simp
     rw [e]
     exact (mulMonoR this (by positivity:(0:ℝ)≤ s*exp (-s))).trans_eq
       ringR
   · rw [zz17 hs4]
     have:=gLead_nn
     have:0≤ s:=arith
     positivity
 | succ n ih=>
   rw [show 2*(n+1)+2=2*n+4 by ring]
   exact zzan n (fun s hs=> zz6t n (fun s hs=> ih hs) hs) hs
lemma g_odd_le (n:ℕ) {s:ℝ} (hs:1≤ s):
   g (2*n+3) s≤gLead*(exp 1/3)*gRat^n*s*exp (-s):=
 zz6t n (fun _ hs=> g_even_le n hs) hs
end Sieve
end
section
open Real Set MeasureTheory intervalIntegral Filter Topology
namespace Sieve
lemma g_odd_le_three' (n:ℕ) {s:ℝ} (hs:s≤3):g (2*n+3) s=g (2*n+3) 3:=by
 have:=zz3h (2*n+3) (s:=s) (by rw [gLower_odd3];exact hs)
 rwa [gLower_odd3] at this
lemma zzao (n:ℕ) (s:ℝ):g (2*n+2) s≤g (2*n+2) 2:=by
 rcases leTotal 2 s with h | h
 · exact g_anti _ h
 · rw [zz9m n h]
lemma zz9w (n:ℕ) (s:ℝ):g (2*n+3) s≤g (2*n+3) 3:=by
 rcases leTotal 3 s with h | h
 · exact g_anti _ h
 · rw [g_odd_le_three' n h]
lemma zz66 (n:ℕ) (s:ℝ):
   g (2*n+2) s≤gLead*2*exp (-2)*gRat^n:=
 (zzao n s).trans ((g_even_le n leRfl).trans_eq ringR)
lemma zz6s (n:ℕ) (s:ℝ):
   g (2*n+3) s≤gLead*(exp 1/3)*3*exp (-3)*gRat^n:=
 (zz9w n s).trans ((g_odd_le n numR).trans_eq ringR)
lemma zz0r (c:ℝ):Summable fun n:ℕ=> c*gRat^n:=
 (summable_geometric_of_lt_one gRatio_pos.le zz4e).mul_left c
lemma summ_g_even (s:ℝ):Summable fun n:ℕ=> g (2*n+2) s:=
 NnLe (fun _=> g_nn _ _) (fun n=> zz66 n s)
   (zz0r _)
lemma summ_g_odd (s:ℝ):Summable fun n:ℕ=> g (2*n+3) s:=
 NnLe (fun _=> g_nn _ _) (fun n=> zz6s n s)
   (zz0r _)
lemma cont_fSieve:Cont fSieve:=
 continuous_tsum (fun _=> cont_g _) (zz0r _) fun n s=> by
   rw [normNn (g_nn _ _)];exact zz66 n s
lemma cont_FSieve:Cont FSieve:=
 continuous_tsum (fun _=> cont_g _) (zz0r _) fun n s=> by
   rw [normNn (g_nn _ _)];exact zz6s n s
lemma fSieve_nn (s:ℝ):0≤fSieve s:=tsum_nonneg fun _=> g_nn _ _
lemma FSieve_nn (s:ℝ):0≤FSieve s:=tsum_nonneg fun _=> g_nn _ _
lemma fSieve_pos (s:ℝ):0<fSieve s:=by
 set n:=⌈s⌉₊
 have h:0<g (2*n+2) s:=
   g_pos _ natAr (by push_cast;linarith [leCeil s,(castNn n:(0:ℝ)≤n)])
 exact h.trans_le ((summ_g_even s).le_tsum n fun _ _=> g_nn _ _)
lemma fSieve_anti:Antitone fSieve:=fun _ _ h=>
 tsumLeTsum (fun _=> g_anti _ h) (summ_g_even _) (summ_g_even _)
lemma FSieve_anti:Antitone FSieve:=fun _ _ h=>
 tsumLeTsum (fun _=> g_anti _ h) (summ_g_odd _) (summ_g_odd _)
lemma zzcc {s:ℝ} (hs:s≤2):fSieve s=fSieve 2:=
 tsum_congr fun n=> zz9m n hs
lemma zz82 {s:ℝ} (hs:s≤3):FSieve s=FSieve 3:=
 tsum_congr fun n=> g_odd_le_three' n hs
lemma fSieve_le {s:ℝ} (hs:2≤ s):fSieve s≤gLead*(1-gRat)⁻¹*s*exp (-s):=
 calc fSieve s≤∑' n:ℕ,gLead*s*exp (-s)*gRat^n:=
       tsumLeTsum (fun n=> (g_even_le n hs).trans_eq ringR) (summ_g_even s)
         (zz0r _)
   _=_:=by rw [tsum_mul_left,tsum_geometric_of_lt_one gRatio_pos.le zz4e];ring
lemma FSieve_le {s:ℝ} (hs:1≤ s):
   FSieve s≤gLead*(exp 1/3)*(1-gRat)⁻¹*s*exp (-s):=
 calc FSieve s≤∑' n:ℕ,gLead*(exp 1/3)*s*exp (-s)*gRat^n:=
       tsumLeTsum (fun n=> (g_odd_le n hs).trans_eq ringR) (summ_g_odd s)
         (zz0r _)
   _=_:=by rw [tsum_mul_left,tsum_geometric_of_lt_one gRatio_pos.le zz4e];ring
lemma zzct {h:ℝ→ℝ} {C t:ℝ} (ht:1<t)
   (hb:h (t-1)≤C*(t-1)*exp (-(t-1))):
   h (t-1)/(t-1)≤C*exp 1*exp (-t):=by
 have ht1:0<t-1:=arith
 rw [divLe ht1]
 have e:exp (-(t-1))=exp 1*exp (-t):=by rw [← expAdd];ring_nf
 rw [e] at hb;linarith
lemma zza8 {h:ℝ→ℝ} (hh:Cont h) {C s:ℝ} (hs:2≤ s)
   (hnn:∀ u,0≤h u) (hb:∀ u,s-1≤u→h u≤C*u*exp (-u)):
   IntegrableOn (fun t=> h (t-1)/(t-1)) (Ioi s):=by
 refine Integrable.mono' ((exp_neg_integrableOn_Ioi s one_pos).const_mul (C*exp 1)) ?_ ?_
 · refine ContinuousOn.aestronglyMeasurable ?_ measIoi
   exact (hh.comp (contSubR 1)).continuousOn.div
     (contSubR 1).continuousOn fun t ht=> by
       have:s<t:=ht;linarith
 · filter_upwards [ae_restrict_mem measIoi] with t ht
   have ht':s<t:=ht
   rw [normNn (divNN (hnn _) arith)]
   have:=zzct (C:=C) arith (hb (t-1) arith)
   simpa using this
lemma zz2c {φ:ℕ→ℝ→ℝ} {s:ℝ} (hs:2≤ s)
   (hnn:∀ n x,0≤φ n x) (hint:∀ n,IntegrableOn (fun t=> φ n (t-1)/(t-1)) (Ioi s))
   (hsum:Summable fun n=> ∫ t in Ioi s,φ n (t-1)/(t-1)):
   ∑' n,∫ t in Ioi s,φ n (t-1)/(t-1)=∫ t in Ioi s,(∑' n,φ n (t-1))/(t-1):=by
 rw [integral_tsum_of_summable_integral_norm hint]
 · congr 1;funext t;exact tsum_div_const
 · refine hsum.congr fun n=> setIntCongr measIoi fun t ht=> ?_
   have:s<t:=ht
   exact (normNn (divNN (hnn _ _) arith)).symm
lemma zz21 {s:ℝ} (hs:2≤ s):
   IntegrableOn (fun t=> FSieve (t-1)/(t-1)) (Ioi s):=
 zza8 (C:=gLead*(exp 1/3)*(1-gRat)⁻¹) cont_FSieve hs
   FSieve_nn fun u hu=>
   (FSieve_le arith).trans_eq ringR
lemma zz4k {s:ℝ} (hs:3≤ s):
   IntegrableOn (fun t=> fSieve (t-1)/(t-1)) (Ioi s):=
 zza8 (C:=gLead*(1-gRat)⁻¹) cont_fSieve arith
   fSieve_nn fun u hu=>
   (fSieve_le arith).trans_eq ringR
lemma zz2y (n:ℕ) {s:ℝ} (hs:2≤ s):
   IntegrableOn (fun t=> g (2*n+3) (t-1)/(t-1)) (Ioi s)∧
     g (2*n+4) s=∫ t in Ioi s,g (2*n+3) (t-1)/(t-1):=by
 have:=zz53 (2*n+1) (s:=s) (by rw [zz5i];exact hs)
 rwa [show 2*n+1+3=2*n+4 by ring,show 2*n+1+2=2*n+3 by ring] at this
lemma zz2x (n:ℕ) {s:ℝ} (hs:3≤ s):
   IntegrableOn (fun t=> g (2*n+2) (t-1)/(t-1)) (Ioi s)∧
     g (2*n+3) s=∫ t in Ioi s,g (2*n+2) (t-1)/(t-1):=
 zz53 (2*n) (by rw [gLower_odd3];exact hs)
lemma zz54 {s:ℝ} (hs:2≤ s):
   fSieve s=(∫ t in Ioi s,FSieve (t-1)/(t-1))+g 2 s:=by
 have e:∀ n:ℕ,g (2*(n+1)+2) s=∫ t in Ioi s,g (2*n+3) (t-1)/(t-1):=
   fun n=> by rw [show 2*(n+1)+2=2*n+4 by ring];exact (zz2y n hs).2
 have hsum:Summable fun n:ℕ=> g (2*(n+1)+2) s:=
   (summable_nat_add_iff (f:=fun n:ℕ=> g (2*n+2) s) 1).mpr (summ_g_even s)
 have hsum':Summable fun n:ℕ=> ∫ t in Ioi s,g (2*n+3) (t-1)/(t-1):=
   hsum.congr e
 have hT:=zz2c (φ:=fun n=> g (2*n+3)) hs (fun _ _=> g_nn _ _)
   (fun n=> (zz2y n hs).1) hsum'
 have h0:=(summ_g_even s).tsum_eq_zero_add
 rw [tsum_congr e,hT] at h0
 rw [fSieve,h0,add_comm]
 rfl
lemma zz57 {s:ℝ} (hs:3≤ s):
   FSieve s=∫ t in Ioi s,fSieve (t-1)/(t-1):=by
 have e:∀ n:ℕ,g (2*n+3) s=∫ t in Ioi s,g (2*n+2) (t-1)/(t-1):=
   fun n=> (zz2x n hs).2
 rw [FSieve,tsum_congr e,zz2c (φ:=fun n=> g (2*n+2)) arith
   (fun _ _=> g_nn _ _)
   (fun n=> (zz2x n hs).1) ((summ_g_odd s).congr e)]
 rfl
end Sieve
end
section
open Real Set MeasureTheory intervalIntegral Filter Topology
namespace Sieve
lemma fSieve_eq_on_Icc' {s:ℝ} (hs:s∈Icc (2:ℝ) 4):
   fSieve s=fSieve 4+(FSieve 3+3)*ln (3/(s-1))+s-4:=by
 have hs':=(summ_g_even s).tsum_eq_zero_add
 have h4:=(summ_g_even 4).tsum_eq_zero_add
 have e:∀ n:ℕ,g (2*(n+1)+2) s=
     g (2*(n+1)+2) 4+g (2*n+3) 3*ln (3/(s-1)):=fun n=> by
   rw [show 2*(n+1)+2=2*n+4 by ring];exact zz6u n hs
 have hsum4:Summable fun n:ℕ=> g (2*(n+1)+2) 4:=
   (summable_nat_add_iff (f:=fun n:ℕ=> g (2*n+2) 4) 1).mpr (summ_g_even 4)
 rw [tsum_congr e,Summable.tsum_add hsum4 ((summ_g_odd 3).mul_right _),tsum_mul_right]
   at hs'
 rw [fSieve,fSieve,hs',h4,FSieve]
 simp only [mulZero,zero_add]
 rw [g_two_eq hs,zz17 leRfl]
 ring
lemma zz3w {k:ℝ→ℝ} {a s:ℝ} (hint:IntegrableOn k (Ioi a))
   (hc:ContOn k (Ioi a)) (has:a<s):
   DerivAt (fun u=> ∫ t in Ioi u,k t) (-k s) s:=by
 have hd:DerivAt (fun u=> (∫ t in Ioi a,k t)-∫ t in a..u,k t) (-k s) s:=by
   refine (integral_hasDerivAt_right ?_ (hc.stronglyMeasurableAtFilter isOpen_Ioi s has)
     (hc.continuousAt (Ioi_mem_nhds has))).const_sub _
   exact (intervalIntegrable_iff_integrableOn_Ioc_of_le has.le).2
     (hint.mono_set Ioc_subset_Ioi_self)
 refine hd.congr_of_eventuallyEq ?_
 filter_upwards [Ioi_mem_nhds has] with u hu
 have:=integral_Ioi_sub_Ioi hint (leLt hu)
 linarith
lemma zzaa {h:ℝ→ℝ} (hh:Cont h):
   ContOn (fun t=> h (t-1)/(t-1)) (Ioi 1):=
 (hh.comp (contSubR 1)).continuousOn.div (contSubR 1).continuousOn
   fun t ht=> by have:(1:ℝ)<t:=ht;linarith
lemma zz8m {s:ℝ} (hs:3<s):
   DerivAt FSieve (-(fSieve (s-1)/(s-1))) s:=by
 have hd:=zz3w (zz4k leRfl)
   ((zzaa cont_fSieve).mono (Ioi_subset_Ioi numR)) hs
 refine hd.congr_of_eventuallyEq ?_
 filter_upwards [Ioi_mem_nhds hs] with u hu
 exact zz57 (leLt hu)
lemma zz5e {s:ℝ} (hs:4<s):
   DerivAt fSieve (-(FSieve (s-1)/(s-1))) s:=by
 have hd:=zz3w (zz21 leRfl)
   ((zzaa cont_FSieve).mono (Ioi_subset_Ioi numR)) arith
 refine hd.congr_of_eventuallyEq ?_
 filter_upwards [Ioi_mem_nhds hs] with u hu
 have hu':(4:ℝ)<u:=hu
 rw [zz54 arith,zz17 hu'.le,addZero]
lemma zz76 {s:ℝ} (hs2:2<s) (hs4:s<4):
   DerivAt fSieve (1-(FSieve 3+3)/(s-1)) s:=by
 have hne:s-1≠0:=arith
 have hd:DerivAt
     (fun u=> fSieve 4+(FSieve 3+3)*(ln 3-ln (u-1))+u-4)
     (1-(FSieve 3+3)/(s-1)) s:=by
   have:=((((((hasDerivAt_id' s).sub_const 1).log hne).const_sub (ln 3)).const_mul
     (FSieve 3+3)).const_add (fSieve 4)).add (hasDerivAt_id' s) |>.sub_const 4
   convert this using 1 <;> (try with_reducible_and_instances rfl) <;> (try (funext tt;simp only [Pi.neg_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Pi.pow_apply,Function.comp_apply,id_eq];done))
   field_simp
   ring
 refine hd.congr_of_eventuallyEq ?_
 filter_upwards [Ioo_mem_nhds hs2 hs4] with u hu
 rw [fSieve_eq_on_Icc' ⟨hu.1.le,hu.2.le⟩,log_div numR (by linarith [hu.1])]
def MSieve (s:ℝ):ℝ:=fSieve s+FSieve s+max (3-s) 0
lemma zz1f {s:ℝ} (hs:3≤ s):MSieve s=fSieve s+FSieve s:=by
 rw [MSieve,maxEqR arith,addZero]
lemma zz2s {s:ℝ} (hs:s≤3):MSieve s=3+FSieve 3-s+fSieve s:=by
 rw [MSieve,maxEqL arith,zz82 hs];ring
lemma cont_MSieve:Cont MSieve:=
 (cont_fSieve.add cont_FSieve).add ((contConst.sub contId).max
   contConst)
lemma MSieve_nn (s:ℝ):0≤MSieve s:=by
 have:=fSieve_nn s;have:=FSieve_nn s;have:=leMaxR (3-s) 0
 rw [MSieve];linarith
lemma MSieve_anti:Antitone MSieve:=fun u v h=> by
 have:=fSieve_anti h;have:=FSieve_anti h
 have:max (3-v) 0≤ max (3-u) 0:=max_le_max arith leRfl
 rw [MSieve,MSieve];linarith
lemma MSieve_le {s:ℝ} (hs:3≤ s):
   MSieve s≤(gLead*(1-gRat)⁻¹+gLead*(exp 1/3)*(1-gRat)⁻¹)*s*exp (-s):=by
 rw [zz1f hs]
 have:=fSieve_le (by linarith:(2:ℝ)≤ s)
 have:=FSieve_le (by linarith:(1:ℝ)≤ s)
 linarith
lemma zzbs {s:ℝ} (hs3:3<s) (hs4:s≠4):
   DerivAt MSieve (-(MSieve (s-1)/(s-1))) s:=by
 have hne:s-1≠0:=arith
 have hev:MSieve=ᶠ[𝓝 s] fun u=> fSieve u+FSieve u:=by
   filter_upwards [Ioi_mem_nhds hs3] with u hu
   exact zz1f (leLt hu)
 rcases lt_or_gt_of_ne hs4 with h4 | h4
 · have hd:=(zz76 arith h4).add (zz8m hs3)
   refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
   rw [zz2s arith]
   field_simp
   ring
 · have hd:=(zz5e h4).add (zz8m hs3)
   refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
   rw [zz1f arith]
   field_simp
   ring
def lemma5Q (s:ℝ):ℝ:=(s-1)*MSieve s-∫ x in (s-1)..s,MSieve x
lemma lemma5Q_eq (s:ℝ):lemma5Q s=
   (s-1)*MSieve s-((∫ x in (0:ℝ)..s,MSieve x)-∫ x in (0:ℝ)..(s-1),MSieve x):=by
 rw [lemma5Q,integral_interval_sub_left (cont_MSieve.intervalIntegrable _ _)
   (cont_MSieve.intervalIntegrable _ _)]
lemma cont_lemma5Q:Cont lemma5Q:=by
 have hP:Cont fun u=> ∫ x in (0:ℝ)..u,MSieve x:=
   continuous_primitive (fun _ _=> cont_MSieve.intervalIntegrable _ _) 0
 rw [funext lemma5Q_eq]
 exact ((contId.sub contConst).mul cont_MSieve).sub
   (hP.sub (hP.comp (contId.sub contConst)))
lemma zz4u {s:ℝ} (hs3:3<s) (hs4:s≠4):DerivAt lemma5Q 0 s:=by
 have hM:=zzbs hs3 hs4
 have hP:∀ u,DerivAt (fun u=> ∫ x in (0:ℝ)..u,MSieve x) (MSieve u) u:=fun u=>
   (cont_MSieve.integral_hasStrictDerivAt 0 u).hasDerivAt
 have hP1:DerivAt (fun u=> ∫ x in (0:ℝ)..(u-1),MSieve x) (MSieve (s-1)) s:=
   HasDerivAt.comp_sub_const s 1 (hP (s-1))
 have hd:=(((hasDerivAt_id' s).sub_const 1).mul hM).sub ((hP s).sub hP1)
 rw [funext lemma5Q_eq]
 refine hd.congr_deriv ?_
 have hne:s-1≠0:=arith
 field_simp
 ring
lemma zz20 {a b:ℝ} (hab:a≤b) (hd:∀ x∈Ioo a b,DerivAt lemma5Q 0 x):
   lemma5Q b=lemma5Q a:=by
 rcases eq_or_lt_of_le hab with h | h
 · rw [h]
 · obtain ⟨c,_,hc⟩:=exists_hasDerivAt_eq_slope lemma5Q (fun _=> (0:ℝ)) h
     cont_lemma5Q.continuousOn hd
   have hba:b-a≠0:=arith
   rw [eq_div_iff hba,zero_mul] at hc
   linarith
lemma zz9k {b:ℝ} (hb:3≤b):lemma5Q b=lemma5Q 3:=by
 rcases leTotal b 4 with h4 | h4
 · exact zz20 hb fun x hx=> zz4u hx.1 (by linarith [hx.2])
 · rw [zz20 h4 fun x hx=> zz4u (by linarith [hx.1])
     (by linarith [hx.1]),
     zz20 numR fun x hx=> zz4u hx.1 (by linarith [hx.2])]
lemma zzbw {b:ℝ} (hb:4≤b):
   |lemma5Q b|≤((gLead*(1-gRat)⁻¹+gLead*(exp 1/3)*(1-gRat)⁻¹)*exp 1)*
     (b^2*exp (-b)):=by
 set C:=gLead*(1-gRat)⁻¹+gLead*(exp 1/3)*(1-gRat)⁻¹
 have hM1:MSieve (b-1)≤C*(b-1)*exp (-(b-1)):=MSieve_le (s:=b-1) arith
 have hMb:MSieve b≤MSieve (b-1):=MSieve_anti arith
 have hI0:0≤∫ x in (b-1)..b,MSieve x:=
   intNn arith fun x _=> MSieve_nn x
 have hI1:∫ x in (b-1)..b,MSieve x≤MSieve (b-1):=by
   have:=intMonoOn (μ:=volume) (by linarith:b-1≤b)
     (cont_MSieve.intervalIntegrable _ _)
     (intervalIntegrable_const (c:=MSieve (b-1))) fun x hx=> MSieve_anti hx.1
   simpa using this
 have hQ:|lemma5Q b|≤b*MSieve (b-1):=by
   rw [lemma5Q,abs_le]
   have:=MSieve_nn b
   constructor <;> nlinarith
 have he:exp (-(b-1))=exp 1*exp (-b):=by rw [← expAdd];ring_nf
 rw [he] at hM1
 refine hQ.trans ?_
 have:=mulMonoL hM1 (by linarith:(0:ℝ)≤b)
 have hb':0≤C*exp 1*exp (-b)*b:=by
   have:0≤C:=by
     have:=gLead_nn;have:=zz4e;have:=expPos 1
     have:0≤(1-gRat)⁻¹:=inv_nonneg.2 arith
     positivity
   have:=expPos 1;have:=expPos (-b);positivity
 nlinarith
lemma zz9j:lemma5Q 3=0:=by
 set C:=(gLead*(1-gRat)⁻¹+gLead*(exp 1/3)*(1-gRat)⁻¹)*exp 1
 have hlim:Tends lemma5Q top (𝓝 0):=by
   refine squeeze_zero_norm' ?_ (by
     simpa using (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul C)
   filter_upwards [evGE 4] with b hb
   rw [normEqAbs];exact zzbw hb
 have hconst:Tends lemma5Q top (𝓝 (lemma5Q 3)):=by
   refine tendsto_const_nhds.congr' ?_
   filter_upwards [evGE 3] with b hb
   exact (zz9k hb).symm
 exact tendsto_nhds_unique hconst hlim
lemma zz5a:
   ∫ x in (2:ℝ)..3,MSieve x=FSieve 3-1+fSieve 4+
     (FSieve 3+3)*(2*(ln 3-ln 2)-ln 3+1):=by
 set K:=FSieve 3+3
 set c:=FSieve 3-1+fSieve 4
 have hcongr:
     ∫ x in (2:ℝ)..3,MSieve x=∫ x in (2:ℝ)..3,(c+K*(ln 3-ln (x-1))):=by
   refine intCongr fun x hx=> ?_
   rw [uIccLe numR] at hx
   rw [zz2s hx.2,fSieve_eq_on_Icc' ⟨hx.1,by linarith [hx.2]⟩,
     log_div numR (by linarith [hx.1])]
   ring
 rw [hcongr,intEqSubHasDerivAt
   (f:=fun x=> c*x+K*((x-1)*(ln 3-ln (x-1))+x))]
 · norm_num
   ring
 · intro x hx
   rw [uIccLe numR] at hx
   have hne:x-1≠0:=by linarith [hx.1]
   have:=((hasDerivAt_id' x).const_mul c).add
     (((((hasDerivAt_id' x).sub_const 1).mul
       ((((hasDerivAt_id' x).sub_const 1).log hne).const_sub (ln 3))).add
       (hasDerivAt_id' x)).const_mul K)
   convert this using 1 <;> (try with_reducible_and_instances rfl) <;> (try (funext tt;simp only [Pi.neg_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Pi.pow_apply,Function.comp_apply,id_eq];done))
   field_simp
   ring
 · refine intgOn ?_
   refine contOnConst.add (contOnConst.mul (contOnConst.sub ?_))
   refine ((contSubR 1).continuousOn).log fun x hx=> ?_
   rw [uIccLe numR] at hx
   linarith [hx.1]
lemma zz7t:fSieve 4+(FSieve 3+3)*ln 3=4:=by
 have h:=zz9j
 rw [lemma5Q,show (3:ℝ)-1=2 by norm_num,zz5a,
   zz1f leRfl,fSieve_eq_on_Icc' ⟨numR,numR⟩,
   show (3:ℝ)/(3-1)=3/2 by norm_num,log_div numR numR] at h
 linarith
lemma zz3s {s:ℝ} (hs:s∈Icc (2:ℝ) 4):
   fSieve s=s-(FSieve 3+3)*ln (s-1):=by
 rw [fSieve_eq_on_Icc' hs,log_div numR (by linarith [hs.1])]
 linarith [zz7t]
lemma fSieve_two:fSieve 2=2:=by
 rw [zz3s ⟨leRfl,numR⟩];norm_num
lemma zz7j {s:ℝ} (hs:s∈Icc (2:ℝ) 4):
   3*ln (s-1)/s≤1-fSieve s/s:=by
 have hs0:0<s:=by linarith [hs.1]
 have hlog:0≤ln (s-1):=logNN (by linarith [hs.1])
 have hF:=FSieve_nn 3
 rw [zz3s hs,divLe hs0,sub_mul,div_mul_cancel₀ _ hs0.ne']
 nlinarith
lemma zz7h:∀ s∈Icc (2:ℝ) 4,1-fSieve s/s≥3*ln (s-1)/s:=
 fun _ hs=> zz7j hs
end Sieve
end
section
open Set Filter Topology MeasureTheory
namespace Sieve
namespace Delay
variable {k y0:ℝ→ℝ}
lemma step_of_le {y:ℝ→ℝ} {s:ℝ} (hs:s≤3):step k y0 y s=y0 s:=by
 simp [step,minEqL hs,maxEqR hs]
lemma step_of_ge {y:ℝ→ℝ} {s:ℝ} (hs:3≤ s):
   step k y0 y s=y0 3+∫ x in (3:ℝ)..s,k x*y (x-1):=by
 simp [step,min_eq_right hs,maxEqL hs]
lemma step_congr {y y':ℝ→ℝ} {m:ℝ} (h:∀ x≤ m,y x=y' x) {s:ℝ} (hs:s≤ m+1):
   step k y0 y s=step k y0 y' s:=by
 rcases leTotal s 3 with h3 | h3
 · rw [step_of_le h3,step_of_le h3]
 · rw [step_of_ge h3,step_of_ge h3]
   congr 1
   refine intCongr fun x hx=> ?_
   rw [uIccLe h3] at hx
   rw [h (x-1) (by linarith [hx.2])]
lemma zzcv (n:ℕ) {s:ℝ} (hs:s≤n+3):
   iter k y0 (n+1) s=iter k y0 n s:=by
 induction n generalizing s with
 | zero=>
   simp only [Nat.cast_zero,zero_add] at hs
   exact step_of_le hs
 | succ n ih=>
   change step k y0 (iter k y0 (n+1)) s=step k y0 (iter k y0 n) s
   refine step_congr (m:=n+3) (fun x hx=> ih hx) ?_
   push_cast at hs
   linarith
lemma iter_add_eq (n j:ℕ) {s:ℝ} (hs:s≤n+3):
   iter k y0 (n+j) s=iter k y0 n s:=by
 induction j with
 | zero=> rfl
 | succ j ih=>
   rw [← add_assoc,zzcv _ (by push_cast;linarith),ih]
lemma zz9l {m n:ℕ} (hmn:m≤n) {s:ℝ} (hs:s≤ m+3):
   iter k y0 n s=iter k y0 m s:=by
 obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le hmn
 exact iter_add_eq m j hs
lemma sol_eq_iter {n:ℕ} {s:ℝ} (hs:s≤n+3):sol k y0 s=iter k y0 n s:=by
 unfold sol
 rcases leTotal n ⌈s⌉₊ with h | h
 · exact zz9l h hs
 · exact (zz9l h (by linarith [leCeil s])).symm
lemma sol_eq_step (s:ℝ):sol k y0 s=step k y0 (sol k y0) s:=by
 set n:=⌈s⌉₊
 have hn:s≤n:=leCeil s
 rw [sol_eq_iter (n:=n+1) (by push_cast;linarith)]
 change step k y0 (iter k y0 n) s=_
 exact step_congr (m:=n+3) (fun x hx=> (sol_eq_iter hx).symm) arith
lemma sol_of_le {s:ℝ} (hs:s≤3):sol k y0 s=y0 s:=by
 rw [sol_eq_step,step_of_le hs]
lemma sol_of_ge {s:ℝ} (hs:3≤ s):
   sol k y0 s=y0 3+∫ x in (3:ℝ)..s,k x*sol k y0 (x-1):=by
 rw [sol_eq_step,step_of_ge hs]
lemma cont_step (hk:Cont k) (hy₀:Cont y0) {y:ℝ→ℝ}
   (hy:Cont y):Cont (step k y0 y):=by
 have hF:Cont fun x=> k x*y (x-1):=hk.mul (hy.comp (contSubR 1))
 have hP:Cont fun b=> ∫ x in (3:ℝ)..b,k x*y (x-1):=
   intervalIntegral.continuous_primitive (fun a b=> hF.intervalIntegrable a b) 3
 exact (hy₀.comp (contId.min contConst)).add
   (hP.comp (contId.max contConst))
lemma cont_iter (hk:Cont k) (hy₀:Cont y0) (n:ℕ):
   Cont (iter k y0 n):=by
 induction n with
 | zero=> exact hy₀
 | succ n ih=> exact cont_step hk hy₀ ih
lemma cont_sol (hk:Cont k) (hy₀:Cont y0):Cont (sol k y0):=by
 rw [continuous_iff_continuousAt]
 intro s
 set n:=⌈s⌉₊
 have hn:s≤n:=leCeil s
 have hev:iter k y0 n=ᶠ[𝓝 s] sol k y0:=by
   filter_upwards [Iio_mem_nhds (show s<n+3 by linarith)] with x hx
   exact (sol_eq_iter hx.le).symm
 exact ((cont_iter hk hy₀ n).continuousAt).congr hev
lemma zz67 (hk:Cont k) (hy₀:Cont y0) (s:ℝ):
   DerivAt (fun t=> y0 3+∫ x in (3:ℝ)..t,k x*sol k y0 (x-1))
     (k s*sol k y0 (s-1)) s:=by
 have hF:Cont fun x=> k x*sol k y0 (x-1):=
   hk.mul ((cont_sol hk hy₀).comp (contSubR 1))
 exact ((hF.integral_hasStrictDerivAt 3 s).hasDerivAt).const_add _
lemma derivAt_sol (hk:Cont k) (hy₀:Cont y0) {s:ℝ} (hs:3<s):
   DerivAt (sol k y0) (k s*sol k y0 (s-1)) s:=by
 refine (zz67 hk hy₀ s).congr_of_eventuallyEq ?_
 filter_upwards [Ioi_mem_nhds hs] with x hx
 exact sol_of_ge hx.out.le
lemma hasDerivWithinAt_sol_Ici (hk:Cont k) (hy₀:Cont y0) {s:ℝ}
   (hs:3≤ s):HasDerivWithinAt (sol k y0) (k s*sol k y0 (s-1)) (Ici s) s:=by
 refine (zz67 hk hy₀ s).hasDerivWithinAt.congr (fun x hx=> ?_) ?_
 · exact sol_of_ge (hs.trans hx)
 · exact sol_of_ge hs
end Delay
lemma zz0f {f:ℝ→ℝ} {a0 a:ℝ} (hf:ContOn f (Ici a))
   (hinit:∀ x∈Icc a0 a,0≤f x) (ha:0<f a)
   (hstep:∀ s>a,(∀ x∈Icc a0 s,0≤f x)→(∀ x∈Ico a s,0<f x)→0<f s):
   ∀ s,a≤ s→0<f s:=by
 by_contra hcon
 push Not at hcon
 set B:=Ici a∩f ⁻¹' Iic 0 with hB
 have hBne:B.Nonempty:=by
   obtain ⟨s,hs,hfs⟩:=hcon
   exact ⟨s,hs,hfs⟩
 have hBc:IsClosed B:=hf.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic
 have hBb:BddBelow B:=⟨a,fun x hx=> hx.1⟩
 set t:=sInf B
 have htB:t∈B:=hBc.csInf_mem hBne hBb
 have hat:a≤t:=htB.1
 have hft:f t≤0:=htB.2
 have hat':a<t:=lt_of_le_of_ne hat fun h=> by rw [← h] at hft;linarith
 have hpos:∀ x∈Ico a t,0<f x:=by
   intro x hx
   by_contra hx'
   push Not at hx'
   have:t≤x:=csInf_le hBb ⟨hx.1,hx'⟩
   exact absurd hx.2 (not_lt.2 this)
 have hnn:∀ x∈Icc a t,0≤f x:=by
   have hcl:closure (Ico a t)=Icc a t:=closure_Ico hat'.ne
   have hcont:ContOn f (closure (Ico a t)):=by
     rw [hcl];exact hf.mono Icc_subset_Ici_self
   have:=le_on_closure (f:=fun _=> (0:ℝ)) (g:=f) (fun x hx=> (hpos x hx).le)
     contOnConst hcont
   rwa [hcl] at this
 have hall:∀ x∈Icc a0 t,0≤f x:=by
   intro x hx
   rcases leTotal x a with hxa | hxa
   · exact hinit x ⟨hx.1,hxa⟩
   · exact hnn x ⟨hxa,hx.2⟩
 linarith [hstep t hat' hall hpos]
end Sieve
end
section
open Real Set Filter Topology MeasureTheory
namespace Sieve
def bigW:ℝ→ℝ:=Delay.sol delayKer initW
lemma zz1v {x:ℝ} (hx:3≤x):delayKer x=x/(x-1)^2:=by
 simp [delayKer,maxEqL hx]
lemma cont_delayKer:Cont delayKer:=by
 unfold delayKer
 refine (contId.max contConst).div
   (((contId.max contConst).sub contConst).pow 2) fun x=> ?_
 have:(3:ℝ)≤ max x 3:=leMaxR _ _
 have:(0:ℝ)< max x 3-1:=arith
 positivity
lemma cont_initW:Cont initW:=by
 unfold initW
 have h1:Cont fun s:ℝ=> max s 2-1:=
   (contId.max contConst).sub contConst
 have hne:∀ s:ℝ,max s 2-1≠0:=fun s=> by
   have:(2:ℝ)≤ max s 2:=leMaxR _ _
   linarith
 exact (contConst.div h1 hne).sub (h1.log hne)
lemma initW_of_le {s:ℝ} (hs:s≤2):initW s=1:=by
 simp [initW,maxEqR hs]
 norm_num
lemma initW_of_ge {s:ℝ} (hs:2≤ s):initW s=1/(s-1)-ln (s-1):=by
 simp [initW,maxEqL hs]
lemma cont_bigW:Cont bigW:=
 Delay.cont_sol cont_delayKer cont_initW
lemma cont_initM:Cont fun s=> 2+initW s:=
 contConst.add cont_initW
lemma cont_bigM:Cont bigM:=
 Delay.cont_sol cont_delayKer.neg cont_initM
lemma zz4f {s:ℝ} (hs:s≤3):bigW s=initW s:=
 Delay.sol_of_le hs
lemma zz0c {s:ℝ} (hs:s≤3):bigM s=2+initW s:=
 Delay.sol_of_le hs
lemma bigW_le_two {s:ℝ} (hs:s≤2):bigW s=1:=by
 rw [zz4f arith,initW_of_le hs]
lemma bigM_le_two {s:ℝ} (hs:s≤2):bigM s=3:=by
 rw [zz0c arith,initW_of_le hs];norm_num
lemma bigW_eq {s:ℝ} (hs:2≤ s) (hs':s≤3):bigW s=1/(s-1)-ln (s-1):=by
 rw [zz4f hs',initW_of_ge hs]
lemma bigM_eq {s:ℝ} (hs:2≤ s) (hs':s≤3):
   bigM s=2+1/(s-1)-ln (s-1):=by
 rw [zz0c hs',initW_of_ge hs];ring
lemma bigM_two:bigM 2=3:=bigM_le_two leRfl
lemma bigW_three:bigW 3=1/2-ln 2:=by
 rw [bigW_eq numR leRfl];norm_num
lemma bigM_three:bigM 3=5/2-ln 2:=by
 rw [bigM_eq numR leRfl];norm_num
lemma zz6w {x:ℝ} (hx:1<x):
   DerivAt (fun x=> 1/(x-1)-ln (x-1)) (-(x/(x-1)^2)) x:=by
 have h0:x-1≠0:=arith
 have h1:DerivAt (fun x:ℝ=> x-1) 1 x:=(hasDerivAt_id x).sub_const 1
 have:=(h1.inv h0).sub (h1.log h0)
 convert this using 1 <;> (try with_reducible_and_instances rfl)
 · ext y;simp [oneDiv]
 · field_simp;ring
lemma zz6y {s:ℝ} (hs:3≤ s):
   bigM s=bigM 3-∫ x in (3:ℝ)..s,x/(x-1)^2*bigM (x-1):=by
 rw [bigM,Delay.sol_of_ge hs,← bigM,zz0c leRfl,sub_eq_add_neg,
   ← intNeg]
 congr 1
 refine intCongr fun x hx=> ?_
 rw [uIccLe hs] at hx
 simp only [zz1v hx.1,bigM,negMul]
lemma zz83 {s:ℝ} (hs:3<s):
   DerivAt bigW (s/(s-1)^2*bigW (s-1)) s:=by
 have:=Delay.derivAt_sol cont_delayKer cont_initW hs
 rwa [zz1v hs.le] at this
lemma zz5l {s:ℝ} (hs:3<s):
   DerivAt bigM (-(s/(s-1)^2*bigM (s-1))) s:=by
 have:=Delay.derivAt_sol cont_delayKer.neg
   cont_initM hs
 rwa [Pi.neg_apply,zz1v hs.le,negMul] at this
lemma zz5c {s:ℝ} (hs:3≤ s):
   HasDerivWithinAt bigW (s/(s-1)^2*bigW (s-1)) (Ici s) s:=by
 have:=Delay.hasDerivWithinAt_sol_Ici cont_delayKer cont_initW hs
 rwa [zz1v hs] at this
lemma zz5d {s:ℝ} (hs:3≤ s):
   HasDerivWithinAt bigM (-(s/(s-1)^2*bigM (s-1))) (Ici s) s:=by
 have:=Delay.hasDerivWithinAt_sol_Ici cont_delayKer.neg
   cont_initM hs
 rwa [Pi.neg_apply,zz1v hs,negMul] at this
lemma zz0q {F:ℝ→ℝ} (hF:Cont F) (t:ℝ):
   DerivAt (fun t=> ∫ x in (t-1)..t,F x) (F t-F (t-1)) t:=by
 have hI:∀ a b:ℝ,IntervalIntegrable F volume a b:=fun a b=> hF.intervalIntegrable a b
 have heq:(fun t=> ∫ x in (t-1)..t,F x)=
     fun t=> (∫ x in (0:ℝ)..t,F x)-∫ x in (0:ℝ)..(t-1),F x:=by
   ext t
   rw [intervalIntegral.integral_interval_sub_left (hI 0 t) (hI 0 (t-1))]
 rw [heq]
 have h1:=(hF.integral_hasStrictDerivAt 0 t).hasDerivAt
 have h2:=((hF.integral_hasStrictDerivAt 0 (t-1)).hasDerivAt).comp t
   ((hasDerivAt_id t).sub_const 1)
 convert h1.sub h2 using 1 <;> (try with_reducible_and_instances rfl)
 · funext x;simp [Function.comp_def]
 · ring
lemma zz55 {g:ℝ→ℝ} {a:ℝ} (hg:ContOn g (Ici a))
   (hd:∀ x,a<x→DerivAt g 0 x) {s:ℝ} (hs:a≤ s):g s=g a:=by
 rcases hs.eq_or_lt with rfl | hs
 · rfl
 obtain ⟨c,hc,hc'⟩:=exists_hasDerivAt_eq_slope g (fun _=> (0:ℝ)) hs
   (hg.mono Icc_subset_Ici_self) fun x hx=> hd x hx.1
 have:s-a≠0:=arith
 field_simp at hc'
 linarith
def wIntegrand (x:ℝ):ℝ:=bigW x/max x 1^2
lemma zz7v:Cont wIntegrand:=by
 unfold wIntegrand
 refine cont_bigW.div ((contId.max contConst).pow 2) fun x=> ?_
 have:(1:ℝ)≤ max x 1:=leMaxR _ _
 positivity
lemma zz1w {x:ℝ} (hx:1≤x):wIntegrand x=bigW x/x^2:=by
 simp [wIntegrand,maxEqL hx]
lemma zz3m:
   ∫ x in (2:ℝ)..3,wIntegrand x=(1+ln 2)/3-1/2:=by
 have hcongr:∫ x in (2:ℝ)..3,wIntegrand x=
     ∫ x in (2:ℝ)..3,(1/(x-1)-ln (x-1))/x^2:=by
   refine intCongr fun x hx=> ?_
   rw [uIccLe numR] at hx
   rw [zz1w (by linarith [hx.1]),bigW_eq hx.1 hx.2]
 rw [hcongr]
 have hderiv:∀ x∈uIcc (2:ℝ) 3,DerivAt (fun x=> (1+ln (x-1))/x)
     ((1/(x-1)-ln (x-1))/x^2) x:=by
   intro x hx
   rw [uIccLe numR] at hx
   have hx1:x-1≠0:=by linarith [hx.1]
   have hx0:x≠0:=by linarith [hx.1]
   have h1:DerivAt (fun x:ℝ=> x-1) 1 x:=(hasDerivAt_id x).sub_const 1
   have:=((h1.log hx1).const_add 1).div (hasDerivAt_id x) hx0
   refine this.congr_deriv ?_
   simp only [id]
   field_simp
   ring
 have hcont:ContOn (fun x:ℝ=> (1/(x-1)-ln (x-1))/x^2) (uIcc 2 3):=by
   rw [uIccLe numR]
   intro x hx
   have hx1:x-1≠0:=by linarith [hx.1]
   have hx0:x^2≠0:=pow_ne_zero 2 (by linarith [hx.1])
   exact (((contAtCst.div (contAtId.sub contAtCst) hx1).sub
     ((contAtId.sub contAtCst).log hx1)).div
     (contAtId.pow 2) hx0).continuousWithinAt
 rw [intEqSubHasDerivAt hderiv (hcont.intervalIntegrable)]
 norm_num
lemma zz61 {s:ℝ} (hs:3≤ s):
   bigW s=-s*∫ x in (s-1)..s,bigW x/x^2:=by
 set g:ℝ→ℝ:=fun t=> bigW t/t+∫ x in (t-1)..t,wIntegrand x
 have hgc:ContOn g (Ici 3):=by
   refine ContinuousOn.add ?_ ?_
   · exact cont_bigW.continuousOn.div contOnId fun x hx=> by
       linarith [hx.out]
   · exact fun t _=> (zz0q zz7v t).continuousAt
       |>.continuousWithinAt
 have hgd:∀ t,3<t→DerivAt g 0 t:=by
   intro t ht
   have ht0:t≠0:=arith
   have ht1:t-1≠0:=arith
   have:=((zz83 ht).div (hasDerivAt_id t) ht0).add
     (zz0q zz7v t)
   refine this.congr_deriv ?_
   rw [zz1w arith,zz1w arith]
   simp only [id]
   field_simp
   ring
 have h3:g 3=0:=by
   simp only [g]
   norm_num
   rw [zz3m,bigW_three]
   ring
 have hgs:g s=0:=(zz55 hgc hgd hs).trans h3
 have hint:∫ x in (s-1)..s,wIntegrand x=∫ x in (s-1)..s,bigW x/x^2:=by
   refine intCongr fun x hx=> ?_
   rw [uIccLe arith] at hx
   exact zz1w (by linarith [hx.1])
 simp only [g,hint] at hgs
 have hs0:s≠0:=arith
 field_simp at hgs
 linarith
def mIntegrand (x:ℝ):ℝ:=(1-1/(2*max x 1^2))*bigM x
lemma zz7w:Cont mIntegrand:=by
 unfold mIntegrand
 refine (contConst.sub (contConst.div
   (contConst.mul ((contId.max contConst).pow 2)) fun x=> ?_)).mul
   cont_bigM
 exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (ltLtLe one_pos (leMaxR _ _)).ne')
lemma zz1x {x:ℝ} (hx:1≤x):
   mIntegrand x=(1-1/(2*x^2))*bigM x:=by
 simp [mIntegrand,maxEqL hx]
lemma zz3n:
   ∫ x in (2:ℝ)..3,mIntegrand x=7/2*(5/2-ln 2)/3:=by
 have hcongr:∫ x in (2:ℝ)..3,mIntegrand x=
     ∫ x in (2:ℝ)..3,(1-1/(2*x^2))*(2+(1/(x-1)-ln (x-1))):=by
   refine intCongr fun x hx=> ?_
   rw [uIccLe numR] at hx
   rw [zz1x (by linarith [hx.1]),bigM_eq hx.1 hx.2]
   ring
 rw [hcongr]
 have hderiv:∀ x∈uIcc (2:ℝ) 3,DerivAt
     (fun x=> ((x-1)^2-1/2)*(2+(1/(x-1)-ln (x-1)))/x+x+
       1/(2*(x-1)))
     ((1-1/(2*x^2))*(2+(1/(x-1)-ln (x-1)))) x:=by
   intro x hx
   rw [uIccLe numR] at hx
   have hx1:x-1≠0:=by linarith [hx.1]
   have hx0:x≠0:=by linarith [hx.1]
   have h1:DerivAt (fun x:ℝ=> x-1) 1 x:=(hasDerivAt_id x).sub_const 1
   have hr:DerivAt (fun x:ℝ=> (x-1)^2-1/2) (2*(x-1)) x:=by
     convert (h1.pow 2).sub_const (1/2) using 1 <;> (try with_reducible_and_instances rfl) <;> (try (funext tt;simp only [Pi.neg_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Pi.pow_apply,Function.comp_apply,id_eq];done));ring
   have hm:=(zz6w (x:=x) (by linarith [hx.1])).const_add 2
   have hq:DerivAt (fun x:ℝ=> 2*(x-1)) 2 x:=by
     convert h1.const_mul 2 using 1 <;> (try with_reducible_and_instances rfl) <;> (try (funext tt;simp only [Pi.neg_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Pi.pow_apply,Function.comp_apply,id_eq];done));ring
   have:=(((hr.mul hm).div (hasDerivAt_id x) hx0).add (hasDerivAt_id x)).add
     ((hasDerivAt_const x (1:ℝ)).div hq posR)
   refine this.congr_deriv ?_
   simp only [id,Pi.mul_apply]
   field_simp
   ring
 have hcont:ContOn
     (fun x:ℝ=> (1-1/(2*x^2))*(2+(1/(x-1)-ln (x-1)))) (uIcc 2 3):=by
   rw [uIccLe numR]
   intro x hx
   have hx1:x-1≠0:=by linarith [hx.1]
   have hx0:2*x^2≠0:=by
     have:x≠0:=by linarith [hx.1]
     positivity
   exact ((contAtCst.sub (contAtCst.div
     (contAtCst.mul (contAtId.pow 2)) hx0)).mul
     (contAtCst.add ((contAtCst.div (contAtId.sub contAtCst)
       hx1).sub ((contAtId.sub contAtCst).log hx1)))).continuousWithinAt
 rw [intEqSubHasDerivAt hderiv (hcont.intervalIntegrable)]
 norm_num
 ring
lemma zz04 {s:ℝ} (hs:3≤ s):
   ((s-1)^2-1/2)*bigM s/s=∫ x in (s-1)..s,(1-1/(2*x^2))*bigM x:=by
 set g:ℝ→ℝ:=fun t=> ((t-1)^2-1/2)*bigM t/t-∫ x in (t-1)..t,mIntegrand x
 have hgc:ContOn g (Ici 3):=by
   refine ContinuousOn.sub ?_ ?_
   · refine ContinuousOn.div ?_ contOnId fun x hx=> by linarith [hx.out]
     exact (((contId.sub contConst).pow 2).sub contConst).continuousOn.mul
       cont_bigM.continuousOn
   · exact fun t _=> (zz0q zz7w t).continuousAt
       |>.continuousWithinAt
 have hgd:∀ t,3<t→DerivAt g 0 t:=by
   intro t ht
   have ht0:t≠0:=arith
   have ht1:t-1≠0:=arith
   have h1:DerivAt (fun x:ℝ=> x-1) 1 t:=(hasDerivAt_id t).sub_const 1
   have hr:DerivAt (fun x:ℝ=> (x-1)^2-1/2) (2*(t-1)) t:=by
     convert (h1.pow 2).sub_const (1/2) using 1 <;> (try with_reducible_and_instances rfl) <;> (try (funext tt;simp only [Pi.neg_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Pi.pow_apply,Function.comp_apply,id_eq];done));ring
   have:=((hr.mul (zz5l ht)).div (hasDerivAt_id t) ht0).sub
     (zz0q zz7w t)
   refine this.congr_deriv ?_
   rw [zz1x arith,zz1x arith]
   simp only [id,Pi.mul_apply]
   field_simp
   ring
 have h3:g 3=0:=by
   simp only [g]
   norm_num
   rw [zz3n,bigM_three]
   ring
 have hgs:g s=0:=(zz55 hgc hgd hs).trans h3
 have hint:∫ x in (s-1)..s,mIntegrand x=
     ∫ x in (s-1)..s,(1-1/(2*x^2))*bigM x:=by
   refine intCongr fun x hx=> ?_
   rw [uIccLe arith] at hx
   exact zz1x (by linarith [hx.1])
 simp only [g,hint] at hgs
 linarith
end Sieve
end
section
open Real Set Filter Topology MeasureTheory
namespace Sieve
lemma initW_mem {s:ℝ} (hs:s≤3):-(1/2)≤ initW s∧initW s≤1:=by
 unfold initW
 set y:=max s 2-1 with hy
 have hy1:1≤y:=by have:=leMaxR s 2;linarith
 have hy2:y≤2:=by have:max s 2≤3:=max_le hs numR;linarith
 have hlog0:0≤ln y:=logNN hy1
 have hlog1:ln y≤y-1:=logSubOne arith
 have h1:1/y≤1:=by rw [div_le_one arith];exact hy1
 have h2:1/2≤1/y:=oneDivLeOneDivLe arith hy2
 constructor <;> linarith
lemma zz1o {s:ℝ} (hs:s≤3):0<bigM s:=by
 rw [zz0c hs];linarith [(initW_mem hs).1]
lemma zz3x {s:ℝ} (hs:s≤3):|bigW s|≤bigM s/3:=by
 rw [zz4f hs,zz0c hs,abs_le]
 obtain ⟨h1,h2⟩:=initW_mem hs
 constructor <;> linarith
lemma weight_mem {x:ℝ} (hx:1≤x):0<1-1/(2*x^2)∧1-1/(2*x^2)≤1:=by
 have:1/(2*x^2)≤1/2:=by
   apply oneDivLeOneDivLe numR
   nlinarith
 have:0<1/(2*x^2):=posR
 constructor <;> linarith
lemma zz0d {g:ℝ→ℝ} (hg:Cont g) {a b:ℝ} (ha:0<a):
   ContOn (fun x=> (1-1/(2*x^2))*g x) (Icc a b):=by
 refine ContinuousOn.mul ?_ hg.continuousOn
 refine contOnConst.sub (contOnConst.div (contOnConst.mul
   (contOnId.pow 2)) fun x hx=> ?_)
 have:0<x:=ltLtLe ha hx.1
 positivity
lemma bigM_pos (s:ℝ):0<bigM s:=by
 rcases leTotal s 3 with hs | hs
 · exact zz1o hs
 refine zz0f (f:=bigM) (a0:=3) (a:=3) cont_bigM.continuousOn
   (fun x hx=> (zz1o hx.2).le) (zz1o leRfl) ?_ s hs
 intro t ht _ hpos
 have hpos':∀ x,x<t→0<bigM x:=fun x hx=> by
   rcases leTotal x 3 with h | h
   · exact zz1o h
   · exact hpos x ⟨h,hx⟩
 have hI:0<∫ x in (t-1)..t,(1-1/(2*x^2))*bigM x:=by
   refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun x hx=> ?_) arith
   · exact (zz0d cont_bigM arith).intervalIntegrable_of_Icc
       arith
   · exact mul_pos (weight_mem (by linarith [hx.1])).1 (hpos' x hx.2)
 rw [← zz04 ht.le] at hI
 have hr:0<(t-1)^2-1/2:=narith
 have ht0:0<t:=arith
 by_contra h
 push Not at h
 have:((t-1)^2-1/2)*bigM t/t≤0:=
   div_nonpos_of_nonpos_of_nonneg (mulNpNnNp hr.le h) ht0.le
 linarith
lemma zz1b {f:ℝ→ℝ} {a:ℝ} (h₁:AntitoneOn f (Iic a))
   (h₂:AntitoneOn f (Ici a)):Antitone f:=by
 intro s t hst
 rcases leTotal t a with hta | hta
 · exact h₁ (hst.trans hta) hta hst
 rcases leTotal a s with has | has
 · exact h₂ has hta hst
 exact (h₂ (le_refl a) hta hta).trans (h₁ has (le_refl a) has)
lemma antiOn_initW:AntitoneOn initW (Iic 3):=by
 intro s _ t _ hst
 unfold initW
 have h1:1≤ max s 2-1:=by have:=leMaxR s 2;linarith
 have h2:max s 2≤ max t 2:=max_le_max hst leRfl
 have h3:ln (max s 2-1)≤ln (max t 2-1):=logMono arith arith
 have h4:1/(max t 2-1)≤1/(max s 2-1):=
   oneDivLeOneDivLe arith arith
 linarith
lemma zz9z {g:ℝ→ℝ} (hg:Cont g):
   ContOn (fun x=> x/(x-1)^2*g (x-1)) (Ici 2):=by
 refine ContinuousOn.mul (contOnId.div ((contOnId.sub contOnConst).pow 2)
   fun x hx=> ?_) (hg.comp (contSubR 1)).continuousOn
 have:(2:ℝ)≤x:=hx
 have:0<x-1:=arith
 positivity
lemma zz2g {g:ℝ→ℝ} (hg:Cont g) {a b:ℝ} (ha:2≤a)
   (hb:2≤b):IntervalIntegrable (fun x=> x/(x-1)^2*g (x-1)) volume a b:=by
 refine ((zz9z hg).mono fun x hx=> ?_).intervalIntegrable
 rcases leTotal a b with h | h
 · rw [uIccLe h] at hx;exact ha.trans hx.1
 · rw [uIcc_of_ge h] at hx;exact hb.trans hx.1
lemma kernel_pos {x:ℝ} (hx:1<x):0<x/(x-1)^2:=by
 have:0<x-1:=arith
 positivity
lemma bigM_anti:Antitone bigM:=by
 refine zz1b (a:=3) ?_ ?_
 · intro s hs t ht hst
   rw [zz0c hs,zz0c ht]
   linarith [antiOn_initW hs ht hst]
 · intro s hs t ht hst
   have hs':(3:ℝ)≤ s:=hs
   have ht':(3:ℝ)≤t:=ht
   rw [zz6y hs',zz6y ht',
     ← intAddAdjacentIntervals
       (zz2g cont_bigM numR (b:=s) arith)
       (zz2g cont_bigM arith arith)]
   have:0≤∫ x in s..t,x/(x-1)^2*bigM (x-1):=
     intNn hst fun x hx=>
       (mul_pos (kernel_pos (by linarith [hx.1])) (bigM_pos _)).le
   linarith
lemma zz4g (s:ℝ):bigM s≤3:=by
 rcases leTotal s 2 with h | h
 · rw [bigM_le_two h]
 · exact (bigM_anti h).trans_eq bigM_two
lemma zz9p {s:ℝ} (hs:3≤ s):
   bigM s≤ s/((s-1)^2-1/2)*bigM (s-1):=by
 have hr:0<(s-1)^2-1/2:=narith
 have hs0:0<s:=arith
 have h:=zz04 hs
 have hle:∫ x in (s-1)..s,(1-1/(2*x^2))*bigM x≤
     ∫ _ in (s-1)..s,bigM (s-1):=by
   refine intMonoOn arith
     ((zz0d cont_bigM arith).intervalIntegrable_of_Icc
       arith) intervalIntegrable_const fun x hx=> ?_
   obtain ⟨h0,h1⟩:=weight_mem (x:=x) (by linarith [hx.1])
   calc (1-1/(2*x^2))*bigM x≤1*bigM x:=
         mulMonoR h1 (bigM_pos x).le
     _≤bigM (s-1):=by rw [oneMul];exact bigM_anti hx.1
 rw [intCst,← h] at hle
 simp only [sub_sub_cancel,smul_eq_mul,oneMul] at hle
 rw [div_mul_eq_mul_div,leDiv hr]
 rw [divLe hs0] at hle
 linarith
lemma bigM_le_exp (s:ℝ):bigM s≤3*exp 5*exp (-s):=by
 have base:∀ s:ℝ,s≤5→bigM s≤3*exp 5*exp (-s):=by
   intro s hs
   have:1≤exp 5*exp (-s):=by
     rw [← expAdd];exact one_le_exp arith
   nlinarith [zz4g s]
 have key:∀ n:ℕ,∀ s:ℝ,s≤n→bigM s≤3*exp 5*exp (-s):=by
   intro n
   induction n with
   | zero=> intro s hs;exact base s (by simp at hs;linarith)
   | succ n ih=>
     intro s hs
     rcases leTotal s 5 with h5 | h5
     · exact base s h5
     have h1:=zz9p (s:=s) arith
     have h2:=ih (s-1) (by push_cast at hs;linarith)
     have hr:0<(s-1)^2-1/2:=narith
     have hc:s/((s-1)^2-1/2)≤exp (-1):=by
       rw [divLe hr,exp_neg,← div_eq_inv_mul,leDiv (expPos 1)]
       nlinarith [exp_one_lt_d9]
     calc bigM s≤ s/((s-1)^2-1/2)*bigM (s-1):=h1
       _≤exp (-1)*(3*exp 5*exp (-(s-1))):=
         mulLeMul hc h2 (bigM_pos _).le (expPos _).le
       _=3*exp 5*exp (-s):=by
         rw [show -s=-1+-(s-1) by ring,expAdd];ring
 exact key ⌈s⌉₊ s (leCeil s)
lemma lim_bigM_atTop:Tends bigM top (𝓝 0):=by
 have h:Tends (fun s=> 3*exp 5*exp (-s)) top (𝓝 0):=by
   simpa using tendsto_exp_neg_atTop_nhds_zero.const_mul (3*exp 5)
 exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
   (fun s=> (bigM_pos s).le) bigM_le_exp
lemma lemma6_aux {r x M:ℝ} (hr:r≠0) (hx:x≠0):
   1/(3*r)*((1-1/(2*x^2))*M)-M/3/x^2=
     M*(x^2-1/2-r)/(3*r*x^2):=by
 field_simp
lemma abs_bigW_lt {s:ℝ} (hs:3≤ s):|bigW s|<bigM s/3:=by
 refine sub_pos.1 <| zz0f (f:=fun s=> bigM s/3-|bigW s|) (a0:=2)
   (a:=3) ((cont_bigM.div_const 3).sub cont_bigW.abs).continuousOn
   (fun x hx=> subNn.2 (zz3x hx.2)) ?_ ?_ s hs
 · rw [bigM_three,bigW_three,abs_of_neg (by linarith [log_two_gt_d9])]
   linarith [logTwoLtD9]
 intro t ht hall _
 have ht0:0<t:=arith
 have hr:0<(t-1)^2-1/2:=narith
 have hx0:∀ x∈Icc (t-1) t,x^2≠0:=fun x hx=>
   pow_ne_zero 2 (by linarith [hx.1])
 have hcW:ContOn (fun x=> |bigW x/x^2|) (Icc (t-1) t):=
   (cont_bigW.continuousOn.div (contOnId.pow 2) hx0).abs
 have hcM:ContOn (fun x=> bigM x/3/x^2) (Icc (t-1) t):=
   (cont_bigM.div_const 3).continuousOn.div (contOnId.pow 2) hx0
 have hcM':ContOn (fun x=> 1/(3*((t-1)^2-1/2))*
     ((1-1/(2*x^2))*bigM x)) (Icc (t-1) t):=
   contOnConst.mul (zz0d cont_bigM arith)
 have h1:|bigW t|≤t*∫ x in (t-1)..t,|bigW x/x^2|:=by
   rw [zz61 ht.le,abs_mul,abs_neg,absPos ht0]
   exact mulMonoL (intervalIntegral.abs_integral_le_integral_abs
     arith) ht0.le
 have h2:∫ x in (t-1)..t,|bigW x/x^2|≤∫ x in (t-1)..t,bigM x/3/x^2:=by
   refine intMonoOn arith (hcW.intervalIntegrable_of_Icc
     arith) (hcM.intervalIntegrable_of_Icc arith) fun x hx=> ?_
   have hx2:0<x^2:=pow_pos (by linarith [hx.1]) 2
   rw [abs_div,absPos hx2]
   have:=hall x ⟨by linarith [hx.1],hx.2⟩
   exact divMonoR arith hx2.le
 have hpt:∀ x,t-1<x→0<1/(3*((t-1)^2-1/2))*
     ((1-1/(2*x^2))*bigM x)-bigM x/3/x^2:=by
   intro x hx
   have hx':0<x:=arith
   rw [lemma6_aux hr.ne' hx'.ne']
   have:0<x^2-1/2-((t-1)^2-1/2):=narith
   have:=bigM_pos x
   positivity
 have h3:∫ x in (t-1)..t,bigM x/3/x^2<∫ x in (t-1)..t,
     1/(3*((t-1)^2-1/2))*((1-1/(2*x^2))*bigM x):=by
   refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
     arith hcM hcM' (fun x hx=> (sub_pos.1 (hpt x hx.1)).le)
     ⟨t,⟨arith,leRfl⟩,sub_pos.1 (hpt t arith)⟩
 rw [intCstMul,← zz04 ht.le] at h3
 have h4:t*(1/(3*((t-1)^2-1/2))*(((t-1)^2-1/2)*bigM t/t))=
     bigM t/3:=by
   generalize (t-1)^2-1/2=r at hr ⊢
   field_simp
 have:=mulLtMulPosL h3 ht0
 rw [h4] at this
 have:=mulMonoL h2 ht0.le
 linarith
lemma abs_bigW_le (s:ℝ):|bigW s|≤bigM s/3:=by
 rcases leTotal s 3 with hs | hs
 · exact zz3x hs
 · exact (abs_bigW_lt hs).le
end Sieve
end
section
open Real Set Filter Topology MeasureTheory
namespace Sieve
def majf (s:ℝ):ℝ:=(bigM s+bigW s)/2
def majF (s:ℝ):ℝ:=(bigM s-bigW s)/2
def majG (r:ℕ) (s:ℝ):ℝ:=if Even r then majf s else majF s
lemma zz0v {r:ℕ} (hr:Even r):majG r=majf:=by
 ext s;simp [majG,hr]
lemma majG_of_odd {r:ℕ} (hr:Odd r):majG r=majF:=by
 ext s;simp [majG,Nat.not_even_iff_odd.2 hr]
lemma cont_majf:Cont majf:=
 (cont_bigM.add cont_bigW).div_const 2
lemma cont_majF:Cont majF:=
 (cont_bigM.sub cont_bigW).div_const 2
lemma cont_majG (r:ℕ):Cont (majG r):=by
 rcases Nat.even_or_odd r with hr | hr
 · rw [zz0v hr];exact cont_majf
 · rw [majG_of_odd hr];exact cont_majF
lemma zz4d {s:ℝ} (hs:s≤3):majF s=1:=by
 simp only [majF,zz0c hs,zz4f hs];ring
lemma majf_eq {s:ℝ} (hs:2≤ s) (hs':s≤3):
   majf s=1+1/(s-1)-ln (s-1):=by
 simp only [majf,bigM_eq hs hs',bigW_eq hs hs'];ring
lemma majf_le_two {s:ℝ} (hs:s≤2):majf s=2:=by
 simp only [majf,bigM_le_two hs,bigW_le_two hs];norm_num
lemma majf_mem (s:ℝ):bigM s/3≤ majf s∧majf s≤2*bigM s/3:=by
 have:=abs_le.1 (abs_bigW_le s)
 unfold majf;constructor <;> linarith [this.1,this.2]
lemma majF_mem (s:ℝ):bigM s/3≤ majF s∧majF s≤2*bigM s/3:=by
 have:=abs_le.1 (abs_bigW_le s)
 unfold majF;constructor <;> linarith [this.1,this.2]
lemma majG_mem (r:ℕ) (s:ℝ):bigM s/3≤ majG r s∧majG r s≤2*bigM s/3:=by
 unfold majG;split_ifs
 · exact majf_mem s
 · exact majF_mem s
lemma majG_pos (r:ℕ) (s:ℝ):0< majG r s:=
 ltLtLe (by linarith [bigM_pos s]) (majG_mem r s).1
lemma majf_pos (s:ℝ):0< majf s:=by
 simpa [zz0v (⟨0,rfl⟩:Even 0)] using majG_pos 0 s
lemma majF_pos (s:ℝ):0< majF s:=by
 simpa [majG_of_odd odd_one] using majG_pos 1 s
lemma zz5k {s:ℝ} (hs:3<s):
   DerivAt majF (-(s/(s-1)^2*majf (s-1))) s:=by
 refine ((zz5l hs).sub (zz83 hs)).div_const 2 |>.congr_deriv ?_
 simp only [majf];ring
lemma zz5b {s:ℝ} (hs:3≤ s):
   HasDerivWithinAt majf (-(s/(s-1)^2*majF (s-1))) (Ici s) s:=by
 refine ((zz5d hs).add (zz5c hs)).div_const 2
   |>.congr_deriv ?_
 simp only [majF];ring
lemma zz5j {s:ℝ} (hs:2<s):
   DerivAt majf (-(s/(s-1)^2*majF (s-1))) s:=by
 have hexp:∀ x,2<x→x≤4→DerivAt (fun x=> 1+(1/(x-1)-ln (x-1)))
     (-(x/(x-1)^2*majF (x-1))) x:=by
   intro x hx hx4
   rw [zz4d arith,mulOne]
   exact (zz6w arith).const_add 1
 have heq:∀ x,2≤x→x≤3→majf x=1+(1/(x-1)-ln (x-1)):=by
   intro x hx hx3;rw [majf_eq hx hx3];ring
 rcases lt_trichotomy s 3 with h3 | rfl | h3
 · refine (hexp s hs arith).congr_of_eventuallyEq ?_
   filter_upwards [Ioo_mem_nhds hs h3] with x hx
   exact heq x hx.1.le hx.2.le
 · have hl:HasDerivWithinAt majf (-(3/(3-1)^2*majF (3-1))) (Iic 3) 3:=by
     refine (hexp 3 numR numR).hasDerivWithinAt.congr_of_eventuallyEq ?_
       (heq 3 numR leRfl)
     filter_upwards [inter_mem_nhdsWithin (Iic 3) (Ioi_mem_nhds (show (2:ℝ)<3 by norm_num)),
       self_mem_nhdsWithin] with x hx _
     exact heq x hx.2.out.le hx.1
   have:=hl.union (zz5b leRfl)
   rwa [Iic_union_Ici,hasDerivWithinAt_univ] at this
 · refine ((zz5l h3).add (zz83 h3)).div_const 2 |>.congr_deriv ?_
   simp only [majF];ring
lemma zz68 (r:ℕ) {t:ℝ} (ht:(5+(-1)^r)/2<t):
   DerivAt (majG (r+1)) (-(majG r (t-1)*t/(t-1)^2)) t:=by
 rcases Nat.even_or_odd r with hr | hr
 · rw [majG_of_odd hr.add_one,zz0v hr]
   rw [hr.neg_one_pow] at ht
   exact (zz5k arith).congr_deriv ringR
 · rw [zz0v hr.add_one,majG_of_odd hr]
   rw [hr.neg_one_pow] at ht
   exact (zz5j arith).congr_deriv ringR
lemma majF_anti:Antitone majF:=by
 refine zz1b (a:=3) ?_ ?_
 · intro s hs t ht _
   rw [zz4d hs,zz4d ht]
 · refine antitoneOn_of_deriv_nonpos (convex_Ici 3) cont_majF.continuousOn
     (fun x hx=> ?_) (fun x hx=> ?_) <;> rw [interior_Ici] at hx
   · exact (zz5k hx).differentiableAt.differentiableWithinAt
   · rw [(zz5k hx).deriv]
     have:=mul_pos (kernel_pos (by linarith [hx.out]:(1:ℝ)<x)) (majf_pos (x-1))
     linarith
lemma majf_anti:Antitone majf:=by
 refine zz1b (a:=2) ?_ ?_
 · intro s hs t ht _
   rw [majf_le_two hs,majf_le_two ht]
 · refine antitoneOn_of_deriv_nonpos (convex_Ici 2) cont_majf.continuousOn
     (fun x hx=> ?_) (fun x hx=> ?_) <;> rw [interior_Ici] at hx
   · exact (zz5j hx).differentiableAt.differentiableWithinAt
   · rw [(zz5j hx).deriv]
     have:=mul_pos (kernel_pos (by linarith [hx.out]:(1:ℝ)<x)) (majF_pos (x-1))
     linarith
lemma zz8j (r:ℕ):Tends (majG r) top (𝓝 0):=by
 have h:Tends (fun s=> 2*bigM s/3) top (𝓝 0):=by
   simpa using (lim_bigM_atTop.const_mul 2).div_const 3
 exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
   (fun s=> (majG_pos r s).le) fun s=> (majG_mem r s).2
lemma zzbm:Tends majf top (𝓝 0):=by
 simpa [zz0v (⟨0,rfl⟩:Even 0)] using zz8j 0
lemma zzbn:Tends majF top (𝓝 0):=by
 simpa [majG_of_odd odd_one] using zz8j 1
end Sieve
end
section
open Real Set Filter Topology MeasureTheory
namespace Sieve
lemma zz6x {s:ℝ} (hs:3≤ s):
   bigM (s-1/2)≤2*(s-1)^2/s*bigM s:=by
 have hs0:0<s:=arith
 have hy:0<(s-1)^2:=narith
 have hs1:s-1≠0:=arith
 have hwc:=zz0d cont_bigM (a:=s-1) (b:=s) arith
 have hI:∀ a b,s-1≤a→a≤b→b≤ s→
     IntervalIntegrable (fun x=> (1-1/(2*x^2))*bigM x) volume a b:=
   fun a b ha hab hb=> (hwc.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
 have hsplit:=intAddAdjacentIntervals
   (hI (s-1) (s-1/2) leRfl arith arith)
   (hI (s-1/2) s arith arith leRfl)
 have h2:0≤∫ x in (s-1/2)..s,(1-1/(2*x^2))*bigM x:=
   intNn arith fun x hx=>
     (mul_pos (weight_mem (by linarith [hx.1])).1 (bigM_pos x)).le
 have h1:∫ _ in (s-1)..(s-1/2),(1-1/(2*(s-1)^2))*bigM (s-1/2)≤
     ∫ x in (s-1)..(s-1/2),(1-1/(2*x^2))*bigM x:=by
   refine intMonoOn arith intervalIntegrable_const
     (hI _ _ leRfl arith arith) fun x hx=> ?_
   have hw:1-1/(2*(s-1)^2)≤1-1/(2*x^2):=by
     have:1/(2*x^2)≤1/(2*(s-1)^2):=
       oneDivLeOneDivLe posR (by nlinarith [hx.1])
     linarith
   exact mulLeMul hw (bigM_anti hx.2) (bigM_pos _).le
     (weight_mem (by linarith [hx.1])).1.le
 rw [intCst,smul_eq_mul] at h1
 have key:=zz04 hs
 rw [← hsplit] at key
 have:(s-1/2-(s-1))*((1-1/(2*(s-1)^2))*bigM (s-1/2))≤
     ((s-1)^2-1/2)*bigM s/s:=arith
 have e1:(s-1/2-(s-1))*((1-1/(2*(s-1)^2))*bigM (s-1/2))=
     ((s-1)^2-1/2)*bigM (s-1/2)/(2*(s-1)^2):=by
   field_simp;ring
 rw [e1,div_le_div_iff₀ posR hs0] at this
 have hr:0<(s-1)^2-1/2:=narith
 rw [div_mul_eq_mul_div,leDiv hs0]
 nlinarith
lemma zz7x {s:ℝ} (hs:3≤ s):bigM (s-1)<4*s^2*bigM s:=by
 have hs0:0<s:=arith
 have hB:=zz6x hs
 have hMs:=bigM_pos s
 rcases leTotal s (7/2) with h | h
 · have h1:bigM (s-1)≤3:=zz4g _
   have h2:bigM 3≤bigM (s-1/2):=bigM_anti arith
   rw [bigM_three] at h2
   have h3:2*(s-1)^2/s≤ s^2:=by
     rw [divLe hs0];nlinarith
   have:=mulMonoR h3 hMs.le
   nlinarith [logTwoLtD9]
 · have hA:=zz6x (s:=s-1/2) arith
   rw [show s-1/2-1/2=s-1 by ring] at hA
   have h3:2*(s-1/2-1)^2/(s-1/2)<2*s:=by
     rw [div_lt_iff₀ arith];nlinarith
   have h4:2*(s-1)^2/s<2*s:=by
     rw [div_lt_iff₀ hs0];nlinarith
   have h5:0<2*(s-1)^2/s:=div_pos narith hs0
   calc bigM (s-1)≤2*(s-1/2-1)^2/(s-1/2)*bigM (s-1/2):=hA
     _≤2*(s-1/2-1)^2/(s-1/2)*(2*(s-1)^2/s*bigM s):=
       mulMonoL hB (divNN posR arith)
     _<2*s*(2*s*bigM s):=by
       apply mul_lt_mul' h3.le (mulLtMulPosR h4 hMs) posR arith
     _=4*s^2*bigM s:=ringR
lemma zz1t (a:ℝ) {l:ℝ} (hl:l≠0):
   ∫ x in a..(a+1),exp (-(l*(x-a)))=(1-exp (-l))/l:=by
 have hderiv:∀ x∈uIcc a (a+1),DerivAt (fun x=> -exp (-(l*(x-a)))/l)
     (exp (-(l*(x-a)))) x:=by
   intro x _
   have h:=((((hasDerivAt_id' x).sub_const a).const_mul l).neg).exp.neg.div_const l
   refine h.congr_deriv ?_
   simp only [Pi.neg_apply]
   field_simp
 rw [intEqSubHasDerivAt hderiv
   ((by fun_prop:Continuous fun x=> exp (-(l*(x-a)))).intervalIntegrable _ _)]
 simp only [add_sub_cancel_left,mulOne,sub_self,mulZero,neg_zero,exp_zero]
 ring
lemma log_four_lt:ln 4<1.3863:=by
 rw [show (4:ℝ)=2^2 by norm_num,log_pow]
 have:=logTwoLtD9
 push_cast
 linarith
lemma zzaj {t q L:ℝ} (ht0:0<t) (hq1:1<q)
   (hq2:q^2=t-1) (hL:1<L) (hLt:ln t≤L+1/(t-1)):
   ln t*(t/((t-1)^2-1/2)*((1-q⁻¹)/(L/2)))<
     2*(t/(t-1)^2):=by
 have hq0:0<q:=by linarith only [hq1]
 have hq4:0<q^4-1/2:=by
   linarith only [one_lt_pow₀ hq1 (by decide:4≠0)]
 have hL0:0<L:=by linarith only [hL]
 have hD:0<L*q*(q^4-1/2):=posR
 have hy:(t-1)^2=q^4:=by rw [← hq2];ring
 have e1:ln t*(t/((t-1)^2-1/2)*((1-q⁻¹)/(L/2)))=
     t*(2*(ln t*(q-1))/(L*q*(q^4-1/2))):=by
   rw [hy]
   field_simp
 have e2:2*(t/(t-1)^2)=t*(2/q^4):=by
   rw [hy];ring
 rw [e1,e2]
 refine mulLtMulPosL ?_ ht0
 rw [div_lt_div_iff₀ hD posR]
 have hLt':ln t≤L+1/q^2:=by rwa [hq2]
 have h1:=mulMonoR hLt'
   (show 0≤(q-1)*q^4 by have:0≤q-1:=arith;positivity)
 have h2:(L+1/q^2)*((q-1)*q^4)=L*(q-1)*q^4+(q-1)*q^2:=by
   field_simp
 have h3:L*(q-1)*q^4+(q-1)*q^2<L*q*(q^4-1/2):=by
   have hA:0<q^4-q/2:=by
     have hcube:=mulLtMulPosR (one_lt_pow₀ hq1 (by decide:3≠0)) hq0
     nlinarith only [hcube,hq0]
   have hB':0<q^2*q*(q-1)+q*(q-1/2):=by
     have:0<q-1:=arith
     have:0<q-1/2:=arith
     positivity
   nlinarith [mulLtMulPosR hL hA]
 nlinarith
lemma zzax {t:ℝ} (ht:2≤t):
   ln t*bigM t<2*(t/(t-1)^2)*bigM (t-1):=by
 refine sub_pos.1 <| zz0f
   (f:=fun t=> 2*(t/(t-1)^2)*bigM (t-1)-ln t*bigM t) (a0:=2) (a:=2)
   ?_ ?_ ?_ ?_ t ht
 · refine ContinuousOn.sub (ContinuousOn.mul (contOnConst.mul
     (contOnId.div ((contOnId.sub contOnConst).pow 2) fun x hx=> ?_))
     (cont_bigM.comp (contSubR 1)).continuousOn)
     ((continuousOn_log.mono fun x hx=> ?_).mul cont_bigM.continuousOn)
   · have:0<x-1:=by linarith [hx.out]
     positivity
   · simp only [mem_compl_iff,memSingIff];linarith [hx.out]
 · intro x hx
   obtain rfl:x=2:=le_antisymm hx.2 hx.1
   rw [show (2:ℝ)-1=1 by norm_num,bigM_le_two numR,bigM_two]
   linarith [logTwoLtD9]
 · rw [show (2:ℝ)-1=1 by norm_num,bigM_le_two numR,bigM_two]
   linarith [logTwoLtD9]
 intro t ht _ hpos
 show 0<2*(t/(t-1)^2)*bigM (t-1)-ln t*bigM t
 rw [sub_pos]
 have ht0:0<t:=arith
 have hB:=bigM_pos (t-1)
 have hlog0:0≤ln t:=logNN arith
 rcases leTotal t 3 with h3 | h3
 ·
   rw [bigM_le_two (show t-1≤2 by linarith)]
   have hl:ln t<1.3863:=(logMono ht0 arith).trans_lt log_four_lt
   have hk:3/4≤t/(t-1)^2:=by
     rw [leDiv (by have:0<t-1:=arith;positivity)]
     nlinarith
   have:=zz4g t
   nlinarith
 rcases leTotal t 4 with h4 | h4
 ·
   have hl:ln t<1.3863:=(logMono ht0 h4).trans_lt log_four_lt
   have hR:=zz9p h3
   have hy:4≤(t-1)^2:=narith
   have hr:0<(t-1)^2-1/2:=arith
   have key:ln t*(t/((t-1)^2-1/2))<2*(t/(t-1)^2):=by
     rw [mul_div_assoc',mul_div_assoc',div_lt_div_iff₀ hr arith]
     have:1<(2-ln t)*(t-1)^2:=narith
     nlinarith [mulLtMulPosL this ht0]
   calc ln t*bigM t≤ln t*(t/((t-1)^2-1/2)*bigM (t-1)):=
         mulMonoL hR hlog0
     _=ln t*(t/((t-1)^2-1/2))*bigM (t-1):=ringR
     _<2*(t/(t-1)^2)*bigM (t-1):=mulLtMulPosR key hB
 set L1:=ln (t-1) with hL₁
 set l:=L1/2 with hl
 have hL₁1:1<L1:=by
   rw [hL₁,lt_log_iff_exp_lt arith]
   linarith [exp_one_lt_d9]
 have hl0:0<l:=arith
 have hanti:AntitoneOn (fun x=> bigM x*exp (l*x)) (Icc (t-1) t):=by
   have hd:∀ x,3<x→DerivAt (fun x=> bigM x*exp (l*x))
       (-(x/(x-1)^2*bigM (x-1))*exp (l*x)+bigM x*(exp (l*x)*l)) x:=
     fun x hx=> (zz5l hx).mul (((hasDerivAt_id x).const_mul l).exp.congr_deriv
       (by simp))
   refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
     (cont_bigM.mul (contConst.mul contId).rexp).continuousOn
     (fun x hx=> ?_) (fun x hx=> ?_) <;> rw [interior_Icc] at hx
   · exact (hd x (by linarith [hx.1])).differentiableAt.differentiableWithinAt
   · rw [(hd x (by linarith [hx.1])).deriv]
     have hfx:=hpos x ⟨by linarith [hx.1],hx.2⟩
     have hlx:L1≤ln x:=logMono arith hx.1.le
     have hMx:=bigM_pos x
     have:l*bigM x<x/(x-1)^2*bigM (x-1):=narith
     have he:=expPos (l*x)
     nlinarith
 have hbound:∀ x∈Icc (t-1) t,
     (1-1/(2*x^2))*bigM x≤bigM (t-1)*exp (-(l*(x-(t-1)))):=by
   intro x hx
   have h:=hanti ⟨leRfl,arith⟩ hx hx.1
   simp only at h
   have hw:=weight_mem (x:=x) (by linarith [hx.1])
   have hMx:=bigM_pos x
   have e:bigM (t-1)*exp (-(l*(x-(t-1))))=
       bigM (t-1)*exp (l*(t-1))/exp (l*x):=by
     rw [divEqMulInv,← exp_neg,mulAssoc,← expAdd];ring_nf
   rw [e,leDiv (expPos _)]
   calc (1-1/(2*x^2))*bigM x*exp (l*x)≤1*bigM x*exp (l*x):=by
         gcongr;exact hw.2
     _≤_:=by rw [oneMul];exact h
 have hint:((t-1)^2-1/2)*bigM t/t≤bigM (t-1)*((1-exp (-l))/l):=by
   rw [zz04 h3,← zz1t (t-1) hl0.ne',
     sub_add_cancel,← intCstMul]
   refine intMonoOn arith
     ((zz0d cont_bigM arith).intervalIntegrable_of_Icc
       arith) ((by fun_prop:Continuous fun x=>
         bigM (t-1)*exp (-(l*(x-(t-1))))).intervalIntegrable _ _) hbound
 set q:=exp l with hq
 have hq2:q^2=t-1:=by
   rw [hq,sq,← expAdd,show l+l=L1 by rw [hl];ring,hL₁,expLog arith]
 have hq1:1<q:=one_lt_exp_iff.2 hl0
 have hel:exp (-l)=q⁻¹:=by rw [exp_neg]
 have hLt:ln t≤L1+1/(t-1):=by
   have:=logSubOne (div_pos ht0 (by linarith:(0:ℝ)<t-1))
   rw [log_div arith arith] at this
   have:t-1≠0:=arith
   have e:t/(t-1)-1=1/(t-1):=by field_simp;ring
   linarith
 rw [hel] at hint
 have hr:0<(t-1)^2-1/2:=narith
 have hMt:bigM t≤t/((t-1)^2-1/2)*(bigM (t-1)*((1-q⁻¹)/l)):=by
   rw [div_mul_eq_mul_div,leDiv hr]
   rw [divLe ht0] at hint
   linarith
 have key:=zzaj ht0 hq1 hq2 hL₁1 hLt
 calc ln t*bigM t≤ln t*(t/((t-1)^2-1/2)*(bigM (t-1)*((1-q⁻¹)/l))):=
       mulMonoL hMt hlog0
   _=ln t*(t/((t-1)^2-1/2)*((1-q⁻¹)/l))*bigM (t-1):=ringR
   _<2*(t/(t-1)^2)*bigM (t-1):=mulLtMulPosR key hB
lemma zz5v (r:ℕ) {t:ℝ} (ht:2≤t):
   majG (r+1) t*(t-1)^2*ln t/(majG r (t-1)*t)<4:=by
 have h:=zzax ht
 have ht0:0<t:=arith
 have hy:0<(t-1)^2:=narith
 have hlog:0≤ln t:=logNN arith
 have hG:=majG_mem (r+1) t
 have hG':=majG_mem r (t-1)
 have hGpos:=majG_pos r (t-1)
 rw [div_lt_iff₀ (mul_pos hGpos ht0)]
 have h1:majG (r+1) t*(t-1)^2*ln t≤2*bigM t/3*(t-1)^2*ln t:=
   mulMonoR (mulMonoR hG.2 hy.le) hlog
 have h2:ln t*bigM t*(t-1)^2<2*t*bigM (t-1):=by
   have ht1:t-1≠0:=arith
   have:=mulLtMulPosR h hy
   rwa [show 2*(t/(t-1)^2)*bigM (t-1)*(t-1)^2=2*t*bigM (t-1) by
     field_simp] at this
 nlinarith
def lemma9Fun (s:ℝ):ℝ:=exp (-(s*ln s+s*ln (ln s)+2*s))
lemma contOn_lemma9Fun:ContOn lemma9Fun (Ici 3):=by
 unfold lemma9Fun
 have hlog:ContOn ln (Ici 3):=continuousOn_log.mono fun x hx=> by
   simp only [mem_compl_iff,memSingIff];linarith [hx.out]
 have hloglog:ContOn (fun x=> ln (ln x)) (Ici 3):=
   ContinuousOn.log hlog fun x hx=> (logPos (by linarith [hx.out])).ne'
 exact ((((contOnId.mul hlog).add (contOnId.mul hloglog)).add
   (contOnConst.mul contOnId)).neg).rexp
lemma zz0j {x:ℝ} (hx:3≤x):1≤ln x:=by
 rw [le_log_iff_exp_le arith]
 linarith [exp_one_lt_d9]
lemma zzak {x:ℝ} (hx:3≤x):lemma9Fun x≤1:=by
 unfold lemma9Fun
 rw [exp_le_one_iff,neg_nonpos]
 have h1:=logNN (zz0j hx)
 have h2:=logNN (show 1≤x by linarith)
 have:0≤x:=arith
 positivity
lemma zzbo {s x:ℝ} (hs:4≤ s) (hx:s-1≤x) (hxs:x≤ s):
   (ln (s-1)+ln (ln (s-1))+3)*(s-x)≤
     (s*ln s+s*ln (ln s)+2*s)-(x*ln x+x*ln (ln x)+2*x):=by
 have hx0:0<x:=arith
 have hs0:0<s:=arith
 have h1:(s-x)*(1+ln x)≤ s*ln s-x*ln x:=by
   have:=logSubOne (div_pos hx0 hs0)
   rw [log_div hx0.ne' hs0.ne'] at this
   have e:s*(x/s-1)=x-s:=by field_simp
   nlinarith
 have h2:ln (s-1)≤ln x:=logMono arith hx
 have hl1:1≤ln (s-1):=zz0j arith
 have h3:ln (ln (s-1))≤ln (ln x):=logMono arith h2
 have h4:ln (ln x)≤ln (ln s):=logMono arith (logMono hx0 hxs)
 have h5:0≤ln (ln (s-1)):=logNN hl1
 have hsx:0≤ s-x:=arith
 nlinarith [mulMonoL h2 hsx,mulMonoL h3 hsx,
   mulMonoL h4 hs0.le]
lemma zz58 {s x:ℝ} (hs:4≤ s) (hx:s-1≤x) (hxs:x≤ s):
   let l:=ln (s-1)+ln (ln (s-1))+3
   (1-1/(2*(s-1)^2))*(lemma9Fun s*exp l)*
     exp (-(l*(x-(s-1))))≤(1-1/(2*x^2))*lemma9Fun x:=by
 dsimp only
 set l:=ln (s-1)+ln (ln (s-1))+3
 have hweight:1-1/(2*(s-1)^2)≤1-1/(2*x^2):=by
   have hrecip:1/(2*x^2)≤1/(2*(s-1)^2):=
     oneDivLeOneDivLe (by nlinarith only [hs]) (by nlinarith only [hs,hx])
   linarith only [hrecip]
 have hexp:lemma9Fun s*exp l*exp (-(l*(x-(s-1))))≤lemma9Fun x:=by
   unfold lemma9Fun
   rw [← expAdd,← expAdd,exp_le_exp]
   have hconvex:=zzbo hs hx hxs
   dsimp only [l]
   linarith only [hconvex]
 rw [mulAssoc]
 exact mulLeMul hweight hexp (by unfold lemma9Fun;positivity)
   (weight_mem (by linarith only [hs,hx])).1.le
lemma zz3l {s:ℝ} (hs:4≤ s):
   let l:=ln (s-1)+ln (ln (s-1))+3
   1≤(1-1/(2*(s-1)^2))*(exp l*((1-exp (-l))/l))*
     (s/((s-1)^2-1/2)):=by
 dsimp only
 set L:=ln (s-1) with hL
 set l:=L+ln L+3 with hl
 set w0:=1-1/(2*(s-1)^2) with hw0
 have hL1:1≤L:=zz0j arith
 have hlogL:ln L≤L-1:=logSubOne arith
 have hlogL0:0≤ln L:=logNN hL1
 have hl0:0<l:=by linarith only [hL1,hlogL0,hl]
 have hr:0<(s-1)^2-1/2:=by nlinarith only [hs]
 have hel:exp l=(s-1)*L*exp 3:=by
   rw [hl,expAdd,expAdd,hL,expLog arith,expLog arith]
 have he3:20≤exp 3:=by
   have:exp 3=exp 1^3:=by rw [← exp_nat_mul];norm_num
   rw [this]
   have h:=pow_le_pow_left₀ numR exp_one_gt_d9.le 3
   norm_num at h
   linarith
 have hexp_gain:l*(s-1)^2≤ s*(exp l-1):=by
   rw [hel]
   have hy:3≤ s-1:=arith
   have h0:0≤(s-1)*L:=posR
   have:20*((s-1)*L)≤(s-1)*L*exp 3:=by
     nlinarith [mulMonoL he3 h0]
   nlinarith [mulMonoL hL1 (by nlinarith:(0:ℝ)≤(s-1)^2)]
 have hexp_cancel:exp l*(1-exp (-l))=exp l-1:=by
   rw [mul_sub,mulOne,← expAdd];simp
 have hweight_cancel:w0/((s-1)^2-1/2)=1/(s-1)^2:=by
   have:s-1≠0:=arith
   rw [hw0,div_eq_div_iff hr.ne' posR]
   field_simp
 have hfactor:w0*(exp l*((1-exp (-l))/l))*(s/((s-1)^2-1/2))=
     s*(exp l-1)/(l*(s-1)^2):=by
   rw [← hexp_cancel]
   calc w0*(exp l*((1-exp (-l))/l))*(s/((s-1)^2-1/2))
       =w0/((s-1)^2-1/2)*(s*(exp l*(1-exp (-l)))/l):=ringR
     _=_:=by rw [hweight_cancel];field_simp
 rw [hfactor,leDiv (mul_pos hl0 narith),oneMul]
 exact hexp_gain
lemma zz7i {s:ℝ} (hs:4≤ s):
   lemma9Fun s≤ s/((s-1)^2-1/2)*
     ∫ x in (s-1)..s,(1-1/(2*x^2))*lemma9Fun x:=by
 set l:=ln (s-1)+ln (ln (s-1))+3
 set w0:=1-1/(2*(s-1)^2)
 have hL1:1≤ln (s-1):=zz0j (by linarith only [hs])
 have hl0:0<l:=by
   dsimp only [l]
   linarith only [hL1,logNN hL1]
 have hr:0<(s-1)^2-1/2:=by nlinarith only [hs]
 have hint:w0*(lemma9Fun s*exp l)*((1-exp (-l))/l)≤
     ∫ x in (s-1)..s,(1-1/(2*x^2))*lemma9Fun x:=by
   have hexp:=zz1t (s-1) hl0.ne'
   rw [sub_add_cancel] at hexp
   rw [← hexp,← intCstMul]
   refine intMonoOn (by linarith only)
     ((by fun_prop:Continuous fun x=>
       w0*(lemma9Fun s*exp l)*exp (-(l*(x-(s-1))))).intervalIntegrable _ _)
     ?_ (fun x hx=> zz58 hs hx.1 hx.2)
   refine ContinuousOn.intervalIntegrable_of_Icc (by linarith only) ?_
   refine ContinuousOn.mul (contOnConst.sub (contOnConst.div
     (contOnConst.mul (contOnId.pow 2)) fun x hx=> ?_))
     (contOn_lemma9Fun.mono fun x hx=> by
       simp only [mem_Ici];linarith only [hs,hx.1])
   have:0<x:=by linarith only [hs,hx.1]
   positivity
 have hF:0<lemma9Fun s:=expPos _
 calc
   lemma9Fun s≤lemma9Fun s*(w0*(exp l*((1-exp (-l))/l))*
       (s/((s-1)^2-1/2))):=
     le_mul_of_one_le_right hF.le (zz3l hs)
   _=s/((s-1)^2-1/2)*
       (w0*(lemma9Fun s*exp l)*((1-exp (-l))/l)):=ringR
   _≤_:=mulMonoL hint (divNN (by linarith only [hs]) hr.le)
lemma zza0 {s:ℝ} (hs:3≤ s):bigM 4/2*lemma9Fun s<bigM s:=by
 set κ:=bigM 4/2 with hκ
 have hM4:=bigM_pos 4
 have hinit:∀ x∈Icc (3:ℝ) 4,0<bigM x-κ*lemma9Fun x:=by
   intro x hx
   have h1:=zzak hx.1
   have h2:bigM 4≤bigM x:=bigM_anti hx.2
   have h3:κ*lemma9Fun x≤κ:=by
     have:0≤κ:=posR
     nlinarith
   linarith
 rcases leTotal s 4 with h4 | h4
 · exact sub_pos.1 (hinit s ⟨hs,h4⟩)
 refine sub_pos.1 <| zz0f (f:=fun s=> bigM s-κ*lemma9Fun s) (a0:=3)
   (a:=4) (cont_bigM.continuousOn.sub (contOnConst.mul
     (contOn_lemma9Fun.mono fun x hx=> by simp only [mem_Ici] at hx ⊢;linarith)))
   (fun x hx=> (hinit x hx).le) (hinit 4 ⟨numR,leRfl⟩) ?_ s h4
 intro t ht hall hpos
 show 0<bigM t-κ*lemma9Fun t
 have hpos':∀ x∈Ioo (t-1) t,0<bigM x-κ*lemma9Fun x:=by
   intro x hx
   rcases leTotal x 4 with h | h
   · exact hinit x ⟨by linarith [hx.1],h⟩
   · exact hpos x ⟨h,hx.2⟩
 have ht0:0<t:=arith
 have hr:0<(t-1)^2-1/2:=narith
 have hcw:ContOn (fun x=> (1-1/(2*x^2))*(κ*lemma9Fun x)) (Icc (t-1) t):=by
   refine ContinuousOn.mul (contOnConst.sub (contOnConst.div
     (contOnConst.mul (contOnId.pow 2)) fun x hx=> ?_))
     (contOnConst.mul (contOn_lemma9Fun.mono fun x hx=> by
       simp only [mem_Ici];linarith [hx.1]))
   have:0<x:=by linarith [hx.1]
   positivity
 have hlt:∫ x in (t-1)..t,(1-1/(2*x^2))*(κ*lemma9Fun x)<
     ∫ x in (t-1)..t,(1-1/(2*x^2))*bigM x:=by
   refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
     arith hcw (zz0d cont_bigM arith) ?_ ?_
   · intro x hx
     have hw:=(weight_mem (x:=x) (by linarith [hx.1])).1
     rcases hx.2.lt_or_eq with h | rfl
     · exact mulMonoL (sub_pos.1 (hpos' x ⟨hx.1,h⟩)).le hw.le
     · exact mulMonoL (subNn.1 (hall x ⟨arith,leRfl⟩)) hw.le
   · refine ⟨t-1/2,⟨arith,arith⟩,?_⟩
     exact mulLtMulPosL (sub_pos.1 (hpos' _ ⟨arith,arith⟩))
       (weight_mem arith).1
 rw [← zz04 arith,intCongr
   (g:=fun x=> κ*((1-1/(2*x^2))*lemma9Fun x)) (fun x _=> by simp only;ring),
   intCstMul] at hlt
 have hsub:=zz7i ht.le
 have hκ0:0<κ:=posR
 have h1:κ*lemma9Fun t≤
     t/((t-1)^2-1/2)*(κ*∫ x in (t-1)..t,(1-1/(2*x^2))*lemma9Fun x):=by
   calc κ*lemma9Fun t≤κ*(t/((t-1)^2-1/2)*
         ∫ x in (t-1)..t,(1-1/(2*x^2))*lemma9Fun x):=
         mulMonoL hsub hκ0.le
     _=_:=ringR
 have h2:=mulLtMulPosL hlt (div_pos ht0 hr)
 have e:t/((t-1)^2-1/2)*(((t-1)^2-1/2)*bigM t/t)=bigM t:=by
   generalize (t-1)^2-1/2=r at hr ⊢
   field_simp
 rw [e] at h2
 linarith
lemma bigM_ge_exp:∃ κ>0,∀ s≥3,
   κ*exp (-(s*ln s+s*ln (ln s)+2*s))≤bigM s:=
 ⟨bigM 4/2,by linarith [bigM_pos 4],fun _ hs=> (zza0 hs).le⟩
lemma majG_ge_exp:∃ c:ℝ,∀ (r:ℕ) (s:ℝ),3≤ s→
   exp (-(s*ln s)-s*ln (ln s)-c*s)≤ majG r s:=by
 obtain ⟨κ,hκ,hM⟩:=bigM_ge_exp
 set K:=|ln (κ/3)|/3 with hK
 have hK0:0≤K:=posR
 refine ⟨2+K,fun r s hs=> ?_⟩
 have hG:=(majG_mem r s).1
 have h1:=hM s hs
 have hexp:exp (-(K*s))≤κ/3:=by
   calc exp (-(K*s))≤exp (ln (κ/3)):=by
         rw [exp_le_exp]
         have:-ln (κ/3)≤|ln (κ/3)|:=neg_le_abs _
         nlinarith
     _=κ/3:=expLog posR
 have e:exp (-(s*ln s)-s*ln (ln s)-(2+K)*s)=
     exp (-(K*s))*exp (-(s*ln s+s*ln (ln s)+2*s)):=by
   rw [← expAdd];ring_nf
 rw [e]
 calc exp (-(K*s))*exp (-(s*ln s+s*ln (ln s)+2*s))
     ≤κ/3*exp (-(s*ln s+s*ln (ln s)+2*s)):=
       mulMonoR hexp (expPos _).le
   _≤bigM s/3:=arith
   _≤ majG r s:=hG
end Sieve
end
section
open Real
namespace Sieve
def xi (y:ℝ):ℝ:=ln y/ln (ln (3*y))^(51/5:ℝ)
def delta (s y:ℝ):ℝ:=(1+s^2*ln s^21/ln y^2)^(5*s)
def Mval:Bool→ℝ→ℝ
 | true,s=> fSieve s
 | false,s=> FSieve s+max (3-s) 0
def G:Bool→ℝ→ℝ
 | true=> majf
 | false=> majF
def sMin:Bool→ℝ
 | true=> 2
 | false=> 1
end Sieve
end
section
open Real Set Filter Topology MeasureTheory
namespace Sieve
@[simp] lemma Mval_true (s:ℝ):Mval true s=fSieve s:=rfl
@[simp] lemma Mval_false (s:ℝ):Mval false s=FSieve s+max (3-s) 0:=rfl
lemma Mval_nn:∀ (lo:Bool) (s:ℝ),0≤Mval lo s
 | true,s=> fSieve_nn s
 | false,s=> add_nonneg (FSieve_nn s) (leMaxR _ _)
lemma Mval_anti:∀ lo,Antitone (Mval lo)
 | true=> fSieve_anti
 | false=> fun u v h=> by
   simp only [Mval_false]
   exact addLeAdd (FSieve_anti h) (max_le_max arith leRfl)
lemma zzc2:∀ (lo:Bool) (s:ℝ),Mval lo s≤MSieve s
 | true,s=> by
   have:=FSieve_nn s;have:=leMaxR (3-s) 0
   simp only [Mval_true,MSieve];linarith
 | false,s=> by
   have:=fSieve_nn s
   simp only [Mval_false,MSieve];linarith
lemma zz33 {s:ℝ} (hs:2≤ s):
   IntegrableOn (fun t=> max (3-(t-1)) 0/(t-1)) (Ioi s)∧
     g 2 s=∫ t in Ioi s,max (3-(t-1)) 0/(t-1):=by
 have hz:∀ t:ℝ,4≤t→max (3-(t-1)) 0/(t-1)=0:=fun t ht=> by
   rw [maxEqR arith,zero_div]
 rcases le_or_gt s 4 with hs4 | hs4
 · have heq:EqOn (fun t:ℝ=> max (3-(t-1)) 0/(t-1)) (fun t=> 3/(t-1)-1)
       (Icc s 4):=fun t ht=> by
     have:0<t-1:=by linarith [ht.1]
     simp only
     rw [maxEqL (by linarith [ht.2])]
     field_simp
   have hcont:ContOn (fun t:ℝ=> 3/(t-1)-1) (Icc s 4):=
     (contOnConst.div (contOnId.sub contOnConst) fun t ht=> by
       simp only [Pi.sub_apply,id];linarith [ht.1]).sub contOnConst
   obtain ⟨hI,hE⟩:=zz0b hs4
     (((hcont.congr heq).integrableOn_Icc).mono_set Ioc_subset_Icc_self) hz
   refine ⟨hI,?_⟩
   rw [hE,intCongr (heq.mono (uIccLe hs4).subset)]
   have hderiv:∀ t∈uIcc s 4,DerivAt (fun t=> 3*ln (t-1)-t) (3/(t-1)-1) t:=
     fun t ht=> by
       rw [uIccLe hs4] at ht
       have h1:t-1≠0:=by linarith [ht.1]
       have:=((((hasDerivAt_id' t).sub_const 1).log h1).const_mul 3).sub (hasDerivAt_id' t)
       convert this using 1 <;> (try with_reducible_and_instances rfl) <;> (try (funext tt;simp only [Pi.neg_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Pi.pow_apply,Function.comp_apply,id_eq];done));field_simp
   rw [intEqSubHasDerivAt hderiv
     (hcont.mono (uIccLe hs4).subset |>.intervalIntegrable),g_two_eq ⟨hs,hs4⟩,
     log_div numR arith]
   norm_num;ring
 · obtain ⟨hI,hE⟩:=zz0b leRfl (by simp) fun t ht=> hz t arith
   exact ⟨hI,by rw [hE,intervalIntegral.integral_same,zz17 hs4.le]⟩
lemma zz6e {s:ℝ} (hs:2≤ s):
   IntegrableOn (fun t=> Mval false (t-1)/(t-1)) (Ioi s):=by
 simp only [Mval_false,add_div]
 exact (zz21 hs).add (zz33 hs).1
lemma zz6f {s:ℝ} (hs:2≤ s):
   fSieve s=∫ t in Ioi s,Mval false (t-1)/(t-1):=by
 simp only [Mval_false,add_div]
 rw [integral_add (zz21 hs) (zz33 hs).1,
   ← (zz33 hs).2,zz54 hs]
lemma zz7a (s:ℝ):
   Mval false s=max (3-s) 0+∫ t in Ioi (max s 3),fSieve (t-1)/(t-1):=by
 have hF:FSieve s=FSieve (max s 3):=by
   rcases leTotal s 3 with h | h
   · rw [maxEqR h,zz82 h]
   · rw [maxEqL h]
 rw [Mval_false,hF,zz57 (leMaxR _ _),add_comm]
@[simp] lemma G_true:G true=majf:=rfl
@[simp] lemma G_false:G false=majF:=rfl
def errLower:Bool→ℝ
 | true=> 2
 | false=> 3
@[simp] lemma errLower_true:errLower true=2:=rfl
@[simp] lemma errLower_false:errLower false=3:=rfl
lemma zz4q (lo:Bool):2≤errLower lo:=by
 cases lo <;> norm_num [errLower]
lemma zza7 (r:ℕ):majG (r+2)=majG r:=by
 rcases Nat.even_or_odd r with hr | hr
 · rw [zz0v hr,zz0v (hr.add (by decide))]
 · rw [majG_of_odd hr,majG_of_odd (hr.add_even (by decide))]
lemma cont_G:∀ lo,Cont (G lo)
 | true=> cont_majf
 | false=> cont_majF
lemma G_pos:∀ (lo:Bool) (s:ℝ),0<G lo s
 | true,s=> majf_pos s
 | false,s=> majF_pos s
lemma G_anti:∀ lo,Antitone (G lo)
 | true=> majf_anti
 | false=> majF_anti
lemma G_mem:∀ (lo:Bool) (s:ℝ),
   bigM s/3≤G lo s∧G lo s≤2*bigM s/3
 | true,s=> majf_mem s
 | false,s=> majF_mem s
lemma G_le_two (lo:Bool) (s:ℝ):G lo s≤2:=by
 linarith [(G_mem lo s).2,zz4g s]
lemma zz19 {s:ℝ} (hs:s≤3):G false s=1:=
 zz4d hs
lemma derivAt_G:∀ (lo:Bool) {t:ℝ},errLower lo<t→
   DerivAt (G lo) (-(G (!lo) (t-1)*t/(t-1)^2)) t
 | true,_,ht=> (zz5j ht).congr_deriv (by simp;ring)
 | false,_,ht=> (zz5k ht).congr_deriv (by simp;ring)
lemma lim_G_atTop:∀ lo,Tends (G lo) top (𝓝 0)
 | true=> zzbm
 | false=> zzbn
lemma G_shift_pos (lo:Bool) {t:ℝ} (ht:1<t):
   0<G lo (t-1)*t/(t-1)^2:=by
 have h1:0<t-1:=arith
 have:=G_pos lo (t-1)
 have:0<t:=arith
 positivity
lemma zz9s (lo:Bool) {s:ℝ} (hs:errLower lo≤ s):
   IntegrableOn (fun t=> G (!lo) (t-1)*t/(t-1)^2) (Ioi s)∧
     G lo s=∫ t in Ioi s,G (!lo) (t-1)*t/(t-1)^2:=by
 have h2:=zz4q lo
 have hcont:ContinuousWithinAt (fun t=> -G lo t) (Ici s) s:=
   (cont_G lo).neg.continuousWithinAt
 have hderiv:∀ t∈Ioi s,DerivAt (fun t=> -G lo t)
     (G (!lo) (t-1)*t/(t-1)^2) t:=fun t ht=>
   (derivAt_G lo (hs.trans_lt ht)).neg.congr_deriv ringR
 have hpos:∀ t∈Ioi s,0≤G (!lo) (t-1)*t/(t-1)^2:=fun t ht=>
   (G_shift_pos _ (by linarith [ht.out])).le
 have hlim:Tends (fun t=> -G lo t) top (𝓝 0):=by
   simpa using (lim_G_atTop lo).neg
 refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont hderiv hpos hlim,?_⟩
 rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hpos hlim];ring
lemma zzam (lo:Bool) {s b:ℝ} (hs:errLower lo≤ s) (hsb:s≤b):
   ∫ t in s..b,G (!lo) (t-1)*t/(t-1)^2=G lo s-G lo b:=by
 obtain ⟨hI,hE⟩:=zz9s lo hs
 rw [hE,(zz9s lo (hs.trans hsb)).2,intervalIntegral.integral_Ioi_sub_Ioi hI hsb]
end Sieve
end
section
open Real Set Filter Topology MeasureTheory
namespace Sieve
lemma zz24:FSieve 3+3<4:=by
 have h:=zz7t
 have h4:=fSieve_pos 4
 have hl:=zz3q
 have hK:0<FSieve 3+3:=by linarith [FSieve_nn 3]
 nlinarith
lemma zzas {s:ℝ} (hs:s∈Icc (2:ℝ) 3):
   MSieve s=(FSieve 3+3)*(1-ln (s-1)):=by
 rw [zz2s hs.2,zz3s ⟨hs.1,by linarith [hs.2]⟩];ring
lemma zz0a {s:ℝ} (hs:s∈Icc (2:ℝ) 3):
   MSieve s<4*bigM s:=by
 rw [zzas hs,bigM_eq hs.1 hs.2]
 have h1:0<s-1:=by linarith [hs.1]
 have hl0:0≤ln (s-1):=logNN (by linarith [hs.1])
 have hl1:ln (s-1)<1:=by
   rw [log_lt_iff_lt_exp h1];linarith [hs.2,exp_one_gt_d9]
 have hK:=zz24
 have hinv:0<1/(s-1):=posR
 nlinarith
lemma zz90 {s:ℝ} (hs:3≤ s):
   (s-1)*MSieve s=∫ x in (s-1)..s,MSieve x:=by
 have h:=zz9k hs
 rw [zz9j,lemma5Q] at h
 linarith
lemma zzal {s:ℝ} (hs:3≤ s):
   ∫ x in (s-1)..s,bigM x≤(s-1)^2*bigM s/s:=by
 have hs0:0<s:=arith
 have hc:0<1-1/(2*(s-1)^2):=by
   have:1/(2*(s-1)^2)<1:=by
     rw [div_lt_one narith];nlinarith
   linarith
 have hle:∫ x in (s-1)..s,(1-1/(2*(s-1)^2))*bigM x≤
     ∫ x in (s-1)..s,(1-1/(2*x^2))*bigM x:=by
   refine intMonoOn arith
     (cont_bigM.intervalIntegrable _ _ |>.const_mul _)
     ((zz0d cont_bigM arith).intervalIntegrable_of_Icc
       arith) fun x hx=> ?_
   have hx1:0<s-1:=arith
   have:1/(2*x^2)≤1/(2*(s-1)^2):=by
     apply oneDivLeOneDivLe posR
     have:=hx.1;nlinarith
   exact mulMonoR arith (bigM_pos x).le
 rw [intCstMul,← zz04 hs] at hle
 have hkey:(1-1/(2*(s-1)^2))*((s-1)^2*bigM s/s)=
     ((s-1)^2-1/2)*bigM s/s:=by
   have h0:s-1≠0:=arith
   have:(1-1/(2*(s-1)^2))*(s-1)^2=(s-1)^2-1/2:=by
     field_simp
   calc _=((1-1/(2*(s-1)^2))*(s-1)^2)*bigM s/s:=ringR
     _=_:=by rw [this]
 rw [← hkey] at hle
 exact le_of_mul_le_mul_left hle hc
lemma zz6m {s:ℝ} (hs:2≤ s):MSieve s<4*bigM s:=by
 rcases leTotal s 3 with h3 | h3
 · exact zz0a ⟨hs,h3⟩
 refine sub_pos.1 <| zz0f (f:=fun s=> 4*bigM s-MSieve s) (a0:=2)
   (a:=3) ((cont_bigM.const_smul (4:ℝ)).sub cont_MSieve).continuousOn
   (fun x hx=> (sub_pos.2 (zz0a hx)).le)
   (sub_pos.2 (zz0a ⟨numR,leRfl⟩)) ?_ s h3
 intro s hs3 hnn _
 have hs0:0<s:=arith
 have hint:∫ x in (s-1)..s,MSieve x≤∫ x in (s-1)..s,4*bigM x:=
   intMonoOn arith (cont_MSieve.intervalIntegrable _ _)
     ((cont_bigM.intervalIntegrable _ _).const_mul _) fun x hx=> by
       linarith [hnn x ⟨by linarith [hx.1],hx.2⟩]
 rw [intCstMul,← zz90 hs3.le] at hint
 have hB:=zzal hs3.le
 have hMs:=bigM_pos s
 have h1:(s-1)*MSieve s≤4*((s-1)^2*bigM s/s):=narith
 have h2:4*((s-1)^2*bigM s/s)<(s-1)*(4*bigM s):=by
   rw [divEqMulInv]
   have:(s-1)*s⁻¹<1:=by rw [← divEqMulInv,div_lt_one hs0];linarith
   have hs1:0<s-1:=arith
   nlinarith [mul_pos hs1 hMs]
 have:=ltLeLt h1 h2
 have hs1:0<s-1:=arith
 nlinarith
lemma zza4 {s:ℝ} (hs:3≤ s):MSieve (s-1)<16*s^2*bigM s:=by
 have h1:=zz6m (s:=s-1) arith
 have h2:=zz7x hs
 linarith
lemma zz9o:3/2<bigM 3:=by
 rw [bigM_three];linarith [logTwoLtD9]
lemma zz80 (lo lower':Bool) {s:ℝ} (hs:1≤ s):
   Mval lo (s-1)≤48*s^2*G lower' s:=by
 have hG:=(G_mem lower' s).1
 have hM:=zzc2 lo (s-1)
 rcases leTotal 3 s with h3 | h3
 · have:=zza4 h3
   nlinarith
 · have h0:MSieve (s-1)≤MSieve 0:=MSieve_anti arith
   rw [zz2s (s:=0) numR,zzcc numR,
     fSieve_two] at h0
   have hK:=zz24
   have hB:bigM 3≤bigM s:=bigM_anti h3
   have:=zz9o
   have hs2:1≤ s^2:=narith
   have:24≤48*s^2*G lower' s:=narith
   linarith
end Sieve
end
section
open Real Set Filter Topology MeasureTheory
namespace Sieve
lemma derivAt_lsx (L:ℝ) {t:ℝ} (ht:0<t):
   DerivAt (fun t=> t^2*ln t^21/L^2)
     ((2*t*ln t^21+21*t*ln t^20)/L^2) t:=by
 have h:=((hasDerivAt_pow 2 t).mul ((hasDerivAt_log ht.ne').pow 21)).div_const (L^2)
 simp only [Pi.pow_apply,Pi.mul_apply] at h
 convert h using 1 <;> (try with_reducible_and_instances rfl) <;> (try (funext tt;simp only [Pi.neg_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Pi.pow_apply,Function.comp_apply,id_eq];done))
 field_simp
 ring
lemma lsx_nn (L:ℝ) {t:ℝ} (ht:1≤t):0≤t^2*ln t^21/L^2:=by
 have:=logNN ht
 positivity
lemma zz5m (L a:ℝ) {t:ℝ} (ht:1≤t):
   DerivAt (fun t=> (1+t^2*ln t^21/L^2)^(5*(t-a)))
     ((1+t^2*ln t^21/L^2)^(5*(t-a))*
       (5*ln (1+t^2*ln t^21/L^2)+5*(t-a)*
         ((2*t*ln t^21+21*t*ln t^20)/L^2)/
           (1+t^2*ln t^21/L^2))) t:=by
 set x:=t^2*ln t^21/L^2
 have hx:0<1+x:=by linarith [lsx_nn L ht]
 have h:=((derivAt_lsx L arith).const_add 1).rpow
   (((hasDerivAt_id' t).sub_const a).const_mul 5) hx
 convert h using 1 <;> (try with_reducible_and_instances rfl) <;> (try (funext tt;simp only [Pi.neg_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Pi.pow_apply,Function.comp_apply,id_eq];done))
 rw [rpow_sub_one hx.ne']
 field_simp
 ring
lemma zz6b {u W E:ℝ} (hu:32≤u) (hW0:0≤W)
   (hW:W≤1/160) (hE:4*E≤W*(60*u+420)):
   4*E≤u-1∧4*E*(1+5*(W*u))≤5*(W*u)*u:=by
 have hu0:0≤u:=by linarith only [hu]
 have hWu:0≤W*u:=mulNN hW0 hu0
 constructor
 · have h:=mulMonoR hW (by linarith only [hu]:0≤60*u+420)
   linarith only [hE,h,hu]
 · calc 4*E*(1+5*(W*u))≤W*(60*u+420)*(1+5*(W*u)):=
         mulMonoR hE (by linarith only [hWu])
     _≤5*(W*u)*u:=by
         have h:=mulMonoL
           (mulMonoR hW hu0) hW0
         nlinarith only [h,hWu,hu,hW0]
lemma rate_bound {L a t:ℝ} (ha:0≤a) (ha1:a≤1) (ht1:1≤t) (ht:32≤ln t)
   (hw:t^2*ln t^20/L^2≤1/160):
   0≤5*ln (1+t^2*ln t^21/L^2)+5*(t-a)*
       ((2*t*ln t^21+21*t*ln t^20)/L^2)/(1+t^2*ln t^21/L^2)∧
   4*(5*ln (1+t^2*ln t^21/L^2)+5*(t-a)*
       ((2*t*ln t^21+21*t*ln t^20)/L^2)/(1+t^2*ln t^21/L^2))
     ≤ln t-1∧
   4*(5*ln (1+t^2*ln t^21/L^2)+5*(t-a)*
       ((2*t*ln t^21+21*t*ln t^20)/L^2)/(1+t^2*ln t^21/L^2))*
       (1+5*(t^2*ln t^21/L^2))≤5*(t^2*ln t^21/L^2)*ln t:=by
 set u:=ln t
 set W:=t^2*u^20/L^2 with hW
 have hW0:0≤W:=posR
 have hx:t^2*u^21/L^2=W*u:=by rw [hW];ring
 have hx':t*((2*t*u^21+21*t*u^20)/L^2)=W*(2*u+21):=by rw [hW];ring
 have hd0:0≤(2*t*u^21+21*t*u^20)/L^2:=posR
 rw [hx]
 set E:=5*ln (1+W*u)+5*(t-a)*((2*t*u^21+21*t*u^20)/L^2)/
   (1+W*u) with hE
 have hWu:0≤W*u:=mulNN hW0 (by linarith only [ht])
 have h1:0≤ln (1+W*u):=logNN (by linarith only [hWu])
 have h2:ln (1+W*u)≤W*u:=by
   have:=logSubOne (by linarith only [hWu]:0<1+W*u)
   linarith only [this]
 have h3:0≤(t-a)*((2*t*u^21+21*t*u^20)/L^2)/(1+W*u):=
   divNN (mulNN (by linarith only [ht1,ha1]) hd0) (by linarith only [hWu])
 have h4:(t-a)*((2*t*u^21+21*t*u^20)/L^2)/(1+W*u)≤
     W*(2*u+21):=by
   calc (t-a)*((2*t*u^21+21*t*u^20)/L^2)/(1+W*u)
       ≤(t-a)*((2*t*u^21+21*t*u^20)/L^2):=
         div_le_self (mulNN (by linarith only [ht1,ha1]) hd0)
           (by linarith only [hWu])
     _≤t*((2*t*u^21+21*t*u^20)/L^2):=
         mulMonoR (by linarith only [ha]) hd0
     _=W*(2*u+21):=hx'
 have hE0:0≤E:=by rw [hE,mulAssoc 5,mul_div_assoc];positivity
 have hE1:4*E≤W*(60*u+420):=by
   rw [hE,mulAssoc 5 (t-a),mul_div_assoc]
   linarith only [h2,h4]
 exact ⟨hE0,zz6b ht hW0 hw hE1⟩
lemma zz3u (r:ℕ) {t:ℝ} (ht:2≤t):
   majG (r+1) t*ln t<4*(majG r (t-1)*t/(t-1)^2):=by
 have h:=zz5v r ht
 have hK:0< majG r (t-1)*t:=mul_pos (majG_pos r _) arith
 have h1:0<(t-1)^2:=narith
 rw [div_lt_iff₀ hK] at h
 rw [mul_div_assoc',lt_div_iff₀ h1]
 linarith
lemma zz1i (r:ℕ):(5+(-1:ℝ)^r)/2≤3:=by
 rcases Nat.even_or_odd r with hr | hr
 · rw [hr.neg_one_pow];norm_num
 · rw [hr.neg_one_pow];norm_num
lemma range_facts {L t b:ℝ} (ht:exp 32≤t) (htb:t≤b)
   (hb:b^2*ln b^20≤L^2/160):
   1≤t∧32≤ln t∧t^2*ln t^20/L^2≤1/160∧0<L^2:=by
 have ht1:1≤t:=leTrans (by linarith [add_one_le_exp (32:ℝ)]) ht
 have hlt:32≤ln t:=(le_log_iff_exp_le arith).2 ht
 have hlb:ln t≤ln b:=logMono arith htb
 have h4:t^2*ln t^20≤b^2*ln b^20:=by
   have:0≤ln t:=arith
   gcongr
 have hpos:0<t^2*ln t^20:=by
   have:0<ln t:=arith
   have:0<t:=arith
   positivity
 have hL:0<L^2:=arith
 refine ⟨ht1,hlt,?_,hL⟩
 rw [divLe hL];linarith
lemma zz7g {x:ℝ} (hx:0<x) (t:ℝ):
   x^(5*(t-1))=x^(5*t)/x^5:=by
 rw [show 5*(t-1)=5*t-5 by ring,rpow_sub hx]
 norm_cast
lemma zzce (L a:ℝ) {t:ℝ} (ht:1≤t):
   ContinuousAt (fun t=> (1+t^2*ln t^21/L^2)^(5*(t-a))) t:=
 (zz5m L a ht).continuousAt
lemma zz60 (L:ℝ) (r:ℕ) {s b:ℝ} (hs:2≤ s):
   ContOn (fun t=> (1+t^2*ln t^21/L^2)^(5*(t-1))*majG r (t-1)*t/
     (t-1)^2) (Icc s b):=by
 refine contOnForallContAt fun t ht=> ?_
 have ht1:t-1≠0:=by linarith [ht.1]
 exact (((zzce L 1 (by linarith [ht.1])).mul
   ((cont_majG r).continuousAt.comp (contSubR 1).continuousAt)).mul
   contAtId).div ((contSubR 1).continuousAt.pow 2) (pow_ne_zero 2 ht1)
lemma zzb5 (s y:ℝ):
   delta s y=(1+s^2*ln s^21/ln y^2)^(5*(s-0)):=by
 rw [delta,sub_zero]
lemma delta_pos {s:ℝ} (hs:1≤ s) (y:ℝ):0<delta s y:=by
 have:=lsx_nn (ln y) hs
 exact rpowPos arith _
lemma zz8u {x E G K ℓ:ℝ} (hx:0≤x) (hE:0≤E)
   (hK:0≤K) (hℓ:0<ℓ) (hG:G*ℓ≤4*K)
   (hrate:4*E*(1+5*x)≤5*x*ℓ):
   K/(1+x)^5≤K-E*G:=by
 have hx5:0<1+5*x:=by linarith only [hx]
 have hbern:1+5*x≤(1+x)^5:=
   one_add_mul_le_pow (by linarith only [hx]) 5
 have hEG:E*G*(1+5*x)≤5*x*K:=by
   have h1:=mulMonoL hG hE
   have h2:=mulMonoR h1 hx5.le
   have h3:=mulMonoR hrate hK
   apply le_of_mul_le_mul_left (a:=ℓ) _ hℓ
   nlinarith only [h2,h3]
 calc K/(1+x)^5≤K/(1+5*x):=
       divAntiL hK hx5 hbern
   _≤K-E*G:=by
       rw [divLe hx5]
       nlinarith only [hEG]
lemma lemma11 (r:ℕ) {y s b:ℝ} (hs:exp 32≤ s) (hsb:s≤b)
   (hb:b^2*ln b^20≤ln y^2/160):
   ∫ t in s..b,(1+t^2*ln t^21/ln y^2)^(5*(t-1))*majG r (t-1)*t/
     (t-1)^2<delta s y*majG (r+1) s:=by
 set L:=ln y
 have hs3:3<s:=by linarith [add_one_le_exp (32:ℝ)]
 set τ:ℝ→ℝ:=fun t=> delta t y*majG (r+1) t
 have hτd:∀ t,3<t→DerivAt τ
     ((1+t^2*ln t^21/L^2)^(5*(t-0))*
       (5*ln (1+t^2*ln t^21/L^2)+5*(t-0)*
         ((2*t*ln t^21+21*t*ln t^20)/L^2)/
           (1+t^2*ln t^21/L^2))*majG (r+1) t+
       (1+t^2*ln t^21/L^2)^(5*(t-0))*
         (-(majG r (t-1)*t/(t-1)^2))) t:=fun t ht=> by
   have h1:=zz5m L 0 (t:=t) arith
   have h2:=zz68 r (t:=t) (by linarith [zz1i r])
   have:=h1.mul h2
   simp only [τ,zzb5]
   exact this
 have key:=intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (g:=fun t=> -τ t)
   (φ:=fun t=> (1+t^2*ln t^21/L^2)^(5*(t-1))*majG r (t-1)*t/
     (t-1)^2) hsb
   (contOnForallContAt fun t ht=> (hτd t (by linarith [ht.1])).continuousAt.neg)
   (fun t ht=> (hτd t (by linarith [ht.1])).neg.hasDerivWithinAt)
   ((zz60 L r arith).integrableOn_Icc) ?_
 · have hτb:0<τ b:=mul_pos (delta_pos arith y) (majG_pos _ _)
   simp only [τ] at key hτb ⊢
   linarith
 intro t ht
 have ht3:3<t:=by linarith [ht.1]
 obtain ⟨ht1,hlt,hw,hL⟩:=range_facts (L:=L) (hs.trans ht.1.le) ht.2.le hb
 obtain ⟨hE0,-,hE2⟩:=rate_bound (L:=L) (a:=0) leRfl zero_le_one ht1 hlt hw
 set x:=t^2*ln t^21/L^2
 set E:=5*ln (1+x)+5*(t-0)*((2*t*ln t^21+21*t*ln t^20)/L^2)/
   (1+x)
 have hK0:0< majG r (t-1)*t/(t-1)^2:=
   div_pos (mul_pos (majG_pos r _) (by linarith only [ht3]))
     (sq_pos_of_pos (by linarith only [ht3]))
 set K:=majG r (t-1)*t/(t-1)^2 with hK
 set G:=majG (r+1) t
 have hx0:0≤x:=lsx_nn L ht1
 have hG:G*ln t<4*K:=zz3u r (by linarith only [ht3])
 have hP:0<(1+x)^(5*(t-0)):=rpowPos (by linarith only [hx0]) _
 have hdecay:=zz8u hx0 hE0 hK0.le
   (by linarith only [hlt]:0<log t) hG.le hE2
 show (1+x)^(5*(t-1))*majG r (t-1)*t/(t-1)^2≤
   -((1+x)^(5*(t-0))*E*G+(1+x)^(5*(t-0))*-K)
 rw [zz7g arith]
 simp only [sub_zero] at hP ⊢
 calc (1+x)^(5*t)/(1+x)^5*majG r (t-1)*t/(t-1)^2
     =(1+x)^(5*t)*(K/(1+x)^5):=by rw [hK];ring
   _≤(1+x)^(5*t)*(K-E*G):=mulMonoL hdecay hP.le
   _=_:=ringR
lemma zz0z {t:ℝ} (ht:exp 32≤t):4<t:=by
 linarith [add_one_le_exp (32:ℝ)]
lemma zzay {E G K ℓ:ℝ} (hG:0≤G) (hE:4*E≤ℓ)
   (hdecay:G*ℓ≤4*K):E*G≤K:=by
 have h:=(mulMonoL hE hG).trans hdecay
 nlinarith only [h]
lemma zza1 {L s b:ℝ} {g k ℓ:ℝ→ℝ} (hs:exp 32≤ s)
   (hb:b^2*ln b^20≤L^2/160) (hg:∀ t∈Icc s b,DerivAt g (-k t) t)
   (hg0:∀ t∈Icc s b,0≤g t) (hgk:∀ t∈Icc s b,g t*ℓ t≤4*k t)
   (hℓ:∀ t∈Icc s b,ln t-1≤ℓ t):
   AntitoneOn (fun t=> (1+t^2*ln t^21/L^2)^(5*(t-1))*g t) (Icc s b):=by
 let A:ℝ→ℝ:=fun t=> (1+t^2*ln t^21/L^2)^(5*(t-1))
 let E:ℝ→ℝ:=fun t=> 5*ln (1+t^2*ln t^21/L^2)+5*(t-1)*
   ((2*t*ln t^21+21*t*ln t^20)/L^2)/(1+t^2*ln t^21/L^2)
 have hd:∀ t∈Icc s b,
     DerivAt (fun t=> A t*g t) (A t*(E t*g t-k t)) t:=by
   intro t ht
   have hA:DerivAt A (A t*E t) t:=
     zz5m L 1 (range_facts (hs.trans ht.1) ht.2 hb).1
   convert hA.mul (hg t ht) using 1 <;> (try with_reducible_and_instances rfl) <;> (try (funext tt;simp only [Pi.neg_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Pi.pow_apply,Function.comp_apply,id_eq];done))
   ring
 have hnonpos:∀ t∈Icc s b,A t*(E t*g t-k t)≤0:=by
   intro t ht
   obtain ⟨ht1,hlt,hw,-⟩:=range_facts (hs.trans ht.1) ht.2 hb
   obtain ⟨-,hE,-⟩:=rate_bound (L:=L) (a:=1) zero_le_one leRfl ht1 hlt hw
   have hdecay:E t*g t≤k t:=
     zzay (hg0 t ht) (hE.trans (hℓ t ht)) (hgk t ht)
   have hA0:0≤A t:=
     (rpowPos (by linarith only [lsx_nn L ht1]) _).le
   exact mulNpNnNp hA0 (sub_nonpos.2 hdecay)
 exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s b)
   (contOnForallContAt fun t ht=> (hd t ht).continuousAt)
   (fun t ht=> (hd t (interior_subset ht)).hasDerivWithinAt)
   (fun t ht=> hnonpos t (interior_subset ht))
lemma zzbl {t:ℝ} (ht:2≤t):ln t-1≤ln (t-1):=by
 have h1:0<t-1:=arith
 have h:=logSubOne (div_pos (by linarith:(0:ℝ)<t) h1)
 rw [log_div arith h1.ne'] at h
 have:t/(t-1)-1≤1:=by
   rw [div_sub_one h1.ne',div_le_one h1];linarith
 linarith
lemma antiOn_sq_div_sq_sub_one:AntitoneOn (fun t:ℝ=> t^2/(t-1)^2) (Ioi 1):=by
 intro u hu v hv huv
 have hu1:0<u-1:=by linarith [hu.out]
 have hv1:0<v-1:=by linarith [hv.out]
 have h:v/(v-1)≤u/(u-1):=by
   rw [div_le_div_iff₀ hv1 hu1];nlinarith
 have h0:0≤v/(v-1):=divNN arith hv1.le
 simp only
 rw [← div_pow,← div_pow]
 exact pow_le_pow_left₀ h0 h 2
lemma zz3t {f g:ℝ→ℝ} {S:Set ℝ} (hf:AntitoneOn f S)
   (hg:AntitoneOn g S) (hf0:∀ t∈S,0≤f t) (hg0:∀ t∈S,0≤g t):
   AntitoneOn (fun t=> f t*g t) S:=fun u hu v hv huv=>
 mulLeMul (hf hu hv huv) (hg hu hv huv) (hg0 v hv) (hf0 u hu)
lemma zza2 (r:ℕ) {L s b:ℝ} (hs:exp 32≤ s)
   (hb:b^2*ln b^20≤L^2/160):
   AntitoneOn (fun t=> (1+t^2*ln t^21/L^2)^(5*(t-1))*majG r (t-1)*
     (t^2/(t-1)^2)) (Icc s b):=by
 have hfacts:∀ t∈Icc s b,4<t:=fun t ht=> zz0z (hs.trans ht.1)
 have hψ:AntitoneOn (fun t=> (1+t^2*ln t^21/L^2)^(5*(t-1))*
     majG r (t-1)) (Icc s b):=by
   refine zza1
     (k:=fun t=> majG (r+1) (t-1-1)*(t-1)/(t-1-1)^2)
     (ℓ:=fun t=> ln (t-1)) hs hb (fun t ht=> ?_) (fun t _=> (majG_pos _ _).le)
     (fun t ht=> ?_) fun t ht=> zzbl (by linarith [hfacts t ht])
   · have h:=zz68 (r+1) (t:=t-1)
       (by linarith [zz1i (r+1),hfacts t ht])
     rw [zza7] at h
     exact h.comp_sub_const t 1
   · have h:=zz3u (r+1) (t:=t-1) (by linarith [hfacts t ht])
     rw [zza7] at h
     exact h.le
 refine zz3t hψ
   (antiOn_sq_div_sq_sub_one.mono fun t ht=> show (1:ℝ)<t by linarith [hfacts t ht])
   (fun t ht=> ?_) fun t _=> by positivity
 have:=lsx_nn L (by linarith [hfacts t ht]:(1:ℝ)≤t)
 exact mulNN (rpowPos arith _).le (majG_pos _ _).le
lemma zz3j {y:ℝ} (hy:1<y) (hℓ:1≤ln (ln (3*y)))
   (hξ:1≤xi y):
   xi y^2*ln (xi y)^20/ln y^2≤ln (ln (3*y))^(-(2/5:ℝ)):=by
 set ℓ:=ln (ln (3*y)) with hℓdef
 set L:=ln y with hL
 have hL0:0<L:=logPos hy
 have hℓ0:0<ℓ:=arith
 have hP:1≤ℓ^(51/5:ℝ):=one_le_rpow hℓ numR
 have hξL:xi y≤L:=by
   rw [xi];exact div_le_self hL0.le hP
 have h3:L≤ln (3*y):=by
   rw [logMul numR arith];linarith [logNN (by norm_num:(1:ℝ)≤3)]
 have hlogξ:ln (xi y)≤ℓ:=logMono arith arith
 have hlogξ0:0≤ln (xi y):=logNN hξ
 have hsq:xi y^2/L^2=(ℓ^(102/5:ℝ))⁻¹:=by
   have hx:xi y=L/ℓ^(51/5:ℝ):=rfl
   have h2:(ℓ^(51/5:ℝ))^2=ℓ^(102/5:ℝ):=by
     rw [← rpNat,← rpMul hℓ0.le];norm_num
   rw [hx,div_pow,h2]
   field_simp
 have hP':0<ℓ^(102/5:ℝ):=rpowPos hℓ0 _
 calc xi y^2*ln (xi y)^20/L^2=ln (xi y)^20*(xi y^2/L^2):=ringR
   _≤ℓ^20*(ℓ^(102/5:ℝ))⁻¹:=by
       rw [hsq];gcongr
   _=ℓ^(-(2/5:ℝ)):=by
       rw [← rpNat,← rpNeg hℓ0.le,← rpAdd hℓ0];norm_num
lemma lim_log_log_three_mul:Tends (fun y:ℝ=> ln (ln (3*y))) top top:=
 tendstoLogTop.comp (tendstoLogTop.comp (tendsto_id.const_mul_atTop numR))
lemma lim_xi:Tends xi top top:=by
 have hv:Tends (fun y:ℝ=> ln (3*y)) top top:=
   tendstoLogTop.comp (tendsto_id.const_mul_atTop numR)
 have ho:=(isLittleO_log_rpow_rpow_atTop (51/5:ℝ) (by norm_num:(0:ℝ)<1/2)).bound
   (by norm_num:(0:ℝ)<1)
 have hbound:∀ᶠ y in top,ln (3*y)^(1/2:ℝ)/2≤xi y:=by
   filter_upwards [hv.eventually ho,hv.eventually (evGE (exp 1)),
     hv.eventually (evGE (2*ln 3)),evGT 1] with y h1 h2 h3 hy
   simp only [oneMul] at h1 h2 h3
   have hv0:0<ln (3*y):=by linarith [expPos 1]
   have hℓ:1≤ln (ln (3*y)):=(le_log_iff_exp_le hv0).2 h2
   rw [normNn (rpowNN arith _),
     normNn (rpowNN hv0.le _)] at h1
   have hL:ln y=ln (3*y)-ln 3:=by
     rw [logMul numR arith];ring
   have hP:0<ln (ln (3*y))^(51/5:ℝ):=rpowPos arith _
   have hsq:0<ln (3*y)^(1/2:ℝ):=rpowPos hv0 _
   have hsq2:ln (3*y)^(1/2:ℝ)*ln (3*y)^(1/2:ℝ)=ln (3*y):=by
     rw [← rpAdd hv0];norm_num
   rw [xi,hL,leDiv hP]
   calc ln (3*y)^(1/2:ℝ)/2*ln (ln (3*y))^(51/5:ℝ)
       ≤ln (3*y)^(1/2:ℝ)/2*ln (3*y)^(1/2:ℝ):=by gcongr
     _=ln (3*y)/2:=by rw [div_mul_eq_mul_div,hsq2]
     _≤ln (3*y)-ln 3:=arith
 exact tendsto_atTop_mono' top hbound
   (((tendstoRpTop (by norm_num:(0:ℝ)<1/2)).comp hv).atTop_div_const numR)
lemma zz4t:∃ y0:ℝ,∀ y≥y0,1<y∧exp 32≤xi y∧
   xi y^2*ln (xi y)^20≤ln y^2/160∧2≤y^(1/xi y):=by
 have hsmall:∀ᶠ y in top,ln (ln (3*y))^(-(2/5:ℝ))≤1/160:=
   ((tendsto_rpow_neg_atTop (by norm_num:(0:ℝ)<2/5)).comp
     lim_log_log_three_mul).eventually (eventually_le_nhds numR)
 obtain ⟨y0,hy₀⟩:=evTop.1 (hsmall.and ((lim_xi.eventually
   (evGE (exp 32))).and ((lim_log_log_three_mul.eventually
     (evGE 1)).and (evGT 1))))
 refine ⟨y0,fun y hy=> ?_⟩
 obtain ⟨h1,h2,h3,h4⟩:=hy₀ y hy
 have hξ1:1≤xi y:=leTrans (by linarith [add_one_le_exp (32:ℝ)]) h2
 have hL0:0<ln y:=logPos h4
 refine ⟨h4,h2,?_,?_⟩
 · have:=(zz3j h4 h3 hξ1).trans h1
   rwa [divLe posR,div_mul_eq_mul_div,oneMul] at this
 · have hℓ0:0<ln (ln (3*y)):=arith
   have hP:0<ln (ln (3*y))^(51/5:ℝ):=rpowPos hℓ0 _
   rw [rpDefPos arith,xi,mul_one_div,div_div_cancel₀ hL0.ne']
   have:1≤ln (ln (3*y))^(51/5:ℝ):=one_le_rpow h3 numR
   calc (2:ℝ)≤exp 1:=by linarith [exp_one_gt_d9]
     _≤_:=exp_le_exp.2 this
end Sieve
end
section
open Real Filter Asymptotics Topology
namespace Sieve
def pntc:ℝ:=MediumPNT.choose
lemma pntc_pos:0<pntc:=MediumPNT.choose_spec.1
lemma pntc_spec:(Chebyshev.psi-id)=O[top]
   fun (x:ℝ)↦x*expR (-pntc*(ln x)^((1:ℝ)/10)):=MediumPNT.choose_spec.2
def κ:ℝ:=min pntc (1/2)
lemma κ_pos:0<κ:=lt_min pntc_pos numR
lemma κ_le_half:κ≤1/2:=minLeR _ _
lemma κ_le_pntc:κ≤pntc:=minLeL _ _
def E (x:ℝ):ℝ:=exp (-κ*(max 0 (ln x))^(1/10:ℝ))
lemma E_pos (x:ℝ):0<E x:=expPos _
lemma E_nn (x:ℝ):0≤E x:=(E_pos _).le
lemma E_le_one (x:ℝ):E x≤1:=by
 rw [E,exp_le_one_iff,negMul]
 exact neg_nonpos.mpr (mulNN κ_pos.le (rpowNN (leMaxL _ _) _))
lemma E_le_E {x y:ℝ} (hx:0<x) (hxy:x≤y):E y≤E x:=by
 unfold E
 apply exp_le_exp.mpr
 rw [negMul,negMul,neg_le_neg_iff]
 apply mulMonoL _ κ_pos.le
 exact rpLeRp (leMaxL _ _) (max_le_max_left _ (logMono hx hxy)) numR
lemma lim_E:Tends E top (𝓝 0):=by
 have h:=(tendstoRpTop (by norm_num:(0:ℝ)<1/10)).comp tendstoLogTop
 refine (tendsto_exp_atBot.comp (h.const_mul_atTop_of_neg (neg_lt_zero.mpr κ_pos))).congr' ?_
 filter_upwards [evGE 1] with x hx
 simp [E,maxEqR (logNN hx)]
lemma inv_le_E {x:ℝ} (hx:2≤x):x⁻¹≤E x:=by
 have hx0:0<x:=arith
 have hL:1/2≤ln x:=by linarith [log_two_gt_d9,logMono (by norm_num:(0:ℝ)<2) hx]
 rw [←expLog (inv_pos.mpr hx0),E,log_inv,maxEqR arith]
 apply exp_le_exp.mpr
 rcases leTotal 1 (ln x) with h|h
 · have hh:=rpow_le_self_of_one_le h (by norm_num:(1/10:ℝ)≤1)
   nlinarith [mulMonoL hh κ_pos.le,mulMonoR κ_le_half (by linarith:0≤log x)]
 · have hh:=rpow_le_one (by linarith:0≤log x) h (by norm_num:(0:ℝ)≤1/10)
   nlinarith [mulMonoL hh κ_pos.le,κ_le_half]
lemma zzbp {x:ℝ} (hx:2≤x):1/(x*ln x)≤2*E x:=by
 have hx0:0<x:=arith
 have hL:1/2≤ln x:=by
   have:=log_two_gt_d9
   have:=logMono numR hx
   linarith
 calc 1/(x*ln x)=x⁻¹*(ln x)⁻¹:=by rw [oneDiv,mul_inv]
   _≤E x*2:=by
     refine mulLeMul (inv_le_E hx) ?_ (inv_nonneg.2 arith) (E_nn _)
     rw [inv_le_comm₀ arith numR]
     linarith
   _=2*E x:=mulComm _ _
lemma zzau {x:ℝ} (hx:1≤x):√x*ln x≤12*x*E x:=by
 have hx0:0<x:=arith
 set L:=ln x with hLdef
 have hL:0≤L:=logNN hx
 have hsx:√x=exp (L/2):=by
   rw [sqrt_eq_iff_mul_self_eq hx0.le (expPos _).le,← expAdd,add_halves,hLdef,
     expLog hx0]
 have hxL:x=exp (L/2)*exp (L/2):=by
   rw [← expAdd,add_halves,hLdef,expLog hx0]
 clear_value L
 have h1:L≤4*exp (L/4):=by linarith [add_one_le_exp (L/4)]
 have h2:κ*L^(1/10:ℝ)≤L/4+1/2:=by
   rcases leTotal 1 L with hh|hh
   · have hr:L^(1/10:ℝ)≤√L:=by
       rw [sqrt_eq_rpow];exact rpowExpLe hh numR
     have hp:=mulMonoL hr κ_pos.le
     have:=mulMonoR κ_le_half (sqrt_nonneg L)
     nlinarith [mul_self_sqrt hL,sqNN (√L-1)]
   · have hr:=rpow_le_one hL hh (by norm_num:0≤(1/10:ℝ))
     have:=mulMonoL hr κ_pos.le
     linarith [κ_le_half]
 have h3:exp (κ*L^(1/10:ℝ))≤3*exp (L/4):=by
   calc exp (κ*L^(1/10:ℝ))≤exp (L/4+1/2):=exp_le_exp.2 h2
     _=exp (L/4)*exp (1/2):=expAdd _ _
     _≤exp (L/4)*3:=by
       gcongr
       calc exp (1/2:ℝ)≤exp 1:=exp_le_exp.2 numR
         _≤3:=by have:=exp_one_lt_d9;linarith
     _=3*exp (L/4):=mulComm _ _
 have h4:L*exp (κ*L^(1/10:ℝ))≤12*exp (L/2):=by
   calc L*exp (κ*L^(1/10:ℝ))≤(4*exp (L/4))*(3*exp (L/4)):=by
         gcongr
     _=12*(exp (L/4)*exp (L/4)):=ringR
     _=12*exp (L/2):=by rw [← expAdd];ring_nf
 have hE:E x*exp (κ*L^(1/10:ℝ))=1:=by
   rw [E,← hLdef,maxEqR hL,← expAdd];simp
 have h5:√x*(12*exp (L/2))=12*x:=by
   rw [hsx,hxL];ring
 calc √x*L=√x*L*(E x*exp (κ*L^(1/10:ℝ))):=by rw [hE,mulOne]
   _=√x*E x*(L*exp (κ*L^(1/10:ℝ))):=ringR
   _≤√x*E x*(12*exp (L/2)):=by
       gcongr
       exact mulNN (sqrt_nonneg _) (E_nn _)
   _=E x*(√x*(12*exp (L/2))):=ringR
   _=12*x*E x:=by rw [h5];ring
def pntD (t:ℝ):ℝ:=
 E t*(-κ)*(ln t)^(1/10:ℝ)/(10*t*ln t)
lemma derivAt_E {x:ℝ} (hx:1<x):DerivAt E (pntD x) x:=by
 have hl:=logPos hx
 have h:=(((hasDerivAt_log (by linarith:x≠0)).rpow_const (p:=1/10) (Or.inl hl.ne')).const_mul (-κ)).exp
 have eq:E=ᶠ[𝓝 x] fun t=> exp (-κ*(ln t)^(1/10:ℝ)):=by
   filter_upwards [lt_mem_nhds hx] with t ht
   simp [E,maxEqR (logPos ht).le]
 apply (h.congr_of_eventuallyEq eq).congr_deriv
 rw [pntD,E,maxEqR hl.le,rpow_sub_one hl.ne']
 field_simp
 <;> ring
lemma zz7l:
   ∃ C X:ℝ,0≤C∧∀ x≥X,|Chebyshev.psi x-x|≤C*x*E x:=by
 obtain ⟨C,hC⟩:=bigOIff.1 pntc_spec
 obtain ⟨X,hX⟩:=evTop.1 hC
 refine ⟨max C 0,max X 1,leMaxR _ _,fun x hx↦?_⟩
 have hx1:1≤x:=(leMaxR _ _).trans hx
 have hx0:0<x:=arith
 have h:=hX x ((leMaxL _ _).trans hx)
 simp only [Pi.sub_apply,id,normEqAbs,norm_mul,absPos hx0,abs_exp] at h
 have hexp:exp (-pntc*ln x^((1:ℝ)/10))≤E x:=by
   rw [E,maxEqR (logNN hx1)]
   apply exp_le_exp.2
   rw [negMul,negMul,neg_le_neg_iff]
   exact mulMonoR κ_le_pntc (rpowNN (logNN hx1) _)
 calc |Chebyshev.psi x-x|≤C*(x*exp (-pntc*ln x^((1:ℝ)/10))):=h
   _≤ max C 0*(x*exp (-pntc*ln x^((1:ℝ)/10))):=by
     gcongr
     exact leMaxL _ _
   _≤ max C 0*(x*E x):=by gcongr
   _=max C 0*x*E x:=ringR
lemma theta_asymp:∃ C:ℝ,0≤C∧∀ x≥2,|Chebyshev.theta x-x|≤C*x*E x:=by
 obtain ⟨C,X,hC,hX⟩:=zz7l
 set X':=max X 2
 refine ⟨max (C+24) (E X')⁻¹,(hC.trans arith).trans (leMaxL _ _),
   fun x hx↦?_⟩
 have hx0:0<x:=arith
 have hE:=E_pos x
 rcases le_or_gt X' x with hxX | hxX
 ·
   have h1:=hX x ((leMaxL _ _).trans hxX)
   have h2:=Chebyshev.psi_sub_theta_le (x:=x) arith
   have h3:=Chebyshev.theta_le_psi x
   have h4:=zzau (x:=x) arith
   calc |Chebyshev.theta x-x|
       ≤|Chebyshev.psi x-x|+(Chebyshev.psi x-Chebyshev.theta x):=by
         have h5:=le_abs_self (Chebyshev.psi x-x)
         have h6:=neg_abs_le (Chebyshev.psi x-x)
         rw [abs_le];constructor <;> linarith
     _≤C*x*E x+2*(12*x*E x):=arith
     _=(C+24)*x*E x:=ringR
     _≤ max (C+24) (E X')⁻¹*x*E x:=by gcongr;exact leMaxL _ _
 ·
   have h1:=Chebyshev.theta_nonneg x
   have h2:=Chebyshev.theta_le_log4_mul_x hx0.le
   have hlog4:ln 4<2:=by
     rw [show (4:ℝ)=2^2 by norm_num,log_pow]
     have:=logTwoLtD9
     push_cast
     linarith
   have h3:|Chebyshev.theta x-x|≤x:=by
     rw [abs_le];constructor <;> nlinarith
   have h4:E X'≤E x:=E_le_E hx0 hxX.le
   calc |Chebyshev.theta x-x|≤x:=h3
     _=(E X')⁻¹*x*E X':=by have:=(E_pos X').ne';field_simp
     _≤(E X')⁻¹*x*E x:=
       mulMonoL h4 (by have:=E_pos X';positivity)
     _≤ max (C+24) (E X')⁻¹*x*E x:=by gcongr;exact leMaxR _ _
end Sieve
end
section
open Real Filter Topology MeasureTheory Finset intervalIntegral
open scoped Chebyshev
namespace Sieve
lemma zz1j {T g:ℝ→ℝ} {a:ℝ}
   (h:∀ x y,a≤x→x≤y→|T y-T x|≤g x) (hg:Tends g top (𝓝 0)):
   ∃ c,∀ x≥a,|T x-c|≤g x:=by
 set u:ℕ→ℝ:=fun n↦T (a+n)
 have hu:CauchySeq u:=by
   rw [Metric.cauchySeq_iff']
   intro ε hε
   obtain ⟨X,hX⟩:=evTop.1 (hg.eventually (eventually_lt_nhds hε))
   obtain ⟨N,hN⟩:=exists_nat_ge (X-a)
   refine ⟨N,fun n hn↦?_⟩
   rw [Real.dist_eq]
   have hNn:(N:ℝ)≤n:=mod_cast hn
   calc |u n-u N|≤g (a+N):=h _ _ (by simp) arith
     _<ε:=hX _ arith
 obtain ⟨c,hc⟩:=cauchySeq_tendsto_of_complete hu
 refine ⟨c,fun x hx↦?_⟩
 have h1:Tends (fun n:ℕ↦|u n-T x|) top (𝓝 |c-T x|):=(hc.sub_const _).abs
 have h2:∀ᶠ n:ℕ in top,|u n-T x|≤g x:=by
   obtain ⟨N,hN⟩:=exists_nat_ge (x-a)
   filter_upwards [evGE N] with n hn
   have hNn:(N:ℝ)≤n:=mod_cast hn
   exact h x (a+n) hx arith
 rw [abs_sub_comm]
 exact le_of_tendsto h1 h2
def S (x:ℝ):ℝ:=∑ p∈primes (⌊x⌋₊+1),(p:ℝ)⁻¹
lemma S_eq_sum (x:ℝ):
   S x=∑ k∈range (⌊x⌋₊+1),if k.Prime then (k:ℝ)⁻¹ else 0:=by
 rw [S,primes,show ⌈(⌊x⌋₊:ℝ)+1⌉₊=⌊x⌋₊+1 by exact_mod_cast Nat.ceil_natCast _,
   Nat.primesBelow,sum_filter]
def logPrime (k:ℕ):ℝ:=if k.Prime then ln k else 0
lemma zz7d (t:ℝ):
   ∑ k∈Icc 0 ⌊t⌋₊,logPrime k=Chebyshev.theta t:=by
 rw [Chebyshev.theta_eq_sum_Icc,sum_filter]
 rfl
lemma S_sub_S {x y:ℝ} (hxy:x≤y):
   S y-S x=∑ k∈Ioc ⌊x⌋₊ ⌊y⌋₊,((k:ℝ)*ln k)⁻¹*logPrime k:=by
 rw [S_eq_sum,S_eq_sum,← sum_Ico_eq_sub _ (by gcongr),Finset.Ico_add_one_add_one_eq_Ioc]
 refine sumCongr rfl fun k _↦?_
 unfold logPrime
 split_ifs with hk
 · have:0<ln k:=logPos (by exact_mod_cast hk.one_lt)
   field_simp
 · simp
lemma zz8x {t:ℝ} (ht:1<t):
   DerivAt (fun t↦(t*ln t)⁻¹) (-((ln t+1)/(t*ln t)^2)) t:=by
 have h0:t≠0:=arith
 have h1:DerivAt (fun t↦t*ln t) (1*ln t+t*t⁻¹) t:=
   (hasDerivAt_id t).mul (hasDerivAt_log h0)
 convert h1.inv (mul_ne_zero h0 (logPos ht).ne') using 1 <;> (try with_reducible_and_instances rfl) <;> (try (funext tt;simp only [Pi.neg_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Pi.pow_apply,Function.comp_apply,id_eq];done))
 rw [mul_inv_cancel₀ h0]
 ring
lemma zz49 {t:ℝ} (ht:1<t):
   DerivAt (fun t↦ln (ln t)-(ln t)⁻¹) ((ln t+1)/(t*ln t)^2*t) t:=by
 have h0:t≠0:=arith
 have hl:ln t≠0:=(logPos ht).ne'
 convert ((hasDerivAt_log h0).log hl).sub ((hasDerivAt_log h0).inv hl) using 1 <;> (try with_reducible_and_instances rfl) <;> (try (funext tt;simp only [Pi.neg_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Pi.pow_apply,Function.comp_apply,id_eq];done))
 field_simp
 ring
lemma zz79 {x y:ℝ} (hx:1<x):
   ContOn (fun t↦(ln t+1)/(t*ln t)^2) (Set.Icc x y):=by
 have hlog:ContOn ln (Set.Icc x y):=
   continuousOn_log.mono fun t ht↦by
     simp only [Set.mem_compl_iff,memSingIff];linarith [ht.1]
 refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht↦?_
 have:1<t:=by linarith [ht.1]
 have:=logPos this
 positivity
lemma zzbd {x y:ℝ} (hx:2≤x) (hxy:x≤y):
   (S y-ln (ln y))-(S x-ln (ln x))=
     (y*ln y)⁻¹*(θ y-y)-(x*ln x)⁻¹*(θ x-x)+
       ∫ t in x..y,(ln t+1)/(t*ln t)^2*(θ t-t):=by
 have hpos:∀ t∈Set.Icc x y,1<t:=fun t ht↦by linarith [ht.1]
 have hderiv:∀ t∈Set.Icc x y,
     DerivAt (fun t↦(t*ln t)⁻¹) (-((ln t+1)/(t*ln t)^2)) t:=
   fun t ht↦zz8x (hpos t ht)
 have hcont:=zz79 (y:=y) (show 1<x by linarith)
 have hint:IntegrableOn (deriv fun t↦(t*ln t)⁻¹) (Set.Icc x y):=
   hcont.neg.integrableOn_Icc.congr_fun (fun t ht↦((hderiv t ht).deriv).symm)
     measurableSet_Icc
 have habel:=sum_mul_eq_sub_sub_integral_mul logPrime (f:=fun t↦(t*ln t)⁻¹)
   arith hxy (fun t ht↦(hderiv t ht).differentiableAt) hint
 rw [← S_sub_S hxy] at habel
 simp only [zz7d] at habel
 rw [setIntCongr measurableSet_Ioc
   (g:=fun t↦-((ln t+1)/(t*ln t)^2)*θ t)
   (fun t ht↦by rw [(hderiv t (Set.Ioc_subset_Icc_self ht)).deriv]),
   ← intLe hxy] at habel
 have hcont':ContOn (fun t↦(ln t+1)/(t*ln t)^2) (Set.uIcc x y):=by
   rwa [uIccLe hxy]
 have hθ:IntervalIntegrable θ volume x y:=Chebyshev.theta_mono.intervalIntegrable
 have hi1:=hθ.continuousOn_mul hcont'
 have hi2:IntervalIntegrable (fun t↦(ln t+1)/(t*ln t)^2*t) volume x y:=
   (contOnId.mono (Set.subset_univ _)).intervalIntegrable.continuousOn_mul hcont'
 have hsplit:∫ t in x..y,(ln t+1)/(t*ln t)^2*(θ t-t)=
     (∫ t in x..y,(ln t+1)/(t*ln t)^2*θ t) -
       ∫ t in x..y,(ln t+1)/(t*ln t)^2*t:=by
   rw [← integral_sub hi1 hi2]
   congr 1
   ext t
   ring
 have hneg:∫ t in x..y,-((ln t+1)/(t*ln t)^2)*θ t=
     -∫ t in x..y,(ln t+1)/(t*ln t)^2*θ t:=by
   rw [← intNeg]
   congr 1
   ext t
   ring
 have hftc:∫ t in x..y,(ln t+1)/(t*ln t)^2*t=
     (ln (ln y)-(ln y)⁻¹)-(ln (ln x)-(ln x)⁻¹):=
   intEqSubHasDerivAt
     (fun t ht↦zz49 (hpos t (by rwa [uIccLe hxy] at ht)))
     hi2
 have hy0:y≠0:=arith
 have hx0:x≠0:=arith
 have hfy:(y*ln y)⁻¹*y=(ln y)⁻¹:=by field_simp
 have hfx:(x*ln x)⁻¹*x=(ln x)⁻¹:=by field_simp
 rw [hneg] at habel
 rw [hsplit,hftc]
 linear_combination habel-hfx+hfy
lemma half_le_log {t:ℝ} (ht:2≤t):1/2≤ln t:=by
 have:=log_two_gt_d9
 have:=logMono numR ht
 linarith
lemma zzbu {x y:ℝ} (hx:1<x):
   ContOn pntD (Set.Icc x y):=by
 intro t ht
 have ht':1<t:=hx.trans_le ht.1
 have h0:t≠0:=arith
 have hL:=logPos ht'
 unfold pntD
 exact (((derivAt_E ht').continuousAt.mul contAtCst).mul
   ((continuousAt_log h0).rpow_const (Or.inl hL.ne'))).continuousWithinAt.div
   (by fun_prop (disch:=positivity)) posR
lemma zzaq {C t:ℝ} (hC:0≤C) (ht:2≤t)
   (hθ:|θ t-t|≤C*t*E t):
   |(ln t+1)/(t*ln t)^2*(θ t-t)|≤-(60*C/κ)*pntD t:=by
 have ht0:0<t:=arith
 have hl:=half_le_log ht
 have hl0:0<ln t:=arith
 have hr:1/2≤ln t^(1/10:ℝ):=by
   rcases leTotal 1 (ln t) with h|h
   · linarith [one_le_rpow h (by norm_num:(0:ℝ)≤1/10)]
   · exact hl.trans (self_le_rpow_of_le_one hl0.le h numR)
 have hh:ln t+1≤6*(ln t)^(1/10:ℝ)*ln t:=by
   nlinarith [mulMonoR hr hl0.le]
 calc _=(ln t+1)/(t*ln t)^2*|θ t-t|:=by rw [abs_mul,absNn posR]
      _≤(ln t+1)/(t*ln t)^2*(C*t*E t):=by gcongr
      _≤(6*(ln t)^(1/10:ℝ)*ln t)/(t*ln t)^2*(C*t*E t):=by
        have:=E_pos t
        gcongr
      _=_:=by unfold pntD;field_simp [κ_pos.ne'];ring
lemma zz39:
   ∃ K,0≤K∧∀ x y,2≤x→x≤y→
     |(S y-ln (ln y))-(S x-ln (ln x))|≤K*E x:=by
 obtain ⟨C,hC0,hC⟩:=theta_asymp
 have hκ:=κ_pos
 refine ⟨4*C+60*C/κ,posR,fun x y hx hxy↦?_⟩
 rw [zzbd hx hxy]
 have hy:2≤y:=hx.trans hxy
 have hbd:∀ t,x≤t→|(t*ln t)⁻¹*(θ t-t)|≤2*C*E x:=by
   intro t hxt
   have ht:2≤t:=hx.trans hxt
   have ht0:0<t:=arith
   have hL:=half_le_log ht
   have hE:=E_pos t
   calc |(t*ln t)⁻¹*(θ t-t)|=(t*ln t)⁻¹*|θ t-t|:=by
         rw [abs_mul,absPos (inv_pos.2 posR)]
     _≤(t*ln t)⁻¹*(C*t*E t):=by gcongr;exact hC t ht
     _=C*E t/ln t:=by field_simp
     _≤2*C*E t:=by
         rw [divLe arith]
         nlinarith [mulNN hC0 hE.le]
     _≤2*C*E x:=by gcongr;exact E_le_E arith hxt
 have hderivE:∀ t∈Set.uIcc x y,
     DerivAt E (pntD t) t:=fun t ht↦
   derivAt_E (by rw [uIccLe hxy] at ht;linarith [ht.1])
 have hcontE:=zzbu (y:=y) (show 1<x by linarith)
 rw [← uIccLe hxy] at hcontE
 have hintE:=hcontE.intervalIntegrable (μ:=volume)
 have hftc:∫ t in x..y,-(60*C/κ)*(pntD t)=
     60*C/κ*(E x-E y):=by
   rw [intCstMul,intEqSubHasDerivAt hderivE hintE]
   ring
 have hint:|∫ t in x..y,(ln t+1)/(t*ln t)^2*(θ t-t)|≤
     60*C/κ*E x:=by
   rw [← normEqAbs]
   refine (norm_integral_le_of_norm_le hxy (aeAll _ fun t ht↦?_)
     (hintE.const_mul (-(60*C/κ)))).trans ?_
   · rw [normEqAbs]
     have ht2:2≤t:=by linarith [ht.1]
     exact zzaq hC0 ht2 (hC t ht2)
   · rw [hftc]
     have:=E_pos y
     have:0≤60*C/κ:=posR
     nlinarith
 have h1:=hbd y hxy
 have h2:=hbd x leRfl
 calc _≤|(y*ln y)⁻¹*(θ y-y)|+|(x*ln x)⁻¹*(θ x-x)|+
       |∫ t in x..y,(ln t+1)/(t*ln t)^2*(θ t-t)|:=
       (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
   _≤(4*C+60*C/κ)*E x:=arith
lemma S_asymp:∃ c5 C:ℝ,∀ x≥2,|S x-ln (ln x)-c5|≤C*E x:=by
 obtain ⟨K,-,hK⟩:=zz39
 obtain ⟨c,hc⟩:=zz1j (T:=fun x↦S x-ln (ln x))
   (g:=fun x↦K*E x) (a:=2) hK (by simpa using lim_E.const_mul K)
 exact ⟨c,K,hc⟩
end Sieve
end
section
open Real Filter Topology Finset
namespace Sieve
lemma zz4r {p:ℕ} (hp:p.Prime):0<1-(p:ℝ)⁻¹:=by
 have:(1:ℝ)<p:=mod_cast hp.one_lt
 rw [sub_pos]
 exact inv_lt_one_of_one_lt₀ this
lemma zz51 (p:ℕ):1-(p:ℝ)⁻¹≤1:=by
 have:(0:ℝ)≤(p:ℝ)⁻¹:=posR
 linarith
lemma primes_mono {z w:ℝ} (hzw:z≤w):primes z⊆primes w:=fun p hp↦by
 rw [mem_primes] at hp ⊢
 exact ⟨hp.1,hp.2.trans_le hzw⟩
lemma zz4p {z w:ℝ} (hzw:z≤w):
   R w=R z*∏ p∈primes w \ primes z,(1-(p:ℝ)⁻¹):=by
 rw [R,R,mulComm,prod_sdiff (primes_mono hzw)]
lemma R_anti:Antitone R:=fun z w hzw↦by
 rw [zz4p hzw]
 refine mul_le_of_le_one_right (R_pos z).le (prod_le_one₀ (fun p hp↦?_) fun p _↦
   zz51 p)
 exact (zz4r (mem_primes.1 (memSdiff.1 hp).1).1).le
def SLT (z:ℝ):ℝ:=∑ p∈primes z,(p:ℝ)⁻¹
lemma S_sub_SLT {z:ℝ} (hz:0<z):0≤S z-SLT z∧S z-SLT z≤z⁻¹:=by
 have hS:S z=∑ p∈Nat.primesBelow (⌊z⌋₊+1),(p:ℝ)⁻¹:=by
   rw [S,primes,show ⌈(⌊z⌋₊:ℝ)+1⌉₊=⌊z⌋₊+1 by exact_mod_cast Nat.ceil_natCast _]
 have hsub:primes z⊆Nat.primesBelow (⌊z⌋₊+1):=fun p hp↦by
   rw [primes,Nat.mem_primesBelow] at hp
   rw [Nat.mem_primesBelow]
   exact ⟨hp.1.trans_le (Nat.ceil_le_floor_add_one z),hp.2⟩
 rw [hS,SLT,← sum_sdiff hsub,add_sub_cancel_right]
 refine ⟨sumNn fun p _↦by positivity,?_⟩
 have hmem:∀ p∈Nat.primesBelow (⌊z⌋₊+1) \ primes z,(p:ℝ)=z∧p=⌊z⌋₊:=by
   intro p hp
   rw [memSdiff,Nat.mem_primesBelow,primes,Nat.mem_primesBelow] at hp
   have h1:p≤⌊z⌋₊:=Nat.lt_succ_iff.1 hp.1.1
   have h2:⌈z⌉₊≤p:=by
     by_contra h
     exact hp.2 ⟨Nat.lt_of_not_le h,hp.1.2⟩
   have h3:z≤p:=Nat.ceil_le.1 h2
   have h4:(p:ℝ)≤z:=(Nat.le_floor_iff hz.le).1 h1
   exact ⟨le_antisymm h4 h3,le_antisymm h1 (Nat.floor_le_of_le h3)⟩
 have hcard:(Nat.primesBelow (⌊z⌋₊+1) \ primes z).card≤1:=
   card_le_one.2 fun a ha b hb↦(hmem a ha).2.trans (hmem b hb).2.symm
 calc ∑ p∈Nat.primesBelow (⌊z⌋₊+1) \ primes z,(p:ℝ)⁻¹
     =∑ p∈Nat.primesBelow (⌊z⌋₊+1) \ primes z,z⁻¹:=
       sumCongr rfl fun p hp↦by rw [(hmem p hp).1]
   _=(Nat.primesBelow (⌊z⌋₊+1) \ primes z).card*z⁻¹:=by rw [sumCst,nsmul_eq_mul]
   _≤1*z⁻¹:=by gcongr;exact_mod_cast hcard
   _=z⁻¹:=oneMul _
lemma zz3a {p:ℝ} (hp:2≤p):
   |ln (1-p⁻¹)+p⁻¹|≤(p-1)⁻¹-p⁻¹:=by
 have hp0:0<p:=arith
 have hq:0<1-p⁻¹:=by
   rw [sub_pos];exact inv_lt_one_of_one_lt₀ arith
 have h1:ln (1-p⁻¹)≤-p⁻¹:=by linarith [logSubOne hq]
 have h2:-((1-p⁻¹)⁻¹-1)≤ln (1-p⁻¹):=by
   have:=logSubOne (inv_pos.2 hq)
   rw [log_inv] at this
   linarith
 have h3:(1-p⁻¹)⁻¹-1=(p-1)⁻¹:=by
   have:p-1≠0:=arith
   field_simp
   ring
 rw [abs_of_nonpos arith]
 linarith
lemma zz8o {m M:ℕ} (hmM:m≤M):
   ∑ n∈Ico m M,(((n:ℝ)-1)⁻¹-(n:ℝ)⁻¹)=((m:ℝ)-1)⁻¹-((M:ℝ)-1)⁻¹:=by
 induction M,hmM using Nat.le_induction with
 | base=> simp
 | succ M hmM ih=>
   rw [sum_Ico_succ_top hmM,ih]
   push_cast
   ring
lemma zz28 {z w:ℝ} (hz:2≤z) (hzw:z≤w):
   |∑ p∈primes w \ primes z,(ln (1-(p:ℝ)⁻¹)+(p:ℝ)⁻¹)|≤2*z⁻¹:=by
 have hz1:(2:ℝ)≤⌈z⌉₊:=hz.trans (leCeil z)
 have hw1:(2:ℝ)≤⌈w⌉₊:=hz1.trans (by exact_mod_cast Nat.ceil_mono hzw)
 have hsub:primes w \ primes z⊆Ico ⌈z⌉₊ ⌈w⌉₊:=fun p hp↦by
   rw [memSdiff,primes,primes,Nat.mem_primesBelow,Nat.mem_primesBelow] at hp
   rw [memIco]
   exact ⟨not_lt.1 fun h↦hp.2 ⟨h,hp.1.2⟩,hp.1.1⟩
 have hnn:∀ n∈Ico ⌈z⌉₊ ⌈w⌉₊,0≤((n:ℝ)-1)⁻¹-(n:ℝ)⁻¹:=fun n hn↦by
   have:(2:ℝ)≤n:=hz1.trans (by exact_mod_cast (memIco.1 hn).1)
   rw [subNn]
   exact inv_anti₀ arith arith
 calc |∑ p∈primes w \ primes z,(ln (1-(p:ℝ)⁻¹)+(p:ℝ)⁻¹)|
     ≤∑ p∈primes w \ primes z,|ln (1-(p:ℝ)⁻¹)+(p:ℝ)⁻¹|:=abs_sum_le_sum_abs _ _
   _≤∑ p∈primes w \ primes z,(((p:ℝ)-1)⁻¹-(p:ℝ)⁻¹):=by
       refine sumLeSum fun p hp↦zz3a ?_
       exact hz1.trans (by exact_mod_cast (memIco.1 (hsub hp)).1)
   _≤∑ n∈Ico ⌈z⌉₊ ⌈w⌉₊,(((n:ℝ)-1)⁻¹-(n:ℝ)⁻¹):=
       sumLeSumSubNn hsub fun n hn _↦hnn n hn
   _=((⌈z⌉₊:ℝ)-1)⁻¹-((⌈w⌉₊:ℝ)-1)⁻¹:=zz8o (Nat.ceil_mono hzw)
   _≤(z-1)⁻¹:=by
       have:0≤((⌈w⌉₊:ℝ)-1)⁻¹:=inv_nonneg.2 arith
       have:((⌈z⌉₊:ℝ)-1)⁻¹≤(z-1)⁻¹:=
         inv_anti₀ arith (by linarith [leCeil z])
       linarith
   _≤2*z⁻¹:=by
       rw [← divEqMulInv,inv_eq_one_div,div_le_div_iff₀ arith arith]
       linarith
lemma zz4y (d:ℝ):|exp d-1|≤|d| *exp |d|:=by
 rcases leTotal 0 d with hd | hd
 · rw [absNn hd,absNn (by linarith [add_one_le_exp d])]
   have h1:=add_one_le_exp (-d)
   have h2:exp d*exp (-d)=1:=by rw [← expAdd];simp
   nlinarith [expPos d]
 · rw [abs_of_nonpos hd,abs_of_nonpos (by linarith [exp_le_one_iff.2 hd])]
   have h1:=add_one_le_exp d
   have h2:1≤exp (-d):=one_le_exp_iff.2 arith
   nlinarith
lemma zz26:
   ∃ K,0≤K∧∀ z w,2≤z→z≤w→
     |(ln (R w)+ln (ln w))-(ln (R z)+ln (ln z))|≤K*E z:=by
 obtain ⟨c5,C,hC⟩:=S_asymp
 have hC0:0≤C:=by
   have h:=(abs_nonneg _).trans (hC 2 leRfl)
   exact nnMulNnL h (E_pos 2)
 refine ⟨2*C+4,posR,fun z w hz hzw↦?_⟩
 have hw:2≤w:=hz.trans hzw
 set D:=primes w \ primes z
 have hR:ln (R w)-ln (R z)=∑ p∈D,ln (1-(p:ℝ)⁻¹):=by
   rw [zz4p hzw,logMul (R_pos z).ne',log_prod]
   · ring
   · exact fun p hp↦(zz4r (mem_primes.1 (memSdiff.1 hp).1).1).ne'
   · exact (prod_pos fun p hp↦
       zz4r (mem_primes.1 (memSdiff.1 hp).1).1).ne'
 have hS:SLT w-SLT z=∑ p∈D,(p:ℝ)⁻¹:=by
   rw [SLT,SLT,← sum_sdiff (primes_mono hzw)]
   ring
 have h1:=zz28 hz hzw
 rw [sum_add_distrib,← hR,← hS] at h1
 have h2:=S_sub_SLT (z:=z) arith
 have h3:=S_sub_SLT (z:=w) arith
 have h4:=hC z hz
 have h5:=hC w hw
 have hE:E w≤E z:=E_le_E arith hzw
 have hiz:=inv_le_E hz
 have hiw:w⁻¹≤z⁻¹:=inv_anti₀ arith hzw
 rw [abs_le] at h1 h4 h5 ⊢
 constructor <;> nlinarith
lemma R_asymp:∃ cR>0,∃ C,∀ z≥2,|R z*ln z-cR|≤C*E z:=by
 obtain ⟨K,hK0,hK⟩:=zz26
 obtain ⟨L,hL⟩:=zz1j (T:=fun z↦ln (R z)+ln (ln z))
   (g:=fun z↦K*E z) (a:=2) hK (by simpa using lim_E.const_mul K)
 refine ⟨exp L,expPos L,exp L*(K*exp K),fun z hz↦?_⟩
 have hlog:0<ln z:=logPos arith
 have hRz:R z*ln z=exp (ln (R z)+ln (ln z)):=by
   rw [expAdd,expLog (R_pos z),expLog hlog]
 have hd:=hL z hz
 have hdK:|ln (R z)+ln (ln z)-L|≤K:=by
   have:=E_le_one z
   nlinarith
 rw [hRz,show exp (ln (R z)+ln (ln z))-exp L=
     exp L*(exp (ln (R z)+ln (ln z)-L)-1) by rw [mul_sub,← expAdd];ring_nf,
   abs_mul,absPos (expPos L)]
 calc exp L*|exp (ln (R z)+ln (ln z)-L)-1|
     ≤exp L*(|ln (R z)+ln (ln z)-L| *exp |ln (R z)+ln (ln z)-L|):=by
       gcongr;exact zz4y _
   _≤exp L*((K*E z)*exp K):=by
       have:=E_pos z
       gcongr
   _=exp L*(K*exp K)*E z:=ringR
lemma R_lower:∃ c>0,∀ z≥2,c/ln z≤R z:=by
 obtain ⟨cR,hcR,C,hC⟩:=R_asymp
 obtain ⟨Z,hZ⟩:=evTop.1
   ((by simpa using lim_E.const_mul C:Tendsto (fun z↦C*E z) atTop (𝓝 0)).eventually
     (eventually_lt_nhds (half_pos hcR)))
 set Z':=max Z 2
 have hlog2:0<ln 2:=logPos one_lt_two
 refine ⟨min (cR/2) (R Z'*ln 2),lt_min (half_pos hcR) (mul_pos (R_pos _) hlog2),
   fun z hz↦?_⟩
 have hlog:0<ln z:=logPos arith
 rw [divLe hlog]
 rcases le_or_gt Z' z with hzZ | hzZ
 · have h1:=hC z hz
   have h2:=hZ z ((leMaxL _ _).trans hzZ)
   rw [abs_le] at h1
   exact (minLeL _ _).trans arith
 · refine (minLeR _ _).trans ?_
   exact mulLeMul (R_anti hzZ.le) (logMono numR hz) hlog2.le (R_pos z).le
end Sieve
end
section
open Finset MeasureTheory intervalIntegral
namespace Sieve
lemma zz98 {n:ℕ} {β e:ℕ→ℝ} {ε:ℝ}
   (hβ:∀ j<n,β j≤β (j+1)) (hβ0:0≤β 0) (he:∀ j≤n,|e j|≤ε):
   |∑ j∈range n,β (j+1)*(e (j+1)-e j)|≤2*ε*β n:=by
 have key:∀ m≤n,0≤β m∧β 0≤β m∧
     |∑ j∈range m,β (j+1)*(e (j+1)-e j)-β m*e m+β 0*e 0|≤
       ε*(β m-β 0):=by
   intro m hm
   induction m with
   | zero=> simpa using hβ0
   | succ m ih=>
     obtain ⟨h0,h1,h2⟩:=ih natAr
     have hm':β m≤β (m+1):=hβ m natAr
     refine ⟨arith,arith,?_⟩
     rw [sum_range_succ]
     have h3:|(β (m+1)-β m)*e m|≤(β (m+1)-β m)*ε:=by
       rw [abs_mul,absNn arith]
       exact mulMonoL (he m natAr) arith
     calc |∑ j∈range m,β (j+1)*(e (j+1)-e j)+β (m+1)*(e (m+1)-e m) -
           β (m+1)*e (m+1)+β 0*e 0|
         =|(∑ j∈range m,β (j+1)*(e (j+1)-e j)-β m*e m+β 0*e 0) -
             (β (m+1)-β m)*e m|:=by ring_nf
       _≤|∑ j∈range m,β (j+1)*(e (j+1)-e j)-β m*e m+β 0*e 0|+
             |(β (m+1)-β m)*e m|:=abs_sub _ _
       _≤ε*(β m-β 0)+(β (m+1)-β m)*ε:=addLeAdd h2 h3
       _=ε*(β (m+1)-β 0):=ringR
 obtain ⟨h0,h1,h2⟩:=key n leRfl
 have hn:|β n*e n|≤β n*ε:=by
   rw [abs_mul,absNn h0];exact mulMonoL (he n leRfl) h0
 have hz:|β 0*e 0|≤β 0*ε:=by
   rw [abs_mul,absNn hβ0];exact mulMonoL (he 0 natAr) hβ0
 rw [abs_le] at h2 hn hz ⊢
 constructor <;> nlinarith
lemma zz6i {n:ℕ} {a:ℕ→ℝ} (ha:Monotone a) {b f F:ℝ→ℝ}
   {g:ℕ→ℝ} {δ ε:ℝ} (hδ0:0≤δ)
   (hb:MonotoneOn b (Set.Icc (a 0) (a n))) (hb0:0≤b (a 0))
   (hf:∀ x∈Set.Icc (a 0) (a n),0≤f x) (hfc:ContOn f (Set.Icc (a 0) (a n)))
   (hFf:∀ j<n,∫ x in a j..a (j+1),f x=F (a (j+1))-F (a j))
   (hδ:∀ j<n,F (a (j+1))-F (a j)≤δ)
   (hε:∀ j≤n,|g j-F (a j)|≤ε):
   |∑ j∈range n,b (a (j+1))*(g (j+1)-g j)-∫ x in a 0..a n,b x*f x|≤
     (δ+2*ε)*b (a n):=by
 have hmem:∀ j≤n,a j∈Set.Icc (a 0) (a n):=fun j hj↦⟨ha (Nat.zero_le j),ha hj⟩
 have hsub:∀ j<n,Set.Icc (a j) (a (j+1))⊆Set.Icc (a 0) (a n):=fun j hj x hx↦
   ⟨(hmem j hj.le).1.trans hx.1,hx.2.trans (hmem (j+1) hj).2⟩
 have hle:∀ j,a j≤a (j+1):=fun j↦ha (Nat.le_succ j)
 have hβ:∀ j<n,b (a j)≤b (a (j+1)):=fun j hj↦
   hb (hmem j hj.le) (hmem (j+1) hj) (hle j)
 have hint:∀ j<n,IntervalIntegrable (fun x↦b x*f x) volume (a j) (a (j+1)):=by
   intro j hj
   have h1:=hsub j hj
   rw [← uIccLe (hle j)] at h1
   exact (hb.mono h1).intervalIntegrable.mul_continuousOn (hfc.mono h1)
 have hintf:∀ j<n,IntervalIntegrable f volume (a j) (a (j+1)):=by
   intro j hj
   have h1:=hsub j hj
   rw [← uIccLe (hle j)] at h1
   exact (hfc.mono h1).intervalIntegrable
 have hI:∀ j<n,0≤F (a (j+1))-F (a j):=fun j hj↦by
   rw [← hFf j hj]
   exact intNn (hle j) fun x hx↦hf x (hsub j hj hx)
 have hpiece:∀ j<n,b (a j)*(F (a (j+1))-F (a j))≤∫ x in a j..a (j+1),b x*f x∧
     ∫ x in a j..a (j+1),b x*f x≤b (a (j+1))*(F (a (j+1))-F (a j)):=by
   intro j hj
   rw [← hFf j hj,← intCstMul,← intCstMul]
   constructor
   · refine intMonoOn (hle j) ((hintf j hj).const_mul _) (hint j hj)
       fun x hx↦mulMonoR ?_ (hf x (hsub j hj hx))
     exact hb (hmem j hj.le) (hsub j hj hx) hx.1
   · refine intMonoOn (hle j) (hint j hj) ((hintf j hj).const_mul _)
       fun x hx↦mulMonoR ?_ (hf x (hsub j hj hx))
     exact hb (hsub j hj hx) (hmem (j+1) hj) hx.2
 rw [← intervalIntegral.sum_integral_adjacent_intervals hint]
 have hsplit:∑ j∈range n,b (a (j+1))*(g (j+1)-g j) -
     ∑ j∈range n,∫ x in a j..a (j+1),b x*f x=
     ∑ j∈range n,(b (a (j+1))*(F (a (j+1))-F (a j)) -
       ∫ x in a j..a (j+1),b x*f x)+
     ∑ j∈range n,b (a (j+1))*((g (j+1)-F (a (j+1)))-(g j-F (a j))):=by
   rw [← sum_sub_distrib,← sum_add_distrib]
   refine sumCongr rfl fun j _↦?_
   ring
 rw [hsplit]
 have hmain0:0≤∑ j∈range n,(b (a (j+1))*(F (a (j+1))-F (a j)) -
     ∫ x in a j..a (j+1),b x*f x):=
   sumNn fun j hj↦subNn.2 (hpiece j (memRange.1 hj)).2
 have hmain:∑ j∈range n,(b (a (j+1))*(F (a (j+1))-F (a j)) -
     ∫ x in a j..a (j+1),b x*f x)≤δ*b (a n):=by
   calc _≤∑ j∈range n,(b (a (j+1))-b (a j))*δ:=by
         refine sumLeSum fun j hj↦?_
         have hj:=memRange.1 hj
         have h1:=(hpiece j hj).1
         have h2:(b (a (j+1))-b (a j))*(F (a (j+1))-F (a j))≤
             (b (a (j+1))-b (a j))*δ:=
           mulMonoL (hδ j hj) (subNn.2 (hβ j hj))
         linarith
     _=(b (a n)-b (a 0))*δ:=by rw [← sum_mul,sum_range_sub (fun j↦b (a j))]
     _≤δ*b (a n):=narith
 have herr:=zz98 (β:=fun j↦b (a j)) (e:=fun j↦g j-F (a j)) hβ hb0 hε
 rw [abs_le] at herr ⊢
 constructor <;> linarith
end Sieve
end
section
open Real Finset MeasureTheory intervalIntegral
namespace Sieve
lemma zz56 {u v:ℝ} (hu:1<u):
   ContOn (fun x↦(x*ln x)⁻¹) (Set.Icc u v):=by
 have hpos:∀ x∈Set.Icc u v,1<x:=fun x hx↦by linarith [hx.1]
 refine ContinuousOn.inv₀ (ContinuousOn.mul contOnId ?_) fun x hx↦?_
 · exact continuousOn_log.mono fun x hx↦by
     simp only [Set.mem_compl_iff,memSingIff];linarith [hpos x hx]
 · have:=hpos x hx
   have:=logPos this
   positivity
lemma zz88 {u v:ℝ} (hu:1<u) (huv:u≤v):
   ∫ x in u..v,(x*ln x)⁻¹=ln (ln v)-ln (ln u):=by
 have hpos:∀ x∈Set.uIcc u v,1<x:=fun x hx↦by
   rw [uIccLe huv] at hx;linarith [hx.1]
 refine intEqSubHasDerivAt (f:=fun x↦ln (ln x)) (fun x hx↦?_) ?_
 · have hx:=hpos x hx
   have h:=(hasDerivAt_log (by linarith:x≠0)).log (logPos hx).ne'
   convert h using 1 <;> (try with_reducible_and_instances rfl) <;> (try (funext tt;simp only [Pi.neg_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Pi.pow_apply,Function.comp_apply,id_eq];done))
   rw [mul_inv,divEqMulInv]
 · refine intgOn ?_
   rw [uIccLe huv]
   exact zz56 hu
lemma zz72 {u v:ℝ} (hu:1<u) (huv:u≤v):
   ln (ln v)-ln (ln u)≤(v-u)/(u*ln u):=by
 have hu0:0<u:=arith
 have hlu:0<ln u:=logPos hu
 have hlv:0<ln v:=logPos arith
 have h1:ln (ln v)-ln (ln u)≤ln v/ln u-1:=by
   rw [← log_div hlv.ne' hlu.ne']
   exact logSubOne (div_pos hlv hlu)
 have h2:ln v-ln u≤v/u-1:=by
   rw [← log_div arith hu0.ne']
   exact logSubOne (div_pos arith hu0)
 calc ln (ln v)-ln (ln u)≤ln v/ln u-1:=h1
   _=(ln v-ln u)/ln u:=by field_simp
   _≤(v/u-1)/ln u:=by gcongr
   _=(v-u)/(u*ln u):=by field_simp
def clampPt (B A:ℝ) (j:ℕ):ℝ:=max B (min ((⌊B⌋₊+j:ℕ):ℝ) A)
lemma zz84 (B A:ℝ):Monotone (clampPt B A):=fun i j hij↦by
 unfold clampPt
 gcongr
lemma clampPt_zero {B A:ℝ} (hB:0≤B):clampPt B A 0=B:=by
 unfold clampPt
 exact maxEqL ((minLeL _ _).trans (by simpa using floorLe hB))
lemma clampPt_last {B A:ℝ} (hBA:B≤A):
   clampPt B A (⌊A⌋₊-⌊B⌋₊+1)=A:=by
 unfold clampPt
 have h:⌊B⌋₊+(⌊A⌋₊-⌊B⌋₊+1)=⌊A⌋₊+1:=by
   have:=Nat.floor_le_floor (a:=B) hBA;omega
 rw [h,min_eq_right (by push_cast;exact (Nat.lt_floor_add_one A).le),maxEqR hBA]
lemma le_clampPt (B A:ℝ) (j:ℕ):B≤clampPt B A j:=leMaxL _ _
lemma zzb6 (B A:ℝ) (j:ℕ):clampPt B A (j+1)≤clampPt B A j+1:=by
 unfold clampPt
 push_cast
 simp only [max_def,min_def]
 split_ifs <;> linarith
lemma clampPt_eq {B A:ℝ} {j:ℕ} (hj:1≤j)
   (hjA:((⌊B⌋₊+j:ℕ):ℝ)≤A):clampPt B A j=((⌊B⌋₊+j:ℕ):ℝ):=by
 unfold clampPt
 rw [minEqL hjA,maxEqR]
 have:=Nat.lt_floor_add_one B
 have:(1:ℝ)≤j:=mod_cast hj
 push_cast
 linarith
lemma zzca {B A:ℝ} (hB:0≤B) (hBA:B≤A) (j:ℕ):
   ⌊clampPt B A j⌋₊=min (⌊B⌋₊+j) ⌊A⌋₊:=by
 unfold clampPt
 set k:=⌊B⌋₊+j with hk
 rcases le_or_gt (k:ℝ) A with hkA | hkA
 · rw [minEqL hkA,minEqL (Nat.le_floor hkA)]
   rcases le_or_gt B (k:ℝ) with hBk | hBk
   · rw [maxEqR hBk,floorNat]
   · rw [maxEqL hBk.le]
     have:k≤⌊B⌋₊:=Nat.le_floor hBk.le
     omega
 · rw [min_eq_right hkA.le,maxEqR hBA,min_eq_right]
   exact (Nat.cast_lt (α:=ℝ)).1 ((floorLe (hB.trans hBA)).trans_lt hkA) |>.le
lemma S_eq_S_floor (x:ℝ):S x=S (⌊x⌋₊:ℝ):=by
 rw [S_eq_sum,S_eq_sum,floorNat]
lemma S_succ_sub (k:ℕ):
   S ((k+1:ℕ):ℝ)-S (k:ℝ)=if (k+1).Prime then ((k+1:ℕ):ℝ)⁻¹ else 0:=by
 rw [S_eq_sum,S_eq_sum,floorNat,floorNat,sum_range_succ]
 ring
def primesIoc (B A:ℝ):Fs ℕ:={p∈Ioc ⌊B⌋₊ ⌊A⌋₊ | p.Prime}
lemma zz3e {p:ℕ} (hp:p.Prime) {A:ℝ}:p≤⌊A⌋₊↔(p:ℝ)≤A:=by
 rcases le_or_gt 0 A with hA | hA
 · exact Nat.le_floor_iff hA
 · rw [Nat.floor_of_nonpos hA.le]
   have:(0:ℝ)<p:=mod_cast hp.pos
   constructor <;> intro h
   · exact absurd h (by have:=hp.pos;omega)
   · linarith
lemma zz3f {p:ℕ} (hp:p.Prime) {B:ℝ}:⌊B⌋₊<p↔B<p:=by
 rcases le_or_gt 0 B with hB | hB
 · exact Nat.floor_lt hB
 · rw [Nat.floor_of_nonpos hB.le]
   have:(0:ℝ)<p:=mod_cast hp.pos
   exact ⟨fun _↦by linarith,fun _↦hp.pos⟩
lemma zz9i {B A:ℝ} {p:ℕ}:p∈primesIoc B A↔p.Prime∧B<p∧(p:ℝ)≤A:=by
 simp only [primesIoc,memFilter,mem_Ioc]
 constructor
 · rintro ⟨⟨h1,h2⟩,hp⟩
   exact ⟨hp,(zz3f hp).1 h1,(zz3e hp).1 h2⟩
 · rintro ⟨hp,h1,h2⟩
   exact ⟨⟨(zz3f hp).2 h1,(zz3e hp).2 h2⟩,hp⟩
lemma zzbh (b:ℝ→ℝ) {B A:ℝ} (hB:0≤B) (hBA:B≤A):
   ∑ j∈range (⌊A⌋₊-⌊B⌋₊+1),
       b (clampPt B A (j+1))*(S (clampPt B A (j+1))-S (clampPt B A j))=
     ∑ p∈primesIoc B A,b p/p:=by
 have hmN:⌊B⌋₊≤⌊A⌋₊:=Nat.floor_le_floor hBA
 have hS:∀ j,S (clampPt B A j)=S ((min (⌊B⌋₊+j) ⌊A⌋₊:ℕ):ℝ):=fun j↦by
   rw [S_eq_S_floor,zzca hB hBA]
 rw [sum_range_succ,hS,hS,show min (⌊B⌋₊+(⌊A⌋₊-⌊B⌋₊+1)) ⌊A⌋₊=⌊A⌋₊ by omega,
   show min (⌊B⌋₊+(⌊A⌋₊-⌊B⌋₊)) ⌊A⌋₊=⌊A⌋₊ by omega,sub_self,mulZero,addZero,
   primesIoc,sum_filter,← Finset.Ico_add_one_add_one_eq_Ioc,sum_Ico_eq_sum_range,
   show ⌊A⌋₊+1-(⌊B⌋₊+1)=⌊A⌋₊-⌊B⌋₊ by omega]
 refine sumCongr rfl fun j hj↦?_
 have hj:j<⌊A⌋₊-⌊B⌋₊:=memRange.1 hj
 have hc:clampPt B A (j+1)=((⌊B⌋₊+(j+1):ℕ):ℝ):=by
   refine clampPt_eq natAr ?_
   exact (Nat.le_floor_iff (hB.trans hBA)).1 natAr
 rw [hS,hS,minEqL natAr,minEqL natAr,hc,
   show ⌊B⌋₊+(j+1)=⌊B⌋₊+j+1 by ring,S_succ_sub,
   show ⌊B⌋₊+1+j=⌊B⌋₊+j+1 by ring]
 split_ifs <;> simp [divEqMulInv]
lemma S_asymp_nn:∃ c5 C:ℝ,0≤C∧∀ x≥2,|S x-ln (ln x)-c5|≤C*E x:=by
 obtain ⟨c5,C,hC⟩:=S_asymp
 refine ⟨c5,C,?_,hC⟩
 exact nnMulNnL ((abs_nonneg _).trans (hC 2 leRfl)) (E_pos 2)
lemma lemma13_Ioc:∃ C,0≤C∧∀ (b:ℝ→ℝ) (A B:ℝ),2≤B→B≤A→
   MonotoneOn b (Set.Icc B A)→(∀ x∈Set.Icc B A,0≤b x)→
   |∑ p∈primesIoc B A,b p/p-∫ x in B..A,b x/(x*ln x)|≤C*b A*E B:=by
 obtain ⟨c5,C,hC0,hC⟩:=S_asymp_nn
 refine ⟨2+2*C,arith,fun b A B hB hBA hb hb0↦?_⟩
 set n:=⌊A⌋₊-⌊B⌋₊+1
 have h0:clampPt B A 0=B:=clampPt_zero arith
 have hn:clampPt B A n=A:=clampPt_last hBA
 have h2:∀ j,2≤clampPt B A j:=fun j↦hB.trans (le_clampPt B A j)
 have hE:∀ j,E (clampPt B A j)≤E B:=fun j↦
   E_le_E arith (le_clampPt B A j)
 have hFf:∀ j<n,∫ x in clampPt B A j..clampPt B A (j+1),(x*ln x)⁻¹=
     (ln (ln (clampPt B A (j+1)))+c5)-(ln (ln (clampPt B A j))+c5):=by
   intro j _
   rw [zz88 (by linarith [h2 j]) (zz84 B A (Nat.le_succ j))]
   ring
 have hδ:∀ j<n,(ln (ln (clampPt B A (j+1)))+c5)-(ln (ln (clampPt B A j))+c5)≤
     2*E B:=by
   intro j _
   have hj:=h2 j
   have hlog:0<ln (clampPt B A j):=logPos arith
   calc _=ln (ln (clampPt B A (j+1)))-ln (ln (clampPt B A j)):=ringR
     _≤(clampPt B A (j+1)-clampPt B A j)/(clampPt B A j*ln (clampPt B A j)):=
         zz72 arith (zz84 B A (Nat.le_succ j))
     _≤1/(clampPt B A j*ln (clampPt B A j)):=by
         gcongr
         linarith [zzb6 B A j]
     _≤2*E (clampPt B A j):=zzbp hj
     _≤2*E B:=by linarith [hE j]
 have hε:∀ j≤n,|S (clampPt B A j)-(ln (ln (clampPt B A j))+c5)|≤C*E B:=by
   intro j _
   rw [← sub_sub]
   exact (hC _ (h2 j)).trans (mulMonoL (hE j) hC0)
 have key:=zz6i (n:=n) (a:=clampPt B A) (zz84 B A)
   (b:=b) (f:=fun x↦(x*ln x)⁻¹) (F:=fun x↦ln (ln x)+c5)
   (g:=fun j↦S (clampPt B A j)) (by linarith [E_pos B]) (by rw [h0,hn];exact hb)
   (by rw [h0];exact hb0 B ⟨leRfl,hBA⟩)
   (by
     rw [h0,hn]
     intro x hx
     have:0<ln x:=logPos (by linarith [hx.1])
     have:0<x:=by linarith [hx.1]
     positivity)
   (by rw [h0,hn];exact zz56 arith) hFf hδ hε
 rw [h0,hn,zzbh b arith hBA] at key
 simp_rw [divEqMulInv (b _)]
 calc _≤(2*E B+2*(C*E B))*b A:=key
   _=(2+2*C)*b A*E B:=ringR
lemma zz3d {t:Fs ℕ} {v:ℝ} (h:∀ p∈t,(p:ℝ)=v) (φ:ℝ→ℝ)
   (hφ:0≤φ v):0≤∑ p∈t,φ p∧∑ p∈t,φ p≤φ v:=by
 have hcard:t.card≤1:=card_le_one.2 fun a ha b hb↦by
   exact_mod_cast (h a ha).trans (h b hb).symm
 have hcard':(t.card:ℝ)≤1:=mod_cast hcard
 rw [sumCongr rfl fun p hp↦by rw [h p hp],sumCst,nsmul_eq_mul]
 exact ⟨posR,narith⟩
lemma zz73:∃ C,0≤C∧∀ (b:ℝ→ℝ) (A B:ℝ) (s:Fs ℕ),2≤B→
   B≤A→MonotoneOn b (Set.Icc B A)→(∀ x∈Set.Icc B A,0≤b x)→
   (∀ p∈s,p.Prime∧B≤p∧(p:ℝ)≤A)→(∀ p:ℕ,p.Prime→B<p→(p:ℝ)<A→p∈s)→
   |∑ p∈s,b p/p-∫ x in B..A,b x/(x*ln x)|≤C*b A*E B:=by
 obtain ⟨C,hC0,hC⟩:=lemma13_Ioc
 refine ⟨C+1,arith,fun b A B s hB hBA hb hb0 hs1 hs2↦?_⟩
 have hB0:0<B:=arith
 have hbA:0≤b A:=hb0 A ⟨hBA,leRfl⟩
 have hbB:0≤b B:=hb0 B ⟨leRfl,hBA⟩
 have hbBA:b B≤b A:=hb ⟨leRfl,hBA⟩ ⟨hBA,leRfl⟩ hBA
 have h1:=zz3d (t:=s \ primesIoc B A) (v:=B) (fun p hp↦by
     rw [memSdiff,zz9i] at hp
     obtain ⟨hp1,hp2⟩:=hp
     obtain ⟨hpp,hBp,hpA⟩:=hs1 p hp1
     exact le_antisymm (not_lt.1 fun h↦hp2 ⟨hpp,h,hpA⟩) hBp)
   (fun x↦b x/x) (divNN hbB hB0.le)
 have h2:=zz3d (t:=primesIoc B A \ s) (v:=A) (fun p hp↦by
     rw [memSdiff,zz9i] at hp
     obtain ⟨⟨hpp,hBp,hpA⟩,hp2⟩:=hp
     exact le_antisymm hpA (not_lt.1 fun h↦hp2 (hs2 p hpp hBp h)))
   (fun x↦b x/x) (divNN hbA arith)
 have h3:b B/B≤b A*E B:=by
   calc b B/B≤b A/B:=by gcongr
     _=b A*B⁻¹:=divEqMulInv _ _
     _≤b A*E B:=mulMonoL (inv_le_E hB) hbA
 have h4:b A/A≤b A*E B:=by
   calc b A/A≤b A/B:=by gcongr
     _=b A*B⁻¹:=divEqMulInv _ _
     _≤b A*E B:=mulMonoL (inv_le_E hB) hbA
 have hdiff:=sum_sdiff_sub_sum_sdiff (s₁:=primesIoc B A) (s₂:=s) (f:=fun p:ℕ↦b p/p)
 have hI:=hC b A B hB hBA hb hb0
 rw [abs_le] at hI ⊢
 constructor <;> nlinarith [E_pos B]
end Sieve
end
section
open Real Filter Topology
namespace Sieve
end Sieve
end
section
open Real Set Filter Topology MeasureTheory Finset
namespace Sieve
lemma zz7k {F:ℝ→ℝ} {y α β:ℝ} (hy:1<y) (hα:0<α) (hαβ:α≤β):
   ∫ u in y^(1/β)..y^(1/α),F (ln y/ln u)/(u*ln u)=
     ∫ t in α..β,F t/t:=by
 set L:=ln y
 have hL:0<L:=logPos hy
 have hy0:0<y:=arith
 set f:ℝ→ℝ:=fun t=> exp (L*t⁻¹)
 set f':ℝ→ℝ:=fun t=> exp (L*t⁻¹)*(L*-(t^2)⁻¹)
 have hpos:∀ x∈uIcc α β,0<x:=fun x hx=> by
   rw [uIccLe hαβ] at hx;linarith [hx.1]
 have hderiv:∀ x,0<x→DerivAt f (f' x) x:=fun x hx=>
   ((hasDerivAt_inv hx.ne').const_mul L).exp
 have hfA:∀ γ,f γ=y^(1/γ):=fun γ=> by
   simp only [f];rw [rpDefPos hy0,oneDiv]
 have h:=intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (a:=α) (b:=β) (f:=f)
   (f':=f') (g:=fun u=> F (L/ln u)/(u*ln u))
   (contOnForallContAt fun x hx=> (hderiv x (hpos x hx)).continuousAt)
   (fun x hx=> hderiv x (by
     rw [minEqL hαβ] at hx;linarith [hx.1]))
   (fun x hx=> by
     simp only [f']
     rw [mul_neg]
     exact mulNpNnNp (expPos _).le
       (neg_nonpos.2 (mulNN hL.le posR)))
 rw [hfA,hfA,intervalIntegral.integral_symm (y^(1/β)) (y^(1/α))] at h
 have hcongr:∫ x in α..β,((fun u=> F (L/ln u)/(u*ln u)) ∘ f) x*f' x=
     ∫ x in α..β,-(F x/x):=by
   refine intCongr fun x hx=> ?_
   have hx0:=hpos x hx
   simp only [Function.comp,f,f',log_exp]
   have:L/(L*x⁻¹)=x:=by field_simp
   rw [this]
   have:=expPos (L*x⁻¹)
   field_simp
 rw [hcongr,intNeg,neg_inj] at h
 exact h.symm
lemma zz0g {y:ℝ} (hy:0<y) (γ:ℝ):ln (y^(1/γ))=ln y/γ:=by
 rw [log_rpow hy];ring
lemma zz1m {y α β u:ℝ} (hy:1<y) (hα:0<α) (hαβ:α≤β)
   (hu:u∈Icc (y^(1/β)) (y^(1/α))):0<ln u∧ln y/ln u∈Icc α β:=by
 have hL:0<ln y:=logPos hy
 have hy0:0<y:=arith
 have hβ:0<β:=hα.trans_le hαβ
 have hB0:0<y^(1/β):=rpowPos hy0 _
 have hu0:0<u:=hB0.trans_le hu.1
 have h1:ln y/β≤ln u:=zz0g hy0 β ▸ logMono hB0 hu.1
 have h2:ln u≤ln y/α:=zz0g hy0 α ▸ logMono hu0 hu.2
 have hlu:0<ln u:=(div_pos hL hβ).trans_le h1
 refine ⟨hlu,?_,?_⟩
 · rw [leDiv hlu];rw [leDiv hα] at h2;linarith
 · rw [divLe hlu];rw [divLe hβ] at h1;linarith
lemma zz6o:∃ C,0≤C∧∀ (F:ℝ→ℝ) (y α β:ℝ) (S:Fs ℕ),1<y→0<α→
   α≤β→2≤y^(1/β)→AntitoneOn F (Icc α β)→(∀ t∈Icc α β,0≤F t)→
   (∀ p∈S,p.Prime∧y^(1/β)≤p∧(p:ℝ)≤y^(1/α))→
   (∀ p:ℕ,p.Prime→y^(1/β)<p→(p:ℝ)<y^(1/α)→p∈S)→
   |∑ p∈S,F (ln y/ln p)/p-∫ t in α..β,F t/t|≤C*F α*E (y^(1/β)):=by
 obtain ⟨C,hC0,hC⟩:=zz73
 refine ⟨C,hC0,fun F y α β S hy hα hαβ hB hF hF0 hS1 hS2=> ?_⟩
 have hL:0<ln y:=logPos hy
 have hy0:0<y:=arith
 have hBA:y^(1/β)≤y^(1/α):=
   rpowExpLe hy.le (oneDivLeOneDivLe hα hαβ)
 have hmono:MonotoneOn (fun u=> F (ln y/ln u)) (Icc (y^(1/β)) (y^(1/α))):=by
   intro u hu v hv huv
   obtain ⟨hlu,hmu⟩:=zz1m hy hα hαβ hu
   obtain ⟨hlv,hmv⟩:=zz1m hy hα hαβ hv
   exact hF hmv hmu (divAntiL hL.le hlu
     (logMono (by linarith [hu.1]) huv))
 have h:=hC (fun u=> F (ln y/ln u)) (y^(1/α)) (y^(1/β)) S hB hBA hmono
   (fun u hu=> hF0 _ (zz1m hy hα hαβ hu).2) hS1 hS2
 rwa [zz7k hy hα hαβ,zz0g hy0,div_div_cancel₀ hL.ne'] at h
lemma zz1y {y:ℝ} {p:ℕ} (hy:0<y) (hp:1<p):
   ln (y/p)=ln p*(ln y/ln p-1):=by
 have hlp:0<ln (p:ℝ):=logPos (by exact_mod_cast hp)
 rw [log_div hy.ne' posR,mul_sub,mul_div_cancel₀ _ hlp.ne',mulOne]
lemma zz92 {y α:ℝ} {p:ℕ} (hy:1<y) (hα:0<α) (hp:1<p)
   (hpA:(p:ℝ)≤y^(1/α)):α≤ln y/ln p:=by
 have hlp:0<ln (p:ℝ):=logPos (by exact_mod_cast hp)
 have h:=logMono posR hpA
 rw [zz0g arith] at h
 rw [leDiv hlp];rw [leDiv hα] at h;linarith
lemma antiOn_div_sub_one:AntitoneOn (fun t:ℝ=> t/(t-1)) (Ioi 1):=by
 intro u hu v hv huv
 have hu1:0<u-1:=by linarith [hu.out]
 have hv1:0<v-1:=by linarith [hv.out]
 simp only
 rw [div_le_div_iff₀ hv1 hu1];nlinarith
lemma cor1:∃ C,0≤C∧∀ (M:ℝ→ℝ) (y α β:ℝ),1<y→2≤α→α≤β→
   2≤y^(1/β)→AntitoneOn M (Icc (α-1) (β-1))→(∀ t∈Icc (α-1) (β-1),0≤M t)→
   |∑ p∈(primes (y^(1/α))).filter (fun p:ℕ=> y^(1/β)≤p),
       M (ln y/ln p-1)/(p*ln (y/p)) -
     (∫ t in α..β,M (t-1)/(t-1))/ln y|≤
     C*M (α-1)*E (y^(1/β))/ln y:=by
 obtain ⟨C,hC0,hC⟩:=zz6o
 refine ⟨2*C,arith,fun M y α β hy hα hαβ hB hM hM0=> ?_⟩
 have hL:0<ln y:=logPos hy
 have hy0:0<y:=arith
 set F:ℝ→ℝ:=fun t=> M (t-1)*(t/(t-1))/ln y with hFdef
 have hMt:AntitoneOn (fun t=> M (t-1)) (Icc α β):=fun u hu v hv huv=>
   hM ⟨by linarith [hu.1],by linarith [hu.2]⟩ ⟨by linarith [hv.1],by linarith [hv.2]⟩
     arith
 have hF:AntitoneOn F (Icc α β):=by
   have:=zz3t hMt (antiOn_div_sub_one.mono fun t ht=>
     show (1:ℝ)<t by linarith [ht.1])
     (fun t ht=> hM0 _ ⟨by linarith [ht.1],by linarith [ht.2]⟩)
     fun t ht=> divNN (by linarith [ht.1]) (by linarith [ht.1])
   exact fun u hu v hv huv=> divMonoR (this hu hv huv) hL.le
 have hF0:∀ t∈Icc α β,0≤F t:=fun t ht=>
   divNN (mulNN (hM0 _ ⟨by linarith [ht.1],by linarith [ht.2]⟩)
     (divNN (by linarith [ht.1]) (by linarith [ht.1]))) hL.le
 have h:=hC F y α β ((primes (y^(1/α))).filter (fun p:ℕ=> y^(1/β)≤p)) hy
   arith hαβ hB hF hF0
   (fun p hp=> by
     rw [memFilter,mem_primes] at hp
     exact ⟨hp.1.1,hp.2,hp.1.2.le⟩)
   (fun p hp h1 h2=> by
     rw [memFilter,mem_primes];exact ⟨⟨hp,h2⟩,h1.le⟩)
 have hsum:∑ p∈(primes (y^(1/α))).filter (fun p:ℕ=> y^(1/β)≤p),
     F (ln y/ln p)/p=∑ p∈(primes (y^(1/α))).filter
       (fun p:ℕ=> y^(1/β)≤p),M (ln y/ln p-1)/(p*ln (y/p)):=by
   refine sumCongr rfl fun p hp=> ?_
   rw [memFilter,mem_primes] at hp
   have hp1:=hp.1.1.one_lt
   have hlp:0<ln (p:ℝ):=logPos (by exact_mod_cast hp1)
   have ht:=zz92 hy arith hp1 hp.1.2.le
   rw [zz1y hy0 hp1]
   simp only [F]
   have:(p:ℝ)≠0:=posR
   field_simp
 have hint:∫ t in α..β,F t/t=(∫ t in α..β,M (t-1)/(t-1))/ln y:=by
   rw [← intDiv]
   refine intCongr fun t ht=> ?_
   rw [uIccLe hαβ] at ht
   have:0<t:=by linarith [ht.1]
   have:t-1≠0:=by linarith [ht.1]
   simp only [F]
   field_simp
 have hFα:F α≤2*M (α-1)/ln y:=by
   have hMα:=hM0 (α-1) ⟨leRfl,arith⟩
   have:α/(α-1)≤2:=by rw [divLe arith];linarith
   simp only [F]
   exact divMonoR narith hL.le
 rw [hsum,hint] at h
 refine h.trans ?_
 calc C*F α*E (y^(1/β))≤C*(2*M (α-1)/ln y)*E (y^(1/β)):=by
       have:=E_pos (y^(1/β))
       gcongr
   _=2*C*M (α-1)*E (y^(1/β))/ln y:=ringR
lemma cor1_le:∃ C,0≤C∧∀ (M:ℝ→ℝ) (y α β:ℝ),1<y→2≤α→α≤β→
   2≤y^(1/β)→AntitoneOn M (Icc (α-1) (β-1))→(∀ t∈Icc (α-1) (β-1),0≤M t)→
   ∑ p∈(primes (y^(1/α))).filter (fun p:ℕ=> y^(1/β)≤p),
       M (ln y/ln p-1)/(p*ln (y/p))≤
     (∫ t in α..β,M (t-1)/(t-1))/ln y+C*M (α-1)*E (y^(1/β))/ln y:=by
 obtain ⟨C,hC0,hC⟩:=cor1
 exact ⟨C,hC0,fun M y α β hy hα hαβ hB hM hM0=> by
   linarith [(abs_le.1 (hC M y α β hy hα hαβ hB hM hM0)).2]⟩
lemma zz9r (lo lower':Bool) {s:ℝ} (hs:2≤ s):
   G lower' (s-1)*(s^2/(s-1)^2)≤32*s^2*G lo s:=by
 have hs1:0<s-1:=arith
 have hq:s^2/(s-1)^2≤4:=by
   rw [divLe (pow_pos hs1 2)];nlinarith
 have hq0:0≤ s^2/(s-1)^2:=posR
 have hG':=G_pos lower' (s-1)
 have hG:=(G_mem lo s).1
 have h8:G lower' (s-1)≤8*s^2*G lo s:=by
   rcases leTotal 3 s with h3 | h3
   · have:=(G_mem lower' (s-1)).2
     have:=zz7x h3
     nlinarith
   · have:=G_le_two lower' (s-1)
     have hB:bigM 3≤bigM s:=bigM_anti h3
     have:=zz9o
     have:1/2≤G lo s:=arith
     nlinarith
 calc G lower' (s-1)*(s^2/(s-1)^2)≤8*s^2*G lo s*4:=
       mulLeMul h8 hq hq0 (by have:=G_pos lo s;positivity)
   _=32*s^2*G lo s:=ringR
lemma zz7r {y t a:ℝ} (ht:1≤t) (hta:t≤a):
   (1+t^2*ln t^21/ln y^2)^(5*(t-1))≤delta a y:=by
 have hlt:=logNN ht
 have hla:ln t≤ln a:=logMono arith hta
 have hx0:=lsx_nn (ln y) ht
 have hxa:t^2*ln t^21/ln y^2≤a^2*ln a^21/ln y^2:=by
   gcongr
 rw [delta]
 calc (1+t^2*ln t^21/ln y^2)^(5*(t-1))
     ≤(1+a^2*ln a^21/ln y^2)^(5*(t-1)):=
       rpLeRp arith arith arith
   _≤_:=rpowExpLe arith arith
lemma zz7u {G:ℝ→ℝ} {y:ℝ} {p:ℕ} (hy:1<y) (hp:1<p)
   (ht:2≤ln y/ln p) (hG:0≤G (ln y/ln p-1)):
   delta (ln y/ln p-1) (y/p)*G (ln y/ln p-1)/(p*ln (y/p)^2)≤
     (1+(ln y/ln p)^2*ln (ln y/ln p)^21/ln y^2)^
       (5*(ln y/ln p-1))*G (ln y/ln p-1)*
       ((ln y/ln p)^2/(ln y/ln p-1)^2)/ln y^2/p:=by
 have hlp:0<ln (p:ℝ):=logPos (by exact_mod_cast hp)
 have hy0:0<y:=arith
 have hyp:=zz1y hy0 hp
 set t:=ln y/ln p with htdef
 have hLt:ln y=ln p*t:=by rw [htdef];field_simp
 have ht1:0<t-1:=arith
 have hp0:(0:ℝ)<p:=posR
 have hb:(t-1)^2*ln (t-1)^21/ln (y/p)^2=
     t^2*ln (t-1)^21/ln y^2:=by
   rw [hyp,hLt];field_simp
 have hl1:0≤ln (t-1):=logNN arith
 have hl2:ln (t-1)≤ln t:=logMono ht1 arith
 have hbase:t^2*ln (t-1)^21/ln y^2≤t^2*ln t^21/ln y^2:=by
   gcongr
 have hb0:0≤t^2*ln (t-1)^21/ln y^2:=posR
 rw [delta,hb]
 have hrest:G (t-1)/(p*ln (y/p)^2)=
     G (t-1)*(t^2/(t-1)^2)/ln y^2/p:=by
   rw [hyp,hLt];field_simp
 calc (1+t^2*ln (t-1)^21/ln y^2)^(5*(t-1))*G (t-1)/
       (p*ln (y/p)^2)
     =(1+t^2*ln (t-1)^21/ln y^2)^(5*(t-1))*
         (G (t-1)/(p*ln (y/p)^2)):=ringR
   _≤(1+t^2*ln t^21/ln y^2)^(5*(t-1))*
         (G (t-1)/(p*ln (y/p)^2)):=by
       gcongr
   _=_:=by rw [hrest];ring
lemma zzco (lo:Bool):G (!lo)=majG (if lo then 1 else 0):=by
 cases lo
 · simp [zz0v (⟨0,rfl⟩:Even 0)]
 · simp [majG_of_odd odd_one]
lemma zz8n (lo:Bool):
   G lo=majG ((if lo then 1 else 0)+1):=by
 cases lo
 · simp [majG_of_odd odd_one]
 · simp [zz0v (⟨1,rfl⟩:Even 2)]
lemma cor3_large:∃ C,0≤C∧∀ (lo:Bool) (y s b:ℝ) (S:Fs ℕ),1<y→
   exp 32≤ s→s≤b→2≤y^(1/b)→b^2*ln b^20≤ln y^2/160→
   (∀ p∈S,p.Prime∧y^(1/b)≤p∧(p:ℝ)≤y^(1/s))→
   (∀ p:ℕ,p.Prime→y^(1/b)<p→(p:ℝ)<y^(1/s)→p∈S)→
   ∑ p∈S,delta (ln y/ln p-1) (y/p)*G (!lo) (ln y/ln p-1)/
       (p*ln (y/p)^2)≤
     delta s y*G lo s/ln y^2*(1+C*b^2*E (y^(1/b))):=by
 obtain ⟨C,hC0,hC⟩:=zz6o
 refine ⟨32*C,arith,fun lo y s b S hy hs hsb hB hb hS1 hS2=> ?_⟩
 set r:ℕ:=if lo then 1 else 0
 have hG':=zzco lo
 have hGs:G lo s=majG (r+1) s:=by rw [zz8n]
 have hL:0<ln y:=logPos hy
 have hL2:0<ln y^2:=posR
 have hs4:=zz0z hs
 set Φ:ℝ→ℝ:=fun t=> (1+t^2*ln t^21/ln y^2)^(5*(t-1))*majG r (t-1)*
   (t^2/(t-1)^2)/ln y^2 with hΦdef
 have hΦ:AntitoneOn Φ (Icc s b):=fun u hu v hv huv=>
   divMonoR (zza2 r hs hb hu hv huv) hL2.le
 have hΦ0:∀ t∈Icc s b,0≤Φ t:=fun t ht=> by
   have ht1:(1:ℝ)≤t:=by linarith [ht.1]
   have:=lsx_nn (ln y) ht1
   have:=majG_pos r (t-1)
   exact divNN (mulNN (mulNN (rpowPos arith _).le this.le)
     posR) hL2.le
 have h13:=hC Φ y s b S hy arith hsb hB hΦ hΦ0 hS1 hS2
 have hsum:∑ p∈S,delta (ln y/ln p-1) (y/p)*G (!lo) (ln y/ln p-1)/
     (p*ln (y/p)^2)≤∑ p∈S,Φ (ln y/ln p)/p:=by
   refine sumLeSum fun p hp=> ?_
   obtain ⟨hpp,hpB,hpA⟩:=hS1 p hp
   have ht:=(zz1m hy arith hsb ⟨hpB,hpA⟩).2
   rw [hG']
   exact zz7u hy hpp.one_lt (by linarith [ht.1]) (majG_pos _ _).le
 have hint:∫ t in s..b,Φ t/t=(∫ t in s..b,(1+t^2*ln t^21/ln y^2)^
     (5*(t-1))*majG r (t-1)*t/(t-1)^2)/ln y^2:=by
   rw [← intDiv]
   refine intCongr fun t ht=> ?_
   rw [uIccLe hsb] at ht
   have:t≠0:=by linarith [ht.1]
   have:t-1≠0:=by linarith [ht.1]
   simp only [Φ]
   field_simp
 have h11:=lemma11 r hs hsb hb
 have hΦs:Φ s≤delta s y*(32*s^2*majG (r+1) s)/ln y^2:=by
   have h1:=zz7r (y:=y) (by linarith:(1:ℝ)≤ s) leRfl
   have h2:=zz9r lo (!lo) (by linarith:(2:ℝ)≤ s)
   rw [hG',hGs] at h2
   have h3:0≤ majG r (s-1)*(s^2/(s-1)^2):=by
     have:=majG_pos r (s-1);positivity
   show (1+s^2*ln s^21/ln y^2)^(5*(s-1))*majG r (s-1)*
     (s^2/(s-1)^2)/ln y^2≤_
   rw [mulAssoc _ (majG r (s-1))]
   exact divMonoR (mulLeMul h1 h2 h3 (delta_pos arith y).le)
     hL2.le
 rw [abs_le] at h13
 rw [hint] at h13
 have hpE:=E_pos (y^(1/b))
 have hδ:=delta_pos (by linarith:(1:ℝ)≤ s) y
 have hG:=majG_pos (r+1) s
 have hsb2:s^2≤b^2:=by gcongr
 rw [hGs]
 have e1:C*Φ s*E (y^(1/b))≤
     C*(delta s y*(32*s^2*majG (r+1) s)/ln y^2)*E (y^(1/b)):=by
   gcongr
 have e2:C*(delta s y*(32*s^2*majG (r+1) s)/ln y^2)*E (y^(1/b))≤
     delta s y*majG (r+1) s/ln y^2*(32*C*b^2*E (y^(1/b))):=by
   have h0:0≤C*delta s y*majG (r+1) s*E (y^(1/b))*32:=
     mulNN (mulNN (mulNN (mulNN hC0 hδ.le) hG.le) hpE.le) numR
   calc C*(delta s y*(32*s^2*majG (r+1) s)/ln y^2)*E (y^(1/b))
       =C*delta s y*majG (r+1) s*E (y^(1/b))*32*s^2/ln y^2:=by
         ring
     _≤C*delta s y*majG (r+1) s*E (y^(1/b))*32*b^2/ln y^2:=
         divMonoR (mulMonoL hsb2 h0) hL2.le
     _=_:=ringR
 have e3:(∫ t in s..b,(1+t^2*ln t^21/ln y^2)^(5*(t-1))*
     majG r (t-1)*t/(t-1)^2)/ln y^2≤delta s y*majG (r+1) s/ln y^2:=
   divMonoR h11.le hL2.le
 calc _≤∑ p∈S,Φ (ln y/ln p)/p:=hsum
   _≤_:=narith
lemma cor3_small:∃ C,0≤C∧∀ (lo:Bool) (y s a:ℝ) (S:Fs ℕ),1<y→
   errLower lo≤ s→s≤a→a≤exp 32→2≤y^(1/a)→
   (∀ p∈S,p.Prime∧y^(1/a)≤p∧(p:ℝ)≤y^(1/s))→
   (∀ p:ℕ,p.Prime→y^(1/a)<p→(p:ℝ)<y^(1/s)→p∈S)→
   ∑ p∈S,delta (ln y/ln p-1) (y/p)*G (!lo) (ln y/ln p-1)/
       (p*ln (y/p)^2)≤
     delta (exp 32) y/ln y^2*
       (G lo s-G lo a+C*s^2*G lo s*E (y^(1/a))):=by
 obtain ⟨C,hC0,hC⟩:=zz6o
 refine ⟨32*C,arith,fun lo y s a S hy hs hsa ha hB hS1 hS2=> ?_⟩
 have hs2:2≤ s:=(zz4q lo).trans hs
 have hL:0<ln y:=logPos hy
 have hL2:0<ln y^2:=posR
 set F:ℝ→ℝ:=fun t=> G (!lo) (t-1)*(t^2/(t-1)^2) with hFdef
 have hF:AntitoneOn F (Icc s a):=
   zz3t (fun u _ v _ huv=> G_anti _ arith)
     (antiOn_sq_div_sq_sub_one.mono fun t ht=> show (1:ℝ)<t by linarith [ht.1])
     (fun t _=> (G_pos _ _).le) fun t _=> by positivity
 have hF0:∀ t∈Icc s a,0≤F t:=fun t _=> by
   have:=G_pos (!lo) (t-1);positivity
 have h13:=hC F y s a S hy arith hsa hB hF hF0 hS1 hS2
 have hδ0:0≤delta (exp 32) y:=
   (delta_pos (by linarith [zz0z (le_refl (exp 32))]) y).le
 have hsum:∑ p∈S,delta (ln y/ln p-1) (y/p)*G (!lo) (ln y/ln p-1)/
     (p*ln (y/p)^2)≤delta (exp 32) y/ln y^2*∑ p∈S,F (ln y/ln p)/p:=by
   rw [mul_sum]
   refine sumLeSum fun p hp=> ?_
   obtain ⟨hpp,hpB,hpA⟩:=hS1 p hp
   have ht:=(zz1m hy arith hsa ⟨hpB,hpA⟩).2
   refine (zz7u hy hpp.one_lt (by linarith [ht.1]) (G_pos _ _).le).trans ?_
   have hg:=zz7r (y:=y) (by linarith [ht.1]:(1:ℝ)≤log y/log p)
     (ht.2.trans ha)
   have hF1:0≤F (ln y/ln p):=hF0 _ ht
   have hp0:(0:ℝ)<p:=mod_cast hpp.pos
   calc _=(1+(ln y/ln p)^2*ln (ln y/ln p)^21/ln y^2)^
           (5*(ln y/ln p-1))*F (ln y/ln p)/ln y^2/p:=by
         simp only [F];ring
     _≤delta (exp 32) y*F (ln y/ln p)/ln y^2/p:=by gcongr
     _=_:=ringR
 have hint:∫ t in s..a,F t/t=G lo s-G lo a:=by
   rw [← zzam lo hs hsa]
   refine intCongr fun t ht=> ?_
   rw [uIccLe hsa] at ht
   have:t≠0:=by linarith [ht.1]
   have:t-1≠0:=by linarith [ht.1]
   simp only [F]
   field_simp
 have hFs:F s≤32*s^2*G lo s:=zz9r lo (!lo) hs2
 rw [abs_le,hint] at h13
 have hpE:=E_pos (y^(1/a))
 have hmain:∑ p∈S,F (ln y/ln p)/p≤
     G lo s-G lo a+32*C*s^2*G lo s*E (y^(1/a)):=by
   have:C*F s*E (y^(1/a))≤
       C*(32*s^2*G lo s)*E (y^(1/a)):=by gcongr
   linarith [h13.2]
 calc _≤_:=hsum
   _≤_:=mulMonoL hmain (divNN hδ0 hL2.le)
lemma zz07 {y u v:ℝ} (hy:1≤y) (hu:0<u) (huv:u≤v):
   y^(1/v)≤y^(1/u):=
 rpowExpLe hy (oneDivLeOneDivLe hu huv)
lemma cor3_primes:∃ C,0≤C∧∀ (lo:Bool) (y s b:ℝ),1<y→
   errLower lo≤ s→exp 32≤b→2≤y^(1/b)→b^2*ln b^20≤ln y^2/160→
   ∑ p∈(primes (y^(1/s))).filter (fun p:ℕ=> y^(1/b)≤p),
       delta (ln y/ln p-1) (y/p)*G (!lo) (ln y/ln p-1)/
         (p*ln (y/p)^2)≤
     delta (max s (exp 32)) y*G lo s/ln y^2*
       (1+C*b^2*E (y^(1/b))):=by
 obtain ⟨C1,hC1,h₁⟩:=cor3_large
 obtain ⟨C2,hC2,h₂⟩:=cor3_small
 refine ⟨C1+C2,arith,fun lo y s b hy hs hb32 hB hb=> ?_⟩
 set s0:=exp 32 with hs₀
 have hs2:2≤ s:=(zz4q lo).trans hs
 have hs₀4:4<s0:=zz0z leRfl
 have hL2:0<ln y^2:=by have:=logPos hy;positivity
 have hpE:=E_pos (y^(1/b))
 have hGs:=G_pos lo s
 set S:=(primes (y^(1/s))).filter (fun p:ℕ=> y^(1/b)≤p) with hS
 have hRHS:0≤delta (max s s0) y*G lo s/ln y^2*
     (1+(C1+C2)*b^2*E (y^(1/b))):=by
   have:=delta_pos (by linarith [leMaxL s s0]:(1:ℝ)≤ max s s0) y
   have:0≤(C1+C2)*b^2*E (y^(1/b)):=
     mulNN (mulNN arith (sqNN b)) hpE.le
   positivity
 rcases lt_or_ge b s with hbs | hsb
 ·
   have hempty:S=∅:=by
     refine Finset.eq_empty_of_forall_notMem fun p hp=> ?_
     rw [hS,memFilter,mem_primes] at hp
     have:=zz07 hy.le arith hbs.le
     linarith [hp.1.2,hp.2]
   rw [hempty,sum_empty]
   exact hRHS
 rcases leTotal s0 s with hs₀s | hss0
 ·
   rw [maxEqL hs₀s]
   refine (h₁ lo y s b S hy hs₀s hsb hB hb (fun p hp=> ?_) fun p hp h1 h2=> ?_).trans ?_
   · rw [hS,memFilter,mem_primes] at hp;exact ⟨hp.1.1,hp.2,hp.1.2.le⟩
   · rw [hS,memFilter,mem_primes];exact ⟨⟨hp,h2⟩,h1.le⟩
   · have:=delta_pos (by linarith:(1:ℝ)≤ s) y
     gcongr
     linarith
 rw [maxEqR hss0]
 have hB₀:y^(1/b)≤y^(1/s0):=zz07 hy.le arith hb32
 have hB₀s:y^(1/s0)≤y^(1/s):=zz07 hy.le arith hss0
 rw [← sum_filter_add_sum_filter_not S (fun p:ℕ=> y^(1/s0)≤p)]
 have e₁:=h₂ lo y s s0 (S.filter fun p:ℕ=> y^(1/s0)≤p) hy hs hss0 leRfl
   arith (fun p hp=> by
     rw [memFilter,hS,memFilter,mem_primes] at hp
     exact ⟨hp.1.1.1,hp.2,hp.1.1.2.le⟩)
   (fun p hp h1 h2=> by
     rw [memFilter,hS,memFilter,mem_primes]
     exact ⟨⟨⟨hp,h2⟩,arith⟩,h1.le⟩)
 have e₂:=h₁ lo y s0 b (S.filter fun p:ℕ=> ¬ y^(1/s0)≤p) hy leRfl hb32 hB hb
   (fun p hp=> by
     rw [memFilter,hS,memFilter,mem_primes] at hp
     exact ⟨hp.1.1.1,hp.1.2,(not_le.1 hp.2).le⟩)
   (fun p hp h1 h2=> by
     rw [memFilter,hS,memFilter,mem_primes]
     exact ⟨⟨⟨hp,arith⟩,h1.le⟩,not_le.2 h2⟩)
 refine (addLeAdd e₁ e₂).trans ?_
 have hδ:=delta_pos (by linarith:(1:ℝ)≤ s0) y
 have hG₀:=G_pos lo s0
 have hGG:G lo s0≤G lo s:=G_anti lo hss0
 have hpE0:E (y^(1/s0))≤E (y^(1/b)):=
   E_le_E arith hB₀
 have hsb2:s^2*E (y^(1/s0))≤b^2*E (y^(1/b)):=by
   have:s^2≤b^2:=by gcongr
   exact mulLeMul this hpE0 (E_pos _).le (sqNN b)
 have i1:C2*G lo s*(s^2*E (y^(1/s0)))≤
     C2*G lo s*(b^2*E (y^(1/b))):=
   mulMonoL hsb2 (mulNN hC2 hGs.le)
 have i2:C1*(b^2*E (y^(1/b)))*G lo s0≤
     C1*(b^2*E (y^(1/b)))*G lo s:=
   mulMonoL hGG (mulNN hC1 (mulNN (sqNN b) hpE.le))
 have hinner:G lo s-G lo s0+
     C2*s^2*G lo s*E (y^(1/s0))+
     G lo s0*(1+C1*b^2*E (y^(1/b)))≤
     G lo s*(1+(C1+C2)*b^2*E (y^(1/b))):=by
   nlinarith
 have hk:0≤delta s0 y/ln y^2:=divNN hδ.le hL2.le
 calc delta s0 y/ln y^2*(G lo s-G lo s0+
       C2*s^2*G lo s*E (y^(1/s0)))+
     delta s0 y*G lo s0/ln y^2*(1+C1*b^2*E (y^(1/b)))
     =delta s0 y/ln y^2*(G lo s-G lo s0+
       C2*s^2*G lo s*E (y^(1/s0))+
       G lo s0*(1+C1*b^2*E (y^(1/b)))):=ringR
   _≤delta s0 y/ln y^2*
       (G lo s*(1+(C1+C2)*b^2*E (y^(1/b)))):=
       mulMonoL hinner hk
   _=_:=ringR
lemma zz1s {y s x:ℝ} (hy:1<y) (hs:0<s) (hx:0≤x):
   x<y^(1/max s 3)↔x<y^(1/s)∧x^3<y:=by
 have h3:x<y^(1/(3:ℝ))↔x^3<y:=by
   rw [oneDiv,lt_rpow_inv_iff_of_pos hx arith numR]
   norm_cast
 rcases leTotal s 3 with hs3 | hs3
 · rw [maxEqR hs3,h3]
   have:=zz07 hy.le hs hs3
   constructor
   · intro h;exact ⟨ltLtLe (h3.2 h) this,h⟩
   · exact fun h=> h.2
 · rw [maxEqL hs3]
   have:=zz07 hy.le numR hs3
   exact ⟨fun h=> ⟨h,h3.1 (ltLtLe h this)⟩,fun h=> h.1⟩
lemma cor3:∃ C,0≤C∧∀ (lo:Bool) (y s b:ℝ),1<y→sMin lo≤ s→
   exp 32≤b→2≤y^(1/b)→b^2*ln b^20≤ln y^2/160→
   ∑ p∈(sievePrimes lo y (y^(1/s))).filter (fun p:ℕ=> y^(1/b)≤p),
       delta (ln y/ln p-1) (y/p)*G (!lo) (ln y/ln p-1)/
         (p*ln (y/p)^2)≤
     delta (max s (exp 32)) y*G lo s/ln y^2*
       (1+C*b^2*E (y^(1/b))):=by
 obtain ⟨C,hC0,hC⟩:=cor3_primes
 refine ⟨C,hC0,fun lo y s b hy hs hb32 hB hb=> ?_⟩
 cases lo
 ·
   have hs1:(1:ℝ)≤ s:=hs
   have hset:(sievePrimes false y (y^(1/s))).filter (fun p:ℕ=> y^(1/b)≤p)=
       (primes (y^(1/max s 3))).filter (fun p:ℕ=> y^(1/b)≤p):=by
     ext p
     simp only [memFilter,zz0l,mem_primes,falseEqTrue,false_or]
     rw [zz1s hy arith (castNn p)]
     tauto
   have hG:G false (max s 3)=G false s:=by
     rcases leTotal s 3 with h | h
     · rw [maxEqR h,zz19 leRfl,zz19 h]
     · rw [maxEqL h]
   have hmax:max (max s 3) (exp 32)=max s (exp 32):=by
     have:(3:ℝ)≤exp 32:=by linarith [zz0z (le_refl (exp 32))]
     rw [max_assoc,maxEqR this]
   rw [hset,← hG,← hmax]
   exact hC false y (max s 3) b hy (leMaxR _ _) hb32 hB hb
 · rw [zz0s]
   exact hC true y s b hy hs hb32 hB hb
lemma cor3_xi:∃ C y0:ℝ,0≤C∧∀ (lo:Bool) (y s:ℝ),y0≤y→sMin lo≤ s→
   ∑ p∈(sievePrimes lo y (y^(1/s))).filter (fun p:ℕ=> y^(1/xi y)≤p),
       delta (ln y/ln p-1) (y/p)*G (!lo) (ln y/ln p-1)/
         (p*ln (y/p)^2)≤
     delta (max s (exp 32)) y*G lo s/ln y^2*
       (1+C*xi y^2*E (y^(1/xi y))):=by
 obtain ⟨C,hC0,hC⟩:=cor3
 obtain ⟨y0,hy₀⟩:=zz4t
 refine ⟨C,y0,hC0,fun lo y s hy hs=> ?_⟩
 obtain ⟨h1,h2,h3,h4⟩:=hy₀ y hy
 exact hC lo y s (xi y) h1 hs h2 h4 h3
end Sieve
end
section
open Finset Real
namespace Sieve
def LeProdPrimesLT (r:ℕ) (y z:ℝ):Prop:=
 ∀ T⊆primes z,#T=r→y≤∏ p∈T,(p:ℝ)
variable {lo:Bool} {r:ℕ} {y z:ℝ} {p d:ℕ}
lemma LeProdPrimesLT.div (h:LeProdPrimesLT (r+1) y z) (hp:p∈primes z):
   LeProdPrimesLT r (y/p) p:=by
 intro T hT hcard
 have hpT:p∉T:=fun h↦zz2i (hT h)
 have hpos:(0:ℝ)<p:=mod_cast (zz00 hp).pos
 have:=h (insert p T) (insert_subset hp (hT.trans (zz0p hp)))
   (by rw [card_insert_of_notMem hpT,hcard])
 rw [prod_insert hpT] at this
 rwa [div_le_iff₀' hpos]
lemma zz38 (T:Fs ℕ) (hT:∀ n∈T,2≤n):
   (#T+1).factorial≤∏ n∈T,n:=by
 induction T using Finset.induction_on_max with
 | empty=> simp
 | insert a T hlt ih=>
   have haT:a∉T:=fun h↦lt_irrefl a (hlt a h)
   rw [card_insert_of_notMem haT,prod_insert haT,Nat.factorial_succ]
   have hsub:T⊆Ico 2 a:=fun n hn↦memIco.2 ⟨hT n (mem_insert_of_mem hn),hlt n hn⟩
   have hcard:#T+2≤a:=by
     have:=card_le_card hsub
     have h2:=hT a (mem_insert_self a T)
     simp only [Nat.card_Ico] at this
     omega
   exact Nat.mul_le_mul natAr (ih fun n hn↦hT n (mem_insert_of_mem hn))
lemma zz47 (h:y≤(r+1).factorial):LeProdPrimesLT r y z:=by
 intro T hT hcard
 refine h.trans ?_
 rw [← hcard]
 have h:=(Nat.cast_le (α:=ℝ)).2 (zz38 T fun n hn↦
   (zz00 (hT hn)).two_le)
 push_cast at h
 exact h
lemma zz7s {a b:ℕ}
   (h:∀ p∈sievePrimes lo y z,fail (!lo) a (y/p) p=fail (!lo) b (y/p) p):
   fail lo (a+1) y z=fail lo (b+1) y z:=by
 cases lo <;> simp only [Bool.not_false,Bool.not_true] at h
 · rw [zz0m,zz0m]
   congr 1
   exact sumCongr rfl fun p hp↦by rw [h p hp]
 · rw [zz0w,zz0w]
   exact sumCongr rfl fun p hp↦by rw [h p (by simpa using hp)]
lemma fail_add_eq (hr:2≤r) (h:LeProdPrimesLT r y z) (j:ℕ):
   fail lo (r+j) y z=fail lo r y z:=by
 induction r,hr using Nat.le_induction generalizing lo y z with
 | base=>
   rw [show 2+j=(1+j)+1 by omega]
   refine zz7s fun p hp↦?_
   have hpz:=zz01 hp
   have hpos:(0:ℝ)<p:=mod_cast (zz00 hpz).pos
   have h1:∀ q∈primes p,y/p≤q:=fun q hq↦by
     have:=(h.div hpz) {q} (singleton_subset_iff.2 hq) (card_singleton (α:=ℕ) q)
     simpa using this
   rw [Nat.add_comm 1 j]
   cases lo
   ·
     rw [zz0l] at hp
     have hp3:(p:ℝ)^3<y:=hp.2.resolve_left (by simp)
     simp only [Bool.not_false,zz0w]
     refine sumCongr rfl fun q hq↦absurd (h1 q hq) ?_
     have hqp:=zz09 hq
     have hq0:(0:ℝ)≤q:=q.cast_nonneg
     have hp1:(1:ℝ)≤p:=mod_cast (zz00 hpz).one_lt.le
     rw [not_le,lt_div_iff₀' hpos]
     have h2:(p:ℝ)*q<p*p:=mulLtMulPosL hqp hpos
     have h3:(p:ℝ)^2≤p^3:=pow_le_pow_right₀ hp1 numR
     nlinarith
   ·
     simp only [Bool.not_true,zz0m]
     congr 1
     refine sumCongr rfl fun q hq↦absurd (h1 q (zz01 hq)) ?_
     rw [zz0l] at hq
     have hq3:(q:ℝ)^3<y/p:=hq.2.resolve_left (by simp)
     have hq1:(1:ℝ)≤q:=by
       exact_mod_cast (zz00 hq.1).one_lt.le
     rw [not_le]
     have h2:(q:ℝ)≤q^3:=le_self_pow₀ hq1 numR
     linarith
 | succ r hr ih=>
   rw [show r+1+j=(r+j)+1 by omega]
   exact zz7s fun p hp↦ih (h.div (zz01 hp))
lemma zz5y (hr:2≤r) (h:y≤(r+1).factorial) (j:ℕ):
   fail lo (r+j) y z=fail lo r y z:=
 fail_add_eq hr (zz47 h) j
lemma zzbk (hd:d∈weights lo y z)
   (hω:(if lo then 2 else 1)≤#d.primeFactors):(d:ℝ)<y:=by
 induction z using zz3p generalizing lo y d with
 | h z ih=>
   rcases mem_weights.1 hd with rfl | ⟨p,hp,e,he,rfl⟩
   · cases lo <;> simp at hω
   have hpz:=zz01 hp
   have hpp:=zz00 hpz
   have hpos:(0:ℝ)<p:=mod_cast hpp.pos
   rw [zz2b hpp he] at hω
   have key:(if (!lo) then 2 else 1)≤#e.primeFactors→((p*e:ℕ):ℝ)<y:=by
     intro h
     have:=ih p hpz he h
     push_cast
     rwa [lt_div_iff₀' hpos] at this
   cases lo
   · rw [zz0l] at hp
     have hp3:(p:ℝ)^3<y:=hp.2.resolve_left (by simp)
     by_cases h2:2≤#e.primeFactors
     · exact key (by simpa using h2)
     have he':e≤p^#e.primeFactors:=by
       conv_lhs=> rw [← Nat.prod_primeFactors_of_squarefree (zz08 he)]
       exact prod_le_pow_card _ _ _ fun q hq↦
         (Nat.cast_lt.1 (zz09 (zz06 he hq))).le
     have hpe:p*e≤p^3:=by
       calc p*e≤p*p^#e.primeFactors:=Nat.mul_le_mul_left p he'
         _=p^(#e.primeFactors+1):=ringR
         _≤p^3:=Nat.pow_le_pow_right hpp.pos natAr
     exact ltLeLt (by exact_mod_cast hpe) hp3
   · exact key (by simp at hω ⊢;omega)
lemma zz2o (n:ℕ):
   (n:ℝ)*(ln n-1)≤ln n.factorial:=by
 rcases n.eq_zero_or_pos with rfl | hn
 · simp
 have hn':(0:ℝ)<n:=mod_cast hn
 have h:=pow_div_factorial_le_exp _ hn'.le n
 have hf:(0:ℝ)<n.factorial:=mod_cast n.factorial_pos
 rw [divLe hf] at h
 have:=logMono posR h
 rw [log_pow,logMul (expPos _).ne' hf.ne',log_exp] at this
 linarith
lemma zz4j {x:ℝ} (hx:0≤x):ln x≤2*√x:=by
 have:=log_le_rpow_div hx (by norm_num:(0:ℝ)<1/2)
 rw [← sqrt_eq_rpow] at this
 linarith
lemma zz8w:∃ y0:ℝ,∀ y≥y0,∀ r:ℕ,
   2*ln y/ln (ln y)<r+2→2≤r∧y≤(r+1).factorial:=by
 refine ⟨exp (exp 49),fun y hy r hr↦?_⟩
 have hy0:0<y:=(expPos _).trans_le hy
 set L:=ln y with hL
 set ℓ:=ln L with hℓ
 have hL49:exp 49≤L:=by rw [hL,le_log_iff_exp_le hy0];exact hy
 have hL0:0<L:=(expPos _).trans_le hL49
 have hℓ49:49≤ℓ:=by rw [hℓ,le_log_iff_exp_le hL0];exact hL49
 have hℓ0:0<ℓ:=arith
 have hsqrtL:64≤L:=by
   have:=quadratic_le_exp_of_nonneg (by norm_num:(0:ℝ)≤49)
   linarith
 have hℓL:4*ℓ≤L:=by
   have h1:=zz4j hL0.le
   have h2:8≤√L:=by
     rw [show (8:ℝ)=√64 by rw [show (64:ℝ)=8^2 by norm_num,sqrt_sq numR]]
     exact sqrt_le_sqrt hsqrtL
   have h3:√L*√L=L:=mul_self_sqrt hL0.le
   nlinarith
 have hratio:4≤L/ℓ:=by rw [leDiv hℓ0];linarith
 have h2Lℓ:2*L/ℓ=2*(L/ℓ):=ringR
 refine ⟨by exact_mod_cast (by linarith:(2:ℝ)≤r),?_⟩
 have hlogℓ:3*ln ℓ+3≤ℓ:=by
   have h1:=zz4j hℓ0.le
   have h2:7≤√ℓ:=by
     rw [show (7:ℝ)=√49 by rw [show (49:ℝ)=7^2 by norm_num,sqrt_sq numR]]
     exact sqrt_le_sqrt hℓ49
   have h3:√ℓ*√ℓ=ℓ:=mul_self_sqrt hℓ0.le
   nlinarith
 set m:=3*L/(2*ℓ) with hm
 have hm0:0< m:=posR
 set n:ℕ:=r+1 with hn
 have hn_cast:(n:ℝ)=r+1:=by rw [hn];push_cast;ring
 have hmn:m≤n:=by
   rw [hn_cast,hm]
   have:3*L/(2*ℓ)=3/2*(L/ℓ):=by field_simp
   rw [this]
   linarith
 have hlogm:ℓ-ln ℓ≤ln m:=by
   rw [hm,log_div posR posR,logMul numR hL0.ne',
     logMul numR hℓ0.ne',← hℓ]
   have:ln 2≤ln 3:=logMono numR numR
   linarith
 have hkey:L≤ m*(ln m-1):=by
   have h1:2*ℓ/3≤ln m-1:=arith
   calc L=m*(2*ℓ/3):=by rw [hm];field_simp
     _≤ m*(ln m-1):=by gcongr
 have hmono:m*(ln m-1)≤n*(ln n-1):=by
   have h1:ln m≤ln n:=logMono hm0 hmn
   have h2:0≤ln m-1:=by
     by_contra h
     have:m*(ln m-1)<0:=mul_neg_of_pos_of_neg hm0 (not_le.1 h)
     linarith
   nlinarith
 have hfact:=zz2o n
 have:L≤ln n.factorial:=arith
 rw [hL,← exp_le_exp,expLog hy0,expLog (by exact_mod_cast n.factorial_pos)] at this
 exact this
lemma zz96:∃ y0:ℝ,∀ y≥y0,∀ (lo:Bool) (r:ℕ) (z:ℝ),
   2*ln y/ln (ln y)<r+2→∀ j,fail lo (r+j) y z=fail lo r y z:=by
 obtain ⟨y0,hy₀⟩:=zz8w
 refine ⟨y0,fun y hy lo r z hr j↦?_⟩
 obtain ⟨h2,hf⟩:=hy₀ y hy r hr
 exact zz5y h2 hf j
end Sieve
end
section
open Finset Real
namespace Sieve
lemma zz46 {a b:ℝ} (ha:0≤a) (hb:0≤b) (n:ℕ):
   a^(n+1)+(n+1)*a^n*b≤(a+b)^(n+1):=by
 induction n with
 | zero=> simp
 | succ n ih=>
   have h1:0≤a^n:=pow_nonneg ha n
   have h2:0≤(n+1:ℝ)*a^n*b*b:=posR
   calc a^(n+1+1)+((n+1:ℕ)+1:ℝ)*a^(n+1)*b
       ≤(a+b)*(a^(n+1)+(n+1)*a^n*b):=by
         push_cast
         rw [pow_succ a (n+1),pow_succ a n]
         nlinarith [mulNN h1 hb]
     _≤(a+b)*(a+b)^(n+1):=by gcongr
     _=(a+b)^(n+1+1):=ringR
lemma zz7c (s:Fs ℕ) {w:ℕ→ℝ} (hw:∀ p∈s,0≤w p) (n:ℕ):
   ∑ p∈s,(∑ q∈s.filter (·<p),w q)^n*w p≤(∑ q∈s,w q)^(n+1)/(n+1):=by
 induction s using Finset.induction_on_max with
 | empty=> simp
 | insert a s hlt ih=>
   have has:a∉s:=fun h↦lt_irrefl a (hlt a h)
   have hw':∀ p∈s,0≤w p:=fun p hp↦hw p (mem_insert_of_mem hp)
   have hwa:0≤w a:=hw a (mem_insert_self a s)
   have hfa:(insert a s).filter (·<a)=s:=by
     ext q
     simp only [memFilter,mem_insert]
     constructor
     · rintro ⟨rfl | hq,hqa⟩
       · exact absurd hqa (lt_irrefl _)
       · exact hq
     · intro hq
       exact ⟨Or.inr hq,hlt q hq⟩
   have hfp:∀ p∈s,(insert a s).filter (·<p)=s.filter (·<p):=by
     intro p hp
     rw [filter_insert,zz5h (not_lt.2 (hlt p hp).le)]
   have hsum:∑ p∈s,(∑ q∈(insert a s).filter (·<p),w q)^n*w p=
       ∑ p∈s,(∑ q∈s.filter (·<p),w q)^n*w p:=
     sumCongr rfl fun p hp↦by rw [hfp p hp]
   rw [sum_insert has,sum_insert has,hfa,hsum]
   have hS:0≤∑ q∈s,w q:=sumNn hw'
   have:=zz46 hS hwa n
   have hn:(0:ℝ)<n+1:=posR
   calc (∑ q∈s,w q)^n*w a+∑ p∈s,(∑ q∈s.filter (·<p),w q)^n*w p
       ≤(∑ q∈s,w q)^n*w a+(∑ q∈s,w q)^(n+1)/(n+1):=by
         gcongr
         exact ih hw'
     _≤(w a+∑ q∈s,w q)^(n+1)/(n+1):=by
         rw [add_comm (w a),leDiv hn,add_mul,div_mul_cancel₀ _ hn.ne']
         nlinarith
lemma zz8z (n:ℕ) (z:ℝ):
   ∑ p∈primes z,SLT p^n/p≤SLT z^(n+1)/(n+1):=by
 have h:=zz7c (primes z) (w:=fun p↦(p:ℝ)⁻¹)
   (fun p _↦by positivity) n
 refine le_of_eq_of_le (sumCongr rfl fun p hp↦?_) h
 rw [zz6v hp,SLT,divEqMulInv]
lemma zz2m (n:ℕ) (z:ℝ):
   ∑ p∈primes z,SLT p^n/n.factorial/p≤
     SLT z^(n+1)/(n+1).factorial:=by
 have h:=zz8z n z
 have hf:(0:ℝ)<n.factorial:=mod_cast n.factorial_pos
 calc ∑ p∈primes z,SLT p^n/n.factorial/p
     =(∑ p∈primes z,SLT p^n/p)/n.factorial:=by
       rw [sum_div]
       exact sumCongr rfl fun p _↦by ring
   _≤SLT z^(n+1)/(n+1)/n.factorial:=by gcongr
   _=SLT z^(n+1)/(n+1).factorial:=by
       rw [Nat.factorial_succ]
       push_cast
       rw [div_div,mulComm]
lemma SLT_nn (z:ℝ):0≤SLT z:=sumNn fun p _↦by positivity
lemma R_le_one (z:ℝ):R z≤1:=
 prod_le_one₀ (fun p hp↦subNn.2 <| inv_le_one_of_one_le₀ <| by
   exact_mod_cast (mem_primes.1 hp).1.one_lt.le) fun p _↦zz51 p
lemma zzb1 (lo:Bool) (r:ℕ) (y z:ℝ):
   fail lo r y z≤∑ l∈range r,
     if y<z^(l+3) then SLT z^(l+1)/(l+1).factorial else 0:=by
 induction r generalizing lo y z with
 | zero=> simp
 | succ r ih=>
   have hA:∑ p∈sievePrimes lo y z,fail (!lo) r (y/p) p/p≤
       ∑ l∈range r,if y<z^(l+1+3) then
         SLT z^(l+1+1)/(l+1+1).factorial else 0:=by
     calc ∑ p∈sievePrimes lo y z,fail (!lo) r (y/p) p/p
         ≤∑ p∈primes z,fail (!lo) r (y/p) p/p:=
           sumLeSumSubNn zz01 fun p _ _↦
             divNN (fail_nn _ _ _ _) p.cast_nonneg
       _≤∑ p∈primes z,(∑ l∈range r,if y/p<(p:ℝ)^(l+3) then
             SLT p^(l+1)/(l+1).factorial else 0)/p:=by
           gcongr with p
           exact ih _ _ _
       _=∑ l∈range r,∑ p∈primes z,(if y/p<(p:ℝ)^(l+3) then
             SLT p^(l+1)/(l+1).factorial else 0)/p:=by
           simp_rw [sum_div]
           exact sum_comm
       _≤_:=by
           refine sumLeSum fun l _↦?_
           split_ifs with hyz
           · calc ∑ p∈primes z,(if y/p<(p:ℝ)^(l+3) then
                   SLT p^(l+1)/(l+1).factorial else 0)/p
                 ≤∑ p∈primes z,SLT p^(l+1)/(l+1).factorial/p:=by
                   gcongr with p
                   split_ifs
                   · exact leRfl
                   · have:=SLT_nn p
                     positivity
               _≤_:=zz2m (l+1) z
           · refine (sum_eq_zero fun p hp↦?_).le
             rw [zz5h,zero_div]
             intro h
             have hpos:(0:ℝ)<p:=mod_cast (zz00 hp).pos
             rw [div_lt_iff₀ hpos,← pow_succ] at h
             exact hyz (h.trans (pow_lt_pow_left₀ (zz09 hp) hpos.le
               natAr))
   have hE:∑ p∈(primes z).filter (fun p:ℕ↦¬ (p:ℝ)^3<y),R p/p≤
       if y<z^(0+3) then SLT z^(0+1)/(0+1).factorial else 0:=by
     split_ifs with hyz
     · simp only [zero_add,pow_one,Nat.factorial_one,castOne,div_one,SLT]
       calc ∑ p∈(primes z).filter (fun p:ℕ↦¬ (p:ℝ)^3<y),R p/p
           ≤∑ p∈(primes z).filter (fun p:ℕ↦¬ (p:ℝ)^3<y),(p:ℝ)⁻¹:=by
             gcongr with p
             rw [divEqMulInv]
             exact mul_le_of_le_one_left posR (R_le_one p)
         _≤∑ p∈primes z,(p:ℝ)⁻¹:=
             sumLeSumSubNn (filter_subset _ _) fun p _ _↦by positivity
     · refine (sum_eq_zero fun p hp↦?_).le
       rw [memFilter] at hp
       exact absurd ((not_lt.1 hp.2).trans_lt (pow_lt_pow_left₀ (zz09 hp.1)
         p.cast_nonneg numR)) hyz
   rw [sum_range_succ']
   cases lo
   · rw [zz0m]
     exact addLeAdd hA hE
   · rw [zz0w,← zz0s,← addZero (∑ p∈_,_/_)]
     refine addLeAdd hA ?_
     have:=SLT_nn z
     split_ifs <;> positivity
lemma zz4m (lo:Bool) (r:ℕ) (y z:ℝ):
   fail lo r y z≤∑ l∈Icc 1 r with y<z^(l+2),SLT z^l/l.factorial:=by
 refine (zzb1 lo r y z).trans_eq ?_
 rw [sum_filter]
 refine sum_nbij' (·+1) (·-1) ?_ ?_ ?_ ?_ ?_
 · intro l hl
   simp only [memRange,memIcc] at hl ⊢
   omega
 · intro l hl
   simp only [memRange,memIcc] at hl ⊢
   omega
 · intro l _
   simp
 · intro l hl
   simp only [memIcc] at hl
   omega
 · intro l _
   simp only [show l+3=l+1+2 by ring]
lemma zz5r {X:ℝ} (hX:0≤X) (k:ℕ):
   X^k/k.factorial≤(exp 1*X/k)^k:=by
 rcases k.eq_zero_or_pos with rfl | hk
 · simp
 have hk':(0:ℝ)<k:=mod_cast hk
 have hf:(0:ℝ)<k.factorial:=mod_cast k.factorial_pos
 have h:=pow_div_factorial_le_exp _ hk'.le k
 rw [divLe hf] at h
 rw [div_pow,mul_pow,← exp_nat_mul,mulOne,div_le_div_iff₀ hf posR]
 calc X^k*k^k≤X^k*(exp k*k.factorial):=by gcongr
   _=exp k*X^k*k.factorial:=ringR
lemma zz5o {X u:ℝ} (hX:0≤X) (hu:0<u) (h:2*exp 1*X≤u)
   (s:Fs ℕ) (hs:∀ l∈s,u<l):
   ∑ l∈s,X^l/l.factorial≤2*(exp 1*X/u)^u:=by
 set k:=⌊u⌋₊+1 with hk
 have huk:u<k:=by rw [hk];push_cast;exact Nat.lt_floor_add_one u
 have hks:∀ l∈s,k≤l:=fun l hl↦by
   rw [hk,Nat.add_one_le_iff,Nat.floor_lt hu.le]
   exact hs l hl
 have he:1≤exp 1:=one_le_exp zero_le_one
 have h2X:2*X≤k+1:=narith
 have hf:(0:ℝ)<k.factorial:=mod_cast k.factorial_pos
 have hterm:∀ j:ℕ,X^(k+j)/(k+j).factorial≤
     X^k/k.factorial*(1/2)^j:=by
   intro j
   have h1:((k.factorial*(k+1)^j:ℕ):ℝ)≤(k+j).factorial:=by
     exact_mod_cast Nat.factorial_mul_pow_le_factorial
   push_cast at h1
   have hpos:(0:ℝ)<k.factorial*(k+1)^j:=posR
   calc X^(k+j)/(k+j).factorial≤X^(k+j)/(k.factorial*(k+1)^j):=by
         gcongr
     _=X^k/k.factorial*(X/(k+1))^j:=by
         rw [pow_add,div_pow]
         field_simp
     _≤X^k/k.factorial*(1/2)^j:=by
         refine mulMonoL (pow_le_pow_left₀ posR ?_ j)
           posR
         rw [divLe posR]
         linarith
 set N:=s.sup id+1
 have hsub:s⊆Ico k N:=fun l hl↦
   memIco.2 ⟨hks l hl,Nat.lt_succ_of_le (le_sup (f:=id) hl)⟩
 calc ∑ l∈s,X^l/l.factorial
     ≤∑ l∈s,X^k/k.factorial*(1/2)^(l-k):=by
       refine sumLeSum fun l hl↦?_
       have:=hterm (l-k)
       rwa [Nat.add_sub_cancel' (hks l hl)] at this
   _≤∑ l∈Ico k N,X^k/k.factorial*(1/2)^(l-k):=
       sumLeSumSubNn hsub fun _ _ _↦by positivity
   _=X^k/k.factorial*∑ j∈range (N-k),(1/2:ℝ)^j:=by
       rw [← mul_sum,sum_Ico_eq_sum_range]
       simp
   _≤X^k/k.factorial*2:=by
       gcongr
       exact sum_geometric_two_le _
   _≤(exp 1*X/k)^k*2:=by gcongr;exact zz5r hX k
   _≤(exp 1*X/u)^(k:ℝ)*2:=by
       rw [rpNat]
       gcongr
   _≤(exp 1*X/u)^u*2:=by
       refine mulMonoR ?_ numR
       refine rpow_le_rpow_of_exponent_ge' posR ?_ hu.le huk.le
       rw [div_le_one hu]
       nlinarith [expPos 1]
   _=2*(exp 1*X/u)^u:=mulComm _ _
lemma zz8a {X u:ℝ} (hX:0<X) (hu:0<u):
   (exp 1*X/u)^u=exp (-(u*ln u)+u*ln X+u):=by
 rw [rpDefPos posR,log_div posR hu.ne',
   logMul (expPos 1).ne' hX.ne',log_exp]
 ring_nf
lemma zzcw {lo:Bool} {r:ℕ} {y z X u:ℝ} (hz:1<z) (hu:0<u)
   (hyz:z^(u+2)≤y) (hX:SLT z≤X) (h:2*exp 1*X≤u):
   fail lo r y z≤2*(exp 1*X/u)^u:=by
 refine (zz4m lo r y z).trans ((sumLeSum fun l _↦?_).trans
   (zz5o ((SLT_nn z).trans hX) hu h _ fun l hl↦?_))
 · gcongr
   exact SLT_nn z
 · have hl:=(memFilter.1 hl).2
   rw [← rpNat] at hl
   have:=(rpow_lt_rpow_left_iff hz).1 (hyz.trans_lt hl)
   push_cast at this
   linarith
lemma zz9x {lo:Bool} {r:ℕ} {y s X:ℝ} (hy:1<y) (hs:2<s)
   (hX:SLT (y^s⁻¹)≤X) (h:2*exp 1*X≤ s-2):
   fail lo r y (y^s⁻¹)≤2*(exp 1*X/(s-2))^(s-2):=by
 have hs0:0<s:=arith
 refine zzcw (one_lt_rpow hy (inv_pos.2 hs0)) arith ?_ hX h
 rw [sub_add_cancel,← rpMul arith,inv_mul_cancel₀ hs0.ne',rpOne]
lemma zzcn:∃ C:ℝ,∀ z≥2,SLT z≤ln (ln z)+C:=by
 obtain ⟨c5,C,hC⟩:=S_asymp
 refine ⟨c5+|C|,fun z hz↦?_⟩
 have h1:=(S_sub_SLT (by linarith:(0:ℝ)<z)).1
 have h2:=(abs_le.1 (hC z hz)).2
 have h3:C*E z≤|C|:=by
   calc C*E z≤|C| *E z:=by gcongr;exact E_nn z;exact le_abs_self C
     _≤|C| *1:=by gcongr;exact E_le_one z
     _=|C|:=mulOne _
 linarith
end Sieve
end
section
open Real Set Filter Topology MeasureTheory Finset
namespace Sieve.MainBound
lemma zzcp {a b:ℝ} (hab:a≤b):
   ∑ p∈(primes b).filter (fun p:ℕ=> a≤p),R p/p=R a-R b:=by
 have h:=sum_filter_add_sum_filter_not (primes b) (fun p:ℕ=> a≤(p:ℝ))
   (fun p=> R p/p)
 have hs:(primes b).filter (fun p:ℕ=> ¬ a≤(p:ℝ))=primes a:=by
   ext p
   simp only [memFilter,mem_primes,not_le]
   constructor
   · rintro ⟨⟨hp,-⟩,h⟩;exact ⟨hp,h⟩
   · rintro ⟨hp,h⟩;exact ⟨⟨hp,h.trans_le hab⟩,h⟩
 rw [hs] at h
 have ha:=R_eq a
 have hb:=R_eq b
 linarith
def src (lo:Bool) (y z:ℝ):ℝ:=
 if lo then 0 else ∑ p∈(primes z).filter (fun p:ℕ↦¬ (p:ℝ)^3<y),R p/p
lemma src_nn (lo:Bool) (y z:ℝ):0≤ src lo y z:=by
 unfold src
 split_ifs
 · exact leRfl
 · exact sumNn fun p _↦divNN (R_nn _) p.cast_nonneg
lemma zza9 (lo:Bool) (r:ℕ) (y z:ℝ):
   fail lo (r+1) y z=
     ∑ p∈sievePrimes lo y z,fail (!lo) r (y/p) p/p+src lo y z:=by
 cases lo
 · rw [zz0m,src];rfl
 · rw [zz0w,src,zz0s];simp
lemma zz7q {y x:ℝ} (hy:0≤y) (hx:0≤x):
   ¬ x^3<y↔y^(1/3:ℝ)≤x:=by
 rw [not_lt,oneDiv,rpow_inv_le_iff_of_pos hy hx numR]
 norm_cast
lemma src_le {cR CR:ℝ} (hR:∀ z≥2,|R z*ln z-cR|≤CR*E z) {lo:Bool}
   {y s w:ℝ} (hy:1<y) (hs:1≤ s) (hw:2≤w) (hwz:w≤y^(1/s))
   (hw3:w≤y^(1/3:ℝ)):
   src lo y (y^(1/s))≤
     (if lo then 0 else cR*max (3-s) 0/ln y)+6*CR*E w/ln y:=by
 have hL:0<ln y:=logPos hy
 have hy0:0<y:=arith
 have hCR:0≤CR:=by
   have h:=(abs_nonneg _).trans (hR 2 leRfl)
   exact nnMulNnL h (E_pos 2)
 have hE:0≤6*CR*E w/ln y:=by have:=E_pos w;positivity
 cases lo
 · simp only [src,falseEqTrue,ite_false]
   have hset:(primes (y^(1/s))).filter (fun p:ℕ↦¬ (p:ℝ)^3<y)=
       (primes (y^(1/s))).filter (fun p:ℕ↦y^(1/3:ℝ)≤p):=
     filter_congr fun p _↦zz7q hy0.le p.cast_nonneg
   rw [hset]
   rcases leTotal 3 s with h3 | h3
   ·
     have:(primes (y^(1/s))).filter (fun p:ℕ↦y^(1/3:ℝ)≤p)=∅:=by
       refine eq_empty_of_forall_notMem fun p hp↦?_
       rw [memFilter,mem_primes] at hp
       have:=zz07 hy.le numR h3
       linarith [hp.1.2]
     rw [this,sum_empty,maxEqR arith]
     simpa using hE
   · rw [zzcp (zz07 hy.le arith h3),
       maxEqL arith]
     have h1:=(abs_le.1 (hR _ (hw.trans hw3))).2
     have h2:=(abs_le.1 (hR _ (hw.trans hwz))).1
     rw [zz0g hy0] at h1 h2
     have e1:E (y^(1/3:ℝ))≤E w:=E_le_E arith hw3
     have e2:E (y^(1/s))≤E w:=E_le_E arith hwz
     have hR1:R (y^(1/3:ℝ))≤3*(cR+CR*E w)/ln y:=by
       rw [leDiv hL]
       nlinarith
     have hR2:s*(cR-CR*E w)/ln y≤R (y^(1/s)):=by
       rw [divLe hL]
       have:R (y^(1/s))*(ln y/s)*s=R (y^(1/s))*ln y:=by
         field_simp
       have h2':cR-CR*E w≤R (y^(1/s))*(ln y/s):=narith
       nlinarith [mulMonoL h2' (by linarith:(0:ℝ)≤ s)]
     have:3*(cR+CR*E w)/ln y-s*(cR-CR*E w)/ln y≤
         cR*(3-s)/ln y+6*CR*E w/ln y:=by
       rw [← sub_div,← add_div]
       apply divMonoR _ hL.le
       have:=E_pos w
       nlinarith [mulNN (mulNN hCR this.le) (by linarith:(0:ℝ)≤3-s)]
     linarith
 · simp only [src,ite_true]
   simpa using hE
lemma zz0u {s:ℝ} (hs:1≤ s) (y:ℝ):1≤delta s y:=by
 rw [delta]
 exact one_le_rpow (by linarith [lsx_nn (ln y) hs]) arith
lemma zzbt {s s':ℝ} (hs:1≤ s) (hss':s≤ s') (y:ℝ):
   delta s y≤delta s' y:=by
 have hl:=logNN hs
 have hll:ln s≤ln s':=logMono arith hss'
 have hx0:=lsx_nn (ln y) hs
 have hx:s^2*ln s^21/ln y^2≤ s'^2*ln s'^21/ln y^2:=by gcongr
 rw [delta,delta]
 calc (1+s^2*ln s^21/ln y^2)^(5*s)
     ≤(1+s'^2*ln s'^21/ln y^2)^(5*s):=
       rpLeRp arith arith arith
   _≤_:=rpowExpLe arith arith
lemma delta_max_le {s a:ℝ} (hs:1≤ s) (ha:1≤a) (y:ℝ):
   delta (max s a) y≤delta a y*delta s y:=by
 rcases leTotal s a with h | h
 · rw [maxEqR h]
   exact le_mul_of_one_le_right (by linarith [zz0u ha y]) (zz0u hs y)
 · rw [maxEqL h]
   exact le_mul_of_one_le_left (by linarith [zz0u hs y]) (zz0u ha y)
lemma zzc6 {y:ℝ} {p:ℕ} (hp:1<p) (hpy:(p:ℝ)<y):
   (y/p)^(1/(ln y/ln p-1))=p:=by
 have hp0:(0:ℝ)<p:=posR
 have hy0:0<y:=hp0.trans hpy
 have hlp:0<ln (p:ℝ):=logPos (by exact_mod_cast hp)
 have ht:0<ln y/ln p-1:=by
   rw [sub_pos,one_lt_div hlp];exact log_lt_log hp0 hpy
 rw [rpDefPos (div_pos hy0 hp0),zz1y hy0 hp,mul_one_div,
   mul_div_cancel_right₀ _ ht.ne',expLog hp0]
lemma zz91 {y s:ℝ} {p:ℕ} (hy:1<y) (hs:0<s) (hp:1<p)
   (hpz:(p:ℝ)<y^(1/s)):s<ln y/ln p:=by
 have hlp:0<ln (p:ℝ):=logPos (by exact_mod_cast hp)
 have h:=log_lt_log posR hpz
 rw [zz0g arith] at h
 rw [lt_div_iff₀ hlp];rw [lt_div_iff₀ hs] at h;linarith
lemma zz5q {lo:Bool} {y s:ℝ} {p:ℕ} (hy:1<y) (hs:1≤ s)
   (hp:p∈sievePrimes lo y (y^(1/s))):(p:ℝ)<y:=by
 have h:=zz09 (zz01 hp)
 calc (p:ℝ)<y^(1/s):=h
   _≤y^(1/(1:ℝ)):=zz07 hy.le one_pos hs
   _=y:=by simp
lemma zzc5 {lo:Bool} {y s:ℝ} {p:ℕ} (hy:1<y) (hs:sMin lo≤ s)
   (hp:p∈sievePrimes lo y (y^(1/s))):sMin (!lo)≤ln y/ln p-1:=by
 have hpP:=zz00 (zz01 hp)
 have hlp:0<ln (p:ℝ):=logPos (by exact_mod_cast hpP.one_lt)
 cases lo
 ·
   have h3:=((zz0l.1 hp).2.resolve_left (by simp))
   have h:=log_lt_log (by have:=hpP.pos;positivity) h3
   rw [log_pow] at h
   have:3<ln y/ln p:=by rw [lt_div_iff₀ hlp];push_cast at h;linarith
   simp only [Bool.not_false,sMin]
   linarith
 · have hs2:(2:ℝ)≤ s:=hs
   have:=zz91 hy arith hpP.one_lt
     (zz09 (zz01 hp))
   simp only [Bool.not_true,sMin]
   linarith
lemma zz0h {x:ℝ} (hx:1≤x):1<ln (3*x):=by
 rw [lt_log_iff_exp_lt arith]
 have:=exp_one_lt_d9
 linarith
lemma zz1z {y:ℝ} (hy:1<y):
   ln (y^(1/xi y))=ln (ln (3*y))^(51/5:ℝ):=by
 have hL:0<ln y:=logPos hy
 have hℓ:0<ln (ln (3*y)):=logPos (zz0h hy.le)
 have hP:0<ln (ln (3*y))^(51/5:ℝ):=rpowPos hℓ _
 rw [zz0g arith,xi,div_div_cancel₀ hL.ne']
lemma inner_le_xi {y:ℝ} {p:ℕ} (hy:1<y) (hp:1<p) (hpy:(p:ℝ)<y)
   (hw:y^(1/xi y)≤p):ln y/ln p-1≤xi (y/p):=by
 have hp0:(0:ℝ)<p:=posR
 have hy0:0<y:=arith
 have hlp:0<ln (p:ℝ):=logPos (by exact_mod_cast hp)
 have hℓ:0<ln (ln (3*y)):=logPos (zz0h hy.le)
 have hyp1:1<y/p:=by rw [one_lt_div hp0];exact hpy
 have hℓ':0<ln (ln (3*(y/p))):=logPos (zz0h hyp1.le)
 have hℓℓ':ln (ln (3*(y/p)))≤ln (ln (3*y)):=by
   refine logMono (logPos arith) (logMono posR ?_)
   gcongr
   exact div_le_self hy0.le (by exact_mod_cast hp.le)
 have hP':0<ln (ln (3*(y/p)))^(51/5:ℝ):=rpowPos hℓ' _
 have hPP:ln (ln (3*(y/p)))^(51/5:ℝ)≤ln (ln (3*y))^(51/5:ℝ):=
   rpLeRp hℓ'.le hℓℓ' numR
 have hw':ln (ln (3*y))^(51/5:ℝ)≤ln p:=by
   rw [← zz1z hy]
   exact logMono (rpowPos hy0 _) hw
 have ht:0<ln y/ln p-1:=by
   rw [sub_pos,one_lt_div hlp];exact log_lt_log hp0 hpy
 rw [xi,zz1y hy0 hp,leDiv hP']
 calc (ln y/ln p-1)*ln (ln (3*(y/p)))^(51/5:ℝ)
     ≤(ln y/ln p-1)*ln p:=by
       gcongr;exact hPP.trans hw'
   _=ln p*(ln y/ln p-1):=mulComm _ _
lemma zz7e {lo:Bool} {y z w:ℝ} (hwz:w≤z):
   (sievePrimes lo y z).filter (fun p:ℕ↦¬ w≤p)=sievePrimes lo y w:=by
 ext p
 simp only [memFilter,zz0l,mem_primes,not_le]
 constructor
 · rintro ⟨⟨⟨hp,-⟩,h⟩,hw⟩;exact ⟨⟨hp,hw⟩,h⟩
 · rintro ⟨⟨hp,hw⟩,h⟩;exact ⟨⟨⟨hp,hw.trans_le hwz⟩,h⟩,hw⟩
lemma zz94 (lo:Bool) (r:ℕ) {y z w:ℝ} (hwz:w≤z):
   fail lo (r+1) y z≤fail lo (r+1) y w+
     ∑ p∈(sievePrimes lo y z).filter (fun p:ℕ↦w≤p),
       fail (!lo) r (y/p) p/p+src lo y z:=by
 rw [zza9,zza9 lo r y w,
   ← sum_filter_add_sum_filter_not (sievePrimes lo y z) (fun p:ℕ↦w≤(p:ℝ)),
   zz7e hwz]
 linarith [src_nn lo y w]
end Sieve.MainBound
end
section
open Real Set Filter Topology MeasureTheory Finset
namespace Sieve.MainBound
lemma zz0i {y:ℝ} (hy:1<y):0<ln (ln (3*y)):=
 logPos (zz0h hy.le)
lemma zz64 {y:ℝ} (hy:1<y):
   ln y+ln 3=exp (ln (ln (3*y))):=by
 rw [expLog (by linarith [zz0h hy.le]),logMul numR arith]
 ring
lemma xi_mul_rpow {y:ℝ} (hy:1<y):
   xi y*ln (ln (3*y))^(51/5:ℝ)=ln y:=by
 rw [xi,div_mul_cancel₀ _ (rpowPos (zz0i hy) _).ne']
lemma zza5 {y:ℝ} (hy:1<y):
   E (y^(1/xi y))=exp (-κ*ln (ln (3*y))^(51/50:ℝ)):=by
 rw [E,zz1z hy,maxEqR (rpowNN (zz0i hy).le _),← rpMul (zz0i hy).le]
 norm_num
lemma xi_nn {y:ℝ} (hy:1<y):0≤xi y:=
 divNN (logPos hy).le (rpowNN (zz0i hy).le _)
lemma xi_le_log {y:ℝ} (hy:1<y) (hℓ:1≤ln (ln (3*y))):xi y≤ln y:=
 div_le_self (logPos hy).le (one_le_rpow hℓ numR)
lemma lim_lin_sub_rpow:
   Tends (fun ℓ:ℝ=> 5*ℓ-κ*ℓ^(51/50:ℝ)) top atBot:=by
 have h:=(tendstoRpTop (by norm_num:(0:ℝ)<1/50)).eventually
   (evGE (6/κ))
 refine tendsto_atBot_mono' top ?_ tendsto_neg_atTop_atBot
 filter_upwards [h,evGT 0] with ℓ h hℓ
 have hsplit:ℓ^(51/50:ℝ)=ℓ*ℓ^(1/50:ℝ):=by
   rw [show (51/50:ℝ)=1+1/50 by norm_num,rpAdd hℓ,rpOne]
 have h6:6≤κ*ℓ^(1/50:ℝ):=by
   rw [divLe κ_pos] at h;linarith
 rw [hsplit]
 nlinarith
lemma lim_log_pow_E:
   Tends (fun y:ℝ=> ln y^5*E (y^(1/xi y))) top (𝓝 0):=by
 have hT:Tends (fun y:ℝ=> exp (5*ln (ln (3*y)) -
     κ*ln (ln (3*y))^(51/50:ℝ))) top (𝓝 0):=
   tendsto_exp_atBot.comp (lim_lin_sub_rpow.comp lim_log_log_three_mul)
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT ?_ ?_
 · filter_upwards [evGT 1] with y hy
   have:=logPos hy
   have:=E_pos (y^(1/xi y))
   positivity
 · filter_upwards [evGT 1] with y hy
   have hL:=logPos hy
   have hLe:ln y≤exp (ln (ln (3*y))):=by
     rw [← zz64 hy];linarith [logPos (by norm_num:(1:ℝ)<3)]
   rw [zza5 hy,sub_eq_add_neg,expAdd,← negMul]
   gcongr
   calc ln y^5≤exp (ln (ln (3*y)))^5:=by gcongr
     _=_:=by rw [← exp_nat_mul];norm_num
lemma eventually_one_le_loglog:∀ᶠ y:ℝ in top,1≤ln (ln y):=
 (tendstoLogTop.comp tendstoLogTop).eventually (evGE 1)
lemma zz4n (K:ℝ):∀ᶠ y:ℝ in top,
   K*xi y^2*ln y^3*E (y^(1/xi y))≤1:=by
 have hK:(0:ℝ)<1/(|K|+1):=posR
 filter_upwards [lim_log_pow_E.eventually (eventually_le_nhds hK),
   evGT 1,lim_log_log_three_mul.eventually (evGE 1)]
   with y h1 hy hℓ
 have hL:=logPos hy
 have hξ0:=xi_nn hy
 have hξL:=xi_le_log hy hℓ
 have hpE:=E_pos (y^(1/xi y))
 have hsq:xi y^2*ln y^3≤ln y^5:=by
   have:xi y^2≤ln y^2:=by gcongr
   calc xi y^2*ln y^3≤ln y^2*ln y^3:=by gcongr
     _=ln y^5:=ringR
 have h2:|K| *(ln y^5*E (y^(1/xi y)))≤|K| *(1/(|K|+1)):=by gcongr
 have h3:|K| *(1/(|K|+1))≤1:=by
   rw [mul_one_div,div_le_one posR];linarith
 calc K*xi y^2*ln y^3*E (y^(1/xi y))
     ≤|K| *(xi y^2*ln y^3)*E (y^(1/xi y)):=by
       rw [mulAssoc K];gcongr;exact le_abs_self K
   _≤|K| *ln y^5*E (y^(1/xi y)):=by gcongr
   _≤1:=by rw [mulAssoc];linarith
lemma zz74 {v:ℝ} (hv0:0≤v) (hv1:v≤1):
   exp v≤1+2*v:=by
 have h:=(abs_le.1 (abs_exp_sub_one_sub_id_le
   (by rw [absNn hv0];exact hv1))).2
 nlinarith only [h,hv0,hv1]
lemma zz6g (C:ℝ) (hC:0≤C):∀ᶠ y:ℝ in top,
   delta (exp 32) y*(1+C*xi y^2*E (y^(1/xi y)))≤
     1+ln (ln y)^2/(8*ln y^2):=by
 set A:ℝ:=5*exp 32*(exp 32^2*32^21) with hA
 have hA0:0≤A:=posR
 have hsq:=tendsto_pow_atTop (α:=ℝ) (two_ne_zero)
 filter_upwards [zz4n (2*C),
   tendstoLogTop.eventually (evGE 1),
   (hsq.comp tendstoLogTop).eventually (evGE (A+1)),
   (hsq.comp (tendstoLogTop.comp tendstoLogTop)).eventually
     (evGE (8*(2*A+1)))] with y hPNT hL1 hL2 hΛ
 simp only [Function.comp] at hL2 hΛ
 set L:=ln y
 set b:=C*xi y^2*E (y^(1/xi y))
 have hL:0<L:=by linarith only [hL1]
 have hLsq:0<L^2:=posR
 have hpE:=E_pos (y^(1/xi y))
 have hb0:0≤b:=posR
 have hbL:b*L^2≤1/2:=by
   have hbL3:b*L^3≤1/2:=by
     dsimp [b,L]
     nlinarith only [hPNT]
   calc b*L^2≤b*L^3:=
         mulMonoL (pow_le_pow_right₀ hL1 (by norm_num:2≤3)) hb0
     _≤1/2:=hbL3
 have hδ:delta (exp 32) y≤exp (A/L^2):=by
   rw [delta,log_exp]
   set x:=exp 32^2*32^21/L^2
   have hx:0≤x:=posR
   rw [rpDefPos (by linarith only [hx])]
   apply exp_le_exp.2
   have hlog:=logSubOne (by linarith only [hx]:0<1+x)
   calc ln (1+x)*(5*exp 32)≤x*(5*exp 32):=by
         gcongr
         linarith only [hlog]
     _=A/L^2:=by rw [hA];simp only [x];ring
 set v:=A/L^2+b
 have hv0:0≤v:=posR
 have hvL:v*L^2≤A+1/2:=by
   calc v*L^2=A+b*L^2:=by simp only [v];field_simp
     _≤A+1/2:=addLeAdd leRfl hbL
 have hv1:v≤1:=by
   have:v*L^2≤1*L^2:=by linarith only [hvL,hL2]
   exact le_of_mul_le_mul_right this hLsq
 have h2v:2*v≤ln (ln y)^2/(8*L^2):=by
   rw [leDiv posR]
   linarith only [hvL,hΛ]
 calc delta (exp 32) y*(1+b)≤exp (A/L^2)*exp b:=
       mulLeMul hδ (by simpa only [add_comm] using add_one_le_exp b)
         (by linarith only [hb0]) (expPos _).le
   _=exp v:=by rw [← expAdd]
   _≤1+2*v:=zz74 hv0 hv1
   _≤_:=addLeAdd leRfl h2v
lemma zzbj {ξ:ℝ} (hξ:2<ξ):
   ξ*ln ξ-(ξ-2)*ln (ξ-2)≤2*ln ξ+2:=by
 have hu:0<ξ-2:=arith
 have h:=logSubOne (div_pos (by linarith:0<ξ) hu)
 rw [log_div arith hu.ne'] at h
 have h':(ξ-2)*(ln ξ-ln (ξ-2))≤(ξ-2)*(ξ/(ξ-2)-1):=
   mulMonoL h hu.le
 have e:(ξ-2)*(ξ/(ξ-2)-1)=2:=by field_simp;ring
 nlinarith
lemma zz77 {c ℓ L ξ X:ℝ} (hℓ_large:2≤ℓ) (hxi_large:8*ℓ≤ξ)
   (hlogL_upper:ln L≤ℓ) (hlogX_nonneg:0≤ln X) (hlogX_upper:ln X≤ln ℓ/4)
   (hlog_shift_lower:ln (ξ/2)≤ln (ξ-2)) (hlog_half_lower:ℓ/2≤ln (ξ/2))
   (hloglog_half_upper:ln (ln (ξ/2))≤ln ℓ)
   (herror_budget:2+c/2+3/4*ln ℓ≤ℓ/8):
   ln 2+(-((ξ-2)*ln (ξ-2))+(ξ-2)*ln X+(ξ-2))+4*ln L≤
     -(ξ/2*ln (ξ/2))-ξ/2*ln (ln (ξ/2))-c*(ξ/2):=by
 have hxi_nonneg:0≤ξ:=by linarith only [hℓ_large,hxi_large]
 have hshifted_log:=mulMonoL hlog_shift_lower
   (by linarith only [hℓ_large,hxi_large]:0≤ξ-2)
 have hweighted_logX:=mulMonoL hlogX_upper hxi_nonneg
 have hhalf_log_gap:=mulMonoL hlog_half_lower
   (by linarith only [hℓ_large,hxi_large]:0≤ξ/2-2)
 have hweighted_loglog:=mulMonoL hloglog_half_upper
   (by linarith only [hxi_nonneg]:0≤ξ/2)
 have hweighted_budget:=mulMonoL herror_budget hxi_nonneg
 have hlinear_gap:ξ/4*(ℓ/2)≤(ξ/2-2)*(ℓ/2):=
   mulMonoR (by linarith only [hℓ_large,hxi_large])
     (by linarith only [hℓ_large])
 have hdecay:ξ*(ℓ/8)≤(ξ/2-2)*ln (ξ/2):=by
   linarith only [hhalf_log_gap,hlinear_gap]
 calc ln 2+(-((ξ-2)*ln (ξ-2))+(ξ-2)*ln X+(ξ-2))+4*ln L
     ≤-(ξ/2*ln (ξ/2))-ξ/2*ln ℓ-c*(ξ/2):=by
       linarith only [hshifted_log,hweighted_logX,hweighted_budget,hdecay,
         hlogX_nonneg,hlogL_upper,hxi_large,hℓ_large,logTwoLtD9]
   _≤-(ξ/2*ln (ξ/2))-ξ/2*ln (ln (ξ/2))-c*(ξ/2):=by
       linarith only [hweighted_loglog]
lemma zz78 {c ℓ L ξ X x:ℝ} (hℓ_large:2≤ℓ) (hxi_large:8*ℓ≤ξ)
   (hlogL_upper:ln L≤ℓ) (hlogX_nonneg:0≤ln X) (hlogX_upper:ln X≤ln ℓ/4)
   (hlogxi_upper:ln ξ≤ℓ) (hloglogxi_upper:ln (ln ξ)≤ln ℓ)
   (hlogx_lower:3/5*ln ℓ-23*ln 2≤ln x)
   (herror_budget:2+c+58*ln 2≤ln ℓ/4):
   ln 2+(-((ξ-2)*ln (ξ-2))+(ξ-2)*ln X+(ξ-2))+4*ln L≤
     ln x*(5*(ξ/2))+(-(ξ*ln ξ)-ξ*ln (ln ξ)-c*ξ):=by
 have hxi_nonneg:0≤ξ:=by linarith only [hℓ_large,hxi_large]
 have hweighted_logX:=mulMonoL hlogX_upper hxi_nonneg
 have hweighted_loglog:=mulMonoL hloglogxi_upper hxi_nonneg
 have hweighted_logx:=mulMonoR hlogx_lower
   (by linarith only [hxi_nonneg]:0≤5*(ξ/2))
 have hweighted_budget:=mulMonoL herror_budget hxi_nonneg
 have hshift_loss:=zzbj (by linarith only [hℓ_large,hxi_large]:2<ξ)
 have hlog_two_margin:0≤(ξ/2-1)*ln 2:=
   mulNN (by linarith only [hℓ_large,hxi_large]) (logNN numR)
 calc ln 2+(-((ξ-2)*ln (ξ-2))+(ξ-2)*ln X+(ξ-2))+4*ln L
     ≤ln x*(5*(ξ/2))+(-(ξ*ln ξ)-ξ*ln ℓ-c*ξ):=by
       linarith only [hweighted_logX,hweighted_logx,hweighted_budget,hshift_loss,
         hlog_two_margin,hlogX_nonneg,hlogL_upper,hlogxi_upper,hxi_large,hℓ_large]
   _≤ln x*(5*(ξ/2))+(-(ξ*ln ξ)-ξ*ln (ln ξ)-c*ξ):=by
       linarith only [hweighted_loglog]
lemma crude_alg {c C' ℓ L ξ:ℝ} (hc:0≤c) (hC':1≤C') (hℓ:2≤ℓ)
   (hL:L+ln 3=exp ℓ) (hξ:ξ*ℓ^(51/5:ℝ)=L) (h2:2*ln 3≤exp ℓ)
   (h3:4*ℓ^(51/5:ℝ)≤exp (ℓ/2)) (h4:51/5*ln ℓ+C'≤ℓ^(1/4:ℝ))
   (h5:2+c+58*ln 2≤ln ℓ/4) (h6:2+c/2+3/4*ln ℓ≤ℓ/8):
   0<51/5*ln ℓ+C'∧2*exp 1*(51/5*ln ℓ+C')≤ξ-2∧
   2*(exp 1*(51/5*ln ℓ+C')/(ξ-2))^(ξ-2)*L^4≤
     exp (-(ξ/2*ln (ξ/2))-ξ/2*ln (ln (ξ/2))-c*(ξ/2))∧
   2*(exp 1*(51/5*ln ℓ+C')/(ξ-2))^(ξ-2)*L^4≤
     (1+(ξ/2)^2*ln (ξ/2)^21/L^2)^(5*(ξ/2))*
       exp (-(ξ*ln ξ)-ξ*ln (ln ξ)-c*ξ):=by
 set P:=ℓ^(51/5:ℝ) with hPdef
 set X:=51/5*ln ℓ+C'
 have hℓ0:0<ℓ:=by linarith only [hℓ]
 have hlℓ:0<ln ℓ:=logPos (by linarith only [hℓ])
 have hPℓ:ℓ≤P:=self_le_rpow_of_one_le (by linarith only [hℓ]) numR
 have hP0:0<P:=by linarith only [hPℓ,hℓ]
 have hl3:0<ln 3:=logPos numR
 have hL0:0<L:=by linarith only [hL,h2,hl3]
 have hLe:L≤exp ℓ:=by linarith only [hL,hl3]
 have hlogL:ln L≤ℓ:=by
   calc ln L≤ln (exp ℓ):=logMono hL0 hLe
     _=ℓ:=log_exp ℓ
 have hξdef:ξ=L/P:=by rw [← hξ];field_simp
 have hξ0:0<ξ:=by rw [hξdef];exact div_pos hL0 hP0
 have hξL:ξ≤L:=by rw [hξdef];exact div_le_self hL0.le (by linarith only [hPℓ,hℓ])
 have hlogξ:ln ξ≤ℓ:=(logMono hξ0 hξL).trans hlogL
 have hE0:=expPos (ℓ/2)
 have he2:exp ℓ=exp (ℓ/2)*exp (ℓ/2):=by rw [← expAdd];ring_nf
 have hξbig:2*exp (ℓ/2)≤ξ:=by
   rw [hξdef,leDiv hP0]
   nlinarith only [hL,h2,he2,mulMonoL h3 hE0.le]
 have hξlarge:8*ℓ≤ξ:=by linarith only [hξbig,h3,hPℓ]
 have hlogξ2:ℓ/2≤ln (ξ/2):=by
   calc ℓ/2=ln (exp (ℓ/2)):=(log_exp _).symm
     _≤ln (ξ/2):=logMono hE0 (by linarith only [hξbig])
 have hX1:1≤X:=by
   dsimp [X];linarith only [hlℓ,hC']
 have hX0:0<X:=by linarith only [hX1]
 have hq:ℓ^(1/4:ℝ)≤ℓ:=rpow_le_self_of_one_le (by linarith only [hℓ]) numR
 have hXℓ:X≤ℓ:=h4.trans hq
 have hlogX0:0≤ln X:=logNN hX1
 have hlogX:ln X≤ln ℓ/4:=by
   have:=logMono hX0 h4
   rw [log_rpow hℓ0] at this;linarith only [this]
 have he:exp 1<2.72:=by have:=exp_one_lt_d9;norm_num at this ⊢;linarith only [this]
 have h2e:2*exp 1*X≤ξ-2:=by
   have:exp 1*X≤2.72*ℓ:=mulLeMul he.le hXℓ hX0.le numR
   linarith only [this,hξlarge,hℓ]
 have hu0:0<ξ-2:=by linarith only [hξlarge,hℓ]
 have hL4:L^4=exp (4*ln L):=by
   rw [show (4:ℝ)*ln L=ln (L^4) by rw [log_pow];norm_num,expLog posR]
 have hcr:2*(exp 1*X/(ξ-2))^(ξ-2)*L^4=
     exp (ln 2+(-((ξ-2)*ln (ξ-2))+(ξ-2)*ln X+(ξ-2))+4*ln L):=by
   rw [expAdd,expAdd,expLog two_pos,← hL4,← zz8a hX0 hu0]
 have hlam0:0<ln (ξ/2):=by linarith only [hlogξ2,hℓ]
 have hlogu:ln (ξ/2)≤ln (ξ-2):=
   logMono posR (by linarith only [hξlarge,hℓ])
 have hlamξ:ln (ξ/2)≤ln ξ:=logMono posR (by linarith only [hξ0])
 have hlllam:ln (ln (ξ/2))≤ln ℓ:=logMono hlam0 (hlamξ.trans hlogξ)
 refine ⟨hX0,h2e,?_,?_⟩ <;> rw [hcr]
 ·
   apply exp_le_exp.2
   exact zz77 hℓ hξlarge hlogL hlogX0 hlogX hlogu hlogξ2 hlllam h6
 ·
   set x:=(ξ/2)^2*ln (ξ/2)^21/L^2 with hx
   have hx0:0<x:=posR
   have h1:exp (ln x*(5*(ξ/2)))≤(1+x)^(5*(ξ/2)):=by
     rw [← rpDefPos hx0]
     exact rpLeRp hx0.le (by linarith only) posR
   refine leTrans ?_ (mulMonoR h1 (expPos _).le)
   rw [← expAdd]
   apply exp_le_exp.2
   have hlogx:ln x=2*ln (ξ/2)+21*ln (ln (ξ/2))-2*ln L:=by
     rw [hx,log_div posR posR,logMul posR posR,
       log_pow,log_pow,log_pow]
     push_cast;ring
   have hlam:ln (ξ/2)=ln L-ln 2-51/5*ln ℓ:=by
     rw [hξdef,div_div,log_div hL0.ne' posR,logMul hP0.ne' numR,
       hPdef,log_rpow hℓ0]
     ring
   have hlllam':ln ℓ-ln 2≤ln (ln (ξ/2)):=by
     rw [← log_div hℓ0.ne' numR]
     exact logMono posR hlogξ2
   have hlx:3/5*ln ℓ-23*ln 2≤ln x:=by
     rw [hlogx];linarith only [hlam,hlllam']
   have hlξ0:0<ln ξ:=logPos (by linarith only [hℓ,hξlarge])
   exact zz78 hℓ hξlarge hlogL hlogX0 hlogX hlogξ
     (logMono hlξ0 hlogξ) hlx h5
lemma zz8b (c C':ℝ):∀ᶠ ℓ:ℝ in top,
   2≤ℓ∧2*ln 3≤exp ℓ∧4*ℓ^(51/5:ℝ)≤exp (ℓ/2)∧
   51/5*ln ℓ+C'≤ℓ^(1/4:ℝ)∧2+c+58*ln 2≤ln ℓ/4∧
   2+c/2+3/4*ln ℓ≤ℓ/8:=by
 have hF3:=(tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (51/5) (1/2)
   numR).eventually (eventually_le_nhds (by norm_num:(0:ℝ)<1/4))
 have hF4:=(isLittleO_log_rpow_atTop (by norm_num:(0:ℝ)<1/4)).bound
   (by norm_num:(0:ℝ)<1/25)
 have hF6:=isLittleO_log_id_atTop.bound (by norm_num:(0:ℝ)<1/16)
 filter_upwards [evGE 2,tendsto_exp_atTop.eventually
     (evGE (2*ln 3)),hF3,hF4,(tendstoRpTop
     (by norm_num:(0:ℝ)<1/4)).eventually (evGE (2*C')),
   tendstoLogTop.eventually (evGE (4*(2+c+58*ln 2))),hF6,
   evGE (16*(2+|c|))] with ℓ h1 h2 h3 h4 h4' h5 h6 h6'
 have hℓ0:0<ℓ:=arith
 have hlℓ:0≤ln ℓ:=logNN arith
 refine ⟨h1,h2,?_,?_,arith,?_⟩
 · have:=mulMonoR h3 (expPos (ℓ/2)).le
   rw [mulAssoc,← expAdd,show -(1/2)*ℓ+ℓ/2=0 by ring,exp_zero,mulOne] at this
   linarith
 · have hq:=rpowNN hℓ0.le (1/4:ℝ)
   rw [normNn hlℓ,normNn hq] at h4
   linarith
 · rw [normNn hlℓ,id,normNn hℓ0.le] at h6
   have:=le_abs_self c
   have:=abs_nonneg c
   linarith
lemma zzap (c C':ℝ) (hc:0≤c) (hC':1≤C'):∀ᶠ y:ℝ in top,
   0<ln (ln (y^(1/xi y)))+C'∧
   2*exp 1*(ln (ln (y^(1/xi y)))+C')≤xi y-2∧
   2*(exp 1*(ln (ln (y^(1/xi y)))+C')/(xi y-2))^(xi y-2)*ln y^4≤
     exp (-(xi y/2*ln (xi y/2))-xi y/2*ln (ln (xi y/2))-c*(xi y/2))∧
   2*(exp 1*(ln (ln (y^(1/xi y)))+C')/(xi y-2))^(xi y-2)*ln y^4≤
     delta (xi y/2) y*exp (-(xi y*ln (xi y))-xi y*ln (ln (xi y))-c*xi y):=by
 filter_upwards [lim_log_log_three_mul.eventually (zz8b c C'),
   evGT 1] with y h hy
 obtain ⟨h1,h2,h3,h4,h5,h6⟩:=h
 have hlw:ln (ln (y^(1/xi y)))=51/5*ln (ln (ln (3*y))):=by
   rw [zz1z hy,log_rpow (zz0i hy)]
 rw [hlw,delta]
 exact crude_alg hc hC' h1 (zz64 hy) (xi_mul_rpow hy) h2 h3 h4 h5 h6
end Sieve.MainBound
end
section
open Real Set Filter Topology MeasureTheory Finset
namespace Sieve.MainBound
def Bound (cR c7:ℝ) (r:ℕ):Prop:=
 ∀ (lo:Bool) (y s:ℝ),1<y→sMin lo≤ s→s≤xi y→
   fail lo r y (y^(1/s))≤
     cR*(Mval lo s/ln y+
       c7*((r:ℝ)/(r+1))*delta s y*G lo s/ln y^2)
lemma one_le_sMin (lo:Bool):1≤ sMin lo:=by
 cases lo <;> norm_num [sMin]
lemma ih_term {cR c7:ℝ} {r:ℕ} (IH:Bound cR c7 r) {lo:Bool} {y s:ℝ} {p:ℕ}
   (hy:1<y) (hs:sMin lo≤ s) (hp:p∈sievePrimes lo y (y^(1/s)))
   (hw:y^(1/xi y)≤p):
   fail (!lo) r (y/p) p/p≤
     cR*(Mval (!lo) (ln y/ln p-1)/(p*ln (y/p)))+
     cR*c7*((r:ℝ)/(r+1))*(delta (ln y/ln p-1) (y/p)*
       G (!lo) (ln y/ln p-1)/(p*ln (y/p)^2)):=by
 have hs1:1≤ s:=(one_le_sMin lo).trans hs
 have hpy:=zz5q hy hs1 hp
 have hp1:=(zz00 (zz01 hp)).one_lt
 have hp0:(0:ℝ)<p:=posR
 have hyp:1<y/p:=by rw [one_lt_div hp0];exact hpy
 have h:=IH (!lo) (y/p) (ln y/ln p-1) hyp (zzc5 hy hs hp)
   (inner_le_xi hy hp1 hpy hw)
 rw [zzc6 hp1 hpy] at h
 refine (divMonoR h hp0.le).trans_eq ?_
 field_simp
lemma sum_ih_le {cR c7:ℝ} {r:ℕ} (IH:Bound cR c7 r) {lo:Bool} {y s:ℝ}
   (hy:1<y) (hs:sMin lo≤ s):
   ∑ p∈(sievePrimes lo y (y^(1/s))).filter (fun p:ℕ=> y^(1/xi y)≤p),
       fail (!lo) r (y/p) p/p≤
     cR*∑ p∈(sievePrimes lo y (y^(1/s))).filter (fun p:ℕ=> y^(1/xi y)≤p),
         Mval (!lo) (ln y/ln p-1)/(p*ln (y/p))+
     cR*c7*((r:ℝ)/(r+1))*
       ∑ p∈(sievePrimes lo y (y^(1/s))).filter (fun p:ℕ=> y^(1/xi y)≤p),
         delta (ln y/ln p-1) (y/p)*G (!lo) (ln y/ln p-1)/
           (p*ln (y/p)^2):=by
 rw [mul_sum,mul_sum,← sum_add_distrib]
 refine sumLeSum fun p hp=> ?_
 rw [memFilter] at hp
 exact ih_term IH hy hs hp.1 hp.2
lemma zz0t {f:ℝ→ℝ} {a b:ℝ} (hab:a≤b)
   (hf:IntegrableOn f (Ioi a)) (hf0:∀ t∈Ioi a,0≤f t):
   ∫ t in a..b,f t≤∫ t in Ioi a,f t:=by
 rw [intLe hab]
 exact setIntegral_mono_set hf (ae_restrict_of_forall_mem measIoi hf0)
   Ioc_subset_Ioi_self.eventuallyLE
lemma cor1_part:∃ C,0≤C∧∀ (lo:Bool) (y s:ℝ),1<y→sMin lo≤ s→
   s≤xi y→3≤xi y→2≤y^(1/xi y)→
   ∑ p∈(sievePrimes lo y (y^(1/s))).filter (fun p:ℕ=> y^(1/xi y)≤p),
       Mval (!lo) (ln y/ln p-1)/(p*ln (y/p))≤
     (Mval lo s-(if lo then 0 else max (3-s) 0))/ln y+
       C*s^2*G lo s*E (y^(1/xi y))/ln y:=by
 obtain ⟨C,hC0,hC⟩:=cor1_le
 refine ⟨432*C,posR,fun lo y s hy hs hsξ hξ3 hw2=> ?_⟩
 have hL:0<ln y:=logPos hy
 have hs1:1≤ s:=(one_le_sMin lo).trans hs
 have hpE:=E_pos (y^(1/xi y))
 cases lo
 ·
   simp only [Bool.not_false,Mval_true,falseEqTrue,ite_false]
   have hset:(sievePrimes false y (y^(1/s))).filter (fun p:ℕ=> y^(1/xi y)≤p)=
       (primes (y^(1/max s 3))).filter (fun p:ℕ=> y^(1/xi y)≤p):=by
     ext p
     simp only [memFilter,zz0l,mem_primes,falseEqTrue,false_or]
     rw [zz1s hy arith (castNn p)]
     tauto
   rw [hset]
   have hα:max s 3≤xi y:=max_le hsξ hξ3
   have h:=hC fSieve y (max s 3) (xi y) hy (by linarith [leMaxR s 3]) hα hw2
     (fSieve_anti.antitoneOn _) (fun t _=> (fSieve_pos t).le)
   refine h.trans (addLeAdd ?_ ?_)
   · have hint:=zz0t hα
       (zz4k (leMaxR s 3))
       (fun t ht=> divNN (fSieve_pos _).le (by linarith [ht.out,leMaxR s 3]))
     have heq:=zz7a s
     exact divMonoR arith hL.le
   · have h1:=zz80 true false (by linarith [leMaxR s 3]:1≤ max s 3)
     rw [Mval_true] at h1
     have hG:G false (max s 3)=G false s:=by
       rcases leTotal s 3 with h | h
       · rw [maxEqR h,zz19 leRfl,zz19 h]
       · rw [maxEqL h]
     rw [hG] at h1
     have hsq:max s 3^2≤9*s^2:=by
       rcases leTotal s 3 with h | h
       · rw [maxEqR h];nlinarith
       · rw [maxEqL h];nlinarith
     have hGs:=G_pos false s
     have:fSieve (max s 3-1)≤432*s^2*G false s:=narith
     apply divMonoR _ hL.le
     calc C*fSieve (max s 3-1)*E (y^(1/xi y))
         ≤C*(432*s^2*G false s)*E (y^(1/xi y)):=by gcongr
       _=432*C*s^2*G false s*E (y^(1/xi y)):=ringR
 ·
   simp only [Bool.not_true,zz0s,ite_true,sub_zero]
   have hs2:(2:ℝ)≤ s:=hs
   have h:=hC (Mval false) y s (xi y) hy hs2 hsξ hw2
     ((Mval_anti false).antitoneOn _) (fun t _=> Mval_nn false t)
   refine h.trans (addLeAdd ?_ ?_)
   · have hint:=zz0t hsξ (zz6e hs2)
       (fun t ht=> divNN (Mval_nn _ _) (by linarith [ht.out]))
     rw [Mval_true,zz6f hs2]
     exact divMonoR hint hL.le
   · have h1:=zz80 false true hs1
     have hGs:=G_pos true s
     apply divMonoR _ hL.le
     calc C*Mval false (s-1)*E (y^(1/xi y))
         ≤C*(432*s^2*G true s)*E (y^(1/xi y)):=by
           gcongr;nlinarith
       _=432*C*s^2*G true s*E (y^(1/xi y)):=ringR
lemma zzcq {cR CR:ℝ} (hR:∀ z≥2,|R z*ln z-cR|≤CR*E z) {lo:Bool}
   {y s:ℝ} (hy:1<y) (hs:sMin lo≤ s) (hsξ:s≤xi y) (hξ3:3≤xi y)
   (hw2:2≤y^(1/xi y)):
   src lo y (y^(1/s))≤(if lo then 0 else cR*max (3-s) 0/ln y)+
     6*CR*s^2*G lo s*E (y^(1/xi y))/ln y:=by
 have hs1:1≤ s:=(one_le_sMin lo).trans hs
 have hL:0<ln y:=logPos hy
 have hCR:0≤CR:=by
   have h:=(abs_nonneg _).trans (hR 2 leRfl)
   exact nnMulNnL h (E_pos 2)
 have hpE:=E_pos (y^(1/xi y))
 have hE:0≤6*CR*s^2*G lo s*E (y^(1/xi y))/ln y:=by
   have:=G_pos lo s;positivity
 cases lo
 · simp only [falseEqTrue,ite_false]
   rcases leTotal 3 s with h3 | h3
   ·
     have:src false y (y^(1/s))=0:=by
       rw [src,ite_eq_right_iff.2 (by simp)]
       refine sum_eq_zero fun p hp=> ?_
       rw [memFilter,mem_primes] at hp
       have hlt:(p:ℝ)<y^(1/(3:ℝ)):=hp.1.2.trans_le
         (zz07 hy.le numR h3)
       exact absurd ((zz7q arith p.cast_nonneg).1 hp.2) (not_le.2 hlt)
     rw [this,maxEqR arith]
     simpa using hE
   · refine (src_le hR hy hs1 hw2 (zz07 hy.le arith hsξ)
       (zz07 hy.le numR hξ3)).trans ?_
     simp only [falseEqTrue,ite_false]
     rw [zz19 h3]
     have:6*CR*E (y^(1/xi y))≤6*CR*s^2*1*E (y^(1/xi y)):=by
       have:1≤ s^2:=narith
       have:=mulNN hCR hpE.le
       nlinarith
     gcongr
 · simp only [src,ite_true,zero_add]
   exact hE
lemma zz8r {cR CR C1:ℝ} (hcR:0≤cR) {lo:Bool} {y s:ℝ}
   (hcor1:∑ p∈(sievePrimes lo y (y^(1/s))).filter
       (fun p:ℕ=> y^(1/xi y)≤p),
       Mval (!lo) (ln y/ln p-1)/(p*ln (y/p))≤
     (Mval lo s-(if lo then 0 else max (3-s) 0))/ln y+
       C1*s^2*G lo s*E (y^(1/xi y))/ln y)
   (hsrc:src lo y (y^(1/s))≤(if lo then 0 else cR*max (3-s) 0/ln y)+
     6*CR*s^2*G lo s*E (y^(1/xi y))/ln y):
   cR*∑ p∈(sievePrimes lo y (y^(1/s))).filter
       (fun p:ℕ=> y^(1/xi y)≤p),
       Mval (!lo) (ln y/ln p-1)/(p*ln (y/p))+
     src lo y (y^(1/s))≤cR*Mval lo s/ln y+
       (cR*C1+6*CR)*s^2*G lo s*E (y^(1/xi y))/ln y:=by
 refine (addLeAdd (mulMonoL hcor1 hcR) hsrc).trans_eq ?_
 cases lo <;> simp only [falseEqTrue,ite_false,ite_true] <;> ring
lemma SLT_mono {a b:ℝ} (hab:a≤b):SLT a≤SLT b:=by
 refine sumLeSumSubNn (fun p hp=> ?_) fun p _ _=> by positivity
 rw [mem_primes] at hp ⊢
 exact ⟨hp.1,hp.2.trans_le hab⟩
lemma zzb2 (lo:Bool) (r:ℕ) (y z:ℝ):fail lo r y z≤exp (SLT z):=by
 refine (zz4m lo r y z).trans ?_
 refine leTrans ?_ (Real.sum_le_exp_of_nonneg (SLT_nn z) (r+1))
 refine sumLeSumSubNn (fun l hl=> ?_) fun l _ _=> ?_
 · rw [memFilter,memIcc] at hl;rw [memRange];omega
 · have:=SLT_nn z;positivity
lemma xi_le_of_le {y Y:ℝ} (hy:1<y) (hyY:y≤Y):
   xi y≤ln Y/ln (ln 3)^(51/5:ℝ):=by
 have hl3:1<ln 3:=by
   rw [lt_log_iff_exp_lt numR];have:=exp_one_lt_d9;linarith
 have hll:0<ln (ln 3):=logPos hl3
 have hL:0<ln y:=logPos hy
 have hP:0<ln (ln 3)^(51/5:ℝ):=rpowPos hll _
 have hle:ln (ln 3)^(51/5:ℝ)≤ln (ln (3*y))^(51/5:ℝ):=by
   refine rpLeRp hll.le (logMono arith (logMono numR ?_))
     numR
   linarith
 rw [xi]
 calc ln y/ln (ln (3*y))^(51/5:ℝ)≤ln y/ln (ln 3)^(51/5:ℝ):=
       divAntiL hL.le hP hle
   _≤_:=divMonoR (logMono arith hyY) hP.le
lemma small_y {cR c7 Y:ℝ} (hcR:0<cR) (hY:1<Y)
   (hc7:6*exp (SLT Y)*ln Y^2/(cR*bigM (ln Y/ln (ln 3)^(51/5:ℝ)))≤c7)
   (r:ℕ) (lo:Bool) {y s:ℝ} (hy:1<y) (hyY:y≤Y) (hs:sMin lo≤ s)
   (hsξ:s≤xi y):
   fail lo (r+1) y (y^(1/s))≤
     cR*(Mval lo s/ln y+
       c7*(((r+1:ℕ):ℝ)/((r+1:ℕ)+1))*delta s y*G lo s/
         ln y^2):=by
 set Ξ:=ln Y/ln (ln 3)^(51/5:ℝ)
 have hs1:1≤ s:=(one_le_sMin lo).trans hs
 have hL:0<ln y:=logPos hy
 have hLY:ln y≤ln Y:=logMono arith hyY
 have hMΞ:=bigM_pos Ξ
 have hG:bigM Ξ/3≤G lo s:=
   leTrans (by gcongr;exact bigM_anti (hsξ.trans (xi_le_of_le hy hyY)))
     (G_mem lo s).1
 have hδ:=zz0u hs1 y
 have hρ:(1:ℝ)/2≤((r+1:ℕ):ℝ)/((r+1:ℕ)+1):=by
   rw [div_le_div_iff₀ numR posR];push_cast;linarith
 have hz:y^(1/s)≤Y:=by
   refine leTrans ?_ hyY
   calc y^(1/s)≤y^(1/(1:ℝ)):=zz07 hy.le one_pos hs1
     _=y:=by simp
 have hfail:fail lo (r+1) y (y^(1/s))≤exp (SLT Y):=
   (zzb2 _ _ _ _).trans (exp_le_exp.2 (SLT_mono hz))
 have hc₇0:0≤c7:=leTrans posR hc7
 have hM:=Mval_nn lo s
 have key:exp (SLT Y)≤cR*(c7*(((r+1:ℕ):ℝ)/((r+1:ℕ)+1))*delta s y*
     G lo s/ln y^2):=by
   have h1:exp (SLT Y)≤cR*c7*((1/2)*(bigM Ξ/3))/ln Y^2:=by
     have hK:6*exp (SLT Y)*ln Y^2≤c7*(cR*bigM Ξ):=
       (divLe (mul_pos hcR hMΞ)).1 hc7
     rw [leDiv (by have:=logPos hY;positivity)]
     linarith
   have hnum:cR*c7*((1/2)*(bigM Ξ/3))≤
       cR*c7*((((r+1:ℕ):ℝ)/((r+1:ℕ)+1))*delta s y*G lo s):=by
     refine mulMonoL ?_ (mulNN hcR.le hc₇0)
     have:=hMΞ.le
     have:=G_pos lo s
     calc (1/2:ℝ)*(bigM Ξ/3)≤(((r+1:ℕ):ℝ)/((r+1:ℕ)+1))*
           (delta s y*G lo s):=by
           refine mulLeMul hρ ?_ posR posR
           nlinarith
       _=_:=ringR
   have hc0:0≤cR*c7*((((r+1:ℕ):ℝ)/((r+1:ℕ)+1))*delta s y*
       G lo s):=leTrans posR hnum
   have hLL:ln y^2≤ln Y^2:=by gcongr
   refine h1.trans ((div_le_div₀ hc0 hnum posR hLL).trans_eq ringR)
 have:0≤cR*(Mval lo s/ln y):=posR
 calc fail lo (r+1) y (y^(1/s))≤exp (SLT Y):=hfail
   _≤_:=by rw [mul_add];linarith
lemma crude_le:∃ y₁:ℝ,∀ y≥y₁,∀ (lo:Bool) (n:ℕ) (s:ℝ),sMin lo≤ s→
   s≤xi y→fail lo n y (y^(1/xi y))≤delta s y*G lo s/ln y^4:=by
 obtain ⟨c,hc⟩:=majG_ge_exp
 obtain ⟨CS,hCS⟩:=zzcn
 obtain ⟨yx,hyx⟩:=zz4t
 set c':=max c 0
 set C':=|CS|+1
 obtain ⟨y₁,hy₁⟩:=evTop.1 ((zzap c' C' (leMaxR _ _)
   (by simp [C'])).and (evGE yx))
 refine ⟨y₁,fun y hy lo n s hs hsξ=> ?_⟩
 obtain ⟨⟨hX0,h2e,hA,hB⟩,hyx'⟩:=hy₁ y hy
 obtain ⟨hy1,hξ32,-,hw2⟩:=hyx y hyx'
 set ξ:=xi y
 set X:=ln (ln (y^(1/ξ)))+C'
 have hs1:1≤ s:=(one_le_sMin lo).trans hs
 have hξ4:6≤ξ:=by linarith [add_one_le_exp (32:ℝ)]
 have hL4:0<ln y^4:=by have:=logPos hy1;positivity
 have hfail:fail lo n y (y^(1/ξ))≤
     2*(exp 1*X/(ξ-2))^(ξ-2):=by
   rw [oneDiv]
   refine zz9x hy1 arith ?_ h2e
   rw [← oneDiv]
   have:=hCS _ hw2
   have:CS≤C':=by simp only [C'];linarith [le_abs_self CS]
   simp only [X]
   linarith
 have hG:∀ t≥3,exp (-(t*ln t)-t*ln (ln t)-c'*t)≤G lo t:=by
   intro t ht
   rw [zz8n]
   refine leTrans (exp_le_exp.2 ?_) (hc _ t ht)
   have:c*t≤c'*t:=mulMonoR (leMaxL _ _) arith
   linarith
 have hGs:=G_pos lo s
 have hmain:2*(exp 1*X/(ξ-2))^(ξ-2)*ln y^4≤delta s y*G lo s:=by
   rcases leTotal s (ξ/2) with h | h
   · refine hA.trans ((hG _ arith).trans ?_)
     calc G lo (ξ/2)≤G lo s:=G_anti lo h
       _≤delta s y*G lo s:=le_mul_of_one_le_left hGs.le (zz0u hs1 y)
   · refine hB.trans ?_
     have hδ:=zzbt (by linarith:1≤ξ/2) h y
     have hGG:exp (-(ξ*ln ξ)-ξ*ln (ln ξ)-c'*ξ)≤G lo s:=
       (hG ξ arith).trans (G_anti lo hsξ)
     exact mulLeMul hδ hGG (expPos _).le (by linarith [zz0u hs1 y])
 rw [leDiv hL4]
 calc fail lo n y (y^(1/ξ))*ln y^4
     ≤2*(exp 1*X/(ξ-2))^(ξ-2)*ln y^4:=by gcongr
   _≤_:=hmain
lemma ratio_le {r:ℕ} {ε:ℝ} (hε:ε*((r:ℝ)+1)^2≤1):
   (r:ℝ)/(r+1)≤((r+1:ℕ):ℝ)/((r+1:ℕ)+1)*(1-ε):=by
 rw [show ((r+1:ℕ):ℝ)/((r+1:ℕ)+1)*(1-ε)=((r:ℝ)+1)*(1-ε)/(r+2) by
   push_cast;ring]
 rw [div_le_div_iff₀ posR posR]
 nlinarith
lemma zz9u {r:ℕ} {L Λ:ℝ} (hL:0<L) (hΛ:0<Λ)
   (hdepth:(r:ℝ)+2≤2*L/Λ):
   (r:ℝ)/(r+1)≤((r+1:ℕ):ℝ)/((r+1:ℕ)+1)*
     (1-Λ^2/(4*L^2)):=by
 apply ratio_le
 have hr:((r:ℝ)+2)*Λ≤2*L:=(leDiv hΛ).1 hdepth
 have hr':((r:ℝ)+1)*Λ≤2*L:=
   (mulMonoR (by linarith only) hΛ.le).trans hr
 have hsq:(((r:ℝ)+1)*Λ)^2≤(2*L)^2:=
   pow_le_pow_left₀ posR hr' 2
 calc
   Λ^2/(4*L^2)*((r:ℝ)+1)^2=
       (((r:ℝ)+1)*Λ)^2/(2*L)^2:=ringR
   _≤1:=(div_le_one posR).2 hsq
lemma combine {cR c7 L D M F cr E T ρ ρ' ε:ℝ}
   (hF:F≤cr+(cR*M/L+E)+cR*c7*ρ*T) (hcr:cr≤D/L^2)
   (hE:E≤D/L^2) (hT:T≤D*(1+ε/2)) (hρ:ρ≤ρ'*(1-ε)) (hρ0:0≤ρ)
   (hε0:0≤ε) (hεL:1/(4*L^2)≤ε) (hρ':1/2≤ρ') (hc:32≤cR*c7)
   (hD:0≤D) (hL:0<L):
   F≤cR*M/L+cR*c7*ρ'*D:=by
 have hcc:0≤cR*c7:=arith
 have hD':0≤D*(1+ε/2):=posR
 have h1:cR*c7*ρ*T≤cR*c7*ρ'*D*((1-ε)*(1+ε/2)):=by
   calc cR*c7*ρ*T≤cR*c7*ρ*(D*(1+ε/2)):=
         mulMonoL hT posR
     _≤cR*c7*(ρ'*(1-ε))*(D*(1+ε/2)):=by gcongr
     _=_:=ringR
 have h2:(1-ε)*(1+ε/2)≤1-ε/2:=narith
 have hρ'0:0≤ρ':=arith
 have h3:cR*c7*ρ'*D*((1-ε)*(1+ε/2))≤cR*c7*ρ'*D*(1-ε/2):=
   mulMonoL h2 posR
 have hL2:0<L^2:=posR
 have h4:4/L^2≤cR*c7*ρ'*ε:=by
   have e1:32*(1/2)≤cR*c7*ρ':=mulLeMul hc hρ' numR hcc
   calc 4/L^2=32*(1/2)*(1/(4*L^2)):=by field_simp;norm_num
     _≤cR*c7*ρ'*ε:=mulLeMul e1 hεL posR posR
 have h5:2*(D/L^2)≤cR*c7*ρ'*D*(ε/2):=by
   have:=mulMonoL h4 hD
   calc 2*(D/L^2)=D*(4/L^2)/2:=ringR
     _≤D*(cR*c7*ρ'*ε)/2:=arith
     _=_:=ringR
 nlinarith
lemma main_step {cR c7 CR C1 C3:ℝ} {r:ℕ} (IH:Bound cR c7 r) (hcR:0<cR)
   (hc7:32≤cR*c7) (hCR:0≤CR) (hC1:0≤C1) (hC3:0≤C3) {lo:Bool} {y s:ℝ}
   (hy:1<y) (hs:sMin lo≤ s) (hsξ:s≤xi y)
   (hcor1:∑ p∈(sievePrimes lo y (y^(1/s))).filter (fun p:ℕ=> y^(1/xi y)≤p),
       Mval (!lo) (ln y/ln p-1)/(p*ln (y/p))≤
     (Mval lo s-(if lo then 0 else max (3-s) 0))/ln y+
       C1*s^2*G lo s*E (y^(1/xi y))/ln y)
   (hsrc:src lo y (y^(1/s))≤(if lo then 0 else cR*max (3-s) 0/ln y)+
     6*CR*s^2*G lo s*E (y^(1/xi y))/ln y)
   (hcor3:∑ p∈(sievePrimes lo y (y^(1/s))).filter (fun p:ℕ=> y^(1/xi y)≤p),
       delta (ln y/ln p-1) (y/p)*G (!lo) (ln y/ln p-1)/
         (p*ln (y/p)^2)≤
     delta (max s (exp 32)) y*G lo s/ln y^2*
       (1+C3*xi y^2*E (y^(1/xi y))))
   (hcrude:fail lo (r+1) y (y^(1/xi y))≤delta s y*G lo s/ln y^4)
   (hΛ:1≤ln (ln y))
   (hδ:delta (exp 32) y*(1+C3*xi y^2*E (y^(1/xi y)))≤
     1+ln (ln y)^2/(8*ln y^2))
   (hK:(cR*C1+6*CR)*xi y^2*ln y^3*E (y^(1/xi y))≤1)
   (hdepth:¬ 2*ln y/ln (ln y)<r+2):
   fail lo (r+1) y (y^(1/s))≤
     cR*(Mval lo s/ln y+
       c7*(((r+1:ℕ):ℝ)/((r+1:ℕ)+1))*delta s y*G lo s/
         ln y^2):=by
 set L:=ln y
 set ξ:=xi y
 set w:=y^(1/ξ)
 set Λ:=ln (ln y)
 set G:=G lo s
 set ρ':=((r+1:ℕ):ℝ)/((r+1:ℕ)+1)
 set S:=(sievePrimes lo y (y^(1/s))).filter (fun p:ℕ=> w≤p)
 set M:=∑ p∈S,Mval (!lo) (L/ln p-1)/(p*ln (y/p))
 set T:=∑ p∈S,delta (L/ln p-1) (y/p)*Sieve.G (!lo) (L/ln p-1)/
   (p*ln (y/p)^2)
 set D:=delta s y*G/L^2 with hD
 set ε:=Λ^2/(4*L^2) with hε
 have hs1:1≤ s:=(one_le_sMin lo).trans hs
 have hL:0<L:=logPos hy
 have hG:=G_pos lo s
 have hδs:=zz0u hs1 y
 have hpE:=E_pos w
 have hD0:0≤D:=posR
 set K:=cR*C1+6*CR
 have hmain:cR*M+src lo y (y^(1/s))≤
     cR*Mval lo s/L+K*s^2*G*E w/L:=
   zz8r hcR.le hcor1 hsrc
 have hE:K*s^2*G*E w/L≤D/L^2:=by
   have hK0:0≤K:=posR
   have hsq:s^2≤ξ^2:=by gcongr
   rw [hD,div_div,div_le_div_iff₀ hL posR]
   calc K*s^2*G*E w*(L^2*L^2)=G*(K*s^2*L^3*E w)*L:=by
         ring
     _≤G*(K*ξ^2*L^3*E w)*L:=by gcongr
     _≤G*1*L:=by gcongr
     _≤delta s y*G*L:=by
         simpa only [oneMul,mulAssoc] using
           mulMonoR hδs (by positivity:0≤G*L)
 have hT:T≤D*(1+ε/2):=by
   refine hcor3.trans ?_
   have hmax:=delta_max_le hs1 (one_le_exp numR:1≤exp 32) y
   have hb:0≤1+C3*ξ^2*E w:=posR
   have hε2:ε/2=Λ^2/(8*L^2):=by rw [hε];ring
   calc delta (max s (exp 32)) y*G/L^2*(1+C3*ξ^2*E w)
       ≤delta (exp 32) y*delta s y*G/L^2*(1+C3*ξ^2*E w):=by gcongr
     _=D*(delta (exp 32) y*(1+C3*ξ^2*E w)):=by rw [hD];ring
     _≤D*(1+ε/2):=by rw [hε2];gcongr
 have hρ:(r:ℝ)/(r+1)≤ρ'*(1-ε):=
   zz9u hL (zero_lt_one.trans_le hΛ) (not_lt.1 hdepth)
 have hεL:1/(4*L^2)≤ε:=by
   rw [hε]
   exact divMonoR (by nlinarith only [hΛ]) posR
 have hρ':1/2≤ρ':=by
   simp only [ρ']
   rw [div_le_div_iff₀ numR posR];push_cast;linarith
 have hcr:fail lo (r+1) y w≤D/L^2:=by
   refine hcrude.trans_eq ?_
   rw [hD,div_div];ring
 have hwz:w≤y^(1/s):=zz07 hy.le arith hsξ
 have hF:fail lo (r+1) y (y^(1/s))≤fail lo (r+1) y w+
     (cR*Mval lo s/L+K*s^2*G*E w/L)+
     cR*c7*((r:ℝ)/(r+1))*T:=by
   calc
     _≤fail lo (r+1) y w+∑ p∈S,fail (!lo) r (y/p) p/p+
         src lo y (y^(1/s)):=zz94 lo r hwz
     _≤fail lo (r+1) y w+(cR*M+cR*c7*((r:ℝ)/(r+1))*T)+
         src lo y (y^(1/s)):=
       addLeAdd (addLeAdd leRfl (sum_ih_le IH hy hs)) leRfl
     _=fail lo (r+1) y w+(cR*M+src lo y (y^(1/s)))+
         cR*c7*((r:ℝ)/(r+1))*T:=ringR
     _≤_:=addLeAdd (addLeAdd leRfl hmain) leRfl
 calc
   _≤cR*Mval lo s/L+cR*c7*ρ'*D:=
     combine hF hcr hE hT hρ posR posR hεL hρ' hc7 hD0 hL
   _=_:=by rw [hD];ring
end Sieve.MainBound
namespace Sieve
open MainBound
lemma theorem4 {cR CR:ℝ} (hcR:0<cR) (hR:∀ z≥2,|R z*ln z-cR|≤CR*E z):
   ∃ c7:ℝ,0≤c7∧∀ (r:ℕ) (lo:Bool) (y s:ℝ),1<y→sMin lo≤ s→
     s≤xi y→fail lo r y (y^(1/s))≤
       cR*(Mval lo s/ln y+
         c7*((r:ℝ)/(r+1))*delta s y*G lo s/ln y^2):=by
 obtain ⟨C1,hC₁0,hC1⟩:=cor1_part
 obtain ⟨C3,y3,hC₃0,hC3⟩:=cor3_xi
 obtain ⟨yd,hyd⟩:=zz96
 obtain ⟨yx,hyx⟩:=zz4t
 obtain ⟨yc,hyc⟩:=crude_le
 have hCR:0≤CR:=
   nnMulNnL ((abs_nonneg _).trans (hR 2 leRfl)) (E_pos 2)
 obtain ⟨ye,hye⟩:=evTop.1 ((eventually_one_le_loglog.and
   (zz6g C3 hC₃0)).and (zz4n (cR*C1+6*CR)))
 set y0:=max (max (max y3 yd) (max yx yc)) (max ye 2) with hy₀
 set Ξ:=ln y0/ln (ln 3)^(51/5:ℝ)
 set c7:=max (32/cR) (6*exp (SLT y0)*ln y0^2/(cR*bigM Ξ))
 have hY:1<y0:=ltLtLe numR (leTrans (leMaxR ye 2) (leMaxR _ _))
 have hc₇0:0≤c7:=leTrans posR (leMaxL _ _)
 have hc7:32≤cR*c7:=by
   have:=leMaxL (32/cR) (6*exp (SLT y0)*ln y0^2/(cR*bigM Ξ))
   rw [divLe hcR] at this
   linarith
 refine ⟨c7,hc₇0,fun r=> ?_⟩
 change Bound cR c7 r
 induction r with
 | zero=>
   intro lo y s hy _ _
   have:=Mval_nn lo s
   have:=logPos hy
   simp only [fail_zero,Nat.cast_zero,zero_div,mulZero,zero_mul,addZero]
   positivity
 | succ r IH=>
   intro lo y s hy hs hsξ
   rcases le_or_gt y y0 with hyY | hyY
   · exact small_y hcR hY (leMaxR _ _) r lo hy hyY hs hsξ
   have hle:∀ a,a≤y0→a≤y:=fun a ha=> ha.trans hyY.le
   have hy3:y3≤y:=hle _ (by simp [y0])
   have hyd':yd≤y:=hle _ (by simp [y0])
   have hyx':yx≤y:=hle _ (by simp [y0])
   have hyc':yc≤y:=hle _ (by simp [y0])
   have hye':ye≤y:=hle _ (by simp [y0])
   have hs1:1≤ s:=(one_le_sMin lo).trans hs
   by_cases hdeep:2*ln y/ln (ln y)<r+2
   ·
     rw [hyd y hyd' lo r (y^(1/s)) hdeep 1]
     refine (IH lo y s hy hs hsξ).trans ?_
     have hab:(r:ℝ)/(r+1)≤((r+1:ℕ):ℝ)/((r+1:ℕ)+1):=by
       rw [div_le_div_iff₀ posR posR];push_cast;nlinarith
     have hL2:0<ln y^2:=by have:=logPos hy;positivity
     refine mulMonoL (add_le_add_right (divMonoR
       (mulMonoR (mulMonoR
         (mulMonoL hab hc₇0) (zero_le_one.trans (zz0u hs1 y)))
         (G_pos lo s).le) hL2.le) _) hcR.le
   · obtain ⟨-,hξ32,-,hw2⟩:=hyx y hyx'
     have hξ3:3≤xi y:=by linarith [add_one_le_exp (32:ℝ)]
     obtain ⟨⟨hΛ,hδ⟩,hK⟩:=hye y hye'
     exact main_step IH hcR hc7 hCR hC₁0 hC₃0 hy hs hsξ (hC1 lo y s hy hs hsξ hξ3 hw2)
       (zzcq hR hy hs hsξ hξ3 hw2) (hC3 lo y s hy3 hs)
       (hyc y hyc' lo (r+1) s hs hsξ)
       hΛ hδ hK hdeep
end Sieve
end
section
open Real Filter Finset
namespace Sieve.Support
variable {lo:Bool} {y z s:ℝ}
lemma zz8s (hy:1<y) (hs:1≤ s) {d:ℕ}
   (hd:d∈weights lo y (y^(1/s))):(d:ℝ)<y:=by
 by_cases hω:(if lo then 2 else 1)≤#d.primeFactors
 · exact zzbk hd hω
 have hsq:=zz08 hd
 have hz:y^(1/s)≤y:=by
   conv_rhs=> rw [← rpOne y]
   exact rpowExpLe hy.le (by rw [div_le_one arith];exact hs)
 rcases Nat.lt_or_ge #d.primeFactors 1 with h0 | h1
 · have:d.primeFactors=∅:=card_eq_zero.1 natAr
   rw [Nat.primeFactors_eq_empty] at this
   have hd1:d=1:=by have:=zz2r hd;omega
   rw [hd1];simpa using hy
 ·
   have h1':#d.primeFactors=1:=by split_ifs at hω <;> omega
   obtain ⟨q,hq⟩:=card_eq_one.1 h1'
   have hdq:d=q:=by
     rw [← Nat.prod_primeFactors_of_squarefree hsq,hq,prod_singleton]
   have hqz:=zz09
     (zz06 hd (by rw [hq];exact mem_singleton_self q))
   rw [hdq];linarith
lemma card_weights_le (hy:1<y) (hs:1≤ s):
   (#(weights lo y (y^(1/s))):ℝ)≤y:=by
 have hsub:weights lo y (y^(1/s))⊆Ico 1 ⌈y⌉₊:=fun d hd↦by
   have:=zz8s hy hs hd
   exact memIco.2 ⟨zz2r hd,Nat.lt_ceil.2 this⟩
 have h:=card_le_card hsub
 rw [Nat.card_Ico] at h
 have hc:=Nat.ceil_lt_add_one (by linarith:(0:ℝ)≤y)
 have:((⌈y⌉₊-1:ℕ):ℝ)≤y:=by
   rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 posR)]
   push_cast;linarith
 exact (Nat.cast_le.2 h).trans this
end Sieve.Support
namespace Sieve
open Finset
lemma zz9y {s y:ℝ} (hs1:1≤ s) (hs3:s≤3) (hy:1≤ln y):
   delta s y≤(1+9*ln 3^21)^(15:ℝ):=by
 have hl0:0≤ln s:=logNN hs1
 have hl3:ln s≤ln 3:=logMono arith hs3
 have hx:s^2*ln s^21/ln y^2≤9*ln 3^21:=by
   rw [divLe posR]
   have h1:s^2≤9:=narith
   have h2:ln s^21≤ln 3^21:=by gcongr
   have h3:1≤ln y^2:=narith
   have h4:s^2*ln s^21≤9*ln 3^21:=
     mulLeMul h1 h2 posR numR
   have h5:0≤ln 3^21:=posR
   nlinarith
 have hx0:0≤ s^2*ln s^21/ln y^2:=posR
 rw [delta]
 calc (1+s^2*ln s^21/ln y^2)^(5*s)
     ≤(1+9*ln 3^21)^(5*s):=rpLeRp arith arith
       arith
   _≤(1+9*ln 3^21)^(15:ℝ):=
       rpowExpLe arith arith
end Sieve
end
section
open Real Filter Finset
namespace Sieve
def LinearSieveEstimate:Prop:=
 ∃ C0 c K z0:ℝ,0<c∧∀ z≥z0,
   R z-weightSum true (C0*z^2) z≤R z*(1-c/ln z)∧
     (#(weights true (C0*z^2) z):ℝ)≤K*z^2
lemma zz86 {y z:ℝ} (hy:0<y) (hz:1<z) (hyl:ln y≠0):
   y^(1/(ln y/ln z))=z:=by
 have hlz:ln z≠0:=(logPos hz).ne'
 rw [rpDefPos hy,show ln y*(1/(ln y/ln z))=ln z by field_simp,
   expLog arith]
lemma zz4x {x:ℝ} (hx:0≤x):x/(1+x)≤ln (1+x):=by
 have h:=logSubOne (show 0<(1+x)⁻¹ by positivity)
 rw [log_inv] at h
 have:(1+x)⁻¹-1=-(x/(1+x)):=by field_simp;ring
 linarith
lemma zz2k {x s:ℝ} (hx:0≤x) (hxhalf:x≤1/2)
   (hs:2+x≤ s):2*x/3≤ln (s-1):=by
 calc 2*x/3=x/(3/2):=ringR
   _≤x/(1+x):=
       divAntiL hx posR (by linarith only [hxhalf])
   _≤ln (1+x):=zz4x hx
   _≤ln (s-1):=logMono posR (by linarith only [hs])
lemma lim_E_mul_log:Tends (fun z=> E z*ln z) top (nhds 0):=by
 have hT:=(tendstoRpTop (by norm_num:(0:ℝ)<1/10)).comp tendstoLogTop
 have h:=(tendsto_pow_mul_exp_neg_atTop_nhds_zero 10).comp (hT.const_mul_atTop κ_pos)
 have h':=h.div_const (κ^10)
 rw [zero_div] at h'
 refine h'.congr' ?_
 filter_upwards [evGT 1] with z hz
 have hl:=logPos hz
 simp only [Function.comp_apply,E,maxEqR hl.le,mul_pow,negMul]
 have hp:((ln z)^(1/10:ℝ))^10=ln z:=by
   rw [←rpNat,←rpMul hl.le];norm_num
 rw [hp]
 field_simp [κ_pos.ne']
lemma zzcr {A B s ℓ:ℝ} (hA:A=B+5) (hB:0≤B)
   (hs2:2≤ s) (hs25:s≤5/2) (hℓ:0<ℓ):
   (s-2*A/ℓ)/(s*ℓ)+B/(s*ℓ)^2≤1/ℓ-4/ℓ^2:=by
 have hs0:0<s:=by linarith only [hs2]
 have hkey:4*s^2≤2*A*s-B:=by
   have hmargin:2*A*s-B-4*s^2=
       B*(2*s-1)+2*s*(5-2*s):=by rw [hA];ring
   have hBterm:=mulNN hB (by linarith only [hs2]:(0:ℝ)≤2*s-1)
   have hsterm:=mulNN (by positivity:(0:ℝ)≤2*s)
     (by linarith only [hs25]:(0:ℝ)≤5-2*s)
   linarith only [hmargin,hBterm,hsterm]
 have hsaving:4/ℓ^2≤(2*A*s-B)/(s^2*ℓ^2):=by
   calc 4/ℓ^2=(4*s^2)/(s^2*ℓ^2):=by field_simp
     _≤(2*A*s-B)/(s^2*ℓ^2):=
         divMonoR hkey posR
 calc (s-2*A/ℓ)/(s*ℓ)+B/(s*ℓ)^2=
     1/ℓ-(2*A*s-B)/(s^2*ℓ^2):=by field_simp;ring
   _≤1/ℓ-4/ℓ^2:=sub_le_sub leRfl hsaving
lemma zz87 {c e ℓ:ℝ} (hℓ:0<ℓ) (he0:0≤e)
   (he:e*ℓ≤3*c):
   c/ℓ-4*c/ℓ^2≤(c-e)/ℓ*(1-1/ℓ):=by
 have herror:e/ℓ≤3*c/ℓ^2:=by
   calc e/ℓ=(e*ℓ)/ℓ^2:=by field_simp
     _≤3*c/ℓ^2:=divMonoR he (sqNN ℓ)
 have hremaining:0≤e/ℓ^2:=divNN he0 (sqNN ℓ)
 have hsplit:4*c/ℓ^2=c/ℓ^2+3*c/ℓ^2:=ringR
 calc c/ℓ-4*c/ℓ^2
     ≤c/ℓ-c/ℓ^2-e/ℓ+e/ℓ^2:=by
       linarith only [herror,hremaining,hsplit]
   _=(c-e)/ℓ*(1-1/ℓ):=by field_simp;ring
lemma zz8t:LinearSieveEstimate:=by
 obtain ⟨cR,hcR,CR,hR⟩:=R_asymp
 have hCR:0≤CR:=by
   have h2:=hR 2 leRfl
   exact nnMulNnL ((abs_nonneg _).trans h2) (E_pos 2)
 obtain ⟨c7,hc7,h4⟩:=theorem4 hcR hR
 set D:=(1+9*ln 3^21)^(15:ℝ) with hD
 have hD0:0≤D:=posR
 set B:=2*c7*D with hB
 have hB0:0≤B:=posR
 set A:=B+5 with hA
 set C0:=exp A with hC₀
 have hC₀0:0<C0:=expPos A
 clear_value D B A C0
 have hyz:Tends (fun z:ℝ=> C0*z^2) top top:=
   (tendsto_pow_atTop two_ne_zero).const_mul_atTop hC₀0
 have hev:∀ᶠ z:ℝ in top,2*A≤ln z∧2≤z∧CR*E z*ln z≤3*cR∧
     1<C0*z^2∧3≤xi (C0*z^2):=by
   refine (tendstoLogTop.eventually_ge_atTop (2*A)).and
     ((evGE 2).and ?_)
   refine (((lim_E_mul_log.const_mul CR).eventually
     (eventually_le_nhds (show CR*0<3*cR by linarith))).mono
       fun z hz=> by linarith).and ?_
   exact (hyz.eventually_gt_atTop 1).and ((lim_xi.comp hyz).eventually_ge_atTop 3)
 obtain ⟨z0,hz0⟩:=evTop.1 hev
 refine ⟨C0,1,C0,z0,one_pos,fun z hz=> ?_⟩
 obtain ⟨hlz,hz2,hpnt,hy₀,hxi⟩:=hz0 z hz
 set ℓ:=ln z with hℓ
 set y:=C0*z^2 with hy
 have hA5:5≤A:=arith
 have hℓ10:10≤ℓ:=arith
 have hℓ0:0<ℓ:=arith
 have hz1:1<z:=arith
 have hy0:0<y:=posR
 have hL:ln y=A+2*ℓ:=by
   rw [hy,logMul hC₀0.ne' posR,log_pow,hC₀,log_exp];push_cast;ring
 set s:=ln y/ℓ with hs
 have hsℓ:s*ℓ=ln y:=by rw [hs];field_simp
 have hs2:2≤ s:=by rw [hs,leDiv hℓ0];linarith
 have hs25:s≤5/2:=by rw [hs,divLe hℓ0];linarith
 have hzs:y^(1/s)=z:=zz86 hy0 hz1 (by rw [hL];positivity)
 clear_value s y ℓ
 have hL1:1≤ln y:=by rw [hL];linarith
 constructor
 ·
   set r:=#(primes z)+1
   have hfail:=(zz95 (z:=z) (r:=r) natAr y).1
   have hy1:1<y:=by
     have hz21:1<z^2:=narith
     have hC₀1:1≤C0:=by rw [hC₀];exact one_le_exp arith
     rw [hy];nlinarith
   have h4':=h4 r true y s hy1 (by simpa [sMin] using hs2) arith
   rw [hzs,hfail] at h4'
   have hf:fSieve s≤ s-3*ln (s-1):=by
     have:=zz7h s ⟨hs2,arith⟩
     have hs0:0<s:=arith
     rw [ge_iff_le,divLe hs0,sub_mul,div_mul_cancel₀ _ hs0.ne'] at this
     linarith
   have hlog:2*A/(3*ℓ)≤ln (s-1):=by
     have hx:s-1=1+A/ℓ:=by
       rw [hs,hL];field_simp;ring
     have hxA:A/ℓ≤1/2:=by rw [divLe hℓ0];linarith only [hlz]
     calc 2*A/(3*ℓ)=2*(A/ℓ)/3:=ringR
       _≤ln (s-1):=
           zz2k posR hxA (by linarith only [hx])
   have herr:c7*((r:ℝ)/(r+1))*delta s y*G true s≤B:=by
     have hδ:delta s y≤D:=hD ▸ zz9y (s:=s) arith arith hL1
     have hδ0:=delta_pos (by linarith:(1:ℝ)≤ s) y
     have hG:=G_le_two true s
     have hG0:=(G_pos true s).le
     have hφ:(r:ℝ)/(r+1)≤1:=by rw [div_le_one posR];linarith
     have hφ0:(0:ℝ)≤(r:ℝ)/(r+1):=posR
     calc c7*((r:ℝ)/(r+1))*delta s y*G true s≤c7*1*D*2:=by
           gcongr
       _=B:=by rw [hB];ring
   have hdef:R z-weightSum true y z≤cR/ℓ-4*cR/ℓ^2:=by
     refine h4'.trans ?_
     have hmain:Mval true s/ln y+c7*((r:ℝ)/(r+1))*delta s y*
         G true s/ln y^2≤(s-2*A/ℓ)/ln y+B/ln y^2:=by
       rw [Mval_true]
       have h3:3*(2*A/(3*ℓ))=2*A/ℓ:=by field_simp
       gcongr
       linarith only [hf,hlog,h3]
     have hfin:(s-2*A/ℓ)/ln y+B/ln y^2≤1/ℓ-4/ℓ^2:=by
       rw [← hsℓ]
       exact zzcr hA hB0 hs2 hs25 hℓ0
     calc cR*(Mval true s/ln y+c7*((r:ℝ)/(r+1))*delta s y*
           G true s/ln y^2)≤cR*(1/ℓ-4/ℓ^2):=by
           exact mulMonoL (hmain.trans hfin) hcR.le
       _=cR/ℓ-4*cR/ℓ^2:=ringR
   have hRz:(cR-CR*E z)/ℓ≤R z:=by
     rw [divLe hℓ0]
     have hRlower:=(abs_le.1 (hR z hz2)).1
     rw [← hℓ] at hRlower
     linarith only [hRlower]
   have h1:0≤1-1/ℓ:=by
     rw [subNn,div_le_one hℓ0];linarith
   calc R z-weightSum true y z≤cR/ℓ-4*cR/ℓ^2:=hdef
     _≤(cR-CR*E z)/ℓ*(1-1/ℓ):=
         zz87 hℓ0 (mulNN hCR (E_pos z).le) hpnt
     _≤R z*(1-1/ℓ):=mulMonoR hRz h1
 · have hy1:1<y:=hy₀
   simpa only [hzs] using Support.card_weights_le (lo:=true) hy1 (show 1≤ s by linarith)
end Sieve
end
section
namespace Rosser929
section
open Filter Set
open scoped Topology
private lemma zzaw:∀ (T:Set ℕ) (m:ℕ),0< m→
 (∀ n:ℕ,n+m∈T↔n∈T)→(T.HasPosDensity↔T.Nonempty):=by
 classical
 intro S period hperiod hp
 let p:ℕ→Prop:=fun n=> n∈S
 let count:=Nat.count p
 have shift (n:ℕ):Nat.count (fun k=> p (k+period)) n=count n:=by
   simp only [count,Nat.count_eq_card_filter_range]
   congr 1
   ext k
   simp [p,hp]
 have blocks (q r:ℕ):count (q*period+r)=q*count period+count r:=by
   induction q with
   | zero=> simp
   | succ q ih=>
     change Nat.count p ((q+1)*period+r)=_
     rw [Nat.succ_mul,add_right_comm,Nat.count_add',shift,ih,Nat.succ_mul,add_right_comm]
 let density:ℝ:=(period:ℝ)⁻¹*count period
 have hdensity:S.HasDensity density:=by
   have full:Tends (fun n:ℕ=> ((n/period:ℕ):ℝ)/n) top (𝓝 (period:ℝ)⁻¹):=by
     simpa only [Function.comp_def,← div_eq_inv_mul,Nat.floor_div_eq_div] using
       (tendsto_nat_floor_mul_div_atTop (a:=(period:ℝ)⁻¹) posR).comp
         tendstoNatTopTop
   have rest:Tends (fun n:ℕ=> (count (n % period):ℝ)/n) top (𝓝 0):=
     squeeze_zero (fun _=> by positivity)
       (fun _=> divMonoR (by exact_mod_cast Nat.count_le (p:=p)) posR)
       (tendsto_mod_div_atTop_nhds_zero_nat hperiod)
   have limit:=(full.mul_const (count period:ℝ)).add rest
   rw [addZero] at limit
   refine limit.congr fun n=> ?_
   have hcard:(S∩Iio n).ncard=count n:=by
     rw [show S∩Iio n=↑((Finset.range n).filter p) by ext k;simp [p,and_comm],
       ncard_coe_finset,← Nat.count_eq_card_filter_range]
   have hcount:count n=n/period*count period+count (n % period):=by
     simpa [Nat.div_add_mod,mulComm] using blocks (n/period) (n % period)
   simp only [partialDensity,inter_univ,univ_inter,ncard_Iio_nat,hcard,hcount,
     castAdd,Nat.cast_mul,add_div,div_mul_eq_mul_div]
 have hpos:0<density↔S.Nonempty:=by
   have hpR:0<(period:ℝ):=mod_cast hperiod
   have block_pos:0<count period↔∃ k<period,k∈S:=by
     simp [count,Nat.count_eq_card_filter_range,Finset.card_pos,Finset.Nonempty,p]
   dsimp only [density]
   rw [mul_pos_iff_of_pos_left (inv_pos.mpr hpR),Nat.cast_pos,block_pos]
   constructor
   · rintro ⟨k,-,hk⟩
     exact ⟨k,hk⟩
   · rintro ⟨n,hn⟩
     have per:Function.Periodic p period:=fun k=> propext (hp k)
     have hmod:=per.nat_mul (n/period) (n % period)
     change p (n % period+n/period*period)=p (n % period) at hmod
     rw [Nat.mod_add_div'] at hmod
     exact ⟨n % period,Nat.mod_lt n hperiod,Eq.mp hmod hn⟩
 constructor
 · rintro ⟨r,hr,hlim⟩
   exact hpos.mp (tendsto_nhds_unique hlim hdensity ▸ hr)
 · exact fun h=> ⟨density,hpos.mpr h,hdensity⟩
end
open Finset Filter Erdos929
lemma zzcb (x k n:ℕ):
   AllHaveSmallPrimeFactor x k (n+x.factorial)↔AllHaveSmallPrimeFactor x k n:=by
 have shift (p i:ℕ) (pr:p.Prime) (px:p≤x):
     p∣n+x.factorial+i↔p∣n+i:=by
   rw [Nat.add_right_comm]
   exact (Nat.dvd_add_iff_left (Nat.dvd_factorial pr.pos px)).symm
 constructor <;> intro h i hi <;> obtain ⟨p,pr,px,dvd⟩:=h i hi
 · exact ⟨p,pr,px,(shift p i pr px).mp dvd⟩
 · exact ⟨p,pr,px,(shift p i pr px).mpr dvd⟩
lemma least_witness (k:ℕ):∃ n,AllHaveSmallPrimeFactor (S k) k n:=by
 have equiv (x:ℕ):=zzaw {n | AllHaveSmallPrimeFactor x k n} x.factorial
   (Nat.factorial_pos _) (zzcb x k)
 have first:AllHaveSmallPrimeFactor (k+1) k 1:=by
   intro i hi
   obtain ⟨lo,up⟩:=memIcc.mp hi
   obtain ⟨p,pr,dv⟩:=Nat.exists_prime_and_dvd (show 1+i≠1 by omega)
   exact ⟨p,pr,by have:=Nat.le_of_dvd (show 0<1+i by omega) dv;omega,dv⟩
 let choices:={x:ℕ | {n:ℕ | AllHaveSmallPrimeFactor x k n}.HasPosDensity}
 have nonempty:choices.Nonempty:=⟨k+1,(equiv _).mpr ⟨1,first⟩⟩
 exact (equiv _).mp (Nat.sInf_mem nonempty)
end Rosser929
end
section
open Sieve Finset Filter Real Erdos929
private lemma zzcu:∃ D:ℝ,∀ᶠ z:ℝ in top,
   ∀ k n:ℕ,(∀ i∈Icc 1 k,∃ p:ℕ,p.Prime∧(p:ℝ)<z∧p∣n+i)→
     (k:ℝ)≤D*(z*ln z)^2:=by
 obtain ⟨Y,c,K,Z,hc,h⟩:=zz8t
 obtain ⟨b,hb,hb'⟩:=R_lower
 refine ⟨K/(b*c),?_⟩
 filter_upwards [evGE Z,evGE 2] with z hz hz2
 intro k n cover
 obtain ⟨hm,hn⟩:=h z hz
 have hl:0<ln z:=logPos arith
 have leM:b*c/ln z^2≤weightSum true (Y*z^2) z:=by
   have hh:=mulMonoR (hb' z hz2) (div_pos hc hl).le
   rw [div_mul_div_comm,←sq] at hh
   linarith only [hh,hm]
 have sieve:=zzcs (Y*z^2) (S:=primes z)
   (fun p hp=> zz00 hp) rfl ((n:ℤ)+1) k
 have hz':((range k).filter fun j:ℕ=> ∀ q∈primes z,¬ (q:ℤ)∣(n:ℤ)+1+j)=∅:=by
   apply filter_eq_empty_iff.mpr
   intro j hj hj'
   obtain ⟨p,hp,hz,hd⟩:=cover (j+1) (memIcc.mpr ⟨natAr,memRange.mp hj⟩)
   apply hj' p (mem_primes.mpr ⟨hp,hz⟩)
   convert Int.natCast_dvd_natCast.mpr hd using 1 <;> push_cast <;> ring
 change (k:ℝ)*R z*(_/R z)-_≤_ at sieve
 rw [mulAssoc,show R z*(weightSum true (Y*z^2) z/R z)=weightSum true (Y*z^2) z by field_simp [(R_pos z).ne'],hz',card_empty,Nat.cast_zero] at sieve
 have hk:(k:ℝ)*(b*c/ln z^2)≤K*z^2:=
   (mulMonoL leM k.cast_nonneg).trans (by linarith only [sieve,hn])
 rw [←mul_div_assoc,divLe (sq_pos_of_pos hl)] at hk
 rw [div_mul_eq_mul_div,leDiv (mul_pos hb hc)]
 linarith only [hk,show K*(z*ln z)^2=K*z^2*ln z^2 by ring]
private lemma finish:type_of% @Erdos929.erdos_929.variants.rosser:=by
 intro ε hε
 obtain ⟨D,hD⟩:=zzcu
 let a:ℝ:=1/2-ε
 have small (k:ℕ) (hk:1≤k):1≤Erdos929.S k:=by
   obtain ⟨n,h⟩:=Rosser929.least_witness k
   obtain ⟨p,hp,hle,-⟩:=h 1 (memIcc.mpr ⟨leRfl,hk⟩)
   exact hp.one_lt.le.trans hle
 rcases le_or_gt a 0 with ha|ha
 · filter_upwards [evGE 1] with k hk
   have hk':(1:ℝ)≤k:=mod_cast hk
   exact (rpow_le_one_of_one_le_of_nonpos hk' ha).trans (by exact_mod_cast small k hk)
 have hz:=(tendstoRpTop ha).comp tendstoNatTopTop
 have loglim:=(isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero
 have lim:=((loglim.const_mul a).pow 2).const_mul D
 have ev:∀ᶠ x:ℝ in top,D*(a*(ln x/x^ε))^2<1:=
   lim.eventually_lt_const numR
 filter_upwards [hz.eventually hD,tendstoNatTopTop.eventually ev,
   evGE 1] with k bound tiny hk
 change (k:ℝ)^a≤Erdos929.S k
 by_contra! bad
 obtain ⟨n,hn⟩:=Rosser929.least_witness k
 have cover:=bound k n fun i hi=> by
   obtain ⟨p,hp,hle,hd⟩:=hn i hi
   exact ⟨p,hp,(Nat.cast_le.mpr hle).trans_lt bad,hd⟩
 have pos:(0:ℝ)<k:=mod_cast hk
 simp only [Function.comp_apply] at cover
 rw [log_rpow pos] at cover
 have hε':=rpowPos pos ε
 have ident:(k:ℝ)^a*k^ε=√k:=by
   rw [←rpAdd pos,show a+ε=1/2 by dsimp [a];ring,sqrt_eq_rpow]
 have id':(k:ℝ)^a=√k/(k:ℝ)^ε:=(eq_div_iff hε'.ne').mpr ident
 rw [id'] at cover
 have eqn:D*(√(k:ℝ)/(k:ℝ)^ε*(a*ln k))^2=(k:ℝ)*(D*(a*(ln k/(k:ℝ)^ε))^2):=by
   rw [show √(k:ℝ)/(k:ℝ)^ε*(a*ln k)=√(k:ℝ)*(a*(ln k/(k:ℝ)^ε)) by ring,mul_pow,sq_sqrt pos.le]
   ring
 rw [eqn] at cover
 exact (not_lt_of_ge cover) (by simpa using mulLtMulPosL tiny pos)
end
end
theorem OMA.solution : type_of% @Erdos929.erdos_929.variants.rosser :=
 finish
