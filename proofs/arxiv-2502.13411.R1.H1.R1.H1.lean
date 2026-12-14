import OMAReductions.R_arxiv_2502_13411_R1_H1_R1
import Mathlib
namespace SogaH1
open MeasureTheory Set Filter Topology Function
open Real (exp)
abbrev Q:=ℝ
abbrev Z:=ℂ
abbrev NACG:=NormedAddCommGroup
abbrev NS:=NormedSpace
abbrev IPS:=InnerProductSpace
abbrev CS:=CompleteSpace
alias coC:=continuousOn_const
alias coI:=continuousOn_id
alias coF1:=continuousOn_fst
alias coS1:=continuousOn_snd
alias cId:=continuous_id
alias cCn:=continuous_const
alias cF:=continuous_fst
alias cS:=continuous_snd
alias cSv:=continuous_subtype_val
alias iicS:=Ioo_subset_Ico_self
alias iicC:=Ioo_subset_Icc_self
alias iCco:=Ico_subset_Icc_self
alias iCoc:=Ioc_subset_Icc_self
alias iIcc:=Icc_subset_Icc
alias ioO:=isOpen_Ioo
alias mNl:=mul_le_mul_of_nonneg_left
alias mNr:=mul_le_mul_of_nonneg_right
alias mLpL:=mul_lt_mul_of_pos_left
alias mLpR:=mul_lt_mul_of_pos_right
alias dNr:=div_le_div_of_nonneg_right
alias pL0:=pow_le_pow_left₀
alias aNn:=abs_nonneg
alias sqN:=sq_nonneg
alias nNn:=norm_nonneg
alias nAl:=norm_add_le
alias nSl:=norm_sub_le
alias uOl:=uIcc_of_le
alias uOcl:=uIoc_of_le
alias uSu:=uIcc_subset_uIcc
alias uSul:=uIcc_subset_uIcc_left
alias uSur:=uIcc_subset_uIcc_right
alias uSi:=uIcc_subset_Icc
alias lMu:=left_mem_uIcc
alias rMu:=right_mem_uIcc
alias iNn:=intervalIntegral.integral_nonneg
alias iCm:=intervalIntegral.integral_const_mul
alias iSm2:=intervalIntegral.integral_smul
alias iCg:=intervalIntegral.integral_congr
alias iCt:=intervalIntegral.integral_const
alias iSb:=intervalIntegral.integral_sub
alias iAd:=intervalIntegral.integral_add
alias iNg:=intervalIntegral.integral_neg
alias iOl:=intervalIntegral.integral_of_le
alias iCa:=intervalIntegral.integral_congr_ae
alias iSm:=intervalIntegral.integral_same
alias iMar:=intervalIntegral.integral_mono_ae_restrict
alias iHdR:=intervalIntegral.integral_hasDerivAt_right
alias cPi':=intervalIntegral.continuousOn_primitive_interval'
alias iiRp':=intervalIntegral.intervalIntegrable_rpow'
alias iCsl:=intervalIntegral.integral_comp_sub_left
alias iCmr:=intervalIntegral.integral_comp_mul_right
alias ftcI:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
alias ftcU:=intervalIntegral.integral_eq_sub_of_hasDerivAt
alias nIl:=intervalIntegral.norm_integral_le_integral_norm
alias nIc:=intervalIntegral.norm_integral_le_of_norm_le_const
alias nIca:=intervalIntegral.norm_integral_le_of_norm_le_const_ae
alias iSym:=intervalIntegral.integral_symm
alias iOr:=intervalIntegral.integral_ofReal
alias iMo:=intervalIntegral.integral_mono_on
alias iAa:=intervalIntegral.integral_add_adjacent_intervals
alias iiC:=intervalIntegrable_const
alias cmNc:=ContinuousMap.norm_coe_le_norm
alias cmNl:=ContinuousMap.norm_le
alias cmLt:=ContinuousMap.norm_lt_iff
alias cmEx:=ContinuousMap.ext
alias clmS:=ContinuousLinearMap.star_eq_adjoint
alias clmAl:=ContinuousLinearMap.adjoint_inner_left
alias clmAr:=ContinuousLinearMap.adjoint_inner_right
alias clmNr:=ContinuousLinearMap.norm_restrictScalars
alias mCo:=Metric.continuousOn_iff
alias mUc:=Metric.uniformContinuousOn_iff
alias mTn:=Metric.tendsto_nhds
alias mEn:=Metric.eventually_nhds_iff
alias mCw:=Metric.continuousWithinAt_iff
alias mCa:=Metric.continuousAt_iff
alias mCf:=Metric.continuous_iff
alias lpEx:=Lp.ext
alias lpAd:=Lp.coeFn_add
alias lpSb:=Lp.coeFn_sub
alias lpSm:=Lp.coeFn_smul
alias cRm:=Complex.ofReal_mul
alias cRs:=Complex.ofReal_sub
alias cCj:=Complex.conj_ofReal
alias rIa:=RCLike.inner_apply
alias pDe:=Prod.dist_eq
alias iCa2:=integral_congr_ae
alias mRr:=Measure.restrict_restrict
alias lLl:=lt_of_lt_of_le
alias lLt:=lt_of_le_of_lt
alias aOp:=abs_of_pos
alias aOn:=abs_of_nonneg
alias hdI:=hasDerivAt_id
alias hdI':=hasDerivAt_id'
alias hdWc:=hasDerivWithinAt_const
alias hdTs:=hasDerivAt_iff_tendsto_slope
alias slM:=slope_def_module
alias cd1:=contDiffOn_one_iff_derivWithin
alias cdS:=contDiffOn_succ_iff_derivWithin
alias uDc:=uniqueDiffOn_Icc
alias dvCa:=derivWithin_const_add
alias dvCg:=derivWithin_congr
alias mxL:=max_eq_left
alias mxR:=max_eq_right
alias sSm:=smul_smul
alias sSb:=smul_sub
alias sAd:=smul_add
alias nSm:=norm_smul
alias mAd:=map_add
alias mSb:=map_sub
alias mSm:=map_smul
alias mNg:=map_neg
alias aeR:=ae_restrict_iff'
alias evN:=eventually_nhdsWithin_iff
alias mSu:=measurableSet_uIoc
alias sZ:=sub_zero
alias oM:=one_mul
alias mO:=mul_one
alias sEm:=smul_eq_mul
alias zL1:=zero_le_one
alias lMl:=le_max_left
alias lMr:=le_max_right
alias mnL:=min_le_left
alias mnR:=min_le_right
alias aAl:=abs_add_le
alias aM:=abs_mul
alias mP:=mul_pow
alias sbP:=sub_pos
alias sbN:=sub_nonneg
alias hfP:=half_pos
alias sqP:=sq_pos_of_pos
alias aLa:=add_le_add
alias mLm:=mul_le_mul
alias lOt:=le_of_tendsto
alias nWl:=nhdsWithin_le_nhds
alias cvI:=convex_Icc
alias aRm:=ae_restrict_mem
alias mIo:=measurableSet_Ioo
alias mIc:=measurableSet_Ioc
alias iAc:=Ioo_ae_eq_Icc
alias iAo:=Ioo_ae_eq_Ioc
alias sLs:=Real.sqrt_le_sqrt
alias sNn:=Real.sqrt_nonneg
alias sqS:=Real.sq_sqrt
alias sSq:=Real.sqrt_sq
alias rNa:=Real.norm_eq_abs
alias rDe:=Real.dist_eq
alias rVol:=Real.volume_Ioc
alias eOrNt:=ENNReal.ofReal_ne_top
alias eP:=Real.exp_pos
alias sP:=Real.sqrt_pos
alias coExp:=Real.continuous_exp
alias coSq:=Real.continuous_sqrt
alias iRp:=integral_rpow
alias cMvt:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
alias mRc:=Measure.restrict_congr_set
alias iiIoc:=intervalIntegrable_iff_integrableOn_Ioc_of_le
alias tNw:=tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
alias eLo:=Real.exp_le_one_iff
alias eAd:=Real.exp_add
alias eNg:=Real.exp_neg
alias sEr:=Real.sqrt_eq_rpow
alias rPn:=Real.rpow_neg
alias cAt:=continuousAt_id
alias cAc:=continuousAt_const
alias mL0:=mul_nonneg
alias dL0:=div_nonneg
alias mZ:=mul_zero
alias zM:=zero_mul
alias zA:=zero_add
alias aZ:=add_zero
alias sS:=sub_self
alias dEn:=dist_eq_norm
alias mAs:=mul_assoc
alias iCn:=Icc_mem_nhds
alias cdC:=contDiffOn_const
alias smN:=self_mem_nhdsWithin
alias iCp:=isCompact_Icc
alias lNg:=lt_of_not_ge
alias cAg:=congrArg
alias eoCl:=EqOn.of_subset_closure
alias L2iO:=L2.inner_indicatorConstLp_one
alias mPs:=mul_pos
alias oSm:=one_smul
alias lMn:=lt_min
alias dPs:=dif_pos
alias lRf:=le_rfl
lemma udQ:UniqueDiffOn Q (Icc (0:Q) 1):=uDc (by norm_num:(0:Q)< 1)
lemma z1:(0:Q)<=1:=by norm_num
lemma pmR {α β:Type*} {s:Set α} {t u:Set β} (h:t⊆u):s×ˢt⊆s×ˢu:=prod_mono Subset.rfl h
noncomputable section
open Set Filter Topology
namespace ResolventHeat
def cut (g:Q->Q) (μ:Q):Q:=if μ<=0 then 0 else g μ
lemma kb {g:Q->Q} {μ:Q} (h:0< μ):cut g μ=g μ:=by simp[cut,not_le.mpr h]
lemma j0 {g:Q->Q} {μ:Q} (h:μ<=0):cut g μ=0:=by simp[cut,h]
lemma y59 {g:Q->Q} {C:Q} (l:ContinuousOn g (Ioi 0)) (m:∀ μ,0< μ->|g μ|<=C*μ):Continuous (cut g):=by
 rw[continuous_iff_continuousAt];intro d;rcases lt_trichotomy d 0 with h | h | h
 · have e:cut g =ᶠ[𝓝 d] λ _=>(0:Q):=by
    filter_upwards [Iio_mem_nhds h] with μ j
    exact j0 (le_of_lt j)
   exact cAc.congr e.symm
 · subst h
   have o:cut g 0=0:=j0 lRf;rw[ContinuousAt,o]
   have k:∀ μ,‖cut g μ‖<=|C| * |μ|:=by
    intro μ;rw[rNa]
    by_cases j:μ<=0
    · rw[j0 j,abs_zero]
      positivity
    · have i:0< μ:=lNg j
      rw[kb i]
      calc |g μ|<=C*μ:=m μ i
           _<=|C| * |μ|:=by
            rw[aOp i];exact mNr (le_abs_self C) i.le
   refine squeeze_zero_norm k ?_;have t:Tendsto (λ μ:Q=>|C| * |μ|) (𝓝 0) (𝓝 (|C| * |(0:Q)|)):=(cCn.mul continuous_abs).tendsto 0
   simpa using t
 · have e:cut g =ᶠ[𝓝 d] g:=by
    filter_upwards [Ioi_mem_nhds h] with μ j
    exact kb j
   exact (l.continuousAt (Ioi_mem_nhds h)).congr e.symm
def htS (t:Q):Q->Q:=cut (λ μ=>exp (-t/μ))
def gS (t:Q):Q->Q:=cut (λ μ=>exp (-t/μ)/μ)
lemma j10 {t μ:Q} (i:0< t) (d:0< μ):exp (-t/μ)<=μ/t:=by
 have e:0< t/μ:=div_pos i d;have h:=Real.add_one_le_exp (t/μ);have hpos:0< exp (t/μ):=eP _;rw[neg_div,eNg]
 calc (exp (t/μ))⁻¹<=(t/μ)⁻¹:=inv_anti₀ e (by linarith)
      _ = μ/t:=inv_div t μ
lemma qh {t μ:Q} (i:0< t) (d:0< μ):exp (-t/μ)<=2*μ^2/t^2:=by
 have e:0< t/μ:=div_pos i d;have h:=Real.quadratic_le_exp_of_nonneg e.le;have j:0< (t/μ)^2/2:=by positivity
 rw[neg_div,eNg]
 calc (exp (t/μ))⁻¹<=((t/μ)^2/2)⁻¹:=inv_anti₀ j (by nlinarith [e])
      _ = 2*μ^2/t^2:=by field_simp
lemma y4 {t:Q} (d:0< t):Continuous (htS t):=by
 refine y59 (C:=1/t) ?_ ?_
 · exact coExp.comp_continuousOn
    (coC.div coI (λ μ hμ=>ne_of_gt hμ))
 · intro μ hμ
   rw[aOp (eP _)]
   calc exp (-t/μ)<=μ/t:=j10 d hμ
        _ = 1/t*μ:=by ring
lemma zy {t:Q} (d:0< t):Continuous (gS t):=by
 refine y59 (C:=2/t^2) ?_ ?_
 · exact (coExp.comp_continuousOn
    (coC.div coI (λ μ hμ=>ne_of_gt hμ))).div coI
     (λ μ hμ=>ne_of_gt hμ)
 · intro μ hμ
   rw[aOp (div_pos (eP _) hμ)]
   calc exp (-t/μ)/μ<=(2*μ^2/t^2)/μ :=
          dNr (qh d hμ) hμ.le
        _ = 2/t^2*μ:=by field_simp
lemma z65 {t:Q} (e:0<=t) (μ:Q):|htS t μ|<=1:=by
 by_cases hμ:μ<=0
 · simp[htS,j0 hμ]
 · have d:0< μ:=lNg hμ
   simp only[htS,kb d];rw[aOp (eP _)];exact eLo.mpr (by rw[neg_div];exact neg_nonpos.mpr (dL0 e d.le))
lemma y84 {t:Q} (e:0< t) (μ:Q):|gS t μ|<=1/t:=by
 by_cases hμ:μ<=0
 · simp only[gS,j0 hμ,abs_zero]
   positivity
 · have d:0< μ:=lNg hμ
   simp only[gS,kb d];rw[aOp (div_pos (eP _) d)]
   calc exp (-t/μ)/μ<=(μ/t)/μ :=
          dNr (j10 e d) d.le
        _ = 1/t:=by field_simp
lemma y80 (t μ:Q):μ*gS t μ=htS t μ:=by
 by_cases hμ:μ<=0
 · simp[gS,htS,j0 hμ]
 · have d:0< μ:=lNg hμ
   simp only[gS,htS,kb d];field_simp
lemma j51 {t μ:Q} (e:0<=t) (d:0<=μ):|μ*htS t μ-μ|<=t:=by
 rcases d.eq_or_lt with h | h
 · subst h
   simpa using e
 · simp only[htS,kb h]
   have j:exp (-t/μ)<=1:=eLo.mpr (by rw[neg_div];exact neg_nonpos.mpr (dL0 e h.le))
   have i:1-t/μ<=exp (-t/μ):=by
    have:=Real.add_one_le_exp (-t/μ);rw[neg_div] at this ⊢;linarith
   have k:μ*(1-t/μ)=μ-t:=by field_simp
   rw[abs_le];constructor
   · nlinarith [mNl i h.le]
   · nlinarith [mNl j h.le]
variable {E:Type*} [NACG E] [IPS Z E] [CS E]
def heat (S:E →L[Z] E) (t:Q):E →L[Z] E:=cfc (htS t) S
def gen (S:E →L[Z] E) (t:Q):E →L[Z] E:=cfc (gS t) S
lemma j2 (S:E →L[Z] E) {t:Q} (d:0<=t):‖heat S t‖<=1:=norm_cfc_le zL1 (λ μ _=>by
  rw[rNa]
  exact z65 d μ)
lemma norm_gen_le (S:E →L[Z] E) {t:Q} (d:0< t):‖gen S t‖<=1/t:=norm_cfc_le (by positivity) (λ μ _=>by
  rw[rNa]
  exact y84 d μ)
lemma ya (S:E →L[Z] E) (h:IsSelfAdjoint S) {t:Q} (d:0< t):heat S t=S*gen S t:=by
 have e:htS t=λ μ=>id μ*gS t μ:=funext (λ μ=>(y80 t μ).symm)
 rw[heat,e,cfc_mul _ _ S cId.continuousOn (zy d).continuousOn,cfc_id Q S h];rfl
lemma y67 (S:E →L[Z] E) (h:IsSelfAdjoint S) (hpos:∀ μ∈spectrum Q S,0<=μ) {t:Q} (d:0< t):‖S*heat S t-S‖<=t:=by
 have j:cfc (λ μ=>id μ*htS t μ-id μ) S=cfc (λ μ=>id μ*htS t μ) S-cfc id S:=cfc_sub (λ μ=>id μ*htS t μ) id S (cId.continuousOn.mul (y4 d).continuousOn) cId.continuousOn
 have i:cfc (λ μ=>id μ*htS t μ) S=cfc id S*cfc (htS t) S:=cfc_mul id (htS t) S cId.continuousOn (y4 d).continuousOn
 have e:S*heat S t-S=cfc (λ μ=>id μ*htS t μ-id μ) S:=by
  rw[j,i,cfc_id Q S h];rfl
 rw[e]
 exact norm_cfc_le d.le (λ μ hμ=>by
  rw[rNa]
  exact j51 d.le (hpos μ hμ))
end ResolventHeat
noncomputable section
open MeasureTheory Set Filter Topology ComplexConjugate
open scoped InnerProductSpace ENNReal
namespace DiskOperator
section Abstract
open ResolventHeat
variable {E:Type*} [NACG E] [IPS Z E] [CS E]
lemma z39 (S:E →L[Z] E) (h:IsSelfAdjoint S) {t:Q} (d:0< t):heat S t=gen S t*S:=by
 have e:htS t=λ μ=>gS t μ*id μ :=
  funext (λ μ=>by rw[id,mul_comm,y80])
 rw[heat,e,cfc_mul _ _ S (zy d).continuousOn cId.continuousOn,cfc_id Q S h];rfl
end Abstract
section Curve
variable {α:Type*} [MeasurableSpace α] {μ:Measure α}
structure Curve (μ:Measure α) where
 e:α->Lp Z 2 μ
 N:α->Q
 memLp_N:MemLp N 2 μ
 le_N:∀ s,‖e s‖<=N s
 meas:∀ g:Lp Z 2 μ,AEStronglyMeasurable (λ s=>⟪e s,g⟫_ℂ) μ
namespace Curve
variable (c:Curve μ)
lemma norm_inner_le (g:Lp Z 2 μ) (s:α):‖⟪c.e s,g⟫_ℂ‖<=‖g‖*‖c.N s‖ :=
 calc ‖⟪c.e s,g⟫_ℂ‖<=‖c.e s‖*‖g‖:=norm_inner_le_norm _ _
      _<=‖c.N s‖*‖g‖:=mNr ((c.le_N s).trans (le_abs_self _)) (nNn _)
      _ = ‖g‖*‖c.N s‖:=mul_comm _ _
lemma memLp (g:Lp Z 2 μ):MemLp (λ s=>⟪c.e s,g⟫_ℂ) 2 μ:=c.memLp_N.of_le_mul (c.meas g) (ae_of_all _ (c.norm_inner_le g))
def lin:Lp Z 2 μ →ₗ[Z] Lp Z 2 μ where
 toFun g:=(c.memLp g).toLp _
 map_add' g h:=by
  rw[<-MemLp.toLp_add (c.memLp g) (c.memLp h)];exact MemLp.toLp_congr _ _ (ae_of_all _ λ s=>by simp[inner_add_right])
 map_smul' a g:=by
  rw[RingHom.id_apply,<-MemLp.toLp_const_smul a (c.memLp g)];exact MemLp.toLp_congr _ _ (ae_of_all _ λ s=>by simp[inner_smul_right])
def bound:Q:=(eLpNorm c.N 2 μ).toReal
lemma norm_lin_le (g:Lp Z 2 μ):‖c.lin g‖<=c.bound*‖g‖:=by
 show ‖(c.memLp g).toLp _‖<=_
 rw[Lp.norm_toLp];have h:=eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all μ (c.norm_inner_le g)) 2
 calc (eLpNorm (λ s=>⟪c.e s,g⟫_ℂ) 2 μ).toReal
      <=(ENNReal.ofReal ‖g‖*eLpNorm c.N 2 μ).toReal:=ENNReal.toReal_mono (ENNReal.mul_ne_top eOrNt c.memLp_N.eLpNorm_ne_top) h
      _ = c.bound*‖g‖:=by rw[ENNReal.toReal_mul,ENNReal.toReal_ofReal (nNn _),bound,mul_comm]
def op:Lp Z 2 μ →L[Z] Lp Z 2 μ:=c.lin.mkContinuous c.bound c.norm_lin_le
lemma op_ae (g:Lp Z 2 μ):c.op g =ᵐ[μ] λ s=>⟪c.e s,g⟫_ℂ:=(c.memLp g).coeFn_toLp
end Curve
end Curve
abbrev μq:Measure Q:=volume.restrict (Ioc (0:Q) 1)
abbrev H:Type:=Lp Z 2 μq
lemma j84:μq<=volume:=Measure.restrict_le_self
lemma y7 (g:H):Integrable (g:Q->Z) μq:=(Lp.memLp g).integrable one_le_two
def ind (s:Q):H:=indicatorConstLp 2 (mIc:MeasurableSet (Ioc (0:Q) s)) (measure_ne_top μq _) (1:Z)
lemma j30 (s:Q) (g:H):⟪ind s,g⟫_ℂ=∫ x in Ioc (0:Q) s,g x ∂μq:=L2iO _ _ g
lemma j46 {s:Q} (hs:0<=s):‖ind s‖<=√s:=by
 have d:μq.real (Ioc (0:Q) s)<=s:=by
  refine ENNReal.toReal_le_of_le_ofReal hs ?_
  calc μq (Ioc (0:Q) s)<=volume (Ioc (0:Q) s):=j84 _
       _ = ENNReal.ofReal s:=by rw[rVol,sZ]
 rw[ind,norm_indicatorConstLp (by norm_num) (by norm_num)]
 simp only[norm_one,oM,ENNReal.toReal_ofNat];rw[sEr];exact Real.rpow_le_rpow measureReal_nonneg d (by norm_num)
lemma z35 (g:H):Continuous λ s:Q=>∫ x in (0:Q)..s,g x ∂μq:=intervalIntegral.continuous_primitive (λ _ _=>(y7 g).intervalIntegrable) 0
lemma y73 (g:H) {s:Q} (hs:0<=s):‖∫ x in Ioc (0:Q) s,g x ∂μq‖<=√s*‖g‖:=by
 rw[<-j30];exact (norm_inner_le_norm _ _).trans (mNr (j46 hs) (nNn _))
def wt (s:Q):Q:=(2*√s)⁻¹
lemma z16 (s:Q):0<=wt s:=by unfold wt;positivity
lemma qc:Measurable wt:=(measurable_const.mul coSq.measurable).inv
lemma z58 (s:Q):wt s*√s<=1/2:=by
 unfold wt;rcases (sNn s).eq_or_lt with h | h
 · rw[<-h];norm_num
 · rw[mul_inv,mAs,inv_mul_cancel₀ h.ne'];norm_num
def k37:Curve μq where
 e s:=((wt s:Q):Z)•ind s
 N _:=1/2
 memLp_N:=memLp_const _
 le_N s:=by
  rw[nSm,Complex.norm_real,rNa,aOn (z16 s)];rcases le_or_gt 0 s with hs | hs
  · exact (mNl (j46 hs) (z16 s)).trans (z58 s)
  · have:wt s=0:=by simp[wt,Real.sqrt_eq_zero_of_nonpos hs.le]
    rw[this,zM];norm_num
 meas g:=by
  have e:(λ s=>⟪((wt s:Q):Z)•ind s,g⟫_ℂ)=λ s=>((wt s:Q):Z)*∫ x in (0:Q)..s,g x ∂μq:=by
   funext s;rw[inner_smul_left,cCj,j30];rcases le_or_gt 0 s with hs | hs
   · rw[iOl hs]
   · have:wt s=0:=by simp[wt,Real.sqrt_eq_zero_of_nonpos hs.le]
     simp[this]
  rw[e];exact ((Complex.measurable_ofReal.comp qc).mul (z35 g).measurable).aestronglyMeasurable
def A:H →L[Z] H:=k37.op
lemma j56 (g:H):A g =ᵐ[μq] λ s=>((wt s:Q):Z)*∫ x in Ioc (0:Q) s,g x ∂μq:=by
 filter_upwards [k37.op_ae g] with s hs
 rw[A,hs]
 show ⟪((wt s:Q):Z)•ind s,g⟫_ℂ=_
 rw[inner_smul_left,cCj,j30]
def one:H:=indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μq _) (1:Z)
lemma y68 (g:H):⟪one,g⟫_ℂ=∫ x,g x ∂μq:=by rw[one,L2iO,Measure.restrict_univ]
lemma norm_one:‖one‖=1:=by
 rw[one,norm_indicatorConstLp (by norm_num) (by norm_num)]
 simp[measureReal_def]
lemma z19:⟪one,one⟫_ℂ=1:=by rw[inner_self_eq_norm_sq_to_K,norm_one];norm_num
def Pc:H →L[Z] H:=(innerSL Z one).smulRight one
def P:H →L[Z] H:=1-Pc
lemma w7 (g:H):Pc g=⟪one,g⟫_ℂ•one:=rfl
lemma qn (g:H):P g=g-⟪one,g⟫_ℂ•one:=rfl
lemma k48:Pc one=one:=by rw[w7,z19,oSm]
lemma k15:P one=0:=by rw[qn,z19,oSm,sS]
lemma y69:Pc*Pc=Pc:=by
 ext1 g
 show Pc (Pc g)=Pc g
 rw[w7 g,mSm,k48]
lemma j62:P*Pc=0:=by
 ext1 g
 show P (Pc g)=0
 rw[w7 g,mSm,k15,smul_zero]
lemma z85:IsSelfAdjoint Pc:=by
 rw[ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric];intro x y
 show ⟪Pc x,y⟫_ℂ=⟪x,Pc y⟫_ℂ
 rw[w7,w7,inner_smul_left,inner_smul_right,inner_conj_symm,mul_comm]
lemma yh:IsSelfAdjoint P:=(IsSelfAdjoint.one _).sub z85
def B:H →L[Z] H:=A*P
def S:H →L[Z] H:=star B*B
lemma zn:IsSelfAdjoint S:=IsSelfAdjoint.star_mul_self B
lemma k34:(0:H →L[Z] H)<=S:=star_mul_self_nonneg B
lemma z74:∀ μ∈spectrum Q S,0<=μ:=λ _ hμ=>spectrum_nonneg_of_nonneg k34 hμ
lemma k47 (g h:H):⟪S g,h⟫_ℂ=⟪B g,B h⟫_ℂ:=by
 show ⟪(star B) (B g),h⟫_ℂ=_
 rw[clmS,clmAl]
lemma j76:S*Pc=0:=by rw[S,B,mAs,mAs,j62,mZ,mZ]
lemma k39:Pc*S=0:=by
 have h:=cAg star j76;rwa [star_mul,z85.star_eq,zn.star_eq,star_zero] at h
open ResolventHeat
lemma kg {t:Q} (d:0< t):heat S t=gen S t*S:=z39 S zn d
lemma j43 {t:Q} (d:0< t):heat S t*Pc=0:=by rw[kg d,mAs,j76,mZ]
lemma z25 {t:Q} (d:0< t):Pc*heat S t=0:=by rw[ya S zn d,<-mAs,k39,zM]
def E (t:Q):H →L[Z] H:=Pc+heat S t
lemma z64 {t:Q} (d:0< t):‖S*heat S t-S‖<=t:=y67 S zn z74 d
end DiskOperator
noncomputable section
open MeasureTheory Set Filter Topology ComplexConjugate
open scoped InnerProductSpace ENNReal
namespace DiskOperator
lemma j90 (g:H):MemLp (λ x=>((‖g x‖:Q):Z)) 2 μq:=(Lp.memLp g).norm.ofReal
def k38 (g:H):H:=(j90 g).toLp _
lemma k45 (g:H):k38 g =ᵐ[μq] λ x=>((‖g x‖:Q):Z):=(j90 g).coeFn_toLp
lemma k33 (g:H):‖k38 g‖=‖g‖:=by
 rw[k38,Lp.norm_toLp,Lp.norm_def];congr 1;exact eLpNorm_congr_norm_ae (ae_of_all _ λ x=>by simp)
lemma w5 (g:H) {s:Q} (hs:0<=s):∫ x in Ioc (0:Q) s,‖g x‖ ∂μq<=√s*‖g‖:=by
 have h:=y73 (k38 g) hs;rw[k33] at h;have e:∫ x in Ioc (0:Q) s,k38 g x ∂μq=((∫ x in Ioc (0:Q) s,‖g x‖ ∂μq:Q):Z):=by exact (iCa2 (ae_restrict_of_ae (k45 g))).trans integral_ofReal
 rw[e,Complex.norm_real,rNa] at h;exact (le_abs_self _).trans h
def tri:Set (Q × Q):={z | 0< z.2/\z.2<=z.1}
lemma j29:MeasurableSet tri:=(measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_fst)
def y53 (g m:H) (z:Q × Q):Z:=tri.indicator (λ z:Q × Q=>((wt z.1:Q):Z)*conj (g z.2)*m z.1) z
lemma y35 (g m:H):Measurable (y53 g m):=by
 have e:Measurable (g:Q->Z):=(Lp.stronglyMeasurable g).measurable;have d:Measurable (m:Q->Z):=(Lp.stronglyMeasurable m).measurable;refine Measurable.indicator ?_ j29;exact (((Complex.measurable_ofReal.comp qc).comp measurable_fst).mul (Complex.continuous_conj.measurable.comp (e.comp measurable_snd))).mul (d.comp measurable_fst)
lemma j33 (g m:H) (s:Q):(λ p=>y53 g m (s,p))=(Ioc (0:Q) s).indicator (λ p=>((wt s:Q):Z)*conj (g p)*m s):=by
 funext p
 by_cases hp:p∈Ioc (0:Q) s
 · have:((s,p):Q × Q)∈tri:=hp
   rw[y53,indicator_of_mem this,indicator_of_mem hp]
 · have:((s,p):Q × Q) ∉ tri:=hp
   rw[y53,indicator_of_notMem this,indicator_of_notMem hp]
lemma k27 (g m:H) {p:Q} (d:0< p):(λ s=>y53 g m (s,p))=(Ici p).indicator (λ s=>((wt s:Q):Z)*conj (g p)*m s):=by
 funext s
 by_cases hs:s∈Ici p
 · have:((s,p):Q × Q)∈tri:=⟨d,hs⟩
   rw[y53,indicator_of_mem this,indicator_of_mem hs]
 · have:((s,p):Q × Q) ∉ tri:=λ h=>hs h.2
   rw[y53,indicator_of_notMem this,indicator_of_notMem hs]
lemma y97 (g m:H) (s:Q):∫ p,y53 g m (s,p) ∂μq=conj (((wt s:Q):Z)*∫ x in Ioc (0:Q) s,g x ∂μq)*m s:=by rw[j33,integral_indicator mIc,integral_mul_const,integral_const_mul,integral_conj,map_mul,cCj]
lemma z56 (g m:H) (s:Q):∫ p,‖y53 g m (s,p)‖ ∂μq<=1/2*‖g‖*‖m s‖:=by
 have e:(λ p=>‖y53 g m (s,p)‖)=(Ioc (0:Q) s).indicator (λ p=>wt s*‖g p‖*‖m s‖):=by
  funext p
  have h:y53 g m (s,p)=(Ioc (0:Q) s).indicator (λ p=>((wt s:Q):Z)*conj (g p)*m s) p :=
   congrFun (j33 g m s) p
  rw[h]
  by_cases hp:p∈Ioc (0:Q) s
  · rw[indicator_of_mem hp,indicator_of_mem hp,norm_mul,norm_mul,Complex.norm_real,rNa,aOn (z16 s),RCLike.norm_conj]
  · rw[indicator_of_notMem hp,indicator_of_notMem hp,norm_zero]
 rw[e,integral_indicator mIc,integral_mul_const,integral_const_mul];rcases le_or_gt 0 s with hs | hs
 · calc wt s*(∫ p in Ioc (0:Q) s,‖g p‖ ∂μq)*‖m s‖
        <=wt s*(√s*‖g‖)*‖m s‖:=mNr
           (mNl (w5 g hs) (z16 s)) (nNn _)
        _ = wt s*√s*‖g‖*‖m s‖:=by ring
        _<=1/2*‖g‖*‖m s‖:=mNr
           (mNr (z58 s) (nNn _)) (nNn _)
 · have d:wt s=0:=by simp[wt,Real.sqrt_eq_zero_of_nonpos hs.le]
   rw[d,zM,zM];positivity
lemma y31 (g m:H):Integrable (y53 g m) (μq.prod μq):=by
 rw[integrable_prod_iff (y35 g m).aestronglyMeasurable];constructor
 · refine ae_of_all _ λ s=>?_
   rw[j33];refine Integrable.indicator ?_ mIc;have d:Integrable (λ p=>conj (g p)) μq:=(y7 g).norm.mono' (Complex.continuous_conj.measurable.comp (Lp.stronglyMeasurable g).measurable).aestronglyMeasurable (ae_of_all _ λ p=>by simp)
   exact (d.const_mul _).mul_const _
 · refine Integrable.mono' ((y7 m).norm.const_mul (1/2*‖g‖)) ?_
    (ae_of_all _ λ s=>?_)
   · exact (y35 g m).aestronglyMeasurable.norm.integral_prod_right'
   · rw[rNa,aOn (integral_nonneg λ p=>nNn _)]
     exact z56 g m s
def kx (m:H) (p:Q):Z:=∫ s in Ici p,((wt s:Q):Z)*m s ∂μq
lemma z36 (g m:H) {p:Q} (d:0< p):∫ s,y53 g m (s,p) ∂μq=conj (g p)*kx m p:=by
 rw[k27 g m d,integral_indicator measurableSet_Ici,kx,<-integral_const_mul];congr 1;funext s;ring
lemma k42 (g m:H):⟪A g,m⟫_ℂ=∫ p,conj (g p)*kx m p ∂μq:=by
 have h:⟪A g,m⟫_ℂ=∫ s,∫ p,y53 g m (s,p) ∂μq ∂μq:=by
  rw[L2.inner_def];refine iCa2 ?_
  filter_upwards [j56 g] with s hs
  rw[y97,rIa,hs];exact mul_comm _ _
 have e:∫ s,∫ p,y53 g m (s,p) ∂μq ∂μq=∫ p,∫ s,y53 g m (s,p) ∂μq ∂μq:=integral_integral_swap (f:=λ s p=>y53 g m (s,p)) (y31 g m)
 rw[h,e];refine iCa2 ?_
 filter_upwards [aRm mIc] with p d
 exact z36 g m d.1
lemma y20:(one:Q->Z) =ᵐ[μq] λ _=>(1:Z):=by
 have h:=indicatorConstLp_coeFn (p:=2) (μ:=μq) (hs:=MeasurableSet.univ) (hμs:=measure_ne_top μq _) (c:=(1:Z));simpa [one] using h
lemma j18 (m:H):Integrable (kx m) μq:=by
 have h:=(y31 one m).integral_prod_right;refine h.congr ?_
 filter_upwards [aRm mIc,y20] with p d e
 rw[z36 one m d.1,e,map_one,oM]
lemma y14 (m:H):(ContinuousLinearMap.adjoint A m:Q->Z) =ᵐ[μq] kx m:=by
 refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (y7 _) (j18 m) λ T hT _=>?_
 have d:μq T≠∞:=measure_ne_top _ _;have h:=k42 (indicatorConstLp 2 hT d (1:Z)) m;rw[<-clmAr,L2iO] at h;rw[h,<-integral_indicator hT];refine iCa2 ?_
 filter_upwards [indicatorConstLp_coeFn (p:=2) (μ:=μq) (hs:=hT) (hμs:=d)
  (c:=(1:Z))] with p hp
 rw[hp]
 by_cases hpT:p∈T
 · rw[indicator_of_mem hpT,indicator_of_mem hpT,map_one,oM]
 · rw[indicator_of_notMem hpT,indicator_of_notMem hpT,map_zero,zM]
lemma j37 {s:Q} (hs:0<=s):wt s*wt s=(4*s)⁻¹:=by
 unfold wt;rw[<-mul_inv];congr 1;nlinarith [Real.mul_self_sqrt hs]
lemma j73 (g:H):(ContinuousLinearMap.adjoint A (A g):Q->Z) =ᵐ[μq] λ p=>∫ s in Ici p,(((4*s)⁻¹:Q):Z)*∫ x in Ioc (0:Q) s,g x ∂μq ∂μq:=by
 filter_upwards [y14 (A g)] with p e
 rw[e,kx];refine iCa2 (ae_restrict_of_ae ?_)
 filter_upwards [j56 g,aRm mIc] with s hs d
 rw[hs,<-mAs,<-cRm,j37 d.1.le]
lemma k44 (g:H):S g=P (ContinuousLinearMap.adjoint A (A (P g))):=by
 show (star (A*P)) ((A*P) g)=_
 rw[star_mul,yh.star_eq,clmS];rfl
end DiskOperator
end
end
end
namespace SogaRadial
open Set Function Filter Topology MeasureTheory Metric
noncomputable section
abbrev Q1:Set Q:=Icc (0:Q) 1
abbrev Qo:Set Q:=Ioo (0:Q) 1
def d1 (g:Q->Q) (q:Q):Q:=derivWithin g Q1 q
def d2 (g:Q->Q) (q:Q):Q:=derivWithin (d1 g) Q1 q
def L1 (g:Q->Q) (q:Q):Q:=4*(q*d2 g q+d1 g q)
def C21_1D (I J:Set Q) (g:Q->Q->Q):Prop:=ContinuousOn (uncurry g) (Q1×ˢJ)/\(∀ t∈I,ContDiffOn Q 2 (g · t) Q1)/\ContinuousOn (λ p:Q × Q=>d1 (g · p.2) p.1) (Q1×ˢI)/\ContinuousOn (λ p:Q × Q=>d2 (g · p.2) p.1) (Q1×ˢI)/\(∀ q∈Q1,ContDiffOn Q 1 (g q) I)/\ContinuousOn (λ p:Q × Q=>deriv (g p.1) p.2) (Q1×ˢI)
lemma ws {g:Q->Q} (h:ContDiffOn Q 1 g Q1) {q:Q} (e:q∈Qo):HasDerivAt g (d1 g q) q:=by
 have d:Q1∈𝓝 q:=iCn e.1 e.2;have i:DifferentiableAt Q g q:=(h.contDiffAt d).differentiableAt (by norm_num)
 rw[show d1 g q=deriv g q from derivWithin_of_mem_nhds d];exact i.hasDerivAt
end
end SogaRadial
abbrev CQ:=C(SogaRadial.Q1,Q)
namespace SogaBridge
open MeasureTheory Set Filter Topology ComplexConjugate
open scoped InnerProductSpace ENNReal
open ResolventHeat DiskOperator SogaRadial
noncomputable section
section AbstractNorms
variable {E:Type*} [NACG E] [IPS Z E] [CS E]
lemma wq (T:E →L[Z] E) {t:Q}:IsSelfAdjoint (gen T t):=IsSelfAdjoint.cfc
lemma z82 (T:E →L[Z] E) (e:IsSelfAdjoint T) {t:Q} (d:0< t):gen T t*T*gen T t=cfc (λ μ=>htS t μ*gS t μ) T:=by
 have h:gen T t*T=heat T t:=(z39 T e d).symm
 rw[h,heat,gen,<-cfc_mul (htS t) (gS t) T
  (y4 d).continuousOn (zy d).continuousOn]
lemma z83 (K:E →L[Z] E) {t:Q} (j:0< t):‖gen (star K*K) t*star K‖<=1/√t:=by
 set T:=star K*K
 have m:IsSelfAdjoint T:=IsSelfAdjoint.star_mul_self K;have e:star (gen T t*star K)=K*gen T t:=by rw[star_mul,star_star,(wq T).star_eq]
 have k:‖gen T t*star K‖^2=‖(gen T t*star K)*star (gen T t*star K)‖:=by rw[CStarRing.norm_self_mul_star,sq]
 have h:(gen T t*star K)*star (gen T t*star K)=gen T t*T*gen T t:=by
  rw[e];simp only[T,mAs]
 have l:‖gen T t*T*gen T t‖<=1/t:=by
  rw[z82 T m j];refine norm_cfc_le (by positivity) (λ μ _=>?_)
  rw[rNa,aM]
  calc |htS t μ| * |gS t μ|
       <=1*(1/t):=mLm (z65 j.le μ) (y84 j μ) (aNn _) zL1
       _ = 1/t:=oM _
 rw[h] at k
 have d:‖gen T t*star K‖^2<=(1/√t)^2:=by
  rw[div_pow,one_pow,sqS j.le];linarith
 have i:0<=1/√t:=by positivity
 calc ‖gen T t*star K‖=√(‖gen T t*star K‖^2):=(sSq (nNn _)).symm
      _<=√((1/√t)^2):=sLs d
      _ = 1/√t:=sSq i
lemma y77 (K:E →L[Z] E) {t:Q} (k:0< t):‖K*gen (star K*K) t‖<=1/√t:=by
 set T:=star K*K
 have d:star (K*gen T t)=gen T t*star K:=by rw[star_mul,(wq T).star_eq]
 have i:‖K*gen T t‖^2=‖star (K*gen T t)*(K*gen T t)‖:=by rw[CStarRing.norm_star_mul_self,sq]
 have h:‖gen T t*star K‖^2=‖(gen T t*star K)*star (gen T t*star K)‖:=by rw[CStarRing.norm_self_mul_star,sq]
 have e:star (K*gen T t)*(K*gen T t)=(gen T t*star K)*star (gen T t*star K):=by rw[d,star_mul,star_star,(wq T).star_eq]
 have j:‖K*gen T t‖=‖gen T t*star K‖:=by
  calc ‖K*gen T t‖=√(‖K*gen T t‖^2):=(sSq (nNn _)).symm
       _ = √(‖gen T t*star K‖^2):=by rw[i,e,<-h]
       _ = ‖gen T t*star K‖:=sSq (nNn _)
 rw[j];exact z83 K k
end AbstractNorms
lemma vd {t:Q} (d:0< t):‖B*gen S t‖<=1/√t:=y77 B d
lemma j23 {f:Q->Q} (h:ContinuousOn f Q1):MemLp (λ q:Q=>((f q:Q):Z)) 2 μq:=by
 obtain ⟨M,hM⟩:=iCp.exists_bound_of_continuousOn h;have d:AEStronglyMeasurable (λ q:Q=>((f q:Q):Z)) μq:=(Complex.continuous_ofReal.comp_continuousOn h).aestronglyMeasurable measurableSet_Icc |>.mono_measure (Measure.restrict_mono iCoc lRf)
 refine MemLp.of_bound d M ?_
 filter_upwards [aRm mIc] with q e
 simpa [Complex.norm_real] using hM q ⟨e.1.le,e.2⟩
def oR (f:Q->Q) (d:ContinuousOn f Q1):H:=(j23 d).toLp _
lemma z8 {f:Q->Q} (d:ContinuousOn f Q1):(oR f d:Q->Z) =ᵐ[μq] λ q=>((f q:Q):Z):=(j23 d).coeFn_toLp
lemma vq {f g:Q->Q} (h:ContinuousOn f Q1) (e:ContinuousOn g Q1) (d:∀ q∈Ioc (0:Q) 1,f q=g q):oR f h=oR g e:=by
 apply lpEx
 filter_upwards [z8 h,z8 e,aRm mIc] with q k j i
 rw[k,j,d q i]
lemma ofReal_add {f g:Q->Q} (h:ContinuousOn f Q1) (e:ContinuousOn g Q1):oR (λ q=>f q+g q) (h.add e)=oR f h+oR g e:=by
 apply lpEx
 filter_upwards [z8 (f:=λ q=>f q+g q) (h.add e),z8 h,z8 e,lpAd (oR f h) (oR g e)] with q j k i d
 rw[d,Pi.add_apply,j,k,i,Complex.ofReal_add]
lemma z60 {f g:Q->Q} (h:ContinuousOn f Q1) (e:ContinuousOn g Q1):oR (λ q=>f q-g q) (h.sub e)=oR f h-oR g e:=by
 apply lpEx
 filter_upwards [z8 (f:=λ q=>f q-g q) (h.sub e),z8 h,z8 e,lpSb (oR f h) (oR g e)] with q j k i d
 rw[d,Pi.sub_apply,j,k,i,cRs]
lemma k16 (c:Q) {f:Q->Q} (d:ContinuousOn f Q1):oR (λ q=>c*f q) (coC.mul d)=(c:Z)•oR f d:=by
 apply lpEx
 filter_upwards [z8 (f:=λ q=>c*f q) (coC.mul d),z8 d,lpSm (c:Z) (oR f d)] with q i h e
 rw[e,Pi.smul_apply,sEm,i,h,cRm]
lemma k11 (c:Q):oR (λ _=>c) coC=(c:Z)•one:=by
 apply lpEx
 filter_upwards [z8 (f:=λ _=>c) coC,y20,lpSm (c:Z) one] with q e h d
 rw[d,Pi.smul_apply,sEm,e,h,mO]
lemma jr {f:Q->Q}:∫ q,f q ∂μq=∫ q in (0:Q)..1,f q:=by rw[iOl z1]
lemma z67 {f:Q->Q} (d:ContinuousOn f Q1):‖oR f d‖^2=∫ q in (0:Q)..1,f q^2:=by
 have h:=inner_self_eq_norm_sq_to_K (𝕜:=Z) (oR f d)
 have j:⟪oR f d,oR f d⟫_ℂ=((∫ q in (0:Q)..1,f q^2:Q):Z):=by
  rw[L2.inner_def]
  have e:(λ q=>⟪(oR f d:Q->Z) q,(oR f d:Q->Z) q⟫_ℂ) =ᵐ[μq] λ q=>((f q^2:Q):Z):=by
   filter_upwards [z8 d] with q i
   rw[i,rIa,cCj,<-cRm,sq]
  rw[iCa2 e];exact integral_ofReal.trans (cAg Complex.ofReal jr)
 rw[j] at h;exact Complex.ofReal_inj.mp (by simpa using h.symm)
lemma wb {f:Q->Q} (d:ContinuousOn f Q1):⟪one,oR f d⟫_ℂ=((∫ q in (0:Q)..1,f q:Q):Z):=by
 rw[y68,iCa2 (z8 d)];exact integral_ofReal.trans (cAg Complex.ofReal jr)
lemma qs {f:Q->Q} (k:ContDiffOn Q 1 f Q1) :
  let e:ContinuousOn (λ q=>-2*√q*d1 f q) Q1:=(coC.mul coSq.continuousOn).mul ((show ContDiffOn Q 0 (d1 f) Q1 from k.derivWithin (udQ) (by norm_num)).continuousOn)
  P (oR f k.continuousOn)=star B (oR (λ q=>-2*√q*d1 f q) e):=by
 intro e;have r:ContinuousOn (d1 f) Q1:=(show ContDiffOn Q 0 (d1 f) Q1 from k.derivWithin (udQ) (by norm_num)).continuousOn
 have i:star B=P*ContinuousLinearMap.adjoint A:=by rw[B,star_mul,yh.star_eq,clmS]
 rw[i]
 show P (oR f k.continuousOn)=P (ContinuousLinearMap.adjoint A (oR (λ q=>-2*√q*d1 f q) e))
 have t:ContinuousLinearMap.adjoint A (oR (λ q=>-2*√q*d1 f q) e)=oR (λ q=>f q-f 1) (k.continuousOn.sub coC):=by
  apply lpEx
  filter_upwards [y14 (oR (λ q=>-2*√q*d1 f q) e),z8 (f:=λ q=>f q-f 1) (k.continuousOn.sub coC),aRm mIc] with p hp u d
  rw[hp,u,kx]
  have j:(λ s=>((wt s:Q):Z)*(oR (λ q=>-2*√q*d1 f q) e:Q->Z) s) =ᵐ[μq.restrict (Ici p)] λ s=>((-d1 f s:Q):Z):=by
   filter_upwards [ae_restrict_of_ae (z8 e),aRm measurableSet_Ici,ae_restrict_of_ae (aRm mIc)] with s hs z o
   rw[hs,<-cRm];congr 1;have w:√s≠0:=(sP.mpr o.1).ne';unfold wt;field_simp
  rw[iCa2 j];rw[show (∫ s in Ici p,((-d1 f s:Q):Z) ∂μq)=((∫ s in Ici p,(-d1 f s) ∂μq:Q):Z) from integral_ofReal];congr 1
  have l:μq.restrict (Ici p)=volume.restrict (Ioc p 1):=by
   rw[mRr measurableSet_Ici]
   have m:Ici p ∩ Ioc (0:Q) 1=Icc p 1:=by
    ext s;simp only[mem_inter_iff,mem_Ici,mem_Ioc,mem_Icc];exact ⟨λ ⟨h1,_,h3⟩=>⟨h1,h3⟩,λ ⟨h1,u⟩=>⟨h1,d.1.trans_le h1,u⟩⟩
   rw[m];exact mRc Ioc_ae_eq_Icc.symm
  rw[l,<-iOl d.2,iNg];have h:Icc p 1⊆Q1:=λ s hs=>⟨d.1.le.trans hs.1,hs.2⟩
  have v:=ftcI d.2 (k.continuousOn.mono h) (λ s hs=>ws k ⟨d.1.trans hs.1,hs.2⟩) ((r.mono h).intervalIntegrable_of_Icc d.2)
  linarith
 rw[t,z60 k.continuousOn coC,mSb,k11,mSm,k15,smul_zero,sZ]
lemma vm {W:Q->Q} (z:ContDiffOn Q 2 W Q1) (a1:d1 W 1=0) :
  let j:ContinuousOn (d1 W) Q1:=(show ContDiffOn Q 1 (d1 W) Q1 from z.derivWithin (udQ) (by norm_num)).continuousOn
  let w:ContinuousOn (d2 W) Q1:=(show ContDiffOn Q 0 (d2 W) Q1 from (show ContDiffOn Q 1 (d1 W) Q1 from z.derivWithin (udQ) (by norm_num)).derivWithin (udQ) (by norm_num)).continuousOn
  let cL:ContinuousOn (λ q=>-L1 W q) Q1:=(coC.mul ((coI.mul w).add j)).neg
  S (oR (λ q=>-L1 W q) cL)=P (oR W z.continuousOn):=by
 intro j w cL;have a2:ContDiffOn Q 1 W Q1:=z.of_le (by norm_num)
 have u:ContDiffOn Q 1 (d1 W) Q1:=z.derivWithin (udQ) (by norm_num)
 have e:∀ s∈Q1,(∫ x in (0:Q)..s,(-L1 W x))=-4*s*d1 W s:=by
  intro s hs;have k:Icc 0 s⊆Q1:=λ x hx=>⟨hx.1,hx.2.trans hs.2⟩
  have t:∀ x∈Ioo 0 s,HasDerivAt (λ r=>-4*r*d1 W r) (-L1 W x) x:=by
   intro x hx;have m:x∈Qo:=⟨hx.1,hx.2.trans_le hs.2⟩;exact (((hdI x).const_mul (-4)).mul (ws u m)).congr_deriv (by simp only[id_eq,L1,d2,d1];ring)
  have o:=ftcI hs.1 (((coC.mul coI).mul j).mono k) t ((cL.mono k).intervalIntegrable_of_Icc hs.1);simpa using o
 have h:P (oR (λ q=>-L1 W q) cL)=oR (λ q=>-L1 W q) cL:=by
  rw[qn,wb,e 1 ⟨by norm_num,lRf⟩,a1]
  simp
 have v:ContinuousOn (λ q=>-2*√q*d1 W q) Q1:=(coC.mul coSq.continuousOn).mul j
 have hB:B (oR (λ q=>-L1 W q) cL)=oR (λ q=>-2*√q*d1 W q) v:=by
  show A (P (oR (λ q=>-L1 W q) cL))=_
  rw[h];apply lpEx
  filter_upwards [j56 (oR (λ q=>-L1 W q) cL),z8 v,aRm mIc] with s hs h2 d
  rw[hs,h2];have l:μq.restrict (Ioc (0:Q) s)=volume.restrict (Ioc (0:Q) s):=by rw[mRr mIc,inter_eq_left.mpr (Ioc_subset_Ioc_right d.2)]
  have i:∫ x in Ioc (0:Q) s,(oR (λ q=>-L1 W q) cL:Q->Z) x ∂μq=((∫ x in (0:Q)..s,(-L1 W x):Q):Z):=by
   calc ∫ x in Ioc (0:Q) s,(oR (λ q=>-L1 W q) cL:Q->Z) x ∂μq
        =∫ x in Ioc (0:Q) s,((-L1 W x:Q):Z) ∂μq:=iCa2 (ae_restrict_of_ae (z8 cL))
        _ = ((∫ x in Ioc (0:Q) s,(-L1 W x) ∂μq:Q):Z):=integral_ofReal
        _ = ((∫ x in (0:Q)..s,(-L1 W x):Q):Z):=by congr 1;rw[l,<-iOl d.1.le]
  rw[i,e s ⟨d.1.le,d.2⟩,<-cRm];congr 1;have a3:√s≠0:=(sP.mpr d.1).ne';have a0:√s^2=s:=sqS d.1.le;unfold wt;field_simp;rw[a0];ring
 show star B (B (oR (λ q=>-L1 W q) cL))=_
 rw[hB];exact (qs a2).symm
lemma y26 {x:Q} (h:|x|<=1/2):|exp x-1-x|<=x^2:=by
 have e:=Real.exp_bound (x:=x) (n:=2) (by linarith [aNn x]) (by norm_num)
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,Nat.factorial_zero,Nat.factorial_one,pow_zero,pow_one,div_one,zA,Nat.cast_one,Nat.factorial_two] at e;have d:exp x-(1+x)=exp x-1-x:=by ring
 rw[<-d]
 calc |exp x-(1+x)|<=|x|^2*((2+1:ℕ)/(2*2)):=by
        simpa using e
      _<=x^2:=by rw[sq_abs];norm_num;nlinarith [sqN x]
lemma y64 {t s:Q} (ht:0< t) (hs:t/2< s) (a3:s≠t) (μ:Q):|(s-t)⁻¹*(htS s μ-htS t μ)+gS t μ|<=(80/t^2)*|s-t|:=by
 have q:s-t≠0:=sub_ne_zero.mpr a3;have a0:|s-t|≠0:=abs_ne_zero.mpr q
 by_cases hμ:μ<=0
 · simp only[htS,gS,j0 hμ,sS,mZ,aZ,abs_zero]
   positivity
 · have d:0< μ:=lNg hμ
   simp only[htS,gS,kb d]
   set r:=-(s-t)/μ
   by_cases hr:|r|<=1/2
   · have h:(s-t)⁻¹*(exp (-s/μ)-exp (-t/μ))+exp (-t/μ)/μ=(s-t)⁻¹*exp (-t/μ)*(exp r-1-r):=by
      have v:exp (-s/μ)=exp (-t/μ)*exp r:=by rw[<-eAd];congr 1;dsimp[r];field_simp;ring
      rw[v];dsimp[r];field_simp;ring
     rw[h,aM,aM,abs_inv,aOp (eP _)]
     have l:|exp r-1-r|<=(s-t)^2/μ^2:=by
      have:=y26 hr;have z:r^2=(s-t)^2/μ^2:=by dsimp[r];ring
      linarith
     have j:=qh ht d;have w:|s-t|⁻¹*exp (-t/μ)*|exp r-1-r|<=|s-t|⁻¹*(2*μ^2/t^2)*((s-t)^2/μ^2):=mLm (mNl j (by positivity)) l (aNn _) (by positivity)
     have k:|s-t|⁻¹*(2*μ^2/t^2)*((s-t)^2/μ^2)=(2/t^2)*|s-t|:=by
      have ha:(s-t)^2=|s-t|^2:=(sq_abs _).symm;rw[ha];field_simp
     have a1:(2/t^2)*|s-t|<=(80/t^2)*|s-t|:=by gcongr;norm_num
     linarith
   · push Not at hr
     have e:μ< 2*|s-t|:=by
      dsimp[r] at hr;rw[abs_div,abs_neg,aOp d,lt_div_iff₀ d] at hr;linarith
     have a2:0< t/2:=hfP ht
     have u:exp (-s/μ)<=8*μ^2/t^2:=by
      have h1:exp (-s/μ)<=exp (-(t/2)/μ):=Real.exp_le_exp.mpr (by
       rw[neg_div,neg_div,neg_le_neg_iff]
       exact dNr hs.le d.le)
      have h2:=qh a2 d;have h3:2*μ^2/(t/2)^2=8*μ^2/t^2:=by field_simp;ring
      linarith
     have i:exp (-t/μ)<=8*μ^2/t^2:=by
      have h2:=qh ht d;have h3:2*μ^2/t^2<=8*μ^2/t^2:=by gcongr;norm_num
      linarith
     have m:|(s-t)⁻¹*(exp (-s/μ)-exp (-t/μ))+exp (-t/μ)/μ|<=|s-t|⁻¹*(exp (-s/μ)+exp (-t/μ))+exp (-t/μ)/μ:=by
      calc |(s-t)⁻¹*(exp (-s/μ)-exp (-t/μ))+exp (-t/μ)/μ|
           <=|(s-t)⁻¹*(exp (-s/μ)-exp (-t/μ))|+|exp (-t/μ)/μ|:=aAl _ _
           _ = |s-t|⁻¹*|exp (-s/μ)-exp (-t/μ)|+exp (-t/μ)/μ:=by rw[aM,abs_inv,aOp (div_pos (eP _) d)]
           _<=|s-t|⁻¹*(exp (-s/μ)+exp (-t/μ))+exp (-t/μ)/μ:=by
             have hd:|exp (-s/μ)-exp (-t/μ)|<=exp (-s/μ)+exp (-t/μ):=by rw[abs_le];constructor <;> linarith [eP (-s/μ),eP (-t/μ)]
             gcongr
     have a6:μ^2<=4*|s-t|^2:=by
      have:=pL0 d.le e.le 2;linarith [show (2*|s-t|)^2=4*|s-t|^2 by ring]
     have hA:|s-t|⁻¹*(exp (-s/μ)+exp (-t/μ))<=(64/t^2)*|s-t|:=by
      have o:exp (-s/μ)+exp (-t/μ)<=16*μ^2/t^2:=(aLa u i).trans (by rw[show 8*μ^2/t^2+8*μ^2/t^2=16*μ^2/t^2 by ring])
      have a4:16*μ^2/t^2<=64*|s-t|^2/t^2:=dNr (by linarith) (by positivity)
      have a7:=mNl (o.trans a4) (inv_nonneg.mpr (aNn (s-t)));have k:|s-t|⁻¹*(64*|s-t|^2/t^2)=(64/t^2)*|s-t|:=by field_simp
      linarith
     have hB:exp (-t/μ)/μ<=(16/t^2)*|s-t|:=by
      calc exp (-t/μ)/μ
           <=(8*μ^2/t^2)/μ:=dNr i d.le
           _ = (8/t^2)*μ:=by field_simp
           _<=(8/t^2)*(2*|s-t|):=mNl e.le (by positivity)
           _ = (16/t^2)*|s-t|:=by ring
     calc |(s-t)⁻¹*(exp (-s/μ)-exp (-t/μ))+exp (-t/μ)/μ|
          <=(64/t^2)*|s-t|+(16/t^2)*|s-t|:=by linarith [m,hA,hB]
          _ = (80/t^2)*|s-t|:=by ring
lemma y74 {E:Type*} [NACG E] [IPS Z E] [CS E] (T:E →L[Z] E) {t:Q} (k:0< t):HasDerivAt (heat T) (-gen T t) t:=by
 rw[hdTs];rw[mTn];intro ε w;let M:Q:=80/t^2;have hM:0< M:=by dsimp[M];positivity
 let δ:Q:=min (t/2) (ε/(2*M));have r:0< δ:=lMn (hfP k) (by positivity)
 filter_upwards [nWl (Metric.ball_mem_nhds t r),smN] with s e i
 have o:|s-t| < δ:=by simpa [Metric.mem_ball,rDe] using e
 have d:|s-t| < t/2:=lLl o (mnL _ _);have h:t/2< s:=by rw[abs_lt] at d;linarith
 have j:0< s:=by linarith
 rw[slM,dEn];let v:Q->Q:=λ μ=>(s-t)⁻¹*(htS s μ-htS t μ)+gS t μ
 have m:(s-t)⁻¹•(heat T s-heat T t)-(-gen T t)=cfc v T:=by
  have l:heat T s-heat T t=cfc (λ μ=>htS s μ-htS t μ) T:=by
   rw[heat,heat,<-cfc_sub (htS s) (htS t) T
    (y4 j).continuousOn (y4 k).continuousOn]
  have u:(s-t)⁻¹•cfc (λ μ=>htS s μ-htS t μ) T=cfc (λ μ=>(s-t)⁻¹*(htS s μ-htS t μ)) T:=by
   rw[<-cfc_smul (s-t)⁻¹ (λ μ=>htS s μ-htS t μ) T
    ((y4 j).sub (y4 k)).continuousOn]
   rfl
  rw[sub_neg_eq_add,l,u,gen,<-cfc_add (f:=λ μ=>(s-t)⁻¹*(htS s μ-htS t μ)) (g:=gS t) (a:=T)
    (cCn.mul ((y4 j).sub (y4 k))).continuousOn
    (zy k).continuousOn]
 rw[m]
 have q:‖cfc v T‖<=M*|s-t|:=norm_cfc_le (by positivity) (λ μ _=>by
   rw[rNa]
   exact y64 k h i μ)
 have z:M*|s-t| < ε/2:=by
  have h1:|s-t| < ε/(2*M):=lLl o (mnR _ _);have h2:=mLpL h1 hM;have h3:M*(ε/(2*M))=ε/2:=by field_simp
  linarith
 linarith
lemma zs {t:Q} (d:0< t):HasDerivAt (heat S) (-gen S t) t:=y74 S d
lemma z34 (h:H):Tendsto (λ t=>heat S t (S h)) (𝓝[>] 0) (𝓝 (S h)):=by
 rw[mTn];intro ε k
 filter_upwards [Ioo_mem_nhdsGT (show (0:Q)< ε/(‖h‖+1) by positivity)] with t e
 rw[dEn]
 have d:heat S t (S h)-S h=(S*heat S t-S) h:=by
  have l:S*heat S t=heat S t*S :=
   calc S*heat S t=S*(gen S t*S):=by rw[kg e.1]
        _ = (S*gen S t)*S:=(mAs _ _ _).symm
        _ = heat S t*S:=by rw[<-ya S zn e.1]
  change heat S t (S h)-S h=S (heat S t h)-S h;rw[show heat S t (S h)=(heat S t*S) h from rfl,<-l];rfl
 rw[d];have j:‖(S*heat S t-S) h‖<=t*‖h‖:=((S*heat S t-S).le_opNorm h).trans (mNr (z64 e.1) (nNn h))
 have i:t*‖h‖< ε:=by
  calc t*‖h‖<=t*(‖h‖+1):=by nlinarith [e.1]
       _< (ε/(‖h‖+1))*(‖h‖+1):=mLpR e.2 (by positivity)
       _ = ε:=by field_simp
 exact j.trans_lt i
end
end SogaBridge
namespace SogaDuhamel
open MeasureTheory Set Function Filter Topology ComplexConjugate
open scoped InnerProductSpace ENNReal Classical
open ResolventHeat DiskOperator SogaRadial SogaBridge
noncomputable section
lemma j36 {z:H} (d3:S z=0) (d4:P z=z):z=0:=by
 have d5:B z=0:=by
  have h0:⟪S z,z⟫_ℂ=0:=by rw[d3,inner_zero_left]
  rw[k47] at h0
  have b3:‖B z‖^2=0:=by
   have hi:=inner_self_eq_norm_sq_to_K (𝕜:=Z) (B z);rw[h0] at hi;exact Complex.ofReal_inj.mp (by simpa using hi.symm)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp b3)
 have d6:A z=0:=by
  have:B z=A (P z):=rfl;rw[d4] at this;rw[<-this,d5]
 have t:∀ᵐ s ∂μq,(∫ x in (0:Q)..s,(z:Q->Z) x ∂μq)=0:=by
  filter_upwards [j56 z,Lp.coeFn_zero Z 2 μq,aRm mIc] with s hs c5 a8
  rw[d6] at hs;have h0:(0:Z)=((wt s:Q):Z)*∫ x in Ioc (0:Q) s,(z:Q->Z) x ∂μq:=by simpa only [c5,Pi.zero_apply] using hs
  have c6:((wt s:Q):Z)≠0:=Complex.ofReal_ne_zero.mpr (by unfold wt;exact inv_ne_zero (mul_ne_zero (by norm_num) (sP.mpr a8.1).ne'))
  have c4:∫ x in Ioc (0:Q) s,(z:Q->Z) x ∂μq=0:=(mul_eq_zero.mp h0.symm).resolve_left c6;rwa [iOl a8.1.le]
 have d:∀ s∈Q1,(∫ x in (0:Q)..s,(z:Q->Z) x ∂μq)=0:=by
  have b5:ContinuousOn (λ s=>∫ x in (0:Q)..s,(z:Q->Z) x ∂μq) Q1:=(z35 z).continuousOn
  have a4:EqOn (λ r=>∫ x in (0:Q)..r,(z:Q->Z) x ∂μq) (λ _=>(0:Z)) (Ioo (0:Q) 1):=by
   intro s hs
   by_contra hne
   have hpos:0< ‖∫ x in (0:Q)..s,(z:Q->Z) x ∂μq‖:=norm_pos_iff.mpr hne;have b2:IsOpen {r:Q | 0< ‖∫ x in (0:Q)..r,(z:Q->Z) x ∂μq‖}:=isOpen_lt cCn (z35 z).norm;obtain ⟨δ,d8,b6⟩:=Metric.isOpen_iff.mp b2 s hpos;let a:=max (0:Q) (s-δ/2);let b:=min (1:Q) (s+δ/2)
   have d0:a< b:=by
    dsimp[a,b];exact lMn (max_lt (by norm_num) (by linarith [hs.2])) (max_lt (by linarith [hs.1]) (by linarith))
   have o:Ioo a b⊆Ioc (0:Q) 1:=λ r hr=>⟨lLt (lMl _ _) hr.1,le_trans hr.2.le (mnL _ _)⟩
   have k:Ioo a b⊆Metric.ball s δ:=λ r hr=>by
    rw[Metric.mem_ball,rDe,abs_lt];have i:s-δ/2< r:=lLt (lMr _ _) hr.1;have h2:r< s+δ/2:=lLl hr.2 (mnR _ _);exact ⟨by linarith,by linarith⟩
   have u:0< μq (Ioo a b):=by
    rw[Measure.restrict_apply mIo,inter_eq_left.mpr o,Real.volume_Ioo];exact ENNReal.ofReal_pos.mpr (sbP.mpr d0)
   have m:μq (Ioo a b)=0:=by
    refine measure_mono_null (λ r hr=>?_) t
    exact λ c8=>(norm_pos_iff.mp (b6 (k hr))) c8
   exact u.ne' m
  have c9:closure (Ioo (0:Q) 1)=Q1:=closure_Ioo (by norm_num:(0:Q)≠1)
  exact λ s hs=>a4.of_subset_closure b5 coC iicC c9.ge hs
 have b0:∀ (g:Q->Q),ContDiff Q (⊤:ℕ∞) g->HasCompactSupport g->∫ x,g x•(z:Q->Z) x ∂μq=0:=by
  intro g hg _;have a7:ContDiff Q 1 g:=hg.of_le (WithTop.coe_le_coe.mpr le_top);have a6:Continuous (deriv g):=a7.continuous_deriv (by norm_num)
  have c7:∀ x∈Ioc (0:Q) 1,g x=g 1-∫ s in Ioc x 1,deriv g s:=by
   intro x hx;have c0:=ftcU (λ s _=>(a7.differentiable (by norm_num) s).hasDerivAt) (a6.intervalIntegrable x 1)
   rw[iOl hx.2] at c0;linarith
  have a3:Integrable (λ x=>g x•(z:Q->Z) x) μq:=by
   obtain ⟨M,hM⟩:=iCp.exists_bound_of_continuousOn a7.continuous.continuousOn;refine (y7 z).norm.const_mul M |>.mono' ?_ ?_
   · exact (a7.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable z))
   · filter_upwards [aRm mIc] with x hx
     rw[nSm];exact mNr (hM x ⟨hx.1.le,hx.2⟩) (nNn _)
  let K (p:Q × Q):Z:=({q:Q × Q | q.1< q.2}).indicator (λ q=>deriv g q.2•(z:Q->Z) q.1) p
  have j:AEStronglyMeasurable K (μq.prod μq):=by
   refine AEStronglyMeasurable.indicator ?_ (measurableSet_lt measurable_fst measurable_snd);exact (a6.measurable.comp measurable_snd).aestronglyMeasurable.smul ((Lp.stronglyMeasurable z).measurable.comp measurable_fst).aestronglyMeasurable
  have a5:Integrable K (μq.prod μq):=by
   obtain ⟨M,hM⟩:=(iCp (a:=(0:Q)) (b:=1)).exists_bound_of_continuousOn a6.continuousOn;have e0:0<=M:=le_trans (nNn (deriv g 0)) (hM (0:Q) ⟨lRf,by norm_num⟩)
   have v:∀ x,(λ s=>K (x,s))=(Ioi x).indicator (λ s=>deriv g s•(z:Q->Z) x):=λ x=>by ext s;by_cases h:x< s <;> simp[K,h]
   have e:∀ x,Integrable (λ s=>K (x,s)) μq:=by
    intro x;rw[v x];refine (integrable_const (M*‖(z:Q->Z) x‖)).mono' ?_ ?_
    · exact (a6.aestronglyMeasurable.smul aestronglyMeasurable_const).indicator measurableSet_Ioi
    · filter_upwards [aRm mIc] with s hs
      by_cases hlt:s∈Ioi x
      · rw[indicator_of_mem hlt,nSm]
        exact mNr (hM s ⟨hs.1.le,hs.2⟩) (nNn _)
      · rw[indicator_of_notMem hlt,norm_zero];positivity
   rw[integrable_prod_iff j];refine ⟨ae_of_all _ e,?_⟩;refine ((y7 z).norm.const_mul M).mono' j.norm.integral_prod_right' ?_
   filter_upwards [aRm mIc] with x _
   rw[rNa,aOn (integral_nonneg (λ _=>nNn _))]
   have d9:∫ s,‖K (x,s)‖ ∂μq<=∫ _:Q,(M*‖(z:Q->Z) x‖) ∂μq:=by
    refine integral_mono_ae (e x).norm (integrable_const _) ?_
    filter_upwards [aRm mIc] with s hs
    rw[show K (x,s)=(Ioi x).indicator (λ s=>deriv g s•(z:Q->Z) x) s from congrFun (v x) s]
    by_cases hlt:s∈Ioi x
    · rw[indicator_of_mem hlt,nSm]
      exact mNr (hM s ⟨hs.1.le,hs.2⟩) (nNn _)
    · rw[indicator_of_notMem hlt,norm_zero];positivity
   have c2:∫ _:Q,(M*‖(z:Q->Z) x‖) ∂μq=M*‖(z:Q->Z) x‖:=by simp[μq,measureReal_def]
   linarith
  have l:∫ x,(∫ s,K (x,s) ∂μq) ∂μq=∫ s,(∫ x,K (x,s) ∂μq) ∂μq:=integral_integral_swap a5
  have b1:∫ s,(∫ x,K (x,s) ∂μq) ∂μq=0:=by
   refine integral_eq_zero_of_ae ?_
   filter_upwards [aRm mIc] with s hs
   have a0:(λ x=>K (x,s))=(Iio s).indicator (λ x=>deriv g s•(z:Q->Z) x):=by ext x;by_cases h:x< s <;> simp[K,h]
   rw[a0,integral_indicator measurableSet_Iio,integral_smul]
   have w:μq.restrict (Iio s)=μq.restrict (Ioc 0 s):=by
    rw[mRr measurableSet_Iio,mRr mIc]
    have i:Iio s ∩ Ioc (0:Q) 1=Ioo 0 s:=by
     ext x;simp only[mem_inter_iff,mem_Iio,mem_Ioc,mem_Ioo];exact ⟨λ ⟨i,h2,_⟩=>⟨h2,i⟩,λ ⟨i,h2⟩=>⟨h2,i,h2.le.trans hs.2⟩⟩
    have h2:Ioc (0:Q) s ∩ Ioc (0:Q) 1=Ioc 0 s:=inter_eq_left.mpr (Ioc_subset_Ioc_right hs.2);rw[i,h2];exact mRc iAo
   rw[w,<-iOl hs.1.le,d s ⟨hs.1.le,hs.2⟩,smul_zero];rfl
  have b9:∫ x,(∫ s,K (x,s) ∂μq) ∂μq=∫ x,(g 1-g x)•(z:Q->Z) x ∂μq:=by
   refine iCa2 ?_
   filter_upwards [aRm mIc] with x hx
   have a0:(λ s=>K (x,s))=(Ioi x).indicator (λ s=>deriv g s•(z:Q->Z) x):=by ext s;by_cases h:x< s <;> simp[K,h]
   rw[a0,integral_indicator measurableSet_Ioi,integral_smul_const]
   have w:μq.restrict (Ioi x)=volume.restrict (Ioc x 1):=by
    rw[mRr measurableSet_Ioi]
    have i:Ioi x ∩ Ioc (0:Q) 1=Ioc x 1:=by
     ext s;simp only[mem_inter_iff,mem_Ioi,mem_Ioc];exact ⟨λ ⟨i,_,h3⟩=>⟨i,h3⟩,λ ⟨i,h2⟩=>⟨i,hx.1.trans i,h2⟩⟩
    rw[i]
   rw[w];congr 1;linarith [c7 x hx]
  have a9:∫ x,(z:Q->Z) x ∂μq=0:=by
   have i:=d 1 ⟨by norm_num,lRf⟩
   rw[iOl z1] at i;simpa [μq,mRr mIc] using i
  have a2:∫ x,(g 1-g x)•(z:Q->Z) x ∂μq=g 1•(∫ x,(z:Q->Z) x ∂μq)-∫ x,g x•(z:Q->Z) x ∂μq:=by
   have b8:(λ x=>(g 1-g x)•(z:Q->Z) x)=λ x=>g 1•(z:Q->Z) x-g x•(z:Q->Z) x:=by ext x;rw[sub_smul]
   have b4:Integrable (λ x=>g 1•(z:Q->Z) x) μq:=(y7 z).smul (g 1)
   rw[b8,integral_sub b4 a3,integral_smul]
  rw[b9,a2,a9,smul_zero,zero_sub] at l;rw[b1] at l;exact neg_eq_zero.mp l
 have c1:(z:Q->Z) =ᵐ[μq] 0:=ae_eq_zero_of_integral_contDiff_smul_eq_zero (y7 z).locallyIntegrable b0;apply lpEx
 filter_upwards [c1,Lp.coeFn_zero Z 2 μq] with x i h2
 rw[i,h2]
lemma ww (g:H):Tendsto (λ t=>heat S t g) (𝓝[>] 0) (𝓝 (P g)):=by
 have d:P g∈closure (Set.range (S:H->H)):=by
  let K:Submodule Z H:=LinearMap.range (S.toLinearMap)
  have k:P g∈K.topologicalClosure:=by
   rw[<-Submodule.orthogonal_orthogonal K.topologicalClosure];rw[Submodule.mem_orthogonal];intro y hy;have e:∀ x:H,⟪S x,y⟫_ℂ=0:=λ x=>(Submodule.mem_orthogonal K.topologicalClosure y).mp hy (S x) (Submodule.le_topologicalClosure K ⟨x,rfl⟩)
   have u:S y=0:=by
    have o:⟪S y,S y⟫_ℂ=0:=by
     have q:=ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp zn (S y) y;exact q.symm.trans (e (S y))
    have m:‖S y‖^2=0:=by
     have hi:=inner_self_eq_norm_sq_to_K (𝕜:=Z) (S y);rw[o] at hi;exact Complex.ofReal_inj.mp (by simpa using hi.symm)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp m)
   have w:P y=0:=by
    apply j36
    · have v:S*P=S:=by rw[P,mul_sub,mO,j76,sZ]
      have o:=cAg (λ T:H →L[Z] H=>T y) v
      exact o.trans u
    · have z:P*P=P :=
       calc P*P=P*(1-Pc):=rfl
            _ = P-P*Pc:=by rw[mul_sub,mO]
            _ = P:=by rw[j62,sZ]
      exact cAg (λ T:H →L[Z] H=>T y) z
   have l:=ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp yh y g;exact l.symm.trans (by show ⟪P y,g⟫_ℂ=0;rw[w,inner_zero_left])
  exact k
 rw[mTn];intro ε a1;rw[Metric.mem_closure_iff] at d;obtain ⟨y,⟨h,rfl⟩,hdist⟩:=d (ε/3) (by positivity)
 have j:=z34 h;rw[mTn] at j
 filter_upwards [j (ε/3) (by positivity),smN] with t ht r
 rw[dEn] at ht hdist ⊢
 have i:heat S t g=heat S t (P g):=by
  have o:heat S t*P=heat S t:=by rw[P,mul_sub,mO,j43 r,sZ]
  exact (cAg (λ T:H →L[Z] H=>T g) o).symm
 rw[i]
 have o:‖heat S t (P g)-heat S t (S h)‖<=‖P g-S h‖:=by
  rw[<-mSb];exact ((heat S t).le_opNorm _).trans (by simpa using mNr (j2 S r.le) (nNn _))
 calc ‖heat S t (P g)-P g‖
      =‖(heat S t (P g)-heat S t (S h))+(heat S t (S h)-S h)+(S h-P g)‖:=by abel_nf
      _<=‖heat S t (P g)-heat S t (S h)‖+‖heat S t (S h)-S h‖+‖S h-P g‖:=(nAl _ _).trans (aLa (nAl _ _) lRf)
      _<=‖P g-S h‖+‖heat S t (S h)-S h‖+‖P g-S h‖:=by rw[norm_sub_rev (S h) (P g)];linarith
      _< ε/3+ε/3+ε/3:=by linarith
      _ = ε:=by ring
end
end SogaDuhamel
namespace SogaAgmon
open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal InnerProductSpace
open ResolventHeat DiskOperator SogaRadial SogaBridge SogaDuhamel
noncomputable section
lemma mA {a b:Q} (d:Ioc a b⊆Ioc (0:Q) 1):μq.restrict (Ioc a b)=volume.restrict (Ioc a b):=by
 change (volume.restrict (Ioc (0:Q) 1)).restrict (Ioc a b)=volume.restrict (Ioc a b);rw[mRr mIc,Set.inter_eq_left.mpr d]
def potS (g:H) (p:Q):Z:=∫ s in Ici p,(((4*s)⁻¹:Q):Z)*∫ x in Ioc (0:Q) s,(P g:Q->Z) x ∂μq ∂μq
lemma vh (g:H) {s:Q} (hs:s∈Ioc (0:Q) 1):‖(((4*s)⁻¹:Q):Z)*∫ x in Ioc (0:Q) s,(P g:Q->Z) x ∂μq‖<=(1/4)*‖g‖*s^(-(1/2:Q)):=by
 have d:0< s:=hs.1;rw[norm_mul,Complex.norm_real,rNa,aOp (inv_pos.mpr (by positivity))]
 have t:‖∫ x in Ioc (0:Q) s,(P g:Q->Z) x ∂μq‖<=∫ x in Ioc (0:Q) s,‖(P g:Q->Z) x‖ ∂μq:=norm_integral_le_integral_norm _;have r:∫ x in Ioc (0:Q) s,‖(P g:Q->Z) x‖ ∂μq<=√s*‖P g‖:=w5 (P g) d.le
 have q:‖P g‖<=‖g‖:=by
  have k:‖P g‖^2<=‖g‖^2:=by
   have l:‖g‖^2=‖P g‖^2+‖Pc g‖^2:=by
    have j:g=P g+Pc g:=by rw[qn,w7];abel
    have e:⟪P g,Pc g⟫_ℂ=0:=by rw[w7,inner_smul_right,<-clmAr,<-clmS,yh.star_eq,k15,inner_zero_right,mZ]
    have:=norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P g) (Pc g) e;simp only[<-sq] at this;rwa [<-j] at this
   nlinarith [sqN ‖Pc g‖]
  nlinarith [nNn (P g),nNn g]
 have o:(4*s)⁻¹*(√s*‖g‖)=(1/4)*‖g‖*s^(-(1/2:Q)):=by
  have k:√s=s^(1/2:Q):=sEr s;rw[k,rPn d.le,inv_eq_one_div,inv_eq_one_div];have i:s^(1/2:Q)*s^(1/2:Q)=s:=by rw[<-Real.rpow_add d];norm_num
  have h:(s^(1/2:Q))^2=s:=by rw[sq,i]
  have m:s^(1/2:Q)≠0:=(Real.rpow_pos_of_pos d _).ne';field_simp[d.ne',m];rw[h]
 calc (4*s)⁻¹*‖∫ x in Ioc (0:Q) s,(P g:Q->Z) x ∂μq‖
      <=(4*s)⁻¹*(√s*‖P g‖):=mNl (t.trans r) (by positivity)
      _<=(4*s)⁻¹*(√s*‖g‖):=mNl (mNl q (sNn s)) (by positivity)
      _ = (1/4)*‖g‖*s^(-(1/2:Q)):=o
lemma z70 (g:H):Integrable (λ s=>(((4*s)⁻¹:Q):Z)*∫ x in Ioc (0:Q) s,(P g:Q->Z) x ∂μq) μq:=by
 have h:IntegrableOn (λ s:Q=>(1/4)*‖g‖*s^(-(1/2:Q))) (Ioc 0 1) volume:=(iiIoc z1).mp ((iiRp' (by norm_num)).const_mul _)
 have d:AEStronglyMeasurable (λ s=>(((4*s)⁻¹:Q):Z)*∫ x in Ioc (0:Q) s,(P g:Q->Z) x ∂μq) μq:=by
  have i:AEStronglyMeasurable (λ s=>((wt s:Q):Z)*(A (P g):Q->Z) s) μq:=(Complex.continuous_ofReal.measurable.comp qc).aestronglyMeasurable.mul (Lp.stronglyMeasurable (A (P g))).aestronglyMeasurable
  refine i.congr ?_
  filter_upwards [j56 (P g),aRm mIc] with s hs e
  rw[hs,<-mAs,<-cRm,j37 e.1.le]
 refine Integrable.mono' h d ?_
 filter_upwards [aRm mIc] with s hs
 exact vh g hs
lemma z86 (g:H) {e d:Q} (q:e∈Q1) (o:d∈Q1):‖potS g e-potS g d‖<=(1/2)*‖g‖*√|e-d|:=by
 suffices hle:∀ a b,a∈Q1->b∈Q1->a<=b->‖potS g a-potS g b‖<=(1/2)*‖g‖*√(b-a) by
  rcases le_total e d with h | h
  · rw[abs_sub_comm,aOn (sbN.mpr h)]
    exact hle e d q o h
  · rw[norm_sub_rev,aOn (sbN.mpr h)]
    exact hle d e o q h
 intro a b ha hb l;let φ (s:Q):Z:=(((4*s)⁻¹:Q):Z)*∫ x in Ioc (0:Q) s,(P g:Q->Z) x ∂μq;have r:Integrable φ μq:=z70 g
 have z:potS g a-potS g b=∫ s in Ico a b,φ s ∂μq:=by
  have w:Disjoint (Ico a b) (Ici b):=Set.disjoint_left.mpr λ x h1 h2=>not_lt_of_ge h2 h1.2
  have t:Ico a b ∪ Ici b=Ici a:=Set.Ico_union_Ici_eq_Ici l;have a4:=setIntegral_union w measurableSet_Ici r.integrableOn r.integrableOn;rw[t] at a4;change (∫ s in Ici a,φ s ∂μq)-∫ s in Ici b,φ s ∂μq=∫ s in Ico a b,φ s ∂μq;rw[a4];abel
 rw[z]
 have a0:∫ s in Ico a b,φ s ∂μq=∫ s in Ioc a b,φ s ∂volume:=by
  have a7:μq.restrict (Ico a b)=volume.restrict (Ioc a b):=by
   rw[show μq=volume.restrict (Ioc (0:Q) 1) from rfl,mRr measurableSet_Ico];have v:Ioo a b⊆Ico a b ∩ Ioc (0:Q) 1:=λ x hx=>⟨⟨hx.1.le,hx.2⟩,⟨lLt ha.1 hx.1,hx.2.le.trans hb.2⟩⟩
   have u:Ico a b ∩ Ioc (0:Q) 1⊆Icc a b:=λ x hx=>⟨hx.1.1,hx.1.2.le⟩
   have b1:(Ico a b ∩ Ioc (0:Q) 1:Set Q) =ᵐ[volume] Ioc a b:=by
    have h1:(Ioo a b:Set Q) =ᵐ[volume] Icc a b:=iAc;have h2:(Ioo a b:Set Q) =ᵐ[volume] Ioc a b:=iAo;have a3:(Ioo a b:Set Q) ≤ᵐ[volume] (Ico a b ∩ Ioc (0:Q) 1:Set Q):=LE.le.eventuallyLE v;have a2:(Ico a b ∩ Ioc (0:Q) 1:Set Q) ≤ᵐ[volume] (Icc a b:Set Q):=LE.le.eventuallyLE u;exact ((a2.trans h1.symm.le).antisymm a3).trans h2
   exact mRc b1
  rw[a7]
 rw[a0];have h1:‖∫ s in Ioc a b,φ s ∂volume‖<=∫ s in Ioc a b,‖φ s‖ ∂volume:=norm_integral_le_integral_norm _;have k:IntervalIntegrable (λ s:Q=>(1/4)*‖g‖*s^(-(1/2:Q))) volume a b:=((iiRp' (a:=(0:Q)) (b:=1) (by norm_num)).mono_set (uSu (by simpa [uOl z1] using ha) (by simpa [uOl z1] using hb))).const_mul _
 have m:IntegrableOn (λ s=>‖φ s‖) (Ioc a b) volume:=by
  have a1:Ioc a b⊆Ioc 0 1:=λ x hx=>⟨lLt ha.1 hx.1,hx.2.trans hb.2⟩
  have:=r.norm.integrableOn (s:=Ioc a b);rwa [IntegrableOn,mA a1] at this
 have h2:(∫ s in Ioc a b,‖φ s‖ ∂volume)<=∫ s in Ioc a b,(1/4)*‖g‖*s^(-(1/2:Q)) ∂volume:=by
  refine setIntegral_mono_ae_restrict m ((iiIoc l).mp k) ?_
  filter_upwards [aRm mIc] with s hs
  exact vh g ⟨lLt ha.1 hs.1,hs.2.trans hb.2⟩
 have j:(∫ s in Ioc a b,(1/4)*‖g‖*s^(-(1/2:Q)) ∂volume)=(1/2)*‖g‖*(√b-√a):=by
  rw[<-iOl l,iCm,iRp (Or.inl (by norm_num))]
  have b2:(-(1/2:Q)+1)=1/2:=by norm_num
  rw[b2,<-sEr,<-sEr];ring
 have i:√b-√a<=√(b-a):=by
  have a8:(√b-√a)^2<=b-a:=by
   have b0:0<=√b-√a:=sbN.mpr (sLs l);have b4:√a^2=a:=sqS ha.1;have b3:√b^2=b:=sqS hb.1;have hle:√a<=√b:=sLs l;nlinarith [mL0 (sNn a) b0]
  have a9:0<=√b-√a:=sbN.mpr (sLs l)
  calc √b-√a=√((√b-√a)^2):=(sSq a9).symm
       _<=√(b-a):=sLs a8
 calc ‖∫ s in Ioc a b,φ s ∂volume‖
      <=(1/2)*‖g‖*(√b-√a):=h1.trans (h2.trans j.le)
      _<=(1/2)*‖g‖*√(b-a):=mNl i (by positivity)
def repS (g:H) (p:Q):Z:=potS g p-∫ x,potS g x ∂μq
lemma z46 (g:H):(S g:Q->Z) =ᵐ[μq] repS g:=by
 have l:S g=P (ContinuousLinearMap.adjoint A (A (P g))):=k44 g;have m:P (ContinuousLinearMap.adjoint A (A (P g)))=ContinuousLinearMap.adjoint A (A (P g))-⟪one,ContinuousLinearMap.adjoint A (A (P g))⟫_ℂ•one:=qn _;have e:=j73 (P g)
 have d:⟪one,ContinuousLinearMap.adjoint A (A (P g))⟫_ℂ=∫ x,potS g x ∂μq:=by
  rw[y68];exact iCa2 e
 rw[l,m,d]
 filter_upwards [lpSb (ContinuousLinearMap.adjoint A (A (P g))) ((∫ x,potS g x ∂μq)•one),lpSm (∫ x,potS g x ∂μq) one,e,y20] with p k j i h
 dsimp only[repS];rw[k,Pi.sub_apply,j,Pi.smul_apply,i,h,sEm,mO];rfl
lemma z14 (g:H) {e d:Q} (i:e∈Q1) (h:d∈Q1):‖repS g e-repS g d‖<=(1/2)*‖g‖*√|e-d|:=by
 have j:repS g e-repS g d=potS g e-potS g d:=by dsimp only[repS];ring
 rw[j];exact z86 g i h
end
end SogaAgmon
namespace SogaLocalOps
open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal InnerProductSpace
open ResolventHeat DiskOperator SogaRadial SogaBridge SogaDuhamel SogaAgmon
noncomputable section
lemma mO2 {a b:Q} (d:Ioc a b⊆Ioc (0:Q) 1):μq.restrict (Ioc a b)=volume.restrict (Ioc a b):=by
 change (volume.restrict (Ioc (0:Q) 1)).restrict (Ioc a b)=volume.restrict (Ioc a b);rw[mRr mIc,Set.inter_eq_left.mpr d]
lemma j85 (g:H):‖P g‖<=‖g‖:=by
 have e:‖g‖^2=‖P g‖^2+‖Pc g‖^2:=by
  have d:g=P g+Pc g:=by rw[qn,w7];abel
  have h:⟪P g,Pc g⟫_ℂ=0:=by rw[w7,inner_smul_right,<-clmAr,<-clmS,yh.star_eq,k15,inner_zero_right,mZ]
  have:=norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P g) (Pc g) h;simp only[<-sq] at this;rwa [<-d] at this
 nlinarith [sqN ‖Pc g‖,nNn (P g),nNn g]
lemma jt (g:H):Integrable (λ s=>(((4*s)⁻¹:Q):Z)*∫ x in Ioc (0:Q) s,(P g:Q->Z) x ∂μq) μq:=by
 have i:IntegrableOn (λ s:Q=>(1/4)*‖g‖*s^(-(1/2:Q))) (Ioc 0 1) volume:=(iiIoc z1).mp ((iiRp' (by norm_num)).const_mul _)
 have e:AEStronglyMeasurable (λ s=>(((4*s)⁻¹:Q):Z)*∫ x in Ioc (0:Q) s,(P g:Q->Z) x ∂μq) μq:=by
  refine ((Complex.continuous_ofReal.measurable.comp qc).aestronglyMeasurable.mul (Lp.stronglyMeasurable (A (P g))).aestronglyMeasurable).congr ?_
  filter_upwards [j56 (P g),aRm mIc] with s hs h
  dsimp only[Pi.mul_apply,Function.comp_apply];rw[hs,<-mAs,<-cRm,j37 h.1.le]
 refine Integrable.mono' i e ?_
 filter_upwards [aRm mIc] with s hs
 have d:0< s:=hs.1;rw[norm_mul,Complex.norm_real,rNa,aOp (inv_pos.mpr (by positivity))]
 have m:=(norm_integral_le_integral_norm _).trans (w5 (P g) d.le)
 have l:(4*s)⁻¹*(√s*‖g‖)=(1/4)*‖g‖*s^(-(1/2:Q)):=by
  rw[sEr,rPn d.le,inv_eq_one_div,inv_eq_one_div];have j:s^(1/2:Q)*s^(1/2:Q)=s:=by rw[<-Real.rpow_add d];norm_num
  have k:s^(1/2:Q)≠0:=(Real.rpow_pos_of_pos d _).ne';field_simp[d.ne',k];rw[sq,j]
 calc (4*s)⁻¹*‖∫ x in Ioc (0:Q) s,(P g:Q->Z) x ∂μq‖
      <=(4*s)⁻¹*(√s*‖g‖):=mNl
        (m.trans (mNl (j85 g) (sNn s))) (by positivity)
      _ = (1/4)*‖g‖*s^(-(1/2:Q)):=l
lemma j25 (g:H):ContinuousOn (potS g) Q1:=by
 rw[mCo];intro x h ε e;refine ⟨(ε/(‖g‖+1))^2,by positivity,λ y hy hdist=>?_⟩
 rw[dEn];rw[rDe] at hdist;have i:=z86 g hy h;have d:√|y-x| < ε/(‖g‖+1):=by rw[Real.sqrt_lt' (by positivity)];exact hdist
 have l:(1/2)*‖g‖*√|y-x|<=(‖g‖+1)*√|y-x|:=mNr (by linarith [nNn g]) (sNn _)
 have k:(‖g‖+1)*√|y-x| < ε:=by
  have:=mLpL d (by positivity:(0:Q)< ‖g‖+1)
  have j:(‖g‖+1)*(ε/(‖g‖+1))=ε:=by field_simp
  linarith
 linarith
lemma wk (g:H):Integrable (potS g) μq:=((j25 g).integrableOn_compact iCp).mono_set iCoc
lemma j61 (g:H):MemLp (λ q:Q=>star ((g:Q->Z) q)) 2 μq:=by
 refine ⟨continuous_star.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g),?_⟩;have d:eLpNorm (λ q:Q=>star ((g:Q->Z) q)) 2 μq=eLpNorm (g:Q->Z) 2 μq:=eLpNorm_congr_norm_ae (ae_of_all _ λ q=>norm_star _)
 rw[d];exact (Lp.memLp g).2
def y5 (g:H):H:=(j61 g).toLp (λ q:Q=>star ((g:Q->Z) q))
lemma jc (g:H):(y5 g:Q->Z) =ᵐ[μq] λ q=>star ((g:Q->Z) q):=(j61 g).coeFn_toLp
lemma j41 (g:H):y5 (y5 g)=g:=by
 apply lpEx
 filter_upwards [jc (y5 g),jc g] with q e d
 rw[e,d,star_star]
lemma j39 (f g:H):y5 (f+g)=y5 f+y5 g:=by
 apply lpEx
 filter_upwards [jc (f+g),lpAd (y5 f) (y5 g),lpAd f g,jc f,jc g] with q j i h e d
 rw[j,i,Pi.add_apply,h,Pi.add_apply,e,d,star_add]
lemma y70 (f g:H):y5 (f-g)=y5 f-y5 g:=by
 apply lpEx
 filter_upwards [jc (f-g),lpSb (y5 f) (y5 g),lpSb f g,jc f,jc g] with q j i h e d
 rw[j,i,Pi.sub_apply,h,Pi.sub_apply,e,d,star_sub]
lemma qr (c:Q) (g:H):y5 (c•g)=c•y5 g:=by
 have d:∀ x:H,c•x=(c:Z)•x:=λ x=>(algebraMap_smul Z c x).symm
 rw[d g,d (y5 g)];apply lpEx
 filter_upwards [jc ((c:Z)•g),lpSm (c:Z) (y5 g),lpSm (c:Z) g,jc g] with q j i h e
 rw[j,i,Pi.smul_apply,h,Pi.smul_apply,e,sEm,sEm,star_mul',Complex.star_def,cCj,mul_comm]
lemma y95 (g:H):‖y5 g‖=‖g‖:=by
 rw[Lp.norm_def,Lp.norm_def];congr 1;refine eLpNorm_congr_norm_ae ?_
 filter_upwards [jc g] with q d
 rw[d,norm_star]
lemma j40 (f g:H):⟪y5 f,y5 g⟫_ℂ=star ⟪f,g⟫_ℂ:=by
 rw[L2.inner_def,L2.inner_def];have e:Integrable (λ q:Q=>⟪(f:Q->Z) q,(g:Q->Z) q⟫_ℂ) μq:=L2.integrable_inner f g
 have j:(λ q:Q=>⟪(y5 f:Q->Z) q,(y5 g:Q->Z) q⟫_ℂ) =ᵐ[μq] λ q:Q=>Complex.conjCLE (⟪(f:Q->Z) q,(g:Q->Z) q⟫_ℂ):=by
  filter_upwards [jc f,jc g] with q i h
  rw[i,h];simp only[rIa,Complex.conjCLE_apply,Complex.star_def,starRingEnd_self_apply,map_mul,mul_comm]
 rw[iCa2 j];have d:=Complex.conjCLE.toContinuousLinearMap.integral_comp_comm e;simpa [Complex.conjCLE_apply,Complex.star_def] using d
lemma j98 {f:Q->Q} (d:ContinuousOn f Q1):y5 (oR f d)=oR f d:=by
 apply lpEx
 filter_upwards [jc (oR f d),z8 d] with q h e
 rw[h,e,Complex.star_def,cCj]
def IRH (g:H):Prop:=y5 g=g
lemma yp {f:Q->Q} (d:ContinuousOn f Q1):IRH (oR f d):=j98 d
lemma j48 {f g:H} (e:IRH f) (d:IRH g):IRH (f+g):=by rw[IRH,j39,e,d]
lemma qy {f g:H} (e:IRH f) (d:IRH g):IRH (f-g):=by rw[IRH,y70,e,d]
lemma wg {c:Q} {g:H} (d:IRH g):IRH (c•g):=by rw[IRH,qr,d]
lemma j93:IRH (0:H):=by
 rw[IRH];have d:(0:H)=(0:Q)•(0:H):=(zero_smul Q (0:H)).symm
 conv_lhs=>rw[d]
 rw[qr,zero_smul]
lemma yu (g:H):IRH g↔(∀ᵐ q ∂μq,((g:Q->Z) q).im=0):=by
 constructor
 · intro j
   have k:(y5 g:Q->Z) =ᵐ[μq] (g:Q->Z):=by rw[j]
   filter_upwards [k,jc g] with q e d
   have i:star ((g:Q->Z) q)=(g:Q->Z) q:=d.symm.trans e;have h:=cAg Complex.im i;simp only[Complex.star_def,Complex.conj_im] at h;linarith
 · intro h
   apply lpEx
   filter_upwards [jc g,h] with q e d
   rw[e,Complex.star_def];apply Complex.ext <;> simp[d]
lemma z93 (g:H) (s:Set Q):∫ x in s,((y5 g:Q->Z) x) ∂μq=star (∫ x in s,((g:Q->Z) x) ∂μq):=by
 have e:(y5 g:Q->Z) =ᵐ[μq.restrict s] λ x=>Complex.conjCLE ((g:Q->Z) x):=ae_restrict_of_ae (jc g)
 rw[iCa2 e];have d:=Complex.conjCLE.toContinuousLinearMap.integral_comp_comm ((y7 g).integrableOn (s:=s));simpa [Complex.conjCLE_apply,Complex.star_def] using d
lemma k36 (g:H):Pc (y5 g)=y5 (Pc g):=by
 rw[w7,w7,y68,y68];have d:∫ x,(y5 g:Q->Z) x ∂μq=star (∫ x,(g:Q->Z) x ∂μq):=by simpa [Measure.restrict_univ] using z93 g univ
 rw[d];apply lpEx
 filter_upwards [lpSm (star (∫ x,(g:Q->Z) x ∂μq)) one,jc ((∫ x,(g:Q->Z) x ∂μq)•one),lpSm (∫ x,(g:Q->Z) x ∂μq) one,y20] with q j i h e
 rw[j,i,h,Pi.smul_apply,Pi.smul_apply,e,sEm,sEm,mO,mO]
lemma k32 (g:H):P (y5 g)=y5 (P g):=by
 rw[qn,qn,y70];change y5 g-Pc (y5 g)=y5 g-y5 (Pc g);rw[k36]
lemma k46 (g:H):A (y5 g)=y5 (A g):=by
 apply lpEx
 filter_upwards [j56 (y5 g),jc (A g),j56 g] with s h e d
 rw[h,e,d,z93 g (Ioc 0 s),star_mul',Complex.star_def,cCj,mul_comm]
lemma j95 (g:H):B (y5 g)=y5 (B g):=by
 show A (P (y5 g))=y5 (A (P g))
 rw[k32,k46]
lemma k30 {T:H →L[Z] H} (d:∀ x,T (y5 x)=y5 (T x)) (m:H):(star T) (y5 m)=y5 ((star T) m):=by
 apply ext_inner_left Z;intro f;rw[clmS,clmAr]
 have h:⟪T f,y5 m⟫_ℂ=star ⟪y5 (T f),m⟫_ℂ:=by
  have:=j40 (y5 (T f)) m;rwa [j41] at this
 have e:⟪f,y5 ((ContinuousLinearMap.adjoint T) m)⟫_ℂ=star ⟪y5 f,(ContinuousLinearMap.adjoint T) m⟫_ℂ:=by
  have:=j40 (y5 f) ((ContinuousLinearMap.adjoint T) m);rwa [j41] at this
 rw[h,e,<-d f,clmAr]
lemma k13 (m:H):(star B) (y5 m)=y5 ((star B) m):=k30 j95 m
lemma k43 (g:H):S (y5 g)=y5 (S g):=by
 show (star B) (B (y5 g))=y5 ((star B) (B g))
 rw[j95,k13]
lemma j14 {E:Type} [NACG E] [IPS Z E] [CS E] [Nontrivial E] (T:E →L[Z] E) (hT:IsSelfAdjoint T) (t:∀ μ∈spectrum Q T,0<=μ) (J:E->E) (m:∀ x y,J (x+y)=J x+J y) (l:∀ x y,J (x-y)=J x-J y) (j:∀ (c:Q) x,J (c•x)=c•J x) (i:∀ x,‖J x‖=‖x‖) (a5:∀ x,T (J x)=J (T x)) {g:Q->Q} (hg:Continuous g) (f:E):cfc g T (J f)=J (cfc g T f):=by
 have h:∀ (p:Polynomial Q) (x:E),(Polynomial.aeval T p) (J x)=J ((Polynomial.aeval T p) x):=by
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
   intro x;rw[mAd,_root_.add_apply,_root_.add_apply,m,hp,hq]
  | monomial n a =>
   intro x
   have a0:∀ k:ℕ,∀ y:E,(T^k) (J y)=J ((T^k) y):=by
    intro k
    induction k with
    | zero=>intro y;simp
    | succ k ih =>
     intro y;rw[pow_succ];change (T^k) (T (J y))=J ((T^k) (T y));rw[a5,ih]
   rw[Polynomial.aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,oM,_root_.smul_apply,_root_.smul_apply,j,a0 n x]
 have z:spectrum Q T⊆Icc (0:Q) (max ‖T‖ 1):=by
  intro μ o;refine ⟨t μ o,?_⟩;have hb:=spectrum.subset_closedBall_norm (𝕜:=Q) T o;rw[Metric.mem_closedBall,dist_zero_right,rNa] at hb;exact (le_abs_self μ).trans (hb.trans (lMl _ _))
 suffices hzero:‖cfc g T (J f)-J (cfc g T f)‖<=0 by
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hzero)
 refine le_of_forall_pos_le_add λ ε hε=>?_
 rw[zA];let e:Q:=ε/(2*(‖f‖+1));have r:0< e:=by positivity
 let gf:C(↑(Icc (0:Q) (max ‖T‖ 1)),Q):=⟨λ x=>g x.1,hg.comp cSv⟩
 obtain ⟨p,hp⟩:=exists_polynomial_near_continuousMap 0 (max ‖T‖ 1) gf e r
 have d:‖cfc g T-cfc (λ x=>Polynomial.eval x p) T‖<=e:=by
  rw[<-cfc_sub g (λ x=>Polynomial.eval x p) T hg.continuousOn p.continuous.continuousOn]
  refine norm_cfc_le r.le λ μ o=>?_
  have v:μ∈Icc (0:Q) (max ‖T‖ 1):=z o;have a1:=cmNc (p.toContinuousMapOn (Icc 0 (max ‖T‖ 1))-gf) ⟨μ,v⟩;have a3:=a1.trans_lt hp;simpa [gf,rNa,abs_sub_comm] using a3.le
 have u:cfc (λ x=>Polynomial.eval x p) T (J f)=J (cfc (λ x=>Polynomial.eval x p) T f):=by
  rw[cfc_polynomial p T hT];exact h p f
 have h1:‖(cfc g T-cfc (λ x=>Polynomial.eval x p) T) (J f)‖<=e*‖f‖:=by
  have:=(cfc g T-cfc (λ x=>Polynomial.eval x p) T).le_opNorm (J f)
  rw[i] at this;exact this.trans (mNr d (nNn f))
 have h2:‖J ((cfc g T-cfc (λ x=>Polynomial.eval x p) T) f)‖<=e*‖f‖:=by
  rw[i];exact ((cfc g T-cfc (λ x=>Polynomial.eval x p) T).le_opNorm f).trans (mNr d (nNn f))
 have w:cfc g T (J f)-J (cfc g T f)=(cfc g T-cfc (λ x=>Polynomial.eval x p) T) (J f)-J ((cfc g T-cfc (λ x=>Polynomial.eval x p) T) f):=by
  rw[_root_.sub_apply,_root_.sub_apply,l,u];abel
 have a4:2*(e*‖f‖)<=ε:=by
  dsimp only[e];have b1:‖f‖<=‖f‖+1:=by linarith
  have b0:2*(ε/(2*(‖f‖+1))*‖f‖)<=2*(ε/(2*(‖f‖+1))*(‖f‖+1)):=by gcongr
  have a9:2*(ε/(2*(‖f‖+1))*(‖f‖+1))=ε:=by
   have a2:(‖f‖+1:Q)≠0:=by positivity
   field_simp[a2]
  linarith
 rw[w]
 calc ‖(cfc g T-cfc (λ x=>Polynomial.eval x p) T) (J f) -
        J ((cfc g T-cfc (λ x=>Polynomial.eval x p) T) f)‖
      <=‖(cfc g T-cfc (λ x=>Polynomial.eval x p) T) (J f)‖+‖J ((cfc g T-cfc (λ x=>Polynomial.eval x p) T) f)‖:=nSl _ _
      _<=e*‖f‖+e*‖f‖:=aLa h1 h2
      _ = 2*(e*‖f‖):=by ring
      _<=ε:=a4
lemma j97:Nontrivial H:=⟨⟨one,0,λ h=>by have:=cAg norm h;simp[DiskOperator.norm_one] at this⟩⟩
def k40 {E:Type} [NACG E] [IPS Z E] [CS E] (g:Q->Q) (T:E →L[Z] E):E →L[Z] E:=cfc g T
lemma k21 {g:Q->Q} (d:Continuous g) (f:H):k40 g S (y5 f)=y5 (k40 g S f):=by
 have:Nontrivial H:=j97;exact j14 S zn z74 y5 j39 y70 qr y95 k43 d f
lemma y86 {g:Q->Q} (d:Continuous g) {f:H} (e:IRH f):IRH (k40 g S f):=by rw[IRH,<-k21 d f,e]
lemma j16 {t:Q} (d:0< t) {f:H} (e:IRH f):IRH (heat S t f):=y86 (y4 d) e
lemma je {t:Q} (d:0< t) {f:H} (e:IRH f):IRH (gen S t f):=y86 (zy d) e
lemma j32 {f:H} (d:IRH f):IRH (P f):=by rw[IRH,<-k32,d]
lemma z90 {f:H} (d:IRH f):IRH (B f):=by rw[IRH,<-j95,d]
lemma z84 {j:Type*} {l:Filter j} [l.NeBot] {u:j->H} {g:H} (d:Tendsto u l (𝓝 g)) (k:∀ᶠ i in l,IRH (u i)):IRH g:=by
 have e:Continuous y5:=by
  rw[mCf];intro x ε h;refine ⟨ε,h,λ y hy=>?_⟩
  rw[dEn,<-y70,y95];rwa [dEn] at hy
 have o:Tendsto (λ i=>y5 (u i)) l (𝓝 (y5 g)):=(e.continuousAt.tendsto).comp d
 have m:Tendsto (λ i=>y5 (u i)) l (𝓝 g):=d.congr' (k.mono λ _ hi=>hi.symm)
 exact tendsto_nhds_unique o m
def rRe (g:H) (p:Q):Q:=(repS g p).re
lemma y37 {g:H} (o:IRH g) (p:Q):(potS g p).im=0:=by
 have l:IRH (P g):=j32 o;have h:∀ᵐ x ∂μq,((P g:Q->Z) x).im=0:=(yu (P g)).mp l
 have d:∀ s:Q,(∫ x in Ioc (0:Q) s,(P g:Q->Z) x ∂μq).im=0:=by
  intro s;have i:=Complex.imCLM.integral_comp_comm ((y7 (P g)).integrableOn (s:=Ioc 0 s));change Complex.imCLM (∫ x in Ioc (0:Q) s,(P g:Q->Z) x ∂μq)=0;rw[<-i]
  have k:(λ x=>Complex.imCLM ((P g:Q->Z) x)) =ᵐ[μq.restrict (Ioc 0 s)] λ _=>(0:Q):=by
   filter_upwards [ae_restrict_of_ae h] with x m
   exact m
  rw[iCa2 k,integral_zero]
 have e:=jt g;dsimp only[potS];change Complex.imCLM (∫ s in Ici p,(((4*s)⁻¹:Q):Z)*∫ x in Ioc (0:Q) s,(P g:Q->Z) x ∂μq ∂μq)=0;rw[<-Complex.imCLM.integral_comp_comm (e.integrableOn (s:=Ici p))];have j:(λ s=>Complex.imCLM ((((4*s)⁻¹:Q):Z)*∫ x in Ioc (0:Q) s,(P g:Q->Z) x ∂μq))=λ _=>(0:Q):=by ext s;simp only[Complex.imCLM_apply,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,d s,mZ,zM,aZ]
 rw[j,integral_zero]
lemma j59 {g:H} (e:IRH g) (p:Q):(repS g p).im=0:=by
 dsimp only[repS];rw[Complex.sub_im,y37 e p]
 have d:(∫ x,potS g x ∂μq).im=0:=by
  change Complex.imCLM (∫ x,potS g x ∂μq)=0;rw[<-Complex.imCLM.integral_comp_comm (wk g)];have h:(λ x=>Complex.imCLM (potS g x))=λ _=>(0:Q):=by ext x;exact y37 e x
  rw[h,integral_zero]
 rw[d,sZ]
lemma j12 {g:H} (d:IRH g) (p:Q):repS g p=(rRe g p:Z):=by
 apply Complex.ext
 · rfl
 · simp[j59 d p]
lemma y94 (g:H) {e d:Q} (i:e∈Q1) (h:d∈Q1):|rRe g e-rRe g d|<=(1/2)*‖g‖*√|e-d|:=by
 calc |rRe g e-rRe g d|
      =|(repS g e-repS g d).re|:=by simp[rRe]
      _<=‖repS g e-repS g d‖:=Complex.abs_re_le_norm _
      _<=(1/2)*‖g‖*√|e-d|:=z14 g i h
lemma zd (g:H):ContinuousOn (rRe g) Q1:=by
 rw[mCo];intro x h ε e;refine ⟨(ε/(‖g‖+1))^2,by positivity,λ y hy hdist=>?_⟩
 rw[rDe] at hdist ⊢;have i:=y94 g hy h;have d:√|y-x| < ε/(‖g‖+1):=by rw[Real.sqrt_lt' (by positivity)];exact hdist
 have l:(1/2)*‖g‖*√|y-x|<=(‖g‖+1)*√|y-x|:=mNr (by linarith [nNn g]) (sNn _)
 have k:(‖g‖+1)*√|y-x| < ε:=by
  have:=mLpL d (by positivity:(0:Q)< ‖g‖+1)
  have j:(‖g‖+1)*(ε/(‖g‖+1))=ε:=by field_simp
  linarith
 linarith
lemma zq {g:H} (d:IRH g):oR (rRe g) (zd g)=S g:=by
 apply lpEx
 filter_upwards [z8 (zd g),z46 g] with q h e
 rw[h,e,j12 d q]
lemma vu (g:H):∫ x,repS g x ∂μq=0:=by
 have d:μq.real univ=1:=by
  rw[Measure.real_def,show μq=volume.restrict (Ioc (0:Q) 1) from rfl,Measure.restrict_apply_univ,rVol];norm_num
 dsimp only[repS];rw[integral_sub (wk g) (integrable_const _),integral_const,d,oSm,sS]
lemma j78 (g:H) {p:Q} (l:p∈Q1):|rRe g p|<=(1/2)*‖g‖:=by
 have d:μq.real univ=1:=by
  rw[Measure.real_def,show μq=volume.restrict (Ioc (0:Q) 1) from rfl,Measure.restrict_apply_univ,rVol];norm_num
 have e:Integrable (repS g) μq:=(wk g).sub (integrable_const _);have k:repS g p=∫ x,(repS g p-repS g x) ∂μq:=by rw[integral_sub (integrable_const _) e,integral_const,d,oSm,vu g,sZ]
 have i:‖repS g p‖<=(1/2)*‖g‖:=by
  rw[k];have q:=norm_integral_le_integral_norm (λ x=>repS g p-repS g x) (μ:=μq)
  have m:(∫ x,‖repS g p-repS g x‖ ∂μq)<=∫ _:Q,(1/2)*‖g‖ ∂μq:=by
   refine integral_mono_ae ((integrable_const _).sub e).norm (integrable_const _) ?_
   filter_upwards [aRm mIc] with x o
   have j:x∈Q1:=iCoc o;have h:|p-x|<=1:=by rw[abs_le];constructor <;> linarith [l.1,l.2,j.1,j.2]
   calc ‖repS g p-repS g x‖<=(1/2)*‖g‖*√|p-x|:=z14 g l j
        _<=(1/2)*‖g‖*√1:=mNl (sLs h) (by positivity)
        _ = (1/2)*‖g‖:=by simp
  rw[integral_const,sEm,d,oM] at m;exact q.trans m
 exact (Complex.abs_re_le_norm _).trans i
lemma k14 (f g:H) (p:Q):rRe (f+g) p=rRe f p+rRe g p:=by
 have h:∀ x:Q,potS (f+g) x=potS f x+potS g x:=by
  intro x;dsimp only[potS]
  have d:∀ s:Q,∫ y in Ioc (0:Q) s,(P (f+g):Q->Z) y ∂μq=(∫ y in Ioc (0:Q) s,(P f:Q->Z) y ∂μq)+(∫ y in Ioc (0:Q) s,(P g:Q->Z) y ∂μq):=by
   intro s;have j:(P (f+g):Q->Z) =ᵐ[μq.restrict (Ioc 0 s)] λ y=>(P f:Q->Z) y+(P g:Q->Z) y:=by rw[mAd];exact ae_restrict_of_ae (lpAd (P f) (P g))
   rw[iCa2 j,integral_add (y7 (P f)).integrableOn
    (y7 (P g)).integrableOn]
  have i:(λ s=>(((4*s)⁻¹:Q):Z)*∫ y in Ioc (0:Q) s,(P (f+g):Q->Z) y ∂μq)=λ s=>(((4*s)⁻¹:Q):Z)*∫ y in Ioc (0:Q) s,(P f:Q->Z) y ∂μq+(((4*s)⁻¹:Q):Z)*∫ y in Ioc (0:Q) s,(P g:Q->Z) y ∂μq:=by ext s;rw[d s,mul_add]
  rw[i,integral_add (jt f).integrableOn
   (jt g).integrableOn]
 dsimp only[rRe,repS];have e:potS (f+g)=λ x=>potS f x+potS g x:=funext h
 rw[h p,e,integral_add (wk f) (wk g)];simp only[Complex.sub_re,Complex.add_re];ring
lemma j92 (c:Q) (g:H) (p:Q):rRe (c•g) p=c*rRe g p:=by
 have k:c•g=(c:Z)•g:=(algebraMap_smul Z c g).symm
 have h:∀ x:Q,potS (c•g) x=(c:Z)*potS g x:=by
  intro x;dsimp only[potS]
  have d:∀ s:Q,∫ y in Ioc (0:Q) s,(P (c•g):Q->Z) y ∂μq=(c:Z)*∫ y in Ioc (0:Q) s,(P g:Q->Z) y ∂μq:=by
   intro s;have j:(P (c•g):Q->Z) =ᵐ[μq.restrict (Ioc 0 s)] λ y=>(c:Z)*(P g:Q->Z) y:=by rw[k,mSm];exact ae_restrict_of_ae (lpSm (c:Z) (P g))
   rw[iCa2 j,integral_const_mul]
  have i:(λ s=>(((4*s)⁻¹:Q):Z)*∫ y in Ioc (0:Q) s,(P (c•g):Q->Z) y ∂μq)=λ s=>(c:Z)*((((4*s)⁻¹:Q):Z)*∫ y in Ioc (0:Q) s,(P g:Q->Z) y ∂μq):=by ext s;rw[d s];ring
  rw[i,integral_const_mul]
 dsimp only[rRe,repS];have e:potS (c•g)=λ x=>(c:Z)*potS g x:=funext h
 rw[h p,e,integral_const_mul,<-mul_sub,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zM,sZ]
def rCLM:H →L[Q] CQ:=LinearMap.mkContinuous
  { toFun:=λ g=>⟨λ q=>rRe g q.1,(zd g).comp_continuous cSv (λ q=>q.2)⟩
    map_add':=λ f g=>by ext q;exact k14 f g q.1
    map_smul':=λ c g=>by ext q;exact j92 c g q.1 }
  (1/2)
  (λ g=>by
   rw[cmNl _ (by positivity)]
   intro q
   exact j78 g q.2)
lemma ja (g:H) (q:Q1):rCLM g q=rRe g q.1:=rfl
lemma y0 {h:Q->Q} (o:ContinuousOn h Q1) {p:Q} (m:p∈Q1):HasDerivWithinAt (λ q=>∫ s in (0:Q)..q,h s) (h p) Q1 p:=by
 let i:Q->Q:=λ x=>h (max 0 (min x 1))
 have d:Continuous i:=o.comp_continuous (cCn.max (cId.min cCn)) λ x=>⟨lMl _ _,max_le (by norm_num) (mnR _ _)⟩
 have e:∀ x∈Q1,i x=h x:=λ x hx=>by
  dsimp only[i];rw[min_eq_left hx.2,mxR hx.1]
 have k:HasDerivAt (λ q=>∫ s in (0:Q)..q,i s) (i p) p:=iHdR (d.intervalIntegrable 0 p) (d.stronglyMeasurableAtFilter _ _) d.continuousAt
 have j:EqOn (λ q=>∫ s in (0:Q)..q,h s) (λ q=>∫ s in (0:Q)..q,i s) Q1:=by
  intro q l;refine iCg λ x hx=>?_
  rw[uOl l.1] at hx;exact (e x ⟨hx.1,hx.2.trans l.2⟩).symm
 rw[e p m] at k;exact k.hasDerivWithinAt.congr j (j m)
def pS (f:Q->Q) (p:Q):Q:=(1/4)*∫ θ in (0:Q)..1,(f (θ*p)-∫ x in (0:Q)..1,f x)
lemma za {f:Q->Q} (w:ContinuousOn f Q1):ContinuousOn (pS f) Q1:=by
 have d:ContinuousOn (λ z:Q × Q=>f (z.2*z.1)-∫ x in (0:Q)..1,f x) (Q1×ˢQ1):=(w.comp (coS1.mul coF1) λ z hz=>⟨mL0 hz.2.1 hz.1.1,mul_le_one₀ hz.2.2 hz.1.1 hz.1.2⟩).sub coC
 have h:ContinuousOn (λ p=>∫ θ in (0:Q)..1,(f (θ*p)-∫ x in (0:Q)..1,f x)) Q1:=by
  rw[mCo];intro p r ε j;have l:=(iCp.prod iCp).uniformContinuousOn_of_continuous d;obtain ⟨δ,k,e⟩:=mUc.mp l ε j;refine ⟨δ,k,λ q hq hdist=>?_⟩
  rw[rDe];have u:ContinuousOn (λ θ=>f (θ*q)-∫ x in (0:Q)..1,f x) Q1:=d.comp (cCn.prodMk cId).continuousOn λ θ hθ=>⟨hq,hθ⟩
  have t:ContinuousOn (λ θ=>f (θ*p)-∫ x in (0:Q)..1,f x) Q1:=d.comp (cCn.prodMk cId).continuousOn λ θ hθ=>⟨r,hθ⟩
  rw[<-iSb (u.intervalIntegrable_of_Icc z1)
   (t.intervalIntegrable_of_Icc z1)]
  have i:∀ θ∈Q1,|(f (θ*q)-∫ x in (0:Q)..1,f x)-(f (θ*p)-∫ x in (0:Q)..1,f x)| < ε:=by
   intro θ hθ;have o:dist (q,θ) (p,θ)< δ:=by rw[pDe,dist_self,mxL dist_nonneg];exact hdist
   simpa [rDe] using e (q,θ) ⟨hq,hθ⟩ (p,θ) ⟨r,hθ⟩ o
  have v:|∫ θ in (0:Q)..1,((f (θ*q)-∫ x in (0:Q)..1,f x)-(f (θ*p)-∫ x in (0:Q)..1,f x))|<=∫ θ in (0:Q)..1,|(f (θ*q)-∫ x in (0:Q)..1,f x)-(f (θ*p)-∫ x in (0:Q)..1,f x)|:=by
   simpa [rNa] using nIl (f:=λ θ=>(f (θ*q)-∫ x in (0:Q)..1,f x)-(f (θ*p)-∫ x in (0:Q)..1,f x)) (μ:=volume) (by norm_num)
  have m:(∫ θ in (0:Q)..1,|(f (θ*q)-∫ x in (0:Q)..1,f x)-(f (θ*p)-∫ x in (0:Q)..1,f x)|)< ∫ _ in (0:Q)..1,ε:=by
   refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num) (u.sub t).abs coC (λ θ hθ=>(i θ (iCoc hθ)).le) ⟨1/2,⟨by norm_num,by norm_num⟩,i (1/2) ⟨by norm_num,by norm_num⟩⟩
  rw[iCt,sEm] at m;linarith
 exact coC.mul h
lemma j15 {f:Q->Q} (j:ContinuousOn f Q1) {p:Q} (hp:p∈Q1):(potS (oR f j) p).re=∫ s in p..1,pS f s:=by
 let d:=∫ x in (0:Q)..1,f x
 have o:(P (oR f j):Q->Z) =ᵐ[μq] λ x=>((f x-d:Q):Z):=by
  rw[qn,wb j]
  filter_upwards [lpSb (oR f j) (((d:Q):Z)•one),lpSm ((d:Q):Z) one,z8 j,y20] with x h1 h2 h3 h4
  rw[h1,Pi.sub_apply,h2,Pi.smul_apply,h3,h4,sEm,mO,cRs]
 have e:∀ s∈Ioc (0:Q) 1,(((4*s)⁻¹:Q):Z)*(∫ x in Ioc (0:Q) s,(P (oR f j):Q->Z) x ∂μq)=((pS f s:Q):Z):=by
  intro s hs;have h:Ioc (0:Q) s⊆Ioc 0 1:=λ x hx=>⟨hx.1,hx.2.trans hs.2⟩
  have q:(P (oR f j):Q->Z) =ᵐ[volume.restrict (Ioc 0 s)] λ x=>((f x-d:Q):Z):=by
   have:=ae_restrict_of_ae (s:=Ioc (0:Q) s) o;rwa [mO2 h] at this
  have r:(∫ x in Ioc (0:Q) s,((f x-d:Q):Z) ∂volume)=((∫ x in Ioc (0:Q) s,(f x-d) ∂volume:Q):Z):=integral_ofReal;rw[mO2 h,iCa2 q,r,<-iOl hs.1.le,<-cRm];congr 1;have i:=iCmr (λ x=>f x-d) (a:=(0:Q)) (b:=1) hs.1.ne'
  simp only[zM,oM,sEm] at i;dsimp only[pS]
  have t:∫ x in (0:Q)..s,(f x-d)=s*∫ θ in (0:Q)..1,(f (θ*s)-d):=by
   have:=cAg (λ z=>s*z) i
   field_simp[hs.1.ne'] at this ⊢;linarith
  rw[t];field_simp[hs.1.ne'];ring
 have a0:μq.restrict (Ici p)=volume.restrict (Ioc p 1):=by
  rw[show μq=volume.restrict (Ioc (0:Q) 1) from rfl,mRr measurableSet_Ici];have l:Ioo p 1⊆Ici p ∩ Ioc (0:Q) 1:=λ x hx=>⟨hx.1.le,lLt hp.1 hx.1,hx.2.le⟩
  have k:Ici p ∩ Ioc (0:Q) 1⊆Icc p 1:=λ x hx=>⟨hx.1,hx.2.2⟩
  have q:(Ici p ∩ Ioc (0:Q) 1:Set Q) =ᵐ[volume] Ioc p 1:=by
   have v:(Ioo p 1:Set Q) ≤ᵐ[volume] (Ici p ∩ Ioc (0:Q) 1:Set Q):=LE.le.eventuallyLE l;have u:(Ici p ∩ Ioc (0:Q) 1:Set Q) ≤ᵐ[volume] (Icc p 1:Set Q):=LE.le.eventuallyLE k;exact ((u.trans iAc.symm.le).antisymm v).trans iAo
  exact mRc q
 dsimp only[potS];rw[a0]
 have w:(λ s=>(((4*s)⁻¹:Q):Z)*∫ x in Ioc (0:Q) s,(P (oR f j):Q->Z) x ∂μq) =ᵐ[volume.restrict (Ioc p 1)] λ s=>((pS f s:Q):Z):=by
  filter_upwards [aRm mIc] with s hs
  exact e s ⟨lLt hp.1 hs.1,hs.2⟩
 have m:(∫ s in Ioc p 1,((pS f s:Q):Z) ∂volume)=((∫ s in Ioc p 1,pS f s ∂volume:Q):Z):=integral_ofReal;rw[iCa2 w,m,Complex.ofReal_re,<-iOl hp.2]
lemma yf {f:Q->Q} (j:ContinuousOn f Q1) {p:Q} (l:p∈Q1):HasDerivWithinAt (rRe (oR f j)) (-pS f p) Q1 p:=by
 let k:Q:=(∫ x in (0:Q)..1,pS f x)-(∫ x,potS (oR f j) x ∂μq).re;have d:ContinuousOn (pS f) Q1:=za j
 have h:EqOn (rRe (oR f j)) (λ q=>k-∫ s in (0:Q)..q,pS f s) Q1:=by
  intro q i;dsimp only[rRe,repS,k];rw[Complex.sub_re,j15 j i];have m:=iAa (μ:=volume) (d.mono (iIcc lRf i.2) |>.intervalIntegrable_of_Icc i.1) (d.mono (iIcc i.1 lRf) |>.intervalIntegrable_of_Icc i.2);linarith
 have e:HasDerivWithinAt (λ q=>∫ s in (0:Q)..q,pS f s) (pS f p) Q1 p:=y0 d l
 exact ((hdWc p Q1 k).sub e).congr h (h l) |>.congr_deriv (by ring)
lemma zp {f:Q->Q} (e:ContinuousOn f Q1) {p:Q} (d:p∈Q1):d1 (rRe (oR f e)) p=-pS f p:=(yf e d).derivWithin (udQ p d)
lemma jw {f:Q->Q} (d:ContinuousOn f Q1):ContDiffOn Q 1 (rRe (oR f d)) Q1:=by
 rw[cd1 (udQ)];refine ⟨λ p hp=>(yf d hp).differentiableWithinAt,?_⟩
 exact (za d).neg.congr λ p hp=>zp d hp
lemma vk {f:Q->Q} (d:ContinuousOn f Q1):d1 (rRe (oR f d)) 1=0:=by
 rw[zp d ⟨by norm_num,lRf⟩]
 dsimp only[pS];simp only[mO];rw[iSb (d.intervalIntegrable_of_Icc z1) iiC,iCt,sEm];ring
lemma kf {f:Q->Q} (hf:ContDiffOn Q 1 f Q1) {p:Q} (u:p∈Q1):HasDerivWithinAt (pS f) ((1/4)*∫ θ in (0:Q)..1,θ*d1 f (θ*p)) Q1 p:=by
 have z:ContinuousOn f Q1:=hf.continuousOn;have a4:ContinuousOn (d1 f) Q1:=(show ContDiffOn Q 0 (d1 f) Q1 from hf.derivWithin (udQ) (by norm_num)).continuousOn
 have a6:∀ x∈Q1,HasDerivWithinAt f (d1 f x) Q1 x:=λ x hx=>(hf.differentiableOn (by norm_num) x hx).hasDerivWithinAt
 have e:ContinuousOn (λ θ:Q=>θ*d1 f (θ*p)) Q1:=coI.mul (a4.comp (coI.mul coC) λ θ hθ=>⟨mL0 hθ.1 u.1,mul_le_one₀ hθ.2 u.1 u.2⟩)
 rw[hasDerivWithinAt_iff_tendsto_slope,mTn];intro ε c0;have b6:=iCp.uniformContinuousOn_of_continuous a4;obtain ⟨δ,b5,a0⟩:=mUc.mp b6 (4*ε) (by positivity)
 rw[evN,mEn];refine ⟨δ,b5,λ q hq hqmem=>?_⟩
 have m:q∈Q1:=hqmem.1;have b2:q≠p:=hqmem.2;have t:q-p≠0:=sub_ne_zero.mpr b2;rw[rDe,slope_def_field];have b3:ContinuousOn (λ θ=>f (θ*q)-∫ x in (0:Q)..1,f x) Q1:=(z.comp (coI.mul coC) λ θ hθ=>⟨mL0 hθ.1 m.1,mul_le_one₀ hθ.2 m.1 m.2⟩).sub coC
 have b4:ContinuousOn (λ θ=>f (θ*p)-∫ x in (0:Q)..1,f x) Q1:=(z.comp (coI.mul coC) λ θ hθ=>⟨mL0 hθ.1 u.1,mul_le_one₀ hθ.2 u.1 u.2⟩).sub coC
 have a8:ContinuousOn (λ θ=>(f (θ*q)-f (θ*p))/(q-p)) Q1:=((b3.sub b4).div_const (q-p)).congr λ θ _=>by simp only[Pi.sub_apply];ring
 have b7:(pS f q-pS f p)/(q-p)-(1/4)*∫ θ in (0:Q)..1,θ*d1 f (θ*p)=(1/4)*∫ θ in (0:Q)..1,((f (θ*q)-f (θ*p))/(q-p)-θ*d1 f (θ*p)):=by
  dsimp only[pS]
  have w:(∫ θ in (0:Q)..1,(f (θ*q)-∫ x in (0:Q)..1,f x))-∫ θ in (0:Q)..1,(f (θ*p)-∫ x in (0:Q)..1,f x)=∫ θ in (0:Q)..1,(f (θ*q)-f (θ*p)):=by
   rw[<-iSb (b3.intervalIntegrable_of_Icc z1)
    (b4.intervalIntegrable_of_Icc z1)]
   exact iCg λ _ _=>by ring
  have a2:(∫ θ in (0:Q)..1,(f (θ*q)-f (θ*p)))/(q-p)=∫ θ in (0:Q)..1,(f (θ*q)-f (θ*p))/(q-p):=(intervalIntegral.integral_div (q-p) _).symm
  rw[<-mul_sub,w,mul_div_assoc,a2,<-mul_sub,<-iSb (a8.intervalIntegrable_of_Icc z1)
    (e.intervalIntegrable_of_Icc z1)]
 rw[b7,aM,aOp (by norm_num:(0:Q)< 1/4)]
 have b1:∀ θ∈Q1,|(f (θ*q)-f (θ*p))/(q-p)-θ*d1 f (θ*p)| < 4*ε:=by
  intro θ hθ;rcases eq_or_lt_of_le hθ.1 with rfl | hθp
  · simp;linarith
  · have l:θ*q≠θ*p:=λ h=>b2 (mul_left_cancel₀ hθp.ne' h)
    have v:min (θ*p) (θ*q)< max (θ*p) (θ*q):=lt_of_le_of_ne min_le_max (by rcases lt_or_gt_of_ne l with h | h <;> simp[h.le,h.ne])
    have d:θ*p∈Q1:=⟨mL0 hθ.1 u.1,mul_le_one₀ hθ.2 u.1 u.2⟩;have j:θ*q∈Q1:=⟨mL0 hθ.1 m.1,mul_le_one₀ hθ.2 m.1 m.2⟩;have o:Icc (min (θ*p) (θ*q)) (max (θ*p) (θ*q))⊆Q1:=λ x hx=>⟨(le_min d.1 j.1).trans hx.1,hx.2.trans (max_le d.2 j.2)⟩
    obtain ⟨ξ,r,i⟩:=exists_hasDerivAt_eq_slope f (d1 f) v (z.mono o) (λ x hx=>(a6 x (o (iicC hx))).hasDerivAt (iCn (lLt (le_min d.1 j.1) hx.1) (lLl hx.2 (max_le d.2 j.2))))
    have a1:(f (θ*q)-f (θ*p))/(q-p)=θ*d1 f ξ:=by
     rcases lt_or_gt_of_ne l with hlt | hgt
     · rw[min_eq_right hlt.le,mxL hlt.le] at i
       have k:θ*p-θ*q≠0:=sub_ne_zero.mpr l.symm;have h1:f (θ*p)-f (θ*q)=d1 f ξ*(θ*p-θ*q):=(div_eq_iff k).mp i.symm;field_simp[t];linarith
     · rw[min_eq_left hgt.le,mxR hgt.le] at i
       have k:θ*q-θ*p≠0:=sub_ne_zero.mpr l;have h1:f (θ*q)-f (θ*p)=d1 f ξ*(θ*q-θ*p):=(div_eq_iff k).mp i.symm;field_simp[t];linarith
    rw[a1,<-mul_sub,aM,aOp hθp];have b0:ξ∈Q1:=o (iicC r)
    have a7:dist ξ (θ*p)< δ:=by
     rw[rDe]
     have h1:|ξ-θ*p|<=|θ*q-θ*p|:=by
      rcases lt_or_gt_of_ne l with hlt | hgt
      · rw[min_eq_right hlt.le,mxL hlt.le] at r
        rw[abs_of_neg (by linarith [r.2]),abs_of_neg (by linarith)];linarith [r.1]
      · rw[min_eq_left hgt.le,mxR hgt.le] at r
        rw[aOp (by linarith [r.1]),aOp (by linarith)];linarith [r.2]
     have h2:|θ*q-θ*p|<=|q-p|:=by
      rw[<-mul_sub,aM,aOp hθp];exact mul_le_of_le_one_left (aNn _) hθ.2
     rw[rDe] at hq;linarith
    have a5:=a0 ξ b0 (θ*p) d a7;rw[rDe] at a5
    calc θ*|d1 f ξ-d1 f (θ*p)|<=1*|d1 f ξ-d1 f (θ*p)| :=
           mNr hθ.2 (aNn _)
         _< 4*ε:=by linarith
 have c1:|∫ θ in (0:Q)..1,((f (θ*q)-f (θ*p))/(q-p)-θ*d1 f (θ*p))|<=∫ θ in (0:Q)..1,|(f (θ*q)-f (θ*p))/(q-p)-θ*d1 f (θ*p)|:=by
  simpa [rNa] using nIl (f:=λ θ=>(f (θ*q)-f (θ*p))/(q-p)-θ*d1 f (θ*p)) (μ:=volume) (by norm_num)
 have hlt:(∫ θ in (0:Q)..1,|(f (θ*q)-f (θ*p))/(q-p)-θ*d1 f (θ*p)|)< ∫ _ in (0:Q)..1,(4*ε):=by
  have a9:ContinuousOn (λ θ=>(f (θ*q)-f (θ*p))/(q-p)-θ*d1 f (θ*p)) Q1:=(((z.comp (coI.mul coC) λ θ hθ=>⟨mL0 hθ.1 m.1,mul_le_one₀ hθ.2 m.1 m.2⟩).sub (z.comp (coI.mul coC) λ θ hθ=>⟨mL0 hθ.1 u.1,mul_le_one₀ hθ.2 u.1 u.2⟩)).div_const (q-p)).sub e
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num) a9.abs coC (λ θ hθ=>(b1 θ (iCoc hθ)).le) ⟨1/2,⟨by norm_num,by norm_num⟩,b1 (1/2) ⟨by norm_num,by norm_num⟩⟩
 rw[iCt,sEm] at hlt;linarith
lemma ve {f:Q->Q} (k:ContDiffOn Q 1 f Q1):ContDiffOn Q 2 (rRe (oR f k.continuousOn)) Q1:=by
 have a2:ContDiffOn Q 1 (rRe (oR f k.continuousOn)) Q1:=jw k.continuousOn;have r:ContinuousOn (d1 f) Q1:=(show ContDiffOn Q 0 (d1 f) Q1 from k.derivWithin (udQ) (by norm_num)).continuousOn
 have m:ContinuousOn (λ p=>-(1/4)*∫ θ in (0:Q)..1,θ*d1 f (θ*p)) Q1:=by
  have d:ContinuousOn (λ z:Q × Q=>z.2*d1 f (z.2*z.1)) (Q1×ˢQ1):=coS1.mul (r.comp (coS1.mul coF1) λ z hz=>⟨mL0 hz.2.1 hz.1.1,mul_le_one₀ hz.2.2 hz.1.1 hz.1.2⟩)
  have o:ContinuousOn (λ p=>∫ θ in (0:Q)..1,θ*d1 f (θ*p)) Q1:=by
   rw[mCo];intro p j ε u;have w:=(iCp.prod iCp).uniformContinuousOn_of_continuous d;obtain ⟨δ,v,l⟩:=mUc.mp w ε u;refine ⟨δ,v,λ q hq hdist=>?_⟩
   rw[rDe];have c1:ContinuousOn (λ θ=>θ*d1 f (θ*q)) Q1:=d.comp (cCn.prodMk cId).continuousOn λ θ hθ=>⟨hq,hθ⟩
   have c2:ContinuousOn (λ θ=>θ*d1 f (θ*p)) Q1:=d.comp (cCn.prodMk cId).continuousOn λ θ hθ=>⟨j,hθ⟩
   rw[<-iSb (c1.intervalIntegrable_of_Icc z1)
    (c2.intervalIntegrable_of_Icc z1)]
   have t:∀ θ∈Q1,|θ*d1 f (θ*q)-θ*d1 f (θ*p)| < ε:=by
    intro θ hθ;have a1:dist (q,θ) (p,θ)< δ:=by rw[pDe,dist_self,mxL dist_nonneg];exact hdist
    simpa [rDe] using l (q,θ) ⟨hq,hθ⟩ (p,θ) ⟨j,hθ⟩ a1
   have a5:|∫ θ in (0:Q)..1,(θ*d1 f (θ*q)-θ*d1 f (θ*p))|<=∫ θ in (0:Q)..1,|θ*d1 f (θ*q)-θ*d1 f (θ*p)|:=by
    simpa [rNa] using nIl (f:=λ θ=>θ*d1 f (θ*q)-θ*d1 f (θ*p)) (μ:=volume) (by norm_num)
   have a0:(∫ θ in (0:Q)..1,|θ*d1 f (θ*q)-θ*d1 f (θ*p)|)< ∫ _ in (0:Q)..1,ε:=intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num) (c1.sub c2).abs coC (λ θ hθ=>(t θ (iCoc hθ)).le) ⟨1/2,⟨by norm_num,by norm_num⟩,t (1/2) ⟨by norm_num,by norm_num⟩⟩
   rw[iCt,sEm] at a0;linarith
  exact coC.mul o
 have i:ContDiffOn Q 1 (d1 (rRe (oR f k.continuousOn))) Q1:=by
  rw[cd1 (udQ)]
  have e:∀ p∈Q1,HasDerivWithinAt (d1 (rRe (oR f k.continuousOn))) (-(1/4)*∫ θ in (0:Q)..1,θ*d1 f (θ*p)) Q1 p:=by
   intro p j;have h1:=(kf k j).neg.congr (λ q hq=>zp k.continuousOn hq) (zp k.continuousOn j)
   exact h1.congr_deriv (by ring)
  refine ⟨λ p j=>(e p j).differentiableWithinAt,?_⟩
  exact m.congr λ p j=>(e p j).derivWithin (udQ p j)
 have h2:ContDiffOn Q (((1:ℕ):WithTop ℕ∞)+1) (rRe (oR f k.continuousOn)) Q1:=by
  rw[cdS (udQ)];exact ⟨a2.differentiableOn (by simp),λ h=>absurd h (by simp),i⟩
 exact h2
lemma qx {f:Q->Q} (d:ContDiffOn Q 1 f Q1) {p:Q} (e:p∈Q1):d2 (rRe (oR f d.continuousOn)) p=-(1/4)*∫ θ in (0:Q)..1,θ*d1 f (θ*p):=by
 have h:=(kf d e).neg.congr (λ q hq=>zp d.continuousOn hq) (zp d.continuousOn e)
 exact (h.congr_deriv (by ring)).derivWithin (udQ p e)
lemma z42 {f:Q->Q} (d:ContDiffOn Q 1 f Q1) {p:Q} (hp:p∈Q1):L1 (rRe (oR f d.continuousOn)) p=-(f p-∫ x in (0:Q)..1,f x):=by
 have t:=ve d
 have cL:ContinuousOn (L1 (rRe (oR f d.continuousOn))) Q1:=by
  have c1:ContinuousOn (d1 (rRe (oR f d.continuousOn))) Q1:=(show ContDiffOn Q 1 _ Q1 from t.derivWithin (udQ) (by norm_num)).continuousOn
  have c2:ContinuousOn (d2 (rRe (oR f d.continuousOn))) Q1:=(show ContDiffOn Q 0 _ Q1 from (show ContDiffOn Q 1 _ Q1 from t.derivWithin (udQ) (by norm_num)).derivWithin (udQ) (by norm_num)).continuousOn
  exact coC.mul ((coI.mul c2).add c1)
 have cR:ContinuousOn (λ q=>-(f q-∫ x in (0:Q)..1,f x)) Q1:=(d.continuousOn.sub coC).neg
 have r:EqOn (L1 (rRe (oR f d.continuousOn))) (λ q=>-(f q-∫ x in (0:Q)..1,f x)) (Ioo (0:Q) 1):=by
  intro q l;have h:q∈Q1:=iicC l
  have w:HasDerivAt (λ s=>s*pS f s) (1*pS f q+q*((1/4)*∫ θ in (0:Q)..1,θ*d1 f (θ*q))) q:=by
   have m:=(kf d h).hasDerivAt (iCn l.1 l.2);exact (hdI q).mul m
  have e:(λ s=>s*pS f s) =ᶠ[𝓝 q] λ s=>(1/4)*∫ x in (0:Q)..s,(f x-∫ y in (0:Q)..1,f y):=by
   filter_upwards [ioO.mem_nhds l] with s hs
   dsimp only[pS];have i:=iCmr (λ x=>f x-∫ y in (0:Q)..1,f y) (a:=(0:Q)) (b:=1) hs.1.ne'
   simp only[zM,oM,sEm] at i
   have o:∫ x in (0:Q)..s,(f x-∫ y in (0:Q)..1,f y)=s*∫ θ in (0:Q)..1,(f (θ*s)-∫ y in (0:Q)..1,f y):=by
    have:=cAg (λ z=>s*z) i
    field_simp[hs.1.ne'] at this ⊢;linarith
   rw[o];ring
  have v:HasDerivAt (λ s=>(1/4)*∫ x in (0:Q)..s,(f x-∫ y in (0:Q)..1,f y)) ((1/4)*(f q-∫ y in (0:Q)..1,f y)) q:=by
   have k:ContinuousOn (λ x=>f x-∫ y in (0:Q)..1,f y) Q1:=d.continuousOn.sub coC
   have j:=(y0 k h).hasDerivAt (iCn l.1 l.2);exact j.const_mul (1/4)
  have u:=(w.congr_of_eventuallyEq e.symm).unique v;dsimp only[L1];rw[zp d.continuousOn h,qx d h];linarith
 have a0:closure (Ioo (0:Q) 1)=Q1:=closure_Ioo (by norm_num:(0:Q)≠1)
 exact eoCl r cL cR iicC a0.ge hp
lemma kr {F:Q->Q} (m:ContinuousOn F Q1) :
  let d:Q->Q:=λ p=>-(∫ s in p..1,F s)
  let G:Q->Q:=λ p=>d p-∫ x in (0:Q)..1,d x
  ContDiffOn Q 1 G Q1/\(∀ p∈Q1,d1 G p=F p) /\
  (star B) (oR (λ q=>-2*√q*F q)
   ((coC.mul coSq.continuousOn).mul m)) =
   oR G (by
    have z:ContinuousOn d Q1:=by
     have h1:EqOn d (λ p=>(∫ s in (0:Q)..p,F s)-∫ s in (0:Q)..1,F s) Q1:=by
      intro p i;have v:=iAa (μ:=volume) (m.mono (iIcc lRf i.2) |>.intervalIntegrable_of_Icc i.1) (m.mono (iIcc i.1 lRf) |>.intervalIntegrable_of_Icc i.2);dsimp only[d];linarith
     have r:ContinuousOn (λ p=>∫ s in (0:Q)..p,F s) Q1:=by
      simpa [uOl z1] using cPi' (μ:=volume) (a:=(0:Q)) (b₁:=0) (b₂:=1) (m.intervalIntegrable_of_Icc z1) (by simp)
     exact (r.sub coC).congr h1
    exact z.sub coC):=by
 intro d G
 have l:EqOn d (λ p=>(∫ s in (0:Q)..p,F s)-∫ s in (0:Q)..1,F s) Q1:=by
  intro p i;have v:=iAa (μ:=volume) (m.mono (iIcc lRf i.2) |>.intervalIntegrable_of_Icc i.1) (m.mono (iIcc i.1 lRf) |>.intervalIntegrable_of_Icc i.2);dsimp only[d];linarith
 have h:∀ p∈Q1,HasDerivWithinAt G (F p) Q1 p:=by
  intro p i;have hd:HasDerivWithinAt (λ q=>∫ s in (0:Q)..q,F s) (F p) Q1 p:=y0 m i
  have u:EqOn G (λ q=>(∫ s in (0:Q)..q,F s)-(∫ s in (0:Q)..1,F s)-∫ x in (0:Q)..1,d x) Q1:=by intro q hq;dsimp only[G];rw[l hq]
  exact (((hd.sub (hdWc p Q1 _)).sub (hdWc p Q1 _)).congr u (u i)).congr_deriv (by ring)
 have k:∀ p∈Q1,d1 G p=F p:=λ p i=>(h p i).derivWithin (udQ p i)
 have e:ContDiffOn Q 1 G Q1:=by
  rw[cd1 (udQ)];exact ⟨λ p i=>(h p i).differentiableWithinAt,m.congr k⟩
 refine ⟨e,k,?_⟩;have hP:=qs e
 have t:∫ x in (0:Q)..1,G x=0:=by
  have o:ContinuousOn d Q1:=(e.continuousOn.add (coC (c:=∫ x in (0:Q)..1,d x))).congr λ q _=>by
    dsimp only[G,Pi.add_apply];ring
  dsimp only[G];rw[iSb (o.intervalIntegrable_of_Icc z1) iiC,iCt,sEm];ring
 have w:P (oR G e.continuousOn)=oR G e.continuousOn:=by rw[qn,wb e.continuousOn,t,Complex.ofReal_zero,zero_smul,sZ]
 rw[w] at hP
 have j:(star B) (oR (λ q=>-2*√q*F q) ((coC.mul coSq.continuousOn).mul m))=(star B) (oR (λ q=>-2*√q*d1 G q) ((coC.mul coSq.continuousOn).mul (show ContDiffOn Q 0 (d1 G) Q1 from e.derivWithin (udQ) (by norm_num)).continuousOn)):=by
  congr 1;exact vq _ _ λ q hq=>by rw[k q (iCoc hq)]
 rw[j,<-hP]
lemma wd {h:Q->Q} (hh:Integrable h volume) (v:∀ c d:Q,∫ x in Ioc c d,h x ∂volume=0):h =ᵐ[volume] 0:=by
 let t:Q->Q:=λ x=>max (h x) 0
 let u:Q->Q:=λ x=>max (-h x) 0
 have k:Integrable t volume:=hh.pos_part;have l:Integrable u volume:=hh.neg.pos_part
 have r:∀ x,h x=t x-u x:=λ x=>by
  dsimp only[t,u];rcases le_total (h x) 0 with hx | hx
  · rw[mxR hx,mxL (by linarith)];ring
  · rw[mxL hx,mxR (by linarith)];ring
 let o:Measure Q:=volume.withDensity (λ x=>ENNReal.ofReal (t x))
 let q:Measure Q:=volume.withDensity (λ x=>ENNReal.ofReal (u x))
 have w:IsFiniteMeasure o:=isFiniteMeasure_withDensity_ofReal k.2;have z:IsFiniteMeasure q:=isFiniteMeasure_withDensity_ofReal l.2
 have m:o=q:=by
  refine Measure.ext_of_Ioc o q λ c d _=>?_
  rw[withDensity_apply _ mIc,withDensity_apply _ mIc];rw[<-ofReal_integral_eq_lintegral_ofReal k.integrableOn (ae_of_all _ λ _=>lMr _ _),<-ofReal_integral_eq_lintegral_ofReal l.integrableOn (ae_of_all _ λ _=>lMr _ _)]
  congr 1;have h0:=v c d;have j:h=λ x=>t x-u x:=funext r
  rw[j,integral_sub k.integrableOn l.integrableOn] at h0;linarith
 refine hh.ae_eq_zero_of_forall_setIntegral_eq_zero λ s hs _=>?_
 have i:o s=q s:=cAg (λ ν=>ν s) m
 rw[withDensity_apply _ hs,withDensity_apply _ hs,<-ofReal_integral_eq_lintegral_ofReal k.integrableOn (ae_of_all _ λ _=>lMr _ _),<-ofReal_integral_eq_lintegral_ofReal l.integrableOn (ae_of_all _ λ _=>lMr _ _)] at i
 have e:∫ x in s,t x ∂volume=∫ x in s,u x ∂volume:=(ENNReal.ofReal_eq_ofReal_iff (integral_nonneg λ _=>lMr _ _) (integral_nonneg λ _=>lMr _ _)).mp i
 have j:h=λ x=>t x-u x:=funext r
 rw[j,integral_sub k.integrableOn l.integrableOn,e,sS]
lemma y36 (m:H) (hm:(star B) m=0):m=0:=by
 have d7:P (ContinuousLinearMap.adjoint A m)=0:=by
  have t:ContinuousLinearMap.adjoint B=P*ContinuousLinearMap.adjoint A:=by
   have:B=A*P:=rfl;rw[<-clmS,this,star_mul,yh.star_eq,clmS]
  rw[clmS,t] at hm;exact hm
 let c:Z:=⟪one,ContinuousLinearMap.adjoint A m⟫_ℂ
 have b8:ContinuousLinearMap.adjoint A m=c•one:=by
  have hP:P (ContinuousLinearMap.adjoint A m)=ContinuousLinearMap.adjoint A m-c•one:=qn _;rw[d7] at hP;exact sub_eq_zero.mp hP.symm
 have c5:kx m =ᵐ[μq] λ _=>c:=by
  filter_upwards [y14 m,lpSm c one,y20] with p t h2 h3
  rw[<-t,b8,h2,Pi.smul_apply,h3,sEm,mO]
 have a7:∀ a:Q,0< a->a< 1->(m:Q->Z) =ᵐ[volume.restrict (Ioc a 1)] 0:=by
  intro a b0 e;let g (s:Q):Z:=((wt s:Q):Z)*(m:Q->Z) s;have a5:Ioc a 1⊆Ioc (0:Q) 1:=λ x hx=>⟨b0.trans hx.1,hx.2⟩
  have h:IntegrableOn g (Ioc a 1) volume:=by
   have c2:AEStronglyMeasurable g (volume.restrict (Ioc a 1)):=(Complex.continuous_ofReal.measurable.comp qc).aestronglyMeasurable.mul ((Lp.aestronglyMeasurable m).mono_measure (by rw[<-mO2 a5];exact Measure.restrict_le_self))
   have b6:IntegrableOn (λ s=>(2*√a)⁻¹*‖(m:Q->Z) s‖) (Ioc a 1) volume:=by
    have d8:Integrable (λ s=>(2*√a)⁻¹*‖(m:Q->Z) s‖) (μq.restrict (Ioc a 1)):=((y7 m).norm.integrableOn (s:=Ioc a 1)).const_mul (2*√a)⁻¹
    rwa [mO2 a5] at d8
   refine b6.mono' c2 ?_
   filter_upwards [aRm mIc] with s hs
   dsimp only[g];rw[norm_mul,Complex.norm_real,rNa,aOn (z16 s)];refine mNr ?_ (nNn _);dsimp only[wt];exact inv_anti₀ (by positivity) (mNl (sLs hs.1.le) zero_le_two)
  have c3:ContinuousOn (kx m) (Icc a 1):=by
   have d5:EqOn (kx m) (λ p=>(∫ s in a..1,g s)-∫ s in a..p,g s) (Icc a 1):=by
    intro p hp;dsimp only[kx]
    have a3:μq.restrict (Ici p)=volume.restrict (Ioc p 1):=by
     rw[show μq=volume.restrict (Ioc (0:Q) 1) from rfl,mRr measurableSet_Ici];have k:Ioo p 1⊆Ici p ∩ Ioc (0:Q) 1:=λ x hx=>⟨hx.1.le,(b0.trans_le hp.1).trans hx.1,hx.2.le⟩
     have j:Ici p ∩ Ioc (0:Q) 1⊆Icc p 1:=λ x hx=>⟨hx.1,hx.2.2⟩
     exact mRc (((LE.le.eventuallyLE j |>.trans iAc.symm.le).antisymm (LE.le.eventuallyLE k)).trans iAo)
    rw[a3,<-iOl hp.2];have o:IntervalIntegrable g volume a 1:=(iiIoc e.le).mpr h;have a2:=iAa (μ:=volume) (o.mono_set (uSu lMu (by simpa [uOl e.le] using hp))) (o.mono_set (uSu (by simpa [uOl e.le] using hp) rMu))
    exact eq_sub_of_add_eq' a2
   have o:IntervalIntegrable g volume a 1:=(iiIoc e.le).mpr h
   have c1:ContinuousOn (λ p=>∫ s in a..p,g s) (Icc a 1):=by
    simpa [uOl e.le] using cPi' (μ:=volume) (a:=a) (b₁:=a) (b₂:=1) o (by simp)
   exact (coC.sub c1).congr d5
  have a6:∀ p∈Icc a 1,kx m p=c:=by
   have b1:kx m =ᵐ[volume.restrict (Ioo a 1)] λ _=>c:=by
    have t:=ae_restrict_of_ae (s:=Ioo a 1) c5;have c6:Ioo a 1⊆Ioc (0:Q) 1:=λ x hx=>⟨b0.trans hx.1,hx.2.le⟩
    have a3:μq.restrict (Ioo a 1)=volume.restrict (Ioo a 1):=by rw[show μq=volume.restrict (Ioc (0:Q) 1) from rfl,mRr mIo,Set.inter_eq_left.mpr c6]
    rwa [a3] at t
   intro p hp
   by_contra hne
   have hpos:0< dist (kx m p) c:=dist_pos.mpr hne;obtain ⟨δ,e1,c0⟩:=mCo.mp c3 p hp (dist (kx m p) c/2) (by positivity)
   let l:=max a (p-δ/2);let r:=min 1 (p+δ/2)
   have d3:l< r:=by
    dsimp only[l,r];simp only[max_lt_iff,lt_min_iff];refine ⟨⟨e,by linarith [hp.2]⟩,⟨by linarith [hp.1],by linarith⟩⟩
   have a9:0< volume (Ioo l r):=by rw[Real.volume_Ioo];exact ENNReal.ofReal_pos.mpr (sbP.mpr d3)
   have w:Ioo l r⊆Ioo a 1:=λ x hx=>⟨lLt (lMl _ _) hx.1,lLl hx.2 (mnL _ _)⟩
   have a8:Ioo l r⊆Ioo a 1 ∩ {x | kx m x≠c}:=by
    intro x hx;refine ⟨w hx,λ c7=>?_⟩
    have c8:x∈Icc a 1:=iicC (w hx)
    have d6:dist x p< δ:=by
     rw[rDe,abs_lt];constructor <;> linarith [hx.1,hx.2,lMr a (p-δ/2),mnR 1 (p+δ/2)]
    have b2:=c0 x c8 d6;rw[c7,dist_comm] at b2;linarith
   have z:volume (Ioo a 1 ∩ {x | kx m x≠c})=0:=by
    have:=ae_iff.mp b1;rw[Measure.restrict_apply' mIo] at this;simpa [Set.inter_comm] using this
   exact a9.ne' (measure_mono_null a8 z)
  have i:∀ p∈Icc a 1,∫ s in Ioc a p,g s ∂volume=0:=by
   intro p hp;have o:IntervalIntegrable g volume a 1:=(iiIoc e.le).mpr h
   have t:kx m a=∫ s in a..1,g s:=by
    dsimp only[kx]
    have a3:μq.restrict (Ici a)=volume.restrict (Ioc a 1):=by
     rw[show μq=volume.restrict (Ioc (0:Q) 1) from rfl,mRr measurableSet_Ici];have k:Ioo a 1⊆Ici a ∩ Ioc (0:Q) 1:=λ x hx=>⟨hx.1.le,b0.trans hx.1,hx.2.le⟩
     have j:Ici a ∩ Ioc (0:Q) 1⊆Icc a 1:=λ x hx=>⟨hx.1,hx.2.2⟩
     exact mRc (((LE.le.eventuallyLE j |>.trans iAc.symm.le).antisymm (LE.le.eventuallyLE k)).trans iAo)
    rw[a3,<-iOl e.le]
   have h2:kx m p=∫ s in p..1,g s:=by
    dsimp only[kx]
    have a3:μq.restrict (Ici p)=volume.restrict (Ioc p 1):=by
     rw[show μq=volume.restrict (Ioc (0:Q) 1) from rfl,mRr measurableSet_Ici];have k:Ioo p 1⊆Ici p ∩ Ioc (0:Q) 1:=λ x hx=>⟨hx.1.le,(b0.trans_le hp.1).trans hx.1,hx.2.le⟩
     have j:Ici p ∩ Ioc (0:Q) 1⊆Icc p 1:=λ x hx=>⟨hx.1,hx.2.2⟩
     exact mRc (((LE.le.eventuallyLE j |>.trans iAc.symm.le).antisymm (LE.le.eventuallyLE k)).trans iAo)
    rw[a3,<-iOl hp.2]
   have a2:=iAa (μ:=volume) (o.mono_set (uSu lMu (by simpa [uOl e.le] using hp))) (o.mono_set (uSu (by simpa [uOl e.le] using hp) rMu))
   rw[<-t,<-h2,a6 a ⟨lRf,e.le⟩,a6 p hp] at a2;rw[<-iOl hp.1];exact add_right_cancel (a2.trans (zA c).symm)
  have d:Integrable ((Ioc a 1).indicator g) volume:=h.integrable_indicator mIc
  have q:∀ u v:Q,∫ s in Ioc u v,(Ioc a 1).indicator g s ∂volume=0:=by
   intro u v;rw[setIntegral_indicator mIc,Ioc_inter_Ioc];rcases le_or_gt (min v 1) (max u a) with hle | b2
   · rw[Ioc_eq_empty_of_le hle,setIntegral_empty]
   · have t:max u a∈Icc a 1:=⟨lMr _ _,b2.le.trans (mnR _ _)⟩
     have h2:min v 1∈Icc a 1:=⟨t.1.trans b2.le,mnR _ _⟩;have o:IntervalIntegrable g volume a 1:=(iiIoc e.le).mpr h;have a2:=iAa (μ:=volume) (o.mono_set (uSu lMu (by rw[uOl e.le];exact t))) (o.mono_set (uSu (by rw[uOl e.le];exact t) (by rw[uOl e.le];exact h2)))
     rw[iOl t.1,iOl b2.le,iOl h2.1,i _ t,i _ h2,zA] at a2;exact a2
  have b5:(λ s=>((Ioc a 1).indicator g s).re) =ᵐ[volume] 0:=by
   refine wd (Complex.reCLM.integrable_comp d) λ u v=>?_
   change ∫ s in Ioc u v,Complex.reCLM ((Ioc a 1).indicator g s) ∂volume=0;rw[Complex.reCLM.integral_comp_comm d.integrableOn,q u v,map_zero]
  have b7:(λ s=>((Ioc a 1).indicator g s).im) =ᵐ[volume] 0:=by
   refine wd (Complex.imCLM.integrable_comp d) λ u v=>?_
   change ∫ s in Ioc u v,Complex.imCLM ((Ioc a 1).indicator g s) ∂volume=0;rw[Complex.imCLM.integral_comp_comm d.integrableOn,q u v,map_zero]
  filter_upwards [ae_restrict_of_ae b5,ae_restrict_of_ae b7,aRm mIc] with s d0 d4 a1
  have b9:g s=0:=by
   apply Complex.ext
   · simpa [Set.indicator_of_mem a1] using d0
   · simpa [Set.indicator_of_mem a1] using d4
  dsimp only[g] at b9;have e2:0< s:=b0.trans a1.1;have c9:((wt s:Q):Z)≠0:=by rw[Complex.ofReal_ne_zero];dsimp only[wt];positivity
  exact (mul_eq_zero.mp b9).resolve_left c9
 apply lpEx
 have b4:Ioc (0:Q) 1=⋃ n:ℕ,Ioc (1/((n:Q)+2)) 1:=by
  ext x;simp only[mem_Ioc,mem_iUnion];constructor
  · intro ⟨hx0,hx1⟩
    obtain ⟨n,hn⟩:=exists_nat_gt (1/x);refine ⟨n,?_,hx1⟩;rw[div_lt_iff₀ (by positivity)]
    have t:1< x*(n:Q):=by
     have:=mLpL hn hx0;rwa [mul_div_cancel₀ _ hx0.ne'] at this
    nlinarith
  · rintro ⟨n,t,h2⟩
    exact ⟨lt_trans (by positivity) t,h2⟩
 have a0:∀ n:ℕ,(m:Q->Z) =ᵐ[volume.restrict (Ioc (1/((n:Q)+2)) 1)] 0:=λ n=>a7 (1/((n:Q)+2)) (by positivity) (by rw[div_lt_one (by positivity)];linarith)
 have c4:∀ᵐ x ∂(volume.restrict (Ioc (0:Q) 1)),(m:Q->Z) x=0:=by
  rw[b4,ae_restrict_iUnion_iff];exact a0
 filter_upwards [c4,Lp.coeFn_zero Z 2 μq] with x t h2
 rw[t,h2];rfl
def aR:H →L[Q] Q:=LinearMap.mkContinuous
  { toFun:=λ g=>(⟪one,g⟫_ℂ).re
    map_add':=λ f g=>by simp[inner_add_right]
    map_smul':=λ c g=>by
     have d:c•g=(c:Z)•g:=(algebraMap_smul Z c g).symm;change (⟪one,c•g⟫_ℂ).re=c*(⟪one,g⟫_ℂ).re
     rw[d,inner_smul_right];simp }
  1
  (λ g=>by
   change |(⟪one,g⟫_ℂ).re|<=1*‖g‖
   calc |(⟪one,g⟫_ℂ).re|<=‖⟪one,g⟫_ℂ‖:=Complex.abs_re_le_norm _
        _<=‖one‖*‖g‖:=norm_inner_le_norm one g
        _ = 1*‖g‖:=by rw[DiskOperator.norm_one])
lemma km {f:Q->Q} (d:ContinuousOn f Q1):aR (oR f d)=∫ x in (0:Q)..1,f x:=by
 change (⟪one,oR f d⟫_ℂ).re=_;rw[wb d,Complex.ofReal_re]
lemma j42 (u:CQ) (k:H):MemLp (λ q:Q=>if hq:q∈Q1 then ((u ⟨q,hq⟩:Q):Z)*(k:Q->Z) q else 0) 2 μq:=by
 have j:AEStronglyMeasurable (λ q:Q=>if hq:q∈Q1 then ((u ⟨q,hq⟩:Q):Z)*(k:Q->Z) q else 0) μq:=by
  let i:Q->Z:=λ q=>((u ⟨max 0 (min q 1),⟨lMl _ _,max_le (by norm_num) (mnR _ _)⟩⟩:Q):Z)
  have e:Continuous i:=by
   have h:Continuous (λ q:Q=>(⟨max 0 (min q 1),⟨lMl _ _,max_le (by norm_num) (mnR _ _)⟩⟩:Q1)):=Continuous.subtype_mk (cCn.max (cId.min cCn)) _
   exact Complex.continuous_ofReal.comp (u.continuous.comp h)
  refine (e.aestronglyMeasurable.mul (Lp.aestronglyMeasurable k)).congr ?_
  filter_upwards [aRm mIc] with q hq
  have d:q∈Q1:=iCoc hq;rw[dPs d];dsimp only[Pi.mul_apply,i];congr 2;exact cAg u (Subtype.ext (by simp[min_eq_left d.2,mxR d.1]))
 refine MemLp.mono' ((Lp.memLp k).norm.const_mul ‖u‖) j ?_
 filter_upwards [aRm mIc] with q hq
 have d:q∈Q1:=iCoc hq;rw[dPs d,norm_mul,Complex.norm_real,rNa];exact mNr (cmNc u ⟨q,d⟩) (nNn _)
def mC0 (u:CQ) (d:H):H:=(j42 u d).toLp (λ q:Q=>if hq:q∈Q1 then ((u ⟨q,hq⟩:Q):Z)*(d:Q->Z) q else 0)
lemma yb (u:CQ) (d:H):(mC0 u d:Q->Z) =ᵐ[μq] λ q=>if hq:q∈Q1 then ((u ⟨q,hq⟩:Q):Z)*(d:Q->Z) q else 0:=(j42 u d).coeFn_toLp
lemma jp (u:CQ) (d:H):‖mC0 u d‖<=‖u‖*‖d‖:=by
 have i:eLpNorm (mC0 u d:Q->Z) 2 μq<=ENNReal.ofReal ‖u‖*eLpNorm (d:Q->Z) 2 μq:=by
  have h:∀ᵐ q ∂μq,‖(mC0 u d:Q->Z) q‖<=‖u‖*‖(d:Q->Z) q‖:=by
   filter_upwards [yb u d,aRm mIc] with q i j
   have e:q∈Q1:=iCoc j;rw[i,dPs e,norm_mul,Complex.norm_real,rNa];exact mNr (cmNc u ⟨q,e⟩) (nNn _)
  calc eLpNorm (mC0 u d:Q->Z) 2 μq
       <=eLpNorm (‖u‖•λ q=>‖(d:Q->Z) q‖) 2 μq:=eLpNorm_mono_ae_real h
       _ = ENNReal.ofReal ‖u‖*eLpNorm (λ q=>‖(d:Q->Z) q‖) 2 μq:=by rw[eLpNorm_const_smul,Real.enorm_eq_ofReal (nNn u)]
       _ = ENNReal.ofReal ‖u‖*eLpNorm (d:Q->Z) 2 μq:=by congr 1;exact eLpNorm_congr_norm_ae (ae_of_all _ λ _=>norm_norm _)
 rw[Lp.norm_def,Lp.norm_def]
 calc (eLpNorm (mC0 u d:Q->Z) 2 μq).toReal
      <=(ENNReal.ofReal ‖u‖*eLpNorm (d:Q->Z) 2 μq).toReal:=ENNReal.toReal_mono (ENNReal.mul_ne_top eOrNt (Lp.memLp d).2.ne) i
      _ = ‖u‖*(eLpNorm (d:Q->Z) 2 μq).toReal:=by rw[ENNReal.toReal_mul,ENNReal.toReal_ofReal (nNn u)]
lemma y55 (e d:CQ) (h:H):mC0 (e+d) h=mC0 e h+mC0 d h:=by
 apply lpEx
 filter_upwards [yb (e+d) h,lpAd (mC0 e h) (mC0 d h),yb e h,yb d h,aRm mIc] with q o m l k j
 have i:q∈Q1:=iCoc j;rw[o,m,Pi.add_apply,l,k,dPs i,dPs i,dPs i];simp only[ContinuousMap.add_apply,Complex.ofReal_add,add_mul]
lemma y28 (u:CQ) (e d:H):mC0 u (e+d)=mC0 u e+mC0 u d:=by
 apply lpEx
 filter_upwards [yb u (e+d),lpAd (mC0 u e) (mC0 u d),yb u e,yb u d,lpAd e d,aRm mIc] with q o m l k j i
 have h:q∈Q1:=iCoc i;rw[o,m,Pi.add_apply,l,k,j,Pi.add_apply,dPs h,dPs h,dPs h,mul_add]
lemma vb (e d:CQ) (h:H):mC0 (e-d) h=mC0 e h-mC0 d h:=by
 apply lpEx
 filter_upwards [yb (e-d) h,lpSb (mC0 e h) (mC0 d h),yb e h,yb d h,aRm mIc] with q o m l k j
 have i:q∈Q1:=iCoc j;rw[o,m,Pi.sub_apply,l,k,dPs i,dPs i,dPs i];simp only[ContinuousMap.sub_apply,cRs,sub_mul]
lemma qm (u:CQ) (e d:H):mC0 u (e-d)=mC0 u e-mC0 u d:=by
 apply lpEx
 filter_upwards [yb u (e-d),lpSb (mC0 u e) (mC0 u d),yb u e,yb u d,lpSb e d,aRm mIc] with q o m l k j i
 have h:q∈Q1:=iCoc i;rw[o,m,Pi.sub_apply,l,k,j,Pi.sub_apply,dPs h,dPs h,dPs h,mul_sub]
lemma y82 (u:CQ) {e:H} (d:IRH e):IRH (mC0 u e):=by
 rw[yu] at d ⊢
 filter_upwards [yb u e,d,aRm mIc] with q j i h
 rw[j,dPs (iCoc h),Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,i];ring
lemma j26 (d:H):∀ᵐ s ∂μq,‖(B d:Q->Z) s‖<=(1/2)*‖d‖:=by
 filter_upwards [j56 (P d),aRm mIc] with s hs e
 change ‖(A (P d):Q->Z) s‖<=(1/2)*‖d‖;rw[hs,norm_mul,Complex.norm_real,rNa,aOn (z16 s)];have h:=(norm_integral_le_integral_norm _).trans (w5 (P d) e.1.le)
 calc wt s*‖∫ x in Ioc (0:Q) s,(P d:Q->Z) x ∂μq‖
      <=wt s*(√s*‖P d‖):=mNl h (z16 s)
      _ = (wt s*√s)*‖P d‖:=by ring
      _<=(1/2)*‖d‖:=mLm (z58 s) (j85 d) (nNn _) (by positivity)
lemma j69 (h e:H):MemLp (λ q:Q=>(h:Q->Z) q*(B e:Q->Z) q) 2 μq:=by
 have d:AEStronglyMeasurable (λ q:Q=>(h:Q->Z) q*(B e:Q->Z) q) μq:=(Lp.aestronglyMeasurable h).mul (Lp.aestronglyMeasurable (B e))
 refine MemLp.mono' ((Lp.memLp h).norm.const_mul ((1/2)*‖e‖)) d ?_
 filter_upwards [j26 e] with q i
 rw[norm_mul,mul_comm ((1/2)*‖e‖)];exact mNl i (nNn _)
def mB (e d:H):H:=(j69 e d).toLp (λ q:Q=>(e:Q->Z) q*(B d:Q->Z) q)
lemma jv (e d:H):(mB e d:Q->Z) =ᵐ[μq] λ q=>(e:Q->Z) q*(B d:Q->Z) q:=(j69 e d).coeFn_toLp
lemma k6 (e d:H):‖mB e d‖<=(1/2)*‖e‖*‖d‖:=by
 have i:eLpNorm (mB e d:Q->Z) 2 μq<=ENNReal.ofReal ((1/2)*‖d‖)*eLpNorm (e:Q->Z) 2 μq:=by
  have h:∀ᵐ q ∂μq,‖(mB e d:Q->Z) q‖<=((1/2)*‖d‖)*‖(e:Q->Z) q‖:=by
   filter_upwards [jv e d,j26 d] with q i j
   rw[i,norm_mul,mul_comm ((1/2)*‖d‖)];exact mNl j (nNn _)
  calc eLpNorm (mB e d:Q->Z) 2 μq
       <=eLpNorm (((1/2)*‖d‖)•λ q=>‖(e:Q->Z) q‖) 2 μq:=eLpNorm_mono_ae_real h
       _ = ENNReal.ofReal ((1/2)*‖d‖)*eLpNorm (λ q=>‖(e:Q->Z) q‖) 2 μq:=by
         rw[eLpNorm_const_smul,Real.enorm_eq_ofReal (by positivity:0<=(1/2)*‖d‖)]
       _ = ENNReal.ofReal ((1/2)*‖d‖)*eLpNorm (e:Q->Z) 2 μq:=by congr 1;exact eLpNorm_congr_norm_ae (ae_of_all _ λ _=>norm_norm _)
 rw[Lp.norm_def,Lp.norm_def]
 calc (eLpNorm (mB e d:Q->Z) 2 μq).toReal
      <=(ENNReal.ofReal ((1/2)*‖d‖)*eLpNorm (e:Q->Z) 2 μq).toReal:=ENNReal.toReal_mono (ENNReal.mul_ne_top eOrNt (Lp.memLp e).2.ne) i
      _ = ((1/2)*‖d‖)*(eLpNorm (e:Q->Z) 2 μq).toReal:=by
        rw[ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
      _ = (1/2)*(eLpNorm (e:Q->Z) 2 μq).toReal*‖d‖:=by ring
lemma j80 (e d h:H):mB (e+d) h=mB e h+mB d h:=by
 apply lpEx
 filter_upwards [jv (e+d) h,lpAd (mB e h) (mB d h),jv e h,jv d h,lpAd e d] with q m l k j i
 rw[m,l,Pi.add_apply,k,j,i,Pi.add_apply,add_mul]
lemma j70 (h e d:H):mB h (e+d)=mB h e+mB h d:=by
 apply lpEx
 filter_upwards [jv h (e+d),lpAd (mB h e) (mB h d),jv h e,jv h d,lpAd (B e) (B d)] with q m l k j i
 rw[m,l,Pi.add_apply,k,j,mAd,i,Pi.add_apply,mul_add]
lemma z20 (e d h:H):mB (e-d) h=mB e h-mB d h:=by
 apply lpEx
 filter_upwards [jv (e-d) h,lpSb (mB e h) (mB d h),jv e h,jv d h,lpSb e d] with q m l k j i
 rw[m,l,Pi.sub_apply,k,j,i,Pi.sub_apply,sub_mul]
lemma vf (h e d:H):mB h (e-d)=mB h e-mB h d:=by
 apply lpEx
 filter_upwards [jv h (e-d),lpSb (mB h e) (mB h d),jv h e,jv h d,lpSb (B e) (B d)] with q m l k j i
 rw[m,l,Pi.sub_apply,k,j,mSb,i,Pi.sub_apply,mul_sub]
lemma j27 {j i:H} (e:IRH j) (h:IRH i):IRH (mB j i):=by
 have d:=z90 h;rw[yu] at e d ⊢
 filter_upwards [jv j i,e,d] with q m l k
 rw[m,Complex.mul_im,l,k];ring
lemma v6 {g:Q->Q} (hg:ContDiffOn Q 2 g Q1) (b5:d1 g 1=0) {q:Q} (hq:q∈Q1) (a2:IsMinOn g Q1 q):q*d1 g q=0/\0<=L1 g q:=by
 have c7:ContDiffOn Q 1 g Q1:=hg.of_le (by norm_num)
 have b1:∀ x∈Q1,HasDerivWithinAt g (d1 g x) Q1 x:=λ x hx=>(c7.differentiableOn (by norm_num) x hx).hasDerivWithinAt
 have c3:∀ x∈Q1,HasDerivWithinAt (d1 g) (d2 g x) Q1 x:=λ x hx=>((show ContDiffOn Q 1 (d1 g) Q1 from hg.derivWithin (udQ) (by norm_num)).differentiableOn (by norm_num) x hx).hasDerivWithinAt
 rcases eq_or_lt_of_le hq.1 with rfl | hq0
 · have b9:0<=d1 g 0:=by
    have a9:=hasDerivWithinAt_iff_tendsto_slope.mp (b1 0 hq)
    have c9:(𝓝[Q1 \ {0}] (0:Q)).NeBot:=by
     rw[nhdsWithin_neBot];intro s hs;obtain ⟨δ,c2,h⟩:=Metric.mem_nhds_iff.mp hs;have a0:0< min (δ/2) (1/2):=lMn (by positivity) (by norm_num)
     refine ⟨min (δ/2) (1/2),h (by rw[Metric.mem_ball,rDe,sZ,aOp a0];exact (mnL _ _).trans_lt (by linarith)),⟨⟨a0.le,(mnR _ _).trans (by norm_num)⟩,a0.ne'⟩⟩
    refine ge_of_tendsto a9 ?_
    filter_upwards [smN] with x hx
    rw[slope_def_field];exact dL0 (sbN.mpr (a2 hx.1)) (sbN.mpr hx.1.1)
   exact ⟨by simp,by dsimp only[L1];linarith⟩
 · rcases eq_or_lt_of_le hq.2 with rfl | hq1
   · have b0:0<=d2 g 1:=by
      by_contra hneg
      push Not at hneg;have u:ContinuousOn (d2 g) Q1:=(show ContDiffOn Q 0 (d2 g) Q1 from (show ContDiffOn Q 1 (d1 g) Q1 from hg.derivWithin (udQ) (by norm_num)).derivWithin (udQ) (by norm_num)).continuousOn
      have j:0 < |d2 g 1|/2:=hfP (abs_pos.mpr hneg.ne);obtain ⟨δ,c2,k⟩:=mCo.mp u 1 hq (|d2 g 1|/2) j;let e:Q:=max (1/2) (1-δ/2);have t:e< 1:=by dsimp only[e];exact max_lt (by norm_num) (by linarith)
      have l:e∈Q1:=⟨(by norm_num:(0:Q)<=1/2).trans (lMl _ _),t.le⟩
      have a3:∀ y∈Ico e 1,0< d1 g y:=by
       intro y hy;have h:Icc y 1⊆Q1:=λ z hz=>⟨l.1.trans (hy.1.trans hz.1),hz.2⟩
       obtain ⟨ξ,a1,d⟩:=exists_hasDerivAt_eq_slope (d1 g) (d2 g) hy.2 ((show ContDiffOn Q 1 (d1 g) Q1 from hg.derivWithin (udQ) (by norm_num)).continuousOn.mono h) (λ z hz=>(c3 z (h (iicC hz))).hasDerivAt (iCn (lLt (by linarith [l.1,hy.1]) hz.1) hz.2))
       have a5:d2 g ξ< 0:=by
        have b4:dist ξ 1< δ:=by
         rw[rDe,abs_of_neg (by linarith [a1.2])]
         linarith [a1.1,hy.1,lMr (1/2:Q) (1-δ/2)]
        have a7:=k ξ (h (iicC a1)) b4;rw[rDe,abs_of_neg hneg] at a7;linarith [abs_lt.mp a7]
       rw[b5,zero_sub] at d;have v:0< 1-y:=sbP.mpr hy.2;have h1:-d1 g y=d2 g ξ*(1-y):=(div_eq_iff v.ne').mp d.symm;nlinarith
      have m:Icc e 1⊆Q1:=λ z hz=>⟨l.1.trans hz.1,hz.2⟩
      obtain ⟨η,a6,o⟩:=exists_hasDerivAt_eq_slope g (d1 g) t (hg.continuousOn.mono m) (λ z hz=>(b1 z (m (iicC hz))).hasDerivAt (iCn (lLt l.1 hz.1) hz.2))
      have b8:0< d1 g η:=a3 η ⟨a6.1.le,a6.2⟩;have v:0< 1-e:=sbP.mpr t;have h1:g 1-g e=d1 g η*(1-e):=(div_eq_iff v.ne').mp o.symm;have c6:g 1<=g e:=a2 l;nlinarith
     exact ⟨by simp[b5],by dsimp only[L1];linarith [b5]⟩
   · have i:d1 g q=0:=by
      have c1:IsLocalMin g q:=a2.isLocalMin (iCn hq0 hq1);exact c1.hasDerivAt_eq_zero ((b1 q hq).hasDerivAt (iCn hq0 hq1))
     have b0:0<=d2 g q:=by
      by_contra hneg
      push Not at hneg;have u:ContinuousOn (d2 g) Q1:=(show ContDiffOn Q 0 (d2 g) Q1 from (show ContDiffOn Q 1 (d1 g) Q1 from hg.derivWithin (udQ) (by norm_num)).derivWithin (udQ) (by norm_num)).continuousOn
      have j:0 < |d2 g q|/2:=hfP (abs_pos.mpr hneg.ne);obtain ⟨δ,c2,k⟩:=mCo.mp u q hq (|d2 g q|/2) j;let r:Q:=min ((1-q)/2) (δ/2);have c4:0< r:=lMn (by linarith) (by linarith)
      have w:q+r∈Q1:=⟨by linarith,by linarith [mnL ((1-q)/2) (δ/2)]⟩
      have a4:∀ y∈Ioc q (q+r),d1 g y< 0:=by
       intro y hy;have h:Icc q y⊆Q1:=λ z hz=>⟨hq0.le.trans hz.1,hz.2.trans (hy.2.trans w.2)⟩
       obtain ⟨ξ,a1,d⟩:=exists_hasDerivAt_eq_slope (d1 g) (d2 g) hy.1 ((show ContDiffOn Q 1 (d1 g) Q1 from hg.derivWithin (udQ) (by norm_num)).continuousOn.mono h) (λ z hz=>(c3 z (h (iicC hz))).hasDerivAt (iCn (hq0.trans hz.1) (lLl hz.2 (hy.2.trans (by linarith [mnL ((1-q)/2) (δ/2)])))))
       have a5:d2 g ξ< 0:=by
        have b4:dist ξ q< δ:=by
         rw[rDe,aOp (by linarith [a1.1])]
         linarith [a1.2,hy.2,mnR ((1-q)/2) (δ/2)]
        have a7:=k ξ (h (iicC a1)) b4;rw[rDe,abs_of_neg hneg] at a7;linarith [abs_lt.mp a7]
       rw[i,sZ] at d;have v:0< y-q:=sbP.mpr hy.1;have h1:d1 g y=d2 g ξ*(y-q):=(div_eq_iff v.ne').mp d.symm;nlinarith
      have m:Icc q (q+r)⊆Q1:=λ z hz=>⟨hq0.le.trans hz.1,hz.2.trans w.2⟩
      obtain ⟨η,a6,o⟩:=exists_hasDerivAt_eq_slope g (d1 g) (by linarith:q< q+r) (hg.continuousOn.mono m) (λ z hz=>(b1 z (m (iicC hz))).hasDerivAt (iCn (hq0.trans hz.1) (lLl hz.2 (by linarith [mnL ((1-q)/2) (δ/2)]))))
      have c0:d1 g η< 0:=a4 η ⟨a6.1,a6.2.le⟩;have h1:g (q+r)-g q=d1 g η*((q+r)-q):=(div_eq_iff (by linarith:(q+r)-q≠0)).mp o.symm
      have c5:g q<=g (q+r):=a2 w;nlinarith
     exact ⟨by simp[i],by dsimp only[L1];rw[i,aZ];positivity⟩
lemma vc {a b m:Q} {z:Q->Q->Q} (j:ContinuousOn (uncurry z) (Q1×ˢIcc a b)):IsClosed {t∈Icc a b | ∃ q∈Q1,z q t<=m}:=by
 let e:Set (Q × Q):=(Q1×ˢIcc a b) ∩ uncurry z ⁻¹' Iic m;have d:IsClosed e:=j.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) isClosed_Iic;have h:IsCompact e:=(iCp.prod iCp).of_isClosed_subset d Set.inter_subset_left
 have i:Prod.snd '' e={t∈Icc a b | ∃ q∈Q1,z q t<=m}:=by
  ext t;simp only[Set.mem_image,e,Set.mem_inter_iff,Set.mem_prod,Set.mem_preimage,Set.mem_Iic,Set.mem_ofPred_eq,uncurry_apply_pair,Prod.exists];constructor
  · rintro ⟨q,t',⟨⟨hq,ht'⟩,hle⟩,rfl⟩;exact ⟨ht',q,hq,hle⟩
  · rintro ⟨ht,q,hq,hle⟩;exact ⟨q,t,⟨⟨hq,ht⟩,hle⟩,rfl⟩
 rw[<-i];exact (h.image cS).isClosed
lemma z28 {δ:Q} (f2:0< δ) {U b c:Q->Q->Q} (hU:C21_1D (Ioo 0 δ) (Ico 0 δ) U) (f6:∀ t∈Ioo 0 δ,d1 (U · t) 1=0) (c9:∀ q∈Q1,0< U q 0) (hb:ContinuousOn (uncurry b) (Q1×ˢIoo 0 δ)) (hc:ContinuousOn (uncurry c) (Q1×ˢIoo 0 δ)) (e0:∀ q∈Ico (0:Q) 1,∀ t∈Ioo 0 δ,deriv (U q) t=L1 (U · t) q-4*q*d1 (U · t) q*b q t-c q t*U q t):∀ q∈Q1,∀ t∈Ioo 0 δ,0< U q t:=by
 intro c6 b6 a3 a4;let S:Q:=(a3+δ)/2;have hS:a3< S/\S< δ:=⟨by dsimp only[S];linarith [a4.2],by dsimp only[S];linarith [a4.2]⟩
 have c4:0< S:=a4.1.trans hS.1
 have b4:∀ q∈Q1,∀ t∈Ioo 0 δ,deriv (U q) t=L1 (U · t) q-4*q*d1 (U · t) q*b q t-c q t*U q t:=by
  intro q hq t m;have cL:ContinuousOn (λ x=>deriv (U x) t) Q1:=hU.2.2.2.2.2.comp (cId.prodMk cCn).continuousOn λ _ hx=>⟨hx,m⟩
  have c1:ContinuousOn (d1 (U · t)) Q1:=hU.2.2.1.comp (cId.prodMk cCn).continuousOn λ _ hx=>⟨hx,m⟩
  have c2:ContinuousOn (d2 (U · t)) Q1:=hU.2.2.2.1.comp (cId.prodMk cCn).continuousOn λ _ hx=>⟨hx,m⟩
  have cU:ContinuousOn (U · t) Q1:=hU.1.comp (cId.prodMk cCn).continuousOn λ _ hx=>⟨hx,iicS m⟩
  have cb:ContinuousOn (b · t) Q1:=hb.comp (cId.prodMk cCn).continuousOn λ _ hx=>⟨hx,m⟩
  have cc:ContinuousOn (c · t) Q1:=hc.comp (cId.prodMk cCn).continuousOn λ _ hx=>⟨hx,m⟩
  have cR:ContinuousOn (λ x=>L1 (U · t) x-4*x*d1 (U · t) x*b x t-c x t*U x t) Q1:=((coC.mul ((coI.mul c2).add c1)).sub (((coC.mul coI).mul c1).mul cb)).sub (cc.mul cU)
  have f5:closure (Ico (0:Q) 1)=Q1:=closure_Ico (by norm_num:(0:Q)≠1)
  exact eoCl (λ x hx=>e0 x hx t m) cL cR iCco f5.ge hq
 have f8:ContinuousOn (U · 0) Q1:=hU.1.comp (cId.prodMk cCn).continuousOn λ _ hx=>⟨hx,⟨lRf,f2⟩⟩
 obtain ⟨e4,d9,d3⟩:=iCp.exists_isMinOn ⟨0,lRf,by norm_num⟩ f8
 let o:Q:=U e4 0;have e9:0< o:=c9 e4 d9;have f4:=(iCp.prod iCp).uniformContinuousOn_of_continuous (hU.1.mono (pmR λ s hs=>⟨hs.1,hs.2.trans_lt hS.2⟩))
 obtain ⟨η,g3,b9⟩:=mUc.mp f4 (o/2) (by positivity)
 let e:Q:=min (S/2) (η/2);have l:0< e/\e< S:=⟨lMn (by positivity) (by positivity),(mnL _ _).trans_lt (by linarith)⟩
 have a1:∀ q∈Q1,∀ t∈Icc 0 e,o/2< U q t:=by
  intro q hq t m
  have hd:dist (q,t) (q,0)< η:=by
   rw[pDe,dist_self,mxR dist_nonneg,rDe,sZ,aOn m.1];exact m.2.trans_lt ((mnR _ _).trans_lt (by linarith))
  have b8:=b9 (q,t) ⟨hq,m.1,m.2.trans l.2.le⟩ (q,0) ⟨hq,lRf,c4.le⟩ hd;change dist (U q t) (U q 0)< o/2 at b8;rw[rDe] at b8;have g4:o<=U q 0:=d3 hq;linarith [abs_lt.mp b8]
 have c3:ContinuousOn (uncurry c) (Q1×ˢIcc (e/2) S):=hc.mono (pmR λ s hs=>⟨by linarith [l.1,hs.1],hs.2.trans_lt hS.2⟩)
 obtain ⟨Mc,f7⟩:=(iCp.prod iCp).exists_bound_of_continuousOn c3;let K:Q:=max Mc 0+1
 have d5:∀ q∈Q1,∀ t∈Icc (e/2) S,1<=K-c q t:=by
  intro q hq t m;have h1:=f7 (q,t) ⟨hq,m⟩;change ‖c q t‖<=Mc at h1;rw[rNa] at h1;dsimp only[K];linarith [lMl Mc 0,le_abs_self (c q t)]
 let z (q t:Q):Q:=exp (K*t)*U q t
 suffices hz:∀ q∈Q1,∀ t∈Icc (e/2) S,o/4< z q t by
  rcases le_or_gt a3 (e/2) with hle | hgt
  · exact lt_trans (by positivity) (a1 c6 b6 a3 ⟨a4.1.le,hle.trans (by linarith [l.1])⟩)
  · have f3:=hz c6 b6 a3 ⟨hgt.le,hS.1.le⟩
    have b0:0< exp (K*a3):=eP _;dsimp only[z] at f3;nlinarith
 by_contra hbad
 push Not at hbad;let b1:Set Q:={t∈Icc (e/2) S | ∃ q∈Q1,z q t<=o/4};obtain ⟨e5,c7,f1,b7,e6⟩:=hbad;have a9:b1.Nonempty:=⟨f1,b7,e5,c7,e6⟩;have w:BddBelow b1:=⟨e/2,λ _ m=>m.1.1⟩
 let tS:Q:=sInf b1;have h:tS∈Icc (e/2) S:=⟨le_csInf a9 λ _ m=>m.1.1,(csInf_le w ⟨b7,e5,c7,e6⟩).trans b7.2⟩
 have a8:ContinuousOn (uncurry z) (Q1×ˢIcc (e/2) S):=(coExp.comp (cCn.mul cS)).continuousOn.mul (hU.1.mono (pmR λ s hs=>⟨by linarith [l.1,hs.1],hs.2.trans_lt hS.2⟩))
 have a7:tS∈b1:=(vc a8).csInf_mem a9 w;obtain ⟨d,k,u⟩:=a7.2
 have v:e/2< tS:=by
  rcases eq_or_lt_of_le h.1 with heq | b8
  · exfalso
    have f9:0<=K:=by dsimp only[K];linarith [lMr Mc 0]
    have f0:1<=exp (K*(e/2)):=Real.one_le_exp (by positivity)
    have hu:=a1 d k (e/2) ⟨by positivity,by linarith [l.1]⟩
    rw[<-heq] at u;dsimp only[z] at u;nlinarith
  · exact b8
 have a2:∀ q∈Q1,∀ t∈Ico (e/2) tS,o/4< z q t:=by
  intro q hq t m
  by_contra hle;push Not at hle
  exact not_lt_of_ge (csInf_le w ⟨⟨m.1,m.2.le.trans h.2⟩,q,hq,hle⟩) m.2
 have d7:(𝓝[Ico (e/2) tS] tS).NeBot:=by
  rw[nhdsWithin_neBot];intro s hs;obtain ⟨r,hr,d8⟩:=Metric.mem_nhds_iff.mp hs;refine ⟨max (e/2) (tS-r/2),d8 ?_,lMl _ _,max_lt v (by linarith)⟩
  rw[Metric.mem_ball,rDe,abs_of_neg (by linarith [max_lt v (by linarith:tS-r/2< tS)])]
  linarith [lMr (e/2) (tS-r/2)]
 have a0:∀ q∈Q1,o/4<=z q tS:=by
  intro q hq;have d4:Tendsto (λ t=>z q t) (𝓝[Ico (e/2) tS] tS) (𝓝 (z q tS)):=((a8.comp (cCn.prodMk cId).continuousOn λ t m=>⟨hq,m⟩) tS h).tendsto.mono_left (nhdsWithin_mono tS λ t m=>⟨m.1,m.2.le.trans h.2⟩)
  exact ge_of_tendsto d4 (by filter_upwards [smN] with t m;exact (a2 q hq t m).le)
 have j:z d tS=o/4:=le_antisymm u (a0 d k);have i:tS∈Ioo 0 δ:=⟨by linarith [l.1,v],h.2.trans_lt hS.2⟩
 have a6:HasDerivAt (z d) (exp (K*tS)*(deriv (U d) tS+K*U d tS)) tS:=by
  have e3:HasDerivAt (U d) (deriv (U d) tS) tS:=((hU.2.2.2.2.1 d k).differentiableOn (by norm_num) tS i).differentiableAt (ioO.mem_nhds i) |>.hasDerivAt
  have e2:HasDerivAt (λ t=>exp (K*t)) (K*exp (K*tS)) tS:=((Real.hasDerivAt_exp (K*tS)).comp tS ((hdI tS).const_mul K)).congr_deriv (by ring)
  exact (e2.mul e3).congr_deriv (by ring)
 have a5:exp (K*tS)*(deriv (U d) tS+K*U d tS)<=0:=by
  have e1:Tendsto (slope (z d) tS) (𝓝[Ico (e/2) tS] tS) (𝓝 (exp (K*tS)*(deriv (U d) tS+K*U d tS))):=(hdTs.mp a6).mono_left (nhdsWithin_mono tS λ _ m=>m.2.ne)
  refine lOt e1 ?_
  filter_upwards [smN] with t m
  rw[slope_def_field];exact div_nonpos_of_nonneg_of_nonpos (by linarith [a2 d k t m,j]) (by linarith [m.2])
 have d0:IsMinOn (U · tS) Q1 d:=by
  intro q hq;have b0:0< exp (K*tS):=eP _;have h1:=a0 q hq;dsimp only[z] at h1 j;exact le_of_mul_le_mul_left (j.le.trans h1) b0
 obtain ⟨c0,b5⟩:=v6 (hU.2.1 tS i) (f6 tS i) k d0;have b3:=b4 d k tS i;have g5:=d5 d k tS h;have b0:0< exp (K*tS):=eP _
 have c8:exp (K*tS)*(deriv (U d) tS+K*U d tS)=exp (K*tS)*L1 (U · tS) d+(K-c d tS)*z d tS:=by
  rw[b3]
  have h4:4*d*d1 (U · tS) d*b d tS=0:=by
   calc 4*d*d1 (U · tS) d*b d tS
        =4*(d*d1 (U · tS) d)*b d tS:=by ring
        _ = 0:=by rw[c0];ring
  rw[h4];dsimp only[z];ring
 rw[c8,j] at a5;nlinarith [mL0 b0.le b5]
lemma j50 {δ:Q} (e3:0< δ) {W V:Q->Q->Q} (hW:C21_1D (Ioo 0 δ) (Ico 0 δ) W) (e5:∀ t∈Ioo 0 δ,d1 (W · t) 1=0) (b9:∀ q∈Q1,0< W q 0) (c5:∀ q∈Q1,∀ t∈Ioo 0 δ,0< V q t) (b2:ContinuousOn (uncurry V) (Q1×ˢIoo 0 δ)) (d0:∀ q∈Ico (0:Q) 1,∀ t∈Ioo 0 δ,deriv (W q) t=L1 (W · t) q-W q t+V q t):∀ q∈Q1,∀ t∈Ioo 0 δ,0< W q t:=by
 intro c7 b8 a7 a6;let S:Q:=(a7+δ)/2;have hS:a7< S/\S< δ:=⟨by dsimp only[S];linarith [a6.2],by dsimp only[S];linarith [a6.2]⟩
 have b0:∀ q∈Q1,∀ t∈Ioo 0 δ,deriv (W q) t=L1 (W · t) q-W q t+V q t:=by
  intro q hq t u;have cL:=hW.2.2.2.2.2.comp (cId.prodMk cCn).continuousOn λ _ hx=>⟨hx,u⟩
  have c1:=hW.2.2.1.comp (cId.prodMk cCn).continuousOn λ _ hx=>⟨hx,u⟩
  have c2:=hW.2.2.2.1.comp (cId.prodMk cCn).continuousOn λ _ hx=>⟨hx,u⟩
  have cW:=hW.1.comp (cId.prodMk cCn).continuousOn λ _ hx=>⟨hx,iicS u⟩
  have cV:=b2.comp (cId.prodMk cCn).continuousOn λ _ hx=>⟨hx,u⟩
  have cR:ContinuousOn (λ x=>L1 (W · t) x-W x t+V x t) Q1:=((coC.mul ((coI.mul c2).add c1)).sub cW).add cV
  exact eoCl (λ x hx=>d0 x hx t u) cL cR iCco (closure_Ico (by norm_num:(0:Q)≠1)).ge hq
 have e6:ContinuousOn (W · 0) Q1:=hW.1.comp (cId.prodMk cCn).continuousOn λ _ hx=>⟨hx,⟨lRf,e3⟩⟩
 obtain ⟨d7,c9,c3⟩:=iCp.exists_isMinOn ⟨0,lRf,by norm_num⟩ e6
 let a0:Q:=W d7 0;have e1:0< a0:=b9 d7 c9;let z (q t:Q):Q:=exp (2*t)*W q t
 suffices hz:∀ q∈Q1,∀ t∈Icc 0 S,a0/2< z q t by
  have e4:=hz c7 b8 a7 ⟨a6.1.le,hS.1.le⟩;have a5:0< exp (2*a7):=eP _;dsimp only[z] at e4;nlinarith
 by_contra hbad
 push Not at hbad;obtain ⟨d8,b4,e2,b3,d9⟩:=hbad;let a8:Set Q:={t∈Icc 0 S | ∃ q∈Q1,z q t<=a0/2};have a4:a8.Nonempty:=⟨e2,b3,d8,b4,d9⟩;have m:BddBelow a8:=⟨0,λ _ u=>u.1.1⟩
 let tS:Q:=sInf a8;have h:tS∈Icc 0 S:=⟨le_csInf a4 λ _ u=>u.1.1,(csInf_le m ⟨b3,d8,b4,d9⟩).trans b3.2⟩
 have a3:ContinuousOn (uncurry z) (Q1×ˢIcc 0 S):=(coExp.comp (cCn.mul cS)).continuousOn.mul (hW.1.mono (pmR λ s hs=>⟨hs.1,hs.2.trans_lt hS.2⟩))
 have a2:tS∈a8:=(vc a3).csInf_mem a4 m;obtain ⟨d,k,i⟩:=a2.2
 have l:0< tS:=by
  rcases eq_or_lt_of_le h.1 with heq | hlt
  · exfalso;rw[<-heq] at i;dsimp only[z] at i;simp at i
    have e0:a0<=W d 0:=c3 k;linarith
  · exact hlt
 have w:∀ q∈Q1,∀ t∈Ico 0 tS,a0/2< z q t:=by
  intro q hq t u
  by_contra hle;push Not at hle
  exact not_lt_of_ge (csInf_le m ⟨⟨u.1,u.2.le.trans h.2⟩,q,hq,hle⟩) u.2
 have c6:(𝓝[Ico 0 tS] tS).NeBot:=by
  rw[nhdsWithin_neBot];intro s hs;obtain ⟨r,hr,c8⟩:=Metric.mem_nhds_iff.mp hs;refine ⟨max 0 (tS-r/2),c8 ?_,lMl _ _,max_lt l (by linarith)⟩
  rw[Metric.mem_ball,rDe,abs_of_neg (by linarith [max_lt l (by linarith:tS-r/2< tS)])]
  linarith [lMr (0:Q) (tS-r/2)]
 have v:∀ q∈Q1,a0/2<=z q tS:=by
  intro q hq;have c4:Tendsto (λ t=>z q t) (𝓝[Ico 0 tS] tS) (𝓝 (z q tS)):=((a3.comp (cCn.prodMk cId).continuousOn λ t u=>⟨hq,u⟩) tS h).tendsto.mono_left (nhdsWithin_mono tS λ t u=>⟨u.1,u.2.le.trans h.2⟩)
  exact ge_of_tendsto c4 (by filter_upwards [smN] with t u;exact (w q hq t u).le)
 have j:z d tS=a0/2:=le_antisymm i (v d k);have e:tS∈Ioo 0 δ:=⟨l,h.2.trans_lt hS.2⟩
 have a1:HasDerivAt (z d) (exp (2*tS)*(deriv (W d) tS+2*W d tS)) tS:=by
  have d5:HasDerivAt (W d) (deriv (W d) tS) tS:=((hW.2.2.2.2.1 d k).differentiableOn (by norm_num) tS e).differentiableAt (ioO.mem_nhds e) |>.hasDerivAt
  have d4:HasDerivAt (λ t=>exp (2*t)) (2*exp (2*tS)) tS:=((Real.hasDerivAt_exp (2*tS)).comp tS ((hdI tS).const_mul 2)).congr_deriv (by ring)
  exact (d4.mul d5).congr_deriv (by ring)
 have o:exp (2*tS)*(deriv (W d) tS+2*W d tS)<=0:=by
  have d3:Tendsto (slope (z d) tS) (𝓝[Ico 0 tS] tS) (𝓝 (exp (2*tS)*(deriv (W d) tS+2*W d tS))):=(hdTs.mp a1).mono_left (nhdsWithin_mono tS λ _ u=>u.2.ne)
  refine lOt d3 ?_
  filter_upwards [smN] with t u
  rw[slope_def_field];exact div_nonpos_of_nonneg_of_nonpos (by linarith [w d k t u,j]) (by linarith [u.2])
 have c0:IsMinOn (W · tS) Q1 d:=by
  intro q hq;have a5:0< exp (2*tS):=eP _;have h1:=v q hq;dsimp only[z] at h1 j;exact le_of_mul_le_mul_left (j.le.trans h1) a5
 obtain ⟨_,b1⟩:=v6 (hW.2.1 tS e) (e5 tS e) k c0;have a9:=b0 d k tS e;have a5:0< exp (2*tS):=eP _;have d6:=c5 d k tS e;rw[a9] at o;have b7:exp (2*tS)*(L1 (W · tS) d-W d tS+V d tS+2*W d tS)=exp (2*tS)*L1 (W · tS) d+z d tS+exp (2*tS)*V d tS:=by dsimp only[z];ring
 rw[b7,j] at o;nlinarith [mL0 a5.le b1,mPs a5 d6]
end
end SogaLocalOps
namespace SogaLocalKernels
open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal InnerProductSpace
open ResolventHeat DiskOperator SogaRadial SogaBridge SogaDuhamel SogaAgmon SogaLocalOps
noncomputable section
lemma mK {a b:Q} (d:Ioc a b⊆Ioc (0:Q) 1):μq.restrict (Ioc a b)=volume.restrict (Ioc a b):=by
 change (volume.restrict (Ioc (0:Q) 1)).restrict (Ioc a b)=volume.restrict (Ioc a b);rw[mRr mIc,Set.inter_eq_left.mpr d]
def gen2 (τ:Q):H →L[Z] H:=gen S (τ/2)*gen S (τ/2)
def gen3 (τ:Q):H →L[Z] H:=gen S (τ/3)*gen S (τ/3)*gen S (τ/3)
lemma y41 {E:Type} [NACG E] [IPS Z E] [CS E] (T:E →L[Z] E) {a b:Q} (i:0< a) (h:0< b):gen T (a+b)=gen T a*heat T b:=by
 have e:gS (a+b)=λ μ=>gS a μ*htS b μ:=by
  ext μ
  by_cases hμ:μ<=0
  · simp[gS,htS,j0 hμ]
  · have d:0< μ:=lNg hμ
    simp only[gS,htS,kb d];rw[div_mul_eq_mul_div,<-eAd];congr 2;ring
 rw[gen,e,cfc_mul (gS a) (htS b) T
  (zy i).continuousOn (y4 h).continuousOn]
 rfl
lemma y45 {E:Type} [NACG E] [IPS Z E] [CS E] (T:E →L[Z] E) {a b:Q} (i:0< a) (h:0< b):gen T (a+b)=heat T a*gen T b:=by
 have e:gS (a+b)=λ μ=>htS a μ*gS b μ:=by
  ext μ
  by_cases hμ:μ<=0
  · simp[gS,htS,j0 hμ]
  · have d:0< μ:=lNg hμ
    simp only[gS,htS,kb d];rw[mul_div_assoc',<-eAd];congr 2;ring
 rw[gen,e,cfc_mul (htS a) (gS b) T
  (y4 i).continuousOn (zy h).continuousOn]
 rfl
lemma w4 {a b:Q} (e:0< a) (d:0< b):gen S (a+b)=gen S a*heat S b:=y41 S e d
lemma z40 {a b:Q} (e:0< a) (d:0< b):gen S (a+b)=heat S a*gen S b:=y45 S e d
lemma j63 {a b c d:Q} (q:0< a) (o:0< b) (m:0< c) (l:0< d) (j:a+b=c+d):gen S a*gen S b=gen S c*gen S d:=by
 have h:∀ {E:Type} [NACG E] [IPS Z E] [CS E] (T:E →L[Z] E),gen T a*gen T b=gen T c*gen T d:=by
  intro E _ _ _ T
  have k:(λ μ=>gS a μ*gS b μ)=λ μ=>gS c μ*gS d μ:=by
   ext μ
   by_cases hμ:μ<=0
   · simp[gS,j0 hμ]
   · have e:0< μ:=lNg hμ
     simp only[gS,kb e];rw[div_mul_div_comm,div_mul_div_comm,<-eAd,<-eAd];have i:-a/μ+-b/μ=-c/μ+-d/μ:=by rw[<-add_div,<-add_div];congr 1;linarith
     rw[i]
  rw[gen,gen,gen,gen,<-cfc_mul (gS a) (gS b) T (zy q).continuousOn (zy o).continuousOn,<-cfc_mul (gS c) (gS d) T (zy m).continuousOn (zy l).continuousOn,k]
 exact h S
lemma j45 {a b:Q} (e:0< a) (d:0< b):gen2 (a+b)=gen S a*gen S b:=j63 (hfP (add_pos e d)) (hfP (add_pos e d)) e d (by ring)
lemma y54 {a b:Q} (e:0< a) (h:0< b):gen2 (a+b)=gen2 a*heat S b:=by
 have d:a+b=a/2+(a/2+b):=by ring
 rw[d,j45 (hfP e) (by linarith),w4 (hfP e) h,<-mAs]
 rfl
lemma y60 {a b:Q} (m:0< a) (l:0< b):gen3 (a+b)=gen2 a*gen S b:=by
 have o:0< a+b:=add_pos m l
 have i:∀ {E:Type} [NACG E] [IPS Z E] [CS E] (T:E →L[Z] E),gen T ((a+b)/3)*gen T ((a+b)/3)*gen T ((a+b)/3)=gen T (a/2)*gen T (a/2)*gen T b:=by
  intro E _ _ _ T;have r:0< (a+b)/3:=by positivity
  have t:0< a/2:=hfP m
  have q:(λ μ=>gS ((a+b)/3) μ*gS ((a+b)/3) μ*gS ((a+b)/3) μ)=λ μ=>gS (a/2) μ*gS (a/2) μ*gS b μ:=by
   ext μ
   by_cases hμ:μ<=0
   · simp[gS,j0 hμ]
   · have h:0< μ:=lNg hμ
     simp only[gS,kb h];rw[div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,<-eAd,<-eAd,<-eAd,<-eAd];have j:-((a+b)/3)/μ+-((a+b)/3)/μ+-((a+b)/3)/μ=-(a/2)/μ+-(a/2)/μ+-b/μ:=by field_simp[h.ne'];ring
     rw[j]
  have d:ContinuousOn (gS ((a+b)/3)) (spectrum Q T):=(zy r).continuousOn;have e:ContinuousOn (gS (a/2)) (spectrum Q T):=(zy t).continuousOn;have k:ContinuousOn (gS b) (spectrum Q T):=(zy l).continuousOn;rw[gen,gen,gen,<-cfc_mul (gS ((a+b)/3)) (gS ((a+b)/3)) T d d,<-cfc_mul (λ μ=>gS ((a+b)/3) μ*gS ((a+b)/3) μ) (gS ((a+b)/3)) T (d.mul d) d,<-cfc_mul (gS (a/2)) (gS (a/2)) T e e,<-cfc_mul (λ μ=>gS (a/2) μ*gS (a/2) μ) (gS b) T (e.mul e) k,q]
 exact i S
lemma y92 {τ:Q} (d:0< τ):S*gen2 τ=gen S τ:=by
 dsimp only[gen2];rw[<-mAs,<-ya S zn (hfP d),<-z40 (hfP d) (hfP d),add_halves]
lemma j65 {τ:Q} (e:0< τ):S*gen3 τ=gen2 τ:=by
 dsimp only[gen3];have d:0< τ/3:=by positivity
 rw[<-mAs,<-mAs,<-ya S zn d,<-z40 d d,<-j45 (add_pos d d) d];congr 1;ring
lemma j8 {τ:Q} (i:0< τ):HasDerivAt (gen S) (-gen2 τ) τ:=by
 let a:Q:=τ/2;have o:0< a:=hfP i
 have k:gen S =ᶠ[𝓝 τ] λ t=>gen S a*heat S (t-a):=by
  filter_upwards [Ioi_mem_nhds (show a< τ by dsimp only[a];linarith)] with t m
  have j:0< t-a:=sbP.mpr m;have h:a+(t-a)=t:=by ring
  conv_lhs=>rw[<-h]
  exact w4 o j
 have e:HasDerivAt (λ t=>heat S (t-a)) (-gen S (τ-a)) τ:=by
  have q:=(zs (show 0< τ-a by dsimp only[a];linarith)).tendsto_slope_zero
  rw[hasDerivAt_iff_tendsto_slope_zero];refine q.congr λ t=>?_
  simp only[add_sub_right_comm]
 have l:HasDerivAt (λ t=>(ContinuousLinearMap.mul Q (H →L[Z] H) (gen S a)) (heat S (t-a))) ((ContinuousLinearMap.mul Q (H →L[Z] H) (gen S a)) (-gen S (τ-a))) τ:=(ContinuousLinearMap.mul Q (H →L[Z] H) (gen S a)).hasFDerivAt.comp_hasDerivAt τ e
 have d:(ContinuousLinearMap.mul Q (H →L[Z] H) (gen S a)) (-gen S (τ-a))=-gen2 τ:=by
  change gen S a*(-gen S (τ-a))=-gen2 τ;rw[mul_neg,show τ-a=τ/2 by dsimp only[a];ring]
  rfl
 rw[d] at l;exact l.congr_of_eventuallyEq k
lemma kh {τ:Q} (i:0< τ):HasDerivAt gen2 (-gen3 τ) τ:=by
 let a:Q:=τ/2;have m:0< a:=hfP i
 have k:gen2 =ᶠ[𝓝 τ] λ t=>gen2 a*heat S (t-a):=by
  filter_upwards [Ioi_mem_nhds (show a< τ by dsimp only[a];linarith)] with t o
  have j:0< t-a:=sbP.mpr o;have h:a+(t-a)=t:=by ring
  conv_lhs=>rw[<-h]
  exact y54 m j
 have e:HasDerivAt (λ t=>heat S (t-a)) (-gen S (τ-a)) τ:=by
  have q:=(zs (show 0< τ-a by dsimp only[a];linarith)).tendsto_slope_zero
  rw[hasDerivAt_iff_tendsto_slope_zero];refine q.congr λ t=>?_
  simp only[add_sub_right_comm]
 have l:HasDerivAt (λ t=>(ContinuousLinearMap.mul Q (H →L[Z] H) (gen2 a)) (heat S (t-a))) ((ContinuousLinearMap.mul Q (H →L[Z] H) (gen2 a)) (-gen S (τ-a))) τ:=(ContinuousLinearMap.mul Q (H →L[Z] H) (gen2 a)).hasFDerivAt.comp_hasDerivAt τ e
 have d:(ContinuousLinearMap.mul Q (H →L[Z] H) (gen2 a)) (-gen S (τ-a))=-gen3 τ:=by
  change gen2 a*(-gen S (τ-a))=-gen3 τ;rw[mul_neg,<-y60 m (show 0< τ-a by dsimp only[a];linarith)]
  congr 2;ring
 rw[d] at l;exact l.congr_of_eventuallyEq k
lemma y23 {τ:Q} (d:0< τ):‖gen2 τ‖<=4/τ^2:=by
 dsimp only[gen2];have e:0< τ/2:=hfP d
 calc ‖gen S (τ/2)*gen S (τ/2)‖
      <=‖gen S (τ/2)‖*‖gen S (τ/2)‖:=ContinuousLinearMap.opNorm_comp_le _ _
      _<=(1/(τ/2))*(1/(τ/2)):=mLm (ResolventHeat.norm_gen_le S e)
        (ResolventHeat.norm_gen_le S e) (nNn _) (by positivity)
      _ = 4/τ^2:=by field_simp[d.ne'];ring
lemma k10 {τ:Q} (e:0< τ):‖gen3 τ‖<=27/τ^3:=by
 dsimp only[gen3];have i:0< τ/3:=by positivity
 have d:=ResolventHeat.norm_gen_le S i;have h:‖gen S (τ/3)*gen S (τ/3)‖<=(1/(τ/3))*(1/(τ/3)):=(ContinuousLinearMap.opNorm_comp_le _ _).trans (mLm d d (nNn _) (by positivity))
 calc ‖gen S (τ/3)*gen S (τ/3)*gen S (τ/3)‖
      <=‖gen S (τ/3)*gen S (τ/3)‖*‖gen S (τ/3)‖:=ContinuousLinearMap.opNorm_comp_le _ _
      _<=((1/(τ/3))*(1/(τ/3)))*(1/(τ/3)):=mLm h d (nNn _) (by positivity)
      _ = 27/τ^3:=by field_simp[e.ne'];ring
lemma y90 {τ:Q} (d:0< τ):‖B*gen2 τ‖<=2*√2/(τ*√τ):=by
 dsimp only[gen2];have i:0< τ/2:=hfP d;rw[<-mAs]
 calc ‖B*gen S (τ/2)*gen S (τ/2)‖
      <=‖B*gen S (τ/2)‖*‖gen S (τ/2)‖:=ContinuousLinearMap.opNorm_comp_le _ _
      _<=(1/√(τ/2))*(1/(τ/2)):=mLm (vd i)
        (ResolventHeat.norm_gen_le S i) (nNn _) (by positivity)
      _ = 2*√2/(τ*√τ):=by
        rw[Real.sqrt_div d.le];have h:(√2:Q)≠0:=(sP.mpr zero_lt_two).ne';have e:(√τ:Q)≠0:=(sP.mpr d).ne';field_simp[d.ne',h,e]
lemma y91 {τ:Q} (e:0< τ):‖B*gen3 τ‖<=9*√3/(τ^2*√τ):=by
 dsimp only[gen3];have j:0< τ/3:=by positivity
 have i:=ResolventHeat.norm_gen_le S j;have k:‖B*gen S (τ/3)*gen S (τ/3)‖<=(1/√(τ/3))*(1/(τ/3)):=(ContinuousLinearMap.opNorm_comp_le _ _).trans (mLm (vd j) i (nNn _) (by positivity))
 rw[<-mAs,<-mAs]
 calc ‖B*gen S (τ/3)*gen S (τ/3)*gen S (τ/3)‖
      <=‖B*gen S (τ/3)*gen S (τ/3)‖*‖gen S (τ/3)‖:=ContinuousLinearMap.opNorm_comp_le _ _
      _<=((1/√(τ/3))*(1/(τ/3)))*(1/(τ/3)):=mLm k i (nNn _) (by positivity)
      _ = 9*√3/(τ^2*√τ):=by
        rw[Real.sqrt_div e.le];have h:(√3:Q)≠0:=(sP.mpr (by norm_num)).ne'
        have d:(√τ:Q)≠0:=(sP.mpr e).ne';field_simp[e.ne',h,d];ring
lemma j28 {τ:Q} (d:0< τ) {f:H} (e:IRH f):IRH (gen2 τ f):=je (hfP d) (je (hfP d) e)
lemma j96 {τ:Q} (d:0< τ) {f:H} (e:IRH f):IRH (gen3 τ f):=je (by positivity) (je (by positivity) (je (by positivity) e))
lemma kc {g:H} {τ j d:Q} (z:0< τ) (a3:0<=j) (b5:0<=d) (h0:‖S g‖<=j) (h1:‖g‖<=d/τ):‖rCLM g‖<=(j+d/2)*(1+1/√τ):=by
 rw[cmNl _ (by positivity)]
 intro ⟨p,hp⟩;rw[ja];let δ:Q:=min 1 τ;have e:0< δ:=lMn zero_lt_one z;have a6:δ<=1:=mnL _ _;have q:δ<=τ:=mnR _ _;let a:Q:=min p (1-δ);let b:Q:=a+δ;have a9:a∈Q1:=⟨le_min hp.1 (by linarith),(mnL _ _).trans hp.2⟩
 have c0:b∈Q1:=⟨by dsimp only[b];linarith [a9.1],by dsimp only[b,a];linarith [mnR p (1-δ)]⟩
 have t:p∈Icc a b:=by
  dsimp only[a,b];refine ⟨mnL _ _,?_⟩;rcases le_total p (1-δ) with h | h
  · rw[min_eq_left h];linarith
  · rw[min_eq_right h];linarith [hp.2]
 have i:Ioc a b⊆Ioc (0:Q) 1:=λ x hx=>⟨lLt a9.1 hx.1,hx.2.trans c0.2⟩
 have l:volume.real (Ioc a b)=δ:=by
  rw[Measure.real_def,rVol,ENNReal.toReal_ofReal (by dsimp only[b];linarith)]
  dsimp only[b];ring
 have a8:‖(1/δ)•∫ x in Ioc a b,repS g x ∂volume‖<=(1/√δ)*j:=by
  have a4:(S g:Q->Z) =ᵐ[volume.restrict (Ioc a b)] repS g:=by
   have:=ae_restrict_of_ae (s:=Ioc a b) (z46 g);rwa [mK i] at this
  rw[nSm,rNa,aOp (by positivity),<-iCa2 a4]
  have b9:‖∫ x in Ioc a b,(S g:Q->Z) x ∂volume‖<=√δ*‖S g‖:=by
   let χ:H:=indicatorConstLp 2 (s:=Ioc a b) mIc (measure_ne_top _ _) (1:Z)
   have o:‖χ‖=√δ:=by
    rw[norm_indicatorConstLp (by norm_num) (by norm_num)]
    simp only[NormOneClass.norm_one,oM,ENNReal.toReal_ofNat,Measure.real_def]
    have a0:μq (Ioc a b)=ENNReal.ofReal δ:=by
     rw[show μq=volume.restrict (Ioc (0:Q) 1) from rfl,Measure.restrict_apply mIc,Set.inter_eq_left.mpr i,rVol];dsimp only[b];ring_nf
    rw[a0,ENNReal.toReal_ofReal e.le,sEr]
   have v:⟪χ,S g⟫_ℂ=∫ x in Ioc a b,(S g:Q->Z) x ∂volume:=by rw[L2iO,mK i]
   rw[<-v];exact (norm_inner_le_norm χ (S g)).trans (by rw[o])
  have b1:=mNl (b9.trans (mNl h0 (sNn δ))) (by positivity:0<=1/δ)
  have b7:(1/δ)*(√δ*j)=(1/√δ)*j:=by
   have h1:(1/δ)*√δ=1/√δ:=by rw[div_mul_eq_mul_div,oM,div_eq_div_iff e.ne' (sP.mpr e).ne',oM,Real.mul_self_sqrt e.le]
   rw[<-mAs,h1]
  linarith
 have c3:‖repS g p-(1/δ)•∫ x in Ioc a b,repS g x ∂volume‖<=(1/2)*‖g‖*√δ:=by
  have k:IntegrableOn (repS g) (Ioc a b) volume:=by
   have a5:=(y7 (S g)).integrableOn (s:=Ioc a b);change Integrable _ (μq.restrict (Ioc a b)) at a5;rw[mK i] at a5
   have a4:(S g:Q->Z) =ᵐ[volume.restrict (Ioc a b)] repS g:=by
    have:=ae_restrict_of_ae (s:=Ioc a b) (z46 g);rwa [mK i] at this
   exact a5.congr a4
  have a2:repS g p-(1/δ)•∫ x in Ioc a b,repS g x ∂volume=(1/δ)•∫ x in Ioc a b,(repS g p-repS g x) ∂volume:=by
   have w:IntegrableOn (λ _:Q=>repS g p) (Ioc a b) volume:=integrableOn_const (hs:=by rw[rVol];exact eOrNt)
   rw[integral_sub w k,setIntegral_const,l,sSb,sSm];have:(1/δ)*δ=1:=by field_simp[e.ne']
   rw[this,oSm]
  rw[a2,nSm,rNa,aOp (by positivity)]
  have b8:=norm_integral_le_integral_norm (λ x=>repS g p-repS g x) (μ:=volume.restrict (Ioc a b))
  have u:(∫ x in Ioc a b,‖repS g p-repS g x‖ ∂volume)<=∫ _ in Ioc a b,((1/2)*‖g‖*√δ) ∂volume:=by
   refine setIntegral_mono_ae_restrict ((integrableOn_const (hs:=by rw[rVol];exact eOrNt)).sub k).norm (integrableOn_const (hs:=by rw[rVol];exact eOrNt)) ?_
   filter_upwards [aRm mIc] with x hx
   have b6:x∈Q1:=iCoc (i hx);have a1:|p-x|<=δ:=by rw[abs_le];constructor <;> linarith [t.1,t.2,hx.1,hx.2,show b=a+δ from rfl]
   exact (z14 g hp b6).trans (mNl (sLs a1) (by positivity))
  rw[setIntegral_const,sEm,l] at u;have:=mNl (b8.trans u) (by positivity:0<=1/δ)
  have a7:(1/δ)*(δ*((1/2)*‖g‖*√δ))=(1/2)*‖g‖*√δ:=by field_simp[e.ne']
  linarith
 have b3:(1/2)*‖g‖*√δ<=(d/2)*(1/√τ):=by
  have h2:(1/2)*‖g‖*√δ<=(1/2)*(d/τ)*√τ:=by
   calc (1/2)*‖g‖*√δ
        <=(1/2)*(d/τ)*√δ:=mNr (mNl h1 (by positivity)) (sNn _)
        _<=(1/2)*(d/τ)*√τ:=mNl (sLs q) (by positivity)
  have b7:(1/2)*(d/τ)*√τ=(d/2)*(1/√τ):=by
   have h1:√τ/τ=1/√τ:=by rw[div_eq_div_iff z.ne' (sP.mpr z).ne',oM,Real.mul_self_sqrt z.le]
   calc (1/2)*(d/τ)*√τ=(d/2)*(√τ/τ):=by ring
        _ = (d/2)*(1/√τ):=by rw[h1]
  linarith
 have r:1/√δ<=1+1/√τ:=by
  rcases le_total 1 τ with h | h
  · have:δ=1:=min_eq_left h
    rw[this];simp
  · have:δ=τ:=min_eq_right h
    rw[this];linarith
 have m:‖repS g p‖<=(j+d/2)*(1+1/√τ):=by
  have c2:‖repS g p‖<=‖repS g p-(1/δ)•∫ x in Ioc a b,repS g x ∂volume‖+‖(1/δ)•∫ x in Ioc a b,repS g x ∂volume‖:=by
   have:=nAl (repS g p-(1/δ)•∫ x in Ioc a b,repS g x ∂volume) ((1/δ)•∫ x in Ioc a b,repS g x ∂volume);simpa using this
  have b4:(1/√δ)*j<=(1+1/√τ)*j:=mNr r a3;have b2:(d/2)*(1/√τ)<=(d/2)*(1+1/√τ):=mNl (by linarith) (by positivity)
  linarith
 exact (Complex.abs_re_le_norm _).trans m
lemma y13 {τ:Q} (d:0< τ) (f:H):‖rCLM (gen S τ f)‖<=(3/2)*(1+1/√τ)*‖f‖:=by
 have i:‖S (gen S τ f)‖<=‖f‖:=by
  have:S (gen S τ f)=heat S τ f:=by show (S*gen S τ) f=heat S τ f;rw[<-ya S zn d]
  rw[this];exact ((heat S τ).le_opNorm f).trans (by simpa using mNr (j2 S d.le) (nNn f))
 have e:‖gen S τ f‖<=‖f‖/τ:=by
  have:=((gen S τ).le_opNorm f).trans (mNr (ResolventHeat.norm_gen_le S d) (nNn f));simpa [div_eq_mul_inv,mul_comm] using this
 have h:=kc d (nNn f) (nNn f) i e;linarith
lemma vv {τ:Q} (d:0< τ) (f:H):‖rCLM (τ•gen2 τ f)‖<=3*(1+1/√τ)*‖f‖:=by
 have k:‖S (τ•gen2 τ f)‖<=‖f‖:=by
  have e:S (τ•gen2 τ f)=τ•(S*gen2 τ) f:=by
   have j:∀ x:H,τ•x=(τ:Z)•x:=λ x=>(algebraMap_smul Z τ x).symm
   rw[j,j,mSm];rfl
  rw[e,y92 d,nSm,rNa,aOp d];have i:=((gen S τ).le_opNorm f).trans (mNr (ResolventHeat.norm_gen_le S d) (nNn f));have q:=mNl i d.le;have:τ*(1/τ*‖f‖)=‖f‖:=by field_simp[d.ne']
  linarith
 have i:‖τ•gen2 τ f‖<=(4*‖f‖)/τ:=by
  rw[nSm,rNa,aOp d];have l:=((gen2 τ).le_opNorm f).trans (mNr (y23 d) (nNn f));have o:=mNl l d.le;have m:τ*(4/τ^2*‖f‖)=(4*‖f‖)/τ:=by field_simp[d.ne']
  linarith
 have h:=kc d (nNn f) (by positivity) k i
 linarith
lemma y24 {τ:Q} (d:0< τ) (f:H):‖rCLM ((τ^2)•gen3 τ f)‖<=18*(1+1/√τ)*‖f‖:=by
 have l:‖S ((τ^2)•gen3 τ f)‖<=4*‖f‖:=by
  have e:S ((τ^2)•gen3 τ f)=(τ^2)•(S*gen3 τ) f:=by
   have i:∀ x:H,(τ^2)•x=((τ^2:Q):Z)•x:=λ x=>(algebraMap_smul Z (τ^2) x).symm
   rw[i,i,mSm];rfl
  rw[e,j65 d,nSm,rNa,aOp (sqP d)];have o:=((gen2 τ).le_opNorm f).trans (mNr (y23 d) (nNn f));have j:=mNl o (sqN τ);have m:τ^2*(4/τ^2*‖f‖)=4*‖f‖:=by field_simp[d.ne']
  linarith
 have k:‖(τ^2)•gen3 τ f‖<=(27*‖f‖)/τ:=by
  rw[nSm,rNa,aOp (sqP d)];have j:=((gen3 τ).le_opNorm f).trans (mNr (k10 d) (nNn f));have m:=mNl j (sqN τ);have q:τ^2*(27/τ^3*‖f‖)=(27*‖f‖)/τ:=by field_simp[d.ne']
  linarith
 have h:=kc d (by positivity) (by positivity) l k
 nlinarith [nNn f,show 0<=1/√τ by positivity]
lemma k31 {τ:Q} (d:0< τ):gen S τ*Pc=0:=by
 have e:gen S τ=gen S (τ/2)*heat S (τ/2):=by
  have:=w4 (hfP d) (hfP d);rwa [add_halves] at this
 rw[e,mAs,j43 (hfP d),mZ]
lemma z78 {τ:Q} (d:0< τ) (f:H):gen S τ (P f)=gen S τ f:=by
 have h:gen S τ*P=gen S τ:=by rw[P,mul_sub,mO,k31 d,sZ]
 exact cAg (λ T:H →L[Z] H=>T f) h
lemma kt (f:H):Tendsto (λ τ:Q=>τ•gen S τ f) (𝓝[>] 0) (𝓝 0):=by
 rw[mTn];intro ε z
 obtain ⟨h,j,i⟩:∃ h:Q,0< h/\‖heat S h f-P f‖< ε/2:=by
  have u:=(mTn.mp (ww f) (ε/2) (by positivity)).and smN
  obtain ⟨h,w,v⟩:=u.exists;exact ⟨h,v,by rwa [dEn] at w⟩
 let d:H:=gen S h f;have q:S d=heat S h f:=by show (S*gen S h) f=heat S h f;rw[<-ya S zn j]
 let δ:Q:=ε/(2*(‖d‖+1))
 filter_upwards [Ioo_mem_nhdsGT (show 0< δ by positivity)] with τ r
 rw[dist_zero_right];have e:0< τ:=r.1;rw[<-z78 e f];have l:τ•gen S τ (P f)=τ•gen S τ (P f-S d)+τ•gen S τ (S d):=by rw[<-sAd,<-mAd,sub_add_cancel]
 rw[l]
 have w:‖τ•gen S τ (P f-S d)‖< ε/2:=by
  rw[nSm,rNa,aOp e];have t:=((gen S τ).le_opNorm (P f-S d)).trans (mNr (ResolventHeat.norm_gen_le S e) (nNn _));have a1:=mNl t e.le;have o:τ*(1/τ*‖P f-S d‖)=‖P f-S d‖:=by field_simp[e.ne']
  have hbd:‖P f-S d‖< ε/2:=by rw[q,norm_sub_rev];exact i
  linarith
 have v:‖τ•gen S τ (S d)‖< ε/2:=by
  have m:gen S τ (S d)=heat S τ d:=by show (gen S τ*S) d=heat S τ d;rw[<-kg e]
  rw[m,nSm,rNa,aOp e];have hh:=((heat S τ).le_opNorm d).trans (by simpa using mNr (j2 S e.le) (nNn d))
  have a0:τ*‖d‖< ε/2:=by
   have k:τ< ε/(2*(‖d‖+1)):=r.2;have:τ*‖d‖<=τ*(‖d‖+1):=mNl (by linarith) e.le
   have:τ*(‖d‖+1)< (ε/(2*(‖d‖+1)))*(‖d‖+1):=mLpR k (by positivity)
   have a2:(ε/(2*(‖d‖+1)))*(‖d‖+1)=ε/2:=by field_simp
   linarith
  linarith [mNl hh e.le]
 exact (nAl _ _).trans_lt (by linarith)
lemma vs (f:H):Tendsto (λ τ:Q=>(τ^2)•gen2 τ f) (𝓝[>] 0) (𝓝 0):=by
 rw[mTn];intro ε t
 have i:Tendsto (λ τ:Q=>(τ/2)•gen S (τ/2) f) (𝓝[>] 0) (𝓝 0):=by
  have l:Tendsto (λ τ:Q=>τ/2) (𝓝[>] (0:Q)) (𝓝[>] (0:Q)):=by
   refine tNw _ ?_ ?_
   · have u:Tendsto (λ τ:Q=>τ/2) (𝓝 (0:Q)) (𝓝 (0:Q)):=by
      simpa using ((cId.div_const (2:Q)).continuousAt (x:=(0:Q))).tendsto
     exact u.mono_left nWl
   · filter_upwards [smN] with τ m;exact hfP (show 0< τ from m)
  exact (kt f).comp l
 filter_upwards [mTn.mp i (ε/4) (by positivity),smN] with τ e h
 have d:0< τ:=h;rw[dist_zero_right] at e ⊢
 have k:(τ^2)•gen2 τ f=(4:Q)•((τ/2)•(gen S (τ/2) ((τ/2)•gen S (τ/2) f))):=by
  dsimp only[gen2];have q:∀ (r:Q) (x:H),r•x=(r:Z)•x:=λ r x=>(algebraMap_smul Z r x).symm
  change (τ^2)•(gen S (τ/2) (gen S (τ/2) f))=(4:Q)•((τ/2)•gen S (τ/2) ((τ/2)•gen S (τ/2) f));rw[q (τ/2) (gen S (τ/2) f),mSm,<-q (τ/2),sSm,sSm];congr 1;ring
 rw[k,nSm,rNa,aOp (by norm_num:(0:Q)< 4),nSm,rNa,aOp (hfP d)]
 have o:=((gen S (τ/2)).le_opNorm ((τ/2)•gen S (τ/2) f)).trans (mNr (ResolventHeat.norm_gen_le S (hfP d)) (nNn _));have v:=mNl o (hfP d).le;have j:(τ/2)*(1/(τ/2)*‖(τ/2)•gen S (τ/2) f‖)=‖(τ/2)•gen S (τ/2) f‖:=by field_simp[(hfP d).ne']
 linarith
lemma y56 {τ:Q} (j:0< τ) {f:H} (u:IRH f):ContDiffOn Q 2 (rRe (gen S τ f)) Q1/\d1 (rRe (gen S τ f)) 1=0/\(∀ q∈Q1,L1 (rRe (gen S τ f)) q=-rRe (gen2 τ f) q):=by
 have o:IRH (gen2 τ f):=j28 j u;have m:IRH (gen3 τ f):=j96 j u
 have h:gen2 τ f=oR (rRe (gen3 τ f)) (zd _):=by
  rw[zq m]
  show gen2 τ f=(S*gen3 τ) f
  rw[j65 j]
 have d:ContDiffOn Q 1 (rRe (gen2 τ f)) Q1:=by
  rw[h];exact jw (zd _)
 have e:gen S τ f=oR (rRe (gen2 τ f)) d.continuousOn:=by
  rw[zq o]
  show gen S τ f=(S*gen2 τ) f
  rw[y92 j]
 have t:ContDiffOn Q 2 (rRe (gen S τ f)) Q1:=by rw[e];exact ve d
 have r:d1 (rRe (gen S τ f)) 1=0:=by rw[e];exact vk d.continuousOn
 have k:∀ q∈Q1,L1 (rRe (gen S τ f)) q=-rRe (gen2 τ f) q:=by
  intro q v;rw[e,z42 d v]
  have l:∫ x in (0:Q)..1,rRe (gen2 τ f) x=0:=by
   have w:(∫ x in (0:Q)..1,rRe (gen2 τ f) x)=(∫ x,repS (gen2 τ f) x ∂μq).re:=by
    have i:Integrable (repS (gen2 τ f)) μq:=(y7 (S (gen2 τ f))).congr (z46 _)
    rw[<-jr,
     show (∫ x,repS (gen2 τ f) x ∂μq).re=Complex.reCLM (∫ x,repS (gen2 τ f) x ∂μq) from rfl,
     <-Complex.reCLM.integral_comp_comm i]
    rfl
   rw[w,vu,Complex.zero_re]
  rw[l,sZ]
 exact ⟨t,r,k⟩
lemma y1 {t:Q} (i:0<=t):IntervalIntegrable (λ s:Q=>1/√(t-s)) volume 0 t:=by
 have j:IntervalIntegrable (λ u:Q=>u^(-(1/2:Q))) volume 0 t:=iiRp' (by norm_num)
 have d:IntervalIntegrable (λ s:Q=>(t-s)^(-(1/2:Q))) volume 0 t:=by simpa [sS,sZ] using (j.comp_sub_left t).symm
 have h:∀ᵐ s ∂volume,s∈uIoc 0 t->(t-s)^(-(1/2:Q))=1/√(t-s):=by
  rw[<-aeR mSu,uOcl i,<-mRc iAo]
  filter_upwards [aRm mIo] with s hs
  have e:0< t-s:=sbP.mpr hs.2;rw[rPn e.le,<-sEr,one_div]
 exact d.congr_ae ((aeR mSu).mpr h)
lemma y46 {t:Q} (i:0<=t):(∫ s in (0:Q)..t,1/√(t-s))=2*√t:=by
 have h:∀ᵐ s ∂volume,s∈uIoc 0 t->1/√(t-s)=(t-s)^(-(1/2:Q)):=by
  rw[<-aeR mSu,uOcl i,<-mRc iAo]
  filter_upwards [aRm mIo] with s hs
  have e:0< t-s:=sbP.mpr hs.2;rw[rPn e.le,<-sEr,one_div]
 rw[iCa h,iCsl (λ u=>u^(-(1/2:Q))),sS,sZ,iRp (Or.inl (by norm_num))]
 have d:-(1/2:Q)+1=1/2:=by norm_num
 rw[d,Real.zero_rpow (by norm_num),sZ,<-sEr]
 ring
lemma vInt {Y:Type*} [NACG Y] [NS Q Y] [CS Y] {δ C:Q} (u:0< δ) (hC:0<=C) {K:Q->H →L[Q] Y} (i:ContinuousOn K (Ioi 0)) (l:∀ τ> 0,‖K τ‖<=C*(1+1/√τ)) (r:C(Icc (0:Q) δ,H)) {t:Q} (m:t∈Icc (0:Q) δ):IntervalIntegrable (λ s=>if hs:s∈Icc (0:Q) δ then K (t-s) (r ⟨s,hs⟩) else 0) volume 0 t:=by
 rcases eq_or_lt_of_le m.1 with rfl | htp
 · exact IntervalIntegrable.refl
 · rw[iiIoc m.1]
   have h:IntegrableOn (λ s=>C*‖r‖*(1+1/√(t-s))) (Ioc 0 t) volume:=(iiIoc m.1).mp ((iiC.add (y1 m.1)).const_mul (C*‖r‖))
   have e:ContinuousOn (λ s=>if hs:s∈Icc (0:Q) δ then K (t-s) (r ⟨s,hs⟩) else 0) (Ioo 0 t):=by
    have j:EqOn (λ s=>if hs:s∈Icc (0:Q) δ then K (t-s) (r ⟨s,hs⟩) else 0) (λ s=>K (t-s) (r ⟨max 0 (min s δ),⟨lMl _ _,max_le u.le (mnR _ _)⟩⟩)) (Ioo 0 t):=by
     intro s hs;have d:s∈Icc (0:Q) δ:=⟨hs.1.le,hs.2.le.trans m.2⟩;dsimp only;rw[dPs d];congr 2;exact Subtype.ext (by simp[min_eq_left d.2,mxR d.1])
    refine ContinuousOn.congr (λ s hs=>?_) j
    have q:ContinuousAt (λ x=>K (t-x)) s:=((i (t-s) (sbP.mpr hs.2)).continuousAt (Ioi_mem_nhds (sbP.mpr hs.2))).comp (cAc.sub cAt)
    have o:ContinuousAt (λ x=>r ⟨max 0 (min x δ),⟨lMl _ _,max_le u.le (mnR _ _)⟩⟩) s:=(r.continuous.comp (Continuous.subtype_mk (cCn.max (cId.min cCn)) _)).continuousAt
    exact q.continuousWithinAt.clm_apply o.continuousWithinAt
   have k:AEStronglyMeasurable (λ s=>if hs:s∈Icc (0:Q) δ then K (t-s) (r ⟨s,hs⟩) else 0) (volume.restrict (Ioc 0 t)):=(e.aestronglyMeasurable mIo).mono_measure (mRc iAo).ge
   refine h.mono' k ?_;rw[<-mRc iAo]
   filter_upwards [aRm mIo] with s hs
   have d:s∈Icc (0:Q) δ:=⟨hs.1.le,hs.2.le.trans m.2⟩;rw[dPs d]
   calc ‖K (t-s) (r ⟨s,d⟩)‖
        <=‖K (t-s)‖*‖r ⟨s,d⟩‖:=(K (t-s)).le_opNorm _
        _<=(C*(1+1/√(t-s)))*‖r‖:=mLm (l (t-s) (sbP.mpr hs.2))
          (cmNc r ⟨s,d⟩) (nNn _) (by positivity)
        _ = C*‖r‖*(1+1/√(t-s)):=by ring
lemma j38 {Y:Type*} [NACG Y] [NS Q Y] [CS Y] {δ C:Q} (m:0< δ) (hC:0<=C) {K:Q->H →L[Q] Y} (e:ContinuousOn K (Ioi 0)) (h:∀ τ> 0,‖K τ‖<=C*(1+1/√τ)) (r:C(Icc (0:Q) δ,H)) {t:Q} (j:t∈Icc (0:Q) δ):‖∫ s in (0:Q)..t,(if hs:s∈Icc (0:Q) δ then K (t-s) (r ⟨s,hs⟩) else 0)‖<=C*(t+2*√t)*‖r‖:=by
 have k:=vInt m hC e h r j;have q:=nIl j.1 (μ:=volume) (f:=λ s=>if hs:s∈Icc (0:Q) δ then K (t-s) (r ⟨s,hs⟩) else 0)
 have d:IntervalIntegrable (λ s=>C*‖r‖*(1+1/√(t-s))) volume 0 t:=(iiC.add (y1 j.1)).const_mul (C*‖r‖)
 have l:(∫ s in (0:Q)..t,‖if hs:s∈Icc (0:Q) δ then K (t-s) (r ⟨s,hs⟩) else 0‖)<=∫ s in (0:Q)..t,C*‖r‖*(1+1/√(t-s)):=by
  refine iMar j.1 k.norm d ?_;rw[<-mRc iAc]
  filter_upwards [aRm mIo] with s hs
  have i:s∈Icc (0:Q) δ:=⟨hs.1.le,hs.2.le.trans j.2⟩;rw[dPs i]
  calc ‖K (t-s) (r ⟨s,i⟩)‖
       <=‖K (t-s)‖*‖r ⟨s,i⟩‖:=(K (t-s)).le_opNorm _
       _<=(C*(1+1/√(t-s)))*‖r‖:=mLm (h (t-s) (sbP.mpr hs.2))
         (cmNc r ⟨s,i⟩) (nNn _) (by positivity)
       _ = C*‖r‖*(1+1/√(t-s)):=by ring
 have o:(∫ s in (0:Q)..t,C*‖r‖*(1+1/√(t-s)))=C*(t+2*√t)*‖r‖:=by
  rw[iCm,iAd iiC (y1 j.1),iCt,sEm,y46 j.1];ring
 linarith
lemma y72 {Y:Type*} [NACG Y] [NS Q Y] [CS Y] {δ C:Q} (c5:0< δ) (hC:0<=C) {K:Q->H →L[Q] Y} (k:ContinuousOn K (Ioi 0)) (z:∀ τ> 0,‖K τ‖<=C*(1+1/√τ)) (r:C(Icc (0:Q) δ,H)):ContinuousOn (λ t=>∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) δ then K (t-s) (r ⟨s,hs⟩) else 0) (Icc 0 δ):=by
 let F (t:Q):Y:=∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) δ then K (t-s) (r ⟨s,hs⟩) else 0;rw[mCo];intro t₀ e ε e5
 have w:∀ {a t:Q},0<=a->a<=t->t<=δ->‖∫ s in a..t,(if hs:s∈Icc (0:Q) δ then K (t-s) (r ⟨s,hs⟩) else 0)‖<=C*‖r‖*((t-a)+2*√(t-a)):=by
  intro a t ha i b6;have c9:=(vInt c5 hC k z r ⟨ha.trans i,b6⟩).mono_set (uSu (by rw[uOl (ha.trans i)];exact ⟨ha,i⟩) rMu)
  have h1:=nIl i (μ:=volume) (f:=λ s=>if hs:s∈Icc (0:Q) δ then K (t-s) (r ⟨s,hs⟩) else 0)
  have b3:IntervalIntegrable (λ s=>C*‖r‖*(1+1/√(t-s))) volume a t:=((iiC.add (y1 (ha.trans i))).const_mul (C*‖r‖)).mono_set (uSu (by rw[uOl (ha.trans i)];exact ⟨ha,i⟩) rMu)
  have d4:(∫ s in a..t,‖if hs:s∈Icc (0:Q) δ then K (t-s) (r ⟨s,hs⟩) else 0‖)<=∫ s in a..t,C*‖r‖*(1+1/√(t-s)):=by
   refine iMar i c9.norm b3 ?_;rw[<-mRc iAc]
   filter_upwards [aRm mIo] with s hs
   have o:s∈Icc (0:Q) δ:=⟨ha.trans hs.1.le,hs.2.le.trans b6⟩;rw[dPs o]
   calc ‖K (t-s) (r ⟨s,o⟩)‖
        <=‖K (t-s)‖*‖r ⟨s,o⟩‖:=(K (t-s)).le_opNorm _
        _<=(C*(1+1/√(t-s)))*‖r‖:=mLm (z (t-s) (sbP.mpr hs.2))
          (cmNc r ⟨s,o⟩) (nNn _) (by positivity)
        _ = C*‖r‖*(1+1/√(t-s)):=by ring
  have c8:(∫ s in a..t,C*‖r‖*(1+1/√(t-s)))=C*‖r‖*((t-a)+2*√(t-a)):=by
   rw[iCm,iAd iiC
     ((y1 (ha.trans i)).mono_set
      (uSu (by rw[uOl (ha.trans i)];exact ⟨ha,i⟩) rMu)),
    iCt,sEm]
   have a7:(∫ s in a..t,1/√(t-s))=2*√(t-a):=by
    have d9:∀ᵐ s ∂volume,s∈uIoc a t->1/√(t-s)=(t-s)^(-(1/2:Q)):=by
     rw[<-aeR mSu,uOcl i,<-mRc iAo]
     filter_upwards [aRm mIo] with s hs
     rw[rPn (sbP.mpr hs.2).le,<-sEr,one_div]
    rw[iCa d9,iCsl (λ u=>u^(-(1/2:Q))),sS,iRp (Or.inl (by norm_num))]
    have c2:-(1/2:Q)+1=1/2:=by norm_num
    rw[c2,Real.zero_rpow (by norm_num),sZ,<-sEr];ring
   rw[a7];ring
  linarith
 let h:Q:=C*‖r‖+1;have m:0< h:=by dsimp only[h];positivity
 let η:Q:=min (1/2) ((ε/(24*h))^2);have l:0< η:=lMn (by norm_num) (by positivity)
 have j:∀ {len:Q},0<=len->len<=2*η->C*‖r‖*(len+2*√len)< ε/4:=by
  intro len c1 a2;have d5:len<=1:=a2.trans (by linarith [mnL (1/2:Q) ((ε/(24*h))^2)])
  have c6:√len<=√(2*η):=sLs a2
  have c7:len<=√len:=by
   conv_lhs=>rw[<-sSq c1]
   exact sLs (by nlinarith)
  have e2:√(2*η)<=2*(ε/(24*h)):=by
   have h1:2*η<=(2*(ε/(24*h)))^2:=by
    have e6:=mnR (1/2:Q) ((ε/(24*h))^2);have d3:0<=(ε/(24*h))^2:=sqN _;nlinarith
   calc √(2*η)<=√((2*(ε/(24*h)))^2):=sLs h1
        _ = 2*(ε/(24*h)):=sSq (by positivity)
  have b7:len+2*√len<=6*(ε/(24*h)):=by linarith
  have e1:C*‖r‖*(len+2*√len)<=h*(6*(ε/(24*h))):=mLm (by dsimp only[h];linarith) b7 (by positivity) m.le
  have e0:C*‖r‖*(len+2*√len)< h*(6*(ε/(24*h))):=by
   have b5:C*‖r‖< h:=by dsimp only[h];linarith
   rcases eq_or_lt_of_le (show 0<=len+2*√len by positivity) with h0 | hp
   · rw[<-h0,mZ];positivity
   · exact lLl (mLpR b5 hp) (mNl b7 m.le)
  have c8:h*(6*(ε/(24*h)))=ε/4:=by field_simp[m.ne'];ring
  linarith
 rcases le_or_gt t₀ η with ht0_small | ht0_big
 · refine ⟨η,l,λ t ht hdist=>?_⟩
   rw[dEn];rw[rDe] at hdist;have b8:t<=2*η:=by linarith [abs_lt.mp hdist]
   have h1:=(w lRf ht.1 ht.2).trans_lt (by rw[sZ];exact j ht.1 b8)
   have h2:=(w lRf e.1 e.2).trans_lt (by rw[sZ];exact j e.1 (by linarith))
   calc ‖F t-F t₀‖<=‖F t‖+‖F t₀‖:=nSl _ _
        _< ε/4+ε/4:=add_lt_add h1 h2
        _< ε:=by linarith
 · let a:Q:=t₀-η
   have d:0< a:=sbP.mpr ht0_big;have c3:a<=δ:=by linarith [e.2]
   have c4:=iCp.uniformContinuousOn_of_continuous (k.mono (λ x (hx:x∈Icc (η/2) δ)=>lLl (hfP l) hx.1))
   let a3:Q:=ε/(2*(δ*‖r‖+1));obtain ⟨γ,d6,b0⟩:=mUc.mp c4 a3 (by positivity)
   refine ⟨min (η/2) γ,lMn (hfP l) d6,λ t ht hdist=>?_⟩
   rw[dEn];rw[rDe] at hdist
   have i:a<=t:=by
    have h1:|t-t₀| < η/2:=hdist.trans_le (mnL _ _);dsimp only[a];linarith [abs_lt.mp h1]
   have b1:t-a<=2*η:=by
    have h1:|t-t₀| < η/2:=hdist.trans_le (mnL _ _);dsimp only[a];linarith [abs_lt.mp h1]
   have q:=vInt c5 hC k z r ht;have v:=vInt c5 hC k z r e;have b9:=iAa (μ:=volume) (q.mono_set (uSu lMu (by rw[uOl ht.1];exact ⟨d.le,i⟩))) (q.mono_set (uSu (by rw[uOl ht.1];exact ⟨d.le,i⟩) rMu))
   have c0:=iAa (μ:=volume) (v.mono_set (uSu lMu (by rw[uOl e.1];exact ⟨d.le,by dsimp only[a];linarith⟩))) (v.mono_set (uSu (by rw[uOl e.1];exact ⟨d.le,by dsimp only[a];linarith⟩) rMu))
   have a1:‖(∫ s in (0:Q)..a,if hs:s∈Icc (0:Q) δ then K (t-s) (r ⟨s,hs⟩) else 0)-(∫ s in (0:Q)..a,if hs:s∈Icc (0:Q) δ then K (t₀-s) (r ⟨s,hs⟩) else 0)‖<=ε/2:=by
    rw[<-iSb
     (q.mono_set (uSu lMu (by rw[uOl ht.1];exact ⟨d.le,i⟩)))
     (v.mono_set (uSu lMu (by rw[uOl e.1];exact ⟨d.le,by dsimp only[a];linarith⟩)))]
    have hbd:=nIc (C:=a3*‖r‖) (a:=(0:Q)) (b:=a) (f:=λ s=>(if hs:s∈Icc (0:Q) δ then K (t-s) (r ⟨s,hs⟩) else 0)-(if hs:s∈Icc (0:Q) δ then K (t₀-s) (r ⟨s,hs⟩) else 0)) (λ s hs=>by
      rw[uOcl d.le] at hs;have o:s∈Icc (0:Q) δ:=⟨hs.1.le,hs.2.trans c3⟩;rw[dPs o,dPs o,show K (t-s) (r ⟨s,o⟩)-K (t₀-s) (r ⟨s,o⟩)=(K (t-s)-K (t₀-s)) (r ⟨s,o⟩) from rfl]
      have a6:t-s∈Icc (η/2) δ:=by
       have h1:|t-t₀| < η/2:=hdist.trans_le (mnL _ _);exact ⟨by dsimp only[a] at hs;linarith [hs.2,abs_lt.mp h1],by linarith [hs.1,ht.2]⟩
      have a4:t₀-s∈Icc (η/2) δ:=⟨by dsimp only[a] at hs;linarith [hs.2],by linarith [hs.1,e.2]⟩
      have b4:dist (t-s) (t₀-s)< γ:=by
       rw[rDe,show (t-s)-(t₀-s)=t-t₀ by ring]
       exact hdist.trans_le (mnR _ _)
      have a8:=b0 (t-s) a6 (t₀-s) a4 b4;rw[dEn] at a8
      exact ((K (t-s)-K (t₀-s)).le_opNorm _).trans (mLm a8.le (cmNc r ⟨s,o⟩) (nNn _) (by positivity)))
    rw[sZ,aOp d] at hbd
    have d0:a3*‖r‖*a<=ε/2:=by
     dsimp only[a3];have h1:‖r‖*a<=δ*‖r‖+1:=by nlinarith [nNn r]
     have h2:ε/(2*(δ*‖r‖+1))*‖r‖*a<=ε/(2*(δ*‖r‖+1))*(δ*‖r‖+1):=by
      have:ε/(2*(δ*‖r‖+1))*‖r‖*a=ε/(2*(δ*‖r‖+1))*(‖r‖*a):=by ring
      rw[this];exact mNl h1 (by positivity)
     have h3:ε/(2*(δ*‖r‖+1))*(δ*‖r‖+1)=ε/2:=by
      have hp:(δ*‖r‖+1:Q)≠0:=by positivity
      field_simp[hp]
     linarith
    exact hbd.trans d0
   have d8:‖∫ s in a..t,if hs:s∈Icc (0:Q) δ then K (t-s) (r ⟨s,hs⟩) else 0‖< ε/4:=(w d.le i ht.2).trans_lt (j (sbN.mpr i) b1);have d7:‖∫ s in a..t₀,if hs:s∈Icc (0:Q) δ then K (t₀-s) (r ⟨s,hs⟩) else 0‖< ε/4:=(w d.le (by dsimp only[a];linarith) e.2).trans_lt (j (by dsimp only[a];linarith) (by dsimp only[a];linarith))
   have b2:F t-F t₀=((∫ s in (0:Q)..a,if hs:s∈Icc (0:Q) δ then K (t-s) (r ⟨s,hs⟩) else 0)-(∫ s in (0:Q)..a,if hs:s∈Icc (0:Q) δ then K (t₀-s) (r ⟨s,hs⟩) else 0))+((∫ s in a..t,if hs:s∈Icc (0:Q) δ then K (t-s) (r ⟨s,hs⟩) else 0)-(∫ s in a..t₀,if hs:s∈Icc (0:Q) δ then K (t₀-s) (r ⟨s,hs⟩) else 0)):=by dsimp only[F];rw[<-b9,<-c0];abel
   rw[b2]
   calc ‖_‖<=‖(∫ s in (0:Q)..a,if hs:s∈Icc (0:Q) δ then K (t-s) (r ⟨s,hs⟩) else 0) -
          (∫ s in (0:Q)..a,if hs:s∈Icc (0:Q) δ then K (t₀-s) (r ⟨s,hs⟩) else 0)‖ +
          (‖∫ s in a..t,if hs:s∈Icc (0:Q) δ then K (t-s) (r ⟨s,hs⟩) else 0‖ +
          ‖∫ s in a..t₀,if hs:s∈Icc (0:Q) δ then K (t₀-s) (r ⟨s,hs⟩) else 0‖) :=
          (nAl _ _).trans (aLa lRf (nSl _ _))
        _< ε/2+(ε/4+ε/4):=add_lt_add_of_le_of_lt a1 (add_lt_add d8 d7)
        _ = ε:=by ring
def kw (τ:Q):H →L[Q] H:=(heat S τ).restrictScalars Q
def q3 (τ:Q):H →L[Q] H:=(gen S τ).restrictScalars Q
def wp (τ:Q):H →L[Q] H:=(gen2 τ).restrictScalars Q
def oRG (τ:Q):H →L[Q] CQ:=rCLM.comp ((gen S τ).restrictScalars Q)
def oBG (τ:Q):H →L[Q] H:=((B*gen S τ).restrictScalars Q)
def vMp {Y:Type*} [NACG Y] [NS Q Y] [CS Y] {δ C:Q} (h:0< δ) (hC:0<=C) {K:Q->H →L[Q] Y} (d:ContinuousOn K (Ioi 0)) (e:∀ τ> 0,‖K τ‖<=C*(1+1/√τ)) (r:C(Icc (0:Q) δ,H)):C(Icc (0:Q) δ,Y):=⟨λ t=>∫ s in (0:Q)..t.1,if hs:s∈Icc (0:Q) δ then K (t.1-s) (r ⟨s,hs⟩) else 0,(y72 h hC d e r).comp_continuous cSv (λ t=>t.2)⟩
lemma y75 {Y:Type*} [NACG Y] [NS Q Y] [CS Y] {δ C:Q} (h:0< δ) (hC:0<=C) {K:Q->H →L[Q] Y} (d:ContinuousOn K (Ioi 0)) (e:∀ τ> 0,‖K τ‖<=C*(1+1/√τ)) (r:C(Icc (0:Q) δ,H)):‖vMp h hC d e r‖<=C*(δ+2*√δ)*‖r‖:=by
 rw[cmNl _ (by positivity)]
 intro ⟨t,ht⟩;have j:=j38 h hC d e r ht;have i:t+2*√t<=δ+2*√δ:=by linarith [ht.2,sLs ht.2]
 exact j.trans (mNr (mNl i hC) (nNn r))
def vSc {Y:Type*} [NACG Y] [NS Q Y] [CS Y] {δ C:Q} (j:0< δ) (hC:0<=C) {K:Q->H →L[Q] Y} (d:ContinuousOn K (Ioi 0)) (e:∀ τ> 0,‖K τ‖<=C*(1+1/√τ)) (r:C(Icc (0:Q) δ,H)) (l:Q):C(Icc (0:Q) δ,Y) :=
 let i:Q:=max l (1/4);have h:0< i:=lLl (by norm_num) (lMr _ _)
 vMp j (by positivity:0<=C*(1+1/√i))
  (K:=λ τ=>K (i*τ))
  (d.comp (cCn.mul cId).continuousOn λ τ hτ=>mPs h hτ)
  (λ τ hτ=>by
   have k:=e (i*τ) (mPs h hτ);rw[Real.sqrt_mul h.le,<-one_div_mul_one_div] at k
   have m:1+(1/√i)*(1/√τ)<=(1+1/√i)*(1+1/√τ):=by
    nlinarith [show 0<=1/√i by positivity,show 0<=1/√τ by positivity]
   exact k.trans (by nlinarith [mNl m hC]))
  r
lemma y42 {Y:Type*} [NACG Y] [NS Q Y] {j:Q} (a8:0<=j) {K o:Q->H →L[Q] Y} (i:∀ τ> 0,HasDerivAt K (o τ) τ) (m:∀ τ> 0,‖τ•o τ‖<=j*(1+1/√τ)) {l e τ:Q} (hl:l∈Ioo (1/2:Q) 2) (k:e∈Ioo (1/2:Q) 2) (a2:l≠e) (z:0< τ):‖(l-e)⁻¹•(K (l*τ)-K (e*τ))‖<=4*j*(1+1/√τ):=by
 have t:∀ u∈Icc (min l e) (max l e),HasDerivAt (λ x=>K (x*τ)) (τ•o (u*τ)) u:=by
  intro u hu;have d:0< u:=lLl (lMn (by linarith [hl.1]) (by linarith [k.1])) hu.1
  exact ((i (u*τ) (mPs d z)).scomp u ((hdI u).mul_const τ)).congr_deriv (by simp)
 have v:∀ u∈Icc (min l e) (max l e),‖τ•o (u*τ)‖<=4*j*(1+1/√τ):=by
  intro u hu;have a1:1/2< u:=lLl (lMn hl.1 k.1) hu.1;have d:0< u:=by linarith
  have h1:=m (u*τ) (mPs d z);have a3:τ•o (u*τ)=u⁻¹•((u*τ)•o (u*τ)):=by rw[sSm,inv_mul_cancel_left₀ d.ne']
  rw[a3,nSm,rNa,aOp (inv_pos.mpr d)];have w:u⁻¹<=2:=by rw[inv_le_comm₀ d (by norm_num)];linarith
  have a6:1/√(u*τ)<=2/√τ:=by
   rw[Real.sqrt_mul d.le,<-one_div_mul_one_div]
   have q:1/√u<=2:=by
    rw[div_le_iff₀ (sP.mpr d)];have:(1:Q)<=4*u:=by linarith
    nlinarith [sqS d.le,sNn u]
   have a4:2/√τ=2*(1/√τ):=by ring
   rw[a4];exact mNr q (by positivity)
  calc u⁻¹*‖(u*τ)•o (u*τ)‖
       <=2*(j*(1+1/√(u*τ))):=mLm w h1 (nNn _) zero_le_two
       _<=2*(j*(1+2/√τ)):=by gcongr
       _<=4*j*(1+1/√τ):=by
         have a7:2*(j*(1+2/√τ))=2*j+4*j*(1/√τ):=by ring
         have _he2:4*j*(1+1/√τ)=4*j+4*j*(1/√τ):=by ring
         linarith
 have r:=cMvt (f:=λ x=>K (x*τ)) (f':=λ u=>τ•o (u*τ)) (s:=Icc (min l e) (max l e)) (λ u hu=>(t u hu).hasDerivWithinAt) v (cvI _ _) ⟨mnR _ _,lMr _ _⟩ ⟨mnL _ _,lMl _ _⟩
 rw[nSm,rNa,abs_inv];have h:0 < |l-e|:=abs_pos.mpr (sub_ne_zero.mpr a2);rw[inv_mul_le_iff₀ h];rw[rNa] at r;nlinarith
lemma z69 {Y:Type*} [NACG Y] [NS Q Y] {δ η γ q l d τ:Q} (b5:0< δ) (b4:0< η) {K K':Q->H →L[Q] Y} (t:∀ x> 0,HasDerivAt K (K' x) x) (a2:∀ x∈Icc (η/2) (2*δ),∀ y∈Icc (η/2) (2*δ),dist x y< γ->dist (K' x) (K' y)< q) (hl:l∈Ioo (1/2:Q) 2) (h:d∈Ioo (1/2:Q) 2) (b2:l≠d) (r:|l-d| < γ/(δ+1)) (j:η<=τ) (i:τ<=δ):‖(l-d)⁻¹•(K (l*τ)-K (d*τ))-τ•K' (d*τ)‖<=δ*q:=by
 have e:0< τ:=b4.trans_le j;let z:H →L[Q] Y:=τ•K' (d*τ)
 have k:∀ u∈Icc (min l d) (max l d),HasDerivAt (λ x=>K (x*τ)-x•z) (τ•(K' (u*τ)-K' (d*τ))) u:=by
  intro u v;have a3:0< u:=lLl (lMn (by linarith [hl.1]) (by linarith [h.1])) v.1
  have h1:=(t (u*τ) (mPs a3 e)).scomp u ((hdI u).mul_const τ);have h2:=(hdI u).smul_const z;refine (h1.sub h2).congr_deriv ?_;dsimp only[z];simp only[oM,oSm,sSb]
 have a1:∀ u∈Icc (min l d) (max l d),‖τ•(K' (u*τ)-K' (d*τ))‖<=δ*q:=by
  intro u v;have m:u∈Ioo (1/2:Q) 2:=⟨lLl (lMn hl.1 h.1) v.1,lLt v.2 (max_lt hl.2 h.2)⟩;have a6:u*τ∈Icc (η/2) (2*δ):=⟨by nlinarith [m.1,j],by nlinarith [m.2,i,e]⟩
  have a4:d*τ∈Icc (η/2) (2*δ):=⟨by nlinarith [h.1,j],by nlinarith [h.2,i,e]⟩
  have b1:dist (u*τ) (d*τ)< γ:=by
   rw[rDe,<-sub_mul,aM,aOp e]
   have a7:|u-d|<=|l-d|:=by
    rcases le_total l d with hle | hle
    · rw[min_eq_left hle,mxR hle] at v
      rw[abs_of_nonpos (by linarith [v.2]),abs_of_nonpos (by linarith)];linarith [v.1]
    · rw[min_eq_right hle,mxL hle] at v
      rw[aOn (by linarith [v.1]),aOn (by linarith)];linarith [v.2]
   have h1:|u-d| * τ<=|l-d| * (δ+1):=mLm a7 (by linarith) e.le (aNn _)
   have h2:|l-d| * (δ+1)< (γ/(δ+1))*(δ+1):=mLpR r (by positivity)
   have h3:(γ/(δ+1))*(δ+1)=γ:=by field_simp
   linarith
  have o:=a2 (u*τ) a6 (d*τ) a4 b1;rw[dEn] at o;rw[nSm,rNa,aOp e];exact mLm i o.le (nNn _) b5.le
 have b0:=cMvt (f:=λ x=>K (x*τ)-x•z) (f':=λ u=>τ•(K' (u*τ)-K' (d*τ))) (s:=Icc (min l d) (max l d)) (λ u v=>(k u v).hasDerivWithinAt) a1 (cvI _ _) ⟨mnR _ _,lMr _ _⟩ ⟨mnL _ _,lMl _ _⟩
 have a5:(l-d)⁻¹•(K (l*τ)-K (d*τ))-z=(l-d)⁻¹•((K (l*τ)-l•z)-(K (d*τ)-d•z)):=by
  have w:l-d≠0:=sub_ne_zero.mpr b2;have h1:(K (l*τ)-l•z)-(K (d*τ)-d•z)=(K (l*τ)-K (d*τ))-(l-d)•z:=by rw[sub_smul];abel
  rw[h1,sSb (l-d)⁻¹ (K (l*τ)-K (d*τ)),sSm,inv_mul_cancel₀ w,oSm]
 change ‖(l-d)⁻¹•(K (l*τ)-K (d*τ))-z‖<=δ*q;rw[a5,nSm,rNa,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr b2))];rw[rNa] at b0;nlinarith
lemma z68 {Y:Type*} [NACG Y] [NS Q Y] [CS Y] {δ C C':Q} (a3:0< δ) (hC:0<=C) (f4:0<=C') {K K':Q->H →L[Q] Y} (o:∀ τ> 0,HasDerivAt K (K' τ) τ) (a1:ContinuousOn K' (Ioi 0)) (v:∀ τ> 0,‖K τ‖<=C*(1+1/√τ)) (b3:∀ τ> 0,‖τ•K' τ‖<=C'*(1+1/√τ)) (r:C(Icc (0:Q) δ,H)) {d:Q} (e:d∈Ioo (1/2:Q) 2) :
  let i:ContinuousOn K (Ioi 0):=λ τ hτ=>(o τ hτ).continuousAt.continuousWithinAt
  let Kd (τ:Q):H →L[Q] Y:=τ•K' (d*τ);have j:ContinuousOn Kd (Ioi 0):=coI.smul (a1.comp (cCn.mul cId).continuousOn λ τ hτ=>mPs (by linarith [e.1]) (show 0< τ from hτ))
  have m:∀ τ> 0,‖Kd τ‖<=(4*C')*(1+1/√τ):=λ τ hτ=>by
   have w:0< d:=by linarith [e.1]
   have h1:=b3 (d*τ) (mPs w hτ);have e2:Kd τ=d⁻¹•((d*τ)•K' (d*τ)):=by dsimp only[Kd];rw[sSm,inv_mul_cancel_left₀ w.ne']
   rw[e2,nSm,rNa,aOp (inv_pos.mpr w)];have e7:d⁻¹<=2:=by rw[inv_le_comm₀ w (by norm_num)];linarith [e.1]
   have g1:1/√(d*τ)<=2/√τ:=by
    rw[Real.sqrt_mul w.le,<-one_div_mul_one_div]
    have d7:1/√d<=2:=by
     rw[div_le_iff₀ (sP.mpr w)];have:(1:Q)<=4*d:=by linarith [e.1]
     nlinarith [sqS w.le,sNn d]
    have f5:2/√τ=2*(1/√τ):=by ring
    rw[f5];exact mNr d7 (by positivity)
   calc d⁻¹*‖(d*τ)•K' (d*τ)‖
        <=2*(C'*(1+1/√(d*τ))):=mLm e7 h1 (nNn _) zero_le_two
        _<=2*(C'*(1+2/√τ)):=by gcongr
        _<=4*C'*(1+1/√τ):=by
          have g2:2*(C'*(1+2/√τ))=2*C'+4*C'*(1/√τ):=by ring
          have _he2:4*C'*(1+1/√τ)=4*C'+4*C'*(1/√τ):=by ring
          linarith
  HasDerivAt (vSc a3 hC i v r)
   (vMp a3 (by positivity) j m r) d:=by
 intro i Kd j m;rw[hdTs,mTn];intro ε f9;let Mr:Q:=8*C'*‖r‖+1;have a6:0< Mr:=by dsimp only[Mr];positivity
 let η:Q:=min 1 ((ε/(12*Mr))^2);have a4:0< η:=lMn zero_lt_one (by positivity)
 have b5:∀ {len:Q},0<=len->len<=η->8*C'*‖r‖*(len+2*√len)< ε/2:=by
  intro len d9 a5;have f1:len<=1:=a5.trans (mnL _ _)
  have e5:len<=√len:=by
   conv_lhs=>rw[<-sSq d9]
   exact sLs (by nlinarith)
  have f0:√len<=ε/(12*Mr):=by
   calc √len<=√η:=sLs a5
        _<=√((ε/(12*Mr))^2):=sLs (mnR _ _)
        _ = ε/(12*Mr):=sSq (by positivity)
  have e6:len+2*√len<=3*(ε/(12*Mr)):=by linarith
  have f6:8*C'*‖r‖*(len+2*√len)< Mr*(3*(ε/(12*Mr))):=by
   have d3:8*C'*‖r‖< Mr:=by dsimp only[Mr];linarith
   rcases eq_or_lt_of_le (show 0<=len+2*√len by positivity) with h0 | hp
   · rw[<-h0,mZ];positivity
   · exact lLl (mLpR d3 hp) (mNl e6 a6.le)
  have d6:Mr*(3*(ε/(12*Mr)))=ε/4:=by field_simp[a6.ne'];ring
  linarith
 have d4:=iCp.uniformContinuousOn_of_continuous (a1.mono λ x (hx:x∈Icc (η/2) (2*δ))=>lLl (hfP a4) hx.1)
 let b4:Q:=ε/(4*(δ^2*‖r‖+1));obtain ⟨γ,g0,c5⟩:=mUc.mp d4 b4 (by positivity)
 let ρ:Q:=min (min (d-1/2) (2-d)) (γ/(δ+1));have c1:0< ρ:=lMn (lMn (sbP.mpr e.1) (sbP.mpr e.2)) (by positivity)
 rw[evN,mEn];refine ⟨ρ,c1,λ l hl hne=>?_⟩
 rw[rDe] at hl
 have k:l∈Ioo (1/2:Q) 2:=by
  have h1:|l-d| < min (d-1/2) (2-d):=hl.trans_le (mnL _ _);have h2:=abs_lt.mp h1;exact ⟨by linarith [mnL (d-1/2) (2-d)],by linarith [mnR (d-1/2) (2-d)]⟩
 have c9:max l (1/4)=l:=mxL (by linarith [k.1])
 have c3:max d (1/4)=d:=mxL (by linarith [e.1])
 rw[dEn,slM]
 have b7:‖(l-d)⁻¹•(vSc a3 hC i v r l-vSc a3 hC i v r d)-vMp a3 (by positivity) j m r‖<=3*ε/4:=by
  rw[cmNl _ (by positivity)]
  intro ⟨t,ht⟩;change ‖(l-d)⁻¹•((∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) δ then K (max l (1/4)*(t-s)) (r ⟨s,hs⟩) else 0)-(∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) δ then K (max d (1/4)*(t-s)) (r ⟨s,hs⟩) else 0))-(∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) δ then Kd (t-s) (r ⟨s,hs⟩) else 0)‖<=3*ε/4;simp only[c9,c3]
  have b0:IntervalIntegrable (λ s=>if hs:s∈Icc (0:Q) δ then K (l*(t-s)) (r ⟨s,hs⟩) else 0) volume 0 t:=by
   have a7:ContinuousOn (λ τ=>K (l*τ)) (Ioi 0):=i.comp (cCn.mul cId).continuousOn λ τ hτ=>mPs (by linarith [k.1]) (show 0< τ from hτ)
   have a8:∀ τ> 0,‖K (l*τ)‖<=(C*(1+1/√l))*(1+1/√τ):=λ τ hτ=>by
    have h1:=v (l*τ) (mPs (by linarith [k.1]) hτ)
    rw[Real.sqrt_mul (by linarith [k.1]),<-one_div_mul_one_div] at h1
    have h2:1+(1/√l)*(1/√τ)<=(1+1/√l)*(1+1/√τ):=by
     nlinarith [show 0<=1/√l by positivity,show 0<=1/√τ by positivity]
    exact h1.trans (by nlinarith [mNl h2 hC])
   exact vInt a3 (by positivity) a7 a8 r ht
  have b2:IntervalIntegrable (λ s=>if hs:s∈Icc (0:Q) δ then K (d*(t-s)) (r ⟨s,hs⟩) else 0) volume 0 t:=by
   have a7:ContinuousOn (λ τ=>K (d*τ)) (Ioi 0):=i.comp (cCn.mul cId).continuousOn λ τ hτ=>mPs (by linarith [e.1]) (show 0< τ from hτ)
   have a8:∀ τ> 0,‖K (d*τ)‖<=(C*(1+1/√d))*(1+1/√τ):=λ τ hτ=>by
    have h1:=v (d*τ) (mPs (by linarith [e.1]) hτ)
    rw[Real.sqrt_mul (by linarith [e.1]),<-one_div_mul_one_div] at h1
    have h2:1+(1/√d)*(1/√τ)<=(1+1/√d)*(1+1/√τ):=by
     nlinarith [show 0<=1/√d by positivity,show 0<=1/√τ by positivity]
    exact h1.trans (by nlinarith [mNl h2 hC])
   exact vInt a3 (by positivity) a7 a8 r ht
  have b1:IntervalIntegrable (λ s=>if hs:s∈Icc (0:Q) δ then Kd (t-s) (r ⟨s,hs⟩) else 0) volume 0 t:=vInt a3 (by positivity) j m r ht
  let D (s:Q):Y:=if hs:s∈Icc (0:Q) δ then
   ((l-d)⁻¹•(K (l*(t-s))-K (d*(t-s)))-Kd (t-s)) (r ⟨s,hs⟩) else 0
  have q:IntervalIntegrable (λ s=>(l-d)⁻¹•((if hs:s∈Icc (0:Q) δ then K (l*(t-s)) (r ⟨s,hs⟩) else 0)-(if hs:s∈Icc (0:Q) δ then K (d*(t-s)) (r ⟨s,hs⟩) else 0))) volume 0 t:=(b0.sub b2).smul (l-d)⁻¹
  have e1:(l-d)⁻¹•((∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) δ then K (l*(t-s)) (r ⟨s,hs⟩) else 0)-(∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) δ then K (d*(t-s)) (r ⟨s,hs⟩) else 0))-(∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) δ then Kd (t-s) (r ⟨s,hs⟩) else 0)=∫ s in (0:Q)..t,D s:=by
   rw[<-iSb b0 b2,<-iSm2,<-iSb q b1];refine iCg λ s _=>?_
   dsimp only[D];split_ifs <;> simp[sSb]
  have a2:IntervalIntegrable D volume 0 t:=by
   refine (q.sub b1).congr λ s _=>?_
   dsimp only[D];split_ifs <;> simp[sSb]
  rw[e1];let a:Q:=max 0 (t-η);have a9:0<=a:=lMl _ _;have z:a<=t:=max_le ht.1 (by linarith)
  have c6:t-a<=η:=by dsimp only[a];linarith [lMr (0:Q) (t-η)]
  have f2:=iAa (μ:=volume) (a2.mono_set (uSu lMu (by rw[uOl ht.1];exact ⟨a9,z⟩))) (a2.mono_set (uSu (by rw[uOl ht.1];exact ⟨a9,z⟩) rMu))
  rw[<-f2]
  have b6:‖∫ s in a..t,D s‖<=ε/2:=by
   have f3:=nIl z (f:=D) (μ:=volume);have d0:IntervalIntegrable (λ s=>8*C'*‖r‖*(1+1/√(t-s))) volume a t:=((iiC.add (y1 ht.1)).const_mul (8*C'*‖r‖)).mono_set (uSu (by rw[uOl ht.1];exact ⟨a9,z⟩) rMu)
   have d8:(∫ s in a..t,‖D s‖)<=∫ s in a..t,8*C'*‖r‖*(1+1/√(t-s)):=by
    refine iMar z (a2.mono_set (uSu (by rw[uOl ht.1];exact ⟨a9,z⟩) rMu)).norm d0 ?_
    rw[<-mRc iAc]
    filter_upwards [aRm mIo] with s hs
    have c4:s∈Icc (0:Q) δ:=⟨a9.trans hs.1.le,hs.2.le.trans ht.2⟩;dsimp only[D];rw[dPs c4];have e9:0< t-s:=sbP.mpr hs.2;have h1:=y42 f4 o b3 k e hne e9;have h2:=m (t-s) e9;have h3:‖(l-d)⁻¹•(K (l*(t-s))-K (d*(t-s)))-Kd (t-s)‖<=8*C'*(1+1/√(t-s)):=(nSl _ _).trans (by linarith)
    exact (((l-d)⁻¹•(K (l*(t-s))-K (d*(t-s)))-Kd (t-s)).le_opNorm _).trans (by nlinarith [mLm h3 (cmNc r ⟨s,c4⟩) (nNn _) (by positivity)])
   have d6:(∫ s in a..t,8*C'*‖r‖*(1+1/√(t-s)))=8*C'*‖r‖*((t-a)+2*√(t-a)):=by
    rw[iCm,iAd iiC
      ((y1 ht.1).mono_set
       (uSu (by rw[uOl ht.1];exact ⟨a9,z⟩) rMu)),
     iCt,sEm]
    have c2:(∫ s in a..t,1/√(t-s))=2*√(t-a):=by
     have e2:∀ᵐ s ∂volume,s∈uIoc a t->1/√(t-s)=(t-s)^(-(1/2:Q)):=by
      rw[<-aeR mSu,uOcl z,<-mRc iAo]
      filter_upwards [aRm mIo] with s hs
      rw[rPn (sbP.mpr hs.2).le,<-sEr,one_div]
     rw[iCa e2,iCsl (λ u=>u^(-(1/2:Q))),sS,iRp (Or.inl (by norm_num))]
     have e0:-(1/2:Q)+1=1/2:=by norm_num
     rw[e0,Real.zero_rpow (by norm_num),sZ,<-sEr];ring
    rw[c2];ring
   exact (f3.trans d8).trans (d6.le.trans (b5 (sbN.mpr z) c6).le)
  have b8:‖∫ s in (0:Q)..a,D s‖<=ε/4:=by
   rcases eq_or_lt_of_le a9 with ha_eq | ha_pos
   · rw[<-ha_eq,iSm,norm_zero];positivity
   · have c7:a=t-η:=by
      rcases le_total 0 (t-η) with h | h
      · exact mxR h
      · exfalso;have:a=0:=mxL h;linarith
     have hbd:=nIc (C:=δ*b4*‖r‖) (a:=(0:Q)) (b:=a) (f:=D) (λ s hs=>by
       rw[uOcl ha_pos.le] at hs;have c4:s∈Icc (0:Q) δ:=⟨hs.1.le,(hs.2.trans z).trans ht.2⟩;dsimp only[D];rw[dPs c4];have c8:=z69 (τ:=t-s) a3 a4 o c5 k e hne (hl.trans_le (mnR _ _)) (by linarith [hs.2,c7]) (by linarith [hs.1,ht.2])
       exact (((l-d)⁻¹•(K (l*(t-s))-K (d*(t-s)))-Kd (t-s)).le_opNorm _).trans (mLm c8 (cmNc r ⟨s,c4⟩) (nNn _) (by positivity)))
     rw[sZ,aOp ha_pos] at hbd
     have e8:δ*b4*‖r‖*a<=ε/4:=by
      dsimp only[b4]
      have h1:δ*a*‖r‖<=δ^2*‖r‖+1:=by
       have:=mNr (show δ*a<=δ^2 by nlinarith [z.trans ht.2]) (nNn r)
       linarith
      have h2:δ*(ε/(4*(δ^2*‖r‖+1)))*‖r‖*a=ε/(4*(δ^2*‖r‖+1))*(δ*a*‖r‖):=by ring
      rw[h2];have h3:ε/(4*(δ^2*‖r‖+1))*(δ*a*‖r‖)<=ε/(4*(δ^2*‖r‖+1))*(δ^2*‖r‖+1):=mNl h1 (by positivity)
      have hp:(δ^2*‖r‖+1:Q)≠0:=by positivity
      have h4:ε/(4*(δ^2*‖r‖+1))*(δ^2*‖r‖+1)=ε/4:=by field_simp[hp]
      linarith
     exact hbd.trans e8
  calc ‖(∫ s in (0:Q)..a,D s)+∫ s in a..t,D s‖
       <=‖∫ s in (0:Q)..a,D s‖+‖∫ s in a..t,D s‖:=nAl _ _
       _<=ε/4+ε/2:=aLa b8 b6
       _ = 3*ε/4:=by ring
 exact b7.trans_lt (by linarith)
end
end SogaLocalKernels
namespace SogaLocalMild
open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal InnerProductSpace
open ResolventHeat DiskOperator SogaRadial SogaBridge SogaDuhamel SogaAgmon SogaLocalOps SogaLocalKernels
noncomputable section
structure IDat (M:Q) where
 hM:0< M
 U0:Q->Q
 V0:Q->Q
 W0:Q->Q
 hU0:ContDiffOn Q 2 U0 Q1
 hV0:ContDiffOn Q 1 V0 Q1
 hW0:ContDiffOn Q 2 W0 Q1
 hpos:∀ q∈Q1,0< U0 q/\0< V0 q/\0< W0 q
 bU:d1 U0 1=0
 bW:d1 W0 1=0
 hbd:∀ q∈Q1,U0 q<=M/\|d1 U0 q|<=M/\|d2 U0 q|<=M/\V0 q<=M/\|d1 V0 q|<=M/\W0 q<=M/\|d1 W0 q|<=M/\|d2 W0 q|<=M
abbrev St (δ:Q):=C(Icc (0:Q) δ,CQ) × C(Icc (0:Q) δ,H)
def eQ (u:CQ) (q:Q):Q:=if hq:q∈Q1 then u ⟨q,hq⟩ else 0
lemma z0 (u:CQ):ContinuousOn (eQ u) Q1:=by
 rw[mCo];intro x i ε h;obtain ⟨j,e,d⟩:=mCf.mp u.continuous ⟨x,i⟩ ε h;refine ⟨j,e,λ y hy hdist=>?_⟩
 dsimp only[eQ];rw[dPs hy,dPs i];exact d ⟨y,hy⟩ hdist
def oRC:CQ →L[Q] H:=LinearMap.mkContinuous
  { toFun:=λ u=>oR (eQ u) (z0 u)
    map_add':=λ u v=>by
     rw[<-ofReal_add (z0 u) (z0 v)];refine vq _ _ λ q hq=>?_
     have d:q∈Q1:=iCoc hq;simp[eQ,d]
    map_smul':=λ c u=>by
     change oR (eQ (c•u)) (z0 (c•u))=(c:Z)•oR (eQ u) (z0 u);rw[<-k16 c (z0 u)];refine vq _ _ λ q hq=>?_
     have d:q∈Q1:=iCoc hq
     simp[eQ,d] }
  1
  (λ u=>by
   change ‖oR (eQ u) (z0 u)‖<=1*‖u‖;rw[oM,<-sSq (nNn _),z67]
   have e:(∫ q in (0:Q)..1,eQ u q^2)<=∫ _ in (0:Q)..1,‖u‖^2:=by
    refine iMo (by norm_num) ((z0 u).pow 2 |>.intervalIntegrable_of_Icc z1) iiC λ q hq=>?_
    dsimp only[eQ];rw[dPs hq,<-sq_abs];exact pL0 (aNn _) (cmNc u ⟨q,hq⟩) 2
   rw[iCt,sEm,sZ,oM] at e
   calc √(∫ q in (0:Q)..1,eQ u q^2)<=√(‖u‖^2):=sLs e
        _ = ‖u‖:=sSq (nNn u))
lemma y3 (u:CQ):IRH (oRC u):=yp (z0 u)
lemma yr (u:CQ):‖oRC u‖<=‖u‖:=by
 have d:‖oRC‖<=1:=LinearMap.mkContinuous_norm_le _ zL1 _;exact (oRC.le_opNorm u).trans (by simpa using mNr d (nNn u))
lemma y19:P*P=P:=by
 conv_lhs=>arg 2;rw[P]
 rw[mul_sub,mO,j62,sZ]
lemma qk (g:H):‖P g‖<=‖g‖:=by
 have d:⟪P g,Pc g⟫_ℂ=0:=by
  have j:⟪one,P g⟫_ℂ=0:=by rw[qn,inner_sub_right,inner_smul_right,z19,mO,sS]
  have i:⟪P g,one⟫_ℂ=0:=by rw[<-inner_conj_symm,j,map_zero]
  change ⟪P g,⟪one,g⟫_ℂ•one⟫_ℂ=0;rw[inner_smul_right,i,mZ]
 have e:P g+Pc g=g:=by rw[qn];change (g-Pc g)+Pc g=g;abel
 have h:‖P g+Pc g‖^2=‖P g‖^2+‖Pc g‖^2:=by rw[norm_add_sq (𝕜:=Z),d,map_zero];ring
 rw[e] at h;nlinarith [nNn g,nNn (P g),nNn (Pc g)]
lemma y34 (g:H):‖B g‖<=(1/2)*‖g‖:=by
 have d:B g=mB one g:=by
  apply lpEx
  filter_upwards [jv one g,y20] with q h e
  rw[h,e,oM]
 rw[d]
 calc ‖mB one g‖<=(1/2)*‖one‖*‖g‖:=k6 one g
      _ = (1/2)*‖g‖:=by rw[DiskOperator.norm_one,mO]
def j91:H →L[Q] H:=LinearMap.mkContinuous
  { toFun:=y5
    map_add':=j39
    map_smul':=λ c f=>qr c f }
  1
  (λ f=>by rw[oM];exact (y95 f).le)
lemma y78 {δ C:Q} (k:0< δ) (hC:0<=C) {K:Q->H →L[Q] H} (d:ContinuousOn K (Ioi 0)) (h:∀ τ> 0,‖K τ‖<=C*(1+1/√τ)) (e:∀ τ> 0,∀ f,IRH f->IRH (K τ f)) {r:C(Icc (0:Q) δ,H)} (l:∀ t,IRH (r t)):∀ t,IRH (vMp k hC d h r t):=by
 intro ⟨t,ht⟩;have j:=vInt k hC d h r ht;change j91 (∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) δ then K (t-s) (r ⟨s,hs⟩) else 0)=_;rw[<-j91.intervalIntegral_comp_comm j];refine iCa ?_;rw[<-aeR mSu,uOcl ht.1,<-mRc iAo]
 filter_upwards [aRm mIo] with s hs
 have i:s∈Icc (0:Q) δ:=⟨hs.1.le,hs.2.le.trans ht.2⟩;rw[dPs i];exact e (t-s) (sbP.mpr hs.2) (r ⟨s,i⟩) (l ⟨s,i⟩)
lemma v7 {δ C:Q} (i:0< δ) (hC:0<=C) {K:Q->H →L[Q] H} (e:ContinuousOn K (Ioi 0)) (h:∀ τ> 0,‖K τ‖<=C*(1+1/√τ)) (d:∀ τ> 0,∀ f,IRH f->IRH (K τ f)) {r:C(Icc (0:Q) δ,H)} (j:∀ t,IRH (r t)) (l:Q):∀ t,IRH (vSc i hC e h r l t):=by
 unfold vSc;exact y78 i _ _ _ (λ τ hτ f hf=>d (max l (1/4)*τ) (mPs (lLl (by norm_num) (lMr _ _)) hτ) f hf) j
lemma z63 {a b:Q} {F:Q->H} (e:IntervalIntegrable F volume a b) (d:∀ᵐ s ∂volume,s∈uIoc a b->P (F s)=F s):P (∫ s in a..b,F s)=∫ s in a..b,F s:=by
 change (P.restrictScalars Q) (∫ s in a..b,F s)=∫ s in a..b,F s;rw[<-(P.restrictScalars Q).intervalIntegral_comp_comm e];exact iCa d
def rHL:(H →L[Z] H) →L[Q] (H →L[Q] H):=LinearMap.mkContinuous
  { toFun:=ContinuousLinearMap.restrictScalars Q
    map_add':=λ _ _=>rfl
    map_smul':=λ _ _=>rfl }
  1
  (λ T=>by rw[oM];exact (clmNr (𝕜':=Q) T).le)
def hCv {δ:Q} (_hδ:0< δ) (f:H) (l:Q):C(Icc (0:Q) δ,H) :=
 let d:Q:=max l (1/4);have k:0< d:=lLl (by norm_num) (lMr _ _)
 ⟨λ t=>if t.1=0 then P f else heat S (d*t.1) f,by
  have i:ContinuousOn (λ t:Q=>if t=0 then P f else heat S (d*t) f) (Icc 0 δ):=by
   intro t w;rcases eq_or_lt_of_le w.1 with rfl | htp
   · rw[ContinuousWithinAt,if_pos rfl]
     have r:Tendsto (λ s:Q=>d*s) (𝓝[Ioc (0:Q) δ] 0) (𝓝[>] 0):=by
      refine tNw _ ?_ ?_
      · have h0:ContinuousAt (λ s:Q=>d*s) 0:=cAc.mul cAt
        have q:Tendsto (λ s:Q=>d*s) (𝓝 0) (𝓝 0):=by simpa using h0.tendsto
        exact q.mono_left nWl
      · filter_upwards [smN] with s hs;exact mPs k hs.1
     have u:Tendsto (λ s:Q=>heat S (d*s) f) (𝓝[Ioc (0:Q) δ] 0) (𝓝 (P f)):=(ww f).comp r
     rw[mTn] at u ⊢;intro ε j;have e:=u ε j;rw[evN,mEn] at e;obtain ⟨v,m,h⟩:=e;rw[evN,mEn];refine ⟨v,m,λ s hs hsI=>?_⟩
     rcases eq_or_lt_of_le hsI.1 with rfl | hsp
     · simpa using j
     · rw[if_neg hsp.ne']
       exact h hs ⟨hsp,hsI.2⟩
   · have o:(λ s:Q=>if s=0 then P f else heat S (d*s) f) =ᶠ[𝓝 t] λ s=>heat S (d*s) f:=by
      filter_upwards [Ioi_mem_nhds htp] with s hs;rw[if_neg hs.ne']
     have z:ContinuousAt (λ s:Q=>heat S (d*s) f) t:=by
      have r:ContinuousAt (λ s:Q=>heat S (d*s)) t:=(zs (mPs k htp)).continuousAt.comp (cAc.mul cAt)
      exact r.clm_apply cAc
     exact (z.congr o.symm).continuousWithinAt
  exact i.comp_continuous cSv (λ t=>t.2)⟩
lemma wu {δ:Q} (d:0< δ) (f:H) (l:Q):‖hCv d f l‖<=‖f‖:=by
 rw[cmNl _ (nNn f)];intro ⟨t,ht⟩;change ‖if t=0 then P f else heat S (max l (1/4)*t) f‖<=‖f‖;split_ifs with h0
 · exact qk f
 · have e:0< max l (1/4):=lLl (by norm_num) (lMr _ _)
   exact ((heat S (max l (1/4)*t)).le_opNorm f).trans (by simpa using mNr (j2 S (mL0 e.le ht.1)) (nNn f))
def IDat.uC {M:Q} (d:IDat M):CQ:=⟨λ q=>d.U0 q.1,d.hU0.continuousOn.comp_continuous cSv λ q=>q.2⟩
def IDat.vC {M:Q} (d:IDat M):CQ:=⟨λ q=>d.V0 q.1,d.hV0.continuousOn.comp_continuous cSv λ q=>q.2⟩
lemma IDat.nU {M:Q} (d:IDat M):ContinuousOn (λ q=>-L1 d.U0 q) Q1:=by
 have h:ContinuousOn (d1 d.U0) Q1:=(show ContDiffOn Q 1 _ Q1 from d.hU0.derivWithin (udQ) (by norm_num)).continuousOn
 have e:ContinuousOn (d2 d.U0) Q1:=(show ContDiffOn Q 0 _ Q1 from (show ContDiffOn Q 1 _ Q1 from d.hU0.derivWithin (udQ) (by norm_num)).derivWithin (udQ) (by norm_num)).continuousOn
 exact (coC.mul ((coI.mul e).add h)).neg
lemma IDat.nW {M:Q} (d:IDat M):ContinuousOn (λ q=>-L1 d.W0 q) Q1:=by
 have h:ContinuousOn (d1 d.W0) Q1:=(show ContDiffOn Q 1 _ Q1 from d.hW0.derivWithin (udQ) (by norm_num)).continuousOn
 have e:ContinuousOn (d2 d.W0) Q1:=(show ContDiffOn Q 0 _ Q1 from (show ContDiffOn Q 1 _ Q1 from d.hW0.derivWithin (udQ) (by norm_num)).derivWithin (udQ) (by norm_num)).continuousOn
 exact (coC.mul ((coI.mul e).add h)).neg
def IDat.lU {M:Q} (d:IDat M):H:=oR (λ q=>-L1 d.U0 q) d.nU
def IDat.lW {M:Q} (d:IDat M):H:=oR (λ q=>-L1 d.W0 q) d.nW
lemma IDat.nv {M:Q} (d:IDat M):‖d.vC‖<=M:=by
 rw[cmNl _ d.hM.le];intro ⟨q,hq⟩;change |d.V0 q|<=M;rw[aOp (d.hpos q hq).2.1];exact (d.hbd q hq).2.2.2.1
lemma IDat.nlu {M:Q} (d:IDat M):‖d.lU‖<=8*M:=by
 rw[<-sSq (nNn _),IDat.lU,z67]
 have e:(∫ q in (0:Q)..1,(-L1 d.U0 q)^2)<=∫ _ in (0:Q)..1,(8*M)^2:=by
  refine iMo (by norm_num) ((d.nU.pow 2).intervalIntegrable_of_Icc z1) iiC λ q hq=>?_
  rw[<-sq_abs,abs_neg]
  have j:|L1 d.U0 q|<=8*M:=by
   dsimp only[L1];have h:=d.hbd q hq
   have i:|q*d2 d.U0 q|<=M:=by
    rw[aM,aOn hq.1];exact (mNr hq.2 (aNn _)).trans (by linarith [h.2.2.1])
   calc |4*(q*d2 d.U0 q+d1 d.U0 q)|
        =4*|q*d2 d.U0 q+d1 d.U0 q|:=by rw[aM,aOp (by norm_num)]
        _<=4*(|q*d2 d.U0 q|+|d1 d.U0 q|):=mNl (aAl _ _) (by norm_num)
        _<=4*(M+M):=by linarith [h.2.1]
        _ = 8*M:=by ring
  exact pL0 (aNn _) j 2
 rw[iCt,sEm,sZ,oM] at e
 calc √(∫ q in (0:Q)..1,(-L1 d.U0 q)^2)<=√((8*M)^2):=sLs e
      _ = 8*M:=sSq (by linarith [d.hM])
lemma IDat.nlw {M:Q} (d:IDat M):‖d.lW‖<=8*M:=by
 rw[<-sSq (nNn _),IDat.lW,z67]
 have e:(∫ q in (0:Q)..1,(-L1 d.W0 q)^2)<=∫ _ in (0:Q)..1,(8*M)^2:=by
  refine iMo (by norm_num) ((d.nW.pow 2).intervalIntegrable_of_Icc z1) iiC λ q hq=>?_
  rw[<-sq_abs,abs_neg]
  have j:|L1 d.W0 q|<=8*M:=by
   dsimp only[L1];have h:=d.hbd q hq
   have i:|q*d2 d.W0 q|<=M:=by
    rw[aM,aOn hq.1];exact (mNr hq.2 (aNn _)).trans (by linarith [h.2.2.2.2.2.2.2])
   calc |4*(q*d2 d.W0 q+d1 d.W0 q)|
        =4*|q*d2 d.W0 q+d1 d.W0 q|:=by rw[aM,aOp (by norm_num)]
        _<=4*(|q*d2 d.W0 q|+|d1 d.W0 q|):=mNl (aAl _ _) (by norm_num)
        _<=4*(M+M):=by linarith [h.2.2.2.2.2.2.1]
        _ = 8*M:=by ring
  exact pL0 (aNn _) j 2
 rw[iCt,sEm,sZ,oM] at e
 calc √(∫ q in (0:Q)..1,(-L1 d.W0 q)^2)<=√((8*M)^2):=sLs e
      _ = 8*M:=sSq (by linarith [d.hM])
def Vmap {M δ:Q} (m:0< δ) (d:IDat M) (l:Q) (U:C(Icc (0:Q) δ,CQ)):C(Icc (0:Q) δ,CQ) :=
 let e:Q:=max l (1/4)
 ⟨λ t=>exp (-(e*t.1))•d.vC+e•∫ s in (0:Q)..t.1,if hs:s∈Icc (0:Q) δ then
    exp (-(e*(t.1-s)))•U ⟨s,hs⟩ else 0,by
  have u:Continuous (λ t:Icc (0:Q) δ=>exp (-(e*t.1))•d.vC):=(coExp.comp (cCn.mul cSv).neg).smul cCn
  have r:Continuous (λ t:Icc (0:Q) δ=>e•∫ s in (0:Q)..t.1,if hs:s∈Icc (0:Q) δ then
     exp (-(e*(t.1-s)))•U ⟨s,hs⟩ else 0):=by
   let g:Q->CQ:=λ s=>exp (e*s)•U ⟨max 0 (min s δ),⟨lMl _ _,max_le m.le (mnR _ _)⟩⟩
   have h:Continuous g:=(coExp.comp (cCn.mul cId)).smul (U.continuous.comp (Continuous.subtype_mk (cCn.max (cId.min cCn)) _))
   have o:(λ t:Icc (0:Q) δ=>e•∫ s in (0:Q)..t.1,if hs:s∈Icc (0:Q) δ then
      exp (-(e*(t.1-s)))•U ⟨s,hs⟩ else 0) =
     λ t:Icc (0:Q) δ=>(e*exp (-(e*t.1)))•∫ s in (0:Q)..t.1,g s:=by
    ext t q
    have i:(∫ s in (0:Q)..t.1,if hs:s∈Icc (0:Q) δ then
      exp (-(e*(t.1-s)))•U ⟨s,hs⟩ else 0) =
      exp (-(e*t.1))•∫ s in (0:Q)..t.1,g s:=by
     rw[<-iSm2];refine iCg λ s hs=>?_
     rw[uOl t.2.1] at hs;have k:s∈Icc (0:Q) δ:=⟨hs.1,hs.2.trans t.2.2⟩;rw[dPs k];dsimp only[g];rw[sSm,<-eAd,show -(e*t.1)+e*s=-(e*(t.1-s)) by ring]
     congr 2;exact Subtype.ext (by simp[min_eq_left k.2,mxR k.1])
    rw[i,sSm]
   rw[o];have j:Continuous (λ x:Q=>∫ s in (0:Q)..x,g s):=intervalIntegral.continuous_primitive (λ a b=>h.intervalIntegrable a b) 0
   exact (cCn.mul (coExp.comp (cCn.mul cSv).neg)).smul (j.comp cSv)
  exact u.add r⟩
lemma j94 {M δ:Q} (m:0< δ) (d:IDat M) {l:Q} (q:l∈Ioo (1/2:Q) 2) (U:C(Icc (0:Q) δ,CQ)):‖Vmap m d l U‖<=M+2*δ*‖U‖:=by
 have h:max l (1/4)=l:=mxL (by linarith [q.1])
 have k:0< l:=by linarith [q.1]
 rw[cmNl _ (by nlinarith [d.hM,nNn U])]
 intro ⟨t,ht⟩
 change ‖exp (-(max l (1/4)*t))•d.vC+max l (1/4)•∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) δ then
   exp (-(max l (1/4)*(t-s)))•U ⟨s,hs⟩ else 0‖<=M+2*δ*‖U‖
 rw[h]
 have u:‖exp (-(l*t))•d.vC‖<=M:=by
  rw[nSm,rNa,aOp (eP _)];have e:exp (-(l*t))<=1:=eLo.mpr (by nlinarith [ht.1])
  calc exp (-(l*t))*‖d.vC‖<=1*M:=mLm e d.nv (nNn _) zL1
       _ = M:=oM M
 have r:‖l•∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) δ then
   exp (-(l*(t-s)))•U ⟨s,hs⟩ else 0‖<=2*δ*‖U‖:=by
  rw[nSm,rNa,aOp k]
  have hbd:=nIc (C:=‖U‖) (a:=(0:Q)) (b:=t) (f:=λ s=>if hs:s∈Icc (0:Q) δ then exp (-(l*(t-s)))•U ⟨s,hs⟩ else 0) (λ s hs=>by
    rw[uOcl ht.1] at hs;have j:s∈Icc (0:Q) δ:=⟨hs.1.le,hs.2.trans ht.2⟩;rw[dPs j,nSm,rNa,aOp (eP _)];have e:exp (-(l*(t-s)))<=1:=eLo.mpr (by nlinarith [hs.2])
    calc exp (-(l*(t-s)))*‖U ⟨s,j⟩‖<=1*‖U‖ :=
           mLm e (cmNc U ⟨s,j⟩) (nNn _) zL1
         _ = ‖U‖:=oM _)
  rw[sZ,aOn ht.1] at hbd;have i:0<=‖U‖:=nNn U;have o:‖U‖*t<=‖U‖*δ:=mNl ht.2 i
  calc l*‖∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) δ then exp (-(l*(t-s)))•U ⟨s,hs⟩ else 0‖
       <=l*(‖U‖*δ):=mNl (hbd.trans o) k.le
       _<=2*(‖U‖*δ):=mNr q.2.le (by positivity)
       _ = 2*δ*‖U‖:=by ring
 exact (nAl _ _).trans (aLa u r)
lemma j34 {M δ:Q} (q:0< δ) (d:IDat M) {l:Q} (v:l∈Ioo (1/2:Q) 2) (h e:C(Icc (0:Q) δ,CQ)):‖Vmap q d l h-Vmap q d l e‖<=2*δ*‖h-e‖:=by
 have j:max l (1/4)=l:=mxL (by linarith [v.1])
 have r:0< l:=by linarith [v.1]
 rw[cmNl _ (by positivity)]
 intro ⟨t,ht⟩;change ‖(exp (-(max l (1/4)*t))•d.vC+max l (1/4)•∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) δ then exp (-(max l (1/4)*(t-s)))•h ⟨s,hs⟩ else 0)-(exp (-(max l (1/4)*t))•d.vC+max l (1/4)•∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) δ then exp (-(max l (1/4)*(t-s)))•e ⟨s,hs⟩ else 0)‖<=2*δ*‖h-e‖;rw[j,add_sub_add_left_eq_sub,<-sSb]
 have k:∀ (U:C(Icc (0:Q) δ,CQ)),IntervalIntegrable (λ s=>if hs:s∈Icc (0:Q) δ then exp (-(l*(t-s)))•U ⟨s,hs⟩ else 0) volume 0 t:=by
  intro U;let g:Q->CQ:=λ s=>exp (-(l*(t-s)))•U ⟨max 0 (min s δ),⟨lMl _ _,max_le q.le (mnR _ _)⟩⟩
  have w:Continuous g:=(coExp.comp (cCn.mul (cCn.sub cId)).neg).smul (U.continuous.comp (Continuous.subtype_mk (cCn.max (cId.min cCn)) _));refine (w.intervalIntegrable 0 t).congr λ s hs=>?_
  rw[uOcl ht.1] at hs;have i:s∈Icc (0:Q) δ:=⟨hs.1.le,hs.2.trans ht.2⟩;rw[dPs i];dsimp only[g];congr 2;exact Subtype.ext (by simp[min_eq_left i.2,mxR i.1])
 rw[<-iSb (k h) (k e),nSm,rNa,aOp r]
 have hbd:=nIc (C:=‖h-e‖) (a:=(0:Q)) (b:=t) (f:=λ s=>(if hs:s∈Icc (0:Q) δ then exp (-(l*(t-s)))•h ⟨s,hs⟩ else 0)-(if hs:s∈Icc (0:Q) δ then exp (-(l*(t-s)))•e ⟨s,hs⟩ else 0)) (λ s hs=>by
   rw[uOcl ht.1] at hs;have i:s∈Icc (0:Q) δ:=⟨hs.1.le,hs.2.trans ht.2⟩;rw[dPs i,dPs i,<-sSb,nSm,rNa,aOp (eP _)];have m:exp (-(l*(t-s)))<=1:=eLo.mpr (by nlinarith [hs.2])
   calc exp (-(l*(t-s)))*‖(h-e) ⟨s,i⟩‖<=1*‖h-e‖ :=
          mLm m (cmNc (h-e) ⟨s,i⟩) (nNn _) zL1
        _ = ‖h-e‖:=oM _)
 rw[sZ,aOn ht.1] at hbd;have o:0<=‖h-e‖:=nNn (h-e);have u:‖h-e‖*t<=‖h-e‖*δ:=mNl ht.2 o
 calc l*‖∫ s in (0:Q)..t,((if hs:s∈Icc (0:Q) δ then exp (-(l*(t-s)))•h ⟨s,hs⟩ else 0) -
        (if hs:s∈Icc (0:Q) δ then exp (-(l*(t-s)))•e ⟨s,hs⟩ else 0))‖
      <=l*(‖h-e‖*δ):=mNl (hbd.trans u) r.le
      _<=2*(‖h-e‖*δ):=mNr v.2.le (by positivity)
      _ = 2*δ*‖h-e‖:=by ring
def oEH (τ:Q):H →L[Q] H:=exp (-τ)•kw τ
lemma z2:ContinuousOn oEH (Ioi 0):=by
 have e:ContinuousOn (λ τ=>exp (-τ)) (Ioi 0):=(coExp.comp continuous_neg).continuousOn
 have d:ContinuousOn kw (Ioi 0):=λ τ hτ=>(rHL.continuous.continuousAt.comp (zs hτ).continuousAt).continuousWithinAt
 exact e.smul d
lemma z4 {τ:Q} (d:0< τ):‖oEH τ‖<=1*(1+1/√τ):=by
 dsimp only[oEH,kw];rw[nSm,rNa,aOp (eP _),clmNr];have h:exp (-τ)<=1:=eLo.mpr (by linarith)
 have e:‖heat S τ‖<=1:=j2 S d.le;have i:exp (-τ)*‖heat S τ‖<=1:=(mLm h e (nNn _) zL1).trans (by norm_num)
 nlinarith [show 0<=1/√τ by positivity]
def zx:(H →L[Q] H) →L[Q] (H →L[Q] CQ):=ContinuousLinearMap.compL Q H H CQ rCLM
lemma z3:ContinuousOn oRG (Ioi 0):=λ τ hτ=>by
 have d:oRG=λ x=>zx (rHL (gen S x)):=by ext x f q;rfl
 rw[d];exact ((zx.continuous.comp rHL.continuous).continuousAt.comp (j8 hτ).continuousAt).continuousWithinAt
lemma z6 {τ:Q} (d:0< τ):‖oRG τ‖<=(3/2)*(1+1/√τ):=ContinuousLinearMap.opNorm_le_bound _ (by positivity) λ f=>y13 d f
lemma z5:ContinuousOn oBG (Ioi 0):=λ τ hτ=>by
 have d:Continuous (λ T:H →L[Z] H=>rHL ((ContinuousLinearMap.mul Q (H →L[Z] H) B) T)):=rHL.continuous.comp (ContinuousLinearMap.mul Q (H →L[Z] H) B).continuous
 exact (d.continuousAt.comp (j8 hτ).continuousAt).continuousWithinAt
lemma z7 {τ:Q} (d:0< τ):‖oBG τ‖<=1*(1+1/√τ):=by
 dsimp only[oBG];rw[clmNr];exact (vd d).trans (by linarith)
lemma jb {Y:Type*} [NACG Y] [NS Q Y] [CS Y] {δ C:Q} (h:0< δ) (hC:0<=C) {K:Q->H →L[Q] Y} (d:ContinuousOn K (Ioi 0)) (e:∀ τ> 0,‖K τ‖<=C*(1+1/√τ)) (r:C(Icc (0:Q) δ,H)) (l:Q):‖vSc h hC d e r l‖<=C*(1+1/√(max l (1/4)))*(δ+2*√δ)*‖r‖:=by
 unfold vSc;exact y75 h _ _ _ r
lemma zk {Y:Type*} [NACG Y] [NS Q Y] [CS Y] {δ C:Q} (m:0< δ) (hC:0<=C) {K:Q->H →L[Q] Y} (d:ContinuousOn K (Ioi 0)) (e:∀ τ> 0,‖K τ‖<=C*(1+1/√τ)) (i h:C(Icc (0:Q) δ,H)) (l:Q):vSc m hC d e i l-vSc m hC d e h l=vSc m hC d e (i-h) l:=by
 ext ⟨t,ht⟩;change (∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) δ then K (max l (1/4)*(t-s)) (i ⟨s,hs⟩) else 0)-(∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) δ then K (max l (1/4)*(t-s)) (h ⟨s,hs⟩) else 0)=∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) δ then K (max l (1/4)*(t-s)) ((i-h) ⟨s,hs⟩) else 0;have o:0< max l (1/4):=lLl (by norm_num) (lMr _ _)
 have j:ContinuousOn (λ τ=>K (max l (1/4)*τ)) (Ioi 0):=d.comp (cCn.mul cId).continuousOn λ τ hτ=>mPs o hτ
 have k:∀ τ> 0,‖K (max l (1/4)*τ)‖<=(C*(1+1/√(max l (1/4))))*(1+1/√τ):=λ τ hτ=>by
  have q:=e (max l (1/4)*τ) (mPs o hτ);rw[Real.sqrt_mul o.le,<-one_div_mul_one_div] at q
  have r:1+(1/√(max l (1/4)))*(1/√τ)<=(1+1/√(max l (1/4)))*(1+1/√τ):=by
   nlinarith [show 0<=1/√(max l (1/4)) by positivity,show 0<=1/√τ by positivity]
  exact q.trans (by nlinarith [mNl r hC])
 rw[<-iSb (vInt m (by positivity) j k i ht)
   (vInt m (by positivity) j k h ht)]
 refine iCg λ s _=>?_
 split_ifs with hs
 · rw[<-mSb];rfl
 · simp
lemma zb {Y:Type*} [NACG Y] [NS Q Y] [CS Y] {δ C:Q} (i:0< δ) (t:δ<=1) (hC:0<=C) {K:Q->H →L[Q] Y} (d:ContinuousOn K (Ioi 0)) (e:∀ τ> 0,‖K τ‖<=C*(1+1/√τ)) (r:C(Icc (0:Q) δ,H)) {l:Q} (o:l∈Ioo (1/2:Q) 2):‖max l (1/4)•vSc i hC d e r l‖<=18*C*√δ*‖r‖:=by
 have h:max l (1/4)=l:=mxL (by linarith [o.1])
 have j:0< l:=by linarith [o.1]
 rw[h,nSm,rNa,aOp j];have u:=jb i hC d e r l;rw[h] at u
 have m:1/√l<=2:=by
  rw[div_le_iff₀ (sP.mpr j)];nlinarith [sqS j.le,sNn l,o.1]
 have k:δ<=√δ:=by
  have h1:δ^2<=δ:=by nlinarith
  calc δ=√(δ^2):=(sSq i.le).symm
       _<=√δ:=sLs h1
 have q:‖vSc i hC d e r l‖<=9*C*√δ*‖r‖:=by
  have z:C*(1+1/√l)<=3*C:=by nlinarith
  have w:δ+2*√δ<=3*√δ:=by linarith
  have v:C*(1+1/√l)*(δ+2*√δ)<=(3*C)*(3*√δ):=mLm z w (by positivity) (by positivity)
  exact u.trans (by nlinarith [mNr v (nNn r)])
 have hm:=mNl q j.le;have h2:l*(9*C*√δ*‖r‖)<=2*(9*C*√δ*‖r‖):=mNr o.2.le (by positivity)
 linarith
def cCLM {δ:Q} {X Y:Type*} [NACG X] [NS Q X] [NACG Y] [NS Q Y] (T:X →L[Q] Y) (f:C(Icc (0:Q) δ,X)):C(Icc (0:Q) δ,Y):=⟨λ t=>T (f t),T.continuous.comp f.continuous⟩
def eMd {δ:Q} {Y:Type*} [NACG Y] [NS Q Y] (l:Q) (f:C(Icc (0:Q) δ,Y)):C(Icc (0:Q) δ,Y):=⟨λ t=>exp (-(max l (1/4)*t.1))•f t,(coExp.comp (cCn.mul cSv).neg).smul f.continuous⟩
def cCv {δ:Q} {Y:Type*} [TopologicalSpace Y] (c:Y):C(Icc (0:Q) δ,Y):=⟨λ _=>c,cCn⟩
def pMp {M δ:Q} (e:0< δ) (d:IDat M) (l:Q) (U:C(Icc (0:Q) δ,CQ)):C(Icc (0:Q) δ,H) :=
 let h:Q:=max l (1/4)
 eMd l (hCv e d.lW l)+cCLM ((P.restrictScalars Q).comp oRC) (Vmap e d l U)-eMd l (hCv e (oRC d.vC) l)-h•vSc e zL1 z2 (λ _ hτ=>z4 hτ)
   (cCLM oRC U) l
lemma z52 {M δ:Q} (e:0< δ) (k:δ<=1) (d:IDat M) {l:Q} (o:l∈Ioo (1/2:Q) 2) (U:C(Icc (0:Q) δ,CQ)):‖pMp e d l U‖<=10*M+20*√δ*‖U‖:=by
 have i:max l (1/4)=l:=mxL (by linarith [o.1])
 have h:∀ {f:C(Icc (0:Q) δ,H)},‖eMd l f‖<=‖f‖:=λ {f}=>by
  rw[cmNl _ (nNn f)];intro ⟨t,ht⟩;change ‖exp (-(max l (1/4)*t))•f ⟨t,ht⟩‖<=‖f‖;rw[i,nSm,rNa,aOp (eP _)];have q:exp (-(l*t))<=1:=eLo.mpr (by nlinarith [o.1,ht.1])
  exact (mLm q (cmNc f ⟨t,ht⟩) (nNn _) zL1).trans (by simp)
 have z:‖eMd l (hCv e d.lW l)‖<=8*M:=h.trans ((wu e d.lW l).trans d.nlw)
 have w:‖cCLM ((P.restrictScalars Q).comp oRC) (Vmap e d l U)‖<=M+2*δ*‖U‖:=by
  rw[cmNl _ (by nlinarith [d.hM,nNn U])]
  intro ⟨t,ht⟩;change ‖P (oRC (Vmap e d l U ⟨t,ht⟩))‖<=_;exact ((qk _).trans (yr _)).trans ((cmNc _ _).trans (j94 e d o U))
 have v:‖eMd l (hCv e (oRC d.vC) l)‖<=M:=h.trans ((wu e _ l).trans ((yr _).trans d.nv))
 have j:‖cCLM oRC U‖<=‖U‖:=by
  rw[cmNl _ (nNn U)];intro t;exact (yr _).trans (cmNc U t)
 have u:‖max l (1/4)•vSc e zL1 z2 (λ _ hτ=>z4 hτ) (cCLM oRC U) l‖<=18*√δ*‖U‖:=by
  have r:=zb e k zL1 z2 (λ _ hτ=>z4 hτ) (cCLM oRC U) o
  nlinarith [sNn δ]
 have m:δ<=√δ:=by
  calc δ=√(δ^2):=(sSq e.le).symm
       _<=√δ:=sLs (by nlinarith)
 dsimp only[pMp]
 calc ‖eMd l (hCv e d.lW l)+cCLM ((P.restrictScalars Q).comp oRC) (Vmap e d l U) -
        eMd l (hCv e (oRC d.vC) l) -
        max l (1/4)•vSc e zL1 z2 (λ _ hτ=>z4 hτ) (cCLM oRC U) l‖
      <=‖eMd l (hCv e d.lW l)+cCLM ((P.restrictScalars Q).comp oRC) (Vmap e d l U)-eMd l (hCv e (oRC d.vC) l)‖+_:=nSl _ _
      _<=(‖eMd l (hCv e d.lW l)+cCLM ((P.restrictScalars Q).comp oRC) (Vmap e d l U)‖+_)+_:=aLa (nSl _ _) lRf
      _<=((‖eMd l (hCv e d.lW l)‖+‖cCLM ((P.restrictScalars Q).comp oRC) (Vmap e d l U)‖)+_)+_:=aLa (aLa (nAl _ _) lRf) lRf
      _<=10*M+20*√δ*‖U‖:=by nlinarith [nNn U]
lemma z55 {M δ:Q} (i:0< δ) (r:δ<=1) (d:IDat M) {l:Q} (v:l∈Ioo (1/2:Q) 2) (h e:C(Icc (0:Q) δ,CQ)):‖pMp i d l h-pMp i d l e‖<=20*√δ*‖h-e‖:=by
 have o:pMp i d l h-pMp i d l e=cCLM ((P.restrictScalars Q).comp oRC) (Vmap i d l h-Vmap i d l e)-max l (1/4)•vSc i zL1 z2 (λ _ hτ=>z4 hτ) (cCLM oRC (h-e)) l:=by
  have j:cCLM ((P.restrictScalars Q).comp oRC) (Vmap i d l h)-cCLM ((P.restrictScalars Q).comp oRC) (Vmap i d l e)=cCLM ((P.restrictScalars Q).comp oRC) (Vmap i d l h-Vmap i d l e):=by
   apply cmEx;intro t;change P (oRC _)-P (oRC _)=P (oRC (_-_));rw[mSb,mSb]
  have m:cCLM oRC h-cCLM oRC e=cCLM oRC (h-e):=by
   apply cmEx;intro t;change oRC (h t)-oRC (e t)=oRC (h t-e t);rw[mSb]
  have k:vSc i zL1 z2 (λ _ hτ=>z4 hτ) (cCLM oRC h) l-vSc i zL1 z2 (λ _ hτ=>z4 hτ) (cCLM oRC e) l=vSc i zL1 z2 (λ _ hτ=>z4 hτ) (cCLM oRC (h-e)) l:=by rw[zk,m]
  dsimp only[pMp];rw[<-j,<-k,sSb];abel
 rw[o]
 have h1:‖cCLM ((P.restrictScalars Q).comp oRC) (Vmap i d l h-Vmap i d l e)‖<=2*δ*‖h-e‖:=by
  rw[cmNl _ (by positivity)]
  intro t;exact ((qk _).trans (yr _)).trans ((cmNc _ _).trans (j34 i d v h e))
 have q:‖cCLM oRC (h-e)‖<=‖h-e‖:=(cmNl _ (nNn (h-e))).mpr λ t=>(yr _).trans (cmNc (h-e) t)
 have z:‖max l (1/4)•vSc i zL1 z2 (λ _ hτ=>z4 hτ) (cCLM oRC (h-e)) l‖<=18*√δ*‖h-e‖:=by
  have w:=zb i r zL1 z2 (λ _ hτ=>z4 hτ) (cCLM oRC (h-e)) v
  nlinarith [sNn δ]
 have u:δ<=√δ:=by
  calc δ=√(δ^2):=(sSq i.le).symm
       _<=√δ:=sLs (by nlinarith)
 exact (nSl _ _).trans (by nlinarith [nNn (h-e)])
def rMp {M δ:Q} (a6:0< δ) (d:IDat M) (l:Q) (x:St δ):C(Icc (0:Q) δ,H) :=
 let h:C(Icc (0:Q) δ,H):=pMp a6 d l x.1
 ⟨λ t=>mC0 (x.1 t) (h t)-mB (x.2 t) (h t),by
  rw[mCf];intro e ε b0;let K:Q:=‖x.1‖+‖x.2‖+‖h‖+1;have hK:0< K:=by dsimp only[K];positivity
  obtain ⟨r,k,a0⟩:=mCf.mp x.1.continuous e (ε/(4*K)) (by positivity)
  obtain ⟨q,j,z⟩:=mCf.mp x.2.continuous e (ε/(4*K)) (by positivity)
  obtain ⟨o,i,w⟩:=mCf.mp h.continuous e (ε/(4*K)) (by positivity)
  refine ⟨min (min r q) o,lMn (lMn k j) i,λ t ht=>?_⟩
  have a3:‖x.1 t-x.1 e‖< ε/(4*K):=by simpa [dEn] using a0 t (ht.trans_le ((mnL _ _).trans (mnL _ _)))
  have v:‖x.2 t-x.2 e‖< ε/(4*K):=by simpa [dEn] using z t (ht.trans_le ((mnL _ _).trans (mnR _ _)))
  have u:‖h t-h e‖< ε/(4*K):=by simpa [dEn] using w t (ht.trans_le (mnR _ _))
  rw[dEn]
  have hA:‖mC0 (x.1 t) (h t)-mC0 (x.1 e) (h e)‖<=‖x.1 t-x.1 e‖*‖h t‖+‖x.1 e‖*‖h t-h e‖:=by
   have a1:mC0 (x.1 t) (h t)-mC0 (x.1 e) (h e)=mC0 (x.1 t-x.1 e) (h t)+mC0 (x.1 e) (h t-h e):=by rw[vb,qm];abel
   rw[a1];exact (nAl _ _).trans (aLa (jp _ _) (jp _ _))
  have hB:‖mB (x.2 t) (h t)-mB (x.2 e) (h e)‖<=(1/2)*‖x.2 t-x.2 e‖*‖h t‖+(1/2)*‖x.2 e‖*‖h t-h e‖:=by
   have a1:mB (x.2 t) (h t)-mB (x.2 e) (h e)=mB (x.2 t-x.2 e) (h t)+mB (x.2 e) (h t-h e):=by rw[z20,vf];abel
   rw[a1];exact (nAl _ _).trans (aLa (k6 _ _) (k6 _ _))
  have a7:‖x.1 e‖<=K:=(cmNc x.1 e).trans (by dsimp only[K];linarith [nNn x.2,nNn h])
  have a2:‖x.2 e‖<=K:=(cmNc x.2 e).trans (by dsimp only[K];linarith [nNn x.1,nNn h])
  have m:‖h t‖<=K:=(cmNc h t).trans (by dsimp only[K];linarith [nNn x.1,nNn x.2])
  have a9:‖(mC0 (x.1 t) (h t)-mB (x.2 t) (h t))-(mC0 (x.1 e) (h e)-mB (x.2 e) (h e))‖<=‖mC0 (x.1 t) (h t)-mC0 (x.1 e) (h e)‖+‖mB (x.2 t) (h t)-mB (x.2 e) (h e)‖:=by
   have a8:(mC0 (x.1 t) (h t)-mB (x.2 t) (h t))-(mC0 (x.1 e) (h e)-mB (x.2 e) (h e))=(mC0 (x.1 t) (h t)-mC0 (x.1 e) (h e))-(mB (x.2 t) (h t)-mB (x.2 e) (h e)):=by abel
   rw[a8];exact nSl _ _
  have a5:K*(ε/(4*K))=ε/4:=by field_simp[hK.ne']
  nlinarith [mNl m (nNn (x.1 t-x.1 e)),mNr a7 (nNn (h t-h e)),mNl m (nNn (x.2 t-x.2 e)),mNr a2 (nNn (h t-h e)),mLpL a3 hK,mLpL u hK,mLpL v hK]⟩
def Phi {M δ:Q} (e:0< δ) (d:IDat M) (l:Q) (x:St δ):St δ :=
 let h:Q:=max l (1/4);let r:C(Icc (0:Q) δ,H):=rMp e d l x
 (cCv ⟨λ _=>∫ q in (0:Q)..1,d.U0 q,cCn⟩+cCLM rCLM (hCv e d.lU l)+h•vSc e (by norm_num:(0:Q)<=3/2)
    z3 (λ _ hτ=>z6 hτ) r l,
 cCLM (B.restrictScalars Q) (hCv e d.lU l)+h•vSc e zL1 z5 (λ _ hτ=>z7 hτ) r l)
lemma j77 {M δ:Q} (e:0< δ) (o:δ<=1) (d:IDat M) {l:Q} (u:l∈Ioo (1/2:Q) 2) (x:St δ):‖rMp e d l x‖<=(3/2)*‖x‖*(10*M+20*√δ*‖x‖):=by
 have k:‖x.1‖<=‖x‖:=lMl _ _;have q:‖x.2‖<=‖x‖:=lMr _ _;have h:0<=‖x‖:=(nNn x.1).trans k;have i:‖pMp e d l x.1‖<=10*M+20*√δ*‖x‖:=(z52 e o d u x.1).trans (aLa (le_refl (10*M)) (mNl k (show 0<=20*√δ by positivity)))
 rw[cmNl _ (by have:=d.hM;positivity)]
 intro t;change ‖mC0 (x.1 t) (pMp e d l x.1 t)-mB (x.2 t) (pMp e d l x.1 t)‖<=_;have r:‖x.1 t‖<=‖x‖:=(cmNc x.1 t).trans k;have m:‖x.2 t‖<=‖x‖:=(cmNc x.2 t).trans q;have j:‖pMp e d l x.1 t‖<=10*M+20*√δ*‖x‖:=(cmNc _ t).trans i;have z:‖mC0 (x.1 t) (pMp e d l x.1 t)‖<=‖x‖*(10*M+20*√δ*‖x‖):=(jp _ _).trans (mLm r j (nNn _) h);have w:‖mB (x.2 t) (pMp e d l x.1 t)‖<=(1/2)*‖x‖*(10*M+20*√δ*‖x‖):=(k6 _ _).trans (by have v:=mLm m j (nNn _) h;nlinarith)
 exact (nSl _ _).trans (by linarith)
lemma y88 {M δ R:Q} (i:0< δ) (z:δ<=1) (d:IDat M) {l:Q} (hl:l∈Ioo (1/2:Q) 2) {e h:St δ} (r:‖e‖<=R) (q:‖h‖<=R):‖rMp i d l e-rMp i d l h‖<=(3/2)*(10*M+40*√δ*R)*‖e-h‖:=by
 have a3:‖e.1-h.1‖<=‖e-h‖:=lMl _ _;have a6:‖e.2-h.2‖<=‖e-h‖:=lMr _ _;have u:0<=‖e-h‖:=(nNn (e.1-h.1)).trans a3;have hR:0<=R:=((nNn e.1).trans (lMl _ _)).trans r;have a1:‖e.1‖<=R:=(lMl _ _).trans r;have v:‖pMp i d l e.1‖<=10*M+20*√δ*R:=(z52 i z d hl e.1).trans (aLa (le_refl (10*M)) (mNl a1 (show 0<=20*√δ by positivity)))
 have m:‖pMp i d l e.1-pMp i d l h.1‖<=20*√δ*‖e-h‖:=(z55 i z d hl e.1 h.1).trans (mNl a3 (show 0<=20*√δ by positivity))
 rw[cmNl _ (by have:=d.hM;positivity)]
 intro t;change ‖(mC0 (e.1 t) (pMp i d l e.1 t)-mB (e.2 t) (pMp i d l e.1 t))-(mC0 (h.1 t) (pMp i d l h.1 t)-mB (h.2 t) (pMp i d l h.1 t))‖<=_;have a4:‖e.1 t-h.1 t‖<=‖e-h‖:=(cmNc (e.1-h.1) t).trans a3;have a0:‖e.2 t-h.2 t‖<=‖e-h‖:=(cmNc (e.2-h.2) t).trans a6;have w:‖h.1 t‖<=R:=((cmNc h.1 t).trans (lMl _ _)).trans q;have o:‖h.2 t‖<=R:=((cmNc h.2 t).trans (lMr _ _)).trans q;have j:‖pMp i d l e.1 t‖<=10*M+20*√δ*R:=(cmNc _ t).trans v;have k:‖pMp i d l e.1 t-pMp i d l h.1 t‖<=20*√δ*‖e-h‖:=(cmNc (pMp i d l e.1-pMp i d l h.1) t).trans m
 have hA:‖mC0 (e.1 t) (pMp i d l e.1 t)-mC0 (h.1 t) (pMp i d l h.1 t)‖<=(10*M+40*√δ*R)*‖e-h‖:=by
  have a2:mC0 (e.1 t) (pMp i d l e.1 t)-mC0 (h.1 t) (pMp i d l h.1 t)=mC0 (e.1 t-h.1 t) (pMp i d l e.1 t)+mC0 (h.1 t) (pMp i d l e.1 t-pMp i d l h.1 t):=by rw[vb,qm];abel
  rw[a2];have h1:=(jp _ _).trans (mLm a4 j (nNn _) u);have h2:=(jp _ _).trans (mLm w k (nNn _) hR);exact (nAl _ _).trans (by nlinarith)
 have hB:‖mB (e.2 t) (pMp i d l e.1 t)-mB (h.2 t) (pMp i d l h.1 t)‖<=(1/2)*(10*M+40*√δ*R)*‖e-h‖:=by
  have a2:mB (e.2 t) (pMp i d l e.1 t)-mB (h.2 t) (pMp i d l h.1 t)=mB (e.2 t-h.2 t) (pMp i d l e.1 t)+mB (h.2 t) (pMp i d l e.1 t-pMp i d l h.1 t):=by rw[z20,vf];abel
  rw[a2]
  have h1:=(k6 _ _).trans (by
   have hm:=mLm a0 j (nNn _) u
   calc (1/2)*‖e.2 t-h.2 t‖*‖pMp i d l e.1 t‖
        =(1/2)*(‖e.2 t-h.2 t‖*‖pMp i d l e.1 t‖):=by ring
        _<=(1/2)*(‖e-h‖*(10*M+20*√δ*R)):=mNl hm (by norm_num))
  have h2:=(k6 _ _).trans (by
   have hm:=mLm o k (nNn _) hR
   calc (1/2)*‖h.2 t‖*‖pMp i d l e.1 t-pMp i d l h.1 t‖
        =(1/2)*(‖h.2 t‖*‖pMp i d l e.1 t-pMp i d l h.1 t‖):=by ring
        _<=(1/2)*(R*(20*√δ*‖e-h‖)):=mNl hm (by norm_num))
  exact (nAl _ _).trans (by linarith)
 have a5:(mC0 (e.1 t) (pMp i d l e.1 t)-mB (e.2 t) (pMp i d l e.1 t))-(mC0 (h.1 t) (pMp i d l h.1 t)-mB (h.2 t) (pMp i d l h.1 t))=(mC0 (e.1 t) (pMp i d l e.1 t)-mC0 (h.1 t) (pMp i d l h.1 t))-(mB (e.2 t) (pMp i d l e.1 t)-mB (h.2 t) (pMp i d l h.1 t)):=by abel
 rw[a5];exact (nSl _ _).trans (by linarith)
lemma k12 {M δ:Q} (e:0< δ) (i:δ<=1) (d:IDat M) {l:Q} (u:l∈Ioo (1/2:Q) 2) (x:St δ):‖Phi e d l x‖<=5*M+27*√δ*‖rMp e d l x‖:=by
 apply max_le
 · have r:‖cCv (δ:=δ) (⟨λ _=>∫ q in (0:Q)..1,d.U0 q,cCn⟩:CQ)‖<=M:=by
    rw[cmNl _ d.hM.le];intro _;rw[cmNl _ d.hM.le];intro _;change |∫ q in (0:Q)..1,d.U0 q|<=M;have h:0<=∫ q in (0:Q)..1,d.U0 q:=iNn (by norm_num) λ q hq=>(d.hpos q hq).1.le
    rw[aOn h];have m:(∫ q in (0:Q)..1,d.U0 q)<=∫ _ in (0:Q)..1,M:=iMo (by norm_num) (d.hU0.continuousOn.intervalIntegrable_of_Icc z1) iiC λ q hq=>(d.hbd q hq).1
    simpa using m
   have o:‖cCLM rCLM (hCv e d.lU l)‖<=4*M:=by
    rw[cmNl _ (by linarith [d.hM])];intro t
    change ‖rCLM (hCv e d.lU l t)‖<=4*M;have w:‖rCLM‖<=1/2:=LinearMap.mkContinuous_norm_le _ (by positivity) _
    have v:‖hCv e d.lU l t‖<=8*M:=(cmNc _ t).trans ((wu e d.lU l).trans d.nlu)
    calc ‖rCLM (hCv e d.lU l t)‖<=‖rCLM‖*‖hCv e d.lU l t‖:=rCLM.le_opNorm _
         _<=(1/2)*(8*M):=mLm w v (nNn _) (by positivity)
         _ = 4*M:=by ring
   have j:=zb e i (by norm_num) z3 (λ _ hτ=>z6 hτ) (rMp e d l x) u
   have k:‖max l (1/4)•vSc e (by norm_num:(0:Q)<=3/2) z3 (λ _ hτ=>z6 hτ) (rMp e d l x) l‖<=27*√δ*‖rMp e d l x‖:=j.trans_eq (by ring)
   change ‖cCv _+cCLM rCLM (hCv e d.lU l)+_‖<=_;exact (nAl _ _).trans (aLa ((nAl _ _).trans (by linarith)) k)
 · have z:‖cCLM (B.restrictScalars Q) (hCv e d.lU l)‖<=4*M:=by
    rw[cmNl _ (by linarith [d.hM])];intro t
    change ‖B (hCv e d.lU l t)‖<=4*M;have v:‖hCv e d.lU l t‖<=8*M:=(cmNc _ t).trans ((wu e d.lU l).trans d.nlu);exact (y34 _).trans (by linarith)
   have j:=zb e i zL1 z5 (λ _ hτ=>z7 hτ) (rMp e d l x) u
   dsimp only[Phi];exact (nAl _ _).trans (by nlinarith [d.hM,sNn δ,nNn (rMp e d l x)])
lemma j55 {M δ:Q} (e:0< δ) (j:δ<=1) (d:IDat M) {l:Q} (k:l∈Ioo (1/2:Q) 2) (i h:St δ):‖Phi e d l i-Phi e d l h‖<=27*√δ*‖rMp e d l i-rMp e d l h‖:=by
 apply max_le
 · have o:(Phi e d l i).1-(Phi e d l h).1=max l (1/4)•vSc e (by norm_num:(0:Q)<=3/2)
      z3 (λ _ hτ=>z6 hτ) (rMp e d l i-rMp e d l h) l:=by
    dsimp only[Phi];rw[add_sub_add_left_eq_sub,<-sSb,zk]
   change ‖(Phi e d l i).1-(Phi e d l h).1‖<=_;rw[o];have hbd:=zb e j (by norm_num) z3 (λ _ hτ=>z6 hτ) (rMp e d l i-rMp e d l h) k
   linarith
 · have m:(Phi e d l i).2-(Phi e d l h).2=max l (1/4)•vSc e zL1
      z5 (λ _ hτ=>z7 hτ) (rMp e d l i-rMp e d l h) l:=by
    dsimp only[Phi];rw[add_sub_add_left_eq_sub,<-sSb,zk]
   change ‖(Phi e d l i).2-(Phi e d l h).2‖<=_;rw[m];have hbd:=zb e j zL1 z5 (λ _ hτ=>z7 hτ) (rMp e d l i-rMp e d l h) k
   nlinarith [sNn δ,nNn (rMp e d l i-rMp e d l h)]
def y8 (M:Q):Q:=20*M+1
def df (M:Q):Q:=1/(300*y8 M)^2
lemma yy {M:Q} (hM:0< M):0< y8 M:=by dsimp only[y8];linarith
lemma y58 {M:Q} (hM:0< M):1< y8 M:=by dsimp only[y8];linarith
lemma dp {M:Q} (hM:0< M):0< df M:=by dsimp only[df];have:=yy hM;positivity
lemma y15 {M:Q} (hM:0< M):√(df M)=1/(300*y8 M):=by
 dsimp only[df];rw[Real.sqrt_div zL1,Real.sqrt_one,sSq (by linarith [yy hM])]
lemma k4 {M:Q} (hM:0< M):df M<=1:=by
 dsimp only[df];have d:1< y8 M:=y58 hM;rw[div_le_one (by positivity)];nlinarith
lemma qq {M δ:Q} (h:0< δ) (e:δ<=df M) (d:IDat M) {l:Q} (q:l∈Ioo (1/2:Q) 2) {x:St δ} (o:‖x‖<=y8 M):‖Phi h d l x‖<=y8 M:=by
 have k:0<=‖x‖:=(nNn x.1).trans (lMl _ _);have i:δ<=1:=e.trans (k4 d.hM);have hR:1< y8 M:=y58 d.hM;have j:√δ<=1/(300*y8 M):=(sLs e).trans (y15 d.hM).le
 have v:20*√δ*y8 M<=1:=by
  have:=mNr j (show 0<=20*y8 M by linarith)
  have t:1/(300*y8 M)*(20*y8 M)=1/15:=by field_simp[(yy d.hM).ne'];ring
  linarith
 have w:‖rMp h d l x‖<=3*y8 M^2:=by
  have z:=j77 h i d q x
  have r:10*M+20*√δ*‖x‖<=2*y8 M:=by
   have:20*√δ*‖x‖<=20*√δ*y8 M:=mNl o (by positivity)
   dsimp only[y8] at *;linarith
  have h3:(3/2)*‖x‖*(10*M+20*√δ*‖x‖)<=(3/2)*y8 M*(2*y8 M):=mLm (mNl o (by positivity)) r (by nlinarith [d.hM,sNn δ]) (by positivity)
  linarith
 have m:27*√δ*‖rMp h d l x‖<=(1/2)*y8 M:=by
  have z:27*√δ*‖rMp h d l x‖<=27*(1/(300*y8 M))*(3*y8 M^2):=mLm (mNl j (by positivity)) w (nNn _) (by positivity)
  have r:27*(1/(300*y8 M))*(3*y8 M^2)=(81/300)*y8 M:=by field_simp[(yy d.hM).ne'];ring
  linarith
 have u:5*M<=(1/2)*y8 M:=by dsimp only[y8];linarith [d.hM]
 exact (k12 h i d q x).trans (by linarith)
lemma jm {M δ:Q} (j:0< δ) (i:δ<=df M) (d:IDat M) {l:Q} (w:l∈Ioo (1/2:Q) 2) {h e:St δ} (o:‖h‖<=y8 M) (m:‖e‖<=y8 M):‖Phi j d l h-Phi j d l e‖<=(1/2)*‖h-e‖:=by
 have q:0<=‖h-e‖:=(nNn (h.1-e.1)).trans (lMl _ _);have k:δ<=1:=i.trans (k4 d.hM);have hR:1< y8 M:=y58 d.hM;have u:√δ<=1/(300*y8 M):=(sLs i).trans (y15 d.hM).le
 have a1:40*√δ*y8 M<=1:=by
  have:=mNr u (show 0<=40*y8 M by linarith)
  have a0:1/(300*y8 M)*(40*y8 M)=2/15:=by field_simp[(yy d.hM).ne'];ring
  linarith
 have a2:10*M+40*√δ*y8 M<=2*y8 M:=by dsimp only[y8] at *;linarith [d.hM]
 have hr:=y88 j k d w o m;have v:‖rMp j d l h-rMp j d l e‖<=3*y8 M*‖h-e‖:=hr.trans (by nlinarith)
 have t:=j55 j k d w h e
 have r:27*√δ*(3*y8 M)<=1/2:=by
  have h1:=mNr u (show 0<=81*y8 M by linarith)
  have h2:1/(300*y8 M)*(81*y8 M)=81/300:=by field_simp[(yy d.hM).ne']
  linarith
 exact t.trans (by
  have hm:=mNl v (by positivity:0<=27*√δ)
  have z:=mNr r q
  linarith)
lemma wf {E:Type*} [NACG E] [CS E] {R:Q} (t:0<=R) {f:E->E} (j:∀ x,‖x‖<=R->‖f x‖<=R) (m:∀ x y,‖x‖<=R->‖y‖<=R->‖f x-f y‖<=(1/2)*‖x-y‖):∃ x:E,‖x‖<=R/\f x=x/\Tendsto (λ n=>f^[n] 0) atTop (𝓝 x):=by
 have d:∀ n:ℕ,‖f^[n] 0‖<=R:=by
  intro n;induction n with
  | zero=>simpa using t
  | succ n ih=>rw[Function.iterate_succ_apply'];exact j _ ih
 have o:∀ n:ℕ,dist (f^[n] 0) (f^[n+1] 0)<=R*(1/2)^n:=by
  intro n;induction n with
  | zero =>
   simp only[Function.iterate_zero,id_eq,pow_zero,mO,dist_zero_left];exact j 0 (by simpa using t)
  | succ n ih =>
   rw[Function.iterate_succ_apply',Function.iterate_succ_apply',dEn];rw[dEn] at ih;have v:=m (f^[n] 0) (f^[n+1] 0) (d n) (d (n+1))
   calc ‖f (f^[n] 0)-f (f^[n+1] 0)‖<=(1/2)*‖f^[n] 0-f^[n+1] 0‖:=v
        _<=(1/2)*(R*(1/2)^n):=mNl ih (by positivity)
        _ = R*(1/2)^(n+1):=by rw[pow_succ];ring
 have h:CauchySeq (λ n=>f^[n] 0):=cauchySeq_of_le_geometric (1/2) R (by norm_num) o
 obtain ⟨x,q⟩:=cauchySeq_tendsto_of_complete h;have i:‖x‖<=R:=lOt q.norm (Eventually.of_forall d)
 have l:f x=x:=by
  have e:Tendsto (λ n=>f (f^[n] 0)) atTop (𝓝 (f x)):=by
   rw[mTn] at q ⊢;intro ε r
   filter_upwards [q ε r] with n u
   rw[dEn] at u ⊢;exact (m _ _ (d n) i).trans_lt (by linarith)
  have k:Tendsto (λ n=>f (f^[n] 0)) atTop (𝓝 x):=by
   have:=q.comp (tendsto_add_atTop_nat 1);simpa [Function.comp_def,Function.iterate_succ_apply'] using this
  exact tendsto_nhds_unique e k
 exact ⟨x,i,l,q⟩
def z99 {M δ:Q} (h:0< δ) (e:δ<=df M) (d:IDat M) {l:Q} (i:l∈Ioo (1/2:Q) 2):St δ:=Classical.choose (wf (yy d.hM).le (λ _ hx=>qq h e d i hx) (λ _ _ hx hy=>jm h e d i hx hy))
lemma y85 {M δ:Q} (h:0< δ) (e:δ<=df M) (d:IDat M) {l:Q} (i:l∈Ioo (1/2:Q) 2):‖z99 h e d i‖<=y8 M:=(Classical.choose_spec (wf (yy d.hM).le (λ _ hx=>qq h e d i hx) (λ _ _ hx hy=>jm h e d i hx hy))).1
lemma y33 {M δ:Q} (h:0< δ) (e:δ<=df M) (d:IDat M) {l:Q} (i:l∈Ioo (1/2:Q) 2):Phi h d l (z99 h e d i)=z99 h e d i:=(Classical.choose_spec (wf (yy d.hM).le (λ _ hx=>qq h e d i hx) (λ _ _ hx hy=>jm h e d i hx hy))).2.1
lemma y44 {M δ:Q} (h:0< δ) (e:δ<=df M) (d:IDat M) {l:Q} (i:l∈Ioo (1/2:Q) 2):Tendsto (λ n=>(Phi h d l)^[n] 0) atTop (𝓝 (z99 h e d i)):=(Classical.choose_spec (wf (yy d.hM).le (λ _ hx=>qq h e d i hx) (λ _ _ hx hy=>jm h e d i hx hy))).2.2
lemma j13 {M δ:Q} (h:0< δ) (e:δ<=df M) (d:IDat M) {l:Q} (i:l∈Ioo (1/2:Q) 2) {x:St δ} (k:‖x‖<=y8 M) (j:Phi h d l x=x):x=z99 h e d i:=by
 have m:=jm h e d i k (y85 h e d i);rw[j,y33 h e d i] at m;have o:‖x-z99 h e d i‖=0:=le_antisymm (by linarith) ((nNn (x.1-(z99 h e d i).1)).trans (lMl _ _))
 exact sub_eq_zero.mp (norm_eq_zero.mp o)
def sol {M:Q} (d:IDat M) (l:Q):St (df M) :=
 if hl:l∈Ioo (1/2:Q) 2 then z99 (dp d.hM) lRf d hl else 0
lemma y18 {M:Q} (d:IDat M) {l:Q} (e:l∈Ioo (1/2:Q) 2):sol d l=z99 (dp d.hM) lRf d e:=dPs e
lemma k7 {M:Q} (d:IDat M) {l:Q} (e:l∈Ioo (1/2:Q) 2):‖sol d l‖<=y8 M:=by rw[y18 d e];exact y85 _ _ d e
lemma j7 {M:Q} (d:IDat M) {l:Q} (e:l∈Ioo (1/2:Q) 2):Phi (dp d.hM) d l (sol d l)=sol d l:=by rw[y18 d e];exact y33 _ _ d e
lemma jx {δ:Q} (d:0< δ) {f:H} (h:IRH f) (l:Q) (t:Icc (0:Q) δ):IRH (hCv d f l t):=by
 change IRH (if t.1=0 then P f else heat S (max l (1/4)*t.1) f);split_ifs with h0
 · exact j32 h
 · have e:0< max l (1/4):=lLl (by norm_num) (lMr _ _)
   exact j16 (mPs e (lt_of_le_of_ne t.2.1 (Ne.symm h0))) h
lemma j75 {M δ:Q} (e:0< δ) (d:IDat M) (l:Q) (U:C(Icc (0:Q) δ,CQ)) (t:Icc (0:Q) δ):IRH (pMp e d l U t):=by
 have k:IRH (eMd l (hCv e d.lW l) t):=wg (jx e (yp d.nW) l t);have j:IRH (cCLM ((P.restrictScalars Q).comp oRC) (Vmap e d l U) t):=j32 (y3 _);have i:IRH (eMd l (hCv e (oRC d.vC) l) t):=wg (jx e (y3 d.vC) l t);have h:IRH ((max l (1/4)•vSc e zL1 z2 (λ _ hτ=>z4 hτ) (cCLM oRC U) l) t):=wg (v7 e zL1 z2 (λ _ hτ=>z4 hτ) (λ τ hτ _ hf=>wg (j16 hτ hf)) (λ s=>y3 (U s)) l t)
 exact qy (qy (j48 k j) i) h
lemma vg {M δ:Q} (e:0< δ) (d:IDat M) (l:Q) {x:St δ} (i:∀ t,IRH (x.2 t)) (t:Icc (0:Q) δ):IRH (rMp e d l x t):=by
 have h:IRH (pMp e d l x.1 t):=j75 e d l x.1 t;exact qy (y82 (x.1 t) h) (j27 (i t) h)
lemma k23 {M δ:Q} (e:0< δ) (d:IDat M) (l:Q) {x:St δ} (h:∀ t,IRH (x.2 t)) (t:Icc (0:Q) δ):IRH ((Phi e d l x).2 t):=by
 have j:IRH (cCLM (B.restrictScalars Q) (hCv e d.lU l) t):=z90 (jx e (yp d.nU) l t);have i:IRH ((max l (1/4)•vSc e zL1 z5 (λ _ hτ=>z7 hτ) (rMp e d l x) l) t):=wg (v7 e zL1 z5 (λ _ hτ=>z7 hτ) (λ τ hτ _ hf=>z90 (je hτ hf)) (vg e d l h) l t)
 exact j48 j i
lemma j79 {M δ:Q} (h:0< δ) (e:δ<=df M) (d:IDat M) {l:Q} (o:l∈Ioo (1/2:Q) 2) (t:Icc (0:Q) δ):IRH ((z99 h e d o).2 t):=by
 have m:∀ n:ℕ,∀ s:Icc (0:Q) δ,IRH (((Phi h d l)^[n] 0).2 s):=by
  intro n;induction n with
  | zero=>intro s;exact j93
  | succ n ih=>intro s;rw[Function.iterate_succ_apply'];exact k23 h d l ih s
 have k:=y44 h e d o;have i:Tendsto (λ n:ℕ=>((Phi h d l)^[n] 0).2) atTop (𝓝 ((z99 h e d o).2)):=cS.continuousAt.tendsto.comp k
 have j:Tendsto (λ n:ℕ=>((Phi h d l)^[n] 0).2 t) atTop (𝓝 ((z99 h e d o).2 t)):=by
  rw[mTn] at i ⊢;intro ε q
  filter_upwards [i ε q] with n r
  rw[dEn] at r ⊢;exact (cmNc (((Phi h d l)^[n] 0).2-(z99 h e d o).2) t).trans_lt r
 exact z84 j (Eventually.of_forall λ n=>m n t)
lemma z72 {M:Q} (d:IDat M) {l:Q} (e:l∈Ioo (1/2:Q) 2) (t:Icc (0:Q) (df M)):IRH ((sol d l).2 t):=by rw[y18 d e];exact j79 _ _ d e t
lemma y61 {δ:Q} (e:0< δ) (f:H) (l:Q) (t:Icc (0:Q) δ):P (hCv e f l t)=hCv e f l t:=by
 dsimp only[hCv,ContinuousMap.coe_mk];split_ifs with h0
 · exact cAg (λ T:H →L[Z] H=>T f) y19
 · have h:0< max l (1/4):=lLl (by norm_num) (lMr _ _)
   have d:P*heat S (max l (1/4)*t.1)=heat S (max l (1/4)*t.1):=by rw[P,sub_mul,oM,z25 (mPs h (lt_of_le_of_ne t.2.1 (Ne.symm h0))),sZ]
   exact cAg (λ T:H →L[Z] H=>T f) d
lemma j44 {M δ:Q} (e:0< δ) (d:IDat M) (l:Q) (U:C(Icc (0:Q) δ,CQ)) (t:Icc (0:Q) δ):P (pMp e d l U t)=pMp e d l U t:=by
 have h:∀ (c:Q) (x:H),P (c•x)=c•P x:=λ c x=>(P.restrictScalars Q).map_smul c x
 have q:P (eMd l (hCv e d.lW l) t)=eMd l (hCv e d.lW l) t:=by dsimp only[eMd,ContinuousMap.coe_mk];rw[h,y61]
 have v:P (cCLM ((P.restrictScalars Q).comp oRC) (Vmap e d l U) t)=cCLM ((P.restrictScalars Q).comp oRC) (Vmap e d l U) t:=by
  change (P*P) (oRC (Vmap e d l U t))=P (oRC (Vmap e d l U t));rw[y19]
 have u:P (eMd l (hCv e (oRC d.vC) l) t)=eMd l (hCv e (oRC d.vC) l) t:=by dsimp only[eMd,ContinuousMap.coe_mk];rw[h,y61]
 have r:P ((max l (1/4)•vSc e zL1 z2 (λ _ hτ=>z4 hτ) (cCLM oRC U) l) t)=(max l (1/4)•vSc e zL1 z2 (λ _ hτ=>z4 hτ) (cCLM oRC U) l) t:=by
  change P (max l (1/4)•∫ s in (0:Q)..t.1,if hs:s∈Icc (0:Q) δ then oEH (max l (1/4)*(t.1-s)) (oRC (U ⟨s,hs⟩)) else 0)=_;rw[h];congr 1;have i:0< max l (1/4):=lLl (by norm_num) (lMr _ _)
  have j:ContinuousOn (λ τ=>oEH (max l (1/4)*τ)) (Ioi 0):=z2.comp (cCn.mul cId).continuousOn λ τ hτ=>mPs i hτ
  have k:∀ τ> 0,‖oEH (max l (1/4)*τ)‖<=(1*(1+1/√(max l (1/4))))*(1+1/√τ):=λ τ hτ=>by
   have q:=z4 (mPs i hτ);rw[Real.sqrt_mul i.le,<-one_div_mul_one_div] at q;nlinarith [show 0<=1/√(max l (1/4)) by positivity,show 0<=1/√τ by positivity]
  refine z63 (vInt e (by positivity) j k (cCLM oRC U) t.2) ?_
  rw[<-aeR mSu,uOcl t.2.1,<-mRc iAo]
  filter_upwards [aRm mIo] with s hs
  have m:s∈Icc (0:Q) δ:=⟨hs.1.le,hs.2.le.trans t.2.2⟩;rw[dPs m];dsimp only[oEH,kw];change P (exp (-(max l (1/4)*(t.1-s)))•heat S (max l (1/4)*(t.1-s)) (oRC (U ⟨s,m⟩)))=_;rw[h];congr 1;have o:P*heat S (max l (1/4)*(t.1-s))=heat S (max l (1/4)*(t.1-s)):=by rw[P,sub_mul,oM,z25 (mPs i (sbP.mpr hs.2)),sZ]
  exact cAg (λ T:H →L[Z] H=>T _) o
 change P ((eMd l (hCv e d.lW l) t+cCLM ((P.restrictScalars Q).comp oRC) (Vmap e d l U) t-eMd l (hCv e (oRC d.vC) l) t)-_)=_;rw[mSb,mSb,mAd,q,v,u,r];rfl
lemma yw {f:H} (e:IRH f):oRC (rCLM f)=S f:=by
 change oR (eQ (rCLM f)) (z0 _)=S f;rw[<-zq e];refine vq _ _ λ q hq=>?_
 have d:q∈Q1:=iCoc hq;simp[eQ,d,ja]
lemma k22:P*star B=star B:=by
 have h:star B=P*star A:=by rw[B,star_mul,yh.star_eq]
 rw[h,<-mAs,y19]
lemma z18 {M:Q} (d:IDat M) {l:Q} (hl:l∈Ioo (1/2:Q) 2) (t:Icc (0:Q) (df M)):oRC ((sol d l).1 t)=((∫ q in (0:Q)..1,d.U0 q:Q):Z)•one+(star B) ((sol d l).2 t):=by
 have w:=j7 d hl
 have u:(sol d l).1 t=(Phi (dp d.hM) d l (sol d l)).1 t :=
  cAg (λ x:St (df M)=>x.1 t) w.symm
 have i:(sol d l).2 t=(Phi (dp d.hM) d l (sol d l)).2 t :=
  cAg (λ x:St (df M)=>x.2 t) w.symm
 rw[u,i];dsimp only[Phi];change oRC (⟨λ _=>∫ q in (0:Q)..1,d.U0 q,cCn⟩+rCLM (hCv (dp d.hM) d.lU l t)+max l (1/4)•(vSc (dp d.hM) (by norm_num:(0:Q)<=3/2) z3 (λ _ hτ=>z6 hτ) (rMp (dp d.hM) d l (sol d l)) l t))=((∫ q in (0:Q)..1,d.U0 q:Q):Z)•one+(star B) (B (hCv (dp d.hM) d.lU l t)+max l (1/4)•(vSc (dp d.hM) zL1 z5 (λ _ hτ=>z7 hτ) (rMp (dp d.hM) d l (sol d l)) l t))
 rw[mAd,mAd,mSm,mAd,
  show ∀ (c:Q) (x:H),(star B) (c•x)=c•(star B) x from λ c x=>((star B).restrictScalars Q).map_smul c x]
 have j:oRC ⟨λ _=>∫ q in (0:Q)..1,d.U0 q,cCn⟩=((∫ q in (0:Q)..1,d.U0 q:Q):Z)•one:=by
  apply lpEx;change (oR (eQ ⟨λ _=>∫ q in (0:Q)..1,d.U0 q,cCn⟩) (z0 _):Q->Z) =ᵐ[μq] _
  filter_upwards [z8 (z0 ⟨λ _=>∫ q in (0:Q)..1,d.U0 q,cCn⟩),lpSm ((∫ q in (0:Q)..1,d.U0 q:Q):Z) one,y20,aRm mIc] with q z h2 h3 hq
  rw[z,h2,Pi.smul_apply,h3,sEm,mO];have a0:q∈Q1:=iCoc hq;simp[eQ,a0]
 have r:oRC (rCLM (hCv (dp d.hM) d.lU l t))=(star B) (B (hCv (dp d.hM) d.lU l t)):=by
  have hr:IRH (hCv (dp d.hM) d.lU l t):=jx (dp d.hM) (yp d.nU) l t;rw[yw hr];rfl
 have v:oRC (vSc (dp d.hM) (by norm_num:(0:Q)<=3/2) z3 (λ _ hτ=>z6 hτ) (rMp (dp d.hM) d l (sol d l)) l t)=(star B) (vSc (dp d.hM) zL1 z5 (λ _ hτ=>z7 hτ) (rMp (dp d.hM) d l (sol d l)) l t):=by
  have e:0< max l (1/4):=lLl (by norm_num) (lMr _ _)
  have o:=vInt (dp d.hM) (by positivity:0<=(3/2:Q)*(1+1/√(max l (1/4)))) (K:=λ τ=>oRG (max l (1/4)*τ)) (z3.comp (cCn.mul cId).continuousOn λ τ hτ=>mPs e hτ) (λ τ hτ=>by
    have z:=z6 (mPs e hτ);rw[Real.sqrt_mul e.le,<-one_div_mul_one_div] at z
    nlinarith [show 0<=1/√(max l (1/4)) by positivity,show 0<=1/√τ by positivity])
   (rMp (dp d.hM) d l (sol d l)) t.2
  have m:=vInt (dp d.hM) (by positivity:0<=(1:Q)*(1+1/√(max l (1/4)))) (K:=λ τ=>oBG (max l (1/4)*τ)) (z5.comp (cCn.mul cId).continuousOn λ τ hτ=>mPs e hτ) (λ τ hτ=>by
    have z:=z7 (mPs e hτ);rw[Real.sqrt_mul e.le,<-one_div_mul_one_div] at z
    nlinarith [show 0<=1/√(max l (1/4)) by positivity,show 0<=1/√τ by positivity])
   (rMp (dp d.hM) d l (sol d l)) t.2
  change oRC (∫ s in (0:Q)..t.1,_)=((star B).restrictScalars Q) (∫ s in (0:Q)..t.1,_);rw[<-oRC.intervalIntegral_comp_comm o,<-((star B).restrictScalars Q).intervalIntegral_comp_comm m];refine iCa ?_;rw[<-aeR mSu,uOcl t.2.1,<-mRc iAo]
  filter_upwards [aRm mIo] with s hs
  have k:s∈Icc (0:Q) (df M):=⟨hs.1.le,hs.2.le.trans t.2.2⟩;rw[dPs k,dPs k];have h:IRH (rMp (dp d.hM) d l (sol d l) ⟨s,k⟩):=vg (dp d.hM) d l (z72 d hl) ⟨s,k⟩;change oRC (rCLM (gen S (max l (1/4)*(t.1-s)) _))=(star B) (B (gen S (max l (1/4)*(t.1-s)) _));rw[yw (je (mPs e (sbP.mpr hs.2)) h)];rfl
 rw[j,r,v,add_assoc]
lemma k5 {M:Q} (d:IDat M) {l:Q} (e:l∈Ioo (1/2:Q) 2) (t:Icc (0:Q) (df M)):P (oRC ((sol d l).1 t))=(star B) ((sol d l).2 t):=by
 rw[z18 d e t,mAd,mSm,k15,smul_zero,zA];exact cAg (λ T:H →L[Z] H=>T ((sol d l).2 t)) k22
lemma q4 {Y:Type*} [NACG Y] [NS Q Y] [CS Y] {δ i l C:Q} (r:0< δ) (q:0< i) (hC:0<=C) (hl:l∈Ioo (1/2:Q) 2) (h:l*i<=δ) {K:Q->H →L[Q] Y} (e:ContinuousOn K (Ioi 0)) (k:∀ τ> 0,‖K τ‖<=C*(1+1/√τ)) (f:C(Icc (0:Q) δ,H)) (s:Icc (0:Q) i) :
  have d:0< l:=by linarith [hl.1]
  let j:C(Icc (0:Q) i,H):=⟨λ u=>f ⟨l*u.1,mL0 d.le u.2.1,(mNl u.2.2 d.le).trans h⟩,f.continuous.comp (Continuous.subtype_mk (cCn.mul cSv) _)⟩
  l•vSc q hC e k j l s=vSc r hC e k f 1
    ⟨l*s.1,mL0 d.le s.2.1,(mNl s.2.2 d.le).trans h⟩:=by
 intro d j;have w:max l (1/4)=l:=mxL (by linarith [hl.1])
 have z:max (1:Q) (1/4)=1:=mxL (by norm_num)
 change l•∫ u in (0:Q)..s.1,(if hu:u∈Icc (0:Q) i then
   K (max l (1/4)*(s.1-u)) (j ⟨u,hu⟩) else 0) =
  ∫ v in (0:Q)..(l*s.1),(if hv:v∈Icc (0:Q) δ then
   K (max (1:Q) (1/4)*(l*s.1-v)) (f ⟨v,hv⟩) else 0)
 rw[w,z];have m:=intervalIntegral.integral_comp_mul_left (a:=(0:Q)) (b:=s.1) (c:=l) (f:=λ v=>if hv:v∈Icc (0:Q) δ then K (1*(l*s.1-v)) (f ⟨v,hv⟩) else 0)
 rw[mZ] at m
 have t:(∫ u in (0:Q)..s.1,if hu:u∈Icc (0:Q) i then K (l*(s.1-u)) (j ⟨u,hu⟩) else 0)=∫ u in (0:Q)..s.1,if hv:l*u∈Icc (0:Q) δ then K (1*(l*s.1-l*u)) (f ⟨l*u,hv⟩) else 0:=by
  refine iCg λ u hu=>?_
  rw[uOl s.2.1] at hu;have o:u∈Icc (0:Q) i:=⟨hu.1,hu.2.trans s.2.2⟩;have a0:l*u∈Icc (0:Q) δ:=⟨mL0 d.le o.1,(mNl o.2 d.le).trans h⟩;rw[dPs o,dPs a0,show 1*(l*s.1-l*u)=l*(s.1-u) by ring];rfl
 rw[t,m d.ne',sSm,mul_inv_cancel₀ d.ne',oSm]
lemma z51 {M:Q} (d:IDat M) {l:Q} (hl:l∈Ioo (1/2:Q) 2) {t:Q} (b4:0<=t) (b3:t<=df M) (b6:l*t<=df M):(sol d l).1 ⟨t,b4,b3⟩=(sol d 1).1 ⟨l*t,by nlinarith [hl.1],b6⟩/\(sol d l).2 ⟨t,b4,b3⟩=(sol d 1).2 ⟨l*t,by nlinarith [hl.1],b6⟩:=by
 have h:0< l:=by linarith [hl.1]
 have r:(1:Q)∈Ioo (1/2:Q) 2:=⟨by norm_num,by norm_num⟩
 let k:Q:=min (df M) (df M/l);have e:0< k:=lMn (dp d.hM) (div_pos (dp d.hM) h);have i:k<=df M:=mnL _ _
 have j:l*k<=df M:=by
  have:k<=df M/l:=mnR _ _;exact (mNl this h.le).trans (by rw[mul_div_cancel₀ _ h.ne'])
 have q:t∈Icc (0:Q) k:=⟨b4,le_min b3 (by rw[le_div_iff₀ h];linarith)⟩
 let z:St k:=(⟨λ s=>(sol d l).1 ⟨s.1,s.2.1,s.2.2.trans i⟩,(sol d l).1.continuous.comp (Continuous.subtype_mk cSv _)⟩,⟨λ s=>(sol d l).2 ⟨s.1,s.2.1,s.2.2.trans i⟩,(sol d l).2.continuous.comp (Continuous.subtype_mk cSv _)⟩)
 let y:St k:=(⟨λ s=>(sol d 1).1 ⟨l*s.1,mL0 h.le s.2.1,(mNl s.2.2 h.le).trans j⟩,(sol d 1).1.continuous.comp (Continuous.subtype_mk (cCn.mul cSv) _)⟩,⟨λ s=>(sol d 1).2 ⟨l*s.1,mL0 h.le s.2.1,(mNl s.2.2 h.le).trans j⟩,(sol d 1).2.continuous.comp (Continuous.subtype_mk (cCn.mul cSv) _)⟩)
 have w:‖z‖<=y8 M:=by
  have hm:‖sol d l‖<=y8 M:=k7 d hl;refine max_le ?_ ?_
  · rw[cmNl _ (yy d.hM).le];intro s
    exact ((cmNc (sol d l).1 _).trans (lMl _ _)).trans hm
  · rw[cmNl _ (yy d.hM).le];intro s
    exact ((cmNc (sol d l).2 _).trans (lMr _ _)).trans hm
 have a0:‖y‖<=y8 M:=by
  have hm:‖sol d 1‖<=y8 M:=k7 d r;refine max_le ?_ ?_
  · rw[cmNl _ (yy d.hM).le];intro s
    exact ((cmNc (sol d 1).1 _).trans (lMl _ _)).trans hm
  · rw[cmNl _ (yy d.hM).le];intro s
    exact ((cmNc (sol d 1).2 _).trans (lMr _ _)).trans hm
 have a8:Phi e d l z=z:=by
  have a4:=j7 d hl
  have hV:∀ u:Icc (0:Q) k,Vmap e d l z.1 u=Vmap (dp d.hM) d l (sol d l).1 ⟨u.1,u.2.1,u.2.2.trans i⟩:=by
   intro u;change exp (-(max l (1/4)*u.1))•d.vC+max l (1/4)•_ = exp (-(max l (1/4)*u.1))•d.vC+max l (1/4)•_;congr 2;refine iCg λ v hv=>?_
   rw[uOl u.2.1] at hv;rw[dPs ⟨hv.1,hv.2.trans u.2.2⟩,dPs ⟨hv.1,(hv.2.trans u.2.2).trans i⟩];rfl
  have b9:∀ u:Icc (0:Q) k,pMp e d l z.1 u=pMp (dp d.hM) d l (sol d l).1 ⟨u.1,u.2.1,u.2.2.trans i⟩:=by
   intro u;change (exp (-(max l (1/4)*u.1))•hCv e d.lW l u+P (oRC (Vmap e d l z.1 u))-exp (-(max l (1/4)*u.1))•hCv e (oRC d.vC) l u)-max l (1/4)•_ = (exp (-(max l (1/4)*u.1))•hCv (dp d.hM) d.lW l ⟨u.1,u.2.1,u.2.2.trans i⟩+P (oRC (Vmap (dp d.hM) d l (sol d l).1 ⟨u.1,u.2.1,u.2.2.trans i⟩))-exp (-(max l (1/4)*u.1))•hCv (dp d.hM) (oRC d.vC) l ⟨u.1,u.2.1,u.2.2.trans i⟩)-max l (1/4)•_;rw[hV u];congr 2;refine iCg λ v hv=>?_
   rw[uOl u.2.1] at hv;rw[dPs ⟨hv.1,hv.2.trans u.2.2⟩,dPs ⟨hv.1,(hv.2.trans u.2.2).trans i⟩];rfl
  have hr:∀ u:Icc (0:Q) k,rMp e d l z u=rMp (dp d.hM) d l (sol d l) ⟨u.1,u.2.1,u.2.2.trans i⟩:=by
   intro u;change mC0 (z.1 u) (pMp e d l z.1 u)-mB (z.2 u) (pMp e d l z.1 u)=_;rw[b9 u];rfl
  apply Prod.ext
  · apply cmEx;intro s
    have h1:=cAg (λ x:St (df M)=>x.1 ⟨s.1,s.2.1,s.2.2.trans i⟩) a4
    change (Phi e d l z).1 s=(sol d l).1 ⟨s.1,s.2.1,s.2.2.trans i⟩;rw[<-h1]
    change _+rCLM (hCv e d.lU l s)+max l (1/4)•_ =
     _+rCLM (hCv (dp d.hM) d.lU l ⟨s.1,s.2.1,s.2.2.trans i⟩)+max l (1/4)•_
    congr 2;refine iCg λ v hv=>?_
    rw[uOl s.2.1] at hv;have o:v∈Icc (0:Q) k:=⟨hv.1,hv.2.trans s.2.2⟩;rw[dPs o,dPs ⟨o.1,o.2.trans i⟩,hr ⟨v,o⟩]
  · apply cmEx;intro s
    have h2:=cAg (λ x:St (df M)=>x.2 ⟨s.1,s.2.1,s.2.2.trans i⟩) a4
    change (Phi e d l z).2 s=(sol d l).2 ⟨s.1,s.2.1,s.2.2.trans i⟩;rw[<-h2];change B (hCv e d.lU l s)+max l (1/4)•_ = B (hCv (dp d.hM) d.lU l ⟨s.1,s.2.1,s.2.2.trans i⟩)+max l (1/4)•_;congr 2;refine iCg λ v hv=>?_
    rw[uOl s.2.1] at hv;have o:v∈Icc (0:Q) k:=⟨hv.1,hv.2.trans s.2.2⟩;rw[dPs o,dPs ⟨o.1,o.2.trans i⟩,hr ⟨v,o⟩]
 have a9:Phi e d l y=y:=by
  have a4:=j7 d r;have a2:max l (1/4)=l:=mxL (by linarith [hl.1])
  have a3:max (1:Q) (1/4)=1:=mxL (by norm_num)
  have m:∀ (f:H) (s:Icc (0:Q) k),hCv e f l s=hCv (dp d.hM) f 1 ⟨l*s.1,mL0 h.le s.2.1,(mNl s.2.2 h.le).trans j⟩:=by
   intro f s;change (if s.1=0 then P f else heat S (max l (1/4)*s.1) f)=if l*s.1=0 then P f else heat S (max (1:Q) (1/4)*(l*s.1)) f;rw[a2,a3,oM]
   by_cases hs0:s.1=0
   · simp[hs0]
   · have b5:l*s.1≠0:=mul_ne_zero h.ne' hs0
     rw[if_neg hs0,if_neg b5]
  have b0:∀ s:Icc (0:Q) k,Vmap e d l y.1 s=Vmap (dp d.hM) d 1 (sol d 1).1 ⟨l*s.1,mL0 h.le s.2.1,(mNl s.2.2 h.le).trans j⟩:=by
   intro s;change exp (-(max l (1/4)*s.1))•d.vC+max l (1/4)•_ = exp (-(max (1:Q) (1/4)*(l*s.1)))•d.vC+max (1:Q) (1/4)•_;rw[a2,a3,oM,oSm];congr 1
   have a7:=intervalIntegral.integral_comp_mul_left (a:=(0:Q)) (b:=s.1) (c:=l) (f:=λ v=>if hv:v∈Icc (0:Q) (df M) then
     exp (-(1*(l*s.1-v)))•(sol d 1).1 ⟨v,hv⟩ else 0)
   rw[mZ] at a7
   have c0:(∫ u in (0:Q)..s.1,if hu:u∈Icc (0:Q) k then
      exp (-(l*(s.1-u)))•y.1 ⟨u,hu⟩ else 0) =
     ∫ u in (0:Q)..s.1,if hv:l*u∈Icc (0:Q) (df M) then
      exp (-(1*(l*s.1-l*u)))•(sol d 1).1 ⟨l*u,hv⟩ else 0:=by
    refine iCg λ u hu=>?_
    rw[uOl s.2.1] at hu;have b2:u∈Icc (0:Q) k:=⟨hu.1,hu.2.trans s.2.2⟩;have c1:l*u∈Icc (0:Q) (df M):=⟨mL0 h.le b2.1,(mNl b2.2 h.le).trans j⟩;rw[dPs b2,dPs c1,show 1*(l*s.1-l*u)=l*(s.1-u) by ring];rfl
   change l•(∫ u in (0:Q)..s.1,if hu:u∈Icc (0:Q) k then exp (-(l*(s.1-u)))•y.1 ⟨u,hu⟩ else 0)=_;rw[c0,a7 h.ne',sSm,mul_inv_cancel₀ h.ne',oSm]
  have a6:∀ s:Icc (0:Q) k,pMp e d l y.1 s=pMp (dp d.hM) d 1 (sol d 1).1 ⟨l*s.1,mL0 h.le s.2.1,(mNl s.2.2 h.le).trans j⟩:=by
   intro s;have hv:=q4 (dp d.hM) e zL1 hl j z2 (λ _ hτ=>z4 hτ) (cCLM oRC (sol d 1).1) s
   dsimp only[pMp,eMd,cCLM,ContinuousMap.sub_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.coe_mk];rw[a2,a3,oM,oSm,m d.lW s,m (oRC d.vC) s,b0 s];exact cAg (λ z=>_-z) hv
  have a1:rMp e d l y=⟨λ u=>rMp (dp d.hM) d 1 (sol d 1) ⟨l*u.1,mL0 h.le u.2.1,(mNl u.2.2 h.le).trans j⟩,(rMp (dp d.hM) d 1 (sol d 1)).continuous.comp (Continuous.subtype_mk (cCn.mul cSv) _)⟩:=by
   apply cmEx;intro s;change mC0 (y.1 s) (pMp e d l y.1 s)-mB (y.2 s) (pMp e d l y.1 s)=_;rw[a6 s];rfl
  apply Prod.ext
  · apply cmEx;intro s
    have h1:=cAg (λ x:St (df M)=>x.1 ⟨l*s.1,mL0 h.le s.2.1,(mNl s.2.2 h.le).trans j⟩) a4
    change (Phi e d l y).1 s=(sol d 1).1 _;rw[<-h1];have b1:=q4 (dp d.hM) e (by norm_num:(0:Q)<=3/2) hl j z3 (λ _ hτ=>z6 hτ) (rMp (dp d.hM) d 1 (sol d 1)) s
    dsimp only[Phi,cCv,cCLM,ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.coe_mk];rw[a2,a3,oSm,m d.lU s,a1];exact cAg (λ z=>_+z) b1
  · apply cmEx;intro s
    have h2:=cAg (λ x:St (df M)=>x.2 ⟨l*s.1,mL0 h.le s.2.1,(mNl s.2.2 h.le).trans j⟩) a4
    change (Phi e d l y).2 s=(sol d 1).2 _;rw[<-h2];have b1:=q4 (dp d.hM) e zL1 hl j z5 (λ _ hτ=>z7 hτ) (rMp (dp d.hM) d 1 (sol d 1)) s
    dsimp only[Phi,cCLM,ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.coe_mk];rw[a2,a3,oSm,m d.lU s,a1];exact cAg (λ z=>_+z) b1
 have b7:z=y:=(j13 e i d hl w a8).trans (j13 e i d hl a0 a9).symm
 exact ⟨cAg (λ f:St k=>f.1 ⟨t,q⟩) b7,
    cAg (λ f:St k=>f.2 ⟨t,q⟩) b7⟩
end
end SogaLocalMild
namespace SogaLocalSmooth
open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal InnerProductSpace
open ResolventHeat DiskOperator SogaRadial SogaBridge SogaDuhamel SogaAgmon
 SogaLocalOps SogaLocalKernels SogaLocalMild
noncomputable section
def HND {E:Type*} [NACG E] [NS Q E] (f:Q->E) (f':E) (d:Q):Prop:=∀ ε> 0,∃ ρ> 0,∀ l:Q,0 < |l-d|->|l-d| < ρ->‖(l-d)⁻¹•(f l-f d)-f'‖< ε
lemma nSmE {E:Type*} [NACG E] [NS Q E] (c:Q) (x:E):‖c•x‖=|c| * ‖x‖:=by
 by_cases hc:c=0
 · subst hc;simp
 · apply le_antisymm
   · simpa [rNa] using norm_smul_le c x
   · have d:=norm_smul_le c⁻¹ (c•x)
     rw[sSm,inv_mul_cancel₀ hc,oSm,rNa,abs_inv] at d;rwa [le_inv_mul_iff₀ (abs_pos.mpr hc)] at d
lemma HND.const {E:Type*} [NACG E] [NS Q E] (c:E) (d:Q):HND (λ _=>c) 0 d:=λ ε hε=>⟨1,zero_lt_one,λ _ _ _=>by simpa using hε⟩
lemma HND.add {E:Type*} [NACG E] [NS Q E] {f g:Q->E} {f' o:E} {d:Q} (u:HND f f' d) (t:HND g o d):HND (λ l=>f l+g l) (f'+o) d:=by
 intro ε r;obtain ⟨j,h,m⟩:=u (ε/2) (by positivity)
 obtain ⟨i,e,k⟩:=t (ε/2) (by positivity)
 refine ⟨min j i,lMn h e,λ l hpos hlt=>?_⟩
 have w:=m l hpos (hlt.trans_le (mnL _ _));have v:=k l hpos (hlt.trans_le (mnR _ _))
 have q:(l-d)⁻¹•((f l+g l)-(f d+g d))-(f'+o)=((l-d)⁻¹•(f l-f d)-f')+((l-d)⁻¹•(g l-g d)-o):=by
  rw[show (f l+g l)-(f d+g d)=(f l-f d)+(g l-g d) by abel,sAd];abel
 rw[q];exact (nAl _ _).trans_lt (by linarith)
lemma HND.neg {E:Type*} [NACG E] [NS Q E] {f:Q->E} {f':E} {d:Q} (k:HND f f' d):HND (λ l=>-f l) (-f') d:=by
 intro ε h;obtain ⟨j,e,m⟩:=k ε h;refine ⟨j,e,λ l hpos hlt=>?_⟩
 have i:(l-d)⁻¹•(-f l - -f d) - -f'=-((l-d)⁻¹•(f l-f d)-f'):=by
  rw[show -f l - -f d=-(f l-f d) by abel,smul_neg];abel
 rw[i,norm_neg];exact m l hpos hlt
lemma HND.sub {E:Type*} [NACG E] [NS Q E] {f g:Q->E} {f' e:E} {d:Q} (i:HND f f' d) (h:HND g e d):HND (λ l=>f l-g l) (f'-e) d:=by simpa [sub_eq_add_neg] using i.add h.neg
lemma HND.const_smul {E:Type*} [NACG E] [NS Q E] {f:Q->E} {f':E} {d:Q} (c:Q) (m:HND f f' d):HND (λ l=>c•f l) (c•f') d:=by
 intro ε j;obtain ⟨k,e,o⟩:=m (ε/(|c|+1)) (by positivity)
 refine ⟨k,e,λ l hpos hlt=>?_⟩
 have h:(l-d)⁻¹•(c•f l-c•f d)-c•f'=c•((l-d)⁻¹•(f l-f d)-f'):=by rw[<-sSb,smul_comm,<-sSb]
 rw[h,nSmE];have q:=o l hpos hlt;have i:0 < |c|+1:=by positivity
 have u:|c| * ‖(l-d)⁻¹•(f l-f d)-f'‖<=(|c|+1)*‖(l-d)⁻¹•(f l-f d)-f'‖:=mNr (by linarith) (nNn _)
 have t:(|c|+1)*‖(l-d)⁻¹•(f l-f d)-f'‖< (|c|+1)*(ε/(|c|+1)):=mLpL q i;have r:(|c|+1)*(ε/(|c|+1))=ε:=by field_simp[i.ne']
 linarith
lemma HND.id_smul {E:Type*} [NACG E] [NS Q E] {f:Q->E} {f':E} {d:Q} (hf:HND f f' d):HND (λ l=>l•f l) (f d+d•f') d:=by
 intro ε a1;let M:Q:=|d|+‖f'‖+2;have hM:0< M:=by dsimp only[M];positivity
 obtain ⟨h,i,k⟩:=hf (min 1 (ε/(2*M))) (lMn zero_lt_one (by positivity))
 refine ⟨min h (min 1 (ε/(2*M))),lMn i (lMn zero_lt_one (by positivity)),λ l hpos hlt=>?_⟩
 have q:|l-d| < h:=hlt.trans_le (mnL _ _);have m:|l-d| < 1:=(hlt.trans_le (mnR _ _)).trans_le (mnL _ _);have e:|l-d| < ε/(2*M):=(hlt.trans_le (mnR _ _)).trans_le (mnR _ _);have hq:=k l hpos q;have j:‖(l-d)⁻¹•(f l-f d)-f'‖< ε/(2*M):=hq.trans_le (mnR _ _);have r:‖(l-d)⁻¹•(f l-f d)-f'‖< 1:=hq.trans_le (mnL _ _)
 have o:‖f l-f d‖<=(‖f'‖+1)*|l-d|:=by
  have u:‖(l-d)⁻¹•(f l-f d)‖<=‖f'‖+1:=by
   have:=nAl ((l-d)⁻¹•(f l-f d)-f') f';simp only[sub_add_cancel] at this;linarith
  rw[nSmE,abs_inv,inv_mul_le_iff₀ hpos] at u;linarith
 have z:(l-d)⁻¹•(l•f l-d•f d)-(f d+d•f')=(f l-f d)+d•((l-d)⁻¹•(f l-f d)-f'):=by
  have w:l-d≠0:=sub_ne_zero.mpr (abs_pos.mp hpos |> sub_ne_zero.mp);have v:l•f l-d•f d=(l-d)•f l+d•(f l-f d):=by rw[sub_smul,sSb];abel
  rw[v,sAd,sSm,inv_mul_cancel₀ w,oSm,smul_comm,sSb d];abel
 rw[z];have t:M*(ε/(2*M))=ε/2:=by field_simp[hM.ne']
 have hA:‖f l-f d‖< ε/2:=by
  have h1:(‖f'‖+1)*|l-d|<=M*|l-d|:=mNr (by dsimp only[M];linarith [aNn d]) (aNn _)
  have h2:M*|l-d| < M*(ε/(2*M)):=mLpL e hM;linarith
 have hB:‖d•((l-d)⁻¹•(f l-f d)-f')‖< ε/2:=by
  rw[nSmE];have h1:|d| * ‖(l-d)⁻¹•(f l-f d)-f'‖<=M*‖(l-d)⁻¹•(f l-f d)-f'‖:=mNr (by dsimp only[M];linarith [nNn f']) (nNn _)
  have h2:M*‖(l-d)⁻¹•(f l-f d)-f'‖< M*(ε/(2*M)):=mLpL j hM;linarith
 exact (nAl _ _).trans_lt (by linarith)
lemma HND.prodMk {E F:Type*} [NACG E] [NS Q E] [NACG F] [NS Q F] {f:Q->E} {f':E} {g:Q->F} {q:F} {d:Q} (t:HND f f' d) (r:HND g q d):HND (λ l=>(f l,g l)) (f',q) d:=by
 intro ε o;obtain ⟨j,h,m⟩:=t ε o;obtain ⟨i,e,k⟩:=r ε o;refine ⟨min j i,lMn h e,λ l hpos hlt=>?_⟩
 exact max_lt (m l hpos (hlt.trans_le (mnL _ _))) (k l hpos (hlt.trans_le (mnR _ _)))
lemma HND.fst {E F:Type*} [NACG E] [NS Q E] [NACG F] [NS Q F] {f:Q->E × F} {f':E × F} {d:Q} (i:HND f f' d):HND (λ l=>(f l).1) f'.1 d:=λ ε hε=>by
 obtain ⟨h,e,j⟩:=i ε hε;exact ⟨h,e,λ l hpos hlt=>(lMl _ _).trans_lt (j l hpos hlt)⟩
lemma HND.snd {E F:Type*} [NACG E] [NS Q E] [NACG F] [NS Q F] {f:Q->E × F} {f':E × F} {d:Q} (i:HND f f' d):HND (λ l=>(f l).2) f'.2 d:=λ ε hε=>by
 obtain ⟨h,e,j⟩:=i ε hε;exact ⟨h,e,λ l hpos hlt=>(lMr _ _).trans_lt (j l hpos hlt)⟩
lemma HND.cL {E F:Type*} [NACG E] [NS Q E] [NACG F] [NS Q F] (T:E->F) (j:∀ x y,T (x+y)=T x+T y) (e:∀ c:Q,∀ x,T (c•x)=c•T x) {C:Q} (hC:0<=C) (hbd:∀ x,‖T x‖<=C*‖x‖) {f:Q->E} {f':E} {d:Q} (t:HND f f' d):HND (λ l=>T (f l)) (T f') d:=by
 have h:∀ x y,T (x-y)=T x-T y:=λ x y=>by
  have i:T (-y)=-T y:=by simpa using e (-1) y
  rw[sub_eq_add_neg,j,i,<-sub_eq_add_neg]
 intro ε q;obtain ⟨r,m,u⟩:=t (ε/(C+1)) (by positivity)
 refine ⟨r,m,λ l hpos hlt=>?_⟩
 have o:(l-d)⁻¹•(T (f l)-T (f d))-T f'=T ((l-d)⁻¹•(f l-f d)-f'):=by rw[h,e,h]
 rw[o];have h1:=hbd ((l-d)⁻¹•(f l-f d)-f');have v:=u l hpos hlt;have k:0< C+1:=by positivity
 have h3:C*‖(l-d)⁻¹•(f l-f d)-f'‖<=(C+1)*‖(l-d)⁻¹•(f l-f d)-f'‖:=mNr (by linarith) (nNn _)
 have z:(C+1)*‖(l-d)⁻¹•(f l-f d)-f'‖< (C+1)*(ε/(C+1)):=mLpL v k;have w:(C+1)*(ε/(C+1))=ε:=by field_simp[k.ne']
 linarith
lemma HND.cN {E:Type*} [NACG E] [NS Q E] {f g:Q->E} {f':E} {d:Q} (q:HND f f' d) (m:∃ ρ₀> 0,∀ l,|l-d| < ρ₀->g l=f l):HND g f' d:=by
 obtain ⟨ρ₀,e,h⟩:=m;have k:g d=f d:=h d (by simp[e])
 intro ε j;obtain ⟨o,i,r⟩:=q ε j;refine ⟨min o ρ₀,lMn i e,λ l hpos hlt=>?_⟩
 rw[h l (hlt.trans_le (mnR _ _)),k];exact r l hpos (hlt.trans_le (mnL _ _))
lemma HND.congr_deriv {E:Type*} [NACG E] [NS Q E] {f:Q->E} {i e:E} {d:Q} (j:HND f i d) (h:i=e):HND f e d:=h ▸ j
lemma HND.cM {E:Type*} [NACG E] [NS Q E] {f:Q->E} {f':E} {c e:Q} (j:c≠0) (o:HND f f' (c*e)):HND (λ l=>f (c*l)) (c•f') e:=by
 intro ε m;have d:0 < |c|:=abs_pos.mpr j;obtain ⟨i,k,q⟩:=o (ε/|c|) (by positivity)
 refine ⟨i/|c|,by positivity,λ l hpos hlt=>?_⟩
 have u:0 < |c*l-c*e|:=by rw[<-mul_sub,aM];exact mPs d hpos
 have t:|c*l-c*e| < i:=by
  rw[<-mul_sub,aM];have:=mLpL hlt d;rwa [mul_div_cancel₀ _ d.ne'] at this
 have h:(l-e)⁻¹•(f (c*l)-f (c*e))-c•f'=c•((c*l-c*e)⁻¹•(f (c*l)-f (c*e))-f'):=by symm;rw[sSb,sSm,<-mul_sub,mul_inv,<-mAs,mul_inv_cancel₀ j,oM]
 rw[h,nSmE];have r:=mLpL (q (c*l) u t) d;rwa [mul_div_cancel₀ _ d.ne'] at r
lemma HND.iL {E:Type*} [NACG E] [NS Q E] {f:Q->E} {f':E} {d:Q} (i:HND f f' d):∃ ρ> 0,∀ l,|l-d| < ρ->‖f l-f d‖<=(‖f'‖+1)*|l-d|:=by
 obtain ⟨ρ,e,j⟩:=i 1 zero_lt_one;refine ⟨ρ,e,λ l hlt=>?_⟩
 by_cases h0:|l-d|=0
 · have:l=d:=sub_eq_zero.mp (abs_eq_zero.mp h0)
   subst this;simp
 · have hpos:0 < |l-d|:=lt_of_le_of_ne (aNn _) (Ne.symm h0)
   have k:=j l hpos hlt
   have h:‖(l-d)⁻¹•(f l-f d)‖<=‖f'‖+1:=by
    have:=nAl ((l-d)⁻¹•(f l-f d)-f') f';simp only[sub_add_cancel] at this;linarith
   rw[nSmE,abs_inv,inv_mul_le_iff₀ hpos] at h;linarith
lemma HND.unique {E:Type*} [NACG E] [NS Q E] {f:Q->E} {j i:E} {d:Q} (z:HND f j d) (w:HND f i d):j=i:=by
 by_contra hne
 have hpos:0< ‖j-i‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hne);obtain ⟨m,h,q⟩:=z (‖j-i‖/2) (by positivity)
 obtain ⟨k,e,o⟩:=w (‖j-i‖/2) (by positivity)
 let l:Q:=d+min m k/2;have r:|l-d|=min m k/2:=by dsimp only[l];rw[add_sub_cancel_left,aOp (hfP (lMn h e))]
 have v:=q l (by rw[r];exact hfP (lMn h e)) (by rw[r];linarith [mnL m k,lMn h e])
 have u:=o l (by rw[r];exact hfP (lMn h e)) (by rw[r];linarith [mnR m k,lMn h e])
 have t:‖j-i‖<=‖(l-d)⁻¹•(f l-f d)-j‖+‖(l-d)⁻¹•(f l-f d)-i‖:=by
  have:j-i=((l-d)⁻¹•(f l-f d)-i)-((l-d)⁻¹•(f l-f d)-j):=by abel
  rw[this];exact (nSl _ _).trans (by linarith)
 linarith
lemma HND.tR {f:Q->Q} {f' d:Q} (h:HND f f' d):HasDerivAt f f' d:=by
 rw[hdTs,mTn];intro ε i;obtain ⟨j,e,k⟩:=h ε i;rw[evN,mEn];refine ⟨j,e,λ t ht hne=>?_⟩
 rw[rDe] at ht;rw[dEn,slM];exact k t (abs_pos.mpr (sub_ne_zero.mpr hne)) ht
lemma HND.tH {f:Q->H} {f':H} {d:Q} (h:HND f f' d):HasDerivAt f f' d:=by
 rw[hdTs,mTn];intro ε i;obtain ⟨j,e,k⟩:=h ε i;rw[evN,mEn];refine ⟨j,e,λ t ht hne=>?_⟩
 rw[rDe] at ht;rw[dEn,slM];exact k t (abs_pos.mpr (sub_ne_zero.mpr hne)) ht
lemma y9 {E:Type*} [NACG E] [NS Q E] {f:Q->E} {f':E} {d:Q} (h:HasDerivAt f f' d):HND f f' d:=by
 intro ε i;have k:=mTn.mp (hdTs.mp h) ε i;rw[evN,mEn] at k;obtain ⟨l,e,m⟩:=k;refine ⟨l,e,λ t hpos hlt=>?_⟩
 have j:t≠d:=sub_ne_zero.mp (abs_pos.mp hpos);simpa [dEn,slM] using m (by rwa [rDe]) j
lemma y38 (c:Q) (u:CQ) (d:H):mC0 (c•u) d=c•mC0 u d:=by
 apply lpEx;have h:(c•mC0 u d:H)=(c:Z)•mC0 u d:=(algebraMap_smul Z c _).symm;rw[h]
 filter_upwards [yb (c•u) d,lpSm (c:Z) (mC0 u d),yb u d,aRm mIc] with q k j i e
 rw[k,j,Pi.smul_apply,i,dPs (iCoc e),dPs (iCoc e)];simp only[ContinuousMap.smul_apply,sEm,cRm];ring
lemma z96 (c:Q) (u:CQ) (d:H):mC0 u (c•d)=c•mC0 u d:=by
 apply lpEx;have h:(c•d:H)=(c:Z)•d:=(algebraMap_smul Z c d).symm;have e:(c•mC0 u d:H)=(c:Z)•mC0 u d:=(algebraMap_smul Z c _).symm;rw[h,e]
 filter_upwards [yb u ((c:Z)•d),lpSm (c:Z) d,lpSm (c:Z) (mC0 u d),yb u d,aRm mIc] with q m l k j i
 rw[m,l,k,Pi.smul_apply,Pi.smul_apply,j,dPs (iCoc i),dPs (iCoc i),sEm,sEm];ring
lemma j67 (c:Q) (d e:H):mB (c•d) e=c•mB d e:=by
 apply lpEx;have i:(c•d:H)=(c:Z)•d:=(algebraMap_smul Z c d).symm;have h:(c•mB d e:H)=(c:Z)•mB d e:=(algebraMap_smul Z c _).symm;rw[i,h]
 filter_upwards [jv ((c:Z)•d) e,lpSm (c:Z) d,lpSm (c:Z) (mB d e),jv d e] with q m l k j
 rw[m,l,k,Pi.smul_apply,Pi.smul_apply,j,sEm,sEm];ring
lemma j58 (c:Q) (e d:H):mB e (c•d)=c•mB e d:=by
 apply lpEx;have i:(c•d:H)=(c:Z)•d:=(algebraMap_smul Z c d).symm;have h:(c•mB e d:H)=(c:Z)•mB e d:=(algebraMap_smul Z c _).symm;rw[i,h];have j:B ((c:Z)•d)=(c:Z)•B d:=mSm B (c:Z) d
 filter_upwards [jv e ((c:Z)•d),lpSm (c:Z) (B d),lpSm (c:Z) (mB e d),jv e d] with q o m l k
 rw[o,j,m,l,Pi.smul_apply,Pi.smul_apply,k,sEm,sEm];ring
lemma wh {δ:Q} (x y:St δ):dist x y=‖x-y‖:=by
 rw[pDe];exact congrArg₂ max (dEn x.1 y.1) (dEn x.2 y.2)
lemma k0 {δ:Q} (x y:St δ):‖x+y‖<=‖x‖+‖y‖:=max_le ((nAl x.1 y.1).trans (aLa (lMl _ _) (lMl _ _))) ((nAl x.2 y.2).trans (aLa (lMr _ _) (lMr _ _)))
lemma z92 {δ:Q} {z x y:St δ} (h:z=x+y):‖z‖<=‖x‖+‖y‖:=h ▸ k0 x y
lemma z66 {δ:Q} (A:St δ->St δ) (h:∀ u v,A (u+v)=A u+A v) (d:∀ c:Q,∀ u,A (c•u)=c•A u) (k:∀ v,‖A v‖<=(1/2)*‖v‖) (b:St δ):∃ y:St δ,A y+b=y:=by
 have e:∀ u v,A u-A v=A (u-v):=λ u v=>by
  have l:A (-v)=-A v:=by simpa using d (-1) v
  rw[sub_eq_add_neg u v,h,l,<-sub_eq_add_neg]
 let f:St δ->St δ:=λ v=>A v+b
 have i:∀ u v,‖f u-f v‖<=(1/2)*‖u-v‖:=λ u v=>by
  dsimp only[f];rw[add_sub_add_right_eq_sub,e];exact k (u-v)
 have j:∀ n:ℕ,dist (f^[n] 0) (f^[n+1] 0)<=‖b‖*(1/2)^n:=by
  intro n;induction n with
  | zero =>
   simp only[Function.iterate_zero,id_eq,zA,Function.iterate_one,pow_zero,mO];have o:A 0=0:=by simpa using d 0 0
   rw[wh];have z:(0:St δ)-f 0=-(A 0+b):=by dsimp only[f];abel
   rw[z,o,zA];change max ‖-b.1‖ ‖-b.2‖<=max ‖b.1‖ ‖b.2‖;rw[show ‖-b.1‖=‖b.1‖ from norm_neg b.1,show ‖-b.2‖=‖b.2‖ from norm_neg b.2]
  | succ n ih =>
   rw[Function.iterate_succ_apply',Function.iterate_succ_apply',wh];rw[wh] at ih
   calc ‖f (f^[n] 0)-f (f^[n+1] 0)‖<=(1/2)*‖f^[n] 0-f^[n+1] 0‖:=i _ _
        _<=(1/2)*(‖b‖*(1/2)^n):=mNl ih (by norm_num)
        _ = ‖b‖*(1/2)^(n+1):=by rw[pow_succ];ring
 obtain ⟨y,q⟩:=cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1/2) ‖b‖ (by norm_num) j)
 have m:f y=y:=by
  have w:Tendsto (λ n=>f (f^[n] 0)) atTop (𝓝 (f y)):=mTn.mpr λ ε hε=>by
    filter_upwards [mTn.mp q ε hε] with n r
    rw[wh] at r ⊢;exact (i (f^[n] 0) y).trans_lt (by linarith)
  have t:Tendsto (λ n=>f (f^[n] 0)) atTop (𝓝 y):=by simpa [Function.comp_def,Function.iterate_succ_apply'] using q.comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique w t
 exact ⟨y,m⟩
def sAf {δ:Q} (A:St δ->St δ) (e:∀ u v,A (u+v)=A u+A v) (d:∀ c:Q,∀ u,A (c•u)=c•A u) (h:∀ v,‖A v‖<=(1/2)*‖v‖) (b:St δ):St δ:=Classical.choose (z66 A e d h b)
lemma y57 {δ:Q} (A:St δ->St δ) (e:∀ u v,A (u+v)=A u+A v) (d:∀ c:Q,∀ u,A (c•u)=c•A u) (h:∀ v,‖A v‖<=(1/2)*‖v‖) (b:St δ):A (sAf A e d h b)+b=sAf A e d h b:=Classical.choose_spec (z66 A e d h b)
lemma q6 {δ:Q} {F:Q->St δ->St δ} {x:Q->St δ} {A:St δ->St δ} (h:∀ u v,A (u+v)=A u+A v) (e:∀ c:Q,∀ u,A (c•u)=c•A u) (i:∀ v,‖A v‖<=(1/2)*‖v‖) {b:St δ} {d:Q} (a8:∃ ρ₀> 0,∀ l,|l-d| < ρ₀->F l (x l)=x l) (hb:HND (λ l=>F l (x d)) b d) (a4:∀ ε> 0,∃ ρ> 0,∀ l,0 < |l-d|->|l-d| < ρ->‖(l-d)⁻¹•(F l (x l)-F l (x d)-A (x l-x d))‖< ε):HND x (sAf A h e i b) d:=by
 have t:∀ u v,A (u-v)=A u-A v:=λ u v=>by
  have a5:A (-v)=-A v:=by simpa using e (-1) v
  rw[sub_eq_add_neg,h,a5,<-sub_eq_add_neg]
 set y:=sAf A h e i b
 have hy:A y+b=y:=y57 A h e i b;obtain ⟨ρ₀,j,k⟩:=a8;have a6:F d (x d)=x d:=k d (by simp[j])
 intro ε b2;obtain ⟨z,o,a1⟩:=a4 (ε/4) (by positivity)
 obtain ⟨w,m,a0⟩:=hb (ε/4) (by positivity)
 refine ⟨min ρ₀ (min z w),lMn j (lMn o m),λ l hpos hlt=>?_⟩
 have a9:F l (x l)=x l:=k l (hlt.trans_le (mnL _ _));have h1:=a1 l hpos ((hlt.trans_le (mnR _ _)).trans_le (mnL _ _));have h2:=a0 l hpos ((hlt.trans_le (mnR _ _)).trans_le (mnR _ _))
 set q:St δ:=(l-d)⁻¹•(x l-x d)
 have r:q-y=A (q-y)+((l-d)⁻¹•(F l (x l)-F l (x d)-A (x l-x d)))+((l-d)⁻¹•(F l (x d)-F d (x d))-b):=by
  have b1:A q=(l-d)⁻¹•A (x l-x d):=e _ _;have b0:x l-x d=(F l (x l)-F l (x d))+(F l (x d)-F d (x d)):=by rw[a9,a6];abel
  have a2:q=(l-d)⁻¹•(F l (x l)-F l (x d))+(l-d)⁻¹•(F l (x d)-F d (x d)):=by dsimp only[q];rw[b0,sAd]
  rw[t,b1,sSb]
  calc q-y=q-(A y+b):=by rw[hy]
       _ = ((l-d)⁻¹•(F l (x l)-F l (x d))+(l-d)⁻¹•(F l (x d)-F d (x d)))-(A y+b):=by rw[a2]
       _ = ((l-d)⁻¹•A (x l-x d)-A y)+((l-d)⁻¹•(F l (x l)-F l (x d))-(l-d)⁻¹•A (x l-x d))+((l-d)⁻¹•(F l (x d)-F d (x d))-b):=by abel
 have a3:‖q-y‖<=‖A (q-y)‖+‖(l-d)⁻¹•(F l (x l)-F l (x d)-A (x l-x d))‖+‖(l-d)⁻¹•(F l (x d)-F d (x d))-b‖:=by
  calc ‖q-y‖=‖A (q-y)+((l-d)⁻¹•(F l (x l)-F l (x d)-A (x l-x d))) +
          ((l-d)⁻¹•(F l (x d)-F d (x d))-b)‖:=cAg norm r
       _<=‖A (q-y)+((l-d)⁻¹•(F l (x l)-F l (x d)-A (x l-x d)))‖+‖(l-d)⁻¹•(F l (x d)-F d (x d))-b‖:=k0 _ _
       _<=‖A (q-y)‖+‖(l-d)⁻¹•(F l (x l)-F l (x d)-A (x l-x d))‖+‖(l-d)⁻¹•(F l (x d)-F d (x d))-b‖:=aLa (k0 _ _) lRf
 have a7:=i (q-y);linarith
def scCv {δ:Q} (_hδ:0< δ) (k:ℕ) (d:H) (o:k=0\/d=0) (T:Q->H) (i:ContinuousOn T (Ioi 0)) (h:Tendsto (λ τ:Q=>(τ^k)•T τ) (𝓝[>] 0) (𝓝 d)) (l:Q):C(Icc (0:Q) δ,H) :=
 let e:Q:=max l (1/4);have w:0< e:=lLl (by norm_num) (lMr _ _)
 ⟨λ t=>if t.1=0 then d else (t.1^k)•T (e*t.1),by
  have u:ContinuousOn (λ t:Q=>if t=0 then d else (t^k)•T (e*t)) (Icc 0 δ):=by
   intro t ht;rcases eq_or_lt_of_le ht.1 with rfl | htp
   · rw[ContinuousWithinAt,if_pos rfl]
     have h1:Tendsto (λ s:Q=>e*s) (𝓝[Ioc (0:Q) δ] 0) (𝓝[>] 0):=by
      refine tNw _ ?_ ?_
      · have h0:ContinuousAt (λ s:Q=>e*s) 0:=cAc.mul cAt
        exact (by simpa using h0.tendsto:Tendsto (λ s:Q=>e*s) (𝓝 0) (𝓝 0)).mono_left nWl
      · filter_upwards [smN] with s hs;exact mPs w hs.1
     have h2:Tendsto (λ s:Q=>(e⁻¹^k)•((e*s)^k•T (e*s))) (𝓝[Ioc (0:Q) δ] 0) (𝓝 ((e⁻¹^k)•d)):=(h.comp h1).const_smul (e⁻¹^k)
     have q:(e⁻¹^k)•d=d:=by rcases o with rfl | rfl <;> simp
     rw[q] at h2;rw[mTn] at h2 ⊢;intro ε z;have j:=h2 ε z;rw[evN,mEn] at j;obtain ⟨η,a0,m⟩:=j;rw[evN,mEn];refine ⟨η,a0,λ s hs hsI=>?_⟩
     rcases eq_or_lt_of_le hsI.1 with rfl | hsp
     · simpa using z
     · rw[if_neg hsp.ne']
       have r:(e⁻¹^k)•((e*s)^k•T (e*s))=(s^k)•T (e*s):=by rw[sSm,mP,<-mAs,<-mP,inv_mul_cancel₀ w.ne',one_pow,oM]
       rw[<-r];exact m hs ⟨hsp,hsI.2⟩
   · have a1:(λ s:Q=>if s=0 then d else (s^k)•T (e*s)) =ᶠ[𝓝 t]
       λ s=>(s^k)•T (e*s):=by
      filter_upwards [Ioi_mem_nhds htp] with s hs;rw[if_neg hs.ne']
     have v:ContinuousAt (λ s:Q=>T (e*s)) t:=(i.continuousAt (Ioi_mem_nhds (mPs w htp))).comp (cAc.mul cAt)
     exact (((cAt.pow k).smul v).congr a1.symm).continuousWithinAt
  exact u.comp_continuous cSv (λ t=>t.2)⟩
lemma q0 {δ:Q} (b2:0< δ) (k:ℕ) (z:H) (a2:k=0\/z=0) (T T':Q->H) (o:∀ τ> 0,HasDerivAt T (T' τ) τ) (r:ContinuousOn T' (Ioi 0)) (w:Tendsto (λ τ:Q=>(τ^k)•T τ) (𝓝[>] 0) (𝓝 z)) (q:Tendsto (λ τ:Q=>(τ^(k+1))•T' τ) (𝓝[>] 0) (𝓝 0)) {d:Q} (h:d∈Ioo (1/2:Q) 2) :
  let m:ContinuousOn T (Ioi 0):=λ τ hτ=>(o τ hτ).continuousAt.continuousWithinAt
  HND (scCv b2 k z a2 T m w)
   (scCv b2 (k+1) 0 (Or.inr rfl) T' r q d) d:=by
 intro m ε e5;have a3:=mTn.mp q (ε/(2:Q)^(k+3)) (by positivity)
 rw[evN,mEn] at a3;obtain ⟨a8,d4,a5⟩:=a3;let η:Q:=a8/3;have d6:0< η:=by positivity
 have b6:∀ {τ:Q},0< τ->τ<=2*η->‖(τ^(k+1))•T' τ‖< ε/(2:Q)^(k+3):=by
  intro τ hτ b4;have c2:dist τ 0< a8:=by rw[rDe,sZ,aOp hτ];dsimp only[η] at b4;linarith
  simpa [dist_zero_right] using a5 c2 hτ
 have b8:=iCp.uniformContinuousOn_of_continuous (r.mono λ x (hx:x∈Icc (η/2) (2*δ))=>lLl (hfP d6) hx.1)
 let b0:Q:=ε/(2*(δ^(k+1)+1));obtain ⟨γ,e6,b5⟩:=mUc.mp b8 b0 (by positivity)
 let ρ:Q:=min (min (d-1/2) (2-d)) (γ/(δ+1));refine ⟨ρ,lMn (lMn (sbP.mpr h.1) (sbP.mpr h.2)) (by positivity),λ l hpos hlt=>?_⟩
 have d9:l≠d:=sub_ne_zero.mp (abs_pos.mp hpos)
 have i:l∈Ioo (1/2:Q) 2:=by
  have h1:=abs_lt.mp (hlt.trans_le (mnL _ _));exact ⟨by linarith [mnL (d-1/2) (2-d)],by linarith [mnR (d-1/2) (2-d)]⟩
 have e0:max l (1/4)=l:=mxL (by linarith [i.1])
 have c8:max d (1/4)=d:=mxL (by linarith [h.1])
 have c0:‖(l-d)⁻¹•(scCv b2 k z a2 T m w l-scCv b2 k z a2 T m w d)-scCv b2 (k+1) 0 (Or.inr rfl) T' r q d‖<=ε/2:=by
  rw[cmNl _ (by positivity)]
  intro ⟨t,ht⟩;change ‖(l-d)⁻¹•((if t=0 then z else (t^k)•T (max l (1/4)*t))-(if t=0 then z else (t^k)•T (max d (1/4)*t)))-(if t=0 then 0 else (t^(k+1))•T' (max d (1/4)*t))‖<=ε/2;rcases eq_or_lt_of_le ht.1 with rfl | htp
  · simp;positivity
  · rw[if_neg htp.ne',if_neg htp.ne',if_neg htp.ne',e0,c8]
    rcases le_or_gt t η with ht_le | ht_gt
    · have a6:∀ u∈Icc (min l d) (max l d),HasDerivAt (λ x=>(t^k)•T (x*t)) ((t^(k+1))•T' (u*t)) u:=by
       intro u hu;have e:0< u:=lLl (lMn (by linarith [i.1]) (by linarith [h.1])) hu.1
       have h1:=((o (u*t) (mPs e htp)).scomp u ((hdI u).mul_const t)).const_smul (t^k);refine h1.congr_deriv ?_;rw[oM,sSm,pow_succ]
      have a9:∀ u∈Icc (min l d) (max l d),‖(t^(k+1))•T' (u*t)‖<=ε/4:=by
       intro u hu;have j:u∈Ioo (1/2:Q) 2:=⟨lLl (lMn i.1 h.1) hu.1,lLt hu.2 (max_lt i.2 h.2)⟩;have e:0< u:=by linarith [j.1]
       have c7:(t^(k+1))•T' (u*t)=(u⁻¹^(k+1))•((u*t)^(k+1)•T' (u*t)):=by rw[sSm,mP,<-mAs,<-mP,inv_mul_cancel₀ e.ne',one_pow,oM]
       rw[c7,nSmE,aOp (pow_pos (inv_pos.mpr e) _)];have c9:u⁻¹^(k+1)<=(2:Q)^(k+1):=pL0 (inv_nonneg.mpr e.le) (by rw[inv_le_comm₀ e (by norm_num)];linarith [j.1]) _
       have d8:=b6 (mPs e htp) (by nlinarith [j.2])
       have e3:=mLm c9 d8.le (nNn _) (by positivity)
       have e2:(2:Q)^(k+1)*(ε/(2:Q)^(k+3))=ε/4:=by
        rw[show (2:Q)^(k+3)=(2:Q)^(k+1)*4 by
         rw[show k+3=(k+1)+2 by omega,pow_add];norm_num]
        field_simp
       linarith
      have b1:=cMvt (f:=λ x=>(t^k)•T (x*t)) (f':=λ u=>(t^(k+1))•T' (u*t)) (s:=Icc (min l d) (max l d)) (λ u hu=>(a6 u hu).hasDerivWithinAt) a9 (cvI _ _) ⟨mnR _ _,lMr _ _⟩ ⟨mnL _ _,lMl _ _⟩
      have d5:‖(l-d)⁻¹•((t^k)•T (l*t)-(t^k)•T (d*t))‖<=ε/4:=by
       rw[nSmE,abs_inv,inv_mul_le_iff₀ hpos];rw[rNa] at b1;nlinarith
      have e7:‖(t^(k+1))•T' (d*t)‖<=ε/4:=a9 d ⟨mnR _ _,lMr _ _⟩;exact (nSl _ _).trans (by linarith)
    · let v:H:=(t^(k+1))•T' (d*t)
      have b9:∀ u∈Icc (min l d) (max l d),HasDerivAt (λ x=>(t^k)•T (x*t)-x•v) ((t^(k+1))•(T' (u*t)-T' (d*t))) u:=by
       intro u hu;have e:0< u:=lLl (lMn (by linarith [i.1]) (by linarith [h.1])) hu.1
       have h1:=((o (u*t) (mPs e htp)).scomp u ((hdI u).mul_const t)).const_smul (t^k);have h2:=(hdI u).smul_const v;refine (h1.sub h2).congr_deriv ?_;dsimp only[v];rw[oM,oSm,sSm,pow_succ,sSb]
      have b3:∀ u∈Icc (min l d) (max l d),‖(t^(k+1))•(T' (u*t)-T' (d*t))‖<=ε/2:=by
       intro u hu;have j:u∈Ioo (1/2:Q) 2:=⟨lLl (lMn i.1 h.1) hu.1,lLt hu.2 (max_lt i.2 h.2)⟩;have c6:u*t∈Icc (η/2) (2*δ):=⟨by nlinarith [j.1,ht_gt],by nlinarith [j.2,ht.2,htp]⟩
       have c1:d*t∈Icc (η/2) (2*δ):=⟨by nlinarith [h.1,ht_gt],by nlinarith [h.2,ht.2,htp]⟩
       have d0:dist (u*t) (d*t)< γ:=by
        rw[rDe,<-sub_mul,aM,aOp htp]
        have c3:|u-d|<=|l-d|:=by
         rcases le_total l d with hle | hle
         · rw[min_eq_left hle,mxR hle] at hu
           rw[abs_of_nonpos (by linarith [hu.2]),abs_of_nonpos (by linarith)];linarith [hu.1]
         · rw[min_eq_right hle,mxL hle] at hu
           rw[aOn (by linarith [hu.1]),aOn (by linarith)];linarith [hu.2]
        have h1:|u-d| * t<=|l-d| * (δ+1):=mLm c3 (by linarith [ht.2]) htp.le (aNn _)
        have h2:|l-d| * (δ+1)< (γ/(δ+1))*(δ+1):=mLpR (hlt.trans_le (mnR _ _)) (by positivity)
        have h3:(γ/(δ+1))*(δ+1)=γ:=by field_simp
        linarith
       have a4:=b5 (u*t) c6 (d*t) c1 d0;rw[dEn] at a4;rw[nSmE,aOp (pow_pos htp _)]
       have d7:t^(k+1)<=δ^(k+1)+1:=by
        have:=pL0 htp.le ht.2 (k+1);linarith
       have hm:=mLm d7 a4.le (nNn _) (by positivity)
       have e1:(δ^(k+1)+1)*b0=ε/2:=by
        dsimp only[b0];have hp:(δ^(k+1)+1:Q)≠0:=by positivity
        field_simp[hp]
       linarith
      have b1:=cMvt (f:=λ x=>(t^k)•T (x*t)-x•v) (f':=λ u=>(t^(k+1))•(T' (u*t)-T' (d*t))) (s:=Icc (min l d) (max l d)) (λ u hu=>(b9 u hu).hasDerivWithinAt) b3 (cvI _ _) ⟨mnR _ _,lMr _ _⟩ ⟨mnL _ _,lMl _ _⟩
      have b7:(l-d)⁻¹•((t^k)•T (l*t)-(t^k)•T (d*t))-v=(l-d)⁻¹•(((t^k)•T (l*t)-l•v)-((t^k)•T (d*t)-d•v)):=by
       have a7:l-d≠0:=sub_ne_zero.mpr d9;have h1:((t^k)•T (l*t)-l•v)-((t^k)•T (d*t)-d•v)=((t^k)•T (l*t)-(t^k)•T (d*t))-(l-d)•v:=by rw[sub_smul];abel
       rw[h1,sSb (l-d)⁻¹ ((t^k)•T (l*t)-(t^k)•T (d*t)),sSm,inv_mul_cancel₀ a7,oSm]
      change ‖(l-d)⁻¹•((t^k)•T (l*t)-(t^k)•T (d*t))-v‖<=ε/2;rw[b7,nSmE,abs_inv,inv_mul_le_iff₀ hpos];rw[rNa] at b1;nlinarith
 exact c0.trans_lt (by linarith)
lemma hDs {T:Q->H →L[Z] H} {d:H →L[Z] H} {τ:Q} (e:HasDerivAt T d τ) (f:H):HasDerivAt (λ x=>T x f) (d f) τ:=by
 have h:=y9 e;refine (HND.cL (λ A:H →L[Z] H=>A f) (λ _ _=>rfl) (λ _ _=>rfl) (nNn f) (λ A=>by simpa [mul_comm] using A.le_opNorm f) h).tH
def hCv' {δ:Q} (d:0< δ) (f:H) (l:Q):C(Icc (0:Q) δ,H):=scCv d 1 0 (Or.inr rfl) (λ τ=>-gen S τ f) (λ τ hτ=>((hDs (j8 hτ) f).neg.continuousAt).continuousWithinAt) (by simpa [pow_one,smul_neg,neg_zero] using (kt f).neg) l
def k25 {δ:Q} (d:0< δ) (f:H) (l:Q):C(Icc (0:Q) δ,H):=scCv d 2 0 (Or.inr rfl) (λ τ=>gen2 τ f) (λ _ hτ=>(hDs (kh hτ) f).continuousAt.continuousWithinAt) (vs f) l
lemma yk {δ:Q} (e:0< δ) (f:H) {d:Q} (h:d∈Ioo (1/2:Q) 2):HND (hCv e f) (hCv' e f d) d:=by
 have i:hCv e f=scCv e 0 (P f) (Or.inl rfl) (λ τ=>heat S τ f) (λ τ hτ=>(hDs (zs hτ) f).continuousAt.continuousWithinAt) (by simpa [pow_zero,oSm] using ww f):=by
  funext l;apply cmEx;intro ⟨t,ht⟩;change (if t=0 then P f else heat S (max l (1/4)*t) f)=if t=0 then P f else (t^0)•heat S (max l (1/4)*t) f;simp
 rw[i];exact q0 e 0 (P f) (Or.inl rfl) (λ τ=>heat S τ f) (λ τ=>-gen S τ f) (λ τ hτ=>hDs (zs hτ) f) (λ τ hτ=>((hDs (j8 hτ) f).neg.continuousAt).continuousWithinAt) (by simpa [pow_zero,oSm] using ww f) (by simpa [pow_one,smul_neg,neg_zero] using (kt f).neg) h
lemma jh {δ:Q} (h:0< δ) (f:H) {d:Q} (e:d∈Ioo (1/2:Q) 2):HND (hCv' h f) (k25 h f d) d:=q0 h 1 0 (Or.inr rfl) (λ τ=>-gen S τ f) (λ τ=>gen2 τ f) (λ _ hτ=>((y9 (hDs (j8 hτ) f)).neg.tH).congr_deriv (neg_neg _)) (λ _ hτ=>(hDs (kh hτ) f).continuousAt.continuousWithinAt) (by simpa [pow_one,smul_neg,neg_zero] using (kt f).neg) (vs f) e
lemma HND.bilin {q o F:Type*} [NACG q] [NS Q q] [NACG o] [NS Q o] [NACG F] [NS Q F] (B:q->o->F) (t:∀ x₁ x₂ y,B (x₁+x₂) y=B x₁ y+B x₂ y) (r:∀ x y₁ y₂,B x (y₁+y₂)=B x y₁+B x y₂) (h:∀ (c:Q) x y,B (c•x) y=c•B x y) (j:∀ (c:Q) x y,B x (c•y)=c•B x y) {C:Q} (hC:0<=C) (hbd:∀ x y,‖B x y‖<=C*‖x‖*‖y‖) {f:Q->q} {f':q} {g:Q->o} {k:o} {d:Q} (hf:HND f f' d) (hg:HND g k d):HND (λ l=>B (f l) (g l)) (B f' (g d)+B (f d) k) d:=by
 have i:∀ x₁ x₂ y,B (x₁-x₂) y=B x₁ y-B x₂ y:=λ x₁ x₂ y=>by
  have hn:B (-x₂) y=-B x₂ y:=by simpa using h (-1) x₂ y
  rw[sub_eq_add_neg,t,hn,<-sub_eq_add_neg]
 have e:∀ x y₁ y₂,B x (y₁-y₂)=B x y₁-B x y₂:=λ x y₁ y₂=>by
  have hn:B x (-y₂)=-B x y₂:=by simpa using j (-1) x y₂
  rw[sub_eq_add_neg,r,hn,<-sub_eq_add_neg]
 obtain ⟨b5,a6,a1⟩:=hg.iL;obtain ⟨b6,a7,a2⟩:=hf.iL;let M:Q:=C*(‖f d‖+‖g d‖+‖f'‖+‖k‖+2)^2+1;have hM:0< M:=by dsimp only[M];positivity
 intro ε e1;obtain ⟨v,a0,a5⟩:=hf (ε/(3*M)) (by positivity)
 obtain ⟨u,z,a4⟩:=hg (ε/(3*M)) (by positivity)
 let ρ:Q:=min (min v u) (min (min b6 b5) (ε/(3*M)));refine ⟨ρ,lMn (lMn a0 z) (lMn (lMn a7 a6) (by positivity)),λ l hpos hlt=>?_⟩
 have b2:|l-d| < v:=(hlt.trans_le (mnL _ _)).trans_le (mnL _ _);have b1:|l-d| < u:=(hlt.trans_le (mnL _ _)).trans_le (mnR _ _);have a9:|l-d| < b6:=((hlt.trans_le (mnR _ _)).trans_le (mnL _ _)).trans_le (mnL _ _);have a8:|l-d| < b5:=((hlt.trans_le (mnR _ _)).trans_le (mnL _ _)).trans_le (mnR _ _);have b0:|l-d| < ε/(3*M):=(hlt.trans_le (mnR _ _)).trans_le (mnR _ _)
 have c7:(l-d)⁻¹•(B (f l) (g l)-B (f d) (g d))-(B f' (g d)+B (f d) k)=B ((l-d)⁻¹•(f l-f d)-f') (g d)+B (f d) ((l-d)⁻¹•(g l-g d)-k)+B ((l-d)⁻¹•(f l-f d)) (g l-g d):=by
  have c2:B (f l) (g l)-B (f d) (g d)=B (f l-f d) (g d)+B (f d) (g l-g d)+B (f l-f d) (g l-g d):=by rw[i,e,i,e,e];abel
  rw[c2,sAd,sAd,<-h,<-j,<-h];simp only[i,e];abel
 rw[c7];have c1:M*(ε/(3*M))=ε/3:=by field_simp[hM.ne']
 have b9:0<=‖f d‖:=nNn (f d);have b7:0<=‖g d‖:=nNn (g d);have c0:0<=‖f'‖:=nNn f';have b8:0<=‖k‖:=nNn k
 set S:Q:=‖f d‖+‖g d‖+‖f'‖+‖k‖+2
 have e2:2<=S:=by dsimp only[S];linarith
 have m:M=C*S^2+1:=by dsimp only[M,S]
 have d0:‖B ((l-d)⁻¹•(f l-f d)-f') (g d)‖< ε/3:=by
  have h1:=hbd ((l-d)⁻¹•(f l-f d)-f') (g d)
  have h2:C*‖(l-d)⁻¹•(f l-f d)-f'‖*‖g d‖<=M*‖(l-d)⁻¹•(f l-f d)-f'‖:=by
   have d3:C*‖g d‖<=M:=by
    have c4:‖g d‖<=S:=by dsimp only[S];linarith
    have w:‖g d‖<=S^2:=by
     calc ‖g d‖=‖g d‖*1:=(mO _).symm
          _<=S*S:=mLm c4 (by linarith) zL1 (by linarith)
          _ = S^2:=(sq S).symm
    have a3:=mNl w hC;rw[m];linarith
   have hm:=mNr d3 (nNn ((l-d)⁻¹•(f l-f d)-f'));linarith
  have h3:M*‖(l-d)⁻¹•(f l-f d)-f'‖< M*(ε/(3*M)):=mLpL (a5 l hpos b2) hM;linarith
 have c9:‖B (f d) ((l-d)⁻¹•(g l-g d)-k)‖< ε/3:=by
  have h1:=hbd (f d) ((l-d)⁻¹•(g l-g d)-k)
  have h2:C*‖f d‖*‖(l-d)⁻¹•(g l-g d)-k‖<=M*‖(l-d)⁻¹•(g l-g d)-k‖:=by
   have d4:C*‖f d‖<=M:=by
    have c6:‖f d‖<=S:=by dsimp only[S];linarith
    have w:‖f d‖<=S^2:=by
     calc ‖f d‖=‖f d‖*1:=(mO _).symm
          _<=S*S:=mLm c6 (by linarith) zL1 (by linarith)
          _ = S^2:=(sq S).symm
    have a3:=mNl w hC;rw[m];linarith
   exact mNr d4 (nNn ((l-d)⁻¹•(g l-g d)-k))
  have h3:M*‖(l-d)⁻¹•(g l-g d)-k‖< M*(ε/(3*M)):=mLpL (a4 l hpos b1) hM;linarith
 have c8:‖B ((l-d)⁻¹•(f l-f d)) (g l-g d)‖< ε/3:=by
  have h1:=hbd ((l-d)⁻¹•(f l-f d)) (g l-g d)
  have c5:‖(l-d)⁻¹•(f l-f d)‖<=‖f'‖+1:=by
   rw[nSmE,abs_inv,inv_mul_le_iff₀ hpos];have:=a2 l a9;linarith
  have c3:‖g l-g d‖<=(‖k‖+1)*|l-d|:=a1 l a8;have h2:C*‖(l-d)⁻¹•(f l-f d)‖*‖g l-g d‖<=C*(‖f'‖+1)*((‖k‖+1)*|l-d|):=mLm (mNl c5 hC) c3 (nNn _) (by positivity)
  have h3:C*(‖f'‖+1)*(‖k‖+1)<=M:=by
   have b4:‖f'‖+1<=S:=by dsimp only[S];linarith
   have b3:‖k‖+1<=S:=by dsimp only[S];linarith
   have w:(‖f'‖+1)*(‖k‖+1)<=S^2:=by
    rw[sq];exact mLm b4 b3 (by positivity) (by linarith)
   have a3:=mNl w hC;rw[m];linarith
  have h4:C*(‖f'‖+1)*((‖k‖+1)*|l-d|)<=M*|l-d|:=by
   have:=mNr h3 (aNn (l-d));linarith
  have h5:M*|l-d| < M*(ε/(3*M)):=mLpL b0 hM;linarith
 exact (nAl _ _).trans_lt (add_lt_add ((nAl _ _).trans_lt (add_lt_add d0 c9)) c8) |>.trans_eq (by ring)
lemma j1 {Y:Type*} [NACG Y] [NS Q Y] [CS Y] {δ C i:Q} (b0:0< δ) (hC:0<=C) (c7:0<=i) {K K':Q->H →L[Q] Y} (v:∀ τ> 0,HasDerivAt K (K' τ) τ) (h:ContinuousOn K (Ioi 0)) (o:∀ τ> 0,‖K τ‖<=C*(1+1/√τ)) (a2:∀ τ> 0,‖τ•K' τ‖<=i*(1+1/√τ)) (r:C(Icc (0:Q) δ,H)) {l d:Q} (hl:l∈Ioo (1/2:Q) 2) (k:d∈Ioo (1/2:Q) 2):‖vSc b0 hC h o r l-vSc b0 hC h o r d‖<=4*i*(δ+2*√δ)*‖r‖*|l-d|:=by
 by_cases heq:l=d
 · subst heq;simp
 have c2:max l (1/4)=l:=mxL (by linarith [hl.1])
 have b5:max d (1/4)=d:=mxL (by linarith [k.1])
 have b1:0< l:=by linarith [hl.1]
 have a0:0< d:=by linarith [k.1]
 have a1:∀ τ> 0,‖K (l*τ)-K (d*τ)‖<=4*i*(1+1/√τ)*|l-d|:=by
  intro τ w
  have a8:∀ u∈Icc (min l d) (max l d),HasDerivAt (λ x=>K (x*τ)) (τ•K' (u*τ)) u:=by
   intro u hu;have e:0< u:=lLl (lMn b1 a0) hu.1;exact ((v (u*τ) (mPs e w)).scomp u ((hdI u).mul_const τ)).congr_deriv (by simp)
  have a9:∀ u∈Icc (min l d) (max l d),‖τ•K' (u*τ)‖<=4*i*(1+1/√τ):=by
   intro u hu;have c0:1/2< u:=lLl (lMn hl.1 k.1) hu.1;have e:0< u:=by linarith
   have h1:=a2 (u*τ) (mPs e w);have b3:τ•K' (u*τ)=u⁻¹•((u*τ)•K' (u*τ)):=by rw[sSm,inv_mul_cancel_left₀ e.ne']
   rw[b3,nSm,rNa,aOp (inv_pos.mpr e)];have b6:u⁻¹<=2:=by rw[inv_le_comm₀ e (by norm_num)];linarith
   have c6:1/√(u*τ)<=2/√τ:=by
    rw[Real.sqrt_mul e.le,<-one_div_mul_one_div]
    have a4:1/√u<=2:=by
     rw[div_le_iff₀ (sP.mpr e)];nlinarith [sqS e.le,sNn u]
    have c3:2/√τ=2*(1/√τ):=by ring
    rw[c3];exact mNr a4 (by positivity)
   calc u⁻¹*‖(u*τ)•K' (u*τ)‖<=2*(i*(1+1/√(u*τ))):=mLm b6 h1 (nNn _) zero_le_two
        _<=2*(i*(1+2/√τ)):=by gcongr
        _<=4*i*(1+1/√τ):=by
         have:2*(i*(1+2/√τ))=2*i+4*i*(1/√τ):=by ring
         have:4*i*(1+1/√τ)=4*i+4*i*(1/√τ):=by ring
         linarith
  have b4:=cMvt (f:=λ x=>K (x*τ)) (f':=λ u=>τ•K' (u*τ)) (s:=Icc (min l d) (max l d)) (λ u hu=>(a8 u hu).hasDerivWithinAt) a9 (cvI _ _) ⟨mnR _ _,lMr _ _⟩ ⟨mnL _ _,lMl _ _⟩
  rwa [rNa] at b4
 rw[cmNl _ (by positivity)]
 intro ⟨t,ht⟩;change ‖(∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) δ then K (max l (1/4)*(t-s)) (r ⟨s,hs⟩) else 0)-(∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) δ then K (max d (1/4)*(t-s)) (r ⟨s,hs⟩) else 0)‖<=_;rw[c2,b5]
 have q:∀ {m:Q},0< m->IntervalIntegrable (λ s=>if hs:s∈Icc (0:Q) δ then K (m*(t-s)) (r ⟨s,hs⟩) else 0) volume 0 t:=by
  intro m hm
  refine vInt b0 (by positivity:0<=C*(1+1/√m)) (h.comp (cCn.mul cId).continuousOn λ τ w=>mPs hm w) (λ τ w=>by
    have h1:=o (m*τ) (mPs hm w);rw[Real.sqrt_mul hm.le,<-one_div_mul_one_div] at h1
    have h2:1+(1/√m)*(1/√τ)<=(1+1/√m)*(1+1/√τ):=by
     nlinarith [show 0<=1/√m by positivity,show 0<=1/√τ by positivity]
    exact h1.trans (by nlinarith [mNl h2 hC])) r ht
 rw[<-iSb (q b1) (q a0)];have c1:=nIl ht.1 (μ:=volume) (f:=λ s=>(if hs:s∈Icc (0:Q) δ then K (l*(t-s)) (r ⟨s,hs⟩) else 0)-(if hs:s∈Icc (0:Q) δ then K (d*(t-s)) (r ⟨s,hs⟩) else 0))
 have b7:IntervalIntegrable (λ s=>(4*i*‖r‖*|l-d|)*(1+1/√(t-s))) volume 0 t:=(iiC.add (y1 ht.1)).const_mul _
 have a5:(∫ s in (0:Q)..t,‖(if hs:s∈Icc (0:Q) δ then K (l*(t-s)) (r ⟨s,hs⟩) else 0)-(if hs:s∈Icc (0:Q) δ then K (d*(t-s)) (r ⟨s,hs⟩) else 0)‖)<=∫ s in (0:Q)..t,(4*i*‖r‖*|l-d|)*(1+1/√(t-s)):=by
  refine iMar ht.1 ((q b1).sub (q a0)).norm b7 ?_;rw[<-mRc iAc]
  filter_upwards [aRm mIo] with s hs
  have j:s∈Icc (0:Q) δ:=⟨hs.1.le,hs.2.le.trans ht.2⟩;rw[dPs j,dPs j,show K (l*(t-s)) (r ⟨s,j⟩)-K (d*(t-s)) (r ⟨s,j⟩)=(K (l*(t-s))-K (d*(t-s))) (r ⟨s,j⟩) from rfl]
  calc ‖(K (l*(t-s))-K (d*(t-s))) (r ⟨s,j⟩)‖
       <=‖K (l*(t-s))-K (d*(t-s))‖*‖r ⟨s,j⟩‖:=(K (l*(t-s))-K (d*(t-s))).le_opNorm _
       _<=(4*i*(1+1/√(t-s))*|l-d|)*‖r‖:=mLm (a1 (t-s) (sbP.mpr hs.2)) (cmNc r ⟨s,j⟩) (nNn _) (by positivity)
       _ = (4*i*‖r‖*|l-d|)*(1+1/√(t-s)):=by ring
 have b2:(∫ s in (0:Q)..t,(4*i*‖r‖*|l-d|)*(1+1/√(t-s)))=(4*i*‖r‖*|l-d|)*(t+2*√t):=by
  rw[iCm,iAd iiC (y1 ht.1),iCt,sEm,sZ,mO]
  have z:(∫ s in (0:Q)..t,1/√(t-s))=2*√t:=by
   have heq:∀ᵐ s ∂volume,s∈uIoc 0 t->1/√(t-s)=(t-s)^(-(1/2:Q)):=by
    rw[<-aeR mSu,uOcl ht.1,<-mRc iAo]
    filter_upwards [aRm mIo] with s hs
    rw[rPn (sbP.mpr hs.2).le,<-sEr,one_div]
   rw[iCa heq,iCsl (λ u=>u^(-(1/2:Q))),sS,sZ,iRp (Or.inl (by norm_num))]
   have a7:-(1/2:Q)+1=1/2:=by norm_num
   rw[a7,Real.zero_rpow (by norm_num),sZ,<-sEr];ring
  rw[z]
 have a6:t+2*√t<=δ+2*√δ:=by linarith [ht.2,sLs ht.2]
 calc ‖_‖<=(4*i*‖r‖*|l-d|)*(t+2*√t):=(c1.trans a5).trans b2.le
      _<=(4*i*‖r‖*|l-d|)*(δ+2*√δ):=mNl a6 (by positivity)
      _ = 4*i*(δ+2*√δ)*‖r‖*|l-d|:=by ring
lemma zm {Y:Type*} [NACG Y] [NS Q Y] [CS Y] {δ C w:Q} (i:0< δ) (hC:0<=C) (a2:0<=w) {K K' K1:Q->H →L[Q] Y} (q:∀ τ> 0,HasDerivAt K (K' τ) τ) (u:ContinuousOn K' (Ioi 0)) (e:ContinuousOn K (Ioi 0)) (h:∀ τ> 0,‖K τ‖<=C*(1+1/√τ)) (a1:∀ τ> 0,K1 τ=τ•K' τ) (k:ContinuousOn K1 (Ioi 0)) (o:∀ τ> 0,‖K1 τ‖<=w*(1+1/√τ)) {r:Q->C(Icc (0:Q) δ,H)} {r':C(Icc (0:Q) δ,H)} {d:Q} (j:d∈Ioo (1/2:Q) 2) (hr:HND r r' d):HND (λ l=>vSc i hC e h (r l) l) (vSc i hC e h r' d+d⁻¹•vSc i a2 k o (r d) d) d:=by
 have m:0< d:=by linarith [j.1]
 have c0:max d (1/4)=d:=mxL (by linarith [j.1])
 have v:∀ τ> 0,‖τ•K' τ‖<=w*(1+1/√τ):=λ τ hτ=>by rw[<-a1 τ hτ];exact o τ hτ
 have z:=y9 (z68 i hC a2 q u h v (r d) j)
 have a0:vMp i (by positivity:0<=4*w) (coI.smul (u.comp (cCn.mul cId).continuousOn λ τ hτ=>mPs m (show 0< τ from hτ))) (λ τ hτ=>by
    change ‖τ•K' (d*τ)‖<=4*w*(1+1/√τ);have h1:=v (d*τ) (mPs m hτ);have d6:τ•K' (d*τ)=d⁻¹•((d*τ)•K' (d*τ)):=by rw[sSm,inv_mul_cancel_left₀ m.ne']
    rw[d6,nSm,rNa,aOp (inv_pos.mpr m)];have c5:d⁻¹<=2:=by rw[inv_le_comm₀ m (by norm_num)];linarith [j.1]
    have e3:1/√(d*τ)<=2/√τ:=by
     rw[Real.sqrt_mul m.le,<-one_div_mul_one_div];have b4:1/√d<=2:=by rw[div_le_iff₀ (sP.mpr m)];nlinarith [sqS m.le,sNn d,j.1]
     have d7:2/√τ=2*(1/√τ):=by ring
     rw[d7];exact mNr b4 (by positivity)
    calc d⁻¹*‖(d*τ)•K' (d*τ)‖<=2*(w*(1+1/√(d*τ))):=mLm c5 h1 (nNn _) zero_le_two
         _<=2*(w*(1+2/√τ)):=by gcongr
         _<=4*w*(1+1/√τ):=by
          have:2*(w*(1+2/√τ))=2*w+4*w*(1/√τ):=by ring
          have:4*w*(1+1/√τ)=4*w+4*w*(1/√τ):=by ring
          linarith) (r d) =
   d⁻¹•vSc i a2 k o (r d) d:=by
  apply cmEx;intro ⟨t,ht⟩;change (∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) δ then ((t-s)•K' (d*(t-s))) (r d ⟨s,hs⟩) else 0)=d⁻¹•∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) δ then K1 (max d (1/4)*(t-s)) (r d ⟨s,hs⟩) else 0;rw[c0,<-iSm2];refine iCa ?_;rw[<-aeR mSu,uOcl ht.1,<-mRc iAo]
  filter_upwards [aRm mIo] with s hs
  have b3:s∈Icc (0:Q) δ:=⟨hs.1.le,hs.2.le.trans ht.2⟩;rw[dPs b3,dPs b3,a1 (d*(t-s)) (mPs m (sbP.mpr hs.2))];change (t-s)•K' (d*(t-s)) (r d ⟨s,b3⟩)=d⁻¹•((d*(t-s))•K' (d*(t-s)) (r d ⟨s,b3⟩));rw[sSm,inv_mul_cancel_left₀ m.ne']
 have b1:HND (λ l=>vSc i hC e h (r l) d) (vSc i hC e h r' d) d:=by
  refine HND.cL (λ f=>vSc i hC e h f d) (λ f₁ f₂=>by
    have h1:=zk i hC e h (f₁+f₂) f₂ d
    rw[add_sub_cancel_right] at h1;exact eq_add_of_sub_eq h1)
   (λ c f=>by
    apply cmEx;intro ⟨t,ht⟩;change (∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) δ then K (max d (1/4)*(t-s)) (c•f ⟨s,hs⟩) else 0)=c•∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) δ then K (max d (1/4)*(t-s)) (f ⟨s,hs⟩) else 0;rw[<-iSm2];refine iCg λ s _=>?_
    split_ifs <;> simp)
   (by positivity:0<=C*(1+1/√(max d (1/4)))*(δ+2*√δ))
   (λ f=>jb i hC e h f d) hr
 obtain ⟨c6,b9,b0⟩:=hr.iL;let Lc:Q:=4*w*(δ+2*√δ)*(‖r'‖+1)+1;have c7:0< Lc:=by dsimp only[Lc];positivity
 intro ε e2;obtain ⟨a4,a8,b6⟩:=b1 (ε/3) (by positivity)
 obtain ⟨a3,a7,b5⟩:=z (ε/3) (by positivity)
 let ρ:Q:=min (min a4 a3) (min (min (d-1/2) (2-d)) (min c6 (ε/(3*Lc))));refine ⟨ρ,lMn (lMn a8 a7) (lMn (lMn (sbP.mpr j.1) (sbP.mpr j.2)) (lMn b9 (by positivity))),λ l hpos hlt=>?_⟩
 have b2:l∈Ioo (1/2:Q) 2:=by
  have h1:=abs_lt.mp ((hlt.trans_le (mnR _ _)).trans_le (mnL _ _));exact ⟨by linarith [mnL (d-1/2) (2-d)],by linarith [mnR (d-1/2) (2-d)]⟩
 have c4:|l-d| < a4:=(hlt.trans_le (mnL _ _)).trans_le (mnL _ _);have c3:|l-d| < a3:=(hlt.trans_le (mnL _ _)).trans_le (mnR _ _);have c1:|l-d| < c6:=((hlt.trans_le (mnR _ _)).trans_le (mnR _ _)).trans_le (mnL _ _);have c2:|l-d| < ε/(3*Lc):=((hlt.trans_le (mnR _ _)).trans_le (mnR _ _)).trans_le (mnR _ _)
 have a9:(l-d)⁻¹•(vSc i hC e h (r l) l-vSc i hC e h (r d) d)-(vSc i hC e h r' d+d⁻¹•vSc i a2 k o (r d) d)=((l-d)⁻¹•(vSc i hC e h (r l) d-vSc i hC e h (r d) d)-vSc i hC e h r' d)+((l-d)⁻¹•(vSc i hC e h (r d) l-vSc i hC e h (r d) d)-d⁻¹•vSc i a2 k o (r d) d)+(l-d)⁻¹•(vSc i hC e h (r l-r d) l-vSc i hC e h (r l-r d) d):=by
  have d4:=(zk i hC e h (r l) (r d) l).symm;have d3:=(zk i hC e h (r l) (r d) d).symm;rw[d4,d3,sSb (l-d)⁻¹,sSb (l-d)⁻¹,sSb (l-d)⁻¹,sSb (l-d)⁻¹,sSb (l-d)⁻¹,sSb (l-d)⁻¹];abel
 rw[a9];have h1:=b6 l hpos c4;have h2:=b5 l hpos c3;rw[a0] at h2
 have h3:‖(l-d)⁻¹•(vSc i hC e h (r l-r d) l-vSc i hC e h (r l-r d) d)‖< ε/3:=by
  rw[nSm,rNa,abs_inv];have hbd:=j1 i hC a2 q e h v (r l-r d) b2 j;have d8:=mNl hbd (inv_nonneg.mpr (aNn (l-d)));have d9:|l-d|⁻¹*(4*w*(δ+2*√δ)*‖r l-r d‖*|l-d|)=4*w*(δ+2*√δ)*‖r l-r d‖:=by field_simp[hpos.ne']
  have d5:=b0 l c1;have d0:Lc*(ε/(3*Lc))=ε/3:=by field_simp[c7.ne']
  have c9:4*w*(δ+2*√δ)*‖r l-r d‖<=Lc*|l-d|:=by
   have e4:=mNl d5 (show 0<=4*w*(δ+2*√δ) by positivity)
   dsimp only[Lc];nlinarith [aNn (l-d)]
  have c8:Lc*|l-d| < Lc*(ε/(3*Lc)):=mLpL c2 c7;linarith
 exact (nAl _ _).trans_lt (add_lt_add ((nAl _ _).trans_lt (add_lt_add h1 h2)) h3) |>.trans_eq (by ring)
lemma zf {Y:Type*} [NACG Y] [NS Q Y] [CS Y] {δ C C':Q} (m:0< δ) (hC:0<=C) (u:0<=C') {K K' K1:Q->H →L[Q] Y} (o:∀ τ> 0,HasDerivAt K (K' τ) τ) (q:ContinuousOn K' (Ioi 0)) (e:ContinuousOn K (Ioi 0)) (h:∀ τ> 0,‖K τ‖<=C*(1+1/√τ)) (t:∀ τ> 0,K1 τ=τ•K' τ) (i:ContinuousOn K1 (Ioi 0)) (j:∀ τ> 0,‖K1 τ‖<=C'*(1+1/√τ)) {r:Q->C(Icc (0:Q) δ,H)} {z:C(Icc (0:Q) δ,H)} {d:Q} (k:d∈Ioo (1/2:Q) 2) (hr:HND r z d):HND (λ l=>max l (1/4)•vSc m hC e h (r l) l) (vSc m hC e h (r d) d+max d (1/4)•vSc m hC e h z d+vSc m u i j (r d) d) d:=by
 have w:0< d:=by linarith [k.1]
 have v:max d (1/4)=d:=mxL (by linarith [k.1])
 have h1:=(zm m hC u o q e h t i j k hr).id_smul;have a1:vSc m hC e h (r d) d+d•(vSc m hC e h z d+d⁻¹•vSc m u i j (r d) d)=vSc m hC e h (r d) d+max d (1/4)•vSc m hC e h z d+vSc m u i j (r d) d:=by rw[v,sAd,sSm,mul_inv_cancel₀ w.ne',oSm,add_assoc]
 rw[a1] at h1;refine h1.cN ⟨min (d-1/2) (2-d),lMn (sbP.mpr k.1) (sbP.mpr k.2),λ l hl=>?_⟩
 have a0:1/2< l:=by linarith [(abs_lt.mp hl).1,mnL (d-1/2) (2-d)]
 rw[mxL (by linarith)]
def smCv {Y:Type*} [NACG Y] [NS Q Y] [CS Y] {δ:Q} (b2:0< δ) (m:Q->Q) (w:Continuous m) (f:C(Icc (0:Q) δ,Y)) (l:Q):C(Icc (0:Q) δ,Y) :=
 let e:Q:=max l (1/4)
 ⟨λ t=>∫ s in (0:Q)..t.1,if hs:s∈Icc (0:Q) δ then m (e*(t.1-s))•f ⟨s,hs⟩ else 0,by
  let g:Q->Y:=λ s=>f ⟨max 0 (min s δ),⟨lMl _ _,max_le b2.le (mnR _ _)⟩⟩
  have hg:Continuous g:=f.continuous.comp (Continuous.subtype_mk (cCn.max (cId.min cCn)) _)
  have a4:ContinuousOn (λ t:Q=>∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) δ then m (e*(t-s))•f ⟨s,hs⟩ else 0) (Icc 0 δ):=by
   rw[mCo];intro t₀ h ε c0;have z:=iCp.uniformContinuousOn_of_continuous (w.continuousOn (s:=Icc (-e*δ) (e*δ)));obtain ⟨a9,a8⟩:=iCp.exists_bound_of_continuousOn (w.continuousOn (s:=Icc (-e*δ) (e*δ)));let i:Q:=max a9 0+1;have b8:0< i:=by dsimp only[i];positivity
   let q:Q:=ε/(2*(δ*‖f‖+1));obtain ⟨γ,c1,a0⟩:=mUc.mp z q (by positivity)
   have a5:0< e:=lLl (by norm_num) (lMr _ _)
   let ρ:Q:=min (γ/e) (ε/(2*(i*‖f‖+1)));refine ⟨ρ,lMn (by positivity) (by positivity),λ t ht hdist=>?_⟩
   rw[rDe] at hdist;rw[dEn]
   have a2:∀ u∈Icc (0:Q) δ,IntervalIntegrable (λ s=>if hs:s∈Icc (0:Q) δ then m (e*(u-s))•f ⟨s,hs⟩ else 0) volume 0 u:=by
    intro u hu;have hc:Continuous (λ s:Q=>m (e*(u-s))•g s):=(w.comp (cCn.mul (cCn.sub cId))).smul hg
    refine (hc.intervalIntegrable 0 u).congr λ s hs=>?_
    rw[uOcl hu.1] at hs;have d:s∈Icc (0:Q) δ:=⟨hs.1.le,hs.2.trans hu.2⟩;rw[dPs d];dsimp only[g];congr 2;exact Subtype.ext (by simp[min_eq_left d.2,mxR d.1])
   have k:IntervalIntegrable (λ s=>if hs:s∈Icc (0:Q) δ then m (e*(t₀-s))•f ⟨s,hs⟩ else 0) volume 0 t:=by
    have hc:Continuous (λ s:Q=>m (e*(t₀-s))•g s):=(w.comp (cCn.mul (cCn.sub cId))).smul hg
    refine (hc.intervalIntegrable 0 t).congr λ s hs=>?_
    rw[uOcl ht.1] at hs;have d:s∈Icc (0:Q) δ:=⟨hs.1.le,hs.2.trans ht.2⟩;rw[dPs d];dsimp only[g];congr 2;exact Subtype.ext (by simp[min_eq_left d.2,mxR d.1])
   have j:IntervalIntegrable (λ s=>if hs:s∈Icc (0:Q) δ then m (e*(t₀-s))•f ⟨s,hs⟩ else 0) volume t₀ t:=by
    have hc:Continuous (λ s:Q=>m (e*(t₀-s))•g s):=(w.comp (cCn.mul (cCn.sub cId))).smul hg
    refine (hc.intervalIntegrable t₀ t).congr λ s hs=>?_
    have d:s∈Icc (0:Q) δ:=by
     have:=Set.uIoc_subset_uIcc hs;rcases le_total t₀ t with hle | hle
     · rw[uOl hle] at this;exact ⟨h.1.trans this.1,this.2.trans ht.2⟩
     · rw[uIcc_of_ge hle] at this;exact ⟨ht.1.trans this.1,this.2.trans h.2⟩
    rw[dPs d];dsimp only[g];congr 2;exact Subtype.ext (by simp[min_eq_left d.2,mxR d.1])
   have b3:=iAa (a2 t₀ h) j;have a1:(∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) δ then m (e*(t-s))•f ⟨s,hs⟩ else 0)-(∫ s in (0:Q)..t₀,if hs:s∈Icc (0:Q) δ then m (e*(t₀-s))•f ⟨s,hs⟩ else 0)=(∫ s in (0:Q)..t,(if hs:s∈Icc (0:Q) δ then m (e*(t-s))•f ⟨s,hs⟩ else 0)-(if hs:s∈Icc (0:Q) δ then m (e*(t₀-s))•f ⟨s,hs⟩ else 0))+(∫ s in t₀..t,if hs:s∈Icc (0:Q) δ then m (e*(t₀-s))•f ⟨s,hs⟩ else 0):=by rw[iSb (a2 t ht) k,<-b3];abel
   rw[a1]
   have hA:‖∫ s in (0:Q)..t,((if hs:s∈Icc (0:Q) δ then m (e*(t-s))•f ⟨s,hs⟩ else 0)-(if hs:s∈Icc (0:Q) δ then m (e*(t₀-s))•f ⟨s,hs⟩ else 0))‖<=ε/2:=by
    have hbd:=nIc (C:=q*‖f‖) (a:=(0:Q)) (b:=t) (f:=λ s=>(if hs:s∈Icc (0:Q) δ then m (e*(t-s))•f ⟨s,hs⟩ else 0)-(if hs:s∈Icc (0:Q) δ then m (e*(t₀-s))•f ⟨s,hs⟩ else 0)) (λ s hs=>by
      rw[uOcl ht.1] at hs;have d:s∈Icc (0:Q) δ:=⟨hs.1.le,hs.2.trans ht.2⟩;rw[dPs d,dPs d,<-sub_smul,nSmE];have h1:e*(t-s)∈Icc (-e*δ) (e*δ):=⟨by nlinarith [hs.2,ht.1,ht.2],by nlinarith [hs.1,ht.2]⟩
      have h2:e*(t₀-s)∈Icc (-e*δ) (e*δ):=⟨by nlinarith [hs.2,h.1,ht.2],by nlinarith [hs.1,h.2]⟩
      have hd:dist (e*(t-s)) (e*(t₀-s))< γ:=by
       rw[rDe,show e*(t-s)-e*(t₀-s)=e*(t-t₀) by ring,aM,aOp a5]
       have a6:|t-t₀| < γ/e:=hdist.trans_le (mnL _ _);have v:=mLpL a6 a5;rwa [mul_div_cancel₀ _ a5.ne'] at v
      have r:=a0 _ h1 _ h2 hd;rw[rDe] at r
      exact mLm r.le (cmNc f ⟨s,d⟩) (nNn _) (by positivity))
    rw[sZ,aOn ht.1] at hbd
    have a7:q*‖f‖*t<=ε/2:=by
     dsimp only[q];have h1:‖f‖*t<=δ*‖f‖+1:=by nlinarith [ht.2,nNn f]
     have h2:ε/(2*(δ*‖f‖+1))*‖f‖*t<=ε/(2*(δ*‖f‖+1))*(δ*‖f‖+1):=by
      have:ε/(2*(δ*‖f‖+1))*‖f‖*t=ε/(2*(δ*‖f‖+1))*(‖f‖*t):=by ring
      rw[this];exact mNl h1 (by positivity)
     have hp:(δ*‖f‖+1:Q)≠0:=by positivity
     have h3:ε/(2*(δ*‖f‖+1))*(δ*‖f‖+1)=ε/2:=by field_simp[hp]
     linarith
    exact hbd.trans a7
   have hB:‖∫ s in t₀..t,if hs:s∈Icc (0:Q) δ then m (e*(t₀-s))•f ⟨s,hs⟩ else 0‖< ε/2:=by
    have hbd:=nIc (C:=i*‖f‖) (a:=t₀) (b:=t) (f:=λ s=>if hs:s∈Icc (0:Q) δ then m (e*(t₀-s))•f ⟨s,hs⟩ else 0) (λ s hs=>by
      have o:=Set.uIoc_subset_uIcc hs
      have d:s∈Icc (0:Q) δ:=by
       rcases le_total t₀ t with hle | hle
       · rw[uOl hle] at o;exact ⟨h.1.trans o.1,o.2.trans ht.2⟩
       · rw[uIcc_of_ge hle] at o;exact ⟨ht.1.trans o.1,o.2.trans h.2⟩
      rw[dPs d,nSmE];have hm:e*(t₀-s)∈Icc (-e*δ) (e*δ):=⟨by nlinarith [d.2,h.1],by nlinarith [d.1,h.2]⟩
      have a3:|m (e*(t₀-s))|<=i:=by
       have:=a8 _ hm;rw[rNa] at this;dsimp only[i];linarith [lMl a9 0]
      exact mLm a3 (cmNc f ⟨s,d⟩) (nNn _) (by positivity))
    have v:|t-t₀| < ε/(2*(i*‖f‖+1)):=hdist.trans_le (mnR _ _);have h1:i*‖f‖*|t-t₀|<=(i*‖f‖+1)*|t-t₀|:=mNr (by linarith) (aNn _)
    have h2:(i*‖f‖+1)*|t-t₀| < (i*‖f‖+1)*(ε/(2*(i*‖f‖+1))):=mLpL v (by positivity)
    have hp:(i*‖f‖+1:Q)≠0:=by positivity
    have h3:(i*‖f‖+1)*(ε/(2*(i*‖f‖+1)))=ε/2:=by field_simp[hp]
    linarith
   exact (nAl _ _).trans_lt (by linarith)
  exact a4.comp_continuous cSv (λ t=>t.2)⟩
lemma ym {Y:Type*} [NACG Y] [NS Q Y] [CS Y] {δ:Q} (h:0< δ) {i:Q->Q} (e:Continuous i) (f:C(Icc (0:Q) δ,Y)) (l:Q) {t:Q} (j:t∈Icc (0:Q) δ):IntervalIntegrable (λ s=>if hs:s∈Icc (0:Q) δ then i (max l (1/4)*(t-s))•f ⟨s,hs⟩ else 0) volume 0 t:=by
 let g:Q->Y:=λ s=>f ⟨max 0 (min s δ),⟨lMl _ _,max_le h.le (mnR _ _)⟩⟩
 have k:Continuous g:=f.continuous.comp (Continuous.subtype_mk (cCn.max (cId.min cCn)) _);have m:Continuous (λ s:Q=>i (max l (1/4)*(t-s))•g s):=(e.comp (cCn.mul (cCn.sub cId))).smul k
 refine (m.intervalIntegrable 0 t).congr λ s hs=>?_
 rw[uOcl j.1] at hs;have d:s∈Icc (0:Q) δ:=⟨hs.1.le,hs.2.trans j.2⟩;rw[dPs d];dsimp only[g];congr 2;exact Subtype.ext (by simp[min_eq_left d.2,mxR d.1])
lemma z53 {Y:Type*} [NACG Y] [NS Q Y] [CS Y] {δ:Q} (i:0< δ) (j:Q->Q) (h:Continuous j) (e d:C(Icc (0:Q) δ,Y)) (l:Q):smCv i j h e l-smCv i j h d l=smCv i j h (e-d) l:=by
 apply cmEx;intro ⟨t,ht⟩;change (∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) δ then j (max l (1/4)*(t-s))•e ⟨s,hs⟩ else 0)-(∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) δ then j (max l (1/4)*(t-s))•d ⟨s,hs⟩ else 0)=∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) δ then j (max l (1/4)*(t-s))•(e-d) ⟨s,hs⟩ else 0;rw[<-iSb (ym i h e l ht) (ym i h d l ht)];refine iCg λ s _=>?_
 split_ifs <;> simp[sSb]
lemma y50 {Y:Type*} [NACG Y] [NS Q Y] [CS Y] {δ:Q} (j:0< δ) (k:Q->Q) (i:Continuous k) (e d:C(Icc (0:Q) δ,Y)) (l:Q):smCv j k i (e+d) l=smCv j k i e l+smCv j k i d l:=by
 have h:=z53 j k i (e+d) d l;rw[add_sub_cancel_right] at h;exact eq_add_of_sub_eq h
lemma y27 {Y:Type*} [NACG Y] [NS Q Y] [CS Y] {δ:Q} (e:0< δ) (h:Q->Q) (d:Continuous h) (c:Q) (f:C(Icc (0:Q) δ,Y)) (l:Q):smCv e h d (c•f) l=c•smCv e h d f l:=by
 apply cmEx;intro ⟨t,ht⟩;change (∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) δ then h (max l (1/4)*(t-s))•(c•f) ⟨s,hs⟩ else 0)=c•∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) δ then h (max l (1/4)*(t-s))•f ⟨s,hs⟩ else 0;rw[<-iSm2];refine iCg λ s _=>?_
 split_ifs with hs
 · exact smul_comm _ c (f ⟨s,hs⟩)
 · simp
lemma z62 {Y:Type*} [NACG Y] [NS Q Y] [CS Y] {δ M:Q} (m:0< δ) (hM:0<=M) {i:Q->Q} (k:Continuous i) (d:∀ τ∈Icc (0:Q) (2*δ),|i τ|<=M) (f:C(Icc (0:Q) δ,Y)) {l:Q} (j:l∈Ioo (1/2:Q) 2):‖smCv m i k f l‖<=M*δ*‖f‖:=by
 have o:max l (1/4)=l:=mxL (by linarith [j.1])
 rw[cmNl _ (by positivity)]
 intro ⟨t,ht⟩;change ‖∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) δ then i (max l (1/4)*(t-s))•f ⟨s,hs⟩ else 0‖<=_;rw[o]
 have hbd:=nIc (C:=M*‖f‖) (a:=(0:Q)) (b:=t) (f:=λ s=>if hs:s∈Icc (0:Q) δ then i (l*(t-s))•f ⟨s,hs⟩ else 0) (λ s hs=>by
   rw[uOcl ht.1] at hs;have h:s∈Icc (0:Q) δ:=⟨hs.1.le,hs.2.trans ht.2⟩;rw[dPs h,nSmE];have e:l*(t-s)∈Icc (0:Q) (2*δ):=⟨by nlinarith [j.1,hs.2],by nlinarith [j.1,j.2,hs.1,hs.2,ht.2]⟩
   exact mLm (d _ e) (cmNc f ⟨s,h⟩) (nNn _) hM)
 rw[sZ,aOn ht.1] at hbd
 calc ‖_‖<=M*‖f‖*t:=hbd
      _<=M*‖f‖*δ:=mNl ht.2 (by positivity)
      _ = M*δ*‖f‖:=by ring
lemma qb {Y:Type*} [NACG Y] [NS Q Y] [CS Y] {δ v:Q} (m:0< δ) (a6:0<=v) {o k:Q->Q} (q:Continuous o) (h:∀ τ,HasDerivAt o (k τ) τ) (j:∀ τ∈Icc (0:Q) (2*δ),|k τ|<=v) (f:C(Icc (0:Q) δ,Y)) {l d:Q} (hl:l∈Ioo (1/2:Q) 2) (i:d∈Ioo (1/2:Q) 2):‖smCv m o q f l-smCv m o q f d‖<=v*δ^2*‖f‖*|l-d|:=by
 have a3:max l (1/4)=l:=mxL (by linarith [hl.1])
 have a0:max d (1/4)=d:=mxL (by linarith [i.1])
 rw[cmNl _ (by positivity)]
 intro ⟨t,ht⟩;change ‖(∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) δ then o (max l (1/4)*(t-s))•f ⟨s,hs⟩ else 0)-(∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) δ then o (max d (1/4)*(t-s))•f ⟨s,hs⟩ else 0)‖<=_;rw[<-iSb (ym m q f l ht) (ym m q f d ht)]
 have hbd:=nIc (C:=v*δ*‖f‖*|l-d|) (a:=(0:Q)) (b:=t) (f:=λ s=>(if hs:s∈Icc (0:Q) δ then o (max l (1/4)*(t-s))•f ⟨s,hs⟩ else 0)-(if hs:s∈Icc (0:Q) δ then o (max d (1/4)*(t-s))•f ⟨s,hs⟩ else 0)) (λ s hs=>by
   rw[uOcl ht.1] at hs;have z:s∈Icc (0:Q) δ:=⟨hs.1.le,hs.2.trans ht.2⟩;rw[dPs z,dPs z,a3,a0,<-sub_smul,nSmE]
   have w:∀ u∈Icc (min l d) (max l d),HasDerivAt (λ x=>o (x*(t-s))) ((t-s)*k (u*(t-s))) u:=by
    intro u _;exact ((h (u*(t-s))).comp u ((hdI u).mul_const (t-s))).congr_deriv (by ring)
   have a4:∀ u∈Icc (min l d) (max l d),‖(t-s)*k (u*(t-s))‖<=v*δ:=by
    intro u hu;have e:u∈Ioo (1/2:Q) 2:=⟨lLl (lMn hl.1 i.1) hu.1,lLt hu.2 (max_lt hl.2 i.2)⟩;have a1:u*(t-s)∈Icc (0:Q) (2*δ):=⟨by nlinarith [e.1,hs.2],by nlinarith [e.1,e.2,hs.1,hs.2,ht.2]⟩
    rw[rNa,aM,aOn (sbN.mpr hs.2)];have:=mLm (show t-s<=δ by linarith [hs.1,ht.2]) (j _ a1) (aNn _) m.le
    linarith
   have r:=cMvt (f:=λ x=>o (x*(t-s))) (f':=λ u=>(t-s)*k (u*(t-s))) (s:=Icc (min l d) (max l d)) (λ u hu=>(w u hu).hasDerivWithinAt) a4 (cvI _ _) ⟨mnR _ _,lMr _ _⟩ ⟨mnL _ _,lMl _ _⟩
   rw[rNa,rNa] at r;have:=mLm r (cmNc f ⟨s,z⟩) (nNn _) (by positivity)
   linarith)
 rw[sZ,aOn ht.1] at hbd
 calc ‖_‖<=v*δ*‖f‖*|l-d| * t:=hbd
      _<=v*δ*‖f‖*|l-d| * δ:=mNl ht.2 (by positivity)
      _ = v*δ^2*‖f‖*|l-d|:=by ring
lemma vt {Y:Type*} [NACG Y] [NS Q Y] [CS Y] {δ:Q} (q:0< δ) {k i:Q->Q} (a0:Continuous k) (z:Continuous i) (v:∀ τ,HasDerivAt k (i τ) τ) (e:C(Icc (0:Q) δ,Y)) {d:Q} (h:d∈Ioo (1/2:Q) 2):HND (smCv q k a0 e) (d⁻¹•smCv q (λ τ=>τ*i τ) (cId.mul z) e d) d:=by
 have b1:0< d:=by linarith [h.1]
 have b0:max d (1/4)=d:=mxL (by linarith [h.1])
 intro ε c5;have c0:=iCp.uniformContinuousOn_of_continuous (z.continuousOn (s:=Icc (0:Q) (2*δ)));let j:Q:=ε/(2*(δ^2*‖e‖+1));obtain ⟨γ,c6,a2⟩:=mUc.mp c0 j (by positivity)
 let ρ:Q:=min (min (d-1/2) (2-d)) (γ/(δ+1));refine ⟨ρ,lMn (lMn (sbP.mpr h.1) (sbP.mpr h.2)) (by positivity),λ l hpos hlt=>?_⟩
 have o:l∈Ioo (1/2:Q) 2:=by
  have h1:=abs_lt.mp (hlt.trans_le (mnL _ _));exact ⟨by linarith [mnL (d-1/2) (2-d)],by linarith [mnR (d-1/2) (2-d)]⟩
 have c2:max l (1/4)=l:=mxL (by linarith [o.1])
 have c1:l-d≠0:=abs_pos.mp hpos
 have a6:‖(l-d)⁻¹•(smCv q k a0 e l-smCv q k a0 e d)-d⁻¹•smCv q (λ τ=>τ*i τ) (cId.mul z) e d‖<=ε/2:=by
  rw[cmNl _ (by positivity)]
  intro ⟨t,ht⟩;change ‖(l-d)⁻¹•((∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) δ then k (max l (1/4)*(t-s))•e ⟨s,hs⟩ else 0)-(∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) δ then k (max d (1/4)*(t-s))•e ⟨s,hs⟩ else 0))-d⁻¹•(∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) δ then (max d (1/4)*(t-s)*i (max d (1/4)*(t-s)))•e ⟨s,hs⟩ else 0)‖<=ε/2;have b6:=ym q a0 e l ht;have b5:=ym q a0 e d ht;have c4:=ym q (cId.mul z) e d ht;have b3:IntervalIntegrable (λ s=>(l-d)⁻¹•((if hs:s∈Icc (0:Q) δ then k (max l (1/4)*(t-s))•e ⟨s,hs⟩ else 0)-(if hs:s∈Icc (0:Q) δ then k (max d (1/4)*(t-s))•e ⟨s,hs⟩ else 0))) volume 0 t:=(b6.sub b5).smul (l-d)⁻¹
  have b2:IntervalIntegrable (λ s=>d⁻¹•(if hs:s∈Icc (0:Q) δ then (max d (1/4)*(t-s)*i (max d (1/4)*(t-s)))•e ⟨s,hs⟩ else 0)) volume 0 t:=c4.smul d⁻¹
  rw[<-iSb b6 b5,<-iSm2,<-iSm2,<-iSb b3 b2]
  have hbd:=nIc (C:=δ*j*‖e‖) (a:=(0:Q)) (b:=t) (f:=λ s=>(l-d)⁻¹•((if hs:s∈Icc (0:Q) δ then k (max l (1/4)*(t-s))•e ⟨s,hs⟩ else 0)-(if hs:s∈Icc (0:Q) δ then k (max d (1/4)*(t-s))•e ⟨s,hs⟩ else 0))-d⁻¹•(if hs:s∈Icc (0:Q) δ then (max d (1/4)*(t-s)*i (max d (1/4)*(t-s)))•e ⟨s,hs⟩ else 0)) (λ s hs=>by
    rw[uOcl ht.1] at hs;have r:s∈Icc (0:Q) δ:=⟨hs.1.le,hs.2.trans ht.2⟩;rw[dPs r,dPs r,dPs r,c2,b0]
    have a7:(l-d)⁻¹•(k (l*(t-s))•e ⟨s,r⟩-k (d*(t-s))•e ⟨s,r⟩)-d⁻¹•((d*(t-s)*i (d*(t-s)))•e ⟨s,r⟩)=((l-d)⁻¹*(k (l*(t-s))-k (d*(t-s)))-(t-s)*i (d*(t-s)))•e ⟨s,r⟩:=by
     rw[<-sub_smul,sSm,sSm,<-sub_smul];congr 1;field_simp[b1.ne']
    rw[a7,nSmE];let c:Q:=(t-s)*i (d*(t-s))
    have a3:∀ u∈Icc (min l d) (max l d),HasDerivAt (λ x=>k (x*(t-s))-x*c) ((t-s)*(i (u*(t-s))-i (d*(t-s)))) u:=by
     intro u _;have h1:=(v (u*(t-s))).comp u ((hdI u).mul_const (t-s));have h2:=(hdI u).mul_const c;exact (h1.sub h2).congr_deriv (by dsimp only[c];ring)
    have a4:∀ u∈Icc (min l d) (max l d),‖(t-s)*(i (u*(t-s))-i (d*(t-s)))‖<=δ*j:=by
     intro u hu;have m:u∈Ioo (1/2:Q) 2:=⟨lLl (lMn o.1 h.1) hu.1,lLt hu.2 (max_lt o.2 h.2)⟩;have h1:u*(t-s)∈Icc (0:Q) (2*δ):=⟨by nlinarith [m.1,hs.2],by nlinarith [m.1,m.2,hs.1,hs.2,ht.2]⟩
     have h2:d*(t-s)∈Icc (0:Q) (2*δ):=⟨by nlinarith [h.1,hs.2],by nlinarith [h.1,h.2,hs.1,hs.2,ht.2]⟩
     have hd:dist (u*(t-s)) (d*(t-s))< γ:=by
      rw[rDe,<-sub_mul,aM,aOn (sbN.mpr hs.2)]
      have b9:|u-d|<=|l-d|:=by
       rcases le_total l d with hle | hle
       · rw[min_eq_left hle,mxR hle] at hu
         rw[abs_of_nonpos (by linarith [hu.2]),abs_of_nonpos (by linarith)];linarith [hu.1]
       · rw[min_eq_right hle,mxL hle] at hu
         rw[aOn (by linarith [hu.1]),aOn (by linarith)];linarith [hu.2]
      have ha:|u-d| * (t-s)<=|l-d| * (δ+1):=mLm b9 (by linarith [hs.1,ht.2]) (sbN.mpr hs.2) (aNn _)
      have hb:|l-d| * (δ+1)< (γ/(δ+1))*(δ+1):=mLpR (hlt.trans_le (mnR _ _)) (by positivity)
      have hc:(γ/(δ+1))*(δ+1)=γ:=by field_simp
      linarith
     have w:=a2 _ h1 _ h2 hd;rw[rDe] at w;rw[rNa,aM,aOn (sbN.mpr hs.2)];exact mLm (by linarith [hs.1,ht.2]) w.le (aNn _) q.le
    have a9:=cMvt (f:=λ x=>k (x*(t-s))-x*c) (f':=λ u=>(t-s)*(i (u*(t-s))-i (d*(t-s)))) (s:=Icc (min l d) (max l d)) (λ u hu=>(a3 u hu).hasDerivWithinAt) a4 (cvI _ _) ⟨mnR _ _,lMr _ _⟩ ⟨mnL _ _,lMl _ _⟩
    have c3:(l-d)⁻¹*(k (l*(t-s))-k (d*(t-s)))-c=(l-d)⁻¹*((k (l*(t-s))-l*c)-(k (d*(t-s))-d*c)):=by field_simp[c1];ring
    have a5:|(l-d)⁻¹*(k (l*(t-s))-k (d*(t-s)))-(t-s)*i (d*(t-s))|<=δ*j:=by
     change |(l-d)⁻¹*(k (l*(t-s))-k (d*(t-s)))-c|<=δ*j;rw[c3,aM,abs_inv,inv_mul_le_iff₀ hpos];rw[rNa,rNa] at a9;nlinarith
    exact mLm a5 (cmNc e ⟨s,r⟩) (nNn _) (by positivity))
  rw[sZ,aOn ht.1] at hbd
  have b4:δ*j*‖e‖*t<=ε/2:=by
   dsimp only[j]
   have h1:δ*t*‖e‖<=δ^2*‖e‖+1:=by
    have:=mNr (show δ*t<=δ^2 by nlinarith [ht.2]) (nNn e);linarith
   have h2:δ*(ε/(2*(δ^2*‖e‖+1)))*‖e‖*t=ε/(2*(δ^2*‖e‖+1))*(δ*t*‖e‖):=by ring
   rw[h2];have h3:=mNl h1 (show 0<=ε/(2*(δ^2*‖e‖+1)) by positivity)
   have hp:(δ^2*‖e‖+1:Q)≠0:=by positivity
   have h4:ε/(2*(δ^2*‖e‖+1))*(δ^2*‖e‖+1)=ε/2:=by field_simp[hp]
   linarith
  exact hbd.trans b4
 exact a6.trans_lt (by linarith)
lemma jg {Y:Type*} [NACG Y] [NS Q Y] [CS Y] {δ:Q} (e:0< δ) {i o:Q->Q} (h:Continuous i) (m:Continuous o) (j:∀ τ,HasDerivAt i (o τ) τ) {f:Q->C(Icc (0:Q) δ,Y)} {f':C(Icc (0:Q) δ,Y)} {d:Q} (k:d∈Ioo (1/2:Q) 2) (hf:HND f f' d):HND (λ l=>smCv e i h (f l) l) (smCv e i h f' d+d⁻¹•smCv e (λ τ=>τ*o τ) (cId.mul m) (f d) d) d:=by
 obtain ⟨c7,b5⟩:=iCp.exists_bound_of_continuousOn (h.continuousOn (s:=Icc (0:Q) (2*δ)));obtain ⟨b6,a7⟩:=iCp.exists_bound_of_continuousOn (m.continuousOn (s:=Icc (0:Q) (2*δ)));let M:Q:=max c7 0;let M':Q:=max b6 0;have hM:0<=M:=lMr _ _;have c6:0<=M':=lMr _ _
 have w:∀ τ∈Icc (0:Q) (2*δ),|i τ|<=M:=λ τ hτ=>by
  have:=b5 τ hτ;rw[rNa] at this;exact this.trans (lMl _ _)
 have q:∀ τ∈Icc (0:Q) (2*δ),|o τ|<=M':=λ τ hτ=>by
  have:=a7 τ hτ;rw[rNa] at this;exact this.trans (lMl _ _)
 have a3:=vt e h m j (f d) k;have b4:HND (λ l=>smCv e i h (f l) d) (smCv e i h f' d) d:=HND.cL (λ u=>smCv e i h u d) (λ u₁ u₂=>y50 e i h u₁ u₂ d) (λ c u=>y27 e i h c u d) (by positivity:0<=M*δ) (λ u=>z62 e hM h w u k) hf
 obtain ⟨b7,a9,a4⟩:=hf.iL;let v:Q:=M'*δ^2*(‖f'‖+1)+1;have b8:0< v:=by dsimp only[v];positivity
 intro ε d3;obtain ⟨t,a0,a6⟩:=b4 (ε/3) (by positivity)
 obtain ⟨r,z,a5⟩:=a3 (ε/3) (by positivity)
 let ρ:Q:=min (min t r) (min (min (d-1/2) (2-d)) (min b7 (ε/(3*v))));refine ⟨ρ,lMn (lMn a0 z) (lMn (lMn (sbP.mpr k.1) (sbP.mpr k.2)) (lMn a9 (by positivity))),λ l hpos hlt=>?_⟩
 have a2:l∈Ioo (1/2:Q) 2:=by
  have h1:=abs_lt.mp ((hlt.trans_le (mnR _ _)).trans_le (mnL _ _));exact ⟨by linarith [mnL (d-1/2) (2-d)],by linarith [mnR (d-1/2) (2-d)]⟩
 have b3:|l-d| < t:=(hlt.trans_le (mnL _ _)).trans_le (mnL _ _);have b2:|l-d| < r:=(hlt.trans_le (mnL _ _)).trans_le (mnR _ _);have b0:|l-d| < b7:=((hlt.trans_le (mnR _ _)).trans_le (mnR _ _)).trans_le (mnL _ _);have b1:|l-d| < ε/(3*v):=((hlt.trans_le (mnR _ _)).trans_le (mnR _ _)).trans_le (mnR _ _)
 have a1:(l-d)⁻¹•(smCv e i h (f l) l-smCv e i h (f d) d)-(smCv e i h f' d+d⁻¹•smCv e (λ τ=>τ*o τ) (cId.mul m) (f d) d)=((l-d)⁻¹•(smCv e i h (f l) d-smCv e i h (f d) d)-smCv e i h f' d)+((l-d)⁻¹•(smCv e i h (f d) l-smCv e i h (f d) d)-d⁻¹•smCv e (λ τ=>τ*o τ) (cId.mul m) (f d) d)+(l-d)⁻¹•(smCv e i h (f l-f d) l-smCv e i h (f l-f d) d):=by
  have c3:=(z53 e i h (f l) (f d) l).symm;have c2:=(z53 e i h (f l) (f d) d).symm;rw[c3,c2,sSb (l-d)⁻¹,sSb (l-d)⁻¹,sSb (l-d)⁻¹,sSb (l-d)⁻¹,sSb (l-d)⁻¹,sSb (l-d)⁻¹];abel
 rw[a1]
 have h3:‖(l-d)⁻¹•(smCv e i h (f l-f d) l-smCv e i h (f l-f d) d)‖< ε/3:=by
  have c4:‖(l-d)⁻¹•(smCv e i h (f l-f d) l-smCv e i h (f l-f d) d)‖=|(l-d)⁻¹| * ‖smCv e i h (f l-f d) l-smCv e i h (f l-f d) d‖:=nSmE (E:=C(Icc (0:Q) δ,Y)) _ _;rw[c4,abs_inv];have hbd:=qb e c6 h j q (f l-f d) a2 k;have c8:=mNl hbd (inv_nonneg.mpr (aNn (l-d)));have c9:|l-d|⁻¹*(M'*δ^2*‖f l-f d‖*|l-d|)=M'*δ^2*‖f l-f d‖:=by field_simp[hpos.ne']
  have c5:=a4 l b0;have c1:v*(ε/(3*v))=ε/3:=by field_simp[b8.ne']
  have c0:M'*δ^2*‖f l-f d‖<=v*|l-d|:=by
   have:=mNl c5 (show 0<=M'*δ^2 by positivity)
   dsimp only[v];nlinarith [aNn (l-d)]
  have b9:v*|l-d| < v*(ε/(3*v)):=mLpL b1 b8;linarith
 exact (nAl _ _).trans_lt (add_lt_add ((nAl _ _).trans_lt (add_lt_add (a6 l hpos b3) (a5 l hpos b2))) h3) |>.trans_eq (by ring)
lemma qa {Y:Type*} [NACG Y] [NS Q Y] [CS Y] {δ:Q} (h:0< δ) {o m:Q->Q} (i:Continuous o) (k:Continuous m) (j:∀ τ,HasDerivAt o (m τ) τ) {f:Q->C(Icc (0:Q) δ,Y)} {f':C(Icc (0:Q) δ,Y)} {d:Q} (e:d∈Ioo (1/2:Q) 2) (w:HND f f' d):HND (λ l=>max l (1/4)•smCv h o i (f l) l) (smCv h o i (f d) d+max d (1/4)•smCv h o i f' d+smCv h (λ τ=>τ*m τ) (cId.mul k) (f d) d) d:=by
 have r:0< d:=by linarith [e.1]
 have q:max d (1/4)=d:=mxL (by linarith [e.1])
 have v:=(jg h i k j e w).id_smul;have u:smCv h o i (f d) d+d•(smCv h o i f' d+d⁻¹•smCv h (λ τ=>τ*m τ) (cId.mul k) (f d) d)=smCv h o i (f d) d+max d (1/4)•smCv h o i f' d+smCv h (λ τ=>τ*m τ) (cId.mul k) (f d) d:=by rw[q,sAd,sSm,mul_inv_cancel₀ r.ne',oSm,add_assoc]
 rw[u] at v;refine v.cN ⟨min (d-1/2) (2-d),lMn (sbP.mpr e.1) (sbP.mpr e.2),λ l hl=>?_⟩
 have t:1/2< l:=by linarith [(abs_lt.mp hl).1,mnL (d-1/2) (2-d)]
 rw[mxL (by linarith)]
def j81 {δ:Q} {Y:Type*} [NACG Y] [NS Q Y] (f:C(Icc (0:Q) δ,Y)):C(Icc (0:Q) δ,Y):=⟨λ t=>t.1•f t,cSv.smul f.continuous⟩
lemma zz {δ:Q} (q:0< δ) {Y:Type*} [NACG Y] [NS Q Y] {f:Q->C(Icc (0:Q) δ,Y)} {f':C(Icc (0:Q) δ,Y)} {d:Q} (e:d∈Ioo (1/2:Q) 2) (hf:HND f f' d):HND (λ l=>eMd l (f l)) (eMd d f'-j81 (eMd d (f d))) d:=by
 have a6:max d (1/4)=d:=mxL (by linarith [e.1])
 obtain ⟨b1,a5,a0⟩:=hf.iL;let M:Q:=δ^2*‖f d‖+δ*(‖f'‖+1)+2;have hM:0< M:=by dsimp only[M];positivity
 intro ε c8;obtain ⟨m,r,a2⟩:=hf (ε/3) (by positivity)
 let ρ:Q:=min (min m b1) (min (min (d-1/2) (2-d)) (ε/(3*M)));refine ⟨ρ,lMn (lMn r a5) (lMn (lMn (sbP.mpr e.1) (sbP.mpr e.2)) (by positivity)),λ l hpos hlt=>?_⟩
 have h:l∈Ioo (1/2:Q) 2:=by
  have h1:=abs_lt.mp ((hlt.trans_le (mnR _ _)).trans_le (mnL _ _));exact ⟨by linarith [mnL (d-1/2) (2-d)],by linarith [mnR (d-1/2) (2-d)]⟩
 have b7:max l (1/4)=l:=mxL (by linarith [h.1])
 have a9:|l-d| < m:=(hlt.trans_le (mnL _ _)).trans_le (mnL _ _);have a7:|l-d| < b1:=(hlt.trans_le (mnL _ _)).trans_le (mnR _ _);have a8:|l-d| < ε/(3*M):=(hlt.trans_le (mnR _ _)).trans_le (mnR _ _);have b6:l-d≠0:=abs_pos.mp hpos
 have a1:‖(l-d)⁻¹•(eMd l (f l)-eMd d (f d))-(eMd d f'-j81 (eMd d (f d)))‖<=2*ε/3:=by
  rw[cmNl _ (by positivity)]
  intro ⟨t,ht⟩;change ‖(l-d)⁻¹•(exp (-(max l (1/4)*t))•f l ⟨t,ht⟩-exp (-(max d (1/4)*t))•f d ⟨t,ht⟩)-(exp (-(max d (1/4)*t))•f' ⟨t,ht⟩-t•(exp (-(max d (1/4)*t))•f d ⟨t,ht⟩))‖<=2*ε/3;rw[b7,a6]
  have z:(l-d)⁻¹•(exp (-(l*t))•f l ⟨t,ht⟩-exp (-(d*t))•f d ⟨t,ht⟩)-(exp (-(d*t))•f' ⟨t,ht⟩-t•(exp (-(d*t))•f d ⟨t,ht⟩))=exp (-(d*t))•((l-d)⁻¹•(f l ⟨t,ht⟩-f d ⟨t,ht⟩)-f' ⟨t,ht⟩)+((l-d)⁻¹*(exp (-(l*t))-exp (-(d*t)))+t*exp (-(d*t)))•f d ⟨t,ht⟩+((exp (-(l*t))-exp (-(d*t)))*(l-d)⁻¹)•(f l ⟨t,ht⟩-f d ⟨t,ht⟩):=by
   have ha:(l-d)⁻¹•(exp (-(l*t))•f l ⟨t,ht⟩-exp (-(d*t))•f d ⟨t,ht⟩)=((l-d)⁻¹*exp (-(l*t)))•f l ⟨t,ht⟩-((l-d)⁻¹*exp (-(d*t)))•f d ⟨t,ht⟩:=by rw[sSb,sSm,sSm]
   have hb:exp (-(d*t))•((l-d)⁻¹•(f l ⟨t,ht⟩-f d ⟨t,ht⟩)-f' ⟨t,ht⟩)=((l-d)⁻¹*exp (-(d*t)))•f l ⟨t,ht⟩-((l-d)⁻¹*exp (-(d*t)))•f d ⟨t,ht⟩-exp (-(d*t))•f' ⟨t,ht⟩:=by rw[sSb,sSb,sSb,sSm,sSm,mul_comm (exp (-(d*t)))]
   have hc:((l-d)⁻¹*(exp (-(l*t))-exp (-(d*t)))+t*exp (-(d*t)))•f d ⟨t,ht⟩=((l-d)⁻¹*exp (-(l*t)))•f d ⟨t,ht⟩-((l-d)⁻¹*exp (-(d*t)))•f d ⟨t,ht⟩+t•(exp (-(d*t))•f d ⟨t,ht⟩):=by rw[add_smul,mul_sub,sub_smul,sSm]
   have hd:((exp (-(l*t))-exp (-(d*t)))*(l-d)⁻¹)•(f l ⟨t,ht⟩-f d ⟨t,ht⟩)=((l-d)⁻¹*exp (-(l*t)))•f l ⟨t,ht⟩-((l-d)⁻¹*exp (-(d*t)))•f l ⟨t,ht⟩-(((l-d)⁻¹*exp (-(l*t)))•f d ⟨t,ht⟩-((l-d)⁻¹*exp (-(d*t)))•f d ⟨t,ht⟩):=by rw[mul_comm,mul_sub,sSb,sub_smul,sub_smul]
   rw[ha,hb,hc,hd];abel
  rw[z]
  have h1:‖exp (-(d*t))•((l-d)⁻¹•(f l ⟨t,ht⟩-f d ⟨t,ht⟩)-f' ⟨t,ht⟩)‖<=ε/3:=by
   rw[nSmE,aOp (eP _)];have he:exp (-(d*t))<=1:=eLo.mpr (by nlinarith [e.1,ht.1])
   have hq:‖(l-d)⁻¹•(f l ⟨t,ht⟩-f d ⟨t,ht⟩)-f' ⟨t,ht⟩‖<=ε/3:=(cmNc ((l-d)⁻¹•(f l-f d)-f') ⟨t,ht⟩).trans (a2 l hpos a9).le;exact (mLm he hq (nNn _) zL1).trans (by simp)
  have k:|exp (-(l*t))-exp (-(d*t))|<=δ*|l-d|:=by
   have hd:∀ u∈Icc (min l d) (max l d),HasDerivAt (λ x=>exp (-(x*t))) (-t*exp (-(u*t))) u:=by
    intro u _;have h1:=(Real.hasDerivAt_exp (-(u*t))).comp u (((hdI u).mul_const t).neg);exact h1.congr_deriv (by ring)
   have hb:∀ u∈Icc (min l d) (max l d),‖-t*exp (-(u*t))‖<=δ:=by
    intro u i;have d0:0<=u:=by linarith [lLl (lMn h.1 e.1) i.1]
    rw[rNa,aM,abs_neg,aOn ht.1,aOp (eP _)];have he:exp (-(u*t))<=1:=eLo.mpr (by nlinarith [ht.1])
    exact (mLm ht.2 he (eP _).le q.le).trans (by simp)
   have o:=cMvt (f:=λ x=>exp (-(x*t))) (f':=λ u=>-t*exp (-(u*t))) (s:=Icc (min l d) (max l d)) (λ u i=>(hd u i).hasDerivWithinAt) hb (cvI _ _) ⟨mnR _ _,lMr _ _⟩ ⟨mnL _ _,lMl _ _⟩
   simpa [rNa] using o
  have j:|(l-d)⁻¹*(exp (-(l*t))-exp (-(d*t)))+t*exp (-(d*t))|<=δ^2*|l-d|:=by
   let c:Q:=-t*exp (-(d*t))
   have hd:∀ u∈Icc (min l d) (max l d),HasDerivAt (λ x=>exp (-(x*t))-x*c) (-t*(exp (-(u*t))-exp (-(d*t)))) u:=by
    intro u _;have h1:=(Real.hasDerivAt_exp (-(u*t))).comp u (((hdI u).mul_const t).neg);have h2:=(hdI u).mul_const c;exact (h1.sub h2).congr_deriv (by dsimp only[c];ring)
   have hb:∀ u∈Icc (min l d) (max l d),‖-t*(exp (-(u*t))-exp (-(d*t)))‖<=δ^2*|l-d|:=by
    intro u i;have w:u∈Ioo (1/2:Q) 2:=⟨lLl (lMn h.1 e.1) i.1,lLt i.2 (max_lt h.2 e.2)⟩
    have c0:∀ v∈Icc (min u d) (max u d),HasDerivAt (λ x=>exp (-(x*t))) (-t*exp (-(v*t))) v:=by
     intro v _;have h1:=(Real.hasDerivAt_exp (-(v*t))).comp v (((hdI v).mul_const t).neg);exact h1.congr_deriv (by ring)
    have c1:∀ v∈Icc (min u d) (max u d),‖-t*exp (-(v*t))‖<=δ:=by
     intro v hv;have c9:0<=v:=by linarith [lLl (lMn w.1 e.1) hv.1]
     rw[rNa,aM,abs_neg,aOn ht.1,aOp (eP _)];have he:exp (-(v*t))<=1:=eLo.mpr (by nlinarith [ht.1])
     exact (mLm ht.2 he (eP _).le q.le).trans (by simp)
    have b2:=cMvt (f:=λ x=>exp (-(x*t))) (f':=λ v=>-t*exp (-(v*t))) (s:=Icc (min u d) (max u d)) (λ v hv=>(c0 v hv).hasDerivWithinAt) c1 (cvI _ _) ⟨mnR _ _,lMr _ _⟩ ⟨mnL _ _,lMl _ _⟩
    rw[rNa,rNa] at b2
    have b5:|u-d|<=|l-d|:=by
     rcases le_total l d with hle | hle
     · rw[min_eq_left hle,mxR hle] at i
       rw[abs_of_nonpos (by linarith [i.2]),abs_of_nonpos (by linarith)];linarith [i.1]
     · rw[min_eq_right hle,mxL hle] at i
       rw[aOn (by linarith [i.1]),aOn (by linarith)];linarith [i.2]
    rw[rNa,aM,abs_neg,aOn ht.1];have b0:|exp (-(u*t))-exp (-(d*t))|<=δ*|l-d|:=b2.trans (mNl b5 q.le)
    calc t*|exp (-(u*t))-exp (-(d*t))|<=δ*(δ*|l-d|):=mLm ht.2 b0 (aNn _) q.le
         _ = δ^2*|l-d|:=by ring
   have o:=cMvt (f:=λ x=>exp (-(x*t))-x*c) (f':=λ u=>-t*(exp (-(u*t))-exp (-(d*t)))) (s:=Icc (min l d) (max l d)) (λ u i=>(hd u i).hasDerivWithinAt) hb (cvI _ _) ⟨mnR _ _,lMr _ _⟩ ⟨mnL _ _,lMl _ _⟩
   have b8:(l-d)⁻¹*(exp (-(l*t))-exp (-(d*t)))+t*exp (-(d*t))=(l-d)⁻¹*((exp (-(l*t))-l*c)-(exp (-(d*t))-d*c)):=by dsimp only[c];field_simp[b6];ring
   rw[b8,aM,abs_inv,inv_mul_le_iff₀ hpos];rw[rNa,rNa] at o;nlinarith
  have h2:‖((l-d)⁻¹*(exp (-(l*t))-exp (-(d*t)))+t*exp (-(d*t)))•f d ⟨t,ht⟩‖<=δ^2*‖f d‖*|l-d|:=by
   rw[nSmE];have:=mLm j (cmNc (f d) ⟨t,ht⟩) (nNn _) (by positivity)
   linarith
  have h3:‖((exp (-(l*t))-exp (-(d*t)))*(l-d)⁻¹)•(f l ⟨t,ht⟩-f d ⟨t,ht⟩)‖<=δ*(‖f'‖+1)*|l-d|:=by
   rw[nSmE,aM,abs_inv];have hq:|exp (-(l*t))-exp (-(d*t))| * |l-d|⁻¹<=δ:=by rw[mul_inv_le_iff₀ hpos];exact k
   have b9:‖f l ⟨t,ht⟩-f d ⟨t,ht⟩‖<=(‖f'‖+1)*|l-d|:=(cmNc (f l-f d) ⟨t,ht⟩).trans (a0 l a7);have:=mLm hq b9 (nNn _) q.le;linarith
  have d3:δ^2*‖f d‖*|l-d|+δ*(‖f'‖+1)*|l-d|<=ε/3:=by
   have ha:(δ^2*‖f d‖+δ*(‖f'‖+1))*|l-d|<=M*|l-d|:=mNr (by dsimp only[M];linarith) (aNn _)
   have hb:M*|l-d| < M*(ε/(3*M)):=mLpL a8 hM;have hc:M*(ε/(3*M))=ε/3:=by field_simp[hM.ne']
   linarith
  exact (nAl _ _).trans ((aLa (nAl _ _) lRf).trans (by linarith))
 exact a1.trans_lt (by linarith)
def m0Cv {δ:Q} (U:C(Icc (0:Q) δ,CQ)) (e:C(Icc (0:Q) δ,H)):C(Icc (0:Q) δ,H):=⟨λ t=>mC0 (U t) (e t),by
  rw[mCf];intro d ε w;let K:Q:=‖U‖+‖e‖+1;have v:0< K:=by dsimp only[K];positivity
  obtain ⟨k,i,m⟩:=mCf.mp U.continuous d (ε/(2*K)) (by positivity)
  obtain ⟨j,h,l⟩:=mCf.mp e.continuous d (ε/(2*K)) (by positivity)
  refine ⟨min k j,lMn i h,λ t ht=>?_⟩
  rw[dEn];have h1:‖U t-U d‖< ε/(2*K):=by simpa [dEn] using m t (ht.trans_le (mnL _ _))
  have h2:‖e t-e d‖< ε/(2*K):=by simpa [dEn] using l t (ht.trans_le (mnR _ _))
  have r:mC0 (U t) (e t)-mC0 (U d) (e d)=mC0 (U t-U d) (e t)+mC0 (U d) (e t-e d):=by rw[vb,qm];abel
  rw[r];have o:‖e t‖<=K:=(cmNc e t).trans (by dsimp only[K];linarith [nNn U])
  have u:‖U d‖<=K:=(cmNc U d).trans (by dsimp only[K];linarith [nNn e])
  have q:K*(ε/(2*K))=ε/2:=by field_simp[v.ne']
  have hA:=(jp (U t-U d) (e t)).trans (mNl o (nNn _));have hB:=(jp (U d) (e t-e d)).trans (mNr u (nNn _));have a0:‖U t-U d‖*K< ε/2:=by nlinarith [mLpR h1 v]
  have z:K*‖e t-e d‖< ε/2:=by nlinarith [mLpL h2 v]
  exact (nAl _ _).trans_lt (by linarith)⟩
def mBCv {δ:Q} (h e:C(Icc (0:Q) δ,H)):C(Icc (0:Q) δ,H):=⟨λ t=>mB (h t) (e t),by
  rw[mCf];intro d ε a1;let K:Q:=‖h‖+‖e‖+1;have u:0< K:=by dsimp only[K];positivity
  obtain ⟨l,j,o⟩:=mCf.mp h.continuous d (ε/(2*K)) (by positivity)
  obtain ⟨k,i,m⟩:=mCf.mp e.continuous d (ε/(2*K)) (by positivity)
  refine ⟨min l k,lMn j i,λ t ht=>?_⟩
  rw[dEn];have h1:‖h t-h d‖< ε/(2*K):=by simpa [dEn] using o t (ht.trans_le (mnL _ _))
  have h2:‖e t-e d‖< ε/(2*K):=by simpa [dEn] using m t (ht.trans_le (mnR _ _))
  have w:mB (h t) (e t)-mB (h d) (e d)=mB (h t-h d) (e t)+mB (h d) (e t-e d):=by rw[z20,vf];abel
  rw[w];have q:‖e t‖<=K:=(cmNc e t).trans (by dsimp only[K];linarith [nNn h])
  have r:‖h d‖<=K:=(cmNc h d).trans (by dsimp only[K];linarith [nNn e])
  have v:K*(ε/(2*K))=ε/2:=by field_simp[u.ne']
  have hA:‖mB (h t-h d) (e t)‖<=‖h t-h d‖*K:=(k6 (h t-h d) (e t)).trans (by
    have a0:=mNl q (nNn (h t-h d));have z:0<=‖h t-h d‖*K:=mL0 (nNn _) u.le
    linarith)
  have hB:‖mB (h d) (e t-e d)‖<=K*‖e t-e d‖:=(k6 (h d) (e t-e d)).trans (by
    have a0:=mNr r (nNn (e t-e d));have z:0<=K*‖e t-e d‖:=mL0 u.le (nNn _)
    linarith)
  have a3:‖h t-h d‖*K< ε/2:=by nlinarith [mLpR h1 u]
  have a2:K*‖e t-e d‖< ε/2:=by nlinarith [mLpL h2 u]
  exact (nAl _ _).trans_lt (by linarith)⟩
lemma z38 {δ:Q} (e d:C(Icc (0:Q) δ,CQ)) (h:C(Icc (0:Q) δ,H)):m0Cv (e+d) h=m0Cv e h+m0Cv d h:=by apply cmEx;intro t;exact y55 (e t) (d t) (h t)
lemma kq {δ:Q} (U:C(Icc (0:Q) δ,CQ)) (e d:C(Icc (0:Q) δ,H)):m0Cv U (e+d)=m0Cv U e+m0Cv U d:=by apply cmEx;intro t;exact y28 (U t) (e t) (d t)
lemma w3 {δ:Q} (e d:C(Icc (0:Q) δ,CQ)) (h:C(Icc (0:Q) δ,H)):m0Cv (e-d) h=m0Cv e h-m0Cv d h:=by apply cmEx;intro t;exact vb (e t) (d t) (h t)
lemma yq {δ:Q} (U:C(Icc (0:Q) δ,CQ)) (e d:C(Icc (0:Q) δ,H)):m0Cv U (e-d)=m0Cv U e-m0Cv U d:=by apply cmEx;intro t;exact qm (U t) (e t) (d t)
lemma q1 {δ:Q} (c:Q) (U:C(Icc (0:Q) δ,CQ)) (d:C(Icc (0:Q) δ,H)):m0Cv (c•U) d=c•m0Cv U d:=by apply cmEx;intro t;exact y38 c (U t) (d t)
lemma vz {δ:Q} (c:Q) (U:C(Icc (0:Q) δ,CQ)) (d:C(Icc (0:Q) δ,H)):m0Cv U (c•d)=c•m0Cv U d:=by apply cmEx;intro t;exact z96 c (U t) (d t)
lemma yd {δ:Q} (U:C(Icc (0:Q) δ,CQ)) (d:C(Icc (0:Q) δ,H)):‖m0Cv U d‖<=‖U‖*‖d‖:=by
 rw[cmNl _ (by positivity)]
 intro t;exact (jp (U t) (d t)).trans
  (mLm (cmNc U t) (cmNc d t)
   (nNn (d t)) (nNn U))
lemma qu {δ:Q} (e d h:C(Icc (0:Q) δ,H)):mBCv (e+d) h=mBCv e h+mBCv d h:=by apply cmEx;intro t;exact j80 (e t) (d t) (h t)
lemma k2 {δ:Q} (h e d:C(Icc (0:Q) δ,H)):mBCv h (e+d)=mBCv h e+mBCv h d:=by apply cmEx;intro t;exact j70 (h t) (e t) (d t)
lemma z37 {δ:Q} (c:Q) (e d:C(Icc (0:Q) δ,H)):mBCv (c•e) d=c•mBCv e d:=by apply cmEx;intro t;exact j67 c (e t) (d t)
lemma z26 {δ:Q} (c:Q) (e d:C(Icc (0:Q) δ,H)):mBCv e (c•d)=c•mBCv e d:=by apply cmEx;intro t;exact j58 c (e t) (d t)
lemma yz {δ:Q} (e d:C(Icc (0:Q) δ,H)):‖mBCv e d‖<=(1/2)*‖e‖*‖d‖:=by
 rw[cmNl _ (by positivity)]
 intro t;change ‖mB (e t) (d t)‖<=(1/2)*‖e‖*‖d‖;have k:=k6 (e t) (d t);have j:=mLm (cmNc e t) (cmNc d t) (nNn (d t)) (nNn e);have i:(1/2)*‖e t‖*‖d t‖=(1/2)*(‖e t‖*‖d t‖):=by ring
 have h:(1/2)*‖e‖*‖d‖=(1/2)*(‖e‖*‖d‖):=by ring
 linarith
lemma jk {δ:Q} {U:Q->C(Icc (0:Q) δ,CQ)} {i:C(Icc (0:Q) δ,CQ)} {e:Q->C(Icc (0:Q) δ,H)} {h:C(Icc (0:Q) δ,H)} {d:Q} (hU:HND U i d) (a9:HND e h d):HND (λ l=>m0Cv (U l) (e l)) (m0Cv i (e d)+m0Cv (U d) h) d:=by
 obtain ⟨t,u,j⟩:=a9.iL;obtain ⟨a8,a3,r⟩:=hU.iL;let M:Q:=(‖U d‖+‖e d‖+‖i‖+‖h‖+2)^2+1;have hM:0< M:=by dsimp only[M];positivity
 intro ε c5;obtain ⟨m,q,z⟩:=hU (ε/(3*M)) (by positivity)
 obtain ⟨k,o,w⟩:=a9 (ε/(3*M)) (by positivity)
 let ρ:Q:=min (min m k) (min (min a8 t) (ε/(3*M)));refine ⟨ρ,lMn (lMn q o) (lMn (lMn a3 u) (by positivity)),λ l hpos hlt=>?_⟩
 have a7:|l-d| < m:=(hlt.trans_le (mnL _ _)).trans_le (mnL _ _);have a6:|l-d| < k:=(hlt.trans_le (mnL _ _)).trans_le (mnR _ _);have a5:|l-d| < a8:=((hlt.trans_le (mnR _ _)).trans_le (mnL _ _)).trans_le (mnL _ _);have v:|l-d| < t:=((hlt.trans_le (mnR _ _)).trans_le (mnL _ _)).trans_le (mnR _ _);have a4:|l-d| < ε/(3*M):=(hlt.trans_le (mnR _ _)).trans_le (mnR _ _)
 have b6:(l-d)⁻¹•(m0Cv (U l) (e l)-m0Cv (U d) (e d))-(m0Cv i (e d)+m0Cv (U d) h)=m0Cv ((l-d)⁻¹•(U l-U d)-i) (e d)+m0Cv (U d) ((l-d)⁻¹•(e l-e d)-h)+m0Cv ((l-d)⁻¹•(U l-U d)) (e l-e d):=by
  have b4:m0Cv (U l) (e l)-m0Cv (U d) (e d)=m0Cv (U l-U d) (e d)+m0Cv (U d) (e l-e d)+m0Cv (U l-U d) (e l-e d):=by rw[w3,yq,w3,yq,yq];abel
  rw[b4,sAd,sAd,<-q1,<-vz,<-q1];simp only[w3,yq];abel
 rw[b6];have b3:M*(ε/(3*M))=ε/3:=by field_simp[hM.ne']
 have b0:0<=‖U d‖:=nNn (U d);have a0:0<=‖e d‖:=nNn (e d);have b1:0<=‖i‖:=nNn i;have a1:0<=‖h‖:=nNn h
 have c0:‖m0Cv ((l-d)⁻¹•(U l-U d)-i) (e d)‖< ε/3:=by
  have h1:=yd ((l-d)⁻¹•(U l-U d)-i) (e d);have h2:‖e d‖<=M:=by dsimp only[M];nlinarith
  have h3:‖(l-d)⁻¹•(U l-U d)-i‖*‖e d‖<=‖(l-d)⁻¹•(U l-U d)-i‖*M:=mNl h2 (nNn ((l-d)⁻¹•(U l-U d)-i));have h4:=mLpR (z l hpos a7) hM;linarith
 have b9:‖m0Cv (U d) ((l-d)⁻¹•(e l-e d)-h)‖< ε/3:=by
  have h1:=yd (U d) ((l-d)⁻¹•(e l-e d)-h);have h2:‖U d‖<=M:=by dsimp only[M];nlinarith
  have h3:‖U d‖*‖(l-d)⁻¹•(e l-e d)-h‖<=M*‖(l-d)⁻¹•(e l-e d)-h‖:=mNr h2 (nNn ((l-d)⁻¹•(e l-e d)-h));have h4:=mLpL (w l hpos a6) hM;linarith
 have b8:‖m0Cv ((l-d)⁻¹•(U l-U d)) (e l-e d)‖< ε/3:=by
  have h1:=yd ((l-d)⁻¹•(U l-U d)) (e l-e d)
  have b7:‖(l-d)⁻¹•(U l-U d)‖<=‖i‖+1:=by
   have b5:‖(l-d)⁻¹•(U l-U d)‖=|(l-d)⁻¹| * ‖U l-U d‖:=nSmE (E:=C(Icc (0:Q) δ,CQ)) (l-d)⁻¹ (U l-U d);rw[b5,abs_inv,inv_mul_le_iff₀ hpos];exact (r l a5).trans (by linarith)
  have a2:‖e l-e d‖<=(‖h‖+1)*|l-d|:=j l v;have h2:‖(l-d)⁻¹•(U l-U d)‖*‖e l-e d‖<=(‖i‖+1)*((‖h‖+1)*|l-d|):=mLm b7 a2 (nNn (e l-e d)) (by positivity)
  have h3:(‖i‖+1)*(‖h‖+1)<=M:=by dsimp only[M];nlinarith
  have h4:=mNr h3 (aNn (l-d));have h5:=mLpL a4 hM;linarith
 exact (nAl _ _).trans_lt (add_lt_add ((nAl _ _).trans_lt (add_lt_add c0 b9)) b8) |>.trans_eq (by ring)
lemma js {δ:Q} {m:Q->C(Icc (0:Q) δ,H)} {h:C(Icc (0:Q) δ,H)} {k:Q->C(Icc (0:Q) δ,H)} {e:C(Icc (0:Q) δ,H)} {d:Q} (j:HND m h d) (i:HND k e d):HND (λ l=>mBCv (m l) (k l)) (mBCv h (k d)+mBCv (m d) e) d:=HND.bilin mBCv qu k2 z37 z26 (by norm_num) yz j i
def j35 (τ:Q):H →L[Q] H:=(gen3 τ).restrictScalars Q
lemma wr {τ:Q} (d:0< τ):HasDerivAt kw (-q3 τ) τ:=by
 have h:=rHL.hasFDerivAt.comp_hasDerivAt τ (zs d);exact h.congr_deriv (mNg rHL (gen S τ))
lemma q5 {τ:Q} (d:0< τ):HasDerivAt q3 (-wp τ) τ:=by
 have h:=rHL.hasFDerivAt.comp_hasDerivAt τ (j8 d);exact h.congr_deriv (mNg rHL (gen2 τ))
lemma vr {τ:Q} (d:0< τ):HasDerivAt wp (-j35 τ) τ:=by
 have h:=rHL.hasFDerivAt.comp_hasDerivAt τ (kh d);exact h.congr_deriv (mNg rHL (gen3 τ))
def z12 (τ:Q):H →L[Q] H:=-(exp (-τ)•(kw τ+q3 τ))
def z10 (τ:Q):H →L[Q] H:=τ•z12 τ
def v4 (τ:Q):H →L[Q] H:=exp (-τ)•((τ-1)•kw τ+(2*τ-1)•q3 τ+τ•wp τ)
lemma q2 {τ:Q} (d:0< τ):HasDerivAt oEH (z12 τ) τ:=by
 have e:HasDerivAt (λ x:Q=>exp (-x)) (-exp (-τ)) τ:=by simpa using (hdI τ).neg.exp
 refine (e.smul (wr d)).congr_deriv ?_;dsimp only[z12];rw[neg_smul,smul_neg,sAd];abel
lemma w9:ContinuousOn z12 (Ioi 0):=by
 have e:ContinuousOn kw (Ioi 0):=λ _ hτ=>(wr hτ).continuousAt.continuousWithinAt
 have d:ContinuousOn q3 (Ioi 0):=λ _ hτ=>(q5 hτ).continuousAt.continuousWithinAt
 exact ((coExp.comp continuous_neg).continuousOn.smul (e.add d)).neg
lemma jz:ContinuousOn z10 (Ioi 0):=coI.smul w9
lemma qv {τ:Q} (_hτ:0<=τ):exp (-τ)*τ<=1:=by
 rw[eNg,inv_mul_le_iff₀ (eP τ),mO];linarith [Real.add_one_le_exp τ]
lemma y22 {τ:Q} (d:0<=τ):exp (-τ)*τ^2<=4:=by
 have h:=qv (show 0<=τ/2 by linarith)
 have i:(exp (-(τ/2))*(τ/2))^2<=1^2:=pL0 (by positivity) h 2
 have e:(exp (-(τ/2))*(τ/2))^2=exp (-τ)*τ^2/4:=by rw[mP,<-Real.exp_nat_mul];ring_nf
 linarith
lemma kd {τ:Q} (d:0< τ):‖z10 τ‖<=2*(1+1/√τ):=by
 dsimp only[z10,z12];rw[smul_neg,norm_neg,sSm,nSm,rNa,aOp (mPs d (eP (-τ)))];have l:‖kw τ‖<=1:=by dsimp only[kw];rw[clmNr];exact j2 S d.le
 have k:‖q3 τ‖<=1/τ:=by dsimp only[q3];rw[clmNr];exact ResolventHeat.norm_gen_le S d
 have e:‖kw τ+q3 τ‖<=1+1/τ:=(nAl _ _).trans (aLa l k);have m:=mNl e (mPs d (eP (-τ))).le;have h:τ*exp (-τ)*(1+1/τ)=exp (-τ)*τ+exp (-τ):=by field_simp[d.ne']
 have j:exp (-τ)<=1:=eLo.mpr (by linarith)
 have i:exp (-τ)*τ<=1:=qv d.le;nlinarith [show 0<=1/√τ by positivity]
lemma y43 {τ:Q} (d:0< τ):HasDerivAt z10 (v4 τ) τ:=by
 have e:z10=λ x=>(-(x*exp (-x)))•(kw x+q3 x):=by funext x;dsimp only[z10,z12];rw[smul_neg,neg_smul,sSm]
 rw[e]
 have i:HasDerivAt (λ x:Q=>-(x*exp (-x))) (exp (-τ)*(τ-1)) τ:=by
  have l:=((hdI τ).mul (by simpa using (hdI τ).neg.exp:HasDerivAt (λ x:Q=>exp (-x)) (-exp (-τ)) τ)).neg
  exact l.congr_deriv (by simp only[id_eq];ring)
 have h:HasDerivAt (λ x=>kw x+q3 x) (-q3 τ+-wp τ) τ:=(wr d).add (q5 d)
 refine (i.smul h).congr_deriv ?_;dsimp only[v4];refine ContinuousLinearMap.ext λ u=>?_
 change (-(τ*exp (-τ)))•(-(q3 τ) u+-(wp τ) u)+(exp (-τ)*(τ-1))•((kw τ) u+(q3 τ) u)=exp (-τ)•(((τ-1)•(kw τ) u+(2*τ-1)•(q3 τ) u)+τ•(wp τ) u);rw[sAd,sAd,sAd,sAd,neg_smul,neg_smul,smul_neg,smul_neg,neg_neg,neg_neg,sSm,sSm,sSm];have k:exp (-τ)*(τ-1)+τ*exp (-τ)=exp (-τ)*(2*τ-1):=by ring
 have j:τ*exp (-τ)=exp (-τ)*τ:=mul_comm _ _
 calc (τ*exp (-τ))•(q3 τ) u+(τ*exp (-τ))•(wp τ) u +
        ((exp (-τ)*(τ-1))•(kw τ) u+(exp (-τ)*(τ-1))•(q3 τ) u)
      =(exp (-τ)*(τ-1))•(kw τ) u+((exp (-τ)*(τ-1)+τ*exp (-τ))•(q3 τ) u)+(τ*exp (-τ))•(wp τ) u:=by rw[add_smul];abel
      _ = (exp (-τ)*(τ-1))•(kw τ) u+(exp (-τ)*(2*τ-1))•(q3 τ) u+(exp (-τ)*τ)•(wp τ) u:=by rw[k,j]
lemma qf:ContinuousOn v4 (Ioi 0):=(coExp.comp continuous_neg).continuousOn.smul (((coI.sub coC).smul (λ _ hτ=>(wr hτ).continuousAt.continuousWithinAt)).add (((coC.mul coI).sub coC).smul (λ _ hτ=>(q5 hτ).continuousAt.continuousWithinAt)) |>.add (coI.smul (λ _ hτ=>(vr hτ).continuousAt.continuousWithinAt)))
lemma z87 {τ:Q} (d:0< τ):‖τ•v4 τ‖<=12*(1+1/√τ):=by
 dsimp only[v4];rw[sSm,sAd,sAd,sSm,sSm,sSm];have r:‖kw τ‖<=1:=by dsimp only[kw];rw[clmNr];exact j2 S d.le
 have q:‖q3 τ‖<=1/τ:=by dsimp only[q3];rw[clmNr];exact ResolventHeat.norm_gen_le S d
 have o:‖wp τ‖<=4/τ^2:=by dsimp only[wp];rw[clmNr];exact y23 d
 have m:exp (-τ)<=1:=eLo.mpr (by linarith)
 have l:exp (-τ)*τ<=1:=qv d.le;have k:exp (-τ)*τ^2<=4:=y22 d.le
 have u:‖(τ*exp (-τ)*(τ-1))•kw τ‖<=5:=by
  rw[nSm,rNa,aM,aOp (mPs d (eP (-τ)))];have h:|τ-1|<=τ+1:=by rw[abs_le];constructor <;> linarith
  have j:τ*exp (-τ)*|τ-1|<=exp (-τ)*τ^2+exp (-τ)*τ:=by
   have:=mNl h (mPs d (eP (-τ))).le;linarith
  exact (mLm (by linarith:τ*exp (-τ)*|τ-1|<=5) r (nNn _) (by positivity)).trans (by norm_num)
 have t:‖(τ*exp (-τ)*(2*τ-1))•q3 τ‖<=3:=by
  rw[nSm,rNa,aM,aOp (mPs d (eP (-τ)))];have h:|2*τ-1|<=2*τ+1:=by rw[abs_le];constructor <;> linarith
  have e:=mLm (mNl h (mPs d (eP (-τ))).le) q (nNn _) (by positivity)
  have i:τ*exp (-τ)*(2*τ+1)*(1/τ)=2*(exp (-τ)*τ)+exp (-τ):=by field_simp[d.ne']
  linarith
 have hC:‖(τ*exp (-τ)*τ)•wp τ‖<=4:=by
  rw[nSm,rNa,aOp (by positivity)]
  have e:=mNl o (by positivity:0<=τ*exp (-τ)*τ)
  have i:τ*exp (-τ)*τ*(4/τ^2)=4*exp (-τ):=by field_simp[d.ne']
  linarith
 exact ((nAl _ _).trans (aLa (nAl _ _) lRf)).trans (by nlinarith [show 0<=1/√τ by positivity])
lemma ky {Y:Type*} [NACG Y] [NS Q Y] {f:Q->H →L[Q] Y} {f':H →L[Q] Y} {d:Q} (h:HND f f' d):HasDerivAt f f' d:=by
 rw[hdTs,mTn];intro ε i;obtain ⟨j,e,k⟩:=h ε i;rw[evN,mEn];refine ⟨j,e,λ t ht hne=>?_⟩
 rw[rDe] at ht;rw[dEn,slM];exact k t (abs_pos.mpr (sub_ne_zero.mpr hne)) ht
lemma z29 (A:H →L[Q] H):‖zx A‖<=(1/2)*‖A‖:=by
 refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) λ f=>?_
 change ‖rCLM (A f)‖<=(1/2)*‖A‖*‖f‖;have d:‖rCLM‖<=1/2:=LinearMap.mkContinuous_norm_le _ (by positivity) _
 calc ‖rCLM (A f)‖<=‖rCLM‖*‖A f‖:=rCLM.le_opNorm (A f)
      _<=(1/2)*(‖A‖*‖f‖):=mLm d (A.le_opNorm f) (nNn _) (by positivity)
      _ = (1/2)*‖A‖*‖f‖:=by ring
def y10 (τ:Q):H →L[Q] CQ:=-zx (wp τ)
def y11 (τ:Q):H →L[Q] CQ:=τ•y10 τ
def z11 (τ:Q):H →L[Q] CQ:=-zx (wp τ)+τ•zx (j35 τ)
lemma k3 {τ:Q} (e:0< τ):HasDerivAt oRG (y10 τ) τ:=by
 have h:oRG=λ x=>zx (q3 x):=by funext x;exact ContinuousLinearMap.ext λ _=>rfl
 rw[h];have d:HND (λ x=>zx (q3 x)) (zx (-wp τ)) τ:=HND.cL zx (λ _ _=>mAd zx _ _) (λ _ _=>mSm zx _ _) (by positivity:(0:Q)<=1/2) z29 (y9 (q5 e))
 rw[mNg] at d;exact ky d
lemma yt:ContinuousOn y10 (Ioi 0):=(zx.continuous.continuousOn.comp (λ _ hτ=>(vr hτ).continuousAt.continuousWithinAt) (λ _ _=>mem_univ _)).neg
lemma yv:ContinuousOn y11 (Ioi 0):=coI.smul yt
lemma j9 {τ:Q} (d:0< τ):‖y11 τ‖<=3*(1+1/√τ):=by
 refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) λ f=>?_
 have e:y11 τ f=-rCLM (τ•gen2 τ f):=by
  dsimp only[y11,y10,zx,wp];change τ•(-(rCLM (gen2 τ f)))=-(rCLM (τ•gen2 τ f));rw[smul_neg,<-rCLM.map_smul]
 rw[e,norm_neg];exact vv d f
lemma y47 {τ:Q} (d:0< τ):HasDerivAt y11 (z11 τ) τ:=by
 have h:HND y10 (zx (j35 τ)) τ:=by
  have i:HND (λ x=>zx (wp x)) (zx (-j35 τ)) τ:=HND.cL zx (λ _ _=>mAd zx _ _) (λ _ _=>mSm zx _ _) (by positivity:(0:Q)<=1/2) z29 (y9 (vr d))
  have e:=i.neg;rw[mNg,neg_neg] at e;exact e
 exact ky h.id_smul
lemma v2:ContinuousOn z11 (Ioi 0):=by
 have h:ContinuousOn j35 (Ioi 0):=by
  have d:ContinuousOn gen3 (Ioi 0):=by
   have e:ContinuousOn (λ x:Q=>gen S (x/3)) (Ioi 0):=λ τ hτ=>(ContinuousAt.comp (g:=gen S) (f:=λ x:Q=>x/3) (j8 (show (0:Q)< τ/3 by linarith [show (0:Q)< τ from hτ])).continuousAt (cAt.div_const (3:Q))).continuousWithinAt
   exact (e.mul e).mul e
  exact rHL.continuous.continuousOn.comp d (λ _ _=>mem_univ _)
 exact yt.add (coI.smul (zx.continuous.continuousOn.comp h (λ _ _=>mem_univ _)))
lemma y16 {τ:Q} (d:0< τ):‖τ•z11 τ‖<=21*(1+1/√τ):=by
 refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) λ f=>?_
 have e:(τ•z11 τ) f=-rCLM (τ•gen2 τ f)+rCLM ((τ^2)•gen3 τ f):=by
  dsimp only[z11,zx,wp,j35];change τ•(-rCLM (gen2 τ f)+τ•rCLM (gen3 τ f))=_;rw[sAd,smul_neg,sSm,<-sq,<-rCLM.map_smul,<-rCLM.map_smul]
 rw[e];have i:=vv d f;have h:=y24 d f;exact (nAl _ _).trans (by rw[norm_neg];linarith)
def vn (τ:Q):H →L[Q] H:=-(B*gen2 τ).restrictScalars Q
def y71 (τ:Q):H →L[Q] H:=τ•vn τ
def z31 (τ:Q):H →L[Q] H:=-(B*gen2 τ).restrictScalars Q+τ•(B*gen3 τ).restrictScalars Q
lemma ks {τ:Q} (d:0< τ):HasDerivAt oBG (vn τ) τ:=by
 let L:(H →L[Z] H) →L[Q] (H →L[Q] H):=rHL.comp (ContinuousLinearMap.mul Q (H →L[Z] H) B);have e:oBG=λ x=>L (gen S x):=by funext x;exact ContinuousLinearMap.ext λ _=>rfl
 rw[e];refine (L.hasFDerivAt.comp_hasDerivAt τ (j8 d)).congr_deriv ?_;dsimp only[L,vn];refine ContinuousLinearMap.ext λ f=>?_
 change B ((-gen2 τ) f)=-B (gen2 τ f);simp
lemma j5:ContinuousOn vn (Ioi 0):=by
 let L:(H →L[Z] H) →L[Q] (H →L[Q] H):=rHL.comp (ContinuousLinearMap.mul Q (H →L[Z] H) B);have d:vn=λ x=>-L (gen2 x):=by funext x;exact ContinuousLinearMap.ext λ _=>rfl
 rw[d];exact (L.continuous.continuousOn.comp (λ _ hτ=>(kh hτ).continuousAt.continuousWithinAt) (λ _ _=>mem_univ _)).neg
lemma j3:ContinuousOn y71 (Ioi 0):=coI.smul j5
lemma jf {τ:Q} (d:0< τ):‖y71 τ‖<=3*(1+1/√τ):=by
 dsimp only[y71,vn];rw[smul_neg,norm_neg,nSm,rNa,aOp d,clmNr];have i:=y90 d;have h:τ*(2*√2/(τ*√τ))=2*√2*(1/√τ):=by field_simp[d.ne']
 have e:2*√2<=3:=by nlinarith [sqS zero_le_two,sNn 2]
 have j:=mNl i d.le;nlinarith [show 0<=1/√τ by positivity]
lemma y99 {τ:Q} (d:0< τ):HasDerivAt y71 (z31 τ) τ:=by
 let L:(H →L[Z] H) →L[Q] (H →L[Q] H):=rHL.comp (ContinuousLinearMap.mul Q (H →L[Z] H) B)
 have h:HasDerivAt vn (L (gen3 τ)) τ:=by
  have e:vn=λ x=>-L (gen2 x):=by funext x;exact ContinuousLinearMap.ext λ _=>rfl
  rw[e];refine ((L.hasFDerivAt.comp_hasDerivAt τ (kh d)).neg).congr_deriv ?_;refine ContinuousLinearMap.ext λ f=>?_
  change -B ((-gen3 τ) f)=B (gen3 τ f);simp
 refine ((hdI τ).smul h).congr_deriv ?_;dsimp only[z31,vn,L];rw[oSm];refine ContinuousLinearMap.ext λ f=>?_
 change τ•B (gen3 τ f)+-(B (gen2 τ f))=-(B (gen2 τ f))+τ•B (gen3 τ f);abel
lemma vw:ContinuousOn z31 (Ioi 0):=by
 let L:(H →L[Z] H) →L[Q] (H →L[Q] H):=rHL.comp (ContinuousLinearMap.mul Q (H →L[Z] H) B)
 have d:ContinuousOn gen3 (Ioi 0):=by
  have e:ContinuousOn (λ x:Q=>gen S (x/3)) (Ioi 0):=λ τ hτ=>(ContinuousAt.comp (g:=gen S) (f:=λ x:Q=>x/3) (j8 (show (0:Q)< τ/3 by linarith [show (0:Q)< τ from hτ])).continuousAt (cAt.div_const (3:Q))).continuousWithinAt
  exact (e.mul e).mul e
 have h:z31=λ x=>vn x+x•L (gen3 x):=by funext x;exact ContinuousLinearMap.ext λ _=>rfl
 rw[h];exact j5.add (coI.smul (L.continuous.continuousOn.comp d (λ _ _=>mem_univ _)))
lemma y52 {τ:Q} (d:0< τ):‖τ•z31 τ‖<=19*(1+1/√τ):=by
 have e:τ•z31 τ=y71 τ+(τ^2)•(B*gen3 τ).restrictScalars Q:=by dsimp only[z31,y71,vn];rw[sAd,sSm,<-sq]
 rw[e];have m:=jf d
 have l:‖(τ^2)•(B*gen3 τ).restrictScalars Q‖<=16*(1+1/√τ):=by
  rw[nSm,rNa,aOp (sqP d),clmNr];have j:=y91 d;have h:τ^2*(9*√3/(τ^2*√τ))=9*√3*(1/√τ):=by field_simp[d.ne']
  have i:9*√3<=16:=by nlinarith [sqS (by norm_num:(0:Q)<=3),sNn 3]
  have k:=mNl j (sqN τ);nlinarith [show 0<=1/√τ by positivity]
 exact (nAl _ _).trans (by linarith)
lemma zu {δ:Q} {X Y:Type*} [NACG X] [NS Q X] [NACG Y] [NS Q Y] (T:X →L[Q] Y) {f:Q->C(Icc (0:Q) δ,X)} {f':C(Icc (0:Q) δ,X)} {d:Q} (m:HND f f' d):HND (λ l=>cCLM T (f l)) (cCLM T f') d:=by
 intro ε j;obtain ⟨k,i,o⟩:=m (ε/(‖T‖+1)) (by positivity)
 refine ⟨k,i,λ l hpos hlt=>?_⟩
 have q:=o l hpos hlt
 have h:‖(l-d)⁻¹•(cCLM T (f l)-cCLM T (f d))-cCLM T f'‖<=‖T‖*‖(l-d)⁻¹•(f l-f d)-f'‖:=by
  rw[cmNl _ (by positivity)]
  intro t;change ‖(l-d)⁻¹•(T (f l t)-T (f d t))-T (f' t)‖<=_;rw[<-mSb,<-mSm,<-mSb];exact (T.le_opNorm _).trans (mNl (cmNc ((l-d)⁻¹•(f l-f d)-f') t) (nNn T))
 have e:0< ‖T‖+1:=by positivity
 have v:‖T‖*‖(l-d)⁻¹•(f l-f d)-f'‖<=(‖T‖+1)*‖(l-d)⁻¹•(f l-f d)-f'‖:=mNr (by linarith) (nNn _)
 have u:=mLpL q e;have r:(‖T‖+1)*(ε/(‖T‖+1))=ε:=by field_simp[e.ne']
 linarith
lemma z23 {δ:Q} {X Y:Type*} [NACG X] [NS Q X] [NACG Y] [NS Q Y] (T:X →L[Q] Y) (f g:C(Icc (0:Q) δ,X)):cCLM T (f+g)=cCLM T f+cCLM T g:=by apply cmEx;intro t;exact mAd T (f t) (g t)
lemma j17 {δ:Q} {X Y:Type*} [NACG X] [NS Q X] [NACG Y] [NS Q Y] (T:X →L[Q] Y) (c:Q) (f:C(Icc (0:Q) δ,X)):cCLM T (c•f)=c•cCLM T f:=by apply cmEx;intro t;exact mSm T c (f t)
lemma y98 {δ:Q} (e d h:C(Icc (0:Q) δ,H)):mBCv (e-d) h=mBCv e h-mBCv d h:=by apply cmEx;intro t;exact z20 (e t) (d t) (h t)
lemma q9 {δ:Q} (h e d:C(Icc (0:Q) δ,H)):mBCv h (e-d)=mBCv h e-mBCv h d:=by apply cmEx;intro t;exact vf (h t) (e t) (d t)
lemma q8 {δ:Q} (j:0< δ) {Y:Type*} [NACG Y] [NS Q Y] {f:Q->C(Icc (0:Q) δ,Y)} {f':C(Icc (0:Q) δ,Y)} {d:Q} (o:HND f f' d):HND (λ l=>j81 (f l)) (j81 f') d:=by
 intro ε k;obtain ⟨m,i,q⟩:=o (ε/(δ+1)) (by positivity)
 refine ⟨m,i,λ l hpos hlt=>?_⟩
 have r:=q l hpos hlt
 have h:‖(l-d)⁻¹•(j81 (f l)-j81 (f d))-j81 f'‖<=δ*‖(l-d)⁻¹•(f l-f d)-f'‖:=by
  rw[cmNl _ (by positivity)]
  intro ⟨t,ht⟩;change ‖(l-d)⁻¹•(t•f l ⟨t,ht⟩-t•f d ⟨t,ht⟩)-t•f' ⟨t,ht⟩‖<=_;rw[<-sSb,smul_comm,<-sSb,nSmE,aOn ht.1];exact mLm ht.2 (cmNc ((l-d)⁻¹•(f l-f d)-f') ⟨t,ht⟩) (nNn _) j.le
 have e:0< δ+1:=by positivity
 have w:δ*‖(l-d)⁻¹•(f l-f d)-f'‖<=(δ+1)*‖(l-d)⁻¹•(f l-f d)-f'‖:=mNr (by linarith) (nNn _)
 have v:=mLpL r e;have u:(δ+1)*(ε/(δ+1))=ε:=by field_simp[e.ne']
 linarith
lemma yg {δ:Q} {Y:Type*} [NACG Y] [NS Q Y] {f:Q->C(Icc (0:Q) δ,Y)} {f':C(Icc (0:Q) δ,Y)} {d:Q} (i:HND f f' d) (t:Icc (0:Q) δ):HND (λ l=>f l t) (f' t) d:=λ ε hε=>by
 obtain ⟨h,e,j⟩:=i ε hε;exact ⟨h,e,λ l hpos hlt=>(cmNc ((l-d)⁻¹•(f l-f d)-f') t).trans_lt (j l hpos hlt)⟩
lemma y40 {u:Q->CQ} {h:CQ} {d:Q} (j:HND u h d) (q:Q1):HND (λ t=>u t q) (h q) d:=λ ε hε=>by
 obtain ⟨i,e,k⟩:=j ε hε;exact ⟨i,e,λ t hpos hlt=>(cmNc ((t-d)⁻¹•(u t-u d)-h) q).trans_lt (k t hpos hlt)⟩
def ku (τ:Q):Q:=exp (-τ)
def z50 (τ:Q):Q:=-ku τ
def j60 (τ:Q):Q:=τ*z50 τ
def j66 (τ:Q):Q:=(τ-1)*exp (-τ)
lemma zg:Continuous ku:=coExp.comp continuous_neg
lemma we:Continuous z50:=zg.neg
lemma wv (τ:Q):HasDerivAt ku (z50 τ) τ:=by
 have h:=(Real.hasDerivAt_exp (-τ)).comp τ (hdI τ).neg;exact h.congr_deriv (by dsimp only[z50,ku];ring)
lemma qt:Continuous j60:=cId.mul we
lemma y76:Continuous j66:=(cId.sub cCn).mul (coExp.comp continuous_neg)
lemma y89 (τ:Q):HasDerivAt j60 (j66 τ) τ:=by
 have e:HasDerivAt z50 (ku τ) τ:=by
  have h:=(wv τ).neg;exact h.congr_deriv (by dsimp only[z50];ring)
 have d:=(hdI τ).mul e;exact d.congr_deriv (by dsimp only[j66,z50,ku];simp only[id_eq];ring)
lemma k24 {δ:Q} {Y:Type*} [NACG Y] [NS Q Y] (l:Q):eMd (δ:=δ) (Y:=Y) l 0=0:=by apply cmEx;intro t;change exp _•(0:Y)=0;simp
def k29 {M:Q} (d:IDat M) (l:Q):C(Icc (0:Q) (df M),H):=eMd l (hCv (dp d.hM) d.lW l)+cCLM ((P.restrictScalars Q).comp oRC) (eMd l (cCv d.vC))-eMd l (hCv (dp d.hM) (oRC d.vC) l)
def z95 {M:Q} (d:IDat M) (l:Q):C(Icc (0:Q) (df M),H):=(eMd l (hCv' (dp d.hM) d.lW l)-j81 (eMd l (hCv (dp d.hM) d.lW l)))+cCLM ((P.restrictScalars Q).comp oRC) (-j81 (eMd l (cCv d.vC)))-(eMd l (hCv' (dp d.hM) (oRC d.vC) l)-j81 (eMd l (hCv (dp d.hM) (oRC d.vC) l)))
def pLn {M:Q} (d:IDat M) (l:Q) (U:C(Icc (0:Q) (df M),CQ)):C(Icc (0:Q) (df M),H):=cCLM ((P.restrictScalars Q).comp oRC) (max l (1/4)•smCv (dp d.hM) ku zg U l)-max l (1/4)•vSc (dp d.hM) zL1 z2 (λ _ hτ=>z4 hτ) (cCLM oRC U) l
def ju {M:Q} (d:IDat M) (l:Q) (U:C(Icc (0:Q) (df M),CQ)):C(Icc (0:Q) (df M),H):=cCLM ((P.restrictScalars Q).comp oRC) (smCv (dp d.hM) ku zg U l+smCv (dp d.hM) j60 qt U l)-(vSc (dp d.hM) zL1 z2 (λ _ hτ=>z4 hτ) (cCLM oRC U) l+vSc (dp d.hM) (by norm_num:(0:Q)<=2) jz (λ _ hτ=>kd hτ) (cCLM oRC U) l)
lemma z27 {M:Q} (d:IDat M) (l:Q) (U:C(Icc (0:Q) (df M),CQ)):Vmap (dp d.hM) d l U=eMd l (cCv d.vC)+max l (1/4)•smCv (dp d.hM) ku zg U l:=by apply cmEx;intro t;rfl
lemma zr {M:Q} (d:IDat M) (l:Q) (U:C(Icc (0:Q) (df M),CQ)):pMp (dp d.hM) d l U=k29 d l+pLn d l U:=by
 dsimp only[pMp,k29,pLn];rw[z27];have e:cCLM ((P.restrictScalars Q).comp oRC) (eMd l (cCv d.vC)+max l (1/4)•smCv (dp d.hM) ku zg U l)=cCLM ((P.restrictScalars Q).comp oRC) (eMd l (cCv d.vC))+cCLM ((P.restrictScalars Q).comp oRC) (max l (1/4)•smCv (dp d.hM) ku zg U l):=by apply cmEx;intro t;exact mAd ((P.restrictScalars Q).comp oRC) _ _
 rw[e];abel
lemma j64 {M:Q} (d:IDat M) (l:Q) (j i:C(Icc (0:Q) (df M),CQ)):pLn d l (j+i)=pLn d l j+pLn d l i:=by
 have e:∀ r₁ r₂,vSc (dp d.hM) zL1 z2 (λ _ hτ=>z4 hτ) (r₁+r₂) l=vSc (dp d.hM) zL1 z2 (λ _ hτ=>z4 hτ) r₁ l+vSc (dp d.hM) zL1 z2 (λ _ hτ=>z4 hτ) r₂ l:=λ r₁ r₂=>by
  have h:=zk (dp d.hM) zL1 z2 (λ _ hτ=>z4 hτ) (r₁+r₂) r₂ l
  rw[add_sub_cancel_right] at h;exact eq_add_of_sub_eq h
 dsimp only[pLn];rw[y50,sAd,z23,z23,e,sAd];abel
lemma z76 {M:Q} (d:IDat M) (l:Q) (c:Q) (U:C(Icc (0:Q) (df M),CQ)):pLn d l (c•U)=c•pLn d l U:=by
 have e:vSc (dp d.hM) zL1 z2 (λ _ hτ=>z4 hτ) (c•cCLM oRC U) l=c•vSc (dp d.hM) zL1 z2 (λ _ hτ=>z4 hτ) (cCLM oRC U) l:=by
  apply cmEx;intro ⟨t,ht⟩
  change (∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) (df M) then
    oEH (max l (1/4)*(t-s)) (c•oRC (U ⟨s,hs⟩)) else 0) =
   c•∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) (df M) then
    oEH (max l (1/4)*(t-s)) (oRC (U ⟨s,hs⟩)) else 0
  rw[<-iSm2];refine iCg λ s _=>?_
  split_ifs <;> simp
 dsimp only[pLn];rw[y27,smul_comm,j17,j17 oRC,e,smul_comm,<-sSb]
lemma j74 {M:Q} (d:IDat M) (l:Q) (h e:C(Icc (0:Q) (df M),CQ)):pLn d l (h-e)=pLn d l h-pLn d l e:=by
 have i:pLn d l (-e)=-pLn d l e:=by simpa using z76 d l (-1) e
 rw[sub_eq_add_neg,j64,i,<-sub_eq_add_neg]
lemma v9 {M:Q} (d:IDat M) {l:Q} (h:l∈Ioo (1/2:Q) 2) (U:C(Icc (0:Q) (df M),CQ)):‖pLn d l U‖<=20*√(df M)*‖U‖:=by
 have i:pLn d l 0=0:=by simpa using z76 d l 0 0
 have e:pLn d l U=pMp (dp d.hM) d l U-pMp (dp d.hM) d l 0:=by rw[zr,zr,i,aZ];abel
 rw[e];simpa using z55 (dp d.hM) (k4 d.hM) d h U 0
lemma kz {M:Q} (d:IDat M) {h:Q} (e:h∈Ioo (1/2:Q) 2):HND (k29 d) (z95 d h) h:=by
 have l:=zz (dp d.hM) e (yk (dp d.hM) d.lW e);have j:=zz (dp d.hM) e (HND.const (cCv (δ:=df M) d.vC) h);rw[k24,zero_sub] at j;have i:=zu ((P.restrictScalars Q).comp oRC) j;have k:=zz (dp d.hM) e (yk (dp d.hM) (oRC d.vC) e);exact (l.add i).sub k
lemma wz {M:Q} (d:IDat M) {h:Q} (e:h∈Ioo (1/2:Q) 2):∃ w,HND (z95 d) w h:=by
 have l:=zz (dp d.hM) e (jh (dp d.hM) d.lW e);have k:=q8 (dp d.hM) (zz (dp d.hM) e (yk (dp d.hM) d.lW e));have m:=zu ((P.restrictScalars Q).comp oRC) (q8 (dp d.hM) (zz (dp d.hM) e (HND.const (cCv (δ:=df M) d.vC) h))).neg;have j:=zz (dp d.hM) e (jh (dp d.hM) (oRC d.vC) e);have i:=q8 (dp d.hM) (zz (dp d.hM) e (yk (dp d.hM) (oRC d.vC) e));exact ⟨_,((l.sub k).add m).sub (j.sub i)⟩
lemma ye {M:Q} (d:IDat M) {U:Q->C(Icc (0:Q) (df M),CQ)} {k:C(Icc (0:Q) (df M),CQ)} {e:Q} (h:e∈Ioo (1/2:Q) 2) (j:HND U k e):HND (λ l=>pLn d l (U l)) (pLn d e k+ju d e (U e)) e:=by
 have o:=zu ((P.restrictScalars Q).comp oRC) (qa (dp d.hM) zg we wv h j);have m:=zf (dp d.hM) zL1 (by norm_num:(0:Q)<=2) (λ _ hτ=>q2 hτ) w9 z2 (λ _ hτ=>z4 hτ) (λ _ _=>rfl) jz (λ _ hτ=>kd hτ) h (zu oRC j)
 refine (o.sub m).congr_deriv ?_;dsimp only[pLn,ju];rw[z23,z23,z23];have i:smCv (dp d.hM) (λ τ=>τ*z50 τ) (cId.mul we) (U e) e=smCv (dp d.hM) j60 qt (U e) e:=rfl
 rw[i];abel
lemma jy {M:Q} (d:IDat M) {U:Q->C(Icc (0:Q) (df M),CQ)} {r:C(Icc (0:Q) (df M),CQ)} {h:Q} (e:h∈Ioo (1/2:Q) 2) (i:HND U r h):∃ w,HND (λ l=>ju d l (U l)) w h:=by
 have o:=jg (dp d.hM) zg we wv e i;have m:=jg (dp d.hM) qt y76 y89 e i;have q:=zu ((P.restrictScalars Q).comp oRC) (o.add m);have k:=zm (dp d.hM) zL1 (by norm_num:(0:Q)<=2) (λ _ hτ=>q2 hτ) w9 z2 (λ _ hτ=>z4 hτ) (λ _ _=>rfl) jz (λ _ hτ=>kd hτ) e (zu oRC i)
 have j:=zm (dp d.hM) (by norm_num:(0:Q)<=2) (by norm_num:(0:Q)<=12) (λ _ hτ=>y43 hτ) qf jz (λ _ hτ=>kd hτ) (K1:=λ τ=>τ•v4 τ) (λ _ _=>rfl) (coI.smul qf) (λ _ hτ=>z87 hτ) e (zu oRC i)
 exact ⟨_,q.sub (k.add j)⟩
lemma y65 {M:Q} (d:IDat M) {e:Q} (i:e∈Ioo (1/2:Q) 2):∃ C ≥ 0,∀ l∈Ioo (1/2:Q) 2,∀ U:C(Icc (0:Q) (df M),CQ),‖pLn d l U-pLn d e U‖<=C*|l-e| * ‖U‖:=by
 let δ:=df M;have h:0< δ:=dp d.hM;have a4:δ<=1:=k4 d.hM;refine ⟨δ+2*δ^2+19*(δ+2*√δ),by positivity,λ l hl U=>?_⟩
 have o:max l (1/4)=l:=mxL (by linarith [hl.1])
 have m:max e (1/4)=e:=mxL (by linarith [i.1])
 have hA:‖cCLM ((P.restrictScalars Q).comp oRC) (l•smCv h ku zg U l)-cCLM ((P.restrictScalars Q).comp oRC) (e•smCv h ku zg U e)‖<=(δ+2*δ^2)*|l-e| * ‖U‖:=by
  set S1:=smCv h ku zg U l
  set S0:=smCv h ku zg U e
  have a2:cCLM ((P.restrictScalars Q).comp oRC) (l•S1)-cCLM ((P.restrictScalars Q).comp oRC) (e•S0)=cCLM ((P.restrictScalars Q).comp oRC) ((l-e)•S1+e•(S1-S0)):=by
   apply cmEx;intro t;change P (oRC (l•S1 t))-P (oRC (e•S0 t))=P (oRC ((l-e)•S1 t+e•(S1 t-S0 t)));rw[<-mSb,<-mSb];congr 1;rw[sub_smul,sSb];abel
  rw[a2]
  have j:∀ f:C(Icc (0:Q) δ,CQ),‖cCLM ((P.restrictScalars Q).comp oRC) f‖<=‖f‖:=λ f=>by
   rw[cmNl _ (nNn f)];intro t;exact ((qk _).trans (yr _)).trans (cmNc f t)
  have h1:‖S1‖<=δ*‖U‖:=by
   simpa using z62 h zL1 zg (λ τ hτ=>by dsimp only[ku];rw[aOp (eP _)];exact eLo.mpr (by linarith [hτ.1])) U hl
  have h2:‖S1-S0‖<=1*δ^2*‖U‖*|l-e|:=qb h zL1 zg wv (λ τ hτ=>by dsimp only[z50,ku];rw[abs_neg,aOp (eP _)];exact eLo.mpr (by linarith [hτ.1])) U hl i
  have a0:‖(l-e)•S1‖<=δ*|l-e| * ‖U‖:=by
   have k:=nSmE (E:=C(Icc (0:Q) δ,CQ)) (l-e) S1;rw[k];have:=mNl h1 (aNn (l-e));linarith
  have z:‖e•(S1-S0)‖<=2*δ^2*|l-e| * ‖U‖:=by
   have k:=nSmE (E:=C(Icc (0:Q) δ,CQ)) e (S1-S0);rw[k,aOp (by linarith [i.1])]
   have ha:=mLm i.2.le h2 (nNn _) zero_le_two;linarith
  have a5:=(j ((l-e)•S1+e•(S1-S0))).trans (nAl ((l-e)•S1) (e•(S1-S0)));linarith
 have hB:‖l•vSc h zL1 z2 (λ _ hτ=>z4 hτ) (cCLM oRC U) l-e•vSc h zL1 z2 (λ _ hτ=>z4 hτ) (cCLM oRC U) e‖<=19*(δ+2*√δ)*|l-e| * ‖U‖:=by
  have w:l•vSc h zL1 z2 (λ _ hτ=>z4 hτ) (cCLM oRC U) l-e•vSc h zL1 z2 (λ _ hτ=>z4 hτ) (cCLM oRC U) e=(l-e)•vSc h zL1 z2 (λ _ hτ=>z4 hτ) (cCLM oRC U) l+e•(vSc h zL1 z2 (λ _ hτ=>z4 hτ) (cCLM oRC U) l-vSc h zL1 z2 (λ _ hτ=>z4 hτ) (cCLM oRC U) e):=by rw[sub_smul,sSb];abel
  rw[w]
  have q:‖cCLM oRC U‖<=‖U‖:=by
   rw[cmNl _ (nNn U)];intro t;exact (yr _).trans (cmNc U t)
  have h1:=jb h zL1 z2 (λ _ hτ=>z4 hτ) (cCLM oRC U) l
  rw[o] at h1
  have r:1/√l<=2:=by
   rw[div_le_iff₀ (sP.mpr (by linarith [hl.1]))]
   nlinarith [sqS (show 0<=l by linarith [hl.1]),sNn l,hl.1]
  have v:‖vSc h zL1 z2 (λ _ hτ=>z4 hτ) (cCLM oRC U) l‖<=3*(δ+2*√δ)*‖U‖:=by
   have a7:1*(1+1/√l)*(δ+2*√δ)*‖cCLM oRC U‖<=3*(δ+2*√δ)*‖U‖:=mLm (mNr (by linarith) (by positivity)) q (nNn _) (by positivity)
   linarith
  have h2:=j1 h zL1 (by norm_num:(0:Q)<=2) (λ _ hτ=>q2 hτ) z2 (λ _ hτ=>z4 hτ) (λ _ hτ=>kd hτ) (cCLM oRC U) hl i
  have u:‖vSc h zL1 z2 (λ _ hτ=>z4 hτ) (cCLM oRC U) l-vSc h zL1 z2 (λ _ hτ=>z4 hτ) (cCLM oRC U) e‖<=8*(δ+2*√δ)*‖U‖*|l-e|:=by
   have:=mNr (mNl q (show 0<=4*2*(δ+2*√δ) by positivity)) (aNn (l-e))
   linarith
  have a0:‖(l-e)•vSc h zL1 z2 (λ _ hτ=>z4 hτ) (cCLM oRC U) l‖<=3*(δ+2*√δ)*|l-e| * ‖U‖:=by
   rw[nSm,rNa];have:=mNl v (aNn (l-e));linarith
  have z:‖e•(vSc h zL1 z2 (λ _ hτ=>z4 hτ) (cCLM oRC U) l-vSc h zL1 z2 (λ _ hτ=>z4 hτ) (cCLM oRC U) e)‖<=16*(δ+2*√δ)*|l-e| * ‖U‖:=by
   rw[nSm,rNa,aOp (by linarith [i.1])]
   have:=mLm i.2.le u (nNn _) zero_le_two;linarith
  exact (nAl _ _).trans (by linarith)
 dsimp only[pLn];rw[o,m];have a1:(cCLM ((P.restrictScalars Q).comp oRC) (l•smCv h ku zg U l)-l•vSc h zL1 z2 (λ _ hτ=>z4 hτ) (cCLM oRC U) l)-(cCLM ((P.restrictScalars Q).comp oRC) (e•smCv h ku zg U e)-e•vSc h zL1 z2 (λ _ hτ=>z4 hτ) (cCLM oRC U) e)=(cCLM ((P.restrictScalars Q).comp oRC) (l•smCv h ku zg U l)-cCLM ((P.restrictScalars Q).comp oRC) (e•smCv h ku zg U e))-(l•vSc h zL1 z2 (λ _ hτ=>z4 hτ) (cCLM oRC U) l-e•vSc h zL1 z2 (λ _ hτ=>z4 hτ) (cCLM oRC U) e):=by abel
 rw[a1];exact (nSl _ _).trans (by linarith)
def z9 {M:Q} (d:IDat M) (l:Q) (x v:St (df M)):C(Icc (0:Q) (df M),H):=m0Cv v.1 (pMp (dp d.hM) d l x.1)+m0Cv x.1 (pLn d l v.1)-mBCv v.2 (pMp (dp d.hM) d l x.1)-mBCv x.2 (pLn d l v.1)
def y93 {M:Q} (d:IDat M) (l:Q) (x:St (df M)):C(Icc (0:Q) (df M),H):=m0Cv x.1 (z95 d l+ju d l x.1)-mBCv x.2 (z95 d l+ju d l x.1)
lemma z15 {M:Q} (d:IDat M) (l:Q) (x:St (df M)):rMp (dp d.hM) d l x=m0Cv x.1 (pMp (dp d.hM) d l x.1)-mBCv x.2 (pMp (dp d.hM) d l x.1):=by apply cmEx;intro t;rfl
lemma j47 {M:Q} (d:IDat M) (l:Q) (x h e:St (df M)):z9 d l x (h+e)=z9 d l x h+z9 d l x e:=by
 dsimp only[z9];change m0Cv (h.1+e.1) _+m0Cv x.1 (pLn d l (h.1+e.1))-mBCv (h.2+e.2) _-mBCv x.2 (pLn d l (h.1+e.1))=_;rw[z38,j64,kq,qu,k2];abel
lemma y17 {M:Q} (d:IDat M) (l:Q) (x:St (df M)) (c:Q) (v:St (df M)):z9 d l x (c•v)=c•z9 d l x v:=by
 dsimp only[z9];change m0Cv (c•v.1) _+m0Cv x.1 (pLn d l (c•v.1))-mBCv (c•v.2) _-mBCv x.2 (pLn d l (c•v.1))=_;rw[q1,z76,vz,z37,z26,sSb,sSb,sAd]
lemma y29 {M:Q} (d:IDat M) {l:Q} (hl:l∈Ioo (1/2:Q) 2) {x:St (df M)} (z:‖x‖<=y8 M) (v:St (df M)):‖z9 d l x v‖<=3*y8 M*‖v‖:=by
 have e:=dp d.hM;have k:=k4 d.hM;have u:=yy d.hM;have t:√(df M)=1/(300*y8 M):=y15 d.hM
 have a1:40*√(df M)*y8 M<=1:=by
  rw[t];have:40*(1/(300*y8 M))*y8 M=2/15:=by field_simp[u.ne'];ring
  linarith
 have j:‖v.1‖<=‖v‖:=lMl _ _;have r:‖v.2‖<=‖v‖:=lMr _ _;have h:0<=‖v‖:=(nNn v.1).trans j;have o:‖x.1‖<=y8 M:=(lMl _ _).trans z;have q:‖x.2‖<=y8 M:=(lMr _ _).trans z;have m:‖pMp e d l x.1‖<=10*M+20*√(df M)*y8 M:=(z52 e k d hl x.1).trans (aLa lRf (mNl o (by positivity)))
 have i:‖pLn d l v.1‖<=20*√(df M)*‖v‖:=(v9 d hl v.1).trans (mNl j (by positivity))
 have h1:‖m0Cv v.1 (pMp e d l x.1)‖<=(10*M+20*√(df M)*y8 M)*‖v‖:=by
  have:=(yd v.1 (pMp e d l x.1)).trans (mLm j m (nNn _) h);linarith
 have h2:‖m0Cv x.1 (pLn d l v.1)‖<=(20*√(df M)*y8 M)*‖v‖:=by
  have:=(yd x.1 (pLn d l v.1)).trans (mLm o i (nNn _) u.le);linarith
 have h3:‖mBCv v.2 (pMp e d l x.1)‖<=(1/2)*(10*M+20*√(df M)*y8 M)*‖v‖:=by
  have ha:=yz v.2 (pMp e d l x.1);have hb:=mLm r m (nNn _) h;nlinarith
 have h4:‖mBCv x.2 (pLn d l v.1)‖<=(1/2)*(20*√(df M)*y8 M)*‖v‖:=by
  have ha:=yz x.2 (pLn d l v.1);have hb:=mLm q i (nNn _) u.le;nlinarith
 have w:‖z9 d l x v‖<=‖m0Cv v.1 (pMp e d l x.1)‖+‖m0Cv x.1 (pLn d l v.1)‖+‖mBCv v.2 (pMp e d l x.1)‖+‖mBCv x.2 (pLn d l v.1)‖:=by
  dsimp only[z9];exact (nSl _ _).trans (aLa ((nSl _ _).trans (aLa (nAl _ _) lRf)) lRf)
 have a2:10*M+40*√(df M)*y8 M<=2*y8 M:=by dsimp only[y8] at *;linarith [d.hM]
 nlinarith
lemma z98 {M:Q} (d:IDat M) {l:Q} (r:l∈Ioo (1/2:Q) 2) (x y:St (df M)):‖rMp (dp d.hM) d l y-rMp (dp d.hM) d l x-z9 d l x (y-x)‖<=30*√(df M)*‖y-x‖^2:=by
 have o:rMp (dp d.hM) d l y-rMp (dp d.hM) d l x-z9 d l x (y-x)=m0Cv (y.1-x.1) (pLn d l (y.1-x.1))-mBCv (y.2-x.2) (pLn d l (y.1-x.1)):=by
  rw[z15,z15];dsimp only[z9];have j:pMp (dp d.hM) d l y.1=pMp (dp d.hM) d l x.1+pLn d l (y.1-x.1):=by rw[zr,zr,j74];abel
  have m:y.1=x.1+(y.1-x.1):=by abel
  have k:y.2=x.2+(y.2-x.2):=by abel
  rw[j];conv_lhs=>rw[m,k]
  rw[z38,kq,kq,qu,k2,k2];change _-(m0Cv (y.1-x.1) (pMp (dp d.hM) d l x.1)+m0Cv x.1 (pLn d l (y.1-x.1))-mBCv (y.2-x.2) (pMp (dp d.hM) d l x.1)-mBCv x.2 (pLn d l (y.1-x.1)))=_;abel
 rw[o];have i:‖y.1-x.1‖<=‖y-x‖:=lMl _ _;have q:‖y.2-x.2‖<=‖y-x‖:=lMr _ _;have e:0<=‖y-x‖:=(nNn (y.1-x.1)).trans i;have h:‖pLn d l (y.1-x.1)‖<=20*√(df M)*‖y-x‖:=(v9 d r (y.1-x.1)).trans (mNl i (by positivity))
 have w:‖m0Cv (y.1-x.1) (pLn d l (y.1-x.1))‖<=20*√(df M)*‖y-x‖^2:=by
  have:=(yd (y.1-x.1) (pLn d l (y.1-x.1))).trans (mLm i h (nNn _) e);nlinarith
 have v:‖mBCv (y.2-x.2) (pLn d l (y.1-x.1))‖<=10*√(df M)*‖y-x‖^2:=by
  have u:=yz (y.2-x.2) (pLn d l (y.1-x.1));have t:=mLm q h (nNn _) e;nlinarith
 exact (nSl _ _).trans (by linarith)
lemma wy {M:Q} (d:IDat M) {x:Q->St (df M)} {i:St (df M)} {e:Q} (h:e∈Ioo (1/2:Q) 2) (r:HND x i e):HND (λ l=>rMp (dp d.hM) d l (x l)) (z9 d e (x e) i+y93 d e (x e)) e:=by
 have o:HND (λ l=>pMp (dp d.hM) d l (x l).1) (z95 d e+(pLn d e i.1+ju d e (x e).1)) e:=by
  have q:(λ l=>pMp (dp d.hM) d l (x l).1)=λ l=>k29 d l+pLn d l (x l).1:=by funext l;exact zr d l (x l).1
  rw[q];exact (kz d h).add (ye d h r.fst)
 have u:=jk r.fst o;have t:=js r.snd o;have j:=u.sub t;have k:(λ l=>rMp (dp d.hM) d l (x l))=λ l=>m0Cv (x l).1 (pMp (dp d.hM) d l (x l).1)-mBCv (x l).2 (pMp (dp d.hM) d l (x l).1):=by funext l;exact z15 d l (x l)
 rw[k]
 have m:m0Cv i.1 (pMp (dp d.hM) d e (x e).1)+m0Cv (x e).1 (z95 d e+(pLn d e i.1+ju d e (x e).1))-(mBCv i.2 (pMp (dp d.hM) d e (x e).1)+mBCv (x e).2 (z95 d e+(pLn d e i.1+ju d e (x e).1)))=z9 d e (x e) i+y93 d e (x e):=by
  dsimp only[z9,y93];rw[show z95 d e+(pLn d e i.1+ju d e (x e).1)=pLn d e i.1+(z95 d e+ju d e (x e).1) by abel,kq,k2];abel
 rwa [m] at j
lemma z48 {M:Q} (d:IDat M) (i:St (df M)) {e:Q} (j:e∈Ioo (1/2:Q) 2):HND (λ l=>rMp (dp d.hM) d l i) (y93 d e i) e:=by
 have h:=wy d j (HND.const i e);have k:z9 d e i 0=0:=by simpa using y17 d e i 0 0
 rwa [k,zA] at h
lemma qw {M:Q} (d:IDat M) {x:Q->St (df M)} {o:St (df M)} {h:Q} (e:h∈Ioo (1/2:Q) 2) (m:HND x o h):∃ w,HND (λ l=>y93 d l (x l)) w h:=by
 obtain ⟨r,k⟩:=wz d e;obtain ⟨q,j⟩:=jy d e m.fst;have i:=k.add j;exact ⟨_,(jk m.fst i).sub (js m.snd i)⟩
lemma qg {M:Q} (d:IDat M) {x:Q->St (df M)} {o:St (df M)} (v:St (df M)) {e:Q} (h:e∈Ioo (1/2:Q) 2) (m:HND x o e):∃ w,HND (λ l=>z9 d l (x l) v) w e:=by
 have j:HND (λ l=>pMp (dp d.hM) d l (x l).1) (z95 d e+(pLn d e o.1+ju d e (x e).1)) e:=by
  have k:(λ l=>pMp (dp d.hM) d l (x l).1)=λ l=>k29 d l+pLn d l (x l).1:=by funext l;exact zr d l (x l).1
  rw[k];exact (kz d h).add (ye d h m.fst)
 have i:=ye d h (HND.const v.1 e);have u:=jk (HND.const v.1 e) j;have t:=jk m.fst i;have r:=js (HND.const v.2 e) j;have q:=js m.snd i;exact ⟨_,((u.add t).sub r).sub q⟩
def DPF {M:Q} (d:IDat M) (l:Q) (x v:St (df M)):St (df M):=(max l (1/4)•vSc (dp d.hM) (by norm_num:(0:Q)<=3/2) z3 (λ _ hτ=>z6 hτ) (z9 d l x v) l,max l (1/4)•vSc (dp d.hM) zL1 z5 (λ _ hτ=>z7 hτ) (z9 d l x v) l)
def Pdl {M:Q} (d:IDat M) (l:Q) (x:St (df M)):St (df M):=(cCLM rCLM (hCv' (dp d.hM) d.lU l)+vSc (dp d.hM) (by norm_num:(0:Q)<=3/2) z3 (λ _ hτ=>z6 hτ) (rMp (dp d.hM) d l x) l+max l (1/4)•vSc (dp d.hM) (by norm_num:(0:Q)<=3/2) z3 (λ _ hτ=>z6 hτ) (y93 d l x) l+vSc (dp d.hM) (by norm_num:(0:Q)<=3) yv (λ _ hτ=>j9 hτ) (rMp (dp d.hM) d l x) l,cCLM (B.restrictScalars Q) (hCv' (dp d.hM) d.lU l)+vSc (dp d.hM) zL1 z5 (λ _ hτ=>z7 hτ) (rMp (dp d.hM) d l x) l+max l (1/4)•vSc (dp d.hM) zL1 z5 (λ _ hτ=>z7 hτ) (y93 d l x) l+vSc (dp d.hM) (by norm_num:(0:Q)<=3) j3 (λ _ hτ=>jf hτ) (rMp (dp d.hM) d l x) l)
lemma v8 {Y:Type*} [NACG Y] [NS Q Y] [CS Y] {δ C:Q} (k:0< δ) (hC:0<=C) {K:Q->H →L[Q] Y} (d:ContinuousOn K (Ioi 0)) (e:∀ τ> 0,‖K τ‖<=C*(1+1/√τ)) (j i:C(Icc (0:Q) δ,H)) (l:Q):vSc k hC d e (j+i) l=vSc k hC d e j l+vSc k hC d e i l:=by
 have h:=zk k hC d e (j+i) i l;rw[add_sub_cancel_right] at h;exact eq_add_of_sub_eq h
lemma v3 {Y:Type*} [NACG Y] [NS Q Y] [CS Y] {δ C:Q} (h:0< δ) (hC:0<=C) {K:Q->H →L[Q] Y} (d:ContinuousOn K (Ioi 0)) (e:∀ τ> 0,‖K τ‖<=C*(1+1/√τ)) (c:Q) (r:C(Icc (0:Q) δ,H)) (l:Q):vSc h hC d e (c•r) l=c•vSc h hC d e r l:=by
 apply cmEx;intro ⟨t,ht⟩;change (∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) δ then K (max l (1/4)*(t-s)) (c•r ⟨s,hs⟩) else 0)=c•∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) δ then K (max l (1/4)*(t-s)) (r ⟨s,hs⟩) else 0;rw[<-iSm2];refine iCg λ s _=>?_
 split_ifs <;> simp
lemma z30 {M:Q} (d:IDat M) (l:Q) (x h e:St (df M)):DPF d l x (h+e)=DPF d l x h+DPF d l x e:=by
 apply Prod.ext
 · dsimp only[DPF];rw[j47,v8,sAd];rfl
 · dsimp only[DPF];rw[j47,v8,sAd];rfl
lemma vp {M:Q} (d:IDat M) (l:Q) (x:St (df M)) (c:Q) (v:St (df M)):DPF d l x (c•v)=c•DPF d l x v:=by
 apply Prod.ext
 · dsimp only[DPF];rw[y17,v3,smul_comm];rfl
 · dsimp only[DPF];rw[y17,v3,smul_comm];rfl
lemma qp {M:Q} (d:IDat M) {l:Q} (m:l∈Ioo (1/2:Q) 2) {x:St (df M)} (q:‖x‖<=y8 M) (v:St (df M)):‖DPF d l x v‖<=(1/2)*‖v‖:=by
 have h:=dp d.hM;have e:=k4 d.hM;have r:=yy d.hM;have k:√(df M)=1/(300*y8 M):=y15 d.hM;have o:=y29 d m q v
 have j:27*√(df M)*(3*y8 M)<=1/2:=by
  rw[k];have:27*(1/(300*y8 M))*(3*y8 M)=81/300:=by field_simp[r.ne'];ring
  linarith
 have i:0<=‖v‖:=(nNn v.1).trans (lMl _ _);refine max_le ?_ ?_
 · dsimp only[DPF]
   have u:=zb h e (by norm_num:(0:Q)<=3/2) z3 (λ _ hτ=>z6 hτ) (z9 d l x v) m
   have t:18*(3/2:Q)*√(df M)*‖z9 d l x v‖<=27*√(df M)*(3*y8 M*‖v‖):=by
    have:18*(3/2:Q)*√(df M)=27*√(df M):=by ring
    rw[this];exact mNl o (by positivity)
   nlinarith
 · dsimp only[DPF]
   have u:=zb h e zL1 z5 (λ _ hτ=>z7 hτ) (z9 d l x v) m
   have t:18*1*√(df M)*‖z9 d l x v‖<=27*√(df M)*(3*y8 M*‖v‖):=by
    have w:=mNl o (by positivity:0<=18*√(df M))
    nlinarith [sNn (df M),nNn (z9 d l x v)]
   nlinarith
lemma z79 {M:Q} (d:IDat M) (i:St (df M)) {h:Q} (e:h∈Ioo (1/2:Q) 2):HND (λ l=>Phi (dp d.hM) d l i) (Pdl d h i) h:=by
 have r:=z48 d i e;have o:=(HND.const (cCv (δ:=df M) ⟨λ _=>∫ q in (0:Q)..1,d.U0 q,cCn⟩) h).add (zu rCLM (yk (dp d.hM) d.lU e))
 have m:=zf (dp d.hM) (by norm_num:(0:Q)<=3/2) (by norm_num:(0:Q)<=3) (λ _ hτ=>k3 hτ) yt z3 (λ _ hτ=>z6 hτ) (λ _ _=>rfl) yv (λ _ hτ=>j9 hτ) e r
 have u:=o.add m;have k:=zu (B.restrictScalars Q) (yk (dp d.hM) d.lU e);have j:=zf (dp d.hM) zL1 (by norm_num:(0:Q)<=3) (λ _ hτ=>ks hτ) j5 z5 (λ _ hτ=>z7 hτ) (λ _ _=>rfl) j3 (λ _ hτ=>jf hτ) e r
 have t:=k.add j;refine (u.prodMk t).congr_deriv ?_;apply Prod.ext
 · dsimp only[Pdl];rw[zA];abel
 · dsimp only[Pdl];abel
lemma y63 {M:Q} (d:IDat M) {l:Q} (m:l∈Ioo (1/2:Q) 2) (x y:St (df M)):‖Phi (dp d.hM) d l y-Phi (dp d.hM) d l x-DPF d l x (y-x)‖<=810*df M*‖y-x‖^2:=by
 have e:=dp d.hM;have i:=k4 d.hM
 set q:=rMp e d l y-rMp e d l x-z9 d l x (y-x)
 have o:=z98 d m x y;have h:√(df M)*√(df M)=df M:=Real.mul_self_sqrt e.le;refine max_le ?_ ?_
 · have u:(Phi e d l y).1-(Phi e d l x).1-(DPF d l x (y-x)).1=max l (1/4)•vSc e (by norm_num:(0:Q)<=3/2) z3
      (λ _ hτ=>z6 hτ) q l:=by
    dsimp only[Phi,DPF,q];rw[add_sub_add_left_eq_sub,<-sSb,zk,<-sSb,zk]
   change ‖(Phi e d l y).1-(Phi e d l x).1-(DPF d l x (y-x)).1‖<=_;rw[u];have r:=zb e i (by norm_num:(0:Q)<=3/2) z3 (λ _ hτ=>z6 hτ) q m
   have k:=mNl o (show 0<=27*√(df M) by positivity)
   have j:27*√(df M)*(30*√(df M)*‖y-x‖^2)=810*(√(df M)*√(df M))*‖y-x‖^2:=by ring
   rw[j,h] at k;linarith
 · have t:(Phi e d l y).2-(Phi e d l x).2-(DPF d l x (y-x)).2=max l (1/4)•vSc e zL1 z5
      (λ _ hτ=>z7 hτ) q l:=by
    dsimp only[Phi,DPF,q];rw[add_sub_add_left_eq_sub,<-sSb,zk,<-sSb,zk]
   change ‖(Phi e d l y).2-(Phi e d l x).2-(DPF d l x (y-x)).2‖<=_;rw[t];have r:=zb e i zL1 z5 (λ _ hτ=>z7 hτ) q m
   have k:=mNl o (show 0<=18*√(df M) by positivity)
   have j:18*√(df M)*(30*√(df M)*‖y-x‖^2)=540*(√(df M)*√(df M))*‖y-x‖^2:=by ring
   rw[j,h] at k;nlinarith [sqN ‖y-x‖,e]
lemma vy {M:Q} (d:IDat M) {e:Q} (j:e∈Ioo (1/2:Q) 2) {h:St (df M)} (r:‖h‖<=y8 M):∃ ρ> 0,∃ C ≥ 0,∀ l:Q,|l-e| < ρ->∀ v:St (df M),‖DPF d l h v-DPF d e h v‖<=C*|l-e| * ‖v‖:=by
 have i:=dp d.hM;have a7:=k4 d.hM
 have b1:HND (λ l=>pMp i d l h.1) (z95 d e+ju d e h.1) e:=by
  have c3:(λ l=>pMp i d l h.1)=λ l=>k29 d l+pLn d l h.1:=by funext l;exact zr d l h.1
  rw[c3];have a9:=ye d j (HND.const h.1 e);have h0:pLn d e 0=0:=by simpa using z76 d e 0 0
  rw[h0,zA] at a9;exact (kz d j).add a9
 obtain ⟨b5,b2,w⟩:=b1.iL;obtain ⟨q,b9,u⟩:=y65 d j;let a1:Q:=‖z95 d e+ju d e h.1‖+1;let Lr:Q:=(3/2)*(a1+y8 M*q);have c7:0<=Lr:=by dsimp only[Lr,a1];have:=yy d.hM;positivity
 let t:Q:=(33*(df M+2*√(df M)))*(3*y8 M)+27*√(df M)*Lr;refine ⟨min (min (e-1/2) (2-e)) b5,lMn (lMn (sbP.mpr j.1) (sbP.mpr j.2)) b2,t,by dsimp only[t];have:=yy d.hM;positivity,λ l hl v=>?_⟩
 have k:l∈Ioo (1/2:Q) 2:=by
  have h1:=abs_lt.mp (hl.trans_le (mnL _ _));exact ⟨by linarith [mnL (e-1/2) (2-e)],by linarith [mnR (e-1/2) (2-e)]⟩
 have a3:max l (1/4)=l:=mxL (by linarith [k.1])
 have a8:max e (1/4)=e:=mxL (by linarith [j.1])
 have b3:‖v.1‖<=‖v‖:=lMl _ _;have c2:‖v.2‖<=‖v‖:=lMr _ _;have z:0<=‖v‖:=(nNn v.1).trans b3;have c1:‖h.1‖<=y8 M:=(lMl _ _).trans r;have c0:‖h.2‖<=y8 M:=(lMr _ _).trans r
 have o:‖z9 d l h v-z9 d e h v‖<=Lr*|l-e| * ‖v‖:=by
  have a0:z9 d l h v-z9 d e h v=m0Cv v.1 (pMp i d l h.1-pMp i d e h.1)+m0Cv h.1 (pLn d l v.1-pLn d e v.1)-mBCv v.2 (pMp i d l h.1-pMp i d e h.1)-mBCv h.2 (pLn d l v.1-pLn d e v.1):=by
   dsimp only[z9];rw[yq,yq,q9,q9];abel
  rw[a0];have a6:‖pMp i d l h.1-pMp i d e h.1‖<=a1*|l-e|:=w l (hl.trans_le (mnR _ _));have b6:‖pLn d l v.1-pLn d e v.1‖<=q*|l-e| * ‖v‖:=(u l k v.1).trans (mNl b3 (by positivity))
  have h1:‖m0Cv v.1 (pMp i d l h.1-pMp i d e h.1)‖<=a1*|l-e| * ‖v‖:=by
   have:=(yd v.1 (pMp i d l h.1-pMp i d e h.1)).trans (mLm b3 a6 (nNn _) z);linarith
  have h2:‖m0Cv h.1 (pLn d l v.1-pLn d e v.1)‖<=y8 M*q*|l-e| * ‖v‖:=by
   have:=(yd h.1 (pLn d l v.1-pLn d e v.1)).trans (mLm c1 b6 (nNn _) (yy d.hM).le);linarith
  have h3:‖mBCv v.2 (pMp i d l h.1-pMp i d e h.1)‖<=(1/2)*a1*|l-e| * ‖v‖:=by
   have ha:=yz v.2 (pMp i d l h.1-pMp i d e h.1);have hb:=mLm c2 a6 (nNn _) z;nlinarith
  have h4:‖mBCv h.2 (pLn d l v.1-pLn d e v.1)‖<=(1/2)*(y8 M*q)*|l-e| * ‖v‖:=by
   have ha:=yz h.2 (pLn d l v.1-pLn d e v.1);have hb:=mLm c0 b6 (nNn _) (yy d.hM).le;nlinarith
  exact ((nSl _ _).trans (aLa ((nSl _ _).trans (aLa (nAl _ _) lRf)) lRf)).trans (by dsimp only[Lr];nlinarith)
 have m:‖z9 d e h v‖<=3*y8 M*‖v‖:=y29 d j r v
 have b8:1/√l<=2:=by
  rw[div_le_iff₀ (sP.mpr (by linarith [k.1]))]
  nlinarith [sqS (show 0<=l by linarith [k.1]),sNn l,k.1]
 refine max_le ?_ ?_
 · change ‖max l (1/4)•vSc i (by norm_num:(0:Q)<=3/2) z3 (λ _ hτ=>z6 hτ) (z9 d l h v) l-max e (1/4)•vSc i (by norm_num:(0:Q)<=3/2) z3 (λ _ hτ=>z6 hτ) (z9 d e h v) e‖<=_
   have a0:max l (1/4)•vSc i (by norm_num:(0:Q)<=3/2) z3 (λ _ hτ=>z6 hτ) (z9 d l h v) l-max e (1/4)•vSc i (by norm_num:(0:Q)<=3/2) z3 (λ _ hτ=>z6 hτ) (z9 d e h v) e=max l (1/4)•vSc i (by norm_num:(0:Q)<=3/2) z3 (λ _ hτ=>z6 hτ) (z9 d l h v-z9 d e h v) l+(l-e)•vSc i (by norm_num:(0:Q)<=3/2) z3 (λ _ hτ=>z6 hτ) (z9 d e h v) l+e•(vSc i (by norm_num:(0:Q)<=3/2) z3 (λ _ hτ=>z6 hτ) (z9 d e h v) l-vSc i (by norm_num:(0:Q)<=3/2) z3 (λ _ hτ=>z6 hτ) (z9 d e h v) e):=by rw[<-zk,a3,a8,sSb,sub_smul,sSb];abel
   rw[a0]
   have hA:‖max l (1/4)•vSc i (by norm_num:(0:Q)<=3/2) z3 (λ _ hτ=>z6 hτ) (z9 d l h v-z9 d e h v) l‖<=27*√(df M)*Lr*|l-e| * ‖v‖:=by
    have ha:=zb i a7 (by norm_num:(0:Q)<=3/2) z3 (λ _ hτ=>z6 hτ) (z9 d l h v-z9 d e h v) k
    have hb:=mNl o (show 0<=27*√(df M) by positivity)
    linarith
   have hB:‖(l-e)•vSc i (by norm_num:(0:Q)<=3/2) z3 (λ _ hτ=>z6 hτ) (z9 d e h v) l‖<=(9/2)*(df M+2*√(df M))*(3*y8 M)*|l-e| * ‖v‖:=by
    have b4:=nSmE (E:=C(Icc (0:Q) (df M),CQ)) (l-e) (vSc i (by norm_num:(0:Q)<=3/2) z3 (λ _ hτ=>z6 hτ) (z9 d e h v) l)
    rw[b4];have hv:=jb i (by norm_num:(0:Q)<=3/2) z3 (λ _ hτ=>z6 hτ) (z9 d e h v) l
    rw[a3] at hv;have h1:(3/2)*(1+1/√l)*(df M+2*√(df M))*‖z9 d e h v‖<=(9/2)*(df M+2*√(df M))*(3*y8 M*‖v‖):=mLm (mNr (by linarith) (by positivity)) m (nNn _) (by positivity)
    have:=mNl (hv.trans h1) (aNn (l-e));linarith
   have hC:‖e•(vSc i (by norm_num:(0:Q)<=3/2) z3 (λ _ hτ=>z6 hτ) (z9 d e h v) l-vSc i (by norm_num:(0:Q)<=3/2) z3 (λ _ hτ=>z6 hτ) (z9 d e h v) e)‖<=24*(df M+2*√(df M))*(3*y8 M)*|l-e| * ‖v‖:=by
    have b4:=nSmE (E:=C(Icc (0:Q) (df M),CQ)) e (vSc i (by norm_num:(0:Q)<=3/2) z3 (λ _ hτ=>z6 hτ) (z9 d e h v) l-vSc i (by norm_num:(0:Q)<=3/2) z3 (λ _ hτ=>z6 hτ) (z9 d e h v) e)
    rw[b4,aOp (by linarith [j.1])]
    have hv:=j1 i (by norm_num:(0:Q)<=3/2) (by norm_num:(0:Q)<=3) (λ _ hτ=>k3 hτ) z3 (λ _ hτ=>z6 hτ) (λ _ hτ=>j9 hτ) (z9 d e h v) k j
    have h1:=mNr (mNl m (show 0<=4*3*(df M+2*√(df M)) by positivity)) (aNn (l-e))
    have h2:=mLm j.2.le (hv.trans h1) (nNn _) zero_le_two;linarith
   have a2:0<=(df M+2*√(df M))*(3*y8 M)*|l-e| * ‖v‖:=by
    have:=yy d.hM;positivity
   exact ((nAl _ _).trans (aLa (nAl _ _) lRf)).trans (by dsimp only[t];linarith)
 · change ‖max l (1/4)•vSc i zL1 z5 (λ _ hτ=>z7 hτ) (z9 d l h v) l-max e (1/4)•vSc i zL1 z5 (λ _ hτ=>z7 hτ) (z9 d e h v) e‖<=_
   have a0:max l (1/4)•vSc i zL1 z5 (λ _ hτ=>z7 hτ) (z9 d l h v) l-max e (1/4)•vSc i zL1 z5 (λ _ hτ=>z7 hτ) (z9 d e h v) e=max l (1/4)•vSc i zL1 z5 (λ _ hτ=>z7 hτ) (z9 d l h v-z9 d e h v) l+(l-e)•vSc i zL1 z5 (λ _ hτ=>z7 hτ) (z9 d e h v) l+e•(vSc i zL1 z5 (λ _ hτ=>z7 hτ) (z9 d e h v) l-vSc i zL1 z5 (λ _ hτ=>z7 hτ) (z9 d e h v) e):=by rw[<-zk,a3,a8,sSb,sub_smul,sSb];abel
   rw[a0]
   have hA:‖max l (1/4)•vSc i zL1 z5 (λ _ hτ=>z7 hτ) (z9 d l h v-z9 d e h v) l‖<=18*√(df M)*Lr*|l-e| * ‖v‖:=by
    have ha:=zb i a7 zL1 z5 (λ _ hτ=>z7 hτ) (z9 d l h v-z9 d e h v) k
    have hb:=mNl o (show 0<=18*√(df M) by positivity)
    linarith
   have hB:‖(l-e)•vSc i zL1 z5 (λ _ hτ=>z7 hτ) (z9 d e h v) l‖<=3*(df M+2*√(df M))*(3*y8 M)*|l-e| * ‖v‖:=by
    rw[nSm,rNa];have hv:=jb i zL1 z5 (λ _ hτ=>z7 hτ) (z9 d e h v) l
    rw[a3] at hv;have h1:1*(1+1/√l)*(df M+2*√(df M))*‖z9 d e h v‖<=3*(df M+2*√(df M))*(3*y8 M*‖v‖):=mLm (mNr (by linarith) (by positivity)) m (nNn _) (by positivity)
    have:=mNl (hv.trans h1) (aNn (l-e));linarith
   have hC:‖e•(vSc i zL1 z5 (λ _ hτ=>z7 hτ) (z9 d e h v) l-vSc i zL1 z5 (λ _ hτ=>z7 hτ) (z9 d e h v) e)‖<=24*(df M+2*√(df M))*(3*y8 M)*|l-e| * ‖v‖:=by
    rw[nSm,rNa,aOp (by linarith [j.1])]
    have hv:=j1 i zL1 (by norm_num:(0:Q)<=3) (λ _ hτ=>ks hτ) z5 (λ _ hτ=>z7 hτ) (λ _ hτ=>jf hτ) (z9 d e h v) k j
    have h1:=mNr (mNl m (show 0<=4*3*(df M+2*√(df M)) by positivity)) (aNn (l-e))
    have h2:=mLm j.2.le (hv.trans h1) (nNn _) zero_le_two;linarith
   have a2:0<=(df M+2*√(df M))*(3*y8 M)*|l-e| * ‖v‖:=by
    have:=yy d.hM;positivity
   have b7:0<=√(df M)*Lr*|l-e| * ‖v‖:=by positivity
   exact ((nAl _ _).trans (aLa (nAl _ _) lRf)).trans (by dsimp only[t];linarith)
lemma y39 {M:Q} (d:IDat M) {l:Q} (z:l∈Ioo (1/2:Q) 2) (h e v:St (df M)):‖DPF d l h v-DPF d l e v‖<=1620*df M*‖h-e‖*‖v‖:=by
 have i:=dp d.hM;have o:=k4 d.hM;have r:‖v.1‖<=‖v‖:=lMl _ _;have a1:‖v.2‖<=‖v‖:=lMr _ _;have k:0<=‖v‖:=(nNn v.1).trans r;have q:‖h.1-e.1‖<=‖h-e‖:=lMl _ _;have a0:‖h.2-e.2‖<=‖h-e‖:=lMr _ _;have j:0<=‖h-e‖:=(nNn (h.1-e.1)).trans q
 have hDr:‖z9 d l h v-z9 d l e v‖<=60*√(df M)*‖h-e‖*‖v‖:=by
  have a2:z9 d l h v-z9 d l e v=m0Cv v.1 (pLn d l (h.1-e.1))+m0Cv (h.1-e.1) (pLn d l v.1)-mBCv v.2 (pLn d l (h.1-e.1))-mBCv (h.2-e.2) (pLn d l v.1):=by
   dsimp only[z9];have t:pMp i d l h.1-pMp i d l e.1=pLn d l (h.1-e.1):=by rw[zr,zr,j74];abel
   rw[<-t,yq,w3,q9,y98];abel
  rw[a2];have u:‖pLn d l (h.1-e.1)‖<=20*√(df M)*‖h-e‖:=(v9 d z (h.1-e.1)).trans (mNl q (by positivity))
  have w:‖pLn d l v.1‖<=20*√(df M)*‖v‖:=(v9 d z v.1).trans (mNl r (by positivity))
  have h1:‖m0Cv v.1 (pLn d l (h.1-e.1))‖<=20*√(df M)*‖h-e‖*‖v‖:=by
   have:=(yd v.1 (pLn d l (h.1-e.1))).trans (mLm r u (nNn _) k);linarith
  have h2:‖m0Cv (h.1-e.1) (pLn d l v.1)‖<=20*√(df M)*‖h-e‖*‖v‖:=by
   have:=(yd (h.1-e.1) (pLn d l v.1)).trans (mLm q w (nNn _) j);linarith
  have h3:‖mBCv v.2 (pLn d l (h.1-e.1))‖<=10*√(df M)*‖h-e‖*‖v‖:=by
   have ha:=yz v.2 (pLn d l (h.1-e.1));have hb:=mLm a1 u (nNn _) k;nlinarith
  have h4:‖mBCv (h.2-e.2) (pLn d l v.1)‖<=10*√(df M)*‖h-e‖*‖v‖:=by
   have ha:=yz (h.2-e.2) (pLn d l v.1);have hb:=mLm a0 w (nNn _) j;nlinarith
  exact ((nSl _ _).trans (aLa ((nSl _ _).trans (aLa (nAl _ _) lRf)) lRf)).trans (by linarith)
 have m:√(df M)*√(df M)=df M:=Real.mul_self_sqrt i.le;refine max_le ?_ ?_
 · have h1:(DPF d l h v).1-(DPF d l e v).1=max l (1/4)•vSc i (by norm_num:(0:Q)<=3/2) z3
      (λ _ hτ=>z6 hτ) (z9 d l h v-z9 d l e v) l:=by
    dsimp only[DPF];rw[<-sSb,zk]
   change ‖(DPF d l h v).1-(DPF d l e v).1‖<=_;rw[h1];have hb:=zb i o (by norm_num:(0:Q)<=3/2) z3 (λ _ hτ=>z6 hτ) (z9 d l h v-z9 d l e v) z
   have hm:=mNl hDr (show 0<=27*√(df M) by positivity)
   have hr:27*√(df M)*(60*√(df M)*‖h-e‖*‖v‖)=1620*(√(df M)*√(df M))*‖h-e‖*‖v‖:=by ring
   rw[hr,m] at hm;linarith
 · have h2:(DPF d l h v).2-(DPF d l e v).2=max l (1/4)•vSc i zL1 z5
      (λ _ hτ=>z7 hτ) (z9 d l h v-z9 d l e v) l:=by
    dsimp only[DPF];rw[<-sSb,zk]
   change ‖(DPF d l h v).2-(DPF d l e v).2‖<=_;rw[h2];have hb:=zb i o zL1 z5 (λ _ hτ=>z7 hτ) (z9 d l h v-z9 d l e v) z
   have hm:=mNl hDr (show 0<=18*√(df M) by positivity)
   have hr:18*√(df M)*(60*√(df M)*‖h-e‖*‖v‖)=1080*(√(df M)*√(df M))*‖h-e‖*‖v‖:=by ring
   rw[hr,m] at hm;nlinarith [mL0 j k,i]
def sol' {M:Q} (d:IDat M) (l:Q):St (df M) :=
 if hl:l∈Ioo (1/2:Q) 2 then
  sAf (DPF d l (sol d l)) (z30 d l (sol d l)) (vp d l (sol d l))
   (qp d hl (k7 d hl)) (Pdl d l (sol d l))
 else 0
lemma z33 {M:Q} (d:IDat M) {l:Q} (e:l∈Ioo (1/2:Q) 2):DPF d l (sol d l) (sol' d l)+Pdl d l (sol d l)=sol' d l:=by
 dsimp only[sol'];rw[dPs e];exact y57 _ _ _ _ _
lemma yn {M:Q} (d:IDat M) {e:Q} (i:e∈Ioo (1/2:Q) 2):HND (sol d) (sol' d e) e:=by
 dsimp only[sol'];rw[dPs i];have q:=z79 d (sol d e) i;obtain ⟨o,a1,u⟩:=q.iL;obtain ⟨w,a0,v,c0,a2⟩:=vy d i (k7 d i);let j:Q:=min (e-1/2) (2-e);have m:0< j:=lMn (sbP.mpr i.1) (sbP.mpr i.2)
 have k:∀ l,|l-e| < j->l∈Ioo (1/2:Q) 2:=λ l hl=>by
  have h:=abs_lt.mp hl;exact ⟨by linarith [mnL (e-1/2) (2-e)],by linarith [mnR (e-1/2) (2-e)]⟩
 let r:Q:=2*(‖Pdl d e (sol d e)‖+1)
 have t:∀ l,|l-e| < min j o->‖sol d l-sol d e‖<=r*|l-e|:=by
  intro l hl;have z:=k l (hl.trans_le (mnL _ _))
  have b3:‖sol d l-sol d e‖<=‖Phi (dp d.hM) d l (sol d l)-Phi (dp d.hM) d l (sol d e)‖+‖Phi (dp d.hM) d l (sol d e)-Phi (dp d.hM) d e (sol d e)‖:=by
   have a3:sol d l-sol d e=(Phi (dp d.hM) d l (sol d l)-Phi (dp d.hM) d l (sol d e))+(Phi (dp d.hM) d l (sol d e)-Phi (dp d.hM) d e (sol d e)):=by rw[j7 d z,j7 d i];abel
   rw[a3];exact k0 _ _
  have b6:=jm (dp d.hM) lRf d z (k7 d z) (k7 d i);have c3:=u l (hl.trans_le (mnR _ _));dsimp only[r];linarith
 refine q6 (F:=Phi (dp d.hM) d) (z30 d e (sol d e)) (vp d e (sol d e)) (qp d i (k7 d i)) ⟨j,m,λ l hl=>j7 d (k l hl)⟩ q ?_
 intro ε c2;let K:Q:=810*df M*r^2+v*r+1;have hK:0< K:=by dsimp only[K,r];have:=dp d.hM;positivity
 refine ⟨min (min j o) (min w (ε/K)),lMn (lMn m a1) (lMn a0 (by positivity)),λ l hpos hlt=>?_⟩
 have z:=k l ((hlt.trans_le (mnL _ _)).trans_le (mnL _ _));have a7:|l-e| < min j o:=hlt.trans_le (mnL _ _);have a6:|l-e| < w:=(hlt.trans_le (mnR _ _)).trans_le (mnL _ _);have a5:|l-e| < ε/K:=(hlt.trans_le (mnR _ _)).trans_le (mnR _ _);have a3:Phi (dp d.hM) d l (sol d l)-Phi (dp d.hM) d l (sol d e)-DPF d e (sol d e) (sol d l-sol d e)=(Phi (dp d.hM) d l (sol d l)-Phi (dp d.hM) d l (sol d e)-DPF d l (sol d e) (sol d l-sol d e))+(DPF d l (sol d e) (sol d l-sol d e)-DPF d e (sol d e) (sol d l-sol d e)):=by abel
 have b1:=nSmE (E:=St (df M)) (l-e)⁻¹ (Phi (dp d.hM) d l (sol d l)-Phi (dp d.hM) d l (sol d e)-DPF d e (sol d e) (sol d l-sol d e));rw[b1,abs_inv,a3];have a8:=t l a7;have hq:=y63 d z (sol d e) (sol d l)
 have b0:‖Phi (dp d.hM) d l (sol d l)-Phi (dp d.hM) d l (sol d e)-DPF d l (sol d e) (sol d l-sol d e)‖<=810*df M*r^2*|l-e|^2:=by
  have a9:‖sol d l-sol d e‖^2<=(r*|l-e|)^2:=pL0 ((nNn ((sol d l).1-(sol d e).1)).trans (lMl _ _)) a8 2;have:=mNl a9 (show 0<=810*df M by have:=dp d.hM;positivity)
  linarith
 have hd:=a2 l a6 (sol d l-sol d e)
 have b2:‖DPF d l (sol d e) (sol d l-sol d e)-DPF d e (sol d e) (sol d l-sol d e)‖<=v*r*|l-e|^2:=by
  have:=mNl a8 (show 0<=v*|l-e| by positivity)
  linarith
 have a4:=(k0 _ _).trans (aLa b0 b2);have b4:=mNl a4 (inv_nonneg.mpr (aNn (l-e)));have b8:|l-e|⁻¹*(810*df M*r^2*|l-e|^2+v*r*|l-e|^2)=(810*df M*r^2+v*r)*|l-e|:=by field_simp[hpos.ne']
 have b7:(810*df M*r^2+v*r)*|l-e|<=K*|l-e|:=mNr (by dsimp only[K];linarith) (aNn _)
 have b5:=mLpL a5 hK;have b9:K*(ε/K)=ε:=by field_simp[hK.ne']
 linarith
lemma va {M:Q} (d:IDat M):∃ b₂,HND (λ l=>DPF d l (sol d l) (sol' d 1)+Pdl d l (sol d l)) b₂ 1:=by
 have h:(1:Q)∈Ioo (1/2:Q) 2:=⟨by norm_num,by norm_num⟩
 have e:=yn d h;obtain ⟨a2,j⟩:=qg d (sol' d 1) h e;have a0:=zf (dp d.hM) (by norm_num:(0:Q)<=3/2) (by norm_num:(0:Q)<=3) (λ _ hτ=>k3 hτ) yt z3 (λ _ hτ=>z6 hτ) (λ _ _=>rfl) yv (λ _ hτ=>j9 hτ) h j
 have z:=zf (dp d.hM) zL1 (by norm_num:(0:Q)<=3) (λ _ hτ=>ks hτ) j5 z5 (λ _ hτ=>z7 hτ) (λ _ _=>rfl) j3 (λ _ hτ=>jf hτ) h j
 have w:=wy d h e;obtain ⟨a1,i⟩:=qw d h e;have v:=zu rCLM (jh (dp d.hM) d.lU h);have u:=zm (dp d.hM) (by norm_num:(0:Q)<=3/2) (by norm_num:(0:Q)<=3) (λ _ hτ=>k3 hτ) yt z3 (λ _ hτ=>z6 hτ) (λ _ _=>rfl) yv (λ _ hτ=>j9 hτ) h w
 have t:=zf (dp d.hM) (by norm_num:(0:Q)<=3/2) (by norm_num:(0:Q)<=3) (λ _ hτ=>k3 hτ) yt z3 (λ _ hτ=>z6 hτ) (λ _ _=>rfl) yv (λ _ hτ=>j9 hτ) h i
 have r:=zm (dp d.hM) (by norm_num:(0:Q)<=3) (by norm_num:(0:Q)<=21) (λ _ hτ=>y47 hτ) v2 yv (λ _ hτ=>j9 hτ) (K1:=λ τ=>τ•z11 τ) (λ _ _=>rfl) (coI.smul v2) (λ _ hτ=>y16 hτ) h w
 have q:=zu (B.restrictScalars Q) (jh (dp d.hM) d.lU h);have o:=zm (dp d.hM) zL1 (by norm_num:(0:Q)<=3) (λ _ hτ=>ks hτ) j5 z5 (λ _ hτ=>z7 hτ) (λ _ _=>rfl) j3 (λ _ hτ=>jf hτ) h w
 have m:=zf (dp d.hM) zL1 (by norm_num:(0:Q)<=3) (λ _ hτ=>ks hτ) j5 z5 (λ _ hτ=>z7 hτ) (λ _ _=>rfl) j3 (λ _ hτ=>jf hτ) h i
 have k:=zm (dp d.hM) (by norm_num:(0:Q)<=3) (by norm_num:(0:Q)<=19) (λ _ hτ=>y99 hτ) vw j3 (λ _ hτ=>jf hτ) (K1:=λ τ=>τ•z31 τ) (λ _ _=>rfl) (coI.smul vw) (λ _ hτ=>y52 hτ) h w
 exact ⟨_,(a0.prodMk z).add (((v.add u).add t).add r |>.prodMk (((q.add o).add m).add k))⟩
lemma w6 {M:Q} (d:IDat M):∃ b8:St (df M),HND (sol' d) b8 1:=by
 have z:(1:Q)∈Ioo (1/2:Q) 2:=⟨by norm_num,by norm_num⟩
 have v:=yn d z;obtain ⟨b₂,k⟩:=va d;obtain ⟨w,a1,r⟩:=k.iL;obtain ⟨b5,a0,q⟩:=v.iL;obtain ⟨b6,a2,j,d6,t⟩:=vy d z (k7 d z)
 have e:∀ l,|l-1| < 1/2->l∈Ioo (1/2:Q) 2:=λ l hl=>by
  have:=abs_lt.mp hl;exact ⟨by linarith,by linarith⟩
 let o:Q:=2*(‖b₂‖+1)
 have h:∀ l,|l-1| < min (1/2) w->‖sol' d l-sol' d 1‖<=o*|l-1|:=by
  intro l hl;have m:=e l (hl.trans_le (mnL _ _))
  have c0:sol' d l-sol' d 1=DPF d l (sol d l) (sol' d l-sol' d 1)+((DPF d l (sol d l) (sol' d 1)+Pdl d l (sol d l))-(DPF d 1 (sol d 1) (sol' d 1)+Pdl d 1 (sol d 1))):=by
   have a6:DPF d l (sol d l) (sol' d l-sol' d 1)=DPF d l (sol d l) (sol' d l)-DPF d l (sol d l) (sol' d 1):=by
    have hn:DPF d l (sol d l) (-sol' d 1)=-DPF d l (sol d l) (sol' d 1):=by simpa using vp d l (sol d l) (-1) (sol' d 1)
    rw[sub_eq_add_neg (sol' d l),z30,hn,<-sub_eq_add_neg]
   rw[a6];have c2:=z33 d m;have c3:=z33 d z
   calc sol' d l-sol' d 1=(DPF d l (sol d l) (sol' d l)+Pdl d l (sol d l)) -
          (DPF d 1 (sol d 1) (sol' d 1)+Pdl d 1 (sol d 1)):=by rw[c2,c3]
        _ = _:=by abel
  have a3:=z92 c0;have hA:=qp d m (k7 d m) (sol' d l-sol' d 1);have c4:=r l (hl.trans_le (mnR _ _));have a5:‖sol' d l-sol' d 1‖<=(1/2)*‖sol' d l-sol' d 1‖+(‖b₂‖+1)*|l-1|:=a3.trans (aLa hA c4);dsimp only[o];linarith only [a5]
 refine ⟨_,q6 (F:=λ l y=>DPF d l (sol d l) y+Pdl d l (sol d l)) (z30 d 1 (sol d 1)) (vp d 1 (sol d 1)) (qp d z (k7 d z)) ⟨1/2,by norm_num,λ l hl=>z33 d (e l hl)⟩ k ?_⟩
 intro ε d8;let i:Q:=‖sol' d 1‖+1;let K:Q:=(1620*df M*i+j)*o+1
 have hK:0< K:=by
  dsimp only[K,i,o];have:=dp d.hM;have c6:0<=‖sol' d 1‖:=(nNn (sol' d 1).1).trans (lMl _ _);have c5:0<=‖b₂‖:=(nNn b₂.1).trans (lMl _ _);positivity
 refine ⟨min (min (1/2) w) (min (min b5 b6) (ε/K)),lMn (lMn (by norm_num) a1) (lMn (lMn a0 a2) (by positivity)),λ l hpos hlt=>?_⟩
 have m:=e l ((hlt.trans_le (mnL _ _)).trans_le (mnL _ _));have b0:|l-1| < min (1/2) w:=hlt.trans_le (mnL _ _);have a8:|l-1| < b5:=((hlt.trans_le (mnR _ _)).trans_le (mnL _ _)).trans_le (mnL _ _);have b1:|l-1| < b6:=((hlt.trans_le (mnR _ _)).trans_le (mnL _ _)).trans_le (mnR _ _);have a9:|l-1| < ε/K:=(hlt.trans_le (mnR _ _)).trans_le (mnR _ _)
 have u:(DPF d l (sol d l) (sol' d l)+Pdl d l (sol d l))-(DPF d l (sol d l) (sol' d 1)+Pdl d l (sol d l))-DPF d 1 (sol d 1) (sol' d l-sol' d 1)=(DPF d l (sol d l) (sol' d l-sol' d 1)-DPF d l (sol d 1) (sol' d l-sol' d 1))+(DPF d l (sol d 1) (sol' d l-sol' d 1)-DPF d 1 (sol d 1) (sol' d l-sol' d 1)):=by
  have b2:DPF d l (sol d l) (sol' d l)-DPF d l (sol d l) (sol' d 1)=DPF d l (sol d l) (sol' d l-sol' d 1):=by
   have hn:DPF d l (sol d l) (-sol' d 1)=-DPF d l (sol d l) (sol' d 1):=by simpa using vp d l (sol d l) (-1) (sol' d 1)
   rw[sub_eq_add_neg (sol' d l),z30,hn,<-sub_eq_add_neg]
  rw[add_sub_add_right_eq_sub,b2];abel
 have c1:=nSmE (E:=St (df M)) (l-1)⁻¹ ((DPF d l (sol d l) (sol' d l)+Pdl d l (sol d l))-(DPF d l (sol d l) (sol' d 1)+Pdl d l (sol d l))-DPF d 1 (sol d 1) (sol' d l-sol' d 1));rw[c1,abs_inv,u];have b7:=h l b0;have b9:=q l a8;have c6:=y39 d m (sol d l) (sol d 1) (sol' d l-sol' d 1)
 have b4:‖DPF d l (sol d l) (sol' d l-sol' d 1)-DPF d l (sol d 1) (sol' d l-sol' d 1)‖<=1620*df M*i*o*|l-1|^2:=by
  have c8:0<=‖sol d l-sol d 1‖:=(nNn ((sol d l).1-(sol d 1).1)).trans (lMl _ _);have a7:0<=‖sol' d l-sol' d 1‖:=(nNn ((sol' d l).1-(sol' d 1).1)).trans (lMl _ _);have hm:=mLm b9 b7 a7 (by have:0<=‖sol' d 1‖:=(nNn (sol' d 1).1).trans (lMl _ _);positivity)
  have h2:=mNl hm (show 0<=1620*df M by have:=dp d.hM;positivity)
  linarith
 have c5:=t l b1 (sol' d l-sol' d 1)
 have b3:‖DPF d l (sol d 1) (sol' d l-sol' d 1)-DPF d 1 (sol d 1) (sol' d l-sol' d 1)‖<=j*o*|l-1|^2:=by
  have:=mNl b7 (show 0<=j*|l-1| by positivity)
  linarith
 have a4:=(k0 _ _).trans (aLa b4 b3);have c9:=mNl a4 (inv_nonneg.mpr (aNn (l-1)));have d4:|l-1|⁻¹*(1620*df M*i*o*|l-1|^2+j*o*|l-1|^2)=((1620*df M*i+j)*o)*|l-1|:=by field_simp[hpos.ne']
 have d3:((1620*df M*i+j)*o)*|l-1|<=K*|l-1|:=mNr (by dsimp only[K];linarith) (aNn _)
 have d0:=mLpL a9 hK;have d5:K*(ε/K)=ε:=by field_simp[hK.ne']
 linarith
def sol'' {M:Q} (d:IDat M):St (df M):=Classical.choose (w6 d)
lemma v5 {M:Q} (d:IDat M):HND (sol' d) (sol'' d) 1:=Classical.choose_spec (w6 d)
def clD {δ:Q} (d:0< δ) (t:Q):Icc (0:Q) δ:=⟨max 0 (min t δ),lMl _ _,max_le d.le (mnR _ _)⟩
lemma zc {δ:Q} (d:0< δ) {t:Q} (e:t∈Icc (0:Q) δ):clD d t=⟨t,e⟩:=Subtype.ext (by dsimp only[clD];rw[min_eq_left e.2,mxR e.1])
lemma zt {δ:Q} (d:0< δ):Continuous (clD d):=Continuous.subtype_mk (cCn.max (cId.min cCn)) _
def sU1 {M:Q} (d:IDat M) (t:Q):CQ:=(sol d 1).1 (clD (dp d.hM) t)
def sx1 {M:Q} (d:IDat M) (t:Q):H:=(sol d 1).2 (clD (dp d.hM) t)
def sUd {M:Q} (d:IDat M) (t:Q):CQ:=t⁻¹•(sol' d 1).1 (clD (dp d.hM) t)
def sxd {M:Q} (d:IDat M) (t:Q):H:=t⁻¹•(sol' d 1).2 (clD (dp d.hM) t)
def sUdd {M:Q} (d:IDat M) (t:Q):CQ:=(t^2)⁻¹•(sol'' d).1 (clD (dp d.hM) t)
lemma kn {M:Q} (d:IDat M) {t:Q} (e:t∈Ioo (0:Q) (df M)):HND (sU1 d) (sUd d t) t:=by
 have z:(1:Q)∈Ioo (1/2:Q) 2:=⟨by norm_num,by norm_num⟩
 have r:HND (λ l=>(sol d l).1 ⟨t,iicC e⟩) ((sol' d 1).1 ⟨t,iicC e⟩) 1:=yg (yn d z).fst ⟨t,iicC e⟩
 have q:HND (λ l=>sU1 d (t*l)) ((sol' d 1).1 ⟨t,iicC e⟩) 1:=by
  let w:Q:=min (1/2) ((df M-t)/t);refine r.cN ⟨w,lMn (by norm_num) (div_pos (sbP.mpr e.2) e.1),λ l hl=>?_⟩
  have i:l∈Ioo (1/2:Q) 2:=by
   have:=abs_lt.mp (hl.trans_le (mnL _ _));exact ⟨by linarith,by linarith⟩
  have h:l*t<=df M:=by
   have v:l-1< (df M-t)/t:=(abs_lt.mp (hl.trans_le (mnR _ _))).2;have u:=mLpR v e.1;rw[div_mul_cancel₀ _ e.1.ne'] at u;linarith
  have k:=(z51 d i e.1.le e.2.le h).1;dsimp only[sU1];rw[mul_comm t l,zc (dp d.hM) ⟨by nlinarith [i.1,e.1],h⟩,<-k]
 have j:HND (λ l=>sU1 d (t*l)) ((sol' d 1).1 ⟨t,iicC e⟩) (t⁻¹*t):=by rwa [inv_mul_cancel₀ e.1.ne']
 have m:=j.cM (inv_ne_zero e.1.ne');have o:(λ s=>sU1 d (t*(t⁻¹*s)))=sU1 d:=by funext s;rw[<-mAs,mul_inv_cancel₀ e.1.ne',oM]
 rw[o] at m;dsimp only[sUd];rwa [zc (dp d.hM) (iicC e)]
lemma vx {M:Q} (d:IDat M) {t:Q} (e:t∈Ioo (0:Q) (df M)):HND (sx1 d) (sxd d t) t:=by
 have z:(1:Q)∈Ioo (1/2:Q) 2:=⟨by norm_num,by norm_num⟩
 have r:HND (λ l=>(sol d l).2 ⟨t,iicC e⟩) ((sol' d 1).2 ⟨t,iicC e⟩) 1:=yg (yn d z).snd ⟨t,iicC e⟩
 have q:HND (λ l=>sx1 d (t*l)) ((sol' d 1).2 ⟨t,iicC e⟩) 1:=by
  let w:Q:=min (1/2) ((df M-t)/t);refine r.cN ⟨w,lMn (by norm_num) (div_pos (sbP.mpr e.2) e.1),λ l hl=>?_⟩
  have i:l∈Ioo (1/2:Q) 2:=by
   have:=abs_lt.mp (hl.trans_le (mnL _ _));exact ⟨by linarith,by linarith⟩
  have h:l*t<=df M:=by
   have v:l-1< (df M-t)/t:=(abs_lt.mp (hl.trans_le (mnR _ _))).2;have u:=mLpR v e.1;rw[div_mul_cancel₀ _ e.1.ne'] at u;linarith
  have k:=(z51 d i e.1.le e.2.le h).2;dsimp only[sx1];rw[mul_comm t l,zc (dp d.hM) ⟨by nlinarith [i.1,e.1],h⟩,<-k]
 have j:HND (λ l=>sx1 d (t*l)) ((sol' d 1).2 ⟨t,iicC e⟩) (t⁻¹*t):=by rwa [inv_mul_cancel₀ e.1.ne']
 have m:=j.cM (inv_ne_zero e.1.ne');have o:(λ s=>sx1 d (t*(t⁻¹*s)))=sx1 d:=by funext s;rw[<-mAs,mul_inv_cancel₀ e.1.ne',oM]
 rw[o] at m;dsimp only[sxd];rwa [zc (dp d.hM) (iicC e)]
lemma k28 {M:Q} (d:IDat M) {l s:Q} (r:l∈Ioo (1/2:Q) 2) (hs:s∈Ioo (0:Q) (df M)) (q:l*s< df M):(sol' d l).1 ⟨s,iicC hs⟩=s•sUd d (l*s)/\(sol' d l).2 ⟨s,iicC hs⟩=s•sxd d (l*s):=by
 have h:l*s∈Ioo (0:Q) (df M):=⟨mPs (by linarith [r.1]) hs.1,q⟩
 let t:Q:=min (min (l-1/2) (2-l)) ((df M-l*s)/s);have o:0< t:=lMn (lMn (sbP.mpr r.1) (sbP.mpr r.2)) (div_pos (sbP.mpr q) hs.1)
 have k:∀ e,|e-l| < t->e∈Ioo (1/2:Q) 2/\e*s<=df M:=λ e hl'=>by
  have h1:=abs_lt.mp (hl'.trans_le (mnL _ _));have h2:=abs_lt.mp (hl'.trans_le (mnR _ _));have z:=mLpR h2.2 hs.1;rw[div_mul_cancel₀ _ hs.1.ne'] at z;exact ⟨⟨by linarith [mnL (l-1/2) (2-l)],by linarith [mnR (l-1/2) (2-l)]⟩,by linarith⟩
 constructor
 · have w:=yg (yn d r).fst ⟨s,iicC hs⟩
   have v:HND (λ e=>sU1 d (s*e)) (s•sUd d (l*s)) l:=by
    have u:HND (sU1 d) (sUd d (l*s)) (s*l):=by rw[mul_comm s l];exact kn d h
    exact u.cM hs.1.ne'
   have m:HND (λ e=>(sol d e).1 ⟨s,iicC hs⟩) (s•sUd d (l*s)) l:=by
    refine v.cN ⟨t,o,λ e hl'=>?_⟩
    obtain ⟨j,i⟩:=k e hl';dsimp only[sU1];rw[mul_comm s e,zc (dp d.hM) ⟨by nlinarith [j.1,hs.1],i⟩]
    exact (z51 d j hs.1.le hs.2.le i).1
   exact w.unique m
 · have w:=yg (yn d r).snd ⟨s,iicC hs⟩
   have v:HND (λ e=>sx1 d (s*e)) (s•sxd d (l*s)) l:=by
    have u:HND (sx1 d) (sxd d (l*s)) (s*l):=by rw[mul_comm s l];exact vx d h
    exact u.cM hs.1.ne'
   have m:HND (λ e=>(sol d e).2 ⟨s,iicC hs⟩) (s•sxd d (l*s)) l:=by
    refine v.cN ⟨t,o,λ e hl'=>?_⟩
    obtain ⟨j,i⟩:=k e hl';dsimp only[sx1];rw[mul_comm s e,zc (dp d.hM) ⟨by nlinarith [j.1,hs.1],i⟩]
    exact (z51 d j hs.1.le hs.2.le i).2
   exact w.unique m
lemma z97 {M:Q} (d:IDat M) {t:Q} (e:t∈Ioo (0:Q) (df M)):HND (sUd d) (sUdd d t) t:=by
 have r:=yg (v5 d).fst ⟨t,iicC e⟩
 have i:HND (λ l=>t•sUd d (t*l)) ((sol'' d).1 ⟨t,iicC e⟩) 1:=by
  let z:Q:=min (1/2) ((df M-t)/t);refine r.cN ⟨z,lMn (by norm_num) (div_pos (sbP.mpr e.2) e.1),λ l hl=>?_⟩
  have h:l∈Ioo (1/2:Q) 2:=by
   have:=abs_lt.mp (hl.trans_le (mnL _ _));exact ⟨by linarith,by linarith⟩
  have u:l*t< df M:=by
   have w:=(abs_lt.mp (hl.trans_le (mnR _ _))).2;have v:=mLpR w e.1;rw[div_mul_cancel₀ _ e.1.ne'] at v;linarith
  rw[mul_comm t l];exact (k28 d h e u).1.symm
 have q:=i.const_smul t⁻¹;have o:(λ l=>t⁻¹•(t•sUd d (t*l)))=λ l=>sUd d (t*l):=by funext l;rw[sSm,inv_mul_cancel₀ e.1.ne',oSm]
 rw[o] at q;have j:HND (λ l=>sUd d (t*l)) (t⁻¹•(sol'' d).1 ⟨t,iicC e⟩) (t⁻¹*t):=by rwa [inv_mul_cancel₀ e.1.ne']
 have k:=j.cM (inv_ne_zero e.1.ne');have m:(λ s=>sUd d (t*(t⁻¹*s)))=sUd d:=by funext s;rw[<-mAs,mul_inv_cancel₀ e.1.ne',oM]
 rw[m,sSm,<-mul_inv,<-sq] at k;dsimp only[sUdd];rwa [zc (dp d.hM) (iicC e)]
lemma z41 {M:Q} (d:IDat M) {q:Q} (e:q∈Q1) {t:Q} (h:t∈Ioo (0:Q) (df M)):HasDerivAt (λ s=>sU1 d s ⟨q,e⟩) (sUd d t ⟨q,e⟩) t:=(y40 (kn d h) ⟨q,e⟩).tR
lemma z73 {M:Q} (d:IDat M) {t:Q} (e:t∈Ioo (0:Q) (df M)):HasDerivAt (sx1 d) (sxd d t) t:=(vx d e).tH
lemma zw {M:Q} (d:IDat M):Continuous (sU1 d):=(sol d 1).1.continuous.comp (zt (dp d.hM))
lemma ke {M:Q} (d:IDat M):ContinuousOn (sUd d) (Ioo 0 (df M)):=(continuousOn_inv₀.mono λ _ ht=>ht.1.ne').smul ((sol' d 1).1.continuous.comp (zt (dp d.hM))).continuousOn
lemma y25 {M:Q} (d:IDat M):ContinuousOn (sUdd d) (Ioo 0 (df M)):=((coI.pow 2).inv₀ λ _ ht=>pow_ne_zero 2 ht.1.ne').smul ((sol'' d).1.continuous.comp (zt (dp d.hM))).continuousOn
lemma jq {M:Q} (d:IDat M) {t:Q} (e:t∈Ioo (0:Q) (df M)):HasDerivAt (λ s=>oRC (sU1 d s)) (oRC (sUd d t)) t:=(HND.cL oRC (λ _ _=>mAd oRC _ _) (λ _ _=>mSm oRC _ _) zL1 (λ x=>by simpa using yr x) (kn d e)).tH
lemma z49 {M:Q} (d:IDat M) {t:Q} (e:t∈Ioo (0:Q) (df M)):HasDerivAt (λ s=>oRC (sUd d s)) (oRC (sUdd d t)) t:=(HND.cL oRC (λ _ _=>mAd oRC _ _) (λ _ _=>mSm oRC _ _) zL1 (λ x=>by simpa using yr x) (z97 d e)).tH
end
end SogaLocalSmooth
namespace SogaLocalRegularity
open MeasureTheory Set Filter Topology Function Polynomial
open scoped InnerProductSpace ENNReal
open ResolventHeat DiskOperator SogaRadial SogaBridge SogaAgmon SogaLocalOps SogaLocalKernels
open SogaLocalMild SogaLocalSmooth
noncomputable section
lemma hDr {T:Q->H →L[Z] H} {d:H →L[Z] H} {τ:Q} (e:HasDerivAt T d τ) (f:H):HasDerivAt (λ x=>T x f) (d f) τ:=by
 have h:=y9 e;refine (HND.cL (λ A:H →L[Z] H=>A f) (λ _ _=>rfl) (λ _ _=>rfl) (nNn f) (λ A=>by simpa [mul_comm] using A.le_opNorm f) h).tH
lemma yx {E:Type*} [NACG E] [NS Q E] {f:Q->E} {a b C:Q} (d:AEStronglyMeasurable f (volume.restrict (Ioo a b))) (hC:∀ᵐ x ∂volume.restrict (Ioo a b),‖f x‖<=C):IntegrableOn f (Ioo a b) volume:=by
 have:IsFiniteMeasure (volume.restrict (Ioo a b)):=⟨by rw[Measure.restrict_apply_univ,Real.volume_Ioo];exact ENNReal.ofReal_lt_top⟩
 exact Integrable.of_bound d C hC
lemma j11 {u v:CQ} (h:oRC u=oRC v):u=v:=by
 have a1:(oR (eQ u) (z0 u):Q->Z) =ᵐ[μq] (oR (eQ v) (z0 v):Q->Z):=by simpa [oRC] using Lp.ext_iff.mp h
 have w:∀ᵐ q ∂μq,eQ u q=eQ v q:=by
  filter_upwards [a1,z8 (z0 u),z8 (z0 v)] with q k h2 h3
  rw[h2,h3] at k;exact Complex.ofReal_injective k
 have e:∀ q∈Ioo (0:Q) 1,eQ u q=eQ v q:=by
  intro q i
  by_contra hne
  have hpos:0 < |eQ u q-eQ v q|:=abs_pos.mpr (sub_ne_zero.mpr hne);have hc:ContinuousAt (λ x=>eQ u x-eQ v x) q:=((z0 u).sub (z0 v)).continuousAt (iCn i.1 i.2)
  obtain ⟨j,t,l⟩:=mCa.mp hc (|eQ u q-eQ v q|/2) (by positivity)
  let r:Q:=min j (min q (1-q))/2
  have hr:0< r:=by
   have:0< min j (min q (1-q)):=lMn t (lMn i.1 (sbP.mpr i.2));positivity
  have m:Ioo (q-r) (q+r)⊆Ioc (0:Q) 1:=λ x hx=>by
   dsimp only[r] at hx;exact ⟨by linarith [mnR j (min q (1-q)),mnL q (1-q),hx.1,i.1],by linarith [mnR j (min q (1-q)),mnR q (1-q),hx.2,i.2]⟩
  have d:volume (Ioo (q-r) (q+r))=0:=by
   have k:μq (Ioo (q-r) (q+r))=0:=by
    refine measure_mono_null (λ x hx=>?_) w
    show eQ u x≠eQ v x
    have a0:dist x q< j:=by
     rw[rDe,abs_lt];have o:r< j:=by dsimp only[r];linarith [mnL j (min q (1-q))]
     exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hb:=l a0;rw[rDe] at hb;intro z;rw[z,sS,zero_sub,abs_neg] at hb;linarith
   rw[μq,Measure.restrict_apply mIo,inter_eq_left.mpr m] at k;exact k
  rw[Real.volume_Ioo] at d;have a3:(0:ENNReal)< ENNReal.ofReal ((q+r)-(q-r)):=ENNReal.ofReal_pos.mpr (by linarith)
  exact a3.ne d.symm
 have a2:EqOn (eQ u) (eQ v) Q1:=eoCl e (z0 u) (z0 v) iicC (closure_Ioo (by norm_num:(0:Q)≠1)).ge
 apply cmEx;intro ⟨q,i⟩;have k:=a2 i;simpa [eQ,i] using k
lemma zv {f g:Q->Q} (j:ContinuousOn f Q1) (i:ContinuousOn g Q1):oR f j=oR g i↔EqOn f g Q1:=by
 constructor
 · intro h
   let u:CQ:=⟨λ q=>f q.1,j.comp_continuous cSv λ q=>q.2⟩
   let v:CQ:=⟨λ q=>g q.1,i.comp_continuous cSv λ q=>q.2⟩
   have m:oRC u=oRC v:=by
    have t:oRC u=oR f j:=by
     change oR (eQ u) (z0 u)=oR f j;apply lpEx
     filter_upwards [z8 (z0 u),z8 j,aRm mIc] with q l k e
     rw[l,k];have d:q∈Q1:=iCoc e;simp[eQ,d,u]
    have r:oRC v=oR g i:=by
     change oR (eQ v) (z0 v)=oR g i;apply lpEx
     filter_upwards [z8 (z0 v),z8 i,aRm mIc] with q l k e
     rw[l,k];have d:q∈Q1:=iCoc e;simp[eQ,d,v]
    rw[t,r,h]
   intro q e;exact cAg (λ w:CQ=>w ⟨q,e⟩) (j11 m)
 · intro o;apply lpEx
   filter_upwards [z8 j,z8 i,aRm mIc] with q l k e
   rw[l,k,o (iCoc e)]
lemma jd {f:Q->Q} (d:ContinuousOn f Q1):oRC ⟨λ q=>f q.1,d.comp_continuous cSv λ q=>q.2⟩=oR f d:=by
 change oR (eQ ⟨λ q=>f q.1,_⟩) (z0 _)=oR f d
 apply lpEx
 filter_upwards [z8 (z0 _),z8 d,aRm mIc] with q j i h
 rw[j,i];have e:q∈Q1:=iCoc h;simp[eQ,e]
lemma ys (u:CQ):oRC u=oR (eQ u) (z0 u):=rfl
lemma y79 {f g:Q->Q} (e:ContinuousOn f Q1) (d:ContinuousOn g Q1):⟪oR f e,oR g d⟫_ℂ=((∫ q in (0:Q)..1,f q*g q:Q):Z):=by
 rw[L2.inner_def]
 have i:(∫ q,⟪(oR f e:Q->Z) q,(oR g d:Q->Z) q⟫_ℂ ∂μq)=∫ q,((f q*g q:Q):Z) ∂μq:=by
  refine iCa2 ?_
  filter_upwards [z8 e,z8 d] with q i h
  rw[i,h,rIa,cCj,<-cRm,mul_comm]
 have h:(∫ q,((f q*g q:Q):Z) ∂μq)=((∫ q,f q*g q ∂μq:Q):Z):=integral_ofReal;rw[i,h,jr]
lemma y0 {h:Q->Q} (o:ContinuousOn h Q1) {p:Q} (m:p∈Q1):HasDerivWithinAt (λ q=>∫ s in (0:Q)..q,h s) (h p) Q1 p:=by
 let i:Q->Q:=λ x=>h (max 0 (min x 1))
 have d:Continuous i:=o.comp_continuous (cCn.max (cId.min cCn)) λ x=>⟨lMl _ _,max_le (by norm_num) (mnR _ _)⟩
 have e:∀ x∈Q1,i x=h x:=λ x hx=>by
  dsimp only[i];rw[min_eq_left hx.2,mxR hx.1]
 have k:HasDerivAt (λ q=>∫ s in (0:Q)..q,i s) (i p) p:=iHdR (d.intervalIntegrable 0 p) (d.stronglyMeasurableAtFilter _ _) d.continuousAt
 have j:EqOn (λ q=>∫ s in (0:Q)..q,h s) (λ q=>∫ s in (0:Q)..q,i s) Q1:=by
  intro q l;refine iCg λ x hx=>?_
  rw[uOl l.1] at hx;exact (e x ⟨hx.1,hx.2.trans l.2⟩).symm
 rw[e p m] at k;exact k.hasDerivWithinAt.congr j (j m)
lemma j86 (f:H):P (P f)=P f :=
 cAg (λ T:H →L[Z] H=>T f) y19
lemma y6 {f:Q->Q} (d:ContinuousOn f Q1):P (oR f d)=oR (λ q=>f q-∫ x in (0:Q)..1,f x) (d.sub coC):=by
 have o:Pc (oR f d)=((∫ x in (0:Q)..1,f x:Q):Z)•one:=by rw[w7,wb d]
 have m:oR (λ _=>∫ x in (0:Q)..1,f x) coC=((∫ x in (0:Q)..1,f x:Q):Z)•one:=by
  apply lpEx
  filter_upwards [z8 coC,lpSm ((∫ x in (0:Q)..1,f x:Q):Z) one,y20,aRm mIc] with q l k j _
  rw[l,k,Pi.smul_apply,j,sEm,mO]
 change oR f d-Pc (oR f d)=_;rw[o,<-m];apply lpEx
 filter_upwards [lpSb (oR f d) (oR (λ _=>∫ x in (0:Q)..1,f x) coC),z8 d,z8 coC,z8 (f:=λ q=>f q-∫ x in (0:Q)..1,f x) (d.sub coC)] with q hs i h e
 rw[hs,Pi.sub_apply,i,h,e,cRs]
lemma z91 (g:H) (q:Q):rRe (P g) q=rRe g q:=by
 have e:repS (P g) q=repS g q:=by
  dsimp only[repS,potS];have d:P (P g)=P g:=cAg (λ T:H →L[Z] H=>T g) y19
  simp only[d]
 dsimp only[rRe];rw[e]
lemma j6 {g:Q->Q} (d:ContDiffOn Q 2 g Q1) (e:d1 g 1=0) (cL:ContinuousOn (λ q=>-L1 g q) Q1) {q:Q} (h:q∈Q1):rRe (oR (λ x=>-L1 g x) cL) q=g q-∫ x in (0:Q)..1,g x:=by
 have i:oR (rRe (oR (λ x=>-L1 g x) cL)) (zd _)=oR (λ x=>g x-∫ y in (0:Q)..1,g y) (d.continuousOn.sub coC):=by rw[zq (yp cL),vm d e,y6 d.continuousOn]
 exact (zv (zd _) (d.continuousOn.sub coC)).mp i h
lemma ze {m:Set Q} {F:Q->CQ} (u:ContinuousOn F m):ContinuousOn (λ p:Q × Q=>eQ (F p.2) p.1) (Q1×ˢm):=by
 rw[mCo];intro ⟨q₀,t₀⟩ ⟨hq₀,ht₀⟩ ε hε;obtain ⟨j,l,e⟩:=mCw.mp (u t₀ ht₀) (ε/2) (by positivity)
 obtain ⟨i,k,d⟩:=mCa.mp ((F t₀).continuous.continuousAt (x:=⟨q₀,hq₀⟩)) (ε/2) (by positivity)
 refine ⟨min j i,lMn l k,λ ⟨q,t⟩ ⟨hq,ht⟩ hd=>?_⟩
 have o:dist t t₀< j:=(lMr (dist q q₀) (dist t t₀)).trans_lt (hd.trans_le (mnL _ _));have r:dist (⟨q,hq⟩:Q1) ⟨q₀,hq₀⟩< i:=(lMl (dist q q₀) (dist t t₀)).trans_lt (hd.trans_le (mnR _ _))
 have w:|F t ⟨q,hq⟩-F t₀ ⟨q,hq⟩| < ε/2:=by
  have h:=e ht o;rw[dEn] at h;exact (cmNc (F t-F t₀) ⟨q,hq⟩).trans_lt h
 have v:|F t₀ ⟨q,hq⟩-F t₀ ⟨q₀,hq₀⟩| < ε/2:=by simpa [rDe] using d r
 change dist (eQ (F t) q) (eQ (F t₀) q₀)< ε;rw[rDe];simp only[eQ,hq,hq₀,↓reduceDIte]
 calc |F t ⟨q,hq⟩-F t₀ ⟨q₀,hq₀⟩|
      =|(F t ⟨q,hq⟩-F t₀ ⟨q,hq⟩)+(F t₀ ⟨q,hq⟩-F t₀ ⟨q₀,hq₀⟩)|:=by ring_nf
      _<=|F t ⟨q,hq⟩-F t₀ ⟨q,hq⟩|+|F t₀ ⟨q,hq⟩-F t₀ ⟨q₀,hq₀⟩|:=aAl _ _
      _< ε:=by linarith
lemma zh {o:Set Q} {F:Q->CQ} (hF:ContinuousOn F o):ContinuousOn (λ p:Q × Q=>pS (eQ (F p.2)) p.1) (Q1×ˢo):=by
 rw[mCo];intro ⟨q₀,t₀⟩ ⟨hq₀,ht₀⟩ ε hε;obtain ⟨j,l,h⟩:=mCw.mp (hF t₀ ht₀) ε (by positivity)
 obtain ⟨i,k,e⟩:=mCw.mp (za (z0 (F t₀)) q₀ hq₀) (ε/2) (by positivity)
 refine ⟨min j i,lMn l k,λ ⟨q,t⟩ ⟨hq,ht⟩ hd=>?_⟩
 have z:dist t t₀< j:=(lMr (dist q q₀) (dist t t₀)).trans_lt (hd.trans_le (mnL _ _));have a0:dist q q₀< i:=(lMl (dist q q₀) (dist t t₀)).trans_lt (hd.trans_le (mnR _ _));have a3:‖F t-F t₀‖< ε:=by simpa [dEn] using h ht z
 have h1:|pS (eQ (F t)) q-pS (eQ (F t₀)) q|<=(1/2)*‖F t-F t₀‖:=by
  have c1:ContinuousOn (λ d=>eQ (F t) (d*q)-∫ x in (0:Q)..1,eQ (F t) x) Q1:=((z0 (F t)).comp (cId.mul cCn).continuousOn λ d hθ=>⟨mL0 hθ.1 hq.1,mul_le_one₀ hθ.2 hq.1 hq.2⟩).sub coC
  have c2:ContinuousOn (λ d=>eQ (F t₀) (d*q)-∫ x in (0:Q)..1,eQ (F t₀) x) Q1:=((z0 (F t₀)).comp (cId.mul cCn).continuousOn λ d hθ=>⟨mL0 hθ.1 hq.1,mul_le_one₀ hθ.2 hq.1 hq.2⟩).sub coC
  have r:pS (eQ (F t)) q-pS (eQ (F t₀)) q=(1/4)*∫ d in (0:Q)..1,((eQ (F t) (d*q)-eQ (F t₀) (d*q))-∫ x in (0:Q)..1,(eQ (F t) x-eQ (F t₀) x)):=by
   dsimp only[pS]
   rw[<-mul_sub,<-iSb (c1.intervalIntegrable_of_Icc z1)
    (c2.intervalIntegrable_of_Icc z1)]
   congr 1;refine iCg λ d _=>?_
   rw[iSb ((z0 (F t)).intervalIntegrable_of_Icc z1)
    ((z0 (F t₀)).intervalIntegrable_of_Icc z1)]
   ring
  rw[r,aM,aOp (by norm_num:(0:Q)< 1/4)]
  have v:|∫ x in (0:Q)..1,(eQ (F t) x-eQ (F t₀) x)|<=‖F t-F t₀‖:=by
   have hi:=nIc (a:=(0:Q)) (b:=1) (f:=λ x=>eQ (F t) x-eQ (F t₀) x) (C:=‖F t-F t₀‖) (λ x hx=>by
     rw[uOcl z1] at hx;have w:x∈Q1:=iCoc hx;simp only[eQ,w,↓reduceDIte]
     exact cmNc (F t-F t₀) ⟨x,w⟩)
   simpa [rNa] using hi
  have u:|∫ d in (0:Q)..1,((eQ (F t) (d*q)-eQ (F t₀) (d*q))-∫ x in (0:Q)..1,(eQ (F t) x-eQ (F t₀) x))|<=2*‖F t-F t₀‖:=by
   have hi:=nIc (a:=(0:Q)) (b:=1) (f:=λ d=>(eQ (F t) (d*q)-eQ (F t₀) (d*q))-∫ x in (0:Q)..1,(eQ (F t) x-eQ (F t₀) x)) (C:=2*‖F t-F t₀‖) (λ d hθ=>by
     rw[uOcl z1] at hθ;have m:d*q∈Q1:=⟨mL0 hθ.1.le hq.1,mul_le_one₀ hθ.2 hq.1 hq.2⟩;rw[rNa]
     have a2:|eQ (F t) (d*q)-eQ (F t₀) (d*q)|<=‖F t-F t₀‖:=by
      simp only[eQ,m,↓reduceDIte];exact cmNc (F t-F t₀) ⟨d*q,m⟩
     exact (abs_sub _ _).trans (by linarith))
   simpa [rNa] using hi
  linarith
 have h2:|pS (eQ (F t₀)) q-pS (eQ (F t₀)) q₀| < ε/2:=by simpa [rDe] using e hq a0
 rw[rDe]
 calc |pS (eQ (F t)) q-pS (eQ (F t₀)) q₀|
      =|(pS (eQ (F t)) q-pS (eQ (F t₀)) q)+(pS (eQ (F t₀)) q-pS (eQ (F t₀)) q₀)|:=by ring_nf
      _<=|pS (eQ (F t)) q-pS (eQ (F t₀)) q|+|pS (eQ (F t₀)) q-pS (eQ (F t₀)) q₀|:=aAl _ _
      _< ε:=by linarith
lemma k1 {i:Set Q} {G:Q × Q->Q} (hG:ContinuousOn G (Q1×ˢi)):ContinuousOn (λ p:Q × Q=>∫ θ in (0:Q)..1,θ*G (θ*p.1,p.2)) (Q1×ˢi):=by
 rw[mCo];intro ⟨q₀,t₀⟩ ⟨hq₀,ht₀⟩ ε hε
 have v:∀ θ∈Q1,∃ r> 0,∀ z∈Q1×ˢi,dist z (θ*q₀,t₀)< r->|G z-G (θ*q₀,t₀)| < ε/2:=by
  intro θ d;have u:(θ*q₀,t₀)∈Q1×ˢi:=⟨⟨mL0 d.1 hq₀.1,mul_le_one₀ d.2 hq₀.1 hq₀.2⟩,ht₀⟩;obtain ⟨r,hr,a2⟩:=mCw.mp (hG (θ*q₀,t₀) u) (ε/2) (by positivity)
  exact ⟨r,hr,λ z hz hdz=>by simpa [rDe] using a2 hz hdz⟩
 choose r_of hr_pos hr_bd using v
 have o:Q1⊆⋃ θ:Q1,Metric.ball (θ.1:Q) (r_of θ.1 θ.2/4):=λ θ d=>mem_iUnion.mpr ⟨⟨θ,d⟩,Metric.mem_ball_self (by have:=hr_pos θ d;positivity)⟩
 obtain ⟨l,h⟩:=iCp.elim_finite_subcover (λ θ:Q1=>Metric.ball (θ.1:Q) (r_of θ.1 θ.2/4)) (λ _=>Metric.isOpen_ball) o
 have k:l.Nonempty:=by
  by_contra hemp;rw[Finset.not_nonempty_iff_eq_empty] at hemp
  have h0:(0:Q)∈Q1:=⟨lRf,by norm_num⟩
  have:=h h0;simp[hemp] at this
 let e:Q:=l.inf' k λ θ=>r_of θ.1 θ.2/4
 have m:0< e:=(Finset.lt_inf'_iff k).mpr λ θ _=>by have:=hr_pos θ.1 θ.2;positivity
 refine ⟨e,m,λ ⟨q,t⟩ ⟨hq,ht⟩ hd=>?_⟩
 have c1:ContinuousOn (λ θ=>θ*G (θ*q,t)) Q1:=coI.mul (hG.comp ((cId.mul cCn).prodMk cCn).continuousOn λ θ d=>⟨⟨mL0 d.1 hq.1,mul_le_one₀ d.2 hq.1 hq.2⟩,ht⟩)
 have c2:ContinuousOn (λ θ=>θ*G (θ*q₀,t₀)) Q1:=coI.mul (hG.comp ((cId.mul cCn).prodMk cCn).continuousOn λ θ d=>⟨⟨mL0 d.1 hq₀.1,mul_le_one₀ d.2 hq₀.1 hq₀.2⟩,ht₀⟩)
 rw[rDe,<-iSb (c1.intervalIntegrable_of_Icc z1)
  (c2.intervalIntegrable_of_Icc z1)]
 have w:∀ θ∈Q1,|θ*G (θ*q,t)-θ*G (θ*q₀,t₀)| < ε:=by
  intro θ d;obtain ⟨θᵢ,hθᵢ_mem,j⟩:=mem_iUnion₂.mp (h d);have a1:e<=r_of θᵢ.1 θᵢ.2/4:=Finset.inf'_le _ hθᵢ_mem;have a0:|θ-θᵢ.1| < r_of θᵢ.1 θᵢ.2/4:=by simpa [Metric.mem_ball,rDe] using j
  have a9:|q-q₀| < r_of θᵢ.1 θᵢ.2/4:=by
   have:dist q q₀< e:=(lMl (dist q q₀) (dist t t₀)).trans_lt hd;rw[rDe] at this;linarith
  have a8:|t-t₀| < r_of θᵢ.1 θᵢ.2/4:=by
   have:dist t t₀< e:=(lMr (dist q q₀) (dist t t₀)).trans_lt hd;rw[rDe] at this;linarith
  have a5:dist (θ*q,t) (θᵢ.1*q₀,t₀)< r_of θᵢ.1 θᵢ.2:=by
   rw[pDe,max_lt_iff,rDe,rDe];refine ⟨?_,by linarith⟩
   have h1:|θ*q-θᵢ.1*q₀|=|(θ-θᵢ.1)*q+θᵢ.1*(q-q₀)|:=by ring_nf
   rw[h1]
   have h2:|(θ-θᵢ.1)*q|<=|θ-θᵢ.1|:=by
    rw[aM,aOn hq.1];exact (mNl hq.2 (aNn _)).trans (by simp)
   have h3:|θᵢ.1*(q-q₀)|<=|q-q₀|:=by
    rw[aM,aOn θᵢ.2.1];exact (mNr θᵢ.2.2 (aNn _)).trans (by simp)
   exact (aAl _ _).trans_lt (by linarith)
  have a4:dist (θ*q₀,t₀) (θᵢ.1*q₀,t₀)< r_of θᵢ.1 θᵢ.2:=by
   rw[pDe,dist_self,mxL dist_nonneg,rDe];have h1:|θ*q₀-θᵢ.1*q₀|=|θ-θᵢ.1| * q₀:=by rw[<-sub_mul,aM,aOn hq₀.1]
   rw[h1];exact ((mNl hq₀.2 (aNn (θ-θᵢ.1))).trans_eq (mO _)).trans_lt (by linarith [hr_pos θᵢ.1 θᵢ.2])
  have b4:=hr_bd θᵢ.1 θᵢ.2 (θ*q,t) ⟨⟨mL0 d.1 hq.1,mul_le_one₀ d.2 hq.1 hq.2⟩,ht⟩ a5;have b3:=hr_bd θᵢ.1 θᵢ.2 (θ*q₀,t₀) ⟨⟨mL0 d.1 hq₀.1,mul_le_one₀ d.2 hq₀.1 hq₀.2⟩,ht₀⟩ a4
  have b5:|G (θ*q,t)-G (θ*q₀,t₀)| < ε:=by
   have:G (θ*q,t)-G (θ*q₀,t₀)=(G (θ*q,t)-G (θᵢ.1*q₀,t₀))-(G (θ*q₀,t₀)-G (θᵢ.1*q₀,t₀)):=by ring
   rw[this];exact (abs_sub _ _).trans_lt (by linarith)
  rw[<-mul_sub,aM,aOn d.1];exact (mNr d.2 (aNn _)).trans_lt (by linarith)
 have b2:|∫ θ in (0:Q)..1,(θ*G (θ*q,t)-θ*G (θ*q₀,t₀))|<=∫ θ in (0:Q)..1,|θ*G (θ*q,t)-θ*G (θ*q₀,t₀)|:=by
  simpa [rNa] using nIl (f:=λ θ=>θ*G (θ*q,t)-θ*G (θ*q₀,t₀)) (μ:=volume) (by norm_num)
 have a3:(∫ θ in (0:Q)..1,|θ*G (θ*q,t)-θ*G (θ*q₀,t₀)|)< ∫ _ in (0:Q)..1,ε:=intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num) (c1.sub c2).abs coC (λ θ d=>(w θ (iCoc d)).le) ⟨1/2,⟨by norm_num,by norm_num⟩,w (1/2) ⟨by norm_num,by norm_num⟩⟩
 rw[iCt,sEm] at a3;linarith
lemma z17 {g:Q->Q} (hg:ContDiffOn Q 2 g Q1) (d5:d1 g 1=0) {τ:Q} (d4:0< τ) :
  let k:CQ:=⟨λ q=>g q.1,hg.continuousOn.comp_continuous cSv λ q=>q.2⟩
  ‖rCLM (gen S τ (oRC k))‖<=2*‖k‖:=by
 intro k
 have cL:ContinuousOn (λ q=>-L1 g q) Q1:=by
  have c1:ContinuousOn (d1 g) Q1:=(show ContDiffOn Q 1 (d1 g) Q1 from hg.derivWithin (udQ) (by norm_num)).continuousOn
  have c2:ContinuousOn (d2 g) Q1:=(show ContDiffOn Q 0 (d2 g) Q1 from (show ContDiffOn Q 1 (d1 g) Q1 from hg.derivWithin (udQ) (by norm_num)).derivWithin (udQ) (by norm_num)).continuousOn
  exact (coC.mul ((coI.mul c2).add c1)).neg
 let f:H:=oR (λ q=>-L1 g q) cL
 have r:IRH f:=yp cL;have d6:S f=P (oRC k):=by rw[jd hg.continuousOn];exact vm hg d5
 have j:∀ {s:Q},0< s->heat S s f=gen S s (oRC k):=λ {s} hs=>by
  have h1:heat S s f=(gen S s*S) f:=cAg (λ T:H →L[Z] H=>T f) (kg hs)
  rw[h1];change gen S s (S f)=_;rw[d6,z78 hs]
 have a1:∀ {s:Q},0< s->gen2 s (oRC k)=gen S s f:=λ {s} hs=>by
  have h1:gen2 s (oRC k)=gen2 s (P (oRC k)):=by
   dsimp only[gen2];change gen S (s/2) (gen S (s/2) (oRC k))=gen S (s/2) (gen S (s/2) (P (oRC k)));rw[z78 (hfP hs)]
  rw[h1,<-d6]
  have h2:gen2 s*S=gen S s:=by
   dsimp only[gen2];rw[mAs,<-kg (hfP hs),<-w4 (hfP hs) (hfP hs),add_halves]
  exact cAg (λ T:H →L[Z] H=>T f) h2
 let T:Q:=τ+1;have hT:0< T:=by positivity
 let v (q s:Q):Q:=rRe (hCv hT f 1 (clD hT s)) q
 have d:∀ {s:Q},s∈Ioo 0 T->∀ q,v q s=rRe (gen S s (oRC k)) q:=λ {s} hs q=>by
  dsimp only[v];rw[zc hT (iicC hs)];change rRe (if s=0 then P f else heat S (max (1:Q) (1/4)*s) f) q=_;rw[if_neg hs.1.ne',mxL (by norm_num),oM,j hs.1]
 have d9:∀ q∈Q1,v q 0=g q-∫ x in (0:Q)..1,g x:=λ q hq=>by
  dsimp only[v];rw[zc hT ⟨lRf,hT.le⟩];change rRe (if (0:Q)=0 then P f else _) q=_;rw[if_pos rfl,z91];exact j6 hg d5 cL hq
 have i:C21_1D (Ioo 0 T) (Ico 0 T) v:=by
  have h1:ContinuousOn (uncurry v) (Q1×ˢIco 0 T):=by
   have hc:Continuous (λ s=>rCLM (hCv hT f 1 (clD hT s))):=rCLM.continuous.comp ((hCv hT f 1).continuous.comp (zt hT))
   exact (ze hc.continuousOn).congr λ ⟨q,s⟩ ⟨hq,_⟩=>by
    simp only[uncurry,eQ,hq,↓reduceDIte,ja,v]
  have h2:∀ s∈Ioo 0 T,ContDiffOn Q 2 (v · s) Q1:=λ s hs=>(y56 hs.1 (y3 k)).1.congr λ q _=>d hs q
  have a4:∀ s∈Ioo 0 T,∀ q∈Q1,d1 (v · s) q=-pS (eQ (rCLM (gen S s f))) q:=λ s hs q hq=>by
   have e:gen S s (oRC k)=oR (eQ (rCLM (gen S s f))) (z0 _):=by
    rw[<-j hs.1]
    have e3:heat S s f=S (gen S s f) :=
     cAg (λ T:H →L[Z] H=>T f) (ya S zn hs.1)
    rw[e3,<-zq (je hs.1 r)];exact (zv (zd _) (z0 _)).mpr λ x hx=>by simp[eQ,hx,ja]
   have b7:d1 (v · s) q=d1 (rRe (oR (eQ (rCLM (gen S s f))) (z0 _))) q:=by
    refine dvCg (λ x _=>?_) (by rw[d hs q,e])
    rw[d hs x,e]
   rw[b7,zp (z0 _) hq]
  have h3:ContinuousOn (λ p:Q × Q=>d1 (v · p.2) p.1) (Q1×ˢIoo 0 T):=by
   have hF:ContinuousOn (λ s=>rCLM (gen S s f)) (Ioo 0 T):=λ s hs=>((z3 s hs.1).clm_apply continuousWithinAt_const).mono λ x hx=>hx.1
   exact (zh hF).neg.congr λ ⟨q,s⟩ ⟨hq,hs⟩=>a4 s hs q hq
  have a3:∀ s∈Ioo 0 T,∀ q∈Q1,d2 (v · s) q=(1/4)*∫ θ in (0:Q)..1,θ*pS (eQ (rCLM (gen2 s f))) (θ*q):=λ s hs q hq=>by
   have e:gen S s (oRC k)=oR (rRe (gen S s f)) (zd _):=by
    rw[<-j hs.1,zq (je hs.1 r)];exact cAg (λ T:H →L[Z] H=>T f) (ya S zn hs.1)
   have t:gen S s f=oR (eQ (rCLM (gen2 s f))) (z0 _):=by
    have e2:gen S s f=S (gen2 s f):=cAg (λ T:H →L[Z] H=>T f) (y92 hs.1).symm
    rw[e2,<-zq (j28 hs.1 r)];exact (zv (zd _) (z0 _)).mpr λ x hx=>by simp[eQ,hx,ja]
   have b9:ContDiffOn Q 1 (rRe (gen S s f)) Q1:=by rw[t];exact jw (z0 _)
   have b2:∀ x∈Q1,d1 (rRe (gen S s f)) x=-pS (eQ (rCLM (gen2 s f))) x:=λ x hx=>by
    rw[t];exact zp (z0 _) hx
   have b3:d2 (v · s) q=d2 (rRe (oR (rRe (gen S s f)) (zd _))) q:=by
    refine dvCg (λ x hx=>?_) (by
     refine dvCg (λ y _=>?_) (by rw[d hs q,e])
     rw[d hs y,e])
    refine dvCg (λ y _=>?_) (by rw[d hs x,e])
    rw[d hs y,e]
   rw[b3,qx b9 hq]
   have d0:(∫ θ in (0:Q)..1,θ*d1 (rRe (gen S s f)) (θ*q))=-(∫ θ in (0:Q)..1,θ*pS (eQ (rCLM (gen2 s f))) (θ*q)):=by
    rw[<-iNg];refine iCg λ θ hθ=>?_
    rw[uOl z1] at hθ;rw[b2 (θ*q) ⟨mL0 hθ.1 hq.1,mul_le_one₀ hθ.2 hq.1 hq.2⟩];ring
   rw[d0];ring
  have h4:ContinuousOn (λ p:Q × Q=>d2 (v · p.2) p.1) (Q1×ˢIoo 0 T):=by
   have e4:ContinuousOn (λ s=>rCLM (gen2 s f)) (Ioo 0 T):=by
    intro s hs;have e6:ContinuousAt (λ x=>gen2 x f) s:=((kh hs.1).continuousAt).clm_apply cAc
    exact (rCLM.continuous.continuousAt.comp e6).continuousWithinAt
   exact (coC.mul (k1 (zh e4))).congr λ ⟨q,s⟩ ⟨hq,hs⟩=>a3 s hs q hq
  have m:∀ q∈Q1,∀ s∈Ioo 0 T,HasDerivAt (v q) (-rRe (gen S s f) q) s:=λ q hq s hs=>by
   have hH:HasDerivAt (λ x=>heat S x f) (-gen S s f) s:=hDr (zs hs.1) f
   have hC:HasDerivAt (λ x=>rCLM (heat S x f)) (rCLM (-gen S s f)) s:=rCLM.hasFDerivAt.comp_hasDerivAt s hH
   have a8:HasDerivAt (λ x=>(rCLM (heat S x f)) ⟨q,hq⟩) ((rCLM (-gen S s f)) ⟨q,hq⟩) s:=by simpa [Function.comp_def,ContinuousMap.evalCLM_apply] using (ContinuousMap.evalCLM Q (⟨q,hq⟩:Q1)).hasFDerivAt.comp_hasDerivAt s hC
   have c3:(λ x=>(rCLM (heat S x f)) ⟨q,hq⟩) =ᶠ[𝓝 s] v q:=by
    filter_upwards [ioO.mem_nhds hs] with x hx
    show rRe (heat S x f) q=v q x
    rw[d hx q,j hx.1]
   have a6:(rCLM (-gen S s f)) ⟨q,hq⟩=-rRe (gen S s f) q:=by
    have:=mNg rCLM (gen S s f);exact cAg (λ w:CQ=>w ⟨q,hq⟩) this
   rw[a6] at a8;exact a8.congr_of_eventuallyEq c3.symm
  have h5:∀ q∈Q1,ContDiffOn Q 1 (v q) (Ioo 0 T):=λ q hq=>by
   rw[cd1 (ioO.uniqueDiffOn)];refine ⟨λ s hs=>(m q hq s hs).differentiableAt.differentiableWithinAt,?_⟩
   have hF:ContinuousOn (λ s=>rCLM (gen S s f)) (Ioo 0 T):=λ s hs=>((z3 s hs.1).clm_apply continuousWithinAt_const).mono λ x hx=>hx.1
   have e1:ContinuousOn (λ s=>-rRe (gen S s f) q) (Ioo 0 T):=((ContinuousMap.evalCLM Q (⟨q,hq⟩:Q1)).continuous.comp_continuousOn hF).neg
   exact e1.congr λ s hs=>by
    rw[derivWithin_of_isOpen ioO hs,(m q hq s hs).deriv]
  have h6:ContinuousOn (λ p:Q × Q=>deriv (v p.1) p.2) (Q1×ˢIoo 0 T):=by
   have hF:ContinuousOn (λ s=>rCLM (gen S s f)) (Ioo 0 T):=λ s hs=>((z3 s hs.1).clm_apply continuousWithinAt_const).mono λ x hx=>hx.1
   exact (ze hF).neg.congr λ ⟨q,s⟩ ⟨hq,hs⟩=>by
    change deriv (v q) s=-eQ (rCLM (gen S s f)) q;rw[(m q hq s hs).deriv];simp[eQ,hq,ja]
  exact ⟨h1,h2,h3,h4,h5,h6⟩
 have b6:∀ s∈Ioo 0 T,d1 (v · s) 1=0:=λ s hs=>by
  dsimp only[d1];rw[dvCg (λ x _=>d hs x) (d hs 1)]
  exact (y56 hs.1 (y3 k)).2.1
 have b1:∀ q∈Ico (0:Q) 1,∀ s∈Ioo 0 T,deriv (v q) s=L1 (v · s) q:=λ q hq s hs=>by
  have u:q∈Q1:=iCco hq
  have d3:deriv (v q) s=-rRe (gen S s f) q:=by
   have hH:HasDerivAt (λ x=>heat S x f) (-gen S s f) s:=hDr (zs hs.1) f
   have a8:HasDerivAt (λ x=>(rCLM (heat S x f)) ⟨q,u⟩) ((rCLM (-gen S s f)) ⟨q,u⟩) s:=by simpa [Function.comp_def,ContinuousMap.evalCLM_apply] using (ContinuousMap.evalCLM Q (⟨q,u⟩:Q1)).hasFDerivAt.comp_hasDerivAt s (rCLM.hasFDerivAt.comp_hasDerivAt s hH)
   have c3:(λ x=>(rCLM (heat S x f)) ⟨q,u⟩) =ᶠ[𝓝 s] v q:=by
    filter_upwards [ioO.mem_nhds hs] with x hx
    show rRe (heat S x f) q=v q x;rw[d hx q,j hx.1]
   have a6:(rCLM (-gen S s f)) ⟨q,u⟩=-rRe (gen S s f) q :=
    cAg (λ w:CQ=>w ⟨q,u⟩) (mNg rCLM (gen S s f))
   rw[a6] at a8;exact (a8.congr_of_eventuallyEq c3.symm).deriv
  have c9:L1 (v · s) q=-rRe (gen2 s (oRC k)) q:=by
   have h1:d1 (v · s) =ᶠ[𝓝[Q1] q] d1 (rRe (gen S s (oRC k))):=Eventually.of_forall λ x=>dvCg (λ y _=>d hs y) (d hs x)
   have d7:d1 (v · s) q=d1 (rRe (gen S s (oRC k))) q:=dvCg (λ y _=>d hs y) (d hs q)
   have e5:d2 (v · s) q=d2 (rRe (gen S s (oRC k))) q:=dvCg (λ y _=>dvCg (λ z _=>d hs z) (d hs y)) d7
   dsimp only[L1];rw[d7,e5];exact (y56 hs.1 (y3 k)).2.2 q u
  rw[d3,c9,a1 hs.1]
 have c6:|∫ x in (0:Q)..1,g x|<=‖k‖:=by
  have hi:=nIc (a:=(0:Q)) (b:=1) (f:=g) (C:=‖k‖) (λ x hx=>by
    rw[uOcl z1] at hx
    exact cmNc k ⟨x,iCoc hx⟩)
  simpa [rNa] using hi
 have o:∀ (sgn:Q),sgn=1\/sgn=-1->∀ ε> 0,∀ q∈Q1,0< (‖k‖+ε)+sgn*((∫ x in (0:Q)..1,g x)+v q τ):=by
  intro sgn c8 ε f0 q hq;let U (x s:Q):Q:=(‖k‖+ε)+sgn*((∫ y in (0:Q)..1,g y)+v x s)
  have l:∀ s,∀ x∈Q1,d1 (U · s) x=sgn*d1 (v · s) x:=λ s x hx=>by
   have h1:(U · s)=λ y=>((‖k‖+ε)+sgn*∫ y in (0:Q)..1,g y)+sgn*v y s:=by funext y;dsimp only[U];ring
   rw[h1];dsimp only[d1];have c7:=dvCa (s:=Q1) (x:=x) ((‖k‖+ε)+sgn*∫ y in (0:Q)..1,g y) (f:=λ y=>sgn*v y s)
   rw[c7,derivWithin_const_mul_field]
  have a0:∀ s,∀ x∈Q1,d2 (U · s) x=sgn*d2 (v · s) x:=λ s x hx=>by
   dsimp only[d2];rw[dvCg (λ y hy=>l s y hy) (l s x hx),derivWithin_const_mul_field]
  have b5:C21_1D (Ioo 0 T) (Ico 0 T) U:=by
   refine ⟨coC.add (coC.mul (coC.add i.1)),λ s hs=>cdC.add (cdC.mul (cdC.add (i.2.1 s hs))),(coC.mul i.2.2.1).congr λ ⟨x,s⟩ ⟨hx,_⟩=>l s x hx,(coC.mul i.2.2.2.1).congr λ ⟨x,s⟩ ⟨hx,_⟩=>a0 s x hx,λ x hx=>cdC.add (cdC.mul (cdC.add (i.2.2.2.2.1 x hx))),?_⟩
   refine ((coC (c:=sgn)).mul i.2.2.2.2.2).congr λ ⟨x,s⟩ ⟨hx,hs⟩=>?_
   have hd:HasDerivAt (v x) (deriv (v x) s) s:=((i.2.2.2.2.1 x hx).differentiableOn (by norm_num) s hs).differentiableAt (ioO.mem_nhds hs) |>.hasDerivAt
   have a7:HasDerivAt (U x) (sgn*deriv (v x) s) s:=by
    have h:=((hd.const_add (∫ y in (0:Q)..1,g y)).const_mul sgn).const_add (‖k‖+ε);simpa [U] using h
   exact a7.deriv
  have b8:∀ s∈Ioo 0 T,d1 (U · s) 1=0:=λ s hs=>by
   rw[l s 1 ⟨by norm_num,lRf⟩,b6 s hs,mZ]
  have a5:∀ x∈Q1,0< U x 0:=λ x hx=>by
   dsimp only[U];rw[d9 x hx,add_sub_cancel];have e0:|g x|<=‖k‖:=cmNc k ⟨x,hx⟩;rcases c8 with rfl | rfl <;> linarith [abs_le.mp e0]
  have b4:∀ x∈Ico (0:Q) 1,∀ s∈Ioo 0 T,deriv (U x) s=L1 (U · s) x-4*x*d1 (U · s) x*0-0*U x s:=λ x hx s hs=>by
   have c0:x∈Q1:=iCco hx;have hd:HasDerivAt (v x) (deriv (v x) s) s:=((i.2.2.2.2.1 x c0).differentiableOn (by norm_num) s hs).differentiableAt (ioO.mem_nhds hs) |>.hasDerivAt
   have a7:HasDerivAt (U x) (sgn*deriv (v x) s) s:=by
    have h:=((hd.const_add (∫ y in (0:Q)..1,g y)).const_mul sgn).const_add (‖k‖+ε);simpa [U] using h
   rw[a7.deriv,b1 x hx s hs];dsimp only[L1];rw[l s x c0,a0 s x c0];ring
  exact z28 hT b5 b8 a5 coC coC b4 q hq τ ⟨d4,by linarith⟩
 rw[cmNl _ (by positivity)]
 intro ⟨q,hq⟩
 have c5:|(∫ x in (0:Q)..1,g x)+v q τ|<=‖k‖:=by
  rw[abs_le];constructor
  · by_contra hlt;push Not at hlt
    have h1:=o 1 (Or.inl rfl) ((-(‖k‖+((∫ x in (0:Q)..1,g x)+v q τ)))/2) (by linarith) q hq
    linarith
  · by_contra hlt;push Not at hlt
    have h1:=o (-1) (Or.inr rfl) ((((∫ x in (0:Q)..1,g x)+v q τ)-‖k‖)/2) (by linarith) q hq
    linarith
 have b0:rCLM (gen S τ (oRC k)) ⟨q,hq⟩=v q τ:=(d ⟨d4,by linarith⟩ q).symm
 rw[b0,rNa];have h1:|v q τ|=|((∫ x in (0:Q)..1,g x)+v q τ)-∫ x in (0:Q)..1,g x|:=by ring_nf
 rw[h1];exact (abs_sub _ _).trans (by linarith)
lemma z75 (f:CQ) {ε:Q} (j:0< ε):∃ g:Q->Q,ContDiffOn Q 2 g Q1/\d1 g 1=0/\∀ q:Q1,|f q-g q.1| < ε:=by
 let h:Q->Q:=λ x=>eQ f (1-√x)
 have u:ContinuousOn h Q1:=by
  refine (z0 f).comp (cCn.sub coSq).continuousOn λ x hx=>?_
  have r:√x<=1:=by rw[<-Real.sqrt_one];exact sLs hx.2
  exact ⟨by linarith,by linarith [sNn x]⟩
 obtain ⟨p,t⟩:=exists_polynomial_near_of_continuousOn 0 1 h u ε j;let g:Q->Q:=λ q=>p.eval ((1-q)^2)
 have d:ContDiff Q 2 (λ x:Q=>p.eval x):=by
  refine Polynomial.induction_on' p (λ p₁ p₂ h₁ h₂=>?_) (λ n a=>?_)
  · simpa [Polynomial.eval_add] using h₁.add h₂
  · simpa [Polynomial.eval_monomial] using contDiff_const.mul (contDiff_id.pow n)
 refine ⟨g,?_,?_,?_⟩
 · have e:ContDiff Q 2 (λ q:Q=>(1-q)^2):=(contDiff_const.sub contDiff_id).pow 2
   exact (d.comp e).contDiffOn
 · have m:HasDerivAt (λ q:Q=>(1-q)^2) (2*(1-1)^1*(-1)) 1:=by
    have i:HasDerivAt (λ q:Q=>1-q) (-1) 1:=((hasDerivAt_const (1:Q) (1:Q)).sub (hdI (1:Q))).congr_deriv (by ring)
    exact i.pow 2
   have l:=((d.differentiable (by norm_num) ((1-1)^2)).hasDerivAt).comp 1 m
   have o:HasDerivAt g 0 1:=l.congr_deriv (by ring)
   exact o.hasDerivWithinAt.derivWithin (udQ 1 ⟨by norm_num,lRf⟩)
 · intro ⟨q,hq⟩
   have hx:(1-q)^2∈Q1:=⟨sqN _,by nlinarith [hq.1,hq.2]⟩
   have i:=t ((1-q)^2) hx;have e:√((1-q)^2)=1-q:=sSq (by linarith [hq.2])
   have k:h ((1-q)^2)=f ⟨q,hq⟩:=by dsimp only[h];rw[e,sub_sub_cancel];simp[eQ,hq]
   rw[k,abs_sub_comm] at i;exact i
def hC (τ:Q) (f:CQ):CQ :=
 if 0< τ then rCLM (gen S τ (oRC f))
 else f-⟨λ _=>∫ q in (0:Q)..1,eQ f q,cCn⟩
lemma z21 (τ:Q) (f:CQ):oRC (hC τ f)=if 0< τ then heat S τ (oRC f) else P (oRC f):=by
 by_cases hτ:0< τ
 · simp only[hC,if_pos hτ]
   rw[yw (je hτ (y3 f))];exact cAg (λ T:H →L[Z] H=>T (oRC f)) (ya S zn hτ).symm
 · simp only[hC,if_neg hτ]
   change oR (eQ (f-⟨λ _=>∫ q in (0:Q)..1,eQ f q,cCn⟩)) (z0 _)=P (oR (eQ f) (z0 f))
   rw[y6 (z0 f)];exact (zv _ _).mpr λ q hq=>by simp[eQ,hq]
lemma k8 (τ:Q) (f:CQ):‖hC τ f‖<=2*‖f‖:=by
 by_cases hτ:0< τ
 · simp only[hC,if_pos hτ]
   by_contra hgt;push Not at hgt
   let h:Q:=(3/2)*(1+1/√τ)+2;have i:0< h:=by positivity
   let ε:Q:=(‖rCLM (gen S τ (oRC f))‖-2*‖f‖)/(2*h);have j:0< ε:=by positivity
   obtain ⟨g,w,r,o⟩:=z75 f j;let e:CQ:=⟨λ q=>g q.1,w.continuousOn.comp_continuous cSv λ q=>q.2⟩
   have d:‖f-e‖<=ε:=by rw[cmNl _ j.le];intro q;exact (o q).le
   have l:‖e‖<=‖f‖+ε:=by
    have:=nSl f (f-e);simp only[sub_sub_cancel] at this;linarith
   have h1:‖rCLM (gen S τ (oRC e))‖<=2*‖e‖:=z17 w r hτ
   have h2:‖rCLM (gen S τ (oRC (f-e)))‖<=(3/2)*(1+1/√τ)*‖f-e‖:=by
    have z:=y13 hτ (oRC (f-e));have hb:=yr (f-e);exact z.trans (mNl hb (by positivity))
   have m:rCLM (gen S τ (oRC f))=rCLM (gen S τ (oRC e))+rCLM (gen S τ (oRC (f-e))):=by rw[<-mAd,<-mAd,<-mAd,add_sub_cancel]
   have t:=(cAg norm m).le.trans (nAl _ _);have u:h*ε=(‖rCLM (gen S τ (oRC f))‖-2*‖f‖)/2:=by dsimp only[ε];field_simp[i.ne']
   have h3:(3/2)*(1+1/√τ)*‖f-e‖+2*ε<=h*ε:=by
    have z:=mNl d (show 0<=(3/2)*(1+1/√τ) by positivity)
    dsimp only[h];linarith
   linarith
 · simp only[hC,if_neg hτ]
   have v:|∫ q in (0:Q)..1,eQ f q|<=‖f‖:=by
    have hi:=nIc (a:=(0:Q)) (b:=1) (f:=eQ f) (C:=‖f‖) (λ x hx=>by
      rw[uOcl z1] at hx;have k:x∈Q1:=iCoc hx
      simp only[eQ,k,↓reduceDIte];exact cmNc f ⟨x,k⟩)
    simpa [rNa] using hi
   rw[cmNl _ (by positivity)];intro q
   change |f q-∫ x in (0:Q)..1,eQ f x|<=2*‖f‖;have a0:|f q|<=‖f‖:=by simpa [rNa] using cmNc f q
   exact (abs_sub _ _).trans (by linarith)
lemma j88 (τ:Q) (e d:CQ):hC τ (e-d)=hC τ e-hC τ d:=by
 by_cases hτ:0< τ
 · simp only[hC,if_pos hτ,mSb]
 · simp only[hC,if_neg hτ]
   apply cmEx;intro q;change (e q-d q)-∫ x in (0:Q)..1,eQ (e-d) x=(e q-∫ x in (0:Q)..1,eQ e x)-(d q-∫ x in (0:Q)..1,eQ d x)
   have h:(∫ x in (0:Q)..1,eQ (e-d) x)=(∫ x in (0:Q)..1,eQ e x)-∫ x in (0:Q)..1,eQ d x:=by
    rw[<-iSb ((z0 e).intervalIntegrable_of_Icc z1)
     ((z0 d).intervalIntegrable_of_Icc z1)]
    refine iCg λ x hx=>?_
    rw[uOl z1] at hx;simp[eQ,hx]
   rw[h];ring
lemma z54 (f:CQ):ContinuousOn (λ τ=>hC τ f) (Ici 0):=by
 intro τ t;rcases eq_or_lt_of_le (show (0:Q)<=τ from t) with rfl | hτp
 · rw[mCw]
   intro ε v;obtain ⟨g,k,o,a1⟩:=z75 f (ε:=ε/8) (by positivity)
   let d:CQ:=⟨λ q=>g q.1,k.continuousOn.comp_continuous cSv λ q=>q.2⟩
   have r:‖f-d‖<=ε/8:=by
    rw[cmNl _ (by positivity)];intro q;exact (a1 q).le
   have cL:ContinuousOn (λ q=>-L1 g q) Q1:=by
    have c1:ContinuousOn (d1 g) Q1:=(show ContDiffOn Q 1 (d1 g) Q1 from k.derivWithin (udQ) (by norm_num)).continuousOn
    have c2:ContinuousOn (d2 g) Q1:=(show ContDiffOn Q 0 (d2 g) Q1 from (show ContDiffOn Q 1 (d1 g) Q1 from k.derivWithin (udQ) (by norm_num)).derivWithin (udQ) (by norm_num)).continuousOn
    exact (coC.mul ((coI.mul c2).add c1)).neg
   let h:H:=oR (λ q=>-L1 g q) cL
   have e:ContinuousWithinAt (λ s=>rCLM (hCv zero_lt_one h 1 (clD zero_lt_one s))) (Ici 0) 0:=(rCLM.continuous.comp ((hCv zero_lt_one h 1).continuous.comp (zt zero_lt_one))).continuousWithinAt
   obtain ⟨η,u,m⟩:=mCw.mp e (ε/4) (by positivity)
   refine ⟨min η 1,lMn u zero_lt_one,λ s hs hds=>?_⟩
   rcases eq_or_lt_of_le (show (0:Q)<=s from hs) with rfl | hsp
   · simpa using v
   · have w:s<=1:=by
      have:dist s 0< 1:=hds.trans_le (mnR _ _);rw[rDe,sZ,aOp hsp] at this;exact this.le
     have z:hC s d=rCLM (hCv zero_lt_one h 1 (clD zero_lt_one s)):=by
      simp only[hC,if_pos hsp];rw[zc zero_lt_one ⟨hsp.le,w⟩];change rCLM (gen S s (oRC d))=rCLM (if s=0 then P h else heat S (max (1:Q) (1/4)*s) h);rw[if_neg hsp.ne',mxL (by norm_num),oM]
      congr 1;have h1:heat S s h=(gen S s*S) h:=cAg (λ T:H →L[Z] H=>T h) (kg hsp)
      rw[h1];change gen S s (oRC d)=gen S s (S h);rw[vm k o,<-jd k.continuousOn,z78 hsp]
     have a0:hC 0 d=rCLM (hCv zero_lt_one h 1 (clD zero_lt_one 0)):=by
      simp only[hC,lt_irrefl,↓reduceIte];rw[zc zero_lt_one ⟨lRf,zL1⟩];apply cmEx;intro ⟨q,hq⟩;change g q-∫ x in (0:Q)..1,eQ d x=rRe (if (0:Q)=0 then P h else _) q;rw[if_pos rfl,z91,j6 k o cL hq];congr 1;refine iCg λ x hx=>?_
      rw[uOl z1] at hx;simp[eQ,hx,d]
     have l:‖hC s d-hC 0 d‖< ε/4:=by rw[z,a0];simpa [dEn] using m hs (hds.trans_le (mnL _ _))
     have i:hC s f-hC 0 f=hC s (f-d)+(hC s d-hC 0 d)-hC 0 (f-d):=by rw[j88,j88];abel
     rw[dEn,i];have a4:‖hC s (f-d)‖<=2*(ε/8):=(k8 s (f-d)).trans (by linarith)
     have a3:‖hC 0 (f-d)‖<=2*(ε/8):=(k8 0 (f-d)).trans (by linarith)
     exact (nSl _ _).trans_lt (by linarith [nAl (hC s (f-d)) (hC s d-hC 0 d)])
 · have a2:(λ s=>hC s f) =ᶠ[𝓝 τ] λ s=>oRG s (oRC f):=by
    filter_upwards [Ioi_mem_nhds hτp] with s hs;simp[hC,oRG,show 0< s from hs]
   have j:ContinuousAt (λ s=>oRG s (oRC f)) τ:=(z3.continuousAt (Ioi_mem_nhds hτp)).clm_apply cAc
   exact (j.congr a2.symm).continuousWithinAt
def pC {M:Q} (d:IDat M):C(Icc (0:Q) (df M),CQ) :=
 let δ:=df M;have z:0< δ:=dp d.hM;let a1:CQ:=⟨λ q=>-L1 d.W0 q.1,d.nW.comp_continuous cSv λ q=>q.2⟩
 let i:=(sol d 1).1;let V1:=Vmap z d 1 i;let conv (t:Q):CQ:=∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) δ then exp (-(t-s))•hC (t-s) (i ⟨s,hs⟩) else 0
 have a3:ContinuousOn conv (Icc 0 δ):=by
  have w:∀ s (hs:s∈Icc (0:Q) δ),‖i ⟨s,hs⟩‖<=‖i‖:=λ s hs=>cmNc i ⟨s,hs⟩
  have a0:∀ t∈Icc (0:Q) δ,IntervalIntegrable (λ s=>if hs:s∈Icc (0:Q) δ then exp (-(t-s))•hC (t-s) (i ⟨s,hs⟩) else 0) volume 0 t:=by
   intro t ht;rw[iiIoc ht.1,IntegrableOn,<-mRc iAo];refine yx (C:=2*‖i‖) ?_ ?_
   · have c1:ContinuousOn (λ s=>exp (-(t-s))•hC (t-s) (i (clD z s))) (Ioo 0 t):=by
      have he:ContinuousOn (λ s=>exp (-(t-s))) (Ioo 0 t):=(coExp.comp (cCn.sub cId).neg).continuousOn
      have e0:ContinuousOn (λ s=>hC (t-s) (i (clD z s))) (Ioo 0 t):=by
       have h1:ContinuousOn (λ s=>oRG (t-s) (oRC (i (clD z s)))) (Ioo 0 t):=by
        intro s hs;have hK:ContinuousAt (λ x=>oRG (t-x)) s:=(z3.continuousAt (Ioi_mem_nhds (sbP.mpr hs.2))).comp (cAc.sub cAt)
        exact (hK.clm_apply (oRC.continuous.comp (i.continuous.comp (zt z))).continuousAt).continuousWithinAt
       exact h1.congr λ s hs=>by simp[hC,oRG,sbP.mpr hs.2]
      exact he.smul e0
     exact (c1.aestronglyMeasurable mIo).congr (by
      filter_upwards [aRm mIo] with s hs
      have h:s∈Icc (0:Q) δ:=⟨hs.1.le,hs.2.le.trans ht.2⟩
      rw[dPs h,zc z h])
   · filter_upwards [aRm mIo] with s hs
     have h:s∈Icc (0:Q) δ:=⟨hs.1.le,hs.2.le.trans ht.2⟩;rw[dPs h,nSm,rNa,aOp (eP _)];have a2:exp (-(t-s))<=1:=eLo.mpr (by linarith [hs.2])
     have e1:‖hC (t-s) (i ⟨s,h⟩)‖<=2*‖i‖:=(k8 _ _).trans (mNl (w s h) zero_le_two);exact (mLm a2 e1 (nNn _) zL1).trans (by simp)
  rw[mCo];intro t₀ j ε c3;let e:Q:=2*‖i‖+1;have o:0< e:=by positivity
  let u:Q:=min (δ/2) (ε/(12*e));have c2:0< u:=lMn (by positivity) (by positivity)
  rcases le_or_gt t₀ (2*u) with ht₀_sm | ht₀_lg
  · refine ⟨u,c2,λ t ht hdt=>?_⟩
    rw[rDe] at hdt;have b7:t<=3*u:=by linarith [(abs_lt.mp hdt).2]
    have f3:‖conv t₀‖<=2*‖i‖*t₀:=by
     dsimp only[conv]
     have hi:=nIc (a:=(0:Q)) (b:=t₀) (f:=λ s=>if hs:s∈Icc (0:Q) δ then exp (-(t₀-s))•hC (t₀-s) (i ⟨s,hs⟩) else 0) (C:=2*‖i‖) (λ s hs=>by
      rw[uOcl j.1] at hs;have h:s∈Icc (0:Q) δ:=⟨hs.1.le,hs.2.trans j.2⟩;rw[dPs h,nSm,rNa,aOp (eP _)];have a2:exp (-(t₀-s))<=1:=eLo.mpr (by linarith [hs.2])
      exact (mLm a2 ((k8 _ _).trans (mNl (w s h) zero_le_two)) (nNn _) zL1).trans (by simp))
     simpa [rNa,aOn j.1,mul_comm] using hi
    have f2:‖conv t‖<=2*‖i‖*t:=by
     dsimp only[conv]
     have hi:=nIc (a:=(0:Q)) (b:=t) (f:=λ s=>if hs:s∈Icc (0:Q) δ then exp (-(t-s))•hC (t-s) (i ⟨s,hs⟩) else 0) (C:=2*‖i‖) (λ s hs=>by
      rw[uOcl ht.1] at hs;have h:s∈Icc (0:Q) δ:=⟨hs.1.le,hs.2.trans ht.2⟩;rw[dPs h,nSm,rNa,aOp (eP _)];have a2:exp (-(t-s))<=1:=eLo.mpr (by linarith [hs.2])
      exact (mLm a2 ((k8 _ _).trans (mNl (w s h) zero_le_two)) (nNn _) zL1).trans (by simp))
     simpa [rNa,aOn ht.1,mul_comm] using hi
    have c5:e*u<=ε/12:=by
     have:=mNl (mnR (δ/2) (ε/(12*e))) o.le;have c6:e*(ε/(12*e))=ε/12:=by field_simp[o.ne']
     linarith
    rw[dEn];have b3:2*‖i‖<=e:=by dsimp only[e];linarith
    have d8:2*‖i‖*t₀<=e*(2*u):=mLm b3 ht₀_sm j.1 o.le;have d7:2*‖i‖*t<=e*(3*u):=mLm b3 b7 ht.1 o.le;exact (nSl (conv t) (conv t₀)).trans_lt (by linarith)
  · let a:Q:=t₀-u
    have a7:0< a:=by dsimp only[a];linarith
    have a6:a<=t₀:=by dsimp only[a];linarith
    let K_fun (p:Q × Q):CQ:=exp (-(p.1-p.2))•oRG (p.1-p.2) (oRC (i (clD z p.2)))
    have b0:ContinuousOn K_fun (Icc (t₀-u/2) (min δ (t₀+u/2))×ˢIcc 0 a):=by
     intro ⟨t,s⟩ ⟨ht,hs⟩;have d5:0< t-s:=by dsimp only[a] at hs;linarith [ht.1,hs.2]
     have he:ContinuousAt (λ p:Q × Q=>exp (-(p.1-p.2))) (t,s):=(coExp.comp continuous_neg).continuousAt.comp (continuousAt_fst.sub continuousAt_snd)
     have e4:ContinuousAt (λ p:Q × Q=>oRG (p.1-p.2)) (t,s):=ContinuousAt.comp (g:=oRG) (f:=λ p:Q × Q=>p.1-p.2) (z3.continuousAt (Ioi_mem_nhds d5)) (cF.sub cS).continuousAt
     have hU:ContinuousAt (λ p:Q × Q=>oRC (i (clD z p.2))) (t,s):=(oRC.continuous.comp (i.continuous.comp (zt z))).continuousAt.comp continuousAt_snd
     exact (he.smul (e4.clm_apply hU)).continuousWithinAt
    have d4:=(iCp.prod iCp).uniformContinuousOn_of_continuous b0;obtain ⟨r,hr,c4⟩:=mUc.mp d4 (ε/(3*(a+1))) (by positivity)
    refine ⟨min (u/2) r,lMn (by positivity) hr,λ t ht hdt=>?_⟩
    have k:|t-t₀| < u/2:=by simpa [rDe] using hdt.trans_le (mnL _ _)
    have c0:dist t t₀< r:=hdt.trans_le (mnR _ _);have v:a<=t:=by dsimp only[a];linarith [(abs_lt.mp k).1]
    have b4:t∈Icc (t₀-u/2) (min δ (t₀+u/2)):=⟨by linarith [(abs_lt.mp k).1],le_min ht.2 (by linarith [(abs_lt.mp k).2])⟩
    have a5:t₀∈Icc (t₀-u/2) (min δ (t₀+u/2)):=⟨by linarith,le_min j.2 (by linarith)⟩
    have l:a∈uIcc (0:Q) t:=by rw[uOl ht.1];exact ⟨a7.le,v⟩
    have m:a∈uIcc (0:Q) t₀:=by rw[uOl j.1];exact ⟨a7.le,a6⟩
    have b8:conv t=(∫ s in (0:Q)..a,if hs:s∈Icc (0:Q) δ then exp (-(t-s))•hC (t-s) (i ⟨s,hs⟩) else 0)+(∫ s in a..t,if hs:s∈Icc (0:Q) δ then exp (-(t-s))•hC (t-s) (i ⟨s,hs⟩) else 0):=(iAa ((a0 t ht).mono_set (uSul l)) ((a0 t ht).mono_set (uSur l))).symm
    have b9:conv t₀=(∫ s in (0:Q)..a,if hs:s∈Icc (0:Q) δ then exp (-(t₀-s))•hC (t₀-s) (i ⟨s,hs⟩) else 0)+(∫ s in a..t₀,if hs:s∈Icc (0:Q) δ then exp (-(t₀-s))•hC (t₀-s) (i ⟨s,hs⟩) else 0):=(iAa ((a0 t₀ j).mono_set (uSul m)) ((a0 t₀ j).mono_set (uSur m))).symm
    have d3:‖(∫ s in (0:Q)..a,if hs:s∈Icc (0:Q) δ then exp (-(t-s))•hC (t-s) (i ⟨s,hs⟩) else 0)-(∫ s in (0:Q)..a,if hs:s∈Icc (0:Q) δ then exp (-(t₀-s))•hC (t₀-s) (i ⟨s,hs⟩) else 0)‖<=ε/3:=by
     rw[<-iSb ((a0 t ht).mono_set (uSul l))
      ((a0 t₀ j).mono_set (uSul m))]
     have hi:=nIc (a:=(0:Q)) (b:=a) (f:=λ s=>(if hs:s∈Icc (0:Q) δ then exp (-(t-s))•hC (t-s) (i ⟨s,hs⟩) else 0)-(if hs:s∈Icc (0:Q) δ then exp (-(t₀-s))•hC (t₀-s) (i ⟨s,hs⟩) else 0)) (C:=ε/(3*(a+1))) (λ s hs=>by
      rw[uOcl a7.le] at hs;have h:s∈Icc (0:Q) δ:=⟨hs.1.le,(hs.2.trans a6).trans j.2⟩;rw[dPs h,dPs h]
      have h1:exp (-(t-s))•hC (t-s) (i ⟨s,h⟩)=K_fun (t,s):=by
       simp[K_fun,hC,show 0< t-s by dsimp only[a] at hs;linarith [(abs_lt.mp k).1,hs.2],oRG,zc z h]
      have h2:exp (-(t₀-s))•hC (t₀-s) (i ⟨s,h⟩)=K_fun (t₀,s):=by
       simp[K_fun,hC,show 0< t₀-s by dsimp only[a] at hs;linarith [hs.2],oRG,zc z h]
      rw[h1,h2];have e3:dist (t,s) (t₀,s)< r:=by rw[pDe,dist_self,mxL dist_nonneg];exact c0
      have b1:=c4 (t,s) ⟨b4,⟨hs.1.le,hs.2⟩⟩ (t₀,s) ⟨a5,⟨hs.1.le,hs.2⟩⟩ e3
      rw[dEn] at b1;exact b1.le)
     rw[sZ,aOp a7] at hi
     have d9:ε/(3*(a+1))*a<=ε/3:=by
      have c7:0< a+1:=by positivity
      have:ε/(3*(a+1))*a=(ε/3)*(a/(a+1)):=by field_simp[c7.ne']
      rw[this];exact mul_le_of_le_one_right (by positivity) ((div_le_one c7).mpr (by linarith))
     exact hi.trans d9
    have c8:‖∫ s in a..t,if hs:s∈Icc (0:Q) δ then exp (-(t-s))•hC (t-s) (i ⟨s,hs⟩) else 0‖<=2*‖i‖*(3*u/2):=by
     have hi:=nIc (a:=a) (b:=t) (f:=λ s=>if hs:s∈Icc (0:Q) δ then exp (-(t-s))•hC (t-s) (i ⟨s,hs⟩) else 0) (C:=2*‖i‖) (λ s hs=>by
      rw[uOcl v] at hs;have h:s∈Icc (0:Q) δ:=⟨a7.le.trans hs.1.le,hs.2.trans ht.2⟩;rw[dPs h,nSm,rNa,aOp (eP _)];have a2:exp (-(t-s))<=1:=eLo.mpr (by linarith [hs.2])
      exact (mLm a2 ((k8 _ _).trans (mNl (w s h) zero_le_two)) (nNn _) zL1).trans (by simp))
     rw[aOn (sbN.mpr v)] at hi;have b2:t-a<=3*u/2:=by dsimp only[a];linarith [(abs_lt.mp k).2]
     exact hi.trans (mNl b2 (by positivity))
    have c9:‖∫ s in a..t₀,if hs:s∈Icc (0:Q) δ then exp (-(t₀-s))•hC (t₀-s) (i ⟨s,hs⟩) else 0‖<=2*‖i‖*u:=by
     have hi:=nIc (a:=a) (b:=t₀) (f:=λ s=>if hs:s∈Icc (0:Q) δ then exp (-(t₀-s))•hC (t₀-s) (i ⟨s,hs⟩) else 0) (C:=2*‖i‖) (λ s hs=>by
      rw[uOcl a6] at hs;have h:s∈Icc (0:Q) δ:=⟨a7.le.trans hs.1.le,hs.2.trans j.2⟩;rw[dPs h,nSm,rNa,aOp (eP _)];have a2:exp (-(t₀-s))<=1:=eLo.mpr (by linarith [hs.2])
      exact (mLm a2 ((k8 _ _).trans (mNl (w s h) zero_le_two)) (nNn _) zL1).trans (by simp))
     have b2:|t₀-a|=u:=by dsimp only[a];rw[sub_sub_cancel,aOp c2]
     rw[b2] at hi;exact hi
    have c5:e*u<=ε/12:=by
     have:=mNl (mnR (δ/2) (ε/(12*e))) o.le;have c6:e*(ε/(12*e))=ε/12:=by field_simp[o.ne']
     linarith
    have b3:2*‖i‖<=e:=by dsimp only[e];linarith
    have d7:2*‖i‖*(3*u/2)<=e*(3*u/2):=mNr b3 (by positivity)
    have d8:2*‖i‖*u<=e*u:=mNr b3 c2.le;rw[dEn,b8,b9];have d6:∀ x₁ y₁ x₀ y₀:CQ,(x₁+y₁)-(x₀+y₀)=(x₁-x₀)+(y₁-y₀):=λ _ _ _ _=>by abel
    rw[d6];have d0:=nSl (∫ s in a..t,if hs:s∈Icc (0:Q) δ then exp (-(t-s))•hC (t-s) (i ⟨s,hs⟩) else 0) (∫ s in a..t₀,if hs:s∈Icc (0:Q) δ then exp (-(t₀-s))•hC (t₀-s) (i ⟨s,hs⟩) else 0);exact (nAl _ _).trans_lt (by linarith)
 have e8:Continuous (λ t:Icc (0:Q) δ=>exp (-t.1)•hC t.1 a1):=(coExp.comp cSv.neg).smul ((z54 a1).comp_continuous cSv λ t=>t.2.1)
 have e7:Continuous (λ t:Icc (0:Q) δ=>hC 0 (V1 t)):=by
  have b6:Continuous (λ t:Icc (0:Q) δ=>∫ x in (0:Q)..1,eQ (V1 t) x):=by
   have h0:(λ t:Icc (0:Q) δ=>∫ x in (0:Q)..1,eQ (V1 t) x)=λ t=>aR (oRC (V1 t)):=by
    funext t;change _ = aR (oR (eQ (V1 t)) (z0 _));rw[km]
   rw[h0];exact aR.continuous.comp (oRC.continuous.comp V1.continuous)
  have b5:Continuous (λ t:Icc (0:Q) δ=>(⟨λ _=>∫ x in (0:Q)..1,eQ (V1 t) x,cCn⟩:CQ)):=by
   rw[mCf];intro t₀ ε c3;obtain ⟨r,hr,c4⟩:=mCa.mp b6.continuousAt ε c3
   exact ⟨r,hr,λ t hdt=>by
    rw[dEn,cmLt _ c3];intro q
    simpa [rDe] using c4 hdt⟩
  have e2:(λ t:Icc (0:Q) δ=>hC 0 (V1 t))=λ t=>V1 t-⟨λ _=>∫ x in (0:Q)..1,eQ (V1 t) x,cCn⟩:=by funext t;simp[hC]
  rw[e2];exact V1.continuous.sub b5
 have e6:Continuous (λ t:Icc (0:Q) δ=>exp (-t.1)•hC t.1 d.vC):=(coExp.comp cSv.neg).smul ((z54 d.vC).comp_continuous cSv λ t=>t.2.1)
 have e5:Continuous (λ t:Icc (0:Q) δ=>conv t.1):=a3.comp_continuous cSv λ t=>t.2
 ⟨λ t=>exp (-t.1)•hC t.1 a1+hC 0 (V1 t)-exp (-t.1)•hC t.1 d.vC-conv t.1,((e8.add e7).sub e6).sub e5⟩
lemma y32 {M:Q} (d:IDat M) (t:Icc (0:Q) (df M)):oRC (pC d t)=pMp (dp d.hM) d 1 (sol d 1).1 t:=by
 have e:=dp d.hM;have j:max (1:Q) (1/4)=1:=mxL (by norm_num)
 let i:CQ:=⟨λ q=>-L1 d.W0 q.1,d.nW.comp_continuous cSv λ q=>q.2⟩
 dsimp only[pC,pMp,eMd,ContinuousMap.sub_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.coe_mk];rw[mSb,mSb,mAd,mSm,mSm,j,oM,oSm];have l:oRC i=d.lW:=jd d.nW
 have h1:oRC (hC t.1 i)=hCv e d.lW 1 t:=by
  rw[z21,l];change _ = if t.1=0 then P d.lW else heat S (max (1:Q) (1/4)*t.1) d.lW;rw[j,oM];rcases eq_or_lt_of_le t.2.1 with h0 | hp
  · rw[<-h0];simp
  · rw[if_pos hp,if_neg hp.ne']
 have h2:oRC (hC 0 (Vmap e d 1 (sol d 1).1 t))=cCLM ((P.restrictScalars Q).comp oRC) (Vmap e d 1 (sol d 1).1) t:=by
  change oRC (hC 0 (Vmap e d 1 (sol d 1).1 t))=P (oRC (Vmap e d 1 (sol d 1).1 t));rw[z21];simp
 have h3:oRC (hC t.1 d.vC)=hCv e (oRC d.vC) 1 t:=by
  rw[z21];change _ = if t.1=0 then P (oRC d.vC) else heat S (max (1:Q) (1/4)*t.1) (oRC d.vC);rw[j,oM];rcases eq_or_lt_of_le t.2.1 with h0 | hp
  · rw[<-h0];simp
  · rw[if_pos hp,if_neg hp.ne']
 have z:oRC (∫ s in (0:Q)..t.1,if hs:s∈Icc (0:Q) (df M) then
    exp (-(t.1-s))•hC (t.1-s) ((sol d 1).1 ⟨s,hs⟩) else 0) =
   vSc e zL1 z2 (λ _ hτ=>z4 hτ)
    (cCLM oRC (sol d 1).1) 1 t:=by
  have k:IntervalIntegrable (λ s=>if hs:s∈Icc (0:Q) (df M) then
    exp (-(t.1-s))•hC (t.1-s) ((sol d 1).1 ⟨s,hs⟩) else 0) volume 0 t.1:=by
   rw[iiIoc t.2.1,IntegrableOn,<-mRc iAo];refine yx (C:=2*‖(sol d 1).1‖) ?_ ?_
   · have r:ContinuousOn (λ s=>exp (-(t.1-s))•oRG (t.1-s) (oRC ((sol d 1).1 (clD e s)))) (Ioo 0 t.1):=by
      intro s hs;have o:=(coExp.comp ((cCn (y:=t.1)).sub cId).neg).continuousAt (x:=s);have w:=(z3.continuousAt (Ioi_mem_nhds (sbP.mpr hs.2))).comp (cAc.sub cAt);have v:=(oRC.continuous.comp ((sol d 1).1.continuous.comp (zt e))).continuousAt (x:=s);exact (o.smul (w.clm_apply v)).continuousWithinAt
     exact (r.aestronglyMeasurable mIo).congr (by
      filter_upwards [aRm mIo] with s hs
      have h:s∈Icc (0:Q) (df M):=⟨hs.1.le,hs.2.le.trans t.2.2⟩
      rw[dPs h,zc e h];simp[hC,sbP.mpr hs.2,oRG])
   · filter_upwards [aRm mIo] with s hs
     have h:s∈Icc (0:Q) (df M):=⟨hs.1.le,hs.2.le.trans t.2.2⟩;rw[dPs h,nSm,rNa,aOp (eP _)];have m:exp (-(t.1-s))<=1:=eLo.mpr (by linarith [hs.2])
     have u:=(k8 (t.1-s) ((sol d 1).1 ⟨s,h⟩)).trans (mNl (cmNc (sol d 1).1 ⟨s,h⟩) zero_le_two);exact (mLm m u (nNn _) zL1).trans (by simp)
  rw[<-oRC.intervalIntegral_comp_comm k]
  change (∫ s in (0:Q)..t.1,_)=∫ s in (0:Q)..t.1,if hs:s∈Icc (0:Q) (df M) then
   oEH (max (1:Q) (1/4)*(t.1-s)) (oRC ((sol d 1).1 ⟨s,hs⟩)) else 0
  refine iCa ?_;rw[<-aeR mSu,uOcl t.2.1,<-mRc iAo]
  filter_upwards [aRm mIo] with s hs
  have h:s∈Icc (0:Q) (df M):=⟨hs.1.le,hs.2.le.trans t.2.2⟩;rw[dPs h,dPs h,mSm,z21,if_pos (sbP.mpr hs.2),j,oM];rfl
 rw[h1,h2,h3,z]
lemma j44 {M:Q} (d:IDat M) (t:Icc (0:Q) (df M)):P (pMp (dp d.hM) d 1 (sol d 1).1 t)=pMp (dp d.hM) d 1 (sol d 1).1 t:=by
 have h:=dp d.hM;have m:max (1:Q) (1/4)=1:=mxL (by norm_num)
 have e:∀ (f:H),P (hCv h f 1 t)=hCv h f 1 t:=λ f=>by
  change P (if t.1=0 then P f else heat S (max (1:Q) (1/4)*t.1) f)=if t.1=0 then P f else heat S (max (1:Q) (1/4)*t.1) f;split_ifs with h0
  · exact j86 f
  · have q:0< max (1:Q) (1/4)*t.1:=mPs (by norm_num) (lt_of_le_of_ne t.2.1 (Ne.symm h0))
    have k:Pc (heat S (max (1:Q) (1/4)*t.1) f)=0 :=
     cAg (λ T:H →L[Z] H=>T f) (z25 q)
    change heat S (max (1:Q) (1/4)*t.1) f-Pc (heat S (max (1:Q) (1/4)*t.1) f)=heat S (max (1:Q) (1/4)*t.1) f;rw[k,sZ]
 have j:P (vSc h zL1 z2 (λ _ hτ=>z4 hτ) (cCLM oRC (sol d 1).1) 1 t)=vSc h zL1 z2 (λ _ hτ=>z4 hτ) (cCLM oRC (sol d 1).1) 1 t:=by
  have l:=vInt h (by positivity:0<=(1:Q)*(1+1/√(max (1:Q) (1/4)))) (K:=λ τ=>oEH (max (1:Q) (1/4)*τ)) (z2.comp (cCn.mul cId).continuousOn λ τ (hτ:0< τ)=>mPs (by norm_num) hτ) (λ τ hτ=>by
    have r:=z4 (mPs (show (0:Q)< max 1 (1/4) by norm_num) hτ)
    rw[m,oM] at r ⊢;rw[Real.sqrt_one,div_one]
    linarith [dL0 zL1 (sNn τ)])
   (cCLM oRC (sol d 1).1) t.2
  change P (∫ s in (0:Q)..t.1,_)=∫ s in (0:Q)..t.1,_;refine z63 l ?_;rw[<-aeR mSu,uOcl t.2.1,<-mRc iAo]
  filter_upwards [aRm mIo] with s hs
  have i:s∈Icc (0:Q) (df M):=⟨hs.1.le,hs.2.le.trans t.2.2⟩;rw[dPs i];change P (exp _•heat S (max (1:Q) (1/4)*(t.1-s)) (oRC ((sol d 1).1 ⟨s,i⟩)))=exp _•heat S (max (1:Q) (1/4)*(t.1-s)) (oRC ((sol d 1).1 ⟨s,i⟩));rw[show ∀ (c:Q) (x:H),P (c•x)=c•P x from λ c x=>(P.restrictScalars Q).map_smul c x]
  congr 1;have q:0< max (1:Q) (1/4)*(t.1-s):=mPs (by norm_num) (sbP.mpr hs.2)
  have k:Pc (heat S (max (1:Q) (1/4)*(t.1-s)) (oRC ((sol d 1).1 ⟨s,i⟩)))=0 :=
   cAg (λ T:H →L[Z] H=>T _) (z25 q)
  change heat S (max (1:Q) (1/4)*(t.1-s)) (oRC ((sol d 1).1 ⟨s,i⟩))-Pc (heat S (max (1:Q) (1/4)*(t.1-s)) (oRC ((sol d 1).1 ⟨s,i⟩)))=heat S (max (1:Q) (1/4)*(t.1-s)) (oRC ((sol d 1).1 ⟨s,i⟩));rw[k,sZ]
 have o:P (cCLM ((P.restrictScalars Q).comp oRC) (Vmap h d 1 (sol d 1).1) t)=cCLM ((P.restrictScalars Q).comp oRC) (Vmap h d 1 (sol d 1).1) t:=j86 (oRC (Vmap h d 1 (sol d 1).1 t));dsimp only[pMp,eMd,ContinuousMap.sub_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.coe_mk]
 rw[mSb,mSb,mAd,
  show ∀ (c:Q) (x:H),P (c•x)=c•P x from λ c x=>(P.restrictScalars Q).map_smul c x,
  show ∀ (c:Q) (x:H),P (c•x)=c•P x from λ c x=>(P.restrictScalars Q).map_smul c x,
  show ∀ (c:Q) (x:H),P (c•x)=c•P x from λ c x=>(P.restrictScalars Q).map_smul c x,
  e,e,o,j]
lemma wc {f:Q->Q} (d:ContinuousOn f Q1):B (oR f d)=oR (λ q=>-2*√q*(-pS f q)) ((coC.mul coSq.continuousOn).mul (za d).neg):=by
 have m:(star B) (B (oR f d))=(star B) (oR (λ q=>-2*√q*(-pS f q)) ((coC.mul coSq.continuousOn).mul (za d).neg)):=by
  have k:(star B) (B (oR f d))=S (oR f d):=rfl;rw[k,<-zq (yp d)]
  have l:P (oR (rRe (oR f d)) (zd _))=oR (rRe (oR f d)) (zd _):=by
   rw[zq (yp d)]
   have i:Pc (S (oR f d))=0:=by
    have h:=cAg (λ T:H →L[Z] H=>T (oR f d)) (show Pc*S=0 by
      have j:Pc*star B=0:=by
       rw[B,star_mul,yh.star_eq,<-mAs];have:Pc*P=0:=by change Pc*(1-Pc)=0;rw[mul_sub,mO,y69,sS]
       rw[this,zM]
      rw[S,<-mAs,j,zM])
    exact h
   change (1-Pc) _ = _;simp[i]
  rw[<-l,qs (jw d)];congr 1;exact (zv _ _).mpr λ q hq=>by rw[zp d hq]
 have e:(star B) (B (oR f d)-oR (λ q=>-2*√q*(-pS f q)) ((coC.mul coSq.continuousOn).mul (za d).neg))=0:=by rw[mSb,m,sS]
 exact sub_eq_zero.mp (y36 _ e)
lemma j68 {u i:CQ} {o:H} (e1:IRH o) (d9:P (oRC u)=(star B) o) (a9:P (oRC i)=oRC i):S (mC0 u (oRC i)-mB o (oRC i))=(star B) (mC0 u (B (oRC i))):=by
 let e:H:=oRC i;have e0:B e=oR (λ q=>-2*√q*(-pS (eQ i) q)) ((coC.mul coSq.continuousOn).mul (za (z0 i)).neg):=wc (z0 i)
 have b6:mC0 u (B e)=oR (λ q=>-2*√q*(eQ u q*(-pS (eQ i) q))) ((coC.mul coSq.continuousOn).mul ((z0 u).mul (za (z0 i)).neg)):=by
  apply lpEx
  filter_upwards [yb u (B e),z8 (f:=λ q=>-2*√q*(-pS (eQ i) q))
    ((coC.mul coSq.continuousOn).mul (za (z0 i)).neg),
   z8 (f:=λ q=>-2*√q*(eQ u q*(-pS (eQ i) q)))
    ((coC.mul coSq.continuousOn).mul
     ((z0 u).mul (za (z0 i)).neg)),
   aRm mIc] with q h1 h2 h3 hq
  have a3:q∈Q1:=iCoc hq;rw[h1,e0,h2,h3];simp only[eQ,a3,↓reduceDIte];push_cast;ring
 have r:=kr ((z0 u).mul (za (z0 i)).neg);let G:Q->Q:=λ p=>(-(∫ s in p..1,eQ u s*(-pS (eQ i) s)))-∫ x in (0:Q)..1,(-(∫ s in x..1,eQ u s*(-pS (eQ i) s)))
 have a2:ContDiffOn Q 1 G Q1:=r.1;have b1:(star B) (mC0 u (B e))=oR G a2.continuousOn:=by rw[b6];exact r.2.2
 have b3:IRH (mC0 u e-mB o e):=qy (y82 u (y3 i)) (j27 e1 (y3 i));have a5:S (mC0 u e-mB o e)=oR (rRe (mC0 u e-mB o e)) (zd _):=(zq b3).symm
 have a8:∀ (f:Q->Q) (hf:ContinuousOn f Q1),⟪S (mC0 u e-mB o e),oR f hf⟫_ℂ=⟪(star B) (mC0 u (B e)),oR f hf⟫_ℂ:=by
  intro f hf;let g:Q->Q:=rRe (oR f hf);have c0:ContDiffOn Q 1 g Q1:=jw hf;have j:ContinuousOn g Q1:=c0.continuousOn;have l:ContinuousOn (d1 g) Q1:=(za hf).neg.congr λ q hq=>zp hf hq
  let gC:CQ:=⟨λ q=>g q.1,j.comp_continuous cSv λ q=>q.2⟩
  have e8:S (oR f hf)=oR g j:=(zq (yp hf)).symm
  have e9:B (oR f hf)=oR (λ q=>-2*√q*d1 g q) ((coC.mul coSq.continuousOn).mul l):=by
   rw[wc hf];exact (zv _ _).mpr λ q hq=>by rw[zp hf hq]
  have b5:∫ x in (0:Q)..1,eQ i x=0:=by
   have h1:aR (P e)=0:=by
    have:Pc (P e)=0:=by
     have h:=cAg (λ T:H →L[Z] H=>T e) (show Pc*P=0 by
      change Pc*(1-Pc)=0;rw[mul_sub,mO,y69,sS])
     exact h
    have h2:⟪one,P e⟫_ℂ=0:=by
     have h3:=cAg (λ x=>⟪one,x⟫_ℂ) this
     rw[w7,inner_smul_right,z19,mO,inner_zero_right] at h3;exact h3
    dsimp only[aR];change (⟪one,P e⟫_ℂ).re=0;rw[h2];simp
   rw[a9] at h1;simpa [e,oRC,km (z0 i)] using h1
  let Hprim (q:Q):Q:=∫ x in (0:Q)..q,eQ i x;have z:∀ q∈Q1,HasDerivWithinAt Hprim (eQ i q) Q1 q:=λ q hq=>y0 (z0 i) hq
  have v:ContinuousOn Hprim Q1:=λ q hq=>(z q hq).continuousWithinAt
  let k (q:Q):Q:=d1 g q*Hprim q+g q*eQ i q;have d:ContinuousOn k Q1:=(l.mul v).add (j.mul (z0 i))
  have a0:∀ q∈Q1,HasDerivWithinAt (λ x=>g x*Hprim x) (k q) Q1 q:=λ q hq=>by
   have e7:HasDerivWithinAt g (d1 g q) Q1 q:=(c0.differentiableOn (by norm_num) q hq).hasDerivWithinAt
   exact e7.mul (z q hq)
  have a6:∀ q∈Q1,∫ x in (0:Q)..q,k x=g q*Hprim q:=λ q hq=>by
   have d8:=ftcI hq.1 (j.mul v |>.mono (iIcc lRf hq.2)) (λ x hx=>(a0 x ⟨hx.1.le,hx.2.le.trans hq.2⟩).hasDerivAt (iCn hx.1 (hx.2.trans_le hq.2))) (d.mono (iIcc lRf hq.2) |>.intervalIntegrable_of_Icc hq.1)
   have h0:g 0*Hprim 0=0:=by simp[Hprim]
   rw[d8];change g q*Hprim q-g 0*Hprim 0=g q*Hprim q;rw[h0,sZ]
  have c5:∫ x in (0:Q)..1,k x=0:=by
   rw[a6 1 ⟨by norm_num,lRf⟩];simp[Hprim,b5]
  have e2:P (oR k d)=oR k d:=by
   rw[y6 d,c5];exact (zv _ _).mpr λ q _=>by ring
  have c7:B (oR k d)=mC0 gC (B e):=by
   have w:(B e:Q->Z) =ᵐ[μq] λ s=>((wt s:Q):Z)*(Hprim s:Z):=by
    have h1:B e=A e:=by change A (P e)=A e;rw[a9]
    rw[h1]
    filter_upwards [j56 e,aRm mIc] with s hs m
    rw[hs];congr 1
    have h2:(∫ x in Ioc (0:Q) s,(e:Q->Z) x ∂μq)=∫ x in (0:Q)..s,((eQ i x:Q):Z):=by
     have c1:μq.restrict (Ioc (0:Q) s)=volume.restrict (Ioc (0:Q) s):=by
      change (volume.restrict (Ioc (0:Q) 1)).restrict (Ioc (0:Q) s)=volume.restrict (Ioc (0:Q) s);rw[mRr mIc,inter_eq_left.mpr (Ioc_subset_Ioc_right m.2)]
     rw[iOl m.1.le,c1];refine setIntegral_congr_ae mIc ?_;have c2:∀ᵐ x ∂volume,x∈Ioc (0:Q) 1->(e:Q->Z) x=((eQ i x:Q):Z):=(aeR mIc).mp (z8 (z0 i))
     filter_upwards [c2] with x hx a7
     exact hx ⟨a7.1,a7.2.trans m.2⟩
    rw[h2,iOr]
   have c8:(B (oR k d):Q->Z) =ᵐ[μq] λ s=>((wt s:Q):Z)*((g s*Hprim s:Q):Z):=by
    have h1:B (oR k d)=A (oR k d):=by change A (P (oR k d))=A (oR k d);rw[e2]
    rw[h1]
    filter_upwards [j56 (oR k d),aRm mIc] with s hs m
    rw[hs];congr 1
    have h2:(∫ x in Ioc (0:Q) s,(oR k d:Q->Z) x ∂μq)=∫ x in (0:Q)..s,((k x:Q):Z):=by
     have c1:μq.restrict (Ioc (0:Q) s)=volume.restrict (Ioc (0:Q) s):=by
      change (volume.restrict (Ioc (0:Q) 1)).restrict (Ioc (0:Q) s)=volume.restrict (Ioc (0:Q) s);rw[mRr mIc,inter_eq_left.mpr (Ioc_subset_Ioc_right m.2)]
     rw[iOl m.1.le,c1];refine setIntegral_congr_ae mIc ?_;have c2:∀ᵐ x ∂volume,x∈Ioc (0:Q) 1->(oR k d:Q->Z) x=((k x:Q):Z):=(aeR mIc).mp (z8 d)
     filter_upwards [c2] with x hx a7
     exact hx ⟨a7.1,a7.2.trans m.2⟩
    rw[h2,iOr,a6 s (iCoc m)]
   apply lpEx
   filter_upwards [c8,yb gC (B e),w,aRm mIc] with s h1 h2 h3 m
   have e4:s∈Q1:=iCoc m;rw[h1,h2,h3];simp only[e4,↓reduceDIte,gC,ContinuousMap.coe_mk,cRm];ring
  have b8:⟪mC0 gC o,B e⟫_ℂ=⟪oRC u,oR k d⟫_ℂ:=by
   have d5:⟪mC0 gC o,B e⟫_ℂ=⟪o,mC0 gC (B e)⟫_ℂ:=by
    rw[L2.inner_def,L2.inner_def];refine iCa2 ?_
    filter_upwards [yb gC o,yb gC (B e),aRm mIc] with q h1 h2 hq
    have a3:q∈Q1:=iCoc hq;rw[h1,h2];simp only[a3,↓reduceDIte,rIa,map_mul,cCj];ring
   rw[d5,<-c7,<-clmAl,<-clmS,<-d9,<-clmAr P,<-clmS,yh.star_eq,e2]
  have b7:⟪oR (λ q=>-2*√q*(eQ u q*d1 g q)) ((coC.mul coSq.continuousOn).mul ((z0 u).mul l)),B e⟫_ℂ=-((∫ q in (0:Q)..1,eQ u q*d1 g q*Hprim q:Q):Z):=by
   have w:(B e:Q->Z) =ᵐ[μq] λ s=>((wt s:Q):Z)*(Hprim s:Z):=by
    have h1:B e=A e:=by change A (P e)=A e;rw[a9]
    rw[h1]
    filter_upwards [j56 e,aRm mIc] with s hs m
    rw[hs];congr 1
    have h2:(∫ x in Ioc (0:Q) s,(e:Q->Z) x ∂μq)=∫ x in (0:Q)..s,((eQ i x:Q):Z):=by
     have c1:μq.restrict (Ioc (0:Q) s)=volume.restrict (Ioc (0:Q) s):=by
      change (volume.restrict (Ioc (0:Q) 1)).restrict (Ioc (0:Q) s)=volume.restrict (Ioc (0:Q) s);rw[mRr mIc,inter_eq_left.mpr (Ioc_subset_Ioc_right m.2)]
     rw[iOl m.1.le,c1];refine setIntegral_congr_ae mIc ?_;have c2:∀ᵐ x ∂volume,x∈Ioc (0:Q) 1->(e:Q->Z) x=((eQ i x:Q):Z):=(aeR mIc).mp (z8 (z0 i))
     filter_upwards [c2] with x hx a7;exact hx ⟨a7.1,a7.2.trans m.2⟩
    rw[h2,iOr]
   rw[L2.inner_def]
   have c6:(∫ q,⟪(oR (λ q=>-2*√q*(eQ u q*d1 g q)) ((coC.mul coSq.continuousOn).mul ((z0 u).mul l)):Q->Z) q,(B e:Q->Z) q⟫_ℂ ∂μq)=∫ q in (0:Q)..1,((-(eQ u q*d1 g q*Hprim q):Q):Z):=by
    rw[iOl z1];refine iCa2 ?_
    filter_upwards [z8 (f:=λ q=>-2*√q*(eQ u q*d1 g q))
      ((coC.mul coSq.continuousOn).mul ((z0 u).mul l)),
     w,aRm mIc] with q h1 h2 hq
    rw[h1,h2];have e3:wt q=1/(2*√q):=by dsimp only[wt];rw[one_div]
    have c4:√q≠0:=(sP.mpr hq.1).ne';simp only[rIa,cCj,e3];rw[<-cRm,<-cRm];congr 1;field_simp[c4]
   rw[c6,iOr,iNg,Complex.ofReal_neg]
  have b2:⟪oRC u,oR k d⟫_ℂ-((∫ q in (0:Q)..1,eQ u q*d1 g q*Hprim q:Q):Z)=⟪mC0 u e,oR g j⟫_ℂ:=by
   have d7:⟪oRC u,oR k d⟫_ℂ=((∫ q in (0:Q)..1,eQ u q*k q:Q):Z):=by
    change ⟪oR (eQ u) (z0 u),oR k d⟫_ℂ=_;rw[y79 (z0 u) d]
   have d6:⟪mC0 u e,oR g j⟫_ℂ=((∫ q in (0:Q)..1,eQ u q*eQ i q*g q:Q):Z):=by
    rw[L2.inner_def]
    have h1:(∫ q,⟪(mC0 u e:Q->Z) q,(oR g j:Q->Z) q⟫_ℂ ∂μq)=∫ q in (0:Q)..1,((eQ u q*eQ i q*g q:Q):Z):=by
     rw[iOl z1];refine iCa2 ?_
     filter_upwards [yb u e,z8 (z0 i),z8 j,aRm mIc] with q f2 f1 f0 hq
     have a3:q∈Q1:=iCoc hq;have d3:(e:Q->Z) q=((eQ i q:Q):Z):=f1;rw[f2,d3,f0];simp only[eQ,a3,↓reduceDIte,rIa,map_mul,cCj];push_cast;ring
    rw[h1,iOr]
   rw[d7,d6,<-cRs];congr 1;have e6:IntervalIntegrable (λ q=>eQ u q*k q) volume 0 1:=((z0 u).mul d).intervalIntegrable_of_Icc z1
   have e5:IntervalIntegrable (λ q=>eQ u q*d1 g q*Hprim q) volume 0 1:=(((z0 u).mul l).mul v).intervalIntegrable_of_Icc z1
   rw[<-iSb e6 e5];refine iCg λ q _=>by dsimp only[k];ring
  have a1:⟪mB o e,oR g j⟫_ℂ=⟪mC0 gC o,B e⟫_ℂ:=by
   rw[L2.inner_def,L2.inner_def];refine iCa2 ?_
   filter_upwards [jv o e,yb gC o,z8 j,(yu o).mp e1,(yu (B e)).mp (z90 (y3 i)),aRm mIc] with q h1 h2 h3 c3 b0 hq
   have a3:q∈Q1:=iCoc hq;rw[h1,h2,h3];have d4:starRingEnd Z ((o:Q->Z) q)=(o:Q->Z) q:=Complex.conj_eq_iff_im.mpr c3;have d0:starRingEnd Z ((B e:Q->Z) q)=(B e:Q->Z) q:=Complex.conj_eq_iff_im.mpr b0;simp only[a3,↓reduceDIte,rIa,map_mul,cCj,gC,ContinuousMap.coe_mk];rw[d4,d0];ring
  have a4:⟪mC0 u (B e),B (oR f hf)⟫_ℂ=⟪oR (λ q=>-2*√q*(eQ u q*d1 g q)) ((coC.mul coSq.continuousOn).mul ((z0 u).mul l)),B e⟫_ℂ:=by
   rw[L2.inner_def,L2.inner_def];refine iCa2 ?_
   filter_upwards [yb u (B e),z8 (f:=λ q=>-2*√q*d1 g q)
     ((coC.mul coSq.continuousOn).mul l),
    z8 (f:=λ q=>-2*√q*(eQ u q*d1 g q))
     ((coC.mul coSq.continuousOn).mul ((z0 u).mul l)),
    (yu (B e)).mp (z90 (y3 i)),
    aRm mIc] with q h1 h2 h3 b0 hq
   have a3:q∈Q1:=iCoc hq;rw[h1,e9,h2,h3];have d0:starRingEnd Z ((B e:Q->Z) q)=(B e:Q->Z) q:=Complex.conj_eq_iff_im.mpr b0;simp only[rIa,map_mul,cCj,eQ,a3,↓reduceDIte];rw[d0];push_cast;ring
  calc ⟪S (mC0 u e-mB o e),oR f hf⟫_ℂ
       =⟪mC0 u e-mB o e,S (oR f hf)⟫_ℂ:=by rw[<-clmAr,<-clmS,zn.star_eq]
       _ = ⟪mC0 u e,oR g j⟫_ℂ-⟪mB o e,oR g j⟫_ℂ:=by rw[e8,inner_sub_left]
       _ = (⟪oRC u,oR k d⟫_ℂ-((∫ q in (0:Q)..1,eQ u q*d1 g q*Hprim q:Q):Z))-⟪mC0 gC o,B e⟫_ℂ:=by rw[b2,a1]
       _ = -((∫ q in (0:Q)..1,eQ u q*d1 g q*Hprim q:Q):Z):=by rw[b8];ring
       _ = ⟪mC0 u (B e),B (oR f hf)⟫_ℂ:=by rw[a4,b7]
       _ = ⟪(star B) (mC0 u (B e)),oR f hf⟫_ℂ:=by rw[clmS,clmAl]
 let diff_f (q:Q):Q:=rRe (mC0 u e-mB o e) q-G q;have t:ContinuousOn diff_f Q1:=(zd _).sub a2.continuousOn
 have b9:S (mC0 u e-mB o e)-(star B) (mC0 u (B e))=oR diff_f t:=by
  rw[a5,b1];apply lpEx
  filter_upwards [lpSb (oR (rRe (mC0 u e-mB o e)) (zd _)) (oR G a2.continuousOn),z8 (zd _),z8 a2.continuousOn,z8 t] with q hs h1 h2 h3
  rw[hs,Pi.sub_apply,h1,h2,h3];dsimp only[diff_f];push_cast;ring
 have c9:⟪S (mC0 u e-mB o e)-(star B) (mC0 u (B e)),S (mC0 u e-mB o e)-(star B) (mC0 u (B e))⟫_ℂ=0:=by
  nth_rw 2 [b9];rw[inner_sub_left,a8 diff_f t,sS]
 exact sub_eq_zero.mp (inner_self_eq_zero.mp c9)
lemma q7 {δ:Q} (h0:0< δ) {f:Q->H} (hf:ContinuousOn f (Icc 0 δ)) {t:Q} (q:t∈Ioo 0 δ):HasDerivAt (λ x=>∫ s in (0:Q)..x,S (heat S (x-s) (f s))) (S (f t)-∫ s in (0:Q)..t,heat S (t-s) (f s)) t:=by
 obtain ⟨Mf,g8⟩:=iCp.exists_bound_of_continuousOn hf;have e6:0<=Mf:=(nNn (f 0)).trans (g8 0 ⟨lRf,h0.le⟩);have a5:∀ s∈Icc (0:Q) δ,‖f s‖<=Mf:=λ s hs=>g8 s hs
 have j:∀ x∈Icc (0:Q) δ,IntervalIntegrable (λ s=>heat S (x-s) (f s)) volume 0 x:=by
  intro x hx;rw[iiIoc hx.1,IntegrableOn,<-mRc iAo];refine yx (C:=Mf) ?_ ?_
  · have hc:ContinuousOn (λ s=>heat S (x-s) (f s)) (Ioo 0 x):=by
     intro s hs;have hK:ContinuousAt (λ u=>heat S (x-u)) s:=((zs (sbP.mpr hs.2)).continuousAt).comp (cAc.sub cAt)
     exact hK.continuousWithinAt.clm_apply (hf s ⟨hs.1.le,hs.2.le.trans hx.2⟩ |>.mono λ u hu=>⟨hu.1.le,hu.2.le.trans hx.2⟩)
    exact hc.aestronglyMeasurable mIo
  · filter_upwards [aRm mIo] with s hs
    exact ((heat S (x-s)).le_opNorm (f s)).trans ((mLm (j2 S (sbP.mpr hs.2).le) (a5 s ⟨hs.1.le,hs.2.le.trans hx.2⟩) (nNn _) zL1).trans (by simp))
 have e:∀ x∈Icc (0:Q) δ,IntervalIntegrable (λ s=>S (heat S (x-s) (f s))) volume 0 x:=λ x hx=>⟨(S.restrictScalars Q).integrable_comp (j x hx).1,(S.restrictScalars Q).integrable_comp (j x hx).2⟩
 have a8:∀ {s a b:Q},s< a->a<=b->S (heat S (b-s) (f s))-S (heat S (a-s) (f s))=-∫ u in a..b,heat S (u-s) (f s):=by
  intro s a b l1 g7
  have hd:∀ u∈uIcc a b,HasDerivAt (λ w=>S (heat S (w-s) (f s))) (-heat S (u-s) (f s)) u:=by
   intro u hu;rw[uOl g7] at hu;have c8:0< u-s:=by linarith [hu.1]
   have h1:HasDerivAt (λ w=>heat S (w-s) (f s)) (-gen S (u-s) (f s)) u:=hDr (by simpa using (zs c8).scomp u ((hdI' u).sub_const s)) (f s)
   have h2:=(S.restrictScalars Q).hasFDerivAt.comp_hasDerivAt u h1
   have i2:(S.restrictScalars Q) (-gen S (u-s) (f s))=-heat S (u-s) (f s):=by
    change S (-gen S (u-s) (f s))=-heat S (u-s) (f s);rw[mNg];congr 1;exact cAg (λ T:H →L[Z] H=>T (f s)) (ya S zn c8).symm
   rwa [i2] at h2
  have b1:IntervalIntegrable (λ u=>-heat S (u-s) (f s)) volume a b:=by
   refine ContinuousOn.intervalIntegrable ?_;rw[uOl g7];intro u hu;have hK:ContinuousAt (λ w=>heat S (w-s)) u:=((zs (by linarith [hu.1])).continuousAt).comp (cAt.sub cAc)
   exact (hK.clm_apply cAc).neg.continuousWithinAt
  have f2:=ftcU hd b1;rw[iNg] at f2;exact f2.symm
 have c6:∀ {τ:Q},0< τ->∀ v:H,‖S (heat S τ v)-S v‖<=τ*‖v‖:=λ {τ} hτ v=>by
  have h1:S (heat S τ v)-S v=(S*heat S τ-S) v:=rfl;rw[h1];exact ((S*heat S τ-S).le_opNorm v).trans (mNr (z64 hτ) (nNn v))
 rw[hdTs,mTn];intro ε i9;have l0:0< t:=q.1;let h:Q:=Mf+1;have a0:0< h:=by positivity
 let m:Q:=min (t/2) (ε/(12*h));have e7:0< m:=lMn (by positivity) (by positivity)
 obtain ⟨d6,f4,e4⟩:=mCw.mp (hf t (iicC q)) (ε/(6*(‖S‖+1))) (by positivity)
 let r:Q:=min (min (min (t-m) (δ-t)) (min (m/2) d6)) (min (ε/(6*h)) (ε*m/(12*(t+1)*h)))
 have hr:0< r:=by
  have h1:0< t-m:=by linarith [mnL (t/2) (ε/(12*h))]
  have h2:0< δ-t:=sbP.mpr q.2;exact lMn (lMn (lMn h1 h2) (lMn (by positivity) f4)) (lMn (by positivity) (by positivity))
 rw[evN,mEn];refine ⟨r,hr,λ x hdx hne=>?_⟩
 have c7:|x-t| < r:=by simpa [rDe] using hdx
 have d:x∈Ioo 0 δ:=by
  have h1:|x-t| < t-m:=((c7.trans_le (mnL _ _)).trans_le (mnL _ _)).trans_le (mnL _ _);have h2:|x-t| < δ-t:=((c7.trans_le (mnL _ _)).trans_le (mnL _ _)).trans_le (mnR _ _);exact ⟨by linarith [(abs_lt.mp h1).1],by linarith [(abs_lt.mp h2).2]⟩
 have c0:|x-t| < m/2:=((c7.trans_le (mnL _ _)).trans_le (mnR _ _)).trans_le (mnL _ _);have d9:|x-t| < d6:=((c7.trans_le (mnL _ _)).trans_le (mnR _ _)).trans_le (mnR _ _);have e1:|x-t| < ε/(6*h):=(c7.trans_le (mnR _ _)).trans_le (mnL _ _);have e0:|x-t| < ε*m/(12*(t+1)*h):=(c7.trans_le (mnR _ _)).trans_le (mnR _ _);have f5:h*(ε/(12*h))=ε/12:=by field_simp[a0.ne']
 have i7:h*m<=ε/12:=(mNl (mnR (t/2) (ε/(12*h))) a0.le).trans f5.le;let a:Q:=t-m;have a7:0< a:=by dsimp only[a];linarith [mnL (t/2) (ε/(12*h))]
 have b6:a< x:=by dsimp only[a];linarith [(abs_lt.mp c0).1]
 have a6:a< t:=by dsimp only[a];linarith
 have b2:a< min x t:=lMn b6 a6;have a9:x-t≠0:=sub_ne_zero.mpr hne;have l:0 < |x-t|:=abs_pos.mpr a9
 have o:∀ {s:Q},s< min x t->S (heat S (x-s) (f s))-S (heat S (t-s) (f s))=-∫ u in t..x,heat S (u-s) (f s):=by
  intro s hs;rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1:=a8 (s:=s) (a:=x) (b:=t) (hs.trans_le (mnL _ _)) hlt.le
    rw[iSym x t,neg_neg];have h2:=cAg Neg.neg h1;rw[neg_sub,neg_neg] at h2;exact h2
  · exact a8 (hs.trans_le (mnR _ _)) hgt.le
 let a3:H:=if t< x then ∫ s in t..x,S (heat S (x-s) (f s)) else -∫ s in x..t,S (heat S (t-s) (f s))
 have g2:‖(x-t)⁻¹•a3-S (f t)‖<=ε/3:=by
  have a1:S (f t)=(x-t)⁻¹•∫ _ in t..x,S (f t):=by rw[iCt,sSm,inv_mul_cancel₀ a9,oSm]
  have a2:∀ {y s:Q},s∈Ioo (min x t) (max x t)->y=max x t->‖S (heat S (y-s) (f s))-S (f t)‖<=ε/3:=by
   intro y s hs hy;have h4:0< y-s:=by rw[hy];exact sbP.mpr hs.2
   have d8:y-s<=|x-t|:=by
    rw[hy];rcases le_total x t with hle | hle
    · rw[min_eq_left hle,mxR hle] at hs;rw[mxR hle,abs_of_nonpos (by linarith)];linarith [hs.1]
    · rw[min_eq_right hle,mxL hle] at hs;rw[mxL hle,aOn (by linarith)];linarith [hs.1]
   have b7:s∈Icc (0:Q) δ:=⟨(lMn d.1 q.1).le.trans hs.1.le,hs.2.le.trans (max_le d.2.le q.2.le)⟩
   have f7:dist s t< d6:=by
    rw[rDe]
    have h1:|s-t|<=|x-t|:=by
     rcases le_total x t with hle | hle
     · rw[min_eq_left hle,mxR hle] at hs
       rw[abs_of_nonpos (by linarith [hs.2]),abs_of_nonpos (by linarith)];linarith [hs.1]
     · rw[min_eq_right hle,mxL hle] at hs
       rw[aOn (by linarith [hs.1]),aOn (by linarith)];linarith [hs.2]
    exact h1.trans_lt d9
   have h1:‖S (heat S (y-s) (f s))-S (f s)‖<=Mf*|x-t|:=(c6 h4 (f s)).trans (by
     have:=mLm d8 (a5 s b7) (nNn _) (aNn _);linarith)
   have l5:Mf*|x-t|<=ε/6:=by
    have i1:Mf<=h:=by dsimp only[h];linarith
    have l4:=mLm i1 e1.le (aNn _) a0.le;have f3:h*(ε/(6*h))=ε/6:=by field_simp[a0.ne']
    linarith
   have h2:‖S (f s)-S (f t)‖<=ε/6:=by
    rw[<-mSb];have i0:‖f s-f t‖< ε/(6*(‖S‖+1)):=by simpa [dEn] using e4 b7 f7
    have i6:=(S.le_opNorm (f s-f t)).trans (mNr (show ‖S‖<=‖S‖+1 by linarith) (nNn _))
    have f3:(‖S‖+1)*(ε/(6*(‖S‖+1)))=ε/6:=by field_simp[(show 0< ‖S‖+1 by positivity).ne']
    have i5:=mLpL i0 (show 0< ‖S‖+1 by positivity)
    linarith
   have h6:S (heat S (y-s) (f s))-S (f t)=(S (heat S (y-s) (f s))-S (f s))+(S (f s)-S (f t)):=by abel
   rw[h6];exact (nAl _ _).trans (by linarith)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have a4:a3=∫ s in t..x,S (heat S (t-s) (f s)):=by
     dsimp only[a3];rw[if_neg hlt.not_gt,iSym x t]
    have c2:x∈uIcc (0:Q) t:=by rw[uOl q.1.le];exact ⟨d.1.le,hlt.le⟩
    rw[a4,a1,<-sSb,<-iSb
     ((e t (iicC q)).mono_set (uSur c2) |>.symm)
     iiC,nSm,rNa,abs_inv]
    have b9:∀ᵐ s ∂volume,s∈uIoc t x->‖S (heat S (t-s) (f s))-S (f t)‖<=ε/3:=by
     rw[uIoc_of_ge hlt.le,<-aeR mIc,<-mRc iAo]
     filter_upwards [aRm mIo] with s hs
     exact a2 (by rw[min_eq_left hlt.le,mxR hlt.le];exact hs) (mxR hlt.le).symm
    have hi:=nIca b9;rw[inv_mul_le_iff₀ l,mul_comm];exact hi
  · have a4:a3=∫ s in t..x,S (heat S (x-s) (f s)):=by
     dsimp only[a3];rw[if_pos hgt]
    have c3:t∈uIcc (0:Q) x:=by rw[uOl d.1.le];exact ⟨q.1.le,hgt.le⟩
    rw[a4,a1,<-sSb,<-iSb
     ((e x (iicC d)).mono_set (uSur c3))
     iiC,nSm,rNa,abs_inv]
    have b9:∀ᵐ s ∂volume,s∈uIoc t x->‖S (heat S (x-s) (f s))-S (f t)‖<=ε/3:=by
     rw[uOcl hgt.le,<-aeR mIc,<-mRc iAo]
     filter_upwards [aRm mIo] with s hs
     exact a2 (by rw[min_eq_right hgt.le,mxL hgt.le];exact hs) (mxL hgt.le).symm
    have hi:=nIca b9;rw[inv_mul_le_iff₀ l,mul_comm];exact hi
 have k:a∈uIcc (0:Q) x:=by rw[uOl d.1.le];exact ⟨a7.le,b6.le⟩
 have i:a∈uIcc (0:Q) t:=by rw[uOl q.1.le];exact ⟨a7.le,a6.le⟩
 have c5:(∫ s in (0:Q)..x,S (heat S (x-s) (f s)))-(∫ s in (0:Q)..t,S (heat S (t-s) (f s)))=(∫ s in (0:Q)..a,(S (heat S (x-s) (f s))-S (heat S (t-s) (f s))))+(∫ s in a..(min x t),(S (heat S (x-s) (f s))-S (heat S (t-s) (f s))))+a3:=by
  have d4:(∫ s in (0:Q)..x,S (heat S (x-s) (f s)))=(∫ s in (0:Q)..a,S (heat S (x-s) (f s)))+(∫ s in a..x,S (heat S (x-s) (f s))):=(iAa ((e x (iicC d)).mono_set (uSul k)) ((e x (iicC d)).mono_set (uSur k))).symm;have d5:(∫ s in (0:Q)..t,S (heat S (t-s) (f s)))=(∫ s in (0:Q)..a,S (heat S (t-s) (f s)))+(∫ s in a..t,S (heat S (t-s) (f s))):=(iAa ((e t (iicC q)).mono_set (uSul i)) ((e t (iicC q)).mono_set (uSur i))).symm;have d3:(∫ s in (0:Q)..a,(S (heat S (x-s) (f s))-S (heat S (t-s) (f s))))=(∫ s in (0:Q)..a,S (heat S (x-s) (f s)))-(∫ s in (0:Q)..a,S (heat S (t-s) (f s))):=iSb ((e x (iicC d)).mono_set (uSul k)) ((e t (iicC q)).mono_set (uSul i));rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw[min_eq_left hlt.le]
    have b0:a3=-∫ s in x..t,S (heat S (t-s) (f s)):=by dsimp only[a3];rw[if_neg hlt.not_gt]
    have e3:(∫ s in a..t,S (heat S (t-s) (f s)))=(∫ s in a..x,S (heat S (t-s) (f s)))+(∫ s in x..t,S (heat S (t-s) (f s))):=(iAa ((e t (iicC q)).mono_set (by rw[uOl q.1.le,uOl b6.le];exact iIcc a7.le hlt.le)) ((e t (iicC q)).mono_set (by rw[uOl q.1.le,uOl hlt.le];exact iIcc d.1.le lRf))).symm
    have b8:(∫ s in a..x,(S (heat S (x-s) (f s))-S (heat S (t-s) (f s))))=(∫ s in a..x,S (heat S (x-s) (f s)))-(∫ s in a..x,S (heat S (t-s) (f s))):=iSb ((e x (iicC d)).mono_set (uSur k)) ((e t (iicC q)).mono_set (by rw[uOl q.1.le,uOl b6.le];exact iIcc a7.le hlt.le))
    rw[d4,d5,e3,d3,b8,b0];abel
  · rw[min_eq_right hgt.le]
    have b0:a3=∫ s in t..x,S (heat S (x-s) (f s)):=by dsimp only[a3];rw[if_pos hgt]
    have e2:(∫ s in a..x,S (heat S (x-s) (f s)))=(∫ s in a..t,S (heat S (x-s) (f s)))+(∫ s in t..x,S (heat S (x-s) (f s))):=(iAa ((e x (iicC d)).mono_set (by rw[uOl d.1.le,uOl a6.le];exact iIcc a7.le hgt.le)) ((e x (iicC d)).mono_set (by rw[uOl d.1.le,uOl hgt.le];exact iIcc q.1.le lRf))).symm
    have b8:(∫ s in a..t,(S (heat S (x-s) (f s))-S (heat S (t-s) (f s))))=(∫ s in a..t,S (heat S (x-s) (f s)))-(∫ s in a..t,S (heat S (t-s) (f s))):=iSb ((e x (iicC d)).mono_set (by rw[uOl d.1.le,uOl a6.le];exact iIcc a7.le hgt.le)) ((e t (iicC q)).mono_set (uSur i))
    rw[d4,d5,e2,d3,b8,b0];abel
 have g1:‖(x-t)⁻¹•(∫ s in (0:Q)..a,(S (heat S (x-s) (f s))-S (heat S (t-s) (f s))))+(∫ s in (0:Q)..a,heat S (t-s) (f s))‖<=ε/6:=by
  have g4:(x-t)⁻¹•(∫ s in (0:Q)..a,(S (heat S (x-s) (f s))-S (heat S (t-s) (f s))))=∫ s in (0:Q)..a,(x-t)⁻¹•(S (heat S (x-s) (f s))-S (heat S (t-s) (f s))):=(iSm2 (x-t)⁻¹ _).symm;have f6:IntervalIntegrable (λ s=>(x-t)⁻¹•(S (heat S (x-s) (f s))-S (heat S (t-s) (f s)))) volume 0 a:=(((e x (iicC d)).mono_set (uSul k)).sub ((e t (iicC q)).mono_set (uSul i))).smul (x-t)⁻¹
  rw[g4,<-iAd f6
   ((j t (iicC q)).mono_set (uSul i))]
  have h9:∀ s∈uIoc (0:Q) a,‖(x-t)⁻¹•(S (heat S (x-s) (f s))-S (heat S (t-s) (f s)))+heat S (t-s) (f s)‖<=(2/m)*Mf*|x-t|:=by
   intro s hs;rw[uOcl a7.le] at hs;have b7:s∈Icc (0:Q) δ:=⟨hs.1.le,(hs.2.trans a6.le).trans q.2.le⟩;have h7:s< min x t:=lLt hs.2 b2;rw[o h7,smul_neg];have e5:heat S (t-s) (f s)=(x-t)⁻¹•∫ _ in t..x,heat S (t-s) (f s):=by rw[iCt,sSm,inv_mul_cancel₀ a9,oSm]
   rw[e5,show -((x-t)⁻¹•∫ u in t..x,heat S (u-s) (f s))+(x-t)⁻¹•∫ _ in t..x,heat S (t-s) (f s)=(x-t)⁻¹•((∫ _ in t..x,heat S (t-s) (f s))-(∫ u in t..x,heat S (u-s) (f s))) by
    rw[sSb];abel]
   have b1:IntervalIntegrable (λ u=>heat S (u-s) (f s)) volume t x:=by
    refine ContinuousOn.intervalIntegrable λ u hu=>?_
    have c8:0< u-s:=by
     rw[uIcc_eq_union] at hu;rcases hu with hu | hu <;> linarith [hu.1,hs.2,b6,a6]
    exact (ContinuousAt.comp (g:=heat S) (f:=λ w=>w-s) (zs c8).continuousAt (cId.sub (cCn (y:=s))).continuousAt).clm_apply cAc |>.continuousWithinAt
   rw[<-iSb iiC b1,nSm,rNa,abs_inv]
   have hi:=nIc (a:=t) (b:=x) (f:=λ u=>heat S (t-s) (f s)-heat S (u-s) (f s)) (C:=(2/m)*Mf*|x-t|) (λ u hu=>by
    have g3:m/2<=min u t-s:=by
     have d0:min x t<=u:=by
      rw[uIoc_eq_union] at hu;rcases hu with hu | hu
      · exact (mnR x t).trans hu.1.le
      · exact (mnL x t).trans hu.1.le
     have l3:min u t>=min x t:=le_min d0 (mnR x t);have l2:min x t-a>=m/2:=by dsimp only[a];linarith [le_min (show t-m/2<=x by linarith [(abs_lt.mp c0).1]) (show t-m/2<=t by linarith)]
     linarith [hs.2]
    have f0:=cMvt (f:=λ w=>heat S (w-s) (f s)) (f':=λ w=>-gen S (w-s) (f s)) (s:=Icc (min u t) (max u t)) (λ w hw=>by
      have g6:0< w-s:=by linarith [hw.1]
      have h1:HasDerivAt (λ z=>heat S (z-s) (f s)) (-gen S (w-s) (f s)) w:=hDr (by simpa using (zs g6).scomp w ((hdI' w).sub_const s)) (f s)
      exact h1.hasDerivWithinAt)
     (λ w hw=>by
      have g6:m/2<=w-s:=by linarith [hw.1]
      have b5:0< w-s:=by linarith
      rw[norm_neg];have h1:=((gen S (w-s)).le_opNorm (f s)).trans (mLm (norm_gen_le S b5) (a5 s b7) (nNn _) (by positivity))
      have g5:1/(w-s)<=2/m:=by rw[div_le_div_iff₀ b5 e7];linarith
      exact h1.trans (mNr g5 e6))
     (cvI _ _) ⟨mnL _ _,lMl _ _⟩ ⟨mnR _ _,lMr _ _⟩
    have h5:|t-u|<=|x-t|:=by
     rw[abs_sub_comm];rcases le_total t x with hle | hle
     · rw[uOcl hle] at hu;rw[aOn (by linarith [hu.1]),aOn (by linarith)];linarith [hu.2]
     · rw[uIoc_of_ge hle] at hu;rw[abs_of_nonpos (by linarith [hu.2]),abs_of_nonpos (by linarith)];linarith [hu.1]
    rw[rNa] at f0
    exact f0.trans (by
     have:=mNl h5 (show 0<=2/m*Mf by positivity);linarith))
   rw[inv_mul_le_iff₀ l];linarith
  have hi:=nIc h9;rw[sZ,aOp a7] at hi
  have h1:(2/m)*Mf*|x-t| * a<=(2/m)*h*(t+1)*|x-t|:=by
   have f8:a<=t+1:=by dsimp only[a];linarith
   have f9:Mf<=h:=by dsimp only[h];linarith
   have f1:=mLm (mNl f9 (by positivity:0<=2/m)) f8 a7.le (by positivity)
   have g9:=mNr f1 (aNn (x-t));linarith
  have h2:(2/m)*h*(t+1)*|x-t|<=ε/6:=by
   have f1:=mNl e0.le (show 0<=(2/m)*h*(t+1) by positivity)
   have f3:(2/m)*h*(t+1)*(ε*m/(12*(t+1)*h))=ε/6:=by
    field_simp[e7.ne',a0.ne',(show 0< t+1 by linarith [q.1]).ne'];ring
   linarith
  exact hi.trans (h1.trans h2)
 have e9:‖(x-t)⁻¹•∫ s in a..(min x t),(S (heat S (x-s) (f s))-S (heat S (t-s) (f s)))‖<=ε/12:=by
  rw[nSm,rNa,abs_inv]
  have b9:∀ᵐ s ∂volume,s∈uIoc a (min x t)->‖S (heat S (x-s) (f s))-S (heat S (t-s) (f s))‖<=Mf*|x-t|:=by
   rw[uOcl b2.le,<-aeR mIc,<-mRc iAo]
   filter_upwards [aRm mIo] with s hs
   have b7:s∈Icc (0:Q) δ:=⟨a7.le.trans hs.1.le,(hs.2.le.trans (mnR _ _)).trans q.2.le⟩;rw[o hs.2,norm_neg]
   have hi:=nIc (a:=t) (b:=x) (f:=λ u=>heat S (u-s) (f s)) (C:=Mf) (λ u hu=>by
    have c8:0< u-s:=by
     have d0:min x t<=u:=by
      rw[uIoc_eq_union] at hu;rcases hu with hu | hu
      · exact (mnR x t).trans hu.1.le
      · exact (mnL x t).trans hu.1.le
     linarith [hs.2]
    exact ((heat S (u-s)).le_opNorm (f s)).trans ((mLm (j2 S c8.le) (a5 s b7) (nNn _) zL1).trans (by simp)))
   exact hi
  have hi:=nIca b9;rw[aOp (sbP.mpr b2)] at hi;have d7:min x t-a<=m:=by dsimp only[a];linarith [mnR x t]
  have h1:|x-t|⁻¹*(Mf*|x-t| * (min x t-a))=Mf*(min x t-a):=by field_simp[l.ne']
  have h2:Mf*(min x t-a)<=h*m:=mLm (by dsimp only[h];linarith) d7 (sbP.mpr b2).le a0.le
  have h3:=mNl hi (inv_nonneg.mpr l.le);linarith
 have e8:‖∫ s in a..t,heat S (t-s) (f s)‖<=ε/12:=by
  have b9:∀ᵐ s ∂volume,s∈uIoc a t->‖heat S (t-s) (f s)‖<=Mf:=by
   rw[uOcl a6.le,<-aeR mIc,<-mRc iAo]
   filter_upwards [aRm mIo] with s hs
   have b7:s∈Icc (0:Q) δ:=⟨a7.le.trans hs.1.le,hs.2.le.trans q.2.le⟩;exact ((heat S (t-s)).le_opNorm (f s)).trans ((mLm (j2 S (sbP.mpr hs.2).le) (a5 s b7) (nNn _) zL1).trans (by simp))
  have hi:=nIca b9;have d7:|t-a|=m:=by dsimp only[a];rw[sub_sub_cancel,aOp e7]
  rw[d7] at hi;have h2:Mf*m<=h*m:=mNr (by dsimp only[h];linarith) e7.le
  linarith
 have c4:(∫ s in (0:Q)..t,heat S (t-s) (f s))=(∫ s in (0:Q)..a,heat S (t-s) (f s))+(∫ s in a..t,heat S (t-s) (f s)):=(iAa ((j t (iicC q)).mono_set (uSul i)) ((j t (iicC q)).mono_set (uSur i))).symm;rw[dEn,slM,c5,c4,sAd,sAd];have h8:(x-t)⁻¹•(∫ s in (0:Q)..a,(S (heat S (x-s) (f s))-S (heat S (t-s) (f s))))+(x-t)⁻¹•(∫ s in a..(min x t),(S (heat S (x-s) (f s))-S (heat S (t-s) (f s))))+(x-t)⁻¹•a3-(S (f t)-((∫ s in (0:Q)..a,heat S (t-s) (f s))+(∫ s in a..t,heat S (t-s) (f s))))=((x-t)⁻¹•(∫ s in (0:Q)..a,(S (heat S (x-s) (f s))-S (heat S (t-s) (f s))))+(∫ s in (0:Q)..a,heat S (t-s) (f s)))+(x-t)⁻¹•(∫ s in a..(min x t),(S (heat S (x-s) (f s))-S (heat S (t-s) (f s))))+(∫ s in a..t,heat S (t-s) (f s))+((x-t)⁻¹•a3-S (f t)):=by abel
 rw[h8];exact ((nAl _ _).trans (aLa ((nAl _ _).trans (aLa (nAl _ _) lRf)) lRf)).trans_lt (by linarith)
def qe {M:Q} (d:IDat M) (l:Q):C(Icc (0:Q) (df M),H):=pMp (dp d.hM) d l (sol d l).1
def v0 {M:Q} (d:IDat M) (l:Q):C(Icc (0:Q) (df M),H):=z95 d l+(pLn d l (sol' d l).1+ju d l (sol d l).1)
lemma qz {M:Q} (d:IDat M) {h:Q} (e:h∈Ioo (1/2:Q) 2):HND (qe d) (v0 d h) h:=by
 have i:qe d=λ l=>k29 d l+pLn d l (sol d l).1:=by funext l;exact zr d l (sol d l).1
 rw[i];exact (kz d e).add (ye d e (yn d e).fst)
lemma k9 {M:Q} (d:IDat M):∃ w:C(Icc (0:Q) (df M),H),HND (v0 d) w 1:=by
 have e:(1:Q)∈Ioo (1/2:Q) 2:=⟨by norm_num,by norm_num⟩
 obtain ⟨l,j⟩:=wz d e;have i:=ye d e (v5 d).fst;obtain ⟨k,h⟩:=jy d e (yn d e).fst;exact ⟨_,j.add (i.add h)⟩
def z57 {M:Q} (d:IDat M):C(Icc (0:Q) (df M),H):=Classical.choose (k9 d)
lemma z32 {M:Q} (d:IDat M):HND (v0 d) (z57 d) 1:=Classical.choose_spec (k9 d)
lemma y49 {M:Q} (d:IDat M) {l:Q} (hl:l∈Ioo (1/2:Q) 2) {t:Q} (q:0<=t) (o:t<=df M) (m:l*t<=df M):qe d l ⟨t,q,o⟩=qe d 1 ⟨l*t,by nlinarith [hl.1],m⟩:=by
 have k:=dp d.hM;have e:0< l:=by linarith [hl.1]
 have a0:max l (1/4)=l:=mxL (by linarith [hl.1])
 have a1:max (1:Q) (1/4)=1:=mxL (by norm_num)
 have h:∀ f:H,hCv k f l ⟨t,q,o⟩=hCv k f 1 ⟨l*t,by nlinarith [hl.1],m⟩:=λ f=>by
  change (if t=0 then P f else heat S (max l (1/4)*t) f)=if l*t=0 then P f else heat S (max (1:Q) (1/4)*(l*t)) f;rw[a0,a1,oM]
  by_cases ht_z:t=0
  · simp[ht_z]
  · rw[if_neg ht_z,if_neg (mul_ne_zero e.ne' ht_z)]
 have a3:Vmap k d l (sol d l).1 ⟨t,q,o⟩=Vmap k d 1 (sol d 1).1 ⟨l*t,by nlinarith [hl.1],m⟩:=by
  change exp (-(max l (1/4)*t))•d.vC+max l (1/4)•_ = exp (-(max (1:Q) (1/4)*(l*t)))•d.vC+max (1:Q) (1/4)•_;rw[a0,a1,oM,oSm];congr 1
  have j:=intervalIntegral.integral_comp_mul_left (a:=(0:Q)) (b:=t) (c:=l) (f:=λ v=>if hv:v∈Icc (0:Q) (df M) then
    exp (-(1*(l*t-v)))•(sol d 1).1 ⟨v,hv⟩ else 0)
  rw[mZ] at j
  have a4:(∫ u in (0:Q)..t,if hu:u∈Icc (0:Q) (df M) then
     exp (-(l*(t-u)))•(sol d l).1 ⟨u,hu⟩ else 0) =
    ∫ u in (0:Q)..t,if hv:l*u∈Icc (0:Q) (df M) then
     exp (-(1*(l*t-l*u)))•(sol d 1).1 ⟨l*u,hv⟩ else 0:=by
   refine iCg λ u hu=>?_
   rw[uOl q] at hu;have i:u∈Icc (0:Q) (df M):=⟨hu.1,hu.2.trans o⟩;have w:l*u∈Icc (0:Q) (df M):=⟨mL0 e.le i.1,(mNl hu.2 e.le).trans m⟩;rw[dPs i,dPs w,show 1*(l*t-l*u)=l*(t-u) by ring,(z51 d hl i.1 i.2 w.2).1]
  change l•(∫ u in (0:Q)..t,if hu:u∈Icc (0:Q) (df M) then exp (-(l*(t-u)))•(sol d l).1 ⟨u,hu⟩ else 0)=_;rw[a4,j e.ne',sSm,mul_inv_cancel₀ e.ne',oSm]
 have r:l•vSc k zL1 z2 (λ _ hτ=>z4 hτ) (cCLM oRC (sol d l).1) l ⟨t,q,o⟩=vSc k zL1 z2 (λ _ hτ=>z4 hτ) (cCLM oRC (sol d 1).1) 1 ⟨l*t,by nlinarith [hl.1],m⟩:=by
  change l•∫ u in (0:Q)..t,(if hu:u∈Icc (0:Q) (df M) then
    oEH (max l (1/4)*(t-u)) (oRC ((sol d l).1 ⟨u,hu⟩)) else 0) =
   ∫ v in (0:Q)..(l*t),(if hv:v∈Icc (0:Q) (df M) then
    oEH (max (1:Q) (1/4)*(l*t-v)) (oRC ((sol d 1).1 ⟨v,hv⟩)) else 0)
  rw[a0,a1]
  have j:=intervalIntegral.integral_comp_mul_left (a:=(0:Q)) (b:=t) (c:=l) (f:=λ v=>if hv:v∈Icc (0:Q) (df M) then
    oEH (1*(l*t-v)) (oRC ((sol d 1).1 ⟨v,hv⟩)) else 0)
  rw[mZ] at j
  have a4:(∫ u in (0:Q)..t,if hu:u∈Icc (0:Q) (df M) then
     oEH (l*(t-u)) (oRC ((sol d l).1 ⟨u,hu⟩)) else 0) =
    ∫ u in (0:Q)..t,if hv:l*u∈Icc (0:Q) (df M) then
     oEH (1*(l*t-l*u)) (oRC ((sol d 1).1 ⟨l*u,hv⟩)) else 0:=by
   refine iCg λ u hu=>?_
   rw[uOl q] at hu;have i:u∈Icc (0:Q) (df M):=⟨hu.1,hu.2.trans o⟩;have w:l*u∈Icc (0:Q) (df M):=⟨mL0 e.le i.1,(mNl hu.2 e.le).trans m⟩;rw[dPs i,dPs w,show 1*(l*t-l*u)=l*(t-u) by ring,(z51 d hl i.1 i.2 w.2).1]
  rw[a4,j e.ne',sSm,mul_inv_cancel₀ e.ne',oSm]
 dsimp only[qe,pMp,eMd,cCLM,ContinuousMap.sub_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.coe_mk];rw[a0,a1,oM,oSm,h d.lW,h (oRC d.vC),a3];exact cAg (λ z=>_-z) r
def sp1 {M:Q} (d:IDat M) (t:Q):H:=qe d 1 (clD (dp d.hM) t)
def spd {M:Q} (d:IDat M) (t:Q):H:=t⁻¹•v0 d 1 (clD (dp d.hM) t)
def spdd {M:Q} (d:IDat M) (t:Q):H:=(t^2)⁻¹•z57 d (clD (dp d.hM) t)
lemma wn {M:Q} (d:IDat M) {t:Q} (i:t∈Ioo (0:Q) (df M)):HND (sp1 d) (spd d t) t:=by
 have w:(1:Q)∈Ioo (1/2:Q) 2:=⟨by norm_num,by norm_num⟩
 have q:=yg (qz d w) ⟨t,iicC i⟩
 have o:HND (λ l=>sp1 d (t*l)) (v0 d 1 ⟨t,iicC i⟩) 1:=by
  let v:Q:=min (1/2) ((df M-t)/t);refine q.cN ⟨v,lMn (by norm_num) (div_pos (sbP.mpr i.2) i.1),λ l hl=>?_⟩
  have h:l∈Ioo (1/2:Q) 2:=by
   have:=abs_lt.mp (hl.trans_le (mnL _ _));exact ⟨by linarith,by linarith⟩
  have e:l*t<=df M:=by
   have u:=(abs_lt.mp (hl.trans_le (mnR _ _))).2;have r:=mLpR u i.1;rw[div_mul_cancel₀ _ i.1.ne'] at r;linarith
  dsimp only[sp1];rw[mul_comm t l,zc (dp d.hM) ⟨by nlinarith [h.1,i.1],e⟩]
  exact (y49 d h i.1.le i.2.le e).symm
 have j:HND (λ l=>sp1 d (t*l)) (v0 d 1 ⟨t,iicC i⟩) (t⁻¹*t):=by rwa [inv_mul_cancel₀ i.1.ne']
 have k:=j.cM (inv_ne_zero i.1.ne');have m:(λ s=>sp1 d (t*(t⁻¹*s)))=sp1 d:=by funext s;rw[<-mAs,mul_inv_cancel₀ i.1.ne',oM]
 rw[m] at k;dsimp only[spd];rwa [zc (dp d.hM) (iicC i)]
lemma j57 {M:Q} (d:IDat M) {l s:Q} (m:l∈Ioo (1/2:Q) 2) (hs:s∈Ioo (0:Q) (df M)) (k:l*s< df M):v0 d l ⟨s,iicC hs⟩=s•spd d (l*s):=by
 have e:l*s∈Ioo (0:Q) (df M):=⟨mPs (by linarith [m.1]) hs.1,k⟩
 let r:Q:=min (min (l-1/2) (2-l)) ((df M-l*s)/s);have o:0< r:=lMn (lMn (sbP.mpr m.1) (sbP.mpr m.2)) (div_pos (sbP.mpr k) hs.1);have v:=yg (qz d m) ⟨s,iicC hs⟩
 have u:HND (λ j=>sp1 d (s*j)) (s•spd d (l*s)) l:=by
  have t:HND (sp1 d) (spd d (l*s)) (s*l):=by rw[mul_comm s l];exact wn d e
  exact t.cM hs.1.ne'
 have q:HND (λ j=>qe d j ⟨s,iicC hs⟩) (s•spd d (l*s)) l:=by
  refine u.cN ⟨r,o,λ j hl'=>?_⟩
  have h1:=abs_lt.mp (hl'.trans_le (mnL _ _));have z:=abs_lt.mp (hl'.trans_le (mnR _ _));have w:=mLpR z.2 hs.1;rw[div_mul_cancel₀ _ hs.1.ne'] at w;have i:j∈Ioo (1/2:Q) 2:=⟨by linarith [mnL (l-1/2) (2-l)],by linarith [mnR (l-1/2) (2-l)]⟩
  have h:j*s<=df M:=by linarith
  dsimp only[sp1];rw[mul_comm s j,zc (dp d.hM) ⟨by nlinarith [i.1,hs.1],h⟩]
  exact y49 d i hs.1.le hs.2.le h
 exact v.unique q
lemma z80 {M:Q} (d:IDat M) {t:Q} (e:t∈Ioo (0:Q) (df M)):HND (spd d) (spdd d t) t:=by
 have r:=yg (z32 d) ⟨t,iicC e⟩
 have i:HND (λ l=>t•spd d (t*l)) (z57 d ⟨t,iicC e⟩) 1:=by
  let z:Q:=min (1/2) ((df M-t)/t);refine r.cN ⟨z,lMn (by norm_num) (div_pos (sbP.mpr e.2) e.1),λ l hl=>?_⟩
  have h:l∈Ioo (1/2:Q) 2:=by
   have:=abs_lt.mp (hl.trans_le (mnL _ _));exact ⟨by linarith,by linarith⟩
  have u:l*t< df M:=by
   have w:=(abs_lt.mp (hl.trans_le (mnR _ _))).2;have v:=mLpR w e.1;rw[div_mul_cancel₀ _ e.1.ne'] at v;linarith
  rw[mul_comm t l];exact (j57 d h e u).symm
 have q:=i.const_smul t⁻¹;have o:(λ l=>t⁻¹•(t•spd d (t*l)))=λ l=>spd d (t*l):=by funext l;rw[sSm,inv_mul_cancel₀ e.1.ne',oSm]
 rw[o] at q;have j:HND (λ l=>spd d (t*l)) (t⁻¹•z57 d ⟨t,iicC e⟩) (t⁻¹*t):=by rwa [inv_mul_cancel₀ e.1.ne']
 have k:=j.cM (inv_ne_zero e.1.ne');have m:(λ s=>spd d (t*(t⁻¹*s)))=spd d:=by funext s;rw[<-mAs,mul_inv_cancel₀ e.1.ne',oM]
 rw[m,sSm,<-mul_inv,<-sq] at k;dsimp only[spdd];rwa [zc (dp d.hM) (iicC e)]
lemma kp {M:Q} (d:IDat M) {t:Q} (e:t∈Ioo (0:Q) (df M)):HasDerivAt (sp1 d) (spd d t) t:=(wn d e).tH
lemma z24 {M:Q} (d:IDat M) {t:Q} (e:t∈Ioo (0:Q) (df M)):HasDerivAt (spd d) (spdd d t) t:=(z80 d e).tH
lemma y21 {M:Q} (d:IDat M):ContinuousOn (spd d) (Ioo 0 (df M)):=(continuousOn_inv₀.mono λ _ ht=>ht.1.ne').smul ((v0 d 1).continuous.comp (zt (dp d.hM))).continuousOn
lemma z89 {M:Q} (d:IDat M):ContinuousOn (spdd d) (Ioo 0 (df M)):=((coI.pow 2).inv₀ λ _ ht=>pow_ne_zero 2 ht.1.ne').smul ((z57 d).continuous.comp (zt (dp d.hM))).continuousOn
lemma y87 {f:Q->H} {f':H} {t:Q} (e:∀ s,IRH (f s)) (h:HasDerivAt f f' t):IRH f':=by
 have d:Tendsto (λ s=>slope f t s) (𝓝[≠] t) (𝓝 f'):=hdTs.mp h
 refine z84 d (Eventually.of_forall λ s=>?_)
 rw[slM];exact wg (qy (e s) (e t))
lemma y62 {M:Q} (d:IDat M) (t:Q):IRH (sp1 d t):=by
 dsimp only[sp1,qe];rw[<-y32 d (clD (dp d.hM) t)];exact y3 _
lemma wx {M:Q} (d:IDat M) {t:Q} (e:t∈Ioo (0:Q) (df M)):IRH (spd d t):=y87 (y62 d) (kp d e)
lemma y96 {M:Q} (d:IDat M) {t:Q} (i:t∈Ioo (0:Q) (df M)):IRH (spdd d t):=by
 have e:Tendsto (λ s=>slope (spd d) t s) (𝓝[≠] t) (𝓝 (spdd d t)):=hdTs.mp (z24 d i)
 refine z84 e ?_;have h:∀ᶠ s in 𝓝[≠] t,s∈Ioo (0:Q) (df M):=nWl (ioO.mem_nhds i)
 filter_upwards [h] with s hs
 rw[slM];exact wg (qy (wx d hs) (wx d i))
def sV1 {M:Q} (d:IDat M) (t:Q):CQ:=Vmap (dp d.hM) d 1 (sol d 1).1 (clD (dp d.hM) t)
def sr1 {M:Q} (d:IDat M) (t:Q):H:=rMp (dp d.hM) d 1 (sol d 1) (clD (dp d.hM) t)
def spC {M:Q} (d:IDat M) (t:Q):CQ:=pC d (clD (dp d.hM) t)
def sU {M:Q} (d:IDat M) (q t:Q):Q:=eQ (sU1 d t) q
def sV {M:Q} (d:IDat M) (q t:Q):Q:=eQ (sV1 d t) q
def Wb {M:Q} (d:IDat M) (t:Q):Q:=exp (-t)*(∫ x in (0:Q)..1,d.W0 x)+∫ s in (0:Q)..t,exp (-(t-s))*(∫ x in (0:Q)..1,sV d x s)
def sW {M:Q} (d:IDat M) (q t:Q):Q:=Wb d t+rRe (sp1 d t) q
lemma j4 {M:Q} (d:IDat M):Continuous (sV1 d):=(Vmap (dp d.hM) d 1 (sol d 1).1).continuous.comp (zt (dp d.hM))
lemma w8 {M:Q} (d:IDat M):Continuous (sr1 d):=(rMp (dp d.hM) d 1 (sol d 1)).continuous.comp (zt (dp d.hM))
lemma jn {M:Q} (d:IDat M):Continuous (spC d):=(pC d).continuous.comp (zt (dp d.hM))
lemma y2 {M:Q} (d:IDat M) (t:Q):oRC (spC d t)=sp1 d t:=y32 d (clD (dp d.hM) t)
lemma k19 {M:Q} (d:IDat M) (t:Q):P (sp1 d t)=sp1 d t:=j44 d (clD (dp d.hM) t)
lemma k35 {M:Q} (d:IDat M) (t:Q):sr1 d t=mC0 (sU1 d t) (sp1 d t)-mB (sx1 d t) (sp1 d t):=rfl
lemma y12 {M:Q} (d:IDat M) {t:Q} (e:t∈Icc (0:Q) (df M)):S (sr1 d t)=(star B) (mC0 (sU1 d t) (B (sp1 d t))):=by
 have j:(1:Q)∈Ioo (1/2:Q) 2:=⟨by norm_num,by norm_num⟩
 have i:P (oRC (sU1 d t))=(star B) (sx1 d t):=by
  dsimp only[sU1,sx1];rw[zc (dp d.hM) e];exact k5 d j ⟨t,e⟩
 have h:IRH (sx1 d t):=by
  dsimp only[sx1];rw[zc (dp d.hM) e];exact z72 d j ⟨t,e⟩
 rw[k35,<-y2 d t];exact j68 h i (by rw[y2];exact k19 d t)
lemma ka {M:Q} (d:IDat M) {q:Q} (k:q∈Q1) {t:Q} (l:t∈Icc (0:Q) (df M)):sV d q t=exp (-t)*(d.V0 q+∫ s in (0:Q)..t,exp s*sU d q s):=by
 have j:=dp d.hM;have o:max (1:Q) (1/4)=1:=mxL (by norm_num)
 have h:sV d q t=(Vmap j d 1 (sol d 1).1 ⟨t,l⟩) ⟨q,k⟩:=by dsimp only[sV,sV1];rw[zc j l];simp[eQ,k]
 rw[h]
 change (exp (-(max (1:Q) (1/4)*t))•d.vC+max (1:Q) (1/4)•∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) (df M) then
    exp (-(max (1:Q) (1/4)*(t-s)))•(sol d 1).1 ⟨s,hs⟩ else 0) ⟨q,k⟩=_
 rw[o,oM,oSm];simp only[ContinuousMap.add_apply,ContinuousMap.smul_apply,sEm]
 change exp (-t)*d.V0 q+(ContinuousMap.evalCLM Q (⟨q,k⟩:Q1)) (∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) (df M) then
    exp (-(1*(t-s)))•(sol d 1).1 ⟨s,hs⟩ else 0)=_
 simp_rw[oM]
 have m:IntervalIntegrable (λ s=>if hs:s∈Icc (0:Q) (df M) then
   exp (-(t-s))•(sol d 1).1 ⟨s,hs⟩ else 0) volume 0 t:=by
  refine ((coExp.comp ((cCn (y:=t)).sub cId).neg).smul (zw d)).continuousOn.intervalIntegrable.congr_ae ?_;rw[uOcl l.1]
  filter_upwards [aRm mIc] with s hs
  have e:s∈Icc (0:Q) (df M):=⟨hs.1.le,hs.2.trans l.2⟩
  show exp (-(t-s))•sU1 d s=_
  rw[dPs e];dsimp only[sU1];rw[zc j e]
 rw[<-(ContinuousMap.evalCLM Q (⟨q,k⟩:Q1)).intervalIntegral_comp_comm m]
 have i:(∫ s in (0:Q)..t,(ContinuousMap.evalCLM Q (⟨q,k⟩:Q1)) (if hs:s∈Icc (0:Q) (df M) then exp (-(t-s))•(sol d 1).1 ⟨s,hs⟩ else 0))=exp (-t)*∫ s in (0:Q)..t,exp s*sU d q s:=by
  rw[<-iCm];refine iCg λ s hs=>?_
  rw[uOl l.1] at hs;have e:s∈Icc (0:Q) (df M):=⟨hs.1,hs.2.trans l.2⟩;rw[dPs e];change exp (-(t-s))*(sol d 1).1 ⟨s,e⟩ ⟨q,k⟩=exp (-t)*(exp s*sU d q s);have r:sU d q s=(sol d 1).1 ⟨s,e⟩ ⟨q,k⟩:=by dsimp only[sU,sU1];rw[zc j e];simp[eQ,k]
  rw[r,<-mAs,<-eAd];congr 2;ring
 rw[i];ring
lemma wa {M:Q} (d:IDat M) {q:Q} (l:q∈Q1) {t:Q} (r:t∈Ico (0:Q) (df M)):HasDerivWithinAt (sV d q) (-sV d q t+sU d q t) (Ico (0:Q) (df M)) t:=by
 have u:=dp d.hM
 have k:Continuous (λ s=>exp s*sU d q s):=by
  have o:∀ s,sU d q s=(ContinuousMap.evalCLM Q (⟨q,l⟩:Q1)) (sU1 d s):=λ s=>by
   simp[sU,eQ,l]
  simp_rw[o];exact coExp.mul ((ContinuousMap.evalCLM Q (⟨q,l⟩:Q1)).continuous.comp (zw d))
 have i:HasDerivAt (λ x=>d.V0 q+∫ s in (0:Q)..x,exp s*sU d q s) (exp t*sU d q t) t:=by
  have o:=iHdR (k.intervalIntegrable 0 t) (k.stronglyMeasurableAtFilter _ _) k.continuousAt;exact (o.const_add (d.V0 q))
 have j:HasDerivAt (λ x=>exp (-x)) (-exp (-t)) t:=by
  have h:=(Real.hasDerivAt_exp (-t)).comp t (hdI t).neg;exact h.congr_deriv (by ring)
 have e:=(j.mul i).hasDerivWithinAt (s:=Ico (0:Q) (df M))
 have m:-exp (-t)*(d.V0 q+∫ s in (0:Q)..t,exp s*sU d q s)+exp (-t)*(exp t*sU d q t)=-sV d q t+sU d q t:=by
  rw[ka d l (iCco r),<-mAs,<-eAd,neg_add_cancel,Real.exp_zero,oM];ring
 rw[m] at e;exact e.congr (λ s hs=>ka d l (iCco hs)) (ka d l (iCco r))
lemma j19 {M:Q} (d:IDat M) {q:Q} (h:q∈Q1) {t:Q} (e:t∈Ioo (0:Q) (df M)):HasDerivAt (sV d q) (-sV d q t+sU d q t) t:=(wa d h (iicS e)).hasDerivAt (Ico_mem_nhds e.1 e.2)
lemma kv {M:Q} (d:IDat M) {t:Q} (w:t∈Ioo (0:Q) (df M)):HasDerivAt (λ s=>oRC (sV1 d s)) (oRC (-sV1 d t+sU1 d t)) t:=by
 have l:=dp d.hM;have v:max (1:Q) (1/4)=1:=mxL (by norm_num)
 have e:Continuous (λ s=>exp s•oRC (sU1 d s)):=coExp.smul (oRC.continuous.comp (zw d))
 have i:HasDerivAt (λ x=>oRC d.vC+∫ s in (0:Q)..x,exp s•oRC (sU1 d s)) (exp t•oRC (sU1 d t)) t:=(iHdR (e.intervalIntegrable 0 t) (e.stronglyMeasurableAtFilter _ _) e.continuousAt).const_add (oRC d.vC)
 have j:HasDerivAt (λ x=>exp (-x)) (-exp (-t)) t:=((Real.hasDerivAt_exp (-t)).comp t (hdI t).neg).congr_deriv (by ring)
 have k:=j.smul i
 have r:∀ x∈Ioo (0:Q) (df M),oRC (sV1 d x)=exp (-x)•(oRC d.vC+∫ s in (0:Q)..x,exp s•oRC (sU1 d s)):=by
  intro x m;have u:=iicC m;dsimp only[sV1];rw[zc l u]
  change oRC (exp (-(max (1:Q) (1/4)*x))•d.vC+max (1:Q) (1/4)•∫ s in (0:Q)..x,if hs:s∈Icc (0:Q) (df M) then
     exp (-(max (1:Q) (1/4)*(x-s)))•(sol d 1).1 ⟨s,hs⟩ else 0)=_
  simp_rw[v,oM,oSm];rw[mAd,mSm,sAd];congr 1
  have z:IntervalIntegrable (λ s=>if hs:s∈Icc (0:Q) (df M) then
    exp (-(x-s))•(sol d 1).1 ⟨s,hs⟩ else 0) volume 0 x:=by
   refine ((coExp.comp ((cCn (y:=x)).sub cId).neg).smul (zw d)).continuousOn.intervalIntegrable.congr_ae ?_;rw[uOcl m.1.le]
   filter_upwards [aRm mIc] with s hs
   have h:s∈Icc (0:Q) (df M):=⟨hs.1.le,hs.2.trans m.2.le⟩
   show exp (-(x-s))•sU1 d s=_
   rw[dPs h];dsimp only[sU1];rw[zc l h]
  rw[<-oRC.intervalIntegral_comp_comm z,<-iSm2];refine iCg λ s hs=>?_
  rw[uOl m.1.le] at hs;have h:s∈Icc (0:Q) (df M):=⟨hs.1,hs.2.trans m.2.le⟩;rw[dPs h,mSm,sSm,<-eAd];have q:(sol d 1).1 ⟨s,h⟩=sU1 d s:=by dsimp only[sU1];rw[zc l h]
  rw[q];congr 2;ring
 have o:exp (-t)•(exp t•oRC (sU1 d t))+(-exp (-t))•(oRC d.vC+∫ s in (0:Q)..t,exp s•oRC (sU1 d s))=oRC (-sV1 d t+sU1 d t):=by
  rw[neg_smul,<-r t w,sSm,<-eAd,neg_add_cancel,Real.exp_zero,oSm,mAd,mNg];abel
 exact (k.congr_deriv o).congr_of_eventuallyEq (by filter_upwards [ioO.mem_nhds w] with x m;exact r x m)
lemma j54 {M:Q} (d:IDat M) {t:Q} (_ht:t∈Ioo (0:Q) (df M)):HasDerivAt (Wb d) (-Wb d t+∫ x in (0:Q)..1,sV d x t) t:=by
 have j:Continuous (λ s=>∫ x in (0:Q)..1,sV d x s):=by
  have o:(λ s=>∫ x in (0:Q)..1,sV d x s)=λ s=>aR (oRC (sV1 d s)):=by
   funext s;change _ = aR (oR (eQ (sV1 d s)) (z0 _));rw[km];rfl
  rw[o];exact aR.continuous.comp (oRC.continuous.comp (j4 d))
 have m:Continuous (λ s=>exp s*∫ x in (0:Q)..1,sV d x s):=coExp.mul j
 have h:=(iHdR (m.intervalIntegrable 0 t) (m.stronglyMeasurableAtFilter _ _) m.continuousAt).const_add (∫ x in (0:Q)..1,d.W0 x);have i:HasDerivAt (λ x=>exp (-x)) (-exp (-t)) t:=((Real.hasDerivAt_exp (-t)).comp t (hdI t).neg).congr_deriv (by ring)
 have k:=i.mul h
 have e:∀ x,Wb d x=exp (-x)*((∫ y in (0:Q)..1,d.W0 y)+∫ s in (0:Q)..x,exp s*∫ y in (0:Q)..1,sV d y s):=λ x=>by
  dsimp only[Wb];rw[mul_add];congr 1;rw[<-iCm (exp (-x))];refine iCg λ s _=>?_
  rw[<-mAs,<-eAd];congr 2;ring
 have l:-exp (-t)*((∫ y in (0:Q)..1,d.W0 y)+∫ s in (0:Q)..t,exp s*∫ y in (0:Q)..1,sV d y s)+exp (-t)*(exp t*∫ y in (0:Q)..1,sV d y t)=-Wb d t+∫ x in (0:Q)..1,sV d x t:=by rw[neg_mul,<-e t,<-mAs,<-eAd,neg_add_cancel,Real.exp_zero,oM]
 exact (k.congr_deriv l).congr_of_eventuallyEq (Eventually.of_forall e)
lemma j53 {M:Q} (d:IDat M):Continuous (Wb d):=by
 have e:Continuous (λ s=>∫ x in (0:Q)..1,sV d x s):=by
  have k:(λ s=>∫ x in (0:Q)..1,sV d x s)=λ s=>aR (oRC (sV1 d s)):=by
   funext s;change _ = aR (oR (eQ (sV1 d s)) (z0 _));rw[km];rfl
  rw[k];exact aR.continuous.comp (oRC.continuous.comp (j4 d))
 have j:Continuous (λ s=>exp s*∫ x in (0:Q)..1,sV d x s):=coExp.mul e
 have h:Continuous (λ x=>∫ s in (0:Q)..x,exp s*∫ y in (0:Q)..1,sV d y s):=intervalIntegral.continuous_primitive (λ a b=>j.intervalIntegrable a b) 0
 have i:Wb d=λ x=>exp (-x)*((∫ y in (0:Q)..1,d.W0 y)+∫ s in (0:Q)..x,exp s*∫ y in (0:Q)..1,sV d y s):=by
  funext x;dsimp only[Wb];rw[mul_add];congr 1;rw[<-iCm (exp (-x))];refine iCg λ s _=>?_
  rw[<-mAs,<-eAd];congr 2;ring
 rw[i];exact (coExp.comp continuous_neg).mul (cCn.add h)
lemma v1 {M:Q} (d:IDat M) {t:Q} (z:t∈Ioo (0:Q) (df M)):P (oRC (sU1 d t))=S (heat S t d.lU)+∫ s in (0:Q)..t,heat S (t-s) (sr1 d s):=by
 have e:=dp d.hM;have h1:(1:Q)∈Ioo (1/2:Q) 2:=⟨by norm_num,by norm_num⟩
 have o:max (1:Q) (1/4)=1:=mxL (by norm_num)
 have i:=iicC z;have a1:=cAg (λ x:St (df M)=>x.1 ⟨t,i⟩) (j7 d h1).symm
 dsimp only[sU1];rw[zc e i,a1];dsimp only[Phi,cCv,cCLM,ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.coe_mk];rw[o,oSm,mAd,mAd,mAd,mAd]
 have l:P (oRC ⟨λ _=>∫ q in (0:Q)..1,d.U0 q,cCn⟩)=0:=by
  rw[jd coC,y6 coC]
  have:oR (λ _=>(∫ q in (0:Q)..1,d.U0 q)-∫ _ in (0:Q)..1,∫ q in (0:Q)..1,d.U0 q) (coC.sub coC)=oR (λ _=>(0:Q)) coC:=by
   exact (zv _ _).mpr λ _ _=>by simp
  rw[this];apply lpEx
  filter_upwards [z8 coC,Lp.coeFn_zero Z 2 μq] with q a4 a3
  rw[a4,a3];simp
 have m:P (oRC (rCLM (hCv e d.lU 1 ⟨t,i⟩)))=S (heat S t d.lU):=by
  have j:IRH d.lU:=yp d.nU;rw[yw (jx e j 1 ⟨t,i⟩)]
  have a0:hCv e d.lU 1 ⟨t,i⟩=heat S t d.lU:=by
   change (if t=0 then P d.lU else heat S (max (1:Q) (1/4)*t) d.lU)=_;rw[if_neg z.1.ne',o,oM]
  rw[a0]
  have w:Pc (S (heat S t d.lU))=0:=by
   have:Pc*S=0:=by
    rw[S,<-mAs]
    have:Pc*star B=0:=by
     rw[B,star_mul,yh.star_eq,<-mAs];have:Pc*P=0:=by change Pc*(1-Pc)=0;rw[mul_sub,mO,y69,sS]
     rw[this,zM]
    rw[this,zM]
   exact cAg (λ T:H →L[Z] H=>T (heat S t d.lU)) this
  change (1-Pc) _ = _;simp[w]
 have r:P (oRC (vSc e (by norm_num:(0:Q)<=3/2) z3 (λ _ hτ=>z6 hτ) (rMp e d 1 (sol d 1)) 1 ⟨t,i⟩))=∫ s in (0:Q)..t,heat S (t-s) (sr1 d s):=by
  have v:=vInt e (by positivity:0<=(3/2:Q)*(1+1/√(max (1:Q) (1/4)))) (K:=λ τ=>oRG (max (1:Q) (1/4)*τ)) (z3.comp (cCn.mul cId).continuousOn λ τ (hτ:0< τ)=>mPs (by norm_num) hτ) (λ τ hτ=>by
    have h':=z6 (mPs (show (0:Q)< max 1 (1/4) by norm_num) hτ)
    rw[o,oM] at h' ⊢;rw[Real.sqrt_one,div_one]
    linarith [dL0 zL1 (sNn τ)])
   (rMp e d 1 (sol d 1)) i
  change ((P.restrictScalars Q).comp oRC) (∫ s in (0:Q)..t,_)=_;rw[<-((P.restrictScalars Q).comp oRC).intervalIntegral_comp_comm v];refine iCa ?_;rw[<-aeR mSu,uOcl z.1.le,<-mRc iAo]
  filter_upwards [aRm mIo] with s hs
  have h:s∈Icc (0:Q) (df M):=⟨hs.1.le,hs.2.le.trans z.2.le⟩;rw[dPs h,o,oM];have k:IRH (rMp e d 1 (sol d 1) ⟨s,h⟩):=vg e d 1 (z72 d h1) ⟨s,h⟩;change P (oRC (rCLM (gen S (t-s) (rMp e d 1 (sol d 1) ⟨s,h⟩))))=_;rw[yw (je (sbP.mpr hs.2) k)]
  have a2:S (gen S (t-s) (rMp e d 1 (sol d 1) ⟨s,h⟩))=heat S (t-s) (rMp e d 1 (sol d 1) ⟨s,h⟩) :=
   cAg (λ T:H →L[Z] H=>T _) (ya S zn (sbP.mpr hs.2)).symm
  rw[a2]
  have w:Pc (heat S (t-s) (rMp e d 1 (sol d 1) ⟨s,h⟩))=0 :=
   cAg (λ T:H →L[Z] H=>T _) (z25 (sbP.mpr hs.2))
  have u:rMp e d 1 (sol d 1) ⟨s,h⟩=sr1 d s:=by dsimp only[sr1];rw[zc e h]
  change heat S (t-s) (rMp e d 1 (sol d 1) ⟨s,h⟩)-Pc (heat S (t-s) (rMp e d 1 (sol d 1) ⟨s,h⟩))=heat S (t-s) (sr1 d s);rw[w,sZ,u]
 rw[l,zA,m,r]
lemma y83 {M:Q} (d:IDat M) {t:Q} (h:t∈Ioo (0:Q) (df M)):S (oRC (sUd d t))=-P (oRC (sU1 d t))+S (sr1 d t):=by
 have l:=dp d.hM
 have k:HasDerivAt (λ x=>S (P (oRC (sU1 d x)))) (S (oRC (sUd d t))) t:=by
  have o:∀ x,S (P (oRC (sU1 d x)))=S (oRC (sU1 d x)):=λ x=>by
   have:S*P=S:=by rw[S,B,mAs,mAs,y19]
   exact cAg (λ T:H →L[Z] H=>T (oRC (sU1 d x))) this
  have v:=(S.restrictScalars Q).hasFDerivAt.comp_hasDerivAt t (jq d h);exact v.congr_of_eventuallyEq (Eventually.of_forall o)
 have j:HasDerivAt (λ x=>S (S (heat S x d.lU))+∫ s in (0:Q)..x,S (heat S (x-s) (sr1 d s))) (-S (heat S t d.lU)+(S (sr1 d t)-∫ s in (0:Q)..t,heat S (t-s) (sr1 d s))) t:=by
  have v:HasDerivAt (λ x=>S (S (heat S x d.lU))) (-S (heat S t d.lU)) t:=by
   have z:HasDerivAt (λ x=>heat S x d.lU) (-gen S t d.lU) t:=hDr (zs h.1) d.lU
   have w:=((S*S).restrictScalars Q).hasFDerivAt.comp_hasDerivAt t z
   have q:((S*S).restrictScalars Q) (-gen S t d.lU)=-S (heat S t d.lU):=by
    change S (S (-gen S t d.lU))=-S (heat S t d.lU);rw[mNg,mNg];congr 2;exact cAg (λ T:H →L[Z] H=>T d.lU) (ya S zn h.1).symm
   exact w.congr_deriv q
  have h2:=q7 l (w8 d).continuousOn h;exact v.add h2
 have m:(λ x=>S (P (oRC (sU1 d x)))) =ᶠ[𝓝 t] λ x=>S (S (heat S x d.lU))+∫ s in (0:Q)..x,S (heat S (x-s) (sr1 d s)):=by
  filter_upwards [ioO.mem_nhds h] with x u
  rw[v1 d u,mAd];congr 1
  have i:IntervalIntegrable (λ s=>heat S (x-s) (sr1 d s)) volume 0 x:=by
   obtain ⟨Mr,r⟩:=iCp.exists_bound_of_continuousOn (w8 d).continuousOn;rw[iiIoc u.1.le,IntegrableOn,<-mRc iAo];refine yx (C:=Mr) ?_ ?_
   · refine ContinuousOn.aestronglyMeasurable (λ s hs=>?_) mIo
     exact (((zs (sbP.mpr hs.2)).continuousAt).comp (cAc.sub cAt)).clm_apply (w8 d).continuousAt |>.continuousWithinAt
   · filter_upwards [aRm mIo] with s hs
     exact ((heat S (x-s)).le_opNorm _).trans ((mLm (j2 S (sbP.mpr hs.2).le) (r s ⟨hs.1.le,hs.2.le.trans u.2.le⟩) (nNn _) zL1).trans (by simp))
  exact (S.intervalIntegral_comp_comm i).symm
 have e:=(k.congr_of_eventuallyEq m.symm).unique j;rw[e,v1 d h];abel
lemma z71 {M:Q} (d:IDat M) {x:Q} (m:x∈Ioo (0:Q) (df M)):sp1 d x=exp (-x)•heat S x (d.lW-oRC d.vC)+P (oRC (sV1 d x))-exp (-x)•∫ s in (0:Q)..x,heat S (x-s) (exp s•oRC (sU1 d s)):=by
 have e:=dp d.hM;have j:max (1:Q) (1/4)=1:=mxL (by norm_num)
 have h:=iicC m;dsimp only[sp1,qe,sV1];rw[zc e h];dsimp only[pMp,eMd,ContinuousMap.sub_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.coe_mk];rw[j,oM,oSm]
 have q:hCv e d.lW 1 ⟨x,h⟩=heat S x d.lW:=by
  change (if x=0 then P d.lW else heat S (max (1:Q) (1/4)*x) d.lW)=_;rw[if_neg m.1.ne',j,oM]
 have o:hCv e (oRC d.vC) 1 ⟨x,h⟩=heat S x (oRC d.vC):=by
  change (if x=0 then P (oRC d.vC) else heat S (max (1:Q) (1/4)*x) (oRC d.vC))=_;rw[if_neg m.1.ne',j,oM]
 have r:cCLM ((P.restrictScalars Q).comp oRC) (Vmap e d 1 (sol d 1).1) ⟨x,h⟩=P (oRC (Vmap e d 1 (sol d 1).1 ⟨x,h⟩)):=rfl
 have k:vSc e zL1 z2 (λ _ hτ=>z4 hτ) (cCLM oRC (sol d 1).1) 1 ⟨x,h⟩=exp (-x)•∫ s in (0:Q)..x,heat S (x-s) (exp s•oRC (sU1 d s)):=by
  change (∫ s in (0:Q)..x,if hs:s∈Icc (0:Q) (df M) then
    oEH (max (1:Q) (1/4)*(x-s)) (oRC ((sol d 1).1 ⟨s,hs⟩)) else 0)=_
  rw[<-iSm2];refine iCg λ s hs=>?_
  rw[uOl m.1.le] at hs;have i:s∈Icc (0:Q) (df M):=⟨hs.1,hs.2.trans m.2.le⟩;rw[dPs i,j,oM];change exp (-(x-s))•heat S (x-s) (oRC ((sol d 1).1 ⟨s,i⟩))=exp (-x)•heat S (x-s) (exp s•oRC (sU1 d s));have l:(sol d 1).1 ⟨s,i⟩=sU1 d s:=by dsimp only[sU1];rw[zc e i]
  rw[l,show heat S (x-s) (exp s•oRC (sU1 d s))=exp s•heat S (x-s) (oRC (sU1 d s)) from
   ((heat S (x-s)).restrictScalars Q).map_smul _ _,sSm,<-eAd]
  congr 2;ring
 rw[q,o,r,k,mSb,sSb];abel
lemma z61 {M:Q} (d:IDat M) {t:Q} (u:t∈Ioo (0:Q) (df M)):S (spd d t)=P (oRC (sV1 d t))-S (sp1 d t)-sp1 d t:=by
 have a3:=dp d.hM;have z:HasDerivAt (λ x=>exp x•S (sp1 d x)) (exp t•S (sp1 d t)+exp t•S (spd d t)) t:=((Real.hasDerivAt_exp t).smul ((S.restrictScalars Q).hasFDerivAt.comp_hasDerivAt t (kp d u))).congr_deriv (add_comm _ _)
 let fU (s:Q):H:=exp s•oRC (sU1 d s);have e:Continuous fU:=coExp.smul (oRC.continuous.comp (zw d))
 have k:∀ x∈Ioo (0:Q) (df M),exp x•S (sp1 d x)=S (heat S x (d.lW-oRC d.vC))+exp x•S (oRC (sV1 d x))-∫ s in (0:Q)..x,S (heat S (x-s) (fU s)):=by
  intro x hx;have a1:∀ (c:Q) (v:H),S (c•v)=c•S v:=λ c v=>(S.restrictScalars Q).map_smul c v
  rw[z71 d hx,mSb,mAd,a1,a1,sSb,sAd,sSm,sSm,<-eAd,add_neg_cancel,Real.exp_zero,oSm,oSm]
  have a7:S (P (oRC (sV1 d x)))=S (oRC (sV1 d x)):=by
   have:S*P=S:=by rw[S,B,mAs,mAs,y19]
   exact cAg (λ T:H →L[Z] H=>T _) this
  have w:IntervalIntegrable (λ s=>heat S (x-s) (fU s)) volume 0 x:=by
   obtain ⟨a0,r⟩:=iCp.exists_bound_of_continuousOn e.continuousOn;rw[iiIoc hx.1.le,IntegrableOn,<-mRc iAo];refine yx (C:=a0) ?_ ?_
   · refine ContinuousOn.aestronglyMeasurable (λ s hs=>?_) mIo
     exact (((zs (sbP.mpr hs.2)).continuousAt).comp (cAc.sub cAt)).clm_apply e.continuousAt |>.continuousWithinAt
   · filter_upwards [aRm mIo] with s hs
     exact ((heat S (x-s)).le_opNorm _).trans ((mLm (j2 S (sbP.mpr hs.2).le) (r s ⟨hs.1.le,hs.2.le.trans hx.2.le⟩) (nNn _) zL1).trans (by simp))
  rw[a7,S.intervalIntegral_comp_comm w]
 have m:HasDerivAt (λ x=>S (heat S x (d.lW-oRC d.vC))+exp x•S (oRC (sV1 d x))-∫ s in (0:Q)..x,S (heat S (x-s) (fU s))) (-heat S t (d.lW-oRC d.vC)+exp t•S (oRC (sU1 d t))-(S (fU t)-∫ s in (0:Q)..t,heat S (t-s) (fU s))) t:=by
  have h1:HasDerivAt (λ x=>S (heat S x (d.lW-oRC d.vC))) (-heat S t (d.lW-oRC d.vC)) t:=by
   have ha:HasDerivAt (λ x=>heat S x (d.lW-oRC d.vC)) (-gen S t (d.lW-oRC d.vC)) t:=hDr (zs u.1) (d.lW-oRC d.vC)
   have hb:=(S.restrictScalars Q).hasFDerivAt.comp_hasDerivAt t ha
   have a6:(S.restrictScalars Q) (-gen S t (d.lW-oRC d.vC))=-heat S t (d.lW-oRC d.vC):=by
    change S (-gen S t (d.lW-oRC d.vC))=-heat S t (d.lW-oRC d.vC);rw[mNg];congr 1;exact cAg (λ T:H →L[Z] H=>T _) (ya S zn u.1).symm
   exact hb.congr_deriv a6
  have h2:HasDerivAt (λ x=>exp x•S (oRC (sV1 d x))) (exp t•S (oRC (sU1 d t))) t:=by
   have h:=(Real.hasDerivAt_exp t).smul ((S.restrictScalars Q).hasFDerivAt.comp_hasDerivAt t (kv d u))
   have a5:exp t•S (oRC (sV1 d t))+exp t•(S.restrictScalars Q) (oRC (-sV1 d t+sU1 d t))=exp t•S (oRC (sU1 d t)):=by
    change exp t•S (oRC (sV1 d t))+exp t•S (oRC (-sV1 d t+sU1 d t))=_;rw[mAd,mNg,mAd,mNg,sAd,smul_neg];abel
   exact h.congr_deriv (by rw[add_comm];exact a5)
  have h3:=q7 a3 e.continuousOn u;exact (h1.add h2).sub h3
 have q:=(z.congr_of_eventuallyEq (by filter_upwards [ioO.mem_nhds u] with x hx;exact (k x hx).symm)).unique m
 have j:exp t•S (oRC (sU1 d t))-S (fU t)=0:=by
  dsimp only[fU]
  rw[show S (exp t•oRC (sU1 d t))=exp t•S (oRC (sU1 d t)) from
   (S.restrictScalars Q).map_smul _ _,sS]
 have i:=cAg (λ v:H=>exp (-t)•v) q
 have o:exp (-t)•(exp t•S (sp1 d t)+exp t•S (spd d t))=S (sp1 d t)+S (spd d t):=by rw[sAd,sSm,sSm,<-eAd,neg_add_cancel,Real.exp_zero,oSm,oSm]
 have l:exp (-t)•(-heat S t (d.lW-oRC d.vC)+exp t•S (oRC (sU1 d t))-(S (fU t)-∫ s in (0:Q)..t,heat S (t-s) (fU s)))=P (oRC (sV1 d t))-sp1 d t:=by
  have a4:-heat S t (d.lW-oRC d.vC)+exp t•S (oRC (sU1 d t))-(S (fU t)-∫ s in (0:Q)..t,heat S (t-s) (fU s))=-heat S t (d.lW-oRC d.vC)+(exp t•S (oRC (sU1 d t))-S (fU t))+∫ s in (0:Q)..t,heat S (t-s) (fU s):=by abel
  rw[a4,j,aZ,sAd,smul_neg,z71 d u];abel
 rw[o,l] at i;have h1:=eq_sub_of_add_eq' i;rw[h1];abel
lemma z47 {M:Q} (d:IDat M):(∀ t∈Ico (0:Q) (df M),ContDiffOn Q 1 (sW d · t) Q1)/\(∀ t∈Ico (0:Q) (df M),∀ q∈Q1,d1 (sW d · t) q=-pS (eQ (spC d t)) q)/\ContinuousOn (λ p:Q × Q=>d1 (sW d · p.2) p.1) (Q1×ˢIco (0:Q) (df M))/\(∀ t∈Ico (0:Q) (df M),d1 (sW d · t) 1=0):=by
 have j:∀ t∈Ico (0:Q) (df M),ContDiffOn Q 1 (sW d · t) Q1:=λ t _=>by
  have k:(sW d · t)=λ q=>Wb d t+rRe (oR (eQ (spC d t)) (z0 _)) q:=by funext q;dsimp only[sW];rw[<-y2 d t];rfl
  rw[k];exact cdC.add (jw (z0 _))
 have e:∀ t∈Ico (0:Q) (df M),∀ q∈Q1,d1 (sW d · t) q=-pS (eQ (spC d t)) q:=λ t _ q hq=>by
  have k:(sW d · t)=λ x=>Wb d t+rRe (oR (eQ (spC d t)) (z0 _)) x:=by funext x;dsimp only[sW];rw[<-y2 d t];rfl
  rw[k];dsimp only[d1];rw[dvCa (s:=Q1) (x:=q) (Wb d t)];exact zp (z0 _) hq
 have h:ContinuousOn (λ p:Q × Q=>d1 (sW d · p.2) p.1) (Q1×ˢIco (0:Q) (df M)):=(zh (jn d).continuousOn).neg.congr λ ⟨q,t⟩ ⟨hq,ht⟩=>e t ht q hq
 have i:∀ t∈Ico (0:Q) (df M),d1 (sW d · t) 1=0:=λ t ht=>by
  rw[e t ht 1 ⟨by norm_num,lRf⟩]
  have l:=vk (z0 (spC d t));rw[zp (z0 (spC d t)) ⟨by norm_num,lRf⟩] at l
  exact l
 exact ⟨j,e,h,i⟩
lemma k26 {M:Q} (d:IDat M) {t:Q} (u:t∈Ioo (0:Q) (df M)):P (oRC (sV1 d t))=exp (-t)•P (oRC d.vC)+S (oRC (exp (-t)•d.uC-sU1 d t+sV1 d t-exp (-t)•d.vC))+∫ s in (0:Q)..t,exp (-(t-s))•S (sr1 d s):=by
 have e:=dp d.hM;let Φ (x:Q):H:=exp x•(P (oRC (sV1 d x))+S (oRC (sU1 d x)));let Ψ (x:Q):H:=exp x•S (oRC (sU1 d x)+sr1 d x);have l:ContinuousOn Φ (Icc 0 t):=(coExp.smul ((P.continuous.comp (oRC.continuous.comp (j4 d))).add (S.continuous.comp (oRC.continuous.comp (zw d))))).continuousOn;have k:ContinuousOn Ψ (Icc 0 t):=(coExp.smul (S.continuous.comp ((oRC.continuous.comp (zw d)).add (w8 d)))).continuousOn
 have w:∀ s∈Ioo 0 t,HasDerivAt Φ (Ψ s) s:=by
  intro s hs;have h:s∈Ioo 0 (df M):=⟨hs.1,hs.2.trans u.2⟩;have a9:=(P.restrictScalars Q).hasFDerivAt.comp_hasDerivAt s (kv d h);have a8:=(S.restrictScalars Q).hasFDerivAt.comp_hasDerivAt s (jq d h);have hd:=(Real.hasDerivAt_exp s).smul (a9.add a8);refine hd.congr_deriv ?_;change exp s•(P (oRC (-sV1 d s+sU1 d s))+S (oRC (sUd d s)))+exp s•(P (oRC (sV1 d s))+S (oRC (sU1 d s)))=Ψ s;dsimp only[Ψ];rw[y83 d h,mAd,mNg,mAd,mNg,mAd];rw[<-sAd];congr 1;abel
 have a1:=ftcI u.1.le l w (k.intervalIntegrable_of_Icc u.1.le)
 have hU0:sU1 d 0=d.uC:=by
  have h1:(1:Q)∈Ioo (1/2:Q) 2:=⟨by norm_num,by norm_num⟩
  have a7:=cAg (λ x:St (df M)=>x.1 ⟨0,lRf,e.le⟩) (j7 d h1).symm
  dsimp only[sU1];rw[zc e ⟨lRf,e.le⟩,a7];apply cmEx;intro ⟨q,hq⟩;have h0:vSc e (by norm_num:(0:Q)<=3/2) z3 (λ _ hτ=>z6 hτ) (rMp e d 1 (sol d 1)) 1 ⟨0,lRf,e.le⟩=0:=by change (∫ _ in (0:Q)..(0:Q),_)=(0:CQ);exact iSm
  dsimp only[Phi,cCv,cCLM,ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.coe_mk];rw[h0,ContinuousMap.zero_apply,smul_zero,aZ];have a6:hCv e d.lU 1 ⟨0,lRf,e.le⟩=P d.lU:=if_pos rfl;rw[a6,ja,z91];change (∫ x in (0:Q)..1,d.U0 x)+rRe (oR (λ x=>-L1 d.U0 x) d.nU) q=d.U0 q
  rw[j6 d.hU0 d.bU d.nU hq];ring
 have hV0:sV1 d 0=d.vC:=by
  apply cmEx;intro ⟨q,hq⟩;have:=ka d hq ⟨lRf,e.le⟩;simp only[neg_zero,Real.exp_zero,iSm,aZ,oM] at this;change (sV1 d 0) ⟨q,hq⟩=d.V0 q;simpa [sV,eQ,hq] using this
 have z:Φ 0=P (oRC d.vC)+S (oRC d.uC):=by dsimp only[Φ];rw[Real.exp_zero,oSm,hV0,hU0]
 have j:(∫ s in (0:Q)..t,Ψ s)=(∫ s in (0:Q)..t,exp s•S (oRC (sU1 d s)))+(∫ s in (0:Q)..t,exp s•S (sr1 d s)):=by
  have b1:Continuous (λ s=>exp s•S (oRC (sU1 d s))):=coExp.smul (S.continuous.comp (oRC.continuous.comp (zw d)))
  have b0:Continuous (λ s=>exp s•S (sr1 d s)):=coExp.smul (S.continuous.comp (w8 d))
  rw[<-iAd (b1.intervalIntegrable 0 t) (b0.intervalIntegrable 0 t)];refine iCg λ s _=>by dsimp only[Ψ];rw[mAd,sAd]
 have m:exp (-t)•∫ s in (0:Q)..t,exp s•S (oRC (sU1 d s))=S (oRC (sV1 d t-exp (-t)•d.vC)):=by
  have a5:max (1:Q) (1/4)=1:=mxL (by norm_num)
  have h1:oRC (sV1 d t-exp (-t)•d.vC)=exp (-t)•∫ s in (0:Q)..t,exp s•oRC (sU1 d s):=by
   rw[mSb,mSm]
   have a2:oRC (sV1 d t)=exp (-t)•(oRC d.vC+∫ s in (0:Q)..t,exp s•oRC (sU1 d s)):=by
    dsimp only[sV1];rw[zc e (iicC u)]
    change oRC (exp (-(max (1:Q) (1/4)*t))•d.vC+max (1:Q) (1/4)•∫ s in (0:Q)..t,if hs:s∈Icc (0:Q) (df M) then
       exp (-(max (1:Q) (1/4)*(t-s)))•(sol d 1).1 ⟨s,hs⟩ else 0)=_
    simp_rw[a5,oM,oSm];rw[mAd,mSm,sAd];congr 1
    have hi:IntervalIntegrable (λ s=>if hs:s∈Icc (0:Q) (df M) then
      exp (-(t-s))•(sol d 1).1 ⟨s,hs⟩ else 0) volume 0 t:=by
     refine ((coExp.comp ((cCn (y:=t)).sub cId).neg).smul (zw d)).continuousOn.intervalIntegrable.congr_ae ?_;rw[uOcl u.1.le]
     filter_upwards [aRm mIc] with s hs
     have h:s∈Icc (0:Q) (df M):=⟨hs.1.le,hs.2.trans u.2.le⟩
     show exp (-(t-s))•sU1 d s=_
     rw[dPs h];dsimp only[sU1];rw[zc e h]
    rw[<-oRC.intervalIntegral_comp_comm hi,<-iSm2];refine iCg λ s hs=>?_
    rw[uOl u.1.le] at hs;have h:s∈Icc (0:Q) (df M):=⟨hs.1,hs.2.trans u.2.le⟩;rw[dPs h,mSm,sSm,<-eAd];have a3:(sol d 1).1 ⟨s,h⟩=sU1 d s:=by dsimp only[sU1];rw[zc e h]
    rw[a3];congr 2;ring
   rw[a2,sAd];abel
  rw[h1,show S (exp (-t)•∫ s in (0:Q)..t,exp s•oRC (sU1 d s))=exp (-t)•S (∫ s in (0:Q)..t,exp s•oRC (sU1 d s)) from
   (S.restrictScalars Q).map_smul (exp (-t)) _]
  congr 1;have hc:Continuous (λ s=>exp s•oRC (sU1 d s)):=coExp.smul (oRC.continuous.comp (zw d))
  change ∫ s in (0:Q)..t,exp s•S (oRC (sU1 d s))=(S.restrictScalars Q) (∫ s in (0:Q)..t,exp s•oRC (sU1 d s));rw[<-(S.restrictScalars Q).intervalIntegral_comp_comm (hc.intervalIntegrable 0 t)];refine iCg λ s _=>(S.restrictScalars Q).map_smul (exp s) (oRC (sU1 d s)) |>.symm
 have i:=cAg (λ v:H=>exp (-t)•v) a1
 rw[z,j,sSb,sAd,sAd,sSm,<-eAd,neg_add_cancel,Real.exp_zero,oSm,m] at i
 have r:exp (-t)•∫ s in (0:Q)..t,exp s•S (sr1 d s)=∫ s in (0:Q)..t,exp (-(t-s))•S (sr1 d s):=by
  rw[<-iSm2];refine iCg λ s _=>by rw[sSm,<-eAd];congr 2;ring
 rw[r] at i
 have o:exp (-t)•S (oRC d.uC)-S (oRC (sU1 d t))+S (oRC (sV1 d t-exp (-t)•d.vC))=S (oRC (exp (-t)•d.uC-sU1 d t+sV1 d t-exp (-t)•d.vC)):=by
  have h1:exp (-t)•S (oRC d.uC)=S (oRC (exp (-t)•d.uC)):=by rw[mSm];exact ((S.restrictScalars Q).map_smul (exp (-t)) (oRC d.uC)).symm
  rw[h1,<-mSb,<-mAd,<-mSb,<-mAd];congr 2;abel
 have a0:P (oRC (sV1 d t))=exp (-t)•P (oRC d.vC)+(exp (-t)•S (oRC d.uC)-S (oRC (sU1 d t))+S (oRC (sV1 d t-exp (-t)•d.vC)))+∫ s in (0:Q)..t,exp (-(t-s))•S (sr1 d s):=by
  have:=eq_add_of_sub_eq i.symm
  calc P (oRC (sV1 d t))
       =(P (oRC (sV1 d t))+S (oRC (sU1 d t)))-S (oRC (sU1 d t)):=by abel
       _ = ((S (oRC (sV1 d t-exp (-t)•d.vC))+∫ s in (0:Q)..t,exp (-(t-s))•S (sr1 d s))+(exp (-t)•P (oRC d.vC)+exp (-t)•S (oRC d.uC)))-S (oRC (sU1 d t)):=by rw[this]
       _ = _:=by abel
 rwa [o] at a0
def yc {M:Q} (d:IDat M) (q s:Q):Q:=sU d q s*(-pS (eQ (spC d s)) q)
def z43 {M:Q} (d:IDat M) (q s:Q):Q:=-(∫ x in q..1,yc d x s)
def z59 {M:Q} (d:IDat M) (q s:Q):Q:=z43 d q s-∫ y in (0:Q)..1,z43 d y s
def z13 {M:Q} (d:IDat M) (q t:Q):Q:=∫ s in (0:Q)..t,exp (-(t-s))*z59 d q s
lemma z22 {M:Q} (d:IDat M):ContinuousOn (uncurry (yc d)) (Q1×ˢIcc 0 (df M)):=(ze (zw d).continuousOn).mul (zh (jn d).continuousOn).neg
lemma j49 {M:Q} (d:IDat M):ContinuousOn (uncurry (z59 d)) (Q1×ˢIcc 0 (df M)):=by
 have h:=z22 d
 have e:ContinuousOn (uncurry (z43 d)) (Q1×ˢIcc 0 (df M)):=by
  have m:=(iCp.prod iCp).uniformContinuousOn_of_continuous h;rw[mCo];intro ⟨q₀,s₀⟩ ⟨hq₀,hs₀⟩ ε hε;obtain ⟨l,a4⟩:=(iCp.prod iCp).exists_bound_of_continuousOn h;obtain ⟨r,hr,o⟩:=mUc.mp m (ε/2) (by positivity)
  refine ⟨min r (ε/(2*(max l 0+1))),lMn hr (by positivity),λ ⟨q,s⟩ ⟨hq,hs⟩ hd=>?_⟩
  have t:dist s s₀< r:=(lMr (dist q q₀) (dist s s₀)).trans_lt (hd.trans_le (mnL _ _));have a3:|q-q₀| < ε/(2*(max l 0+1)):=by simpa [rDe] using (lMl (dist q q₀) (dist s s₀)).trans_lt (hd.trans_le (mnR _ _))
  have j:ContinuousOn (yc d · s) Q1:=h.comp (cId.prodMk cCn).continuousOn λ _ hx=>⟨hx,hs⟩
  have u:ContinuousOn (yc d · s₀) Q1:=h.comp (cId.prodMk cCn).continuousOn λ _ hx=>⟨hx,hs₀⟩
  have a0:z43 d q s-z43 d q₀ s₀=(∫ x in q..q₀,(-yc d x s))+∫ x in q₀..1,(yc d x s₀-yc d x s):=by
   dsimp only[z43];have w:=iAa ((j.mono (uSi hq hq₀)).intervalIntegrable (μ:=volume)) ((j.mono (by rw[uOl hq₀.2];exact iIcc hq₀.1 lRf)).intervalIntegrable (μ:=volume))
   rw[<-w,iNg,iSb
    ((u.mono (by rw[uOl hq₀.2];exact iIcc hq₀.1 lRf)).intervalIntegrable (μ:=volume))
    ((j.mono (by rw[uOl hq₀.2];exact iIcc hq₀.1 lRf)).intervalIntegrable (μ:=volume))]
   ring
  have h1:|∫ x in q..q₀,(-yc d x s)| < ε/2:=by
   have v:=nIc (a:=q) (b:=q₀) (f:=λ x=>-yc d x s) (C:=max l 0+1) (λ x hx=>by
    have k:x∈Q1:=uSi hq hq₀ (uIoc_subset_uIcc hx);have z:|yc d x s|<=l:=by simpa [rNa] using a4 (x,s) ⟨k,hs⟩
    rw[rNa,abs_neg];linarith [lMl l 0])
   rw[rNa,abs_sub_comm] at v;have hpos:0< max l 0+1:=by positivity
   have a7:=mLpL a3 hpos;have a6:(max l 0+1)*(ε/(2*(max l 0+1)))=ε/2:=by field_simp[hpos.ne']
   linarith
  have h2:|∫ x in q₀..1,(yc d x s₀-yc d x s)|<=ε/2:=by
   have v:=nIc (a:=q₀) (b:=1) (f:=λ x=>yc d x s₀-yc d x s) (C:=ε/2) (λ x hx=>by
    rw[uOcl hq₀.2] at hx;have k:x∈Q1:=⟨hq₀.1.trans hx.1.le,hx.2⟩;have a2:dist (x,s) (x,s₀)< r:=by rw[pDe,dist_self,mxR dist_nonneg];exact t
    have z:|yc d x s-yc d x s₀| < ε/2:=by simpa [rDe] using o (x,s) ⟨k,hs⟩ (x,s₀) ⟨k,hs₀⟩ a2
    rw[rNa,abs_sub_comm];exact z.le)
   rw[rNa,aOn (sbN.mpr hq₀.2)] at v;exact v.trans (mul_le_of_le_one_right (by positivity) (by linarith [hq₀.1]))
  change dist (z43 d q s) (z43 d q₀ s₀)< ε;rw[rDe,a0];exact (aAl _ _).trans_lt (by linarith)
 have i:ContinuousOn (λ s=>∫ y in (0:Q)..1,z43 d y s) (Icc 0 (df M)):=by
  have m:=(iCp.prod iCp).uniformContinuousOn_of_continuous e;rw[mCo];intro s₀ hs₀ ε hε;obtain ⟨r,hr,o⟩:=mUc.mp m (ε/2) (by positivity)
  refine ⟨r,hr,λ s hs t=>?_⟩
  have j:ContinuousOn (z43 d · s) Q1:=e.comp (cId.prodMk cCn).continuousOn λ _ hx=>⟨hx,hs⟩
  have u:ContinuousOn (z43 d · s₀) Q1:=e.comp (cId.prodMk cCn).continuousOn λ _ hx=>⟨hx,hs₀⟩
  rw[rDe,<-iSb (j.intervalIntegrable_of_Icc z1)
   (u.intervalIntegrable_of_Icc z1)]
  have v:=nIc (a:=(0:Q)) (b:=1) (f:=λ y=>z43 d y s-z43 d y s₀) (C:=ε/2) (λ y hy=>by
   rw[uOcl z1] at hy;have a1:dist (y,s) (y,s₀)< r:=by rw[pDe,dist_self,mxR dist_nonneg];exact t
   have z:|z43 d y s-z43 d y s₀| < ε/2:=by simpa [rDe] using o (y,s) ⟨iCoc hy,hs⟩ (y,s₀) ⟨iCoc hy,hs₀⟩ a1
   rw[rNa];exact z.le)
  rw[rNa] at v;linarith
 exact e.sub (i.comp coS1 λ _ hp=>hp.2)
lemma j71 {M:Q} (d:IDat M) {t:Q} (j:t∈Ioo (0:Q) (df M)):ContinuousOn (λ y=>∫ s in (0:Q)..t,exp (-(t-s))*yc d y s) Q1:=by
 have e:=z22 d;have v:0< t:=j.1;have k:=(iCp.prod iCp).uniformContinuousOn_of_continuous (e.mono (pmR (iIcc lRf j.2.le)));rw[mCo];intro h i ε u;obtain ⟨r,z,m⟩:=mUc.mp k (ε/(t+1)) (by positivity)
 refine ⟨r,z,λ x hx hdx=>?_⟩
 have c1:ContinuousOn (λ s=>exp (-(t-s))*yc d x s) (Icc 0 t):=((coExp.comp ((cCn (y:=t)).sub cId).neg).continuousOn.mul (e.comp ((cCn (y:=x)).prodMk cId).continuousOn λ s hs=>⟨hx,⟨hs.1,hs.2.trans j.2.le⟩⟩)).congr λ _ _=>rfl
 have c0:ContinuousOn (λ s=>exp (-(t-s))*yc d h s) (Icc 0 t):=((coExp.comp ((cCn (y:=t)).sub cId).neg).continuousOn.mul (e.comp ((cCn (y:=h)).prodMk cId).continuousOn λ s hs=>⟨i,⟨hs.1,hs.2.trans j.2.le⟩⟩)).congr λ _ _=>rfl
 rw[rDe,<-iSb (c1.intervalIntegrable_of_Icc j.1.le)
  (c0.intervalIntegrable_of_Icc j.1.le)]
 have hi:=nIc (a:=(0:Q)) (b:=t) (f:=λ s=>exp (-(t-s))*yc d x s-exp (-(t-s))*yc d h s) (C:=ε/(t+1)) (λ s hs=>by
  rw[uOcl j.1.le] at hs;have o:exp (-(t-s))<=1:=eLo.mpr (by linarith [hs.2])
  have q:dist (x,s) (h,s)< r:=by rw[pDe,dist_self,mxL dist_nonneg];exact hdx
  have hb:|yc d x s-yc d h s| < ε/(t+1):=by simpa [rDe] using m (x,s) ⟨hx,⟨hs.1.le,hs.2⟩⟩ (h,s) ⟨i,⟨hs.1.le,hs.2⟩⟩ q
  rw[rNa,<-mul_sub,aM,aOp (eP _)]
  exact (mLm o hb.le (aNn _) zL1).trans (by simp))
 rw[rNa,sZ,aOp j.1] at hi;have l:0< t+1:=by linarith [j.1]
 have w:ε/(t+1)*t< ε:=by rw[div_mul_eq_mul_div,div_lt_iff₀ l];nlinarith
 linarith
lemma y81 {M:Q} (d:IDat M) {t:Q} (k:t∈Ioo (0:Q) (df M)) {x:Q} (m:x∈Q1):z13 d x t=z13 d 0 t+∫ y in (0:Q)..x,∫ s in (0:Q)..t,exp (-(t-s))*yc d y s:=by
 have h:=z22 d;have e:=j49 d
 have l:z13 d x t-z13 d 0 t=∫ s in (0:Q)..t,∫ y in (0:Q)..x,exp (-(t-s))*yc d y s:=by
  dsimp only[z13];have q:ContinuousOn (λ s=>exp (-(t-s))*z59 d x s) (Icc 0 t):=((coExp.comp ((cCn (y:=t)).sub cId).neg).continuousOn.mul (e.comp ((cCn (y:=x)).prodMk cId).continuousOn λ s hs=>⟨m,⟨hs.1,hs.2.trans k.2.le⟩⟩)).congr λ _ _=>rfl
  have u:ContinuousOn (λ s=>exp (-(t-s))*z59 d 0 s) (Icc 0 t):=((coExp.comp ((cCn (y:=t)).sub cId).neg).continuousOn.mul (e.comp ((cCn (y:=(0:Q))).prodMk cId).continuousOn λ s hs=>⟨⟨lRf,by norm_num⟩,⟨hs.1,hs.2.trans k.2.le⟩⟩)).congr λ _ _=>rfl
  rw[<-iSb (q.intervalIntegrable_of_Icc k.1.le) (u.intervalIntegrable_of_Icc k.1.le)];refine iCg λ s hs=>?_
  rw[uOl k.1.le] at hs;have v:ContinuousOn (yc d · s) Q1:=(h.comp (cId.prodMk (cCn (y:=s))).continuousOn λ _ hy=>⟨hy,⟨hs.1,hs.2.trans k.2.le⟩⟩).congr λ _ _=>rfl
  have w:=iAa ((v.mono (iIcc lRf m.2)).intervalIntegrable_of_Icc (μ:=volume) m.1) ((v.mono (iIcc m.1 lRf)).intervalIntegrable_of_Icc (μ:=volume) m.2);have j:z59 d x s-z59 d 0 s=∫ y in (0:Q)..x,yc d y s:=by dsimp only[z59,z43];linarith
  rw[<-mul_sub,j,iCm]
 have o:(∫ s in (0:Q)..t,∫ y in (0:Q)..x,exp (-(t-s))*yc d y s)=∫ y in (0:Q)..x,∫ s in (0:Q)..t,exp (-(t-s))*yc d y s:=by
  rw[iOl k.1.le,iOl m.1];simp_rw[iOl m.1,iOl k.1.le]
  have i:Integrable (λ p:Q × Q=>exp (-(t-p.1))*yc d p.2 p.1) ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 x))):=by
   have r:ContinuousOn (λ p:Q × Q=>exp (-(t-p.1))*yc d p.2 p.1) (Icc 0 t×ˢIcc 0 x):=((coExp.comp ((cCn (y:=t)).sub cF).neg).continuousOn.mul (h.comp (cS.prodMk cF).continuousOn λ p hp=>⟨⟨hp.2.1,hp.2.2.trans m.2⟩,⟨hp.1.1,hp.1.2.trans k.2.le⟩⟩)).congr λ _ _=>rfl
   have hI:IntegrableOn (λ p:Q × Q=>exp (-(t-p.1))*yc d p.2 p.1) (Icc 0 t×ˢIcc 0 x):=r.integrableOn_compact (iCp.prod iCp)
   rw[Measure.prod_restrict,<-Measure.volume_eq_prod];exact hI.mono_set (prod_mono iCoc iCoc)
  exact MeasureTheory.integral_integral_swap i
 rw[o] at l;have z:=eq_add_of_sub_eq l;rw[add_comm] at z;exact z
lemma j24 {M:Q} (d:IDat M) {t:Q} (h:t∈Ioo (0:Q) (df M)) {q:Q} (i:q∈Q1):HasDerivWithinAt (z13 d · t) (∫ s in (0:Q)..t,exp (-(t-s))*yc d q s) Q1 q:=by
 have e:=(y0 (j71 d h) i).const_add (z13 d 0 t);exact e.congr (λ x hx=>y81 d h hx) (y81 d h i)
lemma z81 {M:Q} (d:IDat M) {t:Q} (e:t∈Ioo (0:Q) (df M)):ContinuousOn (z13 d · t) Q1:=by intro q h;exact (j24 d e h).continuousWithinAt
lemma j82 {M:Q} (d:IDat M) {t:Q} (ht:t∈Ioo (0:Q) (df M)):oR (z13 d · t) (z81 d ht)=∫ s in (0:Q)..t,exp (-(t-s))•S (sr1 d s):=by
 have e:=dp d.hM;have j:=z22 d;have h:=j49 d
 have w:∀ s∈Icc (0:Q) (df M),∃ cG:ContinuousOn (z59 d · s) Q1,S (sr1 d s)=oR (z59 d · s) cG:=by
  intro s hs;have z:ContinuousOn (yc d · s) Q1:=j.comp (cId.prodMk cCn).continuousOn λ _ hq=>⟨hq,hs⟩
  have a4:=kr z;refine ⟨a4.1.continuousOn,?_⟩;rw[y12 d hs];have a3:B (sp1 d s)=oR (λ q=>-2*√q*(-pS (eQ (spC d s)) q)) ((coC.mul coSq.continuousOn).mul (za (z0 (spC d s))).neg):=by rw[<-y2 d s];exact wc (z0 _)
  have a2:mC0 (sU1 d s) (B (sp1 d s))=oR (λ q=>-2*√q*yc d q s) ((coC.mul coSq.continuousOn).mul z):=by
   apply lpEx
   filter_upwards [yb (sU1 d s) (B (sp1 d s)),z8 (f:=λ q=>-2*√q*(-pS (eQ (spC d s)) q))
     ((coC.mul coSq.continuousOn).mul
      (za (z0 (spC d s))).neg),
    z8 (f:=λ q=>-2*√q*yc d q s)
     ((coC.mul coSq.continuousOn).mul z),
    aRm mIc] with q h1 h2 h3 hq
   have a9:q∈Q1:=iCoc hq;rw[h1,a3,h2,h3];dsimp only[yc,sU];simp only[eQ,a9,↓reduceDIte];push_cast;ring
  rw[a2];exact a4.2.2
 let GC (s:Q):CQ:=⟨λ q:Q1=>z59 d q.1 (clD e s).1,h.comp_continuous (cSv.prodMk cCn) λ q=>⟨q.2,(clD e s).2⟩⟩
 have i:Continuous (λ s=>exp (-(t-s))•GC s):=by
  have o:Continuous GC:=by
   have a6:=(iCp.prod iCp).uniformContinuousOn_of_continuous h;rw[mCf];intro m ε a5;obtain ⟨r,hr,a7⟩:=mUc.mp a6 (ε/2) (by positivity)
   obtain ⟨r',a8,a1⟩:=mCa.mp (zt e).continuousAt r hr;refine ⟨r',a8,λ s hds=>?_⟩
   rw[dEn,cmLt _ a5];intro ⟨q,hq⟩;have b1:dist (q,(clD e s).1) (q,(clD e m).1)< r:=by rw[pDe,dist_self,mxR dist_nonneg];exact a1 hds
   have:=a7 (q,(clD e s).1) ⟨hq,(clD e s).2⟩ (q,(clD e m).1) ⟨hq,(clD e m).2⟩ b1;rw[rDe] at this;exact lt_trans this (by linarith)
  exact (coExp.comp ((cCn (y:=t)).sub cId).neg).smul o
 have v:=oRC.intervalIntegral_comp_comm (i.intervalIntegrable (μ:=volume) 0 t)
 have k:(∫ s in (0:Q)..t,oRC (exp (-(t-s))•GC s))=∫ s in (0:Q)..t,exp (-(t-s))•S (sr1 d s):=by
  refine iCg λ s hs=>?_
  rw[uOl ht.1.le] at hs;have u:s∈Icc (0:Q) (df M):=⟨hs.1,hs.2.trans ht.2.le⟩;obtain ⟨cG,b2⟩:=w s u;rw[mSm,b2];congr 1;rw[ys];exact (zv _ _).mpr λ q hq=>by simp[eQ,hq,GC,zc e u]
 rw[<-k,v]
 have l:(∫ s in (0:Q)..t,exp (-(t-s))•GC s)=⟨λ q=>z13 d q.1 t,(z81 d ht).comp_continuous cSv λ q=>q.2⟩:=by
  apply cmEx;intro ⟨q,hq⟩;have b0:=(ContinuousMap.evalCLM Q (⟨q,hq⟩:Q1)).intervalIntegral_comp_comm (i.intervalIntegrable (μ:=volume) 0 t);change (ContinuousMap.evalCLM Q (⟨q,hq⟩:Q1)) (∫ s in (0:Q)..t,exp (-(t-s))•GC s)=z13 d q t;rw[<-b0];dsimp only[z13];refine iCg λ s hs=>?_
  rw[uOl ht.1.le] at hs;have u:s∈Icc (0:Q) (df M):=⟨hs.1,hs.2.trans ht.2.le⟩;change exp (-(t-s))*z59 d q (clD e s).1=_;rw[zc e u]
 rw[l,jd (z81 d ht)]
lemma j20 {M:Q} (d:IDat M):(∀ t∈Ioo (0:Q) (df M),ContDiffOn Q 1 (sV d · t) Q1)/\ContinuousOn (λ p:Q × Q=>d1 (sV d · p.2) p.1) (Q1×ˢIoo 0 (df M)):=by
 have l:=z22 d;let F_U (t:Q):CQ:=exp (-t)•d.uC-sU1 d t+sV1 d t-exp (-t)•d.vC;have m:Continuous F_U:=(((coExp.comp continuous_neg).smul cCn).sub (zw d) |>.add (j4 d)).sub ((coExp.comp continuous_neg).smul cCn)
 have r:∀ t∈Ioo (0:Q) (df M),∀ q∈Q1,sV d q t=(∫ x in (0:Q)..1,sV d x t)+exp (-t)*(d.V0 q-∫ x in (0:Q)..1,d.V0 x)+rRe (oRC (F_U t)) q+z13 d q t:=by
  intro t k q h;have h1:=k26 d k;rw[<-j82 d k,<-zq (y3 (F_U t))] at h1;have z:P (oRC (sV1 d t))=oR (λ x=>sV d x t-∫ y in (0:Q)..1,sV d y t) ((z0 (sV1 d t)).sub coC):=y6 (z0 (sV1 d t))
  have a3:exp (-t)•P (oRC d.vC)=oR (λ x=>exp (-t)*(d.V0 x-∫ y in (0:Q)..1,d.V0 y)) (coC.mul (d.hV0.continuousOn.sub coC)):=by
   have a9:oRC d.vC=oR d.V0 d.hV0.continuousOn:=jd d.hV0.continuousOn;rw[a9,y6 d.hV0.continuousOn];apply lpEx
   filter_upwards [lpSm (exp (-t)) (oR (λ x=>d.V0 x-∫ y in (0:Q)..1,d.V0 y) _),z8 (f:=λ x=>d.V0 x-∫ y in (0:Q)..1,d.V0 y) (d.hV0.continuousOn.sub coC),z8 (f:=λ x=>exp (-t)*(d.V0 x-∫ y in (0:Q)..1,d.V0 y))
     (coC.mul (d.hV0.continuousOn.sub coC))] with x ha hb hc
   rw[ha,Pi.smul_apply,hb,hc,Complex.real_smul,cRm]
  rw[z,a3,<-ofReal_add,<-ofReal_add] at h1;have c5:=(zv _ _).mp h1 h;linarith
 have j:∀ t∈Ioo (0:Q) (df M),∀ q∈Q1,HasDerivWithinAt (sV d · t) (exp (-t)*d1 d.V0 q-pS (eQ (F_U t)) q+∫ s in (0:Q)..t,exp (-(t-s))*yc d q s) Q1 q:=by
  intro t k q h
  have b8:HasDerivWithinAt (λ x=>exp (-t)*(d.V0 x-∫ y in (0:Q)..1,d.V0 y)) (exp (-t)*d1 d.V0 q) Q1 q:=by
   have hv:HasDerivWithinAt d.V0 (d1 d.V0 q) Q1 q:=(d.hV0.differentiableOn (by norm_num) q h).hasDerivWithinAt
   exact ((hv.sub (hdWc q Q1 _)).const_mul (exp (-t))).congr_deriv (by ring)
  have b7:HasDerivWithinAt (rRe (oRC (F_U t))) (-pS (eQ (F_U t)) q) Q1 q:=yf (z0 (F_U t)) h;have b6:=j24 d k h;have a4:=(((hdWc q Q1 (∫ x in (0:Q)..1,sV d x t)).add b8).add b7).add b6;exact (a4.congr (λ x hx=>r t k x hx) (r t k q h)).congr_deriv (by ring)
 have i:ContinuousOn (λ p:Q × Q=>∫ s in (0:Q)..p.2,exp (-(p.2-s))*yc d p.1 s) (Q1×ˢIoo 0 (df M)):=by
  have c4:=dp d.hM;let H_r (q s:Q):Q:=exp s*yc d q s;have e:ContinuousOn (uncurry H_r) (Q1×ˢIcc 0 (df M)):=(coExp.comp cS).continuousOn.mul l
  have o:ContinuousOn (λ p:Q × Q=>∫ s in (0:Q)..p.2,H_r p.1 s) (Q1×ˢIcc 0 (df M)):=by
   have b0:=(iCp.prod iCp).uniformContinuousOn_of_continuous e;obtain ⟨MH,b9⟩:=(iCp.prod iCp).exists_bound_of_continuousOn e;rw[mCo];intro ⟨q₀,t₀⟩ ⟨hq₀,ht₀⟩ ε hε;let K:Q:=max MH 0+1;have hK:0< K:=by positivity
   obtain ⟨u,a2,w⟩:=mUc.mp b0 (ε/(2*(df M+1))) (by positivity)
   refine ⟨min u (ε/(2*K)),lMn a2 (by positivity),λ ⟨q,t⟩ ⟨h,k⟩ hd=>?_⟩
   have b4:dist q q₀< u:=(lMl (dist q q₀) (dist t t₀)).trans_lt (hd.trans_le (mnL _ _));have b3:|t-t₀| < ε/(2*K):=by simpa [rDe] using (lMr (dist q q₀) (dist t t₀)).trans_lt (hd.trans_le (mnR _ _))
   have v:ContinuousOn (H_r q) (Icc 0 (df M)):=e.comp (cCn.prodMk cId).continuousOn λ _ hs=>⟨h,hs⟩
   have a5:ContinuousOn (H_r q₀) (Icc 0 (df M)):=e.comp (cCn.prodMk cId).continuousOn λ _ hs=>⟨hq₀,hs⟩
   have b1:(∫ s in (0:Q)..t,H_r q s)-(∫ s in (0:Q)..t₀,H_r q₀ s)=(∫ s in (0:Q)..t₀,(H_r q s-H_r q₀ s))+∫ s in t₀..t,H_r q s:=by
    have a6:=iAa ((v.mono (iIcc lRf ht₀.2)).intervalIntegrable_of_Icc ht₀.1) ((v.mono (uSi ht₀ k)).intervalIntegrable (μ:=volume))
    rw[<-a6,iSb
     ((v.mono (iIcc lRf ht₀.2)).intervalIntegrable_of_Icc ht₀.1)
     ((a5.mono (iIcc lRf ht₀.2)).intervalIntegrable_of_Icc ht₀.1)];ring
   have h1:|∫ s in (0:Q)..t₀,(H_r q s-H_r q₀ s)| < ε/2:=by
    have hi:=nIc (a:=(0:Q)) (b:=t₀) (f:=λ s=>H_r q s-H_r q₀ s) (C:=ε/(2*(df M+1))) (λ s hs=>by
      rw[uOcl ht₀.1] at hs;have a0:s∈Icc (0:Q) (df M):=⟨hs.1.le,hs.2.trans ht₀.2⟩;have b5:dist (q,s) (q₀,s)< u:=by rw[pDe,dist_self,mxL dist_nonneg];exact b4
      have hb:|H_r q s-H_r q₀ s| < ε/(2*(df M+1)):=by simpa [rDe] using w (q,s) ⟨h,a0⟩ (q₀,s) ⟨hq₀,a0⟩ b5
      rw[rNa];exact hb.le)
    rw[rNa,sZ,aOn ht₀.1] at hi
    have b2:ε/(2*(df M+1))*t₀< ε/2:=by
     have hpos:0< df M+1:=by linarith
     calc ε/(2*(df M+1))*t₀<=ε/(2*(df M+1))*df M :=
            mNl ht₀.2 (by positivity)
          _< ε/(2*(df M+1))*(df M+1):=mLpL (by linarith) (by positivity)
          _ = ε/2:=by field_simp[hpos.ne']
    linarith
   have h2:|∫ s in t₀..t,H_r q s| < ε/2:=by
    have hi:=nIc (a:=t₀) (b:=t) (f:=H_r q) (C:=K) (λ s hs=>by
     have a0:s∈Icc (0:Q) (df M):=uSi ht₀ k (uIoc_subset_uIcc hs);have hb:|H_r q s|<=MH:=by simpa [rNa] using b9 (q,s) ⟨h,a0⟩
     rw[rNa];dsimp only[K];linarith [lMl MH 0])
    rw[rNa] at hi;have b2:=mLpL b3 hK;have c2:K*(ε/(2*K))=ε/2:=by field_simp[hK.ne']
    linarith
   change dist _ _< ε;rw[rDe,b1];exact (aAl _ _).trans_lt (by linarith)
  refine ((coExp.comp cS.neg).continuousOn.mul (o.mono (pmR iicC))).congr λ ⟨q,t⟩ _=>?_
  change ∫ s in (0:Q)..t,exp (-(t-s))*yc d q s=exp (-t)*∫ s in (0:Q)..t,exp s*yc d q s;rw[<-iCm];refine iCg λ s _=>?_
  rw[<-mAs,<-eAd];congr 2;ring
 have a1:ContinuousOn (λ p:Q × Q=>exp (-p.2)*d1 d.V0 p.1-pS (eQ (F_U p.2)) p.1+∫ s in (0:Q)..p.2,exp (-(p.2-s))*yc d p.1 s) (Q1×ˢIoo 0 (df M)):=by
  have a7:ContinuousOn (d1 d.V0) Q1:=(show ContDiffOn Q 0 (d1 d.V0) Q1 from d.hV0.derivWithin (udQ) (by norm_num)).continuousOn
  exact (((coExp.comp cS.neg).continuousOn.mul (a7.comp coF1 λ _ hp=>hp.1)).sub (zh m.continuousOn)).add i
 refine ⟨λ t k=>?_,a1.congr λ ⟨q,t⟩ ⟨h,k⟩=>(j t k q h).derivWithin (udQ q h)⟩
 rw[cd1 (udQ)];refine ⟨λ q h=>(j t k q h).differentiableWithinAt,?_⟩
 exact (a1.comp (cId.prodMk cCn).continuousOn λ _ h=>⟨h,k⟩).congr λ q h=>(j t k q h).derivWithin (udQ q h)
lemma j99 (g:H):aR (P g)=0:=by
 change (⟪one,(1-Pc) g⟫_ℂ).re=0;have d:(1-Pc) g=g-⟪one,g⟫_ℂ•one:=rfl;rw[d,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,DiskOperator.norm_one];simp
lemma k17 (g:H):P (S g)=S g:=by
 have d:Pc*S=0:=by
  rw[S,<-mAs]
  have h:Pc*star B=0:=by
   rw[B,star_mul,yh.star_eq,<-mAs];have e:Pc*P=0:=by change Pc*(1-Pc)=0;rw[mul_sub,mO,y69,sS]
   rw[e,zM]
  rw[h,zM]
 have i:Pc (S g)=0:=cAg (λ T:H →L[Z] H=>T g) d
 change (1-Pc) (S g)=S g;simp[i]
lemma y66 (u:CQ):oRC (u-⟨λ _=>aR (oRC u),cCn⟩)=P (oRC u):=by
 have d:aR (oRC u)=∫ x in (0:Q)..1,eQ u x:=km (z0 u);rw[ys u,y6 (z0 u)];change oR (eQ (u-⟨λ _=>aR (oRC u),cCn⟩)) (z0 _)=_
 refine vq _ _ λ q hq=>?_
 have e:q∈Q1:=iCoc hq;simp[eQ,e,d]
lemma j52 {M:Q} (d:IDat M) {t:Q} (i:t∈Ioo (0:Q) (df M)):S (spdd d t)=P (oRC (-sV1 d t+sU1 d t))-S (spd d t)-spd d t:=by
 have h:HasDerivAt (λ x=>S (spd d x)) (S (spdd d t)) t:=(S.restrictScalars Q).hasFDerivAt.comp_hasDerivAt t (z24 d i)
 have e:HasDerivAt (λ x=>P (oRC (sV1 d x))-S (sp1 d x)-sp1 d x) (P (oRC (-sV1 d t+sU1 d t))-S (spd d t)-spd d t) t:=by
  have m:=(P.restrictScalars Q).hasFDerivAt.comp_hasDerivAt t (kv d i);have l:=(S.restrictScalars Q).hasFDerivAt.comp_hasDerivAt t (kp d i);exact (m.sub l).sub (kp d i)
 have j:(λ x=>S (spd d x)) =ᶠ[𝓝 t] λ x=>P (oRC (sV1 d x))-S (sp1 d x)-sp1 d x:=by
  filter_upwards [ioO.mem_nhds i] with x k;exact z61 d k
 exact (h.congr_of_eventuallyEq j.symm).unique e
def spdC {M:Q} (d:IDat M) (t:Q):CQ:=(-sV1 d t+sU1 d t)-⟨λ _=>aR (oRC (-sV1 d t+sU1 d t)),cCn⟩-rCLM (spd d t)-rCLM (spdd d t)
lemma qd {M:Q} (d:IDat M):ContinuousOn (spdC d) (Ioo 0 (df M)):=by
 have j:Continuous (λ t=>-sV1 d t+sU1 d t):=(j4 d).neg.add (zw d)
 have e:Continuous (λ t:Q=>(⟨λ _=>aR (oRC (-sV1 d t+sU1 d t)),cCn⟩:CQ)):=by
  have h:Continuous (λ t=>aR (oRC (-sV1 d t+sU1 d t))):=aR.continuous.comp (oRC.continuous.comp j)
  rw[mCf];intro l ε i;obtain ⟨r,m,k⟩:=mCa.mp h.continuousAt ε i;refine ⟨r,m,λ t ht=>?_⟩
  rw[dEn,cmLt _ i];intro _;simpa [rDe] using k ht
 exact ((j.sub e).continuousOn.sub (rCLM.continuous.comp_continuousOn (y21 d))).sub (rCLM.continuous.comp_continuousOn (z89 d))
lemma z44 {M:Q} (d:IDat M) {t:Q} (e:t∈Ioo (0:Q) (df M)):oRC (spdC d t)=spd d t:=by
 dsimp only[spdC];rw[mSb,mSb,y66,yw (wx d e),yw (y96 d e)];have h:=j52 d e;rw[h];abel
lemma y30 {M:Q} (d:IDat M):(∀ t∈Ioo (0:Q) (df M),ContDiffOn Q 1 (eQ (spC d t)) Q1)/\ContinuousOn (λ p:Q × Q=>d1 (eQ (spC d p.2)) p.1) (Q1×ˢIoo 0 (df M)):=by
 have v:=j20 d
 have l:∀ t∈Ioo (0:Q) (df M),∀ q∈Q1,eQ (spC d t) q=sV d q t-(∫ x in (0:Q)..1,sV d x t)-rRe (oRC (spC d t)) q-rRe (oRC (spdC d t)) q:=by
  intro t i q e
  have w:oRC (spC d t)=P (oRC (sV1 d t))-S (oRC (spC d t))-S (oRC (spdC d t)):=by
   rw[y2,z44 d i];have h:=z61 d i;rw[h];abel
  rw[<-zq (y3 (spC d t)),<-zq (y3 (spdC d t)),ys (spC d t),ys (sV1 d t),y6 (z0 (sV1 d t)),<-z60,<-z60] at w;exact (zv _ _).mp w e
 have j:∀ t∈Ioo (0:Q) (df M),∀ q∈Q1,HasDerivWithinAt (eQ (spC d t)) (d1 (sV d · t) q+pS (eQ (spC d t)) q+pS (eQ (spdC d t)) q) Q1 q:=by
  intro t i q e;have r:HasDerivWithinAt (sV d · t) (d1 (sV d · t) q) Q1 q:=((v.1 t i).differentiableOn (by norm_num) q e).hasDerivWithinAt
  have o:HasDerivWithinAt (rRe (oRC (spC d t))) (-pS (eQ (spC d t)) q) Q1 q:=yf (z0 (spC d t)) e;have m:HasDerivWithinAt (rRe (oRC (spdC d t))) (-pS (eQ (spdC d t)) q) Q1 q:=yf (z0 (spdC d t)) e;have k:=((r.sub (hdWc q Q1 (∫ x in (0:Q)..1,sV d x t))).sub o).sub m;exact (k.congr (λ x hx=>l t i x hx) (l t i q e)).congr_deriv (by ring)
 have u:ContinuousOn (λ p:Q × Q=>d1 (sV d · p.2) p.1+pS (eQ (spC d p.2)) p.1+pS (eQ (spdC d p.2)) p.1) (Q1×ˢIoo 0 (df M)):=(v.2.add (zh (jn d).continuousOn)).add (zh (qd d))
 refine ⟨λ t i=>?_,u.congr λ ⟨q,t⟩ ⟨e,i⟩=>(j t i q e).derivWithin (udQ q e)⟩
 rw[cd1 (udQ)];refine ⟨λ q e=>(j t i q e).differentiableWithinAt,?_⟩
 exact (u.comp (cId.prodMk cCn).continuousOn λ _ e=>⟨e,i⟩).congr λ q e=>(j t i q e).derivWithin (udQ q e)
lemma j22 {M:Q} (d:IDat M) {t:Q} (l:t∈Ioo (0:Q) (df M)) {q:Q} (m:q∈Q1):L1 (sW d · t) q=-eQ (spC d t) q:=by
 have k:=(y30 d).1 t l;have o:(sW d · t)=λ x=>Wb d t+rRe (oR (eQ (spC d t)) (z0 _)) x:=by funext x;dsimp only[sW];rw[<-y2 d t];rfl
 have e:d1 (sW d · t)=d1 (rRe (oR (eQ (spC d t)) (z0 _))):=by funext x;rw[o];dsimp only[d1];exact dvCa (Wb d t)
 have h:d2 (sW d · t) q=d2 (rRe (oR (eQ (spC d t)) (z0 _))) q:=by dsimp only[d2];rw[e]
 have j:L1 (sW d · t) q=L1 (rRe (oR (eQ (spC d t)) (z0 _))) q:=by dsimp only[L1];rw[e,h]
 rw[j,z42 k m]
 have i:∫ x in (0:Q)..1,eQ (spC d t) x=0:=by
  rw[<-km (z0 (spC d t))];change aR (oRC (spC d t))=0;rw[y2,<-k19 d t,j99]
 rw[i,sZ]
lemma kk {M:Q} (d:IDat M) {q:Q} (r:q∈Q1) {t:Q} (l:t∈Ioo (0:Q) (df M)):HasDerivAt (sW d q) (L1 (sW d · t) q-sW d q t+sV d q t) t:=by
 have o:=j54 d l
 have m:HasDerivAt (λ s=>rRe (sp1 d s) q) (rRe (spd d t) q) t:=by
  have h:=((ContinuousMap.evalCLM Q (⟨q,r⟩:Q1)).comp rCLM).hasFDerivAt.comp_hasDerivAt t (kp d l);exact h
 have j:=o.add m;refine j.congr_deriv ?_
 have e:rRe (spd d t) q=(sV d q t-∫ x in (0:Q)..1,sV d x t)-rRe (sp1 d t) q-eQ (spC d t) q:=by
  have u:=z61 d l;rw[<-zq (wx d l),ys (sV1 d t),y6 (z0 (sV1 d t)),<-zq (y62 d t),<-y2 d t,ys (spC d t),<-z60,<-z60] at u;have k:=(zv _ _).mp u r;have i:rRe (oR (eQ (spC d t)) (z0 (spC d t))) q=rRe (sp1 d t) q:=by rw[<-ys,y2]
  rw[i] at k;exact k
 rw[e,j22 d l r];dsimp only[sW];ring
lemma z88 {M:Q} (d:IDat M):C21_1D (Ioo 0 (df M)) (Ico 0 (df M)) (sW d):=by
 have j:=y30 d;have w:=z47 d
 have k:ContinuousOn (uncurry (sW d)) (Q1×ˢIco 0 (df M)):=by
  have m:Continuous (λ t=>rCLM (sp1 d t)):=rCLM.continuous.comp ((oRC.continuous.comp (jn d)).congr λ t=>y2 d t)
  refine ((j53 d).continuousOn.comp coS1 (λ _ _=>mem_univ _) |>.add (ze m.continuousOn)).congr λ ⟨q,t⟩ ⟨hq,_⟩=>?_
  change sW d q t=Wb d t+eQ (rCLM (sp1 d t)) q;simp[sW,eQ,hq,ja]
 have v:∀ t∈Ioo (0:Q) (df M),ContDiffOn Q 2 (sW d · t) Q1:=λ t ht=>by
  have z:(sW d · t)=λ x=>Wb d t+rRe (oR (eQ (spC d t)) (z0 _)) x:=by funext x;dsimp only[sW];rw[<-y2 d t];rfl
  rw[z];exact cdC.add (ve (j.1 t ht))
 have i:ContinuousOn (λ p:Q × Q=>d1 (sW d · p.2) p.1) (Q1×ˢIoo 0 (df M)):=w.2.2.1.mono (pmR iicS)
 have h:ContinuousOn (λ p:Q × Q=>d2 (sW d · p.2) p.1) (Q1×ˢIoo 0 (df M)):=by
  have hc:=(coC (c:=-(1/4:Q))).mul (k1 j.2);refine hc.congr λ ⟨q,t⟩ ⟨hq,ht⟩=>?_
  have z:(sW d · t)=λ x=>Wb d t+rRe (oR (eQ (spC d t)) (z0 _)) x:=by funext x;dsimp only[sW];rw[<-y2 d t];rfl
  have o:d1 (sW d · t)=d1 (rRe (oR (eQ (spC d t)) (z0 _))):=by funext x;rw[z];dsimp only[d1];exact dvCa (Wb d t)
  dsimp only[d2];rw[o];exact qx (j.1 t ht) hq
 have e:ContinuousOn (λ p:Q × Q=>deriv (sW d p.1) p.2) (Q1×ˢIoo 0 (df M)):=by
  have u:ContinuousOn (uncurry (sV d)) (Q1×ˢIoo 0 (df M)):=ze (j4 d).continuousOn;have l:ContinuousOn (λ p:Q × Q=>eQ (spC d p.2) p.1) (Q1×ˢIoo 0 (df M)):=ze (jn d).continuousOn
  refine ((l.neg.sub (k.mono (pmR iicS))).add u).congr λ ⟨q,t⟩ ⟨hq,ht⟩=>?_
  rw[(kk d hq ht).deriv,j22 d ht hq];rfl
 have r:∀ q∈Q1,ContDiffOn Q 1 (sW d q) (Ioo 0 (df M)):=λ q hq=>by
  rw[cd1 ioO.uniqueDiffOn];refine ⟨λ t ht=>(kk d hq ht).differentiableAt.differentiableWithinAt,?_⟩
  exact (e.comp (cCn.prodMk cId).continuousOn λ _ ht=>⟨hq,ht⟩).congr λ t ht=>(kk d hq ht).hasDerivWithinAt.derivWithin (ioO.uniqueDiffOn t ht) |>.trans (kk d hq ht).deriv.symm
 exact ⟨k,v,i,h,r,e⟩
lemma k20 {M:Q} (d:IDat M) {q:Q} (h:q∈Q1) {t:Q} (e:t∈Ioo (0:Q) (df M)):deriv (sW d q) t=L1 (sW d · t) q-sW d q t+sV d q t:=(kk d h e).deriv
lemma z77 {M:Q} (d:IDat M) {t:Q} (l:t∈Ioo (0:Q) (df M)):sx1 d t=mC0 (sU1 d t) (B (sp1 d t))-B (oRC (sUd d t)):=by
 have m:(1:Q)∈Ioo (1/2:Q) 2:=⟨by norm_num,by norm_num⟩
 have i:=iicC l;have k:P (oRC (sU1 d t))=(star B) (sx1 d t):=by dsimp only[sU1,sx1];rw[zc (dp d.hM) i];exact k5 d m ⟨t,i⟩
 have e:=y83 d l;rw[k,y12 d i] at e;have j:S (oRC (sUd d t))=(star B) (B (oRC (sUd d t))):=rfl;rw[j] at e;have h:(star B) (sx1 d t-(mC0 (sU1 d t) (B (sp1 d t))-B (oRC (sUd d t))))=0:=by rw[mSb,mSb,e];abel
 exact sub_eq_zero.mp (y36 _ h)
lemma y48 {M:Q} (d:IDat M) {t:Q} (k:t∈Ioo (0:Q) (df M)):sxd d t=mC0 (sUd d t) (B (sp1 d t))+mC0 (sU1 d t) (B (spd d t))-B (oRC (sUdd d t)):=by
 have j:HND (λ s=>B (sp1 d s)) (B (spd d t)) t:=HND.cL (λ v=>B v) (λ _ _=>mAd B _ _) (λ c v=>(B.restrictScalars Q).map_smul c v) (by norm_num:(0:Q)<=1/2) y34 (wn d k)
 have h:HasDerivAt (λ s=>mC0 (sU1 d s) (B (sp1 d s))) (mC0 (sUd d t) (B (sp1 d t))+mC0 (sU1 d t) (B (spd d t))) t:=(HND.bilin mC0 y55 y28 y38 z96 zL1 (λ x y=>by rw[oM];exact jp x y) (kn d k) j).tH
 have e:HasDerivAt (λ s=>B (oRC (sUd d s))) (B (oRC (sUdd d t))) t:=(B.restrictScalars Q).hasFDerivAt.comp_hasDerivAt t (z49 d k)
 have i:=h.sub e
 have l:sx1 d =ᶠ[𝓝 t] λ s=>mC0 (sU1 d s) (B (sp1 d s))-B (oRC (sUd d s)):=by
  filter_upwards [ioO.mem_nhds k] with s hs;exact z77 d hs
 exact ((z73 d k).congr_of_eventuallyEq l.symm).unique i
lemma z45 {M:Q} (d:IDat M) {t:Q} (k:t∈Ioo (0:Q) (df M)):P (oRC (sUd d t))=(star B) (sxd d t):=by
 have l:(1:Q)∈Ioo (1/2:Q) 2:=⟨by norm_num,by norm_num⟩
 have h:=(P.restrictScalars Q).hasFDerivAt.comp_hasDerivAt t (jq d k);have e:=((star B).restrictScalars Q).hasFDerivAt.comp_hasDerivAt t (z73 d k)
 have j:(λ s=>P (oRC (sU1 d s))) =ᶠ[𝓝 t] λ s=>(star B) (sx1 d s):=by
  filter_upwards [ioO.mem_nhds k] with s hs
  have i:=iicC hs;dsimp only[sU1,sx1];rw[zc (dp d.hM) i];exact k5 d l ⟨s,i⟩
 exact (h.congr_of_eventuallyEq j.symm).unique e
lemma z94 {M:Q} (d:IDat M):(∀ t∈Ioo (0:Q) (df M),ContDiffOn Q 1 (eQ (sUd d t)) Q1)/\ContinuousOn (λ p:Q × Q=>d1 (eQ (sUd d p.2)) p.1) (Q1×ˢIoo 0 (df M)):=by
 let F_Ut (q t:Q):Q:=eQ (sUd d t) q*(-pS (eQ (spC d t)) q)+sU d q t*(-pS (eQ (spdC d t)) q)+pS (eQ (sUdd d t)) q;have e:ContinuousOn (uncurry F_Ut) (Q1×ˢIoo 0 (df M)):=(((ze (ke d)).mul (zh (jn d).continuousOn).neg).add ((ze (zw d).continuousOn).mul (zh (qd d)).neg)).add (zh (y25 d))
 have i:∀ t∈Ioo (0:Q) (df M),ContDiffOn Q 1 (eQ (sUd d t)) Q1/\∀ q∈Q1,d1 (eQ (sUd d t)) q=F_Ut q t:=by
  intro t l;have o:ContinuousOn (F_Ut · t) Q1:=e.comp (cId.prodMk cCn).continuousOn λ _ hq=>⟨hq,l⟩
  have k:=kr o
  have h:sxd d t=oR (λ q=>-2*√q*F_Ut q t) ((coC.mul coSq.continuousOn).mul o):=by
   rw[y48 d l];have z:B (sp1 d t)=oR (λ q=>-2*√q*(-pS (eQ (spC d t)) q)) ((coC.mul coSq.continuousOn).mul (za (z0 (spC d t))).neg):=by rw[<-y2 d t];exact wc (z0 _)
   have w:B (spd d t)=oR (λ q=>-2*√q*(-pS (eQ (spdC d t)) q)) ((coC.mul coSq.continuousOn).mul (za (z0 (spdC d t))).neg):=by rw[<-z44 d l];exact wc (z0 _)
   have v:B (oRC (sUdd d t))=oR (λ q=>-2*√q*(-pS (eQ (sUdd d t)) q)) ((coC.mul coSq.continuousOn).mul (za (z0 (sUdd d t))).neg):=wc (z0 _)
   apply lpEx
   filter_upwards [lpSb (mC0 (sUd d t) (B (sp1 d t))+mC0 (sU1 d t) (B (spd d t)))
     (B (oRC (sUdd d t))),
    lpAd (mC0 (sUd d t) (B (sp1 d t))) (mC0 (sU1 d t) (B (spd d t))),
    yb (sUd d t) (B (sp1 d t)),yb (sU1 d t) (B (spd d t)),
    z8 (f:=λ q=>-2*√q*(-pS (eQ (spC d t)) q))
     ((coC.mul coSq.continuousOn).mul
      (za (z0 (spC d t))).neg),
    z8 (f:=λ q=>-2*√q*(-pS (eQ (spdC d t)) q))
     ((coC.mul coSq.continuousOn).mul
      (za (z0 (spdC d t))).neg),
    z8 (f:=λ q=>-2*√q*(-pS (eQ (sUdd d t)) q))
     ((coC.mul coSq.continuousOn).mul
      (za (z0 (sUdd d t))).neg),
    z8 (f:=λ q=>-2*√q*F_Ut q t) ((coC.mul coSq.continuousOn).mul o),
    aRm mIc] with q h1 h2 h3 h4 h5 h6 h7 h8 hq
   have r:q∈Q1:=iCoc hq;rw[h1,Pi.sub_apply,h2,Pi.add_apply,h3,h4,z,w,v,h5,h6,h7,h8];dsimp only[F_Ut,sU];simp only[eQ,r,↓reduceDIte];push_cast;ring
  have j:=z45 d l;rw[ys (sUd d t),y6 (z0 _),h,k.2.2] at j;have u:=(zv _ _).mp j;let G (q:Q):Q:=-(∫ s in q..1,F_Ut s t)-∫ x in (0:Q)..1,-(∫ s in x..1,F_Ut s t);have m:EqOn (eQ (sUd d t)) (λ q=>G q+∫ x in (0:Q)..1,eQ (sUd d t) x) Q1:=λ q hq=>by dsimp only[G];linarith [u hq]
  refine ⟨(k.1.add cdC).congr m,λ q hq=>?_⟩
  have hd:HasDerivWithinAt (λ x=>G x+∫ y in (0:Q)..1,eQ (sUd d t) y) (F_Ut q t) Q1 q:=by
   have h1:=((k.1.differentiableOn (by norm_num) q hq).hasDerivWithinAt).add (hdWc q Q1 (∫ y in (0:Q)..1,eQ (sUd d t) y))
   rw[aZ] at h1;exact h1.congr_deriv (k.2.1 q hq)
  exact (hd.congr m (m hq)).derivWithin (udQ q hq)
 exact ⟨λ t l=>(i t l).1,e.congr λ ⟨q,t⟩ ⟨hq,l⟩=>(i t l).2 q hq⟩
lemma wm {M:Q} (d:IDat M):(∀ t∈Ioo (0:Q) (df M),ContDiffOn Q 1 (sU d · t) Q1)/\(∀ t∈Ioo (0:Q) (df M),∀ q∈Q1,d1 (sU d · t) q=sU d q t*d1 (sW d · t) q+pS (eQ (sUd d t)) q)/\(∀ t∈Ioo (0:Q) (df M),d1 (sU d · t) 1=0):=by
 have h:=z47 d
 have e:∀ t∈Ioo (0:Q) (df M),ContDiffOn Q 1 (sU d · t) Q1/\∀ q∈Q1,d1 (sU d · t) q=sU d q t*d1 (sW d · t) q+pS (eQ (sUd d t)) q:=by
  intro t i;have h1:(1:Q)∈Ioo (1/2:Q) 2:=⟨by norm_num,by norm_num⟩
  have o:=iicC i;let F_U (q:Q):Q:=sU d q t*d1 (sW d · t) q+pS (eQ (sUd d t)) q;have m:ContinuousOn F_U Q1:=((z0 (sU1 d t)).mul (h.2.2.1.comp (cId.prodMk cCn).continuousOn λ _ hq=>⟨hq,iicS i⟩)).add (za (z0 (sUd d t)))
  have k:=kr m
  have j:sx1 d t=oR (λ q=>-2*√q*F_U q) ((coC.mul coSq.continuousOn).mul m):=by
   rw[z77 d i];have a0:B (sp1 d t)=oR (λ q=>-2*√q*(-pS (eQ (spC d t)) q)) ((coC.mul coSq.continuousOn).mul (za (z0 (spC d t))).neg):=by rw[<-y2 d t];exact wc (z0 _)
   have z:B (oRC (sUd d t))=oR (λ q=>-2*√q*(-pS (eQ (sUd d t)) q)) ((coC.mul coSq.continuousOn).mul (za (z0 (sUd d t))).neg):=wc (z0 _)
   apply lpEx
   filter_upwards [lpSb (mC0 (sU1 d t) (B (sp1 d t))) (B (oRC (sUd d t))),yb (sU1 d t) (B (sp1 d t)),z8 (f:=λ q=>-2*√q*(-pS (eQ (spC d t)) q))
     ((coC.mul coSq.continuousOn).mul
      (za (z0 (spC d t))).neg),
    z8 (f:=λ q=>-2*√q*(-pS (eQ (sUd d t)) q))
     ((coC.mul coSq.continuousOn).mul
      (za (z0 (sUd d t))).neg),
    z8 (f:=λ q=>-2*√q*F_U q) ((coC.mul coSq.continuousOn).mul m),
    aRm mIc] with q h1' h2' h3' h4' h5' hq
   have r:q∈Q1:=iCoc hq;rw[h1',Pi.sub_apply,h2',a0,z,h3',h4',h5'];dsimp only[F_U];rw[h.2.1 t (iicS i) q r];dsimp only[sU];simp only[eQ,r,↓reduceDIte];push_cast;ring
  have u:P (oRC (sU1 d t))=(star B) (sx1 d t):=by dsimp only[sU1,sx1];rw[zc (dp d.hM) o];exact k5 d h1 ⟨t,o⟩
  rw[ys (sU1 d t),y6 (z0 _),j,k.2.2] at u;have v:=(zv _ _).mp u;let G (q:Q):Q:=-(∫ s in q..1,F_U s)-∫ x in (0:Q)..1,-(∫ s in x..1,F_U s);have l:EqOn (sU d · t) (λ q=>G q+∫ x in (0:Q)..1,sU d x t) Q1:=λ q hq=>by dsimp only[G,sU];linarith [v hq]
  refine ⟨(k.1.add cdC).congr l,λ q hq=>?_⟩
  have hd:HasDerivWithinAt (λ x=>G x+∫ y in (0:Q)..1,sU d y t) (F_U q) Q1 q:=by
   have h1':=((k.1.differentiableOn (by norm_num) q hq).hasDerivWithinAt).add (hdWc q Q1 (∫ y in (0:Q)..1,sU d y t))
   rw[aZ] at h1';exact h1'.congr_deriv (k.2.1 q hq)
  exact (hd.congr l (l hq)).derivWithin (udQ q hq)
 refine ⟨λ t i=>(e t i).1,λ t i q hq=>(e t i).2 q hq,λ t i=>?_⟩
 rw[(e t i).2 1 ⟨by norm_num,lRf⟩,h.2.2.2 t (iicS i),mZ,zA]
 have w:=vk (z0 (sUd d t));rw[zp (z0 (sUd d t)) ⟨by norm_num,lRf⟩] at w
 linarith
lemma y51 {M:Q} (d:IDat M) {t:Q} (ht:t∈Ioo (0:Q) (df M)):∫ x in (0:Q)..1,eQ (sUd d t) x=0:=by
 have e:=dp d.hM;have h1:(1:Q)∈Ioo (1/2:Q) 2:=⟨by norm_num,by norm_num⟩
 have r:max (1:Q) (1/4)=1:=mxL (by norm_num)
 have k:∀ s∈Ioo (0:Q) (df M),aR (oRC (sU1 d s))=∫ x in (0:Q)..1,d.U0 x:=by
  intro s hs;have i:=iicC hs;have v:=cAg (λ x:St (df M)=>x.1 ⟨s,i⟩) (j7 d h1).symm
  dsimp only[sU1];rw[zc e i,v];dsimp only[Phi,cCv,cCLM,ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.coe_mk];rw[r,oSm,mAd,mAd,mAd,mAd]
  have h0:aR (oRC ⟨λ _=>∫ x in (0:Q)..1,d.U0 x,cCn⟩)=∫ x in (0:Q)..1,d.U0 x:=by
   rw[jd coC,km coC];simp
  have hA:aR (oRC (rCLM (hCv e d.lU 1 ⟨s,i⟩)))=0:=by
   have h:IRH d.lU:=yp d.nU;rw[yw (jx e h 1 ⟨s,i⟩),<-k17,j99]
  have hB:aR (oRC (vSc e (by norm_num:(0:Q)<=3/2) z3 (λ _ hτ=>z6 hτ) (rMp e d 1 (sol d 1)) 1 ⟨s,i⟩))=0:=by
   have q:=vInt e (by positivity:0<=(3/2:Q)*(1+1/√(max (1:Q) (1/4)))) (K:=λ τ=>oRG (max (1:Q) (1/4)*τ)) (z3.comp (cCn.mul cId).continuousOn λ τ (hτ:0< τ)=>mPs (by norm_num) hτ) (λ τ hτ=>by
     have h':=z6 (mPs (show (0:Q)< max 1 (1/4) by norm_num) hτ)
     rw[r,oM] at h' ⊢;rw[Real.sqrt_one,div_one]
     linarith [dL0 zL1 (sNn τ)])
    (rMp e d 1 (sol d 1)) i
   change (aR.comp oRC) (∫ u in (0:Q)..s,_)=0;rw[<-(aR.comp oRC).intervalIntegral_comp_comm q]
   have m:(∫ u in (0:Q)..s,(aR.comp oRC) (if hu:u∈Icc (0:Q) (df M) then
     oRG (max (1:Q) (1/4)*(s-u)) (rMp e d 1 (sol d 1) ⟨u,hu⟩) else 0)) =
     ∫ _ in (0:Q)..s,(0:Q):=by
    refine iCa ?_;rw[<-aeR mSu,uOcl hs.1.le,<-mRc iAo]
    filter_upwards [aRm mIo] with u hu
    have l:u∈Icc (0:Q) (df M):=⟨hu.1.le,hu.2.le.trans hs.2.le⟩;rw[dPs l,r,oM];have j:IRH (rMp e d 1 (sol d 1) ⟨u,l⟩):=vg e d 1 (z72 d h1) ⟨u,l⟩;change aR (oRC (rCLM (gen S (s-u) (rMp e d 1 (sol d 1) ⟨u,l⟩))))=0;rw[yw (je (sbP.mpr hu.2) j),<-k17,j99]
   rw[m,intervalIntegral.integral_zero]
  rw[h0,hA,hB,aZ,aZ]
 have w:=aR.hasFDerivAt.comp_hasDerivAt t (jq d ht);have z:=hasDerivAt_const t (∫ x in (0:Q)..1,d.U0 x);have o:=(w.congr_of_eventuallyEq (by filter_upwards [ioO.mem_nhds ht] with s hs;exact (k s hs).symm)).unique z
 rw[<-km (z0 (sUd d t))];exact o
lemma j21 {M:Q} (d:IDat M) {t:Q} (l:t∈Ioo (0:Q) (df M)) {q:Q} (m:q∈Q1):HasDerivWithinAt (d1 (sU d · t)) (d1 (sU d · t) q*d1 (sW d · t) q+sU d q t*d2 (sW d · t) q+(1/4)*∫ θ in (0:Q)..1,θ*d1 (eQ (sUd d t)) (θ*q)) Q1 q:=by
 have u:=z88 d;have i:=wm d;have h:=z94 d;have o:HasDerivWithinAt (sU d · t) (d1 (sU d · t) q) Q1 q:=((i.1 t l).differentiableOn (by norm_num) q m).hasDerivWithinAt
 have k:HasDerivWithinAt (d1 (sW d · t)) (d2 (sW d · t) q) Q1 q:=by
  have r:ContDiffOn Q 1 (d1 (sW d · t)) Q1:=(u.2.1 t l).derivWithin (udQ) (by norm_num)
  exact (r.differentiableOn (by norm_num) q m).hasDerivWithinAt
 have e:=kf (h.1 t l) m;have j:=(o.mul k).add e;exact j.congr (λ x hx=>i.2.1 t l x hx) (i.2.1 t l q m)
lemma j83 {M:Q} (d:IDat M):ContinuousOn (λ p:Q × Q=>d2 (sU d · p.2) p.1) (Q1×ˢIoo 0 (df M)):=by
 have k:=z88 d;have j:=wm d;have i:=z94 d;have h:ContinuousOn (uncurry (sU d)) (Q1×ˢIoo 0 (df M)):=(ze (zw d).continuousOn).mono (pmR iicS);have e:ContinuousOn (λ p:Q × Q=>d1 (sU d · p.2) p.1) (Q1×ˢIoo 0 (df M)):=((h.mul k.2.2.1).add (zh (ke d))).congr λ ⟨q,t⟩ ⟨hq,ht⟩=>j.2.1 t ht q hq
 have l:ContinuousOn (λ p:Q × Q=>d1 (sU d · p.2) p.1*d1 (sW d · p.2) p.1+sU d p.1 p.2*d2 (sW d · p.2) p.1+(1/4)*∫ θ in (0:Q)..1,θ*d1 (eQ (sUd d p.2)) (θ*p.1)) (Q1×ˢIoo 0 (df M)):=((e.mul k.2.2.1).add (h.mul k.2.2.2.1)).add (coC.mul (k1 i.2))
 exact l.congr λ ⟨q,t⟩ ⟨hq,ht⟩=>(j21 d ht hq).derivWithin (udQ q hq)
lemma j72 {M:Q} (d:IDat M):C21_1D (Ioo 0 (df M)) (Ico 0 (df M)) (sU d):=by
 have w:=z88 d;have u:=wm d;have l:ContinuousOn (uncurry (sU d)) (Q1×ˢIco 0 (df M)):=ze (zw d).continuousOn;have k:ContinuousOn (λ p:Q × Q=>d1 (sU d · p.2) p.1) (Q1×ˢIoo 0 (df M)):=(((l.mono (pmR iicS)).mul w.2.2.1).add (zh (ke d))).congr λ ⟨q,t⟩ ⟨hq,ht⟩=>u.2.1 t ht q hq
 have i:ContinuousOn (λ p:Q × Q=>d2 (sU d · p.2) p.1) (Q1×ˢIoo 0 (df M)):=j83 d
 have r:∀ t∈Ioo (0:Q) (df M),ContDiffOn Q 2 (sU d · t) Q1:=λ t ht=>by
  have m:ContDiffOn Q 1 (d1 (sU d · t)) Q1:=by
   rw[cd1 (udQ)];refine ⟨λ q hq=>(j21 d ht hq).differentiableWithinAt,?_⟩
   exact (i.comp (cId.prodMk (cCn (y:=t))).continuousOn λ _ hq=>⟨hq,ht⟩).congr λ _ _=>rfl
  have z:ContDiffOn Q (((1:ℕ):WithTop ℕ∞)+1) (sU d · t) Q1:=by
   rw[cdS (udQ)];exact ⟨(u.1 t ht).differentiableOn (by simp),λ h=>absurd h (by simp),m⟩
  exact z
 have e:∀ q∈Q1,∀ t∈Ioo (0:Q) (df M),HasDerivAt (sU d q) (eQ (sUd d t) q) t:=by
  intro q hq t ht;have h:=z41 d hq ht;have v:sU d q=λ s=>sU1 d s ⟨q,hq⟩:=by funext s;simp[sU,eQ,hq]
  rw[v];simp only[eQ,hq,↓reduceDIte];exact h
 have j:ContinuousOn (λ p:Q × Q=>deriv (sU d p.1) p.2) (Q1×ˢIoo 0 (df M)):=(ze (ke d)).congr λ ⟨q,t⟩ ⟨hq,ht⟩=>(e q hq t ht).deriv
 have o:∀ q∈Q1,ContDiffOn Q 1 (sU d q) (Ioo 0 (df M)):=λ q hq=>by
  rw[cd1 ioO.uniqueDiffOn];refine ⟨λ t ht=>(e q hq t ht).differentiableAt.differentiableWithinAt,?_⟩
  exact (j.comp ((cCn (y:=q)).prodMk cId).continuousOn λ _ ht=>⟨hq,ht⟩).congr λ t ht=>(e q hq t ht).hasDerivWithinAt.derivWithin (ioO.uniqueDiffOn t ht) |>.trans (e q hq t ht).deriv.symm
 exact ⟨l,r,k,i,o,j⟩
lemma k18 {M:Q} (d:IDat M) {q:Q} (hq:q∈Q1) {t:Q} (j:t∈Ioo (0:Q) (df M)):deriv (sU d q) t=4*(q*d2 (sU d · t) q+d1 (sU d · t) q-q*d1 (sU d · t) q*d1 (sW d · t) q-sU d q t*(q*d2 (sW d · t) q+d1 (sW d · t) q)):=by
 have v:=j72 d;have hW:=z88 d;have b0:=wm d;have u:=y51 d j;have cL:ContinuousOn (λ x=>deriv (sU d x) t) Q1:=(v.2.2.2.2.2.comp (cId.prodMk (cCn (y:=t))).continuousOn λ _ hx=>⟨hx,j⟩).congr λ _ _=>rfl
 have cU:ContinuousOn (sU d · t) Q1:=(v.2.1 t j).continuousOn;have a5:ContinuousOn (d1 (sU d · t)) Q1:=(v.2.2.1.comp (cId.prodMk (cCn (y:=t))).continuousOn λ _ hx=>⟨hx,j⟩).congr λ _ _=>rfl
 have b2:ContinuousOn (d2 (sU d · t)) Q1:=(v.2.2.2.1.comp (cId.prodMk (cCn (y:=t))).continuousOn λ _ hx=>⟨hx,j⟩).congr λ _ _=>rfl
 have a4:ContinuousOn (d1 (sW d · t)) Q1:=(hW.2.2.1.comp (cId.prodMk (cCn (y:=t))).continuousOn λ _ hx=>⟨hx,j⟩).congr λ _ _=>rfl
 have b1:ContinuousOn (d2 (sW d · t)) Q1:=(hW.2.2.2.1.comp (cId.prodMk (cCn (y:=t))).continuousOn λ _ hx=>⟨hx,j⟩).congr λ _ _=>rfl
 have cR:ContinuousOn (λ x=>4*(x*d2 (sU d · t) x+d1 (sU d · t) x-x*d1 (sU d · t) x*d1 (sW d · t) x-sU d x t*(x*d2 (sW d · t) x+d1 (sW d · t) x))) Q1:=coC.mul ((((coI.mul b2).add a5).sub ((coI.mul a5).mul a4)).sub (cU.mul ((coI.mul b1).add a4)))
 have a3:EqOn (λ x=>deriv (sU d x) t) (λ x=>4*(x*d2 (sU d · t) x+d1 (sU d · t) x-x*d1 (sU d · t) x*d1 (sW d · t) x-sU d x t*(x*d2 (sW d · t) x+d1 (sW d · t) x))) (Ioo (0:Q) 1):=by
  intro x hx;have i:x∈Q1:=iicC hx;have e:Q1∈𝓝 x:=iCn hx.1 hx.2;have a9:HasDerivAt (sU d · t) (d1 (sU d · t) x) x:=((v.2.1 t j).differentiableOn (by norm_num) x i).hasDerivWithinAt.hasDerivAt e
  have a2:HasDerivAt (d1 (sU d · t)) (d2 (sU d · t) x) x:=(((v.2.1 t j).derivWithin (udQ) (by norm_num):ContDiffOn Q 1 (d1 (sU d · t)) Q1).differentiableOn (by norm_num) x i).hasDerivWithinAt.hasDerivAt e
  have a1:HasDerivAt (d1 (sW d · t)) (d2 (sW d · t) x) x:=(((hW.2.1 t j).derivWithin (udQ) (by norm_num):ContDiffOn Q 1 (d1 (sW d · t)) Q1).differentiableOn (by norm_num) x i).hasDerivWithinAt.hasDerivAt e
  have r:HasDerivAt (λ s=>4*s*(d1 (sU d · t) s-sU d s t*d1 (sW d · t) s)) (4*(x*d2 (sU d · t) x+d1 (sU d · t) x-x*d1 (sU d · t) x*d1 (sW d · t) x-sU d x t*(x*d2 (sW d · t) x+d1 (sW d · t) x))) x:=by
   have h:=(((hdI' x).const_mul 4).mul (a2.sub (a9.mul a1)));exact h.congr_deriv (by dsimp only[Pi.sub_apply,Pi.mul_apply];ring)
  have o:HasDerivAt (λ s=>∫ y in (0:Q)..s,eQ (sUd d t) y) (eQ (sUd d t) x) x:=(y0 (z0 (sUd d t)) i).hasDerivAt e
  have k:(λ s=>4*s*(d1 (sU d · t) s-sU d s t*d1 (sW d · t) s)) =ᶠ[𝓝 x] λ s=>∫ y in (0:Q)..s,eQ (sUd d t) y:=by
   filter_upwards [ioO.mem_nhds hx] with s hs
   have a6:=iicC hs;have h1:=b0.2.1 t j s a6;have w:d1 (sU d · t) s-sU d s t*d1 (sW d · t) s=pS (eQ (sUd d t)) s:=by linarith
   rw[w];dsimp only[pS];simp_rw[u,sZ];have l:=iCmr (eQ (sUd d t)) (a:=(0:Q)) (b:=1) hs.1.ne';simp only[zM,oM,sEm] at l
   have a0:∫ y in (0:Q)..s,eQ (sUd d t) y=s*∫ θ in (0:Q)..1,eQ (sUd d t) (θ*s):=by
    have:=cAg (λ z=>s*z) l;field_simp[hs.1.ne'] at this ⊢;linarith
   rw[a0];ring
  have m:=(r.congr_of_eventuallyEq k.symm).unique o
  have a8:deriv (sU d x) t=eQ (sUd d t) x:=by
   have h:=z41 d i j;have a7:sU d x=λ s=>sU1 d s ⟨x,i⟩:=by funext s;simp[sU,eQ,i]
   rw[a7,h.deriv];simp[eQ,i]
  dsimp only;rw[a8];exact m.symm
 exact eoCl a3 cL cR iicC (closure_Ioo (by norm_num:(0:Q)≠1)).ge hq
lemma j31 {M:Q} (d:IDat M) {q:Q} (j:q∈Q1):sU d q 0=d.U0 q:=by
 have e:=dp d.hM;have k:(1:Q)∈Ioo (1/2:Q) 2:=⟨by norm_num,by norm_num⟩
 have i:=cAg (λ x:St (df M)=>x.1 ⟨0,lRf,e.le⟩) (j7 d k).symm
 dsimp only[sU,sU1];simp only[eQ,j,↓reduceDIte];rw[zc e ⟨lRf,e.le⟩,i];have l:vSc e (by norm_num:(0:Q)<=3/2) z3 (λ _ hτ=>z6 hτ) (rMp e d 1 (sol d 1)) 1 ⟨0,lRf,e.le⟩=0:=by change (∫ _ in (0:Q)..(0:Q),_)=(0:CQ);exact iSm
 dsimp only[Phi,cCv,cCLM,ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.coe_mk];rw[l,ContinuousMap.zero_apply,smul_zero,aZ];have h:hCv e d.lU 1 ⟨0,lRf,e.le⟩=P d.lU:=if_pos rfl;rw[h,ja,z91];change (∫ x in (0:Q)..1,d.U0 x)+rRe (oR (λ x=>-L1 d.U0 x) d.nU) q=d.U0 q
 rw[j6 d.hU0 d.bU d.nU j];ring
lemma j89 {M:Q} (d:IDat M) {q:Q} (e:q∈Q1):sV d q 0=d.V0 q:=by
 have h:=ka d e ⟨lRf,(dp d.hM).le⟩;simpa using h
lemma j87 {M:Q} (d:IDat M) {q:Q} (r:q∈Q1):sW d q 0=d.W0 q:=by
 have e:=dp d.hM;have i:Wb d 0=∫ x in (0:Q)..1,d.W0 x:=by dsimp only[Wb];simp
 have k:sp1 d 0=P d.lW:=by
  dsimp only[sp1,qe];rw[zc e ⟨lRf,e.le⟩];dsimp only[pMp,eMd,ContinuousMap.sub_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.coe_mk]
  have hV0:Vmap e d 1 (sol d 1).1 ⟨0,lRf,e.le⟩=d.vC:=by
   apply cmEx;intro ⟨x,hx⟩;have h:=j89 d hx;dsimp only[sV,sV1] at h;rw[zc e ⟨lRf,e.le⟩] at h;change (Vmap e d 1 (sol d 1).1 ⟨0,lRf,e.le⟩) ⟨x,hx⟩=d.V0 x;simpa [eQ,hx] using h
  have l:cCLM ((P.restrictScalars Q).comp oRC) (Vmap e d 1 (sol d 1).1) ⟨0,lRf,e.le⟩=P (oRC (Vmap e d 1 (sol d 1).1 ⟨0,lRf,e.le⟩)):=rfl;have j:vSc e zL1 z2 (λ _ hτ=>z4 hτ) (cCLM oRC (sol d 1).1) 1 ⟨0,lRf,e.le⟩=0:=by change ∫ _ in (0:Q)..0,_ = 0;simp
  have o:hCv e d.lW 1 ⟨0,lRf,e.le⟩=P d.lW:=if_pos rfl;have m:hCv e (oRC d.vC) 1 ⟨0,lRf,e.le⟩=P (oRC d.vC):=if_pos rfl;rw[l,hV0,j,o,m];simp
 dsimp only[sW];rw[i,k,z91];change (∫ x in (0:Q)..1,d.W0 x)+rRe (oR (λ x=>-L1 d.W0 x) d.nW) q=d.W0 q
 rw[j6 d.hW0 d.bW d.nW r];ring
lemma k41 {M:Q} (d:IDat M) {q:Q} (o:q∈Q1) {t:Q} (m:t∈Ioo (0:Q) (df M)):0< sU d q t/\0< sV d q t/\0< sW d q t:=by
 have k:=dp d.hM;have r:=j72 d;have l:=z88 d
 have h:∀ x∈Q1,∀ s∈Ioo (0:Q) (df M),0< sU d x s:=by
  refine z28 k r (wm d).2.2 (λ x hx=>by rw[j31 d hx];exact (d.hpos x hx).1) (b:=λ x s=>d1 (sW d · s) x) (c:=λ x s=>4*(x*d2 (sW d · s) x+d1 (sW d · s) x)) l.2.2.1 (((coC (c:=(4:Q))).mul ((coF1.mul l.2.2.2.1).add l.2.2.1)).congr λ _ _=>rfl) (λ x hx s hs=>?_)
  rw[k18 d (iCco hx) hs];dsimp only[L1];ring
 have e:∀ x∈Q1,∀ s∈Ioo (0:Q) (df M),0< sV d x s:=by
  intro x hx s hs;rw[ka d hx (iicC hs)]
  have i:0<=∫ u in (0:Q)..s,exp u*sU d x u:=by
   refine iNn hs.1.le λ u hu=>mL0 (eP u).le ?_
   rcases eq_or_lt_of_le hu.1 with rfl | hup
   · rw[j31 d hx];exact (d.hpos x hx).1.le
   · exact (h x hx u ⟨hup,hu.2.trans_lt hs.2⟩).le
  exact mPs (eP _) (add_pos_of_pos_of_nonneg (d.hpos x hx).2.1 i)
 have j:∀ x∈Q1,∀ s∈Ioo (0:Q) (df M),0< sW d x s:=j50 k l (λ s hs=>(z47 d).2.2.2 s (iicS hs)) (λ x hx=>by rw[j87 d hx];exact (d.hpos x hx).2.2) e (ze (j4 d).continuousOn) (λ x hx s hs=>k20 d (iCco hx) hs)
 exact ⟨h q o t m,e q o t m,j q o t m⟩
lemma prove_H1:OMA.R_arxiv_2502_13411_R1_H1_R1.H1:=by
 dsimp only[OMA.R_arxiv_2502_13411_R1_H1_R1.H1];intro M hM;refine ⟨df M,dp hM,?_⟩;intro U0 V0 W0 hU0 hV0 hW0 hpos r o hbd;let d:IDat M:=⟨hM,U0,V0,W0,hU0,hV0,hW0,hpos,r,o,hbd⟩;have j:=j72 d;have m:=z88 d;have l:=j20 d;have i:=z47 d;have h:ContinuousOn (uncurry (sV d)) (Q1×ˢIco 0 (df M)):=ze (j4 d).continuousOn;have e:ContinuousOn (λ p:Q × Q=>derivWithin (sV d p.1) (Ico 0 (df M)) p.2) (Q1×ˢIco 0 (df M)):=(h.neg.add j.1).congr λ ⟨q,t⟩ ⟨hq,ht⟩=>(wa d hq ht).derivWithin (uniqueDiffOn_Ico (0:Q) (df M) t ht)
 have k:∀ q∈Q1,ContDiffOn Q 1 (sV d q) (Ico 0 (df M)):=λ q hq=>by
  rw[cd1 (uniqueDiffOn_Ico (0:Q) (df M))];refine ⟨λ t ht=>(wa d hq ht).differentiableWithinAt,?_⟩
  exact (e.comp ((cCn (y:=q)).prodMk cId).continuousOn λ _ ht=>⟨hq,ht⟩).congr λ _ _=>rfl
 refine ⟨sU d,sV d,sW d,j,m,h,l.1,l.2,k,e,i.1,i.2.2.1,λ q hq t ht=>k41 d hq ht,λ q hq t ht=>⟨k18 d (iCco hq) ht,(j19 d (iCco hq) ht).deriv,k20 d (iCco hq) ht⟩,λ t ht=>⟨(wm d).2.2 t ht,i.2.2.2 t (iicS ht)⟩,λ q hq=>⟨j31 d (iCco hq),j89 d (iCco hq),j87 d (iCco hq)⟩⟩
end
end SogaLocalRegularity
end SogaH1
theorem OMA.solution : OMA.R_arxiv_2502_13411_R1_H1_R1.H1 := SogaH1.SogaLocalRegularity.prove_H1
