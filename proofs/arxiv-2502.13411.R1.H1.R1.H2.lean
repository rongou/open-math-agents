import OMAReductions.R_arxiv_2502_13411_R1_H1_R1
import Mathlib
namespace SogaH2
open MeasureTheory Set Filter Topology Function
open Real (exp)
private abbrev CO {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] := @ContinuousOn α β _ _
private abbrev CD (𝕜 : Type*) {E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] := @ContDiffOn 𝕜 _ E _ _ F _ _
alias coC := continuousOn_const
alias coI := continuousOn_id
alias coF1 := continuousOn_fst
alias coS1 := continuousOn_snd
alias cId := continuous_id
alias cCn := continuous_const
alias cF := continuous_fst
alias cS := continuous_snd
alias iicS := Ioo_subset_Ico_self
alias iicC := Ioo_subset_Icc_self
alias iCco := Ico_subset_Icc_self
alias iIcc := Icc_subset_Icc
alias iIco := Ico_subset_Ico
alias iIoo := Ioo_subset_Ioo
alias iIcoR := Ico_subset_Ico_right
alias iIcoL := Ico_subset_Ico_left
alias iIooL := Ioo_subset_Ioo_left
alias iIooR := Ioo_subset_Ioo_right
alias iIccL := Icc_subset_Icc_left
alias iIccR := Icc_subset_Icc_right
alias ioO := isOpen_Ioo
alias mNl := mul_le_mul_of_nonneg_left
alias mNr := mul_le_mul_of_nonneg_right
alias mLpL := mul_lt_mul_of_pos_left
alias mLpR := mul_lt_mul_of_pos_right
alias dNl := div_le_div_of_nonneg_left
alias dNr := div_le_div_of_nonneg_right
alias pL0 := pow_le_pow_left₀
alias aNn := abs_nonneg
alias sqN := sq_nonneg
alias nNn := norm_nonneg
alias nAl := norm_add_le
alias nSl := norm_sub_le
alias uOl := uIcc_of_le
alias uSu := uIcc_subset_uIcc
alias lMu := left_mem_uIcc
alias rMu := right_mem_uIcc
alias iNn := intervalIntegral.integral_nonneg
alias iCm := intervalIntegral.integral_const_mul
alias iMc := intervalIntegral.integral_mul_const
alias iCg := intervalIntegral.integral_congr
alias iCt := intervalIntegral.integral_const
alias iSb := intervalIntegral.integral_sub
alias iAd := intervalIntegral.integral_add
alias iNg := intervalIntegral.integral_neg
alias iOl := intervalIntegral.integral_of_le
alias iCa := intervalIntegral.integral_congr_ae
alias iSm := intervalIntegral.integral_same
alias iMar := intervalIntegral.integral_mono_ae_restrict
alias iHdR := intervalIntegral.integral_hasDerivAt_right
alias cPi' := intervalIntegral.continuousOn_primitive_interval'
alias iiRp' := intervalIntegral.intervalIntegrable_rpow'
alias iCsl := intervalIntegral.integral_comp_sub_left
alias iCmr := intervalIntegral.integral_comp_mul_right
alias ftcI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
alias ftcU := intervalIntegral.integral_eq_sub_of_hasDerivAt
alias nIl := intervalIntegral.norm_integral_le_integral_norm
alias nIc := intervalIntegral.norm_integral_le_of_norm_le_const
alias cPp := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
alias iCa2 := integral_congr_ae
alias mRr := Measure.restrict_restrict
alias lLl := lt_of_lt_of_le
alias lLt := lt_of_le_of_lt
alias aOp := abs_of_pos
alias aOn := abs_of_nonneg
alias hdI := hasDerivAt_id
alias hdC := hasDerivAt_const
alias sZ := sub_zero
alias oM := one_mul
alias mO := mul_one
alias sEm := smul_eq_mul
alias zL1 := zero_le_one
alias lMl := le_max_left
alias lMr := le_max_right
alias mnL := min_le_left
alias mnR := min_le_right
alias aAl := abs_add_le
alias aM := abs_mul
alias sqA := sq_abs
alias mP := mul_pow
alias sbP := sub_pos
alias sbN := sub_nonneg
alias hfP := half_pos
alias sqP := sq_pos_of_pos
alias aLa := add_le_add
alias mLm := mul_le_mul
alias lOt := le_of_tendsto
alias tCn := tendsto_const_nhds
alias nWl := nhdsWithin_le_nhds
alias iMn := Ioo_mem_nhdsGT
alias cvI := convex_Icc
alias aRm := ae_restrict_mem
alias mIo := measurableSet_Ioo
alias mIc := measurableSet_Ioc
alias iAc := Ioo_ae_eq_Icc
alias iAo := Ioo_ae_eq_Ioc
alias sLs := Real.sqrt_le_sqrt
alias sNn := Real.sqrt_nonneg
alias sqS := Real.sq_sqrt
alias sSq := Real.sqrt_sq
alias rNa := Real.norm_eq_abs
alias rDe := Real.dist_eq
alias rVol := Real.volume_Ioc
alias eOrNt := ENNReal.ofReal_ne_top
alias eP := Real.exp_pos
alias sP := Real.sqrt_pos
alias coExp := Real.continuous_exp
alias coSq := Real.continuous_sqrt
alias rElE := Real.exp_le_exp
alias coAbs := continuous_abs
alias iRp := integral_rpow
alias cMvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
alias mRc := Measure.restrict_congr_set
alias iiIoc := intervalIntegrable_iff_integrableOn_Ioc_of_le
alias tNw := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
alias eLo := Real.exp_le_one_iff
alias eAd := Real.exp_add
alias eNg := Real.exp_neg
alias sEr := Real.sqrt_eq_rpow
alias rPn := Real.rpow_neg
alias cAt := continuousAt_id
alias cAc := continuousAt_const
alias sLe := sub_le_sub
alias aL0 := add_nonneg
alias mL0 := mul_nonneg
alias dL0 := div_nonneg
alias lOf := le_of_lt
alias mZ := mul_zero
alias zM := zero_mul
alias zA := zero_add
alias aZ := add_zero
alias sS := sub_self
alias dEn := dist_eq_norm
alias mAs := mul_assoc
alias iCn := Icc_mem_nhds
alias inI := interior_Icc
alias cdC := contDiffOn_const
alias cdI := contDiffOn_id
alias smN := self_mem_nhdsWithin
alias iCp := isCompact_Icc
alias lNg := lt_of_not_ge
alias cAg := congrArg
alias lTr := le_trans
alias eoCl := EqOn.of_subset_closure
alias aoDn := antitoneOn_of_deriv_nonpos
alias dwMn := derivWithin_of_mem_nhds
alias iNnm := indicator_of_notMem
alias pMa := Pi.mul_apply
alias L2iO := L2.inner_indicatorConstLp_one
private lemma iiC {a b c : ℝ} : IntervalIntegrable (fun _ => c) volume a b := intervalIntegrable_const
private lemma iMo {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b) (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b) (h : ∀ x ∈ Icc a b, f x ≤ g x) : ∫ x in a..b, f x ≤ ∫ x in a..b, g x := intervalIntegral.integral_mono_on hab hf hg h
private lemma iAa {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b c : ℝ} {f : ℝ → E} (h1 : IntervalIntegrable f volume a b) (h2 : IntervalIntegrable f volume b c) : (∫ x in a..b, f x) + ∫ x in b..c, f x = ∫ x in a..c, f x := intervalIntegral.integral_add_adjacent_intervals h1 h2
private lemma udQ : UniqueDiffOn ℝ (Icc (0:ℝ) 1) := uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 1)
private lemma z1 : (0:ℝ) ≤ 1 := by norm_num
private lemma pmR {α β : Type*} {s : Set α} {t u : Set β} (h : t ⊆ u) : s ×ˢ t ⊆ s ×ˢ u := prod_mono Subset.rfl h
private lemma ii1 {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0:ℝ) 1)) : IntervalIntegrable f volume 0 1 := hf.intervalIntegrable_of_Icc z1
noncomputable section
open Set Filter Topology
namespace ResolventHeat
def cut (g : ℝ → ℝ) (μ : ℝ) : ℝ := if μ ≤ 0 then 0 else g μ
theorem cPos {g : ℝ → ℝ} {μ : ℝ} (h : 0 < μ) : cut g μ=g μ := by
 simp [cut,not_le.mpr h]
theorem cNps {g : ℝ → ℝ} {μ : ℝ} (h : μ ≤ 0) : cut g μ=0 := by
 simp [cut,h]
theorem cut_continuous {g : ℝ → ℝ} {C : ℝ} (hg : CO g (Ioi 0))
  (hb : ∀ μ,0 < μ → |g μ| ≤ C*μ) : Continuous (cut g) := by
 rw [continuous_iff_continuousAt]
 intro μ₀
 rcases lt_trichotomy μ₀ 0 with h | h | h
 · have e : cut g =ᶠ[𝓝 μ₀] fun _=>(0:ℝ) := by
    filter_upwards [Iio_mem_nhds h] with μ hμ
    exact cNps (lOf hμ)
   exact cAc.congr e.symm
 · subst h
   have h0 : cut g 0=0 := cNps le_rfl
   rw [ContinuousAt,h0]
   have hbound : ∀ μ,‖cut g μ‖ ≤ |C| * |μ| := by
    intro μ
    rw [rNa]
    by_cases hμ : μ ≤ 0
    · rw [cNps hμ,abs_zero]
      positivity
    · have hμ' : 0 < μ := lNg hμ
      rw [cPos hμ']
      calc |g μ| ≤ C*μ := hb μ hμ'
           _ ≤ |C| * |μ| := by
            rw [aOp hμ']
            exact mNr (le_abs_self C) hμ'.le
   refine squeeze_zero_norm hbound ?_
   have t : Tendsto (fun μ : ℝ=>|C| * |μ|) (𝓝 0) (𝓝 (|C| * |(0:ℝ)|)) :=
    (cCn.mul coAbs).tendsto 0
   simpa using t
 · have e : cut g =ᶠ[𝓝 μ₀] g := by
    filter_upwards [Ioi_mem_nhds h] with μ hμ
    exact cPos hμ
   exact (hg.continuousAt (Ioi_mem_nhds h)).congr e.symm
def heatSym (t : ℝ) : ℝ → ℝ := cut (fun μ=>exp (-t / μ))
def genSym (t : ℝ) : ℝ → ℝ := cut (fun μ=>exp (-t / μ) / μ)
theorem exp_le_ratio {t μ : ℝ} (ht : 0 < t) (hμ : 0 < μ) : exp (-t / μ) ≤ μ / t := by
 have hy : 0 < t / μ := div_pos ht hμ
 have h := Real.add_one_le_exp (t / μ)
 have hpos : 0 < exp (t / μ) := eP _
 rw [neg_div,eNg]
 calc (exp (t / μ))⁻¹ ≤ (t / μ)⁻¹ := inv_anti₀ hy (by linarith)
      _ = μ / t := inv_div t μ
theorem exp_le_sq_ratio {t μ : ℝ} (ht : 0 < t) (hμ : 0 < μ) :
  exp (-t / μ) ≤ 2*μ^2 / t^2 := by
 have hy : 0 < t / μ := div_pos ht hμ
 have h := Real.quadratic_le_exp_of_nonneg hy.le
 have hq : 0 < (t / μ)^2 / 2 := by positivity
 rw [neg_div,eNg]
 calc (exp (t / μ))⁻¹ ≤ ((t / μ)^2 / 2)⁻¹ := inv_anti₀ hq (by nlinarith [hy])
      _ = 2*μ^2 / t^2 := by
       field_simp
theorem hsCt {t : ℝ} (ht : 0 < t) : Continuous (heatSym t) := by
 refine cut_continuous (C := 1 / t) ?_ ?_
 · exact coExp.comp_continuousOn
    (coC.div coI (fun μ hμ=>ne_of_gt hμ))
 · intro μ hμ
   rw [aOp (eP _)]
   calc exp (-t / μ) ≤ μ / t := exp_le_ratio ht hμ
        _ = 1 / t*μ := by ring
theorem gsCt {t : ℝ} (ht : 0 < t) : Continuous (genSym t) := by
 refine cut_continuous (C := 2 / t^2) ?_ ?_
 · exact (coExp.comp_continuousOn
    (coC.div coI (fun μ hμ=>ne_of_gt hμ))).div coI
     (fun μ hμ=>ne_of_gt hμ)
 · intro μ hμ
   rw [aOp (div_pos (eP _) hμ)]
   calc exp (-t / μ) / μ ≤ (2*μ^2 / t^2) / μ :=
          dNr (exp_le_sq_ratio ht hμ) hμ.le
        _ = 2 / t^2*μ := by
          field_simp
theorem heatSym_add (s t μ : ℝ) : heatSym (s+t) μ=heatSym s μ*heatSym t μ := by
 by_cases hμ : μ ≤ 0
 · simp [heatSym,cNps hμ]
 · have hμ' : 0 < μ := lNg hμ
   simp only [heatSym,cPos hμ']
   rw [← eAd]
   congr 1
   ring
theorem abs_heatSym_le_one {t : ℝ} (ht : 0 ≤ t) (μ : ℝ) : |heatSym t μ| ≤ 1 := by
 by_cases hμ : μ ≤ 0
 · simp [heatSym,cNps hμ]
 · have hμ' : 0 < μ := lNg hμ
   simp only [heatSym,cPos hμ']
   rw [aOp (eP _)]
   exact eLo.mpr (by rw [neg_div];exact neg_nonpos.mpr (dL0 ht hμ'.le))
theorem abs_genSym_le {t : ℝ} (ht : 0 < t) (μ : ℝ) : |genSym t μ| ≤ 1 / t := by
 by_cases hμ : μ ≤ 0
 · simp only [genSym,cNps hμ,abs_zero]
   positivity
 · have hμ' : 0 < μ := lNg hμ
   simp only [genSym,cPos hμ']
   rw [aOp (div_pos (eP _) hμ')]
   calc exp (-t / μ) / μ ≤ (μ / t) / μ :=
          dNr (exp_le_ratio ht hμ') hμ'.le
        _ = 1 / t := by
          field_simp
theorem id_mul_genSym (t μ : ℝ) : μ*genSym t μ=heatSym t μ := by
 by_cases hμ : μ ≤ 0
 · simp [genSym,heatSym,cNps hμ]
 · have hμ' : 0 < μ := lNg hμ
   simp only [genSym,heatSym,cPos hμ']
   field_simp
theorem abs_consistency {t μ : ℝ} (ht : 0 ≤ t) (hμ : 0 ≤ μ) : |μ*heatSym t μ - μ| ≤ t := by
 rcases hμ.eq_or_lt with h | h
 · subst h
   simpa using ht
 · simp only [heatSym,cPos h]
   have h1 : exp (-t / μ) ≤ 1 :=
    eLo.mpr (by rw [neg_div];exact neg_nonpos.mpr (dL0 ht h.le))
   have h2 : 1 - t / μ ≤ exp (-t / μ) := by
    have := Real.add_one_le_exp (-t / μ)
    rw [neg_div] at this ⊢
    linarith
   have h3 : μ*(1 - t / μ)=μ - t := by
    field_simp
   rw [abs_le]
   constructor
   · nlinarith [mNl h2 h.le]
   · nlinarith [mNl h1 h.le]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
def heat (S : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E := cfc (heatSym t) S
def gen (S : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E := cfc (genSym t) S
theorem heat_add (S : E →L[ℂ] E) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
  heat S (s+t)=heat S s*heat S t := by
 have e : heatSym (s+t)=fun μ=>heatSym s μ*heatSym t μ := funext (heatSym_add s t)
 rw [heat,e,cfc_mul _ _ S (hsCt hs).continuousOn
  (hsCt ht).continuousOn]
 rfl
theorem nhLe (S : E →L[ℂ] E) {t : ℝ} (ht : 0 ≤ t) : ‖heat S t‖ ≤ 1 :=
 norm_cfc_le zL1 (fun μ _=>by
  rw [rNa]
  exact abs_heatSym_le_one ht μ)
theorem norm_gen_le (S : E →L[ℂ] E) {t : ℝ} (ht : 0 < t) : ‖gen S t‖ ≤ 1 / t :=
 norm_cfc_le (by positivity) (fun μ _=>by
  rw [rNa]
  exact abs_genSym_le ht μ)
theorem hEmg (S : E →L[ℂ] E) (hS : IsSelfAdjoint S) {t : ℝ} (ht : 0 < t) :
  heat S t=S*gen S t := by
 have e : heatSym t=fun μ=>id μ*genSym t μ := funext (fun μ=>(id_mul_genSym t μ).symm)
 rw [heat,e,cfc_mul _ _ S cId.continuousOn (gsCt ht).continuousOn,
  cfc_id ℝ S hS]
 rfl
theorem norm_mul_heat_sub_le (S : E →L[ℂ] E) (hS : IsSelfAdjoint S)
  (hpos : ∀ μ ∈ spectrum ℝ S,0 ≤ μ) {t : ℝ} (ht : 0 < t) :
  ‖S*heat S t - S‖ ≤ t := by
 have h1 : cfc (fun μ=>id μ*heatSym t μ - id μ) S =
   cfc (fun μ=>id μ*heatSym t μ) S - cfc id S :=
  cfc_sub (fun μ=>id μ*heatSym t μ) id S
   (cId.continuousOn.mul (hsCt ht).continuousOn)
   cId.continuousOn
 have h2 : cfc (fun μ=>id μ*heatSym t μ) S=cfc id S*cfc (heatSym t) S :=
  cfc_mul id (heatSym t) S cId.continuousOn (hsCt ht).continuousOn
 have e : S*heat S t - S=cfc (fun μ=>id μ*heatSym t μ - id μ) S := by
  rw [h1,h2,cfc_id ℝ S hS]
  rfl
 rw [e]
 exact norm_cfc_le ht.le (fun μ hμ=>by
  rw [rNa]
  exact abs_consistency ht.le (hpos μ hμ))
end ResolventHeat
noncomputable section
open MeasureTheory Set Filter Topology ComplexConjugate
open scoped InnerProductSpace ENNReal
namespace DiskOperator
section Abstract
open ResolventHeat
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem hEgma (S : E →L[ℂ] E) (hS : IsSelfAdjoint S) {t : ℝ} (ht : 0 < t) :
  heat S t=gen S t*S := by
 have e : heatSym t=fun μ=>genSym t μ*id μ :=
  funext (fun μ=>by rw [id,mul_comm,id_mul_genSym])
 rw [heat,e,cfc_mul _ _ S (gsCt ht).continuousOn cId.continuousOn,
  cfc_id ℝ S hS]
 rfl
end Abstract
section Curve
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
structure Curve (μ : Measure α) where
 e : α → Lp ℂ 2 μ
 N : α → ℝ
 memLp_N : MemLp N 2 μ
 le_N : ∀ s,‖e s‖ ≤ N s
 meas : ∀ g : Lp ℂ 2 μ,AEStronglyMeasurable (fun s=>⟪e s,g⟫_ℂ) μ
namespace Curve
variable (c : Curve μ)
theorem norm_inner_le (g : Lp ℂ 2 μ) (s : α) : ‖⟪c.e s,g⟫_ℂ‖ ≤ ‖g‖*‖c.N s‖ :=
 calc ‖⟪c.e s,g⟫_ℂ‖ ≤ ‖c.e s‖*‖g‖ := norm_inner_le_norm _ _
      _ ≤ ‖c.N s‖*‖g‖ :=
        mNr ((c.le_N s).trans (le_abs_self _)) (nNn _)
      _ = ‖g‖*‖c.N s‖ := mul_comm _ _
theorem memLp (g : Lp ℂ 2 μ) : MemLp (fun s=>⟪c.e s,g⟫_ℂ) 2 μ :=
 c.memLp_N.of_le_mul (c.meas g) (ae_of_all _ (c.norm_inner_le g))
def lin : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
 toFun g := (c.memLp g).toLp _
 map_add' g h := by
  rw [← MemLp.toLp_add (c.memLp g) (c.memLp h)]
  exact MemLp.toLp_congr _ _ (ae_of_all _ fun s=>by simp [inner_add_right])
 map_smul' a g := by
  rw [RingHom.id_apply,← MemLp.toLp_const_smul a (c.memLp g)]
  exact MemLp.toLp_congr _ _ (ae_of_all _ fun s=>by simp [inner_smul_right])
def bound : ℝ := (eLpNorm c.N 2 μ).toReal
theorem norm_lin_le (g : Lp ℂ 2 μ) : ‖c.lin g‖ ≤ c.bound*‖g‖ := by
 show ‖(c.memLp g).toLp _‖ ≤ _
 rw [Lp.norm_toLp]
 have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all μ (c.norm_inner_le g)) 2
 calc (eLpNorm (fun s=>⟪c.e s,g⟫_ℂ) 2 μ).toReal
       ≤ (ENNReal.ofReal ‖g‖*eLpNorm c.N 2 μ).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top eOrNt c.memLp_N.eLpNorm_ne_top) h
      _ = c.bound*‖g‖ := by
        rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (nNn _),bound,mul_comm]
def op : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := c.lin.mkContinuous c.bound c.norm_lin_le
theorem op_ae (g : Lp ℂ 2 μ) : c.op g =ᵐ[μ] fun s=>⟪c.e s,g⟫_ℂ := (c.memLp g).coeFn_toLp
end Curve
end Curve
abbrev μq : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)
abbrev H : Type := Lp ℂ 2 μq
theorem μq_le_volume : μq ≤ volume := Measure.restrict_le_self
theorem integrable_coe (g : H) : Integrable (g : ℝ → ℂ) μq := (Lp.memLp g).integrable one_le_two
def ind (s : ℝ) : H :=
 indicatorConstLp 2 (mIc : MeasurableSet (Ioc (0:ℝ) s)) (measure_ne_top μq _) (1 : ℂ)
theorem inner_ind (s : ℝ) (g : H) : ⟪ind s,g⟫_ℂ=∫ x in Ioc (0:ℝ) s,g x ∂μq :=
 L2iO _ _ g
theorem norm_ind_le {s : ℝ} (hs : 0 ≤ s) : ‖ind s‖ ≤ √s := by
 have hμ : μq.real (Ioc (0:ℝ) s) ≤ s := by
  refine ENNReal.toReal_le_of_le_ofReal hs ?_
  calc μq (Ioc (0:ℝ) s) ≤ volume (Ioc (0:ℝ) s) := μq_le_volume _
       _ = ENNReal.ofReal s := by rw [rVol,sZ]
 rw [ind,norm_indicatorConstLp (by norm_num) (by norm_num)]
 simp only [norm_one,oM,ENNReal.toReal_ofNat]
 rw [sEr]
 exact Real.rpow_le_rpow measureReal_nonneg hμ (by norm_num)
theorem continuous_prim (g : H) : Continuous fun s : ℝ=>∫ x in (0:ℝ)..s,g x ∂μq :=
 intervalIntegral.continuous_primitive (fun _ _=>(integrable_coe g).intervalIntegrable) 0
theorem norm_setIntegral_le (g : H) {s : ℝ} (hs : 0 ≤ s) :
  ‖∫ x in Ioc (0:ℝ) s,g x ∂μq‖ ≤ √s*‖g‖ := by
 rw [← inner_ind]
 exact (norm_inner_le_norm _ _).trans (mNr (norm_ind_le hs) (nNn _))
def wt (s : ℝ) : ℝ := (2*√s)⁻¹
theorem wt_nonneg (s : ℝ) : 0 ≤ wt s := by unfold wt;positivity
theorem measurable_wt : Measurable wt :=
 (measurable_const.mul coSq.measurable).inv
theorem wt_mul_sqrt_le (s : ℝ) : wt s*√s ≤ 1 / 2 := by
 unfold wt
 rcases (sNn s).eq_or_lt with h | h
 · rw [← h];norm_num
 · rw [mul_inv,mAs,inv_mul_cancel₀ h.ne'];norm_num
def curveA : Curve μq where
 e s := ((wt s : ℝ) : ℂ) • ind s
 N _ := 1 / 2
 memLp_N := memLp_const _
 le_N s := by
  rw [norm_smul,Complex.norm_real,rNa,aOn (wt_nonneg s)]
  rcases le_or_gt 0 s with hs | hs
  · exact (mNl (norm_ind_le hs) (wt_nonneg s)).trans (wt_mul_sqrt_le s)
  · have : wt s=0 := by simp [wt,Real.sqrt_eq_zero_of_nonpos hs.le]
    rw [this,zM];norm_num
 meas g := by
  have e : (fun s=>⟪((wt s : ℝ) : ℂ) • ind s,g⟫_ℂ) =
    fun s=>((wt s : ℝ) : ℂ)*∫ x in (0:ℝ)..s,g x ∂μq := by
   funext s
   rw [inner_smul_left,Complex.conj_ofReal,inner_ind]
   rcases le_or_gt 0 s with hs | hs
   · rw [iOl hs]
   · have : wt s=0 := by simp [wt,Real.sqrt_eq_zero_of_nonpos hs.le]
     simp [this]
  rw [e]
  exact ((Complex.measurable_ofReal.comp measurable_wt).mul
   (continuous_prim g).measurable).aestronglyMeasurable
def A : H →L[ℂ] H := curveA.op
theorem A_ae (g : H) :
  A g =ᵐ[μq] fun s=>((wt s : ℝ) : ℂ)*∫ x in Ioc (0:ℝ) s,g x ∂μq := by
 filter_upwards [curveA.op_ae g] with s hs
 rw [A,hs]
 show ⟪((wt s : ℝ) : ℂ) • ind s,g⟫_ℂ=_
 rw [inner_smul_left,Complex.conj_ofReal,inner_ind]
def one : H := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μq _) (1 : ℂ)
theorem inner_one (g : H) : ⟪one,g⟫_ℂ=∫ x,g x ∂μq := by
 rw [one,L2iO,Measure.restrict_univ]
theorem norm_one : ‖one‖=1 := by
 rw [one,norm_indicatorConstLp (by norm_num) (by norm_num)]
 simp [measureReal_def]
theorem inner_one_one : ⟪one,one⟫_ℂ=1 := by
 rw [inner_self_eq_norm_sq_to_K,norm_one];norm_num
def Pc : H →L[ℂ] H := (innerSL ℂ one).smulRight one
def P : H →L[ℂ] H := 1 - Pc
theorem Pc_apply (g : H) : Pc g=⟪one,g⟫_ℂ • one := rfl
theorem P_apply (g : H) : P g=g - ⟪one,g⟫_ℂ • one := rfl
theorem Pc_one : Pc one=one := by rw [Pc_apply,inner_one_one,one_smul]
theorem P_one : P one=0 := by rw [P_apply,inner_one_one,one_smul,sS]
theorem Pc_mul_Pc : Pc*Pc=Pc := by
 ext1 g
 show Pc (Pc g)=Pc g
 rw [Pc_apply g,map_smul,Pc_one]
theorem P_mul_Pc : P*Pc=0 := by
 ext1 g
 show P (Pc g)=0
 rw [Pc_apply g,map_smul,P_one,smul_zero]
theorem isaPc : IsSelfAdjoint Pc := by
 rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
 intro x y
 show ⟪Pc x,y⟫_ℂ=⟪x,Pc y⟫_ℂ
 rw [Pc_apply,Pc_apply,inner_smul_left,inner_smul_right,inner_conj_symm,mul_comm]
theorem isaP : IsSelfAdjoint P := (IsSelfAdjoint.one _).sub isaPc
theorem Pc_mul_P : Pc*P=0 := by
 have h := cAg star P_mul_Pc
 rwa [star_mul,isaPc.star_eq,isaP.star_eq,star_zero] at h
def B : H →L[ℂ] H := A*P
def S : H →L[ℂ] H := star B*B
theorem isaS : IsSelfAdjoint S := IsSelfAdjoint.star_mul_self B
theorem S_nonneg : (0 : H →L[ℂ] H) ≤ S := star_mul_self_nonneg B
theorem spectrum_S_nonneg : ∀ μ ∈ spectrum ℝ S,0 ≤ μ :=
 fun _ hμ=>spectrum_nonneg_of_nonneg S_nonneg hμ
theorem inner_S (g h : H) : ⟪S g,h⟫_ℂ=⟪B g,B h⟫_ℂ := by
 show ⟪(star B) (B g),h⟫_ℂ=_
 rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
theorem S_mul_Pc : S*Pc=0 := by
 rw [S,B,mAs,mAs,P_mul_Pc,mZ,mZ]
theorem Pc_mul_S : Pc*S=0 := by
 have h := cAg star S_mul_Pc
 rwa [star_mul,isaPc.star_eq,isaS.star_eq,star_zero] at h
open ResolventHeat
theorem hEgm {t : ℝ} (ht : 0 < t) : heat S t=gen S t*S :=
 hEgma S isaS ht
theorem heat_mul_Pc {t : ℝ} (ht : 0 < t) : heat S t*Pc=0 := by
 rw [hEgm ht,mAs,S_mul_Pc,mZ]
theorem Pc_mul_heat {t : ℝ} (ht : 0 < t) : Pc*heat S t=0 := by
 rw [hEmg S isaS ht,← mAs,Pc_mul_S,zM]
def E (t : ℝ) : H →L[ℂ] H := Pc+heat S t
theorem norm_S_heat_sub_le {t : ℝ} (ht : 0 < t) : ‖S*heat S t - S‖ ≤ t :=
 norm_mul_heat_sub_le S isaS spectrum_S_nonneg ht
end DiskOperator
noncomputable section
open MeasureTheory Set Filter Topology ComplexConjugate
open scoped InnerProductSpace ENNReal
namespace DiskOperator
theorem memLp_abs (g : H) : MemLp (fun x=>((‖g x‖ : ℝ) : ℂ)) 2 μq := (Lp.memLp g).norm.ofReal
def absH (g : H) : H := (memLp_abs g).toLp _
theorem absH_ae (g : H) : absH g =ᵐ[μq] fun x=>((‖g x‖ : ℝ) : ℂ) := (memLp_abs g).coeFn_toLp
theorem norm_absH (g : H) : ‖absH g‖=‖g‖ := by
 rw [absH,Lp.norm_toLp,Lp.norm_def]
 congr 1
 exact eLpNorm_congr_norm_ae (ae_of_all _ fun x=>by simp)
theorem setIntegral_norm_le (g : H) {s : ℝ} (hs : 0 ≤ s) :
  ∫ x in Ioc (0:ℝ) s,‖g x‖ ∂μq ≤ √s*‖g‖ := by
 have h := norm_setIntegral_le (absH g) hs
 rw [norm_absH] at h
 have e : ∫ x in Ioc (0:ℝ) s,absH g x ∂μq =
   ((∫ x in Ioc (0:ℝ) s,‖g x‖ ∂μq : ℝ) : ℂ) := by
  exact (iCa2 (ae_restrict_of_ae (absH_ae g))).trans integral_ofReal
 rw [e,Complex.norm_real,rNa] at h
 exact (le_abs_self _).trans h
def tri : Set (ℝ × ℝ) := {z | 0 < z.2 ∧ z.2 ≤ z.1}
theorem measurableSet_tri : MeasurableSet tri :=
 (measurableSet_lt measurable_const measurable_snd).inter
  (measurableSet_le measurable_snd measurable_fst)
def kerF (g m : H) (z : ℝ × ℝ) : ℂ :=
 tri.indicator (fun z : ℝ × ℝ=>((wt z.1 : ℝ) : ℂ)*conj (g z.2)*m z.1) z
theorem measurable_kerF (g m : H) : Measurable (kerF g m) := by
 have hg : Measurable (g : ℝ → ℂ) := (Lp.stronglyMeasurable g).measurable
 have hm : Measurable (m : ℝ → ℂ) := (Lp.stronglyMeasurable m).measurable
 refine Measurable.indicator ?_ measurableSet_tri
 exact (((Complex.measurable_ofReal.comp measurable_wt).comp measurable_fst).mul
  (Complex.continuous_conj.measurable.comp (hg.comp measurable_snd))).mul
   (hm.comp measurable_fst)
theorem kerF_left (g m : H) (s : ℝ) :
  (fun p=>kerF g m (s,p)) =
   (Ioc (0:ℝ) s).indicator (fun p=>((wt s : ℝ) : ℂ)*conj (g p)*m s) := by
 funext p
 by_cases hp : p ∈ Ioc (0:ℝ) s
 · have : ((s,p) : ℝ × ℝ) ∈ tri := hp
   rw [kerF,indicator_of_mem this,indicator_of_mem hp]
 · have : ((s,p) : ℝ × ℝ) ∉ tri := hp
   rw [kerF,iNnm this,iNnm hp]
theorem kerF_right (g m : H) {p : ℝ} (hp : 0 < p) :
  (fun s=>kerF g m (s,p)) =
   (Ici p).indicator (fun s=>((wt s : ℝ) : ℂ)*conj (g p)*m s) := by
 funext s
 by_cases hs : s ∈ Ici p
 · have : ((s,p) : ℝ × ℝ) ∈ tri := ⟨hp,hs⟩
   rw [kerF,indicator_of_mem this,indicator_of_mem hs]
 · have : ((s,p) : ℝ × ℝ) ∉ tri := fun h=>hs h.2
   rw [kerF,iNnm this,iNnm hs]
theorem integral_kerF_left (g m : H) (s : ℝ) :
  ∫ p,kerF g m (s,p) ∂μq =
   conj (((wt s : ℝ) : ℂ)*∫ x in Ioc (0:ℝ) s,g x ∂μq)*m s := by
 rw [kerF_left,integral_indicator mIc,integral_mul_const,integral_const_mul,
  integral_conj,map_mul,Complex.conj_ofReal]
theorem integral_norm_kerF_left_le (g m : H) (s : ℝ) :
  ∫ p,‖kerF g m (s,p)‖ ∂μq ≤ 1 / 2*‖g‖*‖m s‖ := by
 have e : (fun p=>‖kerF g m (s,p)‖) =
   (Ioc (0:ℝ) s).indicator (fun p=>wt s*‖g p‖*‖m s‖) := by
  funext p
  have h : kerF g m (s,p) =
    (Ioc (0:ℝ) s).indicator (fun p=>((wt s : ℝ) : ℂ)*conj (g p)*m s) p :=
   congrFun (kerF_left g m s) p
  rw [h]
  by_cases hp : p ∈ Ioc (0:ℝ) s
  · rw [indicator_of_mem hp,indicator_of_mem hp,norm_mul,norm_mul,Complex.norm_real,
     rNa,aOn (wt_nonneg s),RCLike.norm_conj]
  · rw [iNnm hp,iNnm hp,norm_zero]
 rw [e,integral_indicator mIc,integral_mul_const,integral_const_mul]
 rcases le_or_gt 0 s with hs | hs
 · calc wt s*(∫ p in Ioc (0:ℝ) s,‖g p‖ ∂μq)*‖m s‖
         ≤ wt s*(√s*‖g‖)*‖m s‖ :=
          mNr
           (mNl (setIntegral_norm_le g hs) (wt_nonneg s)) (nNn _)
        _ = wt s*√s*‖g‖*‖m s‖ := by ring
        _ ≤ 1 / 2*‖g‖*‖m s‖ :=
          mNr
           (mNr (wt_mul_sqrt_le s) (nNn _)) (nNn _)
 · have h0 : wt s=0 := by simp [wt,Real.sqrt_eq_zero_of_nonpos hs.le]
   rw [h0,zM,zM]
   positivity
theorem integrable_kerF (g m : H) : Integrable (kerF g m) (μq.prod μq) := by
 rw [integrable_prod_iff (measurable_kerF g m).aestronglyMeasurable]
 constructor
 · refine ae_of_all _ fun s=>?_
   rw [kerF_left]
   refine Integrable.indicator ?_ mIc
   have hc : Integrable (fun p=>conj (g p)) μq :=
    (integrable_coe g).norm.mono'
     (Complex.continuous_conj.measurable.comp
      (Lp.stronglyMeasurable g).measurable).aestronglyMeasurable
     (ae_of_all _ fun p=>by simp)
   exact (hc.const_mul _).mul_const _
 · refine Integrable.mono' ((integrable_coe m).norm.const_mul (1 / 2*‖g‖)) ?_
    (ae_of_all _ fun s=>?_)
   · exact (measurable_kerF g m).aestronglyMeasurable.norm.integral_prod_right'
   · rw [rNa,aOn (integral_nonneg fun p=>nNn _)]
     exact integral_norm_kerF_left_le g m s
def adjFun (m : H) (p : ℝ) : ℂ := ∫ s in Ici p,((wt s : ℝ) : ℂ)*m s ∂μq
theorem integral_kerF_right (g m : H) {p : ℝ} (hp : 0 < p) :
  ∫ s,kerF g m (s,p) ∂μq=conj (g p)*adjFun m p := by
 rw [kerF_right g m hp,integral_indicator measurableSet_Ici,adjFun,← integral_const_mul]
 congr 1
 funext s
 ring
theorem inner_A (g m : H) : ⟪A g,m⟫_ℂ=∫ p,conj (g p)*adjFun m p ∂μq := by
 have h1 : ⟪A g,m⟫_ℂ=∫ s,∫ p,kerF g m (s,p) ∂μq ∂μq := by
  rw [L2.inner_def]
  refine iCa2 ?_
  filter_upwards [A_ae g] with s hs
  rw [integral_kerF_left,RCLike.inner_apply,hs]
  exact mul_comm _ _
 have h2 : ∫ s,∫ p,kerF g m (s,p) ∂μq ∂μq=∫ p,∫ s,kerF g m (s,p) ∂μq ∂μq :=
  integral_integral_swap (f := fun s p=>kerF g m (s,p)) (integrable_kerF g m)
 rw [h1,h2]
 refine iCa2 ?_
 filter_upwards [aRm mIc] with p hp
 exact integral_kerF_right g m hp.1
theorem one_ae : (one : ℝ → ℂ) =ᵐ[μq] fun _=>(1 : ℂ) := by
 have h := indicatorConstLp_coeFn (p := 2) (μ := μq) (hs := MeasurableSet.univ)
  (hμs := measure_ne_top μq _) (c := (1 : ℂ))
 simpa [one] using h
theorem integrable_adjFun (m : H) : Integrable (adjFun m) μq := by
 have h := (integrable_kerF one m).integral_prod_right
 refine h.congr ?_
 filter_upwards [aRm mIc,one_ae] with p hp h1
 rw [integral_kerF_right one m hp.1,h1,map_one,oM]
theorem adjoint_A_ae (m : H) : (ContinuousLinearMap.adjoint A m : ℝ → ℂ) =ᵐ[μq] adjFun m := by
 refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (integrable_coe _) (integrable_adjFun m)
  fun T hT _=>?_
 have hTfin : μq T ≠ ∞ := measure_ne_top _ _
 have h := inner_A (indicatorConstLp 2 hT hTfin (1 : ℂ)) m
 rw [← ContinuousLinearMap.adjoint_inner_right,L2iO] at h
 rw [h,← integral_indicator hT]
 refine iCa2 ?_
 filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μq) (hs := hT) (hμs := hTfin)
  (c := (1 : ℂ))] with p hp
 rw [hp]
 by_cases hpT : p ∈ T
 · rw [indicator_of_mem hpT,indicator_of_mem hpT,map_one,oM]
 · rw [iNnm hpT,iNnm hpT,map_zero,zM]
theorem wt_mul_wt {s : ℝ} (hs : 0 ≤ s) : wt s*wt s=(4*s)⁻¹ := by
 unfold wt
 rw [← mul_inv]
 congr 1
 nlinarith [Real.mul_self_sqrt hs]
theorem adjoint_A_A_ae (g : H) :
  (ContinuousLinearMap.adjoint A (A g) : ℝ → ℂ) =ᵐ[μq]
   fun p=>∫ s in Ici p,(((4*s)⁻¹ : ℝ) : ℂ)*∫ x in Ioc (0:ℝ) s,g x ∂μq ∂μq := by
 filter_upwards [adjoint_A_ae (A g)] with p hp
 rw [hp,adjFun]
 refine iCa2 (ae_restrict_of_ae ?_)
 filter_upwards [A_ae g,aRm mIc] with s hs hs01
 rw [hs,← mAs,← Complex.ofReal_mul,wt_mul_wt hs01.1.le]
theorem S_apply (g : H) : S g=P (ContinuousLinearMap.adjoint A (A (P g))) := by
 show (star (A*P)) ((A*P) g)=_
 rw [star_mul,isaP.star_eq,ContinuousLinearMap.star_eq_adjoint]
 rfl
end DiskOperator
end
end
end
namespace SogaRadial
open Set Function Filter Topology MeasureTheory Metric
noncomputable section
abbrev Q1 : Set ℝ := Icc (0:ℝ) 1
abbrev Qo : Set ℝ := Ioo (0:ℝ) 1
def d1 (g : ℝ → ℝ) (q : ℝ) : ℝ := derivWithin g Q1 q
def d2 (g : ℝ → ℝ) (q : ℝ) : ℝ := derivWithin (d1 g) Q1 q
def L1 (g : ℝ → ℝ) (q : ℝ) : ℝ := 4*(q*d2 g q+d1 g q)
def C21_1D (I J : Set ℝ) (g : ℝ → ℝ → ℝ) : Prop :=
 CO (uncurry g) (Q1 ×ˢ J) ∧ (∀ t ∈ I,CD ℝ 2 (g · t) Q1) ∧
 CO (fun p : ℝ × ℝ=>d1 (g · p.2) p.1) (Q1 ×ˢ I) ∧
 CO (fun p : ℝ × ℝ=>d2 (g · p.2) p.1) (Q1 ×ˢ I) ∧
 (∀ q ∈ Q1,CD ℝ 1 (g q) I) ∧ CO (fun p : ℝ × ℝ=>deriv (g p.1) p.2) (Q1 ×ˢ I)
lemma slQ {g : ℝ × ℝ → ℝ} {J : Set ℝ} (hg : CO g (Q1 ×ˢ J)) {s : ℝ} (hs : s ∈ J) :
  CO (fun q=>g (q,s)) Q1 :=
 hg.comp (cId.prodMk (cCn (y := s))).continuousOn (fun _ hq=>⟨hq,hs⟩)
lemma C21m {I₁ I₂ J₁ J₂ : Set ℝ} {g : ℝ → ℝ → ℝ} (hI : I₁ ⊆ I₂) (hJ : J₁ ⊆ J₂) (h : C21_1D I₂ J₂ g) :
  C21_1D I₁ J₁ g :=
 ⟨h.1.mono (pmR hJ),fun s hs=>h.2.1 s (hI hs),
  h.2.2.1.mono (pmR hI),h.2.2.2.1.mono (pmR hI),
  fun x hx=>(h.2.2.2.2.1 x hx).mono hI,h.2.2.2.2.2.mono (pmR hI)⟩
theorem imsL {a b : ℝ} (hab : a ≤ b) {g h : ℝ → ℝ}
  (hg : CO g (Icc a b)) (hh : CO h (Icc a b)) :
  (∫ q in a..b,g q*h q)^2 ≤ (∫ q in a..b,g q^2)*(∫ q in a..b,h q^2) := by
 have ig2 : IntervalIntegrable (fun q=>g q^2) volume a b :=
  (hg.pow 2).intervalIntegrable_of_Icc hab
 have ih2 : IntervalIntegrable (fun q=>h q^2) volume a b :=
  (hh.pow 2).intervalIntegrable_of_Icc hab
 have igh : IntervalIntegrable (fun q=>g q*h q) volume a b :=
  (hg.mul hh).intervalIntegrable_of_Icc hab
 set A := ∫ q in a..b,g q^2
 set B := ∫ q in a..b,g q*h q
 set C := ∫ q in a..b,h q^2
 have hquad : ∀ t : ℝ,0 ≤ t^2*A+2*t*B+C := by
  intro t
  have hnn : 0 ≤ ∫ q in a..b,(t*g q+h q)^2 :=
   iNn hab (fun q _=>sqN _)
  have hexp : (fun q=>(t*g q+h q)^2) =
    fun q=>t^2*g q^2+(2*t)*(g q*h q)+h q^2 := by
   ext q;ring
  rw [hexp,iAd ((ig2.const_mul (t^2)).add (igh.const_mul (2*t))) ih2,
   iAd (ig2.const_mul (t^2)) (igh.const_mul (2*t)),
   iCm,iCm] at hnn
  exact hnn
 have hA0 : 0 ≤ A := iNn hab (fun q _=>sqN _)
 rcases hA0.eq_or_lt with hA | hA
 · have hB0 : B=0 := by
    by_contra hB
    have h1 := hquad (-(C+1) / (2*B))
    rw [← hA] at h1
    have hne : 2*B ≠ 0 := mul_ne_zero (by norm_num) hB
    have hsimp : 2*(-(C+1) / (2*B))*B=-(C+1) := by field_simp
    linarith
   rw [hB0,← hA];norm_num
 · have h1 := hquad (-B / A)
   have hmul : A*((-B / A)^2*A+2*(-B / A)*B+C)=A*C - B^2 := by
    field_simp;ring
   have h2 : 0 ≤ A*C - B^2 := by
    rw [← hmul]
    exact mL0 hA.le h1
   linarith
theorem hdQ {g : ℝ → ℝ} (hg : CD ℝ 1 g Q1)
  {q : ℝ} (hq : q ∈ Qo) : HasDerivAt g (d1 g q) q := by
 have nh : Q1 ∈ 𝓝 q := iCn hq.1 hq.2
 have hd : DifferentiableAt ℝ g q := (hg.contDiffAt nh).differentiableAt (by norm_num)
 rw [show d1 g q=deriv g q from dwMn nh]
 exact hd.hasDerivAt
theorem rLad {f : ℝ → ℝ} (hf : CD ℝ 1 f Q1) :
  ∫ q in (0:ℝ)..1,f q^4 ≤
   8*(∫ q in (0:ℝ)..1,f q^2) *
    ((∫ q in (0:ℝ)..1,f q^2)+∫ q in (0:ℝ)..1,q*(d1 f q)^2) := by
 have cf : CO f Q1 := hf.continuousOn
 have cfp : CO (d1 f) Q1 :=
  (show CD ℝ 0 (d1 f) Q1 from
   hf.derivWithin (udQ) (by norm_num)).continuousOn
 set I2 := ∫ q in (0:ℝ)..1,f q^2
 set I4 := ∫ q in (0:ℝ)..1,f q^4
 set D := ∫ q in (0:ℝ)..1,q*(d1 f q)^2
 have hI2 : 0 ≤ I2 := iNn (by norm_num) (fun _ _=>sqN _)
 have hI4 : 0 ≤ I4 := iNn (by norm_num) (fun _ _=>by positivity)
 have hD : 0 ≤ D := iNn (by norm_num) (fun q hq =>
  mL0 hq.1 (sqN _))
 have hf1_le : f 1^2 ≤ 4*I2+D := by
  have hsub : Icc (1 / 2 : ℝ) 1 ⊆ Q1 := fun s hs=>⟨by linarith [hs.1],hs.2⟩
  have hpt : ∀ r ∈ Icc (1 / 2 : ℝ) 1,f 1^2 - f r^2 ≤ 2*I2+D := by
   intro r hr
   have hr1 : r ≤ 1 := hr.2
   have hsubr : Icc r 1 ⊆ Q1 := fun s hs=>⟨by linarith [hr.1,hs.1],hs.2⟩
   have hftc : (∫ s in r..1,2*f s*d1 f s)=f 1^2 - f r^2 := by
    refine ftcI hr1 ((cf.pow 2).mono hsubr)
     (fun s hs=>?_) (((coC.mul cf).mul cfp).mono hsubr |>.intervalIntegrable_of_Icc hr1)
    have hsQo : s ∈ Qo := ⟨by linarith [hr.1,hs.1],hs.2⟩
    exact ((hdQ hf hsQo).pow 2).congr_deriv (by ring)
   rw [← hftc]
   have hle1 : (∫ s in r..1,2*f s*d1 f s) ≤ ∫ s in r..1,(2*f s^2+s*(d1 f s)^2) := by
    refine iMo hr1
     (((coC.mul cf).mul cfp).mono hsubr |>.intervalIntegrable_of_Icc hr1)
     ((((coC.mul (cf.pow 2)).add (coI.mul (cfp.pow 2))).mono hsubr).intervalIntegrable_of_Icc hr1)
     (fun s hs=>?_)
    have hs2 : 1 / 2 ≤ s := lTr hr.1 hs.1
    nlinarith [sqN (2*f s - d1 f s),sqN (d1 f s)]
   have hle2 : (∫ s in r..1,(2*f s^2+s*(d1 f s)^2)) ≤
     ∫ s in (0:ℝ)..1,(2*f s^2+s*(d1 f s)^2) := by
    have hint : IntervalIntegrable (fun s=>2*f s^2+s*(d1 f s)^2) volume 0 1 :=
     ((coC.mul (cf.pow 2)).add (coI.mul (cfp.pow 2))).intervalIntegrable_of_Icc z1
    have h0r : 0 ≤ r := by linarith [hr.1]
    have hrU : r ∈ uIcc (0:ℝ) 1 := by rw [uOl z1];exact ⟨h0r,hr1⟩
    have hsplit := iAa
     (hint.mono_set (uSu lMu hrU))
     (hint.mono_set (uSu hrU rMu))
    have hnn : 0 ≤ ∫ s in (0:ℝ)..r,(2*f s^2+s*(d1 f s)^2) :=
     iNn h0r (fun s hs=>by
      have := hs.1;positivity)
    linarith
   have hsum : (∫ s in (0:ℝ)..1,(2*f s^2+s*(d1 f s)^2))=2*I2+D := by
    have iA : IntervalIntegrable (fun s=>2*f s^2) volume 0 1 :=
     (coC.mul (cf.pow 2)).intervalIntegrable_of_Icc z1
    have iB : IntervalIntegrable (fun s=>s*(d1 f s)^2) volume 0 1 :=
     (coI.mul (cfp.pow 2)).intervalIntegrable_of_Icc z1
    rw [iAd iA iB,iCm]
   linarith
  have hint_r : (∫ r in (1 / 2 : ℝ)..1,(f 1^2 - f r^2)) ≤ ∫ r in (1 / 2 : ℝ)..1,(2*I2+D) :=
   iMo (by norm_num)
    ((coC.sub ((cf.pow 2).mono hsub)).intervalIntegrable_of_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1))
    iiC hpt
  have iF2 : IntervalIntegrable (fun r=>f r^2) volume (1 / 2) 1 :=
   ((cf.pow 2).mono hsub).intervalIntegrable_of_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1)
  rw [iSb iiC iF2,
   iCt,iCt] at hint_r
  have hf2_half : (∫ r in (1 / 2 : ℝ)..1,f r^2) ≤ I2 := by
   have hint2 : IntervalIntegrable (fun r=>f r^2) volume 0 1 :=
    (cf.pow 2).intervalIntegrable_of_Icc z1
   have hsplit := iAa
    (hint2.mono_set (uSu lMu (by norm_num : (1 / 2 : ℝ) ∈ uIcc 0 1)))
    (hint2.mono_set (uSu (by norm_num : (1 / 2 : ℝ) ∈ uIcc 0 1) rMu))
   have hnn : 0 ≤ ∫ r in (0:ℝ)..(1 / 2 : ℝ),f r^2 :=
    iNn (by norm_num) (fun _ _=>sqN _)
   linarith
  simp only [sEm] at hint_r
  linarith
 let G (q : ℝ) := ∫ x in (0:ℝ)..q,f x^2
 have hG_int : ∀ a ∈ Q1,∀ b ∈ Q1,IntervalIntegrable (fun x=>f x^2) volume a b := by
  intro a ha b hb
  exact ((cf.pow 2).intervalIntegrable_of_Icc z1).mono_set
   (uSu (by simpa [uOl z1] using ha)
    (by simpa [uOl z1] using hb))
 have cG : CO G Q1 := by
  have h1 := cPi'
   (μ := volume) (a := (0:ℝ)) (b₁ := (0:ℝ)) (b₂ := (1:ℝ))
   ((cf.pow 2).intervalIntegrable_of_Icc z1)
   (by simp)
  simpa [uOl z1] using h1
 have dG : ∀ q ∈ Qo,HasDerivAt G (f q^2) q := by
  intro q hq
  have nh : Q1 ∈ 𝓝 q := iCn hq.1 hq.2
  exact iHdR
   (hG_int 0 ⟨le_rfl,by norm_num⟩ q (iicC hq))
   (((cf.pow 2).mono iicC).stronglyMeasurableAtFilter ioO q hq)
   ((cf.pow 2).continuousAt nh)
 have i4 : IntervalIntegrable (fun q=>f q^4) volume 0 1 :=
  (cf.pow 4).intervalIntegrable_of_Icc z1
 have iG : IntervalIntegrable (fun q=>2*G q*f q*d1 f q) volume 0 1 :=
  (((coC.mul cG).mul cf).mul cfp).intervalIntegrable_of_Icc z1
 have hftc2 : (∫ q in (0:ℝ)..1,(f q^4+2*G q*f q*d1 f q))=G 1*f 1^2 - G 0*f 0^2 := by
  refine ftcI z1
   (cG.mul (cf.pow 2)) (fun q hq=>?_) (i4.add iG)
  exact ((dG q hq).mul ((hdQ hf hq).pow 2)).congr_deriv
   (by simp only [Pi.pow_apply];ring)
 have hG0 : G 0=0 := by simp [G]
 have hG1 : G 1=I2 := rfl
 rw [hG0,zM,sZ,hG1,iAd i4 iG] at hftc2
 have hG_le : ∀ q ∈ Q1,G q ≤ √q*√I4 := by
  intro q hq
  have hqsub : Icc 0 q ⊆ Q1 := fun x hx=>⟨hx.1,hx.2.trans hq.2⟩
  have hcs := imsL hq.1 (g := fun _=>(1:ℝ)) (h := fun x=>f x^2)
   coC ((cf.pow 2).mono hqsub)
  have h1 : (∫ x in (0:ℝ)..q,(1:ℝ)^2)=q := by simp
  have h2 : (∫ x in (0:ℝ)..q,(f x^2)^2) ≤ I4 := by
   have hint4 : IntervalIntegrable (fun x=>f x^4) volume 0 1 :=
    (cf.pow 4).intervalIntegrable_of_Icc z1
   have hsplit := iAa
    (hint4.mono_set (uSu lMu (by simpa [uOl z1] using hq)))
    (hint4.mono_set (uSu (by simpa [uOl z1] using hq) rMu))
   have hnn : 0 ≤ ∫ x in q..1,f x^4 :=
    iNn hq.2 (fun _ _=>by positivity)
   have hpow : (fun x=>(f x^2)^2)=fun x=>f x^4 := by ext x;ring
   rw [hpow];linarith
  simp only [oM] at hcs
  rw [h1] at hcs
  have hGq_sq : G q^2 ≤ q*I4 := hcs.trans (mNl h2 hq.1)
  have hG_nn : 0 ≤ G q := iNn hq.1 (fun _ _=>sqN _)
  calc G q=√(G q^2) := (sSq hG_nn).symm
       _ ≤ √(q*I4) := sLs hGq_sq
       _ = √q*√I4 := Real.sqrt_mul hq.1 I4
 have hmid : -(∫ q in (0:ℝ)..1,2*G q*f q*d1 f q) ≤ 2*√I4*√(I2*D) := by
  have c_rhs : CO (fun q=>2*√I4*(|f q| * (√q*|d1 f q|))) Q1 :=
   coC.mul (cf.abs.mul (coSq.continuousOn.mul cfp.abs))
  have h1 : -(∫ q in (0:ℝ)..1,2*G q*f q*d1 f q) ≤
    ∫ q in (0:ℝ)..1,2*√I4*(|f q| * (√q*|d1 f q|)) := by
   rw [← iNg]
   refine iMo (by norm_num)
    ((((coC.mul cG).mul cf).mul cfp).neg.intervalIntegrable_of_Icc z1)
    (ii1 c_rhs) (fun q hq=>?_)
   have hG_nn : 0 ≤ G q := iNn hq.1 (fun _ _=>sqN _)
   have hG_b := hG_le q hq
   have habs : -(2*G q*f q*d1 f q) ≤ 2*G q*|f q| * |d1 f q| := by
    have h := neg_le_abs (f q*d1 f q)
    rw [aM] at h
    nlinarith [mNl h (show 0 ≤ 2*G q by linarith)]
   have h2 := mNr (mNl hG_b (by norm_num : (0:ℝ) ≤ 2))
    (mL0 (aNn (f q)) (aNn (d1 f q)))
   linarith
  rw [iCm] at h1
  have hcs2 := imsL z1
   (g := fun q=>|f q|) (h := fun q=>√q*|d1 f q|)
   cf.abs (coSq.continuousOn.mul cfp.abs)
  have hsq1 : (∫ q in (0:ℝ)..1,|f q|^2)=I2 := by
   simp_rw [sqA];rfl
  have hsq2 : (∫ q in (0:ℝ)..1,(√q*|d1 f q|)^2)=D := by
   refine iCg (fun q hq=>?_)
   have hq' : q ∈ Q1 := by simpa [Q1,uOl z1] using hq
   rw [mP,sqS hq'.1,sqA]
  rw [hsq1,hsq2] at hcs2
  have hcs_sqrt : (∫ q in (0:ℝ)..1,|f q| * (√q*|d1 f q|)) ≤ √(I2*D) := by
   have hnn : 0 ≤ ∫ q in (0:ℝ)..1,|f q| * (√q*|d1 f q|) :=
    iNn (by norm_num) (fun q _=>by positivity)
   calc (∫ q in (0:ℝ)..1,|f q| * (√q*|d1 f q|))
        =√((∫ q in (0:ℝ)..1,|f q| * (√q*|d1 f q|))^2) := (sSq hnn).symm
        _ ≤ √(I2*D) := sLs hcs2
  have hmul := mNl hcs_sqrt (show 0 ≤ 2*√I4 by positivity)
  linarith
 have hyoung : 2*√I4*√(I2*D) ≤ (1 / 2)*I4+2*(I2*D) := by
  nlinarith [sqN (√I4 - 2*√(I2*D)),
   sqS hI4,sqS (mL0 hI2 hD)]
 have hI2f1 : I2*f 1^2 ≤ 4*I2^2+I2*D := by
  nlinarith [mNl hf1_le hI2]
 nlinarith only [hftc2,hmid,hyoung,hI2f1,hI2,hD,sqN I2]
theorem rNsh {f : ℝ → ℝ} (hf : CD ℝ 1 f Q1)
  (hf0 : ∀ q ∈ Q1,0 ≤ f q) {ε : ℝ} (hε : 0 < ε) :
  ∫ q in (0:ℝ)..1,f q^2 ≤
   ε*(∫ q in (0:ℝ)..1,q*(d1 f q)^2) +
    (16+16 / ε)*(∫ q in (0:ℝ)..1,f q)^2 := by
 have cf : CO f Q1 := hf.continuousOn
 set I1 := ∫ q in (0:ℝ)..1,f q
 set I2 := ∫ q in (0:ℝ)..1,f q^2
 set I3 := ∫ q in (0:ℝ)..1,f q^3
 set I4 := ∫ q in (0:ℝ)..1,f q^4
 set D := ∫ q in (0:ℝ)..1,q*(d1 f q)^2
 have hI1 : 0 ≤ I1 := iNn (by norm_num) (fun q hq=>hf0 q ⟨hq.1,hq.2⟩)
 have hI2 : 0 ≤ I2 := iNn (by norm_num) (fun _ _=>sqN _)
 have hD : 0 ≤ D := iNn (by norm_num) (fun q hq=>mL0 hq.1 (sqN _))
 rcases hI2.eq_or_lt with hI20 | hI2p
 · rw [← hI20];positivity
 have hcs1 : I2^2 ≤ I1*I3 := by
  have h := imsL z1
   (g := fun q=>√(f q)) (h := fun q=>f q*√(f q))
   (coSq.comp_continuousOn cf)
   (cf.mul (coSq.comp_continuousOn cf))
  have e1 : (∫ q in (0:ℝ)..1,√(f q)*(f q*√(f q)))=I2 := by
   refine iCg (fun q hq=>?_)
   have hq' : q ∈ Q1 := by simpa [Q1,uOl z1] using hq
   have hs := Real.mul_self_sqrt (hf0 q hq')
   nlinarith only [hs]
  have e2 : (∫ q in (0:ℝ)..1,√(f q)^2)=I1 := by
   refine iCg (fun q hq=>?_)
   have hq' : q ∈ Q1 := by simpa [Q1,uOl z1] using hq
   exact sqS (hf0 q hq')
  have e3 : (∫ q in (0:ℝ)..1,(f q*√(f q))^2)=I3 := by
   refine iCg (fun q hq=>?_)
   have hq' : q ∈ Q1 := by simpa [Q1,uOl z1] using hq
   rw [mP,sqS (hf0 q hq')];ring
  rw [e1,e2,e3] at h
  exact h
 have hcs2 : I3^2 ≤ I2*I4 := by
  have h := imsL z1 (g := f) (h := fun q=>f q^2)
   cf (cf.pow 2)
  have e1 : (fun q=>f q*f q^2)=fun q=>f q^3 := by ext q;ring
  have e2 : (fun q=>(f q^2)^2)=fun q=>f q^4 := by ext q;ring
  rw [e1,e2] at h
  exact h
 have hI3_nn : 0 ≤ I3 := iNn (by norm_num) (fun q hq=>pow_nonneg (hf0 q ⟨hq.1,hq.2⟩) 3)
 have hI2_cube : I2^3 ≤ I1^2*I4 := by
  have h1 : I2^4 ≤ I1^2*I3^2 := by
   have := mul_self_le_mul_self (sqN I2) hcs1
   nlinarith only [this]
  have h2 : I1^2*I3^2 ≤ I1^2*(I2*I4) :=
   mNl hcs2 (sqN I1)
  have h3 : I2*I2^3 ≤ I2*(I1^2*I4) := by nlinarith only [h1,h2]
  exact le_of_mul_le_mul_left h3 hI2p
 have hlad := rLad hf
 have hquad : I2^2 ≤ 8*I1^2*(I2+D) := by
  have h3 : I2*I2^2 ≤ I2*(8*I1^2*(I2+D)) := by
   have hmul := mNl hlad (sqN I1)
   nlinarith only [hI2_cube,hmul]
  exact le_of_mul_le_mul_left h3 hI2p
 by_contra hlt
 push Not at hlt
 have hlt1 : (16+16 / ε)*I1^2 < I2 := by nlinarith only [hlt,hε,hD]
 have hlt2 : ε*D < I2 := by
  have : 0 ≤ (16+16 / ε)*I1^2 := by positivity
  linarith only [hlt,this]
 have h1 : 8*I1^2*I2 ≤ (1 / 2)*I2^2 := by
  have h16 : 16*I1^2 ≤ I2 := by
   have : 0 ≤ (16 / ε)*I1^2 := by positivity
   linarith only [hlt1,this]
  nlinarith only [h16,hI2p]
 have h2 : 8*I1^2*D < (1 / 2)*I2^2 := by
  have h16e : (16 / ε)*I1^2 ≤ I2 := by
   have : 0 ≤ 16*I1^2 := by positivity
   linarith only [hlt1,this]
  have hprod : ((16 / ε)*I1^2)*(ε*D) ≤ I2*I2 := by
   by_cases hD0 : D=0
   · rw [hD0,mZ,mZ];positivity
   · exact (mLm h16e hlt2.le (mL0 hε.le hD) hI2).trans le_rfl
  have heq : ((16 / ε)*I1^2)*(ε*D)=16*I1^2*D := by
   field_simp
  rw [heq] at hprod
  rcases (sqN I1).eq_or_lt with hI10 | hI1p
  · rw [← hI10];nlinarith only [hI2p]
  · rcases hD.eq_or_lt with hD0 | hDp
    · rw [← hD0];nlinarith only [hI2p]
    · have hstr : ((16 / ε)*I1^2)*(ε*D) < I2*I2 :=
       calc ((16 / ε)*I1^2)*(ε*D)
             < ((16 / ε)*I1^2)*I2 := mLpL hlt2 (by positivity)
            _ ≤ I2*I2 := mNr h16e hI2
      rw [heq] at hstr
      nlinarith only [hstr]
 linarith only [hquad,h1,h2]
theorem dDe {S : ℝ} {W : ℝ → ℝ → ℝ}
  (hW : C21_1D (Ioo 0 S) (Ico 0 S) W) (hbc : ∀ s ∈ Ioo 0 S,d1 (W · s) 1=0)
  {s t : ℝ} (hs : s ∈ Ioo 0 S) (ht : t ∈ Ioo 0 S) :
  (1 / 2)*(∫ q in (0:ℝ)..1,4*q*(d1 (W · s) q)^2) -
   (1 / 2)*(∫ q in (0:ℝ)..1,4*q*(d1 (W · t) q)^2) =
   -(1 / 2)*∫ q in (0:ℝ)..1,(W q s - W q t)*(L1 (W · s) q+L1 (W · t) q) := by
 have cWs : CO (W · s) Q1 := (hW.2.1 s hs).continuousOn
 have cWt : CO (W · t) Q1 := (hW.2.1 t ht).continuousOn
 have cWsp : CO (d1 (W · s)) Q1 :=
  (show CD ℝ 1 (d1 (W · s)) Q1 from
   (hW.2.1 s hs).derivWithin (udQ) (by norm_num)).continuousOn
 have cWtp : CO (d1 (W · t)) Q1 :=
  (show CD ℝ 1 (d1 (W · t)) Q1 from
   (hW.2.1 t ht).derivWithin (udQ) (by norm_num)).continuousOn
 have cWspp : CO (d2 (W · s)) Q1 :=
  (slQ hW.2.2.2.1 (hs))
 have cWtpp : CO (d2 (W · t)) Q1 :=
  (slQ hW.2.2.2.1 (ht))
 have cL : CO (fun q=>L1 (W · s) q+L1 (W · t) q) Q1 :=
  (coC.mul ((coI.mul cWspp).add cWsp)).add
   (coC.mul ((coI.mul cWtpp).add cWtp))
 have cP : CO (fun q=>(W q s - W q t)*(4*q*(d1 (W · s) q+d1 (W · t) q))) Q1 :=
  (cWs.sub cWt).mul ((coC.mul coI).mul (cWsp.add cWtp))
 have dP : ∀ q ∈ Qo,HasDerivAt
   (fun r=>(W r s - W r t)*(4*r*(d1 (W · s) r+d1 (W · t) r)))
   (4*q*((d1 (W · s) q)^2 - (d1 (W · t) q)^2) +
    (W q s - W q t)*(L1 (W · s) q+L1 (W · t) q)) q := by
  intro q hq
  have dWs := hdQ ((hW.2.1 s hs).of_le (by norm_num)) hq
  have dWt := hdQ ((hW.2.1 t ht).of_le (by norm_num)) hq
  have dWsp : HasDerivAt (d1 (W · s)) (d2 (W · s) q) q :=
   hdQ ((hW.2.1 s hs).derivWithin (udQ) (by norm_num)) hq
  have dWtp : HasDerivAt (d1 (W · t)) (d2 (W · t) q) q :=
   hdQ ((hW.2.1 t ht).derivWithin (udQ) (by norm_num)) hq
  have hA : HasDerivAt (fun r=>W r s - W r t) (d1 (W · s) q - d1 (W · t) q) q := dWs.sub dWt
  have hB : HasDerivAt (fun r=>4*r*(d1 (W · s) r+d1 (W · t) r))
    (L1 (W · s) q+L1 (W · t) q) q :=
   (((hdI q).const_mul 4).mul (dWsp.add dWtp)).congr_deriv
    (by simp only [Pi.add_apply,id_eq,L1];ring)
  exact (hA.mul hB).congr_deriv (by ring)
 have i1 : IntervalIntegrable (fun q=>4*q*(d1 (W · s) q)^2) volume 0 1 :=
  ((coC.mul coI).mul (cWsp.pow 2)).intervalIntegrable_of_Icc z1
 have i2 : IntervalIntegrable (fun q=>4*q*(d1 (W · t) q)^2) volume 0 1 :=
  ((coC.mul coI).mul (cWtp.pow 2)).intervalIntegrable_of_Icc z1
 have i3 : IntervalIntegrable (fun q=>(W q s - W q t)*(L1 (W · s) q+L1 (W · t) q)) volume 0 1 :=
  ((cWs.sub cWt).mul cL).intervalIntegrable_of_Icc z1
 have hsub_i : IntervalIntegrable (fun q=>4*q*((d1 (W · s) q)^2 - (d1 (W · t) q)^2)) volume 0 1 := by
  have : (fun q=>4*q*((d1 (W · s) q)^2 - (d1 (W · t) q)^2)) =
    fun q=>4*q*(d1 (W · s) q)^2 - 4*q*(d1 (W · t) q)^2 := by ext q;ring
  rw [this];exact i1.sub i2
 have hftc := ftcI z1
  cP dP (hsub_i.add i3)
 rw [hbc s hs,hbc t ht] at hftc
 have hsplit : (∫ q in (0:ℝ)..1,(4*q*((d1 (W · s) q)^2 - (d1 (W · t) q)^2) +
   (W q s - W q t)*(L1 (W · s) q+L1 (W · t) q))) =
   (∫ q in (0:ℝ)..1,4*q*(d1 (W · s) q)^2) -
   (∫ q in (0:ℝ)..1,4*q*(d1 (W · t) q)^2) +
   ∫ q in (0:ℝ)..1,(W q s - W q t)*(L1 (W · s) q+L1 (W · t) q) := by
  rw [iAd hsub_i i3]
  congr 1
  have : (fun q=>4*q*((d1 (W · s) q)^2 - (d1 (W · t) q)^2)) =
    fun q=>4*q*(d1 (W · s) q)^2 - 4*q*(d1 (W · t) q)^2 := by ext q;ring
  rw [this,iSb i1 i2]
 rw [hsplit] at hftc
 linarith
theorem dHd {S t : ℝ} (ht : t ∈ Ioo 0 S) {W : ℝ → ℝ → ℝ}
  (hW : C21_1D (Ioo 0 S) (Ico 0 S) W) (hbc : ∀ s ∈ Ioo 0 S,d1 (W · s) 1=0) :
  HasDerivAt (fun s=>(1 / 2)*∫ q in (0:ℝ)..1,4*q*(d1 (W · s) q)^2)
   (-(∫ q in (0:ℝ)..1,deriv (W q) t*L1 (W · t) q)) t := by
 rw [hasDerivAt_iff_tendsto_slope]
 rw [Metric.tendsto_nhds]
 intro ε hε
 let δ0 : ℝ := min (t / 2) ((S - t) / 2)
 have hδ0 : 0 < δ0 := lt_min (hfP ht.1) (hfP (sbP.mpr ht.2))
 let K : Set ℝ := Icc (t - δ0) (t+δ0)
 have hKsub : K ⊆ Ioo 0 S := fun s hs=>by
  have h1 : δ0 ≤ t / 2 := mnL _ _
  have h2 : δ0 ≤ (S - t) / 2 := mnR _ _
  exact ⟨by linarith [hs.1,ht.1],by linarith [hs.2,ht.2]⟩
 have hKcomp : IsCompact (Q1 ×ˢ K) := iCp.prod iCp
 have cWt : CO (fun p : ℝ × ℝ=>deriv (W p.1) p.2) (Q1 ×ˢ K) :=
  hW.2.2.2.2.2.mono (pmR hKsub)
 have cL : CO (fun p : ℝ × ℝ=>L1 (W · p.2) p.1) (Q1 ×ˢ K) :=
  (coC.mul ((cF.continuousOn.mul hW.2.2.2.1).add hW.2.2.1)).mono
   (pmR hKsub)
 obtain ⟨ML,hML⟩ := hKcomp.exists_bound_of_continuousOn cL
 obtain ⟨MT,hMT⟩ := hKcomp.exists_bound_of_continuousOn cWt
 have hML0 : 0 ≤ ML := lTr (nNn _) (hML (0,t) ⟨⟨le_rfl,by norm_num⟩,by linarith,by linarith⟩)
 have hMT0 : 0 ≤ MT := lTr (nNn _) (hMT (0,t) ⟨⟨le_rfl,by norm_num⟩,by linarith,by linarith⟩)
 let M : ℝ := max ML MT+1
 have hM : 0 < M := by dsimp [M];linarith [lMl ML MT]
 have ucWt := hKcomp.uniformContinuousOn_of_continuous cWt
 have ucL := hKcomp.uniformContinuousOn_of_continuous cL
 rw [Metric.uniformContinuousOn_iff] at ucWt ucL
 obtain ⟨δ1,hδ1,huc1⟩ := ucWt (ε / (4*M)) (by positivity)
 obtain ⟨δ2,hδ2,huc2⟩ := ucL (ε / (4*M)) (by positivity)
 let δ : ℝ := min δ0 (min δ1 δ2)
 have hδ : 0 < δ := lt_min hδ0 (lt_min hδ1 hδ2)
 filter_upwards [nWl (Metric.ball_mem_nhds t hδ),smN] with s hs_ball hs_ne
 have hst : |s - t| < δ := by simpa [Metric.mem_ball,rDe] using hs_ball
 have hne : s - t ≠ 0 := sub_ne_zero.mpr hs_ne
 have hsK : s ∈ K := by
  have h1 : |s - t| < δ0 := lLl hst (mnL _ _)
  rw [abs_lt] at h1
  exact ⟨by linarith,by linarith⟩
 have hsI : s ∈ Ioo 0 S := hKsub hsK
 rw [slope_def_field,dDe hW hbc hsI ht]
 have hL_int : IntervalIntegrable (fun q=>deriv (W q) t*L1 (W · t) q) volume 0 1 := by
  have c1 : CO (fun q=>deriv (W q) t) Q1 :=
   cWt.comp (cId.prodMk cCn).continuousOn (fun _ hq=>⟨hq,by linarith,by linarith⟩)
  have c2 : CO (fun q=>L1 (W · t) q) Q1 :=
   cL.comp (cId.prodMk cCn).continuousOn (fun _ hq=>⟨hq,by linarith,by linarith⟩)
  exact (c1.mul c2).intervalIntegrable_of_Icc z1
 have hS_int : IntervalIntegrable (fun q=>(W q s - W q t)*(L1 (W · s) q+L1 (W · t) q)) volume 0 1 := by
  have c1 : CO (fun q=>W q s - W q t) Q1 :=
   ((hW.2.1 s hsI).continuousOn).sub ((hW.2.1 t ht).continuousOn)
  have c2 : CO (fun q=>L1 (W · s) q+L1 (W · t) q) Q1 :=
   ((slQ cL (hsK))).add
   (cL.comp (cId.prodMk cCn).continuousOn (fun _ hq=>⟨hq,by linarith,by linarith⟩))
  exact (c1.mul c2).intervalIntegrable_of_Icc z1
 have heq : (-(1 / 2)*∫ q in (0:ℝ)..1,(W q s - W q t)*(L1 (W · s) q+L1 (W · t) q)) / (s - t) -
   -(∫ q in (0:ℝ)..1,deriv (W q) t*L1 (W · t) q) =
   ∫ q in (0:ℝ)..1,(deriv (W q) t*L1 (W · t) q -
    (1 / 2)*((W q s - W q t) / (s - t))*(L1 (W · s) q+L1 (W · t) q)) := by
  have hsimp : (fun q=>deriv (W q) t*L1 (W · t) q -
    (1 / 2)*((W q s - W q t) / (s - t))*(L1 (W · s) q+L1 (W · t) q)) =
    fun q=>deriv (W q) t*L1 (W · t) q -
     ((1 / 2) / (s - t))*((W q s - W q t)*(L1 (W · s) q+L1 (W · t) q)) := by
   ext q;ring
  rw [hsimp,iSb hL_int (hS_int.const_mul _),
   iCm]
  ring
 rw [rDe,heq]
 have hpt : ∀ q ∈ Q1,
   |deriv (W q) t*L1 (W · t) q -
    (1 / 2)*((W q s - W q t) / (s - t))*(L1 (W · s) q+L1 (W · t) q)| ≤ ε / 2 := by
  intro q hq
  have hMVT : ∃ ξ ∈ K,|ξ - t| < δ ∧ (W q s - W q t) / (s - t)=deriv (W q) ξ := by
   rcases lt_or_gt_of_ne hs_ne with hlt | hgt
   · have hsub : Icc s t ⊆ Ioo 0 S := fun r hr=>hKsub ⟨lTr hsK.1 hr.1,lTr hr.2 (by linarith)⟩
     obtain ⟨ξ,hξ,hder⟩ := exists_deriv_eq_slope (W q) hlt
      (((hW.2.2.2.2.1 q hq).mono hsub).continuousOn)
      (fun r hr=>(((hW.2.2.2.2.1 q hq).contDiffAt (ioO.mem_nhds (hsub (iicC hr)))).differentiableAt (by norm_num)).differentiableWithinAt)
     refine ⟨ξ,⟨lTr hsK.1 hξ.1.le,lTr hξ.2.le (by linarith)⟩,?_,?_⟩
     · rw [abs_lt];rw [abs_lt] at hst;exact ⟨by linarith [hξ.1],by linarith [hξ.2]⟩
     · rw [hder];field_simp;ring
   · have hsub : Icc t s ⊆ Ioo 0 S := fun r hr=>hKsub ⟨lTr (by linarith) hr.1,lTr hr.2 hsK.2⟩
     obtain ⟨ξ,hξ,hder⟩ := exists_deriv_eq_slope (W q) hgt
      (((hW.2.2.2.2.1 q hq).mono hsub).continuousOn)
      (fun r hr=>(((hW.2.2.2.2.1 q hq).contDiffAt (ioO.mem_nhds (hsub (iicC hr)))).differentiableAt (by norm_num)).differentiableWithinAt)
     refine ⟨ξ,⟨lTr (by linarith) hξ.1.le,lTr hξ.2.le hsK.2⟩,?_,?_⟩
     · rw [abs_lt];rw [abs_lt] at hst;exact ⟨by linarith [hξ.1],by linarith [hξ.2]⟩
     · exact hder.symm
  obtain ⟨ξ,hξK,hξt,hslope⟩ := hMVT
  rw [hslope]
  have htK : t ∈ K := ⟨by linarith,by linarith⟩
  have hd1 : |deriv (W q) t - deriv (W q) ξ| < ε / (4*M) := by
   have hdist : dist (q,t) (q,ξ) < δ1 := by
    rw [Prod.dist_eq,dist_self,rDe,max_eq_right (aNn _),abs_sub_comm]
    exact lLl hξt ((mnR _ _).trans (mnL _ _))
   simpa [rDe] using huc1 (q,t) ⟨hq,htK⟩ (q,ξ) ⟨hq,hξK⟩ hdist
  have hd2 : |L1 (W · t) q - L1 (W · s) q| < ε / (4*M) := by
   have hdist : dist (q,t) (q,s) < δ2 := by
    rw [Prod.dist_eq,dist_self,rDe,max_eq_right (aNn _),abs_sub_comm]
    exact lLl hst ((mnR _ _).trans (mnR _ _))
   simpa [rDe] using huc2 (q,t) ⟨hq,htK⟩ (q,s) ⟨hq,hsK⟩ hdist
  have hB1 : |L1 (W · s) q+L1 (W · t) q| ≤ 2*M := by
   have b1 : |L1 (W · s) q| ≤ ML := by simpa [rNa] using hML (q,s) ⟨hq,hsK⟩
   have b2 : |L1 (W · t) q| ≤ ML := by simpa [rNa] using hML (q,t) ⟨hq,htK⟩
   have hm : ML ≤ M := by dsimp [M];linarith [lMl ML MT]
   calc |L1 (W · s) q+L1 (W · t) q|
         ≤ |L1 (W · s) q|+|L1 (W · t) q| := aAl _ _
        _ ≤ 2*M := by linarith
  have hB2 : |deriv (W q) ξ| ≤ M := by
   have b : |deriv (W q) ξ| ≤ MT := by simpa [rNa] using hMT (q,ξ) ⟨hq,hξK⟩
   have hm : MT ≤ M := by dsimp [M];linarith [lMr ML MT]
   linarith
  have hid : deriv (W q) t*L1 (W · t) q - (1 / 2)*deriv (W q) ξ*(L1 (W · s) q+L1 (W · t) q) =
    (1 / 2)*(deriv (W q) t - deriv (W q) ξ)*(L1 (W · s) q+L1 (W · t) q) +
    (1 / 2)*deriv (W q) t*(L1 (W · t) q - L1 (W · s) q) := by ring
  have hB2' : |deriv (W q) t| ≤ M := by
   have b : |deriv (W q) t| ≤ MT := by simpa [rNa] using hMT (q,t) ⟨hq,htK⟩
   have hm : MT ≤ M := by dsimp [M];linarith [lMr ML MT]
   linarith
  rw [hid]
  have t1 : |(1 / 2)*(deriv (W q) t - deriv (W q) ξ)*(L1 (W · s) q+L1 (W · t) q)| ≤ ε / 4 := by
   rw [aM,aM,aOp (by norm_num : (0:ℝ) < 1 / 2)]
   have hmul := mLm hd1.le hB1 (aNn _) (by positivity)
   have heqM : (1 / 2)*(ε / (4*M)*(2*M))=ε / 4 := by field_simp
   linarith
  have t2 : |(1 / 2)*deriv (W q) t*(L1 (W · t) q - L1 (W · s) q)| ≤ ε / 8 := by
   rw [aM,aM,aOp (by norm_num : (0:ℝ) < 1 / 2)]
   have hmul := mLm hB2' hd2.le (aNn _) hM.le
   have heqM : (1 / 2)*(M*(ε / (4*M)))=ε / 8 := by field_simp;ring
   linarith
  calc |(1 / 2)*(deriv (W q) t - deriv (W q) ξ)*(L1 (W · s) q+L1 (W · t) q) +
         (1 / 2)*deriv (W q) t*(L1 (W · t) q - L1 (W · s) q)|
        ≤ |(1 / 2)*(deriv (W q) t - deriv (W q) ξ)*(L1 (W · s) q+L1 (W · t) q)| +
         |(1 / 2)*deriv (W q) t*(L1 (W · t) q - L1 (W · s) q)| := aAl _ _
       _ ≤ ε / 4+ε / 8 := aLa t1 t2
       _ ≤ ε / 2 := by linarith
 have habs_int : |∫ q in (0:ℝ)..1,(deriv (W q) t*L1 (W · t) q -
   (1 / 2)*((W q s - W q t) / (s - t))*(L1 (W · s) q+L1 (W · t) q))| ≤ ε / 2 := by
  have hnorm := nIc (a := (0:ℝ)) (b := 1)
   (C := ε / 2) (fun q hq=>by
    have hq' : q ∈ Q1 := by
     have : q ∈ Ioc (0:ℝ) 1 := by simpa [uIoc_of_le z1] using hq
     exact ⟨this.1.le,this.2⟩
    rw [rNa];exact hpt q hq')
  simpa [rNa] using hnorm
 linarith
theorem gCn {y : ℝ → ℝ} {a b C K : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
  (hyc : CO y (Icc a b))
  (hyd : ∀ t ∈ Ioo a b,∃ r ≤ C*y t+K,HasDerivAt y r t) :
  ∀ t ∈ Icc a b,y t ≤ (y a+|K| * (b - a))*exp (C*(t - a)) := by
 intro t ht
 let F (s : ℝ) := exp (-C*(s - a))*y s - |K| * (s - a)
 have hFc : CO F (Icc a b) :=
  ((coExp.comp (cCn.mul (cId.sub cCn))).continuousOn.mul hyc).sub
   (coC.mul (coI.sub coC))
 have hanti : AntitoneOn F (Icc a b) := by
  apply aoDn (cvI a b) hFc
  · intro s hs
    rw [inI] at hs
    obtain ⟨r,_,hr⟩ := hyd s hs
    have h1 := ((((hdI s).sub_const a).const_mul (-C)).exp).mul hr
    have h2 := ((hdI s).sub_const a).const_mul |K|
    exact (h1.sub h2).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [inI] at hs
    obtain ⟨r,hle,hr⟩ := hyd s hs
    have h1 := ((((hdI s).sub_const a).const_mul (-C)).exp).mul hr
    have h2 := ((hdI s).sub_const a).const_mul |K|
    have hF : HasDerivAt F _ s := h1.sub h2
    change deriv F s ≤ 0
    rw [hF.deriv]
    have hexp_pos : 0 < exp (-C*(s - a)) := eP _
    have hexp_le1 : exp (-C*(s - a)) ≤ 1 :=
     eLo.mpr (by nlinarith [hs.1,hC])
    have hK_le : K ≤ |K| := le_abs_self K
    have hmul : exp (-C*(s - a))*(r - C*y s) ≤ exp (-C*(s - a))*K :=
     mNl (by linarith) hexp_pos.le
    have hKmul : exp (-C*(s - a))*K ≤ |K| := by
     calc exp (-C*(s - a))*K
           ≤ exp (-C*(s - a))*|K| := mNl hK_le hexp_pos.le
          _ ≤ 1*|K| := mNr hexp_le1 (aNn K)
          _ = |K| := oM _
    simp only [id_eq,mO]
    linarith
 have h := hanti ⟨le_rfl,hab⟩ ht ht.1
 dsimp only [F] at h
 simp only [sS,mZ,Real.exp_zero,oM,sZ] at h
 have h1 : exp (-C*(t - a))*y t ≤ y a+|K| * (b - a) := by
  have : |K| * (t - a) ≤ |K| * (b - a) := mNl (by linarith [ht.2]) (aNn K)
  linarith
 have h2 := mNr h1 (eP (C*(t - a))).le
 have hexp_inv : exp (-C*(t - a))*y t*exp (C*(t - a))=y t := by
  have : exp (-C*(t - a))*exp (C*(t - a))=1 := by
   rw [← eAd];simp
  linear_combination y t*this
 linarith
theorem gVr {y g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
  (hyc : CO y (Icc a b)) (hgc : CO g (Icc a b))
  (hyd : ∀ t ∈ Ioo a b,∃ r ≤ g t*y t,HasDerivAt y r t) :
  ∀ t ∈ Icc a b,y t ≤ y a*exp (∫ s in a..t,g s) := by
 intro t ht
 let G (s : ℝ) := ∫ x in a..s,g x
 have hG_int : ∀ x ∈ Icc a b,∀ z ∈ Icc a b,IntervalIntegrable g volume x z := fun x hx z hz =>
  (hgc.intervalIntegrable_of_Icc hab).mono_set
   (uSu (by simpa [uOl hab] using hx) (by simpa [uOl hab] using hz))
 have cG : CO G (Icc a b) := by
  have h1 := cPi' (μ := volume) (a := a) (b₁ := a) (b₂ := b)
   (hgc.intervalIntegrable_of_Icc hab) (by simp)
  simpa [uOl hab] using h1
 let F (s : ℝ) := exp (-G s)*y s
 have hFc : CO F (Icc a b) :=
  (coExp.comp_continuousOn cG.neg).mul hyc
 have hanti : AntitoneOn F (Icc a b) := by
  apply aoDn (cvI a b) hFc
  · intro s hs
    rw [inI] at hs
    obtain ⟨r,_,hr⟩ := hyd s hs
    have nh : Icc a b ∈ 𝓝 s := iCn hs.1 hs.2
    have dG : HasDerivAt G (g s) s := iHdR
     (hG_int a ⟨le_rfl,hab⟩ s (iicC hs))
     ((hgc.mono iicC).stronglyMeasurableAtFilter ioO s hs)
     (hgc.continuousAt nh)
    exact (dG.neg.exp.mul hr).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [inI] at hs
    obtain ⟨r,hle,hr⟩ := hyd s hs
    have nh : Icc a b ∈ 𝓝 s := iCn hs.1 hs.2
    have dG : HasDerivAt G (g s) s := iHdR
     (hG_int a ⟨le_rfl,hab⟩ s (iicC hs))
     ((hgc.mono iicC).stronglyMeasurableAtFilter ioO s hs)
     (hgc.continuousAt nh)
    have hF : HasDerivAt F _ s := dG.neg.exp.mul hr
    change deriv F s ≤ 0
    rw [hF.deriv]
    simp only [Pi.neg_apply]
    have hexp_pos : 0 < exp (-G s) := eP _
    nlinarith [mNl hle hexp_pos.le]
 have h := hanti ⟨le_rfl,hab⟩ ht ht.1
 dsimp only [F,G] at h
 simp only [iSm,neg_zero,Real.exp_zero,oM] at h
 have h2 := mNr h (eP (∫ s in a..t,g s)).le
 have hexp_inv : exp (-(∫ s in a..t,g s))*y t*exp (∫ s in a..t,g s)=y t := by
  have : exp (-(∫ s in a..t,g s))*exp (∫ s in a..t,g s)=1 := by
   rw [← eAd];simp
  linear_combination y t*this
 linarith
end
end SogaRadial
namespace SogaBridge
open MeasureTheory Set Filter Topology ComplexConjugate
open scoped InnerProductSpace ENNReal
open ResolventHeat DiskOperator SogaRadial
noncomputable section
section AbstractNorms
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem isSelfAdjoint_gen_aux (T : E →L[ℂ] E) {t : ℝ} : IsSelfAdjoint (gen T t) :=
 IsSelfAdjoint.cfc
theorem gen_mul_self_mul_gen_aux (T : E →L[ℂ] E) (hT : IsSelfAdjoint T) {t : ℝ} (ht : 0 < t) :
  gen T t*T*gen T t=cfc (fun μ=>heatSym t μ*genSym t μ) T := by
 have h1 : gen T t*T=heat T t := (hEgma T hT ht).symm
 rw [h1,heat,gen,← cfc_mul (heatSym t) (genSym t) T
  (hsCt ht).continuousOn (gsCt ht).continuousOn]
theorem norm_gen_mul_star_le_aux (K : E →L[ℂ] E) {t : ℝ} (ht : 0 < t) :
  ‖gen (star K*K) t*star K‖ ≤ 1 / √t := by
 set T := star K*K
 have hT : IsSelfAdjoint T := IsSelfAdjoint.star_mul_self K
 have hstar : star (gen T t*star K)=K*gen T t := by
  rw [star_mul,star_star,(isSelfAdjoint_gen_aux T).star_eq]
 have hsq : ‖gen T t*star K‖^2=‖(gen T t*star K)*star (gen T t*star K)‖ := by
  rw [CStarRing.norm_self_mul_star,sq]
 have hprod : (gen T t*star K)*star (gen T t*star K)=gen T t*T*gen T t := by
  rw [hstar]
  simp only [T,mAs]
 have hle : ‖gen T t*T*gen T t‖ ≤ 1 / t := by
  rw [gen_mul_self_mul_gen_aux T hT ht]
  refine norm_cfc_le (by positivity) (fun μ _=>?_)
  rw [rNa,aM]
  calc |heatSym t μ| * |genSym t μ|
        ≤ 1*(1 / t) := mLm (abs_heatSym_le_one ht.le μ) (abs_genSym_le ht μ) (aNn _) zL1
       _ = 1 / t := oM _
 rw [hprod] at hsq
 have hsq_le : ‖gen T t*star K‖^2 ≤ (1 / √t)^2 := by
  rw [div_pow,one_pow,sqS ht.le]
  linarith
 have hrhs : 0 ≤ 1 / √t := by positivity
 calc ‖gen T t*star K‖=√(‖gen T t*star K‖^2) := (sSq (nNn _)).symm
      _ ≤ √((1 / √t)^2) := sLs hsq_le
      _ = 1 / √t := sSq hrhs
theorem norm_mul_gen_le_aux (K : E →L[ℂ] E) {t : ℝ} (ht : 0 < t) :
  ‖K*gen (star K*K) t‖ ≤ 1 / √t := by
 set T := star K*K
 have hstar : star (K*gen T t)=gen T t*star K := by
  rw [star_mul,(isSelfAdjoint_gen_aux T).star_eq]
 have hsq1 : ‖K*gen T t‖^2=‖star (K*gen T t)*(K*gen T t)‖ := by
  rw [CStarRing.norm_star_mul_self,sq]
 have hsq2 : ‖gen T t*star K‖^2=‖(gen T t*star K)*star (gen T t*star K)‖ := by
  rw [CStarRing.norm_self_mul_star,sq]
 have hprod : star (K*gen T t)*(K*gen T t)=(gen T t*star K)*star (gen T t*star K) := by
  rw [hstar,star_mul,star_star,(isSelfAdjoint_gen_aux T).star_eq]
 have heq : ‖K*gen T t‖=‖gen T t*star K‖ := by
  calc ‖K*gen T t‖=√(‖K*gen T t‖^2) := (sSq (nNn _)).symm
       _ = √(‖gen T t*star K‖^2) := by rw [hsq1,hprod,← hsq2]
       _ = ‖gen T t*star K‖ := sSq (nNn _)
 rw [heq]
 exact norm_gen_mul_star_le_aux K ht
end AbstractNorms
theorem ngBs {t : ℝ} (ht : 0 < t) : ‖gen S t*star B‖ ≤ 1 / √t :=
 norm_gen_mul_star_le_aux B ht
theorem nBgl {t : ℝ} (ht : 0 < t) : ‖B*gen S t‖ ≤ 1 / √t :=
 norm_mul_gen_le_aux B ht
theorem mloR {f : ℝ → ℝ} (hf : CO f Q1) :
  MemLp (fun q : ℝ=>((f q : ℝ) : ℂ)) 2 μq := by
 obtain ⟨M,hM⟩ := iCp.exists_bound_of_continuousOn hf
 have hmeas : AEStronglyMeasurable (fun q : ℝ=>((f q : ℝ) : ℂ)) μq :=
  (Complex.continuous_ofReal.comp_continuousOn hf).aestronglyMeasurable measurableSet_Icc
   |>.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
 refine MemLp.of_bound hmeas M ?_
 filter_upwards [aRm mIc] with q hq
 simpa [Complex.norm_real] using hM q ⟨hq.1.le,hq.2⟩
def oR (f : ℝ → ℝ) (hf : CO f Q1) : H :=
 (mloR hf).toLp _
theorem oRae {f : ℝ → ℝ} (hf : CO f Q1) :
  (oR f hf : ℝ → ℂ) =ᵐ[μq] fun q=>((f q : ℝ) : ℂ) :=
 (mloR hf).coeFn_toLp
theorem oRc {f g : ℝ → ℝ} (hf : CO f Q1) (hg : CO g Q1)
  (heq : ∀ q ∈ Ioc (0:ℝ) 1,f q=g q) : oR f hf=oR g hg := by
 apply Lp.ext
 filter_upwards [oRae hf,oRae hg,aRm mIc] with q h1 h2 hq
 rw [h1,h2,heq q hq]
theorem oRa {f g : ℝ → ℝ} (hf : CO f Q1) (hg : CO g Q1) :
  oR (fun q=>f q+g q) (hf.add hg)=oR f hf+oR g hg := by
 apply Lp.ext
 filter_upwards [oRae (f := fun q=>f q+g q) (hf.add hg),oRae hf,oRae hg,
  Lp.coeFn_add (oR f hf) (oR g hg)] with q hfg hf' hg' hadd
 rw [hadd,Pi.add_apply,hfg,hf',hg',Complex.ofReal_add]
theorem oRs {f g : ℝ → ℝ} (hf : CO f Q1) (hg : CO g Q1) :
  oR (fun q=>f q - g q) (hf.sub hg)=oR f hf - oR g hg := by
 apply Lp.ext
 filter_upwards [oRae (f := fun q=>f q - g q) (hf.sub hg),oRae hf,oRae hg,
  Lp.coeFn_sub (oR f hf) (oR g hg)] with q hfg hf' hg' hsub
 rw [hsub,Pi.sub_apply,hfg,hf',hg',Complex.ofReal_sub]
theorem oRm (c : ℝ) {f : ℝ → ℝ} (hf : CO f Q1) :
  oR (fun q=>c*f q) (coC.mul hf)=(c : ℂ) • oR f hf := by
 apply Lp.ext
 filter_upwards [oRae (f := fun q=>c*f q) (coC.mul hf),oRae hf,
  Lp.coeFn_smul (c : ℂ) (oR f hf)] with q hcf hf' hsm
 rw [hsm,Pi.smul_apply,sEm,hcf,hf',Complex.ofReal_mul]
theorem oRk (c : ℝ) :
  oR (fun _=>c) coC=(c : ℂ) • one := by
 apply Lp.ext
 filter_upwards [oRae (f := fun _=>c) coC,one_ae,
  Lp.coeFn_smul (c : ℂ) one] with q hc h1 hsm
 rw [hsm,Pi.smul_apply,sEm,hc,h1,mO]
theorem integral_μq_eq_interval {f : ℝ → ℝ} :
  ∫ q,f q ∂μq=∫ q in (0:ℝ)..1,f q := by
 rw [iOl z1]
theorem noR {f : ℝ → ℝ} (hf : CO f Q1) :
  ‖oR f hf‖^2=∫ q in (0:ℝ)..1,f q^2 := by
 have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (oR f hf)
 have h1 : ⟪oR f hf,oR f hf⟫_ℂ=((∫ q in (0:ℝ)..1,f q^2 : ℝ) : ℂ) := by
  rw [L2.inner_def]
  have hae : (fun q=>⟪(oR f hf : ℝ → ℂ) q,(oR f hf : ℝ → ℂ) q⟫_ℂ) =ᵐ[μq]
    fun q=>((f q^2 : ℝ) : ℂ) := by
   filter_upwards [oRae hf] with q hq
   rw [hq,RCLike.inner_apply,Complex.conj_ofReal,← Complex.ofReal_mul,sq]
  rw [iCa2 hae]
  exact integral_ofReal.trans (cAg Complex.ofReal integral_μq_eq_interval)
 rw [h1] at h
 exact Complex.ofReal_inj.mp (by simpa using h.symm)
theorem iooR {f : ℝ → ℝ} (hf : CO f Q1) :
  ⟪one,oR f hf⟫_ℂ=((∫ q in (0:ℝ)..1,f q : ℝ) : ℂ) := by
 rw [inner_one,iCa2 (oRae hf)]
 exact integral_ofReal.trans (cAg Complex.ofReal integral_μq_eq_interval)
theorem PoRB {f : ℝ → ℝ} (hf : CD ℝ 1 f Q1) :
  let cf' : CO (fun q=>-2*√q*d1 f q) Q1 :=
   (coC.mul coSq.continuousOn).mul
    ((show CD ℝ 0 (d1 f) Q1 from
     hf.derivWithin (udQ) (by norm_num)).continuousOn)
  P (oR f hf.continuousOn)=star B (oR (fun q=>-2*√q*d1 f q) cf') := by
 intro cf'
 have hcf' : CO (d1 f) Q1 :=
  (show CD ℝ 0 (d1 f) Q1 from
   hf.derivWithin (udQ) (by norm_num)).continuousOn
 have hstarB : star B=P*ContinuousLinearMap.adjoint A := by
  rw [B,star_mul,isaP.star_eq,ContinuousLinearMap.star_eq_adjoint]
 rw [hstarB]
 show P (oR f hf.continuousOn)=P (ContinuousLinearMap.adjoint A (oR (fun q=>-2*√q*d1 f q) cf'))
 have hadj : ContinuousLinearMap.adjoint A (oR (fun q=>-2*√q*d1 f q) cf') =
   oR (fun q=>f q - f 1) (hf.continuousOn.sub coC) := by
  apply Lp.ext
  filter_upwards [adjoint_A_ae (oR (fun q=>-2*√q*d1 f q) cf'),
   oRae (f := fun q=>f q - f 1) (hf.continuousOn.sub coC),
   aRm mIc] with p hp h2 hp01
  rw [hp,h2,adjFun]
  have hcongr : (fun s=>((wt s : ℝ) : ℂ)*(oR (fun q=>-2*√q*d1 f q) cf' : ℝ → ℂ) s) =ᵐ[μq.restrict (Ici p)]
    fun s=>((-d1 f s : ℝ) : ℂ) := by
   filter_upwards [ae_restrict_of_ae (oRae cf'),
    aRm measurableSet_Ici,
    ae_restrict_of_ae (aRm mIc)] with s hs hsp hs01
   rw [hs,← Complex.ofReal_mul]
   congr 1
   have hsq : √s ≠ 0 := (sP.mpr hs01.1).ne'
   unfold wt
   field_simp
  rw [iCa2 hcongr]
  rw [show (∫ s in Ici p,((-d1 f s : ℝ) : ℂ) ∂μq)=((∫ s in Ici p,(-d1 f s) ∂μq : ℝ) : ℂ) from integral_ofReal]
  congr 1
  have hrest : μq.restrict (Ici p)=volume.restrict (Ioc p 1) := by
   rw [mRr measurableSet_Ici]
   have hset : Ici p ∩ Ioc (0:ℝ) 1=Icc p 1 := by
    ext s;simp only [mem_inter_iff,mem_Ici,mem_Ioc,mem_Icc]
    exact ⟨fun ⟨h1,_,h3⟩=>⟨h1,h3⟩,fun ⟨h1,h2⟩=>⟨h1,hp01.1.trans_le h1,h2⟩⟩
   rw [hset]
   exact mRc Ioc_ae_eq_Icc.symm
  rw [hrest,← iOl hp01.2,iNg]
  have hsubp : Icc p 1 ⊆ Q1 := fun s hs=>⟨hp01.1.le.trans hs.1,hs.2⟩
  have hftc := ftcI hp01.2
   (hf.continuousOn.mono hsubp)
   (fun s hs=>hdQ hf ⟨hp01.1.trans hs.1,hs.2⟩)
   ((hcf'.mono hsubp).intervalIntegrable_of_Icc hp01.2)
  linarith
 rw [hadj,oRs hf.continuousOn coC,map_sub,oRk,map_smul,P_one,
  smul_zero,sZ]
theorem SoRL {W : ℝ → ℝ} (hW : CD ℝ 2 W Q1) (hbc : d1 W 1=0) :
  let cW1 : CO (d1 W) Q1 :=
   (show CD ℝ 1 (d1 W) Q1 from
    hW.derivWithin (udQ) (by norm_num)).continuousOn
  let cW2 : CO (d2 W) Q1 :=
   (show CD ℝ 0 (d2 W) Q1 from
    (show CD ℝ 1 (d1 W) Q1 from
     hW.derivWithin (udQ) (by norm_num)).derivWithin
     (udQ) (by norm_num)).continuousOn
  let cL : CO (fun q=>-L1 W q) Q1 :=
   (coC.mul ((coI.mul cW2).add cW1)).neg
  S (oR (fun q=>-L1 W q) cL)=P (oR W hW.continuousOn) := by
 intro cW1 cW2 cL
 have hW1 : CD ℝ 1 W Q1 := hW.of_le (by norm_num)
 have hWd1 : CD ℝ 1 (d1 W) Q1 :=
  hW.derivWithin (udQ) (by norm_num)
 have hftc_s : ∀ s ∈ Q1,(∫ x in (0:ℝ)..s,(-L1 W x))=-4*s*d1 W s := by
  intro s hs
  have hsub : Icc 0 s ⊆ Q1 := fun x hx=>⟨hx.1,hx.2.trans hs.2⟩
  have hder : ∀ x ∈ Ioo 0 s,HasDerivAt (fun r=>-4*r*d1 W r) (-L1 W x) x := by
   intro x hx
   have hxQo : x ∈ Qo := ⟨hx.1,hx.2.trans_le hs.2⟩
   exact (((hdI x).const_mul (-4)).mul (hdQ hWd1 hxQo)).congr_deriv
    (by simp only [id_eq,L1,d2,d1];ring)
  have hftc := ftcI hs.1
   (((coC.mul coI).mul cW1).mono hsub)
   hder ((cL.mono hsub).intervalIntegrable_of_Icc hs.1)
  simpa using hftc
 have hmean0 : P (oR (fun q=>-L1 W q) cL)=oR (fun q=>-L1 W q) cL := by
  rw [P_apply,iooR,hftc_s 1 ⟨by norm_num,le_rfl⟩,hbc]
  simp
 have cf' : CO (fun q=>-2*√q*d1 W q) Q1 :=
  (coC.mul coSq.continuousOn).mul cW1
 have hB : B (oR (fun q=>-L1 W q) cL)=oR (fun q=>-2*√q*d1 W q) cf' := by
  show A (P (oR (fun q=>-L1 W q) cL))=_
  rw [hmean0]
  apply Lp.ext
  filter_upwards [A_ae (oR (fun q=>-L1 W q) cL),oRae cf',
   aRm mIc] with s hs h2 hs01
  rw [hs,h2]
  have hrest : μq.restrict (Ioc (0:ℝ) s)=volume.restrict (Ioc (0:ℝ) s) := by
   rw [mRr mIc,inter_eq_left.mpr (Ioc_subset_Ioc_right hs01.2)]
  have hcongr : ∫ x in Ioc (0:ℝ) s,(oR (fun q=>-L1 W q) cL : ℝ → ℂ) x ∂μq =
    ((∫ x in (0:ℝ)..s,(-L1 W x) : ℝ) : ℂ) := by
   calc ∫ x in Ioc (0:ℝ) s,(oR (fun q=>-L1 W q) cL : ℝ → ℂ) x ∂μq
        =∫ x in Ioc (0:ℝ) s,((-L1 W x : ℝ) : ℂ) ∂μq :=
          iCa2 (ae_restrict_of_ae (oRae cL))
        _ = ((∫ x in Ioc (0:ℝ) s,(-L1 W x) ∂μq : ℝ) : ℂ) := integral_ofReal
        _ = ((∫ x in (0:ℝ)..s,(-L1 W x) : ℝ) : ℂ) := by
          congr 1;rw [hrest,← iOl hs01.1.le]
  rw [hcongr,hftc_s s ⟨hs01.1.le,hs01.2⟩,← Complex.ofReal_mul]
  congr 1
  have hsq : √s ≠ 0 := (sP.mpr hs01.1).ne'
  have hsr : √s^2=s := sqS hs01.1.le
  unfold wt
  field_simp
  rw [hsr]
  ring
 show star B (B (oR (fun q=>-L1 W q) cL))=_
 rw [hB]
 exact (PoRB hW1).symm
theorem sqdL {W : ℝ → ℝ} (hW : CD ℝ 2 W Q1)
  {q : ℝ} (hq : q ∈ Q1) :
  |√q*d1 W q| ≤ (1 / 4)*√(∫ x in (0:ℝ)..1,L1 W x^2) := by
 have cW1 : CO (d1 W) Q1 :=
  (show CD ℝ 1 (d1 W) Q1 from
   hW.derivWithin (udQ) (by norm_num)).continuousOn
 have cW2 : CO (d2 W) Q1 :=
  (show CD ℝ 0 (d2 W) Q1 from
   (show CD ℝ 1 (d1 W) Q1 from
    hW.derivWithin (udQ) (by norm_num)).derivWithin
    (udQ) (by norm_num)).continuousOn
 have cL : CO (L1 W) Q1 :=
  coC.mul ((coI.mul cW2).add cW1)
 have hWd1 : CD ℝ 1 (d1 W) Q1 :=
  hW.derivWithin (udQ) (by norm_num)
 have hftc : (∫ x in (0:ℝ)..q,L1 W x)=4*q*d1 W q := by
  have hsub : Icc 0 q ⊆ Q1 := fun x hx=>⟨hx.1,hx.2.trans hq.2⟩
  have hder : ∀ x ∈ Ioo 0 q,HasDerivAt (fun r=>4*r*d1 W r) (L1 W x) x := by
   intro x hx
   have hxQo : x ∈ Qo := ⟨hx.1,hx.2.trans_le hq.2⟩
   exact (((hdI x).const_mul 4).mul (hdQ hWd1 hxQo)).congr_deriv
    (by simp only [id_eq,L1,d2,d1];ring)
  have h := ftcI hq.1
   (((coC.mul coI).mul cW1).mono hsub)
   hder ((cL.mono hsub).intervalIntegrable_of_Icc hq.1)
  simpa using h
 rcases hq.1.eq_or_lt with hq0 | hqp
 · subst hq0;simp
 have hsub : Icc 0 q ⊆ Q1 := fun x hx=>⟨hx.1,hx.2.trans hq.2⟩
 have hcs := imsL hq.1 (g := fun _=>(1:ℝ)) (h := L1 W)
  coC (cL.mono hsub)
 simp only [oM,one_pow,iCt,sEm,mO,sZ] at hcs
 rw [hftc] at hcs
 have hle : (∫ x in (0:ℝ)..q,L1 W x^2) ≤ ∫ x in (0:ℝ)..1,L1 W x^2 := by
  have hint : IntervalIntegrable (fun x=>L1 W x^2) volume 0 1 :=
   (cL.pow 2).intervalIntegrable_of_Icc z1
  have hqU : q ∈ uIcc (0:ℝ) 1 := by rw [uOl z1];exact hq
  have hsplit := iAa
   (hint.mono_set (uSu lMu hqU))
   (hint.mono_set (uSu hqU rMu))
  have hnn : 0 ≤ ∫ x in q..1,L1 W x^2 := iNn hq.2 (fun _ _=>sqN _)
  linarith
 have hsq_le : (4*q*d1 W q)^2 ≤ q*∫ x in (0:ℝ)..1,L1 W x^2 :=
  hcs.trans (mNl hle hq.1)
 have hcancel : 16*(√q*d1 W q)^2 ≤ ∫ x in (0:ℝ)..1,L1 W x^2 := by
  have hsr : √q^2=q := sqS hq.1
  have heq : (4*q*d1 W q)^2=q*(16*(√q*d1 W q)^2) := by
   calc (4*q*d1 W q)^2=16*q^2*d1 W q^2 := by ring
        _ = q*(16*(q*d1 W q^2)) := by ring
        _ = q*(16*(√q^2*d1 W q^2)) := by rw [hsr]
        _ = q*(16*(√q*d1 W q)^2) := by ring
  rw [heq] at hsq_le
  exact le_of_mul_le_mul_left hsq_le hqp
 have hnn : 0 ≤ ∫ x in (0:ℝ)..1,L1 W x^2 :=
  iNn (by norm_num) (fun _ _=>sqN _)
 have hsq2 : |√q*d1 W q|^2 ≤ ((1 / 4)*√(∫ x in (0:ℝ)..1,L1 W x^2))^2 := by
  rw [sqA]
  have hr : ((1 / 4)*√(∫ x in (0:ℝ)..1,L1 W x^2))^2=(1 / 16)*∫ x in (0:ℝ)..1,L1 W x^2 := by
   rw [mP,sqS hnn];ring
  rw [hr]
  linarith
 have hrhs : 0 ≤ (1 / 4)*√(∫ x in (0:ℝ)..1,L1 W x^2) := by positivity
 calc |√q*d1 W q|=√(|√q*d1 W q|^2) := (sSq (aNn _)).symm
      _ ≤ √(((1 / 4)*√(∫ x in (0:ℝ)..1,L1 W x^2))^2) := sLs hsq2
      _ = (1 / 4)*√(∫ x in (0:ℝ)..1,L1 W x^2) := sSq hrhs
theorem abs_exp_sub_one_add_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
  |exp x - 1 - x| ≤ x^2 := by
 have h2 := Real.exp_bound (x := x) (n := 2) (by linarith [aNn x]) (by norm_num)
 simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.factorial_zero,Nat.factorial_one,
  pow_zero,pow_one,div_one,zA,Nat.cast_one,Nat.factorial_two] at h2
 have hsub : exp x - (1+x)=exp x - 1 - x := by ring
 rw [← hsub]
 calc |exp x - (1+x)| ≤ |x|^2*((2+1 : ℕ) / (2*2)) := by
        simpa using h2
      _ ≤ x^2 := by
        rw [sqA];norm_num;nlinarith [sqN x]
theorem abs_heatSym_slope_le {t s : ℝ} (ht : 0 < t) (hs : t / 2 < s) (hne : s ≠ t) (μ : ℝ) :
  |(s - t)⁻¹*(heatSym s μ - heatSym t μ)+genSym t μ| ≤ (80 / t^2)*|s - t| := by
 have hne' : s - t ≠ 0 := sub_ne_zero.mpr hne
 have hne_a : |s - t| ≠ 0 := abs_ne_zero.mpr hne'
 by_cases hμ : μ ≤ 0
 · simp only [heatSym,genSym,cNps hμ,sS,mZ,aZ,abs_zero]
   positivity
 · have hμp : 0 < μ := lNg hμ
   simp only [heatSym,genSym,cPos hμp]
   set r := -(s - t) / μ
   by_cases hr : |r| ≤ 1 / 2
   · have hexp_eq : (s - t)⁻¹*(exp (-s / μ) - exp (-t / μ))+exp (-t / μ) / μ =
       (s - t)⁻¹*exp (-t / μ)*(exp r - 1 - r) := by
      have hadd : exp (-s / μ)=exp (-t / μ)*exp r := by
       rw [← eAd];congr 1;dsimp [r];field_simp;ring
      rw [hadd];dsimp [r];field_simp;ring
     rw [hexp_eq,aM,aM,abs_inv,aOp (eP _)]
     have hquad : |exp r - 1 - r| ≤ (s - t)^2 / μ^2 := by
      have := abs_exp_sub_one_add_le hr
      have hr_sq : r^2=(s - t)^2 / μ^2 := by dsimp [r];ring
      linarith
     have hsq_r := exp_le_sq_ratio ht hμp
     have hstep : |s - t|⁻¹*exp (-t / μ)*|exp r - 1 - r| ≤
       |s - t|⁻¹*(2*μ^2 / t^2)*((s - t)^2 / μ^2) :=
      mLm (mNl hsq_r (by positivity)) hquad (aNn _) (by positivity)
     have hsimp : |s - t|⁻¹*(2*μ^2 / t^2)*((s - t)^2 / μ^2)=(2 / t^2)*|s - t| := by
      have ha : (s - t)^2=|s - t|^2 := (sqA _).symm
      rw [ha];field_simp
     have h2_80 : (2 / t^2)*|s - t| ≤ (80 / t^2)*|s - t| := by gcongr;norm_num
     linarith
   · push Not at hr
     have hμ_le : μ < 2*|s - t| := by
      dsimp [r] at hr
      rw [abs_div,abs_neg,aOp hμp,lt_div_iff₀ hμp] at hr
      linarith
     have ht2 : 0 < t / 2 := hfP ht
     have he_s : exp (-s / μ) ≤ 8*μ^2 / t^2 := by
      have h1 : exp (-s / μ) ≤ exp (-(t / 2) / μ) := rElE.mpr (by
       rw [neg_div,neg_div,neg_le_neg_iff]
       exact dNr hs.le hμp.le)
      have h2 := exp_le_sq_ratio ht2 hμp
      have h3 : 2*μ^2 / (t / 2)^2=8*μ^2 / t^2 := by field_simp;ring
      linarith
     have he_t : exp (-t / μ) ≤ 8*μ^2 / t^2 := by
      have h2 := exp_le_sq_ratio ht hμp
      have h3 : 2*μ^2 / t^2 ≤ 8*μ^2 / t^2 := by gcongr;norm_num
      linarith
     have htri : |(s - t)⁻¹*(exp (-s / μ) - exp (-t / μ))+exp (-t / μ) / μ| ≤
       |s - t|⁻¹*(exp (-s / μ)+exp (-t / μ))+exp (-t / μ) / μ := by
      calc |(s - t)⁻¹*(exp (-s / μ) - exp (-t / μ))+exp (-t / μ) / μ|
            ≤ |(s - t)⁻¹*(exp (-s / μ) - exp (-t / μ))|+|exp (-t / μ) / μ| := aAl _ _
           _ = |s - t|⁻¹*|exp (-s / μ) - exp (-t / μ)|+exp (-t / μ) / μ := by
             rw [aM,abs_inv,aOp (div_pos (eP _) hμp)]
           _ ≤ |s - t|⁻¹*(exp (-s / μ)+exp (-t / μ))+exp (-t / μ) / μ := by
             have hd : |exp (-s / μ) - exp (-t / μ)| ≤ exp (-s / μ)+exp (-t / μ) := by
              rw [abs_le];constructor <;> linarith [eP (-s / μ),eP (-t / μ)]
             gcongr
     have hμ2 : μ^2 ≤ 4*|s - t|^2 := by
      have := pL0 hμp.le hμ_le.le 2
      linarith [show (2*|s - t|)^2=4*|s - t|^2 by ring]
     have hA : |s - t|⁻¹*(exp (-s / μ)+exp (-t / μ)) ≤ (64 / t^2)*|s - t| := by
      have hsum : exp (-s / μ)+exp (-t / μ) ≤ 16*μ^2 / t^2 :=
       (aLa he_s he_t).trans (by rw [show 8*μ^2 / t^2+8*μ^2 / t^2=16*μ^2 / t^2 by ring])
      have h64 : 16*μ^2 / t^2 ≤ 64*|s - t|^2 / t^2 :=
       dNr (by linarith) (by positivity)
      have hmul := mNl (hsum.trans h64) (inv_nonneg.mpr (aNn (s - t)))
      have hsimp : |s - t|⁻¹*(64*|s - t|^2 / t^2)=(64 / t^2)*|s - t| := by field_simp
      linarith
     have hB : exp (-t / μ) / μ ≤ (16 / t^2)*|s - t| := by
      calc exp (-t / μ) / μ
            ≤ (8*μ^2 / t^2) / μ := dNr he_t hμp.le
           _ = (8 / t^2)*μ := by field_simp
           _ ≤ (8 / t^2)*(2*|s - t|) := mNl hμ_le.le (by positivity)
           _ = (16 / t^2)*|s - t| := by ring
     calc |(s - t)⁻¹*(exp (-s / μ) - exp (-t / μ))+exp (-t / μ) / μ|
           ≤ (64 / t^2)*|s - t|+(16 / t^2)*|s - t| := by linarith [htri,hA,hB]
          _ = (80 / t^2)*|s - t| := by ring
theorem hasDerivAt_heat_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (T : E →L[ℂ] E) {t : ℝ} (ht : 0 < t) :
  HasDerivAt (heat T) (-gen T t) t := by
 rw [hasDerivAt_iff_tendsto_slope]
 rw [Metric.tendsto_nhds]
 intro ε hε
 let M : ℝ := 80 / t^2
 have hM : 0 < M := by dsimp [M];positivity
 let δ : ℝ := min (t / 2) (ε / (2*M))
 have hδ : 0 < δ := lt_min (hfP ht) (by positivity)
 filter_upwards [nWl (Metric.ball_mem_nhds t hδ),smN] with s hs_ball hs_ne
 have hst : |s - t| < δ := by simpa [Metric.mem_ball,rDe] using hs_ball
 have hst_half : |s - t| < t / 2 := lLl hst (mnL _ _)
 have hs_pos : t / 2 < s := by rw [abs_lt] at hst_half;linarith
 have hs0 : 0 < s := by linarith
 rw [slope_def_module,dEn]
 let φ : ℝ → ℝ := fun μ=>(s - t)⁻¹*(heatSym s μ - heatSym t μ)+genSym t μ
 have hcfc : (s - t)⁻¹ • (heat T s - heat T t) - (-gen T t)=cfc φ T := by
  have hsub : heat T s - heat T t=cfc (fun μ=>heatSym s μ - heatSym t μ) T := by
   rw [heat,heat,← cfc_sub (heatSym s) (heatSym t) T
    (hsCt hs0).continuousOn (hsCt ht).continuousOn]
  have hsm : (s - t)⁻¹ • cfc (fun μ=>heatSym s μ - heatSym t μ) T =
    cfc (fun μ=>(s - t)⁻¹*(heatSym s μ - heatSym t μ)) T := by
   rw [← cfc_smul (s - t)⁻¹ (fun μ=>heatSym s μ - heatSym t μ) T
    ((hsCt hs0).sub (hsCt ht)).continuousOn]
   rfl
  rw [sub_neg_eq_add,hsub,hsm,gen,
   ← cfc_add (f := fun μ=>(s - t)⁻¹*(heatSym s μ - heatSym t μ)) (g := genSym t) (a := T)
    (cCn.mul ((hsCt hs0).sub (hsCt ht))).continuousOn
    (gsCt ht).continuousOn]
 rw [hcfc]
 have hnorm : ‖cfc φ T‖ ≤ M*|s - t| :=
  norm_cfc_le (by positivity) (fun μ _=>by
   rw [rNa]
   exact abs_heatSym_slope_le ht hs_pos hs_ne μ)
 have hlt : M*|s - t| < ε / 2 := by
  have h1 : |s - t| < ε / (2*M) := lLl hst (mnR _ _)
  have h2 := mLpL h1 hM
  have h3 : M*(ε / (2*M))=ε / 2 := by field_simp
  linarith
 linarith
theorem hasDerivAt_heat {t : ℝ} (ht : 0 < t) :
  HasDerivAt (heat S) (-gen S t) t :=
 hasDerivAt_heat_aux S ht
theorem hasDerivAt_E {t : ℝ} (ht : 0 < t) : HasDerivAt E (-gen S t) t := by
 have hc : HasDerivAt (fun _ : ℝ=>Pc) (0 : H →L[ℂ] H) t := hdC t Pc
 exact (hc.add (hasDerivAt_heat ht)).congr_deriv (zA _)
theorem norm_E_le {t : ℝ} (ht : 0 < t) : ‖E t‖ ≤ 1 := by
 refine ContinuousLinearMap.opNorm_le_bound _ zL1 (fun g=>?_)
 have horth : ⟪Pc g,heat S t g⟫_ℂ=0 := by
  have h : (Pc*heat S t) g=0 := by rw [Pc_mul_heat ht];rfl
  have h2 : ⟪Pc g,heat S t g⟫_ℂ=⟪g,(Pc*heat S t) g⟫_ℂ := by
   show ⟪Pc g,heat S t g⟫_ℂ=⟪g,Pc (heat S t g)⟫_ℂ
   exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp isaPc g (heat S t g)
  rw [h2,h,inner_zero_right]
 have hpyth : ‖Pc g+heat S t g‖^2=‖Pc g‖^2+‖heat S t g‖^2 := by
  rw [norm_add_sq (𝕜 := ℂ),horth];simp
 have hP_orth : ⟪Pc g,P g⟫_ℂ=0 := by
  have h : (Pc*P) g=0 := by rw [Pc_mul_P];rfl
  have h2 : ⟪Pc g,P g⟫_ℂ=⟪g,(Pc*P) g⟫_ℂ := by
   show ⟪Pc g,P g⟫_ℂ=⟪g,Pc (P g)⟫_ℂ
   exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp isaPc g (P g)
  rw [h2,h,inner_zero_right]
 have hP_pyth : ‖g‖^2=‖Pc g‖^2+‖P g‖^2 := by
  have hg : g=Pc g+P g := by rw [P_apply,Pc_apply];abel
  conv_lhs=>rw [hg]
  rw [norm_add_sq (𝕜 := ℂ),hP_orth];simp
 have hheat_P : heat S t g=heat S t (P g) := by
  have h : heat S t*P=heat S t := by
   rw [P,mul_sub,mO,heat_mul_Pc ht,sZ]
  exact (cAg (fun T : H →L[ℂ] H=>T g) h).symm
 have hheat_le : ‖heat S t g‖ ≤ ‖P g‖ := by
  rw [hheat_P]
  exact ((heat S t).le_opNorm (P g)).trans (by simpa using mNr (nhLe S ht.le) (nNn (P g)))
 have hsq : ‖E t g‖^2 ≤ ‖g‖^2 := by
  show ‖Pc g+heat S t g‖^2 ≤ ‖g‖^2
  rw [hpyth,hP_pyth]
  nlinarith [nNn (heat S t g),nNn (P g)]
 have h1 : ‖E t g‖ ≤ ‖g‖ := by
  calc ‖E t g‖=√(‖E t g‖^2) := (sSq (nNn _)).symm
       _ ≤ √(‖g‖^2) := sLs hsq
       _ = ‖g‖ := sSq (nNn _)
 simpa using h1
theorem thzS (h : H) :
  Tendsto (fun t=>heat S t (S h)) (𝓝[>] 0) (𝓝 (S h)) := by
 rw [Metric.tendsto_nhds]
 intro ε hε
 filter_upwards [iMn (show (0:ℝ) < ε / (‖h‖+1) by positivity)] with t ht
 rw [dEn]
 have hcomm : heat S t (S h) - S h=(S*heat S t - S) h := by
  have hc : S*heat S t=heat S t*S :=
   calc S*heat S t=S*(gen S t*S) := by rw [hEgm ht.1]
        _ = (S*gen S t)*S := (mAs _ _ _).symm
        _ = heat S t*S := by rw [← hEmg S isaS ht.1]
  change heat S t (S h) - S h=S (heat S t h) - S h
  rw [show heat S t (S h)=(heat S t*S) h from rfl,← hc]
  rfl
 rw [hcomm]
 have hle : ‖(S*heat S t - S) h‖ ≤ t*‖h‖ :=
  ((S*heat S t - S).le_opNorm h).trans
   (mNr (norm_S_heat_sub_le ht.1) (nNn h))
 have hlt : t*‖h‖ < ε := by
  calc t*‖h‖ ≤ t*(‖h‖+1) := by nlinarith [ht.1]
       _ < (ε / (‖h‖+1))*(‖h‖+1) := mLpR ht.2 (by positivity)
       _ = ε := by field_simp
 exact hle.trans_lt hlt
end
end SogaBridge
namespace SogaDuhamel
open MeasureTheory Set Function Filter Topology ComplexConjugate
open scoped InnerProductSpace ENNReal Classical
open ResolventHeat DiskOperator SogaRadial SogaBridge
noncomputable section
theorem Sinj {z : H} (hSz : S z=0) (hPz : P z=z) : z=0 := by
 have hBz : B z=0 := by
  have h0 : ⟪S z,z⟫_ℂ=0 := by rw [hSz,inner_zero_left]
  rw [inner_S] at h0
  have hnorm : ‖B z‖^2=0 := by
   have hi := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (B z)
   rw [h0] at hi
   exact Complex.ofReal_inj.mp (by simpa using hi.symm)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
 have hAz : A z=0 := by
  have : B z=A (P z) := rfl
  rw [hPz] at this
  rw [← this,hBz]
 have hprim_ae : ∀ᵐ s ∂μq,(∫ x in (0:ℝ)..s,(z : ℝ → ℂ) x ∂μq)=0 := by
  filter_upwards [A_ae z,Lp.coeFn_zero ℂ 2 μq,aRm mIc] with s hs hz0 hs01
  rw [hAz] at hs
  have h0 : (0 : ℂ)=((wt s : ℝ) : ℂ)*∫ x in Ioc (0:ℝ) s,(z : ℝ → ℂ) x ∂μq := by
   simpa only [hz0,Pi.zero_apply] using hs
  have hwt : ((wt s : ℝ) : ℂ) ≠ 0 :=
   Complex.ofReal_ne_zero.mpr (by unfold wt;exact inv_ne_zero (mul_ne_zero (by norm_num) (sP.mpr hs01.1).ne'))
  have hint0 : ∫ x in Ioc (0:ℝ) s,(z : ℝ → ℂ) x ∂μq=0 :=
   (mul_eq_zero.mp h0.symm).resolve_left hwt
  rwa [iOl hs01.1.le]
 have hprim_all : ∀ s ∈ Q1,(∫ x in (0:ℝ)..s,(z : ℝ → ℂ) x ∂μq)=0 := by
  have hcont : CO (fun s=>∫ x in (0:ℝ)..s,(z : ℝ → ℂ) x ∂μq) Q1 :=
   (continuous_prim z).continuousOn
  have hdense : EqOn (fun r=>∫ x in (0:ℝ)..r,(z : ℝ → ℂ) x ∂μq) (fun _=>(0 : ℂ)) (Ioo (0:ℝ) 1) := by
   intro s hs
   by_contra hne
   have hpos : 0 < ‖∫ x in (0:ℝ)..s,(z : ℝ → ℂ) x ∂μq‖ := norm_pos_iff.mpr hne
   have hopen : IsOpen {r : ℝ | 0 < ‖∫ x in (0:ℝ)..r,(z : ℝ → ℂ) x ∂μq‖} :=
    isOpen_lt cCn (continuous_prim z).norm
   obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hopen s hpos
   let a := max (0:ℝ) (s - δ / 2)
   let b := min (1:ℝ) (s+δ / 2)
   have hab : a < b := by
    dsimp [a,b]
    exact lt_min (max_lt (by norm_num) (by linarith [hs.2]))
     (max_lt (by linarith [hs.1]) (by linarith))
   have hsub_Ioc : Ioo a b ⊆ Ioc (0:ℝ) 1 := fun r hr =>
    ⟨lLt (lMl _ _) hr.1,lTr hr.2.le (mnL _ _)⟩
   have hsub_ball : Ioo a b ⊆ Metric.ball s δ := fun r hr=>by
    rw [Metric.mem_ball,rDe,abs_lt]
    have h1 : s - δ / 2 < r := lLt (lMr _ _) hr.1
    have h2 : r < s+δ / 2 := lLl hr.2 (mnR _ _)
    exact ⟨by linarith,by linarith⟩
   have hμ_pos : 0 < μq (Ioo a b) := by
    rw [Measure.restrict_apply mIo,inter_eq_left.mpr hsub_Ioc,Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sbP.mpr hab)
   have hμ_zero : μq (Ioo a b)=0 := by
    refine measure_mono_null (fun r hr=>?_) hprim_ae
    exact fun heq=>(norm_pos_iff.mp (hball (hsub_ball hr))) heq
   exact hμ_pos.ne' hμ_zero
  have hcl : closure (Ioo (0:ℝ) 1)=Q1 := closure_Ioo (by norm_num : (0:ℝ) ≠ 1)
  exact fun s hs=>hdense.of_subset_closure hcont coC iicC hcl.ge hs
 have htest : ∀ (g : ℝ → ℝ),ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
   ∫ x,g x • (z : ℝ → ℂ) x ∂μq=0 := by
  intro g hg _
  have hg1 : ContDiff ℝ 1 g := hg.of_le (WithTop.coe_le_coe.mpr le_top)
  have hgp : Continuous (deriv g) := hg1.continuous_deriv (by norm_num)
  have hgx : ∀ x ∈ Ioc (0:ℝ) 1,g x=g 1 - ∫ s in Ioc x 1,deriv g s := by
   intro x hx
   have hftc := ftcU
    (fun s _=>(hg1.differentiable (by norm_num) s).hasDerivAt)
    (hgp.intervalIntegrable x 1)
   rw [iOl hx.2] at hftc
   linarith
  have hint_g : Integrable (fun x=>g x • (z : ℝ → ℂ) x) μq := by
   obtain ⟨M,hM⟩ := iCp.exists_bound_of_continuousOn hg1.continuous.continuousOn
   refine (integrable_coe z).norm.const_mul M |>.mono' ?_ ?_
   · exact (hg1.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable z))
   · filter_upwards [aRm mIc] with x hx
     rw [norm_smul]
     exact mNr (hM x ⟨hx.1.le,hx.2⟩) (nNn _)
  let K (p : ℝ × ℝ) : ℂ :=
   ({q : ℝ × ℝ | q.1 < q.2}).indicator (fun q=>deriv g q.2 • (z : ℝ → ℂ) q.1) p
  have hK_meas : AEStronglyMeasurable K (μq.prod μq) := by
   refine AEStronglyMeasurable.indicator ?_ (measurableSet_lt measurable_fst measurable_snd)
   exact (hgp.measurable.comp measurable_snd).aestronglyMeasurable.smul
    ((Lp.stronglyMeasurable z).measurable.comp measurable_fst).aestronglyMeasurable
  have hK_int : Integrable K (μq.prod μq) := by
   obtain ⟨M,hM⟩ := (iCp (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hgp.continuousOn
   have hM0 : 0 ≤ M := lTr (nNn (deriv g 0)) (hM (0:ℝ) ⟨le_rfl,by norm_num⟩)
   have hsecx : ∀ x,(fun s=>K (x,s))=(Ioi x).indicator (fun s=>deriv g s • (z : ℝ → ℂ) x) :=
    fun x=>by ext s;by_cases h : x < s <;> simp [K,h]
   have hsec_int : ∀ x,Integrable (fun s=>K (x,s)) μq := by
    intro x
    rw [hsecx x]
    refine (integrable_const (M*‖(z : ℝ → ℂ) x‖)).mono' ?_ ?_
    · exact (hgp.aestronglyMeasurable.smul aestronglyMeasurable_const).indicator measurableSet_Ioi
    · filter_upwards [aRm mIc] with s hs
      by_cases hlt : s ∈ Ioi x
      · rw [indicator_of_mem hlt,norm_smul]
        exact mNr (hM s ⟨hs.1.le,hs.2⟩) (nNn _)
      · rw [iNnm hlt,norm_zero];positivity
   rw [integrable_prod_iff hK_meas]
   refine ⟨ae_of_all _ hsec_int,?_⟩
   refine ((integrable_coe z).norm.const_mul M).mono' hK_meas.norm.integral_prod_right' ?_
   filter_upwards [aRm mIc] with x _
   rw [rNa,aOn (integral_nonneg (fun _=>nNn _))]
   have hle : ∫ s,‖K (x,s)‖ ∂μq ≤ ∫ _ : ℝ,(M*‖(z : ℝ → ℂ) x‖) ∂μq := by
    refine integral_mono_ae (hsec_int x).norm (integrable_const _) ?_
    filter_upwards [aRm mIc] with s hs
    rw [show K (x,s)=(Ioi x).indicator (fun s=>deriv g s • (z : ℝ → ℂ) x) s from congrFun (hsecx x) s]
    by_cases hlt : s ∈ Ioi x
    · rw [indicator_of_mem hlt,norm_smul]
      exact mNr (hM s ⟨hs.1.le,hs.2⟩) (nNn _)
    · rw [iNnm hlt,norm_zero];positivity
   have hconst : ∫ _ : ℝ,(M*‖(z : ℝ → ℂ) x‖) ∂μq=M*‖(z : ℝ → ℂ) x‖ := by
    simp [μq,measureReal_def]
   linarith
  have hswap : ∫ x,(∫ s,K (x,s) ∂μq) ∂μq=∫ s,(∫ x,K (x,s) ∂μq) ∂μq :=
   integral_integral_swap hK_int
  have hrhs0 : ∫ s,(∫ x,K (x,s) ∂μq) ∂μq=0 := by
   refine integral_eq_zero_of_ae ?_
   filter_upwards [aRm mIc] with s hs
   have hsec : (fun x=>K (x,s))=(Iio s).indicator (fun x=>deriv g s • (z : ℝ → ℂ) x) := by
    ext x;by_cases h : x < s <;> simp [K,h]
   rw [hsec,integral_indicator measurableSet_Iio,integral_smul]
   have hset : μq.restrict (Iio s)=μq.restrict (Ioc 0 s) := by
    rw [mRr measurableSet_Iio,mRr mIc]
    have h1 : Iio s ∩ Ioc (0:ℝ) 1=Ioo 0 s := by
     ext x;simp only [mem_inter_iff,mem_Iio,mem_Ioc,mem_Ioo]
     exact ⟨fun ⟨h1,h2,_⟩=>⟨h2,h1⟩,fun ⟨h1,h2⟩=>⟨h2,h1,h2.le.trans hs.2⟩⟩
    have h2 : Ioc (0:ℝ) s ∩ Ioc (0:ℝ) 1=Ioc 0 s :=
     inter_eq_left.mpr (Ioc_subset_Ioc_right hs.2)
    rw [h1,h2]
    exact mRc iAo
   rw [hset,← iOl hs.1.le,hprim_all s ⟨hs.1.le,hs.2⟩,smul_zero];rfl
  have hlhs : ∫ x,(∫ s,K (x,s) ∂μq) ∂μq=∫ x,(g 1 - g x) • (z : ℝ → ℂ) x ∂μq := by
   refine iCa2 ?_
   filter_upwards [aRm mIc] with x hx
   have hsec : (fun s=>K (x,s))=(Ioi x).indicator (fun s=>deriv g s • (z : ℝ → ℂ) x) := by
    ext s;by_cases h : x < s <;> simp [K,h]
   rw [hsec,integral_indicator measurableSet_Ioi,integral_smul_const]
   have hset : μq.restrict (Ioi x)=volume.restrict (Ioc x 1) := by
    rw [mRr measurableSet_Ioi]
    have h1 : Ioi x ∩ Ioc (0:ℝ) 1=Ioc x 1 := by
     ext s;simp only [mem_inter_iff,mem_Ioi,mem_Ioc]
     exact ⟨fun ⟨h1,_,h3⟩=>⟨h1,h3⟩,fun ⟨h1,h2⟩=>⟨h1,hx.1.trans h1,h2⟩⟩
    rw [h1]
   rw [hset]
   congr 1
   linarith [hgx x hx]
  have htot0 : ∫ x,(z : ℝ → ℂ) x ∂μq=0 := by
   have h1 := hprim_all 1 ⟨by norm_num,le_rfl⟩
   rw [iOl z1] at h1
   simpa [μq,mRr mIc] using h1
  have hsplit : ∫ x,(g 1 - g x) • (z : ℝ → ℂ) x ∂μq =
    g 1 • (∫ x,(z : ℝ → ℂ) x ∂μq) - ∫ x,g x • (z : ℝ → ℂ) x ∂μq := by
   have hsub : (fun x=>(g 1 - g x) • (z : ℝ → ℂ) x) =
     fun x=>g 1 • (z : ℝ → ℂ) x - g x • (z : ℝ → ℂ) x := by ext x;rw [sub_smul]
   have hint1 : Integrable (fun x=>g 1 • (z : ℝ → ℂ) x) μq := (integrable_coe z).smul (g 1)
   rw [hsub,integral_sub hint1 hint_g,integral_smul]
  rw [hlhs,hsplit,htot0,smul_zero,zero_sub] at hswap
  rw [hrhs0] at hswap
  exact neg_eq_zero.mp hswap
 have hae0 : (z : ℝ → ℂ) =ᵐ[μq] 0 :=
  ae_eq_zero_of_integral_contDiff_smul_eq_zero (integrable_coe z).locallyIntegrable htest
 apply Lp.ext
 filter_upwards [hae0,Lp.coeFn_zero ℂ 2 μq] with x h1 h2
 rw [h1,h2]
theorem thz (g : H) :
  Tendsto (fun t=>heat S t g) (𝓝[>] 0) (𝓝 (P g)) := by
 have hdense : P g ∈ closure (Set.range (S : H → H)) := by
  let K : Submodule ℂ H := LinearMap.range (S.toLinearMap)
  have hK_bar : P g ∈ K.topologicalClosure := by
   rw [← Submodule.orthogonal_orthogonal K.topologicalClosure]
   rw [Submodule.mem_orthogonal]
   intro y hy
   have hPy_orth : ∀ x : H,⟪S x,y⟫_ℂ=0 := fun x =>
    (Submodule.mem_orthogonal K.topologicalClosure y).mp hy (S x)
     (Submodule.le_topologicalClosure K ⟨x,rfl⟩)
   have hSy : S y=0 := by
    have h1 : ⟪S y,S y⟫_ℂ=0 := by
     have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp isaS (S y) y
     exact hsym.symm.trans (hPy_orth (S y))
    have hnorm : ‖S y‖^2=0 := by
     have hi := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (S y)
     rw [h1] at hi
     exact Complex.ofReal_inj.mp (by simpa using hi.symm)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
   have hPy : P y=0 := by
    apply Sinj
    · have hSP : S*P=S := by rw [P,mul_sub,mO,S_mul_Pc,sZ]
      have h1 := cAg (fun T : H →L[ℂ] H=>T y) hSP
      exact h1.trans hSy
    · have hPP : P*P=P :=
       calc P*P=P*(1 - Pc) := rfl
            _ = P - P*Pc := by rw [mul_sub,mO]
            _ = P := by rw [P_mul_Pc,sZ]
      exact cAg (fun T : H →L[ℂ] H=>T y) hPP
   have hsymP := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp isaP y g
   exact hsymP.symm.trans (by show ⟪P y,g⟫_ℂ=0;rw [hPy,inner_zero_left])
  exact hK_bar
 rw [Metric.tendsto_nhds]
 intro ε hε
 rw [Metric.mem_closure_iff] at hdense
 obtain ⟨y,⟨h,rfl⟩,hdist⟩ := hdense (ε / 3) (by positivity)
 have htend := thzS h
 rw [Metric.tendsto_nhds] at htend
 filter_upwards [htend (ε / 3) (by positivity),smN] with t ht ht0
 rw [dEn] at ht hdist ⊢
 have hheat_P : heat S t g=heat S t (P g) := by
  have h1 : heat S t*P=heat S t := by rw [P,mul_sub,mO,heat_mul_Pc ht0,sZ]
  exact (cAg (fun T : H →L[ℂ] H=>T g) h1).symm
 rw [hheat_P]
 have h1 : ‖heat S t (P g) - heat S t (S h)‖ ≤ ‖P g - S h‖ := by
  rw [← map_sub]
  exact ((heat S t).le_opNorm _).trans
   (by simpa using mNr (nhLe S ht0.le) (nNn _))
 calc ‖heat S t (P g) - P g‖
      =‖(heat S t (P g) - heat S t (S h))+(heat S t (S h) - S h)+(S h - P g)‖ := by abel_nf
      _ ≤ ‖heat S t (P g) - heat S t (S h)‖+‖heat S t (S h) - S h‖+‖S h - P g‖ :=
        (nAl _ _).trans (aLa (nAl _ _) le_rfl)
      _ ≤ ‖P g - S h‖+‖heat S t (S h) - S h‖+‖P g - S h‖ := by
        rw [norm_sub_rev (S h) (P g)];linarith
      _ < ε / 3+ε / 3+ε / 3 := by linarith
      _ = ε := by ring
theorem tEz (g : H) : Tendsto (fun t=>E t g) (𝓝[>] 0) (𝓝 g) := by
 have hg : g=Pc g+P g := by rw [P_apply,Pc_apply];abel
 conv_rhs=>rw [hg]
 show Tendsto (fun t=>Pc g+heat S t g) (𝓝[>] 0) (𝓝 (Pc g+P g))
 exact (tCn : Tendsto (fun _ : ℝ=>Pc g) (𝓝[>] 0) (𝓝 (Pc g))).add (thz g)
def sR {J : Set ℝ} {F : ℝ → ℝ → ℝ}
  (hF : CO (uncurry F) (Q1 ×ˢ J)) (s : ℝ) : H :=
 if hs : s ∈ J then
  oR (F · s) ((slQ hF (hs)))
 else 0
theorem coRt {J : Set ℝ} {F : ℝ → ℝ → ℝ}
  (hF : CO (uncurry F) (Q1 ×ˢ J)) :
  CO (sR hF) J := by
 intro t ht
 rw [Metric.continuousWithinAt_iff]
 intro ε hε
 have htube : ∀ q ∈ Q1,∃ δq > 0,∀ r ∈ Q1,∀ s ∈ J,
   |r - q| < δq → |s - t| < δq → |F r s - F q t| < ε / 2 := by
  intro q hq
  have hcont := hF (q,t) ⟨hq,ht⟩
  rw [Metric.continuousWithinAt_iff] at hcont
  obtain ⟨δq,hδq,hball⟩ := hcont (ε / 2) (by positivity)
  refine ⟨δq,hδq,fun r hr s hs hrq hst=>?_⟩
  have hdist : dist (r,s) (q,t) < δq := by
   rw [Prod.dist_eq,rDe,rDe]
   exact max_lt hrq hst
  simpa [rDe,uncurry] using hball ⟨hr,hs⟩ hdist
 choose δf hδf hbd using htube
 have hcov' : ∀ q ∈ Q1,∃ U : Set ℝ,IsOpen U ∧ q ∈ U ∧
   ∃ η > 0,∀ r ∈ Q1 ∩ U,∀ s ∈ J,|s - t| < η → |F r s - F r t| < ε := by
  intro q hq
  refine ⟨Metric.ball q (δf q hq),Metric.isOpen_ball,Metric.mem_ball_self (hδf q hq),δf q hq,hδf q hq,?_⟩
  intro r ⟨hrQ,hrB⟩ s hs hst
  have hrq : |r - q| < δf q hq := by simpa [Metric.mem_ball,rDe] using hrB
  have h1 := hbd q hq r hrQ s hs hrq hst
  have h2 := hbd q hq r hrQ t ht hrq (by simpa using hδf q hq)
  calc |F r s - F r t|=|(F r s - F q t) - (F r t - F q t)| := by ring_nf
       _ ≤ |F r s - F q t|+|F r t - F q t| := abs_sub _ _
       _ < ε / 2+ε / 2 := add_lt_add h1 h2
       _ = ε := by ring
 choose U hUo hqU η hη hUbd using hcov'
 let U' (q : ℝ) : Set ℝ := if hq : q ∈ Q1 then U q hq else ∅
 obtain ⟨b',hb'_sub,hb'_fin,hb'_cov⟩ := iCp.elim_finite_subcover_image
  (c := U') (fun q hq=>by dsimp only [U'];rw [dif_pos hq];exact hUo q hq)
  (fun q hq=>mem_biUnion hq (by dsimp only [U'];rw [dif_pos hq];exact hqU q hq))
 let fin : Finset ℝ := hb'_fin.toFinset
 have hfin_ne : fin.Nonempty := by
  by_contra hemp
  have hemp' : fin=∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
  have h0 : (0:ℝ) ∈ Q1 := ⟨le_rfl,by norm_num⟩
  obtain ⟨q0,hq0_b',_⟩ := mem_iUnion₂.mp (hb'_cov h0)
  have : q0 ∈ fin := hb'_fin.mem_toFinset.mpr hq0_b'
  simp [hemp'] at this
 let δ := fin.inf' hfin_ne (fun q=>if hq : q ∈ Q1 then η q hq else 1)
 have hδ : 0 < δ := by
  rw [Finset.lt_inf'_iff]
  intro q hq
  have hqQ : q ∈ Q1 := hb'_sub (hb'_fin.mem_toFinset.mp hq)
  simpa [hqQ] using hη q hqQ
 refine ⟨δ,hδ,fun s hs hst=>?_⟩
 dsimp only [sR]
 rw [dif_pos hs,dif_pos ht,dEn]
 have hcs : CO (F · s) Q1 :=
  (slQ hF (hs))
 have hct : CO (F · t) Q1 :=
  (slQ hF (ht))
 rw [← oRs hcs hct]
 have hsq : ‖oR (fun q=>F q s - F q t) (hcs.sub hct)‖^2 < ε^2 := by
  rw [noR]
  have hpt : ∀ q ∈ Q1,(F q s - F q t)^2 < ε^2 := by
   intro q hq
   obtain ⟨q0,hq0_b',hq_mem⟩ := mem_iUnion₂.mp (hb'_cov hq)
   have hq0Q : q0 ∈ Q1 := hb'_sub hq0_b'
   have hq0_fin : q0 ∈ fin := hb'_fin.mem_toFinset.mpr hq0_b'
   have hq_mem' : q ∈ U q0 hq0Q := by dsimp only [U'] at hq_mem;rwa [dif_pos hq0Q] at hq_mem
   have hδle : δ ≤ η q0 hq0Q := by
    have := Finset.inf'_le (f := fun q=>if hq : q ∈ Q1 then η q hq else 1) hq0_fin
    simpa only [δ,dif_pos hq0Q] using this
   have hlt := hUbd q0 hq0Q q ⟨hq,hq_mem'⟩ s hs (lLl (by simpa [rDe] using hst) hδle)
   nlinarith [sqA (F q s - F q t),aNn (F q s - F q t)]
  have hlt_int : ∫ q in (0:ℝ)..1,(F q s - F q t)^2 < ∫ _ in (0:ℝ)..1,ε^2 := by
   refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num)
    (show CO (fun q=>(F q s - F q t)^2) Q1 from (hcs.sub hct).pow 2)
    coC (fun q hq=>(hpt q (Ioc_subset_Icc_self hq)).le)
    ⟨1 / 2,⟨by norm_num,by norm_num⟩,hpt (1 / 2) ⟨by norm_num,by norm_num⟩⟩
  simpa using hlt_int
 nlinarith [nNn (oR (fun q=>F q s - F q t) (hcs.sub hct))]
theorem hdRt {I : Set ℝ} (hIo : IsOpen I) {t : ℝ} (ht : t ∈ I)
  {F : ℝ → ℝ → ℝ}
  (hF : CO (uncurry F) (Q1 ×ˢ I))
  (hFt : ∀ q ∈ Q1,CD ℝ 1 (F q) I)
  (hFtc : CO (fun p : ℝ × ℝ=>deriv (F p.1) p.2) (Q1 ×ˢ I)) :
  HasDerivAt (sR hF)
   (oR (fun q=>deriv (F q) t)
    ((slQ hFtc (ht)))) t := by
 rw [hasDerivAt_iff_tendsto_slope,Metric.tendsto_nhds]
 intro ε hε
 obtain ⟨r0,hr0,hball0⟩ := Metric.isOpen_iff.mp hIo t ht
 let K : Set ℝ := Icc (t - r0 / 2) (t+r0 / 2)
 have hKsub : K ⊆ I := fun s hs=>hball0 (by
  rw [Metric.mem_ball,rDe,abs_lt]
  exact ⟨by linarith [hs.1],by linarith [hs.2]⟩)
 have hKcomp : IsCompact (Q1 ×ˢ K) := iCp.prod iCp
 have uc := hKcomp.uniformContinuousOn_of_continuous (hFtc.mono (pmR hKsub))
 rw [Metric.uniformContinuousOn_iff] at uc
 obtain ⟨δ1,hδ1,huc⟩ := uc (ε / 2) (by positivity)
 let δ := min (r0 / 2) δ1
 have hδ : 0 < δ := lt_min (hfP hr0) hδ1
 filter_upwards [nWl (Metric.ball_mem_nhds t hδ),smN] with s hs_ball hs_ne
 have hst : |s - t| < δ := by simpa [Metric.mem_ball,rDe] using hs_ball
 have hsK : s ∈ K := by
  have h1 : |s - t| < r0 / 2 := lLl hst (mnL _ _)
  rw [abs_lt] at h1
  exact ⟨by linarith,by linarith⟩
 have hsI : s ∈ I := hKsub hsK
 have htK : t ∈ K := ⟨by linarith,by linarith⟩
 rw [slope_def_module,dEn]
 dsimp only [sR]
 rw [dif_pos hsI,dif_pos ht]
 have hcs : CO (F · s) Q1 :=
  (slQ hF (hsI))
 have hct : CO (F · t) Q1 :=
  (slQ hF (ht))
 have hcd : CO (fun q=>deriv (F q) t) Q1 :=
  (slQ hFtc (ht))
 have hsub_c : CO (fun q=>F q s - F q t) Q1 := hcs.sub hct
 have hsmul_c : CO (fun q=>(s - t)⁻¹*(F q s - F q t)) Q1 := coC.mul hsub_c
 have hsmul : (s - t)⁻¹ • (oR (F · s) hcs - oR (F · t) hct) =
   oR (fun q=>(s - t)⁻¹*(F q s - F q t)) hsmul_c := by
  rw [← oRs hcs hct,← algebraMap_smul ℂ (s - t)⁻¹,Complex.coe_algebraMap,
   ← oRm (s - t)⁻¹ hsub_c]
 rw [hsmul,← oRs hsmul_c hcd]
 have hsq : ‖oR (fun q=>(s - t)⁻¹*(F q s - F q t) - deriv (F q) t)
   (hsmul_c.sub hcd)‖^2 ≤ (ε / 2)^2 := by
  rw [noR]
  have hpt : ∀ q ∈ Q1,((s - t)⁻¹*(F q s - F q t) - deriv (F q) t)^2 ≤ (ε / 2)^2 := by
   intro q hq
   have hMVT : ∃ ξ ∈ K,|ξ - t| < δ ∧ (s - t)⁻¹*(F q s - F q t)=deriv (F q) ξ := by
    rcases lt_or_gt_of_ne hs_ne with hlt | hgt
    · have hsub : Icc s t ⊆ I := fun r hr=>hKsub ⟨lTr hsK.1 hr.1,lTr hr.2 htK.2⟩
      obtain ⟨ξ,hξ,hder⟩ := exists_deriv_eq_slope (F q) hlt
       (((hFt q hq).mono hsub).continuousOn)
       (fun r hr=>(((hFt q hq).contDiffAt (hIo.mem_nhds (hsub (iicC hr)))).differentiableAt (by norm_num)).differentiableWithinAt)
      refine ⟨ξ,⟨lTr hsK.1 hξ.1.le,lTr hξ.2.le htK.2⟩,?_,?_⟩
      · rw [abs_lt];rw [abs_lt] at hst;exact ⟨by linarith [hξ.1],by linarith [hξ.2]⟩
      · have hne : s - t ≠ 0 := sub_ne_zero.mpr hs_ne
        rw [hder];field_simp;ring
    · have hsub : Icc t s ⊆ I := fun r hr=>hKsub ⟨lTr htK.1 hr.1,lTr hr.2 hsK.2⟩
      obtain ⟨ξ,hξ,hder⟩ := exists_deriv_eq_slope (F q) hgt
       (((hFt q hq).mono hsub).continuousOn)
       (fun r hr=>(((hFt q hq).contDiffAt (hIo.mem_nhds (hsub (iicC hr)))).differentiableAt (by norm_num)).differentiableWithinAt)
      refine ⟨ξ,⟨lTr htK.1 hξ.1.le,lTr hξ.2.le hsK.2⟩,?_,?_⟩
      · rw [abs_lt];rw [abs_lt] at hst;exact ⟨by linarith [hξ.1],by linarith [hξ.2]⟩
      · rw [hder,inv_mul_eq_div]
   obtain ⟨ξ,hξK,hξt,hslope⟩ := hMVT
   rw [hslope]
   have hdist : dist (q,ξ) (q,t) < δ1 := by
    rw [Prod.dist_eq,dist_self,rDe,max_eq_right (aNn _)]
    exact lLl hξt (mnR _ _)
   have hdiff : |deriv (F q) ξ - deriv (F q) t| < ε / 2 := by
    simpa [rDe] using huc (q,ξ) ⟨hq,hξK⟩ (q,t) ⟨hq,htK⟩ hdist
   nlinarith [sqA (deriv (F q) ξ - deriv (F q) t),aNn (deriv (F q) ξ - deriv (F q) t)]
  have hle := iMo z1
   (((hsmul_c.sub hcd).pow 2).intervalIntegrable_of_Icc z1)
   iiC hpt
  simpa using hle
 have hle2 : ‖oR (fun q=>(s - t)⁻¹*(F q s - F q t) - deriv (F q) t)
   (hsmul_c.sub hcd)‖ ≤ ε / 2 := by
  nlinarith [nNn (oR (fun q=>(s - t)⁻¹*(F q s - F q t) - deriv (F q) t)
   (hsmul_c.sub hcd))]
 linarith
private lemma continuousAt_gen {a : ℝ} (ha : 0 < a) : ContinuousAt (gen S) a := by
 rw [Metric.continuousAt_iff]
 intro ε hε
 let M := 8 / a^2
 have hM : 0 < M := by dsimp [M];positivity
 refine ⟨min (a / 2) (ε / (2*M)),lt_min (hfP ha) (by positivity),fun r hr=>?_⟩
 rw [rDe] at hr
 have hr_half : |r - a| < a / 2 := lLl hr (mnL _ _)
 have hr_pos : a / 2 < r := by rw [abs_lt] at hr_half;linarith
 have hr0 : 0 < r := by linarith
 rw [dEn]
 have hdiff_le : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
   (T : E →L[ℂ] E),‖gen T r - gen T a‖ ≤ M*|r - a| := by
  intro E _ _ _ T
  rw [gen,gen,← cfc_sub (genSym r) (genSym a) T
   (gsCt hr0).continuousOn (gsCt ha).continuousOn]
  refine norm_cfc_le (by positivity) (fun μ _=>?_)
  rw [rNa]
  by_cases hμ : μ ≤ 0
  · simp [genSym,cNps hμ];positivity
  · have hμp : 0 < μ := lNg hμ
    simp only [genSym,cPos hμp]
    have hmvt : |exp (-r / μ) - exp (-a / μ)| ≤
      (exp (-(min r a) / μ) / μ)*|r - a| := by
     have hderiv : ∀ u : ℝ,HasDerivAt (fun x=>exp (-x / μ)) (-(exp (-u / μ) / μ)) u := by
      intro u
      have h1 : HasDerivAt (fun x=>-x / μ) (-(1 / μ)) u :=
       ((hdI u).neg.div_const μ).congr_deriv (by ring)
      exact h1.exp.congr_deriv (by ring)
     have hmin_le : ∀ u ∈ Icc (min r a) (max r a),
       ‖-(exp (-u / μ) / μ)‖ ≤ exp (-(min r a) / μ) / μ := by
      intro u hu
      rw [norm_neg,rNa,aOp (div_pos (eP _) hμp)]
      refine dNr (rElE.mpr ?_) hμp.le
      rw [neg_div,neg_div,neg_le_neg_iff]
      exact dNr hu.1 hμp.le
     have hb := cMvt
      (fun u hu=>(hderiv u).hasDerivWithinAt) hmin_le (cvI _ _)
      (show a ∈ Icc (min r a) (max r a) from ⟨mnR _ _,lMr _ _⟩)
      (show r ∈ Icc (min r a) (max r a) from ⟨mnL _ _,lMl _ _⟩)
     simpa [rNa] using hb
    have hmin_gt : a / 2 ≤ min r a := le_min hr_pos.le (by linarith)
    have hexp_b : exp (-(min r a) / μ) ≤ 8*μ^2 / a^2 := by
     have h1 : exp (-(min r a) / μ) ≤ exp (-(a / 2) / μ) :=
      rElE.mpr (by
       rw [neg_div,neg_div,neg_le_neg_iff]
       exact dNr hmin_gt hμp.le)
     have h2 := exp_le_sq_ratio (hfP ha) hμp
     have h3 : 2*μ^2 / (a / 2)^2=8*μ^2 / a^2 := by field_simp;ring
     linarith
    have hsub : exp (-r / μ) / μ - exp (-a / μ) / μ =
      (exp (-r / μ) - exp (-a / μ)) / μ := by ring
    rw [hsub,abs_div,aOp hμp]
    have h1 : |exp (-r / μ) - exp (-a / μ)| / μ ≤
      (exp (-(min r a) / μ) / μ^2)*|r - a| := by
     have := dNr hmvt hμp.le
     calc |exp (-r / μ) - exp (-a / μ)| / μ
           ≤ (exp (-(min r a) / μ) / μ*|r - a|) / μ := this
          _ = (exp (-(min r a) / μ) / μ^2)*|r - a| := by ring
    have h2 : exp (-(min r a) / μ) / μ^2 ≤ 8 / a^2 := by
     have := dNr hexp_b (sqN μ)
     calc exp (-(min r a) / μ) / μ^2
           ≤ (8*μ^2 / a^2) / μ^2 := this
          _ = 8 / a^2 := by field_simp
    linarith [mNr h2 (aNn (r - a))]
 have hlt : M*|r - a| < ε / 2 := by
  have h1 : |r - a| < ε / (2*M) := lLl hr (mnR _ _)
  have h2 := mLpL h1 hM
  have h3 : M*(ε / (2*M))=ε / 2 := by field_simp
  linarith
 exact (hdiff_le S).trans_lt (by linarith)
private lemma gen_eq_gen_mul_heat_half {a : ℝ} (ha : 0 < a) :
  gen S a=gen S (a / 2)*heat S (a / 2) := by
 have haux : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
   (T : E →L[ℂ] E),gen T a=gen T (a / 2)*heat T (a / 2) := by
  intro E _ _ _ T
  have hhalf : 0 < a / 2 := hfP ha
  have he : genSym a=fun μ=>genSym (a / 2) μ*heatSym (a / 2) μ := by
   ext μ
   by_cases hμ : μ ≤ 0
   · simp [genSym,heatSym,cNps hμ]
   · have hμp : 0 < μ := lNg hμ
     simp only [genSym,heatSym,cPos hμp]
     rw [div_mul_eq_mul_div,← eAd];congr 2;ring
  rw [gen,he,cfc_mul (genSym (a / 2)) (heatSym (a / 2)) T
   (gsCt hhalf).continuousOn (hsCt hhalf).continuousOn]
  rfl
 exact haux S
private lemma gen_eq_heat_mul_gen_half {a : ℝ} (ha : 0 < a) :
  gen S a=heat S (a / 2)*gen S (a / 2) := by
 have haux : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
   (T : E →L[ℂ] E),gen T a=heat T (a / 2)*gen T (a / 2) := by
  intro E _ _ _ T
  have hhalf : 0 < a / 2 := hfP ha
  have he : genSym a=fun μ=>heatSym (a / 2) μ*genSym (a / 2) μ := by
   ext μ
   by_cases hμ : μ ≤ 0
   · simp [genSym,heatSym,cNps hμ]
   · have hμp : 0 < μ := lNg hμ
     simp only [genSym,heatSym,cPos hμp]
     rw [mul_div_assoc',← eAd];congr 2;ring
  rw [gen,he,cfc_mul (heatSym (a / 2)) (genSym (a / 2)) T
   (hsCt hhalf).continuousOn (gsCt hhalf).continuousOn]
  rfl
 exact haux S
theorem cAcO {s : Set ℝ} {T : ℝ → H →L[ℂ] H} {v : ℝ → H}
  (hT : ∀ x ∈ s,ContinuousAt T x) (hv : CO v s) :
  CO (fun x=>T x (v x)) s :=
 fun x hx=>(hT x hx).continuousWithinAt.clm_apply (hv x hx)
theorem dWLg {a b t : ℝ} (hab : a < b) (ht : t ∈ Ioo a b)
  {W V : ℝ → ℝ → ℝ} (hW : C21_1D (Ioo a b) (Ico a b) W)
  (hW_bc : ∀ s ∈ Ioo a b,d1 (W · s) 1=0)
  (hV : CO (uncurry V) (Q1 ×ˢ Ico a b))
  (hWeq : ∀ q ∈ Ico (0:ℝ) 1,∀ s ∈ Ioo a b,deriv (W q) s=L1 (W · s) q - W q s+V q s)
  {g : ℝ → H} (hgc : CO g (Ico a b)) {MV : ℝ}
  (hg_bd : ∀ s ∈ Ico a b,‖g s‖ ≤ MV)
  (hPV : ∀ s,∀ hs : s ∈ Ioo a b,
   P (oR (V · s) ((slQ hV (iicS hs))))=(star B) (g s)) :
  √(∫ q in (0:ℝ)..1,L1 (W · t) q^2) ≤
   ‖gen S (t - a) (sR hW.1 a)‖+2*√(t - a)*MV := by
 have hta : 0 < t - a := sbP.mpr ht.1
 have hsmul : ∀ (T : H →L[ℂ] H) (r : ℝ) (x : H),T (r • x)=r • T x := by
  intro T r x
  have h1 : r • x=(r : ℂ) • x := (algebraMap_smul ℂ r x).symm
  have h2 : r • T x=(r : ℂ) • T x := (algebraMap_smul ℂ r (T x)).symm
  rw [h1,h2,map_smul]
 have hMV_nn : 0 ≤ MV := lTr (nNn (g a)) (hg_bd a ⟨le_rfl,hab⟩)
 let w : ℝ → H := sR hW.1
 let v : ℝ → H := sR hV
 have hwc : CO w (Ico a b) := coRt hW.1
 let Φ (s : ℝ) : H := (exp (-(t - s)) : ℝ) • heat S (t - s) (w s)
 let Ψ (s : ℝ) : H := (exp (-(t - s)) : ℝ) • heat S (t - s) (v s)
 let ψ (s : ℝ) : H := (exp (-(t - s)) : ℝ) • ((gen S (t - s)*star B) (g s))
 have hΦ_deriv : ∀ s ∈ Ioo a t,HasDerivAt Φ (Ψ s) s := by
  intro s hs
  have hsI : s ∈ Ioo a b := ⟨hs.1,hs.2.trans ht.2⟩
  have hts : 0 < t - s := sbP.mpr hs.2
  have hW_Ioo : CO (uncurry W) (Q1 ×ˢ Ioo a b) :=
   hW.1.mono (pmR iicS)
  have hw_ev : w =ᶠ[𝓝 s] sR hW_Ioo := by
   filter_upwards [ioO.mem_nhds hsI] with r hr
   dsimp only [w,sR];rw [dif_pos (iicS hr),dif_pos hr]
  have hwd := (hdRt ioO hsI hW_Ioo hW.2.2.2.2.1 hW.2.2.2.2.2).congr_of_eventuallyEq hw_ev
  have hsub_d : HasDerivAt (fun r : ℝ=>t - r) (-1) s :=
   ((hdI s).const_sub t).congr_deriv (by ring)
  have hH_d : HasDerivAt (fun r=>heat S (t - r)) (gen S (t - s)) s :=
   ((hasDerivAt_heat hts).scomp s hsub_d).congr_deriv (by simp)
  let Res : (H →L[ℂ] H) →L[ℝ] (H →L[ℝ] H) :=
   LinearMap.mkContinuous
    { toFun := ContinuousLinearMap.restrictScalars ℝ
      map_add' := fun _ _=>rfl
      map_smul' := fun _ _=>rfl } 1 (fun T=>by
       change ‖T.restrictScalars ℝ‖ ≤ 1*‖T‖
       rw [ContinuousLinearMap.norm_restrictScalars,oM])
  have hclm := (Res.hasFDerivAt.comp_hasDerivAt s hH_d).clm_apply hwd
  have hexp_d : HasDerivAt (fun r : ℝ=>exp (-(t - r))) (exp (-(t - s))) s := by
   have h1 : HasDerivAt (fun r : ℝ=>-(t - r)) 1 s :=
    (hsub_d.neg).congr_deriv (by ring)
   simpa using h1.exp
  refine (hexp_d.smul hclm).congr_deriv ?_
  have cW1 : CO (d1 (W · s)) Q1 :=
   (show CD ℝ 1 (d1 (W · s)) Q1 from
    (hW.2.1 s hsI).derivWithin (udQ) (by norm_num)).continuousOn
  have cW2 : CO (d2 (W · s)) Q1 :=
   (show CD ℝ 0 (d2 (W · s)) Q1 from
    (show CD ℝ 1 (d1 (W · s)) Q1 from
     (hW.2.1 s hsI).derivWithin (udQ) (by norm_num)).derivWithin
     (udQ) (by norm_num)).continuousOn
  have cLap : CO (L1 (W · s)) Q1 :=
   coC.mul ((coI.mul cW2).add cW1)
  have cNegLap : CO (fun q=>-L1 (W · s) q) Q1 := cLap.neg
  have hcsW : CO (W · s) Q1 := (hW.2.1 s hsI).continuousOn
  have hcsV : CO (V · s) Q1 :=
   (slQ hV (iicS hsI))
  have hws : w s=oR (W · s) hcsW := by dsimp only [w,sR];rw [dif_pos (iicS hsI)]
  have hvs : v s=oR (V · s) hcsV := by dsimp only [v,sR];rw [dif_pos (iicS hsI)]
  have hwt_eq : oR (fun q=>deriv (W q) s)
    ((slQ hW.2.2.2.2.2 (hsI))) =
    -(oR (fun q=>-L1 (W · s) q) cNegLap) - w s+v s := by
   have hneg : -(oR (fun q=>-L1 (W · s) q) cNegLap)=oR (L1 (W · s)) cLap := by
    have h1 := oRm (-1 : ℝ) cNegLap
    have h2 : oR (fun q=>(-1 : ℝ)*-L1 (W · s) q) (coC.mul cNegLap) =
      oR (L1 (W · s)) cLap := oRc _ _ (fun q _=>by ring)
    rw [← h2,h1];simp
   have cNegW : CO (fun q=>-W q s) Q1 := hcsW.neg
   have hnegW : -(oR (W · s) hcsW)=oR (fun q=>-W q s) cNegW := by
    have h1 := oRm (-1 : ℝ) hcsW
    have h2 : oR (fun q=>(-1 : ℝ)*W q s) (coC.mul hcsW) =
      oR (fun q=>-W q s) cNegW := oRc _ _ (fun q _=>by ring)
    rw [← h2,h1];simp
   have hadd1 : oR (L1 (W · s)) cLap+oR (fun q=>-W q s) cNegW =
     oR (fun q=>L1 (W · s) q+-W q s) (cLap.add cNegW) := (oRa cLap cNegW).symm
   have hadd2 : oR (fun q=>L1 (W · s) q+-W q s) (cLap.add cNegW)+oR (V · s) hcsV =
     oR (fun q=>(L1 (W · s) q+-W q s)+V q s) ((cLap.add cNegW).add hcsV) :=
    (oRa (cLap.add cNegW) hcsV).symm
   rw [hneg,hws,hvs,sub_eq_add_neg,hnegW,hadd1,hadd2]
   apply oRc
   intro q hq
   have cl : closure (Ico (0:ℝ) 1)=Q1 := closure_Ico (by norm_num : (0:ℝ) ≠ 1)
   have c1 : CO (fun q=>deriv (W q) s) Q1 :=
    (slQ hW.2.2.2.2.2 (hsI))
   have heq := eoCl (fun r hr=>hWeq r hr s hsI) c1 ((cLap.sub hcsW).add hcsV)
    iCco cl.ge ⟨hq.1.le,hq.2⟩
   linarith [heq]
  have hcancel : heat S (t - s) (oR (fun q=>-L1 (W · s) q) cNegLap)=gen S (t - s) (w s) := by
   have hS_lap : S (oR (fun q=>-L1 (W · s) q) cNegLap)=P (w s) := by
    rw [hws];exact SoRL (hW.2.1 s hsI) (hW_bc s hsI)
   have hgen_P : gen S (t - s) (w s)=gen S (t - s) (P (w s)) := by
    have hPc : gen S (t - s)*Pc=0 := by
     rw [gen_eq_gen_mul_heat_half hts,mAs,heat_mul_Pc (hfP hts),mZ]
    have h1 : gen S (t - s)*P=gen S (t - s) := by rw [P,mul_sub,mO,hPc,sZ]
    exact (cAg (fun T : H →L[ℂ] H=>T (w s)) h1).symm
   rw [hgen_P,← hS_lap]
   show heat S (t - s) _ = (gen S (t - s)*S) _
   rw [hEgm hts]
  change (exp (-(t - s)) : ℝ) • (gen S (t - s) (w s) +
    heat S (t - s) (oR (fun q=>deriv (W q) s)
     ((slQ hW.2.2.2.2.2 (hsI))))) +
   (exp (-(t - s)) : ℝ) • heat S (t - s) (w s)=Ψ s
  rw [hwt_eq,map_add,map_sub,map_neg,hcancel]
  dsimp only [Ψ]
  rw [smul_add,smul_add,smul_sub,smul_neg]
  abel
 have hΨ_eq_S : ∀ s ∈ Ioo a t,Ψ s=S (ψ s) := by
  intro s hs
  have hsI : s ∈ Ioo a b := ⟨hs.1,hs.2.trans ht.2⟩
  have hts : 0 < t - s := sbP.mpr hs.2
  have hvs : v s=oR (V · s) ((slQ hV (iicS hsI))) := by
   dsimp only [v,sR];rw [dif_pos (iicS hsI)]
  have hHP : heat S (t - s) (v s)=heat S (t - s) (P (v s)) := by
   have h1 : heat S (t - s)*P=heat S (t - s) := by
    rw [P,mul_sub,mO,heat_mul_Pc hts,sZ]
   exact (cAg (fun T : H →L[ℂ] H=>T (v s)) h1).symm
  dsimp only [Ψ,ψ]
  rw [hHP,hvs,hPV s hsI,hsmul]
  congr 1
  show heat S (t - s) ((star B) (g s))=S ((gen S (t - s)*star B) (g s))
  have heq : heat S (t - s)*star B=S*(gen S (t - s)*star B) := by
   rw [hEmg S isaS hts,mAs]
  exact cAg (fun T : H →L[ℂ] H=>T (g s)) heq
 have hψ_cont : CO ψ (Ico a t) :=
  (coExp.comp (cCn.sub cId).neg).continuousOn.smul
   (cAcO
    (fun s hs=>((continuousAt_gen (sbP.mpr hs.2)).comp (cAc.sub cAt)).mul cAc)
    (hgc.mono (iIcoR ht.2.le)))
 have hψ_bd : ∀ s ∈ Ico a t,‖ψ s‖ ≤ (1 / √(t - s))*MV := by
  intro s hs
  have hts : 0 < t - s := sbP.mpr hs.2
  dsimp only [ψ]
  rw [norm_smul,rNa,aOp (eP _)]
  have hexp1 : exp (-(t - s)) ≤ 1 := eLo.mpr (by linarith)
  have hop : ‖(gen S (t - s)*star B) (g s)‖ ≤ (1 / √(t - s))*MV :=
   ((gen S (t - s)*star B).le_opNorm (g s)).trans
    (mLm (ngBs hts) (hg_bd s ⟨hs.1,hs.2.trans ht.2⟩) (nNn _) (by positivity))
  calc exp (-(t - s))*‖(gen S (t - s)*star B) (g s)‖
        ≤ 1*((1 / √(t - s))*MV) := mLm hexp1 hop (nNn _) zL1
       _ = (1 / √(t - s))*MV := oM _
 have hdom_int : IntervalIntegrable (fun s : ℝ=>(1 / √(t - s))*MV) volume a t := by
  have h1 : IntervalIntegrable (fun u : ℝ=>u^(-(1 / 2 : ℝ))) volume 0 (t - a) :=
   iiRp' (by norm_num)
  have h2 : IntervalIntegrable (fun s : ℝ=>(t - s)^(-(1 / 2 : ℝ))) volume a t := by
   have := (h1.comp_sub_left t).symm;simpa using this
  refine (h2.mul_const MV).congr_ae ?_
  rw [uIoc_of_le ht.1.le,← mRc iAo]
  filter_upwards [aRm mIo] with s hs
  have hts : 0 < t - s := sbP.mpr hs.2
  rw [sEr,rPn hts.le,one_div]
  norm_num
 have hdom_val : (∫ s in a..t,(1 / √(t - s))*MV)=2*√(t - a)*MV := by
  have h1 : (∫ u in (0:ℝ)..(t - a),u^(-(1 / 2 : ℝ)))=2*√(t - a) := by
   rw [iRp (Or.inl (by norm_num)),Real.zero_rpow (by norm_num),sZ,sEr]
   norm_num;ring
  have h2 : (∫ s in a..t,(t - s)^(-(1 / 2 : ℝ)))=2*√(t - a) := by
   have hsub := iCsl (fun u : ℝ=>u^(-(1 / 2 : ℝ))) t (a := a) (b := t)
   rw [sS] at hsub;exact hsub.trans h1
  have hcongr : (∫ s in a..t,(1 / √(t - s))*MV)=∫ s in a..t,(t - s)^(-(1 / 2 : ℝ))*MV := by
   rw [iOl ht.1.le,iOl ht.1.le]
   rw [← mRc iAo]
   refine iCa2 ?_
   filter_upwards [aRm mIo] with s hs
   have hts : 0 < t - s := sbP.mpr hs.2
   rw [sEr,rPn hts.le,one_div]
  rw [hcongr,iMc,h2]
 have hψ_int : IntervalIntegrable ψ volume a t := by
  have hmeas : AEStronglyMeasurable ψ (volume.restrict (Ioc a t)) :=
   (hψ_cont.mono iicS).aestronglyMeasurable mIo
    |>.mono_measure (mRc iAo).ge
  rw [iiIoc ht.1.le]
  refine ((iiIoc ht.1.le).mp hdom_int).mono' hmeas ?_
  rw [← mRc iAo]
  filter_upwards [aRm mIo] with s hs
  exact hψ_bd s (iicS hs)
 have hduhamel : P (w t)=Φ a+S (∫ s in a..t,ψ s) := by
  have hftc_eta : ∀ η ∈ Ioo (0:ℝ) (t - a),
    Φ (t - η) - Φ a=S (∫ s in a..(t - η),ψ s) := by
   intro η hη
   have hle : a ≤ t - η := by linarith [hη.2]
   have hsubIco : Icc a (t - η) ⊆ Ico a t := fun s hs=>⟨hs.1,by linarith [hη.1,hs.2]⟩
   have hΦc : CO Φ (Icc a (t - η)) :=
    (coExp.comp (cCn.sub cId).neg).continuousOn.smul
     (cAcO
      (fun s hs=>(hasDerivAt_heat (by linarith [hη.1,hs.2])).continuousAt.comp (cAc.sub cAt))
      (hwc.mono (hsubIco.trans (iIcoR ht.2.le))))
   have hψ_sub : IntervalIntegrable ψ volume a (t - η) :=
    (hψ_cont.mono hsubIco).intervalIntegrable_of_Icc hle
   have hΨ_int : IntervalIntegrable Ψ volume a (t - η) := by
    have hSψ := (iiIoc hle).mpr
     (S.integrable_comp ((iiIoc hle).mp hψ_sub))
    refine hSψ.congr_ae ?_
    rw [uIoc_of_le hle,← mRc iAo]
    filter_upwards [aRm mIo] with s hs
    exact (hΨ_eq_S s ⟨hs.1,by linarith [hη.1,hs.2]⟩).symm
   have hftc := ftcI hle hΦc
    (fun s hs=>hΦ_deriv s ⟨hs.1,by linarith [hη.1,hs.2]⟩) hΨ_int
   have hcomm : (∫ s in a..(t - η),Ψ s)=S (∫ s in a..(t - η),ψ s) := by
    rw [← S.intervalIntegral_comp_comm hψ_sub,
     iOl hle,iOl hle,
     ← mRc iAo]
    refine iCa2 ?_
    filter_upwards [aRm mIo] with s hs
    exact hΨ_eq_S s ⟨hs.1,by linarith [hη.1,hs.2]⟩
   rw [hcomm] at hftc
   exact hftc.symm
  have h0_id : Tendsto (fun η : ℝ=>η) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) :=
   tendsto_id.mono_left nWl
  have htsub : Tendsto (fun η : ℝ=>t - η) (𝓝[>] 0) (𝓝 t) := by
   have h := (tCn (x := t)).sub h0_id;rwa [sZ] at h
  have hlim_rhs : Tendsto (fun η=>S (∫ s in a..(t - η),ψ s)) (𝓝[>] 0) (𝓝 (S (∫ s in a..t,ψ s))) := by
   have hprim : CO (fun x=>∫ s in a..x,ψ s) (Icc a t) := by
    simpa [uOl ht.1.le] using
     cPi' (μ := volume) (a := a) (b₁ := a) (b₂ := t)
      hψ_int (by simp)
   have hmem : ∀ᶠ η in 𝓝[>] (0:ℝ),t - η ∈ Icc a t := by
    filter_upwards [iMn hta] with η hη;exact ⟨by linarith [hη.2],by linarith [hη.1]⟩
   exact S.continuous.continuousAt.tendsto.comp
    ((hprim t ⟨ht.1.le,le_rfl⟩).tendsto.comp
     (tNw _ htsub hmem))
  have hlim_lhs : Tendsto (fun η=>Φ (t - η) - Φ a) (𝓝[>] 0) (𝓝 (P (w t) - Φ a)) := by
   have hw_lim : Tendsto (fun η=>w (t - η)) (𝓝[>] 0) (𝓝 (w t)) := by
    have hmem : ∀ᶠ η in 𝓝[>] (0:ℝ),t - η ∈ Ico a b := by
     filter_upwards [iMn hta] with η hη;exact ⟨by linarith [hη.2],by linarith [hη.1,ht.2]⟩
    exact (hwc t (iicS ht)).tendsto.comp
     (tNw _ htsub hmem)
   have hh_lim : Tendsto (fun η=>heat S η (w (t - η))) (𝓝[>] 0) (𝓝 (P (w t))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 := Metric.tendsto_nhds.mp (thz (w t)) (ε / 2) (by positivity)
    have h2 := Metric.tendsto_nhds.mp hw_lim (ε / 2) (by positivity)
    filter_upwards [h1,h2,smN] with η hη1 hη2 hη0
    rw [dEn] at hη1 hη2 ⊢
    have hle : ‖heat S η (w (t - η)) - heat S η (w t)‖ ≤ ‖w (t - η) - w t‖ := by
     rw [← map_sub]
     exact ((heat S η).le_opNorm _).trans
      (by simpa using mNr (nhLe S hη0.le) (nNn _))
    calc ‖heat S η (w (t - η)) - P (w t)‖
         =‖(heat S η (w (t - η)) - heat S η (w t))+(heat S η (w t) - P (w t))‖ := by abel_nf
         _ ≤ ‖heat S η (w (t - η)) - heat S η (w t)‖+‖heat S η (w t) - P (w t)‖ := nAl _ _
         _ < ε / 2+ε / 2 := by linarith
         _ = ε := by ring
   have hexp_lim : Tendsto (fun η : ℝ=>exp (-η)) (𝓝[>] 0) (𝓝 (1:ℝ)) := by
    have h : Tendsto (fun η : ℝ=>exp (-η)) (𝓝[>] 0) (𝓝 (exp (-0))) :=
     (coExp.comp continuous_neg).continuousAt.tendsto.mono_left nWl
    simpa using h
   have hΦ_lim : Tendsto (fun η=>Φ (t - η)) (𝓝[>] 0) (𝓝 (P (w t))) := by
    have h := hexp_lim.smul hh_lim
    rw [one_smul] at h
    refine h.congr fun η=>?_
    have hsub : t - (t - η)=η := by ring
    change (exp (-η) : ℝ) • heat S η (w (t - η)) =
     (exp (-(t - (t - η))) : ℝ) • heat S (t - (t - η)) (w (t - η))
    rw [hsub]
   exact hΦ_lim.sub tCn
  have hev : (fun η=>Φ (t - η) - Φ a) =ᶠ[𝓝[>] 0] fun η=>S (∫ s in a..(t - η),ψ s) := by
   filter_upwards [iMn hta] with η hη;exact hftc_eta η hη
  exact eq_add_of_sub_eq' (tendsto_nhds_unique (hlim_lhs.congr' hev) hlim_rhs)
 have cWt1 : CO (d1 (W · t)) Q1 :=
  (show CD ℝ 1 (d1 (W · t)) Q1 from
   (hW.2.1 t ht).derivWithin (udQ) (by norm_num)).continuousOn
 have cWt2 : CO (d2 (W · t)) Q1 :=
  (show CD ℝ 0 (d2 (W · t)) Q1 from
   (show CD ℝ 1 (d1 (W · t)) Q1 from
    (hW.2.1 t ht).derivWithin (udQ) (by norm_num)).derivWithin
    (udQ) (by norm_num)).continuousOn
 have cLt : CO (fun q=>-L1 (W · t) q) Q1 :=
  (coC.mul ((coI.mul cWt2).add cWt1)).neg
 have hPt : P (w t)=S (oR (fun q=>-L1 (W · t) q) cLt) := by
  have hwt : w t=oR (W · t) (hW.2.1 t ht).continuousOn := by
   dsimp only [w,sR];rw [dif_pos (iicS ht)]
  rw [hwt];exact (SoRL (hW.2.1 t ht) (hW_bc t ht)).symm
 have hΦa : Φ a=S ((exp (-(t - a)) : ℝ) • gen S (t - a) (w a)) := by
  dsimp only [Φ];rw [hsmul];congr 1
  show heat S (t - a) (w a)=(S*gen S (t - a)) (w a)
  rw [← hEmg S isaS hta]
 have hS_eq : S (oR (fun q=>-L1 (W · t) q) cLt -
   ((exp (-(t - a)) : ℝ) • gen S (t - a) (w a)+∫ s in a..t,ψ s))=0 := by
  rw [map_sub,map_add,← hPt,← hΦa,hduhamel];abel
 have hP_arg : P (oR (fun q=>-L1 (W · t) q) cLt -
   ((exp (-(t - a)) : ℝ) • gen S (t - a) (w a)+∫ s in a..t,ψ s)) =
   oR (fun q=>-L1 (W · t) q) cLt -
   ((exp (-(t - a)) : ℝ) • gen S (t - a) (w a)+∫ s in a..t,ψ s) := by
  have hP_lap : P (oR (fun q=>-L1 (W · t) q) cLt)=oR (fun q=>-L1 (W · t) q) cLt := by
   rw [P_apply,iooR]
   have hWd1 : CD ℝ 1 (d1 (W · t)) Q1 :=
    (hW.2.1 t ht).derivWithin (udQ) (by norm_num)
   have hftc := ftcI z1
    ((coC.mul coI).mul cWt1)
    (fun x hx=>(((hdI x).const_mul (-4)).mul (hdQ hWd1 hx)).congr_deriv
     (by simp only [id_eq,L1,d2,d1];ring))
    (ii1 cLt)
   simp only [pMa,id_eq,hW_bc t ht,mZ,zM,sS] at hftc
   rw [hftc];simp
  have hP_gen : ∀ {τ : ℝ},0 < τ → P*gen S τ=gen S τ := by
   intro τ hτ
   have hPc : Pc*gen S τ=0 := by
    rw [gen_eq_heat_mul_gen_half hτ,← mAs,Pc_mul_heat (hfP hτ),zM]
   rw [P,sub_mul,oM,hPc,sZ]
  have hP_init : P ((exp (-(t - a)) : ℝ) • gen S (t - a) (w a)) =
    (exp (-(t - a)) : ℝ) • gen S (t - a) (w a) := by
   rw [hsmul];congr 1
   exact cAg (fun T : H →L[ℂ] H=>T (w a)) (hP_gen hta)
  have hP_int : P (∫ s in a..t,ψ s)=∫ s in a..t,ψ s := by
   rw [← P.intervalIntegral_comp_comm hψ_int,
    iOl ht.1.le,iOl ht.1.le,
    ← mRc iAo]
   refine iCa2 ?_
   filter_upwards [aRm mIo] with s hs
   dsimp only [ψ];rw [hsmul];congr 1
   show (P*(gen S (t - s)*star B)) (g s)=(gen S (t - s)*star B) (g s)
   rw [← mAs,hP_gen (sbP.mpr hs.2)]
  rw [map_sub,map_add,hP_lap,hP_init,hP_int]
 have hEq : oR (fun q=>-L1 (W · t) q) cLt =
   (exp (-(t - a)) : ℝ) • gen S (t - a) (w a)+∫ s in a..t,ψ s :=
  sub_eq_zero.mp (Sinj hS_eq hP_arg)
 have hnorm_t : ‖oR (fun q=>-L1 (W · t) q) cLt‖=√(∫ q in (0:ℝ)..1,L1 (W · t) q^2) := by
  have hsq := noR cLt
  have hneg : (fun q=>(-L1 (W · t) q)^2)=fun q=>L1 (W · t) q^2 := by ext q;ring
  rw [hneg] at hsq;rw [← hsq,sSq (nNn _)]
 rw [← hnorm_t,hEq]
 have h1 : ‖(exp (-(t - a)) : ℝ) • gen S (t - a) (w a)‖ ≤ ‖gen S (t - a) (w a)‖ := by
  rw [norm_smul,rNa,aOp (eP _)]
  have hexp1 : exp (-(t - a)) ≤ 1 := eLo.mpr (by linarith)
  calc exp (-(t - a))*‖gen S (t - a) (w a)‖
        ≤ 1*‖gen S (t - a) (w a)‖ := mNr hexp1 (nNn _)
       _ = ‖gen S (t - a) (w a)‖ := oM _
 have h2 : ‖∫ s in a..t,ψ s‖ ≤ 2*√(t - a)*MV := by
  have hi := nIl (f := ψ) (μ := volume) ht.1.le
  have hmono : (∫ s in a..t,‖ψ s‖) ≤ ∫ s in a..t,(1 / √(t - s))*MV := by
   refine iMar ht.1.le hψ_int.norm hdom_int ?_
   rw [← mRc iAc]
   filter_upwards [aRm mIo] with s hs
   exact hψ_bd s (iicS hs)
  linarith [hi,hmono,hdom_val]
 exact (nAl _ _).trans (aLa h1 h2)
theorem dWL2 {a b t : ℝ} (hab : a < b) (ht : t ∈ Ioo a b)
  {W V : ℝ → ℝ → ℝ} (hW : C21_1D (Ioo a b) (Ico a b) W)
  (hW_bc : ∀ s ∈ Ioo a b,d1 (W · s) 1=0)
  (hV : CO (uncurry V) (Q1 ×ˢ Ico a b))
  (hWeq : ∀ q ∈ Ico (0:ℝ) 1,∀ s ∈ Ioo a b,deriv (W q) s=L1 (W · s) q - W q s+V q s)
  {g : ℝ → H} (hgc : CO g (Ico a b)) {MV : ℝ}
  (hg_bd : ∀ s ∈ Ico a b,‖g s‖ ≤ MV)
  (hPV : ∀ s,∀ hs : s ∈ Ioo a b,
   P (oR (V · s) ((slQ hV (iicS hs))))=(star B) (g s)) :
  √(∫ q in (0:ℝ)..1,L1 (W · t) q^2) ≤
   (1 / (t - a))*√(∫ q in (0:ℝ)..1,W q a^2)+2*√(t - a)*MV := by
 have hgen := dWLg hab ht hW hW_bc hV hWeq hgc hg_bd hPV
 have hta : 0 < t - a := sbP.mpr ht.1
 have hcs_wa : CO (W · a) Q1 :=
  hW.1.comp (cId.prodMk cCn).continuousOn (fun _ hq=>⟨hq,⟨le_rfl,hab⟩⟩)
 have hwa : sR hW.1 a=oR (W · a) hcs_wa := by dsimp only [sR];rw [dif_pos ⟨le_rfl,hab⟩]
 have hwa_norm : ‖sR hW.1 a‖=√(∫ q in (0:ℝ)..1,W q a^2) := by
  rw [hwa,← sSq (nNn _),noR]
 have hgn : ‖gen S (t - a) (sR hW.1 a)‖ ≤ (1 / (t - a))*√(∫ q in (0:ℝ)..1,W q a^2) := by
  rw [← hwa_norm]
  exact ((gen S (t - a)).le_opNorm _).trans (mNr (ResolventHeat.norm_gen_le S hta) (nNn _))
 linarith
theorem dWL0 {T_end t : ℝ} (ht : t ∈ Ioo 0 T_end)
  {W₀ : ℝ → ℝ} (hW₀ : CD ℝ 2 W₀ Q1) (hW₀_bc : d1 W₀ 1=0)
  {W V : ℝ → ℝ → ℝ} (hW : C21_1D (Ioo 0 T_end) (Ico 0 T_end) W)
  (hW_bc : ∀ s ∈ Ioo 0 T_end,d1 (W · s) 1=0)
  (hW_ini : ∀ q ∈ Ico (0:ℝ) 1,W q 0=W₀ q)
  (hV : CO (uncurry V) (Q1 ×ˢ Ico 0 T_end))
  (hWeq : ∀ q ∈ Ico (0:ℝ) 1,∀ s ∈ Ioo 0 T_end,deriv (W q) s=L1 (W · s) q - W q s+V q s)
  {g : ℝ → H} {MV : ℝ} (_hMV : 0 ≤ MV)
  (hgc : CO g (Ico 0 T_end))
  (hg_eq : ∀ s (hs : s ∈ Ioo 0 T_end),
   P (oR (V · s) ((slQ hV (iicS hs))))=star B (g s))
  (hg_bd : ∀ s ∈ Ico 0 T_end,‖g s‖ ≤ MV) :
  √(∫ q in (0:ℝ)..1,L1 (W · t) q^2) ≤
   √(∫ q in (0:ℝ)..1,L1 W₀ q^2)+2*√t*MV := by
 have hgen := dWLg (ht.1.trans ht.2) ht hW hW_bc hV hWeq hgc hg_bd hg_eq
 rw [sZ] at hgen
 have hw0_eq : sR hW.1 0=oR W₀ hW₀.continuousOn := by
  have h0 : (0:ℝ) ∈ Ico 0 T_end := ⟨le_rfl,ht.1.trans ht.2⟩
  dsimp only [sR];rw [dif_pos h0]
  apply oRc;intro q hq
  have cl : closure (Ico (0:ℝ) 1)=Q1 := closure_Ico (by norm_num : (0:ℝ) ≠ 1)
  have c0 : CO (W · 0) Q1 :=
   (slQ hW.1 (h0))
  exact eoCl hW_ini c0 hW₀.continuousOn iCco cl.ge ⟨hq.1.le,hq.2⟩
 have cW01 : CO (d1 W₀) Q1 :=
  (show CD ℝ 1 (d1 W₀) Q1 from hW₀.derivWithin (udQ) (by norm_num)).continuousOn
 have cW02 : CO (d2 W₀) Q1 :=
  (show CD ℝ 0 (d2 W₀) Q1 from
   (show CD ℝ 1 (d1 W₀) Q1 from hW₀.derivWithin (udQ) (by norm_num)).derivWithin
    (udQ) (by norm_num)).continuousOn
 have cL0 : CO (fun q=>-L1 W₀ q) Q1 :=
  (coC.mul ((coI.mul cW02).add cW01)).neg
 have hgen_eq : gen S t (sR hW.1 0)=heat S t (oR (fun q=>-L1 W₀ q) cL0) := by
  rw [hw0_eq]
  have hPgen : gen S t*P=gen S t := by
   have hPc : gen S t*Pc=0 := by
    rw [gen_eq_gen_mul_heat_half ht.1,mAs,heat_mul_Pc (hfP ht.1),mZ]
   rw [P,mul_sub,mO,hPc,sZ]
  have h1 : gen S t (oR W₀ hW₀.continuousOn)=gen S t (P (oR W₀ hW₀.continuousOn)) :=
   (cAg (fun T : H →L[ℂ] H=>T (oR W₀ hW₀.continuousOn)) hPgen).symm
  rw [h1,← SoRL hW₀ hW₀_bc]
  show (gen S t*S) _ = heat S t _
  rw [← hEgm ht.1]
 have hnorm_0 : ‖oR (fun q=>-L1 W₀ q) cL0‖=√(∫ q in (0:ℝ)..1,L1 W₀ q^2) := by
  have hsq := noR cL0
  have hneg : (fun q=>(-L1 W₀ q)^2)=fun q=>L1 W₀ q^2 := by ext q;ring
  rw [hneg] at hsq;rw [← hsq,sSq (nNn _)]
 have h1 : ‖gen S t (sR hW.1 0)‖ ≤ √(∫ q in (0:ℝ)..1,L1 W₀ q^2) := by
  rw [hgen_eq,← hnorm_0]
  exact ((heat S t).le_opNorm _).trans
   (by simpa using mNr (nhLe S ht.1.le) (nNn _))
 linarith
end
end SogaDuhamel
namespace SogaAPriori
open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal InnerProductSpace
open ResolventHeat DiskOperator SogaRadial SogaBridge SogaDuhamel
noncomputable section
private def evalOneRe : H →L[ℝ] ℝ :=
 LinearMap.mkContinuous
  { toFun := fun v=>(⟪one,v⟫_ℂ).re
    map_add' := fun x y=>by simp [inner_add_right]
    map_smul' := fun r x=>by
     change (⟪one,(r : ℝ) • x⟫_ℂ).re=r*(⟪one,x⟫_ℂ).re
     have h : (r : ℝ) • x=(r : ℂ) • x := (algebraMap_smul ℂ r x).symm
     rw [h,inner_smul_right]
     simp }
  1 (fun v=>by
   change |(⟪one,v⟫_ℂ).re| ≤ 1*‖v‖
   calc |(⟪one,v⟫_ℂ).re| ≤ ‖⟪one,v⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖one‖*‖v‖ := norm_inner_le_norm one v
        _ = 1*‖v‖ := by rw [DiskOperator.norm_one])
private lemma evalOneRe_ofReal {f : ℝ → ℝ} (hf : CO f Q1) :
  evalOneRe (oR f hf)=∫ q in (0:ℝ)..1,f q := by
 change (⟪one,oR f hf⟫_ℂ).re=∫ q in (0:ℝ)..1,f q
 rw [iooR]
 simp
private lemma int_Q1 {f : ℝ → ℝ} (hf : CO f Q1) :
  IntervalIntegrable f volume 0 1 :=
 (ii1 hf)
private lemma sR_eq_ap {J : Set ℝ} {F : ℝ → ℝ → ℝ}
  (hF : CO (uncurry F) (Q1 ×ˢ J)) {t : ℝ} (ht : t ∈ J)
  (hcs : CO (F · t) Q1) :
  sR hF t=oR (F · t) hcs := by
 dsimp only [sR]
 rw [dif_pos ht]
theorem cIQ {J : Set ℝ} {F : ℝ → ℝ → ℝ}
  (hF : CO (uncurry F) (Q1 ×ˢ J)) :
  CO (fun t=>∫ q in (0:ℝ)..1,F q t) J := by
 have hc : CO (fun t=>evalOneRe (sR hF t)) J :=
  evalOneRe.continuous.comp_continuousOn (coRt hF)
 refine hc.congr fun t ht=>?_
 have hcs : CO (F · t) Q1 :=
  (slQ hF (ht))
 dsimp only
 rw [sR_eq_ap hF ht hcs,evalOneRe_ofReal]
theorem iHd {I : Set ℝ} (hIo : IsOpen I) {t : ℝ} (ht : t ∈ I)
  {F : ℝ → ℝ → ℝ} (hF : CO (uncurry F) (Q1 ×ˢ I))
  (hFt : ∀ q ∈ Q1,CD ℝ 1 (F q) I)
  (hFdt : CO (fun p : ℝ × ℝ=>deriv (F p.1) p.2) (Q1 ×ˢ I)) :
  HasDerivAt (fun s=>∫ q in (0:ℝ)..1,F q s) (∫ q in (0:ℝ)..1,deriv (F q) t) t := by
 have hcs_d : CO (fun q=>deriv (F q) t) Q1 :=
  (slQ hFdt (ht))
 have hd : HasDerivAt (fun s=>evalOneRe (sR hF s))
   (evalOneRe (oR (fun q=>deriv (F q) t) hcs_d)) t :=
  evalOneRe.hasFDerivAt.comp_hasDerivAt t (hdRt hIo ht hF hFt hFdt)
 rw [evalOneRe_ofReal] at hd
 refine hd.congr_of_eventuallyEq ?_
 filter_upwards [hIo.mem_nhds ht] with s hs
 have hcs : CO (F · s) Q1 :=
  (slQ hF (hs))
 rw [sR_eq_ap hF hs hcs,evalOneRe_ofReal]
theorem asaL {f : ℝ → ℝ} (hf : CD ℝ 2 f Q1) :
  ∀ q ∈ Q1,|f q - ∫ x in (0:ℝ)..1,f x| ≤ (1 / 2)*√(∫ x in (0:ℝ)..1,L1 f x^2) := by
 have h1 : CD ℝ 1 (d1 f) Q1 :=
  hf.derivWithin (udQ) (by norm_num)
 have hc1 : CO (d1 f) Q1 := h1.continuousOn
 have hL : CO (L1 f) Q1 := by
  have hc2 : CO (d2 f) Q1 :=
   (show CD ℝ 0 (d2 f) Q1 from
    h1.derivWithin (udQ) (by norm_num)).continuousOn
  exact coC.mul ((coI.mul hc2).add hc1)
 let N := √(∫ x in (0:ℝ)..1,L1 f x^2)
 have hN : 0 ≤ N := sNn _
 have hdiff : ∀ a b,a ∈ Q1 → b ∈ Q1 → |f a - f b| ≤ (1 / 2)*N := by
  intro a b ha hb
  suffices hle : ∀ u v,u ∈ Q1 → v ∈ Q1 → u ≤ v → |f v - f u| ≤ (1 / 2)*N by
   rcases le_total a b with hab | hba
   · rw [abs_sub_comm];exact hle a b ha hb hab
   · exact hle b a hb ha hba
  intro u v hu hv huv
  have hftc : (∫ x in u..v,d1 f x)=f v - f u :=
   ftcI huv
    (hf.continuousOn.mono (iIcc hu.1 hv.2))
    (fun x hx=>hdQ (hf.of_le (by norm_num))
     ⟨lLt hu.1 hx.1,lLl hx.2 hv.2⟩)
    ((hc1.mono (iIcc hu.1 hv.2)).intervalIntegrable_of_Icc huv)
  rw [← hftc]
  have h1_le : |∫ x in u..v,d1 f x| ≤ ∫ x in u..v,|d1 f x| :=
   by simpa [rNa] using
    nIl (f := d1 f) (μ := volume) huv
  have h2_le : (∫ x in u..v,|d1 f x|) ≤ ∫ x in (0:ℝ)..1,|d1 f x| := by
   have habs_int : IntervalIntegrable (fun x=>|d1 f x|) volume 0 1 := int_Q1 hc1.abs
   have h0u : 0 ≤ ∫ x in (0:ℝ)..u,|d1 f x| :=
    iNn hu.1 (fun x _=>aNn (d1 f x))
   have hv1 : 0 ≤ ∫ x in v..1,|d1 f x| :=
    iNn hv.2 (fun x _=>aNn (d1 f x))
   have hsp1 := iAa
    (habs_int.mono_set (uSu lMu (by simpa [uOl z1] using hu)))
    (habs_int.mono_set (uSu (by simpa [uOl z1] using hu)
     (by simpa [uOl z1] using hv)))
   have hsp2 := iAa
    (habs_int.mono_set (uSu lMu (by simpa [uOl z1] using hv)))
    (habs_int.mono_set (uSu (by simpa [uOl z1] using hv) rMu))
   linarith
  have hdom_int : IntervalIntegrable (fun x : ℝ=>(1 / 4)*N*x^(-(1 / 2 : ℝ))) volume 0 1 :=
   (iiRp' (by norm_num)).const_mul ((1 / 4)*N)
  have hdom_val : (∫ x in (0:ℝ)..1,(1 / 4)*N*x^(-(1 / 2 : ℝ)))=(1 / 2)*N := by
   rw [iCm,iRp (Or.inl (by norm_num))]
   norm_num;ring
  have h3_le : (∫ x in (0:ℝ)..1,|d1 f x|) ≤ ∫ x in (0:ℝ)..1,(1 / 4)*N*x^(-(1 / 2 : ℝ)) := by
   refine iMar z1
    (int_Q1 hc1.abs) hdom_int ?_
   rw [← mRc iAc]
   filter_upwards [aRm mIo] with x hx
   have hbd := sqdL hf ⟨hx.1.le,hx.2.le⟩
   have hsqx : 0 < √x := sP.mpr hx.1
   rw [aM,aOp hsqx] at hbd
   have hdiv : |d1 f x| ≤ (1 / 4)*N / √x := by
    rw [le_div_iff₀ hsqx]
    linarith [mul_comm (√x) |d1 f x|]
   have hrp : (1 / 4)*N / √x=(1 / 4)*N*x^(-(1 / 2 : ℝ)) := by
    rw [div_eq_mul_inv,sEr,← rPn hx.1.le]
   linarith
  linarith
 intro q hq
 have heq : f q - ∫ x in (0:ℝ)..1,f x=∫ x in (0:ℝ)..1,(f q - f x) := by
  rw [iSb iiC (ii1 hf.continuousOn)]
  simp
 rw [heq]
 have hnorm := nIc (a := (0:ℝ)) (b := 1)
  (C := (1 / 2)*N) (fun x hx=>by
   have hxQ : x ∈ Q1 := by
    have : x ∈ Ioc (0:ℝ) 1 := by simpa [uIoc_of_le z1] using hx
    exact ⟨this.1.le,this.2⟩
   rw [rNa];exact hdiff q x hq hxQ)
 simpa [rNa] using hnorm
structure Sol1D (S : ℝ) (U₀ V₀ W₀ : ℝ → ℝ) (U V W : ℝ → ℝ → ℝ) : Prop where
 hS : 0 < S
 hU₀ : CD ℝ 2 U₀ Q1
 hV₀ : CD ℝ 1 V₀ Q1
 hW₀ : CD ℝ 2 W₀ Q1
 hU₀_pos : ∀ q ∈ Q1,0 < U₀ q
 hV₀_pos : ∀ q ∈ Q1,0 < V₀ q
 hW₀_pos : ∀ q ∈ Q1,0 < W₀ q
 hU₀_bc : d1 U₀ 1=0
 hW₀_bc : d1 W₀ 1=0
 hU : C21_1D (Ioo 0 S) (Ico 0 S) U
 hW : C21_1D (Ioo 0 S) (Ico 0 S) W
 hV_cont : CO (uncurry V) (Q1 ×ˢ Ico 0 S)
 hV_sp : ∀ t ∈ Ioo 0 S,CD ℝ 1 (V · t) Q1
 hV_d1c : CO (fun p : ℝ × ℝ=>d1 (V · p.2) p.1) (Q1 ×ˢ Ioo 0 S)
 hV_tm : ∀ q ∈ Q1,CD ℝ 1 (V q) (Ico 0 S)
 hV_dtc : CO (fun p : ℝ × ℝ=>derivWithin (V p.1) (Ico 0 S) p.2) (Q1 ×ˢ Ico 0 S)
 hW_spJ : ∀ t ∈ Ico 0 S,CD ℝ 1 (W · t) Q1
 hW_d1J : CO (fun p : ℝ × ℝ=>d1 (W · p.2) p.1) (Q1 ×ˢ Ico 0 S)
 hpos : ∀ q ∈ Q1,∀ t ∈ Ioo 0 S,0 < U q t ∧ 0 < V q t ∧ 0 < W q t
 hpde : ∀ q ∈ Ico (0:ℝ) 1,∀ t ∈ Ioo 0 S,
  deriv (U q) t=4*(q*d2 (U · t) q+d1 (U · t) q -
   q*d1 (U · t) q*d1 (W · t) q - U q t*(q*d2 (W · t) q+d1 (W · t) q)) ∧
  deriv (V q) t=-V q t+U q t ∧
  deriv (W q) t=L1 (W · t) q - W q t+V q t
 hbc : ∀ t ∈ Ioo 0 S,d1 (U · t) 1=0 ∧ d1 (W · t) 1=0
 hini : ∀ q ∈ Ico (0:ℝ) 1,U q 0=U₀ q ∧ V q 0=V₀ q ∧ W q 0=W₀ q
namespace Sol1D
variable {S : ℝ} {U₀ V₀ W₀ : ℝ → ℝ} {U V W : ℝ → ℝ → ℝ}
lemma ini_Q1 (h : Sol1D S U₀ V₀ W₀ U V W) :
  ∀ q ∈ Q1,U q 0=U₀ q ∧ V q 0=V₀ q ∧ W q 0=W₀ q := by
 have cl : closure (Ico (0:ℝ) 1)=Q1 := closure_Ico (by norm_num : (0:ℝ) ≠ 1)
 have h0 : (0:ℝ) ∈ Ico 0 S := ⟨le_rfl,h.hS⟩
 have cU : CO (U · 0) Q1 := (slQ h.hU.1 (h0))
 have cV : CO (V · 0) Q1 := (slQ h.hV_cont (h0))
 have cW : CO (W · 0) Q1 := (slQ h.hW.1 (h0))
 intro q hq
 exact ⟨eoCl (fun r hr=>(h.hini r hr).1) cU h.hU₀.continuousOn iCco cl.ge hq,
  eoCl (fun r hr=>(h.hini r hr).2.1) cV h.hV₀.continuousOn iCco cl.ge hq,
  eoCl (fun r hr=>(h.hini r hr).2.2) cW h.hW₀.continuousOn iCco cl.ge hq⟩
lemma pos_J (h : Sol1D S U₀ V₀ W₀ U V W) :
  ∀ q ∈ Q1,∀ t ∈ Ico 0 S,0 < U q t ∧ 0 < V q t ∧ 0 < W q t := by
 intro q hq t ht
 rcases ht.1.eq_or_lt with rfl | htp
 · obtain ⟨h1,h2,h3⟩ := h.ini_Q1 q hq
   rw [h1,h2,h3]
   exact ⟨h.hU₀_pos q hq,h.hV₀_pos q hq,h.hW₀_pos q hq⟩
 · exact h.hpos q hq t ⟨htp,ht.2⟩
lemma V_deriv_Ioo (h : Sol1D S U₀ V₀ W₀ U V W) :
  CO (fun p : ℝ × ℝ=>deriv (V p.1) p.2) (Q1 ×ˢ Ioo 0 S) := by
 refine (h.hV_dtc.mono (pmR iicS)).congr fun p hp=>?_
 exact (dwMn (Ico_mem_nhds hp.2.1 hp.2.2)).symm
lemma pde_Q1 (h : Sol1D S U₀ V₀ W₀ U V W) {t : ℝ} (ht : t ∈ Ioo 0 S) :
  ∀ q ∈ Q1,
   deriv (U q) t=4*(q*d2 (U · t) q+d1 (U · t) q -
    q*d1 (U · t) q*d1 (W · t) q - U q t*(q*d2 (W · t) q+d1 (W · t) q)) ∧
   deriv (V q) t=-V q t+U q t ∧
   deriv (W q) t=L1 (W · t) q - W q t+V q t := by
 have cl : closure (Ico (0:ℝ) 1)=Q1 := closure_Ico (by norm_num : (0:ℝ) ≠ 1)
 have htJ : t ∈ Ico 0 S := iicS ht
 have cU : CO (U · t) Q1 := (h.hU.2.1 t ht).continuousOn
 have cV : CO (V · t) Q1 := (h.hV_sp t ht).continuousOn
 have cW : CO (W · t) Q1 := (h.hW.2.1 t ht).continuousOn
 have cU1 : CO (d1 (U · t)) Q1 :=
  (slQ h.hU.2.2.1 (ht))
 have cU2 : CO (d2 (U · t)) Q1 :=
  (slQ h.hU.2.2.2.1 (ht))
 have cW1 : CO (d1 (W · t)) Q1 :=
  (slQ h.hW.2.2.1 (ht))
 have cW2 : CO (d2 (W · t)) Q1 :=
  (slQ h.hW.2.2.2.1 (ht))
 have cUt : CO (fun q=>deriv (U q) t) Q1 :=
  (slQ h.hU.2.2.2.2.2 (ht))
 have cVt : CO (fun q=>deriv (V q) t) Q1 :=
  (slQ h.V_deriv_Ioo (ht))
 have cWt : CO (fun q=>deriv (W q) t) Q1 :=
  (slQ h.hW.2.2.2.2.2 (ht))
 have cRHS_U : CO (fun q=>4*(q*d2 (U · t) q+d1 (U · t) q -
   q*d1 (U · t) q*d1 (W · t) q - U q t*(q*d2 (W · t) q+d1 (W · t) q))) Q1 :=
  coC.mul ((((coI.mul cU2).add cU1).sub
   ((coI.mul cU1).mul cW1)).sub (cU.mul ((coI.mul cW2).add cW1)))
 have cRHS_V : CO (fun q=>-V q t+U q t) Q1 := cV.neg.add cU
 have cRHS_W : CO (fun q=>L1 (W · t) q - W q t+V q t) Q1 :=
  ((coC.mul ((coI.mul cW2).add cW1)).sub cW).add cV
 intro q hq
 exact ⟨eoCl (fun r hr=>(h.hpde r hr t ht).1) cUt cRHS_U iCco cl.ge hq,
  eoCl (fun r hr=>(h.hpde r hr t ht).2.1) cVt cRHS_V iCco cl.ge hq,
  eoCl (fun r hr=>(h.hpde r hr t ht).2.2) cWt cRHS_W iCco cl.ge hq⟩
lemma hasDerivAt_flux_U (h : Sol1D S U₀ V₀ W₀ U V W) {t : ℝ} (ht : t ∈ Ioo 0 S)
  {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
  HasDerivAt (fun x=>4*x*(d1 (U · t) x - U x t*d1 (W · t) x)) (deriv (U q) t) q := by
 have hU1 : CD ℝ 1 (d1 (U · t)) Q1 :=
  (h.hU.2.1 t ht).derivWithin (udQ) (by norm_num)
 have hW1 : CD ℝ 1 (d1 (W · t)) Q1 :=
  (h.hW.2.1 t ht).derivWithin (udQ) (by norm_num)
 have dU := hdQ ((h.hU.2.1 t ht).of_le (by norm_num)) hq
 have dU1 := hdQ hU1 hq
 have dW1 := hdQ hW1 hq
 have hprod := ((hdI q).const_mul 4).mul (dU1.sub (dU.mul dW1))
 refine hprod.congr_deriv ?_
 rw [(h.pde_Q1 ht q (iicC hq)).1]
 simp only [Pi.sub_apply,pMa,id_eq,d2,d1];ring
theorem mass_U (h : Sol1D S U₀ V₀ W₀ U V W) :
  ∀ t ∈ Ico 0 S,(∫ q in (0:ℝ)..1,U q t)=∫ q in (0:ℝ)..1,U₀ q := by
 let M (t : ℝ) := ∫ q in (0:ℝ)..1,U q t
 have hMc : CO M (Ico 0 S) := cIQ h.hU.1
 have hMd : ∀ t ∈ Ioo 0 S,HasDerivAt M 0 t := by
  intro t ht
  have hU_Ioo : CO (uncurry U) (Q1 ×ˢ Ioo 0 S) :=
   h.hU.1.mono (pmR iicS)
  have hd := iHd ioO ht hU_Ioo h.hU.2.2.2.2.1 h.hU.2.2.2.2.2
  have hzero : (∫ q in (0:ℝ)..1,deriv (U q) t)=0 := by
   have cU1 : CO (d1 (U · t)) Q1 :=
    (slQ h.hU.2.2.1 (ht))
   have cW1 : CO (d1 (W · t)) Q1 :=
    (slQ h.hW.2.2.1 (ht))
   have cUt : CO (fun q=>deriv (U q) t) Q1 :=
    (slQ h.hU.2.2.2.2.2 (ht))
   have cF : CO (fun x=>4*x*(d1 (U · t) x - U x t*d1 (W · t) x)) Q1 :=
    (coC.mul coI).mul (cU1.sub ((h.hU.2.1 t ht).continuousOn.mul cW1))
   have hftc := ftcI z1
    cF (fun x hx=>h.hasDerivAt_flux_U ht hx) (ii1 cUt)
   rw [hftc,(h.hbc t ht).1,(h.hbc t ht).2];ring
  rwa [hzero] at hd
 intro t ht
 have hM0 : M 0=∫ q in (0:ℝ)..1,U₀ q := by
  refine iCg fun q hq=>?_
  have hq' : q ∈ Q1 := by simpa [uOl z1] using hq
  exact (h.ini_Q1 q hq').1
 rw [← hM0]
 rcases ht.1.eq_or_lt with rfl | htp
 · rfl
 · have hcc : Icc 0 t ⊆ Ico 0 S := fun s hs=>⟨hs.1,lLt hs.2 ht.2⟩
   have hsub := ftcI ht.1
    (hMc.mono hcc) (fun s hs=>hMd s ⟨hs.1,hs.2.trans ht.2⟩) iiC
   simp only [intervalIntegral.integral_zero] at hsub
   linarith
theorem V_duhamel (h : Sol1D S U₀ V₀ W₀ U V W) :
  ∀ q ∈ Q1,∀ t ∈ Ico 0 S,
   V q t=exp (-t)*V₀ q+∫ s in (0:ℝ)..t,exp (-(t - s))*U q s := by
 intro q hq t ht
 rcases ht.1.eq_or_lt with rfl | htp
 · simp [(h.ini_Q1 q hq).2.1]
 · have hcc : Icc 0 t ⊆ Ico 0 S := fun s hs=>⟨hs.1,lLt hs.2 ht.2⟩
   have cV : CO (V q) (Icc 0 t) :=
    (h.hV_cont.comp (cCn.prodMk cId).continuousOn (fun _ hs=>⟨hq,hcc hs⟩))
   have cU : CO (U q) (Icc 0 t) :=
    (h.hU.1.comp (cCn.prodMk cId).continuousOn (fun _ hs=>⟨hq,hcc hs⟩))
   have hderiv : ∀ s ∈ Ioo 0 t,
     HasDerivAt (fun r=>exp r*V q r) (exp s*U q s) s := by
    intro s hs
    have hsI : s ∈ Ioo 0 S := ⟨hs.1,hs.2.trans ht.2⟩
    have hdV0 : HasDerivWithinAt (V q) (derivWithin (V q) (Ico 0 S) s) (Ico 0 S) s :=
     ((h.hV_tm q hq).differentiableOn (by norm_num) s (iicS hsI)).hasDerivWithinAt
    have hdV : HasDerivAt (V q) (deriv (V q) s) s := by
     have h1 := hdV0.hasDerivAt (Ico_mem_nhds hsI.1 hsI.2)
     rwa [dwMn (Ico_mem_nhds hsI.1 hsI.2)] at h1
    have hprod := (Real.hasDerivAt_exp s).mul hdV
    refine hprod.congr_deriv ?_
    rw [(h.pde_Q1 hsI q hq).2.1];ring
   have hftc := ftcI ht.1
    ((coExp.continuousOn).mul cV) hderiv
    (((coExp.continuousOn).mul cU).intervalIntegrable_of_Icc ht.1)
   simp only [pMa,Real.exp_zero,oM,(h.ini_Q1 q hq).2.1] at hftc
   have hmul : V q t=exp (-t)*(exp t*V q t) := by
    rw [← mAs,← eAd];simp
   rw [hmul,show exp t*V q t=V₀ q+∫ s in (0:ℝ)..t,exp s*U q s by linarith,
    mul_add,← iCm]
   congr 1
   refine iCg fun s _=>?_
   rw [← mAs,← eAd];congr 2;ring
theorem mass_W_le (h : Sol1D S U₀ V₀ W₀ U V W) :
  ∀ t ∈ Ico 0 S,
   (∫ q in (0:ℝ)..1,W q t) ≤
    max (∫ q in (0:ℝ)..1,W₀ q) (max (∫ q in (0:ℝ)..1,V₀ q) (∫ q in (0:ℝ)..1,U₀ q)) := by
 let mU := ∫ q in (0:ℝ)..1,U₀ q
 let mV := ∫ q in (0:ℝ)..1,V₀ q
 let mW := ∫ q in (0:ℝ)..1,W₀ q
 let B := max mW (max mV mU)
 have hMV : ∀ t ∈ Ico 0 S,(∫ q in (0:ℝ)..1,V q t) ≤ max mV mU := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | htp
  · have heq : (∫ q in (0:ℝ)..1,V q 0)=mV := iCg fun q hq =>
     (h.ini_Q1 q (by simpa [uOl z1] using hq)).2.1
    rw [heq];exact lMl _ _
  · let mv (r : ℝ) := ∫ q in (0:ℝ)..1,V q r
    have hcc : Icc 0 t ⊆ Ico 0 S := fun s hs=>⟨hs.1,lLt hs.2 ht.2⟩
    have cmv : CO mv (Icc 0 t) := (cIQ h.hV_cont).mono hcc
    have hdmv : ∀ s ∈ Ioo 0 t,HasDerivAt (fun r=>exp r*mv r) (exp s*mU) s := by
     intro s hs
     have hsI : s ∈ Ioo 0 S := ⟨hs.1,hs.2.trans ht.2⟩
     have hV_Ioo : CO (uncurry V) (Q1 ×ˢ Ioo 0 S) :=
      h.hV_cont.mono (pmR iicS)
     have hV_tmI : ∀ q ∈ Q1,CD ℝ 1 (V q) (Ioo 0 S) := fun q hq =>
      (h.hV_tm q hq).mono iicS
     have hd := iHd ioO hsI hV_Ioo hV_tmI h.V_deriv_Ioo
     have heq_int : (∫ q in (0:ℝ)..1,deriv (V q) s)=-mv s+mU := by
      have cV : CO (V · s) Q1 := (h.hV_sp s hsI).continuousOn
      have cU : CO (U · s) Q1 := (h.hU.2.1 s hsI).continuousOn
      have hcg : (∫ q in (0:ℝ)..1,deriv (V q) s)=∫ q in (0:ℝ)..1,(-V q s+U q s) :=
       iCg fun q hq =>
        (h.pde_Q1 hsI q (by simpa [uOl z1] using hq)).2.1
      have cVneg : CO (fun q=>-V q s) Q1 := cV.neg
      rw [hcg,iAd (int_Q1 cVneg) (int_Q1 cU),
       iNg,h.mass_U s (iicS hsI)]
     rw [heq_int] at hd
     exact ((Real.hasDerivAt_exp s).mul hd).congr_deriv (by ring)
    have hftc := ftcI ht.1
     ((coExp.continuousOn).mul cmv) hdmv
     (((coExp.continuousOn).mul coC).intervalIntegrable_of_Icc ht.1)
    have hint : (∫ s in (0:ℝ)..t,exp s*mU)=(exp t - 1)*mU := by
     rw [iMc,integral_exp,Real.exp_zero]
    have hmv0 : mv 0=mV := iCg fun q hq =>
     (h.ini_Q1 q (by simpa [uOl z1] using hq)).2.1
    simp only [pMa,hint,Real.exp_zero,oM,hmv0] at hftc
    have hexp_pos : 0 < exp t := eP t
    have hexp_ge1 : 1 ≤ exp t := Real.one_le_exp ht.1
    have hle : exp t*mv t ≤ exp t*max mV mU := by
     have h1 : mV ≤ max mV mU := lMl _ _
     have h2 : mU ≤ max mV mU := lMr _ _
     nlinarith [hftc,hexp_ge1]
    exact (mul_le_mul_iff_right₀ hexp_pos).mp hle
 intro t ht
 rcases ht.1.eq_or_lt with rfl | htp
 · have heq : (∫ q in (0:ℝ)..1,W q 0)=mW := iCg fun q hq =>
    (h.ini_Q1 q (by simpa [uOl z1] using hq)).2.2
   rw [heq];exact lMl _ _
 · let mw (r : ℝ) := ∫ q in (0:ℝ)..1,W q r
   have hcc : Icc 0 t ⊆ Ico 0 S := fun s hs=>⟨hs.1,lLt hs.2 ht.2⟩
   have cmw : CO mw (Icc 0 t) := (cIQ h.hW.1).mono hcc
   have cmv : CO (fun r=>∫ q in (0:ℝ)..1,V q r) (Icc 0 t) :=
    (cIQ h.hV_cont).mono hcc
   have hdmw : ∀ s ∈ Ioo 0 t,
     HasDerivAt (fun r=>exp r*mw r) (exp s*∫ q in (0:ℝ)..1,V q s) s := by
    intro s hs
    have hsI : s ∈ Ioo 0 S := ⟨hs.1,hs.2.trans ht.2⟩
    have hW_Ioo : CO (uncurry W) (Q1 ×ˢ Ioo 0 S) :=
     h.hW.1.mono (pmR iicS)
    have hd := iHd ioO hsI hW_Ioo h.hW.2.2.2.2.1 h.hW.2.2.2.2.2
    have hlap0 : (∫ q in (0:ℝ)..1,L1 (W · s) q)=0 := by
     have hW1 : CD ℝ 1 (d1 (W · s)) Q1 :=
      (h.hW.2.1 s hsI).derivWithin (udQ) (by norm_num)
     have cW2 : CO (d2 (W · s)) Q1 :=
      (slQ h.hW.2.2.2.1 (hsI))
     have cLap : CO (L1 (W · s)) Q1 :=
      coC.mul ((coI.mul cW2).add hW1.continuousOn)
     have hftc := ftcI z1
      ((coC.mul coI).mul hW1.continuousOn)
      (fun x hx=>(((hdI x).const_mul 4).mul (hdQ hW1 hx)).congr_deriv
       (by simp only [id_eq,L1,d2,d1];ring))
      (ii1 cLap)
     simp only [pMa,id_eq,(h.hbc s hsI).2,mZ,zM,sS] at hftc
     exact hftc
    have heq_int : (∫ q in (0:ℝ)..1,deriv (W q) s)=-mw s+∫ q in (0:ℝ)..1,V q s := by
     have cW : CO (W · s) Q1 := (h.hW.2.1 s hsI).continuousOn
     have cV : CO (V · s) Q1 := (h.hV_sp s hsI).continuousOn
     have cW1 : CO (d1 (W · s)) Q1 :=
      (slQ h.hW.2.2.1 (hsI))
     have cW2 : CO (d2 (W · s)) Q1 :=
      (slQ h.hW.2.2.2.1 (hsI))
     have cLap : CO (L1 (W · s)) Q1 :=
      coC.mul ((coI.mul cW2).add cW1)
     have cLapSub : CO (fun q=>L1 (W · s) q - W q s) Q1 := cLap.sub cW
     have hcg : (∫ q in (0:ℝ)..1,deriv (W q) s)=∫ q in (0:ℝ)..1,(L1 (W · s) q - W q s+V q s) :=
      iCg fun q hq =>
       (h.pde_Q1 hsI q (by simpa [uOl z1] using hq)).2.2
     rw [hcg,iAd (int_Q1 cLapSub) (int_Q1 cV),
      iSb (int_Q1 cLap) (int_Q1 cW),hlap0,zero_sub]
    rw [heq_int] at hd
    exact ((Real.hasDerivAt_exp s).mul hd).congr_deriv (by ring)
   have hftc := ftcI ht.1
    ((coExp.continuousOn).mul cmw) hdmw
    (((coExp.continuousOn).mul cmv).intervalIntegrable_of_Icc ht.1)
   have hmw0 : mw 0=mW := iCg fun q hq =>
    (h.ini_Q1 q (by simpa [uOl z1] using hq)).2.2
   simp only [pMa,Real.exp_zero,oM,hmw0] at hftc
   have hint_le : (∫ s in (0:ℝ)..t,exp s*∫ q in (0:ℝ)..1,V q s) ≤
     ∫ s in (0:ℝ)..t,exp s*B := by
    refine iMo ht.1
     (((coExp.continuousOn).mul cmv).intervalIntegrable_of_Icc ht.1)
     (((coExp.continuousOn).mul coC).intervalIntegrable_of_Icc ht.1) ?_
    intro s hs
    exact mNl ((hMV s (hcc hs)).trans (lMr _ _)) (eP s).le
   have hint_val : (∫ s in (0:ℝ)..t,exp s*B)=(exp t - 1)*B := by
    rw [iMc,integral_exp,Real.exp_zero]
   have hexp_pos : 0 < exp t := eP t
   have hmW_le : mW ≤ B := lMl _ _
   have hle : exp t*mw t ≤ exp t*B := by linarith [hftc,hint_le,hint_val]
   exact (mul_le_mul_iff_right₀ hexp_pos).mp hle
private lemma mul_log_add_one_ge {x : ℝ} (hx : 0 < x) : x ≤ x*Real.log x+1 := by
 have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
 rw [Real.log_inv] at h1
 have h2 := mNl h1 hx.le
 rw [mul_sub,mul_inv_cancel₀ hx.ne',mO] at h2
 linarith
set_option maxHeartbeats 400000 in
theorem tao_winkler_lap1_L2 (h : Sol1D S U₀ V₀ W₀ U V W) {T : ℝ} (hST : S ≤ T) :
  let m₀ := ∫ q in (0:ℝ)..1,U₀ q
  let Y0 := (∫ q in (0:ℝ)..1,(U₀ q*Real.log (U₀ q)+1)) +
   2*m₀*(∫ q in (0:ℝ)..1,4*q*d1 W₀ q^2)+(∫ q in (0:ℝ)..1,V₀ q^2)
  let CY := (Y0+4*m₀*T)*exp (6*m₀*T)
  let CL := (Y0+(4*m₀+6*m₀*CY)*T) / m₀
  (∀ a b,0 < a → a ≤ b → b < S →
   (∫ s in a..b,∫ q in (0:ℝ)..1,L1 (W · s) q^2) ≤ CL) := by
 intro m₀ Y0 CY CL
 have hm₀ : 0 < m₀ := by
  obtain ⟨c,hc⟩ := iCp.exists_isMinOn (nonempty_Icc.mpr z1) h.hU₀.continuousOn
  have hcpos : 0 < U₀ c := h.hU₀_pos c hc.1
  have hge : (∫ _ in (0:ℝ)..1,U₀ c) ≤ ∫ q in (0:ℝ)..1,U₀ q :=
   iMo z1
    iiC (int_Q1 h.hU₀.continuousOn) (fun q hq=>hc.2 hq)
  have hge' : U₀ c ≤ m₀ := by simpa [m₀] using hge
  exact lLl hcpos hge'
 let Y1 (t : ℝ) := ∫ q in (0:ℝ)..1,(U q t*Real.log (U q t)+1)
 let Y2 (t : ℝ) := 2*m₀*∫ q in (0:ℝ)..1,4*q*d1 (W · t) q^2
 let Y3 (t : ℝ) := ∫ q in (0:ℝ)..1,V q t^2
 let Y (t : ℝ) := Y1 t+Y2 t+Y3 t
 have hY0_eq : Y 0=Y0 := by
  have e1 : Y1 0=∫ q in (0:ℝ)..1,(U₀ q*Real.log (U₀ q)+1) :=
   iCg fun q hq=>by
    rw [(h.ini_Q1 q (by simpa [uOl z1] using hq)).1]
  have e2 : Y2 0=2*m₀*∫ q in (0:ℝ)..1,4*q*d1 W₀ q^2 := by
   dsimp only [Y2];congr 1
   refine iCg fun q hq=>?_
   have hq' : q ∈ Q1 := by simpa [uOl z1] using hq
   have hWeq : EqOn (W · 0) W₀ Q1 := fun x hx=>(h.ini_Q1 x hx).2.2
   have hd : d1 (W · 0) q=d1 W₀ q := derivWithin_congr hWeq (hWeq hq')
   rw [hd]
  have e3 : Y3 0=∫ q in (0:ℝ)..1,V₀ q^2 :=
   iCg fun q hq=>by
    rw [(h.ini_Q1 q (by simpa [uOl z1] using hq)).2.1]
  change Y1 0+Y2 0+Y3 0=_
  rw [e1,e2,e3]
 have hY_nonneg : ∀ t ∈ Ico 0 S,0 ≤ Y t := by
  intro t ht
  have h1 : 0 ≤ Y1 t := iNn z1 fun q hq =>
   lTr (h.pos_J q hq t ht).1.le (mul_log_add_one_ge (h.pos_J q hq t ht).1)
  have h2 : 0 ≤ Y2 t := mL0 (by positivity)
   (iNn z1 fun q hq=>by positivity [hq.1])
  have h3 : 0 ≤ Y3 t := iNn z1 fun q _=>sqN _
  dsimp only [Y];linarith
 have hY3_le : ∀ t ∈ Ico 0 S,Y3 t ≤ Y t := by
  intro t ht
  have h1 : 0 ≤ Y1 t := iNn z1 fun q hq =>
   lTr (h.pos_J q hq t ht).1.le (mul_log_add_one_ge (h.pos_J q hq t ht).1)
  have h2 : 0 ≤ Y2 t := mL0 (by positivity)
   (iNn z1 fun q hq=>by positivity [hq.1])
  dsimp only [Y];linarith
 have hYc : CO Y (Ico 0 S) := by
  have c1 : CO Y1 (Ico 0 S) := by
   have hF : CO (uncurry fun q t=>U q t*Real.log (U q t)+1) (Q1 ×ˢ Ico 0 S) :=
    (h.hU.1.mul (h.hU.1.log fun p hp=>(h.pos_J p.1 hp.1 p.2 hp.2).1.ne')).add coC
   exact cIQ hF
  have c2 : CO Y2 (Ico 0 S) := by
   have hF : CO (uncurry fun q t=>4*q*d1 (W · t) q^2) (Q1 ×ˢ Ico 0 S) :=
    (coC.mul coF1).mul (h.hW_d1J.pow 2)
   exact coC.mul (cIQ hF)
  have c3 : CO Y3 (Ico 0 S) := cIQ (h.hV_cont.pow 2)
  exact (c1.add c2).add c3
 have hYd : ∀ t ∈ Ioo 0 S,∃ r : ℝ,HasDerivAt Y r t ∧
   r+m₀*(∫ q in (0:ℝ)..1,L1 (W · t) q^2) ≤ 4*m₀+6*m₀*Y t := by
  intro t ht
  have htJ : t ∈ Ico 0 S := iicS ht
  have hU_Ioo : CO (uncurry U) (Q1 ×ˢ Ioo 0 S) :=
   h.hU.1.mono (pmR iicS)
  have hV_Ioo : CO (uncurry V) (Q1 ×ˢ Ioo 0 S) :=
   h.hV_cont.mono (pmR iicS)
  have hd1 : HasDerivAt Y1 (∫ q in (0:ℝ)..1,deriv (U q) t*(Real.log (U q t)+1)) t := by
   let F1 (q s : ℝ) := U q s*Real.log (U q s)+1
   have hF1 : CO (uncurry F1) (Q1 ×ˢ Ioo 0 S) :=
    (hU_Ioo.mul (hU_Ioo.log fun p hp=>(h.hpos p.1 hp.1 p.2 hp.2).1.ne')).add coC
   have hF1t : ∀ q ∈ Q1,CD ℝ 1 (F1 q) (Ioo 0 S) := fun q hq =>
    ((h.hU.2.2.2.2.1 q hq).mul ((h.hU.2.2.2.2.1 q hq).log fun s hs=>(h.hpos q hq s hs).1.ne')).add cdC
   have hder_eq : ∀ q ∈ Q1,∀ s ∈ Ioo 0 S,deriv (F1 q) s=deriv (U q) s*(Real.log (U q s)+1) := by
    intro q hq s hs
    have hdU : HasDerivAt (U q) (deriv (U q) s) s := by
     have h1 := ((h.hU.2.2.2.2.1 q hq).differentiableOn (by norm_num) s hs).hasDerivWithinAt.hasDerivAt
      (ioO.mem_nhds hs)
     rwa [dwMn (ioO.mem_nhds hs)] at h1
    have hposU : U q s ≠ 0 := (h.hpos q hq s hs).1.ne'
    have h1 : HasDerivAt (F1 q) (deriv (U q) s*(Real.log (U q s)+1)) s :=
     ((hdU.mul (hdU.log hposU)).add_const 1).congr_deriv (by field_simp [hposU])
    exact h1.deriv
   have hF1dt : CO (fun p : ℝ × ℝ=>deriv (F1 p.1) p.2) (Q1 ×ˢ Ioo 0 S) := by
    have hc : CO (fun p : ℝ × ℝ=>deriv (U p.1) p.2*(Real.log (U p.1 p.2)+1)) (Q1 ×ˢ Ioo 0 S) :=
     h.hU.2.2.2.2.2.mul ((hU_Ioo.log fun p hp=>(h.hpos p.1 hp.1 p.2 hp.2).1.ne').add coC)
    exact hc.congr fun p hp=>hder_eq p.1 hp.1 p.2 hp.2
   have hraw := iHd ioO ht hF1 hF1t hF1dt
   refine hraw.congr_deriv (iCg fun q hq=>?_)
   exact hder_eq q (by simpa [uOl z1] using hq) t ht
  have hd2 : HasDerivAt Y2 (-(4*m₀)*∫ q in (0:ℝ)..1,deriv (W q) t*L1 (W · t) q) t := by
   have hD := dHd ht h.hW (fun s hs=>(h.hbc s hs).2)
   have hmul := hD.const_mul (4*m₀)
   have hfun : (fun s=>4*m₀*((1 / 2)*∫ q in (0:ℝ)..1,4*q*d1 (W · s) q^2))=Y2 := by
    ext s;dsimp only [Y2];ring
   rw [hfun] at hmul
   exact hmul.congr_deriv (by ring)
  have hd3 : HasDerivAt Y3 (∫ q in (0:ℝ)..1,2*V q t*deriv (V q) t) t := by
   let F3 (q s : ℝ) := V q s^2
   have hF3 : CO (uncurry F3) (Q1 ×ˢ Ioo 0 S) := hV_Ioo.pow 2
   have hF3t : ∀ q ∈ Q1,CD ℝ 1 (F3 q) (Ioo 0 S) := fun q hq =>
    ((h.hV_tm q hq).mono iicS).pow 2
   have hder_eq : ∀ q ∈ Q1,∀ s ∈ Ioo 0 S,deriv (F3 q) s=2*V q s*deriv (V q) s := by
    intro q hq s hs
    have hdV : HasDerivAt (V q) (deriv (V q) s) s := by
     have h1 := (((h.hV_tm q hq).mono iicS).differentiableOn (by norm_num) s hs).hasDerivWithinAt.hasDerivAt
      (ioO.mem_nhds hs)
     rwa [dwMn (ioO.mem_nhds hs)] at h1
    exact ((hdV.pow 2).congr_deriv (by ring)).deriv
   have hF3dt : CO (fun p : ℝ × ℝ=>deriv (F3 p.1) p.2) (Q1 ×ˢ Ioo 0 S) :=
    ((coC.mul hV_Ioo).mul h.V_deriv_Ioo).congr fun p hp=>hder_eq p.1 hp.1 p.2 hp.2
   have hraw := iHd ioO ht hF3 hF3t hF3dt
   refine hraw.congr_deriv (iCg fun q hq=>?_)
   exact hder_eq q (by simpa [uOl z1] using hq) t ht
  have cU : CO (U · t) Q1 := (h.hU.2.1 t ht).continuousOn
  have cV : CO (V · t) Q1 := (h.hV_sp t ht).continuousOn
  have cW : CO (W · t) Q1 := (h.hW.2.1 t ht).continuousOn
  have cU1 : CO (d1 (U · t)) Q1 :=
   (slQ h.hU.2.2.1 (ht))
  have cW1 : CO (d1 (W · t)) Q1 :=
   (slQ h.hW.2.2.1 (ht))
  have cW2 : CO (d2 (W · t)) Q1 :=
   (slQ h.hW.2.2.2.1 (ht))
  have cLapW : CO (L1 (W · t)) Q1 :=
   coC.mul ((coI.mul cW2).add cW1)
  have cUt : CO (fun q=>deriv (U q) t) Q1 :=
   (slQ h.hU.2.2.2.2.2 (ht))
  have cLogU : CO (fun q=>Real.log (U q t)+1) Q1 :=
   (cU.log fun q hq=>(h.hpos q hq t ht).1.ne').add coC
  have cFish : CO (fun q=>4*q*d1 (U · t) q^2 / U q t) Q1 :=
   ((coC.mul coI).mul (cU1.pow 2)).div cU (fun q hq=>(h.hpos q hq t ht).1.ne')
  have hibp1 : (∫ q in (0:ℝ)..1,deriv (U q) t*(Real.log (U q t)+1)) =
    -(∫ q in (0:ℝ)..1,4*q*d1 (U · t) q^2 / U q t) -
    (∫ q in (0:ℝ)..1,U q t*L1 (W · t) q) := by
   have cFlux : CO (fun x=>4*x*(d1 (U · t) x - U x t*d1 (W · t) x)) Q1 :=
    (coC.mul coI).mul (cU1.sub (cU.mul cW1))
   have cInt1 : CO (fun x=>deriv (U x) t*(Real.log (U x t)+1) +
     4*x*(d1 (U · t) x - U x t*d1 (W · t) x)*(d1 (U · t) x / U x t)) Q1 :=
    (cUt.mul cLogU).add (cFlux.mul (cU1.div cU (fun q hq=>(h.hpos q hq t ht).1.ne')))
   have hftc1 := ftcI z1
    (cFlux.mul cLogU)
    (fun x hx=>by
     have hposU : U x t ≠ 0 := (h.hpos x (iicC hx) t ht).1.ne'
     have hdU := hdQ ((h.hU.2.1 t ht).of_le (by norm_num)) hx
     have hlog : HasDerivAt (fun r=>Real.log (U r t)+1) (d1 (U · t) x / U x t) x :=
      (hdU.log hposU).add_const 1
     exact ((h.hasDerivAt_flux_U ht hx).mul hlog).congr_deriv (by ring))
    (int_Q1 cInt1)
   simp only [pMa,(h.hbc t ht).1,(h.hbc t ht).2,mZ,zM,sS] at hftc1
   have hftc1_0 : (∫ x in (0:ℝ)..1,(deriv (U x) t*(Real.log (U x t)+1) +
     4*x*(d1 (U · t) x - U x t*d1 (W · t) x)*(d1 (U · t) x / U x t)))=0 := by
    simpa using hftc1
   have hW1 : CD ℝ 1 (d1 (W · t)) Q1 :=
    (h.hW.2.1 t ht).derivWithin (udQ) (by norm_num)
   have cInt2 : CO (fun x=>4*x*d1 (U · t) x*d1 (W · t) x+U x t*L1 (W · t) x) Q1 :=
    (((coC.mul coI).mul cU1).mul cW1).add (cU.mul cLapW)
   have hftc2 := ftcI z1
    (((coC.mul coI).mul cU).mul cW1)
    (fun x hx=>by
     have hdU := hdQ ((h.hU.2.1 t ht).of_le (by norm_num)) hx
     have hdW1 := hdQ hW1 hx
     exact ((((hdI x).const_mul 4).mul hdU).mul hdW1).congr_deriv
      (by simp only [pMa,id_eq,L1,d2,d1];ring))
    (int_Q1 cInt2)
   simp only [pMa,(h.hbc t ht).2,mZ] at hftc2
   have hftc2_0 : (∫ x in (0:ℝ)..1,(4*x*d1 (U · t) x*d1 (W · t) x+U x t*L1 (W · t) x))=0 := by
    simpa using hftc2
   have hsplit1 : (∫ x in (0:ℝ)..1,(deriv (U x) t*(Real.log (U x t)+1) +
     4*x*(d1 (U · t) x - U x t*d1 (W · t) x)*(d1 (U · t) x / U x t))) =
     (∫ x in (0:ℝ)..1,deriv (U x) t*(Real.log (U x t)+1)) +
     (∫ x in (0:ℝ)..1,4*x*d1 (U · t) x^2 / U x t) -
     (∫ x in (0:ℝ)..1,4*x*d1 (U · t) x*d1 (W · t) x) := by
    have hcg : (∫ x in (0:ℝ)..1,4*x*(d1 (U · t) x - U x t*d1 (W · t) x)*(d1 (U · t) x / U x t)) =
      ∫ x in (0:ℝ)..1,(4*x*d1 (U · t) x^2 / U x t - 4*x*d1 (U · t) x*d1 (W · t) x) := by
     refine iCg fun x hx=>?_
     have hposU : U x t ≠ 0 := (h.hpos x (by simpa [uOl z1] using hx) t ht).1.ne'
     field_simp [hposU]
    have cA : CO (fun x=>deriv (U x) t*(Real.log (U x t)+1)) Q1 := cUt.mul cLogU
    have cB : CO (fun x=>4*x*(d1 (U · t) x - U x t*d1 (W · t) x)*(d1 (U · t) x / U x t)) Q1 :=
     cFlux.mul (cU1.div cU (fun q hq=>(h.hpos q hq t ht).1.ne'))
    have cC : CO (fun x=>4*x*d1 (U · t) x*d1 (W · t) x) Q1 :=
     ((coC.mul coI).mul cU1).mul cW1
    rw [iAd (int_Q1 cA) (int_Q1 cB),hcg,
     iSb (int_Q1 cFish) (int_Q1 cC)]
    ring
   have hsplit2 : (∫ x in (0:ℝ)..1,(4*x*d1 (U · t) x*d1 (W · t) x+U x t*L1 (W · t) x)) =
     (∫ x in (0:ℝ)..1,4*x*d1 (U · t) x*d1 (W · t) x) +
     (∫ x in (0:ℝ)..1,U x t*L1 (W · t) x) := by
    have cC : CO (fun x=>4*x*d1 (U · t) x*d1 (W · t) x) Q1 :=
     ((coC.mul coI).mul cU1).mul cW1
    have cD : CO (fun x=>U x t*L1 (W · t) x) Q1 := cU.mul cLapW
    exact iAd (int_Q1 cC) (int_Q1 cD)
   linarith [hftc1_0,hftc2_0,hsplit1,hsplit2]
  have hbd1 : (∫ q in (0:ℝ)..1,deriv (U q) t*(Real.log (U q t)+1)) ≤
    -(∫ q in (0:ℝ)..1,4*q*d1 (U · t) q^2 / U q t) +
    (1 / (4*m₀))*(∫ q in (0:ℝ)..1,U q t^2) +
    m₀*(∫ q in (0:ℝ)..1,L1 (W · t) q^2) := by
   have cT1a : CO (fun q=>(1 / (4*m₀))*U q t^2) Q1 := coC.mul (cU.pow 2)
   have cT1b : CO (fun q=>m₀*L1 (W · t) q^2) Q1 := coC.mul (cLapW.pow 2)
   have hpt : (∫ q in (0:ℝ)..1,-(U q t*L1 (W · t) q)) ≤
     ∫ q in (0:ℝ)..1,((1 / (4*m₀))*U q t^2+m₀*L1 (W · t) q^2) := by
    refine iMo z1
     (int_Q1 (cU.mul cLapW).neg) (int_Q1 (cT1a.add cT1b)) ?_
    intro q _
    have hsq : 0 ≤ (U q t / (2*√m₀)+√m₀*L1 (W · t) q)^2 := sqN _
    have hsm : √m₀^2=m₀ := sqS hm₀.le
    have hsm_ne : √m₀ ≠ 0 := (sP.mpr hm₀).ne'
    have hexp : (U q t / (2*√m₀)+√m₀*L1 (W · t) q)^2 =
      (1 / (4*m₀))*U q t^2+m₀*L1 (W · t) q^2+U q t*L1 (W · t) q := by
     field_simp [hsm_ne,hm₀.ne'];rw [hsm];ring
    linarith
   rw [iNg,iAd (int_Q1 cT1a) (int_Q1 cT1b),
    iCm,iCm] at hpt
   linarith [hibp1,hpt]
  have hbd2 : -(4*m₀)*(∫ q in (0:ℝ)..1,deriv (W q) t*L1 (W · t) q) ≤
    -(2*m₀)*(∫ q in (0:ℝ)..1,L1 (W · t) q^2)+2*m₀*Y3 t := by
   have hW_lap : (∫ q in (0:ℝ)..1,W q t*L1 (W · t) q) ≤ 0 := by
    have hW1 : CD ℝ 1 (d1 (W · t)) Q1 :=
     (h.hW.2.1 t ht).derivWithin (udQ) (by norm_num)
    have cWgrad2 : CO (fun x=>4*x*d1 (W · t) x^2) Q1 :=
     (coC.mul coI).mul (cW1.pow 2)
    have cWLap : CO (fun x=>W x t*L1 (W · t) x) Q1 := cW.mul cLapW
    have hftc := ftcI z1
     (((coC.mul coI).mul cW).mul cW1)
     (fun x hx=>by
      have hdW := hdQ ((h.hW.2.1 t ht).of_le (by norm_num)) hx
      have hdW1 := hdQ hW1 hx
      exact ((((hdI x).const_mul 4).mul hdW).mul hdW1).congr_deriv
       (by simp only [Pi.add_apply,pMa,id_eq,L1,d2,d1];ring))
     (int_Q1 (cWgrad2.add cWLap))
    simp only [pMa,(h.hbc t ht).2,mZ] at hftc
    have hftc0 : (∫ x in (0:ℝ)..1,(4*x*d1 (W · t) x^2+W x t*L1 (W · t) x))=0 := by
     simpa using hftc
    rw [iAd (int_Q1 cWgrad2) (int_Q1 cWLap)] at hftc0
    have hnn : 0 ≤ ∫ x in (0:ℝ)..1,4*x*d1 (W · t) x^2 :=
     iNn z1 fun x hx=>by positivity [hx.1]
    linarith
   have hsub : (∫ q in (0:ℝ)..1,deriv (W q) t*L1 (W · t) q) =
     (∫ q in (0:ℝ)..1,L1 (W · t) q^2) - (∫ q in (0:ℝ)..1,W q t*L1 (W · t) q) +
     (∫ q in (0:ℝ)..1,V q t*L1 (W · t) q) := by
    have hcg : (∫ q in (0:ℝ)..1,deriv (W q) t*L1 (W · t) q) =
      ∫ q in (0:ℝ)..1,(L1 (W · t) q^2 - W q t*L1 (W · t) q+V q t*L1 (W · t) q) := by
     refine iCg fun q hq=>?_
     rw [(h.pde_Q1 ht q (by simpa [uOl z1] using hq)).2.2];ring
    have cL2 : CO (fun q=>L1 (W · t) q^2) Q1 := cLapW.pow 2
    have cWL : CO (fun q=>W q t*L1 (W · t) q) Q1 := cW.mul cLapW
    have cLsub : CO (fun q=>L1 (W · t) q^2 - W q t*L1 (W · t) q) Q1 := cL2.sub cWL
    have cVL : CO (fun q=>V q t*L1 (W · t) q) Q1 := cV.mul cLapW
    rw [hcg,iAd (int_Q1 cLsub) (int_Q1 cVL),
     iSb (int_Q1 cL2) (int_Q1 cWL)]
   have hVlap : -(∫ q in (0:ℝ)..1,V q t*L1 (W · t) q) ≤
     (1 / 2)*(∫ q in (0:ℝ)..1,L1 (W · t) q^2)+(1 / 2)*Y3 t := by
    have cA : CO (fun q=>(1 / 2 : ℝ)*L1 (W · t) q^2) Q1 := coC.mul (cLapW.pow 2)
    have cB : CO (fun q=>(1 / 2 : ℝ)*V q t^2) Q1 := coC.mul (cV.pow 2)
    have hpt : (∫ q in (0:ℝ)..1,-(V q t*L1 (W · t) q)) ≤
      ∫ q in (0:ℝ)..1,((1 / 2)*L1 (W · t) q^2+(1 / 2)*V q t^2) := by
     refine iMo z1
      (int_Q1 (cV.mul cLapW).neg) (int_Q1 (cA.add cB)) ?_
     intro q _;nlinarith [sqN (L1 (W · t) q+V q t)]
    rw [iNg,iAd (int_Q1 cA) (int_Q1 cB),
     iCm,iCm] at hpt
    exact hpt
   rw [hsub];nlinarith [hm₀,hW_lap,hVlap]
  have hbd3 : (∫ q in (0:ℝ)..1,2*V q t*deriv (V q) t) ≤
    (1 / (4*m₀))*(∫ q in (0:ℝ)..1,U q t^2)+4*m₀*Y3 t := by
   have hcg : (∫ q in (0:ℝ)..1,2*V q t*deriv (V q) t) =
     ∫ q in (0:ℝ)..1,(-2*V q t^2+2*V q t*U q t) := by
    refine iCg fun q hq=>?_
    rw [(h.pde_Q1 ht q (by simpa [uOl z1] using hq)).2.1];ring
   rw [hcg]
   have cA : CO (fun q=>(1 / (4*m₀))*U q t^2) Q1 := coC.mul (cU.pow 2)
   have cB : CO (fun q=>4*m₀*V q t^2) Q1 := coC.mul (cV.pow 2)
   have hpt : (∫ q in (0:ℝ)..1,(-2*V q t^2+2*V q t*U q t)) ≤
     ∫ q in (0:ℝ)..1,((1 / (4*m₀))*U q t^2+4*m₀*V q t^2) := by
    refine iMo z1
     (int_Q1 ((coC.mul (cV.pow 2)).add ((coC.mul cV).mul cU)))
     (int_Q1 (cA.add cB)) ?_
    intro q _
    have hsq : 0 ≤ (U q t / (2*√m₀) - 2*√m₀*V q t)^2 := sqN _
    have hsm : √m₀^2=m₀ := sqS hm₀.le
    have hsm_ne : √m₀ ≠ 0 := (sP.mpr hm₀).ne'
    have hexp : (U q t / (2*√m₀) - 2*√m₀*V q t)^2 =
      (1 / (4*m₀))*U q t^2+4*m₀*V q t^2 - 2*V q t*U q t := by
     field_simp [hsm_ne,hm₀.ne'];rw [hsm];ring
    nlinarith [sqN (V q t)]
   rw [iAd (int_Q1 cA) (int_Q1 cB),
    iCm,iCm] at hpt
   exact hpt
  have hlady : (1 / (2*m₀))*(∫ q in (0:ℝ)..1,U q t^2) ≤
    4*m₀+(1 / 4)*(∫ q in (0:ℝ)..1,4*q*d1 (U · t) q^2 / U q t) := by
   let f (q : ℝ) := √(U q t)
   have hU1_cd : CD ℝ 1 (U · t) Q1 := (h.hU.2.1 t ht).of_le (by norm_num)
   have hf : CD ℝ 1 f Q1 :=
    hU1_cd.sqrt (fun q hq=>(h.hpos q hq t ht).1.ne')
   have hRL := rLad hf
   have hf4 : (∫ q in (0:ℝ)..1,f q^4)=∫ q in (0:ℝ)..1,U q t^2 := by
    refine iCg fun q hq=>?_
    have hposU : 0 ≤ U q t := (h.hpos q (by simpa [uOl z1] using hq) t ht).1.le
    calc √(U q t)^4=(√(U q t)^2)^2 := by ring
         _ = U q t^2 := by rw [sqS hposU]
   have hf2 : (∫ q in (0:ℝ)..1,f q^2)=m₀ := by
    change (∫ q in (0:ℝ)..1,√(U q t)^2)=∫ q in (0:ℝ)..1,U₀ q
    rw [← h.mass_U t htJ]
    refine iCg fun q hq =>
     sqS (h.hpos q (by simpa [uOl z1] using hq) t ht).1.le
   have hfd : (∫ q in (0:ℝ)..1,q*d1 f q^2) =
     (1 / 16)*(∫ q in (0:ℝ)..1,4*q*d1 (U · t) q^2 / U q t) := by
    rw [← iCm]
    refine iCg fun q hq=>?_
    have hqQ : q ∈ Q1 := by simpa [uOl z1] using hq
    have hposU : 0 < U q t := (h.hpos q hqQ t ht).1
    have hdU : HasDerivWithinAt (U · t) (d1 (U · t) q) Q1 q :=
     (hU1_cd.differentiableOn (by norm_num) q hqQ).hasDerivWithinAt
    have hsqrt : HasDerivWithinAt f (d1 (U · t) q / (2*√(U q t))) Q1 q := by
     have h1 := (Real.hasDerivAt_sqrt hposU.ne').comp_hasDerivWithinAt q hdU
     exact h1.congr_deriv (by ring)
    have hdd : d1 f q=d1 (U · t) q / (2*√(U q t)) :=
     hsqrt.derivWithin (udQ q hqQ)
    rw [hdd]
    have hsq : √(U q t)^2=U q t := sqS hposU.le
    have hne : √(U q t) ≠ 0 := (sP.mpr hposU).ne'
    field_simp [hne,hposU.ne'];rw [hsq];ring
   rw [hf4,hf2,hfd] at hRL
   have hmul := mNl hRL (show 0 ≤ 1 / (2*m₀) by positivity)
   have heq1 : (1 / (2*m₀))*(8*m₀*(m₀+(1 / 16)*∫ q in (0:ℝ)..1,4*q*d1 (U · t) q^2 / U q t)) =
     4*m₀+(1 / 4)*∫ q in (0:ℝ)..1,4*q*d1 (U · t) q^2 / U q t := by
    field_simp [hm₀.ne'];ring
   linarith
  have hFish_nn : 0 ≤ ∫ q in (0:ℝ)..1,4*q*d1 (U · t) q^2 / U q t :=
   iNn z1 fun q hq =>
    dL0 (by positivity [hq.1]) (h.hpos q hq t ht).1.le
  refine ⟨_,(hd1.add hd2).add hd3,?_⟩
  have hY3 := hY3_le t htJ
  have hcoeff : (1 / (4*m₀))*(∫ q in (0:ℝ)..1,U q t^2) +
    (1 / (4*m₀))*(∫ q in (0:ℝ)..1,U q t^2) =
    (1 / (2*m₀))*(∫ q in (0:ℝ)..1,U q t^2) := by ring
  nlinarith [hbd1,hbd2,hbd3,hlady,hFish_nn,hY3,hm₀]
 have hY_bd : ∀ t ∈ Ico 0 S,Y t ≤ CY := by
  intro t ht
  have hcc : Icc 0 t ⊆ Ico 0 S := fun s hs=>⟨hs.1,lLt hs.2 ht.2⟩
  have hG := gCn (K := 4*m₀) ht.1 (by positivity : 0 ≤ 6*m₀) (hYc.mono hcc)
   (fun s hs=>by
    obtain ⟨r,hdr,hle⟩ := hYd s ⟨hs.1,hs.2.trans ht.2⟩
    have hnn : 0 ≤ m₀*∫ q in (0:ℝ)..1,L1 (W · s) q^2 :=
     mL0 hm₀.le (iNn z1 fun _ _=>sqN _)
    exact ⟨r,by linarith,hdr⟩) t ⟨ht.1,le_rfl⟩
  rw [sZ,hY0_eq,aOp (by positivity : 0 < 4*m₀)] at hG
  have h1 : Y0+4*m₀*t ≤ Y0+4*m₀*T := by nlinarith [ht.2,hST,hm₀]
  have h2 : exp (6*m₀*t) ≤ exp (6*m₀*T) :=
   rElE.mpr (by nlinarith [ht.2,hST,hm₀])
  have hY0_nn : 0 ≤ Y0 := by rw [← hY0_eq];exact hY_nonneg 0 ⟨le_rfl,h.hS⟩
  calc Y t ≤ (Y0+4*m₀*t)*exp (6*m₀*t) := hG
       _ ≤ (Y0+4*m₀*T)*exp (6*m₀*T) :=
         mLm h1 h2 (eP _).le (by nlinarith [hY0_nn,ht.1,ht.2,hST,hm₀])
 intro a b ha hab hbS
 have hcc : Icc a b ⊆ Ioo 0 S := fun s hs=>⟨lLl ha hs.1,lLt hs.2 hbS⟩
 have cLap2 : CO (fun s=>∫ q in (0:ℝ)..1,L1 (W · s) q^2) (Icc a b) := by
  have hW1 : CO (fun p : ℝ × ℝ=>d1 (W · p.2) p.1) (Q1 ×ˢ Icc a b) :=
   h.hW.2.2.1.mono (pmR hcc)
  have hW2 : CO (fun p : ℝ × ℝ=>d2 (W · p.2) p.1) (Q1 ×ˢ Icc a b) :=
   h.hW.2.2.2.1.mono (pmR hcc)
  have hF : CO (uncurry fun q s=>L1 (W · s) q^2) (Q1 ×ˢ Icc a b) :=
   (coC.mul ((coF1.mul hW2).add hW1)).pow 2
  exact cIQ hF
 let G (s : ℝ) := ∫ τ in a..s,∫ q in (0:ℝ)..1,L1 (W · τ) q^2
 have cG : CO G (Icc a b) := by
  simpa [uOl hab] using
   cPi' (μ := volume) (a := a) (b₁ := a) (b₂ := b)
    (cLap2.intervalIntegrable_of_Icc hab) (by simp)
 let Φ (s : ℝ) := Y s+m₀*G s - (4*m₀+6*m₀*CY)*s
 have hΦc : CO Φ (Icc a b) :=
  ((hYc.mono (hcc.trans iicS)).add (coC.mul cG)).sub
   (coC.mul coI)
 have hanti : AntitoneOn Φ (Icc a b) := by
  apply aoDn (cvI a b) hΦc
  · intro s hs
    rw [inI] at hs
    obtain ⟨r,hdr,_⟩ := hYd s (hcc (iicC hs))
    have dG : HasDerivAt G (∫ q in (0:ℝ)..1,L1 (W · s) q^2) s :=
     iHdR
      ((cLap2.intervalIntegrable_of_Icc hab).mono_set
       (uSu lMu (by simpa [uOl hab] using iicC hs)))
      ((cLap2.mono iicC).stronglyMeasurableAtFilter ioO s hs)
      (cLap2.continuousAt (iCn hs.1 hs.2))
    exact ((hdr.add (dG.const_mul m₀)).sub ((hdI s).const_mul (4*m₀+6*m₀*CY))).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [inI] at hs
    obtain ⟨r,hdr,hle⟩ := hYd s (hcc (iicC hs))
    have dG : HasDerivAt G (∫ q in (0:ℝ)..1,L1 (W · s) q^2) s :=
     iHdR
      ((cLap2.intervalIntegrable_of_Icc hab).mono_set
       (uSu lMu (by simpa [uOl hab] using iicC hs)))
      ((cLap2.mono iicC).stronglyMeasurableAtFilter ioO s hs)
      (cLap2.continuousAt (iCn hs.1 hs.2))
    have hdΦ : HasDerivAt Φ (r+m₀*(∫ q in (0:ℝ)..1,L1 (W · s) q^2) - (4*m₀+6*m₀*CY)) s :=
     ((hdr.add (dG.const_mul m₀)).sub ((hdI s).const_mul (4*m₀+6*m₀*CY))).congr_deriv (by ring)
    change deriv Φ s ≤ 0
    rw [hdΦ.deriv]
    have hYs := hY_bd s (iicS (hcc (iicC hs)))
    nlinarith [hm₀,hle,hYs]
 have h0a : Y a - (4*m₀+6*m₀*CY)*a ≤ Y 0 := by
  have hcc0 : Icc 0 a ⊆ Ico 0 S := fun s hs=>⟨hs.1,lLt hs.2 (hab.trans_lt hbS)⟩
  let Ψ (s : ℝ) := Y s - (4*m₀+6*m₀*CY)*s
  have hΨc : CO Ψ (Icc 0 a) :=
   (hYc.mono hcc0).sub (coC.mul coI)
  have hΨa : AntitoneOn Ψ (Icc 0 a) := by
   apply aoDn (cvI 0 a) hΨc
   · intro s hs
     rw [inI] at hs
     obtain ⟨r,hdr,_⟩ := hYd s ⟨hs.1,hs.2.trans (hab.trans_lt hbS)⟩
     exact (hdr.sub ((hdI s).const_mul (4*m₀+6*m₀*CY))).differentiableAt.differentiableWithinAt
   · intro s hs
     rw [inI] at hs
     obtain ⟨r,hdr,hle⟩ := hYd s ⟨hs.1,hs.2.trans (hab.trans_lt hbS)⟩
     have hdΨ : HasDerivAt Ψ (r - (4*m₀+6*m₀*CY)) s :=
      (hdr.sub ((hdI s).const_mul (4*m₀+6*m₀*CY))).congr_deriv (by ring)
     change deriv Ψ s ≤ 0;rw [hdΨ.deriv]
     have hYs := hY_bd s (hcc0 (iicC hs))
     have hnn : 0 ≤ m₀*∫ q in (0:ℝ)..1,L1 (W · s) q^2 :=
      mL0 hm₀.le (iNn z1 fun _ _=>sqN _)
     nlinarith [hm₀,hle,hYs,hnn]
  have h := hΨa ⟨le_rfl,ha.le⟩ ⟨ha.le,le_rfl⟩ ha.le
  dsimp only [Ψ] at h;simpa using h
 have hba := hanti ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab
 dsimp only [Φ,G] at hba
 simp only [iSm,mZ,aZ] at hba
 have hYb : 0 ≤ Y b := hY_nonneg b ⟨ha.le.trans hab,hbS⟩
 have hCY_nn : 0 ≤ CY := by
  have hY0_nn : 0 ≤ Y0 := by rw [← hY0_eq];exact hY_nonneg 0 ⟨le_rfl,h.hS⟩
  have hT_pos : 0 < T := lLl h.hS hST
  positivity
 have hmul_le : m₀*(∫ τ in a..b,∫ q in (0:ℝ)..1,L1 (W · τ) q^2) ≤
   Y0+(4*m₀+6*m₀*CY)*T := by
  have hbT : b ≤ T := hbS.le.trans hST
  have hcoeff_nn : 0 ≤ 4*m₀+6*m₀*CY := by positivity
  have hbT_mul : (4*m₀+6*m₀*CY)*b ≤ (4*m₀+6*m₀*CY)*T :=
   mNl hbT hcoeff_nn
  linarith [hba,h0a,hY0_eq,hYb,hbT_mul]
 dsimp only [CL]
 exact (le_div_iff₀ hm₀).mpr (by linarith)
theorem U_L2_and_H1_bounds (h : Sol1D S U₀ V₀ W₀ U V W) {T CL : ℝ}
  (hST : S ≤ T) (hCL_nn : 0 ≤ CL)
  (hLap : ∀ a b,0 < a → a ≤ b → b < S → (∫ s in a..b,∫ q in (0:ℝ)..1,L1 (W · s) q^2) ≤ CL) :
  let E20 := ∫ q in (0:ℝ)..1,U₀ q^2
  let CE2 := E20*exp (T+2*CL)
  let CDU := (4 / 7)*(E20+(T+2*CL)*CE2)
  (∀ t ∈ Ico 0 S,(∫ q in (0:ℝ)..1,U q t^2) ≤ CE2) ∧
  (∀ a b,0 < a → a ≤ b → b < S → (∫ s in a..b,∫ q in (0:ℝ)..1,4*q*d1 (U · s) q^2) ≤ CDU) := by
 intro E20 CE2 CDU
 let E2 (t : ℝ) := ∫ q in (0:ℝ)..1,U q t^2
 have hE20 : E2 0=E20 := iCg fun q hq=>by
  rw [(h.ini_Q1 q (by simpa [uOl z1] using hq)).1]
 have hE2c : CO E2 (Ico 0 S) := cIQ (h.hU.1.pow 2)
 have hE2_pos : ∀ t ∈ Ico 0 S,0 < E2 t := by
  intro t ht
  obtain ⟨c,hc⟩ := iCp.exists_isMinOn (nonempty_Icc.mpr z1)
   ((slQ h.hU.1 (ht)))
  have hposU : 0 < U c t := (h.pos_J c hc.1 t ht).1
  have hge : (∫ _ in (0:ℝ)..1,U c t^2) ≤ E2 t :=
   iMo z1 iiC
    (int_Q1 (((slQ h.hU.1 (ht))).pow 2))
    (fun q hq=>by
     have hle : U c t ≤ U q t := hc.2 hq
     nlinarith [hposU])
  have hge' : U c t^2 ≤ E2 t := by simpa using hge
  exact lLl (sqP hposU) hge'
 have hE2d : ∀ t ∈ Ioo 0 S,∃ r : ℝ,HasDerivAt E2 r t ∧
   r+7*(∫ q in (0:ℝ)..1,q*d1 (U · t) q^2) ≤
    (1+2*(∫ q in (0:ℝ)..1,L1 (W · t) q^2))*E2 t := by
  intro t ht
  have htJ : t ∈ Ico 0 S := iicS ht
  have hU_Ioo : CO (uncurry U) (Q1 ×ˢ Ioo 0 S) :=
   h.hU.1.mono (pmR iicS)
  have hd : HasDerivAt E2 (∫ q in (0:ℝ)..1,2*U q t*deriv (U q) t) t := by
   let F (q s : ℝ) := U q s^2
   have hF : CO (uncurry F) (Q1 ×ˢ Ioo 0 S) := hU_Ioo.pow 2
   have hFt : ∀ q ∈ Q1,CD ℝ 1 (F q) (Ioo 0 S) := fun q hq=>(h.hU.2.2.2.2.1 q hq).pow 2
   have hde : ∀ q ∈ Q1,∀ s ∈ Ioo 0 S,deriv (F q) s=2*U q s*deriv (U q) s := by
    intro q hq s hs
    have hdU : HasDerivAt (U q) (deriv (U q) s) s := by
     have h1 := ((h.hU.2.2.2.2.1 q hq).differentiableOn (by norm_num) s hs).hasDerivWithinAt.hasDerivAt
      (ioO.mem_nhds hs)
     rwa [dwMn (ioO.mem_nhds hs)] at h1
    exact ((hdU.pow 2).congr_deriv (by ring)).deriv
   have hFdt : CO (fun p : ℝ × ℝ=>deriv (F p.1) p.2) (Q1 ×ˢ Ioo 0 S) :=
    ((coC.mul hU_Ioo).mul h.hU.2.2.2.2.2).congr fun p hp=>hde p.1 hp.1 p.2 hp.2
   have hraw := iHd ioO ht hF hFt hFdt
   refine hraw.congr_deriv (iCg fun q hq=>?_)
   exact hde q (by simpa [uOl z1] using hq) t ht
  have cU : CO (U · t) Q1 := (h.hU.2.1 t ht).continuousOn
  have cU1 : CO (d1 (U · t)) Q1 :=
   (slQ h.hU.2.2.1 (ht))
  have cW1 : CO (d1 (W · t)) Q1 :=
   (slQ h.hW.2.2.1 (ht))
  have cW2 : CO (d2 (W · t)) Q1 :=
   (slQ h.hW.2.2.2.1 (ht))
  have cLapW : CO (L1 (W · t)) Q1 :=
   coC.mul ((coI.mul cW2).add cW1)
  have cUt : CO (fun q=>deriv (U q) t) Q1 :=
   (slQ h.hU.2.2.2.2.2 (ht))
  have hibp : (∫ q in (0:ℝ)..1,2*U q t*deriv (U q) t) =
    -8*(∫ q in (0:ℝ)..1,q*d1 (U · t) q^2) - (∫ q in (0:ℝ)..1,U q t^2*L1 (W · t) q) := by
   have cFlux : CO (fun x=>4*x*(d1 (U · t) x - U x t*d1 (W · t) x)) Q1 :=
    (coC.mul coI).mul (cU1.sub (cU.mul cW1))
   have cInt1 : CO (fun x=>2*U x t*deriv (U x) t +
     2*(4*x*(d1 (U · t) x - U x t*d1 (W · t) x))*d1 (U · t) x) Q1 :=
    ((coC.mul cU).mul cUt).add ((coC.mul cFlux).mul cU1)
   have hftc1 := ftcI z1
    ((coC.mul cU).mul cFlux)
    (fun x hx=>by
     have hdU := hdQ ((h.hU.2.1 t ht).of_le (by norm_num)) hx
     exact ((hdU.const_mul 2).mul (h.hasDerivAt_flux_U ht hx)).congr_deriv (by ring))
    (int_Q1 cInt1)
   simp only [pMa,(h.hbc t ht).1,(h.hbc t ht).2,mZ,zM,sS] at hftc1
   have hftc1_0 : (∫ x in (0:ℝ)..1,(2*U x t*deriv (U x) t +
     2*(4*x*(d1 (U · t) x - U x t*d1 (W · t) x))*d1 (U · t) x))=0 := by
    simpa using hftc1
   have hW1 : CD ℝ 1 (d1 (W · t)) Q1 :=
    (h.hW.2.1 t ht).derivWithin (udQ) (by norm_num)
   have cInt2 : CO (fun x=>8*x*U x t*d1 (U · t) x*d1 (W · t) x +
     U x t^2*L1 (W · t) x) Q1 :=
    (((((coC.mul coI).mul cU).mul cU1).mul cW1).add ((cU.pow 2).mul cLapW))
   have hftc2 := ftcI z1
    (((coC.mul coI).mul (cU.pow 2)).mul cW1)
    (fun x hx=>by
     have hdU := hdQ ((h.hU.2.1 t ht).of_le (by norm_num)) hx
     have hdW1 := hdQ hW1 hx
     exact ((((hdI x).const_mul 4).mul (hdU.pow 2)).mul hdW1).congr_deriv
      (by simp only [pMa,Pi.pow_apply,id_eq,L1,d2,d1];ring))
    (int_Q1 cInt2)
   simp only [pMa,(h.hbc t ht).2,mZ] at hftc2
   have hftc2_0 : (∫ x in (0:ℝ)..1,(8*x*U x t*d1 (U · t) x*d1 (W · t) x +
     U x t^2*L1 (W · t) x))=0 := by simpa using hftc2
   have hsp1 : (∫ x in (0:ℝ)..1,(2*U x t*deriv (U x) t +
     2*(4*x*(d1 (U · t) x - U x t*d1 (W · t) x))*d1 (U · t) x)) =
     (∫ x in (0:ℝ)..1,2*U x t*deriv (U x) t) +
     8*(∫ x in (0:ℝ)..1,x*d1 (U · t) x^2) -
     (∫ x in (0:ℝ)..1,8*x*U x t*d1 (U · t) x*d1 (W · t) x) := by
    have hcg : (∫ x in (0:ℝ)..1,2*(4*x*(d1 (U · t) x - U x t*d1 (W · t) x))*d1 (U · t) x) =
      ∫ x in (0:ℝ)..1,(8*(x*d1 (U · t) x^2) - 8*x*U x t*d1 (U · t) x*d1 (W · t) x) :=
     iCg fun x _=>by ring
    have cA : CO (fun x=>2*U x t*deriv (U x) t) Q1 := (coC.mul cU).mul cUt
    have cB : CO (fun x=>2*(4*x*(d1 (U · t) x - U x t*d1 (W · t) x))*d1 (U · t) x) Q1 :=
     (coC.mul cFlux).mul cU1
    have cC : CO (fun x=>8*(x*d1 (U · t) x^2)) Q1 :=
     coC.mul (coI.mul (cU1.pow 2))
    have cD : CO (fun x=>8*x*U x t*d1 (U · t) x*d1 (W · t) x) Q1 :=
     ((((coC.mul coI).mul cU).mul cU1).mul cW1)
    rw [iAd (int_Q1 cA) (int_Q1 cB),hcg,
     iSb (int_Q1 cC) (int_Q1 cD),iCm]
    ring
   have hsp2 : (∫ x in (0:ℝ)..1,(8*x*U x t*d1 (U · t) x*d1 (W · t) x +
     U x t^2*L1 (W · t) x)) =
     (∫ x in (0:ℝ)..1,8*x*U x t*d1 (U · t) x*d1 (W · t) x) +
     (∫ x in (0:ℝ)..1,U x t^2*L1 (W · t) x) := by
    have cD : CO (fun x=>8*x*U x t*d1 (U · t) x*d1 (W · t) x) Q1 :=
     ((((coC.mul coI).mul cU).mul cU1).mul cW1)
    have cE : CO (fun x=>U x t^2*L1 (W · t) x) Q1 := (cU.pow 2).mul cLapW
    exact iAd (int_Q1 cD) (int_Q1 cE)
   linarith
  have hE2p : 0 < E2 t := hE2_pos t htJ
  have hRL := rLad ((h.hU.2.1 t ht).of_le (by norm_num))
  have hyoung : -(∫ q in (0:ℝ)..1,U q t^2*L1 (W · t) q) ≤
    (1 / (8*E2 t))*(∫ q in (0:ℝ)..1,U q t^4) +
    2*E2 t*(∫ q in (0:ℝ)..1,L1 (W · t) q^2) := by
   have cA : CO (fun q=>(1 / (8*E2 t))*U q t^4) Q1 := coC.mul (cU.pow 4)
   have cB : CO (fun q=>2*E2 t*L1 (W · t) q^2) Q1 := coC.mul (cLapW.pow 2)
   have hpt : (∫ q in (0:ℝ)..1,-(U q t^2*L1 (W · t) q)) ≤
     ∫ q in (0:ℝ)..1,((1 / (8*E2 t))*U q t^4+2*E2 t*L1 (W · t) q^2) := by
    refine iMo z1
     (int_Q1 ((cU.pow 2).mul cLapW).neg) (int_Q1 (cA.add cB)) ?_
    intro q _
    have hsq : 0 ≤ (U q t^2 / (2*√(2*E2 t))+√(2*E2 t)*L1 (W · t) q)^2 := sqN _
    have hsm : √(2*E2 t)^2=2*E2 t := sqS (by positivity)
    have hne : √(2*E2 t) ≠ 0 := (sP.mpr (by positivity)).ne'
    have hexp : (U q t^2 / (2*√(2*E2 t))+√(2*E2 t)*L1 (W · t) q)^2 =
      (1 / (8*E2 t))*U q t^4+2*E2 t*L1 (W · t) q^2+U q t^2*L1 (W · t) q := by
     field_simp [hne,hE2p.ne'];rw [hsm];ring
    linarith
   rw [iNg,iAd (int_Q1 cA) (int_Q1 cB),
    iCm,iCm] at hpt
   exact hpt
  have hRL_scaled : (1 / (8*E2 t))*(∫ q in (0:ℝ)..1,U q t^4) ≤
    E2 t+∫ q in (0:ℝ)..1,q*d1 (U · t) q^2 := by
   have hmul := mNl hRL (show 0 ≤ 1 / (8*E2 t) by positivity)
   have heq : (1 / (8*E2 t))*(8*E2 t*(E2 t+∫ q in (0:ℝ)..1,q*d1 (U · t) q^2)) =
     E2 t+∫ q in (0:ℝ)..1,q*d1 (U · t) q^2 := by field_simp [hE2p.ne']
   linarith
  refine ⟨_,hd,?_⟩
  linarith [hibp,hyoung,hRL_scaled]
 have hE2_bd : ∀ t ∈ Ico 0 S,E2 t ≤ CE2 := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | htp
  · rw [hE20]
    have hT_pos : 0 < T := lLl h.hS hST
    have hE20_nn : 0 ≤ E20 := iNn z1 fun _ _=>sqN _
    have hexp : 1 ≤ exp (T+2*CL) := Real.one_le_exp (by linarith)
    nlinarith
  · have hle_eta : ∀ η ∈ Ioo 0 t,E2 t ≤ E2 η*exp (T+2*CL) := by
     intro η hη
     have hcc : Icc η t ⊆ Ioo 0 S := fun s hs=>⟨lLl hη.1 hs.1,lLt hs.2 ht.2⟩
     let g (s : ℝ) := 1+2*∫ q in (0:ℝ)..1,L1 (W · s) q^2
     have cLap2 : CO (fun s=>∫ q in (0:ℝ)..1,L1 (W · s) q^2) (Icc η t) := by
      have hW1 := h.hW.2.2.1.mono (pmR hcc)
      have hW2 := h.hW.2.2.2.1.mono (pmR hcc)
      exact cIQ ((coC.mul ((coF1.mul hW2).add hW1)).pow 2)
     have cg : CO g (Icc η t) := coC.add (coC.mul cLap2)
     have hG := gVr hη.2.le (hE2c.mono (hcc.trans iicS)) cg
      (fun s hs=>by
       obtain ⟨r,hdr,hle⟩ := hE2d s (hcc (iicC hs))
       have hnn : 0 ≤ 7*∫ q in (0:ℝ)..1,q*d1 (U · s) q^2 :=
        mL0 (by norm_num) (iNn z1 fun q hq=>by positivity [hq.1])
       exact ⟨r,by dsimp only [g];linarith,hdr⟩) t ⟨hη.2.le,le_rfl⟩
     have hint_g : (∫ s in η..t,g s) ≤ T+2*CL := by
      have c2L : CO (fun s=>2*∫ q in (0:ℝ)..1,L1 (W · s) q^2) (Icc η t) :=
       coC.mul cLap2
      dsimp only [g]
      rw [iAd iiC (c2L.intervalIntegrable_of_Icc hη.2.le),
       iCt,sEm,mO,iCm]
      have hL := hLap η t hη.1 hη.2.le ht.2
      linarith [hη.1,ht.2,hST]
     calc E2 t ≤ E2 η*exp (∫ s in η..t,g s) := hG
          _ ≤ E2 η*exp (T+2*CL) :=
            mNl (rElE.mpr hint_g) (hE2_pos η ⟨hη.1.le,hη.2.trans ht.2⟩).le
    have hlim : Tendsto (fun η=>E2 η*exp (T+2*CL)) (𝓝[>] 0) (𝓝 CE2) := by
     have hmem : ∀ᶠ η in 𝓝[>] (0:ℝ),η ∈ Ico 0 S := by
      filter_upwards [iMn h.hS] with η hη;exact ⟨hη.1.le,hη.2⟩
     have hE2_lim : Tendsto E2 (𝓝[>] 0) (𝓝 E20) := by
      rw [← hE20]
      exact (hE2c 0 ⟨le_rfl,h.hS⟩).tendsto.comp
       (tNw _ nWl hmem)
     exact hE2_lim.mul_const _
    have hev : ∀ᶠ η in 𝓝[>] (0:ℝ),E2 t ≤ E2 η*exp (T+2*CL) := by
     filter_upwards [iMn htp] with η hη;exact hle_eta η hη
    exact ge_of_tendsto hlim hev
 refine ⟨hE2_bd,?_⟩
 intro a b ha hab hbS
 have hle_eta : ∀ η ∈ Ioo 0 a,
   7*(∫ s in a..b,∫ q in (0:ℝ)..1,q*d1 (U · s) q^2) ≤ E2 η+(T+2*CL)*CE2 := by
  intro η hη
  have hηb : η ≤ b := hη.2.le.trans hab
  have hcc : Icc η b ⊆ Ioo 0 S := fun s hs=>⟨lLl hη.1 hs.1,lLt hs.2 hbS⟩
  have cDU : CO (fun s=>∫ q in (0:ℝ)..1,q*d1 (U · s) q^2) (Icc η b) := by
   have hU1 := h.hU.2.2.1.mono (pmR hcc)
   exact cIQ (coF1.mul (hU1.pow 2))
  have cLap2 : CO (fun s=>∫ q in (0:ℝ)..1,L1 (W · s) q^2) (Icc η b) := by
   have hW1 := h.hW.2.2.1.mono (pmR hcc)
   have hW2 := h.hW.2.2.2.1.mono (pmR hcc)
   exact cIQ ((coC.mul ((coF1.mul hW2).add hW1)).pow 2)
  let G1 (s : ℝ) := ∫ τ in η..s,∫ q in (0:ℝ)..1,q*d1 (U · τ) q^2
  let G2 (s : ℝ) := ∫ τ in η..s,(1+2*∫ q in (0:ℝ)..1,L1 (W · τ) q^2)
  have cG1 : CO G1 (Icc η b) := by
   simpa [uOl hηb] using cPi'
    (μ := volume) (a := η) (b₁ := η) (b₂ := b) (cDU.intervalIntegrable_of_Icc hηb) (by simp)
  have cG2 : CO G2 (Icc η b) := by
   simpa [uOl hηb] using cPi'
    (μ := volume) (a := η) (b₁ := η) (b₂ := b)
    ((coC.add (coC.mul cLap2)).intervalIntegrable_of_Icc hηb) (by simp)
  let Φ (s : ℝ) := E2 s+7*G1 s - CE2*G2 s
  have hΦc : CO Φ (Icc η b) :=
   ((hE2c.mono (hcc.trans iicS)).add (coC.mul cG1)).sub (coC.mul cG2)
  have hanti : AntitoneOn Φ (Icc η b) := by
   apply aoDn (cvI η b) hΦc
   · intro s hs
     rw [inI] at hs
     obtain ⟨r,hdr,_⟩ := hE2d s (hcc (iicC hs))
     have d1 : HasDerivAt G1 (∫ q in (0:ℝ)..1,q*d1 (U · s) q^2) s :=
      iHdR
       ((cDU.intervalIntegrable_of_Icc hηb).mono_set
        (uSu lMu (by simpa [uOl hηb] using iicC hs)))
       ((cDU.mono iicC).stronglyMeasurableAtFilter ioO s hs)
       (cDU.continuousAt (iCn hs.1 hs.2))
     have cg : CO (fun s=>1+2*∫ q in (0:ℝ)..1,L1 (W · s) q^2) (Icc η b) :=
      coC.add (coC.mul cLap2)
     have d2 : HasDerivAt G2 (1+2*∫ q in (0:ℝ)..1,L1 (W · s) q^2) s :=
      iHdR
       ((cg.intervalIntegrable_of_Icc hηb).mono_set
        (uSu lMu (by simpa [uOl hηb] using iicC hs)))
       ((cg.mono iicC).stronglyMeasurableAtFilter ioO s hs)
       (cg.continuousAt (iCn hs.1 hs.2))
     exact ((hdr.add (d1.const_mul 7)).sub (d2.const_mul CE2)).differentiableAt.differentiableWithinAt
   · intro s hs
     rw [inI] at hs
     obtain ⟨r,hdr,hle⟩ := hE2d s (hcc (iicC hs))
     have d1 : HasDerivAt G1 (∫ q in (0:ℝ)..1,q*d1 (U · s) q^2) s :=
      iHdR
       ((cDU.intervalIntegrable_of_Icc hηb).mono_set
        (uSu lMu (by simpa [uOl hηb] using iicC hs)))
       ((cDU.mono iicC).stronglyMeasurableAtFilter ioO s hs)
       (cDU.continuousAt (iCn hs.1 hs.2))
     have cg : CO (fun s=>1+2*∫ q in (0:ℝ)..1,L1 (W · s) q^2) (Icc η b) :=
      coC.add (coC.mul cLap2)
     have d2 : HasDerivAt G2 (1+2*∫ q in (0:ℝ)..1,L1 (W · s) q^2) s :=
      iHdR
       ((cg.intervalIntegrable_of_Icc hηb).mono_set
        (uSu lMu (by simpa [uOl hηb] using iicC hs)))
       ((cg.mono iicC).stronglyMeasurableAtFilter ioO s hs)
       (cg.continuousAt (iCn hs.1 hs.2))
     have hdΦ : HasDerivAt Φ _ s := (hdr.add (d1.const_mul 7)).sub (d2.const_mul CE2)
     change deriv Φ s ≤ 0;rw [hdΦ.deriv]
     have hE2s := hE2_bd s (iicS (hcc (iicC hs)))
     have hg_nn : 0 ≤ 1+2*∫ q in (0:ℝ)..1,L1 (W · s) q^2 := by
      have hnn : 0 ≤ ∫ q in (0:ℝ)..1,L1 (W · s) q^2 :=
       iNn z1 fun _ _=>sqN _
      linarith
     nlinarith [hle,hE2s,hg_nn]
  have hba := hanti ⟨le_rfl,hηb⟩ ⟨hηb,le_rfl⟩ hηb
  dsimp only [Φ,G1,G2] at hba
  simp only [iSm,mZ,aZ,sZ] at hba
  have hG1_mono : (∫ s in a..b,∫ q in (0:ℝ)..1,q*d1 (U · s) q^2) ≤
    ∫ s in η..b,∫ q in (0:ℝ)..1,q*d1 (U · s) q^2 := by
   have ha_mem : a ∈ uIcc η b := by rw [uOl hηb];exact ⟨hη.2.le,hab⟩
   have hsp := iAa
    ((cDU.intervalIntegrable_of_Icc hηb).mono_set (uSu lMu ha_mem))
    ((cDU.intervalIntegrable_of_Icc hηb).mono_set (uSu ha_mem rMu))
   have hnn : 0 ≤ ∫ s in η..a,∫ q in (0:ℝ)..1,q*d1 (U · s) q^2 :=
    iNn hη.2.le fun s _ =>
     iNn z1 fun q hq=>by positivity [hq.1]
   linarith
  have hG2_bd : (∫ τ in η..b,(1+2*∫ q in (0:ℝ)..1,L1 (W · τ) q^2)) ≤ T+2*CL := by
   have c2L : CO (fun τ=>2*∫ q in (0:ℝ)..1,L1 (W · τ) q^2) (Icc η b) :=
    coC.mul cLap2
   rw [iAd iiC (c2L.intervalIntegrable_of_Icc hηb),
    iCt,sEm,mO,iCm]
   have hL := hLap η b hη.1 hηb hbS
   linarith [hη.1,hbS,hST]
  have hCE2_nn : 0 ≤ CE2 := mL0 (iNn z1 fun _ _=>sqN _) (eP _).le
  have hE2b_nn : 0 ≤ E2 b := (hE2_pos b ⟨ha.le.trans hab,hbS⟩).le
  nlinarith [hba,hG1_mono,hG2_bd,hCE2_nn,hE2b_nn]
 have hlim : Tendsto (fun η=>E2 η+(T+2*CL)*CE2) (𝓝[>] 0) (𝓝 (E20+(T+2*CL)*CE2)) := by
  have hmem : ∀ᶠ η in 𝓝[>] (0:ℝ),η ∈ Ico 0 S := by
   filter_upwards [iMn h.hS] with η hη;exact ⟨hη.1.le,hη.2⟩
  have hE2_lim : Tendsto E2 (𝓝[>] 0) (𝓝 E20) := by
   rw [← hE20]
   exact (hE2c 0 ⟨le_rfl,h.hS⟩).tendsto.comp
    (tNw _ nWl hmem)
  exact hE2_lim.add_const _
 have h7 : 7*(∫ s in a..b,∫ q in (0:ℝ)..1,q*d1 (U · s) q^2) ≤ E20+(T+2*CL)*CE2 :=
  ge_of_tendsto hlim (by filter_upwards [iMn ha] with η hη;exact hle_eta η hη)
 have h4 : (∫ s in a..b,∫ q in (0:ℝ)..1,4*q*d1 (U · s) q^2) =
   4*(∫ s in a..b,∫ q in (0:ℝ)..1,q*d1 (U · s) q^2) := by
  rw [← iCm]
  refine iCg fun s _=>?_
  rw [← iCm]
  refine iCg fun q _=>by ring
 rw [h4];dsimp only [CDU];linarith
theorem lap1_W_and_gradW_bounds (h : Sol1D S U₀ V₀ W₀ U V W) {T CDU : ℝ}
  (hST : S ≤ T) (_hCDU_nn : 0 ≤ CDU)
  (hDU : ∀ a b,0 < a → a ≤ b → b < S →
   (∫ s in a..b,∫ q in (0:ℝ)..1,4*q*d1 (U · s) q^2) ≤ CDU) :
  let g0_norm := √(∫ q in (0:ℝ)..1,4*q*d1 V₀ q^2)
  let MV := g0_norm+√(T*CDU)
  let CW := √(∫ q in (0:ℝ)..1,L1 W₀ q^2)+2*√T*MV
  (∀ t ∈ Ioo 0 S,√(∫ q in (0:ℝ)..1,L1 (W · t) q^2) ≤ CW) ∧
  (∀ t ∈ Ioo 0 S,∀ q ∈ Q1,√q*|d1 (W · t) q| ≤ CW / 4) := by
 intro g0_norm MV CW
 have hT_pos : 0 < T := lLl h.hS hST
 have cH_U : CO (uncurry fun q s=>-2*√q*d1 (U · s) q) (Q1 ×ˢ Ioo 0 S) :=
  ((coC.mul (coSq.comp_continuousOn coF1)).mul h.hU.2.2.1)
 let hU_vec : ℝ → H := sR cH_U
 have hh_cont : CO hU_vec (Ioo 0 S) := coRt cH_U
 have hh_norm_sq : ∀ s ∈ Ioo 0 S,‖hU_vec s‖^2=∫ q in (0:ℝ)..1,4*q*d1 (U · s) q^2 := by
  intro s hs
  have hcs : CO (fun q=>-2*√q*d1 (U · s) q) Q1 :=
   (slQ cH_U (hs))
  dsimp only [hU_vec]
  rw [sR_eq_ap cH_U hs hcs,noR]
  refine iCg fun q hq=>?_
  have hq0 : 0 ≤ q := (by simpa [uOl z1] using hq : q ∈ Q1).1
  have hsq : √q^2=q := sqS hq0
  calc (-2*√q*d1 (U · s) q)^2=4*√q^2*d1 (U · s) q^2 := by ring
       _ = 4*q*d1 (U · s) q^2 := by rw [hsq]
 have hh_int : ∀ t ∈ Ico 0 S,IntervalIntegrable hU_vec volume 0 t ∧
   (∫ s in (0:ℝ)..t,‖hU_vec s‖) ≤ √(T*CDU) := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | htp
  · exact ⟨IntervalIntegrable.refl,by simp⟩
  ·
   have hmeas : AEStronglyMeasurable hU_vec (volume.restrict (Ioc 0 t)) :=
    (hh_cont.mono (iIooR ht.2.le)).aestronglyMeasurable mIo
     |>.mono_measure (mRc iAo).ge
   have hlint : ∫⁻ s in Ioc 0 t,‖hU_vec s‖ₑ ∂volume ≤ ENNReal.ofReal (√(T*CDU)) := by
    rw [← mRc iAo]
    let an (n : ℕ) : ℝ := t / ((n : ℝ)+2)
    let fn (n : ℕ) (s : ℝ) : ℝ≥0∞ := (Ioo (an n) t).indicator (fun r=>‖hU_vec r‖ₑ) s
    have hmono : Monotone fn := by
     intro m n hmn s
     refine Set.indicator_le_indicator_of_subset ?_ (fun _=>bot_le) s
     intro r hr
     have hle : an n ≤ an m := by
      dsimp only [an]
      exact dNl htp.le (by positivity) (by gcongr)
     exact ⟨lLt hle hr.1,hr.2⟩
    have hbase_aem : AEMeasurable (fun r=>‖hU_vec r‖ₑ) (volume.restrict (Ioo 0 t)) :=
     (hh_cont.mono (iIooR ht.2.le)).enorm.aemeasurable mIo
    have hfm : ∀ n,AEMeasurable (fn n) (volume.restrict (Ioo 0 t)) := fun n =>
     hbase_aem.indicator mIo
    have hsup_eq : (fun s=>‖hU_vec s‖ₑ) =ᵐ[volume.restrict (Ioo 0 t)] fun s=>⨆ n,fn n s := by
     filter_upwards [aRm mIo] with s hs
     apply le_antisymm
     · obtain ⟨n,hn⟩ := exists_nat_gt (t / s)
       have han : an n < s := by
        dsimp only [an]
        rw [div_lt_iff₀ (by positivity)]
        have h1 := (div_lt_iff₀ hs.1).mp hn
        nlinarith [hs.1]
       have hfn : fn n s=‖hU_vec s‖ₑ :=
        Set.indicator_of_mem (show s ∈ Ioo (an n) t from ⟨han,hs.2⟩) _
       exact hfn ▸ le_iSup (fun k=>fn k s) n
     · exact iSup_le fun n=>Set.indicator_le_self (Ioo (an n) t) _ s
    rw [lintegral_congr_ae hsup_eq,lintegral_iSup' hfm (Filter.Eventually.of_forall fun s m n hmn=>hmono hmn s)]
    refine iSup_le fun n=>?_
    have ha_pos : 0 < an n := by dsimp [an];positivity
    have ha_lt : an n < t := by
     dsimp only [an];rw [div_lt_iff₀ (by positivity)]
     have : (1:ℝ) < (n : ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
     nlinarith
    have hsub : Ioo (an n) t ⊆ Ioo 0 t := fun r hr=>⟨ha_pos.trans hr.1,hr.2⟩
    have hcc : Icc (an n) t ⊆ Ioo 0 S := fun r hr=>⟨lLl ha_pos hr.1,lLt hr.2 ht.2⟩
    have hcn : CO (fun r=>‖hU_vec r‖) (Icc (an n) t) := (hh_cont.mono hcc).norm
    have hlint_eq : ∫⁻ s in Ioo 0 t,fn n s ∂volume=ENNReal.ofReal (∫ s in (an n)..t,‖hU_vec s‖) := by
     dsimp only [fn]
     rw [lintegral_indicator mIo,mRr mIo,
      Set.inter_eq_left.mpr hsub,mRc iAo,
      iOl ha_lt.le,
      ofReal_integral_eq_lintegral_ofReal
       ((iiIoc ha_lt.le).mp (hcn.intervalIntegrable_of_Icc ha_lt.le))
       (Filter.Eventually.of_forall fun _=>nNn _)]
     refine lintegral_congr fun s=>(ofReal_norm (hU_vec s)).symm
    rw [hlint_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcs := imsL ha_lt.le (g := fun _=>(1:ℝ)) (h := fun r=>‖hU_vec r‖)
     coC hcn
    have hsq_eq : (∫ s in (an n)..t,‖hU_vec s‖^2) ≤ CDU := by
     have hcg : (∫ s in (an n)..t,‖hU_vec s‖^2) =
       ∫ s in (an n)..t,∫ q in (0:ℝ)..1,4*q*d1 (U · s) q^2 :=
      iCg fun s hs =>
       hh_norm_sq s (hcc (by simpa [uOl ha_lt.le] using hs))
     rw [hcg];exact hDU (an n) t ha_pos ha_lt.le ht.2
    have h1sq : (∫ s in (an n)..t,(1:ℝ)^2)=t - an n := by simp
    rw [h1sq] at hcs
    have hmul_le : (∫ s in (an n)..t,‖hU_vec s‖)^2 ≤ T*CDU := by
     have h1 : (∫ s in (an n)..t,(1:ℝ)*‖hU_vec s‖)=∫ s in (an n)..t,‖hU_vec s‖ := by simp
     rw [h1] at hcs
     have hta : t - an n ≤ T := by linarith [ht.2,hST,ha_pos]
     have hnn : 0 ≤ ∫ s in (an n)..t,‖hU_vec s‖^2 :=
      iNn ha_lt.le fun _ _=>sqN _
     calc (∫ s in (an n)..t,‖hU_vec s‖)^2
           ≤ (t - an n)*∫ s in (an n)..t,‖hU_vec s‖^2 := hcs
          _ ≤ T*CDU := mLm hta hsq_eq hnn hT_pos.le
    have hint_nn : 0 ≤ ∫ s in (an n)..t,‖hU_vec s‖ :=
     iNn ha_lt.le fun _ _=>nNn _
    calc ∫ s in (an n)..t,‖hU_vec s‖
         =√((∫ s in (an n)..t,‖hU_vec s‖)^2) := (sSq hint_nn).symm
         _ ≤ √(T*CDU) := sLs hmul_le
   have hint_on : IntegrableOn hU_vec (Ioc 0 t) volume :=
    ⟨hmeas,lLt hlint ENNReal.ofReal_lt_top⟩
   refine ⟨(iiIoc htp.le).mpr hint_on,?_⟩
   rw [iOl htp.le]
   have hto := ENNReal.toReal_mono eOrNt hlint
   rw [ENNReal.toReal_ofReal (sNn _)] at hto
   have heq : (∫⁻ s in Ioc 0 t,‖hU_vec s‖ₑ ∂volume).toReal=∫ s in Ioc 0 t,‖hU_vec s‖ := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _=>nNn _)
     hint_on.norm.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun s=>(ofReal_norm (hU_vec s)).symm
   linarith
 have cg0 : CO (fun q=>-2*√q*d1 V₀ q) Q1 :=
  (coC.mul coSq.continuousOn).mul
   (show CD ℝ 0 (d1 V₀) Q1 from
    h.hV₀.derivWithin (udQ) (by norm_num)).continuousOn
 let g₀ : H := oR (fun q=>-2*√q*d1 V₀ q) cg0
 have hg0_norm : ‖g₀‖=g0_norm := by
  have hsq := noR cg0
  have hcg : (∫ q in (0:ℝ)..1,(-2*√q*d1 V₀ q)^2)=∫ q in (0:ℝ)..1,4*q*d1 V₀ q^2 := by
   refine iCg fun q hq=>?_
   have hq0 : 0 ≤ q := (by simpa [uOl z1] using hq : q ∈ Q1).1
   calc (-2*√q*d1 V₀ q)^2=4*√q^2*d1 V₀ q^2 := by ring
        _ = 4*q*d1 V₀ q^2 := by rw [sqS hq0]
  rw [hcg] at hsq
  dsimp only [g₀,g0_norm]
  rw [← hsq,sSq (nNn _)]
 have hexp_h_int : ∀ t ∈ Ico 0 S,IntervalIntegrable (fun s=>exp s • hU_vec s) volume 0 t := by
  intro t ht
  have hbd : ∀ s ∈ Ioc 0 t,‖exp s • hU_vec s‖ ≤ exp t*‖hU_vec s‖ := by
   intro s hs
   rw [norm_smul,rNa,aOp (eP _)]
   exact mNr (rElE.mpr hs.2) (nNn _)
  rw [iiIoc ht.1]
  have hint0 := (iiIoc ht.1).mp (hh_int t ht).1
  refine (hint0.norm.const_mul (exp t)).mono' ?_ ?_
  · exact (coExp.aestronglyMeasurable).smul hint0.aestronglyMeasurable
  · filter_upwards [aRm mIc] with s hs;exact hbd s hs
 let g (t : ℝ) : H := (exp (-t) : ℝ) • g₀+(exp (-t) : ℝ) • ∫ s in (0:ℝ)..t,exp s • hU_vec s
 have hgc : CO g (Ico 0 S) := by
  intro t ht
  obtain ⟨b,htb,hbS⟩ := exists_between ht.2
  have hbJ : b ∈ Ico 0 S := ⟨ht.1.trans htb.le,hbS⟩
  have hprim : CO (fun x=>∫ s in (0:ℝ)..x,exp s • hU_vec s) (Icc 0 b) := by
   simpa [uOl hbJ.1] using
    cPi' (μ := volume) (a := (0:ℝ)) (b₁ := (0:ℝ)) (b₂ := b)
     (hexp_h_int b hbJ) (by simp)
  have hcg_b : CO g (Icc 0 b) :=
   ((coExp.comp continuous_neg).continuousOn.smul coC).add
    ((coExp.comp continuous_neg).continuousOn.smul hprim)
  have hnhds : Icc 0 b ∈ 𝓝[Ico 0 S] t := by
   rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
   refine ⟨Iio b,Iio_mem_nhds htb,fun s hs=>⟨hs.2.1,hs.1.le⟩⟩
  exact (hcg_b t ⟨ht.1,htb.le⟩).mono_of_mem_nhdsWithin hnhds
 have hg_bd : ∀ t ∈ Ico 0 S,‖g t‖ ≤ MV := by
  intro t ht
  have hsmul_int : (exp (-t) : ℝ) • ∫ s in (0:ℝ)..t,exp s • hU_vec s =
    ∫ s in (0:ℝ)..t,exp (-(t - s)) • hU_vec s := by
   rw [← intervalIntegral.integral_smul]
   refine iCg fun s _=>?_
   rw [smul_smul,← eAd];congr 2;ring
  have h1 : ‖(exp (-t) : ℝ) • g₀‖ ≤ g0_norm := by
   rw [norm_smul,rNa,aOp (eP _),hg0_norm]
   exact mul_le_of_le_one_left (sNn _) (eLo.mpr (by linarith [ht.1]))
  have h2 : ‖∫ s in (0:ℝ)..t,exp (-(t - s)) • hU_vec s‖ ≤ √(T*CDU) := by
   have hi := nIl
    (f := fun s=>exp (-(t - s)) • hU_vec s) (μ := volume) ht.1
   have hint_s : IntervalIntegrable (fun s=>exp (-(t - s)) • hU_vec s) volume 0 t := by
    have h' := (hexp_h_int t ht).smul (exp (-t))
    refine h'.congr fun s _=>?_
    dsimp only [Pi.smul_apply]
    rw [smul_smul,← eAd];congr 2;ring
   have hmono : (∫ s in (0:ℝ)..t,‖exp (-(t - s)) • hU_vec s‖) ≤ ∫ s in (0:ℝ)..t,‖hU_vec s‖ := by
    refine iMar ht.1 hint_s.norm (hh_int t ht).1.norm ?_
    filter_upwards [aRm measurableSet_Icc] with s hs
    rw [norm_smul,rNa,aOp (eP _)]
    exact mul_le_of_le_one_left (nNn _) (eLo.mpr (by linarith [hs.2]))
   linarith [hi,hmono,(hh_int t ht).2]
  dsimp only [g]
  rw [hsmul_int]
  calc ‖(exp (-t) : ℝ) • g₀+∫ s in (0:ℝ)..t,exp (-(t - s)) • hU_vec s‖
        ≤ ‖(exp (-t) : ℝ) • g₀‖+‖∫ s in (0:ℝ)..t,exp (-(t - s)) • hU_vec s‖ := nAl _ _
       _ ≤ g0_norm+√(T*CDU) := aLa h1 h2
 have hg_eq : ∀ s (hs : s ∈ Ioo 0 S),
   P (oR (V · s) ((slQ h.hV_cont (iicS hs))))=star B (g s) := by
  intro s hs
  have hsJ : s ∈ Ico 0 S := iicS hs
  have hsmulH : ∀ (T : H →L[ℂ] H) (r : ℝ) (x : H),T (r • x)=r • T x :=
   fun T r x=>(T.restrictScalars ℝ).map_smul r x
  let u_vec : ℝ → H := sR h.hU.1
  let v_vec : ℝ → H := sR h.hV_cont
  have hu_c : CO u_vec (Ico 0 S) := coRt h.hU.1
  have hv_c : CO v_vec (Ico 0 S) := coRt h.hV_cont
  have hv_duhamel : v_vec s=(exp (-s) : ℝ) • oR V₀ h.hV₀.continuousOn +
    (exp (-s) : ℝ) • ∫ τ in (0:ℝ)..s,exp τ • u_vec τ := by
   have hcc : Icc 0 s ⊆ Ico 0 S := fun r hr=>⟨hr.1,lLt hr.2 hs.2⟩
   have hV_Ioo : CO (uncurry V) (Q1 ×ˢ Ioo 0 S) :=
    h.hV_cont.mono (pmR iicS)
   have hV_tmI : ∀ q ∈ Q1,CD ℝ 1 (V q) (Ioo 0 S) := fun q hq =>
    (h.hV_tm q hq).mono iicS
   have hder : ∀ τ ∈ Ioo 0 s,HasDerivAt (fun r=>exp r • v_vec r) (exp τ • u_vec τ) τ := by
    intro τ hτ
    have hτI : τ ∈ Ioo 0 S := ⟨hτ.1,hτ.2.trans hs.2⟩
    have hv_ev : v_vec =ᶠ[𝓝 τ] sR hV_Ioo := by
     filter_upwards [ioO.mem_nhds hτI] with r hr
     dsimp only [v_vec,sR];rw [dif_pos (iicS hr),dif_pos hr]
    have hdV := (hdRt ioO hτI hV_Ioo hV_tmI h.V_deriv_Ioo).congr_of_eventuallyEq hv_ev
    have hsm := (Real.hasDerivAt_exp τ).smul hdV
    refine hsm.congr_deriv ?_
    have hcsV : CO (V · τ) Q1 := (h.hV_sp τ hτI).continuousOn
    have hcsU : CO (U · τ) Q1 := (h.hU.2.1 τ hτI).continuousOn
    have hvτ : v_vec τ=oR (V · τ) hcsV := by
     dsimp only [v_vec,sR];rw [dif_pos (iicS hτI)]
    have huτ : u_vec τ=oR (U · τ) hcsU := by
     dsimp only [u_vec,sR];rw [dif_pos (iicS hτI)]
    have hVt_eq : oR (fun q=>deriv (V q) τ)
      ((slQ h.V_deriv_Ioo (hτI))) =
      -(v_vec τ)+u_vec τ := by
     rw [hvτ,huτ]
     have hcsVneg : CO (fun q=>-V q τ) Q1 := hcsV.neg
     have hneg : -(oR (V · τ) hcsV)=oR (fun q=>-V q τ) hcsVneg := by
      have h1 := oRm (-1 : ℝ) hcsV
      have h2 : oR (fun q=>(-1 : ℝ)*V q τ) (coC.mul hcsV) =
        oR (fun q=>-V q τ) hcsVneg := oRc _ _ (fun q _=>by ring)
      rw [← h2,h1];simp
     have hadd : oR (fun q=>-V q τ) hcsVneg+oR (U · τ) hcsU =
       oR (fun q=>-V q τ+U q τ) (hcsVneg.add hcsU) := (oRa hcsVneg hcsU).symm
     rw [hneg,hadd]
     exact oRc _ _ (fun q hq=>(h.pde_Q1 hτI q ⟨hq.1.le,hq.2⟩).2.1)
    rw [hVt_eq,smul_add,smul_neg]
    abel
   have hftc := ftcI hs.1.le
    ((coExp.continuousOn).smul (hv_c.mono hcc)) hder
    (((coExp.continuousOn).smul (hu_c.mono hcc)).intervalIntegrable_of_Icc hs.1.le)
   have hv0 : v_vec 0=oR V₀ h.hV₀.continuousOn := by
    dsimp only [v_vec,sR];rw [dif_pos ⟨le_rfl,h.hS⟩]
    exact oRc _ _ (fun q hq=>(h.ini_Q1 q ⟨hq.1.le,hq.2⟩).2.1)
   change (∫ y in (0:ℝ)..s,exp y • u_vec y)=exp s • v_vec s - exp 0 • v_vec 0 at hftc
   rw [Real.exp_zero,one_smul,hv0] at hftc
   have heq : (exp s : ℝ) • v_vec s=oR V₀ h.hV₀.continuousOn +
     ∫ τ in (0:ℝ)..s,exp τ • u_vec τ := eq_add_of_sub_eq' hftc.symm
   calc v_vec s=(exp (-s) : ℝ) • ((exp s : ℝ) • v_vec s) := by
          rw [smul_smul,← eAd];simp
        _ = (exp (-s) : ℝ) • (oR V₀ h.hV₀.continuousOn+∫ τ in (0:ℝ)..s,exp τ • u_vec τ) := by
          rw [heq]
        _ = (exp (-s) : ℝ) • oR V₀ h.hV₀.continuousOn +
          (exp (-s) : ℝ) • ∫ τ in (0:ℝ)..s,exp τ • u_vec τ := smul_add _ _ _
  have hv_s : oR (V · s) ((slQ h.hV_cont (hsJ)))=v_vec s := by
   dsimp only [v_vec,sR];rw [dif_pos hsJ]
  rw [hv_s,hv_duhamel]
  dsimp only [g]
  rw [map_add,map_add,hsmulH,hsmulH,hsmulH,hsmulH]
  congr 1
  · congr 1;exact PoRB h.hV₀
  · congr 1
    have hcc : Icc 0 s ⊆ Ico 0 S := fun r hr=>⟨hr.1,lLt hr.2 hs.2⟩
    have hu_int : IntervalIntegrable (fun τ=>exp τ • u_vec τ) volume 0 s :=
     ((coExp.continuousOn).smul (hu_c.mono hcc)).intervalIntegrable_of_Icc hs.1.le
    rw [← P.intervalIntegral_comp_comm hu_int,← (star B).intervalIntegral_comp_comm (hexp_h_int s hsJ),
     iOl hs.1.le,iOl hs.1.le]
    refine iCa2 ?_
    rw [← mRc iAo]
    filter_upwards [aRm mIo] with τ hτ
    have hτI : τ ∈ Ioo 0 S := ⟨hτ.1,hτ.2.trans hs.2⟩
    rw [hsmulH,hsmulH];congr 1
    dsimp only [u_vec,hU_vec,sR]
    rw [dif_pos (iicS hτI),dif_pos hτI]
    exact PoRB ((h.hU.2.1 τ hτI).of_le (by norm_num))
 have hMV_nn : 0 ≤ MV := by dsimp only [MV,g0_norm];positivity
 have hlap : ∀ t ∈ Ioo 0 S,√(∫ q in (0:ℝ)..1,L1 (W · t) q^2) ≤ CW := by
  intro t ht
  have hD := dWL0 ht h.hW₀ h.hW₀_bc h.hW (fun s hs=>(h.hbc s hs).2)
   (fun q hq=>(h.hini q hq).2.2) h.hV_cont (fun q hq s hs=>(h.hpde q hq s hs).2.2)
   hMV_nn hgc hg_eq hg_bd
  have hsqt : √t ≤ √T := sLs (ht.2.le.trans hST)
  dsimp only [CW]
  nlinarith [hD,hsqt,hMV_nn]
 refine ⟨hlap,fun t ht q hq=>?_⟩
 have hsq := sqdL (h.hW.2.1 t ht) hq
 rw [aM,aOn (sNn q)] at hsq
 have hlt := hlap t ht
 linarith
set_option maxHeartbeats 400000 in
theorem alikakos_moser_U_Linf (h : Sol1D S U₀ V₀ W₀ U V W) {MW : ℝ} (hMW1 : 1 ≤ MW)
  (hgradW : ∀ t ∈ Ioo 0 S,∀ q ∈ Q1,√q*|d1 (W · t) q| ≤ MW)
  {C0 : ℝ} (hC0_1 : 1 ≤ C0) (hC0_m : (∫ q in (0:ℝ)..1,U₀ q) ≤ C0)
  (hC0_U0 : ∀ q ∈ Q1,U₀ q ≤ C0) :
  ∀ t ∈ Ico 0 S,∀ q ∈ Q1,U q t ≤ 8192*C0*MW^4 := by
 let A : ℝ := 512*MW^4
 have hA1 : 1 ≤ A := by dsimp only [A];nlinarith [pow_nonneg (by linarith : 0 ≤ MW) 3,sqN (MW - 1)]
 let B (k : ℕ) : ℝ := C0^(2^k)*A^(2^k - 1)*(16 : ℝ)^(2^k - k - 1)
 have hstep : ∀ k : ℕ,∀ t ∈ Ico 0 S,(∫ q in (0:ℝ)..1,U q t^(2^k)) ≤ B k := by
  intro k
  induction k with
  | zero =>
   intro t ht
   have hB0 : B 0=C0 := by dsimp only [B];simp
   rw [hB0];simp only [pow_zero,pow_one]
   rw [h.mass_U t ht];exact hC0_m
  | succ k ih =>
   set r : ℕ := 2^k
   have hr1 : 1 ≤ r := Nat.one_le_two_pow
   have hr_pos : (0:ℝ) < (r : ℝ) := by positivity
   have hr_ge1 : (1:ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
   let I2r (t : ℝ) := ∫ q in (0:ℝ)..1,U q t^(2*r)
   have h2pow : 2^(k+1)=2*r := by dsimp only [r];ring
   have hI2r_c : CO I2r (Ico 0 S) := cIQ (h.hU.1.pow (2*r))
   have hI2r_d : ∀ t ∈ Ioo 0 S,∃ d : ℝ,HasDerivAt I2r d t ∧
     d+I2r t ≤ A*(16 : ℝ)^k*B k^2 := by
    intro t ht
    have htJ : t ∈ Ico 0 S := iicS ht
    have hU_Ioo : CO (uncurry U) (Q1 ×ˢ Ioo 0 S) :=
     h.hU.1.mono (pmR iicS)
    have hd : HasDerivAt I2r (∫ q in (0:ℝ)..1,(2*r : ℝ)*U q t^(2*r - 1)*deriv (U q) t) t := by
     let F (q s : ℝ) := U q s^(2*r)
     have hF : CO (uncurry F) (Q1 ×ˢ Ioo 0 S) := hU_Ioo.pow (2*r)
     have hFt : ∀ q ∈ Q1,CD ℝ 1 (F q) (Ioo 0 S) := fun q hq=>(h.hU.2.2.2.2.1 q hq).pow (2*r)
     have hde : ∀ q ∈ Q1,∀ s ∈ Ioo 0 S,
       deriv (F q) s=(2*r : ℝ)*U q s^(2*r - 1)*deriv (U q) s := by
      intro q hq s hs
      have hdU : HasDerivAt (U q) (deriv (U q) s) s := by
       have h1 := ((h.hU.2.2.2.2.1 q hq).differentiableOn (by norm_num) s hs).hasDerivWithinAt.hasDerivAt
        (ioO.mem_nhds hs)
       rwa [dwMn (ioO.mem_nhds hs)] at h1
      have h1 := hdU.pow (2*r)
      refine (h1.congr_deriv ?_).deriv
      push_cast;ring
     have hFdt : CO (fun p : ℝ × ℝ=>deriv (F p.1) p.2) (Q1 ×ˢ Ioo 0 S) :=
      ((coC.mul (hU_Ioo.pow (2*r - 1))).mul h.hU.2.2.2.2.2).congr
       fun p hp=>hde p.1 hp.1 p.2 hp.2
     have hraw := iHd ioO ht hF hFt hFdt
     refine hraw.congr_deriv (iCg fun q hq=>?_)
     exact hde q (by simpa [uOl z1] using hq) t ht
    have cU : CO (U · t) Q1 := (h.hU.2.1 t ht).continuousOn
    have cU1 : CO (d1 (U · t)) Q1 :=
     (slQ h.hU.2.2.1 (ht))
    have cW1 : CO (d1 (W · t)) Q1 :=
     (slQ h.hW.2.2.1 (ht))
    have cUt : CO (fun q=>deriv (U q) t) Q1 :=
     (slQ h.hU.2.2.2.2.2 (ht))
    have hibp : (∫ q in (0:ℝ)..1,(2*r : ℝ)*U q t^(2*r - 1)*deriv (U q) t) =
      -((2*r : ℝ)*((2*r - 1 : ℕ) : ℝ)) *
       ∫ q in (0:ℝ)..1,4*q*U q t^(2*r - 2)*d1 (U · t) q *
        (d1 (U · t) q - U q t*d1 (W · t) q) := by
     have cFlux : CO (fun x=>4*x*(d1 (U · t) x - U x t*d1 (W · t) x)) Q1 :=
      (coC.mul coI).mul (cU1.sub (cU.mul cW1))
     have cG1 : CO (fun x=>(2*r : ℝ)*U x t^(2*r - 1)*deriv (U x) t) Q1 :=
      (coC.mul (cU.pow (2*r - 1))).mul cUt
     have cG2 : CO (fun x=>((2*r : ℝ)*((2*r - 1 : ℕ) : ℝ)) *
       (4*x*U x t^(2*r - 2)*d1 (U · t) x*(d1 (U · t) x - U x t*d1 (W · t) x))) Q1 :=
      coC.mul ((((coC.mul coI).mul (cU.pow (2*r - 2))).mul cU1).mul
       (cU1.sub (cU.mul cW1)))
     have hftc := ftcI z1
      ((coC.mul (cU.pow (2*r - 1))).mul cFlux)
      (fun x hx=>by
       have hdU := hdQ ((h.hU.2.1 t ht).of_le (by norm_num)) hx
       have hdP := (hdU.pow (2*r - 1)).const_mul (2*r : ℝ)
       have hprod := hdP.mul (h.hasDerivAt_flux_U ht hx)
       refine hprod.congr_deriv ?_
       have hsub : 2*r - 1 - 1=2*r - 2 := by omega
       simp only [Pi.add_apply,Pi.pow_apply,hsub];ring)
      (int_Q1 (cG1.add cG2))
     simp only [pMa,Pi.pow_apply,(h.hbc t ht).1,(h.hbc t ht).2,mZ,zM,sS] at hftc
     have hftc0 : (∫ x in (0:ℝ)..1,((2*r : ℝ)*U x t^(2*r - 1)*deriv (U x) t +
       ((2*r : ℝ)*((2*r - 1 : ℕ) : ℝ)) *
        (4*x*U x t^(2*r - 2)*d1 (U · t) x*(d1 (U · t) x - U x t*d1 (W · t) x))))=0 := by
      simpa using hftc
     rw [iAd (int_Q1 cG1) (int_Q1 cG2),iCm] at hftc0
     linarith
    let f (q : ℝ) := U q t^r
    have hU1_cd : CD ℝ 1 (U · t) Q1 := (h.hU.2.1 t ht).of_le (by norm_num)
    have hf : CD ℝ 1 f Q1 := hU1_cd.pow r
    have hdd1_f : ∀ q ∈ Q1,d1 f q=(r : ℝ)*U q t^(r - 1)*d1 (U · t) q := by
     intro q hq
     have hdU : HasDerivWithinAt (U · t) (d1 (U · t) q) Q1 q :=
      (hU1_cd.differentiableOn (by norm_num) q hq).hasDerivWithinAt
     exact ((hdU.pow r).congr_deriv (by ring)).derivWithin (udQ q hq)
    have hcoeff_cast : ((2*r - 1 : ℕ) : ℝ)=2*(r : ℝ) - 1 := by
     have : 1 ≤ 2*r := by omega
     rw [Nat.cast_sub this];push_cast;ring
    have hderiv_le : (∫ q in (0:ℝ)..1,(2*r : ℝ)*U q t^(2*r - 1)*deriv (U q) t) ≤
      -4*(∫ q in (0:ℝ)..1,q*d1 f q^2)+8*(r : ℝ)^2*MW^2*I2r t := by
     rw [hibp,hcoeff_cast]
     have hP_pos : 0 ≤ (2*(r : ℝ))*(2*(r : ℝ) - 1) := by nlinarith [hr_ge1]
     have hP_ge : 2*(r : ℝ)^2 ≤ (2*(r : ℝ))*(2*(r : ℝ) - 1) := by nlinarith [hr_ge1]
     have hP_le : (2*(r : ℝ))*(2*(r : ℝ) - 1) ≤ 4*(r : ℝ)^2 := by nlinarith [hr_ge1]
     have hpt : ∀ q ∈ Q1,
       -((2*(r : ℝ))*(2*(r : ℝ) - 1))*(4*q*U q t^(2*r - 2)*d1 (U · t) q *
        (d1 (U · t) q - U q t*d1 (W · t) q)) ≤
       -4*(q*d1 f q^2)+8*(r : ℝ)^2*MW^2*U q t^(2*r) := by
      intro q hq
      have hWbd := hgradW t ht q hq
      have hqW2 : q*d1 (W · t) q^2 ≤ MW^2 := by
       have h1 : (√q*|d1 (W · t) q|)^2 ≤ MW^2 :=
        pL0 (by positivity) hWbd 2
       calc q*d1 (W · t) q^2=√q^2*|d1 (W · t) q|^2 := by rw [sqS hq.1,sqA]
            _ = (√q*|d1 (W · t) q|)^2 := by ring
            _ ≤ MW^2 := h1
      have hpow1 : U q t^(2*r - 2)*U q t^2=U q t^(2*r) := by
       rw [← pow_add];congr 1;omega
      have hpow2 : (U q t^(r - 1))^2=U q t^(2*r - 2) := by
       rw [← pow_mul];congr 1;omega
      have hquad : 0 ≤ 2*q*U q t^(2*r - 2)*(d1 (U · t) q - U q t*d1 (W · t) q)^2 +
        0 := by positivity [hq.1,(h.hpos q hq t ht).1.le]
      have hy1 : -(4*q*U q t^(2*r - 2)*d1 (U · t) q*(d1 (U · t) q - U q t*d1 (W · t) q)) ≤
        -2*q*U q t^(2*r - 2)*d1 (U · t) q^2+2*q*U q t^(2*r)*d1 (W · t) q^2 := by
       have hsq : 0 ≤ 2*q*U q t^(2*r - 2)*(d1 (U · t) q - U q t*d1 (W · t) q)^2 :=
        by positivity [hq.1,(h.hpos q hq t ht).1.le]
       have hexp : 2*q*U q t^(2*r - 2)*(d1 (U · t) q - U q t*d1 (W · t) q)^2 =
         2*q*U q t^(2*r - 2)*d1 (U · t) q^2 -
         4*q*U q t^(2*r - 2)*d1 (U · t) q*(U q t*d1 (W · t) q) +
         2*q*(U q t^(2*r - 2)*U q t^2)*d1 (W · t) q^2 := by ring
       rw [hpow1] at hexp
       linarith
      have hy2 : -2*q*U q t^(2*r - 2)*d1 (U · t) q^2+2*q*U q t^(2*r)*d1 (W · t) q^2 ≤
        -2*q*U q t^(2*r - 2)*d1 (U · t) q^2+2*MW^2*U q t^(2*r) := by
       have hposU2r : 0 ≤ U q t^(2*r) := pow_nonneg (h.hpos q hq t ht).1.le _
       nlinarith [hqW2,hposU2r]
      have hmul := mNl (hy1.trans hy2) hP_pos
      have hfq : q*d1 f q^2=(r : ℝ)^2*(q*U q t^(2*r - 2)*d1 (U · t) q^2) := by
       rw [hdd1_f q hq]
       calc q*((r : ℝ)*U q t^(r - 1)*d1 (U · t) q)^2
            =(r : ℝ)^2*(q*(U q t^(r - 1))^2*d1 (U · t) q^2) := by ring
            _ = (r : ℝ)^2*(q*U q t^(2*r - 2)*d1 (U · t) q^2) := by rw [hpow2]
      have hnn1 : 0 ≤ q*U q t^(2*r - 2)*d1 (U · t) q^2 :=
       by positivity [hq.1,(h.hpos q hq t ht).1.le]
      have hnn2 : 0 ≤ MW^2*U q t^(2*r) :=
       by positivity [(h.hpos q hq t ht).1.le]
      rw [hfq]
      nlinarith [hmul,hP_ge,hP_le,hnn1,hnn2]
     have cLHS : CO (fun q=>-((2*(r : ℝ))*(2*(r : ℝ) - 1)) *
       (4*q*U q t^(2*r - 2)*d1 (U · t) q*(d1 (U · t) q - U q t*d1 (W · t) q))) Q1 :=
      coC.mul ((((coC.mul coI).mul (cU.pow (2*r - 2))).mul cU1).mul
       (cU1.sub (cU.mul cW1)))
     have cf1 : CO (d1 f) Q1 :=
      (show CD ℝ 0 (d1 f) Q1 from
       hf.derivWithin (udQ) (by norm_num)).continuousOn
     have cR1 : CO (fun q=>-4*(q*d1 f q^2)) Q1 :=
      coC.mul (coI.mul (cf1.pow 2))
     have cR2 : CO (fun q=>8*(r : ℝ)^2*MW^2*U q t^(2*r)) Q1 :=
      coC.mul (cU.pow (2*r))
     have cR12 : CO (fun q=>-4*(q*d1 f q^2)+8*(r : ℝ)^2*MW^2*U q t^(2*r)) Q1 :=
      cR1.add cR2
     have hmono := iMo z1
      (int_Q1 cLHS) (int_Q1 cR12) hpt
     rw [iCm,iAd (int_Q1 cR1) (int_Q1 cR2),
      iCm,iCm] at hmono
     exact hmono
    let K : ℝ := 8*(r : ℝ)^2*MW^2+1
    have hK_pos : 0 < K := by dsimp only [K];positivity
    have hrMW1 : 1 ≤ (r : ℝ)^2*MW^2 :=
     one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr_ge1) (one_le_pow₀ hMW1)
    have hK_le : K ≤ 9*(r : ℝ)^2*MW^2 := by dsimp only [K];linarith
    have hRN := rNsh hf (fun q hq=>pow_nonneg (h.hpos q hq t ht).1.le r) (show (0:ℝ) < 4 / K by positivity)
    have hf2_eq : (∫ q in (0:ℝ)..1,f q^2)=I2r t := by
     refine iCg fun q _=>by dsimp only [f];rw [← pow_mul];ring_nf
    have hf1_bd : (∫ q in (0:ℝ)..1,f q) ≤ B k := ih t htJ
    have hf1_nn : 0 ≤ ∫ q in (0:ℝ)..1,f q :=
     iNn z1 fun q hq =>
      pow_nonneg (h.hpos q hq t ht).1.le r
    rw [hf2_eq] at hRN
    have hmul_RN := mNl hRN hK_pos.le
    have hK4 : K*(4 / K)=4 := by field_simp [hK_pos.ne']
    have h16e : 16+16 / (4 / K)=16+4*K := by field_simp [hK_pos.ne'];ring
    rw [mul_add,← mAs,hK4,h16e] at hmul_RN
    have hcoef_le : K*(16+4*K) ≤ A*(16 : ℝ)^k := by
     have hr4 : ((r : ℝ)^2)^2=(16 : ℝ)^k := by
      dsimp only [r]
      push_cast
      rw [← pow_mul,← pow_mul]
      calc (2 : ℝ)^(k*(2*2))=((2 : ℝ)^4)^k := by rw [← pow_mul];congr 1;ring
           _ = (16 : ℝ)^k := by norm_num
     have h1 : 16+4*K ≤ 52*(r : ℝ)^2*MW^2 := by linarith [hK_le,hrMW1]
     have h2 : K*(16+4*K) ≤ (9*(r : ℝ)^2*MW^2)*(52*(r : ℝ)^2*MW^2) :=
      mLm hK_le h1 (by positivity) (by positivity)
     have h3 : (9*(r : ℝ)^2*MW^2)*(52*(r : ℝ)^2*MW^2) =
       468*((r : ℝ)^2)^2*MW^4 := by ring
     rw [h3,hr4] at h2
     dsimp only [A]
     have hnn : 0 ≤ (16 : ℝ)^k*MW^4 := by positivity
     nlinarith
    have hsq_bd : (∫ q in (0:ℝ)..1,f q)^2 ≤ B k^2 :=
     pL0 hf1_nn hf1_bd 2
    have hterm_le : K*(16+4*K)*(∫ q in (0:ℝ)..1,f q)^2 ≤ A*(16 : ℝ)^k*B k^2 :=
     mLm hcoef_le hsq_bd (sqN _) (by positivity)
    refine ⟨_,hd,?_⟩
    dsimp only [K] at hmul_RN hterm_le
    linarith [hderiv_le,hmul_RN,hterm_le]
   intro t ht
   rw [h2pow]
   have hB_rec : A*(16 : ℝ)^k*B k^2=B (k+1) := by
    dsimp only [B]
    have h1 : 2^(k+1)=2^k+2^k := by ring
    have h2 : 2^(k+1) - 1=1+(2^k - 1)+(2^k - 1) := by
     have : 1 ≤ 2^k := Nat.one_le_two_pow;omega
    have h3 : 2^(k+1) - (k+1) - 1=k+(2^k - k - 1)+(2^k - k - 1) := by
     have hpow : k+1 ≤ 2^k := Nat.lt_two_pow_self
     omega
    rw [h2,h3,h1,pow_add,pow_add,pow_add,pow_add,pow_add,pow_one]
    ring
   have hI0_le : I2r 0 ≤ B (k+1) := by
    have h1 : I2r 0 ≤ C0^(2*r) := by
     have hcg : I2r 0=∫ q in (0:ℝ)..1,U₀ q^(2*r) :=
      iCg fun q hq=>by
       rw [(h.ini_Q1 q (by simpa [uOl z1] using hq)).1]
     rw [hcg]
     have hmono := iMo z1
      (int_Q1 (h.hU₀.continuousOn.pow (2*r))) iiC
      (fun q hq=>pL0 (h.hU₀_pos q hq).le (hC0_U0 q hq) (2*r))
     simpa using hmono
    have h2 : C0^(2*r) ≤ B (k+1) := by
     dsimp only [B];rw [h2pow]
     have hA_pow : 1 ≤ A^(2*r - 1) := one_le_pow₀ hA1
     have h16_pow : 1 ≤ (16 : ℝ)^(2*r - (k+1) - 1) := one_le_pow₀ (by norm_num)
     have hC_nn : 0 ≤ C0^(2*r) := by positivity
     calc C0^(2*r)=C0^(2*r)*1*1 := by ring
          _ ≤ C0^(2*r)*A^(2*r - 1)*(16 : ℝ)^(2*r - (k+1) - 1) :=
            mLm (mNl hA_pow hC_nn) h16_pow (by norm_num) (by positivity)
    exact h1.trans h2
   rcases ht.1.eq_or_lt with rfl | htp
   · exact hI0_le
   · let Φ (s : ℝ) := exp s*(I2r s - B (k+1))
     have hcc : Icc 0 t ⊆ Ico 0 S := fun s hs=>⟨hs.1,lLt hs.2 ht.2⟩
     have hΦc : CO Φ (Icc 0 t) :=
      (coExp.continuousOn).mul ((hI2r_c.mono hcc).sub coC)
     have hanti : AntitoneOn Φ (Icc 0 t) := by
      apply aoDn (cvI 0 t) hΦc
      · intro s hs
        rw [inI] at hs
        obtain ⟨d,hd,_⟩ := hI2r_d s ⟨hs.1,hs.2.trans ht.2⟩
        exact ((Real.hasDerivAt_exp s).mul (hd.sub_const _)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [inI] at hs
        obtain ⟨d,hd,hle⟩ := hI2r_d s ⟨hs.1,hs.2.trans ht.2⟩
        have hdΦ : HasDerivAt Φ (exp s*(d+I2r s - B (k+1))) s :=
         ((Real.hasDerivAt_exp s).mul (hd.sub_const _)).congr_deriv (by ring)
        change deriv Φ s ≤ 0;rw [hdΦ.deriv]
        rw [hB_rec] at hle
        exact mul_nonpos_of_nonneg_of_nonpos (eP s).le (by linarith)
     have h := hanti ⟨le_rfl,ht.1⟩ ⟨ht.1,le_rfl⟩ ht.1
     dsimp only [Φ] at h
     rw [Real.exp_zero,oM] at h
     have hle0 : exp t*(I2r t - B (k+1)) ≤ 0 := by linarith [h,hI0_le]
     have hsub0 : I2r t - B (k+1) ≤ 0 := nonpos_of_mul_nonpos_right hle0 (eP t)
     linarith
 intro t ht q₀ hq₀
 let L : ℝ := 16*A*C0
 have hL_eq : L=8192*C0*MW^4 := by dsimp only [L,A];ring
 rw [← hL_eq]
 have hL_pos : 0 < L := by dsimp only [L];positivity
 by_contra hgt
 push Not at hgt
 let η : ℝ := (U q₀ t - L) / 2
 have hη : 0 < η := by dsimp only [η];linarith
 have hcU : CO (U · t) Q1 :=
  (slQ h.hU.1 (ht))
 obtain ⟨δ,hδ,hball⟩ := Metric.continuousWithinAt_iff.mp (hcU q₀ hq₀) η hη
 let a : ℝ := max 0 (q₀ - δ / 2)
 let b : ℝ := min 1 (q₀+δ / 2)
 have hab : a < b := by
  dsimp only [a,b]
  rw [max_lt_iff,lt_min_iff,lt_min_iff]
  exact ⟨⟨by norm_num,by linarith [hq₀.1]⟩,⟨by linarith [hq₀.2],by linarith⟩⟩
 have hsubQ : Icc a b ⊆ Q1 := fun q hq=>⟨lTr (lMl _ _) hq.1,lTr hq.2 (mnL _ _)⟩
 have hge_sub : ∀ q ∈ Icc a b,L+η ≤ U q t := by
  intro q hq
  have hqQ : q ∈ Q1 := hsubQ hq
  have hdist : dist q q₀ < δ := by
   rw [rDe,abs_lt]
   have h1 : q₀ - δ / 2 ≤ q := lTr (lMr _ _) hq.1
   have h2 : q ≤ q₀+δ / 2 := lTr hq.2 (mnR _ _)
   constructor <;> linarith
  have hclose := hball hqQ hdist
  rw [rDe,abs_lt] at hclose
  dsimp only [η] at hclose ⊢;linarith
 have hbound : ∀ k : ℕ,(b - a)*((L+η) / L)^(2^k) ≤ 1 := by
  intro k
  have hBk_le : B k ≤ L^(2^k) := by
   dsimp only [B,L]
   have h1 : A^(2^k - 1) ≤ A^(2^k) := pow_le_pow_right₀ hA1 (Nat.sub_le _ _)
   have h2 : (16 : ℝ)^(2^k - k - 1) ≤ (16 : ℝ)^(2^k) :=
    pow_le_pow_right₀ (by norm_num) ((Nat.sub_le _ _).trans (Nat.sub_le _ _))
   calc C0^(2^k)*A^(2^k - 1)*(16 : ℝ)^(2^k - k - 1)
         ≤ C0^(2^k)*A^(2^k)*(16 : ℝ)^(2^k) :=
          mLm (mNl h1 (by positivity)) h2 (by positivity) (by positivity)
        _ = (16*A*C0)^(2^k) := by rw [← mP,← mP];congr 1;ring
  have hint_all : IntervalIntegrable (fun q=>U q t^(2^k)) volume 0 1 :=
   (hcU.pow (2^k)).intervalIntegrable_of_Icc z1
  have h_ab_le : (∫ q in a..b,U q t^(2^k)) ≤ ∫ q in (0:ℝ)..1,U q t^(2^k) := by
   have haQ : a ∈ uIcc (0:ℝ) 1 := by rw [uOl (by norm_num)];exact hsubQ ⟨le_rfl,hab.le⟩
   have hbQ : b ∈ uIcc (0:ℝ) 1 := by rw [uOl (by norm_num)];exact hsubQ ⟨hab.le,le_rfl⟩
   have hsp1 := iAa
    (hint_all.mono_set (uSu lMu haQ))
    (hint_all.mono_set (uSu haQ hbQ))
   have hsp2 := iAa
    (hint_all.mono_set (uSu lMu hbQ))
    (hint_all.mono_set (uSu hbQ rMu))
   have hnn1 : 0 ≤ ∫ q in (0:ℝ)..a,U q t^(2^k) :=
    iNn (lMl _ _) fun q hq =>
     pow_nonneg (h.pos_J q ⟨hq.1,hq.2.trans (hsubQ ⟨le_rfl,hab.le⟩).2⟩ t ht).1.le _
   have hnn2 : 0 ≤ ∫ q in b..1,U q t^(2^k) :=
    iNn (mnL _ _) fun q hq =>
     pow_nonneg (h.pos_J q ⟨(hsubQ ⟨hab.le,le_rfl⟩).1.trans hq.1,hq.2⟩ t ht).1.le _
   linarith
  have hlow : (b - a)*(L+η)^(2^k) ≤ ∫ q in a..b,U q t^(2^k) := by
   have hmono := iMo hab.le iiC
    ((hcU.pow (2^k)).mono hsubQ |>.intervalIntegrable_of_Icc hab.le)
    (fun q hq=>pL0 (by linarith) (hge_sub q hq) (2^k))
   simpa [iCt,sEm] using hmono
  have htot : (b - a)*(L+η)^(2^k) ≤ L^(2^k) :=
   hlow.trans (h_ab_le.trans ((hstep k t ht).trans hBk_le))
  have hLpow : 0 < L^(2^k) := pow_pos hL_pos _
  rw [div_pow,← mul_div_assoc,div_le_one hLpow]
  exact htot
 obtain ⟨k,hk⟩ := exists_nat_gt (1 / ((b - a)*(η / L)))
 have h2k : (k : ℝ) ≤ (2^k : ℕ) := by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
 have hbern : 1+((2^k : ℕ) : ℝ)*(η / L) ≤ (1+η / L)^(2^k) :=
  one_add_mul_le_pow (by linarith [show 0 ≤ η / L by positivity] : (-2 : ℝ) ≤ η / L) (2^k)
 have hrew : (L+η) / L=1+η / L := by field_simp [hL_pos.ne']
 have hba : 0 < b - a := sbP.mpr hab
 have hbig : 1 < (b - a)*(1+((2^k : ℕ) : ℝ)*(η / L)) := by
  have h1 := (div_lt_iff₀ (show 0 < (b - a)*(η / L) by positivity)).mp hk
  have h2 : (k : ℝ)*((b - a)*(η / L)) ≤ ((2^k : ℕ) : ℝ)*((b - a)*(η / L)) :=
   mNr h2k (by positivity)
  linarith [hba]
 have hcontr := hbound k
 rw [hrew] at hcontr
 nlinarith [mNl hbern hba.le,hbig,hcontr]
theorem apriori_Linf_bounds {T : ℝ} (hT : 0 < T)
  {U₀ V₀ W₀ : ℝ → ℝ}
  (hU₀ : CD ℝ 2 U₀ Q1) (hV₀ : CD ℝ 1 V₀ Q1) (_hW₀ : CD ℝ 2 W₀ Q1)
  (hU₀_pos : ∀ q ∈ Q1,0 < U₀ q) (_hV₀_pos : ∀ q ∈ Q1,0 < V₀ q) (_hW₀_pos : ∀ q ∈ Q1,0 < W₀ q)
  (_hU₀_bc : d1 U₀ 1=0) (_hW₀_bc : d1 W₀ 1=0) :
  ∃ CU CV CW_inf CW_lap MW CDU : ℝ,
   0 < CU ∧ 0 < CV ∧ 0 < CW_inf ∧ 0 < CW_lap ∧ 0 < MW ∧ 0 < CDU ∧
   ∀ S : ℝ,S ≤ T → ∀ U V W : ℝ → ℝ → ℝ,
    Sol1D S U₀ V₀ W₀ U V W →
    (∀ t ∈ Ico 0 S,∀ q ∈ Q1,U q t ≤ CU ∧ V q t ≤ CV) ∧
    (∀ t ∈ Ioo 0 S,∀ q ∈ Q1,W q t ≤ CW_inf ∧ √q*|d1 (W · t) q| ≤ MW) ∧
    (∀ t ∈ Ioo 0 S,√(∫ q in (0:ℝ)..1,L1 (W · t) q^2) ≤ CW_lap) ∧
    (∀ a b,0 < a → a ≤ b → b < S →
     (∫ s in a..b,∫ q in (0:ℝ)..1,4*q*d1 (U · s) q^2) ≤ CDU) := by
 obtain ⟨cU0,hcU0⟩ := iCp.exists_bound_of_continuousOn hU₀.continuousOn
 obtain ⟨cV0,hcV0⟩ := iCp.exists_bound_of_continuousOn hV₀.continuousOn
 let m₀ := ∫ q in (0:ℝ)..1,U₀ q
 let mV₀ := ∫ q in (0:ℝ)..1,V₀ q
 let mW₀ := ∫ q in (0:ℝ)..1,W₀ q
 have hm₀ : 0 < m₀ := by
  obtain ⟨c,hc⟩ := iCp.exists_isMinOn (nonempty_Icc.mpr z1) hU₀.continuousOn
  have hge : (∫ _ in (0:ℝ)..1,U₀ c) ≤ ∫ q in (0:ℝ)..1,U₀ q :=
   iMo z1
    iiC (int_Q1 hU₀.continuousOn) (fun q hq=>hc.2 hq)
  have hge' : U₀ c ≤ m₀ := by simpa [m₀] using hge
  exact lLl (hU₀_pos c hc.1) hge'
 let Y0 := (∫ q in (0:ℝ)..1,(U₀ q*Real.log (U₀ q)+1)) +
  2*m₀*(∫ q in (0:ℝ)..1,4*q*d1 W₀ q^2)+(∫ q in (0:ℝ)..1,V₀ q^2)
 have hY0_nn : 0 ≤ Y0 := by
  have h1 : 0 ≤ ∫ q in (0:ℝ)..1,(U₀ q*Real.log (U₀ q)+1) :=
   iNn z1 fun q hq =>
    lTr (hU₀_pos q hq).le (mul_log_add_one_ge (hU₀_pos q hq))
  have h2 : 0 ≤ 2*m₀*∫ q in (0:ℝ)..1,4*q*d1 W₀ q^2 :=
   mL0 (by positivity) (iNn z1 fun q hq=>by positivity [hq.1])
  have h3 : 0 ≤ ∫ q in (0:ℝ)..1,V₀ q^2 :=
   iNn z1 fun _ _=>sqN _
  dsimp only [Y0];linarith
 let CY := (Y0+4*m₀*T)*exp (6*m₀*T)
 let CL := (Y0+(4*m₀+6*m₀*CY)*T) / m₀
 have hCL_nn : 0 ≤ CL := by dsimp only [CL,CY];positivity
 let E20 := ∫ q in (0:ℝ)..1,U₀ q^2
 have hE20_nn : 0 ≤ E20 := iNn z1 fun _ _=>sqN _
 let CE2 := E20*exp (T+2*CL)
 let CDU := (4 / 7)*(E20+(T+2*CL)*CE2)
 have hCDU_nn : 0 ≤ CDU := by dsimp only [CDU,CE2];positivity
 let g0_norm := √(∫ q in (0:ℝ)..1,4*q*d1 V₀ q^2)
 let MV := g0_norm+√(T*CDU)
 let CW := √(∫ q in (0:ℝ)..1,L1 W₀ q^2)+2*√T*MV
 let CW_lap := CW+1
 let MW := max (CW / 4) 1
 let C0 := max (max cU0 m₀) 1
 let CU := 8192*C0*MW^4
 let CV := max cV0 CU
 let CW_inf := max mW₀ (max mV₀ m₀)+(1 / 2)*CW+1
 have hC0_1 : 1 ≤ C0 := lMr _ _
 have hMW_1 : 1 ≤ MW := lMr _ _
 have hCU_pos : 0 < CU := by dsimp only [CU];positivity
 have hCV_pos : 0 < CV := lLl hCU_pos (lMr _ _)
 have hCW_nn : 0 ≤ CW := by dsimp only [CW,MV,g0_norm];positivity
 have hCW_lap_pos : 0 < CW_lap := by dsimp only [CW_lap];linarith
 have hMW_pos : 0 < MW := by linarith
 have hCW_inf_pos : 0 < CW_inf := by
  have : m₀ ≤ max mW₀ (max mV₀ m₀) := (lMr mV₀ m₀).trans (lMr _ _)
  dsimp only [CW_inf];linarith
 have hCDU_pos : 0 < CDU+1 := by linarith
 refine ⟨CU,CV,CW_inf,CW_lap,MW,CDU+1,hCU_pos,hCV_pos,hCW_inf_pos,hCW_lap_pos,hMW_pos,hCDU_pos,?_⟩
 intro S hST U V W hSol
 have hLap_int := hSol.tao_winkler_lap1_L2 hST
 have hU_L2 := hSol.U_L2_and_H1_bounds hST hCL_nn hLap_int
 have hW_bds := hSol.lap1_W_and_gradW_bounds hST hCDU_nn hU_L2.2
 have hU_linf : ∀ t ∈ Ico 0 S,∀ q ∈ Q1,U q t ≤ CU :=
  hSol.alikakos_moser_U_Linf hMW_1
   (fun t ht q hq=>(hW_bds.2 t ht q hq).trans (lMl _ _))
   hC0_1 ((lMr cU0 m₀).trans (lMl _ _))
   (fun q hq=>((le_abs_self _).trans (by simpa [rNa] using hcU0 q hq)).trans
    ((lMl cU0 m₀).trans (lMl _ _)))
 have hV_linf : ∀ t ∈ Ico 0 S,∀ q ∈ Q1,V q t ≤ CV := by
  intro t ht q hq
  rw [hSol.V_duhamel q hq t ht]
  have hV0_le : V₀ q ≤ CV :=
   ((le_abs_self _).trans (by simpa [rNa] using hcV0 q hq)).trans (lMl _ _)
  have hCU_le : CU ≤ CV := lMr _ _
  have hcc : Icc 0 t ⊆ Ico 0 S := fun s hs=>⟨hs.1,lLt hs.2 ht.2⟩
  have cU : CO (U q) (Icc 0 t) :=
   hSol.hU.1.comp (cCn.prodMk cId).continuousOn (fun _ hs=>⟨hq,hcc hs⟩)
  have hint_le : (∫ s in (0:ℝ)..t,exp (-(t - s))*U q s) ≤
    ∫ s in (0:ℝ)..t,exp (-(t - s))*CV := by
   refine iMo ht.1
    (((coExp.comp (cCn.sub cId).neg).continuousOn.mul cU).intervalIntegrable_of_Icc ht.1)
    (((coExp.comp (cCn.sub cId).neg).continuousOn.mul coC).intervalIntegrable_of_Icc ht.1) ?_
   intro s hs
   exact mNl ((hU_linf s (hcc hs) q hq).trans hCU_le) (eP _).le
  have hint_val : (∫ s in (0:ℝ)..t,exp (-(t - s))*CV)=(1 - exp (-t))*CV := by
   rw [iMc]
   have hderiv : ∀ s : ℝ,HasDerivAt (fun r=>exp (-(t - r))) (exp (-(t - s))) s := by
    intro s
    have h1 : HasDerivAt (fun r : ℝ=>-(t - r)) 1 s :=
     ((hdI s).const_sub t).neg.congr_deriv (by ring)
    exact h1.exp.congr_deriv (by ring)
   have hftc := ftcU (fun s _=>hderiv s)
    ((coExp.comp (cCn.sub cId).neg).continuousOn.intervalIntegrable_of_Icc ht.1)
   rw [hftc,sS,neg_zero,Real.exp_zero,sZ]
  have hexp_nn : 0 ≤ exp (-t) := (eP _).le
  nlinarith [hint_le,hint_val,hV0_le,hexp_nn]
 have hW_linf : ∀ t ∈ Ioo 0 S,∀ q ∈ Q1,W q t ≤ CW_inf := by
  intro t ht q hq
  have habs := asaL (hSol.hW.2.1 t ht) q hq
  have havg := hSol.mass_W_le t (iicS ht)
  have hlap := hW_bds.1 t ht
  have hle : W q t - ∫ x in (0:ℝ)..1,W x t ≤ (1 / 2)*√(∫ x in (0:ℝ)..1,L1 (W · t) x^2) :=
   (le_abs_self _).trans habs
  dsimp only [CW_inf,mW₀,mV₀,m₀]
  linarith
 exact ⟨fun t ht q hq=>⟨hU_linf t ht q hq,hV_linf t ht q hq⟩,
  fun t ht q hq=>⟨hW_linf t ht q hq,(hW_bds.2 t ht q hq).trans (lMl _ _)⟩,
  fun t ht=>(hW_bds.1 t ht).trans (by dsimp only [CW_lap];linarith),
  fun a b ha hab hbS=>(hU_L2.2 a b ha hab hbS).trans (by dsimp only [CDU,CE2,E20];linarith)⟩
end Sol1D
end
end SogaAPriori
namespace SogaAgmon
open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal InnerProductSpace
open ResolventHeat DiskOperator SogaRadial SogaBridge SogaDuhamel
noncomputable section
private lemma μq_restrict_Ioc {a b : ℝ} (hsub : Ioc a b ⊆ Ioc (0:ℝ) 1) :
  μq.restrict (Ioc a b)=volume.restrict (Ioc a b) := by
 change (volume.restrict (Ioc (0:ℝ) 1)).restrict (Ioc a b)=volume.restrict (Ioc a b)
 rw [mRr mIc,Set.inter_eq_left.mpr hsub]
def potS (g : H) (p : ℝ) : ℂ :=
 ∫ s in Ici p,(((4*s)⁻¹ : ℝ) : ℂ)*∫ x in Ioc (0:ℝ) s,(P g : ℝ → ℂ) x ∂μq ∂μq
private lemma norm_potS_integrand_le (g : H) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) :
  ‖(((4*s)⁻¹ : ℝ) : ℂ)*∫ x in Ioc (0:ℝ) s,(P g : ℝ → ℂ) x ∂μq‖ ≤
   (1 / 4)*‖g‖*s^(-(1 / 2 : ℝ)) := by
 have hs0 : 0 < s := hs.1
 rw [norm_mul,Complex.norm_real,rNa,aOp (inv_pos.mpr (by positivity))]
 have h1 : ‖∫ x in Ioc (0:ℝ) s,(P g : ℝ → ℂ) x ∂μq‖ ≤ ∫ x in Ioc (0:ℝ) s,‖(P g : ℝ → ℂ) x‖ ∂μq :=
  norm_integral_le_integral_norm _
 have h2 : ∫ x in Ioc (0:ℝ) s,‖(P g : ℝ → ℂ) x‖ ∂μq ≤ √s*‖P g‖ := setIntegral_norm_le (P g) hs0.le
 have h3 : ‖P g‖ ≤ ‖g‖ := by
  have hsq : ‖P g‖^2 ≤ ‖g‖^2 := by
   have horth : ‖g‖^2=‖P g‖^2+‖Pc g‖^2 := by
    have hadd : g=P g+Pc g := by rw [P_apply,Pc_apply];abel
    have hinner : ⟪P g,Pc g⟫_ℂ=0 := by
     rw [Pc_apply,inner_smul_right,← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint,isaP.star_eq,P_one,inner_zero_right,mZ]
    have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P g) (Pc g) hinner
    simp only [← sq] at this
    rwa [← hadd] at this
   nlinarith [sqN ‖Pc g‖]
  nlinarith [nNn (P g),nNn g]
 have h4 : (4*s)⁻¹*(√s*‖g‖)=(1 / 4)*‖g‖*s^(-(1 / 2 : ℝ)) := by
  have hsq : √s=s^(1 / 2 : ℝ) := sEr s
  rw [hsq,rPn hs0.le,inv_eq_one_div,inv_eq_one_div]
  have hmul : s^(1 / 2 : ℝ)*s^(1 / 2 : ℝ)=s := by
   rw [← Real.rpow_add hs0];norm_num
  have hsq2 : (s^(1 / 2 : ℝ))^2=s := by rw [sq,hmul]
  have hne : s^(1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
  field_simp [hs0.ne',hne]
  rw [hsq2]
 calc (4*s)⁻¹*‖∫ x in Ioc (0:ℝ) s,(P g : ℝ → ℂ) x ∂μq‖
       ≤ (4*s)⁻¹*(√s*‖P g‖) := mNl (h1.trans h2) (by positivity)
      _ ≤ (4*s)⁻¹*(√s*‖g‖) :=
        mNl (mNl h3 (sNn s)) (by positivity)
      _ = (1 / 4)*‖g‖*s^(-(1 / 2 : ℝ)) := h4
private lemma integrable_potS_integrand (g : H) :
  Integrable (fun s=>(((4*s)⁻¹ : ℝ) : ℂ)*∫ x in Ioc (0:ℝ) s,(P g : ℝ → ℂ) x ∂μq) μq := by
 have hdom : IntegrableOn (fun s : ℝ=>(1 / 4)*‖g‖*s^(-(1 / 2 : ℝ))) (Ioc 0 1) volume :=
  (iiIoc z1).mp
   ((iiRp' (by norm_num)).const_mul _)
 have hmeas : AEStronglyMeasurable
   (fun s=>(((4*s)⁻¹ : ℝ) : ℂ)*∫ x in Ioc (0:ℝ) s,(P g : ℝ → ℂ) x ∂μq) μq := by
  have h1 : AEStronglyMeasurable (fun s=>((wt s : ℝ) : ℂ)*(A (P g) : ℝ → ℂ) s) μq :=
   (Complex.continuous_ofReal.measurable.comp measurable_wt).aestronglyMeasurable.mul
    (Lp.stronglyMeasurable (A (P g))).aestronglyMeasurable
  refine h1.congr ?_
  filter_upwards [A_ae (P g),aRm mIc] with s hs hs01
  rw [hs,← mAs,← Complex.ofReal_mul,wt_mul_wt hs01.1.le]
 refine Integrable.mono' hdom hmeas ?_
 filter_upwards [aRm mIc] with s hs
 exact norm_potS_integrand_le g hs
theorem npSs (g : H) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Q1) (hp₂ : p₂ ∈ Q1) :
  ‖potS g p₁ - potS g p₂‖ ≤ (1 / 2)*‖g‖*√|p₁ - p₂| := by
 suffices hle : ∀ a b,a ∈ Q1 → b ∈ Q1 → a ≤ b → ‖potS g a - potS g b‖ ≤ (1 / 2)*‖g‖*√(b - a) by
  rcases le_total p₁ p₂ with h | h
  · rw [abs_sub_comm,aOn (sbN.mpr h)]
    exact hle p₁ p₂ hp₁ hp₂ h
  · rw [norm_sub_rev,aOn (sbN.mpr h)]
    exact hle p₂ p₁ hp₂ hp₁ h
 intro a b ha hb hab
 let φ (s : ℝ) : ℂ := (((4*s)⁻¹ : ℝ) : ℂ)*∫ x in Ioc (0:ℝ) s,(P g : ℝ → ℂ) x ∂μq
 have hint : Integrable φ μq := integrable_potS_integrand g
 have hdiff : potS g a - potS g b=∫ s in Ico a b,φ s ∂μq := by
  have hdisj : Disjoint (Ico a b) (Ici b) := Set.disjoint_left.mpr fun x h1 h2=>not_lt_of_ge h2 h1.2
  have hunion : Ico a b ∪ Ici b=Ici a := Set.Ico_union_Ici_eq_Ici hab
  have hsp := setIntegral_union hdisj measurableSet_Ici hint.integrableOn hint.integrableOn
  rw [hunion] at hsp
  change (∫ s in Ici a,φ s ∂μq) - ∫ s in Ici b,φ s ∂μq=∫ s in Ico a b,φ s ∂μq
  rw [hsp];abel
 rw [hdiff]
 have hvol : ∫ s in Ico a b,φ s ∂μq=∫ s in Ioc a b,φ s ∂volume := by
  have hμ : μq.restrict (Ico a b)=volume.restrict (Ioc a b) := by
   rw [show μq=volume.restrict (Ioc (0:ℝ) 1) from rfl,mRr measurableSet_Ico]
   have hsub1 : Ioo a b ⊆ Ico a b ∩ Ioc (0:ℝ) 1 := fun x hx =>
    ⟨⟨hx.1.le,hx.2⟩,⟨lLt ha.1 hx.1,hx.2.le.trans hb.2⟩⟩
   have hsub2 : Ico a b ∩ Ioc (0:ℝ) 1 ⊆ Icc a b := fun x hx=>⟨hx.1.1,hx.1.2.le⟩
   have hae : (Ico a b ∩ Ioc (0:ℝ) 1 : Set ℝ) =ᵐ[volume] Ioc a b := by
    have h1 : (Ioo a b : Set ℝ) =ᵐ[volume] Icc a b := iAc
    have h2 : (Ioo a b : Set ℝ) =ᵐ[volume] Ioc a b := iAo
    have hle1 : (Ioo a b : Set ℝ) ≤ᵐ[volume] (Ico a b ∩ Ioc (0:ℝ) 1 : Set ℝ) := LE.le.eventuallyLE hsub1
    have hle2 : (Ico a b ∩ Ioc (0:ℝ) 1 : Set ℝ) ≤ᵐ[volume] (Icc a b : Set ℝ) := LE.le.eventuallyLE hsub2
    exact ((hle2.trans h1.symm.le).antisymm hle1).trans h2
   exact mRc hae
  rw [hμ]
 rw [hvol]
 have h1 : ‖∫ s in Ioc a b,φ s ∂volume‖ ≤ ∫ s in Ioc a b,‖φ s‖ ∂volume :=
  norm_integral_le_integral_norm _
 have hdom_int : IntervalIntegrable (fun s : ℝ=>(1 / 4)*‖g‖*s^(-(1 / 2 : ℝ))) volume a b :=
  ((iiRp' (a := (0:ℝ)) (b := 1) (by norm_num)).mono_set
   (uSu (by simpa [uOl z1] using ha)
    (by simpa [uOl z1] using hb))).const_mul _
 have hφ_int : IntegrableOn (fun s=>‖φ s‖) (Ioc a b) volume := by
  have hsub : Ioc a b ⊆ Ioc 0 1 := fun x hx=>⟨lLt ha.1 hx.1,hx.2.trans hb.2⟩
  have := hint.norm.integrableOn (s := Ioc a b)
  rwa [IntegrableOn,μq_restrict_Ioc hsub] at this
 have h2 : (∫ s in Ioc a b,‖φ s‖ ∂volume) ≤ ∫ s in Ioc a b,(1 / 4)*‖g‖*s^(-(1 / 2 : ℝ)) ∂volume := by
  refine setIntegral_mono_ae_restrict hφ_int
   ((iiIoc hab).mp hdom_int) ?_
  filter_upwards [aRm mIc] with s hs
  exact norm_potS_integrand_le g ⟨lLt ha.1 hs.1,hs.2.trans hb.2⟩
 have hdom_val : (∫ s in Ioc a b,(1 / 4)*‖g‖*s^(-(1 / 2 : ℝ)) ∂volume) =
   (1 / 2)*‖g‖*(√b - √a) := by
  rw [← iOl hab,iCm,
   iRp (Or.inl (by norm_num))]
  have h1' : (-(1 / 2 : ℝ)+1)=1 / 2 := by norm_num
  rw [h1',← sEr,← sEr]
  ring
 have hsqrt_le : √b - √a ≤ √(b - a) := by
  have hsq : (√b - √a)^2 ≤ b - a := by
   have hba : 0 ≤ √b - √a := sbN.mpr (sLs hab)
   have ha' : √a^2=a := sqS ha.1
   have hb' : √b^2=b := sqS hb.1
   have hle : √a ≤ √b := sLs hab
   nlinarith [mL0 (sNn a) hba]
  have hnn : 0 ≤ √b - √a := sbN.mpr (sLs hab)
  calc √b - √a=√((√b - √a)^2) := (sSq hnn).symm
       _ ≤ √(b - a) := sLs hsq
 calc ‖∫ s in Ioc a b,φ s ∂volume‖
       ≤ (1 / 2)*‖g‖*(√b - √a) := h1.trans (h2.trans hdom_val.le)
      _ ≤ (1 / 2)*‖g‖*√(b - a) := mNl hsqrt_le (by positivity)
def repS (g : H) (p : ℝ) : ℂ := potS g p - ∫ x,potS g x ∂μq
theorem SaeR (g : H) : (S g : ℝ → ℂ) =ᵐ[μq] repS g := by
 have hS : S g=P (ContinuousLinearMap.adjoint A (A (P g))) := S_apply g
 have hP : P (ContinuousLinearMap.adjoint A (A (P g))) =
   ContinuousLinearMap.adjoint A (A (P g)) - ⟪one,ContinuousLinearMap.adjoint A (A (P g))⟫_ℂ • one :=
  P_apply _
 have hae1 := adjoint_A_A_ae (P g)
 have hinner : ⟪one,ContinuousLinearMap.adjoint A (A (P g))⟫_ℂ=∫ x,potS g x ∂μq := by
  rw [inner_one]
  exact iCa2 hae1
 rw [hS,hP,hinner]
 filter_upwards [Lp.coeFn_sub (ContinuousLinearMap.adjoint A (A (P g))) ((∫ x,potS g x ∂μq) • one),
  Lp.coeFn_smul (∫ x,potS g x ∂μq) one,hae1,one_ae] with p hp1 hp2 hp3 hp4
 dsimp only [repS]
 rw [hp1,Pi.sub_apply,hp2,Pi.smul_apply,hp3,hp4,sEm,mO]
 rfl
theorem nrSs (g : H) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Q1) (hp₂ : p₂ ∈ Q1) :
  ‖repS g p₁ - repS g p₂‖ ≤ (1 / 2)*‖g‖*√|p₁ - p₂| := by
 have heq : repS g p₁ - repS g p₂=potS g p₁ - potS g p₂ := by dsimp only [repS];ring
 rw [heq]
 exact npSs g hp₁ hp₂
theorem nrSh (f : H) {τ : ℝ} (hτ : 0 < τ) :
  ∀ p ∈ Q1,‖repS (gen S τ f) p‖ ≤ (1+3 / (2*√τ))*‖f‖ := by
 intro p hp
 set g := gen S τ f
 have hS_eq : S g=heat S τ f := by
  show (S*gen S τ) f=heat S τ f
  rw [← hEmg S isaS hτ]
 have hL2 : ‖S g‖ ≤ ‖f‖ := by
  rw [hS_eq]
  exact ((heat S τ).le_opNorm f).trans
   (by simpa using mNr (nhLe S hτ.le) (nNn f))
 have hg_le : ‖g‖ ≤ (1 / τ)*‖f‖ := by
  have hnorm : ‖gen S τ‖ ≤ 1 / τ := by
   have haux : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
     (T : E →L[ℂ] E),‖gen T τ‖ ≤ 1 / τ := by
    intro E _ _ _ T
    rw [gen]
    refine norm_cfc_le (by positivity) fun μ _=>?_
    rw [rNa]
    by_cases hμ : μ ≤ 0
    · simp [genSym,cNps hμ];positivity
    · have hμp : 0 < μ := lNg hμ
      simp only [genSym,cPos hμp,aOp (div_pos (eP _) hμp)]
      have h1 := Real.add_one_le_exp (τ / μ)
      have h2 : exp (-τ / μ)=(exp (τ / μ))⁻¹ := by
       rw [← eNg,neg_div]
      have hpos : 0 < exp (τ / μ) := eP _
      calc exp (-τ / μ) / μ
           =(μ*exp (τ / μ))⁻¹ := by rw [h2];field_simp [hμp.ne',hpos.ne']
           _ ≤ (μ*(τ / μ))⁻¹ := inv_anti₀ (by positivity) (mNl (by linarith [h1]) hμp.le)
           _ = 1 / τ := by field_simp [hμp.ne',hτ.ne']
   exact haux S
  exact ((gen S τ).le_opNorm f).trans (mNr hnorm (nNn f))
 let δ : ℝ := min 1 τ
 have hδ_pos : 0 < δ := lt_min zero_lt_one hτ
 have hδ_le1 : δ ≤ 1 := mnL _ _
 have hδ_leτ : δ ≤ τ := mnR _ _
 let a : ℝ := min p (1 - δ)
 let b : ℝ := a+δ
 have haQ : a ∈ Q1 := ⟨le_min hp.1 (by linarith),(mnL _ _).trans hp.2⟩
 have hbQ : b ∈ Q1 := ⟨by dsimp only [b];linarith [haQ.1],by dsimp only [b,a];linarith [mnR p (1 - δ)]⟩
 have hp_ab : p ∈ Icc a b := by
  dsimp only [a,b]
  refine ⟨mnL _ _,?_⟩
  rcases le_total p (1 - δ) with h | h
  · rw [min_eq_left h];linarith
  · rw [min_eq_right h];linarith [hp.2]
 have hsub_ab : Ioc a b ⊆ Ioc 0 1 := fun x hx=>⟨lLt haQ.1 hx.1,hx.2.trans hbQ.2⟩
 have havg_le : ‖(1 / δ) • ∫ x in Ioc a b,repS g x ∂volume‖ ≤ (1 / √δ)*‖f‖ := by
  have hae : (S g : ℝ → ℂ) =ᵐ[volume.restrict (Ioc a b)] repS g := by
   have h1 := SaeR g
   have h2 := ae_restrict_of_ae (s := Ioc a b) h1
   rwa [μq_restrict_Ioc hsub_ab] at h2
  rw [norm_smul,rNa,aOp (by positivity),← iCa2 hae]
  have hcs : ‖∫ x in Ioc a b,(S g : ℝ → ℂ) x ∂volume‖ ≤ √δ*‖S g‖ := by
   have hTfin : μq (Ioc a b) ≠ ∞ := measure_ne_top _ _
   let χ : H := indicatorConstLp 2 (s := Ioc a b) mIc hTfin (1 : ℂ)
   have hχ_norm : ‖χ‖=√δ := by
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
    simp only [NormOneClass.norm_one,oM,ENNReal.toReal_ofNat,Measure.real_def]
    have hmeas : μq (Ioc a b)=ENNReal.ofReal δ := by
     rw [show μq=volume.restrict (Ioc (0:ℝ) 1) from rfl,Measure.restrict_apply mIc,
      Set.inter_eq_left.mpr hsub_ab,rVol]
     congr 1;dsimp only [b];ring
    rw [hmeas,ENNReal.toReal_ofReal hδ_pos.le,sEr]
   have hinner : ⟪χ,S g⟫_ℂ=∫ x in Ioc a b,(S g : ℝ → ℂ) x ∂volume := by
    rw [L2iO,μq_restrict_Ioc hsub_ab]
   rw [← hinner]
   calc ‖⟪χ,S g⟫_ℂ‖ ≤ ‖χ‖*‖S g‖ := norm_inner_le_norm χ (S g)
        _ = √δ*‖S g‖ := by rw [hχ_norm]
  have hmul : (1 / δ)*(√δ*‖S g‖) ≤ (1 / √δ)*‖f‖ := by
   have hsq : √δ^2=δ := sqS hδ_pos.le
   have hne : √δ ≠ 0 := (sP.mpr hδ_pos).ne'
   have heq : (1 / δ)*(√δ*‖S g‖)=(1 / √δ)*‖S g‖ := by
    field_simp [hδ_pos.ne',hne];rw [hsq]
   rw [heq]
   exact mNl hL2 (by positivity)
  exact (mNl hcs (by positivity)).trans hmul
 have hosc : ‖repS g p - (1 / δ) • ∫ x in Ioc a b,repS g x ∂volume‖ ≤ (1 / 2)*‖g‖*√δ := by
  have hvol_real : volume.real (Ioc a b)=δ := by
   rw [Measure.real_def,rVol,ENNReal.toReal_ofReal (by dsimp [b];linarith)]
   dsimp only [b];ring
  have hconst : repS g p=(1 / δ) • ∫ _ in Ioc a b,repS g p ∂volume := by
   rw [setIntegral_const,hvol_real,smul_smul,one_div_mul_cancel hδ_pos.ne',one_smul]
  have hcont_rep : CO (repS g) (Icc a b) := by
   intro x hx
   rw [Metric.continuousWithinAt_iff]
   intro ε hε
   refine ⟨(2*ε / (‖g‖+1))^2,by positivity,fun y hy hdist=>?_⟩
   have hxQ : x ∈ Q1 := ⟨haQ.1.trans hx.1,hx.2.trans hbQ.2⟩
   have hyQ : y ∈ Q1 := ⟨haQ.1.trans hy.1,hy.2.trans hbQ.2⟩
   rw [dEn]
   have h1 := nrSs g hyQ hxQ
   rw [rDe] at hdist
   have hsq : √|y - x| < 2*ε / (‖g‖+1) := by
    have := Real.sqrt_lt_sqrt (aNn _) hdist
    rwa [sSq (by positivity)] at this
   have h2 : (1 / 2)*‖g‖*√|y - x| < (1 / 2)*(‖g‖+1)*(2*ε / (‖g‖+1)) := by
    have hlt1 : (1 / 2)*‖g‖*√|y - x| ≤ (1 / 2)*(‖g‖+1)*√|y - x| :=
     mNr (by linarith [nNn g]) (sNn _)
    have hlt2 : (1 / 2)*(‖g‖+1)*√|y - x| < (1 / 2)*(‖g‖+1)*(2*ε / (‖g‖+1)) :=
     mLpL hsq (by positivity)
    linarith
   have h3 : (1 / 2)*(‖g‖+1)*(2*ε / (‖g‖+1))=ε := by field_simp
   linarith
  have hint_rep : IntegrableOn (repS g) (Ioc a b) volume :=
   (iiIoc (by dsimp [b];linarith)).mp
    (hcont_rep.intervalIntegrable_of_Icc (by dsimp [b];linarith))
  have hconst_int : IntegrableOn (fun _ : ℝ=>repS g p) (Ioc a b) volume :=
   integrableOn_const (hs := by rw [rVol];exact eOrNt)
  have hdiff : repS g p - (1 / δ) • ∫ x in Ioc a b,repS g x ∂volume =
    (1 / δ) • ∫ x in Ioc a b,(repS g p - repS g x) ∂volume := by
   conv_lhs=>rw [hconst]
   rw [← smul_sub,← integral_sub hconst_int hint_rep]
  rw [hdiff,norm_smul,rNa,aOp (by positivity)]
  have hnorm_le : ‖∫ x in Ioc a b,(repS g p - repS g x) ∂volume‖ ≤
    ∫ x in Ioc a b,((1 / 2)*‖g‖*√δ) ∂volume := by
   refine (norm_integral_le_integral_norm _).trans ?_
   have hdom_c : IntegrableOn (fun _ : ℝ=>(1 / 2)*‖g‖*√δ) (Ioc a b) volume :=
    integrableOn_const (hs := by rw [rVol];exact eOrNt)
   refine setIntegral_mono_ae_restrict (hconst_int.sub hint_rep).norm hdom_c ?_
   filter_upwards [aRm mIc] with x hx
   have hxQ : x ∈ Q1 := ⟨haQ.1.trans hx.1.le,hx.2.trans hbQ.2⟩
   have habs : |p - x| ≤ δ := by
    rw [abs_le]
    dsimp only [b] at hx hp_ab
    constructor <;> linarith [hp_ab.1,hp_ab.2,hx.1,hx.2]
   exact (nrSs g hp hxQ).trans (mNl (sLs habs) (by positivity))
  rw [setIntegral_const,sEm,hvol_real] at hnorm_le
  have hmul := mNl hnorm_le (show 0 ≤ 1 / δ by positivity)
  calc (1 / δ)*‖∫ x in Ioc a b,(repS g p - repS g x) ∂volume‖
        ≤ (1 / δ)*(δ*((1 / 2)*‖g‖*√δ)) := hmul
       _ = (1 / 2)*‖g‖*√δ := by field_simp [hδ_pos.ne']
 have hcomb : 1 / √δ+√δ / (2*τ) ≤ 1+3 / (2*√τ) := by
  have hsqτ : √τ^2=τ := sqS hτ.le
  have hneτ : √τ ≠ 0 := (sP.mpr hτ).ne'
  rcases le_total 1 τ with h1τ | hτ1
  · have hδ1 : δ=1 := min_eq_left h1τ
    rw [hδ1,Real.sqrt_one,div_one]
    have h1 : 1 / (2*τ) ≤ 1 / (2*√τ) := by
     refine dNl zL1 (by positivity) ?_
     have hge : 1 ≤ √τ := by rw [← Real.sqrt_one];exact sLs h1τ
     nlinarith [hsqτ]
    have h2 : 1 / (2*√τ) ≤ 3 / (2*√τ) := dNr (by norm_num) (by positivity)
    linarith
  · have hδτ : δ=τ := min_eq_right hτ1
    rw [hδτ]
    have heq : 1 / √τ+√τ / (2*τ)=3 / (2*√τ) := by
     field_simp [hτ.ne',hneτ];nlinarith [hsqτ]
    linarith
 have h2 : (1 / 2)*‖g‖*√δ ≤ (√δ / (2*τ))*‖f‖ := by
  have h1 := mNr (mNl hg_le (by norm_num : (0:ℝ) ≤ 1 / 2)) (sNn δ)
  calc (1 / 2)*‖g‖*√δ ≤ (1 / 2)*((1 / τ)*‖f‖)*√δ := h1
       _ = (√δ / (2*τ))*‖f‖ := by ring
 calc ‖repS g p‖=‖(repS g p - (1 / δ) • ∫ x in Ioc a b,repS g x ∂volume) +
         (1 / δ) • ∫ x in Ioc a b,repS g x ∂volume‖ := by abel_nf
      _ ≤ ‖repS g p - (1 / δ) • ∫ x in Ioc a b,repS g x ∂volume‖ +
         ‖(1 / δ) • ∫ x in Ioc a b,repS g x ∂volume‖ := nAl _ _
      _ ≤ (1 / 2)*‖g‖*√δ+(1 / √δ)*‖f‖ := aLa hosc havg_le
      _ ≤ (√δ / (2*τ))*‖f‖+(1 / √δ)*‖f‖ := aLa h2 le_rfl
      _ = (1 / √δ+√δ / (2*τ))*‖f‖ := by ring
      _ ≤ (1+3 / (2*√τ))*‖f‖ := mNr hcomb (nNn f)
def avgCLM {c d : ℝ} (_hc : 0 ≤ c) (hcd : c < d) (_hd : d ≤ 1) : H →L[ℝ] ℝ :=
 let χ : H := indicatorConstLp 2 (s := Ioc c d) mIc (measure_ne_top μq _) (1 : ℂ)
 LinearMap.mkContinuous
  { toFun := fun v=>(d - c)⁻¹*(⟪χ,v⟫_ℂ).re
    map_add' := fun x y=>by simp [inner_add_right,mul_add]
    map_smul' := fun r x=>by
     change (d - c)⁻¹*(⟪χ,(r : ℝ) • x⟫_ℂ).re=r*((d - c)⁻¹*(⟪χ,x⟫_ℂ).re)
     have h : (r : ℝ) • x=(r : ℂ) • x := (algebraMap_smul ℂ r x).symm
     rw [h,inner_smul_right];simp;ring }
  ((d - c)⁻¹*‖χ‖) (fun v=>by
   change |(d - c)⁻¹*(⟪χ,v⟫_ℂ).re| ≤ (d - c)⁻¹*‖χ‖*‖v‖
   rw [aM,aOp (inv_pos.mpr (sbP.mpr hcd)),mAs]
   exact mNl ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm χ v)) (by positivity))
theorem aCoR {c d : ℝ} (hc : 0 ≤ c) (hcd : c < d) (hd : d ≤ 1)
  {f : ℝ → ℝ} (hf : CO f Q1) :
  avgCLM hc hcd hd (oR f hf)=(d - c)⁻¹*∫ x in c..d,f x := by
 have hsub : Ioc c d ⊆ Ioc 0 1 := fun x hx=>⟨lLt hc hx.1,hx.2.trans hd⟩
 change (d - c)⁻¹*(⟪indicatorConstLp 2 (s := Ioc c d) mIc (measure_ne_top μq _) (1 : ℂ),oR f hf⟫_ℂ).re=_
 congr 1
 rw [L2iO,μq_restrict_Ioc hsub]
 have hae : (oR f hf : ℝ → ℂ) =ᵐ[volume.restrict (Ioc c d)] fun x=>(f x : ℂ) := by
  have h1 := oRae hf
  have h2 := ae_restrict_of_ae (s := Ioc c d) h1
  rwa [μq_restrict_Ioc hsub] at h2
 have hre : ∫ x in Ioc c d,(f x : ℂ) ∂volume=((∫ x in Ioc c d,f x ∂volume : ℝ) : ℂ) := integral_ofReal
 rw [iCa2 hae,hre,Complex.ofReal_re,iOl hcd.le]
theorem aaEl {c d : ℝ} (hc : 0 ≤ c) (hcd : c < d) (hd : d ≤ 1)
  (f : H) {τ : ℝ} (hτ : 0 < τ) :
  |avgCLM hc hcd hd (E τ f)| ≤ (2+3 / (2*√τ))*‖f‖ := by
 have hsub : Ioc c d ⊆ Ioc 0 1 := fun x hx=>⟨lLt hc hx.1,hx.2.trans hd⟩
 have hvol_cd : volume.real (Ioc c d)=d - c := by
  rw [Measure.real_def,rVol,ENNReal.toReal_ofReal (sbN.mpr hcd.le)]
 have hPc : |avgCLM hc hcd hd (Pc f)| ≤ ‖f‖ := by
  change |(d - c)⁻¹*(⟪indicatorConstLp 2 (s := Ioc c d) mIc (measure_ne_top μq _) (1 : ℂ),Pc f⟫_ℂ).re| ≤ ‖f‖
  rw [Pc_apply,inner_smul_right,L2iO,μq_restrict_Ioc hsub]
  have hae : (one : ℝ → ℂ) =ᵐ[volume.restrict (Ioc c d)] fun _=>(1 : ℂ) := by
   have h1 := ae_restrict_of_ae (s := Ioc c d) one_ae
   rwa [μq_restrict_Ioc hsub] at h1
  rw [iCa2 hae,setIntegral_const,hvol_cd,Complex.real_smul,mO]
  have hsimp : (d - c)⁻¹*(⟪one,f⟫_ℂ*((d - c : ℝ) : ℂ)).re=(⟪one,f⟫_ℂ).re := by
   rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mZ,sZ]
   field_simp [(sbP.mpr hcd).ne']
  rw [hsimp]
  calc |(⟪one,f⟫_ℂ).re| ≤ ‖⟪one,f⟫_ℂ‖ := Complex.abs_re_le_norm _
       _ ≤ ‖one‖*‖f‖ := norm_inner_le_norm one f
       _ = ‖f‖ := by rw [DiskOperator.norm_one,oM]
 have hHeat : |avgCLM hc hcd hd (heat S τ f)| ≤ (1+3 / (2*√τ))*‖f‖ := by
  change |(d - c)⁻¹*(⟪indicatorConstLp 2 (s := Ioc c d) mIc (measure_ne_top μq _) (1 : ℂ),heat S τ f⟫_ℂ).re| ≤ _
  rw [L2iO,μq_restrict_Ioc hsub]
  have hS_eq : heat S τ f=S (gen S τ f) := by
   show heat S τ f=(S*gen S τ) f
   rw [← hEmg S isaS hτ]
  have hae : (heat S τ f : ℝ → ℂ) =ᵐ[volume.restrict (Ioc c d)] repS (gen S τ f) := by
   rw [hS_eq]
   have h1 := ae_restrict_of_ae (s := Ioc c d) (SaeR (gen S τ f))
   rwa [μq_restrict_Ioc hsub] at h1
  rw [iCa2 hae,aM,aOp (inv_pos.mpr (sbP.mpr hcd))]
  have hbd_int : ‖∫ x in Ioc c d,repS (gen S τ f) x ∂volume‖ ≤
    (d - c)*((1+3 / (2*√τ))*‖f‖) := by
   have h1 : ‖∫ x in Ioc c d,repS (gen S τ f) x ∂volume‖ ≤
     ∫ x in Ioc c d,‖repS (gen S τ f) x‖ ∂volume := norm_integral_le_integral_norm _
   have hint_rep : IntegrableOn (repS (gen S τ f)) (Ioc c d) volume := by
    have h1' := (integrable_coe (heat S τ f)).integrableOn (s := Ioc c d)
    rw [IntegrableOn,μq_restrict_Ioc hsub] at h1'
    exact h1'.congr hae
   have hdom_c : IntegrableOn (fun _ : ℝ=>(1+3 / (2*√τ))*‖f‖) (Ioc c d) volume :=
    integrableOn_const (hs := by rw [rVol];exact eOrNt)
   have h2 : (∫ x in Ioc c d,‖repS (gen S τ f) x‖ ∂volume) ≤
     ∫ _ in Ioc c d,((1+3 / (2*√τ))*‖f‖) ∂volume := by
    refine setIntegral_mono_ae_restrict hint_rep.norm hdom_c ?_
    filter_upwards [aRm mIc] with x hx
    exact nrSh f hτ x ⟨hc.trans hx.1.le,hx.2.trans hd⟩
   rw [setIntegral_const,sEm,hvol_cd] at h2
   exact h1.trans h2
  calc (d - c)⁻¹*|(∫ x in Ioc c d,repS (gen S τ f) x ∂volume).re|
        ≤ (d - c)⁻¹*‖∫ x in Ioc c d,repS (gen S τ f) x ∂volume‖ :=
         mNl (Complex.abs_re_le_norm _) (by positivity)
       _ ≤ (d - c)⁻¹*((d - c)*((1+3 / (2*√τ))*‖f‖)) :=
         mNl hbd_int (by positivity)
       _ = (1+3 / (2*√τ))*‖f‖ := by field_simp [(sbP.mpr hcd).ne']
 have hE : E τ f=Pc f+heat S τ f := rfl
 rw [hE,map_add]
 calc |avgCLM hc hcd hd (Pc f)+avgCLM hc hcd hd (heat S τ f)|
       ≤ |avgCLM hc hcd hd (Pc f)|+|avgCLM hc hcd hd (heat S τ f)| := aAl _ _
      _ ≤ ‖f‖+(1+3 / (2*√τ))*‖f‖ := aLa hPc hHeat
      _ = (2+3 / (2*√τ))*‖f‖ := by ring
theorem dLinf {a b t : ℝ} (hab : a < b) (ht : t ∈ Ioo a b)
  {z R : ℝ → ℝ → ℝ} (hz : C21_1D (Ioo a b) (Ico a b) z)
  (hz_bc : ∀ s ∈ Ioo a b,d1 (z · s) 1=0)
  (hR : CO (uncurry R) (Q1 ×ˢ Ico a b))
  (hzeq : ∀ q ∈ Ico (0:ℝ) 1,∀ s ∈ Ioo a b,deriv (z q) s=L1 (z · s) q+R q s)
  {MR : ℝ} (_hMR : 0 ≤ MR)
  (hR_bd : ∀ s ∈ Ico a b,√(∫ q in (0:ℝ)..1,R q s^2) ≤ MR) :
  ∀ q₀ ∈ Q1,
   |z q₀ t| ≤ (2+3 / (2*√(t - a)))*√(∫ x in (0:ℝ)..1,z x a^2) +
    (2*(t - a)+3*√(t - a))*MR := by
 have hta : 0 < t - a := sbP.mpr ht.1
 let zv : ℝ → H := sR hz.1
 let rv : ℝ → H := sR hR
 have hzc : CO zv (Ico a b) := coRt hz.1
 have hrc : CO rv (Ico a b) := coRt hR
 let φ (s : ℝ) : H := E (t - s) (zv s)
 let ψ (s : ℝ) : H := E (t - s) (rv s)
 have hφ_deriv : ∀ s ∈ Ioo a t,HasDerivAt φ (ψ s) s := by
  intro s hs
  have hsI : s ∈ Ioo a b := ⟨hs.1,hs.2.trans ht.2⟩
  have hts : 0 < t - s := sbP.mpr hs.2
  have hz_Ioo : CO (uncurry z) (Q1 ×ˢ Ioo a b) :=
   hz.1.mono (pmR iicS)
  have hzv_ev : zv =ᶠ[𝓝 s] sR hz_Ioo := by
   filter_upwards [ioO.mem_nhds hsI] with r hr
   dsimp only [zv,sR];rw [dif_pos (iicS hr),dif_pos hr]
  have hzd := (hdRt ioO hsI hz_Ioo hz.2.2.2.2.1 hz.2.2.2.2.2).congr_of_eventuallyEq hzv_ev
  have hsub_d : HasDerivAt (fun r : ℝ=>t - r) (-1) s :=
   ((hdI s).const_sub t).congr_deriv (by ring)
  have hE_d : HasDerivAt (fun r=>E (t - r)) (gen S (t - s)) s :=
   ((hasDerivAt_E hts).scomp s hsub_d).congr_deriv (by simp)
  let Res : (H →L[ℂ] H) →L[ℝ] (H →L[ℝ] H) :=
   LinearMap.mkContinuous
    { toFun := ContinuousLinearMap.restrictScalars ℝ
      map_add' := fun _ _=>rfl
      map_smul' := fun _ _=>rfl } 1 (fun T=>by
       change ‖T.restrictScalars ℝ‖ ≤ 1*‖T‖
       rw [ContinuousLinearMap.norm_restrictScalars,oM])
  have hclm : HasDerivAt φ
    (gen S (t - s) (zv s)+E (t - s)
     (oR (fun q=>deriv (z q) s)
      ((slQ hz.2.2.2.2.2 (hsI))))) s :=
   (Res.hasFDerivAt.comp_hasDerivAt s hE_d).clm_apply hzd
  refine hclm.congr_deriv ?_
  have cZ1 : CO (d1 (z · s)) Q1 :=
   (show CD ℝ 1 (d1 (z · s)) Q1 from
    (hz.2.1 s hsI).derivWithin (udQ) (by norm_num)).continuousOn
  have cZ2 : CO (d2 (z · s)) Q1 :=
   (show CD ℝ 0 (d2 (z · s)) Q1 from
    (show CD ℝ 1 (d1 (z · s)) Q1 from
     (hz.2.1 s hsI).derivWithin (udQ) (by norm_num)).derivWithin
     (udQ) (by norm_num)).continuousOn
  have cLap : CO (L1 (z · s)) Q1 :=
   coC.mul ((coI.mul cZ2).add cZ1)
  have cNegLap : CO (fun q=>-L1 (z · s) q) Q1 := cLap.neg
  have hcsR : CO (R · s) Q1 :=
   (slQ hR (iicS hsI))
  have hzt_eq : oR (fun q=>deriv (z q) s)
    ((slQ hz.2.2.2.2.2 (hsI))) =
    -(oR (fun q=>-L1 (z · s) q) cNegLap)+rv s := by
   have hneg : -(oR (fun q=>-L1 (z · s) q) cNegLap)=oR (L1 (z · s)) cLap := by
    have h1 := oRm (-1 : ℝ) cNegLap
    have h2 : oR (fun q=>(-1 : ℝ)*-L1 (z · s) q) (coC.mul cNegLap) =
      oR (L1 (z · s)) cLap := oRc _ _ (fun q _=>by ring)
    rw [← h2,h1];simp
   have hr_s : rv s=oR (R · s) hcsR := by
    dsimp only [rv,sR];rw [dif_pos (iicS hsI)]
   have hadd : oR (L1 (z · s)) cLap+oR (R · s) hcsR =
     oR (fun q=>L1 (z · s) q+R q s) (cLap.add hcsR) := (oRa cLap hcsR).symm
   rw [hneg,hr_s,hadd]
   apply oRc
   intro q hq
   have cl : closure (Ico (0:ℝ) 1)=Q1 := closure_Ico (by norm_num : (0:ℝ) ≠ 1)
   have c1 : CO (fun q=>deriv (z q) s) Q1 :=
    (slQ hz.2.2.2.2.2 (hsI))
   exact eoCl (fun r hr=>hzeq r hr s hsI) c1 (cLap.add hcsR)
    iCco cl.ge ⟨hq.1.le,hq.2⟩
  have hcancel : E (t - s) (oR (fun q=>-L1 (z · s) q) cNegLap)=gen S (t - s) (zv s) := by
   have hPc0 : Pc (oR (fun q=>-L1 (z · s) q) cNegLap)=0 := by
    rw [Pc_apply,iooR]
    have hZ1 : CD ℝ 1 (d1 (z · s)) Q1 :=
     (hz.2.1 s hsI).derivWithin (udQ) (by norm_num)
    have hftc := ftcI z1
     ((coC.mul coI).mul cZ1)
     (fun x hx=>(((hdI x).const_mul (-4)).mul (hdQ hZ1 hx)).congr_deriv
      (by simp only [id_eq,L1,d2,d1];ring))
     (ii1 cNegLap)
    simp only [pMa,id_eq,hz_bc s hsI,mZ,zM,sS] at hftc
    rw [hftc];simp
   have hE_eq : E (t - s) (oR (fun q=>-L1 (z · s) q) cNegLap) =
     heat S (t - s) (oR (fun q=>-L1 (z · s) q) cNegLap) := by
    change Pc _+heat S (t - s) _ = _
    rw [hPc0,zA]
   rw [hE_eq]
   have hS_lap : S (oR (fun q=>-L1 (z · s) q) cNegLap)=P (zv s) := by
    have hzs : zv s=oR (z · s) (hz.2.1 s hsI).continuousOn := by
     dsimp only [zv,sR];rw [dif_pos (iicS hsI)]
    rw [hzs]
    exact SoRL (hz.2.1 s hsI) (hz_bc s hsI)
   have hgen_P : gen S (t - s) (zv s)=gen S (t - s) (P (zv s)) := by
    have h1 : gen S (t - s)*P=gen S (t - s) := by
     have hPc : gen S (t - s)*Pc=0 := by
      have hhalf : 0 < (t - s) / 2 := hfP hts
      have haux : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
        (T : E →L[ℂ] E),gen T (t - s)=gen T ((t - s) / 2)*heat T ((t - s) / 2) := by
       intro E _ _ _ T
       have he : genSym (t - s)=fun μ=>genSym ((t - s) / 2) μ*heatSym ((t - s) / 2) μ := by
        ext μ
        by_cases hμ : μ ≤ 0
        · simp [genSym,heatSym,cNps hμ]
        · have hμp : 0 < μ := lNg hμ
          simp only [genSym,heatSym,cPos hμp]
          rw [div_mul_eq_mul_div,← eAd];congr 2;ring
       rw [gen,he,cfc_mul (genSym ((t - s) / 2)) (heatSym ((t - s) / 2)) T
        (gsCt hhalf).continuousOn (hsCt hhalf).continuousOn]
       rfl
      rw [haux S,mAs,heat_mul_Pc hhalf,mZ]
     rw [P,mul_sub,mO,hPc,sZ]
    exact (cAg (fun T : H →L[ℂ] H=>T (zv s)) h1).symm
   rw [hgen_P,← hS_lap]
   show heat S (t - s) _ = (gen S (t - s)*S) _
   rw [hEgm hts]
  rw [hzt_eq,map_add,map_neg,hcancel]
  dsimp only [ψ];abel
 have hψ_cont : CO ψ (Ico a t) :=
  cAcO
   (fun s hs=>(hasDerivAt_E (sbP.mpr hs.2)).continuousAt.comp (cAc.sub cAt))
   (hrc.mono (iIcoR ht.2.le))
 have hrv_bd : ∀ s ∈ Ico a t,‖rv s‖ ≤ MR := by
  intro s hs
  have hsJ : s ∈ Ico a b := ⟨hs.1,hs.2.trans ht.2⟩
  have hcsR : CO (R · s) Q1 :=
   (slQ hR (hsJ))
  have hr_s : rv s=oR (R · s) hcsR := by dsimp only [rv,sR];rw [dif_pos hsJ]
  rw [hr_s]
  have hsq := noR hcsR
  rw [← sSq (nNn _),hsq]
  exact hR_bd s hsJ
 have hψ_bd : ∀ s ∈ Ico a t,‖ψ s‖ ≤ MR := by
  intro s hs
  have hts : 0 < t - s := sbP.mpr hs.2
  exact ((E (t - s)).le_opNorm (rv s)).trans
   ((mLm (norm_E_le hts) (hrv_bd s hs) (nNn _) zL1).trans (by simp))
 have hψ_int : IntervalIntegrable ψ volume a t := by
  have hmeas : AEStronglyMeasurable ψ (volume.restrict (Ioc a t)) :=
   (hψ_cont.mono iicS).aestronglyMeasurable mIo
    |>.mono_measure (mRc iAo).ge
  rw [iiIoc ht.1.le]
  have hdom_c : IntegrableOn (fun _ : ℝ=>MR) (Ioc a t) volume :=
   integrableOn_const (hs := by rw [rVol];exact eOrNt)
  refine hdom_c.mono' hmeas ?_
  rw [← mRc iAo]
  filter_upwards [aRm mIo] with s hs
  exact hψ_bd s (iicS hs)
 have hduhamel : zv t=E (t - a) (zv a)+∫ s in a..t,ψ s := by
  have hftc_eta : ∀ η ∈ Ioo (0:ℝ) (t - a),
    φ (t - η) - φ a=∫ s in a..(t - η),ψ s := by
   intro η hη
   have hle : a ≤ t - η := by linarith [hη.2]
   have hsubIco : Icc a (t - η) ⊆ Ico a t := fun s hs=>⟨hs.1,by linarith [hη.1,hs.2]⟩
   have hφc : CO φ (Icc a (t - η)) :=
    cAcO
     (fun s hs=>(hasDerivAt_E (by linarith [hη.1,hs.2])).continuousAt.comp (cAc.sub cAt))
     (hzc.mono (hsubIco.trans (iIcoR ht.2.le)))
   have hftc := ftcI hle hφc
    (fun s hs=>hφ_deriv s ⟨hs.1,by linarith [hη.1,hs.2]⟩)
    ((hψ_cont.mono hsubIco).intervalIntegrable_of_Icc hle)
   exact hftc.symm
  have h0_id : Tendsto (fun η : ℝ=>η) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) :=
   tendsto_id.mono_left nWl
  have htsub : Tendsto (fun η : ℝ=>t - η) (𝓝[>] 0) (𝓝 t) := by
   have h := (tCn (x := t)).sub h0_id
   rwa [sZ] at h
  have hlim_rhs : Tendsto (fun η=>∫ s in a..(t - η),ψ s) (𝓝[>] 0) (𝓝 (∫ s in a..t,ψ s)) := by
   have hprim : CO (fun x=>∫ s in a..x,ψ s) (Icc a t) := by
    simpa [uOl ht.1.le] using
     cPi' (μ := volume) (a := a) (b₁ := a) (b₂ := t)
      hψ_int (by simp)
   have hmem : ∀ᶠ η in 𝓝[>] (0:ℝ),t - η ∈ Icc a t := by
    filter_upwards [iMn hta] with η hη;exact ⟨by linarith [hη.2],by linarith [hη.1]⟩
   exact (hprim t ⟨ht.1.le,le_rfl⟩).tendsto.comp
    (tNw _ htsub hmem)
  have hlim_lhs : Tendsto (fun η=>φ (t - η) - φ a) (𝓝[>] 0) (𝓝 (zv t - E (t - a) (zv a))) := by
   have hz_lim : Tendsto (fun η=>zv (t - η)) (𝓝[>] 0) (𝓝 (zv t)) := by
    have hmem : ∀ᶠ η in 𝓝[>] (0:ℝ),t - η ∈ Ico a b := by
     filter_upwards [iMn hta] with η hη;exact ⟨by linarith [hη.2],by linarith [hη.1,ht.2]⟩
    exact (hzc t (iicS ht)).tendsto.comp
     (tNw _ htsub hmem)
   have hE_lim : Tendsto (fun η=>φ (t - η)) (𝓝[>] 0) (𝓝 (zv t)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 := Metric.tendsto_nhds.mp (tEz (zv t)) (ε / 2) (by positivity)
    have h2 := Metric.tendsto_nhds.mp hz_lim (ε / 2) (by positivity)
    filter_upwards [h1,h2,smN] with η hη1 hη2 hη0
    rw [dEn] at hη1 hη2 ⊢
    have hle : ‖E η (zv (t - η)) - E η (zv t)‖ ≤ ‖zv (t - η) - zv t‖ := by
     rw [← map_sub]
     exact ((E η).le_opNorm _).trans
      (by simpa using mNr (norm_E_le hη0) (nNn _))
    have hsub_t : t - (t - η)=η := by ring
    dsimp only [φ];rw [hsub_t]
    calc ‖E η (zv (t - η)) - zv t‖
         =‖(E η (zv (t - η)) - E η (zv t))+(E η (zv t) - zv t)‖ := by abel_nf
         _ ≤ ‖E η (zv (t - η)) - E η (zv t)‖+‖E η (zv t) - zv t‖ := nAl _ _
         _ < ε / 2+ε / 2 := by linarith
         _ = ε := by ring
   exact hE_lim.sub tCn
  have hev : (fun η=>φ (t - η) - φ a) =ᶠ[𝓝[>] 0] fun η=>∫ s in a..(t - η),ψ s := by
   filter_upwards [iMn hta] with η hη;exact hftc_eta η hη
  exact eq_add_of_sub_eq' (tendsto_nhds_unique (hlim_lhs.congr' hev) hlim_rhs)
 have havg_bound : ∀ c d,0 ≤ c → c < d → d ≤ 1 →
   |(d - c)⁻¹*∫ x in c..d,z x t| ≤
    (2+3 / (2*√(t - a)))*√(∫ x in (0:ℝ)..1,z x a^2) +
    (2*(t - a)+3*√(t - a))*MR := by
  intro c d hc hcd hd
  have hcs_zt : CO (z · t) Q1 := (hz.2.1 t ht).continuousOn
  have hcs_za : CO (z · a) Q1 :=
   hz.1.comp (cId.prodMk cCn).continuousOn (fun _ hq=>⟨hq,⟨le_rfl,hab⟩⟩)
  have hzt_eq : zv t=oR (z · t) hcs_zt := by
   dsimp only [zv,sR];rw [dif_pos (iicS ht)]
  have hza_eq : zv a=oR (z · a) hcs_za := by
   dsimp only [zv,sR];rw [dif_pos ⟨le_rfl,hab⟩]
  have hza_norm : ‖zv a‖=√(∫ x in (0:ℝ)..1,z x a^2) := by
   rw [hza_eq,← sSq (nNn _),noR]
  rw [← aCoR hc hcd hd hcs_zt,← hzt_eq,hduhamel,map_add,
   ← (avgCLM hc hcd hd).intervalIntegral_comp_comm hψ_int]
  have ht1 : |avgCLM hc hcd hd (E (t - a) (zv a))| ≤
    (2+3 / (2*√(t - a)))*√(∫ x in (0:ℝ)..1,z x a^2) := by
   rw [← hza_norm];exact aaEl hc hcd hd (zv a) hta
  have ht2 : |∫ s in a..t,avgCLM hc hcd hd (ψ s)| ≤ (2*(t - a)+3*√(t - a))*MR := by
   have hi : |∫ s in a..t,avgCLM hc hcd hd (ψ s)| ≤ ∫ s in a..t,|avgCLM hc hcd hd (ψ s)| := by
    simpa [rNa] using
     nIl (f := fun s=>avgCLM hc hcd hd (ψ s)) (μ := volume) ht.1.le
   have hdom_int : IntervalIntegrable (fun s : ℝ=>(2+(3 / 2)*(t - s)^(-(1 / 2 : ℝ)))*MR) volume a t := by
    have h1 : IntervalIntegrable (fun u : ℝ=>u^(-(1 / 2 : ℝ))) volume 0 (t - a) :=
     iiRp' (by norm_num)
    have h2 : IntervalIntegrable (fun s : ℝ=>(t - s)^(-(1 / 2 : ℝ))) volume a t := by
     have := (h1.comp_sub_left t).symm
     simpa using this
    exact (iiC.add (h2.const_mul (3 / 2))).mul_const MR
   have hdom_val : (∫ s in a..t,(2+(3 / 2)*(t - s)^(-(1 / 2 : ℝ)))*MR) =
     (2*(t - a)+3*√(t - a))*MR := by
    have h1 : (∫ u in (0:ℝ)..(t - a),u^(-(1 / 2 : ℝ)))=2*√(t - a) := by
     rw [iRp (Or.inl (by norm_num)),Real.zero_rpow (by norm_num),sZ,sEr]
     norm_num;ring
    have h2 : (∫ s in a..t,(t - s)^(-(1 / 2 : ℝ)))=2*√(t - a) := by
     have hsub := iCsl (fun u : ℝ=>u^(-(1 / 2 : ℝ))) t (a := a) (b := t)
     rw [sS] at hsub;exact hsub.trans h1
    have h2_int : IntervalIntegrable (fun s : ℝ=>(3 / 2 : ℝ)*(t - s)^(-(1 / 2 : ℝ))) volume a t := by
     have h1' : IntervalIntegrable (fun u : ℝ=>u^(-(1 / 2 : ℝ))) volume 0 (t - a) :=
      iiRp' (by norm_num)
     exact ((by simpa using (h1'.comp_sub_left t).symm) : IntervalIntegrable _ volume a t).const_mul (3 / 2)
    rw [iMc,iAd iiC h2_int,
     iCt,sEm,iCm,h2]
    ring
   have hmono : (∫ s in a..t,|avgCLM hc hcd hd (ψ s)|) ≤
     ∫ s in a..t,(2+(3 / 2)*(t - s)^(-(1 / 2 : ℝ)))*MR := by
    have hψ_comp : IntervalIntegrable (fun s=>avgCLM hc hcd hd (ψ s)) volume a t :=
     (iiIoc ht.1.le).mpr
      ((avgCLM hc hcd hd).integrable_comp ((iiIoc ht.1.le).mp hψ_int))
    refine iMar ht.1.le hψ_comp.abs hdom_int ?_
    rw [← mRc iAc]
    filter_upwards [aRm mIo] with s hs
    have hts : 0 < t - s := sbP.mpr hs.2
    have hb1 := aaEl hc hcd hd (rv s) hts
    have hb2 := hrv_bd s (iicS hs)
    have hrp : 3 / (2*√(t - s))=(3 / 2)*(t - s)^(-(1 / 2 : ℝ)) := by
     rw [sEr,rPn hts.le];ring
    rw [hrp] at hb1
    exact hb1.trans (mNl hb2 (by positivity))
   linarith
  exact (aAl _ _).trans (aLa ht1 ht2)
 intro q₀ hq₀
 let B := (2+3 / (2*√(t - a)))*√(∫ x in (0:ℝ)..1,z x a^2)+(2*(t - a)+3*√(t - a))*MR
 by_contra hgt
 push Not at hgt
 let ε : ℝ := (|z q₀ t| - B) / 2
 have hε : 0 < ε := by dsimp only [ε];linarith
 have hcZ : CO (z · t) Q1 := (hz.2.1 t ht).continuousOn
 obtain ⟨δ,hδ,hball⟩ := Metric.continuousWithinAt_iff.mp (hcZ q₀ hq₀) ε hε
 let c : ℝ := max 0 (q₀ - δ / 2)
 let d : ℝ := min 1 (q₀+δ / 2)
 have hcd : c < d := by
  dsimp only [c,d];rw [max_lt_iff,lt_min_iff,lt_min_iff]
  exact ⟨⟨by norm_num,by linarith [hq₀.1]⟩,⟨by linarith [hq₀.2],by linarith⟩⟩
 have hsubQ : Icc c d ⊆ Q1 := fun x hx=>⟨lTr (lMl _ _) hx.1,lTr hx.2 (mnL _ _)⟩
 have hdiff : |((d - c)⁻¹*∫ x in c..d,z x t) - z q₀ t| ≤ ε := by
  have heq : ((d - c)⁻¹*∫ x in c..d,z x t) - z q₀ t=(d - c)⁻¹*∫ x in c..d,(z x t - z q₀ t) := by
   rw [iSb ((hcZ.mono hsubQ).intervalIntegrable_of_Icc hcd.le) iiC,
    iCt,sEm,mul_sub]
   field_simp [(sbP.mpr hcd).ne']
  rw [heq,aM,aOp (inv_pos.mpr (sbP.mpr hcd))]
  have hnorm := nIc (f := fun x=>z x t - z q₀ t) (a := c) (b := d) (C := ε)
   (fun x hx=>by
    have hxI : x ∈ Icc c d := by
     have : x ∈ Ioc c d := by simpa [uIoc_of_le hcd.le] using hx
     exact ⟨this.1.le,this.2⟩
    have hdist : dist x q₀ < δ := by
     rw [rDe,abs_lt]
     constructor <;> linarith [lMr (0:ℝ) (q₀ - δ / 2),mnR (1:ℝ) (q₀+δ / 2),hxI.1,hxI.2]
    simpa [rNa,rDe] using (hball (hsubQ hxI) hdist).le)
  rw [rNa,aOp (sbP.mpr hcd)] at hnorm
  have hmul := mNl hnorm (show 0 ≤ (d - c)⁻¹ by positivity)
  calc (d - c)⁻¹*|∫ x in c..d,(z x t - z q₀ t)|
        ≤ (d - c)⁻¹*(ε*(d - c)) := hmul
       _ = ε := by field_simp [(sbP.mpr hcd).ne']
 have hB := havg_bound c d (lMl _ _) hcd (mnL _ _)
 have habs_tri : |z q₀ t| - |(d - c)⁻¹*∫ x in c..d,z x t| ≤ |((d - c)⁻¹*∫ x in c..d,z x t) - z q₀ t| := by
  rw [abs_sub_comm];exact abs_sub_abs_le_abs_sub _ _
 dsimp only [ε] at hdiff;linarith
theorem d1qL {f : ℝ → ℝ} (hf : CD ℝ 2 f Q1) :
  ∀ q ∈ Q1,d1 f q=(1 / 4)*∫ θ in (0:ℝ)..1,L1 f (θ*q) := by
 have h1 : CD ℝ 1 (d1 f) Q1 :=
  hf.derivWithin (udQ) (by norm_num)
 have hc1 : CO (d1 f) Q1 := h1.continuousOn
 have hc2 : CO (d2 f) Q1 :=
  (show CD ℝ 0 (d2 f) Q1 from
   h1.derivWithin (udQ) (by norm_num)).continuousOn
 have cLap : CO (L1 f) Q1 :=
  coC.mul ((coI.mul hc2).add hc1)
 intro q hq
 rcases hq.1.eq_or_lt with rfl | hq0
 · simp [L1]
 · have hftc : (∫ x in (0:ℝ)..q,L1 f x)=4*q*d1 f q := by
    have h := ftcI hq0.le
     (((coC.mul coI).mul hc1).mono (iIccR hq.2))
     (fun x hx=>(((hdI x).const_mul 4).mul
      (hdQ h1 ⟨hx.1,hx.2.trans_le hq.2⟩)).congr_deriv
       (by simp only [id_eq,L1,d2,d1];ring))
     ((cLap.mono (iIccR hq.2)).intervalIntegrable_of_Icc hq0.le)
    simp only [pMa,id_eq,mZ,zM,sZ] at h
    exact h
   have hch : (∫ x in (0:ℝ)..q,L1 f x)=q*∫ θ in (0:ℝ)..1,L1 f (θ*q) := by
    have h := iCmr (L1 f) hq0.ne' (a := (0:ℝ)) (b := 1)
    simp only [zM,oM,sEm] at h
    rw [h];field_simp [hq0.ne']
   have h4 : 4*d1 f q=∫ θ in (0:ℝ)..1,L1 f (θ*q) :=
    mul_left_cancel₀ hq0.ne' (by linarith : q*(4*d1 f q)=q*∫ θ in (0:ℝ)..1,L1 f (θ*q))
   linarith
theorem ad1L {f : ℝ → ℝ} (hf : CD ℝ 2 f Q1)
  {M : ℝ} (_hM : 0 ≤ M) (hbd : ∀ q ∈ Q1,|L1 f q| ≤ M) :
  ∀ q ∈ Q1,|d1 f q| ≤ M / 4 := by
 intro q hq
 rw [d1qL hf q hq,aM,aOp (by norm_num : (0:ℝ) < 1 / 4)]
 have hnorm := nIc (f := fun θ=>L1 f (θ*q)) (a := (0:ℝ)) (b := 1) (C := M)
  (fun θ hθ=>by
   have hθI : θ ∈ Ioc (0:ℝ) 1 := by simpa [uIoc_of_le z1] using hθ
   have hθq : θ*q ∈ Q1 := ⟨by positivity [hq.1,hθI.1],by nlinarith [hq.1,hq.2,hθI.1,hθI.2]⟩
   simpa [rNa] using hbd (θ*q) hθq)
 rw [rNa] at hnorm
 simp only [sZ,abs_one,mO] at hnorm
 linarith
theorem ad2L {f : ℝ → ℝ} (hf : CD ℝ 2 f Q1)
  {L : ℝ} (_hL : 0 ≤ L) (hlip : ∀ q₁ ∈ Q1,∀ q₂ ∈ Q1,|L1 f q₁ - L1 f q₂| ≤ L*|q₁ - q₂|) :
  ∀ q ∈ Q1,|d2 f q| ≤ L / 8 := by
 have h1 : CD ℝ 1 (d1 f) Q1 :=
  hf.derivWithin (udQ) (by norm_num)
 have hc1 : CO (d1 f) Q1 := h1.continuousOn
 have hc2 : CO (d2 f) Q1 :=
  (show CD ℝ 0 (d2 f) Q1 from
   h1.derivWithin (udQ) (by norm_num)).continuousOn
 have cLap : CO (L1 f) Q1 :=
  coC.mul ((coI.mul hc2).add hc1)
 have hlip_d1 : ∀ q₁ ∈ Q1,∀ q₂ ∈ Q1,|d1 f q₁ - d1 f q₂| ≤ (L / 8)*|q₁ - q₂| := by
  intro q₁ hq₁ q₂ hq₂
  rw [d1qL hf q₁ hq₁,d1qL hf q₂ hq₂,← mul_sub]
  have hci1 : CO (fun θ=>L1 f (θ*q₁)) Q1 :=
   cLap.comp (coI.mul coC) fun θ hθ=>⟨by nlinarith [hθ.1,hq₁.1],by nlinarith [hθ.1,hθ.2,hq₁.1,hq₁.2]⟩
  have hci2 : CO (fun θ=>L1 f (θ*q₂)) Q1 :=
   cLap.comp (coI.mul coC) fun θ hθ=>⟨by nlinarith [hθ.1,hq₂.1],by nlinarith [hθ.1,hθ.2,hq₂.1,hq₂.2]⟩
  rw [← iSb (ii1 hci1)
   (ii1 hci2),aM,aOp (by norm_num : (0:ℝ) < 1 / 4)]
  have hi : |∫ θ in (0:ℝ)..1,(L1 f (θ*q₁) - L1 f (θ*q₂))| ≤
    ∫ θ in (0:ℝ)..1,|L1 f (θ*q₁) - L1 f (θ*q₂)| := by
   simpa [rNa] using
    nIl (f := fun θ=>L1 f (θ*q₁) - L1 f (θ*q₂)) (μ := volume) (by norm_num)
  have hmono : (∫ θ in (0:ℝ)..1,|L1 f (θ*q₁) - L1 f (θ*q₂)|) ≤
    ∫ θ in (0:ℝ)..1,(L*|q₁ - q₂|)*θ := by
   refine iMo z1
    ((hci1.sub hci2).abs.intervalIntegrable_of_Icc z1)
    ((coC.mul coI).intervalIntegrable_of_Icc z1) ?_
   intro θ hθ
   have h1' : θ*q₁ ∈ Q1 := ⟨by nlinarith [hθ.1,hq₁.1],by nlinarith [hθ.1,hθ.2,hq₁.1,hq₁.2]⟩
   have h2' : θ*q₂ ∈ Q1 := ⟨by nlinarith [hθ.1,hq₂.1],by nlinarith [hθ.1,hθ.2,hq₂.1,hq₂.2]⟩
   have hb := hlip (θ*q₁) h1' (θ*q₂) h2'
   have heq : |θ*q₁ - θ*q₂|=θ*|q₁ - q₂| := by
    rw [← mul_sub,aM,aOn hθ.1]
   rw [heq] at hb;linarith
  have hval : (∫ θ in (0:ℝ)..1,(L*|q₁ - q₂|)*θ)=(L / 2)*|q₁ - q₂| := by
   rw [iCm,integral_id];norm_num;ring
  linarith
 intro q hq
 have hhd : HasDerivWithinAt (d1 f) (d2 f q) Q1 q :=
  (h1.differentiableOn (by norm_num) q hq).hasDerivWithinAt
 have hslope : Tendsto (fun x=>(x - q)⁻¹*(d1 f x - d1 f q)) (𝓝[Q1 \ {q}] q) (𝓝 (d2 f q)) :=
  (hasDerivWithinAt_iff_tendsto_slope.mp hhd).congr fun x=>by
   simp [slope_def_field,div_eq_inv_mul]
 have hne : (𝓝[Q1 \ {q}] q).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot,Metric.mem_closure_iff]
  intro ε hε
  by_cases hq1 : q < 1
  · let δ := min (ε / 2) ((1 - q) / 2)
    have hδ : 0 < δ := lt_min (hfP hε) (hfP (sbP.mpr hq1))
    refine ⟨q+δ,⟨⟨by linarith [hq.1],by linarith [mnR (ε / 2) ((1 - q) / 2)]⟩,by intro h;simp at h;linarith⟩,?_⟩
    rw [rDe];simp [aOp hδ];linarith [mnL (ε / 2) ((1 - q) / 2)]
  · have hqe : q=1 := le_antisymm hq.2 (not_lt.mp hq1)
    let δ := min (ε / 2) (1 / 2 : ℝ)
    have hδ : 0 < δ := lt_min (hfP hε) (by norm_num)
    refine ⟨q - δ,⟨⟨by linarith [hqe,mnR (ε / 2) (1 / 2 : ℝ)],by linarith [hqe]⟩,by intro h;simp at h;linarith⟩,?_⟩
    rw [rDe];simp [aOp hδ];linarith [mnL (ε / 2) (1 / 2 : ℝ)]
 have habs_lim : Tendsto (fun x=>|(x - q)⁻¹*(d1 f x - d1 f q)|) (𝓝[Q1 \ {q}] q) (𝓝 |d2 f q|) :=
  coAbs.continuousAt.tendsto.comp hslope
 have hev : ∀ᶠ x in 𝓝[Q1 \ {q}] q,|(x - q)⁻¹*(d1 f x - d1 f q)| ≤ L / 8 := by
  filter_upwards [smN] with x hx
  have hne_xq : x - q ≠ 0 := sub_ne_zero.mpr hx.2
  rw [aM,abs_inv]
  have hb := hlip_d1 x hx.1 q hq
  have hmul := mNl hb (inv_nonneg.mpr (aNn (x - q)))
  calc |x - q|⁻¹*|d1 f x - d1 f q|
        ≤ |x - q|⁻¹*(L / 8*|x - q|) := hmul
       _ = L / 8 := by field_simp [abs_ne_zero.mpr hne_xq]
 exact lOt habs_lim hev
theorem fqAv {F G : ℝ → ℝ} (hFc : CO F Q1) (hGc : CO G Q1)
  (hder : ∀ x ∈ Ioo (0:ℝ) 1,HasDerivAt (fun r=>4*r*F r) (G x) x) :
  ∀ q ∈ Q1,F q=(1 / 4)*∫ θ in (0:ℝ)..1,G (θ*q) := by
 have hIoo : ∀ q ∈ Ioo (0:ℝ) 1,F q=(1 / 4)*∫ θ in (0:ℝ)..1,G (θ*q) := by
  intro q hq
  have hftc : (∫ x in (0:ℝ)..q,G x)=4*q*F q := by
   have h := ftcI hq.1.le
    (((coC.mul coI).mul hFc).mono (iIccR hq.2.le))
    (fun x hx=>hder x ⟨hx.1,hx.2.trans hq.2⟩)
    ((hGc.mono (iIccR hq.2.le)).intervalIntegrable_of_Icc hq.1.le)
   simp only [pMa,id_eq,mZ,zM,sZ] at h
   exact h
  have hch : (∫ x in (0:ℝ)..q,G x)=q*∫ θ in (0:ℝ)..1,G (θ*q) := by
   have h := iCmr G hq.1.ne' (a := (0:ℝ)) (b := 1)
   simp only [zM,oM,sEm] at h
   rw [h];field_simp [hq.1.ne']
  have h4 : 4*F q=∫ θ in (0:ℝ)..1,G (θ*q) :=
   mul_left_cancel₀ hq.1.ne' (by linarith : q*(4*F q)=q*∫ θ in (0:ℝ)..1,G (θ*q))
  linarith
 have hRHS_c : CO (fun q=>(1 / 4)*∫ θ in (0:ℝ)..1,G (θ*q)) Q1 := by
  have hcomp : CO (uncurry fun θ q=>G (θ*q)) (Q1 ×ˢ Q1) :=
   hGc.comp (coF1.mul coS1) fun p hp =>
    ⟨by nlinarith [hp.1.1,hp.2.1],by nlinarith [hp.1.1,hp.1.2,hp.2.1,hp.2.2]⟩
  have hc := coRt hcomp
  have heval : CO (fun q=>(1 / 4)*(⟪one,sR hcomp q⟫_ℂ).re) Q1 :=
   coC.mul (Complex.continuous_re.comp_continuousOn
    (((innerSL ℂ one).continuous).comp_continuousOn hc))
  refine heval.congr fun q hq=>?_
  have hcs : CO (fun θ=>G (θ*q)) Q1 :=
   hcomp.comp (cId.prodMk cCn).continuousOn (fun _ hθ=>⟨hθ,hq⟩)
  have hsr : sR hcomp q=oR (fun θ=>G (θ*q)) hcs := by
   dsimp only [sR];rw [dif_pos hq]
  dsimp only
  rw [hsr,iooR]
  simp
 have cl : closure (Ioo (0:ℝ) 1)=Q1 := closure_Ioo (by norm_num : (0:ℝ) ≠ 1)
 intro q hq
 exact eoCl hIoo hFc hRHS_c iicC cl.ge hq
theorem ad2l {f : ℝ → ℝ} (hf : CD ℝ 2 f Q1)
  {L : ℝ} (hlip : ∀ q₁ ∈ Q1,∀ q₂ ∈ Q1,|d1 f q₁ - d1 f q₂| ≤ L*|q₁ - q₂|) :
  ∀ q ∈ Q1,|d2 f q| ≤ L := by
 have h1 : CD ℝ 1 (d1 f) Q1 :=
  hf.derivWithin (udQ) (by norm_num)
 intro q hq
 have hhd : HasDerivWithinAt (d1 f) (d2 f q) Q1 q :=
  (h1.differentiableOn (by norm_num) q hq).hasDerivWithinAt
 have hslope : Tendsto (fun x=>(x - q)⁻¹*(d1 f x - d1 f q)) (𝓝[Q1 \ {q}] q) (𝓝 (d2 f q)) :=
  (hasDerivWithinAt_iff_tendsto_slope.mp hhd).congr fun x=>by
   simp [slope_def_field,div_eq_inv_mul]
 have hne : (𝓝[Q1 \ {q}] q).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot,Metric.mem_closure_iff]
  intro ε hε
  by_cases hq1 : q < 1
  · let δ := min (ε / 2) ((1 - q) / 2)
    have hδ : 0 < δ := lt_min (hfP hε) (hfP (sbP.mpr hq1))
    refine ⟨q+δ,⟨⟨by linarith [hq.1],by linarith [mnR (ε / 2) ((1 - q) / 2)]⟩,by intro h;simp at h;linarith⟩,?_⟩
    rw [rDe];simp [aOp hδ];linarith [mnL (ε / 2) ((1 - q) / 2)]
  · have hqe : q=1 := le_antisymm hq.2 (not_lt.mp hq1)
    let δ := min (ε / 2) (1 / 2 : ℝ)
    have hδ : 0 < δ := lt_min (hfP hε) (by norm_num)
    refine ⟨q - δ,⟨⟨by linarith [hqe,mnR (ε / 2) (1 / 2 : ℝ)],by linarith [hqe]⟩,by intro h;simp at h;linarith⟩,?_⟩
    rw [rDe];simp [aOp hδ];linarith [mnL (ε / 2) (1 / 2 : ℝ)]
 have habs_lim : Tendsto (fun x=>|(x - q)⁻¹*(d1 f x - d1 f q)|) (𝓝[Q1 \ {q}] q) (𝓝 |d2 f q|) :=
  coAbs.continuousAt.tendsto.comp hslope
 have hev : ∀ᶠ x in 𝓝[Q1 \ {q}] q,|(x - q)⁻¹*(d1 f x - d1 f q)| ≤ L := by
  filter_upwards [smN] with x hx
  have hne_xq : x - q ≠ 0 := sub_ne_zero.mpr hx.2
  rw [aM,abs_inv]
  have hb := hlip x hx.1 q hq
  have hmul := mNl hb (inv_nonneg.mpr (aNn (x - q)))
  calc |x - q|⁻¹*|d1 f x - d1 f q|
        ≤ |x - q|⁻¹*(L*|x - q|) := hmul
       _ = L := by field_simp [abs_ne_zero.mpr hne_xq]
 exact lOt habs_lim hev
private lemma continuousAt_gen_aux {a : ℝ} (ha : 0 < a) : ContinuousAt (gen S) a := by
 rw [Metric.continuousAt_iff]
 intro ε hε
 let M := 8 / a^2
 have hM : 0 < M := by dsimp [M];positivity
 refine ⟨min (a / 2) (ε / (2*M)),lt_min (hfP ha) (by positivity),fun r hr=>?_⟩
 rw [rDe] at hr
 have hr_half : |r - a| < a / 2 := lLl hr (mnL _ _)
 have hr_pos : a / 2 < r := by rw [abs_lt] at hr_half;linarith
 have hr0 : 0 < r := by linarith
 rw [dEn]
 have hdiff_le : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
   (T : E →L[ℂ] E),‖gen T r - gen T a‖ ≤ M*|r - a| := by
  intro E _ _ _ T
  rw [gen,gen,← cfc_sub (genSym r) (genSym a) T
   (gsCt hr0).continuousOn (gsCt ha).continuousOn]
  refine norm_cfc_le (by positivity) (fun μ _=>?_)
  rw [rNa]
  by_cases hμ : μ ≤ 0
  · simp [genSym,cNps hμ];positivity
  · have hμp : 0 < μ := lNg hμ
    simp only [genSym,cPos hμp]
    have hmvt : |exp (-r / μ) - exp (-a / μ)| ≤
      (exp (-(min r a) / μ) / μ)*|r - a| := by
     have hderiv : ∀ u : ℝ,HasDerivAt (fun x=>exp (-x / μ)) (-(exp (-u / μ) / μ)) u := by
      intro u
      have h1 : HasDerivAt (fun x=>-x / μ) (-(1 / μ)) u :=
       ((hdI u).neg.div_const μ).congr_deriv (by ring)
      exact h1.exp.congr_deriv (by ring)
     have hmin_le : ∀ u ∈ Icc (min r a) (max r a),
       ‖-(exp (-u / μ) / μ)‖ ≤ exp (-(min r a) / μ) / μ := by
      intro u hu
      rw [norm_neg,rNa,aOp (div_pos (eP _) hμp)]
      refine dNr (rElE.mpr ?_) hμp.le
      rw [neg_div,neg_div,neg_le_neg_iff]
      exact dNr hu.1 hμp.le
     have hb := cMvt
      (fun u hu=>(hderiv u).hasDerivWithinAt) hmin_le (cvI _ _)
      (show a ∈ Icc (min r a) (max r a) from ⟨mnR _ _,lMr _ _⟩)
      (show r ∈ Icc (min r a) (max r a) from ⟨mnL _ _,lMl _ _⟩)
     simpa [rNa] using hb
    have hmin_gt : a / 2 ≤ min r a := le_min hr_pos.le (by linarith)
    have hexp_b : exp (-(min r a) / μ) ≤ 8*μ^2 / a^2 := by
     have h1 : exp (-(min r a) / μ) ≤ exp (-(a / 2) / μ) :=
      rElE.mpr (by
       rw [neg_div,neg_div,neg_le_neg_iff]
       exact dNr hmin_gt hμp.le)
     have h2 : exp (-(a / 2) / μ) ≤ 2*μ^2 / (a / 2)^2 := by
      have hx : 0 < (a / 2) / μ := by positivity
      have hexp : 1+((a / 2) / μ)+((a / 2) / μ)^2 / 2 ≤ exp ((a / 2) / μ) := by
       have := Real.sum_le_exp_of_nonneg hx.le 3
       simp [Finset.sum_range_succ,Nat.factorial] at this;linarith
      have hinv : exp (-(a / 2) / μ)=(exp ((a / 2) / μ))⁻¹ := by
       rw [← eNg,neg_div]
      rw [hinv]
      have hpos : 0 < ((a / 2) / μ)^2 / 2 := by positivity
      calc (exp ((a / 2) / μ))⁻¹ ≤ (((a / 2) / μ)^2 / 2)⁻¹ :=
             inv_anti₀ hpos (by linarith)
           _ = 2*μ^2 / (a / 2)^2 := by field_simp
     have h3 : 2*μ^2 / (a / 2)^2=8*μ^2 / a^2 := by field_simp;ring
     linarith
    have hsub : exp (-r / μ) / μ - exp (-a / μ) / μ =
      (exp (-r / μ) - exp (-a / μ)) / μ := by ring
    rw [hsub,abs_div,aOp hμp]
    have h1 : |exp (-r / μ) - exp (-a / μ)| / μ ≤
      (exp (-(min r a) / μ) / μ^2)*|r - a| := by
     have := dNr hmvt hμp.le
     calc |exp (-r / μ) - exp (-a / μ)| / μ
           ≤ (exp (-(min r a) / μ) / μ*|r - a|) / μ := this
          _ = (exp (-(min r a) / μ) / μ^2)*|r - a| := by ring
    have h2 : exp (-(min r a) / μ) / μ^2 ≤ 8 / a^2 := by
     have := dNr hexp_b (sqN μ)
     calc exp (-(min r a) / μ) / μ^2
           ≤ (8*μ^2 / a^2) / μ^2 := this
          _ = 8 / a^2 := by field_simp
    linarith [mNr h2 (aNn (r - a))]
 have hlt : M*|r - a| < ε / 2 := by
  have h1 : |r - a| < ε / (2*M) := lLl hr (mnR _ _)
  have h2 := mLpL h1 hM
  have h3 : M*(ε / (2*M))=ε / 2 := by field_simp
  linarith
 exact (hdiff_le S).trans_lt (by linarith)
private lemma gen_eq_gen_mul_heat_half_aux {a : ℝ} (ha : 0 < a) :
  gen S a=gen S (a / 2)*heat S (a / 2) := by
 have haux : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
   (T : E →L[ℂ] E),gen T a=gen T (a / 2)*heat T (a / 2) := by
  intro E _ _ _ T
  have hhalf : 0 < a / 2 := hfP ha
  have he : genSym a=fun μ=>genSym (a / 2) μ*heatSym (a / 2) μ := by
   ext μ
   by_cases hμ : μ ≤ 0
   · simp [genSym,heatSym,cNps hμ]
   · have hμp : 0 < μ := lNg hμ
     simp only [genSym,heatSym,cPos hμp]
     rw [div_mul_eq_mul_div,← eAd];congr 2;ring
  rw [gen,he,cfc_mul (genSym (a / 2)) (heatSym (a / 2)) T
   (gsCt hhalf).continuousOn (hsCt hhalf).continuousOn]
  rfl
 exact haux S
end
end SogaAgmon
namespace SogaBootstrapCore
open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal InnerProductSpace
open ResolventHeat DiskOperator SogaRadial SogaBridge SogaDuhamel SogaAPriori SogaAgmon
noncomputable section
theorem iiSw {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
  {f : ℝ → ℝ → ℝ} (hf : CO (uncurry f) (Icc a b ×ˢ Icc c d)) :
  (∫ x in a..b,∫ y in c..d,f x y)=∫ y in c..d,∫ x in a..b,f x y := by
 simp only [iOl hab,iOl hcd]
 have hsub : Ioc a b ×ˢ Ioc c d ⊆ Icc a b ×ˢ Icc c d :=
  prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
 have hcomp : IsCompact (Icc a b ×ˢ Icc c d) := iCp.prod iCp
 obtain ⟨M,hM⟩ := hcomp.exists_bound_of_continuousOn hf
 have hprod : (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)) =
   (volume.prod volume).restrict (Ioc a b ×ˢ Ioc c d) := Measure.prod_restrict _ _
 have hmeas : AEStronglyMeasurable (uncurry f) ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
  rw [hprod]
  exact (hf.mono hsub).aestronglyMeasurable (mIc.prod mIc)
 have hfin : (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)) univ < ∞ := by
  rw [hprod,Measure.restrict_apply_univ,Measure.prod_prod,rVol,rVol]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
 have hint : Integrable (uncurry f) ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
  have : IsFiniteMeasure ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := ⟨hfin⟩
  refine (integrable_const M).mono' hmeas ?_
  rw [hprod]
  filter_upwards [aRm (mIc.prod mIc)] with p hp
  exact hM p (hsub hp)
 exact MeasureTheory.integral_integral_swap hint
theorem sqIL {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
  (hf : CO f (Icc a b)) :
  (∫ x in a..b,f x)^2 ≤ (b - a)*∫ x in a..b,f x^2 := by
 rcases hab.eq_or_lt with rfl | hlt
 · simp
 · set I := ∫ x in a..b,f x
   have hnn : 0 ≤ ∫ x in a..b,((b - a)*f x - I)^2 :=
    iNn hab fun _ _=>sqN _
   have h1 : IntervalIntegrable (fun x=>(b - a)^2*f x^2) volume a b :=
    (coC.mul (hf.pow 2)).intervalIntegrable_of_Icc hab
   have h2 : IntervalIntegrable (fun x=>2*(b - a)*I*f x) volume a b :=
    (coC.mul hf).intervalIntegrable_of_Icc hab
   have hexp : (∫ x in a..b,((b - a)*f x - I)^2) =
     (b - a)^2*(∫ x in a..b,f x^2) - (b - a)*I ^ 2 := by
    have hcongr : (∫ x in a..b,((b - a)*f x - I)^2) =
      ∫ x in a..b,((b - a)^2*f x^2 - 2*(b - a)*I*f x+I ^ 2) :=
     iCg fun _ _=>by ring
    rw [hcongr,iAd (h1.sub h2) iiC,
     iSb h1 h2,iCm,
     iCm,iCt,sEm]
    dsimp only [I];ring
   have hba : 0 < b - a := sbP.mpr hlt
   nlinarith
theorem cIip {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
  {f : ℝ → ℝ → ℝ} (hf : CO (uncurry f) (Icc a b ×ˢ Icc c d)) :
  CO (fun x=>∫ y in c..d,f x y) (Icc a b) := by
 let g : ℝ × ℝ → ℝ × ℝ := fun p=>(min b (max a p.1),min d (max c p.2))
 have hg_cont : Continuous g :=
  (cCn.min (cCn.max cF)).prodMk
   (cCn.min (cCn.max cS))
 have hg_mem : ∀ p : ℝ × ℝ,g p ∈ Icc a b ×ˢ Icc c d := fun p =>
  ⟨⟨le_min hab (lMl _ _),mnL _ _⟩,
   ⟨le_min hcd (lMl _ _),mnL _ _⟩⟩
 let k (x y : ℝ) : ℝ := f (min b (max a x)) (min d (max c y))
 have ck : Continuous (uncurry k) := hf.comp_continuous hg_cont hg_mem
 have ci := cPp (μ := volume)
  (a₀ := c) ck (cCn (y := d))
 refine ci.continuousOn.congr fun x hx=>?_
 refine iCg fun y hy=>?_
 have hy' : y ∈ Icc c d := by simpa [uOl hcd] using hy
 simp [k,max_eq_right hx.1,min_eq_right hx.2,max_eq_right hy'.1,min_eq_right hy'.2]
theorem elAv {a b C : ℝ} (hab : a < b) {f : ℝ → ℝ}
  (hf : CO f (Icc a b)) (hint : (∫ s in a..b,f s) ≤ C) :
  ∃ t₁ ∈ Icc a b,f t₁ ≤ C / (b - a) := by
 by_contra h
 push Not at h
 obtain ⟨t₀,ht₀,hmin⟩ := iCp.exists_isMinOn (nonempty_Icc.mpr hab.le) hf
 have hgt : C / (b - a) < f t₀ := h t₀ ht₀
 have hlow : (b - a)*f t₀ ≤ ∫ s in a..b,f s := by
  have hmono := iMo hab.le iiC
   (hf.intervalIntegrable_of_Icc hab.le) (fun s hs=>hmin hs)
  simpa [iCt,sEm] using hmono
 have hba : 0 < b - a := sbP.mpr hab
 have hmul : C < (b - a)*f t₀ := by
  have := mLpL hgt hba
  rwa [mul_div_cancel₀ C hba.ne'] at this
 linarith
theorem dHdI {a b t : ℝ} (ht : t ∈ Ioo a b) {W : ℝ → ℝ → ℝ}
  (hW : C21_1D (Ioo a b) (Ico a b) W) (hbc : ∀ s ∈ Ioo a b,d1 (W · s) 1=0) :
  HasDerivAt (fun s=>(1 / 2)*∫ q in (0:ℝ)..1,4*q*(d1 (W · s) q)^2)
   (-(∫ q in (0:ℝ)..1,deriv (W q) t*L1 (W · t) q)) t := by
 let S : ℝ := b - a
 let W' (q τ : ℝ) : ℝ := W q (τ+a)
 have hshift_Ioo : ∀ {τ : ℝ},τ ∈ Ioo 0 S → τ+a ∈ Ioo a b := fun h=>⟨by linarith [h.1],by linarith [h.2]⟩
 have hshift_Ico : ∀ {τ : ℝ},τ ∈ Ico 0 S → τ+a ∈ Ico a b := fun h=>⟨by linarith [h.1],by linarith [h.2]⟩
 have hW'_deriv : ∀ q ∈ Q1,∀ τ ∈ Ioo 0 S,deriv (W' q) τ=deriv (W q) (τ+a) := by
  intro q hq τ hτ
  have hcd := (hW.2.2.2.2.1 q hq).contDiffAt (ioO.mem_nhds (hshift_Ioo hτ))
  have hd : HasDerivAt (W q) (deriv (W q) (τ+a)) (τ+a) := (hcd.differentiableAt (by norm_num)).hasDerivAt
  have hcomp : HasDerivAt (W' q) (deriv (W q) (τ+a)*1) τ :=
   hd.comp τ ((hdI τ).add_const a)
  simpa using hcomp.deriv
 have hW' : C21_1D (Ioo 0 S) (Ico 0 S) W' := by
  refine ⟨?_,fun τ hτ=>hW.2.1 (τ+a) (hshift_Ioo hτ),?_,?_,?_,?_⟩
  · exact hW.1.comp (cF.prodMk (cS.add cCn)).continuousOn
     (fun p hp=>⟨hp.1,hshift_Ico hp.2⟩)
  · exact hW.2.2.1.comp (cF.prodMk (cS.add cCn)).continuousOn
     (fun p hp=>⟨hp.1,hshift_Ioo hp.2⟩)
  · exact hW.2.2.2.1.comp (cF.prodMk (cS.add cCn)).continuousOn
     (fun p hp=>⟨hp.1,hshift_Ioo hp.2⟩)
  · intro q hq
    exact (hW.2.2.2.2.1 q hq).comp (cdI.add cdC) (fun τ hτ=>hshift_Ioo hτ)
  · refine (hW.2.2.2.2.2.comp (cF.prodMk (cS.add cCn)).continuousOn
     (fun p hp=>⟨hp.1,hshift_Ioo hp.2⟩)).congr ?_
    intro p hp;exact hW'_deriv p.1 hp.1 p.2 hp.2
 have hbc' : ∀ τ ∈ Ioo 0 S,d1 (W' · τ) 1=0 := fun τ hτ=>hbc (τ+a) (hshift_Ioo hτ)
 have hta : t - a ∈ Ioo 0 S := ⟨sbP.mpr ht.1,by dsimp [S];linarith [ht.2]⟩
 have hder := dHd hta hW' hbc'
 have hcomp := hder.comp t ((hdI t).sub_const a)
 have hfun : (fun s=>(1 / 2)*∫ q in (0:ℝ)..1,4*q*d1 (W' · (s - a)) q^2) =
   fun s=>(1 / 2)*∫ q in (0:ℝ)..1,4*q*d1 (W · s) q^2 := by
  ext s;dsimp only [W'];simp only [sub_add_cancel]
 have hval : (-(∫ q in (0:ℝ)..1,deriv (W' q) (t - a)*L1 (W' · (t - a)) q))*1 =
   -(∫ q in (0:ℝ)..1,deriv (W q) t*L1 (W · t) q) := by
  rw [mO];congr 1
  refine iCg fun q hq=>?_
  have hqQ : q ∈ Q1 := by simpa [Q1,uOl z1] using hq
  rw [hW'_deriv q hqQ (t - a) hta,sub_add_cancel]
  dsimp only [W'];simp only [sub_add_cancel]
 rw [← hfun]
 exact hcomp.congr_deriv hval
def dQ (h : ℝ) (f : ℝ → ℝ → ℝ) (q s : ℝ) : ℝ := (f q s - f q (s - h)) / h
theorem d1d {h : ℝ} {f : ℝ → ℝ → ℝ} {s : ℝ}
  (hf1 : CD ℝ 1 (f · s) Q1) (hf2 : CD ℝ 1 (f · (s - h)) Q1) :
  ∀ q ∈ Q1,d1 (dQ h f · s) q=(d1 (f · s) q - d1 (f · (s - h)) q) / h := by
 intro q hq
 have hd1 : HasDerivWithinAt (f · s) (d1 (f · s) q) Q1 q :=
  (hf1.differentiableOn (by norm_num) q hq).hasDerivWithinAt
 have hd2 : HasDerivWithinAt (f · (s - h)) (d1 (f · (s - h)) q) Q1 q :=
  (hf2.differentiableOn (by norm_num) q hq).hasDerivWithinAt
 have hd := (hd1.sub hd2).div_const h
 exact hd.derivWithin (udQ q hq)
theorem d2d {h : ℝ} {f : ℝ → ℝ → ℝ} {s : ℝ}
  (hf1 : CD ℝ 2 (f · s) Q1) (hf2 : CD ℝ 2 (f · (s - h)) Q1) :
  ∀ q ∈ Q1,d2 (dQ h f · s) q=(d2 (f · s) q - d2 (f · (s - h)) q) / h := by
 intro q hq
 have h1a : CD ℝ 1 (d1 (f · s)) Q1 :=
  hf1.derivWithin (udQ) (by norm_num)
 have h1b : CD ℝ 1 (d1 (f · (s - h))) Q1 :=
  hf2.derivWithin (udQ) (by norm_num)
 have heq : EqOn (d1 (dQ h f · s)) (fun x=>(d1 (f · s) x - d1 (f · (s - h)) x) / h) Q1 :=
  fun x hx=>d1d (hf1.of_le (by norm_num)) (hf2.of_le (by norm_num)) x hx
 have hd1 : HasDerivWithinAt (d1 (f · s)) (d2 (f · s) q) Q1 q :=
  (h1a.differentiableOn (by norm_num) q hq).hasDerivWithinAt
 have hd2 : HasDerivWithinAt (d1 (f · (s - h))) (d2 (f · (s - h)) q) Q1 q :=
  (h1b.differentiableOn (by norm_num) q hq).hasDerivWithinAt
 have hd := ((hd1.sub hd2).div_const h).congr heq (heq hq)
 exact hd.derivWithin (udQ q hq)
theorem L1d {h : ℝ} {f : ℝ → ℝ → ℝ} {s : ℝ}
  (hf1 : CD ℝ 2 (f · s) Q1) (hf2 : CD ℝ 2 (f · (s - h)) Q1) :
  ∀ q ∈ Q1,L1 (dQ h f · s) q=(L1 (f · s) q - L1 (f · (s - h)) q) / h := by
 intro q hq
 dsimp only [L1]
 rw [d1d (hf1.of_le (by norm_num)) (hf2.of_le (by norm_num)) q hq,
  d2d hf1 hf2 q hq]
 ring
theorem dtd {a b h : ℝ} (hh : 0 < h) {f : ℝ → ℝ → ℝ}
  (hf : ∀ q ∈ Q1,CD ℝ 1 (f q) (Ioo a b)) {q s : ℝ} (hq : q ∈ Q1) (hs : s ∈ Ioo (a+h) b) :
  deriv (dQ h f q) s=(deriv (f q) s - deriv (f q) (s - h)) / h := by
 have hs1 : s ∈ Ioo a b := ⟨by linarith [hs.1],hs.2⟩
 have hs2 : s - h ∈ Ioo a b := ⟨by linarith [hs.1],by linarith [hs.2]⟩
 have hd1 : HasDerivAt (f q) (deriv (f q) s) s :=
  (((hf q hq).contDiffAt (ioO.mem_nhds hs1)).differentiableAt (by norm_num)).hasDerivAt
 have hd2 : HasDerivAt (fun τ=>f q (τ - h)) (deriv (f q) (s - h)) s := by
  have h0 : HasDerivAt (f q) (deriv (f q) (s - h)) (s - h) :=
   (((hf q hq).contDiffAt (ioO.mem_nhds hs2)).differentiableAt (by norm_num)).hasDerivAt
  have hc : HasDerivAt (fun τ=>f q (τ - h)) (deriv (f q) (s - h)*1) s :=
   h0.comp s ((hdI s).sub_const h)
  exact hc.congr_deriv (mO _)
 exact ((hd1.sub hd2).div_const h).deriv
theorem C21d {a b h : ℝ} (hh : 0 < h) {f : ℝ → ℝ → ℝ}
  (hf : C21_1D (Ioo a b) (Ico a b) f) :
  C21_1D (Ioo (a+h) b) (Ico (a+h) b) (dQ h f) := by
 have hsubI : Ioo (a+h) b ⊆ Ioo a b := fun s hs=>⟨by linarith [hs.1],hs.2⟩
 have hsubJ : Ico (a+h) b ⊆ Ico a b := fun s hs=>⟨by linarith [hs.1],hs.2⟩
 have hshI : ∀ s ∈ Ioo (a+h) b,s - h ∈ Ioo a b := fun s hs=>⟨by linarith [hs.1],by linarith [hs.2]⟩
 have hshJ : ∀ s ∈ Ico (a+h) b,s - h ∈ Ico a b := fun s hs=>⟨by linarith [hs.1],by linarith [hs.2]⟩
 refine ⟨?_,?_,?_,?_,?_,?_⟩
 · have c1 : CO (uncurry f) (Q1 ×ˢ Ico (a+h) b) := hf.1.mono (pmR hsubJ)
   have c2 : CO (fun p : ℝ × ℝ=>f p.1 (p.2 - h)) (Q1 ×ˢ Ico (a+h) b) :=
    hf.1.comp (cF.prodMk (cS.sub cCn)).continuousOn
     (fun p hp=>⟨hp.1,hshJ p.2 hp.2⟩)
   exact (c1.sub c2).div_const h
 · intro s hs
   exact ((hf.2.1 s (hsubI hs)).sub (hf.2.1 (s - h) (hshI s hs))).div_const h
 · have c1 : CO (fun p : ℝ × ℝ=>d1 (f · p.2) p.1) (Q1 ×ˢ Ioo (a+h) b) :=
    hf.2.2.1.mono (pmR hsubI)
   have c2 : CO (fun p : ℝ × ℝ=>d1 (f · (p.2 - h)) p.1) (Q1 ×ˢ Ioo (a+h) b) :=
    hf.2.2.1.comp (cF.prodMk (cS.sub cCn)).continuousOn
     (fun p hp=>⟨hp.1,hshI p.2 hp.2⟩)
   refine ((c1.sub c2).div_const h).congr fun p hp=>?_
   exact d1d ((hf.2.1 p.2 (hsubI hp.2)).of_le (by norm_num))
    ((hf.2.1 (p.2 - h) (hshI p.2 hp.2)).of_le (by norm_num)) p.1 hp.1
 · have c1 : CO (fun p : ℝ × ℝ=>d2 (f · p.2) p.1) (Q1 ×ˢ Ioo (a+h) b) :=
    hf.2.2.2.1.mono (pmR hsubI)
   have c2 : CO (fun p : ℝ × ℝ=>d2 (f · (p.2 - h)) p.1) (Q1 ×ˢ Ioo (a+h) b) :=
    hf.2.2.2.1.comp (cF.prodMk (cS.sub cCn)).continuousOn
     (fun p hp=>⟨hp.1,hshI p.2 hp.2⟩)
   refine ((c1.sub c2).div_const h).congr fun p hp=>?_
   exact d2d (hf.2.1 p.2 (hsubI hp.2)) (hf.2.1 (p.2 - h) (hshI p.2 hp.2)) p.1 hp.1
 · intro q hq
   have h1 := (hf.2.2.2.2.1 q hq).mono hsubI
   have h2 := (hf.2.2.2.2.1 q hq).comp (cdI.sub cdC) (fun s hs=>hshI s hs)
   exact (h1.sub h2).div_const h
 · have c1 : CO (fun p : ℝ × ℝ=>deriv (f p.1) p.2) (Q1 ×ˢ Ioo (a+h) b) :=
    hf.2.2.2.2.2.mono (pmR hsubI)
   have c2 : CO (fun p : ℝ × ℝ=>deriv (f p.1) (p.2 - h)) (Q1 ×ˢ Ioo (a+h) b) :=
    hf.2.2.2.2.2.comp (cF.prodMk (cS.sub cCn)).continuousOn
     (fun p hp=>⟨hp.1,hshI p.2 hp.2⟩)
   refine ((c1.sub c2).div_const h).congr fun p hp=>?_
   exact dtd hh hf.2.2.2.2.1 hp.1 hp.2
theorem L2d {a b h M : ℝ} (hh : 0 < h) (hM : 0 ≤ M) {f : ℝ → ℝ → ℝ}
  (hf_c : CO (uncurry f) (Q1 ×ˢ Ico a b))
  (hf_t : ∀ q ∈ Q1,CD ℝ 1 (f q) (Ioo a b))
  (hft_c : CO (fun p : ℝ × ℝ=>deriv (f p.1) p.2) (Q1 ×ˢ Ioo a b))
  (hft_bd : ∀ τ ∈ Ioo a b,√(∫ q in (0:ℝ)..1,deriv (f q) τ^2) ≤ M) :
  ∀ s ∈ Ico (a+h) b,√(∫ q in (0:ℝ)..1,dQ h f q s^2) ≤ M := by
 intro s hs
 suffices hsq : (∫ q in (0:ℝ)..1,(f q s - f q (s - h))^2) ≤ h^2*M^2 by
  have hdiv : (∫ q in (0:ℝ)..1,dQ h f q s^2) ≤ M^2 := by
   have heq : (∫ q in (0:ℝ)..1,dQ h f q s^2) =
     (1 / h^2)*∫ q in (0:ℝ)..1,(f q s - f q (s - h))^2 := by
    rw [← iCm]
    refine iCg fun q _=>?_
    dsimp only [dQ];ring
   rw [heq]
   have hmul := mNl hsq (show 0 ≤ 1 / h^2 by positivity)
   calc (1 / h^2)*∫ q in (0:ℝ)..1,(f q s - f q (s - h))^2
         ≤ (1 / h^2)*(h^2*M^2) := hmul
        _ = M^2 := by field_simp [hh.ne']
  exact (sLs hdiv).trans (by rw [sSq hM])
 have hη_bd : ∀ η ∈ Ioo (0:ℝ) h,(∫ q in (0:ℝ)..1,(f q s - f q (s - h+η))^2) ≤ (h - η)^2*M^2 := by
  intro η hη
  have hle : s - h+η ≤ s := by linarith [hη.2]
  have hsub : Icc (s - h+η) s ⊆ Ioo a b := fun τ hτ=>⟨by linarith [hs.1,hη.1,hτ.1],lLt hτ.2 hs.2⟩
  have hft_sq_c : CO (uncurry fun q τ=>deriv (f q) τ^2) (Q1 ×ˢ Icc (s - h+η) s) :=
   (hft_c.mono (pmR hsub)).pow 2
  have hpt : ∀ q ∈ Q1,(f q s - f q (s - h+η))^2 ≤ (h - η)*∫ τ in (s - h+η)..s,deriv (f q) τ^2 := by
   intro q hq
   have cDer : CO (fun τ=>deriv (f q) τ) (Icc (s - h+η) s) :=
    hft_c.comp (cCn.prodMk cId).continuousOn (fun _ hτ=>⟨hq,hsub hτ⟩)
   have hftc : (∫ τ in (s - h+η)..s,deriv (f q) τ)=f q s - f q (s - h+η) :=
    ftcI hle (((hf_t q hq).continuousOn).mono hsub)
     (fun τ hτ=>(((hf_t q hq).contDiffAt (ioO.mem_nhds (hsub (iicC hτ)))).differentiableAt (by norm_num)).hasDerivAt)
     (cDer.intervalIntegrable_of_Icc hle)
   rw [← hftc]
   have hcs := sqIL hle cDer
   have hsub_eq : s - (s - h+η)=h - η := by ring
   rwa [hsub_eq] at hcs
  have cLHS : CO (fun q=>(f q s - f q (s - h+η))^2) Q1 :=
   ((hf_c.comp (cId.prodMk cCn).continuousOn (fun _ hq=>⟨hq,⟨by linarith [hs.1],hs.2⟩⟩)).sub
    (hf_c.comp (cId.prodMk cCn).continuousOn (fun _ hq=>⟨hq,iicS (hsub ⟨le_rfl,hle⟩)⟩))).pow 2
  have cRHS : CO (fun q=>(h - η)*∫ τ in (s - h+η)..s,deriv (f q) τ^2) Q1 :=
   coC.mul (cIip z1 hle hft_sq_c)
  have hmono := iMo z1
   (ii1 cLHS)
   (ii1 cRHS) hpt
  rw [iCm,iiSw z1 hle hft_sq_c] at hmono
  have hinner : (∫ τ in (s - h+η)..s,∫ q in (0:ℝ)..1,deriv (f q) τ^2) ≤ (h - η)*M^2 := by
   have cIn : CO (fun τ=>∫ q in (0:ℝ)..1,deriv (f q) τ^2) (Icc (s - h+η) s) :=
    cIQ hft_sq_c
   have hm := iMo hle (cIn.intervalIntegrable_of_Icc hle)
    iiC (fun τ hτ=>by
     have hb := hft_bd τ (hsub hτ)
     have hnn : 0 ≤ ∫ q in (0:ℝ)..1,deriv (f q) τ^2 :=
      iNn z1 fun _ _=>sqN _
     have hsq' := pL0 (sNn _) hb 2
     rwa [sqS hnn] at hsq')
   rw [iCt,sEm] at hm
   have hsub_eq : s - (s - h+η)=h - η := by ring
   rwa [hsub_eq] at hm
  calc (∫ q in (0:ℝ)..1,(f q s - f q (s - h+η))^2)
        ≤ (h - η)*∫ τ in (s - h+η)..s,∫ q in (0:ℝ)..1,deriv (f q) τ^2 := hmono
       _ ≤ (h - η)*((h - η)*M^2) := mNl hinner (by linarith [hη.2])
       _ = (h - η)^2*M^2 := by ring
 have hcomp_c : CO (uncurry fun q η=>(f q s - f q (s - h+η))^2) (Q1 ×ˢ Icc 0 (h / 2)) := by
  have c1 : CO (fun p : ℝ × ℝ=>f p.1 s) (Q1 ×ˢ Icc 0 (h / 2)) :=
   hf_c.comp (cF.prodMk cCn).continuousOn
    (fun p hp=>⟨hp.1,⟨by linarith [hs.1],hs.2⟩⟩)
  have c2 : CO (fun p : ℝ × ℝ=>f p.1 (s - h+p.2)) (Q1 ×ˢ Icc 0 (h / 2)) :=
   hf_c.comp (cF.prodMk ((cCn (y := s - h)).add cS)).continuousOn
    (fun p hp=>⟨hp.1,⟨show a ≤ s - h+p.2 by linarith [hs.1,hp.2.1],
     show s - h+p.2 < b by linarith [hs.2,hp.2.2,hh]⟩⟩)
  exact (c1.sub c2).pow 2
 have hLHS_c : CO (fun η=>∫ q in (0:ℝ)..1,(f q s - f q (s - h+η))^2) (Icc 0 (h / 2)) :=
  cIQ hcomp_c
 have h0_id : Tendsto (fun η : ℝ=>η) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nWl
 have hlim_L : Tendsto (fun η=>∫ q in (0:ℝ)..1,(f q s - f q (s - h+η))^2)
   (𝓝[>] 0) (𝓝 (∫ q in (0:ℝ)..1,(f q s - f q (s - h))^2)) := by
  have hmem : ∀ᶠ η in 𝓝[>] (0:ℝ),η ∈ Icc 0 (h / 2) := by
   filter_upwards [iMn (hfP hh)] with η hη;exact ⟨hη.1.le,hη.2.le⟩
  have h := (hLHS_c 0 ⟨le_rfl,(hfP hh).le⟩).tendsto.comp
   (tNw _ h0_id hmem)
  simp only [aZ] at h
  exact h.congr (fun _=>rfl)
 have hlim_R : Tendsto (fun η=>(h - η)^2*M^2) (𝓝[>] 0) (𝓝 (h^2*M^2)) := by
  have hc : ContinuousAt (fun η : ℝ=>(h - η)^2*M^2) 0 := by fun_prop
  have h := hc.tendsto.mono_left (nWl (s := Ioi (0:ℝ)))
  simpa using h
 refine le_of_tendsto_of_tendsto hlim_L hlim_R ?_
 filter_upwards [iMn hh] with η hη
 exact hη_bd η hη
theorem L2td {a b h c₁ c₂ I : ℝ} (hh : 0 < h) (hc1 : a < c₁ - h) (hc12 : c₁ ≤ c₂) (hc2 : c₂ < b)
  {f : ℝ → ℝ → ℝ}
  (hf_c : CO (uncurry f) (Q1 ×ˢ Ioo a b))
  (hf_t : ∀ q ∈ Q1,CD ℝ 1 (f q) (Ioo a b))
  (hft_c : CO (fun p : ℝ × ℝ=>deriv (f p.1) p.2) (Q1 ×ˢ Ioo a b))
  (hI : (∫ τ in (c₁ - h)..c₂,∫ q in (0:ℝ)..1,deriv (f q) τ^2) ≤ I) :
  (∫ s in c₁..c₂,∫ q in (0:ℝ)..1,dQ h f q s^2) ≤ I := by
 have hsub_all : Icc (c₁ - h) c₂ ⊆ Ioo a b := fun τ hτ=>⟨lLl hc1 hτ.1,lLt hτ.2 hc2⟩
 let φ (τ : ℝ) : ℝ := ∫ q in (0:ℝ)..1,deriv (f q) τ^2
 have hφ_c : CO φ (Icc (c₁ - h) c₂) :=
  cIQ ((hft_c.mono (pmR hsub_all)).pow 2)
 have hdq_c : CO (uncurry (dQ h f)) (Q1 ×ˢ Icc c₁ c₂) := by
  have c1 : CO (uncurry f) (Q1 ×ˢ Icc c₁ c₂) :=
   hf_c.mono (pmR fun s hs=>hsub_all ⟨by linarith [hs.1],hs.2⟩)
  have c2 : CO (fun p : ℝ × ℝ=>f p.1 (p.2 - h)) (Q1 ×ˢ Icc c₁ c₂) :=
   hf_c.comp (cF.prodMk (cS.sub (cCn (y := h)))).continuousOn
    (fun p hp=>⟨hp.1,hsub_all ⟨show c₁ - h ≤ p.2 - h by linarith [hp.2.1],
     show p.2 - h ≤ c₂ by linarith [hp.2.2]⟩⟩)
  exact (c1.sub c2).div_const h
 have hslice : ∀ s ∈ Icc c₁ c₂,(∫ q in (0:ℝ)..1,dQ h f q s^2) ≤ (1 / h)*∫ r in (0:ℝ)..h,φ (s - r) := by
  intro s hs
  have hsub_s : Icc (s - h) s ⊆ Ioo a b := fun τ hτ=>hsub_all ⟨by linarith [hs.1,hτ.1],by linarith [hs.2,hτ.2]⟩
  have hft_sq_c : CO (uncurry fun q r=>deriv (f q) (s - r)^2) (Q1 ×ˢ Icc 0 h) :=
   (hft_c.comp (cF.prodMk ((cCn (y := s)).sub cS)).continuousOn
    (fun p hp=>⟨hp.1,hsub_s ⟨show s - h ≤ s - p.2 by linarith [hp.2.2],
     show s - p.2 ≤ s by linarith [hp.2.1]⟩⟩)).pow 2
  have hpt : ∀ q ∈ Q1,dQ h f q s^2 ≤ (1 / h)*∫ r in (0:ℝ)..h,deriv (f q) (s - r)^2 := by
   intro q hq
   have cDer : CO (fun τ=>deriv (f q) τ) (Icc (s - h) s) :=
    hft_c.comp (cCn.prodMk cId).continuousOn (fun _ hτ=>⟨hq,hsub_s hτ⟩)
   have hftc : (∫ τ in (s - h)..s,deriv (f q) τ)=f q s - f q (s - h) :=
    ftcI (by linarith) (((hf_t q hq).continuousOn).mono hsub_s)
     (fun τ hτ=>(((hf_t q hq).contDiffAt (ioO.mem_nhds (hsub_s (iicC hτ)))).differentiableAt (by norm_num)).hasDerivAt)
     (cDer.intervalIntegrable_of_Icc (by linarith))
   have hcs : (∫ τ in (s - h)..s,deriv (f q) τ)^2 ≤ h*∫ τ in (s - h)..s,deriv (f q) τ^2 := by
    have h0 := sqIL (by linarith : s - h ≤ s) cDer
    have heq : s - (s - h)=h := by ring
    rwa [heq] at h0
   have hch : (∫ r in (0:ℝ)..h,deriv (f q) (s - r)^2)=∫ τ in (s - h)..s,deriv (f q) τ^2 := by
    simpa using iCsl (fun τ=>deriv (f q) τ^2) s (a := (0:ℝ)) (b := h)
   rw [hch];dsimp only [dQ]
   have h1 : ((f q s - f q (s - h)) / h)^2=(f q s - f q (s - h))^2 / h^2 := by ring
   rw [h1,← hftc,div_le_iff₀ (sqP hh)]
   have h2 : (1 / h)*(∫ τ in (s - h)..s,deriv (f q) τ^2)*h^2 =
     h*∫ τ in (s - h)..s,deriv (f q) τ^2 := by field_simp [hh.ne']
   linarith
  have cLHS : CO (fun q=>dQ h f q s^2) Q1 :=
   ((slQ hdq_c (hs))).pow 2
  have cRHS : CO (fun q=>(1 / h)*∫ r in (0:ℝ)..h,deriv (f q) (s - r)^2) Q1 :=
   coC.mul (cIip z1 hh.le hft_sq_c)
  have hmono := iMo z1
   (ii1 cLHS)
   (ii1 cRHS) hpt
  rwa [iCm,
   iiSw z1 hh.le hft_sq_c] at hmono
 have hφ_sr_c : CO (uncurry fun s r=>φ (s - r)) (Icc c₁ c₂ ×ˢ Icc 0 h) :=
  hφ_c.comp (coF1.sub coS1) fun p hp =>
   ⟨by linarith [hp.1.1,hp.2.2],by linarith [hp.1.2,hp.2.1]⟩
 have cLHS_s : CO (fun s=>∫ q in (0:ℝ)..1,dQ h f q s^2) (Icc c₁ c₂) :=
  cIQ (hdq_c.pow 2)
 have cRHS_s : CO (fun s=>(1 / h)*∫ r in (0:ℝ)..h,φ (s - r)) (Icc c₁ c₂) :=
  coC.mul (cIip hc12 hh.le hφ_sr_c)
 have hmono_s := iMo hc12
  (cLHS_s.intervalIntegrable_of_Icc hc12)
  (cRHS_s.intervalIntegrable_of_Icc hc12) hslice
 rw [iCm,iiSw hc12 hh.le hφ_sr_c] at hmono_s
 have hr_bd : ∀ r ∈ Icc 0 h,(∫ s in c₁..c₂,φ (s - r)) ≤ I := by
  intro r hr
  have hch : (∫ s in c₁..c₂,φ (s - r))=∫ τ in (c₁ - r)..(c₂ - r),φ τ :=
   intervalIntegral.integral_comp_sub_right φ r
  rw [hch]
  have hφ_int : IntervalIntegrable φ volume (c₁ - h) c₂ :=
   hφ_c.intervalIntegrable_of_Icc (by linarith)
  have hle1 : c₁ - h ≤ c₁ - r := by linarith [hr.2]
  have hle2 : c₁ - r ≤ c₂ - r := by linarith
  have hle3 : c₂ - r ≤ c₂ := by linarith [hr.1]
  have hm1 : c₁ - r ∈ uIcc (c₁ - h) c₂ := by rw [uOl (by linarith)];exact ⟨hle1,hle2.trans hle3⟩
  have hm2 : c₂ - r ∈ uIcc (c₁ - h) c₂ := by rw [uOl (by linarith)];exact ⟨hle1.trans hle2,hle3⟩
  have hsp1 := iAa
   (hφ_int.mono_set (uSu lMu hm1))
   (hφ_int.mono_set (uSu hm1 hm2))
  have hsp2 := iAa
   (hφ_int.mono_set (uSu lMu hm2))
   (hφ_int.mono_set (uSu hm2 rMu))
  have hnn1 : 0 ≤ ∫ τ in (c₁ - h)..(c₁ - r),φ τ :=
   iNn hle1 fun τ _ =>
    iNn z1 fun _ _=>sqN _
  have hnn2 : 0 ≤ ∫ τ in (c₂ - r)..c₂,φ τ :=
   iNn hle3 fun τ _ =>
    iNn z1 fun _ _=>sqN _
  linarith
 have cOut : CO (fun r=>∫ s in c₁..c₂,φ (s - r)) (Icc 0 h) := by
  have hswap_c : CO (uncurry fun r s=>φ (s - r)) (Icc 0 h ×ˢ Icc c₁ c₂) :=
   hφ_c.comp (coS1.sub coF1) fun p hp =>
    ⟨by linarith [hp.2.1,hp.1.2],by linarith [hp.2.2,hp.1.1]⟩
  exact cIip hh.le hc12 hswap_c
 have hout := iMo hh.le (cOut.intervalIntegrable_of_Icc hh.le)
  iiC hr_bd
 simp only [iCt,sEm,sZ] at hout
 have hmul := mNl hout (show 0 ≤ 1 / h by positivity)
 calc (∫ s in c₁..c₂,∫ q in (0:ℝ)..1,dQ h f q s^2)
       ≤ (1 / h)*∫ r in (0:ℝ)..h,∫ s in c₁..c₂,φ (s - r) := hmono_s
      _ ≤ (1 / h)*(h*I) := hmul
      _ = I := by field_simp [hh.ne']
theorem adld {f : ℝ → ℝ → ℝ} {q t d δ M : ℝ} (hδ : 0 < δ)
  (hd : HasDerivAt (f q) d t) (hbd : ∀ h ∈ Ioo 0 δ,|dQ h f q t| ≤ M) :
  |d| ≤ M := by
 have hslope : Tendsto (fun s=>(s - t)⁻¹*(f q s - f q t)) (𝓝[≠] t) (𝓝 d) :=
  (hasDerivAt_iff_tendsto_slope.mp hd).congr fun s=>by simp [slope_def_field,div_eq_inv_mul]
 have hsub : Tendsto (fun h : ℝ=>t - h) (𝓝[>] 0) (𝓝[≠] t) := by
  refine tNw _ ?_ ?_
  · have h0 : Tendsto (fun h : ℝ=>h) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nWl
    simpa using (tCn (x := t)).sub h0
  · filter_upwards [smN] with h hh
    have hh0 : 0 < h := hh
    simp only [mem_compl_iff,mem_singleton_iff]
    linarith
 have hlim : Tendsto (fun h=>dQ h f q t) (𝓝[>] 0) (𝓝 d) := by
  refine (hslope.comp hsub).congr' ?_
  filter_upwards [smN] with h hh
  have hh0 : 0 < h := hh
  dsimp only [Function.comp_apply,dQ]
  have hne : h ≠ 0 := hh0.ne'
  have hne' : t - h - t ≠ 0 := by linarith
  field_simp [hne,hne'];ring
 have habs := coAbs.continuousAt.tendsto.comp hlim
 exact lOt habs (by filter_upwards [iMn hδ] with h hh;exact hbd h hh)
private theorem lcp {a₀ S : ℝ} {u A G : ℝ → ℝ → ℝ}
  (hu : C21_1D (Ioo a₀ S) (Ico a₀ S) u) (hA : C21_1D (Ioo a₀ S) (Ico a₀ S) A)
  (hGc : CO (uncurry G) (Q1 ×ˢ Ioo a₀ S))
  (heq : ∀ q ∈ Ico (0:ℝ) 1,∀ s ∈ Ioo a₀ S,
   deriv (u q) s=L1 (u · s) q - 4*q*d1 (u · s) q*d1 (A · s) q - u q s*L1 (A · s) q - G q s) :
  ∀ s ∈ Ioo a₀ S,∀ q ∈ Q1,
   deriv (u q) s=L1 (u · s) q - 4*q*d1 (u · s) q*d1 (A · s) q - u q s*L1 (A · s) q - G q s := by
 intro s hs q hq
 have cl : closure (Ico (0:ℝ) 1)=Q1 := closure_Ico (by norm_num : (0:ℝ) ≠ 1)
 have cL : CO (fun x=>deriv (u x) s) Q1 :=
  (slQ hu.2.2.2.2.2 (hs))
 have cU : CO (u · s) Q1 := (hu.2.1 s hs).continuousOn
 have cU1 : CO (d1 (u · s)) Q1 :=
  (slQ hu.2.2.1 (hs))
 have cU2 : CO (d2 (u · s)) Q1 :=
  (slQ hu.2.2.2.1 (hs))
 have cA1 : CO (d1 (A · s)) Q1 :=
  (slQ hA.2.2.1 (hs))
 have cA2 : CO (d2 (A · s)) Q1 :=
  (slQ hA.2.2.2.1 (hs))
 have cGs : CO (G · s) Q1 :=
  (slQ hGc (hs))
 have cR : CO (fun x=>L1 (u · s) x - 4*x*d1 (u · s) x*d1 (A · s) x -
   u x s*L1 (A · s) x - G x s) Q1 :=
  (((coC.mul ((coI.mul cU2).add cU1)).sub
   (((coC.mul coI).mul cU1).mul cA1)).sub
   (cU.mul (coC.mul ((coI.mul cA2).add cA1)))).sub cGs
 exact eoCl (fun x hx=>heq x hx s hs) cL cR iCco cl.ge hq
private theorem lcs1 {a₀ δ S T : ℝ} (hδ : 0 < δ) (hST : S ≤ T) (hS : a₀+4*δ < S)
  {u A F G : ℝ → ℝ → ℝ}
  (hu : C21_1D (Ioo a₀ S) (Ico a₀ S) u) (hu_bc : ∀ s ∈ Ioo a₀ S,d1 (u · s) 1=0)
  (hA : C21_1D (Ioo a₀ S) (Ico a₀ S) A) (hA_bc : ∀ s ∈ Ioo a₀ S,d1 (A · s) 1=0)
  (hFc : CO (uncurry F) (Q1 ×ˢ Ioo a₀ S)) (hF_bc : ∀ s ∈ Ioo a₀ S,F 1 s=0)
  (hFG : ∀ s ∈ Ioo a₀ S,∀ q ∈ Qo,HasDerivAt (fun x=>4*x*F x s) (G q s) q)
  (heq_Q1 : ∀ s ∈ Ioo a₀ S,∀ q ∈ Q1,
   deriv (u q) s=L1 (u · s) q - 4*q*d1 (u · s) q*d1 (A · s) q - u q s*L1 (A · s) q - G q s)
  {M_A1 M_F I_u0 : ℝ} (_hMA1 : 0 ≤ M_A1) (_hMF : 0 ≤ M_F) (hIu0 : 0 ≤ I_u0)
  (hAbd1 : ∀ s ∈ Ioo a₀ S,∀ q ∈ Q1,√q*|d1 (A · s) q| ≤ M_A1)
  (hFbd : ∀ s ∈ Ioo a₀ S,√(∫ q in (0:ℝ)..1,4*q*F q s^2) ≤ M_F)
  (hu_int0 : (∫ s in a₀..(a₀+δ),∫ q in (0:ℝ)..1,u q s^2) ≤ I_u0) :
  let K_u0 := (I_u0 / δ+2*M_F^2*(T - a₀))*exp (8*M_A1^2*(T - a₀))
  let K_u1 := I_u0 / δ+(8*M_A1^2*K_u0+2*M_F^2)*(T - a₀)
  (∀ s ∈ Ico (a₀+δ) S,(∫ q in (0:ℝ)..1,u q s^2) ≤ K_u0) ∧
  (∀ b ∈ Ico (a₀+δ) S,(∫ s in (a₀+δ)..b,∫ q in (0:ℝ)..1,4*q*d1 (u · s) q^2) ≤ K_u1) := by
 intro K_u0 K_u1
 have hTa0 : 0 < T - a₀ := by linarith
 have hKu0_nn : 0 ≤ K_u0 := by dsimp [K_u0];positivity
 let E2 (s : ℝ) : ℝ := ∫ q in (0:ℝ)..1,u q s^2
 have hE2_c : CO E2 (Ico a₀ S) := by
  have csq : CO (uncurry fun q τ=>u q τ^2) (Q1 ×ˢ Ico a₀ S) := hu.1.pow 2
  exact cIQ csq
 have hE2_d : ∀ s ∈ Ioo a₀ S,
   HasDerivAt E2 (∫ q in (0:ℝ)..1,2*u q s*deriv (u q) s) s ∧
   (∫ q in (0:ℝ)..1,2*u q s*deriv (u q) s)+(∫ q in (0:ℝ)..1,4*q*d1 (u · s) q^2) ≤
    8*M_A1^2*E2 s+2*M_F^2 := by
  intro s hs
  have hder : HasDerivAt E2 (∫ q in (0:ℝ)..1,2*u q s*deriv (u q) s) s := by
   have csq : CO (uncurry fun q τ=>u q τ^2) (Q1 ×ˢ Ioo a₀ S) :=
    (hu.1.mono (pmR iicS)).pow 2
   have hcdsq : ∀ q ∈ Q1,CD ℝ 1 (fun τ=>u q τ^2) (Ioo a₀ S) :=
    fun q hq=>(hu.2.2.2.2.1 q hq).pow 2
   have hder_eq : ∀ q ∈ Q1,∀ τ ∈ Ioo a₀ S,deriv (fun r=>u q r^2) τ=2*u q τ*deriv (u q) τ := by
    intro q hq τ hτ
    have hdu : HasDerivAt (u q) (deriv (u q) τ) τ :=
     (((hu.2.2.2.2.1 q hq).contDiffAt (ioO.mem_nhds hτ)).differentiableAt (by norm_num)).hasDerivAt
    exact ((hdu.pow 2).congr_deriv (by ring)).deriv
   have cdsq : CO (fun p : ℝ × ℝ=>deriv (fun r=>u p.1 r^2) p.2) (Q1 ×ˢ Ioo a₀ S) := by
    have c0 : CO (fun p : ℝ × ℝ=>2*u p.1 p.2*deriv (u p.1) p.2) (Q1 ×ˢ Ioo a₀ S) :=
     (coC.mul (hu.1.mono (pmR iicS))).mul hu.2.2.2.2.2
    exact c0.congr fun p hp=>hder_eq p.1 hp.1 p.2 hp.2
   have h0 := iHd ioO hs csq hcdsq cdsq
   refine h0.congr_deriv ?_
   refine iCg fun q hq=>?_
   have hqQ : q ∈ Q1 := by simpa [Q1,uOl z1] using hq
   exact hder_eq q hqQ s hs
  refine ⟨hder,?_⟩
  have cU : CO (u · s) Q1 := (hu.2.1 s hs).continuousOn
  have cU1 : CO (d1 (u · s)) Q1 :=
   (slQ hu.2.2.1 (hs))
  have cA1 : CO (d1 (A · s)) Q1 :=
   (slQ hA.2.2.1 (hs))
  have cFs : CO (F · s) Q1 :=
   (slQ hFc (hs))
  have cUt : CO (fun q=>deriv (u q) s) Q1 :=
   (slQ hu.2.2.2.2.2 (hs))
  have hU1cd : CD ℝ 1 (d1 (u · s)) Q1 :=
   (hu.2.1 s hs).derivWithin (udQ) (by norm_num)
  have hA1cd : CD ℝ 1 (d1 (A · s)) Q1 :=
   (hA.2.1 s hs).derivWithin (udQ) (by norm_num)
  let flux (q : ℝ) : ℝ := 4*q*(d1 (u · s) q - u q s*d1 (A · s) q - F q s)
  have cFlux : CO flux Q1 :=
   (coC.mul coI).mul ((cU1.sub (cU.mul cA1)).sub cFs)
  have hftc : (∫ q in (0:ℝ)..1,(2*d1 (u · s) q*flux q+2*u q s*deriv (u q) s))=0 := by
   have cInt : CO (fun q=>2*d1 (u · s) q*flux q+2*u q s*deriv (u q) s) Q1 :=
    ((coC.mul cU1).mul cFlux).add ((coC.mul cU).mul cUt)
   have h := ftcI z1
    ((coC.mul cU).mul cFlux)
    (fun q hq=>by
     have hdU := hdQ ((hu.2.1 s hs).of_le (by norm_num)) hq
     have hdU1 := hdQ hU1cd hq
     have hdA1 := hdQ hA1cd hq
     have hd4u1 := ((hdI q).const_mul 4).mul hdU1
     have hd4uA := (((hdI q).const_mul 4).mul hdU).mul hdA1
     have hd4F := hFG s hs q hq
     have hdFlux : HasDerivAt flux (deriv (u q) s) q := by
      have heqf : flux=fun x=>4*x*d1 (u · s) x - 4*x*u x s*d1 (A · s) x - 4*x*F x s := by
       ext x;dsimp only [flux];ring
      rw [heqf]
      refine ((hd4u1.sub hd4uA).sub hd4F).congr_deriv ?_
      rw [heq_Q1 s hs q ⟨hq.1.le,hq.2.le⟩]
      simp only [pMa,id_eq,L1,d2,d1];ring
     exact ((hdU.const_mul 2).mul hdFlux).congr_deriv (by ring))
    (ii1 cInt)
   have hf1 : flux 1=0 := by dsimp only [flux];rw [hu_bc s hs,hA_bc s hs,hF_bc s hs];ring
   have hf0 : flux 0=0 := by dsimp only [flux];ring
   simpa [pMa,hf1,hf0] using h
  have hsp : (∫ q in (0:ℝ)..1,(2*d1 (u · s) q*flux q+2*u q s*deriv (u q) s)) =
    (∫ q in (0:ℝ)..1,2*d1 (u · s) q*flux q)+∫ q in (0:ℝ)..1,2*u q s*deriv (u q) s :=
   iAd
    (((coC.mul cU1).mul cFlux).intervalIntegrable_of_Icc z1)
    (((coC.mul cU).mul cUt).intervalIntegrable_of_Icc z1)
  have hibp : (∫ q in (0:ℝ)..1,2*u q s*deriv (u q) s) =
    -(∫ q in (0:ℝ)..1,2*d1 (u · s) q*flux q) := by linarith
  rw [hibp]
  have hpt_bd : ∀ q ∈ Q1,
    -(2*d1 (u · s) q*flux q)+4*q*d1 (u · s) q^2 ≤
     8*M_A1^2*u q s^2+2*(4*q*F q s^2) := by
   intro q hq
   have hA1 : √q*|d1 (A · s) q| ≤ M_A1 := hAbd1 s hs q hq
   have hA1sq : q*d1 (A · s) q^2 ≤ M_A1^2 := by
    have h1 := pL0 (by positivity) hA1 2
    rwa [mP,sqS hq.1,sqA] at h1
   have hqnn : 0 ≤ q := hq.1
   have h1 : 8*q*d1 (u · s) q*(u q s*d1 (A · s) q) ≤
     2*q*d1 (u · s) q^2+8*q*u q s^2*d1 (A · s) q^2 := by
    nlinarith [mL0 hqnn (sqN (d1 (u · s) q - 2*u q s*d1 (A · s) q))]
   have h2 : 8*q*d1 (u · s) q*F q s ≤
     2*q*d1 (u · s) q^2+8*q*F q s^2 := by
    nlinarith [mL0 hqnn (sqN (d1 (u · s) q - 2*F q s))]
   have h3 : 8*q*u q s^2*d1 (A · s) q^2 ≤ 8*M_A1^2*u q s^2 := by
    have := mNl hA1sq (show 0 ≤ 8*u q s^2 by positivity)
    linarith
   dsimp only [flux];linarith
  have c1a : CO (fun q=>-(2*d1 (u · s) q*flux q)) Q1 := ((coC.mul cU1).mul cFlux).neg
  have c1b : CO (fun q=>4*q*d1 (u · s) q^2) Q1 := (coC.mul coI).mul (cU1.pow 2)
  have c2a : CO (fun q=>8*M_A1^2*u q s^2) Q1 := coC.mul (cU.pow 2)
  have c2b : CO (fun q=>2*(4*q*F q s^2)) Q1 :=
   coC.mul ((coC.mul coI).mul (cFs.pow 2))
  have hmono := iMo z1
   ((c1a.add c1b).intervalIntegrable_of_Icc z1)
   ((c2a.add c2b).intervalIntegrable_of_Icc z1) hpt_bd
  simp only [Pi.add_apply] at hmono
  rw [iAd (ii1 c1a)
    (ii1 c1b),
   iNg,
   iAd (ii1 c2a)
    (ii1 c2b),
   iCm,iCm] at hmono
  have hFsq : (∫ q in (0:ℝ)..1,4*q*F q s^2) ≤ M_F^2 := by
   have hnn : 0 ≤ ∫ q in (0:ℝ)..1,4*q*F q s^2 :=
    iNn z1 fun q hq=>by positivity [hq.1]
   have h := pL0 (sNn _) (hFbd s hs) 2
   rwa [sqS hnn] at h
  linarith
 have hsub01 : Icc a₀ (a₀+δ) ⊆ Ico a₀ S := fun s hs=>⟨hs.1,by linarith [hs.2]⟩
 obtain ⟨t₁,ht₁,hE2_t1⟩ := elAv (by linarith : a₀ < a₀+δ) (hE2_c.mono hsub01) hu_int0
 rw [add_sub_cancel_left] at hE2_t1
 have hE2_bd_from : ∀ s ∈ Ico t₁ S,E2 s ≤ K_u0 := by
  intro s hs
  have hsub : Icc t₁ s ⊆ Ico a₀ S := fun τ hτ=>⟨ht₁.1.trans hτ.1,lLt hτ.2 hs.2⟩
  have hg := gCn (K := 2*M_F^2) hs.1 (show 0 ≤ 8*M_A1^2 by positivity) (hE2_c.mono hsub) (fun τ hτ=>by
   have hτI : τ ∈ Ioo a₀ S := ⟨lLt ht₁.1 hτ.1,hτ.2.trans hs.2⟩
   have hnn : 0 ≤ ∫ q in (0:ℝ)..1,4*q*d1 (u · τ) q^2 :=
    iNn z1 fun q hq=>by positivity [hq.1]
   exact ⟨∫ q in (0:ℝ)..1,2*u q τ*deriv (u q) τ,by linarith [(hE2_d τ hτI).2,hnn],(hE2_d τ hτI).1⟩) s ⟨hs.1,le_rfl⟩
  rw [aOn (by positivity : 0 ≤ 2*M_F^2)] at hg
  have hexp : exp (8*M_A1^2*(s - t₁)) ≤ exp (8*M_A1^2*(T - a₀)) :=
   rElE.mpr (mNl (by linarith [ht₁.1,hs.2,hST]) (by positivity))
  have hpre : E2 t₁+2*M_F^2*(s - t₁) ≤ I_u0 / δ+2*M_F^2*(T - a₀) := by
   nlinarith [sqN M_F,ht₁.1,hs.2,hST,hE2_t1]
  exact hg.trans (mLm hpre hexp (eP _).le (by positivity))
 have hE2_bd : ∀ s ∈ Ico (a₀+δ) S,E2 s ≤ K_u0 := fun s hs=>hE2_bd_from s ⟨ht₁.2.trans hs.1,hs.2⟩
 have hDu_int_seg : ∀ a' b,a₀ < a' → t₁ ≤ a' → a' ≤ b → b < S →
   (∫ s in a'..b,∫ q in (0:ℝ)..1,4*q*d1 (u · s) q^2) ≤
    E2 a'+(8*M_A1^2*K_u0+2*M_F^2)*(b - a') := by
  intro a' b ha0 ha't1 ha'b hbS
  have hsubI : Icc a' b ⊆ Ioo a₀ S := fun s hs=>⟨lLl ha0 hs.1,lLt hs.2 hbS⟩
  have cD : CO (fun s=>∫ q in (0:ℝ)..1,4*q*d1 (u · s) q^2) (Icc a' b) :=
   cIQ ((coC.mul coF1).mul
    ((hu.2.2.1.mono (pmR hsubI)).pow 2))
  let Φ (s : ℝ) : ℝ := E2 s+(∫ τ in a'..s,∫ q in (0:ℝ)..1,4*q*d1 (u · τ) q^2) -
   (8*M_A1^2*K_u0+2*M_F^2)*(s - a')
  have hp : CO (fun s=>∫ τ in a'..s,∫ q in (0:ℝ)..1,4*q*d1 (u · τ) q^2) (Icc a' b) := by
   simpa [uOl ha'b] using
    cPi' (μ := volume) (a := a') (b₁ := a') (b₂ := b)
     (cD.intervalIntegrable_of_Icc ha'b) (by simp)
  have hΦ_der : ∀ s ∈ Ioo a' b,
    HasDerivAt Φ ((∫ q in (0:ℝ)..1,2*u q s*deriv (u q) s) +
     (∫ q in (0:ℝ)..1,4*q*d1 (u · s) q^2) - (8*M_A1^2*K_u0+2*M_F^2)) s := by
   intro s hs
   have hsI : s ∈ Ioo a₀ S := hsubI (iicC hs)
   have d1 := (hE2_d s hsI).1
   have d2 := iHdR
    ((cD.intervalIntegrable_of_Icc ha'b).mono_set
     (uSu lMu (by rw [uOl ha'b];exact iicC hs)))
    ((cD.mono iicC).stronglyMeasurableAtFilter ioO s hs)
    (cD.continuousAt (iCn hs.1 hs.2))
   have d3 : HasDerivAt (fun x=>(8*M_A1^2*K_u0+2*M_F^2)*(x - a')) (8*M_A1^2*K_u0+2*M_F^2) s :=
    (((hdI s).sub_const a').const_mul (8*M_A1^2*K_u0+2*M_F^2)).congr_deriv (by simp)
   exact (d1.add d2).sub d3
  have hanti : AntitoneOn Φ (Icc a' b) := by
   apply aoDn (cvI a' b)
    (((hE2_c.mono (hsubI.trans iicS)).add hp).sub
     (coC.mul (coI.sub coC)))
   · intro s hs;rw [inI] at hs
     exact (hΦ_der s hs).differentiableAt.differentiableWithinAt
   · intro s hs;rw [inI] at hs
     change deriv Φ s ≤ 0;rw [(hΦ_der s hs).deriv]
     have hsI := hsubI (iicC hs)
     have hE2s := hE2_bd_from s ⟨ha't1.trans hs.1.le,hsI.2⟩
     nlinarith [sqN M_A1,hE2s,(hE2_d s hsI).2]
  have hba := hanti ⟨le_rfl,ha'b⟩ ⟨ha'b,le_rfl⟩ ha'b
  dsimp only [Φ] at hba
  simp only [iSm,aZ,sS,mZ,sZ] at hba
  have hE2b_nn : 0 ≤ E2 b := iNn z1 fun _ _=>sqN _
  linarith
 have hDu_int : ∀ b ∈ Ico (a₀+δ) S,(∫ s in (a₀+δ)..b,∫ q in (0:ℝ)..1,4*q*d1 (u · s) q^2) ≤ K_u1 := by
  intro b hb
  rcases ht₁.2.eq_or_lt with ht1_eq | ht1_lt
  · have hseg := hDu_int_seg (a₀+δ) b (by linarith) (by linarith) hb.1 hb.2
    rw [ht1_eq] at hE2_t1
    have hba_le : b - (a₀+δ) ≤ T - a₀ := by linarith [hb.2,hST]
    have hmul := mNl hba_le (show 0 ≤ 8*M_A1^2*K_u0+2*M_F^2 by positivity)
    dsimp only [K_u1];linarith
  · have hlim : Tendsto (fun a'=>E2 a'+(8*M_A1^2*K_u0+2*M_F^2)*(b - a'))
      (𝓝[>] t₁) (𝓝 (E2 t₁+(8*M_A1^2*K_u0+2*M_F^2)*(b - t₁))) := by
     have hmem : ∀ᶠ a' in 𝓝[>] t₁,a' ∈ Ico a₀ S := by
      filter_upwards [iMn ht1_lt] with a' ha'
      exact ⟨ht₁.1.trans ha'.1.le,by linarith [ha'.2]⟩
     have h1 : Tendsto E2 (𝓝[>] t₁) (𝓝 (E2 t₁)) :=
      (hE2_c t₁ (hsub01 ht₁)).tendsto.comp
       (tNw _ (tendsto_id.mono_left nWl) hmem)
     have h2 : Tendsto (fun a'=>(8*M_A1^2*K_u0+2*M_F^2)*(b - a'))
       (𝓝[>] t₁) (𝓝 ((8*M_A1^2*K_u0+2*M_F^2)*(b - t₁))) :=
      ((cCn.mul (cCn.sub cId)).continuousAt.tendsto).mono_left nWl
     exact h1.add h2
    have hle_lim : (∫ s in (a₀+δ)..b,∫ q in (0:ℝ)..1,4*q*d1 (u · s) q^2) ≤
      E2 t₁+(8*M_A1^2*K_u0+2*M_F^2)*(b - t₁) := by
     refine ge_of_tendsto hlim ?_
     filter_upwards [iMn ht1_lt] with a' ha'
     have ha'b : a' ≤ b := ha'.2.le.trans hb.1
     have hsubI : Icc a' b ⊆ Ioo a₀ S := fun s hs=>⟨lLt ht₁.1 (lLl ha'.1 hs.1),lLt hs.2 hb.2⟩
     have cD : CO (fun s=>∫ q in (0:ℝ)..1,4*q*d1 (u · s) q^2) (Icc a' b) :=
      cIQ ((coC.mul coF1).mul
       ((hu.2.2.1.mono (pmR hsubI)).pow 2))
     have hmem : a₀+δ ∈ uIcc a' b := by rw [uOl ha'b];exact ⟨ha'.2.le,hb.1⟩
     have hsp := iAa
      ((cD.intervalIntegrable_of_Icc ha'b).mono_set (uSu lMu hmem))
      ((cD.intervalIntegrable_of_Icc ha'b).mono_set (uSu hmem rMu))
     have hnn : 0 ≤ ∫ s in a'..(a₀+δ),∫ q in (0:ℝ)..1,4*q*d1 (u · s) q^2 :=
      iNn ha'.2.le fun s _ =>
       iNn z1 fun q hq=>by positivity [hq.1]
     have hseg := hDu_int_seg a' b (lLt ht₁.1 ha'.1) ha'.1.le ha'b hb.2
     linarith
    have hbt1 : b - t₁ ≤ T - a₀ := by linarith [ht₁.1,hb.2,hST]
    have hmul := mNl hbt1 (show 0 ≤ 8*M_A1^2*K_u0+2*M_F^2 by positivity)
    dsimp only [K_u1];linarith
 exact ⟨hE2_bd,hDu_int⟩
private theorem lcs2 {a₀ δ S T : ℝ} (hδ : 0 < δ) (hST : S ≤ T) (hS : a₀+4*δ < S)
  {u A G : ℝ → ℝ → ℝ}
  (hu : C21_1D (Ioo a₀ S) (Ico a₀ S) u) (hu_bc : ∀ s ∈ Ioo a₀ S,d1 (u · s) 1=0)
  (hA : C21_1D (Ioo a₀ S) (Ico a₀ S) A)
  (hGc : CO (uncurry G) (Q1 ×ˢ Ioo a₀ S))
  (heq_Q1 : ∀ s ∈ Ioo a₀ S,∀ q ∈ Q1,
   deriv (u q) s=L1 (u · s) q - 4*q*d1 (u · s) q*d1 (A · s) q - u q s*L1 (A · s) q - G q s)
  {M_A1 M_A2 M_G K_u0 K_u1 : ℝ}
  (_hMA1 : 0 ≤ M_A1) (_hMA2 : 0 ≤ M_A2) (_hMG : 0 ≤ M_G) (hKu0_nn : 0 ≤ K_u0) (hKu1_nn : 0 ≤ K_u1)
  (hAbd : ∀ s ∈ Ioo a₀ S,∀ q ∈ Q1,√q*|d1 (A · s) q| ≤ M_A1 ∧ |L1 (A · s) q| ≤ M_A2)
  (hGbd : ∀ s ∈ Ioo a₀ S,√(∫ q in (0:ℝ)..1,G q s^2) ≤ M_G)
  (hE2_bd : ∀ s ∈ Ico (a₀+δ) S,(∫ q in (0:ℝ)..1,u q s^2) ≤ K_u0)
  (hDu_int : ∀ b ∈ Ico (a₀+δ) S,(∫ s in (a₀+δ)..b,∫ q in (0:ℝ)..1,4*q*d1 (u · s) q^2) ≤ K_u1) :
  let K_R0 := (3 / 2)*(M_A2^2*K_u0+M_G^2)
  let K_Du := (K_u1 / (2*δ)+K_R0*(T - a₀))*exp (12*M_A1^2*(T - a₀))
  let K_ut2 := 2*(K_u1 / (2*δ)+(12*M_A1^2*K_Du+K_R0)*(T - a₀))
  (∀ s ∈ Ico (a₀+δ) S,
   (∫ q in (0:ℝ)..1,(-(4*q*d1 (u · s) q*d1 (A · s) q+u q s*L1 (A · s) q+G q s))^2) ≤
    24*M_A1^2*((1 / 2)*∫ q in (0:ℝ)..1,4*q*d1 (u · s) q^2)+2*K_R0) ∧
  (∀ s ∈ Ico (a₀+2*δ) S,(1 / 2)*∫ q in (0:ℝ)..1,4*q*d1 (u · s) q^2 ≤ K_Du) ∧
  (∀ b ∈ Ico (a₀+2*δ) S,(∫ s in (a₀+2*δ)..b,∫ q in (0:ℝ)..1,deriv (u q) s^2) ≤ K_ut2) := by
 intro K_R0 K_Du K_ut2
 have hTa0 : 0 < T - a₀ := by linarith
 have hKR0_nn : 0 ≤ K_R0 := by dsimp [K_R0];positivity
 have hKDu_nn : 0 ≤ K_Du := by dsimp [K_Du];positivity
 let Du (s : ℝ) : ℝ := (1 / 2)*∫ q in (0:ℝ)..1,4*q*d1 (u · s) q^2
 have hDu_c : CO Du (Ioo a₀ S) := by
  have c4q : CO (uncurry fun q s=>4*q*d1 (u · s) q^2) (Q1 ×ˢ Ioo a₀ S) :=
   (coC.mul coF1).mul (hu.2.2.1.pow 2)
  exact coC.mul (cIQ c4q)
 let R (q s : ℝ) : ℝ := -(4*q*d1 (u · s) q*d1 (A · s) q+u q s*L1 (A · s) q+G q s)
 have hR_L2 : ∀ s ∈ Ico (a₀+δ) S,
   (∫ q in (0:ℝ)..1,R q s^2) ≤ 24*M_A1^2*Du s+2*K_R0 := by
  intro s hs
  have hsI : s ∈ Ioo a₀ S := ⟨by linarith [hs.1],hs.2⟩
  have cU : CO (u · s) Q1 := (hu.2.1 s hsI).continuousOn
  have cU1 : CO (d1 (u · s)) Q1 :=
   (slQ hu.2.2.1 (hsI))
  have cA1 : CO (d1 (A · s)) Q1 :=
   (slQ hA.2.2.1 (hsI))
  have cA2 : CO (d2 (A · s)) Q1 :=
   (slQ hA.2.2.2.1 (hsI))
  have cLapA : CO (L1 (A · s)) Q1 :=
   coC.mul ((coI.mul cA2).add cA1)
  have cGs : CO (G · s) Q1 :=
   (slQ hGc (hsI))
  have cR : CO (R · s) Q1 :=
   ((((coC.mul coI).mul cU1).mul cA1).add (cU.mul cLapA)).add cGs |>.neg
  have hpt : ∀ q ∈ Q1,R q s^2 ≤ 12*M_A1^2*(4*q*d1 (u · s) q^2) +
    3*M_A2^2*u q s^2+3*G q s^2 := by
   intro q hq
   have hA1 : √q*|d1 (A · s) q| ≤ M_A1 := (hAbd s hsI q hq).1
   have hA2 : |L1 (A · s) q| ≤ M_A2 := (hAbd s hsI q hq).2
   have hA1sq : q*d1 (A · s) q^2 ≤ M_A1^2 := by
    have h := pL0 (by positivity) hA1 2
    rwa [mP,sqS hq.1,sqA] at h
   have hA2sq : L1 (A · s) q^2 ≤ M_A2^2 := by
    have h := pL0 (aNn _) hA2 2;rwa [sqA] at h
   have h3 : (4*q*d1 (u · s) q*d1 (A · s) q+u q s*L1 (A · s) q+G q s)^2 ≤
     3*(4*q*d1 (u · s) q*d1 (A · s) q)^2+3*(u q s*L1 (A · s) q)^2+3*G q s^2 := by
    nlinarith [sqN (4*q*d1 (u · s) q*d1 (A · s) q - u q s*L1 (A · s) q),
     sqN (4*q*d1 (u · s) q*d1 (A · s) q - G q s),
     sqN (u q s*L1 (A · s) q - G q s)]
   have ht1 : 3*(4*q*d1 (u · s) q*d1 (A · s) q)^2 ≤ 12*M_A1^2*(4*q*d1 (u · s) q^2) := by
    have := mNl hA1sq (show 0 ≤ 48*q*d1 (u · s) q^2 by positivity [hq.1])
    linarith
   have ht2 : 3*(u q s*L1 (A · s) q)^2 ≤ 3*M_A2^2*u q s^2 := by
    have := mNl hA2sq (show 0 ≤ 3*u q s^2 by positivity)
    linarith
   dsimp only [R];nlinarith
  have c1 : CO (fun q=>12*M_A1^2*(4*q*d1 (u · s) q^2)) Q1 :=
   coC.mul ((coC.mul coI).mul (cU1.pow 2))
  have c2 : CO (fun q=>3*M_A2^2*u q s^2) Q1 :=
   coC.mul (cU.pow 2)
  have c3 : CO (fun q=>3*G q s^2) Q1 :=
   coC.mul (cGs.pow 2)
  have cRHS : CO (fun q=>12*M_A1^2*(4*q*d1 (u · s) q^2) +
    3*M_A2^2*u q s^2+3*G q s^2) Q1 := (c1.add c2).add c3
  have hmono := iMo z1
   ((cR.pow 2).intervalIntegrable_of_Icc z1)
   (ii1 cRHS) hpt
  simp only [Pi.pow_apply] at hmono
  have i1 := (ii1 c1)
  have i2 := (ii1 c2)
  have i3 := (ii1 c3)
  rw [iAd (i1.add i2) i3,iAd i1 i2,
   iCm,iCm,iCm] at hmono
  have hGsq : (∫ q in (0:ℝ)..1,G q s^2) ≤ M_G^2 := by
   have hnn : 0 ≤ ∫ q in (0:ℝ)..1,G q s^2 :=
    iNn z1 fun _ _=>sqN _
   have h := pL0 (sNn _) (hGbd s hsI) 2
   rwa [sqS hnn] at h
  have hE2s := hE2_bd s hs
  dsimp only [Du,K_R0] at *
  nlinarith [sqN M_A2]
 have hDu_rate : ∀ s ∈ Ico (a₀+δ) S,
   HasDerivAt Du (-(∫ q in (0:ℝ)..1,deriv (u q) s*L1 (u · s) q)) s ∧
   (-(∫ q in (0:ℝ)..1,deriv (u q) s*L1 (u · s) q))+(1 / 2)*(∫ q in (0:ℝ)..1,deriv (u q) s^2) ≤
    12*M_A1^2*Du s+K_R0 := by
  intro s hs
  have hsI : s ∈ Ioo a₀ S := ⟨by linarith [hs.1],hs.2⟩
  refine ⟨dHdI hsI hu hu_bc,?_⟩
  have cUt : CO (fun q=>deriv (u q) s) Q1 :=
   (slQ hu.2.2.2.2.2 (hsI))
  have cU1 : CO (d1 (u · s)) Q1 :=
   (slQ hu.2.2.1 (hsI))
  have cU2 : CO (d2 (u · s)) Q1 :=
   (slQ hu.2.2.2.1 (hsI))
  have cLapU : CO (L1 (u · s)) Q1 :=
   coC.mul ((coI.mul cU2).add cU1)
  have cR : CO (R · s) Q1 := by
   have cU : CO (u · s) Q1 := (hu.2.1 s hsI).continuousOn
   have cA1 : CO (d1 (A · s)) Q1 :=
    (slQ hA.2.2.1 (hsI))
   have cA2 : CO (d2 (A · s)) Q1 :=
    (slQ hA.2.2.2.1 (hsI))
   have cLapA : CO (L1 (A · s)) Q1 :=
    coC.mul ((coI.mul cA2).add cA1)
   have cGs : CO (G · s) Q1 :=
    (slQ hGc (hsI))
   exact ((((coC.mul coI).mul cU1).mul cA1).add (cU.mul cLapA)).add cGs |>.neg
  have hpt : ∀ q ∈ Q1,-(deriv (u q) s*L1 (u · s) q)+(1 / 2)*deriv (u q) s^2 ≤ (1 / 2)*R q s^2 := by
   intro q hq
   have hlap : L1 (u · s) q=deriv (u q) s - R q s := by
    dsimp only [R];linarith [heq_Q1 s hsI q hq]
   rw [hlap]
   nlinarith [sqN (deriv (u q) s - R q s)]
  have c1 : CO (fun q=>-(deriv (u q) s*L1 (u · s) q)) Q1 := (cUt.mul cLapU).neg
  have c2 : CO (fun q=>(1 / 2)*deriv (u q) s^2) Q1 := coC.mul (cUt.pow 2)
  have cLHS : CO (fun q=>-(deriv (u q) s*L1 (u · s) q)+(1 / 2)*deriv (u q) s^2) Q1 := c1.add c2
  have cRHS : CO (fun q=>(1 / 2)*R q s^2) Q1 := coC.mul (cR.pow 2)
  have hmono := iMo z1
   (ii1 cLHS)
   (ii1 cRHS) hpt
  rw [iAd (ii1 c1)
    (ii1 c2),
   iNg,iCm,iCm] at hmono
  linarith [hR_L2 s hs]
 have hsub12 : Icc (a₀+δ) (a₀+2*δ) ⊆ Ioo a₀ S := fun s hs=>⟨by linarith [hs.1],by linarith [hs.2]⟩
 have hDu_int12 : (∫ s in (a₀+δ)..(a₀+2*δ),Du s) ≤ K_u1 / 2 := by
  have h := hDu_int (a₀+2*δ) ⟨by linarith,by linarith⟩
  dsimp only [Du];rw [iCm];linarith
 obtain ⟨t₂,ht₂,hDu_t2⟩ := elAv (by linarith : a₀+δ < a₀+2*δ)
  (hDu_c.mono hsub12) hDu_int12
 have hDu_t2' : Du t₂ ≤ K_u1 / (2*δ) := by
  have h1 : (a₀+2*δ) - (a₀+δ)=δ := by ring
  rw [h1] at hDu_t2
  have h2 : K_u1 / 2 / δ=K_u1 / (2*δ) := by ring
  linarith
 have hDu_bd_from : ∀ s ∈ Ico t₂ S,Du s ≤ K_Du := by
  intro s hs
  have hsub : Icc t₂ s ⊆ Ioo a₀ S := fun τ hτ=>⟨by linarith [ht₂.1,hτ.1],lLt hτ.2 hs.2⟩
  have hg := gCn (K := K_R0) hs.1 (show 0 ≤ 12*M_A1^2 by positivity) (hDu_c.mono hsub) (fun τ hτ=>by
   have hτI : τ ∈ Ico (a₀+δ) S := ⟨ht₂.1.trans hτ.1.le,hτ.2.trans hs.2⟩
   have hnn : 0 ≤ (1 / 2)*∫ q in (0:ℝ)..1,deriv (u q) τ^2 :=
    mL0 (by norm_num) (iNn z1 fun _ _=>sqN _)
   exact ⟨-(∫ q in (0:ℝ)..1,deriv (u q) τ*L1 (u · τ) q),by linarith [(hDu_rate τ hτI).2,hnn],(hDu_rate τ hτI).1⟩) s ⟨hs.1,le_rfl⟩
  rw [aOn hKR0_nn] at hg
  have hexp : exp (12*M_A1^2*(s - t₂)) ≤ exp (12*M_A1^2*(T - a₀)) :=
   rElE.mpr (mNl (by linarith [ht₂.1,hs.2,hST]) (by positivity))
  have hpre : Du t₂+K_R0*(s - t₂) ≤ K_u1 / (2*δ)+K_R0*(T - a₀) := by
   nlinarith [ht₂.1,hs.2,hST,hDu_t2',hKR0_nn]
  exact hg.trans (mLm hpre hexp (eP _).le (by positivity))
 have hDu_bd : ∀ s ∈ Ico (a₀+2*δ) S,Du s ≤ K_Du := fun s hs=>hDu_bd_from s ⟨ht₂.2.trans hs.1,hs.2⟩
 have hut2_bd : ∀ b ∈ Ico (a₀+2*δ) S,(∫ s in (a₀+2*δ)..b,∫ q in (0:ℝ)..1,deriv (u q) s^2) ≤ K_ut2 := by
  intro b hb
  have ht2b : t₂ ≤ b := ht₂.2.trans hb.1
  have hsub : Icc t₂ b ⊆ Ioo a₀ S := fun τ hτ=>⟨by linarith [ht₂.1,hτ.1],lLt hτ.2 hb.2⟩
  have cUt2 : CO (fun s=>∫ q in (0:ℝ)..1,deriv (u q) s^2) (Icc t₂ b) :=
   cIQ ((hu.2.2.2.2.2.mono (pmR hsub)).pow 2)
  let Ψ (s : ℝ) : ℝ := Du s+(1 / 2)*(∫ τ in t₂..s,∫ q in (0:ℝ)..1,deriv (u q) τ^2) -
   (12*M_A1^2*K_Du+K_R0)*(s - t₂)
  have hp : CO (fun s=>(1 / 2)*∫ τ in t₂..s,∫ q in (0:ℝ)..1,deriv (u q) τ^2) (Icc t₂ b) := by
   refine coC.mul ?_
   simpa [uOl ht2b] using
    cPi' (μ := volume) (a := t₂) (b₁ := t₂) (b₂ := b)
     (cUt2.intervalIntegrable_of_Icc ht2b) (by simp)
  have hΨ_der : ∀ s ∈ Ioo t₂ b,
    HasDerivAt Ψ (-(∫ q in (0:ℝ)..1,deriv (u q) s*L1 (u · s) q) +
     (1 / 2)*(∫ q in (0:ℝ)..1,deriv (u q) s^2) - (12*M_A1^2*K_Du+K_R0)) s := by
   intro s hs
   have d1 := (hDu_rate s ⟨ht₂.1.trans hs.1.le,hs.2.trans hb.2⟩).1
   have d2 := (iHdR
    ((cUt2.intervalIntegrable_of_Icc ht2b).mono_set
     (uSu lMu (by rw [uOl ht2b];exact iicC hs)))
    ((cUt2.mono iicC).stronglyMeasurableAtFilter ioO s hs)
    (cUt2.continuousAt (iCn hs.1 hs.2))).const_mul (1 / 2)
   have d3 : HasDerivAt (fun x=>(12*M_A1^2*K_Du+K_R0)*(x - t₂)) (12*M_A1^2*K_Du+K_R0) s :=
    (((hdI s).sub_const t₂).const_mul (12*M_A1^2*K_Du+K_R0)).congr_deriv (by simp)
   exact (d1.add d2).sub d3
  have hanti : AntitoneOn Ψ (Icc t₂ b) := by
   apply aoDn (cvI t₂ b)
    (((hDu_c.mono hsub).add hp).sub (coC.mul (coI.sub coC)))
   · intro s hs;rw [inI] at hs
     exact (hΨ_der s hs).differentiableAt.differentiableWithinAt
   · intro s hs;rw [inI] at hs
     change deriv Ψ s ≤ 0;rw [(hΨ_der s hs).deriv]
     have hsI : s ∈ Ico (a₀+δ) S := ⟨ht₂.1.trans hs.1.le,hs.2.trans hb.2⟩
     have hDus := hDu_bd_from s ⟨hs.1.le,hsI.2⟩
     nlinarith [sqN M_A1,hDus,(hDu_rate s hsI).2]
  have hba := hanti ⟨le_rfl,ht2b⟩ ⟨ht2b,le_rfl⟩ ht2b
  dsimp only [Ψ] at hba
  simp only [iSm,mZ,aZ,sS,sZ] at hba
  have hDub_nn : 0 ≤ Du b := mL0 (by norm_num)
   (iNn z1 fun q hq=>by positivity [hq.1])
  have hmono : (∫ s in (a₀+2*δ)..b,∫ q in (0:ℝ)..1,deriv (u q) s^2) ≤
    ∫ s in t₂..b,∫ q in (0:ℝ)..1,deriv (u q) s^2 := by
   have hmem : a₀+2*δ ∈ uIcc t₂ b := by rw [uOl ht2b];exact ⟨ht₂.2,hb.1⟩
   have hsp := iAa
    ((cUt2.intervalIntegrable_of_Icc ht2b).mono_set (uSu lMu hmem))
    ((cUt2.intervalIntegrable_of_Icc ht2b).mono_set (uSu hmem rMu))
   have hnn : 0 ≤ ∫ s in t₂..(a₀+2*δ),∫ q in (0:ℝ)..1,deriv (u q) s^2 :=
    iNn ht₂.2 fun s _ =>
     iNn z1 fun _ _=>sqN _
   linarith
  have hbt2 : b - t₂ ≤ T - a₀ := by linarith [ht₂.1,hb.2,hST]
  have hmul := mNl hbt2 (show 0 ≤ 12*M_A1^2*K_Du+K_R0 by positivity)
  dsimp only [K_ut2]
  linarith
 exact ⟨hR_L2,hDu_bd,hut2_bd⟩
private theorem lcs3 {a₀ δ S T : ℝ} (hδ : 0 < δ) (hST : S ≤ T) (hS : a₀+4*δ < S)
  {u A G : ℝ → ℝ → ℝ}
  (hu : C21_1D (Ioo a₀ S) (Ico a₀ S) u) (hu_bc : ∀ s ∈ Ioo a₀ S,d1 (u · s) 1=0)
  (hA : C21_1D (Ioo a₀ S) (Ico a₀ S) A)
  (hGc : CO (uncurry G) (Q1 ×ˢ Ioo a₀ S))
  (heq : ∀ q ∈ Ico (0:ℝ) 1,∀ s ∈ Ioo a₀ S,
   deriv (u q) s=L1 (u · s) q - 4*q*d1 (u · s) q*d1 (A · s) q - u q s*L1 (A · s) q - G q s)
  {M_A1 K_u0 K_R0 K_Du : ℝ}
  (hE2_bd : ∀ s ∈ Ico (a₀+δ) S,(∫ q in (0:ℝ)..1,u q s^2) ≤ K_u0)
  (hR_L2 : ∀ s ∈ Ico (a₀+δ) S,
   (∫ q in (0:ℝ)..1,(-(4*q*d1 (u · s) q*d1 (A · s) q+u q s*L1 (A · s) q+G q s))^2) ≤
    24*M_A1^2*((1 / 2)*∫ q in (0:ℝ)..1,4*q*d1 (u · s) q^2)+2*K_R0)
  (hDu_bd : ∀ s ∈ Ico (a₀+2*δ) S,(1 / 2)*∫ q in (0:ℝ)..1,4*q*d1 (u · s) q^2 ≤ K_Du) :
  let M_R := √(24*M_A1^2*K_Du+2*K_R0)
  let K_uinf := (2+3 / (2*√δ))*√K_u0+(2*(T - a₀)+3*√(T - a₀))*M_R
  ∀ t ∈ Ico (a₀+3*δ) S,∀ q ∈ Q1,|u q t| ≤ K_uinf := by
 intro M_R K_uinf t ht q hq
 let R (x s : ℝ) : ℝ := -(4*x*d1 (u · s) x*d1 (A · s) x+u x s*L1 (A · s) x+G x s)
 have ha2 : a₀+2*δ < S := by linarith only [hδ,hS]
 have htI : t ∈ Ioo (a₀+2*δ) S := ⟨by linarith only [hδ,ht.1],ht.2⟩
 have hsub2I : Ioo (a₀+2*δ) S ⊆ Ioo a₀ S := fun s hs=>⟨by linarith only [hδ,hs.1],hs.2⟩
 have hsub2J : Ico (a₀+2*δ) S ⊆ Ioo a₀ S := fun s hs=>⟨by linarith only [hδ,hs.1],hs.2⟩
 have hu2 : C21_1D (Ioo (a₀+2*δ) S) (Ico (a₀+2*δ) S) u :=
  ⟨hu.1.mono (pmR (hsub2J.trans iicS)),
   fun s hs=>hu.2.1 s (hsub2I hs),
   hu.2.2.1.mono (pmR hsub2I),
   hu.2.2.2.1.mono (pmR hsub2I),
   fun r hr=>(hu.2.2.2.2.1 r hr).mono hsub2I,
   hu.2.2.2.2.2.mono (pmR hsub2I)⟩
 have hR_cont : CO (uncurry R) (Q1 ×ˢ Ico (a₀+2*δ) S) := by
  have cU : CO (uncurry u) (Q1 ×ˢ Ico (a₀+2*δ) S) :=
   hu.1.mono (pmR (hsub2J.trans iicS))
  have cU1 : CO (fun p : ℝ × ℝ=>d1 (u · p.2) p.1) (Q1 ×ˢ Ico (a₀+2*δ) S) :=
   hu.2.2.1.mono (pmR hsub2J)
  have cA1 : CO (fun p : ℝ × ℝ=>d1 (A · p.2) p.1) (Q1 ×ˢ Ico (a₀+2*δ) S) :=
   hA.2.2.1.mono (pmR hsub2J)
  have cA2 : CO (fun p : ℝ × ℝ=>d2 (A · p.2) p.1) (Q1 ×ˢ Ico (a₀+2*δ) S) :=
   hA.2.2.2.1.mono (pmR hsub2J)
  have cLapA : CO (fun p : ℝ × ℝ=>L1 (A · p.2) p.1) (Q1 ×ˢ Ico (a₀+2*δ) S) :=
   coC.mul ((coF1.mul cA2).add cA1)
  have cG : CO (uncurry G) (Q1 ×ˢ Ico (a₀+2*δ) S) :=
   hGc.mono (pmR hsub2J)
  exact ((((coC.mul coF1).mul cU1).mul cA1).add (cU.mul cLapA)).add cG |>.neg
 have hR_bd : ∀ s ∈ Ico (a₀+2*δ) S,√(∫ x in (0:ℝ)..1,R x s^2) ≤ M_R := by
  intro s hs
  have h1 := hR_L2 s ⟨by linarith only [hδ,hs.1],hs.2⟩
  have h2 := hDu_bd s hs
  refine sLs ?_
  have hm := mNl h2 (show 0 ≤ 24*M_A1^2 by positivity)
  linarith only [h1,hm]
 have hpdeR : ∀ x ∈ Ico (0:ℝ) 1,∀ s ∈ Ioo (a₀+2*δ) S,
   deriv (u x) s=L1 (u · s) x+R x s := by
  intro x hx s hs
  have h1 := heq x hx s (hsub2I hs)
  dsimp only [R]
  linarith only [h1]
 have hduh := dLinf ha2 htI hu2 (fun s hs=>hu_bc s (hsub2I hs)) hR_cont
  hpdeR (sNn _) hR_bd q hq
 have htd : δ ≤ t - (a₀+2*δ) := by linarith only [ht.1]
 have htT : t - (a₀+2*δ) ≤ T - a₀ := by linarith only [hδ,ht.2,hST]
 have hinit : √(∫ x in (0:ℝ)..1,u x (a₀+2*δ)^2) ≤ √K_u0 :=
  sLs (hE2_bd (a₀+2*δ) ⟨by linarith only [hδ],ha2⟩)
 have hcoef1 : 2+3 / (2*√(t - (a₀+2*δ))) ≤ 2+3 / (2*√δ) := by
  have hdiv : 3 / (2*√(t - (a₀+2*δ))) ≤ 3 / (2*√δ) :=
   dNl (by norm_num) (by positivity)
    (mNl (sLs htd) (by norm_num))
  linarith only [hdiv]
 have hcoef2 : 2*(t - (a₀+2*δ))+3*√(t - (a₀+2*δ)) ≤ 2*(T - a₀)+3*√(T - a₀) := by
  have hsq := sLs htT
  linarith only [htT,hsq]
 have ht1 : (2+3 / (2*√(t - (a₀+2*δ))))*√(∫ x in (0:ℝ)..1,u x (a₀+2*δ)^2) ≤
   (2+3 / (2*√δ))*√K_u0 :=
  mLm hcoef1 hinit (sNn _) (by positivity)
 have ht2 : (2*(t - (a₀+2*δ))+3*√(t - (a₀+2*δ)))*M_R ≤
   (2*(T - a₀)+3*√(T - a₀))*M_R :=
  mNr hcoef2 (sNn _)
 dsimp only [K_uinf]
 linarith only [hduh,ht1,ht2]
theorem lcb {a₀ δ S T : ℝ} (hδ : 0 < δ) (hST : S ≤ T) (hS : a₀+4*δ < S)
  {u A F G : ℝ → ℝ → ℝ}
  (hu : C21_1D (Ioo a₀ S) (Ico a₀ S) u) (hu_bc : ∀ s ∈ Ioo a₀ S,d1 (u · s) 1=0)
  (hA : C21_1D (Ioo a₀ S) (Ico a₀ S) A) (hA_bc : ∀ s ∈ Ioo a₀ S,d1 (A · s) 1=0)
  (hFc : CO (uncurry F) (Q1 ×ˢ Ioo a₀ S)) (hF_bc : ∀ s ∈ Ioo a₀ S,F 1 s=0)
  (hGc : CO (uncurry G) (Q1 ×ˢ Ioo a₀ S))
  (hFG : ∀ s ∈ Ioo a₀ S,∀ q ∈ Qo,HasDerivAt (fun x=>4*x*F x s) (G q s) q)
  (heq : ∀ q ∈ Ico (0:ℝ) 1,∀ s ∈ Ioo a₀ S,
   deriv (u q) s=L1 (u · s) q - 4*q*d1 (u · s) q*d1 (A · s) q - u q s*L1 (A · s) q - G q s)
  {M_A1 M_A2 M_F M_G I_u0 : ℝ}
  (hMA1 : 0 ≤ M_A1) (hMA2 : 0 ≤ M_A2) (hMF : 0 ≤ M_F) (hMG : 0 ≤ M_G) (hIu0 : 0 ≤ I_u0)
  (hAbd : ∀ s ∈ Ioo a₀ S,∀ q ∈ Q1,√q*|d1 (A · s) q| ≤ M_A1 ∧ |L1 (A · s) q| ≤ M_A2)
  (hFbd : ∀ s ∈ Ioo a₀ S,√(∫ q in (0:ℝ)..1,4*q*F q s^2) ≤ M_F)
  (hGbd : ∀ s ∈ Ioo a₀ S,√(∫ q in (0:ℝ)..1,G q s^2) ≤ M_G)
  (hu_int0 : (∫ s in a₀..(a₀+δ),∫ q in (0:ℝ)..1,u q s^2) ≤ I_u0) :
  let K_u0 := (I_u0 / δ+2*M_F^2*(T - a₀))*exp (8*M_A1^2*(T - a₀))
  let K_u1 := I_u0 / δ+(8*M_A1^2*K_u0+2*M_F^2)*(T - a₀)
  let K_R0 := (3 / 2)*(M_A2^2*K_u0+M_G^2)
  let K_Du := (K_u1 / (2*δ)+K_R0*(T - a₀))*exp (12*M_A1^2*(T - a₀))
  let K_ut2 := 2*(K_u1 / (2*δ)+(12*M_A1^2*K_Du+K_R0)*(T - a₀))
  let M_R := √(24*M_A1^2*K_Du+2*K_R0)
  let K_uinf := (2+3 / (2*√δ))*√K_u0+(2*(T - a₀)+3*√(T - a₀))*M_R
  (∀ s ∈ Ico (a₀+δ) S,(∫ q in (0:ℝ)..1,u q s^2) ≤ K_u0) ∧
  (∀ s ∈ Ico (a₀+2*δ) S,(1 / 2)*∫ q in (0:ℝ)..1,4*q*d1 (u · s) q^2 ≤ K_Du) ∧
  (∀ b ∈ Ico (a₀+2*δ) S,(∫ s in (a₀+2*δ)..b,∫ q in (0:ℝ)..1,deriv (u q) s^2) ≤ K_ut2) ∧
  (∀ t ∈ Ico (a₀+3*δ) S,∀ q ∈ Q1,|u q t| ≤ K_uinf) := by
 intro K_u0 K_u1 K_R0 K_Du K_ut2 M_R K_uinf
 have hTa0 : 0 < T - a₀ := by linarith only [hδ,hST,hS]
 have hKu0_nn : 0 ≤ K_u0 := by dsimp [K_u0];positivity
 have hKu1_nn : 0 ≤ K_u1 := by dsimp [K_u1];positivity
 have heq_Q1 := lcp hu hA hGc heq
 obtain ⟨hE2_bd,hDu_int⟩ := lcs1 hδ hST hS hu hu_bc hA hA_bc hFc hF_bc hFG heq_Q1
  hMA1 hMF hIu0 (fun s hs q hq=>(hAbd s hs q hq).1) hFbd hu_int0
 obtain ⟨hR_L2,hDu_bd,hut2_bd⟩ := lcs2 hδ hST hS hu hu_bc hA hGc heq_Q1
  hMA1 hMA2 hMG hKu0_nn hKu1_nn hAbd hGbd hE2_bd hDu_int
 have hu_inf := lcs3 hδ hST hS hu hu_bc hA hGc heq hE2_bd hR_L2 hDu_bd
 exact ⟨hE2_bd,hDu_bd,hut2_bd,hu_inf⟩
end
end SogaBootstrapCore
namespace SogaStage12
open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal InnerProductSpace
open ResolventHeat DiskOperator SogaRadial SogaBridge SogaDuhamel SogaAPriori SogaAgmon SogaBootstrapCore
noncomputable section
set_option maxHeartbeats 500000 in
theorem sB1 {S T δ CU CW_lap MW CDU : ℝ}
  {U₀ V₀ W₀ : ℝ → ℝ} {U V W : ℝ → ℝ → ℝ} (h : Sol1D S U₀ V₀ W₀ U V W)
  (hδ : 0 < δ) (hST : S ≤ T) (h2δ : 2*δ < S)
  (_hCU : 0 ≤ CU) (_hCW_lap : 0 ≤ CW_lap) (_hMW : 0 ≤ MW) (hCDU : 0 ≤ CDU)
  (hU_bd : ∀ t ∈ Ico 0 S,∀ q ∈ Q1,U q t ≤ CU)
  (hWq_bd : ∀ t ∈ Ioo 0 S,∀ q ∈ Q1,√q*|d1 (W · t) q| ≤ MW)
  (hWlap_bd : ∀ t ∈ Ioo 0 S,√(∫ q in (0:ℝ)..1,L1 (W · t) q^2) ≤ CW_lap)
  (hDU_int : ∀ a b,0 < a → a ≤ b → b < S →
   (∫ s in a..b,∫ q in (0:ℝ)..1,4*q*d1 (U · s) q^2) ≤ CDU) :
  let C_D1 := (CDU / (2*δ)+CU^2*CW_lap^2*T)*exp (8*MW^2*T)
  let C_Ut2 := 2*(CDU / (2*δ)+(8*MW^2*C_D1+CU^2*CW_lap^2)*T)
  (∀ s ∈ Ico (2*δ) S,(1 / 2)*∫ q in (0:ℝ)..1,4*q*d1 (U · s) q^2 ≤ C_D1) ∧
  (∀ b ∈ Ico (2*δ) S,(∫ s in (2*δ)..b,∫ q in (0:ℝ)..1,deriv (U q) s^2) ≤ C_Ut2) := by
 intro C_D1 C_Ut2
 have hT : 0 < T := by linarith
 have hCD1_nn : 0 ≤ C_D1 := by dsimp [C_D1];positivity
 let DU (s : ℝ) : ℝ := (1 / 2)*∫ q in (0:ℝ)..1,4*q*d1 (U · s) q^2
 have hDU_c : CO DU (Ioo 0 S) := by
  have c4q : CO (uncurry fun q s=>4*q*d1 (U · s) q^2) (Q1 ×ˢ Ioo 0 S) :=
   (coC.mul coF1).mul (h.hU.2.2.1.pow 2)
  exact coC.mul (cIQ c4q)
 have hDU_rate : ∀ s ∈ Ioo 0 S,
   HasDerivAt DU (-(∫ q in (0:ℝ)..1,deriv (U q) s*L1 (U · s) q)) s ∧
   (-(∫ q in (0:ℝ)..1,deriv (U q) s*L1 (U · s) q)) +
    (1 / 2)*(∫ q in (0:ℝ)..1,deriv (U q) s^2) ≤
    8*MW^2*DU s+CU^2*CW_lap^2 := by
  intro s hs
  refine ⟨dHd hs h.hU (fun τ hτ=>(h.hbc τ hτ).1),?_⟩
  have cUt : CO (fun q=>deriv (U q) s) Q1 :=
   (slQ h.hU.2.2.2.2.2 (hs))
  have cU1 : CO (d1 (U · s)) Q1 :=
   (slQ h.hU.2.2.1 (hs))
  have cU2 : CO (d2 (U · s)) Q1 :=
   (slQ h.hU.2.2.2.1 (hs))
  have cLapU : CO (L1 (U · s)) Q1 :=
   coC.mul ((coI.mul cU2).add cU1)
  have cW1 : CO (d1 (W · s)) Q1 :=
   (slQ h.hW.2.2.1 (hs))
  have cW2 : CO (d2 (W · s)) Q1 :=
   (slQ h.hW.2.2.2.1 (hs))
  have cLapW : CO (L1 (W · s)) Q1 :=
   coC.mul ((coI.mul cW2).add cW1)
  have hpt : ∀ q ∈ Q1,-(deriv (U q) s*L1 (U · s) q)+(1 / 2)*deriv (U q) s^2 ≤
    4*MW^2*(4*q*d1 (U · s) q^2)+CU^2*L1 (W · s) q^2 := by
   intro q hq
   have hpde := (h.pde_Q1 hs q hq).1
   have hUpos : 0 ≤ U q s := (h.hpos q hq s hs).1.le
   have hUle : U q s ≤ CU := hU_bd s (iicS hs) q hq
   have hUsq : U q s^2 ≤ CU^2 := pL0 hUpos hUle 2
   have hW1 : √q*|d1 (W · s) q| ≤ MW := hWq_bd s hs q hq
   have hW1sq : q*d1 (W · s) q^2 ≤ MW^2 := by
    have h1 := pL0 (by positivity) hW1 2
    rwa [mP,sqS hq.1,sqA] at h1
   set A := 4*q*d1 (U · s) q*d1 (W · s) q
   set B := U q s*L1 (W · s) q
   have hlap_eq : L1 (U · s) q=deriv (U q) s+(A+B) := by
    dsimp only [A,B,L1] at *;linarith
   have hy1 : -(deriv (U q) s*(deriv (U q) s+(A+B)))+(1 / 2)*deriv (U q) s^2 ≤
     A^2+B^2 := by
    nlinarith [sqN (deriv (U q) s+(A+B)),sqN (A - B)]
   have hA2 : A^2 ≤ 4*MW^2*(4*q*d1 (U · s) q^2) := by
    have h1 := mNl hW1sq (show 0 ≤ 16*q*d1 (U · s) q^2 by positivity [hq.1])
    dsimp only [A];linarith
   have hB2 : B^2 ≤ CU^2*L1 (W · s) q^2 := by
    have h1 := mNr hUsq (sqN (L1 (W · s) q))
    dsimp only [B];linarith
   rw [hlap_eq];linarith
  have c1 : CO (fun q=>-(deriv (U q) s*L1 (U · s) q)) Q1 := (cUt.mul cLapU).neg
  have c2 : CO (fun q=>(1 / 2)*deriv (U q) s^2) Q1 := coC.mul (cUt.pow 2)
  have cR1 : CO (fun q=>4*MW^2*(4*q*d1 (U · s) q^2)) Q1 :=
   coC.mul ((coC.mul coI).mul (cU1.pow 2))
  have cR2 : CO (fun q=>CU^2*L1 (W · s) q^2) Q1 :=
   coC.mul (cLapW.pow 2)
  have hmono := iMo z1
   ((c1.add c2).intervalIntegrable_of_Icc z1)
   ((cR1.add cR2).intervalIntegrable_of_Icc z1) hpt
  simp only [Pi.add_apply] at hmono
  rw [iAd (ii1 c1)
    (ii1 c2),
   iNg,iCm,
   iAd (ii1 cR1)
    (ii1 cR2),
   iCm,iCm] at hmono
  have hLsq : (∫ q in (0:ℝ)..1,L1 (W · s) q^2) ≤ CW_lap^2 := by
   have hnn : 0 ≤ ∫ q in (0:ℝ)..1,L1 (W · s) q^2 :=
    iNn z1 fun _ _=>sqN _
   have h1 := pL0 (sNn _) (hWlap_bd s hs) 2
   rwa [sqS hnn] at h1
  dsimp only [DU]
  nlinarith [sqN CU]
 have hsub12 : Icc δ (2*δ) ⊆ Ioo 0 S := fun s hs=>⟨lLl hδ hs.1,lLt hs.2 h2δ⟩
 have hDU_12 : (∫ s in δ..(2*δ),DU s) ≤ CDU / 2 := by
  have h1 := hDU_int δ (2*δ) hδ (by linarith) h2δ
  dsimp only [DU];rw [iCm];linarith
 obtain ⟨t₁,ht₁,hDU_t1⟩ := elAv (by linarith : δ < 2*δ) (hDU_c.mono hsub12) hDU_12
 have hDU_t1' : DU t₁ ≤ CDU / (2*δ) := by
  have h1 : 2*δ - δ=δ := by ring
  rw [h1] at hDU_t1
  have h2 : CDU / 2 / δ=CDU / (2*δ) := by ring
  linarith
 have hDU_bd_from : ∀ s ∈ Ico t₁ S,DU s ≤ C_D1 := by
  intro s hs
  have hsub : Icc t₁ s ⊆ Ioo 0 S := fun τ hτ=>⟨lLl (lLl hδ ht₁.1) hτ.1,lLt hτ.2 hs.2⟩
  have hg := gCn (K := CU^2*CW_lap^2) hs.1 (show 0 ≤ 8*MW^2 by positivity) (hDU_c.mono hsub) (fun τ hτ=>by
   have hτI := hsub (iicC hτ)
   have hnn : 0 ≤ (1 / 2)*∫ q in (0:ℝ)..1,deriv (U q) τ^2 :=
    mL0 (by norm_num) (iNn z1 fun _ _=>sqN _)
   exact ⟨-(∫ q in (0:ℝ)..1,deriv (U q) τ*L1 (U · τ) q),
    by linarith [(hDU_rate τ hτI).2,hnn],(hDU_rate τ hτI).1⟩) s ⟨hs.1,le_rfl⟩
  rw [aOn (by positivity : 0 ≤ CU^2*CW_lap^2)] at hg
  have hexp : exp (8*MW^2*(s - t₁)) ≤ exp (8*MW^2*T) :=
   rElE.mpr (mNl (by linarith [ht₁.1,hs.2,hST]) (by positivity))
  have hpre : DU t₁+CU^2*CW_lap^2*(s - t₁) ≤ CDU / (2*δ)+CU^2*CW_lap^2*T := by
   have hmul := mNl (show s - t₁ ≤ T by linarith [ht₁.1,hs.2,hST])
    (show 0 ≤ CU^2*CW_lap^2 by positivity)
   linarith
  exact hg.trans (mLm hpre hexp (eP _).le (by positivity))
 have hDU_bd : ∀ s ∈ Ico (2*δ) S,DU s ≤ C_D1 := fun s hs=>hDU_bd_from s ⟨ht₁.2.trans hs.1,hs.2⟩
 have hUt2_bd : ∀ b ∈ Ico (2*δ) S,(∫ s in (2*δ)..b,∫ q in (0:ℝ)..1,deriv (U q) s^2) ≤ C_Ut2 := by
  intro b hb
  have ht1b : t₁ ≤ b := ht₁.2.trans hb.1
  have hsub : Icc t₁ b ⊆ Ioo 0 S := fun τ hτ=>⟨lLl (lLl hδ ht₁.1) hτ.1,lLt hτ.2 hb.2⟩
  have cUt2 : CO (fun s=>∫ q in (0:ℝ)..1,deriv (U q) s^2) (Icc t₁ b) :=
   cIQ ((h.hU.2.2.2.2.2.mono (pmR hsub)).pow 2)
  let Ψ (s : ℝ) : ℝ := DU s+(1 / 2)*(∫ τ in t₁..s,∫ q in (0:ℝ)..1,deriv (U q) τ^2) -
   (8*MW^2*C_D1+CU^2*CW_lap^2)*(s - t₁)
  have hp : CO (fun s=>(1 / 2)*∫ τ in t₁..s,∫ q in (0:ℝ)..1,deriv (U q) τ^2) (Icc t₁ b) := by
   refine coC.mul ?_
   simpa [uOl ht1b] using
    cPi' (μ := volume) (a := t₁) (b₁ := t₁) (b₂ := b)
     (cUt2.intervalIntegrable_of_Icc ht1b) (by simp)
  have hΨ_der : ∀ s ∈ Ioo t₁ b,
    HasDerivAt Ψ (-(∫ q in (0:ℝ)..1,deriv (U q) s*L1 (U · s) q) +
     (1 / 2)*(∫ q in (0:ℝ)..1,deriv (U q) s^2) - (8*MW^2*C_D1+CU^2*CW_lap^2)) s := by
   intro s hs
   have d1 := (hDU_rate s (hsub (iicC hs))).1
   have d2 := (iHdR
    ((cUt2.intervalIntegrable_of_Icc ht1b).mono_set
     (uSu lMu (by rw [uOl ht1b];exact iicC hs)))
    ((cUt2.mono iicC).stronglyMeasurableAtFilter ioO s hs)
    (cUt2.continuousAt (iCn hs.1 hs.2))).const_mul (1 / 2)
   have d3 : HasDerivAt (fun x=>(8*MW^2*C_D1+CU^2*CW_lap^2)*(x - t₁)) (8*MW^2*C_D1+CU^2*CW_lap^2) s :=
    (((hdI s).sub_const t₁).const_mul (8*MW^2*C_D1+CU^2*CW_lap^2)).congr_deriv (by simp)
   exact (d1.add d2).sub d3
  have hanti : AntitoneOn Ψ (Icc t₁ b) := by
   apply aoDn (cvI t₁ b)
    (((hDU_c.mono hsub).add hp).sub (coC.mul (coI.sub coC)))
   · intro s hs;rw [inI] at hs
     exact (hΨ_der s hs).differentiableAt.differentiableWithinAt
   · intro s hs;rw [inI] at hs
     change deriv Ψ s ≤ 0;rw [(hΨ_der s hs).deriv]
     have hsI := hsub (iicC hs)
     have hDUs := hDU_bd_from s ⟨hs.1.le,hsI.2⟩
     nlinarith [sqN MW,hDUs,(hDU_rate s hsI).2]
  have hba := hanti ⟨le_rfl,ht1b⟩ ⟨ht1b,le_rfl⟩ ht1b
  dsimp only [Ψ] at hba
  simp only [iSm,mZ,aZ,sS,sZ] at hba
  have hDUb_nn : 0 ≤ DU b := mL0 (by norm_num)
   (iNn z1 fun q hq=>by positivity [hq.1])
  have hmono : (∫ s in (2*δ)..b,∫ q in (0:ℝ)..1,deriv (U q) s^2) ≤
    ∫ s in t₁..b,∫ q in (0:ℝ)..1,deriv (U q) s^2 := by
   have hmem : 2*δ ∈ uIcc t₁ b := by rw [uOl ht1b];exact ⟨ht₁.2,hb.1⟩
   have hsp := iAa
    ((cUt2.intervalIntegrable_of_Icc ht1b).mono_set (uSu lMu hmem))
    ((cUt2.intervalIntegrable_of_Icc ht1b).mono_set (uSu hmem rMu))
   have hnn : 0 ≤ ∫ s in t₁..(2*δ),∫ q in (0:ℝ)..1,deriv (U q) s^2 :=
    iNn ht₁.2 fun s _ =>
     iNn z1 fun _ _=>sqN _
   linarith
  have hbt1 : b - t₁ ≤ T := by linarith [ht₁.1,hb.2,hST]
  have hmul := mNl hbt1 (show 0 ≤ 8*MW^2*C_D1+CU^2*CW_lap^2 by positivity)
  dsimp only [C_Ut2]
  linarith
 exact ⟨hDU_bd,hUt2_bd⟩
theorem sB2W {S T CU CV CW_inf CW_lap : ℝ}
  {U₀ V₀ W₀ : ℝ → ℝ} {U V W : ℝ → ℝ → ℝ} (h : Sol1D S U₀ V₀ W₀ U V W)
  (hST : S ≤ T) (hCU : 0 ≤ CU) (hCV : 0 ≤ CV) (hCW_inf : 0 ≤ CW_inf) (hCW_lap : 0 ≤ CW_lap)
  (hUV_bd : ∀ t ∈ Ico 0 S,∀ q ∈ Q1,U q t ≤ CU ∧ V q t ≤ CV)
  (hW_bd : ∀ t ∈ Ioo 0 S,∀ q ∈ Q1,W q t ≤ CW_inf)
  (hWlap_bd : ∀ t ∈ Ioo 0 S,√(∫ q in (0:ℝ)..1,L1 (W · t) q^2) ≤ CW_lap) :
  let M_Wt2 := CW_lap+CW_inf+CV
  let M_RW := M_Wt2+CV+CU
  let C_Wa := (3 / 2)*M_Wt2
  let C_Wb := 2*M_Wt2+(2*T+3*√T)*M_RW
  (∀ t ∈ Ioo 0 S,√(∫ q in (0:ℝ)..1,deriv (W q) t^2) ≤ M_Wt2) ∧
  (∀ t ∈ Ioo 0 S,∀ q ∈ Q1,
   |deriv (W q) t| ≤ C_Wa / √t+C_Wb ∧
   |L1 (W · t) q| ≤ C_Wa / √t+C_Wb+CW_inf+CV ∧
   |d1 (W · t) q| ≤ (1 / 4)*(C_Wa / √t+C_Wb+CW_inf+CV)) := by
 intro M_Wt2 M_RW C_Wa C_Wb
 have hT : 0 < T := lLl h.hS hST
 have hMWt2_nn : 0 ≤ M_Wt2 := by dsimp [M_Wt2];positivity
 have hMRW_nn : 0 ≤ M_RW := by dsimp [M_RW];positivity
 have hWt_L2 : ∀ τ ∈ Ioo 0 S,√(∫ q in (0:ℝ)..1,deriv (W q) τ^2) ≤ M_Wt2 := by
  intro τ hτ
  have cL : CO (L1 (W · τ)) Q1 := by
   have c1 : CO (d1 (W · τ)) Q1 :=
    (slQ h.hW.2.2.1 (hτ))
   have c2 : CO (d2 (W · τ)) Q1 :=
    (slQ h.hW.2.2.2.1 (hτ))
   exact coC.mul ((coI.mul c2).add c1)
  have cW : CO (W · τ) Q1 := (h.hW.2.1 τ hτ).continuousOn
  have cV : CO (V · τ) Q1 := (h.hV_sp τ hτ).continuousOn
  have cWt : CO (fun q=>deriv (W q) τ) Q1 :=
   (slQ h.hW.2.2.2.2.2 (hτ))
  have heq : oR (fun q=>deriv (W q) τ) cWt =
    oR (L1 (W · τ)) cL - oR (W · τ) cW+oR (V · τ) cV := by
   have cNegW : CO (fun q=>-W q τ) Q1 := cW.neg
   have hnegW : -(oR (W · τ) cW)=oR (fun q=>-W q τ) cNegW := by
    have h1 := oRm (-1 : ℝ) cW
    have h2 : oR (fun q=>(-1 : ℝ)*W q τ) (coC.mul cW) =
      oR (fun q=>-W q τ) cNegW := oRc _ _ (fun _ _=>by ring)
    rw [← h2,h1];simp
   have ha1 : oR (L1 (W · τ)) cL+oR (fun q=>-W q τ) cNegW =
     oR (fun q=>L1 (W · τ) q+-W q τ) (cL.add cNegW) := (oRa cL cNegW).symm
   have ha2 : oR (fun q=>L1 (W · τ) q+-W q τ) (cL.add cNegW)+oR (V · τ) cV =
     oR (fun q=>(L1 (W · τ) q+-W q τ)+V q τ) ((cL.add cNegW).add cV) :=
    (oRa (cL.add cNegW) cV).symm
   rw [sub_eq_add_neg,hnegW,ha1,ha2]
   exact oRc _ _ (fun q hq=>by linarith [(h.pde_Q1 hτ q ⟨hq.1.le,hq.2⟩).2.2])
  have hnorm : √(∫ q in (0:ℝ)..1,deriv (W q) τ^2)=‖oR (fun q=>deriv (W q) τ) cWt‖ := by
   rw [← sSq (nNn _),noR]
  have hnL : ‖oR (L1 (W · τ)) cL‖ ≤ CW_lap := by
   rw [← sSq (nNn _),noR];exact hWlap_bd τ hτ
  have hnW : ‖oR (W · τ) cW‖ ≤ CW_inf := by
   rw [← sSq (nNn _),noR]
   have hmono := iMo z1
    ((cW.pow 2).intervalIntegrable_of_Icc z1) iiC
    (fun q hq=>pL0 (h.hpos q hq τ hτ).2.2.le (hW_bd τ hτ q hq) 2)
   simp only [iCt,sEm,sZ,oM] at hmono
   exact (sLs hmono).trans (by rw [sSq hCW_inf])
  have hnV : ‖oR (V · τ) cV‖ ≤ CV := by
   rw [← sSq (nNn _),noR]
   have hmono := iMo z1
    ((cV.pow 2).intervalIntegrable_of_Icc z1) iiC
    (fun q hq=>pL0 (h.hpos q hq τ hτ).2.1.le (hUV_bd τ (iicS hτ) q hq).2 2)
   simp only [iCt,sEm,sZ,oM] at hmono
   exact (sLs hmono).trans (by rw [sSq hCV])
  rw [hnorm,heq]
  calc ‖oR (L1 (W · τ)) cL - oR (W · τ) cW+oR (V · τ) cV‖
        ≤ ‖oR (L1 (W · τ)) cL - oR (W · τ) cW‖+‖oR (V · τ) cV‖ := nAl _ _
       _ ≤ ‖oR (L1 (W · τ)) cL‖+‖oR (W · τ) cW‖+‖oR (V · τ) cV‖ := by
         linarith [nSl (oR (L1 (W · τ)) cL) (oR (W · τ) cW)]
       _ ≤ M_Wt2 := by dsimp [M_Wt2];linarith
 have hVt_L2 : ∀ τ ∈ Ioo 0 S,√(∫ q in (0:ℝ)..1,deriv (V q) τ^2) ≤ CV+CU := by
  intro τ hτ
  have cVt : CO (fun q=>deriv (V q) τ) Q1 :=
   (slQ h.V_deriv_Ioo (hτ))
  have hmono := iMo z1
   ((cVt.pow 2).intervalIntegrable_of_Icc z1) iiC
   (fun q hq=>by
    have hpde := (h.pde_Q1 hτ q hq).2.1
    have hU0 : 0 ≤ U q τ := (h.hpos q hq τ hτ).1.le
    have hV0 : 0 ≤ V q τ := (h.hpos q hq τ hτ).2.1.le
    have hUle := (hUV_bd τ (iicS hτ) q hq).1
    have hVle := (hUV_bd τ (iicS hτ) q hq).2
    have habs : |deriv (V q) τ| ≤ CV+CU := by
     rw [hpde,abs_le];constructor <;> linarith
    have := pL0 (aNn _) habs 2
    rwa [sqA] at this)
  simp only [iCt,sEm,sZ,oM] at hmono
  exact (sLs hmono).trans (by rw [sSq (by positivity)])
 have hWt_pt : ∀ t ∈ Ioo 0 S,∀ q ∈ Q1,|deriv (W q) t| ≤ C_Wa / √t+C_Wb := by
  intro t ht q hq
  have hdiff_bd : ∀ hstep ∈ Ioo (0:ℝ) (t / 2),
    |dQ hstep W q t| ≤
     (2+3 / (2*√(t - hstep)))*M_Wt2+(2*(t - hstep)+3*√(t - hstep))*M_RW := by
   intro hstep hh
   have hhS : hstep < S := by linarith [hh.2,ht.1,ht.2]
   have htI : t ∈ Ioo hstep S := ⟨by linarith [hh.2,ht.1],ht.2⟩
   have hW_dq : C21_1D (Ioo hstep S) (Ico hstep S) (dQ hstep W) := by
    simpa [zA] using C21d hh.1 h.hW
   have hW_dq_bc : ∀ s ∈ Ioo hstep S,d1 (dQ hstep W · s) 1=0 := by
    intro s hs
    rw [d1d ((h.hW.2.1 s ⟨by linarith [hh.1,hs.1],hs.2⟩).of_le (by norm_num))
     ((h.hW.2.1 (s - hstep) ⟨by linarith [hs.1],by linarith [hh.1,hs.2]⟩).of_le (by norm_num))
     1 ⟨by norm_num,le_rfl⟩,
     (h.hbc s ⟨by linarith [hh.1,hs.1],hs.2⟩).2,
     (h.hbc (s - hstep) ⟨by linarith [hs.1],by linarith [hh.1,hs.2]⟩).2]
    ring
   let R (x s : ℝ) : ℝ := -dQ hstep W x s+dQ hstep V x s
   have hR_c : CO (uncurry R) (Q1 ×ˢ Ico hstep S) := by
    have cV1 : CO (uncurry V) (Q1 ×ˢ Ico hstep S) :=
     h.hV_cont.mono (pmR fun s hs=>⟨hh.1.le.trans hs.1,hs.2⟩)
    have cV2 : CO (fun p : ℝ × ℝ=>V p.1 (p.2 - hstep)) (Q1 ×ˢ Ico hstep S) :=
     h.hV_cont.comp (cF.prodMk (cS.sub (cCn (y := hstep)))).continuousOn
      (fun p hp=>⟨hp.1,⟨show 0 ≤ p.2 - hstep by linarith [hp.2.1],show p.2 - hstep < S by linarith [hh.1,hp.2.2]⟩⟩)
    exact hW_dq.1.neg.add ((cV1.sub cV2).div_const hstep)
   have hWeq : ∀ x ∈ Ico (0:ℝ) 1,∀ s ∈ Ioo hstep S,
     deriv (dQ hstep W x) s=L1 (dQ hstep W · s) x+R x s := by
    intro x hx s hs
    have hs1 : s ∈ Ioo 0 S := ⟨by linarith [hh.1,hs.1],hs.2⟩
    have hs2 : s - hstep ∈ Ioo 0 S := ⟨by linarith [hs.1],by linarith [hh.1,hs.2]⟩
    rw [dtd hh.1 h.hW.2.2.2.2.1 ⟨hx.1,hx.2.le⟩ (by simpa [zA] using hs),
     L1d (h.hW.2.1 s hs1) (h.hW.2.1 (s - hstep) hs2) x ⟨hx.1,hx.2.le⟩,
     (h.hpde x hx s hs1).2.2,(h.hpde x hx (s - hstep) hs2).2.2]
    dsimp only [R,dQ];ring
   have hW_L2 : ∀ s ∈ Ico hstep S,√(∫ x in (0:ℝ)..1,dQ hstep W x s^2) ≤ M_Wt2 :=
    fun s hs=>L2d hh.1 hMWt2_nn h.hW.1 h.hW.2.2.2.2.1 h.hW.2.2.2.2.2 hWt_L2 s (by simpa [zA] using hs)
   have hV_L2 : ∀ s ∈ Ico hstep S,√(∫ x in (0:ℝ)..1,dQ hstep V x s^2) ≤ CV+CU :=
    fun s hs=>L2d hh.1 (by positivity) h.hV_cont
     (fun x hx=>(h.hV_tm x hx).mono iicS) h.V_deriv_Ioo hVt_L2 s (by simpa [zA] using hs)
   have hR_bd : ∀ s ∈ Ico hstep S,√(∫ x in (0:ℝ)..1,R x s^2) ≤ M_RW := by
    intro s hs
    have c1 : CO (dQ hstep W · s) Q1 :=
     (slQ hW_dq.1 (hs))
    have c2 : CO (dQ hstep V · s) Q1 := by
     have cVa : CO (fun x=>V x s) Q1 :=
      h.hV_cont.comp (cId.prodMk (cCn (y := s))).continuousOn
       (fun _ hx=>⟨hx,⟨hh.1.le.trans hs.1,hs.2⟩⟩)
     have cVb : CO (fun x=>V x (s - hstep)) Q1 :=
      h.hV_cont.comp (cId.prodMk (cCn (y := s - hstep))).continuousOn
       (fun _ hx=>⟨hx,⟨by linarith [hs.1],by linarith [hh.1,hs.2]⟩⟩)
     exact (cVa.sub cVb).div_const hstep
    have cR : CO (R · s) Q1 := c1.neg.add c2
    have hvec : oR (R · s) cR=-(oR (dQ hstep W · s) c1)+oR (dQ hstep V · s) c2 := by
     have c1neg : CO (fun x=>-dQ hstep W x s) Q1 := c1.neg
     have hneg : -(oR (dQ hstep W · s) c1)=oR (fun x=>-dQ hstep W x s) c1neg := by
      have h1 := oRm (-1 : ℝ) c1
      have h2 : oR (fun x=>(-1 : ℝ)*dQ hstep W x s) (coC.mul c1) =
        oR (fun x=>-dQ hstep W x s) c1neg := oRc _ _ (fun _ _=>by ring)
      rw [← h2,h1];simp
     rw [hneg,← oRa c1neg c2]
    have hnorm : √(∫ x in (0:ℝ)..1,R x s^2)=‖oR (R · s) cR‖ := by
     rw [← sSq (nNn _),noR]
    have hn1 : ‖oR (dQ hstep W · s) c1‖ ≤ M_Wt2 := by
     rw [← sSq (nNn _),noR];exact hW_L2 s hs
    have hn2 : ‖oR (dQ hstep V · s) c2‖ ≤ CV+CU := by
     rw [← sSq (nNn _),noR];exact hV_L2 s hs
    rw [hnorm,hvec]
    calc ‖-(oR (dQ hstep W · s) c1)+oR (dQ hstep V · s) c2‖
          ≤ ‖-(oR (dQ hstep W · s) c1)‖+‖oR (dQ hstep V · s) c2‖ := nAl _ _
         _ = ‖oR (dQ hstep W · s) c1‖+‖oR (dQ hstep V · s) c2‖ := by rw [norm_neg]
         _ ≤ M_RW := by dsimp [M_RW];linarith
   have hduh := dLinf hhS htI hW_dq hW_dq_bc hR_c hWeq hMRW_nn hR_bd q hq
   have hinit := hW_L2 hstep ⟨le_rfl,hhS⟩
   have ht1 := mNl hinit (show 0 ≤ 2+3 / (2*√(t - hstep)) by positivity)
   linarith
  have hdW : HasDerivAt (W q) (deriv (W q) t) t :=
   (((h.hW.2.2.2.2.1 q hq).contDiffAt (ioO.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
  have hslope : Tendsto (fun s=>(s - t)⁻¹*(W q s - W q t)) (𝓝[≠] t) (𝓝 (deriv (W q) t)) :=
   (hasDerivAt_iff_tendsto_slope.mp hdW).congr fun s=>by simp [slope_def_field,div_eq_inv_mul]
  have hsub : Tendsto (fun r : ℝ=>t - r) (𝓝[>] 0) (𝓝[≠] t) := by
   refine tNw _ ?_ ?_
   · simpa using (tCn (x := t)).sub ((tendsto_id (x := 𝓝 (0:ℝ))).mono_left (nWl (s := Ioi (0:ℝ))))
   · filter_upwards [smN] with r hr
     have hr0 : 0 < r := hr;simp only [mem_compl_iff,mem_singleton_iff];linarith
  have hlimL : Tendsto (fun r=>|dQ r W q t|) (𝓝[>] 0) (𝓝 |deriv (W q) t|) := by
   have h1 : Tendsto (fun r=>dQ r W q t) (𝓝[>] 0) (𝓝 (deriv (W q) t)) := by
    refine (hslope.comp hsub).congr' ?_
    filter_upwards [smN] with r hr
    have hr0 : 0 < r := hr
    dsimp only [Function.comp_apply,dQ]
    have h1 : r ≠ 0 := hr0.ne';have h2 : t - r - t ≠ 0 := by linarith
    field_simp [h1,h2];ring
   exact coAbs.continuousAt.tendsto.comp h1
  have hlimR : Tendsto (fun r=>(2+3 / (2*√(t - r)))*M_Wt2+(2*(t - r)+3*√(t - r))*M_RW)
    (𝓝[>] 0) (𝓝 ((2+3 / (2*√t))*M_Wt2+(2*t+3*√t)*M_RW)) := by
   have hc : ContinuousAt (fun r : ℝ=>(2+3 / (2*√(t - r)))*M_Wt2+(2*(t - r)+3*√(t - r))*M_RW) 0 := by
    have hsqrt0 : 2*√(t - 0) ≠ 0 := by simp;positivity [ht.1]
    have h1 : ContinuousAt (fun r : ℝ=>√(t - r)) 0 :=
     coSq.continuousAt.comp (cAc.sub cAt)
    exact ((cAc.add (cAc.div (cAc.mul h1) hsqrt0)).mul cAc).add
     (((cAc.mul (cAc.sub cAt)).add (cAc.mul h1)).mul cAc)
   have h0 := hc.tendsto.mono_left (nWl (s := Ioi (0:ℝ)))
   simpa using h0
  have hle := le_of_tendsto_of_tendsto hlimL hlimR (by
   filter_upwards [iMn (hfP ht.1)] with r hr;exact hdiff_bd r hr)
  have htT : t ≤ T := ht.2.le.trans hST
  have hsqT : √t ≤ √T := sLs htT
  have hrew : (3 / (2*√t))*M_Wt2=C_Wa / √t := by dsimp [C_Wa];ring
  dsimp only [C_Wb]
  nlinarith [hMRW_nn,hsqT,htT]
 refine ⟨hWt_L2,fun t ht q hq=>?_⟩
 have hlap_all : ∀ x ∈ Q1,|L1 (W · t) x| ≤ C_Wa / √t+C_Wb+CW_inf+CV := by
  intro x hx
  have hpde := (h.pde_Q1 ht x hx).2.2
  have hWx : 0 ≤ W x t := (h.hpos x hx t ht).2.2.le
  have hWle : W x t ≤ CW_inf := hW_bd t ht x hx
  have hVx : 0 ≤ V x t := (h.hpos x hx t ht).2.1.le
  have hVle : V x t ≤ CV := (hUV_bd t (iicS ht) x hx).2
  have hWt_x := hWt_pt t ht x hx
  have hlap_eq : L1 (W · t) x=deriv (W x) t+W x t - V x t := by linarith
  rw [hlap_eq,abs_le]
  rw [abs_le] at hWt_x
  constructor <;> linarith
 have hdd1 := ad1L (h.hW.2.1 t ht) (by positivity) hlap_all q hq
 exact ⟨hWt_pt t ht q hq,hlap_all q hq,by linarith⟩
set_option maxHeartbeats 600000 in
theorem sB2V {S T CU CV CW_inf cU0 cV0 cV0_d1 C_Wa C_Wb : ℝ}
  {U₀ V₀ W₀ : ℝ → ℝ} {U V W : ℝ → ℝ → ℝ} (h : Sol1D S U₀ V₀ W₀ U V W)
  (hST : S ≤ T) (hCU : 0 ≤ CU) (hCV : 0 ≤ CV) (hCW_inf : 0 ≤ CW_inf)
  (_hcU0 : 0 ≤ cU0) (_hcV0 : 0 ≤ cV0) (_hcV0_d1 : 0 ≤ cV0_d1) (hCWa : 0 ≤ C_Wa) (hCWb : 0 ≤ C_Wb)
  (hU0_bd : ∀ q ∈ Q1,|U₀ q| ≤ cU0) (hV0_bd : ∀ q ∈ Q1,|V₀ q| ≤ cV0)
  (hV0_d1_bd : ∀ q ∈ Q1,|d1 V₀ q| ≤ cV0_d1)
  (hUV_bd : ∀ t ∈ Ico 0 S,∀ q ∈ Q1,U q t ≤ CU ∧ V q t ≤ CV)
  (hWq_bd : ∀ t ∈ Ioo 0 S,∀ q ∈ Q1,|d1 (W · t) q| ≤ (1 / 4)*(C_Wa / √t+C_Wb+CW_inf+CV)) :
  let M_V1 := cV0_d1+(CU / 4)*(2*C_Wa*√T+(C_Wb+CW_inf+CV)*T) +
   (1 / 4)*(CU+cU0+CV+cV0)
  ∀ t ∈ Ioo 0 S,∀ q ∈ Q1,|d1 (V · t) q| ≤ M_V1 := by
 intro M_V1 t ht
 have hT : 0 < T := lLl h.hS hST
 have hV_duh_η : ∀ η ∈ Ioo (0:ℝ) t,∀ x ∈ Q1,
   V x t - exp (-(t - η))*V x η=∫ s in η..t,exp (-(t - s))*U x s := by
  intro η hη x hx
  have hsub : Icc η t ⊆ Ioo 0 S := fun s hs=>⟨lLl hη.1 hs.1,lLt hs.2 ht.2⟩
  have cU : CO (fun s=>exp (-(t - s))*U x s) (Icc η t) :=
   (coExp.comp (cCn.sub cId).neg).continuousOn.mul
    (h.hU.1.comp (cCn.prodMk cId).continuousOn (fun _ hs=>⟨hx,iicS (hsub hs)⟩))
  have hftc := ftcI hη.2.le
   ((coExp.comp (cCn.sub cId).neg).continuousOn.mul
    (((h.hV_tm x hx).continuousOn).mono (hsub.trans iicS)))
   (fun s hs=>by
    have hsI := hsub (iicC hs)
    have hdV : HasDerivAt (V x) (deriv (V x) s) s :=
     (((h.hV_tm x hx).contDiffAt (Ico_mem_nhds hsI.1 hsI.2)).differentiableAt (by norm_num)).hasDerivAt
    have hdE : HasDerivAt (fun r=>exp (-(t - r))) (exp (-(t - s))) s := by
     have h1 : HasDerivAt (fun r=>-(t - r)) 1 s := (((hdI s).const_sub t).neg).congr_deriv (by ring)
     simpa using h1.exp
    refine (hdE.mul hdV).congr_deriv ?_
    rw [(h.pde_Q1 hsI x hx).2.1];ring)
   (cU.intervalIntegrable_of_Icc hη.2.le)
  simp only [pMa,Function.comp_apply,Pi.neg_apply,Pi.sub_apply,id_eq,sS,neg_zero,Real.exp_zero,oM] at hftc
  exact hftc.symm
 have hVq_duh_η : ∀ η ∈ Ioo (0:ℝ) t,∀ q ∈ Qo,
   d1 (V · t) q - exp (-(t - η))*d1 (V · η) q =
    ∫ s in η..t,exp (-(t - s))*d1 (U · s) q := by
  intro η hη q hq
  have hsub : Icc η t ⊆ Ioo 0 S := fun s hs=>⟨lLl hη.1 hs.1,lLt hs.2 ht.2⟩
  let K : Set ℝ := Icc (q / 2) ((q+1) / 2)
  have hK_Qo : K ⊆ Qo := fun x hx=>⟨by linarith [hq.1,hx.1],by linarith [hq.2,hx.2]⟩
  have hK_Q1 : K ⊆ Q1 := hK_Qo.trans iicC
  have hnh : K ∈ 𝓝 q := iCn (by linarith [hq.1]) (by linarith [hq.2])
  have hcomp : IsCompact (Q1 ×ˢ Icc η t) := iCp.prod iCp
  have cU1 : CO (fun p : ℝ × ℝ=>exp (-(t - p.2))*d1 (U · p.2) p.1) (Q1 ×ˢ Icc η t) :=
   (coExp.comp ((cCn (y := t)).sub cS).neg).continuousOn.mul
    (h.hU.2.2.1.mono (pmR hsub))
  obtain ⟨B,hB⟩ := hcomp.exists_bound_of_continuousOn cU1
  have hae : ∀ᵐ s ∂volume.restrict (Ioc η t),s ∈ Icc η t :=
   (aRm mIc).mono fun _ hs=>⟨hs.1.le,hs.2⟩
  have hdInt : HasDerivAt (fun x=>∫ s in η..t,exp (-(t - s))*U x s)
    (∫ s in η..t,exp (-(t - s))*d1 (U · s) q) q := by
   simp only [iOl hη.2.le]
   refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioc η t))
    (F := fun x s=>exp (-(t - s))*U x s)
    (F' := fun x s=>exp (-(t - s))*d1 (U · s) x)
    (bound := fun _=>B) hnh ?_ ?_ ?_ ?_ ?_ ?_).2
   · filter_upwards [hnh] with x hx
     have cUx : CO (fun s=>exp (-(t - s))*U x s) (Icc η t) :=
      (coExp.comp ((cCn (y := t)).sub cId).neg).continuousOn.mul
       (h.hU.1.comp (cCn.prodMk cId).continuousOn (fun _ hs=>⟨hK_Q1 hx,iicS (hsub hs)⟩))
     exact ((iiIoc hη.2.le).mp (cUx.intervalIntegrable_of_Icc hη.2.le)).aestronglyMeasurable
   · have cUq : CO (fun s=>exp (-(t - s))*U q s) (Icc η t) :=
      (coExp.comp ((cCn (y := t)).sub cId).neg).continuousOn.mul
       (h.hU.1.comp (cCn.prodMk cId).continuousOn (fun _ hs=>⟨⟨hq.1.le,hq.2.le⟩,iicS (hsub hs)⟩))
     exact (iiIoc hη.2.le).mp (cUq.intervalIntegrable_of_Icc hη.2.le)
   · have cDq : CO (fun s=>exp (-(t - s))*d1 (U · s) q) (Icc η t) :=
      cU1.comp (cCn.prodMk cId).continuousOn (fun _ hs=>⟨⟨hq.1.le,hq.2.le⟩,hs⟩)
     exact ((iiIoc hη.2.le).mp (cDq.intervalIntegrable_of_Icc hη.2.le)).aestronglyMeasurable
   · filter_upwards [hae] with s hs
     intro x hx;exact hB (x,s) ⟨hK_Q1 hx,hs⟩
   · exact integrableOn_const (hs := by rw [rVol];exact eOrNt)
   · filter_upwards [hae] with s hs
     intro x hx
     have hdU := hdQ ((h.hU.2.1 s (hsub hs)).of_le (by norm_num)) (hK_Qo hx)
     exact hdU.const_mul (exp (-(t - s)))
  have hdLHS : HasDerivAt (fun x=>V x t - exp (-(t - η))*V x η)
    (d1 (V · t) q - exp (-(t - η))*d1 (V · η) q) q := by
   have hd1 := hdQ (h.hV_sp t ht) hq
   have hd2 := hdQ (h.hV_sp η ⟨hη.1,hη.2.trans ht.2⟩) hq
   exact hd1.sub (hd2.const_mul _)
  have hev : (fun x=>V x t - exp (-(t - η))*V x η) =ᶠ[𝓝 q]
    fun x=>∫ s in η..t,exp (-(t - s))*U x s := by
   filter_upwards [iCn hq.1 hq.2] with x hx
   exact hV_duh_η η hη x hx
  exact (hdLHS.congr_of_eventuallyEq hev.symm).unique hdInt
 have hUq_flux : ∀ s ∈ Ioo 0 S,∀ q ∈ Q1,
   d1 (U · s) q=U q s*d1 (W · s) q+(1 / 4)*∫ θ in (0:ℝ)..1,deriv (U (θ*q)) s := by
  intro s hs q hq
  have cU : CO (U · s) Q1 := (h.hU.2.1 s hs).continuousOn
  have cU1 : CO (d1 (U · s)) Q1 :=
   (slQ h.hU.2.2.1 (hs))
  have cW1 : CO (d1 (W · s)) Q1 :=
   (slQ h.hW.2.2.1 (hs))
  have cUt : CO (fun x=>deriv (U x) s) Q1 :=
   (slQ h.hU.2.2.2.2.2 (hs))
  have hU1cd : CD ℝ 1 (d1 (U · s)) Q1 :=
   (h.hU.2.1 s hs).derivWithin (udQ) (by norm_num)
  have hW1cd : CD ℝ 1 (d1 (W · s)) Q1 :=
   (h.hW.2.1 s hs).derivWithin (udQ) (by norm_num)
  have hfl := fqAv (F := fun x=>d1 (U · s) x - U x s*d1 (W · s) x)
   (G := fun x=>deriv (U x) s) (cU1.sub (cU.mul cW1)) cUt (fun x hx=>by
    have hdU := hdQ ((h.hU.2.1 s hs).of_le (by norm_num)) hx
    have hdU1 := hdQ hU1cd hx
    have hdW1 := hdQ hW1cd hx
    have heq : (fun r=>4*r*(d1 (U · s) r - U r s*d1 (W · s) r)) =
      fun r=>4*r*d1 (U · s) r - 4*r*U r s*d1 (W · s) r := by ext r;ring
    rw [heq]
    refine ((((hdI x).const_mul 4).mul hdU1).sub
     ((((hdI x).const_mul 4).mul hdU).mul hdW1)).congr_deriv ?_
    rw [(h.pde_Q1 hs x ⟨hx.1.le,hx.2.le⟩).1]
    simp only [pMa,id_eq,d2,d1];ring) q hq
  linarith
 let Gη (η q : ℝ) : ℝ :=
  (∫ s in η..t,exp (-(t - s))*U q s*d1 (W · s) q) +
  (1 / 4)*∫ θ in (0:ℝ)..1,
   (U (θ*q) t - exp (-(t - η))*U (θ*q) η - V (θ*q) t+exp (-(t - η))*V (θ*q) η)
 have hVq_eq_Gη : ∀ η ∈ Ioo (0:ℝ) t,∀ q ∈ Qo,
   d1 (V · t) q - exp (-(t - η))*d1 (V · η) q=Gη η q := by
  intro η hη q hq
  have hqQ : q ∈ Q1 := ⟨hq.1.le,hq.2.le⟩
  have hsub : Icc η t ⊆ Ioo 0 S := fun s hs=>⟨lLl hη.1 hs.1,lLt hs.2 ht.2⟩
  rw [hVq_duh_η η hη q hq]
  have hcongr : (∫ s in η..t,exp (-(t - s))*d1 (U · s) q) =
    ∫ s in η..t,(exp (-(t - s))*U q s*d1 (W · s) q +
     (1 / 4)*∫ θ in (0:ℝ)..1,exp (-(t - s))*deriv (U (θ*q)) s) := by
   refine iCg fun s hs=>?_
   have hs' : s ∈ Icc η t := by simpa [uOl hη.2.le] using hs
   rw [hUq_flux s (hsub hs') q hqQ,iCm];ring
  rw [hcongr]
  have c1 : CO (fun s=>exp (-(t - s))*U q s*d1 (W · s) q) (Icc η t) :=
   ((coExp.comp ((cCn (y := t)).sub cId).neg).continuousOn.mul
    (h.hU.1.comp (cCn.prodMk cId).continuousOn (fun _ hs=>⟨hqQ,iicS (hsub hs)⟩))).mul
    (h.hW.2.2.1.comp (cCn.prodMk cId).continuousOn (fun _ hs=>⟨hqQ,hsub hs⟩))
  have cUt_sθ : CO (uncurry fun s θ=>exp (-(t - s))*deriv (U (θ*q)) s) (Icc η t ×ˢ Q1) := by
   have c1' : CO (fun p : ℝ × ℝ=>exp (-(t - p.1))) (Icc η t ×ˢ Q1) :=
    (coExp.comp ((cCn (y := t)).sub cF).neg).continuousOn
   have c2' : CO (fun p : ℝ × ℝ=>deriv (U (p.2*q)) p.1) (Icc η t ×ˢ Q1) :=
    h.hU.2.2.2.2.2.comp ((cS.mul (cCn (y := q))).prodMk cF).continuousOn
     (fun p hp=>⟨⟨show 0 ≤ p.2*q by nlinarith [hp.2.1,hqQ.1],
      show p.2*q ≤ 1 by nlinarith [hp.2.1,hp.2.2,hqQ.1,hqQ.2]⟩,hsub hp.1⟩)
   exact c1'.mul c2'
  have c2 : CO (fun s=>(1 / 4)*∫ θ in (0:ℝ)..1,exp (-(t - s))*deriv (U (θ*q)) s) (Icc η t) :=
   coC.mul (cIip hη.2.le z1 cUt_sθ)
  rw [iAd (c1.intervalIntegrable_of_Icc hη.2.le)
    (c2.intervalIntegrable_of_Icc hη.2.le),
   iCm,
   iiSw hη.2.le z1 cUt_sθ]
  dsimp only [Gη];congr 2
  refine iCg fun θ hθ=>?_
  have hθQ : θ ∈ Q1 := by simpa [Q1,uOl z1] using hθ
  have hθq : θ*q ∈ Q1 := ⟨by nlinarith [hθQ.1,hqQ.1],by nlinarith [hθQ.1,hθQ.2,hqQ.1,hqQ.2]⟩
  have cA : CO (fun s=>exp (-(t - s))*U (θ*q) s) (Icc η t) :=
   (coExp.comp ((cCn (y := t)).sub cId).neg).continuousOn.mul
    (h.hU.1.comp (cCn.prodMk cId).continuousOn (fun _ hs=>⟨hθq,iicS (hsub hs)⟩))
  have cB : CO (fun s=>exp (-(t - s))*deriv (U (θ*q)) s) (Icc η t) :=
   (coExp.comp ((cCn (y := t)).sub cId).neg).continuousOn.mul
    (h.hU.2.2.2.2.2.comp (cCn.prodMk cId).continuousOn (fun _ hs=>⟨hθq,hsub hs⟩))
  have hftc := ftcI hη.2.le cA
   (fun s hs=>by
    have hsI := hsub (iicC hs)
    have hdU : HasDerivAt (U (θ*q)) (deriv (U (θ*q)) s) s :=
     (((h.hU.2.2.2.2.1 (θ*q) hθq).contDiffAt (ioO.mem_nhds hsI)).differentiableAt (by norm_num)).hasDerivAt
    have hdE : HasDerivAt (fun r=>exp (-(t - r))) (exp (-(t - s))) s := by
     have h1 : HasDerivAt (fun r=>-(t - r)) 1 s := (((hdI s).const_sub t).neg).congr_deriv (by ring)
     simpa using h1.exp
    exact (hdE.mul hdU).congr_deriv (by simp only [Pi.add_apply]))
   ((cA.add cB).intervalIntegrable_of_Icc hη.2.le)
  simp only [Pi.add_apply] at hftc
  rw [iAd (cA.intervalIntegrable_of_Icc hη.2.le)
    (cB.intervalIntegrable_of_Icc hη.2.le)] at hftc
  simp only [sS,neg_zero,Real.exp_zero,oM] at hftc
  have hVd := hV_duh_η η hη (θ*q) hθq
  linarith
 let G0 (q : ℝ) : ℝ :=
  (∫ s in (0:ℝ)..t,exp (-(t - s))*U q s*d1 (W · s) q) +
  (1 / 4)*∫ θ in (0:ℝ)..1,
   (U (θ*q) t - exp (-t)*U₀ (θ*q) - V (θ*q) t+exp (-t)*V₀ (θ*q))
 have hsub0t : Icc (0:ℝ) t ⊆ Ico 0 S := fun s hs=>⟨hs.1,lLt hs.2 ht.2⟩
 have cUWq_all : CO (uncurry fun q s=>exp (-(t - s))*U q s*d1 (W · s) q) (Q1 ×ˢ Icc 0 t) :=
  ((coExp.comp ((cCn (y := t)).sub cS).neg).continuousOn.mul
   (h.hU.1.mono (pmR hsub0t))).mul (h.hW_d1J.mono (pmR hsub0t))
 have hG0_cont : CO G0 Q1 := by
  have c1 : CO (fun q=>∫ s in (0:ℝ)..t,exp (-(t - s))*U q s*d1 (W · s) q) Q1 :=
   cIip z1 ht.1.le cUWq_all
  have c2_in : CO (uncurry fun q θ =>
    U (θ*q) t - exp (-t)*U₀ (θ*q) - V (θ*q) t+exp (-t)*V₀ (θ*q)) (Q1 ×ˢ Q1) := by
   have hmul_mem : ∀ p : ℝ × ℝ,p ∈ Q1 ×ˢ Q1 → p.2*p.1 ∈ Q1 := fun p hp =>
    ⟨by nlinarith [hp.1.1,hp.2.1],by nlinarith [hp.1.1,hp.1.2,hp.2.1,hp.2.2]⟩
   have hUt : CO (fun p : ℝ × ℝ=>U (p.2*p.1) t) (Q1 ×ˢ Q1) :=
    (h.hU.2.1 t ht).continuousOn.comp (cS.mul cF).continuousOn hmul_mem
   have hU0 : CO (fun p : ℝ × ℝ=>U₀ (p.2*p.1)) (Q1 ×ˢ Q1) :=
    h.hU₀.continuousOn.comp (cS.mul cF).continuousOn hmul_mem
   have hVt : CO (fun p : ℝ × ℝ=>V (p.2*p.1) t) (Q1 ×ˢ Q1) :=
    (h.hV_sp t ht).continuousOn.comp (cS.mul cF).continuousOn hmul_mem
   have hV0 : CO (fun p : ℝ × ℝ=>V₀ (p.2*p.1)) (Q1 ×ˢ Q1) :=
    h.hV₀.continuousOn.comp (cS.mul cF).continuousOn hmul_mem
   exact ((hUt.sub (coC.mul hU0)).sub hVt).add (coC.mul hV0)
  have c2 : CO (fun q=>(1 / 4)*∫ θ in (0:ℝ)..1,
    (U (θ*q) t - exp (-t)*U₀ (θ*q) - V (θ*q) t+exp (-t)*V₀ (θ*q))) Q1 :=
   coC.mul (cIip z1 z1 c2_in)
  exact c1.add c2
 have hV_int_eq : ∀ q₁ q₂,q₁ ∈ Q1 → q₂ ∈ Q1 → q₁ ≤ q₂ →
   V q₂ t - V q₁ t - exp (-t)*(V₀ q₂ - V₀ q₁)=∫ q in q₁..q₂,G0 q := by
  intro q₁ q₂ hq1 hq2 hq12
  have hsubq : Icc q₁ q₂ ⊆ Q1 := fun q hq=>⟨hq1.1.trans hq.1,hq.2.trans hq2.2⟩
  have hη_eq : ∀ η ∈ Ioo (0:ℝ) t,
    (V q₂ t - exp (-(t - η))*V q₂ η) - (V q₁ t - exp (-(t - η))*V q₁ η) =
     ∫ q in q₁..q₂,Gη η q := by
   intro η hη
   have hGη_c : CO (Gη η) Q1 := by
    have c1 : CO (fun q=>∫ s in η..t,exp (-(t - s))*U q s*d1 (W · s) q) Q1 :=
     cIip z1 hη.2.le
      (cUWq_all.mono (pmR fun s hs=>⟨hη.1.le.trans hs.1,hs.2⟩))
    have hmul_mem : ∀ p : ℝ × ℝ,p ∈ Q1 ×ˢ Q1 → p.2*p.1 ∈ Q1 := fun p hp =>
     ⟨by nlinarith [hp.1.1,hp.2.1],by nlinarith [hp.1.1,hp.1.2,hp.2.1,hp.2.2]⟩
    have hUt : CO (fun p : ℝ × ℝ=>U (p.2*p.1) t) (Q1 ×ˢ Q1) :=
     (h.hU.2.1 t ht).continuousOn.comp (cS.mul cF).continuousOn hmul_mem
    have hUη : CO (fun p : ℝ × ℝ=>U (p.2*p.1) η) (Q1 ×ˢ Q1) :=
     (h.hU.2.1 η ⟨hη.1,hη.2.trans ht.2⟩).continuousOn.comp (cS.mul cF).continuousOn hmul_mem
    have hVt : CO (fun p : ℝ × ℝ=>V (p.2*p.1) t) (Q1 ×ˢ Q1) :=
     (h.hV_sp t ht).continuousOn.comp (cS.mul cF).continuousOn hmul_mem
    have hVη : CO (fun p : ℝ × ℝ=>V (p.2*p.1) η) (Q1 ×ˢ Q1) :=
     (h.hV_sp η ⟨hη.1,hη.2.trans ht.2⟩).continuousOn.comp (cS.mul cF).continuousOn hmul_mem
    have c2 : CO (fun q=>(1 / 4)*∫ θ in (0:ℝ)..1,
      (U (θ*q) t - exp (-(t - η))*U (θ*q) η - V (θ*q) t+exp (-(t - η))*V (θ*q) η)) Q1 :=
     coC.mul (cIip z1 z1
      (((hUt.sub (coC.mul hUη)).sub hVt).add (coC.mul hVη)))
    exact c1.add c2
   have hftc := ftcI hq12
    (((h.hV_sp t ht).continuousOn.sub (coC.mul (h.hV_sp η ⟨hη.1,hη.2.trans ht.2⟩).continuousOn)).mono hsubq)
    (fun q hq=>by
     have hqQo : q ∈ Qo := ⟨lLt hq1.1 hq.1,lLl hq.2 hq2.2⟩
     have hd1 := hdQ (h.hV_sp t ht) hqQo
     have hd2 := hdQ (h.hV_sp η ⟨hη.1,hη.2.trans ht.2⟩) hqQo
     rw [← hVq_eq_Gη η hη q hqQo]
     exact hd1.sub (hd2.const_mul _))
    ((hGη_c.mono hsubq).intervalIntegrable_of_Icc hq12)
   exact hftc.symm
  have h0_id : Tendsto (fun η : ℝ=>η) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nWl
  have hV0_lim : ∀ x ∈ Q1,Tendsto (fun η=>V x η) (𝓝[>] 0) (𝓝 (V₀ x)) := by
   intro x hx
   have hmem : ∀ᶠ η in 𝓝[>] (0:ℝ),(x,η) ∈ Q1 ×ˢ Ico 0 S := by
    filter_upwards [iMn h.hS] with η hη;exact ⟨hx,iicS hη⟩
   have h1 : Tendsto (fun η=>V x η) (𝓝[>] 0) (𝓝 (V x 0)) :=
    (h.hV_cont (x,0) ⟨hx,⟨le_rfl,h.hS⟩⟩).tendsto.comp
     (tNw _ (Tendsto.prodMk_nhds (tCn (x := x)) h0_id) hmem)
   rwa [(h.ini_Q1 x hx).2.1] at h1
  have hexp_lim : Tendsto (fun η : ℝ=>exp (-(t - η))) (𝓝[>] 0) (𝓝 (exp (-t))) := by
   have hc : ContinuousAt (fun η : ℝ=>exp (-(t - η))) 0 := by fun_prop
   have h1 := hc.tendsto.mono_left (nWl (s := Ioi (0:ℝ)))
   simpa using h1
  have hlimL : Tendsto (fun η=>(V q₂ t - exp (-(t - η))*V q₂ η) - (V q₁ t - exp (-(t - η))*V q₁ η))
    (𝓝[>] 0) (𝓝 (V q₂ t - V q₁ t - exp (-t)*(V₀ q₂ - V₀ q₁))) := by
   have h1 := ((tCn (x := V q₂ t)).sub (hexp_lim.mul (hV0_lim q₂ hq2))).sub
    ((tCn (x := V q₁ t)).sub (hexp_lim.mul (hV0_lim q₁ hq1)))
   have hEq : V q₂ t - exp (-t)*V₀ q₂ - (V q₁ t - exp (-t)*V₀ q₁)=V q₂ t - V q₁ t - exp (-t)*(V₀ q₂ - V₀ q₁) := by ring
   rwa [hEq] at h1
  have hlimR : Tendsto (fun η=>∫ q in q₁..q₂,Gη η q) (𝓝[>] 0) (𝓝 (∫ q in q₁..q₂,G0 q)) := by
   let half := t / 2
   have hhalf : 0 < half := hfP ht.1
   have hGη_joint : CO (uncurry fun η q=>Gη η q) (Icc 0 half ×ˢ Icc q₁ q₂) := by
    have c1 : CO (fun p : ℝ × ℝ=>∫ s in p.1..t,exp (-(t - s))*U p.2 s*d1 (W · s) p.2)
      (Icc 0 half ×ˢ Icc q₁ q₂) := by
     have cswap : CO (uncurry fun p : ℝ × ℝ=>fun s : ℝ=>exp (-(t - s))*U p.2 s*d1 (W · s) p.2)
       ((Icc 0 half ×ˢ Icc q₁ q₂) ×ˢ Icc 0 t) :=
      cUWq_all.comp ((cS.comp cF).prodMk cS).continuousOn
       (fun x hx=>⟨hsubq hx.1.2,hx.2⟩)
     let k (p : ℝ × ℝ) (s : ℝ) : ℝ :=
      exp (-(t - min t (max 0 s)))*U (min 1 (max 0 p.2)) (min t (max 0 s)) *
       d1 (W · (min t (max 0 s))) (min 1 (max 0 p.2))
     have ck : Continuous (uncurry k) := cUWq_all.comp_continuous
      ((cCn.min (cCn.max (cS.comp cF))).prodMk
       (cCn.min (cCn.max cS)))
      (fun x=>⟨⟨le_min (by norm_num) (lMl _ _),mnL _ _⟩,
       ⟨le_min ht.1.le (lMl _ _),mnL _ _⟩⟩)
     have ci1 := cPp (μ := volume) (a₀ := (0:ℝ))
      ck (cCn (y := t))
     have ci2 := cPp (μ := volume) (a₀ := (0:ℝ))
      ck cF
     refine (ci1.sub ci2).continuousOn.congr fun p hp=>?_
     have hp1t : p.1 ≤ t := by dsimp [half] at hp;linarith [hp.1.2,ht.1]
     have hqQ := hsubq hp.2
     have hcongr1 : (∫ s in (0:ℝ)..t,k p s)=∫ s in (0:ℝ)..t,exp (-(t - s))*U p.2 s*d1 (W · s) p.2 := by
      refine iCg fun s hs=>?_
      have hs' : s ∈ Icc 0 t := by simpa [uOl ht.1.le] using hs
      simp [k,max_eq_right hqQ.1,min_eq_right hqQ.2,max_eq_right hs'.1,min_eq_right hs'.2]
     have hcongr2 : (∫ s in (0:ℝ)..p.1,k p s)=∫ s in (0:ℝ)..p.1,exp (-(t - s))*U p.2 s*d1 (W · s) p.2 := by
      refine iCg fun s hs=>?_
      have hs' : s ∈ Icc 0 p.1 := by simpa [uOl hp.1.1] using hs
      simp [k,max_eq_right hqQ.1,min_eq_right hqQ.2,max_eq_right hs'.1,min_eq_right (hs'.2.trans hp1t)]
     have cSlice : CO (fun s=>exp (-(t - s))*U p.2 s*d1 (W · s) p.2) (Icc 0 t) :=
      cUWq_all.comp (cCn.prodMk cId).continuousOn (fun _ hs=>⟨hqQ,hs⟩)
     have hmem : p.1 ∈ uIcc 0 t := by rw [uOl ht.1.le];exact ⟨hp.1.1,hp1t⟩
     have hsp := iAa
      ((cSlice.intervalIntegrable_of_Icc ht.1.le).mono_set (uSu lMu hmem))
      ((cSlice.intervalIntegrable_of_Icc ht.1.le).mono_set (uSu hmem rMu))
     dsimp only [Pi.sub_apply]
     linarith
    have c2 : CO (fun p : ℝ × ℝ=>(1 / 4)*∫ θ in (0:ℝ)..1,
      (U (θ*p.2) t - exp (-(t - p.1))*U (θ*p.2) p.1 - V (θ*p.2) t+exp (-(t - p.1))*V (θ*p.2) p.1))
      (Icc 0 half ×ˢ Icc q₁ q₂) := by
     have cIn : CO (uncurry fun p : ℝ × ℝ=>fun θ : ℝ =>
       U (θ*p.2) t - exp (-(t - p.1))*U (θ*p.2) p.1 - V (θ*p.2) t+exp (-(t - p.1))*V (θ*p.2) p.1)
       ((Icc 0 half ×ˢ Icc q₁ q₂) ×ˢ Q1) := by
      have hmul_mem : ∀ x : (ℝ × ℝ) × ℝ,x ∈ (Icc 0 half ×ˢ Icc q₁ q₂) ×ˢ Q1 → x.2*x.1.2 ∈ Q1 := fun x hx =>
       ⟨by nlinarith [hx.2.1,(hsubq hx.1.2).1],by nlinarith [hx.2.1,hx.2.2,(hsubq hx.1.2).1,(hsubq hx.1.2).2]⟩
      have hη_mem : ∀ x : (ℝ × ℝ) × ℝ,x ∈ (Icc 0 half ×ˢ Icc q₁ q₂) ×ˢ Q1 → x.1.1 ∈ Ico 0 S := fun x hx =>
       ⟨hx.1.1.1,by dsimp [half] at hx;linarith [hx.1.1.2,ht.1,ht.2]⟩
      have hUt : CO (fun x : (ℝ × ℝ) × ℝ=>U (x.2*x.1.2) t) ((Icc 0 half ×ˢ Icc q₁ q₂) ×ˢ Q1) :=
       (h.hU.2.1 t ht).continuousOn.comp (cS.mul (cS.comp cF)).continuousOn hmul_mem
      have hUη : CO (fun x : (ℝ × ℝ) × ℝ=>U (x.2*x.1.2) x.1.1) ((Icc 0 half ×ˢ Icc q₁ q₂) ×ˢ Q1) :=
       h.hU.1.comp ((cS.mul (cS.comp cF)).prodMk (cF.comp cF)).continuousOn
        (fun x hx=>⟨hmul_mem x hx,hη_mem x hx⟩)
      have hVt : CO (fun x : (ℝ × ℝ) × ℝ=>V (x.2*x.1.2) t) ((Icc 0 half ×ˢ Icc q₁ q₂) ×ˢ Q1) :=
       (h.hV_sp t ht).continuousOn.comp (cS.mul (cS.comp cF)).continuousOn hmul_mem
      have hVη : CO (fun x : (ℝ × ℝ) × ℝ=>V (x.2*x.1.2) x.1.1) ((Icc 0 half ×ˢ Icc q₁ q₂) ×ˢ Q1) :=
       h.hV_cont.comp ((cS.mul (cS.comp cF)).prodMk (cF.comp cF)).continuousOn
        (fun x hx=>⟨hmul_mem x hx,hη_mem x hx⟩)
      have hE : CO (fun x : (ℝ × ℝ) × ℝ=>exp (-(t - x.1.1))) ((Icc 0 half ×ˢ Icc q₁ q₂) ×ˢ Q1) :=
       (coExp.comp ((cCn (y := t)).sub (cF.comp cF)).neg).continuousOn
      exact ((hUt.sub (hE.mul hUη)).sub hVt).add (hE.mul hVη)
     let clamp (p : ℝ × ℝ) (θ : ℝ) : (ℝ × ℝ) × ℝ :=
      ((min half (max 0 p.1),min q₂ (max q₁ p.2)),min 1 (max 0 θ))
     have hcl_c : Continuous (uncurry clamp) :=
      (((cCn.min (cCn.max (cF.comp cF))).prodMk
       (cCn.min (cCn.max (cS.comp cF)))).prodMk
       (cCn.min (cCn.max cS)))
     have hcl_m : ∀ x : (ℝ × ℝ) × ℝ,uncurry clamp x ∈ (Icc 0 half ×ˢ Icc q₁ q₂) ×ˢ Q1 := fun x =>
      ⟨⟨⟨le_min hhalf.le (lMl _ _),mnL _ _⟩,
       ⟨le_min hq12 (lMl _ _),mnL _ _⟩⟩,
       ⟨le_min (by norm_num) (lMl _ _),mnL _ _⟩⟩
     let k (p : ℝ × ℝ) (θ : ℝ) : ℝ :=
      (fun x : (ℝ × ℝ) × ℝ=>U (x.2*x.1.2) t - exp (-(t - x.1.1))*U (x.2*x.1.2) x.1.1 -
       V (x.2*x.1.2) t+exp (-(t - x.1.1))*V (x.2*x.1.2) x.1.1) (clamp p θ)
     have ck : Continuous (uncurry k) := cIn.comp_continuous hcl_c hcl_m
     have ci := cPp (μ := volume)
      (a₀ := 0) ck (cCn (y := (1:ℝ)))
     refine ((coC (c := (1 / 4 : ℝ))).mul ci.continuousOn).congr fun p hp=>?_
     congr 1;refine iCg fun θ hθ=>?_
     have hθQ : θ ∈ Q1 := by simpa [Q1,uOl z1] using hθ
     simp [k,clamp,max_eq_right hp.1.1,min_eq_right hp.1.2,max_eq_right hp.2.1,min_eq_right hp.2.2,
      max_eq_right hθQ.1,min_eq_right hθQ.2]
    exact c1.add c2
   have hInt_c : CO (fun η=>∫ q in q₁..q₂,Gη η q) (Icc 0 half) :=
    cIip hhalf.le hq12 hGη_joint
   have hmem : ∀ᶠ η in 𝓝[>] (0:ℝ),η ∈ Icc 0 half := by
    filter_upwards [iMn hhalf] with η hη;exact ⟨hη.1.le,hη.2.le⟩
   have hlim := (hInt_c 0 ⟨le_rfl,hhalf.le⟩).tendsto.comp
    (tNw _ h0_id hmem)
   have hG0_eq : (∫ q in q₁..q₂,Gη 0 q)=∫ q in q₁..q₂,G0 q := by
    refine iCg fun q hq=>?_
    have hqQ := hsubq (by simpa [uOl hq12] using hq)
    dsimp only [Gη,G0];rw [sZ];congr 2
    refine iCg fun θ hθ=>?_
    have hθQ : θ ∈ Q1 := by simpa [Q1,uOl z1] using hθ
    have hθq : θ*q ∈ Q1 := ⟨by nlinarith [hθQ.1,hqQ.1],by nlinarith [hθQ.1,hθQ.2,hqQ.1,hqQ.2]⟩
    rw [(h.ini_Q1 (θ*q) hθq).1,(h.ini_Q1 (θ*q) hθq).2.1]
   rw [hG0_eq] at hlim
   exact hlim.congr (fun _=>rfl)
  have hev : (fun η=>(V q₂ t - exp (-(t - η))*V q₂ η) - (V q₁ t - exp (-(t - η))*V q₁ η)) =ᶠ[𝓝[>] 0]
    fun η=>∫ q in q₁..q₂,Gη η q := by
   filter_upwards [iMn ht.1] with η hη;exact hη_eq η hη
  exact tendsto_nhds_unique (hlimL.congr' hev) hlimR
 have hVq_eq : ∀ q ∈ Q1,d1 (V · t) q=exp (-t)*d1 V₀ q+G0 q := by
  have hQo : EqOn (d1 (V · t)) (fun q=>exp (-t)*d1 V₀ q+G0 q) Qo := by
   intro q hq
   have hqQ : q ∈ Q1 := ⟨hq.1.le,hq.2.le⟩
   have hd1 : HasDerivAt (fun x=>V x t - V 0 t - exp (-t)*(V₀ x - V₀ 0))
     (d1 (V · t) q - exp (-t)*d1 V₀ q) q := by
    have h1 := (hdQ (h.hV_sp t ht) hq).sub_const (V 0 t)
    have h2 := ((hdQ h.hV₀ hq).sub_const (V₀ 0)).const_mul (exp (-t))
    exact h1.sub h2
   have hd2 : HasDerivAt (fun x=>∫ r in (0:ℝ)..x,G0 r) (G0 q) q :=
    iHdR
     ((ii1 hG0_cont).mono_set
      (uSu lMu (by rw [uOl z1];exact hqQ)))
     ((hG0_cont.mono iicC).stronglyMeasurableAtFilter ioO q hq)
     (hG0_cont.continuousAt (iCn hq.1 hq.2))
   have hev : (fun x=>V x t - V 0 t - exp (-t)*(V₀ x - V₀ 0)) =ᶠ[𝓝 q]
     fun x=>∫ r in (0:ℝ)..x,G0 r := by
    filter_upwards [iCn hq.1 hq.2] with x hx
    exact hV_int_eq 0 x ⟨le_rfl,by norm_num⟩ hx hx.1
   have hu := (hd1.congr_of_eventuallyEq hev.symm).unique hd2
   linarith
  have cLHS : CO (d1 (V · t)) Q1 :=
   (show CD ℝ 0 (d1 (V · t)) Q1 from
    (h.hV_sp t ht).derivWithin (udQ) (by norm_num)).continuousOn
  have cV0d : CO (d1 V₀) Q1 :=
   (show CD ℝ 0 (d1 V₀) Q1 from
    h.hV₀.derivWithin (udQ) (by norm_num)).continuousOn
  have cRHS : CO (fun q=>exp (-t)*d1 V₀ q+G0 q) Q1 :=
   (coC.mul cV0d).add hG0_cont
  have cl : closure Qo=Q1 := closure_Ioo (by norm_num : (0:ℝ) ≠ 1)
  intro q hq
  exact eoCl hQo cLHS cRHS iicC cl.ge hq
 intro q hq
 rw [hVq_eq q hq]
 have hb1 : |exp (-t)*d1 V₀ q| ≤ cV0_d1 := by
  rw [aM,aOp (eP _)]
  have hexp : exp (-t) ≤ 1 := eLo.mpr (by linarith [ht.1])
  calc exp (-t)*|d1 V₀ q| ≤ 1*cV0_d1 := mLm hexp (hV0_d1_bd q hq) (aNn _) zL1
       _ = cV0_d1 := oM _
 have hb2 : |∫ s in (0:ℝ)..t,exp (-(t - s))*U q s*d1 (W · s) q| ≤
   (CU / 4)*(2*C_Wa*√T+(C_Wb+CW_inf+CV)*T) := by
  have cInt : CO (fun s=>exp (-(t - s))*U q s*d1 (W · s) q) (Icc 0 t) :=
   cUWq_all.comp (cCn.prodMk cId).continuousOn (fun _ hs=>⟨hq,hs⟩)
  have hi : |∫ s in (0:ℝ)..t,exp (-(t - s))*U q s*d1 (W · s) q| ≤
    ∫ s in (0:ℝ)..t,|exp (-(t - s))*U q s*d1 (W · s) q| := by
   simpa [rNa] using
    nIl
     (f := fun s=>exp (-(t - s))*U q s*d1 (W · s) q) (μ := volume) ht.1.le
  have hdom_int : IntervalIntegrable (fun s : ℝ=>(CU / 4)*(C_Wa*s^(-(1 / 2 : ℝ))+(C_Wb+CW_inf+CV))) volume 0 t :=
   (((iiRp' (a := (0:ℝ)) (b := t) (by norm_num)).const_mul C_Wa).add
    iiC).const_mul (CU / 4)
  have hmono : (∫ s in (0:ℝ)..t,|exp (-(t - s))*U q s*d1 (W · s) q|) ≤
    ∫ s in (0:ℝ)..t,(CU / 4)*(C_Wa*s^(-(1 / 2 : ℝ))+(C_Wb+CW_inf+CV)) := by
   refine iMar ht.1.le
    (cInt.abs.intervalIntegrable_of_Icc ht.1.le) hdom_int ?_
   rw [← mRc iAc]
   filter_upwards [aRm mIo] with s hs
   have hsI : s ∈ Ioo 0 S := ⟨hs.1,hs.2.trans ht.2⟩
   rw [aM,aM,aOp (eP _),aOn (h.hpos q hq s hsI).1.le]
   have hexp : exp (-(t - s)) ≤ 1 := eLo.mpr (by linarith [hs.2])
   have hUle : U q s ≤ CU := (hUV_bd s (iicS hsI) q hq).1
   have hWle := hWq_bd s hsI q hq
   have hrp : C_Wa / √s=C_Wa*s^(-(1 / 2 : ℝ)) := by
    rw [sEr,rPn hs.1.le,div_eq_mul_inv]
   rw [hrp] at hWle
   have hprod : exp (-(t - s))*U q s ≤ CU := by
    calc exp (-(t - s))*U q s ≤ 1*CU := mLm hexp hUle (h.hpos q hq s hsI).1.le zL1
         _ = CU := oM _
   calc exp (-(t - s))*U q s*|d1 (W · s) q|
         ≤ CU*((1 / 4)*(C_Wa*s^(-(1 / 2 : ℝ))+C_Wb+CW_inf+CV)) :=
          mLm hprod hWle (aNn _) hCU
        _ = (CU / 4)*(C_Wa*s^(-(1 / 2 : ℝ))+(C_Wb+CW_inf+CV)) := by ring
  have hval : (∫ s in (0:ℝ)..t,(CU / 4)*(C_Wa*s^(-(1 / 2 : ℝ))+(C_Wb+CW_inf+CV))) =
    (CU / 4)*(2*C_Wa*√t+(C_Wb+CW_inf+CV)*t) := by
   have hi1 : IntervalIntegrable (fun s : ℝ=>C_Wa*s^(-(1 / 2 : ℝ))) volume 0 t :=
    (iiRp' (a := (0:ℝ)) (b := t) (by norm_num)).const_mul C_Wa
   rw [iCm,iAd hi1 iiC,
    iCm,iRp (Or.inl (by norm_num)),
    Real.zero_rpow (by norm_num),sZ,sEr,iCt,sEm]
   have hhalf : (-(1 / 2 : ℝ))+1=1 / 2 := by norm_num
   rw [hhalf];ring
  have htT : t ≤ T := ht.2.le.trans hST
  have hsqT : √t ≤ √T := sLs htT
  have hcomp : (CU / 4)*(2*C_Wa*√t+(C_Wb+CW_inf+CV)*t) ≤
    (CU / 4)*(2*C_Wa*√T+(C_Wb+CW_inf+CV)*T) :=
   mNl (by nlinarith) (by positivity)
  linarith
 have hb3 : |(1 / 4)*∫ θ in (0:ℝ)..1,
   (U (θ*q) t - exp (-t)*U₀ (θ*q) - V (θ*q) t+exp (-t)*V₀ (θ*q))| ≤
   (1 / 4)*(CU+cU0+CV+cV0) := by
  rw [aM,aOp (by norm_num : (0:ℝ) < 1 / 4)]
  have hnorm := nIc
   (f := fun θ=>U (θ*q) t - exp (-t)*U₀ (θ*q) - V (θ*q) t+exp (-t)*V₀ (θ*q))
   (a := (0:ℝ)) (b := 1) (C := CU+cU0+CV+cV0) (fun θ hθ=>by
    have hθI : θ ∈ Ioc (0:ℝ) 1 := by simpa [uIoc_of_le z1] using hθ
    have hθq : θ*q ∈ Q1 := ⟨by nlinarith [hθI.1,hq.1],by nlinarith [hθI.1,hθI.2,hq.1,hq.2]⟩
    rw [rNa]
    have hexp : exp (-t) ≤ 1 := eLo.mpr (by linarith [ht.1])
    have h1 : |U (θ*q) t| ≤ CU := by
     rw [aOn (h.hpos (θ*q) hθq t ht).1.le];exact (hUV_bd t (iicS ht) (θ*q) hθq).1
    have h2 : |exp (-t)*U₀ (θ*q)| ≤ cU0 := by
     rw [aM,aOp (eP _)]
     calc exp (-t)*|U₀ (θ*q)| ≤ 1*cU0 := mLm hexp (hU0_bd (θ*q) hθq) (aNn _) zL1
          _ = cU0 := oM _
    have h3 : |V (θ*q) t| ≤ CV := by
     rw [aOn (h.hpos (θ*q) hθq t ht).2.1.le];exact (hUV_bd t (iicS ht) (θ*q) hθq).2
    have h4 : |exp (-t)*V₀ (θ*q)| ≤ cV0 := by
     rw [aM,aOp (eP _)]
     calc exp (-t)*|V₀ (θ*q)| ≤ 1*cV0 := mLm hexp (hV0_bd (θ*q) hθq) (aNn _) zL1
          _ = cV0 := oM _
    have ht1 := aAl (U (θ*q) t - exp (-t)*U₀ (θ*q) - V (θ*q) t) (exp (-t)*V₀ (θ*q))
    have ht2 := abs_sub (U (θ*q) t - exp (-t)*U₀ (θ*q)) (V (θ*q) t)
    have ht3 := abs_sub (U (θ*q) t) (exp (-t)*U₀ (θ*q))
    linarith)
  rw [rNa] at hnorm
  simp only [sZ,abs_one,mO] at hnorm
  linarith
 dsimp only [G0,M_V1]
 have htri1 := aAl (exp (-t)*d1 V₀ q)
  ((∫ s in (0:ℝ)..t,exp (-(t - s))*U q s*d1 (W · s) q) +
   (1 / 4)*∫ θ in (0:ℝ)..1,
    (U (θ*q) t - exp (-t)*U₀ (θ*q) - V (θ*q) t+exp (-t)*V₀ (θ*q)))
 have htri2 := aAl (∫ s in (0:ℝ)..t,exp (-(t - s))*U q s*d1 (W · s) q)
  ((1 / 4)*∫ θ in (0:ℝ)..1,
   (U (θ*q) t - exp (-t)*U₀ (θ*q) - V (θ*q) t+exp (-t)*V₀ (θ*q)))
 linarith
end
end SogaStage12
namespace SogaStage3
open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal InnerProductSpace
open ResolventHeat DiskOperator SogaRadial SogaBridge SogaDuhamel SogaAPriori SogaAgmon SogaBootstrapCore SogaStage12
noncomputable section
theorem sReq {J : Set ℝ} {F : ℝ → ℝ → ℝ}
  (hF : CO (uncurry F) (Q1 ×ˢ J)) {t : ℝ} (ht : t ∈ J)
  (hcs : CO (F · t) Q1) :
  sR hF t=oR (F · t) hcs := by
 dsimp only [sR]
 rw [dif_pos ht]
theorem dQVq {a b h s Mv1 Mu1 : ℝ} (hh : 0 < h)
  (hs1 : a < s - h) (hs2 : s < b) (hMv1 : 0 ≤ Mv1) (hMu1 : 0 ≤ Mu1)
  {v u : ℝ → ℝ → ℝ}
  (hv_c : CO (uncurry v) (Q1 ×ˢ Ioo a b))
  (hu_c : CO (uncurry u) (Q1 ×ˢ Ioo a b))
  (hv_sp : ∀ τ ∈ Ioo a b,CD ℝ 1 (v · τ) Q1)
  (hu_sp : ∀ τ ∈ Ioo a b,CD ℝ 1 (u · τ) Q1)
  (hv_q : CO (fun p : ℝ × ℝ=>d1 (v · p.2) p.1) (Q1 ×ˢ Ioo a b))
  (hu_q : CO (fun p : ℝ × ℝ=>d1 (u · p.2) p.1) (Q1 ×ˢ Ioo a b))
  (hv_tm : ∀ q ∈ Q1,CD ℝ 1 (v q) (Ioo a b))
  (hveq : ∀ q ∈ Q1,∀ τ ∈ Ioo a b,deriv (v q) τ=-v q τ+u q τ)
  (hv_bd : ∀ τ ∈ Ioo a b,√(∫ q in (0:ℝ)..1,4*q*d1 (v · τ) q^2) ≤ Mv1)
  (hu_bd : ∀ τ ∈ Ioo a b,√(∫ q in (0:ℝ)..1,4*q*d1 (u · τ) q^2) ≤ Mu1) :
  √(∫ q in (0:ℝ)..1,4*q*d1 (dQ h v · s) q^2) ≤ Mv1+Mu1 := by
 have hsub : Icc (s - h) s ⊆ Ioo a b := fun τ hτ=>⟨lLl hs1 hτ.1,lLt hτ.2 hs2⟩
 have hle : s - h ≤ s := by linarith
 have hftc_v : ∀ q ∈ Q1,v q s - v q (s - h)=∫ τ in (s - h)..s,(-v q τ+u q τ) := by
  intro q hq
  have cR : CO (fun τ=>-v q τ+u q τ) (Icc (s - h) s) :=
   ((hv_c.comp (cCn.prodMk cId).continuousOn (fun _ hτ=>⟨hq,hsub hτ⟩)).neg).add
    (hu_c.comp (cCn.prodMk cId).continuousOn (fun _ hτ=>⟨hq,hsub hτ⟩))
  have h0 := ftcI hle
   (((hv_tm q hq).continuousOn).mono hsub)
   (fun τ hτ=>by
    have hτI := hsub (iicC hτ)
    have hd : HasDerivAt (v q) (deriv (v q) τ) τ :=
     (((hv_tm q hq).contDiffAt (ioO.mem_nhds hτI)).differentiableAt (by norm_num)).hasDerivAt
    rwa [hveq q hq τ hτI] at hd)
   (cR.intervalIntegrable_of_Icc hle)
  exact h0.symm
 have hdq_eq : ∀ q ∈ Q1,
   d1 (dQ h v · s) q=(1 / h)*∫ τ in (s - h)..s,(-d1 (v · τ) q+d1 (u · τ) q) := by
  have hQo : EqOn (d1 (dQ h v · s))
    (fun q=>(1 / h)*∫ τ in (s - h)..s,(-d1 (v · τ) q+d1 (u · τ) q)) Qo := by
   intro q hq
   let K : Set ℝ := Icc (q / 2) ((q+1) / 2)
   have hK_Qo : K ⊆ Qo := fun x hx=>⟨by linarith [hq.1,hx.1],by linarith [hq.2,hx.2]⟩
   have hK_Q1 : K ⊆ Q1 := hK_Qo.trans iicC
   have hnh : K ∈ 𝓝 q := iCn (by linarith [hq.1]) (by linarith [hq.2])
   have cD : CO (fun p : ℝ × ℝ=>-d1 (v · p.2) p.1+d1 (u · p.2) p.1) (Q1 ×ˢ Icc (s - h) s) :=
    ((hv_q.mono (pmR hsub)).neg).add (hu_q.mono (pmR hsub))
   obtain ⟨B,hB⟩ := (iCp.prod iCp).exists_bound_of_continuousOn cD
   have hae : ∀ᵐ τ ∂volume.restrict (Ioc (s - h) s),τ ∈ Icc (s - h) s :=
    (aRm mIc).mono fun _ hτ=>⟨hτ.1.le,hτ.2⟩
   have hdInt : HasDerivAt (fun x=>∫ τ in (s - h)..s,(-v x τ+u x τ))
     (∫ τ in (s - h)..s,(-d1 (v · τ) q+d1 (u · τ) q)) q := by
    simp only [iOl hle]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioc (s - h) s))
     (F := fun x τ=>-v x τ+u x τ)
     (F' := fun x τ=>-d1 (v · τ) x+d1 (u · τ) x)
     (bound := fun _=>B) hnh ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [hnh] with x hx
      have cX : CO (fun τ=>-v x τ+u x τ) (Icc (s - h) s) :=
       ((hv_c.comp (cCn.prodMk cId).continuousOn (fun _ hτ=>⟨hK_Q1 hx,hsub hτ⟩)).neg).add
        (hu_c.comp (cCn.prodMk cId).continuousOn (fun _ hτ=>⟨hK_Q1 hx,hsub hτ⟩))
      exact ((iiIoc hle).mp (cX.intervalIntegrable_of_Icc hle)).aestronglyMeasurable
    · have cQ : CO (fun τ=>-v q τ+u q τ) (Icc (s - h) s) :=
       ((hv_c.comp (cCn.prodMk cId).continuousOn (fun _ hτ=>⟨⟨hq.1.le,hq.2.le⟩,hsub hτ⟩)).neg).add
        (hu_c.comp (cCn.prodMk cId).continuousOn (fun _ hτ=>⟨⟨hq.1.le,hq.2.le⟩,hsub hτ⟩))
      exact (iiIoc hle).mp (cQ.intervalIntegrable_of_Icc hle)
    · have cDq : CO (fun τ=>-d1 (v · τ) q+d1 (u · τ) q) (Icc (s - h) s) :=
       cD.comp (cCn.prodMk cId).continuousOn (fun _ hτ=>⟨⟨hq.1.le,hq.2.le⟩,hτ⟩)
      exact ((iiIoc hle).mp (cDq.intervalIntegrable_of_Icc hle)).aestronglyMeasurable
    · filter_upwards [hae] with τ hτ;intro x hx;exact hB (x,τ) ⟨hK_Q1 hx,hτ⟩
    · exact integrableOn_const (hs := by rw [rVol];exact eOrNt)
    · filter_upwards [hae] with τ hτ;intro x hx
      exact (hdQ (hv_sp τ (hsub hτ)) (hK_Qo hx)).neg.add
       (hdQ (hu_sp τ (hsub hτ)) (hK_Qo hx))
   have hdLHS : HasDerivAt (fun x=>v x s - v x (s - h))
     (d1 (v · s) q - d1 (v · (s - h)) q) q :=
    (hdQ (hv_sp s (hsub ⟨hle,le_rfl⟩)) hq).sub
     (hdQ (hv_sp (s - h) (hsub ⟨le_rfl,hle⟩)) hq)
   have hev : (fun x=>v x s - v x (s - h)) =ᶠ[𝓝 q] fun x=>∫ τ in (s - h)..s,(-v x τ+u x τ) := by
    filter_upwards [iCn hq.1 hq.2] with x hx;exact hftc_v x hx
   have hu_eq := (hdLHS.congr_of_eventuallyEq hev.symm).unique hdInt
   rw [d1d (hv_sp s (hsub ⟨hle,le_rfl⟩)) (hv_sp (s - h) (hsub ⟨le_rfl,hle⟩)) q ⟨hq.1.le,hq.2.le⟩,
    hu_eq,div_eq_inv_mul,one_div]
  have cLHS : CO (d1 (dQ h v · s)) Q1 := by
   have c1 : CO (d1 (v · s)) Q1 :=
    hv_q.comp (cId.prodMk cCn).continuousOn (fun _ hq=>⟨hq,hsub ⟨hle,le_rfl⟩⟩)
   have c2 : CO (d1 (v · (s - h))) Q1 :=
    hv_q.comp (cId.prodMk cCn).continuousOn (fun _ hq=>⟨hq,hsub ⟨le_rfl,hle⟩⟩)
   exact ((c1.sub c2).div_const h).congr fun q hq =>
    d1d (hv_sp s (hsub ⟨hle,le_rfl⟩)) (hv_sp (s - h) (hsub ⟨le_rfl,hle⟩)) q hq
  have cD : CO (uncurry fun q τ=>-d1 (v · τ) q+d1 (u · τ) q) (Q1 ×ˢ Icc (s - h) s) :=
   ((hv_q.mono (pmR hsub)).neg).add (hu_q.mono (pmR hsub))
  have cRHS : CO (fun q=>(1 / h)*∫ τ in (s - h)..s,(-d1 (v · τ) q+d1 (u · τ) q)) Q1 :=
   coC.mul (cIip z1 hle cD)
  have cl : closure Qo=Q1 := closure_Ioo (by norm_num : (0:ℝ) ≠ 1)
  intro q hq;exact eoCl hQo cLHS cRHS iicC cl.ge hq
 have cSq : CO (uncurry fun q τ=>4*q*(-d1 (v · τ) q+d1 (u · τ) q)^2) (Q1 ×ˢ Icc (s - h) s) :=
  (coC.mul coF1).mul
   ((((hv_q.mono (pmR hsub)).neg).add (hu_q.mono (pmR hsub))).pow 2)
 have hpt : ∀ q ∈ Q1,4*q*d1 (dQ h v · s) q^2 ≤
   (1 / h)*∫ τ in (s - h)..s,4*q*(-d1 (v · τ) q+d1 (u · τ) q)^2 := by
  intro q hq
  rw [hdq_eq q hq]
  have cIn : CO (fun τ=>-d1 (v · τ) q+d1 (u · τ) q) (Icc (s - h) s) :=
   ((hv_q.comp (cCn.prodMk cId).continuousOn (fun _ hτ=>⟨hq,hsub hτ⟩)).neg).add
    (hu_q.comp (cCn.prodMk cId).continuousOn (fun _ hτ=>⟨hq,hsub hτ⟩))
  have hcs := sqIL hle cIn
  have hsub_eq : s - (s - h)=h := by ring
  rw [hsub_eq] at hcs
  rw [iCm]
  have hmul := mNl hcs (show 0 ≤ 4*q / h^2 by positivity [hq.1])
  have heq1 : 4*q*((1 / h)*∫ τ in (s - h)..s,(-d1 (v · τ) q+d1 (u · τ) q))^2 =
    (4*q / h^2)*(∫ τ in (s - h)..s,(-d1 (v · τ) q+d1 (u · τ) q))^2 := by ring
  have heq2 : (4*q / h^2)*(h*∫ τ in (s - h)..s,(-d1 (v · τ) q+d1 (u · τ) q)^2) =
    (1 / h)*(4*q*∫ τ in (s - h)..s,(-d1 (v · τ) q+d1 (u · τ) q)^2) := by
   field_simp [hh.ne']
  linarith
 have cLHS : CO (fun q=>4*q*d1 (dQ h v · s) q^2) Q1 := by
  have c1 : CO (d1 (v · s)) Q1 :=
   hv_q.comp (cId.prodMk cCn).continuousOn (fun _ hq=>⟨hq,hsub ⟨hle,le_rfl⟩⟩)
  have c2 : CO (d1 (v · (s - h))) Q1 :=
   hv_q.comp (cId.prodMk cCn).continuousOn (fun _ hq=>⟨hq,hsub ⟨le_rfl,hle⟩⟩)
  have cdq : CO (d1 (dQ h v · s)) Q1 :=
   ((c1.sub c2).div_const h).congr fun q hq =>
    d1d (hv_sp s (hsub ⟨hle,le_rfl⟩)) (hv_sp (s - h) (hsub ⟨le_rfl,hle⟩)) q hq
  exact (coC.mul coI).mul (cdq.pow 2)
 have cRHS : CO (fun q=>(1 / h)*∫ τ in (s - h)..s,4*q*(-d1 (v · τ) q+d1 (u · τ) q)^2) Q1 :=
  coC.mul (cIip z1 hle cSq)
 have hmono := iMo z1
  (ii1 cLHS)
  (ii1 cRHS) hpt
 rw [iCm,iiSw z1 hle cSq] at hmono
 have hslice : ∀ τ ∈ Icc (s - h) s,(∫ q in (0:ℝ)..1,4*q*(-d1 (v · τ) q+d1 (u · τ) q)^2) ≤ (Mv1+Mu1)^2 := by
  intro τ hτ
  have hτI := hsub hτ
  have cV1 : CO (fun q=>-2*√q*d1 (v · τ) q) Q1 :=
   (coC.mul coSq.continuousOn).mul
    ((slQ hv_q (hτI)))
  have cU1 : CO (fun q=>2*√q*d1 (u · τ) q) Q1 :=
   (coC.mul coSq.continuousOn).mul
    ((slQ hu_q (hτI)))
  have cSum : CO (fun q=>2*√q*(-d1 (v · τ) q+d1 (u · τ) q)) Q1 :=
   (cV1.add cU1).congr fun q _=>by simp only [Pi.add_apply];ring
  have hvec : oR (fun q=>2*√q*(-d1 (v · τ) q+d1 (u · τ) q)) cSum =
    oR (fun q=>-2*√q*d1 (v · τ) q) cV1+oR (fun q=>2*√q*d1 (u · τ) q) cU1 := by
   rw [← oRa cV1 cU1];exact oRc _ _ (fun _ _=>by ring)
  have hnV : ‖oR (fun q=>-2*√q*d1 (v · τ) q) cV1‖ ≤ Mv1 := by
   rw [← sSq (nNn _),noR]
   have hcongr : (∫ q in (0:ℝ)..1,(-2*√q*d1 (v · τ) q)^2)=∫ q in (0:ℝ)..1,4*q*d1 (v · τ) q^2 :=
    iCg fun q hq=>by
     have hq0 : 0 ≤ q := (by simpa [uOl z1] using hq : q ∈ Q1).1
     rw [mP,mP,sqS hq0];ring
   rw [hcongr];exact hv_bd τ hτI
  have hnU : ‖oR (fun q=>2*√q*d1 (u · τ) q) cU1‖ ≤ Mu1 := by
   rw [← sSq (nNn _),noR]
   have hcongr : (∫ q in (0:ℝ)..1,(2*√q*d1 (u · τ) q)^2)=∫ q in (0:ℝ)..1,4*q*d1 (u · τ) q^2 :=
    iCg fun q hq=>by
     have hq0 : 0 ≤ q := (by simpa [uOl z1] using hq : q ∈ Q1).1
     rw [mP,mP,sqS hq0];ring
   rw [hcongr];exact hu_bd τ hτI
  have htot : ‖oR (fun q=>2*√q*(-d1 (v · τ) q+d1 (u · τ) q)) cSum‖ ≤ Mv1+Mu1 := by
   rw [hvec];exact (nAl _ _).trans (aLa hnV hnU)
  have hsq := pL0 (nNn _) htot 2
  rw [noR] at hsq
  have hcongr : (∫ q in (0:ℝ)..1,(2*√q*(-d1 (v · τ) q+d1 (u · τ) q))^2) =
    ∫ q in (0:ℝ)..1,4*q*(-d1 (v · τ) q+d1 (u · τ) q)^2 :=
   iCg fun q hq=>by
    have hq0 : 0 ≤ q := (by simpa [uOl z1] using hq : q ∈ Q1).1
    rw [mP,mP,sqS hq0];ring
  rwa [hcongr] at hsq
 have hout := iMo hle
  ((cIQ cSq).intervalIntegrable_of_Icc hle)
  iiC hslice
 rw [iCt,sEm] at hout
 have hsub_eq : s - (s - h)=h := by ring
 rw [hsub_eq] at hout
 have hsq_bd : (∫ q in (0:ℝ)..1,4*q*d1 (dQ h v · s) q^2) ≤ (Mv1+Mu1)^2 := by
  have hmul := mNl hout (show 0 ≤ 1 / h by positivity)
  calc (∫ q in (0:ℝ)..1,4*q*d1 (dQ h v · s) q^2)
        ≤ (1 / h)*∫ τ in (s - h)..s,∫ q in (0:ℝ)..1,4*q*(-d1 (v · τ) q+d1 (u · τ) q)^2 := hmono
       _ ≤ (1 / h)*(h*(Mv1+Mu1)^2) := hmul
       _ = (Mv1+Mu1)^2 := by field_simp [hh.ne']
 exact (sLs hsq_bd).trans (by rw [sSq (by positivity)])
set_option maxHeartbeats 600000 in
theorem sB3d {S T δ CU MW M_LapW M_V1 C_D1 C_Ut2 M_Wt2 : ℝ}
  {U₀ V₀ W₀ : ℝ → ℝ} {U V W : ℝ → ℝ → ℝ} (h : Sol1D S U₀ V₀ W₀ U V W)
  (hδ : 0 < δ) (hST : S ≤ T) (h8δ : 8*δ < S)
  (hCU : 0 ≤ CU) (hMW : 0 ≤ MW) (hMLapW : 0 ≤ M_LapW) (hMV1 : 0 ≤ M_V1)
  (hCD1 : 0 ≤ C_D1) (hCUt2 : 0 ≤ C_Ut2) (hMWt2 : 0 ≤ M_Wt2)
  (hU_bd : ∀ t ∈ Ico 0 S,∀ q ∈ Q1,U q t ≤ CU)
  (hWq_bd : ∀ t ∈ Ioo 0 S,∀ q ∈ Q1,√q*|d1 (W · t) q| ≤ MW)
  (hWlap_pt : ∀ t ∈ Ico δ S,∀ q ∈ Q1,|L1 (W · t) q| ≤ M_LapW)
  (hVq_bd : ∀ t ∈ Ioo 0 S,∀ q ∈ Q1,|d1 (V · t) q| ≤ M_V1)
  (hDU_bd : ∀ s ∈ Ico (2*δ) S,(1 / 2)*∫ q in (0:ℝ)..1,4*q*d1 (U · s) q^2 ≤ C_D1)
  (hUt2_bd : ∀ b ∈ Ico (2*δ) S,(∫ s in (2*δ)..b,∫ q in (0:ℝ)..1,deriv (U q) s^2) ≤ C_Ut2)
  (hWt_L2 : ∀ τ ∈ Ioo 0 S,√(∫ q in (0:ℝ)..1,deriv (W q) τ^2) ≤ M_Wt2) :
  let M_gv1 := 2*M_V1+√(2*C_D1)
  let C_w_lap1 := (1 / δ)*M_Wt2+2*√T*M_gv1
  let M_w1 := C_w_lap1 / 4
  let M_F1 := 2*CU*M_w1
  let M_G1 := 2*M_w1*√(2*C_D1)+CU*C_w_lap1
  let K_u0_1 := (C_Ut2 / δ+2*M_F1^2*(T - 4*δ))*exp (8*MW^2*(T - 4*δ))
  let K_u1_1 := C_Ut2 / δ+(8*MW^2*K_u0_1+2*M_F1^2)*(T - 4*δ)
  let K_R0_1 := (3 / 2)*(M_LapW^2*K_u0_1+M_G1^2)
  let K_Du1 := (K_u1_1 / (2*δ)+K_R0_1*(T - 4*δ))*exp (12*MW^2*(T - 4*δ))
  let K_ut2_1 := 2*(K_u1_1 / (2*δ)+(12*MW^2*K_Du1+K_R0_1)*(T - 4*δ))
  let M_R1 := √(24*MW^2*K_Du1+2*K_R0_1)
  let K_uinf1 := (2+3 / (2*√δ))*√K_u0_1+(2*(T - 4*δ)+3*√(T - 4*δ))*M_R1
  ∀ hstep ∈ Ioo 0 δ,
   (∀ t ∈ Ico (4*δ) S,√(∫ q in (0:ℝ)..1,L1 (dQ hstep W · t) q^2) ≤ C_w_lap1 ∧
    ∀ q ∈ Q1,√q*|d1 (dQ hstep W · t) q| ≤ M_w1) ∧
   (∀ s ∈ Ico (5*δ) S,(∫ q in (0:ℝ)..1,dQ hstep U q s^2) ≤ K_u0_1) ∧
   (∀ s ∈ Ico (6*δ) S,(1 / 2)*∫ q in (0:ℝ)..1,4*q*d1 (dQ hstep U · s) q^2 ≤ K_Du1) ∧
   (∀ b ∈ Ico (6*δ) S,(∫ s in (6*δ)..b,∫ q in (0:ℝ)..1,deriv (dQ hstep U q) s^2) ≤ K_ut2_1) ∧
   (∀ t ∈ Ico (7*δ) S,∀ q ∈ Q1,|dQ hstep U q t| ≤ K_uinf1) := by
 intro M_gv1 C_w_lap1 M_w1 M_F1 M_G1 K_u0_1 K_u1_1 K_R0_1 K_Du1 K_ut2_1 M_R1 K_uinf1 hstep hh
 have hT : 0 < T := by linarith
 have hMgv1_nn : 0 ≤ M_gv1 := by dsimp [M_gv1];positivity
 have hCw_nn : 0 ≤ C_w_lap1 := by dsimp [C_w_lap1];positivity
 have hMw1_nn : 0 ≤ M_w1 := by dsimp [M_w1];positivity
 let u := dQ hstep U
 let v := dQ hstep V
 let w := dQ hstep W
 have hw_bounds : ∀ t ∈ Ico (4*δ) S,√(∫ q in (0:ℝ)..1,L1 (w · t) q^2) ≤ C_w_lap1 ∧
   ∀ q ∈ Q1,√q*|d1 (w · t) q| ≤ M_w1 := by
  have h3S : 3*δ < S := by linarith
  have hw_c21 : C21_1D (Ioo (3*δ) S) (Ico (3*δ) S) w := by
   have h0 : C21_1D (Ioo hstep S) (Ico hstep S) w := by simpa [zA] using C21d hh.1 h.hW
   have hsubI : Ioo (3*δ) S ⊆ Ioo hstep S := fun s hs=>⟨by linarith [hh.2,hs.1],hs.2⟩
   have hsubJ : Ico (3*δ) S ⊆ Ico hstep S := fun s hs=>⟨by linarith [hh.2,hs.1],hs.2⟩
   exact C21m hsubI hsubJ h0
  have hw_bc : ∀ s ∈ Ioo (3*δ) S,d1 (w · s) 1=0 := by
   intro s hs
   rw [d1d ((h.hW.2.1 s ⟨by linarith [hs.1],hs.2⟩).of_le (by norm_num))
    ((h.hW.2.1 (s - hstep) ⟨by linarith [hh.2,hs.1],by linarith [hh.1,hs.2]⟩).of_le (by norm_num))
    1 ⟨by norm_num,le_rfl⟩,
    (h.hbc s ⟨by linarith [hs.1],hs.2⟩).2,
    (h.hbc (s - hstep) ⟨by linarith [hh.2,hs.1],by linarith [hh.1,hs.2]⟩).2];ring
  have hv_c : CO (uncurry v) (Q1 ×ˢ Ico (3*δ) S) := by
   have c1 : CO (uncurry V) (Q1 ×ˢ Ico (3*δ) S) :=
    h.hV_cont.mono (pmR fun s hs=>⟨by linarith [hs.1],hs.2⟩)
   have c2 : CO (fun p : ℝ × ℝ=>V p.1 (p.2 - hstep)) (Q1 ×ˢ Ico (3*δ) S) :=
    h.hV_cont.comp (cF.prodMk (cS.sub (cCn (y := hstep)))).continuousOn
     (fun p hp=>⟨hp.1,⟨show 0 ≤ p.2 - hstep by linarith [hp.2.1,hh.2],
      show p.2 - hstep < S by linarith [hp.2.2,hh.1]⟩⟩)
   exact (c1.sub c2).div_const hstep
  have hweq : ∀ q ∈ Ico (0:ℝ) 1,∀ s ∈ Ioo (3*δ) S,deriv (w q) s=L1 (w · s) q - w q s+v q s := by
   intro q hq s hs
   have hs1 : s ∈ Ioo 0 S := ⟨by linarith [hs.1],hs.2⟩
   have hs2 : s - hstep ∈ Ioo 0 S := ⟨by linarith [hh.2,hs.1],by linarith [hh.1,hs.2]⟩
   rw [dtd hh.1 h.hW.2.2.2.2.1 ⟨hq.1,hq.2.le⟩ ⟨by linarith [hh.2,hs.1],hs.2⟩,
    L1d (h.hW.2.1 s hs1) (h.hW.2.1 (s - hstep) hs2) q ⟨hq.1,hq.2.le⟩,
    (h.hpde q hq s hs1).2.2,(h.hpde q hq (s - hstep) hs2).2.2]
   dsimp only [w,v,dQ];ring
  have hv_q_c : CO (uncurry fun q s=>-2*√q*d1 (v · s) q) (Q1 ×ˢ Ico (3*δ) S) := by
   have c1 : CO (fun p : ℝ × ℝ=>d1 (V · p.2) p.1) (Q1 ×ˢ Ico (3*δ) S) :=
    h.hV_d1c.mono (pmR fun s hs=>⟨by linarith [hs.1],hs.2⟩)
   have c2 : CO (fun p : ℝ × ℝ=>d1 (V · (p.2 - hstep)) p.1) (Q1 ×ˢ Ico (3*δ) S) :=
    h.hV_d1c.comp (cF.prodMk (cS.sub (cCn (y := hstep)))).continuousOn
     (fun p hp=>⟨hp.1,⟨show 0 < p.2 - hstep by linarith [hp.2.1,hh.2],
      show p.2 - hstep < S by linarith [hp.2.2,hh.1]⟩⟩)
   have cdv : CO (fun p : ℝ × ℝ=>d1 (v · p.2) p.1) (Q1 ×ˢ Ico (3*δ) S) :=
    ((c1.sub c2).div_const hstep).congr fun p hp =>
     d1d (h.hV_sp p.2 ⟨by linarith [hp.2.1],hp.2.2⟩)
      (h.hV_sp (p.2 - hstep) ⟨by linarith [hh.2,hp.2.1],by linarith [hh.1,hp.2.2]⟩) p.1 hp.1
   exact (coC.mul (coSq.continuousOn.comp coF1 fun _ hp=>hp.1)).mul cdv
  let gv : ℝ → H := sR hv_q_c
  have hgv_c : CO gv (Ico (3*δ) S) := coRt hv_q_c
  have hgv_bd : ∀ s ∈ Ico (3*δ) S,‖gv s‖ ≤ M_gv1 := by
   intro s hs
   have hcs : CO (fun q=>-2*√q*d1 (v · s) q) Q1 :=
    (slQ hv_q_c (hs))
   have hsr : gv s=oR (fun q=>-2*√q*d1 (v · s) q) hcs := sReq hv_q_c hs hcs
   rw [hsr,← sSq (nNn _),noR]
   have hcongr : (∫ q in (0:ℝ)..1,(-2*√q*d1 (v · s) q)^2)=∫ q in (0:ℝ)..1,4*q*d1 (v · s) q^2 :=
    iCg fun q hq=>by
     have hq0 : 0 ≤ q := (by simpa [uOl z1] using hq : q ∈ Q1).1
     rw [mP,mP,sqS hq0];ring
   rw [hcongr]
   have hsub2 : Ioo (2*δ) S ⊆ Ioo 0 S := fun τ hτ=>⟨by linarith [hτ.1],hτ.2⟩
   exact dQVq hh.1 (by linarith [hs.1,hh.2]) hs.2 (by positivity) (by positivity)
    (h.hV_cont.mono (pmR (hsub2.trans iicS)))
    (h.hU.1.mono (pmR (hsub2.trans iicS)))
    (fun τ hτ=>h.hV_sp τ (hsub2 hτ))
    (fun τ hτ=>(h.hU.2.1 τ (hsub2 hτ)).of_le (by norm_num))
    (h.hV_d1c.mono (pmR hsub2))
    (h.hU.2.2.1.mono (pmR hsub2))
    (fun q hq=>(h.hV_tm q hq).mono (hsub2.trans iicS))
    (fun q hq τ hτ=>(h.pde_Q1 (hsub2 hτ) q hq).2.1)
    (fun τ hτ=>by
     have hτ0 := hsub2 hτ
     have cV1 : CO (d1 (V · τ)) Q1 :=
      (slQ h.hV_d1c (hτ0))
     have c4V1 : CO (fun q=>4*q*d1 (V · τ) q^2) Q1 :=
      (coC.mul coI).mul (cV1.pow 2)
     have hm := iMo z1
      (ii1 c4V1)
      (iiC (c := 4*M_V1^2)) (fun q hq=>by
       have hb := hVq_bd τ hτ0 q hq
       have hsq : d1 (V · τ) q^2 ≤ M_V1^2 := by
        have := pL0 (aNn _) hb 2;rwa [sqA] at this
       nlinarith [hq.1,hq.2,sqN M_V1])
     simp only [iCt,sEm,sZ,oM] at hm
     have h4 : (2*M_V1)^2=4*M_V1^2 := by ring
     have hle : (∫ q in (0:ℝ)..1,4*q*d1 (V · τ) q^2) ≤ (2*M_V1)^2 := by linarith
     exact (sLs hle).trans (by rw [sSq (by positivity)]))
    (fun τ hτ=>sLs (by linarith [hDU_bd τ (iicS hτ)]))
  have hPV : ∀ s,∀ hs : s ∈ Ioo (3*δ) S,
    P (oR (v · s) ((slQ hv_c (iicS hs))))=(star B) (gv s) := by
   intro s hs
   have hvs_cd : CD ℝ 1 (v · s) Q1 :=
    ((h.hV_sp s ⟨by linarith [hs.1],hs.2⟩).sub
     (h.hV_sp (s - hstep) ⟨by linarith [hh.2,hs.1],by linarith [hh.1,hs.2]⟩)).div_const hstep
   have hcs : CO (fun q=>-2*√q*d1 (v · s) q) Q1 :=
    (slQ hv_q_c (iicS hs))
   have hsr : gv s=oR (fun q=>-2*√q*d1 (v · s) q) hcs :=
    sReq hv_q_c (iicS hs) hcs
   rw [hsr]
   have h1 := PoRB hvs_cd
   simpa using h1
  intro t ht
  have htI : t ∈ Ioo (3*δ) S := ⟨by linarith [ht.1],ht.2⟩
  have hduh := dWL2 h3S htI hw_c21 hw_bc hv_c hweq hgv_c hgv_bd hPV
  have hinit : √(∫ q in (0:ℝ)..1,w q (3*δ)^2) ≤ M_Wt2 :=
   L2d hh.1 hMWt2 h.hW.1 h.hW.2.2.2.2.1 h.hW.2.2.2.2.2 hWt_L2 (3*δ)
    ⟨by linarith [hh.2],h3S⟩
  have htd : δ ≤ t - 3*δ := by linarith [ht.1]
  have htT : t - 3*δ ≤ T := by linarith [ht.2,hST]
  have hinv : 1 / (t - 3*δ) ≤ 1 / δ := dNl zL1 hδ htd
  have hlap_bd : √(∫ q in (0:ℝ)..1,L1 (w · t) q^2) ≤ C_w_lap1 := by
   have h1 := mLm hinv hinit (sNn _) (by positivity)
   have h2 := mNr (mNl (sLs htT) (by norm_num : (0:ℝ) ≤ 2)) hMgv1_nn
   dsimp only [C_w_lap1];linarith
  refine ⟨hlap_bd,fun q hq=>?_⟩
  have hsq := sqdL (hw_c21.2.1 t htI) hq
  rw [aM,aOn (sNn q)] at hsq
  dsimp only [M_w1];linarith
 have hu_c21 : C21_1D (Ioo (4*δ) S) (Ico (4*δ) S) u := by
  have h0 : C21_1D (Ioo hstep S) (Ico hstep S) u := by simpa [zA] using C21d hh.1 h.hU
  have hsubI : Ioo (4*δ) S ⊆ Ioo hstep S := fun s hs=>⟨by linarith [hh.2,hs.1],hs.2⟩
  have hsubJ : Ico (4*δ) S ⊆ Ico hstep S := fun s hs=>⟨by linarith [hh.2,hs.1],hs.2⟩
  exact C21m hsubI hsubJ h0
 have hu_bc : ∀ s ∈ Ioo (4*δ) S,d1 (u · s) 1=0 := by
  intro s hs
  rw [d1d ((h.hU.2.1 s ⟨by linarith [hs.1],hs.2⟩).of_le (by norm_num))
   ((h.hU.2.1 (s - hstep) ⟨by linarith [hh.2,hs.1],by linarith [hh.1,hs.2]⟩).of_le (by norm_num))
   1 ⟨by norm_num,le_rfl⟩,
   (h.hbc s ⟨by linarith [hs.1],hs.2⟩).1,
   (h.hbc (s - hstep) ⟨by linarith [hh.2,hs.1],by linarith [hh.1,hs.2]⟩).1];ring
 have hW_c21 : C21_1D (Ioo (4*δ) S) (Ico (4*δ) S) W := by
  have hsubI : Ioo (4*δ) S ⊆ Ioo 0 S := fun s hs=>⟨by linarith [hs.1],hs.2⟩
  have hsubJ : Ico (4*δ) S ⊆ Ico 0 S := fun s hs=>⟨by linarith [hs.1],hs.2⟩
  exact C21m hsubI hsubJ h.hW
 let F1 (q s : ℝ) : ℝ := U q (s - hstep)*d1 (w · s) q
 let G1 (q s : ℝ) : ℝ := 4*q*d1 (U · (s - hstep)) q*d1 (w · s) q+U q (s - hstep)*L1 (w · s) q
 have hshI : ∀ s ∈ Ioo (4*δ) S,s - hstep ∈ Ioo 0 S := fun s hs=>⟨by linarith [hh.2,hs.1],by linarith [hh.1,hs.2]⟩
 have hw_c21_4 : C21_1D (Ioo (4*δ) S) (Ico (4*δ) S) w := by
  have h0 : C21_1D (Ioo hstep S) (Ico hstep S) w := by simpa [zA] using C21d hh.1 h.hW
  have hsubI : Ioo (4*δ) S ⊆ Ioo hstep S := fun s hs=>⟨by linarith [hh.2,hs.1],hs.2⟩
  have hsubJ : Ico (4*δ) S ⊆ Ico hstep S := fun s hs=>⟨by linarith [hh.2,hs.1],hs.2⟩
  exact C21m hsubI hsubJ h0
 have hF1_c : CO (uncurry F1) (Q1 ×ˢ Ioo (4*δ) S) :=
  (h.hU.1.comp (cF.prodMk (cS.sub (cCn (y := hstep)))).continuousOn
   (fun p hp=>⟨hp.1,iicS (hshI p.2 hp.2)⟩)).mul hw_c21_4.2.2.1
 have hG1_c : CO (uncurry G1) (Q1 ×ˢ Ioo (4*δ) S) := by
  have cUsh : CO (fun p : ℝ × ℝ=>U p.1 (p.2 - hstep)) (Q1 ×ˢ Ioo (4*δ) S) :=
   h.hU.1.comp (cF.prodMk (cS.sub (cCn (y := hstep)))).continuousOn
    (fun p hp=>⟨hp.1,iicS (hshI p.2 hp.2)⟩)
  have cU1sh : CO (fun p : ℝ × ℝ=>d1 (U · (p.2 - hstep)) p.1) (Q1 ×ˢ Ioo (4*δ) S) :=
   h.hU.2.2.1.comp (cF.prodMk (cS.sub (cCn (y := hstep)))).continuousOn
    (fun p hp=>⟨hp.1,hshI p.2 hp.2⟩)
  have cLapw : CO (fun p : ℝ × ℝ=>L1 (w · p.2) p.1) (Q1 ×ˢ Ioo (4*δ) S) :=
   coC.mul ((coF1.mul hw_c21_4.2.2.2.1).add hw_c21_4.2.2.1)
  exact (((coC.mul coF1).mul cU1sh).mul hw_c21_4.2.2.1).add (cUsh.mul cLapw)
 have hF1_bc : ∀ s ∈ Ioo (4*δ) S,F1 1 s=0 := by
  intro s hs
  have hw1 : d1 (w · s) 1=0 := by
   rw [d1d ((h.hW.2.1 s ⟨by linarith [hs.1],hs.2⟩).of_le (by norm_num))
    ((h.hW.2.1 (s - hstep) (hshI s hs)).of_le (by norm_num)) 1 ⟨by norm_num,le_rfl⟩,
    (h.hbc s ⟨by linarith [hs.1],hs.2⟩).2,(h.hbc (s - hstep) (hshI s hs)).2];ring
  dsimp only [F1];rw [hw1,mZ]
 have hFG1 : ∀ s ∈ Ioo (4*δ) S,∀ q ∈ Qo,HasDerivAt (fun x=>4*x*F1 x s) (G1 q s) q := by
  intro s hs q hq
  have hdU := hdQ ((h.hU.2.1 (s - hstep) (hshI s hs)).of_le (by norm_num)) hq
  have hw1cd : CD ℝ 1 (d1 (w · s)) Q1 :=
   (hw_c21_4.2.1 s hs).derivWithin (udQ) (by norm_num)
  have hdW1 := hdQ hw1cd hq
  have heqf : (fun x=>4*x*F1 x s)=fun x=>4*x*U x (s - hstep)*d1 (w · s) x := by
   ext x;dsimp only [F1];ring
  rw [heqf]
  refine ((((hdI q).const_mul 4).mul hdU).mul hdW1).congr_deriv ?_
  dsimp only [G1];simp only [pMa,id_eq,L1,d2,d1];ring
 have hueq : ∀ q ∈ Ico (0:ℝ) 1,∀ s ∈ Ioo (4*δ) S,
   deriv (u q) s=L1 (u · s) q - 4*q*d1 (u · s) q*d1 (W · s) q - u q s*L1 (W · s) q - G1 q s := by
  intro q hq s hs
  have hs1 : s ∈ Ioo 0 S := ⟨by linarith [hs.1],hs.2⟩
  have hs2 : s - hstep ∈ Ioo 0 S := hshI s hs
  have hqQ : q ∈ Q1 := ⟨hq.1,hq.2.le⟩
  rw [dtd hh.1 h.hU.2.2.2.2.1 hqQ ⟨by linarith [hh.2,hs.1],hs.2⟩,
   L1d (h.hU.2.1 s hs1) (h.hU.2.1 (s - hstep) hs2) q hqQ,
   d1d ((h.hU.2.1 s hs1).of_le (by norm_num)) ((h.hU.2.1 (s - hstep) hs2).of_le (by norm_num)) q hqQ,
   (h.hpde q hq s hs1).1,(h.hpde q hq (s - hstep) hs2).1]
  dsimp only [G1,u,w]
  rw [d1d ((h.hW.2.1 s hs1).of_le (by norm_num)) ((h.hW.2.1 (s - hstep) hs2).of_le (by norm_num)) q hqQ,
   L1d (h.hW.2.1 s hs1) (h.hW.2.1 (s - hstep) hs2) q hqQ]
  dsimp only [dQ,L1];ring
 have hF1_bd : ∀ s ∈ Ioo (4*δ) S,√(∫ q in (0:ℝ)..1,4*q*F1 q s^2) ≤ M_F1 := by
  intro s hs
  have cFs : CO (F1 · s) Q1 :=
   (slQ hF1_c (hs))
  have c4F1 : CO (fun q=>4*q*F1 q s^2) Q1 :=
   (coC.mul coI).mul (cFs.pow 2)
  have hmono := iMo z1
   (ii1 c4F1)
   (iiC (c := M_F1^2)) (fun q hq=>by
    have hU0 : 0 ≤ U q (s - hstep) := (h.hpos q hq (s - hstep) (hshI s hs)).1.le
    have hUle : U q (s - hstep) ≤ CU := hU_bd (s - hstep) (iicS (hshI s hs)) q hq
    have hUsq : U q (s - hstep)^2 ≤ CU^2 := pL0 hU0 hUle 2
    have hw1 := (hw_bounds s (iicS hs)).2 q hq
    have hw1sq : q*d1 (w · s) q^2 ≤ M_w1^2 := by
     have h1 := pL0 (by positivity) hw1 2
     rwa [mP,sqS hq.1,sqA] at h1
    have h1 : 4*q*(U q (s - hstep)*d1 (w · s) q)^2=4*U q (s - hstep)^2*(q*d1 (w · s) q^2) := by ring
    dsimp only [F1,M_F1];rw [h1]
    have h2 := mLm (mNl hUsq (by norm_num : (0:ℝ) ≤ 4)) hw1sq (by positivity [hq.1]) (by positivity)
    linarith)
  simp only [iCt,sEm,sZ,oM] at hmono
  exact (sLs hmono).trans (by rw [sSq (by dsimp [M_F1];positivity)])
 have hG1_bd : ∀ s ∈ Ioo (4*δ) S,√(∫ q in (0:ℝ)..1,G1 q s^2) ≤ M_G1 := by
  intro s hs
  have hs_sh : s - hstep ∈ Ico (2*δ) S := ⟨by linarith [hh.2,hs.1],by linarith [hh.1,hs.2]⟩
  have c1 : CO (fun q=>4*q*d1 (U · (s - hstep)) q*d1 (w · s) q) Q1 :=
   ((coC.mul coI).mul
    ((slQ h.hU.2.2.1 (hshI s hs)))).mul
    ((slQ hw_c21_4.2.2.1 (hs)))
  have c2 : CO (fun q=>U q (s - hstep)*L1 (w · s) q) Q1 :=
   ((h.hU.2.1 (s - hstep) (hshI s hs)).continuousOn).mul
    (coC.mul ((coI.mul
     ((slQ hw_c21_4.2.2.2.1 (hs)))).add
     ((slQ hw_c21_4.2.2.1 (hs)))))
  have cGs : CO (G1 · s) Q1 := c1.add c2
  have hnorm : √(∫ q in (0:ℝ)..1,G1 q s^2)=‖oR (G1 · s) cGs‖ := by
   rw [← sSq (nNn _),noR]
  have hvec : oR (G1 · s) cGs=oR _ c1+oR _ c2 := by
   rw [← oRa c1 c2]
  have hn1 : ‖oR _ c1‖ ≤ 2*M_w1*√(2*C_D1) := by
   rw [← sSq (nNn _),noR]
   have cU1s : CO (d1 (U · (s - hstep))) Q1 :=
    (slQ h.hU.2.2.1 (hshI s hs))
   have c1sq : CO (fun q=>(4*q*d1 (U · (s - hstep)) q*d1 (w · s) q)^2) Q1 := c1.pow 2
   have cRHS1 : CO (fun q=>(4*M_w1^2)*(4*q*d1 (U · (s - hstep)) q^2)) Q1 :=
    coC.mul ((coC.mul coI).mul (cU1s.pow 2))
   have hmono := iMo z1
    (ii1 c1sq)
    (ii1 cRHS1)
    (fun q hq=>by
     have hw1 := (hw_bounds s (iicS hs)).2 q hq
     have hw1sq : q*d1 (w · s) q^2 ≤ M_w1^2 := by
      have h1 := pL0 (by positivity) hw1 2
      rwa [mP,sqS hq.1,sqA] at h1
     have h1 := mNl hw1sq (show 0 ≤ 16*q*d1 (U · (s - hstep)) q^2 by positivity [hq.1])
     linarith)
   rw [iCm] at hmono
   have hDU := hDU_bd (s - hstep) hs_sh
   have hsq : (2*M_w1*√(2*C_D1))^2=4*M_w1^2*(2*C_D1) := by
    rw [mP,mP,sqS (by positivity)];ring
   have hle : (∫ q in (0:ℝ)..1,(4*q*d1 (U · (s - hstep)) q*d1 (w · s) q)^2) ≤
     (2*M_w1*√(2*C_D1))^2 := by nlinarith [sqN M_w1]
   exact (sLs hle).trans (by rw [sSq (by positivity)])
  have hn2 : ‖oR _ c2‖ ≤ CU*C_w_lap1 := by
   rw [← sSq (nNn _),noR]
   have cLapw : CO (L1 (w · s)) Q1 :=
    coC.mul ((coI.mul
     ((slQ hw_c21_4.2.2.2.1 (hs)))).add
     ((slQ hw_c21_4.2.2.1 (hs))))
   have c2sq : CO (fun q=>(U q (s - hstep)*L1 (w · s) q)^2) Q1 := c2.pow 2
   have cRHS2 : CO (fun q=>CU^2*L1 (w · s) q^2) Q1 :=
    coC.mul (cLapw.pow 2)
   have hmono := iMo z1
    (ii1 c2sq)
    (ii1 cRHS2)
    (fun q hq=>by
     have hU0 : 0 ≤ U q (s - hstep) := (h.hpos q hq (s - hstep) (hshI s hs)).1.le
     have hUle : U q (s - hstep) ≤ CU := hU_bd (s - hstep) (iicS (hshI s hs)) q hq
     have hUsq : U q (s - hstep)^2 ≤ CU^2 := pL0 hU0 hUle 2
     have h1 := mNr hUsq (sqN (L1 (w · s) q))
     linarith)
   rw [iCm] at hmono
   have hLw := (hw_bounds s (iicS hs)).1
   have hLsq : (∫ q in (0:ℝ)..1,L1 (w · s) q^2) ≤ C_w_lap1^2 := by
    have hnn : 0 ≤ ∫ q in (0:ℝ)..1,L1 (w · s) q^2 :=
     iNn z1 fun _ _=>sqN _
    have h1 := pL0 (sNn _) hLw 2
    rwa [sqS hnn] at h1
   have hsq : (CU*C_w_lap1)^2=CU^2*C_w_lap1^2 := by ring
   have hle : (∫ q in (0:ℝ)..1,(U q (s - hstep)*L1 (w · s) q)^2) ≤ (CU*C_w_lap1)^2 := by
    nlinarith [sqN CU]
   exact (sLs hle).trans (by rw [sSq (by positivity)])
  rw [hnorm,hvec]
  exact (nAl _ _).trans (by dsimp [M_G1];linarith)
 have hu_int0 : (∫ s in (4*δ)..(4*δ+δ),∫ q in (0:ℝ)..1,u q s^2) ≤ C_Ut2 := by
  refine L2td hh.1 (by linarith [hh.2]) (by linarith) (by linarith)
   (h.hU.1.mono (pmR iicS)) h.hU.2.2.2.2.1 h.hU.2.2.2.2.2 ?_
  have hsub : Icc (2*δ) (4*δ+δ) ⊆ Ioo 0 S := fun s hs=>⟨by linarith [hs.1],by linarith [hs.2]⟩
  have cUt2 : CO (fun s=>∫ q in (0:ℝ)..1,deriv (U q) s^2) (Icc (2*δ) (4*δ+δ)) :=
   cIQ ((h.hU.2.2.2.2.2.mono (pmR hsub)).pow 2)
  have hmem : 4*δ - hstep ∈ uIcc (2*δ) (4*δ+δ) := by
   rw [uOl (by linarith)];exact ⟨by linarith [hh.2],by linarith [hh.1]⟩
  have hsp := iAa
   ((cUt2.intervalIntegrable_of_Icc (by linarith)).mono_set (uSu lMu hmem))
   ((cUt2.intervalIntegrable_of_Icc (by linarith)).mono_set (uSu hmem rMu))
  have hnn : 0 ≤ ∫ τ in (2*δ)..(4*δ - hstep),∫ q in (0:ℝ)..1,deriv (U q) τ^2 :=
   iNn (by linarith [hh.2]) fun _ _ =>
    iNn z1 fun _ _=>sqN _
  have hbd := hUt2_bd (4*δ+δ) ⟨by linarith,by linarith⟩
  linarith
 have hboot := lcb (a₀ := 4*δ) hδ hST (by linarith)
  hu_c21 hu_bc hW_c21 (fun s hs=>(h.hbc s ⟨by linarith [hs.1],hs.2⟩).2)
  hF1_c hF1_bc hG1_c hFG1 hueq hMW hMLapW (by dsimp [M_F1];positivity) (by dsimp [M_G1];positivity) hCUt2
  (fun s hs q hq=>⟨hWq_bd s ⟨by linarith [hs.1],hs.2⟩ q hq,hWlap_pt s ⟨by linarith [hs.1],hs.2⟩ q hq⟩)
  hF1_bd hG1_bd hu_int0
 have h5 : 4*δ+δ=5*δ := by ring
 have h6 : 4*δ+2*δ=6*δ := by ring
 have h7 : 4*δ+3*δ=7*δ := by ring
 rw [h5,h6,h7] at hboot
 exact ⟨hw_bounds,hboot.1,hboot.2.1,hboot.2.2.1,hboot.2.2.2⟩
theorem sB3U {S δ CU M_W1 K_uinf1 : ℝ}
  {U₀ V₀ W₀ : ℝ → ℝ} {U V W : ℝ → ℝ → ℝ} (h : Sol1D S U₀ V₀ W₀ U V W)
  (hδ : 0 < δ) (hCU : 0 ≤ CU) (_hMW1 : 0 ≤ M_W1) (_hKuinf1 : 0 ≤ K_uinf1)
  (hU_bd : ∀ t ∈ Ico 0 S,∀ q ∈ Q1,U q t ≤ CU)
  (hW1_bd : ∀ t ∈ Ico δ S,∀ q ∈ Q1,|d1 (W · t) q| ≤ M_W1)
  (hU_dq_bd : ∀ hstep ∈ Ioo 0 δ,∀ t ∈ Ico (7*δ) S,∀ q ∈ Q1,|dQ hstep U q t| ≤ K_uinf1) :
  let M_U1 := CU*M_W1+K_uinf1 / 4
  ∀ t ∈ Ico (7*δ) S,∀ q ∈ Q1,|deriv (U q) t| ≤ K_uinf1 ∧ |d1 (U · t) q| ≤ M_U1 := by
 intro M_U1 t ht
 have ht0 : t ∈ Ioo 0 S := ⟨by linarith [ht.1],ht.2⟩
 have hUt_all : ∀ x ∈ Q1,|deriv (U x) t| ≤ K_uinf1 := fun x hx =>
  adld hδ
   ((((h.hU.2.2.2.2.1 x hx).contDiffAt (ioO.mem_nhds ht0)).differentiableAt (by norm_num)).hasDerivAt)
   (fun hstep hh=>hU_dq_bd hstep hh t ht x hx)
 intro q hq
 refine ⟨hUt_all q hq,?_⟩
 have cU : CO (U · t) Q1 := (h.hU.2.1 t ht0).continuousOn
 have cU1 : CO (d1 (U · t)) Q1 :=
  (slQ h.hU.2.2.1 (ht0))
 have cW1 : CO (d1 (W · t)) Q1 :=
  (slQ h.hW.2.2.1 (ht0))
 have cUt : CO (fun x=>deriv (U x) t) Q1 :=
  (slQ h.hU.2.2.2.2.2 (ht0))
 have hU1cd : CD ℝ 1 (d1 (U · t)) Q1 :=
  (h.hU.2.1 t ht0).derivWithin (udQ) (by norm_num)
 have hW1cd : CD ℝ 1 (d1 (W · t)) Q1 :=
  (h.hW.2.1 t ht0).derivWithin (udQ) (by norm_num)
 have hfl := fqAv (F := fun x=>d1 (U · t) x - U x t*d1 (W · t) x)
  (G := fun x=>deriv (U x) t) (cU1.sub (cU.mul cW1)) cUt (fun x hx=>by
   have hdU := hdQ ((h.hU.2.1 t ht0).of_le (by norm_num)) hx
   have hdU1 := hdQ hU1cd hx
   have hdW1 := hdQ hW1cd hx
   have heq : (fun r=>4*r*(d1 (U · t) r - U r t*d1 (W · t) r)) =
     fun r=>4*r*d1 (U · t) r - 4*r*U r t*d1 (W · t) r := by ext r;ring
   rw [heq]
   refine ((((hdI x).const_mul 4).mul hdU1).sub
    ((((hdI x).const_mul 4).mul hdU).mul hdW1)).congr_deriv ?_
   rw [(h.pde_Q1 ht0 x ⟨hx.1.le,hx.2.le⟩).1]
   simp only [pMa,id_eq,d2,d1];ring) q hq
 have hUq_eq : d1 (U · t) q=U q t*d1 (W · t) q+(1 / 4)*∫ θ in (0:ℝ)..1,deriv (U (θ*q)) t := by linarith
 rw [hUq_eq]
 have hb1 : |U q t*d1 (W · t) q| ≤ CU*M_W1 := by
  rw [aM,aOn (h.hpos q hq t ht0).1.le]
  exact mLm (hU_bd t (iicS ht0) q hq) (hW1_bd t ⟨by linarith [ht.1],ht.2⟩ q hq) (aNn _) hCU
 have hb2 : |(1 / 4)*∫ θ in (0:ℝ)..1,deriv (U (θ*q)) t| ≤ K_uinf1 / 4 := by
  rw [aM,aOp (by norm_num : (0:ℝ) < 1 / 4)]
  have hnorm := nIc (f := fun θ=>deriv (U (θ*q)) t)
   (a := (0:ℝ)) (b := 1) (C := K_uinf1) (fun θ hθ=>by
    have hθI : θ ∈ Ioc (0:ℝ) 1 := by simpa [uIoc_of_le z1] using hθ
    have hθq : θ*q ∈ Q1 := ⟨by nlinarith [hθI.1,hq.1],by nlinarith [hθI.1,hθI.2,hq.1,hq.2]⟩
    simpa [rNa] using hUt_all (θ*q) hθq)
  rw [rNa] at hnorm;simp only [sZ,abs_one,mO] at hnorm;linarith
 exact (aAl _ _).trans (by dsimp [M_U1];linarith)
set_option maxHeartbeats 600000 in
theorem sB4a {S T δ CU CV C_Wa C_Wb M_W1 M_V1 M_Wt2 C_w_lap1 K_uinf1 : ℝ}
  {U₀ V₀ W₀ : ℝ → ℝ} {U V W : ℝ → ℝ → ℝ} (h : Sol1D S U₀ V₀ W₀ U V W)
  (hδ : 0 < δ) (hST : S ≤ T) (h10δ : 10*δ < S)
  (hCU : 0 ≤ CU) (hCV : 0 ≤ CV) (hCWa : 0 ≤ C_Wa) (hCWb : 0 ≤ C_Wb)
  (hMW1 : 0 ≤ M_W1) (hMV1 : 0 ≤ M_V1) (hMWt2 : 0 ≤ M_Wt2) (hCwl1 : 0 ≤ C_w_lap1) (hKu1 : 0 ≤ K_uinf1)
  (hUV_bd : ∀ t ∈ Ico 0 S,∀ q ∈ Q1,U q t ≤ CU ∧ V q t ≤ CV)
  (hWt_pt : ∀ t ∈ Ioo 0 S,∀ q ∈ Q1,|deriv (W q) t| ≤ C_Wa / √t+C_Wb)
  (hW1_bd : ∀ t ∈ Ico δ S,∀ q ∈ Q1,|d1 (W · t) q| ≤ M_W1)
  (hVq_bd : ∀ t ∈ Ioo 0 S,∀ q ∈ Q1,|d1 (V · t) q| ≤ M_V1)
  (hWt_L2 : ∀ τ ∈ Ioo 0 S,√(∫ q in (0:ℝ)..1,deriv (W q) τ^2) ≤ M_Wt2)
  (hw_lap : ∀ hstep ∈ Ioo 0 δ,∀ t ∈ Ico (4*δ) S,√(∫ q in (0:ℝ)..1,L1 (dQ hstep W · t) q^2) ≤ C_w_lap1)
  (hu_inf : ∀ hstep ∈ Ioo 0 δ,∀ t ∈ Ico (7*δ) S,∀ q ∈ Q1,|dQ hstep U q t| ≤ K_uinf1) :
  let M_wt2_1 := C_w_lap1+M_Wt2+CV+CU
  let M_vt2_1 := CV+CU+K_uinf1
  let M_wtt := (2+3 / (2*√δ))*M_wt2_1+(2*T+3*√T)*(M_wt2_1+M_vt2_1)
  let M_wq1 := (M_wtt+(C_Wa / √(7*δ)+C_Wb)+(CV+CU)) / 4
  let M_W2 := (M_wq1+M_W1+M_V1) / 8
  (∀ hstep ∈ Ioo 0 δ,∀ t ∈ Ico (9*δ) S,∀ q ∈ Q1,|d1 (dQ hstep W · t) q| ≤ M_wq1) ∧
  (∀ t ∈ Ico (9*δ) S,∀ q ∈ Q1,|d2 (W · t) q| ≤ M_W2) := by
 intro M_wt2_1 M_vt2_1 M_wtt M_wq1 M_W2
 have hT : 0 < T := by linarith
 have hMwt21_nn : 0 ≤ M_wt2_1 := by dsimp [M_wt2_1];positivity
 have hMvt21_nn : 0 ≤ M_vt2_1 := by dsimp [M_vt2_1];positivity
 have hMwtt_nn : 0 ≤ M_wtt := by dsimp [M_wtt];positivity
 have hMwq1_nn : 0 ≤ M_wq1 := by dsimp [M_wq1];positivity
 have hVt_pt : ∀ τ ∈ Ioo 0 S,∀ q ∈ Q1,|deriv (V q) τ| ≤ CV+CU := by
  intro τ hτ q hq
  rw [(h.pde_Q1 hτ q hq).2.1,abs_le]
  have h1 := h.hpos q hq τ hτ;have h2 := hUV_bd τ (iicS hτ) q hq
  constructor <;> linarith
 have hV_dq_pt : ∀ hstep ∈ Ioo 0 δ,∀ t ∈ Ico (7*δ) S,∀ q ∈ Q1,|dQ hstep V q t| ≤ CV+CU := by
  intro hstep hh t ht q hq
  have hsub : Icc (t - hstep) t ⊆ Ioo 0 S := fun τ hτ=>⟨by linarith [ht.1,hh.2,hτ.1],lLt hτ.2 ht.2⟩
  have hmvt := cMvt (f := V q) (C := CV+CU)
   (fun τ hτ=>((((h.hV_tm q hq).contDiffAt (Ico_mem_nhds (hsub hτ).1 (hsub hτ).2)).differentiableAt (by norm_num)).hasDerivAt).hasDerivWithinAt)
   (fun τ hτ=>by simpa [rNa] using hVt_pt τ (hsub hτ) q hq)
   (cvI _ _) ⟨le_rfl,by linarith [hh.1]⟩ ⟨by linarith [hh.1],le_rfl⟩
  rw [rNa,rNa,sub_sub_cancel,aOp hh.1] at hmvt
  dsimp only [dQ];rw [abs_div,aOp hh.1,div_le_iff₀ hh.1];linarith
 have hW_dq_pt : ∀ hstep ∈ Ioo 0 δ,∀ t ∈ Ico (8*δ) S,∀ q ∈ Q1,|dQ hstep W q t| ≤ C_Wa / √(7*δ)+C_Wb := by
  intro hstep hh t ht q hq
  have hsub : Icc (t - hstep) t ⊆ Ioo 0 S := fun τ hτ=>⟨by linarith [ht.1,hh.2,hτ.1],lLt hτ.2 ht.2⟩
  have hmvt := cMvt (f := W q) (C := C_Wa / √(7*δ)+C_Wb)
   (fun τ hτ=>((((h.hW.2.2.2.2.1 q hq).contDiffAt (ioO.mem_nhds (hsub hτ))).differentiableAt (by norm_num)).hasDerivAt).hasDerivWithinAt)
   (fun τ hτ=>by
    rw [rNa]
    have h7 : 7*δ ≤ τ := by linarith [ht.1,hh.2,hτ.1]
    have hdiv : C_Wa / √τ ≤ C_Wa / √(7*δ) :=
     dNl hCWa (by positivity) (sLs h7)
    linarith [hWt_pt τ (hsub hτ) q hq])
   (cvI _ _) ⟨le_rfl,by linarith [hh.1]⟩ ⟨by linarith [hh.1],le_rfl⟩
  rw [rNa,rNa,sub_sub_cancel,aOp hh.1] at hmvt
  dsimp only [dQ];rw [abs_div,aOp hh.1,div_le_iff₀ hh.1];linarith
 have hdwq_bd : ∀ hstep ∈ Ioo 0 δ,∀ t ∈ Ico (9*δ) S,∀ q ∈ Q1,|d1 (dQ hstep W · t) q| ≤ M_wq1 := by
  intro hstep hh
  let w := dQ hstep W
  let v := dQ hstep V
  let u := dQ hstep U
  have hwt_L2 : ∀ τ ∈ Ioo (7*δ) S,√(∫ q in (0:ℝ)..1,deriv (w q) τ^2) ≤ M_wt2_1 := by
   intro τ hτ
   have hτ0 : τ ∈ Ioo 0 S := ⟨by linarith [hτ.1],hτ.2⟩
   have hτsh : τ - hstep ∈ Ioo 0 S := ⟨by linarith [hh.2,hτ.1],by linarith [hh.1,hτ.2]⟩
   have hw_c21 : C21_1D (Ioo hstep S) (Ico hstep S) w := by simpa [zA] using C21d hh.1 h.hW
   have hτI : τ ∈ Ioo hstep S := ⟨by linarith [hh.2,hτ.1],hτ.2⟩
   have cL : CO (L1 (w · τ)) Q1 :=
    coC.mul ((coI.mul ((slQ hw_c21.2.2.2.1 (hτI)))).add
     ((slQ hw_c21.2.2.1 (hτI))))
   have cW : CO (w · τ) Q1 := (hw_c21.2.1 τ hτI).continuousOn
   have cV : CO (v · τ) Q1 :=
    (((h.hV_sp τ hτ0).continuousOn).sub ((h.hV_sp (τ - hstep) hτsh).continuousOn)).div_const hstep
   have cWt : CO (fun q=>deriv (w q) τ) Q1 :=
    (slQ hw_c21.2.2.2.2.2 (hτI))
   have hvec : oR (fun q=>deriv (w q) τ) cWt=oR (L1 (w · τ)) cL - oR (w · τ) cW+oR (v · τ) cV := by
    have cNegW : CO (fun q=>-w q τ) Q1 := cW.neg
    have hnegW : -(oR (w · τ) cW)=oR (fun q=>-w q τ) cNegW := by
     have h1 := oRm (-1 : ℝ) cW
     have h2 : oR (fun q=>(-1 : ℝ)*w q τ) (coC.mul cW) =
       oR (fun q=>-w q τ) cNegW := oRc _ _ (fun _ _=>by ring)
     rw [← h2,h1];simp
    have ha1 : oR (L1 (w · τ)) cL+oR (fun q=>-w q τ) cNegW =
      oR (fun q=>L1 (w · τ) q+-w q τ) (cL.add cNegW) := (oRa cL cNegW).symm
    have ha2 : oR (fun q=>L1 (w · τ) q+-w q τ) (cL.add cNegW)+oR (v · τ) cV =
      oR (fun q=>(L1 (w · τ) q+-w q τ)+v q τ) ((cL.add cNegW).add cV) :=
     (oRa (cL.add cNegW) cV).symm
    rw [sub_eq_add_neg,hnegW,ha1,ha2]
    apply oRc;intro q hq
    have hqQ : q ∈ Q1 := ⟨hq.1.le,hq.2⟩
    rw [dtd hh.1 h.hW.2.2.2.2.1 hqQ (by simpa [zA] using hτI),
     L1d (h.hW.2.1 τ hτ0) (h.hW.2.1 (τ - hstep) hτsh) q hqQ,
     (h.pde_Q1 hτ0 q hqQ).2.2,(h.pde_Q1 hτsh q hqQ).2.2]
    dsimp only [w,v,dQ];ring
   have hnL : ‖oR (L1 (w · τ)) cL‖ ≤ C_w_lap1 := by
    rw [← sSq (nNn _),noR];exact hw_lap hstep hh τ ⟨by linarith [hτ.1],hτ.2⟩
   have hnW : ‖oR (w · τ) cW‖ ≤ M_Wt2 := by
    rw [← sSq (nNn _),noR]
    exact L2d hh.1 hMWt2 h.hW.1 h.hW.2.2.2.2.1 h.hW.2.2.2.2.2 hWt_L2 τ ⟨by linarith [hh.2,hτ.1],hτ.2⟩
   have hnV : ‖oR (v · τ) cV‖ ≤ CV+CU := by
    rw [← sSq (nNn _),noR]
    have hm := iMo z1
     ((cV.pow 2).intervalIntegrable_of_Icc z1) iiC
     (fun q hq=>by
      have := pL0 (aNn _) (hV_dq_pt hstep hh τ (iicS hτ) q hq) 2
      rwa [sqA] at this)
    simp only [iCt,sEm,sZ,oM] at hm
    exact (sLs hm).trans (by rw [sSq (by positivity)])
   rw [← noR cWt,sSq (nNn _),hvec]
   calc ‖oR (L1 (w · τ)) cL - oR (w · τ) cW+oR (v · τ) cV‖
         ≤ ‖oR (L1 (w · τ)) cL - oR (w · τ) cW‖+‖oR (v · τ) cV‖ := nAl _ _
        _ ≤ ‖oR (L1 (w · τ)) cL‖+‖oR (w · τ) cW‖+‖oR (v · τ) cV‖ := by
          linarith [nSl (oR (L1 (w · τ)) cL) (oR (w · τ) cW)]
        _ ≤ M_wt2_1 := by dsimp [M_wt2_1];linarith
  have hvt_L2 : ∀ τ ∈ Ioo (7*δ) S,√(∫ q in (0:ℝ)..1,deriv (v q) τ^2) ≤ M_vt2_1 := by
   intro τ hτ
   have hτ0 : τ ∈ Ioo 0 S := ⟨by linarith [hτ.1],hτ.2⟩
   have hτsh : τ - hstep ∈ Ioo 0 S := ⟨by linarith [hh.2,hτ.1],by linarith [hh.1,hτ.2]⟩
   have cVt : CO (fun q=>deriv (v q) τ) Q1 := by
    have c1 : CO (fun q=>deriv (V q) τ) Q1 :=
     (slQ h.V_deriv_Ioo (hτ0))
    have c2 : CO (fun q=>deriv (V q) (τ - hstep)) Q1 :=
     (slQ h.V_deriv_Ioo (hτsh))
    exact ((c1.sub c2).div_const hstep).congr fun q hq =>
     dtd hh.1 (fun x hx=>(h.hV_tm x hx).mono iicS) hq ⟨by linarith [hh.2,hτ.1],hτ.2⟩
   have hm := iMo z1
    ((cVt.pow 2).intervalIntegrable_of_Icc z1) iiC
    (fun q hq=>by
     have heq : deriv (v q) τ=-v q τ+u q τ := by
      rw [dtd hh.1 (fun x hx=>(h.hV_tm x hx).mono iicS) hq ⟨by linarith [hh.2,hτ.1],hτ.2⟩,
       (h.pde_Q1 hτ0 q hq).2.1,(h.pde_Q1 hτsh q hq).2.1]
      dsimp only [v,u,dQ];ring
     have hb1 := hV_dq_pt hstep hh τ (iicS hτ) q hq
     have hb2 := hu_inf hstep hh τ (iicS hτ) q hq
     have habs : |deriv (v q) τ| ≤ M_vt2_1 := by
      rw [heq];dsimp only [M_vt2_1]
      exact (aAl _ _).trans (by rw [abs_neg];linarith)
     have hsq := pL0 (aNn _) habs 2
     rwa [sqA] at hsq)
   simp only [iCt,sEm,sZ,oM] at hm
   exact (sLs hm).trans (by rw [sSq hMvt21_nn])
  have hwt_pt : ∀ t ∈ Ico (9*δ) S,∀ q ∈ Q1,|deriv (w q) t| ≤ M_wtt := by
   intro t ht q hq
   have hw_c21_7 : C21_1D (Ioo (7*δ) S) (Ico (7*δ) S) w := by
    have h0 : C21_1D (Ioo hstep S) (Ico hstep S) w := by simpa [zA] using C21d hh.1 h.hW
    have hsubI : Ioo (7*δ) S ⊆ Ioo hstep S := fun s hs=>⟨by linarith [hh.2,hs.1],hs.2⟩
    have hsubJ : Ico (7*δ) S ⊆ Ico hstep S := fun s hs=>⟨by linarith [hh.2,hs.1],hs.2⟩
    exact C21m hsubI hsubJ h0
   refine adld hδ
    ((((hw_c21_7.2.2.2.2.1 q hq).contDiffAt (ioO.mem_nhds ⟨by linarith [ht.1],ht.2⟩)).differentiableAt (by norm_num)).hasDerivAt)
    fun kstep hk=>?_
   have h8S : 8*δ < S := by linarith
   have htI : t ∈ Ioo (8*δ) S := ⟨by linarith [ht.1],ht.2⟩
   have hw2_c21 : C21_1D (Ioo (8*δ) S) (Ico (8*δ) S) (dQ kstep w) := by
    have h0 := C21d hk.1 hw_c21_7
    have hsubI : Ioo (8*δ) S ⊆ Ioo (7*δ+kstep) S := fun s hs=>⟨by linarith [hk.2,hs.1],hs.2⟩
    have hsubJ : Ico (8*δ) S ⊆ Ico (7*δ+kstep) S := fun s hs=>⟨by linarith [hk.2,hs.1],hs.2⟩
    exact C21m hsubI hsubJ h0
   have hw2_bc : ∀ s ∈ Ioo (8*δ) S,d1 (dQ kstep w · s) 1=0 := by
    intro s hs
    have hs1 : s ∈ Ioo (7*δ) S := ⟨by linarith [hs.1],hs.2⟩
    have hs2 : s - kstep ∈ Ioo (7*δ) S := ⟨by linarith [hk.2,hs.1],by linarith [hk.1,hs.2]⟩
    rw [d1d ((hw_c21_7.2.1 s hs1).of_le (by norm_num)) ((hw_c21_7.2.1 (s - kstep) hs2).of_le (by norm_num))
     1 ⟨by norm_num,le_rfl⟩]
    have hbcw : ∀ τ ∈ Ioo (7*δ) S,d1 (w · τ) 1=0 := fun τ hτ=>by
     rw [d1d ((h.hW.2.1 τ ⟨by linarith [hτ.1],hτ.2⟩).of_le (by norm_num))
      ((h.hW.2.1 (τ - hstep) ⟨by linarith [hh.2,hτ.1],by linarith [hh.1,hτ.2]⟩).of_le (by norm_num))
      1 ⟨by norm_num,le_rfl⟩,
      (h.hbc τ ⟨by linarith [hτ.1],hτ.2⟩).2,(h.hbc (τ - hstep) ⟨by linarith [hh.2,hτ.1],by linarith [hh.1,hτ.2]⟩).2];ring
    rw [hbcw s hs1,hbcw (s - kstep) hs2];ring
   have hv_c7 : CO (uncurry v) (Q1 ×ˢ Ico (7*δ) S) := by
    have c1 : CO (uncurry V) (Q1 ×ˢ Ico (7*δ) S) :=
     h.hV_cont.mono (pmR fun s hs=>⟨by linarith [hs.1],hs.2⟩)
    have c2 : CO (fun p : ℝ × ℝ=>V p.1 (p.2 - hstep)) (Q1 ×ˢ Ico (7*δ) S) :=
     h.hV_cont.comp (cF.prodMk (cS.sub (cCn (y := hstep)))).continuousOn
      (fun p hp=>⟨hp.1,⟨show 0 ≤ p.2 - hstep by linarith [hp.2.1,hh.2],show p.2 - hstep < S by linarith [hp.2.2,hh.1]⟩⟩)
    exact (c1.sub c2).div_const hstep
   let R2 (x s : ℝ) : ℝ := -dQ kstep w x s+dQ kstep v x s
   have hR2_c : CO (uncurry R2) (Q1 ×ˢ Ico (8*δ) S) := by
    have cv1 : CO (uncurry v) (Q1 ×ˢ Ico (8*δ) S) :=
     hv_c7.mono (pmR fun s hs=>⟨by linarith [hs.1],hs.2⟩)
    have cv2 : CO (fun p : ℝ × ℝ=>v p.1 (p.2 - kstep)) (Q1 ×ˢ Ico (8*δ) S) :=
     hv_c7.comp (cF.prodMk (cS.sub (cCn (y := kstep)))).continuousOn
      (fun p hp=>⟨hp.1,⟨show 7*δ ≤ p.2 - kstep by linarith [hp.2.1,hk.2],show p.2 - kstep < S by linarith [hp.2.2,hk.1]⟩⟩)
    exact hw2_c21.1.neg.add ((cv1.sub cv2).div_const kstep)
   have hw2_eq : ∀ x ∈ Ico (0:ℝ) 1,∀ s ∈ Ioo (8*δ) S,
     deriv (dQ kstep w x) s=L1 (dQ kstep w · s) x+R2 x s := by
    intro x hx s hs
    have hs1 : s ∈ Ioo (7*δ) S := ⟨by linarith [hs.1],hs.2⟩
    have hs2 : s - kstep ∈ Ioo (7*δ) S := ⟨by linarith [hk.2,hs.1],by linarith [hk.1,hs.2]⟩
    have hweq_w : ∀ τ ∈ Ioo (7*δ) S,deriv (w x) τ=L1 (w · τ) x - w x τ+v x τ := by
     intro τ hτ
     have hτ1 : τ ∈ Ioo 0 S := ⟨by linarith [hτ.1],hτ.2⟩
     have hτ2 : τ - hstep ∈ Ioo 0 S := ⟨by linarith [hh.2,hτ.1],by linarith [hh.1,hτ.2]⟩
     rw [dtd hh.1 h.hW.2.2.2.2.1 ⟨hx.1,hx.2.le⟩ ⟨by linarith [hh.2,hτ.1],hτ.2⟩,
      L1d (h.hW.2.1 τ hτ1) (h.hW.2.1 (τ - hstep) hτ2) x ⟨hx.1,hx.2.le⟩,
      (h.hpde x hx τ hτ1).2.2,(h.hpde x hx (τ - hstep) hτ2).2.2]
     dsimp only [w,v,dQ];ring
    rw [dtd hk.1 hw_c21_7.2.2.2.2.1 ⟨hx.1,hx.2.le⟩ ⟨by linarith [hk.2,hs.1],hs.2⟩,
     L1d (hw_c21_7.2.1 s hs1) (hw_c21_7.2.1 (s - kstep) hs2) x ⟨hx.1,hx.2.le⟩,
     hweq_w s hs1,hweq_w (s - kstep) hs2]
    dsimp only [R2,dQ];ring
   have hw2_L2 : ∀ s ∈ Ico (8*δ) S,√(∫ x in (0:ℝ)..1,dQ kstep w x s^2) ≤ M_wt2_1 :=
    fun s hs=>L2d hk.1 hMwt21_nn hw_c21_7.1 hw_c21_7.2.2.2.2.1 hw_c21_7.2.2.2.2.2 hwt_L2 s
     ⟨by linarith [hk.2,hs.1],hs.2⟩
   have hv2_L2 : ∀ s ∈ Ico (8*δ) S,√(∫ x in (0:ℝ)..1,dQ kstep v x s^2) ≤ M_vt2_1 := by
    have hv_tm7 : ∀ x ∈ Q1,CD ℝ 1 (v x) (Ioo (7*δ) S) := fun x hx=>by
     have h1 := (h.hV_tm x hx).mono (fun s hs=>⟨by linarith [hs.1],hs.2⟩ : Ioo (7*δ) S ⊆ Ico 0 S)
     have h2 : CD ℝ 1 (fun s=>V x (s - hstep)) (Ioo (7*δ) S) :=
      (h.hV_tm x hx).comp (cdI.sub (cdC (c := hstep)))
       (fun s hs=>⟨show 0 ≤ s - hstep by linarith [hh.2,hs.1],show s - hstep < S by linarith [hh.1,hs.2]⟩)
     exact (h1.sub h2).div_const hstep
    have hv_dt7 : CO (fun p : ℝ × ℝ=>deriv (v p.1) p.2) (Q1 ×ˢ Ioo (7*δ) S) := by
     have c1 : CO (fun p : ℝ × ℝ=>deriv (V p.1) p.2) (Q1 ×ˢ Ioo (7*δ) S) :=
      h.V_deriv_Ioo.mono (pmR fun s hs=>⟨by linarith [hs.1],hs.2⟩)
     have c2 : CO (fun p : ℝ × ℝ=>deriv (V p.1) (p.2 - hstep)) (Q1 ×ˢ Ioo (7*δ) S) :=
      h.V_deriv_Ioo.comp (cF.prodMk (cS.sub (cCn (y := hstep)))).continuousOn
       (fun p hp=>⟨hp.1,⟨show 0 < p.2 - hstep by linarith [hp.2.1,hh.2],show p.2 - hstep < S by linarith [hp.2.2,hh.1]⟩⟩)
     exact ((c1.sub c2).div_const hstep).congr fun p hp =>
      dtd hh.1 (fun x hx=>(h.hV_tm x hx).mono iicS) hp.1 ⟨by linarith [hh.2,hp.2.1],hp.2.2⟩
    exact fun s hs=>L2d hk.1 hMvt21_nn hv_c7 hv_tm7 hv_dt7 hvt_L2 s ⟨by linarith [hk.2,hs.1],hs.2⟩
   have hR2_bd : ∀ s ∈ Ico (8*δ) S,√(∫ x in (0:ℝ)..1,R2 x s^2) ≤ M_wt2_1+M_vt2_1 := by
    intro s hs
    have c1 : CO (dQ kstep w · s) Q1 :=
     (slQ hw2_c21.1 (hs))
    have c2 : CO (dQ kstep v · s) Q1 := by
     have ca : CO (fun x=>v x s) Q1 :=
      hv_c7.comp (cId.prodMk (cCn (y := s))).continuousOn (fun _ hx=>⟨hx,⟨by linarith [hs.1],hs.2⟩⟩)
     have cb : CO (fun x=>v x (s - kstep)) Q1 :=
      hv_c7.comp (cId.prodMk (cCn (y := s - kstep))).continuousOn (fun _ hx=>⟨hx,⟨by linarith [hk.2,hs.1],by linarith [hk.1,hs.2]⟩⟩)
     exact (ca.sub cb).div_const kstep
    have cR : CO (R2 · s) Q1 := c1.neg.add c2
    have hvec : oR (R2 · s) cR=-(oR _ c1)+oR _ c2 := by
     have c1n : CO (fun x=>-dQ kstep w x s) Q1 := c1.neg
     have hneg : -(oR _ c1)=oR (fun x=>-dQ kstep w x s) c1n := by
      have h1 := oRm (-1 : ℝ) c1
      have h2 : oR (fun x=>(-1 : ℝ)*dQ kstep w x s) (coC.mul c1) =
        oR (fun x=>-dQ kstep w x s) c1n := oRc _ _ (fun _ _=>by ring)
      rw [← h2,h1];simp
     rw [hneg,← oRa c1n c2]
    have hn1 : ‖oR _ c1‖ ≤ M_wt2_1 := by rw [← sSq (nNn _),noR];exact hw2_L2 s hs
    have hn2 : ‖oR _ c2‖ ≤ M_vt2_1 := by rw [← sSq (nNn _),noR];exact hv2_L2 s hs
    rw [← noR cR,sSq (nNn _),hvec]
    calc ‖-(oR _ c1)+oR _ c2‖ ≤ ‖-(oR _ c1)‖+‖oR _ c2‖ := nAl _ _
         _ = ‖oR _ c1‖+‖oR _ c2‖ := by rw [norm_neg]
         _ ≤ M_wt2_1+M_vt2_1 := by linarith
   have hduh := dLinf h8S htI hw2_c21 hw2_bc hR2_c hw2_eq (by positivity) hR2_bd q hq
   have htd : δ ≤ t - 8*δ := by linarith [ht.1]
   have htT : t - 8*δ ≤ T := by linarith [ht.2,hST]
   have hc1 : 2+3 / (2*√(t - 8*δ)) ≤ 2+3 / (2*√δ) := by
    have := dNl (by norm_num : (0:ℝ) ≤ 3) (by positivity)
     (mNl (sLs htd) (by norm_num : (0:ℝ) ≤ 2))
    linarith
   have hc2 : 2*(t - 8*δ)+3*√(t - 8*δ) ≤ 2*T+3*√T := by
    have := sLs htT;linarith
   have ht1 := mLm hc1 (hw2_L2 (8*δ) ⟨le_rfl,h8S⟩) (sNn _) (by positivity)
   have ht2 := mNr hc2 (show 0 ≤ M_wt2_1+M_vt2_1 by positivity)
   dsimp only [M_wtt];linarith
  intro t ht q hq
  have ht0 : t ∈ Ioo 0 S := ⟨by linarith [ht.1],ht.2⟩
  have htsh : t - hstep ∈ Ioo 0 S := ⟨by linarith [hh.2,ht.1],by linarith [hh.1,ht.2]⟩
  have hlap_all : ∀ x ∈ Q1,|L1 (w · t) x| ≤ M_wtt+(C_Wa / √(7*δ)+C_Wb)+(CV+CU) := by
   intro x hx
   have heq : L1 (w · t) x=deriv (w x) t+w x t - v x t := by
    rw [dtd hh.1 h.hW.2.2.2.2.1 hx ⟨by linarith [hh.2,ht.1],ht.2⟩,
     L1d (h.hW.2.1 t ht0) (h.hW.2.1 (t - hstep) htsh) x hx,
     (h.pde_Q1 ht0 x hx).2.2,(h.pde_Q1 htsh x hx).2.2]
    dsimp only [w,v,dQ];ring
   rw [heq]
   have b1 := hwt_pt t ht x hx
   have b2 := hW_dq_pt hstep hh t ⟨by linarith [ht.1],ht.2⟩ x hx
   have b3 := hV_dq_pt hstep hh t ⟨by linarith [ht.1],ht.2⟩ x hx
   have t1 := abs_sub (deriv (w x) t+w x t) (v x t)
   have t2 := aAl (deriv (w x) t) (w x t)
   linarith
  have hw_cd2 : CD ℝ 2 (w · t) Q1 := ((h.hW.2.1 t ht0).sub (h.hW.2.1 (t - hstep) htsh)).div_const hstep
  exact ad1L hw_cd2 (by positivity) hlap_all q hq
 refine ⟨hdwq_bd,fun t ht q hq=>?_⟩
 have ht0 : t ∈ Ioo 0 S := ⟨by linarith [ht.1],ht.2⟩
 have hlip_lap : ∀ q₁ ∈ Q1,∀ q₂ ∈ Q1,|L1 (W · t) q₁ - L1 (W · t) q₂| ≤ (M_wq1+M_W1+M_V1)*|q₁ - q₂| := by
  intro q₁ hq1 q₂ hq2
  have hlip_Wt : |deriv (W q₁) t - deriv (W q₂) t| ≤ M_wq1*|q₁ - q₂| := by
   have hd1 : HasDerivAt (W q₁) (deriv (W q₁) t) t :=
    (((h.hW.2.2.2.2.1 q₁ hq1).contDiffAt (ioO.mem_nhds ht0)).differentiableAt (by norm_num)).hasDerivAt
   have hd2 : HasDerivAt (W q₂) (deriv (W q₂) t) t :=
    (((h.hW.2.2.2.2.1 q₂ hq2).contDiffAt (ioO.mem_nhds ht0)).differentiableAt (by norm_num)).hasDerivAt
   have hdiff_lim : Tendsto (fun r=>|dQ r W q₁ t - dQ r W q₂ t|)
     (𝓝[>] 0) (𝓝 |deriv (W q₁) t - deriv (W q₂) t|) := by
    have hmk : ∀ q,HasDerivAt (W q) (deriv (W q) t) t →
      Tendsto (fun r=>dQ r W q t) (𝓝[>] 0) (𝓝 (deriv (W q) t)) := fun q hd=>by
     have hslope : Tendsto (fun s=>(s - t)⁻¹*(W q s - W q t)) (𝓝[≠] t) (𝓝 (deriv (W q) t)) :=
      (hasDerivAt_iff_tendsto_slope.mp hd).congr fun s=>by simp [slope_def_field,div_eq_inv_mul]
     have hsub : Tendsto (fun r : ℝ=>t - r) (𝓝[>] 0) (𝓝[≠] t) :=
      tNw _
       (by simpa using (tCn (x := t)).sub ((tendsto_id (x := 𝓝 (0:ℝ))).mono_left (nWl (s := Ioi (0:ℝ)))))
       (by filter_upwards [smN] with r hr;have hr0 : 0 < r := hr;simp;linarith)
     refine (hslope.comp hsub).congr' ?_
     filter_upwards [smN] with r hr
     have hr0 : 0 < r := hr;dsimp only [Function.comp_apply,dQ]
     have h1 : r ≠ 0 := hr0.ne';have h2 : t - r - t ≠ 0 := by linarith
     field_simp [h1,h2];ring
    exact coAbs.continuousAt.tendsto.comp ((hmk q₁ hd1).sub (hmk q₂ hd2))
   refine lOt hdiff_lim ?_
   filter_upwards [iMn hδ] with r hr
   have hrsh : t - r ∈ Ioo 0 S := ⟨by linarith [hr.2,ht.1],by linarith [hr.1,ht.2]⟩
   have hw_cd1 : CD ℝ 1 (dQ r W · t) Q1 :=
    (((h.hW.2.1 t ht0).sub (h.hW.2.1 (t - r) hrsh)).div_const r).of_le (by norm_num)
   have hmvt := cMvt (f := (dQ r W · t))
    (f' := d1 (dQ r W · t)) (C := M_wq1)
    (fun x hx=>(hw_cd1.differentiableOn (by norm_num) x hx).hasDerivWithinAt)
    (fun x hx=>by simpa [rNa] using hdwq_bd r hr t ht x hx)
    (cvI 0 1) hq2 hq1
   simpa [rNa] using hmvt
  have hlip_W : |W q₁ t - W q₂ t| ≤ M_W1*|q₁ - q₂| := by
   have hmvt := cMvt (f := (W · t)) (f' := d1 (W · t)) (C := M_W1)
    (fun x hx=>((h.hW.2.1 t ht0).differentiableOn (by norm_num) x hx).hasDerivWithinAt)
    (fun x hx=>by simpa [rNa] using hW1_bd t ⟨by linarith [ht.1],ht.2⟩ x hx)
    (cvI 0 1) hq2 hq1
   simpa [rNa] using hmvt
  have hlip_V : |V q₁ t - V q₂ t| ≤ M_V1*|q₁ - q₂| := by
   have hmvt := cMvt (f := (V · t)) (f' := d1 (V · t)) (C := M_V1)
    (fun x hx=>((h.hV_sp t ht0).differentiableOn (by norm_num) x hx).hasDerivWithinAt)
    (fun x hx=>by simpa [rNa] using hVq_bd t ht0 x hx)
    (cvI 0 1) hq2 hq1
   simpa [rNa] using hmvt
  have heq : L1 (W · t) q₁ - L1 (W · t) q₂ =
    (deriv (W q₁) t - deriv (W q₂) t)+(W q₁ t - W q₂ t) - (V q₁ t - V q₂ t) := by
   linarith [(h.pde_Q1 ht0 q₁ hq1).2.2,(h.pde_Q1 ht0 q₂ hq2).2.2]
  rw [heq]
  have t1 := abs_sub ((deriv (W q₁) t - deriv (W q₂) t)+(W q₁ t - W q₂ t)) (V q₁ t - V q₂ t)
  have t2 := aAl (deriv (W q₁) t - deriv (W q₂) t) (W q₁ t - W q₂ t)
  linarith
 exact ad2L (h.hW.2.1 t ht0) (by positivity) hlip_lap q hq
end
end SogaStage3
namespace SogaBootstrapC21
open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal InnerProductSpace
open ResolventHeat DiskOperator SogaRadial SogaBridge SogaDuhamel SogaAPriori SogaAgmon
open SogaBootstrapCore SogaStage12 SogaStage3
noncomputable section
private theorem pair_F_L2 {B C : ℝ → ℝ} {MB0 MC1 : ℝ} (hMB0 : 0 ≤ MB0) (hMC1 : 0 ≤ MC1)
  (cB : CO B Q1) (cC : CO C Q1)
  (hB : ∀ q ∈ Q1,|B q| ≤ MB0) (hC : ∀ q ∈ Q1,√q*|C q| ≤ MC1) :
  √(∫ q in (0:ℝ)..1,4*q*(B q*C q)^2) ≤ 2*MB0*MC1 := by
 have cLHS : CO (fun q=>4*q*(B q*C q)^2) Q1 :=
  (coC.mul coI).mul ((cB.mul cC).pow 2)
 have hm := iMo z1
  (ii1 cLHS)
  (iiC (c := (2*MB0*MC1)^2)) (fun q hq=>by
   have hB2 : B q^2 ≤ MB0^2 := by have := pL0 (aNn _) (hB q hq) 2;rwa [sqA] at this
   have hC2 : q*C q^2 ≤ MC1^2 := by
    have := pL0 (by positivity) (hC q hq) 2
    rwa [mP,sqS hq.1,sqA] at this
   have heq : 4*q*(B q*C q)^2=4*B q^2*(q*C q^2) := by ring
   rw [heq]
   have h1 := mLm (mNl hB2 (by norm_num : (0:ℝ) ≤ 4)) hC2 (by positivity [hq.1]) (by positivity)
   linarith)
 simp only [iCt,sEm,sZ,oM] at hm
 exact (sLs hm).trans (by rw [sSq (by positivity)])
private theorem pair_G_L2 {B B1 C1 CL : ℝ → ℝ} {MB0 MB1 MC1 MCL : ℝ}
  (hMB0 : 0 ≤ MB0) (hMB1 : 0 ≤ MB1) (hMC1 : 0 ≤ MC1) (hMCL : 0 ≤ MCL)
  (cB : CO B Q1) (cB1 : CO B1 Q1) (cC1 : CO C1 Q1) (cCL : CO CL Q1)
  (hB : ∀ q ∈ Q1,|B q| ≤ MB0) (hB1 : √(∫ q in (0:ℝ)..1,4*q*B1 q^2) ≤ MB1)
  (hC1 : ∀ q ∈ Q1,√q*|C1 q| ≤ MC1) (hCL : √(∫ q in (0:ℝ)..1,CL q^2) ≤ MCL) :
  √(∫ q in (0:ℝ)..1,(4*q*B1 q*C1 q+B q*CL q)^2) ≤ 2*MC1*MB1+MB0*MCL := by
 have c1 : CO (fun q=>4*q*B1 q*C1 q) Q1 := ((coC.mul coI).mul cB1).mul cC1
 have c2 : CO (fun q=>B q*CL q) Q1 := cB.mul cCL
 have c12 : CO (fun q=>4*q*B1 q*C1 q+B q*CL q) Q1 := c1.add c2
 have hvec : oR (fun q=>4*q*B1 q*C1 q+B q*CL q) c12=oR _ c1+oR _ c2 :=
  oRa c1 c2
 have hn1 : ‖oR _ c1‖ ≤ 2*MC1*MB1 := by
  rw [← sSq (nNn _),noR]
  have c1sq : CO (fun q=>(4*q*B1 q*C1 q)^2) Q1 := c1.pow 2
  have cRHS1 : CO (fun q=>(4*MC1^2)*(4*q*B1 q^2)) Q1 :=
   coC.mul ((coC.mul coI).mul (cB1.pow 2))
  have hm := iMo z1
   (ii1 c1sq)
   (ii1 cRHS1)
   (fun q hq=>by
    have hC2 : q*C1 q^2 ≤ MC1^2 := by
     have := pL0 (by positivity) (hC1 q hq) 2
     rwa [mP,sqS hq.1,sqA] at this
    have := mNl hC2 (show 0 ≤ 16*q*B1 q^2 by positivity [hq.1])
    linarith)
  rw [iCm] at hm
  have hB1sq : (∫ q in (0:ℝ)..1,4*q*B1 q^2) ≤ MB1^2 := by
   have hnn : 0 ≤ ∫ q in (0:ℝ)..1,4*q*B1 q^2 :=
    iNn z1 fun q hq=>by positivity [hq.1]
   have := pL0 (sNn _) hB1 2;rwa [sqS hnn] at this
  have hmul := mNl hB1sq (show 0 ≤ 4*MC1^2 by positivity)
  have hsq : (2*MC1*MB1)^2=4*MC1^2*MB1^2 := by ring
  have hle : (∫ q in (0:ℝ)..1,(4*q*B1 q*C1 q)^2) ≤ (2*MC1*MB1)^2 := by linarith
  exact (sLs hle).trans (by rw [sSq (by positivity)])
 have hn2 : ‖oR _ c2‖ ≤ MB0*MCL := by
  rw [← sSq (nNn _),noR]
  have c2sq : CO (fun q=>(B q*CL q)^2) Q1 := c2.pow 2
  have cRHS2 : CO (fun q=>MB0^2*CL q^2) Q1 :=
   coC.mul (cCL.pow 2)
  have hm := iMo z1
   (ii1 c2sq)
   (ii1 cRHS2)
   (fun q hq=>by
    have hB2 : B q^2 ≤ MB0^2 := by have := pL0 (aNn _) (hB q hq) 2;rwa [sqA] at this
    have := mNr hB2 (sqN (CL q));linarith)
  rw [iCm] at hm
  have hCLsq : (∫ q in (0:ℝ)..1,CL q^2) ≤ MCL^2 := by
   have hnn : 0 ≤ ∫ q in (0:ℝ)..1,CL q^2 :=
    iNn z1 fun _ _=>sqN _
   have := pL0 (sNn _) hCL 2;rwa [sqS hnn] at this
  have hmul := mNl hCLsq (show 0 ≤ MB0^2 by positivity)
  have hsq : (MB0*MCL)^2=MB0^2*MCL^2 := by ring
  have hle : (∫ q in (0:ℝ)..1,(B q*CL q)^2) ≤ (MB0*MCL)^2 := by linarith
  exact (sLs hle).trans (by rw [sSq (by positivity)])
 rw [← noR c12,sSq (nNn _),hvec]
 exact (nAl _ _).trans (aLa hn1 hn2)
private theorem s4w2
  {S T δ M_gv1 K_Du1 M_wt2_1 hstep kstep : ℝ}
  {U₀ V₀ W₀ : ℝ → ℝ} {U V W : ℝ → ℝ → ℝ} (h : Sol1D S U₀ V₀ W₀ U V W)
  (hδ : 0 < δ) (hST : S ≤ T) (h14δ : 14*δ < S)
  (hMgv1 : 0 ≤ M_gv1) (_hKDu1 : 0 ≤ K_Du1) (hMwt21 : 0 ≤ M_wt2_1)
  (hh : hstep ∈ Ioo 0 δ) (hk : kstep ∈ Ioo 0 δ)
  (hvq_L2 : ∀ s ∈ Ico (3*δ) S,√(∫ q in (0:ℝ)..1,4*q*d1 (dQ hstep V · s) q^2) ≤ M_gv1)
  (hu_Du : ∀ s ∈ Ico (6*δ) S,(1 / 2)*∫ q in (0:ℝ)..1,4*q*d1 (dQ hstep U · s) q^2 ≤ K_Du1)
  (hwt_L2 : ∀ τ ∈ Ioo (7*δ) S,√(∫ q in (0:ℝ)..1,deriv (dQ hstep W q) τ^2) ≤ M_wt2_1) :
  let M_gv2 := M_gv1+√(2*K_Du1)
  let C_w_lap2 := (1 / δ)*M_wt2_1+2*√T*M_gv2
  let M_w2 := C_w_lap2 / 4
  ∀ t ∈ Ico (10*δ) S,
   √(∫ q in (0:ℝ)..1,L1 (dQ kstep (dQ hstep W) · t) q^2) ≤ C_w_lap2 ∧
   ∀ q ∈ Q1,√q*|d1 (dQ kstep (dQ hstep W) · t) q| ≤ M_w2 := by
 intro M_gv2 C_w_lap2 M_w2
 have hT : 0 < T := by linarith
 have hMgv2_nn : 0 ≤ M_gv2 := by dsimp [M_gv2];positivity
 let u := dQ hstep U
 let v := dQ hstep V
 let w := dQ hstep W
 let v₂ := dQ kstep v
 let w₂ := dQ kstep w
 have hu_c21_6 : C21_1D (Ioo (6*δ) S) (Ico (6*δ) S) u := by
  have h0 : C21_1D (Ioo hstep S) (Ico hstep S) u := by simpa [zA] using C21d hh.1 h.hU
  have hsubI : Ioo (6*δ) S ⊆ Ioo hstep S := fun s hs=>⟨by linarith [hh.2,hs.1],hs.2⟩
  have hsubJ : Ico (6*δ) S ⊆ Ico hstep S := fun s hs=>⟨by linarith [hh.2,hs.1],hs.2⟩
  exact C21m hsubI hsubJ h0
 have hw_c21_6 : C21_1D (Ioo (6*δ) S) (Ico (6*δ) S) w := by
  have h0 : C21_1D (Ioo hstep S) (Ico hstep S) w := by simpa [zA] using C21d hh.1 h.hW
  have hsubI : Ioo (6*δ) S ⊆ Ioo hstep S := fun s hs=>⟨by linarith [hh.2,hs.1],hs.2⟩
  have hsubJ : Ico (6*δ) S ⊆ Ico hstep S := fun s hs=>⟨by linarith [hh.2,hs.1],hs.2⟩
  exact C21m hsubI hsubJ h0
 have hv_c6 : CO (uncurry v) (Q1 ×ˢ Ico (6*δ) S) := by
  have c1 : CO (uncurry V) (Q1 ×ˢ Ico (6*δ) S) :=
   h.hV_cont.mono (pmR fun s hs=>⟨by linarith [hs.1],hs.2⟩)
  have c2 : CO (fun p : ℝ × ℝ=>V p.1 (p.2 - hstep)) (Q1 ×ˢ Ico (6*δ) S) :=
   h.hV_cont.comp (cF.prodMk (cS.sub (cCn (y := hstep)))).continuousOn
    (fun p hp=>⟨hp.1,⟨show 0 ≤ p.2 - hstep by linarith [hp.2.1,hh.2],show p.2 - hstep < S by linarith [hp.2.2,hh.1]⟩⟩)
  exact (c1.sub c2).div_const hstep
 have hv_sp6 : ∀ τ ∈ Ioo (6*δ) S,CD ℝ 1 (v · τ) Q1 := fun τ hτ =>
  ((h.hV_sp τ ⟨by linarith [hτ.1],hτ.2⟩).sub
   (h.hV_sp (τ - hstep) ⟨by linarith [hh.2,hτ.1],by linarith [hh.1,hτ.2]⟩)).div_const hstep
 have hv_q6 : CO (fun p : ℝ × ℝ=>d1 (v · p.2) p.1) (Q1 ×ˢ Ioo (6*δ) S) := by
  have c1 : CO (fun p : ℝ × ℝ=>d1 (V · p.2) p.1) (Q1 ×ˢ Ioo (6*δ) S) :=
   h.hV_d1c.mono (pmR fun s hs=>⟨by linarith [hs.1],hs.2⟩)
  have c2 : CO (fun p : ℝ × ℝ=>d1 (V · (p.2 - hstep)) p.1) (Q1 ×ˢ Ioo (6*δ) S) :=
   h.hV_d1c.comp (cF.prodMk (cS.sub (cCn (y := hstep)))).continuousOn
    (fun p hp=>⟨hp.1,⟨show 0 < p.2 - hstep by linarith [hp.2.1,hh.2],show p.2 - hstep < S by linarith [hp.2.2,hh.1]⟩⟩)
  exact ((c1.sub c2).div_const hstep).congr fun p hp =>
   d1d (h.hV_sp p.2 ⟨by linarith [hp.2.1],hp.2.2⟩)
    (h.hV_sp (p.2 - hstep) ⟨by linarith [hh.2,hp.2.1],by linarith [hh.1,hp.2.2]⟩) p.1 hp.1
 have hw_bc6 : ∀ s ∈ Ioo (6*δ) S,d1 (w · s) 1=0 := fun s hs=>by
  rw [d1d ((h.hW.2.1 s ⟨by linarith [hs.1],hs.2⟩).of_le (by norm_num))
   ((h.hW.2.1 (s - hstep) ⟨by linarith [hh.2,hs.1],by linarith [hh.1,hs.2]⟩).of_le (by norm_num)) 1 ⟨by norm_num,le_rfl⟩,
   (h.hbc s ⟨by linarith [hs.1],hs.2⟩).2,(h.hbc (s - hstep) ⟨by linarith [hh.2,hs.1],by linarith [hh.1,hs.2]⟩).2];ring
 have h9S : 9*δ < S := by linarith
 have hw2_c21 : C21_1D (Ioo (9*δ) S) (Ico (9*δ) S) w₂ := by
  have h0 := C21d hk.1 hw_c21_6
  have hsubI : Ioo (9*δ) S ⊆ Ioo (6*δ+kstep) S := fun s hs=>⟨by linarith [hk.2,hs.1],hs.2⟩
  have hsubJ : Ico (9*δ) S ⊆ Ico (6*δ+kstep) S := fun s hs=>⟨by linarith [hk.2,hs.1],hs.2⟩
  exact C21m hsubI hsubJ h0
 have hw2_bc : ∀ s ∈ Ioo (9*δ) S,d1 (w₂ · s) 1=0 := fun s hs=>by
  rw [d1d ((hw_c21_6.2.1 s ⟨by linarith [hs.1],hs.2⟩).of_le (by norm_num))
   ((hw_c21_6.2.1 (s - kstep) ⟨by linarith [hk.2,hs.1],by linarith [hk.1,hs.2]⟩).of_le (by norm_num))
   1 ⟨by norm_num,le_rfl⟩,
   hw_bc6 s ⟨by linarith [hs.1],hs.2⟩,hw_bc6 (s - kstep) ⟨by linarith [hk.2,hs.1],by linarith [hk.1,hs.2]⟩];ring
 have hv2_c : CO (uncurry v₂) (Q1 ×ˢ Ico (9*δ) S) := by
  have c1 : CO (uncurry v) (Q1 ×ˢ Ico (9*δ) S) :=
   hv_c6.mono (pmR fun s hs=>⟨by linarith [hs.1],hs.2⟩)
  have c2 : CO (fun p : ℝ × ℝ=>v p.1 (p.2 - kstep)) (Q1 ×ˢ Ico (9*δ) S) :=
   hv_c6.comp (cF.prodMk (cS.sub (cCn (y := kstep)))).continuousOn
    (fun p hp=>⟨hp.1,⟨show 6*δ ≤ p.2 - kstep by linarith [hp.2.1,hk.2],show p.2 - kstep < S by linarith [hp.2.2,hk.1]⟩⟩)
  exact (c1.sub c2).div_const kstep
 have hw2_eq : ∀ q ∈ Ico (0:ℝ) 1,∀ s ∈ Ioo (9*δ) S,deriv (w₂ q) s=L1 (w₂ · s) q - w₂ q s+v₂ q s := by
  intro q hq s hs
  have hs1 : s ∈ Ioo (6*δ) S := ⟨by linarith [hs.1],hs.2⟩
  have hs2 : s - kstep ∈ Ioo (6*δ) S := ⟨by linarith [hk.2,hs.1],by linarith [hk.1,hs.2]⟩
  have hweq_w : ∀ τ ∈ Ioo (6*δ) S,deriv (w q) τ=L1 (w · τ) q - w q τ+v q τ := fun τ hτ=>by
   have hτ1 : τ ∈ Ioo 0 S := ⟨by linarith [hτ.1],hτ.2⟩
   have hτ2 : τ - hstep ∈ Ioo 0 S := ⟨by linarith [hh.2,hτ.1],by linarith [hh.1,hτ.2]⟩
   rw [dtd hh.1 h.hW.2.2.2.2.1 ⟨hq.1,hq.2.le⟩ ⟨by linarith [hh.2,hτ.1],hτ.2⟩,
    L1d (h.hW.2.1 τ hτ1) (h.hW.2.1 (τ - hstep) hτ2) q ⟨hq.1,hq.2.le⟩,
    (h.hpde q hq τ hτ1).2.2,(h.hpde q hq (τ - hstep) hτ2).2.2]
   dsimp only [w,v,dQ];ring
  rw [dtd hk.1 hw_c21_6.2.2.2.2.1 ⟨hq.1,hq.2.le⟩ ⟨by linarith [hk.2,hs.1],hs.2⟩,
   L1d (hw_c21_6.2.1 s hs1) (hw_c21_6.2.1 (s - kstep) hs2) q ⟨hq.1,hq.2.le⟩,
   hweq_w s hs1,hweq_w (s - kstep) hs2]
  dsimp only [w₂,v₂,dQ];ring
 have hv2_q_c : CO (uncurry fun q s=>-2*√q*d1 (v₂ · s) q) (Q1 ×ˢ Ico (9*δ) S) := by
  have c1 : CO (fun p : ℝ × ℝ=>d1 (v · p.2) p.1) (Q1 ×ˢ Ico (9*δ) S) :=
   hv_q6.mono (pmR fun s hs=>⟨by linarith [hs.1],hs.2⟩)
  have c2 : CO (fun p : ℝ × ℝ=>d1 (v · (p.2 - kstep)) p.1) (Q1 ×ˢ Ico (9*δ) S) :=
   hv_q6.comp (cF.prodMk (cS.sub (cCn (y := kstep)))).continuousOn
    (fun p hp=>⟨hp.1,⟨show 6*δ < p.2 - kstep by linarith [hp.2.1,hk.2],show p.2 - kstep < S by linarith [hp.2.2,hk.1]⟩⟩)
  have cdv2 : CO (fun p : ℝ × ℝ=>d1 (v₂ · p.2) p.1) (Q1 ×ˢ Ico (9*δ) S) :=
   ((c1.sub c2).div_const kstep).congr fun p hp =>
    d1d (hv_sp6 p.2 ⟨by linarith [hp.2.1],hp.2.2⟩)
     (hv_sp6 (p.2 - kstep) ⟨by linarith [hk.2,hp.2.1],by linarith [hk.1,hp.2.2]⟩) p.1 hp.1
  exact (coC.mul (coSq.continuousOn.comp coF1 fun _ hp=>hp.1)).mul cdv2
 let gv2 : ℝ → H := sR hv2_q_c
 have hgv2_c : CO gv2 (Ico (9*δ) S) := coRt hv2_q_c
 have hgv2_bd : ∀ s ∈ Ico (9*δ) S,‖gv2 s‖ ≤ M_gv2 := by
  intro s hs
  have hcs : CO (fun q=>-2*√q*d1 (v₂ · s) q) Q1 :=
   (slQ hv2_q_c (hs))
  have hsr : gv2 s=oR (fun q=>-2*√q*d1 (v₂ · s) q) hcs := sReq hv2_q_c hs hcs
  rw [hsr,← sSq (nNn _),noR]
  have hcongr : (∫ q in (0:ℝ)..1,(-2*√q*d1 (v₂ · s) q)^2)=∫ q in (0:ℝ)..1,4*q*d1 (v₂ · s) q^2 :=
   iCg fun q hq=>by
    have hq0 : 0 ≤ q := (by simpa [uOl z1] using hq : q ∈ Q1).1
    rw [mP,mP,sqS hq0];ring
  rw [hcongr]
  have hv_tm6 : ∀ x ∈ Q1,CD ℝ 1 (v x) (Ioo (6*δ) S) := fun x hx=>by
   have h1 := (h.hV_tm x hx).mono (fun τ hτ=>⟨by linarith [hτ.1],hτ.2⟩ : Ioo (6*δ) S ⊆ Ico 0 S)
   have h2 : CD ℝ 1 (fun τ=>V x (τ - hstep)) (Ioo (6*δ) S) :=
    (h.hV_tm x hx).comp (cdI.sub (cdC (c := hstep)))
     (fun τ hτ=>⟨show 0 ≤ τ - hstep by linarith [hh.2,hτ.1],show τ - hstep < S by linarith [hh.1,hτ.2]⟩)
   exact (h1.sub h2).div_const hstep
  exact dQVq hk.1 (by linarith [hs.1,hk.2]) hs.2 hMgv1 (by positivity)
   (hv_c6.mono (pmR iicS))
   (hu_c21_6.1.mono (pmR iicS))
   hv_sp6 (fun τ hτ=>(hu_c21_6.2.1 τ hτ).of_le (by norm_num))
   hv_q6 hu_c21_6.2.2.1 hv_tm6
   (fun q hq τ hτ=>by
    have hτ1 : τ ∈ Ioo 0 S := ⟨by linarith [hτ.1],hτ.2⟩
    have hτ2 : τ - hstep ∈ Ioo 0 S := ⟨by linarith [hh.2,hτ.1],by linarith [hh.1,hτ.2]⟩
    rw [dtd hh.1 (fun x hx=>(h.hV_tm x hx).mono iicS) hq ⟨by linarith [hh.2,hτ.1],hτ.2⟩,
     (h.pde_Q1 hτ1 q hq).2.1,(h.pde_Q1 hτ2 q hq).2.1]
    dsimp only [v,u,dQ];ring)
   (fun τ hτ=>hvq_L2 τ ⟨by linarith [hτ.1],hτ.2⟩)
   (fun τ hτ=>sLs (by linarith [hu_Du τ (iicS hτ)]))
 have hPV2 : ∀ s,∀ hs : s ∈ Ioo (9*δ) S,
   P (oR (v₂ · s) ((slQ hv2_c (iicS hs))))=(star B) (gv2 s) := by
  intro s hs
  have hvs_cd : CD ℝ 1 (v₂ · s) Q1 :=
   ((hv_sp6 s ⟨by linarith [hs.1],hs.2⟩).sub
    (hv_sp6 (s - kstep) ⟨by linarith [hk.2,hs.1],by linarith [hk.1,hs.2]⟩)).div_const kstep
  have hcs : CO (fun q=>-2*√q*d1 (v₂ · s) q) Q1 :=
   (slQ hv2_q_c (iicS hs))
  have hsr : gv2 s=oR (fun q=>-2*√q*d1 (v₂ · s) q) hcs :=
   sReq hv2_q_c (iicS hs) hcs
  rw [hsr]
  simpa using PoRB hvs_cd
 intro t ht
 have htI : t ∈ Ioo (9*δ) S := ⟨by linarith [ht.1],ht.2⟩
 have hduh := dWL2 h9S htI hw2_c21 hw2_bc hv2_c hw2_eq hgv2_c hgv2_bd hPV2
 have hw_c21_7 : C21_1D (Ioo (7*δ) S) (Ico (7*δ) S) w :=
  ⟨hw_c21_6.1.mono (pmR fun s hs=>⟨by linarith [hs.1],hs.2⟩),
   fun s hs=>hw_c21_6.2.1 s ⟨by linarith [hs.1],hs.2⟩,
   hw_c21_6.2.2.1.mono (pmR fun s hs=>⟨by linarith [hs.1],hs.2⟩),
   hw_c21_6.2.2.2.1.mono (pmR fun s hs=>⟨by linarith [hs.1],hs.2⟩),
   fun x hx=>(hw_c21_6.2.2.2.2.1 x hx).mono fun s hs=>⟨by linarith [hs.1],hs.2⟩,
   hw_c21_6.2.2.2.2.2.mono (pmR fun s hs=>⟨by linarith [hs.1],hs.2⟩)⟩
 have hinit : √(∫ q in (0:ℝ)..1,w₂ q (9*δ)^2) ≤ M_wt2_1 :=
  L2d hk.1 hMwt21 hw_c21_7.1 hw_c21_7.2.2.2.2.1 hw_c21_7.2.2.2.2.2 hwt_L2 (9*δ)
   ⟨by linarith [hk.2],h9S⟩
 have htd : δ ≤ t - 9*δ := by linarith [ht.1]
 have htT : t - 9*δ ≤ T := by linarith [ht.2,hST]
 have hlap_bd : √(∫ q in (0:ℝ)..1,L1 (w₂ · t) q^2) ≤ C_w_lap2 := by
  have h1 := mLm (dNl zL1 hδ htd) hinit (sNn _) (by positivity)
  have h2 := mNr (mNl (sLs htT) (by norm_num : (0:ℝ) ≤ 2)) hMgv2_nn
  dsimp only [C_w_lap2];linarith
 refine ⟨hlap_bd,fun q hq=>?_⟩
 have hsq := sqdL (hw2_c21.2.1 t htI) hq
 rw [aM,aOn (sNn q)] at hsq
 dsimp only [M_w2];linarith
set_option maxHeartbeats 800000 in
private theorem s4u2
  {S T δ CU MW M_LapW C_D1 C_w_lap1 M_w1 K_Du1 K_ut2_1 K_uinf1 C_w_lap2 M_w2 hstep kstep : ℝ}
  {U₀ V₀ W₀ : ℝ → ℝ} {U V W : ℝ → ℝ → ℝ} (h : Sol1D S U₀ V₀ W₀ U V W)
  (hδ : 0 < δ) (hST : S ≤ T) (h14δ : 14*δ < S)
  (hCU : 0 ≤ CU) (hMW : 0 ≤ MW) (hMLapW : 0 ≤ M_LapW) (_hCD1 : 0 ≤ C_D1)
  (hCwl1 : 0 ≤ C_w_lap1) (hMw1 : 0 ≤ M_w1) (_hKDu1 : 0 ≤ K_Du1) (hKut21 : 0 ≤ K_ut2_1)
  (hKu1 : 0 ≤ K_uinf1) (hCwl2_nn : 0 ≤ C_w_lap2) (hMw2 : 0 ≤ M_w2)
  (hh : hstep ∈ Ioo 0 δ) (hk : kstep ∈ Ioo 0 δ)
  (hU_bd : ∀ t ∈ Ico 0 S,∀ q ∈ Q1,U q t ≤ CU)
  (hWq_bd : ∀ t ∈ Ioo 0 S,∀ q ∈ Q1,√q*|d1 (W · t) q| ≤ MW)
  (hWlap_pt : ∀ t ∈ Ico δ S,∀ q ∈ Q1,|L1 (W · t) q| ≤ M_LapW)
  (hDU_bd : ∀ s ∈ Ico (2*δ) S,(1 / 2)*∫ q in (0:ℝ)..1,4*q*d1 (U · s) q^2 ≤ C_D1)
  (hw_lap : ∀ r ∈ Ioo 0 δ,∀ t ∈ Ico (4*δ) S,
   √(∫ q in (0:ℝ)..1,L1 (dQ r W · t) q^2) ≤ C_w_lap1 ∧
   ∀ q ∈ Q1,√q*|d1 (dQ r W · t) q| ≤ M_w1)
  (hu_Du : ∀ r ∈ Ioo 0 δ,∀ s ∈ Ico (6*δ) S,
   (1 / 2)*∫ q in (0:ℝ)..1,4*q*d1 (dQ r U · s) q^2 ≤ K_Du1)
  (hu_ut2 : ∀ b ∈ Ico (6*δ) S,(∫ s in (6*δ)..b,∫ q in (0:ℝ)..1,deriv (dQ hstep U q) s^2) ≤ K_ut2_1)
  (hu_inf : ∀ r ∈ Ioo 0 δ,∀ t ∈ Ico (7*δ) S,∀ q ∈ Q1,|dQ r U q t| ≤ K_uinf1)
  (hw2_bounds : ∀ t ∈ Ico (10*δ) S,
   √(∫ q in (0:ℝ)..1,L1 (dQ kstep (dQ hstep W) · t) q^2) ≤ C_w_lap2 ∧
   ∀ q ∈ Q1,√q*|d1 (dQ kstep (dQ hstep W) · t) q| ≤ M_w2) :
  let M_F2 := 4*K_uinf1*M_w1+2*CU*M_w2
  let M_G2 := 2*(2*M_w1*√(2*K_Du1)+K_uinf1*C_w_lap1)+(2*M_w2*√(2*C_D1)+CU*C_w_lap2)
  let K_u0_2 := (K_ut2_1 / δ+2*M_F2^2*(T - 10*δ))*exp (8*MW^2*(T - 10*δ))
  let K_u1_2 := K_ut2_1 / δ+(8*MW^2*K_u0_2+2*M_F2^2)*(T - 10*δ)
  let K_R0_2 := (3 / 2)*(M_LapW^2*K_u0_2+M_G2^2)
  let K_Du2 := (K_u1_2 / (2*δ)+K_R0_2*(T - 10*δ))*exp (12*MW^2*(T - 10*δ))
  let M_R2 := √(24*MW^2*K_Du2+2*K_R0_2)
  let K_uinf2 := (2+3 / (2*√δ))*√K_u0_2+(2*(T - 10*δ)+3*√(T - 10*δ))*M_R2
  ∀ t ∈ Ico (13*δ) S,∀ q ∈ Q1,|dQ kstep (dQ hstep U) q t| ≤ K_uinf2 := by
 intro M_F2 M_G2 K_u0_2 K_u1_2 K_R0_2 K_Du2 M_R2 K_uinf2
 have hMF2_nn : 0 ≤ M_F2 := by dsimp [M_F2];positivity
 have hMG2_nn : 0 ≤ M_G2 := by dsimp [M_G2];positivity
 let u := dQ hstep U
 let w := dQ hstep W
 let u₂ := dQ kstep u
 let w₂ := dQ kstep w
 have hu_c21_6 : C21_1D (Ioo (6*δ) S) (Ico (6*δ) S) u := by
  have h0 : C21_1D (Ioo hstep S) (Ico hstep S) u := by simpa [zA] using C21d hh.1 h.hU
  have hsubI : Ioo (6*δ) S ⊆ Ioo hstep S := fun s hs=>⟨by linarith [hh.2,hs.1],hs.2⟩
  have hsubJ : Ico (6*δ) S ⊆ Ico hstep S := fun s hs=>⟨by linarith [hh.2,hs.1],hs.2⟩
  exact C21m hsubI hsubJ h0
 have hw_c21_6 : C21_1D (Ioo (6*δ) S) (Ico (6*δ) S) w := by
  have h0 : C21_1D (Ioo hstep S) (Ico hstep S) w := by simpa [zA] using C21d hh.1 h.hW
  have hsubI : Ioo (6*δ) S ⊆ Ioo hstep S := fun s hs=>⟨by linarith [hh.2,hs.1],hs.2⟩
  have hsubJ : Ico (6*δ) S ⊆ Ico hstep S := fun s hs=>⟨by linarith [hh.2,hs.1],hs.2⟩
  exact C21m hsubI hsubJ h0
 have hu_bc6 : ∀ s ∈ Ioo (6*δ) S,d1 (u · s) 1=0 := fun s hs=>by
  rw [d1d ((h.hU.2.1 s ⟨by linarith [hs.1],hs.2⟩).of_le (by norm_num))
   ((h.hU.2.1 (s - hstep) ⟨by linarith [hh.2,hs.1],by linarith [hh.1,hs.2]⟩).of_le (by norm_num)) 1 ⟨by norm_num,le_rfl⟩,
   (h.hbc s ⟨by linarith [hs.1],hs.2⟩).1,(h.hbc (s - hstep) ⟨by linarith [hh.2,hs.1],by linarith [hh.1,hs.2]⟩).1];ring
 have hw_bc6 : ∀ s ∈ Ioo (6*δ) S,d1 (w · s) 1=0 := fun s hs=>by
  rw [d1d ((h.hW.2.1 s ⟨by linarith [hs.1],hs.2⟩).of_le (by norm_num))
   ((h.hW.2.1 (s - hstep) ⟨by linarith [hh.2,hs.1],by linarith [hh.1,hs.2]⟩).of_le (by norm_num)) 1 ⟨by norm_num,le_rfl⟩,
   (h.hbc s ⟨by linarith [hs.1],hs.2⟩).2,(h.hbc (s - hstep) ⟨by linarith [hh.2,hs.1],by linarith [hh.1,hs.2]⟩).2];ring
 have hu2_c21 : C21_1D (Ioo (10*δ) S) (Ico (10*δ) S) u₂ := by
  have h0 := C21d hk.1 hu_c21_6
  have hsubI : Ioo (10*δ) S ⊆ Ioo (6*δ+kstep) S := fun s hs=>⟨by linarith [hk.2,hs.1],hs.2⟩
  have hsubJ : Ico (10*δ) S ⊆ Ico (6*δ+kstep) S := fun s hs=>⟨by linarith [hk.2,hs.1],hs.2⟩
  exact C21m hsubI hsubJ h0
 have hu2_bc : ∀ s ∈ Ioo (10*δ) S,d1 (u₂ · s) 1=0 := fun s hs=>by
  rw [d1d ((hu_c21_6.2.1 s ⟨by linarith [hs.1],hs.2⟩).of_le (by norm_num))
   ((hu_c21_6.2.1 (s - kstep) ⟨by linarith [hk.2,hs.1],by linarith [hk.1,hs.2]⟩).of_le (by norm_num)) 1 ⟨by norm_num,le_rfl⟩,
   hu_bc6 s ⟨by linarith [hs.1],hs.2⟩,hu_bc6 (s - kstep) ⟨by linarith [hk.2,hs.1],by linarith [hk.1,hs.2]⟩];ring
 have hW_c21 : C21_1D (Ioo (10*δ) S) (Ico (10*δ) S) W :=
  ⟨h.hW.1.mono (pmR fun s hs=>⟨by linarith [hs.1],hs.2⟩),
   fun s hs=>h.hW.2.1 s ⟨by linarith [hs.1],hs.2⟩,
   h.hW.2.2.1.mono (pmR fun s hs=>⟨by linarith [hs.1],hs.2⟩),
   h.hW.2.2.2.1.mono (pmR fun s hs=>⟨by linarith [hs.1],hs.2⟩),
   fun x hx=>(h.hW.2.2.2.2.1 x hx).mono fun s hs=>⟨by linarith [hs.1],hs.2⟩,
   h.hW.2.2.2.2.2.mono (pmR fun s hs=>⟨by linarith [hs.1],hs.2⟩)⟩
 let wk := dQ kstep W
 let uk := dQ kstep U
 have hwk_c21 : C21_1D (Ioo (10*δ) S) (Ico (10*δ) S) wk := by
  have h0 : C21_1D (Ioo kstep S) (Ico kstep S) wk := by simpa [zA] using C21d hk.1 h.hW
  have hsubI : Ioo (10*δ) S ⊆ Ioo kstep S := fun s hs=>⟨by linarith [hk.2,hs.1],hs.2⟩
  have hsubJ : Ico (10*δ) S ⊆ Ico kstep S := fun s hs=>⟨by linarith [hk.2,hs.1],hs.2⟩
  exact C21m hsubI hsubJ h0
 have huk_c21_6 : C21_1D (Ioo (6*δ) S) (Ico (6*δ) S) uk := by
  have h0 : C21_1D (Ioo kstep S) (Ico kstep S) uk := by simpa [zA] using C21d hk.1 h.hU
  have hsubI : Ioo (6*δ) S ⊆ Ioo kstep S := fun s hs=>⟨by linarith [hk.2,hs.1],hs.2⟩
  have hsubJ : Ico (6*δ) S ⊆ Ico kstep S := fun s hs=>⟨by linarith [hk.2,hs.1],hs.2⟩
  exact C21m hsubI hsubJ h0
 have hw2_c21_10 : C21_1D (Ioo (10*δ) S) (Ico (10*δ) S) w₂ := by
  have h0 := C21d hk.1 hw_c21_6
  have hsubI : Ioo (10*δ) S ⊆ Ioo (6*δ+kstep) S := fun s hs=>⟨by linarith [hk.2,hs.1],hs.2⟩
  have hsubJ : Ico (10*δ) S ⊆ Ico (6*δ+kstep) S := fun s hs=>⟨by linarith [hk.2,hs.1],hs.2⟩
  exact C21m hsubI hsubJ h0
 let Fa (q s : ℝ) : ℝ := u q (s - kstep)*d1 (wk · s) q
 let Fb (q s : ℝ) : ℝ := uk q (s - hstep)*d1 (w · s) q
 let Fc (q s : ℝ) : ℝ := U q (s - hstep - kstep)*d1 (w₂ · s) q
 let F2 (q s : ℝ) : ℝ := Fa q s+Fb q s+Fc q s
 let Ga (q s : ℝ) : ℝ := 4*q*d1 (u · (s - kstep)) q*d1 (wk · s) q+u q (s - kstep)*L1 (wk · s) q
 let Gb (q s : ℝ) : ℝ := 4*q*d1 (uk · (s - hstep)) q*d1 (w · s) q+uk q (s - hstep)*L1 (w · s) q
 let Gc (q s : ℝ) : ℝ := 4*q*d1 (U · (s - hstep - kstep)) q*d1 (w₂ · s) q+U q (s - hstep - kstep)*L1 (w₂ · s) q
 let G2 (q s : ℝ) : ℝ := Ga q s+Gb q s+Gc q s
 have hsk : ∀ s ∈ Ioo (10*δ) S,s - kstep ∈ Ioo (6*δ) S := fun s hs=>⟨by linarith [hk.2,hs.1],by linarith [hk.1,hs.2]⟩
 have hsh : ∀ s ∈ Ioo (10*δ) S,s - hstep ∈ Ioo (6*δ) S := fun s hs=>⟨by linarith [hh.2,hs.1],by linarith [hh.1,hs.2]⟩
 have hshk : ∀ s ∈ Ioo (10*δ) S,s - hstep - kstep ∈ Ioo 0 S := fun s hs=>⟨by linarith [hh.2,hk.2,hs.1],by linarith [hh.1,hk.1,hs.2]⟩
 have hF2_c : CO (uncurry F2) (Q1 ×ˢ Ioo (10*δ) S) := by
  have cFa : CO (uncurry Fa) (Q1 ×ˢ Ioo (10*δ) S) :=
   (hu_c21_6.1.comp (cF.prodMk (cS.sub (cCn (y := kstep)))).continuousOn
    (fun p hp=>⟨hp.1,iicS (hsk p.2 hp.2)⟩)).mul hwk_c21.2.2.1
  have cFb : CO (uncurry Fb) (Q1 ×ˢ Ioo (10*δ) S) :=
   (huk_c21_6.1.comp (cF.prodMk (cS.sub (cCn (y := hstep)))).continuousOn
    (fun p hp=>⟨hp.1,iicS (hsh p.2 hp.2)⟩)).mul
    (hw_c21_6.2.2.1.mono (pmR fun s hs=>⟨by linarith [hs.1],hs.2⟩))
  have cFc : CO (uncurry Fc) (Q1 ×ˢ Ioo (10*δ) S) :=
   (h.hU.1.comp (cF.prodMk ((cS.sub (cCn (y := hstep))).sub (cCn (y := kstep)))).continuousOn
    (fun p hp=>⟨hp.1,iicS (hshk p.2 hp.2)⟩)).mul hw2_c21_10.2.2.1
  exact (cFa.add cFb).add cFc
 have hG2_c : CO (uncurry G2) (Q1 ×ˢ Ioo (10*δ) S) := by
  have cusk : CO (fun p : ℝ × ℝ=>u p.1 (p.2 - kstep)) (Q1 ×ˢ Ioo (10*δ) S) :=
   hu_c21_6.1.comp (cF.prodMk (cS.sub (cCn (y := kstep)))).continuousOn
    (fun p hp=>⟨hp.1,iicS (hsk p.2 hp.2)⟩)
  have cu1sk : CO (fun p : ℝ × ℝ=>d1 (u · (p.2 - kstep)) p.1) (Q1 ×ˢ Ioo (10*δ) S) :=
   hu_c21_6.2.2.1.comp (cF.prodMk (cS.sub (cCn (y := kstep)))).continuousOn
    (fun p hp=>⟨hp.1,hsk p.2 hp.2⟩)
  have cLwk : CO (fun p : ℝ × ℝ=>L1 (wk · p.2) p.1) (Q1 ×ˢ Ioo (10*δ) S) :=
   coC.mul ((coF1.mul hwk_c21.2.2.2.1).add hwk_c21.2.2.1)
  have cGa : CO (uncurry Ga) (Q1 ×ˢ Ioo (10*δ) S) :=
   (((coC.mul coF1).mul cu1sk).mul hwk_c21.2.2.1).add (cusk.mul cLwk)
  have cuksh : CO (fun p : ℝ × ℝ=>uk p.1 (p.2 - hstep)) (Q1 ×ˢ Ioo (10*δ) S) :=
   huk_c21_6.1.comp (cF.prodMk (cS.sub (cCn (y := hstep)))).continuousOn
    (fun p hp=>⟨hp.1,iicS (hsh p.2 hp.2)⟩)
  have cuk1sh : CO (fun p : ℝ × ℝ=>d1 (uk · (p.2 - hstep)) p.1) (Q1 ×ˢ Ioo (10*δ) S) :=
   huk_c21_6.2.2.1.comp (cF.prodMk (cS.sub (cCn (y := hstep)))).continuousOn
    (fun p hp=>⟨hp.1,hsh p.2 hp.2⟩)
  have cw1_10 : CO (fun p : ℝ × ℝ=>d1 (w · p.2) p.1) (Q1 ×ˢ Ioo (10*δ) S) :=
   hw_c21_6.2.2.1.mono (pmR fun s hs=>⟨by linarith [hs.1],hs.2⟩)
  have cLw : CO (fun p : ℝ × ℝ=>L1 (w · p.2) p.1) (Q1 ×ˢ Ioo (10*δ) S) :=
   coC.mul ((coF1.mul (hw_c21_6.2.2.2.1.mono (pmR fun s hs=>⟨by linarith [hs.1],hs.2⟩))).add cw1_10)
  have cGb : CO (uncurry Gb) (Q1 ×ˢ Ioo (10*δ) S) :=
   (((coC.mul coF1).mul cuk1sh).mul cw1_10).add (cuksh.mul cLw)
  have cUshk : CO (fun p : ℝ × ℝ=>U p.1 (p.2 - hstep - kstep)) (Q1 ×ˢ Ioo (10*δ) S) :=
   h.hU.1.comp (cF.prodMk ((cS.sub (cCn (y := hstep))).sub (cCn (y := kstep)))).continuousOn
    (fun p hp=>⟨hp.1,iicS (hshk p.2 hp.2)⟩)
  have cU1shk : CO (fun p : ℝ × ℝ=>d1 (U · (p.2 - hstep - kstep)) p.1) (Q1 ×ˢ Ioo (10*δ) S) :=
   h.hU.2.2.1.comp (cF.prodMk ((cS.sub (cCn (y := hstep))).sub (cCn (y := kstep)))).continuousOn
    (fun p hp=>⟨hp.1,hshk p.2 hp.2⟩)
  have cLw2 : CO (fun p : ℝ × ℝ=>L1 (w₂ · p.2) p.1) (Q1 ×ˢ Ioo (10*δ) S) :=
   coC.mul ((coF1.mul hw2_c21_10.2.2.2.1).add hw2_c21_10.2.2.1)
  have cGc : CO (uncurry Gc) (Q1 ×ˢ Ioo (10*δ) S) :=
   (((coC.mul coF1).mul cU1shk).mul hw2_c21_10.2.2.1).add (cUshk.mul cLw2)
  exact (cGa.add cGb).add cGc
 have hF2_bc : ∀ s ∈ Ioo (10*δ) S,F2 1 s=0 := by
  intro s hs
  have h1 : d1 (wk · s) 1=0 := by
   rw [d1d ((h.hW.2.1 s ⟨by linarith [hs.1],hs.2⟩).of_le (by norm_num))
    ((h.hW.2.1 (s - kstep) ⟨by linarith [hk.2,hs.1],by linarith [hk.1,hs.2]⟩).of_le (by norm_num)) 1 ⟨by norm_num,le_rfl⟩,
    (h.hbc s ⟨by linarith [hs.1],hs.2⟩).2,(h.hbc (s - kstep) ⟨by linarith [hk.2,hs.1],by linarith [hk.1,hs.2]⟩).2];ring
  have h2 : d1 (w · s) 1=0 := hw_bc6 s ⟨by linarith [hs.1],hs.2⟩
  have h3 : d1 (w₂ · s) 1=0 := by
   rw [d1d ((hw_c21_6.2.1 s ⟨by linarith [hs.1],hs.2⟩).of_le (by norm_num))
    ((hw_c21_6.2.1 (s - kstep) (hsk s hs)).of_le (by norm_num)) 1 ⟨by norm_num,le_rfl⟩,
    hw_bc6 s ⟨by linarith [hs.1],hs.2⟩,hw_bc6 (s - kstep) (hsk s hs)];ring
  dsimp only [F2,Fa,Fb,Fc];rw [h1,h2,h3];ring
 have hFG2 : ∀ s ∈ Ioo (10*δ) S,∀ q ∈ Qo,HasDerivAt (fun x=>4*x*F2 x s) (G2 q s) q := by
  intro s hs q hq
  have hd_pair : ∀ {B C : ℝ → ℝ},CD ℝ 1 B Q1 → CD ℝ 2 C Q1 →
    HasDerivAt (fun x=>4*x*(B x*d1 C x)) (4*q*d1 B q*d1 C q+B q*L1 C q) q := by
   intro B C hB hC
   have hC1 : CD ℝ 1 (d1 C) Q1 := hC.derivWithin (udQ) (by norm_num)
   have heq : (fun x=>4*x*(B x*d1 C x))=fun x=>4*x*B x*d1 C x := by ext x;ring
   rw [heq]
   refine ((((hdI q).const_mul 4).mul (hdQ hB hq)).mul
    (hdQ hC1 hq)).congr_deriv ?_
   simp only [pMa,id_eq,L1,d2,d1];ring
  have da := hd_pair ((hu_c21_6.2.1 (s - kstep) (hsk s hs)).of_le (by norm_num)) (hwk_c21.2.1 s hs)
  have db := hd_pair ((huk_c21_6.2.1 (s - hstep) (hsh s hs)).of_le (by norm_num)) (hw_c21_6.2.1 s ⟨by linarith [hs.1],hs.2⟩)
  have dc := hd_pair ((h.hU.2.1 (s - hstep - kstep) (hshk s hs)).of_le (by norm_num)) (hw2_c21_10.2.1 s hs)
  have heqf : (fun x=>4*x*F2 x s)=fun x =>
    4*x*(u x (s - kstep)*d1 (wk · s) x)+4*x*(uk x (s - hstep)*d1 (w · s) x) +
    4*x*(U x (s - hstep - kstep)*d1 (w₂ · s) x) := by ext x;dsimp only [F2,Fa,Fb,Fc];ring
  rw [heqf]
  exact (da.add db).add dc
 have hu2_eq : ∀ q ∈ Ico (0:ℝ) 1,∀ s ∈ Ioo (10*δ) S,
   deriv (u₂ q) s=L1 (u₂ · s) q - 4*q*d1 (u₂ · s) q*d1 (W · s) q - u₂ q s*L1 (W · s) q - G2 q s := by
  intro q hq s hs
  have hqQ : q ∈ Q1 := ⟨hq.1,hq.2.le⟩
  have hs1 : s ∈ Ioo (6*δ) S := ⟨by linarith [hs.1],hs.2⟩
  have hs2 : s - kstep ∈ Ioo (6*δ) S := hsk s hs
  have hueq_u : ∀ τ ∈ Ioo (6*δ) S,
    deriv (u q) τ=L1 (u · τ) q - 4*q*d1 (u · τ) q*d1 (W · τ) q - u q τ*L1 (W · τ) q -
     (4*q*d1 (U · (τ - hstep)) q*d1 (w · τ) q+U q (τ - hstep)*L1 (w · τ) q) := by
   intro τ hτ
   have hτ1 : τ ∈ Ioo 0 S := ⟨by linarith [hτ.1],hτ.2⟩
   have hτ2 : τ - hstep ∈ Ioo 0 S := ⟨by linarith [hh.2,hτ.1],by linarith [hh.1,hτ.2]⟩
   rw [dtd hh.1 h.hU.2.2.2.2.1 hqQ ⟨by linarith [hh.2,hτ.1],hτ.2⟩,
    L1d (h.hU.2.1 τ hτ1) (h.hU.2.1 (τ - hstep) hτ2) q hqQ,
    d1d ((h.hU.2.1 τ hτ1).of_le (by norm_num)) ((h.hU.2.1 (τ - hstep) hτ2).of_le (by norm_num)) q hqQ,
    d1d ((h.hW.2.1 τ hτ1).of_le (by norm_num)) ((h.hW.2.1 (τ - hstep) hτ2).of_le (by norm_num)) q hqQ,
    L1d (h.hW.2.1 τ hτ1) (h.hW.2.1 (τ - hstep) hτ2) q hqQ,
    (h.hpde q hq τ hτ1).1,(h.hpde q hq (τ - hstep) hτ2).1]
   dsimp only [u,w,dQ,L1];ring
  rw [dtd hk.1 hu_c21_6.2.2.2.2.1 hqQ ⟨by linarith [hk.2,hs.1],hs.2⟩,
   L1d (hu_c21_6.2.1 s hs1) (hu_c21_6.2.1 (s - kstep) hs2) q hqQ,
   d1d ((hu_c21_6.2.1 s hs1).of_le (by norm_num)) ((hu_c21_6.2.1 (s - kstep) hs2).of_le (by norm_num)) q hqQ,
   hueq_u s hs1,hueq_u (s - kstep) hs2]
  dsimp only [G2,Ga,Gb,Gc,u₂,w₂,wk,uk]
  rw [d1d ((h.hW.2.1 s ⟨by linarith [hs.1],hs.2⟩).of_le (by norm_num))
    ((h.hW.2.1 (s - kstep) ⟨by linarith [hk.2,hs.1],by linarith [hk.1,hs.2]⟩).of_le (by norm_num)) q hqQ,
   L1d (h.hW.2.1 s ⟨by linarith [hs.1],hs.2⟩)
    (h.hW.2.1 (s - kstep) ⟨by linarith [hk.2,hs.1],by linarith [hk.1,hs.2]⟩) q hqQ,
   d1d ((h.hU.2.1 (s - hstep) ⟨by linarith [hh.2,hs.1],by linarith [hh.1,hs.2]⟩).of_le (by norm_num))
    ((h.hU.2.1 (s - hstep - kstep) (hshk s hs)).of_le (by norm_num)) q hqQ,
   d1d ((hw_c21_6.2.1 s hs1).of_le (by norm_num)) ((hw_c21_6.2.1 (s - kstep) hs2).of_le (by norm_num)) q hqQ,
   L1d (hw_c21_6.2.1 s hs1) (hw_c21_6.2.1 (s - kstep) hs2) q hqQ]
  have hcomm : s - kstep - hstep=s - hstep - kstep := by ring
  rw [hcomm]
  dsimp only [dQ];ring
 have hF2_bd : ∀ s ∈ Ioo (10*δ) S,√(∫ q in (0:ℝ)..1,4*q*F2 q s^2) ≤ M_F2 := by
  intro s hs
  have cFa : CO (fun q=>2*√q*Fa q s) Q1 :=
   (coC.mul coSq.continuousOn).mul
    (((hu_c21_6.2.1 (s - kstep) (hsk s hs)).continuousOn).mul (slQ hwk_c21.2.2.1 hs))
  have cFb : CO (fun q=>2*√q*Fb q s) Q1 :=
   (coC.mul coSq.continuousOn).mul
    (((huk_c21_6.2.1 (s - hstep) (hsh s hs)).continuousOn).mul (slQ hw_c21_6.2.2.1 ⟨by linarith [hs.1],hs.2⟩))
  have cFc : CO (fun q=>2*√q*Fc q s) Q1 :=
   (coC.mul coSq.continuousOn).mul
    (((h.hU.2.1 (s - hstep - kstep) (hshk s hs)).continuousOn).mul (slQ hw2_c21_10.2.2.1 hs))
  have cFab : CO (fun q=>2*√q*Fa q s+2*√q*Fb q s) Q1 := cFa.add cFb
  have cFabc : CO (fun q=>(2*√q*Fa q s+2*√q*Fb q s)+2*√q*Fc q s) Q1 := cFab.add cFc
  have cSum : CO (fun q=>2*√q*F2 q s) Q1 :=
   cFabc.congr fun q _=>by dsimp only [F2];ring
  have hvec : oR (fun q=>2*√q*F2 q s) cSum=oR _ cFa+oR _ cFb+oR _ cFc := by
   calc oR (fun q=>2*√q*F2 q s) cSum
        =oR _ cFabc := oRc _ _ (fun _ _=>by dsimp only [F2];ring)
        _ = oR _ cFab+oR _ cFc := oRa cFab cFc
        _ = oR _ cFa+oR _ cFb+oR _ cFc := by rw [oRa cFa cFb]
  have hcongr_sq : ∀ {f : ℝ → ℝ},(∫ q in (0:ℝ)..1,(2*√q*f q)^2)=∫ q in (0:ℝ)..1,4*q*f q^2 :=
   fun {f}=>iCg fun q hq=>by
    have hq0 : 0 ≤ q := (by simpa [uOl z1] using hq : q ∈ Q1).1
    rw [mP,mP,sqS hq0];ring
  have hna : ‖oR _ cFa‖ ≤ 2*K_uinf1*M_w1 := by
   rw [← sSq (nNn _),noR,hcongr_sq]
   dsimp only [Fa]
   exact pair_F_L2 hKu1 hMw1 (hu_c21_6.2.1 (s - kstep) (hsk s hs)).continuousOn
    (slQ hwk_c21.2.2.1 hs)
    (fun q hq=>hu_inf hstep hh (s - kstep) ⟨by linarith [hk.2,hs.1],by linarith [hk.1,hs.2]⟩ q hq)
    (fun q hq=>(hw_lap kstep hk s ⟨by linarith [hs.1],hs.2⟩).2 q hq)
  have hnb : ‖oR _ cFb‖ ≤ 2*K_uinf1*M_w1 := by
   rw [← sSq (nNn _),noR,hcongr_sq]
   dsimp only [Fb]
   exact pair_F_L2 hKu1 hMw1 (huk_c21_6.2.1 (s - hstep) (hsh s hs)).continuousOn
    (slQ hw_c21_6.2.2.1 ⟨by linarith [hs.1],hs.2⟩)
    (fun q hq=>hu_inf kstep hk (s - hstep) ⟨by linarith [hh.2,hs.1],by linarith [hh.1,hs.2]⟩ q hq)
    (fun q hq=>(hw_lap hstep hh s ⟨by linarith [hs.1],hs.2⟩).2 q hq)
  have hnc : ‖oR _ cFc‖ ≤ 2*CU*M_w2 := by
   rw [← sSq (nNn _),noR,hcongr_sq]
   dsimp only [Fc]
   exact pair_F_L2 hCU hMw2 (h.hU.2.1 (s - hstep - kstep) (hshk s hs)).continuousOn
    (slQ hw2_c21_10.2.2.1 hs)
    (fun q hq=>by
     rw [aOn (h.hpos q hq (s - hstep - kstep) (hshk s hs)).1.le]
     exact hU_bd (s - hstep - kstep) (iicS (hshk s hs)) q hq)
    (fun q hq=>(hw2_bounds s (iicS hs)).2 q hq)
  rw [← hcongr_sq,← noR cSum,sSq (nNn _),hvec]
  calc ‖oR _ cFa+oR _ cFb+oR _ cFc‖
        ≤ ‖oR _ cFa+oR _ cFb‖+‖oR _ cFc‖ := nAl _ _
       _ ≤ ‖oR _ cFa‖+‖oR _ cFb‖+‖oR _ cFc‖ := by linarith [nAl (oR _ cFa) (oR _ cFb)]
       _ ≤ M_F2 := by dsimp [M_F2];linarith
 have hG2_bd : ∀ s ∈ Ioo (10*δ) S,√(∫ q in (0:ℝ)..1,G2 q s^2) ≤ M_G2 := by
  intro s hs
  have hs6 : s ∈ Ioo (6*δ) S := ⟨by linarith [hs.1],hs.2⟩
  have cwk1 : CO (d1 (wk · s)) Q1 := slQ hwk_c21.2.2.1 hs
  have cwkL : CO (L1 (wk · s)) Q1 :=
   coC.mul ((coI.mul (slQ hwk_c21.2.2.2.1 hs)).add cwk1)
  have cw1 : CO (d1 (w · s)) Q1 := slQ hw_c21_6.2.2.1 hs6
  have cwL : CO (L1 (w · s)) Q1 :=
   coC.mul ((coI.mul (slQ hw_c21_6.2.2.2.1 hs6)).add cw1)
  have cw21 : CO (d1 (w₂ · s)) Q1 := slQ hw2_c21_10.2.2.1 hs
  have cw2L : CO (L1 (w₂ · s)) Q1 :=
   coC.mul ((coI.mul (slQ hw2_c21_10.2.2.2.1 hs)).add cw21)
  have cGa : CO (Ga · s) Q1 :=
   (((coC.mul coI).mul (slQ hu_c21_6.2.2.1 (hsk s hs))).mul cwk1).add
    (((hu_c21_6.2.1 (s - kstep) (hsk s hs)).continuousOn).mul cwkL)
  have cGb : CO (Gb · s) Q1 :=
   (((coC.mul coI).mul (slQ huk_c21_6.2.2.1 (hsh s hs))).mul cw1).add
    (((huk_c21_6.2.1 (s - hstep) (hsh s hs)).continuousOn).mul cwL)
  have cGc : CO (Gc · s) Q1 :=
   (((coC.mul coI).mul (slQ h.hU.2.2.1 (hshk s hs))).mul cw21).add
    (((h.hU.2.1 (s - hstep - kstep) (hshk s hs)).continuousOn).mul cw2L)
  have cGab : CO (fun q=>Ga q s+Gb q s) Q1 := cGa.add cGb
  have cGabc : CO (fun q=>(Ga q s+Gb q s)+Gc q s) Q1 := cGab.add cGc
  have cSum : CO (G2 · s) Q1 := cGabc
  have hvec : oR (G2 · s) cSum=oR _ cGa+oR _ cGb+oR _ cGc := by
   calc oR (G2 · s) cSum
        =oR _ cGabc := oRc _ _ (fun _ _=>rfl)
        _ = oR _ cGab+oR _ cGc := oRa cGab cGc
        _ = oR _ cGa+oR _ cGb+oR _ cGc := by rw [oRa cGa cGb]
  have hna : ‖oR _ cGa‖ ≤ 2*M_w1*√(2*K_Du1)+K_uinf1*C_w_lap1 := by
   rw [← sSq (nNn _),noR]
   dsimp only [Ga]
   exact pair_G_L2 hKu1 (by positivity) hMw1 hCwl1
    (hu_c21_6.2.1 (s - kstep) (hsk s hs)).continuousOn (slQ hu_c21_6.2.2.1 (hsk s hs)) cwk1 cwkL
    (fun q hq=>hu_inf hstep hh (s - kstep) ⟨by linarith [hk.2,hs.1],by linarith [hk.1,hs.2]⟩ q hq)
    (sLs (by linarith [hu_Du hstep hh (s - kstep) (iicS (hsk s hs))]))
    (fun q hq=>(hw_lap kstep hk s ⟨by linarith [hs.1],hs.2⟩).2 q hq)
    (hw_lap kstep hk s ⟨by linarith [hs.1],hs.2⟩).1
  have hnb : ‖oR _ cGb‖ ≤ 2*M_w1*√(2*K_Du1)+K_uinf1*C_w_lap1 := by
   rw [← sSq (nNn _),noR]
   dsimp only [Gb]
   exact pair_G_L2 hKu1 (by positivity) hMw1 hCwl1
    (huk_c21_6.2.1 (s - hstep) (hsh s hs)).continuousOn (slQ huk_c21_6.2.2.1 (hsh s hs)) cw1 cwL
    (fun q hq=>hu_inf kstep hk (s - hstep) ⟨by linarith [hh.2,hs.1],by linarith [hh.1,hs.2]⟩ q hq)
    (sLs (by linarith [hu_Du kstep hk (s - hstep) (iicS (hsh s hs))]))
    (fun q hq=>(hw_lap hstep hh s ⟨by linarith [hs.1],hs.2⟩).2 q hq)
    (hw_lap hstep hh s ⟨by linarith [hs.1],hs.2⟩).1
  have hnc : ‖oR _ cGc‖ ≤ 2*M_w2*√(2*C_D1)+CU*C_w_lap2 := by
   rw [← sSq (nNn _),noR]
   dsimp only [Gc]
   exact pair_G_L2 hCU (by positivity) hMw2 hCwl2_nn
    (h.hU.2.1 (s - hstep - kstep) (hshk s hs)).continuousOn (slQ h.hU.2.2.1 (hshk s hs)) cw21 cw2L
    (fun q hq=>by
     rw [aOn (h.hpos q hq (s - hstep - kstep) (hshk s hs)).1.le]
     exact hU_bd (s - hstep - kstep) (iicS (hshk s hs)) q hq)
    (sLs (by linarith [hDU_bd (s - hstep - kstep) ⟨by linarith [hh.2,hk.2,hs.1],by linarith [hh.1,hk.1,hs.2]⟩]))
    (fun q hq=>(hw2_bounds s (iicS hs)).2 q hq)
    (hw2_bounds s (iicS hs)).1
  rw [← noR cSum,sSq (nNn _),hvec]
  calc ‖oR _ cGa+oR _ cGb+oR _ cGc‖
        ≤ ‖oR _ cGa+oR _ cGb‖+‖oR _ cGc‖ := nAl _ _
       _ ≤ ‖oR _ cGa‖+‖oR _ cGb‖+‖oR _ cGc‖ := by linarith [nAl (oR _ cGa) (oR _ cGb)]
       _ ≤ M_G2 := by dsimp [M_G2];linarith
 have hu2_int0 : (∫ s in (10*δ)..(10*δ+δ),∫ q in (0:ℝ)..1,u₂ q s^2) ≤ K_ut2_1 := by
  refine L2td hk.1 (by linarith [hk.2]) (by linarith) (by linarith)
   (hu_c21_6.1.mono (pmR iicS)) hu_c21_6.2.2.2.2.1 hu_c21_6.2.2.2.2.2 ?_
  have hsub : Icc (6*δ) (10*δ+δ) ⊆ Ioo hstep S := fun s hs=>⟨by linarith [hh.2,hs.1],by linarith [hs.2]⟩
  have hu_c21_h : C21_1D (Ioo hstep S) (Ico hstep S) u := by simpa [zA] using C21d hh.1 h.hU
  have cUt2 : CO (fun s=>∫ q in (0:ℝ)..1,deriv (u q) s^2) (Icc (6*δ) (10*δ+δ)) :=
   cIQ ((hu_c21_h.2.2.2.2.2.mono (pmR hsub)).pow 2)
  have hmem : 10*δ - kstep ∈ uIcc (6*δ) (10*δ+δ) := by
   rw [uOl (by linarith)];exact ⟨by linarith [hk.2],by linarith [hk.1]⟩
  have hsp := iAa
   ((cUt2.intervalIntegrable_of_Icc (by linarith)).mono_set (uSu lMu hmem))
   ((cUt2.intervalIntegrable_of_Icc (by linarith)).mono_set (uSu hmem rMu))
  have hnn : 0 ≤ ∫ τ in (6*δ)..(10*δ - kstep),∫ q in (0:ℝ)..1,deriv (u q) τ^2 :=
   iNn (by linarith [hk.2]) fun _ _ =>
    iNn z1 fun _ _=>sqN _
  have hbd := hu_ut2 (10*δ+δ) ⟨by linarith,by linarith⟩
  linarith
 have hboot := lcb (a₀ := 10*δ) hδ hST (by linarith)
  hu2_c21 hu2_bc hW_c21 (fun s hs=>(h.hbc s ⟨by linarith [hs.1],hs.2⟩).2)
  hF2_c hF2_bc hG2_c hFG2 hu2_eq hMW hMLapW hMF2_nn hMG2_nn hKut21
  (fun s hs q hq=>⟨hWq_bd s ⟨by linarith [hs.1],hs.2⟩ q hq,hWlap_pt s ⟨by linarith [hs.1],hs.2⟩ q hq⟩)
  hF2_bd hG2_bd hu2_int0
 have h13 : 10*δ+3*δ=13*δ := by ring
 rw [h13] at hboot
 exact hboot.2.2.2
private theorem s4dq
  {S δ CU M_W1 K_uinf1 M_wq1 K_uinf2 hstep : ℝ}
  {U₀ V₀ W₀ : ℝ → ℝ} {U V W : ℝ → ℝ → ℝ} (h : Sol1D S U₀ V₀ W₀ U V W)
  (hδ : 0 < δ) (hCU : 0 ≤ CU) (hKu1 : 0 ≤ K_uinf1) (hh : hstep ∈ Ioo 0 δ)
  (hU_bd : ∀ t ∈ Ico 0 S,∀ q ∈ Q1,U q t ≤ CU)
  (hW1_bd : ∀ t ∈ Ico δ S,∀ q ∈ Q1,|d1 (W · t) q| ≤ M_W1)
  (hu_inf : ∀ t ∈ Ico (7*δ) S,∀ q ∈ Q1,|dQ hstep U q t| ≤ K_uinf1)
  (hdwq_bd : ∀ t ∈ Ico (9*δ) S,∀ q ∈ Q1,|d1 (dQ hstep W · t) q| ≤ M_wq1)
  (hu2_inf : ∀ kstep ∈ Ioo 0 δ,∀ t ∈ Ico (13*δ) S,∀ q ∈ Q1,|dQ kstep (dQ hstep U) q t| ≤ K_uinf2) :
  let M_uq1 := K_uinf1*M_W1+CU*M_wq1+K_uinf2 / 4
  ∀ t ∈ Ico (13*δ) S,∀ q ∈ Q1,|d1 (dQ hstep U · t) q| ≤ M_uq1 := by
 intro M_uq1 t ht q hq
 let u := dQ hstep U
 let w := dQ hstep W
 have hu_c21_6 : C21_1D (Ioo (6*δ) S) (Ico (6*δ) S) u := by
  have h0 : C21_1D (Ioo hstep S) (Ico hstep S) u := by simpa [zA] using C21d hh.1 h.hU
  have hsubI : Ioo (6*δ) S ⊆ Ioo hstep S := fun s hs=>⟨by linarith [hh.2,hs.1],hs.2⟩
  have hsubJ : Ico (6*δ) S ⊆ Ico hstep S := fun s hs=>⟨by linarith [hh.2,hs.1],hs.2⟩
  exact C21m hsubI hsubJ h0
 have hw_c21_6 : C21_1D (Ioo (6*δ) S) (Ico (6*δ) S) w := by
  have h0 : C21_1D (Ioo hstep S) (Ico hstep S) w := by simpa [zA] using C21d hh.1 h.hW
  have hsubI : Ioo (6*δ) S ⊆ Ioo hstep S := fun s hs=>⟨by linarith [hh.2,hs.1],hs.2⟩
  have hsubJ : Ico (6*δ) S ⊆ Ico hstep S := fun s hs=>⟨by linarith [hh.2,hs.1],hs.2⟩
  exact C21m hsubI hsubJ h0
 have ht6 : t ∈ Ioo (6*δ) S := ⟨by linarith [ht.1],ht.2⟩
 have ht0 : t ∈ Ioo 0 S := ⟨by linarith [ht.1],ht.2⟩
 have htsh : t - hstep ∈ Ioo 0 S := ⟨by linarith [hh.2,ht.1],by linarith [hh.1,ht.2]⟩
 have hut_all : ∀ x ∈ Q1,|deriv (u x) t| ≤ K_uinf2 := fun x hx =>
  adld hδ
   ((((hu_c21_6.2.2.2.2.1 x hx).contDiffAt (ioO.mem_nhds ht6)).differentiableAt (by norm_num)).hasDerivAt)
   (fun kstep hk=>hu2_inf kstep hk t ht x hx)
 have cU : CO (u · t) Q1 := (hu_c21_6.2.1 t ht6).continuousOn
 have cU1 : CO (d1 (u · t)) Q1 :=
  (slQ hu_c21_6.2.2.1 (ht6))
 have cW1 : CO (d1 (W · t)) Q1 :=
  (slQ h.hW.2.2.1 (ht0))
 have cUsh : CO (U · (t - hstep)) Q1 := (h.hU.2.1 (t - hstep) htsh).continuousOn
 have cw1 : CO (d1 (w · t)) Q1 :=
  (slQ hw_c21_6.2.2.1 (ht6))
 have cut : CO (fun x=>deriv (u x) t) Q1 :=
  (slQ hu_c21_6.2.2.2.2.2 (ht6))
 have hfl := fqAv (F := fun x=>d1 (u · t) x - u x t*d1 (W · t) x - U x (t - hstep)*d1 (w · t) x)
  (G := fun x=>deriv (u x) t) ((cU1.sub (cU.mul cW1)).sub (cUsh.mul cw1)) cut (fun x hx=>by
   have hd_u := hdQ ((hu_c21_6.2.1 t ht6).of_le (by norm_num)) hx
   have hd_u1 : HasDerivAt (d1 (u · t)) (d2 (u · t) x) x :=
    hdQ ((hu_c21_6.2.1 t ht6).derivWithin (udQ) (by norm_num)) hx
   have hd_W1 : HasDerivAt (d1 (W · t)) (d2 (W · t) x) x :=
    hdQ ((h.hW.2.1 t ht0).derivWithin (udQ) (by norm_num)) hx
   have hd_Ush := hdQ ((h.hU.2.1 (t - hstep) htsh).of_le (by norm_num)) hx
   have hd_w1 : HasDerivAt (d1 (w · t)) (d2 (w · t) x) x :=
    hdQ ((hw_c21_6.2.1 t ht6).derivWithin (udQ) (by norm_num)) hx
   have heq : (fun r=>4*r*(d1 (u · t) r - u r t*d1 (W · t) r - U r (t - hstep)*d1 (w · t) r)) =
     fun r=>4*r*d1 (u · t) r - 4*r*u r t*d1 (W · t) r - 4*r*U r (t - hstep)*d1 (w · t) r := by ext r;ring
   rw [heq]
   refine (((((hdI x).const_mul 4).mul hd_u1).sub
    ((((hdI x).const_mul 4).mul hd_u).mul hd_W1)).sub
    ((((hdI x).const_mul 4).mul hd_Ush).mul hd_w1)).congr_deriv ?_
   have hxQ : x ∈ Q1 := ⟨hx.1.le,hx.2.le⟩
   rw [dtd hh.1 h.hU.2.2.2.2.1 hxQ ⟨by linarith [hh.2,ht.1],ht.2⟩,
    (h.pde_Q1 ht0 x hxQ).1,(h.pde_Q1 htsh x hxQ).1]
   dsimp only [u,w]
   rw [d1d ((h.hU.2.1 t ht0).of_le (by norm_num)) ((h.hU.2.1 (t - hstep) htsh).of_le (by norm_num)) x hxQ,
    d2d (h.hU.2.1 t ht0) (h.hU.2.1 (t - hstep) htsh) x hxQ,
    d1d ((h.hW.2.1 t ht0).of_le (by norm_num)) ((h.hW.2.1 (t - hstep) htsh).of_le (by norm_num)) x hxQ,
    d2d (h.hW.2.1 t ht0) (h.hW.2.1 (t - hstep) htsh) x hxQ]
   dsimp only [dQ,L1];simp only [pMa,id_eq];ring) q hq
 have huq_eq : d1 (u · t) q=u q t*d1 (W · t) q+U q (t - hstep)*d1 (w · t) q +
   (1 / 4)*∫ θ in (0:ℝ)..1,deriv (u (θ*q)) t := by linarith
 rw [huq_eq]
 have hb1 : |u q t*d1 (W · t) q| ≤ K_uinf1*M_W1 := by
  rw [aM]
  exact mLm (hu_inf t ⟨by linarith [ht.1],ht.2⟩ q hq)
   (hW1_bd t ⟨by linarith [ht.1],ht.2⟩ q hq) (aNn _) hKu1
 have hb2 : |U q (t - hstep)*d1 (w · t) q| ≤ CU*M_wq1 := by
  rw [aM,aOn (h.hpos q hq (t - hstep) htsh).1.le]
  exact mLm (hU_bd (t - hstep) (iicS htsh) q hq)
   (hdwq_bd t ⟨by linarith [ht.1],ht.2⟩ q hq) (aNn _) hCU
 have hb3 : |(1 / 4)*∫ θ in (0:ℝ)..1,deriv (u (θ*q)) t| ≤ K_uinf2 / 4 := by
  rw [aM,aOp (by norm_num : (0:ℝ) < 1 / 4)]
  have hnorm := nIc (f := fun θ=>deriv (u (θ*q)) t)
   (a := (0:ℝ)) (b := 1) (C := K_uinf2) (fun θ hθ=>by
    have hθI : θ ∈ Ioc (0:ℝ) 1 := by simpa [uIoc_of_le z1] using hθ
    have hθq : θ*q ∈ Q1 := ⟨by nlinarith [hθI.1,hq.1],by nlinarith [hθI.1,hθI.2,hq.1,hq.2]⟩
    simpa [rNa] using hut_all (θ*q) hθq)
  rw [rNa] at hnorm;simp only [sZ,abs_one,mO] at hnorm;linarith
 have t1 := aAl (u q t*d1 (W · t) q+U q (t - hstep)*d1 (w · t) q) ((1 / 4)*∫ θ in (0:ℝ)..1,deriv (u (θ*q)) t)
 have t2 := aAl (u q t*d1 (W · t) q) (U q (t - hstep)*d1 (w · t) q)
 dsimp only [M_uq1];linarith
private theorem s4l2
  {S δ CU M_W1 M_U1 M_W2 M_uq1 : ℝ}
  {U₀ V₀ W₀ : ℝ → ℝ} {U V W : ℝ → ℝ → ℝ} (h : Sol1D S U₀ V₀ W₀ U V W)
  (hδ : 0 < δ) (hCU : 0 ≤ CU) (hMU1 : 0 ≤ M_U1) (_hMuq1_nn : 0 ≤ M_uq1)
  (hU_bd : ∀ t ∈ Ico 0 S,∀ q ∈ Q1,U q t ≤ CU)
  (hW1_bd : ∀ t ∈ Ico δ S,∀ q ∈ Q1,|d1 (W · t) q| ≤ M_W1)
  (hU1_bd : ∀ t ∈ Ico (7*δ) S,∀ q ∈ Q1,|d1 (U · t) q| ≤ M_U1)
  (hW2_bd : ∀ t ∈ Ico (9*δ) S,∀ q ∈ Q1,|d2 (W · t) q| ≤ M_W2)
  (hduq_bd : ∀ hstep ∈ Ioo 0 δ,∀ t ∈ Ico (13*δ) S,∀ q ∈ Q1,|d1 (dQ hstep U · t) q| ≤ M_uq1) :
  let M_U2 := M_U1*M_W1+CU*M_W2+M_uq1 / 8
  ∀ t ∈ Ico (13*δ) S,∀ q ∈ Q1,|d2 (U · t) q| ≤ M_U2 := by
 intro M_U2 t ht q hq
 have ht0 : t ∈ Ioo 0 S := ⟨by linarith [ht.1],ht.2⟩
 have hlip_Ut : ∀ q₁ ∈ Q1,∀ q₂ ∈ Q1,|deriv (U q₁) t - deriv (U q₂) t| ≤ M_uq1*|q₁ - q₂| := by
  intro q₁ hq1 q₂ hq2
  have hd1 : HasDerivAt (U q₁) (deriv (U q₁) t) t :=
   (((h.hU.2.2.2.2.1 q₁ hq1).contDiffAt (ioO.mem_nhds ht0)).differentiableAt (by norm_num)).hasDerivAt
  have hd2 : HasDerivAt (U q₂) (deriv (U q₂) t) t :=
   (((h.hU.2.2.2.2.1 q₂ hq2).contDiffAt (ioO.mem_nhds ht0)).differentiableAt (by norm_num)).hasDerivAt
  have hmk : ∀ x,HasDerivAt (U x) (deriv (U x) t) t →
    Tendsto (fun r=>dQ r U x t) (𝓝[>] 0) (𝓝 (deriv (U x) t)) := fun x hd=>by
   have hslope : Tendsto (fun s=>(s - t)⁻¹*(U x s - U x t)) (𝓝[≠] t) (𝓝 (deriv (U x) t)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).congr fun s=>by simp [slope_def_field,div_eq_inv_mul]
   have hsub : Tendsto (fun r : ℝ=>t - r) (𝓝[>] 0) (𝓝[≠] t) :=
    tNw _
     (by simpa using (tCn (x := t)).sub ((tendsto_id (x := 𝓝 (0:ℝ))).mono_left (nWl (s := Ioi (0:ℝ)))))
     (by filter_upwards [smN] with r hr;have hr0 : 0 < r := hr;simp;linarith)
   refine (hslope.comp hsub).congr' ?_
   filter_upwards [smN] with r hr
   have hr0 : 0 < r := hr;dsimp only [Function.comp_apply,dQ]
   have h1 : r ≠ 0 := hr0.ne';have h2 : t - r - t ≠ 0 := by linarith
   field_simp [h1,h2];ring
  have hlim := coAbs.continuousAt.tendsto.comp ((hmk q₁ hd1).sub (hmk q₂ hd2))
  refine lOt hlim ?_
  filter_upwards [iMn hδ] with r hr
  have hrsh : t - r ∈ Ioo 0 S := ⟨by linarith [hr.2,ht.1],by linarith [hr.1,ht.2]⟩
  have hu_cd1 : CD ℝ 1 (dQ r U · t) Q1 :=
   (((h.hU.2.1 t ht0).sub (h.hU.2.1 (t - r) hrsh)).div_const r).of_le (by norm_num)
  have hmvt := cMvt (f := (dQ r U · t))
   (f' := d1 (dQ r U · t)) (C := M_uq1)
   (fun x hx=>(hu_cd1.differentiableOn (by norm_num) x hx).hasDerivWithinAt)
   (fun x hx=>by simpa [rNa] using hduq_bd r hr t ht x hx)
   (cvI 0 1) hq2 hq1
  simpa [rNa] using hmvt
 have hUq_flux : ∀ x ∈ Q1,d1 (U · t) x=U x t*d1 (W · t) x+(1 / 4)*∫ θ in (0:ℝ)..1,deriv (U (θ*x)) t := by
  intro x hx
  have cU : CO (U · t) Q1 := (h.hU.2.1 t ht0).continuousOn
  have cU1 : CO (d1 (U · t)) Q1 :=
   (slQ h.hU.2.2.1 (ht0))
  have cW1 : CO (d1 (W · t)) Q1 :=
   (slQ h.hW.2.2.1 (ht0))
  have cUt : CO (fun r=>deriv (U r) t) Q1 :=
   (slQ h.hU.2.2.2.2.2 (ht0))
  have hfl := fqAv (F := fun r=>d1 (U · t) r - U r t*d1 (W · t) r)
   (G := fun r=>deriv (U r) t) (cU1.sub (cU.mul cW1)) cUt (fun r hr=>by
    have hdU := hdQ ((h.hU.2.1 t ht0).of_le (by norm_num)) hr
    have hdU1 : HasDerivAt (d1 (U · t)) (d2 (U · t) r) r :=
     hdQ ((h.hU.2.1 t ht0).derivWithin (udQ) (by norm_num)) hr
    have hdW1 : HasDerivAt (d1 (W · t)) (d2 (W · t) r) r :=
     hdQ ((h.hW.2.1 t ht0).derivWithin (udQ) (by norm_num)) hr
    have heq : (fun y=>4*y*(d1 (U · t) y - U y t*d1 (W · t) y)) =
      fun y=>4*y*d1 (U · t) y - 4*y*U y t*d1 (W · t) y := by ext y;ring
    rw [heq]
    refine ((((hdI r).const_mul 4).mul hdU1).sub
     ((((hdI r).const_mul 4).mul hdU).mul hdW1)).congr_deriv ?_
    rw [(h.pde_Q1 ht0 r ⟨hr.1.le,hr.2.le⟩).1]
    simp only [pMa,id_eq];ring) x hx
  linarith
 have hlip_Uq : ∀ q₁ ∈ Q1,∀ q₂ ∈ Q1,|d1 (U · t) q₁ - d1 (U · t) q₂| ≤ M_U2*|q₁ - q₂| := by
  intro q₁ hq1 q₂ hq2
  rw [hUq_flux q₁ hq1,hUq_flux q₂ hq2]
  have hlip_U : |U q₁ t - U q₂ t| ≤ M_U1*|q₁ - q₂| := by
   have hmvt := cMvt (f := (U · t)) (f' := d1 (U · t)) (C := M_U1)
    (fun x hx=>((h.hU.2.1 t ht0).differentiableOn (by norm_num) x hx).hasDerivWithinAt)
    (fun x hx=>by simpa [rNa] using hU1_bd t ⟨by linarith [ht.1],ht.2⟩ x hx)
    (cvI 0 1) hq2 hq1
   simpa [rNa] using hmvt
  have hlip_W1 : |d1 (W · t) q₁ - d1 (W · t) q₂| ≤ M_W2*|q₁ - q₂| := by
   have hW1cd : CD ℝ 1 (d1 (W · t)) Q1 :=
    (h.hW.2.1 t ht0).derivWithin (udQ) (by norm_num)
   have hmvt := cMvt (f := d1 (W · t)) (f' := d2 (W · t)) (C := M_W2)
    (fun x hx=>(hW1cd.differentiableOn (by norm_num) x hx).hasDerivWithinAt)
    (fun x hx=>by simpa [rNa] using hW2_bd t ⟨by linarith [ht.1],ht.2⟩ x hx)
    (cvI 0 1) hq2 hq1
   simpa [rNa] using hmvt
  have hprod_lip : |U q₁ t*d1 (W · t) q₁ - U q₂ t*d1 (W · t) q₂| ≤ (M_U1*M_W1+CU*M_W2)*|q₁ - q₂| := by
   have hsplit : U q₁ t*d1 (W · t) q₁ - U q₂ t*d1 (W · t) q₂ =
     (U q₁ t - U q₂ t)*d1 (W · t) q₁+U q₂ t*(d1 (W · t) q₁ - d1 (W · t) q₂) := by ring
   rw [hsplit]
   have b1 : |(U q₁ t - U q₂ t)*d1 (W · t) q₁| ≤ M_U1*M_W1*|q₁ - q₂| := by
    rw [aM]
    have h1 := mLm hlip_U (hW1_bd t ⟨by linarith [ht.1],ht.2⟩ q₁ hq1) (aNn _) (by positivity)
    linarith
   have b2 : |U q₂ t*(d1 (W · t) q₁ - d1 (W · t) q₂)| ≤ CU*M_W2*|q₁ - q₂| := by
    rw [aM,aOn (h.hpos q₂ hq2 t ht0).1.le]
    have h1 := mLm (hU_bd t (iicS ht0) q₂ hq2) hlip_W1 (aNn _) hCU
    linarith
   have htri := aAl ((U q₁ t - U q₂ t)*d1 (W · t) q₁) (U q₂ t*(d1 (W · t) q₁ - d1 (W · t) q₂))
   linarith
  have hint_lip : |(1 / 4)*(∫ θ in (0:ℝ)..1,deriv (U (θ*q₁)) t) -
    (1 / 4)*(∫ θ in (0:ℝ)..1,deriv (U (θ*q₂)) t)| ≤ (M_uq1 / 8)*|q₁ - q₂| := by
   have cUt : CO (fun r=>deriv (U r) t) Q1 :=
    (slQ h.hU.2.2.2.2.2 (ht0))
   have c1 : CO (fun θ=>deriv (U (θ*q₁)) t) Q1 :=
    cUt.comp (coI.mul coC) fun θ hθ=>⟨by nlinarith [hθ.1,hq1.1],by nlinarith [hθ.1,hθ.2,hq1.1,hq1.2]⟩
   have c2 : CO (fun θ=>deriv (U (θ*q₂)) t) Q1 :=
    cUt.comp (coI.mul coC) fun θ hθ=>⟨by nlinarith [hθ.1,hq2.1],by nlinarith [hθ.1,hθ.2,hq2.1,hq2.2]⟩
   rw [← mul_sub,← iSb (ii1 c1)
    (ii1 c2),aM,aOp (by norm_num : (0:ℝ) < 1 / 4)]
   have hi : |∫ θ in (0:ℝ)..1,(deriv (U (θ*q₁)) t - deriv (U (θ*q₂)) t)| ≤
     ∫ θ in (0:ℝ)..1,|deriv (U (θ*q₁)) t - deriv (U (θ*q₂)) t| := by
    simpa [rNa] using
     nIl
      (f := fun θ=>deriv (U (θ*q₁)) t - deriv (U (θ*q₂)) t) (μ := volume) (by norm_num)
   have cDiff : CO (fun θ=>deriv (U (θ*q₁)) t - deriv (U (θ*q₂)) t) Q1 := c1.sub c2
   have cRHS : CO (fun θ=>(M_uq1*|q₁ - q₂|)*θ) Q1 :=
    coC.mul coI
   have hm := iMo z1
    (ii1 cDiff.abs)
    (ii1 cRHS)
    (fun θ hθ=>by
     have h1' : θ*q₁ ∈ Q1 := ⟨by nlinarith [hθ.1,hq1.1],by nlinarith [hθ.1,hθ.2,hq1.1,hq1.2]⟩
     have h2' : θ*q₂ ∈ Q1 := ⟨by nlinarith [hθ.1,hq2.1],by nlinarith [hθ.1,hθ.2,hq2.1,hq2.2]⟩
     have hb := hlip_Ut (θ*q₁) h1' (θ*q₂) h2'
     have heq : |θ*q₁ - θ*q₂|=θ*|q₁ - q₂| := by rw [← mul_sub,aM,aOn hθ.1]
     rw [heq] at hb;linarith)
   have hval : (∫ θ in (0:ℝ)..1,(M_uq1*|q₁ - q₂|)*θ)=(M_uq1 / 2)*|q₁ - q₂| := by
    rw [iCm,integral_id];norm_num;ring
   linarith
  have hsplit : (U q₁ t*d1 (W · t) q₁+(1 / 4)*∫ θ in (0:ℝ)..1,deriv (U (θ*q₁)) t) -
    (U q₂ t*d1 (W · t) q₂+(1 / 4)*∫ θ in (0:ℝ)..1,deriv (U (θ*q₂)) t) =
    (U q₁ t*d1 (W · t) q₁ - U q₂ t*d1 (W · t) q₂) +
    ((1 / 4)*(∫ θ in (0:ℝ)..1,deriv (U (θ*q₁)) t) - (1 / 4)*(∫ θ in (0:ℝ)..1,deriv (U (θ*q₂)) t)) := by ring
  rw [hsplit]
  have htri := aAl (U q₁ t*d1 (W · t) q₁ - U q₂ t*d1 (W · t) q₂)
   ((1 / 4)*(∫ θ in (0:ℝ)..1,deriv (U (θ*q₁)) t) - (1 / 4)*(∫ θ in (0:ℝ)..1,deriv (U (θ*q₂)) t))
  dsimp only [M_U2];linarith
 exact ad2l (h.hU.2.1 t ht0) hlip_Uq q hq
theorem sB4b
  {S T δ CU MW M_W1 M_LapW C_D1 M_gv1 C_w_lap1 M_w1 K_Du1 K_ut2_1 K_uinf1 M_U1 M_wt2_1 M_wq1 M_W2 : ℝ}
  {U₀ V₀ W₀ : ℝ → ℝ} {U V W : ℝ → ℝ → ℝ} (h : Sol1D S U₀ V₀ W₀ U V W)
  (hδ : 0 < δ) (hST : S ≤ T) (h14δ : 14*δ < S)
  (hCU : 0 ≤ CU) (hMW : 0 ≤ MW) (hMW1 : 0 ≤ M_W1) (hMLapW : 0 ≤ M_LapW) (hCD1 : 0 ≤ C_D1)
  (hMgv1 : 0 ≤ M_gv1) (hCwl1 : 0 ≤ C_w_lap1) (hMw1 : 0 ≤ M_w1)
  (hKDu1 : 0 ≤ K_Du1) (hKut21 : 0 ≤ K_ut2_1) (hKu1 : 0 ≤ K_uinf1) (hMU1 : 0 ≤ M_U1)
  (hMwt21 : 0 ≤ M_wt2_1) (hMwq1 : 0 ≤ M_wq1) (_hMW2 : 0 ≤ M_W2)
  (hU_bd : ∀ t ∈ Ico 0 S,∀ q ∈ Q1,U q t ≤ CU)
  (hWq_bd : ∀ t ∈ Ioo 0 S,∀ q ∈ Q1,√q*|d1 (W · t) q| ≤ MW)
  (hW1_bd : ∀ t ∈ Ico δ S,∀ q ∈ Q1,|d1 (W · t) q| ≤ M_W1)
  (hWlap_pt : ∀ t ∈ Ico δ S,∀ q ∈ Q1,|L1 (W · t) q| ≤ M_LapW)
  (hDU_bd : ∀ s ∈ Ico (2*δ) S,(1 / 2)*∫ q in (0:ℝ)..1,4*q*d1 (U · s) q^2 ≤ C_D1)
  (hU1_bd : ∀ t ∈ Ico (7*δ) S,∀ q ∈ Q1,|d1 (U · t) q| ≤ M_U1)
  (hW2_bd : ∀ t ∈ Ico (9*δ) S,∀ q ∈ Q1,|d2 (W · t) q| ≤ M_W2)
  (hvq_L2 : ∀ hstep ∈ Ioo 0 δ,∀ s ∈ Ico (3*δ) S,
   √(∫ q in (0:ℝ)..1,4*q*d1 (dQ hstep V · s) q^2) ≤ M_gv1)
  (hw_lap : ∀ hstep ∈ Ioo 0 δ,∀ t ∈ Ico (4*δ) S,
   √(∫ q in (0:ℝ)..1,L1 (dQ hstep W · t) q^2) ≤ C_w_lap1 ∧
   ∀ q ∈ Q1,√q*|d1 (dQ hstep W · t) q| ≤ M_w1)
  (hu_Du : ∀ hstep ∈ Ioo 0 δ,∀ s ∈ Ico (6*δ) S,
   (1 / 2)*∫ q in (0:ℝ)..1,4*q*d1 (dQ hstep U · s) q^2 ≤ K_Du1)
  (hu_ut2 : ∀ hstep ∈ Ioo 0 δ,∀ b ∈ Ico (6*δ) S,
   (∫ s in (6*δ)..b,∫ q in (0:ℝ)..1,deriv (dQ hstep U q) s^2) ≤ K_ut2_1)
  (hu_inf : ∀ hstep ∈ Ioo 0 δ,∀ t ∈ Ico (7*δ) S,∀ q ∈ Q1,|dQ hstep U q t| ≤ K_uinf1)
  (hwt_L2 : ∀ hstep ∈ Ioo 0 δ,∀ τ ∈ Ioo (7*δ) S,
   √(∫ q in (0:ℝ)..1,deriv (dQ hstep W q) τ^2) ≤ M_wt2_1)
  (hdwq_bd : ∀ hstep ∈ Ioo 0 δ,∀ t ∈ Ico (9*δ) S,∀ q ∈ Q1,|d1 (dQ hstep W · t) q| ≤ M_wq1) :
  let M_gv2 := M_gv1+√(2*K_Du1)
  let C_w_lap2 := (1 / δ)*M_wt2_1+2*√T*M_gv2
  let M_w2 := C_w_lap2 / 4
  let M_F2 := 4*K_uinf1*M_w1+2*CU*M_w2
  let M_G2 := 2*(2*M_w1*√(2*K_Du1)+K_uinf1*C_w_lap1)+(2*M_w2*√(2*C_D1)+CU*C_w_lap2)
  let K_u0_2 := (K_ut2_1 / δ+2*M_F2^2*(T - 10*δ))*exp (8*MW^2*(T - 10*δ))
  let K_u1_2 := K_ut2_1 / δ+(8*MW^2*K_u0_2+2*M_F2^2)*(T - 10*δ)
  let K_R0_2 := (3 / 2)*(M_LapW^2*K_u0_2+M_G2^2)
  let K_Du2 := (K_u1_2 / (2*δ)+K_R0_2*(T - 10*δ))*exp (12*MW^2*(T - 10*δ))
  let M_R2 := √(24*MW^2*K_Du2+2*K_R0_2)
  let K_uinf2 := (2+3 / (2*√δ))*√K_u0_2+(2*(T - 10*δ)+3*√(T - 10*δ))*M_R2
  let M_uq1 := K_uinf1*M_W1+CU*M_wq1+K_uinf2 / 4
  let M_U2 := M_U1*M_W1+CU*M_W2+M_uq1 / 8
  ∀ t ∈ Ico (13*δ) S,∀ q ∈ Q1,|d2 (U · t) q| ≤ M_U2 := by
 intro M_gv2 C_w_lap2 M_w2 M_F2 M_G2 K_u0_2 K_u1_2 K_R0_2 K_Du2 M_R2 K_uinf2 M_uq1 M_U2
 have hT : 0 < T := by linarith only [hδ,hST,h14δ]
 have hT10 : 0 < T - 10*δ := by linarith only [hδ,hST,h14δ]
 have hMgv2_nn : 0 ≤ M_gv2 := by dsimp [M_gv2];positivity
 have hCwl2_nn : 0 ≤ C_w_lap2 := by dsimp [C_w_lap2];positivity
 have hMw2_nn : 0 ≤ M_w2 := by dsimp [M_w2];positivity
 have hMF2_nn : 0 ≤ M_F2 := by dsimp [M_F2];positivity
 have hMG2_nn : 0 ≤ M_G2 := by dsimp [M_G2];positivity
 have hKu02_nn : 0 ≤ K_u0_2 := by dsimp [K_u0_2];positivity
 have hKu12_nn : 0 ≤ K_u1_2 := by dsimp [K_u1_2];positivity
 have hKR02_nn : 0 ≤ K_R0_2 := by dsimp [K_R0_2];positivity
 have hKDu2_nn : 0 ≤ K_Du2 := by dsimp [K_Du2];positivity
 have hMR2_nn : 0 ≤ M_R2 := by dsimp [M_R2];positivity
 have hKu2_nn : 0 ≤ K_uinf2 := by dsimp [K_uinf2];positivity
 have hMuq1_nn : 0 ≤ M_uq1 := by dsimp [M_uq1];positivity
 have hduq_bd : ∀ hstep ∈ Ioo 0 δ,∀ t ∈ Ico (13*δ) S,∀ q ∈ Q1,|d1 (dQ hstep U · t) q| ≤ M_uq1 := by
  intro hstep hh
  exact s4dq h hδ hCU hKu1 hh hU_bd hW1_bd (hu_inf hstep hh) (hdwq_bd hstep hh) fun kstep hk =>
   s4u2 h hδ hST h14δ hCU hMW hMLapW hCD1 hCwl1 hMw1 hKDu1 hKut21 hKu1 hCwl2_nn hMw2_nn hh hk
    hU_bd hWq_bd hWlap_pt hDU_bd hw_lap hu_Du (hu_ut2 hstep hh) hu_inf
    (s4w2 h hδ hST h14δ hMgv1 hKDu1 hMwt21 hh hk (hvq_L2 hstep hh) (hu_Du hstep hh) (hwt_L2 hstep hh))
 exact s4l2 h hδ hCU hMU1 hMuq1_nn hU_bd hW1_bd hU1_bd hW2_bd hduq_bd
private theorem prove_H2_U0W0 :
  let d : ℝ := 1 / 1000000000000
  let k : ℝ := 20*d / (1+d)^2
  let U₀ : ℝ → ℝ := fun q=>20*(1+d)*d / (q+d)^2+k*(1 - 4*q+3*q^2)
  let W₀ : ℝ → ℝ := fun q=>11+5*(q - (1+d)*Real.log (q+d))+k*(1 - q)^3 / 12
  CD ℝ 2 U₀ Q1 ∧ CD ℝ 2 W₀ Q1 ∧
  (∀ q ∈ Q1,0 < U₀ q) ∧ (∀ q ∈ Q1,0 < W₀ q) ∧
  d1 U₀ 1=0 ∧ d1 W₀ 1=0 := by
 intro d k U₀ W₀
 have hd : 0 < d := by dsimp only [d];norm_num
 have hk : 0 < k := by dsimp only [k,d];norm_num
 have hden : ∀ q ∈ Q1,q+d ≠ 0 := fun q hq=>(add_pos_of_nonneg_of_pos hq.1 hd).ne'
 have hU₀_cd : CD ℝ 2 U₀ Q1 := by
  have h1' : CD ℝ 2 (fun q : ℝ=>20*(1+d)*d / (q+d)^2) Q1 :=
   cdC.div ((cdI.add cdC).pow 2)
    (fun q hq=>pow_ne_zero 2 (hden q hq))
  have h2' : CD ℝ 2 (fun q : ℝ=>k*(1 - 4*q+3*q^2)) Q1 :=
   cdC.mul ((cdC.sub (cdC.mul cdI)).add
    (cdC.mul (cdI.pow 2)))
  exact h1'.add h2'
 have hW₀_cd : CD ℝ 2 W₀ Q1 := by
  have hlog : CD ℝ 2 (fun q : ℝ=>Real.log (q+d)) Q1 :=
   (cdI.add cdC).log hden
  have h1' : CD ℝ 2 (fun q : ℝ=>11+5*(q - (1+d)*Real.log (q+d))) Q1 :=
   cdC.add (cdC.mul (cdI.sub (cdC.mul hlog)))
  have h2' : CD ℝ 2 (fun q : ℝ=>k*(1 - q)^3 / 12) Q1 :=
   (cdC.mul ((cdC.sub cdI).pow 3)).div_const 12
  exact h1'.add h2'
 have hU₀_pos : ∀ q ∈ Q1,0 < U₀ q := by
  intro q hq
  have hp : 0 < q+d := add_pos_of_nonneg_of_pos hq.1 hd
  have hsq : (q+d)^2 ≤ (1+d)^2 := by
   nlinarith [sq_le_sq' (by linarith [hq.1] : -(1+d) ≤ q+d) (show q+d ≤ 1+d by linarith [hq.2])]
  have hbase : k ≤ 20*(1+d)*d / (q+d)^2 := by
   dsimp only [k]
   calc 20*d / (1+d)^2
         ≤ 20*d / (q+d)^2 := dNl (by positivity) (sqP hp) hsq
        _ ≤ 20*(1+d)*d / (q+d)^2 :=
          (div_le_div_iff_of_pos_right (sqP hp)).mpr (by nlinarith [sqN d])
  dsimp only [U₀];nlinarith only [hbase,hk,mL0 hk.le (sqN (3*q - 2))]
 have hW₀_pos : ∀ q ∈ Q1,0 < W₀ q := by
  intro q hq
  have hp : 0 < q+d := add_pos_of_nonneg_of_pos hq.1 hd
  have hl := Real.log_le_sub_one_of_pos hp
  have hlog_le : Real.log (q+d) ≤ 1 := by dsimp only [d] at hl ⊢;linarith [hq.2]
  have hmain : 0 < 11+5*(q - (1+d)*Real.log (q+d)) := by
   have hb := mNl hlog_le (show 0 ≤ 1+d by linarith)
   dsimp only [d] at hb ⊢;nlinarith [hq.1]
  have hpert : 0 ≤ k*(1 - q)^3 / 12 := by
   have h1q : 0 ≤ 1 - q := by linarith [hq.2]
   positivity
  dsimp only [W₀];exact add_pos_of_pos_of_nonneg hmain hpert
 have hU₀_bc : d1 U₀ 1=0 := by
  have h1Q : (1:ℝ) ∈ Q1 := ⟨by norm_num,le_rfl⟩
  have hi := hdI (1:ℝ)
  have hp : (1+d)^2 ≠ 0 := by positivity
  have hA := (hdC (1:ℝ) (20*(1+d)*d)).div ((hi.add_const d).pow 2) hp
  have hB := (((hdC (1:ℝ) (1:ℝ)).sub (hi.const_mul 4)).add
   ((hi.pow 2).const_mul 3)).const_mul k
  have hd1 : HasDerivAt U₀ 0 1 := by refine (hA.add hB).congr_deriv ?_;dsimp only [k,d];norm_num
  exact hd1.hasDerivWithinAt.derivWithin (udQ 1 h1Q)
 have hW₀_bc : d1 W₀ 1=0 := by
  have h1Q : (1:ℝ) ∈ Q1 := ⟨by norm_num,le_rfl⟩
  have hi := hdI (1:ℝ)
  have hp : 1+d ≠ 0 := by positivity
  have hA := (hdC (1:ℝ) (11 : ℝ)).add
   ((hi.sub (((hi.add_const d).log hp).const_mul (1+d))).const_mul 5)
  have hB := ((((hdC (1:ℝ) (1:ℝ)).sub hi).pow 3).const_mul k).div_const 12
  have hd1 : HasDerivAt W₀ 0 1 := by refine (hA.add hB).congr_deriv ?_;dsimp only [k,d];norm_num
  exact hd1.hasDerivWithinAt.derivWithin (udQ 1 h1Q)
 exact ⟨hU₀_cd,hW₀_cd,hU₀_pos,hW₀_pos,hU₀_bc,hW₀_bc⟩
private theorem prove_H2_vq_L2 {S δ M_V1 C_D1 : ℝ} {U₀ V₀ W₀ : ℝ → ℝ} {U V W : ℝ → ℝ → ℝ}
  (hSol : Sol1D S U₀ V₀ W₀ U V W) (hδ : 0 < δ) (hMV1_nn : 0 ≤ M_V1)
  (hVq_bd : ∀ t ∈ Ioo 0 S,∀ q ∈ Q1,|d1 (V · t) q| ≤ M_V1)
  (hDU_bd : ∀ s ∈ Ico (2*δ) S,(1 / 2)*∫ q in (0:ℝ)..1,4*q*d1 (U · s) q^2 ≤ C_D1) :
  ∀ hstep ∈ Ioo 0 δ,∀ s ∈ Ico (3*δ) S,
   √(∫ q in (0:ℝ)..1,4*q*d1 (dQ hstep V · s) q^2) ≤ 2*M_V1+√(2*C_D1) := by
 intro hstep hh s hs
 have hsub2 : Ioo (2*δ) S ⊆ Ioo 0 S := fun τ hτ=>⟨by linarith only [hδ,hτ.1],hτ.2⟩
 exact dQVq hh.1 (by linarith only [hs.1,hh.2]) hs.2 (mL0 zero_le_two hMV1_nn) (sNn _)
  (hSol.hV_cont.mono (pmR (hsub2.trans iicS)))
  (hSol.hU.1.mono (pmR (hsub2.trans iicS)))
  (fun τ hτ=>hSol.hV_sp τ (hsub2 hτ))
  (fun τ hτ=>(hSol.hU.2.1 τ (hsub2 hτ)).of_le (by norm_num))
  (hSol.hV_d1c.mono (pmR hsub2))
  (hSol.hU.2.2.1.mono (pmR hsub2))
  (fun q hq=>(hSol.hV_tm q hq).mono (hsub2.trans iicS))
  (fun q hq τ hτ=>(hSol.pde_Q1 (hsub2 hτ) q hq).2.1)
  (fun τ hτ=>by
   have hτ0 := hsub2 hτ
   have cV1 : CO (d1 (V · τ)) Q1 := slQ hSol.hV_d1c hτ0
   have c4V1 : CO (fun q=>4*q*d1 (V · τ) q^2) Q1 :=
    (coC.mul coI).mul (cV1.pow 2)
   have hm := iMo z1
    (ii1 c4V1)
    (iiC (c := 4*M_V1^2)) (fun q hq=>by
     have hsq : d1 (V · τ) q^2 ≤ M_V1^2 := by
      have := pL0 (aNn _) (hVq_bd τ hτ0 q hq) 2;rwa [sqA] at this
     nlinarith [hq.1,hq.2,sqN M_V1])
   simp only [iCt,sEm,sZ,oM] at hm
   have h4 : (2*M_V1)^2=4*M_V1^2 := by ring
   have hle : (∫ q in (0:ℝ)..1,4*q*d1 (V · τ) q^2) ≤ (2*M_V1)^2 := by linarith only [hm,h4]
   exact (sLs hle).trans (by rw [sSq (by positivity)]))
  (fun τ hτ=>sLs (by linarith only [hDU_bd τ (iicS hτ)]))
private theorem prove_H2_wt_L2 {S δ CU CV M_Wt2 C_w_lap1 : ℝ} {U₀ V₀ W₀ : ℝ → ℝ} {U V W : ℝ → ℝ → ℝ}
  (hSol : Sol1D S U₀ V₀ W₀ U V W) (hδ : 0 < δ) (hCU : 0 ≤ CU) (hCV : 0 ≤ CV) (hMWt2_nn : 0 ≤ M_Wt2)
  (hUV_bd : ∀ t ∈ Ico 0 S,∀ q ∈ Q1,U q t ≤ CU ∧ V q t ≤ CV)
  (hWt_L2 : ∀ τ ∈ Ioo 0 S,√(∫ q in (0:ℝ)..1,deriv (W q) τ^2) ≤ M_Wt2)
  (hw_lap : ∀ hstep ∈ Ioo 0 δ,∀ t ∈ Ico (4*δ) S,√(∫ q in (0:ℝ)..1,L1 (dQ hstep W · t) q^2) ≤ C_w_lap1) :
  ∀ hstep ∈ Ioo 0 δ,∀ τ ∈ Ioo (7*δ) S,
   √(∫ q in (0:ℝ)..1,deriv (dQ hstep W q) τ^2) ≤ C_w_lap1+M_Wt2+CV+CU := by
 intro hstep hh τ hτ
 let w := dQ hstep W
 let v := dQ hstep V
 have hτ0 : τ ∈ Ioo 0 S := ⟨by linarith only [hδ,hτ.1],hτ.2⟩
 have hτsh : τ - hstep ∈ Ioo 0 S := ⟨by linarith only [hδ,hh.2,hτ.1],by linarith only [hh.1,hτ.2]⟩
 have hw_c21 : C21_1D (Ioo hstep S) (Ico hstep S) w := by simpa [zA] using C21d hh.1 hSol.hW
 have hτI : τ ∈ Ioo hstep S := ⟨by linarith only [hδ,hh.2,hτ.1],hτ.2⟩
 have cL : CO (L1 (w · τ)) Q1 :=
  coC.mul ((coI.mul (slQ hw_c21.2.2.2.1 hτI)).add (slQ hw_c21.2.2.1 hτI))
 have cW : CO (w · τ) Q1 := (hw_c21.2.1 τ hτI).continuousOn
 have cV : CO (v · τ) Q1 :=
  (((hSol.hV_sp τ hτ0).continuousOn).sub ((hSol.hV_sp (τ - hstep) hτsh).continuousOn)).div_const hstep
 have cWt : CO (fun q=>deriv (w q) τ) Q1 := slQ hw_c21.2.2.2.2.2 hτI
 have hvec : oR (fun q=>deriv (w q) τ) cWt=oR (L1 (w · τ)) cL - oR (w · τ) cW+oR (v · τ) cV := by
  have cNegW : CO (fun q=>-w q τ) Q1 := cW.neg
  have hnegW : -(oR (w · τ) cW)=oR (fun q=>-w q τ) cNegW := by
   have h1 := oRm (-1 : ℝ) cW
   have h2 : oR (fun q=>(-1 : ℝ)*w q τ) (coC.mul cW) =
     oR (fun q=>-w q τ) cNegW := oRc _ _ (fun _ _=>by ring)
   rw [← h2,h1];simp
  have cLW : CO (fun q=>L1 (w · τ) q+(-w q τ)) Q1 := cL.add cNegW
  have cLWV : CO (fun q=>(L1 (w · τ) q+(-w q τ))+v q τ) Q1 := cLW.add cV
  calc oR (fun q=>deriv (w q) τ) cWt
       =oR _ cLWV := oRc _ _ fun q hq=>by
          have hqQ : q ∈ Q1 := ⟨hq.1.le,hq.2⟩
          rw [dtd hh.1 hSol.hW.2.2.2.2.1 hqQ (by simpa [zA] using hτI),
           L1d (hSol.hW.2.1 τ hτ0) (hSol.hW.2.1 (τ - hstep) hτsh) q hqQ,
           (hSol.pde_Q1 hτ0 q hqQ).2.2,(hSol.pde_Q1 hτsh q hqQ).2.2]
          dsimp only [w,v,dQ];ring
       _ = oR _ cLW+oR (v · τ) cV := oRa cLW cV
       _ = oR (L1 (w · τ)) cL+oR (fun q=>-w q τ) cNegW+oR (v · τ) cV := by rw [oRa cL cNegW]
       _ = oR (L1 (w · τ)) cL - oR (w · τ) cW+oR (v · τ) cV := by rw [← hnegW,← sub_eq_add_neg]
 have hnL : ‖oR (L1 (w · τ)) cL‖ ≤ C_w_lap1 := by
  rw [← sSq (nNn _),noR];exact hw_lap hstep hh τ ⟨by linarith only [hδ,hτ.1],hτ.2⟩
 have hnW : ‖oR (w · τ) cW‖ ≤ M_Wt2 := by
  rw [← sSq (nNn _),noR]
  exact L2d hh.1 hMWt2_nn hSol.hW.1 hSol.hW.2.2.2.2.1 hSol.hW.2.2.2.2.2 hWt_L2 τ ⟨by linarith only [hδ,hh.2,hτ.1],hτ.2⟩
 have hnV : ‖oR (v · τ) cV‖ ≤ CV+CU := by
  rw [← sSq (nNn _),noR]
  have hVt_L2 : ∀ r ∈ Ioo 0 S,√(∫ q in (0:ℝ)..1,deriv (V q) r^2) ≤ CV+CU := by
   intro r hr
   have cVt : CO (fun q=>deriv (V q) r) Q1 := slQ hSol.V_deriv_Ioo hr
   have hm := iMo z1
    ((cVt.pow 2).intervalIntegrable_of_Icc z1) iiC
    (fun q hq=>by
     have habs : |deriv (V q) r| ≤ CV+CU := by
      rw [(hSol.pde_Q1 hr q hq).2.1,abs_le]
      have h1 := hSol.hpos q hq r hr;have h2 := hUV_bd r (iicS hr) q hq
      constructor <;> linarith only [h1.1,h1.2.1,h2.1,h2.2]
     have := pL0 (aNn _) habs 2;rwa [sqA] at this)
   simp only [iCt,sEm,sZ,oM] at hm
   exact (sLs hm).trans (by rw [sSq (by positivity)])
  exact L2d hh.1 (by positivity) hSol.hV_cont
   (fun x hx=>(hSol.hV_tm x hx).mono iicS) hSol.V_deriv_Ioo hVt_L2 τ ⟨by linarith only [hδ,hh.2,hτ.1],hτ.2⟩
 rw [← noR cWt,sSq (nNn _),hvec]
 calc ‖oR (L1 (w · τ)) cL - oR (w · τ) cW+oR (v · τ) cV‖
       ≤ ‖oR (L1 (w · τ)) cL - oR (w · τ) cW‖+‖oR (v · τ) cV‖ := nAl _ _
      _ ≤ ‖oR (L1 (w · τ)) cL‖+‖oR (w · τ) cW‖+‖oR (v · τ) cV‖ := by
        linarith only [nSl (oR (L1 (w · τ)) cL) (oR (w · τ) cW)]
      _ ≤ C_w_lap1+M_Wt2+CV+CU := by linarith only [hnL,hnW,hnV]
private theorem wrap_B3
  {S T δ CU MW M_LapW M_V1 C_D1 C_Ut2 M_Wt2
   M_gv1 C_w_lap1 M_w1 M_F1 M_G1 K_u0_1 K_u1_1 K_R0_1 K_Du1 K_ut2_1 M_R1 K_uinf1 : ℝ}
  {U₀ V₀ W₀ : ℝ → ℝ} {U V W : ℝ → ℝ → ℝ} (h : Sol1D S U₀ V₀ W₀ U V W)
  (hδ : 0 < δ) (hST : S ≤ T) (h8δ : 8*δ < S)
  (hCU : 0 ≤ CU) (hMW : 0 ≤ MW) (hMLapW : 0 ≤ M_LapW) (hMV1 : 0 ≤ M_V1)
  (hCD1 : 0 ≤ C_D1) (hCUt2 : 0 ≤ C_Ut2) (hMWt2 : 0 ≤ M_Wt2)
  (hU_bd : ∀ t ∈ Ico 0 S,∀ q ∈ Q1,U q t ≤ CU)
  (hWq_bd : ∀ t ∈ Ioo 0 S,∀ q ∈ Q1,√q*|d1 (W · t) q| ≤ MW)
  (hWlap_pt : ∀ t ∈ Ico δ S,∀ q ∈ Q1,|L1 (W · t) q| ≤ M_LapW)
  (hVq_bd : ∀ t ∈ Ioo 0 S,∀ q ∈ Q1,|d1 (V · t) q| ≤ M_V1)
  (hDU_bd : ∀ s ∈ Ico (2*δ) S,(1 / 2)*∫ q in (0:ℝ)..1,4*q*d1 (U · s) q^2 ≤ C_D1)
  (hUt2_bd : ∀ b ∈ Ico (2*δ) S,(∫ s in (2*δ)..b,∫ q in (0:ℝ)..1,deriv (U q) s^2) ≤ C_Ut2)
  (hWt_L2 : ∀ τ ∈ Ioo 0 S,√(∫ q in (0:ℝ)..1,deriv (W q) τ^2) ≤ M_Wt2)
  (e1 : M_gv1=2*M_V1+√(2*C_D1))
  (e2 : C_w_lap1=(1 / δ)*M_Wt2+2*√T*M_gv1)
  (e3 : M_w1=C_w_lap1 / 4)
  (e4 : M_F1=2*CU*M_w1)
  (e5 : M_G1=2*M_w1*√(2*C_D1)+CU*C_w_lap1)
  (e6 : K_u0_1=(C_Ut2 / δ+2*M_F1^2*(T - 4*δ))*exp (8*MW^2*(T - 4*δ)))
  (e7 : K_u1_1=C_Ut2 / δ+(8*MW^2*K_u0_1+2*M_F1^2)*(T - 4*δ))
  (e8 : K_R0_1=(3 / 2)*(M_LapW^2*K_u0_1+M_G1^2))
  (e9 : K_Du1=(K_u1_1 / (2*δ)+K_R0_1*(T - 4*δ))*exp (12*MW^2*(T - 4*δ)))
  (e10 : K_ut2_1=2*(K_u1_1 / (2*δ)+(12*MW^2*K_Du1+K_R0_1)*(T - 4*δ)))
  (e11 : M_R1=√(24*MW^2*K_Du1+2*K_R0_1))
  (e12 : K_uinf1=(2+3 / (2*√δ))*√K_u0_1+(2*(T - 4*δ)+3*√(T - 4*δ))*M_R1) :
  ∀ hstep ∈ Ioo 0 δ,
   (∀ t ∈ Ico (4*δ) S,√(∫ q in (0:ℝ)..1,L1 (dQ hstep W · t) q^2) ≤ C_w_lap1 ∧
    ∀ q ∈ Q1,√q*|d1 (dQ hstep W · t) q| ≤ M_w1) ∧
   (∀ s ∈ Ico (5*δ) S,(∫ q in (0:ℝ)..1,dQ hstep U q s^2) ≤ K_u0_1) ∧
   (∀ s ∈ Ico (6*δ) S,(1 / 2)*∫ q in (0:ℝ)..1,4*q*d1 (dQ hstep U · s) q^2 ≤ K_Du1) ∧
   (∀ b ∈ Ico (6*δ) S,(∫ s in (6*δ)..b,∫ q in (0:ℝ)..1,deriv (dQ hstep U q) s^2) ≤ K_ut2_1) ∧
   (∀ t ∈ Ico (7*δ) S,∀ q ∈ Q1,|dQ hstep U q t| ≤ K_uinf1) := by
 subst e12 e11 e10 e9 e8 e7 e6 e5 e4 e3 e2 e1
 exact sB3d h hδ hST h8δ hCU hMW hMLapW hMV1 hCD1 hCUt2 hMWt2
  hU_bd hWq_bd hWlap_pt hVq_bd hDU_bd hUt2_bd hWt_L2
private theorem wrap_B4a
  {S T δ CU CV C_Wa C_Wb M_W1 M_V1 M_Wt2 C_w_lap1 K_uinf1 M_wt2_1 M_vt2_1 M_wtt M_wq1 M_W2 : ℝ}
  {U₀ V₀ W₀ : ℝ → ℝ} {U V W : ℝ → ℝ → ℝ} (h : Sol1D S U₀ V₀ W₀ U V W)
  (hδ : 0 < δ) (hST : S ≤ T) (h10δ : 10*δ < S)
  (hCU : 0 ≤ CU) (hCV : 0 ≤ CV) (hCWa : 0 ≤ C_Wa) (hCWb : 0 ≤ C_Wb)
  (hMW1 : 0 ≤ M_W1) (hMV1 : 0 ≤ M_V1) (hMWt2 : 0 ≤ M_Wt2) (hCwl1 : 0 ≤ C_w_lap1) (hKu1 : 0 ≤ K_uinf1)
  (hUV_bd : ∀ t ∈ Ico 0 S,∀ q ∈ Q1,U q t ≤ CU ∧ V q t ≤ CV)
  (hWt_pt : ∀ t ∈ Ioo 0 S,∀ q ∈ Q1,|deriv (W q) t| ≤ C_Wa / √t+C_Wb)
  (hW1_bd : ∀ t ∈ Ico δ S,∀ q ∈ Q1,|d1 (W · t) q| ≤ M_W1)
  (hVq_bd : ∀ t ∈ Ioo 0 S,∀ q ∈ Q1,|d1 (V · t) q| ≤ M_V1)
  (hWt_L2 : ∀ τ ∈ Ioo 0 S,√(∫ q in (0:ℝ)..1,deriv (W q) τ^2) ≤ M_Wt2)
  (hw_lap : ∀ hstep ∈ Ioo 0 δ,∀ t ∈ Ico (4*δ) S,√(∫ q in (0:ℝ)..1,L1 (dQ hstep W · t) q^2) ≤ C_w_lap1)
  (hu_inf : ∀ hstep ∈ Ioo 0 δ,∀ t ∈ Ico (7*δ) S,∀ q ∈ Q1,|dQ hstep U q t| ≤ K_uinf1)
  (e1 : M_wt2_1=C_w_lap1+M_Wt2+CV+CU)
  (e2 : M_vt2_1=CV+CU+K_uinf1)
  (e3 : M_wtt=(2+3 / (2*√δ))*M_wt2_1+(2*T+3*√T)*(M_wt2_1+M_vt2_1))
  (e4 : M_wq1=(M_wtt+(C_Wa / √(7*δ)+C_Wb)+(CV+CU)) / 4)
  (e5 : M_W2=(M_wq1+M_W1+M_V1) / 8) :
  (∀ hstep ∈ Ioo 0 δ,∀ t ∈ Ico (9*δ) S,∀ q ∈ Q1,|d1 (dQ hstep W · t) q| ≤ M_wq1) ∧
  (∀ t ∈ Ico (9*δ) S,∀ q ∈ Q1,|d2 (W · t) q| ≤ M_W2) := by
 subst e5 e4 e3 e2 e1
 exact sB4a h hδ hST h10δ hCU hCV hCWa hCWb hMW1 hMV1 hMWt2 hCwl1 hKu1
  hUV_bd hWt_pt hW1_bd hVq_bd hWt_L2 hw_lap hu_inf
private theorem wrap_B4b
  {S T δ CU MW M_W1 M_LapW C_D1 M_gv1 C_w_lap1 M_w1 K_Du1 K_ut2_1 K_uinf1 M_U1 M_wt2_1 M_wq1 M_W2
   M_gv2 C_w_lap2 M_w2 M_F2 M_G2 K_u0_2 K_u1_2 K_R0_2 K_Du2 M_R2 K_uinf2 M_uq1 M_U2 : ℝ}
  {U₀ V₀ W₀ : ℝ → ℝ} {U V W : ℝ → ℝ → ℝ} (h : Sol1D S U₀ V₀ W₀ U V W)
  (hδ : 0 < δ) (hST : S ≤ T) (h14δ : 14*δ < S)
  (hCU : 0 ≤ CU) (hMW : 0 ≤ MW) (hMW1 : 0 ≤ M_W1) (hMLapW : 0 ≤ M_LapW) (hCD1 : 0 ≤ C_D1)
  (hMgv1 : 0 ≤ M_gv1) (hCwl1 : 0 ≤ C_w_lap1) (hMw1 : 0 ≤ M_w1)
  (hKDu1 : 0 ≤ K_Du1) (hKut21 : 0 ≤ K_ut2_1) (hKu1 : 0 ≤ K_uinf1) (hMU1 : 0 ≤ M_U1)
  (hMwt21 : 0 ≤ M_wt2_1) (hMwq1 : 0 ≤ M_wq1) (hMW2 : 0 ≤ M_W2)
  (hU_bd : ∀ t ∈ Ico 0 S,∀ q ∈ Q1,U q t ≤ CU)
  (hWq_bd : ∀ t ∈ Ioo 0 S,∀ q ∈ Q1,√q*|d1 (W · t) q| ≤ MW)
  (hW1_bd : ∀ t ∈ Ico δ S,∀ q ∈ Q1,|d1 (W · t) q| ≤ M_W1)
  (hWlap_pt : ∀ t ∈ Ico δ S,∀ q ∈ Q1,|L1 (W · t) q| ≤ M_LapW)
  (hDU_bd : ∀ s ∈ Ico (2*δ) S,(1 / 2)*∫ q in (0:ℝ)..1,4*q*d1 (U · s) q^2 ≤ C_D1)
  (hU1_bd : ∀ t ∈ Ico (7*δ) S,∀ q ∈ Q1,|d1 (U · t) q| ≤ M_U1)
  (hW2_bd : ∀ t ∈ Ico (9*δ) S,∀ q ∈ Q1,|d2 (W · t) q| ≤ M_W2)
  (hvq_L2 : ∀ hstep ∈ Ioo 0 δ,∀ s ∈ Ico (3*δ) S,√(∫ q in (0:ℝ)..1,4*q*d1 (dQ hstep V · s) q^2) ≤ M_gv1)
  (hw_lap : ∀ hstep ∈ Ioo 0 δ,∀ t ∈ Ico (4*δ) S,√(∫ q in (0:ℝ)..1,L1 (dQ hstep W · t) q^2) ≤ C_w_lap1 ∧
   ∀ q ∈ Q1,√q*|d1 (dQ hstep W · t) q| ≤ M_w1)
  (hu_Du : ∀ hstep ∈ Ioo 0 δ,∀ s ∈ Ico (6*δ) S,(1 / 2)*∫ q in (0:ℝ)..1,4*q*d1 (dQ hstep U · s) q^2 ≤ K_Du1)
  (hu_ut2 : ∀ hstep ∈ Ioo 0 δ,∀ b ∈ Ico (6*δ) S,(∫ s in (6*δ)..b,∫ q in (0:ℝ)..1,deriv (dQ hstep U q) s^2) ≤ K_ut2_1)
  (hu_inf : ∀ hstep ∈ Ioo 0 δ,∀ t ∈ Ico (7*δ) S,∀ q ∈ Q1,|dQ hstep U q t| ≤ K_uinf1)
  (hwt_L2 : ∀ hstep ∈ Ioo 0 δ,∀ τ ∈ Ioo (7*δ) S,√(∫ q in (0:ℝ)..1,deriv (dQ hstep W q) τ^2) ≤ M_wt2_1)
  (hdwq_bd : ∀ hstep ∈ Ioo 0 δ,∀ t ∈ Ico (9*δ) S,∀ q ∈ Q1,|d1 (dQ hstep W · t) q| ≤ M_wq1)
  (e1 : M_gv2=M_gv1+√(2*K_Du1))
  (e2 : C_w_lap2=(1 / δ)*M_wt2_1+2*√T*M_gv2)
  (e3 : M_w2=C_w_lap2 / 4)
  (e4 : M_F2=4*K_uinf1*M_w1+2*CU*M_w2)
  (e5 : M_G2=2*(2*M_w1*√(2*K_Du1)+K_uinf1*C_w_lap1)+(2*M_w2*√(2*C_D1)+CU*C_w_lap2))
  (e6 : K_u0_2=(K_ut2_1 / δ+2*M_F2^2*(T - 10*δ))*exp (8*MW^2*(T - 10*δ)))
  (e7 : K_u1_2=K_ut2_1 / δ+(8*MW^2*K_u0_2+2*M_F2^2)*(T - 10*δ))
  (e8 : K_R0_2=(3 / 2)*(M_LapW^2*K_u0_2+M_G2^2))
  (e9 : K_Du2=(K_u1_2 / (2*δ)+K_R0_2*(T - 10*δ))*exp (12*MW^2*(T - 10*δ)))
  (e10 : M_R2=√(24*MW^2*K_Du2+2*K_R0_2))
  (e11 : K_uinf2=(2+3 / (2*√δ))*√K_u0_2+(2*(T - 10*δ)+3*√(T - 10*δ))*M_R2)
  (e12 : M_uq1=K_uinf1*M_W1+CU*M_wq1+K_uinf2 / 4)
  (e13 : M_U2=M_U1*M_W1+CU*M_W2+M_uq1 / 8) :
  ∀ t ∈ Ico (13*δ) S,∀ q ∈ Q1,|d2 (U · t) q| ≤ M_U2 := by
 subst e13 e12 e11 e10 e9 e8 e7 e6 e5 e4 e3 e2 e1
 exact sB4b h hδ hST h14δ hCU hMW hMW1 hMLapW hCD1 hMgv1 hCwl1 hMw1 hKDu1 hKut21 hKu1 hMU1 hMwt21 hMwq1 hMW2
  hU_bd hWq_bd hW1_bd hWlap_pt hDU_bd hU1_bd hW2_bd hvq_L2 hw_lap hu_Du hu_ut2 hu_inf hwt_L2 hdwq_bd
theorem prove_H2 : OMA.R_arxiv_2502_13411_R1_H1_R1.H2 := by
 dsimp only [OMA.R_arxiv_2502_13411_R1_H1_R1.H2]
 intro ε T hε hεT
 let d : ℝ := 1 / 1000000000000
 let k : ℝ := 20*d / (1+d)^2
 let U₀ : ℝ → ℝ := fun q=>20*(1+d)*d / (q+d)^2+k*(1 - 4*q+3*q^2)
 let W₀ : ℝ → ℝ := fun q=>11+5*(q - (1+d)*Real.log (q+d))+k*(1 - q)^3 / 12
 obtain ⟨hU₀_cd,hW₀_cd,hU₀_pos,hW₀_pos,hU₀_bc,hW₀_bc⟩ := prove_H2_U0W0
 have hT : 0 < T := hε.trans hεT
 let δ : ℝ := ε / 16
 have hδ : 0 < δ := by dsimp [δ];positivity
 have hU₀_d1c : CO (d1 U₀) Q1 :=
  (show CD ℝ 1 (d1 U₀) Q1 from
   hU₀_cd.derivWithin (udQ) (by norm_num)).continuousOn
 obtain ⟨cU0_raw,hcU0_raw⟩ := iCp.exists_bound_of_continuousOn hU₀_cd.continuousOn
 obtain ⟨cU0_d1_raw,hcU0_d1_raw⟩ := iCp.exists_bound_of_continuousOn hU₀_d1c
 let cU0 : ℝ := max cU0_raw 0
 let cU0_d1 : ℝ := max cU0_d1_raw 0
 have hcU0 : 0 ≤ cU0 := lMr _ _
 have hcU0_d1 : 0 ≤ cU0_d1 := lMr _ _
 have hU0_bd : ∀ q ∈ Q1,|U₀ q| ≤ cU0 := fun q hq =>
  (by simpa only [rNa] using hcU0_raw q hq : |U₀ q| ≤ cU0_raw).trans (lMl _ _)
 have hU0_d1_bd : ∀ q ∈ Q1,|d1 U₀ q| ≤ cU0_d1 := fun q hq =>
  (by simpa only [rNa] using hcU0_d1_raw q hq : |d1 U₀ q| ≤ cU0_d1_raw).trans (lMl _ _)
 obtain ⟨CU,CV,CW_inf,CW_lap,MW,CDU,hCU,hCV,hCW_inf,hCW_lap,hMW,hCDU,hAP⟩ :=
  Sol1D.apriori_Linf_bounds hT hU₀_cd (hU₀_cd.of_le (by norm_num)) hW₀_cd hU₀_pos hU₀_pos hW₀_pos hU₀_bc hW₀_bc
 obtain ⟨C_D1,hCD1_eq⟩ : ∃ x : ℝ,x=(CDU / (2*δ)+CU^2*CW_lap^2*T)*exp (8*MW^2*T) := ⟨_,rfl⟩
 obtain ⟨C_Ut2,hCUt2_eq⟩ : ∃ x : ℝ,x=2*(CDU / (2*δ)+(8*MW^2*C_D1+CU^2*CW_lap^2)*T) := ⟨_,rfl⟩
 obtain ⟨M_Wt2,hMWt2_eq⟩ : ∃ x : ℝ,x=CW_lap+CW_inf+CV := ⟨_,rfl⟩
 obtain ⟨M_RW,hMRW_eq⟩ : ∃ x : ℝ,x=M_Wt2+CV+CU := ⟨_,rfl⟩
 obtain ⟨C_Wa,hCWa_eq⟩ : ∃ x : ℝ,x=(3 / 2)*M_Wt2 := ⟨_,rfl⟩
 obtain ⟨C_Wb,hCWb_eq⟩ : ∃ x : ℝ,x=2*M_Wt2+(2*T+3*√T)*M_RW := ⟨_,rfl⟩
 obtain ⟨M_LapW,hMLapW_eq⟩ : ∃ x : ℝ,x=C_Wa / √δ+C_Wb+CW_inf+CV := ⟨_,rfl⟩
 obtain ⟨M_W1,hMW1_eq⟩ : ∃ x : ℝ,x=M_LapW / 4 := ⟨_,rfl⟩
 obtain ⟨M_V1,hMV1_eq⟩ : ∃ x : ℝ,x=cU0_d1+(CU / 4)*(2*C_Wa*√T+(C_Wb+CW_inf+CV)*T)+(1 / 4)*(CU+cU0+CV+cU0) := ⟨_,rfl⟩
 obtain ⟨M_gv1,hMgv1_eq⟩ : ∃ x : ℝ,x=2*M_V1+√(2*C_D1) := ⟨_,rfl⟩
 obtain ⟨C_w_lap1,hCwl1_eq⟩ : ∃ x : ℝ,x=(1 / δ)*M_Wt2+2*√T*M_gv1 := ⟨_,rfl⟩
 obtain ⟨M_w1,hMw1_eq⟩ : ∃ x : ℝ,x=C_w_lap1 / 4 := ⟨_,rfl⟩
 obtain ⟨M_F1,hMF1_eq⟩ : ∃ x : ℝ,x=2*CU*M_w1 := ⟨_,rfl⟩
 obtain ⟨M_G1,hMG1_eq⟩ : ∃ x : ℝ,x=2*M_w1*√(2*C_D1)+CU*C_w_lap1 := ⟨_,rfl⟩
 obtain ⟨K_u0_1,hKu01_eq⟩ : ∃ x : ℝ,x=(C_Ut2 / δ+2*M_F1^2*(T - 4*δ))*exp (8*MW^2*(T - 4*δ)) := ⟨_,rfl⟩
 obtain ⟨K_u1_1,hKu11_eq⟩ : ∃ x : ℝ,x=C_Ut2 / δ+(8*MW^2*K_u0_1+2*M_F1^2)*(T - 4*δ) := ⟨_,rfl⟩
 obtain ⟨K_R0_1,hKR01_eq⟩ : ∃ x : ℝ,x=(3 / 2)*(M_LapW^2*K_u0_1+M_G1^2) := ⟨_,rfl⟩
 obtain ⟨K_Du1,hKDu1_eq⟩ : ∃ x : ℝ,x=(K_u1_1 / (2*δ)+K_R0_1*(T - 4*δ))*exp (12*MW^2*(T - 4*δ)) := ⟨_,rfl⟩
 obtain ⟨K_ut2_1,hKut21_eq⟩ : ∃ x : ℝ,x=2*(K_u1_1 / (2*δ)+(12*MW^2*K_Du1+K_R0_1)*(T - 4*δ)) := ⟨_,rfl⟩
 obtain ⟨M_R1,hMR1_eq⟩ : ∃ x : ℝ,x=√(24*MW^2*K_Du1+2*K_R0_1) := ⟨_,rfl⟩
 obtain ⟨K_uinf1,hKu1_eq⟩ : ∃ x : ℝ,x=(2+3 / (2*√δ))*√K_u0_1+(2*(T - 4*δ)+3*√(T - 4*δ))*M_R1 := ⟨_,rfl⟩
 obtain ⟨M_U1,hMU1_eq⟩ : ∃ x : ℝ,x=CU*M_W1+K_uinf1 / 4 := ⟨_,rfl⟩
 obtain ⟨M_wt2_1,hMwt21_eq⟩ : ∃ x : ℝ,x=C_w_lap1+M_Wt2+CV+CU := ⟨_,rfl⟩
 obtain ⟨M_vt2_1,hMvt21_eq⟩ : ∃ x : ℝ,x=CV+CU+K_uinf1 := ⟨_,rfl⟩
 obtain ⟨M_wtt,hMwtt_eq⟩ : ∃ x : ℝ,x=(2+3 / (2*√δ))*M_wt2_1+(2*T+3*√T)*(M_wt2_1+M_vt2_1) := ⟨_,rfl⟩
 obtain ⟨M_wq1,hMwq1_eq⟩ : ∃ x : ℝ,x=(M_wtt+(C_Wa / √(7*δ)+C_Wb)+(CV+CU)) / 4 := ⟨_,rfl⟩
 obtain ⟨M_W2,hMW2_eq⟩ : ∃ x : ℝ,x=(M_wq1+M_W1+M_V1) / 8 := ⟨_,rfl⟩
 obtain ⟨M_gv2,hMgv2_eq⟩ : ∃ x : ℝ,x=M_gv1+√(2*K_Du1) := ⟨_,rfl⟩
 obtain ⟨C_w_lap2,hCwl2_eq⟩ : ∃ x : ℝ,x=(1 / δ)*M_wt2_1+2*√T*M_gv2 := ⟨_,rfl⟩
 obtain ⟨M_w2,hMw2_eq⟩ : ∃ x : ℝ,x=C_w_lap2 / 4 := ⟨_,rfl⟩
 obtain ⟨M_F2,hMF2_eq⟩ : ∃ x : ℝ,x=4*K_uinf1*M_w1+2*CU*M_w2 := ⟨_,rfl⟩
 obtain ⟨M_G2,hMG2_eq⟩ : ∃ x : ℝ,x=2*(2*M_w1*√(2*K_Du1)+K_uinf1*C_w_lap1)+(2*M_w2*√(2*C_D1)+CU*C_w_lap2) := ⟨_,rfl⟩
 obtain ⟨K_u0_2,hKu02_eq⟩ : ∃ x : ℝ,x=(K_ut2_1 / δ+2*M_F2^2*(T - 10*δ))*exp (8*MW^2*(T - 10*δ)) := ⟨_,rfl⟩
 obtain ⟨K_u1_2,hKu12_eq⟩ : ∃ x : ℝ,x=K_ut2_1 / δ+(8*MW^2*K_u0_2+2*M_F2^2)*(T - 10*δ) := ⟨_,rfl⟩
 obtain ⟨K_R0_2,hKR02_eq⟩ : ∃ x : ℝ,x=(3 / 2)*(M_LapW^2*K_u0_2+M_G2^2) := ⟨_,rfl⟩
 obtain ⟨K_Du2,hKDu2_eq⟩ : ∃ x : ℝ,x=(K_u1_2 / (2*δ)+K_R0_2*(T - 10*δ))*exp (12*MW^2*(T - 10*δ)) := ⟨_,rfl⟩
 obtain ⟨M_R2,hMR2_eq⟩ : ∃ x : ℝ,x=√(24*MW^2*K_Du2+2*K_R0_2) := ⟨_,rfl⟩
 obtain ⟨K_uinf2,hKu2_eq⟩ : ∃ x : ℝ,x=(2+3 / (2*√δ))*√K_u0_2+(2*(T - 10*δ)+3*√(T - 10*δ))*M_R2 := ⟨_,rfl⟩
 obtain ⟨M_uq1,hMuq1_eq⟩ : ∃ x : ℝ,x=K_uinf1*M_W1+CU*M_wq1+K_uinf2 / 4 := ⟨_,rfl⟩
 obtain ⟨M_U2,hMU2_eq⟩ : ∃ x : ℝ,x=M_U1*M_W1+CU*M_W2+M_uq1 / 8 := ⟨_,rfl⟩
 let M : ℝ := max (max (max CU M_U1) (max M_U2 CV)) (max (max M_V1 CW_inf) (max M_W1 M_W2))+1
 have hM_pos : 0 < M := by
  dsimp only [M]
  have hcu : CU ≤ max (max (max CU M_U1) (max M_U2 CV)) (max (max M_V1 CW_inf) (max M_W1 M_W2)) :=
   (lMl CU M_U1).trans ((lMl _ _).trans (lMl _ _))
  linarith only [hCU,hcu]
 refine ⟨M,hM_pos,fun S hεS hST U V W hU hW hV_c hV_sp hV_d1 hV_tm hV_dt hW_sp hW_d1 hpos hpde hbc hini=>?_⟩
 have hS : 0 < S := hε.trans hεS
 have hSol : Sol1D S U₀ U₀ W₀ U V W :=
  { hS := hS,hU₀ := hU₀_cd,hV₀ := hU₀_cd.of_le (by norm_num),hW₀ := hW₀_cd,
    hU₀_pos := hU₀_pos,hV₀_pos := hU₀_pos,hW₀_pos := hW₀_pos,hU₀_bc := hU₀_bc,hW₀_bc := hW₀_bc,
    hU := hU,hW := hW,hV_cont := hV_c,hV_sp := hV_sp,hV_d1c := hV_d1,hV_tm := hV_tm,hV_dtc := hV_dt,
    hW_spJ := hW_sp,hW_d1J := hW_d1,hpos := hpos,hpde := hpde,hbc := hbc,hini := hini }
 obtain ⟨hUV_bd,hWWq_bd,hWlap_bd,hDU_int⟩ := hAP S hST U V W hSol
 have hT4δ : 0 < T - 4*δ := by dsimp [δ];linarith only [hε,hεT]
 have hCD1_nn : 0 ≤ C_D1 := by rw [hCD1_eq];positivity
 have hCUt2_nn : 0 ≤ C_Ut2 := by rw [hCUt2_eq];positivity
 have hMWt2_nn : 0 ≤ M_Wt2 := by rw [hMWt2_eq];positivity
 have hMRW_nn : 0 ≤ M_RW := by rw [hMRW_eq];positivity
 have hCWa_nn : 0 ≤ C_Wa := by rw [hCWa_eq];positivity
 have hCWb_nn : 0 ≤ C_Wb := by rw [hCWb_eq];positivity
 have hMLapW_nn : 0 ≤ M_LapW := by rw [hMLapW_eq];positivity
 have hMW1_nn : 0 ≤ M_W1 := by rw [hMW1_eq];positivity
 have hMV1_nn : 0 ≤ M_V1 := by rw [hMV1_eq];positivity
 have hMgv1_nn : 0 ≤ M_gv1 := by rw [hMgv1_eq];positivity
 have hCwl1_nn : 0 ≤ C_w_lap1 := by rw [hCwl1_eq];positivity
 have hMw1_nn : 0 ≤ M_w1 := by rw [hMw1_eq];positivity
 have hMF1_nn : 0 ≤ M_F1 := by rw [hMF1_eq];positivity
 have hMG1_nn : 0 ≤ M_G1 := by rw [hMG1_eq];positivity
 have hKu01_nn : 0 ≤ K_u0_1 := by rw [hKu01_eq];positivity
 have hKu11_nn : 0 ≤ K_u1_1 := by rw [hKu11_eq];positivity
 have hKR01_nn : 0 ≤ K_R0_1 := by rw [hKR01_eq];positivity
 have hKDu1_nn : 0 ≤ K_Du1 := by rw [hKDu1_eq];positivity
 have hKut21_nn : 0 ≤ K_ut2_1 := by rw [hKut21_eq];positivity
 have hMR1_nn : 0 ≤ M_R1 := by rw [hMR1_eq];positivity
 have hKu1_nn : 0 ≤ K_uinf1 := by rw [hKu1_eq];positivity
 have hMU1_nn : 0 ≤ M_U1 := by rw [hMU1_eq];positivity
 have hMwt21_nn : 0 ≤ M_wt2_1 := by rw [hMwt21_eq];positivity
 have hMvt21_nn : 0 ≤ M_vt2_1 := by rw [hMvt21_eq];positivity
 have hMwtt_nn : 0 ≤ M_wtt := by rw [hMwtt_eq];positivity
 have hMwq1_nn : 0 ≤ M_wq1 := by rw [hMwq1_eq];positivity
 have hMW2_nn : 0 ≤ M_W2 := by rw [hMW2_eq];positivity
 obtain ⟨hDU_bd,hUt2_bd⟩ := sB1 hSol hδ hST (by dsimp [δ];linarith only [hε,hεS]) hCU.le hCW_lap.le hMW.le hCDU.le
  (fun t ht q hq=>(hUV_bd t ht q hq).1) (fun t ht q hq=>(hWWq_bd t ht q hq).2) hWlap_bd hDU_int
 rw [← hCD1_eq] at hDU_bd hUt2_bd;rw [← hCUt2_eq] at hUt2_bd
 obtain ⟨hWt_L2,hW_pt⟩ := sB2W hSol hST hCU.le hCV.le hCW_inf.le hCW_lap.le
  hUV_bd (fun t ht q hq=>(hWWq_bd t ht q hq).1) hWlap_bd
 rw [← hMWt2_eq] at hWt_L2 hW_pt;rw [← hMRW_eq,← hCWa_eq,← hCWb_eq] at hW_pt
 have hWlap_pt : ∀ t ∈ Ico δ S,∀ q ∈ Q1,|L1 (W · t) q| ≤ M_LapW := by
  intro t ht q hq
  have ht0 : t ∈ Ioo 0 S := ⟨lLl hδ ht.1,ht.2⟩
  have hdiv : C_Wa / √t ≤ C_Wa / √δ :=
   dNl hCWa_nn (by positivity) (sLs ht.1)
  rw [hMLapW_eq];linarith only [(hW_pt t ht0 q hq).2.1,hdiv]
 have hW1_bd : ∀ t ∈ Ico δ S,∀ q ∈ Q1,|d1 (W · t) q| ≤ M_W1 := by
  intro t ht q hq
  have ht0 : t ∈ Ioo 0 S := ⟨lLl hδ ht.1,ht.2⟩
  have hdiv : C_Wa / √t ≤ C_Wa / √δ :=
   dNl hCWa_nn (by positivity) (sLs ht.1)
  rw [hMW1_eq,hMLapW_eq];linarith only [(hW_pt t ht0 q hq).2.2,hdiv]
 have hVq_bd : ∀ t ∈ Ioo 0 S,∀ q ∈ Q1,|d1 (V · t) q| ≤ M_V1 := by
  rw [hMV1_eq]
  exact sB2V hSol hST hCU.le hCV.le hCW_inf.le hcU0 hcU0 hcU0_d1 hCWa_nn hCWb_nn
   hU0_bd hU0_bd hU0_d1_bd hUV_bd (fun t ht q hq=>(hW_pt t ht q hq).2.2)
 have hB3 := wrap_B3 hSol hδ hST (by dsimp [δ];linarith only [hε,hεS]) hCU.le hMW.le
  hMLapW_nn hMV1_nn hCD1_nn hCUt2_nn hMWt2_nn
  (fun t ht q hq=>(hUV_bd t ht q hq).1) (fun t ht q hq=>(hWWq_bd t ht q hq).2)
  hWlap_pt hVq_bd hDU_bd hUt2_bd hWt_L2
  hMgv1_eq hCwl1_eq hMw1_eq hMF1_eq hMG1_eq hKu01_eq hKu11_eq hKR01_eq hKDu1_eq hKut21_eq hMR1_eq hKu1_eq
 have hU1_bd : ∀ t ∈ Ico (7*δ) S,∀ q ∈ Q1,|deriv (U q) t| ≤ K_uinf1 ∧ |d1 (U · t) q| ≤ M_U1 := by
  rw [hMU1_eq]
  exact sB3U hSol hδ hCU.le hMW1_nn hKu1_nn
   (fun t ht q hq=>(hUV_bd t ht q hq).1) hW1_bd (fun hstep hh=>(hB3 hstep hh).2.2.2.2)
 have hB4a := wrap_B4a hSol hδ hST (by dsimp [δ];linarith only [hε,hεS]) hCU.le hCV.le
  hCWa_nn hCWb_nn hMW1_nn hMV1_nn hMWt2_nn hCwl1_nn hKu1_nn
  hUV_bd (fun t ht q hq=>(hW_pt t ht q hq).1) hW1_bd hVq_bd hWt_L2
  (fun hstep hh t ht=>((hB3 hstep hh).1 t ht).1) (fun hstep hh=>(hB3 hstep hh).2.2.2.2)
  hMwt21_eq hMvt21_eq hMwtt_eq hMwq1_eq hMW2_eq
 have hvq_L2 : ∀ hstep ∈ Ioo 0 δ,∀ s ∈ Ico (3*δ) S,
   √(∫ q in (0:ℝ)..1,4*q*d1 (dQ hstep V · s) q^2) ≤ M_gv1 := by
  rw [hMgv1_eq];exact prove_H2_vq_L2 hSol hδ hMV1_nn hVq_bd hDU_bd
 have hwt_L2 : ∀ hstep ∈ Ioo 0 δ,∀ τ ∈ Ioo (7*δ) S,
   √(∫ q in (0:ℝ)..1,deriv (dQ hstep W q) τ^2) ≤ M_wt2_1 := by
  rw [hMwt21_eq]
  exact prove_H2_wt_L2 hSol hδ hCU.le hCV.le hMWt2_nn hUV_bd hWt_L2
   (fun hstep hh t ht=>((hB3 hstep hh).1 t ht).1)
 have hU2_bd : ∀ t ∈ Ico (13*δ) S,∀ q ∈ Q1,|d2 (U · t) q| ≤ M_U2 :=
  wrap_B4b hSol hδ hST (by dsimp [δ];linarith only [hε,hεS]) hCU.le hMW.le
   hMW1_nn hMLapW_nn hCD1_nn hMgv1_nn hCwl1_nn hMw1_nn hKDu1_nn hKut21_nn
   hKu1_nn hMU1_nn hMwt21_nn hMwq1_nn hMW2_nn
   (fun t ht q hq=>(hUV_bd t ht q hq).1) (fun t ht q hq=>(hWWq_bd t ht q hq).2)
   hW1_bd hWlap_pt hDU_bd (fun t ht q hq=>(hU1_bd t ht q hq).2) hB4a.2
   hvq_L2 (fun hstep hh=>(hB3 hstep hh).1) (fun hstep hh=>(hB3 hstep hh).2.2.1)
   (fun hstep hh=>(hB3 hstep hh).2.2.2.1) (fun hstep hh=>(hB3 hstep hh).2.2.2.2)
   hwt_L2 hB4a.1
   hMgv2_eq hCwl2_eq hMw2_eq hMF2_eq hMG2_eq hKu02_eq hKu12_eq hKR02_eq hKDu2_eq hMR2_eq hKu2_eq hMuq1_eq hMU2_eq
 intro t ht q hq
 have ht0 : t ∈ Ioo 0 S := ⟨lLl hε ht.1,ht.2⟩
 have htδ : t ∈ Ico δ S := ⟨by dsimp [δ];linarith only [hε,ht.1],ht.2⟩
 have ht7 : t ∈ Ico (7*δ) S := ⟨by dsimp [δ];linarith only [hε,ht.1],ht.2⟩
 have ht9 : t ∈ Ico (9*δ) S := ⟨by dsimp [δ];linarith only [hε,ht.1],ht.2⟩
 have ht13 : t ∈ Ico (13*δ) S := ⟨by dsimp [δ];linarith only [hε,ht.1],ht.2⟩
 have hA1 : max CU M_U1 ≤ M - 1 := by
  dsimp only [M];linarith only [lMl (max CU M_U1) (max M_U2 CV),
   lMl (max (max CU M_U1) (max M_U2 CV)) (max (max M_V1 CW_inf) (max M_W1 M_W2))]
 have hA2 : max M_U2 CV ≤ M - 1 := by
  dsimp only [M];linarith only [lMr (max CU M_U1) (max M_U2 CV),
   lMl (max (max CU M_U1) (max M_U2 CV)) (max (max M_V1 CW_inf) (max M_W1 M_W2))]
 have hB1 : max M_V1 CW_inf ≤ M - 1 := by
  dsimp only [M];linarith only [lMl (max M_V1 CW_inf) (max M_W1 M_W2),
   lMr (max (max CU M_U1) (max M_U2 CV)) (max (max M_V1 CW_inf) (max M_W1 M_W2))]
 have hB2 : max M_W1 M_W2 ≤ M - 1 := by
  dsimp only [M];linarith only [lMr (max M_V1 CW_inf) (max M_W1 M_W2),
   lMr (max (max CU M_U1) (max M_U2 CV)) (max (max M_V1 CW_inf) (max M_W1 M_W2))]
 have m1 : CU ≤ M := by linarith only [lMl CU M_U1,hA1]
 have m2 : M_U1 ≤ M := by linarith only [lMr CU M_U1,hA1]
 have m3 : M_U2 ≤ M := by linarith only [lMl M_U2 CV,hA2]
 have m4 : CV ≤ M := by linarith only [lMr M_U2 CV,hA2]
 have m5 : M_V1 ≤ M := by linarith only [lMl M_V1 CW_inf,hB1]
 have m6 : CW_inf ≤ M := by linarith only [lMr M_V1 CW_inf,hB1]
 have m7 : M_W1 ≤ M := by linarith only [lMl M_W1 M_W2,hB2]
 have m8 : M_W2 ≤ M := by linarith only [lMr M_W1 M_W2,hB2]
 exact ⟨(hUV_bd t (iicS ht0) q hq).1.trans m1,
  (hU1_bd t ht7 q hq).2.trans m2,
  (hU2_bd t ht13 q hq).trans m3,
  (hUV_bd t (iicS ht0) q hq).2.trans m4,
  (hVq_bd t ht0 q hq).trans m5,
  (hWWq_bd t ht0 q hq).1.trans m6,
  (hW1_bd t htδ q hq).trans m7,
  (hB4a.2 t ht9 q hq).trans m8⟩
end
end SogaBootstrapC21
end SogaH2
theorem OMA.solution : OMA.R_arxiv_2502_13411_R1_H1_R1.H2 := SogaH2.SogaBootstrapC21.prove_H2
