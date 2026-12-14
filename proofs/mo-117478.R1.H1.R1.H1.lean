import OMAReductions.R_mo_117478_R1_H1_R1

/-!
# The whole-space constant and the sharp half-space bound

For MathOverflow 117478 and @RGerhardt-Pressmind's original reduction. The
homogeneous three-dimensional Sobolev inequality and Hölder's inequality
give a finite whole-space constant. Closedness gives a least one. Smooth
regularization of reflection across a coordinate plane gives the factor of
two for every compact ambient half-space test of differentiability order
at least one.
-/

open MeasureTheory OMA.S_mo_117478

namespace ExteriorOrder

/-- GN constants tested on compactly supported functions of the specified differentiability order. -/
def admissibleAt (q : WithTop ℕ∞) (s : Set Space) : Set ℝ := {C | 0 ≤ C ∧
  ∀ u : Space → ℝ, ContDiff ℝ q u → HasCompactSupport u →
    (∫ x in s, (u x)^4) ≤ C * den (∫ x in s, (u x)^2) (∫ x in s, ‖fderiv ℝ u x‖^2)}


private theorem pow_integrable (f : Space → ℝ) (cont : Continuous f) (cpt : HasCompactSupport f)
    (n : ℕ) (hn : n≠0) : Integrable (fun x => (f x)^n) := by
  have support : HasCompactSupport ((fun z : ℝ => z^n) ∘ f) :=
    cpt.comp_left (g:=fun z : ℝ => z^n) (zero_pow hn)
  exact (cont.pow n).integrable_of_hasCompactSupport support

/-- The three ambient moment densities of a smooth compact test are integrable. -/
theorem test_integrable {q : WithTop ℕ∞} (hq : 1 ≤ q) (u : Space → ℝ) (hu : ContDiff ℝ q u) (hc : HasCompactSupport u) :
    Integrable (fun x => (u x)^4) ∧ Integrable (fun x => (u x)^2) ∧
    Integrable (fun x => ‖fderiv ℝ u x‖^2) := by
  have der : Continuous (fderiv ℝ u) := hu.continuous_fderiv (ne_of_gt (lt_of_lt_of_le zero_lt_one hq))
  exact ⟨pow_integrable u hu.continuous hc 4 (by decide),
    pow_integrable u hu.continuous hc 2 (by decide),
    pow_integrable _ der.norm (hc.fderiv ℝ).norm 2 (by decide)⟩

end ExteriorOrder

/-! Existence of the sharp whole-space constant in dimension three. -/
namespace ExteriorWholeSpace
open MeasureTheory OMA.S_mo_117478
open scoped ENNReal NNReal

noncomputable def sobolevConstant : ℝ≥0 :=
  eLpNormLESNormFDerivOfEqInnerConst (volume : Measure Space) 2

/-- The homogeneous Sobolev estimate with the project’s choice of derivative norm. -/
lemma sobolev {u : Space → ℝ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    lpNorm u 6 volume ≤ (sobolevConstant : ℝ) * lpNorm (fderiv ℝ u) 2 volume := by
  have hd := hu.continuous_fderiv (by norm_num)
  have hdLp : MemLp (fderiv ℝ u) 2 volume := hd.memLp_of_hasCompactSupport (hc.fderiv ℝ)
  have h := eLpNorm_le_eLpNorm_fderiv_of_eq_inner (μ := (volume : Measure Space))
    hu hc (p := 2) (p' := 6) (by norm_num) (by simp [Space]) (by norm_num [Space])
  change eLpNorm u 6 volume ≤ ↑sobolevConstant * eLpNorm (fderiv ℝ u) 2 volume at h
  have hs := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hdLp.eLpNorm_ne_top) h
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eLpNorm hu.continuous.aestronglyMeasurable,
    toReal_eLpNorm hd.aestronglyMeasurable] using hs

private lemma interpolate {u : Space → ℝ} (hu : Continuous u) (hc : HasCompactSupport u) :
    (∫ x, (u x)^4) ≤ Real.sqrt (∫ x, (u x)^2) * Real.sqrt (∫ x, (u x)^6) := by
  have hc3 : HasCompactSupport (fun x => (u x)^3) :=
    hc.comp_left (g := fun t : ℝ => t^3) (by norm_num)
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := volume) Real.HolderConjugate.two_two
    (hu.memLp_of_hasCompactSupport hc) ((hu.pow 3).memLp_of_hasCompactSupport hc3)
  have h4 (x : Space) : ‖u x‖ * ‖(u x)^3‖ = (u x)^4 := by
    rw [norm_pow, ← pow_succ', Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)]
  have h2 (x : Space) : ‖u x‖ ^ (2 : ℝ) = (u x)^2 := by
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have h6 (x : Space) : ‖(u x)^3‖ ^ (2 : ℝ) = (u x)^6 := by
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, ← pow_mul]
  simpa only [Pi.pow_apply, h4, h2, h6, ← Real.sqrt_eq_rpow] using h

/-- One uniform bound for all compactly supported continuously differentiable tests. -/
theorem compact_bound {u : Space → ℝ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    (∫ x, (u x)^4) ≤ (sobolevConstant : ℝ)^3 *
      den (∫ x, (u x)^2) (∫ x, ‖fderiv ℝ u x‖^2) := by
  have hd := hu.continuous_fderiv (by norm_num)
  have h2 : lpNorm (fderiv ℝ u) 2 volume = Real.sqrt (∫ x, ‖fderiv ℝ u x‖^2) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hd.aestronglyMeasurable,
      Real.sqrt_eq_rpow]
    norm_num [one_div]
  have h6 : (lpNorm u 6 volume)^3 = Real.sqrt (∫ x, (u x)^6) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      hu.continuous.aestronglyMeasurable, Real.sqrt_eq_rpow]
    have h6' (x : Space) : ‖u x‖^(6 : ℝ) = (u x)^6 := by
      rw [show (6:ℝ) = (6:ℕ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
        Even.pow_abs (by decide : Even 6)]
    norm_num only [ENNReal.toReal_ofNat]
    simp_rw [h6']
    rw [← Real.rpow_mul_natCast (integral_nonneg (fun x => by positivity)) _ 3]
    norm_num
  have hcub := pow_le_pow_left₀ lpNorm_nonneg (sobolev hu hc) 3
  rw [h6, mul_pow, h2] at hcub
  calc
    _ ≤ _ := interpolate hu.continuous hc
    _ ≤ Real.sqrt (∫ x, (u x)^2) * ((sobolevConstant : ℝ)^3 *
        (Real.sqrt (∫ x, ‖fderiv ℝ u x‖^2))^3) := by
      exact mul_le_mul_of_nonneg_left hcub (Real.sqrt_nonneg _)
    _ = _ := by unfold den; ring

end ExteriorWholeSpace

namespace ExteriorWholeSpace
open OMA.S_mo_117478 ExteriorOrder MeasureTheory

lemma admissibleAt_isClosed (q : WithTop ℕ∞) (s : Set Space) : IsClosed (admissibleAt q s) := by
  unfold admissibleAt
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_le continuous_const continuous_id).inter
    (isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id.mul_const _))

theorem exists_least_admissibleAt {q : WithTop ℕ∞} (hq : 1 ≤ q) :
    ∃ c : ℝ, IsLeast (admissibleAt q (Set.univ : Set Space)) c := by
  refine ⟨_, (admissibleAt_isClosed _ _).isLeast_csInf ?_ ⟨0, fun _ h => h.1⟩⟩
  refine ⟨(sobolevConstant : ℝ)^3, by positivity, fun u hu hc => ?_⟩
  simpa only [Measure.restrict_univ] using compact_bound (hu.of_le hq) hc

end ExteriorWholeSpace

namespace ExteriorMedian
open Set Filter MeasureTheory
open scoped Topology
abbrev Space := EuclideanSpace ℝ (Fin 3)
def left (t : ℝ) := {x : Space | x 0 < t}
def right (t : ℝ) := {x : Space | t < x 0}

lemma coordinate : Continuous (fun x : Space => x 0) :=
  (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin 3=>ℝ) 0).continuous

lemma null_slice (t : ℝ) : volume {x : Space | x 0=t}=0 := by
  let plane : AffineSubspace ℝ Space := ⟨{x | x 0=t}, by
    intro s a b c ha hb hc
    change a 0=t at ha
    change b 0=t at hb
    change c 0=t at hc
    change s*(a 0-b 0)+c 0=t
    rw [ha,hb,hc]; ring⟩
  apply Measure.addHaar_affineSubspace volume plane
  intro eq
  let y : Space := WithLp.toLp 2 (fun _ : Fin 3=>t+1)
  have mem : y∈plane := by rw [eq]; trivial
  change t+1=t at mem
  linarith

lemma left_measurable (t : ℝ) : MeasurableSet (left t) := measurableSet_lt coordinate.measurable measurable_const

lemma a.e_split (t : ℝ) : (left t)ᶜ =ᵐ[volume] right t := by
  have ne : ∀ᵐ x : Space, x 0 ≠ t := ae_iff.mpr (by simpa using null_slice t)
  filter_upwards [ne] with x hx
  change (¬ x 0 < t) = (t < x 0)
  exact propext ⟨fun h=>lt_of_le_of_ne (le_of_not_gt h) hx.symm,fun h=>not_lt.mpr h.le⟩

theorem split_integral {f : Space→ℝ} (hf : Integrable f) (t : ℝ) :
    (∫ x in left t,f x)+(∫ x in right t,f x)=∫ x,f x := by
  rw [← setIntegral_congr_set (f:=f) (a.e_split t)]
  exact integral_add_compl (left_measurable t) hf

end ExteriorMedian

namespace ExteriorSmoothFold
open MeasureTheory OMA.S_mo_117478
open scoped Topology

/-- Replace the normal coordinate by a smooth approximation to its absolute value. -/
noncomputable def fold (e : ℝ) (x : Space) : Space :=
  WithLp.toLp 2 (fun i => if i=0 then Real.sqrt ((x 0)^2+e) else x i)

lemma coord (e : ℝ) (x : Space) (i : Fin 3) :
    fold e x i = if i=0 then Real.sqrt ((x 0)^2+e) else x i := rfl

theorem fold_contDiff {q : WithTop ℕ∞} {e : ℝ} (he : 0<e) : ContDiff ℝ q (fold e) := by
  apply (contDiff_piLp 2).mpr
  intro i
  simp only [coord]
  by_cases hi : i=0
  · simp only [hi,if_true]
    apply ContDiff.sqrt _ (fun x => ne_of_gt (by positivity))
    exact ((contDiff_piLp_apply (p:=2) (i:=0)).pow 2).add contDiff_const
  · simp only [hi,if_false]
    exact contDiff_piLp_apply (p:=2)

lemma radial {e : ℝ} (he : 0≤e) (x : Space) : ‖x‖ ≤ ‖fold e x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i=0
  · simpa [coord,hi,Real.sq_sqrt (by positivity : 0≤(x 0)^2+e)]
  · simp [coord,hi]

private lemma scalar_contraction {e : ℝ} (he : 0≤e) (a b : ℝ) :
    dist (Real.sqrt (a^2+e)) (Real.sqrt (b^2+e))^2 ≤ dist a b^2 := by
  let A := Real.sqrt (a^2+e)
  let B := Real.sqrt (b^2+e)
  have hA : A^2=a^2+e := Real.sq_sqrt (by positivity)
  have hB : B^2=b^2+e := Real.sq_sqrt (by positivity)
  have nn : 0≤A*B := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have p : 0≤(A*B)^2-(a*b+e)^2 := by
    calc 0 ≤ e*(a-b)^2 := mul_nonneg he (sq_nonneg _)
      _ = _ := by rw [mul_pow,hA,hB]; ring
  have lower : a*b+e≤A*B := by
    by_contra! h
    have := (sq_lt_sq₀ nn (nn.trans h.le)).mpr h
    linarith
  simp only [Real.dist_eq,sq_abs]
  change (A-B)^2 ≤ (a-b)^2
  nlinarith

theorem fold_lipschitz {e : ℝ} (he : 0≤e) : LipschitzWith 1 (fold e) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul]
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  simp only [EuclideanSpace.dist_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i=0
  · simpa [coord,hi] using scalar_contraction he (x 0) (y 0)
  · simp [coord,hi]

theorem energy_le {q : WithTop ℕ∞} (hq : 1≤q) {e : ℝ} (he : 0<e)
    (u : Space→ℝ) (hu : ContDiff ℝ q u) (x : Space) :
    ‖fderiv ℝ (u ∘ fold e) x‖ ≤ ‖fderiv ℝ u (fold e x)‖ := by
  have hq' : q≠0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hq)
  rw [fderiv_comp x (hu.differentiable hq' _) ((fold_contDiff (q:=q) he).differentiable hq' _)]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact norm_fderiv_le_of_lipschitz ℝ (fold_lipschitz he.le)

lemma support_subset {f : Space → ℝ} {R e : ℝ} (he : 0≤e)
    (hR : tsupport f ⊆ Metric.closedBall 0 R) :
    Function.support (f ∘ fold e) ⊆ Metric.closedBall 0 R := by
  intro x hx
  have m := hR (subset_tsupport f (show fold e x ∈ Function.support f from hx))
  simpa using (radial he x).trans (by simpa using m : ‖fold e x‖ ≤ R)

theorem compact_fold {f : Space→ℝ} (hc : HasCompactSupport f) {e : ℝ} (he : 0≤e) :
    HasCompactSupport (f ∘ fold e) := by
  obtain ⟨R,hr⟩ := hc.isBounded.subset_closedBall (0 : Space)
  exact (isCompact_closedBall (0 : Space) R).of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (support_subset he hr) Metric.isClosed_closedBall)

end ExteriorSmoothFold

namespace ExteriorSmoothFold
open Filter MeasureTheory OMA.S_mo_117478
open scoped Topology

noncomputable def reflection : Space ≃ₗᵢ[ℝ] Space :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 3 =>
    if i=0 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

lemma reflection_coord (x : Space) (i : Fin 3) :
    reflection x i = if i=0 then -x i else x i := by
  by_cases h : i=0 <;> simp [reflection, LinearIsometryEquiv.piLpCongrRight_apply,h]

lemma fold_zero_left {x : Space} (hx : x 0 < 0) : fold 0 x=reflection x := by
  ext i
  by_cases hi : i=0 <;> simp [coord,reflection_coord,hi,Real.sqrt_sq_eq_abs,abs_of_neg hx]

lemma fold_zero_right {x : Space} (hx : 0 < x 0) : fold 0 x=x := by
  ext i
  by_cases hi : i=0 <;> simp [coord,hi,Real.sqrt_sq_eq_abs,abs_of_pos hx]

lemma folded_integrable (f : Space→ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    {e : ℝ} (he : 0≤e) : Integrable (fun x => f (fold e x)) :=
  (hf.comp (fold_lipschitz he).continuous).integrable_of_hasCompactSupport (compact_fold hc he)

lemma integral_fold_zero (f : Space→ℝ) (hf : Continuous f) (hc : HasCompactSupport f) :
    (∫ x, f (fold 0 x)) = 2 * ∫ x in half, f x := by
  have l : (∫ x in ExteriorMedian.left 0, f (fold 0 x)) = ∫ x in half, f x := by
    have dm : reflection ⁻¹' half = ExteriorMedian.left 0 := by
      ext x
      change (0 < reflection x 0) ↔ x 0 < 0
      simp [reflection_coord]
    calc _ = (∫ x in ExteriorMedian.left 0, f (reflection x)) := by
               apply setIntegral_congr_fun (ExteriorMedian.left_measurable _)
               exact fun x hx => congrArg f (fold_zero_left hx)
         _ = _ := by rw [← dm]; exact reflection.measurePreserving.setIntegral_preimage_emb
                       reflection.toHomeomorph.measurableEmbedding f half
  have hm : MeasurableSet half := measurableSet_lt measurable_const ExteriorMedian.coordinate.measurable
  have r : (∫ x in ExteriorMedian.right 0, f (fold 0 x)) = ∫ x in half, f x := by
    apply setIntegral_congr_fun hm
    exact fun x hx => congrArg f (fold_zero_right hx)
  have s := ExteriorMedian.split_integral (folded_integrable f hf hc le_rfl) 0
  linarith

noncomputable def epsilon (n : ℕ) : ℝ := 1/((n:ℝ)+1)
lemma epsilon_pos (n : ℕ) : 0<epsilon n := by unfold epsilon; positivity

lemma fold_limit (x : Space) : Tendsto (fun n => fold (epsilon n) x) atTop (𝓝 (fold 0 x)) := by
  have h : Continuous (fun e : ℝ => fold e x) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    change Continuous (fun e : ℝ => if i=0 then Real.sqrt ((x 0)^2+e) else x i)
    by_cases hi : i=0 <;> simp only [hi,if_true,if_false] <;> fun_prop
  exact h.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat

/-- Integrals of continuous compactly supported observables along the smooth folds converge
    to twice the corresponding integral on the positive half-space. -/
theorem integral_fold_limit (f : Space→ℝ) (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun n : ℕ => ∫ x, f (fold (epsilon n) x)) atTop (𝓝 (2*∫ x in half, f x)) := by
  classical
  rw [← integral_fold_zero f hf hc]
  obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall (0 : Space)
  obtain ⟨M,hM⟩ := hf.norm.bddAbove_range_of_hasCompactSupport hc.norm
  let ball := Metric.closedBall (0 : Space) R
  apply tendsto_integral_of_dominated_convergence (ball.indicator (fun _ => M))
  · exact fun n => (hf.comp (fold_lipschitz (epsilon_pos n).le).continuous).aestronglyMeasurable
  · exact (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
      (integrableOn_const ((isCompact_closedBall (0 : Space) R).measure_ne_top))
  · intro n
    apply ae_of_all
    intro x
    by_cases hx : x∈ball
    · rw [Set.indicator_of_mem hx]
      exact hM (Set.mem_range_self _)
    · rw [Set.indicator_of_notMem hx]
      have out : f (fold (epsilon n) x)=0 := by
        by_contra nonzero
        exact hx (support_subset (epsilon_pos n).le hR nonzero)
      simp [out]
  · exact ae_of_all _ fun x => hf.continuousAt.tendsto.comp (fold_limit x)

end ExteriorSmoothFold

open MeasureTheory Filter OMA.S_mo_117478 ExteriorOrder
open scoped Topology

namespace ExteriorSmoothFold

private theorem moment_support {f : Space → ℝ} (hc : HasCompactSupport f)
    (k : ℕ) (hk : k≠0) : HasCompactSupport (fun x => (f x)^k) :=
  hc.comp_left (g:=fun z : ℝ => z^k) (zero_pow hk)

lemma den_double (M E : ℝ) : den (2*M) (2*E)=4*den M E := by
  unfold den
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2),Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
  calc _ = (Real.sqrt 2)^2*(Real.sqrt 2)^2*(Real.sqrt M*(Real.sqrt E)^3) := by ring
       _ = _ := by rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]; ring

/-- A whole-space constant gives twice that constant on the half-space, at every order at least one. -/
theorem half_upper {q : WithTop ℕ∞} (hq : 1≤q) {c : ℝ} (hc : c∈admissibleAt q Set.univ) :
    2*c∈admissibleAt q half := by
  refine ⟨mul_nonneg (by norm_num) hc.1,?_⟩
  intro u hu compact
  let F := fun x => (u x)^4
  let M := fun x => (u x)^2
  let E := fun x => ‖fderiv ℝ u x‖^2
  have dcont : Continuous (fderiv ℝ u) := hu.continuous_fderiv (ne_of_gt (lt_of_lt_of_le zero_lt_one hq))
  have cF : Continuous F := hu.continuous.pow 4
  have cM : Continuous M := hu.continuous.pow 2
  have cE : Continuous E := dcont.norm.pow 2
  have kF : HasCompactSupport F := moment_support compact 4 (by decide)
  have kM : HasCompactSupport M := moment_support compact 2 (by decide)
  have kE : HasCompactSupport E := moment_support (compact.fderiv ℝ).norm 2 (by decide)
  have bound (n : ℕ) : (∫ x, F (fold (epsilon n) x)) ≤
      c*den (∫ x, M (fold (epsilon n) x)) (∫ x, E (fold (epsilon n) x)) := by
    let v := u ∘ fold (epsilon n)
    have hv : ContDiff ℝ q v := hu.comp (fold_contDiff (epsilon_pos n))
    have kv : HasCompactSupport v := compact_fold compact (epsilon_pos n).le
    have b := hc.2 v hv kv
    simp only [Measure.restrict_univ] at b
    apply b.trans
    apply mul_le_mul_of_nonneg_left _ hc.1
    unfold den
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    apply pow_le_pow_left₀ (Real.sqrt_nonneg _)
    apply Real.sqrt_le_sqrt
    apply integral_mono (test_integrable hq v hv kv).2.2
      (folded_integrable E cE kE (epsilon_pos n).le)
    intro x
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (energy_le hq (epsilon_pos n) u hu x)
  have limF := integral_fold_limit F cF kF
  have limM := integral_fold_limit M cM kM
  have limE := integral_fold_limit E cE kE
  have final := le_of_tendsto_of_tendsto' limF (tendsto_const_nhds.mul (limM.sqrt.mul (limE.sqrt.pow 3))) bound
  change 2*(∫ x in half, F x) ≤ c*den (2*(∫ x in half, M x)) (2*(∫ x in half, E x)) at final
  rw [den_double] at final
  change (∫ x in half, F x) ≤ (2*c)*den (∫ x in half, M x) (∫ x in half,E x)
  linarith

end ExteriorSmoothFold

theorem OMA.solution : OMA.R_mo_117478_R1_H1_R1.H1 := by
  intro q hq
  obtain ⟨c,least⟩ := ExteriorWholeSpace.exists_least_admissibleAt hq
  exact ⟨c,least,ExteriorSmoothFold.half_upper hq least.1⟩
