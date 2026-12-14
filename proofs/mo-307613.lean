import OMAStatements.S_mo_307613

open MeasureTheory ProbabilityTheory Filter NormedSpace Set
open scoped Topology Matrix Matrix.Norms.Operator ProbabilityTheory
noncomputable section
namespace OMA.S_mo_307613

local instance {d : ℕ} : ContinuousENorm (Matrix (Fin d) (Fin d) ℝ) :=
  @SeminormedAddGroup.toContinuousENorm _ inferInstance

section
variable {d : ℕ}

theorem flow_transpose (A : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) : (flow A t)ᵀ = flow Aᵀ t := by
  simp only [flow,← Matrix.exp_transpose,Matrix.transpose_smul]

theorem trans_zero (A C : Matrix (Fin d) (Fin d) ℝ) : transported A C 0=C := by
  simp [transported,flow]

theorem trans_deriv (A C : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    HasDerivAt (transported A C) (A*transported A C t + transported A C t*Aᵀ) t := by
  have h := ((hasDerivAt_exp_smul_const' A t).mul_const C).mul (hasDerivAt_exp_smul_const Aᵀ t)
  convert! h using 1
  simp only [transported,flow,mul_assoc]; abel

theorem trans_deriv_inside (A C : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    HasDerivAt (transported A C) (transported A (A*C+C*Aᵀ) t) t := by
  have h := ((hasDerivAt_exp_smul_const A t).mul_const C).mul (hasDerivAt_exp_smul_const' Aᵀ t)
  convert! h using 1
  simp only [transported,flow,mul_add,add_mul,mul_assoc]; abel

theorem transported_cont (A C : Matrix (Fin d) (Fin d) ℝ) : Continuous (transported A C) :=
  continuous_iff_continuousAt.mpr (fun t => (trans_deriv A C t).continuousAt)

theorem noise_identity (A Q : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    A*noiseCov A Q t+noiseCov A Q t*Aᵀ = transported A Q t-Q := by
  let L := ContinuousLinearMap.mul ℝ (Matrix (Fin d) (Fin d) ℝ) A +
    (ContinuousLinearMap.mul ℝ (Matrix (Fin d) (Fin d) ℝ)).flip Aᵀ
  have eq (v : Matrix (Fin d) (Fin d) ℝ) : L v = A*v+v*Aᵀ := rfl
  rw [← eq,noiseCov,← L.intervalIntegral_comp_comm ((transported_cont A Q).intervalIntegrable ..)]
  have hf : ∀ x ∈ uIcc (0:ℝ) t, HasDerivAt (transported A Q) (L (transported A Q x)) x :=
    fun x _ => trans_deriv A Q x
  have out := intervalIntegral.integral_eq_sub_of_hasDerivAt (f':=fun x => L (transported A Q x)) hf
    ((L.continuous.comp (transported_cont A Q)).intervalIntegrable ..)
  simpa only [trans_zero] using out

theorem covariance_lyapunov (A Q C : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    HasDerivAt (covariance A Q C) (A*covariance A Q C t + covariance A Q C t*Aᵀ+Q) t := by
  have h : HasDerivAt (noiseCov A Q) (transported A Q t) t :=
    ((transported_cont A Q).integral_hasStrictDerivAt 0 t).hasDerivAt
  convert! (trans_deriv A C t).add h using 1
  simp only [covariance,mul_add,add_mul]
  linear_combination (norm := abel) noise_identity A Q t
end

section
variable {d : ℕ}

theorem cov_zero (A Q C : Matrix (Fin d) (Fin d) ℝ) :
    covariance A Q C 0=C := by simp [covariance,noiseCov,trans_zero]

theorem covariance_deriv_inside (A Q C : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    HasDerivAt (covariance A Q C) (transported A (A*C+C*Aᵀ+Q) t) t := by
  have h : HasDerivAt (noiseCov A Q) (transported A Q t) t :=
    ((transported_cont A Q).integral_hasStrictDerivAt 0 t).hasDerivAt
  convert! (trans_deriv_inside A C t).add h using 1
  simp only [transported,mul_add,add_mul]

theorem stationary_iff (A Q C : Matrix (Fin d) (Fin d) ℝ) :
    (∀ t : ℝ, 0≤t → covariance A Q C t=C) ↔ A*C+C*Aᵀ+Q=0 := by
  constructor
  · intro h
    have hresp := (covariance_deriv_inside A Q C 0).hasDerivWithinAt (s:=Ici 0)
    have hc : HasDerivWithinAt (covariance A Q C) 0 (Ici 0) 0 :=
      (hasDerivWithinAt_const 0 (Ici 0) C).congr (fun x hx => h x hx) (cov_zero A Q C)
    have heq := (hresp.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans (hc.derivWithin (uniqueDiffWithinAt_Ici 0))
    simpa only [trans_zero] using heq
  · intro he t _
    have hz (u : ℝ) : HasDerivAt (covariance A Q C) 0 u := by
      simpa only [he,transported,mul_zero,zero_mul] using covariance_deriv_inside A Q C u
    exact (is_const_of_deriv_eq_zero (fun x => (hz x).differentiableAt)
      (fun x => (hz x).deriv) t 0).trans (cov_zero A Q C)

theorem precision_iff (A Q C : Matrix (Fin d) (Fin d) ℝ) (hc : IsUnit C.det) :
    A*C+C*Aᵀ+Q=0 ↔ C⁻¹*A + Aᵀ*C⁻¹ + C⁻¹*Q*C⁻¹=0 := by
  constructor
  · intro h
    have e := congrArg (fun V => C⁻¹*V*C⁻¹) h
    simpa only [mul_add,add_mul,mul_assoc,Matrix.mul_nonsing_inv C hc,Matrix.nonsing_inv_mul_cancel_left C _ hc,mul_one,mul_zero,zero_mul] using e
  · intro h
    have e := congrArg (fun V => C*V*C) h
    simpa only [mul_add,add_mul,mul_assoc,Matrix.nonsing_inv_mul C hc,Matrix.mul_nonsing_inv_cancel_left C _ hc,mul_one,mul_zero,zero_mul] using e

theorem stationary_unique (A Q C D : Matrix (Fin d) (Fin d) ℝ)
    (hs : Tendsto (flow A) atTop (𝓝 0)) (hc : A*C+C*Aᵀ+Q=0) (hd : A*D+D*Aᵀ+Q=0) :
    C=D := by
  have ht : Tendsto (flow Aᵀ) atTop (𝓝 0) := by
    have ctr : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ => Mᵀ) := continuous_id.matrix_transpose
    have h := (ctr.tendsto (0:Matrix (Fin d) (Fin d) ℝ)).comp hs
    simpa only [Function.comp_def,Matrix.transpose_zero,flow_transpose] using h
  have z : Tendsto (fun t => transported A C t-transported A D t) atTop (𝓝 0) := by
    simpa only [transported,zero_mul,mul_zero,sub_zero] using
      (((hs.mul_const C).mul ht).sub ((hs.mul_const D).mul ht))
  have e : (fun _ : ℝ => C-D) =ᶠ[atTop] (fun t => transported A C t-transported A D t) := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t h
    calc
      C-D = covariance A Q C t-covariance A Q D t := congrArg₂ (·-·)
        ((stationary_iff A Q C).2 hc t h).symm ((stationary_iff A Q D).2 hd t h).symm
      _ = _ := by simp only [covariance,add_sub_add_right_eq_sub]
  exact sub_eq_zero.mp (tendsto_nhds_unique (tendsto_const_nhds (x:=C-D)) (z.congr' e.symm))
end

section
variable {d : ℕ}

theorem flow_add (A : Matrix (Fin d) (Fin d) ℝ) (t s : ℝ) :
    flow A (t+s)=flow A t*flow A s := by
  rw [flow,add_smul,Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left t).smul_right s)]
  rfl

theorem transported_add (A C : Matrix (Fin d) (Fin d) ℝ) (t s : ℝ) :
    transported A C (t+s) = transported A (transported A C s) t := by
  have e : flow Aᵀ (t+s) = flow Aᵀ s * flow Aᵀ t := by rw [add_comm t s,flow_add]
  unfold transported;rw [flow_add A t s,e];simp only [mul_assoc]

theorem noise_add (A Q : Matrix (Fin d) (Fin d) ℝ) (t s : ℝ) :
    noiseCov A Q (t+s)=transported A (noiseCov A Q s) t+noiseCov A Q t := by
  let L := ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin d) (Fin d) ℝ) (flow A t) (flow Aᵀ t)
  have e (v : Matrix (Fin d) (Fin d) ℝ) : L v=transported A v t := rfl
  have hs := (transported_cont A Q).intervalIntegrable (μ:=volume)
  have eq : (∫ u in 0..s, transported A Q (t+u)) = transported A (noiseCov A Q s) t := by
    simp_rw [transported_add A Q t,← e];exact L.intervalIntegral_comp_comm (hs ..)
  rw [intervalIntegral.integral_comp_add_left,add_zero] at eq
  simp only [noiseCov]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hs 0 t) (hs t (t+s)),eq,add_comm]
  rfl

theorem cov_add (A Q C : Matrix (Fin d) (Fin d) ℝ) (t s : ℝ) :
    covariance A Q C (t+s)=covariance A Q (covariance A Q C s) t := by
  unfold covariance
  rw [transported_add,noise_add]
  simp only [transported,mul_add,add_mul,add_assoc]
end

section
variable {d : ℕ}

theorem transported_psd (A C : Matrix (Fin d) (Fin d) ℝ) (hC : C.PosSemidef) (t : ℝ) :
    (transported A C t).PosSemidef := by
  simpa only [transported,Matrix.conjTranspose_eq_transpose_of_trivial,flow_transpose] using hC.mul_mul_conjTranspose_same (flow A t)

def entryL (i j : Fin d) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ where
  toFun M := M i j
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
  cont := continuous_id.matrix_elem i j

def quadraticL (x : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  ∑ i, ∑ j, (x i * x j) • entryL i j

theorem quad_apply (x : Fin d → ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    quadraticL x M = star x ⬝ᵥ (M *ᵥ x) := by
  simp only [quadraticL,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,Matrix.mulVec,dotProduct,Pi.star_apply,star_trivial,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  change (x i*x j)*M i j = x i*(M i j*x j);ring

theorem noise_psd (A Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q.PosSemidef) {t : ℝ} (ht : 0≤t) :
    (noiseCov A Q t).PosSemidef := by
  have hc := (transported_cont A Q).intervalIntegrable (μ:=volume) 0 t
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · rw [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    change entryL j i (noiseCov A Q t) = entryL i j (noiseCov A Q t)
    calc
      _ = ∫ u in 0..t, entryL j i (transported A Q u) := ((entryL j i).intervalIntegral_comp_comm hc).symm
      _ = ∫ u in 0..t, entryL i j (transported A Q u) := by
        apply intervalIntegral.integral_congr; intro u _
        exact (transported_psd A Q hQ u).isHermitian.apply i j
      _ = _ := (entryL i j).intervalIntegral_comp_comm hc
  · intro x
    rw [← quad_apply]
    calc
      0 ≤ ∫ u in 0..t, quadraticL x (transported A Q u) := intervalIntegral.integral_nonneg ht fun u _ => by
        rw [quad_apply]; exact (transported_psd A Q hQ u).dotProduct_mulVec_nonneg x
      _ = _ := (quadraticL x).intervalIntegral_comp_comm hc

theorem coord_mean (m : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    (∫ y, y i ∂multivariateGaussian m S) = m i := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj _ _ i
  have eq := L.integral_comp_id_comm (μ:=multivariateGaussian m S) IsGaussian.integrable_id
  change (∫ y, L y ∂multivariateGaussian m S) = L m
  simpa only [Function.comp_def,id_eq,integral_id_multivariateGaussian] using eq

theorem coord_product (m : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (i j : Fin d) :
    (∫ y, y i * y j ∂multivariateGaussian m S) = S i j+m i*m j := by
  let μ := multivariateGaussian m S
  have h (k : Fin d) : MemLp (fun y : EuclideanSpace ℝ (Fin d) => y k) 2 μ :=
    IsGaussian.memLp_dual μ (PiLp.proj _ _ k) 2 (by norm_num)
  have eq := covariance_eval_multivariateGaussian (μ:=m) hS i j
  rw [covariance_eq_sub (h i) (h j),coord_mean,coord_mean] at eq
  change (∫ y, y i*y j ∂multivariateGaussian m S)-m i*m j = S i j at eq
  linarith
end

section
variable {d : ℕ}

theorem entry_deriv {F : ℝ → Matrix (Fin d) (Fin d) ℝ} {M : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (h : HasDerivAt F M t) (i j : Fin d) : HasDerivAt (fun u => F u i j) (M i j) t := by
  exact (entryL i j).hasFDerivAt.comp_hasDerivAt t h

theorem mean_deriv (A : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) (i : Fin d) :
    HasDerivAt (fun t => (flow A t *ᵥ x) i) ((A *ᵥ x) i) 0 := by
  have h : HasDerivAt (flow A) A 0 := by
    have v := hasDerivAt_exp_smul_const A (0:ℝ)
    rw [zero_smul,exp_zero,one_mul] at v; exact v
  exact HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ => (entry_deriv h i j).mul_const (x j))

theorem generator_linear (A Q : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) (i : Fin d) :
    HasDerivWithinAt (fun t => action A Q t x (fun y => y i)) ((A *ᵥ x) i) (Ici 0) 0 := by
  have eq (t : ℝ) : action A Q t x (fun y => y i) = (flow A t *ᵥ x) i := coord_mean _ _ _
  simpa only [eq] using (mean_deriv A x i).hasDerivWithinAt (s:=Ici 0)

theorem generator_quadratic (A Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q.PosSemidef)
    (x : Fin d → ℝ) (i j : Fin d) :
    HasDerivWithinAt (fun t => action A Q t x (fun y => y i * y j))
      (Q i j + (A *ᵥ x) i*x j + x i*(A *ᵥ x) j) (Ici 0) 0 := by
  have h : HasDerivAt (noiseCov A Q) Q 0 := by
    have v := ((transported_cont A Q).integral_hasStrictDerivAt 0 0).hasDerivAt
    rw [trans_zero] at v;exact v
  have hd := ((entry_deriv h i j).add ((mean_deriv A x i).mul (mean_deriv A x j))).hasDerivWithinAt (s:=Ici 0)
  have hzero : flow A 0=1 := by simp [flow]
  simp only [hzero,Matrix.one_mulVec,← add_assoc] at hd
  have eq (t : ℝ) (ht : 0≤t) : action A Q t x (fun y => y i*y j) =
      noiseCov A Q t i j + (flow A t *ᵥ x) i * (flow A t *ᵥ x) j :=
    coord_product _ (noise_psd A Q hQ ht) i j
  exact hd.congr (fun t ht => eq t ht) (eq _ le_rfl)
end

section
variable {d : ℕ}

theorem characteristic_eq (A Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q.PosSemidef)
    {t : ℝ} (ht : 0≤t) (x : Fin d → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    charFun (transition A Q t x) ξ = Complex.exp
      ((ξ.ofLp ⬝ᵥ (flow A t *ᵥ x):ℝ)*Complex.I - (ξ.ofLp ⬝ᵥ (noiseCov A Q t *ᵥ ξ.ofLp):ℝ)/2) := by
  rw [transition,charFun_multivariateGaussian (noise_psd A Q hQ ht)]
  simp [PiLp.inner_apply,dotProduct,real_inner_comm,Real.inner_apply,mul_comm]

theorem generator_symbol (A Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q.PosSemidef)
    (x : Fin d → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    HasDerivWithinAt (fun t => charFun (transition A Q t x) ξ)
      (Complex.exp ((ξ.ofLp ⬝ᵥ x : ℝ)*Complex.I) *
        ((ξ.ofLp ⬝ᵥ (A *ᵥ x):ℝ)*Complex.I - (ξ.ofLp ⬝ᵥ (Q *ᵥ ξ.ofLp):ℝ)/2)) (Ici 0) 0 := by
  have hm : HasDerivAt (fun t => ξ.ofLp ⬝ᵥ (flow A t *ᵥ x)) (ξ.ofLp ⬝ᵥ (A *ᵥ x)) 0 :=
    HasDerivAt.fun_sum (u:=Finset.univ) (fun k _ => (mean_deriv A x k).const_mul (ξ k))
  have hz : HasDerivAt (noiseCov A Q) Q 0 := by
    have h := ((transported_cont A Q).integral_hasStrictDerivAt 0 0).hasDerivAt
    rw [trans_zero] at h; exact h
  have hq : HasDerivAt (fun t => ξ.ofLp ⬝ᵥ (noiseCov A Q t *ᵥ ξ.ofLp)) (ξ.ofLp ⬝ᵥ (Q *ᵥ ξ.ofLp)) 0 := by
    have e (M : Matrix (Fin d) (Fin d) ℝ) : quadraticL ξ.ofLp M = ξ.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp) := by
      rw [quad_apply];rfl
    simp_rw [← e]
    exact (quadraticL ξ.ofLp).hasFDerivAt.comp_hasDerivAt 0 hz
  have hd := ((hm.ofReal_comp.mul_const Complex.I).sub (hq.ofReal_comp.div_const 2)).cexp.hasDerivWithinAt (s:=Ici 0)
  have h1 : flow A 0=1 := by simp [flow]
  have h0 : noiseCov A Q 0=0 := by simp [noiseCov]
  simp only [Pi.sub_apply,h1,h0,Matrix.one_mulVec,Matrix.zero_mulVec,dotProduct_zero,Complex.ofReal_zero,zero_div,sub_zero] at hd
  exact hd.congr (fun t ht => characteristic_eq A Q hQ ht x ξ) (characteristic_eq A Q hQ le_rfl x ξ)
end

section
variable {d : ℕ}

theorem stationary_integral (A Q : Matrix (Fin d) (Fin d) ℝ) (hs : Tendsto (flow A) atTop (𝓝 0))
    (hi : IntegrableOn (transported A Q) (Ioi (0:ℝ))) :
    A*infiniteCov A Q+infiniteCov A Q*Aᵀ+Q=0 := by
  have hc : Tendsto (noiseCov A Q) atTop (𝓝 (infiniteCov A Q)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id
  have ctr : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ => Mᵀ) := continuous_id.matrix_transpose
  have ht : Tendsto (flow Aᵀ) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Matrix.transpose_zero,flow_transpose] using (ctr.tendsto 0).comp hs
  have hz : Tendsto (transported A Q) atTop (𝓝 0) := by
    have e := (hs.mul_const Q).mul ht
    rw [zero_mul,mul_zero] at e;exact e
  have hl := ((hc.const_mul A).add (hc.mul_const Aᵀ)).add_const Q
  have eq (t : ℝ) : A*noiseCov A Q t + noiseCov A Q t*Aᵀ+Q = transported A Q t := by
    rw [noise_identity,sub_add_cancel]
  exact tendsto_nhds_unique hl (hz.congr (fun t => (eq t).symm))

theorem lag_pos_deriv (A C : Matrix (Fin d) (Fin d) ℝ) {t : ℝ} (ht : 0<t) :
    HasDerivAt (lag A C) (A*lag A C t) t := by
  rw [show lag A C t=flow A t*C by simp [lag,ht.le]]
  have h := (hasDerivAt_exp_smul_const' A t).mul_const C
  rw [mul_assoc] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with u hu; simp only [lag,if_pos hu.le,flow] <;> with_unfolding_all rfl

theorem lag_neg_deriv (A C : Matrix (Fin d) (Fin d) ℝ) {t : ℝ} (ht : t<0) :
    HasDerivAt (lag A C) (-(C*Aᵀ*flow Aᵀ (-t))) t := by
  have hz : HasDerivAt (fun u : ℝ => flow Aᵀ (-u)) (-(Aᵀ*flow Aᵀ (-t))) t := by
    have v := hasDerivAt_exp_smul_const' (-Aᵀ) t
    simp only [flow,neg_smul,smul_neg,neg_mul] at v ⊢
    with_unfolding_all exact v
  have h := hz.const_mul C
  rw [mul_neg,← mul_assoc] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds ht] with u hu; simp [lag,hu.not_ge]

theorem flux_eq (A Q C : Matrix (Fin d) (Fin d) ℝ) (hq : IsUnit Q.det)
    (hc : A*C+C*Aᵀ+Q=0) {t : ℝ} (ht : t≠0) :
    Q⁻¹*(deriv (lag A C) t-A*lag A C t) = flux A t := by
  rcases lt_or_gt_of_ne ht with h|h
  · have he : deriv (lag A C) t = -(C*Aᵀ*flow Aᵀ (-t)) := by
      with_unfolding_all exact (lag_neg_deriv A C h).deriv
    rw [he,lag,if_neg h.not_ge,flux,if_pos h.le]
    have e : -(C*Aᵀ)-(A*C)=Q := by linear_combination (norm := abel) -hc
    rw [← mul_assoc A C,← neg_mul,← sub_mul,e,Matrix.nonsing_inv_mul_cancel_left Q _ hq]
  · have he : deriv (lag A C) t = A*lag A C t := by
      with_unfolding_all exact (lag_pos_deriv A C h).deriv
    rw [he,sub_self,mul_zero,flux,if_neg h.not_ge]
end

section
variable {d : ℕ}

theorem lag_joint (A Q C : Matrix (Fin d) (Fin d) ℝ) (hC : C.PosSemidef) {t : ℝ} (ht : 0≤t) (i j : Fin d) :
    (∫ x : EuclideanSpace ℝ (Fin d), x j * action A Q t x.ofLp (fun y => y i) ∂multivariateGaussian 0 C)
      = lag A C t i j := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) C
  have hp (k : Fin d) : MemLp (fun y : EuclideanSpace ℝ (Fin d) => y k) 2 μ :=
    IsGaussian.memLp_dual μ (PiLp.proj _ _ k) 2 (by norm_num)
  have he (x : EuclideanSpace ℝ (Fin d)) : x j * action A Q t x.ofLp (fun y => y i) =
      ∑ k, flow A t i k*(x k*x j) := by
    rw [show action A Q t x.ofLp (fun y => y i)=(flow A t *ᵥ x.ofLp) i from coord_mean _ _ _]
    simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro k _; ring
  simp_rw [he]
  have hi (k : Fin d) : Integrable (fun y : EuclideanSpace ℝ (Fin d) => flow A t i k*(y k*y j)) μ := ((hp k).integrable_mul (hp j)).const_mul _
  rw [integral_finsetSum _ (fun k _ => hi k)]
  simp only [lag,if_pos ht,Matrix.mul_apply]
  apply Finset.sum_congr rfl; intro k _
  rw [integral_const_mul,coord_product _ hC k j];simp
end

section
variable {d : ℕ}

theorem propagated_covariance (A Q C : Matrix (Fin d) (Fin d) ℝ) (hQ : Q.PosSemidef)
    (hC : C.PosSemidef) {t : ℝ} (ht : 0≤t) (i j : Fin d) :
    (∫ x : EuclideanSpace ℝ (Fin d), action A Q t x.ofLp (fun y => y i*y j) ∂multivariateGaussian 0 C)
      = covariance A Q C t i j := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) C
  let M := flow A t
  have hp (k : Fin d) : MemLp (fun y : EuclideanSpace ℝ (Fin d) => y k) 2 μ :=
    IsGaussian.memLp_dual μ (PiLp.proj _ _ k) 2 (by norm_num)
  let term := fun k l (x : EuclideanSpace ℝ (Fin d)) => M i k*M j l*(x k*x l)
  have hi (k l : Fin d) : Integrable (term k l) μ := ((hp k).integrable_mul (hp l)).const_mul _
  have hs (k : Fin d) : Integrable (fun x => ∑ l, term k l x) μ := integrable_finsetSum _ (fun l _ => hi k l)
  have hx (x : EuclideanSpace ℝ (Fin d)) : action A Q t x.ofLp (fun y => y i*y j) =
      noiseCov A Q t i j + ∑ k, ∑ l, term k l x := by
    rw [show action A Q t x.ofLp (fun y => y i*y j) =
      noiseCov A Q t i j + (M *ᵥ x.ofLp) i * (M *ᵥ x.ofLp) j from coord_product _ (noise_psd A Q hQ ht) i j]
    simp only [Matrix.mulVec,dotProduct]
    rw [Finset.sum_mul];simp_rw [Finset.mul_sum]
    congr 1;apply Finset.sum_congr rfl;intro k _
    apply Finset.sum_congr rfl;intro l _;dsimp [term];ring
  simp_rw [hx]
  rw [integral_add (integrable_const _) (integrable_finsetSum _ (fun k _ => hs k)),
    integral_const,probReal_univ,one_smul,integral_finsetSum _ (fun k _ => hs k)]
  have e (k : Fin d) : (∫ x, (∑ l, term k l x) ∂μ) = ∑ l, M i k*C k l*M j l := by
    rw [integral_finsetSum _ (fun l _ => hi k l)]
    apply Finset.sum_congr rfl;intro l _
    dsimp [term,μ];rw [integral_const_mul,coord_product _ hC k l];simp;ring
  change noiseCov A Q t i j + ∑ k, (∫ x, (∑ l, term k l x) ∂μ) = _
  simp_rw [e]
  rw [covariance,Matrix.add_apply,add_comm,transported,← flow_transpose]
  change (∑ k, ∑ l, M i k*C k l*M j l) + _ = (M*C*Mᵀ) i j + _
  congr 1
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  exact Finset.sum_comm
end

section
variable {d : ℕ}

theorem green_identity (A : Matrix (Fin d) (Fin d) ℝ) (R : ℝ) (hR : 0≤R)
    (φ ψ : ℝ → ℝ) (hφ : ∀ t, HasDerivAt φ (ψ t) t) (hψ : Continuous ψ) (hz : φ (-R)=0) :
    (∫ t in -R..R, ψ t • flux A t - φ t • (Aᵀ * flux A t)) =
      φ 0 • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  let F := fun t : ℝ => flow Aᵀ (-t)
  have hF (t : ℝ) : HasDerivAt F (-(Aᵀ * F t)) t := by
    have v := hasDerivAt_exp_smul_const' (-Aᵀ) t
    simp only [F,flow,neg_smul,smul_neg,neg_mul] at v ⊢
    with_unfolding_all exact v
  have cF : Continuous F := continuous_iff_continuousAt.mpr fun t => (hF t).continuousAt
  have cφ : Continuous φ := continuous_iff_continuousAt.mpr fun t => (hφ t).continuousAt
  let g := fun t => ψ t • F t - φ t • (Aᵀ*F t)
  let w := fun t => ψ t • flux A t - φ t • (Aᵀ*flux A t)
  have hder (t : ℝ) : HasDerivAt (fun t => φ t • F t) (g t) t := by
    convert! (hφ t).smul (hF t) using 1
    dsimp [g];rw [smul_neg];abel
  have cg : Continuous g := (hψ.smul cF).sub (cφ.smul (continuous_const.mul cF))
  have en : (uIoo (-R) 0).EqOn g w := by
    rw [uIoo_of_le (by linarith)];intro t ht;dsimp [w,g,F,flux]; rw [if_pos ht.2.le]
  have ep : (uIoo 0 R).EqOn (fun _ => (0:Matrix (Fin d) (Fin d) ℝ)) w := by
    rw [uIoo_of_le hR];intro t ht;dsimp [w,flux];simp [ht.1.not_ge]
  change (∫ t in -R..R, w t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals ((cg.intervalIntegrable ..).congr_uIoo en)
      ((intervalIntegrable_const (a:=(0:ℝ)) (b:=R)).congr_uIoo ep),
    ← intervalIntegral.integral_congr_uIoo en,← intervalIntegral.integral_congr_uIoo ep,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hder u) (cg.intervalIntegrable ..)]
  simp [F,flow,hz]

theorem drift_freedom (A Q C : Matrix (Fin d) (Fin d) ℝ)
    (hQ : Qᵀ=Q) (hC : Cᵀ=C) (hc : IsUnit C.det) :
    A*C+C*Aᵀ+Q=0 ↔ ∃ J : Matrix (Fin d) (Fin d) ℝ, Jᵀ = -J ∧ A = (J-(1/2:ℝ) • Q)*C⁻¹ := by
  constructor
  · intro h
    refine ⟨A*C+(1/2:ℝ) • Q,?_,?_⟩
    · rw [Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_smul,hC,hQ]
      have half : (1/2:ℝ) • Q+(1/2:ℝ) • Q=Q := by rw [← add_smul];norm_num
      linear_combination (norm := abel) h + half
    · rw [add_sub_cancel_right,Matrix.mul_nonsing_inv_cancel_right _ _ hc]
  · rintro ⟨J,hJ,hA⟩
    have h : A*C = J-(1/2:ℝ) • Q := by rw [hA,Matrix.nonsing_inv_mul_cancel_right _ _ hc]
    have h' := congrArg Matrix.transpose h
    simp only [Matrix.transpose_mul,Matrix.transpose_sub,Matrix.transpose_smul,hC,hQ,hJ] at h'
    rw [h,h']
    have half : (1/2:ℝ) • Q+(1/2:ℝ) • Q=Q := by rw [← add_smul];norm_num
    linear_combination (norm := abel) -half
end

section
variable {d : ℕ}

theorem stable_exists (A Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q.PosSemidef)
    (hs : Tendsto (flow A) atTop (𝓝 0)) :
    ∃ C : Matrix (Fin d) (Fin d) ℝ, C.PosSemidef ∧ A*C+C*Aᵀ+Q=0 ∧
      Tendsto (noiseCov A Q) atTop (𝓝 C) ∧
      (∀ D, A*D+D*Aᵀ+Q=0 → D=C) := by
  let L := (ContinuousLinearMap.mul ℝ (Matrix (Fin d) (Fin d) ℝ) A +
    (ContinuousLinearMap.mul ℝ (Matrix (Fin d) (Fin d) ℝ)).flip Aᵀ).toLinearMap
  have e (X : Matrix (Fin d) (Fin d) ℝ) : L X=A*X+X*Aᵀ := rfl
  have inj : Function.Injective L := by
    intro X Y h
    apply stationary_unique A (-(L X)) X Y hs
    · rw [← e];abel
    · rw [← e,h];abel
  obtain ⟨C,h⟩ := LinearMap.surjective_of_injective inj (-Q)
  have eq : A*C+C*Aᵀ+Q=0 := by rw [← e,h,neg_add_cancel]
  have ctr : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ => Mᵀ) := continuous_id.matrix_transpose
  have ht : Tendsto (flow Aᵀ) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Matrix.transpose_zero,flow_transpose] using (ctr.tendsto 0).comp hs
  have hz : Tendsto (transported A C) atTop (𝓝 0) := by
    have v := (hs.mul_const C).mul ht
    rw [zero_mul,mul_zero] at v;exact v
  have hc : Tendsto (noiseCov A Q) atTop (𝓝 C) := by
    have v := (tendsto_const_nhds (x:=C) (f:=atTop (α:=ℝ))).sub hz
    rw [sub_zero] at v
    refine v.congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht'
    have v := (stationary_iff A Q C).2 eq t ht'
    unfold covariance at v; change C-transported A C t=noiseCov A Q t; linear_combination (norm := abel) -v
  refine ⟨C,?_,eq,hc,fun D hd => stationary_unique A Q D C hs hd eq⟩
  have hp : ∀ᶠ t in atTop, (noiseCov A Q t).PosSemidef :=
    (eventually_ge_atTop (0:ℝ)).mono fun _ ht => noise_psd A Q hQ ht
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr;constructor
  · rw [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial];ext i j
    exact tendsto_nhds_unique (((entryL j i).continuous.tendsto C).comp hc)
      ((((entryL i j).continuous.tendsto C).comp hc).congr' (hp.mono fun _ ht => (ht.isHermitian.apply i j).symm))
  · intro x;rw [← quad_apply]
    exact ge_of_tendsto (((quadraticL x).continuous.tendsto C).comp hc)
      (hp.mono fun t ht => by change 0 ≤ quadraticL x (noiseCov A Q t);rw [quad_apply];exact ht.dotProduct_mulVec_nonneg x)
end

section
theorem full :
    ∀ {d : ℕ} (A Q : Matrix (Fin d) (Fin d) ℝ), Q.PosSemidef →
    (∀ (x : Fin d → ℝ) (i : Fin d),
      HasDerivWithinAt (fun t => action A Q t x (fun y => y i)) ((A *ᵥ x) i) (Ici 0) 0) ∧
    (∀ (x : Fin d → ℝ) (i j : Fin d),
      HasDerivWithinAt (fun t => action A Q t x (fun y => y i*y j))
        (Q i j+(A *ᵥ x) i*x j + x i*(A *ᵥ x) j) (Ici 0) 0) ∧
    (∀ (x : Fin d → ℝ) (ξ : EuclideanSpace ℝ (Fin d)),
      HasDerivWithinAt (fun t => charFun (transition A Q t x) ξ)
        (Complex.exp ((ξ.ofLp ⬝ᵥ x : ℝ)*Complex.I) *
          ((ξ.ofLp ⬝ᵥ (A *ᵥ x):ℝ)*Complex.I - (ξ.ofLp ⬝ᵥ (Q *ᵥ ξ.ofLp):ℝ)/2)) (Ici 0) 0) ∧
    (∀ (C : Matrix (Fin d) (Fin d) ℝ), C.PosSemidef →
      (∀ t ≥ (0:ℝ), ∀ i j : Fin d,
        (∫ x : EuclideanSpace ℝ (Fin d), action A Q t x.ofLp (fun y => y i*y j) ∂multivariateGaussian 0 C)
          = covariance A Q C t i j) ∧
      covariance A Q C 0=C ∧
      (∀ t, HasDerivAt (covariance A Q C) (A*covariance A Q C t+covariance A Q C t*Aᵀ+Q) t) ∧
      (∀ t s, covariance A Q C (t+s)=covariance A Q (covariance A Q C s) t) ∧
      ((∀ t ≥ (0:ℝ), covariance A Q C t=C) ↔ A*C+C*Aᵀ+Q=0) ∧
      (IsUnit C.det → ((A*C+C*Aᵀ+Q=0 ↔ C⁻¹*A+Aᵀ*C⁻¹+C⁻¹*Q*C⁻¹=0) ∧
        (A*C+C*Aᵀ+Q=0 ↔ ∃ J : Matrix (Fin d) (Fin d) ℝ, Jᵀ = -J ∧ A = (J-(1/2:ℝ) • Q)*C⁻¹))) ∧
      (∀ t ≥ (0:ℝ), ∀ i j : Fin d,
        (∫ x : EuclideanSpace ℝ (Fin d), x j * action A Q t x.ofLp (fun y => y i) ∂multivariateGaussian 0 C)
          = lag A C t i j) ∧
      (A*C+C*Aᵀ+Q=0 → IsUnit Q.det → ∀ t : ℝ, t≠0 →
        Q⁻¹*(deriv (lag A C) t-A*lag A C t) = flux A t)) ∧
    (Tendsto (flow A) atTop (𝓝 0) →
      (∃ C : Matrix (Fin d) (Fin d) ℝ, C.PosSemidef ∧ A*C+C*Aᵀ+Q=0 ∧
        Tendsto (noiseCov A Q) atTop (𝓝 C) ∧ (∀ D, A*D+D*Aᵀ+Q=0 → D=C)) ∧
      (IntegrableOn (transported A Q) (Ioi (0:ℝ)) →
        A*infiniteCov A Q+infiniteCov A Q*Aᵀ+Q=0)) ∧
    (∀ R ≥ (0:ℝ), ∀ φ ψ : ℝ → ℝ, (∀ t, HasDerivAt φ (ψ t) t) → Continuous ψ → φ (-R)=0 →
      (∫ t in -R..R, ψ t • flux A t - φ t • (Aᵀ * flux A t)) = φ 0 • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  intro d A Q hQ
  refine ⟨generator_linear A Q,generator_quadratic A Q hQ,generator_symbol A Q hQ,?_,?_,green_identity A⟩
  · intro C hC
    refine ⟨fun t ht i j => propagated_covariance A Q C hQ hC ht i j,cov_zero A Q C,
      covariance_lyapunov A Q C,cov_add A Q C,stationary_iff A Q C,?_,fun t ht i j => lag_joint A Q C hC ht i j,
      fun he hu t ht => flux_eq A Q C hu he ht⟩
    intro hc
    have hQT : Qᵀ=Q := by simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian
    have hCT : Cᵀ=C := by simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using hC.isHermitian
    exact ⟨precision_iff A Q C hc,drift_freedom A Q C hQT hCT hc⟩
  · intro hs; exact ⟨stable_exists A Q hQ hs,stationary_integral A Q hs⟩
end

end OMA.S_mo_307613

theorem OMA.solution : type_of% @OMA.S_mo_307613.main := by
  exact OMA.S_mo_307613.full
