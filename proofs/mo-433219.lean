import OMAStatements.S_mo_433219

noncomputable section

namespace GreenPointwise

open OMA.S_mo_433219 Set Real Polynomial MeasureTheory ComplexConjugate
open scoped FourierTransform Convolution ContDiff

def bump : ContDiffBump (0:ℝ) := ⟨1/3,1/2,by norm_num,by norm_num⟩

def smoothCut : ℝ → ℝ := (bump : ℝ → ℝ) ⋆[ContinuousLinearMap.mul ℝ ℝ] (bump : ℝ → ℝ)

lemma bumpSupport {x : ℝ} : bump x ≠ 0 ↔ |x| < 1/2 := by
  change x ∈ Function.support (bump : ℝ → ℝ) ↔ _
  rw [bump.support_eq]
  simp [Metric.mem_ball,Real.dist_eq,bump]

lemma smoothCut_formula (x : ℝ) : smoothCut x = ∫ y, bump y * bump (x-y) := rfl

lemma fourier_bump_real (ξ : ℝ) :
    conj (𝓕 (fun x : ℝ => (bump x:ℂ)) ξ) = 𝓕 (fun x : ℝ => (bump x:ℂ)) ξ := by
  rw [Real.fourier_real_eq_integral_exp_smul,← integral_conj]
  let g := fun v : ℝ => Complex.exp (((-2*Real.pi*v*ξ:ℝ):ℂ)*Complex.I) * (bump v:ℂ)
  change (∫ v, conj (g v)) = ∫ v, g v
  rw [← integral_neg_eq_self (μ := volume) g]
  apply integral_congr_ae
  filter_upwards with v
  simp [g,← Complex.exp_conj,bump.neg,map_ofNat]

lemma cutoff_ok : Cutoff smoothCut := by
  have hc : ContDiff ℝ ∞ smoothCut := bump.hasCompactSupport.contDiff_convolution_left _
    bump.contDiff bump.continuous.locallyIntegrable
  refine ⟨hc,fun x => integral_nonneg (fun y => mul_nonneg bump.nonneg bump.nonneg),?_,?_,?_,?_⟩
  · intro x
    rw [smoothCut_formula,smoothCut_formula,← integral_neg_eq_self (μ := volume)
      (fun y => bump y * bump (x-y))]
    apply integral_congr_ae
    filter_upwards with y
    rw [bump.neg,show -x-y = -(x- -y) by ring,bump.neg]
  · intro x hx
    rw [smoothCut_formula]
    apply integral_eq_zero_of_ae
    filter_upwards with y
    change bump y * bump (x-y) = 0
    by_contra hn
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
    have ha' := bumpSupport.mp ha
    have hb' := bumpSupport.mp hb
    have ht := abs_add_le y (x-y)
    rw [show y+(x-y)=x by ring] at ht
    linarith
  · intro x hx
    rw [smoothCut_formula]
    let f := fun y : ℝ => bump y * bump (x-y)
    have hf : Continuous f := bump.continuous.mul (bump.continuous.comp (continuous_const.sub continuous_id))
    have hs : HasCompactSupport f := bump.hasCompactSupport.mul_right
    apply integral_pos_of_integrable_nonneg_nonzero hf (hf.integrable_of_hasCompactSupport hs)
      (fun y => mul_nonneg bump.nonneg bump.nonneg) (x := x/2)
    have hn : bump (x/2) ≠ 0 := bumpSupport.mpr (by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)
    dsimp [f]
    rw [show x-x/2=x/2 by ring]
    exact mul_ne_zero hn hn
  · intro ξ
    let f := fun x : ℝ => (bump x:ℂ)
    have fi : Integrable f := bump.integrable.ofReal
    have eqc : (fun x : ℝ => (smoothCut x:ℂ)) = f ⋆[ContinuousLinearMap.mul ℂ ℂ] f := by
      funext x
      rw [smoothCut_formula,← integral_complex_ofReal (f := fun y => bump y * bump (x-y))]
      simp [convolution,f,Complex.ofReal_mul]
    have hf : conj (𝓕 f ξ) = 𝓕 f ξ := fourier_bump_real ξ
    refine ⟨‖𝓕 f ξ‖^2,sq_nonneg _,?_⟩
    rw [eqc,Real.fourier_mul_convolution_eq fi fi,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,hf]

lemma polynomial_ne {ψ : ℝ → ℝ} (hp : 0 < ψ 0) {N : ℕ} (hN : 0 < N) :
    fourierPoly ψ (N:ℝ) ≠ 0 := by
  have key : (fourierPoly ψ (N:ℝ)).coeff N = (ψ 0:ℂ) := by
    simp [fourierPoly,finsetSum_coeff,coeff_monomial,Finset.sum_ite_eq',show N < 2*N+1 by omega]
  intro h
  rw [h,coeff_zero] at key
  exact hp.ne' (by exact_mod_cast key.symm)

lemma degree_bound (ψ : ℝ → ℝ) (N : ℕ) : (fourierPoly ψ N).natDegree ≤ 2*N := by
  unfold fourierPoly
  rw [Nat.ceil_natCast]
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_range] at hj
  simp [coeff_monomial,show j ≠ i by omega]

lemma bad_frequency {ψ : ℝ → ℝ} (hp : 0 < ψ 0) {N p : ℕ} (hN : 0 < N)
    (hpN : 12*(N+1) ≤ p) : ∃ n : ℕ, n < p ∧
      Real.cos (2*Real.pi*n/p) ≤ 0 ∧ kernel ψ N p n ≠ 0 := by
  let n := fun j : Fin (2*N+1) => p/3 + j.val
  have fourpos : ∀ j, p ≤ 4*n j := by intro j; dsimp [n]; omega
  have fourle : ∀ j, 4*n j ≤ 3*p := by intro j; dsimp [n]; have := j.isLt; omega
  have nlt : ∀ j, n j < p := by intro j; have := fourle j; omega
  have pp : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hc (j) : Real.cos (2*Real.pi*n j/p) ≤ 0 := by
    apply Real.cos_nonpos_of_pi_div_two_le_of_le
    · apply (le_div_iff₀ pp).mpr
      have h : (p:ℝ) ≤ 4*(n j:ℝ) := by exact_mod_cast fourpos j
      nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr h)]
    · apply (div_le_iff₀ pp).mpr
      have h : 4*(n j:ℝ) ≤ 3*p := by exact_mod_cast fourle j
      nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr h)]
  by_contra! h
  apply polynomial_ne hp hN
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun j => (circleRoot p)^(n j))
  · intro i j hij
    have eq := (Complex.isPrimitiveRoot_exp p (by omega)).pow_inj (nlt i) (nlt j) hij
    exact Fin.ext (Nat.add_left_cancel eq)
  · intro j
    have hk := h (n j) (nlt j) (hc j)
    simpa [kernel,circleRoot,Complex.exp_ne_zero] using hk
  · simpa using Nat.lt_succ_of_le (degree_bound ψ N)

lemma second_difference {ψ : ℝ → ℝ} (smooth : ContDiff ℝ ∞ ψ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x h : ℝ, |x| ≤ 2 → 0 < h → h ≤ 1 →
      |ψ x - (ψ (x-h) + ψ (x+h))/2| ≤ B*h^2 := by
  have d1 : ContDiff ℝ ∞ (deriv ψ) := (contDiff_infty_iff_deriv.mp smooth).2
  have d2 : ContDiff ℝ ∞ (deriv (deriv ψ)) := (contDiff_infty_iff_deriv.mp d1).2
  have hdiff := smooth.differentiable (by simp)
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image (K := Icc (-3:ℝ) 3) d2.continuous.norm.continuousOn
  refine ⟨|M|,abs_nonneg _,?_⟩
  intro x h hx hh hsmall
  obtain ⟨a,ha,ea⟩ := exists_deriv_eq_slope ψ (show x-h < x by linarith) smooth.continuous.continuousOn hdiff.differentiableOn
  obtain ⟨b,hb,eb⟩ := exists_deriv_eq_slope ψ (show x < x+h by linarith) smooth.continuous.continuousOn hdiff.differentiableOn
  rw [show x-(x-h) = h by ring,eq_div_iff hh.ne'] at ea
  rw [show x+h-x = h by ring,eq_div_iff hh.ne'] at eb
  rw [abs_le] at hx
  have da : a ∈ Icc (-3:ℝ) 3 := ⟨by linarith [ha.1,hx.1],by linarith [ha.2,hx.2]⟩
  have db : b ∈ Icc (-3:ℝ) 3 := ⟨by linarith [hb.1,hx.1],by linarith [hb.2,hx.2]⟩
  have H := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun (x : ℝ) (_ : x ∈ Icc (-3:ℝ) 3) => d1.differentiable (by simp) x)
    (fun x hx => (hM ⟨x,hx,rfl⟩).trans (le_abs_self M)) (convex_Icc ..) da db
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (ha.2.trans hb.1).le)] at H
  rw [abs_le] at H ⊢
  have hh' : b-a ≤ 2*h := by linarith [ha.1,hb.2]
  have hi := mul_le_mul_of_nonneg_left hh' (abs_nonneg M)
  constructor <;> nlinarith [mul_nonneg hh.le (sub_nonneg.mpr H.2),
    mul_nonneg hh.le (sub_nonneg.mpr H.1),mul_nonneg hh.le (sub_nonneg.mpr hi)]

lemma coeff_ok {ψ : ℝ → ℝ} (hψ : Cutoff ψ) : CoefficientBound ψ := by
  rcases hψ with ⟨hs,hn,_,supp,pos,_⟩
  obtain ⟨B,Bpos,hB⟩ := second_difference hs
  obtain ⟨c,hc,hmin⟩ := isCompact_Icc.exists_isMinOn (s := Icc (0:ℝ) (1/4))
    ⟨0,by constructor <;> norm_num⟩ hs.continuous.continuousOn
  have cp : 0 < ψ c := pos c (by rw [abs_of_nonneg hc.1]; linarith [hc.2])
  refine ⟨B/ψ c,div_nonneg Bpos cp.le,?_⟩
  intro N hN k
  let x := (k:ℝ)/N
  let h := 1/N
  have Npos : 0 < N := by linarith
  have hp : 0 < h := one_div_pos.mpr Npos
  have hle : h ≤ 1 := (div_le_iff₀ Npos).mpr (by simpa using hN)
  rw [show ((k:ℝ)-1)/N = x-h by dsimp [x,h]; ring,
    show ((k:ℝ)+1)/N = x+h by dsimp [x,h]; ring]
  change |ψ x - (ψ (x-h)+ψ (x+h))/2| ≤ B/ψ c/N^2* ∑ j ∈ Finset.Icc (-8:ℤ) 8, ψ (x-j/4)
  by_cases hx : |x| ≤ 2
  · let j : ℤ := ⌊4*x⌋
    have lo := Int.floor_le (4*x)
    have hi := Int.lt_floor_add_one (4*x)
    change (j:ℝ) ≤ 4*x at lo
    change 4*x < j+1 at hi
    have hj : j ∈ Finset.Icc (-8:ℤ) 8 := by
      rw [Finset.mem_Icc]
      have hx := abs_le.mp hx
      constructor
      · exact Int.le_floor.mpr (by push_cast; linarith [hx.1])
      · exact Int.floor_le_iff.mpr (by push_cast; linarith [hx.2])
    have H := hmin (show x-j/4 ∈ Icc (0:ℝ) (1/4) by constructor <;> linarith)
    have hsum := Finset.single_le_sum (f := fun j : ℤ => ψ (x-j/4)) (fun j _ => hn _) hj
    calc _ ≤ B*h^2 := hB x h hx hp hle
         _ = B/ψ c/N^2*ψ c := by dsimp [h]; field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left (H.trans hsum) (by positivity)
  · have hx' : 1 < |x| := by linarith
    have left : 1 < |x-h| := by
      have ht := abs_add_le (x-h) h
      rw [sub_add_cancel,abs_of_pos hp] at ht
      linarith
    have right : 1 < |x+h| := by
      have ht := abs_sub (x+h) h
      rw [add_sub_cancel_right,abs_of_pos hp] at ht
      linarith
    rw [supp _ hx',supp _ left,supp _ right]
    simp only [add_zero,zero_div,sub_zero,abs_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hn _)

lemma impossible {ψ : ℝ → ℝ} (hp : 0 < ψ 0) (C : ℝ)
    (H : ∀ (N : ℝ), 1 ≤ N → ∀ (p : ℕ), p.Prime → 2*N < p → ∀ n < p,
      ‖kernel ψ N p n‖ * (1-Real.cos (2*Real.pi*n/p)) ≤ C/N^2*‖kernel ψ N p n‖) : False := by
  obtain ⟨N,hN⟩ := exists_nat_gt (|C|+1)
  have large : (1:ℝ) ≤ N := by linarith [abs_nonneg C]
  have Np : 0 < N := by exact_mod_cast (show (0:ℝ) < N by linarith)
  obtain ⟨p,hpN,prime⟩ := Nat.exists_infinite_primes (12*(N+1))
  obtain ⟨n,hn,hcos,hker⟩ := bad_frequency hp Np hpN
  have Hp : 2*(N:ℝ) < p := by exact_mod_cast (show 2*N < p by omega)
  have hit := H N large p prime Hp n hn
  rw [mul_comm _ (1-_),mul_le_mul_iff_left₀ (norm_pos_iff.mpr hker)] at hit
  have lt : C/(N:ℝ)^2 < 1 := (div_lt_iff₀ (by positivity)).mpr (by nlinarith [le_abs_self C])
  linarith

end GreenPointwise

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433219.main) := by
  intro h
  have hc := GreenPointwise.cutoff_ok
  obtain ⟨C,_,bound⟩ := h _ hc (GreenPointwise.coeff_ok hc)
  exact GreenPointwise.impossible (hc.2.2.2.2.1 0 (by norm_num)) C bound
