import OMAStatements.S_mo_423659

/-!
# Disjoint smooth translates obstruct an operator Fourier transform

Ken Wong asks whether every operator family with square-integrable scalar
matrix elements has a representing family for their Plancherel transforms.
Willie Wong's comments on https://mathoverflow.net/questions/423659 identify
representation as the issue and explain why a stronger Bochner setting helps.
Here bounded rank-one operators with a common everywhere-defined domain provide
a counterexample. Translation gives the same Fourier magnitude in every basis
coordinate, which is incompatible with square-summability.
-/

section
open MeasureTheory Set Real FourierTransform
open scoped SchwartzMap ContDiff ENNReal
namespace FelixOp
open OMA.S_mo_423659
noncomputable section

def bump : ContDiffBump (1/2:ℝ) := ⟨1/8,1/4,by norm_num,by norm_num⟩
def atom (j : ℤ) (t : ℝ) : ℂ := (bump (t-j) : ℂ)
lemma atom_zero (j : ℤ) (t : ℝ) (hj : ⌊t⌋≠j) : atom j t = 0 := by
  have h := mt Int.floor_eq_iff.mpr hj
  push Not at h
  unfold atom
  rw [bump.zero_of_le_dist]
  · simp
  · change 1/4 ≤ dist (t-j) (1/2)
    rw [Real.dist_eq]
    by_cases ha : (j:ℝ)≤t
    · exact (by linarith [h ha] : 1/4 ≤ t-j-1/2).trans (le_abs_self _)
    · exact (by linarith : 1/4 ≤ -(t-j-1/2)).trans (neg_le_abs _)
lemma atom_norm_le (j : ℤ) (t : ℝ) : ‖atom j t‖ ≤ 1 := by
  simpa [atom,abs_of_nonneg bump.nonneg] using (bump.le_one (x:=t-j))
def wave (j : ℤ) : 𝓢(ℝ,ℂ) := by
  apply HasCompactSupport.toSchwartzMap (f:=atom j)
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(j:ℝ)) (b:=(j:ℝ)+1))
    intro t ht
    have h : ⌊t⌋=j := by by_contra hh; exact ht (atom_zero j t hh)
    obtain ⟨h1,h2⟩ := Int.floor_eq_iff.mp h
    exact ⟨h1,h2.le⟩
  · exact Complex.ofRealCLM.contDiff.comp (bump.contDiff.comp (contDiff_id.sub contDiff_const))

def basis (j : ℤ) : H := lp.single 2 j 1
def ops (t : ℝ) : H →L[ℂ] H :=
  atom ⌊t⌋ t • (lp.singleContinuousLinearMap ℂ (fun _ : ℤ => ℂ) 2 ⌊t⌋).comp
    (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 0)
lemma scalar (t : ℝ) (u v : H) :
    inner ℂ v (ops t u) = atom ⌊t⌋ t * (u 0 * (starRingEnd ℂ) (v ⌊t⌋)) := by
  change inner ℂ v (atom ⌊t⌋ t • lp.single 2 ⌊t⌋ (u 0)) = _
  rw [inner_smul_right,lp.inner_single_right,RCLike.inner_apply]

lemma coef (j : ℤ) (t : ℝ) :
    inner ℂ (basis j) (ops t (basis 0)) = wave j t := by
  change _ = atom j t
  rw [scalar]
  by_cases hj : ⌊t⌋=j
  · rw [hj]; simp [basis]
  · rw [atom_zero j t hj]; simp [basis,Pi.single_eq_of_ne hj]

lemma weak_L2 (u v : H) : MemLp (fun t => inner ℂ v (ops t u)) 2 volume := by
  let f := fun t => inner ℂ v (ops t u)
  have hm : Measurable f := by
    dsimp [f]; simp_rw [scalar,atom]
    have hv := (measurable_of_countable (f:=fun j : ℤ => (starRingEnd ℂ) (v j))).comp (Int.measurable_floor (R:=ℝ))
    have hj := (measurable_of_countable (f:=fun j : ℤ => (j:ℝ))).comp (Int.measurable_floor (R:=ℝ))
    exact (Complex.measurable_ofReal.comp (bump.continuous.measurable.comp (measurable_id.sub hj))).mul
      (measurable_const.mul hv)
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  let S := fun j : ℤ => Ico (j:ℝ) ((j:ℝ)+1)
  let M := fun j : ℤ => ‖u 0‖^2 * ‖v j‖^2
  have hs : (⋃ j, S j) = univ := by
    ext t; simp only [mem_iUnion,mem_univ,iff_true]; exact ⟨⌊t⌋,Int.floor_le _,Int.lt_floor_add_one _⟩
  have hbound (j : ℤ) (t : ℝ) (ht : t ∈ S j) : ‖f t‖^2 ≤ M j := by
    rw [show f t = _ from scalar t u v, Int.floor_eq_iff.mpr ht,norm_mul,norm_mul,RCLike.norm_conj]
    dsimp [M]
    calc
      _ ≤ (1*(‖u 0‖*‖v j‖))^2 := by gcongr; exact atom_norm_le j t
      _ = _ := by ring
  have hmi (j : ℤ) : IntegrableOn (fun _ : ℝ => M j) (S j) := by
    exact integrableOn_const (by simp [S,Real.volume_Ico])
  have hfi (j : ℤ) : IntegrableOn (fun t => ‖f t‖^2) (S j) := by
    apply (hmi j).mono' (hm.norm.pow_const 2).aestronglyMeasurable
    apply (ae_restrict_mem measurableSet_Ico).mono
    intro t ht
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (‖f t‖))] using hbound j t ht
  have hsum : Summable M := by
    have h := v.2.summable (show 0<(2:ℝ≥0∞).toReal by norm_num)
    simpa [M] using h.mul_left (‖u 0‖^2)
  have hsum' : Summable (fun j : ℤ => ∫ t in S j, ‖‖f t‖^2‖) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) _ hsum
    intro j
    simp only [Real.norm_eq_abs, abs_sq]
    calc
      _ ≤ ∫ _ in S j, M j := setIntegral_mono_on (hfi j) (hmi j) measurableSet_Ico (hbound j)
      _ = _ := by simp [S,Real.volume_real_Ico]
  simpa [hs] using integrableOn_iUnion_of_summable_integral_norm hfi hsum'
end
end FelixOp
end

section
open MeasureTheory Set Real FourierTransform
open scoped SchwartzMap ContDiff ENNReal
namespace FelixOp
open OMA.S_mo_423659
noncomputable section

def osc (r : ℝ) := Complex.exp ((r:ℂ)*Complex.I)
lemma osc_add (p q : ℝ) : osc (p+q)=osc p*osc q := by simp [osc,add_mul,Complex.exp_add]
lemma osc_norm (p : ℝ) : ‖osc p‖=1 := by simp [osc,Complex.norm_exp]

lemma transform_norm (j : ℤ) (k : ℝ) : ‖(𝓕 (wave j)) k‖ = ‖(𝓕 (wave 0)) k‖ := by
  have hshift : (𝓕 (wave j)) k = osc (-2*π*j*k)*(𝓕 (wave 0)) k := by
    rw [SchwartzMap.fourier_coe,SchwartzMap.fourier_coe,
      Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul,
      ←integral_const_mul]
    change (∫ x:ℝ, osc (-2*π*x*k) * atom j x) =
      ∫ x:ℝ, osc (-2*π*j*k) * (osc (-2*π*x*k)*atom 0 x)
    rw [← integral_add_right_eq_self (fun x:ℝ => osc (-2*π*x*k)*atom j x) (j:ℝ)]
    apply integral_congr_ae
    filter_upwards with x
    rw [show -2*π*(x+j)*k=(-2*π*j*k)+(-2*π*x*k) by ring,osc_add]
    simp [atom, mul_assoc]
  rw [hshift,norm_mul,osc_norm,one_mul]

lemma scalarLp_basis (j : ℤ) :
    (weak_L2 (basis 0) (basis j)).toLp _ = (wave j).toLp 2 := by
  apply Lp.ext
  filter_upwards [(weak_L2 (basis 0) (basis j)).coeFn_toLp, (wave j).coeFn_toLp 2 volume] with t ht hs
  exact ht.trans ((coef j t).trans hs.symm)

lemma no_rep : ¬∃ S : ℝ → H →ₗ[ℂ] H, ∀ u v : H,
      (fun k => inner ℂ v (S k u)) =ᵐ[volume]
        (𝓕 ((weak_L2 u v).toLp (fun t => inner ℂ v (ops t u))) : Lp ℂ 2 (volume : Measure ℝ)) := by
  rintro ⟨S, hS⟩
  have hco (j : ℤ) : ∀ᵐ k : ℝ, (S k (basis 0)) j = (𝓕 (wave j)) k := by
    have h := hS (basis 0) (basis j)
    rw [scalarLp_basis,SchwartzMap.toLp_fourier_eq] at h
    have h' := h.trans ((𝓕 (wave j)).coeFn_toLp 2 volume)
    filter_upwards [h'] with k hk
    simpa [basis,lp.inner_single_left,RCLike.inner_apply] using hk
  have hz : (fun k : ℝ => (𝓕 (wave 0)) k) =ᵐ[volume] (fun _=>0) := by
    filter_upwards [ae_all_iff.mpr hco] with k hk
    let v := S k (basis 0)
    have hs : Summable (fun j : ℤ => ‖v j‖^2) := by
      simpa using v.2.summable (show 0<(2:ℝ≥0∞).toReal by norm_num)
    have he (j : ℤ) : ‖v j‖ = ‖(𝓕 (wave 0)) k‖ :=
      (congrArg norm (hk j)).trans (transform_norm j k)
    simp_rw [he] at hs
    have h := (summable_const_iff _).1 hs
    simpa using h
  have heq := (((𝓕 (wave 0)).continuous).ae_eq_iff_eq volume continuous_const).mp hz
  have he : (𝓕 (wave 0) : 𝓢(ℝ,ℂ)) = 0 := by ext k; exact congrFun heq k
  have h := congrArg (fun x : 𝓢(ℝ,ℂ) => (𝓕⁻ x : 𝓢(ℝ,ℂ))) he
  have h0 : wave 0 = 0 := by simpa using h
  have hv := congrArg (fun f : 𝓢(ℝ,ℂ) => f (1/2)) h0
  change (bump ((1/2:ℝ)-(0:ℤ)) : ℂ) = 0 at hv
  have hb : bump (1/2)=1 := bump.one_of_mem_closedBall (by simp [bump])
  simp only [Int.cast_zero,sub_zero,hb,Complex.ofReal_one] at hv
  exact one_ne_zero hv

end
end FelixOp
theorem OMA.solution : type_of% @OMA.S_mo_423659.main :=
  ⟨FelixOp.ops,FelixOp.weak_L2,FelixOp.no_rep⟩
end
