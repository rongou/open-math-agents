import OMAStatements.S_mo_423056

noncomputable section
open Set Filter MeasureTheory FourierTransform
open scoped Topology FourierTransform SchwartzMap ContDiff ComplexConjugate InnerProductSpace
namespace OMA.S_mo_423056

theorem step_ae (c : ℂ) : step c =ᵐ[volume] (Ioi (0:ℝ)).indicator (fun _ => (1:ℂ)) := by
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx
  by_cases hp : 0<x <;> simp [step,hx,hp,Set.indicator_apply]

theorem pair_power (c : ℂ) (n : ℕ) (hn : 0<n) (φ : ℝ → ℂ) :
    (∫ x, step c x ^ n * φ x) = ∫ x in Ioi (0:ℝ), φ x := by
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [step_ae c] with x hx
  rw [hx]
  by_cases hp : 0<x <;> simp [Set.indicator_apply,hp,zero_pow hn.ne']

theorem step_deriv (c : ℂ) (φ : ℝ → ℂ) (hs : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    -(∫ x, step c x * deriv φ x) = φ 0 := by
  have h := pair_power c 1 (by decide) (deriv φ)
  simp only [pow_one] at h
  rw [h,HasCompactSupport.integral_Ioi_deriv_eq hs hc,neg_neg]

theorem inv_not_integrable (b : ℝ) (hb : 0 < b) :
    ¬ IntegrableOn (fun x : ℝ => x⁻¹) (Ioo 0 b) := by
  have h := intervalIntegral.integrableOn_Ioo_rpow_iff (s := -1) hb
  simpa [Real.rpow_neg_one] using h

theorem idempotent_deriv {A : Type*} [CommRing A] (D : A →+ A)
    (leibniz : ∀ a b, D (a*b) = D a*b + a*D b)
    (H : A) (h : H*H=H) : D H=0 := by
  have aux := leibniz H H
  rw [h] at aux
  have annih : H*D H=0 := by linear_combination (norm := ring_nf) -H*aux - (2*D H)*h
  rw [mul_comm (D H),annih,zero_add] at aux
  exact aux

abbrev R2 := Lp ℂ 2 (volume : Measure ℝ)

theorem integral_swap {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ x, 𝓕 f x * g x) = ∫ x, f x * 𝓕 g x := by
  simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner hf hg

theorem transform_agrees {f : ℝ → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2) :
    (⇑(𝓕 hf₂.toLp : R2)) =ᵐ[volume] (𝓕 f) := by
  have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp (𝓕 hf₂.toLp : R2)).locallyIntegrable (by norm_num)) hc.locallyIntegrable
  intro g hdiff hs
  have hgs : HasCompactSupport (Complex.ofRealCLM ∘ g) := hs.comp_left rfl
  have hgd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := Complex.ofRealCLM.contDiff.comp hdiff
  let φ := hgs.toSchwartzMap hgd
  have he := congrArg (fun T : TemperedDistribution ℝ ℂ => T φ) (Lp.fourier_toTemperedDistribution_eq hf₂.toLp)
  change Lp.toTemperedDistribution hf₂.toLp (𝓕 φ) = Lp.toTemperedDistribution (𝓕 hf₂.toLp) φ at he
  simp only [Lp.toTemperedDistribution_apply,smul_eq_mul] at he
  calc
    _ = ∫ x, φ x * (𝓕 hf₂.toLp : R2) x := by simp [φ,Complex.real_smul]
    _ = ∫ x, (𝓕 φ) x * (hf₂.toLp : R2) x := he.symm
    _ = ∫ x, (𝓕 (φ : ℝ → ℂ)) x * f x := by
      apply integral_congr_ae; filter_upwards [hf₂.coeFn_toLp] with x hx
      rw [hx]; rfl
    _ = ∫ x, φ x * 𝓕 f x := integral_swap φ.integrable hf
    _ = _ := by simp [φ,Complex.real_smul]

def phase (k x : ℝ) := Complex.exp (((-2 * Real.pi * x * k:ℝ):ℂ) * Complex.I)

theorem ft_phase (f : ℝ → ℂ) (k : ℝ) : 𝓕 f k = ∫ x, phase k x * f x :=
  Real.fourier_real_eq_integral_exp_smul f k

theorem phase_norm (k x : ℝ) : ‖phase k x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem conjugate_phase (k t x : ℝ) : conj (phase (k-t) x) = phase t x * conj (phase k x) := by
  simp only [phase,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,← Complex.exp_add]
  congr 1; push_cast; ring

theorem product_fourier {f : ℝ → ℂ} (hf : Integrable f) (h₂ : MemLp f 2) (k : ℝ) :
    Integrable (fun t => 𝓕 f t * 𝓕 f (k-t)) ∧
      (∫ t, 𝓕 f t * 𝓕 f (k-t)) = 𝓕 (fun x => f x ^ 2) k := by
  let g := fun x => conj (phase k x * f x)
  have hm : AEStronglyMeasurable g := by
    exact Complex.continuous_conj.comp_aestronglyMeasurable
      ((show Continuous (phase k) by unfold phase; fun_prop).aestronglyMeasurable.mul hf.aestronglyMeasurable)
  have hnorm (x : ℝ) : ‖g x‖ = ‖f x‖ := by simp [g,norm_mul,phase_norm]
  have hg : Integrable g := hf.mono hm (Eventually.of_forall fun x => (hnorm x).le)
  have hg₂ : MemLp g 2 := h₂.of_le hm (Eventually.of_forall fun x => (hnorm x).le)
  have hhat (t : ℝ) : 𝓕 g t = conj (𝓕 f (k-t)) := by
    rw [ft_phase,ft_phase,← integral_conj]
    apply integral_congr_ae
    filter_upwards with x
    simp only [g,map_mul,conjugate_phase]; ring
  let F : R2 := h₂.toLp
  let G : R2 := hg₂.toLp
  have ha : (fun t => inner ℂ ((𝓕 G : R2) t) ((𝓕 F : R2) t)) =ᵐ[volume]
      (fun t => 𝓕 f t * 𝓕 f (k-t)) := by
    filter_upwards [transform_agrees hf h₂,transform_agrees hg hg₂] with t h₁ h₂'
    rw [RCLike.inner_apply,show (𝓕 F : R2) t = _ from h₁,
      show (𝓕 G : R2) t = _ from h₂',hhat,Complex.conj_conj]
  refine ⟨(MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (𝓕 G : R2) (𝓕 F : R2)).congr ha,?_⟩
  rw [← integral_congr_ae ha,← MeasureTheory.L2.inner_def,Lp.inner_fourier_eq,MeasureTheory.L2.inner_def,ft_phase]
  apply integral_congr_ae
  filter_upwards [h₂.coeFn_toLp,hg₂.coeFn_toLp] with x h₁ h₂'
  rw [RCLike.inner_apply,show F x = _ from h₁,show G x = _ from h₂']
  simp only [g,Complex.conj_conj]; ring

theorem ft_cut (φ : ℝ → ℂ) (k : ℝ) : 𝓕 (cut φ) k = ∫ x in Ioi (0:ℝ), phase k x * φ x := by
  rw [ft_phase,← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae; filter_upwards with x; by_cases h : 0<x <;> simp [cut,h]

theorem phase_eq (k x : ℝ) : phase k x = Complex.exp ((-scale * k) * (x:ℂ)) := by
  unfold phase scale; congr 1; push_cast; ring

theorem phase_deriv (k x : ℝ) : HasDerivAt (phase k) ((-scale*k)*phase k x) x := by
  have h := (Complex.ofRealCLM.hasDerivAt (x := x))
  have hh := (h.const_mul (-scale*k)).cexp
  rw [show phase k = (fun y : ℝ => Complex.exp ((-scale * k) * (y:ℂ))) from funext (phase_eq k)]
  convert hh using 1 <;> simp [phase_eq] <;> ring

theorem jump_identity (φ : ℝ → ℂ) (hs : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (k : ℝ) :
    scale * k * 𝓕 (cut φ) k = φ 0 + 𝓕 (cut (deriv φ)) k := by
  let F := fun x => phase k x * φ x
  have hd (x : ℝ) : HasDerivAt F
      (phase k x * deriv φ x + (-scale*k)*(phase k x*φ x)) x := by
    rw [show phase k x * deriv φ x + (-scale*k)*(phase k x*φ x) =
      (-scale*k*phase k x)*φ x + phase k x * deriv φ x by ring]
    exact (phase_deriv k x).mul (hs.differentiable one_ne_zero x).hasDerivAt
  have hphase : ContDiff ℝ 1 (phase k) := by
    rw [show phase k = (fun y : ℝ => Complex.exp ((-scale * k) * (y:ℂ))) from funext (phase_eq k)]
    exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  have hcs : ContDiff ℝ 1 F := hphase.mul hs
  have hcp : HasCompactSupport F := hc.mul_left
  have h := HasCompactSupport.integral_Ioi_deriv_eq hcs hcp 0
  simp_rw [(hd _).deriv] at h
  have cp := hphase.continuous
  have ha : Integrable (fun x => phase k x*deriv φ x) :=
    (cp.mul (hs.continuous_deriv le_rfl)).integrable_of_hasCompactSupport hc.deriv.mul_left
  have hb : Integrable F := hcs.continuous.integrable_of_hasCompactSupport hcp
  rw [integral_add ha.integrableOn ((hb.const_mul _).integrableOn),integral_const_mul] at h
  have h0 : F 0 = φ 0 := by simp [F,phase]
  rw [h0] at h
  simp only [ft_cut]
  dsimp only [F] at h
  linear_combination (norm := ring_nf) -h

theorem jump_limit (φ : ℝ → ℂ) (hs : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    Tendsto (fun k : ℝ => scale * k * 𝓕 (cut φ) k) (cocompact ℝ) (𝓝 (φ 0)) := by
  simp_rw [jump_identity φ hs hc]
  simpa using (Real.zero_at_infty_fourier (cut (deriv φ))).const_add (φ 0)

theorem local_convolution (φ : ℝ → ℂ) (hc : Continuous φ) (hs : HasCompactSupport φ) (k : ℝ) :
    Integrable (fun t => 𝓕 (cut φ) t * 𝓕 (cut φ) (k-t)) ∧
    (∫ t, 𝓕 (cut φ) t * 𝓕 (cut φ) (k-t)) = 𝓕 (cut (fun x => φ x ^ 2)) k := by
  have hi : Integrable (cut φ) := (hc.integrable_of_hasCompactSupport hs).indicator measurableSet_Ioi
  have hm : MemLp (cut φ) 2 := (hc.memLp_of_hasCompactSupport hs).indicator measurableSet_Ioi
  have h := product_fourier hi hm k
  have he : (fun x => cut φ x ^ 2) = cut (fun x => φ x ^ 2) := by
    funext x; by_cases hx : 0<x <;> simp [cut,hx]
  rwa [he] at h

theorem full :
    (∀ (c : ℂ) (n : ℕ), 0<n → ∀ φ : ℝ → ℂ,
      (∫ x, step c x ^ n * φ x) = ∫ x in Ioi (0:ℝ), φ x) ∧
    (∀ (φ : ℝ → ℂ), Continuous φ → HasCompactSupport φ → ∀ k : ℝ,
      Integrable (fun t => 𝓕 (cut φ) t * 𝓕 (cut φ) (k-t)) ∧
      (∫ t, 𝓕 (cut φ) t * 𝓕 (cut φ) (k-t)) = 𝓕 (cut (fun x => φ x ^ 2)) k) ∧
    (∀ (φ : ℝ → ℂ), ContDiff ℝ 1 φ → HasCompactSupport φ →
      Tendsto (fun k : ℝ => scale * k * 𝓕 (cut φ) k) (cocompact ℝ) (𝓝 (φ 0))) ∧
    (∀ b : ℝ, 0<b → ¬ IntegrableOn (fun x : ℝ => x⁻¹) (Ioo 0 b)) ∧
    (∀ (c : ℂ) (φ : ℝ → ℂ), ContDiff ℝ 1 φ → HasCompactSupport φ →
      -(∫ x, step c x * deriv φ x) = φ 0) ∧
    (∀ {A : Type} [CommRing A] (D : A →+ A), (∀ a b, D (a*b) = D a*b + a*D b) →
      ∀ H : A, H*H=H → D H=0) := by
  exact ⟨pair_power,local_convolution,jump_limit,inv_not_integrable,step_deriv,idempotent_deriv⟩

end OMA.S_mo_423056

theorem OMA.solution : type_of% @OMA.S_mo_423056.main := by
  exact OMA.S_mo_423056.full
