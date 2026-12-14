import OMAStatements.S_mo_155074

/-!
A compact plateau cutoff is one on its inner ball. Vanishing of its localized
distribution excludes the support there. Conversely, a compact test disjoint
from the support pairs to zero by a finite cover and successive smooth cutoffs.
This yields sharp inner radii and their exact supremum. Fourier inversion
turns the cutoff into convolution using only real frequency variables.

Expanding frequency cutoffs converge in every Schwartz seminorm, giving an
ordinary integral limit even without a growth bound on the given function.
For polynomially bounded data, Fubini gives a continuous scalar response
whose vanishing can be checked on any dense set.
-/
noncomputable section
open scoped SchwartzMap FourierTransform ENNReal Topology
open Set Metric Function Distribution FourierTransform MeasureTheory Filter

namespace OMA.S_mo_155074

/-- Test the given frequency distribution against the inverse transform of
a spatial test multiplied by a chosen smooth plateau cutoff. -/
def silent {n : ℕ} (F : 𝓢'(Space n, ℂ)) {x : Space n} (b : ContDiffBump x) : Prop :=
  ∀ ψ : 𝓢(Space n, ℂ), F (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (fun y ↦ (b y : ℂ)) ψ)) = 0

theorem silent_iff {n : ℕ} {x : Space n} (b : ContDiffBump x) (T : 𝓢'(Space n, ℂ)) :
    silent (𝓕 T) b ↔ ∀ ψ : 𝓢(Space n, ℂ), T (SchwartzMap.smulLeftCLM ℂ (fun y ↦ (b y : ℂ)) ψ) = 0 := by
  simp only [silent,TemperedDistribution.fourier_apply, fourier_fourierInv_eq]

theorem weight_growth {n : ℕ} {x : Space n} (b : ContDiffBump x) :
    (fun y ↦ (b y : ℂ)).HasTemperateGrowth :=
  (b.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)).hasTemperateGrowth
    (Complex.ofRealCLM.contDiff.comp b.contDiff)

theorem silent_of_vanishing {n : ℕ} {x : Space n} (b : ContDiffBump x) {T : 𝓢'(Space n, ℂ)}
    {U : Set (Space n)} (h : IsVanishingOn T U) (hb : closedBall x b.rOut ⊆ U) : silent (𝓕 T) b := by
  rw [silent_iff]
  intro ψ
  apply h
  rw [SchwartzMap.smulLeftCLM_apply (weight_growth b)]
  refine (tsupport_smul_subset_left _ _).trans ?_
  exact (tsupport_comp_subset (show Complex.ofReal 0 = 0 by simp) b).trans (b.tsupport_eq ▸ hb)

theorem vanishing_of_silent {n : ℕ} {x : Space n} (b : ContDiffBump x) {T : 𝓢'(Space n, ℂ)}
    (h : silent (𝓕 T) b) : IsVanishingOn T (ball x b.rIn) := by
  intro ψ hψ
  have eq : SchwartzMap.smulLeftCLM ℂ (fun y ↦ (b y : ℂ)) ψ = ψ := by
    ext y
    rw [SchwartzMap.smulLeftCLM_apply_apply (weight_growth b)]
    by_cases hy : y ∈ tsupport ψ
    · rw [b.one_of_mem_closedBall (ball_subset_closedBall (hψ hy))]
      simp
    · rw [image_eq_zero_of_notMem_tsupport hy,smul_zero]
  rw [← eq]
  exact ((silent_iff b T).1 h) ψ

theorem support_test {n : ℕ} (T : 𝓢'(Space n, ℂ)) (x : Space n) :
    x ∉ dsupport T ↔ ∃ b : ContDiffBump x, silent (𝓕 T) b := by
  constructor
  · intro hx
    obtain ⟨U,hU,hop,hm⟩ := (notMem_dsupport_iff x).1 hx
    obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.1 (hop.mem_nhds hm)
    let b : ContDiffBump x := ⟨r/4,r/2,by positivity,by linarith⟩
    exact ⟨b,silent_of_vanishing b hU ((closedBall_subset_ball (by dsimp [b]; linarith)).trans hrU)⟩
  · rintro ⟨b,hb⟩
    exact (notMem_dsupport_iff x).2 ⟨_,vanishing_of_silent b hb,isOpen_ball,mem_ball_self b.rIn_pos⟩

theorem finite_cover {n : ℕ} {ι : Type*} (center : ι → Space n)
    (bumps : ∀ i, ContDiffBump (center i)) (T : 𝓢'(Space n, ℂ))
    (h : ∀ i, silent (𝓕 T) (bumps i)) (s : Finset ι) (ψ : 𝓢(Space n, ℂ))
    (cover : ∀ x ∈ tsupport ψ, ∃ i ∈ s, x ∈ ball (center i) (bumps i).rIn) : T ψ = 0 := by
  classical
  induction s using Finset.induction_on generalizing ψ with
  | empty =>
    have hzero : ψ = 0 := by
      ext x
      apply image_eq_zero_of_notMem_tsupport
      intro hx
      obtain ⟨i,hi,_⟩ := cover x hx
      exact Finset.notMem_empty i hi
    rw [hzero,map_zero]
  | @insert i s hi ih =>
    let b := bumps i
    let part := SchwartzMap.smulLeftCLM ℂ (fun y ↦ (b y : ℂ)) ψ
    have hpart : T part = 0 := ((silent_iff b T).1 (h i)) ψ
    have frac (y : Space n) : part y = (b y : ℂ) * ψ y :=
      SchwartzMap.smulLeftCLM_apply_apply (weight_growth b) ψ y
    have hrest : T (ψ - part) = 0 := by
      apply ih
      intro x hx
      have horig : x ∈ tsupport ψ := by
        by_contra hn
        refine (show x ∉ tsupport (ψ - part) from ?_) hx
        rw [notMem_tsupport_iff_eventuallyEq] at hn ⊢
        filter_upwards [hn] with y hy
        change ψ y - part y = 0
        change ψ y = 0 at hy
        simp [frac,hy]
      have hout : x ∉ ball (center i) b.rIn := by
        intro hin
        refine (show x ∉ tsupport (ψ - part) from ?_) hx
        rw [notMem_tsupport_iff_eventuallyEq]
        filter_upwards [b.eventuallyEq_one_of_mem_ball hin] with y hy
        change ψ y - part y = 0
        change b y = 1 at hy
        simp [frac,hy]
      obtain ⟨j,hj,hmem⟩ := cover x horig
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (hout hmem).elim
      · exact ⟨j,hj,hmem⟩
    simpa only [map_sub,hpart,sub_zero] using hrest

/-- A compactly supported test disjoint from the distributional support pairs to zero. -/
theorem zero_on_compact {n : ℕ} (T : 𝓢'(Space n, ℂ)) (ψ : 𝓢(Space n, ℂ))
    (hc : HasCompactSupport ψ) (hs : ∀ x ∈ tsupport ψ, x ∉ dsupport T) : T ψ = 0 := by
  classical
  let I := ↥(tsupport ψ)
  have witness (y : I) := (support_test T y.1).1 (hs y.1 y.2)
  choose b hb using witness
  let V (y : I) := ball y.1 (b y).rIn
  have cov : tsupport ψ ⊆ ⋃ y : I, V y := fun x hx ↦
    mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (b ⟨x,hx⟩).rIn_pos⟩
  obtain ⟨s,hs'⟩ := hc.elim_finite_subcover V (fun _ ↦ isOpen_ball) cov
  apply finite_cover (fun y : I ↦ y.1) b T hb s ψ
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hs' hx)
  obtain ⟨his, hv⟩ := mem_iUnion.mp hi
  exact ⟨i,his,hv⟩

theorem lower_bound {n : ℕ} {T : 𝓢'(Space n, ℂ)} {x : Space n} (b : ContDiffBump x)
    (h : silent (𝓕 T) b) : ENNReal.ofReal b.rIn ≤ infEDist x (dsupport T) := by
  apply le_infEDist.mpr
  intro y hy
  have dis := (vanishing_of_silent b h).disjoint_dsupport isOpen_ball
  have hdist : b.rIn ≤ dist x y := by
    by_contra! hdist
    exact Set.disjoint_left.mp dis (show y ∈ ball x b.rIn by rwa [mem_ball,dist_comm]) hy
  simpa only [edist_dist] using ENNReal.ofReal_le_ofReal hdist

theorem silent_if_radius_lt {n : ℕ} {T : 𝓢'(Space n, ℂ)} {x : Space n} (b : ContDiffBump x)
    (h : ENNReal.ofReal b.rOut < infEDist x (dsupport T)) : silent (𝓕 T) b := by
  rw [silent_iff]
  intro ψ
  let u := SchwartzMap.smulLeftCLM ℂ (fun y ↦ (b y : ℂ)) ψ
  have incl : tsupport u ⊆ closedBall x b.rOut := by
    change tsupport (SchwartzMap.smulLeftCLM ℂ (fun y ↦ (b y : ℂ)) ψ) ⊆ _
    rw [SchwartzMap.smulLeftCLM_apply (weight_growth b)]
    exact (tsupport_smul_subset_left _ _).trans ((tsupport_comp_subset (show Complex.ofReal 0 = 0 by simp) b).trans b.tsupport_eq.subset)
  apply zero_on_compact T u ((isCompact_closedBall x b.rOut).of_isClosed_subset (isClosed_tsupport _) incl)
  intro y hy ys
  have d : dist x y ≤ b.rOut := by simpa only [mem_closedBall,dist_comm x y] using incl hy
  have h' := (infEDist_le_edist_of_mem (x:=x) ys)
  rw [edist_dist] at h'
  exact (not_lt_of_ge (h'.trans (ENNReal.ofReal_le_ofReal d))) h

theorem filter_eq {n : ℕ} {x : Space n} (b : ContDiffBump x) (v : 𝓢(Space n, ℂ)) :
    filtered b v = 𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (fun y ↦ (b y : ℂ)) (𝓕 v)) := by
  apply (fourierCLE ℂ 𝓢(Space n, ℂ)).injective
  change 𝓕 (filtered b v) = 𝓕 (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (fun y ↦ (b y : ℂ)) (𝓕 v)) : 𝓢(Space n, ℂ))
  rw [fourier_fourierInv_eq,filtered,SchwartzMap.fourier_convolution,windowKernel,fourier_fourierInv_eq]
  ext y
  rw [SchwartzMap.smulLeftCLM_apply_apply (weight_growth b)]
  rfl



theorem passes_iff {n : ℕ} (F : 𝓢'(Space n, ℂ)) {x : Space n} (b : ContDiffBump x) :
    passes F b ↔ silent F b := by
  constructor
  · intro h ψ
    simpa only [filter_eq,fourier_fourierInv_eq] using h (𝓕⁻ ψ)
  · intro h v
    simpa only [filter_eq] using h (𝓕 v)

theorem exact_distance {n : ℕ} (T : 𝓢'(Space n, ℂ)) (x : Space n) :
    infEDist x (dsupport T) = ⨆ (b : ContDiffBump x) (_ : passes (𝓕 T) b), ENNReal.ofReal b.rIn := by
  apply le_antisymm _ (iSup_le fun b ↦ iSup_le fun h ↦ lower_bound b ((passes_iff _ b).1 h))
  by_contra! h
  obtain ⟨a,ha,haD⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
  obtain ⟨c,hac,hcD⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 haD
  have ha0 : 0 < a := ENNReal.coe_pos.mp (lt_of_le_of_lt bot_le ha)
  have hac' : (a : ℝ) < (c : ℝ) := by exact_mod_cast hac
  let b : ContDiffBump x := ⟨a,c,by exact_mod_cast ha0,hac'⟩
  have hb : passes (𝓕 T) b := (passes_iff _ b).2 (silent_if_radius_lt b (by simpa [b] using hcD))
  have hl : ENNReal.ofReal b.rIn ≤ ⨆ (c : ContDiffBump x) (_ : passes (𝓕 T) c), ENNReal.ofReal c.rIn :=
    le_iSup_of_le b (le_iSup_of_le hb (le_refl _))
  exact (not_lt_of_ge (by simpa [b] using hl)) ha

theorem weight_nonneg {n : ℕ} (k : ℕ) (z : Space n) : 0 ≤ weight k z := by unfold weight; positivity

theorem weight_add {n : ℕ} (k : ℕ) (x y : Space n) : weight k (x+y) ≤ weight k x * weight k y := by
  unfold weight
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [norm_add_le x y, mul_nonneg (norm_nonneg x) (norm_nonneg y)]

theorem weight_integrable {n : ℕ} (k : ℕ) (v : 𝓢(Space n, ℂ)) :
    Integrable (fun z ↦ weight k z * ‖v z‖) := by
  have hb (x : Space n) : (1+‖x‖)^k ≤ 2^k * (1+‖x‖^k) := by
    by_cases h : ‖x‖ ≤ 1
    · have a : (1+‖x‖)^k ≤ (2:ℝ)^k := pow_le_pow_left₀ (by positivity) (by linarith) _
      exact le_trans a (le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (norm_nonneg x) k]))
    · have a : (1+‖x‖)^k ≤ (2*‖x‖)^k := pow_le_pow_left₀ (by positivity) (by linarith) _
      rw [mul_pow] at a
      exact a.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have H := (v.integrable.norm.add (v.integrable_pow_mul volume k)).const_mul ((2:ℝ)^k)
  apply H.mono' (by apply Continuous.aestronglyMeasurable; unfold weight; fun_prop)
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (weight_nonneg _ _) (norm_nonneg _))]
  change weight k z * ‖v z‖ ≤ (2:ℝ)^k * (‖v z‖ + ‖z‖^k * ‖v z‖)
  simpa only [weight,add_mul,one_mul,mul_assoc] using mul_le_mul_of_nonneg_right (hb z) (norm_nonneg (v z))



theorem response_cont {n : ℕ} {f : Space n → ℂ} (hf : Continuous f) {C : ℝ} {k : ℕ}
    (hC : 0 ≤ C) (hg : ∀ z, ‖f z‖ ≤ C * weight k z) {x : Space n} (b : ContDiffBump x) :
    Continuous (response f b) := by
  apply continuous_iff_continuousAt.2
  intro y
  let M := (2+‖y‖)^k
  apply continuousAt_of_dominated (bound:=fun z ↦ (C*M)*(weight k z * ‖windowKernel b z‖))
  · exact Eventually.of_forall fun v ↦ ((hf.comp (continuous_id.add continuous_const)).mul
      (windowKernel b).continuous).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds y zero_lt_one] with v hv
    apply ae_of_all
    intro z
    have hnorm : ‖v‖ ≤ ‖y‖ + 1 := by
      have hv' : ‖v-y‖ < 1 := by simpa [dist_eq_norm] using (mem_ball.mp hv)
      linarith [norm_sub_norm_le v y]
    have hM : weight k v ≤ M := pow_le_pow_left₀ (by positivity) (by linarith) _
    have hmul := (hg (z+v)).trans (mul_le_mul_of_nonneg_left ((weight_add k z v).trans (mul_le_mul_of_nonneg_left hM (weight_nonneg _ _))) hC)
    rw [norm_mul]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
      _ = _ := by ring
  · exact (weight_integrable k (windowKernel b)).const_mul _
  · exact ae_of_all _ fun z ↦ ((hf.comp (continuous_const.add continuous_id)).mul continuous_const).continuousAt

theorem exchange {n : ℕ} {f : Space n → ℂ} (hf : Continuous f) {C : ℝ} {k : ℕ}
    (hC : 0 ≤ C) (hg : ∀ z, ‖f z‖ ≤ C * weight k z) {x : Space n} (b : ContDiffBump x)
    (v : 𝓢(Space n, ℂ)) :
    (∫ ξ, f ξ * filtered b v ξ) = ∫ η, response f b η * v η := by
  let K := windowKernel b
  let G (p : Space n × Space n) := f (p.1 + p.2) * K p.1 * v p.2
  have hG : Integrable G ((volume : Measure (Space n)).prod volume) := by
    apply (((weight_integrable k K).mul_prod (weight_integrable k v)).const_mul C).mono'
      ((by dsimp [G]; fun_prop : Continuous G).aestronglyMeasurable)
    filter_upwards with p
    simp only [G,norm_mul]
    change ‖f (p.1+p.2)‖ * ‖K p.1‖ * ‖v p.2‖ ≤ C * ((weight k p.1 * ‖K p.1‖) * (weight k p.2 * ‖v p.2‖))
    have h := (hg (p.1+p.2)).trans (mul_le_mul_of_nonneg_left (weight_add k p.1 p.2) hC)
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring
  have orig : Integrable (fun p : Space n × Space n ↦ f p.1 * K p.2 * v (p.1-p.2))
      ((volume : Measure (Space n)).prod volume) := by
    have hh := (measurePreserving_prod_sub_swap (volume : Measure (Space n)) volume).integrable_comp_of_integrable hG
    simpa only [G,Function.comp_def,add_sub_cancel] using hh
  calc
    _ = ∫ ξ, ∫ z, f ξ * K z * v (ξ-z) := by
      congr 1
      funext ξ
      rw [filtered,SchwartzMap.convolution_apply]
      change f ξ * (∫ z, K z * v (ξ-z)) = _
      rw [← integral_const_mul]
      simp only [mul_assoc]
    _ = ∫ z, ∫ ξ, f ξ * K z * v (ξ-z) := integral_integral_swap orig
    _ = ∫ z, ∫ η, G (z,η) := by
      congr 1
      funext z
      have e := integral_add_left_eq_self (μ:=volume) (fun ξ ↦ f ξ * K z * v (ξ-z)) z
      simpa [G] using e.symm
    _ = ∫ η, ∫ z, G (z,η) := integral_integral_swap hG
    _ = _ := by simp only [G,response,K,integral_mul_const]

theorem scalar_iff {n : ℕ} {T : 𝓢'(Space n, ℂ)} {f : Space n → ℂ} (hf : Continuous f)
    {C : ℝ} {k : ℕ} (hC : 0 ≤ C) (hg : ∀ z, ‖f z‖ ≤ C * weight k z)
    (rep : ∀ v : 𝓢(Space n, ℂ), (𝓕 T) v = ∫ ξ, f ξ * v ξ)
    {x : Space n} (b : ContDiffBump x) :
    passes (𝓕 T) b ↔ ∀ η, response f b η = 0 := by
  constructor
  · intro h
    have hc := response_cont hf hC hg b
    have ha : response f b =ᵐ[volume] (fun _ ↦ 0) := by
      apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hc.locallyIntegrable
      intro g hsm hcomp
      let v : 𝓢(Space n, ℂ) := (hcomp.comp_left (g:=Complex.ofReal) (by simp)).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hsm)
      have q := h v
      rw [rep,exchange hf hC hg b v] at q
      change (∫ η, response f b η * (g η : ℂ)) = 0 at q
      simpa only [Complex.real_smul,mul_comm] using q
    exact congrFun (Measure.eq_of_ae_eq ha hc continuous_const)
  · intro hh v
    rw [rep,exchange hf hC hg b v]
    simp [hh]

theorem result :
    ∀ (n : ℕ) (T : 𝓢'(Space n, ℂ)) (x : Space n),
      (x ∉ dsupport T ↔ ∃ b : ContDiffBump x, passes (𝓕 T) b) ∧
      (infEDist x (dsupport T) =
        ⨆ (b : ContDiffBump x) (_ : passes (𝓕 T) b), ENNReal.ofReal b.rIn) ∧
      (∀ (f : Space n → ℂ), Continuous f →
        (∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ z, ‖f z‖ ≤ C * weight k z) →
        (∀ v : 𝓢(Space n, ℂ), (𝓕 T) v = ∫ ξ, f ξ * v ξ) →
        ∀ D : Set (Space n), Dense D →
          (x ∉ dsupport T ↔ ∃ b : ContDiffBump x, ∀ η ∈ D, response f b η = 0) ∧
          (infEDist x (dsupport T) =
            ⨆ (b : ContDiffBump x) (_ : ∀ η ∈ D, response f b η = 0), ENNReal.ofReal b.rIn)) := by
  intro n T x
  have hp : (x ∉ dsupport T ↔ ∃ b : ContDiffBump x, passes (𝓕 T) b) := by
    simpa only [passes_iff] using support_test T x
  refine ⟨hp,exact_distance T x,?_⟩
  rintro f hf ⟨C,k,hC,hg⟩ rep D hd
  have qualify (b : ContDiffBump x) : passes (𝓕 T) b ↔ ∀ η ∈ D, response f b η = 0 := by
    rw [scalar_iff hf hC hg rep]
    refine ⟨fun h η _ ↦ h η,fun h ↦ ?_⟩
    have he : response f b = fun _ ↦ 0 := Continuous.ext_on hd (response_cont hf hC hg b) continuous_const h
    exact congrFun he
  simpa only [qualify] using And.intro hp (exact_distance T x)

theorem scale_le (n j : ℕ) : ‖scale n j‖ ≤ 1 := by
  rw [scale,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by positivity)).trans
    (by rw [mul_one]; exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α:=ℝ) j]))

theorem scale_norm {n j : ℕ} (z : Space n) : ‖scale n j z‖ = ‖z‖ / ((j:ℝ)+1) := by
  simp [scale, norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < (j:ℝ)+1 by positivity),div_eq_mul_inv,mul_comm]

theorem cutoff_smooth {n : ℕ} (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (frequencyCutoff (n:=n) j) :=
  (baseWindow n).contDiff.comp (scale n j).contDiff

theorem cutoff_compact {n : ℕ} (j : ℕ) : HasCompactSupport (frequencyCutoff (n:=n) j) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space n) (2*((j:ℝ)+1)))
  intro z hz
  have h : scale n j z ∈ Function.support (baseWindow n) := hz
  rw [(baseWindow n).support_eq] at h
  change dist (scale n j z) 0 < 2 at h
  rw [dist_zero_right,scale_norm] at h
  simpa only [mem_closedBall,dist_zero_right] using ((div_lt_iff₀ (by positivity : 0 < (j:ℝ)+1)).mp h).le

theorem cutoff_one {n j : ℕ} {z : Space n} (h : ‖z‖ ≤ (j:ℝ)+1) : frequencyCutoff j z = 1 := by
  apply (baseWindow n).one_of_mem_closedBall
  change dist (scale n j z) 0 ≤ 1
  rw [dist_zero_right,scale_norm,div_le_one (by positivity)]
  exact h

def cutTest {n : ℕ} (j : ℕ) (v : 𝓢(Space n, ℂ)) : 𝓢(Space n, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (frequencyCutoff j) v

theorem cutTest_apply {n : ℕ} (j : ℕ) (v : 𝓢(Space n, ℂ)) (z : Space n) :
    cutTest j v z = frequencyCutoff j z • v z :=
  SchwartzMap.smulLeftCLM_apply_apply ((cutoff_compact j).hasTemperateGrowth (cutoff_smooth j)) v z

theorem cutTest_compact {n : ℕ} (j : ℕ) (v : 𝓢(Space n, ℂ)) : HasCompactSupport (cutTest j v) := by
  change HasCompactSupport ((SchwartzMap.smulLeftCLM ℂ (frequencyCutoff j)) v)
  rw [SchwartzMap.smulLeftCLM_apply ((cutoff_compact j).hasTemperateGrowth (cutoff_smooth j))]
  exact (cutoff_compact j).smul_right

def derivativeBound (n i : ℕ) : ℝ :=
  SchwartzMap.seminorm ℝ 0 i ((baseWindow n).hasCompactSupport.toSchwartzMap (baseWindow n).contDiff)

theorem cutoff_derivative {n : ℕ} (j i : ℕ) (z : Space n) :
    ‖iteratedFDeriv ℝ i (frequencyCutoff j) z‖ ≤ derivativeBound n i := by
  change ‖iteratedFDeriv ℝ i ((baseWindow n) ∘ (scale n j)) z‖ ≤ _
  rw [(scale n j).iteratedFDeriv_comp_right ((baseWindow n).contDiff (n:=⊤)) z (by exact_mod_cast le_top)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  have hprod : (∏ _ : Fin i, ‖scale n j‖) ≤ 1 := by simpa using pow_le_one₀ (norm_nonneg _) (scale_le n j) (n:=i)
  refine (mul_le_of_le_one_right (norm_nonneg _) hprod).trans ?_
  exact SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ
    ((baseWindow n).hasCompactSupport.toSchwartzMap (baseWindow n).contDiff) i _

theorem tail_seminorm {n : ℕ} (k i : ℕ) (v : 𝓢(Space n, ℂ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j : ℕ, SchwartzMap.seminorm ℝ k i (cutTest j v - v) ≤ M/((j:ℝ)+1) := by
  let A (l : ℕ) := (i.choose l : ℝ) * derivativeBound n l
  let S (l : ℕ) := SchwartzMap.seminorm ℝ (k+1) (i-l) v
  let M := (∑ l ∈ Finset.range (i+1), A l * S l) + SchwartzMap.seminorm ℝ (k+1) i v
  have hD (l : ℕ) : 0 ≤ derivativeBound n l := apply_nonneg _ _
  have hA (l : ℕ) : 0 ≤ A l := mul_nonneg (Nat.cast_nonneg _) (hD l)
  have hM : 0 ≤ M := add_nonneg (Finset.sum_nonneg fun l _ ↦ mul_nonneg (hA l) (apply_nonneg _ _)) (apply_nonneg _ v)
  refine ⟨M,hM,fun j ↦ SchwartzMap.seminorm_le_bound ℝ _ _ _ (div_nonneg hM (by positivity)) ?_⟩
  intro z
  let R := (j:ℝ)+1
  have hR : 0 < R := by dsimp [R]; positivity
  by_cases hz : ‖z‖ < R
  · have he : (⇑(cutTest j v - v)) =ᶠ[𝓝 z] (fun _ ↦ (0:ℂ)) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with y hy
      change cutTest j v y - v y = 0
      rw [cutTest_apply,cutoff_one (le_of_lt hy),one_smul,sub_self]
    rw [(he.iteratedFDeriv (𝕜:=ℝ) i).eq_of_nhds]
    simpa using div_nonneg hM hR.le
  have hrz := le_of_not_gt hz
  have hprod : ‖iteratedFDeriv ℝ i (cutTest j v) z‖ ≤
      ∑ l ∈ Finset.range (i+1), A l * ‖iteratedFDeriv ℝ (i-l) v z‖ := by
    have eq : ⇑(cutTest j v) = fun y ↦ frequencyCutoff j y • v y := funext (cutTest_apply j v)
    rw [eq]
    refine (norm_iteratedFDeriv_smul_le (cutoff_smooth j) (v.smooth ⊤) z (show (i : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) from mod_cast le_top)).trans ?_
    apply Finset.sum_le_sum
    intro l _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cutoff_derivative j l z)
      (Nat.cast_nonneg _)) (norm_nonneg _)
  have hv (l : ℕ) : (‖z‖^k * R) * ‖iteratedFDeriv ℝ l v z‖ ≤ SchwartzMap.seminorm ℝ (k+1) l v := by
    have aux := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrz (pow_nonneg (norm_nonneg z) k))
      (norm_nonneg (iteratedFDeriv ℝ l v z))
    exact aux.trans (by simpa only [pow_succ] using SchwartzMap.le_seminorm ℝ (k+1) l v z)
  have hd : ‖iteratedFDeriv ℝ i (cutTest j v - v) z‖ ≤
      ‖iteratedFDeriv ℝ i (cutTest j v) z‖ + ‖iteratedFDeriv ℝ i v z‖ := by
    change ‖iteratedFDeriv ℝ i ((⇑(cutTest j v)) - (⇑v)) z‖ ≤ _
    rw [iteratedFDeriv_sub_apply ((cutTest j v).smooth i).contDiffAt (v.smooth i).contDiffAt]
    exact norm_sub_le _ _
  apply (le_div_iff₀ hR).2
  calc
    _ = (‖z‖^k * R) * ‖iteratedFDeriv ℝ i (cutTest j v - v) z‖ := by ring
    _ ≤ (‖z‖^k * R) * ((∑ l ∈ Finset.range (i+1), A l * ‖iteratedFDeriv ℝ (i-l) v z‖) +
        ‖iteratedFDeriv ℝ i v z‖) := mul_le_mul_of_nonneg_left (hd.trans (add_le_add hprod le_rfl)) (by positivity)
    _ ≤ _ := by
      rw [mul_add,Finset.mul_sum]
      apply add_le_add _ (hv i)
      apply Finset.sum_le_sum
      intro l _
      calc
        _ = A l * ((‖z‖^k * R) * ‖iteratedFDeriv ℝ (i-l) v z‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hv (i-l)) (hA l)

theorem cutoff_tendsto {n : ℕ} (v : 𝓢(Space n, ℂ)) : Tendsto (fun j ↦ cutTest j v) atTop (𝓝 v) := by
  apply ((schwartz_withSeminorms ℝ (Space n) ℂ).tendsto_nhds_atTop _ _).2
  rintro ⟨k,i⟩ ε hε
  obtain ⟨M,_,h⟩ := tail_seminorm k i v
  obtain ⟨N,hN⟩ := exists_nat_gt (M/ε)
  refine ⟨N,fun j hj ↦ (h j).trans_lt ?_⟩
  apply (div_lt_iff₀ (by positivity : 0 < (j:ℝ)+1)).2
  have s := (div_lt_iff₀ hε).1 hN
  have hj' : (N:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
  nlinarith [mul_le_mul_of_nonneg_right hj' hε.le]

theorem integral_limit {n : ℕ} {F : 𝓢'(Space n, ℂ)} {f : Space n → ℂ}
    (rep : ∀ v : 𝓢(Space n, ℂ), HasCompactSupport v → F v = ∫ ξ, f ξ * v ξ)
    (v : 𝓢(Space n, ℂ)) :
    Tendsto (fun j : ℕ ↦ ∫ ξ, f ξ * (frequencyCutoff j ξ • v ξ)) atTop (𝓝 (F v)) := by
  have eq (j : ℕ) : F (cutTest j v) = ∫ ξ, f ξ * (frequencyCutoff j ξ • v ξ) := by
    rw [rep (cutTest j v) (cutTest_compact j v)]
    simp only [cutTest_apply]
  have ht : Tendsto (fun j ↦ F (cutTest j v)) atTop (𝓝 (F v)) := F.continuous.continuousAt.tendsto.comp (cutoff_tendsto v)
  exact ht.congr' (Eventually.of_forall eq)

theorem limit_iff {n : ℕ} {F : 𝓢'(Space n, ℂ)} {f : Space n → ℂ}
    (rep : ∀ v : 𝓢(Space n, ℂ), HasCompactSupport v → F v = ∫ ξ, f ξ * v ξ)
    {x : Space n} (b : ContDiffBump x) : passes F b ↔ limitTest f b := by
  constructor
  · intro h v
    rw [← h v]
    exact integral_limit rep _
  · intro h v
    exact tendsto_nhds_unique (integral_limit rep _) (h v)

theorem ordinary_representation {n : ℕ} {F : 𝓢'(Space n, ℂ)} {f : Space n → ℂ}
    (rep : ∀ v : 𝓢(Space n, ℂ), HasCompactSupport v → F v = ∫ ξ, f ξ * v ξ)
    (hf : Continuous f) {C : ℝ} {k : ℕ} (hC : 0 ≤ C) (hg : ∀ z, ‖f z‖ ≤ C * weight k z)
    (v : 𝓢(Space n, ℂ)) : F v = ∫ ξ, f ξ * v ξ := by
  apply tendsto_nhds_unique (integral_limit rep v)
  apply tendsto_integral_of_dominated_convergence (fun z ↦ C*(weight k z * ‖v z‖))
  · intro j
    exact (hf.mul ((cutoff_smooth j).continuous.smul v.continuous)).aestronglyMeasurable
  · exact (weight_integrable k v).const_mul C
  · intro j
    apply ae_of_all
    intro z
    have hc : ‖frequencyCutoff j z‖ ≤ 1 := by
      change ‖baseWindow n (scale n j z)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (baseWindow n).nonneg]
      exact (baseWindow n).le_one
    rw [norm_mul,norm_smul]
    calc
      _ ≤ (C * weight k z) * (1 * ‖v z‖) := mul_le_mul (hg _) (mul_le_mul_of_nonneg_right hc (norm_nonneg _)) (by positivity) (mul_nonneg hC (weight_nonneg _ _))
      _ = _ := by ring
  · apply ae_of_all
    intro z
    apply tendsto_const_nhds.congr'
    obtain ⟨N,hN⟩ := exists_nat_gt ‖z‖
    filter_upwards [eventually_ge_atTop N] with j hj
    have hj' : (N:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
    rw [cutoff_one (by linarith : ‖z‖ ≤ (j:ℝ)+1),one_smul]



end OMA.S_mo_155074

open OMA.S_mo_155074 in
theorem OMA.solution : type_of% @OMA.S_mo_155074.main := by
  intro n T x
  obtain ⟨hs,hd,hm⟩ := result n T x
  refine ⟨hs,hd,?_⟩
  intro f hf rep
  have a := hs
  have d := hd
  simp only [limit_iff rep] at a d
  refine ⟨a,d,?_⟩
  rintro ⟨C,k,hC,hg⟩
  exact hm f hf ⟨C,k,hC,hg⟩ (ordinary_representation rep hf hC hg)
