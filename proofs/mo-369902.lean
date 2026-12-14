import OMAStatements.S_mo_369902

/-
Crux (Metafune's order ideal): For every n : ℕ, every Ω : Opens (Ambient n)
and all u v : Ambient n → ℝ, if MemH1 Ω u and MemH10 Ω v and
∀ x : Ambient n, 0 ≤ u x ∧ u x ≤ v x, then MemH10 Ω u.
-/

open MeasureTheory TopologicalSpace Set Filter Function
open scoped Distributions NNReal ENNReal Topology

namespace OMA.MO369902

open OMA.S_mo_369902

variable {n : ℕ} {Ω : Opens (Ambient n)}

private noncomputable abbrev restricted (Ω : Opens (Ambient n)) : Measure (Ambient n) :=
  volume.restrict (Ω : Set (Ambient n))

private theorem continuous_cd (i : Fin n) {f : Ambient n → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : Continuous (coordDerivative i f) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem tsupport_cd (i : Fin n) (f : Ambient n → ℝ) :
    tsupport (coordDerivative i f) ⊆ tsupport f := by
  exact closure_minimal
    (fun x hx ↦ by
      by_contra hn
      have he : f =ᶠ[𝓝 x] 0 := Filter.Eventually.mono (isClosed_closure.isOpen_compl.mem_nhds hn)
        (fun y hy ↦ notMem_support.mp (fun h ↦ hy (subset_tsupport f h)))
      exact hx (by simp [coordDerivative, he.fderiv_eq]))
    isClosed_closure

private theorem compact_cd (φ : 𝓓(Ω, ℝ)) (i : Fin n) :
    HasCompactSupport (coordDerivative i φ) :=
  φ.hasCompactSupport.of_isClosed_subset isClosed_closure (tsupport_cd i φ)

private theorem cd_add (i : Fin n) (φ ψ : 𝓓(Ω, ℝ)) :
    coordDerivative i (⇑(φ + ψ)) = coordDerivative i φ + coordDerivative i ψ := by
  funext x
  change fderiv ℝ (⇑φ + ⇑ψ) x _ = _
  rw [fderiv_add (φ.contDiff.differentiable (by simp) x)
    (ψ.contDiff.differentiable (by simp) x)]
  rfl

private theorem weak_add {u v : Ambient n → ℝ}
    {g h : Fin n → Ambient n → ℝ} (hu : MemLp u 2 (restricted Ω))
    (hv : MemLp v 2 (restricted Ω)) (hg : HasWeakGradient Ω u g)
    (hh : HasWeakGradient Ω v h) :
    HasWeakGradient Ω (u + v) (fun i ↦ g i + h i) := by
  intro i
  refine ⟨(hg i).1.add (hh i).1, fun φ ↦ ?_⟩
  have hd : MemLp (coordDerivative i φ) 2 (restricted Ω) :=
    (continuous_cd i φ.contDiff).memLp_of_hasCompactSupport (compact_cd φ i)
  have hφ : MemLp φ 2 (restricted Ω) := φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  have mul_int {f d : Ambient n → ℝ} (hf : MemLp f 2 (restricted Ω))
      (hd : MemLp d 2 (restricted Ω)) : Integrable (fun x ↦ f x * d x) (restricted Ω) :=
    memLp_one_iff_integrable.mp (MemLp.mul hd hf)
  have e₁ := integral_add (mul_int hu hd) (mul_int hv hd)
  have e₂ := integral_add (mul_int (hg i).1 hφ) (mul_int (hh i).1 hφ)
  change (∫ x, (u x + v x) * coordDerivative i φ x ∂restricted Ω) =
    -(∫ x, (g i x + h i x) * φ x ∂restricted Ω)
  simp_rw [add_mul]
  rw [e₁, e₂, (hg i).2 φ, (hh i).2 φ, neg_add]

private theorem h10_add {u v : Ambient n → ℝ} (hu : MemH10 Ω u) (hv : MemH10 Ω v) :
    MemH10 Ω (u + v) := by
  obtain ⟨hu, g, hg, au⟩ := hu
  obtain ⟨hv, h, hh, av⟩ := hv
  refine ⟨hu.add hv, fun i ↦ g i + h i, weak_add hu hv hg hh, fun ε hε ↦ ?_⟩
  have hhalf : 0 < ε / 2 := by positivity
  obtain ⟨φ, hφ, dφ⟩ := au (ε / 2) hhalf
  obtain ⟨ψ, hψ, dψ⟩ := av (ε / 2) hhalf
  have combine {f₁ f₂ a₁ a₂ : Ambient n → ℝ}
      (m₁ : AEStronglyMeasurable (f₁ - a₁) (restricted Ω))
      (m₂ : AEStronglyMeasurable (f₂ - a₂) (restricted Ω))
      (h₁ : eLpNorm (f₁ - a₁) 2 (restricted Ω) < ↑(ε / 2))
      (h₂ : eLpNorm (f₂ - a₂) 2 (restricted Ω) < ↑(ε / 2)) :
      eLpNorm (f₁ + f₂ - (a₁ + a₂)) 2 (restricted Ω) < ↑ε := by
    rw [add_sub_add_comm]
    refine (eLpNorm_add_le m₁ m₂ (by norm_num)).trans_lt ?_
    have hsum := ENNReal.add_lt_add h₁ h₂
    rwa [← ENNReal.coe_add, add_halves] at hsum
  refine ⟨φ + ψ, ?_, fun i ↦ ?_⟩
  · exact combine (hu.1.sub φ.aestronglyMeasurable) (hv.1.sub ψ.aestronglyMeasurable) hφ hψ
  · rw [cd_add]
    exact combine ((hg i).1.1.sub (continuous_cd i φ.contDiff).aestronglyMeasurable)
      ((hh i).1.1.sub (continuous_cd i ψ.contDiff).aestronglyMeasurable) (dφ i) (dψ i)

private theorem integrable_mul_two {μ : Measure (Ambient n)} {f g : Ambient n → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (f * g) μ :=
  memLp_one_iff_integrable.mp (MemLp.mul hg hf)

private theorem integral_test_support (φ : 𝓓(Ω, ℝ)) (f : Ambient n → ℝ) :
    (∫ x, f x * φ x ∂restricted Ω) = ∫ x, f x * φ x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (φ.tsupport_subset h)), mul_zero]

private theorem integral_cd_support (φ : 𝓓(Ω, ℝ)) (i : Fin n) (f : Ambient n → ℝ) :
    (∫ x, f x * coordDerivative i φ x ∂restricted Ω) =
      ∫ x, f x * coordDerivative i φ x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (φ.tsupport_subset (tsupport_cd i φ h))),
    mul_zero]

private theorem smooth_parts (i : Fin n) {f d : Ambient n → ℝ} (hf : ContDiff ℝ 1 f)
    (hd : ContDiff ℝ 1 d) (hdc : HasCompactSupport d) :
    (∫ x, f x * coordDerivative i d x) = -(∫ x, coordDerivative i f x * d x) := by
  have hfc : Continuous (coordDerivative i f) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc' : Continuous (coordDerivative i d) :=
    (hd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hk : HasCompactSupport (coordDerivative i d) :=
    hdc.of_isClosed_subset isClosed_closure (tsupport_cd i d)
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact (hfc.mul hd.continuous).integrable_of_hasCompactSupport hdc.mul_left
  · exact (hf.continuous.mul hdc').integrable_of_hasCompactSupport hk.mul_left
  · exact (hf.continuous.mul hd.continuous).integrable_of_hasCompactSupport hdc.mul_left
  · exact fun x _ ↦ hf.differentiable one_ne_zero x
  · exact fun x _ ↦ hd.differentiable one_ne_zero x

private theorem test_weak (φ : 𝓓(Ω, ℝ)) :
    HasWeakGradient Ω φ (fun i ↦ coordDerivative i φ) := by
  intro i
  refine ⟨(continuous_cd i φ.contDiff).memLp_of_hasCompactSupport (compact_cd φ i), fun ψ ↦ ?_⟩
  rw [integral_cd_support, integral_test_support]
  exact smooth_parts i (φ.contDiff.of_le (by simp)) (ψ.contDiff.of_le (by simp)) ψ.hasCompactSupport

private theorem weak_congr {u v : Ambient n → ℝ} {g h : Fin n → Ambient n → ℝ}
    (huv : u =ᵐ[restricted Ω] v) (hgh : ∀ i, g i =ᵐ[restricted Ω] h i)
    (hg : HasWeakGradient Ω u g) : HasWeakGradient Ω v h := by
  intro i
  refine ⟨(memLp_congr_ae (hgh i)).mp (hg i).1, fun φ ↦ ?_⟩
  have A : (∫ x, u x * coordDerivative i φ x ∂restricted Ω) =
      ∫ x, v x * coordDerivative i φ x ∂restricted Ω :=
    integral_congr_ae (huv.mono fun x hx ↦ by simp [hx])
  have B : (∫ x, g i x * φ x ∂restricted Ω) = ∫ x, h i x * φ x ∂restricted Ω :=
    integral_congr_ae ((hgh i).mono fun x hx ↦ by simp [hx])
  exact A.symm.trans (((hg i).2 φ).trans (congrArg Neg.neg B))

private theorem weak_neg {u : Ambient n → ℝ} {g : Fin n → Ambient n → ℝ}
    (hg : HasWeakGradient Ω u g) : HasWeakGradient Ω (-u) (fun i ↦ -g i) := by
  intro i
  refine ⟨(hg i).1.neg, fun φ ↦ ?_⟩
  simp only [Pi.neg_apply, neg_mul, integral_neg, (hg i).2, neg_neg]

private theorem weak_sub {u v : Ambient n → ℝ}
    {g h : Fin n → Ambient n → ℝ} (hu : MemLp u 2 (restricted Ω))
    (hv : MemLp v 2 (restricted Ω)) (hg : HasWeakGradient Ω u g)
    (hh : HasWeakGradient Ω v h) :
    HasWeakGradient Ω (u - v) (fun i ↦ g i - h i) := by
  simpa only [sub_eq_add_neg] using weak_add hu hv.neg hg (weak_neg hh)

private theorem weak_unique {u : Ambient n → ℝ} {g h : Fin n → Ambient n → ℝ}
    (hg : HasWeakGradient Ω u g) (hh : HasWeakGradient Ω u h) (i : Fin n) :
    g i =ᵐ[restricted Ω] h i := by
  change ∀ᵐ x ∂restricted Ω, g i x = h i x
  rw [ae_restrict_iff' Ω.isOpen.measurableSet]
  have hl : LocallyIntegrableOn (g i - h i) (Ω : Set (Ambient n)) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      (((hg i).1.sub (hh i).1).locallyIntegrable (by norm_num))
  have htest (f : Ambient n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
      (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ (Ω : Set (Ambient n))) :
      (∫ x, f x • (g i - h i) x) = 0 := by
    let φ : 𝓓(Ω, ℝ) := ⟨f, hf, hfc, hfs⟩
    change (∫ x, φ x * (g i x - h i x)) = 0
    simp_rw [mul_comm (φ _)]
    rw [← integral_test_support]
    have hφ : MemLp φ 2 (restricted Ω) :=
      φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
    simp_rw [sub_mul]
    change (∫ x, ((g i * ⇑φ) - (h i * ⇑φ)) x ∂restricted Ω) = 0
    have hg' : Integrable (fun x ↦ g i x * φ x) (restricted Ω) := integrable_mul_two (hg i).1 hφ
    have hh' : Integrable (fun x ↦ h i x * φ x) (restricted Ω) := integrable_mul_two (hh i).1 hφ
    exact sub_eq_zero.mpr (neg_injective (((hg i).2 φ).symm.trans ((hh i).2 φ))) |> 
      fun H ↦ (integral_sub hg' hh').trans H
  filter_upwards [Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hl htest] with x hx hxΩ
  exact sub_eq_zero.mp (hx hxΩ)

private def L2Converges (μ : Measure (Ambient n)) (u : ℕ → Ambient n → ℝ)
    (v : Ambient n → ℝ) : Prop :=
  Tendsto (fun k ↦ eLpNorm (u k - v) 2 μ) atTop (𝓝 0)

private theorem l2_const {μ : Measure (Ambient n)} (v : Ambient n → ℝ) :
    L2Converges μ (fun _ ↦ v) v := by
  simp [L2Converges]

private theorem l2_sub {μ : Measure (Ambient n)} {u v : ℕ → Ambient n → ℝ}
    {a b : Ambient n → ℝ}
    (hu : L2Converges μ u a) (hv : L2Converges μ v b)
    (mu : ∀ j, AEStronglyMeasurable (u j - a) μ)
    (mv : ∀ j, AEStronglyMeasurable (v j - b) μ) :
    L2Converges μ (fun j ↦ u j - v j) (a - b) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun j ↦ eLpNorm (u j - a) 2 μ + eLpNorm (v j - b) 2 μ) atTop (𝓝 0) from
      by simpa only [add_zero] using hu.add hv) (fun _ ↦ zero_le) (fun j ↦ ?_)
  rw [sub_sub_sub_comm]
  exact eLpNorm_sub_le (mu j) (mv j) (by norm_num)

private theorem l2_dominated {μ : Measure (Ambient n)} {u : ℕ → Ambient n → ℝ}
    {v : Ambient n → ℝ} (hu : ∀ j, AEStronglyMeasurable (u j) μ)
    (hv : AEStronglyMeasurable v μ)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun j ↦ u j x) atTop (𝓝 (v x)))
    {b : Ambient n → ℝ} (hb : MemLp b 2 μ)
    (hbound : ∀ j, ∀ᵐ x ∂μ, ‖u j x - v x‖ ≤ ‖b x‖) : L2Converges μ u v := by
  have H : Tendsto (fun j ↦ ∫⁻ x, ‖u j x - v x‖ₑ ^ (2 : ℝ) ∂μ) atTop (𝓝 0) := by
    rw [← lintegral_zero (μ := μ)]
    refine tendsto_lintegral_filter_of_dominated_convergence'
      (f := fun _ ↦ 0) (fun x ↦ ‖b x‖ₑ ^ (2 : ℝ))
      (.of_forall fun j ↦ ((hu j).sub hv).enorm.pow_const _)
      (.of_forall fun j ↦ (hbound j).mono fun x hx ↦ ?_) ?_ ?_
    · exact ENNReal.rpow_le_rpow (by simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal hx) (by norm_num)
    · exact (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
          (show (2 : ℝ≥0∞) ≠ 0 by norm_num) (by simp) hb.2).ne
    · filter_upwards [ht] with x hx
      have hs : Tendsto (fun j ↦ u j x - v x) atTop (𝓝 0) := by
        simpa using hx.sub (tendsto_const_nhds (x := v x))
      have hE : Tendsto (fun j ↦ ‖u j x - v x‖ₑ) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (continuous_enorm.tendsto (0 : ℝ)).comp hs
      simpa [Function.comp_def] using (ENNReal.continuous_rpow_const (y := 2).tendsto 0).comp hE
  unfold L2Converges
  simp only [eLpNorm_eq_lintegral_rpow_enorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by simp : (2 : ℝ≥0∞) ≠ ∞), ENNReal.toReal_ofNat, Pi.sub_apply]
  simpa [Function.comp_def] using (ENNReal.continuous_rpow_const (y := 1 / 2).tendsto 0).comp H

private theorem integral_mul_l2_limit {μ : Measure (Ambient n)}
    {u : ℕ → Ambient n → ℝ} {v d : Ambient n → ℝ}
    (hu : ∀ j, MemLp (u j) 2 μ) (hv : MemLp v 2 μ) (hd : MemLp d 2 μ)
    (ht : L2Converges μ u v) :
    Tendsto (fun j ↦ ∫ x, u j x * d x ∂μ) atTop (𝓝 (∫ x, v x * d x ∂μ)) := by
  apply tendsto_integral_of_L1'
  · exact hv.1.mul hd.1
  · exact .of_forall fun j ↦ integrable_mul_two (hu j) hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun j ↦ eLpNorm (u j - v) 2 μ * eLpNorm d 2 μ) atTop (𝓝 0) from
      by simpa only [zero_mul] using ENNReal.Tendsto.mul_const (show Tendsto _ _ _ from ht) (Or.inr hd.2.ne)) (fun _ ↦ zero_le)
    (fun j ↦ ?_)
  have h := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hd.1
    ((hu j).1.sub hv.1)
  have he : (fun x ↦ u j x * d x) - (fun x ↦ v x * d x) = (u j - v) • d := by
    funext x
    exact (sub_mul (u j x) (v x) (d x)).symm
  rw [he]
  exact h

private theorem weak_limit {u : ℕ → Ambient n → ℝ} {v : Ambient n → ℝ}
    {g : ℕ → Fin n → Ambient n → ℝ} {h : Fin n → Ambient n → ℝ}
    (hu : ∀ j, MemLp (u j) 2 (restricted Ω)) (hv : MemLp v 2 (restricted Ω))
    (hg : ∀ j, HasWeakGradient Ω (u j) (g j))
    (hh : ∀ i, MemLp (h i) 2 (restricted Ω)) (ht : L2Converges (restricted Ω) u v)
    (hdt : ∀ i, L2Converges (restricted Ω) (fun j ↦ g j i) (h i)) :
    HasWeakGradient Ω v h := by
  intro i
  refine ⟨hh i, fun φ ↦ ?_⟩
  have hp : MemLp (coordDerivative i φ) 2 (restricted Ω) :=
    (continuous_cd i φ.contDiff).memLp_of_hasCompactSupport (compact_cd φ i)
  have hφ : MemLp φ 2 (restricted Ω) := φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  have A := integral_mul_l2_limit hu hv hp ht
  have B := (integral_mul_l2_limit (fun j ↦ (hg j i).1) (hh i) hφ (hdt i)).neg
  exact tendsto_nhds_unique A (B.congr fun j ↦ ((hg j i).2 φ).symm)

private theorem h10_gradient_approx {u : Ambient n → ℝ} {g : Fin n → Ambient n → ℝ}
    (hu : MemH10 Ω u) (hg : HasWeakGradient Ω u g) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ φ : 𝓓(Ω, ℝ), eLpNorm (u - (⇑φ : Ambient n → ℝ)) 2 (restricted Ω) < ε ∧
      ∀ i, eLpNorm (g i - coordDerivative i φ) 2 (restricted Ω) < ε := by
  obtain ⟨_, h, hh, approx⟩ := hu
  obtain ⟨φ, hφ, h'φ⟩ := approx ε hε
  refine ⟨φ, hφ, fun i ↦ ?_⟩
  exact (eLpNorm_congr_ae ((weak_unique hg hh i).sub (EventuallyEq.rfl (f := coordDerivative i φ)))).trans_lt (h'φ i)

private theorem h10_limit {u : ℕ → Ambient n → ℝ} {v : Ambient n → ℝ}
    {g : ℕ → Fin n → Ambient n → ℝ} {h : Fin n → Ambient n → ℝ}
    (hu : ∀ j, MemH10 Ω (u j)) (hv : MemLp v 2 (restricted Ω))
    (hg : ∀ j, HasWeakGradient Ω (u j) (g j)) (hh : HasWeakGradient Ω v h)
    (ht : L2Converges (restricted Ω) u v)
    (hdt : ∀ i, L2Converges (restricted Ω) (fun j ↦ g j i) (h i)) : MemH10 Ω v := by
  refine ⟨hv, h, hh, fun ε hε ↦ ?_⟩
  have he : (0 : ℝ≥0∞) < ↑(ε / 2) := by positivity
  have h₁ := ht.eventually (eventually_lt_nhds he)
  have h₂ := (eventually_all (ι := Fin n)).2
    (fun i ↦ (hdt i).eventually (eventually_lt_nhds he))
  obtain ⟨j, hj, hdj⟩ := (h₁.and h₂).exists
  obtain ⟨φ, hφ, hdφ⟩ := h10_gradient_approx (hu j) (hg j) (ε / 2) (by positivity)
  have combine {a b c : Ambient n → ℝ} (ha : AEStronglyMeasurable a (restricted Ω))
      (hb : AEStronglyMeasurable b (restricted Ω)) (hc : AEStronglyMeasurable c (restricted Ω))
      (hab : eLpNorm (b - a) 2 (restricted Ω) < ↑(ε / 2))
      (hbc : eLpNorm (b - c) 2 (restricted Ω) < ↑(ε / 2)) :
      eLpNorm (a - c) 2 (restricted Ω) < ↑ε := by
    rw [← sub_add_sub_cancel a b c]
    refine (eLpNorm_add_le (ha.sub hb) (hb.sub hc) (by norm_num)).trans_lt ?_
    rw [eLpNorm_sub_comm a b]
    have H := ENNReal.add_lt_add hab hbc
    rwa [← ENNReal.coe_add, add_halves] at H
  exact ⟨φ, combine hv.1 (hu j).1.1 φ.aestronglyMeasurable hj hφ,
    fun i ↦ combine (hh i).1.1 (hg j i).1.1
      (continuous_cd i φ.contDiff).aestronglyMeasurable (hdj i) (hdφ i)⟩

private theorem h10_seq {u : Ambient n → ℝ} {g : Fin n → Ambient n → ℝ}
    (hu : MemH10 Ω u) (hg : HasWeakGradient Ω u g) :
    ∃ φ : ℕ → 𝓓(Ω, ℝ), L2Converges (restricted Ω) (fun j ↦ ⇑(φ j)) u ∧
      ∀ i, L2Converges (restricted Ω) (fun j ↦ coordDerivative i (φ j)) (g i) := by
  let δ (j : ℕ) : ℝ≥0 := (1 / 2) ^ j
  have hδ : Tendsto (fun j ↦ (δ j : ℝ≥0∞)) atTop (𝓝 0) := by
    simp only [δ, ENNReal.coe_pow, ENNReal.coe_div, ENNReal.coe_one, ENNReal.coe_ofNat]
    exact ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  choose φ hφ hdφ using fun j ↦ h10_gradient_approx hu hg (δ j) (by dsimp [δ]; positivity)
  refine ⟨φ, ?_, fun i ↦ ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ (fun _ ↦ zero_le)
      (fun j ↦ by rw [eLpNorm_sub_comm]; exact (hφ j).le)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ (fun _ ↦ zero_le)
      (fun j ↦ by rw [eLpNorm_sub_comm]; exact (hdφ j i).le)

open scoped Convolution

private noncomputable def radius (j : ℕ) : ℝ := (1 / 2) ^ j

private theorem radius_pos (j : ℕ) : 0 < radius j := by unfold radius; positivity

private theorem radius_le_one (j : ℕ) : radius j ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

private theorem radius_tendsto : Tendsto radius atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private noncomputable def bump (n j : ℕ) : ContDiffBump (0 : Ambient n) :=
  ⟨radius j / 2, radius j, by positivity [radius_pos j], by linarith [radius_pos j]⟩

private noncomputable def ker (n j : ℕ) : Ambient n → ℝ := (bump n j).normed volume

private noncomputable def moll (j : ℕ) (f : Ambient n → ℝ) : Ambient n → ℝ :=
  f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ker n j

private theorem moll_apply (j : ℕ) (f : Ambient n → ℝ) (x : Ambient n) :
    moll j f x = ∫ y, ker n j y * f (x - y) := by
  rw [moll, convolution_eq_swap]
  simp [mul_comm]

private theorem moll_smooth {f : Ambient n → ℝ} (hf : MemLp f 2 volume) (j : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (moll j f) :=
  (bump n j).hasCompactSupport_normed.contDiff_convolution_right _
    (hf.locallyIntegrable (by norm_num)) (bump n j).contDiff_normed

private theorem moll_ae {f : Ambient n → ℝ} (hf : MemLp f 2 volume) :
    ∀ᵐ x ∂volume, Tendsto (fun j ↦ moll j f x) atTop (𝓝 (f x)) := by
  have H := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := (volume : Measure (Ambient n))) (φ := bump n) (K := 2) radius_tendsto
    (.of_forall fun j ↦ by change radius j ≤ 2 * (radius j / 2); linarith)
    (hf.locallyIntegrable (by norm_num))
  filter_upwards [H] with x hx
  apply hx.congr
  intro j
  rw [moll_apply]
  rfl

private theorem zext_memLp {f : Ambient n → ℝ} (hf : MemLp f 2 (restricted Ω)) :
    MemLp ((Ω : Set (Ambient n)).indicator f) 2 volume :=
  (memLp_indicator_iff_restrict Ω.isOpen.measurableSet).mpr hf

private theorem ker_translate_diff (j : ℕ) (x : Ambient n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ ker n j (x - y)) :=
  (bump n j).contDiff_normed.comp (contDiff_const.sub contDiff_id)

private theorem ker_translate_support (j : ℕ) (x : Ambient n) :
    tsupport (fun y ↦ ker n j (x - y)) ⊆ Metric.closedBall x (radius j) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro y hy
  have h : x - y ∈ support (ker n j) := hy
  change x - y ∈ support ((bump n j).normed volume) at h
  rw [ContDiffBump.support_normed_eq] at h
  have hy' : ‖x - y‖ < radius j := by simpa [Metric.mem_ball, dist_zero_right, bump] using h
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
  exact hy'.le

private theorem ker_translate_cd (j : ℕ) (i : Fin n) (x y : Ambient n) :
    coordDerivative i (fun y ↦ ker n j (x - y)) y = -coordDerivative i (ker n j) (x - y) := by
  have hk : ContDiff ℝ 1 (ker n j) := (bump n j).contDiff_normed
  have hc : DifferentiableAt ℝ (ker n j) (x - y) := hk.differentiable one_ne_zero _
  have Hd := hc.hasFDerivAt.comp y ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
  change fderiv ℝ (ker n j ∘ (x - ·)) y (EuclideanSpace.single i 1) = _
  rw [Hd.fderiv, coordDerivative]
  simp

private theorem moll_cd {f : Ambient n → ℝ} (hf : MemLp f 2 volume) (j : ℕ)
    (i : Fin n) (x : Ambient n) :
    coordDerivative i (moll j f) x = ∫ y, f y * coordDerivative i (ker n j) (x - y) := by
  have hk : HasCompactSupport (ker n j) := (bump n j).hasCompactSupport_normed
  have hc : ContDiff ℝ 1 (ker n j) := (bump n j).contDiff_normed
  have hl := hf.locallyIntegrable (by norm_num : 1 ≤ (2 : ℝ≥0∞))
  have H := hk.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hl hc x
  change fderiv ℝ (moll j f) x (EuclideanSpace.single i 1) = _
  rw [moll, H.fderiv, convolution_precompR_apply _ hl (hk.fderiv ℝ)
    (hc.continuous_fderiv (by simp)), convolution_def]
  rfl

private theorem moll_weak_cd {u : Ambient n → ℝ} {g : Fin n → Ambient n → ℝ}
    (hu : MemLp u 2 (restricted Ω)) (hg : HasWeakGradient Ω u g)
    (j : ℕ) (i : Fin n) {x : Ambient n} (hx : Metric.closedBall x (radius j) ⊆ Ω) :
    coordDerivative i (moll j ((Ω : Set (Ambient n)).indicator u)) x =
      moll j ((Ω : Set (Ambient n)).indicator (g i)) x := by
  let χ : 𝓓(Ω, ℝ) := ⟨fun y ↦ ker n j (x - y), ker_translate_diff j x,
    (isCompact_closedBall x (radius j)).of_isClosed_subset isClosed_closure (ker_translate_support j x),
    (ker_translate_support j x).trans hx⟩
  have hcd (y : Ambient n) : coordDerivative i χ y = -coordDerivative i (ker n j) (x - y) :=
    ker_translate_cd j i x y
  have he := (hg i).2 χ
  simp_rw [hcd, mul_neg, integral_neg] at he
  have H := neg_injective he
  rw [moll_cd (zext_memLp hu), moll, convolution_def]
  change (∫ y, (Ω : Set (Ambient n)).indicator u y * coordDerivative i (ker n j) (x - y)) =
    ∫ y, (Ω : Set (Ambient n)).indicator (g i) y * ker n j (x - y)
  simp_rw [← indicator_mul_left (Ω : Set (Ambient n)) u (fun y ↦ coordDerivative i (ker n j) (x - y)),
    ← indicator_mul_left (Ω : Set (Ambient n)) (g i) (fun y ↦ ker n j (x - y)),
    integral_indicator Ω.isOpen.measurableSet]
  exact H

private theorem moll_contraction {f : Ambient n → ℝ} (hf : MemLp f 2 volume) (j : ℕ) :
    MemLp (moll j f) 2 volume ∧ eLpNorm (moll j f) 2 volume ≤ eLpNorm f 2 volume := by
  let k := ker n j
  have hk : Continuous k := (bump n j).continuous_normed
  have ki : Integrable k volume := (bump n j).integrable_normed
  have kn : ∀ x, 0 ≤ k x := (bump n j).nonneg_normed
  have hki : (∫ x, k x) = 1 := (bump n j).integral_normed
  let ν := (volume : Measure (Ambient n)).withDensity (fun x ↦ ENNReal.ofReal (k x))
  have hνprob : ν univ = 1 := by
    dsimp [ν]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal ki (.of_forall kn), hki, ENNReal.ofReal_one]
  letI : IsProbabilityMeasure ν := ⟨hνprob⟩
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let sq : Ambient n → ℝ := fun x ↦ f x ^ 2
  have hsq : Integrable sq volume := (memLp_two_iff_integrable_sq hf.1).mp hf
  let U := k ⋆[L, volume] sq
  have hU : Integrable U volume := ki.integrable_convolution L hsq
  have hIU : (∫ x, U x) = ∫ x, sq x := by
    change (∫ x, (k ⋆[L, volume] sq) x) = ∫ x, sq x
    rw [integral_convolution L ki hsq, hki]
    simp [L]
  obtain ⟨C, hC⟩ := (bump n j).hasCompactSupport_normed.exists_bound_of_continuous hk
  have hle (x : Ambient n) : moll j f x ^ 2 ≤ U x := by
    let v : Ambient n → ℝ := fun y ↦ f (x - y)
    have hv : MemLp v 2 volume := hf.comp_measurePreserving (volume.measurePreserving_sub_left x)
    have hq : Integrable (fun y ↦ v y ^ 2) volume :=
      (memLp_two_iff_integrable_sq hv.1).mp hv
    have wv : Integrable v ν := by
      apply (integrable_withDensity_iff_integrable_smul' hk.measurable.ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mpr
      simp_rw [ENNReal.toReal_ofReal (kn _), smul_eq_mul]
      change Integrable (k * v) volume
      exact integrable_mul_two ((bump n j).continuous_normed.memLp_of_hasCompactSupport
        (bump n j).hasCompactSupport_normed) hv
    have wq : Integrable (fun y ↦ v y ^ 2) ν := by
      apply (integrable_withDensity_iff_integrable_smul' hk.measurable.ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mpr
      simpa [ENNReal.toReal_ofReal, kn, smul_eq_mul, Pi.mul_apply] using
        hq.bdd_mul hk.aestronglyMeasurable (.of_forall hC)
    have H := (show Even (2 : ℕ) by decide).convexOn_pow.map_integral_le (continuousOn_pow 2)
      isClosed_univ (.of_forall fun _ ↦ mem_univ _) wv wq
    simp_rw [ν, integral_withDensity_eq_integral_toReal_smul hk.measurable.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ENNReal.toReal_ofReal (kn _), smul_eq_mul] at H
    rw [moll_apply]
    exact H
  have hm : AEStronglyMeasurable (moll j f) volume := (moll_smooth hf j).continuous.aestronglyMeasurable
  have hpow : Integrable (fun x ↦ moll j f x ^ 2) volume :=
    hU.mono' ((hm.aemeasurable.pow_const 2).aestronglyMeasurable)
      (.of_forall fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle x)
  have hml : MemLp (moll j f) 2 volume := (memLp_two_iff_integrable_sq hm).mpr hpow
  refine ⟨hml, ?_⟩
  rw [hml.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp),
    hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) _ (by positivity)
  rw [← hIU]
  exact integral_mono hpow hU hle

private theorem moll_sub {f g : Ambient n → ℝ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (j : ℕ) : moll j f - moll j g = moll j (f - g) := by
  funext x
  change moll j f x - moll j g x = moll j (f - g) x
  simp_rw [moll_apply, Pi.sub_apply, mul_sub]
  have hk : MemLp (ker n j) 2 volume := (bump n j).continuous_normed.memLp_of_hasCompactSupport
    (bump n j).hasCompactSupport_normed
  have hf' := hf.comp_measurePreserving (volume.measurePreserving_sub_left x)
  have hg' := hg.comp_measurePreserving (volume.measurePreserving_sub_left x)
  exact (integral_sub (integrable_mul_two hk hf') (integrable_mul_two hk hg')).symm

private theorem moll_zero_away {f : Ambient n → ℝ} {K : Set (Ambient n)} {j : ℕ} {x : Ambient n}
    (hf : ∀ᵐ y ∂volume, f y ≠ 0 → y ∈ K) (hx : x ∉ Metric.cthickening (radius j) K) :
    moll j f x = 0 := by
  rw [moll, convolution_def]
  calc
    (∫ y, ContinuousLinearMap.lsmul ℝ ℝ (f y) (ker n j (x - y))) =
        ∫ _ : Ambient n, (0 : ℝ) := by
      apply integral_congr_ae
      filter_upwards [hf] with y hy
      by_cases hfy : f y = 0
      · simp [hfy]
      have hd : ¬ ‖x - y‖ < radius j := fun hd ↦ hx
        (Metric.mem_cthickening_of_dist_le x y (radius j) K (hy hfy) (by simpa [dist_eq_norm] using hd.le))
      have hk : ker n j (x - y) = 0 := by
        apply notMem_support.mp
        change x - y ∉ support ((bump n j).normed volume)
        rw [ContDiffBump.support_normed_eq]
        simpa [Metric.mem_ball, dist_zero_right, bump] using hd
      simp [hk]
    _ = 0 := by simp

private theorem moll_support {f : Ambient n → ℝ} {K : Set (Ambient n)} (j : ℕ)
    (hf : ∀ᵐ y ∂volume, f y ≠ 0 → y ∈ K) :
    tsupport (moll j f) ⊆ Metric.cthickening (radius j) K :=
  closure_minimal (fun x hx ↦ by_contra fun hn ↦ hx (moll_zero_away hf hn))
    Metric.isClosed_cthickening

private theorem moll_cont_strong {f : Ambient n → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) : L2Converges volume (fun j ↦ moll j f) f := by
  have hf' : MemLp f 2 volume := hf.memLp_of_hasCompactSupport hc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hf
  let K := Metric.cthickening 1 (tsupport f)
  have hk : IsCompact K := hc.cthickening
  have h₀ (j : ℕ) : tsupport (moll j f) ⊆ K :=
    (moll_support j (.of_forall fun y hy ↦ subset_tsupport f hy)).trans
      (Metric.cthickening_mono (radius_le_one j) _)
  have hB : MemLp (K.indicator (fun _ ↦ 2 * C)) 2 volume := by
    haveI : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hk.measure_lt_top⟩
    exact (memLp_indicator_iff_restrict hk.isClosed.measurableSet).mpr (memLp_const _)
  refine l2_dominated (fun j ↦ (moll_smooth hf' j).continuous.aestronglyMeasurable)
    hf.aestronglyMeasurable (moll_ae hf') hB (fun j ↦ .of_forall fun x ↦ ?_)
  have hM : ‖moll j f x‖ ≤ C := by
    rw [moll_apply]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      (∫ y, ‖ker n j y * f (x - y)‖) ≤ ∫ y, ker n j y * C := by
        have hk' : MemLp (ker n j) 2 volume :=
          (bump n j).continuous_normed.memLp_of_hasCompactSupport (bump n j).hasCompactSupport_normed
        have hf'' := hf'.comp_measurePreserving (volume.measurePreserving_sub_left x)
        apply integral_mono (integrable_mul_two hk' hf'').norm ((bump n j).integrable_normed.mul_const C)
        intro y
        change ‖ker n j y * f (x - y)‖ ≤ ker n j y * C
        rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ ker n j y from (bump n j).nonneg_normed y)]
        exact mul_le_mul_of_nonneg_left (hC _) ((bump n j).nonneg_normed y)
      _ = C := by rw [integral_mul_const, show (∫ y, ker n j y) = 1 from (bump n j).integral_normed, one_mul]
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx, two_mul]
    exact (norm_sub_le _ _).trans ((add_le_add hM (hC x)).trans (le_abs_self _))
  · rw [indicator_of_notMem hx,
      image_eq_zero_of_notMem_tsupport (fun h ↦ hx (h₀ j h)),
      image_eq_zero_of_notMem_tsupport (fun h ↦ hx (Metric.self_subset_cthickening _ h)), sub_zero]

set_option maxHeartbeats 450000 in
private theorem moll_strong {f : Ambient n → ℝ} (hf : MemLp f 2 volume) :
    L2Converges volume (fun j ↦ moll j f) f := by
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  by_cases he : ε = ⊤
  · exact .of_forall fun _ ↦ he ▸ le_top
  let ε' := ε.toNNReal
  have he' : (ε' : ℝ≥0∞) = ε := ENNReal.coe_toNNReal he
  rw [← he'] at hε ⊢
  have hε : (0 : ℝ≥0) < ε' := ENNReal.coe_pos.mp hε
  let δ : ℝ≥0 := ε' / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨g, hgc, hfg, hgs, hg⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le
    (by simp) (ENNReal.coe_ne_zero.mpr hδ.ne')
  have H := (moll_cont_strong hgs hgc).eventually (eventually_lt_nhds (show (0 : ℝ≥0∞) < δ by exact_mod_cast hδ))
  filter_upwards [H] with j hj
  have hm : eLpNorm (moll j f - moll j g) 2 volume ≤ δ := by
    rw [moll_sub hf hg]
    exact (moll_contraction (hf.sub hg) j).2.trans hfg
  have A := ((moll_contraction hf j).1.1.sub (moll_contraction hg j).1.1)
  have B := ((moll_contraction hg j).1.1.sub hg.1)
  have G := hg.1.sub hf.1
  have hgf : eLpNorm (g - f) 2 volume ≤ δ := by rwa [eLpNorm_sub_comm]
  have hAB : eLpNorm ((moll j f - moll j g) + (moll j g - g)) 2 volume ≤
      eLpNorm (moll j f - moll j g) 2 volume + eLpNorm (moll j g - g) 2 volume :=
    eLpNorm_add_le A B (by norm_num)
  calc
    eLpNorm (moll j f - f) 2 volume =
        eLpNorm ((moll j f - moll j g) + (moll j g - g) + (g - f)) 2 volume := by
      rw [sub_add_sub_cancel, sub_add_sub_cancel]
    _ ≤ eLpNorm (moll j f - moll j g) 2 volume + eLpNorm (moll j g - g) 2 volume +
        eLpNorm (g - f) 2 volume :=
      (eLpNorm_add_le (A.add B) G (by norm_num)).trans
        (add_le_add hAB le_rfl)
    _ ≤ (δ : ℝ≥0∞) + δ + δ := add_le_add (add_le_add hm hj.le) hgf
    _ ≤ (ε' : ℝ≥0∞) := by
      rw [← ENNReal.coe_add, ← ENNReal.coe_add, ENNReal.coe_le_coe]
      have hδ' : δ + δ + δ ≤ ε' := by
        have hδval : (δ : ℝ) = (ε' : ℝ) / 4 := by simp [δ]
        apply NNReal.coe_le_coe.mp
        push_cast
        linarith only [hδval, ε'.property]
      exact hδ'

private theorem moll_restricted_strong {f : Ambient n → ℝ} (hf : MemLp f 2 (restricted Ω)) :
    L2Converges (restricted Ω) (fun j ↦ moll j ((Ω : Set (Ambient n)).indicator f)) f := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (moll_strong (zext_memLp hf)) (fun _ ↦ zero_le) (fun j ↦ ?_)
  have hh : f =ᵐ[restricted Ω] (Ω : Set (Ambient n)).indicator f := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact (indicator_of_mem hx _).symm
  rw [eLpNorm_congr_ae (EventuallyEq.rfl.sub hh)]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

private theorem zext_grad_support {u : Ambient n → ℝ} {g : Fin n → Ambient n → ℝ}
    (hg : HasWeakGradient Ω u g) (i : Fin n) :
    ∀ᵐ x ∂volume, (Ω : Set (Ambient n)).indicator (g i) x ≠ 0 → x ∈ tsupport u := by
  let V : Set (Ambient n) := (Ω : Set (Ambient n)) \ tsupport u
  have hv : IsOpen V := Ω.isOpen.sdiff isClosed_closure
  have hl : LocallyIntegrableOn (g i) V volume :=
    (locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hg i).1.locallyIntegrable (by norm_num))).mono_set sdiff_subset
  have he (f : Ambient n → ℝ) (hfc : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
      (hs : tsupport f ⊆ V) : (∫ x, f x • g i x) = 0 := by
    let φ : 𝓓(Ω, ℝ) := ⟨f, hfc, hc, hs.trans sdiff_subset⟩
    change (∫ x, φ x * g i x) = 0
    simp_rw [mul_comm (φ _)]
    rw [← integral_test_support, ← neg_eq_zero, ← (hg i).2 φ]
    apply integral_eq_zero_of_ae
    exact .of_forall fun x ↦ by
      change u x * coordDerivative i φ x = 0
      by_cases hx : x ∈ tsupport u
      · have hh : x ∉ tsupport (coordDerivative i φ) :=
          fun hh ↦ (hs (tsupport_cd i φ hh)).2 hx
        rw [image_eq_zero_of_notMem_tsupport hh, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  filter_upwards [hv.ae_eq_zero_of_integral_contDiff_smul_eq_zero hl he] with x hx hn
  by_contra h
  by_cases hΩ : x ∈ (Ω : Set (Ambient n))
  · exact hn (by rw [indicator_of_mem hΩ, hx ⟨hΩ, h⟩])
  · exact hn (indicator_of_notMem hΩ _)

private theorem h10_of_compact {u : Ambient n → ℝ} (hu : MemH1 Ω u)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ (Ω : Set (Ambient n))) :
    MemH10 Ω u := by
  obtain ⟨hu, g, hg⟩ := hu
  obtain ⟨δ, hδ, hδΩ⟩ := hc.exists_cthickening_subset_open Ω.isOpen hs
  let U := (Ω : Set (Ambient n)).indicator u
  let G (i : Fin n) := (Ω : Set (Ambient n)).indicator (g i)
  have hu0 : ∀ᵐ x ∂volume, U x ≠ 0 → x ∈ tsupport u := .of_forall fun x hx ↦ by
    by_contra h
    exact hx (by simp [U, indicator, image_eq_zero_of_notMem_tsupport h])
  have ht := moll_restricted_strong hu
  have hgT (i : Fin n) := moll_restricted_strong (hg i).1
  refine ⟨hu, g, hg, fun ε hε ↦ ?_⟩
  have hε' : (0 : ℝ≥0∞) < ε := by exact_mod_cast hε
  have hεt := ht.eventually (eventually_lt_nhds hε')
  have hεg := (eventually_all (ι := Fin n)).2 (fun i ↦ (hgT i).eventually (eventually_lt_nhds hε'))
  have hr := radius_tendsto.eventually (eventually_lt_nhds (show 0 < δ / 2 by positivity))
  obtain ⟨j, hj, hju, hjg⟩ := (hr.and (hεt.and hεg)).exists
  have hsmall : radius j + radius j ≤ δ := by linarith
  have hk := moll_support j hu0
  have hkΩ := hk.trans ((Metric.cthickening_mono (show radius j ≤ δ by linarith [radius_pos j]) _).trans hδΩ)
  let φ : 𝓓(Ω, ℝ) := ⟨moll j U, moll_smooth (zext_memLp hu) j,
    hc.cthickening.of_isClosed_subset isClosed_closure hk, hkΩ⟩
  have H (i : Fin n) (x : Ambient n) : coordDerivative i φ x = moll j (G i) x := by
    by_cases h : x ∈ Metric.cthickening (radius j) (tsupport u)
    · apply moll_weak_cd hu hg
      exact (Metric.closedBall_subset_cthickening h _).trans
        ((Metric.cthickening_cthickening_subset (radius_pos j).le (radius_pos j).le _).trans
          ((Metric.cthickening_mono hsmall _).trans hδΩ))
    · exact (image_eq_zero_of_notMem_tsupport (fun hh ↦ h (hk (tsupport_cd i φ hh)))).trans
        (moll_zero_away (zext_grad_support hg i) h).symm
  refine ⟨φ, ?_, fun i ↦ ?_⟩
  · change eLpNorm (u - moll j U) 2 (restricted Ω) < ε
    rw [← eLpNorm_sub_comm (moll j U) u] 
    exact hju
  · simp_rw [H]
    change eLpNorm (g i - moll j (G i)) 2 (restricted Ω) < ε
    rw [← eLpNorm_sub_comm (moll j (G i)) (g i)]
    exact hjg i

private theorem l2_le_scaled {μ : Measure (Ambient n)} {u : ℕ → Ambient n → ℝ}
    {v : Ambient n → ℝ} {w : ℕ → Ambient n → ℝ} {z : Ambient n → ℝ}
    (ht : L2Converges μ u v) (C : ℝ)
    (h : ∀ j x, ‖w j x - z x‖ ≤ ‖C • (u j x - v x)‖) : L2Converges μ w z := by
  have H := ENNReal.Tendsto.const_mul
    (show Tendsto (fun j ↦ eLpNorm (u j - v) 2 μ) atTop (𝓝 0) from ht)
    (Or.inr (enorm_ne_top (x := C)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using H) (fun _ ↦ zero_le) (fun j ↦ ?_)
  exact (eLpNorm_mono_ae (g := C • (u j - v)) (.of_forall (h j))).trans eLpNorm_const_smul_le

private theorem weak_smooth_comp {u : Ambient n → ℝ} {g : Fin n → Ambient n → ℝ}
    (hu : MemLp u 2 (restricted Ω)) (hg : HasWeakGradient Ω u g)
    {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (hzero : F 0 = 0)
    (C : ℝ) (hC : ∀ t, ‖deriv F t‖ ≤ C) :
    MemLp (fun x ↦ F (u x)) 2 (restricted Ω) ∧
      HasWeakGradient Ω (fun x ↦ F (u x)) (fun i x ↦ deriv F (u x) * g i x) := by
  have C0 := (norm_nonneg _).trans (hC 0)
  let D : ℝ≥0 := ⟨C, C0⟩
  have hFd := hF.differentiable one_ne_zero
  have hc : Continuous (deriv F) := hF.continuous_deriv (by simp)
  have hLip : LipschitzWith D F := by
    apply lipschitzWith_of_nnnorm_deriv_le hFd
    intro t
    exact hC t
  have hl (a b : ℝ) : ‖F a - F b‖ ≤ ‖C • (a - b)‖ := by
    have H := hLip.dist_le_mul a b
    change dist (F a) (F b) ≤ C * dist a b at H
    simpa [Real.dist_eq, norm_smul, Real.norm_of_nonneg C0] using H
  have Fmem {a : Ambient n → ℝ} (ha : MemLp a 2 (restricted Ω)) :
      MemLp (fun x ↦ F (a x)) 2 (restricted Ω) := by
    refine (ha.const_smul C).of_le (hF.continuous.comp_aestronglyMeasurable ha.1)
      (.of_forall fun x ↦ ?_)
    simpa [hzero] using hl (a x) 0
  have Dmem {a b : Ambient n → ℝ} (ha : AEStronglyMeasurable a (restricted Ω))
      (hb : MemLp b 2 (restricted Ω)) :
      MemLp (fun x ↦ deriv F (a x) * b x) 2 (restricted Ω) := by
    refine (hb.const_smul C).of_le ((hc.comp_aestronglyMeasurable ha).mul hb.1)
      (.of_forall fun x ↦ ?_)
    rw [norm_mul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg C0]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  refine ⟨Fmem hu, fun i ↦ ⟨Dmem hu.1 (hg i).1, fun φ ↦ ?_⟩⟩
  let U := (Ω : Set (Ambient n)).indicator u
  let G := (Ω : Set (Ambient n)).indicator (g i)
  let a (j : ℕ) := moll j U
  let b (j : ℕ) := moll j G
  have am (j : ℕ) : MemLp (a j) 2 (restricted Ω) :=
    (moll_contraction (zext_memLp hu) j).1.mono_measure Measure.restrict_le_self
  have bm (j : ℕ) : MemLp (b j) 2 (restricted Ω) :=
    (moll_contraction (zext_memLp (hg i).1) j).1.mono_measure Measure.restrict_le_self
  have ha : L2Converges (restricted Ω) a u := moll_restricted_strong hu
  have hb : L2Converges (restricted Ω) b (g i) := moll_restricted_strong (hg i).1
  have hae : ∀ᵐ x ∂restricted Ω, Tendsto (fun j ↦ a j x) atTop (𝓝 (u x)) := by
    filter_upwards [ae_mono Measure.restrict_le_self (moll_ae (zext_memLp hu)),
      ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    simpa [U, indicator_of_mem hxΩ] using hx
  have hFt := l2_le_scaled ha C (w := fun j x ↦ F (a j x)) (z := fun x ↦ F (u x))
    (fun j x ↦ hl _ _)
  let A (j : ℕ) (x : Ambient n) := deriv F (a j x) * b j x
  let B (j : ℕ) (x : Ambient n) := deriv F (a j x) * g i x
  let H (x : Ambient n) := deriv F (u x) * g i x
  have hDt₁ : L2Converges (restricted Ω) (fun j ↦ A j - B j) 0 := by
    refine l2_le_scaled hb C (fun j x ↦ ?_)
    simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, ← mul_sub, norm_smul, norm_mul,
      Real.norm_of_nonneg C0, A, B]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  have hDt₂ : L2Converges (restricted Ω) B H := by
    refine l2_dominated (fun j ↦ (Dmem (am j).1 (hg i).1).1) (Dmem hu.1 (hg i).1).1
      (hae.mono fun x hx ↦ ?_) ((hg i).1.const_smul (C + C)) (fun j ↦ .of_forall fun x ↦ ?_)
    · exact ((hc.tendsto _).comp hx).mul_const _
    · rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (add_nonneg C0 C0), add_mul]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      all_goals rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  have hDt : L2Converges (restricted Ω) A H := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun j ↦ eLpNorm (A j - B j) 2 (restricted Ω) +
        eLpNorm (B j - H) 2 (restricted Ω)) atTop (𝓝 0) from
        by simpa only [sub_zero, add_zero] using hDt₁.add hDt₂) (fun _ ↦ zero_le) (fun j ↦ ?_)
    rw [← sub_add_sub_cancel (A j) (B j) H]
    have hAm := Dmem (am j).1 (bm j)
    have hBm := Dmem (am j).1 (hg i).1
    have hHm := Dmem hu.1 (hg i).1
    exact eLpNorm_add_le (hAm.1.sub hBm.1) (hBm.1.sub hHm.1) (by norm_num)
  have hφ := φ.continuous.memLp_of_hasCompactSupport (μ := restricted Ω) (p := 2) φ.hasCompactSupport
  have hdφ := (continuous_cd i φ.contDiff).memLp_of_hasCompactSupport (μ := restricted Ω)
    (p := 2) (compact_cd φ i)
  have T := integral_mul_l2_limit (fun j ↦ Fmem (am j)) (Fmem hu) hdφ hFt
  have S := (integral_mul_l2_limit (fun j ↦ Dmem (am j).1 (bm j)) (Dmem hu.1 (hg i).1) hφ hDt).neg
  apply tendsto_nhds_unique T (S.congr' ?_)
  obtain ⟨δ, hδ, hs⟩ := φ.hasCompactSupport.exists_cthickening_subset_open Ω.isOpen φ.tsupport_subset
  filter_upwards [radius_tendsto.eventually (eventually_lt_nhds hδ)] with j hj
  change -(∫ x, A j x * φ x ∂restricted Ω) =
    ∫ x, F (a j x) * coordDerivative i φ x ∂restricted Ω
  rw [integral_cd_support]
  have hAj : ContDiff ℝ 1 (a j) := (moll_smooth (zext_memLp hu) j).of_le (by simp)
  change -(∫ x, A j x * φ x ∂restricted Ω) =
    ∫ x, (F ∘ a j) x * coordDerivative i φ x
  rw [smooth_parts i (hF.comp hAj) (φ.contDiff.of_le (by simp)) φ.hasCompactSupport,
    ← integral_test_support]
  congr 1
  apply integral_congr_ae
  exact .of_forall fun x ↦ by
    change A j x * φ x = coordDerivative i (F ∘ a j) x * φ x
    by_cases hx : x ∈ tsupport φ
    · have hball : Metric.closedBall x (radius j) ⊆ (Ω : Set (Ambient n)) :=
        ((Metric.closedBall_subset_cthickening hx _).trans (Metric.cthickening_mono hj.le _)).trans hs
      have hderiv := (hFd (a j x)).hasDerivAt.comp_hasFDerivAt x
        ((hAj.differentiable one_ne_zero x).hasFDerivAt)
      have hd : coordDerivative i (F ∘ a j) x =
          deriv F (a j x) * coordDerivative i (a j) x := by
        unfold coordDerivative
        rw [hderiv.fderiv]
        rfl
      rw [hd]
      have hweak := moll_weak_cd hu hg j i hball
      change coordDerivative i (a j) x = b j x at hweak
      rw [hweak]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]

private noncomputable def posGrad (u g : Ambient n → ℝ) (x : Ambient n) : ℝ :=
  if 0 < u x then g x else 0

private theorem posGrad_meas {μ : Measure (Ambient n)} {u g : Ambient n → ℝ}
    (hu : AEStronglyMeasurable u μ) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (posGrad u g) μ := by
  classical
  have hm : NullMeasurableSet {x | 0 < u x} μ :=
    AEStronglyMeasurable.nullMeasurableSet_lt aestronglyMeasurable_const hu
  exact hg.indicator₀ hm

private noncomputable def cutoffPos (t : ℝ) : ℝ :=
  t * Real.smoothTransition t

private theorem cutoffPos_diff : ContDiff ℝ 1 cutoffPos :=
  contDiff_id.mul Real.smoothTransition.contDiff

private theorem cutoffPos_deriv_zero {t : ℝ} (ht : t ≤ 0) : deriv cutoffPos t = 0 := by
  rcases ht.lt_or_eq with h | rfl
  · have he : cutoffPos =ᶠ[𝓝 t] (fun _ ↦ 0) :=
      (eventually_lt_nhds h).mono fun x hx ↦ by
        simp [cutoffPos, Real.smoothTransition.zero_of_nonpos hx.le]
    rw [he.deriv_eq, deriv_const]
  · have h : HasDerivAt cutoffPos
        (1 * Real.smoothTransition 0 + (0 : ℝ) * deriv Real.smoothTransition 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).mul (Real.smoothTransition.contDiff.differentiable
        (by simp : (1 : WithTop ℕ∞) ≠ 0) _).hasDerivAt
    simpa [Real.smoothTransition.zero] using h.deriv

private theorem cutoffPos_deriv_one {t : ℝ} (ht : 1 < t) : deriv cutoffPos t = 1 := by
  have he : cutoffPos =ᶠ[𝓝 t] id :=
    (eventually_gt_nhds ht).mono fun x hx ↦ by simp [cutoffPos, Real.smoothTransition.one_of_one_le hx.le]
  rw [he.deriv_eq, deriv_id]

private theorem cutoffPos_bounded : ∃ C : ℝ, 1 ≤ C ∧ ∀ t, ‖deriv cutoffPos t‖ ≤ C := by
  have hc := cutoffPos_diff.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.continuousOn :
    ContinuousOn (deriv cutoffPos) (Icc (0 : ℝ) 1))
  refine ⟨max C 1, le_max_right _ _, fun t ↦ ?_⟩
  by_cases hn : t < 0
  · rw [cutoffPos_deriv_zero hn.le, norm_zero]
    exact zero_le_one.trans (le_max_right _ _)
  by_cases hp : 1 < t
  · rw [cutoffPos_deriv_one hp, norm_one]
    exact le_max_right _ _
  exact (hC t ⟨not_lt.mp hn, not_lt.mp hp⟩).trans (le_max_left _ _)

private noncomputable def smoothPos (j : ℕ) (t : ℝ) : ℝ :=
  cutoffPos ((j + 1 : ℝ) * t) / (j + 1 : ℝ)

private theorem smoothPos_diff (j : ℕ) : ContDiff ℝ 1 (smoothPos j) :=
  (cutoffPos_diff.comp (contDiff_const.mul contDiff_id)).div_const _

private theorem smoothPos_deriv (j : ℕ) (t : ℝ) :
    deriv (smoothPos j) t = deriv cutoffPos ((j + 1 : ℝ) * t) := by
  have hj : (j + 1 : ℝ) ≠ 0 := by positivity
  have H := ((cutoffPos_diff.differentiable one_ne_zero ((j + 1 : ℝ) * t)).hasDerivAt.comp t
    ((hasDerivAt_id t).const_mul (j + 1 : ℝ))).div_const (j + 1 : ℝ)
  have H' : HasDerivAt (smoothPos j)
      (deriv cutoffPos ((j + 1 : ℝ) * t) * ((j + 1 : ℝ) * 1) / (j + 1 : ℝ)) t := H
  simpa [hj] using H'.deriv

private theorem smoothPos_value (j : ℕ) (t : ℝ) :
    smoothPos j t = t * Real.smoothTransition ((j + 1 : ℝ) * t) := by
  have hj : (j + 1 : ℝ) ≠ 0 := by positivity
  unfold smoothPos cutoffPos
  field_simp
  <;> ring

private theorem smoothPos_eventually (t : ℝ) :
    ∀ᶠ j in atTop, smoothPos j t = max t 0 ∧
      deriv (smoothPos j) t = if 0 < t then 1 else 0 := by
  by_cases ht : 0 < t
  · have he : Tendsto (fun j : ℕ ↦ (j + 1 : ℝ) * t) atTop atTop := by
      simp_rw [mul_comm _ t]
      exact ((tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_mul_atTop ht)
    filter_upwards [he (eventually_gt_atTop (1 : ℝ))] with j hj
    rw [smoothPos_deriv, cutoffPos_deriv_one hj, smoothPos_value,
      Real.smoothTransition.one_of_one_le hj.le, max_eq_left ht.le, if_pos ht, mul_one]
    exact ⟨rfl, rfl⟩
  · have ht' := le_of_not_gt ht
    exact .of_forall fun j ↦ by
      have hn : (j + 1 : ℝ) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) ht'
      simp [smoothPos_deriv, cutoffPos_deriv_zero hn, smoothPos_value,
        Real.smoothTransition.zero_of_nonpos hn, max_eq_right ht', ht]

private theorem weak_pos {u : Ambient n → ℝ} {g : Fin n → Ambient n → ℝ}
    (hu : MemLp u 2 (restricted Ω)) (hg : HasWeakGradient Ω u g) :
    MemLp (fun x ↦ max (u x) 0) 2 (restricted Ω) ∧
      HasWeakGradient Ω (fun x ↦ max (u x) 0) (fun i ↦ posGrad u (g i)) := by
  let p : Ambient n → ℝ := fun x ↦ max (u x) 0
  have pBound (x : Ambient n) : ‖p x‖ ≤ ‖u x‖ := by
    by_cases hx : 0 ≤ u x
    · rw [show p x = u x from max_eq_left hx]
    · rw [show p x = 0 from max_eq_right (not_le.mp hx).le, norm_zero]
      exact norm_nonneg _
  have hp : MemLp p 2 (restricted Ω) :=
    hu.of_le ((continuous_id.max continuous_const).comp_aestronglyMeasurable hu.1)
      (.of_forall pBound)
  have hpg (i : Fin n) : MemLp (posGrad u (g i)) 2 (restricted Ω) :=
    (hg i).1.of_le (posGrad_meas hu.1 (hg i).1.1) (.of_forall fun x ↦ by
      by_cases hx : 0 < u x <;> simp [posGrad, hx])
  obtain ⟨C, hC, hder⟩ := cutoffPos_bounded
  have H (j : ℕ) := weak_smooth_comp hu hg (smoothPos_diff j) (by simp [smoothPos_value]) C
    (fun t ↦ by rw [smoothPos_deriv]; exact hder _)
  refine ⟨hp, weak_limit (fun j ↦ (H j).1) hp (fun j ↦ (H j).2) hpg ?_ (fun i ↦ ?_)⟩
  · refine l2_dominated (fun j ↦ (H j).1.1) hp.1
      (.of_forall fun x ↦ tendsto_const_nhds.congr' ((smoothPos_eventually (u x)).mono
        (fun j hj ↦ hj.1.symm))) (hu.const_smul (2 : ℝ)) (fun j ↦ .of_forall fun x ↦ ?_)
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), two_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (pBound x))
    rw [smoothPos_value, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (by
      rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _)
  · refine l2_dominated (fun j ↦ ((H j).2 i).1.1) (hpg i).1
      (.of_forall fun x ↦ ?_) ((hg i).1.const_smul (C + 1)) (fun j ↦ .of_forall fun x ↦ ?_)
    · refine tendsto_const_nhds.congr' ((smoothPos_eventually (u x)).mono fun j hj ↦ ?_)
      change posGrad u (g i) x = deriv (smoothPos j) (u x) * g i x
      rw [hj.2]
      by_cases hx : 0 < u x <;> simp [posGrad, hx]
    · rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ C + 1), add_mul, one_mul]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, smoothPos_deriv]
        exact mul_le_mul_of_nonneg_right (hder _) (norm_nonneg _)
      · by_cases hx : 0 < u x <;> simp [posGrad, hx]

private theorem weak_zero_level {u : Ambient n → ℝ} {g : Fin n → Ambient n → ℝ}
    (hu : MemLp u 2 (restricted Ω)) (hg : HasWeakGradient Ω u g) (i : Fin n) :
    ∀ᵐ x ∂restricted Ω, u x = 0 → g i x = 0 := by
  obtain ⟨hp, hgp⟩ := weak_pos hu hg
  obtain ⟨hn, hgn⟩ := weak_pos hu.neg (weak_neg hg)
  have e : (fun x ↦ max (u x) 0) - (fun x ↦ max ((-u) x) 0) = u := by
    funext x
    change max (u x) 0 - max (-u x) 0 = u x
    rcases le_total 0 (u x) with h | h
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  have H := weak_sub hp hn hgp hgn
  rw [e] at H
  filter_upwards [weak_unique hg H i] with x hx h
  simpa [posGrad, h] using hx

private theorem l2_pos {μ : Measure (Ambient n)} {u : ℕ → Ambient n → ℝ} {v : Ambient n → ℝ}
    (ht : L2Converges μ u v) :
    L2Converges μ (fun j x ↦ max (u j x) 0) (fun x ↦ max (v x) 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ ↦ zero_le) (fun j ↦ eLpNorm_mono_ae (.of_forall fun x ↦ ?_))
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using abs_max_sub_max_le_abs (u j x) (v x) (0 : ℝ)

private theorem l2_posGrad {u : ℕ → Ambient n → ℝ} {v : Ambient n → ℝ}
    {g : ℕ → Fin n → Ambient n → ℝ} {h : Fin n → Ambient n → ℝ}
    (hu : ∀ j, MemLp (u j) 2 (restricted Ω)) (hv : MemLp v 2 (restricted Ω))
    (hg : ∀ j, HasWeakGradient Ω (u j) (g j)) (hh : HasWeakGradient Ω v h)
    (ha : ∀ᵐ x ∂restricted Ω, Tendsto (fun j ↦ u j x) atTop (𝓝 (v x)))
    (i : Fin n) (ht : L2Converges (restricted Ω) (fun j ↦ g j i) (h i)) :
    L2Converges (restricted Ω) (fun j ↦ posGrad (u j) (g j i)) (posGrad v (h i)) := by
  have meas (j : ℕ) (f : Ambient n → ℝ) (hf : AEStronglyMeasurable f (restricted Ω)) :=
    posGrad_meas (hu j).1 hf
  have A : L2Converges (restricted Ω) (fun j ↦ posGrad (u j) (h i)) (posGrad v (h i)) := by
    refine l2_dominated (fun j ↦ meas j _ (hh i).1.1) (posGrad_meas hv.1 (hh i).1.1)
      ?_ (hh i).1 ?_
    · filter_upwards [ha, weak_zero_level hv hh i] with x hx hz
      rcases lt_trichotomy 0 (v x) with hp | he | hn
      · rw [show posGrad v (h i) x = h i x from if_pos hp]
        have he := hx.eventually (eventually_gt_nhds hp)
        exact tendsto_const_nhds.congr'
          (he.mono fun j hj ↦ (show h i x = posGrad (u j) (h i) x from (if_pos hj).symm))
      · simp [posGrad, hz he.symm, tendsto_const_nhds]
      · rw [show posGrad v (h i) x = 0 from if_neg hn.not_gt]
        have he := hx.eventually (eventually_lt_nhds hn)
        exact tendsto_const_nhds.congr'
          (he.mono fun j hj ↦ (show 0 = posGrad (u j) (h i) x from (if_neg hj.not_gt).symm))
    · intro j
      exact .of_forall fun x ↦ by
        by_cases ha : 0 < u j x <;> by_cases hb : 0 < v x <;> simp [posGrad, ha, hb]
  have B : L2Converges (restricted Ω)
      (fun j ↦ posGrad (u j) (g j i) - posGrad (u j) (h i)) 0 :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ zero_le)
      (fun j ↦ eLpNorm_mono_ae (.of_forall fun x ↦ by
        by_cases hx : 0 < u j x <;> simp [posGrad, hx]))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun j ↦ eLpNorm (posGrad (u j) (g j i) - posGrad (u j) (h i)) 2 (restricted Ω) +
      eLpNorm (posGrad (u j) (h i) - posGrad v (h i)) 2 (restricted Ω)) atTop (𝓝 0)
      from by simpa only [sub_zero, add_zero] using B.add A) (fun _ ↦ zero_le) (fun j ↦ ?_)
  rw [← sub_add_sub_cancel (posGrad (u j) (g j i)) (posGrad (u j) (h i)) (posGrad v (h i))]
  exact eLpNorm_add_le ((meas j _ (hg j i).1.1).sub (meas j _ (hh i).1.1))
    ((meas j _ (hh i).1.1).sub (posGrad_meas hv.1 (hh i).1.1)) (by norm_num)

private theorem h10_ideal {u v : Ambient n → ℝ}
    (hu : MemH1 Ω u) (hv : MemH10 Ω v)
    (hle : ∀ x, 0 ≤ u x ∧ u x ≤ v x) : MemH10 Ω u := by
  obtain ⟨hu, g, hg⟩ := hu
  let h : Fin n → Ambient n → ℝ := hv.2.choose
  have hh : HasWeakGradient Ω v h := hv.2.choose_spec.1
  have hvp : MemLp v 2 (restricted Ω) := hv.1
  obtain ⟨φ, hp, hd⟩ := h10_seq hv hh
  have hm (j : ℕ) : MemLp (⇑(φ j)) 2 (restricted Ω) :=
    (φ j).continuous.memLp_of_hasCompactSupport (φ j).hasCompactSupport
  obtain ⟨s, hs, ha⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
    (fun j ↦ (hm j).1) hvp.1 hp).exists_seq_tendsto_ae
  let p (j : ℕ) : Ambient n → ℝ := φ (s j)
  let D (j : ℕ) (i : Fin n) := coordDerivative i (φ (s j))
  have H (j : ℕ) : HasWeakGradient Ω (p j) (D j) := test_weak (φ (s j))
  have P := fun j ↦ weak_pos (hm (s j)) (H j)
  obtain ⟨vp, vgp⟩ := weak_pos hvp hh
  let a (j : ℕ) : Ambient n → ℝ := u - (fun x ↦ max (p j x) 0)
  let b : Ambient n → ℝ := u - (fun x ↦ max (v x) 0)
  let A (j : ℕ) (i : Fin n) : Ambient n → ℝ := g i - posGrad (p j) (D j i)
  let B (i : Fin n) : Ambient n → ℝ := g i - posGrad v (h i)
  have am (j : ℕ) : MemLp (a j) 2 (restricted Ω) := hu.sub (P j).1
  have bm : MemLp b 2 (restricted Ω) := hu.sub vp
  have ag (j : ℕ) : HasWeakGradient Ω (a j) (A j) := weak_sub hu (P j).1 hg (P j).2
  have bg : HasWeakGradient Ω b B := weak_sub hu vp hg vgp
  have atend : L2Converges (restricted Ω) a b :=
    l2_sub (l2_const u) (l2_pos (hp.comp hs.tendsto_atTop))
      (fun _ ↦ hu.1.sub hu.1) (fun j ↦ (P j).1.1.sub vp.1)
  have btend (i : Fin n) : L2Converges (restricted Ω) (fun j ↦ A j i) (B i) :=
    l2_sub (l2_const (g i))
      (l2_posGrad (fun j ↦ hm (s j)) hvp H hh ha i ((hd i).comp hs.tendsto_atTop))
      (fun _ ↦ (hg i).1.1.sub (hg i).1.1) (fun j ↦ ((P j).2 i).1.1.sub (vgp i).1.1)
  have aae : ∀ᵐ x ∂restricted Ω, Tendsto (fun j ↦ a j x) atTop (𝓝 (b x)) := by
    filter_upwards [ha] with x hx
    exact tendsto_const_nhds.sub (hx.max tendsto_const_nhds)
  let w (j : ℕ) : Ambient n → ℝ := u - (fun x ↦ max (a j x) 0)
  let G (j : ℕ) (i : Fin n) : Ambient n → ℝ := g i - posGrad (a j) (A j i)
  have wp := fun j ↦ weak_pos (am j) (ag j)
  have wg (j : ℕ) : HasWeakGradient Ω (w j) (G j) := weak_sub hu (wp j).1 hg (wp j).2
  have hsupp (j : ℕ) : tsupport (w j) ⊆ tsupport (p j) := by
    refine closure_minimal (fun x hx ↦ ?_) isClosed_closure
    by_contra hh
    have hp : p j x = 0 := image_eq_zero_of_notMem_tsupport hh
    exact hx (by simp [w, a, hp, max_eq_left (hle x).1])
  have hmem (j : ℕ) : MemH10 Ω (w j) :=
    h10_of_compact ⟨hu.sub (wp j).1, _, wg j⟩
      ((φ (s j)).hasCompactSupport.of_isClosed_subset isClosed_closure (hsupp j))
      ((hsupp j).trans (φ (s j)).tsupport_subset)
  have hb (x : Ambient n) : b x ≤ 0 := sub_nonpos.mpr ((hle x).2.trans (le_max_left _ _))
  have e : (fun x ↦ max (b x) 0) = 0 := funext fun x ↦ max_eq_right (hb x)
  have e' (i : Fin n) : posGrad b (B i) = 0 := funext fun x ↦ if_neg (not_lt.mpr (hb x))
  have bp := weak_pos bm bg
  have L := l2_sub (l2_const u) (l2_pos atend) (fun _ ↦ hu.1.sub hu.1)
    (fun j ↦ (wp j).1.1.sub bp.1.1)
  rw [e, sub_zero] at L
  refine h10_limit hmem hu wg hg L (fun i ↦ ?_)
  have L := l2_sub (l2_const (g i)) (l2_posGrad am bm ag bg aae i (btend i))
    (fun _ ↦ (hg i).1.1.sub (hg i).1.1) (fun j ↦ ((wp j).2 i).1.1.sub (bp.2 i).1.1)
  rwa [e' i, sub_zero] at L

private theorem finite_restricted (hb : Bornology.IsBounded (Ω : Set (Ambient n))) :
    IsFiniteMeasure (restricted Ω) :=
  ⟨by simpa only [Measure.restrict_apply_univ] using
    (hb.measure_lt_top (μ := (volume : Measure (Ambient n))))⟩

private theorem weak_shift (hb : Bornology.IsBounded (Ω : Set (Ambient n)))
    {u : Ambient n → ℝ} {g : Fin n → Ambient n → ℝ}
    (hu : MemLp u 2 (restricted Ω)) (hg : HasWeakGradient Ω u g) (a : ℝ) :
    MemLp (fun x ↦ u x - a) 2 (restricted Ω) ∧
      HasWeakGradient Ω (fun x ↦ u x - a) g := by
  letI := finite_restricted hb
  have hzero : HasWeakGradient Ω (fun _ ↦ a) (fun _ ↦ 0) := by
    intro i
    refine ⟨MemLp.zero, fun φ ↦ ?_⟩
    rw [integral_cd_support, smooth_parts i contDiff_const (φ.contDiff.of_le (by simp))
      φ.hasCompactSupport]
    simp [coordDerivative]
  refine ⟨hu.sub (memLp_const a), ?_⟩
  change HasWeakGradient Ω (u - (fun _ ↦ a)) g
  simpa only [sub_zero] using weak_sub hu (memLp_const a) hg hzero

private theorem h1_pos_shift (hb : Bornology.IsBounded (Ω : Set (Ambient n)))
    {u : Ambient n → ℝ} (hu : MemH1 Ω u) (a : ℝ) :
    MemH1 Ω (fun x ↦ max (u x - a) 0) := by
  obtain ⟨hu, g, hg⟩ := hu
  obtain ⟨hw, hgw⟩ := weak_shift hb hu hg a
  obtain ⟨hp, hgp⟩ := weak_pos hw hgw
  exact ⟨hp, _, hgp⟩

private theorem boundary_ne_bot (hn : 0 < n) (hne : (Ω : Set (Ambient n)).Nonempty)
    (hb : Bornology.IsBounded (Ω : Set (Ambient n))) {u : Ambient n → ℝ} (hu : MemH1 Ω u) :
    boundarySup Ω u ≠ ⊥ := by
  letI := finite_restricted hb
  let i : Fin n := ⟨0, hn⟩
  let q : Ambient n →L[ℝ] ℝ := EuclideanSpace.proj i
  obtain ⟨R, hR⟩ := hb.subset_ball 0
  have hq : MemLp (⇑q) 2 (restricted Ω) := by
    apply MemLp.of_bound q.continuous.aestronglyMeasurable (‖q‖ * R)
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact (q.le_opNorm x).trans (mul_le_mul_of_nonneg_left
      (by simpa [Metric.mem_ball, dist_zero_right] using (show dist x 0 < R from hR hx).le) (norm_nonneg _))
  have hcd : ∀ x, coordDerivative i q x = 1 := by
    intro x
    rw [coordDerivative, q.fderiv]
    change (EuclideanSpace.single i (1 : ℝ)).ofLp i = 1
    simp [PiLp.single_apply]
  have hμ : 0 < (restricted Ω).real univ := by
    rw [measureReal_restrict_apply_univ, Measure.real]
    exact ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne'
      (hb.measure_lt_top (μ := volume)).ne
  obtain ⟨hu, g, hg⟩ := hu
  let c : ℝ := (∫ x, |q x * g i x| ∂restricted Ω)
  let b : ℝ := ((∫ x, u x ∂restricted Ω) - c) / (restricted Ω).real univ
  have lower : (b : EReal) ≤ boundarySup Ω u := by
    apply le_sInf
    rintro _ ⟨a, ha, rfl⟩
    rw [EReal.coe_le_coe_iff]
    change MemH10 Ω (fun x ↦ max (u x - a) 0) at ha
    obtain ⟨hw, hgw⟩ := weak_shift hb hu hg a
    obtain ⟨hp, hgp⟩ := weak_pos hw hgw
    obtain ⟨φ, hφ, hdφ⟩ := h10_seq ha hgp
    have p := integral_mul_l2_limit
      (fun j ↦ (φ j).continuous.memLp_of_hasCompactSupport (φ j).hasCompactSupport)
      hp (memLp_const (1 : ℝ)) hφ
    have d := (integral_mul_l2_limit
      (fun j ↦ (test_weak (φ j) i).1) (hgp i).1 hq (hdφ i)).neg
    have eqn (j : ℕ) : (∫ x, φ j x * 1 ∂restricted Ω) =
        -(∫ x, coordDerivative i (φ j) x * q x ∂restricted Ω) := by
      simp_rw [mul_comm (coordDerivative _ _ _)]
      rw [integral_cd_support]
      have H := smooth_parts i q.contDiff ((φ j).contDiff.of_le (by simp)) (φ j).hasCompactSupport
      simp_rw [hcd] at H
      rw [H, neg_neg]
      simp only [mul_one, one_mul]
      simpa only [Pi.one_apply, one_mul] using integral_test_support (φ j) 1
    have hInt := tendsto_nhds_unique p (d.congr fun j ↦ (eqn j).symm)
    simp only [mul_one] at hInt
    have hc : (∫ x, max (u x - a) 0 ∂restricted Ω) ≤ c := by
      rw [hInt, ← integral_neg]
      apply integral_mono (integrable_mul_two (hgp i).1 hq).neg
        (integrable_mul_two hq (hg i).1).abs
      intro x
      change -(posGrad (fun x ↦ u x - a) (g i) x * q x) ≤ |q x * g i x|
      by_cases hx : 0 < u x - a
      · simpa [posGrad, hx, mul_comm] using neg_le_abs (q x * g i x)
      · simpa [posGrad, hx] using abs_nonneg (q x * g i x)
    have hle : (∫ x, u x - a ∂restricted Ω) ≤
        ∫ x, max (u x - a) 0 ∂restricted Ω :=
      integral_mono (hw.integrable (by norm_num)) (hp.integrable (by norm_num))
        (fun _ ↦ le_max_left _ _)
    rw [integral_sub (hu.integrable (by norm_num)) (integrable_const a), integral_const,
      smul_eq_mul] at hle
    apply (div_le_iff₀ hμ).mpr
    linarith [hle.trans hc]
  exact fun h ↦ (EReal.coe_ne_bot b) (le_bot_iff.mp (h ▸ lower))

private theorem h1_add {u v : Ambient n → ℝ} (hu : MemH1 Ω u) (hv : MemH1 Ω v) :
    MemH1 Ω (u + v) := by
  obtain ⟨hu, g, hg⟩ := hu
  obtain ⟨hv, h, hh⟩ := hv
  exact ⟨hu.add hv, _, weak_add hu hv hg hh⟩

private theorem boundary_add_of_bounds (hb : Bornology.IsBounded (Ω : Set (Ambient n)))
    {u v : Ambient n → ℝ} (hu : MemH1 Ω u) (hv : MemH1 Ω v)
    {a b : ℝ} (ha : BoundaryLE Ω u (fun _ ↦ a)) (hb' : BoundaryLE Ω v (fun _ ↦ b)) :
    BoundaryLE Ω (u + v) (fun _ ↦ a + b) := by
  apply h10_ideal (h1_pos_shift hb (h1_add hu hv) (a + b)) (h10_add ha hb')
  intro x
  exact ⟨le_max_right _ _, max_le
    (by have h₁ := le_max_left (u x - a) 0
        have h₂ := le_max_left (v x - b) 0
        change u x + v x - (a + b) ≤ max (u x - a) 0 + max (v x - b) 0
        linarith)
    (add_nonneg (le_max_right _ _) (le_max_right _ _))⟩

private theorem exists_boundary_bound_lt {u : Ambient n → ℝ} {k : ℝ}
    (hk : boundarySup Ω u < (k : EReal)) :
    ∃ a : ℝ, BoundaryLE Ω u (fun _ ↦ a) ∧ a < k := by
  obtain ⟨_, ⟨a, ha, rfl⟩, hlt⟩ := sInf_lt_iff.mp hk
  exact ⟨a, ha, EReal.coe_lt_coe_iff.mp hlt⟩

end OMA.MO369902

open OMA.S_mo_369902 OMA.MO369902

theorem OMA.solution : type_of% @OMA.S_mo_369902.main := by
  intro n hn Ω hc hb u v hu hv
  have hU := boundary_ne_bot hn hc.nonempty hb hu
  have hV := boundary_ne_bot hn hc.nonempty hb hv
  by_cases hUt : boundarySup Ω u = ⊤
  · rw [hUt, EReal.top_add_of_ne_bot hV]
    exact le_top
  by_cases hVt : boundarySup Ω v = ⊤
  · rw [hVt, EReal.add_top_of_ne_bot hU]
    exact le_top
  let a := (boundarySup Ω u).toReal
  let b := (boundarySup Ω v).toReal
  have ha : (a : EReal) = boundarySup Ω u := EReal.coe_toReal hUt hU
  have hb' : (b : EReal) = boundarySup Ω v := EReal.coe_toReal hVt hV
  rw [← ha, ← hb', ← EReal.coe_add]
  apply le_of_forall_gt_imp_ge_of_dense
  intro z hz
  by_cases hzt : z = ⊤
  · simp [hzt]
  let c := z.toReal
  have hc' : (c : EReal) = z := EReal.coe_toReal hzt (ne_bot_of_gt hz)
  rw [← hc'] at hz ⊢
  have hgap := EReal.coe_lt_coe_iff.mp hz
  let δ := (c - (a + b)) / 2
  have ha' : boundarySup Ω u < ((a + δ : ℝ) : EReal) := by
    rw [← ha, EReal.coe_lt_coe_iff]
    dsimp [δ]
    linarith
  have hb'' : boundarySup Ω v < ((b + δ : ℝ) : EReal) := by
    rw [← hb', EReal.coe_lt_coe_iff]
    dsimp [δ]
    linarith
  obtain ⟨a', hA, hAl⟩ := exists_boundary_bound_lt ha'
  obtain ⟨b', hB, hBl⟩ := exists_boundary_bound_lt hb''
  have hle : boundarySup Ω (u + v) ≤ ((a' + b' : ℝ) : EReal) :=
    sInf_le ⟨a' + b', boundary_add_of_bounds hb hu hv hA hB, rfl⟩
  refine hle.trans (EReal.coe_le_coe_iff.mpr ?_)
  dsimp [δ] at hAl hBl
  linarith
