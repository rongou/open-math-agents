import OMAStatements.S_mo_342638

/-!
# Large-scale projected minimum-eigenvalue computations

Source: David Rosen, https://mathoverflow.net/questions/342638 (CC BY-SA 4.0).
Mathematical reference: Meiling Wang and Yong Xia, arXiv:2609.18538 (2026),
Theorem 3 and Section 3 on the quadratic penalty path.
Formalization: @thomasharvey94.

The smallest eigenvalue of H restricted by orthogonal compression to ker A
is approximated from below by the smallest eigenvalue of H + t A* A. The
matrix-vector product is x ↦ H x + t A* (A x). The statement covers redundant
constraints and records a finite-penalty error bound. The null space must
contain a nonzero vector for its unit-sphere minimum to exist.
-/

section
namespace ProjectedEigenvalue
open Set Metric Filter
open scoped InnerProductSpace Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def sphereMin (f : E → ℝ) : ℝ := sInf (f '' sphere (0:E) 1)

theorem sphereMin_attained [FiniteDimensional ℝ E] [Nontrivial E] {f : E → ℝ}
    (hf : Continuous f) :
    ∃ x : E, ‖x‖=1 ∧ f x=sphereMin f ∧ ∀ y : E, ‖y‖=1 → sphereMin f≤f y := by
  obtain ⟨u,hu,he,hm⟩ := (isCompact_sphere (0:E) 1).exists_sInf_image_eq_and_le
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hf.continuousOn
  exact ⟨u,by simpa using hu,he.symm,fun y hy => he.trans_le (hm _ (by simpa using hy))⟩

noncomputable def energy (H : E →L[ℝ] E) (x : E) : ℝ := ⟪H x,x⟫_ℝ

noncomputable def constrained (H : E →L[ℝ] E) (K : Submodule ℝ E) : ℝ :=
  sphereMin (fun k : K => energy H (k:E))

noncomputable def penalized {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (H : E →L[ℝ] E) (A : E →L[ℝ] F) (t : ℝ) : ℝ :=
  sphereMin (fun x => energy H x+t*‖A x‖^2)

theorem abs_bilinear (H : E →L[ℝ] E) (x y : E) : |⟪H x,y⟫_ℝ| ≤ ‖H‖*‖x‖*‖y‖ :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (H.le_opNorm x) (norm_nonneg y))

theorem energy_smul (H : E →L[ℝ] E) (a : ℝ) (x : E) : energy H (a • x)=a^2*energy H x := by
  simp [energy,real_inner_smul_left,real_inner_smul_right]
  ring

theorem constrained_facts [FiniteDimensional ℝ E] (H : E →L[ℝ] E) (K : Submodule ℝ E) (hK : K≠⊥) :
    constrained H K≤‖H‖ ∧
      (∃ k : E, k∈K ∧ ‖k‖=1 ∧ energy H k=constrained H K) ∧
      ∀ k : E, k∈K → constrained H K*‖k‖^2≤energy H k := by
  letI : Nontrivial K := Submodule.nontrivial_iff_ne_bot.mpr hK
  have cont : Continuous (fun k : K => energy H (k:E)) := by unfold energy;fun_prop
  obtain ⟨u,hu,he,hm⟩ := sphereMin_attained cont
  have hnorm : ‖(u:E)‖=1 := hu
  refine ⟨?_,⟨u,u.2,hnorm,he⟩,?_⟩
  · change sphereMin _≤‖H‖
    rw [←he]
    exact (le_abs_self _).trans (by simpa [energy,hnorm] using abs_bilinear H (u:E) u)
  · intro k hk
    by_cases h : k=0
    · simp [h,energy]
    · have hn : 0<‖k‖ := norm_pos_iff.mpr h
      let v : K := ‖k‖⁻¹ • (⟨k,hk⟩ : K)
      have hv : ‖v‖=1 := by
        change ‖‖k‖⁻¹ • k‖=1
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
      have Hmin := hm v hv
      change constrained H K≤energy H (‖k‖⁻¹ • k) at Hmin
      rw [energy_smul,inv_pow,←div_eq_inv_mul] at Hmin
      exact (le_div_iff₀ (sq_pos_of_pos hn)).mp Hmin

end ProjectedEigenvalue
end

section
namespace ProjectedEigenvalue
open Set Metric Filter
open scoped InnerProductSpace Topology
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem cross_lower (H : E →L[ℝ] E) (x y : E) :
    -(‖H‖*‖x‖*‖y‖) ≤ ⟪H x,y⟫_ℝ :=
  (neg_le_neg (abs_bilinear H x y)).trans (neg_abs_le _)

theorem pointwise_estimate (H : E →L[ℝ] E) (A : E →L[ℝ] F)
    (K : Submodule ℝ E) (hker : K=LinearMap.ker A.toLinearMap) (hK : K≠⊥)
    {σ t : ℝ} (hs : 0<σ) (hσ : ∀ u ∈ Kᗮ, σ*‖u‖ ≤ ‖A u‖)
    (hD : 0<t*σ^2-2*‖H‖) (v : E) (hv : ‖v‖=1) :
    constrained H K ≤ energy H v+t*‖A v‖^2+‖H‖^2/(t*σ^2-2*‖H‖) := by
  let k := K.starProjection v
  let u := v-k
  have hk : k∈K := K.starProjection_apply_mem v
  have hu : u∈Kᗮ := K.sub_starProjection_mem_orthogonal v
  have hsum : k+u=v := by dsimp [u];abel
  have hAk : A k=0 := by rwa [hker] at hk
  have hAu : A u=A v := by simp [u,map_sub,hAk]
  have ho := (K.mem_orthogonal u).mp hu k hk
  have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_real ho
  rw [hsum,hv,one_mul] at hpy
  have hk1 : ‖k‖≤1 := (K.norm_starProjection_apply_le v).trans_eq hv
  obtain ⟨hmC,_,hl⟩ := constrained_facts H K hK
  have hμ := hl k hk
  have hku := cross_lower H k u
  have huk := cross_lower H u k
  have huu := cross_lower H u u
  change -(‖H‖*‖u‖*‖u‖)≤energy H u at huu
  have hex : energy H v=energy H k+⟪H k,u⟫_ℝ+⟪H u,k⟫_ℝ+energy H u := by
    rw [←hsum]
    simp only [energy,map_add,inner_add_left,inner_add_right]
    ring
  have hn := norm_nonneg H
  have hcross := mul_le_mul_of_nonneg_right hk1 (mul_nonneg hn (norm_nonneg u))
  have hm := mul_le_mul_of_nonneg_right hmC (sq_nonneg ‖u‖)
  have hmpy := congrArg (fun z:ℝ => constrained H K*z) hpy
  have hbase : constrained H K ≤ energy H v+2*‖H‖*‖u‖+2*‖H‖*‖u‖^2 := by
    nlinarith only [hex,hμ,hku,huk,huu,hcross,hm,hmpy]
  have ht : 0≤t := by by_contra! hc; linarith [mul_nonpos_of_nonpos_of_nonneg hc.le (sq_nonneg σ)]
  have hsing := hσ u hu
  rw [hAu] at hsing
  have hsq := mul_self_le_mul_self (mul_nonneg hs.le (norm_nonneg u)) hsing
  have hpen := mul_le_mul_of_nonneg_left hsq ht
  have hquad : 2*‖H‖*‖u‖-(t*σ^2-2*‖H‖)*‖u‖^2≤‖H‖^2/(t*σ^2-2*‖H‖) := by
    apply (le_div_iff₀ hD).mpr
    nlinarith only [sq_nonneg ((t*σ^2-2*‖H‖)*‖u‖-‖H‖)]
  nlinarith only [hbase,hpen,hquad]

theorem penalty_bounds [Nontrivial E] (H : E →L[ℝ] E) (A : E →L[ℝ] F)
    (hK : LinearMap.ker A.toLinearMap≠⊥)
    {σ t : ℝ} (hs : 0<σ) (hσ : ∀ u ∈ (LinearMap.ker A.toLinearMap)ᗮ, σ*‖u‖ ≤ ‖A u‖)
    (hD : 0<t*σ^2-2*‖H‖) :
    penalized H A t≤constrained H (LinearMap.ker A.toLinearMap) ∧
    constrained H (LinearMap.ker A.toLinearMap)≤penalized H A t+‖H‖^2/(t*σ^2-2*‖H‖) := by
  have cont : Continuous (fun x : E => energy H x+t*‖A x‖^2) := by unfold energy;fun_prop
  obtain ⟨v,hv,he,hm⟩ := sphereMin_attained cont
  obtain ⟨_,⟨k,hk,hkn,hke⟩,_⟩ := constrained_facts H _ hK
  have hzero : A k=0 := hk
  exact ⟨by simpa [penalized,hzero,hke] using hm k hkn,
    by simpa only [←he,penalized] using pointwise_estimate H A _ rfl hK hs hσ hD v hv⟩

end ProjectedEigenvalue
end

section
namespace ProjectedEigenvalue
open Set Metric Filter
open scoped InnerProductSpace Topology
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_conormal_bound (A : E →L[ℝ] F) :
    ∃ σ : ℝ, 0<σ ∧ ∀ u ∈ (LinearMap.ker A.toLinearMap)ᗮ, σ*‖u‖≤‖A u‖ := by
  let K := LinearMap.ker A.toLinearMap
  by_cases h : Kᗮ=⊥
  · refine ⟨1,zero_lt_one,?_⟩
    intro y hy
    change y∈Kᗮ at hy
    rw [h,Submodule.mem_bot] at hy
    simp [hy]
  · letI : Nontrivial Kᗮ := Submodule.nontrivial_iff_ne_bot.mpr h
    have cont : Continuous (fun y : Kᗮ => ‖A (y:E)‖) := by fun_prop
    obtain ⟨v,hv,he,hm⟩ := sphereMin_attained cont
    have hav : A (v:E)≠0 := by
      intro hz
      have hmem : (v:E)∈K := hz
      have ho := (K.mem_orthogonal v).mp v.2 v hmem
      have hcontr : ‖(v:E)‖^2=0 := by simpa only [real_inner_self_eq_norm_sq] using ho
      change ‖(v:E)‖=1 at hv
      rw [hv] at hcontr
      norm_num at hcontr
    refine ⟨‖A (v:E)‖,norm_pos_iff.mpr hav,?_⟩
    intro y hy
    by_cases hY : y=0
    · simp [hY]
    · have hn := norm_pos_iff.mpr hY
      let w : Kᗮ := ‖y‖⁻¹ • (⟨y,hy⟩ : Kᗮ)
      have hw : ‖w‖=1 := by
        change ‖‖y‖⁻¹ • y‖=1
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
      have hb := hm w hw
      rw [←he] at hb
      change ‖A (v:E)‖≤‖A (‖y‖⁻¹ • y)‖ at hb
      rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),←div_eq_inv_mul] at hb
      exact (le_div_iff₀ hn).mp hb

end ProjectedEigenvalue
end

section
namespace ProjectedEigenvalue
open Set Metric Filter
open scoped InnerProductSpace Topology
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial E]

theorem penalty_monotone (H : E →L[ℝ] E) (A : E →L[ℝ] F) : Monotone (penalized H A) := by
  have cont (r:ℝ) : Continuous (fun x : E => energy H x+r*‖A x‖^2) := by unfold energy;fun_prop
  intro s t hst
  obtain ⟨v,hv,he,_⟩ := sphereMin_attained (cont t)
  obtain ⟨_,_,_,hm⟩ := sphereMin_attained (cont s)
  exact (hm v hv).trans ((add_le_add_right (mul_le_mul_of_nonneg_right hst (sq_nonneg ‖A v‖)) _).trans_eq he)

theorem penalty_limit (H : E →L[ℝ] E) (A : E →L[ℝ] F) (hK : LinearMap.ker A.toLinearMap≠⊥) :
    Tendsto (penalized H A) atTop (𝓝 (constrained H (LinearMap.ker A.toLinearMap))) := by
  obtain ⟨σ,hs,hσ⟩ := exists_conormal_bound A
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  refine ⟨(‖H‖^2/ε+1+2*‖H‖)/σ^2,?_⟩
  intro t ht
  have ht' := (div_le_iff₀ (sq_pos_of_pos hs)).mp ht
  have hsmall : ‖H‖^2/ε<t*σ^2-2*‖H‖ := by linarith
  have hD : 0<t*σ^2-2*‖H‖ := (div_nonneg (sq_nonneg _) hε.le).trans_lt hsmall
  obtain ⟨hl,hu⟩ := penalty_bounds H A hK hs hσ hD
  have he : ‖H‖^2/(t*σ^2-2*‖H‖)<ε := by
    apply (div_lt_iff₀ hD).mpr
    simpa only [mul_comm ε] using (div_lt_iff₀ hε).mp hsmall
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hl)]
  linarith

end ProjectedEigenvalue
end

section
namespace ProjectedEigenvalue
open Set Metric Filter
open scoped InnerProductSpace Topology
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem sphere_spectral [Nontrivial E] (T : E →L[ℝ] E) (hT : IsSelfAdjoint T) :
    (∃ x:E, ‖x‖=1 ∧ T x=sphereMin (energy T) • x) ∧
      ∀ (a:ℝ) (x:E), x≠0 → T x=a • x → sphereMin (energy T)≤a := by
  have cont : Continuous (energy T) := by unfold energy;fun_prop
  obtain ⟨x,hx,he,hm⟩ := sphereMin_attained cont
  have hmin : IsMinOn T.reApplyInnerSelf (sphere 0 ‖x‖) x := by
    intro y hy
    change energy T x≤energy T y
    exact he.trans_le (hm y (by simpa [hx] using hy))
  have hsm := hT.eq_smul_self_of_isLocalExtrOn (Or.inl hmin.localize)
  have hrq : T.rayleighQuotient x=sphereMin (energy T) := by
    change energy T x/‖x‖^2=sphereMin (energy T)
    simpa [hx] using he
  refine ⟨⟨x,hx,by rwa [hrq] at hsm⟩,?_⟩
  intro a z hz haz
  have hpos := norm_pos_iff.mpr hz
  let w := ‖z‖⁻¹ • z
  have hw : ‖w‖=1 := by simp [w,norm_smul,hpos.ne']
  have hew : T w=a • w := by simp [w,haz,smul_smul,mul_comm]
  have hi := hm w hw
  simpa [energy,hew,real_inner_smul_left,real_inner_self_eq_norm_sq,hw] using hi

noncomputable def penaltyOperator (H : E →L[ℝ] E) (A : E →L[ℝ] F) (t:ℝ) : E →L[ℝ] E :=
  H+t • (A.adjoint.comp A)

theorem penaltyOperator_energy (H : E →L[ℝ] E) (A : E →L[ℝ] F) (t:ℝ) (x:E) :
    energy (penaltyOperator H A t) x=energy H x+t*‖A x‖^2 := by
  simp [penaltyOperator,energy,inner_add_left,real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left]

theorem penalty_spectral [Nontrivial E] (H : E →L[ℝ] E) (hH : IsSelfAdjoint H)
    (A : E →L[ℝ] F) (t : ℝ) :
    (∃ x:E, ‖x‖=1 ∧ (penaltyOperator H A t) x=penalized H A t • x) ∧
      ∀ (a:ℝ) (x:E), x≠0 → (penaltyOperator H A t) x=a • x → penalized H A t≤a := by
  have hT : IsSelfAdjoint (penaltyOperator H A t) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff'] at hH ⊢
    simp [penaltyOperator,hH]
  have henergy : energy (penaltyOperator H A t)=fun x => energy H x+t*‖A x‖^2 :=
    funext (penaltyOperator_energy H A t)
  simpa only [henergy,penalized] using sphere_spectral (penaltyOperator H A t) hT

end ProjectedEigenvalue
end

section
namespace ProjectedEigenvalue
open Set Metric Filter
open scoped InnerProductSpace Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

noncomputable def compression (H : E →L[ℝ] E) (K : Submodule ℝ E) : K →L[ℝ] K :=
  K.orthogonalProjectionOnto.comp (H.comp K.subtypeL)

theorem compression_spectral (H : E →L[ℝ] E) (hH : IsSelfAdjoint H) (K : Submodule ℝ E) (hK : K≠⊥) :
    (∃ x:K, ‖x‖=1 ∧ compression H K x=constrained H K • x) ∧
      ∀ (a:ℝ) (x:K), x≠0 → compression H K x=a • x → constrained H K≤a := by
  letI : Nontrivial K := Submodule.nontrivial_iff_ne_bot.mpr hK
  have hT : IsSelfAdjoint (compression H K) := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro x y
    change ⟪K.orthogonalProjectionOnto (H (x:E)),y⟫_ℝ=⟪x,K.orthogonalProjectionOnto (H (y:E))⟫_ℝ
    rw [K.inner_orthogonalProjectionOnto_eq_of_mem_left,K.inner_orthogonalProjectionOnto_eq_of_mem_right]
    exact hH.isSymmetric x y
  have henergy : energy (compression H K)=fun x : K => energy H (x:E) := by
    funext x
    exact K.inner_orthogonalProjectionOnto_eq_of_mem_right x (H (x:E))
  simpa only [henergy,constrained] using sphere_spectral (compression H K) hT

end ProjectedEigenvalue
end

theorem OMA.solution : type_of% @OMA.S_mo_342638.main := by
  intro E _ _ F _ _ _ _ H A hH
  dsimp only
  intro hK
  obtain ⟨_,⟨x,_,hx,_⟩,_⟩ := ProjectedEigenvalue.constrained_facts H _ hK
  have hx0 : x≠0 := by intro hz;simpa [hz] using hx
  letI : Nontrivial E := ⟨⟨x,0,hx0⟩⟩
  exact ⟨ProjectedEigenvalue.compression_spectral H hH _ hK,
    ProjectedEigenvalue.penalty_spectral H hH A,
    ProjectedEigenvalue.penalty_monotone H A,
    ProjectedEigenvalue.penalty_limit H A hK,
    ProjectedEigenvalue.exists_conormal_bound A,
    fun _ _ hs hσ hD => ProjectedEigenvalue.penalty_bounds H A hK hs hσ hD⟩
