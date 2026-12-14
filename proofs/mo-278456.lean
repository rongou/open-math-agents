import OMAStatements.S_mo_278456
import Mathlib

namespace OMA.P278456

open OMA.S_mo_278456

abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

noncomputable def pr (m : ℕ) : E m →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi fun i => EuclideanSpace.proj (𝕜 := ℝ) (i.castSucc)

noncomputable def ee (m : ℕ) : E m := EuclideanSpace.single (Fin.last m) 1

lemma pr_apply (m : ℕ) (x : E m) : pr m x = fun i => x i.castSucc := rfl

lemma pr_ee (m : ℕ) : pr m (ee m) = 0 := by
  funext i
  simp [pr_apply, ee, Fin.castSucc_ne_last]

lemma ee_last (m : ℕ) : ee m (Fin.last m) = 1 := by simp [ee]

lemma chart (m : ℕ) (U : Set (E m)) (x : E m) (V : Set (E m)) (hV : IsOpen V)
    (hx : x ∈ V ∩ closure U) (γ : (Fin m → ℝ) → ℝ) (hγ : ContDiff ℝ 1 γ) (L : E m ≃ₗᵢ[ℝ] E m)
    (hcl : closure U ∩ V = {y | y ∈ V ∧ γ (fun i => L y i.castSucc) ≤ L y (Fin.last m)}) :
    ∃ A ⊆ halfSpace m, ∃ φ : E m → E m,
      Set.InjOn φ A ∧ ContDiffOn ℝ 1 φ A ∧ x ∈ φ '' A ∧ φ '' A ⊆ closure U ∧
      (∀ B ⊆ A, (∃ O, IsOpen O ∧ B = O ∩ A) → ∃ O', IsOpen O' ∧ φ '' B = O' ∩ closure U) ∧
      ∀ t ∈ A, LinearIndependent ℝ (fun i => fderivWithin ℝ φ A t (EuclideanSpace.single i 1)) := by
  set e := ee m
  let S : E m → E m := fun t => t + γ (pr m t) • e
  let T : E m → E m := fun y => y - γ (pr m y) • e
  have prS : ∀ t, pr m (S t) = pr m t := by
    intro t; simp [S, map_add, map_smul, e, pr_ee]
  have prT : ∀ t, pr m (T t) = pr m t := by
    intro t; simp [T, map_sub, map_smul, e, pr_ee]
  have ST : ∀ y, S (T y) = y := by intro y; simp [S, prT, T]
  have TS : ∀ t, T (S t) = t := by intro t; simp [T, prS, S]
  let Φ : E m → E m := fun t => L.symm (S t)
  let Ψ : E m → E m := fun y => T (L y)
  have ΦΨ : ∀ y, Φ (Ψ y) = y := by intro y; simp [Φ, Ψ, ST]
  have ΨΦ : ∀ t, Ψ (Φ t) = t := by intro t; simp [Φ, Ψ, TS]
  have hSc : ContDiff ℝ 1 S :=
    contDiff_id.add ((hγ.comp (pr m).contDiff).smul contDiff_const)
  have hTc : ContDiff ℝ 1 T :=
    contDiff_id.sub ((hγ.comp (pr m).contDiff).smul contDiff_const)
  have hΦc : ContDiff ℝ 1 Φ := L.symm.contDiff.comp hSc
  have hΨc : Continuous Ψ := (hTc.continuous).comp L.continuous
  have lastΨ : ∀ y, Ψ y (Fin.last m) = L y (Fin.last m) - γ (fun i => L y i.castSucc) := by
    intro y; simp [Ψ, T, e, ee_last, pr_apply]
  set A := halfSpace m ∩ Φ ⁻¹' V with hA
  have himg : Set.image Φ = Set.preimage Ψ :=
    Set.image_eq_preimage_of_inverse (fun t => ΨΦ t) (fun y => ΦΨ y)
  have key : ∀ O : Set (E m), Φ '' (O ∩ A) = (Ψ ⁻¹' O ∩ V) ∩ closure U := by
    intro O
    rw [himg]
    ext y
    have h1 := congrArg (fun s => y ∈ s) hcl
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, eq_iff_iff] at h1
    simp only [Set.mem_preimage, Set.mem_inter_iff, hA, halfSpace, Set.mem_ofPred_eq, ΦΨ, lastΨ]
    constructor
    · rintro ⟨h0, h2, h3⟩
      exact ⟨⟨h0, h3⟩, (h1.2 ⟨h3, by linarith⟩).1⟩
    · rintro ⟨⟨h0, h3⟩, h2⟩
      exact ⟨h0, by linarith [(h1.1 ⟨h2, h3⟩).2], h3⟩
  -- derivative
  have hD : ∀ t, ∃ D : E m →L[ℝ] E m, HasFDerivAt Φ D t ∧ Function.Injective D := by
    intro t
    have hγd : HasFDerivAt (fun y => γ (pr m y)) ((fderiv ℝ γ (pr m t)).comp (pr m)) t :=
      ((hγ.differentiable (by norm_num)) (pr m t)).hasFDerivAt.comp t (pr m).hasFDerivAt
    have hS := (hasFDerivAt_id t).add (hγd.smul_const e)
    refine ⟨(L.symm.toContinuousLinearEquiv : E m →L[ℝ] E m).comp
      (ContinuousLinearMap.id ℝ (E m) + ((fderiv ℝ γ (pr m t)).comp (pr m)).smulRight e),
      (L.symm.toContinuousLinearEquiv : E m →L[ℝ] E m).hasFDerivAt.comp t hS, ?_⟩
    refine (injective_iff_map_eq_zero _).2 ?_
    intro v hv
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, add_apply,
      ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.smulRight_apply] at hv
    have hv' : v + (fderiv ℝ γ (pr m t)) (pr m v) • e = 0 := by
      have := congrArg L hv
      simpa using this
    have hp : pr m v = 0 := by
      have := congrArg (pr m) hv'
      simpa [map_add, map_smul, e, pr_ee] using this
    rw [hp, map_zero, zero_smul, add_zero] at hv'
    exact hv'
  have hHconv : Convex ℝ (halfSpace m) := by
    have : halfSpace m = {w | (0:ℝ) ≤ EuclideanSpace.proj (𝕜 := ℝ) (Fin.last m) w} := rfl
    rw [this]
    exact convex_halfSpace_ge (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last m)).isLinear 0
  have hHint : (interior (halfSpace m)).Nonempty := by
    refine ⟨e, mem_interior_iff_mem_nhds.2 ?_⟩
    have ho : IsOpen {w : E m | (0:ℝ) < EuclideanSpace.proj (𝕜 := ℝ) (Fin.last m) w} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last m)).continuous
    refine Filter.mem_of_superset (ho.mem_nhds ?_) (fun w hw => show (0:ℝ) ≤ w (Fin.last m) from le_of_lt hw)
    simp [e, ee_last]
  have huniq : UniqueDiffOn ℝ A :=
    (uniqueDiffOn_convex hHconv hHint).inter (hV.preimage hΦc.continuous)
  refine ⟨A, Set.inter_subset_left, Φ, ?_, hΦc.contDiffOn, ?_, ?_, ?_, ?_⟩
  · intro a _ b _ hab
    rw [← ΨΦ a, ← ΨΦ b, hab]
  · rw [← Set.univ_inter A, key]
    exact ⟨⟨trivial, hx.1⟩, hx.2⟩
  · rw [← Set.univ_inter A, key]
    exact Set.inter_subset_right
  · rintro B - ⟨O, hO, rfl⟩
    exact ⟨Ψ ⁻¹' O ∩ V, (hO.preimage hΨc).inter hV, key O⟩
  · intro t ht
    obtain ⟨D, hDt, hDi⟩ := hD t
    have hfd : fderivWithin ℝ Φ A t = D := hDt.hasFDerivWithinAt.fderivWithin (huniq t ht)
    rw [hfd]
    have hli := (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis.linearIndependent.map'
      D.toLinearMap (LinearMap.ker_eq_bot.2 hDi)
    have hfun : (fun i => D (EuclideanSpace.single i 1)) =
        ⇑(D : E m →ₗ[ℝ] E m) ∘ ⇑(EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis := by
      funext i
      simp [EuclideanSpace.basisFun_apply]
    rw [hfun]
    exact hli

end OMA.P278456

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_278456.main := by
  intro m _ U hUo _ hUne hC1
  refine ⟨hUne.mono subset_closure, ?_⟩
  intro x hx
  by_cases hxU : x ∈ U
  · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hUo x hxU
    refine OMA.P278456.chart m U x (Metric.ball x δ) Metric.isOpen_ball
      ⟨Metric.mem_ball_self hδ, hx⟩ (fun _ => x (Fin.last m) - δ) contDiff_const
      (LinearIsometryEquiv.refl ℝ _) ?_
    ext y
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, LinearIsometryEquiv.coe_refl, id_eq]
    constructor
    · rintro ⟨-, hy⟩
      refine ⟨hy, ?_⟩
      have h1 := PiLp.norm_apply_le (y - x) (Fin.last m)
      have h2 : ‖y - x‖ < δ := by rwa [← dist_eq_norm]
      have h3 : (y - x) (Fin.last m) = y (Fin.last m) - x (Fin.last m) := by simp
      rw [h3, Real.norm_eq_abs] at h1
      linarith [neg_abs_le (y (Fin.last m) - x (Fin.last m))]
    · rintro ⟨hy, -⟩
      exact ⟨subset_closure (hball hy), hy⟩
  · have hxf : x ∈ frontier U := by
      rw [frontier, hUo.interior_eq]; exact ⟨hx, hxU⟩
    obtain ⟨r, hr, γ, hγ, L, hU⟩ := hC1 x hxf
    refine OMA.P278456.chart m U x (Metric.ball x r) Metric.isOpen_ball
      ⟨Metric.mem_ball_self hr, hx⟩ γ hγ L ?_
    apply Set.Subset.antisymm
    · intro y hy
      refine ⟨hy.2, ?_⟩
      have hF : IsClosed {z : EuclideanSpace ℝ (Fin (m + 1)) |
          γ (fun i => L z i.castSucc) ≤ L z (Fin.last m)} :=
        isClosed_le (hγ.continuous.comp ((OMA.P278456.pr m).continuous.comp L.continuous))
          ((EuclideanSpace.proj (𝕜 := ℝ) (Fin.last m)).continuous.comp L.continuous)
      have hsub : U ∩ Metric.ball x r ⊆ {z : EuclideanSpace ℝ (Fin (m + 1)) |
          γ (fun i => L z i.castSucc) ≤ L z (Fin.last m)} := by
        rw [hU]; intro z hz; exact le_of_lt hz.2
      exact (closure_minimal hsub hF) (Metric.isOpen_ball.closure_inter hy)
    · rintro y ⟨hyV, hyle⟩
      refine ⟨?_, hyV⟩
      let p : ℝ → EuclideanSpace ℝ (Fin (m + 1)) := fun s => y + s • L.symm (OMA.P278456.ee m)
      have hpc : Continuous p := by fun_prop
      have hp0 : p 0 = y := by simp [p]
      have ht : Tendsto p (𝓝[>] 0) (𝓝 y) := by
        rw [← hp0]; exact (hpc.tendsto 0).mono_left nhdsWithin_le_nhds
      apply mem_closure_of_tendsto ht
      have hev1 : ∀ᶠ s in 𝓝[>] (0:ℝ), p s ∈ Metric.ball x r :=
        ht (Metric.isOpen_ball.mem_nhds hyV)
      filter_upwards [hev1, self_mem_nhdsWithin] with s hs1 hs2
      have hmem : p s ∈ U ∩ Metric.ball x r := by
        rw [hU]
        refine ⟨hs1, ?_⟩
        have hL : L (p s) = L y + s • OMA.P278456.ee m := by simp [p]
        rw [hL]
        simp only [Set.mem_Ioi] at hs2
        simp [OMA.P278456.ee, Fin.castSucc_ne_last]
        linarith
      exact hmem.1
