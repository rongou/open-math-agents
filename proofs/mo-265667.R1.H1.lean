import OMAReductions.R_mo_265667_R1

/-!
Credit: @bigdegenenergy (reduction R1 and this proof of step H1);
question by @huddster2000 (MathOverflow 265667).

Proof of H1: for `d ≤ 1` the set `diffOneZero d` is connected.  `d = 0` is a single point; for
`d = 1` the straight-line path `t ↦ t • (f, f')` stays inside the set.
-/

open Filter Topology BoundedContinuousFunction
open scoped RealInnerProductSpace

namespace MO265667H1Aux

open OMA.S_mo_265667

/-- A `C¹` self-map of a finite-dimensional real inner product space whose derivative is
"positive" at every point, and which is a bounded perturbation of the identity at infinity,
is a `C¹`-diffeomorphism. -/
lemma lemB {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [ProperSpace E] (ψ : E → E) (hψ : ContDiff ℝ 1 ψ)
    (hpos : ∀ x v, v ≠ 0 → 0 < ⟪v, fderiv ℝ ψ x v⟫)
    (hlim : Tendsto (fun x => ψ x - x) (cocompact E) (𝓝 0)) :
    ∃ e : E ≃ E, ⇑e = ψ ∧ ContDiff ℝ 1 e.symm := by
  have hcont : Continuous ψ := hψ.continuous
  have hinj_der : ∀ x, Function.Injective (fderiv ℝ ψ x) := by
    intro x
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    have := hpos x v hne
    rw [hv] at this
    simp at this
  have hker : ∀ x, LinearMap.ker (fderiv ℝ ψ x : E →ₗ[ℝ] E) = ⊥ := fun x =>
    LinearMap.ker_eq_bot.mpr (hinj_der x)
  have hsurj_der : ∀ x, LinearMap.range (fderiv ℝ ψ x : E →ₗ[ℝ] E) = ⊤ := by
    intro x
    have h1 : Function.Injective ((fderiv ℝ ψ x : E →L[ℝ] E) : E →ₗ[ℝ] E) := hinj_der x
    exact LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp h1)
  have hopen : IsOpenMap ψ := by
    rw [isOpenMap_iff_nhds_le]
    intro x
    have := (hψ.hasStrictFDerivAt (x := x) one_ne_zero).map_nhds_eq_of_surj (hsurj_der x)
    rw [this]
  have hinj : Function.Injective ψ := by
    intro x y hxy
    by_contra hne
    have hv : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    set v := y - x with hvdef
    let h : ℝ → ℝ := fun t => ⟪v, ψ (x + t • v)⟫
    have hd : ∀ t, HasDerivAt h ⟪v, fderiv ℝ ψ (x + t • v) v⟫ t := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ => x + t • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add x
      have h2 : HasDerivAt (fun t : ℝ => ψ (x + t • v)) (fderiv ℝ ψ (x + t • v) v) t :=
        (hψ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t h1
      have h3 := (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t h2
      exact h3
    have hmono : StrictMono h :=
      strictMono_of_deriv_pos (fun t => by rw [(hd t).deriv]; exact hpos _ _ hv)
    have hlt : h 0 < h 1 := hmono zero_lt_one
    have e0 : h 0 = ⟪v, ψ x⟫ := by simp [h]
    have e1 : h 1 = ⟪v, ψ y⟫ := by simp [h, hvdef]
    rw [e0, e1, hxy] at hlt
    exact lt_irrefl _ hlt
  have hclosed : IsClosed (Set.range ψ) := by
    have hprop : IsProperMap ψ := by
      rw [isProperMap_iff_tendsto_cocompact]
      refine ⟨hcont, ?_⟩
      have h1 : ∀ᶠ x in cocompact E, ‖ψ x - x‖ < 1 := by
        have := hlim.eventually (Metric.ball_mem_nhds (0 : E) one_pos)
        exact this.mono fun x hx => by simpa using hx
      have hn : Tendsto (fun x => ‖ψ x‖) (cocompact E) atTop := by
        refine tendsto_atTop_mono' _ (h1.mono fun x hx => ?_)
          (tendsto_atTop_add_const_right _ (-1) tendsto_norm_cocompact_atTop)
        have := norm_sub_norm_le x (ψ x)
        rw [norm_sub_rev] at this
        show ‖x‖ + -1 ≤ ‖ψ x‖
        linarith
      have hcb : Tendsto ψ (cocompact E) (Bornology.cobounded E) := by
        rw [← comap_norm_atTop, tendsto_comap_iff]
        exact hn
      rwa [Metric.cobounded_eq_cocompact] at hcb
    have := hprop.isClosedMap _ isClosed_univ
    simpa using this
  have hsurj : Function.Surjective ψ := by
    have hclopen : IsClopen (Set.range ψ) := ⟨hclosed, hopen.isOpen_range⟩
    have hall := hclopen.eq_univ (Set.range_nonempty ψ)
    intro y
    have : y ∈ Set.range ψ := by rw [hall]; trivial
    exact this
  let e : E ≃ E := Equiv.ofBijective ψ ⟨hinj, hsurj⟩
  have he : ⇑e = ψ := rfl
  let H : E ≃ₜ E := e.toHomeomorphOfContinuousOpen hcont hopen
  refine ⟨e, he, ?_⟩
  have hH : ⇑H = ψ := rfl
  have key := H.contDiff_symm (f₀' := fun x => ContinuousLinearEquiv.ofBijective
      (fderiv ℝ ψ x) (hker x) (hsurj_der x)) (n := 1)
    (fun a => by
      rw [hH]
      exact (hψ.differentiable one_ne_zero a).hasFDerivAt) (by rw [hH]; exact hψ)
  exact key

/-- In dimension one, the derivative of a `C¹` diffeomorphism that tends to the identity at infinity
is positive. -/
lemma pos_of_diffeo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [ProperSpace E] (hfin : Module.finrank ℝ E = 1)
    (φ : E ≃ E) (h1 : ContDiff ℝ 1 φ) (h2 : ContDiff ℝ 1 φ.symm)
    (hlim : Tendsto (fun x => fderiv ℝ φ x - ContinuousLinearMap.id ℝ E) (cocompact E) (𝓝 0)) :
    ∀ x v, v ≠ 0 → 0 < ⟪v, fderiv ℝ φ x v⟫ := by
  intro x₁ v hv
  haveI : Nontrivial E := ⟨⟨v, 0, hv⟩⟩
  have hvpos : 0 < ⟪v, v⟫ := real_inner_self_pos.mpr hv
  let g : E → ℝ := fun x => ⟪v, fderiv ℝ φ x v⟫
  have hg : Continuous g :=
    continuous_const.inner ((h1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hne : ∀ x, g x ≠ 0 := by
    intro x
    have hcomp := ((h2.differentiable one_ne_zero (φ x)).hasFDerivAt).comp x
      (h1.differentiable one_ne_zero x).hasFDerivAt
    have e : (φ.symm ∘ φ) = id := funext (by simp)
    rw [e] at hcomp
    have hu := (hasFDerivAt_id (𝕜 := ℝ) x).unique hcomp
    have hLv : fderiv ℝ φ x v ≠ 0 := by
      intro h0
      have := congrArg (fun L => L v) hu
      simp [h0] at this
      exact hv this
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp hfin (fderiv ℝ φ x v)
    have hc0 : c ≠ 0 := by
      rintro rfl
      apply hLv
      rw [← hc]; simp
    show ⟪v, fderiv ℝ φ x v⟫ ≠ 0
    rw [← hc, inner_smul_right]
    exact mul_ne_zero hc0 hvpos.ne'
  have hT : Tendsto (fun x => ⟪v, (fderiv ℝ φ x - ContinuousLinearMap.id ℝ E) v⟫)
      (cocompact E) (𝓝 0) := by
    have hT0 : Tendsto (fun x => (fderiv ℝ φ x - ContinuousLinearMap.id ℝ E) v)
        (cocompact E) (𝓝 0) := by
      have := ((ContinuousLinearMap.apply ℝ E v).continuous.tendsto 0).comp hlim
      have h0 : (ContinuousLinearMap.apply ℝ E v) 0 = 0 := map_zero _
      rw [h0] at this
      exact this
    simpa using (tendsto_const_nhds (x := v)).inner hT0
  have hgeq : ∀ x, g x = ⟪v, (fderiv ℝ φ x - ContinuousLinearMap.id ℝ E) v⟫ + ⟪v, v⟫ := by
    intro x
    simp [g, inner_sub_right]
  have hev : ∀ᶠ x in cocompact E, 0 < g x := by
    have := hT.eventually (lt_mem_nhds (a := (-⟪v, v⟫)) (b := 0) (by linarith))
    exact this.mono fun x hx => by rw [hgeq]; linarith
  obtain ⟨x₀, hx₀⟩ := hev.exists
  by_contra hcon
  have hlt : g x₁ < 0 := lt_of_le_of_ne (not_lt.mp hcon) (hne x₁)
  obtain ⟨z, -, hz⟩ := isPreconnected_univ.intermediate_value (Set.mem_univ x₁)
    (Set.mem_univ x₀) hg.continuousOn ⟨hlt.le, hx₀.le⟩
  exact hne z hz

lemma zero_mem (d : ℕ) : (0 : _) ∈ diffOneZero d := by
  refine ⟨Equiv.refl _, contDiff_id, contDiff_id, ?_, ?_, ?_, ?_⟩
  · intro x; simp
  · intro x; simp
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds

set_option synthInstance.maxHeartbeats 400000 in
lemma smul_mem (p : _) (hp : p ∈ diffOneZero 1) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    s • p ∈ diffOneZero 1 := by
  obtain ⟨φ, h1, h2, hp1, hp2, ht1, ht2⟩ := hp
  let ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x => x + s • (φ x - x)
  have hψ : ContDiff ℝ 1 ψ := contDiff_id.add ((h1.sub contDiff_id).const_smul s)
  have hder : ∀ x, fderiv ℝ ψ x = ContinuousLinearMap.id ℝ _ +
      s • (fderiv ℝ φ x - ContinuousLinearMap.id ℝ _) := by
    intro x
    have := (hasFDerivAt_id x).add
      (((h1.differentiable one_ne_zero x).hasFDerivAt.sub (hasFDerivAt_id x)).const_smul s)
    exact this.fderiv
  have hfun2 : (fun x => p.2 x) = fun x => fderiv ℝ φ x - ContinuousLinearMap.id ℝ _ :=
    funext hp2
  have hlim' : Tendsto (fun x => fderiv ℝ φ x - ContinuousLinearMap.id ℝ _)
      (cocompact (EuclideanSpace ℝ (Fin 1))) (𝓝 0) := by
    rw [← hfun2]; exact ht2
  have hfun1 : (fun x => p.1 x) = fun x => φ x - x := funext hp1
  have hlim1 : Tendsto (fun x => φ x - x) (cocompact (EuclideanSpace ℝ (Fin 1))) (𝓝 0) := by
    rw [← hfun1]; exact ht1
  have hgpos := pos_of_diffeo (by simp) φ h1 h2 hlim'
  have hpos : ∀ x v, v ≠ 0 → 0 < ⟪v, fderiv ℝ ψ x v⟫ := by
    intro x v hv
    have hg := hgpos x v hv
    have hn : 0 < ⟪v, v⟫ := real_inner_self_pos.mpr hv
    rw [hder]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, inner_add_right,
      inner_smul_right, inner_sub_right]
    nlinarith [mul_nonneg hs0 hg.le, mul_nonneg (sub_nonneg.mpr hs1) hn.le]
  have hlimψ : Tendsto (fun x => ψ x - x) (cocompact (EuclideanSpace ℝ (Fin 1))) (𝓝 0) := by
    have := hlim1.const_smul s
    simpa [ψ] using this
  obtain ⟨e, he, hesymm⟩ := lemB ψ hψ hpos hlimψ
  refine ⟨e, by rw [he]; exact hψ, hesymm, ?_, ?_, ?_, ?_⟩
  · intro x
    show s • p.1 x = e x - x
    rw [he, hp1]
    simp [ψ]
  · intro x
    show s • p.2 x = fderiv ℝ e x - ContinuousLinearMap.id ℝ _
    rw [he, hder, hp2]
    simp
  · show Tendsto (fun x => s • p.1 x) _ _
    simpa using ht1.const_smul s
  · show Tendsto (fun x => s • p.2 x) _ _
    have h := ht2.const_smul s
    refine h.mono_right (le_of_eq ?_)
    congr 1
    first
      | exact smul_zero _
      | (ext v; simp)
      | simp

set_option synthInstance.maxHeartbeats 400000 in
lemma conn1 : IsConnected (diffOneZero 1) := by
  refine ⟨⟨0, zero_mem 1⟩, ?_⟩
  refine isPreconnected_of_forall (0 : _) ?_
  intro p hp
  refine ⟨(fun s : ℝ => s • p) '' Set.Icc 0 1, ?_, ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩,
    ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩, isPreconnected_Icc.image _ (by fun_prop)⟩
  · rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
    exact smul_mem p hp s hs0 hs1
  · show (0 : ℝ) • p = 0
    exact Prod.ext (BoundedContinuousFunction.ext fun x => by simp)
      (BoundedContinuousFunction.ext fun x => by
        first | exact zero_smul ℝ _ | (ext v; simp) | simp)
  · show (1 : ℝ) • p = p
    exact Prod.ext (BoundedContinuousFunction.ext fun x => by simp)
      (BoundedContinuousFunction.ext fun x => by simp)

lemma conn0 : IsConnected (diffOneZero 0) := by
  refine ⟨⟨0, zero_mem 0⟩, ?_⟩
  apply Set.Subsingleton.isPreconnected
  intro p _ q _
  haveI : Subsingleton (EuclideanSpace ℝ (Fin 0)) := ⟨fun a b => by ext i; exact i.elim0⟩
  exact Prod.ext (BoundedContinuousFunction.ext fun x => Subsingleton.elim _ _)
    (BoundedContinuousFunction.ext fun x => ContinuousLinearMap.ext fun v => Subsingleton.elim _ _)

end MO265667H1Aux

theorem OMA.solution : OMA.R_mo_265667_R1.H1 := by
  intro d hd
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl
  · exact MO265667H1Aux.conn0
  · exact MO265667H1Aux.conn1
