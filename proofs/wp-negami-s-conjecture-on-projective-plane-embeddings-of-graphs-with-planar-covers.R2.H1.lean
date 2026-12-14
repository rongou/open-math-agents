import OMAReductions.R_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers_R2

-- Credit: @bigdegenenergy

open Set

namespace NegamiLift

open OMA.S_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers

private abbrev q : Sphere → ProjectivePlane := Quotient.mk antipodal

private lemma sphere_ne_neg (x : Sphere) : x ≠ -x := by
  intro h
  have h1 : (x : Space) = -(x : Space) := congrArg Subtype.val h
  have h2 : (x : Space) = 0 := by
    have : (2 : ℝ) • (x : Space) = 0 := by
      rw [two_smul]
      calc (x : Space) + (x : Space) = -(x : Space) + (x : Space) := by nth_rw 1 [h1]
        _ = 0 := neg_add_cancel _
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  have h3 : ‖(x : Space)‖ = 1 := by simp [Sphere]
  rw [h2, norm_zero] at h3
  norm_num at h3

private lemma q_neg (x : Sphere) : q (-x) = q x :=
  Quotient.sound (Or.inr (by simp))

private lemma q_eq_iff (x y : Sphere) : q x = q y ↔ x = y ∨ x = -y := by
  constructor
  · intro h
    rcases Quotient.exact h with h1 | h2
    · exact Or.inl (Subtype.ext h1)
    · exact Or.inr (Subtype.ext (by simpa using h2))
  · rintro (rfl | rfl)
    · rfl
    · exact q_neg y

private inductive Sign : Type
  | pos
  | neg
  deriving DecidableEq

private def Sign.mul : Sign → Sign → Sign
  | .pos, s => s
  | .neg, .pos => .neg
  | .neg, .neg => .pos

private instance : Group Sign where
  mul := Sign.mul
  one := .pos
  inv := id
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul_cancel a := by cases a <;> rfl

private instance : Finite Sign :=
  Finite.of_injective (fun s => match s with | .pos => false | .neg => true)
    (fun a b h => by cases a <;> cases b <;> simp_all)

private noncomputable instance : MulAction Sign Sphere where
  smul s x := match s with | .pos => x | .neg => -x
  one_smul _ := rfl
  mul_smul a b x := by
    cases a <;> cases b <;> simp [HSMul.hSMul, SMul.smul, HMul.hMul, Mul.mul, Sign.mul]

private instance : ContinuousConstSMul Sign Sphere where
  continuous_const_smul s := by
    cases s
    · exact continuous_id
    · exact continuous_neg

private instance : ProperlyDiscontinuousSMul Sign Sphere where
  finite_disjoint_inter_image _ _ := Set.toFinite _

private instance : IsCancelSMul Sign Sphere where
  left_cancel' a x y h := by
    cases a
    · exact h
    · exact neg_injective h
  right_cancel' a b x h := by
    cases a <;> cases b
    · rfl
    · exact absurd h (sphere_ne_neg x)
    · exact absurd h.symm (sphere_ne_neg x)
    · rfl

private lemma isCoveringMap_q : IsCoveringMap q := by
  have hq : Topology.IsQuotientMap q := isQuotientMap_quotient_mk'
  have horb : ∀ {e₁ e₂ : Sphere}, q e₁ = q e₂ ↔ e₁ ∈ MulAction.orbit Sign e₂ := by
    intro e₁ e₂
    rw [q_eq_iff, MulAction.mem_orbit_iff]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨.pos, rfl⟩
      · exact ⟨.neg, rfl⟩
    · rintro ⟨s, rfl⟩
      cases s
      · exact Or.inl rfl
      · exact Or.inr rfl
  exact (hq.isQuotientCoveringMap_of_properlyDiscontinuousSMul (G := Sign) horb).isCoveringMap

private lemma lift_from_left (γ : Interval → ProjectivePlane) (hγ : Continuous γ)
    (x₀ : Sphere) (hx₀ : q x₀ = γ leftEnd) :
    ∃ Γ : Interval → Sphere, Continuous Γ ∧ (∀ t, q (Γ t) = γ t) ∧ Γ leftEnd = x₀ := by
  let γc : C(unitInterval, ProjectivePlane) := ⟨γ, hγ⟩
  let Γc := isCoveringMap_q.liftPath γc x₀ hx₀.symm
  refine ⟨Γc, Γc.continuous, ?_, ?_⟩
  · intro t
    exact congrFun (isCoveringMap_q.liftPath_lifts γc x₀ hx₀.symm) t
  · exact isCoveringMap_q.liftPath_zero γc x₀ hx₀.symm

private lemma lift_from_right (γ : Interval → ProjectivePlane) (hγ : Continuous γ)
    (x₁ : Sphere) (hx₁ : q x₁ = γ rightEnd) :
    ∃ Γ : Interval → Sphere, Continuous Γ ∧ (∀ t, q (Γ t) = γ t) ∧ Γ rightEnd = x₁ := by
  have hsymm_cont : Continuous (unitInterval.symm : Interval → Interval) := by
    fun_prop
  have hγ_rev : Continuous (fun t : Interval => γ (unitInterval.symm t)) := hγ.comp hsymm_cont
  have hx₁' : q x₁ = γ (unitInterval.symm leftEnd) := by
    have : unitInterval.symm leftEnd = rightEnd := by
      ext; simp [leftEnd, rightEnd, unitInterval.symm]
    rw [this]; exact hx₁
  rcases lift_from_left (fun t => γ (unitInterval.symm t)) hγ_rev x₁ hx₁' with
    ⟨Γr, hΓr_cont, hΓr_lift, hΓr_zero⟩
  refine ⟨fun t => Γr (unitInterval.symm t), hΓr_cont.comp hsymm_cont, ?_, ?_⟩
  · intro t
    rw [hΓr_lift (unitInterval.symm t)]
    have : unitInterval.symm (unitInterval.symm t) = t := unitInterval.symm_symm t
    rw [this]
  · have : unitInterval.symm rightEnd = leftEnd := by
      ext; simp [leftEnd, rightEnd, unitInterval.symm]
    dsimp only
    rw [this]; exact hΓr_zero

private lemma lift_unique {Γ₁ Γ₂ : Interval → Sphere}
    (h₁ : Continuous Γ₁) (h₂ : Continuous Γ₂) (hq : ∀ t, q (Γ₁ t) = q (Γ₂ t))
    {t₀ : Interval} (ht₀ : Γ₁ t₀ = Γ₂ t₀) : Γ₁ = Γ₂ :=
  isCoveringMap_q.eq_of_comp_eq h₁ h₂ (funext hq) t₀ ht₀

private instance : Fact (Module.finrank ℝ Space = 2 + 1) :=
  ⟨by simp [Space]⟩

private lemma sphere_nonempty : Nonempty Sphere := by
  refine ⟨⟨EuclideanSpace.single 0 (1 : ℝ), ?_⟩⟩
  rw [Metric.mem_sphere, dist_zero_right]
  simp

private lemma singleton_empty_interior (x : Sphere) : interior ({x} : Set Sphere) = ∅ := by
  ext z
  simp only [mem_empty_iff_false, iff_false]
  intro hz
  rcases mem_singleton_iff.mp (interior_subset hz) with rfl
  let φ := stereographic' 2 (-z)
  have hx_src : z ∈ φ.source := by
    rw [stereographic'_source]
    exact sphere_ne_neg z
  have hφ_symm_cont : Continuous φ.symm :=
    continuousOn_univ.mp (by simpa [φ, stereographic'_target] using φ.symm.continuousOn)
  have hopen : IsOpen (φ.symm ⁻¹' interior ({z} : Set Sphere)) :=
    isOpen_interior.preimage hφ_symm_cont
  have hmem : φ z ∈ φ.symm ⁻¹' interior ({z} : Set Sphere) := by
    change φ.symm (φ z) ∈ interior ({z} : Set Sphere)
    rw [φ.left_inv hx_src]
    exact hz
  rcases Metric.isOpen_iff.mp hopen (φ z) hmem with ⟨r, hr, hball⟩
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (r / 2)
  have hv_norm : ‖v‖ = r / 2 := by
    simp [v, hr.le]
  have hy_ball : φ z + v ∈ Metric.ball (φ z) r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hv_norm]
    linarith
  have hy_eq : φ.symm (φ z + v) = z := mem_singleton_iff.mp (interior_subset (hball hy_ball))
  have htarget : φ z + v ∈ φ.target := by simp [φ, stereographic'_target]
  have hxv : φ z + v = φ z := by
    calc φ z + v = φ (φ.symm (φ z + v)) := (φ.right_inv htarget).symm
      _ = φ z := by rw [hy_eq]
  have hv0 : v = 0 := add_left_cancel (hxv.trans (add_zero (φ z)).symm)
  rw [hv0, norm_zero] at hv_norm
  linarith

private lemma arc_empty_interior (γ : Interval → Sphere)
    (hcont : Continuous γ) (hinj : Function.Injective γ) :
    interior (range γ) = ∅ := by
  ext x
  simp only [mem_empty_iff_false, iff_false]
  intro hx
  let φ := stereographic' 2 (-x)
  have hx_src : x ∈ φ.source := by
    rw [stereographic'_source]
    exact sphere_ne_neg x
  have hφ_symm_cont : Continuous φ.symm :=
    continuousOn_univ.mp (by simpa [φ, stereographic'_target] using φ.symm.continuousOn)
  have hopen : IsOpen (φ.symm ⁻¹' interior (range γ)) :=
    isOpen_interior.preimage hφ_symm_cont
  have hmem : φ x ∈ φ.symm ⁻¹' interior (range γ) := by
    change φ.symm (φ x) ∈ interior (range γ)
    rw [φ.left_inv hx_src]
    exact hx
  rcases Metric.isOpen_iff.mp hopen (φ x) hmem with ⟨r, hr, hball⟩
  let s : ℝ := r / 2
  have hs : 0 < s := half_pos hr
  have hs_lt : s < r := by dsimp only [s]; linarith
  let e0 : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 0 (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 1 (1 : ℝ)
  let circleVec : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ =>
    (s * Real.cos θ) • e0 + (s * Real.sin θ) • e1
  let c : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ => φ x + circleVec θ
  have hc_cont : Continuous c :=
    continuous_const.add
      (((continuous_const.mul Real.continuous_cos).smul continuous_const).add
        ((continuous_const.mul Real.continuous_sin).smul continuous_const))
  have hc_ball : ∀ θ, c θ ∈ Metric.ball (φ x) r := by
    intro θ
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    have hnorm : ‖circleVec θ‖ = s := by
      rw [EuclideanSpace.norm_eq]
      simp only [circleVec, e0, e1, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, PiLp.single_apply, Fin.isValue, ite_true,
        (by decide : (1 : Fin 2) ≠ 0), (by decide : (0 : Fin 2) ≠ 1), ite_false,
        mul_one, mul_zero, add_zero, zero_add, Real.norm_eq_abs, sq_abs]
      have hsq : (s * Real.cos θ) ^ 2 + (s * Real.sin θ) ^ 2 = s ^ 2 := by
        calc (s * Real.cos θ) ^ 2 + (s * Real.sin θ) ^ 2
            = s ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
          _ = s ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
          _ = s ^ 2 := mul_one _
      rw [hsq, Real.sqrt_sq hs.le]
    rw [hnorm]
    exact hs_lt
  have hc_ne_add_pi : ∀ θ, c θ ≠ c (θ + Real.pi) := by
    intro θ h
    have hcv : circleVec θ = circleVec (θ + Real.pi) := add_left_cancel h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp 0) hcv
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp 1) hcv
    simp only [circleVec, e0, e1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply, Fin.isValue, ite_true,
      (by decide : (1 : Fin 2) ≠ 0), (by decide : (0 : Fin 2) ≠ 1), ite_false,
      mul_one, mul_zero, add_zero, zero_add, Real.cos_add_pi, Real.sin_add_pi, mul_neg] at h0 h1
    have hcos : Real.cos θ = 0 := by nlinarith
    have hsin : Real.sin θ = 0 := by nlinarith
    have h1' := Real.cos_sq_add_sin_sq θ
    rw [hcos, hsin] at h1'
    norm_num at h1'
  have hc_two_pi : c (Real.pi + Real.pi) = c 0 := by
    simp only [c, circleVec, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi, Real.sin_pi,
      Real.cos_zero, Real.sin_zero, neg_neg, neg_zero]
  let ψ : ℝ → Sphere := fun θ => φ.symm (c θ)
  have hψ_cont : Continuous ψ := hφ_symm_cont.comp hc_cont
  have hψ_mem : ∀ θ, ψ θ ∈ range γ := fun θ => interior_subset (hball (hc_ball θ))
  let fI : ℝ → Interval := fun θ => Classical.choose (hψ_mem θ)
  have hfI_spec : ∀ θ, γ (fI θ) = ψ θ := fun θ => Classical.choose_spec (hψ_mem θ)
  have hγ_emb : Topology.IsEmbedding γ := (hcont.isClosedEmbedding hinj).toIsEmbedding
  have hfI_cont : Continuous fI := by
    have hcomp : γ ∘ fI = ψ := funext hfI_spec
    rw [hγ_emb.continuous_iff, hcomp]
    exact hψ_cont
  let f : ℝ → ℝ := fun θ => (fI θ : ℝ)
  have hf_cont : Continuous f := continuous_subtype_val.comp hfI_cont
  have hf_ne : ∀ θ, f θ ≠ f (θ + Real.pi) := by
    intro θ h
    have hI : fI θ = fI (θ + Real.pi) := Subtype.ext h
    have hψ_eq : ψ θ = ψ (θ + Real.pi) := by rw [← hfI_spec, ← hfI_spec, hI]
    have ht1 : c θ ∈ φ.target := by simp [φ, stereographic'_target]
    have ht2 : c (θ + Real.pi) ∈ φ.target := by simp [φ, stereographic'_target]
    have hc_eq : c θ = c (θ + Real.pi) := by
      calc c θ = φ (φ.symm (c θ)) := (φ.right_inv ht1).symm
        _ = φ (φ.symm (c (θ + Real.pi))) := congrArg φ hψ_eq
        _ = c (θ + Real.pi) := φ.right_inv ht2
    exact hc_ne_add_pi θ hc_eq
  have hf_two_pi : f (Real.pi + Real.pi) = f 0 := by
    have hψ_eq : ψ (Real.pi + Real.pi) = ψ 0 := congrArg φ.symm hc_two_pi
    have hγ_eq : γ (fI (Real.pi + Real.pi)) = γ (fI 0) := by
      rw [hfI_spec, hfI_spec, hψ_eq]
    exact congrArg Subtype.val (hinj hγ_eq)
  let g : ℝ → ℝ := fun θ => f θ - f (θ + Real.pi)
  have hg_cont : Continuous g := hf_cont.sub (hf_cont.comp (continuous_id.add continuous_const))
  have hg_pi : g Real.pi = -g 0 := by
    simp only [g, hf_two_pi, zero_add]
    ring
  have hzero : ∃ θ ∈ Icc (0 : ℝ) Real.pi, g θ = 0 := by
    rcases le_total (g 0) 0 with h0 | h0
    · have hmem0 : (0 : ℝ) ∈ Icc (g 0) (g Real.pi) := ⟨h0, by linarith⟩
      exact intermediate_value_Icc Real.pi_pos.le hg_cont.continuousOn hmem0
    · have hmem0 : (0 : ℝ) ∈ Icc (g Real.pi) (g 0) := ⟨by linarith, h0⟩
      exact intermediate_value_Icc' Real.pi_pos.le hg_cont.continuousOn hmem0
  rcases hzero with ⟨θ, _, hgθ⟩
  exact hf_ne θ (sub_eq_zero.mp hgθ)

private lemma closed_empty_interior_union {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hAc : IsClosed A) (hAi : interior A = ∅) (hBc : IsClosed B) (hBi : interior B = ∅) :
    IsClosed (A ∪ B) ∧ interior (A ∪ B) = ∅ := by
  refine ⟨hAc.union hBc, ?_⟩
  ext x
  simp only [mem_empty_iff_false, iff_false]
  intro hx
  let U := interior (A ∪ B)
  have hU_open : IsOpen U := isOpen_interior
  have hU_sub : U ⊆ A ∪ B := interior_subset
  have hUA_open : IsOpen (U \ A) := hU_open.sdiff hAc
  have hUA_sub : U \ A ⊆ B := by
    intro y hy
    rcases hU_sub hy.1 with hA | hB
    · exact absurd hA hy.2
    · exact hB
  have hUA_empty : U \ A = ∅ := by
    have : U \ A ⊆ interior B := interior_maximal hUA_sub hUA_open
    rw [hBi] at this
    exact subset_empty_iff.mp this
  have hU_subA : U ⊆ A := sdiff_eq_empty.mp hUA_empty
  have : U ⊆ interior A := interior_maximal hU_subA hU_open
  rw [hAi] at this
  exact this hx

private lemma exists_outside_finite_closed {ι : Type*} [Finite ι]
    (F : ι → Set Sphere) (hclosed : ∀ i, IsClosed (F i)) (hint : ∀ i, interior (F i) = ∅) :
    ∃ z0 : Sphere, ∀ i, z0 ∉ F i := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hfin : ∀ s : Finset ι,
      IsClosed (⋃ i ∈ s, F i) ∧ interior (⋃ i ∈ s, F i) = ∅ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact closed_empty_interior_union (hclosed a) (hint a) ih.1 ih.2
  have huniv := hfin Finset.univ
  have hne : (⋃ i ∈ (Finset.univ : Finset ι), F i) ≠ univ := by
    intro heq
    have := huniv.2
    rw [heq, interior_univ] at this
    rcases sphere_nonempty with ⟨x⟩
    have : x ∈ (∅ : Set Sphere) := this ▸ mem_univ x
    exact this
  rcases (ne_univ_iff_exists_notMem _).mp hne with ⟨z0, hz0⟩
  refine ⟨z0, fun i hi => hz0 ?_⟩
  exact mem_biUnion (Finset.mem_univ i) hi

private lemma embeds_sphere_to_plane {W : Type} [Finite W] (H : SimpleGraph W)
    (hEmb : Embeds (X := Sphere) H) :
    Embeds (X := EuclideanSpace ℝ (Fin 2)) H := by
  classical
  rcases hEmb with ⟨pH, arcH, harc, hinter⟩
  let ι := W ⊕ H.edgeSet
  have : Finite H.edgeSet := Subtype.finite
  have : Finite ι := inferInstance
  let F : ι → Set Sphere := Sum.elim (fun w => {pH w}) (fun e => range (arcH e))
  have hclosed : ∀ i, IsClosed (F i) := by
    rintro (w | e)
    · exact isClosed_singleton
    · exact (isCompact_range (harc e).1).isClosed
  have hint : ∀ i, interior (F i) = ∅ := by
    rintro (w | e)
    · exact singleton_empty_interior (pH w)
    · exact arc_empty_interior (arcH e) (harc e).1 (harc e).2.1
  rcases exists_outside_finite_closed F hclosed hint with ⟨z0, hz0⟩
  have hp_ne : ∀ w, pH w ≠ z0 := fun w h => hz0 (Sum.inl w) h.symm
  have harc_ne : ∀ e t, arcH e t ≠ z0 := fun e t h => hz0 (Sum.inr e) ⟨t, h⟩
  let φ := stereographic' 2 z0
  have hp_src : ∀ w, pH w ∈ φ.source := fun w => by
    rw [stereographic'_source]; exact hp_ne w
  have harc_src : ∀ e t, arcH e t ∈ φ.source := fun e t => by
    rw [stereographic'_source]; exact harc_ne e t
  let pP : W ↪ EuclideanSpace ℝ (Fin 2) :=
    ⟨fun w => φ (pH w), fun w₁ w₂ h => pH.injective (φ.injOn (hp_src w₁) (hp_src w₂) h)⟩
  let arcP : H.edgeSet → Interval → EuclideanSpace ℝ (Fin 2) := fun e t => φ (arcH e t)
  refine ⟨pP, arcP, ?_, ?_⟩
  · intro e
    rcases harc e with ⟨hcont, hinj, hends, hvert⟩
    refine ⟨φ.continuousOn.comp_continuous hcont (harc_src e),
      fun t₁ t₂ h => hinj (φ.injOn (harc_src e t₁) (harc_src e t₂) h), ?_, ?_⟩
    · calc ({φ (arcH e leftEnd), φ (arcH e rightEnd)} : Set _)
          = φ '' {arcH e leftEnd, arcH e rightEnd} := by simp [image_pair]
        _ = φ '' (pH '' {w | w ∈ e.val}) := by rw [hends]
        _ = pP '' {w | w ∈ e.val} := by
            rw [image_image]; rfl
    · rintro y ⟨⟨t, rfl⟩, ⟨w, hw⟩⟩
      have hEq : arcH e t = pH w := φ.injOn (harc_src e t) (hp_src w) hw.symm
      have hmem : arcH e t ∈ range (arcH e) ∩ range pH := ⟨⟨t, rfl⟩, ⟨w, hEq.symm⟩⟩
      rcases hvert hmem with ⟨w', hw', hpw'⟩
      exact ⟨w', hw', by change φ (pH w') = φ (arcH e t); rw [hpw']⟩
  · intro e f hef
    rintro y ⟨⟨t, rfl⟩, ⟨s, hs⟩⟩
    have hEq : arcH e t = arcH f s := φ.injOn (harc_src e t) (harc_src f s) hs.symm
    have hmem : arcH e t ∈ range (arcH e) ∩ range (arcH f) := ⟨⟨t, rfl⟩, ⟨s, hEq.symm⟩⟩
    rcases hinter e f hef hmem with ⟨w, hw, hpw⟩
    exact ⟨w, hw, by change φ (pH w) = φ (arcH e t); rw [hpw]⟩

private lemma leftEnd_ne_rightEnd : leftEnd ≠ rightEnd := by
  intro h
  have : (0 : ℝ) = 1 := congrArg Subtype.val h
  norm_num at this

private theorem lift_projective_to_planar_cover :
    ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      Embeds (X := ProjectivePlane) G → HasFinitePlanarCover G := by
  classical
  intro V _ G ⟨p, arc, harc, hinter⟩
  let W : Type := { x : Sphere // q x ∈ range p }
  let π : W → V := fun w => Classical.choose w.2
  have hπ_spec : ∀ w : W, p (π w) = q w.1 := fun w => Classical.choose_spec w.2
  have hπ_eq_of : ∀ (w : W) (v : V), p v = q w.1 → π w = v :=
    fun w v hv => p.injective ((hπ_spec w).trans hv.symm)
  have hW_fin : Finite W := by
    let g : V × Bool → Sphere := fun vb =>
      let x := Quotient.out (p vb.1)
      if vb.2 then x else -x
    have hsurj : ∀ w : W, ∃ vb : V × Bool, g vb = w.1 := by
      intro w
      have hq : q (Quotient.out (p (π w))) = q w.1 :=
        (Quotient.out_eq (p (π w))).trans (hπ_spec w)
      rcases (q_eq_iff _ _).mp hq with h1 | h2
      · exact ⟨(π w, true), by simp [g, h1]⟩
      · exact ⟨(π w, false), by simp [g, h2]⟩
    have hinj : Function.Injective (fun w : W => Classical.choose (hsurj w)) := by
      intro w₁ w₂ h
      dsimp only at h
      have h1 := Classical.choose_spec (hsurj w₁)
      have h2 := Classical.choose_spec (hsurj w₂)
      rw [h] at h1
      exact Subtype.ext (h1.symm.trans h2)
    exact Finite.of_injective _ hinj
  have hπ_surj : Function.Surjective π := by
    intro v
    let x : Sphere := Quotient.out (p v)
    have hx : q x = p v := Quotient.out_eq (p v)
    exact ⟨⟨x, v, hx.symm⟩, hπ_eq_of _ v hx.symm⟩
  let H : SimpleGraph W := {
    Adj w₁ w₂ :=
      ∃ (e : G.edgeSet) (Γ : Interval → Sphere),
        Continuous Γ ∧ (∀ t, q (Γ t) = arc e t) ∧
        ({Γ leftEnd, Γ rightEnd} : Set Sphere) = {w₁.1, w₂.1}
    symm := ⟨by
      rintro w₁ w₂ ⟨e, Γ, hcont, hlift, hends⟩
      exact ⟨e, Γ, hcont, hlift, hends.trans (pair_comm _ _)⟩⟩
    loopless := ⟨by
      rintro w ⟨e, Γ, _, hlift, hends⟩
      have h0 : Γ leftEnd = w.1 := by
        have : Γ leftEnd ∈ ({w.1, w.1} : Set Sphere) := hends ▸ mem_insert _ _
        simpa using this
      have h1 : Γ rightEnd = w.1 := by
        have : Γ rightEnd ∈ ({w.1, w.1} : Set Sphere) := hends ▸ mem_insert_of_mem _ rfl
        simpa using this
      have ha : arc e leftEnd = arc e rightEnd := by
        rw [← hlift leftEnd, ← hlift rightEnd, h0, h1]
      exact leftEnd_ne_rightEnd ((harc e).2.1 ha)⟩
  }
  have hadj_edge : ∀ {w₁ w₂ : W} {e : G.edgeSet} {Γ : Interval → Sphere},
      (∀ t, q (Γ t) = arc e t) →
      ({Γ leftEnd, Γ rightEnd} : Set Sphere) = {w₁.1, w₂.1} →
      e.val = s(π w₁, π w₂) ∧ G.Adj (π w₁) (π w₂) := by
    intro w₁ w₂ e Γ hlift hends
    have hq_img : p '' {v : V | v ∈ e.val} = {p (π w₁), p (π w₂)} := by
      calc p '' {v : V | v ∈ e.val}
          = {arc e leftEnd, arc e rightEnd} := (harc e).2.2.1.symm
        _ = q '' {Γ leftEnd, Γ rightEnd} := by
            simp [image_pair, hlift leftEnd, hlift rightEnd]
        _ = q '' {w₁.1, w₂.1} := by rw [hends]
        _ = {q w₁.1, q w₂.1} := by simp [image_pair]
        _ = {p (π w₁), p (π w₂)} := by rw [hπ_spec w₁, hπ_spec w₂]
    have hset : {v : V | v ∈ e.val} = {π w₁, π w₂} := by
      ext v
      have := congrArg (fun S => p v ∈ S) hq_img
      simp only [mem_image, p.injective.eq_iff, exists_eq_right,
        mem_insert_iff, mem_singleton_iff] at this
      simpa only [mem_insert_iff, mem_singleton_iff] using iff_of_eq this
    have hne : π w₁ ≠ π w₂ := by
      intro heq
      have hqeq : q w₁.1 = q w₂.1 := by rw [← hπ_spec w₁, ← hπ_spec w₂, heq]
      have h0 : Γ leftEnd ∈ ({w₁.1, w₂.1} : Set Sphere) := hends ▸ mem_insert _ _
      have h1 : Γ rightEnd ∈ ({w₁.1, w₂.1} : Set Sphere) := hends ▸ mem_insert_of_mem _ rfl
      rw [mem_insert_iff, mem_singleton_iff] at h0 h1
      have ha : arc e leftEnd = arc e rightEnd := by
        rw [← hlift leftEnd, ← hlift rightEnd]
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> simp [h0, h1, hqeq]
      exact leftEnd_ne_rightEnd ((harc e).2.1 ha)
    have hsym : e.val = s(π w₁, π w₂) := by
      rcases e with ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ a b =>
        have ha : a ∈ ({π w₁, π w₂} : Set V) := by
          rw [← hset]; exact Sym2.mem_mk_left a b
        have hb : b ∈ ({π w₁, π w₂} : Set V) := by
          rw [← hset]; exact Sym2.mem_mk_right a b
        have hab : a ≠ b := G.ne_of_adj hs
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hab
    have hadj : G.Adj (π w₁) (π w₂) := by
      have : s(π w₁, π w₂) ∈ G.edgeSet := hsym ▸ e.2
      exact G.mem_edgeSet.mp this
    exact ⟨hsym, hadj⟩
  have hbij : ∀ w : W, BijOn π (H.neighborSet w) (G.neighborSet (π w)) := by
    intro w
    refine ⟨?_, ?_, ?_⟩
    · intro w' hw'
      rcases hw' with ⟨e, Γ, _, hlift, hends⟩
      exact (hadj_edge hlift hends).2
    · intro w₁ hw₁ w₂ hw₂ hπeq
      rcases hw₁ with ⟨e₁, Γ₁, hc₁, hl₁, he₁⟩
      rcases hw₂ with ⟨e₂, Γ₂, hc₂, hl₂, he₂⟩
      have he1val := (hadj_edge hl₁ he₁).1
      have he2val := (hadj_edge hl₂ he₂).1
      have heeq : e₁ = e₂ := Subtype.ext (he1val.trans (by rw [hπeq, ← he2val]))
      subst heeq
      have hne_ends : arc e₁ leftEnd ≠ arc e₁ rightEnd :=
        fun h => leftEnd_ne_rightEnd ((harc e₁).2.1 h)
      have hw_mem1 : w.1 ∈ ({Γ₁ leftEnd, Γ₁ rightEnd} : Set Sphere) := by
        rw [he₁]; exact mem_insert _ _
      have hw_mem2 : w.1 ∈ ({Γ₂ leftEnd, Γ₂ rightEnd} : Set Sphere) := by
        rw [he₂]; exact mem_insert _ _
      have hΓeq : Γ₁ = Γ₂ := by
        rcases hw_mem1 with h1 | h1 <;> rcases hw_mem2 with h2 | h2
        · exact lift_unique hc₁ hc₂ (fun t => (hl₁ t).trans (hl₂ t).symm)
            (h1.symm.trans h2)
        · exfalso
          have : arc e₁ leftEnd = arc e₁ rightEnd := by
            rw [← hl₁ leftEnd, ← hl₂ rightEnd, ← h1, ← h2]
          exact hne_ends this
        · exfalso
          have : arc e₁ rightEnd = arc e₁ leftEnd := by
            rw [← hl₁ rightEnd, ← hl₂ leftEnd, ← h1, ← h2]
          exact hne_ends this.symm
        · exact lift_unique hc₁ hc₂ (fun t => (hl₁ t).trans (hl₂ t).symm)
            (h1.symm.trans h2)
      have hpair : ({w.1, w₁.1} : Set Sphere) = {w.1, w₂.1} := by
        rw [← he₁, hΓeq, he₂]
      have hw1_ne : w₁.1 ≠ w.1 := by
        intro h
        exact H.loopless.irrefl w ⟨e₁, Γ₁, hc₁, hl₁, by rw [he₁, h]⟩
      have hw1_mem : w₁.1 ∈ ({w.1, w₂.1} : Set Sphere) := by
        rw [← hpair]; exact mem_insert_of_mem _ rfl
      rcases hw1_mem with h | h
      · exact absurd h hw1_ne
      · exact Subtype.ext h
    · intro v hv
      have hadj : G.Adj (π w) v := hv
      let e : G.edgeSet := ⟨s(π w, v), G.mem_edgeSet.mpr hadj⟩
      have hne_uv : π w ≠ v := G.ne_of_adj hadj
      have hp_ne : p (π w) ≠ p v := fun h => hne_uv (p.injective h)
      have hp_mem : p (π w) ∈ ({arc e leftEnd, arc e rightEnd} : Set ProjectivePlane) := by
        rw [(harc e).2.2.1]
        exact ⟨π w, Sym2.mem_mk_left _ _, rfl⟩
      have h_other : ∀ {t₁ t₂ : Interval}, t₁ ≠ t₂ →
          ({t₁, t₂} : Set Interval) = {leftEnd, rightEnd} →
          arc e t₁ = p (π w) → arc e t₂ = p v := by
        intro t₁ t₂ _ hpair ht1
        have hmem : arc e t₂ ∈ p '' {u : V | u ∈ e.val} := by
          rw [← (harc e).2.2.1]
          have : t₂ ∈ ({leftEnd, rightEnd} : Set Interval) := hpair ▸ mem_insert_of_mem _ rfl
          rcases this with rfl | rfl
          · exact mem_insert _ _
          · exact mem_insert_of_mem _ rfl
        rcases hmem with ⟨u, hu, hpu⟩
        rcases Sym2.mem_iff.mp hu with rfl | rfl
        · exfalso
          have : arc e t₂ = arc e t₁ := hpu.symm.trans ht1.symm
          exact ‹t₁ ≠ t₂› ((harc e).2.1 this).symm
        · exact hpu.symm
      rcases hp_mem with hleft | hright
      · rcases lift_from_left (arc e) (harc e).1 w.1 ((hπ_spec w).symm.trans hleft) with
          ⟨Γ, hΓc, hΓl, hΓ0⟩
        have hright_val : arc e rightEnd = p v :=
          h_other leftEnd_ne_rightEnd rfl hleft.symm
        let w' : W := ⟨Γ rightEnd, v, hright_val.symm.trans (hΓl rightEnd).symm⟩
        refine ⟨w', ?_, hπ_eq_of w' v (hright_val.symm.trans (hΓl rightEnd).symm)⟩
        exact ⟨e, Γ, hΓc, hΓl, by simp [w', hΓ0]⟩
      · rcases lift_from_right (arc e) (harc e).1 w.1 ((hπ_spec w).symm.trans hright) with
          ⟨Γ, hΓc, hΓl, hΓ1⟩
        have hleft_val : arc e leftEnd = p v :=
          h_other leftEnd_ne_rightEnd.symm (pair_comm _ _) hright.symm
        let w' : W := ⟨Γ leftEnd, v, hleft_val.symm.trans (hΓl leftEnd).symm⟩
        refine ⟨w', ?_, hπ_eq_of w' v (hleft_val.symm.trans (hΓl leftEnd).symm)⟩
        exact ⟨e, Γ, hΓc, hΓl, by simp [w', hΓ1, pair_comm]⟩
  have hH_sphere : Embeds (X := Sphere) H := by
    let pH : W ↪ Sphere := ⟨Subtype.val, Subtype.val_injective⟩
    have hedge_exists : ∀ eh : H.edgeSet,
        ∃ (e : G.edgeSet) (Γ : Interval → Sphere),
          Continuous Γ ∧ (∀ t, q (Γ t) = arc e t) ∧
          ({Γ leftEnd, Γ rightEnd} : Set Sphere) = pH '' {w : W | w ∈ eh.val} := by
      rintro ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ w₁ w₂ =>
        have hadj : H.Adj w₁ w₂ := H.mem_edgeSet.mp hs
        rcases hadj with ⟨e, Γ, hc, hl, hends⟩
        refine ⟨e, Γ, hc, hl, ?_⟩
        rw [hends]
        ext x
        simp [pH, Sym2.mem_iff, eq_comm]
    let eOf : H.edgeSet → G.edgeSet := fun eh => Classical.choose (hedge_exists eh)
    let arcH : H.edgeSet → Interval → Sphere :=
      fun eh => Classical.choose (Classical.choose_spec (hedge_exists eh))
    have harcH_spec : ∀ eh : H.edgeSet,
        Continuous (arcH eh) ∧ (∀ t, q (arcH eh t) = arc (eOf eh) t) ∧
        ({arcH eh leftEnd, arcH eh rightEnd} : Set Sphere) = pH '' {w : W | w ∈ eh.val} :=
      fun eh => Classical.choose_spec (Classical.choose_spec (hedge_exists eh))
    refine ⟨pH, arcH, ?_, ?_⟩
    · intro eh
      rcases harcH_spec eh with ⟨hc, hl, hends⟩
      have hinj : Function.Injective (arcH eh) := by
        intro t₁ t₂ h
        have : arc (eOf eh) t₁ = arc (eOf eh) t₂ := by
          rw [← hl t₁, ← hl t₂, h]
        exact (harc (eOf eh)).2.1 this
      refine ⟨hc, hinj, hends, ?_⟩
      rintro x ⟨⟨t, rfl⟩, ⟨w, hw⟩⟩
      have hqmem : arc (eOf eh) t ∈ range (arc (eOf eh)) ∩ range p := by
        refine ⟨⟨t, rfl⟩, ⟨π w, ?_⟩⟩
        have hw' : w.1 = arcH eh t := hw
        rw [hπ_spec w, hw', hl t]
      have hqend : arc (eOf eh) t ∈ ({arc (eOf eh) leftEnd, arc (eOf eh) rightEnd} : Set _) := by
        rw [(harc (eOf eh)).2.2.1]
        exact (harc (eOf eh)).2.2.2 hqmem
      rcases hqend with h0 | h1
      · have ht : t = leftEnd := (harc (eOf eh)).2.1 h0
        rw [ht, ← hends]
        exact mem_insert _ _
      · have ht : t = rightEnd := (harc (eOf eh)).2.1 h1
        rw [ht, ← hends]
        exact mem_insert_of_mem _ rfl
    · intro eh fh hne
      rcases harcH_spec eh with ⟨hce, hle, hendse⟩
      rcases harcH_spec fh with ⟨hcf, hlf, hendsf⟩
      rintro x ⟨⟨t, rfl⟩, ⟨s, hs⟩⟩
      by_cases hef : eOf eh = eOf fh
      · exfalso
        have hts : t = s := by
          have : arc (eOf eh) t = arc (eOf eh) s := by
            rw [← hle t, hs.symm, hlf s, hef]
          exact (harc (eOf eh)).2.1 this
        subst hts
        have hΓeq : arcH eh = arcH fh :=
          lift_unique hce hcf (fun u => by rw [hle u, hlf u, hef]) hs.symm
        have himg : pH '' {w : W | w ∈ eh.val} = pH '' {w : W | w ∈ fh.val} := by
          rw [← hendse, ← hendsf, hΓeq]
        have hset : ∀ w : W, w ∈ eh.val ↔ w ∈ fh.val := by
          intro w
          have := congrArg (fun S => pH w ∈ S) himg
          simpa [pH.injective.eq_iff] using this
        exact hne (Subtype.ext (Sym2.ext hset))
      · have hqmem : arc (eOf eh) t ∈ range (arc (eOf eh)) ∩ range (arc (eOf fh)) := by
          refine ⟨⟨t, rfl⟩, ⟨s, ?_⟩⟩
          rw [← hlf s, hs, hle t]
        rcases hinter (eOf eh) (eOf fh) hef hqmem with ⟨v, ⟨hve, hvf⟩, hpv⟩
        have hte : arc (eOf eh) t ∈ ({arc (eOf eh) leftEnd, arc (eOf eh) rightEnd} : Set _) := by
          rw [(harc (eOf eh)).2.2.1]
          exact ⟨v, hve, hpv⟩
        have hxe : arcH eh t ∈ pH '' {w : W | w ∈ eh.val} := by
          rw [← hendse]
          rcases hte with h0 | h1
          · rw [(harc (eOf eh)).2.1 h0]; exact mem_insert _ _
          · rw [(harc (eOf eh)).2.1 h1]; exact mem_insert_of_mem _ rfl
        have htf : arc (eOf fh) s ∈ ({arc (eOf fh) leftEnd, arc (eOf fh) rightEnd} : Set _) := by
          rw [(harc (eOf fh)).2.2.1]
          refine ⟨v, hvf, ?_⟩
          rw [hpv, ← hle t, hs.symm, hlf s]
        have hxf : arcH eh t ∈ pH '' {w : W | w ∈ fh.val} := by
          rw [← hs, ← hendsf]
          rcases htf with h0 | h1
          · rw [(harc (eOf fh)).2.1 h0]; exact mem_insert _ _
          · rw [(harc (eOf fh)).2.1 h1]; exact mem_insert_of_mem _ rfl
        rcases hxe with ⟨w₁, hw₁, hpw₁⟩
        rcases hxf with ⟨w₂, hw₂, hpw₂⟩
        have hw12 : w₁ = w₂ := pH.injective (hpw₁.trans hpw₂.symm)
        exact ⟨w₁, ⟨hw₁, hw12 ▸ hw₂⟩, hpw₁⟩
  exact ⟨W, hW_fin, H, π, embeds_sphere_to_plane H hH_sphere, hπ_surj, hbij⟩

end NegamiLift

theorem OMA.solution : OMA.R_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers_R2.H1 :=
  NegamiLift.lift_projective_to_planar_cover
