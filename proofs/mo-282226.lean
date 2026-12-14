import OMAStatements.S_mo_282226

/-
Crux. Let M be punctured Euclidean three-space and let U₀, U₁, U₂, U₃
be the open halfspaces given by the positivity of the three coordinates
and the negative of their sum, respectively. Write δaᵢⱼₖ(x) for
aⱼₖ(x) − aᵢₖ(x) + aᵢⱼ(x).

There exists a family (aᵢⱼ : M → ℝ) indexed by all i, j : Fin 4, smooth
on Uᵢ ∩ Uⱼ, such that for every i, j, k : Fin 4 and every
x ∈ (Uᵢ ∩ Uⱼ) ∩ Uₖ there exists m : ℤ with δaᵢⱼₖ(x) = 2πm.
Moreover, for every x₀₁₂ ∈ (U₀ ∩ U₁) ∩ U₂, x₀₁₃ ∈ (U₀ ∩ U₁) ∩ U₃,
x₀₂₃ ∈ (U₀ ∩ U₂) ∩ U₃ and x₁₂₃ ∈ (U₁ ∩ U₂) ∩ U₃, we have
δa₀₁₂(x₀₁₂) − δa₀₁₃(x₀₁₃) + δa₀₂₃(x₀₂₃) − δa₁₂₃(x₁₂₃) = 2π.
-/

open scoped Manifold ContDiff BigOperators
open Set TopologicalSpace Topology OMA.S_mo_282226

universe u v

private abbrev E := EuclideanSpace ℝ (Fin 3)
private def punctured : Opens E := ⟨{0}ᶜ, isOpen_compl_singleton⟩
private abbrev M := ULift.{u} ↥punctured
private abbrev I := Fin 4

private def ambient (x : M) : E := x.down.val

private theorem ambient_openEmbedding : IsOpenEmbedding (ambient : M → E) :=
  punctured.isOpen.isOpenEmbedding_subtypeVal.comp
    (Homeomorph.ulift : M ≃ₜ ↥punctured).isOpenEmbedding

local instance : Nonempty M := by
  refine ⟨⟨⟨WithLp.toLp 2 ![1, 0, 0], ?_⟩⟩⟩
  change (WithLp.toLp 2 ![1, 0, 0] : E) ≠ 0
  intro hz
  have h := congrArg (fun y : E => y 0) hz
  change (1 : ℝ) = 0 at h
  norm_num at h

local instance : SecondCountableTopology M :=
  ambient_openEmbedding.isEmbedding.secondCountableTopology
noncomputable local instance : ChartedSpace E M := ambient_openEmbedding.singletonChartedSpace
local instance : IsManifold 𝓘(ℝ, E) ∞ M := ambient_openEmbedding.isManifold_singleton

private noncomputable def form : I → E →L[ℝ] ℝ :=
  ![EuclideanSpace.proj 0, EuclideanSpace.proj 1, EuclideanSpace.proj 2,
    -(EuclideanSpace.proj 0 + EuclideanSpace.proj 1 + EuclideanSpace.proj 2)]

private def halfspace (i : I) : Set E := form i ⁻¹' Ioi 0
private def U (i : I) : Set M := ambient ⁻¹' halfspace i

private theorem halfspace_convex (i : I) : Convex ℝ (halfspace i) :=
  Convex.linear_preimage (convex_Ioi (0 : ℝ)) (form i).toLinearMap

private theorem halfspace_ne_zero {i : I} {x : E} (h : x ∈ halfspace i) : x ≠ 0 := by
  rintro rfl
  simpa [halfspace] using h

private theorem positive_form (x : M) : ∃ i, x ∈ U i := by
  by_contra! h
  have h₀ : ambient x 0 ≤ 0 := le_of_not_gt (h 0)
  have h₁ : ambient x 1 ≤ 0 := le_of_not_gt (h 1)
  have h₂ : ambient x 2 ≤ 0 := le_of_not_gt (h 2)
  have h₃ : -(ambient x 0 + ambient x 1 + ambient x 2) ≤ 0 := le_of_not_gt (h 3)
  apply x.down.property
  apply PiLp.ext
  intro i
  fin_cases i
  · change ambient x 0 = 0
    linarith
  · change ambient x 1 = 0
    linarith
  · change ambient x 2 = 0
    linarith

private def restrictHomeomorph (s : Set E) (h : ∀ x ∈ s, x ≠ 0) :
    ↥(ambient ⁻¹' s : Set M) ≃ₜ s where
  toFun x := ⟨ambient x.val, x.property⟩
  invFun x := ⟨⟨⟨x.val, h x.val x.property⟩⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (ambient_openEmbedding.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((Homeomorph.ulift : M ≃ₜ ↥punctured).symm.continuous.comp
    (continuous_subtype_val.subtype_mk _)).subtype_mk _

private theorem contractible_restrict {s : Set E} (hc : Convex ℝ s)
    (h : ∀ x ∈ s, x ≠ 0) (hn : (ambient ⁻¹' s : Set M).Nonempty) :
    ContractibleSpace ↥(ambient ⁻¹' s : Set M) := by
  obtain ⟨x, hx⟩ := hn
  letI := hc.contractibleSpace ⟨ambient x, hx⟩
  exact (restrictHomeomorph s h).contractibleSpace

private def cover : GoodCover M I where
  U := U
  isOpen_U i := (isOpen_Ioi.preimage (form i).continuous).preimage ambient_openEmbedding.continuous
  covers := positive_form
  contractible_intersection s hs hn := by
    let region : Set E := {x | ∀ i ∈ s, x ∈ halfspace i}
    change ContractibleSpace ↥(ambient ⁻¹' region : Set M)
    apply contractible_restrict
    · have heq : region = ⋂ i ∈ s, halfspace i := by ext x; simp [region]
      rw [heq]
      exact convex_iInter fun i => convex_iInter fun _ => halfspace_convex i
    · obtain ⟨i, hi⟩ := hs
      exact fun x hx => halfspace_ne_zero (hx i hi)
    · exact hn

private def liftedCover : GoodCover M.{u} (ULift.{v} I) where
  U i := U i.down
  isOpen_U i := cover.isOpen_U i.down
  covers x := by
    obtain ⟨i, hi⟩ := cover.covers x
    exact ⟨⟨i⟩, hi⟩
  contractible_intersection s hs hn := by
    let e : ULift I ≃ I := Equiv.ulift
    let t := s.map e.toEmbedding
    have ht : t.Nonempty := hs.map
    have he (x : M.{u}) : (∀ i ∈ s, x ∈ U i.down) ↔ ∀ i ∈ t, x ∈ U i := by
      constructor
      · intro hx i hi
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
        exact hx j hj
      · intro hx i hi
        exact hx i.down (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
    obtain ⟨x, hx⟩ := hn
    letI : ContractibleSpace {x : M.{u} // ∀ i ∈ t, x ∈ U i} :=
      cover.contractible_intersection t ht ⟨x, (he x).mp hx⟩
    let restriction : {x : M.{u} // ∀ i ∈ s, x ∈ U i.down} ≃ₜ
        {x : M.{u} // ∀ i ∈ t, x ∈ U i} :=
      (Homeomorph.refl M.{u}).subtype (fun x => he x)
    exact restriction.contractibleSpace

private theorem edge_value {a : PairCochain U} (ha : ∀ i j, IsLocallyConstant (a i j))
    (i j : I) (x y : ↥(U i ∩ U j)) : a i j x = a i j y := by
  have hc : ContractibleSpace ↥(U i ∩ U j) :=
    contractible_restrict ((halfspace_convex i).inter (halfspace_convex j))
      (fun _ hz => halfspace_ne_zero hz.1) ⟨x.val, x.property⟩
  letI := hc
  exact (ha i j).apply_eq_of_preconnectedSpace x y

-- Each edge occurs in two faces with opposite signs.
private theorem tetrahedral_sum (a : PairCochain U)
    (ha : ∀ i j, IsLocallyConstant (a i j))
    (x012 : ↥((U 0 ∩ U 1) ∩ U 2)) (x013 : ↥((U 0 ∩ U 1) ∩ U 3))
    (x023 : ↥((U 0 ∩ U 2) ∩ U 3)) (x123 : ↥((U 1 ∩ U 2) ∩ U 3)) :
    cechCoboundary a 0 1 2 x012 - cechCoboundary a 0 1 3 x013 +
      cechCoboundary a 0 2 3 x023 - cechCoboundary a 1 2 3 x123 = 0 := by
  classical
  let edge (i j : I) : ℝ :=
    if h : Nonempty ↥(U i ∩ U j) then a i j (Classical.choice h) else 0
  have he (i j : I) (x : ↥(U i ∩ U j)) : a i j x = edge i j := by
    simp only [edge, dif_pos (show Nonempty ↥(U i ∩ U j) from ⟨x⟩)]
    exact edge_value ha i j x _
  simp only [cechCoboundary, he]
  ring

-- Normalize the smooth cutoffs to obtain weights summing to one.
private noncomputable def bump (i : I) (x : M) : ℝ := expNegInvGlue (form i (ambient x))
private noncomputable def mass (x : M) : ℝ := ∑ i : I, bump i x
private noncomputable def weight (i : I) (x : M) : ℝ := bump i x / mass x

private theorem mass_pos (x : M) : 0 < mass x := by
  obtain ⟨i, hi⟩ := positive_form x
  exact Finset.sum_pos' (fun j _ => expNegInvGlue.nonneg (form j (ambient x)))
    ⟨i, Finset.mem_univ i, expNegInvGlue.pos_of_pos hi⟩

private theorem bump_smooth (i : I) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (bump i) :=
  expNegInvGlue.contDiff.contMDiff.comp
    ((form i).contMDiff.comp (contMDiff_isOpenEmbedding ambient_openEmbedding))

private theorem weight_smooth (i : I) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (weight i) :=
  (bump_smooth i).div₀ (ContMDiff.sum fun j _ => bump_smooth j) (fun x => (mass_pos x).ne')

private theorem weight_total (x : M) :
    weight 0 x + weight 1 x + weight 2 x + weight 3 x = 1 := by
  simp only [weight, ← add_div]
  rw [← Fin.sum_univ_four (fun i : I => bump i x)]
  exact div_self (mass_pos x).ne'

private theorem weight_zero_of_others (x : M) (missing : I)
    (h : ∀ i ≠ missing, x ∈ U i) : weight missing x = 0 := by
  have hs : form 0 (ambient x) + form 1 (ambient x) + form 2 (ambient x) + form 3 (ambient x) = 0 := by
    change ambient x 0 + ambient x 1 + ambient x 2 + (-(ambient x 0 + ambient x 1 + ambient x 2)) = 0
    ring
  have hp (i : I) (hi : i ≠ missing) : 0 < form i (ambient x) := h i hi
  have hle : form missing (ambient x) ≤ 0 := by
    fin_cases missing
    · change form 0 (ambient x) ≤ 0
      linarith [hp 1 (by decide), hp 2 (by decide), hp 3 (by decide)]
    · change form 1 (ambient x) ≤ 0
      linarith [hp 0 (by decide), hp 2 (by decide), hp 3 (by decide)]
    · change form 2 (ambient x) ≤ 0
      linarith [hp 0 (by decide), hp 1 (by decide), hp 3 (by decide)]
    · change form 3 (ambient x) ≤ 0
      linarith [hp 0 (by decide), hp 1 (by decide), hp 2 (by decide)]
  simp [weight, bump, expNegInvGlue.zero_of_nonpos hle]

private noncomputable def turns (i j : I) (x : M) : ℝ :=
  match i.val, j.val with
  | 0, 1 => weight 2 x
  | 1, 2 => weight 0 x
  | 2, 0 => weight 1 x
  | 1, 0 => -weight 2 x
  | 2, 1 => -weight 0 x
  | 0, 2 => -weight 1 x
  | _, _ => 0

private theorem turns_smooth (i j : I) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (turns i j) := by
  fin_cases i <;> fin_cases j <;>
    first | exact (weight_smooth _).neg | exact weight_smooth _ | exact contMDiff_const

private theorem turns_period (i j k : I) (x : M)
    (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
    ∃ m : ℤ, turns j k x - turns i k x + turns i j x = (m : ℝ) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [turns]
  all_goals
    first
    | refine ⟨0, ?_⟩
      push_cast
      ring
      done
    | have hz := weight_zero_of_others x 0 (by
        intro r hr; fin_cases r <;> first | assumption | exact (hr rfl).elim)
      exact ⟨0, by push_cast; linarith⟩
    | have hz := weight_zero_of_others x 1 (by
        intro r hr; fin_cases r <;> first | assumption | exact (hr rfl).elim)
      exact ⟨0, by push_cast; linarith⟩
    | have hz := weight_zero_of_others x 2 (by
        intro r hr; fin_cases r <;> first | assumption | exact (hr rfl).elim)
      exact ⟨0, by push_cast; linarith⟩
    | have hz := weight_zero_of_others x 3 (by
        intro r hr; fin_cases r <;> first | assumption | exact (hr rfl).elim)
      have ht := weight_total x
      first
      | refine ⟨1, ?_⟩
        push_cast
        linarith
      | refine ⟨-1, ?_⟩
        push_cast
        linarith

private noncomputable def angle (i j : I) (x : M) : ℝ := (2 * Real.pi) * turns i j x

private theorem angle_smooth (i j : I) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (angle i j) (cover.U i ∩ cover.U j) :=
  (contMDiff_const.mul (turns_smooth i j)).contMDiffOn

private theorem angle_period (i j k : I) (x : ↥((cover.U i ∩ cover.U j) ∩ cover.U k)) :
    ∃ m : ℤ, angle j k x - angle i k x + angle i j x = (2 * Real.pi) * (m : ℝ) := by
  obtain ⟨m, hm⟩ := turns_period i j k x.val x.property.1.1 x.property.1.2 x.property.2
  refine ⟨m, ?_⟩
  rw [← hm]
  unfold angle
  ring

private noncomputable def angleCochain : PairCochain U := fun i j x => angle i j x
private noncomputable def turnCochain : PairCochain U := fun i j x => turns i j x

private theorem scaled_difference (i j k : I) (x : ↥((U i ∩ U j) ∩ U k)) :
    connectingCocycle angleCochain i j k x - bottTuEulerCocycle angleCochain i j k x =
      (2 * Real.pi - 1) * cechCoboundary turnCochain i j k x := by
  have hc : cechCoboundary angleCochain i j k x =
      (2 * Real.pi) * cechCoboundary turnCochain i j k x := by
    simp only [cechCoboundary, angleCochain, angle, turnCochain]
    ring
  change cechCoboundary angleCochain i j k x -
    cechCoboundary angleCochain i j k x / (2 * Real.pi) = _
  rw [hc, mul_div_cancel_left₀ _ (by positivity : 2 * Real.pi ≠ 0)]
  ring

private theorem face012 (x : ↥((U 0 ∩ U 1) ∩ U 2)) :
    cechCoboundary turnCochain 0 1 2 x = 1 := by
  obtain ⟨x, ⟨⟨h₀, h₁⟩, h₂⟩⟩ := x
  have hz := weight_zero_of_others x 3 (by
    intro i hi
    fin_cases i <;> first | assumption | exact (hi rfl).elim)
  change weight 0 x - (-weight 1 x) + weight 2 x = 1
  linarith [weight_total x]

private theorem face013 (x : ↥((U 0 ∩ U 1) ∩ U 3)) :
    cechCoboundary turnCochain 0 1 3 x = 0 := by
  obtain ⟨x, ⟨⟨h₀, h₁⟩, h₃⟩⟩ := x
  have hz := weight_zero_of_others x 2 (by
    intro i hi
    fin_cases i <;> first | assumption | exact (hi rfl).elim)
  change 0 - 0 + weight 2 x = 0
  simpa using hz

private theorem face023 (x : ↥((U 0 ∩ U 2) ∩ U 3)) :
    cechCoboundary turnCochain 0 2 3 x = 0 := by
  obtain ⟨x, ⟨⟨h₀, h₂⟩, h₃⟩⟩ := x
  have hz := weight_zero_of_others x 1 (by
    intro i hi
    fin_cases i <;> first | assumption | exact (hi rfl).elim)
  change 0 - 0 + (-weight 1 x) = 0
  simp [hz]

private theorem face123 (x : ↥((U 1 ∩ U 2) ∩ U 3)) :
    cechCoboundary turnCochain 1 2 3 x = 0 := by
  obtain ⟨x, ⟨⟨h₁, h₂⟩, h₃⟩⟩ := x
  have hz := weight_zero_of_others x 0 (by
    intro i hi
    fin_cases i <;> first | assumption | exact (hi rfl).elim)
  change 0 - 0 + weight 0 x = 0
  simpa using hz

private def facePoint (v : E) {i j k : I}
    (hi : v ∈ halfspace i) (hj : v ∈ halfspace j) (hk : v ∈ halfspace k) :
    ↥((U i ∩ U j) ∩ U k) :=
  ⟨⟨⟨v, halfspace_ne_zero hi⟩⟩, ⟨⟨hi, hj⟩, hk⟩⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_282226.main) := by
  intro h
  obtain ⟨liftedA, hlocal, hdiff⟩ := h (n := 3) (M := M) (ι := ULift I) liftedCover
    (fun i j => angle i.down j.down) (fun i j => angle_smooth i.down j.down)
    (fun i j k => angle_period i.down j.down k.down)
  let a : PairCochain (U : I → Set M) := fun i j => liftedA ⟨i⟩ ⟨j⟩
  have ha (i j : I) : IsLocallyConstant (a i j) := hlocal ⟨i⟩ ⟨j⟩
  have hd (i j k : I) (x : ↥((U i ∩ U j) ∩ U k)) :
      connectingCocycle angleCochain i j k x - bottTuEulerCocycle angleCochain i j k x =
        cechCoboundary a i j k x := hdiff ⟨i⟩ ⟨j⟩ ⟨k⟩ x
  let x012 : ↥((U 0 ∩ U 1) ∩ U 2) := facePoint (WithLp.toLp 2 ![1, 1, 1])
    (by change (0 : ℝ) < 1; norm_num) (by change (0 : ℝ) < 1; norm_num)
    (by change (0 : ℝ) < 1; norm_num)
  let x013 : ↥((U 0 ∩ U 1) ∩ U 3) := facePoint (WithLp.toLp 2 ![1, 1, -3])
    (by change (0 : ℝ) < 1; norm_num) (by change (0 : ℝ) < 1; norm_num)
    (by change (0 : ℝ) < -(1 + 1 + -3); norm_num)
  let x023 : ↥((U 0 ∩ U 2) ∩ U 3) := facePoint (WithLp.toLp 2 ![1, -3, 1])
    (by change (0 : ℝ) < 1; norm_num) (by change (0 : ℝ) < 1; norm_num)
    (by change (0 : ℝ) < -(1 + -3 + 1); norm_num)
  let x123 : ↥((U 1 ∩ U 2) ∩ U 3) := facePoint (WithLp.toLp 2 ![-3, 1, 1])
    (by change (0 : ℝ) < 1; norm_num) (by change (0 : ℝ) < 1; norm_num)
    (by change (0 : ℝ) < -(-3 + 1 + 1); norm_num)
  have hz := tetrahedral_sum a ha x012 x013 x023 x123
  rw [← hd 0 1 2 x012, ← hd 0 1 3 x013, ← hd 0 2 3 x023, ← hd 1 2 3 x123] at hz
  simp only [scaled_difference, face012, face013, face023, face123,
    mul_one, mul_zero, sub_zero, add_zero] at hz
  linarith [Real.pi_gt_three]
