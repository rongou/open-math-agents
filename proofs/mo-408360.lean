import OMAStatements.S_mo_408360

-- Problem: Stable isomorphism of group C$^*$-algebras
-- Upstream: formal-conjectures statements/mo-408360.lean:0 (declaration OMA.S_mo_408360.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

open OMA.S_mo_408360

namespace MO408360

noncomputable section

/-- The Hilbert space `ℓ²(G × ℕ)`. -/
abbrev L2 (G : Type) := lp (fun _ : G × ℕ => ℂ) 2

section Ops

variable {G : Type} [Group G]

def elemFun (g : G) (i j : ℕ) (f : G × ℕ → ℂ) : G × ℕ → ℂ :=
  fun p => if p.2 = i then f (g⁻¹ * p.1, j) else 0

theorem sq_summable (f : L2 G) : Summable (fun q => ‖f q‖ ^ (2:ℝ)) := by
  have h := (lp.memℓp f).summable (by norm_num : 0 < (2 : ENNReal).toReal)
  simpa using h

theorem elem_sq_eq (g : G) (i j : ℕ) (f : G × ℕ → ℂ) :
    (fun p => ‖elemFun g i j f p‖ ^ (2:ℝ)) ∘ (fun x : G => (x, i)) =
      (fun q => ‖f q‖ ^ (2:ℝ)) ∘ (fun x : G => (g⁻¹ * x, j)) := by
  funext x
  simp [elemFun]

theorem elem_support (g : G) (i j : ℕ) (f : G × ℕ → ℂ) :
    Function.support (fun p => ‖elemFun g i j f p‖ ^ (2:ℝ)) ⊆
      Set.range (fun x : G => (x, i)) := by
  intro p hp
  by_cases h : p.2 = i
  · exact ⟨p.1, by ext <;> simp [h]⟩
  · exfalso
    apply hp
    simp [elemFun, h]

theorem inj1 (i : ℕ) : Function.Injective (fun x : G => (x, i)) := by
  intro x y h
  simpa using h

theorem inj2 (g : G) (j : ℕ) : Function.Injective (fun x : G => (g⁻¹ * x, j)) := by
  intro x y h
  simpa using h

theorem elem_summable (g : G) (i j : ℕ) (f : L2 G) :
    Summable (fun p => ‖elemFun g i j ⇑f p‖ ^ (2:ℝ)) := by
  rw [← (inj1 (G := G) i).summable_iff (fun p hp => by
    by_contra h
    exact hp (elem_support g i j ⇑f h))]
  rw [elem_sq_eq]
  exact (sq_summable f).comp_injective (inj2 g j)

theorem elem_tsum_le (g : G) (i j : ℕ) (f : L2 G) :
    ∑' p, ‖elemFun g i j ⇑f p‖ ^ (2:ℝ) ≤ ∑' q, ‖⇑f q‖ ^ (2:ℝ) := by
  rw [← (inj1 (G := G) i).tsum_eq (elem_support g i j ⇑f)]
  have := tsum_comp_le_tsum_of_inj (sq_summable f) (fun q => by positivity) (inj2 g j)
  calc ∑' x : G, ‖elemFun g i j ⇑f (x, i)‖ ^ (2:ℝ)
      = ∑' x : G, ((fun q => ‖⇑f q‖ ^ (2:ℝ)) ∘ (fun x : G => (g⁻¹ * x, j))) x := by
        congr 1
        funext x
        simp [elemFun]
    _ ≤ _ := this

theorem elem_mem (g : G) (i j : ℕ) (f : L2 G) : Memℓp (elemFun g i j ⇑f) 2 :=
  memℓp_gen (by rw [ENNReal.toReal_ofNat]; exact elem_summable g i j f)

def elemLp (g : G) (i j : ℕ) (f : L2 G) : L2 G := ⟨elemFun g i j ⇑f, elem_mem g i j f⟩

theorem elemLp_apply (g : G) (i j : ℕ) (f : L2 G) (p : G × ℕ) :
    elemLp g i j f p = if p.2 = i then f (g⁻¹ * p.1, j) else 0 := rfl

theorem elemLp_norm_le (g : G) (i j : ℕ) (f : L2 G) : ‖elemLp g i j f‖ ≤ ‖f‖ := by
  apply lp.norm_le_of_tsum_le (by norm_num : 0 < (2 : ENNReal).toReal) (norm_nonneg f)
  rw [lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) f, ENNReal.toReal_ofNat]
  exact elem_tsum_le g i j f

def elemLin (g : G) (i j : ℕ) : L2 G →ₗ[ℂ] L2 G where
  toFun := elemLp g i j
  map_add' f f' := by
    ext p
    simp only [elemLp_apply, lp.coeFn_add, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c f := by
    ext p
    simp only [elemLp_apply, lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

def elemOp (g : G) (i j : ℕ) : L2 G →L[ℂ] L2 G :=
  (elemLin g i j).mkContinuous 1 (fun f => by
    rw [one_mul]
    exact elemLp_norm_le g i j f)

theorem elemOp_apply (g : G) (i j : ℕ) (f : L2 G) (p : G × ℕ) :
    elemOp g i j f p = if p.2 = i then f (g⁻¹ * p.1, j) else 0 := rfl

theorem elemOp_mem (g : G) (i j : ℕ) : elemOp g i j ∈ elementaryStableOps G :=
  ⟨g, i, j, fun f p => rfl⟩

theorem eq_elemOp_of_mem {T : L2 G →L[ℂ] L2 G} (hT : T ∈ elementaryStableOps G) :
    ∃ (g : G) (i j : ℕ), T = elemOp g i j := by
  obtain ⟨g, i, j, h⟩ := hT
  refine ⟨g, i, j, ?_⟩
  ext f p
  exact h f p

theorem elementaryStableOps_eq :
    elementaryStableOps G = Set.range (fun x : G × ℕ × ℕ => elemOp x.1 x.2.1 x.2.2) := by
  ext T
  constructor
  · intro hT
    obtain ⟨g, i, j, rfl⟩ := eq_elemOp_of_mem hT
    exact ⟨(g, i, j), rfl⟩
  · rintro ⟨x, rfl⟩
    exact elemOp_mem _ _ _

theorem elemOp_mul (g h : G) (i j k : ℕ) :
    elemOp g i j * elemOp h j k = elemOp (g * h) i k := by
  ext f p
  change elemOp g i j (elemOp h j k f) p = elemOp (g * h) i k f p
  simp only [elemOp_apply, mul_inv_rev, mul_assoc, if_true]

theorem elemOp_mul_of_ne (g h : G) (i j j' k : ℕ) (hj : j ≠ j') :
    elemOp g i j * elemOp h j' k = 0 := by
  ext f p
  change elemOp g i j (elemOp h j' k f) p = (0 : L2 G) p
  simp only [elemOp_apply, hj, if_false, ite_self]
  rfl

theorem elemOp_factor (g : G) (i j : ℕ) :
    elemOp g i j = elemOp 1 i 0 * elemOp g 0 0 * elemOp 1 0 j := by
  rw [elemOp_mul, elemOp_mul, one_mul, mul_one]

theorem star_elemOp (g : G) (i j : ℕ) : star (elemOp g i j) = elemOp g⁻¹ j i := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hL : ∑' p, inner ℂ (elemOp g⁻¹ j i x p) (y p) =
      ∑' a : G, inner ℂ (x (g * a, i)) (y (a, j)) := by
    rw [← (inj1 (G := G) j).tsum_eq]
    · congr 1
      funext a
      simp [elemOp_apply]
    · intro p hp
      by_cases h : p.2 = j
      · exact ⟨p.1, by ext <;> simp [h]⟩
      · exfalso
        apply hp
        simp [elemOp_apply, h]
  have hR : ∑' p, inner ℂ (x p) (elemOp g i j y p) =
      ∑' b : G, inner ℂ (x (b, i)) (y (g⁻¹ * b, j)) := by
    rw [← (inj1 (G := G) i).tsum_eq]
    · congr 1
      funext a
      simp [elemOp_apply]
    · intro p hp
      by_cases h : p.2 = i
      · exact ⟨p.1, by ext <;> simp [h]⟩
      · exfalso
        apply hp
        simp [elemOp_apply, h]
  rw [hL, hR, ← (Equiv.mulLeft g).tsum_eq
    (fun b : G => inner ℂ (x (b, i)) (y (g⁻¹ * b, j)))]
  congr 1
  funext a
  simp

/-- To check that a star-algebra map sends all generators `λ(g) ⊗ E_{ij}` into a star subalgebra
it suffices to check the generators `λ(g) ⊗ E_{00}` and `1 ⊗ E_{i0}`. -/
theorem gens_of_basic {H : Type} [Group H] {B : NonUnitalStarSubalgebra ℂ (L2 H →L[ℂ] L2 H)}
    (Φ : (L2 G →L[ℂ] L2 G) ≃⋆ₐ[ℂ] (L2 H →L[ℂ] L2 H))
    (h00 : ∀ g : G, Φ (elemOp g 0 0) ∈ B) (hi0 : ∀ i, Φ (elemOp (1 : G) i 0) ∈ B) :
    ∀ T ∈ elementaryStableOps G, Φ T ∈ B := by
  intro T hT
  obtain ⟨g, i, j, rfl⟩ := eq_elemOp_of_mem hT
  rw [elemOp_factor, map_mul, map_mul]
  have h0j : Φ (elemOp (1 : G) 0 j) ∈ B := by
    have e : elemOp (1 : G) 0 j = star (elemOp 1 j 0) := by rw [star_elemOp, inv_one]
    rw [e, map_star]
    exact star_mem (hi0 j)
  exact mul_mem (mul_mem (hi0 i) (h00 g)) h0j

theorem gen_mul_mem_span {a b : L2 G →L[ℂ] L2 G} (ha : a ∈ elementaryStableOps G)
    (hb : b ∈ elementaryStableOps G) : a * b ∈ Submodule.span ℂ (elementaryStableOps G) := by
  obtain ⟨g, i, j, rfl⟩ := eq_elemOp_of_mem ha
  obtain ⟨h, j', k, rfl⟩ := eq_elemOp_of_mem hb
  by_cases hj : j = j'
  · subst hj
    rw [elemOp_mul]
    exact Submodule.subset_span (elemOp_mem _ _ _)
  · rw [elemOp_mul_of_ne g h i j j' k hj]
    exact Submodule.zero_mem _

theorem mul_mem_span {x y : L2 G →L[ℂ] L2 G}
    (hx : x ∈ Submodule.span ℂ (elementaryStableOps G))
    (hy : y ∈ Submodule.span ℂ (elementaryStableOps G)) :
    x * y ∈ Submodule.span ℂ (elementaryStableOps G) := by
  induction hy using Submodule.span_induction with
  | mem b hb =>
    induction hx using Submodule.span_induction with
    | mem a ha => exact gen_mul_mem_span ha hb
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add a a' _ _ h1 h2 => rw [add_mul]; exact Submodule.add_mem _ h1 h2
    | smul c a _ h1 => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h1
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add b b' _ _ h1 h2 => rw [mul_add]; exact Submodule.add_mem _ h1 h2
  | smul c b _ h1 => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h1

theorem star_mem_span {x : L2 G →L[ℂ] L2 G}
    (hx : x ∈ Submodule.span ℂ (elementaryStableOps G)) :
    star x ∈ Submodule.span ℂ (elementaryStableOps G) := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨g, i, j, rfl⟩ := eq_elemOp_of_mem ha
    rw [star_elemOp]
    exact Submodule.subset_span (elemOp_mem _ _ _)
  | zero => rw [star_zero]; exact Submodule.zero_mem _
  | add a a' _ _ h1 h2 => rw [star_add]; exact Submodule.add_mem _ h1 h2
  | smul c a _ h1 => rw [star_smul]; exact Submodule.smul_mem _ _ h1

/-- The non-unital star algebra generated by the `λ(g) ⊗ E_{ij}` is just their linear span. -/
theorem adjoin_eq_span :
    ((NonUnitalStarAlgebra.adjoin ℂ (elementaryStableOps G) : Set (L2 G →L[ℂ] L2 G))) =
      (Submodule.span ℂ (elementaryStableOps G) : Set (L2 G →L[ℂ] L2 G)) := by
  ext x
  constructor
  · intro hx
    induction hx using NonUnitalStarAlgebra.adjoin_induction with
    | mem y hy => exact Submodule.subset_span hy
    | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
    | zero => exact Submodule.zero_mem _
    | mul y z _ _ hy hz => exact mul_mem_span hy hz
    | smul r y _ hy => exact Submodule.smul_mem _ r hy
    | star y _ hy => exact star_mem_span hy
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact NonUnitalStarAlgebra.subset_adjoin ℂ _ hy
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul c y _ hy => exact SMulMemClass.smul_mem c hy

/-- `C*_r(G) ⊗ K` is the norm closure of the linear span of the `λ(g) ⊗ E_{ij}`. -/
theorem cstar_eq_closure_span :
    (stabilizedReducedGroupCStar G : Set (L2 G →L[ℂ] L2 G)) =
      closure (Submodule.span ℂ (elementaryStableOps G) : Set (L2 G →L[ℂ] L2 G)) := by
  rw [← adjoin_eq_span]
  rfl

end Ops

/-- A continuous star-algebra map of the ambient operator algebras sending the generators of
`C*_r(G) ⊗ K` into `C*_r(H) ⊗ K` sends all of `C*_r(G) ⊗ K` into `C*_r(H) ⊗ K`. -/
theorem mem_of_gens {G H : Type} [Group G] [Group H]
    (Φ : (L2 G →L[ℂ] L2 G) ≃⋆ₐ[ℂ] (L2 H →L[ℂ] L2 H)) (hΦ : Continuous Φ)
    (hS : ∀ T ∈ elementaryStableOps G, Φ T ∈ stabilizedReducedGroupCStar H) :
    ∀ x ∈ stabilizedReducedGroupCStar G, Φ x ∈ stabilizedReducedGroupCStar H := by
  have hadj : ∀ y ∈ NonUnitalStarAlgebra.adjoin ℂ (elementaryStableOps G),
      Φ y ∈ stabilizedReducedGroupCStar H := by
    intro y hy
    induction hy using NonUnitalStarAlgebra.adjoin_induction with
    | mem y hy => exact hS y hy
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | zero => rw [map_zero]; exact zero_mem _
    | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz
    | smul r y _ hy =>
      rw [show Φ (r • y) = r • Φ y from Φ.map_smul' r y]; exact SMulMemClass.smul_mem r hy
    | star y _ hy => rw [map_star]; exact star_mem hy
  have hcl : IsClosed (stabilizedReducedGroupCStar H : Set (L2 H →L[ℂ] L2 H)) :=
    NonUnitalStarSubalgebra.isClosed_topologicalClosure _
  have hsub : (stabilizedReducedGroupCStar G : Set (L2 G →L[ℂ] L2 G)) ⊆
      Φ ⁻¹' (stabilizedReducedGroupCStar H : Set (L2 H →L[ℂ] L2 H)) := by
    change closure ((NonUnitalStarAlgebra.adjoin ℂ (elementaryStableOps G) :
      Set (L2 G →L[ℂ] L2 G))) ⊆ _
    exact closure_minimal (fun y hy => hadj y hy) (hcl.preimage hΦ)
  intro x hx
  exact hsub hx

/-- Restricting a bicontinuous star-algebra equivalence of the ambient operator algebras that
maps generators to the other side in both directions. -/
def restrictEquiv {G H : Type} [Group G] [Group H]
    (Φ : (L2 G →L[ℂ] L2 G) ≃⋆ₐ[ℂ] (L2 H →L[ℂ] L2 H)) (hΦ : Continuous Φ)
    (hΦ' : Continuous Φ.symm)
    (h1 : ∀ T ∈ elementaryStableOps G, Φ T ∈ stabilizedReducedGroupCStar H)
    (h2 : ∀ T ∈ elementaryStableOps H, Φ.symm T ∈ stabilizedReducedGroupCStar G) :
    stabilizedReducedGroupCStar G ≃⋆ₐ[ℂ] stabilizedReducedGroupCStar H where
  toFun x := ⟨Φ x.1, mem_of_gens Φ hΦ h1 x.1 x.2⟩
  invFun y := ⟨Φ.symm y.1, mem_of_gens Φ.symm hΦ' h2 y.1 y.2⟩
  left_inv x := Subtype.ext (Φ.symm_apply_apply x.1)
  right_inv y := Subtype.ext (Φ.apply_symm_apply y.1)
  map_mul' x y := Subtype.ext (map_mul Φ x.1 y.1)
  map_add' x y := Subtype.ext (map_add Φ x.1 y.1)
  map_star' x := Subtype.ext (map_star Φ x.1)
  map_smul' r x := Subtype.ext (Φ.map_smul' r x.1)

theorem conj_continuous {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℂ] F) : Continuous (LinearIsometryEquiv.conjStarAlgEquiv e) := by
  have : (LinearIsometryEquiv.conjStarAlgEquiv e : (E →L[ℂ] E) → (F →L[ℂ] F)) =
      fun T => ((e : E →L[ℂ] F).comp T).comp (e.symm : F →L[ℂ] E) := by
    funext T
    ext y
    simp
  rw [this]
  exact (continuous_const.clm_comp continuous_id).clm_comp continuous_const

theorem conj_symm_continuous {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℂ] F) : Continuous (LinearIsometryEquiv.conjStarAlgEquiv e).symm := by
  have : ((LinearIsometryEquiv.conjStarAlgEquiv e).symm : (F →L[ℂ] F) → (E →L[ℂ] E)) =
      fun T => ((e.symm : F →L[ℂ] E).comp T).comp (e : E →L[ℂ] F) := by
    funext T
    ext y
    simp
  rw [this]
  exact (continuous_const.clm_comp continuous_id).clm_comp continuous_const

section Sanity

theorem reMem {α β : Type} (σ : α ≃ β) (f : lp (fun _ : α => ℂ) 2) :
    Memℓp (fun b => f (σ.symm b)) 2 := by
  apply memℓp_gen
  rw [ENNReal.toReal_ofNat]
  have h := (lp.memℓp f).summable (by norm_num : 0 < (2 : ENNReal).toReal)
  rw [ENNReal.toReal_ofNat] at h
  exact (σ.symm.summable_iff (f := fun a => ‖f a‖ ^ (2:ℝ))).mpr h

def reLp {α β : Type} (σ : α ≃ β) (f : lp (fun _ : α => ℂ) 2) : lp (fun _ : β => ℂ) 2 :=
  ⟨fun b => f (σ.symm b), reMem σ f⟩

theorem reLp_apply {α β : Type} (σ : α ≃ β) (f : lp (fun _ : α => ℂ) 2) (b : β) :
    reLp σ f b = f (σ.symm b) := rfl

theorem reLp_norm_le {α β : Type} (σ : α ≃ β) (f : lp (fun _ : α => ℂ) 2) :
    ‖reLp σ f‖ ≤ ‖f‖ := by
  apply lp.norm_le_of_tsum_le (by norm_num : 0 < (2 : ENNReal).toReal) (norm_nonneg f)
  rw [lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) f]
  exact le_of_eq (σ.symm.tsum_eq (fun a => ‖f a‖ ^ (2 : ENNReal).toReal))

theorem reLp_symm {α β : Type} (σ : α ≃ β) (f : lp (fun _ : α => ℂ) 2) :
    reLp σ.symm (reLp σ f) = f := by
  ext a
  simp [reLp_apply]

def reIso {α β : Type} (σ : α ≃ β) : lp (fun _ : α => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : β => ℂ) 2 where
  toFun := reLp σ
  invFun := reLp σ.symm
  left_inv f := reLp_symm σ f
  right_inv f := by simpa using reLp_symm σ.symm f
  map_add' f f' := by
    ext b
    simp [reLp_apply]
  map_smul' c f := by
    ext b
    simp [reLp_apply]
  norm_map' f := by
    apply le_antisymm (reLp_norm_le σ f)
    calc ‖f‖ = ‖reLp σ.symm (reLp σ f)‖ := by rw [reLp_symm]
      _ ≤ ‖reLp σ f‖ := reLp_norm_le σ.symm _

theorem reIso_apply {α β : Type} (σ : α ≃ β) (f : lp (fun _ : α => ℂ) 2) (b : β) :
    reIso σ f b = f (σ.symm b) := rfl


theorem elemOp_mem_cstar {G : Type} [Group G] (g : G) (i j : ℕ) :
    elemOp g i j ∈ stabilizedReducedGroupCStar G :=
  NonUnitalStarSubalgebra.le_topologicalClosure _
    (NonUnitalStarAlgebra.subset_adjoin ℂ _ (elemOp_mem g i j))

/-- The relabelling `G × ℕ ≃ H × ℕ` induced by a group isomorphism. -/
def prodEquiv {G H : Type} [Group G] [Group H] (φ : G ≃* H) : G × ℕ ≃ H × ℕ :=
  Equiv.prodCongr φ.toEquiv (Equiv.refl ℕ)

theorem conj_elemOp {G H : Type} [Group G] [Group H] (φ : G ≃* H) (g : G) (i j : ℕ) :
    LinearIsometryEquiv.conjStarAlgEquiv (reIso (prodEquiv φ)) (elemOp g i j) =
      elemOp (φ g) i j := by
  ext f p
  change reLp (prodEquiv φ) (elemOp g i j (reLp (prodEquiv φ).symm f)) p = elemOp (φ g) i j f p
  simp only [reLp_apply, elemOp_apply, prodEquiv]
  simp [map_mul, map_inv]

/-- Sanity check of the reduction: isomorphic groups give isomorphic stabilized algebras,
so the only genuine obstruction in `main` is `IsEmpty (G ≃* H)`. -/
theorem stablyIso_of_mulEquiv {G H : Type} [Group G] [Group H] (φ : G ≃* H) :
    Nonempty (stabilizedReducedGroupCStar G ≃⋆ₐ[ℂ] stabilizedReducedGroupCStar H) := by
  refine ⟨restrictEquiv (LinearIsometryEquiv.conjStarAlgEquiv (reIso (prodEquiv φ)))
    (conj_continuous _) (conj_symm_continuous _) ?_ ?_⟩
  · intro T hT
    obtain ⟨g, i, j, rfl⟩ := eq_elemOp_of_mem hT
    rw [conj_elemOp]
    exact elemOp_mem_cstar _ _ _
  · intro T hT
    obtain ⟨h, i, j, rfl⟩ := eq_elemOp_of_mem hT
    have e : (LinearIsometryEquiv.conjStarAlgEquiv (reIso (prodEquiv φ))).symm
        (elemOp h i j) = elemOp (φ.symm h) i j := by
      rw [StarAlgEquiv.symm_apply_eq, conj_elemOp, MulEquiv.apply_symm_apply]
    rw [e]
    exact elemOp_mem_cstar _ _ _

end Sanity

section TorsionFree

/-- Mathlib's torsion-freeness implies the problem's `IsTorsionFree`. -/
theorem isTorsionFree_of_isMulTorsionFree (G : Type) [Group G] [IsMulTorsionFree G] :
    IsTorsionFree G := by
  intro g n hn hg
  have h : g ^ n = (1 : G) ^ n := by rw [hg, one_pow]
  exact pow_left_injective hn.ne' h

/-- Torsion-freeness pulls back along injective homomorphisms (e.g. to subgroups). -/
theorem isTorsionFree_of_injective {G H : Type} [Group G] [Group H] (f : G →* H)
    (hf : Function.Injective f) (hH : IsTorsionFree H) : IsTorsionFree G := by
  intro g n hn hg
  apply hf
  rw [map_one]
  exact hH (f g) n hn (by rw [← map_pow, hg, map_one])

/-- Torsion-freeness is closed under extensions: if the kernel and the image are torsion-free,
so is the middle group. -/
theorem isTorsionFree_of_extension {G Q : Type} [Group G] [Group Q] (p : G →* Q)
    (hker : ∀ g : G, p g = 1 → ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1)
    (hQ : IsTorsionFree Q) : IsTorsionFree G := by
  intro g n hn hg
  apply hker g _ n hn hg
  exact hQ (p g) n hn (by rw [← map_pow, hg, map_one])

/-- The infinite cyclic group is torsion-free. -/
theorem isTorsionFree_multiplicative_int : IsTorsionFree (Multiplicative ℤ) :=
  isTorsionFree_of_isMulTorsionFree _

/-- Torsion-freeness transports along group isomorphisms. -/
theorem isTorsionFree_of_mulEquiv {G H : Type} [Group G] [Group H] (φ : G ≃* H)
    (hH : IsTorsionFree H) : IsTorsionFree G :=
  isTorsionFree_of_injective φ.toMonoidHom φ.injective hH

end TorsionFree

/-- One-sided version: the forward generator conditions alone give an injective
star-algebra homomorphism `C*_r(G) ⊗ K → C*_r(H) ⊗ K`. -/
theorem embedding_of_forward {G H : Type} [Group G] [Group H] (e : L2 G ≃ₗᵢ[ℂ] L2 H)
    (a1 : ∀ g : G, LinearIsometryEquiv.conjStarAlgEquiv e (elemOp g 0 0) ∈
      stabilizedReducedGroupCStar H)
    (a2 : ∀ i : ℕ, LinearIsometryEquiv.conjStarAlgEquiv e (elemOp (1 : G) i 0) ∈
      stabilizedReducedGroupCStar H) :
    ∃ ψ : stabilizedReducedGroupCStar G →⋆ₙₐ[ℂ] stabilizedReducedGroupCStar H,
      Function.Injective ψ := by
  let Φ := LinearIsometryEquiv.conjStarAlgEquiv e
  have hmem := mem_of_gens Φ (conj_continuous e) (gens_of_basic Φ a1 a2)
  refine ⟨{ toFun := fun x => ⟨Φ x.1, hmem x.1 x.2⟩
            map_smul' := fun r x => Subtype.ext (Φ.map_smul' r x.1)
            map_zero' := Subtype.ext (map_zero Φ)
            map_add' := fun x y => Subtype.ext (map_add Φ x.1 y.1)
            map_mul' := fun x y => Subtype.ext (map_mul Φ x.1 y.1)
            map_star' := fun x => Subtype.ext (map_star Φ x.1) }, ?_⟩
  intro x y hxy
  apply Subtype.ext
  apply Φ.injective
  exact congrArg Subtype.val hxy

/-- Conjugation by `e.symm` is the inverse of conjugation by `e`; so the backward generator
conditions in `exists_spatial_pair` are the forward conditions for the swapped pair `(H, G, e.symm)`. -/
theorem conj_symm_eq {G H : Type} [Group G] [Group H] (e : L2 G ≃ₗᵢ[ℂ] L2 H)
    (T : L2 H →L[ℂ] L2 H) :
    (LinearIsometryEquiv.conjStarAlgEquiv e).symm T =
      LinearIsometryEquiv.conjStarAlgEquiv e.symm T := by
  ext y
  simp

section Letters
open Monoid Monoid.CoprodI
variable {K : Type} [Group K]
abbrev Double (K : Type) [Group K] := CoprodI (fun _ : Bool => K)
def letter (i : Bool) : K →* Double K := of (i := i) (M := fun _ : Bool => K)

inductive Alt : Bool → Bool → ℕ → Double K → Prop
| nil (i) : Alt i i 0 1
| cons {i j n a g} (ha : a ≠ (1 : K)) (h : Alt (!i) j n g) :
    Alt i j (n+1) (letter i a * g)

variable {i j k : Bool} {n m : ℕ} {g h : Double K}

theorem Alt.join (u : Alt i j n g) (v : Alt j k m h) : Alt i k (m+n) (g*h) := by
  induction u with
  | nil => simpa using v
  | cons ha _ ih => rw [mul_assoc]; exact .cons ha (ih v)

theorem Alt.single {a : K} (i : Bool) (ha : a ≠ 1) : Alt i (!i) 1 (letter i a) := by
  simpa using Alt.cons (i := i) ha (.nil (!i))

def front (g : Double K) : Monoid.CoprodI.Word (fun _ : Bool => K) := by
  classical
  exact Word.equiv g

theorem front_prod (w : Word (fun _ : Bool => K)) : front w.prod = w := by
  classical
  exact Word.equiv.apply_symm_apply w

theorem prod_front (g : Double K) : (front g).prod = g := by
  classical
  exact Word.equiv.symm_apply_apply g

theorem Alt.data (u : Alt i j n g) :
    (front g).toList.length = n ∧ ((front g).fstIdx = some i ∨ (front g).fstIdx = none) := by
  induction u with
  | nil =>
    rw [← Word.prod_empty (M := fun _ : Bool => K), front_prod]
    exact ⟨rfl, Or.inr rfl⟩
  | @cons i j n a g ha u ih =>
    have hn : (front g).fstIdx ≠ some i := by
      rcases ih.2 with e|e <;> simp [e]
    have eq := Word.prod_cons i a (front g) ha hn
    rw [prod_front] at eq
    change _ = letter i a * g at eq
    rw [← eq, front_prod]
    exact ⟨congrArg Nat.succ ih.1, Or.inl (Word.fstIdx_cons _ _ _ _)⟩

theorem alt_all (g : Double K) : ∃ i j n, Alt i j n g := by
  induction g using Monoid.CoprodI.induction_left with
  | one => exact ⟨_, _, _, .nil true⟩
  | @mul i a g ih =>
    change ∃ p q r, Alt p q r (letter i a * g)
    obtain ⟨p,q,r,w⟩ := ih
    by_cases ha : a = 1
    · rw [ha,map_one,one_mul]; exact ⟨_,_,_,w⟩
    by_cases e : p = !i
    · subst p; exact ⟨_,_,_,.cons ha w⟩
    have : p = i := by cases i <;> cases p <;> simp_all only [Bool.not_true, Bool.not_false, not_true_eq_false]
    subst p
    cases w with
    | nil => rw [mul_one]; exact ⟨_,_,_,.single _ ha⟩
    | @cons _ j n b g hb w =>
      rw [← mul_assoc, ← map_mul]
      by_cases hab : a*b = 1
      · rw [hab,map_one,one_mul]; exact ⟨_,_,_,w⟩
      exact ⟨_,_,_,.cons hab w⟩

theorem Alt.leftBound (w : Alt i j n g) (a : K) (p : Bool) :
    ∃ s t r, Alt s t r (letter p a * g) ∧ r ≤ n+1 ∧ (p = i → 0 < n → r ≤ n) := by
  by_cases ha : a = 1
  · rw [ha,map_one,one_mul]; exact ⟨_,_,_,w,by omega,by omega⟩
  by_cases e : i = !p
  · subst i; exact ⟨_,_,_,.cons ha w, le_rfl, by simp⟩
  have : i = p := by cases p <;> cases i <;> simp_all
  subst p
  cases w with
  | nil => rw [mul_one]; exact ⟨_,_,_,.single _ ha,le_rfl,by simp⟩
  | @cons _ j n b g hb w =>
    rw [← mul_assoc, ← map_mul]
    by_cases hab : a*b = 1
    · rw [hab,map_one,one_mul]; exact ⟨_,_,_,w,by omega,by omega⟩
    exact ⟨_,_,_,.cons hab w,by omega,by omega⟩

theorem Alt.reverse (w : Alt i j n g) : Alt (!j) (!i) n g⁻¹ := by
  induction w with
  | nil => rw [inv_one]; exact .nil _
  | @cons i j n a g ha w ih =>
    simp only [mul_inv_rev, ← map_inv, Bool.not_not] at *
    simpa only [Nat.add_comm 1] using ih.join (.single i (inv_ne_one.mpr ha))

theorem Alt.eqLen (w : Alt i j n g) {p q : Bool} (v : Alt p q m g) : n = m :=
  w.data.1.symm.trans v.data.1

theorem Alt.tf (tf : IsTorsionFree K) (w : Alt i j n g) (r : ℕ) (hr : 0 < r)
    (hg : g ^ r = 1) : g = 1 := by
  induction n using Nat.strong_induction_on generalizing i j g with
  | h n ih =>
    by_cases e : i = j
    · subst j
      have aux (s : ℕ) : Alt i i (n*s) (g^s) := by
        induction s with
        | zero => rw [pow_zero, mul_zero]; exact .nil _
        | succ s hs => rw [pow_succ', Nat.mul_succ]; exact w.join hs
      have hx := aux r
      rw [hg] at hx
      have hn := hx.eqLen (.nil i)
      have hn' := (Nat.mul_eq_zero.mp hn).resolve_right hr.ne'
      subst n
      cases w
      rfl
    have hej : (!j) = i := by cases i <;> cases j <;> simp_all
    cases w with
    | nil => rfl
    | @cons i j n a g ha w =>
      cases n with
      | zero =>
        cases w
        rw [mul_one] at *
        have hinj : Function.Injective (letter (K := K) i) := of_injective (M := fun _ : Bool => K) i
        rw [tf a r hr (hinj (by rw [map_pow,hg,map_one])),map_one]
      | succ n =>
        obtain ⟨s,t,l,v,_,hl⟩ := w.reverse.leftBound a⁻¹ i
        have v' := v.reverse
        rw [mul_inv_rev, inv_inv, map_inv, inv_inv] at v'
        have heq : (g * letter i a) ^ r = 1 := by
          calc
            _ = (g * (letter i a * g) * g⁻¹) ^ r := by simp [mul_assoc]
            _ = 1 := by rw [conj_pow,hg,mul_one,mul_inv_cancel]
        have hg' := ih l (Nat.lt_succ_of_le (hl hej.symm (by omega))) v' heq
        exact mul_eq_one_comm.mp hg'

theorem double_tf (tf : IsTorsionFree K) : IsTorsionFree (Double K) := by
  intro g r hr hg
  obtain ⟨_,_,_,w⟩ := alt_all g
  exact w.tf tf r hr hg

theorem Alt.cycle {a b : K} (ha : a ≠ 1) (hb : b ≠ 1)
    (w : Alt i j n g) (hc : Commute g (letter j a * letter (!j) b)) (hn : n ≠ 0) :
    i = j := by
  have u := w.join ((Alt.single j ha).join (.single (!j) hb))
  rw [hc.eq, mul_assoc] at u
  obtain ⟨p,q,r,v,_,hv⟩ := w.leftBound b (!j)
  obtain ⟨s,t,l,v',hl,_⟩ := v.leftBound a j
  have := u.eqLen v'
  by_contra h
  have he : (!j) = i := by cases i <;> cases j <;> simp_all
  specialize hv he (by omega)
  omega

theorem Alt.peel {a b c d : K} (ha : a ≠ 1) (hb : b ≠ 1)
    (w : Alt i j (n+1) g) (hc : g * (letter j a * letter (!j) b) =
       letter i c * (letter (!i) d * g)) :
    ∃ h, Alt (!i) j n h ∧ g = letter i c * h := by
  cases w with
  | @cons i j n e f he v =>
    refine ⟨f, v, ?_⟩
    rw [mul_assoc] at hc
    have hh := v.join ((Alt.single j ha).join (.single (!j) hb))
    by_cases hec : c⁻¹ * e = 1
    · rw [inv_mul_eq_one.mp hec]
    have hl := Alt.cons (i := i) hec hh
    rw [map_mul, mul_assoc, hc, map_inv, inv_mul_cancel_left] at hl
    obtain ⟨s,t,r,w',hr,_⟩ := (Alt.cons (i := i) he v).leftBound d (!i)
    have := hl.eqLen w'
    exfalso; omega

theorem Alt.central {a b : K} (ha : a ≠ 1) (hb : b ≠ 1)
    (w : Alt i j n g) (hc : Commute g (letter j a * letter (!j) b)) :
    ∃ r : ℕ, g = (letter j a * letter (!j) b) ^ r := by
  induction n using Nat.strong_induction_on generalizing i j g with
  | h n ih =>
    cases n with
    | zero => cases w; exact ⟨0, (pow_zero _).symm⟩
    | succ n =>
      have hij := w.cycle ha hb hc (by omega)
      subst i
      obtain ⟨u,hu,rfl⟩ := w.peel ha hb (hc.eq.trans (mul_assoc _ _ _))
      cases n with
      | zero => cases j <;> cases hu
      | succ n =>
        have he : u * (letter j a * letter (!j) b) = letter (!j) b * (letter j a * u) := by
          apply mul_left_cancel (a := letter j a)
          rw [← mul_assoc, hc.eq, mul_assoc]
        obtain ⟨v,hv,rfl⟩ := hu.peel (c := b) (d := a) ha hb (by simpa using he)
        rw [Bool.not_not] at hv
        have hc' : Commute v (letter j a * letter (!j) b) := by
          apply mul_left_cancel (a := letter (!j) b)
          simpa only [mul_assoc] using he
        obtain ⟨r,er⟩ := ih n (by omega) hv hc'
        exact ⟨r+1, by rw [pow_succ',er,mul_assoc]⟩

theorem double_central {a b : K} (ha : a ≠ 1) (hb : b ≠ 1)
    (hc : Commute g (letter false a * letter true b)) :
    ∃ r : ℤ, g = (letter false a * letter true b) ^ r := by
  obtain ⟨i,j,n,w⟩ := alt_all g
  cases j
  · obtain ⟨r,e⟩ := w.central ha hb hc
    exact ⟨r,by simpa using e⟩
  · obtain ⟨r,e⟩ := w.central (inv_ne_one.mpr hb) (inv_ne_one.mpr ha)
      (by simpa [mul_inv_rev] using hc.inv_right)
    exact ⟨-(r : ℤ),by rw [zpow_neg, zpow_natCast, ← inv_pow,mul_inv_rev]; simpa using e⟩
end Letters

structure Klein where
  x : ℤ
  y : ℤ
  deriving DecidableEq

namespace Klein
def km (a b : Klein) : Klein := ⟨a.x + if a.y % 2 = 0 then b.x else -b.x, a.y+b.y⟩
instance : Group Klein where
  one := ⟨0,0⟩
  mul := km
  inv a := ⟨if a.y % 2 = 0 then -a.x else a.x,-a.y⟩
  mul_assoc a b c := by
    change km (km a b) c = km a (km b c)
    simp only [km, mk.injEq]
    split_ifs <;> omega
  one_mul a := by change km ⟨0,0⟩ a = a; simp [km]
  mul_one a := by change km a ⟨0,0⟩ = a; simp [km]
  inv_mul_cancel a := by
    change km ⟨if a.y % 2 = 0 then -a.x else a.x,-a.y⟩ a = ⟨0,0⟩
    simp only [km, mk.injEq]
    split_ifs <;> omega

def a : Klein := ⟨1,0⟩
def c : Klein := ⟨0,1⟩
theorem rev : c * a = a⁻¹ * c := rfl
theorem a2 : a^2 ≠ 1 := by decide
theorem c2 : c^2 ≠ 1 := by decide
theorem ac : a * c ≠ c * a := by decide
theorem cp (d : Klein) : Commute (c^2) d := by
  change Klein.mk (0+d.x) (2+d.y) = Klein.mk (d.x + if d.y % 2 = 0 then 0 else -0) (d.y+2)
  simp [add_comm]

theorem tf : IsTorsionFree Klein := by
  intro d n hn he
  have yp (k : ℕ) : (d^k).y = k*d.y := by
    induction k with
    | zero => change 0 = _; simp
    | succ k ih =>
      rw [pow_succ]
      change (d^k).y + d.y = _
      rw [ih]; push_cast; ring
  have hy := yp n
  rw [he] at hy
  change 0 = _ at hy
  have hd := (mul_eq_zero.mp hy.symm).resolve_left (Int.natCast_ne_zero.mpr hn.ne')
  have xp (k : ℕ) : (d^k).x = k*d.x := by
    induction k with
    | zero => change 0 = _; simp
    | succ k ih =>
      rw [pow_succ']
      change d.x + (if d.y % 2 = 0 then (d^k).x else -(d^k).x) = _
      simp [hd, ih]; ring
  have hx := xp n
  rw [he] at hx
  change 0 = _ at hx
  have he' := (mul_eq_zero.mp hx.symm).resolve_left (Int.natCast_ne_zero.mpr hn.ne')
  cases d
  simp only at hd he'
  subst_vars
  rfl
end Klein

abbrev D := Double Klein
def t : D := letter true (Klein.c^2)
def y : D := letter false (Klein.a^2) * t

section Tail
variable {A : Type} [Group A]

def tails (s : A) : Subgroup (ℕ → A) where
  carrier := {f | ∃ (r : ℤ) (N : ℕ), ∀ n ≥ N, f n = s^r}
  one_mem' := ⟨0,0,fun _ _ => (zpow_zero _).symm⟩
  mul_mem' := by
    rintro f g ⟨r,N,h⟩ ⟨q,M,h'⟩
    exact ⟨r+q,max N M,fun n hn => by rw [Pi.mul_apply,h n (by omega),h' n (by omega),zpow_add]⟩
  inv_mem' := by
    rintro f ⟨r,N,h⟩
    exact ⟨-r,N,fun n hn => by rw [Pi.inv_apply,h n hn,zpow_neg]⟩

def coord (s : A) (n : ℕ) : A →* tails s where
  toFun a := ⟨fun m => if m = n then a else 1,0,n+1,fun m hm => by
    simp [show m ≠ n by omega]⟩
  map_one' := by ext m; simp
  map_mul' a b := by ext m; simp; split <;> simp

def diag (s : A) : tails s := ⟨fun _ => s,1,0,fun _ _ => (zpow_one _).symm⟩

theorem tails_tf (tf : IsTorsionFree A) (s : A) : IsTorsionFree (tails s) := by
  intro f n hn hf
  apply Subtype.ext
  funext m
  exact tf (f.val m) n hn (by simpa using congrArg (fun z : tails s => z.val m) hf)
end Tail

theorem tail_rich (f : tails t) : ∃ p q : tails t, Commute f p ∧ Commute f q ∧ p*q ≠ q*p := by
  obtain ⟨r,N,hN⟩ := f.property
  have aux (z : Klein) : Commute f (coord t N (letter true z)) := by
    apply Subtype.ext
    funext m
    change f.val m * (if m = N then letter true z else 1) =
      (if m = N then letter true z else 1) * f.val m
    split
    · subst m; rw [hN N le_rfl]
      exact ((Klein.cp z).map (letter true)).zpow_left r
    · simp
  refine ⟨_,_,aux Klein.a,aux Klein.c,?_⟩
  intro he
  have h : letter true Klein.a * letter true Klein.c = letter true Klein.c * letter true Klein.a :=
    by simpa [coord] using congrArg (fun z : tails t => z.val N) he
  rw [← map_mul,← map_mul] at h
  exact Klein.ac (Monoid.CoprodI.of_injective (M := fun _ : Bool => Klein) true h)

theorem tails_distinct : IsEmpty (tails t ≃* tails y) := by
  constructor
  intro e
  obtain ⟨p,q,hp,hq,hne⟩ := tail_rich (e.symm (diag y))
  have aux (p : tails t) (hp : Commute (e.symm (diag y)) p) (n : ℕ) :
      ∃ r : ℤ, (e p).val n = y ^ r := by
    apply double_central Klein.a2 Klein.c2
    have h := hp.symm.map e
    rw [e.apply_symm_apply] at h
    exact congrArg (fun z : tails y => z.val n) h.eq
  apply hne
  apply e.injective
  rw [map_mul,map_mul]
  apply Subtype.ext
  funext n
  change (e p).val n * (e q).val n = (e q).val n * (e p).val n
  obtain ⟨r,hr⟩ := aux p hp n
  obtain ⟨s,hs⟩ := aux q hq n
  rw [hr,hs,← zpow_add,← zpow_add,add_comm]


section Tower
variable {R : Type} [NormedRing R] [StarRing R] [CStarRing R] [Nontrivial R]
  {P A B : R} {δ : ℝ}

structure Step (P A B : R) (δ : ℝ) : Prop where
  ua : A ∈ unitary R
  ub : B ∈ unitary R
  sa : P * (A * P) = A * P
  sb : P * (B * P) = B * P
  diff : ‖A * star B - 1‖ ≤ δ
  low : ‖(1-P) * (A * star B - 1) * (1-P)‖ ≤ δ^2
  high : ‖P * (star A * (A * star B - 1) * B) * P‖ ≤ δ^2

theorem wrap_le (ha : A ∈ unitary R) (hb : B ∈ unitary R) (x : R) :
    ‖A * x * star B‖ ≤ ‖x‖ := by
  have h := norm_mul_le (A*x) (star B)
  rw [norm_star, CStarRing.norm_of_mem_unitary hb, mul_one] at h
  exact h.trans (by simpa [CStarRing.norm_of_mem_unitary ha] using norm_mul_le A x)

def gap (P A : R) := P - A * P * star A

theorem gap_left (hs : P * (A * P) = A * P) : P * gap P A = P*P - A*P*star A := by
  rw [gap,mul_sub,← mul_assoc P (A*P),hs]

theorem gap_star (hp : star P = P) (A : R) : star (gap P A) = gap P A := by
  simp only [gap,star_sub,star_mul,star_star,hp,mul_assoc]

theorem gap_kill (ha : A ∈ unitary R) (hs : P * (A * P) = A * P) (hi : P*P = P) :
    gap P A * (A*P) = 0 := by
  rw [gap,sub_mul,hs,← mul_assoc, mul_assoc (A*P),ha.1,mul_one,mul_assoc,hi,sub_self]

theorem gap_id (ha : A ∈ unitary R) (hs : P * (A * P) = A * P) (hi : P*P = P)
    (hp : star P = P) : gap P A * gap P A = gap P A := by
  have h : gap P A * P = gap P A := by
    have e := congrArg star (gap_left hs)
    rw [hi,star_mul,gap_star hp,hp] at e
    exact e.trans (gap_star hp A)
  conv => lhs; rhs; unfold gap
  rw [mul_sub,h,← mul_assoc,gap_kill ha hs hi,zero_mul,sub_zero]

theorem proj_norm (hp : star P = P) (hi : P*P = P) : ‖P‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := P)
  rw [hp,hi] at h
  nlinarith

theorem tower_add (hp : star P = P) (hi : P*P = P)
    (ha : A ∈ unitary R) (hb : B ∈ unitary R) (hs : P * (A * P) = A * P)
    {x : R} (hx : P*x = x) (d : R) :
    P * (gap P A * d + A*x*star B) = gap P A * d + A*x*star B ∧
    ‖gap P A * d + A*x*star B‖ ^ 2 ≤ ‖d‖ ^ 2 + ‖x‖ ^ 2 := by
  have e : A*x*star B = A*P*x*star B := by rw [mul_assoc A P,hx]
  have hz : star (gap P A * d) * (A*x*star B) = 0 := by
    rw [e,star_mul,gap_star hp,mul_assoc,← mul_assoc (gap P A),← mul_assoc (gap P A),
      gap_kill ha hs hi,zero_mul,zero_mul,mul_zero]
  constructor
  · rw [mul_add,← mul_assoc,gap_left hs,hi,e,← mul_assoc P,← mul_assoc P,hs]; rfl
  · have hz' := congrArg star hz
    rw [star_zero,star_mul,star_star] at hz'
    rw [sq,← CStarRing.norm_star_mul_self,star_add,add_mul,mul_add,mul_add,hz,hz',
      add_zero,zero_add]
    refine (norm_add_le _ _).trans ?_
    rw [CStarRing.norm_star_mul_self,CStarRing.norm_star_mul_self,sq,sq]
    have hn : ‖gap P A * d‖ ≤ ‖d‖ :=
      (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
        (proj_norm (gap_star hp A) (gap_id ha hs hi hp)))
    exact add_le_add (mul_self_le_mul_self (norm_nonneg _) hn)
      (mul_self_le_mul_self (norm_nonneg _) (wrap_le ha hb x))

theorem defect (hp : star P = P) (hi : P*P = P) (h : Step P A B δ) :
    ‖(1-gap P A) * (A * star B - 1) * (1-gap P B)‖ ≤ 2 * δ^2 := by
  let d := A * star B - 1
  have cross (a b : R) (ha : a ∈ unitary R) (hb : b ∈ unitary R)
      (sa : P * (a * P) = a * P) (sb : P * (b * P) = b * P) :
      (1-P) * (a * star b - 1) * (b * P * star b) = 0 := by
    have k (x : R) (hx : P * (x * P) = x * P) : (1-P)*(x*P) = 0 := by
      rw [sub_mul,one_mul,hx,sub_self]
    have eq : (a*star b-1)*(b*P*star b) = a*P*star b - b*P*star b := by
      rw [sub_mul,one_mul,← mul_assoc,← mul_assoc,mul_assoc a (star b),hb.1,mul_one]
    rw [mul_assoc,eq,mul_sub,← mul_assoc (1-P),← mul_assoc (1-P) (b*P),
      k a sa,k b sb,zero_mul,sub_zero]
  have cr := cross A B h.ua h.ub h.sa h.sb
  have cl := congrArg star (cross B A h.ub h.ua h.sb h.sa)
  simp only [star_mul,star_star,star_sub,star_one,hp,star_zero,← mul_assoc] at cl
  have eq : (1-gap P A) * d * (1-gap P B) =
      (1-P)*d*(1-P) + A * (P * (star A * d * B) * P) * star B := by
    have hh (x : R) : 1-gap P x = 1-P+x*P*star x := by unfold gap; abel
    rw [hh,hh,add_mul,add_mul,mul_add,mul_add]
    change A * P * star A * d * (1 - P) = 0 at cl
    change (1-P)*d*(B*P*star B) = 0 at cr
    rw [cl,cr,add_zero,zero_add]
    simp only [mul_assoc]
  rw [eq,two_mul]
  exact (norm_add_le _ _).trans (add_le_add h.low ((wrap_le h.ua h.ub _).trans h.high))

structure Decomp (P w : R) (n : ℕ) (δ : ℝ) : Prop where
  parts : ∃ x y z : R, w - 1 = x + star y + z ∧ P*x=x ∧ P*y=y ∧
    ‖x‖^2 ≤ n*δ^2 ∧ ‖y‖^2 ≤ n*δ^2 ∧ ‖z‖ ≤ n*(2*δ^2)

theorem Decomp.next (hp : star P = P) (hi : P*P = P) (h : Step P A B δ)
    {w : R} {n : ℕ} (hw : Decomp P w n δ) : Decomp P (A*w*star B) (n+1) δ := by
  obtain ⟨x,y,z,eq,hx,hy,bx,by',bz⟩ := hw.parts
  let d := A*star B-1
  let d' := star ((1-gap P A)*d)
  have hd : ‖d'‖ ≤ δ := by
    have h1 : star (1-gap P A) = 1-gap P A := by rw [star_sub,star_one,gap_star hp]
    have h2 : (1-gap P A)*(1-gap P A) = 1-gap P A := by
      rw [sub_mul,one_mul,mul_sub,mul_one,gap_id h.ua h.sa hi hp,sub_self,sub_zero]
    rw [show d' = _ from rfl, norm_star]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (proj_norm h1 h2)).trans h.diff)
  obtain ⟨ex,b1⟩ := tower_add hp hi h.ua h.ub h.sa hx d
  obtain ⟨ey,b2⟩ := tower_add hp hi h.ub h.ua h.sb hy d'
  refine ⟨⟨_,_,(1-gap P A)*d*(1-gap P B)+A*z*star B,?_,ex,ey,?_,?_,?_⟩⟩
  · have hw' : w = x + star y + z + 1 := by rw [← eq,sub_add_cancel]
    rw [hw',star_add,star_mul,star_mul,star_mul,star_star,star_star,gap_star hp]
    unfold d
    noncomm_ring
  · push_cast
    nlinarith [show ‖d‖ ≤ δ from h.diff,norm_nonneg d]
  · push_cast
    nlinarith [norm_nonneg d']
  · push_cast
    rw [add_mul,one_mul,add_comm ((n:ℝ)*_)]
    exact (norm_add_le _ _).trans (add_le_add (defect hp hi h) ((wrap_le h.ua h.ub z).trans bz))

theorem tower (hp : star P = P) (hi : P*P = P) (u : ℕ → R)
    [NormedAlgebra ℂ R] [StarModule ℂ R] (S : StarSubalgebra ℂ R) (hu : ∀ i, u i ∈ S)
    (hs : ∀ i, Step P (u i) (u (i+1)) δ) (n : ℕ) :
    ∃ w ∈ S, w ∈ unitary R ∧ Decomp P (u 0*w*star (w*u (n+1))) (n+1) δ := by
  induction n generalizing u with
  | zero =>
    refine ⟨1,one_mem _,one_mem _,?_⟩
    rw [mul_one,one_mul]
    have ho : Decomp P 1 0 δ := ⟨0,0,0, by simp⟩
    simpa using ho.next hp hi (hs 0)
  | succ n ih =>
    obtain ⟨w,hw,hw',hn⟩ := ih (fun i => u (i+1)) (fun i => hu _) (fun i => hs _)
    refine ⟨u 1*w,mul_mem (hu _) hw,mul_mem (hs 0).ub hw',?_⟩
    simpa only [star_mul,mul_assoc] using hn.next hp hi (hs 0)

theorem Decomp.bound {w : R} {n : ℕ} (hw : Decomp P w n δ) :
    ‖w-1‖ ≤ 2*Real.sqrt (n*δ^2) + n*(2*δ^2) := by
  obtain ⟨x,y,z,eq,_,_,bx,by',bz⟩ := hw.parts
  rw [eq,two_mul]
  apply (norm_add_le _ _).trans
  refine add_le_add ((norm_add_le _ _).trans ?_) bz
  rw [norm_star]
  exact add_le_add (Real.le_sqrt_of_sq_le bx) (Real.le_sqrt_of_sq_le by')
end Tower

section Regular
open scoped InnerProductSpace
open Filter Topology
open scoped Classical
abbrev Ops (G : Type) := L2 G →L[ℂ] L2 G
variable {G H : Type} [Group G] [Group H]

def reg (a : G) : Ops G :=
  (reIso (Equiv.prodCongr (Equiv.mulLeft a) (Equiv.refl ℕ))).toContinuousLinearEquiv.toContinuousLinearMap

theorem ra (a : G) (f : L2 G) (p : G × ℕ) : reg a f p = f (a⁻¹ * p.1,p.2) := rfl

@[simp] theorem r1 : reg (1 : G) = 1 := by
  ext f p
  change reg 1 f p = f p
  simp [ra]

theorem rm (a b : G) : reg (a*b) = reg a * reg b := by
  ext f p
  change reg (a*b) f p = reg a (reg b f) p
  simp [ra,mul_assoc]

@[simp] theorem rs (a : G) : star (reg a) = reg a⁻¹ := by
  rw [ContinuousLinearMap.star_eq_adjoint,eq_comm,ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  rw [← (Equiv.prodCongr (Equiv.mulLeft a) (Equiv.refl ℕ)).tsum_eq
    (fun p => inner ℂ (x p) (reg a y p))]
  congr 1
  funext p
  change inner ℂ (x ((a⁻¹)⁻¹*p.1,p.2)) (y p) =
    inner ℂ (x (a*p.1,p.2)) (y (a⁻¹*(a*p.1),p.2))
  simp

theorem ru (a : G) : reg a ∈ unitary (Ops G) :=
  ⟨by rw [rs,← rm,inv_mul_cancel,r1], by rw [rs,← rm,mul_inv_cancel,r1]⟩

def delta (g : G) (i : ℕ) : L2 G := lp.single 2 (g,i) 1

theorem rd (g : G) (i : ℕ) : reg g (delta 1 i) = delta g i := by
  ext p
  simp [ra,delta,Pi.single_apply,Prod.ext_iff,inv_mul_eq_one,eq_comm]

def coeff (i j : ℕ) (x : Ops G) := inner ℂ (delta 1 i) (x (delta 1 j))

theorem rc (g : G) (i j : ℕ) : coeff i j (reg g) = if (1,i) = (g,j) then 1 else 0 := by
  rw [coeff,rd]
  simp [delta,lp.inner_single_left,Pi.single_apply]

def alg (f : G →* H) : StarSubalgebra ℂ (Ops H) :=
  (StarAlgebra.adjoin ℂ (Set.range (fun a => reg (f a)))).topologicalClosure

theorem in_alg (f : G →* H) (g : G) : reg (f g) ∈ alg f :=
  StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ ⟨g,rfl⟩)

theorem alg_ind (f : G →* H) {p : Ops H → Prop}
    (hc : IsClosed {x | p x}) (hm : ∀ g, p (reg (f g)))
    (hz : p 0) (ha : ∀ x y, p x → p y → p (x+y)) (hs : ∀ c : ℂ, ∀ x, p x → p (c • x))
    {x} (hx : x ∈ alg f) : p x := by
  let S := Set.range (fun a => reg (f a))
  let L := Submodule.span ℂ S
  have gen (g : G) : reg (f g) ∈ L := Submodule.subset_span ⟨g,rfl⟩
  have hh : ∀ x ∈ StarAlgebra.adjoin ℂ S, x ∈ L := by
    intro z h
    induction h using StarAlgebra.adjoin_induction with
    | mem z hz' => exact Submodule.subset_span hz'
    | algebraMap c =>
      rw [Algebra.algebraMap_eq_smul_one]
      exact L.smul_mem c (by simpa using gen 1)
    | add _ _ _ _ h k => exact L.add_mem h k
    | star z hz0 h =>
      clear hz0
      induction h using Submodule.span_induction with
      | mem z hz' =>
        obtain ⟨b,rfl⟩ := hz'
        rw [rs,← map_inv]; exact gen _
      | zero => rw [star_zero]; exact L.zero_mem
      | add _ _ _ _ h k => rw [star_add]; exact L.add_mem h k
      | smul _ _ _ h => rw [star_smul]; exact L.smul_mem _ h
    | mul z w hz0 hw0 h k =>
      clear hz0 hw0
      induction k using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨b,rfl⟩ := hw
        induction h using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨a,rfl⟩ := hz
          rw [← rm,← map_mul]; exact gen _
        | zero => rw [zero_mul]; exact L.zero_mem
        | add _ _ _ _ h k => rw [add_mul]; exact L.add_mem h k
        | smul _ _ _ h => rw [smul_mul_assoc]; exact L.smul_mem _ h
      | zero => rw [mul_zero]; exact L.zero_mem
      | add _ _ _ _ h k => rw [mul_add]; exact L.add_mem h k
      | smul _ _ _ h => rw [mul_smul_comm]; exact L.smul_mem _ h
  apply closure_minimal (s := (StarAlgebra.adjoin ℂ S : Set (Ops H))) _ hc hx
  intro z h
  change p z
  have h' := hh z h
  clear h
  induction h' using Submodule.span_induction with
  | mem z h => obtain ⟨g,rfl⟩ := h; exact hm g
  | zero => exact hz
  | add _ _ _ _ u v => exact ha _ _ u v
  | smul _ _ _ u => exact hs _ _ u

theorem tr_reg (a : G) {x : Ops G} (hx : x ∈ alg (MonoidHom.id G)) (i j : ℕ) :
    coeff i j (reg a * x) = coeff i j (x * reg a) := by
  refine alg_ind _ (p := fun z => coeff i j (reg a * z) = coeff i j (z * reg a))
    (isClosed_eq (by unfold coeff; fun_prop) (by unfold coeff; fun_prop)) ?_ ?_ ?_ ?_ hx
  · intro b
    rw [← rm,← rm,rc,rc]
    simp only [Prod.mk.injEq,eq_comm (a := (1 : G))]
    rw [mul_eq_one_comm]
  · rw [mul_zero,zero_mul]
  · intro x y h k
    simp only [mul_add,add_mul,coeff,add_apply,inner_add_right] at *
    rw [h,k]
  · intro c x h
    simp only [mul_smul_comm,smul_mul_assoc,coeff,smul_apply,inner_smul_right] at *
    rw [h]

theorem tr_mul {x y : Ops G} (hx : x ∈ alg (MonoidHom.id G))
    (hy : y ∈ alg (MonoidHom.id G)) (i j : ℕ) :
    coeff i j (x*y) = coeff i j (y*x) := by
  refine alg_ind (MonoidHom.id G) (p := fun z => coeff i j (z*y) = coeff i j (y*z))
    (isClosed_eq (by unfold coeff; fun_prop) (by unfold coeff; fun_prop))
    (fun g => tr_reg g hy i j) (by rw [mul_zero,zero_mul]) ?_ ?_ hx
  · intro x y h k
    simp only [mul_add,add_mul,coeff,add_apply,inner_add_right] at *
    rw [h,k]
  · intro c x h
    simp only [mul_smul_comm,smul_mul_assoc,coeff,smul_apply,inner_smul_right] at *
    rw [h]

theorem alg_closed (f : G →* H) : IsClosed (alg f : Set (Ops H)) :=
  StarSubalgebra.isClosed_topologicalClosure _

theorem alg_le (f : G →* H) : alg f ≤ alg (MonoidHom.id H) := by
  intro x hx
  exact alg_ind f (p := fun z => z ∈ alg (MonoidHom.id H)) (alg_closed _)
    (fun g => in_alg (MonoidHom.id H) (f g)) (zero_mem _) (fun _ _ => add_mem)
    (fun c _ => fun h => SMulMemClass.smul_mem c h) hx

theorem stable (x : Ops H) (hx : x ∈ alg (MonoidHom.id H)) (i j : ℕ) :
    x * elemOp (1 : H) i j ∈ stabilizedReducedGroupCStar H := by
  refine alg_ind (MonoidHom.id H)
    (p := fun z => z * elemOp (1 : H) i j ∈ stabilizedReducedGroupCStar H)
    ((NonUnitalStarSubalgebra.isClosed_topologicalClosure _).preimage
      (continuous_id.mul continuous_const)) ?_ ?_ ?_ ?_ hx
  · intro h
    have eq : reg h * elemOp (1 : H) i j = elemOp h i j := by
      ext f p
      change reg h (elemOp 1 i j f) p = _
      simp [ra,elemOp_apply]
    exact eq.symm ▸ elemOp_mem_cstar h i j
  · rw [zero_mul]; exact zero_mem _
  · intro a b u v; rw [add_mul]; exact add_mem u v
  · intro c a u; rw [smul_mul_assoc]; exact SMulMemClass.smul_mem c u

def Full (ρ : G → Ops H) : Prop :=
  ∀ S : Submodule ℂ (Ops H), IsClosed (S : Set (Ops H)) → (∀ g, ρ g ∈ S) → ∀ h : H, reg h ∈ S

theorem total {ρ : G → Ops H} (hf : Full ρ) :
    ⊤ ≤ (Submodule.span ℂ (Set.range (fun p : G × ℕ => ρ p.1 (delta 1 p.2)))).topologicalClosure := by
  let L := (Submodule.span ℂ (Set.range (fun p : G × ℕ => ρ p.1 (delta 1 p.2)))).topologicalClosure
  have hL : IsClosed (L : Set (L2 H)) := Submodule.isClosed_topologicalClosure _
  have hd (h : H) (i : ℕ) : delta h i ∈ L := by
    let f : Ops H →L[ℂ] L2 H := ContinuousLinearMap.apply ℂ _ (delta 1 i)
    rw [← rd]
    exact hf (L.comap f.toLinearMap) (hL.preimage f.continuous)
      (fun g => Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(g,i),rfl⟩)) h
  change ⊤ ≤ L
  rw [← hL.submodule_topologicalClosure_eq,top_le_iff,Submodule.topologicalClosure_eq_top_iff]
  apply eq_bot_iff.mpr
  intro x hx
  change x = 0
  ext p
  have he := hx (delta p.1 p.2) (hd _ _)
  simpa [delta,lp.inner_single_left] using he

theorem onb {ρ : G → Ops H} (hm : ∀ a b, ρ (a*b) = ρ a * ρ b)
    (hs : ∀ g, star (ρ g) = ρ g⁻¹)
    (ht : ∀ g i j, coeff i j (ρ g) = coeff i j (reg g)) :
    Orthonormal ℂ (fun p : G × ℕ => ρ p.1 (delta 1 p.2)) := by
  rw [orthonormal_iff_ite]
  rintro ⟨a,i⟩ ⟨b,j⟩
  have he := ht (a⁻¹*b) i j
  rw [rc,hm,← hs] at he
  rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint]
  simpa only [coeff,mul_apply_eq_comp,Prod.mk.injEq,show (1 = a⁻¹*b) ↔ a = b by rw [eq_comm, inv_mul_eq_one]] using he

theorem delta_dense : Dense (Submodule.span ℂ (Set.range
    (fun p : G × ℕ => delta p.1 p.2)) : Set (L2 G)) := by
  have h := total (ρ := fun g : G => reg g) (fun _ _ h => h)
  simp only [rd] at h
  exact fun x => h (show x ∈ (⊤ : Submodule ℂ (L2 G)) from trivial)

theorem eaction (ρ : G → Ops H) (hm : ∀ a b, ρ (a*b) = ρ a * ρ b)
    (hs : ∀ g, star (ρ g) = ρ g⁻¹)
    (ht : ∀ g i j, coeff i j (ρ g) = coeff i j (reg g))
    (hf : Full ρ) :
    ∃ e : L2 G ≃ₗᵢ[ℂ] L2 H, ∀ g i, e (delta g i) = ρ g (delta 1 i) := by
  let B := HilbertBasis.mk (onb hm hs ht) (total hf)
  refine ⟨B.repr.symm,fun g i => ?_⟩
  rw [delta,B.repr_symm_single]
  exact congrFun (HilbertBasis.coe_mk (onb hm hs ht) (total hf)) (g,i)

theorem elem_delta (g h : G) (i j k : ℕ) :
    elemOp g i j (delta h k) = if j = k then delta (g*h) i else 0 := by
  ext p
  by_cases e : j = k
  · simp [elemOp_apply,delta,e,Pi.single_apply,Prod.ext_iff,inv_mul_eq_iff_eq_mul,ite_and]
    split_ifs <;> rfl
  · simp [elemOp_apply,delta,e,Pi.single_apply,Prod.ext_iff]

theorem re_comm (x : Ops H) (hx : x ∈ alg (MonoidHom.id H)) (i j : ℕ) :
    Commute (elemOp (1 : H) i j) x := by
  let q := elemOp (1 : H) i j
  refine alg_ind (MonoidHom.id H) (p := fun z => q*z = z*q)
    (isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const))
    ?_ (by rw [mul_zero,zero_mul]) ?_ ?_ hx
  · intro g
    ext f p
    change elemOp (1 : H) i j (reg g f) p = reg g (elemOp 1 i j f) p
    simp [ra,elemOp_apply]
  · intro a b ha hb; rw [mul_add,add_mul,ha,hb]
  · intro c a ha; rw [mul_smul_comm,smul_mul_assoc,ha]

set_option maxHeartbeats 800000 in
theorem by_rep (ρ : G → Ops H) (hm : ∀ a b, ρ (a*b) = ρ a * ρ b)
    (hs : ∀ g, star (ρ g) = ρ g⁻¹)
    (ht : ∀ g i j, coeff i j (ρ g) = coeff i j (reg g))
    (hf : Full ρ) (hr : ∀ g, ρ g ∈ alg (MonoidHom.id H)) :
    ∃ e : L2 G ≃ₗᵢ[ℂ] L2 H,
      (∀ g i j, LinearIsometryEquiv.conjStarAlgEquiv e (elemOp g i j) ∈
        stabilizedReducedGroupCStar H) ∧
      (∀ h i j, (LinearIsometryEquiv.conjStarAlgEquiv e).symm (elemOp h i j) ∈
        stabilizedReducedGroupCStar G) := by
  obtain ⟨e,he⟩ := eaction ρ hm hs ht hf
  let Φ := LinearIsometryEquiv.conjStarAlgEquiv e
  have eq (g : G) (i j : ℕ) : Φ (elemOp g i j) = ρ g * elemOp (1 : H) i j := by
    suffices h : (e : L2 G →L[ℂ] L2 H).comp (elemOp g i j) =
        (ρ g * elemOp (1 : H) i j).comp (e : L2 G →L[ℂ] L2 H) by
      ext f : 1
      simpa [Φ] using DFunLike.congr_fun h (e.symm f)
    apply ContinuousLinearMap.ext_on delta_dense
    rintro _ ⟨⟨h,k⟩,rfl⟩
    change e (elemOp g i j (delta h k)) = ρ g (elemOp (1 : H) i j (e (delta h k)))
    rw [he,← mul_apply_eq_comp (elemOp (1 : H) i j) (ρ h),(re_comm _ (hr h) _ _).eq,
      mul_apply_eq_comp,elem_delta,elem_delta]
    split <;> simp [he,hm]
  refine ⟨e,fun g i j => (eq g i j).symm ▸ stable (ρ g) (hr g) i j,?_⟩
  intro h i j
  let F : Ops H →ₗ[ℂ] Ops G := {
    toFun := fun z => Φ.symm (z * elemOp (1 : H) i j)
    map_add' := by intros; simp [add_mul]
    map_smul' := by intro c z; rw [smul_mul_assoc]; exact Φ.symm.map_smul' c _ }
  have cF : Continuous F := (conj_symm_continuous e).comp (continuous_id.mul continuous_const)
  have cl : IsClosed (stabilizedReducedGroupCStar G : Set (Ops G)) :=
    NonUnitalStarSubalgebra.isClosed_topologicalClosure _
  have z := hf ((stabilizedReducedGroupCStar G).toSubmodule.comap F) (cl.preimage cF)
    (fun g => by
      change Φ.symm (ρ g * elemOp (1 : H) i j) ∈ stabilizedReducedGroupCStar G
      rw [← eq,Φ.symm_apply_apply]
      exact elemOp_mem_cstar _ _ _) h
  have hz : reg h * elemOp (1 : H) i j = elemOp h i j := by
    ext f p
    change reg h (elemOp 1 i j f) p = _
    simp [ra,elemOp_apply]
  rw [← hz]
  exact z
end Regular



section Transfer
open Filter Topology
variable {A : Type} [Group A] {a b : A}

instance opsNt (G : Type) [Group G] : Nontrivial (Ops G) := by
  classical
  refine ⟨1,0,fun h => ?_⟩
  have e := congrArg (fun z : Ops G => z (delta 1 0) (1,0)) h
  simpa [delta] using e

def height (g : tails a) : ℤ := g.property.choose
theorem height_spec (g : tails a) : ∀ᶠ n in atTop, g.val n = a ^ height g :=
  eventually_atTop.2 g.property.choose_spec

def cut (b : A) (n : ℕ) (g : tails a) : tails b :=
  ⟨fun k => if k < n then g.val k else b ^ height g,
   height g,n,fun k hk => by simp [not_lt.mpr hk]⟩

theorem uniq (hi : Function.Injective (fun r : ℤ => a ^ r)) (g : tails a)
    {r : ℤ} (h : ∀ᶠ n in atTop, g.val n = a^r) : height g = r := by
  obtain ⟨n,e,f⟩ := ((height_spec g).and h).exists
  exact hi (e.symm.trans f)

theorem gen_tail (s : A) (S : Subgroup (tails s)) (hc : ∀ k x, coord s k x ∈ S)
    (hd : diag s ∈ S) (g : tails s) : g ∈ S := by
  have fin (n : ℕ) (f : tails s) (h : ∀ k ≥ n, f.val k = 1) : f ∈ S := by
    induction n generalizing f with
    | zero =>
      have : f = 1 := Subtype.ext (funext fun k => h k (Nat.zero_le _))
      rw [this]; exact S.one_mem
    | succ n ih =>
      let z := coord s n (f.val n)
      have m : z⁻¹ * f ∈ S := by
        apply ih
        intro k hk
        by_cases hkn : k = n
        · subst k; simp [z,coord]
        · simp [z,coord,hkn,h k (by omega)]
      simpa [z] using S.mul_mem (hc n (f.val n)) m
  obtain ⟨r,n,h⟩ := g.property
  have m : (diag s ^ r)⁻¹ * g ∈ S := by
    apply fin n
    intro k hk
    simp [diag,h k hk]
  simpa using S.mul_mem (S.zpow_mem hd r) m

def changeAt (b : A) (n : ℕ) : A → Ops (tails b) := fun z => reg (coord b n z)

theorem comm_at {x : Ops (tails b)} {n : ℕ} (hx : x ∈ alg (coord b n))
    {g : tails b} (hg : g.val n = 1) : Commute x (reg g) := by
  refine alg_ind (coord b n) (p := fun z => z*reg g = reg g*z)
    (isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id))
    ?_ (by rw [mul_zero,zero_mul]) ?_ ?_ hx
  · intro z
    rw [← rm,← rm]
    congr 1
    apply Subtype.ext
    funext m
    by_cases h : m = n
    · subst m; simp [hg]
    · simp [coord,h]
  · intro a b ha hb; rw [mul_add,add_mul,ha,hb]
  · intro c a ha; rw [mul_smul_comm,smul_mul_assoc,ha]

def accum (u : ℕ → Ops (tails b)) : ℕ → Ops (tails b)
  | 0 => 1
  | n+1 => accum u n * u n

variable (u : ℕ → Ops (tails b)) (hu : ∀ n, u n ∈ alg (coord b n))
  (uu : ∀ n, u n ∈ unitary (Ops (tails b)))

include hu in
theorem accum_mem (n : ℕ) : accum u n ∈ alg (MonoidHom.id (tails b)) := by
  induction n with
  | zero => exact one_mem _
  | succ n ih => exact mul_mem ih (alg_le _ (hu n))

include uu in
theorem accum_un (n : ℕ) : accum u n ∈ unitary (Ops (tails b)) := by
  induction n with
  | zero => exact one_mem _
  | succ n ih => exact mul_mem ih (uu n)

include hu in
theorem accum_comm (n : ℕ) {x : Ops (tails b)} (hx : x ∈ alg (coord b n)) :
    Commute (accum u n) x := by
  suffices h : ∀ k ≤ n, Commute (accum u k) x from h n le_rfl
  intro k
  induction k with
  | zero => intro _; exact Commute.one_left _
  | succ k ih =>
    intro hk
    apply (ih (by omega)).mul_left
    refine alg_ind (coord b k) (p := fun z => z*x = x*z)
      (isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id))
      (fun z => (comm_at hx (g := coord b k z) (by simp [coord,show n ≠ k by omega])).symm)
      (by rw [mul_zero,zero_mul]) ?_ ?_ (hu k)
    · intro a b ha hb; rw [mul_add,add_mul,ha,hb]
    · intro c a ha; rw [mul_smul_comm,smul_mul_assoc,ha]

def approxR (n : ℕ) (g : tails a) := accum u n * reg (cut b n g) * star (accum u n)

variable (hi : Function.Injective (fun r : ℤ => a ^ r))

include hi uu in
theorem ap_mul (n : ℕ) (g h : tails a) :
    approxR u n (g*h) = approxR u n g * approxR u n h := by
  have he : height (g*h) = height g + height h := by
    apply uniq hi
    filter_upwards [height_spec g,height_spec h] with k h1 h2
    simp [h1,h2,zpow_add]
  have e : cut b n (g*h) = cut b n g * cut b n h := by
    apply Subtype.ext
    funext k
    simp [cut,he,zpow_add]; split <;> rfl
  unfold approxR
  rw [e,rm]
  simp only [mul_assoc]
  rw [← mul_assoc (star (accum u n)) (accum u n), (accum_un u uu n).1,one_mul]

include hi in
theorem ap_inv (n : ℕ) (g : tails a) :
    approxR u n g⁻¹ = star (approxR u n g) := by
  have he : height g⁻¹ = -height g := by
    apply uniq hi
    filter_upwards [height_spec g] with k h
    simp [h]
  have e : cut b n g⁻¹ = (cut b n g)⁻¹ := by
    apply Subtype.ext
    funext k
    simp [cut,he]; split <;> rfl
  simp [approxR,e,mul_assoc]

include hu uu hi in
theorem ap_coord (k : ℕ) (z : A) :
    (fun n => approxR u n (coord a k z)) =ᶠ[atTop] fun _ =>
      u k * reg (coord b k z) * star (u k) := by
  have he : height (coord a k z) = 0 := by
    apply uniq hi
    filter_upwards [eventually_gt_atTop k] with n hn
    simp [coord,hn.ne']
  filter_upwards [eventually_gt_atTop k] with n hn
  have e : cut b n (coord a k z) = coord b k z := by
    apply Subtype.ext
    funext l
    simp only [cut,he,zpow_zero]
    by_cases hl : l = k
    · subst l; simp [hn,coord]
    · simp [hl,coord]
  rw [approxR,e]
  clear e
  induction n, hn using Nat.le_induction with
  | base =>
    let q := u k * reg (coord b k z) * star (u k)
    have hq : q ∈ alg (coord b k) := mul_mem (mul_mem (hu _) (in_alg _ _)) (star_mem (hu _))
    calc
      _ = accum u k * q * star (accum u k) := by simp only [accum,q,star_mul,mul_assoc]
      _ = q := by rw [(accum_comm u hu k hq).eq,mul_assoc,(accum_un u uu k).2,mul_one]
  | succ n hn ih =>
    have hc := comm_at (hu n) (g := coord b k z) (by simp [coord,show n ≠ k by omega])
    rw [accum,star_mul,mul_assoc (accum u n),hc.eq]
    simp only [mul_assoc] at *
    rw [← mul_assoc (u n) (star (u n)),(uu n).2,one_mul]
    exact ih

variable (hd : ∀ n, ‖u n * reg (coord b n a) * star (u n) - reg (coord b n b)‖ ≤
  ((1:ℝ)/2)^n)

include hu uu hi hd in
theorem ap_diag : CauchySeq (fun n => approxR u n (diag a)) := by
  apply cauchySeq_of_le_geometric (1/2) 1 (by norm_num)
  intro n
  have hh : height (diag a) = 1 := uniq hi _ (Eventually.of_forall fun _ => (zpow_one _).symm)
  let f := (coord b n b)⁻¹ * cut b n (diag a)
  have he : f.val n = 1 := by simp [f,coord,cut,hh]
  have e : cut b (n+1) (diag a) = coord b n a * f := by
    apply Subtype.ext
    funext k
    by_cases hk : k = n
    · subst k
      change (if n < n+1 then a else b ^ height (diag a)) = (coord b n a).val n * f.val n
      rw [he,mul_one,if_pos (by omega)]; simp [coord]
    · have : k < n + 1 ↔ k < n := by omega
      simp only [f,cut,coord,Subgroup.coe_mul,Subgroup.coe_inv,Pi.mul_apply,Pi.inv_apply, MonoidHom.coe_mk,OneHom.coe_mk]; simp [hk,this]
  have e' : cut b n (diag a) = coord b n b * f := (mul_inv_cancel_left _ _).symm
  rw [one_mul,dist_comm,dist_eq_norm,approxR,approxR,e,e',rm (coord b n a) f,rm (coord b n b) f,accum,star_mul]
  let q := u n * reg (coord b n a) * star (u n) - reg (coord b n b)
  have c := comm_at (star_mem (hu n)) he
  have hq : ‖q*reg f‖ ≤ ((1:ℝ)/2)^n := by
    apply (norm_mul_le _ _).trans
    rw [CStarRing.norm_of_mem_unitary (ru f),mul_one]
    exact hd n
  refine le_trans ?_ ((wrap_le (accum_un u uu n) (accum_un u uu n) _).trans hq)
  apply le_of_eq
  congr 1
  unfold q
  rw [sub_mul,mul_sub,sub_mul]
  simp only [mul_assoc]
  rw [← mul_assoc (reg f) (star (u n)),← c.eq,mul_assoc (star (u n))]

include hu uu hi hd in
theorem ap_lim (g : tails a) : ∃ z, Tendsto (fun n => approxR u n g) atTop (𝓝 z) := by
  let S : Subgroup (tails a) := {
    carrier := {g | ∃ z, Tendsto (fun n => approxR u n g) atTop (𝓝 z)}
    one_mem' := by
      have h := ap_coord u hu uu hi 0 1
      rw [map_one] at h
      exact ⟨_,tendsto_const_nhds.congr' h.symm⟩
    mul_mem' := by
      rintro x y ⟨z,hz⟩ ⟨w,hw⟩
      exact ⟨_,(hz.mul hw).congr' (Eventually.of_forall fun n => (ap_mul u uu hi n x y).symm)⟩
    inv_mem' := by
      rintro x ⟨z,hz⟩
      exact ⟨_,hz.star.congr' (Eventually.of_forall fun n => (ap_inv u hi n x).symm)⟩ }
  exact gen_tail a S (fun k z => ⟨_,tendsto_const_nhds.congr' (ap_coord u hu uu hi k z).symm⟩)
    (cauchySeq_tendsto_of_complete (ap_diag u hu uu hi hd)) g

variable {ρ : tails a → Ops (tails b)}
   (ht : ∀ g, Tendsto (fun n => approxR u n g) atTop (𝓝 (ρ g)))

include uu hu ht hi in
theorem ap_trace (g : tails a) (i j : ℕ) : coeff i j (ρ g) = coeff i j (reg g) := by
  have h : Continuous (coeff (G := tails b) i j) := by unfold coeff; fun_prop
  apply tendsto_nhds_unique ((h.tendsto _).comp (ht g))
  have he : ∀ᶠ n in atTop, (1 = cut b n g) ↔ 1 = g := by
    by_cases e : 1 = g
    · subst g
      have hh : height (1 : tails a) = 0 := uniq hi _ (Eventually.of_forall fun _ => (zpow_zero _).symm)
      exact Eventually.of_forall (fun n => by simp [cut,hh]; rfl)
    obtain ⟨k,hk⟩ : ∃ k, (1:A) ≠ g.val k := by
      by_contra! he
      exact e (Subtype.ext (funext he))
    filter_upwards [eventually_gt_atTop k] with n hn
    refine iff_of_false (fun h1 => hk ?_) e
    simpa [cut,hn] using congrArg (fun z : tails b => z.val k) h1
  apply tendsto_const_nhds.congr'
  filter_upwards [he] with n hn
  change coeff i j (reg g) = coeff i j (accum u n * reg (cut b n g) * star (accum u n))
  have hz : reg (cut b n g) ∈ alg (MonoidHom.id (tails b)) := in_alg (MonoidHom.id _) _
  rw [tr_mul (mul_mem (accum_mem u hu n) hz) (star_mem (accum_mem u hu n)),
    ← mul_assoc,(accum_un u uu n).1,one_mul,rc,rc]
  have e : ((1 : tails b),i) = (cut b n g,j) ↔ ((1 : tails a),i) = (g,j) := by
    rw [Prod.mk.injEq,Prod.mk.injEq,hn]
  split_ifs <;> tauto

include hu ht in
theorem ap_reg (g : tails a) : ρ g ∈ alg (MonoidHom.id (tails b)) :=
  (alg_closed _).mem_of_tendsto (ht g) (Eventually.of_forall fun n =>
    mul_mem (mul_mem (accum_mem u hu n) (in_alg (MonoidHom.id _) (cut b n g)))
      (star_mem (accum_mem u hu n)))

include hu ht uu hi in
theorem coord_dense (S : StarSubalgebra ℂ (Ops (tails b))) (hc : IsClosed (S : Set (Ops (tails b))))
    (hr : ∀ g, ρ g ∈ S) (n : ℕ) : alg (coord b n) ≤ S := by
  have he (z : A) : u n * reg (coord b n z) * star (u n) ∈ S := by
    rw [← tendsto_nhds_unique (ht (coord a n z)) (tendsto_const_nhds.congr' (ap_coord u hu uu hi n z).symm)]
    exact hr _
  have hh (x : Ops (tails b)) (hx : x ∈ alg (coord b n)) : u n * x * star (u n) ∈ S := by
    refine alg_ind (coord b n) (p := fun z => u n * z * star (u n) ∈ S)
      (hc.preimage ((continuous_const.mul continuous_id).mul continuous_const)) he ?_ ?_ ?_ hx
    · rw [mul_zero,zero_mul]; exact zero_mem _
    · intro a b f g; rw [mul_add,add_mul]; exact add_mem f g
    · intro c a f; rw [mul_smul_comm,smul_mul_assoc]; exact SMulMemClass.smul_mem c f
  intro x hx
  have hf := hh _ (mul_mem (mul_mem (star_mem (hu n)) hx) (hu n))
  rw [← mul_assoc,← mul_assoc,(uu n).2,one_mul,mul_assoc,(uu n).2,mul_one] at hf
  exact hf

include hu in
theorem finite_conj (S : StarSubalgebra ℂ (Ops (tails b)))
    (hc : ∀ n, alg (coord b n) ≤ S) (z : tails b) (n : ℕ) :
    accum u n ∈ S ∧ reg z * star (accum u n) * star (reg z) ∈ S := by
  induction n with
  | zero => rw [accum,star_one,mul_one,(ru z).2]; exact ⟨one_mem _,one_mem _⟩
  | succ n ih =>
    refine ⟨mul_mem ih.1 (hc n (hu n)),?_⟩
    have aux : reg z * star (u n) * star (reg z) ∈ S := by
      let f := coord b n (z.val n)
      have he : (f⁻¹ * z).val n = 1 := by simp [f,coord]
      have h := comm_at (star_mem (hu n)) he
      have e : reg z * star (u n) * star (reg z) =
          reg f * star (u n) * star (reg f) := by
        have e' := h.eq
        rw [rm,← rs] at e'
        calc
          _ = reg f * (star (reg f) * reg z * star (u n)) * star (reg z) := by
            rw [← mul_assoc,← mul_assoc,(ru f).2,one_mul]
          _ = _ := by
            rw [← e',mul_assoc (reg f) _ (star (reg z))]
            simp only [mul_assoc,(ru z).2,mul_one]
      rw [e]
      exact hc n (mul_mem (mul_mem (in_alg _ _) (star_mem (hu n))) (star_mem (in_alg _ _)))
    have hh := mul_mem aux ih.2
    simp only [mul_assoc] at hh
    rw [← mul_assoc (star (reg z)) (reg z),(ru z).1,one_mul] at hh
    simpa only [accum,star_mul,mul_assoc] using hh

include hu ht uu hi in
theorem all_dense (S : StarSubalgebra ℂ (Ops (tails b))) (hc : IsClosed (S : Set (Ops (tails b))))
    (hr : ∀ g, ρ g ∈ S) (g : tails b) : reg g ∈ S := by
  have cd := coord_dense u hu uu hi ht S hc hr
  have hh : height (diag a) = 1 := uniq hi _ (Eventually.of_forall fun _ => (zpow_one _).symm)
  have fd (n : ℕ) : reg (cut b n (diag a) * (diag b)⁻¹) ∈ S := by
    induction n with
    | zero =>
      have he : cut b 0 (diag a) = diag b := by
        apply Subtype.ext; funext k; simp [cut,hh]; rfl
      rw [he,mul_inv_cancel,r1]; exact one_mem _
    | succ n ih =>
      have he : cut b (n+1) (diag a) = coord b n (a*b⁻¹) * cut b n (diag a) := by
        apply Subtype.ext; funext k
        by_cases hk : k = n
        · subst k; simp [cut,hh,coord]; rfl
        · have hn : k < n+1 ↔ k < n := by omega
          simp [cut,coord,hk,show k ≤ n ↔ k < n by omega]
      rw [he,mul_assoc,rm]
      exact mul_mem (cd n (in_alg _ _)) ih
  have ht' := (ht (diag a)).mul (tendsto_const_nhds (x := star (reg (diag b))))
  have hm : ρ (diag a) * star (reg (diag b)) ∈ S := by
    apply hc.mem_of_tendsto ht'
    apply Eventually.of_forall
    intro n
    let z := cut b n (diag a)
    have v := finite_conj u hu S cd z n
    have h := mul_mem (mul_mem v.1 v.2) (fd n)
    rw [rm,← rs] at h
    change accum u n * _ * (reg z * _) ∈ S at h
    simp only [mul_assoc] at h
    rw [← mul_assoc (star (reg z)) (reg z),(ru z).1,one_mul] at h
    change approxR u n (diag a) * star (reg (diag b)) ∈ S
    simpa only [approxR,z,mul_assoc] using h
  have un : ρ (diag a) ∈ unitary (Ops (tails b)) := by
    apply isClosed_unitary.mem_of_tendsto (ht _)
    exact Eventually.of_forall fun n =>
      mul_mem (mul_mem (accum_un u uu n) (ru _)) (show star (accum u n) ∈ unitary _ from ⟨by rw [star_star,(accum_un u uu n).2],by rw [star_star,(accum_un u uu n).1]⟩)
  have hd' := mul_mem (star_mem hm) (hr (diag a))
  rw [star_mul,star_star,mul_assoc,un.1,mul_one] at hd'
  let T : Subgroup (tails b) := {
    carrier := {g | reg g ∈ S}
    one_mem' := by change reg 1 ∈ S; rw [r1]; exact one_mem _
    mul_mem' := by intro x y hx hy; change reg (x*y) ∈ S; rw [rm]; exact mul_mem hx hy
    inv_mem' := by intro x hx; change reg x⁻¹ ∈ S; rw [← rs]; exact star_mem hx }
  exact gen_tail b T (fun n z => cd n (in_alg _ z)) hd' g

theorem full_span {G H : Type} [Group G] [Group H] (f : G → Ops H)
    (hm : ∀ a b, f (a*b) = f a * f b) (hs : ∀ a, star (f a) = f a⁻¹) (ho : f 1 = 1)
    (hd : ∀ S : StarSubalgebra ℂ (Ops H), IsClosed (S : Set (Ops H)) →
      (∀ g, f g ∈ S) → ∀ h, reg h ∈ S) : Full f := by
  intro M cl hM h
  let S := Set.range f
  let L := Submodule.span ℂ S
  have gen (g : G) : f g ∈ L := Submodule.subset_span ⟨g,rfl⟩
  have hh : ∀ x ∈ StarAlgebra.adjoin ℂ S, x ∈ L := by
    intro z h
    induction h using StarAlgebra.adjoin_induction with
    | mem z hz' => exact Submodule.subset_span hz'
    | algebraMap c =>
      rw [Algebra.algebraMap_eq_smul_one]
      exact L.smul_mem c (by simpa [ho] using gen 1)
    | add _ _ _ _ h k => exact L.add_mem h k
    | star z hz0 h =>
      clear hz0
      induction h using Submodule.span_induction with
      | mem z hz' =>
        obtain ⟨b,rfl⟩ := hz'
        rw [hs]; exact gen _
      | zero => rw [star_zero]; exact L.zero_mem
      | add _ _ _ _ h k => rw [star_add]; exact L.add_mem h k
      | smul _ _ _ h => rw [star_smul]; exact L.smul_mem _ h
    | mul z w hz0 hw0 h k =>
      clear hz0 hw0
      induction k using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨b,rfl⟩ := hw
        induction h using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨a,rfl⟩ := hz
          rw [← hm]; exact gen _
        | zero => rw [zero_mul]; exact L.zero_mem
        | add _ _ _ _ h k => rw [add_mul]; exact L.add_mem h k
        | smul _ _ _ h => rw [smul_mul_assoc]; exact L.smul_mem _ h
      | zero => rw [mul_zero]; exact L.zero_mem
      | add _ _ _ _ h k => rw [mul_add]; exact L.add_mem h k
      | smul _ _ _ h => rw [mul_smul_comm]; exact L.smul_mem _ h

  have he := hd (StarAlgebra.adjoin ℂ S).topologicalClosure
    (StarSubalgebra.isClosed_topologicalClosure _) (fun g =>
      StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ ⟨g,rfl⟩)) h
  have hl : L ≤ M := Submodule.span_le.mpr (by rintro _ ⟨g,rfl⟩; exact hM g)
  exact closure_minimal (s := (StarAlgebra.adjoin ℂ S : Set (Ops H)))
    (fun x hx => hl (hh x hx)) cl he

include hu ht uu hi in
theorem complete_rep :
    (∀ g h, ρ (g*h) = ρ g * ρ h) ∧
    (∀ g, star (ρ g) = ρ g⁻¹) ∧
    (∀ g i j, coeff i j (ρ g) = coeff i j (reg g)) ∧
    Full ρ ∧ (∀ g, ρ g ∈ alg (MonoidHom.id (tails b))) := by
  have hm (g h : tails a) : ρ (g*h) = ρ g * ρ h :=
    tendsto_nhds_unique (ht _) (((ht g).mul (ht h)).congr'
      (Eventually.of_forall fun n => (ap_mul u uu hi n g h).symm))
  have hs (g : tails a) : star (ρ g) = ρ g⁻¹ :=
    tendsto_nhds_unique ((ht g).star.congr' (Eventually.of_forall fun n => (ap_inv u hi n g).symm)) (ht _)
  have ho : ρ 1 = 1 := by
    have h := ap_coord u hu uu hi 0 1
    rw [map_one,map_one,r1,mul_one,(uu 0).2] at h
    exact tendsto_nhds_unique (ht _) (tendsto_const_nhds.congr' h.symm)
  exact ⟨hm,hs,ap_trace u hu uu hi ht,
    full_span ρ hm hs ho (all_dense u hu uu hi ht),ap_reg u hu ht⟩
end Transfer

theorem t_inj : Function.Injective (fun r : ℤ => t ^ r) := by
  have hn : t ≠ 1 := by
    intro h
    apply Klein.c2
    apply Monoid.CoprodI.of_injective (M := fun _ : Bool => Klein) true
    rw [map_one]; exact h
  intro r s he
  change t^r = t^s at he
  have hz : t^(r-s) = 1 := by rw [zpow_sub,he,mul_inv_cancel]
  apply sub_eq_zero.mp
  generalize r-s = z at *
  cases z with
  | ofNat n =>
    change t^(n : ℤ) = 1 at hz
    rw [zpow_natCast] at hz
    by_cases h : n = 0
    · subst n; rfl
    exact (hn (double_tf Klein.tf t n (by omega) hz)).elim
  | negSucc n =>
    rw [zpow_negSucc,inv_eq_one] at hz
    exact (hn (double_tf Klein.tf t _ (by omega) hz)).elim


section Rotation
open scoped CStarAlgebra ComplexOrder
open Complex
variable {R : Type} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
  {a c d w r : R}

theorem flipPos (hc : c ∈ unitary R) (hd : IsSelfAdjoint d) (e : c*d = -d*c) :
    c*d⁺ = d⁻*c := by
  let f := (Unitary.conjStarAlgAut ℂ R ⟨c,hc⟩).toStarAlgHom
  have ef : f d = -d := by
    change c*d*star c = -d
    rw [e,mul_assoc,hc.2,mul_one]
  have eq : f d⁺ = d⁻ := by
    rw [← CFC.posPart_neg d, CFC.posPart_def,CFC.posPart_def,cfcₙ_eq_cfc,cfcₙ_eq_cfc]
    rw [f.map_cfc _ _ (ha := hd) (hφa := by rw [ef]; exact hd.neg),ef]
  change c*d⁺*star c = d⁻ at eq
  rw [← eq,mul_assoc (c*d⁺),hc.1,mul_one]

def turn (d c : R) := d⁺*c + star c*d⁺

theorem turn_prop (hc : c ∈ unitary R) (hd : IsSelfAdjoint d) (e : c*d = -d*c) :
    IsSelfAdjoint (turn d c) ∧ turn d c * turn d c = d*d ∧
      d*turn d c + turn d c*d = 0 := by
  have hp := (IsSelfAdjoint.of_nonneg (CFC.posPart_nonneg d)).star_eq
  have hq := (IsSelfAdjoint.of_nonneg (CFC.negPart_nonneg d)).star_eq
  have h := flipPos hc hd e
  have hc' : star c*d = -d*star c := by
    have he := congrArg star e
    rw [star_mul,star_mul,star_neg,hd.star_eq,mul_neg] at he
    rw [neg_mul,he,neg_neg]
  have h' := flipPos (c := star c) ⟨by rw [star_star,hc.2],by rw [star_star,hc.1]⟩ hd hc'
  have hn : d⁺*c*(d⁺*c) = 0 := by
    rw [mul_assoc,← mul_assoc c,h,← mul_assoc,← mul_assoc d⁺ d⁻,CFC.posPart_mul_negPart,zero_mul,zero_mul]
  have hn' := congrArg star hn
  simp only [star_mul,hp,star_zero] at hn'
  have h1 : d⁺*c*(star c*d⁺) = d⁺*d⁺ := by
    rw [← mul_assoc,mul_assoc d⁺ c,hc.2,mul_one]
  have h2 : star c*d⁺*(d⁺*c) = d⁻*d⁻ := by
    rw [h',mul_assoc,← mul_assoc (star c),h',mul_assoc d⁻ (star c),hc.1,mul_one]
  have h3 : d*d⁺ = d⁺*d := by
    have h0 := CFC.posPart_sub_negPart d hd
    calc
      _ = (d⁺-d⁻)*d⁺ := by rw [h0]
      _ = d⁺*(d⁺-d⁻) := by rw [sub_mul,mul_sub,CFC.posPart_mul_negPart,CFC.negPart_mul_posPart]
      _ = _ := by rw [h0]
  unfold turn
  refine ⟨by simp [IsSelfAdjoint,star_add,star_mul,hp,add_comm],?_,?_⟩
  · rw [add_mul,mul_add,mul_add,hn,hn',h1,h2,zero_add,add_zero]
    conv => rhs; rw [← CFC.posPart_sub_negPart d hd]
    rw [sub_mul,mul_sub,mul_sub,CFC.posPart_mul_negPart,CFC.negPart_mul_posPart]
    abel
  · rw [mul_add,add_mul,← mul_assoc d d⁺,h3,mul_assoc d⁺ d,
      mul_assoc d⁺ c,e,neg_mul,mul_neg,← mul_assoc d (star c),
      mul_assoc (star c),← h3,← mul_assoc (star c),hc',neg_mul,neg_mul]
    abel

def wave (d w : R) (s : ℝ) := Real.cos s • d + Real.sin s • w
def arc (r d w : R) (s : ℝ) := r + I • wave d w s

theorem scircle (hr : IsSelfAdjoint r) (hd : IsSelfAdjoint d) (hm : Commute r d) :
    star (r + I • d) * (r + I • d) = r*r + d*d ∧
    (r + I • d) * star (r + I • d) = r*r + d*d := by
  simp only [star_add,hr.star_eq,star_smul,hd.star_eq,Complex.star_def,conj_I,
    neg_smul,add_mul,mul_add,neg_mul,mul_neg,mul_smul_comm,smul_mul_assoc,smul_add,smul_neg,smul_smul,
    I_mul_I,one_smul,hm.eq]
  constructor <;> abel

theorem wave_props (hd : IsSelfAdjoint d) (hw : IsSelfAdjoint w) (hs : w*w=d*d)
    (he : d*w + w*d = 0) (hm : Commute r d) (hn : Commute r w) (s : ℝ) :
    IsSelfAdjoint (wave d w s) ∧ wave d w s * wave d w s = d*d ∧ Commute r (wave d w s) := by
  unfold wave
  refine ⟨by simp [IsSelfAdjoint,star_add,star_smul,hd.star_eq,hw.star_eq],?_,?_⟩
  · simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_add,smul_smul,hs,
      show w*d = -(d*w) from eq_neg_of_add_eq_zero_left (by rw [add_comm,he]),
      smul_neg,mul_comm (Real.sin s) (Real.cos s)]
    rw [← sq (Real.cos s),← sq (Real.sin s)]
    have eq := congrArg (fun x : ℝ => x • (d*d)) (Real.sin_sq_add_cos_sq s)
    simp only [add_smul, one_smul] at eq
    conv => rhs; rw [← eq]
    abel
  · show r*_ = _*r
    rw [mul_add,add_mul,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,hm.eq,hn.eq]

theorem arc_data (ha : a ∈ unitary R) (hd : IsSelfAdjoint d) (hr : IsSelfAdjoint r)
    (hm : Commute r d) (hs : r + I • d = a)
    (hw : IsSelfAdjoint w) (hw2 : w*w = d*d) (hw3 : d*w+w*d = 0) (hwr : Commute r w) :
    (∀ s, arc r d w s ∈ unitary R) ∧ arc r d w 0 = a ∧ arc r d w Real.pi = star a := by
  have h := (scircle hr hd hm).1
  rw [hs,ha.1] at h
  refine ⟨?_,by simpa [arc,wave] using hs,?_⟩
  · intro s
    obtain ⟨u,v,z⟩ := wave_props hd hw hw2 hw3 hm hwr s
    have e := scircle hr u z
    rw [v,← h] at e
    exact e
  · have he := congrArg star hs
    simpa [arc,wave,star_smul,hr.star_eq,hd.star_eq] using he

theorem arc_bound (r d w : R) (s t : ℝ) :
    ‖arc r d w s - arc r d w t‖ ≤ (‖d‖ + ‖w‖)*|s-t| := by
  rw [arc,arc,add_sub_add_left_eq_sub,← smul_sub,norm_smul,Complex.norm_I,one_mul,
    wave,wave,add_sub_add_comm,← sub_smul,← sub_smul,add_mul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_comm ‖d‖,mul_comm ‖w‖]
  exact add_le_add (mul_le_mul_of_nonneg_right (Real.abs_cos_sub_cos_le _ _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (Real.abs_sin_sub_sin_le _ _) (norm_nonneg _))

def sineOp (a : R) := (-I/2) • (a-star a)
def cosOp (a : R) := (1/2:ℂ) • (a+star a)

theorem pa (a : R) : cosOp a + I • sineOp a = a := by
  rw [sineOp,cosOp,smul_smul,show I * (-I/2) = 1/2 by rw [← mul_div_assoc,mul_neg,I_mul_I,neg_neg],
    ← smul_add,add_add_sub_cancel,← two_smul ℂ,smul_smul]
  norm_num

theorem ps (a : R) : IsSelfAdjoint (sineOp a) ∧ IsSelfAdjoint (cosOp a) := by
  constructor
  · show star _ = _
    rw [sineOp,star_smul,star_sub,star_star,← neg_sub a (star a)]
    simp [neg_div,smul_sub] <;> abel
  · show star _ = _
    simp [cosOp,star_smul,add_comm]

theorem even_arc {Q : R} (hr : IsSelfAdjoint r) (hd : IsSelfAdjoint d)
    (hw : IsSelfAdjoint w) (hd1 : Q*(r*d)*Q = 0) (hd2 : Q*(d*r)*Q = 0)
    (hw1 : Q*(r*w)*Q = 0) (hw2 : Q*(w*r)*Q = 0)
    (hdw : Q*(d*w)*Q = 0) (hwd : Q*(w*d)*Q = 0) (s t : ℝ) :
    Q*(arc r d w s * star (arc r d w t))*Q = Q*(arc r d w t * star (arc r d w s))*Q := by
  simp only [arc,wave,star_add,star_smul,star_trivial,hr.star_eq,hd.star_eq,hw.star_eq,
    add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_add]
  simp only [← mul_assoc Q r,← mul_assoc Q d,← mul_assoc Q w,
    mul_assoc (Q*r),mul_assoc (Q*d),mul_assoc (Q*w)] at *
  simp only [hd1,hd2,hw1,hw2,hdw,hwd,smul_zero,add_zero,zero_add,smul_comm (Real.cos t) I,smul_comm (Real.cos s) I,
    smul_comm (Real.sin t) I,smul_comm (Real.sin s) I,smul_smul,
    mul_comm (Real.cos t) (Real.cos s),mul_comm (Real.sin t) (Real.sin s)]

theorem compress_le {Q u v : R} (hq : ‖Q‖ ≤ 1) (hu : u ∈ unitary R) (hv : v ∈ unitary R)
    (he : Q*(u*star v)*Q = Q*(v*star u)*Q) {δ : ℝ} (hb : ‖u-v‖ ≤ δ) :
    ‖Q*(u*star v-1)*Q‖ ≤ δ^2 := by
  have eq : Q*(u*star v-1)*Q + Q*(u*star v-1)*Q = -(Q*((u-v)*star (u-v))*Q) := by
    rw [star_sub,sub_mul u v,mul_sub u,mul_sub v,hu.2,hv.2]
    simp only [mul_sub,sub_mul,mul_one,he]
    abel
  have h1 : ‖Q*((u-v)*star (u-v))*Q‖ ≤ δ^2 := by
    calc
      _ ≤ ‖Q*((u-v)*star (u-v))‖ := (norm_mul_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) hq)
      _ ≤ ‖(u-v)*star (u-v)‖ := (norm_mul_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) hq)
      _ ≤ _ := (norm_mul_le _ _).trans (by rw [norm_star,sq]; exact mul_self_le_mul_self (norm_nonneg _) hb)
  rw [← two_smul ℝ] at eq
  have h2 := congrArg norm eq
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),norm_neg] at h2
  linarith [sq_nonneg δ]
end Rotation

section Cones
open scoped Classical
open Monoid Monoid.CoprodI
def cone (g : D) := (front g).fstIdx ≠ some true ∨
    ∃ (z : Klein) (h : D), 0 < z.y ∧ (front h).fstIdx ≠ some true ∧ g = letter true z * h

theorem front_letter {i : Bool} {z : Klein} {g : D} (hz : z ≠ 1)
    (hg : (front g).fstIdx ≠ some i) : (front (letter i z * g)).fstIdx = some i := by
  have e := Word.prod_cons i z (front g) hz hg
  rw [prod_front] at e
  change _ = letter i z * g at e
  rw [← e,front_prod,Word.fstIdx_cons]

theorem shift_cone {g : D} (h : cone g) :
    cone (t*g) ∧ (front (t*g)).fstIdx = some true := by
  have aux (z : Klein) (f : D) (hz : 0 < z.y) (hf : (front f).fstIdx ≠ some true)
      (he : t*g = letter true z * f) : cone (t*g) ∧ (front (t*g)).fstIdx = some true := by
    refine ⟨Or.inr ⟨z,f,hz,hf,he⟩,?_⟩
    rw [he]
    exact front_letter (by intro e; rw [e] at hz; exact (lt_irrefl 0) hz) hf
  rcases h with h|⟨z,f,hz,hf,rfl⟩
  · exact aux (Klein.c^2) g (by decide) h rfl
  · exact aux (Klein.c^2*z) f (by change 0 < 2 + z.y; omega) hf
      (by rw [map_mul,mul_assoc]; rfl)

theorem to_cone {g : D} {z : Klein} (hz : z ≠ 1) (hg : (front g).fstIdx = some true) :
    cone (letter false z * g) ∧ ¬ cone (t⁻¹ * (letter false z * g)) := by
  have h := front_letter (i := false) hz (show (front g).fstIdx ≠ some false by simp [hg])
  refine ⟨Or.inl (by simp [h]),fun e => ?_⟩
  have he := (shift_cone e).2
  rw [mul_inv_cancel_left,h] at he
  contradiction

variable {G : Type} [Group G]
def maskL (p : G → Prop) : L2 G →ₗ[ℂ] L2 G where
  toFun f := ⟨fun a => if p a.1 then f a else 0,
    (lp.memℓp f).mono' (by intro a; dsimp; split <;> simp)⟩
  map_add' f g := by
    ext a
    change (if p a.1 then (f+g) a else 0) =
      (if p a.1 then f a else 0) + (if p a.1 then g a else 0)
    split <;> simp
  map_smul' := by intros; ext a; simp

def mask (p : G → Prop) : Ops G :=
  (maskL p).mkContinuous 1 (by
    intro f; rw [one_mul]; apply lp.norm_mono (by norm_num)
    intro a
    change ‖if p a.1 then f a else (0:ℂ)‖ ≤ _
    split <;> simp)

theorem mask_a (p : G → Prop) (f : L2 G) (a : G × ℕ) :
    mask p f a = if p a.1 then f a else 0 := rfl

theorem mask_star (p : G → Prop) : star (mask p) = mask p := by
  rw [ContinuousLinearMap.star_eq_adjoint,eq_comm,ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  congr 1; funext a
  simp only [mask_a]; split <;> simp

theorem mask_id (p : G → Prop) : mask p * mask p = mask p := by
  ext f a
  change mask p (mask p f) a = _
  simp only [mask_a]; split <;> simp_all

theorem mask_disj (p q : G → Prop) (g : G) (h : ∀ f, q f → ¬p (g*f)) :
    mask p * reg g * mask q = 0 := by
  ext f a
  change mask p (reg g (mask q f)) a = (0 : L2 G) a
  simp only [mask_a,ra]
  split_ifs with hp hq
  · exact (h _ hq (by simpa using hp)).elim
  · rfl
  · rfl

def inc (n : ℕ) : Klein →* tails y := (coord y n).comp (letter false)
def T (n : ℕ) := reg (coord y n t)
def P (n : ℕ) := mask (fun f : tails y => cone (f.val n))

theorem lowCone (n : ℕ) : 1-P n = mask (fun f : tails y => ¬cone (f.val n)) := by
  ext f a
  change (f - P n f) a = _
  simp [P,mask_a]; split <;> simp_all

theorem highCone (n : ℕ) : T n * P n * star (T n) =
    mask (fun f : tails y => cone (t⁻¹ * f.val n)) := by
  unfold T P
  rw [rs]
  ext f a
  change reg _ (mask _ (reg _ f)) a = _
  simp [mask_a,ra,coord]

def clearCone (n : ℕ) (Q : Ops (tails y)) : Prop :=
  ∀ z : Klein, z ≠ 1 → Q * reg (inc n z) * Q = 0

theorem cones (n : ℕ) : clearCone n (1-P n) ∧ clearCone n (T n * P n * star (T n)) := by
  rw [lowCone,highCone]
  constructor
  · intro z hz
    apply mask_disj
    intro f hf
    have hf' : (front (f.val n)).fstIdx = some true := by
      by_contra h; exact hf (Or.inl h)
    simpa [inc,coord] using (not_not.mpr (to_cone hz hf').1)
  · intro z hz
    apply mask_disj
    intro f hf
    have he := (shift_cone hf).2
    rw [mul_inv_cancel_left] at he
    simpa [inc,coord] using (to_cone hz he).2

theorem carry (n : ℕ) {x : Ops (tails y)} (h : x ∈ alg (inc n)) :
    P n * (x * T n * P n) = x * T n * P n := by
  suffices e : (1-P n) * (x*T n*P n) = 0 by
    rw [sub_mul,one_mul,sub_eq_zero] at e
    exact e.symm
  refine alg_ind (inc n) (p := fun z => (1-P n)*(z*T n*P n) = 0)
    (isClosed_eq (by fun_prop) continuous_const) ?_ (by simp) ?_ ?_ h
  · intro z
    unfold T
    rw [lowCone,← rm,← mul_assoc]
    apply mask_disj
    intro f hf
    obtain ⟨h1,h2⟩ := shift_cone hf
    by_cases he : z = 1
    · subst z; simpa [coord] using h1
    · simpa [inc,coord,mul_assoc] using (to_cone he h2).1
  · intro _ _ u v; rw [add_mul,add_mul,mul_add,u,v,zero_add]
  · intro _ _ u; rw [smul_mul_assoc,smul_mul_assoc,mul_smul_comm,u,smul_zero]

variable {n : ℕ} {Q : Ops (tails y)}
theorem cyclic (h : clearCone n Q) {x z : Ops (tails y)} (hx : x ∈ alg (inc n))
    (hz : z ∈ alg (inc n)) : Q*(x*z)*Q = Q*(z*x)*Q := by
  refine alg_ind (inc n) (p := fun a => Q*(a*z)*Q = Q*(z*a)*Q)
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_ (by simp) ?_ ?_ hx
  · intro a
    refine alg_ind (inc n) (p := fun b => Q*(reg (inc n a)*b)*Q = Q*(b*reg (inc n a))*Q)
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_ (by simp) ?_ ?_ hz
    · intro b
      rw [← rm,← rm,← map_mul,← map_mul]
      by_cases e : a*b=1
      · rw [e,mul_eq_one_comm.mp e]
      rw [h _ e,h _ (mt mul_eq_one_comm.mpr e)]
    · intro _ _ u v; simp only [mul_add,add_mul,u,v]
    · intro _ _ u; simp only [smul_mul_assoc,mul_smul_comm,u]
  · intro _ _ u v; simp only [mul_add,add_mul,u,v]
  · intro _ _ u; simp only [smul_mul_assoc,mul_smul_comm,u]

def flat : Subgroup Klein where
  carrier := {g | g.y = 0}
  one_mem' := rfl
  mul_mem' := by
    intro a b (ha : a.y = 0) (hb : b.y = 0)
    change a.y + b.y = 0
    omega
  inv_mem' := by
    intro a (ha : a.y = 0)
    change -a.y = 0
    omega

theorem flat_comm (a b : flat) : a*b = b*a := by
  have ha : a.val.y = 0 := a.property
  have hb : b.val.y = 0 := b.property
  apply Subtype.ext
  change Klein.km a.val b.val = Klein.km b.val a.val
  simp [Klein.km,ha,hb,add_comm]

def line (n : ℕ) : flat →* tails y := (inc n).comp flat.subtype

def B (n : ℕ) := reg (inc n Klein.a)
def C (n : ℕ) := reg (inc n Klein.c)

theorem line_sub (n : ℕ) : alg (line n) ≤ alg (inc n) := by
  intro x hx
  exact alg_ind (line n) (p := fun z => z ∈ alg (inc n)) (alg_closed _)
    (fun g => in_alg (inc n) g.val) (zero_mem _) (fun _ _ => add_mem)
    (fun c _ h => SMulMemClass.smul_mem c h) hx

theorem alg_comm (n : ℕ) {x z : Ops (tails y)} (hx : x ∈ alg (line n))
    (hz : z ∈ alg (line n)) : Commute x z := by
  refine alg_ind (line n) (p := fun a => a*z = z*a)
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_ (by simp) ?_ ?_ hx
  · intro a
    refine alg_ind (line n) (p := fun b => reg (line n a)*b = b*reg (line n a))
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_ (by simp) ?_ ?_ hz
    · intro b; rw [← rm,← rm,← map_mul,← map_mul,flat_comm]
    · intro _ _ u v; rw [mul_add,add_mul,u,v]
    · intro _ _ u; rw [smul_mul_assoc,mul_smul_comm,u]
  · intro _ _ u v; rw [mul_add,add_mul,u,v]
  · intro _ _ u; rw [smul_mul_assoc,mul_smul_comm,u]

theorem offGrade (h : clearCone n Q) {x : Ops (tails y)} (hx : x ∈ alg (line n))
    {z : Klein} (hz : z.y ≠ 0) : Q*(x*reg (inc n z))*Q = 0 := by
  refine alg_ind (line n) (p := fun a => Q*(a*reg (inc n z))*Q = 0)
    (isClosed_eq (by fun_prop) continuous_const) ?_ (by simp) ?_ ?_ hx
  · intro a
    change Q*(reg (inc n a.val)*reg (inc n z))*Q = 0
    rw [← rm,← map_mul]
    apply h
    intro e
    have hy : a.val.y + z.y = 0 := congrArg Klein.y e
    have ha : a.val.y = 0 := a.property
    omega
  · intro _ _ u v; rw [add_mul,mul_add,add_mul,u,v,add_zero]
  · intro _ _ u; rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,u,smul_zero]

theorem B_mem (n : ℕ) : B n ∈ alg (line n) := in_alg (line n) ⟨Klein.a,rfl⟩

theorem B_rel (n : ℕ) : C n * B n = star (B n) * C n ∧ C n * star (B n) = B n * C n := by
  unfold B C
  rw [rs,← rm,← rm,← rm,← rm,← map_inv,← map_mul,← map_mul,← map_mul,← map_mul]
  exact ⟨rfl,rfl⟩

open scoped CStarAlgebra ComplexOrder ContinuousLinearMap
open Complex
local instance : Algebra ℝ (Ops (tails y)) := NormedAlgebra.complexToReal.toAlgebra
local instance : Module ℝ (Ops (tails y)) := NormedAlgebra.complexToReal.toAlgebra.toModule
local instance : SMul ℝ (Ops (tails y)) := NormedAlgebra.complexToReal.toAlgebra.toSMul
def Rn (n : ℕ) := cosOp (B n)
def J (n : ℕ) := sineOp (B n)
def W (n : ℕ) := turn (J n) (C n)

theorem rmemb (n : ℕ) : Rn n ∈ alg (line n) :=
  SMulMemClass.smul_mem (1/2:ℂ) (add_mem (B_mem n) (star_mem (B_mem n)))
theorem jmemb (n : ℕ) : J n ∈ alg (line n) :=
  SMulMemClass.smul_mem (-I/2) (sub_mem (B_mem n) (star_mem (B_mem n)))
theorem pmemb (n : ℕ) : (J n)⁺ ∈ alg (line n) := by
  haveI : IsClosed (alg (line n) : Set (Ops (tails y))) := alg_closed _
  rw [CFC.posPart_def,cfcₙ_eq_cfc]
  exact cfc_mem (𝕜' := ℂ) _ (jmemb n)

theorem cmemb (n : ℕ) : C n ∈ alg (inc n) := in_alg _ _
theorem wmemb (n : ℕ) : W n ∈ alg (inc n) :=
  add_mem (mul_mem (line_sub _ (pmemb n)) (cmemb n))
    (mul_mem (star_mem (cmemb n)) (line_sub _ (pmemb n)))

theorem rrel (n : ℕ) : Commute (Rn n) (C n) ∧ C n * J n = -J n * C n := by
  obtain ⟨h1,h2⟩ := B_rel n
  constructor
  · show Rn n * C n = C n * Rn n
    rw [Rn,cosOp,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,h1,h2,add_comm]
  · rw [J,sineOp,neg_mul,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,h1,h2,← smul_neg,neg_sub]

theorem wprop (n : ℕ) : IsSelfAdjoint (W n) ∧ W n * W n = J n*J n ∧
    J n*W n + W n*J n = 0 :=
  turn_prop (ru _) (ps (B n)).1 (rrel n).2

theorem wrrel (n : ℕ) : Commute (Rn n) (W n) := by
  have h := (rrel n).1
  have hp := alg_comm n (rmemb n) (pmemb n)
  have he := congrArg star h.eq
  rw [star_mul,star_mul,show star (Rn n) = Rn n from (ps _).2] at he
  exact (hp.mul_right h).add_right ((show Commute (Rn n) (star (C n)) from he.symm).mul_right hp)

theorem no_turn (h : clearCone n Q) {x : Ops (tails y)} (hx : x ∈ alg (line n)) :
    Q*(x*W n)*Q = 0 := by
  have h1 : Q*(x*(J n)⁺*C n)*Q = 0 :=
    offGrade h (mul_mem hx (pmemb n)) (z := Klein.c) (by decide)
  have h2 : Q*((J n)⁺*x*star (C n))*Q = 0 := by
    rw [C,rs,← map_inv]
    exact offGrade h (mul_mem (pmemb n) hx) (by decide)
  rw [W,turn,mul_add,mul_add,add_mul,← mul_assoc x, h1,zero_add,← mul_assoc x,
    cyclic h (mul_mem (line_sub n hx) (star_mem (cmemb n))) (line_sub n (pmemb n)),← mul_assoc]
  exact h2

theorem no_j (h : clearCone n Q) : Q*(Rn n * J n)*Q = 0 := by
  have hc : C n ∈ unitary _ := ru _
  have e : C n * (Rn n*J n) = -(Rn n*J n)*C n := by
    rw [← mul_assoc,← (rrel n).1.eq,mul_assoc,(rrel n).2,neg_mul,neg_mul,mul_neg,mul_assoc]
  have v := cyclic h (cmemb n)
    (mul_mem (line_sub n (mul_mem (rmemb n) (jmemb n))) (star_mem (cmemb n)))
  rw [← mul_assoc (C n), e, mul_assoc _ (C n),hc.2,mul_one,
    mul_assoc (Rn n * J n),hc.1,mul_one,mul_neg,neg_mul] at v
  ext f p
  have he := congrArg (fun z : Ops (tails y) => z f p) v
  simp only [neg_apply,lp.coeFn_neg,Pi.neg_apply] at he
  exact neg_eq_self.mp he

def route (n : ℕ) (s : ℝ) := arc (Rn n) (J n) (W n) s * B n

theorem arcmem (n : ℕ) (s : ℝ) : arc (Rn n) (J n) (W n) s ∈ alg (inc n) := by
  have ms (x : Ops (tails y)) (c : ℝ) (hx : x ∈ alg (inc n)) : c • x ∈ alg (inc n) := by
    rw [← Complex.coe_smul]
    exact SMulMemClass.smul_mem _ hx
  exact add_mem (line_sub _ (rmemb n)) (SMulMemClass.smul_mem I (add_mem
    (ms _ _ (line_sub _ (jmemb n))) (ms _ _ (wmemb n))))

theorem route_mem (n : ℕ) (s : ℝ) : route n s ∈ alg (inc n) :=
  mul_mem (arcmem _ _) (line_sub n (B_mem n))

theorem route_data (n : ℕ) : (∀ s, route n s ∈ unitary _) ∧
    route n 0 = B n * B n ∧ route n Real.pi = 1 := by
  obtain ⟨h1,h2,h3⟩ := wprop n
  have hb : B n ∈ unitary _ := ru _
  obtain ⟨hu,ha,hb'⟩ := arc_data hb (ps _).1 (ps _).2 (alg_comm n (rmemb n) (jmemb n))
    (pa _) h1 h2 h3 (wrrel n)
  exact ⟨fun s => mul_mem (hu s) hb, by rw [route,show arc (Rn n) (J n) (W n) 0 = B n from ha],
    by rw [route,show arc (Rn n) (J n) (W n) Real.pi = star (B n) from hb',hb.1]⟩

theorem route_even (h : clearCone n Q) (s v : ℝ) :
    Q*(route n s * star (route n v))*Q = Q*(route n v * star (route n s))*Q := by
  have hb : B n ∈ unitary _ := ru _
  have he (x z : Ops (tails y)) : x * B n * star (z * B n) = x * star z := by
    rw [star_mul,← mul_assoc,mul_assoc x,hb.2,mul_one]
  rw [route,route,he,he]
  have hm := line_sub n (rmemb n)
  have hj := line_sub n (jmemb n)
  exact even_arc (ps (B n)).2 (ps _).1 (wprop n).1 (no_j h)
    ((cyclic h hj hm).trans (no_j h))
    (no_turn h (rmemb n)) ((cyclic h (wmemb n) hm).trans (no_turn h (rmemb n)))
    (no_turn h (jmemb n)) ((cyclic h (wmemb n) hj).trans (no_turn h (jmemb n))) s v
end Cones

section Compare
variable {R : Type} [CStarAlgebra R] [Nontrivial R]
  {p u v t : R} {δ : ℝ}

theorem opp_un {x : R} (hx : x ∈ unitary R) : star x ∈ unitary R :=
  ⟨by rw [star_star,hx.2],by rw [star_star,hx.1]⟩

theorem comp_step (hu : u ∈ unitary R) (hv : v ∈ unitary R) (ht : t ∈ unitary R)
    (sa : p * (u*t*p) = u*t*p) (sb : p * (v*t*p) = v*t*p)
    (diff : ‖u-v‖ ≤ δ)
    (low : ‖(1-p)*(u*star v-1)*(1-p)‖ ≤ δ^2)
    (high : ‖(t*p*star t)*(star u*v-1)*(t*p*star t)‖ ≤ δ^2) :
    Step p (u*t) (v*t) δ := by
  have hab : u*t * star (v*t) - 1 = u*star v-1 := by
    rw [star_mul,← mul_assoc,mul_assoc u,ht.2,mul_one]
  refine ⟨mul_mem hu ht,mul_mem hv ht,sa,sb,?_,by rw [hab]; exact low,?_⟩
  · rw [hab,← show v*star v = 1 from hv.2,← sub_mul]
    apply (norm_mul_le _ _).trans
    rw [norm_star,CStarRing.norm_of_mem_unitary hv,mul_one]
    exact diff
  · refine le_trans ?_ ((wrap_le (opp_un ht) (opp_un ht) _).trans high)
    apply le_of_eq
    rw [← norm_neg,star_star]
    congr 1
    have e {a : R} (ha : a ∈ unitary R) (x : R) : star a * (a*x) = x := by
      rw [← mul_assoc,ha.1,one_mul]
    rw [hab,star_mul]
    simp only [mul_assoc,mul_sub,sub_mul,e hu,e hv,e ht,ht.1,one_mul,mul_one,neg_sub]
end Compare

open Filter Topology
theorem fine_mesh (L ε : ℝ) (hε : 0 < ε) : ∃ n : ℕ,
    2 * Real.sqrt (((n+1:ℕ):ℝ) * (L / ((n+1:ℕ):ℝ))^2) +
    ((n+1:ℕ):ℝ)*(2*(L / ((n+1:ℕ):ℝ))^2) ≤ ε := by
  have h : Tendsto (fun n : ℕ => (L^2) / ((n+1:ℕ):ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_add_atTop_nat 1)
  have t : Tendsto (fun n : ℕ => 2*Real.sqrt (L^2 / ((n+1:ℕ):ℝ)) +
      2*(L^2 / ((n+1:ℕ):ℝ))) atTop (𝓝 0) := by
    simpa using (h.sqrt.const_mul 2).add (h.const_mul 2)
  obtain ⟨n,hn⟩ := (t.eventually (gt_mem_nhds hε)).exists
  refine ⟨n,?_⟩
  have e : ((n+1:ℕ):ℝ) * (L / ((n+1:ℕ):ℝ))^2 = L^2 / ((n+1:ℕ):ℝ) := by
    have : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
    field_simp
  rw [mul_left_comm ((n+1:ℕ):ℝ) 2,e]
  exact le_of_lt hn

theorem approximate {R : Type} [CStarAlgebra R] [Nontrivial R] (S : StarSubalgebra ℂ R)
    (p : R) (hp : star p = p) (hi : p*p=p) (f : ℝ → R) (hm : ∀ s, f s ∈ S)
    (L : ℝ) (hs : ∀ s t, Step p (f s) (f t) (L * |s-t|))
    (ε : ℝ) (he : 0 < ε) :
    ∃ w ∈ S, w ∈ unitary R ∧ ‖w*f Real.pi*star w - f 0‖ ≤ ε := by
  obtain ⟨n,hn⟩ := fine_mesh (L*Real.pi) ε he
  let k : ℝ := (n+1:ℕ)
  have hk : 0 < k := by unfold k; positivity
  let s (i : ℕ) : ℝ := i * Real.pi / k
  have hstep (i : ℕ) : Step p (f (s i)) (f (s (i+1))) (L*Real.pi/k) := by
    have h : s i - s (i+1) = -(Real.pi / k) := by unfold s; push_cast; ring
    have hh := hs (s i) (s (i+1))
    rw [h,abs_neg,abs_of_pos (by positivity),← mul_div_assoc] at hh
    exact hh
  obtain ⟨w,hwm,hwu,hw⟩ := tower hp hi (fun i => f (s i)) S (fun i => hm _) hstep n
  refine ⟨w,hwm,hwu,?_⟩
  have b := hw.bound.trans hn
  have h0 : s 0 = 0 := by simp [s]
  have heq : s (n+1) = Real.pi := by
    change k * Real.pi / k = Real.pi
    field_simp
  have hv := (hs Real.pi 0).ua
  have hv' : w*f Real.pi*star w ∈ unitary R := mul_mem (mul_mem hwu hv) (opp_un hwu)
  rw [h0,heq] at b
  apply le_trans _ ((norm_mul_le (f 0*w*star (w*f Real.pi)-1) (w*f Real.pi*star w)).trans
    (by rw [CStarRing.norm_of_mem_unitary hv',mul_one]; exact b))
  rw [sub_mul,one_mul,mul_assoc (f 0*w),← mul_assoc (star _), (show star (w*f Real.pi)*(w*f Real.pi) = 1 from (show w*f Real.pi ∈ unitary R from mul_mem hwu hv).1),
    one_mul,mul_assoc (f 0) w,hwu.2,mul_one,norm_sub_rev]

section RouteEstimate
theorem route_diff (n : ℕ) (s v : ℝ) :
    ‖route n s - route n v‖ ≤ (‖J n‖ + ‖W n‖) * |s-v| := by
  have hb : B n ∈ unitary _ := ru _
  rw [route,route,← sub_mul]
  apply (norm_mul_le _ _).trans
  rw [CStarRing.norm_of_mem_unitary hb,mul_one]
  exact arc_bound _ _ _ _ _

theorem route_step (n : ℕ) (s v : ℝ) :
    Step (P n) (route n s*T n) (route n v*T n) ((‖J n‖ + ‖W n‖) * |s-v|) := by
  have hs := (route_data n).1 s
  have hv := (route_data n).1 v
  apply comp_step hs hv (show T n ∈ unitary _ from ru _)
    (carry n (route_mem n s)) (carry n (route_mem n v)) (route_diff n s v)
  · exact compress_le (by rw [lowCone]; exact proj_norm (mask_star _) (mask_id _))
      hs hv (route_even (cones n).1 s v) (route_diff n s v)
  · have e := route_even (cones n).2 v s
    let Q := T n * P n * star (T n)
    have he : Q*(star (route n s) * star (star (route n v)))*Q =
        Q*(star (route n v) * star (star (route n s)))*Q := by
      rw [star_star,star_star,cyclic (cones n).2 (star_mem (route_mem n s)) (route_mem n v),
        cyclic (cones n).2 (star_mem (route_mem n v)) (route_mem n s)]
      exact e
    have hh := compress_le (Q := Q) (by unfold Q; rw [highCone]; exact proj_norm (mask_star _) (mask_id _))
      (opp_un hs) (opp_un hv) he
      (show ‖star (route n s) - star (route n v)‖ ≤ (‖J n‖ + ‖W n‖) * |s-v| by
        rw [← star_sub,norm_star]; exact route_diff n s v)
    rw [star_star] at hh
    exact hh

theorem route_in (n : ℕ) (s : ℝ) : route n s * T n ∈ alg (coord y n) := by
  refine mul_mem ?_ (in_alg _ _)
  exact alg_ind (inc n) (p := fun z => z ∈ alg (coord y n)) (alg_closed _)
    (fun g => in_alg _ (letter false g)) (zero_mem _) (fun _ _ => add_mem)
    (fun c _ h => SMulMemClass.smul_mem c h) (route_mem n s)

theorem begin_route (n : ℕ) : route n 0 * T n = reg (coord y n y) := by
  rw [(route_data n).2.1]
  unfold B T inc
  rw [MonoidHom.comp_apply,← rm,← rm,← map_mul,← map_mul,← map_mul,← sq]
  rfl
end RouteEstimate


theorem local_approx (n : ℕ) :
    ∃ w ∈ alg (coord y n), w ∈ unitary (Ops (tails y)) ∧
      ‖w * reg (coord y n t) * star w - reg (coord y n y)‖ ≤ ((1:ℝ)/2)^n := by
  have he := approximate (alg (coord y n)) (P n) (mask_star _) (mask_id _)
    (fun s => route n s * T n) (route_in n) _ (route_step n)
    (((1:ℝ)/2)^n) (by positivity)
  rw [begin_route, (route_data n).2.2,one_mul] at he
  exact he


theorem exists_spatial_pair :
    ∃ (G H : Type) (_ : Group G) (_ : Group H),
      IsTorsionFree G ∧ IsTorsionFree H ∧ IsEmpty (G ≃* H) ∧
      ∃ e : L2 G ≃ₗᵢ[ℂ] L2 H,
        (∀ g : G, LinearIsometryEquiv.conjStarAlgEquiv e (elemOp g 0 0) ∈
          stabilizedReducedGroupCStar H) ∧
        (∀ i : ℕ, LinearIsometryEquiv.conjStarAlgEquiv e (elemOp (1 : G) i 0) ∈
          stabilizedReducedGroupCStar H) ∧
        (∀ h : H, (LinearIsometryEquiv.conjStarAlgEquiv e).symm (elemOp h 0 0) ∈
          stabilizedReducedGroupCStar G) ∧
        (∀ i : ℕ, (LinearIsometryEquiv.conjStarAlgEquiv e).symm (elemOp (1 : H) i 0) ∈
          stabilizedReducedGroupCStar G) := by
  refine ⟨tails t, tails y, inferInstance, inferInstance, tails_tf (double_tf Klein.tf) t,
    tails_tf (double_tf Klein.tf) y, tails_distinct, ?_⟩
  choose u hu uu hd using local_approx
  choose ρ ht using ap_lim u hu uu t_inj hd
  obtain ⟨hm,hs,hc,hf,hr⟩ := complete_rep u hu uu t_inj ht
  obtain ⟨e,he,he'⟩ := by_rep ρ hm hs hc hf hr
  exact ⟨e,fun g => he g 0 0,fun i => he 1 i 0,fun h => he' h 0 0,fun i => he' 1 i 0⟩

end

end MO408360

theorem OMA.solution : type_of% @OMA.S_mo_408360.main := by
  obtain ⟨G, H, iG, iH, hG, hH, hGH, e, a1, a2, b1, b2⟩ := MO408360.exists_spatial_pair
  exact ⟨G, H, iG, iH, hG, hH, hGH,
    ⟨MO408360.restrictEquiv _ (MO408360.conj_continuous e)
      (MO408360.conj_symm_continuous e)
      (MO408360.gens_of_basic _ a1 a2) (MO408360.gens_of_basic _ b1 b2)⟩⟩
