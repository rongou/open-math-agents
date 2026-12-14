import OMAStatements.S_mo_392414

open OMA.S_mo_392414

namespace OMA.P_mo_392414

open Module

noncomputable def leftPart {E : Type} [AddCommGroup E] [Module ℝ E] {ι κ : Type}
    (f : E [⋀^(ι ⊕ κ)]→ₗ[ℝ] ℝ) (w : κ → E) : E [⋀^ι]→ₗ[ℝ] ℝ where
  toFun v := f (Sum.elim v w)
  map_update_add' := by
    intro _ v i x y
    classical
    have key : ∀ z, Sum.elim (Function.update v i z) w =
        Function.update (Sum.elim v w) (Sum.inl i) z := by
      intro z; funext j; rcases j with j | j <;> simp [Function.update_apply]
    simp only [key, f.map_update_add]
  map_update_smul' := by
    intro _ v i c x
    classical
    have key : ∀ z, Sum.elim (Function.update v i z) w =
        Function.update (Sum.elim v w) (Sum.inl i) z := by
      intro z; funext j; rcases j with j | j <;> simp [Function.update_apply]
    simp only [key, f.map_update_smul]
  map_eq_zero_of_eq' := by
    intro v i j h hij
    exact f.map_eq_zero_of_eq (Sum.elim v w) (i := Sum.inl i) (j := Sum.inl j)
      (by simpa using h) (by simpa using hij)

noncomputable def rightPart {E : Type} [AddCommGroup E] [Module ℝ E] {ι κ : Type}
    (f : E [⋀^(ι ⊕ κ)]→ₗ[ℝ] ℝ) (v : ι → E) : E [⋀^κ]→ₗ[ℝ] ℝ where
  toFun w := f (Sum.elim v w)
  map_update_add' := by
    intro _ w i x y
    classical
    have key : ∀ z, Sum.elim v (Function.update w i z) =
        Function.update (Sum.elim v w) (Sum.inr i) z := by
      intro z; funext j; rcases j with j | j <;> simp [Function.update_apply]
    simp only [key, f.map_update_add]
  map_update_smul' := by
    intro _ w i c x
    classical
    have key : ∀ z, Sum.elim v (Function.update w i z) =
        Function.update (Sum.elim v w) (Sum.inr i) z := by
      intro z; funext j; rcases j with j | j <;> simp [Function.update_apply]
    simp only [key, f.map_update_smul]
  map_eq_zero_of_eq' := by
    intro w i j h hij
    exact f.map_eq_zero_of_eq (Sum.elim v w) (i := Sum.inr i) (j := Sum.inr j)
      (by simpa using h) (by simpa using hij)

end OMA.P_mo_392414

open OMA.P_mo_392414 in
theorem OMA.solution : type_of% @OMA.S_mo_392414.main := by
  intro E F _ _ _ _ _ _ D hD sV tV hsV htV
  classical
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective D (LinearMap.range_eq_top.mpr hD)
  have hDs : ∀ y, D (s y) = y := fun y => by simpa using LinearMap.congr_fun hs y
  let bF := Module.finBasis ℝ F
  let bK := Module.finBasis ℝ D.ker
  -- vanishing when a first-block vector lies in the kernel
  have kerzero : ∀ (x : Fin (Module.finrank ℝ F) → E) (w : Fin (Module.finrank ℝ D.ker) → D.ker)
      (i : Fin (Module.finrank ℝ F)), x i ∈ D.ker → sV (Sum.elim x (fun j => (w j : E))) = 0 := by
    intro x w i hi
    apply sV.map_linearDependent
    intro hli
    let j : Option (Fin (Module.finrank ℝ D.ker)) → Fin (Module.finrank ℝ F) ⊕ Fin (Module.finrank ℝ D.ker) :=
      fun o => o.elim (Sum.inl i) Sum.inr
    have hj : Function.Injective j := by
      intro a b hab
      rcases a with _ | a <;> rcases b with _ | b <;> simp_all [j]
    let y : Option (Fin (Module.finrank ℝ D.ker)) → D.ker := fun o => o.elim ⟨x i, hi⟩ w
    have hy : LinearIndependent ℝ y := by
      apply LinearIndependent.of_comp D.ker.subtype
      have : D.ker.subtype ∘ y = Sum.elim x (fun j => (w j : E)) ∘ j := by
        funext o; rcases o with _ | o <;> rfl
      rw [this]; exact hli.comp j hj
    have := hy.fintype_card_le_finrank
    simp at this
  have L1 : ∀ (v : Fin (Module.finrank ℝ F) → E) (w : Fin (Module.finrank ℝ D.ker) → D.ker),
      sV (Sum.elim v (fun j => (w j : E))) =
        sV (Sum.elim (fun i => s (D (v i))) (fun j => (w j : E))) := by
    intro v w
    have hv : v = (fun i => s (D (v i))) + (fun i => v i - s (D (v i))) := by
      funext i; simp
    change leftPart sV (fun j => (w j : E)) v = leftPart sV (fun j => (w j : E)) _
    conv_lhs => rw [hv]
    rw [AlternatingMap.map_add_univ, Finset.sum_eq_single Finset.univ]
    · rw [Finset.piecewise_univ]
    · intro t _ ht
      obtain ⟨i, hi⟩ : ∃ i, i ∉ t := by
        by_contra h; push Not at h; exact ht (Finset.eq_univ_iff_forall.mpr h)
      exact kerzero _ w i (by rw [Finset.piecewise_eq_of_notMem _ _ _ hi]; simp [hDs])
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdet : ∀ (φ : F [⋀^Fin (Module.finrank ℝ F)]→ₗ[ℝ] ℝ) (u : Fin (Module.finrank ℝ F) → F),
      φ u = φ bF * bF.det u := by
    intro φ u
    have := congrArg (fun ψ : F [⋀^Fin (Module.finrank ℝ F)]→ₗ[ℝ] ℝ => ψ u) (φ.eq_smul_basis_det bF)
    simpa using this
  have hc : tV bF ≠ 0 := (tV.map_basis_ne_zero_iff bF).mpr htV
  let g : (Fin (Module.finrank ℝ D.ker) → D.ker) → F [⋀^Fin (Module.finrank ℝ F)]→ₗ[ℝ] ℝ :=
    fun w => (leftPart sV (fun j => (w j : E))).compLinearMap s
  let fibre : D.ker [⋀^Fin (Module.finrank ℝ D.ker)]→ₗ[ℝ] ℝ :=
    (tV bF)⁻¹ • (rightPart sV (fun i => s (bF i))).compLinearMap D.ker.subtype
  have hid : ∀ (v : Fin (Module.finrank ℝ F) → E) (w : Fin (Module.finrank ℝ D.ker) → D.ker),
      sV (Sum.elim v (fun i => (w i : E))) = tV (D ∘ v) * fibre w := by
    intro v w
    have h1 : sV (Sum.elim v (fun i => (w i : E))) = g w (D ∘ v) := L1 v w
    have h2 : fibre w = (tV bF)⁻¹ * g w bF := rfl
    rw [h1, h2, hdet (g w) (D ∘ v), hdet tV (D ∘ v)]
    field_simp
  -- an adapted basis of E
  have hli : LinearIndependent ℝ (Sum.elim (fun i => s (bF i)) (fun j => (bK j : E))) := by
    apply LinearIndependent.sum_type
    · apply LinearIndependent.of_comp D
      have : D ∘ (fun i => s (bF i)) = bF := by funext i; simp [hDs]
      rw [this]; exact bF.linearIndependent
    · exact bK.linearIndependent.map' D.ker.subtype (Submodule.ker_subtype _)
    · have h1 : Submodule.span ℝ (Set.range (fun i => s (bF i))) ≤ LinearMap.range s := by
        rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact ⟨bF i, rfl⟩
      have h2 : Submodule.span ℝ (Set.range (fun j => (bK j : E))) ≤ LinearMap.ker D := by
        rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact (bK j).2
      refine Disjoint.mono h1 h2 ?_
      rw [Submodule.disjoint_def]
      rintro x ⟨y, rfl⟩ hx
      rw [LinearMap.mem_ker, hDs] at hx
      simp [hx]
  have hcard : Fintype.card (Fin (Module.finrank ℝ F) ⊕ Fin (Module.finrank ℝ D.ker)) =
      Module.finrank ℝ E := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      ← LinearMap.finrank_range_add_finrank_ker D, LinearMap.range_eq_top.mpr hD, finrank_top]
  let eB := Module.Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' hcard).ge
  have hsV0 : sV (Sum.elim (fun i => s (bF i)) (fun j => (bK j : E))) ≠ 0 := by
    have := (sV.map_basis_ne_zero_iff eB).mpr hsV
    simpa [eB, Module.Basis.coe_mk] using this
  refine ⟨fibre, ⟨?_, hid⟩, ?_⟩
  · intro h0
    have h4 : fibre bK = 0 := by rw [h0]; rfl
    have h3 : fibre bK = (tV bF)⁻¹ * sV (Sum.elim (fun i => s (bF i)) (fun j => (bK j : E))) := rfl
    rw [h3] at h4
    exact hsV0 ((mul_eq_zero.mp h4).resolve_left (inv_ne_zero hc))
  · rintro f' ⟨_, hf'⟩
    ext w
    have e1 := hf' (fun i => s (bF i)) w
    have e2 := hid (fun i => s (bF i)) w
    have hD' : D ∘ (fun i => s (bF i)) = bF := by funext i; simp [hDs]
    rw [hD'] at e1 e2
    exact mul_left_cancel₀ hc (e1.symm.trans e2)
