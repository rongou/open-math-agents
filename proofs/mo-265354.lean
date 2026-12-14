import OMAStatements.S_mo_265354
import Mathlib

-- Problem: mo-265354
-- Upstream: https://mathoverflow.net/questions/265354
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_265354
open OMA.S_mo_265354 Set

theorem dimLE_zero (Y : Type*) [TopologicalSpace Y] [Finite Y] [T1Space Y] :
    HasCoveringDimensionLE Y 0 := by
  intro U _ _ hcov
  refine ⟨Set.range (fun y : Y => ({y} : Set Y)), Set.finite_range _, ?_, ?_, ?_, ?_⟩
  · rintro B ⟨y, rfl⟩
    exact isOpen_discrete _
  · ext y
    simp
  · rintro B ⟨y, rfl⟩
    have hy : y ∈ ⋃₀ U := hcov ▸ mem_univ y
    obtain ⟨A, hA, hyA⟩ := hy
    exact ⟨A, hA, singleton_subset_iff.mpr hyA⟩
  · intro y
    have : {B ∈ Set.range (fun y : Y => ({y} : Set Y)) | y ∈ B} = {{y}} := by
      ext B
      constructor
      · rintro ⟨⟨z, rfl⟩, hz⟩
        rw [mem_singleton_iff] at hz
        subst hz
        rfl
      · intro hB
        rw [mem_singleton_iff] at hB
        subst hB
        exact ⟨⟨y, rfl⟩, mem_singleton y⟩
    rw [this, encard_singleton]
    simp

theorem dim_le_zero (Y : Type*) [TopologicalSpace Y] [Finite Y] [T1Space Y] :
    coveringDimension Y ≤ 0 := by
  unfold coveringDimension
  exact (iInf₂_le 0 (dimLE_zero Y)).trans (by simp)

end OMA.Aux_mo_265354

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_265354.main) := by
  open OMA.S_mo_265354 OMA.Aux_mo_265354 Set in
  intro h
  let c : unitInterval → (Fin 2 → ULift unitInterval) := fun t => ![ULift.up 0, ULift.up t]
  let S : Set (Fin 2 → ULift unitInterval) := range c ∪ {fun _ => ULift.up 1}
  let ι : Fin 1 ↪ Fin 2 := ⟨fun _ => 0, fun a b _ => Subsingleton.elim a b⟩
  have hc : Continuous c := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · exact Homeomorph.ulift.symm.continuous
  have key := h (ULift unitInterval) 2 1 ι S ⟨c 0, Or.inl ⟨0, rfl⟩⟩
  -- image is finite
  have himgfin : (coordinateProjection ι '' S).Finite := by
    refine (toFinite ({fun _ => ULift.up 0, fun _ => ULift.up 1} :
      Set (Fin 1 → ULift unitInterval))).subset ?_
    rintro _ ⟨x, hx | hx, rfl⟩
    · obtain ⟨t, rfl⟩ := hx
      left
      funext i
      rfl
    · rw [mem_singleton_iff] at hx
      subst hx
      right
      rfl
  have ha1 : (fun _ => ULift.up 1 : Fin 1 → ULift unitInterval) ∈ coordinateProjection ι '' S :=
    ⟨fun _ => ULift.up 1, Or.inr rfl, rfl⟩
  have hfibfin : {x ∈ S | coordinateProjection ι x =
      (fun _ => ULift.up 1 : Fin 1 → ULift unitInterval)}.Finite := by
    refine (finite_singleton (fun _ => ULift.up 1 : Fin 2 → ULift unitInterval)).subset ?_
    rintro x ⟨hx | hx, hp⟩
    · obtain ⟨t, rfl⟩ := hx
      exfalso
      have h01 : ((0 : unitInterval) : ℝ) = ((1 : unitInterval) : ℝ) :=
        congrArg (fun z : Fin 1 → ULift unitInterval => ((z 0).down : ℝ)) hp
      simp at h01
    · exact hx
  have himg : coveringDimension (coordinateProjection ι '' S) ≤ 0 := by
    have := himgfin.to_subtype
    exact dim_le_zero _
  have hfib : (⨅ a : (coordinateProjection ι '' S : Set (Fin 1 → ULift unitInterval)),
      coveringDimension {x ∈ S | coordinateProjection ι x = a.val}) ≤ 0 := by
    refine (iInf_le _ ⟨_, ha1⟩).trans ?_
    have := hfibfin.to_subtype
    exact dim_le_zero _
  -- lower bound
  have hS0 : ¬ HasCoveringDimensionLE S 0 := by
    intro hS
    let p0 : S := ⟨c 0, Or.inl ⟨0, rfl⟩⟩
    let p1 : S := ⟨c 1, Or.inl ⟨1, rfl⟩⟩
    have hne : p0 ≠ p1 := by
      intro e
      have := congrArg (fun p : S => ((p.val 1).down : ℝ)) e
      simp [p0, p1, c] at this
    obtain ⟨V, _, hVo, hVc, hVr, hVm⟩ := hS {{p0}ᶜ, {p1}ᶜ} (toFinite _)
      (by
        rintro A hA
        rcases hA with rfl | hA
        · exact isOpen_compl_singleton
        · rw [mem_singleton_iff] at hA
          subst hA
          exact isOpen_compl_singleton)
      (by
        ext p
        simp only [sUnion_insert, sUnion_singleton, mem_union, mem_compl_iff,
          mem_singleton_iff, mem_univ, iff_true]
        by_contra hc
        push Not at hc
        exact hne (hc.1.symm.trans hc.2))
    have hp0 : p0 ∈ ⋃₀ V := hVc ▸ mem_univ _
    obtain ⟨B, hBV, hp0B⟩ := hp0
    have uniq : ∀ B' ∈ V, ∀ z, z ∈ B → z ∈ B' → B' = B := by
      intro B' hB' z hzB hzB'
      by_contra hne'
      have hsub : ({B, B'} : Set (Set S)) ⊆ {D ∈ V | z ∈ D} := by
        rintro D hD
        rcases hD with rfl | hD
        · exact ⟨hBV, hzB⟩
        · rw [mem_singleton_iff] at hD
          subst hD
          exact ⟨hB', hzB'⟩
      have h2 := (encard_le_encard hsub).trans (hVm z)
      rw [encard_pair (Ne.symm hne')] at h2
      simp at h2
    have hBclosed : IsClosed B := by
      rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro z hz
      have hz' : z ∈ ⋃₀ V := hVc ▸ mem_univ _
      obtain ⟨B', hB'V, hzB'⟩ := hz'
      refine ⟨B', ?_, hVo B' hB'V, hzB'⟩
      intro w hwB' hwB
      exact hz (uniq B' hB'V w hwB hwB' ▸ hzB')
    let g : unitInterval → S := fun t => ⟨c t, Or.inl ⟨t, rfl⟩⟩
    have hg : Continuous g := hc.subtype_mk _
    have : ConnectedSpace unitInterval :=
      isConnected_iff_connectedSpace.mp (isConnected_Icc (by norm_num))
    have hcl : IsClopen (g ⁻¹' B) := ⟨hBclosed.preimage hg, (hVo B hBV).preimage hg⟩
    have huniv := hcl.eq_univ ⟨0, hp0B⟩
    have hp1B : p1 ∈ B := by
      have : (1 : unitInterval) ∈ g ⁻¹' B := huniv ▸ mem_univ _
      exact this
    obtain ⟨A, hA, hBA⟩ := hVr B hBV
    rcases hA with rfl | hA
    · exact hBA hp0B rfl
    · rw [mem_singleton_iff] at hA
      subst hA
      exact hBA hp1B rfl
  have hdimS : 1 ≤ coveringDimension S := by
    unfold coveringDimension
    refine le_iInf₂ fun n hn => ?_
    rcases n with _ | n
    · exact absurd hn hS0
    · exact_mod_cast Nat.succ_pos n
  rw [key] at hdimS
  have := (add_le_add himg hfib).trans_eq (add_zero 0)
  exact absurd (hdimS.trans this) (by simp)
