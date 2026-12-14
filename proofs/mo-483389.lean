import OMAStatements.S_mo_483389

namespace OMA.P_mo_483389

open OMA.S_mo_483389

/-! ### Section 1: Monotonicity of cylindrical, weak Borel, and strong Borel σ-algebras -/

private lemma measurable_of_continuous_borel {α β : Type*} (tα : TopologicalSpace α)
    [TopologicalSpace β] {f : α → β} (hf : @Continuous α β tα _ f) :
    @Measurable α β (@borel α tα) (borel β) f := by
  let : TopologicalSpace α := tα
  let : MeasurableSpace α := borel α
  have : BorelSpace α := ⟨rfl⟩
  let : MeasurableSpace β := borel β
  have : BorelSpace β := ⟨rfl⟩
  exact hf.measurable

private lemma monotonicity (E : Type) [tE : TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (V0 : Set (E →L[ℝ] ℝ)) :
    cylindricalSigma E V0 ≤ @borel E (weakTopology E V0) ∧
    @borel E (weakTopology E V0) ≤ borel E := by
  constructor
  · refine iSup₂_le ?_
    intro u hu
    have hcont : @Continuous E ℝ (weakTopology E V0) _ (fun x => u x) := by
      unfold weakTopology
      exact continuous_iInf_dom (i := u) (continuous_iInf_dom (i := hu) continuous_induced_dom)
    exact (measurable_of_continuous_borel (weakTopology E V0) hcont).comap_le
  · have htop : tE ≤ weakTopology E V0 := by
      unfold weakTopology
      refine le_iInf₂ ?_
      intro u _
      exact continuous_iff_le_induced.mp u.continuous
    refine MeasurableSpace.generateFrom_le ?_
    intro U hU
    exact MeasurableSpace.measurableSet_generateFrom (htop U hU)

/-! ### Section 2: Evaluation map into `S → ℝ` and comap comparison -/

private def evalMap {E : Type} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (S : Set (E →L[ℝ] ℝ)) (x : E) : S → ℝ :=
  fun u => u.1 x

private lemma evalMap_continuous {E : Type} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (S : Set (E →L[ℝ] ℝ)) : Continuous (evalMap S) :=
  continuous_pi (fun u => u.1.continuous)

private lemma evalMap_injective {E : Type} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    {S : Set (E →L[ℝ] ℝ)} (hsep : ∀ x y : E, (∀ u ∈ S, u x = u y) → x = y) :
    Function.Injective (evalMap S) := by
  intro x y hxy
  exact hsep x y (fun u hu => congrFun hxy ⟨u, hu⟩)

private lemma comap_pi_le_cylindrical {E : Type} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    {V0 S : Set (E →L[ℝ] ℝ)} (hSV : S ⊆ V0) :
    MeasurableSpace.comap (evalMap S) MeasurableSpace.pi ≤ cylindricalSigma E V0 := by
  change MeasurableSpace.comap (evalMap S)
      (⨆ u : S, MeasurableSpace.comap (fun f : S → ℝ => f u) inferInstance) ≤
    cylindricalSigma E V0
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le ?_
  intro u
  rw [MeasurableSpace.comap_comp]
  have hreal : (inferInstance : MeasurableSpace ℝ) = borel ℝ := BorelSpace.measurable_eq
  rw [hreal]
  exact le_iSup₂ (f := fun (v : E →L[ℝ] ℝ) (_ : v ∈ V0) =>
    MeasurableSpace.comap (fun x => v x) (borel ℝ)) u.1 (hSV u.2)

private lemma eq_from_borel_le {E : Type} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    {V0 : Set (E →L[ℝ] ℝ)} (hle : borel E ≤ cylindricalSigma E V0) :
    cylindricalSigma E V0 = borel E ∧ @borel E (weakTopology E V0) = borel E := by
  have ⟨h1, h2⟩ := monotonicity E V0
  exact ⟨le_antisymm (le_trans h1 h2) hle, le_antisymm h2 (le_trans hle h1)⟩

/-! ### Section 3: σ-Polish spaces and Polish spaces -/

private lemma sigma_polish_coincide (E : Type) [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (V0 : Set (E →L[ℝ] ℝ)) (hsp : IsSigmaPolish E) (hsep : HasCountableSeparatingSubset E V0) :
    cylindricalSigma E V0 = borel E ∧ @borel E (weakTopology E V0) = borel E := by
  rcases hsp with ⟨A, hA_univ, hA_polish⟩
  rcases hsep with ⟨S, hSV, hS_count, hS_sep⟩
  have : Countable S := hS_count.to_subtype
  apply eq_from_borel_le
  refine le_trans ?_ (comap_pi_le_cylindrical hSV)
  intro B hB
  have himg_meas : ∀ n : ℕ, MeasurableSet ((evalMap S) '' (B ∩ A n)) := by
    intro n
    have : PolishSpace (A n) := hA_polish n
    let mAn : MeasurableSpace (A n) := borel (A n)
    have hBS_An : @BorelSpace (A n) _ mAn := ⟨rfl⟩
    have hSB_An : @StandardBorelSpace (A n) mAn := by
      let : MeasurableSpace (A n) := mAn
      have : BorelSpace (A n) := hBS_An
      infer_instance
    have hfn_cont : Continuous (evalMap S ∘ (Subtype.val : A n → E)) :=
      (evalMap_continuous S).comp continuous_subtype_val
    have hfn_inj : Function.Injective (evalMap S ∘ (Subtype.val : A n → E)) :=
      (evalMap_injective hS_sep).comp Subtype.val_injective
    have hfn_meas : @Measurable (A n) (S → ℝ) mAn MeasurableSpace.pi
        (evalMap S ∘ (Subtype.val : A n → E)) := by
      let : MeasurableSpace (A n) := mAn
      have : BorelSpace (A n) := hBS_An
      exact hfn_cont.measurable
    have hemb : @MeasurableEmbedding (A n) (S → ℝ) mAn MeasurableSpace.pi
        (evalMap S ∘ (Subtype.val : A n → E)) := by
      let : MeasurableSpace (A n) := mAn
      have : StandardBorelSpace (A n) := hSB_An
      exact hfn_meas.measurableEmbedding hfn_inj
    have hpre_meas : @MeasurableSet (A n) mAn ((Subtype.val : A n → E) ⁻¹' B) := by
      have hval_meas : @Measurable (A n) E mAn (borel E) (Subtype.val : A n → E) := by
        let : MeasurableSpace (A n) := mAn
        have : BorelSpace (A n) := hBS_An
        let : MeasurableSpace E := borel E
        have : BorelSpace E := ⟨rfl⟩
        exact continuous_subtype_val.measurable
      exact hval_meas hB
    have himg : MeasurableSet ((evalMap S ∘ (Subtype.val : A n → E)) ''
        ((Subtype.val : A n → E) ⁻¹' B)) :=
      hemb.measurableSet_image.mpr hpre_meas
    have heq_set : (evalMap S ∘ (Subtype.val : A n → E)) '' ((Subtype.val : A n → E) ⁻¹' B) =
        (evalMap S) '' (B ∩ A n) := by
      ext y
      simp only [Set.mem_image, Function.comp_apply, Set.mem_preimage, Set.mem_inter_iff,
        Subtype.exists]
      constructor
      · rintro ⟨x, hxA, hxB, rfl⟩
        exact ⟨x, ⟨hxB, hxA⟩, rfl⟩
      · rintro ⟨x, ⟨hxB, hxA⟩, rfl⟩
        exact ⟨x, hxA, hxB, rfl⟩
    rw [← heq_set]
    exact himg
  have hfull_meas : MeasurableSet ((evalMap S) '' B) := by
    have hunion : (evalMap S) '' B = ⋃ n : ℕ, (evalMap S) '' (B ∩ A n) := by
      rw [← Set.image_iUnion, ← Set.inter_iUnion, hA_univ, Set.inter_univ]
    rw [hunion]
    exact MeasurableSet.iUnion himg_meas
  refine ⟨(evalMap S) '' B, hfull_meas, ?_⟩
  exact Set.preimage_image_eq B (evalMap_injective hS_sep)

private lemma polish_coincide (E : Type) [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (V0 : Set (E →L[ℝ] ℝ)) (hpol : PolishSpace E) (hsep : HasCountableSeparatingSubset E V0) :
    cylindricalSigma E V0 = borel E ∧ @borel E (weakTopology E V0) = borel E := by
  apply sigma_polish_coincide E V0 _ hsep
  refine ⟨fun _ => Set.univ, Set.iUnion_const Set.univ, fun _ => ?_⟩
  exact isClosed_univ.polishSpace

/-! ### Section 4: σ-compact spaces (e.g. Montel DF-spaces such as `D'(M)`) -/

private lemma sigma_compact_coincide (E : Type) [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (V0 : Set (E →L[ℝ] ℝ)) (hsc : SigmaCompactSpace E) (hsep : HasCountableSeparatingSubset E V0) :
    cylindricalSigma E V0 = borel E ∧ @borel E (weakTopology E V0) = borel E := by
  rcases hsep with ⟨S, hSV, hS_count, hS_sep⟩
  have : Countable S := hS_count.to_subtype
  apply eq_from_borel_le
  refine le_trans ?_ (comap_pi_le_cylindrical hSV)
  refine MeasurableSpace.generateFrom_le ?_
  intro U hU
  have hF_closed : IsClosed Uᶜ := hU.isClosed_compl
  have himg_meas : ∀ n : ℕ, MeasurableSet ((evalMap S) '' (Uᶜ ∩ compactCovering E n)) := by
    intro n
    have hcomp : IsCompact (Uᶜ ∩ compactCovering E n) :=
      (isCompact_compactCovering E n).inter_left hF_closed
    have hcomp_img : IsCompact ((evalMap S) '' (Uᶜ ∩ compactCovering E n)) :=
      hcomp.image (evalMap_continuous S)
    exact hcomp_img.isClosed.measurableSet
  have hcompl_img_meas : MeasurableSet ((evalMap S) '' Uᶜ) := by
    have hunion : (evalMap S) '' Uᶜ = ⋃ n : ℕ, (evalMap S) '' (Uᶜ ∩ compactCovering E n) := by
      rw [← Set.image_iUnion, ← Set.inter_iUnion, iUnion_compactCovering, Set.inter_univ]
    rw [hunion]
    exact MeasurableSet.iUnion himg_meas
  have hcompl_meas : @MeasurableSet E (MeasurableSpace.comap (evalMap S) MeasurableSpace.pi) Uᶜ :=
    ⟨(evalMap S) '' Uᶜ, hcompl_img_meas, Set.preimage_image_eq Uᶜ (evalMap_injective hS_sep)⟩
  simpa using hcompl_meas.compl

end OMA.P_mo_483389

theorem OMA.solution : type_of% @OMA.S_mo_483389.main :=
  ⟨fun E _ _ _ V0 => OMA.P_mo_483389.monotonicity E V0,
   fun E _ _ _ V0 hsp hsep => OMA.P_mo_483389.sigma_polish_coincide E V0 hsp hsep,
   fun E _ _ _ V0 hpol hsep => OMA.P_mo_483389.polish_coincide E V0 hpol hsep,
   fun E _ _ _ V0 hsc hsep => OMA.P_mo_483389.sigma_compact_coincide E V0 hsc hsep⟩
