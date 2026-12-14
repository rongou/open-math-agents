import OMAStatements.S_mo_231953

/-
Crux
∀ {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ D H) (k : ℕ) (U : Opens M),
  Nonempty U → Nontrivial (NeighborhoodSections I k U)
-/

open Topology TopologicalSpace Bundle
open scoped Manifold ContDiff
open OMA.S_mo_231953

private theorem neighborhoodSections_nontrivial
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ D H) (k : ℕ) (U : Opens M) (hU : Nonempty U) :
    Nontrivial (NeighborhoodSections I k U) := by
  let constant (c : ℝ) : NeighborhoodSections I k U :=
    ⟨fun x => neighborhoodGerm I k (f := fun _ => c) (U := U) contMDiffOn_const x.property,
      fun x => ⟨U, x.property, fun _ => c, contMDiffOn_const, fun _ _ => rfl⟩⟩
  obtain ⟨x⟩ := hU
  refine ⟨⟨constant 1, constant 0, fun h => ?_⟩⟩
  have hpoint := congrArg (fun s : NeighborhoodSections I k U => s.val x) h
  let J := (RingHom.ker (diagonalRestriction I x.val) ^ (k + 1)).map
    (diagonalRestriction I x.val)
  have hJ : J = ⊥ :=
    (Ideal.map_eq_bot_iff_le_ker _).mpr (Ideal.pow_le_self (Nat.succ_ne_zero k))
  change Ideal.Quotient.mk J 1 = Ideal.Quotient.mk J 0 at hpoint
  rw [map_zero, Ideal.Quotient.eq_zero_iff_mem, hJ, Ideal.mem_bot] at hpoint
  exact one_ne_zero hpoint

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231953.main) := by
  intro h
  let D := EuclideanSpace ℝ (Fin 0)
  -- Lift the base and fibers to the universes quantified by the target.
  let M := ULift D
  let E : M → Type _ := fun _ => ULift D
  let e : M ≃ₜ D := Homeomorph.ulift
  let : ChartedSpace D M := e.toOpenPartialHomeomorph.singletonChartedSpace rfl
  let : IsManifold 𝓘(ℝ, D) ∞ M := e.toOpenPartialHomeomorph.isManifold_singleton rfl
  let : TopologicalSpace (TotalSpace D E) := ⊥
  let : Unique (TotalSpace D E) := {
    default := ⟨default, default⟩
    uniq := by
      rintro ⟨x, v⟩
      exact congrArg₂ (fun (b : M) (w : ULift D) => (⟨b, w⟩ : TotalSpace D E))
        (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  }
  let : Unique (M × D) := uniqueOfSubsingleton ⟨default, default⟩
  let homeo : TotalSpace D E ≃ₜ M × D :=
    Homeomorph.homeomorphOfUnique (TotalSpace D E) (M × D)
  let triv : Trivialization D (@TotalSpace.proj M D E) := {
    toOpenPartialHomeomorph := homeo.toOpenPartialHomeomorph
    baseSet := Set.univ
    open_baseSet := isOpen_univ
    source_eq := rfl
    target_eq := by simp
    proj_toFun _ _ := Subsingleton.elim _ _
  }
  let : FiberBundle D E := {
    totalSpaceMk_isInducing' _ := IsInducing.of_subsingleton _
    trivializationAtlas' := {triv}
    trivializationAt' _ := triv
    mem_baseSet_trivializationAt' _ := trivial
    trivialization_mem_atlas' _ := Set.mem_singleton _
  }
  let : VectorBundle ℝ D E := {
    trivialization_linear' _ := ⟨fun _ _ =>
      ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩⟩
    continuousOn_coordChange' _ _ _ _ :=
      Set.subsingleton_of_subsingleton.continuousOn _
  }
  let : ContMDiffVectorBundle ∞ D E 𝓘(ℝ, D) := {
    contMDiffOn_coordChangeL _ _ _ _ := contMDiffOn_of_subsingleton
  }
  obtain ⟨iso, _⟩ := h 0 0 0 M E
  let U : Opens M := ⊤
  have hU : Nonempty U := ⟨⟨default, trivial⟩⟩
  obtain ⟨x, y, hxy⟩ := @Nontrivial.exists_pair_ne _
    (neighborhoodSections_nontrivial 𝓘(ℝ, D) 0 U hU)
  apply hxy
  apply (iso U).injective
  apply Subtype.ext
  funext z i
  exact ContinuousMultilinearMap.ext (fun _ => Subsingleton.elim _ _)
