import OMAStatements.S_mo_228315

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_228315

universe u

-- Crux: For every field k : Type u, schemes F Y : Scheme.{u}, and morphisms
-- p : F ⟶ Spec (CommRingCat.of k), π : Y ⟶ Spec (CommRingCat.of k),
-- and i : F ⟶ Y, if p is finite, π is separated, and i ≫ π = p,
-- then F has finitely many points and ∀ t : F, IsClosed ({i t} : Set Y).
private lemma finitePointsOverField {k : Type u} [Field k] {F Y : Scheme.{u}}
    (p : F ⟶ Spec (CommRingCat.of k)) (π : Y ⟶ Spec (CommRingCat.of k))
    (i : F ⟶ Y) [IsFinite p] [IsSeparated π] (hi : i ≫ π = p) :
    Finite F ∧ ∀ t : F, IsClosed ({i t} : Set Y) := by
  letI : Unique (Spec (CommRingCat.of k)) := by
    change Unique (PrimeSpectrum k)
    infer_instance
  let b : Spec (CommRingCat.of k) := default
  have hfiber : p ⁻¹' {b} = Set.univ :=
    Set.eq_univ_of_forall fun t => Set.mem_singleton_iff.mpr (Subsingleton.elim (p t) b)
  haveI : DiscreteTopology F := isDiscrete_univ_iff.mp
    (hfiber ▸ p.isDiscrete_preimage_singleton b)
  haveI : IsProper (i ≫ π) := by
    rw [hi]
    infer_instance
  haveI : IsProper i := IsProper.of_comp i π
  refine ⟨Set.finite_univ_iff.mp (hfiber ▸ p.finite_preimage_singleton b), ?_⟩
  intro t
  simpa only [Set.image_singleton] using
    i.isClosedMap ({t} : Set F) isClosed_singleton

theorem OMA.solution : type_of% @OMA.S_mo_228315.main := by
  classical
  intro k _ X Y _ _ πX πY _ _ hX hY f U
  letI : X.IsSeparated := hX.separated
  letI : Y.IsSeparated := hY.separated
  let g := f.toPartialMap
  change g.hom ≫ πX = g.domain.ι ≫ πY → GenericallyFiniteSeparable g →
    IsFinite (g.hom ∣_ U) → _
  intro hg _ hfinite x hx
  let V := g.hom ⁻¹ᵁ U
  let h := g.hom ∣_ U
  letI : IsFinite h := hfinite
  let F := pullback h x
  let p : F ⟶ Spec (CommRingCat.of k) := pullback.snd h x
  let i : F ⟶ Y := pullback.fst h x ≫ V.ι ≫ g.domain.ι
  haveI : IsFinite p := by
    dsimp only [p]
    infer_instance
  have hi : i ≫ πY = p := by
    calc
      i ≫ πY = pullback.fst h x ≫ V.ι ≫ g.hom ≫ πX := by
        simp only [i, Category.assoc, hg]
      _ = pullback.fst h x ≫ h ≫ U.ι ≫ πX := by
        rw [← morphismRestrict_ι_assoc]
      _ = p := by
        rw [pullback.condition_assoc, hx, Category.comp_id]
  obtain ⟨hF, hclosed⟩ := finitePointsOverField p πY i hi
  letI : Finite F := hF
  haveI : IsClosedImmersion (x ≫ U.ι ≫ πX) := by
    rw [hx]
    infer_instance
  haveI : IsClosedImmersion x := IsClosedImmersion.of_comp x (U.ι ≫ πX)
  have hι : Function.Injective i := by
    dsimp only [i]
    exact Scheme.Hom.injective _
  let e : F ↪ ClosedPoint Y :=
    ⟨fun t => ⟨i t, hclosed t⟩,
      fun _ _ hEq => hι (congrArg (fun q : ClosedPoint Y => q.val) hEq)⟩
  let w : F →₀ ℤ := Finsupp.equivFunOnFinite.symm fun t => (localLength F t : ℤ)
  change ∃ z : ZeroCycle Y, RepresentsFiberCycle i z
  refine ⟨w.embDomain e, ?_, ?_⟩
  · intro t
    refine ⟨e t, rfl, ?_⟩
    rw [Finsupp.embDomain_apply_self]
    simp [w]
  · intro q hq
    apply Finsupp.embDomain_of_notMem_range
    rintro ⟨t, ht⟩
    exact hq ⟨t, congrArg (fun r : ClosedPoint Y => r.val) ht⟩
