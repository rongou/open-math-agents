import OMAStatements.S_mo_365856
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor


/-
Crux quadric_incidence (with the definitions below).
∃ (X : Scheme.{0}) (j : X ⟶ pullback (projectiveSpaceToBase 1) quadricBase),
  IsIntegral X ∧ IsClosedImmersion j ∧
  (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) ∧
  ProjectiveMorphism (𝟙 ComplexBase) (j ≫ pullback.snd _ _ ≫ quadricBase) ∧
  IsIso (morphismRestrict (j ≫ pullback.snd _ _) quadricNonvertex) ∧
  ∃ t : projectiveSpace 1 ⟶ X,
    IsPullback t (projectiveSpaceToBase 1) (j ≫ pullback.snd _ _) (quadricCoord 4)

Let Z be the reduced closed subscheme of complex projective four-space
defined by a*d - b*c = 0. Let U be the union of the four basic opens of Z
at a, b, c, d, and let v : Spec ℂ ⟶ Z be the coordinate point at e.
The incidence equations are a*v₁ = b*u₁ and c*v₁ = d*u₁,
where u₁ and v₁ are the line coordinates.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

private theorem selfPullback_not_preirreducible
    {X Z : Scheme.{0}} (f : X ⟶ Z) [IsSeparated f]
    (U : Z.Opens) [IsIso (morphismRestrict f U)]
    (hu : (f ⁻¹ᵁ U : Set X).Nonempty)
    (x y : X) (hxy : x ≠ y) (h : f x = f y) :
    ¬ PreirreducibleSpace ↥(pullback f f) := by
  intro hirr
  let V : (pullback f f).Opens := (pullback.fst f f ≫ f) ⁻¹ᵁ U
  have hV : (V : Set ↥(pullback f f)).Nonempty := by
    obtain ⟨u, hu⟩ := hu
    refine ⟨pullback.diagonal f u, ?_⟩
    simpa [V, ← Scheme.Hom.comp_apply] using hu
  have hclosed : IsClosed (Set.range (pullback.diagonal f)) :=
    (pullback.diagonal f).isClosedMap.isClosed_range
  have hle : (V : Set ↥(pullback f f)) ⊆ Set.range (pullback.diagonal f) := by
    intro t ht
    let r : V.toScheme ⟶ U := morphismRestrict (pullback.fst f f ≫ f) U
    let sq := isPullback_morphismRestrict f U
    let l₁ := sq.lift r (V.ι ≫ pullback.fst f f) (by exact morphismRestrict_ι _ _)
    let l₂ := sq.lift r (V.ι ≫ pullback.snd f f) (by
      rw [Category.assoc, ← pullback.condition]
      exact morphismRestrict_ι _ _)
    have hl : l₁ = l₂ := by
      rw [← cancel_mono (morphismRestrict f U)]
      exact (sq.lift_fst _ _ _).trans (sq.lift_fst _ _ _).symm
    have he : (V.ι ≫ pullback.fst f f) ≫ pullback.diagonal f = V.ι := by
      apply pullback.hom_ext
      · simp
      · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id]
        exact (sq.lift_snd _ _ _).symm.trans
          ((congrArg (fun l => l ≫ (f ⁻¹ᵁ U).ι) hl).trans (sq.lift_snd _ _ _))
    exact ⟨pullback.fst f f t, by
      exact congrArg (fun k : V.toScheme ⟶ pullback f f => k ⟨t, ht⟩) he⟩
  obtain ⟨p, hp₁, hp₂⟩ := Scheme.Pullback.exists_preimage_pullback x y h
  have hp : p ∈ Set.range (pullback.diagonal f) :=
    (hclosed.closure_subset_iff.mpr hle) (V.2.dense hV p)
  obtain ⟨q, rfl⟩ := hp
  apply hxy
  have h₁ : pullback.fst f f (pullback.diagonal f q) = q :=
    congrArg (fun k : X ⟶ X => k q) (pullback.diagonal_fst f)
  have h₂ : pullback.snd f f (pullback.diagonal f q) = q :=
    congrArg (fun k : X ⟶ X => k q) (pullback.diagonal_snd f)
  exact hp₁.symm.trans (h₁.trans (h₂.symm.trans hp₂))

open OMA.S_mo_365856 TopologicalSpace

private noncomputable local instance (σ : Type) :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule σ ℂ) :=
  MvPolynomial.gradedAlgebra

private theorem bundle_of_pullback {T S : Scheme.{0}} {q : T ⟶ S}
    {s : S ⟶ ComplexBase} {r : ℕ} {a : T ⟶ projectiveSpace r}
    (h : IsPullback a q (projectiveSpaceToBase r) s) : ProjectiveBundle s q r := by
  intro x
  let V : S.Opens := ⊤
  have hV := (isPullback_morphismRestrict q V).flip.paste_horiz h
  exact ⟨V, trivial, hV.isoPullback, hV.isoPullback_hom_snd⟩

private theorem closedCodimension_compl_singleton {Z : Scheme.{0}} (U : Z.Opens)
    (z : Z) (hz : (U : Set Z)ᶜ = {z}) :
    closedCodimension ((U : Set Z)ᶜ) = Order.coheight z := by
  have hc : IsClosed ({z} : Set Z) := hz ▸ U.2.isClosed_compl
  let C : IrreducibleCloseds Z := ⟨{z}, isIrreducible_singleton, hc⟩
  have hC : (C : Set Z) ⊆ (U : Set Z)ᶜ := hz.symm.subset
  have huniq (D : {D : IrreducibleCloseds Z // (D : Set Z) ⊆ (U : Set Z)ᶜ}) : D.1 = C := by
    apply IrreducibleCloseds.ext
    have hsub : (D.1 : Set Z) ⊆ {z} := D.2.trans hz.subset
    obtain ⟨d, hd⟩ := D.1.2.nonempty
    have he : d = z := hsub hd
    exact hsub.antisymm (Set.singleton_subset_iff.mpr (he ▸ hd))
  have he : irreducibleSetEquivPoints.symm z = C := by
    apply IrreducibleCloseds.ext
    rw [coe_irreducibleEquivPoints_symm_apply, hc.closure_eq]
    rfl
  unfold closedCodimension
  rw [← Order.coheight_orderIso irreducibleSetEquivPoints.symm z, he]
  refine le_antisymm (iInf_le (fun D : {D : IrreducibleCloseds Z //
    (D : Set Z) ⊆ (U : Set Z)ᶜ} => Order.coheight D.1) ⟨C, hC⟩) (le_iInf fun D => ?_)
  rw [huniq D]

private theorem reducedImmersion_ker {T Z : Scheme.{0}} [IsReduced T]
    (v : T ⟶ Z) [IsClosedImmersion v] (V : Closeds Z) (hv : Set.range v = V) :
    v.ker = Scheme.IdealSheafData.vanishingIdeal V := by
  have hs : v.ker.support = V := by
    apply Closeds.ext
    rw [Scheme.Hom.support_ker, v.isClosedMap.isClosed_range.closure_eq]
    exact hv
  rw [← hs, Scheme.IdealSheafData.vanishingIdeal_support]
  ext A : 2
  change v.ker.ideal A = (v.ker.ideal A).radical
  rw [v.ker_apply, eq_comm, Ideal.radical_eq_iff]
  exact (RingHom.ker_isRadical_iff_reduced_of_surjective (v.app_surjective A.1 A.2)).mpr
    inferInstance

private theorem reducedPoint_ker {Z : Scheme.{0}} (v : ComplexBase ⟶ Z)
    [IsClosedImmersion v] (U : Z.Opens) (hv : Set.range v = (U : Set Z)ᶜ) :
    v.ker = complementIdeal U :=
  reducedImmersion_ker v ⟨(U : Set Z)ᶜ, U.2.isClosed_compl⟩ hv

private noncomputable def reducedPointIso {Z : Scheme.{0}} (v : ComplexBase ⟶ Z)
    [IsClosedImmersion v] (U : Z.Opens) (hv : Set.range v = (U : Set Z)ᶜ) :
    ComplexBase ≅ (complementIdeal U).subscheme :=
  asIso v.toImage ≪≫ eqToIso (congrArg Scheme.IdealSheafData.subscheme (reducedPoint_ker v U hv))

private theorem eqToIso_subscheme_ι {Z : Scheme.{0}} {I J : Z.IdealSheafData}
    (h : I = J) :
    (eqToIso (congrArg Scheme.IdealSheafData.subscheme h)).hom ≫ J.subschemeι =
      I.subschemeι := by
  subst J
  simp

private theorem reducedPointIso_hom_ι {Z : Scheme.{0}} (v : ComplexBase ⟶ Z)
    [IsClosedImmersion v] (U : Z.Opens) (hv : Set.range v = (U : Set Z)ᶜ) :
    (reducedPointIso v U hv).hom ≫ (complementIdeal U).subschemeι = v := by
  simp only [reducedPointIso, Iso.trans_hom, Category.assoc]
  rw [eqToIso_subscheme_ι (reducedPoint_ker v U hv)]
  exact v.toImage_imageι

private theorem bundle_of_exceptional_fiber {X Z : Scheme.{0}}
    (f : X ⟶ Z) (s : Z ⟶ ComplexBase) (v : ComplexBase ⟶ Z) [IsClosedImmersion v]
    (hv : v ≫ s = 𝟙 _)
    (U : Z.Opens) (hU : Set.range v = (U : Set Z)ᶜ)
    (t : projectiveSpace 1 ⟶ X)
    (ht : IsPullback t (projectiveSpaceToBase 1) f v) :
    ProjectiveBundle ((complementIdeal U).subschemeι ≫ s)
      (pullback.snd f (complementIdeal U).subschemeι) 1 := by
  let w := (complementIdeal U).subschemeι
  let e := reducedPointIso v U hU
  have he : e.hom ≫ w = v := reducedPointIso_hom_ι v U hU
  have hes : e.inv = w ≫ s := by
    rw [← cancel_epi e.hom, Iso.hom_inv_id, ← Category.assoc, he, hv]
  have hp : IsPullback t (projectiveSpaceToBase 1 ≫ e.hom) f w :=
    ht.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _)
      (by simp) (by simp) (by simp) (by simpa using he.symm)
  apply bundle_of_pullback (a := hp.isoPullback.inv)
  haveI : IsIso (w ≫ s) := hes ▸ inferInstance
  apply IsPullback.of_horiz_isIso
  constructor
  rw [← cancel_epi hp.isoPullback.hom, ← Category.assoc, Iso.hom_inv_id, Category.id_comp,
    hp.isoPullback_hom_snd_assoc, ← hes, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private noncomputable def lineEval (j : Fin 2) :
    MvPolynomial.homogeneousSubmodule (Fin 2) ℂ →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin 1) ℂ :=
  ⟨(MvPolynomial.aeval (fun i => if i = j then MvPolynomial.X (0 : Fin 1) else 0)).toRingHom,
    by
      intro n p hp
      have h (i : Fin 2) :
          MvPolynomial.IsHomogeneous (if i = j then MvPolynomial.X (0 : Fin 1) else 0 :
            MvPolynomial (Fin 1) ℂ) 1 := by
        split
        · exact MvPolynomial.isHomogeneous_X _ _
        · exact MvPolynomial.isHomogeneous_zero _ _ _
      change MvPolynomial.IsHomogeneous _ n
      exact one_mul n ▸ (MvPolynomial.IsHomogeneous.aeval hp _ h)⟩

private noncomputable def linePoint (j : Fin 2) : projectiveSpace 1 := by
  let I := (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin 1) ℂ)).comap (lineEval j)
  refine ⟨I, Ideal.isPrime_bot.comap (lineEval j), ?_⟩
  intro h
  have hm := h (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.zero_lt_one
    (MvPolynomial.isHomogeneous_X ℂ j))
  change (lineEval j) (MvPolynomial.X j) = 0 at hm
  change (MvPolynomial.aeval _) (MvPolynomial.X j) = 0 at hm
  simpa using hm

private theorem linePoint_distinct : linePoint 0 ≠ linePoint 1 := by
  intro h
  have hm : MvPolynomial.X (0 : Fin 2) ∈ (linePoint 1).asHomogeneousIdeal := by
    change (MvPolynomial.aeval (fun i : Fin 2 => if i = 1 then
      (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℂ) else 0)) (MvPolynomial.X 0) = 0
    simp
  rw [← h] at hm
  change (MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then
    (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℂ) else 0)) (MvPolynomial.X 0) = 0 at hm
  simpa using hm

private theorem projective_of_embedding {X : Scheme.{0}} {r : ℕ}
    (i : X ⟶ projectiveSpace r) [IsClosedImmersion i] :
    ProjectiveMorphism (𝟙 ComplexBase) (i ≫ projectiveSpaceToBase r) := by
  let j := i ≫ inv (pullback.fst (projectiveSpaceToBase r) (𝟙 ComplexBase))
  refine ⟨r, j, inferInstance, ?_⟩
  change j ≫ pullback.snd _ _ = _
  rw [← Category.comp_id (j ≫ pullback.snd _ _), Category.assoc, ← pullback.condition]
  simp [j]

private theorem separated_of_projective {X Z : Scheme.{0}}
    {sZ : Z ⟶ ComplexBase} {f : X ⟶ Z} (h : ProjectiveMorphism sZ f) :
    IsSeparated f := by
  obtain ⟨r, i, hi, rfl⟩ := h
  haveI : Scheme.IsSeparated (projectiveSpace r) := inferInstanceAs
    (Scheme.IsSeparated (Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) ℂ)))
  haveI : IsSeparated (projectiveSpaceToBase r) :=
    IsSeparated.of_comp _ (terminal.from ComplexBase)
  exact inferInstanceAs (IsSeparated (i ≫ pullback.snd (projectiveSpaceToBase r) sZ))

private theorem disproof_of_incidence {X Z : Scheme.{0}} [IsIntegral X] [IsIntegral Z]
    (s : Z ⟶ ComplexBase) (f : X ⟶ Z)
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (hZ : ∀ z : Z, IsIntegrallyClosed (Z.presheaf.stalk z))
    (hpX : ProjectiveMorphism (𝟙 ComplexBase) (f ≫ s))
    (hpZ : ProjectiveMorphism (𝟙 ComplexBase) s)
    (hp : ProjectiveMorphism s f)
    (U : Z.Opens) (hU : (U : Set Z).Nonempty) [IsIso (morphismRestrict f U)]
    (z : Z) (hz : Order.coheight z = 3) (v : ComplexBase ⟶ Z) [IsClosedImmersion v]
    (hv : v ≫ s = 𝟙 _) (hvz : Set.range v = {z}) (hUz : (U : Set Z)ᶜ = {z})
    (t : projectiveSpace 1 ⟶ X)
    (ht : IsPullback t (projectiveSpaceToBase 1) f v) :
    ¬ (type_of% @OMA.S_mo_365856.main) := by
  intro target
  have hb := bundle_of_exceptional_fiber f s v hv U (hvz.trans hUz.symm) t ht
  have hc : closedCodimension (Z := Z) ((U : Set Z)ᶜ) = 1 + (1 : ℕ∞) + (1 : ℕ∞) := by
    rw [closedCodimension_compl_singleton U z hUz, hz]
    norm_num
  haveI : IsIntegral (pullback f f) :=
    target (f ≫ s) (f ≫ s) s hX hX hZ hpX hpX hpZ f f rfl rfl hp hp U
      (U.2.dense hU) inferInstance inferInstance 1 1 hb hb hc
  haveI : IsSeparated f := separated_of_projective hp
  haveI : IsClosedImmersion t := MorphismProperty.of_isPullback ht.flip inferInstance
  obtain ⟨u, hu⟩ := hU
  let xu := inv (morphismRestrict f U) (⟨u, hu⟩ : U.toScheme)
  have hnonempty : (f ⁻¹ᵁ U : Set X).Nonempty := ⟨xu.1, xu.2⟩
  have he (q : projectiveSpace 1) : f (t q) = z := by
    rw [← Scheme.Hom.comp_apply, ht.w, Scheme.Hom.comp_apply]
    exact hvz.subset ⟨_, rfl⟩
  exact selfPullback_not_preirreducible f U hnonempty _ _
    (fun h => linePoint_distinct (t.injective h)) ((he _).trans (he _).symm) inferInstance

open MvPolynomial HomogeneousLocalization

private abbrev grading (σ : Type) := MvPolynomial.homogeneousSubmodule σ ℂ

private theorem X_mem {σ : Type} (i : σ) : X i ∈ grading σ 1 :=
  isHomogeneous_X ℂ i

private abbrev Chart {σ : Type} (i : σ) :=
  HomogeneousLocalization.Away (grading σ) (X i)

private noncomputable def gradeZeroC (σ : Type) : ℂ →+* grading σ 0 :=
  (GradedRing.projZeroRingHom' (grading σ)).comp C

private theorem gradeZeroC_apply {σ : Type} (c : ℂ) :
    (gradeZeroC σ c : MvPolynomial σ ℂ) = C c := by
  change (GradedRing.projZeroRingHom' (grading σ) (C c) : MvPolynomial σ ℂ) = _
  exact congrArg Subtype.val
    (GradedRing.projZeroRingHom'_apply_coe (grading σ) ⟨C c, isHomogeneous_C σ c⟩)

private theorem gradeZeroC_surjective (σ : Type) : Function.Surjective (gradeZeroC σ) := by
  intro p
  obtain ⟨c, hc⟩ : ∃ c : ℂ, C c = (p : MvPolynomial σ ℂ) := by
    have hp := p.2
    change (p : MvPolynomial σ ℂ) ∈ homogeneousSubmodule σ ℂ 0 at hp
    rw [homogeneousSubmodule_zero, Submodule.mem_one] at hp
    simpa only [MvPolynomial.algebraMap_eq] using hp
  exact ⟨c, Subtype.ext ((gradeZeroC_apply c).trans hc)⟩

private noncomputable local instance {σ : Type} : Algebra ℂ (grading σ 0) :=
  (gradeZeroC σ).toAlgebra

private noncomputable local instance {σ : Type} (i : σ) : Algebra ℂ (Chart i) :=
  ((algebraMap (grading σ 0) (Chart i)).comp (gradeZeroC σ)).toAlgebra

private noncomputable def chartRatio {σ : Type} (i j : σ) : Chart i :=
  HomogeneousLocalization.Away.mk (grading σ) (X_mem i) 1
    (X j) (by simpa using isHomogeneous_X ℂ j)

private theorem chartRatio_self {σ : Type} (i : σ) : chartRatio i i = 1 := by
  apply val_injective
  rw [chartRatio, Away.val_mk, Localization.mk_eq_mk', val_one]
  simpa only [pow_one] using
    (IsLocalization.mk'_self' (S := Localization.Away (X i : MvPolynomial σ ℂ))
      (x := (⟨X i, ⟨1, pow_one _⟩⟩ : Submonoid.powers (X i : MvPolynomial σ ℂ))))

private noncomputable def chartFrom {σ : Type} (i : σ) :
    MvPolynomial {j : σ // j ≠ i} ℂ →ₐ[ℂ] Chart i :=
  aeval (fun j => chartRatio i j)

private theorem adjoin_gradeZero_X (σ : Type) :
    Algebra.adjoin (grading σ 0) (Set.range (X : σ → MvPolynomial σ ℂ)) = ⊤ := by
  ext p
  simp only [Algebra.mem_top, iff_true]
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hm := (Algebra.adjoin (grading σ 0) (Set.range (X : σ → MvPolynomial σ ℂ))).algebraMap_mem
      (gradeZeroC σ c)
    change ((gradeZeroC σ c : grading σ 0) : MvPolynomial σ ℂ) ∈ _ at hm
    simpa only [gradeZeroC_apply] using hm
  | add p q hp hq => exact add_mem hp hq
  | mul_X p j hp => exact mul_mem hp (Algebra.subset_adjoin ⟨j, rfl⟩)

private theorem chartFrom_surjective {σ : Type} [Fintype σ] (i : σ) :
    Function.Surjective (chartFrom i) := by
  rw [← AlgHom.range_eq_top]
  let R := (chartFrom i).range
  let generators : Set (Chart i) :=
    {x | ∃ (a : ℕ) (ai : σ → ℕ) (h : ∑ j, ai j = a),
      HomogeneousLocalization.Away.mk (grading σ) (X_mem i) a
        (∏ j, X j ^ ai j) (by
          have hp := SetLike.prod_pow_mem_graded (grading σ) (fun _ => 1) X
            (F := Finset.univ) ai (fun j _ => X_mem j)
          simpa [h] using hp) = x}
  have hgen : Algebra.adjoin (grading σ 0) generators = ⊤ := by
    rw [← top_le_iff, ← HomogeneousLocalization.Away.adjoin_mk_prod_pow_eq_top
      (X_mem i) σ X (adjoin_gradeZero_X σ) (fun _ => 1) X_mem]
    apply Algebra.adjoin_le
    rintro _ ⟨a, ai, h, _, rfl⟩
    exact Algebra.subset_adjoin ⟨a, ai, by simpa using h, rfl⟩
  ext x
  simp only [Algebra.mem_top, iff_true]
  change x ∈ R
  have hx : x ∈ Algebra.adjoin (grading σ 0) generators := by simp [hgen]
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, ai, h, rfl⟩ := hx
    classical
    have he : HomogeneousLocalization.Away.mk (grading σ) (X_mem i) a
        (∏ j, X j ^ ai j) (by
          have hp := SetLike.prod_pow_mem_graded (grading σ) (fun _ => 1) X
            (F := Finset.univ) ai (fun j _ => X_mem j)
          simpa [h] using hp) = ∏ j, chartRatio i j ^ ai j := by
      apply (show Function.Injective (algebraMap (Chart i) (Localization.Away (X i : MvPolynomial σ ℂ)))
        from val_injective (𝒜 := grading σ) (Submonoid.powers (X i)))
      simp only [map_prod, map_pow, HomogeneousLocalization.algebraMap_apply, chartRatio,
        Away.val_mk, Localization.mk_pow, Localization.mk_prod]
      congr 1
      apply Subtype.ext
      simp [Finset.prod_pow_eq_pow_sum, h]
    rw [he]
    apply R.prod_mem
    intro j _
    apply R.pow_mem
    by_cases hj : j = i
    · subst j
      rw [chartRatio_self]
      exact R.one_mem
    · exact ⟨X ⟨j, hj⟩, aeval_X _ _⟩
  | algebraMap c =>
    obtain ⟨d, rfl⟩ := gradeZeroC_surjective σ c
    exact R.algebraMap_mem d
  | add a b ha hb ia ib => exact R.add_mem ia ib
  | mul a b ha hb ia ib => exact R.mul_mem ia ib

private noncomputable def chartSubst {σ : Type} [DecidableEq σ] (i : σ) :
    MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial {j : σ // j ≠ i} ℂ :=
  aeval fun j => if h : j = i then 1 else X ⟨j, h⟩

private theorem chartSubst_pivot {σ : Type} [DecidableEq σ] (i : σ) :
    chartSubst i (X i) = 1 := by simp [chartSubst]

private noncomputable def chartLift {σ : Type} [DecidableEq σ] (i : σ) :
    Localization.Away (X i : MvPolynomial σ ℂ) →+* MvPolynomial {j : σ // j ≠ i} ℂ :=
  IsLocalization.Away.lift (X i) (g := (chartSubst i).toRingHom)
    (by simpa [chartSubst_pivot] using (isUnit_one : IsUnit (1 : MvPolynomial {j : σ // j ≠ i} ℂ)))

private noncomputable def chartTo {σ : Type} [DecidableEq σ] (i : σ) :
    Chart i →ₐ[ℂ] MvPolynomial {j : σ // j ≠ i} ℂ where
  __ := (chartLift i).comp (algebraMap (Chart i) (Localization.Away (X i)))
  commutes' c := by
    change chartLift i (Localization.mk (gradeZeroC σ c : MvPolynomial σ ℂ) 1) = C c
    rw [gradeZeroC_apply, Localization.mk_one_eq_algebraMap]
    exact (IsLocalization.Away.lift_eq _ _ _).trans (aeval_C _ _)

private theorem chartTo_chartRatio {σ : Type} [DecidableEq σ] (i j : σ) :
    chartTo i (chartRatio i j) = chartSubst i (X j) := by
  change chartLift i (Localization.mk _ _) = _
  rw [Localization.mk_eq_mk']
  simp only [chartLift, IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
  simp [chartSubst_pivot]

private noncomputable def chartEquiv {σ : Type} [Fintype σ] (i : σ) :
    MvPolynomial {j : σ // j ≠ i} ℂ ≃ₐ[ℂ] Chart i := by
  classical
  apply AlgEquiv.ofBijective (chartFrom i)
  refine ⟨?_, chartFrom_surjective i⟩
  apply Function.LeftInverse.injective (g := chartTo i)
  have he : (chartTo i).comp (chartFrom i) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro j
    change chartTo i (chartFrom i (X j)) = X j
    rw [chartFrom, aeval_X, chartTo_chartRatio]
    simp [chartSubst, j.2]
  intro p
  exact DFunLike.congr_fun he p

private theorem chartEquiv_symm_apply {σ : Type} [Fintype σ] (i : σ) (x : Chart i) :
    (chartEquiv i).symm x = (by classical exact chartTo i x) := by
  classical
  obtain ⟨p, rfl⟩ := chartFrom_surjective i x
  rw [show chartFrom i p = chartEquiv i p from rfl, AlgEquiv.symm_apply_apply]
  have he : (chartTo i).comp (chartFrom i) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro j
    change chartTo i (chartFrom i (X j)) = X j
    rw [chartFrom, aeval_X, chartTo_chartRatio]
    simp [chartSubst, j.2]
  exact (DFunLike.congr_fun he p).symm

private noncomputable def chartι {σ : Type} [Fintype σ] (i : σ) :
    Spec (CommRingCat.of (MvPolynomial {j : σ // j ≠ i} ℂ)) ⟶ Proj (grading σ) :=
  Spec.map (CommRingCat.ofHom (chartEquiv i).symm.toRingHom) ≫
    Proj.awayι (grading σ) (X i) (X_mem i) Nat.zero_lt_one

private instance {σ : Type} [Fintype σ] (i : σ) : IsOpenImmersion (chartι i) := by
  unfold chartι
  haveI : IsIso (CommRingCat.ofHom (chartEquiv i).symm.toRingHom) :=
    (chartEquiv i).symm.toRingEquiv.toCommRingCatIso.isIso_hom
  infer_instance

private theorem chartι_opensRange {σ : Type} [Fintype σ] (i : σ) :
    (chartι i).opensRange = Proj.basicOpen (grading σ) (X i) := by
  unfold chartι
  haveI : IsIso (CommRingCat.ofHom (chartEquiv i).symm.toRingHom) :=
    (chartEquiv i).symm.toRingEquiv.toCommRingCatIso.isIso_hom
  rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]

private theorem chartTo_Away_mk {σ : Type} [DecidableEq σ] (i : σ)
    (d : ℕ) (p : MvPolynomial σ ℂ) (hp : p ∈ grading σ (d • 1)) :
    chartTo i (Away.mk (grading σ) (X_mem i) d p hp) = chartSubst i p := by
  change chartLift i (Localization.mk _ _) = _
  rw [Localization.mk_eq_mk']
  simp only [chartLift, IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
  simp [chartSubst_pivot]

private theorem chartι_preimage_basicOpen {σ : Type} [Fintype σ] (i : σ)
    (p : MvPolynomial σ ℂ) {d : ℕ} (hd : 0 < d) (hp : p ∈ grading σ d) :
    chartι i ⁻¹ᵁ Proj.basicOpen (grading σ) p =
      PrimeSpectrum.basicOpen (by classical exact chartSubst i p) := by
  classical
  rw [chartι, Scheme.Hom.comp_preimage, Proj.awayι_preimage_basicOpen (grading σ)
    (X_mem i) Nat.zero_lt_one hp hd]
  let h := (chartEquiv i).symm.toRingHom
  change TopologicalSpace.Opens.comap ⟨PrimeSpectrum.comap h, PrimeSpectrum.continuous_comap h⟩
    (PrimeSpectrum.basicOpen (Away.isLocalizationElem (X_mem i) hp)) =
      PrimeSpectrum.basicOpen (chartSubst i p)
  rw [PrimeSpectrum.comap_basicOpen]
  change PrimeSpectrum.basicOpen ((chartEquiv i).symm _) = _
  rw [chartEquiv_symm_apply]
  unfold Away.isLocalizationElem
  rw [chartTo_Away_mk]
  simp


open scoped nonZeroDivisors

private theorem integralIdeal_contraction {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S]
    (hinj : Function.Injective (algebraMap R S)) (I : Ideal R) (hI : I.IsRadical)
    {a : R} (ha : algebraMap R S a ∈ I.map (algebraMap R S)) : a ∈ I := by
  obtain ⟨p, hp, he, hc⟩ := Polynomial.exists_monic_aeval_eq_zero_forall_mem_of_mem_map ha
  have he' : p.eval a = 0 := by
    apply hinj
    rwa [map_zero, ← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul] at he'
  have hs : ∑ i ∈ Finset.range p.natDegree, p.coeff i * a ^ i ∈ I := by
    apply I.sum_mem
    intro i hi
    exact I.mul_mem_right _ (hc i (Finset.mem_range.mp hi).ne)
  refine hI (Ideal.mem_radical_iff.mpr ⟨p.natDegree, (I.add_mem_iff_right hs).mp ?_⟩)
  rw [he']
  exact I.zero_mem

private theorem normal_of_away_radical {R : Type*} [CommRing R] [IsDomain R]
    (r : R) (hr : r ≠ 0) (hrad : (Ideal.span {r}).IsRadical)
    [IsIntegrallyClosed (Localization.Away r)] : IsIntegrallyClosed R := by
  let K := FractionRing R
  let A := Localization.Away r
  let M := Submonoid.powers r
  have hm : M ≤ R⁰ := by
    rintro _ ⟨n, rfl⟩
    exact pow_mem (mem_nonZeroDivisors_iff_ne_zero.mpr hr) n
  let g : A →+* K := IsLocalization.map _ (T := R⁰) (RingHom.id R) hm
  letI : Algebra A K := g.toAlgebra
  letI : IsScalarTower R A K := IsScalarTower.of_algebraMap_eq'
    (by
      rw [RingHom.algebraMap_toAlgebra]
      change _ = (IsLocalization.map K (T := R⁰) (RingHom.id R) hm).comp (algebraMap R A)
      simpa only [RingHom.comp_id] using
        (IsLocalization.map_comp (M := M) (T := R⁰) (S := A) (Q := K) (g := RingHom.id R) hm).symm)
  letI : IsFractionRing A K := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization M A K
  apply (isIntegrallyClosed_iff K).mpr
  intro x hx
  obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff K).mp (inferInstance : IsIntegrallyClosed A) hx.tower_top
  obtain ⟨⟨a, ⟨b, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective M y
  let d : M := ⟨r ^ n, ⟨n, rfl⟩⟩
  have hax : algebraMap R K a = algebraMap R K r ^ n * x := by
    rw [← hy]
    change algebraMap R K a = algebraMap R K r ^ n *
      algebraMap A K (IsLocalization.mk' A a d)
    simpa only [show (d : R) = r ^ n from rfl, map_mul, IsScalarTower.algebraMap_apply R A K, map_pow] using
      congrArg (algebraMap A K) (IsLocalization.mk'_spec' A a d).symm
  clear hy d
  induction n generalizing a with
  | zero => exact ⟨a, by simpa using hax⟩
  | succ n ih =>
    let S := integralClosure R K
    let v : S := ⟨algebraMap R K r ^ n * x, (isIntegral_algebraMap.pow n).mul hx⟩
    have hv : algebraMap R S a = algebraMap R S r * v := by
      apply Subtype.ext
      change algebraMap R K a = algebraMap R K r * (algebraMap R K r ^ n * x)
      rw [hax, pow_succ', mul_assoc]
    have hm' : algebraMap R S a ∈ (Ideal.span {r}).map (algebraMap R S) := by
      rw [hv]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _))
    have ha := integralIdeal_contraction (R := R) (S := S)
      (FaithfulSMul.algebraMap_injective R S) (Ideal.span {r}) hrad hm'
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    apply ih b
    apply mul_left_cancel₀ (show algebraMap R K r ≠ 0 from
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr)
    rw [← mul_assoc, ← pow_succ', ← hax, map_mul]

private abbrev FourVars := MvPolynomial (Fin 4) ℂ

private noncomputable def det : FourVars := X 0 * X 3 - X 1 * X 2

private theorem det_ne_zero : det ≠ 0 := by
  intro h
  let r : FourVars →+* ℂ := MvPolynomial.eval (fun i => if i = 0 ∨ i = 3 then 1 else 0)
  have he := congrArg r h
  simp only [r, det, map_sub, map_mul, MvPolynomial.eval_X, map_zero] at he
  have h0 : (0 : Fin 4) = 0 ∨ (0 : Fin 4) = 3 := Or.inl rfl
  have h2 : ¬ ((2 : Fin 4) = 0 ∨ (2 : Fin 4) = 3) := by decide
  have h3 : (3 : Fin 4) = 0 ∨ (3 : Fin 4) = 3 := Or.inr rfl
  simp [h0, h2, h3] at he

private noncomputable abbrev ConeRing := FourVars ⧸ Ideal.span {det}

private noncomputable def retain (k : ℕ) : FourVars →ₐ[ℂ] FourVars :=
  aeval fun i => if i.val < k then X i else 0

private theorem retain_X (k : ℕ) (i : Fin 4) :
    retain k (X i) = if i.val < k then X i else 0 := aeval_X _ _

private theorem retain_det (k : ℕ) (hk : k ≤ 2) : retain k det = 0 := by
  have h₂ : ¬ (2 : Fin 4).val < k := by omega
  have h₃ : ¬ (3 : Fin 4).val < k := by omega
  simp only [det, map_sub, map_mul, retain_X, if_neg h₂, if_neg h₃, mul_zero, sub_self]

private noncomputable def coneRetain (k : ℕ) (hk : k ≤ 2) : ConeRing →+* FourVars :=
  Ideal.Quotient.lift _ (retain k).toRingHom
    (show Ideal.span {det} ≤ RingHom.ker (retain k).toRingHom from
      (Ideal.span_singleton_le_iff_mem _).mpr (retain_det k hk))

private noncomputable def coneVertex : PrimeSpectrum ConeRing :=
  ⟨RingHom.ker (coneRetain 0 (by decide)), RingHom.ker_isPrime _⟩

private theorem retain_comp {k l : ℕ} (h : k ≤ l) :
    (retain k).comp (retain l) = retain k := by
  ext i
  simp only [AlgHom.comp_apply, retain_X]
  by_cases hl : i.val < l
  · rw [if_pos hl, retain_X]
  · rw [if_neg hl, if_neg (by omega), map_zero]

private theorem coneRetain_lt {k l : ℕ} (h : k < l) (hl : l ≤ 2) :
    RingHom.ker (coneRetain l hl) < RingHom.ker (coneRetain k (by omega)) := by
  refine lt_of_le_of_ne ?_ ?_
  · intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change retain l p = 0 at hx
    change retain k p = 0
    rw [← retain_comp h.le, AlgHom.comp_apply, hx, map_zero]
  · intro he
    let i : Fin 4 := ⟨k, by omega⟩
    have hx : Ideal.Quotient.mk (Ideal.span {det}) (X i) ∈
        RingHom.ker (coneRetain k (by omega)) := by
      change retain k (X i) = 0
      simp [retain_X, i]
    rw [← he] at hx
    change retain l (X i) = 0 at hx
    rw [retain_X, if_pos (show i.val < l from h)] at hx
    exact X_ne_zero i hx

private noncomputable def witnessMap : FourVars →ₐ[ℂ] FourVars :=
  aeval fun i => if i = 2 then X i else 0

private theorem coneRetain_bot_lt : (⊥ : Ideal ConeRing) < RingHom.ker (coneRetain 2 (by decide)) := by
  apply bot_lt_iff_ne_bot.mpr
  intro he
  have hx : Ideal.Quotient.mk (Ideal.span {det}) (X (2 : Fin 4)) ∈
      RingHom.ker (coneRetain 2 (by decide)) := by
    change retain 2 (X (2 : Fin 4)) = 0
    simp [retain_X]
  rw [he, Ideal.mem_bot] at hx
  have hd : witnessMap det = 0 := by
    simp [det, witnessMap]
  let w : ConeRing →+* FourVars := Ideal.Quotient.lift _ witnessMap.toRingHom
    (show Ideal.span {det} ≤ RingHom.ker witnessMap.toRingHom from
      (Ideal.span_singleton_le_iff_mem _).mpr hd)
  have hw : w (Ideal.Quotient.mk (Ideal.span {det}) (X (2 : Fin 4))) = 0 :=
    (congrArg w hx).trans (map_zero w)
  have hv : (X (2 : Fin 4) : FourVars) = 0 := by
    change witnessMap (X (2 : Fin 4)) = 0 at hw
    simpa [witnessMap] using hw
  exact X_ne_zero (2 : Fin 4) hv

private theorem coneVertex_height [IsDomain ConeRing] : coneVertex.asIdeal.height = 3 := by
  haveI hk (k : ℕ) (hk : k ≤ 2) : (RingHom.ker (coneRetain k hk)).IsPrime := RingHom.ker_isPrime _
  have h₂ := Ideal.height_add_one_le_of_lt_of_isPrime coneRetain_bot_lt
  have h₁ := Ideal.height_add_one_le_of_lt_of_isPrime (coneRetain_lt (show 1 < 2 by decide) (by decide))
  have h₀ := Ideal.height_add_one_le_of_lt_of_isPrime (coneRetain_lt (show 0 < 1 by decide) (by decide))
  refine le_antisymm ?_ ?_
  · have hd := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk (Ideal.span {det}))
      Ideal.Quotient.mk_surjective (mem_nonZeroDivisors_iff_ne_zero.mpr det_ne_zero)
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
    have he : ringKrullDim FourVars = 4 := by
      simp [FourVars, ringKrullDim_eq_zero_of_field]
    rw [he] at hd
    have hi := Ideal.height_le_ringKrullDim_of_isPrime (I := coneVertex.asIdeal)
    have hh := add_le_add_left hi 1
    have ht : (coneVertex.asIdeal.height : WithBot ℕ∞) + 1 ≤ 4 := hh.trans hd
    have ht' : coneVertex.asIdeal.height + 1 ≤ 4 := by
      apply WithBot.coe_le_coe.mp
      simpa only [WithBot.coe_add, WithBot.coe_one, WithBot.coe_ofNat] using ht
    exact (ENat.lt_add_one_iff (by decide : (3 : ℕ∞) ≠ ⊤)).1
      ((ENat.add_one_le_iff' (by decide : (4 : ℕ∞) ≠ ⊤)).1 ht')
  · rw [Ideal.height_bot, zero_add] at h₂
    change (3 : ℕ∞) ≤ (RingHom.ker (coneRetain 0 (by decide))).height
    calc
      (3 : ℕ∞) = (1 + 1) + 1 := by norm_num
      _ ≤ ((RingHom.ker (coneRetain 2 (by decide))).height + 1) + 1 :=
        add_le_add_left (add_le_add_left h₂ 1) 1
      _ ≤ (RingHom.ker (coneRetain 1 (by decide))).height + 1 := add_le_add_left h₁ 1
      _ ≤ _ := h₀

private noncomputable def quadricPolynomial : MvPolynomial (Fin 5) ℂ :=
  MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2

private noncomputable def quadricLocus : Closeds (projectiveSpace 4) :=
  ⟨ProjectiveSpectrum.zeroLocus _ {quadricPolynomial},
    ProjectiveSpectrum.isClosed_zeroLocus _ _⟩

private noncomputable abbrev quadricIdeal :=
  Scheme.IdealSheafData.vanishingIdeal quadricLocus

private noncomputable abbrev quadricCone := quadricIdeal.subscheme

private noncomputable abbrev quadricBase : quadricCone ⟶ ComplexBase :=
  quadricIdeal.subschemeι ≫ projectiveSpaceToBase 4

private noncomputable def quadricNonvertex : quadricCone.Opens :=
  quadricIdeal.subschemeι ⁻¹ᵁ
    (⨆ i : Fin 4, Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 5) ℂ)
      (MvPolynomial.X i.castSucc))

private theorem vanishingSubscheme_reduced {Z : Scheme.{0}} (C : Closeds Z) :
    IsReduced (Scheme.IdealSheafData.vanishingIdeal C).subscheme := by
  let I := Scheme.IdealSheafData.vanishingIdeal C
  haveI : ∀ A : I.subschemeCover.openCover.I₀, IsReduced (I.subschemeCover.openCover.X A) := by
    intro A
    change IsReduced (Spec (CommRingCat.of (Γ(Z, A.1) ⧸ I.ideal A)))
    apply (affine_isReduced_iff _).2
    exact (Ideal.isRadical_iff_quotient_reduced _).1 (PrimeSpectrum.isRadical_vanishingIdeal _)
  exact IsReduced.of_openCover _ I.subschemeCover.openCover

private theorem vanishingIdeal_lift_le {T Z : Scheme.{0}} [IsReduced T]
    (f : T ⟶ Z) [QuasiCompact f] (C : Closeds Z) (h : Set.range f ⊆ C) :
    Scheme.IdealSheafData.vanishingIdeal C ≤ f.ker := by
  have hrad : f.ker.radical = f.ker := by
    ext U : 2
    rw [Scheme.IdealSheafData.radical_ideal, f.ker_apply]
    apply Ideal.radical_eq_iff.mpr
    intro a ha
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp ha
    apply IsNilpotent.eq_zero
    exact ⟨n, by rw [← map_pow]; exact hn⟩
  rw [← hrad, ← Scheme.IdealSheafData.vanishingIdeal_support]
  apply Scheme.IdealSheafData.vanishingIdeal_antimono
  change (f.ker.support : Set Z) ⊆ C
  rw [Scheme.Hom.support_ker]
  exact C.isClosed.closure_subset_iff.mpr h

private noncomputable def closedChartLift {A T Z : Scheme.{0}} [IsReduced T]
    (C : Closeds Z) (j : T ⟶ A) (f : A ⟶ Z) [QuasiCompact (j ≫ f)]
    (h : Set.range (j ≫ f) ⊆ C) :
    T ⟶ (Scheme.IdealSheafData.vanishingIdeal C).subscheme :=
  IsClosedImmersion.lift _ _ (by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact vanishingIdeal_lift_le (j ≫ f) C h)

private theorem closedChart_pullback {A T Z : Scheme.{0}} [IsReduced T]
    (C : Closeds Z) (j : T ⟶ A) (f : A ⟶ Z) [IsOpenImmersion f] [IsClosedImmersion j] [QuasiCompact (j ≫ f)]
    (h : Set.range j = f ⁻¹' (C : Set Z)) :
    ∃ e : T ⟶ (Scheme.IdealSheafData.vanishingIdeal C).subscheme,
      IsPullback j e f (Scheme.IdealSheafData.vanishingIdeal C).subschemeι := by
  let I := Scheme.IdealSheafData.vanishingIdeal C
  have hr : Set.range (j ≫ f) ⊆ C := by
    rintro _ ⟨a, rfl⟩
    exact h.subset ⟨a, rfl⟩
  let e := closedChartLift C j f hr
  have he : e ≫ I.subschemeι = j ≫ f := IsClosedImmersion.lift_fac _ _ _
  let g := pullback.fst f I.subschemeι
  haveI : IsReduced I.subscheme := vanishingSubscheme_reduced C
  haveI : IsReduced (pullback f I.subschemeι) :=
    isReduced_of_isOpenImmersion (pullback.snd f I.subschemeι)
  have hrg : Set.range g = f ⁻¹' (C : Set Z) := by
    rw [Scheme.Pullback.range_fst, Scheme.IdealSheafData.range_subschemeι]
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
  let V : Closeds A := ⟨Set.range j, j.isClosedMap.isClosed_range⟩
  have hker : g.ker = j.ker := by
    rw [reducedImmersion_ker j V rfl, reducedImmersion_ker g V (hrg.trans h.symm)]
  exact ⟨e, isPullback_of_isClosedImmersion j I.subschemeι e f he.symm
    ((Scheme.IdealSheafData.ker_fst_of_isClosedImmersion I.subschemeι f).symm.trans hker)⟩

private theorem integrallyClosed_stalk_of_affine_chart {R : CommRingCat.{0}}
    [IsDomain R] [IsIntegrallyClosed R] {Z : Scheme.{0}} (chart : Spec R ⟶ Z)
    [IsOpenImmersion chart] (x : PrimeSpectrum R) :
    IsIntegrallyClosed (Z.presheaf.stalk (chart x)) := by
  haveI : IsIntegrallyClosed (Localization.AtPrime x.asIdeal) :=
    isIntegrallyClosed_of_isLocalization _ x.asIdeal.primeCompl (by
      intro a ha
      exact mem_nonZeroDivisors_iff_ne_zero.mpr (fun h => ha (h ▸ x.asIdeal.zero_mem)))
  let y : Spec R := x
  change IsIntegrallyClosed (Z.presheaf.stalk (chart y))
  exact IsIntegrallyClosed.of_equiv
    ((asIso (chart.stalkMap y)).trans (Spec.stalkIso R x)).symm.commRingCatIsoToRingEquiv

private abbrev ThreeVars := MvPolynomial (Fin 3) ℂ

private theorem variable_not_dvd_variable {σ : Type} [DecidableEq σ] {i j : σ} (h : i ≠ j) :
    ¬ (X i : MvPolynomial σ ℂ) ∣ X j := by
  rintro ⟨p, hp⟩
  let e := aeval (R := ℂ) (fun k : σ => if k = i then (0 : ℂ) else 1)
  have he := congrArg e hp
  simpa [e, h.symm] using he

private theorem det_prime : Prime det := by
  apply Irreducible.prime
  let e := finSuccEquiv ℂ 3
  apply (MulEquiv.irreducible_iff e.toRingEquiv.toMulEquiv).1
  have he : e det = Polynomial.C (X (2 : Fin 3)) * Polynomial.X +
      Polynomial.C (-(X (0 : Fin 3) * X (1 : Fin 3))) := by
    have h₁ : (1 : Fin 4) = (0 : Fin 3).succ := rfl
    have h₂ : (2 : Fin 4) = (1 : Fin 3).succ := rfl
    have h₃ : (3 : Fin 4) = (2 : Fin 3).succ := rfl
    unfold e det
    rw [h₁, h₂, h₃, map_sub, map_mul, map_mul, finSuccEquiv_X_zero,
      finSuccEquiv_X_succ, finSuccEquiv_X_succ, finSuccEquiv_X_succ,
      mul_comm Polynomial.X, ← map_mul, map_neg, sub_eq_add_neg]
  change Irreducible (e det)
  rw [he]
  apply Polynomial.irreducible_C_mul_X_add_C (X_ne_zero _)
  apply (X_prime (R := ℂ) (i := (2 : Fin 3))).irreducible.isRelPrime_iff_not_dvd.mpr
  intro h
  rw [dvd_neg] at h
  exact ((X_prime (R := ℂ) (i := (2 : Fin 3))).dvd_mul.mp h).elim
    (variable_not_dvd_variable (by decide)) (variable_not_dvd_variable (by decide))

private local instance coneRingDomain : IsDomain ConeRing :=
  letI : (Ideal.span {det}).IsPrime := (Ideal.span_singleton_prime det_ne_zero).2 det_prime
  Ideal.Quotient.isDomain _

private noncomputable def coordSections {r : ℕ} (i : Fin (r + 1)) :
    MvPolynomial (Fin (r + 1)) ℂ →+* Γ(ComplexBase, ⊤) :=
  (Scheme.ΓSpecIso (.of ℂ)).inv.hom.comp
    (aeval (fun j => if j = i then (1 : ℂ) else 0)).toRingHom

private theorem coordSections_X {r : ℕ} (i j : Fin (r + 1)) :
    coordSections i (X j) = if j = i then 1 else 0 := by
  by_cases h : j = i <;> simp [coordSections, h]

private theorem coordSections_irrelevant {r : ℕ} (i : Fin (r + 1)) :
    (HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin (r + 1)) ℂ)).toIdeal.map
      (coordSections i) = ⊤ := by
  apply Ideal.eq_top_of_isUnit_mem _ ?_ isUnit_one
  have h : coordSections i (X i) = 1 := by simp [coordSections_X]
  rw [← h]
  apply Ideal.mem_map_of_mem
  exact HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.zero_lt_one (isHomogeneous_X ℂ i)

private noncomputable def coordMor {r : ℕ} (i : Fin (r + 1)) :
    ComplexBase ⟶ projectiveSpace r :=
  Proj.fromOfGlobalSections _ (coordSections i) (coordSections_irrelevant i)

private theorem coordMor_base {r : ℕ} (i : Fin (r + 1)) :
    coordMor i ≫ projectiveSpaceToBase r = 𝟙 _ := by
  change (Proj.fromOfGlobalSections (grading (Fin (r + 1))) (coordSections i)
      (coordSections_irrelevant i) ≫ Proj.toSpecZero (grading (Fin (r + 1)))) ≫
    Spec.map (CommRingCat.ofHom (gradeZeroC (Fin (r + 1)))) = 𝟙 _
  rw [Proj.fromOfGlobalSections_toSpecZero, Category.assoc, ← Spec.map_comp]
  convert toSpecΓ_SpecMap_ΓSpecIso_inv (.of ℂ) using 3
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  have he : ((GradedRing.projZeroRingHom' (homogeneousSubmodule (Fin (r + 1)) ℂ))
      (C c) : MvPolynomial (Fin (r + 1)) ℂ) = C c :=
    congrArg Subtype.val (GradedRing.projZeroRingHom'_apply_coe _ ⟨C c, isHomogeneous_C _ _⟩)
  change coordSections i (((GradedRing.projZeroRingHom'
    (homogeneousSubmodule (Fin (r + 1)) ℂ)) (C c) : MvPolynomial (Fin (r + 1)) ℂ)) =
    (Scheme.ΓSpecIso (.of ℂ)).inv.hom c
  rw [he]
  simp [coordSections]

private instance {r : ℕ} (i : Fin (r + 1)) : IsClosedImmersion (coordMor i) :=
  isClosedImmersion_of_comp_eq_id _ _ (coordMor_base i)

private theorem coordMor_mem_basicOpen {r : ℕ} (i j : Fin (r + 1)) (x : ComplexBase) :
    coordMor i x ∈ Proj.basicOpen (homogeneousSubmodule (Fin (r + 1)) ℂ) (X j) ↔ j = i := by
  change x ∈ (Proj.fromOfGlobalSections (grading (Fin (r + 1))) (coordSections i)
    (coordSections_irrelevant i)) ⁻¹ᵁ Proj.basicOpen (grading (Fin (r + 1))) (X j) ↔ _
  rw [Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ Nat.zero_lt_one
    (isHomogeneous_X ℂ j), coordSections_X]
  classical
  by_cases h : j = i <;> simp [h]

private theorem quadricPolynomial_homogeneous : quadricPolynomial.IsHomogeneous 2 := by
  exact ((isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 3)).sub
    ((isHomogeneous_X ℂ 1).mul (isHomogeneous_X ℂ 2))

private theorem coordMor_mem_quadric (i : Fin (4 + 1)) (x : ComplexBase) :
    coordMor i x ∈ quadricLocus := by
  classical
  have he : coordSections i quadricPolynomial = 0 := by
    fin_cases i <;> simp [quadricPolynomial, coordSections_X]
  let p : ProjectiveSpectrum (grading (Fin 5)) := coordMor i x
  change p ∈ ProjectiveSpectrum.zeroLocus (grading (Fin 5)) {quadricPolynomial}
  rw [ProjectiveSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
  have hm := Proj.mem_basicOpen (homogeneousSubmodule (Fin 5) ℂ) quadricPolynomial
    (show Proj (homogeneousSubmodule (Fin 5) ℂ) from coordMor i x)
  apply Classical.not_not.mp
  intro h
  have hmem := hm.mpr h
  change x ∈ (Proj.fromOfGlobalSections (grading (Fin 5)) (coordSections i)
    (coordSections_irrelevant i)) ⁻¹ᵁ Proj.basicOpen (grading (Fin 5)) quadricPolynomial at hmem
  rw [Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ (by decide)
    quadricPolynomial_homogeneous, he, Scheme.basicOpen_zero] at hmem
  exact hmem

private noncomputable def quadricCoord (i : Fin (4 + 1)) : ComplexBase ⟶ quadricCone :=
  IsClosedImmersion.lift quadricIdeal.subschemeι (coordMor i) (by
    rw [quadricIdeal.ker_subschemeι, reducedImmersion_ker (coordMor i)
      ⟨Set.range (coordMor i), (coordMor i).isClosedMap.isClosed_range⟩ rfl]
    apply Scheme.IdealSheafData.vanishingIdeal_antimono
    rintro _ ⟨x, rfl⟩
    exact coordMor_mem_quadric i x)

private theorem quadricCoord_ι (i : Fin (4 + 1)) :
    quadricCoord i ≫ quadricIdeal.subschemeι = coordMor i :=
  IsClosedImmersion.lift_fac _ _ _

private theorem quadricCoord_base (i : Fin (4 + 1)) :
    quadricCoord i ≫ quadricBase = 𝟙 _ := by
  rw [← Category.assoc, quadricCoord_ι]
  exact coordMor_base i

private instance (i : Fin (4 + 1)) : IsClosedImmersion (quadricCoord i) :=
  isClosedImmersion_of_comp_eq_id _ _ (quadricCoord_base i)

private theorem quadricNonvertex_nonempty : (quadricNonvertex : Set quadricCone).Nonempty := by
  obtain ⟨c⟩ := (inferInstance : Nonempty ComplexBase)
  refine ⟨quadricCoord 0 c, ?_⟩
  change quadricIdeal.subschemeι (quadricCoord 0 c) ∈ (⨆ i : Fin 4,
    Proj.basicOpen (homogeneousSubmodule (Fin 5) ℂ) (X i.castSucc))
  rw [← Scheme.Hom.comp_apply, quadricCoord_ι]
  change (show Proj (grading (Fin 5)) from coordMor 0 c) ∈ _
  apply Opens.mem_iSup.mpr
  exact ⟨0, (coordMor_mem_basicOpen 0 (0 : Fin 4).castSucc c).2 rfl⟩

private theorem affine_origin_unique {σ : Type}
    (x : PrimeSpectrum (MvPolynomial σ ℂ)) (hx : ∀ j, X j ∈ x.asIdeal) :
    x.asIdeal = RingHom.ker (MvPolynomial.eval (fun _ => (0 : ℂ))) := by
  let q := Ideal.Quotient.mk x.asIdeal
  let e : MvPolynomial σ ℂ →+* ℂ := MvPolynomial.eval (fun _ => 0)
  have he : q = (q.comp C).comp e := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [e]
    · intro j
      change q (X j) = (q.comp C) (e (X j))
      rw [show e (X j) = 0 by simp [e], map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hx j)
  have hq : Function.Injective (q.comp C) := RingHom.injective _
  apply Ideal.ext
  intro p
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change q p = 0 ↔ e p = 0
  rw [he]
  exact map_eq_zero_iff _ hq

private noncomputable def vertexCoordinate : ComplexBase :=
  Classical.choice (inferInstance : Nonempty ComplexBase)

private noncomputable def quadricVertex : quadricCone := quadricCoord 4 vertexCoordinate

private theorem quadricVertex_range : Set.range (quadricCoord 4) = {quadricVertex} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    change quadricCoord 4 x = quadricCoord 4 vertexCoordinate
    rw [Subsingleton.elim x vertexCoordinate]
  · exact Set.singleton_subset_iff.mpr ⟨vertexCoordinate, rfl⟩

private theorem quadricCoord4_out : quadricVertex ∈ (quadricNonvertex : Set quadricCone)ᶜ := by
  intro h
  change quadricIdeal.subschemeι (quadricCoord 4 vertexCoordinate) ∈
    (⨆ i : Fin 4, Proj.basicOpen (grading (Fin 5)) (X i.castSucc)) at h
  rw [← Scheme.Hom.comp_apply, quadricCoord_ι] at h
  change (show Proj (grading (Fin 5)) from coordMor 4 vertexCoordinate) ∈ _ at h
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp h
  have he := (coordMor_mem_basicOpen 4 i.castSucc vertexCoordinate).1 hi
  have hv := congrArg Fin.val he
  simp at hv
  omega

private theorem quadricNonvertex_compl :
    (quadricNonvertex : Set quadricCone)ᶜ = {quadricVertex} := by
  classical
  let P := Proj (grading (Fin 5))
  let j : quadricCone ⟶ P := quadricIdeal.subschemeι
  have hcover : ⨆ i : Fin 5, Proj.basicOpen (grading (Fin 5)) (X i) = ⊤ :=
    Proj.iSup_basicOpen_eq_top' _ X (fun i => ⟨1, X_mem i⟩) (adjoin_gradeZero_X _)
  have hchart (z : quadricCone) (hz : z ∈ (quadricNonvertex : Set quadricCone)ᶜ) :
      ∃ x : PrimeSpectrum (MvPolynomial {i : Fin 5 // i ≠ (4 : Fin 5)} ℂ),
        chartι (4 : Fin 5) x = j z ∧ ∀ i, X i ∈ x.asIdeal := by
    have hne (i : Fin 4) : j z ∉ Proj.basicOpen (grading (Fin 5)) (X i.castSucc) :=
      fun hi => hz (Opens.mem_iSup.mpr ⟨i, hi⟩)
    have htop : j z ∈ (⨆ i : Fin 5, Proj.basicOpen (grading (Fin 5)) (X i)) := by
      rw [hcover]
      trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp htop
    have hi4 : i = 4 := by
      by_contra h
      have hlt : i.val < 4 := by
        by_contra! hh
        apply h
        apply Fin.ext
        omega
      exact hne (i.castLT hlt) hi
    subst i
    rw [← chartι_opensRange] at hi
    obtain ⟨x, hx⟩ := hi
    refine ⟨x, hx, ?_⟩
    intro k
    have hlt : k.1.val < 4 := by
      by_contra! hh
      apply k.2
      apply Fin.ext
      have := k.1.isLt
      omega
    have hh := hne (k.1.castLT hlt)
    change j z ∉ Proj.basicOpen (grading (Fin 5)) (X k.1) at hh
    rw [← hx] at hh
    change x ∉ chartι (4 : Fin 5) ⁻¹ᵁ Proj.basicOpen (grading (Fin 5)) (X k.1) at hh
    rw [chartι_preimage_basicOpen _ _ Nat.zero_lt_one (X_mem k.1)] at hh
    have hsubst : (@chartSubst (Fin 5) (fun a b => Classical.propDecidable (a = b)) 4 (X k.1)) = X k := by
      simp [chartSubst, k.2]
    change (x : PrimeSpectrum (MvPolynomial {i : Fin 5 // i ≠ 4} ℂ)) ∉
      PrimeSpectrum.basicOpen (@chartSubst (Fin 5) (fun a b => Classical.propDecidable (a = b)) 4 (X k.1)) at hh
    rw [hsubst] at hh
    change ¬ ¬ (X k ∈ x.asIdeal) at hh
    exact Classical.not_not.mp hh
  apply Set.Subset.antisymm
  · intro z hz
    obtain ⟨x, hx, h₀⟩ := hchart z hz
    obtain ⟨y, hy, h₁⟩ := hchart quadricVertex quadricCoord4_out
    have he : x = y := PrimeSpectrum.ext ((affine_origin_unique x h₀).trans
      (affine_origin_unique y h₁).symm)
    change z = quadricVertex
    haveI : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion quadricIdeal.subschemeι)
    exact j.injective (hx.symm.trans (congrArg (fun t => chartι (4 : Fin 5) t) he |>.trans hy))
  · exact Set.singleton_subset_iff.mpr quadricCoord4_out

private def vertexVars : Fin 4 ≃ {i : Fin 5 // i ≠ 4} where
  toFun i := ⟨i.castSucc, fun h => by
    have hh := congrArg Fin.val h
    have := i.isLt
    simp at hh
    omega⟩
  invFun i := i.1.castLT (by
    have := i.1.isLt
    by_contra! h
    apply i.2
    exact Fin.ext (by omega))
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def vertexPolyChart :
    Spec (CommRingCat.of FourVars) ⟶ Proj (grading (Fin 5)) :=
  Spec.map (CommRingCat.ofHom (renameEquiv ℂ vertexVars.symm).toRingHom) ≫ chartι (4 : Fin 5)

private instance : IsOpenImmersion vertexPolyChart := by
  unfold vertexPolyChart
  haveI : IsIso (CommRingCat.ofHom (renameEquiv ℂ vertexVars.symm).toRingHom) :=
    (renameEquiv ℂ vertexVars.symm).toRingEquiv.toCommRingCatIso.isIso_hom
  infer_instance

private noncomputable def vertexDehom (p : MvPolynomial (Fin 5) ℂ) :
    MvPolynomial {i : Fin 5 // i ≠ 4} ℂ :=
  @chartSubst (Fin 5) (fun a b => Classical.propDecidable (a = b)) 4 p

private noncomputable def vertexRename :
    MvPolynomial {i : Fin 5 // i ≠ 4} ℂ →+* FourVars :=
  (renameEquiv ℂ vertexVars.symm).toRingHom

private theorem vertexPolyChart_preimage (p : MvPolynomial (Fin 5) ℂ) {d : ℕ}
    (hd : 0 < d) (hp : p ∈ grading (Fin 5) d) :
    vertexPolyChart ⁻¹ᵁ Proj.basicOpen (grading (Fin 5)) p =
      PrimeSpectrum.basicOpen (vertexRename (vertexDehom p)) := by
  have hc : chartι (4 : Fin 5) ⁻¹ᵁ Proj.basicOpen (grading (Fin 5)) p =
      PrimeSpectrum.basicOpen (vertexDehom p) := chartι_preimage_basicOpen _ _ hd hp
  rw [vertexPolyChart, Scheme.Hom.comp_preimage, hc]
  exact PrimeSpectrum.comap_basicOpen vertexRename (vertexDehom p)

private noncomputable def vertexConeIncl :
    Spec (CommRingCat.of ConeRing) ⟶ Spec (CommRingCat.of FourVars) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {det})))

private instance : IsClosedImmersion vertexConeIncl := by
  unfold vertexConeIncl
  exact IsClosedImmersion.spec_of_quotient_mk (R := CommRingCat.of FourVars) (Ideal.span {det})

private theorem vertexConeIncl_range :
    Set.range vertexConeIncl = vertexPolyChart ⁻¹' (quadricLocus : Set (projectiveSpace 4)) := by
  classical
  change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span {det}))) = _
  rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
    PrimeSpectrum.zeroLocus_span, ← compl_compl (PrimeSpectrum.zeroLocus {det}),
    ← PrimeSpectrum.basicOpen_eq_zeroLocus_compl]
  let Q := Proj.basicOpen (grading (Fin 5)) quadricPolynomial
  have h : (quadricLocus : Set (projectiveSpace 4)) = (Q : Set (Proj (grading (Fin 5))))ᶜ := by
    change ProjectiveSpectrum.zeroLocus (grading (Fin 5)) {quadricPolynomial} =
      (ProjectiveSpectrum.basicOpen (grading (Fin 5)) quadricPolynomial : Set
        (ProjectiveSpectrum (grading (Fin 5))))ᶜ
    rw [ProjectiveSpectrum.basicOpen_eq_zeroLocus_compl, compl_compl]
  rw [h, Set.preimage_compl]
  congr 1
  have he : (PrimeSpectrum.basicOpen det : (Spec (CommRingCat.of FourVars)).Opens) =
      vertexPolyChart ⁻¹ᵁ Q := by
    unfold Q
    rw [vertexPolyChart_preimage _ (by decide : 0 < 2) quadricPolynomial_homogeneous]
    congr 1
    change det = (renameEquiv ℂ vertexVars.symm) (vertexDehom quadricPolynomial)
    rw [renameEquiv_apply]
    simp [vertexDehom, quadricPolynomial, det, chartSubst, vertexVars]
    rfl
  exact congrArg (fun V : (Spec (CommRingCat.of FourVars)).Opens => V.1) he

private theorem quadricVertex_chart :
    ∃ e : Spec (CommRingCat.of ConeRing) ⟶ quadricCone,
      IsOpenImmersion e ∧ e coneVertex = quadricVertex := by
  let c : Spec (CommRingCat.of FourVars) ⟶ projectiveSpace 4 := vertexPolyChart
  haveI : IsOpenImmersion c := inferInstanceAs (IsOpenImmersion vertexPolyChart)
  obtain ⟨f, hf⟩ := closedChart_pullback quadricLocus vertexConeIncl c
    (show Set.range vertexConeIncl = _ from vertexConeIncl_range)
  haveI ho : IsOpenImmersion f := MorphismProperty.of_isPullback hf ‹IsOpenImmersion c›
  refine ⟨f, ho, ?_⟩
  apply quadricNonvertex_compl.subset
  intro h
  let x : Spec (CommRingCat.of ConeRing) := coneVertex
  have he : c (vertexConeIncl x) = quadricIdeal.subschemeι (f x) :=
    congrArg (fun k : Spec (CommRingCat.of ConeRing) ⟶ projectiveSpace 4 => k x) hf.w
  let Q : (projectiveSpace 4).Opens := ⨆ i : Fin 4, Proj.basicOpen (grading (Fin 5)) (X i.castSucc)
  change quadricIdeal.subschemeι (f x) ∈ Q at h
  rw [← he] at h
  let y : Proj (grading (Fin 5)) := c (vertexConeIncl x)
  have hd : y ∈ (⨆ i : Fin 4, Proj.basicOpen (grading (Fin 5)) (X i.castSucc)) := h
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hd
  change (vertexConeIncl x : PrimeSpectrum FourVars) ∈
    vertexPolyChart ⁻¹ᵁ Proj.basicOpen (grading (Fin 5)) (X i.castSucc) at hi
  rw [vertexPolyChart_preimage _ Nat.zero_lt_one (X_mem _)] at hi
  classical
  have hsubst : vertexRename (vertexDehom (X i.castSucc)) = X i := by
    have hne : i.castSucc ≠ (4 : Fin 5) := (vertexVars i).2
    change (renameEquiv ℂ vertexVars.symm) (vertexDehom (X i.castSucc)) = _
    rw [renameEquiv_apply]
    simpa [vertexDehom, chartSubst, hne, vertexVars] using
      congrArg (fun j : Fin 4 => (X j : FourVars)) (vertexVars.symm_apply_apply i)
  rw [hsubst] at hi
  exact hi (by
    change retain 0 (X i) = 0
    rw [retain_X, if_neg (by omega)])

private theorem quadricVertex_coheight : Order.coheight quadricVertex = 3 := by
  obtain ⟨e, he, hv⟩ := quadricVertex_chart
  letI := he
  rw [← hv]
  let x : Spec (CommRingCat.of ConeRing) := coneVertex
  change Order.coheight (e x) = 3
  exact (coheight_eq_of_isOpenImmersion (x := x) e).trans
    ((idealHeight_eq_coheight _ x).symm.trans coneVertex_height)
private theorem quadricPolynomial_prime : Prime quadricPolynomial := by
  apply Irreducible.prime
  let e := finSuccEquiv ℂ 4
  apply (MulEquiv.irreducible_iff e.toRingEquiv.toMulEquiv).1
  have he : e quadricPolynomial = Polynomial.C (X (2 : Fin 4)) * Polynomial.X +
      Polynomial.C (-(X (0 : Fin 4) * X (1 : Fin 4))) := by
    have h₁ : (1 : Fin 5) = (0 : Fin 4).succ := rfl
    have h₂ : (2 : Fin 5) = (1 : Fin 4).succ := rfl
    have h₃ : (3 : Fin 5) = (2 : Fin 4).succ := rfl
    unfold e quadricPolynomial
    rw [h₁, h₂, h₃, map_sub, map_mul, map_mul, finSuccEquiv_X_zero,
      finSuccEquiv_X_succ, finSuccEquiv_X_succ, finSuccEquiv_X_succ,
      mul_comm Polynomial.X, ← map_mul, map_neg, sub_eq_add_neg]
  change Irreducible (e quadricPolynomial)
  rw [he]
  apply Polynomial.irreducible_C_mul_X_add_C (X_ne_zero _)
  apply (X_prime (R := ℂ) (i := (2 : Fin 4))).irreducible.isRelPrime_iff_not_dvd.mpr
  intro h
  rw [dvd_neg] at h
  exact ((X_prime (R := ℂ) (i := (2 : Fin 4))).dvd_mul.mp h).elim
    (variable_not_dvd_variable (by decide)) (variable_not_dvd_variable (by decide))

private theorem quadricCone_integral : IsIntegral quadricCone := by
  let J : HomogeneousIdeal (grading (Fin 5)) :=
    ⟨Ideal.span {quadricPolynomial}, Ideal.homogeneous_span _ _ (by
      intro q hq
      have : q = quadricPolynomial := hq
      exact this ▸ ⟨2, quadricPolynomial_homogeneous⟩)⟩
  have hP : J.toIdeal.IsPrime :=
    (Ideal.span_singleton_prime quadricPolynomial_prime.ne_zero).2 quadricPolynomial_prime
  let z : ProjectiveSpectrum (grading (Fin 5)) := coordMor 4 vertexCoordinate
  have hz : J ≤ z.asHomogeneousIdeal := by
    change Ideal.span {quadricPolynomial} ≤ z.asHomogeneousIdeal.toIdeal
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    have h := coordMor_mem_quadric 4 vertexCoordinate
    change z ∈ ProjectiveSpectrum.zeroLocus _ {quadricPolynomial} at h
    simpa [ProjectiveSpectrum.mem_zeroLocus] using h
  let p : ProjectiveSpectrum (grading (Fin 5)) :=
    ⟨J, hP, fun h => z.not_irrelevant_le (h.trans hz)⟩
  have hclose : closure ({p} : Set (ProjectiveSpectrum (grading (Fin 5)))) =
      ProjectiveSpectrum.zeroLocus _ {quadricPolynomial} := by
    ext y
    rw [← ProjectiveSpectrum.le_iff_mem_closure, ProjectiveSpectrum.mem_zeroLocus,
      Set.singleton_subset_iff]
    exact Ideal.span_singleton_le_iff_mem _
  let j := quadricIdeal.subschemeι
  have hj : Set.range j = (quadricLocus : Set (projectiveSpace 4)) := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  let p' : projectiveSpace 4 := p
  have hp' : p' ∈ Set.range j := by
    rw [hj]
    change p ∈ ProjectiveSpectrum.zeroLocus _ {quadricPolynomial}
    rw [← hclose]
    exact subset_closure (Set.mem_singleton _)
  obtain ⟨g, hg⟩ := hp'
  have htop : closure ({g} : Set quadricCone) = Set.univ := by
    rw [j.isClosedEmbedding.isInducing.closure_eq_preimage_closure_image, Set.image_singleton, hg]
    have hc : closure ({p'} : Set (projectiveSpace 4)) = (quadricLocus : Set (projectiveSpace 4)) := hclose
    rw [hc, ← hj, Set.preimage_range]
  haveI : IrreducibleSpace quadricCone := (irreducibleSpace_def _).mpr (by
    change IsIrreducible (Set.univ : Set quadricCone)
    rw [← htop]
    exact isIrreducible_singleton.closure)
  haveI : IsReduced quadricCone := vanishingSubscheme_reduced _
  exact isIntegral_of_irreducibleSpace_of_isReduced _

private noncomputable abbrev coneMk : FourVars →+* ConeRing := Ideal.Quotient.mk _

private noncomputable abbrev coneVar (i : Fin 4) : ConeRing := coneMk (X i)

private theorem coneVar0_ne_zero : coneVar 0 ≠ 0 := by
  intro h
  have hh := congrArg (coneRetain 2 (by decide)) h
  change retain 2 (X 0) = coneRetain 2 (by decide) 0 at hh
  rw [map_zero, retain_X, if_pos (by decide)] at hh
  exact X_ne_zero _ hh

private theorem coneVar_mul : coneVar 0 * coneVar 3 = coneVar 1 * coneVar 2 := by
  apply sub_eq_zero.mp
  rw [← map_mul, ← map_mul, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self det)

private noncomputable def killA : FourVars →ₐ[ℂ] FourVars :=
  aeval fun i => if i = 0 then 0 else X i

private theorem coneVar0_radical : (Ideal.span {coneVar 0}).IsRadical := by
  let I : Ideal FourVars := Ideal.span {X (0 : Fin 4)}
  let J : Ideal FourVars := Ideal.span {det}
  let K : Ideal FourVars := Ideal.span {X (1 : Fin 4) * X 2}
  have hK : K.IsRadical := by
    apply isRadical_iff_span_singleton.mp
    apply (isRadical_iff_squarefree_of_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _))).mpr
    apply squarefree_mul_iff.mpr
    have h₁ := (X_prime (R := ℂ) (i := (1 : Fin 4))).irreducible
    have h₂ := (X_prime (R := ℂ) (i := (2 : Fin 4))).irreducible
    exact ⟨h₁.isRelPrime_iff_not_dvd.mpr (variable_not_dvd_variable (by decide)),
      h₁.squarefree, h₂.squarefree⟩
  have hi : I ≤ Ideal.comap killA K := by
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    change killA (X 0) ∈ K
    simp [killA]
  have hj : J ≤ Ideal.comap killA K := by
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    change killA det ∈ K
    rw [show killA det = -(X (1 : Fin 4) * X 2) by simp [killA, det]]
    exact K.neg_mem (Ideal.mem_span_singleton_self _)
  have hk : K ≤ I ⊔ J := by
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    have hx : (X (0 : Fin 4) * X 3 : FourVars) ∈ I ⊔ J :=
      Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
    have hd : det ∈ I ⊔ J := Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    have he := (I ⊔ J).sub_mem hx hd
    simpa [det] using he
  have heq : (Ideal.Quotient.mk I).comp killA.toRingHom = Ideal.Quotient.mk I := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [killA]
    · intro i
      change (Ideal.Quotient.mk I) (killA (X i)) = Ideal.Quotient.mk I (X i)
      by_cases h : i = 0
      · subst i
        simp only [killA, aeval_X, if_pos rfl, map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)).symm
      · simp [killA, h]
  have hmap : Ideal.map coneMk I = Ideal.span {coneVar 0} := by
    rw [Ideal.map_span, Set.image_singleton]
  have hcomap : Ideal.comap coneMk (Ideal.span {coneVar 0}) = I ⊔ J := by
    rw [← hmap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
    congr 1
    exact Ideal.mk_ker
  apply Ideal.radical_eq_iff.mp
  apply le_antisymm ?_ Ideal.le_radical
  intro b hb
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hb
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_pow] at hn
  have hp : p ^ n ∈ I ⊔ J := by
    rw [← hcomap]
    exact hn
  have hp' : (killA p) ^ n ∈ K := by
    rw [← map_pow]
    exact (sup_le hi hj) hp
  have hm : killA p ∈ I ⊔ J := hk ((Ideal.radical_eq_iff.mpr hK).le
    (Ideal.mem_radical_iff.mpr ⟨n, hp'⟩))
  have hd : p - killA p ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, sub_eq_zero]
    exact (DFunLike.congr_fun heq p).symm
  change p ∈ Ideal.comap coneMk (Ideal.span {coneVar 0})
  rw [hcomap]
  simpa using (I ⊔ J).add_mem (Ideal.mem_sup_left (T := J) hd) hm

private noncomputable abbrev coneAway := Localization.Away (coneVar 0)
private noncomputable abbrev polyAway := Localization.Away (X (0 : Fin 3) : ThreeVars)

private noncomputable def coneAwayFromPolys : ThreeVars →ₐ[ℂ] coneAway :=
  aeval fun i => algebraMap ConeRing coneAway (coneVar i.castSucc)

private theorem coneAwayFromPolys_unit : IsUnit (coneAwayFromPolys (X 0)) := by
  rw [coneAwayFromPolys, aeval_X]
  exact IsLocalization.Away.algebraMap_isUnit (coneVar 0)

private noncomputable def coneAwayFrom : polyAway →+* coneAway :=
  IsLocalization.Away.lift _ coneAwayFromPolys_unit

private noncomputable def coneAwayPolys : FourVars →ₐ[ℂ] polyAway :=
  aeval (Fin.lastCases
    ((algebraMap ThreeVars polyAway (X 1) * algebraMap ThreeVars polyAway (X 2)) *
      IsLocalization.Away.invSelf (X (0 : Fin 3) : ThreeVars))
    (fun i => algebraMap ThreeVars polyAway (X i)))

private theorem coneAwayPolys_det : coneAwayPolys det = 0 := by
  simp only [coneAwayPolys, det, map_sub, map_mul, aeval_X]
  change algebraMap ThreeVars polyAway (X 0) *
    ((algebraMap ThreeVars polyAway (X 1) * algebraMap ThreeVars polyAway (X 2)) *
      IsLocalization.Away.invSelf (X (0 : Fin 3) : ThreeVars)) -
    algebraMap ThreeVars polyAway (X 1) * algebraMap ThreeVars polyAway (X 2) = 0
  rw [mul_left_comm, IsLocalization.Away.mul_invSelf, mul_one, sub_self]

private noncomputable def coneAwayToPolys : ConeRing →ₐ[ℂ] polyAway :=
  Ideal.Quotient.liftₐ _ coneAwayPolys
    (fun p hp => ((Ideal.span_singleton_le_iff_mem (RingHom.ker coneAwayPolys.toRingHom)).mpr
      coneAwayPolys_det) hp)

private theorem coneAwayToPolys_unit : IsUnit (coneAwayToPolys (coneVar 0)) := by
  change IsUnit (coneAwayPolys (X 0))
  rw [coneAwayPolys, aeval_X]
  exact IsLocalization.Away.algebraMap_isUnit (X (0 : Fin 3) : ThreeVars)

private noncomputable def coneAwayTo : coneAway →+* polyAway :=
  IsLocalization.Away.lift _ coneAwayToPolys_unit

private theorem coneAwayFrom_map (p : ThreeVars) :
    coneAwayFrom (algebraMap ThreeVars polyAway p) = coneAwayFromPolys p :=
  IsLocalization.Away.lift_eq _ coneAwayFromPolys_unit p

private theorem coneAwayTo_map (p : ConeRing) :
    coneAwayTo (algebraMap ConeRing coneAway p) = coneAwayToPolys p :=
  IsLocalization.Away.lift_eq _ coneAwayToPolys_unit p

private theorem coneAwayFrom_inv :
    coneAwayFrom (IsLocalization.Away.invSelf (X (0 : Fin 3) : ThreeVars)) =
      IsLocalization.Away.invSelf (coneVar 0) := by
  apply (IsLocalization.Away.algebraMap_isUnit (S := coneAway) (coneVar 0)).mul_left_cancel
  have h := congrArg coneAwayFrom
    (IsLocalization.Away.mul_invSelf (S := polyAway) (X (0 : Fin 3) : ThreeVars))
  rw [map_mul, map_one, coneAwayFrom_map] at h
  rw [IsLocalization.Away.mul_invSelf]
  simpa only [coneAwayFromPolys, aeval_X, show (0 : Fin 3).castSucc = (0 : Fin 4) from rfl] using h

private theorem coneAwayToFrom : coneAwayTo.comp coneAwayFrom = RingHom.id polyAway := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (X (0 : Fin 3) : ThreeVars))
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, RingHom.id_apply, coneAwayFrom_map]
    change coneAwayTo (coneAwayFromPolys (algebraMap ℂ ThreeVars c)) =
      algebraMap ThreeVars polyAway (algebraMap ℂ ThreeVars c)
    rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply ℂ ThreeVars polyAway,
      IsScalarTower.algebraMap_apply ℂ ConeRing coneAway, coneAwayTo_map, AlgHom.commutes]
  · intro i
    simp only [RingHom.comp_apply, RingHom.id_apply, coneAwayFrom_map, coneAwayFromPolys,
      aeval_X, coneAwayTo_map]
    change coneAwayPolys (X i.castSucc) = _
    simp [coneAwayPolys]

set_option maxHeartbeats 800000 in
private theorem coneAwayFromTo : coneAwayFrom.comp coneAwayTo = RingHom.id coneAway := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (coneVar 0))
  suffices h : ((coneAwayFrom.comp coneAwayTo).comp (algebraMap ConeRing coneAway)).comp coneMk =
      ((RingHom.id coneAway).comp (algebraMap ConeRing coneAway)).comp coneMk by
    exact RingHom.ext fun p => by
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective p
      exact DFunLike.congr_fun h q
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, RingHom.id_apply, coneAwayTo_map]
    change coneAwayFrom (coneAwayPolys (C c)) = _
    rw [show C c = algebraMap ℂ FourVars c from rfl, AlgHom.commutes,
      IsScalarTower.algebraMap_apply ℂ ThreeVars polyAway, coneAwayFrom_map, AlgHom.commutes]
    exact IsScalarTower.algebraMap_apply ℂ ConeRing coneAway c
  · intro i
    simp only [RingHom.comp_apply, RingHom.id_apply, coneAwayTo_map]
    change coneAwayFrom (coneAwayPolys (X i)) = _
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [coneAwayPolys, aeval_X, Fin.lastCases_last, map_mul, coneAwayFrom_inv, map_mul,
        coneAwayFrom_map, coneAwayFrom_map]
      simp only [coneAwayFromPolys, aeval_X]
      change (algebraMap ConeRing coneAway (coneVar 1) *
        algebraMap ConeRing coneAway (coneVar 2)) *
        IsLocalization.Away.invSelf (coneVar 0) = algebraMap ConeRing coneAway (coneVar 3)
      rw [← map_mul, ← coneVar_mul, map_mul, mul_right_comm,
        IsLocalization.Away.mul_invSelf, one_mul]
    · rw [coneAwayPolys, aeval_X, Fin.lastCases_castSucc, coneAwayFrom_map]
      simp [coneAwayFromPolys]

private noncomputable def coneAwayEquiv : coneAway ≃+* polyAway :=
  RingEquiv.ofRingHom coneAwayTo coneAwayFrom coneAwayToFrom coneAwayFromTo

private theorem coneRingNormal : IsIntegrallyClosed ConeRing := by
  haveI : IsIntegrallyClosed polyAway := isIntegrallyClosed_of_isLocalization polyAway (Submonoid.powers (X (0 : Fin 3) : ThreeVars)) (by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero _ (X_ne_zero _)))
  haveI : IsIntegrallyClosed coneAway := IsIntegrallyClosed.of_equiv coneAwayEquiv.symm
  exact normal_of_away_radical (coneVar 0) coneVar0_ne_zero coneVar0_radical

private noncomputable def hypersurfaceLocus (r : ℕ) (p : MvPolynomial (Fin (r+1)) ℂ) :
    Closeds (projectiveSpace r) :=
  ⟨ProjectiveSpectrum.zeroLocus _ {p}, ProjectiveSpectrum.isClosed_zeroLocus _ _⟩

private noncomputable def projectiveBasicOpen {r : ℕ} (p : MvPolynomial (Fin (r+1)) ℂ) :
    (projectiveSpace r).Opens := Proj.basicOpen (grading _) p

private theorem hypersurfaceLocus_compl {r : ℕ} (p : MvPolynomial (Fin (r+1)) ℂ) :
    (hypersurfaceLocus r p : Set (projectiveSpace r))ᶜ =
      (projectiveBasicOpen p : Set (projectiveSpace r)) := by
  change (ProjectiveSpectrum.zeroLocus (grading (Fin (r + 1))) {p})ᶜ =
    (ProjectiveSpectrum.basicOpen (grading (Fin (r + 1))) p : Set (ProjectiveSpectrum (grading (Fin (r + 1)))))
  exact (ProjectiveSpectrum.basicOpen_eq_zeroLocus_compl _ _).symm

private noncomputable def projectiveChart {r : ℕ} (i : Fin (r+1)) :
    Spec (CommRingCat.of (MvPolynomial {k : Fin (r+1) // k ≠ i} ℂ)) ⟶ projectiveSpace r :=
  chartι i

private instance {r : ℕ} (i : Fin (r+1)) : IsOpenImmersion (projectiveChart i) :=
  inferInstanceAs (IsOpenImmersion (chartι i))

private theorem projectiveChart_opensRange {r : ℕ} (i : Fin (r+1)) :
    (projectiveChart i).opensRange = projectiveBasicOpen (X i) := chartι_opensRange i

private noncomputable def projectiveChartPoly {r : ℕ} (i : Fin (r+1))
    (p : MvPolynomial (Fin (r+1)) ℂ) : MvPolynomial {k : Fin (r+1) // k ≠ i} ℂ :=
  @chartSubst (Fin (r+1)) (fun a b => Classical.propDecidable (a = b)) i p

private theorem projectiveChart_preimage {r : ℕ} (i : Fin (r+1))
    (p : MvPolynomial (Fin (r+1)) ℂ) {d : ℕ} (hd : 0 < d) (hp : p ∈ grading _ d) :
    projectiveChart i ⁻¹ᵁ projectiveBasicOpen p = PrimeSpectrum.basicOpen (projectiveChartPoly i p) :=
  chartι_preimage_basicOpen i p hd hp

private noncomputable def hypersurfaceChartIncl {r : ℕ} (i : Fin (r+1))
    (p : MvPolynomial (Fin (r+1)) ℂ) :
    Spec (CommRingCat.of (_ ⧸ Ideal.span {projectiveChartPoly i p})) ⟶
      Spec (CommRingCat.of (MvPolynomial {k : Fin (r+1) // k ≠ i} ℂ)) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {projectiveChartPoly i p})))

private instance {r : ℕ} (i : Fin (r+1)) (p : MvPolynomial (Fin (r+1)) ℂ) :
    IsClosedImmersion (hypersurfaceChartIncl i p) :=
  IsClosedImmersion.spec_of_quotient_mk (R := CommRingCat.of _) _

private theorem hypersurfaceChart_range {r : ℕ} (i : Fin (r+1)) (p : MvPolynomial (Fin (r+1)) ℂ)
    {d : ℕ} (hd : 0 < d) (hp : p ∈ grading _ d) :
    Set.range (hypersurfaceChartIncl i p) = projectiveChart i ⁻¹' (hypersurfaceLocus r p : Set _) := by
  change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span {projectiveChartPoly i p}))) = _
  rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
    PrimeSpectrum.zeroLocus_span]
  have he := congrArg (fun V : (Spec (CommRingCat.of (MvPolynomial {k : Fin (r+1) // k ≠ i} ℂ))).Opens =>
    V.1) (projectiveChart_preimage i p hd hp)
  change projectiveChart i ⁻¹' (projectiveBasicOpen p : Set (projectiveSpace r)) =
    (PrimeSpectrum.basicOpen (projectiveChartPoly i p)).1 at he
  rw [← hypersurfaceLocus_compl, Set.preimage_compl] at he
  change (projectiveChart i ⁻¹' (hypersurfaceLocus r p : Set (projectiveSpace r)))ᶜ =
    (PrimeSpectrum.basicOpen (projectiveChartPoly i p) : Set (PrimeSpectrum (MvPolynomial {k : Fin (r+1) // k ≠ i} ℂ))) at he
  rw [PrimeSpectrum.basicOpen_eq_zeroLocus_compl] at he
  exact compl_injective he.symm

private theorem hypersurfaceChart {r : ℕ} (i : Fin (r+1)) (p : MvPolynomial (Fin (r+1)) ℂ)
    {d : ℕ} (hd : 0 < d) (hp : p ∈ grading _ d)
    [IsDomain (MvPolynomial {k : Fin (r+1) // k ≠ i} ℂ ⧸ Ideal.span {projectiveChartPoly i p})] :
    ∃ f : Spec (CommRingCat.of (_ ⧸ Ideal.span {projectiveChartPoly i p})) ⟶
        (Scheme.IdealSheafData.vanishingIdeal (hypersurfaceLocus r p)).subscheme,
      IsPullback (hypersurfaceChartIncl i p) f (projectiveChart i)
        (Scheme.IdealSheafData.vanishingIdeal (hypersurfaceLocus r p)).subschemeι :=
  closedChart_pullback _ _ _ (hypersurfaceChart_range i p hd hp)

private noncomputable def eraseVarEquiv {σ : Type} (a : σ)
    (p : MvPolynomial {k : σ // k ≠ a} ℂ) :
    (MvPolynomial σ ℂ ⧸ Ideal.span {X a - rename Subtype.val p}) ≃ₐ[ℂ]
      MvPolynomial {k : σ // k ≠ a} ℂ := by
  classical
  let I : Ideal (MvPolynomial σ ℂ) := Ideal.span {X a - rename Subtype.val p}
  let e : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial {k : σ // k ≠ a} ℂ :=
    aeval (fun k => if h : k = a then p else X ⟨k, h⟩)
  have he : e.comp (rename Subtype.val) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro k
    simp [e, k.2]
  have hg : I ≤ RingHom.ker e.toRingHom := by
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    have h := DFunLike.congr_fun he p
    change e (rename Subtype.val p) = p at h
    change e (X a - rename Subtype.val p) = 0
    rw [map_sub, h, show e (X a) = p by simp [e], sub_self]
  let f := Ideal.Quotient.liftₐ I e (fun _ h => hg h)
  let g : MvPolynomial {k : σ // k ≠ a} ℂ →ₐ[ℂ] (MvPolynomial σ ℂ ⧸ I) :=
    (Ideal.Quotient.mkₐ ℂ I).comp (rename Subtype.val)
  have hfg : f.comp g = AlgHom.id ℂ _ := he
  have hgf : g.comp f = AlgHom.id ℂ _ := by
    have h : (g.comp f).comp (Ideal.Quotient.mkₐ ℂ I) = Ideal.Quotient.mkₐ ℂ I := by
      apply MvPolynomial.algHom_ext
      intro k
      change Ideal.Quotient.mk I (rename Subtype.val (e (X k))) = Ideal.Quotient.mk I (X k)
      by_cases hk : k = a
      · subst k
        rw [show e (X a) = p by simp [e], ← sub_eq_zero, ← map_sub, ← neg_sub, map_neg, neg_eq_zero]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      · simp [e, hk]
    apply AlgHom.ext
    intro q
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact DFunLike.congr_fun h q
  exact AlgEquiv.ofAlgHom f g hfg hgf

private noncomputable def eliminateCoordinate {σ : Type} (a b c : σ)
    (hb : b ≠ a) (hc : c ≠ a) :
    (MvPolynomial σ ℂ ⧸ Ideal.span {(X a - X b * X c : MvPolynomial σ ℂ)}) ≃ₐ[ℂ]
      MvPolynomial {k : σ // k ≠ a} ℂ := by
  have h : (X b * X c : MvPolynomial σ ℂ) =
      rename Subtype.val (X (⟨b, hb⟩ : {k // k ≠ a}) * X ⟨c, hc⟩ : MvPolynomial {k : σ // k ≠ a} ℂ) := by simp
  rw [h]
  exact eraseVarEquiv _ _

private theorem regularQuadricEquation (i : Fin 4) :
    ∃ (a b c : {k : Fin 5 // k ≠ i.castSucc}), b ≠ a ∧ c ≠ a ∧
      (projectiveChartPoly i.castSucc quadricPolynomial = X a - X b * X c ∨
        projectiveChartPoly i.castSucc quadricPolynomial = -(X a - X b * X c)) := by
  fin_cases i
  · refine ⟨⟨3, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩,
      by decide, by decide, Or.inl ?_⟩
    simp [projectiveChartPoly, quadricPolynomial, chartSubst]
  · refine ⟨⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩,
      by decide, by decide, Or.inr ?_⟩
    simp [projectiveChartPoly, quadricPolynomial, chartSubst, neg_sub]
  · refine ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩,
      by decide, by decide, Or.inr ?_⟩
    simp [projectiveChartPoly, quadricPolynomial, chartSubst, neg_sub]
  · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩,
      by decide, by decide, Or.inl ?_⟩
    simp [projectiveChartPoly, quadricPolynomial, chartSubst]

private theorem normalAt_nonvertex (z : quadricCone) (hz : z ∈ quadricNonvertex) :
    IsIntegrallyClosed (quadricCone.presheaf.stalk z) := by
  let P := projectiveSpace 4
  let j : quadricCone ⟶ P := quadricIdeal.subschemeι
  let z' : Proj (grading (Fin 5)) := j z
  have hz' : z' ∈ ⨆ i : Fin 4, Proj.basicOpen (grading (Fin 5)) (X i.castSucc) := hz
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hz'
  let A := MvPolynomial {k : Fin 5 // k ≠ i.castSucc} ℂ
  let I : Ideal A := Ideal.span {projectiveChartPoly i.castSucc quadricPolynomial}
  obtain ⟨a, b, c, hb, hc, h | h⟩ := regularQuadricEquation i
  all_goals
    have hI : I = Ideal.span {X a - X b * X c} := by
      change Ideal.span {projectiveChartPoly i.castSucc quadricPolynomial} = _
      rw [h]
      try rw [Ideal.span_singleton_neg]
    let e : (A ⧸ I) ≃ₐ[ℂ] MvPolynomial {k : {k : Fin 5 // k ≠ i.castSucc} // k ≠ a} ℂ := by
      rw [hI]
      exact eliminateCoordinate a b c hb hc
    letI : IsDomain (A ⧸ I) := e.toRingEquiv.toMulEquiv.isDomain _
    letI : IsIntegrallyClosed (A ⧸ I) := IsIntegrallyClosed.of_equiv e.symm.toRingEquiv
    obtain ⟨g, hg⟩ := hypersurfaceChart i.castSucc quadricPolynomial (by decide)
      quadricPolynomial_homogeneous
    letI : IsOpenImmersion g := MorphismProperty.of_isPullback hg inferInstance
    have hrg : Set.range g = j ⁻¹' (Set.range (projectiveChart i.castSucc)) := by
      rw [← hg.isoPullback_hom_snd]
      exact (hg.isoPullback.hom.homeomorph.surjective.range_comp
        ((pullback.snd (projectiveChart i.castSucc) j : _ → quadricCone))).trans
          (Scheme.Pullback.range_snd _ _)
    have hm : z ∈ Set.range g := by
      rw [hrg]
      change j z ∈ (projectiveChart i.castSucc).opensRange
      rw [projectiveChart_opensRange]
      exact hi
    obtain ⟨x, rfl⟩ := hm
    exact integrallyClosed_stalk_of_affine_chart g x

private theorem quadricCone_normal (z : quadricCone) :
    IsIntegrallyClosed (quadricCone.presheaf.stalk z) := by
  by_cases hz : z ∈ quadricNonvertex
  · exact normalAt_nonvertex z hz
  · have he : z = quadricVertex := quadricNonvertex_compl.subset hz
    subst z
    obtain ⟨e, he, hv⟩ := quadricVertex_chart
    letI := he
    letI : IsIntegrallyClosed ConeRing := coneRingNormal
    rw [← hv]
    exact integrallyClosed_stalk_of_affine_chart e coneVertex

open TopologicalSpace

private abbrev ScrollCols := Option (Fin 2 × Fin 2)
private abbrev ScrollIdx := Fin 2 × ScrollCols
private abbrev ScrollPoly := MvPolynomial ScrollIdx ℂ

private noncomputable def scrollMinor (a b : ScrollCols) : ScrollPoly :=
  X (0, a) * X (1, b) - X (1, a) * X (0, b)

private noncomputable def scrollLinear (k : Fin 2) : ScrollPoly :=
  X (0, some (k, 1)) - X (1, some (k, 0))

private theorem scrollMinor_homogeneous (a b : ScrollCols) :
    scrollMinor a b ∈ grading ScrollIdx 2 :=
  (isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _) |>.sub
    ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _))

private theorem scrollLinear_homogeneous (k : Fin 2) :
    scrollLinear k ∈ grading ScrollIdx 1 :=
  (isHomogeneous_X ℂ _).sub (isHomogeneous_X ℂ _)

private noncomputable def scrollLocus : Closeds ↥(Proj (grading ScrollIdx)) :=
  ⟨ProjectiveSpectrum.zeroLocus _ (Set.range (Function.uncurry scrollMinor) ∪ Set.range scrollLinear),
    ProjectiveSpectrum.isClosed_zeroLocus _ _⟩

private def scrollPivot (i : Fin 2) (j : Option (Fin 2)) : ScrollIdx :=
  (i, j.map (fun k => (k, i)))

private theorem scrollPivot_cover (x : Proj (grading ScrollIdx)) (hx : x ∈ scrollLocus) :
    ∃ (i : Fin 2) (j : Option (Fin 2)),
      x ∈ Proj.basicOpen (grading ScrollIdx) (X (scrollPivot i j)) := by
  classical
  have h := Proj.iSup_basicOpen_eq_top' (grading ScrollIdx) X
    (fun a => ⟨1, X_mem a⟩) (adjoin_gradeZero_X _)
  obtain ⟨⟨i, j⟩, hP⟩ := Opens.mem_iSup.mp (h.ge (show x ∈ ⊤ from trivial))
  simp only [Proj.mem_basicOpen] at hP
  by_cases hj : ∃ i j, X (scrollPivot i j) ∉ x.asHomogeneousIdeal
  · simpa only [Proj.mem_basicOpen] using hj
  push_neg at hj
  exfalso
  cases j with
  | none => exact hP (hj i none)
  | some j =>
    obtain ⟨k, l⟩ := j
    have hL : scrollLinear k ∈ x.asHomogeneousIdeal := hx (Or.inr ⟨k, rfl⟩)
    have hM : scrollMinor (some (k, 0)) (some (k, 1)) ∈ x.asHomogeneousIdeal :=
      hx (Or.inl ⟨(some (k, 0), some (k, 1)), rfl⟩)
    have hdiag : X (0, some (k, 0)) * X (1, some (k, 1)) ∈ x.asHomogeneousIdeal.toIdeal :=
      Ideal.mul_mem_right _ _ (hj 0 (some k))
    have hcross : X (1, some (k, 0)) * X (0, some (k, 1)) ∈ x.asHomogeneousIdeal.toIdeal :=
      by
        have h' := x.asHomogeneousIdeal.toIdeal.sub_mem hdiag hM
        simpa only [scrollMinor, sub_sub_cancel] using h' 
    have h1 : X (1, some (k, 0)) ∈ x.asHomogeneousIdeal ∨ X (0, some (k, 1)) ∈ x.asHomogeneousIdeal :=
      x.isPrime.mem_or_mem hcross
    have h₀ : X (0, some (k, 1)) ∈ x.asHomogeneousIdeal := h1.elim
      (fun hh => by
        have h' := x.asHomogeneousIdeal.toIdeal.add_mem hL hh
        change X (0, some (k, 1)) ∈ x.asHomogeneousIdeal.toIdeal
        simpa only [scrollLinear, sub_add_cancel] using h') id
    have h₁ : X (1, some (k, 0)) ∈ x.asHomogeneousIdeal := by
      have h' := x.asHomogeneousIdeal.toIdeal.sub_mem h₀ hL
      change X (1, some (k, 0)) ∈ x.asHomogeneousIdeal.toIdeal
      simpa only [scrollLinear, sub_sub_cancel] using h'
    fin_cases i <;> fin_cases l
    · exact hP (hj 0 (some k))
    · exact hP h₀
    · exact hP h₁
    · exact hP (hj 1 (some k))

private def scrollOpp (i : Fin 2) : Fin 2 := 1 - i

private theorem scrollOpp_ne (i : Fin 2) : scrollOpp i ≠ i := by
  fin_cases i <;> decide

private abbrev ScrollChartVars (j : Option (Fin 2)) := Option {k : Option (Fin 2) // k ≠ j}

private noncomputable def scrollParameter (j : Option (Fin 2)) (k : Option (Fin 2)) :
    MvPolynomial (ScrollChartVars j) ℂ :=
  if h : k = j then 1 else X (some ⟨k, h⟩)

/-- The coordinates of the chart of the scroll with row i and pivot j. -/
private noncomputable def scrollParam (i : Fin 2) (j : Option (Fin 2)) :
    ScrollPoly →ₐ[ℂ] MvPolynomial (ScrollChartVars j) ℂ :=
  aeval fun (r, col) =>
    let t : MvPolynomial (ScrollChartVars j) ℂ := X none
    let row := if r = i then 1 else t
    match col with
    | none => row * scrollParameter j none
    | some (k, l) => row * ((if l = i then 1 else t) * scrollParameter j (some k))

private theorem scrollParam_pivot (i : Fin 2) (j : Option (Fin 2)) :
    scrollParam i j (X (scrollPivot i j)) = 1 := by
  cases j <;> simp [scrollParam, scrollPivot, scrollParameter]

private theorem scrollParam_minor (i : Fin 2) (j : Option (Fin 2)) (a b : ScrollCols) :
    scrollParam i j (scrollMinor a b) = 0 := by
  let t : MvPolynomial (ScrollChartVars j) ℂ := X none
  let q : ScrollCols → MvPolynomial (ScrollChartVars j) ℂ :=
    fun col => match col with
    | none => scrollParameter j none
    | some (k, l) => (if l = i then 1 else t) * scrollParameter j (some k)
  have H (r : Fin 2) (c : ScrollCols) :
      scrollParam i j (X (r, c)) = (if r = i then 1 else t) * q c := by
    cases c <;> simp [scrollParam, t, q]
  simp only [scrollMinor, map_sub, map_mul, H]
  ring

private theorem scrollParam_linear (i : Fin 2) (j : Option (Fin 2)) (k : Fin 2) :
    scrollParam i j (scrollLinear k) = 0 := by
  fin_cases i <;> simp [scrollLinear, scrollParam]

private noncomputable def scrollChartEval (i : Fin 2) (j : Option (Fin 2)) :
    MvPolynomial {a : ScrollIdx // a ≠ scrollPivot i j} ℂ →ₐ[ℂ]
      MvPolynomial (ScrollChartVars j) ℂ :=
  (scrollParam i j).comp (rename Subtype.val)

private theorem scrollCoordinates_unique {R : Type} [CommRing R]
    (a : ScrollIdx → R) (i : Fin 2) (j : Option (Fin 2))
    (hP : a (scrollPivot i j) = 1)
    (hM : ∀ c d : ScrollCols, a (0,c) * a (1,d) = a (1,c) * a (0,d))
    (hL : ∀ k : Fin 2, a (0, some (k, 1)) = a (1, some (k, 0))) :
    let t := a (scrollOpp i, (scrollPivot i j).2)
    let q := fun k : Option (Fin 2) => a (scrollPivot i k)
    ∀ (r : Fin 2) (c : ScrollCols), a (r,c) = (if r = i then 1 else t) *
      match c with
      | none => q none
      | some (k, l) => (if l = i then 1 else t) * q (some k) := by
  dsimp only
  let p := (scrollPivot i j).2
  let t := a (scrollOpp i, p)
  have hp : a (i,p) = 1 := hP
  have hn (c : ScrollCols) : a (scrollOpp i,c) = t * a (i,c) := by
    have hm := hM p c
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · change a (1,c) = a (1,p) * a (0,c)
      simpa only [hp, one_mul] using hm
    · change a (0,c) = a (0,p) * a (1,c)
      simpa only [hp, one_mul] using hm.symm
  have hrow (r : Fin 2) (c : ScrollCols) :
      a (r,c) = (if r = i then 1 else t) * a (i,c) := by
    by_cases h : r = i
    · simp [h]
    · have h' : r = scrollOpp i := by fin_cases r <;> fin_cases i <;> simp_all [scrollOpp]
      rw [if_neg h, h']
      exact hn c
  have hcol (k l : Fin 2) :
      a (i, some (k,l)) = (if l = i then 1 else t) * a (scrollPivot i (some k)) := by
    have h := hL k
    have h0 := hn (some (k, 0))
    have h1 := hn (some (k, 1))
    fin_cases i <;> fin_cases l <;>
      simp [scrollPivot, scrollOpp] at * <;>
      first | rfl | exact h.trans h0 | exact h.symm.trans h1
  intro r c
  rw [hrow]
  cases c with
  | none => rfl
  | some c => exact congrArg (_ * ·) (hcol c.1 c.2)

private theorem scrollChartEval_surjective (i : Fin 2) (j : Option (Fin 2)) :
    Function.Surjective (scrollChartEval i j) := by
  have htop : (scrollChartEval i j).range = ⊤ := by
    apply top_unique
    rw [← MvPolynomial.adjoin_range_X]
    apply Algebra.adjoin_le
    rintro _ ⟨k, rfl⟩
    change ∃ p, scrollChartEval i j p = X k
    cases k with
    | none =>
      refine ⟨X ⟨(scrollOpp i, (scrollPivot i j).2), fun h => scrollOpp_ne i (congrArg Prod.fst h)⟩, ?_⟩
      simp only [scrollChartEval, AlgHom.comp_apply, rename_X, Subtype.coe_mk]
      cases j <;> simp [scrollParam, scrollPivot, scrollParameter, scrollOpp_ne]
    | some k =>
      refine ⟨X ⟨scrollPivot i k, fun h => k.2 ?_⟩, ?_⟩
      · have hs := congrArg Prod.snd h
        cases j <;> obtain ⟨k, hk⟩ := k <;> cases k <;> simp_all [scrollPivot]
      · obtain ⟨k, hk⟩ := k
        simp only [scrollChartEval, AlgHom.comp_apply, rename_X, Subtype.coe_mk]
        change scrollParam i j (X (scrollPivot i k)) = X (some ⟨k,hk⟩)
        cases k <;> simp [scrollParam, scrollPivot, scrollParameter, hk]
  intro p
  have hp : p ∈ (scrollChartEval i j).range := by rw [htop]; trivial
  exact hp

private theorem scrollChartEval_subst (i : Fin 2) (j : Option (Fin 2)) (p : ScrollPoly) :
    scrollChartEval i j (@chartSubst _ (fun a b => Classical.propDecidable (a = b)) (scrollPivot i j) p) =
      scrollParam i j p := by
  classical
  change ((scrollChartEval i j).comp (@chartSubst _ (fun a b => Classical.propDecidable (a = b)) (scrollPivot i j))) p = scrollParam i j p
  congr 1
  apply MvPolynomial.algHom_ext
  intro k
  by_cases hk : k = scrollPivot i j
  · subst k
    simp only [AlgHom.comp_apply, chartSubst_pivot, map_one, scrollParam_pivot]
  · simp [chartSubst, hk, scrollChartEval, AlgHom.comp_apply]

private noncomputable def scrollChartIncl (i : Fin 2) (j : Option (Fin 2)) :
    Spec (CommRingCat.of (MvPolynomial (ScrollChartVars j) ℂ)) ⟶
      Spec (CommRingCat.of (MvPolynomial {a : ScrollIdx // a ≠ scrollPivot i j} ℂ)) :=
  Spec.map (CommRingCat.ofHom (scrollChartEval i j).toRingHom)

private instance (i : Fin 2) (j : Option (Fin 2)) : IsClosedImmersion (scrollChartIncl i j) :=
  IsClosedImmersion.spec_of_surjective _ (scrollChartEval_surjective i j)

set_option maxHeartbeats 2000000 in
private theorem scrollChart_range (i : Fin 2) (j : Option (Fin 2)) :
    Set.range (scrollChartIncl i j) = chartι (scrollPivot i j) ⁻¹' (scrollLocus : Set _) := by
  classical
  let k := scrollPivot i j
  let F : MvPolynomial ScrollIdx ℂ →ₐ[ℂ] MvPolynomial {a : ScrollIdx // a ≠ k} ℂ := @chartSubst _ (fun a b => Classical.propDecidable (a = b)) k
  have hb (x : PrimeSpectrum (MvPolynomial {a : ScrollIdx // a ≠ k} ℂ))
      (p : ScrollPoly) {d : ℕ} (hd : 0 < d) (hp : p ∈ grading ScrollIdx d) :
      p ∈ (chartι k x).asHomogeneousIdeal ↔ F p ∈ x.asIdeal := by
    have he := chartι_preimage_basicOpen k p hd hp
    have h₁ : x ∈ chartι k ⁻¹ᵁ Proj.basicOpen (grading ScrollIdx) p ↔
        x ∈ PrimeSpectrum.basicOpen (F p) := by rw [he]; exact Iff.rfl
    change (chartι k x ∈ Proj.basicOpen (grading ScrollIdx) p) ↔ _ at h₁
    rw [Proj.mem_basicOpen, PrimeSpectrum.mem_basicOpen] at h₁
    exact not_iff_not.mp h₁
  change Set.range (PrimeSpectrum.comap (scrollChartEval i j).toRingHom) = _
  rw [range_comap_of_surjective _ _ (scrollChartEval_surjective i j)]
  ext x
  constructor
  · intro hx
    have hh := (PrimeSpectrum.mem_zeroLocus _ _).mp hx
    change ∀ p ∈ Set.range (Function.uncurry scrollMinor) ∪ Set.range scrollLinear,
      p ∈ (chartι k x).asHomogeneousIdeal
    rintro p (⟨⟨a,b⟩, rfl⟩ | ⟨l, rfl⟩)
    · exact (hb x (scrollMinor a b) (d := 2) (by decide) (scrollMinor_homogeneous a b)).mpr <| hh <| by
        apply RingHom.mem_ker.mpr
        change scrollChartEval i j (F (scrollMinor a b)) = 0
        exact (scrollChartEval_subst i j _).trans (scrollParam_minor i j a b)
    · exact (hb x (scrollLinear l) (d := 1) (by decide) (scrollLinear_homogeneous l)).mpr <| hh <| by
        apply RingHom.mem_ker.mpr
        change scrollChartEval i j (F (scrollLinear l)) = 0
        exact (scrollChartEval_subst i j _).trans (scrollParam_linear i j l)
  · intro hx
    let Q := Ideal.Quotient.mk x.asIdeal
    let a : ScrollIdx → _ := fun l => Q (F (X l))
    have hP : a k = 1 := by simp [a, F, chartSubst_pivot]
    have hM (c d : ScrollCols) : a (0,c) * a (1,d) = a (1,c) * a (0,d) := by
      apply sub_eq_zero.mp
      have h := Ideal.Quotient.eq_zero_iff_mem.mpr
        ((hb x (scrollMinor c d) (d := 2) (by decide) (scrollMinor_homogeneous c d)).mp
          (hx (Or.inl ⟨(c,d), rfl⟩)))
      simpa only [a, scrollMinor, map_sub, map_mul] using h
    have hL (l : Fin 2) : a (0, some (l, 1)) = a (1, some (l, 0)) := by
      apply sub_eq_zero.mp
      have h := Ideal.Quotient.eq_zero_iff_mem.mpr
        ((hb x (scrollLinear l) (d := 1) (by decide) (scrollLinear_homogeneous l)).mp (hx (Or.inr ⟨l,rfl⟩)))
      simpa only [a, scrollLinear, map_sub] using h
    let t : MvPolynomial (ScrollChartVars j) ℂ →ₐ[ℂ]
        (MvPolynomial {a : ScrollIdx // a ≠ k} ℂ ⧸ x.asIdeal) :=
      aeval (fun
        | none => a (scrollOpp i, k.2)
        | some l => a (scrollPivot i l))
    have heval (l : Option (Fin 2)) : t (scrollParameter j l) = a (scrollPivot i l) := by
      by_cases hl : l = j
      · subst l
        simpa [scrollParameter, k] using hP.symm
      · simp [scrollParameter, hl, t]
    have ht0 : t (X none) = a (scrollOpp i, k.2) := by
      change (aeval _ : MvPolynomial (ScrollChartVars j) ℂ →ₐ[ℂ] _) (X none) = _
      rw [aeval_X]
    have ht : t.comp (scrollChartEval i j) = Ideal.Quotient.mkₐ ℂ x.asIdeal := by
      apply MvPolynomial.algHom_ext
      intro l
      obtain ⟨⟨r,c⟩, hl⟩ := l
      have hu := scrollCoordinates_unique a i j hP hM hL r c
      have ha : a (r,c) = Q (X ⟨(r,c), hl⟩) := by simp [a, F, chartSubst, hl, k]
      change t ((scrollChartEval i j) (X ⟨(r,c), hl⟩)) = Q (X ⟨(r,c), hl⟩)
      rw [← ha]
      rw [← show F (X (r,c)) = X ⟨(r,c), hl⟩ by simp [F, chartSubst, hl, k],
        scrollChartEval_subst]
      dsimp only at hu
      cases c with
      | none =>
        rw [show scrollParam i j (X (r, none)) =
          (if r = i then 1 else X none) * scrollParameter j none by simp [scrollParam]]
        rw [map_mul, heval, hu]
        by_cases hr : r = i <;> simp only [hr, if_true, if_false, map_one, ht0] <;> rfl
      | some c =>
        obtain ⟨r',c'⟩ := c
        rw [show scrollParam i j (X (r, some (r',c'))) =
          (if r = i then 1 else X none) *
            ((if c' = i then 1 else X none) * scrollParameter j (some r')) by simp [scrollParam]]
        rw [map_mul, map_mul, heval, hu]
        by_cases hr : r = i <;> by_cases hc : c' = i <;>
          simp only [hr, hc, if_true, if_false, map_one, ht0] <;> rfl
    apply (PrimeSpectrum.mem_zeroLocus _ _).mpr
    intro p hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have h := DFunLike.congr_fun ht p
    change t (scrollChartEval i j p) = Q p at h
    rw [← h]
    exact (congrArg t (RingHom.mem_ker.mp hp)).trans (map_zero t)

private noncomputable abbrev scrollIdeal :=
  Scheme.IdealSheafData.vanishingIdeal scrollLocus

private noncomputable abbrev scrollScheme : Scheme.{0} := scrollIdeal.subscheme

private instance : IsReduced scrollScheme := vanishingSubscheme_reduced scrollLocus

private theorem scrollChart_pullback (i : Fin 2) (j : Option (Fin 2)) :
    ∃ e : Spec (CommRingCat.of (MvPolynomial (ScrollChartVars j) ℂ)) ⟶ scrollScheme,
      IsPullback (scrollChartIncl i j) e (chartι (scrollPivot i j)) scrollIdeal.subschemeι :=
  closedChart_pullback _ _ _ (scrollChart_range i j)

private noncomputable def scrollChart (i : Fin 2) (j : Option (Fin 2)) :=
  (scrollChart_pullback i j).choose

private theorem scrollChart_isPullback (i : Fin 2) (j : Option (Fin 2)) :
    IsPullback (scrollChartIncl i j) (scrollChart i j) (chartι (scrollPivot i j))
      scrollIdeal.subschemeι := (scrollChart_pullback i j).choose_spec

private instance (i : Fin 2) (j : Option (Fin 2)) : IsOpenImmersion (scrollChart i j) :=
  MorphismProperty.of_isPullback (scrollChart_isPullback i j)
    (show IsOpenImmersion (chartι (scrollPivot i j)) from inferInstance)

private theorem scrollChart_cover (x : scrollScheme) :
    ∃ i j, x ∈ Set.range (scrollChart i j) := by
  have hr : Set.range scrollIdeal.subschemeι = (scrollLocus : Set _) := by
    rw [Scheme.IdealSheafData.range_subschemeι,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
  obtain ⟨i, j, hx⟩ := scrollPivot_cover (scrollIdeal.subschemeι x) (hr.subset ⟨x, rfl⟩)
  refine ⟨i, j, ?_⟩
  let pb := scrollChart_isPullback i j
  have hh : x ∈ Set.range (pullback.snd (chartι (scrollPivot i j)) scrollIdeal.subschemeι) := by
    rw [Scheme.Pullback.range_snd, ← Scheme.Hom.coe_opensRange, chartι_opensRange]
    exact hx
  obtain ⟨y, hy⟩ := hh
  have hi : Function.Surjective pb.isoPullback.hom := pb.isoPullback.hom.homeomorph.surjective
  obtain ⟨z,hz⟩ := hi y
  refine ⟨z, ?_⟩
  rw [← pb.isoPullback_hom_snd]
  change pullback.snd (chartι (scrollPivot i j)) scrollIdeal.subschemeι (pb.isoPullback.hom z) = x
  rw [hz, hy]

private theorem scroll_normal (x : scrollScheme) :
    IsIntegrallyClosed (scrollScheme.presheaf.stalk x) := by
  obtain ⟨i,j,y,rfl⟩ := scrollChart_cover x
  exact integrallyClosed_stalk_of_affine_chart (scrollChart i j) y

private noncomputable abbrev projectivePolynomialBase (σ : Type) :
    Proj (grading σ) ⟶ ComplexBase :=
  Proj.toSpecZero (grading σ) ≫ Spec.map (CommRingCat.ofHom (gradeZeroC σ))

private theorem chartι_base {σ : Type} [Fintype σ] (i : σ) :
    chartι i ≫ projectivePolynomialBase σ =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial {k : σ // k ≠ i} ℂ))) := by
  change (Spec.map (CommRingCat.ofHom (chartEquiv i).symm.toRingHom) ≫
    Proj.awayι (grading _) (X i) (X_mem i) Nat.zero_lt_one) ≫
    Proj.toSpecZero (grading _) ≫ Spec.map (CommRingCat.ofHom (gradeZeroC _)) = _
  rw [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  change (chartEquiv i).symm ((algebraMap (grading σ 0) (Chart i)) (gradeZeroC _ c)) = C c
  have he : (algebraMap (grading σ 0) (Chart i)) (gradeZeroC _ c) =
      algebraMap ℂ (Chart i) c := rfl
  rw [he, AlgEquiv.commutes]
  rfl

private theorem projectiveChart_base {r : ℕ} (i : Fin (r+1)) :
    projectiveChart i ≫ projectiveSpaceToBase r =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial {k : Fin (r+1) // k ≠ i} ℂ))) :=
  chartι_base i

private noncomputable abbrev productProjective (r s : ℕ) :=
  pullback (projectiveSpaceToBase r) (projectiveSpaceToBase s)

private abbrev productChartVars {r s : ℕ} (i : Fin (r+1)) (j : Fin (s+1)) :=
  {k : Fin (r+1) // k ≠ i} ⊕ {k : Fin (s+1) // k ≠ j}

private noncomputable def productChartIso {r s : ℕ} (i : Fin (r+1)) (j : Fin (s+1)) :
    Spec (CommRingCat.of (MvPolynomial (productChartVars i j) ℂ)) ≅
      pullback (projectiveChart i ≫ projectiveSpaceToBase r) (projectiveChart j ≫ projectiveSpaceToBase s) :=
  (Scheme.Spec.mapIso ((tensorEquivSum ℂ _ _ ℂ).toRingEquiv.toCommRingCatIso.op)) ≪≫
    (pullbackSpecIso ℂ (MvPolynomial {k : Fin (r+1) // k ≠ i} ℂ)
      (MvPolynomial {k : Fin (s+1) // k ≠ j} ℂ)).symm ≪≫
    pullback.congrHom (projectiveChart_base i).symm (projectiveChart_base j).symm

private noncomputable def productChart {r s : ℕ} (i : Fin (r+1)) (j : Fin (s+1)) :
    Spec (CommRingCat.of (MvPolynomial (productChartVars i j) ℂ)) ⟶ productProjective r s :=
  (productChartIso i j).hom ≫
    pullback.map _ _ _ _ (projectiveChart i) (projectiveChart j) (𝟙 _) (by simp) (by simp)

private instance {r s : ℕ} (i : Fin (r+1)) (j : Fin (s+1)) : IsOpenImmersion (productChart i j) := by
  unfold productChart
  infer_instance

private theorem productChart_range {r s : ℕ} (i : Fin (r+1)) (j : Fin (s+1)) :
    Set.range (productChart i j) =
      pullback.fst (projectiveSpaceToBase r) (projectiveSpaceToBase s) ⁻¹'
        Set.range (projectiveChart i) ∩
      pullback.snd (projectiveSpaceToBase r) (projectiveSpaceToBase s) ⁻¹'
        Set.range (projectiveChart j) := by
  unfold productChart
  refine ((productChartIso i j).hom.homeomorph.surjective.range_comp
    (show _ → productProjective r s from (pullback.map _ _ _ _
      (projectiveChart i) (projectiveChart j) (𝟙 _) (by simp) (by simp)))).trans ?_
  apply Scheme.Pullback.range_map

private theorem projectiveChart_cover {r : ℕ} (x : projectiveSpace r) :
    ∃ (i : Fin (r+1)), x ∈ Set.range (projectiveChart i) := by
  let y : Proj (grading (Fin (r+1))) := x
  have h := Proj.iSup_basicOpen_eq_top' (grading (Fin (r+1))) X
    (fun i => ⟨1, X_mem i⟩) (adjoin_gradeZero_X _)
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (h.ge (show y ∈ ⊤ from trivial))
  refine ⟨i, ?_⟩
  change y ∈ (chartι i).opensRange
  rw [chartι_opensRange]
  exact hi

private theorem productChart_cover {r s : ℕ} (x : productProjective r s) :
    ∃ (i : Fin (r+1)) (j : Fin (s+1)), x ∈ Set.range (productChart i j) := by
  obtain ⟨i, hi⟩ := projectiveChart_cover ((pullback.fst (projectiveSpaceToBase r) (projectiveSpaceToBase s)) x)
  obtain ⟨j, hj⟩ := projectiveChart_cover ((pullback.snd (projectiveSpaceToBase r) (projectiveSpaceToBase s)) x)
  exact ⟨i, j, (productChart_range i j).symm.subset ⟨hi, hj⟩⟩

private noncomputable def productOpenCover (r s : ℕ) : (productProjective r s).OpenCover where
  I₀ := Fin (r+1) × Fin (s+1)
  X k := Spec (CommRingCat.of (MvPolynomial (productChartVars k.1 k.2) ℂ))
  f k := productChart k.1 k.2
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨fun x => by
      obtain ⟨i, j, hx⟩ := productChart_cover x
      exact ⟨⟨i,j⟩, hx⟩, fun k => inferInstance⟩

set_option maxHeartbeats 1500000 in
private theorem productChart_fst {r s : ℕ} (i : Fin (r+1)) (j : Fin (s+1)) :
    productChart i j ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (rename Sum.inl : MvPolynomial {k : Fin (r+1) // k ≠ i} ℂ
        →ₐ[ℂ] MvPolynomial (productChartVars i j) ℂ).toRingHom) ≫ projectiveChart i := by
  simp only [productChart, productChartIso, Iso.trans_hom, pullback.map, pullback.congrHom_hom,
    Category.assoc, Category.id_comp, Category.comp_id, pullback.lift_fst, pullback.lift_fst_assoc, Iso.symm_hom, Iso.op_hom,
    pullbackSpecIso_inv_fst_assoc, Functor.mapIso_hom]
  let e := (tensorEquivSum ℂ {k : Fin (r+1) // k ≠ i} {k : Fin (s+1) // k ≠ j} ℂ).toRingEquiv.toCommRingCatIso
  change Spec.map e.hom ≫ Spec.map _ ≫ _ = _
  rw [← Category.assoc, ← Spec.map_comp]
  congr 1
  congr 1
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro c
    change tensorEquivSum ℂ {k : Fin (r+1) // k ≠ i} {k : Fin (s+1) // k ≠ j} ℂ (C c ⊗ₜ[ℂ] 1) =
      (rename Sum.inl (C c) : MvPolynomial (productChartVars i j) ℂ)
    simp only [rename_C, tensorEquivSum_C_tmul_one, Algebra.algebraMap_self, RingHom.id_apply]
  · intro k
    change tensorEquivSum ℂ {k : Fin (r+1) // k ≠ i} {k : Fin (s+1) // k ≠ j} ℂ (X k ⊗ₜ[ℂ] 1) =
      (rename Sum.inl (X k) : MvPolynomial (productChartVars i j) ℂ)
    simp only [rename_X, tensorEquivSum_X_tmul_one, Algebra.algebraMap_self, RingHom.id_apply]

set_option maxHeartbeats 1500000 in
private theorem productChart_snd {r s : ℕ} (i : Fin (r+1)) (j : Fin (s+1)) :
    productChart i j ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (rename Sum.inr : MvPolynomial {k : Fin (s+1) // k ≠ j} ℂ
        →ₐ[ℂ] MvPolynomial (productChartVars i j) ℂ).toRingHom) ≫ projectiveChart j := by
  simp only [productChart, productChartIso, Iso.trans_hom, pullback.map, pullback.congrHom_hom,
    Category.assoc, Category.id_comp, Category.comp_id, pullback.lift_snd, pullback.lift_snd_assoc, Iso.symm_hom, Iso.op_hom,
    pullbackSpecIso_inv_snd_assoc, Functor.mapIso_hom]
  let e := (tensorEquivSum ℂ {k : Fin (r+1) // k ≠ i} {k : Fin (s+1) // k ≠ j} ℂ).toRingEquiv.toCommRingCatIso
  change Spec.map e.hom ≫ Spec.map _ ≫ _ = _
  rw [← Category.assoc, ← Spec.map_comp]
  congr 1
  congr 1
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro c
    change tensorEquivSum ℂ {k : Fin (r+1) // k ≠ i} {k : Fin (s+1) // k ≠ j} ℂ (1 ⊗ₜ[ℂ] C c) =
      (rename Sum.inr (C c) : MvPolynomial (productChartVars i j) ℂ)
    simp only [rename_C, tensorEquivSum_one_tmul_C, Algebra.algebraMap_self, RingHom.id_apply]
  · intro k
    change tensorEquivSum ℂ {k : Fin (r+1) // k ≠ i} {k : Fin (s+1) // k ≠ j} ℂ (1 ⊗ₜ[ℂ] X k) =
      (rename Sum.inr (X k) : MvPolynomial (productChartVars i j) ℂ)
    simp only [rename_X, tensorEquivSum_one_tmul_X, Algebra.algebraMap_self, RingHom.id_apply]

private noncomputable def evaluatedChart {σ : Type} [Fintype σ] {R : Type}
    [CommRing R] [Algebra ℂ R] (i : σ) (a : σ → R) :
    Spec (CommRingCat.of R) ⟶ Proj (grading σ) :=
  Spec.map (CommRingCat.ofHom (aeval (a ∘ Subtype.val)).toRingHom) ≫ chartι i

private noncomputable def evaluateOverlap {σ : Type} {R : Type} [CommRing R] [Algebra ℂ R]
    (i j : σ) (a : σ → R) (u : Rˣ) (hi : a i = 1) (hj : a j = ↑u) :
    Away (grading σ) (X i * X j) →+* R :=
  (IsLocalization.Away.lift (X i * X j) (g := (aeval a : MvPolynomial σ ℂ →ₐ[ℂ] R).toRingHom)
    (by simpa [hi, hj] using u.isUnit)).comp
      (algebraMap (Away (grading σ) (X i * X j))
        (Localization.Away (X i * X j : MvPolynomial σ ℂ)))

private theorem evaluateOverlap_mk {σ : Type} {R : Type} [CommRing R] [Algebra ℂ R]
    (i j : σ) (a : σ → R) (u : Rˣ) (hi : a i = 1) (hj : a j = ↑u)
    (p : MvPolynomial σ ℂ) (hp : p ∈ grading σ 2) :
    evaluateOverlap i j a u hi hj
      (Away.mk (grading σ) (SetLike.mul_mem_graded (X_mem i) (X_mem j)) 1 p hp) =
      aeval a p * (↑u⁻¹ : R) := by
  let g : MvPolynomial σ ℂ →+* R := (aeval a).toRingHom
  let l : Localization.Away (X i * X j : MvPolynomial σ ℂ) →+* R :=
    IsLocalization.Away.lift (X i * X j) (g := g) (by simpa [g, hi, hj] using u.isUnit)
  change l (Localization.mk p (⟨(X i * X j) ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers (X i * X j))) = _
  apply (Units.mul_left_inj u).mp
  rw [← show l (algebraMap _ _ (X i * X j)) = (↑u : R) by
    rw [IsLocalization.Away.lift_eq]
    simp [g, hi, hj]]
  rw [← map_mul]
  have h := IsLocalization.mk'_spec (Localization.Away (X i * X j : MvPolynomial σ ℂ))
    p (⟨(X i * X j) ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers (X i * X j))
  rw [← Localization.mk_eq_mk'] at h
  have h' : Localization.mk p (⟨(X i * X j) ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers (X i * X j)) *
      algebraMap (MvPolynomial σ ℂ) (Localization.Away (X i * X j : MvPolynomial σ ℂ)) (X i * X j) =
      algebraMap (MvPolynomial σ ℂ) (Localization.Away (X i * X j : MvPolynomial σ ℂ)) p := by
    simpa only [pow_one] using h
  rw [h', IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
  simp [g, hi, hj, mul_assoc]

private theorem evaluatedChart_scale {σ : Type} [Fintype σ] {R : Type}
    [CommRing R] [Algebra ℂ R] (i j : σ) (a : σ → R) (u : Rˣ) (hi : a i = 1)
    (hj : a j = ↑u) :
    evaluatedChart i a = evaluatedChart j (fun k => a k * (↑u⁻¹ : R)) := by
  let U := evaluateOverlap i j a u hi hj
  let mi := HomogeneousLocalization.awayMap (grading σ) (X_mem j) (rfl : X i * X j = X i * X j)
  let mj := HomogeneousLocalization.awayMap (grading σ) (X_mem i) (mul_comm (X i) (X j))
  have hleft : (aeval (a ∘ Subtype.val)).toRingHom.comp (chartEquiv i).symm.toRingHom =
      U.comp mi := by
    apply (RingHom.cancel_right (chartEquiv i).surjective).mp
    have hC (c : ℂ) : U (algebraMap (grading σ 0) (Away (grading σ) (X i * X j)) (gradeZeroC σ c)) = algebraMap ℂ R c := by
      change (IsLocalization.Away.lift (X i * X j : MvPolynomial σ ℂ)
        (g := (aeval a : MvPolynomial σ ℂ →ₐ[ℂ] R).toRingHom)
        (by simpa [hi, hj] using u.isUnit) :
        Localization.Away (X i * X j : MvPolynomial σ ℂ) →+* R)
        (Localization.mk (gradeZeroC σ c : MvPolynomial σ ℂ) 1) = _
      rw [gradeZeroC_apply, Localization.mk_one_eq_algebraMap, IsLocalization.Away.lift_eq]
      exact aeval_C _ _
    apply MvPolynomial.ringHom_ext
    · intro c
      change aeval (a ∘ Subtype.val) ((chartEquiv i).symm (chartEquiv i (C c))) =
        U (mi (chartEquiv i (C c)))
      rw [AlgEquiv.symm_apply_apply, aeval_C, show chartEquiv i (C c) =
        algebraMap (grading σ 0) (Chart i) (gradeZeroC σ c) by
          exact (chartEquiv i).commutes c]
      rw [show mi (algebraMap (grading σ 0) (Chart i) (gradeZeroC σ c)) =
        algebraMap (grading σ 0) (Away (grading σ) (X i * X j)) (gradeZeroC σ c) from
          HomogeneousLocalization.awayMap_fromZeroRingHom ..]
      exact (hC c).symm
    · intro k
      change aeval (a ∘ Subtype.val) ((chartEquiv i).symm (chartEquiv i (X k))) =
        U (mi (chartEquiv i (X k)))
      rw [AlgEquiv.symm_apply_apply, aeval_X]
      rw [show chartEquiv i (X k) = chartRatio i k from aeval_X _ _]
      change a k = U (mi (chartRatio i k))
      rw [chartRatio, show mi _ = _ from HomogeneousLocalization.awayMap_mk ..]
      rw [evaluateOverlap_mk]
      simp [hj, mul_assoc]
  have hright : (aeval ((fun k => a k * (↑u⁻¹ : R)) ∘ Subtype.val)).toRingHom.comp
      (chartEquiv j).symm.toRingHom = U.comp mj := by
    apply (RingHom.cancel_right (chartEquiv j).surjective).mp
    have hC (c : ℂ) : U (algebraMap (grading σ 0) (Away (grading σ) (X i * X j)) (gradeZeroC σ c)) = algebraMap ℂ R c := by
      change (IsLocalization.Away.lift (X i * X j : MvPolynomial σ ℂ)
        (g := (aeval a : MvPolynomial σ ℂ →ₐ[ℂ] R).toRingHom)
        (by simpa [hi, hj] using u.isUnit) :
        Localization.Away (X i * X j : MvPolynomial σ ℂ) →+* R)
        (Localization.mk (gradeZeroC σ c : MvPolynomial σ ℂ) 1) = _
      rw [gradeZeroC_apply, Localization.mk_one_eq_algebraMap, IsLocalization.Away.lift_eq]
      exact aeval_C _ _
    apply MvPolynomial.ringHom_ext
    · intro c
      change aeval (_ ∘ Subtype.val) ((chartEquiv j).symm (chartEquiv j (C c))) =
        U (mj (chartEquiv j (C c)))
      rw [AlgEquiv.symm_apply_apply, aeval_C, show chartEquiv j (C c) =
        algebraMap (grading σ 0) (Chart j) (gradeZeroC σ c) by
          exact (chartEquiv j).commutes c]
      rw [show mj (algebraMap (grading σ 0) (Chart j) (gradeZeroC σ c)) =
        algebraMap (grading σ 0) (Away (grading σ) (X i * X j)) (gradeZeroC σ c) from
          HomogeneousLocalization.awayMap_fromZeroRingHom ..]
      exact (hC c).symm
    · intro k
      change aeval (_ ∘ Subtype.val) ((chartEquiv j).symm (chartEquiv j (X k))) =
        U (mj (chartEquiv j (X k)))
      rw [AlgEquiv.symm_apply_apply, aeval_X]
      rw [show chartEquiv j (X k) = chartRatio j k from aeval_X _ _]
      change a k * (↑u⁻¹ : R) = U (mj (chartRatio j k))
      rw [chartRatio, show mj _ = _ from HomogeneousLocalization.awayMap_mk ..]
      rw [evaluateOverlap_mk]
      simp [hi]
  simp only [evaluatedChart, chartι, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    hleft, hright]
  rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp,
    Category.assoc, Category.assoc]
  congr 1
  exact (Proj.SpecMap_awayMap_awayι (𝒜 := grading σ) (X_mem i) Nat.zero_lt_one
    (X_mem j) rfl).trans (Proj.SpecMap_awayMap_awayι (𝒜 := grading σ) (X_mem j)
    Nat.zero_lt_one (X_mem i) (mul_comm (X i) (X j))).symm

private theorem evaluatedChart_preimage {σ : Type} [Fintype σ] {R : Type}
    [CommRing R] [Algebra ℂ R] (i k : σ) (a : σ → R) (hi : a i = 1) :
    evaluatedChart i a ⁻¹ᵁ Proj.basicOpen (grading σ) (X k) =
      PrimeSpectrum.basicOpen (a k) := by
  classical
  rw [evaluatedChart, Scheme.Hom.comp_preimage,
    chartι_preimage_basicOpen _ _ Nat.zero_lt_one (X_mem _)]
  change TopologicalSpace.Opens.comap
    ⟨PrimeSpectrum.comap (aeval (a ∘ Subtype.val)).toRingHom, PrimeSpectrum.continuous_comap _⟩
    (PrimeSpectrum.basicOpen (chartSubst i (X k))) = _
  rw [PrimeSpectrum.comap_basicOpen]
  by_cases hk : k = i
  · subst k
    simp [chartSubst_pivot, hi]
  · simp [chartSubst, hk]

private theorem evaluatedChart_eq_iff {σ : Type} [Fintype σ] {R : Type}
    [CommRing R] [Algebra ℂ R] (i j : σ) (a b : σ → R) (hi : a i = 1) (hj : b j = 1) :
    evaluatedChart i a = evaluatedChart j b ↔ ∃ u : Rˣ, ∀ k, a k = (↑u : R) * b k := by
  constructor
  · intro h
    have htop : PrimeSpectrum.basicOpen (a j) = ⊤ := by
      rw [← evaluatedChart_preimage i j a hi, h, evaluatedChart_preimage j j b hj, hj]
      simp
    have hunit : IsUnit (a j) := by
      apply Ideal.span_singleton_eq_top.mp
      have hset := (PrimeSpectrum.iSup_basicOpen_eq_top_iff (f := fun _ : Unit => a j)).mp (by
        simpa only [iSup_const] using htop)
      simpa only [Set.range_const] using hset
    obtain ⟨u, hu⟩ := hunit
    have he := (evaluatedChart_scale i j a u hi hu.symm).symm.trans h
    simp only [evaluatedChart, cancel_mono, Spec.map_inj] at he
    refine ⟨u, fun k => ?_⟩
    by_cases hk : k = j
    · simpa [hk, hj] using hu.symm
    · have he' := congrArg (fun (g : CommRingCat.of (MvPolynomial {k : σ // k ≠ j} ℂ) ⟶
          CommRingCat.of R) => g (X ⟨k, hk⟩)) he
      have hk' : a k * (↑u⁻¹ : R) = b k := by
        change aeval ((fun k => a k * (↑u⁻¹ : R)) ∘ Subtype.val) (X ⟨k, hk⟩) =
          aeval (b ∘ Subtype.val) (X ⟨k, hk⟩) at he'
        simpa only [aeval_X, Function.comp_apply] using he'
      calc
        a k = a k * ((↑u⁻¹ : R) * ↑u) := by rw [u.inv_mul, mul_one]
        _ = (↑u : R) * b k := by rw [← hk']; ring
  · rintro ⟨u, hu⟩
    have h := evaluatedChart_scale i j a u hi (by simpa [hj] using hu j)
    have hcoords : (fun k => a k * (↑u⁻¹ : R)) = b := by
      funext k
      rw [hu]
      calc
        (↑u : R) * b k * ↑u⁻¹ = b k * ((↑u : R) * ↑u⁻¹) := by ring
        _ = b k := by rw [u.mul_inv, mul_one]
    rw [hcoords] at h
    exact h

open TopologicalSpace

private noncomputable def polyCoordinate {σ : Type} (i : σ) (k : σ) :
    MvPolynomial {k : σ // k ≠ i} ℂ := by
  classical
  exact if h : k = i then 1 else X ⟨k,h⟩

private theorem polyCoordinate_self {σ : Type} (i : σ) : polyCoordinate i i = 1 := by
  simp [polyCoordinate]

private theorem evaluatedChart_comp {σ : Type} [Fintype σ] {R S : Type}
    [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (i : σ) (a : σ → R) :
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ evaluatedChart i a =
      evaluatedChart i (φ ∘ a) := by
  rw [evaluatedChart, evaluatedChart, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [AlgHom.commutes]
  · intro k
    simp

private noncomputable def productLeft {r s : ℕ} (i : Fin (r+1)) (j : Fin (s+1))
    (k : Fin (r+1)) : MvPolynomial (productChartVars i j) ℂ :=
  rename Sum.inl (polyCoordinate i k)

private noncomputable def productRight {r s : ℕ} (i : Fin (r+1)) (j : Fin (s+1))
    (k : Fin (s+1)) : MvPolynomial (productChartVars i j) ℂ :=
  rename Sum.inr (polyCoordinate j k)

private theorem productLeft_self {r s : ℕ} (i : Fin (r+1)) (j : Fin (s+1)) :
    productLeft i j i = 1 := by simp [productLeft, polyCoordinate_self]

private theorem productRight_self {r s : ℕ} (i : Fin (r+1)) (j : Fin (s+1)) :
    productRight i j j = 1 := by simp [productRight, polyCoordinate_self]

private theorem productChart_fst_eval {r s : ℕ} (i : Fin (r+1)) (j : Fin (s+1)) :
    productChart i j ≫ pullback.fst _ _ = evaluatedChart i (productLeft i j) := by
  rw [productChart_fst, evaluatedChart]
  congr 2
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro c
    simp
  · intro k
    simp [productLeft, polyCoordinate, k.2]

private theorem productChart_snd_eval {r s : ℕ} (i : Fin (r+1)) (j : Fin (s+1)) :
    productChart i j ≫ pullback.snd _ _ = evaluatedChart j (productRight i j) := by
  rw [productChart_snd, evaluatedChart]
  congr 2
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro c
    simp
  · intro k
    simp [productRight, polyCoordinate, k.2]

private theorem productChart_base {r s : ℕ} (i : Fin (r+1)) (j : Fin (s+1)) :
    productChart i j ≫ pullback.fst _ _ ≫ projectiveSpaceToBase r =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (productChartVars i j) ℂ))) := by
  rw [← Category.assoc, productChart_fst, Category.assoc, projectiveChart_base,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  apply RingHom.ext
  intro c
  exact (rename Sum.inl : MvPolynomial {k : Fin (r+1) // k ≠ i} ℂ →ₐ[ℂ] _).commutes c

private noncomputable def segreValue {r s : ℕ} (k : Fin (r+1) × Fin (s+1))
    (l : Fin (r+1) × Fin (s+1)) : MvPolynomial (productChartVars k.1 k.2) ℂ :=
  productLeft k.1 k.2 l.1 * productRight k.1 k.2 l.2

private noncomputable def segreChart {r s : ℕ} {σ : Type} [Fintype σ]
    (d : Fin (r+1) × Fin (s+1) ≃ σ) (k : Fin (r+1) × Fin (s+1)) :
    (productOpenCover r s).X k ⟶ Proj (grading σ) :=
  evaluatedChart (d k) (segreValue k ∘ d.symm)

private noncomputable def affineAlgebraHom {R S : Type} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    (f : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R))
    (h : f ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ S))) : R →ₐ[ℂ] S where
  __ := (Spec.preimage f).hom
  commutes' c := by
    have hh := congrArg Spec.preimage h
    rw [Spec.preimage_comp, Spec.preimage_map, Spec.preimage_map] at hh
    exact congrArg (fun k : CommRingCat.of ℂ ⟶ CommRingCat.of S => k c) hh

private theorem affineAlgebraHom_spec {R S : Type} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    (f : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R))
    (h : f ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ S))) :
    Spec.map (CommRingCat.ofHom (affineAlgebraHom f h).toRingHom) = f :=
  Spec.map_preimage f

set_option maxHeartbeats 1500000 in
private theorem segre_compatible {r s : ℕ} {σ : Type} [Fintype σ]
    (d : Fin (r+1) × Fin (s+1) ≃ σ) (k l : Fin (r+1) × Fin (s+1)) :
    pullback.fst ((productOpenCover r s).f k) ((productOpenCover r s).f l) ≫ segreChart d k =
      pullback.snd _ _ ≫ segreChart d l := by
  let p := pullback.fst ((productOpenCover r s).f k) ((productOpenCover r s).f l)
  let q := pullback.snd ((productOpenCover r s).f k) ((productOpenCover r s).f l)
  let V := (pullback ((productOpenCover r s).f k) ((productOpenCover r s).f l)).affineCover
  apply V.hom_ext
  intro a
  let t := V.f a
  let R : CommRingCat := Γ(V.X a, ⊤)
  letI : CommRing R := inferInstanceAs (CommRing Γ(V.X a, ⊤))
  let e : Spec R ⟶ V.X a := inv (V.X a).toSpecΓ
  let F : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (MvPolynomial (productChartVars k.1 k.2) ℂ)) :=
    e ≫ t ≫ p
  let G : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (MvPolynomial (productChartVars l.1 l.2) ℂ)) :=
    e ≫ t ≫ q
  have hFG : F ≫ productChart k.1 k.2 = G ≫ productChart l.1 l.2 := by
    simp only [F,G, Category.assoc]
    exact congrArg (e ≫ t ≫ ·) pullback.condition
  letI : Algebra ℂ R := (Spec.preimage
    (F ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (productChartVars k.1 k.2) ℂ))))).hom.toAlgebra
  have hF : F ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ
      (MvPolynomial (productChartVars k.1 k.2) ℂ))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) :=
    (Spec.map_preimage _).symm
  have hG : G ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ
      (MvPolynomial (productChartVars l.1 l.2) ℂ))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) := by
    rw [← hF, ← productChart_base, ← productChart_base]
    calc
      _ = (G ≫ productChart l.1 l.2) ≫ (pullback.fst _ _ ≫ projectiveSpaceToBase r) :=
        (Category.assoc G (productChart l.1 l.2) _).symm
      _ = (F ≫ productChart k.1 k.2) ≫ _ := congrArg (· ≫ _) hFG.symm
      _ = _ := Category.assoc F (productChart k.1 k.2) _
  let f : MvPolynomial (productChartVars k.1 k.2) ℂ →ₐ[ℂ] R :=
    affineAlgebraHom (S := R) F hF
  let g : MvPolynomial (productChartVars l.1 l.2) ℂ →ₐ[ℂ] R :=
    affineAlgebraHom (S := R) G hG
  have hf : Spec.map (CommRingCat.ofHom f.toRingHom) = F := affineAlgebraHom_spec (S := R) F hF
  have hg : Spec.map (CommRingCat.ofHom g.toRingHom) = G := affineAlgebraHom_spec (S := R) G hG
  have h₁ : evaluatedChart (R := R) k.1 (f ∘ productLeft k.1 k.2) =
      evaluatedChart (R := R) l.1 (g ∘ productLeft l.1 l.2) := by
    rw [← evaluatedChart_comp, ← evaluatedChart_comp, hf, hg, ← productChart_fst_eval,
      ← productChart_fst_eval]
    exact (Category.assoc F _ (pullback.fst _ _)).symm.trans
      ((congrArg (· ≫ pullback.fst (projectiveSpaceToBase r) (projectiveSpaceToBase s))
        hFG).trans (Category.assoc G _ (pullback.fst _ _)))
  have h₂ : evaluatedChart (R := R) k.2 (f ∘ productRight k.1 k.2) =
      evaluatedChart (R := R) l.2 (g ∘ productRight l.1 l.2) := by
    rw [← evaluatedChart_comp, ← evaluatedChart_comp, hf, hg, ← productChart_snd_eval,
      ← productChart_snd_eval]
    exact (Category.assoc F _ (pullback.snd _ _)).symm.trans
      ((congrArg (· ≫ pullback.snd (projectiveSpaceToBase r) (projectiveSpaceToBase s))
        hFG).trans (Category.assoc G _ (pullback.snd _ _)))
  obtain ⟨u, hu⟩ := (evaluatedChart_eq_iff _ _ _ _
    (by simp [productLeft_self]) (by simp [productLeft_self])).mp h₁
  obtain ⟨v, hv⟩ := (evaluatedChart_eq_iff _ _ _ _
    (by simp [productRight_self]) (by simp [productRight_self])).mp h₂
  have Hseg : F ≫ segreChart d k = G ≫ segreChart d l := by
    rw [← hf, ← hg]
    simp only [segreChart, evaluatedChart_comp]
    refine (evaluatedChart_eq_iff _ _ _ _
      (by simp [Function.comp_def, segreValue, productLeft_self, productRight_self])
      (by simp [Function.comp_def, segreValue, productLeft_self, productRight_self])).mpr ⟨u*v, fun b => ?_⟩
    have H := hu (d.symm b).1
    have J := hv (d.symm b).2
    dsimp only [Function.comp_apply] at H J ⊢
    simp only [segreValue, map_mul, Units.val_mul, H, J]
    ring
  apply (cancel_epi e).mp
  change e ≫ t ≫ p ≫ segreChart d k = e ≫ t ≫ q ≫ segreChart d l
  change (e ≫ t ≫ p) ≫ segreChart d k = (e ≫ t ≫ q) ≫ segreChart d l at Hseg
  simp only [Category.assoc] at Hseg
  exact Hseg

private noncomputable def segreMap {r s : ℕ} {σ : Type} [Fintype σ]
    (d : Fin (r+1) × Fin (s+1) ≃ σ) : productProjective r s ⟶ Proj (grading σ) :=
  (productOpenCover r s).glueMorphisms (segreChart d) (segre_compatible d)

private theorem productChart_segre {r s : ℕ} {σ : Type} [Fintype σ]
    (d : Fin (r+1) × Fin (s+1) ≃ σ) (i : Fin (r+1)) (j : Fin (s+1)) :
    productChart i j ≫ segreMap d = evaluatedChart (d (i,j)) (segreValue (i,j) ∘ d.symm) :=
  (productOpenCover r s).ι_glueMorphisms (segreChart d) (segre_compatible d) (i,j)

private noncomputable def segreEval {r s : ℕ} {σ : Type}
    (d : Fin (r+1) × Fin (s+1) ≃ σ) (k : Fin (r+1) × Fin (s+1)) :
    MvPolynomial {l // l ≠ d k} ℂ →ₐ[ℂ] MvPolynomial (productChartVars k.1 k.2) ℂ :=
  aeval (segreValue k ∘ d.symm ∘ Subtype.val)

private theorem segreEval_surjective {r s : ℕ} {σ : Type}
    (d : Fin (r+1) × Fin (s+1) ≃ σ) (k : Fin (r+1) × Fin (s+1)) :
    Function.Surjective (segreEval d k) := by
  have htop : (segreEval d k).range = ⊤ := by
    apply top_unique
    rw [← MvPolynomial.adjoin_range_X]
    apply Algebra.adjoin_le
    rintro _ ⟨a, rfl⟩
    change ∃ p, segreEval d k p = X a
    cases a with
    | inl a =>
      refine ⟨X ⟨d (a,k.2), fun h => a.2 (congrArg Prod.fst (d.injective h))⟩, ?_⟩
      simp [segreEval, segreValue, productLeft, productRight_self, polyCoordinate, a.2]
    | inr a =>
      refine ⟨X ⟨d (k.1,a), fun h => a.2 (congrArg Prod.snd (d.injective h))⟩, ?_⟩
      simp [segreEval, segreValue, productRight, productLeft_self, polyCoordinate, a.2]
  intro p
  have hp : p ∈ (segreEval d k).range := by rw [htop]; trivial
  exact hp

private theorem segre_preimage {r s : ℕ} {σ : Type} [Fintype σ]
    (d : Fin (r+1) × Fin (s+1) ≃ σ) (k : Fin (r+1) × Fin (s+1)) :
    segreMap d ⁻¹ᵁ (chartι (d k)).opensRange = (productChart k.1 k.2).opensRange := by
  ext x
  obtain ⟨i, j, y, rfl⟩ := productChart_cover x
  have H (p : Fin (r+1) × Fin (s+1)) :
      segreValue p p = 1 := by simp [segreValue, productLeft_self, productRight_self]
  have hs : evaluatedChart (d (i,j)) (segreValue (i,j) ∘ d.symm) ⁻¹ᵁ
      Proj.basicOpen (grading σ) (X (d k)) = PrimeSpectrum.basicOpen (segreValue (i,j) k) := by
    rw [evaluatedChart_preimage (d (i,j)) (d k) (segreValue (i,j) ∘ d.symm)
      (by simpa using H (i,j)), Function.comp_apply, Equiv.symm_apply_apply]
  have hl := congrArg (fun q => y ∈ q)
    (evaluatedChart_preimage i k.1 (productLeft i j) (productLeft_self i j))
  have hr := congrArg (fun q => y ∈ q)
    (evaluatedChart_preimage j k.2 (productRight i j) (productRight_self i j))
  change (segreMap d (productChart i j y) ∈ (chartι (d k)).opensRange) ↔
    productChart i j y ∈ Set.range (productChart k.1 k.2)
  rw [chartι_opensRange, productChart_range]
  change ((productChart i j ≫ segreMap d) y ∈ Proj.basicOpen _ (X (d k))) ↔
    ((productChart i j ≫ pullback.fst _ _) y ∈ (chartι k.1).opensRange ∧
      (productChart i j ≫ pullback.snd _ _) y ∈ (chartι k.2).opensRange)
  rw [productChart_segre, productChart_fst_eval, productChart_snd_eval,
    chartι_opensRange, chartι_opensRange]
  have hS : ((evaluatedChart (d (i,j)) (segreValue (i,j) ∘ d.symm)) y ∈
      Proj.basicOpen _ (X (d k))) ↔ y ∈ PrimeSpectrum.basicOpen (segreValue (i,j) k) := by
    change y ∈ evaluatedChart (d (i,j)) (segreValue (i,j) ∘ d.symm) ⁻¹ᵁ
      Proj.basicOpen (grading σ) (X (d k)) ↔ _
    rw [hs]
    rfl
  exact hS.trans <|
    (by rw [segreValue, PrimeSpectrum.basicOpen_mul]; rfl :
      y ∈ PrimeSpectrum.basicOpen (segreValue (i,j) k) ↔
        y ∈ PrimeSpectrum.basicOpen (productLeft i j k.1) ∧
        y ∈ PrimeSpectrum.basicOpen (productRight i j k.2)).trans
      ((Iff.of_eq hl).and (Iff.of_eq hr)).symm

private theorem segre_isPullback {r s : ℕ} {σ : Type} [Fintype σ]
    (d : Fin (r+1) × Fin (s+1) ≃ σ) (k : Fin (r+1) × Fin (s+1)) :
    IsPullback (Spec.map (CommRingCat.ofHom (segreEval d k).toRingHom))
      (productChart k.1 k.2) (chartι (d k)) (segreMap d) :=
  IsOpenImmersion.isPullback _ _ _ _ (productChart_segre d k.1 k.2) (segre_preimage d k)

private noncomputable def polynomialProjectiveCover (σ : Type) [Fintype σ] :
    (Proj (grading σ)).OpenCover where
  I₀ := σ
  X k := Spec (CommRingCat.of (MvPolynomial {l // l ≠ k} ℂ))
  f k := chartι k
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun k => inferInstance⟩
    have h := Proj.iSup_basicOpen_eq_top' (grading σ) X
      (fun k => ⟨1, X_mem k⟩) (adjoin_gradeZero_X _)
    obtain ⟨k, hk⟩ := Opens.mem_iSup.mp (h.ge (show x ∈ ⊤ from trivial))
    exact ⟨k, by change x ∈ (chartι k).opensRange; rw [chartι_opensRange]; exact hk⟩

private instance segre_closed {r s : ℕ} {σ : Type} [Fintype σ]
    (d : Fin (r+1) × Fin (s+1) ≃ σ) : IsClosedImmersion (segreMap d) := by
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsClosedImmersion)
    (polynomialProjectiveCover σ)).mpr
  intro l
  obtain ⟨k, rfl⟩ := d.surjective l
  let e := (segre_isPullback d k).flip.isoPullback
  have hh : e.hom ≫ (polynomialProjectiveCover _).pullbackHom (segreMap d) (d k) =
      Spec.map (CommRingCat.ofHom (segreEval d k).toRingHom) :=
    (segre_isPullback d k).flip.isoPullback_hom_snd
  haveI : IsClosedImmersion (e.hom ≫
      (polynomialProjectiveCover _).pullbackHom (segreMap d) (d k)) :=
    hh ▸ IsClosedImmersion.spec_of_surjective _ (segreEval_surjective d k)
  exact (MorphismProperty.cancel_left_of_respectsIso (@IsClosedImmersion) e.hom _).mp inferInstance

private theorem evaluatedChart_base {σ : Type} [Fintype σ] {R : Type}
    [CommRing R] [Algebra ℂ R] (i : σ) (a : σ → R) :
    evaluatedChart i a ≫ projectivePolynomialBase σ =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) := by
  rw [evaluatedChart, Category.assoc, chartι_base, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext <| RingHom.ext fun c => (aeval (a ∘ Subtype.val)).commutes c

section
open HomogeneousIdeal

private noncomputable def gradedRename {σ τ : Type} (e : σ → τ) :
    grading σ →+*ᵍ grading τ where
  toRingHom := (rename e).toRingHom
  map_mem := fun hx => IsHomogeneous.rename_isHomogeneous hx

private theorem gradedRename_irrelevant {σ τ : Type} (e : σ ≃ τ) :
    irrelevant (grading τ) ≤ (irrelevant (grading σ)).map (gradedRename e) := by
  apply toIdeal_le_toIdeal_iff.mp
  apply (toIdeal_irrelevant_le _).mpr
  intro n hn p hp
  have hmem := mem_irrelevant_of_mem (grading σ) hn
    (show rename e.symm p ∈ grading σ n from IsHomogeneous.rename_isHomogeneous hp)
  have h := Ideal.mem_map_of_mem (gradedRename e).toRingHom hmem
  change rename e (rename e.symm p) ∈ _ at h
  rw [rename_rename, e.self_comp_symm, rename_id_apply] at h
  exact h

private theorem gradedRename_comp {σ τ : Type} (e : σ ≃ τ) :
    (gradedRename e.symm).comp (gradedRename e) = .id (grading σ) := by
  apply GradedRingHom.ext
  intro p
  change rename e.symm (rename e p) = p
  rw [rename_rename, e.symm_comp_self, rename_id_apply]

private theorem projMap_congr {σ τ : Type} (f g : grading σ →+*ᵍ grading τ)
    (hf : irrelevant (grading τ) ≤ (irrelevant (grading σ)).map f)
    (hg : irrelevant (grading τ) ≤ (irrelevant (grading σ)).map g)
    (h : f = g) : Proj.map f hf = Proj.map g hg := by
  subst g
  rfl

private noncomputable def projectiveReindex {σ τ : Type} (e : σ ≃ τ) :
    Proj (grading τ) ≅ Proj (grading σ) where
  hom := Proj.map (gradedRename e) (gradedRename_irrelevant e)
  inv := Proj.map (gradedRename e.symm) (gradedRename_irrelevant e.symm)
  hom_inv_id := by
    rw [← Proj.map_comp]
    have h : (gradedRename e).comp (gradedRename e.symm) = .id (grading τ) := by
      simpa only [Equiv.symm_symm] using gradedRename_comp e.symm
    exact (projMap_congr _ _ _ (by simp) h).trans Proj.map_id
  inv_hom_id := by
    rw [← Proj.map_comp]
    exact (projMap_congr _ _ _ (by simp) (gradedRename_comp e)).trans Proj.map_id

private theorem projectiveReindex_base {σ τ : Type} (e : σ ≃ τ) :
    (projectiveReindex e).hom ≫ projectivePolynomialBase σ = projectivePolynomialBase τ := by
  let f := gradedRename e
  let h := gradedRename_irrelevant e
  apply (Proj.mapAffineOpenCover f h).openCover.hom_ext _ _
  intro a
  let d : ℕ := a.1
  let p : MvPolynomial σ ℂ := a.2
  have hp : p ∈ grading σ d := a.2.2
  have hd : 0 < d := a.1.2
  change Proj.awayι (grading τ) (f p) (f.2 hp) hd ≫ Proj.map f h ≫
    projectivePolynomialBase σ =
      Proj.awayι (grading τ) (f p) (f.2 hp) hd ≫ projectivePolynomialBase τ
  rw [Proj.awayι_comp_map_assoc f h hd p hp]
  simp only [projectivePolynomialBase, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  change Away.map f p (algebraMap (grading σ 0) (Away (grading σ) p) (gradeZeroC σ c)) =
    algebraMap (grading τ 0) (Away (grading τ) (f p)) (gradeZeroC τ c)
  let a₀ : NumDenSameDeg (grading σ) (Submonoid.powers p) :=
    ⟨0, gradeZeroC σ c, 1, one_mem _⟩
  let b₀ : NumDenSameDeg (grading τ) (Submonoid.powers (f p)) :=
    ⟨0, gradeZeroC τ c, 1, one_mem _⟩
  change Away.map f p (HomogeneousLocalization.mk a₀) =
    HomogeneousLocalization.mk b₀
  rw [Away.map, HomogeneousLocalization.map_mk]
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk]
  let denominator : Submonoid.powers (f p) :=
    ⟨rename e 1, by
      rw [map_one]
      exact one_mem _⟩
  change Localization.mk (f (gradeZeroC σ c : MvPolynomial σ ℂ)) denominator =
    Localization.mk (gradeZeroC τ c : MvPolynomial τ ℂ) (1 : Submonoid.powers (f p))
  have hden : denominator = 1 := Subtype.ext (map_one (rename (R := ℂ) e))
  rw [hden, gradeZeroC_apply, gradeZeroC_apply]
  change Localization.mk (rename e (C c)) (1 : Submonoid.powers (f p)) =
    Localization.mk (C c) 1
  rw [rename_C]

end

private theorem integral_of_common_chart_point {X : Scheme.{0}} [IsReduced X]
    (cov : X.OpenCover) (h : ∀ i, IsIntegral (cov.X i))
    (i₀ : cov.I₀) (x₀ : X) (hx : ∀ i, x₀ ∈ Set.range (cov.f i)) :
    IsIntegral X := by
  have hirr (i : cov.I₀) : IsIrreducible (Set.range (cov.f i)) := by
    letI : IsIntegral (cov.X i) := h i
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ (cov.f i).continuous.continuousOn
  have hd : closure (Set.range (cov.f i₀)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    let i := cov.idx x
    have hi : x ∈ Set.range (cov.f i) := cov.covers x
    refine closure_mono Set.inter_subset_right
      (subset_closure_inter_of_isPreirreducible_of_isOpen (hirr i).2
        (cov.f i₀).isOpenEmbedding.isOpen_range ⟨x₀, hx i, hx i₀⟩ hi)
  letI : IrreducibleSpace X := (irreducibleSpace_def X).mpr (by
    change IsIrreducible (Set.univ : Set X)
    rw [← hd]
    exact (hirr i₀).closure)
  exact isIntegral_of_irreducibleSpace_of_isReduced X

open TopologicalSpace

private def scrollColCode : ScrollCols → Fin 5
  | none => 4
  | some (k,l) => ⟨2*k.val + l.val, by have := k.isLt; have := l.isLt; omega⟩

private def scrollColDecode : Fin 5 → ScrollCols :=
  ![some (0,0), some (0,1), some (1,0), some (1,1), none]

private def scrollCol : ScrollCols ≃ Fin 5 where
  toFun := scrollColCode
  invFun := scrollColDecode
  left_inv := by
    rintro (_ | ⟨k,l⟩)
    · rfl
    · fin_cases k <;> fin_cases l <;> rfl
  right_inv := by intro k; fin_cases k <;> rfl

private def scrollIndex : Fin 2 × Fin 5 ≃ ScrollIdx :=
  Equiv.prodCongr (Equiv.refl _) scrollCol.symm

private abbrev ScrollAffine (j : Option (Fin 2)) := MvPolynomial (ScrollChartVars j) ℂ

private noncomputable def scrollRow (i : Fin 2) (j : Option (Fin 2))
    (r : Fin 2) : ScrollAffine j :=
  if r = i then 1 else X none

private noncomputable def scrollColumn (i : Fin 2) (j : Option (Fin 2))
    (c : ScrollCols) : ScrollAffine j :=
  match c with
  | none => scrollParameter j none
  | some (k,l) => scrollRow i j l * scrollParameter j (some k)

private noncomputable def scrollChartRight (i : Fin 2) (j : Option (Fin 2))
    (a : Fin 5) : ScrollAffine j :=
  scrollColumn i j (scrollCol.symm a)

private def scrollRightPivot (i : Fin 2) (j : Option (Fin 2)) : Fin 5 :=
  scrollCol (scrollPivot i j).2

private theorem scrollRightPivot_index (i : Fin 2) (j : Option (Fin 2)) :
    scrollIndex (i, scrollRightPivot i j) = scrollPivot i j := by
  simp [scrollIndex, scrollRightPivot, scrollPivot]

private theorem scrollChartRight_pivot (i : Fin 2) (j : Option (Fin 2)) :
    scrollChartRight i j (scrollRightPivot i j) = 1 := by
  cases j <;> simp [scrollChartRight, scrollRightPivot, scrollPivot, scrollColumn,
    scrollParameter, scrollRow]

private noncomputable def scrollProductEval (i : Fin 2) (j : Option (Fin 2)) :
    MvPolynomial (productChartVars i (scrollRightPivot i j)) ℂ →ₐ[ℂ] ScrollAffine j :=
  aeval (Sum.elim (scrollRow i j ∘ Subtype.val) (scrollChartRight i j ∘ Subtype.val))

private noncomputable def scrollProductSpec (i : Fin 2) (j : Option (Fin 2)) :
    Spec (CommRingCat.of (ScrollAffine j)) ⟶ productProjective 1 4 :=
  Spec.map (CommRingCat.ofHom (scrollProductEval i j).toRingHom) ≫
    productChart i (scrollRightPivot i j)

private theorem scrollProductEval_left (i : Fin 2) (j : Option (Fin 2)) (k : Fin 2) :
    scrollProductEval i j (productLeft i (scrollRightPivot i j) k) = scrollRow i j k := by
  by_cases h : k = i
  · simp [h, productLeft_self, scrollRow]
  · simp [productLeft, polyCoordinate, h, scrollProductEval]

private theorem scrollProductEval_right (i : Fin 2) (j : Option (Fin 2)) (k : Fin 5) :
    scrollProductEval i j (productRight i (scrollRightPivot i j) k) =
      scrollChartRight i j k := by
  by_cases h : k = scrollRightPivot i j
  · simp [h, productRight_self, scrollChartRight_pivot]
  · simp [productRight, polyCoordinate, h, scrollProductEval]

private theorem scrollProductSpec_snd (i : Fin 2) (j : Option (Fin 2)) :
    scrollProductSpec i j ≫ pullback.snd _ _ =
      evaluatedChart (scrollRightPivot i j) (scrollChartRight i j) := by
  rw [scrollProductSpec, Category.assoc, productChart_snd_eval]
  exact (evaluatedChart_comp (scrollProductEval i j) (scrollRightPivot i j) _).trans
    (congrArg (evaluatedChart (scrollRightPivot i j)) (funext (scrollProductEval_right i j)))

private theorem scrollProductSpec_fst (i : Fin 2) (j : Option (Fin 2)) :
    scrollProductSpec i j ≫ pullback.fst _ _ =
      evaluatedChart i (scrollRow i j) := by
  rw [scrollProductSpec, Category.assoc, productChart_fst_eval]
  exact (evaluatedChart_comp (scrollProductEval i j) (i) _).trans
    (congrArg (evaluatedChart (i)) (funext (scrollProductEval_left i j)))

private theorem scrollParam_X (i : Fin 2) (j : Option (Fin 2)) (k : ScrollIdx) :
    scrollParam i j (X k) = scrollRow i j k.1 * scrollColumn i j k.2 := by
  obtain ⟨r,c⟩ := k
  cases c <;> simp [scrollParam, scrollColumn, scrollRow]

private theorem scrollChartIncl_eval (i : Fin 2) (j : Option (Fin 2)) :
    scrollChartIncl i j ≫ chartι (scrollPivot i j) =
      evaluatedChart (scrollPivot i j) (fun a => scrollParam i j (X a)) := by
  have e : scrollChartEval i j = aeval ((fun a => scrollParam i j (X a)) ∘ Subtype.val) := by
    apply MvPolynomial.algHom_ext
    intro a
    simp [scrollChartEval]
  rw [scrollChartIncl, evaluatedChart, e]

private theorem scrollProductSpec_segre (i : Fin 2) (j : Option (Fin 2)) :
    scrollProductSpec i j ≫ segreMap scrollIndex =
      scrollChartIncl i j ≫ chartι (scrollPivot i j) := by
  rw [scrollProductSpec, Category.assoc, productChart_segre]
  calc
    _ = evaluatedChart (scrollIndex (i, scrollRightPivot i j))
        (scrollProductEval i j ∘ (segreValue (i, scrollRightPivot i j) ∘ scrollIndex.symm)) :=
      evaluatedChart_comp (scrollProductEval i j) _ _
    _ = evaluatedChart (scrollPivot i j) (fun k => scrollParam i j (X k)) := by
      rw [scrollRightPivot_index]
      congr 1
      funext k
      simp only [Function.comp_apply, segreValue, map_mul, scrollProductEval_left,
        scrollProductEval_right, scrollParam_X]
      rcases k with ⟨k,l⟩
      simp [scrollIndex, scrollChartRight]
    _ = _ := scrollChartIncl_eval i j |>.symm

private noncomputable abbrev scrollBigProduct := productProjective 1 4

private noncomputable def scrollProduct : scrollScheme ⟶ scrollBigProduct :=
  IsClosedImmersion.lift (segreMap scrollIndex) scrollIdeal.subschemeι (by
    let S : Closeds (Proj (grading ScrollIdx)) :=
      ⟨Set.range (segreMap scrollIndex), (segreMap scrollIndex).isClosedMap.isClosed_range⟩
    haveI (i : (productOpenCover 1 4).I₀) : IsReduced ((productOpenCover 1 4).X i) := by
      change IsReduced (Spec (CommRingCat.of (MvPolynomial (productChartVars i.1 i.2) ℂ)))
      exact (affine_isReduced_iff _).2 inferInstance
    letI : IsReduced scrollBigProduct := IsReduced.of_openCover _ (productOpenCover 1 4)
    rw [reducedImmersion_ker (segreMap scrollIndex) S rfl]
    apply vanishingIdeal_lift_le
    rintro _ ⟨x, rfl⟩
    obtain ⟨i,j,y,rfl⟩ := scrollChart_cover x
    have h := (scrollChart_isPullback i j).w
    refine ⟨scrollProductSpec i j y, ?_⟩
    exact congrArg (fun f => f y) ((scrollProductSpec_segre i j).trans h))

private theorem scrollProduct_segre :
    scrollProduct ≫ segreMap scrollIndex = scrollIdeal.subschemeι :=
  IsClosedImmersion.lift_fac _ _ _

private instance : IsClosedImmersion scrollProduct := by
  letI : IsClosedImmersion (scrollProduct ≫ segreMap scrollIndex) :=
    scrollProduct_segre ▸ inferInstance
  exact IsClosedImmersion.of_comp_isClosedImmersion _ (segreMap scrollIndex)

private theorem scrollChart_product (i : Fin 2) (j : Option (Fin 2)) :
    scrollChart i j ≫ scrollProduct = scrollProductSpec i j := by
  rw [← cancel_mono (segreMap scrollIndex), Category.assoc, scrollProduct_segre,
    scrollProductSpec_segre, (scrollChart_isPullback i j).w]

private theorem evaluatedChart_basicOpen {σ : Type} [Fintype σ] {R : Type}
    [CommRing R] [Algebra ℂ R] (i : σ) (a : σ → R) (hi : a i = 1)
    (p : MvPolynomial σ ℂ) {d : ℕ} (hd : 0 < d) (hp : p ∈ grading σ d) :
    evaluatedChart i a ⁻¹ᵁ Proj.basicOpen (grading σ) p = PrimeSpectrum.basicOpen (aeval a p) := by
  classical
  rw [evaluatedChart, Scheme.Hom.comp_preimage, chartι_preimage_basicOpen i p hd hp]
  change TopologicalSpace.Opens.comap
    ⟨PrimeSpectrum.comap (aeval (a ∘ Subtype.val)).toRingHom, PrimeSpectrum.continuous_comap _⟩
    (PrimeSpectrum.basicOpen (chartSubst i p)) = _
  rw [PrimeSpectrum.comap_basicOpen]
  congr 1
  have h : (aeval (a ∘ Subtype.val)).comp (chartSubst i) = aeval a := by
    apply MvPolynomial.algHom_ext
    intro k
    by_cases hk : k = i
    · subst k
      simp [chartSubst_pivot, hi]
    · simp [chartSubst, hk]
  exact DFunLike.congr_fun h p

private theorem evaluatedChart_mem_ideal {σ : Type} [Fintype σ] {R : Type}
    [CommRing R] [Algebra ℂ R] (i : σ) (a : σ → R) (hi : a i = 1)
    (x : PrimeSpectrum R) (p : MvPolynomial σ ℂ) {d : ℕ} (hd : 0 < d) (hp : p ∈ grading σ d) :
    p ∈ (evaluatedChart i a x).asHomogeneousIdeal ↔ aeval a p ∈ x.asIdeal := by
  apply not_iff_not.mp
  change evaluatedChart i a x ∈ Proj.basicOpen (grading σ) p ↔
    x ∈ PrimeSpectrum.basicOpen (aeval a p)
  change x ∈ evaluatedChart i a ⁻¹ᵁ Proj.basicOpen (grading σ) p ↔ _
  rw [evaluatedChart_basicOpen i a hi p hd hp]
  exact Iff.rfl

private theorem scrollChartRight_quadric (i : Fin 2) (j : Option (Fin 2)) :
    aeval (scrollChartRight i j) quadricPolynomial = 0 := by
  simp only [quadricPolynomial, map_sub, map_mul, aeval_X]
  change scrollColumn i j (some (0,0)) * scrollColumn i j (some (1,1)) -
    scrollColumn i j (some (0,1)) * scrollColumn i j (some (1,0)) = 0
  simp only [scrollColumn]
  ring

private instance projectiveSpaceBase_qc (k : ℕ) : QuasiCompact (projectiveSpaceToBase k) := by
  let cov := polynomialProjectiveCover (Fin (k+1))
  letI : Finite cov.I₀ := inferInstanceAs (Finite (Fin (k+1)))
  letI (i : cov.I₀) : CompactSpace (cov.X i) := by
    change CompactSpace (PrimeSpectrum (MvPolynomial {j : Fin (k+1) // j ≠ i} ℂ))
    infer_instance
  letI : CompactSpace (projectiveSpace k) := cov.compactSpace
  exact quasiCompact_of_compactSpace _

private noncomputable def scrollQuadric : scrollScheme ⟶ quadricCone :=
  IsClosedImmersion.lift quadricIdeal.subschemeι (scrollProduct ≫ pullback.snd _ _) (by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    apply vanishingIdeal_lift_le
    rintro _ ⟨x,rfl⟩
    obtain ⟨i,j,y,rfl⟩ := scrollChart_cover x
    have H : scrollChart i j ≫ scrollProduct ≫ pullback.snd _ _ =
        evaluatedChart (scrollRightPivot i j) (scrollChartRight i j) := by
      rw [← Category.assoc, scrollChart_product, scrollProductSpec_snd]
    change (scrollChart i j ≫ scrollProduct ≫ pullback.snd _ _) y ∈ quadricLocus
    rw [H]
    intro p hp
    have hp' : p = quadricPolynomial := hp
    subst p
    apply (evaluatedChart_mem_ideal _ _ (scrollChartRight_pivot i j) y _ (by decide)
      quadricPolynomial_homogeneous).mpr
    rw [scrollChartRight_quadric]
    exact Ideal.zero_mem _)

private theorem scrollQuadric_ι :
    scrollQuadric ≫ quadricIdeal.subschemeι = scrollProduct ≫ pullback.snd _ _ :=
  IsClosedImmersion.lift_fac _ _ _

private noncomputable def scrollIncidence : scrollScheme ⟶
    pullback (projectiveSpaceToBase 1) quadricBase :=
  pullback.lift (scrollProduct ≫ pullback.fst _ _) scrollQuadric (by
    rw [Category.assoc, pullback.condition]
    change _ = scrollQuadric ≫ quadricIdeal.subschemeι ≫ projectiveSpaceToBase 4
    rw [← Category.assoc scrollQuadric, scrollQuadric_ι, Category.assoc])

private theorem scrollIncidence_snd : scrollIncidence ≫ pullback.snd _ _ = scrollQuadric :=
  pullback.lift_snd _ _ _

private instance : IsClosedImmersion scrollIncidence := by
  let p := projectiveSpaceToBase 1
  let m : pullback p quadricBase ⟶ scrollBigProduct :=
    pullback.lift (pullback.fst p quadricBase)
      (pullback.snd p quadricBase ≫ quadricIdeal.subschemeι) (by
        rw [Category.assoc, ← pullback.condition])
  have hm₁ : m ≫ pullback.fst _ _ = pullback.fst p quadricBase := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd _ _ = pullback.snd p quadricBase ≫ quadricIdeal.subschemeι :=
    pullback.lift_snd _ _ _
  have hs : IsPullback (pullback.snd p quadricBase) m quadricIdeal.subschemeι
      (pullback.snd (projectiveSpaceToBase 1) (projectiveSpaceToBase 4)) := by
    have h := IsPullback.of_hasPullback p quadricBase
    have h' : IsPullback (m ≫ pullback.fst _ _) (pullback.snd p quadricBase) p
        (quadricIdeal.subschemeι ≫ projectiveSpaceToBase 4) := hm₁.symm ▸ h
    exact (h'.of_right hm₂ (IsPullback.of_hasPullback p (projectiveSpaceToBase 4))).flip
  letI : IsClosedImmersion m := MorphismProperty.of_isPullback hs
    (show IsClosedImmersion quadricIdeal.subschemeι from inferInstance)
  have h : scrollIncidence ≫ m = scrollProduct := by
    apply pullback.hom_ext
    · rw [Category.assoc, hm₁]
      exact pullback.lift_fst _ _ _
    · rw [Category.assoc, hm₂, ← Category.assoc scrollIncidence, scrollIncidence_snd, scrollQuadric_ι]
  letI : IsClosedImmersion (scrollIncidence ≫ m) := h ▸ inferInstance
  exact IsClosedImmersion.of_comp_isClosedImmersion _ m

private noncomputable def quadricCoverEval (k i : Fin 2) :
    MvPolynomial {a : Fin 5 // a ≠ scrollRightPivot i (some k)} ℂ →ₐ[ℂ]
      ScrollAffine (some k) :=
  aeval (scrollChartRight i (some k) ∘ Subtype.val)

private theorem scrollCol_pivot (k i : Fin 2) :
    scrollRightPivot i (some k) = scrollCol (some (k,i)) := rfl

private theorem quadricCoverEval_surjective (k i : Fin 2) :
    Function.Surjective (quadricCoverEval k i) := by
  have htop : (quadricCoverEval k i).range = ⊤ := by
    apply top_unique
    rw [← MvPolynomial.adjoin_range_X]
    apply Algebra.adjoin_le
    rintro _ ⟨a, rfl⟩
    change ∃ p, quadricCoverEval k i p = X a
    cases a with
    | none =>
      have hne : scrollCol (some (k,scrollOpp i)) ≠ scrollRightPivot i (some k) := by
        rw [scrollCol_pivot, ne_eq, scrollCol.apply_eq_iff_eq]
        simpa using scrollOpp_ne i
      refine ⟨X ⟨_, hne⟩, ?_⟩
      simp [quadricCoverEval, scrollChartRight, scrollColumn, scrollRow, scrollOpp_ne,
        scrollParameter]
    | some a =>
      let c : ScrollCols := a.val.map (fun l => (l,i))
      have hc : scrollCol c ≠ scrollRightPivot i (some k) := by
        rw [scrollCol_pivot, ne_eq, scrollCol.apply_eq_iff_eq]
        intro he
        apply a.2
        simpa [c] using congrArg (Option.map Prod.fst) he
      refine ⟨X ⟨_, hc⟩, ?_⟩
      simp only [quadricCoverEval, aeval_X, Function.comp_apply, Subtype.coe_mk,
        scrollChartRight, Equiv.symm_apply_apply]
      obtain ⟨q, hq⟩ := a
      cases q <;> simp [c, scrollColumn, scrollRow, scrollParameter, hq]
  intro p
  have hp : p ∈ (quadricCoverEval k i).range := by rw [htop]; trivial
  exact hp

private theorem quadricRatio_unique {R : Type} [CommRing R] (a : ScrollCols → R)
    (k i : Fin 2) (hp : a (some (k,i)) = 1)
    (hdet : a (some (0,0)) * a (some (1,1)) =
      a (some (0,1)) * a (some (1,0))) (l j : Fin 2) :
    a (some (l,j)) =
      (if j = i then 1 else a (some (k,scrollOpp i))) * a (some (l,i)) := by
  fin_cases k <;> fin_cases i <;> fin_cases l <;> fin_cases j <;>
    simp [scrollOpp] at hp ⊢ <;> simp only [hp, one_mul, mul_one] at hdet ⊢ <;>
    first
    | rfl
    | exact hdet
    | exact hdet.symm
    | exact hdet.trans (mul_comm _ _)
    | exact hdet.symm.trans (mul_comm _ _)

private noncomputable def quadricCoverIncl (k i : Fin 2) :
    Spec (CommRingCat.of (ScrollAffine (some k))) ⟶
    Spec (CommRingCat.of (MvPolynomial {a : Fin 5 // a ≠ scrollRightPivot i (some k)} ℂ)) :=
  Spec.map (CommRingCat.ofHom (quadricCoverEval k i).toRingHom)

private instance (k i : Fin 2) : IsClosedImmersion (quadricCoverIncl k i) :=
  IsClosedImmersion.spec_of_surjective _ (quadricCoverEval_surjective k i)

set_option maxHeartbeats 1500000 in
private theorem quadricCover_range (k i : Fin 2) :
    Set.range (quadricCoverIncl k i) =
      projectiveChart (scrollRightPivot i (some k)) ⁻¹' (quadricLocus : Set _) := by
  classical
  let p := scrollRightPivot i (some k)
  let B := MvPolynomial {a : Fin 5 // a ≠ p} ℂ
  let F : MvPolynomial (Fin 5) ℂ →ₐ[ℂ] B := @chartSubst _ (fun a b => Classical.propDecidable (a = b)) p
  have hF (a : Fin 5) : F (X a) = polyCoordinate p a := by
    change aeval (polyCoordinate p) (X a) = polyCoordinate p a
    exact aeval_X _ _
  have he (x : PrimeSpectrum B) :
      projectiveChart p x ∈ quadricLocus ↔ F quadricPolynomial ∈ x.asIdeal := by
    have h := chartι_preimage_basicOpen p quadricPolynomial
      (d := 2) (by decide) quadricPolynomial_homogeneous
    have hh : x ∈ chartι p ⁻¹ᵁ Proj.basicOpen (grading (Fin 5)) quadricPolynomial ↔
        x ∈ PrimeSpectrum.basicOpen (F quadricPolynomial) := by
      rw [h]
      exact Iff.rfl
    change chartι p x ∈ Proj.basicOpen (grading (Fin 5)) quadricPolynomial ↔ _ at hh
    rw [Proj.mem_basicOpen, PrimeSpectrum.mem_basicOpen] at hh
    change (projectiveChart p x : ProjectiveSpectrum (grading (Fin 5))) ∈
      ProjectiveSpectrum.zeroLocus _ {quadricPolynomial} ↔ _
    exact (ProjectiveSpectrum.mem_zeroLocus _ _ _).trans
      (Set.singleton_subset_iff.trans (not_iff_not.mp hh))
  have hEval : (quadricCoverEval k i).comp F = aeval (scrollChartRight i (some k)) := by
    apply MvPolynomial.algHom_ext
    intro a
    change quadricCoverEval k i (F (X a)) = _
    rw [hF, aeval_X]
    by_cases h : a = p
    · subst a
      simp [polyCoordinate_self, p, scrollChartRight_pivot]
    · simp [polyCoordinate, h, quadricCoverEval]
  change Set.range (PrimeSpectrum.comap (quadricCoverEval k i).toRingHom) = _
  rw [range_comap_of_surjective _ _ (quadricCoverEval_surjective k i)]
  ext x
  change x ∈ PrimeSpectrum.zeroLocus _ ↔ projectiveChart p x ∈ quadricLocus
  rw [he]
  constructor
  · intro hx
    apply (PrimeSpectrum.mem_zeroLocus _ _).mp hx
    apply RingHom.mem_ker.mpr
    have h := DFunLike.congr_fun hEval quadricPolynomial
    exact h.trans (scrollChartRight_quadric i (some k))
  · intro hx
    let Q := Ideal.Quotient.mk x.asIdeal
    let a : ScrollCols → B ⧸ x.asIdeal := fun c => Q (F (X (scrollCol c)))
    have hp : a (some (k,i)) = 1 := by
      change Q (F (X p)) = 1
      simp [hF, polyCoordinate_self]
    have hd : a (some (0,0)) * a (some (1,1)) =
        a (some (0,1)) * a (some (1,0)) := by
      apply sub_eq_zero.mp
      have h := Ideal.Quotient.eq_zero_iff_mem.mpr hx
      simpa only [a, quadricPolynomial, map_sub, map_mul, show scrollCol (some (0,0)) = 0 by rfl,
        show scrollCol (some (0,1)) = 1 by rfl, show scrollCol (some (1,0)) = 2 by rfl,
        show scrollCol (some (1,1)) = 3 by rfl] using h
    let t : ScrollAffine (some k) →ₐ[ℂ] B ⧸ x.asIdeal :=
      aeval (fun
        | none => a (some (k,scrollOpp i))
        | some l => a (l.val.map fun j => (j,i)))
    have ht (l : Option (Fin 2)) :
        t (scrollParameter (some k) l) = a (l.map fun j => (j,i)) := by
      by_cases hl : l = some k
      · subst l
        simp [scrollParameter, hp]
      · simp [scrollParameter, hl, t]
    have ht' (j : Fin 2) :
        t (scrollRow i (some k) j) = if j = i then 1 else a (some (k,scrollOpp i)) := by
      by_cases h : j = i <;> simp [scrollRow, h, t]
    have hcomp : t.comp (quadricCoverEval k i) = Ideal.Quotient.mkₐ ℂ x.asIdeal := by
      apply MvPolynomial.algHom_ext
      intro b
      obtain ⟨b, hb⟩ := b
      obtain ⟨c, rfl⟩ := scrollCol.surjective b
      change t (quadricCoverEval k i (X ⟨scrollCol c,hb⟩)) = Q (X ⟨scrollCol c,hb⟩)
      rw [quadricCoverEval, aeval_X]
      rw [← show F (X (scrollCol c)) = X ⟨scrollCol c,hb⟩ by simp [hF, polyCoordinate, show scrollCol c ≠ p from hb]]
      change t (scrollChartRight i (some k) (scrollCol c)) = a c
      simp only [scrollChartRight, Equiv.symm_apply_apply]
      cases c with
      | none => exact ht none
      | some c =>
        obtain ⟨l,j⟩ := c
        simp only [scrollColumn, map_mul, ht, ht']
        exact (quadricRatio_unique a k i hp hd l j).symm
    apply (PrimeSpectrum.mem_zeroLocus _ _).mpr
    intro z hz
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Q z = 0
    have H := DFunLike.congr_fun hcomp z
    change t (quadricCoverEval k i z) = Q z at H
    rw [← H]
    have hz' : quadricCoverEval k i z = 0 := RingHom.mem_ker.mp hz
    rw [hz', map_zero]

private theorem quadricCover_isPullback_exists (k i : Fin 2) :
    ∃ e : Spec (CommRingCat.of (ScrollAffine (some k))) ⟶ quadricCone,
      IsPullback (quadricCoverIncl k i) e (projectiveChart (scrollRightPivot i (some k)))
        quadricIdeal.subschemeι :=
  closedChart_pullback _ _ _ (quadricCover_range k i)

private noncomputable abbrev quadricCoverChart (k i : Fin 2) :=
  (quadricCover_isPullback_exists k i).choose

private theorem quadricCover_isPullback (k i : Fin 2) :
    IsPullback (quadricCoverIncl k i) (quadricCoverChart k i)
      (projectiveChart (scrollRightPivot i (some k))) quadricIdeal.subschemeι :=
  (quadricCover_isPullback_exists k i).choose_spec

private instance (k i : Fin 2) : IsOpenImmersion (quadricCoverChart k i) :=
  MorphismProperty.of_isPullback (quadricCover_isPullback k i) inferInstance

private theorem scrollChart_quadric (k i : Fin 2) :
    scrollChart i (some k) ≫ scrollQuadric = quadricCoverChart k i := by
  apply (cancel_mono quadricIdeal.subschemeι).mp
  rw [Category.assoc, scrollQuadric_ι, ← Category.assoc, scrollChart_product, scrollProductSpec_snd,
    ← (quadricCover_isPullback k i).w]
  rfl

private theorem openRanges_of_pullback {A B C D : Scheme.{0}}
    {f : A ⟶ B} {e : A ⟶ C} {j : B ⟶ D} {g : C ⟶ D}
    [IsOpenImmersion e] [IsOpenImmersion j] (h : IsPullback f e j g) :
    e.opensRange = g ⁻¹ᵁ j.opensRange := by
  apply Opens.ext
  change Set.range e = _
  rw [← h.isoPullback_hom_snd]
  change Set.range ((pullback.snd j g : _ → _) ∘ h.isoPullback.hom) = _
  have hsur : Function.Surjective h.isoPullback.hom := h.isoPullback.hom.homeomorph.surjective
  exact (hsur.range_comp _).trans (Scheme.Pullback.range_snd j g)

private theorem scrollQuadric_open_preimage (k i : Fin 2) :
    scrollQuadric ⁻¹ᵁ (quadricCoverChart k i).opensRange = (scrollChart i (some k)).opensRange := by
  rw [openRanges_of_pullback (quadricCover_isPullback k i),
    openRanges_of_pullback (scrollChart_isPullback i (some k)), ← Scheme.Hom.comp_preimage,
    scrollQuadric_ι, ← scrollProduct_segre]
  ext x
  obtain ⟨r,j,y,rfl⟩ := scrollChart_cover x
  have hl : scrollChart r j ≫ scrollProduct ≫ pullback.snd _ _ =
      evaluatedChart (scrollRightPivot r j) (scrollChartRight r j) := by
    rw [← Category.assoc, scrollChart_product, scrollProductSpec_snd]
  have hr : scrollChart r j ≫ scrollProduct ≫ segreMap scrollIndex =
      evaluatedChart (scrollPivot r j) (fun k => scrollParam r j (X k)) := by
    rw [← Category.assoc, scrollChart_product, scrollProductSpec_segre]
    exact scrollChartIncl_eval r j
  change ((scrollChart r j ≫ scrollProduct ≫ pullback.snd _ _) y ∈
    (projectiveChart (scrollRightPivot i (some k))).opensRange) ↔
    ((scrollChart r j ≫ scrollProduct ≫ segreMap scrollIndex) y ∈
      (chartι (scrollPivot i (some k))).opensRange)
  rw [hl, hr, projectiveChart_opensRange, chartι_opensRange]
  change y ∈ evaluatedChart (scrollRightPivot r j) (scrollChartRight r j) ⁻¹ᵁ
      Proj.basicOpen _ (X (scrollRightPivot i (some k))) ↔
    y ∈ evaluatedChart (scrollPivot r j) (fun k => scrollParam r j (X k)) ⁻¹ᵁ
      Proj.basicOpen _ (X (scrollPivot i (some k)))
  rw [evaluatedChart_preimage _ _ _ (scrollChartRight_pivot r j),
    evaluatedChart_preimage (σ := ScrollIdx) (scrollPivot r j) (scrollPivot i (some k))
      (fun a : ScrollIdx => scrollParam r j (X a)) (scrollParam_pivot r j)]
  rw [scrollParam_X, PrimeSpectrum.basicOpen_mul]
  simp only [scrollChartRight, scrollRightPivot, Equiv.symm_apply_apply, scrollPivot]
  change (y ∈ PrimeSpectrum.basicOpen (scrollColumn r j (some (k,i)))) ↔
    y ∈ PrimeSpectrum.basicOpen (scrollRow r j i) ⊓
      PrimeSpectrum.basicOpen (scrollColumn r j (some (k,i)))
  have he : PrimeSpectrum.basicOpen (scrollColumn r j (some (k,i))) ≤
      PrimeSpectrum.basicOpen (scrollRow r j i) := by
    rw [scrollColumn, PrimeSpectrum.basicOpen_mul]
    exact inf_le_left
  exact ⟨fun h => ⟨he h,h⟩, fun h => h.2⟩

private theorem scroll_quadric_square (k i : Fin 2) :
    IsPullback (𝟙 _) (scrollChart i (some k)) (quadricCoverChart k i) scrollQuadric :=
  IsOpenImmersion.isPullback _ _ _ _ (by simp [scrollChart_quadric])
    (scrollQuadric_open_preimage k i)

private theorem isoOnCoveredOpen {X Z : Scheme.{0}} {f : X ⟶ Z} (U : Z.Opens)
    {I : Type} {A : I → Scheme.{0}} (a : ∀ i, A i ⟶ Z) (b : ∀ i, A i ⟶ X)
    [∀ i, IsOpenImmersion (a i)] (hu : (⨆ i, (a i).opensRange) = U)
    (h : ∀ i, IsPullback (𝟙 _) (b i) (a i) f) :
    IsIso (morphismRestrict f U) := by
  let a' (i : I) : A i ⟶ U.toScheme := IsOpenImmersion.lift U.ι (a i) (by
    rw [Scheme.Opens.range_ι]
    exact hu ▸ le_iSup (fun i => (a i).opensRange) i)
  have ha (i : I) : a' i ≫ U.ι = a i := IsOpenImmersion.lift_fac _ _ _
  haveI (i : I) : IsOpenImmersion (a' i) := by
    letI : IsOpenImmersion (a' i ≫ U.ι) := ha i ▸ inferInstance
    exact IsOpenImmersion.of_comp _ U.ι
  let cov : U.toScheme.OpenCover := {
    I₀ := I, X := A, f := a'
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      refine ⟨fun x => ?_, inferInstance⟩
      have hx : (x.val : Z) ∈ ⨆ i, (a i).opensRange := hu.symm ▸ x.2
      obtain ⟨i,y,hy⟩ := Opens.mem_iSup.mp hx
      exact ⟨i, y, U.ι.injective ((congrArg (fun g => g y) (ha i)).trans hy)⟩ }
  change (MorphismProperty.isomorphisms Scheme) (morphismRestrict f U)
  apply (IsZariskiLocalAtTarget.iff_of_openCover cov).mpr
  intro i
  let sq := isPullback_morphismRestrict f U
  let b' := sq.lift (a' i) (b i) (by rw [ha]; simpa using (h i).w)
  have hb₁ : b' ≫ morphismRestrict f U = a' i := sq.lift_fst _ _ _
  have hb₂ : b' ≫ (f ⁻¹ᵁ U).ι = b i := sq.lift_snd _ _ _
  have hh : IsPullback (𝟙 _) b' (a' i) (morphismRestrict f U) := by
    have hh' : IsPullback (𝟙 _) (b' ≫ (f ⁻¹ᵁ U).ι) (a' i ≫ U.ι) f := by
      simpa only [ha, hb₂] using h i
    exact hh'.of_bot (by simpa only [Category.id_comp] using hb₁.symm) sq
  let e := hh.flip.isoPullback
  have H : e.hom ≫ cov.pullbackHom (morphismRestrict f U) i = 𝟙 _ :=
    hh.flip.isoPullback_hom_snd
  haveI : IsIso (e.hom ≫ cov.pullbackHom (morphismRestrict f U) i) := H ▸ inferInstance
  exact (MorphismProperty.cancel_left_of_respectsIso
    (MorphismProperty.isomorphisms Scheme) e.hom _).mp inferInstance

private theorem scroll_quadric_iso :
    IsIso (morphismRestrict scrollQuadric quadricNonvertex) := by
  apply isoOnCoveredOpen quadricNonvertex
    (fun p : Fin 2 × Fin 2 => quadricCoverChart p.1 p.2)
    (fun p : Fin 2 × Fin 2 => scrollChart p.2 (some p.1))
  · apply Opens.ext
    apply Set.ext
    intro z
    change z ∈ (⨆ p : Fin 2 × Fin 2, (quadricCoverChart p.1 p.2).opensRange) ↔
      z ∈ quadricNonvertex
    rw [Opens.mem_iSup]
    have H (p : Fin 2 × Fin 2) :
        z ∈ (quadricCoverChart p.1 p.2).opensRange ↔ quadricIdeal.subschemeι z ∈
          Proj.basicOpen (grading (Fin 5)) (X (scrollRightPivot p.2 (some p.1))) := by
      rw [openRanges_of_pullback (quadricCover_isPullback _ _), projectiveChart_opensRange]
      exact Iff.rfl
    simp only [H]
    let w : Proj (grading (Fin 5)) := quadricIdeal.subschemeι z
    have hw : z ∈ quadricNonvertex ↔
        ∃ i : Fin 4, w ∈ Proj.basicOpen (grading (Fin 5)) (X i.castSucc) :=
      Opens.mem_iSup (x := w)
    rw [hw]
    constructor
    · rintro ⟨⟨k,i⟩, h⟩
      fin_cases k <;> fin_cases i
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
      · exact ⟨3,h⟩
    · rintro ⟨i,h⟩
      fin_cases i
      · exact ⟨(0,0),h⟩
      · exact ⟨(0,1),h⟩
      · exact ⟨(1,0),h⟩
      · exact ⟨(1,1),h⟩
  · intro p
    exact scroll_quadric_square p.1 p.2

private theorem scrollVertex_parameter (i : Fin 2) :
    ∃ h : Spec (CommRingCat.of (MvPolynomial {k : Fin 2 // k ≠ i} ℂ)) ⟶
      Spec (CommRingCat.of (ScrollAffine none)),
      h ≫ scrollChart i none ≫ scrollProduct ≫ pullback.fst _ _ = projectiveChart i ∧
      ∀ x, scrollQuadric (scrollChart i none (h x)) = quadricVertex := by
  let A := MvPolynomial {k : Fin 2 // k ≠ i} ℂ
  let φ : ScrollAffine none →ₐ[ℂ] A :=
    aeval (fun | none => X ⟨scrollOpp i, scrollOpp_ne i⟩ | some _ => 0)
  let h := Spec.map (CommRingCat.ofHom φ.toRingHom)
  refine ⟨h, ?_, ?_⟩
  · rw [← Category.assoc (scrollChart i none), scrollChart_product, scrollProductSpec_fst]
    change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ evaluatedChart i (scrollRow i none) = chartι i
    rw [evaluatedChart_comp, evaluatedChart]
    change _ ≫ chartι i = 𝟙 _ ≫ chartι i
    congr 1
    rw [← Spec.map_id]
    congr 1
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      change (aeval ((φ ∘ scrollRow i none) ∘ Subtype.val)) (C c) = C c
      rw [aeval_C]
      rfl
    · intro k
      have hk : (k : Fin 2) = scrollOpp i := by
        have hh := k.2
        fin_cases i <;> fin_cases k <;> simp_all [scrollOpp]
      have hn : scrollOpp i ≠ i := hk ▸ k.2
      simp [scrollRow, φ, hk, hn]
      exact congrArg X (Subtype.ext hk.symm)
  · intro x
    apply quadricNonvertex_compl.subset
    change ¬ scrollQuadric (scrollChart i none (h x)) ∈ quadricNonvertex
    intro hx
    have H : h ≫ scrollChart i none ≫ scrollQuadric ≫ quadricIdeal.subschemeι =
        evaluatedChart (scrollRightPivot i none) (φ ∘ scrollChartRight i none) := by
      rw [scrollQuadric_ι, ← Category.assoc (scrollChart i none), scrollChart_product,
        scrollProductSpec_snd]
      exact evaluatedChart_comp φ _ _
    change (h ≫ scrollChart i none ≫ scrollQuadric ≫ quadricIdeal.subschemeι) x ∈
      ⨆ k : Fin 4, Proj.basicOpen (grading (Fin 5)) (X k.castSucc) at hx
    rw [H] at hx
    change (evaluatedChart (scrollRightPivot i none) (φ ∘ scrollChartRight i none)) x ∈
      ⨆ k : Fin 4, Proj.basicOpen (grading (Fin 5)) (X k.castSucc) at hx
    rw [Opens.mem_iSup] at hx
    obtain ⟨k,hk⟩ := hx
    change x ∈ evaluatedChart (scrollRightPivot i none) (φ ∘ scrollChartRight i none) ⁻¹ᵁ
      Proj.basicOpen _ (X k.castSucc) at hk
    have hp : (φ ∘ scrollChartRight i none) (scrollRightPivot i none) = 1 := by
      simp [scrollChartRight_pivot]
    rw [evaluatedChart_preimage _ _ _ hp] at hk
    have hk0 : (φ ∘ scrollChartRight i none) k.castSucc = 0 := by
      fin_cases k
      · change φ (scrollColumn i none (some (0,0))) = 0
        simp [scrollColumn, scrollParameter, φ]
      · change φ (scrollColumn i none (some (0,1))) = 0
        simp [scrollColumn, scrollParameter, φ]
      · change φ (scrollColumn i none (some (1,0))) = 0
        simp [scrollColumn, scrollParameter, φ]
      · change φ (scrollColumn i none (some (1,1))) = 0
        simp [scrollColumn, scrollParameter, φ]
    rw [hk0, PrimeSpectrum.basicOpen_zero] at hk
    exact hk

private theorem scroll_fiber :
    ∃ t : projectiveSpace 1 ⟶ scrollScheme,
      IsPullback t (projectiveSpaceToBase 1) scrollQuadric (quadricCoord 4) := by
  let p := projectiveSpaceToBase 1
  let q := quadricCoord 4
  let W := pullback p quadricBase
  let u : projectiveSpace 1 ⟶ W :=
    pullback.lift (𝟙 _) (p ≫ q) (by simp [p,q,quadricCoord_base])
  have hf : u ≫ pullback.fst _ _ = 𝟙 _ := pullback.lift_fst _ _ _
  have hs : u ≫ pullback.snd _ _ = p ≫ q := pullback.lift_snd _ _ _
  have hp : IsPullback u p (pullback.snd p quadricBase) q := by
    apply IsPullback.of_right (h₁₂ := pullback.fst p quadricBase) (h₂₂ := quadricBase)
    · haveI : IsIso (u ≫ pullback.fst p quadricBase) := hf ▸ inferInstance
      haveI : IsIso (q ≫ quadricBase) := (quadricCoord_base 4) ▸ inferInstance
      exact IsPullback.of_horiz_isIso ⟨by rw [hf, Category.id_comp,
        show q ≫ quadricBase = 𝟙 _ from quadricCoord_base 4, Category.comp_id]⟩
    · exact hs
    · exact IsPullback.of_hasPullback p quadricBase
  have hru : Set.range u = (pullback.snd p quadricBase) ⁻¹' Set.range q := by
    rw [← hp.isoPullback_hom_fst]
    have hsur : Function.Surjective hp.isoPullback.hom := hp.isoPullback.hom.homeomorph.surjective
    change Set.range ((pullback.fst (pullback.snd p quadricBase) q : _ → _) ∘
      hp.isoPullback.hom) = _
    exact (hsur.range_comp _).trans (Scheme.Pullback.range_fst _ _)
  have hr : Set.range u ⊆ Set.range scrollIncidence := by
    rintro _ ⟨a,rfl⟩
    obtain ⟨i,x,rfl⟩ := projectiveChart_cover a
    obtain ⟨h,h₁,h₂⟩ := scrollVertex_parameter i
    let b := scrollChart i none (h x)
    have hb : scrollIncidence b ∈ Set.range u := by
      rw [hru]
      change (scrollIncidence ≫ pullback.snd p quadricBase) b ∈ Set.range q
      rw [scrollIncidence_snd, quadricVertex_range]
      exact h₂ x
    obtain ⟨c,hc⟩ := hb
    have hc' : c = projectiveChart i x := by
      have hh := congrArg (fun y => pullback.fst p quadricBase y) hc
      change (u ≫ pullback.fst p quadricBase) c =
        (scrollIncidence ≫ pullback.fst p quadricBase) b at hh
      rw [hf, show scrollIncidence ≫ pullback.fst p quadricBase =
        scrollProduct ≫ pullback.fst _ _ from pullback.lift_fst _ _ _] at hh
      exact hh.trans (congrArg (fun g => g x) h₁)
    exact ⟨b, hc' ▸ hc.symm⟩
  haveI (i : (polynomialProjectiveCover (Fin 2)).I₀) :
      IsReduced ((polynomialProjectiveCover (Fin 2)).X i) := by
    change IsReduced (Spec (CommRingCat.of (MvPolynomial {k : Fin 2 // k ≠ i} ℂ)))
    exact (affine_isReduced_iff _).2 inferInstance
  letI : IsReduced (projectiveSpace 1) :=
    IsReduced.of_openCover _ (polynomialProjectiveCover (Fin 2))
  letI : IsClosedImmersion u := MorphismProperty.of_isPullback hp.flip
    (show IsClosedImmersion q from inferInstance)
  let C : Closeds W :=
    ⟨Set.range scrollIncidence, scrollIncidence.isClosedMap.isClosed_range⟩
  let t := IsClosedImmersion.lift scrollIncidence u (by
    rw [reducedImmersion_ker scrollIncidence C rfl]
    exact vanishingIdeal_lift_le u C hr)
  have ht : t ≫ scrollIncidence = u := IsClosedImmersion.lift_fac _ _ _
  have hb : t ≫ scrollQuadric = p ≫ q := by
    rw [← scrollIncidence_snd, ← Category.assoc, ht, hs]
  refine ⟨t, IsPullback.of_isLimit (c := PullbackCone.mk t p hb) ?_⟩
  apply PullbackCone.IsLimit.mk _ (fun a => hp.lift (a.fst ≫ scrollIncidence) a.snd (by
    rw [Category.assoc, scrollIncidence_snd]
    exact a.condition))
  · intro a
    apply (cancel_mono scrollIncidence).mp
    rw [Category.assoc, ht, hp.lift_fst]
  · intro a
    exact hp.lift_snd _ _ _
  · intro a m hm₁ hm₂
    apply hp.hom_ext
    · calc
        m ≫ u = a.fst ≫ scrollIncidence := by rw [← ht, ← Category.assoc, hm₁]
        _ = _ := (hp.lift_fst _ _ _).symm
    · exact hm₂.trans (hp.lift_snd _ _ _).symm

private noncomputable def scrollCover : scrollScheme.OpenCover where
  I₀ := Fin 2 × Option (Fin 2)
  X a := Spec (CommRingCat.of (ScrollAffine a.2))
  f a := scrollChart a.1 a.2
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, inferInstance⟩
    obtain ⟨i,j,h⟩ := scrollChart_cover x
    exact ⟨(i,j),h⟩

private theorem scrollChart_eval (i : Fin 2) (k : Option (Fin 2)) :
    scrollChart i k ≫ scrollIdeal.subschemeι =
      evaluatedChart (scrollPivot i k) (fun a => scrollParam i k (X a)) := by
  exact (scrollChart_isPullback i k).w.symm.trans (scrollChartIncl_eval i k)

set_option maxHeartbeats 800000 in
private theorem scrollProjective :
    ProjectiveMorphism (𝟙 ComplexBase) (scrollIncidence ≫ pullback.snd _ _ ≫ quadricBase) := by
  let e : Fin 10 ≃ ScrollIdx :=
    (Fintype.equivFinOfCardEq (by decide : Fintype.card ScrollIdx = 10)).symm
  let j : scrollScheme ⟶ projectiveSpace 9 :=
    scrollIdeal.subschemeι ≫ (projectiveReindex e).hom
  letI : IsClosedImmersion j := by
    change IsClosedImmersion (scrollIdeal.subschemeι ≫ (projectiveReindex e).hom)
    infer_instance
  have h : j ≫ projectiveSpaceToBase 9 = scrollIncidence ≫ pullback.snd _ _ ≫ quadricBase := by
    change (scrollIdeal.subschemeι ≫ (projectiveReindex e).hom) ≫ projectivePolynomialBase (Fin 10) = _
    rw [Category.assoc, projectiveReindex_base]
    rw [← Category.assoc scrollIncidence, scrollIncidence_snd]
    change scrollIdeal.subschemeι ≫ projectivePolynomialBase ScrollIdx =
      scrollQuadric ≫ quadricIdeal.subschemeι ≫ projectiveSpaceToBase 4
    rw [← Category.assoc scrollQuadric, scrollQuadric_ι]
    apply scrollCover.hom_ext
    rintro ⟨i,k⟩
    change scrollChart i k ≫ scrollIdeal.subschemeι ≫ projectivePolynomialBase ScrollIdx =
      scrollChart i k ≫ (scrollProduct ≫ pullback.snd _ _) ≫ projectiveSpaceToBase 4
    calc
      scrollChart i k ≫ scrollIdeal.subschemeι ≫ projectivePolynomialBase ScrollIdx =
          evaluatedChart (scrollPivot i k) (fun a => scrollParam i k (X a)) ≫
            projectivePolynomialBase ScrollIdx := by
        rw [← Category.assoc, scrollChart_eval]
      _ = Spec.map (CommRingCat.ofHom (algebraMap ℂ (ScrollAffine k))) :=
        evaluatedChart_base _ _
      _ = evaluatedChart (scrollRightPivot i k) (scrollChartRight i k) ≫
          projectiveSpaceToBase 4 :=
        (evaluatedChart_base (scrollRightPivot i k) (scrollChartRight i k)).symm
      _ = scrollChart i k ≫ (scrollProduct ≫ pullback.snd _ _) ≫
          projectiveSpaceToBase 4 := by
        rw [← Category.assoc, ← Category.assoc, scrollChart_product, scrollProductSpec_snd] <;> rfl
  exact h ▸ projective_of_embedding j

private theorem scrollIntegral : IsIntegral scrollScheme := by
  let φ : ScrollAffine none →ₐ[ℂ] ℂ := aeval (fun _ => 1)
  let y : PrimeSpectrum (ScrollAffine none) :=
    PrimeSpectrum.comap φ.toRingHom vertexCoordinate
  let x := scrollChart 0 none y
  refine integral_of_common_chart_point scrollCover ?_ (0, none) x ?_
  · rintro ⟨i,j⟩
    change IsIntegral (Spec (CommRingCat.of (ScrollAffine j)))
    exact (affine_isIntegral_iff _).mpr (show IsDomain (ScrollAffine j) from inferInstance)
  · rintro ⟨i,j⟩
    change x ∈ (scrollChart i j).opensRange
    rw [openRanges_of_pullback (scrollChart_isPullback i j), chartι_opensRange]
    have h : scrollChart 0 none ≫ scrollIdeal.subschemeι =
        evaluatedChart (scrollPivot 0 none) (fun k => scrollParam 0 none (X k)) :=
      scrollChart_eval 0 none
    change (scrollChart 0 none ≫ scrollIdeal.subschemeι) y ∈
      Proj.basicOpen (grading ScrollIdx) (X (scrollPivot i j))
    rw [h]
    change y ∈ evaluatedChart (scrollPivot 0 none) (fun k => scrollParam 0 none (X k)) ⁻¹ᵁ
      Proj.basicOpen (grading ScrollIdx) (X (scrollPivot i j))
    rw [evaluatedChart_preimage (σ := ScrollIdx) (scrollPivot 0 none) (scrollPivot i j)
      (fun k : ScrollIdx => scrollParam 0 none (X k)) (scrollParam_pivot 0 none)]
    have hv (l : ScrollIdx) : φ (scrollParam 0 none (X l)) = 1 := by
      obtain ⟨a,b⟩ := l
      rw [scrollParam_X]
      cases b with
      | none => fin_cases a <;> simp [scrollRow, scrollColumn, scrollParameter, φ]
      | some b =>
        obtain ⟨k,l⟩ := b
        fin_cases a <;> fin_cases l <;> simp [scrollRow, scrollColumn, scrollParameter, φ]
    change φ (scrollParam 0 none (X (scrollPivot i j))) ∉ vertexCoordinate.asIdeal
    rw [hv]
    exact (vertexCoordinate : PrimeSpectrum ℂ).isPrime.one_notMem

private theorem quadric_incidence :
    ∃ (X : Scheme.{0}) (j : X ⟶ pullback (projectiveSpaceToBase 1) quadricBase),
      IsIntegral X ∧ IsClosedImmersion j ∧
      (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) ∧
      ProjectiveMorphism (𝟙 ComplexBase) (j ≫ pullback.snd _ _ ≫ quadricBase) ∧
      IsIso (morphismRestrict (j ≫ pullback.snd _ _) quadricNonvertex) ∧
      ∃ t : projectiveSpace 1 ⟶ X,
        IsPullback t (projectiveSpaceToBase 1) (j ≫ pullback.snd _ _) (quadricCoord 4) := by
  refine ⟨scrollScheme, scrollIncidence, scrollIntegral, inferInstance,
    scroll_normal, scrollProjective, ?_, ?_⟩
  · rw [scrollIncidence_snd]
    exact scroll_quadric_iso
  · rw [scrollIncidence_snd]
    exact scroll_fiber

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365856.main) := by
  obtain ⟨X, j, hX, hj, hNX, hPX, hIso, t, ht⟩ := quadric_incidence
  letI : IsIntegral X := hX
  letI : IsIntegral quadricCone := quadricCone_integral
  letI : IsIso (morphismRestrict (j ≫ pullback.snd _ _) quadricNonvertex) := hIso
  exact disproof_of_incidence quadricBase (j ≫ pullback.snd _ _) hNX quadricCone_normal
    (by simpa only [Category.assoc] using hPX)
    (projective_of_embedding quadricIdeal.subschemeι) ⟨1, j, hj, rfl⟩
    quadricNonvertex quadricNonvertex_nonempty quadricVertex quadricVertex_coheight
    (quadricCoord 4) (quadricCoord_base 4) quadricVertex_range quadricNonvertex_compl t ht
