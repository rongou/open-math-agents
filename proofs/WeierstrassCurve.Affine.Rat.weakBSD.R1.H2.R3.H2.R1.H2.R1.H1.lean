import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H2_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H2_R1.H1 states the same proposition as OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H1_R1_H1_R1.H1,
-- solved in proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R3.H2.R2.H1.R1.H1.R1.H1.lean (LTS c09ffbc). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R3.H2.R2.H1.R1.H1.R1.H1.lean (via LTS Wiki)

/-!
# Functoriality of Restriction on the Tate–Shafarevich Group of Rational Elliptic Curves

Proves `OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H2_R1.H1`:
for every number field `K` and elliptic curve `E / ℚ`, letting
`φ = Field.absoluteGaloisGroup.map (algebraMap ℚ K)`, there exists a bijective intertwining map
`F : res φ E.galoisRepresentation ⟶ (E.baseChange K).toAffine.galoisRepresentation`
such that `ContinuousCohomology.map φ F 1` maps `E.tateShafarevich` into
`(E.baseChange K).toAffine.tateShafarevich`.
-/

namespace ShaFunctoriality

open CategoryTheory ContinuousCohomology TopRep ContRepresentation WeierstrassCurve
open NumberField IsDedekindDomain

/- ### Part 1: Algebraic-closure range lemma & conjugation of `absoluteGaloisGroup.map` -/

/-- Any element `y` in a field `L` over `ℚ` that is integral over `ℚ` lies in the image of any
`ℚ`-algebra homomorphism `g : AlgebraicClosure ℚ →ₐ[ℚ] L`. -/
private lemma mem_range_of_isIntegral {L : Type*} [Field L] [Algebra ℚ L]
    (g : AlgebraicClosure ℚ →ₐ[ℚ] L) {y : L} (hint : IsIntegral ℚ y) :
    ∃ r : AlgebraicClosure ℚ, g r = y := by
  let p : Polynomial ℚ := minpoly ℚ y
  have hmon : (p.map (algebraMap ℚ (AlgebraicClosure ℚ))).Monic :=
    (minpoly.monic hint).map _
  have hsplits : (p.map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits :=
    IsAlgClosed.splits _
  have hfac := hsplits.eq_prod_roots_of_monic hmon
  have hmap : p.map (algebraMap ℚ L) =
      (p.map (algebraMap ℚ (AlgebraicClosure ℚ))).map g.toRingHom := by
    rw [Polynomial.map_map]
    congr 1
    ext q
    exact (g.commutes q).symm
  have heval0 : Polynomial.eval y (p.map (algebraMap ℚ L)) = 0 := by
    rw [← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
    exact minpoly.aeval ℚ y
  rw [hmap, hfac, Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod,
    Multiset.map_map, Multiset.map_map] at heval0
  obtain ⟨r, -, hr⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp heval0)
  have hr' : y - g r = 0 := by
    simpa [Function.comp_def] using hr
  exact ⟨r, (sub_eq_zero.mp hr').symm⟩

/-- Every ring homomorphism `f : F →+* L` admits an embedding `g : AlgebraicClosure F →+* AlgebraicClosure L`
intertwining `Field.absoluteGaloisGroup.map f`. -/
private lemma exists_embedding_absoluteGaloisGroup_map {F L : Type*} [Field F] [Field L]
    (f : F →+* L) :
    ∃ g : AlgebraicClosure F →+* AlgebraicClosure L,
      (∀ a : F, g (algebraMap F (AlgebraicClosure F) a) =
        algebraMap L (AlgebraicClosure L) (f a)) ∧
      (∀ (σ : Field.absoluteGaloisGroup L) (x : AlgebraicClosure F),
        g ((Field.absoluteGaloisGroup.map f σ).toAlgHom x) = σ.toAlgHom (g x)) := by
  let _ : Algebra F L := f.toAlgebra
  have : Algebra.IsAlgebraic F (AlgebraicClosure F) := AlgebraicClosure.isAlgebraic F
  let g : AlgebraicClosure F →ₐ[F] AlgebraicClosure L := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure F) (AlgebraicClosure L) := g.toAlgebra
  have _ : IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure L) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (g.commutes x).symm
  refine ⟨g.toRingHom, fun a ↦ g.commutes a, fun σ x ↦ ?_⟩
  change g (((σ.restrictScalarsHom F).restrictNormal (AlgebraicClosure F)) x) = σ.toAlgHom (g x)
  exact (σ.restrictScalarsHom F).restrictNormal_commutes (AlgebraicClosure F) x

/-- Given a commutative square of fields `ℚ → K → L_w` and `ℚ → L_v → L_w`, the two induced
homomorphisms `G_{L_w} → G_ℚ` are conjugate by an element `g₀ : G_ℚ`. -/
private lemma absoluteGaloisGroup_map_comp_conjugate
    {K L_v L_w : Type*} [Field K] [Field L_v] [Field L_w] [Algebra ℚ L_w]
    (f_K : ℚ →+* K) (f_w : K →+* L_w) (f_v : ℚ →+* L_v) (j : L_v →+* L_w) :
    ∃ g₀ : Field.absoluteGaloisGroup ℚ,
      ∀ σ : Field.absoluteGaloisGroup L_w,
        Field.absoluteGaloisGroup.map f_K (Field.absoluteGaloisGroup.map f_w σ) =
          g₀ * Field.absoluteGaloisGroup.map f_v (Field.absoluteGaloisGroup.map j σ) * g₀⁻¹ := by
  obtain ⟨g₁, -, hg₁⟩ := exists_embedding_absoluteGaloisGroup_map f_K
  obtain ⟨g₂, -, hg₂⟩ := exists_embedding_absoluteGaloisGroup_map f_w
  obtain ⟨g₃, -, hg₃⟩ := exists_embedding_absoluteGaloisGroup_map f_v
  obtain ⟨g₄, -, hg₄⟩ := exists_embedding_absoluteGaloisGroup_map j
  let _ : Algebra ℚ (AlgebraicClosure L_w) :=
    ((algebraMap L_w (AlgebraicClosure L_w)).comp (algebraMap ℚ L_w)).toAlgebra
  let h₁ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure L_w :=
    { toRingHom := g₂.comp g₁
      commutes' := fun q ↦
        RingHom.congr_fun
          (Subsingleton.elim ((g₂.comp g₁).comp (algebraMap ℚ (AlgebraicClosure ℚ)))
            ((algebraMap L_w (AlgebraicClosure L_w)).comp (algebraMap ℚ L_w))) q }
  let h₂ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure L_w :=
    { toRingHom := g₄.comp g₃
      commutes' := fun q ↦
        RingHom.congr_fun
          (Subsingleton.elim ((g₄.comp g₃).comp (algebraMap ℚ (AlgebraicClosure ℚ)))
            ((algebraMap L_w (AlgebraicClosure L_w)).comp (algebraMap ℚ L_w))) q }
  have halg : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  have hex : ∀ a : AlgebraicClosure ℚ, ∃ b : AlgebraicClosure ℚ, h₁ b = h₂ a := fun a ↦
    mem_range_of_isIntegral h₁ ((Algebra.IsIntegral.isIntegral a).map h₂)
  let g₀Fun : AlgebraicClosure ℚ → AlgebraicClosure ℚ := fun a ↦ (hex a).choose
  have hg₀_eq : ∀ a : AlgebraicClosure ℚ, h₁ (g₀Fun a) = h₂ a := fun a ↦ (hex a).choose_spec
  have h₁_inj : Function.Injective h₁ := h₁.toRingHom.injective
  let g₀Hom : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ :=
    { toFun := g₀Fun
      map_one' := h₁_inj (by rw [hg₀_eq, map_one, map_one])
      map_mul' := fun x y ↦ h₁_inj (by rw [hg₀_eq, map_mul, map_mul, hg₀_eq, hg₀_eq])
      map_zero' := h₁_inj (by rw [hg₀_eq, map_zero, map_zero])
      map_add' := fun x y ↦ h₁_inj (by rw [hg₀_eq, map_add, map_add, hg₀_eq, hg₀_eq])
      commutes' := fun q ↦ h₁_inj (by rw [hg₀_eq, h₁.commutes, h₂.commutes]) }
  have hg₀_surj : Function.Surjective g₀Hom := fun b ↦ by
    obtain ⟨a, ha⟩ := mem_range_of_isIntegral h₂ ((Algebra.IsIntegral.isIntegral b).map h₁)
    exact ⟨a, h₁_inj ((hg₀_eq a).trans ha)⟩
  let g₀E : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ :=
    AlgEquiv.ofBijective g₀Hom ⟨g₀Hom.toRingHom.injective, hg₀_surj⟩
  have hg₀E_eq : ∀ a : AlgebraicClosure ℚ, h₁ (g₀E a) = h₂ a := hg₀_eq
  let g₀ : Field.absoluteGaloisGroup ℚ := g₀E
  refine ⟨g₀, fun σ ↦ ?_⟩
  apply AlgEquiv.ext
  intro a
  apply h₁.toRingHom.injective
  have hlhs : h₁ ((Field.absoluteGaloisGroup.map f_K (Field.absoluteGaloisGroup.map f_w σ)).toAlgHom a) =
      σ.toAlgHom (h₁ a) := by
    change g₂ (g₁ ((Field.absoluteGaloisGroup.map f_K (Field.absoluteGaloisGroup.map f_w σ)).toAlgHom a)) =
      σ.toAlgHom (g₂ (g₁ a))
    rw [hg₁, hg₂]
  have hrhs : h₁ ((g₀ * Field.absoluteGaloisGroup.map f_v (Field.absoluteGaloisGroup.map j σ) * g₀⁻¹).toAlgHom a) =
      σ.toAlgHom (h₁ a) := by
    change h₁ (g₀E ((Field.absoluteGaloisGroup.map f_v (Field.absoluteGaloisGroup.map j σ)).toAlgHom (g₀E.symm a))) = _
    rw [hg₀E_eq]
    change g₄ (g₃ ((Field.absoluteGaloisGroup.map f_v (Field.absoluteGaloisGroup.map j σ)).toAlgHom (g₀E.symm a))) = _
    rw [hg₃, hg₄]
    change σ.toAlgHom (h₂ (g₀E.symm a)) = σ.toAlgHom (h₁ a)
    rw [← hg₀E_eq, AlgEquiv.apply_symm_apply]
  exact hlhs.trans hrhs.symm

/- ### Part 2: Continuity of orbit maps & `TopModuleCat` homology unpacking -/

/-- For any point `m₀` on `E(ℚ̄)`, the orbit map `g ↦ g • m₀` from `G_ℚ` to the discrete
space `E(ℚ̄)` is continuous. -/
private lemma continuous_galoisRepresentation_orbit (E : WeierstrassCurve.Affine ℚ)
    (m₀ : E.galoisRepresentation) :
    Continuous (fun g : Field.absoluteGaloisGroup ℚ ↦ E.galoisRepresentation.ρ g m₀) := by
  classical
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  cases hm₀ : m₀ with
  | zero =>
    have hconst : (fun g : Field.absoluteGaloisGroup ℚ ↦
        E.galoisRepresentation.ρ g Affine.Point.zero) = fun _ ↦ Affine.Point.zero := by
      funext g; rfl
    rw [hconst]
    exact continuous_const
  | some x y hxy =>
    let L : IntermediateField ℚ (AlgebraicClosure ℚ) :=
      IntermediateField.adjoin ℚ ({x, y} : Set (AlgebraicClosure ℚ))
    have : FiniteDimensional ℚ L :=
      IntermediateField.finiteDimensional_adjoin fun z _ ↦ Algebra.IsIntegral.isIntegral z
    have hopen : IsOpen (L.fixingSubgroup : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) :=
      IntermediateField.fixingSubgroup_isOpen L
    rw [continuous_iff_continuousAt]
    intro g₀
    have hmem : g₀ ∈ (fun g ↦ g₀ * g) ''
        (L.fixingSubgroup : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) :=
      ⟨1, L.fixingSubgroup.one_mem, mul_one g₀⟩
    have hU_open : IsOpen
        ((fun g ↦ g₀ * g) ''
          (L.fixingSubgroup : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ))) :=
      (Homeomorph.mulLeft g₀).isOpenMap _ hopen
    have hnhds : ((fun g ↦ g₀ * g) ''
        (L.fixingSubgroup : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ))) ∈
        nhds g₀ := hU_open.mem_nhds hmem
    rw [ContinuousAt]
    refine Filter.Tendsto.mono_left ?_ (Filter.le_principal_iff.mpr hnhds)
    have hval : ∀ g ∈ (fun h ↦ g₀ * h) ''
        (L.fixingSubgroup : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)),
        E.galoisRepresentation.ρ g (Affine.Point.some x y hxy) =
          E.galoisRepresentation.ρ g₀ (Affine.Point.some x y hxy) := by
      rintro g ⟨h, hh, rfl⟩
      let hE : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := h
      have hx_mem : x ∈ L := IntermediateField.subset_adjoin ℚ _ (by simp)
      have hy_mem : y ∈ L := IntermediateField.subset_adjoin ℚ _ (by simp)
      have hhx : hE.toAlgHom x = x := hh ⟨x, hx_mem⟩
      have hhy : hE.toAlgHom y = y := hh ⟨y, hy_mem⟩
      have hmul : E.galoisRepresentation.ρ (g₀ * h) (Affine.Point.some x y hxy) =
          E.galoisRepresentation.ρ g₀ (E.galoisRepresentation.ρ h (Affine.Point.some x y hxy)) := by
        rw [map_mul]; rfl
      rw [hmul]
      congr 1
      change Affine.Point.some (hE.toAlgHom x) (hE.toAlgHom y) _ = Affine.Point.some x y hxy
      exact (Affine.Point.some.injEq ..).mpr ⟨hhx, hhy⟩
    exact tendsto_const_nhds.congr' (Filter.eventually_of_mem (Filter.mem_principal_self _)
      fun g hg ↦ (hval g hg).symm)

/-- Canonical left homology data for a short complex in `TopModuleCat ℤ`. -/
private noncomputable def topLeftHomologyData (S : ShortComplex (TopModuleCat ℤ)) :
    S.LeftHomologyData :=
  ⟨_, _, _, _, _, TopModuleCat.isLimitKer S.g, by simp, TopModuleCat.isColimitCoker _⟩

/-- Unpack homology map vanishing for two morphisms `Φ₁ : S ⟶ S₁` and `Φ₂ : S ⟶ S₂` out of `S`. -/
private lemma homology_unpack_two {S S₁ S₂ : ShortComplex (TopModuleCat ℤ)}
    (Φ₁ : S ⟶ S₁) (Φ₂ : S ⟶ S₂) (x : S.homology)
    (hx : (ShortComplex.homologyMap Φ₁).hom x = 0) :
    ∃ (σ : S.X₂) (_ : S.g σ = 0) (β₁ : S₁.X₁),
      S₁.f β₁ = Φ₁.τ₂ σ ∧
      ((∃ β₂ : S₂.X₁, S₂.f β₂ = Φ₂.τ₂ σ) → (ShortComplex.homologyMap Φ₂).hom x = 0) := by
  let D := topLeftHomologyData S
  let D₁ := topLeftHomologyData S₁
  let D₂ := topLeftHomologyData S₂
  let iso : S.homology ≅ D.H := S.leftHomologyIso.symm ≪≫ D.leftHomologyIso
  let iso₁ : S₁.homology ≅ D₁.H := S₁.leftHomologyIso.symm ≪≫ D₁.leftHomologyIso
  let iso₂ : S₂.homology ≅ D₂.H := S₂.leftHomologyIso.symm ≪≫ D₂.leftHomologyIso
  -- Map data for `Φ₁`
  let φK₁ : D.K ⟶ D₁.K := D₁.liftK (CategoryStruct.comp D.i Φ₁.τ₂) (by
    rw [Category.assoc, Φ₁.comm₂₃, ← Category.assoc, D.wi, Limits.zero_comp])
  have hφK₁_comm : CategoryStruct.comp φK₁ D₁.i = CategoryStruct.comp D.i Φ₁.τ₂ := D₁.liftK_i _ _
  have hφK₁_f' : CategoryStruct.comp D.f' φK₁ = CategoryStruct.comp Φ₁.τ₁ D₁.f' := by
    rw [← cancel_mono D₁.i, Category.assoc, Category.assoc, hφK₁_comm,
      ← Category.assoc, D.f'_i, D₁.f'_i, Φ₁.comm₁₂]
  let φH₁ : D.H ⟶ D₁.H := D.descH (CategoryStruct.comp φK₁ D₁.π) (by
    rw [← Category.assoc, hφK₁_f', Category.assoc, D₁.f'_π, Limits.comp_zero])
  have hφH₁_comm : CategoryStruct.comp D.π φH₁ = CategoryStruct.comp φK₁ D₁.π := D.π_descH _ _
  let γ₁ : ShortComplex.LeftHomologyMapData Φ₁ D D₁ :=
    { φK := φK₁, φH := φH₁, commi := hφK₁_comm, commf' := hφK₁_f', commπ := hφH₁_comm }
  have hnat₁ : CategoryStruct.comp iso.inv
      (CategoryStruct.comp (ShortComplex.homologyMap Φ₁) iso₁.hom) = φH₁ := by
    change CategoryStruct.comp D.leftHomologyIso.inv
      (CategoryStruct.comp S.leftHomologyIso.hom
        (CategoryStruct.comp (ShortComplex.homologyMap Φ₁)
          (CategoryStruct.comp S₁.leftHomologyIso.inv D₁.leftHomologyIso.hom))) = γ₁.φH
    rw [← Category.assoc S.leftHomologyIso.hom, ShortComplex.leftHomologyIso_hom_naturality Φ₁,
      Category.assoc (ShortComplex.leftHomologyMap Φ₁), ← Category.assoc S₁.leftHomologyIso.hom,
      Iso.hom_inv_id, Category.id_comp, γ₁.leftHomologyMap_eq]
    simp
  -- Map data for `Φ₂`
  let φK₂ : D.K ⟶ D₂.K := D₂.liftK (CategoryStruct.comp D.i Φ₂.τ₂) (by
    rw [Category.assoc, Φ₂.comm₂₃, ← Category.assoc, D.wi, Limits.zero_comp])
  have hφK₂_comm : CategoryStruct.comp φK₂ D₂.i = CategoryStruct.comp D.i Φ₂.τ₂ := D₂.liftK_i _ _
  have hφK₂_f' : CategoryStruct.comp D.f' φK₂ = CategoryStruct.comp Φ₂.τ₁ D₂.f' := by
    rw [← cancel_mono D₂.i, Category.assoc, Category.assoc, hφK₂_comm,
      ← Category.assoc, D.f'_i, D₂.f'_i, Φ₂.comm₁₂]
  let φH₂ : D.H ⟶ D₂.H := D.descH (CategoryStruct.comp φK₂ D₂.π) (by
    rw [← Category.assoc, hφK₂_f', Category.assoc, D₂.f'_π, Limits.comp_zero])
  have hφH₂_comm : CategoryStruct.comp D.π φH₂ = CategoryStruct.comp φK₂ D₂.π := D.π_descH _ _
  let γ₂ : ShortComplex.LeftHomologyMapData Φ₂ D D₂ :=
    { φK := φK₂, φH := φH₂, commi := hφK₂_comm, commf' := hφK₂_f', commπ := hφH₂_comm }
  have hnat₂ : CategoryStruct.comp iso.inv
      (CategoryStruct.comp (ShortComplex.homologyMap Φ₂) iso₂.hom) = φH₂ := by
    change CategoryStruct.comp D.leftHomologyIso.inv
      (CategoryStruct.comp S.leftHomologyIso.hom
        (CategoryStruct.comp (ShortComplex.homologyMap Φ₂)
          (CategoryStruct.comp S₂.leftHomologyIso.inv D₂.leftHomologyIso.hom))) = γ₂.φH
    rw [← Category.assoc S.leftHomologyIso.hom, ShortComplex.leftHomologyIso_hom_naturality Φ₂,
      Category.assoc (ShortComplex.leftHomologyMap Φ₂), ← Category.assoc S₂.leftHomologyIso.hom,
      Iso.hom_inv_id, Category.id_comp, γ₂.leftHomologyMap_eq]
    simp
  -- Lift `iso.hom x` to a cycle `⟨σ, hσ⟩ : D.K`.
  have hπ_surj : Function.Surjective D.π.hom := TopModuleCat.cokerπ_surjective _
  obtain ⟨⟨σ, hσ⟩, hσ_eq⟩ := hπ_surj (iso.hom x)
  have hσ_ker : S.g σ = 0 := hσ
  have hφH₁0 : φH₁ (iso.hom x) = 0 := by
    have h1 : (CategoryStruct.comp iso.inv
        (CategoryStruct.comp (ShortComplex.homologyMap Φ₁) iso₁.hom)) (iso.hom x) =
        φH₁ (iso.hom x) := congrFun (congrArg (fun f ↦ (f.hom : _ → _)) hnat₁) (iso.hom x)
    rw [← h1]
    simp [hx]
  have hD₁π0 : D₁.π (φK₁ ⟨σ, hσ⟩) = 0 := by
    have h1 : (CategoryStruct.comp D.π φH₁) ⟨σ, hσ⟩ = (CategoryStruct.comp φK₁ D₁.π) ⟨σ, hσ⟩ :=
      congrFun (congrArg (fun f ↦ (f.hom : _ → _)) hφH₁_comm) ⟨σ, hσ⟩
    have h2 : φH₁ (D.π ⟨σ, hσ⟩) = D₁.π (φK₁ ⟨σ, hσ⟩) := h1
    rw [← h2, hσ_eq, hφH₁0]
  have hmem_range : φK₁ ⟨σ, hσ⟩ ∈ D₁.f'.hom.range :=
    (Submodule.Quotient.mk_eq_zero _).mp hD₁π0
  obtain ⟨β₁, hβ₁⟩ := hmem_range
  have hβ₁_eq : S₁.f β₁ = Φ₁.τ₂ σ := by
    have h1 : D₁.i (D₁.f' β₁) = D₁.i (φK₁ ⟨σ, hσ⟩) := congrArg (fun z ↦ D₁.i z) hβ₁
    have h2 : D₁.i (D₁.f' β₁) = S₁.f β₁ :=
      congrFun (congrArg (fun f ↦ (f.hom : _ → _)) D₁.f'_i) β₁
    have h3 : D₁.i (φK₁ ⟨σ, hσ⟩) = Φ₁.τ₂ (D.i ⟨σ, hσ⟩) :=
      congrFun (congrArg (fun f ↦ (f.hom : _ → _)) hφK₁_comm) ⟨σ, hσ⟩
    exact h2.symm.trans (h1.trans h3)
  refine ⟨σ, hσ_ker, β₁, hβ₁_eq, fun ⟨β₂, hβ₂⟩ ↦ ?_⟩
  have hφK₂_eq : φK₂ ⟨σ, hσ⟩ = D₂.f' β₂ := by
    apply Subtype.ext
    have h1 : D₂.i (φK₂ ⟨σ, hσ⟩) = Φ₂.τ₂ σ :=
      congrFun (congrArg (fun f ↦ (f.hom : _ → _)) hφK₂_comm) ⟨σ, hσ⟩
    have h2 : D₂.i (D₂.f' β₂) = S₂.f β₂ :=
      congrFun (congrArg (fun f ↦ (f.hom : _ → _)) D₂.f'_i) β₂
    exact h1.trans (hβ₂.symm.trans h2.symm)
  have hφH₂0 : φH₂ (iso.hom x) = 0 := by
    have h1 : (CategoryStruct.comp D.π φH₂) ⟨σ, hσ⟩ = (CategoryStruct.comp φK₂ D₂.π) ⟨σ, hσ⟩ :=
      congrFun (congrArg (fun f ↦ (f.hom : _ → _)) hφH₂_comm) ⟨σ, hσ⟩
    have h2 : φH₂ (D.π ⟨σ, hσ⟩) = D₂.π (φK₂ ⟨σ, hσ⟩) := h1
    rw [← hσ_eq, h2, hφK₂_eq]
    exact congrFun (congrArg (fun f ↦ (f.hom : _ → _)) D₂.f'_π) β₂
  have hiso₂0 : iso₂.hom ((ShortComplex.homologyMap Φ₂).hom x) = 0 := by
    have h1 : (CategoryStruct.comp iso.inv
        (CategoryStruct.comp (ShortComplex.homologyMap Φ₂) iso₂.hom)) (iso.hom x) =
        φH₂ (iso.hom x) := congrFun (congrArg (fun f ↦ (f.hom : _ → _)) hnat₂) (iso.hom x)
    have h2 : iso₂.hom ((ShortComplex.homologyMap Φ₂).hom (iso.inv (iso.hom x))) =
        φH₂ (iso.hom x) := h1
    have hinv_x : iso.inv (iso.hom x) = x :=
      congrFun (congrArg (fun f ↦ (f.hom : _ → _)) iso.hom_inv_id) x
    rw [hinv_x, hφH₂0] at h2
    exact h2
  have hinv := congrArg (fun z ↦ iso₂.inv z) hiso₂0
  simpa using hinv

private lemma homogeneous_d0_apply {k G : Type*} [Ring k] [TopologicalSpace k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : TopRep k G) (α : (homogeneousCochains X).X 0) (g₀ g₁ : G) :
    (((homogeneousCochains X).d 0 1).hom α).1 g₀ g₁ = α.1 g₁ - α.1 g₀ := by
  rw [homogeneousCochains.d_apply, TopRep.d_succ, TopRep.hom_sub, TopRep.hom_ofHom,
    ContIntertwiningMap.sub_apply]
  rfl

private lemma homogeneous_d1_apply {k G : Type*} [Ring k] [TopologicalSpace k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : TopRep k G) (σ : (homogeneousCochains X).X 1) (g₀ g₁ g₂ : G) :
    (((homogeneousCochains X).d 1 2).hom σ).1 g₀ g₁ g₂ =
      σ.1 g₁ g₂ - (σ.1 g₀ g₂ - σ.1 g₀ g₁) := by
  rw [homogeneousCochains.d_apply, TopRep.d_succ, TopRep.hom_sub, TopRep.hom_ofHom,
    ContIntertwiningMap.sub_apply]
  change σ.1 g₁ g₂ - ((TopRep.d X 1).hom (σ.1 g₀)) g₁ g₂ = _
  rw [TopRep.d_succ, TopRep.hom_sub, TopRep.hom_ofHom, ContIntertwiningMap.sub_apply]
  rfl

private lemma cochainsMap_1_apply {k : Type*} {G H : Type} [Ring k] [TopologicalSpace k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X : TopRep k G} {Y : TopRep k H} (φ : H →ₜ* G) (F : res φ.toMonoidHom X ⟶ Y)
    (σ : (homogeneousCochains X).X 1) (h₀ h₁ : H) :
    (((cochainsMap φ F).f 1).hom σ).1 h₀ h₁ = F.hom (σ.1 (φ h₀) (φ h₁)) := rfl

/- ### Part 3: Inner-automorphism conjugation invariance on `H¹_cont(G_ℚ, E(ℚ̄))` -/

/-- If `ψ₁, ψ₂ : H →ₜ* G_ℚ` are conjugate by `g₀ : G_ℚ`, then vanishing of a class
`x ∈ H¹_cont(G_ℚ, E(ℚ̄))` under `ψ₁` implies vanishing under `ψ₂`. -/
private lemma continuousCohomology_map_eq_zero_of_conjugate
    (E : WeierstrassCurve.Affine ℚ) {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H]
    (ψ₁ ψ₂ : H →ₜ* Field.absoluteGaloisGroup ℚ)
    (g₀ : Field.absoluteGaloisGroup ℚ) (hconj : ∀ h : H, ψ₂ h = g₀ * ψ₁ h * g₀⁻¹)
    (x : continuousCohomology 1 E.galoisRepresentation)
    (hx : (ContinuousCohomology.map ψ₁ (𝟙 _) 1).hom x = 0) :
    (ContinuousCohomology.map ψ₂ (𝟙 _) 1).hom x = 0 := by
  let X : TopRep ℤ (Field.absoluteGaloisGroup ℚ) := E.galoisRepresentation
  let Y₁ : TopRep ℤ H := res ψ₁.toMonoidHom X
  let Y₂ : TopRep ℤ H := res ψ₂.toMonoidHom X
  have h01 : (ComplexShape.up ℕ).prev 1 = 0 :=
    ComplexShape.prev_eq' (ComplexShape.up ℕ) (show (ComplexShape.up ℕ).Rel 0 1 from rfl)
  have h12 : (ComplexShape.up ℕ).next 1 = 2 :=
    ComplexShape.next_eq' (ComplexShape.up ℕ) (show (ComplexShape.up ℕ).Rel 1 2 from rfl)
  let eX := (homogeneousCochains X).homologyIsoSc' 0 1 2 h01 h12
  let eY₁ := (homogeneousCochains Y₁).homologyIsoSc' 0 1 2 h01 h12
  let eY₂ := (homogeneousCochains Y₂).homologyIsoSc' 0 1 2 h01 h12
  let Φ₁ : (homogeneousCochains X).sc' 0 1 2 ⟶ (homogeneousCochains Y₁).sc' 0 1 2 :=
    (HomologicalComplex.shortComplexFunctor' (TopModuleCat ℤ) (ComplexShape.up ℕ) 0 1 2).map
      (cochainsMap ψ₁ (𝟙 Y₁))
  let Φ₂ : (homogeneousCochains X).sc' 0 1 2 ⟶ (homogeneousCochains Y₂).sc' 0 1 2 :=
    (HomologicalComplex.shortComplexFunctor' (TopModuleCat ℤ) (ComplexShape.up ℕ) 0 1 2).map
      (cochainsMap ψ₂ (𝟙 Y₂))
  have hsc₁ : CategoryStruct.comp ((homogeneousCochains X).isoSc' 0 1 2 h01 h12).hom Φ₁ =
      CategoryStruct.comp
        ((HomologicalComplex.shortComplexFunctor (TopModuleCat ℤ) (ComplexShape.up ℕ) 1).map
          (cochainsMap ψ₁ (𝟙 Y₁)))
        ((homogeneousCochains Y₁).isoSc' 0 1 2 h01 h12).hom :=
    ((HomologicalComplex.natIsoSc' (TopModuleCat ℤ) (ComplexShape.up ℕ) 0 1 2 h01 h12).hom.naturality
      (cochainsMap ψ₁ (𝟙 Y₁))).symm
  have hsc₂ : CategoryStruct.comp ((homogeneousCochains X).isoSc' 0 1 2 h01 h12).hom Φ₂ =
      CategoryStruct.comp
        ((HomologicalComplex.shortComplexFunctor (TopModuleCat ℤ) (ComplexShape.up ℕ) 1).map
          (cochainsMap ψ₂ (𝟙 Y₂)))
        ((homogeneousCochains Y₂).isoSc' 0 1 2 h01 h12).hom :=
    ((HomologicalComplex.natIsoSc' (TopModuleCat ℤ) (ComplexShape.up ℕ) 0 1 2 h01 h12).hom.naturality
      (cochainsMap ψ₂ (𝟙 Y₂))).symm
  have hhom₁ : CategoryStruct.comp eX.hom (ShortComplex.homologyMap Φ₁) =
      CategoryStruct.comp (ContinuousCohomology.map ψ₁ (𝟙 Y₁) 1) eY₁.hom := by
    change CategoryStruct.comp
      (ShortComplex.homologyMap ((homogeneousCochains X).isoSc' 0 1 2 h01 h12).hom)
      (ShortComplex.homologyMap Φ₁) =
      CategoryStruct.comp
      (ShortComplex.homologyMap
        ((HomologicalComplex.shortComplexFunctor (TopModuleCat ℤ) (ComplexShape.up ℕ) 1).map
          (cochainsMap ψ₁ (𝟙 Y₁))))
      (ShortComplex.homologyMap ((homogeneousCochains Y₁).isoSc' 0 1 2 h01 h12).hom)
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp, hsc₁]
  have hhom₂ : CategoryStruct.comp eX.hom (ShortComplex.homologyMap Φ₂) =
      CategoryStruct.comp (ContinuousCohomology.map ψ₂ (𝟙 Y₂) 1) eY₂.hom := by
    change CategoryStruct.comp
      (ShortComplex.homologyMap ((homogeneousCochains X).isoSc' 0 1 2 h01 h12).hom)
      (ShortComplex.homologyMap Φ₂) =
      CategoryStruct.comp
      (ShortComplex.homologyMap
        ((HomologicalComplex.shortComplexFunctor (TopModuleCat ℤ) (ComplexShape.up ℕ) 1).map
          (cochainsMap ψ₂ (𝟙 Y₂))))
      (ShortComplex.homologyMap ((homogeneousCochains Y₂).isoSc' 0 1 2 h01 h12).hom)
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp, hsc₂]
  let x' := eX.hom x
  have hx' : (ShortComplex.homologyMap Φ₁).hom x' = 0 := by
    have h1 : (CategoryStruct.comp eX.hom (ShortComplex.homologyMap Φ₁)) x =
        (CategoryStruct.comp (ContinuousCohomology.map ψ₁ (𝟙 Y₁) 1) eY₁.hom) x :=
      congrFun (congrArg (fun f ↦ (f.hom : _ → _)) hhom₁) x
    have h2 : (ShortComplex.homologyMap Φ₁).hom (eX.hom x) =
        eY₁.hom ((ContinuousCohomology.map ψ₁ (𝟙 Y₁) 1).hom x) := h1
    have hx_eq : (ContinuousCohomology.map ψ₁ (𝟙 Y₁) 1).hom x = 0 := hx
    rw [show x' = eX.hom x from rfl, h2, hx_eq, map_zero]
  obtain ⟨σ₀, hσ_cyc, β₁₀, hβ₁, hkill₂⟩ := homology_unpack_two Φ₁ Φ₂ x' hx'
  let σ : (homogeneousCochains X).X 1 := σ₀
  let β₁ : (homogeneousCochains Y₁).X 0 := β₁₀
  have hσ_cocycle : ∀ a b c : Field.absoluteGaloisGroup ℚ,
      σ.1 a b + σ.1 b c = σ.1 a c := by
    intro a b c
    have h0 : (((homogeneousCochains X).d 1 2).hom σ).1 a b c = 0 := by
      have hcyc' : ((homogeneousCochains X).d 1 2).hom σ = 0 := hσ_cyc
      rw [hcyc']; rfl
    rw [homogeneous_d1_apply] at h0
    have h1 : σ.1 b c = σ.1 a c - σ.1 a b := sub_eq_zero.mp h0
    rw [h1]; abel
  have hσ_equiv : ∀ g a b : Field.absoluteGaloisGroup ℚ,
      X.ρ g (σ.1 a b) = σ.1 (g * a) (g * b) := by
    intro g a b
    have hinv := σ.2 g
    have hpt := congrArg (fun f : C(_, C(_, X)) ↦ f (g * a) (g * b)) hinv
    simpa [ContRepresentation.coind₁_apply_apply] using hpt
  have hβ₁_equiv : ∀ h k : H, X.ρ (ψ₁ h) (β₁.1 (h⁻¹ * k)) = β₁.1 k := by
    intro h k
    have hinv := β₁.2 h
    have hpt := congrArg (fun f : C(H, Y₁) ↦ f k) hinv
    exact hpt
  -- Construct `β₂ : (homogeneousCochains Y₂).X 0` by `h ↦ X.ρ g₀ (β₁ h + X.ρ (ψ₁ h) (σ 1 g₀⁻¹))`.
  let m : X := σ.1 1 g₀⁻¹
  have hcont_orb : Continuous (fun h : H ↦ X.ρ (ψ₁ h) m) :=
    (continuous_galoisRepresentation_orbit E m).comp ψ₁.continuous
  let β₂_fun : C(H, Y₂) :=
    ⟨fun h ↦ X.ρ g₀ (β₁.1 h + X.ρ (ψ₁ h) m),
      (X.ρ g₀).continuous.comp (β₁.1.continuous.add hcont_orb)⟩
  have hβ₂_inv : β₂_fun ∈ ((resolution' Y₂).X 0).ρ.invariants := by
    rw [ContRepresentation.mem_invariants]
    intro h
    ext k
    change X.ρ (ψ₂ h) (X.ρ g₀ (β₁.1 (h⁻¹ * k) + X.ρ (ψ₁ (h⁻¹ * k)) m)) =
      X.ρ g₀ (β₁.1 k + X.ρ (ψ₁ k) m)
    rw [hconj h]
    have hmul1 : ∀ z : X, X.ρ (g₀ * ψ₁ h * g₀⁻¹) (X.ρ g₀ z) = X.ρ g₀ (X.ρ (ψ₁ h) z) := fun z ↦ by
      have : g₀ * ψ₁ h * g₀⁻¹ * g₀ = g₀ * ψ₁ h := by group
      change (X.ρ (g₀ * ψ₁ h * g₀⁻¹) * X.ρ g₀) z = (X.ρ g₀ * X.ρ (ψ₁ h)) z
      rw [← map_mul, ← map_mul, this]
    rw [hmul1, map_add, hβ₁_equiv h k]
    congr 2
    change (X.ρ (ψ₁ h) * X.ρ (ψ₁ (h⁻¹ * k))) m = X.ρ (ψ₁ k) m
    rw [← map_mul, ← map_mul, mul_inv_cancel_left]
  let β₂ : (homogeneousCochains Y₂).X 0 := ⟨β₂_fun, hβ₂_inv⟩
  have hΦ₂_zero : (ShortComplex.homologyMap Φ₂).hom x' = 0 := by
    apply hkill₂
    refine ⟨β₂, ?_⟩
    apply Subtype.ext
    ext h₀ h₁
    change (((homogeneousCochains Y₂).d 0 1).hom β₂).1 h₀ h₁ =
      (((cochainsMap ψ₂ (𝟙 Y₂)).f 1).hom σ).1 h₀ h₁
    rw [homogeneous_d0_apply, cochainsMap_1_apply]
    change X.ρ g₀ (β₁.1 h₁ + X.ρ (ψ₁ h₁) m) - X.ρ g₀ (β₁.1 h₀ + X.ρ (ψ₁ h₀) m) =
      σ.1 (ψ₂ h₀) (ψ₂ h₁)
    rw [hconj h₀, hconj h₁]
    have hβ₁_pt : β₁.1 h₁ - β₁.1 h₀ = σ.1 (ψ₁ h₀) (ψ₁ h₁) := by
      have h1 := congrArg (fun z : (homogeneousCochains Y₁).X 1 ↦ z.1 h₀ h₁) hβ₁
      change (((homogeneousCochains Y₁).d 0 1).hom β₁).1 h₀ h₁ =
        (((cochainsMap ψ₁ (𝟙 Y₁)).f 1).hom σ).1 h₀ h₁ at h1
      rw [homogeneous_d0_apply, cochainsMap_1_apply] at h1
      exact h1
    have h1 : X.ρ (ψ₁ h₁) m = σ.1 (ψ₁ h₁) (ψ₁ h₁ * g₀⁻¹) := by
      rw [hσ_equiv, mul_one]
    have h0 : X.ρ (ψ₁ h₀) m = σ.1 (ψ₁ h₀) (ψ₁ h₀ * g₀⁻¹) := by
      rw [hσ_equiv, mul_one]
    have hcoc : σ.1 (ψ₁ h₀ * g₀⁻¹) (ψ₁ h₁ * g₀⁻¹) =
        (β₁.1 h₁ - β₁.1 h₀) + X.ρ (ψ₁ h₁) m - X.ρ (ψ₁ h₀) m := by
      rw [hβ₁_pt, h1, h0]
      have c1 := hσ_cocycle (ψ₁ h₀) (ψ₁ h₀ * g₀⁻¹) (ψ₁ h₁ * g₀⁻¹)
      have c2 := hσ_cocycle (ψ₁ h₀) (ψ₁ h₁) (ψ₁ h₁ * g₀⁻¹)
      have c3 : σ.1 (ψ₁ h₀) (ψ₁ h₀ * g₀⁻¹) + σ.1 (ψ₁ h₀ * g₀⁻¹) (ψ₁ h₁ * g₀⁻¹) =
          σ.1 (ψ₁ h₀) (ψ₁ h₁) + σ.1 (ψ₁ h₁) (ψ₁ h₁ * g₀⁻¹) := c1.trans c2.symm
      rw [eq_sub_iff_add_eq, add_comm]
      exact c3
    have hlhs : X.ρ g₀ (β₁.1 h₁ + X.ρ (ψ₁ h₁) m) - X.ρ g₀ (β₁.1 h₀ + X.ρ (ψ₁ h₀) m) =
        X.ρ g₀ ((β₁.1 h₁ - β₁.1 h₀) + X.ρ (ψ₁ h₁) m - X.ρ (ψ₁ h₀) m) := by
      rw [← map_sub]; congr 1; abel
    rw [hlhs, ← hcoc, hσ_equiv, mul_assoc, mul_assoc]
  have heY₂0 : eY₂.hom ((ContinuousCohomology.map ψ₂ (𝟙 Y₂) 1).hom x) = 0 := by
    have h1 : (CategoryStruct.comp eX.hom (ShortComplex.homologyMap Φ₂)) x =
        (CategoryStruct.comp (ContinuousCohomology.map ψ₂ (𝟙 Y₂) 1) eY₂.hom) x :=
      congrFun (congrArg (fun f ↦ (f.hom : _ → _)) hhom₂) x
    have h2 : (ShortComplex.homologyMap Φ₂).hom x' =
        eY₂.hom ((ContinuousCohomology.map ψ₂ (𝟙 Y₂) 1).hom x) := h1
    rw [← h2, hΦ₂_zero]
  have hinv := congrArg (fun z ↦ eY₂.inv z) heY₂0
  have hres : (ContinuousCohomology.map ψ₂ (𝟙 Y₂) 1).hom x = 0 := by
    simpa using hinv
  exact hres

/- ### Part 4: Constructing the bijective intertwining map `F` -/

/-- The canonical bijective intertwining map
`F : res φ E.galoisRepresentation ⟶ (E.baseChange K).toAffine.galoisRepresentation`. -/
private lemma exists_bijective_galoisRep_map (K : Type) [Field K] [NumberField K]
    (E : WeierstrassCurve.Affine ℚ) :
    let φ := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
    ∃ F : res φ.toMonoidHom E.galoisRepresentation ⟶
        (E.baseChange K).toAffine.galoisRepresentation,
      Function.Bijective F.hom := by
  classical
  let φ := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
  obtain ⟨g, -, hg⟩ := exists_embedding_absoluteGaloisGroup_map (algebraMap ℚ K)
  let gA : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K :=
    { toRingHom := g
      commutes' := fun q ↦
        RingHom.congr_fun
          (Subsingleton.elim (g.comp (algebraMap ℚ (AlgebraicClosure ℚ)))
            (algebraMap ℚ (AlgebraicClosure K))) q }
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
  have : Algebra.IsAlgebraic K (AlgebraicClosure K) := AlgebraicClosure.isAlgebraic K
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
    Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  have hg_surj : Function.Surjective gA := fun y ↦
    mem_range_of_isIntegral gA (Algebra.IsIntegral.isIntegral y)
  let e : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure K :=
    AlgEquiv.ofBijective gA ⟨gA.toRingHom.injective, hg_surj⟩
  have he_intertwine : ∀ (σ : Field.absoluteGaloisGroup K) (a : AlgebraicClosure ℚ),
      e ((φ σ).toAlgHom a) = σ.toAlgHom (e a) := fun σ a ↦ hg σ a
  have hcurve : E.baseChange (AlgebraicClosure K) =
      (E.baseChange K).toAffine.baseChange (AlgebraicClosure K) := by
    ext <;> simp [WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange,
      WeierstrassCurve.map, IsScalarTower.algebraMap_apply ℚ K (AlgebraicClosure K)]
  let mapFwd : (E.baseChange (AlgebraicClosure ℚ)).Point →+
      (E.baseChange (AlgebraicClosure K)).Point :=
    Affine.Point.map (W' := E) e.toAlgHom
  let mapBwd : (E.baseChange (AlgebraicClosure K)).Point →+
      (E.baseChange (AlgebraicClosure ℚ)).Point :=
    Affine.Point.map (W' := E) e.symm.toAlgHom
  have hfb : ∀ P, mapFwd (mapBwd P) = P := fun P ↦ by
    dsimp only [mapFwd, mapBwd]
    rw [Affine.Point.map_map]
    have hcomp : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id ℚ (AlgebraicClosure K) := by
      ext x; exact e.apply_symm_apply x
    rw [hcomp, Affine.Point.map_id']
  have hbf : ∀ P, mapBwd (mapFwd P) = P := fun P ↦ by
    dsimp only [mapFwd, mapBwd]
    rw [Affine.Point.map_map]
    have hcomp : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id ℚ (AlgebraicClosure ℚ) := by
      ext x; exact e.symm_apply_apply x
    rw [hcomp, Affine.Point.map_id']
  let eqCast : (E.baseChange (AlgebraicClosure K)).Point ≃+
      ((E.baseChange K).toAffine.baseChange (AlgebraicClosure K)).Point :=
    { toEquiv := Equiv.cast (congrArg Affine.Point hcurve)
      map_add' := by cases hcurve; intro _ _; rfl }
  let F_add : (E.baseChange (AlgebraicClosure ℚ)).Point →+
      ((E.baseChange K).toAffine.baseChange (AlgebraicClosure K)).Point :=
    eqCast.toAddMonoidHom.comp mapFwd
  have hF_bij : Function.Bijective F_add :=
    eqCast.bijective.comp (Function.bijective_iff_has_inverse.mpr ⟨mapBwd, hbf, hfb⟩)
  have hF_intertwine : ∀ (σ : Field.absoluteGaloisGroup K)
      (P : (E.baseChange (AlgebraicClosure ℚ)).Point),
      F_add (E.galoisRepresentation.ρ (φ σ) P) =
        (E.baseChange K).toAffine.galoisRepresentation.ρ σ (F_add P) := by
    intro σ P
    cases hcurve
    dsimp only [F_add, eqCast, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.comp_apply,
      AddEquiv.coe_mk, Equiv.cast_refl, Equiv.refl_apply, mapFwd]
    change Affine.Point.map (W' := E) e.toAlgHom
        (Affine.Point.map (W' := E) (φ σ).toAlgHom P) =
      Affine.Point.map (W' := E.baseChange K) σ.toAlgHom
        (Affine.Point.map (W' := E) e.toAlgHom P)
    cases P with
    | zero => rfl
    | some x y hxy =>
      change Affine.Point.some (e ((φ σ).toAlgHom x)) (e ((φ σ).toAlgHom y)) _ =
        Affine.Point.some (σ.toAlgHom (e x)) (σ.toAlgHom (e y)) _
      exact (Affine.Point.some.injEq ..).mpr ⟨he_intertwine σ x, he_intertwine σ y⟩
  have : DiscreteTopology (res φ.toMonoidHom E.galoisRepresentation) := ⟨rfl⟩
  let F_clm : res φ.toMonoidHom E.galoisRepresentation →L[ℤ]
      (E.baseChange K).toAffine.galoisRepresentation :=
    { toLinearMap := F_add.toIntLinearMap
      cont := continuous_of_discreteTopology }
  let F_int : (res φ.toMonoidHom E.galoisRepresentation).ρ →ⁱL
      (E.baseChange K).toAffine.galoisRepresentation.ρ :=
    { toContinuousLinearMap := F_clm
      isIntertwining' := fun σ ↦ by
        ext P
        exact hF_intertwine σ P }
  let F_hom : res φ.toMonoidHom E.galoisRepresentation ⟶
      (E.baseChange K).toAffine.galoisRepresentation :=
    ConcreteCategory.ofHom (C := TopRep ℤ (Field.absoluteGaloisGroup K))
      (X := res φ.toMonoidHom E.galoisRepresentation)
      (Y := (E.baseChange K).toAffine.galoisRepresentation) F_int
  exact ⟨F_hom, hF_bij⟩

/- ### Part 5: Completion embeddings at infinite and finite places & Main Theorem (`H1`) -/

/-- Main theorem proving `H1`: functoriality of restriction on `tateShafarevich`. -/
theorem sha_functoriality :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H2_R1.H1 := by
  intro K _ _ E
  let φ := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
  obtain ⟨F, hF_bij⟩ := exists_bijective_galoisRep_map K E
  refine ⟨F, hF_bij, fun x ↦ ?_⟩
  -- Helper: if `map (φ.comp ψ_w) (𝟙 _) 1 x = 0`, then `map ψ_w (𝟙 _) 1 (map φ F 1 x) = 0`.
  have hstep : ∀ {L : Type} [Field L] (ψ : Field.absoluteGaloisGroup L →ₜ* Field.absoluteGaloisGroup K),
      (ContinuousCohomology.map (φ.comp ψ) (𝟙 _) 1).hom x.val = 0 →
      (ContinuousCohomology.map ψ (𝟙 _) 1).hom ((ContinuousCohomology.map φ F 1).hom x.val) = 0 := by
    intro L _ ψ h0
    have hcomp1 : CategoryStruct.comp (ContinuousCohomology.map φ F 1)
        (ContinuousCohomology.map ψ (𝟙 _) 1) =
        ContinuousCohomology.map (φ.comp ψ) ((resFunctor ψ.toMonoidHom).map F) 1 := by
      have h := ContinuousCohomology.map_comp φ ψ F (𝟙 _) 1
      refine Eq.trans h.symm ?_
      congr 1
    have hcomp2 : CategoryStruct.comp (ContinuousCohomology.map (φ.comp ψ) (𝟙 _) 1)
        (ContinuousCohomology.map (ContinuousMonoidHom.id _) ((resFunctor ψ.toMonoidHom).map F) 1) =
        ContinuousCohomology.map (φ.comp ψ) ((resFunctor ψ.toMonoidHom).map F) 1 := by
      have h := ContinuousCohomology.map_comp (φ.comp ψ) (ContinuousMonoidHom.id _)
        (𝟙 (res (φ.comp ψ).toMonoidHom E.galoisRepresentation))
        ((resFunctor ψ.toMonoidHom).map F) 1
      refine Eq.trans h.symm ?_
      congr 1
    have heq := hcomp1.trans hcomp2.symm
    have happ := congrFun (congrArg (fun f ↦ (f.hom : _ → _)) heq) x.val
    have happ' : (ContinuousCohomology.map ψ (𝟙 _) 1).hom ((ContinuousCohomology.map φ F 1).hom x.val) =
        (ContinuousCohomology.map (ContinuousMonoidHom.id _) ((resFunctor ψ.toMonoidHom).map F) 1).hom
          ((ContinuousCohomology.map (φ.comp ψ) (𝟙 _) 1).hom x.val) := happ
    rw [happ', h0]
    exact map_zero _
  -- Helper: given a place completion `L_v` of `ℚ` where `x` vanishes and a ring hom `j : L_v →+* L_w`,
  -- `x` vanishes under `φ.comp (map (algebraMap K L_w))`.
  have hplace : ∀ {L_v L_w : Type} [Field L_v] [Field L_w] [Algebra ℚ L_v] [Algebra K L_w]
      [Algebra ℚ L_w] (j : L_v →+* L_w),
      (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap ℚ L_v)) (𝟙 _) 1).hom
        x.val = 0 →
      (ContinuousCohomology.map (φ.comp (Field.absoluteGaloisGroup.map (algebraMap K L_w)))
        (𝟙 _) 1).hom x.val = 0 := by
    intro L_v L_w _ _ _ _ _ j hv0
    let φ_v := Field.absoluteGaloisGroup.map (algebraMap ℚ L_v)
    let θ := Field.absoluteGaloisGroup.map j
    let ψ_w := Field.absoluteGaloisGroup.map (algebraMap K L_w)
    obtain ⟨g₀, hconj⟩ := absoluteGaloisGroup_map_comp_conjugate
      (algebraMap ℚ K) (algebraMap K L_w) (algebraMap ℚ L_v) j
    have hcomp_v : (ContinuousCohomology.map (φ_v.comp θ) (𝟙 _) 1).hom x.val = 0 := by
      have h := ContinuousCohomology.map_comp φ_v θ
        (𝟙 (res φ_v.toMonoidHom E.galoisRepresentation))
        (𝟙 (res (φ_v.comp θ).toMonoidHom E.galoisRepresentation)) 1
      have h' : CategoryStruct.comp
          (ContinuousCohomology.map φ_v (𝟙 (res φ_v.toMonoidHom E.galoisRepresentation)) 1)
          (ContinuousCohomology.map θ (𝟙 (res (φ_v.comp θ).toMonoidHom E.galoisRepresentation)) 1) =
          ContinuousCohomology.map (φ_v.comp θ)
            (𝟙 (res (φ_v.comp θ).toMonoidHom E.galoisRepresentation)) 1 := by
        refine Eq.trans h.symm ?_
        congr 1
      have happ := congrFun (congrArg (fun f ↦ (f.hom : _ → _)) h') x.val
      have happ' : (ContinuousCohomology.map θ (𝟙 _) 1).hom
          ((ContinuousCohomology.map φ_v (𝟙 _) 1).hom x.val) =
          (ContinuousCohomology.map (φ_v.comp θ) (𝟙 _) 1).hom x.val := happ
      rw [← happ', hv0]
      exact map_zero _
    exact continuousCohomology_map_eq_zero_of_conjugate E (φ_v.comp θ) (φ.comp ψ_w) g₀
      (fun σ ↦ hconj σ) x.val hcomp_v
  -- Split `tateShafarevich` into infinite places and finite places.
  have hx_inf : x.val ∈ ContinuousCohomology.tateShafarevich
      (fun v : InfinitePlace ℚ ↦ v.Completion) E.galoisRepresentation 1 := x.property.1
  have hx_fin : x.val ∈ ContinuousCohomology.tateShafarevich
      (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ v.adicCompletion ℚ) E.galoisRepresentation 1 := x.property.2
  rw [ContinuousCohomology.mem_tateShafarevich] at hx_inf hx_fin
  exact AddSubgroup.mem_inf.mpr ⟨
    (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mpr fun w ↦ by
      apply hstep
      let v : InfinitePlace ℚ := w.comap (algebraMap ℚ K)
      have : w.LiesOver v := ⟨rfl⟩
      let j : v.Completion →+* w.Completion :=
        (InfinitePlace.Completion.equiv w).symm.toRingHom.comp
          ((UniformSpace.Completion.mapRingHom (algebraMap (WithAbs v.1) (WithAbs w.1))
            (InfinitePlace.LiesOver.isometry_algebraMap w v).continuous).comp
          (InfinitePlace.Completion.equiv v).toRingHom)
      exact hplace j (hx_inf v),
    (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mpr fun w ↦ by
      apply hstep
      let v : HeightOneSpectrum (𝓞 ℚ) := w.under (𝓞 ℚ)
      have : w.asIdeal.LiesOver v.asIdeal := Ideal.LiesOver.mk rfl
      let j : v.adicCompletion ℚ →+* w.adicCompletion K :=
        (HeightOneSpectrum.adicCompletion.equiv K w).symm.toRingHom.comp
          ((UniformSpace.Completion.mapRingHom
            (algebraMap (WithVal (v.valuation ℚ)) (WithVal (w.valuation K)))
            (HeightOneSpectrum.uniformContinuous_algebraMap_liesOver ℚ K v w).continuous).comp
          (HeightOneSpectrum.adicCompletion.equiv ℚ v).toRingHom)
      exact hplace j (hx_fin v)⟩

end ShaFunctoriality

/-- Final solution closing `WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R3.H2.R2.H1.R1.H1.R1.H1`. -/
theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H2_R1.H1 :=
  ShaFunctoriality.sha_functoriality
