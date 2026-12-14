import OMAStatements.S_mo_332846

-- Credit: @bigdegenenergy

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject
open AlgebraicGeometry AlgebraicGeometry.Scheme
open CochainComplex.HomComplex OMA.S_mo_332846

namespace OMA.R_mo_332846_R1

universe u v w

/-- The dependency order for iteration of cokernels is well-founded. -/
def H1 : Prop := WellFounded (fun i j : ℕ => i + 1 = j)

/-- The homology windows for a sequential cochain complex: the augmentation
window at the boundary and the three-term windows in the interior. -/
def H2 : Prop :=
  ∀ n : ℕ,
    (n = 0 ∧ (ComplexShape.up ℕ).prev n = 0 ∧ (ComplexShape.up ℕ).next n = 1) ∨
    ∃ k : ℕ, n = k + 1 ∧ (ComplexShape.up ℕ).prev n = k ∧
      (ComplexShape.up ℕ).next n = k + 2

section

private theorem dependency : H1 :=
  (measure (fun n : ℕ => n)).wf.mono (fun i j h => by
    change i < j
    change i + 1 = j at h
    omega)

private theorem windows : H2 := by
  intro n
  cases n with
  | zero => exact Or.inl ⟨rfl, by simp, by simp⟩
  | succ n => exact Or.inr ⟨n, rfl, by simp, by simp⟩

private theorem embeddings (X : Scheme.{u}) :
    ∃ (I : Coeff X ⥤ Coeff X) (η : 𝟭 (Coeff X) ⟶ I),
      (∀ F, Mono (η.app F)) ∧ (∀ F, Injective (I.obj F)) := by
  let C := Coeff X
  let T : C ⥤ Arrow C :=
    { obj := fun F => Arrow.mk (0 : F ⟶ (0 : C))
      map := fun f => Arrow.homMk' f (𝟙 (0 : C)) (by simp)
      map_id := fun _ => Arrow.hom_ext _ _ rfl rfl
      map_comp := fun _ _ => Arrow.hom_ext _ _ rfl (by simp) }
  let D := MorphismProperty.functorialFactorizationData
    (MorphismProperty.monomorphisms C) (MorphismProperty.monomorphisms C).rlp
  let η : 𝟭 C ⟶ T ⋙ D.Z :=
    { app := fun F => D.i.app (T.obj F)
      naturality := fun {F G} f => D.i.naturality (T.map f) }
  refine ⟨T ⋙ D.Z, η, fun F => D.hi (T.obj F), ?_⟩
  intro F
  exact (injective_iff_rlp_monomorphisms_of_isZero _ (isZero_zero C)).2 (D.hp (T.obj F))

/-- A cokernel followed by a monomorphism has the same kernel as the cokernel. -/
private theorem exact_mono_step {C : Type w} [Category.{v} C] [Abelian C]
    {A B E : C} (i : A ⟶ B) (e : cokernel i ⟶ E) [Mono e]
    (h : i ≫ (cokernel.π i ≫ e) = 0) :
    (ShortComplex.mk i (cokernel.π i ≫ e) h).Exact := by
  rw [ShortComplex.exact_iff_mono_cokernel_desc]
  have eq : cokernel.desc i (cokernel.π i ≫ e) h = e := by
    rw [← cancel_epi (cokernel.π i), cokernel.π_desc]
  change Mono (cokernel.desc i (cokernel.π i ≫ e) h)
  rw [eq]
  infer_instance

set_option maxHeartbeats 1000000 in
/-- Build the resolution by iterating the functorial cokernel of the embedding. -/
private theorem assemble {C : Type w} [Category.{v} C] [Abelian C]
    (hw : H1) (hW : H2) (I : C ⥤ C) (η : 𝟭 C ⟶ I)
    (hm : ∀ F, Mono (η.app F)) (hi : ∀ F, Injective (I.obj F)) :
    ∃ R : ∀ F : C, InjectiveResolution F, Canonical R := by
  let Q : C ⥤ C :=
    { obj := fun F => cokernel (η.app F)
      map := fun {F G} f => cokernel.map (η.app F) (η.app G) f (I.map f)
        (η.naturality f).symm
      map_id := fun F => by
        dsimp
        rw [← cancel_epi (cokernel.π (η.app F))]
        simp
      map_comp := fun {F G H} f g => by
        dsimp
        rw [← cancel_epi (cokernel.π (η.app F))]
        simp }
  let step (n : ℕ) (r : ∀ k : ℕ, k + 1 = n → C ⥤ C) : C ⥤ C :=
    match n with
    | 0 => 𝟭 C
    | k + 1 => r k rfl ⋙ Q
  let L : ℕ → C ⥤ C := hw.fix step
  have L₀ : L 0 = 𝟭 C := hw.fix_eq step 0
  have Ls (n : ℕ) : L (n + 1) = L n ⋙ Q := hw.fix_eq step (n + 1)
  -- Use a natural isomorphism rather than transporting individual components.
  let e (n : ℕ) : L n ⋙ Q ≅ L (n + 1) := eqToIso (Ls n).symm
  let J (n : ℕ) := L n ⋙ I
  let p (n : ℕ) (F : C) : (J n).obj F ⟶ (L (n + 1)).obj F :=
    cokernel.π (η.app ((L n).obj F)) ≫ (e n).hom.app F
  have hp (n : ℕ) {F G : C} (f : F ⟶ G) :
      (J n).map f ≫ p n G = p n F ≫ (L (n + 1)).map f := by
    change I.map ((L n).map f) ≫ _ ≫ _ = (_ ≫ _) ≫ _
    rw [← Category.assoc, Category.assoc (cokernel.π _) , ← (e n).hom.naturality f]
    change (I.map ((L n).map f) ≫ cokernel.π _) ≫ _ =
      cokernel.π _ ≫ Q.map ((L n).map f) ≫ _
    simp [Q, Category.assoc]
  let d (n : ℕ) : J n ⟶ J (n + 1) :=
    { app := fun F => p n F ≫ η.app ((L (n + 1)).obj F)
      naturality := fun {F G} f => by
        change (J n).map f ≫ p n G ≫ _ = (p n F ≫ _) ≫ I.map ((L (n + 1)).map f)
        have hn : (L (n + 1)).map f ≫ η.app ((L (n + 1)).obj G) =
            η.app ((L (n + 1)).obj F) ≫ I.map ((L (n + 1)).map f) :=
          η.naturality ((L (n + 1)).map f)
        rw [← Category.assoc, hp n f]
        simp only [Category.assoc, hn] }
  have dd (n : ℕ) (F : C) : (d n).app F ≫ (d (n + 1)).app F = 0 := by
    change (p n F ≫ η.app ((L (n + 1)).obj F)) ≫ (p (n + 1) F ≫ _) = 0
    simp [p]
  let K (F : C) := CochainComplex.of (fun n => (J n).obj F) (fun n => (d n).app F)
    (fun n => dd n F)
  have kd (F : C) (n : ℕ) : (K F).d n (n + 1) = (d n).app F :=
    CochainComplex.of_d (fun k => (J k).obj F) (fun k => (d k).app F) n
  let z : 𝟭 C ≅ L 0 := eqToIso L₀.symm
  let a (F : C) : F ⟶ (K F).X 0 := z.hom.app F ≫ η.app ((L 0).obj F)
  have ha (F : C) : a F ≫ (K F).d 0 1 = 0 := by
    rw [show (K F).d 0 1 = (d 0).app F from kd F 0]
    simp [a, d, p]
  have hex (F : C) (n : ℕ) :
      (ShortComplex.mk ((K F).d n (n + 1)) ((K F).d (n + 1) (n + 2))
        ((K F).d_comp_d n (n + 1) (n + 2))).Exact := by
    let i := η.app ((L n).obj F)
    let j := (e n).hom.app F ≫ η.app ((L (n + 1)).obj F)
    let k := η.app ((L (n + 1)).obj F)
    let j' := (e (n + 1)).hom.app F ≫ η.app ((L (n + 2)).obj F)
    let S := ShortComplex.mk k (cokernel.π k ≫ j') (by simp)
    let S' := ShortComplex.mk ((K F).d n (n + 1)) ((K F).d (n + 1) (n + 2))
      ((K F).d_comp_d n (n + 1) (n + 2))
    let φ : S' ⟶ S :=
      { τ₁ := p n F
        τ₂ := 𝟙 _
        τ₃ := 𝟙 _
        comm₁₂ := by
          change p n F ≫ k = S'.f ≫ 𝟙 _
          rw [Category.comp_id, show S'.f = (d n).app F from kd F n]
        comm₂₃ := by
          change _ = S'.g ≫ _
          rw [show S'.g = (d (n + 1)).app F from kd F (n + 1)]
          simp [S, d, p, j', k] }
    have : Epi φ.τ₁ := by change Epi (_ ≫ (e n).hom.app F); infer_instance
    have : IsIso φ.τ₂ := by change IsIso (𝟙 _); infer_instance
    have : Mono φ.τ₃ := by change Mono (𝟙 _); infer_instance
    have : Mono (η.app ((L (n + 2)).obj F)) := hm _
    have : Mono j' := by dsimp only [j']; infer_instance
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 (exact_mono_step k j' _)
  have hz (F : C) : (ShortComplex.mk (a F) ((K F).d 0 1) (ha F)).Exact := by
    let i := η.app ((L 0).obj F)
    let j := (e 0).hom.app F ≫ η.app ((L 1).obj F)
    let S := ShortComplex.mk i (cokernel.π i ≫ j) (by simp)
    let S' := ShortComplex.mk (a F) ((K F).d 0 1) (ha F)
    let φ : S' ⟶ S :=
      { τ₁ := z.hom.app F
        τ₂ := 𝟙 _
        τ₃ := 𝟙 _
        comm₁₂ := by simp [S, S', a, i]
        comm₂₃ := by
          change _ = S'.g ≫ _
          rw [show S'.g = (d 0).app F from kd F 0]
          simp [S, d, p, i, j] }
    have : Epi φ.τ₁ := by change Epi (z.hom.app F); infer_instance
    have : IsIso φ.τ₂ := by change IsIso (𝟙 _); infer_instance
    have : Mono φ.τ₃ := by change Mono (𝟙 _); infer_instance
    have : Mono (η.app ((L 1).obj F)) := hm _
    have : Mono j := by dsimp only [j]; infer_instance
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 (exact_mono_step i j _)
  let ι (F : C) := (CochainComplex.fromSingle₀Equiv (K F) F).symm ⟨a F, ha F⟩
  have hq (F : C) : QuasiIso (ι F) := by
    constructor
    intro n
    rcases hW n with ⟨rfl, hprev, hnext⟩ | ⟨k, rfl, hprev, hnext⟩
    · rw [quasiIsoAt_iff' _ 0 0 1 hprev hnext, ShortComplex.quasiIso_iff_of_zeros]
      · have : Mono (η.app ((L 0).obj F)) := hm _
        have : Mono (a F) := by dsimp only [a]; infer_instance
        simp only [HomologicalComplex.shortComplexFunctor'_map_τ₂,
          HomologicalComplex.shortComplexFunctor'_obj_g, ι,
          CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
        exact ⟨hz F, ‹Mono (a F)›⟩
      all_goals first | rfl | simp
    · apply (quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ _)).2
      exact (HomologicalComplex.exactAt_iff' _ _ _ _ hprev hnext).2 (hex F k)
  let R (F : C) : InjectiveResolution F :=
    { cocomplex := K F
      injective := fun n => hi ((L n).obj F)
      ι := ι F
      quasiIso := hq F }
  let m {F G : C} (f : F ⟶ G) : (K F) ⟶ (K G) :=
    CochainComplex.ofHom (fun n => (J n).map f) (fun n => by
      rw [kd F n, kd G n]
      exact (d n).naturality f)
  refine ⟨R, ⟨fun {_ _} f => m f, ?_, ?_, ?_, ?_⟩⟩
  · intro F
    apply HomologicalComplex.hom_ext
    intro n
    exact (J n).map_id F
  · intro F G H f g
    apply HomologicalComplex.hom_ext
    intro n
    exact (J n).map_comp f g
  · intro F G f
    apply HomologicalComplex.hom_ext
    intro n
    cases n with
    | zero =>
      simp only [HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero]
      change (ι F).f 0 ≫ I.map ((L 0).map f) = f ≫ (ι G).f 0
      simp only [ι, CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
      change (z.hom.app F ≫ η.app ((L 0).obj F)) ≫ I.map ((L 0).map f) =
        f ≫ (z.hom.app G ≫ η.app ((L 0).obj G))
      have hη : (L 0).map f ≫ η.app ((L 0).obj G) =
          η.app ((L 0).obj F) ≫ I.map ((L 0).map f) := η.naturality _
      have hz' : f ≫ z.hom.app G = z.hom.app F ≫ (L 0).map f := z.hom.naturality f
      rw [Category.assoc, ← hη, ← Category.assoc, ← hz', Category.assoc]
    | succ n => exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by simp)).eq_of_src _ _
  · intro F G f T
    refine ⟨InjectiveResolution.desc f T (R F), InjectiveResolution.desc_commutes f T (R F), ?_⟩
    intro b hb
    exact ⟨InjectiveResolution.descHomotopy f _ _ (InjectiveResolution.desc_commutes f T (R F)) hb⟩

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_332846.main := by
  intro h₁ h₂ X
  obtain ⟨I, η, hm, hi⟩ := embeddings X
  obtain ⟨R, hR⟩ := assemble h₁ h₂ I η hm hi
  refine ⟨R, hR, ?_⟩
  intro ℓ _ n
  exact ⟨⟨(R (integral X ℓ)).extAddEquivCohomologyClass⟩,
    ⟨(R (rational X ℓ)).extAddEquivCohomologyClass⟩⟩

end OMA.R_mo_332846_R1
