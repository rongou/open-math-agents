import OMAStatements.S_mo_488825

open CategoryTheory Category Functor OMA.S_mo_488825

namespace OMA.P_mo_488825

universe v₁ v₂ u₁ u₂

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳]

private lemma pullbackMap_isHomLift (p : 𝒳 ⥤ 𝒮) [p.IsFibered] {R S : 𝒮} (f : R ⟶ S)
    (a : p.Fiber S) :
    p.IsHomLift f (IsPreFibered.pullbackMap a.2 f) :=
  (inferInstance : p.IsCartesian f (IsPreFibered.pullbackMap a.2 f)).toIsHomLift

private lemma comp_lift_id_left (p : 𝒳 ⥤ 𝒮) {R S : 𝒮} {a b c : 𝒳}
    (φ : a ⟶ b) (f : R ⟶ S) (ψ : b ⟶ c)
    (hφ : p.IsHomLift (𝟙 R) φ) (hψ : p.IsHomLift f ψ) :
    p.IsHomLift f (φ ≫ ψ) :=
  @IsHomLift.comp_lift_id_left' _ _ _ _ p _ _ _ R φ hφ R S f ψ hψ

private lemma comp_lift_id_right (p : 𝒳 ⥤ 𝒮) {R S : 𝒮} {a b c : 𝒳}
    (f : R ⟶ S) (φ : a ⟶ b) (ψ : b ⟶ c)
    (hφ : p.IsHomLift f φ) (hψ : p.IsHomLift (𝟙 S) ψ) :
    p.IsHomLift f (φ ≫ ψ) :=
  @IsHomLift.comp_lift_id_right' _ _ _ _ p R S _ _ _ f φ hφ S ψ hψ

private lemma reindexing_map_fac (p : 𝒳 ⥤ 𝒮) [p.IsFibered] {R S : 𝒮} (f : R ⟶ S)
    {a b : p.Fiber S} (φ : a ⟶ b) :
    ((reindexing p f).map φ).1 ≫ IsPreFibered.pullbackMap b.2 f =
      IsPreFibered.pullbackMap a.2 f ≫ φ.1 := by
  have : p.IsHomLift (𝟙 S) φ.1 := φ.2
  exact IsCartesian.fac p f (IsPreFibered.pullbackMap b.2 f)
    (IsPreFibered.pullbackMap a.2 f ≫ φ.1)

/-- The canonical arrow `x ⟶ L x` induced by a left adjoint `adj : L ⊣ f^*` is cocartesian
over `f`. -/
private lemma adjUnitCocartesian (p : 𝒳 ⥤ 𝒮) [p.IsFibered] {R S : 𝒮} (f : R ⟶ S)
    {L : p.Fiber R ⥤ p.Fiber S} (adj : L ⊣ reindexing p f) (x : p.Fiber R) :
    p.IsCocartesian f ((adj.unit.app x).1 ≫ IsPreFibered.pullbackMap (L.obj x).2 f) := by
  have hLift : p.IsHomLift f ((adj.unit.app x).1 ≫ IsPreFibered.pullbackMap (L.obj x).2 f) :=
    comp_lift_id_left p (adj.unit.app x).1 f (IsPreFibered.pullbackMap (L.obj x).2 f)
      (adj.unit.app x).2 (pullbackMap_isHomLift p f (L.obj x))
  refine @IsCocartesian.mk _ _ _ _ p _ _ _ _ f _ hLift ?_
  intro b' ψ hψ
  let z : p.Fiber S := ⟨b', IsHomLift.codomain_eq p f ψ⟩
  let u : x ⟶ (reindexing p f).obj z :=
    ⟨IsCartesian.map p f (IsPreFibered.pullbackMap z.2 f) ψ,
      IsCartesian.map_isHomLift p f (IsPreFibered.pullbackMap z.2 f) ψ⟩
  let χ : L.obj x ⟶ z := (adj.homEquiv x z).symm u
  have hfac_χ : ((adj.unit.app x).1 ≫ IsPreFibered.pullbackMap (L.obj x).2 f) ≫ χ.1 = ψ := by
    calc ((adj.unit.app x).1 ≫ IsPreFibered.pullbackMap (L.obj x).2 f) ≫ χ.1
        = (adj.unit.app x).1 ≫ (IsPreFibered.pullbackMap (L.obj x).2 f ≫ χ.1) := assoc _ _ _
      _ = (adj.unit.app x).1 ≫ (((reindexing p f).map χ).1 ≫ IsPreFibered.pullbackMap z.2 f) :=
          congrArg ((adj.unit.app x).1 ≫ ·) (reindexing_map_fac p f χ).symm
      _ = ((adj.unit.app x).1 ≫ ((reindexing p f).map χ).1) ≫ IsPreFibered.pullbackMap z.2 f :=
          (assoc _ _ _).symm
      _ = (adj.homEquiv x z χ).1 ≫ IsPreFibered.pullbackMap z.2 f := by
          rw [Adjunction.homEquiv_unit]; rfl
      _ = u.1 ≫ IsPreFibered.pullbackMap z.2 f := by
          change ((adj.homEquiv x z) ((adj.homEquiv x z).symm u)).1 ≫ _ = _
          rw [Equiv.apply_symm_apply]
      _ = ψ := IsCartesian.fac p f (IsPreFibered.pullbackMap z.2 f) ψ
  refine ⟨χ.1, ⟨χ.2, hfac_χ⟩, ?_⟩
  rintro τ ⟨hτLift, hτFac⟩
  let τ' : L.obj x ⟶ z := ⟨τ, hτLift⟩
  have heq_u : adj.homEquiv x z τ' = u := by
    apply Fiber.hom_ext
    change (adj.homEquiv x z τ').1 = u.1
    refine @IsCartesian.ext _ _ _ _ p _ _ _ _ f (IsPreFibered.pullbackMap z.2 f) inferInstance
      _ _ _ (adj.homEquiv x z τ').2 u.2 ?_
    calc (adj.homEquiv x z τ').1 ≫ IsPreFibered.pullbackMap z.2 f
        = ((adj.unit.app x).1 ≫ ((reindexing p f).map τ').1) ≫ IsPreFibered.pullbackMap z.2 f := by
            rw [Adjunction.homEquiv_unit]; rfl
      _ = (adj.unit.app x).1 ≫ (((reindexing p f).map τ').1 ≫ IsPreFibered.pullbackMap z.2 f) :=
            assoc _ _ _
      _ = (adj.unit.app x).1 ≫ (IsPreFibered.pullbackMap (L.obj x).2 f ≫ τ) :=
            congrArg ((adj.unit.app x).1 ≫ ·) (reindexing_map_fac p f τ')
      _ = ((adj.unit.app x).1 ≫ IsPreFibered.pullbackMap (L.obj x).2 f) ≫ τ :=
            (assoc _ _ _).symm
      _ = ψ := hτFac
      _ = u.1 ≫ IsPreFibered.pullbackMap z.2 f :=
            (IsCartesian.fac p f (IsPreFibered.pullbackMap z.2 f) ψ).symm
  have hτ_eq : τ' = χ := by
    have := congrArg (adj.homEquiv x z).symm heq_u
    simpa [χ] using this
  exact congrArg Subtype.val hτ_eq

/-- Part 1 of Theorem 7.1: `reindexing p f` has a left adjoint if and only if every object over `R`
admits a cocartesian lift along `f`. -/
private lemma part1 (p : 𝒳 ⥤ 𝒮) [p.IsFibered] {R S : 𝒮} (f : R ⟶ S) :
    Functor.IsRightAdjoint (reindexing p f) ↔
      ∀ x : p.Fiber R, ∃ (y : p.Fiber S) (φ : x.1 ⟶ y.1), p.IsCocartesian f φ := by
  constructor
  · rintro ⟨L, ⟨adj⟩⟩ x
    exact ⟨L.obj x, (adj.unit.app x).1 ≫ IsPreFibered.pullbackMap (L.obj x).2 f,
      adjUnitCocartesian p f adj x⟩
  · intro h
    let y : p.Fiber R → p.Fiber S := fun x => (h x).choose
    let φ : ∀ x : p.Fiber R, x.1 ⟶ (y x).1 := fun x => (h x).choose_spec.choose
    have hφ : ∀ x : p.Fiber R, p.IsCocartesian f (φ x) := fun x => (h x).choose_spec.choose_spec
    let L : p.Fiber R ⥤ p.Fiber S :=
      { obj := y
        map := fun {x₁ x₂} u =>
          have : p.IsCocartesian f (φ x₁) := hφ x₁
          have : p.IsHomLift f (u.1 ≫ φ x₂) :=
            comp_lift_id_left p u.1 f (φ x₂) u.2 (hφ x₂).toIsHomLift
          ⟨IsCocartesian.map p f (φ x₁) (u.1 ≫ φ x₂), inferInstance⟩
        map_id := fun x => by
          have : p.IsCocartesian f (φ x) := hφ x
          apply Fiber.hom_ext
          have : p.IsHomLift (𝟙 S) (𝟙 (y x).1) := IsHomLift.id (y x).2
          have : p.IsHomLift f (𝟙 x.1 ≫ φ x) :=
            comp_lift_id_left p (𝟙 x.1) f (φ x) (IsHomLift.id x.2) (hφ x).toIsHomLift
          change IsCocartesian.map p f (φ x) (𝟙 x.1 ≫ φ x) = 𝟙 (y x).1
          apply IsCocartesian.ext p f (φ x)
          simp
        map_comp := fun {x₁ x₂ x₃} u v => by
          have : p.IsCocartesian f (φ x₁) := hφ x₁
          have : p.IsCocartesian f (φ x₂) := hφ x₂
          have : p.IsHomLift f (u.1 ≫ φ x₂) :=
            comp_lift_id_left p u.1 f (φ x₂) u.2 (hφ x₂).toIsHomLift
          have : p.IsHomLift f (v.1 ≫ φ x₃) :=
            comp_lift_id_left p v.1 f (φ x₃) v.2 (hφ x₃).toIsHomLift
          have : p.IsHomLift f ((u.1 ≫ v.1) ≫ φ x₃) :=
            comp_lift_id_left p (u.1 ≫ v.1) f (φ x₃) (u ≫ v).2 (hφ x₃).toIsHomLift
          apply Fiber.hom_ext
          change IsCocartesian.map p f (φ x₁) ((u.1 ≫ v.1) ≫ φ x₃) =
            IsCocartesian.map p f (φ x₁) (u.1 ≫ φ x₂) ≫
              IsCocartesian.map p f (φ x₂) (v.1 ≫ φ x₃)
          apply IsCocartesian.ext p f (φ x₁)
          simp only [IsCocartesian.fac, IsCocartesian.fac_assoc, assoc] }
    let adj : L ⊣ reindexing p f := Adjunction.mkOfHomEquiv
      { homEquiv := fun x z =>
          { toFun := fun g =>
              have : p.IsHomLift f (φ x ≫ g.1) :=
                comp_lift_id_right p f (φ x) g.1 (hφ x).toIsHomLift g.2
              ⟨IsCartesian.map p f (IsPreFibered.pullbackMap z.2 f) (φ x ≫ g.1),
                IsCartesian.map_isHomLift p f (IsPreFibered.pullbackMap z.2 f) (φ x ≫ g.1)⟩
            invFun := fun u =>
              have : p.IsCocartesian f (φ x) := hφ x
              have : p.IsHomLift f (u.1 ≫ IsPreFibered.pullbackMap z.2 f) :=
                comp_lift_id_left p u.1 f (IsPreFibered.pullbackMap z.2 f) u.2
                  (pullbackMap_isHomLift p f z)
              ⟨IsCocartesian.map p f (φ x) (u.1 ≫ IsPreFibered.pullbackMap z.2 f), inferInstance⟩
            left_inv := fun g => by
              have : p.IsCocartesian f (φ x) := hφ x
              have : p.IsHomLift (𝟙 S) g.1 := g.2
              have : p.IsHomLift f (φ x ≫ g.1) :=
                comp_lift_id_right p f (φ x) g.1 (hφ x).toIsHomLift g.2
              have : p.IsHomLift f
                  (IsCartesian.map p f (IsPreFibered.pullbackMap z.2 f) (φ x ≫ g.1) ≫
                    IsPreFibered.pullbackMap z.2 f) :=
                comp_lift_id_left p _ f (IsPreFibered.pullbackMap z.2 f)
                  (IsCartesian.map_isHomLift p f _ _) (pullbackMap_isHomLift p f z)
              apply Fiber.hom_ext
              change IsCocartesian.map p f (φ x)
                (IsCartesian.map p f (IsPreFibered.pullbackMap z.2 f) (φ x ≫ g.1) ≫
                  IsPreFibered.pullbackMap z.2 f) = g.1
              apply IsCocartesian.ext p f (φ x)
              simp only [IsCocartesian.fac, IsCartesian.fac]
            right_inv := fun u => by
              have : p.IsCocartesian f (φ x) := hφ x
              have : p.IsHomLift f (u.1 ≫ IsPreFibered.pullbackMap z.2 f) :=
                comp_lift_id_left p u.1 f (IsPreFibered.pullbackMap z.2 f) u.2
                  (pullbackMap_isHomLift p f z)
              have : p.IsHomLift f
                  (φ x ≫ IsCocartesian.map p f (φ x) (u.1 ≫ IsPreFibered.pullbackMap z.2 f)) :=
                comp_lift_id_right p f (φ x) _ (hφ x).toIsHomLift
                  (IsCocartesian.map_isHomLift p f (φ x) _)
              apply Fiber.hom_ext
              change IsCartesian.map p f (IsPreFibered.pullbackMap z.2 f)
                (φ x ≫ IsCocartesian.map p f (φ x) (u.1 ≫ IsPreFibered.pullbackMap z.2 f)) = u.1
              refine @IsCartesian.ext _ _ _ _ p _ _ _ _ f (IsPreFibered.pullbackMap z.2 f)
                inferInstance _ _ _ (IsCartesian.map_isHomLift p f _ _) u.2 ?_
              simp only [IsCartesian.fac, IsCocartesian.fac]
              rfl }
        homEquiv_naturality_left_symm := fun {x₁ x₂ z} u v => by
          have : p.IsCocartesian f (φ x₁) := hφ x₁
          have : p.IsCocartesian f (φ x₂) := hφ x₂
          have : p.IsHomLift f (u.1 ≫ φ x₂) :=
            comp_lift_id_left p u.1 f (φ x₂) u.2 (hφ x₂).toIsHomLift
          have : p.IsHomLift f (v.1 ≫ IsPreFibered.pullbackMap z.2 f) :=
            comp_lift_id_left p v.1 f (IsPreFibered.pullbackMap z.2 f) v.2
              (pullbackMap_isHomLift p f z)
          have : p.IsHomLift f ((u.1 ≫ v.1) ≫ IsPreFibered.pullbackMap z.2 f) :=
            comp_lift_id_left p (u.1 ≫ v.1) f (IsPreFibered.pullbackMap z.2 f) (u ≫ v).2
              (pullbackMap_isHomLift p f z)
          apply Fiber.hom_ext
          change IsCocartesian.map p f (φ x₁)
              ((u.1 ≫ v.1) ≫ IsPreFibered.pullbackMap z.2 f) =
            IsCocartesian.map p f (φ x₁) (u.1 ≫ φ x₂) ≫
              IsCocartesian.map p f (φ x₂) (v.1 ≫ IsPreFibered.pullbackMap z.2 f)
          apply IsCocartesian.ext p f (φ x₁)
          simp only [IsCocartesian.fac, IsCocartesian.fac_assoc, assoc]
          exact assoc _ _ _
        homEquiv_naturality_right := fun {x z₁ z₂} g w => by
          have : p.IsHomLift f (φ x ≫ g.1) :=
            comp_lift_id_right p f (φ x) g.1 (hφ x).toIsHomLift g.2
          have : p.IsHomLift f (φ x ≫ (g.1 ≫ w.1)) :=
            comp_lift_id_right p f (φ x) (g.1 ≫ w.1) (hφ x).toIsHomLift (g ≫ w).2
          have : p.IsHomLift f (IsPreFibered.pullbackMap z₁.2 f ≫ w.1) :=
            comp_lift_id_right p f (IsPreFibered.pullbackMap z₁.2 f) w.1
              (pullbackMap_isHomLift p f z₁) w.2
          apply Fiber.hom_ext
          change IsCartesian.map p f (IsPreFibered.pullbackMap z₂.2 f) (φ x ≫ (g.1 ≫ w.1)) =
            IsCartesian.map p f (IsPreFibered.pullbackMap z₁.2 f) (φ x ≫ g.1) ≫
              IsCartesian.map p f (IsPreFibered.pullbackMap z₂.2 f)
                (IsPreFibered.pullbackMap z₁.2 f ≫ w.1)
          apply IsCartesian.ext p f (IsPreFibered.pullbackMap z₂.2 f)
          calc IsCartesian.map p f (IsPreFibered.pullbackMap z₂.2 f) (φ x ≫ (g.1 ≫ w.1)) ≫
                IsPreFibered.pullbackMap z₂.2 f
              = φ x ≫ (g.1 ≫ w.1) := IsCartesian.fac p f _ _
            _ = (φ x ≫ g.1) ≫ w.1 := (assoc _ _ _).symm
            _ = (IsCartesian.map p f (IsPreFibered.pullbackMap z₁.2 f) (φ x ≫ g.1) ≫
                  IsPreFibered.pullbackMap z₁.2 f) ≫ w.1 :=
                congrArg (· ≫ w.1) (IsCartesian.fac p f _ _).symm
            _ = IsCartesian.map p f (IsPreFibered.pullbackMap z₁.2 f) (φ x ≫ g.1) ≫
                  (IsPreFibered.pullbackMap z₁.2 f ≫ w.1) := assoc _ _ _
            _ = IsCartesian.map p f (IsPreFibered.pullbackMap z₁.2 f) (φ x ≫ g.1) ≫
                  (IsCartesian.map p f (IsPreFibered.pullbackMap z₂.2 f)
                    (IsPreFibered.pullbackMap z₁.2 f ≫ w.1) ≫
                    IsPreFibered.pullbackMap z₂.2 f) :=
                congrArg (IsCartesian.map p f (IsPreFibered.pullbackMap z₁.2 f) (φ x ≫ g.1) ≫ ·)
                  (IsCartesian.fac p f _ _).symm
            _ = (IsCartesian.map p f (IsPreFibered.pullbackMap z₁.2 f) (φ x ≫ g.1) ≫
                  IsCartesian.map p f (IsPreFibered.pullbackMap z₂.2 f)
                    (IsPreFibered.pullbackMap z₁.2 f ≫ w.1)) ≫
                  IsPreFibered.pullbackMap z₂.2 f := (assoc _ _ _).symm }
    exact ⟨L, ⟨adj⟩⟩

/-- Postcomposing a cocartesian arrow `φ : a ⟶ u.1` over `f` with a vertical morphism `τ : u ⟶ v`
in `p.Fiber S` yields a cocartesian arrow over `f` if and only if `τ` is an isomorphism in
`p.Fiber S`. -/
private lemma isIso_iff_cocartesian_comp (p : 𝒳 ⥤ 𝒮) {R S : 𝒮} (f : R ⟶ S)
    {a : 𝒳} {u v : p.Fiber S} (φ : a ⟶ u.1) [p.IsCocartesian f φ] (τ : u ⟶ v) :
    IsIso τ ↔ p.IsCocartesian f (φ ≫ τ.1) := by
  constructor
  · intro hIso
    let e : u.1 ≅ v.1 := (Fiber.fiberInclusion (p := p)).mapIso (asIso τ)
    have : p.IsHomLift (𝟙 S) e.hom := τ.2
    exact IsCocartesian.of_comp_iso p f φ e
  · intro hCocart
    have : p.IsCocartesian f (φ ≫ τ.1) := hCocart
    have : p.IsHomLift (𝟙 S) τ.1 := τ.2
    let σ : v ⟶ u := ⟨IsCocartesian.map p f (φ ≫ τ.1) φ, inferInstance⟩
    refine ⟨⟨σ, ?_, ?_⟩⟩
    · apply Fiber.hom_ext
      change τ.1 ≫ σ.1 = 𝟙 u.1
      have : p.IsHomLift (𝟙 S) (𝟙 u.1) := IsHomLift.id u.2
      have : p.IsHomLift (𝟙 S) (τ.1 ≫ σ.1) := (τ ≫ σ).2
      apply IsCocartesian.ext p f φ
      calc φ ≫ (τ.1 ≫ σ.1)
          = (φ ≫ τ.1) ≫ σ.1 := (assoc _ _ _).symm
        _ = φ := IsCocartesian.fac p f (φ ≫ τ.1) φ
        _ = φ ≫ 𝟙 u.1 := (comp_id φ).symm
    · apply Fiber.hom_ext
      change σ.1 ≫ τ.1 = 𝟙 v.1
      have : p.IsHomLift (𝟙 S) (𝟙 v.1) := IsHomLift.id v.2
      have : p.IsHomLift (𝟙 S) (σ.1 ≫ τ.1) := (σ ≫ τ).2
      apply IsCocartesian.ext p f (φ ≫ τ.1)
      calc (φ ≫ τ.1) ≫ (σ.1 ≫ τ.1)
          = ((φ ≫ τ.1) ≫ σ.1) ≫ τ.1 := (assoc _ _ _).symm
        _ = φ ≫ τ.1 := congrArg (· ≫ τ.1) (IsCocartesian.fac p f (φ ≫ τ.1) φ)
        _ = (φ ≫ τ.1) ≫ 𝟙 v.1 := (comp_id _).symm

/-- Part 2 of Theorem 7.1: the Beck-Chevalley mate `beckChevalleySum` is a natural isomorphism if
and only if each pulled-back cocartesian arrow `pulledBackCocartesianArrow` is cocartesian. -/
private lemma part2 (p : 𝒳 ⥤ 𝒮) [p.IsFibered]
    {P Q R S : 𝒮} {f : R ⟶ S} {g : Q ⟶ S} {f' : P ⟶ Q} {g' : P ⟶ R}
    (hsq : g' ≫ f = f' ≫ g)
    {L : p.Fiber R ⥤ p.Fiber S} {L' : p.Fiber P ⥤ p.Fiber Q}
    (adj : L ⊣ reindexing p f) (adj' : L' ⊣ reindexing p f') :
    IsIso (beckChevalleySum p hsq adj adj') ↔
      ∀ x : p.Fiber R, p.IsCocartesian f' (pulledBackCocartesianArrow p hsq adj x) := by
  rw [NatTrans.isIso_iff_isIso_app]
  refine forall_congr' fun x => ?_
  let φ' : ((reindexing p g').obj x).1 ⟶ (L'.obj ((reindexing p g').obj x)).1 :=
    (adj'.unit.app ((reindexing p g').obj x)).1 ≫
      IsPreFibered.pullbackMap (L'.obj ((reindexing p g').obj x)).2 f'
  have : p.IsCocartesian f' φ' := adjUnitCocartesian p f' adj' ((reindexing p g').obj x)
  have hcomp : φ' ≫ ((beckChevalleySum p hsq adj adj').app x).1 =
      pulledBackCocartesianArrow p hsq adj x := by
    let β := (beckChevalleySum p hsq adj adj').app x
    calc φ' ≫ β.1
        = (adj'.unit.app ((reindexing p g').obj x)).1 ≫
            (IsPreFibered.pullbackMap (L'.obj ((reindexing p g').obj x)).2 f' ≫ β.1) :=
          assoc _ _ _
      _ = (adj'.unit.app ((reindexing p g').obj x)).1 ≫
            (((reindexing p f').map β).1 ≫
              IsPreFibered.pullbackMap ((reindexing p g).obj (L.obj x)).2 f') :=
          congrArg ((adj'.unit.app ((reindexing p g').obj x)).1 ≫ ·)
            (reindexing_map_fac p f' β).symm
      _ = ((adj'.unit.app ((reindexing p g').obj x)).1 ≫ ((reindexing p f').map β).1) ≫
            IsPreFibered.pullbackMap ((reindexing p g).obj (L.obj x)).2 f' :=
          (assoc _ _ _).symm
      _ = (adj'.homEquiv ((reindexing p g').obj x) ((reindexing p g).obj (L.obj x)) β).1 ≫
            IsPreFibered.pullbackMap ((reindexing p g).obj (L.obj x)).2 f' := by
          rw [Adjunction.homEquiv_unit]; rfl
      _ = (((reindexing p g').map (adj.unit.app x) ≫
            (reindexingSqIso p hsq).hom.app (L.obj x))).1 ≫
            IsPreFibered.pullbackMap ((reindexing p g).obj (L.obj x)).2 f' := by
          change ((adj'.homEquiv _ _) ((adj'.homEquiv _ _).symm _)).1 ≫ _ = _
          rw [Equiv.apply_symm_apply]
      _ = pulledBackCocartesianArrow p hsq adj x := assoc _ _ _
  rw [← hcomp]
  exact isIso_iff_cocartesian_comp p f' φ' ((beckChevalleySum p hsq adj adj').app x)

/-- Part 3: `reindexing p f` has a right adjoint (internal product) if and only if its fiberwise
opposite `(reindexing p f).op` has a left adjoint (internal sum). -/
private lemma part3 (p : 𝒳 ⥤ 𝒮) [p.IsFibered] {R S : 𝒮} (f : R ⟶ S) :
    Functor.IsLeftAdjoint (reindexing p f) ↔ Functor.IsRightAdjoint (reindexing p f).op := by
  constructor
  · intro h
    exact inferInstance
  · rintro ⟨L, ⟨adj⟩⟩
    exact ⟨L.unop, ⟨adj.unop⟩⟩

/-- Part 4: along a pullback square, the internal-product Beck-Chevalley mate is an isomorphism
if and only if the fiberwise-opposite internal-sum Beck-Chevalley mate is an isomorphism. -/
private lemma part4 (p : 𝒳 ⥤ 𝒮) [p.IsFibered]
    {P Q R S : 𝒮} {f : R ⟶ S} {g : Q ⟶ S} {f' : P ⟶ Q} {g' : P ⟶ R}
    (hpb : IsPullback g' f' f g)
    {R_f : p.Fiber R ⥤ p.Fiber S} {R_f' : p.Fiber P ⥤ p.Fiber Q}
    (adj : reindexing p f ⊣ R_f) (adj' : reindexing p f' ⊣ R_f') :
    IsIso (beckChevalleyProd p hpb.w adj adj') ↔
      IsIso (beckChevalleyOpSum p hpb.w adj.op adj'.op) := by
  have happ : ∀ x : p.Fiber R,
      (beckChevalleyOpSum p hpb.w adj.op adj'.op).app (Opposite.op x) =
        ((beckChevalleyProd p hpb.w adj adj').app x).op := by
    intro x
    apply (adj'.op.homEquiv ((reindexing p g').op.obj (Opposite.op x))
      ((reindexing p g).op.obj (R_f.op.obj (Opposite.op x)))).injective
    dsimp only [beckChevalleyOpSum, beckChevalleyProd]
    rw [Equiv.apply_symm_apply]
    change ((reindexing p g').map (adj.counit.app x)).op ≫
        ((reindexingSqIso p hpb.w).inv.app (R_f.obj x)).op =
      adj'.op.unit.app ((reindexing p g').op.obj (Opposite.op x)) ≫
        (reindexing p f').op.map
          (adj'.homEquiv ((reindexing p g).obj (R_f.obj x)) ((reindexing p g').obj x)
            ((reindexingSqIso p hpb.w).inv.app (R_f.obj x) ≫
              (reindexing p g').map (adj.counit.app x))).op
    rw [← op_comp]
    change ((reindexingSqIso p hpb.w).inv.app (R_f.obj x) ≫
        (reindexing p g').map (adj.counit.app x)).op =
      (adj'.counit.app ((reindexing p g').obj x)).op ≫
        ((reindexing p f').map
          (adj'.homEquiv ((reindexing p g).obj (R_f.obj x)) ((reindexing p g').obj x)
            ((reindexingSqIso p hpb.w).inv.app (R_f.obj x) ≫
              (reindexing p g').map (adj.counit.app x)))).op
    rw [← op_comp]
    congr 1
    exact ((adj'.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)).symm
  rw [NatTrans.isIso_iff_isIso_app, NatTrans.isIso_iff_isIso_app]
  constructor
  · intro h x
    obtain ⟨x⟩ := x
    rw [happ x]
    have : IsIso ((beckChevalleyProd p hpb.w adj adj').app x) := h x
    infer_instance
  · intro h x
    have h' : IsIso (((beckChevalleyProd p hpb.w adj adj').app x).op) := by
      rw [← happ x]
      exact h (Opposite.op x)
    exact isIso_of_op ((beckChevalleyProd p hpb.w adj adj').app x)

end OMA.P_mo_488825

theorem OMA.solution : type_of% @OMA.S_mo_488825.main :=
  ⟨fun p _ _ _ f => OMA.P_mo_488825.part1 p f,
   fun p _ _ _ _ _ _ _ _ _ hsq _ _ adj adj' => OMA.P_mo_488825.part2 p hsq adj adj',
   fun p _ _ _ f => OMA.P_mo_488825.part3 p f,
   fun p _ _ _ _ _ _ _ _ _ hpb _ _ adj adj' => OMA.P_mo_488825.part4 p hpb adj adj'⟩
