import Mathlib.CategoryTheory.Adjunction.Opposites
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
import Mathlib.CategoryTheory.FiberedCategory.Fiber
import Mathlib.CategoryTheory.FiberedCategory.Fibered
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

namespace OMA.S_mo_488825

open CategoryTheory Category Functor

universe v₁ v₂ u₁ u₂

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳]

/-- The reindexing (pullback) functor `f^* : p.Fiber S ⥤ p.Fiber R` associated to a morphism
`f : R ⟶ S` in the base of a fibered category `p : 𝒳 ⥤ 𝒮`. -/
noncomputable def reindexing (p : 𝒳 ⥤ 𝒮) [p.IsFibered] {R S : 𝒮} (f : R ⟶ S) :
    p.Fiber S ⥤ p.Fiber R where
  obj a := ⟨IsPreFibered.pullbackObj a.2 f, IsPreFibered.pullbackObj_proj a.2 f⟩
  map {a b} φ :=
    have : p.IsHomLift (𝟙 S) φ.1 := φ.2
    ⟨IsCartesian.map p f (IsPreFibered.pullbackMap b.2 f) (IsPreFibered.pullbackMap a.2 f ≫ φ.1),
      inferInstance⟩
  map_id a := by
    apply Fiber.hom_ext
    change IsCartesian.map p f (IsPreFibered.pullbackMap a.2 f)
      (IsPreFibered.pullbackMap a.2 f ≫ 𝟙 a.1) = 𝟙 (IsPreFibered.pullbackObj a.2 f)
    have : p.IsHomLift (𝟙 R) (𝟙 (IsPreFibered.pullbackObj a.2 f)) :=
      IsHomLift.id (IsPreFibered.pullbackObj_proj a.2 f)
    apply IsCartesian.ext p f (IsPreFibered.pullbackMap a.2 f)
    simp
  map_comp {a b c} φ ψ := by
    apply Fiber.hom_ext
    have : p.IsHomLift (𝟙 S) φ.1 := φ.2
    have : p.IsHomLift (𝟙 S) ψ.1 := ψ.2
    change IsCartesian.map p f (IsPreFibered.pullbackMap c.2 f)
        (IsPreFibered.pullbackMap a.2 f ≫ φ.1 ≫ ψ.1) =
      IsCartesian.map p f (IsPreFibered.pullbackMap b.2 f)
        (IsPreFibered.pullbackMap a.2 f ≫ φ.1) ≫
      IsCartesian.map p f (IsPreFibered.pullbackMap c.2 f)
        (IsPreFibered.pullbackMap b.2 f ≫ ψ.1)
    apply IsCartesian.ext p f (IsPreFibered.pullbackMap c.2 f)
    simp only [assoc, IsCartesian.fac]
    simp only [← assoc, IsCartesian.fac]

/-- The canonical natural isomorphism `g'^* ∘ f^* ≅ f'^* ∘ g^*` induced by a commuting square
`g' ≫ f = f' ≫ g` in the base of a fibered category `p : 𝒳 ⥤ 𝒮`. -/
noncomputable def reindexingSqIso (p : 𝒳 ⥤ 𝒮) [p.IsFibered]
    {P Q R S : 𝒮} {f : R ⟶ S} {g : Q ⟶ S} {f' : P ⟶ Q} {g' : P ⟶ R}
    (hsq : g' ≫ f = f' ≫ g) :
    reindexing p f ⋙ reindexing p g' ≅ reindexing p g ⋙ reindexing p f' :=
  NatIso.ofComponents
    (fun a => by
      dsimp only [Functor.comp_obj, reindexing]
      let φ1 := IsPreFibered.pullbackMap (IsPreFibered.pullbackObj_proj a.2 f) g' ≫
        IsPreFibered.pullbackMap a.2 f
      let φ2 := IsPreFibered.pullbackMap (IsPreFibered.pullbackObj_proj a.2 g) f' ≫
        IsPreFibered.pullbackMap a.2 g
      haveI hcart1 : p.IsCartesian (f' ≫ g) φ1 := by
        rw [← hsq]; dsimp [φ1]; infer_instance
      haveI hcart2 : p.IsCartesian (f' ≫ g) φ2 := by
        dsimp [φ2]; infer_instance
      haveI : p.IsHomLift (f' ≫ g) φ1 := hcart1.toIsHomLift
      haveI : p.IsHomLift (f' ≫ g) φ2 := hcart2.toIsHomLift
      refine
        { hom := ⟨IsCartesian.map p (f' ≫ g) φ2 φ1, inferInstance⟩
          inv := ⟨IsCartesian.map p (f' ≫ g) φ1 φ2, inferInstance⟩
          hom_inv_id := ?_
          inv_hom_id := ?_ }
      · apply Fiber.hom_ext
        have : p.IsHomLift (𝟙 P) (𝟙 (IsPreFibered.pullbackObj (IsPreFibered.pullbackObj_proj a.2 f) g')) :=
          IsHomLift.id (IsPreFibered.pullbackObj_proj (IsPreFibered.pullbackObj_proj a.2 f) g')
        change IsCartesian.map p (f' ≫ g) φ2 φ1 ≫ IsCartesian.map p (f' ≫ g) φ1 φ2 = 𝟙 _
        apply IsCartesian.ext p (f' ≫ g) φ1
        simp [assoc, IsCartesian.fac]
      · apply Fiber.hom_ext
        have : p.IsHomLift (𝟙 P) (𝟙 (IsPreFibered.pullbackObj (IsPreFibered.pullbackObj_proj a.2 g) f')) :=
          IsHomLift.id (IsPreFibered.pullbackObj_proj (IsPreFibered.pullbackObj_proj a.2 g) f')
        change IsCartesian.map p (f' ≫ g) φ1 φ2 ≫ IsCartesian.map p (f' ≫ g) φ2 φ1 = 𝟙 _
        apply IsCartesian.ext p (f' ≫ g) φ2
        simp [assoc, IsCartesian.fac])
    (fun {a b} φ => by
      let φ1a := IsPreFibered.pullbackMap (IsPreFibered.pullbackObj_proj a.2 f) g' ≫
        IsPreFibered.pullbackMap a.2 f
      let φ2a := IsPreFibered.pullbackMap (IsPreFibered.pullbackObj_proj a.2 g) f' ≫
        IsPreFibered.pullbackMap a.2 g
      let φ1b := IsPreFibered.pullbackMap (IsPreFibered.pullbackObj_proj b.2 f) g' ≫
        IsPreFibered.pullbackMap b.2 f
      let φ2b := IsPreFibered.pullbackMap (IsPreFibered.pullbackObj_proj b.2 g) f' ≫
        IsPreFibered.pullbackMap b.2 g
      have hca : p.IsCartesian (f' ≫ g) φ1a := by rw [← hsq]; dsimp [φ1a]; infer_instance
      have hcb : p.IsCartesian (f' ≫ g) φ1b := by rw [← hsq]; dsimp [φ1b]; infer_instance
      have hca2 : p.IsCartesian (f' ≫ g) φ2a := by dsimp [φ2a]; infer_instance
      have hcb2 : p.IsCartesian (f' ≫ g) φ2b := by dsimp [φ2b]; infer_instance
      have h1a : p.IsHomLift (f' ≫ g) φ1a := hca.toIsHomLift
      have h1b : p.IsHomLift (f' ≫ g) φ1b := hcb.toIsHomLift
      have : p.IsHomLift (f' ≫ g) φ2a := hca2.toIsHomLift
      have : p.IsHomLift (f' ≫ g) φ2b := hcb2.toIsHomLift
      have : p.IsHomLift (𝟙 S) φ.1 := φ.2
      have : p.IsHomLift (𝟙 R) ((reindexing p f).map φ).1 := ((reindexing p f).map φ).2
      have : p.IsHomLift (𝟙 Q) ((reindexing p g).map φ).1 := ((reindexing p g).map φ).2
      refine (fun (u v : (reindexing p f ⋙ reindexing p g').obj a ⟶
            (reindexing p g ⋙ reindexing p f').obj b)
          (h : u.1 ≫ φ2b = v.1 ≫ φ2b) =>
        Fiber.hom_ext (@IsCartesian.ext _ _ _ _ p _ _ _ _ (f' ≫ g) φ2b hcb2 _ u.1 v.1 u.2 v.2 h)) _ _ ?_
      let m1 : IsPreFibered.pullbackObj (IsPreFibered.pullbackObj_proj a.2 f) g' ⟶
          IsPreFibered.pullbackObj (IsPreFibered.pullbackObj_proj b.2 f) g' :=
        ((reindexing p g').map ((reindexing p f).map φ)).1
      let m2 : IsPreFibered.pullbackObj (IsPreFibered.pullbackObj_proj a.2 g) f' ⟶
          IsPreFibered.pullbackObj (IsPreFibered.pullbackObj_proj b.2 g) f' :=
        ((reindexing p f').map ((reindexing p g).map φ)).1
      let ca := @IsCartesian.map _ _ _ _ p _ _ _ _ (f' ≫ g) φ2a hca2 _ φ1a h1a
      let cb := @IsCartesian.map _ _ _ _ p _ _ _ _ (f' ≫ g) φ2b hcb2 _ φ1b h1b
      have hfac : ∀ {X Y : 𝒮} (k : X ⟶ Y) {u v : p.Fiber Y} (ψ : u ⟶ v),
          ((reindexing p k).map ψ).1 ≫ IsPreFibered.pullbackMap v.2 k =
            IsPreFibered.pullbackMap u.2 k ≫ ψ.1 := fun {_ _} k {u v} ψ => by
        have : p.IsHomLift (𝟙 _) ψ.1 := ψ.2
        exact IsCartesian.fac p k (IsPreFibered.pullbackMap v.2 k)
          (IsPreFibered.pullbackMap u.2 k ≫ ψ.1)
      have hfac1 : m1 ≫ IsPreFibered.pullbackMap (IsPreFibered.pullbackObj_proj b.2 f) g' =
          IsPreFibered.pullbackMap (IsPreFibered.pullbackObj_proj a.2 f) g' ≫
            ((reindexing p f).map φ).1 := hfac g' ((reindexing p f).map φ)
      have hfac2 : ((reindexing p f).map φ).1 ≫ IsPreFibered.pullbackMap b.2 f =
          IsPreFibered.pullbackMap a.2 f ≫ φ.1 := hfac f φ
      have hfac3 : m2 ≫ IsPreFibered.pullbackMap (IsPreFibered.pullbackObj_proj b.2 g) f' =
          IsPreFibered.pullbackMap (IsPreFibered.pullbackObj_proj a.2 g) f' ≫
            ((reindexing p g).map φ).1 := hfac f' ((reindexing p g).map φ)
      have hfac4 : ((reindexing p g).map φ).1 ≫ IsPreFibered.pullbackMap b.2 g =
          IsPreFibered.pullbackMap a.2 g ≫ φ.1 := hfac g φ
      have hfb : cb ≫ φ2b = φ1b :=
        @IsCartesian.fac _ _ _ _ p _ _ _ _ (f' ≫ g) φ2b hcb2 _ φ1b h1b
      have hfa : ca ≫ φ2a = φ1a :=
        @IsCartesian.fac _ _ _ _ p _ _ _ _ (f' ≫ g) φ2a hca2 _ φ1a h1a
      change (m1 ≫ cb) ≫ φ2b = (ca ≫ m2) ≫ φ2b
      calc (m1 ≫ cb) ≫ φ2b
          = m1 ≫ (cb ≫ φ2b) := assoc _ _ _
        _ = m1 ≫ φ1b := congrArg (m1 ≫ ·) hfb
        _ = (m1 ≫ IsPreFibered.pullbackMap (IsPreFibered.pullbackObj_proj b.2 f) g') ≫
              IsPreFibered.pullbackMap b.2 f := (assoc _ _ _).symm
        _ = (IsPreFibered.pullbackMap (IsPreFibered.pullbackObj_proj a.2 f) g' ≫
              ((reindexing p f).map φ).1) ≫ IsPreFibered.pullbackMap b.2 f :=
            congrArg (· ≫ IsPreFibered.pullbackMap b.2 f) hfac1
        _ = IsPreFibered.pullbackMap (IsPreFibered.pullbackObj_proj a.2 f) g' ≫
              (((reindexing p f).map φ).1 ≫ IsPreFibered.pullbackMap b.2 f) := assoc _ _ _
        _ = IsPreFibered.pullbackMap (IsPreFibered.pullbackObj_proj a.2 f) g' ≫
              (IsPreFibered.pullbackMap a.2 f ≫ φ.1) :=
            congrArg (IsPreFibered.pullbackMap (IsPreFibered.pullbackObj_proj a.2 f) g' ≫ ·) hfac2
        _ = φ1a ≫ φ.1 := (assoc _ _ _).symm
        _ = (ca ≫ φ2a) ≫ φ.1 := congrArg (· ≫ φ.1) hfa.symm
        _ = ca ≫ (φ2a ≫ φ.1) := assoc _ _ _
        _ = ca ≫ (IsPreFibered.pullbackMap (IsPreFibered.pullbackObj_proj a.2 g) f' ≫
              (IsPreFibered.pullbackMap a.2 g ≫ φ.1)) :=
            congrArg (ca ≫ ·) (assoc _ _ _)
        _ = ca ≫ (IsPreFibered.pullbackMap (IsPreFibered.pullbackObj_proj a.2 g) f' ≫
              (((reindexing p g).map φ).1 ≫ IsPreFibered.pullbackMap b.2 g)) :=
            congrArg (fun k => ca ≫ (IsPreFibered.pullbackMap (IsPreFibered.pullbackObj_proj a.2 g) f' ≫ k))
              hfac4.symm
        _ = ca ≫ ((IsPreFibered.pullbackMap (IsPreFibered.pullbackObj_proj a.2 g) f' ≫
              ((reindexing p g).map φ).1) ≫ IsPreFibered.pullbackMap b.2 g) :=
            congrArg (ca ≫ ·) (assoc _ _ _).symm
        _ = ca ≫ ((m2 ≫ IsPreFibered.pullbackMap (IsPreFibered.pullbackObj_proj b.2 g) f') ≫
              IsPreFibered.pullbackMap b.2 g) :=
            congrArg (fun k => ca ≫ (k ≫ IsPreFibered.pullbackMap b.2 g)) hfac3.symm
        _ = ca ≫ (m2 ≫ φ2b) :=
            congrArg (ca ≫ ·) (assoc _ _ _)
        _ = (ca ≫ m2) ≫ φ2b := (assoc _ _ _).symm)

/-- The Beck-Chevalley mate transformation `Σ_{f'} ∘ g'^* ⟶ g^* ∘ Σ_f` for left adjoints
(internal sums) along a commuting square `g' ≫ f = f' ≫ g`. -/
noncomputable def beckChevalleySum (p : 𝒳 ⥤ 𝒮) [p.IsFibered]
    {P Q R S : 𝒮} {f : R ⟶ S} {g : Q ⟶ S} {f' : P ⟶ Q} {g' : P ⟶ R}
    (hsq : g' ≫ f = f' ≫ g)
    {L : p.Fiber R ⥤ p.Fiber S} {L' : p.Fiber P ⥤ p.Fiber Q}
    (adj : L ⊣ reindexing p f) (adj' : L' ⊣ reindexing p f') :
    reindexing p g' ⋙ L' ⟶ L ⋙ reindexing p g where
  app x := (adj'.homEquiv ((reindexing p g').obj x) ((reindexing p g).obj (L.obj x))).symm
    ((reindexing p g').map (adj.unit.app x) ≫ (reindexingSqIso p hsq).hom.app (L.obj x))
  naturality {x y} u := by
    apply (adj'.homEquiv _ _).injective
    simp only [Functor.comp_obj, Functor.comp_map]
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
    simp only [Equiv.apply_symm_apply, assoc]
    have hnat := (reindexingSqIso p hsq).hom.naturality (L.map u)
    have hunit := adj.unit.naturality u
    dsimp at hnat hunit
    rw [← hnat, ← assoc, ← (reindexing p g').map_comp, hunit, (reindexing p g').map_comp, assoc]

/-- The Beck-Chevalley mate transformation `g^* ∘ Π_f ⟶ Π_{f'} ∘ g'^*` for right adjoints
(internal products) along a commuting square `g' ≫ f = f' ≫ g`. -/
noncomputable def beckChevalleyProd (p : 𝒳 ⥤ 𝒮) [p.IsFibered]
    {P Q R S : 𝒮} {f : R ⟶ S} {g : Q ⟶ S} {f' : P ⟶ Q} {g' : P ⟶ R}
    (hsq : g' ≫ f = f' ≫ g)
    {R_f : p.Fiber R ⥤ p.Fiber S} {R_f' : p.Fiber P ⥤ p.Fiber Q}
    (adj : reindexing p f ⊣ R_f) (adj' : reindexing p f' ⊣ R_f') :
    R_f ⋙ reindexing p g ⟶ reindexing p g' ⋙ R_f' where
  app x := adj'.homEquiv ((reindexing p g).obj (R_f.obj x)) ((reindexing p g').obj x)
    ((reindexingSqIso p hsq).inv.app (R_f.obj x) ≫ (reindexing p g').map (adj.counit.app x))
  naturality {x y} u := by
    apply (adj'.homEquiv _ _).symm.injective
    simp only [Functor.comp_obj, Functor.comp_map]
    rw [Adjunction.homEquiv_naturality_right_symm, Adjunction.homEquiv_naturality_left_symm]
    simp only [Equiv.symm_apply_apply, assoc]
    have hnat := (reindexingSqIso p hsq).inv.naturality (R_f.map u)
    have hcounit := adj.counit.naturality u
    dsimp at hnat hcounit
    rw [← (reindexing p g').map_comp, ← hcounit, (reindexing p g').map_comp, ← assoc, hnat, assoc]

/-- The Beck-Chevalley mate transformation `(g'^*)ᵒᵖ ∘ L' ⟶ L ∘ (g^*)ᵒᵖ` for left adjoints
(internal sums) on the fiberwise opposite of `p` along a commuting square `g' ≫ f = f' ≫ g`. -/
noncomputable def beckChevalleyOpSum (p : 𝒳 ⥤ 𝒮) [p.IsFibered]
    {P Q R S : 𝒮} {f : R ⟶ S} {g : Q ⟶ S} {f' : P ⟶ Q} {g' : P ⟶ R}
    (hsq : g' ≫ f = f' ≫ g)
    {L : (p.Fiber R)ᵒᵖ ⥤ (p.Fiber S)ᵒᵖ} {L' : (p.Fiber P)ᵒᵖ ⥤ (p.Fiber Q)ᵒᵖ}
    (adj : L ⊣ (reindexing p f).op) (adj' : L' ⊣ (reindexing p f').op) :
    (reindexing p g').op ⋙ L' ⟶ L ⋙ (reindexing p g).op where
  app x := (adj'.homEquiv ((reindexing p g').op.obj x) ((reindexing p g).op.obj (L.obj x))).symm
    ((reindexing p g').op.map (adj.unit.app x) ≫
      ((reindexingSqIso p hsq).inv.app (L.obj x).unop).op)
  naturality {x y} u := by
    apply (adj'.homEquiv _ _).injective
    simp only [Functor.comp_obj, Functor.comp_map]
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
    simp only [Equiv.apply_symm_apply, assoc]
    have hnat : ((reindexingSqIso p hsq).inv.app (L.obj x).unop).op ≫
        (reindexing p f').op.map ((reindexing p g).op.map (L.map u)) =
        (reindexing p g').op.map ((reindexing p f).op.map (L.map u)) ≫
        ((reindexingSqIso p hsq).inv.app (L.obj y).unop).op := by
      change ((reindexingSqIso p hsq).inv.app (L.obj x).unop).op ≫
          ((reindexing p f').map ((reindexing p g).map (L.map u).unop)).op =
        ((reindexing p g').map ((reindexing p f).map (L.map u).unop)).op ≫
          ((reindexingSqIso p hsq).inv.app (L.obj y).unop).op
      rw [← op_comp, ← op_comp]
      congr 1
      have h := (reindexingSqIso p hsq).inv.naturality (L.map u).unop
      dsimp at h
      exact h
    have hunit := adj.unit.naturality u
    dsimp at hunit
    rw [hnat, ← assoc, ← (reindexing p g').op.map_comp, hunit, (reindexing p g').op.map_comp, assoc]
    rfl

/-- The pullback of the cocartesian arrow `x ⟶ L x` (induced by `adj : L ⊣ f^*`) along `g : Q ⟶ S`
in a commuting square `g' ≫ f = f' ≫ g`. -/
noncomputable def pulledBackCocartesianArrow (p : 𝒳 ⥤ 𝒮) [p.IsFibered]
    {P Q R S : 𝒮} {f : R ⟶ S} {g : Q ⟶ S} {f' : P ⟶ Q} {g' : P ⟶ R}
    (hsq : g' ≫ f = f' ≫ g)
    {L : p.Fiber R ⥤ p.Fiber S} (adj : L ⊣ reindexing p f) (x : p.Fiber R) :
    ((reindexing p g').obj x).1 ⟶ ((reindexing p g).obj (L.obj x)).1 :=
  ((reindexing p g').map (adj.unit.app x)).1 ≫
    ((reindexingSqIso p hsq).hom.app (L.obj x)).1 ≫
    IsPreFibered.pullbackMap (IsPreFibered.pullbackObj_proj (L.obj x).2 g) f'

/-- Characterization of internal sums and internal products for fibered categories (Streicher's
Theorem 7.1 and duality between internal products of `p` and internal sums of `pᵒᵖ`):
1. For any morphism `f : R ⟶ S` in the base of a fibered category `p : 𝒳 ⥤ 𝒮`, `reindexing p f`
   admits a left adjoint if and only if every object over `R` admits a cocartesian lift along `f`.
2. Along any commuting square `g' ≫ f = f' ≫ g`, the Beck-Chevalley mate for left adjoints
   `beckChevalleySum p hsq adj adj'` is a natural isomorphism if and only if for every `x` over `R`,
   the pulled-back arrow `pulledBackCocartesianArrow p hsq adj x` is cocartesian over `f'`.
3. A reindexing functor `reindexing p f` admits a right adjoint (internal product) if and only if
   its fiberwise opposite `(reindexing p f).op` admits a left adjoint (internal sum), and along any
   pullback square `IsPullback g' f' f g` in the base, the internal-product Beck-Chevalley mate
   `beckChevalleyProd` is an isomorphism if and only if the fiberwise-opposite internal-sum
   Beck-Chevalley mate `beckChevalleyOpSum` is an isomorphism. -/
theorem main :
    (∀ {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳]
      (p : 𝒳 ⥤ 𝒮) [p.IsFibered] {R S : 𝒮} (f : R ⟶ S),
      Functor.IsRightAdjoint (reindexing p f) ↔
        ∀ x : p.Fiber R, ∃ (y : p.Fiber S) (φ : x.1 ⟶ y.1), p.IsCocartesian f φ) ∧
    (∀ {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳]
      (p : 𝒳 ⥤ 𝒮) [p.IsFibered]
      {P Q R S : 𝒮} {f : R ⟶ S} {g : Q ⟶ S} {f' : P ⟶ Q} {g' : P ⟶ R}
      (hsq : g' ≫ f = f' ≫ g)
      {L : p.Fiber R ⥤ p.Fiber S} {L' : p.Fiber P ⥤ p.Fiber Q}
      (adj : L ⊣ reindexing p f) (adj' : L' ⊣ reindexing p f'),
      IsIso (beckChevalleySum p hsq adj adj') ↔
        ∀ x : p.Fiber R, p.IsCocartesian f' (pulledBackCocartesianArrow p hsq adj x)) ∧
    (∀ {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳]
      (p : 𝒳 ⥤ 𝒮) [p.IsFibered] {R S : 𝒮} (f : R ⟶ S),
      Functor.IsLeftAdjoint (reindexing p f) ↔ Functor.IsRightAdjoint (reindexing p f).op) ∧
    (∀ {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳]
      (p : 𝒳 ⥤ 𝒮) [p.IsFibered]
      {P Q R S : 𝒮} {f : R ⟶ S} {g : Q ⟶ S} {f' : P ⟶ Q} {g' : P ⟶ R}
      (hpb : IsPullback g' f' f g)
      {R_f : p.Fiber R ⥤ p.Fiber S} {R_f' : p.Fiber P ⥤ p.Fiber Q}
      (adj : reindexing p f ⊣ R_f) (adj' : reindexing p f' ⊣ R_f'),
      IsIso (beckChevalleyProd p hpb.w adj adj') ↔
        IsIso (beckChevalleyOpSum p hpb.w adj.op adj'.op)) := by
  sorry

end OMA.S_mo_488825
