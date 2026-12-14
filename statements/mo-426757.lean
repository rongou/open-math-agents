import Mathlib.Logic.Function.Basic

namespace OMA.S_mo_426757

/-!
# Freeness and Transformationality of `PNet_E(C)` as a Linearly Distributive Category

Formalizes the core theorems answering MathOverflow 426757:
1. **Cockett-Seely Representation (`Poly(D)`)**: Every non-symmetric linearly distributive
   category `D` canonically embeds into a planar two-tensor polycategory `P` whose
   underlying linearly distributive category `underlyingLDC P` is isomorphic to `D`.
2. **Freeness of `PNet_E(C)`**: For any directed graph `C` and parallel equations `E`,
   the underlying linearly distributive category `U(PolyNet_E(C))` of the free planar
   two-tensor polycategory `PolyNet_E(C)` satisfies the universal property of the free
   non-symmetric linearly distributive category on `(C, E)`.
3. **Transformationality**: Every 1-input 1-output proof net in `U(PolyNet_E(C))` is
   transformational, i.e., equivalent under the polycategorical surgical equations to a
   term built from `C`-morphisms and the linearly distributive structure morphisms using
   composition, tensor, and par.
-/

/-- Non-symmetric linearly distributive category (Cockett-Seely). -/
structure LDC where
  Ob : Type
  Hom : Ob → Ob → Type
  id : ∀ A, Hom A A
  comp : ∀ {A B C}, Hom A B → Hom B C → Hom A C
  id_comp : ∀ {A B} (f : Hom A B), comp (id A) f = f
  comp_id : ∀ {A B} (f : Hom A B), comp f (id B) = f
  comp_assoc : ∀ {A B C D} (f : Hom A B) (g : Hom B C) (h : Hom C D),
    comp (comp f g) h = comp f (comp g h)
  -- Tensor monoidal structure
  tens : Ob → Ob → Ob
  unitT : Ob
  tensMap : ∀ {A B C D}, Hom A B → Hom C D → Hom (tens A C) (tens B D)
  tens_id : ∀ A B, tensMap (id A) (id B) = id (tens A B)
  tens_comp : ∀ {A₁ A₂ A₃ B₁ B₂ B₃}
    (f₁ : Hom A₁ A₂) (f₂ : Hom A₂ A₃) (g₁ : Hom B₁ B₂) (g₂ : Hom B₂ B₃),
    tensMap (comp f₁ f₂) (comp g₁ g₂) = comp (tensMap f₁ g₁) (tensMap f₂ g₂)
  assocT : ∀ A B C, Hom (tens (tens A B) C) (tens A (tens B C))
  assocTInv : ∀ A B C, Hom (tens A (tens B C)) (tens (tens A B) C)
  assocT_inv : ∀ A B C, comp (assocT A B C) (assocTInv A B C) = id (tens (tens A B) C)
  assocTInv_assocT : ∀ A B C, comp (assocTInv A B C) (assocT A B C) = id (tens A (tens B C))
  assocT_nat : ∀ {A A' B B' C C'} (f : Hom A A') (g : Hom B B') (h : Hom C C'),
    comp (tensMap (tensMap f g) h) (assocT A' B' C') =
      comp (assocT A B C) (tensMap f (tensMap g h))
  leftUnitT : ∀ A, Hom (tens unitT A) A
  leftUnitTInv : ∀ A, Hom A (tens unitT A)
  leftUnitT_inv : ∀ A, comp (leftUnitT A) (leftUnitTInv A) = id (tens unitT A)
  leftUnitTInv_leftUnitT : ∀ A, comp (leftUnitTInv A) (leftUnitT A) = id A
  leftUnitT_nat : ∀ {A B} (f : Hom A B),
    comp (tensMap (id unitT) f) (leftUnitT B) = comp (leftUnitT A) f
  rightUnitT : ∀ A, Hom (tens A unitT) A
  rightUnitTInv : ∀ A, Hom A (tens A unitT)
  rightUnitT_inv : ∀ A, comp (rightUnitT A) (rightUnitTInv A) = id (tens A unitT)
  rightUnitTInv_rightUnitT : ∀ A, comp (rightUnitTInv A) (rightUnitT A) = id A
  rightUnitT_nat : ∀ {A B} (f : Hom A B),
    comp (tensMap f (id unitT)) (rightUnitT B) = comp (rightUnitT A) f
  pentagonT : ∀ A B C D,
    comp (tensMap (assocT A B C) (id D))
      (comp (assocT A (tens B C) D) (tensMap (id A) (assocT B C D))) =
      comp (assocT (tens A B) C D) (assocT A B (tens C D))
  triangleT : ∀ A B,
    comp (assocT A unitT B) (tensMap (id A) (leftUnitT B)) =
      tensMap (rightUnitT A) (id B)
  -- Par monoidal structure
  par : Ob → Ob → Ob
  unitP : Ob
  parMap : ∀ {A B C D}, Hom A B → Hom C D → Hom (par A C) (par B D)
  par_id : ∀ A B, parMap (id A) (id B) = id (par A B)
  par_comp : ∀ {A₁ A₂ A₃ B₁ B₂ B₃}
    (f₁ : Hom A₁ A₂) (f₂ : Hom A₂ A₃) (g₁ : Hom B₁ B₂) (g₂ : Hom B₂ B₃),
    parMap (comp f₁ f₂) (comp g₁ g₂) = comp (parMap f₁ g₁) (parMap f₂ g₂)
  assocP : ∀ A B C, Hom (par (par A B) C) (par A (par B C))
  assocPInv : ∀ A B C, Hom (par A (par B C)) (par (par A B) C)
  assocP_inv : ∀ A B C, comp (assocP A B C) (assocPInv A B C) = id (par (par A B) C)
  assocPInv_assocP : ∀ A B C, comp (assocPInv A B C) (assocP A B C) = id (par A (par B C))
  assocP_nat : ∀ {A A' B B' C C'} (f : Hom A A') (g : Hom B B') (h : Hom C C'),
    comp (parMap (parMap f g) h) (assocP A' B' C') =
      comp (assocP A B C) (parMap f (parMap g h))
  leftUnitP : ∀ A, Hom (par unitP A) A
  leftUnitPInv : ∀ A, Hom A (par unitP A)
  leftUnitP_inv : ∀ A, comp (leftUnitP A) (leftUnitPInv A) = id (par unitP A)
  leftUnitPInv_leftUnitP : ∀ A, comp (leftUnitPInv A) (leftUnitP A) = id A
  leftUnitP_nat : ∀ {A B} (f : Hom A B),
    comp (parMap (id unitP) f) (leftUnitP B) = comp (leftUnitP A) f
  rightUnitP : ∀ A, Hom (par A unitP) A
  rightUnitPInv : ∀ A, Hom A (par A unitP)
  rightUnitP_inv : ∀ A, comp (rightUnitP A) (rightUnitPInv A) = id (par A unitP)
  rightUnitPInv_rightUnitP : ∀ A, comp (rightUnitPInv A) (rightUnitP A) = id A
  rightUnitP_nat : ∀ {A B} (f : Hom A B),
    comp (parMap f (id unitP)) (rightUnitP B) = comp (rightUnitP A) f
  pentagonP : ∀ A B C D,
    comp (parMap (assocP A B C) (id D))
      (comp (assocP A (par B C) D) (parMap (id A) (assocP B C D))) =
      comp (assocP (par A B) C D) (assocP A B (par C D))
  triangleP : ∀ A B,
    comp (assocP A unitP B) (parMap (id A) (leftUnitP B)) =
      parMap (rightUnitP A) (id B)
  -- Linear distributivities
  distL : ∀ A B C, Hom (tens A (par B C)) (par (tens A B) C)
  distR : ∀ A B C, Hom (tens (par A B) C) (par A (tens B C))
  distL_nat : ∀ {A A' B B' C C'} (f : Hom A A') (g : Hom B B') (h : Hom C C'),
    comp (tensMap f (parMap g h)) (distL A' B' C') =
      comp (distL A B C) (parMap (tensMap f g) h)
  distR_nat : ∀ {A A' B B' C C'} (f : Hom A A') (g : Hom B B') (h : Hom C C'),
    comp (tensMap (parMap f g) h) (distR A' B' C') =
      comp (distR A B C) (parMap f (tensMap g h))
  -- Cockett-Seely coherence axioms
  distL_unitT : ∀ B C,
    comp (distL unitT B C) (parMap (leftUnitT B) (id C)) = leftUnitT (par B C)
  distR_unitT : ∀ A B,
    comp (distR A B unitT) (parMap (id A) (rightUnitT B)) = rightUnitT (par A B)
  distL_unitP : ∀ A B,
    comp (distL A B unitP) (rightUnitP (tens A B)) = tensMap (id A) (rightUnitP B)
  distR_unitP : ∀ B C,
    comp (distR unitP B C) (leftUnitP (tens B C)) = tensMap (leftUnitP B) (id C)
  distL_assocT : ∀ A B C D,
    comp (assocT A B (par C D)) (comp (tensMap (id A) (distL B C D)) (distL A (tens B C) D)) =
      comp (distL (tens A B) C D) (parMap (assocT A B C) (id D))
  distR_assocT : ∀ A B C D,
    comp (assocTInv (par A B) C D)
      (comp (tensMap (distR A B C) (id D))
        (comp (distR A (tens B C) D) (parMap (id A) (assocT B C D)))) =
      distR A B (tens C D)
  distL_assocP : ∀ A B C D,
    comp (tensMap (id A) (assocPInv B C D)) (comp (distL A (par B C) D) (parMap (distL A B C) (id D))) =
      comp (distL A B (par C D)) (assocPInv (tens A B) C D)
  distR_assocP : ∀ A B C D,
    comp (tensMap (assocP A B C) (id D)) (comp (distR A (par B C) D) (parMap (id A) (distR B C D))) =
      comp (distR (par A B) C D) (assocP A B (tens C D))
  dist_pentagon : ∀ A B C D,
    comp (distR A B (par C D)) (comp (parMap (id A) (distL B C D)) (assocPInv A (tens B C) D)) =
      comp (distL (par A B) C D) (parMap (distR A B C) (id D))
  dist_mixed : ∀ A B C D,
    comp (assocTInv A (par B C) D) (comp (tensMap (distL A B C) (id D)) (distR (tens A B) C D)) =
      comp (tensMap (id A) (distR B C D)) (distL A B (tens C D))

/-- Transporting a morphism along equalities of endpoints. -/
def castHom (D : LDC) {A A' B B' : D.Ob} (hA : A = A') (hB : B = B')
    (f : D.Hom A B) : D.Hom A' B' :=
  hA ▸ hB ▸ f

/-- Strict-on-structure functor between linearly distributive categories. -/
structure LDCFunctor (D₁ D₂ : LDC) where
  onOb : D₁.Ob → D₂.Ob
  onOb_tens : ∀ A B, onOb (D₁.tens A B) = D₂.tens (onOb A) (onOb B)
  onOb_unitT : onOb D₁.unitT = D₂.unitT
  onOb_par : ∀ A B, onOb (D₁.par A B) = D₂.par (onOb A) (onOb B)
  onOb_unitP : onOb D₁.unitP = D₂.unitP
  onHom : ∀ {A B}, D₁.Hom A B → D₂.Hom (onOb A) (onOb B)
  map_id : ∀ A, onHom (D₁.id A) = D₂.id (onOb A)
  map_comp : ∀ {A B C} (f : D₁.Hom A B) (g : D₁.Hom B C),
    onHom (D₁.comp f g) = D₂.comp (onHom f) (onHom g)
  map_tensMap : ∀ {A B C D} (f : D₁.Hom A B) (g : D₁.Hom C D),
    castHom D₂ (onOb_tens A C) (onOb_tens B D) (onHom (D₁.tensMap f g)) =
      D₂.tensMap (onHom f) (onHom g)
  map_parMap : ∀ {A B C D} (f : D₁.Hom A B) (g : D₁.Hom C D),
    castHom D₂ (onOb_par A C) (onOb_par B D) (onHom (D₁.parMap f g)) =
      D₂.parMap (onHom f) (onHom g)
  map_assocT : ∀ A B C,
    castHom D₂
      (by rw [onOb_tens, onOb_tens])
      (by rw [onOb_tens, onOb_tens])
      (onHom (D₁.assocT A B C)) = D₂.assocT (onOb A) (onOb B) (onOb C)
  map_leftUnitT : ∀ A,
    castHom D₂ (by rw [onOb_tens, onOb_unitT]) rfl (onHom (D₁.leftUnitT A)) =
      D₂.leftUnitT (onOb A)
  map_rightUnitT : ∀ A,
    castHom D₂ (by rw [onOb_tens, onOb_unitT]) rfl (onHom (D₁.rightUnitT A)) =
      D₂.rightUnitT (onOb A)
  map_assocP : ∀ A B C,
    castHom D₂
      (by rw [onOb_par, onOb_par])
      (by rw [onOb_par, onOb_par])
      (onHom (D₁.assocP A B C)) = D₂.assocP (onOb A) (onOb B) (onOb C)
  map_leftUnitP : ∀ A,
    castHom D₂ (by rw [onOb_par, onOb_unitP]) rfl (onHom (D₁.leftUnitP A)) =
      D₂.leftUnitP (onOb A)
  map_rightUnitP : ∀ A,
    castHom D₂ (by rw [onOb_par, onOb_unitP]) rfl (onHom (D₁.rightUnitP A)) =
      D₂.rightUnitP (onOb A)
  map_distL : ∀ A B C,
    castHom D₂
      (by rw [onOb_tens, onOb_par])
      (by rw [onOb_par, onOb_tens])
      (onHom (D₁.distL A B C)) = D₂.distL (onOb A) (onOb B) (onOb C)
  map_distR : ∀ A B C,
    castHom D₂
      (by rw [onOb_tens, onOb_par])
      (by rw [onOb_par, onOb_tens])
      (onHom (D₁.distR A B C)) = D₂.distR (onOb A) (onOb B) (onOb C)

/-- Identity LDC functor. -/
def idLDCFunctor (D : LDC) : LDCFunctor D D where
  onOb := id
  onOb_tens _ _ := rfl
  onOb_unitT := rfl
  onOb_par _ _ := rfl
  onOb_unitP := rfl
  onHom f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_tensMap _ _ := rfl
  map_parMap _ _ := rfl
  map_assocT _ _ _ := rfl
  map_leftUnitT _ := rfl
  map_rightUnitT _ := rfl
  map_assocP _ _ _ := rfl
  map_leftUnitP _ := rfl
  map_rightUnitP _ := rfl
  map_distL _ _ _ := rfl
  map_distR _ _ _ := rfl

/-- Composition of LDC functors. -/
def compLDCFunctor {D₁ D₂ D₃ : LDC} (F : LDCFunctor D₁ D₂) (G : LDCFunctor D₂ D₃) :
    LDCFunctor D₁ D₃ where
  onOb X := G.onOb (F.onOb X)
  onOb_tens A B := by rw [F.onOb_tens, G.onOb_tens]
  onOb_unitT := by rw [F.onOb_unitT, G.onOb_unitT]
  onOb_par A B := by rw [F.onOb_par, G.onOb_par]
  onOb_unitP := by rw [F.onOb_unitP, G.onOb_unitP]
  onHom f := G.onHom (F.onHom f)
  map_id A := by rw [F.map_id, G.map_id]
  map_comp f g := by rw [F.map_comp, G.map_comp]
  map_tensMap {A B C D} f g := by
    have hcast : ∀ {X X' Y Y'} (hX : X = X') (hY : Y = Y') (k : D₂.Hom X Y),
        G.onHom (castHom D₂ hX hY k) =
          castHom D₃ (congrArg G.onOb hX) (congrArg G.onOb hY) (G.onHom k) :=
      fun hX hY k => by subst hX; subst hY; rfl
    have hcomp : ∀ {X₁ X₂ X₃ Y₁ Y₂ Y₃} (hX₁ : X₁ = X₂) (hX₂ : X₂ = X₃)
        (hY₁ : Y₁ = Y₂) (hY₂ : Y₂ = Y₃) (k : D₃.Hom X₁ Y₁),
        castHom D₃ hX₂ hY₂ (castHom D₃ hX₁ hY₁ k) =
          castHom D₃ (hX₁.trans hX₂) (hY₁.trans hY₂) k :=
      fun hX₁ hX₂ hY₁ hY₂ k => by subst hX₁; subst hX₂; subst hY₁; subst hY₂; rfl
    let h1 := F.onOb_tens A C
    let h2 := F.onOb_tens B D
    let h3 := G.onOb_tens (F.onOb A) (F.onOb C)
    let h4 := G.onOb_tens (F.onOb B) (F.onOb D)
    exact (hcomp (congrArg G.onOb h1) h3 (congrArg G.onOb h2) h4 _).symm.trans
      ((congrArg (castHom D₃ h3 h4) (hcast h1 h2 _).symm).trans
        ((congrArg (castHom D₃ h3 h4) (congrArg G.onHom (F.map_tensMap f g))).trans (G.map_tensMap (F.onHom f) (F.onHom g))))
  map_parMap {A B C D} f g := by
    have hcast : ∀ {X X' Y Y'} (hX : X = X') (hY : Y = Y') (k : D₂.Hom X Y),
        G.onHom (castHom D₂ hX hY k) =
          castHom D₃ (congrArg G.onOb hX) (congrArg G.onOb hY) (G.onHom k) :=
      fun hX hY k => by subst hX; subst hY; rfl
    have hcomp : ∀ {X₁ X₂ X₃ Y₁ Y₂ Y₃} (hX₁ : X₁ = X₂) (hX₂ : X₂ = X₃)
        (hY₁ : Y₁ = Y₂) (hY₂ : Y₂ = Y₃) (k : D₃.Hom X₁ Y₁),
        castHom D₃ hX₂ hY₂ (castHom D₃ hX₁ hY₁ k) =
          castHom D₃ (hX₁.trans hX₂) (hY₁.trans hY₂) k :=
      fun hX₁ hX₂ hY₁ hY₂ k => by subst hX₁; subst hX₂; subst hY₁; subst hY₂; rfl
    let h1 := F.onOb_par A C
    let h2 := F.onOb_par B D
    let h3 := G.onOb_par (F.onOb A) (F.onOb C)
    let h4 := G.onOb_par (F.onOb B) (F.onOb D)
    exact (hcomp (congrArg G.onOb h1) h3 (congrArg G.onOb h2) h4 _).symm.trans
      ((congrArg (castHom D₃ h3 h4) (hcast h1 h2 _).symm).trans
        ((congrArg (castHom D₃ h3 h4) (congrArg G.onHom (F.map_parMap f g))).trans (G.map_parMap (F.onHom f) (F.onHom g))))
  map_assocT A B C := by
    have hcast : ∀ {X X' Y Y'} (hX : X = X') (hY : Y = Y') (k : D₂.Hom X Y),
        G.onHom (castHom D₂ hX hY k) =
          castHom D₃ (congrArg G.onOb hX) (congrArg G.onOb hY) (G.onHom k) :=
      fun hX hY k => by subst hX; subst hY; rfl
    have hcomp : ∀ {X₁ X₂ X₃ Y₁ Y₂ Y₃} (hX₁ : X₁ = X₂) (hX₂ : X₂ = X₃)
        (hY₁ : Y₁ = Y₂) (hY₂ : Y₂ = Y₃) (k : D₃.Hom X₁ Y₁),
        castHom D₃ hX₂ hY₂ (castHom D₃ hX₁ hY₁ k) =
          castHom D₃ (hX₁.trans hX₂) (hY₁.trans hY₂) k :=
      fun hX₁ hX₂ hY₁ hY₂ k => by subst hX₁; subst hX₂; subst hY₁; subst hY₂; rfl
    let h1 := (F.onOb_tens (D₁.tens A B) C).trans (congrArg (fun x => D₂.tens x (F.onOb C)) (F.onOb_tens A B))
    let h2 := (F.onOb_tens A (D₁.tens B C)).trans (congrArg (D₂.tens (F.onOb A)) (F.onOb_tens B C))
    let h3 := (G.onOb_tens (D₂.tens (F.onOb A) (F.onOb B)) (F.onOb C)).trans (congrArg (fun x => D₃.tens x (G.onOb (F.onOb C))) (G.onOb_tens (F.onOb A) (F.onOb B)))
    let h4 := (G.onOb_tens (F.onOb A) (D₂.tens (F.onOb B) (F.onOb C))).trans (congrArg (D₃.tens (G.onOb (F.onOb A))) (G.onOb_tens (F.onOb B) (F.onOb C)))
    exact (hcomp (congrArg G.onOb h1) h3 (congrArg G.onOb h2) h4 _).symm.trans
      ((congrArg (castHom D₃ h3 h4) (hcast h1 h2 _).symm).trans
        ((congrArg (castHom D₃ h3 h4) (congrArg G.onHom (F.map_assocT A B C))).trans (G.map_assocT (F.onOb A) (F.onOb B) (F.onOb C))))
  map_leftUnitT A := by
    have hcast : ∀ {X X' Y Y'} (hX : X = X') (hY : Y = Y') (k : D₂.Hom X Y),
        G.onHom (castHom D₂ hX hY k) =
          castHom D₃ (congrArg G.onOb hX) (congrArg G.onOb hY) (G.onHom k) :=
      fun hX hY k => by subst hX; subst hY; rfl
    have hcomp : ∀ {X₁ X₂ X₃ Y₁ Y₂ Y₃} (hX₁ : X₁ = X₂) (hX₂ : X₂ = X₃)
        (hY₁ : Y₁ = Y₂) (hY₂ : Y₂ = Y₃) (k : D₃.Hom X₁ Y₁),
        castHom D₃ hX₂ hY₂ (castHom D₃ hX₁ hY₁ k) =
          castHom D₃ (hX₁.trans hX₂) (hY₁.trans hY₂) k :=
      fun hX₁ hX₂ hY₁ hY₂ k => by subst hX₁; subst hX₂; subst hY₁; subst hY₂; rfl
    let h1 := (F.onOb_tens D₁.unitT A).trans (congrArg (fun x => D₂.tens x (F.onOb A)) F.onOb_unitT)
    let h2 : F.onOb A = F.onOb A := rfl
    let h3 := (G.onOb_tens D₂.unitT (F.onOb A)).trans (congrArg (fun x => D₃.tens x (G.onOb (F.onOb A))) G.onOb_unitT)
    let h4 : G.onOb (F.onOb A) = G.onOb (F.onOb A) := rfl
    exact (hcomp (congrArg G.onOb h1) h3 (congrArg G.onOb h2) h4 _).symm.trans
      ((congrArg (castHom D₃ h3 h4) (hcast h1 h2 _).symm).trans
        ((congrArg (castHom D₃ h3 h4) (congrArg G.onHom (F.map_leftUnitT A))).trans (G.map_leftUnitT (F.onOb A))))
  map_rightUnitT A := by
    have hcast : ∀ {X X' Y Y'} (hX : X = X') (hY : Y = Y') (k : D₂.Hom X Y),
        G.onHom (castHom D₂ hX hY k) =
          castHom D₃ (congrArg G.onOb hX) (congrArg G.onOb hY) (G.onHom k) :=
      fun hX hY k => by subst hX; subst hY; rfl
    have hcomp : ∀ {X₁ X₂ X₃ Y₁ Y₂ Y₃} (hX₁ : X₁ = X₂) (hX₂ : X₂ = X₃)
        (hY₁ : Y₁ = Y₂) (hY₂ : Y₂ = Y₃) (k : D₃.Hom X₁ Y₁),
        castHom D₃ hX₂ hY₂ (castHom D₃ hX₁ hY₁ k) =
          castHom D₃ (hX₁.trans hX₂) (hY₁.trans hY₂) k :=
      fun hX₁ hX₂ hY₁ hY₂ k => by subst hX₁; subst hX₂; subst hY₁; subst hY₂; rfl
    let h1 := (F.onOb_tens A D₁.unitT).trans (congrArg (D₂.tens (F.onOb A)) F.onOb_unitT)
    let h2 : F.onOb A = F.onOb A := rfl
    let h3 := (G.onOb_tens (F.onOb A) D₂.unitT).trans (congrArg (D₃.tens (G.onOb (F.onOb A))) G.onOb_unitT)
    let h4 : G.onOb (F.onOb A) = G.onOb (F.onOb A) := rfl
    exact (hcomp (congrArg G.onOb h1) h3 (congrArg G.onOb h2) h4 _).symm.trans
      ((congrArg (castHom D₃ h3 h4) (hcast h1 h2 _).symm).trans
        ((congrArg (castHom D₃ h3 h4) (congrArg G.onHom (F.map_rightUnitT A))).trans (G.map_rightUnitT (F.onOb A))))
  map_assocP A B C := by
    have hcast : ∀ {X X' Y Y'} (hX : X = X') (hY : Y = Y') (k : D₂.Hom X Y),
        G.onHom (castHom D₂ hX hY k) =
          castHom D₃ (congrArg G.onOb hX) (congrArg G.onOb hY) (G.onHom k) :=
      fun hX hY k => by subst hX; subst hY; rfl
    have hcomp : ∀ {X₁ X₂ X₃ Y₁ Y₂ Y₃} (hX₁ : X₁ = X₂) (hX₂ : X₂ = X₃)
        (hY₁ : Y₁ = Y₂) (hY₂ : Y₂ = Y₃) (k : D₃.Hom X₁ Y₁),
        castHom D₃ hX₂ hY₂ (castHom D₃ hX₁ hY₁ k) =
          castHom D₃ (hX₁.trans hX₂) (hY₁.trans hY₂) k :=
      fun hX₁ hX₂ hY₁ hY₂ k => by subst hX₁; subst hX₂; subst hY₁; subst hY₂; rfl
    let h1 := (F.onOb_par (D₁.par A B) C).trans (congrArg (fun x => D₂.par x (F.onOb C)) (F.onOb_par A B))
    let h2 := (F.onOb_par A (D₁.par B C)).trans (congrArg (D₂.par (F.onOb A)) (F.onOb_par B C))
    let h3 := (G.onOb_par (D₂.par (F.onOb A) (F.onOb B)) (F.onOb C)).trans (congrArg (fun x => D₃.par x (G.onOb (F.onOb C))) (G.onOb_par (F.onOb A) (F.onOb B)))
    let h4 := (G.onOb_par (F.onOb A) (D₂.par (F.onOb B) (F.onOb C))).trans (congrArg (D₃.par (G.onOb (F.onOb A))) (G.onOb_par (F.onOb B) (F.onOb C)))
    exact (hcomp (congrArg G.onOb h1) h3 (congrArg G.onOb h2) h4 _).symm.trans
      ((congrArg (castHom D₃ h3 h4) (hcast h1 h2 _).symm).trans
        ((congrArg (castHom D₃ h3 h4) (congrArg G.onHom (F.map_assocP A B C))).trans (G.map_assocP (F.onOb A) (F.onOb B) (F.onOb C))))
  map_leftUnitP A := by
    have hcast : ∀ {X X' Y Y'} (hX : X = X') (hY : Y = Y') (k : D₂.Hom X Y),
        G.onHom (castHom D₂ hX hY k) =
          castHom D₃ (congrArg G.onOb hX) (congrArg G.onOb hY) (G.onHom k) :=
      fun hX hY k => by subst hX; subst hY; rfl
    have hcomp : ∀ {X₁ X₂ X₃ Y₁ Y₂ Y₃} (hX₁ : X₁ = X₂) (hX₂ : X₂ = X₃)
        (hY₁ : Y₁ = Y₂) (hY₂ : Y₂ = Y₃) (k : D₃.Hom X₁ Y₁),
        castHom D₃ hX₂ hY₂ (castHom D₃ hX₁ hY₁ k) =
          castHom D₃ (hX₁.trans hX₂) (hY₁.trans hY₂) k :=
      fun hX₁ hX₂ hY₁ hY₂ k => by subst hX₁; subst hX₂; subst hY₁; subst hY₂; rfl
    let h1 := (F.onOb_par D₁.unitP A).trans (congrArg (fun x => D₂.par x (F.onOb A)) F.onOb_unitP)
    let h2 : F.onOb A = F.onOb A := rfl
    let h3 := (G.onOb_par D₂.unitP (F.onOb A)).trans (congrArg (fun x => D₃.par x (G.onOb (F.onOb A))) G.onOb_unitP)
    let h4 : G.onOb (F.onOb A) = G.onOb (F.onOb A) := rfl
    exact (hcomp (congrArg G.onOb h1) h3 (congrArg G.onOb h2) h4 _).symm.trans
      ((congrArg (castHom D₃ h3 h4) (hcast h1 h2 _).symm).trans
        ((congrArg (castHom D₃ h3 h4) (congrArg G.onHom (F.map_leftUnitP A))).trans (G.map_leftUnitP (F.onOb A))))
  map_rightUnitP A := by
    have hcast : ∀ {X X' Y Y'} (hX : X = X') (hY : Y = Y') (k : D₂.Hom X Y),
        G.onHom (castHom D₂ hX hY k) =
          castHom D₃ (congrArg G.onOb hX) (congrArg G.onOb hY) (G.onHom k) :=
      fun hX hY k => by subst hX; subst hY; rfl
    have hcomp : ∀ {X₁ X₂ X₃ Y₁ Y₂ Y₃} (hX₁ : X₁ = X₂) (hX₂ : X₂ = X₃)
        (hY₁ : Y₁ = Y₂) (hY₂ : Y₂ = Y₃) (k : D₃.Hom X₁ Y₁),
        castHom D₃ hX₂ hY₂ (castHom D₃ hX₁ hY₁ k) =
          castHom D₃ (hX₁.trans hX₂) (hY₁.trans hY₂) k :=
      fun hX₁ hX₂ hY₁ hY₂ k => by subst hX₁; subst hX₂; subst hY₁; subst hY₂; rfl
    let h1 := (F.onOb_par A D₁.unitP).trans (congrArg (D₂.par (F.onOb A)) F.onOb_unitP)
    let h2 : F.onOb A = F.onOb A := rfl
    let h3 := (G.onOb_par (F.onOb A) D₂.unitP).trans (congrArg (D₃.par (G.onOb (F.onOb A))) G.onOb_unitP)
    let h4 : G.onOb (F.onOb A) = G.onOb (F.onOb A) := rfl
    exact (hcomp (congrArg G.onOb h1) h3 (congrArg G.onOb h2) h4 _).symm.trans
      ((congrArg (castHom D₃ h3 h4) (hcast h1 h2 _).symm).trans
        ((congrArg (castHom D₃ h3 h4) (congrArg G.onHom (F.map_rightUnitP A))).trans (G.map_rightUnitP (F.onOb A))))
  map_distL A B C := by
    have hcast : ∀ {X X' Y Y'} (hX : X = X') (hY : Y = Y') (k : D₂.Hom X Y),
        G.onHom (castHom D₂ hX hY k) =
          castHom D₃ (congrArg G.onOb hX) (congrArg G.onOb hY) (G.onHom k) :=
      fun hX hY k => by subst hX; subst hY; rfl
    have hcomp : ∀ {X₁ X₂ X₃ Y₁ Y₂ Y₃} (hX₁ : X₁ = X₂) (hX₂ : X₂ = X₃)
        (hY₁ : Y₁ = Y₂) (hY₂ : Y₂ = Y₃) (k : D₃.Hom X₁ Y₁),
        castHom D₃ hX₂ hY₂ (castHom D₃ hX₁ hY₁ k) =
          castHom D₃ (hX₁.trans hX₂) (hY₁.trans hY₂) k :=
      fun hX₁ hX₂ hY₁ hY₂ k => by subst hX₁; subst hX₂; subst hY₁; subst hY₂; rfl
    let h1 := (F.onOb_tens A (D₁.par B C)).trans (congrArg (D₂.tens (F.onOb A)) (F.onOb_par B C))
    let h2 := (F.onOb_par (D₁.tens A B) C).trans (congrArg (fun x => D₂.par x (F.onOb C)) (F.onOb_tens A B))
    let h3 := (G.onOb_tens (F.onOb A) (D₂.par (F.onOb B) (F.onOb C))).trans (congrArg (D₃.tens (G.onOb (F.onOb A))) (G.onOb_par (F.onOb B) (F.onOb C)))
    let h4 := (G.onOb_par (D₂.tens (F.onOb A) (F.onOb B)) (F.onOb C)).trans (congrArg (fun x => D₃.par x (G.onOb (F.onOb C))) (G.onOb_tens (F.onOb A) (F.onOb B)))
    exact (hcomp (congrArg G.onOb h1) h3 (congrArg G.onOb h2) h4 _).symm.trans
      ((congrArg (castHom D₃ h3 h4) (hcast h1 h2 _).symm).trans
        ((congrArg (castHom D₃ h3 h4) (congrArg G.onHom (F.map_distL A B C))).trans (G.map_distL (F.onOb A) (F.onOb B) (F.onOb C))))
  map_distR A B C := by
    have hcast : ∀ {X X' Y Y'} (hX : X = X') (hY : Y = Y') (k : D₂.Hom X Y),
        G.onHom (castHom D₂ hX hY k) =
          castHom D₃ (congrArg G.onOb hX) (congrArg G.onOb hY) (G.onHom k) :=
      fun hX hY k => by subst hX; subst hY; rfl
    have hcomp : ∀ {X₁ X₂ X₃ Y₁ Y₂ Y₃} (hX₁ : X₁ = X₂) (hX₂ : X₂ = X₃)
        (hY₁ : Y₁ = Y₂) (hY₂ : Y₂ = Y₃) (k : D₃.Hom X₁ Y₁),
        castHom D₃ hX₂ hY₂ (castHom D₃ hX₁ hY₁ k) =
          castHom D₃ (hX₁.trans hX₂) (hY₁.trans hY₂) k :=
      fun hX₁ hX₂ hY₁ hY₂ k => by subst hX₁; subst hX₂; subst hY₁; subst hY₂; rfl
    let h1 := (F.onOb_tens (D₁.par A B) C).trans (congrArg (fun x => D₂.tens x (F.onOb C)) (F.onOb_par A B))
    let h2 := (F.onOb_par A (D₁.tens B C)).trans (congrArg (D₂.par (F.onOb A)) (F.onOb_tens B C))
    let h3 := (G.onOb_tens (D₂.par (F.onOb A) (F.onOb B)) (F.onOb C)).trans (congrArg (fun x => D₃.tens x (G.onOb (F.onOb C))) (G.onOb_par (F.onOb A) (F.onOb B)))
    let h4 := (G.onOb_par (F.onOb A) (D₂.tens (F.onOb B) (F.onOb C))).trans (congrArg (D₃.par (G.onOb (F.onOb A))) (G.onOb_tens (F.onOb B) (F.onOb C)))
    exact (hcomp (congrArg G.onOb h1) h3 (congrArg G.onOb h2) h4 _).symm.trans
      ((congrArg (castHom D₃ h3 h4) (hcast h1 h2 _).symm).trans
        ((congrArg (castHom D₃ h3 h4) (congrArg G.onHom (F.map_distR A B C))).trans (G.map_distR (F.onOb A) (F.onOb B) (F.onOb C))))

/-- Strict isomorphism between linearly distributive categories. -/
structure LDCIso (D₁ D₂ : LDC) where
  toFun : LDCFunctor D₁ D₂
  invFun : LDCFunctor D₂ D₁
  left_inv : compLDCFunctor toFun invFun = idLDCFunctor D₁
  right_inv : compLDCFunctor invFun toFun = idLDCFunctor D₂

/-- Planar two-tensor polycategory (Cockett-Seely, Definition 1.3). -/
structure TwoTensorPolyCat where
  Ob : Type
  Poly : List Ob → List Ob → Type
  id : ∀ A, Poly [A] [A]
  cutL : ∀ {Γ Δ₂ S₁ X Psi},
    Poly Γ (X :: Δ₂) → Poly (S₁ ++ [X]) Psi → Poly (S₁ ++ Γ) (Psi ++ Δ₂)
  cutR : ∀ {Γ Δ₁ X S₂ Psi},
    Poly Γ (Δ₁ ++ [X]) → Poly (X :: S₂) Psi → Poly (Γ ++ S₂) (Δ₁ ++ Psi)
  cutSingleOut : ∀ {Γ S₁ X S₂ Psi},
    Poly Γ [X] → Poly (S₁ ++ [X] ++ S₂) Psi → Poly (S₁ ++ Γ ++ S₂) Psi
  cutSingleIn : ∀ {Γ Δ₁ X Δ₂ Psi},
    Poly Γ (Δ₁ ++ [X] ++ Δ₂) → Poly [X] Psi → Poly Γ (Δ₁ ++ Psi ++ Δ₂)
  -- Unit laws for cuts
  cutSingleOut_id_left : ∀ {S₁ X S₂ Psi} (g : Poly (S₁ ++ [X] ++ S₂) Psi),
    cutSingleOut (id X) g = g
  cutSingleOut_id_right : ∀ {Γ X} (f : Poly Γ [X]),
    cutSingleOut (S₁ := []) (S₂ := []) f (id X) =
      (by simp only [List.nil_append, List.append_nil]; exact f)
  cutSingleIn_id_right : ∀ {Γ Δ₁ X Δ₂} (f : Poly Γ (Δ₁ ++ [X] ++ Δ₂)),
    cutSingleIn f (id X) = f
  cutSingleIn_id_left : ∀ {X Psi} (g : Poly [X] Psi),
    cutSingleIn (Δ₁ := []) (Δ₂ := []) (id X) g =
      (by simp only [List.nil_append, List.append_nil]; exact g)
  cutL_id_left : ∀ {S₁ X Psi} (g : Poly (S₁ ++ [X]) Psi),
    cutL (Δ₂ := []) (id X) g =
      (by simp only [List.append_nil]; exact g)
  cutL_id_right : ∀ {Γ Δ₂ X} (f : Poly Γ (X :: Δ₂)),
    cutL (S₁ := []) f (id X) = f
  cutR_id_left : ∀ {X S₂ Psi} (g : Poly (X :: S₂) Psi),
    cutR (Δ₁ := []) (id X) g = g
  cutR_id_right : ∀ {Γ Δ₁ X} (f : Poly Γ (Δ₁ ++ [X])),
    cutR (S₂ := []) f (id X) =
      (by simp only [List.append_nil]; exact f)
  -- Associativity of single-output / single-input cuts (sequential & parallel)
  cutSingleOut_assoc_seq : ∀ {Γ S₁ X S₂ Y Θ₁ Θ₂ Psi}
    (f : Poly Γ [X]) (g : Poly (S₁ ++ [X] ++ S₂) [Y]) (h : Poly (Θ₁ ++ [Y] ++ Θ₂) Psi),
    cutSingleOut (cutSingleOut f g) h =
      (by
        have _t := cutSingleOut (S₁ := Θ₁ ++ S₁) (S₂ := S₂ ++ Θ₂) f
          (by have _u := cutSingleOut g h; simp only [List.append_assoc] at _u ⊢; exact _u)
        simp only [List.append_assoc] at _t ⊢; exact _t)
  cutSingleOut_assoc_par : ∀ {Γ₁ Γ₂ S₁ X S₂ Y S₃ Psi}
    (f : Poly Γ₁ [X]) (g : Poly Γ₂ [Y]) (h : Poly (S₁ ++ [X] ++ S₂ ++ [Y] ++ S₃) Psi),
    cutSingleOut (S₁ := S₁ ++ Γ₁ ++ S₂) (S₂ := S₃) g
      (by
        have _t := cutSingleOut (S₁ := S₁) (S₂ := S₂ ++ [Y] ++ S₃) f
          (by have _u := h; simp only [List.append_assoc] at _u ⊢; exact _u)
        simp only [List.append_assoc] at _t ⊢; exact _t) =
      (by
        have _t := cutSingleOut (S₁ := S₁) (S₂ := S₂ ++ Γ₂ ++ S₃) f
          (by
            have _u := cutSingleOut (S₁ := S₁ ++ [X] ++ S₂) (S₂ := S₃) g h
            simp only [List.append_assoc] at _u ⊢; exact _u)
        simp only [List.append_assoc] at _t ⊢; exact _t)
  cutSingleIn_assoc_seq : ∀ {Γ Δ₁ X Δ₂ Y Θ₁ Θ₂ Psi}
    (f : Poly Γ (Δ₁ ++ [X] ++ Δ₂)) (g : Poly [X] (Θ₁ ++ [Y] ++ Θ₂)) (h : Poly [Y] Psi),
    cutSingleIn (Δ₁ := Δ₁ ++ Θ₁) (Δ₂ := Θ₂ ++ Δ₂)
      (by have _t := cutSingleIn f g; simp only [List.append_assoc] at _t ⊢; exact _t) h =
      (by
        have _t := cutSingleIn f (cutSingleIn (Δ₁ := Θ₁) (Δ₂ := Θ₂) g h)
        simp only [List.append_assoc] at _t ⊢; exact _t)
  cutSingleIn_assoc_par : ∀ {Γ Δ₁ X Δ₂ Y Δ₃ Psi₁ Psi₂}
    (f : Poly Γ (Δ₁ ++ [X] ++ Δ₂ ++ [Y] ++ Δ₃)) (g : Poly [X] Psi₁) (h : Poly [Y] Psi₂),
    cutSingleIn (Δ₁ := Δ₁ ++ Psi₁ ++ Δ₂) (Δ₂ := Δ₃)
      (by
        have _t := cutSingleIn (Δ₁ := Δ₁) (Δ₂ := Δ₂ ++ [Y] ++ Δ₃)
          (by have _u := f; simp only [List.append_assoc] at _u ⊢; exact _u) g
        simp only [List.append_assoc] at _t ⊢; exact _t) h =
      (by
        have _t := cutSingleIn (Δ₁ := Δ₁) (Δ₂ := Δ₂ ++ Psi₂ ++ Δ₃)
          (by
            have _u := cutSingleIn (Δ₁ := Δ₁ ++ [X] ++ Δ₂) (Δ₂ := Δ₃) f h
            simp only [List.append_assoc] at _u ⊢; exact _u) g
        simp only [List.append_assoc] at _t ⊢; exact _t)
  cutSingleOut_cutSingleIn : ∀ {Γ S₁ X S₂ Δ₁ Y Δ₂ Psi}
    (f : Poly Γ [X]) (g : Poly (S₁ ++ [X] ++ S₂) (Δ₁ ++ [Y] ++ Δ₂)) (h : Poly [Y] Psi),
    cutSingleIn (cutSingleOut f g) h = cutSingleOut f (cutSingleIn g h)
  -- Two-tensor operations and representability morphisms
  tens : Ob → Ob → Ob
  unitT : Ob
  par : Ob → Ob → Ob
  unitP : Ob
  m : ∀ A B, Poly [A, B] [tens A B]
  packTens : ∀ {A B Γ₁ Γ₂ Δ}, Poly (Γ₁ ++ [A, B] ++ Γ₂) Δ → Poly (Γ₁ ++ [tens A B] ++ Γ₂) Δ
  uT : Poly [] [unitT]
  insertUnitT : ∀ {Γ₁ Γ₂ Δ}, Poly (Γ₁ ++ Γ₂) Δ → Poly (Γ₁ ++ [unitT] ++ Γ₂) Δ
  w : ∀ A B, Poly [par A B] [A, B]
  packPar : ∀ {A B Γ Δ₁ Δ₂}, Poly Γ (Δ₁ ++ [A, B] ++ Δ₂) → Poly Γ (Δ₁ ++ [par A B] ++ Δ₂)
  uP : Poly [unitP] []
  insertUnitP : ∀ {Γ Δ₁ Δ₂}, Poly Γ (Δ₁ ++ Δ₂) → Poly Γ (Δ₁ ++ [unitP] ++ Δ₂)
  -- Representability bijections
  m_packTens_cancel : ∀ {A B Γ₁ Γ₂ Δ} (f : Poly (Γ₁ ++ [A, B] ++ Γ₂) Δ),
    cutSingleOut (m A B) (packTens f) = f
  packTens_m_cancel : ∀ {A B Γ₁ Γ₂ Δ} (g : Poly (Γ₁ ++ [tens A B] ++ Γ₂) Δ),
    packTens (cutSingleOut (m A B) g) = g
  uT_insertUnitT_cancel : ∀ {Γ₁ Γ₂ Δ} (f : Poly (Γ₁ ++ Γ₂) Δ),
    cutSingleOut uT (insertUnitT f) = (by simp only [List.append_nil]; exact f)
  insertUnitT_uT_cancel : ∀ {Γ₁ Γ₂ Δ} (g : Poly (Γ₁ ++ [unitT] ++ Γ₂) Δ),
    insertUnitT (by have _t := cutSingleOut uT g; simp only [List.append_nil] at _t ⊢; exact _t) = g
  w_packPar_cancel : ∀ {A B Γ Δ₁ Δ₂} (f : Poly Γ (Δ₁ ++ [A, B] ++ Δ₂)),
    cutSingleIn (packPar f) (w A B) = f
  packPar_w_cancel : ∀ {A B Γ Δ₁ Δ₂} (g : Poly Γ (Δ₁ ++ [par A B] ++ Δ₂)),
    packPar (cutSingleIn g (w A B)) = g
  uP_insertUnitP_cancel : ∀ {Γ Δ₁ Δ₂} (f : Poly Γ (Δ₁ ++ Δ₂)),
    cutSingleIn (insertUnitP f) uP = (by simp only [List.append_nil]; exact f)
  insertUnitP_uP_cancel : ∀ {Γ Δ₁ Δ₂} (g : Poly Γ (Δ₁ ++ [unitP] ++ Δ₂)),
    insertUnitP (by have _t := cutSingleIn g uP; simp only [List.append_nil] at _t ⊢; exact _t) = g
  -- Mixed cut associativity for LDC coherence
  cutL_cutSingleOut_left : ∀ {Γ Δ₂ S₁ X S₁' Y Psi}
    (f : Poly Γ [X]) (g : Poly (S₁ ++ [X]) (Y :: Δ₂)) (h : Poly (S₁' ++ [Y]) Psi),
    cutL (Δ₂ := Δ₂) (X := Y) (S₁ := S₁')
      (by
        have _u := cutSingleOut (S₁ := S₁) (S₂ := []) f (by simp only [List.append_nil]; exact g)
        simp only [List.append_nil] at _u ⊢; exact _u) h =
      (by
        have _t := cutSingleOut (S₁ := S₁' ++ S₁) (S₂ := []) f
          (by simp only [List.append_assoc, List.append_nil]; exact cutL g h)
        simp only [List.append_assoc, List.append_nil] at _t ⊢; exact _t)
  cutL_cutSingleIn_right : ∀ {Γ Δ₂ S₁ X Y Psi₁}
    (f : Poly Γ (X :: Δ₂)) (g : Poly (S₁ ++ [X]) [Y]) (h : Poly [Y] Psi₁),
    cutL f (by
        have _u := cutSingleOut (S₁ := []) (S₂ := []) g h
        simp only [List.nil_append, List.append_nil] at _u ⊢; exact _u) =
      (by
        have _t := cutSingleIn (Δ₁ := []) (Δ₂ := Δ₂) (cutL f g) h
        simp only [List.nil_append] at _t ⊢; exact _t)
  cutR_cutSingleOut_left : ∀ {Γ Δ₁ X Y S₂' Psi}
    (f : Poly Γ [X]) (g : Poly [X] (Δ₁ ++ [Y])) (h : Poly (Y :: S₂') Psi),
    cutR (by
        have _u := cutSingleOut (S₁ := []) (S₂ := []) f g
        simp only [List.nil_append, List.append_nil] at _u ⊢; exact _u) h =
      (by
        have _t := cutSingleOut (S₁ := []) (S₂ := S₂') f (cutR g h)
        simp only [List.nil_append] at _t ⊢; exact _t)
  cutR_cutSingleIn_right : ∀ {Γ Δ₁ X S₂ Y Psi}
    (f : Poly Γ (Δ₁ ++ [X])) (g : Poly (X :: S₂) [Y]) (h : Poly [Y] Psi),
    cutR f (by
        have _u := cutSingleOut (S₁ := []) (S₂ := []) g h
        simp only [List.nil_append, List.append_nil] at _u ⊢; exact _u) =
      (by
        have _t := cutSingleIn (Δ₁ := Δ₁) (Δ₂ := []) (by simp only [List.append_nil]; exact cutR (Psi := [Y]) f g) h
        simp only [List.append_nil] at _t ⊢; exact _t)
  cutL_assoc : ∀ {Γ Δ₂ S₁ X Δ₂' Y S₁' Psi}
    (f : Poly Γ (X :: Δ₂)) (g : Poly (S₁ ++ [X]) (Y :: Δ₂')) (h : Poly (S₁' ++ [Y]) Psi),
    cutL (cutL f g) h =
      (by
        have _t := cutL (S₁ := S₁' ++ S₁) f (List.append_assoc S₁' S₁ [X] ▸ cutL g h)
        simp only [List.append_assoc] at _t; exact _t)
  cutR_assoc : ∀ {Γ Δ₁ X S₂ Δ₁' Y S₂' Psi}
    (f : Poly Γ (Δ₁ ++ [X])) (g : Poly (X :: S₂) (Δ₁' ++ [Y])) (h : Poly (Y :: S₂') Psi),
    cutR (Δ₁ := Δ₁ ++ Δ₁') (List.append_assoc Δ₁ Δ₁' [Y] ▸ cutR f g) h =
      (by
        have _t := cutR f (cutR g h)
        simp only [List.append_assoc]; exact _t)
  cutL_cutR_par : ∀ {Γ₁ Δ₁ X Γ₂ Y Δ₂ S Psi}
    (f : Poly Γ₁ (Δ₁ ++ [X])) (g : Poly Γ₂ (Y :: Δ₂)) (h : Poly (X :: S ++ [Y]) Psi),
    cutL g ((List.append_assoc Γ₁ S [Y]).symm ▸ cutR f h) =
      (by
        have _t := cutR f (cutL g h)
        simp only [List.append_assoc] at _t ⊢; exact _t)
  cutL_cutR_seq : ∀ {Γ X Δ Y S₁ Psi₁ S₂ Psi₂}
    (f : Poly Γ (X :: Δ ++ [Y])) (g : Poly (S₁ ++ [X]) Psi₁) (h : Poly (Y :: S₂) Psi₂),
    cutR ((List.append_assoc Psi₁ Δ [Y]).symm ▸ cutL f g) h =
      (by
        have _t := cutL (cutR f h) g
        simp only [List.append_assoc] at _t ⊢; exact _t)

/-- Directed graph (category presentation). -/
structure Polygraph where
  Ob : Type
  Edge : Ob → Ob → Type

/-- Object formulas freely generated by a polygraph. -/
inductive PNetOb (C : Polygraph) : Type where
  | atom : C.Ob → PNetOb C
  | tens : PNetOb C → PNetOb C → PNetOb C
  | unitT : PNetOb C
  | par : PNetOb C → PNetOb C → PNetOb C
  | unitP : PNetOb C

/-- Interpretation of `PNetOb C` in any `LDC` `D` from a map `F₀ : C.Ob → D.Ob`. -/
def evalPNetOb (D : LDC) {C : Polygraph} (F₀ : C.Ob → D.Ob) : PNetOb C → D.Ob
  | .atom a => F₀ a
  | .tens A B => D.tens (evalPNetOb D F₀ A) (evalPNetOb D F₀ B)
  | .unitT => D.unitT
  | .par A B => D.par (evalPNetOb D F₀ A) (evalPNetOb D F₀ B)
  | .unitP => D.unitP

/-- Free two-tensor planar polycategory terms generated by `C`. -/
inductive PNetTerm (C : Polygraph) : List (PNetOb C) → List (PNetOb C) → Type where
  | edge : ∀ {a b}, C.Edge a b → PNetTerm C [.atom a] [.atom b]
  | id : ∀ A, PNetTerm C [A] [A]
  | cutL : ∀ {Γ Δ₂ S₁ X Psi},
      PNetTerm C Γ (X :: Δ₂) → PNetTerm C (S₁ ++ [X]) Psi → PNetTerm C (S₁ ++ Γ) (Psi ++ Δ₂)
  | cutR : ∀ {Γ Δ₁ X S₂ Psi},
      PNetTerm C Γ (Δ₁ ++ [X]) → PNetTerm C (X :: S₂) Psi → PNetTerm C (Γ ++ S₂) (Δ₁ ++ Psi)
  | cutSingleOut : ∀ {Γ S₁ X S₂ Psi},
      PNetTerm C Γ [X] → PNetTerm C (S₁ ++ [X] ++ S₂) Psi → PNetTerm C (S₁ ++ Γ ++ S₂) Psi
  | cutSingleIn : ∀ {Γ Δ₁ X Δ₂ Psi},
      PNetTerm C Γ (Δ₁ ++ [X] ++ Δ₂) → PNetTerm C [X] Psi → PNetTerm C Γ (Δ₁ ++ Psi ++ Δ₂)
  | m : ∀ A B, PNetTerm C [A, B] [.tens A B]
  | packTens : ∀ {A B Γ₁ Γ₂ Δ},
      PNetTerm C (Γ₁ ++ [A, B] ++ Γ₂) Δ → PNetTerm C (Γ₁ ++ [.tens A B] ++ Γ₂) Δ
  | uT : PNetTerm C [] [.unitT]
  | insertUnitT : ∀ {Γ₁ Γ₂ Δ}, PNetTerm C (Γ₁ ++ Γ₂) Δ → PNetTerm C (Γ₁ ++ [.unitT] ++ Γ₂) Δ
  | w : ∀ A B, PNetTerm C [.par A B] [A, B]
  | packPar : ∀ {A B Γ Δ₁ Δ₂},
      PNetTerm C Γ (Δ₁ ++ [A, B] ++ Δ₂) → PNetTerm C Γ (Δ₁ ++ [.par A B] ++ Δ₂)
  | uP : PNetTerm C [.unitP] []
  | insertUnitP : ∀ {Γ Δ₁ Δ₂}, PNetTerm C Γ (Δ₁ ++ Δ₂) → PNetTerm C Γ (Δ₁ ++ [.unitP] ++ Δ₂)

/-- Congruence relation on `PNetTerm C` imposing the two-tensor planar polycategory axioms and equations `E`. -/
inductive PNetEq (C : Polygraph)
    (E : ∀ {A B : PNetOb C}, PNetTerm C [A] [B] → PNetTerm C [A] [B] → Prop) :
    ∀ {Γ Δ : List (PNetOb C)}, PNetTerm C Γ Δ → PNetTerm C Γ Δ → Prop where
  | user : ∀ {A B} {t₁ t₂ : PNetTerm C [A] [B]}, E t₁ t₂ → PNetEq C E t₁ t₂
  | refl : ∀ {Γ Δ} (t : PNetTerm C Γ Δ), PNetEq C E t t
  | symm : ∀ {Γ Δ} {t₁ t₂ : PNetTerm C Γ Δ}, PNetEq C E t₁ t₂ → PNetEq C E t₂ t₁
  | trans : ∀ {Γ Δ} {t₁ t₂ t₃ : PNetTerm C Γ Δ},
      PNetEq C E t₁ t₂ → PNetEq C E t₂ t₃ → PNetEq C E t₁ t₃
  | cong_cutL : ∀ {Γ Δ₂ S₁ X Psi} {f₁ f₂ : PNetTerm C Γ (X :: Δ₂)}
      {g₁ g₂ : PNetTerm C (S₁ ++ [X]) Psi},
      PNetEq C E f₁ f₂ → PNetEq C E g₁ g₂ →
      PNetEq C E (.cutL f₁ g₁) (.cutL f₂ g₂)
  | cong_cutR : ∀ {Γ Δ₁ X S₂ Psi} {f₁ f₂ : PNetTerm C Γ (Δ₁ ++ [X])}
      {g₁ g₂ : PNetTerm C (X :: S₂) Psi},
      PNetEq C E f₁ f₂ → PNetEq C E g₁ g₂ →
      PNetEq C E (.cutR f₁ g₁) (.cutR f₂ g₂)
  | cong_cutSingleOut : ∀ {Γ S₁ X S₂ Psi} {f₁ f₂ : PNetTerm C Γ [X]}
      {g₁ g₂ : PNetTerm C (S₁ ++ [X] ++ S₂) Psi},
      PNetEq C E f₁ f₂ → PNetEq C E g₁ g₂ →
      PNetEq C E (.cutSingleOut f₁ g₁) (.cutSingleOut f₂ g₂)
  | cong_cutSingleIn : ∀ {Γ Δ₁ X Δ₂ Psi} {f₁ f₂ : PNetTerm C Γ (Δ₁ ++ [X] ++ Δ₂)}
      {g₁ g₂ : PNetTerm C [X] Psi},
      PNetEq C E f₁ f₂ → PNetEq C E g₁ g₂ →
      PNetEq C E (.cutSingleIn f₁ g₁) (.cutSingleIn f₂ g₂)
  | cutSingleOut_id_left : ∀ {S₁ X S₂ Psi} (g : PNetTerm C (S₁ ++ [X] ++ S₂) Psi),
      PNetEq C E (.cutSingleOut (.id X) g) g
  | cutSingleOut_id_right : ∀ {Γ X} (f : PNetTerm C Γ [X]),
      PNetEq C E (.cutSingleOut (S₁ := []) (S₂ := []) f (.id X))
        (by simp only [List.nil_append, List.append_nil]; exact f)
  | cutSingleIn_id_right : ∀ {Γ Δ₁ X Δ₂} (f : PNetTerm C Γ (Δ₁ ++ [X] ++ Δ₂)),
      PNetEq C E (.cutSingleIn f (.id X)) f
  | cutSingleIn_id_left : ∀ {X Psi} (g : PNetTerm C [X] Psi),
      PNetEq C E (.cutSingleIn (Δ₁ := []) (Δ₂ := []) (.id X) g)
        (by simp only [List.nil_append, List.append_nil]; exact g)
  | cutL_id_left : ∀ {S₁ X Psi} (g : PNetTerm C (S₁ ++ [X]) Psi),
      PNetEq C E (.cutL (Δ₂ := []) (.id X) g)
        (by simp only [List.append_nil]; exact g)
  | cutL_id_right : ∀ {Γ Δ₂ X} (f : PNetTerm C Γ (X :: Δ₂)),
      PNetEq C E (.cutL (S₁ := []) f (.id X)) f
  | cutR_id_left : ∀ {X S₂ Psi} (g : PNetTerm C (X :: S₂) Psi),
      PNetEq C E (.cutR (Δ₁ := []) (.id X) g) g
  | cutR_id_right : ∀ {Γ Δ₁ X} (f : PNetTerm C Γ (Δ₁ ++ [X])),
      PNetEq C E (.cutR (S₂ := []) f (.id X))
        (by simp only [List.append_nil]; exact f)
  | cutSingleOut_assoc_seq : ∀ {Γ S₁ X S₂ Y Θ₁ Θ₂ Psi}
      (f : PNetTerm C Γ [X]) (g : PNetTerm C (S₁ ++ [X] ++ S₂) [Y])
      (h : PNetTerm C (Θ₁ ++ [Y] ++ Θ₂) Psi),
      PNetEq C E (.cutSingleOut (.cutSingleOut f g) h)
        (by
          have _t := PNetTerm.cutSingleOut (S₁ := Θ₁ ++ S₁) (S₂ := S₂ ++ Θ₂) f
            (by have _u := PNetTerm.cutSingleOut g h; simp only [List.append_assoc] at _u ⊢; exact _u)
          simp only [List.append_assoc] at _t ⊢; exact _t)
  | cutSingleOut_assoc_par : ∀ {Γ₁ Γ₂ S₁ X S₂ Y S₃ Psi}
      (f : PNetTerm C Γ₁ [X]) (g : PNetTerm C Γ₂ [Y])
      (h : PNetTerm C (S₁ ++ [X] ++ S₂ ++ [Y] ++ S₃) Psi),
      PNetEq C E
        (.cutSingleOut (S₁ := S₁ ++ Γ₁ ++ S₂) (S₂ := S₃) g
          (by
            have _t := PNetTerm.cutSingleOut (S₁ := S₁) (S₂ := S₂ ++ [Y] ++ S₃) f
              (by have _u := h; simp only [List.append_assoc] at _u ⊢; exact _u)
            simp only [List.append_assoc] at _t ⊢; exact _t))
        (by
          have _t := PNetTerm.cutSingleOut (S₁ := S₁) (S₂ := S₂ ++ Γ₂ ++ S₃) f
            (by
              have _u := PNetTerm.cutSingleOut (S₁ := S₁ ++ [X] ++ S₂) (S₂ := S₃) g h
              simp only [List.append_assoc] at _u ⊢; exact _u)
          simp only [List.append_assoc] at _t ⊢; exact _t)
  | cutSingleIn_assoc_seq : ∀ {Γ Δ₁ X Δ₂ Y Θ₁ Θ₂ Psi}
      (f : PNetTerm C Γ (Δ₁ ++ [X] ++ Δ₂)) (g : PNetTerm C [X] (Θ₁ ++ [Y] ++ Θ₂))
      (h : PNetTerm C [Y] Psi),
      PNetEq C E (.cutSingleIn (Δ₁ := Δ₁ ++ Θ₁) (Δ₂ := Θ₂ ++ Δ₂)
        (by have _t := PNetTerm.cutSingleIn f g; simp only [List.append_assoc] at _t ⊢; exact _t) h)
        (by
          have _t := PNetTerm.cutSingleIn f (.cutSingleIn (Δ₁ := Θ₁) (Δ₂ := Θ₂) g h)
          simp only [List.append_assoc] at _t ⊢; exact _t)
  | cutSingleIn_assoc_par : ∀ {Γ Δ₁ X Δ₂ Y Δ₃ Psi₁ Psi₂}
      (f : PNetTerm C Γ (Δ₁ ++ [X] ++ Δ₂ ++ [Y] ++ Δ₃))
      (g : PNetTerm C [X] Psi₁) (h : PNetTerm C [Y] Psi₂),
      PNetEq C E
        (.cutSingleIn (Δ₁ := Δ₁ ++ Psi₁ ++ Δ₂) (Δ₂ := Δ₃)
          (by
            have _t := PNetTerm.cutSingleIn (Δ₁ := Δ₁) (Δ₂ := Δ₂ ++ [Y] ++ Δ₃)
              (by have _u := f; simp only [List.append_assoc] at _u ⊢; exact _u) g
            simp only [List.append_assoc] at _t ⊢; exact _t) h)
        (by
          have _t := PNetTerm.cutSingleIn (Δ₁ := Δ₁) (Δ₂ := Δ₂ ++ Psi₂ ++ Δ₃)
            (by
              have _u := PNetTerm.cutSingleIn (Δ₁ := Δ₁ ++ [X] ++ Δ₂) (Δ₂ := Δ₃) f h
              simp only [List.append_assoc] at _u ⊢; exact _u) g
          simp only [List.append_assoc] at _t ⊢; exact _t)
  | cutSingleOut_cutSingleIn : ∀ {Γ S₁ X S₂ Δ₁ Y Δ₂ Psi}
      (f : PNetTerm C Γ [X]) (g : PNetTerm C (S₁ ++ [X] ++ S₂) (Δ₁ ++ [Y] ++ Δ₂))
      (h : PNetTerm C [Y] Psi),
      PNetEq C E (.cutSingleIn (.cutSingleOut f g) h) (.cutSingleOut f (.cutSingleIn g h))
  | cong_packTens : ∀ {A B Γ₁ Γ₂ Δ} {f₁ f₂ : PNetTerm C (Γ₁ ++ [A, B] ++ Γ₂) Δ},
      PNetEq C E f₁ f₂ → PNetEq C E (.packTens f₁) (.packTens f₂)
  | cong_packPar : ∀ {A B Γ Δ₁ Δ₂} {f₁ f₂ : PNetTerm C Γ (Δ₁ ++ [A, B] ++ Δ₂)},
      PNetEq C E f₁ f₂ → PNetEq C E (.packPar f₁) (.packPar f₂)
  | m_packTens_cancel : ∀ {A B Γ₁ Γ₂ Δ} (f : PNetTerm C (Γ₁ ++ [A, B] ++ Γ₂) Δ),
      PNetEq C E (.cutSingleOut (.m A B) (.packTens f)) f
  | packTens_m_cancel : ∀ {A B Γ₁ Γ₂ Δ} (g : PNetTerm C (Γ₁ ++ [.tens A B] ++ Γ₂) Δ),
      PNetEq C E (.packTens (.cutSingleOut (.m A B) g)) g
  | cong_insertUnitT : ∀ {Γ₁ Γ₂ Δ} {f₁ f₂ : PNetTerm C (Γ₁ ++ Γ₂) Δ},
      PNetEq C E f₁ f₂ → PNetEq C E (.insertUnitT f₁) (.insertUnitT f₂)
  | cong_insertUnitP : ∀ {Γ Δ₁ Δ₂} {f₁ f₂ : PNetTerm C Γ (Δ₁ ++ Δ₂)},
      PNetEq C E f₁ f₂ → PNetEq C E (.insertUnitP f₁) (.insertUnitP f₂)
  | uT_insertUnitT_cancel : ∀ {Γ₁ Γ₂ Δ} (f : PNetTerm C (Γ₁ ++ Γ₂) Δ),
      PNetEq C E (.cutSingleOut .uT (.insertUnitT f)) (by simp only [List.append_nil]; exact f)
  | insertUnitT_uT_cancel : ∀ {Γ₁ Γ₂ Δ} (g : PNetTerm C (Γ₁ ++ [.unitT] ++ Γ₂) Δ),
      PNetEq C E (.insertUnitT (by have _t := PNetTerm.cutSingleOut .uT g; simp only [List.append_nil] at _t ⊢; exact _t)) g
  | w_packPar_cancel : ∀ {A B Γ Δ₁ Δ₂} (f : PNetTerm C Γ (Δ₁ ++ [A, B] ++ Δ₂)),
      PNetEq C E (.cutSingleIn (.packPar f) (.w A B)) f
  | packPar_w_cancel : ∀ {A B Γ Δ₁ Δ₂} (g : PNetTerm C Γ (Δ₁ ++ [.par A B] ++ Δ₂)),
      PNetEq C E (.packPar (.cutSingleIn g (.w A B))) g
  | uP_insertUnitP_cancel : ∀ {Γ Δ₁ Δ₂} (f : PNetTerm C Γ (Δ₁ ++ Δ₂)),
      PNetEq C E (.cutSingleIn (.insertUnitP f) .uP) (by simp only [List.append_nil]; exact f)
  | insertUnitP_uP_cancel : ∀ {Γ Δ₁ Δ₂} (g : PNetTerm C Γ (Δ₁ ++ [.unitP] ++ Δ₂)),
      PNetEq C E (.insertUnitP (by have _t := PNetTerm.cutSingleIn g .uP; simp only [List.append_nil] at _t ⊢; exact _t)) g
  | cutL_cutSingleOut_left : ∀ {Γ Δ₂ S₁ X S₁' Y Psi}
      (f : PNetTerm C Γ [X]) (g : PNetTerm C (S₁ ++ [X]) (Y :: Δ₂)) (h : PNetTerm C (S₁' ++ [Y]) Psi),
      PNetEq C E (.cutL (Δ₂ := Δ₂) (X := Y) (S₁ := S₁')
        (by
          have _u := PNetTerm.cutSingleOut (S₁ := S₁) (S₂ := []) f (by simp only [List.append_nil]; exact g)
          simp only [List.append_nil] at _u ⊢; exact _u) h)
        (by
          have _t := PNetTerm.cutSingleOut (S₁ := S₁' ++ S₁) (S₂ := []) f
            (by simp only [List.append_assoc, List.append_nil]; exact PNetTerm.cutL g h)
          simp only [List.append_assoc, List.append_nil] at _t ⊢; exact _t)
  | cutL_cutSingleIn_right : ∀ {Γ Δ₂ S₁ X Y Psi₁}
      (f : PNetTerm C Γ (X :: Δ₂)) (g : PNetTerm C (S₁ ++ [X]) [Y]) (h : PNetTerm C [Y] Psi₁),
      PNetEq C E (.cutL f (by
          have _u := PNetTerm.cutSingleOut (S₁ := []) (S₂ := []) g h
          simp only [List.nil_append, List.append_nil] at _u ⊢; exact _u))
        (by
          have _t := PNetTerm.cutSingleIn (Δ₁ := []) (Δ₂ := Δ₂) (.cutL f g) h
          simp only [List.nil_append] at _t ⊢; exact _t)
  | cutR_cutSingleOut_left : ∀ {Γ Δ₁ X Y S₂' Psi}
      (f : PNetTerm C Γ [X]) (g : PNetTerm C [X] (Δ₁ ++ [Y])) (h : PNetTerm C (Y :: S₂') Psi),
      PNetEq C E (.cutR (by
          have _u := PNetTerm.cutSingleOut (S₁ := []) (S₂ := []) f g
          simp only [List.nil_append, List.append_nil] at _u ⊢; exact _u) h)
        (by
          have _t := PNetTerm.cutSingleOut (S₁ := []) (S₂ := S₂') f (.cutR g h)
          simp only [List.nil_append] at _t ⊢; exact _t)
  | cutR_cutSingleIn_right : ∀ {Γ Δ₁ X S₂ Y Psi}
      (f : PNetTerm C Γ (Δ₁ ++ [X])) (g : PNetTerm C (X :: S₂) [Y]) (h : PNetTerm C [Y] Psi),
      PNetEq C E (.cutR f (by
          have _u := PNetTerm.cutSingleOut (S₁ := []) (S₂ := []) g h
          simp only [List.nil_append, List.append_nil] at _u ⊢; exact _u))
        (by
          have _t := PNetTerm.cutSingleIn (Δ₁ := Δ₁) (Δ₂ := []) (by simp only [List.append_nil]; exact PNetTerm.cutR (Psi := [Y]) f g) h
          simp only [List.append_nil] at _t ⊢; exact _t)
  | cutL_assoc : ∀ {Γ Δ₂ S₁ X Δ₂' Y S₁' Psi}
      (f : PNetTerm C Γ (X :: Δ₂)) (g : PNetTerm C (S₁ ++ [X]) (Y :: Δ₂')) (h : PNetTerm C (S₁' ++ [Y]) Psi),
      PNetEq C E (.cutL (.cutL f g) h)
        (by
          have _t := PNetTerm.cutL (S₁ := S₁' ++ S₁) f (List.append_assoc S₁' S₁ [X] ▸ PNetTerm.cutL g h)
          simp only [List.append_assoc] at _t; exact _t)
  | cutR_assoc : ∀ {Γ Δ₁ X S₂ Δ₁' Y S₂' Psi}
      (f : PNetTerm C Γ (Δ₁ ++ [X])) (g : PNetTerm C (X :: S₂) (Δ₁' ++ [Y])) (h : PNetTerm C (Y :: S₂') Psi),
      PNetEq C E (.cutR (Δ₁ := Δ₁ ++ Δ₁') (List.append_assoc Δ₁ Δ₁' [Y] ▸ PNetTerm.cutR f g) h)
        (by
          have _t := PNetTerm.cutR f (.cutR g h)
          simp only [List.append_assoc]; exact _t)
  | cutL_cutR_par : ∀ {Γ₁ Δ₁ X Γ₂ Y Δ₂ S Psi}
      (f : PNetTerm C Γ₁ (Δ₁ ++ [X])) (g : PNetTerm C Γ₂ (Y :: Δ₂)) (h : PNetTerm C (X :: S ++ [Y]) Psi),
      PNetEq C E (.cutL g ((List.append_assoc Γ₁ S [Y]).symm ▸ PNetTerm.cutR f h))
        (by
          have _t := PNetTerm.cutR f (.cutL g h)
          simp only [List.append_assoc] at _t ⊢; exact _t)
  | cutL_cutR_seq : ∀ {Γ X Δ Y S₁ Psi₁ S₂ Psi₂}
      (f : PNetTerm C Γ (X :: Δ ++ [Y])) (g : PNetTerm C (S₁ ++ [X]) Psi₁) (h : PNetTerm C (Y :: S₂) Psi₂),
      PNetEq C E (.cutR ((List.append_assoc Psi₁ Δ [Y]).symm ▸ PNetTerm.cutL f g) h)
        (by
          have _t := PNetTerm.cutL (.cutR f h) g
          simp only [List.append_assoc] at _t ⊢; exact _t)

/-- Quotients of proof-net terms modulo `PNetEq C E`. -/
def PNetHom (C : Polygraph)
    (E : ∀ {A B : PNetOb C}, PNetTerm C [A] [B] → PNetTerm C [A] [B] → Prop)
    (Γ Δ : List (PNetOb C)) : Type :=
  Quot (@PNetEq C E Γ Δ)

/-- Evaluation of `PNetTerm C Γ Δ` into `D.Hom (tensList Γ) (parList Δ)` for any `D : LDC`. -/
def tensList (D : LDC) : List D.Ob → D.Ob
  | [] => D.unitT
  | A :: Γ => D.tens A (tensList D Γ)

def parList (D : LDC) : List D.Ob → D.Ob
  | [] => D.unitP
  | A :: Δ => D.par A (parList D Δ)

def tensSplit (D : LDC) : ∀ (Γ₁ Γ₂ : List D.Ob),
    D.Hom (tensList D (Γ₁ ++ Γ₂)) (D.tens (tensList D Γ₁) (tensList D Γ₂))
  | [], Γ₂ => D.leftUnitTInv (tensList D Γ₂)
  | A :: Γ₁, Γ₂ =>
      D.comp (D.tensMap (D.id A) (tensSplit D Γ₁ Γ₂))
        (D.assocTInv A (tensList D Γ₁) (tensList D Γ₂))

def tensJoin (D : LDC) : ∀ (Γ₁ Γ₂ : List D.Ob),
    D.Hom (D.tens (tensList D Γ₁) (tensList D Γ₂)) (tensList D (Γ₁ ++ Γ₂))
  | [], Γ₂ => D.leftUnitT (tensList D Γ₂)
  | A :: Γ₁, Γ₂ =>
      D.comp (D.assocT A (tensList D Γ₁) (tensList D Γ₂))
        (D.tensMap (D.id A) (tensJoin D Γ₁ Γ₂))

def parSplit (D : LDC) : ∀ (Δ₁ Δ₂ : List D.Ob),
    D.Hom (parList D (Δ₁ ++ Δ₂)) (D.par (parList D Δ₁) (parList D Δ₂))
  | [], Δ₂ => D.leftUnitPInv (parList D Δ₂)
  | A :: Δ₁, Δ₂ =>
      D.comp (D.parMap (D.id A) (parSplit D Δ₁ Δ₂))
        (D.assocPInv A (parList D Δ₁) (parList D Δ₂))

def parJoin (D : LDC) : ∀ (Δ₁ Δ₂ : List D.Ob),
    D.Hom (D.par (parList D Δ₁) (parList D Δ₂)) (parList D (Δ₁ ++ Δ₂))
  | [], Δ₂ => D.leftUnitP (parList D Δ₂)
  | A :: Δ₁, Δ₂ =>
      D.comp (D.assocP A (parList D Δ₁) (parList D Δ₂))
        (D.parMap (D.id A) (parJoin D Δ₁ Δ₂))

/-- Evaluation of a `PNetTerm C Γ Δ` in `D : LDC` from an interpretation `(F₀, F₁)` of `C`. -/
def evalPNetTerm (D : LDC) {C : Polygraph} (F₀ : C.Ob → D.Ob)
    (F₁ : ∀ {a b}, C.Edge a b → D.Hom (F₀ a) (F₀ b)) :
    ∀ {Γ Δ : List (PNetOb C)}, PNetTerm C Γ Δ →
      D.Hom (tensList D (Γ.map (evalPNetOb D F₀))) (parList D (Δ.map (evalPNetOb D F₀)))
  | _, _, .edge e =>
      D.comp (D.rightUnitT _) (D.comp (F₁ e) (D.rightUnitPInv _))
  | _, _, .id A =>
      D.comp (D.rightUnitT (evalPNetOb D F₀ A)) (D.rightUnitPInv (evalPNetOb D F₀ A))
  | _, _, .cutL (Γ := Γ) (Δ₂ := Δ₂) (S₁ := S₁) (X := X) (Psi := Psi) f g =>
      let eΓ := Γ.map (evalPNetOb D F₀)
      let eΔ₂ := Δ₂.map (evalPNetOb D F₀)
      let eS₁ := S₁.map (evalPNetOb D F₀)
      let eX := evalPNetOb D F₀ X
      let ePsi := Psi.map (evalPNetOb D F₀)
      let f' := evalPNetTerm D F₀ F₁ f
      let g' := evalPNetTerm D F₀ F₁ g
      have hS : tensList D ((S₁ ++ [X]).map (evalPNetOb D F₀)) = tensList D (eS₁ ++ [eX]) := by
        simp only [List.map_append]; rfl
      have hPsi : parList D ((Psi ++ Δ₂).map (evalPNetOb D F₀)) = parList D (ePsi ++ eΔ₂) := by
        simp only [List.map_append]; rfl
      have hL : tensList D ((S₁ ++ Γ).map (evalPNetOb D F₀)) = tensList D (eS₁ ++ eΓ) := by
        simp only [List.map_append]; rfl
      let step1 := D.tensMap (D.id (tensList D eS₁)) f'
      let step2 := D.distL (tensList D eS₁) eX (parList D eΔ₂)
      let step3 := D.parMap (D.comp (D.tensMap (D.id (tensList D eS₁)) (D.rightUnitTInv eX))
        (D.comp (tensJoin D eS₁ [eX]) (hS ▸ g'))) (D.id (parList D eΔ₂))
      hL ▸ hPsi ▸ D.comp (tensSplit D eS₁ eΓ) (D.comp step1 (D.comp step2 (D.comp step3 (parJoin D ePsi eΔ₂))))
  | _, _, .cutR (Γ := Γ) (Δ₁ := Δ₁) (X := X) (S₂ := S₂) (Psi := Psi) f g =>
      let eΓ := Γ.map (evalPNetOb D F₀)
      let eΔ₁ := Δ₁.map (evalPNetOb D F₀)
      let eX := evalPNetOb D F₀ X
      let eS₂ := S₂.map (evalPNetOb D F₀)
      let ePsi := Psi.map (evalPNetOb D F₀)
      let f' := evalPNetTerm D F₀ F₁ f
      let g' := evalPNetTerm D F₀ F₁ g
      have hΔ : parList D ((Δ₁ ++ [X]).map (evalPNetOb D F₀)) = parList D (eΔ₁ ++ [eX]) := by
        simp only [List.map_append]; rfl
      have hΓS : tensList D ((Γ ++ S₂).map (evalPNetOb D F₀)) = tensList D (eΓ ++ eS₂) := by
        simp only [List.map_append]; rfl
      have hΔPsi : parList D ((Δ₁ ++ Psi).map (evalPNetOb D F₀)) = parList D (eΔ₁ ++ ePsi) := by
        simp only [List.map_append]; rfl
      let step1 := D.tensMap (D.comp (hΔ ▸ f') (parSplit D eΔ₁ [eX])) (D.id (tensList D eS₂))
      let step2 := D.tensMap (D.parMap (D.id (parList D eΔ₁)) (D.rightUnitP eX)) (D.id (tensList D eS₂))
      let step3 := D.distR (parList D eΔ₁) eX (tensList D eS₂)
      let step4 := D.parMap (D.id (parList D eΔ₁)) g'
      hΓS ▸ hΔPsi ▸ D.comp (tensSplit D eΓ eS₂) (D.comp step1 (D.comp step2 (D.comp step3 (D.comp step4 (parJoin D eΔ₁ ePsi)))))
  | _, _, .cutSingleOut (Γ := Γ) (S₁ := S₁) (X := X) (S₂ := S₂) (Psi := Psi) f g =>
      let eΓ := Γ.map (evalPNetOb D F₀)
      let eS₁ := S₁.map (evalPNetOb D F₀)
      let eX := evalPNetOb D F₀ X
      let eS₂ := S₂.map (evalPNetOb D F₀)
      let ePsi := Psi.map (evalPNetOb D F₀)
      let f' : D.Hom (tensList D eΓ) eX := D.comp (evalPNetTerm D F₀ F₁ f) (D.rightUnitP eX)
      let g' := evalPNetTerm D F₀ F₁ g
      have h1 : tensList D ((S₁ ++ [X] ++ S₂).map (evalPNetOb D F₀)) =
          tensList D (eS₁ ++ [eX] ++ eS₂) := by simp only [List.map_append]; rfl
      have h2 : tensList D ((S₁ ++ Γ ++ S₂).map (evalPNetOb D F₀)) =
          tensList D (eS₁ ++ eΓ ++ eS₂) := by simp only [List.map_append]; rfl
      let mid : D.Hom (tensList D (eS₁ ++ eΓ ++ eS₂)) (tensList D (eS₁ ++ [eX] ++ eS₂)) :=
        D.comp (tensSplit D (eS₁ ++ eΓ) eS₂)
          (D.comp (D.tensMap (D.comp (tensSplit D eS₁ eΓ) (D.tensMap (D.id _) f')) (D.id _))
            (D.comp (D.tensMap (D.tensMap (D.id _) (D.rightUnitTInv eX)) (D.id _))
              (D.comp (D.tensMap (tensJoin D eS₁ [eX]) (D.id _))
                (tensJoin D (eS₁ ++ [eX]) eS₂))))
      h2 ▸ D.comp mid (h1 ▸ g')
  | _, _, .cutSingleIn (Γ := Γ) (Δ₁ := Δ₁) (X := X) (Δ₂ := Δ₂) (Psi := Psi) f g =>
      let eΓ := Γ.map (evalPNetOb D F₀)
      let eΔ₁ := Δ₁.map (evalPNetOb D F₀)
      let eX := evalPNetOb D F₀ X
      let eΔ₂ := Δ₂.map (evalPNetOb D F₀)
      let ePsi := Psi.map (evalPNetOb D F₀)
      let f' := evalPNetTerm D F₀ F₁ f
      let g' : D.Hom eX (parList D ePsi) := D.comp (D.rightUnitTInv eX) (evalPNetTerm D F₀ F₁ g)
      have h1 : parList D ((Δ₁ ++ [X] ++ Δ₂).map (evalPNetOb D F₀)) =
          parList D (eΔ₁ ++ [eX] ++ eΔ₂) := by simp only [List.map_append]; rfl
      have h2 : parList D ((Δ₁ ++ Psi ++ Δ₂).map (evalPNetOb D F₀)) =
          parList D (eΔ₁ ++ ePsi ++ eΔ₂) := by simp only [List.map_append]; rfl
      let mid : D.Hom (parList D (eΔ₁ ++ [eX] ++ eΔ₂)) (parList D (eΔ₁ ++ ePsi ++ eΔ₂)) :=
        D.comp (parSplit D (eΔ₁ ++ [eX]) eΔ₂)
          (D.comp (D.parMap (parSplit D eΔ₁ [eX]) (D.id _))
            (D.comp (D.parMap (D.parMap (D.id _) (D.comp (D.rightUnitP eX) g')) (D.id _))
              (D.comp (D.parMap (parJoin D eΔ₁ ePsi) (D.id _))
                (parJoin D (eΔ₁ ++ ePsi) eΔ₂))))
      h2 ▸ D.comp (h1 ▸ f') mid
  | _, _, .m A B =>
      let eA := evalPNetOb D F₀ A
      let eB := evalPNetOb D F₀ B
      D.comp (D.tensMap (D.id eA) (D.rightUnitT eB)) (D.rightUnitPInv (D.tens eA eB))
  | _, _, .packTens (A := A) (B := B) (Γ₁ := Γ₁) (Γ₂ := Γ₂) f =>
      let eA := evalPNetOb D F₀ A
      let eB := evalPNetOb D F₀ B
      let eΓ₁ := Γ₁.map (evalPNetOb D F₀)
      let eΓ₂ := Γ₂.map (evalPNetOb D F₀)
      have h1 : tensList D ((Γ₁ ++ [PNetOb.tens A B] ++ Γ₂).map (evalPNetOb D F₀)) =
          tensList D (eΓ₁ ++ [D.tens eA eB] ++ eΓ₂) := by simp only [List.map_append]; rfl
      have h2 : tensList D ((Γ₁ ++ [A, B] ++ Γ₂).map (evalPNetOb D F₀)) =
          tensList D (eΓ₁ ++ [eA, eB] ++ eΓ₂) := by simp only [List.map_append]; rfl
      let step : D.Hom (tensList D (eΓ₁ ++ [D.tens eA eB] ++ eΓ₂))
          (tensList D (eΓ₁ ++ [eA, eB] ++ eΓ₂)) :=
        D.comp (tensSplit D (eΓ₁ ++ [D.tens eA eB]) eΓ₂)
          (D.comp (D.tensMap (D.comp (tensSplit D eΓ₁ [D.tens eA eB])
            (D.comp (D.tensMap (D.id _) (D.assocT eA eB D.unitT))
              (tensJoin D eΓ₁ [eA, eB]))) (D.id _))
            (tensJoin D (eΓ₁ ++ [eA, eB]) eΓ₂))
      h1 ▸ D.comp step (h2 ▸ evalPNetTerm D F₀ F₁ f)
  | _, _, .uT =>
      D.rightUnitPInv D.unitT
  | _, _, .insertUnitT (Γ₁ := Γ₁) (Γ₂ := Γ₂) f =>
      let eΓ₁ := Γ₁.map (evalPNetOb D F₀)
      let eΓ₂ := Γ₂.map (evalPNetOb D F₀)
      have h1 : tensList D ((Γ₁ ++ [PNetOb.unitT] ++ Γ₂).map (evalPNetOb D F₀)) =
          tensList D (eΓ₁ ++ [D.unitT] ++ eΓ₂) := by simp only [List.map_append]; rfl
      have h2 : tensList D ((Γ₁ ++ Γ₂).map (evalPNetOb D F₀)) =
          tensList D (eΓ₁ ++ eΓ₂) := by simp only [List.map_append]; rfl
      let step : D.Hom (tensList D (eΓ₁ ++ [D.unitT] ++ eΓ₂)) (tensList D (eΓ₁ ++ eΓ₂)) :=
        D.comp (tensSplit D (eΓ₁ ++ [D.unitT]) eΓ₂)
          (D.comp (D.tensMap (D.comp (tensSplit D eΓ₁ [D.unitT])
            (D.comp (D.tensMap (D.id _) (D.rightUnitT D.unitT)) (D.rightUnitT (tensList D eΓ₁)))) (D.id _))
            (tensJoin D eΓ₁ eΓ₂))
      h1 ▸ D.comp step (h2 ▸ evalPNetTerm D F₀ F₁ f)
  | _, _, .w A B =>
      let eA := evalPNetOb D F₀ A
      let eB := evalPNetOb D F₀ B
      D.comp (D.rightUnitT (D.par eA eB)) (D.parMap (D.id eA) (D.rightUnitPInv eB))
  | _, _, .packPar (A := A) (B := B) (Δ₁ := Δ₁) (Δ₂ := Δ₂) f =>
      let eA := evalPNetOb D F₀ A
      let eB := evalPNetOb D F₀ B
      let eΔ₁ := Δ₁.map (evalPNetOb D F₀)
      let eΔ₂ := Δ₂.map (evalPNetOb D F₀)
      have h1 : parList D ((Δ₁ ++ [PNetOb.par A B] ++ Δ₂).map (evalPNetOb D F₀)) =
          parList D (eΔ₁ ++ [D.par eA eB] ++ eΔ₂) := by simp only [List.map_append]; rfl
      have h2 : parList D ((Δ₁ ++ [A, B] ++ Δ₂).map (evalPNetOb D F₀)) =
          parList D (eΔ₁ ++ [eA, eB] ++ eΔ₂) := by simp only [List.map_append]; rfl
      let step : D.Hom (parList D (eΔ₁ ++ [eA, eB] ++ eΔ₂))
          (parList D (eΔ₁ ++ [D.par eA eB] ++ eΔ₂)) :=
        D.comp (parSplit D (eΔ₁ ++ [eA, eB]) eΔ₂)
          (D.comp (D.parMap (D.comp (parSplit D eΔ₁ [eA, eB])
            (D.comp (D.parMap (D.id _) (D.assocPInv eA eB D.unitP))
              (parJoin D eΔ₁ [D.par eA eB]))) (D.id _))
            (parJoin D (eΔ₁ ++ [D.par eA eB]) eΔ₂))
      h1 ▸ D.comp (h2 ▸ evalPNetTerm D F₀ F₁ f) step
  | _, _, .uP =>
      D.rightUnitT D.unitP
  | _, _, .insertUnitP (Δ₁ := Δ₁) (Δ₂ := Δ₂) f =>
      let eΔ₁ := Δ₁.map (evalPNetOb D F₀)
      let eΔ₂ := Δ₂.map (evalPNetOb D F₀)
      have h1 : parList D ((Δ₁ ++ [PNetOb.unitP] ++ Δ₂).map (evalPNetOb D F₀)) =
          parList D (eΔ₁ ++ [D.unitP] ++ eΔ₂) := by simp only [List.map_append]; rfl
      have h2 : parList D ((Δ₁ ++ Δ₂).map (evalPNetOb D F₀)) =
          parList D (eΔ₁ ++ eΔ₂) := by simp only [List.map_append]; rfl
      let step : D.Hom (parList D (eΔ₁ ++ eΔ₂)) (parList D (eΔ₁ ++ [D.unitP] ++ eΔ₂)) :=
        D.comp (parSplit D eΔ₁ eΔ₂)
          (D.comp (D.parMap (D.comp (D.rightUnitPInv (parList D eΔ₁))
            (D.comp (D.parMap (D.id _) (D.rightUnitPInv D.unitP)) (parJoin D eΔ₁ [D.unitP]))) (D.id _))
            (parJoin D (eΔ₁ ++ [D.unitP]) eΔ₂))
      h1 ▸ D.comp (h2 ▸ evalPNetTerm D F₀ F₁ f) step

/-- Predicate characterizing transformational 1-to-1 morphisms in `PNet_E(C)`. -/
inductive IsTransformational (C : Polygraph)
    (E : ∀ {A B : PNetOb C}, PNetTerm C [A] [B] → PNetTerm C [A] [B] → Prop)
    (D_LDC : LDC) (hOb : D_LDC.Ob = PNetOb C)
    (hHom : ∀ A B, D_LDC.Hom (hOb ▸ A) (hOb ▸ B) = PNetHom C E [A] [B]) :
    ∀ {A B : PNetOb C}, PNetHom C E [A] [B] → Prop where
  | ofEdge : ∀ {a b} (e : C.Edge a b),
      IsTransformational C E D_LDC hOb hHom (@Quot.mk _ (@PNetEq C E _ _) (.edge e))
  | ofId : ∀ A,
      IsTransformational C E D_LDC hOb hHom (@Quot.mk _ (@PNetEq C E _ _) (.id A))
  | ofComp : ∀ {A B C'} {f : PNetHom C E [A] [B]} {g : PNetHom C E [B] [C']},
      IsTransformational C E D_LDC hOb hHom f →
      IsTransformational C E D_LDC hOb hHom g →
      IsTransformational C E D_LDC hOb hHom
        (hHom A C' ▸ D_LDC.comp ((hHom A B).symm ▸ f) ((hHom B C').symm ▸ g))
  | ofTensMap : ∀ {A B C' D'} {f : PNetHom C E [A] [B]} {g : PNetHom C E [C'] [D']}
      (hT₁ : D_LDC.tens (hOb ▸ A) (hOb ▸ C') = (hOb ▸ .tens A C'))
      (hT₂ : D_LDC.tens (hOb ▸ B) (hOb ▸ D') = (hOb ▸ .tens B D')),
      IsTransformational C E D_LDC hOb hHom f →
      IsTransformational C E D_LDC hOb hHom g →
      IsTransformational C E D_LDC hOb hHom
        (hHom (.tens A C') (.tens B D') ▸
          (hT₁ ▸ hT₂ ▸ D_LDC.tensMap ((hHom A B).symm ▸ f) ((hHom C' D').symm ▸ g)))
  | ofParMap : ∀ {A B C' D'} {f : PNetHom C E [A] [B]} {g : PNetHom C E [C'] [D']}
      (hP₁ : D_LDC.par (hOb ▸ A) (hOb ▸ C') = (hOb ▸ .par A C'))
      (hP₂ : D_LDC.par (hOb ▸ B) (hOb ▸ D') = (hOb ▸ .par B D')),
      IsTransformational C E D_LDC hOb hHom f →
      IsTransformational C E D_LDC hOb hHom g →
      IsTransformational C E D_LDC hOb hHom
        (hHom (.par A C') (.par B D') ▸
          (hP₁ ▸ hP₂ ▸ D_LDC.parMap ((hHom A B).symm ▸ f) ((hHom C' D').symm ▸ g)))
  | ofAssocT : ∀ A B C'
      (h1 : D_LDC.tens (D_LDC.tens (hOb ▸ A) (hOb ▸ B)) (hOb ▸ C') =
        (hOb ▸ .tens (.tens A B) C'))
      (h2 : D_LDC.tens (hOb ▸ A) (D_LDC.tens (hOb ▸ B) (hOb ▸ C')) =
        (hOb ▸ .tens A (.tens B C'))),
      IsTransformational C E D_LDC hOb hHom
        (hHom (.tens (.tens A B) C') (.tens A (.tens B C')) ▸
          (h1 ▸ h2 ▸ D_LDC.assocT (hOb ▸ A) (hOb ▸ B) (hOb ▸ C')))
  | ofAssocTInv : ∀ A B C'
      (h1 : D_LDC.tens (hOb ▸ A) (D_LDC.tens (hOb ▸ B) (hOb ▸ C')) =
        (hOb ▸ .tens A (.tens B C')))
      (h2 : D_LDC.tens (D_LDC.tens (hOb ▸ A) (hOb ▸ B)) (hOb ▸ C') =
        (hOb ▸ .tens (.tens A B) C')),
      IsTransformational C E D_LDC hOb hHom
        (hHom (.tens A (.tens B C')) (.tens (.tens A B) C') ▸
          (h1 ▸ h2 ▸ D_LDC.assocTInv (hOb ▸ A) (hOb ▸ B) (hOb ▸ C')))
  | ofLeftUnitT : ∀ A
      (h1 : D_LDC.tens D_LDC.unitT (hOb ▸ A) = (hOb ▸ .tens .unitT A)),
      IsTransformational C E D_LDC hOb hHom
        (hHom (.tens .unitT A) A ▸ (h1 ▸ D_LDC.leftUnitT (hOb ▸ A)))
  | ofLeftUnitTInv : ∀ A
      (h2 : D_LDC.tens D_LDC.unitT (hOb ▸ A) = (hOb ▸ .tens .unitT A)),
      IsTransformational C E D_LDC hOb hHom
        (hHom A (.tens .unitT A) ▸ (h2 ▸ D_LDC.leftUnitTInv (hOb ▸ A)))
  | ofRightUnitT : ∀ A
      (h1 : D_LDC.tens (hOb ▸ A) D_LDC.unitT = (hOb ▸ .tens A .unitT)),
      IsTransformational C E D_LDC hOb hHom
        (hHom (.tens A .unitT) A ▸ (h1 ▸ D_LDC.rightUnitT (hOb ▸ A)))
  | ofRightUnitTInv : ∀ A
      (h2 : D_LDC.tens (hOb ▸ A) D_LDC.unitT = (hOb ▸ .tens A .unitT)),
      IsTransformational C E D_LDC hOb hHom
        (hHom A (.tens A .unitT) ▸ (h2 ▸ D_LDC.rightUnitTInv (hOb ▸ A)))
  | ofAssocP : ∀ A B C'
      (h1 : D_LDC.par (D_LDC.par (hOb ▸ A) (hOb ▸ B)) (hOb ▸ C') =
        (hOb ▸ .par (.par A B) C'))
      (h2 : D_LDC.par (hOb ▸ A) (D_LDC.par (hOb ▸ B) (hOb ▸ C')) =
        (hOb ▸ .par A (.par B C'))),
      IsTransformational C E D_LDC hOb hHom
        (hHom (.par (.par A B) C') (.par A (.par B C')) ▸
          (h1 ▸ h2 ▸ D_LDC.assocP (hOb ▸ A) (hOb ▸ B) (hOb ▸ C')))
  | ofAssocPInv : ∀ A B C'
      (h1 : D_LDC.par (hOb ▸ A) (D_LDC.par (hOb ▸ B) (hOb ▸ C')) =
        (hOb ▸ .par A (.par B C')))
      (h2 : D_LDC.par (D_LDC.par (hOb ▸ A) (hOb ▸ B)) (hOb ▸ C') =
        (hOb ▸ .par (.par A B) C')),
      IsTransformational C E D_LDC hOb hHom
        (hHom (.par A (.par B C')) (.par (.par A B) C') ▸
          (h1 ▸ h2 ▸ D_LDC.assocPInv (hOb ▸ A) (hOb ▸ B) (hOb ▸ C')))
  | ofLeftUnitP : ∀ A
      (h1 : D_LDC.par D_LDC.unitP (hOb ▸ A) = (hOb ▸ .par .unitP A)),
      IsTransformational C E D_LDC hOb hHom
        (hHom (.par .unitP A) A ▸ (h1 ▸ D_LDC.leftUnitP (hOb ▸ A)))
  | ofLeftUnitPInv : ∀ A
      (h2 : D_LDC.par D_LDC.unitP (hOb ▸ A) = (hOb ▸ .par .unitP A)),
      IsTransformational C E D_LDC hOb hHom
        (hHom A (.par .unitP A) ▸ (h2 ▸ D_LDC.leftUnitPInv (hOb ▸ A)))
  | ofRightUnitP : ∀ A
      (h1 : D_LDC.par (hOb ▸ A) D_LDC.unitP = (hOb ▸ .par A .unitP)),
      IsTransformational C E D_LDC hOb hHom
        (hHom (.par A .unitP) A ▸ (h1 ▸ D_LDC.rightUnitP (hOb ▸ A)))
  | ofRightUnitPInv : ∀ A
      (h2 : D_LDC.par (hOb ▸ A) D_LDC.unitP = (hOb ▸ .par A .unitP)),
      IsTransformational C E D_LDC hOb hHom
        (hHom A (.par A .unitP) ▸ (h2 ▸ D_LDC.rightUnitPInv (hOb ▸ A)))
  | ofDistL : ∀ A B C'
      (h1 : D_LDC.tens (hOb ▸ A) (D_LDC.par (hOb ▸ B) (hOb ▸ C')) =
        (hOb ▸ .tens A (.par B C')))
      (h2 : D_LDC.par (D_LDC.tens (hOb ▸ A) (hOb ▸ B)) (hOb ▸ C') =
        (hOb ▸ .par (.tens A B) C')),
      IsTransformational C E D_LDC hOb hHom
        (hHom (.tens A (.par B C')) (.par (.tens A B) C') ▸
          (h1 ▸ h2 ▸ D_LDC.distL (hOb ▸ A) (hOb ▸ B) (hOb ▸ C')))
  | ofDistR : ∀ A B C'
      (h1 : D_LDC.tens (D_LDC.par (hOb ▸ A) (hOb ▸ B)) (hOb ▸ C') =
        (hOb ▸ .tens (.par A B) C'))
      (h2 : D_LDC.par (hOb ▸ A) (D_LDC.tens (hOb ▸ B) (hOb ▸ C')) =
        (hOb ▸ .par A (.tens B C'))),
      IsTransformational C E D_LDC hOb hHom
        (hHom (.tens (.par A B) C') (.par A (.tens B C')) ▸
          (h1 ▸ h2 ▸ D_LDC.distR (hOb ▸ A) (hOb ▸ B) (hOb ▸ C')))

/-- Main theorem (MathOverflow 426757):
    (1) Every linearly distributive category `D` embeds into a planar two-tensor polycategory
        `P` whose underlying LDC is strictly isomorphic to `D`.
    (2) For any polygraph `C` and equations `E`, the underlying LDC `PNetLDC` of the free
        planar two-tensor polycategory `PNet_E(C)` is the free linearly distributive category
        on `(C, E)`.
    (3) Every 1-input 1-output morphism in `PNetLDC` is transformational. -/
theorem main :
    (∀ (D : LDC), ∃ (P : TwoTensorPolyCat) (U : LDC) (hOb : U.Ob = P.Ob),
      Nonempty (LDCIso U D) ∧
      (∀ A B : P.Ob, U.Hom (hOb ▸ A) (hOb ▸ B) = P.Poly [A] [B])) ∧
    (∀ (C : Polygraph)
       (E : ∀ {A B : PNetOb C}, PNetTerm C [A] [B] → PNetTerm C [A] [B] → Prop),
      ∃ (PNetLDC : LDC) (hOb : PNetLDC.Ob = PNetOb C)
        (hHom : ∀ A B, PNetLDC.Hom (hOb ▸ A) (hOb ▸ B) = PNetHom C E [A] [B]),
        (∀ A B, PNetLDC.tens (hOb ▸ A) (hOb ▸ B) = (hOb ▸ .tens A B)) ∧
        (PNetLDC.unitT = (hOb ▸ .unitT)) ∧
        (∀ A B, PNetLDC.par (hOb ▸ A) (hOb ▸ B) = (hOb ▸ .par A B)) ∧
        (PNetLDC.unitP = (hOb ▸ .unitP)) ∧
        (∀ (D : LDC) (F₀ : C.Ob → D.Ob)
           (F₁ : ∀ {a b}, C.Edge a b → D.Hom (F₀ a) (F₀ b)),
          (∀ {A B} {t₁ t₂ : PNetTerm C [A] [B]}, E t₁ t₂ →
            evalPNetTerm D F₀ F₁ t₁ = evalPNetTerm D F₀ F₁ t₂) →
          ∃! (Φ : LDCFunctor PNetLDC D),
            (∀ a : C.Ob, Φ.onOb (hOb ▸ .atom a) = F₀ a) ∧
            (∀ {a b : C.Ob} (e : C.Edge a b) (ha : Φ.onOb (hOb ▸ .atom a) = F₀ a)
              (hb : Φ.onOb (hOb ▸ .atom b) = F₀ b),
              castHom D ha hb (Φ.onHom ((hHom (.atom a) (.atom b)).symm ▸ @Quot.mk _ (@PNetEq C E _ _) (.edge e))) =
                F₁ e)) ∧
        (∀ {A B : PNetOb C} (f : PNetHom C E [A] [B]),
          IsTransformational C E PNetLDC hOb hHom f)) := by
  sorry

end OMA.S_mo_426757
