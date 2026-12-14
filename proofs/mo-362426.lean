import OMAStatements.S_mo_362426

namespace OMA.P_mo_362426

open OMA.S_mo_362426

/-! ### Helper Lemmas for Involutive Categories -/

private theorem dn_dual_inv (C : InvolutiveCat) (X : C.Obj) :
    C.dualHom (C.dn X).inv = (C.dn (C.dualObj X)).hom := by
  have h1 : C.comp (C.dn (C.dualObj X)).inv (C.dualHom (C.dn X).inv) = C.id _ := by
    rw [← C.dn_dual, ← C.dual_comp, (C.dn X).inv_hom, C.dual_id]
  calc
    C.dualHom (C.dn X).inv
        = C.comp (C.id _) (C.dualHom (C.dn X).inv) := (C.id_comp _).symm
    _ = C.comp (C.comp (C.dn (C.dualObj X)).hom (C.dn (C.dualObj X)).inv)
          (C.dualHom (C.dn X).inv) := by rw [(C.dn (C.dualObj X)).hom_inv]
    _ = C.comp (C.dn (C.dualObj X)).hom
          (C.comp (C.dn (C.dualObj X)).inv (C.dualHom (C.dn X).inv)) := C.comp_assoc _ _ _
    _ = (C.dn (C.dualObj X)).hom := by rw [h1, C.comp_id]

private theorem dn_inv_nat (C : InvolutiveCat) {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp (C.dualHom (C.dualHom f)) (C.dn Y).inv = C.comp (C.dn X).inv f := by
  calc
    C.comp (C.dualHom (C.dualHom f)) (C.dn Y).inv
        = C.comp (C.id _) (C.comp (C.dualHom (C.dualHom f)) (C.dn Y).inv) := (C.id_comp _).symm
    _ = C.comp (C.comp (C.dn X).inv (C.dn X).hom)
          (C.comp (C.dualHom (C.dualHom f)) (C.dn Y).inv) := by rw [(C.dn X).inv_hom]
    _ = C.comp (C.dn X).inv
          (C.comp (C.comp (C.dn X).hom (C.dualHom (C.dualHom f))) (C.dn Y).inv) := by
          rw [C.comp_assoc, C.comp_assoc]
    _ = C.comp (C.dn X).inv (C.comp (C.comp f (C.dn Y).hom) (C.dn Y).inv) := by
          rw [← C.dn_nat]
    _ = C.comp (C.dn X).inv f := by rw [C.comp_assoc, (C.dn Y).hom_inv, C.comp_id]

private theorem dualHom_injective (C : InvolutiveCat) {X Y : C.Obj} {f g : C.Hom X Y}
    (h : C.dualHom f = C.dualHom g) : f = g := by
  have h2 := congrArg (fun k => C.comp (C.dn X).hom (C.comp k (C.dn Y).inv)) (congrArg C.dualHom h)
  rw [← C.comp_assoc, ← C.dn_nat, C.comp_assoc, (C.dn Y).hom_inv, C.comp_id,
    ← C.comp_assoc, ← C.dn_nat, C.comp_assoc, (C.dn Y).hom_inv, C.comp_id] at h2
  exact h2

/-! ### Part 1: Mixed Kleisli Category and Canonical Embeddings -/

private theorem mixed_id_comp {C : SmallCat} (B : Comonad C) (W : MonadData C)
    (D : MixedDistLaw B W) {X Y : C.Obj} (f : C.Hom (B.obj X) (W.obj Y)) :
    rawMixedComp B W D.lam (rawMixedId B W X) f = f := by
  unfold rawMixedComp rawMixedId
  rw [B.map_comp, C.comp_assoc, ← C.comp_assoc (B.delta X), B.counit_right, C.id_comp,
    ← C.comp_assoc (B.map (W.eta X)), D.lam_unit,
    ← C.comp_assoc (W.eta (B.obj X)), ← W.eta_nat, C.comp_assoc, W.unit_left, C.comp_id]

private theorem mixed_comp_id {C : SmallCat} (B : Comonad C) (W : MonadData C)
    (D : MixedDistLaw B W) {X Y : C.Obj} (f : C.Hom (B.obj X) (W.obj Y)) :
    rawMixedComp B W D.lam f (rawMixedId B W Y) = f := by
  unfold rawMixedComp rawMixedId
  rw [W.map_comp, C.comp_assoc (W.map (B.eps Y)), W.unit_right, C.comp_id,
    D.lam_counit, B.eps_nat, ← C.comp_assoc, B.counit_left, C.id_comp]

private theorem mixed_assoc {C : SmallCat} (B : Comonad C) (W : MonadData C)
    (D : MixedDistLaw B W) {W' X Y Z : C.Obj}
    (f : C.Hom (B.obj W') (W.obj X)) (g : C.Hom (B.obj X) (W.obj Y))
    (h : C.Hom (B.obj Y) (W.obj Z)) :
    rawMixedComp B W D.lam (rawMixedComp B W D.lam f g) h =
      rawMixedComp B W D.lam f (rawMixedComp B W D.lam g h) := by
  unfold rawMixedComp
  rw [B.map_comp, B.map_comp, B.map_comp, B.map_comp,
    W.map_comp, W.map_comp, W.map_comp, W.map_comp]
  -- Simplify LHS to canonical 8-morphism normal form
  have hLHS :
      C.comp (B.delta W')
        (C.comp
          (C.comp (B.map (B.delta W'))
            (C.comp (B.map (B.map f))
              (C.comp (B.map (D.lam X))
                (C.comp (B.map (W.map g)) (B.map (W.mul Y))))))
          (C.comp (D.lam Y) (C.comp (W.map h) (W.mul Z)))) =
      C.comp (B.delta W')
        (C.comp (B.delta (B.obj W'))
          (C.comp (B.map (B.map f))
            (C.comp (B.map (D.lam X))
              (C.comp (D.lam (B.obj X))
                (C.comp (W.map (B.map g))
                  (C.comp (W.map (D.lam Y))
                    (C.comp (W.map (W.map h))
                      (C.comp (W.mul (W.obj Z)) (W.mul Z))))))))) := by
    rw [C.comp_assoc, C.comp_assoc, C.comp_assoc, C.comp_assoc,
      ← C.comp_assoc (B.delta W'), ← B.coassoc, C.comp_assoc (B.delta W'),
      ← C.comp_assoc (B.map (W.mul Y)), D.lam_mul,
      C.comp_assoc (D.lam (W.obj Y)), C.comp_assoc (W.map (D.lam Y)),
      ← C.comp_assoc (B.map (W.map g)), D.lam_nat, C.comp_assoc (D.lam (B.obj X)),
      ← C.comp_assoc (W.mul (B.obj Y)), ← W.mul_nat, C.comp_assoc]
  -- Simplify RHS to the exact same normal form
  have hRHS :
      C.comp (B.delta W')
        (C.comp (B.map f)
          (C.comp (D.lam X)
            (C.comp
              (C.comp (W.map (B.delta X))
                (C.comp (W.map (B.map g))
                  (C.comp (W.map (D.lam Y))
                    (C.comp (W.map (W.map h)) (W.map (W.mul Z))))))
              (W.mul Z)))) =
      C.comp (B.delta W')
        (C.comp (B.delta (B.obj W'))
          (C.comp (B.map (B.map f))
            (C.comp (B.map (D.lam X))
              (C.comp (D.lam (B.obj X))
                (C.comp (W.map (B.map g))
                  (C.comp (W.map (D.lam Y))
                    (C.comp (W.map (W.map h))
                      (C.comp (W.mul (W.obj Z)) (W.mul Z))))))))) := by
    rw [C.comp_assoc, C.comp_assoc, C.comp_assoc, C.comp_assoc,
      ← C.comp_assoc (D.lam X), D.lam_comul,
      C.comp_assoc (B.delta (W.obj X)), C.comp_assoc (B.map (D.lam X)),
      ← C.comp_assoc (B.map f), B.delta_nat, C.comp_assoc (B.delta (B.obj W')),
      ← W.assoc]
  exact hLHS.trans hRHS.symm

theorem part1 {C : SmallCat} (B : Comonad C) (W : MonadData C) (D : MixedDistLaw B W) :
    (∀ {X Y : C.Obj} (f : C.Hom (B.obj X) (W.obj Y)),
      rawMixedComp B W D.lam (rawMixedId B W X) f = f) ∧
    (∀ {X Y : C.Obj} (f : C.Hom (B.obj X) (W.obj Y)),
      rawMixedComp B W D.lam f (rawMixedId B W Y) = f) ∧
    (∀ {W' X Y Z : C.Obj} (f : C.Hom (B.obj W') (W.obj X))
        (g : C.Hom (B.obj X) (W.obj Y)) (h : C.Hom (B.obj Y) (W.obj Z)),
      rawMixedComp B W D.lam (rawMixedComp B W D.lam f g) h =
        rawMixedComp B W D.lam f (rawMixedComp B W D.lam g h)) ∧
    (∀ X : C.Obj, coKleisliToMixed B W (coKleisliId B X) = rawMixedId B W X) ∧
    (∀ {X Y Z : C.Obj} (f : C.Hom (B.obj X) Y) (g : C.Hom (B.obj Y) Z),
      coKleisliToMixed B W (coKleisliComp B f g) =
        rawMixedComp B W D.lam (coKleisliToMixed B W f) (coKleisliToMixed B W g)) ∧
    (∀ X : C.Obj, kleisliToMixed B W (kleisliId W X) = rawMixedId B W X) ∧
    (∀ {X Y Z : C.Obj} (f : C.Hom X (W.obj Y)) (g : C.Hom Y (W.obj Z)),
      kleisliToMixed B W (kleisliComp W f g) =
        rawMixedComp B W D.lam (kleisliToMixed B W f) (kleisliToMixed B W g)) ∧
    (∀ {X Y : C.Obj} (f : C.Hom X Y),
      coKleisliToMixed B W (C.comp (B.eps X) f) = baseToMixed B W f ∧
      kleisliToMixed B W (C.comp f (W.eta Y)) = baseToMixed B W f) := by
  refine ⟨fun f => mixed_id_comp B W D f, fun f => mixed_comp_id B W D f,
    fun f g h => mixed_assoc B W D f g h, fun _ => rfl, ?_, fun _ => rfl, ?_, ?_⟩
  · intro X Y Z f g
    unfold coKleisliToMixed coKleisliComp rawMixedComp
    rw [B.map_comp, C.comp_assoc (B.map f), ← C.comp_assoc (B.map (W.eta Y)), D.lam_unit,
      ← C.comp_assoc (W.eta (B.obj Y)), ← W.eta_nat,
      C.comp_assoc (C.comp g (W.eta Z)), W.unit_left, C.comp_id, C.comp_assoc, C.comp_assoc]
  · intro X Y Z f g
    unfold kleisliToMixed kleisliComp rawMixedComp
    rw [B.map_comp, C.comp_assoc, ← C.comp_assoc (B.delta X), B.counit_right, C.id_comp,
      W.map_comp, C.comp_assoc (W.map (B.eps Y)), ← C.comp_assoc (D.lam Y), D.lam_counit,
      ← C.comp_assoc (B.map f), B.eps_nat, C.comp_assoc]
  · intro X Y f
    unfold coKleisliToMixed kleisliToMixed baseToMixed
    exact ⟨C.comp_assoc _ _ _, rfl⟩

/-! ### Part 2: Canonical Equiv with Kleisli Comonad Liftings -/

private theorem kleisliComp_ext {C : SmallCat} (W : MonadData C) {X Y Z : C.Obj}
    (f : C.Hom X Y) (g : C.Hom Y (W.obj Z)) :
    kleisliComp W (C.comp f (W.eta Y)) g = C.comp f g := by
  unfold kleisliComp
  rw [C.comp_assoc, ← C.comp_assoc (W.eta Y), ← W.eta_nat, C.comp_assoc, W.unit_left, C.comp_id]

private theorem kleisliComp_right_ext {C : SmallCat} (W : MonadData C) {X Y Z : C.Obj}
    (f : C.Hom X (W.obj Y)) (g : C.Hom Y Z) :
    kleisliComp W f (C.comp g (W.eta Z)) = C.comp f (W.map g) := by
  unfold kleisliComp
  rw [W.map_comp, C.comp_assoc, W.unit_right, C.comp_id]

private theorem kleisliLifting_lmap_eq {C : SmallCat} {B : Comonad C} {W : MonadData C}
    (L : KleisliComonadLifting B W) {X Y : C.Obj} (f : C.Hom X (W.obj Y)) :
    L.lmap f = C.comp (B.map f) (kleisliLiftingToLam L Y) := by
  have hf : f = kleisliComp W (C.comp f (W.eta (W.obj Y))) (C.id (W.obj Y)) := by
    rw [kleisliComp_ext, C.comp_id]
  have h := congrArg L.lmap hf
  rw [L.lmap_comp, L.lmap_extend, kleisliComp_ext] at h
  exact h

private def distLawToKleisliLifting {C : SmallCat} {B : Comonad C} {W : MonadData C}
    (D : MixedDistLaw B W) : KleisliComonadLifting B W where
  lmap := distLawToKleisliLmap D
  lmap_id := fun X => by
    unfold distLawToKleisliLmap kleisliId
    exact D.lam_unit X
  lmap_comp := fun {X Y Z} f g => by
    unfold distLawToKleisliLmap kleisliComp
    rw [B.map_comp, B.map_comp, C.comp_assoc, C.comp_assoc,
      D.lam_mul, ← C.comp_assoc (B.map (W.map g)), D.lam_nat, C.comp_assoc (D.lam Y),
      ← C.comp_assoc (W.map (B.map g)), ← W.map_comp, ← C.comp_assoc (B.map f)]
  lmap_extend := fun {X Y} f => by
    unfold distLawToKleisliLmap
    rw [B.map_comp, C.comp_assoc, D.lam_unit]
  eps_nat := fun {X Y} f => by
    unfold distLawToKleisliLmap
    rw [kleisliComp_right_ext, kleisliComp_ext, C.comp_assoc, D.lam_counit, B.eps_nat]
  delta_nat := fun {X Y} f => by
    unfold distLawToKleisliLmap
    rw [kleisliComp_right_ext, kleisliComp_ext, C.comp_assoc, D.lam_comul,
      ← C.comp_assoc (B.map f), B.delta_nat, C.comp_assoc, B.map_comp, C.comp_assoc]

private def kleisliLiftingToDistLaw {C : SmallCat} {B : Comonad C} {W : MonadData C}
    (L : KleisliComonadLifting B W) : MixedDistLaw B W where
  lam := kleisliLiftingToLam L
  lam_nat := fun {X Y} f => by
    have h1 : kleisliComp W (C.comp (W.map f) (W.eta (W.obj Y))) (C.id (W.obj Y)) =
        kleisliComp W (C.id (W.obj X)) (C.comp f (W.eta Y)) := by
      rw [kleisliComp_ext, C.comp_id, kleisliComp_right_ext, C.id_comp]
    have h2 := congrArg L.lmap h1
    rw [L.lmap_comp, L.lmap_comp, L.lmap_extend, L.lmap_extend,
      kleisliComp_ext, kleisliComp_right_ext] at h2
    exact h2
  lam_unit := fun X => by
    have h1 : kleisliComp W (C.comp (W.eta X) (W.eta (W.obj X))) (C.id (W.obj X)) =
        kleisliId W X := by
      rw [kleisliComp_ext, C.comp_id]; rfl
    have h2 := congrArg L.lmap h1
    rw [L.lmap_comp, L.lmap_extend, L.lmap_id, kleisliComp_ext] at h2
    exact h2
  lam_counit := fun X => by
    have h := L.eps_nat (C.id (W.obj X))
    rw [kleisliComp_right_ext, kleisliComp_ext, C.comp_id] at h
    exact h
  lam_mul := fun X => by
    have h1 : kleisliComp W (C.comp (W.mul X) (W.eta (W.obj X))) (C.id (W.obj X)) =
        kleisliComp W (C.id (W.obj (W.obj X))) (C.id (W.obj X)) := by
      rw [kleisliComp_ext, C.comp_id]
      unfold kleisliComp
      rw [C.id_comp, W.map_id, C.id_comp]
    have h2 := congrArg L.lmap h1
    rw [L.lmap_comp, L.lmap_comp, L.lmap_extend, kleisliComp_ext] at h2
    exact h2
  lam_comul := fun X => by
    have h := L.delta_nat (C.id (W.obj X))
    rw [kleisliComp_right_ext, kleisliComp_ext, kleisliLifting_lmap_eq L, B.map_id, C.id_comp,
      kleisliLifting_lmap_eq L] at h
    exact h

theorem part2 {C : SmallCat} (B : Comonad C) (W : MonadData C) :
    ∃ e : MixedDistLaw B W ≃ KleisliComonadLifting B W,
      (∀ (D : MixedDistLaw B W) {X Y : C.Obj} (f : C.Hom X (W.obj Y)),
        (e D).lmap f = distLawToKleisliLmap D f) ∧
      (∀ (L : KleisliComonadLifting B W) (X : C.Obj),
        (e.symm L).lam X = kleisliLiftingToLam L X) ∧
      (∀ (D : MixedDistLaw B W) {X Y Z : C.Obj}
          (f : C.Hom (B.obj X) (W.obj Y)) (g : C.Hom (B.obj Y) (W.obj Z)),
        kleisliComp W (kleisliComp W (C.comp (B.delta X) (W.eta (B.obj (B.obj X)))) ((e D).lmap f)) g =
          rawMixedComp B W D.lam f g) := by
  let e : MixedDistLaw B W ≃ KleisliComonadLifting B W :=
    { toFun := distLawToKleisliLifting
      invFun := kleisliLiftingToDistLaw
      left_inv := fun D => by
        cases D with
        | mk lam h1 h2 h3 h4 h5 =>
          dsimp only [kleisliLiftingToDistLaw, distLawToKleisliLifting]
          congr 1
          funext X
          change C.comp (B.map (C.id (W.obj X))) (lam X) = lam X
          rw [B.map_id, C.id_comp]
      right_inv := fun L => by
        cases L with
        | mk lmap h1 h2 h3 h4 h5 =>
          dsimp only [distLawToKleisliLifting, kleisliLiftingToDistLaw]
          congr 1
          funext X Y f
          exact (kleisliLifting_lmap_eq ⟨lmap, h1, h2, h3, h4, h5⟩ f).symm }
  refine ⟨e, fun _ {_ _} _ => rfl, fun _ _ => rfl, ?_⟩
  intro D X Y Z f g
  rw [kleisliComp_ext]
  change kleisliComp W (C.comp (B.delta X) (C.comp (B.map f) (D.lam Y))) g =
    rawMixedComp B W D.lam f g
  unfold kleisliComp rawMixedComp
  rw [C.comp_assoc, C.comp_assoc]

/-! ### Part 3: Canonical Equiv with Co-Kleisli Monad Liftings -/

private theorem coKleisliComp_ext {C : SmallCat} (B : Comonad C) {X Y Z : C.Obj}
    (f : C.Hom (B.obj X) Y) (g : C.Hom Y Z) :
    coKleisliComp B f (C.comp (B.eps Y) g) = C.comp f g := by
  unfold coKleisliComp
  rw [← C.comp_assoc (B.map f), B.eps_nat, C.comp_assoc (B.eps (B.obj X)),
    ← C.comp_assoc (B.delta X), B.counit_left, C.id_comp]

private theorem coKleisliComp_left_ext {C : SmallCat} (B : Comonad C) {X Y Z : C.Obj}
    (f : C.Hom X Y) (g : C.Hom (B.obj Y) Z) :
    coKleisliComp B (C.comp (B.eps X) f) g = C.comp (B.map f) g := by
  unfold coKleisliComp
  rw [B.map_comp, C.comp_assoc (B.map (B.eps X)), ← C.comp_assoc (B.delta X),
    B.counit_right, C.id_comp]

private theorem coKleisliLifting_lmap_eq {C : SmallCat} {B : Comonad C} {W : MonadData C}
    (L : CoKleisliMonadLifting B W) {X Y : C.Obj} (f : C.Hom (B.obj X) Y) :
    L.lmap f = C.comp (coKleisliLiftingToLam L X) (W.map f) := by
  have hf : f = coKleisliComp B (C.id (B.obj X)) (C.comp (B.eps (B.obj X)) f) := by
    rw [coKleisliComp_ext, C.id_comp]
  have h := congrArg L.lmap hf
  rw [L.lmap_comp, L.lmap_extend, coKleisliComp_ext] at h
  exact h

private def distLawToCoKleisliLifting {C : SmallCat} {B : Comonad C} {W : MonadData C}
    (D : MixedDistLaw B W) : CoKleisliMonadLifting B W where
  lmap := distLawToCoKleisliLmap D
  lmap_id := fun X => by
    unfold distLawToCoKleisliLmap coKleisliId
    exact D.lam_counit X
  lmap_comp := fun {X Y Z} f g => by
    unfold distLawToCoKleisliLmap coKleisliComp
    rw [W.map_comp, W.map_comp, ← C.comp_assoc (D.lam X), D.lam_comul,
      C.comp_assoc, C.comp_assoc, ← C.comp_assoc (D.lam (B.obj X)), ← D.lam_nat,
      C.comp_assoc (B.map (W.map f)), ← C.comp_assoc (B.map (D.lam X)), ← B.map_comp]
  lmap_extend := fun {X Y} f => by
    unfold distLawToCoKleisliLmap
    rw [W.map_comp, ← C.comp_assoc, D.lam_counit]
  eta_nat := fun {X Y} f => by
    unfold distLawToCoKleisliLmap
    rw [coKleisliComp_ext, coKleisliComp_left_ext, ← C.comp_assoc, D.lam_unit, ← W.eta_nat]
  mul_nat := fun {X Y} f => by
    unfold distLawToCoKleisliLmap
    rw [coKleisliComp_ext, coKleisliComp_left_ext, ← C.comp_assoc, D.lam_mul,
      C.comp_assoc, W.map_comp, C.comp_assoc (W.map (D.lam X)), W.mul_nat,
      ← C.comp_assoc (W.map (D.lam X)), ← C.comp_assoc (D.lam (W.obj X))]

private def coKleisliLiftingToDistLaw {C : SmallCat} {B : Comonad C} {W : MonadData C}
    (L : CoKleisliMonadLifting B W) : MixedDistLaw B W where
  lam := coKleisliLiftingToLam L
  lam_nat := fun {X Y} f => by
    have h1 : coKleisliComp B (C.comp (B.eps X) f) (C.id (B.obj Y)) =
        coKleisliComp B (C.id (B.obj X)) (C.comp (B.eps (B.obj X)) (B.map f)) := by
      rw [coKleisliComp_left_ext, C.comp_id, coKleisliComp_ext, C.id_comp]
    have h2 := congrArg L.lmap h1
    rw [L.lmap_comp, L.lmap_comp, L.lmap_extend, L.lmap_extend,
      coKleisliComp_left_ext, coKleisliComp_ext] at h2
    exact h2
  lam_unit := fun X => by
    have h := L.eta_nat (C.id (B.obj X))
    rw [coKleisliComp_ext, coKleisliComp_left_ext, C.id_comp] at h
    exact h.symm
  lam_counit := fun X => by
    have h1 : coKleisliComp B (C.id (B.obj X)) (C.comp (B.eps (B.obj X)) (B.eps X)) =
        coKleisliId B X := by
      rw [coKleisliComp_ext, C.id_comp]; rfl
    have h2 := congrArg L.lmap h1
    rw [L.lmap_comp, L.lmap_extend, L.lmap_id, coKleisliComp_ext] at h2
    exact h2
  lam_mul := fun X => by
    have h := L.mul_nat (C.id (B.obj X))
    rw [coKleisliComp_ext, coKleisliComp_left_ext, coKleisliLifting_lmap_eq L, C.comp_assoc] at h
    exact h.symm
  lam_comul := fun X => by
    have h1 : coKleisliComp B (C.id (B.obj X)) (C.comp (B.eps (B.obj X)) (B.delta X)) =
        coKleisliComp B (C.id (B.obj X)) (C.id (B.obj (B.obj X))) := by
      rw [coKleisliComp_ext, C.id_comp]
      unfold coKleisliComp
      rw [B.map_id, C.id_comp, C.comp_id]
    have h2 := congrArg L.lmap h1
    rw [L.lmap_comp, L.lmap_comp, L.lmap_extend, coKleisliComp_ext] at h2
    exact h2

theorem part3 {C : SmallCat} (B : Comonad C) (W : MonadData C) :
    ∃ e : MixedDistLaw B W ≃ CoKleisliMonadLifting B W,
      (∀ (D : MixedDistLaw B W) {X Y : C.Obj} (f : C.Hom (B.obj X) Y),
        (e D).lmap f = distLawToCoKleisliLmap D f) ∧
      (∀ (L : CoKleisliMonadLifting B W) (X : C.Obj),
        (e.symm L).lam X = coKleisliLiftingToLam L X) ∧
      (∀ (D : MixedDistLaw B W) {X Y Z : C.Obj}
          (f : C.Hom (B.obj X) (W.obj Y)) (g : C.Hom (B.obj Y) (W.obj Z)),
        coKleisliComp B f (coKleisliComp B ((e D).lmap g) (C.comp (B.eps (W.obj (W.obj Z))) (W.mul Z))) =
          rawMixedComp B W D.lam f g) := by
  let e : MixedDistLaw B W ≃ CoKleisliMonadLifting B W :=
    { toFun := distLawToCoKleisliLifting
      invFun := coKleisliLiftingToDistLaw
      left_inv := fun D => by
        cases D with
        | mk lam h1 h2 h3 h4 h5 =>
          dsimp only [coKleisliLiftingToDistLaw, distLawToCoKleisliLifting]
          congr 1
          funext X
          change C.comp (lam X) (W.map (C.id (B.obj X))) = lam X
          rw [W.map_id, C.comp_id]
      right_inv := fun L => by
        cases L with
        | mk lmap h1 h2 h3 h4 h5 =>
          dsimp only [distLawToCoKleisliLifting, coKleisliLiftingToDistLaw]
          congr 1
          funext X Y f
          exact (coKleisliLifting_lmap_eq ⟨lmap, h1, h2, h3, h4, h5⟩ f).symm }
  refine ⟨e, fun _ {_ _} _ => rfl, fun _ _ => rfl, ?_⟩
  intro D X Y Z f g
  rw [coKleisliComp_ext]
  change coKleisliComp B f (C.comp (C.comp (D.lam Y) (W.map g)) (W.mul Z)) =
    rawMixedComp B W D.lam f g
  unfold coKleisliComp rawMixedComp
  rw [C.comp_assoc]

/-! ### Part 4: Self-Duality of `lam` iff De Morgan Transpose Reverses Mixed Kleisli Composition -/

private theorem mixedKleisliDual_comp_eq (C : InvolutiveCat) (B : Comonad C.toSmallCat)
    (D : MixedDistLaw B (dualMonadData C B))
    {X Y Z : C.Obj}
    (f : C.Hom (B.obj X) (dualMonadObj C B Y))
    (g : C.Hom (B.obj Y) (dualMonadObj C B Z)) :
    mixedKleisliDual C B (rawMixedComp B (dualMonadData C B) D.lam f g) =
      rawMixedComp B (dualMonadData C B) (lamDual C B D.lam)
        (mixedKleisliDual C B g) (mixedKleisliDual C B f) := by
  unfold mixedKleisliDual rawMixedComp
  change C.comp (C.dn (B.obj (C.dualObj Z))).hom
      (C.comp (C.dualHom (C.comp (B.delta X)
        (C.comp (B.map f) (C.comp (D.lam Y) (C.comp (dualMonadMap C B g) (dualMonadMul C B Z))))))
        (C.dualHom (B.map (C.dn X).inv))) =
    C.comp (B.delta (C.dualObj Z))
      (C.comp (B.map (C.comp (C.dn (B.obj (C.dualObj Z))).hom
        (C.comp (C.dualHom g) (C.dualHom (B.map (C.dn Y).inv)))))
        (C.comp (lamDual C B D.lam (C.dualObj Y))
          (C.comp (dualMonadMap C B (C.comp (C.dn (B.obj (C.dualObj Y))).hom
            (C.comp (C.dualHom f) (C.dualHom (B.map (C.dn X).inv)))))
            (dualMonadMul C B (C.dualObj X)))))
  -- Piece A: simplify the tail on the RHS: dualMonadMap (mixedKleisliDual f) >> dualMonadMul (dual X)
  have hTail :
      C.comp (dualMonadMap C B (C.comp (C.dn (B.obj (C.dualObj Y))).hom
        (C.comp (C.dualHom f) (C.dualHom (B.map (C.dn X).inv)))))
        (dualMonadMul C B (C.dualObj X)) =
      C.comp (C.dualHom (B.map f))
        (C.comp (C.dualHom (B.delta X)) (C.dualHom (B.map (C.dn X).inv))) := by
    have hIn :
        C.comp (C.dn (B.obj (C.dualObj (C.dualObj X)))).hom
          (C.dualHom (C.comp (C.dn (B.obj (C.dualObj Y))).hom
            (C.comp (C.dualHom f) (C.dualHom (B.map (C.dn X).inv))))) =
        C.comp (B.map (C.dn X).inv) f := by
      rw [C.dual_comp, C.dual_comp, C.comp_assoc (C.dualHom (C.dualHom (B.map (C.dn X).inv))),
        ← C.comp_assoc (C.dn _).hom (C.dualHom (C.dualHom (B.map (C.dn X).inv))),
        ← C.dn_nat, C.comp_assoc (B.map (C.dn X).inv),
        ← C.comp_assoc (C.dn (B.obj X)).hom (C.dualHom (C.dualHom f)),
        ← C.dn_nat f, C.comp_assoc f, C.dn_dual, (C.dn (dualMonadObj C B Y)).hom_inv, C.comp_id]
    unfold dualMonadMap dualMonadMul
    rw [← C.dual_comp (C.comp (B.delta _) _),
      ← C.dual_comp (B.map (C.dn X).inv) (B.delta X),
      ← C.dual_comp (C.comp (B.map (C.dn X).inv) (B.delta X)) (B.map f)]
    apply congrArg C.dualHom
    rw [C.comp_assoc (B.delta _), ← B.map_comp, hIn, B.map_comp,
      ← C.comp_assoc (B.delta _), ← B.delta_nat, C.comp_assoc]
  -- Piece B: simplify the head on the LHS
  rw [hTail]
  let lamF : (A : C.Obj) → C.Hom (B.obj (dualMonadObj C B A)) (dualMonadObj C B (B.obj A)) := D.lam
  change C.comp (C.dn (B.obj (C.dualObj Z))).hom
      (C.comp (C.dualHom (C.comp (B.delta X)
        (C.comp (B.map f) (C.comp (lamF Y) (C.comp (dualMonadMap C B g) (dualMonadMul C B Z))))))
        (C.dualHom (B.map (C.dn X).inv))) =
    C.comp (B.delta (C.dualObj Z))
      (C.comp (B.map (C.comp (C.dn (B.obj (C.dualObj Z))).hom
        (C.comp (C.dualHom g) (C.dualHom (B.map (C.dn Y).inv)))))
        (C.comp (lamDual C B lamF (C.dualObj Y))
          (C.comp (C.dualHom (B.map f))
            (C.comp (C.dualHom (B.delta X)) (C.dualHom (B.map (C.dn X).inv))))))
  rw [C.dual_comp, C.dual_comp, C.dual_comp, C.dual_comp,
    C.comp_assoc, C.comp_assoc, C.comp_assoc, C.comp_assoc]
  unfold dualMonadMul dualMonadMap
  rw [← C.comp_assoc (C.dn (B.obj (C.dualObj Z))).hom
      (C.dualHom (C.dualHom (C.comp (B.delta (C.dualObj Z)) (B.map (C.dn (B.obj (C.dualObj Z))).hom)))),
    ← C.dn_nat (C.comp (B.delta (C.dualObj Z)) (B.map (C.dn (B.obj (C.dualObj Z))).hom)),
    C.comp_assoc, C.comp_assoc,
    ← C.comp_assoc (C.dn (B.obj (C.dualObj (dualMonadObj C B Z)))).hom,
    ← C.dn_nat (B.map (C.dualHom g)),
    C.comp_assoc]
  -- Now both sides start with B.delta (dualObj Z) and end with dualHom (B.map f) >> dualHom (B.delta X) >> dualHom (B.map (dn X).inv)
  apply congrArg (C.comp (B.delta (C.dualObj Z)))
  rw [B.map_comp, B.map_comp, C.comp_assoc (B.map (C.dn _).hom),
    C.comp_assoc (B.map (C.dualHom g))]
  apply congrArg (C.comp (B.map (C.dn (B.obj (C.dualObj Z))).hom))
  apply congrArg (C.comp (B.map (C.dualHom g)))
  rw [← C.comp_assoc (C.dn (B.obj (C.dualObj (B.obj Y)))).hom,
    ← C.comp_assoc (B.map (C.dualHom (B.map (C.dn Y).inv)))]
  -- Show the middle pieces are equal: (dn _).hom >> dualHom (lamF Y) = B.map (dualHom (B.map (dn Y).inv)) >> lamDual (dual Y)
  have hMid :
      C.comp (C.dn (B.obj (C.dualObj (B.obj Y)))).hom (C.dualHom (lamF Y)) =
      C.comp (B.map (C.dualHom (B.map (C.dn Y).inv))) (lamDual C B lamF (C.dualObj Y)) := by
    unfold lamDual
    rw [← C.comp_assoc, C.dn_nat, C.comp_assoc]
    have hnat := congrArg C.dualHom (D.lam_nat (C.dn Y).hom)
    rw [C.dual_comp, C.dual_comp] at hnat
    change C.comp (C.dualHom (D.lam (C.dualObj (C.dualObj Y))))
        (C.dualHom (B.map (dualMonadMap C B (C.dn Y).hom))) =
      C.comp (C.dualHom (dualMonadMap C B (B.map (C.dn Y).hom))) (C.dualHom (D.lam Y)) at hnat
    unfold dualMonadMap at hnat
    rw [C.dn_dual] at hnat
    have hnat2 := congrArg (fun k =>
      C.comp (C.dualHom (C.dualHom (B.map (C.dualHom (B.map (C.dn Y).inv))))) k) hnat
    have hinv_id : C.comp (C.dualHom (C.dualHom (B.map (C.dualHom (B.map (C.dn Y).inv)))))
        (C.dualHom (C.dualHom (B.map (C.dualHom (B.map (C.dn Y).hom))))) = C.id _ := by
      rw [← C.dual_comp, ← C.dual_comp, ← B.map_comp, ← C.dual_comp, ← B.map_comp,
        (C.dn Y).hom_inv, B.map_id, C.dual_id, B.map_id, C.dual_id, C.dual_id]
    have hR : C.comp (C.dualHom (C.dualHom (B.map (C.dualHom (B.map (C.dn Y).inv)))))
        (C.comp (C.dualHom (C.dualHom (B.map (C.dualHom (B.map (C.dn Y).hom)))))
          (C.dualHom (D.lam Y))) = C.dualHom (D.lam Y) :=
      (C.comp_assoc _ _ (C.dualHom (D.lam Y))).symm.trans
        ((congrArg (fun k => C.comp k (C.dualHom (D.lam Y))) hinv_id).trans (C.id_comp _))
    exact congrArg (C.comp (C.dn (B.obj (C.dualObj (B.obj Y)))).hom) (hnat2.trans hR).symm
  rw [hMid]

private theorem mixedKleisliDual_invol (C : InvolutiveCat) (B : Comonad C.toSmallCat)
    {X Y : C.Obj} (f : C.Hom (B.obj X) (dualMonadObj C B Y)) :
    mixedKleisliDual C B (mixedKleisliDual C B f) =
      C.comp (B.map (C.dn X).inv) (C.comp f (dualMonadMap C B (C.dn Y).hom)) := by
  unfold mixedKleisliDual dualMonadMap
  rw [C.dual_comp, C.dual_comp, C.comp_assoc (C.dualHom (C.dualHom (B.map (C.dn X).inv))),
    C.comp_assoc (C.dualHom (C.dualHom (B.map (C.dn X).inv))),
    ← C.comp_assoc (C.dn _).hom (C.dualHom (C.dualHom (B.map (C.dn X).inv))), ← C.dn_nat,
    C.comp_assoc (B.map (C.dn X).inv),
    C.comp_assoc (C.dualHom (C.dualHom f)),
    ← C.comp_assoc (C.dn (B.obj X)).hom (C.dualHom (C.dualHom f)),
    ← C.dn_nat f, C.comp_assoc f, C.dn_dual,
    ← C.comp_assoc (C.dn (dualMonadObj C B Y)).hom,
    (C.dn (dualMonadObj C B Y)).hom_inv, C.id_comp, ← C.dn_dual]

private theorem lamDual_nat (C : InvolutiveCat) (B : Comonad C.toSmallCat)
    (D : MixedDistLaw B (dualMonadData C B)) {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp (B.map (dualMonadMap C B f)) (lamDual C B D.lam Y) =
      C.comp (lamDual C B D.lam X) (dualMonadMap C B (B.map f)) := by
  unfold lamDual dualMonadMap
  rw [← C.comp_assoc, C.dn_nat, C.comp_assoc, ← C.comp_assoc (C.dualHom (C.dualHom _))]
  have hnat := congrArg C.dualHom (D.lam_nat (C.dualHom f))
  rw [C.dual_comp, C.dual_comp] at hnat
  change C.comp (C.dualHom (D.lam (C.dualObj X)))
      (C.dualHom (B.map (C.dualHom (B.map (C.dualHom (C.dualHom f)))))) =
    C.comp (C.dualHom (C.dualHom (B.map (C.dualHom (B.map (C.dualHom f))))))
      (C.dualHom (D.lam (C.dualObj Y))) at hnat
  have hStep :
      C.comp (C.comp (C.dualHom (C.dualHom (B.map (C.dualHom (B.map (C.dualHom f))))))
        (C.dualHom (D.lam (C.dualObj Y))))
        (C.dualHom (B.map (C.dualHom (B.map (C.dn Y).inv)))) =
      C.comp (C.comp (C.dualHom (D.lam (C.dualObj X)))
        (C.dualHom (B.map (C.dualHom (B.map (C.dualHom (C.dualHom f)))))))
        (C.dualHom (B.map (C.dualHom (B.map (C.dn Y).inv)))) :=
    congrArg (fun k => C.comp k (C.dualHom (B.map (C.dualHom (B.map (C.dn Y).inv))))) hnat.symm
  refine (congrArg (C.comp (C.dn (B.obj (dualMonadObj C B X))).hom) hStep).trans ?_
  rw [C.comp_assoc, C.comp_assoc, C.comp_assoc]
  apply congrArg (C.comp (C.dn (B.obj (dualMonadObj C B X))).hom)
  apply congrArg (C.comp (C.dualHom (D.lam (C.dualObj X))))
  rw [← C.dual_comp, ← C.dual_comp]
  apply congrArg C.dualHom
  change C.comp (B.map (C.dualHom (B.map (C.dn Y).inv)))
      (B.map (C.dualHom (B.map (C.dualHom (C.dualHom f))))) =
    C.comp (B.map (C.dualHom (B.map f))) (B.map (C.dualHom (B.map (C.dn X).inv)))
  rw [← B.map_comp, ← B.map_comp, ← C.dual_comp, ← C.dual_comp,
    ← B.map_comp, ← B.map_comp, dn_inv_nat]

theorem part4 (C : InvolutiveCat) (B : Comonad C.toSmallCat)
    (D : MixedDistLaw B (dualMonadData C B)) :
    IsSelfDualDistLaw C B D.lam ↔
      (∀ {X Y Z : C.Obj}
          (f : C.Hom (B.obj X) (dualMonadObj C B Y))
          (g : C.Hom (B.obj Y) (dualMonadObj C B Z)),
        mixedKleisliDual C B (rawMixedComp B (dualMonadData C B) D.lam f g) =
          rawMixedComp B (dualMonadData C B) D.lam
            (mixedKleisliDual C B g) (mixedKleisliDual C B f)) := by
  constructor
  · intro hSD X Y Z f g
    rw [mixedKleisliDual_comp_eq]
    have hlam : lamDual C B D.lam = D.lam := funext hSD
    rw [hlam]
  · intro hRev X
    let W := dualMonadData C B
    let f0 : C.Hom (B.obj (C.dualObj (B.obj X))) (W.obj (C.dualObj X)) :=
      mixedKleisliDual C B (W.eta (B.obj X))
    let g0 : C.Hom (B.obj (C.dualObj X)) (W.obj (C.dualObj (W.obj X))) :=
      mixedKleisliDual C B (B.eps (W.obj X))
    have hEq := (mixedKleisliDual_comp_eq C B D f0 g0).symm.trans (hRev f0 g0)
    have hf0 : mixedKleisliDual C B f0 =
        C.comp (B.map (C.dn X).inv) (C.comp (W.eta (B.obj X)) (W.map (C.dn (B.obj X)).hom)) :=
      mixedKleisliDual_invol C B (W.eta (B.obj X))
    have hg0 : mixedKleisliDual C B g0 =
        C.comp (B.map (C.dn (W.obj X)).inv) (C.comp (B.eps (W.obj X)) (W.map (C.dn X).hom)) :=
      mixedKleisliDual_invol C B (B.eps (W.obj X))
    rw [hf0, hg0] at hEq
    have hSimp : ∀ (lam' : ∀ A : C.Obj, C.Hom (B.obj (W.obj A)) (W.obj (B.obj A))),
        rawMixedComp B W lam'
          (C.comp (B.map (C.dn (W.obj X)).inv) (C.comp (B.eps (W.obj X)) (W.map (C.dn X).hom)))
          (C.comp (B.map (C.dn X).inv) (C.comp (W.eta (B.obj X)) (W.map (C.dn (B.obj X)).hom))) =
        C.comp (B.map (C.dn (W.obj X)).inv)
          (C.comp (B.map (W.map (C.dn X).hom))
            (C.comp (lam' (C.dualObj (C.dualObj X)))
              (C.comp (W.map (B.map (C.dn X).inv)) (W.map (C.dn (B.obj X)).hom)))) := by
      intro lam'
      unfold rawMixedComp
      rw [B.map_comp, B.map_comp, W.map_comp, W.map_comp,
        C.comp_assoc (B.map (B.map (C.dn (W.obj X)).inv)),
        ← C.comp_assoc (B.delta _) (B.map (B.map (C.dn (W.obj X)).inv)), ← B.delta_nat,
        C.comp_assoc (B.map (C.dn (W.obj X)).inv),
        C.comp_assoc (B.map (B.eps (W.obj X))),
        ← C.comp_assoc (B.delta (W.obj X)) (B.map (B.eps (W.obj X))), B.counit_right, C.id_comp,
        C.comp_assoc (W.map (B.map (C.dn X).inv)),
        C.comp_assoc (W.map (W.eta (B.obj X))), W.mul_nat,
        ← C.comp_assoc (W.map (W.eta (B.obj X))), W.unit_right, C.id_comp]
    rw [hSimp (lamDual C B D.lam), hSimp D.lam] at hEq
    have hCancel := congrArg (fun k =>
      C.comp (B.map (W.map (C.dn X).inv))
        (C.comp (B.map (C.dn (W.obj X)).hom)
          (C.comp k
            (C.comp (W.map (C.dn (B.obj X)).inv) (W.map (B.map (C.dn X).hom)))))) hEq
    have hClean : ∀ (lam' : ∀ A : C.Obj, C.Hom (B.obj (W.obj A)) (W.obj (B.obj A))),
        C.comp (B.map (W.map (C.dn X).inv))
          (C.comp (B.map (C.dn (W.obj X)).hom)
            (C.comp (C.comp (B.map (C.dn (W.obj X)).inv)
              (C.comp (B.map (W.map (C.dn X).hom))
                (C.comp (lam' (C.dualObj (C.dualObj X)))
                  (C.comp (W.map (B.map (C.dn X).inv)) (W.map (C.dn (B.obj X)).hom)))))
              (C.comp (W.map (C.dn (B.obj X)).inv) (W.map (B.map (C.dn X).hom))))) =
        lam' (C.dualObj (C.dualObj X)) := by
      intro lam'
      rw [← C.comp_assoc (B.map (C.dn (W.obj X)).hom),
        ← C.comp_assoc (B.map (C.dn (W.obj X)).hom) (B.map (C.dn (W.obj X)).inv), ← B.map_comp,
        (C.dn (W.obj X)).hom_inv, B.map_id, C.id_comp,
        C.comp_assoc (B.map (W.map (C.dn X).hom)),
        ← C.comp_assoc (B.map (W.map (C.dn X).inv)) (B.map (W.map (C.dn X).hom)),
        ← B.map_comp, ← W.map_comp, (C.dn X).inv_hom, W.map_id, B.map_id, C.id_comp,
        C.comp_assoc, C.comp_assoc,
        ← C.comp_assoc (W.map (C.dn (B.obj X)).hom), ← W.map_comp,
        (C.dn (B.obj X)).hom_inv, W.map_id, C.id_comp,
        ← W.map_comp, ← B.map_comp, (C.dn X).inv_hom, B.map_id, W.map_id, C.comp_id]
    rw [hClean (lamDual C B D.lam), hClean D.lam] at hCancel
    -- Pull back from dualObj (dualObj X) to X along the isomorphism (C.dn X)
    have h1 := lamDual_nat C B D (C.dn X).hom
    have h2 := D.lam_nat (C.dn X).hom
    change C.comp (B.map (dualMonadMap C B (C.dn X).hom)) (D.lam (C.dualObj (C.dualObj X))) =
      C.comp (D.lam X) (dualMonadMap C B (B.map (C.dn X).hom)) at h2
    rw [hCancel] at h1
    have h3 : C.comp (lamDual C B D.lam X) (dualMonadMap C B (B.map (C.dn X).hom)) =
        C.comp (D.lam X) (dualMonadMap C B (B.map (C.dn X).hom)) := h1.symm.trans h2
    have hinv : C.comp (dualMonadMap C B (B.map (C.dn X).hom))
        (dualMonadMap C B (B.map (C.dn X).inv)) = C.id _ := by
      unfold dualMonadMap
      rw [← C.dual_comp, ← B.map_comp, ← C.dual_comp, ← B.map_comp,
        (C.dn X).hom_inv, B.map_id, C.dual_id, B.map_id, C.dual_id]
    have hstep1 : lamDual C B D.lam X =
        C.comp (C.comp (lamDual C B D.lam X) (dualMonadMap C B (B.map (C.dn X).hom)))
          (dualMonadMap C B (B.map (C.dn X).inv)) := by
      rw [C.comp_assoc, hinv, C.comp_id]
    have hstep2 : C.comp (C.comp (D.lam X) (dualMonadMap C B (B.map (C.dn X).hom)))
        (dualMonadMap C B (B.map (C.dn X).inv)) = D.lam X :=
      (C.comp_assoc (D.lam X) _ _).trans ((congrArg (C.comp (D.lam X)) hinv).trans (C.comp_id _))
    exact hstep1.trans ((congrArg (fun k => C.comp k (dualMonadMap C B (B.map (C.dn X).inv))) h3).trans hstep2)

/-! ### Parts 5 & 6: Positive (`swapLam`) and Negative (`idLam`) Witnesses on `relCat` -/

theorem swapLam_isMixedDistLaw :
    IsMixedDistLaw boolComonad (dualMonadData relCat boolComonad) swapLam := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X Y R
    funext ⟨b1, b2, x⟩ ⟨c1, c2, y⟩
    apply propext
    dsimp [dualMonadData, dualMonadMap, boolComonad, relCat, swapLam]
    constructor
    · rintro ⟨⟨b1', b2', y'⟩, ⟨hb1, hb2, hR⟩, h1, h2, hy⟩
      exact ⟨(b2, (b1, x)), ⟨rfl, rfl, rfl⟩, h2.symm.trans hb2, hb1.trans h1, hy ▸ hR⟩
    · rintro ⟨⟨c1', c2', x'⟩, ⟨h1, h2, hx⟩, hc1, hc2, hR⟩
      exact ⟨(b1, (b2, y)), ⟨rfl, rfl, hx ▸ hR⟩, h1.trans hc2, h2.trans hc1.symm, rfl⟩
  · intro X
    funext ⟨b1, x⟩ ⟨c1, c2, y⟩
    apply propext
    dsimp [dualMonadData, dualMonadEta, boolComonad, relCat, swapLam]
    constructor
    · rintro ⟨⟨b1', b2', x'⟩, ⟨hb1, ⟨x'', hx1, hx2⟩⟩, h1, h2, hy⟩
      cases hb1; cases hx1; cases hx2; cases h1; cases h2; cases hy
      exact ⟨(_, _), rfl, rfl⟩
    · rintro ⟨⟨b', x'⟩, h1, h2⟩
      cases h1; cases h2
      exact ⟨(_, (_, _)), ⟨rfl, ⟨_, rfl, rfl⟩⟩, rfl, rfl, rfl⟩
  · intro X
    funext ⟨b1, b2, x⟩ ⟨c, y⟩
    apply propext
    dsimp [dualMonadData, dualMonadMap, boolComonad, relCat, swapLam]
    constructor
    · rintro ⟨⟨c1, c2, x'⟩, ⟨h1, h2, hx⟩, hc, hy⟩
      cases h1; cases h2; cases hc; cases hx; cases hy; rfl
    · intro h
      cases h
      exact ⟨(_, (_, _)), ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  · intro X
    funext ⟨b1, b2, b3, x⟩ ⟨c1, c2, y⟩
    apply propext
    dsimp [dualMonadData, dualMonadMap, dualMonadMul, boolComonad, relCat, swapLam]
    constructor
    · rintro ⟨⟨b1', b2', x'⟩, ⟨hb1, ⟨⟨d1, d2, x1⟩, ⟨hd1, hd2, hx1⟩, he1, he2⟩⟩, h1, h2, hy⟩
      cases hb1; cases hd1; cases hd2; cases hx1; cases he1; cases he2; cases h1; cases h2; cases hy
      exact ⟨(b3, (b1', (b3, x))), ⟨rfl, rfl, rfl⟩,
        ⟨(b3, (b3, (b1', x))), ⟨rfl, rfl, rfl, rfl⟩,
          ⟨(b3, (b3, (b1', x))), ⟨rfl, rfl, rfl⟩, rfl, rfl⟩⟩⟩
    · rintro ⟨⟨d1, d2, d3, x1⟩, ⟨h1, h2, hx1⟩,
        ⟨e1, e2, e3, x2⟩, ⟨he1, he2, he3, hx2⟩,
        ⟨f1, f2, f3, x3⟩, ⟨hf1, hf2, hx3⟩, hg1, hg2⟩
      cases h1; cases h2; cases hx1; cases he1; cases he2; cases he3; cases hx2
      cases hf1; cases hf2; cases hx3; cases hg1; cases hg2
      exact ⟨(_, (_, _)), ⟨rfl, ⟨(_, (_, _)), ⟨rfl, rfl, rfl⟩, rfl, rfl⟩⟩, rfl, rfl, rfl⟩
  · intro X
    funext ⟨b1, b2, x⟩ ⟨c1, c2, c3, y⟩
    apply propext
    dsimp [dualMonadData, dualMonadMap, boolComonad, relCat, swapLam]
    constructor
    · rintro ⟨⟨d1, d2, x1⟩, ⟨h1, h2, hx1⟩, hd1, hd2, hd3, hx2⟩
      cases h1; cases h2; cases hx1; cases hd1; cases hd2; cases hd3; cases hx2
      exact ⟨(d2, (d2, (d1, x1))), ⟨rfl, rfl, rfl⟩,
        ⟨(d2, (d1, (d2, x1))), ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩⟩
    · rintro ⟨⟨d1, d2, d3, x1⟩, ⟨h1, h2, hx1⟩, ⟨e1, e2, e3, x2⟩, ⟨he1, he2, he3, hx2⟩, k1, k2, hk⟩
      cases h1; cases h2; cases hx1; cases he1; cases he2; cases he3; cases hx2
      cases k1; cases k2; cases hk
      exact ⟨(_, (_, _)), ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

theorem swapLam_isSelfDual :
    IsSelfDualDistLaw relCat boolComonad swapLam := by
  intro X
  funext ⟨b1, b2, x⟩ ⟨c1, c2, y⟩
  apply propext
  dsimp [lamDual, boolComonad, relCat, swapLam]
  constructor
  · rintro ⟨⟨a1, a2, x1⟩, ha, ⟨d1, d2, y1⟩, ⟨h1, h2, hy1⟩, hc1, hc2, hy2⟩
    cases ha; cases h1; cases h2; cases hy1; cases hc1; cases hc2; cases hy2
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h1, h2, hx⟩
    cases h1; cases h2; cases hx
    exact ⟨(b1, (b2, x)), rfl, (b2, (b1, x)), ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem swapLam_ne_id : swapLam PUnit ≠ relCat.id _ := by
  intro h
  have h1 := congrFun (congrFun h (true, (false, PUnit.unit))) (false, (true, PUnit.unit))
  have h2 : (true, (false, PUnit.unit)) = (false, (true, PUnit.unit)) :=
    h1.mp ⟨rfl, rfl, rfl⟩
  cases h2

theorem relCat_mixed_nondeg :
    ∃ (f g : relCat.Hom (boolComonad.obj PUnit) (dualMonadObj relCat boolComonad PUnit)),
      f ≠ g := by
  refine ⟨fun _ _ => True, fun _ _ => False, ?_⟩
  intro h
  have h1 := congrFun (congrFun h (true, PUnit.unit)) (true, PUnit.unit)
  exact h1.mp trivial

theorem idLam_not_mixedDistLaw :
    ¬ IsMixedDistLaw boolComonad (dualMonadData relCat boolComonad) idLam := by
  intro h
  have hunit := h.2.1 PUnit
  have h1 := congrFun (congrFun hunit (true, PUnit.unit)) (true, (false, PUnit.unit))
  have hL : relCat.comp (boolComonad.map ((dualMonadData relCat boolComonad).eta PUnit))
      (idLam PUnit) (true, PUnit.unit) (true, (false, PUnit.unit)) :=
    ⟨(true, (false, PUnit.unit)), ⟨rfl, ⟨PUnit.unit, rfl, rfl⟩⟩, rfl⟩
  rcases h1.mp hL with ⟨⟨b, u⟩, hbu, hEq⟩
  cases hEq
  cases hbu

theorem idLam_fails_left_id :
    ∃ f : relCat.Hom (boolComonad.obj PUnit) (dualMonadObj relCat boolComonad PUnit),
      rawMixedComp boolComonad (dualMonadData relCat boolComonad) idLam
        (rawMixedId boolComonad (dualMonadData relCat boolComonad) PUnit) f ≠ f := by
  let f : relCat.Hom (boolComonad.obj PUnit) (dualMonadObj relCat boolComonad PUnit) :=
    fun p q => p.1 = true ∧ q.1 = false
  refine ⟨f, ?_⟩
  intro h
  have h1 := congrFun (congrFun h (true, PUnit.unit)) (false, PUnit.unit)
  have hf : f (true, PUnit.unit) (false, PUnit.unit) := ⟨rfl, rfl⟩
  rcases h1.mpr hf with
    ⟨⟨d1, d2, u1⟩, ⟨hd1, hd2, _⟩,
     ⟨e1, e2, u2⟩, ⟨he1, _⟩,
     ⟨k1, k2, u3⟩, hk,
     ⟨m1, m2, u4⟩, ⟨hm1, hm2, hm3⟩,
     ⟨p1, p2, u5⟩, ⟨hp1, hp2, _⟩, hq1, _⟩
  cases hd1; cases hd2; cases he1; cases hk; cases hm1; cases hm2; cases hm3
  cases hq1; cases hp1

end OMA.P_mo_362426

/-! ### Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_362426.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C B W D
    exact OMA.P_mo_362426.part1 B W D
  · intro C B W
    exact OMA.P_mo_362426.part2 B W
  · intro C B W
    exact OMA.P_mo_362426.part3 B W
  · intro C B D
    exact OMA.P_mo_362426.part4 C B D
  · exact ⟨OMA.P_mo_362426.swapLam_isMixedDistLaw, OMA.P_mo_362426.swapLam_isSelfDual,
      OMA.P_mo_362426.swapLam_ne_id, OMA.P_mo_362426.relCat_mixed_nondeg⟩
  · exact ⟨OMA.P_mo_362426.idLam_not_mixedDistLaw, OMA.P_mo_362426.idLam_fails_left_id⟩
