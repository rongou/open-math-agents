import OMAStatements.S_mo_462401

/-!
# Proof of MathOverflow 462401: Recovering the C_k-Action of a Cyclic Object from the S^1-Action
-/

namespace OMA.S_mo_462401.Proof

open OMA.S_mo_462401

/-! ## General Categorical Helpers -/

private lemma eqToHom_comp_symm {C : SmallCat} {X Y : C.Obj} (h : X = Y) :
    C.comp (eqToHom h.symm) (eqToHom h) = C.id X := by
  subst h; exact C.id_comp _

private lemma eqToHom_symm_comp {C : SmallCat} {X Y : C.Obj} (h : X = Y) :
    C.comp (eqToHom h) (eqToHom h.symm) = C.id Y := by
  subst h; exact C.id_comp _

private lemma endoPow_id {C : SmallCat} (X : C.Obj) :
    ∀ n : ℕ, endoPow C X (C.id X) n = C.id X
  | 0 => rfl
  | n + 1 => by
      change C.comp (C.id X) (endoPow C X (C.id X) n) = C.id X
      rw [C.id_comp, endoPow_id X n]

private lemma functor_map_endoPow {C D : SmallCat} (F : CatFunctor C D)
    (X : C.Obj) (f : C.Hom X X) :
    ∀ n : ℕ, F.map (endoPow C X f n) = endoPow D (F.obj X) (F.map f) n
  | 0 => F.map_id X
  | n + 1 => by
      change F.map (C.comp f (endoPow C X f n)) =
        D.comp (F.map f) (endoPow D (F.obj X) (F.map f) n)
      rw [F.map_comp, functor_map_endoPow F X f n]

private lemma endoPow_op_comm {C : SmallCat} (X : C.Obj) (f : C.Hom X X) :
    ∀ n : ℕ, C.comp f (endoPow C X f n) = C.comp (endoPow C X f n) f
  | 0 => by
      change C.comp f (C.id X) = C.comp (C.id X) f
      rw [C.comp_id, C.id_comp]
  | n + 1 => by
      change C.comp f (C.comp f (endoPow C X f n)) = C.comp (C.comp f (endoPow C X f n)) f
      rw [C.comp_assoc, endoPow_op_comm X f n]

private lemma endoPow_op {C : SmallCat} (X : C.Obj) (f : C.Hom X X) :
    ∀ n : ℕ, endoPow (OpCat C) X f n = endoPow C X f n
  | 0 => rfl
  | n + 1 => by
      change C.comp (endoPow (OpCat C) X f n) f = C.comp f (endoPow C X f n)
      rw [endoPow_op X f n, ← endoPow_op_comm X f n]

/-! ## Section 1: Central C_k-Action on Lambda_k, Edge Subdivision, and Phi_k -/

private def thetaPowPara (n m : ℕ) : ParaMap n n where
  toFun x := x + (m * (n + 1) : ℕ)
  monotone _ _ h := Int.add_le_add_right h _
  periodic x := by omega

private lemma thetaK_endoPow (k n : ℕ) :
    ∀ m : ℕ, endoPow (LambdaK k) n (thetaK k n) m =
      Quotient.mk (cyclicKSetoid k n n) (thetaPowPara n m)
  | 0 => Quotient.sound ⟨0, fun x => by simp [thetaPowPara, ParaMap.id]⟩
  | m + 1 => by
      change (LambdaK k).comp (thetaK k n) (endoPow (LambdaK k) n (thetaK k n) m) = _
      rw [thetaK_endoPow k n m]
      refine Quotient.sound ⟨0, fun x => ?_⟩
      change x + ((m + 1) * (n + 1) : ℕ) =
        x + (m * (n + 1) : ℕ) + (n + 1 : ℕ) + 0 * (k * (n + 1) : ℕ)
      rw [Nat.add_mul, Nat.one_mul, Nat.cast_add, zero_mul, add_zero, add_assoc]

private lemma thetaK_order (k n : ℕ) :
    endoPow (LambdaK k) n (thetaK k n) k = (LambdaK k).id n := by
  rw [thetaK_endoPow k n k]
  refine Quotient.sound ⟨-1, fun x => ?_⟩
  change x = x + (k * (n + 1) : ℕ) + (-1) * (k * (n + 1) : ℕ)
  omega

private lemma thetaK_central (k : ℕ) {m n : ℕ} (f : (LambdaK k).Hom m n) :
    (LambdaK k).comp (thetaK k n) f = (LambdaK k).comp f (thetaK k m) := by
  refine Quotient.inductionOn f fun f' => Quotient.sound ⟨0, fun x => ?_⟩
  change f'.toFun (x + (m + 1 : ℕ)) = f'.toFun x + (n + 1 : ℕ) + 0 * (k * (n + 1) : ℕ)
  rw [f'.periodic, zero_mul, add_zero]

private lemma lambda_eqToHom_conj_rel {a b : ℕ} (h : a = b) (p : ParaMap a a) (q : ParaMap b b)
    (hrel : ∃ c : ℤ, ∀ x : ℤ, q.toFun x = p.toFun x + c * (b + 1 : ℕ)) :
    Quotient.mk (cyclicSetoid a a) p =
      Lambda.comp (eqToHom (C := Lambda) (X := b) (Y := a) h.symm)
        (Lambda.comp (Quotient.mk (cyclicSetoid b b) q) (eqToHom (C := Lambda) (X := a) (Y := b) h)) := by
  subst h
  have h1 : Lambda.comp (eqToHom (C := Lambda) (X := a) (Y := a) rfl)
      (Lambda.comp (Quotient.mk (cyclicSetoid a a) q) (eqToHom (C := Lambda) (X := a) (Y := a) rfl)) =
      Quotient.mk (cyclicSetoid a a) q := by
    exact (Lambda.id_comp _).trans (Lambda.comp_id _)
  exact (Quotient.sound hrel).trans h1.symm

private lemma sdFunctor_obj_zero (k : ℕ) [NeZero k] :
    (sdFunctor k).obj (0 : ℕ) = k - 1 := by
  change k * (0 + 1) - 1 = k - 1
  rw [zero_add, mul_one]

private lemma sdFunctor_thetaK_zero (k : ℕ) [NeZero k] :
    ∃ h0 : (sdFunctor k).obj (0 : ℕ) = k - 1,
      (sdFunctor k).map (thetaK k 0) =
        Lambda.comp (eqToHom h0.symm) (Lambda.comp (tauGen (k - 1)) (eqToHom h0)) := by
  refine ⟨sdFunctor_obj_zero k, ?_⟩
  exact lambda_eqToHom_conj_rel (sdFunctor_obj_zero k) _ (ParaMap.shift (k - 1))
    ⟨0, fun x => by change x + 1 = x + 1 + 0 * _; simp⟩

private def liftToAction (k : ℕ) (C : SmallCat)
    (Y : CatFunctor (OpCat (LambdaK k)) C) :
    CatFunctor (OpCat (LambdaK k)) (ActionCat C k) where
  obj n :=
    ⟨Y.obj n, Y.map (thetaK k n), by
      have h1 := functor_map_endoPow Y n (thetaK k n) k
      have h2 : endoPow (OpCat (LambdaK k)) n (thetaK k n) k = (OpCat (LambdaK k)).id n :=
        (endoPow_op (C := LambdaK k) n (thetaK k n) k).trans (thetaK_order k n)
      exact h1.symm.trans ((congrArg Y.map h2).trans (Y.map_id n))⟩
  map f :=
    ⟨Y.map f, by
      exact (Y.map_comp (thetaK k _) f).symm.trans
        ((congrArg Y.map (thetaK_central k f).symm).trans (Y.map_comp f (thetaK k _)))⟩
  map_id n := Subtype.ext (Y.map_id n)
  map_comp g f := Subtype.ext (Y.map_comp g f)

private def phiObjImpl (k : ℕ) [NeZero k] (C : SmallCat)
    (X : CatFunctor (OpCat Lambda) C) : ActionObj C k :=
  (liftToAction k C (X.comp (sdFunctor k).op)).obj (0 : ℕ)

private def phiMapImpl (k : ℕ) [NeZero k] (C : SmallCat)
    {X Y : CatFunctor (OpCat Lambda) C} (α : CatNatTrans X Y) :
    (ActionCat C k).Hom (phiObjImpl k C X) (phiObjImpl k C Y) :=
  ⟨α.app ((sdFunctor k).obj (0 : ℕ)), (α.nat ((sdFunctor k).map (thetaK k 0))).symm⟩

private lemma section1 (k : ℕ) [NeZero k] :
    (∀ n : ℕ, endoPow (LambdaK k) n (thetaK k n) k = (LambdaK k).id n) ∧
    (∀ {m n : ℕ} (f : (LambdaK k).Hom m n),
      (LambdaK k).comp (thetaK k n) f = (LambdaK k).comp f (thetaK k m)) ∧
    (∃ h0 : (sdFunctor k).obj (0 : ℕ) = k - 1,
      (sdFunctor k).map (thetaK k 0) =
        Lambda.comp (eqToHom h0.symm) (Lambda.comp (tauGen (k - 1)) (eqToHom h0))) ∧
    (∀ (C : SmallCat),
      ∃ (lift : CatFunctor (OpCat (LambdaK k)) C →
          CatFunctor (OpCat (LambdaK k)) (ActionCat C k))
        (phiObj : CatFunctor (OpCat Lambda) C → ActionObj C k)
        (phiMap : ∀ {X Y : CatFunctor (OpCat Lambda) C},
          CatNatTrans X Y → (ActionCat C k).Hom (phiObj X) (phiObj Y)),
        (∀ Y, (actionForget C k).comp (lift Y) = Y) ∧
        (∀ Y (n : ℕ), ∃ hobj : ((lift Y).obj n).obj = Y.obj n,
          ((lift Y).obj n).act =
            C.comp (eqToHom hobj.symm) (C.comp (Y.map (thetaK k n)) (eqToHom hobj))) ∧
        (∀ X, phiObj X = (lift (X.comp (sdFunctor k).op)).obj (0 : ℕ)) ∧
        (∀ X, ∃ hobj : (phiObj X).obj = X.obj (k - 1),
          (phiObj X).act =
            C.comp (eqToHom hobj.symm)
              (C.comp (X.map (tauGen (k - 1))) (eqToHom hobj))) ∧
        (∀ {X Y} (α : CatNatTrans X Y),
          HEq (phiMap α).1 (α.app (k - 1)))) := by
  refine ⟨thetaK_order k, fun f => thetaK_central k f, sdFunctor_thetaK_zero k, fun C => ?_⟩
  refine ⟨liftToAction k C, phiObjImpl k C, fun α => phiMapImpl k C α, ?_, ?_, ?_, ?_, ?_⟩
  · intro Y; cases Y; rfl
  · intro Y n
    refine ⟨rfl, ?_⟩
    exact ((C.id_comp _).trans (C.comp_id _)).symm
  · intro X; rfl
  · intro X
    rcases sdFunctor_thetaK_zero k with ⟨h0, hmap⟩
    refine ⟨congrArg X.obj h0, ?_⟩
    change X.map ((sdFunctor k).map (thetaK k 0)) = _
    rw [hmap]
    have hconj : ∀ {m n : ℕ} (h : m = n),
        X.map (Lambda.comp (eqToHom (C := Lambda) h.symm)
          (Lambda.comp (tauGen n) (eqToHom (C := Lambda) h))) =
        C.comp (eqToHom (C := C) (congrArg X.obj h).symm)
          (C.comp (X.map (tauGen n)) (eqToHom (C := C) (congrArg X.obj h))) := by
      intro m n h; subst h
      have hL : Lambda.comp (eqToHom (C := Lambda) (X := m) (Y := m) rfl)
          (Lambda.comp (tauGen m) (eqToHom (C := Lambda) (X := m) (Y := m) rfl)) =
          tauGen m := (Lambda.id_comp _).trans (Lambda.comp_id _)
      have hR : C.comp (eqToHom (C := C) (X := X.obj m) (Y := X.obj m) rfl)
          (C.comp (X.map (tauGen m)) (eqToHom (C := C) (X := X.obj m) (Y := X.obj m) rfl)) =
          X.map (tauGen m) := (C.id_comp _).trans (C.comp_id _)
      exact (congrArg X.map hL).trans hR.symm
    exact hconj h0
  · intro X Y α
    change HEq (α.app ((sdFunctor k).obj (0 : ℕ))) (α.app (k - 1))
    have h0 : (sdFunctor k).obj (0 : ℕ) = k - 1 := sdFunctor_obj_zero k
    revert h0
    generalize (sdFunctor k).obj (0 : ℕ) = m
    intro h0; subst h0; rfl

/-! ## Section 2: Invertible Cyclic Objects and Natural Equivalence -/

private def constZeroDelta (n : ℕ) : DeltaMap n 0 where
  toFun _ := ⟨0, Nat.succ_pos 0⟩
  monotone _ _ _ := le_refl _

private def vertexDelta (n : ℕ) (i : Fin (n + 1)) : DeltaMap 0 n where
  toFun _ := i
  monotone _ _ _ := le_refl _

private lemma constZero_comp_vertex (n : ℕ) (i : Fin (n + 1)) :
    Delta.comp (constZeroDelta n) (vertexDelta n i) = Delta.id (0 : ℕ) := by
  cases h : Delta.comp (constZeroDelta n) (vertexDelta n i) with
  | mk f hf =>
    congr 1; funext x; exact Fin.ext (by omega)

private lemma constZero_comp_any {m n : ℕ} (f : DeltaMap n m) :
    Delta.comp (constZeroDelta m) f = constZeroDelta n := by
  cases h : Delta.comp (constZeroDelta m) f with
  | mk g hg =>
    congr 1; funext x; exact Fin.ext (by omega)

private lemma vertex_zero_zero :
    vertexDelta 0 ⟨0, Nat.succ_pos 0⟩ = Delta.id (0 : ℕ) := by
  cases h : vertexDelta 0 ⟨0, Nat.succ_pos 0⟩ with
  | mk g hg =>
    congr 1; funext x; exact Fin.ext (by omega)

private lemma tauGen_zero : tauGen 0 = Lambda.id (0 : ℕ) :=
  Quotient.sound ⟨-1, fun x => by
    change x = x + 1 + (-1) * (0 + 1 : ℕ)
    omega⟩

private lemma tauGen_comp_vertex_zero (n : ℕ) (hn : 1 < n + 1) :
    Lambda.comp (tauGen n) (deltaToLambda.map (vertexDelta n ⟨0, Nat.succ_pos n⟩)) =
      deltaToLambda.map (vertexDelta n ⟨1, hn⟩) := by
  refine Quotient.sound ⟨0, fun x => ?_⟩
  change (x / (0 + 1 : ℕ)) * (n + 1 : ℕ) + (1 : ℕ) =
    ((x / (0 + 1 : ℕ)) * (n + 1 : ℕ) + (0 : ℕ) + 1) + 0 * (n + 1 : ℕ)
  omega

private lemma isAllIso_left_cancel {C : SmallCat} {X Y Z : C.Obj}
    (f : C.Hom X Y) (g₁ g₂ : C.Hom Z X)
    (hf : ∃ inv : C.Hom Y X, C.comp inv f = C.id X ∧ C.comp f inv = C.id Y)
    (h : C.comp f g₁ = C.comp f g₂) : g₁ = g₂ := by
  rcases hf with ⟨inv, hinv, _⟩
  calc
    g₁ = C.comp (C.id X) g₁ := (C.id_comp g₁).symm
    _ = C.comp (C.comp inv f) g₁ := by rw [hinv]
    _ = C.comp inv (C.comp f g₁) := C.comp_assoc _ _ _
    _ = C.comp inv (C.comp f g₂) := by rw [h]
    _ = C.comp (C.comp inv f) g₂ := (C.comp_assoc _ _ _).symm
    _ = g₂ := by rw [hinv, C.id_comp]

private lemma isAllIso_right_cancel {C : SmallCat} {X Y Z : C.Obj}
    (f : C.Hom X Y) (g₁ g₂ : C.Hom Y Z)
    (hf : ∃ inv : C.Hom Y X, C.comp inv f = C.id X ∧ C.comp f inv = C.id Y)
    (h : C.comp g₁ f = C.comp g₂ f) : g₁ = g₂ := by
  rcases hf with ⟨inv, _, hinv⟩
  calc
    g₁ = C.comp g₁ (C.id Y) := (C.comp_id g₁).symm
    _ = C.comp g₁ (C.comp f inv) := by rw [hinv]
    _ = C.comp (C.comp g₁ f) inv := (C.comp_assoc _ _ _).symm
    _ = C.comp (C.comp g₂ f) inv := by rw [h]
    _ = C.comp g₂ (C.comp f inv) := C.comp_assoc _ _ _
    _ = g₂ := by rw [hinv, C.comp_id]

private lemma isAllIso_vertex_constZero_inv {C : SmallCat}
    (X : CatFunctor (OpCat Lambda) C) (hX : IsAllIso X) (n : ℕ) (i : Fin (n + 1)) :
    C.comp (X.map (deltaToLambda.map (vertexDelta n i)))
      (X.map (deltaToLambda.map (constZeroDelta n))) = C.id (X.obj (0 : ℕ)) ∧
    C.comp (X.map (deltaToLambda.map (constZeroDelta n)))
      (X.map (deltaToLambda.map (vertexDelta n i))) = C.id (X.obj n) := by
  let v : Lambda.Hom (0 : ℕ) n := deltaToLambda.map (vertexDelta n i)
  let s : Lambda.Hom n (0 : ℕ) := deltaToLambda.map (constZeroDelta n)
  have h1 : C.comp (X.map v) (X.map s) = C.id (X.obj (0 : ℕ)) := by
    have hcomp : Lambda.comp s v = Lambda.id (0 : ℕ) := by
      exact (deltaToLambda.map_comp (constZeroDelta n) (vertexDelta n i)).symm.trans
        ((congrArg deltaToLambda.map (constZero_comp_vertex n i)).trans (deltaToLambda.map_id (0 : ℕ)))
    exact (X.map_comp (X := (0 : ℕ)) (Y := n) (Z := (0 : ℕ)) v s).symm.trans
      ((congrArg X.map hcomp).trans (X.map_id (0 : ℕ)))
  refine ⟨h1, ?_⟩
  rcases hX s with ⟨inv, hinv1, hinv2⟩
  have heq : X.map v = inv :=
    isAllIso_right_cancel (X.map s) (X.map v) inv ⟨inv, hinv1, hinv2⟩ (h1.trans hinv1.symm)
  exact (congrArg (C.comp (X.map s)) heq).trans hinv2

private lemma isAllIso_tau_eq_id {C : SmallCat}
    (X : CatFunctor (OpCat Lambda) C) (hX : IsAllIso X) (n : ℕ) :
    X.map (tauGen n) = C.id (X.obj n) := by
  cases n with
  | zero => exact (congrArg X.map tauGen_zero).trans (X.map_id (0 : ℕ))
  | succ m =>
      have hn : 1 < m + 1 + 1 := by omega
      let v0 : Lambda.Hom (0 : ℕ) (m + 1) := deltaToLambda.map (vertexDelta (m + 1) ⟨0, Nat.succ_pos _⟩)
      let v1 : Lambda.Hom (0 : ℕ) (m + 1) := deltaToLambda.map (vertexDelta (m + 1) ⟨1, hn⟩)
      let s : Lambda.Hom (m + 1) (0 : ℕ) := deltaToLambda.map (constZeroDelta (m + 1))
      have hv0 : C.comp (X.map v0) (X.map s) = C.id (X.obj (0 : ℕ)) :=
        (isAllIso_vertex_constZero_inv X hX (m + 1) ⟨0, Nat.succ_pos _⟩).1
      have hv1 : C.comp (X.map v1) (X.map s) = C.id (X.obj (0 : ℕ)) :=
        (isAllIso_vertex_constZero_inv X hX (m + 1) ⟨1, hn⟩).1
      have hv01 : X.map v0 = X.map v1 :=
        isAllIso_right_cancel (X.map s) (X.map v0) (X.map v1) (hX s) (hv0.trans hv1.symm)
      have htau : C.comp (X.map v0) (X.map (tauGen (m + 1))) = X.map v1 :=
        (X.map_comp (X := (m + 1 : ℕ)) (Y := (m + 1 : ℕ)) (Z := (0 : ℕ)) v0 (tauGen (m + 1))).symm.trans
          (congrArg X.map (tauGen_comp_vertex_zero (m + 1) hn))
      have htau' : C.comp (X.map v0) (X.map (tauGen (m + 1))) = C.comp (X.map v0) (C.id (X.obj (m + 1))) :=
        htau.trans (hv01.symm.trans (C.comp_id (X.map v0)).symm)
      exact isAllIso_left_cancel (X.map v0) (X.map (tauGen (m + 1))) (C.id (X.obj (m + 1))) (hX v0) htau'

private lemma isAllIso_colimitDelta {C : SmallCat}
    (X : CatFunctor (OpCat Lambda) C) (hX : IsAllIso X) :
    IsColimitDelta X (X.obj (0 : ℕ))
      (fun n => X.map (deltaToLambda.map (vertexDelta n ⟨0, Nat.succ_pos n⟩))) := by
  refine ⟨?_, ?_⟩
  · intro m n f
    let fm : Lambda.Hom n m := deltaToLambda.map f
    let sm : Lambda.Hom m (0 : ℕ) := deltaToLambda.map (constZeroDelta m)
    let sn : Lambda.Hom n (0 : ℕ) := deltaToLambda.map (constZeroDelta n)
    let vn : Lambda.Hom (0 : ℕ) n := deltaToLambda.map (vertexDelta n ⟨0, Nat.succ_pos n⟩)
    let vm : Lambda.Hom (0 : ℕ) m := deltaToLambda.map (vertexDelta m ⟨0, Nat.succ_pos m⟩)
    have hsf_lam : Lambda.comp sm fm = sn :=
      (deltaToLambda.map_comp (constZeroDelta m) f).symm.trans
        (congrArg deltaToLambda.map (constZero_comp_any f))
    have hsf : C.comp (X.map fm) (X.map sm) = X.map sn :=
      (X.map_comp (X := (0 : ℕ)) (Y := m) (Z := n) fm sm).symm.trans (congrArg X.map hsf_lam)
    have hgoal : C.comp (C.comp (X.map vn) (X.map fm)) (X.map sm) = C.comp (X.map vm) (X.map sm) := by
      calc
        C.comp (C.comp (X.map vn) (X.map fm)) (X.map sm)
            = C.comp (X.map vn) (C.comp (X.map fm) (X.map sm)) := C.comp_assoc _ _ _
        _ = C.comp (X.map vn) (X.map sn) := congrArg (C.comp (X.map vn)) hsf
        _ = C.id (X.obj (0 : ℕ)) := (isAllIso_vertex_constZero_inv X hX n ⟨0, Nat.succ_pos n⟩).1
        _ = C.comp (X.map vm) (X.map sm) := (isAllIso_vertex_constZero_inv X hX m ⟨0, Nat.succ_pos m⟩).1.symm
    exact isAllIso_right_cancel (X.map sm) _ _ (hX sm) hgoal
  · intro Z c hc
    refine ⟨c 0, fun n => hc (vertexDelta n ⟨0, Nat.succ_pos n⟩), fun u hu => ?_⟩
    have h0 := hu 0
    have hv0 : X.map (deltaToLambda.map (vertexDelta 0 ⟨0, Nat.succ_pos 0⟩)) = C.id (X.obj (0 : ℕ)) :=
      (congrArg (fun g => X.map (deltaToLambda.map g)) vertex_zero_zero).trans
        ((congrArg X.map (deltaToLambda.map_id (0 : ℕ))).trans (X.map_id (0 : ℕ)))
    exact (C.comp_id u).symm.trans (((congrArg (C.comp u) hv0).symm).trans h0)

private lemma section2 (k : ℕ) [NeZero k] (C : SmallCat) :
    (∀ (X : CatFunctor (OpCat Lambda) C), IsAllIso X →
      (∃ ι : ∀ n : ℕ, C.Hom (X.obj n) (X.obj (0 : ℕ)), IsColimitDelta X (X.obj (0 : ℕ)) ι) ∧
      (∀ n : ℕ, X.map (tauGen n) = C.id (X.obj n))) ∧
    (∃ (η : ∀ (X : CatFunctor (OpCat Lambda) C) (_ : IsAllIso X),
        PSigma fun (hpow : endoPow C (X.obj (k - 1)) (X.map (tauGen (k - 1))) k = C.id (X.obj (k - 1))) =>
          CatIso (ActionCat C k)
            ⟨X.obj (k - 1), X.map (tauGen (k - 1)), hpow⟩
            (trivActionObj C k (X.obj (0 : ℕ)))),
      ∀ {X Y : CatFunctor (OpCat Lambda) C} (hX : IsAllIso X) (hY : IsAllIso Y)
        (α : CatNatTrans X Y),
        C.comp (α.app (0 : ℕ)) (η X hX).2.hom.1 = C.comp (η Y hY).2.hom.1 (α.app (k - 1))) := by
  refine ⟨fun X hX => ⟨⟨_, isAllIso_colimitDelta X hX⟩, isAllIso_tau_eq_id X hX⟩, ?_⟩
  let v0 : Lambda.Hom (0 : ℕ) (k - 1) := deltaToLambda.map (vertexDelta (k - 1) ⟨0, Nat.succ_pos _⟩)
  let s0 : Lambda.Hom (k - 1) (0 : ℕ) := deltaToLambda.map (constZeroDelta (k - 1))
  refine ⟨fun X hX =>
    ⟨by
      have ht : X.map (tauGen (k - 1)) = C.id (X.obj (k - 1)) := isAllIso_tau_eq_id X hX (k - 1)
      exact (congrArg (fun f => endoPow C (X.obj (k - 1)) f k) ht).trans (endoPow_id (X.obj (k - 1)) k),
     ⟨⟨X.map v0, by
        have ht : X.map (tauGen (k - 1)) = C.id (X.obj (k - 1)) := isAllIso_tau_eq_id X hX (k - 1)
        exact (C.id_comp _).trans ((C.comp_id _).symm.trans (congrArg (C.comp (X.map v0)) ht.symm))⟩,
      ⟨X.map s0, by
        have ht : X.map (tauGen (k - 1)) = C.id (X.obj (k - 1)) := isAllIso_tau_eq_id X hX (k - 1)
        exact (congrArg (fun f => C.comp f (X.map s0)) ht).trans ((C.id_comp _).trans (C.comp_id _).symm)⟩,
      Subtype.ext (isAllIso_vertex_constZero_inv X hX (k - 1) ⟨0, Nat.succ_pos _⟩).2,
      Subtype.ext (isAllIso_vertex_constZero_inv X hX (k - 1) ⟨0, Nat.succ_pos _⟩).1⟩⟩,
    fun hX hY α => α.nat v0⟩

/-! ## Section 3: Zihong Chen's Functor `j : KLambda k → Lambda` -/

private def blockSize {k : ℕ} (n : ZMod k → ℕ) (i : ℕ) : ℕ :=
  n (i : ZMod k) + 1

private def prefixSum {k : ℕ} (n : ZMod k → ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => prefixSum n t + blockSize n t

private def totalSize {k : ℕ} (n : ZMod k → ℕ) : ℕ :=
  prefixSum n k

private lemma prefixSum_mono {k : ℕ} (n : ZMod k → ℕ) :
    ∀ {a b : ℕ}, a ≤ b → prefixSum n a ≤ prefixSum n b := by
  intro a b hab
  induction hab with
  | refl => exact le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

private lemma totalSize_pos {k : ℕ} [NeZero k] (n : ZMod k → ℕ) :
    0 < totalSize n := by
  have hk : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
  have h1 : 0 < prefixSum n 1 := by
    change 0 < 0 + (n ((0 : ℕ) : ZMod k) + 1)
    omega
  exact Nat.lt_of_lt_of_le h1 (prefixSum_mono n hk)

private lemma blockSize_add_k {k : ℕ} (n : ZMod k → ℕ) (t : ℕ) :
    blockSize n (t + k) = blockSize n t := by
  change n (((t + k : ℕ) : ZMod k)) + 1 = n (t : ZMod k) + 1
  rw [Nat.cast_add, ZMod.natCast_self, add_zero]

private lemma prefixSum_add_k {k : ℕ} (n : ZMod k → ℕ) :
    ∀ t : ℕ, prefixSum n (t + k) = prefixSum n t + totalSize n
  | 0 => by simp [prefixSum, totalSize]
  | t + 1 => by
      have hidx : t + 1 + k = (t + k) + 1 := by omega
      rw [hidx]
      change prefixSum n (t + k) + blockSize n (t + k) =
        prefixSum n t + blockSize n t + totalSize n
      rw [prefixSum_add_k n t, blockSize_add_k n t]
      omega

private lemma prefixSum_add_mul_k {k : ℕ} (n : ZMod k → ℕ) (t : ℕ) :
    ∀ c : ℕ, prefixSum n (t + c * k) = prefixSum n t + c * totalSize n
  | 0 => by simp
  | c + 1 => by
      have h1 : t + (c + 1) * k = (t + c * k) + k := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      rw [h1, prefixSum_add_k n (t + c * k), prefixSum_add_mul_k n t c,
        Nat.add_mul, Nat.one_mul, Nat.add_assoc]

private def findBlockAux {k : ℕ} (n : ZMod k → ℕ) (r : ℕ) :
    ∀ m : ℕ, r < prefixSum n m →
      { t : ℕ // t < m ∧ prefixSum n t ≤ r ∧ r < prefixSum n (t + 1) }
  | 0, hr => False.elim (Nat.not_lt_zero r hr)
  | m + 1, hr =>
      if h : r < prefixSum n m then
        let res := findBlockAux n r m h
        ⟨res.1, Nat.lt_succ_of_lt res.2.1, res.2.2.1, res.2.2.2⟩
      else
        ⟨m, Nat.lt_succ_self m, Nat.le_of_not_lt h, hr⟩

private lemma findBlock_unique {k : ℕ} (n : ZMod k → ℕ) {r t₁ t₂ : ℕ}
    (h1a : prefixSum n t₁ ≤ r) (h1b : r < prefixSum n (t₁ + 1))
    (h2a : prefixSum n t₂ ≤ r) (h2b : r < prefixSum n (t₂ + 1)) :
    t₁ = t₂ := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hpm : prefixSum n (t₁ + 1) ≤ prefixSum n t₂ := prefixSum_mono n (Nat.succ_le_of_lt hlt)
    omega
  · have hpm : prefixSum n (t₂ + 1) ≤ prefixSum n t₁ := prefixSum_mono n (Nat.succ_le_of_lt hgt)
    omega

private lemma cast_zmod_add_val {k : ℕ} [NeZero k] (t : ℕ) (s : ZMod k) :
    ((t + s.val : ℕ) : ZMod k) = (t : ZMod k) + s := by
  rw [Nat.cast_add, ZMod.natCast_zmod_val]

private def jParaFun {k : ℕ} [NeZero k] {m n : ZMod k → ℕ}
    (f : KLambdaHom k m n) (x : ℤ) : ℤ :=
  let Nm : ℕ := totalSize m
  let Nn : ℕ := totalSize n
  have hNm : (0 : ℤ) < Nm := Int.natCast_pos.mpr (totalSize_pos m)
  let q : ℤ := x / (Nm : ℤ)
  let r : ℕ := (x % (Nm : ℤ)).toNat
  have hr : r < prefixSum m k := by
    have hlt : x % (Nm : ℤ) < Nm := Int.emod_lt_of_pos x hNm
    have hnn : 0 ≤ x % (Nm : ℤ) := Int.emod_nonneg x (ne_of_gt hNm)
    change (x % (Nm : ℤ)).toNat < Nm
    omega
  let blk := findBlockAux m r k hr
  let t : ℕ := blk.1
  let u : ℕ := r - prefixSum m t
  have hu : u < m (t : ZMod k) + 1 := by
    have h1 := blk.2.2.1
    have h2 := blk.2.2.2
    change r < prefixSum m t + (m (t : ZMod k) + 1) at h2
    omega
  q * (Nn : ℤ) + (prefixSum n (t + f.shift.val) : ℤ) +
    (((f.maps (t : ZMod k)).toFun ⟨u, hu⟩).val : ℤ)

private lemma jParaFun_eval {k : ℕ} [NeZero k] {m n : ZMod k → ℕ}
    (f : KLambdaHom k m n) (q : ℤ) (t : ℕ) (ht : t < k)
    (u : ℕ) (hu : u < m (t : ZMod k) + 1) :
    jParaFun f (q * (totalSize m : ℤ) + (prefixSum m t : ℤ) + (u : ℤ)) =
      q * (totalSize n : ℤ) + (prefixSum n (t + f.shift.val) : ℤ) +
        (((f.maps (t : ZMod k)).toFun ⟨u, hu⟩).val : ℤ) := by
  have hNm_pos : 0 < totalSize m := totalSize_pos m
  have hNm : (0 : ℤ) < totalSize m := Int.natCast_pos.mpr hNm_pos
  have hr_lt_nat : prefixSum m t + u < totalSize m := by
    have h1 : prefixSum m t + u < prefixSum m (t + 1) := by
      change prefixSum m t + u < prefixSum m t + (m (t : ZMod k) + 1)
      omega
    exact Nat.lt_of_lt_of_le h1 (prefixSum_mono m (Nat.succ_le_of_lt ht))
  have hr_nn : (0 : ℤ) ≤ (prefixSum m t : ℤ) + (u : ℤ) := by omega
  have hr_lt : (prefixSum m t : ℤ) + (u : ℤ) < (totalSize m : ℤ) := by omega
  have harg : q * (totalSize m : ℤ) + (prefixSum m t : ℤ) + (u : ℤ) =
      (totalSize m : ℤ) * q + ((prefixSum m t : ℤ) + (u : ℤ)) := by rw [mul_comm, add_assoc]
  have hdiv : (q * (totalSize m : ℤ) + (prefixSum m t : ℤ) + (u : ℤ)) / (totalSize m : ℤ) = q := by
    rw [harg, Int.mul_add_ediv_left _ _ (ne_of_gt hNm), Int.ediv_eq_zero_of_lt hr_nn hr_lt, add_zero]
  have hmod : (q * (totalSize m : ℤ) + (prefixSum m t : ℤ) + (u : ℤ)) % (totalSize m : ℤ) =
      (prefixSum m t : ℤ) + (u : ℤ) := by
    rw [harg, Int.mul_add_emod_self_left, Int.emod_eq_of_lt hr_nn hr_lt]
  have htoNat : ((q * (totalSize m : ℤ) + (prefixSum m t : ℤ) + (u : ℤ)) % (totalSize m : ℤ)).toNat =
      prefixSum m t + u := by
    rw [hmod]; omega
  unfold jParaFun
  dsimp only
  rw [hdiv]
  generalize_proofs hpf1 hpf2
  have hblk_eq : (findBlockAux m ((q * (totalSize m : ℤ) + (prefixSum m t : ℤ) + (u : ℤ)) % (totalSize m : ℤ)).toNat k hpf1).1 = t := by
    have h1 := (findBlockAux m _ k hpf1).2.2.1
    have h2 := (findBlockAux m _ k hpf1).2.2.2
    apply findBlock_unique m h1 h2
    · rw [htoNat]; omega
    · rw [htoNat]; change prefixSum m t + u < prefixSum m t + (m (t : ZMod k) + 1); omega
  have hu_eq : ((q * (totalSize m : ℤ) + (prefixSum m t : ℤ) + (u : ℤ)) % (totalSize m : ℤ)).toNat -
      prefixSum m (findBlockAux m _ k hpf1).1 = u := by
    have h1 : prefixSum m (findBlockAux m _ k hpf1).1 = prefixSum m t := congrArg (prefixSum m) hblk_eq
    omega
  have hterm : (prefixSum n ((findBlockAux m _ k hpf1).1 + f.shift.val) : ℤ) +
      (((f.maps ((findBlockAux m _ k hpf1).1 : ZMod k)).toFun ⟨_, hpf2⟩).val : ℤ) =
      (prefixSum n (t + f.shift.val) : ℤ) + (((f.maps (t : ZMod k)).toFun ⟨u, hu⟩).val : ℤ) := by
    have haux : ∀ (t₁ t₂ : ℕ) (hteq : t₁ = t₂) (i₁ : Fin (m (t₁ : ZMod k) + 1)) (i₂ : Fin (m (t₂ : ZMod k) + 1)),
        i₁.val = i₂.val →
        (prefixSum n (t₁ + f.shift.val) : ℤ) + (((f.maps (t₁ : ZMod k)).toFun i₁).val : ℤ) =
        (prefixSum n (t₂ + f.shift.val) : ℤ) + (((f.maps (t₂ : ZMod k)).toFun i₂).val : ℤ) := by
      intro t₁ t₂ hteq i₁ i₂ hi; subst hteq; rw [Fin.ext hi]
    exact haux _ t hblk_eq _ _ hu_eq
  omega

private lemma int_block_decomp {k : ℕ} [NeZero k] (m : ZMod k → ℕ) (x : ℤ) :
    ∃ (q : ℤ) (t : ℕ) (_ : t < k) (u : ℕ) (_ : u < m (t : ZMod k) + 1),
      x = q * (totalSize m : ℤ) + (prefixSum m t : ℤ) + (u : ℤ) := by
  have hNm_pos : 0 < totalSize m := totalSize_pos m
  have hNm : (0 : ℤ) < totalSize m := Int.natCast_pos.mpr hNm_pos
  have hnn : 0 ≤ x % (totalSize m : ℤ) := Int.emod_nonneg x (ne_of_gt hNm)
  have hlt : x % (totalSize m : ℤ) < totalSize m := Int.emod_lt_of_pos x hNm
  have hr : (x % (totalSize m : ℤ)).toNat < prefixSum m k := by
    change (x % (totalSize m : ℤ)).toNat < totalSize m; omega
  let blk := findBlockAux m (x % (totalSize m : ℤ)).toNat k hr
  have hu : (x % (totalSize m : ℤ)).toNat - prefixSum m blk.1 < m (blk.1 : ZMod k) + 1 := by
    have h1 := blk.2.2.1; have h2 := blk.2.2.2
    change _ < prefixSum m blk.1 + (m (blk.1 : ZMod k) + 1) at h2; omega
  refine ⟨x / (totalSize m : ℤ), blk.1, blk.2.1, (x % (totalSize m : ℤ)).toNat - prefixSum m blk.1, hu, ?_⟩
  have hdiv := Int.emod_add_mul_ediv x (totalSize m : ℤ)
  rw [mul_comm] at hdiv
  have h1 := blk.2.2.1
  omega

private def jParaMap {k : ℕ} [NeZero k] {m n : ZMod k → ℕ}
    (f : KLambdaHom k m n) : ParaMap (totalSize m - 1) (totalSize n - 1) where
  toFun := jParaFun f
  monotone x y hxy := by
    rcases int_block_decomp m x with ⟨qx, tx, htx, ux, hux, hx⟩
    rcases int_block_decomp m y with ⟨qy, ty, hty, uy, huy, hy⟩
    rw [hx, hy, jParaFun_eval f qx tx htx ux hux, jParaFun_eval f qy ty hty uy huy]
    have hNm_pos : 0 < totalSize m := totalSize_pos m
    have hrx_lt : prefixSum m tx + ux < totalSize m := by
      have h1 : prefixSum m tx + ux < prefixSum m (tx + 1) := by
        change prefixSum m tx + ux < prefixSum m tx + (m (tx : ZMod k) + 1); omega
      exact Nat.lt_of_lt_of_le h1 (prefixSum_mono m (Nat.succ_le_of_lt htx))
    have hry_lt : prefixSum m ty + uy < totalSize m := by
      have h1 : prefixSum m ty + uy < prefixSum m (ty + 1) := by
        change prefixSum m ty + uy < prefixSum m ty + (m (ty : ZMod k) + 1); omega
      exact Nat.lt_of_lt_of_le h1 (prefixSum_mono m (Nat.succ_le_of_lt hty))
    have hfx_lt : ((f.maps (tx : ZMod k)).toFun ⟨ux, hux⟩).val < blockSize n (tx + f.shift.val) := by
      have hlt := ((f.maps (tx : ZMod k)).toFun ⟨ux, hux⟩).isLt
      change _ < n (((tx + f.shift.val : ℕ) : ZMod k)) + 1
      rw [cast_zmod_add_val]
      exact hlt
    have hstep : prefixSum n (tx + f.shift.val) + blockSize n (tx + f.shift.val) =
        prefixSum n (tx + f.shift.val + 1) := rfl
    have hqle : qx ≤ qy := by
      by_contra hgt
      have h1 : qy + 1 ≤ qx := by omega
      have hmul : (qy + 1) * (totalSize m : ℤ) ≤ qx * (totalSize m : ℤ) :=
        Int.mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg _)
      rw [add_mul, one_mul] at hmul
      omega
    by_cases hq : qx = qy
    · subst hq
      have hrem : prefixSum m tx + ux ≤ prefixSum m ty + uy := by omega
      by_cases ht : tx = ty
      · subst ht
        have hule : ux ≤ uy := by omega
        have hfm : ((f.maps (tx : ZMod k)).toFun ⟨ux, hux⟩).val ≤
            ((f.maps (tx : ZMod k)).toFun ⟨uy, huy⟩).val :=
          (f.maps (tx : ZMod k)).monotone ⟨ux, hux⟩ ⟨uy, huy⟩ hule
        omega
      · have htx_lt_ty : tx < ty := by
          by_contra hge
          have hgt : ty < tx := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hge) (Ne.symm ht)
          have hpm : prefixSum m (ty + 1) ≤ prefixSum m tx := prefixSum_mono m (Nat.succ_le_of_lt hgt)
          have h2 : prefixSum m ty + uy < prefixSum m (ty + 1) := by
            change prefixSum m ty + uy < prefixSum m ty + (m (ty : ZMod k) + 1); omega
          omega
        have hpm : prefixSum n (tx + f.shift.val + 1) ≤ prefixSum n (ty + f.shift.val) :=
          prefixSum_mono n (by omega)
        omega
    · have hqlt : qx + 1 ≤ qy := by omega
      have hmul : (qx + 1) * (totalSize n : ℤ) ≤ qy * (totalSize n : ℤ) :=
        Int.mul_le_mul_of_nonneg_right hqlt (Int.natCast_nonneg _)
      rw [add_mul, one_mul] at hmul
      have hpm1 : prefixSum n (tx + f.shift.val + 1) ≤ prefixSum n (k + f.shift.val) :=
        prefixSum_mono n (by omega)
      have hpm2 : prefixSum n (k + f.shift.val) = totalSize n + prefixSum n f.shift.val := by
        rw [Nat.add_comm, prefixSum_add_k, Nat.add_comm]
      have hpm3 : prefixSum n f.shift.val ≤ prefixSum n (ty + f.shift.val) :=
        prefixSum_mono n (Nat.le_add_left _ _)
      omega
  periodic x := by
    have hNm_eq : totalSize m - 1 + 1 = totalSize m := Nat.sub_add_cancel (totalSize_pos m)
    have hNn_eq : totalSize n - 1 + 1 = totalSize n := Nat.sub_add_cancel (totalSize_pos n)
    rw [hNm_eq, hNn_eq]
    rcases int_block_decomp m x with ⟨q, t, ht, u, hu, hx⟩
    have hx' : x + (totalSize m : ℤ) = (q + 1) * (totalSize m : ℤ) + (prefixSum m t : ℤ) + (u : ℤ) := by
      rw [hx, add_mul, one_mul]; omega
    rw [hx', jParaFun_eval f (q + 1) t ht u hu, hx, jParaFun_eval f q t ht u hu, add_mul, one_mul]
    omega

private lemma jFunctor_map_id {k : ℕ} [NeZero k] (n : ZMod k → ℕ) :
    Quotient.mk (cyclicSetoid (totalSize n - 1) (totalSize n - 1)) (jParaMap ((KLambda k).id n)) =
      Lambda.id (totalSize n - 1) := by
  refine Quotient.sound ⟨0, fun x => ?_⟩
  rcases int_block_decomp n x with ⟨q, t, ht, u, hu, hx⟩
  change x = jParaFun ((KLambda k).id n) x + 0 * (totalSize n - 1 + 1 : ℕ)
  rw [hx, jParaFun_eval ((KLambda k).id n) q t ht u hu, zero_mul, add_zero]
  have hsh : ((KLambda k).id n).shift.val = 0 := ZMod.val_zero
  have hcast : ∀ {a b b' : ℕ} (hb : b = b') (w : DeltaMap a b) (i : Fin (a + 1)),
      ((w.cast hb).toFun i).val = (w.toFun i).val := by intro _ _ _ hb _ _; subst hb; rfl
  have hval : ((((KLambda k).id n).maps (t : ZMod k)).toFun ⟨u, hu⟩).val = u := by
    change (((DeltaMap.id (n (t : ZMod k))).cast _).toFun ⟨u, hu⟩).val = u
    exact hcast _ (DeltaMap.id (n (t : ZMod k))) ⟨u, hu⟩
  rw [hsh, add_zero, hval]

private lemma jFunctor_map_comp {k : ℕ} [NeZero k] {l m n : ZMod k → ℕ}
    (g : KLambdaHom k m n) (f : KLambdaHom k l m) :
    Quotient.mk (cyclicSetoid (totalSize l - 1) (totalSize n - 1))
      (jParaMap ((KLambda k).comp g f)) =
    Lambda.comp (Quotient.mk (cyclicSetoid (totalSize m - 1) (totalSize n - 1)) (jParaMap g))
      (Quotient.mk (cyclicSetoid (totalSize l - 1) (totalSize m - 1)) (jParaMap f)) := by
  have hk_pos : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  let c : ℕ := (f.shift.val + g.shift.val) / k
  have hshift_eq : f.shift.val + g.shift.val = (f.shift + g.shift).val + c * k := by
    have hmod := ZMod.val_add f.shift g.shift
    have hdiv := Nat.div_add_mod (f.shift.val + g.shift.val) k
    rw [hmod]
    change f.shift.val + g.shift.val = (f.shift.val + g.shift.val) % k + ((f.shift.val + g.shift.val) / k) * k
    rw [Nat.mul_comm]
    omega
  refine Quotient.sound ⟨(c : ℤ), fun x => ?_⟩
  have hNn_eq : totalSize n - 1 + 1 = totalSize n := Nat.sub_add_cancel (totalSize_pos n)
  rcases int_block_decomp l x with ⟨q, t, ht, u, hu, hx⟩
  let d : ℕ := (t + f.shift.val) / k
  let t' : ℕ := (t + f.shift.val) % k
  have ht'_lt : t' < k := Nat.mod_lt _ hk_pos
  have hts : t + f.shift.val = t' + d * k := by
    have hdiv := Nat.div_add_mod (t + f.shift.val) k
    change t + f.shift.val = (t + f.shift.val) % k + ((t + f.shift.val) / k) * k
    rw [Nat.mul_comm]
    omega
  have ht'_zmod : (t' : ZMod k) = (t : ZMod k) + f.shift := by
    have h1 : ((t + f.shift.val : ℕ) : ZMod k) = (t' : ZMod k) := by
      rw [hts, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
    rw [← h1, cast_zmod_add_val]
  let fu_val : ℕ := ((f.maps (t : ZMod k)).toFun ⟨u, hu⟩).val
  have hfu_lt : fu_val < m (t' : ZMod k) + 1 := by
    rw [ht'_zmod]; exact ((f.maps (t : ZMod k)).toFun ⟨u, hu⟩).isLt
  have hstep_f : jParaFun f x =
      (q + (d : ℤ)) * (totalSize m : ℤ) + (prefixSum m t' : ℤ) + (fu_val : ℤ) := by
    rw [hx, jParaFun_eval f q t ht u hu, hts, prefixSum_add_mul_k m t' d,
      Nat.cast_add, Nat.cast_mul, add_mul]
    omega
  change jParaFun g (jParaFun f x) =
    jParaFun ((KLambda k).comp g f) x + (c : ℤ) * (totalSize n - 1 + 1 : ℕ)
  rw [hstep_f, jParaFun_eval g (q + (d : ℤ)) t' ht'_lt fu_val hfu_lt,
    hx, jParaFun_eval ((KLambda k).comp g f) q t ht u hu, hNn_eq]
  have hcast : ∀ {a b b' : ℕ} (hb : b = b') (w : DeltaMap a b) (i : Fin (a + 1)),
      ((w.cast hb).toFun i).val = (w.toFun i).val := by intro _ _ _ hb _ _; subst hb; rfl
  have hg_val_eq : ((g.maps (t' : ZMod k)).toFun ⟨fu_val, hfu_lt⟩).val =
      ((((KLambda k).comp g f).maps (t : ZMod k)).toFun ⟨u, hu⟩).val := by
    have hc := hcast (congrArg n (add_assoc (t : ZMod k) f.shift g.shift))
      (DeltaMap.comp (g.maps ((t : ZMod k) + f.shift)) (f.maps (t : ZMod k))) ⟨u, hu⟩
    have happly : ∀ {a b : ZMod k} (hab : a = b) (i : Fin (m a + 1)) (j : Fin (m b + 1)),
        i.val = j.val → ((g.maps a).toFun i).val = ((g.maps b).toFun j).val := by
      intro a b hab i j hij; subst hab; rw [Fin.ext hij]
    exact (happly ht'_zmod ⟨fu_val, hfu_lt⟩ ((f.maps (t : ZMod k)).toFun ⟨u, hu⟩) rfl).trans hc.symm
  rw [hg_val_eq]
  have hps_eq : prefixSum n (t' + g.shift.val) + d * totalSize n =
      prefixSum n (t + (f.shift + g.shift).val) + c * totalSize n := by
    rw [← prefixSum_add_mul_k n (t' + g.shift.val) d,
      ← prefixSum_add_mul_k n (t + (f.shift + g.shift).val) c]
    congr 1
    omega
  change (q + (d : ℤ)) * (totalSize n : ℤ) + (prefixSum n (t' + g.shift.val) : ℤ) + _ =
    q * (totalSize n : ℤ) + (prefixSum n (t + (f.shift + g.shift).val) : ℤ) + _ + (c : ℤ) * (totalSize n : ℤ)
  rw [add_mul]
  omega

private def jFunctor (k : ℕ) [NeZero k] : CatFunctor (KLambda k) Lambda where
  obj (n : ZMod k → ℕ) := totalSize n - 1
  map {m n : ZMod k → ℕ} (f : KLambdaHom k m n) := Quotient.mk (cyclicSetoid _ _) (jParaMap f)
  map_id (n : ZMod k → ℕ) := jFunctor_map_id n
  map_comp {l m n : ZMod k → ℕ} (g : KLambdaHom k m n) (f : KLambdaHom k l m) :=
    jFunctor_map_comp g f

private lemma prefixSum_zero_obj (k : ℕ) :
    ∀ t : ℕ, prefixSum (fun (_ : ZMod k) => (0 : ℕ)) t = t
  | 0 => rfl
  | t + 1 => by
      change prefixSum (fun (_ : ZMod k) => (0 : ℕ)) t + (0 + 1) = t + 1
      rw [prefixSum_zero_obj k t]

private lemma section3 (k : ℕ) [NeZero k] :
    ∃ (j : CatFunctor (KLambda k) Lambda) (h0 : j.obj (fun (_ : ZMod k) => (0 : ℕ)) = k - 1),
      j.map (kLambdaGen k) =
        Lambda.comp (eqToHom h0.symm) (Lambda.comp (tauGen (k - 1)) (eqToHom h0)) := by
  have htot : totalSize (fun (_ : ZMod k) => (0 : ℕ)) = k := prefixSum_zero_obj k k
  have h0 : (jFunctor k).obj (fun (_ : ZMod k) => (0 : ℕ)) = k - 1 := by
    change totalSize (fun (_ : ZMod k) => (0 : ℕ)) - 1 = k - 1
    rw [htot]
  refine ⟨jFunctor k, h0, ?_⟩
  by_cases hk1 : k = 1
  · subst hk1
    refine lambda_eqToHom_conj_rel h0 (jParaMap (kLambdaGen 1)) (ParaMap.shift 0) ⟨1, fun x => ?_⟩
    have hsh : (kLambdaGen 1).shift.val = 0 :=
      Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (ZMod.val_lt _))
    have hx : x * (totalSize (fun (_ : ZMod 1) => (0 : ℕ)) : ℤ) +
        (prefixSum (fun (_ : ZMod 1) => (0 : ℕ)) 0 : ℤ) + ((0 : ℕ) : ℤ) = x := by
      rw [htot]; simp [prefixSum]
    have hev := jParaFun_eval (kLambdaGen 1) x 0 Nat.zero_lt_one 0 Nat.zero_lt_one
    rw [hx] at hev
    change x + 1 = jParaFun (kLambdaGen 1) x + 1 * (0 + 1 : ℕ)
    rw [hev, htot, hsh]
    change x + 1 = x * (1 : ℕ) + (prefixSum (fun (_ : ZMod 1) => (0 : ℕ)) 0 : ℤ) + (0 : ℕ) + 1 * (0 + 1 : ℕ)
    simp [prefixSum]
  · have hk_gt : 1 < k := by have := Nat.pos_of_ne_zero (NeZero.ne k); omega
    refine lambda_eqToHom_conj_rel h0 (jParaMap (kLambdaGen k)) (ParaMap.shift (k - 1)) ⟨0, fun x => ?_⟩
    have hk_pos : (0 : ℤ) < k := Int.natCast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
    have hrx_nn : 0 ≤ x % (k : ℤ) := Int.emod_nonneg x (ne_of_gt hk_pos)
    have hrx_lt : x % (k : ℤ) < k := Int.emod_lt_of_pos x hk_pos
    have ht : (x % (k : ℤ)).toNat < k := by omega
    have hdiv := Int.emod_add_mul_ediv x (k : ℤ)
    rw [mul_comm] at hdiv
    have hx_decomp : x = (x / (k : ℤ)) * (totalSize (fun (_ : ZMod k) => (0 : ℕ)) : ℤ) +
        (prefixSum (fun (_ : ZMod k) => (0 : ℕ)) (x % (k : ℤ)).toNat : ℤ) + ((0 : ℕ) : ℤ) := by
      rw [htot, prefixSum_zero_obj]; omega
    have hev := jParaFun_eval (kLambdaGen k) (x / (k : ℤ)) (x % (k : ℤ)).toNat ht 0 Nat.zero_lt_one
    rw [← hx_decomp] at hev
    have hsh : (kLambdaGen k).shift.val = 1 :=
      (ZMod.val_one_eq_one_mod k).trans (Nat.mod_eq_of_lt hk_gt)
    have hval : (((kLambdaGen k).maps ((x % (k : ℤ)).toNat : ZMod k)).toFun ⟨0, Nat.zero_lt_one⟩).val = 0 := rfl
    change x + 1 = jParaFun (kLambdaGen k) x + 0 * (k - 1 + 1 : ℕ)
    rw [hev, htot, prefixSum_zero_obj, hsh, hval, zero_mul, add_zero]
    omega

/-! ## Section 4: Strict Symmetric Monoidal Category & Cyclic Bar Complex -/

private lemma braid_eq_id_of_mul_iso (M : StrictSymMonCat) (A : MonoidObj M)
    (inv : M.cat.Hom A.obj (M.tensorObj A.obj A.obj))
    (hinv1 : M.cat.comp inv A.mul = M.cat.id (M.tensorObj A.obj A.obj))
    (_hinv2 : M.cat.comp A.mul inv = M.cat.id A.obj) :
    M.braid A.obj A.obj = M.cat.id (M.tensorObj A.obj A.obj) := by
  have hleft : M.tensorHom A.one (M.cat.id A.obj) =
      M.cat.comp inv (eqToHom (M.unit_tensorObj A.obj)) := by
    calc
      M.tensorHom A.one (M.cat.id A.obj)
          = M.cat.comp (M.cat.id _) (M.tensorHom A.one (M.cat.id A.obj)) := (M.cat.id_comp _).symm
      _ = M.cat.comp (M.cat.comp inv A.mul) (M.tensorHom A.one (M.cat.id A.obj)) := by rw [hinv1]
      _ = M.cat.comp inv (M.cat.comp A.mul (M.tensorHom A.one (M.cat.id A.obj))) := M.cat.comp_assoc _ _ _
      _ = M.cat.comp inv (eqToHom (M.unit_tensorObj A.obj)) := by rw [A.one_mul]
  have hright : M.tensorHom (M.cat.id A.obj) A.one =
      M.cat.comp inv (eqToHom (M.tensorObj_unit A.obj)) := by
    calc
      M.tensorHom (M.cat.id A.obj) A.one
          = M.cat.comp (M.cat.id _) (M.tensorHom (M.cat.id A.obj) A.one) := (M.cat.id_comp _).symm
      _ = M.cat.comp (M.cat.comp inv A.mul) (M.tensorHom (M.cat.id A.obj) A.one) := by rw [hinv1]
      _ = M.cat.comp inv (M.cat.comp A.mul (M.tensorHom (M.cat.id A.obj) A.one)) := M.cat.comp_assoc _ _ _
      _ = M.cat.comp inv (eqToHom (M.tensorObj_unit A.obj)) := by rw [A.mul_one]
  have hnat := M.braid_natural A.one (M.cat.id A.obj)
  rw [hleft, hright, M.cat.comp_assoc, M.braid_unit_left] at hnat
  calc
    M.braid A.obj A.obj
        = M.cat.comp (M.braid A.obj A.obj) (M.cat.id _) := (M.cat.comp_id _).symm
    _ = M.cat.comp (M.braid A.obj A.obj)
          (M.cat.comp (M.cat.comp inv (eqToHom (M.unit_tensorObj A.obj)))
            (M.cat.comp (eqToHom (M.unit_tensorObj A.obj).symm) A.mul)) := by
          rw [M.cat.comp_assoc inv, ← M.cat.comp_assoc (eqToHom (M.unit_tensorObj A.obj)),
            eqToHom_symm_comp, M.cat.id_comp, hinv1]
    _ = M.cat.comp (M.cat.comp (M.braid A.obj A.obj) (M.cat.comp inv (eqToHom (M.unit_tensorObj A.obj))))
          (M.cat.comp (eqToHom (M.unit_tensorObj A.obj).symm) A.mul) := (M.cat.comp_assoc _ _ _).symm
    _ = M.cat.comp (M.cat.comp inv (eqToHom (M.unit_tensorObj A.obj)))
          (M.cat.comp (eqToHom (M.unit_tensorObj A.obj).symm) A.mul) := by rw [hnat]
    _ = M.cat.id (M.tensorObj A.obj A.obj) := by
          rw [M.cat.comp_assoc inv, ← M.cat.comp_assoc (eqToHom (M.unit_tensorObj A.obj)),
            eqToHom_symm_comp, M.cat.id_comp, hinv1]

private lemma bubbleRight_eq_id (M : StrictSymMonCat) (A : M.cat.Obj)
    (hb : M.braid A A = M.cat.id (M.tensorObj A A)) :
    ∀ k : ℕ, bubbleRight M A k = M.cat.id (tensorPow M A (k + 1))
  | 0 => rfl
  | k + 1 => by
      change M.cat.comp (M.tensorHom (bubbleRight M A k) (M.cat.id A))
        (M.cat.comp (eqToHom (M.tensorObj_assoc (tensorPow M A k) A A).symm)
          (M.cat.comp (M.tensorHom (M.cat.id (tensorPow M A k)) (M.braid A A))
            (eqToHom (M.tensorObj_assoc (tensorPow M A k) A A)))) = _
      rw [bubbleRight_eq_id M A hb k, hb, M.tensorHom_id, M.tensorHom_id,
        M.cat.id_comp, M.cat.id_comp]
      exact eqToHom_comp_symm (M.tensorObj_assoc (tensorPow M A k) A A)

private def iterMulInv (M : StrictSymMonCat) (A : MonoidObj M)
    (inv : M.cat.Hom A.obj (M.tensorObj A.obj A.obj)) :
    ∀ k : ℕ, M.cat.Hom A.obj (tensorPow M A.obj (k + 1))
  | 0 => eqToHom (M.unit_tensorObj A.obj).symm
  | k + 1 => M.cat.comp (M.tensorHom (iterMulInv M A inv k) (M.cat.id A.obj)) inv

private lemma iterMul_inv_laws (M : StrictSymMonCat) (A : MonoidObj M)
    (inv : M.cat.Hom A.obj (M.tensorObj A.obj A.obj))
    (hinv1 : M.cat.comp inv A.mul = M.cat.id (M.tensorObj A.obj A.obj))
    (hinv2 : M.cat.comp A.mul inv = M.cat.id A.obj) :
    ∀ k : ℕ,
      M.cat.comp (iterMulInv M A inv k) (iterMul M A k) = M.cat.id (tensorPow M A.obj (k + 1)) ∧
      M.cat.comp (iterMul M A k) (iterMulInv M A inv k) = M.cat.id A.obj
  | 0 => ⟨eqToHom_comp_symm _, eqToHom_symm_comp _⟩
  | k + 1 => by
      rcases iterMul_inv_laws M A inv hinv1 hinv2 k with ⟨ih1, ih2⟩
      constructor
      · change M.cat.comp (M.cat.comp (M.tensorHom (iterMulInv M A inv k) (M.cat.id A.obj)) inv)
          (M.cat.comp A.mul (M.tensorHom (iterMul M A k) (M.cat.id A.obj))) = _
        rw [M.cat.comp_assoc, ← M.cat.comp_assoc inv, hinv1, M.cat.id_comp,
          ← M.tensorHom_comp, ih1, M.cat.id_comp, M.tensorHom_id]
        rfl
      · change M.cat.comp (M.cat.comp A.mul (M.tensorHom (iterMul M A k) (M.cat.id A.obj)))
          (M.cat.comp (M.tensorHom (iterMulInv M A inv k) (M.cat.id A.obj)) inv) = _
        rw [M.cat.comp_assoc, ← M.cat.comp_assoc (M.tensorHom (iterMul M A k) (M.cat.id A.obj)),
          ← M.tensorHom_comp, ih2, M.cat.id_comp, M.tensorHom_id, M.cat.id_comp, hinv2]

private def cyclicBarFunctor (M : StrictSymMonCat) (A : MonoidObj M)
    (inv : M.cat.Hom A.obj (M.tensorObj A.obj A.obj))
    (hinv1 : M.cat.comp inv A.mul = M.cat.id (M.tensorObj A.obj A.obj))
    (hinv2 : M.cat.comp A.mul inv = M.cat.id A.obj) :
    CatFunctor (OpCat Lambda) M.cat where
  obj (n : ℕ) := tensorPow M A.obj (n + 1)
  map {m n : ℕ} _ := M.cat.comp (iterMulInv M A inv n) (iterMul M A m)
  map_id (n : ℕ) := (iterMul_inv_laws M A inv hinv1 hinv2 n).1
  map_comp {l m n : ℕ} _ _ := by
    rw [M.cat.comp_assoc, ← M.cat.comp_assoc (iterMul M A m),
      (iterMul_inv_laws M A inv hinv1 hinv2 m).2, M.cat.id_comp]

private lemma section4 (M : StrictSymMonCat) (A : MonoidObj M)
    (hm : ∃ inv : M.cat.Hom A.obj (M.tensorObj A.obj A.obj),
      M.cat.comp inv A.mul = M.cat.id (M.tensorObj A.obj A.obj) ∧
      M.cat.comp A.mul inv = M.cat.id A.obj)
    (k : ℕ) [NeZero k] :
    M.braid A.obj A.obj = M.cat.id (M.tensorObj A.obj A.obj) ∧
    bubbleRight M A.obj (k - 1) = M.cat.id (tensorPow M A.obj (k - 1 + 1)) ∧
    (∃ inv : M.cat.Hom A.obj (tensorPow M A.obj (k - 1 + 1)),
      M.cat.comp inv (iterMul M A (k - 1)) = M.cat.id (tensorPow M A.obj (k - 1 + 1)) ∧
      M.cat.comp (iterMul M A (k - 1)) inv = M.cat.id A.obj) ∧
    ∃ (Bcyc : CatFunctor (OpCat Lambda) M.cat)
      (hpow : endoPow M.cat (tensorPow M A.obj (k - 1 + 1)) (bubbleRight M A.obj (k - 1)) k =
        M.cat.id (tensorPow M A.obj (k - 1 + 1)))
      (iso : CatIso (ActionCat M.cat k)
        ⟨tensorPow M A.obj (k - 1 + 1), bubbleRight M A.obj (k - 1), hpow⟩
        (trivActionObj M.cat k A.obj)),
      (∀ n : ℕ, Bcyc.obj n = tensorPow M A.obj (n + 1)) ∧
      (∀ n : ℕ, ∃ hn : Bcyc.obj n = tensorPow M A.obj (n + 1),
        Bcyc.map (tauGen n) =
          M.cat.comp (eqToHom hn.symm) (M.cat.comp (bubbleRight M A.obj n) (eqToHom hn))) ∧
      IsAllIso Bcyc ∧
      iso.hom.1 = iterMul M A (k - 1) := by
  rcases hm with ⟨inv, hinv1, hinv2⟩
  have hb := braid_eq_id_of_mul_iso M A inv hinv1 hinv2
  have hbub : ∀ n, bubbleRight M A.obj n = M.cat.id (tensorPow M A.obj (n + 1)) :=
    bubbleRight_eq_id M A.obj hb
  have hpow : endoPow M.cat (tensorPow M A.obj (k - 1 + 1)) (bubbleRight M A.obj (k - 1)) k =
      M.cat.id (tensorPow M A.obj (k - 1 + 1)) := by
    rw [hbub (k - 1), endoPow_id]
  let Bcyc := cyclicBarFunctor M A inv hinv1 hinv2
  let laws := iterMul_inv_laws M A inv hinv1 hinv2
  refine ⟨hb, hbub (k - 1), ⟨iterMulInv M A inv (k - 1), laws (k - 1)⟩, Bcyc, hpow,
    ⟨⟨iterMul M A (k - 1), by
      change M.cat.comp (M.cat.id A.obj) (iterMul M A (k - 1)) =
        M.cat.comp (iterMul M A (k - 1)) (bubbleRight M A.obj (k - 1))
      rw [hbub (k - 1), M.cat.id_comp, M.cat.comp_id]⟩,
     ⟨iterMulInv M A inv (k - 1), by
      change M.cat.comp (bubbleRight M A.obj (k - 1)) (iterMulInv M A inv (k - 1)) =
        M.cat.comp (iterMulInv M A inv (k - 1)) (M.cat.id A.obj)
      rw [hbub (k - 1), M.cat.id_comp, M.cat.comp_id]⟩,
     Subtype.ext (laws (k - 1)).1,
     Subtype.ext (laws (k - 1)).2⟩,
    fun _ => rfl,
    fun n => ⟨rfl,
      (laws n).1.trans ((hbub n).symm.trans ((M.cat.id_comp _).trans (M.cat.comp_id _)).symm)⟩,
    fun {m n : ℕ} _ => ⟨M.cat.comp (iterMulInv M A inv m) (iterMul M A n),
      by
        change M.cat.comp (M.cat.comp (iterMulInv M A inv m) (iterMul M A n))
          (M.cat.comp (iterMulInv M A inv n) (iterMul M A m)) = _
        rw [M.cat.comp_assoc, ← M.cat.comp_assoc (iterMul M A n), (laws n).2, M.cat.id_comp, (laws m).1]; rfl,
      by
        change M.cat.comp (M.cat.comp (iterMulInv M A inv n) (iterMul M A m))
          (M.cat.comp (iterMulInv M A inv m) (iterMul M A n)) = _
        rw [M.cat.comp_assoc, ← M.cat.comp_assoc (iterMul M A m), (laws m).2, M.cat.id_comp, (laws n).1]; rfl⟩,
    rfl⟩

end OMA.S_mo_462401.Proof

theorem OMA.solution : type_of% @OMA.S_mo_462401.main := by
  refine ⟨fun k _ => OMA.S_mo_462401.Proof.section1 k,
    fun k _ C => OMA.S_mo_462401.Proof.section2 k C,
    fun k _ => OMA.S_mo_462401.Proof.section3 k,
    fun M A hm k _ => OMA.S_mo_462401.Proof.section4 M A hm k⟩
