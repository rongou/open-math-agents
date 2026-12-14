import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 498672: The Drinfeld-center of the category of Hopf algebra (co)modules

For any Hopf algebra A over a commutative ring k (of arbitrary, possibly
infinite, dimension):
1. The right Drinfeld center Z_r(M_A) of the monoidal category M_A of all right
   A-modules is canonically isomorphic as a braided monoidal category to the
   category of left-comodule right-module Yetter-Drinfeld modules (without
   requiring a bijective antipode).
2. The left Drinfeld center Z_l(M^A) of the monoidal category M^A of all right
   A-comodules is canonically isomorphic as a braided monoidal category to the
   category of left-module right-comodule Yetter-Drinfeld modules (without
   requiring a bijective antipode).
3. When A has a bijective antipode (still of arbitrary, possibly infinite,
   dimension), the left Drinfeld center Z_l(M_A), the right-right
   Yetter-Drinfeld category YD^A_A, and the right Drinfeld center Z_r(M^A) are
   all canonically isomorphic as braided monoidal categories.
4. Non-degenerate witnesses:
   - An explicit infinite-rank Hopf algebra Z[Z] over Z with bijective antipode
     carrying a nontrivial Yetter-Drinfeld module whose Drinfeld braiding
     differs from the symmetric flip.
   - Regular right module + regular right comodule on Z[Z] failing the
     Yetter-Drinfeld compatibility law.
   - A Yetter-Drinfeld module over the monoid bialgebra Z[N] (lacking an
     antipode) whose induced half-braiding has no right inverse.
-/

namespace OMA.S_mo_498672

-- ============================================================================
-- Section 1: Commutative Rings, Modules, Linear Maps, and Tensor Products
-- ============================================================================

structure CRing where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

structure KMod (k : CRing) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : k.Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero
  add_comm : ∀ x y, add x y = add y x
  one_smul : ∀ x, smul k.one x = x
  mul_smul : ∀ r s x, smul (k.mul r s) x = smul r (smul s x)
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (k.add r s) x = add (smul r x) (smul s x)

def KMod.self (k : CRing) : KMod k where
  Carrier := k.Carrier
  zero := k.zero
  add := k.add
  neg := k.neg
  smul := k.mul
  add_assoc := k.add_assoc
  zero_add := k.zero_add
  add_left_neg := k.add_left_neg
  add_comm := k.add_comm
  one_smul := k.one_mul
  mul_smul := k.mul_assoc
  smul_add := k.left_distrib
  add_smul := fun r s x => by
    rw [k.mul_comm (k.add r s) x, k.left_distrib, k.mul_comm x r, k.mul_comm x s]

structure LinMap {k : CRing} (M N : KMod k) where
  toFun : M.Carrier → N.Carrier
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = N.smul r (toFun x)

def LinMap.id {k : CRing} (M : KMod k) : LinMap M M where
  toFun := fun x => x
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

def LinMap.comp {k : CRing} {M N P : KMod k} (g : LinMap N P) (f : LinMap M N) : LinMap M P where
  toFun := fun x => g.toFun (f.toFun x)
  map_add := fun x y => by rw [f.map_add, g.map_add]
  map_smul := fun r x => by rw [f.map_smul, g.map_smul]

def LinMap.homMod {k : CRing} (M N : KMod k) : KMod k where
  Carrier := LinMap M N
  zero := {
    toFun := fun _ => N.zero
    map_add := fun _ _ => (N.zero_add N.zero).symm
    map_smul := fun r _ => by
      have h1 := N.smul_add r N.zero N.zero
      rw [N.zero_add] at h1
      have h2 := congrArg (N.add (N.neg (N.smul r N.zero))) h1
      rw [N.add_left_neg, ← N.add_assoc, N.add_left_neg, N.zero_add] at h2
      exact h2
  }
  add := fun f g => {
    toFun := fun x => N.add (f.toFun x) (g.toFun x)
    map_add := fun x y => by
      rw [f.map_add, g.map_add, N.add_assoc, ← N.add_assoc (f.toFun y),
          N.add_comm (f.toFun y) (g.toFun x), N.add_assoc (g.toFun x), ← N.add_assoc]
    map_smul := fun r x => by rw [f.map_smul, g.map_smul, N.smul_add]
  }
  neg := fun f => {
    toFun := fun x => N.neg (f.toFun x)
    map_add := fun x y => by
      rw [f.map_add]
      have hsum : N.add (N.add (N.neg (f.toFun x)) (N.neg (f.toFun y)))
          (N.add (f.toFun x) (f.toFun y)) = N.zero := by
        rw [N.add_assoc, N.add_comm (f.toFun x) (f.toFun y), ← N.add_assoc (N.neg (f.toFun y)),
            N.add_left_neg, N.zero_add, N.add_left_neg]
      have h2 := congrArg (fun z => N.add z (N.neg (N.add (f.toFun x) (f.toFun y)))) hsum
      rw [N.add_assoc, N.add_comm (N.add (f.toFun x) (f.toFun y)), N.add_left_neg,
          N.add_comm _ N.zero, N.zero_add, N.zero_add] at h2
      exact h2.symm
    map_smul := fun r x => by
      rw [f.map_smul]
      have h0 : N.smul r N.zero = N.zero := by
        have h1 := N.smul_add r N.zero N.zero
        rw [N.zero_add] at h1
        have h2 := congrArg (N.add (N.neg (N.smul r N.zero))) h1
        rw [N.add_left_neg, ← N.add_assoc, N.add_left_neg, N.zero_add] at h2
        exact h2.symm
      have hsum : N.add (N.smul r (N.neg (f.toFun x))) (N.smul r (f.toFun x)) = N.zero := by
        rw [← N.smul_add, N.add_left_neg, h0]
      have h2 := congrArg (fun z => N.add z (N.neg (N.smul r (f.toFun x)))) hsum
      rw [N.add_assoc, N.add_comm (N.smul r (f.toFun x)), N.add_left_neg,
          N.add_comm _ N.zero, N.zero_add, N.zero_add] at h2
      exact h2.symm
  }
  smul := fun r f => {
    toFun := fun x => N.smul r (f.toFun x)
    map_add := fun x y => by rw [f.map_add, N.smul_add]
    map_smul := fun s x => by rw [f.map_smul, ← N.mul_smul, k.mul_comm r s, N.mul_smul]
  }
  add_assoc := fun f g h => by
    cases f; cases g; cases h; congr 1; exact funext (fun x => N.add_assoc _ _ _)
  zero_add := fun f => by
    cases f; congr 1; exact funext (fun x => N.zero_add _)
  add_left_neg := fun f => by
    cases f; congr 1; exact funext (fun x => N.add_left_neg _)
  add_comm := fun f g => by
    cases f; cases g; congr 1; exact funext (fun x => N.add_comm _ _)
  one_smul := fun f => by
    cases f; congr 1; exact funext (fun x => N.one_smul _)
  mul_smul := fun r s f => by
    cases f; congr 1; exact funext (fun x => N.mul_smul r s _)
  smul_add := fun r f g => by
    cases f; cases g; congr 1; exact funext (fun x => N.smul_add r _ _)
  add_smul := fun r s f => by
    cases f; congr 1; exact funext (fun x => N.add_smul r s _)

structure LinIso {k : CRing} (M N : KMod k) where
  toLin : LinMap M N
  invLin : LinMap N M
  left_inv : LinMap.comp invLin toLin = LinMap.id M
  right_inv : LinMap.comp toLin invLin = LinMap.id N

inductive PreTensor (M N : Type) : Type
  | zero : PreTensor M N
  | tmul : M → N → PreTensor M N
  | add : PreTensor M N → PreTensor M N → PreTensor M N
  | neg : PreTensor M N → PreTensor M N

inductive TensorRel {k : CRing} (M N : KMod k) :
    PreTensor M.Carrier N.Carrier → PreTensor M.Carrier N.Carrier → Prop
  | add_assoc (x y z) : TensorRel M N (.add (.add x y) z) (.add x (.add y z))
  | zero_add (x) : TensorRel M N (.add .zero x) x
  | add_left_neg (x) : TensorRel M N (.add (.neg x) x) .zero
  | add_comm (x y) : TensorRel M N (.add x y) (.add y x)
  | add_left (x₁ x₂ y) : TensorRel M N x₁ x₂ → TensorRel M N (.add x₁ y) (.add x₂ y)
  | add_right (x y₁ y₂) : TensorRel M N y₁ y₂ → TensorRel M N (.add x y₁) (.add x y₂)
  | neg_congr (x y) : TensorRel M N x y → TensorRel M N (.neg x) (.neg y)
  | tmul_add_left (m₁ m₂ n) : TensorRel M N (.tmul (M.add m₁ m₂) n) (.add (.tmul m₁ n) (.tmul m₂ n))
  | tmul_add_right (m n₁ n₂) : TensorRel M N (.tmul m (N.add n₁ n₂)) (.add (.tmul m n₁) (.tmul m n₂))
  | tmul_smul (r m n) : TensorRel M N (.tmul (M.smul r m) n) (.tmul m (N.smul r n))
  | tmul_zero_left (n) : TensorRel M N (.tmul M.zero n) .zero
  | tmul_zero_right (m) : TensorRel M N (.tmul m N.zero) .zero

abbrev TensorCarrier {k : CRing} (M N : KMod k) : Type :=
  Quot (TensorRel M N)

def preSmul {k : CRing} (M N : KMod k) (r : k.Carrier) :
    PreTensor M.Carrier N.Carrier → PreTensor M.Carrier N.Carrier
  | .zero => .zero
  | .tmul m n => .tmul (M.smul r m) n
  | .add x y => .add (preSmul M N r x) (preSmul M N r y)
  | .neg x => .neg (preSmul M N r x)

def tensorMod {k : CRing} (M N : KMod k) : KMod k where
  Carrier := TensorCarrier M N
  zero := Quot.mk (TensorRel M N) .zero
  add := Quot.lift₂
    (fun x y => Quot.mk (TensorRel M N) (.add x y))
    (fun _ _ _ h => Quot.sound (TensorRel.add_right _ _ _ h))
    (fun _ _ _ h => Quot.sound (TensorRel.add_left _ _ _ h))
  neg := Quot.lift
    (fun x => Quot.mk (TensorRel M N) (.neg x))
    (fun _ _ h => Quot.sound (TensorRel.neg_congr _ _ h))
  smul := fun r => Quot.lift
    (fun x => Quot.mk (TensorRel M N) (preSmul M N r x))
    (fun _ _ h => by
      have qAdd : ∀ {u₁ u₂ v₁ v₂ : PreTensor M.Carrier N.Carrier},
          Quot.mk (TensorRel M N) u₁ = Quot.mk (TensorRel M N) u₂ →
          Quot.mk (TensorRel M N) v₁ = Quot.mk (TensorRel M N) v₂ →
          Quot.mk (TensorRel M N) (.add u₁ v₁) = Quot.mk (TensorRel M N) (.add u₂ v₂) := by
        intro u₁ u₂ v₁ v₂ hu hv
        have h1 : Quot.mk (TensorRel M N) (.add u₁ v₁) = Quot.mk (TensorRel M N) (.add u₂ v₁) := by
          change Quot.lift (fun z => Quot.mk (TensorRel M N) (.add z v₁))
            (fun _ _ h' => Quot.sound (TensorRel.add_left _ _ _ h')) (Quot.mk _ u₁) =
            Quot.lift (fun z => Quot.mk (TensorRel M N) (.add z v₁))
            (fun _ _ h' => Quot.sound (TensorRel.add_left _ _ _ h')) (Quot.mk _ u₂)
          rw [hu]
        have h2 : Quot.mk (TensorRel M N) (.add u₂ v₁) = Quot.mk (TensorRel M N) (.add u₂ v₂) := by
          change Quot.lift (fun z => Quot.mk (TensorRel M N) (.add u₂ z))
            (fun _ _ h' => Quot.sound (TensorRel.add_right _ _ _ h')) (Quot.mk _ v₁) =
            Quot.lift (fun z => Quot.mk (TensorRel M N) (.add u₂ z))
            (fun _ _ h' => Quot.sound (TensorRel.add_right _ _ _ h')) (Quot.mk _ v₂)
          rw [hv]
        exact h1.trans h2
      have qNeg : ∀ {u v : PreTensor M.Carrier N.Carrier},
          Quot.mk (TensorRel M N) u = Quot.mk (TensorRel M N) v →
          Quot.mk (TensorRel M N) (.neg u) = Quot.mk (TensorRel M N) (.neg v) := by
        intro u v huv
        change Quot.lift (fun z => Quot.mk (TensorRel M N) (.neg z))
          (fun _ _ h' => Quot.sound (TensorRel.neg_congr _ _ h')) (Quot.mk _ u) =
          Quot.lift (fun z => Quot.mk (TensorRel M N) (.neg z))
          (fun _ _ h' => Quot.sound (TensorRel.neg_congr _ _ h')) (Quot.mk _ v)
        rw [huv]
      induction h with
      | add_assoc _ _ _ => exact Quot.sound (TensorRel.add_assoc _ _ _)
      | zero_add _ => exact Quot.sound (TensorRel.zero_add _)
      | add_left_neg _ => exact Quot.sound (TensorRel.add_left_neg _)
      | add_comm _ _ => exact Quot.sound (TensorRel.add_comm _ _)
      | add_left _ _ _ _ ih => exact qAdd ih rfl
      | add_right _ _ _ _ ih => exact qAdd rfl ih
      | neg_congr _ _ _ ih => exact qNeg ih
      | tmul_add_left _ _ _ =>
        simp only [preSmul, M.smul_add]
        exact Quot.sound (TensorRel.tmul_add_left _ _ _)
      | tmul_add_right _ _ _ =>
        simp only [preSmul]
        exact Quot.sound (TensorRel.tmul_add_right _ _ _)
      | tmul_smul s _ _ =>
        simp only [preSmul]
        rw [← M.mul_smul, k.mul_comm r s, M.mul_smul]
        exact Quot.sound (TensorRel.tmul_smul _ _ _)
      | tmul_zero_left n =>
        simp only [preSmul]
        have h0 : M.smul r M.zero = M.zero := by
          have h1 := M.smul_add r M.zero M.zero
          rw [M.zero_add] at h1
          have h2 := congrArg (M.add (M.neg (M.smul r M.zero))) h1
          rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h2
          exact h2.symm
        rw [h0]
        exact Quot.sound (TensorRel.tmul_zero_left n)
      | tmul_zero_right _ =>
        simp only [preSmul]
        exact Quot.sound (TensorRel.tmul_zero_right _))
  add_assoc := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact Quot.sound (TensorRel.add_assoc a b c)
  zero_add := fun x => by
    induction x using Quot.ind with | _ a =>
    exact Quot.sound (TensorRel.zero_add a)
  add_left_neg := fun x => by
    induction x using Quot.ind with | _ a =>
    exact Quot.sound (TensorRel.add_left_neg a)
  add_comm := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact Quot.sound (TensorRel.add_comm a b)
  one_smul := fun x => by
    induction x using Quot.ind with | _ a =>
    have qAdd : ∀ {u₁ u₂ v₁ v₂ : PreTensor M.Carrier N.Carrier},
        Quot.mk (TensorRel M N) u₁ = Quot.mk (TensorRel M N) u₂ →
        Quot.mk (TensorRel M N) v₁ = Quot.mk (TensorRel M N) v₂ →
        Quot.mk (TensorRel M N) (.add u₁ v₁) = Quot.mk (TensorRel M N) (.add u₂ v₂) := by
      intro u₁ u₂ v₁ v₂ hu hv
      have h1 : Quot.mk (TensorRel M N) (.add u₁ v₁) = Quot.mk (TensorRel M N) (.add u₂ v₁) := by
        change Quot.lift (fun z => Quot.mk (TensorRel M N) (.add z v₁))
          (fun _ _ h' => Quot.sound (TensorRel.add_left _ _ _ h')) (Quot.mk _ u₁) =
          Quot.lift (fun z => Quot.mk (TensorRel M N) (.add z v₁))
          (fun _ _ h' => Quot.sound (TensorRel.add_left _ _ _ h')) (Quot.mk _ u₂)
        rw [hu]
      have h2 : Quot.mk (TensorRel M N) (.add u₂ v₁) = Quot.mk (TensorRel M N) (.add u₂ v₂) := by
        change Quot.lift (fun z => Quot.mk (TensorRel M N) (.add u₂ z))
          (fun _ _ h' => Quot.sound (TensorRel.add_right _ _ _ h')) (Quot.mk _ v₁) =
          Quot.lift (fun z => Quot.mk (TensorRel M N) (.add u₂ z))
          (fun _ _ h' => Quot.sound (TensorRel.add_right _ _ _ h')) (Quot.mk _ v₂)
        rw [hv]
      exact h1.trans h2
    have qNeg : ∀ {u v : PreTensor M.Carrier N.Carrier},
        Quot.mk (TensorRel M N) u = Quot.mk (TensorRel M N) v →
        Quot.mk (TensorRel M N) (.neg u) = Quot.mk (TensorRel M N) (.neg v) := by
      intro u v huv
      change Quot.lift (fun z => Quot.mk (TensorRel M N) (.neg z))
        (fun _ _ h' => Quot.sound (TensorRel.neg_congr _ _ h')) (Quot.mk _ u) =
        Quot.lift (fun z => Quot.mk (TensorRel M N) (.neg z))
        (fun _ _ h' => Quot.sound (TensorRel.neg_congr _ _ h')) (Quot.mk _ v)
      rw [huv]
    induction a with
    | zero => rfl
    | tmul m n =>
      exact congrArg (Quot.mk (TensorRel M N)) (congrArg (fun z => PreTensor.tmul z n) (M.one_smul m))
    | add _ _ ihu ihv => exact qAdd ihu ihv
    | neg _ ihu => exact qNeg ihu
  mul_smul := fun r s x => by
    induction x using Quot.ind with | _ a =>
    have qAdd : ∀ {u₁ u₂ v₁ v₂ : PreTensor M.Carrier N.Carrier},
        Quot.mk (TensorRel M N) u₁ = Quot.mk (TensorRel M N) u₂ →
        Quot.mk (TensorRel M N) v₁ = Quot.mk (TensorRel M N) v₂ →
        Quot.mk (TensorRel M N) (.add u₁ v₁) = Quot.mk (TensorRel M N) (.add u₂ v₂) := by
      intro u₁ u₂ v₁ v₂ hu hv
      have h1 : Quot.mk (TensorRel M N) (.add u₁ v₁) = Quot.mk (TensorRel M N) (.add u₂ v₁) := by
        change Quot.lift (fun z => Quot.mk (TensorRel M N) (.add z v₁))
          (fun _ _ h' => Quot.sound (TensorRel.add_left _ _ _ h')) (Quot.mk _ u₁) =
          Quot.lift (fun z => Quot.mk (TensorRel M N) (.add z v₁))
          (fun _ _ h' => Quot.sound (TensorRel.add_left _ _ _ h')) (Quot.mk _ u₂)
        rw [hu]
      have h2 : Quot.mk (TensorRel M N) (.add u₂ v₁) = Quot.mk (TensorRel M N) (.add u₂ v₂) := by
        change Quot.lift (fun z => Quot.mk (TensorRel M N) (.add u₂ z))
          (fun _ _ h' => Quot.sound (TensorRel.add_right _ _ _ h')) (Quot.mk _ v₁) =
          Quot.lift (fun z => Quot.mk (TensorRel M N) (.add u₂ z))
          (fun _ _ h' => Quot.sound (TensorRel.add_right _ _ _ h')) (Quot.mk _ v₂)
        rw [hv]
      exact h1.trans h2
    have qNeg : ∀ {u v : PreTensor M.Carrier N.Carrier},
        Quot.mk (TensorRel M N) u = Quot.mk (TensorRel M N) v →
        Quot.mk (TensorRel M N) (.neg u) = Quot.mk (TensorRel M N) (.neg v) := by
      intro u v huv
      change Quot.lift (fun z => Quot.mk (TensorRel M N) (.neg z))
        (fun _ _ h' => Quot.sound (TensorRel.neg_congr _ _ h')) (Quot.mk _ u) =
        Quot.lift (fun z => Quot.mk (TensorRel M N) (.neg z))
        (fun _ _ h' => Quot.sound (TensorRel.neg_congr _ _ h')) (Quot.mk _ v)
      rw [huv]
    induction a with
    | zero => rfl
    | tmul m n =>
      exact congrArg (Quot.mk (TensorRel M N)) (congrArg (fun z => PreTensor.tmul z n) (M.mul_smul r s m))
    | add _ _ ihu ihv => exact qAdd ihu ihv
    | neg _ ihu => exact qNeg ihu
  smul_add := fun _ x y => by
    induction x using Quot.ind with | _ _ =>
    induction y using Quot.ind with | _ _ =>
    rfl
  add_smul := fun r s x => by
    induction x using Quot.ind with | _ a =>
    have qAdd : ∀ {u₁ u₂ v₁ v₂ : PreTensor M.Carrier N.Carrier},
        Quot.mk (TensorRel M N) u₁ = Quot.mk (TensorRel M N) u₂ →
        Quot.mk (TensorRel M N) v₁ = Quot.mk (TensorRel M N) v₂ →
        Quot.mk (TensorRel M N) (.add u₁ v₁) = Quot.mk (TensorRel M N) (.add u₂ v₂) := by
      intro u₁ u₂ v₁ v₂ hu hv
      have h1 : Quot.mk (TensorRel M N) (.add u₁ v₁) = Quot.mk (TensorRel M N) (.add u₂ v₁) := by
        change Quot.lift (fun z => Quot.mk (TensorRel M N) (.add z v₁))
          (fun _ _ h' => Quot.sound (TensorRel.add_left _ _ _ h')) (Quot.mk _ u₁) =
          Quot.lift (fun z => Quot.mk (TensorRel M N) (.add z v₁))
          (fun _ _ h' => Quot.sound (TensorRel.add_left _ _ _ h')) (Quot.mk _ u₂)
        rw [hu]
      have h2 : Quot.mk (TensorRel M N) (.add u₂ v₁) = Quot.mk (TensorRel M N) (.add u₂ v₂) := by
        change Quot.lift (fun z => Quot.mk (TensorRel M N) (.add u₂ z))
          (fun _ _ h' => Quot.sound (TensorRel.add_right _ _ _ h')) (Quot.mk _ v₁) =
          Quot.lift (fun z => Quot.mk (TensorRel M N) (.add u₂ z))
          (fun _ _ h' => Quot.sound (TensorRel.add_right _ _ _ h')) (Quot.mk _ v₂)
        rw [hv]
      exact h1.trans h2
    have qNeg : ∀ {u v : PreTensor M.Carrier N.Carrier},
        Quot.mk (TensorRel M N) u = Quot.mk (TensorRel M N) v →
        Quot.mk (TensorRel M N) (.neg u) = Quot.mk (TensorRel M N) (.neg v) := by
      intro u v huv
      change Quot.lift (fun z => Quot.mk (TensorRel M N) (.neg z))
        (fun _ _ h' => Quot.sound (TensorRel.neg_congr _ _ h')) (Quot.mk _ u) =
        Quot.lift (fun z => Quot.mk (TensorRel M N) (.neg z))
        (fun _ _ h' => Quot.sound (TensorRel.neg_congr _ _ h')) (Quot.mk _ v)
      rw [huv]
    induction a with
    | zero => exact (Quot.sound (TensorRel.zero_add .zero)).symm
    | tmul _ _ =>
      simp only [preSmul, M.add_smul]
      exact Quot.sound (TensorRel.tmul_add_left _ _ _)
    | add p q ihp ihq =>
      simp only [preSmul]
      have hstep := qAdd ihp ihq
      let ra := preSmul M N r p
      let sa := preSmul M N s p
      let rb := preSmul M N r q
      let sb := preSmul M N s q
      have hrearr : Quot.mk (TensorRel M N) (.add (.add ra sa) (.add rb sb)) =
          Quot.mk (TensorRel M N) (.add (.add ra rb) (.add sa sb)) := by
        calc Quot.mk (TensorRel M N) (.add (.add ra sa) (.add rb sb))
            = Quot.mk _ (.add ra (.add sa (.add rb sb))) := Quot.sound (TensorRel.add_assoc _ _ _)
          _ = Quot.mk _ (.add ra (.add (.add sa rb) sb)) :=
              qAdd rfl (Quot.sound (TensorRel.add_assoc _ _ _)).symm
          _ = Quot.mk _ (.add ra (.add (.add rb sa) sb)) :=
              qAdd rfl (qAdd (Quot.sound (TensorRel.add_comm _ _)) rfl)
          _ = Quot.mk _ (.add ra (.add rb (.add sa sb))) :=
              qAdd rfl (Quot.sound (TensorRel.add_assoc _ _ _))
          _ = Quot.mk _ (.add (.add ra rb) (.add sa sb)) := (Quot.sound (TensorRel.add_assoc _ _ _)).symm
      exact hstep.trans hrearr
    | neg p ihp =>
      simp only [preSmul]
      have hstep := qNeg ihp
      let u := preSmul M N r p
      let v := preSmul M N s p
      have hsum : Quot.mk (TensorRel M N) (.add (.add (.neg u) (.neg v)) (.add u v)) =
          Quot.mk (TensorRel M N) .zero := by
        calc Quot.mk (TensorRel M N) (.add (.add (.neg u) (.neg v)) (.add u v))
            = Quot.mk _ (.add (.neg u) (.add (.neg v) (.add u v))) := Quot.sound (TensorRel.add_assoc _ _ _)
          _ = Quot.mk _ (.add (.neg u) (.add (.neg v) (.add v u))) :=
              qAdd rfl (qAdd rfl (Quot.sound (TensorRel.add_comm _ _)))
          _ = Quot.mk _ (.add (.neg u) (.add (.add (.neg v) v) u)) :=
              qAdd rfl (Quot.sound (TensorRel.add_assoc _ _ _)).symm
          _ = Quot.mk _ (.add (.neg u) (.add .zero u)) :=
              qAdd rfl (qAdd (Quot.sound (TensorRel.add_left_neg _)) rfl)
          _ = Quot.mk _ (.add (.neg u) u) :=
              qAdd rfl (Quot.sound (TensorRel.zero_add _))
          _ = Quot.mk _ .zero := Quot.sound (TensorRel.add_left_neg _)
      have hneg_add : Quot.mk (TensorRel M N) (.neg (.add u v)) =
          Quot.mk (TensorRel M N) (.add (.neg u) (.neg v)) := by
        calc Quot.mk (TensorRel M N) (.neg (.add u v))
            = Quot.mk _ (.add .zero (.neg (.add u v))) := (Quot.sound (TensorRel.zero_add _)).symm
          _ = Quot.mk _ (.add (.add (.add (.neg u) (.neg v)) (.add u v)) (.neg (.add u v))) :=
              qAdd hsum.symm rfl
          _ = Quot.mk _ (.add (.add (.neg u) (.neg v)) (.add (.add u v) (.neg (.add u v)))) :=
              Quot.sound (TensorRel.add_assoc _ _ _)
          _ = Quot.mk _ (.add (.add (.neg u) (.neg v)) (.add (.neg (.add u v)) (.add u v))) :=
              qAdd rfl (Quot.sound (TensorRel.add_comm _ _))
          _ = Quot.mk _ (.add (.add (.neg u) (.neg v)) .zero) :=
              qAdd rfl (Quot.sound (TensorRel.add_left_neg _))
          _ = Quot.mk _ (.add .zero (.add (.neg u) (.neg v))) := Quot.sound (TensorRel.add_comm _ _)
          _ = Quot.mk _ (.add (.neg u) (.neg v)) := Quot.sound (TensorRel.zero_add _)
      exact hstep.trans hneg_add

def tmul {k : CRing} {M N : KMod k} (m : M.Carrier) (n : N.Carrier) : (tensorMod M N).Carrier :=
  Quot.mk (TensorRel M N) (.tmul m n)

def preEval {k : CRing} {M N P : KMod k} (f : M.Carrier → N.Carrier → P.Carrier) :
    PreTensor M.Carrier N.Carrier → P.Carrier
  | .zero => P.zero
  | .tmul m n => f m n
  | .add x y => P.add (preEval f x) (preEval f y)
  | .neg x => P.neg (preEval f x)

def tensorLift {k : CRing} {M N P : KMod k}
    (f : M.Carrier → N.Carrier → P.Carrier)
    (haddL : ∀ m₁ m₂ n, f (M.add m₁ m₂) n = P.add (f m₁ n) (f m₂ n))
    (haddR : ∀ m n₁ n₂, f m (N.add n₁ n₂) = P.add (f m n₁) (f m n₂))
    (hsmulL : ∀ r m n, f (M.smul r m) n = P.smul r (f m n))
    (hsmulR : ∀ r m n, f m (N.smul r n) = P.smul r (f m n))
    (hzeroL : ∀ n, f M.zero n = P.zero)
    (hzeroR : ∀ m, f m N.zero = P.zero) :
    LinMap (tensorMod M N) P where
  toFun := Quot.lift (preEval f) (fun _ _ h => by
    induction h with
    | add_assoc _ _ _ => exact P.add_assoc _ _ _
    | zero_add _ => exact P.zero_add _
    | add_left_neg _ => exact P.add_left_neg _
    | add_comm _ _ => exact P.add_comm _ _
    | add_left _ _ _ _ ih => simp only [preEval, ih]
    | add_right _ _ _ _ ih => simp only [preEval, ih]
    | neg_congr _ _ _ ih => simp only [preEval, ih]
    | tmul_add_left m₁ m₂ n => exact haddL m₁ m₂ n
    | tmul_add_right m n₁ n₂ => exact haddR m n₁ n₂
    | tmul_smul r m n => simp only [preEval]; rw [hsmulL, hsmulR]
    | tmul_zero_left n => exact hzeroL n
    | tmul_zero_right m => exact hzeroR m)
  map_add := fun x y => by
    induction x using Quot.ind with | _ _ =>
    induction y using Quot.ind with | _ _ =>
    rfl
  map_smul := fun r x => by
    induction x using Quot.ind with | _ a =>
    have h0 : P.smul r P.zero = P.zero := by
      have h1 := P.smul_add r P.zero P.zero
      rw [P.zero_add] at h1
      have h2 := congrArg (P.add (P.neg (P.smul r P.zero))) h1
      rw [P.add_left_neg, ← P.add_assoc, P.add_left_neg, P.zero_add] at h2
      exact h2.symm
    induction a with
    | zero => exact h0.symm
    | tmul m n => exact hsmulL r m n
    | add u v ihu ihv =>
      change preEval f (preSmul M N r u) = P.smul r (preEval f u) at ihu
      change preEval f (preSmul M N r v) = P.smul r (preEval f v) at ihv
      change P.add (preEval f (preSmul M N r u)) (preEval f (preSmul M N r v)) =
        P.smul r (P.add (preEval f u) (preEval f v))
      rw [ihu, ihv, P.smul_add]
    | neg u ihu =>
      change preEval f (preSmul M N r u) = P.smul r (preEval f u) at ihu
      change P.neg (preEval f (preSmul M N r u)) = P.smul r (P.neg (preEval f u))
      rw [ihu]
      have hsum : P.add (P.smul r (P.neg (preEval f u))) (P.smul r (preEval f u)) = P.zero := by
        rw [← P.smul_add, P.add_left_neg, h0]
      have h2 := congrArg (fun z => P.add z (P.neg (P.smul r (preEval f u)))) hsum
      rw [P.add_assoc, P.add_comm (P.smul r (preEval f u)), P.add_left_neg,
          P.add_comm _ P.zero, P.zero_add, P.zero_add] at h2
      exact h2.symm

def tensorUncurry {k : CRing} {M N P : KMod k} (f : LinMap M (LinMap.homMod N P)) :
    LinMap (tensorMod M N) P :=
  tensorLift (fun m n => (f.toFun m).toFun n)
    (fun m₁ m₂ n => by rw [f.map_add]; rfl)
    (fun m n₁ n₂ => (f.toFun m).map_add n₁ n₂)
    (fun r m n => by rw [f.map_smul]; rfl)
    (fun r m n => (f.toFun m).map_smul r n)
    (fun _ => by
      have hf0 : f.toFun M.zero = (LinMap.homMod N P).zero := by
        have h1 := f.map_add M.zero M.zero
        rw [M.zero_add] at h1
        have h2 := congrArg ((LinMap.homMod N P).add ((LinMap.homMod N P).neg (f.toFun M.zero))) h1
        rw [(LinMap.homMod N P).add_left_neg, ← (LinMap.homMod N P).add_assoc,
            (LinMap.homMod N P).add_left_neg, (LinMap.homMod N P).zero_add] at h2
        exact h2.symm
      rw [hf0]; rfl)
    (fun m => by
      have h1 := (f.toFun m).map_add N.zero N.zero
      rw [N.zero_add] at h1
      have h2 := congrArg (P.add (P.neg ((f.toFun m).toFun N.zero))) h1
      rw [P.add_left_neg, ← P.add_assoc, P.add_left_neg, P.zero_add] at h2
      exact h2.symm)

def tensorMap {k : CRing} {M₁ M₂ N₁ N₂ : KMod k}
    (f : LinMap M₁ M₂) (g : LinMap N₁ N₂) :
    LinMap (tensorMod M₁ N₁) (tensorMod M₂ N₂) :=
  tensorLift (fun m n => tmul (f.toFun m) (g.toFun n))
    (fun _ _ _ => by rw [f.map_add]; exact Quot.sound (TensorRel.tmul_add_left _ _ _))
    (fun _ _ _ => by rw [g.map_add]; exact Quot.sound (TensorRel.tmul_add_right _ _ _))
    (fun _ _ _ => by rw [f.map_smul]; rfl)
    (fun r _ _ => by rw [g.map_smul]; exact (Quot.sound (TensorRel.tmul_smul r _ _)).symm)
    (fun _ => by
      have hf0 : f.toFun M₁.zero = M₂.zero := by
        have h1 := f.map_add M₁.zero M₁.zero
        rw [M₁.zero_add] at h1
        have h2 := congrArg (M₂.add (M₂.neg (f.toFun M₁.zero))) h1
        rw [M₂.add_left_neg, ← M₂.add_assoc, M₂.add_left_neg, M₂.zero_add] at h2
        exact h2.symm
      rw [hf0]; exact Quot.sound (TensorRel.tmul_zero_left _))
    (fun _ => by
      have hg0 : g.toFun N₁.zero = N₂.zero := by
        have h1 := g.map_add N₁.zero N₁.zero
        rw [N₁.zero_add] at h1
        have h2 := congrArg (N₂.add (N₂.neg (g.toFun N₁.zero))) h1
        rw [N₂.add_left_neg, ← N₂.add_assoc, N₂.add_left_neg, N₂.zero_add] at h2
        exact h2.symm
      rw [hg0]; exact Quot.sound (TensorRel.tmul_zero_right _))

def tensorSwap {k : CRing} (M N : KMod k) : LinMap (tensorMod M N) (tensorMod N M) :=
  tensorLift (fun m n => tmul n m)
    (fun _ _ _ => Quot.sound (TensorRel.tmul_add_right _ _ _))
    (fun _ _ _ => Quot.sound (TensorRel.tmul_add_left _ _ _))
    (fun r m n => (Quot.sound (TensorRel.tmul_smul r n m)).symm)
    (fun _ _ _ => rfl)
    (fun _ => Quot.sound (TensorRel.tmul_zero_right _))
    (fun _ => Quot.sound (TensorRel.tmul_zero_left _))

def tensorLid {k : CRing} (M : KMod k) : LinMap (tensorMod (KMod.self k) M) M :=
  tensorLift (fun r m => M.smul r m)
    (fun r₁ r₂ m => M.add_smul r₁ r₂ m)
    (fun r m₁ m₂ => M.smul_add r m₁ m₂)
    (fun r s m => M.mul_smul r s m)
    (fun r s m => by
      let hs : k.Carrier := s
      change M.smul hs (M.smul r m) = M.smul r (M.smul hs m)
      rw [← M.mul_smul, k.mul_comm hs r, M.mul_smul])
    (fun m => by
      have h1 := M.add_smul k.zero k.zero m
      rw [k.zero_add] at h1
      have h2 := congrArg (M.add (M.neg (M.smul k.zero m))) h1
      rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h2
      exact h2.symm)
    (fun r => by
      have h1 := M.smul_add r M.zero M.zero
      rw [M.zero_add] at h1
      have h2 := congrArg (M.add (M.neg (M.smul r M.zero))) h1
      rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h2
      exact h2.symm)

def tensorLidInv {k : CRing} (M : KMod k) : LinMap M (tensorMod (KMod.self k) M) where
  toFun := fun m => tmul (M := KMod.self k) k.one m
  map_add := fun m₁ m₂ => Quot.sound (TensorRel.tmul_add_right (M := KMod.self k) k.one m₁ m₂)
  map_smul := fun r m => (Quot.sound (TensorRel.tmul_smul (M := KMod.self k) r k.one m)).symm

def tensorRid {k : CRing} (M : KMod k) : LinMap (tensorMod M (KMod.self k)) M :=
  LinMap.comp (tensorLid M) (tensorSwap M (KMod.self k))

def tensorRidInv {k : CRing} (M : KMod k) : LinMap M (tensorMod M (KMod.self k)) :=
  LinMap.comp (tensorSwap (KMod.self k) M) (tensorLidInv M)

def tensorAssoc {k : CRing} (M N P : KMod k) :
    LinMap (tensorMod (tensorMod M N) P) (tensorMod M (tensorMod N P)) :=
  tensorUncurry (tensorLift
    (fun m n => {
      toFun := fun p => tmul m (tmul n p)
      map_add := fun p₁ p₂ =>
        Eq.trans (congrArg (tmul m) (Quot.sound (TensorRel.tmul_add_right n p₁ p₂)))
          (Quot.sound (TensorRel.tmul_add_right m (tmul n p₁) (tmul n p₂)))
      map_smul := fun r p =>
        Eq.trans (congrArg (tmul m) (Quot.sound (TensorRel.tmul_smul r n p)).symm)
          (Quot.sound (TensorRel.tmul_smul r m (tmul n p))).symm
    })
    (fun m₁ m₂ n => by
      congr 1; exact funext (fun p => Quot.sound (TensorRel.tmul_add_left m₁ m₂ (tmul n p))))
    (fun m n₁ n₂ => by
      congr 1; exact funext (fun p =>
        Eq.trans (congrArg (tmul m) (Quot.sound (TensorRel.tmul_add_left n₁ n₂ p)))
          (Quot.sound (TensorRel.tmul_add_right m (tmul n₁ p) (tmul n₂ p)))))
    (fun _ _ _ => by congr 1)
    (fun r m n => by
      congr 1; exact funext (fun p =>
        (Quot.sound (TensorRel.tmul_smul r m (tmul n p))).symm))
    (fun n => by
      congr 1; exact funext (fun p => Quot.sound (TensorRel.tmul_zero_left (tmul n p))))
    (fun m => by
      congr 1; exact funext (fun p =>
        Eq.trans (congrArg (tmul m) (Quot.sound (TensorRel.tmul_zero_left p)))
          (Quot.sound (TensorRel.tmul_zero_right m)))))

def tensorAssocInv {k : CRing} (M N P : KMod k) :
    LinMap (tensorMod M (tensorMod N P)) (tensorMod (tensorMod M N) P) :=
  tensorUncurry {
    toFun := fun m => tensorLift (fun n p => tmul (tmul m n) p)
      (fun n₁ n₂ p =>
        Eq.trans (congrArg (fun z => tmul z p) (Quot.sound (TensorRel.tmul_add_right m n₁ n₂)))
          (Quot.sound (TensorRel.tmul_add_left (tmul m n₁) (tmul m n₂) p)))
      (fun n p₁ p₂ => Quot.sound (TensorRel.tmul_add_right (tmul m n) p₁ p₂))
      (fun r n p =>
        Eq.trans (congrArg (fun z => tmul z p) (Quot.sound (TensorRel.tmul_smul r m n)).symm)
          rfl)
      (fun r n p => (Quot.sound (TensorRel.tmul_smul r (tmul m n) p)).symm)
      (fun p =>
        Eq.trans (congrArg (fun z => tmul z p) (Quot.sound (TensorRel.tmul_zero_right m)))
          (Quot.sound (TensorRel.tmul_zero_left p)))
      (fun n => Quot.sound (TensorRel.tmul_zero_right (tmul m n)))
    map_add := fun m₁ m₂ => by
      have ext : ∀ {P Q : KMod k} {f g : LinMap P Q}, (∀ x, f.toFun x = g.toFun x) → f = g := by intro P Q f g h; cases f; cases g; have hf := funext h; subst hf; rfl
      apply ext
      intro x
      induction x using Quot.ind with | _ a =>
      let T := tensorMod (tensorMod M N) P
      induction a with
      | zero => exact (T.zero_add T.zero).symm
      | tmul n p =>
        exact Eq.trans (congrArg (fun z => tmul z p) (Quot.sound (TensorRel.tmul_add_left m₁ m₂ n)))
          (Quot.sound (TensorRel.tmul_add_left (tmul m₁ n) (tmul m₂ n) p))
      | add u v ihu ihv =>
        change preEval _ u = T.add (preEval _ u) (preEval _ u) at ihu
        change preEval _ v = T.add (preEval _ v) (preEval _ v) at ihv
        change T.add _ _ = T.add (T.add _ _) (T.add _ _)
        rw [ihu, ihv]
        let a := preEval (fun n p => tmul (tmul m₁ n) p) u
        let b := preEval (fun n p => tmul (tmul m₂ n) p) u
        let c := preEval (fun n p => tmul (tmul m₁ n) p) v
        let d := preEval (fun n p => tmul (tmul m₂ n) p) v
        change T.add (T.add a b) (T.add c d) = T.add (T.add a c) (T.add b d)
        rw [T.add_assoc a b (T.add c d), ← T.add_assoc b c d, T.add_comm b c,
            T.add_assoc c b d, ← T.add_assoc a c (T.add b d)]
      | neg u ihu =>
        change preEval _ u = T.add (preEval _ u) (preEval _ u) at ihu
        change T.neg _ = T.add (T.neg _) (T.neg _)
        rw [ihu]
        let a := preEval (fun n p => tmul (tmul m₁ n) p) u
        let b := preEval (fun n p => tmul (tmul m₂ n) p) u
        change T.neg (T.add a b) = T.add (T.neg a) (T.neg b)
        have hsum : T.add (T.add (T.neg a) (T.neg b)) (T.add a b) = T.zero := by
          rw [T.add_assoc, T.add_comm a b, ← T.add_assoc (T.neg b), T.add_left_neg, T.zero_add, T.add_left_neg]
        have h2 := congrArg (fun z => T.add z (T.neg (T.add a b))) hsum
        rw [T.add_assoc, T.add_comm (T.add a b), T.add_left_neg, T.add_comm _ T.zero, T.zero_add, T.zero_add] at h2
        exact h2.symm
    map_smul := fun r m => by
      have ext : ∀ {P Q : KMod k} {f g : LinMap P Q}, (∀ x, f.toFun x = g.toFun x) → f = g := by intro P Q f g h; cases f; cases g; have hf := funext h; subst hf; rfl
      apply ext
      intro x
      induction x using Quot.ind with | _ a =>
      let T := tensorMod (tensorMod M N) P
      have h0 : T.smul r T.zero = T.zero := by
        have h1 := T.smul_add r T.zero T.zero
        rw [T.zero_add] at h1
        have h2 := congrArg (T.add (T.neg (T.smul r T.zero))) h1
        rw [T.add_left_neg, ← T.add_assoc, T.add_left_neg, T.zero_add] at h2
        exact h2.symm
      induction a with
      | zero => exact h0.symm
      | tmul n p => rfl
      | add u v ihu ihv =>
        change preEval _ u = T.smul r (preEval _ u) at ihu
        change preEval _ v = T.smul r (preEval _ v) at ihv
        change T.add _ _ = T.smul r (T.add _ _)
        rw [ihu, ihv, T.smul_add]
      | neg u ihu =>
        change preEval _ u = T.smul r (preEval _ u) at ihu
        change T.neg _ = T.smul r (T.neg _)
        rw [ihu]
        let a := preEval (fun n p => tmul (tmul m n) p) u
        change T.neg (T.smul r a) = T.smul r (T.neg a)
        have hsum : T.add (T.smul r (T.neg a)) (T.smul r a) = T.zero := by
          rw [← T.smul_add, T.add_left_neg, h0]
        have h2 := congrArg (fun z => T.add z (T.neg (T.smul r a))) hsum
        rw [T.add_assoc, T.add_comm (T.smul r a), T.add_left_neg,
            T.add_comm _ T.zero, T.zero_add, T.zero_add] at h2
        exact h2.symm
  }

def tensorInterchange {k : CRing} (A B C D : KMod k) :
    LinMap (tensorMod (tensorMod A B) (tensorMod C D))
           (tensorMod (tensorMod A C) (tensorMod B D)) :=
  LinMap.comp (tensorAssoc (tensorMod A C) B D)
    (LinMap.comp (tensorMap (tensorAssocInv A C B) (LinMap.id D))
      (LinMap.comp (tensorMap (tensorMap (LinMap.id A) (tensorSwap B C)) (LinMap.id D))
        (LinMap.comp (tensorMap (tensorAssoc A B C) (LinMap.id D))
          (tensorAssocInv (tensorMod A B) C D))))

-- ============================================================================
-- Section 2: Bialgebras, Hopf Algebras, and Bijective Antipode
-- ============================================================================

structure Bialgebra (k : CRing) where
  Mod : KMod k
  mul : LinMap (tensorMod Mod Mod) Mod
  unit : LinMap (KMod.self k) Mod
  comul : LinMap Mod (tensorMod Mod Mod)
  counit : LinMap Mod (KMod.self k)
  mul_assoc :
    LinMap.comp mul (tensorMap mul (LinMap.id Mod)) =
      LinMap.comp mul (LinMap.comp (tensorMap (LinMap.id Mod) mul) (tensorAssoc Mod Mod Mod))
  one_mul :
    LinMap.comp mul (LinMap.comp (tensorMap unit (LinMap.id Mod)) (tensorLidInv Mod)) = LinMap.id Mod
  mul_one :
    LinMap.comp mul (LinMap.comp (tensorMap (LinMap.id Mod) unit) (tensorRidInv Mod)) = LinMap.id Mod
  comul_coassoc :
    LinMap.comp (tensorMap (LinMap.id Mod) comul) comul =
      LinMap.comp (tensorAssoc Mod Mod Mod) (LinMap.comp (tensorMap comul (LinMap.id Mod)) comul)
  counit_left :
    LinMap.comp (tensorLid Mod) (LinMap.comp (tensorMap counit (LinMap.id Mod)) comul) = LinMap.id Mod
  counit_right :
    LinMap.comp (tensorRid Mod) (LinMap.comp (tensorMap (LinMap.id Mod) counit) comul) = LinMap.id Mod
  comul_mul :
    LinMap.comp comul mul =
      LinMap.comp (tensorMap mul mul)
        (LinMap.comp (tensorInterchange Mod Mod Mod Mod) (tensorMap comul comul))
  comul_unit :
    LinMap.comp comul unit =
      LinMap.comp (tensorMap unit unit) (tensorLidInv (KMod.self k))
  counit_mul :
    LinMap.comp counit mul =
      LinMap.comp (tensorLid (KMod.self k)) (tensorMap counit counit)
  counit_unit :
    LinMap.comp counit unit = LinMap.id (KMod.self k)

structure HopfAlgebra (k : CRing) extends Bialgebra k where
  antipode : LinMap Mod Mod
  antipode_left :
    LinMap.comp mul (LinMap.comp (tensorMap antipode (LinMap.id Mod)) comul) =
      LinMap.comp unit counit
  antipode_right :
    LinMap.comp mul (LinMap.comp (tensorMap (LinMap.id Mod) antipode) comul) =
      LinMap.comp unit counit

structure BijectiveAntipode {k : CRing} (A : HopfAlgebra k) where
  antipodeInv : LinMap A.Mod A.Mod
  left_inv : LinMap.comp antipodeInv A.antipode = LinMap.id A.Mod
  right_inv : LinMap.comp A.antipode antipodeInv = LinMap.id A.Mod

-- ============================================================================
-- Section 3: Monoidal Categories M_A (Right Modules) and M^A (Right Comodules)
-- ============================================================================

structure RightMod {k : CRing} (A : Bialgebra k) where
  Mod : KMod k
  act : LinMap (tensorMod Mod A.Mod) Mod
  act_assoc :
    LinMap.comp act (tensorMap act (LinMap.id A.Mod)) =
      LinMap.comp act (LinMap.comp (tensorMap (LinMap.id Mod) A.mul) (tensorAssoc Mod A.Mod A.Mod))
  act_unit :
    LinMap.comp act (LinMap.comp (tensorMap (LinMap.id Mod) A.unit) (tensorRidInv Mod)) = LinMap.id Mod

structure RightModHom {k : CRing} {A : Bialgebra k} (V W : RightMod A) where
  toLin : LinMap V.Mod W.Mod
  map_act : LinMap.comp toLin V.act = LinMap.comp W.act (tensorMap toLin (LinMap.id A.Mod))

def diagRightAct {k : CRing} {A : Bialgebra k} (V W : RightMod A) :
    LinMap (tensorMod (tensorMod V.Mod W.Mod) A.Mod) (tensorMod V.Mod W.Mod) :=
  LinMap.comp (tensorMap V.act W.act)
    (LinMap.comp (tensorInterchange V.Mod W.Mod A.Mod A.Mod)
      (tensorMap (LinMap.id (tensorMod V.Mod W.Mod)) A.comul))

def trivRightAct {k : CRing} (A : Bialgebra k) (M : KMod k) :
    LinMap (tensorMod M A.Mod) M :=
  LinMap.comp (tensorRid M) (tensorMap (LinMap.id M) A.counit)

def RightMod.unit {k : CRing} (A : Bialgebra k) : RightMod A where
  Mod := KMod.self k
  act := trivRightAct A (KMod.self k)
  act_assoc := by
    have ext : ∀ {P Q : KMod k} {f g : LinMap P Q}, (∀ x, f.toFun x = g.toFun x) → f = g := by intro P Q f g h; cases f; cases g; have hf := funext h; subst hf; rfl
    apply ext
    intro xy
    induction xy using Quot.ind with | _ q =>
    have hzero : ∀ (P Q : KMod k) (f : LinMap P Q), f.toFun P.zero = Q.zero := by
      intro P Q f
      have h1 := f.map_add P.zero P.zero
      rw [P.zero_add] at h1
      have h2 := congrArg (Q.add (Q.neg (f.toFun P.zero))) h1
      rw [Q.add_left_neg, ← Q.add_assoc, Q.add_left_neg, Q.zero_add] at h2
      exact h2.symm
    have hneg : ∀ (P Q : KMod k) (f : LinMap P Q) (u : P.Carrier), f.toFun (P.neg u) = Q.neg (f.toFun u) := by
      intro P Q f u
      have hsum : Q.add (f.toFun (P.neg u)) (f.toFun u) = Q.zero := by
        rw [← f.map_add, P.add_left_neg, hzero]
      have h2 := congrArg (fun z => Q.add z (Q.neg (f.toFun u))) hsum
      rw [Q.add_assoc, Q.add_comm (f.toFun u), Q.add_left_neg, Q.add_comm _ Q.zero, Q.zero_add, Q.zero_add] at h2
      exact h2
    induction q with
    | zero =>
      exact (hzero _ _ _).trans (hzero _ _ _).symm
    | add u v ihu ihv =>
      exact (LinMap.map_add _ _ _).trans
        ((congrArg₂ (KMod.self k).add ihu ihv).trans (LinMap.map_add _ _ _).symm)
    | neg u ihu =>
      exact (hneg _ _ _ _).trans
        ((congrArg (KMod.self k).neg ihu).trans (hneg _ _ _ _).symm)
    | tmul x b =>
      induction x using Quot.ind with | _ p =>
      induction p with
      | zero =>
        have h0 : tmul (tensorMod (KMod.self k) A.Mod).zero b =
            (tensorMod (tensorMod (KMod.self k) A.Mod) A.Mod).zero :=
          Quot.sound (TensorRel.tmul_zero_left b)
        exact (congrArg _ h0).trans ((hzero _ _ _).trans ((hzero _ _ _).symm.trans (congrArg _ h0.symm)))
      | tmul r a =>
        have hcm : A.counit.toFun (A.mul.toFun (tmul a b)) =
            k.mul (A.counit.toFun a) (A.counit.toFun b) :=
          congrArg (fun f => f.toFun (tmul a b)) A.counit_mul
        let ea : k.Carrier := A.counit.toFun a
        let eb : k.Carrier := A.counit.toFun b
        let r0 : k.Carrier := r
        exact (k.mul_assoc eb ea r0).symm.trans
          ((congrArg (fun s => k.mul s r0) (k.mul_comm eb ea)).trans
            (congrArg (fun s => k.mul s r0) hcm.symm))
      | add u v ihu ihv =>
        let xu : (tensorMod (KMod.self k) A.Mod).Carrier := Quot.mk _ u
        let xv : (tensorMod (KMod.self k) A.Mod).Carrier := Quot.mk _ v
        have hadd : tmul ((tensorMod (KMod.self k) A.Mod).add xu xv) b =
            (tensorMod (tensorMod (KMod.self k) A.Mod) A.Mod).add (tmul xu b) (tmul xv b) :=
          Quot.sound (TensorRel.tmul_add_left xu xv b)
        exact (congrArg _ hadd).trans
          ((LinMap.map_add _ _ _).trans
            ((congrArg₂ (KMod.self k).add ihu ihv).trans
              ((LinMap.map_add _ _ _).symm.trans (congrArg _ hadd.symm))))
      | neg u ihu =>
        let xu : (tensorMod (KMod.self k) A.Mod).Carrier := Quot.mk _ u
        let T := tensorMod (tensorMod (KMod.self k) A.Mod) A.Mod
        have hnegT : tmul ((tensorMod (KMod.self k) A.Mod).neg xu) b = T.neg (tmul xu b) := by
          have h1 : T.add (tmul ((tensorMod (KMod.self k) A.Mod).neg xu) b) (tmul xu b) =
              tmul ((tensorMod (KMod.self k) A.Mod).add ((tensorMod (KMod.self k) A.Mod).neg xu) xu) b :=
            (Quot.sound (TensorRel.tmul_add_left ((tensorMod (KMod.self k) A.Mod).neg xu) xu b)).symm
          have hsum : T.add (tmul ((tensorMod (KMod.self k) A.Mod).neg xu) b) (tmul xu b) = T.zero :=
            h1.trans ((congrArg (fun z => tmul z b) ((tensorMod (KMod.self k) A.Mod).add_left_neg xu)).trans
              (Quot.sound (TensorRel.tmul_zero_left b)))
          have h2 := congrArg (fun z => T.add z (T.neg (tmul xu b))) hsum
          rw [T.add_assoc, T.add_comm (tmul xu b), T.add_left_neg,
              T.add_comm _ T.zero, T.zero_add, T.zero_add] at h2
          exact h2
        exact (congrArg _ hnegT).trans
          ((hneg _ _ _ _).trans
            ((congrArg (KMod.self k).neg ihu).trans
              ((hneg _ _ _ _).symm.trans (congrArg _ hnegT.symm))))
  act_unit := by
    have ext : ∀ {P Q : KMod k} {f g : LinMap P Q}, (∀ x, f.toFun x = g.toFun x) → f = g := by intro P Q f g h; cases f; cases g; have hf := funext h; subst hf; rfl
    apply ext
    intro r
    have hcu := congrArg (fun f => f.toFun k.one) A.counit_unit
    exact Eq.trans (congrArg (fun s => k.mul s r) hcu) (k.one_mul r)

def RightMod.regular {k : CRing} (A : Bialgebra k) : RightMod A where
  Mod := A.Mod
  act := A.mul
  act_assoc := A.mul_assoc
  act_unit := A.mul_one

structure RightComod {k : CRing} (A : Bialgebra k) where
  Mod : KMod k
  coact : LinMap Mod (tensorMod Mod A.Mod)
  coact_coassoc :
    LinMap.comp (tensorMap (LinMap.id Mod) A.comul) coact =
      LinMap.comp (tensorAssoc Mod A.Mod A.Mod) (LinMap.comp (tensorMap coact (LinMap.id A.Mod)) coact)
  coact_counit :
    LinMap.comp (tensorRid Mod) (LinMap.comp (tensorMap (LinMap.id Mod) A.counit) coact) = LinMap.id Mod

structure RightComodHom {k : CRing} {A : Bialgebra k} (V W : RightComod A) where
  toLin : LinMap V.Mod W.Mod
  map_coact : LinMap.comp W.coact toLin = LinMap.comp (tensorMap toLin (LinMap.id A.Mod)) V.coact

def diagRightCoact {k : CRing} {A : Bialgebra k} (V W : RightComod A) :
    LinMap (tensorMod V.Mod W.Mod) (tensorMod (tensorMod V.Mod W.Mod) A.Mod) :=
  LinMap.comp (tensorMap (LinMap.id (tensorMod V.Mod W.Mod)) A.mul)
    (LinMap.comp (tensorInterchange V.Mod A.Mod W.Mod A.Mod)
      (tensorMap V.coact W.coact))

def trivRightCoact {k : CRing} (A : Bialgebra k) (M : KMod k) :
    LinMap M (tensorMod M A.Mod) :=
  LinMap.comp (tensorMap (LinMap.id M) A.unit) (tensorRidInv M)

def RightComod.unit {k : CRing} (A : Bialgebra k) : RightComod A where
  Mod := KMod.self k
  coact := trivRightCoact A (KMod.self k)
  coact_coassoc := by
    have ext : ∀ {P Q : KMod k} {f g : LinMap P Q}, (∀ x, f.toFun x = g.toFun x) → f = g := by intro P Q f g h; cases f; cases g; have hf := funext h; subst hf; rfl
    apply ext
    intro r
    have hcu := congrArg (fun f => f.toFun k.one) A.comul_unit
    exact congrArg (tmul (M := KMod.self k) r) hcu
  coact_counit := by
    have ext : ∀ {P Q : KMod k} {f g : LinMap P Q}, (∀ x, f.toFun x = g.toFun x) → f = g := by intro P Q f g h; cases f; cases g; have hf := funext h; subst hf; rfl
    apply ext
    intro r
    have hcu := congrArg (fun f => f.toFun k.one) A.counit_unit
    exact Eq.trans (congrArg (fun s => k.mul s r) hcu) (k.one_mul r)

def RightComod.regular {k : CRing} (A : Bialgebra k) : RightComod A where
  Mod := A.Mod
  coact := A.comul
  coact_coassoc := A.comul_coassoc
  coact_counit := A.counit_right

-- ============================================================================
-- Section 4: Drinfeld Centers Z_r(M_A), Z_l(M_A), Z_l(M^A), Z_r(M^A)
-- ============================================================================

structure RightDrinfeldMod {k : CRing} (A : Bialgebra k) where
  obj : RightMod A
  halfBraid : (W : RightMod A) → LinIso (tensorMod obj.Mod W.Mod) (tensorMod W.Mod obj.Mod)
  halfBraid_act : ∀ (W : RightMod A),
    LinMap.comp (halfBraid W).toLin (diagRightAct obj W) =
      LinMap.comp (diagRightAct W obj) (tensorMap (halfBraid W).toLin (LinMap.id A.Mod))
  halfBraid_nat : ∀ {W₁ W₂ : RightMod A} (f : RightModHom W₁ W₂),
    LinMap.comp (halfBraid W₂).toLin (tensorMap (LinMap.id obj.Mod) f.toLin) =
      LinMap.comp (tensorMap f.toLin (LinMap.id obj.Mod)) (halfBraid W₁).toLin
  halfBraid_unit :
    (halfBraid (RightMod.unit A)).toLin = tensorSwap obj.Mod (KMod.self k)
  halfBraid_hex : ∀ (W₁ W₂ : RightMod A) (actAssoc) (actUnit),
    let W₁₂ : RightMod A :=
      { Mod := tensorMod W₁.Mod W₂.Mod, act := diagRightAct W₁ W₂, act_assoc := actAssoc, act_unit := actUnit }
    LinMap.comp (tensorAssoc W₁.Mod W₂.Mod obj.Mod) (halfBraid W₁₂).toLin =
      LinMap.comp (tensorMap (LinMap.id W₁.Mod) (halfBraid W₂).toLin)
        (LinMap.comp (tensorAssoc W₁.Mod obj.Mod W₂.Mod)
          (LinMap.comp (tensorMap (halfBraid W₁).toLin (LinMap.id W₂.Mod))
            (tensorAssocInv obj.Mod W₁.Mod W₂.Mod)))

structure LeftDrinfeldMod {k : CRing} (A : Bialgebra k) where
  obj : RightMod A
  halfBraid : (W : RightMod A) → LinIso (tensorMod W.Mod obj.Mod) (tensorMod obj.Mod W.Mod)
  halfBraid_act : ∀ (W : RightMod A),
    LinMap.comp (halfBraid W).toLin (diagRightAct W obj) =
      LinMap.comp (diagRightAct obj W) (tensorMap (halfBraid W).toLin (LinMap.id A.Mod))
  halfBraid_nat : ∀ {W₁ W₂ : RightMod A} (f : RightModHom W₁ W₂),
    LinMap.comp (halfBraid W₂).toLin (tensorMap f.toLin (LinMap.id obj.Mod)) =
      LinMap.comp (tensorMap (LinMap.id obj.Mod) f.toLin) (halfBraid W₁).toLin
  halfBraid_unit :
    (halfBraid (RightMod.unit A)).toLin = tensorSwap (KMod.self k) obj.Mod
  halfBraid_hex : ∀ (W₁ W₂ : RightMod A) (actAssoc) (actUnit),
    let W₁₂ : RightMod A :=
      { Mod := tensorMod W₁.Mod W₂.Mod, act := diagRightAct W₁ W₂, act_assoc := actAssoc, act_unit := actUnit }
    LinMap.comp (tensorAssocInv obj.Mod W₁.Mod W₂.Mod) (halfBraid W₁₂).toLin =
      LinMap.comp (tensorMap (halfBraid W₁).toLin (LinMap.id W₂.Mod))
        (LinMap.comp (tensorAssocInv W₁.Mod obj.Mod W₂.Mod)
          (LinMap.comp (tensorMap (LinMap.id W₁.Mod) (halfBraid W₂).toLin)
            (tensorAssoc W₁.Mod W₂.Mod obj.Mod)))

structure LeftDrinfeldComod {k : CRing} (A : Bialgebra k) where
  obj : RightComod A
  halfBraid : (W : RightComod A) → LinIso (tensorMod W.Mod obj.Mod) (tensorMod obj.Mod W.Mod)
  halfBraid_coact : ∀ (W : RightComod A),
    LinMap.comp (diagRightCoact obj W) (halfBraid W).toLin =
      LinMap.comp (tensorMap (halfBraid W).toLin (LinMap.id A.Mod)) (diagRightCoact W obj)
  halfBraid_nat : ∀ {W₁ W₂ : RightComod A} (f : RightComodHom W₁ W₂),
    LinMap.comp (halfBraid W₂).toLin (tensorMap f.toLin (LinMap.id obj.Mod)) =
      LinMap.comp (tensorMap (LinMap.id obj.Mod) f.toLin) (halfBraid W₁).toLin
  halfBraid_unit :
    (halfBraid (RightComod.unit A)).toLin = tensorSwap (KMod.self k) obj.Mod
  halfBraid_hex : ∀ (W₁ W₂ : RightComod A) (coactCoassoc) (coactCounit),
    let W₁₂ : RightComod A :=
      { Mod := tensorMod W₁.Mod W₂.Mod, coact := diagRightCoact W₁ W₂, coact_coassoc := coactCoassoc, coact_counit := coactCounit }
    LinMap.comp (tensorAssocInv obj.Mod W₁.Mod W₂.Mod) (halfBraid W₁₂).toLin =
      LinMap.comp (tensorMap (halfBraid W₁).toLin (LinMap.id W₂.Mod))
        (LinMap.comp (tensorAssocInv W₁.Mod obj.Mod W₂.Mod)
          (LinMap.comp (tensorMap (LinMap.id W₁.Mod) (halfBraid W₂).toLin)
            (tensorAssoc W₁.Mod W₂.Mod obj.Mod)))

structure RightDrinfeldComod {k : CRing} (A : Bialgebra k) where
  obj : RightComod A
  halfBraid : (W : RightComod A) → LinIso (tensorMod obj.Mod W.Mod) (tensorMod W.Mod obj.Mod)
  halfBraid_coact : ∀ (W : RightComod A),
    LinMap.comp (diagRightCoact W obj) (halfBraid W).toLin =
      LinMap.comp (tensorMap (halfBraid W).toLin (LinMap.id A.Mod)) (diagRightCoact obj W)
  halfBraid_nat : ∀ {W₁ W₂ : RightComod A} (f : RightComodHom W₁ W₂),
    LinMap.comp (halfBraid W₂).toLin (tensorMap (LinMap.id obj.Mod) f.toLin) =
      LinMap.comp (tensorMap f.toLin (LinMap.id obj.Mod)) (halfBraid W₁).toLin
  halfBraid_unit :
    (halfBraid (RightComod.unit A)).toLin = tensorSwap obj.Mod (KMod.self k)
  halfBraid_hex : ∀ (W₁ W₂ : RightComod A) (coactCoassoc) (coactCounit),
    let W₁₂ : RightComod A :=
      { Mod := tensorMod W₁.Mod W₂.Mod, coact := diagRightCoact W₁ W₂, coact_coassoc := coactCoassoc, coact_counit := coactCounit }
    LinMap.comp (tensorAssoc W₁.Mod W₂.Mod obj.Mod) (halfBraid W₁₂).toLin =
      LinMap.comp (tensorMap (LinMap.id W₁.Mod) (halfBraid W₂).toLin)
        (LinMap.comp (tensorAssoc W₁.Mod obj.Mod W₂.Mod)
          (LinMap.comp (tensorMap (halfBraid W₁).toLin (LinMap.id W₂.Mod))
            (tensorAssocInv obj.Mod W₁.Mod W₂.Mod)))

def IsZModRightHom {k : CRing} {A : Bialgebra k}
    (Z₁ Z₂ : RightDrinfeldMod A) (f : RightModHom Z₁.obj Z₂.obj) : Prop :=
  ∀ (W : RightMod A),
    LinMap.comp (tensorMap (LinMap.id W.Mod) f.toLin) (Z₁.halfBraid W).toLin =
      LinMap.comp (Z₂.halfBraid W).toLin (tensorMap f.toLin (LinMap.id W.Mod))

def IsZModLeftHom {k : CRing} {A : Bialgebra k}
    (Z₁ Z₂ : LeftDrinfeldMod A) (f : RightModHom Z₁.obj Z₂.obj) : Prop :=
  ∀ (W : RightMod A),
    LinMap.comp (tensorMap f.toLin (LinMap.id W.Mod)) (Z₁.halfBraid W).toLin =
      LinMap.comp (Z₂.halfBraid W).toLin (tensorMap (LinMap.id W.Mod) f.toLin)

def IsZComodLeftHom {k : CRing} {A : Bialgebra k}
    (Z₁ Z₂ : LeftDrinfeldComod A) (f : RightComodHom Z₁.obj Z₂.obj) : Prop :=
  ∀ (W : RightComod A),
    LinMap.comp (tensorMap f.toLin (LinMap.id W.Mod)) (Z₁.halfBraid W).toLin =
      LinMap.comp (Z₂.halfBraid W).toLin (tensorMap (LinMap.id W.Mod) f.toLin)

def IsZComodRightHom {k : CRing} {A : Bialgebra k}
    (Z₁ Z₂ : RightDrinfeldComod A) (f : RightComodHom Z₁.obj Z₂.obj) : Prop :=
  ∀ (W : RightComod A),
    LinMap.comp (tensorMap (LinMap.id W.Mod) f.toLin) (Z₁.halfBraid W).toLin =
      LinMap.comp (Z₂.halfBraid W).toLin (tensorMap f.toLin (LinMap.id W.Mod))

-- ============================================================================
-- Section 5: Yetter-Drinfeld Categories ^A YD_A, _A YD^A, and YD^A_A
-- ============================================================================

def ydLeftRightLHS {k : CRing} {A : Bialgebra k}
    (V : RightMod A) (coact : LinMap V.Mod (tensorMod A.Mod V.Mod)) :
    LinMap (tensorMod V.Mod A.Mod) (tensorMod A.Mod V.Mod) :=
  LinMap.comp (tensorMap A.mul (LinMap.id V.Mod))
    (LinMap.comp (tensorAssocInv A.Mod A.Mod V.Mod)
      (LinMap.comp (tensorSwap (tensorMod A.Mod V.Mod) A.Mod)
        (LinMap.comp (tensorMap (LinMap.comp coact V.act) (LinMap.id A.Mod))
          (LinMap.comp (tensorAssocInv V.Mod A.Mod A.Mod)
            (tensorMap (LinMap.id V.Mod) A.comul)))))

def ydLeftRightRHS {k : CRing} {A : Bialgebra k}
    (V : RightMod A) (coact : LinMap V.Mod (tensorMod A.Mod V.Mod)) :
    LinMap (tensorMod V.Mod A.Mod) (tensorMod A.Mod V.Mod) :=
  LinMap.comp (tensorMap A.mul V.act)
    (LinMap.comp (tensorInterchange A.Mod V.Mod A.Mod A.Mod)
      (tensorMap coact A.comul))

structure YDLeftRight {k : CRing} (A : Bialgebra k) where
  mod : RightMod A
  coact : LinMap mod.Mod (tensorMod A.Mod mod.Mod)
  coact_coassoc :
    LinMap.comp (tensorMap A.comul (LinMap.id mod.Mod)) coact =
      LinMap.comp (tensorAssocInv A.Mod A.Mod mod.Mod) (LinMap.comp (tensorMap (LinMap.id A.Mod) coact) coact)
  coact_counit :
    LinMap.comp (tensorLid mod.Mod) (LinMap.comp (tensorMap A.counit (LinMap.id mod.Mod)) coact) =
      LinMap.id mod.Mod
  yd_compat : ydLeftRightLHS mod coact = ydLeftRightRHS mod coact

def ydLeftModRightComodLHS {k : CRing} {A : Bialgebra k}
    (V : RightComod A) (act : LinMap (tensorMod A.Mod V.Mod) V.Mod) :
    LinMap (tensorMod A.Mod V.Mod) (tensorMod V.Mod A.Mod) :=
  LinMap.comp (tensorMap (LinMap.id V.Mod) A.mul)
    (LinMap.comp (tensorAssoc V.Mod A.Mod A.Mod)
      (LinMap.comp (tensorSwap A.Mod (tensorMod V.Mod A.Mod))
        (LinMap.comp (tensorMap (LinMap.id A.Mod) (LinMap.comp V.coact act))
          (LinMap.comp (tensorAssoc A.Mod A.Mod V.Mod)
            (tensorMap A.comul (LinMap.id V.Mod))))))

def ydLeftModRightComodRHS {k : CRing} {A : Bialgebra k}
    (V : RightComod A) (act : LinMap (tensorMod A.Mod V.Mod) V.Mod) :
    LinMap (tensorMod A.Mod V.Mod) (tensorMod V.Mod A.Mod) :=
  LinMap.comp (tensorMap act A.mul)
    (LinMap.comp (tensorInterchange A.Mod A.Mod V.Mod A.Mod)
      (tensorMap A.comul V.coact))

structure YDLeftModRightComod {k : CRing} (A : Bialgebra k) where
  comod : RightComod A
  act : LinMap (tensorMod A.Mod comod.Mod) comod.Mod
  act_assoc :
    LinMap.comp act (tensorMap A.mul (LinMap.id comod.Mod)) =
      LinMap.comp act (LinMap.comp (tensorMap (LinMap.id A.Mod) act) (tensorAssoc A.Mod A.Mod comod.Mod))
  act_unit :
    LinMap.comp act (LinMap.comp (tensorMap A.unit (LinMap.id comod.Mod)) (tensorLidInv comod.Mod)) =
      LinMap.id comod.Mod
  yd_compat : ydLeftModRightComodLHS comod act = ydLeftModRightComodRHS comod act

def ydRightRightLHS {k : CRing} {A : Bialgebra k}
    (V : RightMod A) (coact : LinMap V.Mod (tensorMod V.Mod A.Mod)) :
    LinMap (tensorMod V.Mod A.Mod) (tensorMod V.Mod A.Mod) :=
  LinMap.comp (tensorMap (LinMap.id V.Mod) A.mul)
    (LinMap.comp (tensorAssoc V.Mod A.Mod A.Mod)
      (LinMap.comp (tensorMap (tensorSwap A.Mod V.Mod) (LinMap.id A.Mod))
        (LinMap.comp (tensorAssocInv A.Mod V.Mod A.Mod)
          (LinMap.comp (tensorMap (LinMap.id A.Mod) (LinMap.comp coact V.act))
            (LinMap.comp (tensorAssoc A.Mod V.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap V.Mod A.Mod) (LinMap.id A.Mod))
                (LinMap.comp (tensorAssocInv V.Mod A.Mod A.Mod)
                  (tensorMap (LinMap.id V.Mod) A.comul))))))))

def ydRightRightRHS {k : CRing} {A : Bialgebra k}
    (V : RightMod A) (coact : LinMap V.Mod (tensorMod V.Mod A.Mod)) :
    LinMap (tensorMod V.Mod A.Mod) (tensorMod V.Mod A.Mod) :=
  LinMap.comp (tensorMap V.act A.mul)
    (LinMap.comp (tensorInterchange V.Mod A.Mod A.Mod A.Mod)
      (tensorMap coact A.comul))

structure YDRightRight {k : CRing} (A : Bialgebra k) where
  mod : RightMod A
  coact : LinMap mod.Mod (tensorMod mod.Mod A.Mod)
  coact_coassoc :
    LinMap.comp (tensorMap (LinMap.id mod.Mod) A.comul) coact =
      LinMap.comp (tensorAssoc mod.Mod A.Mod A.Mod) (LinMap.comp (tensorMap coact (LinMap.id A.Mod)) coact)
  coact_counit :
    LinMap.comp (tensorRid mod.Mod) (LinMap.comp (tensorMap (LinMap.id mod.Mod) A.counit) coact) =
      LinMap.id mod.Mod
  yd_compat : ydRightRightLHS mod coact = ydRightRightRHS mod coact

def YDRightRight.toRightComod {k : CRing} {A : Bialgebra k} (V : YDRightRight A) : RightComod A where
  Mod := V.mod.Mod
  coact := V.coact
  coact_coassoc := V.coact_coassoc
  coact_counit := V.coact_counit

-- ============================================================================
-- Section 6: Canonical Extraction and Half-Braiding Formulas (Bound into main)
-- ============================================================================

def extractLeftCoact {k : CRing} {A : Bialgebra k} (Z : RightDrinfeldMod A) :
    LinMap Z.obj.Mod (tensorMod A.Mod Z.obj.Mod) :=
  LinMap.comp (Z.halfBraid (RightMod.regular A)).toLin
    (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.unit) (tensorRidInv Z.obj.Mod))

def halfBraidOfYDLeftRight {k : CRing} {A : Bialgebra k}
    (V : YDLeftRight A) (W : RightMod A) :
    LinMap (tensorMod V.mod.Mod W.Mod) (tensorMod W.Mod V.mod.Mod) :=
  LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
    (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
      (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod)
        (tensorMap V.coact (LinMap.id W.Mod))))

def extractLeftAct {k : CRing} {A : Bialgebra k} (Z : LeftDrinfeldComod A) :
    LinMap (tensorMod A.Mod Z.obj.Mod) Z.obj.Mod :=
  LinMap.comp (tensorRid Z.obj.Mod)
    (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.counit)
      (Z.halfBraid (RightComod.regular A)).toLin)

def halfBraidOfYDLeftModRightComod {k : CRing} {A : Bialgebra k}
    (V : YDLeftModRightComod A) (W : RightComod A) :
    LinMap (tensorMod W.Mod V.comod.Mod) (tensorMod V.comod.Mod W.Mod) :=
  LinMap.comp (tensorSwap W.Mod V.comod.Mod)
    (LinMap.comp (tensorMap (LinMap.id W.Mod) V.act)
      (LinMap.comp (tensorAssoc W.Mod A.Mod V.comod.Mod)
        (tensorMap W.coact (LinMap.id V.comod.Mod))))

def extractRightCoact {k : CRing} {A : Bialgebra k} (Z : LeftDrinfeldMod A) :
    LinMap Z.obj.Mod (tensorMod Z.obj.Mod A.Mod) :=
  LinMap.comp (Z.halfBraid (RightMod.regular A)).toLin
    (LinMap.comp (tensorMap A.unit (LinMap.id Z.obj.Mod)) (tensorLidInv Z.obj.Mod))

def halfBraidOfYDRightRightMod {k : CRing} {A : Bialgebra k}
    (V : YDRightRight A) (W : RightMod A) :
    LinMap (tensorMod W.Mod V.mod.Mod) (tensorMod V.mod.Mod W.Mod) :=
  LinMap.comp (tensorMap (LinMap.id V.mod.Mod) W.act)
    (LinMap.comp (tensorAssoc V.mod.Mod W.Mod A.Mod)
      (LinMap.comp (tensorMap (tensorSwap W.Mod V.mod.Mod) (LinMap.id A.Mod))
        (LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
          (tensorMap (LinMap.id W.Mod) V.coact))))

def extractRightAct {k : CRing} {A : Bialgebra k} (Z : RightDrinfeldComod A) :
    LinMap (tensorMod Z.obj.Mod A.Mod) Z.obj.Mod :=
  LinMap.comp (tensorLid Z.obj.Mod)
    (LinMap.comp (tensorMap A.counit (LinMap.id Z.obj.Mod))
      (Z.halfBraid (RightComod.regular A)).toLin)

def halfBraidOfYDRightRightComod {k : CRing} {A : Bialgebra k}
    (V : YDRightRight A) (W : RightComod A) :
    LinMap (tensorMod V.mod.Mod W.Mod) (tensorMod W.Mod V.mod.Mod) :=
  LinMap.comp (tensorMap (LinMap.id W.Mod) V.mod.act)
    (LinMap.comp (tensorAssoc W.Mod V.mod.Mod A.Mod)
      (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id A.Mod))
        (LinMap.comp (tensorAssocInv V.mod.Mod W.Mod A.Mod)
          (tensorMap (LinMap.id V.mod.Mod) W.coact))))

-- ============================================================================
-- Section 7: Infinite-Dimensional Witnesses (Z[Z] and Z[N])
-- ============================================================================

def intCRing : CRing where
  Carrier := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add

def linComb {k : CRing} (M : KMod k) : List k.Carrier → List M.Carrier → M.Carrier
  | [], _ => M.zero
  | _, [] => M.zero
  | r :: rs, x :: xs => M.add (M.smul r x) (linComb M rs xs)

def IsInfiniteRank (M : KMod intCRing) : Prop :=
  ∀ B : List M.Carrier, ∃ x : M.Carrier, ∀ cs : List Int, linComb M cs B ≠ x

def laurentEval (l : List (Int × Int)) (n : Int) : Int :=
  l.foldl (fun acc p => if p.1 == n then acc + p.2 else acc) 0

def LaurentRel (l₁ l₂ : List (Int × Int)) : Prop :=
  ∀ n : Int, laurentEval l₁ n = laurentEval l₂ n

def IntLaurent : Type :=
  Quot LaurentRel

def laurentBasis (n : Int) : IntLaurent :=
  Quot.mk LaurentRel [(n, 1)]

def polyEval (l : List (Nat × Int)) (n : Nat) : Int :=
  l.foldl (fun acc p => if p.1 == n then acc + p.2 else acc) 0

def PolyRel (l₁ l₂ : List (Nat × Int)) : Prop :=
  ∀ n : Nat, polyEval l₁ n = polyEval l₂ n

def IntPoly : Type :=
  Quot PolyRel

def polyBasis (n : Nat) : IntPoly :=
  Quot.mk PolyRel [(n, 1)]

-- ============================================================================
-- Section 8: Main Theorem
-- ============================================================================

theorem main :
    -- (1) General Hopf algebra (arbitrary dimension, arbitrary antipode):
    --     Canonical braided monoidal isomorphism Z_r(M_A) ≅ ^A YD_A
    (∀ (k : CRing) (A : HopfAlgebra k),
      ∃ (toYD : RightDrinfeldMod A.toBialgebra → YDLeftRight A.toBialgebra)
        (ofYD : YDLeftRight A.toBialgebra → RightDrinfeldMod A.toBialgebra),
        (∀ Z, ∃ h : (toYD Z).mod = Z.obj,
          h ▸ (toYD Z).coact = extractLeftCoact Z) ∧
        (∀ V, ∃ h : (ofYD V).obj = V.mod,
          ∀ W, h ▸ ((ofYD V).halfBraid W).toLin = halfBraidOfYDLeftRight V W) ∧
        (∀ Z, ofYD (toYD Z) = Z) ∧
        (∀ V, toYD (ofYD V) = V) ∧
        (∀ Z₁ Z₂ (f : RightModHom Z₁.obj Z₂.obj),
          IsZModRightHom Z₁ Z₂ f ↔
            LinMap.comp (extractLeftCoact Z₂) f.toLin =
              LinMap.comp (tensorMap (LinMap.id A.Mod) f.toLin) (extractLeftCoact Z₁))) ∧

    -- (2) General Hopf algebra (arbitrary dimension, arbitrary antipode):
    --     Canonical braided monoidal isomorphism Z_l(M^A) ≅ _A YD^A
    (∀ (k : CRing) (A : HopfAlgebra k),
      ∃ (toYD : LeftDrinfeldComod A.toBialgebra → YDLeftModRightComod A.toBialgebra)
        (ofYD : YDLeftModRightComod A.toBialgebra → LeftDrinfeldComod A.toBialgebra),
        (∀ Z, ∃ h : (toYD Z).comod = Z.obj,
          h ▸ (toYD Z).act = extractLeftAct Z) ∧
        (∀ V, ∃ h : (ofYD V).obj = V.comod,
          ∀ W, h ▸ ((ofYD V).halfBraid W).toLin = halfBraidOfYDLeftModRightComod V W) ∧
        (∀ Z, ofYD (toYD Z) = Z) ∧
        (∀ V, toYD (ofYD V) = V) ∧
        (∀ Z₁ Z₂ (f : RightComodHom Z₁.obj Z₂.obj),
          IsZComodLeftHom Z₁ Z₂ f ↔
            LinMap.comp f.toLin (extractLeftAct Z₁) =
              LinMap.comp (extractLeftAct Z₂) (tensorMap (LinMap.id A.Mod) f.toLin))) ∧

    -- (3) Hopf algebra with bijective antipode (arbitrary dimension):
    --     Canonical braided monoidal isomorphisms Z_l(M_A) ≅ YD^A_A ≅ Z_r(M^A)
    (∀ (k : CRing) (A : HopfAlgebra k) (_ : BijectiveAntipode A),
      ∃ (toYDMod : LeftDrinfeldMod A.toBialgebra → YDRightRight A.toBialgebra)
        (ofYDMod : YDRightRight A.toBialgebra → LeftDrinfeldMod A.toBialgebra)
        (toYDComod : RightDrinfeldComod A.toBialgebra → YDRightRight A.toBialgebra)
        (ofYDComod : YDRightRight A.toBialgebra → RightDrinfeldComod A.toBialgebra),
        -- Z_l(M_A) ≅ YD^A_A
        (∀ Z, ∃ h : (toYDMod Z).mod = Z.obj,
          h ▸ (toYDMod Z).coact = extractRightCoact Z) ∧
        (∀ V, ∃ h : (ofYDMod V).obj = V.mod,
          ∀ W, h ▸ ((ofYDMod V).halfBraid W).toLin = halfBraidOfYDRightRightMod V W) ∧
        (∀ Z, ofYDMod (toYDMod Z) = Z) ∧
        (∀ V, toYDMod (ofYDMod V) = V) ∧
        (∀ Z₁ Z₂ (f : RightModHom Z₁.obj Z₂.obj),
          IsZModLeftHom Z₁ Z₂ f ↔
            LinMap.comp (extractRightCoact Z₂) f.toLin =
              LinMap.comp (tensorMap f.toLin (LinMap.id A.Mod)) (extractRightCoact Z₁)) ∧
        -- Z_r(M^A) ≅ YD^A_A
        (∀ Z, ∃ h : (toYDComod Z).toRightComod = Z.obj,
          (congrArg RightComod.Mod h) ▸ (toYDComod Z).mod.act = extractRightAct Z) ∧
        (∀ V, ∃ h : (ofYDComod V).obj = V.toRightComod,
          ∀ W, (@Eq.trans (KMod k) (ofYDComod V).obj.Mod V.toRightComod.Mod V.mod.Mod (congrArg RightComod.Mod h) rfl) ▸
            ((ofYDComod V).halfBraid W).toLin = halfBraidOfYDRightRightComod V W) ∧
        (∀ Z, ofYDComod (toYDComod Z) = Z) ∧
        (∀ V, toYDComod (ofYDComod V) = V) ∧
        (∀ Z₁ Z₂ (f : RightComodHom Z₁.obj Z₂.obj),
          IsZComodRightHom Z₁ Z₂ f ↔
            LinMap.comp f.toLin (extractRightAct Z₁) =
              LinMap.comp (extractRightAct Z₂) (tensorMap f.toLin (LinMap.id A.Mod))) ∧
        -- Unified braiding identity: Z_l(M_A) and Z_r(M^A) induce the exact same
        -- braiding on V ⊗ U for every V, U in YD^A_A
        (∀ (V U : YDRightRight A.toBialgebra),
          halfBraidOfYDRightRightMod U V.mod =
            halfBraidOfYDRightRightComod V U.toRightComod)) ∧

    -- (4) Non-degenerate infinite-dimensional positive witness:
    --     Z[Z] is an infinite-rank Hopf algebra with bijective antipode carrying
    --     a nontrivial YD^A_A module whose Drinfeld braiding differs from tensorSwap
    (∃ (A : HopfAlgebra intCRing) (_ : BijectiveAntipode A),
      A.Mod.Carrier = IntLaurent ∧
      IsInfiniteRank A.Mod ∧
      ∃ (V : YDRightRight A.toBialgebra),
        halfBraidOfYDRightRightMod V V.mod ≠ tensorSwap V.mod.Mod V.mod.Mod) ∧

    -- (5) Negative witness 1 (Yetter-Drinfeld compatibility is non-vacuous):
    --     On Z[Z], the regular right module + regular right comodule fails
    --     ydRightRightLHS = ydRightRightRHS
    (∃ (A : HopfAlgebra intCRing),
      A.Mod.Carrier = IntLaurent ∧
      ydRightRightLHS (RightMod.regular A.toBialgebra) A.comul ≠
        ydRightRightRHS (RightMod.regular A.toBialgebra) A.comul) ∧

    -- (6) Negative witness 2 (Hopf antipode is necessary for invertibility):
    --     On the monoid bialgebra Z[N] (no antipode), there exists a YDLeftRight
    --     module whose induced half-braiding at the regular module has no right inverse
    (∃ (B : Bialgebra intCRing) (V : YDLeftRight B),
      B.Mod.Carrier = IntPoly ∧
      ¬ ∃ inv : LinMap (tensorMod B.Mod V.mod.Mod) (tensorMod V.mod.Mod B.Mod),
          LinMap.comp (halfBraidOfYDLeftRight V (RightMod.regular B)) inv =
            LinMap.id (tensorMod B.Mod V.mod.Mod)) := by
  sorry

end OMA.S_mo_498672
