import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Tensor-Hom Adjunction for Modules over k-Linear Categories and Hochschild Dual

MathOverflow 498514: *Tensor Hom adjunction in module categories*.

For a field `k` and a `k`-linear category `C`, a left `C`-module is a `k`-linear functor
`C → Mod_k` and a right `C`-module is a contravariant `k`-linear functor `Cᵒᵖ → Mod_k`.
Their balanced tensor product (coend) `P ⊗_C Q` is a `k`-module, and for any `k`-module `V`,
the pointwise Hom functor `c ↦ Hom_k(P(c), V)` reverses variance to become a left `C`-module,
yielding the natural tensor-hom isomorphism
`Hom_k(P ⊗_C Q, V) ≅ Hom_{Mod_C}(Q, Hom_k(P(-), V))`.

Specializing to the enveloping category `Xᵉ = X ⊗_k Xᵒᵖ` of a `k`-linear category `X`,
the diagonal bimodule appears with opposite variances as a left `Xᵉ`-module
`X_Δ^L(x, y) = Hom_X(y, x)` and as a right `Xᵉ`-module `X_Δ^R(x, y) = Hom_X(x, y)`.
Pointwise linear dualizing `X_Δ^R` reverses variance and yields the left `Xᵉ`-module
`X^∨(x, y) = Hom_k(Hom_X(x, y), k)`, explaining the apparent flip of `(x, y)` and
establishing the canonical isomorphism
`Hom_k(X_Δ^R ⊗_{Xᵉ} X_Δ^L, k) ≅ Hom_{Mod_{Xᵉ}}(X_Δ^L, X^∨)`.
-/

open scoped TensorProduct

namespace OMA.S_mo_498514

/-- A `k`-linear category over a field `k`. -/
structure KLinCat (k : Type 0) [Field k] where
  Obj : Type 0
  Hom : Obj → Obj → Type 0
  homAdd : ∀ X Y : Obj, AddCommGroup (Hom X Y)
  homMod : ∀ X Y : Obj, Module k (Hom X Y)
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, @LinearMap k k _ _ (RingHom.id k) (Hom Y Z)
    (@LinearMap k k _ _ (RingHom.id k) (Hom X Y) (Hom X Z)
      (homAdd X Y).toAddCommMonoid (homAdd X Z).toAddCommMonoid (homMod X Y) (homMod X Z))
    (homAdd Y Z).toAddCommMonoid _ (homMod Y Z) _
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

instance {k : Type 0} [Field k] (C : KLinCat k) (X Y : C.Obj) : AddCommGroup (C.Hom X Y) :=
  C.homAdd X Y

instance {k : Type 0} [Field k] (C : KLinCat k) (X Y : C.Obj) : Module k (C.Hom X Y) :=
  C.homMod X Y

/-- A left `C`-module, i.e., a `k`-linear covariant functor `C → Mod_k`. -/
structure LeftMod {k : Type 0} [Field k] (C : KLinCat k) where
  obj : C.Obj → Type 0
  add : ∀ X : C.Obj, AddCommGroup (obj X)
  mod : ∀ X : C.Obj, Module k (obj X)
  map : ∀ {X Y : C.Obj},
    @LinearMap k k _ _ (RingHom.id k) (C.Hom X Y)
      (@LinearMap k k _ _ (RingHom.id k) (obj X) (obj Y)
        (add X).toAddCommMonoid (add Y).toAddCommMonoid (mod X) (mod Y))
      (C.homAdd X Y).toAddCommMonoid _ (C.homMod X Y) _
  map_id : ∀ (X : C.Obj) (m : obj X), map (C.id X) m = m
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) (m : obj X),
    map (C.comp g f) m = map g (map f m)

instance {k : Type 0} [Field k] {C : KLinCat k} (M : LeftMod C) (X : C.Obj) :
    AddCommGroup (M.obj X) := M.add X

instance {k : Type 0} [Field k] {C : KLinCat k} (M : LeftMod C) (X : C.Obj) :
    Module k (M.obj X) := M.mod X

/-- A right `C`-module, i.e., a `k`-linear contravariant functor `Cᵒᵖ → Mod_k`. -/
structure RightMod {k : Type 0} [Field k] (C : KLinCat k) where
  obj : C.Obj → Type 0
  add : ∀ X : C.Obj, AddCommGroup (obj X)
  mod : ∀ X : C.Obj, Module k (obj X)
  map : ∀ {X Y : C.Obj},
    @LinearMap k k _ _ (RingHom.id k) (C.Hom X Y)
      (@LinearMap k k _ _ (RingHom.id k) (obj Y) (obj X)
        (add Y).toAddCommMonoid (add X).toAddCommMonoid (mod Y) (mod X))
      (C.homAdd X Y).toAddCommMonoid _ (C.homMod X Y) _
  map_id : ∀ (X : C.Obj) (p : obj X), map (C.id X) p = p
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) (p : obj Z),
    map (C.comp g f) p = map f (map g p)

instance {k : Type 0} [Field k] {C : KLinCat k} (P : RightMod C) (X : C.Obj) :
    AddCommGroup (P.obj X) := P.add X

instance {k : Type 0} [Field k] {C : KLinCat k} (P : RightMod C) (X : C.Obj) :
    Module k (P.obj X) := P.mod X

/-- A morphism (natural transformation) of left `C`-modules. -/
structure LeftModHom {k : Type 0} [Field k] {C : KLinCat k} (M N : LeftMod C) where
  app : ∀ X : C.Obj, M.obj X →ₗ[k] N.obj X
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y) (m : M.obj X),
    app Y (M.map f m) = N.map f (app X m)

/-- Composition of morphisms of left `C`-modules. -/
def LeftModHom.comp {k : Type 0} [Field k] {C : KLinCat k} {L M N : LeftMod C}
    (β : LeftModHom M N) (α : LeftModHom L M) : LeftModHom L N where
  app X := (β.app X).comp (α.app X)
  naturality f l := by
    simp only [LinearMap.comp_apply, α.naturality, β.naturality]

instance {k : Type 0} [Field k] {C : KLinCat k} (M N : LeftMod C) :
    AddCommGroup (LeftModHom M N) where
  add α β := {
    app := fun X => α.app X + β.app X
    naturality := fun f m => by
      simp only [LinearMap.add_apply, α.naturality, β.naturality, map_add]
  }
  zero := {
    app := fun _ => 0
    naturality := fun _ _ => by simp only [LinearMap.zero_apply, map_zero]
  }
  neg α := {
    app := fun X => -α.app X
    naturality := fun f m => by
      simp only [LinearMap.neg_apply, α.naturality, map_neg]
  }
  nsmul n α := {
    app := fun X => n • α.app X
    naturality := fun f m => by
      simp only [LinearMap.smul_apply, α.naturality, map_nsmul]
  }
  zsmul n α := {
    app := fun X => n • α.app X
    naturality := fun f m => by
      simp only [LinearMap.smul_apply, α.naturality, map_zsmul]
  }
  add_assoc α β γ := by
    cases α; cases β; cases γ
    change LeftModHom.mk _ _ = LeftModHom.mk _ _
    congr 1; funext X; exact add_assoc _ _ _
  zero_add α := by
    cases α
    change LeftModHom.mk _ _ = LeftModHom.mk _ _
    congr 1; funext X; exact zero_add _
  add_zero α := by
    cases α
    change LeftModHom.mk _ _ = LeftModHom.mk _ _
    congr 1; funext X; exact add_zero _
  nsmul_zero α := by
    cases α
    change LeftModHom.mk _ _ = LeftModHom.mk _ _
    congr 1; funext X; exact zero_nsmul _
  nsmul_succ n α := by
    cases α
    change LeftModHom.mk _ _ = LeftModHom.mk _ _
    congr 1; funext X; exact succ_nsmul _ n
  zsmul_zero' α := by
    cases α
    change LeftModHom.mk _ _ = LeftModHom.mk _ _
    congr 1; funext X; exact zero_zsmul _
  zsmul_succ' n α := by
    cases α
    change LeftModHom.mk _ _ = LeftModHom.mk _ _
    congr 1; funext X; exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n α := by
    cases α
    change LeftModHom.mk _ _ = LeftModHom.mk _ _
    congr 1; funext X; exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel α := by
    cases α
    change LeftModHom.mk _ _ = LeftModHom.mk _ _
    congr 1; funext X; exact neg_add_cancel _
  add_comm α β := by
    cases α; cases β
    change LeftModHom.mk _ _ = LeftModHom.mk _ _
    congr 1; funext X; exact add_comm _ _

instance {k : Type 0} [Field k] {C : KLinCat k} (M N : LeftMod C) :
    Module k (LeftModHom M N) where
  smul a α := {
    app := fun X => a • α.app X
    naturality := fun f m => by
      simp only [LinearMap.smul_apply, α.naturality, map_smul]
  }
  one_smul α := by
    cases α
    change LeftModHom.mk _ _ = LeftModHom.mk _ _
    congr 1; funext X; exact one_smul k _
  mul_smul a b α := by
    cases α
    change LeftModHom.mk _ _ = LeftModHom.mk _ _
    congr 1; funext X; exact mul_smul a b _
  smul_zero a := by
    change LeftModHom.mk _ _ = LeftModHom.mk _ _
    congr 1; funext X; exact smul_zero a
  smul_add a α β := by
    cases α; cases β
    change LeftModHom.mk _ _ = LeftModHom.mk _ _
    congr 1; funext X; exact smul_add a _ _
  add_smul a b α := by
    cases α
    change LeftModHom.mk _ _ = LeftModHom.mk _ _
    congr 1; funext X; exact add_smul a b _
  zero_smul α := by
    cases α
    change LeftModHom.mk _ _ = LeftModHom.mk _ _
    congr 1; funext X; exact zero_smul k _

/-- Pointwise `Hom_k(P(-), V)` turns a right `C`-module `P` into a left `C`-module
by reversing variance. -/
def rightModHom {k : Type 0} [Field k] {C : KLinCat k} (P : RightMod C)
    (V : Type 0) [AddCommGroup V] [Module k V] : LeftMod C where
  obj X := P.obj X →ₗ[k] V
  add _ := inferInstance
  mod _ := inferInstance
  map {X Y} := {
    toFun := fun f => {
      toFun := fun φ => φ.comp (P.map f)
      map_add' := fun φ₁ φ₂ => by
        ext p; simp only [LinearMap.comp_apply, LinearMap.add_apply]
      map_smul' := fun a φ => by
        ext p; simp only [LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply]
    }
    map_add' := fun f₁ f₂ => by
      ext φ p
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
        LinearMap.add_apply, map_add]
    map_smul' := fun a f => by
      ext φ p
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
        LinearMap.smul_apply, map_smul, RingHom.id_apply]
  }
  map_id X φ := by
    ext p
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, P.map_id]
  map_comp g f φ := by
    ext p
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, P.map_comp]

/-- Postcomposition with a `k`-linear map `u : V →ₗ[k] W` induces a morphism of left `C`-modules
`Hom_k(P(-), V) → Hom_k(P(-), W)`. -/
def rightModHomPostcomp {k : Type 0} [Field k] {C : KLinCat k} (P : RightMod C)
    {V W : Type 0} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (u : V →ₗ[k] W) : LeftModHom (rightModHom P V) (rightModHom P W) where
  app X := {
    toFun := fun φ => u.comp φ
    map_add' := fun (φ₁ φ₂ : P.obj X →ₗ[k] V) => LinearMap.ext fun p => map_add u (φ₁ p) (φ₂ p)
    map_smul' := fun a (φ : P.obj X →ₗ[k] V) => LinearMap.ext fun p => map_smul u a (φ p)
  }
  naturality _ _ := LinearMap.ext fun _ => rfl

/-- Formal `k`-linear expressions for the balanced tensor product (coend) `P ⊗_C Q`. -/
inductive BTExpr {k : Type 0} [Field k] {C : KLinCat k}
    (P : RightMod C) (Q : LeftMod C) : Type 0
  | zero : BTExpr P Q
  | tmul : ∀ (X : C.Obj), P.obj X → Q.obj X → BTExpr P Q
  | add : BTExpr P Q → BTExpr P Q → BTExpr P Q
  | neg : BTExpr P Q → BTExpr P Q
  | smul : k → BTExpr P Q → BTExpr P Q

/-- Equivalence relation on `BTExpr P Q` imposing `k`-vector space axioms, `k`-bilinearity,
and the coend balancing relation `(p · f) ⊗ q ~ p ⊗ (f · q)`. -/
inductive BTRel {k : Type 0} [Field k] {C : KLinCat k}
    (P : RightMod C) (Q : LeftMod C) : BTExpr P Q → BTExpr P Q → Prop
  | refl (x) : BTRel P Q x x
  | symm {x y} : BTRel P Q x y → BTRel P Q y x
  | trans {x y z} : BTRel P Q x y → BTRel P Q y z → BTRel P Q x z
  | add_congr {x₁ x₂ y₁ y₂} : BTRel P Q x₁ x₂ → BTRel P Q y₁ y₂ →
      BTRel P Q (.add x₁ y₁) (.add x₂ y₂)
  | neg_congr {x y} : BTRel P Q x y → BTRel P Q (.neg x) (.neg y)
  | smul_congr (a) {x y} : BTRel P Q x y → BTRel P Q (.smul a x) (.smul a y)
  | add_assoc (x y z) : BTRel P Q (.add (.add x y) z) (.add x (.add y z))
  | zero_add (x) : BTRel P Q (.add .zero x) x
  | add_zero (x) : BTRel P Q (.add x .zero) x
  | neg_add_cancel (x) : BTRel P Q (.add (.neg x) x) .zero
  | add_comm (x y) : BTRel P Q (.add x y) (.add y x)
  | one_smul (x) : BTRel P Q (.smul 1 x) x
  | mul_smul (a b x) : BTRel P Q (.smul (a * b) x) (.smul a (.smul b x))
  | smul_zero (a) : BTRel P Q (.smul a .zero) .zero
  | smul_add (a x y) : BTRel P Q (.smul a (.add x y)) (.add (.smul a x) (.smul a y))
  | add_smul (a b x) : BTRel P Q (.smul (a + b) x) (.add (.smul a x) (.smul b x))
  | zero_smul (x) : BTRel P Q (.smul 0 x) .zero
  | tmul_add_left (X p₁ p₂ q) :
      BTRel P Q (.tmul X (p₁ + p₂) q) (.add (.tmul X p₁ q) (.tmul X p₂ q))
  | tmul_add_right (X p q₁ q₂) :
      BTRel P Q (.tmul X p (q₁ + q₂)) (.add (.tmul X p q₁) (.tmul X p q₂))
  | tmul_smul_left (X a p q) :
      BTRel P Q (.tmul X (a • p) q) (.smul a (.tmul X p q))
  | tmul_smul_right (X a p q) :
      BTRel P Q (.tmul X p (a • q)) (.smul a (.tmul X p q))
  | bal {X Y : C.Obj} (f : C.Hom X Y) (p : P.obj Y) (q : Q.obj X) :
      BTRel P Q (.tmul X (P.map f p) q) (.tmul Y p (Q.map f q))

/-- The balanced tensor product (coend) `P ⊗_C Q` of a right `C`-module `P` and a left `C`-module
`Q`, which is a `k`-module. -/
def BalancedTensor {k : Type 0} [Field k] {C : KLinCat k}
    (P : RightMod C) (Q : LeftMod C) : Type 0 :=
  Quot (BTRel P Q)

instance {k : Type 0} [Field k] {C : KLinCat k} (P : RightMod C) (Q : LeftMod C) :
    AddCommGroup (BalancedTensor P Q) where
  zero := Quot.mk _ .zero
  add := Quot.lift₂ (fun x y => Quot.mk _ (.add x y))
    (fun _ _ _ h => Quot.sound (BTRel.add_congr (BTRel.refl _) h))
    (fun _ _ _ h => Quot.sound (BTRel.add_congr h (BTRel.refl _)))
  neg := Quot.lift (fun x => Quot.mk _ (.neg x))
    (fun _ _ h => Quot.sound (BTRel.neg_congr h))
  nsmul n := Quot.lift (fun x => Quot.mk _ (.smul (n : k) x))
    (fun _ _ h => Quot.sound (BTRel.smul_congr (n : k) h))
  zsmul n := Quot.lift (fun x => Quot.mk _ (.smul (n : k) x))
    (fun _ _ h => Quot.sound (BTRel.smul_congr (n : k) h))
  add_assoc x y z :=
    Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.inductionOn z fun c =>
      Quot.sound (BTRel.add_assoc a b c)
  zero_add x := Quot.inductionOn x fun a => Quot.sound (BTRel.zero_add a)
  add_zero x := Quot.inductionOn x fun a => Quot.sound (BTRel.add_zero a)
  nsmul_zero x := Quot.inductionOn x fun a => by
    change Quot.mk (BTRel P Q) (BTExpr.smul ((0 : ℕ) : k) a) = Quot.mk (BTRel P Q) BTExpr.zero
    rw [Nat.cast_zero]
    exact Quot.sound (BTRel.zero_smul a)
  nsmul_succ n x := Quot.inductionOn x fun a => by
    change Quot.mk (BTRel P Q) (BTExpr.smul (((n + 1 : ℕ) : k)) a) =
      Quot.mk (BTRel P Q) (BTExpr.add (BTExpr.smul (n : k) a) a)
    rw [Nat.cast_add, Nat.cast_one]
    exact Quot.sound (BTRel.trans (BTRel.add_smul (n : k) 1 a)
      (BTRel.add_congr (BTRel.refl _) (BTRel.one_smul a)))
  zsmul_zero' x := Quot.inductionOn x fun a => by
    change Quot.mk (BTRel P Q) (BTExpr.smul ((0 : ℤ) : k) a) = Quot.mk (BTRel P Q) BTExpr.zero
    rw [Int.cast_zero]
    exact Quot.sound (BTRel.zero_smul a)
  zsmul_succ' n x := Quot.inductionOn x fun a => by
    change Quot.mk (BTRel P Q) (BTExpr.smul (((Int.ofNat n.succ : ℤ) : k)) a) =
      Quot.mk (BTRel P Q) (BTExpr.add (BTExpr.smul (((Int.ofNat n : ℤ) : k)) a) a)
    simp only [Int.ofNat_eq_natCast, Nat.cast_succ, Int.cast_add, Int.cast_natCast, Int.cast_one]
    exact Quot.sound (BTRel.trans (BTRel.add_smul (n : k) 1 a)
      (BTRel.add_congr (BTRel.refl _) (BTRel.one_smul a)))
  zsmul_neg' n x := Quot.inductionOn x fun a => by
    change Quot.mk (BTRel P Q) (BTExpr.smul (((Int.negSucc n : ℤ) : k)) a) =
      Quot.mk (BTRel P Q) (BTExpr.neg (BTExpr.smul (((Int.ofNat n.succ : ℤ) : k)) a))
    have hneg : ((Int.negSucc n : ℤ) : k) + ((Int.ofNat n.succ : ℤ) : k) = 0 := by
      rw [← Int.cast_add, Int.negSucc_eq, Int.ofNat_eq_natCast, Nat.cast_succ, neg_add_cancel, Int.cast_zero]
    have h1 : Quot.mk (BTRel P Q) (.add (.smul ((Int.negSucc n : ℤ) : k) a)
        (.smul ((Int.ofNat n.succ : ℤ) : k) a)) = Quot.mk _ .zero := by
      have h2 := Quot.sound (BTRel.add_smul ((Int.negSucc n : ℤ) : k)
        ((Int.ofNat n.succ : ℤ) : k) a)
      rw [hneg] at h2
      exact h2.symm.trans (Quot.sound (BTRel.zero_smul a))
    have h3 : Quot.mk (BTRel P Q) (.smul ((Int.negSucc n : ℤ) : k) a) =
        Quot.mk (BTRel P Q) (.add (.smul ((Int.negSucc n : ℤ) : k) a)
          (.add (.smul ((Int.ofNat n.succ : ℤ) : k) a)
            (.neg (.smul ((Int.ofNat n.succ : ℤ) : k) a)))) := by
      refine (Quot.sound (BTRel.add_zero _)).symm.trans ?_
      refine Quot.sound (BTRel.add_congr (BTRel.refl _) ?_)
      exact BTRel.symm (BTRel.trans (BTRel.add_comm _ _) (BTRel.neg_add_cancel _))
    refine h3.trans ?_
    refine (Quot.sound (BTRel.add_assoc _ _ _)).symm.trans ?_
    refine (Quot.sound (BTRel.add_congr (BTRel.symm (BTRel.add_smul _ _ _)) (BTRel.refl _))).trans ?_
    rw [hneg]
    exact Quot.sound (BTRel.trans (BTRel.add_congr (BTRel.zero_smul a) (BTRel.refl _))
      (BTRel.zero_add _))
  neg_add_cancel x := Quot.inductionOn x fun a => Quot.sound (BTRel.neg_add_cancel a)
  add_comm x y := Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
    Quot.sound (BTRel.add_comm a b)

instance {k : Type 0} [Field k] {C : KLinCat k} (P : RightMod C) (Q : LeftMod C) :
    Module k (BalancedTensor P Q) where
  smul a := Quot.lift (fun x => Quot.mk _ (.smul a x))
    (fun _ _ h => Quot.sound (BTRel.smul_congr a h))
  one_smul x := Quot.inductionOn x fun a => Quot.sound (BTRel.one_smul a)
  mul_smul a b x := Quot.inductionOn x fun c => Quot.sound (BTRel.mul_smul a b c)
  smul_zero a := Quot.sound (BTRel.smul_zero a)
  smul_add a x y := Quot.inductionOn x fun c => Quot.inductionOn y fun d =>
    Quot.sound (BTRel.smul_add a c d)
  add_smul a b x := Quot.inductionOn x fun c => Quot.sound (BTRel.add_smul a b c)
  zero_smul x := Quot.inductionOn x fun c => Quot.sound (BTRel.zero_smul c)

/-- Pure tensor `p ⊗_C q` in the balanced tensor product `P ⊗_C Q`. -/
def btPure {k : Type 0} [Field k] {C : KLinCat k} {P : RightMod C} {Q : LeftMod C}
    (X : C.Obj) (p : P.obj X) (q : Q.obj X) : BalancedTensor P Q :=
  Quot.mk _ (.tmul X p q)

/-- Functoriality of `P ⊗_C (-)` on expressions. -/
def btExprMapRight {k : Type 0} [Field k] {C : KLinCat k} (P : RightMod C)
    {Q₁ Q₂ : LeftMod C} (α : LeftModHom Q₁ Q₂) : BTExpr P Q₁ → BTExpr P Q₂
  | .zero => .zero
  | .tmul X p q => .tmul X p (α.app X q)
  | .add x y => .add (btExprMapRight P α x) (btExprMapRight P α y)
  | .neg x => .neg (btExprMapRight P α x)
  | .smul a x => .smul a (btExprMapRight P α x)

/-- Functoriality of `P ⊗_C (-)` on left `C`-module morphisms. -/
def btMapRight {k : Type 0} [Field k] {C : KLinCat k} (P : RightMod C)
    {Q₁ Q₂ : LeftMod C} (α : LeftModHom Q₁ Q₂) :
    BalancedTensor P Q₁ →ₗ[k] BalancedTensor P Q₂ where
  toFun := Quot.lift (fun x => (Quot.mk _ (btExprMapRight P α x) : BalancedTensor P Q₂)) (by
    intro x y h
    induction h with
    | refl _ => exact rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | add_congr _ _ ih₁ ih₂ =>
      exact congrArg₂ (· + · : BalancedTensor P Q₂ → BalancedTensor P Q₂ → BalancedTensor P Q₂)
        ih₁ ih₂
    | neg_congr _ ih =>
      exact congrArg (- · : BalancedTensor P Q₂ → BalancedTensor P Q₂) ih
    | smul_congr a _ ih =>
      exact congrArg (a • · : BalancedTensor P Q₂ → BalancedTensor P Q₂) ih
    | add_assoc a b c => exact Quot.sound (BTRel.add_assoc _ _ _)
    | zero_add a => exact Quot.sound (BTRel.zero_add _)
    | add_zero a => exact Quot.sound (BTRel.add_zero _)
    | neg_add_cancel a => exact Quot.sound (BTRel.neg_add_cancel _)
    | add_comm a b => exact Quot.sound (BTRel.add_comm _ _)
    | one_smul a => exact Quot.sound (BTRel.one_smul _)
    | mul_smul a b c => exact Quot.sound (BTRel.mul_smul a b _)
    | smul_zero a => exact Quot.sound (BTRel.smul_zero a)
    | smul_add a b c => exact Quot.sound (BTRel.smul_add a _ _)
    | add_smul a b c => exact Quot.sound (BTRel.add_smul a b _)
    | zero_smul a => exact Quot.sound (BTRel.zero_smul _)
    | tmul_add_left X p₁ p₂ q => exact Quot.sound (BTRel.tmul_add_left X p₁ p₂ (α.app X q))
    | tmul_add_right X p q₁ q₂ =>
      simp only [btExprMapRight, map_add]
      exact Quot.sound (BTRel.tmul_add_right X p (α.app X q₁) (α.app X q₂))
    | tmul_smul_left X a p q => exact Quot.sound (BTRel.tmul_smul_left X a p (α.app X q))
    | tmul_smul_right X a p q =>
      simp only [btExprMapRight, map_smul]
      exact Quot.sound (BTRel.tmul_smul_right X a p (α.app X q))
    | bal f p q =>
      simp only [btExprMapRight, α.naturality]
      exact Quot.sound (BTRel.bal f p (α.app _ q)))
  map_add' x y := Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => rfl
  map_smul' a x := Quot.inductionOn x fun _ => rfl

/-- The canonical tensor-hom map
`Hom_k(P ⊗_C Q, V) →ₗ[k] Hom_{Mod_C}(Q, Hom_k(P(-), V))`. -/
def tensorHomMap {k : Type 0} [Field k] {C : KLinCat k}
    (P : RightMod C) (Q : LeftMod C)
    (V : Type 0) [AddCommGroup V] [Module k V] :
    (BalancedTensor P Q →ₗ[k] V) →ₗ[k] LeftModHom Q (rightModHom P V) where
  toFun ψ := {
    app := fun X => {
      toFun := fun q => {
        toFun := fun p => ψ (btPure X p q)
        map_add' := fun p₁ p₂ => by
          change ψ (Quot.mk _ (.tmul X (p₁ + p₂) q)) = _
          rw [Quot.sound (BTRel.tmul_add_left X p₁ p₂ q)]
          exact map_add ψ (btPure X p₁ q) (btPure X p₂ q)
        map_smul' := fun a p => by
          change ψ (Quot.mk _ (.tmul X (a • p) q)) = _
          rw [Quot.sound (BTRel.tmul_smul_left X a p q)]
          exact map_smul ψ a (btPure X p q)
      }
      map_add' := fun q₁ q₂ => LinearMap.ext fun p => by
        change ψ (Quot.mk _ (.tmul X p (q₁ + q₂))) = _
        rw [Quot.sound (BTRel.tmul_add_right X p q₁ q₂)]
        exact map_add ψ (btPure X p q₁) (btPure X p q₂)
      map_smul' := fun a q => LinearMap.ext fun p => by
        change ψ (Quot.mk _ (.tmul X p (a • q))) = _
        rw [Quot.sound (BTRel.tmul_smul_right X a p q)]
        exact map_smul ψ a (btPure X p q)
    }
    naturality := fun {X Y} f q => LinearMap.ext fun p => by
      change ψ (Quot.mk _ (.tmul Y p (Q.map f q))) = ψ (Quot.mk _ (.tmul X (P.map f p) q))
      exact congrArg ψ (Quot.sound (BTRel.bal f p q)).symm
  }
  map_add' _ _ := by
    change LeftModHom.mk _ _ = LeftModHom.mk _ _
    congr 1
  map_smul' _ _ := by
    change LeftModHom.mk _ _ = LeftModHom.mk _ _
    congr 1

/-- Composition in the enveloping `k`-linear category `Xᵉ = X ⊗_k Xᵒᵖ`. -/
noncomputable def envelopingComp {k : Type 0} [Field k] (X : KLinCat k)
    {A B C : X.Obj × X.Obj} :
    (X.Hom B.1 C.1 ⊗[k] X.Hom C.2 B.2) →ₗ[k]
    (X.Hom A.1 B.1 ⊗[k] X.Hom B.2 A.2) →ₗ[k]
    (X.Hom A.1 C.1 ⊗[k] X.Hom C.2 A.2) :=
  TensorProduct.lift {
    toFun := fun f₁ => {
      toFun := fun g₁ =>
        TensorProduct.lift {
          toFun := fun f₂ => {
            toFun := fun g₂ => X.comp f₁ f₂ ⊗ₜ[k] X.comp g₂ g₁
            map_add' := fun g₂ g₂' => by
              simp only [map_add, LinearMap.add_apply, TensorProduct.tmul_add]
            map_smul' := fun a g₂ => by
              simp only [map_smul, LinearMap.smul_apply, TensorProduct.tmul_smul, RingHom.id_apply]
          }
          map_add' := fun f₂ f₂' => by
            ext g₂
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
              map_add, TensorProduct.add_tmul]
          map_smul' := fun a f₂ => by
            ext g₂
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
              map_smul, TensorProduct.smul_tmul', RingHom.id_apply]
        }
      map_add' := fun g₁ g₁' => by
        apply TensorProduct.ext'
        intro f₂ g₂
        simp only [LinearMap.add_apply, TensorProduct.lift.tmul, LinearMap.coe_mk,
          AddHom.coe_mk, map_add, TensorProduct.tmul_add]
      map_smul' := fun a g₁ => by
        apply TensorProduct.ext'
        intro f₂ g₂
        simp only [LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.coe_mk,
          AddHom.coe_mk, map_smul, TensorProduct.tmul_smul, RingHom.id_apply]
    }
    map_add' := fun f₁ f₁' => by
      apply LinearMap.ext; intro g₁
      apply TensorProduct.ext'; intro f₂ g₂
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
        TensorProduct.lift.tmul, map_add, TensorProduct.add_tmul]
    map_smul' := fun a f₁ => by
      apply LinearMap.ext; intro g₁
      apply TensorProduct.ext'; intro f₂ g₂
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
        TensorProduct.lift.tmul, map_smul, TensorProduct.smul_tmul', RingHom.id_apply]
  }

/-- The enveloping `k`-linear category `Xᵉ = X ⊗_k Xᵒᵖ`. -/
noncomputable abbrev EnvelopingCat {k : Type 0} [Field k] (X : KLinCat k) : KLinCat k where
  Obj := X.Obj × X.Obj
  Hom A B := X.Hom A.1 B.1 ⊗[k] X.Hom B.2 A.2
  homAdd _ _ := inferInstance
  homMod _ _ := inferInstance
  id A := X.id A.1 ⊗ₜ[k] X.id A.2
  comp := envelopingComp X
  id_comp {A B} u := by
    induction u using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul f g =>
      simp only [envelopingComp, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
        X.id_comp, X.comp_id]
    | add u₁ u₂ hu₁ hu₂ => simp only [map_add, hu₁, hu₂]
  comp_id {A B} u := by
    induction u using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | tmul f g =>
      simp only [envelopingComp, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
        X.comp_id, X.id_comp]
    | add u₁ u₂ hu₁ hu₂ => simp only [map_add, LinearMap.add_apply, hu₁, hu₂]
  comp_assoc {A B C D} w v u := by
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | tmul f₁ g₁ =>
      induction v using TensorProduct.induction_on with
      | zero => simp only [map_zero, LinearMap.zero_apply]
      | tmul f₂ g₂ =>
        induction u using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | tmul f₃ g₃ =>
          simp only [envelopingComp, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
            X.comp_assoc]
        | add u₁ u₂ hu₁ hu₂ => simp only [map_add, hu₁, hu₂]
      | add v₁ v₂ hv₁ hv₂ => simp only [map_add, LinearMap.add_apply, hv₁, hv₂]
    | add w₁ w₂ hw₁ hw₂ => simp only [map_add, LinearMap.add_apply, hw₁, hw₂]

/-- Action of `Xᵉ` on the left diagonal bimodule `X_Δ^L(x, y) = Hom_X(y, x)`. -/
noncomputable def diagLeftMap {k : Type 0} [Field k] (X : KLinCat k)
    {A B : X.Obj × X.Obj} :
    (X.Hom A.1 B.1 ⊗[k] X.Hom B.2 A.2) →ₗ[k] (X.Hom A.2 A.1 →ₗ[k] X.Hom B.2 B.1) :=
  TensorProduct.lift {
    toFun := fun f => {
      toFun := fun g => {
        toFun := fun h => X.comp f (X.comp h g)
        map_add' := fun h₁ h₂ => by
          simp only [map_add, LinearMap.add_apply]
        map_smul' := fun a h => by
          simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply]
      }
      map_add' := fun g₁ g₂ => by
        ext h; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
      map_smul' := fun a g => by
        ext h
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          map_smul, RingHom.id_apply]
    }
    map_add' := fun f₁ f₂ => by
      ext g h
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
    map_smul' := fun a f => by
      ext g h
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
        map_smul, RingHom.id_apply]
  }

/-- The diagonal bimodule as a left `Xᵉ`-module: `X_Δ^L(x, y) = Hom_X(y, x)`. -/
noncomputable def diagLeft {k : Type 0} [Field k] (X : KLinCat k) :
    LeftMod (EnvelopingCat X) where
  obj A := X.Hom A.2 A.1
  add _ := inferInstance
  mod _ := inferInstance
  map := diagLeftMap X
  map_id A h := by
    change diagLeftMap X (X.id A.1 ⊗ₜ[k] X.id A.2) h = h
    simp only [diagLeftMap, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
      X.comp_id, X.id_comp]
  map_comp {A B C} w v h := by
    change diagLeftMap X (envelopingComp X w v) h = diagLeftMap X w (diagLeftMap X v h)
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
    | tmul f₁ g₁ =>
      induction v using TensorProduct.induction_on with
      | zero => simp only [map_zero, LinearMap.zero_apply]
      | tmul f₂ g₂ =>
        simp only [diagLeftMap, envelopingComp, TensorProduct.lift.tmul, LinearMap.coe_mk,
          AddHom.coe_mk, X.comp_assoc]
      | add v₁ v₂ hv₁ hv₂ => simp only [map_add, LinearMap.add_apply, hv₁, hv₂]
    | add w₁ w₂ hw₁ hw₂ =>
      rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply,
        map_add, LinearMap.add_apply, hw₁, hw₂]

/-- Action of `Xᵉ` on the right diagonal bimodule `X_Δ^R(x, y) = Hom_X(x, y)`. -/
noncomputable def diagRightMap {k : Type 0} [Field k] (X : KLinCat k)
    {A B : X.Obj × X.Obj} :
    (X.Hom A.1 B.1 ⊗[k] X.Hom B.2 A.2) →ₗ[k] (X.Hom B.1 B.2 →ₗ[k] X.Hom A.1 A.2) :=
  TensorProduct.lift {
    toFun := fun f => {
      toFun := fun g => {
        toFun := fun h => X.comp g (X.comp h f)
        map_add' := fun h₁ h₂ => by
          simp only [map_add, LinearMap.add_apply]
        map_smul' := fun a h => by
          simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply]
      }
      map_add' := fun g₁ g₂ => by
        ext h; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
      map_smul' := fun a g => by
        ext h
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          map_smul, RingHom.id_apply]
    }
    map_add' := fun f₁ f₂ => by
      ext g h
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
    map_smul' := fun a f => by
      ext g h
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
        map_smul, RingHom.id_apply]
  }

/-- The diagonal bimodule as a right `Xᵉ`-module: `X_Δ^R(x, y) = Hom_X(x, y)`. -/
noncomputable def diagRight {k : Type 0} [Field k] (X : KLinCat k) :
    RightMod (EnvelopingCat X) where
  obj A := X.Hom A.1 A.2
  add _ := inferInstance
  mod _ := inferInstance
  map := diagRightMap X
  map_id A h := by
    change diagRightMap X (X.id A.1 ⊗ₜ[k] X.id A.2) h = h
    simp only [diagRightMap, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
      X.comp_id, X.id_comp]
  map_comp {A B C} w v h := by
    change diagRightMap X (envelopingComp X w v) h = diagRightMap X v (diagRightMap X w h)
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply, map_zero]
    | tmul f₁ g₁ =>
      induction v using TensorProduct.induction_on with
      | zero => simp only [map_zero, LinearMap.zero_apply]
      | tmul f₂ g₂ =>
        simp only [diagRightMap, envelopingComp, TensorProduct.lift.tmul, LinearMap.coe_mk,
          AddHom.coe_mk, X.comp_assoc]
      | add v₁ v₂ hv₁ hv₂ => simp only [map_add, LinearMap.add_apply, hv₁, hv₂]
    | add w₁ w₂ hw₁ hw₂ =>
      rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply,
        map_add, LinearMap.add_apply, map_add, hw₁, hw₂]

/-- The right dual bimodule `X^∨` as a left `Xᵉ`-module:
`X^∨(x, y) = Hom_k(Hom_X(x, y), k)`. -/
noncomputable def dualBimod {k : Type 0} [Field k] (X : KLinCat k) :
    LeftMod (EnvelopingCat X) :=
  rightModHom (diagRight X) k

/-- Degree-zero Hochschild homology `HH_0(X) = X_Δ^R ⊗_{Xᵉ} X_Δ^L` as a `k`-module. -/
noncomputable abbrev HH0 {k : Type 0} [Field k] (X : KLinCat k) : Type 0 :=
  BalancedTensor (diagRight X) (diagLeft X)

/-- Main theorem for MO 498514:
1. For any field `k`, `k`-linear category `C`, right `C`-module `P`, left `C`-module `Q`,
   and `k`-module `V`, the balanced tensor product `P ⊗_C Q` is a `k`-module and the canonical
   tensor-hom map `Hom_k(P ⊗_C Q, V) → Hom_{Mod_C}(Q, Hom_k(P(-), V))` is a `k`-linear
   bijection, natural in both `Q` and `V`.
2. For any `k`-linear category `X`, the right dual bimodule `X^∨(x, y) = Hom_k(Hom_X(x, y), k)`
   arises as the pointwise `k`-linear dual of the right `Xᵉ`-module `X_Δ^R(x, y) = Hom_X(x, y)`,
   and the canonical map `Hom_k(HH_0(X), k) → Hom_{Mod_{Xᵉ}}(X_Δ^L, X^∨)` is a `k`-linear
   bijection.
3. For every field `k`, there exists a `k`-linear category `X` with objects `x, y` where
   `X_Δ^L(x, y)` is zero (subsingleton) while `X_Δ^R(x, y)` and `X^∨(x, y)` are nontrivial,
   exhibiting the genuine variance reversal responsible for the `(x, y)` flip. -/
theorem main :
    (∀ (k : Type 0) [Field k] (C : KLinCat k) (P : RightMod C) (Q : LeftMod C)
      (V : Type 0) [AddCommGroup V] [Module k V],
      Function.Bijective (tensorHomMap P Q V)) ∧
    (∀ (k : Type 0) [Field k] (C : KLinCat k) (P : RightMod C) (Q₁ Q₂ : LeftMod C)
      (V : Type 0) [AddCommGroup V] [Module k V]
      (α : LeftModHom Q₁ Q₂) (ψ : BalancedTensor P Q₂ →ₗ[k] V),
      tensorHomMap P Q₁ V (ψ.comp (btMapRight P α)) =
        (tensorHomMap P Q₂ V ψ).comp α) ∧
    (∀ (k : Type 0) [Field k] (C : KLinCat k) (P : RightMod C) (Q : LeftMod C)
      (V W : Type 0) [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
      (u : V →ₗ[k] W) (ψ : BalancedTensor P Q →ₗ[k] V),
      tensorHomMap P Q W (u.comp ψ) =
        (rightModHomPostcomp P u).comp (tensorHomMap P Q V ψ)) ∧
    (∀ (k : Type 0) [Field k] (X : KLinCat k),
      Function.Bijective
        (tensorHomMap (diagRight X) (diagLeft X) k :
          (HH0 X →ₗ[k] k) →ₗ[k] LeftModHom (diagLeft X) (dualBimod X))) ∧
    (∀ (k : Type 0) [Field k],
      ∃ (X : KLinCat k) (x y : X.Obj),
        Subsingleton ((diagLeft X).obj (x, y)) ∧
        ¬ Subsingleton ((diagRight X).obj (x, y)) ∧
        ¬ Subsingleton ((dualBimod X).obj (x, y))) := by
  sorry

end OMA.S_mo_498514
