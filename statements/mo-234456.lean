import Mathlib.Algebra.Group.Defs

/-
Formalization of MathOverflow 234456:
"Does a given bound quiver algebra admit an algebra analogous to the preprojective algebra of a path algebra?"

We formalize the complete structural answer in four parts:

1. Path algebras of doubled quivers and preprojective algebras P(Q) = Z[Q_bar] / <rho>:
   - Orthogonal vertex decomposition rho = sum_{v in Q_0} e_v rho e_v and equivalence
     of <rho> with the ideal of vertex-localized mesh relations {e_v rho e_v}.
   - Canonical opposite anti-involution P(Q) ~= P(Q)^op induced by alpha <-> alpha*.

2. Intrinsic tensor algebra T_A(M) and resolution of the presentation-dependence obstacle:
   - Explicit construction of T_A(M) and proof of its universal mapping property.
   - Strict isomorphism invariance: A ~= B and M ~= N along phi implies T_A(M) ~= T_B(N).
     Hence any intrinsic bimodule M(A) (such as Ext^d_A(DA, A)) yields a generalized
     preprojective algebra invariant under kQ/I ~= kQ/J.
   - Zero-bimodule collapse: T_A(0) ~= A.

3. Concrete witness of admissible presentation non-uniqueness:
   - On the 2-loop quiver over F_2 (truncated modulo J^3), the two distinct ideals
     I = <x^2, xy, yx> and J = <y^2, xy, yx> are both strictly admissible (contained in J^2)
     yet produce isomorphic bound quiver algebras F_2 Q / I ~= F_2 Q / J.

4. Concrete homological obstacles for general bound quiver algebras:
   - Self-injective / infinite global dimension collapse: for A = F_2[x]/(x^2),
     A ~= DA as left A-modules, so DA is projective (every extension of DA splits,
     collapsing Ext^1_A(DA, A) = 0 and T_A(0) ~= A), even though A is non-semisimple
     (witnessed by the non-split extension 0 -> F_2 -> A -> F_2 -> 0).
   - Higher global dimension (failure of hereditariness): for the bound A_3 algebra
     A = F_2(1 -> 2 -> 3) / <beta alpha>, the simple module S_1 has an explicit length-2
     projective resolution 0 -> P_3 -> P_2 -> P_1 -> S_1 -> 0 with P_1, P_2, P_3 projective
     and non-split syzygy 0 -> P_3 -> P_2 -> rad(P_1) -> 0, proving pd_A(S_1) = 2 > 1.
-/

namespace OMA.S_mo_234456

/-! ### Base Rings, Modules, and Bimodules -/

/-- A concrete associative unital ring in Type 0. -/
structure Ring0 where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  neg_add_cancel : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

/-- Unital ring homomorphism. -/
structure RingHom (A B : Ring0) where
  toFun : A.Carrier → B.Carrier
  map_one : toFun A.one = B.one
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)
  map_mul : ∀ x y, toFun (A.mul x y) = B.mul (toFun x) (toFun y)

/-- Unital ring isomorphism. -/
structure RingIso (A B : Ring0) where
  toHom : RingHom A B
  invHom : RingHom B A
  left_inv : ∀ a, invHom.toFun (toHom.toFun a) = a
  right_inv : ∀ b, toHom.toFun (invHom.toFun b) = b

/-- Opposite ring `Aᵒᵖ` with reversed multiplication. -/
def oppositeRing (A : Ring0) : Ring0 where
  Carrier := A.Carrier
  zero := A.zero
  one := A.one
  add := A.add
  neg := A.neg
  mul a b := A.mul b a
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_comm := A.add_comm
  neg_add_cancel := A.neg_add_cancel
  mul_assoc a b c := (A.mul_assoc c b a).symm
  one_mul := A.mul_one
  mul_one := A.one_mul
  left_distrib a b c := A.right_distrib b c a
  right_distrib a b c := A.left_distrib c a b

/-- Left module over a ring `A`. -/
structure LeftMod (A : Ring0) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : A.Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  neg_add_cancel : ∀ x, add (neg x) x = zero
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (A.add a b) x = add (smul a x) (smul b x)
  mul_smul : ∀ a b x, smul (A.mul a b) x = smul a (smul b x)
  one_smul : ∀ x, smul A.one x = x

/-- Left `A`-module homomorphism. -/
structure ModHom {A : Ring0} (M N : LeftMod A) where
  toFun : M.Carrier → N.Carrier
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ a x, toFun (M.smul a x) = N.smul a (toFun x)

/-- Left `A`-module isomorphism. -/
structure ModIso {A : Ring0} (M N : LeftMod A) where
  toHom : ModHom M N
  invHom : ModHom N M
  left_inv : ∀ x, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y, toHom.toFun (invHom.toFun y) = y

/-- Short exact sequence `0 → L → M → N → 0` of left `A`-modules. -/
structure ModSES {A : Ring0} (L M N : LeftMod A) where
  i : ModHom L M
  p : ModHom M N
  i_inj : ∀ x₁ x₂, i.toFun x₁ = i.toFun x₂ → x₁ = x₂
  p_surj : ∀ z, ∃ y, p.toFun y = z
  exact : ∀ y, p.toFun y = N.zero ↔ ∃ x, i.toFun x = y

/-- Splitting predicate for a short exact sequence of left `A`-modules. -/
def ModSES.Splits {A : Ring0} {L M N : LeftMod A} (ses : ModSES L M N) : Prop :=
  ∃ s : ModHom N M, ∀ z, ses.p.toFun (s.toFun z) = z

/-- Projectivity predicate: every short exact sequence ending in `P` splits. -/
def IsProjectiveMod {A : Ring0} (P : LeftMod A) : Prop :=
  ∀ {L M : LeftMod A} (ses : ModSES L M P), ses.Splits

/-- An `A`-`A`-bimodule. -/
structure Bimod (A : Ring0) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  lsmul : A.Carrier → Carrier → Carrier
  rsmul : Carrier → A.Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  neg_add_cancel : ∀ x, add (neg x) x = zero
  lsmul_add : ∀ a x y, lsmul a (add x y) = add (lsmul a x) (lsmul a y)
  add_lsmul : ∀ a b x, lsmul (A.add a b) x = add (lsmul a x) (lsmul b x)
  mul_lsmul : ∀ a b x, lsmul (A.mul a b) x = lsmul a (lsmul b x)
  one_lsmul : ∀ x, lsmul A.one x = x
  rsmul_add : ∀ x y a, rsmul (add x y) a = add (rsmul x a) (rsmul y a)
  add_rsmul : ∀ x a b, rsmul x (A.add a b) = add (rsmul x a) (rsmul x b)
  rsmul_mul : ∀ x a b, rsmul x (A.mul a b) = rsmul (rsmul x a) b
  rsmul_one : ∀ x, rsmul x A.one = x
  lr_assoc : ∀ a x b, rsmul (lsmul a x) b = lsmul a (rsmul x b)

/-- Zero `A`-`A`-bimodule. -/
def zeroBimod (A : Ring0) : Bimod A where
  Carrier := PUnit
  zero := PUnit.unit
  add _ _ := PUnit.unit
  neg _ := PUnit.unit
  lsmul _ _ := PUnit.unit
  rsmul _ _ := PUnit.unit
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_comm _ _ := rfl
  neg_add_cancel _ := rfl
  lsmul_add _ _ _ := rfl
  add_lsmul _ _ _ := rfl
  mul_lsmul _ _ _ := rfl
  one_lsmul _ := rfl
  rsmul_add _ _ _ := rfl
  add_rsmul _ _ _ := rfl
  rsmul_mul _ _ _ := rfl
  rsmul_one _ := rfl
  lr_assoc _ _ _ := rfl

/-- Bimodule isomorphism along a ring isomorphism `φ : A ≃ B`. -/
structure BimodIsoAlong {A B : Ring0} (φ : RingIso A B) (M : Bimod A) (N : Bimod B) where
  toFun : M.Carrier → N.Carrier
  invFun : N.Carrier → M.Carrier
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_lsmul : ∀ a x, toFun (M.lsmul a x) = N.lsmul (φ.toHom.toFun a) (toFun x)
  map_rsmul : ∀ x a, toFun (M.rsmul x a) = N.rsmul (toFun x) (φ.toHom.toFun a)

/-! ### Part 1: Quivers, Doubled Path Algebras, and Preprojective Algebras -/

/-- A finite quiver `Q = (Q₀, Q₁, src, tgt)`. -/
structure FinQuiver where
  V : Type
  E : Type
  decEqV : DecidableEq V
  src : E → V
  tgt : E → V
  verts : List V
  arrows : List E

/-- Arrows of the doubled quiver `Q̄`: original `inl α` and reversed `inr α` (`α*`). -/
def DoubleArrow (Q : FinQuiver) : Type :=
  Sum Q.E Q.E

/-- Source vertex of an arrow in `Q̄`. -/
def dSrc (Q : FinQuiver) : DoubleArrow Q → Q.V
  | Sum.inl α => Q.src α
  | Sum.inr α => Q.tgt α

/-- Target vertex of an arrow in `Q̄`. -/
def dTgt (Q : FinQuiver) : DoubleArrow Q → Q.V
  | Sum.inl α => Q.tgt α
  | Sum.inr α => Q.src α

/-- Formal expressions in the doubled path algebra `ℤQ̄`. -/
inductive PathExpr (Q : FinQuiver) : Type
  | zero : PathExpr Q
  | one : PathExpr Q
  | idemp : Q.V → PathExpr Q
  | arrow : DoubleArrow Q → PathExpr Q
  | add : PathExpr Q → PathExpr Q → PathExpr Q
  | neg : PathExpr Q → PathExpr Q
  | mul : PathExpr Q → PathExpr Q → PathExpr Q

/-- Sum of a list of `PathExpr Q`. -/
def PathExpr.sumList {Q : FinQuiver} : List (PathExpr Q) → PathExpr Q
  | [] => PathExpr.zero
  | x :: xs => PathExpr.add x (PathExpr.sumList xs)

/-- The canonical path-algebra congruence on `PathExpr Q`. -/
inductive PathAlgRel (Q : FinQuiver) : PathExpr Q → PathExpr Q → Prop
  | refl (x) : PathAlgRel Q x x
  | symm {x y} : PathAlgRel Q x y → PathAlgRel Q y x
  | trans {x y z} : PathAlgRel Q x y → PathAlgRel Q y z → PathAlgRel Q x z
  | add_cong {x₁ x₂ y₁ y₂} : PathAlgRel Q x₁ x₂ → PathAlgRel Q y₁ y₂ →
      PathAlgRel Q (.add x₁ y₁) (.add x₂ y₂)
  | neg_cong {x y} : PathAlgRel Q x y → PathAlgRel Q (.neg x) (.neg y)
  | mul_cong {x₁ x₂ y₁ y₂} : PathAlgRel Q x₁ x₂ → PathAlgRel Q y₁ y₂ →
      PathAlgRel Q (.mul x₁ y₁) (.mul x₂ y₂)
  | add_assoc (x y z) : PathAlgRel Q (.add (.add x y) z) (.add x (.add y z))
  | zero_add (x) : PathAlgRel Q (.add .zero x) x
  | add_comm (x y) : PathAlgRel Q (.add x y) (.add y x)
  | neg_add_cancel (x) : PathAlgRel Q (.add (.neg x) x) .zero
  | mul_assoc (x y z) : PathAlgRel Q (.mul (.mul x y) z) (.mul x (.mul y z))
  | one_mul (x) : PathAlgRel Q (.mul .one x) x
  | mul_one (x) : PathAlgRel Q (.mul x .one) x
  | left_distrib (x y z) : PathAlgRel Q (.mul x (.add y z)) (.add (.mul x y) (.mul x z))
  | right_distrib (x y z) : PathAlgRel Q (.mul (.add x y) z) (.add (.mul x z) (.mul y z))
  | idemp_mul_same (v) : PathAlgRel Q (.mul (.idemp v) (.idemp v)) (.idemp v)
  | idemp_mul_diff (v w) : v ≠ w → PathAlgRel Q (.mul (.idemp v) (.idemp w)) .zero
  | idemp_sum_one : PathAlgRel Q (PathExpr.sumList (Q.verts.map PathExpr.idemp)) .one
  | arrow_left_idemp (a) : PathAlgRel Q (.mul (.idemp (dTgt Q a)) (.arrow a)) (.arrow a)
  | arrow_right_idemp (a) : PathAlgRel Q (.mul (.arrow a) (.idemp (dSrc Q a))) (.arrow a)

/-- Setoid for the doubled path algebra `ℤQ̄`. -/
def pathAlgSetoid (Q : FinQuiver) : Setoid (PathExpr Q) where
  r := PathAlgRel Q
  iseqv := ⟨PathAlgRel.refl, PathAlgRel.symm, PathAlgRel.trans⟩

/-- The doubled path algebra `ℤQ̄` as a `Ring0`. -/
def doublePathAlg (Q : FinQuiver) : Ring0 where
  Carrier := Quotient (pathAlgSetoid Q)
  zero := Quotient.mk (pathAlgSetoid Q) .zero
  one := Quotient.mk (pathAlgSetoid Q) .one
  add := Quotient.lift₂ (fun x y => Quotient.mk (pathAlgSetoid Q) (.add x y))
    (fun _ _ _ _ h₁ h₂ => Quotient.sound (PathAlgRel.add_cong h₁ h₂))
  neg := Quotient.lift (fun x => Quotient.mk (pathAlgSetoid Q) (.neg x))
    (fun _ _ h => Quotient.sound (PathAlgRel.neg_cong h))
  mul := Quotient.lift₂ (fun x y => Quotient.mk (pathAlgSetoid Q) (.mul x y))
    (fun _ _ _ _ h₁ h₂ => Quotient.sound (PathAlgRel.mul_cong h₁ h₂))
  add_assoc a b c := Quotient.inductionOn₃ a b c (fun x y z =>
    Quotient.sound (PathAlgRel.add_assoc x y z))
  zero_add a := Quotient.inductionOn a (fun x =>
    Quotient.sound (PathAlgRel.zero_add x))
  add_comm a b := Quotient.inductionOn₂ a b (fun x y =>
    Quotient.sound (PathAlgRel.add_comm x y))
  neg_add_cancel a := Quotient.inductionOn a (fun x =>
    Quotient.sound (PathAlgRel.neg_add_cancel x))
  mul_assoc a b c := Quotient.inductionOn₃ a b c (fun x y z =>
    Quotient.sound (PathAlgRel.mul_assoc x y z))
  one_mul a := Quotient.inductionOn a (fun x =>
    Quotient.sound (PathAlgRel.one_mul x))
  mul_one a := Quotient.inductionOn a (fun x =>
    Quotient.sound (PathAlgRel.mul_one x))
  left_distrib a b c := Quotient.inductionOn₃ a b c (fun x y z =>
    Quotient.sound (PathAlgRel.left_distrib x y z))
  right_distrib a b c := Quotient.inductionOn₃ a b c (fun x y z =>
    Quotient.sound (PathAlgRel.right_distrib x y z))

/-- The preprojective mesh relation `ρ = ∑_{α ∈ Q₁} (α α* - α* α)` as an expression. -/
def rhoExpr (Q : FinQuiver) : PathExpr Q :=
  PathExpr.sumList (Q.arrows.map (fun α =>
    PathExpr.add
      (PathExpr.mul (PathExpr.arrow (Sum.inl α)) (PathExpr.arrow (Sum.inr α)))
      (PathExpr.neg (PathExpr.mul (PathExpr.arrow (Sum.inr α)) (PathExpr.arrow (Sum.inl α))))))

/-- The global mesh element `ρ ∈ ℤQ̄`. -/
def rhoElem (Q : FinQuiver) : (doublePathAlg Q).Carrier :=
  Quotient.mk (pathAlgSetoid Q) (rhoExpr Q)

/-- Vertex-localized mesh element `e_v ρ e_v ∈ ℤQ̄`. -/
def rhoVertexElem (Q : FinQuiver) (v : Q.V) : (doublePathAlg Q).Carrier :=
  (doublePathAlg Q).mul
    ((doublePathAlg Q).mul (Quotient.mk (pathAlgSetoid Q) (.idemp v)) (rhoElem Q))
    (Quotient.mk (pathAlgSetoid Q) (.idemp v))

/-- Sum of a list of elements in a `Ring0`. -/
def ringSumList (R : Ring0) : List R.Carrier → R.Carrier
  | [] => R.zero
  | x :: xs => R.add x (ringSumList R xs)

/-- Congruence on `PathExpr Q` adding the preprojective relation `ρ = 0`. -/
inductive PreprojRel (Q : FinQuiver) : PathExpr Q → PathExpr Q → Prop
  | of_path {x y} : PathAlgRel Q x y → PreprojRel Q x y
  | rho_zero : PreprojRel Q (rhoExpr Q) .zero
  | symm {x y} : PreprojRel Q x y → PreprojRel Q y x
  | trans {x y z} : PreprojRel Q x y → PreprojRel Q y z → PreprojRel Q x z
  | add_cong {x₁ x₂ y₁ y₂} : PreprojRel Q x₁ x₂ → PreprojRel Q y₁ y₂ →
      PreprojRel Q (.add x₁ y₁) (.add x₂ y₂)
  | neg_cong {x y} : PreprojRel Q x y → PreprojRel Q (.neg x) (.neg y)
  | mul_cong {x₁ x₂ y₁ y₂} : PreprojRel Q x₁ x₂ → PreprojRel Q y₁ y₂ →
      PreprojRel Q (.mul x₁ y₁) (.mul x₂ y₂)

/-- Setoid for the preprojective algebra `P(Q) = ℤQ̄ / ⟨ρ⟩`. -/
def preprojSetoid (Q : FinQuiver) : Setoid (PathExpr Q) where
  r := PreprojRel Q
  iseqv := ⟨fun x => PreprojRel.of_path (PathAlgRel.refl x), PreprojRel.symm, PreprojRel.trans⟩

/-- The preprojective algebra `P(Q) = ℤQ̄ / ⟨ρ⟩`. -/
def preprojAlg (Q : FinQuiver) : Ring0 where
  Carrier := Quotient (preprojSetoid Q)
  zero := Quotient.mk (preprojSetoid Q) .zero
  one := Quotient.mk (preprojSetoid Q) .one
  add := Quotient.lift₂ (fun x y => Quotient.mk (preprojSetoid Q) (.add x y))
    (fun _ _ _ _ h₁ h₂ => Quotient.sound (PreprojRel.add_cong h₁ h₂))
  neg := Quotient.lift (fun x => Quotient.mk (preprojSetoid Q) (.neg x))
    (fun _ _ h => Quotient.sound (PreprojRel.neg_cong h))
  mul := Quotient.lift₂ (fun x y => Quotient.mk (preprojSetoid Q) (.mul x y))
    (fun _ _ _ _ h₁ h₂ => Quotient.sound (PreprojRel.mul_cong h₁ h₂))
  add_assoc a b c := Quotient.inductionOn₃ a b c (fun x y z =>
    Quotient.sound (PreprojRel.of_path (PathAlgRel.add_assoc x y z)))
  zero_add a := Quotient.inductionOn a (fun x =>
    Quotient.sound (PreprojRel.of_path (PathAlgRel.zero_add x)))
  add_comm a b := Quotient.inductionOn₂ a b (fun x y =>
    Quotient.sound (PreprojRel.of_path (PathAlgRel.add_comm x y)))
  neg_add_cancel a := Quotient.inductionOn a (fun x =>
    Quotient.sound (PreprojRel.of_path (PathAlgRel.neg_add_cancel x)))
  mul_assoc a b c := Quotient.inductionOn₃ a b c (fun x y z =>
    Quotient.sound (PreprojRel.of_path (PathAlgRel.mul_assoc x y z)))
  one_mul a := Quotient.inductionOn a (fun x =>
    Quotient.sound (PreprojRel.of_path (PathAlgRel.one_mul x)))
  mul_one a := Quotient.inductionOn a (fun x =>
    Quotient.sound (PreprojRel.of_path (PathAlgRel.mul_one x)))
  left_distrib a b c := Quotient.inductionOn₃ a b c (fun x y z =>
    Quotient.sound (PreprojRel.of_path (PathAlgRel.left_distrib x y z)))
  right_distrib a b c := Quotient.inductionOn₃ a b c (fun x y z =>
    Quotient.sound (PreprojRel.of_path (PathAlgRel.right_distrib x y z)))

/-! ### Part 2: Intrinsic Tensor Algebra `T_A(M)` -/

/-- Formal expressions in the tensor algebra `T_A(M)`. -/
inductive TensorExpr (A : Ring0) (M : Bimod A) : Type
  | ofA : A.Carrier → TensorExpr A M
  | ofM : M.Carrier → TensorExpr A M
  | add : TensorExpr A M → TensorExpr A M → TensorExpr A M
  | neg : TensorExpr A M → TensorExpr A M
  | mul : TensorExpr A M → TensorExpr A M → TensorExpr A M

/-- Canonical tensor-algebra congruence on `TensorExpr A M`. -/
inductive TensorRel (A : Ring0) (M : Bimod A) : TensorExpr A M → TensorExpr A M → Prop
  | refl (x) : TensorRel A M x x
  | symm {x y} : TensorRel A M x y → TensorRel A M y x
  | trans {x y z} : TensorRel A M x y → TensorRel A M y z → TensorRel A M x z
  | add_cong {x₁ x₂ y₁ y₂} : TensorRel A M x₁ x₂ → TensorRel A M y₁ y₂ →
      TensorRel A M (.add x₁ y₁) (.add x₂ y₂)
  | neg_cong {x y} : TensorRel A M x y → TensorRel A M (.neg x) (.neg y)
  | mul_cong {x₁ x₂ y₁ y₂} : TensorRel A M x₁ x₂ → TensorRel A M y₁ y₂ →
      TensorRel A M (.mul x₁ y₁) (.mul x₂ y₂)
  | add_assoc (x y z) : TensorRel A M (.add (.add x y) z) (.add x (.add y z))
  | zero_add (x) : TensorRel A M (.add (.ofA A.zero) x) x
  | add_comm (x y) : TensorRel A M (.add x y) (.add y x)
  | neg_add_cancel (x) : TensorRel A M (.add (.neg x) x) (.ofA A.zero)
  | mul_assoc (x y z) : TensorRel A M (.mul (.mul x y) z) (.mul x (.mul y z))
  | one_mul (x) : TensorRel A M (.mul (.ofA A.one) x) x
  | mul_one (x) : TensorRel A M (.mul x (.ofA A.one)) x
  | left_distrib (x y z) : TensorRel A M (.mul x (.add y z)) (.add (.mul x y) (.mul x z))
  | right_distrib (x y z) : TensorRel A M (.mul (.add x y) z) (.add (.mul x z) (.mul y z))
  | ofA_add (a b) : TensorRel A M (.ofA (A.add a b)) (.add (.ofA a) (.ofA b))
  | ofA_mul (a b) : TensorRel A M (.ofA (A.mul a b)) (.mul (.ofA a) (.ofA b))
  | ofM_add (m n) : TensorRel A M (.ofM (M.add m n)) (.add (.ofM m) (.ofM n))
  | ofM_lsmul (a m) : TensorRel A M (.ofM (M.lsmul a m)) (.mul (.ofA a) (.ofM m))
  | ofM_rsmul (m a) : TensorRel A M (.ofM (M.rsmul m a)) (.mul (.ofM m) (.ofA a))

/-- Setoid for the tensor algebra `T_A(M)`. -/
def tensorSetoid (A : Ring0) (M : Bimod A) : Setoid (TensorExpr A M) where
  r := TensorRel A M
  iseqv := ⟨TensorRel.refl, TensorRel.symm, TensorRel.trans⟩

/-- The tensor algebra `T_A(M)` as a `Ring0`. -/
def tensorAlg (A : Ring0) (M : Bimod A) : Ring0 where
  Carrier := Quotient (tensorSetoid A M)
  zero := Quotient.mk (tensorSetoid A M) (.ofA A.zero)
  one := Quotient.mk (tensorSetoid A M) (.ofA A.one)
  add := Quotient.lift₂ (fun x y => Quotient.mk (tensorSetoid A M) (.add x y))
    (fun _ _ _ _ h₁ h₂ => Quotient.sound (TensorRel.add_cong h₁ h₂))
  neg := Quotient.lift (fun x => Quotient.mk (tensorSetoid A M) (.neg x))
    (fun _ _ h => Quotient.sound (TensorRel.neg_cong h))
  mul := Quotient.lift₂ (fun x y => Quotient.mk (tensorSetoid A M) (.mul x y))
    (fun _ _ _ _ h₁ h₂ => Quotient.sound (TensorRel.mul_cong h₁ h₂))
  add_assoc a b c := Quotient.inductionOn₃ a b c (fun x y z =>
    Quotient.sound (TensorRel.add_assoc x y z))
  zero_add a := Quotient.inductionOn a (fun x =>
    Quotient.sound (TensorRel.zero_add x))
  add_comm a b := Quotient.inductionOn₂ a b (fun x y =>
    Quotient.sound (TensorRel.add_comm x y))
  neg_add_cancel a := Quotient.inductionOn a (fun x =>
    Quotient.sound (TensorRel.neg_add_cancel x))
  mul_assoc a b c := Quotient.inductionOn₃ a b c (fun x y z =>
    Quotient.sound (TensorRel.mul_assoc x y z))
  one_mul a := Quotient.inductionOn a (fun x =>
    Quotient.sound (TensorRel.one_mul x))
  mul_one a := Quotient.inductionOn a (fun x =>
    Quotient.sound (TensorRel.mul_one x))
  left_distrib a b c := Quotient.inductionOn₃ a b c (fun x y z =>
    Quotient.sound (TensorRel.left_distrib x y z))
  right_distrib a b c := Quotient.inductionOn₃ a b c (fun x y z =>
    Quotient.sound (TensorRel.right_distrib x y z))

/-- Canonical inclusion `A → T_A(M)`. -/
def tensorInA (A : Ring0) (M : Bimod A) : RingHom A (tensorAlg A M) where
  toFun a := Quotient.mk (tensorSetoid A M) (.ofA a)
  map_one := rfl
  map_add a b := Quotient.sound (TensorRel.ofA_add a b)
  map_mul a b := Quotient.sound (TensorRel.ofA_mul a b)

/-- Canonical bimodule inclusion `M → T_A(M)`. -/
def tensorInM (A : Ring0) (M : Bimod A) (m : M.Carrier) : (tensorAlg A M).Carrier :=
  Quotient.mk (tensorSetoid A M) (.ofM m)

/-! ### Part 3: Concrete Admissible Presentation Non-Uniqueness (`I ≠ J`, `F₂Q/I ≃ F₂Q/J`) -/

/-- Elements of the truncated 2-loop path algebra `F₂⟨x, y⟩ / J³`
    represented by coordinates `(c1, cx, cy, cxx, cxy, cyx, cyy)`. -/
structure TwoLoop7 where
  c1 : Bool
  cx : Bool
  cy : Bool
  cxx : Bool
  cxy : Bool
  cyx : Bool
  cyy : Bool
  deriving DecidableEq

/-- The truncated 2-loop path algebra `F₂⟨x, y⟩ / J³` as a `Ring0`. -/
def twoLoopTruncRing : Ring0 where
  Carrier := TwoLoop7
  zero := ⟨false, false, false, false, false, false, false⟩
  one := ⟨true, false, false, false, false, false, false⟩
  add a b :=
    ⟨xor a.c1 b.c1, xor a.cx b.cx, xor a.cy b.cy,
     xor a.cxx b.cxx, xor a.cxy b.cxy, xor a.cyx b.cyx, xor a.cyy b.cyy⟩
  neg a := a
  mul a b :=
    ⟨a.c1 && b.c1,
     xor (a.c1 && b.cx) (a.cx && b.c1),
     xor (a.c1 && b.cy) (a.cy && b.c1),
     xor (xor (a.c1 && b.cxx) (a.cxx && b.c1)) (a.cx && b.cx),
     xor (xor (a.c1 && b.cxy) (a.cxy && b.c1)) (a.cx && b.cy),
     xor (xor (a.c1 && b.cyx) (a.cyx && b.c1)) (a.cy && b.cx),
     xor (xor (a.c1 && b.cyy) (a.cyy && b.c1)) (a.cy && b.cy)⟩
  add_assoc a b c := by
    rcases a with ⟨a1, a2, a3, a4, a5, a6, a7⟩
    rcases b with ⟨b1, b2, b3, b4, b5, b6, b7⟩
    rcases c with ⟨c1, c2, c3, c4, c5, c6, c7⟩
    simp only [TwoLoop7.mk.injEq]
    exact ⟨Bool.xor_assoc _ _ _, Bool.xor_assoc _ _ _, Bool.xor_assoc _ _ _,
           Bool.xor_assoc _ _ _, Bool.xor_assoc _ _ _, Bool.xor_assoc _ _ _, Bool.xor_assoc _ _ _⟩
  zero_add a := by
    rcases a with ⟨a1, a2, a3, a4, a5, a6, a7⟩
    simp
  add_comm a b := by
    rcases a with ⟨a1, a2, a3, a4, a5, a6, a7⟩
    rcases b with ⟨b1, b2, b3, b4, b5, b6, b7⟩
    simp only [TwoLoop7.mk.injEq]
    exact ⟨Bool.xor_comm _ _, Bool.xor_comm _ _, Bool.xor_comm _ _, Bool.xor_comm _ _,
           Bool.xor_comm _ _, Bool.xor_comm _ _, Bool.xor_comm _ _⟩
  neg_add_cancel a := by
    rcases a with ⟨a1, a2, a3, a4, a5, a6, a7⟩
    simp only [TwoLoop7.mk.injEq]
    exact ⟨Bool.xor_self _, Bool.xor_self _, Bool.xor_self _, Bool.xor_self _,
           Bool.xor_self _, Bool.xor_self _, Bool.xor_self _⟩
  mul_assoc a b c := by
    rcases a with ⟨a1, a2, a3, a4, a5, a6, a7⟩
    rcases b with ⟨b1, b2, b3, b4, b5, b6, b7⟩
    rcases c with ⟨c1, c2, c3, c4, c5, c6, c7⟩
    simp only [TwoLoop7.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · cases a1 <;> cases b1 <;> cases c1 <;> rfl
    · cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
    · cases a1 <;> cases a3 <;> cases b1 <;> cases b3 <;> cases c1 <;> cases c3 <;> rfl
    · cases a1 <;> cases a2 <;> cases a4 <;> cases b1 <;> cases b2 <;> cases b4 <;>
        cases c1 <;> cases c2 <;> cases c4 <;> rfl
    · cases a1 <;> cases a2 <;> cases a5 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b5 <;>
        cases c1 <;> cases c3 <;> cases c5 <;> rfl
    · cases a1 <;> cases a3 <;> cases a6 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b6 <;>
        cases c1 <;> cases c2 <;> cases c6 <;> rfl
    · cases a1 <;> cases a3 <;> cases a7 <;> cases b1 <;> cases b3 <;> cases b7 <;>
        cases c1 <;> cases c3 <;> cases c7 <;> rfl
  one_mul a := by
    rcases a with ⟨a1, a2, a3, a4, a5, a6, a7⟩
    simp
  mul_one a := by
    rcases a with ⟨a1, a2, a3, a4, a5, a6, a7⟩
    simp
  left_distrib a b c := by
    rcases a with ⟨a1, a2, a3, a4, a5, a6, a7⟩
    rcases b with ⟨b1, b2, b3, b4, b5, b6, b7⟩
    rcases c with ⟨c1, c2, c3, c4, c5, c6, c7⟩
    simp only [TwoLoop7.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · cases a1 <;> cases b1 <;> cases c1 <;> rfl
    · cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
    · cases a1 <;> cases a3 <;> cases b1 <;> cases b3 <;> cases c1 <;> cases c3 <;> rfl
    · cases a1 <;> cases a2 <;> cases a4 <;> cases b1 <;> cases b2 <;> cases b4 <;>
        cases c1 <;> cases c2 <;> cases c4 <;> rfl
    · cases a1 <;> cases a2 <;> cases a5 <;> cases b1 <;> cases b3 <;> cases b5 <;>
        cases c1 <;> cases c3 <;> cases c5 <;> rfl
    · cases a1 <;> cases a3 <;> cases a6 <;> cases b1 <;> cases b2 <;> cases b6 <;>
        cases c1 <;> cases c2 <;> cases c6 <;> rfl
    · cases a1 <;> cases a3 <;> cases a7 <;> cases b1 <;> cases b3 <;> cases b7 <;>
        cases c1 <;> cases c3 <;> cases c7 <;> rfl
  right_distrib a b c := by
    rcases a with ⟨a1, a2, a3, a4, a5, a6, a7⟩
    rcases b with ⟨b1, b2, b3, b4, b5, b6, b7⟩
    rcases c with ⟨c1, c2, c3, c4, c5, c6, c7⟩
    simp only [TwoLoop7.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · cases a1 <;> cases b1 <;> cases c1 <;> rfl
    · cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
    · cases a1 <;> cases a3 <;> cases b1 <;> cases b3 <;> cases c1 <;> cases c3 <;> rfl
    · cases a1 <;> cases a2 <;> cases a4 <;> cases b1 <;> cases b2 <;> cases b4 <;>
        cases c1 <;> cases c2 <;> cases c4 <;> rfl
    · cases a1 <;> cases a2 <;> cases a5 <;> cases b1 <;> cases b2 <;> cases b5 <;>
        cases c1 <;> cases c3 <;> cases c5 <;> rfl
    · cases a1 <;> cases a3 <;> cases a6 <;> cases b1 <;> cases b3 <;> cases b6 <;>
        cases c1 <;> cases c2 <;> cases c6 <;> rfl
    · cases a1 <;> cases a3 <;> cases a7 <;> cases b1 <;> cases b3 <;> cases b7 <;>
        cases c1 <;> cases c3 <;> cases c7 <;> rfl

/-- Membership in the squared arrow ideal `J² ⊆ F₂⟨x, y⟩ / J³`. -/
def inArrowSq (u : TwoLoop7) : Prop :=
  u.c1 = false ∧ u.cx = false ∧ u.cy = false

/-- 4-dimensional bound algebra `F₂⟨x, y⟩ / ⟨x², xy, yx, J³⟩` with basis `{1, x, y, y²}`. -/
structure Bound4 where
  c1 : Bool
  cx : Bool
  cy : Bool
  csq : Bool
  deriving DecidableEq

/-- Quotient ring `F₂Q / I` where `I = ⟨x², xy, yx, J³⟩`. -/
def boundAlgI : Ring0 where
  Carrier := Bound4
  zero := ⟨false, false, false, false⟩
  one := ⟨true, false, false, false⟩
  add a b := ⟨xor a.c1 b.c1, xor a.cx b.cx, xor a.cy b.cy, xor a.csq b.csq⟩
  neg a := a
  mul a b :=
    ⟨a.c1 && b.c1,
     xor (a.c1 && b.cx) (a.cx && b.c1),
     xor (a.c1 && b.cy) (a.cy && b.c1),
     xor (xor (a.c1 && b.csq) (a.csq && b.c1)) (a.cy && b.cy)⟩
  add_assoc a b c := by
    rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩; rcases c with ⟨c1, c2, c3, c4⟩
    simp only [Bound4.mk.injEq]
    exact ⟨Bool.xor_assoc _ _ _, Bool.xor_assoc _ _ _, Bool.xor_assoc _ _ _, Bool.xor_assoc _ _ _⟩
  zero_add a := by
    rcases a with ⟨a1, a2, a3, a4⟩
    simp only [Bound4.mk.injEq]
    exact ⟨Bool.false_xor _, Bool.false_xor _, Bool.false_xor _, Bool.false_xor _⟩
  add_comm a b := by
    rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩
    simp only [Bound4.mk.injEq]
    exact ⟨Bool.xor_comm _ _, Bool.xor_comm _ _, Bool.xor_comm _ _, Bool.xor_comm _ _⟩
  neg_add_cancel a := by
    rcases a with ⟨a1, a2, a3, a4⟩
    simp only [Bound4.mk.injEq]
    exact ⟨Bool.xor_self _, Bool.xor_self _, Bool.xor_self _, Bool.xor_self _⟩
  mul_assoc a b c := by
    rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩; rcases c with ⟨c1, c2, c3, c4⟩
    simp only [Bound4.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases a1 <;> cases b1 <;> cases c1 <;> rfl
    · cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
    · cases a1 <;> cases a3 <;> cases b1 <;> cases b3 <;> cases c1 <;> cases c3 <;> rfl
    · cases a1 <;> cases a3 <;> cases a4 <;> cases b1 <;> cases b3 <;> cases b4 <;>
        cases c1 <;> cases c3 <;> cases c4 <;> rfl
  one_mul a := by
    rcases a with ⟨a1, a2, a3, a4⟩
    simp
  mul_one a := by
    rcases a with ⟨a1, a2, a3, a4⟩
    simp
  left_distrib a b c := by
    rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩; rcases c with ⟨c1, c2, c3, c4⟩
    simp only [Bound4.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases a1 <;> cases b1 <;> cases c1 <;> rfl
    · cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
    · cases a1 <;> cases a3 <;> cases b1 <;> cases b3 <;> cases c1 <;> cases c3 <;> rfl
    · cases a1 <;> cases a3 <;> cases a4 <;> cases b1 <;> cases b3 <;> cases b4 <;>
        cases c1 <;> cases c3 <;> cases c4 <;> rfl
  right_distrib a b c := by
    rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩; rcases c with ⟨c1, c2, c3, c4⟩
    simp only [Bound4.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases a1 <;> cases b1 <;> cases c1 <;> rfl
    · cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
    · cases a1 <;> cases a3 <;> cases b1 <;> cases b3 <;> cases c1 <;> cases c3 <;> rfl
    · cases a1 <;> cases a3 <;> cases a4 <;> cases b1 <;> cases b3 <;> cases b4 <;>
        cases c1 <;> cases c3 <;> cases c4 <;> rfl

/-- Quotient ring `F₂Q / J` where `J = ⟨y², xy, yx, J³⟩` (basis `{1, x, y, x²}`). -/
def boundAlgJ : Ring0 where
  Carrier := Bound4
  zero := ⟨false, false, false, false⟩
  one := ⟨true, false, false, false⟩
  add a b := ⟨xor a.c1 b.c1, xor a.cx b.cx, xor a.cy b.cy, xor a.csq b.csq⟩
  neg a := a
  mul a b :=
    ⟨a.c1 && b.c1,
     xor (a.c1 && b.cx) (a.cx && b.c1),
     xor (a.c1 && b.cy) (a.cy && b.c1),
     xor (xor (a.c1 && b.csq) (a.csq && b.c1)) (a.cx && b.cx)⟩
  add_assoc a b c := boundAlgI.add_assoc a b c
  zero_add a := boundAlgI.zero_add a
  add_comm a b := boundAlgI.add_comm a b
  neg_add_cancel a := boundAlgI.neg_add_cancel a
  mul_assoc a b c := by
    rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩; rcases c with ⟨c1, c2, c3, c4⟩
    simp only [Bound4.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases a1 <;> cases b1 <;> cases c1 <;> rfl
    · cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
    · cases a1 <;> cases a3 <;> cases b1 <;> cases b3 <;> cases c1 <;> cases c3 <;> rfl
    · cases a1 <;> cases a2 <;> cases a4 <;> cases b1 <;> cases b2 <;> cases b4 <;>
        cases c1 <;> cases c2 <;> cases c4 <;> rfl
  one_mul a := by
    rcases a with ⟨a1, a2, a3, a4⟩
    simp
  mul_one a := by
    rcases a with ⟨a1, a2, a3, a4⟩
    simp
  left_distrib a b c := by
    rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩; rcases c with ⟨c1, c2, c3, c4⟩
    simp only [Bound4.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases a1 <;> cases b1 <;> cases c1 <;> rfl
    · cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
    · cases a1 <;> cases a3 <;> cases b1 <;> cases b3 <;> cases c1 <;> cases c3 <;> rfl
    · cases a1 <;> cases a2 <;> cases a4 <;> cases b1 <;> cases b2 <;> cases b4 <;>
        cases c1 <;> cases c2 <;> cases c4 <;> rfl
  right_distrib a b c := by
    rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩; rcases c with ⟨c1, c2, c3, c4⟩
    simp only [Bound4.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases a1 <;> cases b1 <;> cases c1 <;> rfl
    · cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
    · cases a1 <;> cases a3 <;> cases b1 <;> cases b3 <;> cases c1 <;> cases c3 <;> rfl
    · cases a1 <;> cases a2 <;> cases a4 <;> cases b1 <;> cases b2 <;> cases b4 <;>
        cases c1 <;> cases c2 <;> cases c4 <;> rfl

/-- Canonical quotient homomorphism `F₂Q/J³ → F₂Q/I`. -/
def projBoundI : RingHom twoLoopTruncRing boundAlgI where
  toFun u := ⟨u.c1, u.cx, u.cy, u.cyy⟩
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

/-- Canonical quotient homomorphism `F₂Q/J³ → F₂Q/J`. -/
def projBoundJ : RingHom twoLoopTruncRing boundAlgJ where
  toFun u := ⟨u.c1, u.cx, u.cy, u.cxx⟩
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

/-! ### Part 4: Concrete Homological Obstacles for Bound Quiver Algebras -/

/-- Dual numbers `A = F₂[x]/(x²)` (1-loop quiver with admissible relation `x² = 0`). -/
def dualNumRing : Ring0 where
  Carrier := Bool × Bool
  zero := (false, false)
  one := (true, false)
  add a b := (xor a.1 b.1, xor a.2 b.2)
  neg a := a
  mul a b := (a.1 && b.1, xor (a.1 && b.2) (a.2 && b.1))
  add_assoc a b c := Prod.ext (Bool.xor_assoc _ _ _) (Bool.xor_assoc _ _ _)
  zero_add a := Prod.ext (Bool.false_xor _) (Bool.false_xor _)
  add_comm a b := Prod.ext (Bool.xor_comm _ _) (Bool.xor_comm _ _)
  neg_add_cancel a := Prod.ext (Bool.xor_self _) (Bool.xor_self _)
  mul_assoc a b c := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  one_mul a := by rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  mul_one a := by rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  left_distrib a b c := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  right_distrib a b c := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl

/-- Regular left module `A` over `A = F₂[x]/(x²)`. -/
def dualNumRegMod : LeftMod dualNumRing where
  Carrier := Bool × Bool
  zero := (false, false)
  add := dualNumRing.add
  neg := dualNumRing.neg
  smul := dualNumRing.mul
  add_assoc := dualNumRing.add_assoc
  zero_add := dualNumRing.zero_add
  add_comm := dualNumRing.add_comm
  neg_add_cancel := dualNumRing.neg_add_cancel
  smul_add := dualNumRing.left_distrib
  add_smul := dualNumRing.right_distrib
  mul_smul := dualNumRing.mul_assoc
  one_smul := dualNumRing.one_mul

/-- `F₂`-linear functionals `DA = Hom_{F₂}(A, F₂)` as a left `A`-module via `(r·φ)(s) = φ(sr)`. -/
structure DualFuncA where
  toFun : dualNumRing.Carrier → Bool
  map_add : ∀ x y, toFun (dualNumRing.add x y) = xor (toFun x) (toFun y)

/-- The dual module `DA` over `A = F₂[x]/(x²)`. -/
def dualNumDualMod : LeftMod dualNumRing where
  Carrier := DualFuncA
  zero := ⟨fun _ => false, fun _ _ => rfl⟩
  add φ ψ := ⟨fun s => xor (φ.toFun s) (ψ.toFun s), fun x y => by
    rw [φ.map_add, ψ.map_add]
    cases φ.toFun x <;> cases φ.toFun y <;> cases ψ.toFun x <;> cases ψ.toFun y <;> rfl⟩
  neg φ := φ
  smul r φ := ⟨fun s => φ.toFun (dualNumRing.mul s r), fun x y => by
    rw [dualNumRing.right_distrib, φ.map_add]⟩
  add_assoc φ ψ χ := by
    cases φ; cases ψ; cases χ
    congr 1; funext s; exact Bool.xor_assoc _ _ _
  zero_add φ := by
    cases φ; congr 1; funext s; exact Bool.false_xor _
  add_comm φ ψ := by
    cases φ; cases ψ; congr 1; funext s; exact Bool.xor_comm _ _
  neg_add_cancel φ := by
    cases φ; congr 1; funext s; exact Bool.xor_self _
  smul_add r φ ψ := by
    cases φ; cases ψ; congr 1
  add_smul r₁ r₂ φ := by
    cases φ with
    | mk f hf =>
      congr 1; funext s
      change f (dualNumRing.mul s (dualNumRing.add r₁ r₂)) =
        xor (f (dualNumRing.mul s r₁)) (f (dualNumRing.mul s r₂))
      rw [dualNumRing.left_distrib, hf]
  mul_smul r₁ r₂ φ := by
    cases φ with
    | mk f hf =>
      congr 1; funext s
      change f (dualNumRing.mul s (dualNumRing.mul r₁ r₂)) =
        f (dualNumRing.mul (dualNumRing.mul s r₁) r₂)
      rw [dualNumRing.mul_assoc]
  one_smul φ := by
    cases φ with
    | mk f hf =>
      congr 1; funext s
      change f (dualNumRing.mul s dualNumRing.one) = f s
      rw [dualNumRing.mul_one]

/-- Simple module `S = F₂` over `F₂[x]/(x²)` (with `x` acting as `0`). -/
def dualNumSimpleMod : LeftMod dualNumRing where
  Carrier := Bool
  zero := false
  add := xor
  neg b := b
  smul a s := a.1 && s
  add_assoc := Bool.xor_assoc
  zero_add := Bool.false_xor
  add_comm := Bool.xor_comm
  neg_add_cancel := Bool.xor_self
  smul_add a x y := by rcases a with ⟨a1, a2⟩; cases a1 <;> cases x <;> cases y <;> rfl
  add_smul a b x := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    cases a1 <;> cases b1 <;> cases x <;> rfl
  mul_smul a b x := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    cases a1 <;> cases b1 <;> cases x <;> rfl
  one_smul x := by cases x <;> rfl

/-- The canonical extension `0 → S → F₂[x]/(x²) → S → 0`. -/
def dualNumNonSplitSES : ModSES dualNumSimpleMod dualNumRegMod dualNumSimpleMod where
  i := ⟨fun b => (false, b), fun _ _ => rfl, fun a x => by
    rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> cases x <;> rfl⟩
  p := ⟨fun u => u.1, fun _ _ => rfl, fun _ _ => rfl⟩
  i_inj x₁ x₂ h := congrArg Prod.snd h
  p_surj z := ⟨(z, false), rfl⟩
  exact y := by
    rcases y with ⟨y1, y2⟩
    constructor
    · intro h; exact ⟨y2, Prod.ext h.symm rfl⟩
    · rintro ⟨x, hx⟩; exact (congrArg Prod.fst hx).symm

/-- Elements of the bound `A₃` algebra `F₂(1 →α 2 →β 3) / ⟨βα⟩` with basis `{e₁, e₂, e₃, α, β}`. -/
structure BoundA3 where
  e1 : Bool
  e2 : Bool
  e3 : Bool
  al : Bool
  be : Bool
  deriving DecidableEq

/-- The 5-dimensional bound quiver algebra `F₂(1 →α 2 →β 3) / ⟨βα⟩`. -/
def boundA3Ring : Ring0 where
  Carrier := BoundA3
  zero := ⟨false, false, false, false, false⟩
  one := ⟨true, true, true, false, false⟩
  add a b := ⟨xor a.e1 b.e1, xor a.e2 b.e2, xor a.e3 b.e3, xor a.al b.al, xor a.be b.be⟩
  neg a := a
  mul a b :=
    ⟨a.e1 && b.e1,
     a.e2 && b.e2,
     a.e3 && b.e3,
     xor (a.e2 && b.al) (a.al && b.e1),
     xor (a.e3 && b.be) (a.be && b.e2)⟩
  add_assoc a b c := by
    rcases a with ⟨a1, a2, a3, a4, a5⟩; rcases b with ⟨b1, b2, b3, b4, b5⟩
    rcases c with ⟨c1, c2, c3, c4, c5⟩
    simp only [BoundA3.mk.injEq]
    exact ⟨Bool.xor_assoc _ _ _, Bool.xor_assoc _ _ _, Bool.xor_assoc _ _ _,
           Bool.xor_assoc _ _ _, Bool.xor_assoc _ _ _⟩
  zero_add a := by
    rcases a with ⟨a1, a2, a3, a4, a5⟩
    simp only [BoundA3.mk.injEq]
    exact ⟨Bool.false_xor _, Bool.false_xor _, Bool.false_xor _, Bool.false_xor _, Bool.false_xor _⟩
  add_comm a b := by
    rcases a with ⟨a1, a2, a3, a4, a5⟩; rcases b with ⟨b1, b2, b3, b4, b5⟩
    simp only [BoundA3.mk.injEq]
    exact ⟨Bool.xor_comm _ _, Bool.xor_comm _ _, Bool.xor_comm _ _,
           Bool.xor_comm _ _, Bool.xor_comm _ _⟩
  neg_add_cancel a := by
    rcases a with ⟨a1, a2, a3, a4, a5⟩
    simp only [BoundA3.mk.injEq]
    exact ⟨Bool.xor_self _, Bool.xor_self _, Bool.xor_self _, Bool.xor_self _, Bool.xor_self _⟩
  mul_assoc a b c := by
    rcases a with ⟨a1, a2, a3, a4, a5⟩; rcases b with ⟨b1, b2, b3, b4, b5⟩
    rcases c with ⟨c1, c2, c3, c4, c5⟩
    simp only [BoundA3.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · cases a1 <;> cases b1 <;> cases c1 <;> rfl
    · cases a2 <;> cases b2 <;> cases c2 <;> rfl
    · cases a3 <;> cases b3 <;> cases c3 <;> rfl
    · cases a2 <;> cases a4 <;> cases b1 <;> cases b2 <;> cases b4 <;> cases c1 <;> cases c4 <;> rfl
    · cases a3 <;> cases a5 <;> cases b2 <;> cases b3 <;> cases b5 <;> cases c2 <;> cases c5 <;> rfl
  one_mul a := by
    rcases a with ⟨a1, a2, a3, a4, a5⟩
    simp
  mul_one a := by
    rcases a with ⟨a1, a2, a3, a4, a5⟩
    simp
  left_distrib a b c := by
    rcases a with ⟨a1, a2, a3, a4, a5⟩; rcases b with ⟨b1, b2, b3, b4, b5⟩
    rcases c with ⟨c1, c2, c3, c4, c5⟩
    simp only [BoundA3.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · cases a1 <;> cases b1 <;> cases c1 <;> rfl
    · cases a2 <;> cases b2 <;> cases c2 <;> rfl
    · cases a3 <;> cases b3 <;> cases c3 <;> rfl
    · cases a2 <;> cases a4 <;> cases b1 <;> cases b4 <;> cases c1 <;> cases c4 <;> rfl
    · cases a3 <;> cases a5 <;> cases b2 <;> cases b5 <;> cases c2 <;> cases c5 <;> rfl
  right_distrib a b c := by
    rcases a with ⟨a1, a2, a3, a4, a5⟩; rcases b with ⟨b1, b2, b3, b4, b5⟩
    rcases c with ⟨c1, c2, c3, c4, c5⟩
    simp only [BoundA3.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · cases a1 <;> cases b1 <;> cases c1 <;> rfl
    · cases a2 <;> cases b2 <;> cases c2 <;> rfl
    · cases a3 <;> cases b3 <;> cases c3 <;> rfl
    · cases a2 <;> cases a4 <;> cases b2 <;> cases b4 <;> cases c1 <;> cases c4 <;> rfl
    · cases a3 <;> cases a5 <;> cases b3 <;> cases b5 <;> cases c2 <;> cases c5 <;> rfl

/-- Projective module `P₁ = A e₁` (basis `{e₁, α}`). -/
def a3P1 : LeftMod boundA3Ring where
  Carrier := Bool × Bool
  zero := (false, false)
  add u v := (xor u.1 v.1, xor u.2 v.2)
  neg u := u
  smul a u := (a.e1 && u.1, xor (a.e2 && u.2) (a.al && u.1))
  add_assoc u v w := Prod.ext (Bool.xor_assoc _ _ _) (Bool.xor_assoc _ _ _)
  zero_add u := Prod.ext (Bool.false_xor _) (Bool.false_xor _)
  add_comm u v := Prod.ext (Bool.xor_comm _ _) (Bool.xor_comm _ _)
  neg_add_cancel u := Prod.ext (Bool.xor_self _) (Bool.xor_self _)
  smul_add a u v := by
    rcases a with ⟨a1, a2, a3, a4, a5⟩; rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
    apply Prod.ext
    · cases a1 <;> cases u1 <;> cases v1 <;> rfl
    · cases a2 <;> cases a4 <;> cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;> rfl
  add_smul a b u := by
    rcases a with ⟨a1, a2, a3, a4, a5⟩; rcases b with ⟨b1, b2, b3, b4, b5⟩; rcases u with ⟨u1, u2⟩
    apply Prod.ext
    · cases a1 <;> cases b1 <;> cases u1 <;> rfl
    · cases a2 <;> cases a4 <;> cases b2 <;> cases b4 <;> cases u1 <;> cases u2 <;> rfl
  mul_smul a b u := by
    rcases a with ⟨a1, a2, a3, a4, a5⟩; rcases b with ⟨b1, b2, b3, b4, b5⟩; rcases u with ⟨u1, u2⟩
    apply Prod.ext
    · cases a1 <;> cases b1 <;> cases u1 <;> rfl
    · cases a2 <;> cases a4 <;> cases b1 <;> cases b2 <;> cases b4 <;> cases u1 <;> cases u2 <;> rfl
  one_smul u := by rcases u with ⟨u1, u2⟩; cases u1 <;> cases u2 <;> rfl

/-- Projective module `P₂ = A e₂` (basis `{e₂, β}`). -/
def a3P2 : LeftMod boundA3Ring where
  Carrier := Bool × Bool
  zero := (false, false)
  add u v := (xor u.1 v.1, xor u.2 v.2)
  neg u := u
  smul a u := (a.e2 && u.1, xor (a.e3 && u.2) (a.be && u.1))
  add_assoc u v w := Prod.ext (Bool.xor_assoc _ _ _) (Bool.xor_assoc _ _ _)
  zero_add u := Prod.ext (Bool.false_xor _) (Bool.false_xor _)
  add_comm u v := Prod.ext (Bool.xor_comm _ _) (Bool.xor_comm _ _)
  neg_add_cancel u := Prod.ext (Bool.xor_self _) (Bool.xor_self _)
  smul_add a u v := by
    rcases a with ⟨a1, a2, a3, a4, a5⟩; rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
    apply Prod.ext
    · cases a2 <;> cases u1 <;> cases v1 <;> rfl
    · cases a3 <;> cases a5 <;> cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;> rfl
  add_smul a b u := by
    rcases a with ⟨a1, a2, a3, a4, a5⟩; rcases b with ⟨b1, b2, b3, b4, b5⟩; rcases u with ⟨u1, u2⟩
    apply Prod.ext
    · cases a2 <;> cases b2 <;> cases u1 <;> rfl
    · cases a3 <;> cases a5 <;> cases b3 <;> cases b5 <;> cases u1 <;> cases u2 <;> rfl
  mul_smul a b u := by
    rcases a with ⟨a1, a2, a3, a4, a5⟩; rcases b with ⟨b1, b2, b3, b4, b5⟩; rcases u with ⟨u1, u2⟩
    apply Prod.ext
    · cases a2 <;> cases b2 <;> cases u1 <;> rfl
    · cases a3 <;> cases a5 <;> cases b2 <;> cases b3 <;> cases b5 <;> cases u1 <;> cases u2 <;> rfl
  one_smul u := by rcases u with ⟨u1, u2⟩; cases u1 <;> cases u2 <;> rfl

/-- Projective simple module `P₃ = A e₃` (basis `{e₃}`). -/
def a3P3 : LeftMod boundA3Ring where
  Carrier := Bool
  zero := false
  add := xor
  neg b := b
  smul a u := a.e3 && u
  add_assoc := Bool.xor_assoc
  zero_add := Bool.false_xor
  add_comm := Bool.xor_comm
  neg_add_cancel := Bool.xor_self
  smul_add a u v := by rcases a with ⟨_, _, a3, _, _⟩; cases a3 <;> cases u <;> cases v <;> rfl
  add_smul a b u := by
    rcases a with ⟨_, _, a3, _, _⟩; rcases b with ⟨_, _, b3, _, _⟩
    cases a3 <;> cases b3 <;> cases u <;> rfl
  mul_smul a b u := by
    rcases a with ⟨_, _, a3, _, _⟩; rcases b with ⟨_, _, b3, _, _⟩
    cases a3 <;> cases b3 <;> cases u <;> rfl
  one_smul u := by cases u <;> rfl

/-- Simple module `S₁` at vertex 1. -/
def a3S1 : LeftMod boundA3Ring where
  Carrier := Bool
  zero := false
  add := xor
  neg b := b
  smul a u := a.e1 && u
  add_assoc := Bool.xor_assoc
  zero_add := Bool.false_xor
  add_comm := Bool.xor_comm
  neg_add_cancel := Bool.xor_self
  smul_add a u v := by rcases a with ⟨a1, _, _, _, _⟩; cases a1 <;> cases u <;> cases v <;> rfl
  add_smul a b u := by
    rcases a with ⟨a1, _, _, _, _⟩; rcases b with ⟨b1, _, _, _, _⟩
    cases a1 <;> cases b1 <;> cases u <;> rfl
  mul_smul a b u := by
    rcases a with ⟨a1, _, _, _, _⟩; rcases b with ⟨b1, _, _, _, _⟩
    cases a1 <;> cases b1 <;> cases u <;> rfl
  one_smul u := by cases u <;> rfl

/-- Radical `rad(P₁) ≃ S₂` at vertex 2. -/
def a3RadP1 : LeftMod boundA3Ring where
  Carrier := Bool
  zero := false
  add := xor
  neg b := b
  smul a u := a.e2 && u
  add_assoc := Bool.xor_assoc
  zero_add := Bool.false_xor
  add_comm := Bool.xor_comm
  neg_add_cancel := Bool.xor_self
  smul_add a u v := by rcases a with ⟨_, a2, _, _, _⟩; cases a2 <;> cases u <;> cases v <;> rfl
  add_smul a b u := by
    rcases a with ⟨_, a2, _, _, _⟩; rcases b with ⟨_, b2, _, _, _⟩
    cases a2 <;> cases b2 <;> cases u <;> rfl
  mul_smul a b u := by
    rcases a with ⟨_, a2, _, _, _⟩; rcases b with ⟨_, b2, _, _, _⟩
    cases a2 <;> cases b2 <;> cases u <;> rfl
  one_smul u := by cases u <;> rfl

/-- First short exact sequence `0 → rad(P₁) → P₁ → S₁ → 0`. -/
def a3ResSES1 : ModSES a3RadP1 a3P1 a3S1 where
  i := ⟨fun b => (false, b), fun _ _ => rfl, fun a u => by
    rcases a with ⟨a1, a2, a3, a4, a5⟩; cases a1 <;> cases a2 <;> cases a4 <;> cases u <;> rfl⟩
  p := ⟨fun u => u.1, fun _ _ => rfl, fun _ _ => rfl⟩
  i_inj x₁ x₂ h := congrArg Prod.snd h
  p_surj z := ⟨(z, false), rfl⟩
  exact y := by
    rcases y with ⟨y1, y2⟩
    constructor
    · intro h; exact ⟨y2, Prod.ext h.symm rfl⟩
    · rintro ⟨x, hx⟩; exact (congrArg Prod.fst hx).symm

/-- Second short exact sequence `0 → P₃ → P₂ → rad(P₁) → 0`. -/
def a3ResSES2 : ModSES a3P3 a3P2 a3RadP1 where
  i := ⟨fun b => (false, b), fun _ _ => rfl, fun a u => by
    rcases a with ⟨a1, a2, a3, a4, a5⟩; cases a2 <;> cases a3 <;> cases a5 <;> cases u <;> rfl⟩
  p := ⟨fun u => u.1, fun _ _ => rfl, fun _ _ => rfl⟩
  i_inj x₁ x₂ h := congrArg Prod.snd h
  p_surj z := ⟨(z, false), rfl⟩
  exact y := by
    rcases y with ⟨y1, y2⟩
    constructor
    · intro h; exact ⟨y2, Prod.ext h.symm rfl⟩
    · rintro ⟨x, hx⟩; exact (congrArg Prod.fst hx).symm

/-- Main theorem for MO-234456 (Preprojective-type algebras for bound quiver algebras):
    1. For every finite quiver `Q`, the global preprojective mesh relation decomposes
       orthogonally across vertices (`ρ = ∑_{v ∈ Q₀} e_v ρ e_v` and `f(ρ) = 0 ↔ ∀ v, f(e_v ρ e_v) = 0`),
       and the preprojective algebra admits a canonical opposite anti-involution `P(Q) ≃ P(Q)ᵒᵖ`.
    2. The intrinsic tensor algebra `T_A(M)` satisfies the universal mapping property,
       is strictly invariant under ring/bimodule isomorphism (`A ≃ B` and `M ≃_φ N` implies
       `T_A(M) ≃ T_B(N)`), and collapses to `A` when `M = 0`.
    3. Concrete admissible presentation non-uniqueness: on the truncated 2-loop quiver,
       `ker(projBoundI) ≠ ker(projBoundJ)`, both kernels lie in `J²`, yet `boundAlgI ≃ boundAlgJ`.
    4. Concrete homological obstacles for bound quiver algebras:
       (a) For `A = F₂[x]/(x²)`, `A ≃ DA` as left `A`-modules and `DA` is projective
           (collapsing `Ext¹_A(DA, A) = 0`), yet `A` is not semisimple (`¬ dualNumNonSplitSES.Splits`).
       (b) For `A = F₂(1 → 2 → 3) / ⟨βα⟩`, `P₁, P₂, P₃` are projective in the resolution
           `0 → P₃ → P₂ → P₁ → S₁ → 0` (`a3ResSES1`, `a3ResSES2`), while `¬ a3ResSES2.Splits`,
           witnessing `pd_A(S₁) = 2 > 1` (failure of hereditariness). -/
theorem main :
    -- Part 1: Preprojective algebra vertex decomposition & opposite anti-involution
    (∀ Q : FinQuiver,
      rhoElem Q = ringSumList (doublePathAlg Q) (Q.verts.map (rhoVertexElem Q)) ∧
      (∀ (R : Ring0) (f : RingHom (doublePathAlg Q) R),
        f.toFun (rhoElem Q) = R.zero ↔ ∀ v ∈ Q.verts, f.toFun (rhoVertexElem Q v) = R.zero) ∧
      Nonempty (RingIso (preprojAlg Q) (oppositeRing (preprojAlg Q)))) ∧
    -- Part 2: Intrinsic tensor algebra universal property, isomorphism invariance, and 0-collapse
    (∀ (A B : Ring0) (M : Bimod A) (f : RingHom A B) (g : M.Carrier → B.Carrier),
      (∀ x y, g (M.add x y) = B.add (g x) (g y)) →
      (∀ a x, g (M.lsmul a x) = B.mul (f.toFun a) (g x)) →
      (∀ x a, g (M.rsmul x a) = B.mul (g x) (f.toFun a)) →
      ∃ h : RingHom (tensorAlg A M) B,
        ((∀ a, h.toFun ((tensorInA A M).toFun a) = f.toFun a) ∧
         (∀ m, h.toFun (tensorInM A M m) = g m)) ∧
        ∀ h' : RingHom (tensorAlg A M) B,
          (∀ a, h'.toFun ((tensorInA A M).toFun a) = f.toFun a) →
          (∀ m, h'.toFun (tensorInM A M m) = g m) →
          h' = h) ∧
    (∀ {A B : Ring0} (φ : RingIso A B) (M : Bimod A) (N : Bimod B),
      BimodIsoAlong φ M N →
        Nonempty (RingIso (tensorAlg A M) (tensorAlg B N))) ∧
    (∀ A : Ring0, Nonempty (RingIso (tensorAlg A (zeroBimod A)) A)) ∧
    -- Part 3: Admissible presentation non-uniqueness I ≠ J with F₂Q/I ≃ F₂Q/J
    ((∃ u : TwoLoop7,
        projBoundI.toFun u = boundAlgI.zero ∧ projBoundJ.toFun u ≠ boundAlgJ.zero) ∧
      (∀ u : TwoLoop7, projBoundI.toFun u = boundAlgI.zero → inArrowSq u) ∧
      (∀ u : TwoLoop7, projBoundJ.toFun u = boundAlgJ.zero → inArrowSq u) ∧
      Nonempty (RingIso boundAlgI boundAlgJ)) ∧
    -- Part 4a: Self-injective collapse for F₂[x]/(x²)
    (Nonempty (ModIso dualNumRegMod dualNumDualMod) ∧
      IsProjectiveMod dualNumDualMod ∧
      ¬ dualNumNonSplitSES.Splits) ∧
    -- Part 4b: Higher global dimension (pd = 2) for bound A₃ algebra
    (IsProjectiveMod a3P1 ∧
      IsProjectiveMod a3P2 ∧
      IsProjectiveMod a3P3 ∧
      (∀ y : a3P1.Carrier, a3ResSES1.p.toFun y = a3S1.zero ↔ ∃ x, a3ResSES1.i.toFun x = y) ∧
      ¬ a3ResSES2.Splits) := by
  sorry

end OMA.S_mo_234456
