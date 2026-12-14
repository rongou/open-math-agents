import Mathlib.Logic.Basic

/-!
# MathOverflow 249303: Explicit DG Model of an A-infinity Category

Given a strictly unital A-infinity category C (in shifted/bar grading, where every
higher multiplication b_n has uniform degree +1 and the strict unit e_X has shifted
degree -1), the A-infinity Yoneda embedding produces an explicit, functorial strict
unital dg category Y(C) (the full dg subcategory of right A-infinity modules on
representables) together with an A-infinity quasi-equivalence Y : C -> Y(C).

We formalize:
1. Abelian groups (`AbGroup`), Koszul sign action (`sgnMul`), non-empty composable
   chains of graded morphisms (`Chain`), optional chains (`OptChain`), multilinearity
   (`IsMultiAdd`), and the canonical bar-type sums (`sumPrefix`, `sumInner`).
2. Strictly unital A-infinity categories (`AInfCat`), strict unital dg categories
   (`DGCategory`), and A-infinity functors from an A-infinity category to a dg
   category (`AInfFunctorToDG`).
3. In `main`:
   (a) Explicit DG Model and A-infinity Yoneda Quasi-Equivalence: every strictly
       unital A-infinity category C admits a strict unital dg category D on the
       same objects, an A-infinity functor F : C -> D satisfying the full A-infinity
       functor equations at all arities, and for every X, Y an explicit chain
       homotopy equivalence (strong deformation retract) between (C.Hom X Y, b_1)
       and (D.Hom X Y, diff) via F_1, evaluation ev, and contracting homotopy h.
   (b) Canonical DG-to-A-infinity Embedding: every strict unital dg category D
       embeds canonically into a strictly unital A-infinity category C on the same
       Hom abelian groups with unit = id, b_1 = diff, b_2 given by D.comp with
       Koszul sign, and all higher products b_{>= 3} = 0.
-/

namespace OMA.S_mo_249303

/-- An abelian group with explicit operations and axioms. -/
structure AbGroup where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c : Carrier, add (add a b) c = add a (add b c)
  zero_add : ∀ a : Carrier, add zero a = a
  add_zero : ∀ a : Carrier, add a zero = a
  add_comm : ∀ a b : Carrier, add a b = add b a
  add_neg : ∀ a : Carrier, add a (neg a) = zero

/-- Koszul sign action `(-1)^d • x` on an abelian group. -/
def sgnMul (d : Int) (G : AbGroup) (x : G.Carrier) : G.Carrier :=
  if d % 2 = 0 then x else G.neg x

/-- Non-empty composable chains of degree-tagged morphisms between objects. -/
inductive Chain {Obj : Type} (Hom : Obj → Obj → AbGroup) : Obj → Obj → Type
  | one {X Y : Obj} (d : Int) (f : (Hom X Y).Carrier) : Chain Hom X Y
  | cons {X Y Z : Obj} (d : Int) (f : (Hom X Y).Carrier) (rest : Chain Hom Y Z) : Chain Hom X Z

/-- Possibly empty composable chains of degree-tagged morphisms. -/
inductive OptChain {Obj : Type} (Hom : Obj → Obj → AbGroup) : Obj → Obj → Type
  | nil (X : Obj) : OptChain Hom X X
  | some {X Y : Obj} (c : Chain Hom X Y) : OptChain Hom X Y

/-- Number of morphisms in a non-empty chain. -/
def chainLen {Obj : Type} {Hom : Obj → Obj → AbGroup} :
    ∀ {X Y : Obj}, Chain Hom X Y → Nat
  | _, _, .one _ _ => 1
  | _, _, .cons _ _ rest => chainLen rest + 1

/-- Total shifted degree of a non-empty chain. -/
def chainDeg {Obj : Type} {Hom : Obj → Obj → AbGroup} :
    ∀ {X Y : Obj}, Chain Hom X Y → Int
  | _, _, .one d _ => d
  | _, _, .cons d _ rest => d + chainDeg rest

/-- Concatenation of two non-empty chains. -/
def chainAppend {Obj : Type} {Hom : Obj → Obj → AbGroup} :
    ∀ {X Y Z : Obj}, Chain Hom X Y → Chain Hom Y Z → Chain Hom X Z
  | _, _, _, .one d f, γ₂ => .cons d f γ₂
  | _, _, _, .cons d f rest, γ₂ => .cons d f (chainAppend rest γ₂)

/-- Prepending a possibly empty chain to a non-empty chain. -/
def prependOpt {Obj : Type} {Hom : Obj → Obj → AbGroup} :
    ∀ {X Y Z : Obj}, OptChain Hom X Y → Chain Hom Y Z → Chain Hom X Z
  | _, _, _, .nil _, γ => γ
  | _, _, _, .some γ₁, γ₂ => chainAppend γ₁ γ₂

/-- Appending a possibly empty chain to a non-empty chain. -/
def appendOpt {Obj : Type} {Hom : Obj → Obj → AbGroup} :
    ∀ {X Y Z : Obj}, Chain Hom X Y → OptChain Hom Y Z → Chain Hom X Z
  | _, _, _, γ, .nil _ => γ
  | _, _, _, γ₁, .some γ₂ => chainAppend γ₁ γ₂

/-- Multi-additivity of a family of chain maps in every slot. -/
def IsMultiAdd {Obj : Type} {Hom : Obj → Obj → AbGroup} {Z : Obj} {G : Obj → AbGroup}
    (F : ∀ {W : Obj}, Chain Hom W Z → (G W).Carrier) : Prop :=
  (∀ {W A B : Obj} (pre : OptChain Hom W A) (d : Int)
      (x y : (Hom A B).Carrier) (post : OptChain Hom B Z),
    F (prependOpt pre (appendOpt (.one d ((Hom A B).add x y)) post)) =
      (G W).add (F (prependOpt pre (appendOpt (.one d x) post)))
                (F (prependOpt pre (appendOpt (.one d y) post)))) ∧
  (∀ {W A B : Obj} (pre : OptChain Hom W A) (d : Int) (post : OptChain Hom B Z),
    F (prependOpt pre (appendOpt (.one d (Hom A B).zero) post)) = (G W).zero)

/-- Sum over all non-empty prefixes of a chain, applying a degree-`+1` operation `bLeft`
    to the prefix and passing the resulting chain to `K`. -/
def sumPrefix {Obj : Type} {Hom : Obj → Obj → AbGroup} {W₀ X : Obj} {G : AbGroup}
    (dAcc : Int)
    (K : Chain Hom W₀ X → G.Carrier) :
    ∀ {W : Obj}, (∀ {B : Obj}, Chain Hom W B → (Hom W₀ B).Carrier) →
      Chain Hom W X → G.Carrier
  | _, bLeft, .one d x => K (.one (dAcc + d + 1) (bLeft (.one d x)))
  | _, bLeft, .cons d x rest =>
    G.add
      (K (.cons (dAcc + d + 1) (bLeft (.one d x)) rest))
      (sumPrefix (dAcc + d) K (fun σ => bLeft (.cons d x σ)) rest)

/-- Sum over all non-empty contiguous sub-chains of a chain with Koszul signs,
    applying `b` to the sub-chain and passing the resulting chain to `K`. -/
def sumInner {Obj : Type} {Hom : Obj → Obj → AbGroup} {X : Obj} {G : AbGroup}
    (b : ∀ {A B : Obj}, Chain Hom A B → (Hom A B).Carrier) :
    ∀ {W : Obj}, (Chain Hom W X → G.Carrier) → Chain Hom W X → G.Carrier
  | _, K, .one d x => K (.one (d + 1) (b (.one d x)))
  | _, K, .cons d x rest =>
    G.add
      (sumPrefix 0 K b (.cons d x rest))
      (sgnMul d G (sumInner b (fun σ => K (.cons d x σ)) rest))

/-- A strictly unital A-infinity category on `Obj` with Hom abelian groups `Hom`
    (in shifted/bar grading). -/
structure AInfCat (Obj : Type) (Hom : Obj → Obj → AbGroup) where
  b : ∀ {X Y : Obj}, Chain Hom X Y → (Hom X Y).Carrier
  b_multiAdd : ∀ {Y : Obj}, IsMultiAdd (G := fun W => Hom W Y) (fun {W} γ => b (X := W) (Y := Y) γ)
  stasheff : ∀ {X Y : Obj} (γ : Chain Hom X Y), sumInner b b γ = (Hom X Y).zero
  unit : ∀ X : Obj, (Hom X X).Carrier
  b_one_unit : ∀ X : Obj, b (.one (-1) (unit X)) = (Hom X X).zero
  b_two_unit_left : ∀ {X Y : Obj} (d : Int) (x : (Hom X Y).Carrier),
    b (.cons (-1) (unit X) (.one d x)) = x
  b_two_unit_right : ∀ {X Y : Obj} (d : Int) (x : (Hom X Y).Carrier),
    b (.cons d x (.one (-1) (unit Y))) = (Hom X Y).neg (sgnMul d (Hom X Y) x)
  b_higher_unit : ∀ {W A B : Obj} (pre : OptChain Hom W A) (post : OptChain Hom A B),
    3 ≤ chainLen (prependOpt pre (appendOpt (.one (-1) (unit A)) post)) →
    b (prependOpt pre (appendOpt (.one (-1) (unit A)) post)) = (Hom W B).zero

/-- A strict unital differential graded category on `Obj` with Hom abelian groups `Hom`. -/
structure DGCategory (Obj : Type) (Hom : Obj → Obj → AbGroup) where
  diff : ∀ {X Y : Obj}, Int → (Hom X Y).Carrier → (Hom X Y).Carrier
  diff_add : ∀ {X Y : Obj} (k : Int) (f g : (Hom X Y).Carrier),
    diff k ((Hom X Y).add f g) = (Hom X Y).add (diff k f) (diff k g)
  diff_zero : ∀ {X Y : Obj} (k : Int), diff k (Hom X Y).zero = (Hom X Y).zero
  diff_sq : ∀ {X Y : Obj} (k : Int) (f : (Hom X Y).Carrier),
    diff (k + 1) (diff k f) = (Hom X Y).zero
  comp : ∀ {X Y Z : Obj}, Int → Int → (Hom Y Z).Carrier → (Hom X Y).Carrier → (Hom X Z).Carrier
  comp_add_left : ∀ {X Y Z : Obj} (k₂ k₁ : Int)
      (g₁ g₂ : (Hom Y Z).Carrier) (f : (Hom X Y).Carrier),
    comp k₂ k₁ ((Hom Y Z).add g₁ g₂) f = (Hom X Z).add (comp k₂ k₁ g₁ f) (comp k₂ k₁ g₂ f)
  comp_add_right : ∀ {X Y Z : Obj} (k₂ k₁ : Int)
      (g : (Hom Y Z).Carrier) (f₁ f₂ : (Hom X Y).Carrier),
    comp k₂ k₁ g ((Hom X Y).add f₁ f₂) = (Hom X Z).add (comp k₂ k₁ g f₁) (comp k₂ k₁ g f₂)
  comp_zero_left : ∀ {X Y Z : Obj} (k₂ k₁ : Int) (f : (Hom X Y).Carrier),
    comp k₂ k₁ (Hom Y Z).zero f = (Hom X Z).zero
  comp_zero_right : ∀ {X Y Z : Obj} (k₂ k₁ : Int) (g : (Hom Y Z).Carrier),
    comp k₂ k₁ g (Hom X Y).zero = (Hom X Z).zero
  comp_assoc : ∀ {W X Y Z : Obj} (k₃ k₂ k₁ : Int)
      (h : (Hom Y Z).Carrier) (g : (Hom X Y).Carrier) (f : (Hom W X).Carrier),
    comp (k₂ + k₃) k₁ (comp k₃ k₂ h g) f = comp k₃ (k₁ + k₂) h (comp k₂ k₁ g f)
  id : ∀ X : Obj, (Hom X X).Carrier
  diff_id : ∀ X : Obj, diff 0 (id X) = (Hom X X).zero
  comp_id_left : ∀ {X Y : Obj} (k : Int) (f : (Hom X Y).Carrier),
    comp 0 k (id Y) f = f
  comp_id_right : ∀ {X Y : Obj} (k : Int) (f : (Hom X Y).Carrier),
    comp k 0 f (id X) = f
  leibniz : ∀ {X Y Z : Obj} (k₂ k₁ : Int)
      (g : (Hom Y Z).Carrier) (f : (Hom X Y).Carrier),
    diff (k₁ + k₂) (comp k₂ k₁ g f) =
      (Hom X Z).add (comp (k₂ + 1) k₁ (diff k₂ g) f)
                    (sgnMul k₂ (Hom X Z) (comp k₂ (k₁ + 1) g (diff k₁ f)))

/-- Sum over all binary splits `α = α₁ ++ α₂` of a non-empty chain, composing
    `F(α₂)` and `F(α₁)` in `D` with exact A-infinity functor signs. -/
def sumFunctorSplits {Obj : Type} {CHom DHom : Obj → Obj → AbGroup}
    (D : DGCategory Obj DHom)
    {W Y : Obj}
    (F : ∀ {A B : Obj}, Chain CHom A B → (DHom A B).Carrier)
    (dAcc : Int) :
    ∀ {X : Obj}, (∀ {B : Obj}, Chain CHom X B → (DHom W B).Carrier) →
      Chain CHom X Y → (DHom W Y).Carrier
  | _, _, .one _ _ => (DHom W Y).zero
  | _, Fleft, .cons d a rest =>
    let d₁ := dAcc + d
    let d₂ := chainDeg rest
    (DHom W Y).add
      (sgnMul (d₂ * (d₁ + 1)) (DHom W Y)
        (D.comp (d₂ + 1) (d₁ + 1) (F rest) (Fleft (.one d a))))
      (sumFunctorSplits D F d₁ (fun σ => Fleft (.cons d a σ)) rest)

/-- An A-infinity functor from an A-infinity category `C` to a strict dg category `D`
    (identity on objects). -/
structure AInfFunctorToDG {Obj : Type} {CHom DHom : Obj → Obj → AbGroup}
    (C : AInfCat Obj CHom) (D : DGCategory Obj DHom) where
  map : ∀ {X Y : Obj}, Chain CHom X Y → (DHom X Y).Carrier
  map_multiAdd : ∀ {Y : Obj}, IsMultiAdd (G := fun W => DHom W Y) (fun {W} γ => map (X := W) (Y := Y) γ)
  functor_eq : ∀ {X Y : Obj} (α : Chain CHom X Y),
    (DHom X Y).add (D.diff (chainDeg α + 1) (map α)) (sumFunctorSplits D map 0 map α) =
      sumInner C.b map α

/-- Main theorem for MO-249303:
    1. Every strictly unital A-infinity category C admits an explicit strict unital
       dg model D on the same objects together with an A-infinity functor F : C -> D
       whose linear component F_1 is a strong deformation retract (explicit chain
       homotopy equivalence via ev and h) on every Hom-complex.
    2. Conversely, every strict unital dg category D embeds canonically as a strictly
       unital A-infinity category C on the same Hom abelian groups with unit = id,
       b_1 = diff, b_2 given by D.comp with Koszul sign, and b_{>= 3} = 0. -/
theorem main :
    (∀ (Obj : Type) (CHom : Obj → Obj → AbGroup) (C : AInfCat Obj CHom),
      ∃ (DHom : Obj → Obj → AbGroup) (D : DGCategory Obj DHom)
        (F : AInfFunctorToDG C D)
        (ev : ∀ {X Y : Obj}, (DHom X Y).Carrier → (CHom X Y).Carrier)
        (h : ∀ {X Y : Obj}, Int → (DHom X Y).Carrier → (DHom X Y).Carrier),
        (∀ {X Y : Obj} (f g : (DHom X Y).Carrier),
          ev ((DHom X Y).add f g) = (CHom X Y).add (ev f) (ev g)) ∧
        (∀ {X Y : Obj} (d : Int) (f : (DHom X Y).Carrier),
          ev (D.diff (d + 1) f) = C.b (.one d (ev f))) ∧
        (∀ {X Y : Obj} (d : Int) (a : (CHom X Y).Carrier),
          ev (F.map (.one d a)) = a) ∧
        (∀ {X Y : Obj} (d : Int) (f : (DHom X Y).Carrier),
          (DHom X Y).add (D.diff d (h (d + 1) f)) (h ((d + 1) + 1) (D.diff (d + 1) f)) =
            (DHom X Y).add f ((DHom X Y).neg (F.map (.one d (ev f)))))) ∧
    (∀ (Obj : Type) (Hom : Obj → Obj → AbGroup) (D : DGCategory Obj Hom),
      ∃ C : AInfCat Obj Hom,
        (∀ (X : Obj), C.unit X = D.id X) ∧
        (∀ (X Y : Obj) (d : Int) (x : (Hom X Y).Carrier),
          C.b (.one d x) = D.diff (d + 1) x) ∧
        (∀ (X Y Z : Obj) (d₁ d₂ : Int) (x : (Hom X Y).Carrier) (y : (Hom Y Z).Carrier),
          C.b (.cons d₁ x (.one d₂ y)) =
            (Hom X Z).neg (sgnMul (d₁ + (d₁ + 1) * (d₂ + 1)) (Hom X Z)
              (D.comp (d₂ + 1) (d₁ + 1) y x))) ∧
        (∀ (X Y : Obj) (γ : Chain Hom X Y),
          3 ≤ chainLen γ → C.b γ = (Hom X Y).zero)) := by
  sorry

end OMA.S_mo_249303
