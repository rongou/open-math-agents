import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_285738

/-!
# MathOverflow 285738: Bijection on Tilting Modules

Given a finite-dimensional hereditary algebra `A`, let `X_A` denote the set of basic tilting
`A`-modules, ordered by inclusion of torsion classes `T_1 <= T_2 <-> Fac(T_1) <= Fac(T_2)`
(equivalently `Ext^1_A(T_2, T_1) = 0`), with top element `A` and bottom element `D(A)`.

A canonical bijection sending `A` to `D(A)` would naturally be an anti-automorphism of this
tilting poset. Following the accepted answer to MO 285738:
1. Any poset anti-automorphism of a bounded poset sends `top` to `bot` and `bot` to `top`,
   and induces a bijection between the lower covers of `top` and the upper covers of `bot`.
2. For the `D_4` quiver oriented towards its central node (`1 -> 0`, `2 -> 0`, `3 -> 0`),
   the tilting poset has `A` as top with exactly `1` lower cover and `D(A)` as bottom with
   exactly `3` upper covers, so no poset anti-automorphism exists.
3. By contrast, for the `A_2` quiver (`1 -> 0`) in the same star-quiver framework, the
   tilting poset has `A != D(A)` and does admit a poset anti-automorphism swapping `A` and `D(A)`.
-/

/-! ## 1. Posets, Covers, and Anti-Automorphisms -/

structure PosetData (Carrier : Type) where
  le : Carrier → Carrier → Prop
  le_refl : ∀ x, le x x
  le_trans : ∀ x y z, le x y → le y z → le x z
  le_antisym : ∀ x y, le x y → le y x → x = y

def IsTop {α : Type} (P : PosetData α) (t : α) : Prop :=
  ∀ x : α, P.le x t

def IsBot {α : Type} (P : PosetData α) (b : α) : Prop :=
  ∀ x : α, P.le b x

def IsCover {α : Type} (P : PosetData α) (x y : α) : Prop :=
  P.le x y ∧ x ≠ y ∧ ∀ z : α, P.le x z → P.le z y → z = x ∨ z = y

structure IsAntiAut {α : Type} (P : PosetData α) (φ : α → α) : Prop where
  bijective : Function.Bijective φ
  anti : ∀ x y : α, P.le x y ↔ P.le (φ y) (φ x)

structure BoundedPoset (Carrier : Type) extends PosetData Carrier where
  top : Carrier
  bot : Carrier
  top_isTop : IsTop toPosetData top
  bot_isBot : IsBot toPosetData bot

/-! ## 2. Star Quiver Representations over F_2 and Tilting Partial Order -/

/-- A representation over `F_2` of the star quiver with central vertex `0` and `m` leaf
vertices `1 .. m` oriented towards `0` (`k -> 0`). -/
structure StarQuiverRep (m : Nat) where
  d0 : Nat
  dk : Fin m → Nat
  maps : (k : Fin m) → Fin (dk k) → Fin d0 → Bool

def boolSum : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (boolSum (fun i : Fin n => f i.castSucc)) (f (Fin.last n))

/-- The Ringel-Euler differential `d_{X,Y} : Hom_0(X,Y) (+) prod_k Hom_k(X,Y) -> prod_k Hom(X_k, Y_0)`
for two representations of the star quiver. Its kernel is `Hom(X, Y)` and its cokernel is
`Ext^1(X, Y)`, so `Ext^1(X, Y) = 0` iff `starDiff X Y` is surjective. -/
structure StarEndoTuple {m : Nat} (X Y : StarQuiverRep m) where
  phi0 : Fin X.d0 → Fin Y.d0 → Bool
  phik : (k : Fin m) → Fin (X.dk k) → Fin (Y.dk k) → Bool

def starDiff {m : Nat} (X Y : StarQuiverRep m) (t : StarEndoTuple X Y)
    (k : Fin m) (a : Fin (X.dk k)) (b : Fin Y.d0) : Bool :=
  xor
    (boolSum (fun c : Fin X.d0 => and (X.maps k a c) (t.phi0 c b)))
    (boolSum (fun d : Fin (Y.dk k) => and (t.phik k a d) (Y.maps k d b)))

def ExtZero {m : Nat} (X Y : StarQuiverRep m) : Prop :=
  ∀ target : (k : Fin m) → Fin (X.dk k) → Fin (Y.d0) → Bool,
    ∃ t : StarEndoTuple X Y, ∀ k a b, starDiff X Y t k a b = target k a b

/-- A basic tilting tuple of `m + 1` pairwise non-isomorphic indecomposables without
self-extensions (`Ext^1(T, T) = 0`). -/
structure TiltingTuple {m N : Nat} (indecs : Fin N → StarQuiverRep m) where
  summand : Fin (m + 1) → Fin N
  strictMono : ∀ i j : Fin (m + 1), i < j → summand i < summand j
  noSelfExt : ∀ i j : Fin (m + 1), ExtZero (indecs (summand i)) (indecs (summand j))

/-- Inclusion of torsion classes: `T1 <= T2` iff `Fac(T1) <= Fac(T2)`, which for
finite-dimensional hereditary algebras equals `Ext^1(T2, T_1) = 0`. -/
def TiltingLe {m N : Nat} (indecs : Fin N → StarQuiverRep m)
    (T1 T2 : TiltingTuple indecs) : Prop :=
  ∀ i j : Fin (m + 1), ExtZero (indecs (T2.summand i)) (indecs (T1.summand j))

/-! ## 3. Concrete Indecomposables for D_4 (m = 3) and A_2 (m = 1) -/

def repMk3 (d0 d1 d2 d3 : Nat)
    (f1 : Fin d1 → Fin d0 → Bool)
    (f2 : Fin d2 → Fin d0 → Bool)
    (f3 : Fin d3 → Fin d0 → Bool) : StarQuiverRep 3 where
  d0 := d0
  dk := fun
    | ⟨0, _⟩ => d1
    | ⟨1, _⟩ => d2
    | ⟨2, _⟩ => d3
  maps
    | ⟨0, _⟩ => f1
    | ⟨1, _⟩ => f2
    | ⟨2, _⟩ => f3

def d4Indecs : Fin 12 → StarQuiverRep 3
  | ⟨0, _⟩  => repMk3 1 0 0 0 (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
  | ⟨1, _⟩  => repMk3 1 1 0 0 (fun _ _ => true) (fun i => i.elim0) (fun i => i.elim0)
  | ⟨2, _⟩  => repMk3 1 0 1 0 (fun i => i.elim0) (fun _ _ => true) (fun i => i.elim0)
  | ⟨3, _⟩  => repMk3 1 0 0 1 (fun i => i.elim0) (fun i => i.elim0) (fun _ _ => true)
  | ⟨4, _⟩  => repMk3 0 1 0 0 (fun _ j => j.elim0) (fun i => i.elim0) (fun i => i.elim0)
  | ⟨5, _⟩  => repMk3 0 0 1 0 (fun i => i.elim0) (fun _ j => j.elim0) (fun i => i.elim0)
  | ⟨6, _⟩  => repMk3 0 0 0 1 (fun i => i.elim0) (fun i => i.elim0) (fun _ j => j.elim0)
  | ⟨7, _⟩  => repMk3 1 1 1 0 (fun _ _ => true) (fun _ _ => true) (fun i => i.elim0)
  | ⟨8, _⟩  => repMk3 1 1 0 1 (fun _ _ => true) (fun i => i.elim0) (fun _ _ => true)
  | ⟨9, _⟩  => repMk3 1 0 1 1 (fun i => i.elim0) (fun _ _ => true) (fun _ _ => true)
  | ⟨10, _⟩ => repMk3 1 1 1 1 (fun _ _ => true) (fun _ _ => true) (fun _ _ => true)
  | ⟨11, _⟩ => repMk3 2 1 1 1
      (fun _ j => decide (j.val = 0))
      (fun _ j => decide (j.val = 1))
      (fun _ _ => true)

def repMk1 (d0 d1 : Nat) (f1 : Fin d1 → Fin d0 → Bool) : StarQuiverRep 1 where
  d0 := d0
  dk := fun _ => d1
  maps := fun _ => f1

def a2Indecs : Fin 3 → StarQuiverRep 1
  | ⟨0, _⟩ => repMk1 1 0 (fun i => i.elim0)
  | ⟨1, _⟩ => repMk1 1 1 (fun _ _ => true)
  | ⟨2, _⟩ => repMk1 0 1 (fun _ j => j.elim0)

/-! ## 4. Main Theorem -/

theorem main :
    -- Part 1: General poset anti-automorphism obstruction via cover counts of top and bot
    (∀ {α : Type} (P : BoundedPoset α) (lowerTop upperBot : List α),
      lowerTop.Nodup →
      upperBot.Nodup →
      (∀ x, x ∈ lowerTop ↔ IsCover P.toPosetData x P.top) →
      (∀ y, y ∈ upperBot ↔ IsCover P.toPosetData P.bot y) →
      (∀ φ : α → α, IsAntiAut P.toPosetData φ →
        φ P.top = P.bot ∧ φ P.bot = P.top) ∧
      (lowerTop.length ≠ upperBot.length → ¬ ∃ φ : α → α, IsAntiAut P.toPosetData φ))
    ∧
    -- Part 2: Negative witness for D_4 oriented towards its central node (1 lower cover vs 3 upper covers)
    (∃ P : BoundedPoset (TiltingTuple d4Indecs),
      (∀ T1 T2 : TiltingTuple d4Indecs, P.le T1 T2 ↔ TiltingLe d4Indecs T1 T2) ∧
      P.top.summand = (fun | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨3, by decide⟩) ∧
      P.bot.summand = (fun | ⟨0, _⟩ => ⟨4, by decide⟩ | ⟨1, _⟩ => ⟨5, by decide⟩ | ⟨2, _⟩ => ⟨6, by decide⟩ | ⟨3, _⟩ => ⟨10, by decide⟩) ∧
      (∃ (lTop uBot : List (TiltingTuple d4Indecs)),
        lTop.Nodup ∧ uBot.Nodup ∧
        (∀ x, x ∈ lTop ↔ IsCover P.toPosetData x P.top) ∧
        (∀ y, y ∈ uBot ↔ IsCover P.toPosetData P.bot y) ∧
        lTop.length = 1 ∧ uBot.length = 3) ∧
      ¬ ∃ φ : TiltingTuple d4Indecs → TiltingTuple d4Indecs, IsAntiAut P.toPosetData φ)
    ∧
    -- Part 3: Coupled positive contrast for A_2 (1 -> 0), where an anti-automorphism exists
    (∃ P : BoundedPoset (TiltingTuple a2Indecs),
      (∀ T1 T2 : TiltingTuple a2Indecs, P.le T1 T2 ↔ TiltingLe a2Indecs T1 T2) ∧
      P.top.summand = (fun | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩) ∧
      P.bot.summand = (fun | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩) ∧
      P.top ≠ P.bot ∧
      ∃ φ : TiltingTuple a2Indecs → TiltingTuple a2Indecs,
        IsAntiAut P.toPosetData φ ∧ φ P.top = P.bot ∧ φ P.bot = P.top) := by
  sorry

end OMA.S_mo_285738
