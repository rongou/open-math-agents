import Mathlib.Logic.Basic

namespace OMA.S_mo_169074

/-!
# Goodwillie Calculus and Morphisms of Functors via Taylor Towers (MO-169074)

Given functors `F, G` equipped with their Goodwillie Taylor towers
`p_n^F : F → P_n F`, `q_n^F : P_n F → P_{n-1} F` (where `P_n F` is the universal
`n`-excisive approximation of `F`), MO-169074 asks how morphisms `s : F → G` are
described in terms of the Goodwillie towers of `F` and `G`.

Working in an arbitrary category of functors with a monotone family of `n`-excisive
objects (`IsExcisive n E`) and Goodwillie Taylor towers (`IsGoodwillieTower`), we prove:
1. **Functoriality of Taylor towers**: every morphism `s : F → G` induces a unique
   compatible tower morphism `P_n s : P_n F → P_n G`, preserving identities and compositions.
2. **Exact classification of morphisms**: whenever `G` is convergent (`G ≃ lim_n P_n G`),
   the map `s ↦ (P_n s)` is a bijection between `Hom(F, G)` and compatible tower morphisms
   `Hom_Tower({P_n F}, {P_n G})`.
3. **Tower detection of isomorphisms**: for convergent `F` and `G`, `s : F → G` is an
   isomorphism if and only if `P_n s : P_n F → P_n G` is an isomorphism for all `n`.
4. **Induced morphisms on homogeneous layers**: every tower morphism induces unique,
   functorial morphisms `D_n F → D_n G` on the fibers `D_n = fib(P_n → P_{n-1})`.
-/

/-- Category axioms on `(Obj, Hom, cid, ccomp)`. -/
def IsCategory {Obj : Type} (Hom : Obj → Obj → Type)
    (cid : ∀ X : Obj, Hom X X)
    (ccomp : ∀ X Y Z : Obj, Hom Y Z → Hom X Y → Hom X Z) : Prop :=
  (∀ X Y : Obj, ∀ f : Hom X Y, ccomp X Y Y (cid Y) f = f) ∧
  (∀ X Y : Obj, ∀ f : Hom X Y, ccomp X X Y f (cid X) = f) ∧
  (∀ W X Y Z : Obj, ∀ h : Hom Y Z, ∀ g : Hom X Y, ∀ f : Hom W X,
    ccomp W Y Z h (ccomp W X Y g f) = ccomp W X Z (ccomp X Y Z h g) f)

/-- Isomorphism predicate in `(Obj, Hom, cid, ccomp)`. -/
def IsIso {Obj : Type} {Hom : Obj → Obj → Type}
    (cid : ∀ X : Obj, Hom X X)
    (ccomp : ∀ X Y Z : Obj, Hom Y Z → Hom X Y → Hom X Z)
    {X Y : Obj} (f : Hom X Y) : Prop :=
  ∃ g : Hom Y X, ccomp X Y X g f = cid X ∧ ccomp Y X Y f g = cid Y

/-- Monotonicity of `n`-excisive objects: every `n`-excisive functor is `(n + 1)`-excisive. -/
def IsMonotoneExcisive {Obj : Type} (IsExc : Nat → Obj → Prop) : Prop :=
  ∀ n : Nat, ∀ E : Obj, IsExc n E → IsExc (n + 1) E

/-- A Goodwillie Taylor tower `(P, p, q)` for an object `F`: each `P n` is `n`-excisive,
`p n : F → P n` is initial among morphisms from `F` to `n`-excisive objects, and the
bonding maps `q n : P (n + 1) → P n` satisfy `q n ∘ p (n + 1) = p n`. -/
def IsGoodwillieTower {Obj : Type} {Hom : Obj → Obj → Type}
    (ccomp : ∀ X Y Z : Obj, Hom Y Z → Hom X Y → Hom X Z)
    (IsExc : Nat → Obj → Prop)
    (F : Obj) (P : Nat → Obj)
    (p : ∀ n : Nat, Hom F (P n))
    (q : ∀ n : Nat, Hom (P (n + 1)) (P n)) : Prop :=
  (∀ n : Nat, IsExc n (P n)) ∧
  (∀ n : Nat, ∀ E : Obj, IsExc n E → ∀ u : Hom F E,
    ∃ h : Hom (P n) E,
      ccomp F (P n) E h (p n) = u ∧
      ∀ h' : Hom (P n) E, ccomp F (P n) E h' (p n) = u → h' = h) ∧
  (∀ n : Nat, ccomp F (P (n + 1)) (P n) (q n) (p (n + 1)) = p n)

/-- Convergence of the Goodwillie tower of `F`: `F` is the inverse limit of `(P, q)` via `p`. -/
def IsConvergentTower {Obj : Type} {Hom : Obj → Obj → Type}
    (ccomp : ∀ X Y Z : Obj, Hom Y Z → Hom X Y → Hom X Z)
    (F : Obj) (P : Nat → Obj)
    (p : ∀ n : Nat, Hom F (P n))
    (q : ∀ n : Nat, Hom (P (n + 1)) (P n)) : Prop :=
  ∀ W : Obj, ∀ u : ∀ n : Nat, Hom W (P n),
    (∀ n : Nat, ccomp W (P (n + 1)) (P n) (q n) (u (n + 1)) = u n) →
    ∃ s : Hom W F,
      (∀ n : Nat, ccomp W F (P n) (p n) s = u n) ∧
      (∀ s' : Hom W F, (∀ n : Nat, ccomp W F (P n) (p n) s' = u n) → s' = s)

/-- Compatibility of a tower morphism `τ : {P_n F} → {P_n G}` with the bonding maps `q`. -/
def IsTowerMor {Obj : Type} {Hom : Obj → Obj → Type}
    (ccomp : ∀ X Y Z : Obj, Hom Y Z → Hom X Y → Hom X Z)
    (PF PG : Nat → Obj)
    (qF : ∀ n : Nat, Hom (PF (n + 1)) (PF n))
    (qG : ∀ n : Nat, Hom (PG (n + 1)) (PG n))
    (τ : ∀ n : Nat, Hom (PF n) (PG n)) : Prop :=
  ∀ n : Nat,
    ccomp (PF (n + 1)) (PG (n + 1)) (PG n) (qG n) (τ (n + 1)) =
      ccomp (PF (n + 1)) (PF n) (PG n) (τ n) (qF n)

/-- Universal fiber (homogeneous layer `D_{n+1}`) of a bonding map `q : A → B` with respect
to zero morphisms `z`. -/
def IsFiber {Obj : Type} {Hom : Obj → Obj → Type}
    (ccomp : ∀ X Y Z : Obj, Hom Y Z → Hom X Y → Hom X Z)
    (z : ∀ X Y : Obj, Hom X Y)
    {A B D : Obj} (q : Hom A B) (i : Hom D A) : Prop :=
  ccomp D A B q i = z D B ∧
  ∀ W : Obj, ∀ f : Hom W A, ccomp W A B q f = z W B →
    ∃ g : Hom W D,
      ccomp W D A i g = f ∧
      ∀ g' : Hom W D, ccomp W D A i g' = f → g' = g

/-- Complete characterization of morphisms between functors in terms of their Goodwillie
Taylor towers and homogeneous layers. -/
theorem main :
    ∀ {Obj : Type} (Hom : Obj → Obj → Type)
      (cid : ∀ X : Obj, Hom X X)
      (ccomp : ∀ X Y Z : Obj, Hom Y Z → Hom X Y → Hom X Z)
      (IsExc : Nat → Obj → Prop),
      IsCategory Hom cid ccomp →
      IsMonotoneExcisive IsExc →
      -- (1) Functoriality and uniqueness of the induced Goodwillie tower morphism
      (∀ (F G : Obj) (PF PG : Nat → Obj)
          (pF : ∀ n : Nat, Hom F (PF n)) (qF : ∀ n : Nat, Hom (PF (n + 1)) (PF n))
          (pG : ∀ n : Nat, Hom G (PG n)) (qG : ∀ n : Nat, Hom (PG (n + 1)) (PG n)),
          IsGoodwillieTower ccomp IsExc F PF pF qF →
          IsGoodwillieTower ccomp IsExc G PG pG qG →
          ∀ s : Hom F G,
            ∃ τ : ∀ n : Nat, Hom (PF n) (PG n),
              IsTowerMor ccomp PF PG qF qG τ ∧
              (∀ n : Nat, ccomp F (PF n) (PG n) (τ n) (pF n) = ccomp F G (PG n) (pG n) s) ∧
              (∀ τ' : ∀ n : Nat, Hom (PF n) (PG n),
                (∀ n : Nat, ccomp F (PF n) (PG n) (τ' n) (pF n) = ccomp F G (PG n) (pG n) s) →
                ∀ n : Nat, τ' n = τ n)) ∧
      -- (2) Exact bijection `Hom(F, G) ≃ Hom_Tower({P_n F}, {P_n G})` when `G` is convergent
      (∀ (F G : Obj) (PF PG : Nat → Obj)
          (pF : ∀ n : Nat, Hom F (PF n)) (qF : ∀ n : Nat, Hom (PF (n + 1)) (PF n))
          (pG : ∀ n : Nat, Hom G (PG n)) (qG : ∀ n : Nat, Hom (PG (n + 1)) (PG n)),
          IsGoodwillieTower ccomp IsExc F PF pF qF →
          IsGoodwillieTower ccomp IsExc G PG pG qG →
          IsConvergentTower ccomp G PG pG qG →
          ∀ τ : ∀ n : Nat, Hom (PF n) (PG n),
            IsTowerMor ccomp PF PG qF qG τ →
            ∃ s : Hom F G,
              (∀ n : Nat, ccomp F (PF n) (PG n) (τ n) (pF n) = ccomp F G (PG n) (pG n) s) ∧
              (∀ s' : Hom F G,
                (∀ n : Nat, ccomp F (PF n) (PG n) (τ n) (pF n) = ccomp F G (PG n) (pG n) s') →
                s' = s)) ∧
      -- (3) Composition preservation of induced tower morphisms
      (∀ (F G H : Obj) (PF PG PH : Nat → Obj)
          (pF : ∀ n : Nat, Hom F (PF n)) (qF : ∀ n : Nat, Hom (PF (n + 1)) (PF n))
          (pG : ∀ n : Nat, Hom G (PG n)) (qG : ∀ n : Nat, Hom (PG (n + 1)) (PG n))
          (pH : ∀ n : Nat, Hom H (PH n)) (qH : ∀ n : Nat, Hom (PH (n + 1)) (PH n))
          (s : Hom F G) (t : Hom G H)
          (τ : ∀ n : Nat, Hom (PF n) (PG n)) (σ : ∀ n : Nat, Hom (PG n) (PH n))
          (ρ : ∀ n : Nat, Hom (PF n) (PH n)),
          IsGoodwillieTower ccomp IsExc F PF pF qF →
          IsGoodwillieTower ccomp IsExc G PG pG qG →
          IsGoodwillieTower ccomp IsExc H PH pH qH →
          (∀ n : Nat, ccomp F (PF n) (PG n) (τ n) (pF n) = ccomp F G (PG n) (pG n) s) →
          (∀ n : Nat, ccomp G (PG n) (PH n) (σ n) (pG n) = ccomp G H (PH n) (pH n) t) →
          (∀ n : Nat,
            ccomp F (PF n) (PH n) (ρ n) (pF n) =
              ccomp F H (PH n) (pH n) (ccomp F G H t s)) →
          ∀ n : Nat, ρ n = ccomp (PF n) (PG n) (PH n) (σ n) (τ n)) ∧
      -- (4) Tower detection of isomorphisms for convergent functors
      (∀ (F G : Obj) (PF PG : Nat → Obj)
          (pF : ∀ n : Nat, Hom F (PF n)) (qF : ∀ n : Nat, Hom (PF (n + 1)) (PF n))
          (pG : ∀ n : Nat, Hom G (PG n)) (qG : ∀ n : Nat, Hom (PG (n + 1)) (PG n))
          (s : Hom F G) (τ : ∀ n : Nat, Hom (PF n) (PG n)),
          IsGoodwillieTower ccomp IsExc F PF pF qF →
          IsGoodwillieTower ccomp IsExc G PG pG qG →
          IsConvergentTower ccomp F PF pF qF →
          IsConvergentTower ccomp G PG pG qG →
          (∀ n : Nat, ccomp F (PF n) (PG n) (τ n) (pF n) = ccomp F G (PG n) (pG n) s) →
          (IsIso cid ccomp s ↔ ∀ n : Nat, IsIso cid ccomp (τ n))) ∧
      -- (5) Induced morphisms on homogeneous layers `D_{n+1} = fib(q_n)`
      (∀ (z : ∀ X Y : Obj, Hom X Y),
          (∀ X Y Z : Obj, ∀ f : Hom Y Z, ccomp X Y Z f (z X Y) = z X Z) →
          ∀ (PF PG DF DG : Nat → Obj)
            (qF : ∀ n : Nat, Hom (PF (n + 1)) (PF n))
            (qG : ∀ n : Nat, Hom (PG (n + 1)) (PG n))
            (iF : ∀ n : Nat, Hom (DF n) (PF (n + 1)))
            (iG : ∀ n : Nat, Hom (DG n) (PG (n + 1)))
            (τ : ∀ n : Nat, Hom (PF n) (PG n)),
            (∀ n : Nat, IsFiber ccomp z (qF n) (iF n)) →
            (∀ n : Nat, IsFiber ccomp z (qG n) (iG n)) →
            IsTowerMor ccomp PF PG qF qG τ →
            ∀ n : Nat,
              ∃ δ : Hom (DF n) (DG n),
                ccomp (DF n) (DG n) (PG (n + 1)) (iG n) δ =
                  ccomp (DF n) (PF (n + 1)) (PG (n + 1)) (τ (n + 1)) (iF n) ∧
                ∀ δ' : Hom (DF n) (DG n),
                  ccomp (DF n) (DG n) (PG (n + 1)) (iG n) δ' =
                    ccomp (DF n) (PF (n + 1)) (PG (n + 1)) (τ (n + 1)) (iF n) →
                  δ' = δ) := by
  sorry

end OMA.S_mo_169074
