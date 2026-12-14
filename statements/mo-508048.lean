import Mathlib

namespace OMA.S_mo_508048

open CategoryTheory Simplicial

universe u

abbrev PosetNerve (P : Type) [Preorder P] : SSet.{u} :=
  nerve (ULift.{u} P)

def nerveOrderMap {P Q : Type} [Preorder P] [Preorder Q] (f : P →o Q) :
    PosetNerve.{u} P ⟶ PosetNerve.{u} Q :=
  nerveMap (show ULift.{u} P →o ULift.{u} Q from
    ⟨fun x => ⟨f x.down⟩, fun _ _ h => f.monotone h⟩).toFunctor

def vertexAt {P : Type} [Preorder P] {C : SSet.{u}}
    (D : PosetNerve.{u} P ⟶ C) (p : P) : C _⦋0⦌ :=
  D.app _ (nerveEquiv.symm ⟨p⟩)

def edgeAt {P : Type} [Preorder P] {C : SSet.{u}}
    (D : PosetNerve.{u} P ⟶ C) {p q : P} (h : p ≤ q) :
    C.Edge (vertexAt D p) (vertexAt D q) :=
  (nerve.edgeMk (homOfLE (show (⟨p⟩ : ULift.{u} P) ≤ ⟨q⟩ from h))).map D

def omits {P : Type} [Preorder P] (p : P) : (PosetNerve.{u} P).Subcomplex where
  obj _ := {s | ∀ j, (s.obj j).down ≠ p}
  map f _s hs j := hs ((SimplexCategory.toCat.map f.unop).toFunctor.obj j)

-- The boundary for testing initiality of a cocone or terminality of a cone.
-- The embedded P is kept fixed, including its distinguished apex p.
def extendsCones {P Q : Type} [Preorder P] [Preorder Q] {C : SSet.{u}}
    (D : PosetNerve.{u} P ⟶ C) (i : P →o Q) (p : P) {m : ℕ}
    (added : Fin (m + 1) → Q) : Prop :=
  let inset := nerveOrderMap.{u} i
  let B := SSet.Subcomplex.range inset ⊔ (omits (i p) ⊔ ⨆ j, omits (added j))
  let fixed := SSet.Subcomplex.lift inset (show SSet.Subcomplex.range inset ≤ B from le_sup_left)
  ∀ g : B.toSSet ⟶ C, fixed ≫ g = D →
    ∃ e : PosetNerve.{u} Q ⟶ C, B.ι ≫ e = g ∧ inset ≫ e = D

def isColimitCone {P : Type} [Preorder P] {C : SSet.{u}}
    (D : PosetNerve.{u} P ⟶ C) (apex : P) : Prop :=
  ∀ m : ℕ, extendsCones D ⟨Sum.inlₗ, Sum.Lex.inl_mono⟩ apex
    (Sum.inrₗ : Fin (m + 1) → P ⊕ₗ Fin (m + 1))

def isLimitCone {P : Type} [Preorder P] {C : SSet.{u}}
    (D : PosetNerve.{u} P ⟶ C) (apex : P) : Prop :=
  ∀ m : ℕ, extendsCones D ⟨Sum.inrₗ, Sum.Lex.inr_mono⟩ apex
    (Sum.inlₗ : Fin (m + 1) → Fin (m + 1) ⊕ₗ P)

def isZeroVertex {C : SSet.{u}} (z : C _⦋0⦌) : Prop :=
  let D : PosetNerve.{u} Unit ⟶ C := SSet.const z
  isColimitCone D () ∧ isLimitCone D ()

abbrev Square := Fin 2 × Fin 2

abbrev Rectangle := Fin 2 × Fin 3

def isPushoutSquare {C : SSet.{u}} (D : PosetNerve.{u} Square ⟶ C) : Prop :=
  isColimitCone D (1, 1)

def isPullbackSquare {C : SSet.{u}} (D : PosetNerve.{u} Square ⟶ C) : Prop :=
  isLimitCone D (0, 0)

def isStable (C : SSet.{u}) : Prop :=
  (∃ z, isZeroVertex (C := C) z) ∧
  (∀ g : (omits (P := Square) (1, 1)).toSSet ⟶ C,
    ∃ D, (omits (P := Square) (1, 1)).ι ≫ D = g ∧ isPushoutSquare D) ∧
  (∀ g : (omits (P := Square) (0, 0)).toSSet ⟶ C,
    ∃ D, (omits (P := Square) (0, 0)).ι ≫ D = g ∧ isPullbackSquare D) ∧
  ∀ D : PosetNerve.{u} Square ⟶ C, isPushoutSquare D ↔ isPullbackSquare D

abbrev Intervals := {ij : ℤ × ℤ // ij.1 ≤ ij.2}

def interval (i j : ℤ) (h : i ≤ j) : Intervals := ⟨(i, j), h⟩

def gapSquare (i j k : ℤ) (hij : i ≤ j) (hjk : j ≤ k) : Square →o Intervals where
  toFun p :=
    ⟨(if p.1 = 0 then i else j, if p.2 = 0 then j else k), by
      split <;> split <;> omega⟩
  monotone' := by
    intro a b hab
    change _ ∧ _ at hab
    obtain ⟨hrow, hcol⟩ := hab
    constructor
    · change (if a.1 = 0 then i else j) ≤ (if b.1 = 0 then i else j)
      split <;> split <;> omega
    · change (if a.2 = 0 then j else k) ≤ (if b.2 = 0 then j else k)
      split <;> split <;> omega

def isGap {C : SSet.{u}} (F : PosetNerve.{u} Intervals ⟶ C) : Prop :=
  (∀ i, isZeroVertex (vertexAt F (interval i i le_rfl))) ∧
  ∀ i j k hij hjk, isPushoutSquare (nerveOrderMap (gapSquare i j k hij hjk) ≫ F)

def isSuspensionSquare {C : SSet.{u}} (S : PosetNerve.{u} Square ⟶ C) : Prop :=
  isPushoutSquare S ∧ isZeroVertex (vertexAt S (0, 1)) ∧ isZeroVertex (vertexAt S (1, 0))

def columns (a b : Fin 3) (hab : a ≤ b) : Square →o Rectangle :=
  ⟨fun p => (p.1, if p.2 = 0 then a else b), by
    intro x y h
    refine ⟨h.1, ?_⟩
    have hcol := h.2
    change (if x.2 = 0 then a else b) ≤ (if y.2 = 0 then a else b)
    split <;> split <;> omega⟩

def cubeFace (i : Fin 2) : Square →o (Square × Fin 2) :=
  ⟨fun p => (p, i), fun _ _ h => ⟨h, le_rfl⟩⟩

def homClass {C : SSet.{u}} {x y : C _⦋0⦌} (e : C.Edge x y) :
    SSet.Truncated.HomotopyCategory.mk (V := (SSet.truncation 2).obj C) x ⟶
      SSet.Truncated.HomotopyCategory.mk (V := (SSet.truncation 2).obj C) y :=
  SSet.Truncated.HomotopyCategory.homMk e.toTruncated

/-- Choices of suspension squares and connecting maps in Remark 1.2.2.3.
The edge in degree pair n+1, n at shift t goes from F(n,n+1)[t]
to F(n-1,n)[t+1]. A cube exhibits the suspension of that edge. -/
structure LurieConstruction {C : SSet.{u}} (F : PosetNerve.{u} Intervals ⟶ C) where
  shifted : ℤ → ℤ → C _⦋0⦌
  unshifted (n : ℤ) : shifted n 0 = vertexAt F (interval (n - 1) n (by omega))
  suspension : ℤ → ℤ → (PosetNerve.{u} Square ⟶ C)
  suspensionUniversal (n t : ℤ) : isSuspensionSquare (suspension n t)
  suspensionSource (n t : ℤ) : vertexAt (suspension n t) (0, 0) = shifted n t
  suspensionTarget (n t : ℤ) : vertexAt (suspension n t) (1, 1) = shifted n (t + 1)
  connecting (n t : ℤ) : C.Edge (shifted (n + 1) t) (shifted n (t + 1))
  boundary (n : ℤ) :
    ∃ R : PosetNerve.{u} Rectangle ⟶ C,
      nerveOrderMap (columns 0 1 (by decide)) ≫ R =
        nerveOrderMap (gapSquare (n - 1) n (n + 1) (by omega) (by omega)) ≫ F ∧
      isPushoutSquare (nerveOrderMap (columns 1 2 (by decide)) ≫ R) ∧
      nerveOrderMap (columns 0 2 (by decide)) ≫ R = suspension n 0 ∧
      (edgeAt R (p := (1, 1)) (q := (1, 2)) (by decide)).edge = (connecting n 0).edge
  suspendConnecting (n t : ℤ) :
    ∃ Q : PosetNerve.{u} (Square × Fin 2) ⟶ C,
      nerveOrderMap (cubeFace 0) ≫ Q = suspension (n + 1) t ∧
      nerveOrderMap (cubeFace 1) ≫ Q = suspension n (t + 1) ∧
      (edgeAt Q (p := ((0, 0), 0)) (q := ((0, 0), 1)) (by decide)).edge =
        (connecting n t).edge ∧
      (edgeAt Q (p := ((1, 1), 0)) (q := ((1, 1), 1)) (by decide)).edge =
        (connecting n (t + 1)).edge

def differential {C : SSet.{u}} {F : PosetNerve.{u} Intervals ⟶ C}
    (L : LurieConstruction F) (n : ℤ) :
    C.Edge (L.shifted (n + 1) (-(n + 1))) (L.shifted n (-n)) :=
  (L.connecting n (-(n + 1))).ofEq rfl (congrArg (L.shifted n) (by omega))

/--
Arash Karimi, Complexes out of Gap objects.
https://mathoverflow.net/questions/508048

For a stable infinity-category and a Gap object on the integers, the chain
complex constructed in Higher Algebra, Remark 1.2.2.3 is realized by a
filtered object. Its vertices are the given terms, and the homotopy classes
of its consecutive arrows are the given differentials.

The displayed diagram in the question gives the order on the indexing
category, with an arrow from degree n+1 to degree n. The formula for C_n
uses the integer shift -n, implemented by successive suspension squares
with zero off-diagonal vertices. The reference to Lurie's definition
specifies the pointwise ordered interval poset and the pushout diagram
defining the unshifted boundary. In that diagram the first row is
F(n-1,n), F(n-1,n+1), 0 and the second row is
F(n,n), F(n,n+1), F(n-1,n)[1]. Its bottom right horizontal arrow is the
boundary, and cubes between suspension squares specify its shifts in
both directions. The word image in the question is expressed by equality
of the terms and equality of the consecutive arrows in the homotopy
category. The chain complex specified by the question is supplied through
its defining construction in Lurie's remark. The suspension squares
and connecting edges record choices in that construction for the given F.

The nerves model the indexing categories, and the infinity-category is a
quasicategory. The cone conditions express the boundary lifting tests
for initiality and terminality in the categories of cocones and cones.
Stability uses the pointed, bicartesian square characterization of Higher
Algebra, Proposition 1.1.3.4, with finite colimits and limits presented
by a zero object, pushouts, and pullbacks.
https://www.math.ias.edu/~lurie/papers/HA.pdf

Ariotta, Corollary 3.4, is the consecutive-arrow extension cited in the question.
https://arxiv.org/abs/2109.01017

Controls. Checked the four vertices and monotonicity of the Gap squares
for triples (-1,0,1), (-1,-1,1), (-1,1,1), and (0,0,0). Checked the
source and target shifts at n = -1, 0, 1, and compared the cone boundary
test with the union of the base joined with the simplex and the cone
joined with its boundary in dimensions 0 and 1.
-/
theorem main : ∀ (C : SSet.{u}) [SSet.Quasicategory C], isStable C →
    ∀ (F : PosetNerve.{u} Intervals ⟶ C), isGap F → ∀ (L : LurieConstruction F),
    ∃ D : PosetNerve.{u} ℤᵒᵈ ⟶ C,
      ∃ h : ∀ n : ℤ, vertexAt D (OrderDual.toDual n) = L.shifted n (-n),
        ∀ n : ℤ,
          homClass ((edgeAt D (p := OrderDual.toDual (n + 1)) (q := OrderDual.toDual n)
            (show n ≤ n + 1 by omega)).ofEq (h (n + 1)) (h n)) =
          homClass (differential L n) := by
  sorry

end OMA.S_mo_508048
