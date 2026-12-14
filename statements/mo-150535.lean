import Mathlib.Init

namespace OMA.S_mo_150535

/-!
# Order-Two Sequences and Waldhausen Completed Splitting Diagrams (MO 150535)

In Waldhausen's Algebraic K-theory of generalized free products, Part I, an
order-two sequence is a composable sequence of morphisms in a preadditive
(pointed) category such that every composition of two consecutive morphisms
is zero (cf. Mitchell, Theory of Categories, Sec. 15; Grandis, Sec. 1.2).
For a completed splitting diagram, the order-two condition kappa o iota = 0
and short exactness follow directly from the splitting identities.
-/

/-- A preadditive category with universe-0 objects and morphisms. -/
structure PreadditiveCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  zeroMor : ∀ X Y, Hom X Y
  addMor : ∀ {X Y}, Hom X Y → Hom X Y → Hom X Y
  negMor : ∀ {X Y}, Hom X Y → Hom X Y
  add_assoc : ∀ {X Y} (f g h : Hom X Y), addMor (addMor f g) h = addMor f (addMor g h)
  zero_add : ∀ {X Y} (f : Hom X Y), addMor (zeroMor X Y) f = f
  add_zero : ∀ {X Y} (f : Hom X Y), addMor f (zeroMor X Y) = f
  add_neg : ∀ {X Y} (f : Hom X Y), addMor f (negMor f) = zeroMor X Y
  add_comm : ∀ {X Y} (f g : Hom X Y), addMor f g = addMor g f
  comp_add : ∀ {X Y Z} (g : Hom Y Z) (f1 f2 : Hom X Y),
    comp g (addMor f1 f2) = addMor (comp g f1) (comp g f2)
  add_comp : ∀ {X Y Z} (g1 g2 : Hom Y Z) (f : Hom X Y),
    comp (addMor g1 g2) f = addMor (comp g1 f) (comp g2 f)
  comp_zero : ∀ {X Y Z} (g : Hom Y Z), comp g (zeroMor X Y) = zeroMor X Z
  zero_comp : ∀ {X Y Z} (f : Hom X Y), comp (zeroMor Y Z) f = zeroMor X Z

/-- A morphism f : X -> Y is a monomorphism. -/
def IsMono (C : PreadditiveCat) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∀ {W : C.Obj} (g1 g2 : C.Hom W X), C.comp f g1 = C.comp f g2 → g1 = g2

/-- A morphism f : X -> Y is an epimorphism. -/
def IsEpi (C : PreadditiveCat) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∀ {Z : C.Obj} (h1 h2 : C.Hom Y Z), C.comp h1 f = C.comp h2 f → h1 = h2

/-- Universal property of k : K -> X being a kernel of f : X -> Y. -/
def IsKernel (C : PreadditiveCat) {K X Y : C.Obj} (f : C.Hom X Y) (k : C.Hom K X) : Prop :=
  C.comp f k = C.zeroMor K Y ∧
  ∀ {W : C.Obj} (h : C.Hom W X), C.comp f h = C.zeroMor W Y →
    ∃ u : C.Hom W K, C.comp k u = h ∧ ∀ v : C.Hom W K, C.comp k v = h → v = u

/-- Universal property of q : Y -> Q being a cokernel of f : X -> Y. -/
def IsCokernel (C : PreadditiveCat) {X Y Q : C.Obj} (f : C.Hom X Y) (q : C.Hom Y Q) : Prop :=
  C.comp q f = C.zeroMor X Q ∧
  ∀ {Z : C.Obj} (h : C.Hom Y Z), C.comp h f = C.zeroMor X Z →
    ∃ u : C.Hom Q Z, C.comp u q = h ∧ ∀ v : C.Hom Q Z, C.comp v q = h → v = u

/-- An order-two sequence (A --iota--> B --kappa--> D): consecutive composition is zero. -/
def IsOrderTwo (C : PreadditiveCat) (A B D : C.Obj)
    (iota : C.Hom A B) (kappa : C.Hom B D) : Prop :=
  C.comp kappa iota = C.zeroMor A D

/-- Exactness at B of A --iota--> B --kappa--> D: order-two and every morphism
    annihilated by kappa factors through a kernel of kappa that is dominated by iota
    via an epimorphism (matching Mitchell Sec. 15 / Grandis Sec. 1.2). -/
def IsExactAt (C : PreadditiveCat) (A B D : C.Obj)
    (iota : C.Hom A B) (kappa : C.Hom B D) : Prop :=
  IsOrderTwo C A B D iota kappa ∧
  ∃ (K : C.Obj) (k : C.Hom K B) (e : C.Hom A K),
    IsKernel C kappa k ∧ IsEpi C e ∧ C.comp k e = iota

/-- A short exact sequence 0 -> A --iota--> B --kappa--> D -> 0:
    iota is mono, kappa is epi, iota is a kernel of kappa, and kappa is a cokernel of iota. -/
def IsShortExact (C : PreadditiveCat) (A B D : C.Obj)
    (iota : C.Hom A B) (kappa : C.Hom B D) : Prop :=
  IsMono C iota ∧ IsEpi C kappa ∧ IsKernel C kappa iota ∧ IsCokernel C iota kappa

/-- Waldhausen completed splitting diagram:
    A <--p-- B <--s-- D with A --iota--> B --kappa--> D satisfying
    p o iota = id_A, kappa o s = id_D, and iota o p + s o kappa = id_B. -/
def IsCompletedSplitting (C : PreadditiveCat) (A B D : C.Obj)
    (iota : C.Hom A B) (kappa : C.Hom B D)
    (p : C.Hom B A) (s : C.Hom D B) : Prop :=
  C.comp p iota = C.id A ∧
  C.comp kappa s = C.id D ∧
  C.addMor (C.comp iota p) (C.comp s kappa) = C.id B

/-- Main theorem:
    (1) General structural theory in every preadditive category C:
        - Every completed splitting diagram satisfies both order-two equations
          kappa o iota = 0 and p o s = 0.
        - Every completed splitting diagram is a short exact sequence.
        - Every short exact sequence is exact at B and is an order-two sequence.
    (2) Strict four-level separation inside a single non-trivial preadditive category C:
        - Witness 1: non-order-two sequence (kappa o iota != 0).
        - Witness 2: order-two sequence that is NOT exact at B.
        - Witness 3: short exact sequence that is NOT a completed splitting diagram.
        - Witness 4: genuine Waldhausen completed splitting diagram. -/
theorem main :
    (∀ (C : PreadditiveCat) (A B D : C.Obj)
        (iota : C.Hom A B) (kappa : C.Hom B D),
      (∀ (p : C.Hom B A) (s : C.Hom D B),
        IsCompletedSplitting C A B D iota kappa p s →
        IsOrderTwo C A B D iota kappa ∧ C.comp p s = C.zeroMor D A ∧
        IsShortExact C A B D iota kappa) ∧
      (IsShortExact C A B D iota kappa →
        IsExactAt C A B D iota kappa ∧ IsOrderTwo C A B D iota kappa) ∧
      (IsExactAt C A B D iota kappa → IsOrderTwo C A B D iota kappa)) ∧
    (∃ (C : PreadditiveCat),
      (∃ (A1 B1 D1 : C.Obj) (iota1 : C.Hom A1 B1) (kappa1 : C.Hom B1 D1),
        ¬ IsOrderTwo C A1 B1 D1 iota1 kappa1) ∧
      (∃ (A2 B2 D2 : C.Obj) (iota2 : C.Hom A2 B2) (kappa2 : C.Hom B2 D2),
        IsOrderTwo C A2 B2 D2 iota2 kappa2 ∧
        ¬ IsExactAt C A2 B2 D2 iota2 kappa2) ∧
      (∃ (A3 B3 D3 : C.Obj) (iota3 : C.Hom A3 B3) (kappa3 : C.Hom B3 D3),
        IsShortExact C A3 B3 D3 iota3 kappa3 ∧
        ¬ ∃ (p3 : C.Hom B3 A3) (s3 : C.Hom D3 B3),
          IsCompletedSplitting C A3 B3 D3 iota3 kappa3 p3 s3) ∧
      (∃ (A4 B4 D4 : C.Obj) (iota4 : C.Hom A4 B4) (kappa4 : C.Hom B4 D4)
          (p4 : C.Hom B4 A4) (s4 : C.Hom D4 B4),
        IsCompletedSplitting C A4 B4 D4 iota4 kappa4 p4 s4)) := by
  sorry

end OMA.S_mo_150535
