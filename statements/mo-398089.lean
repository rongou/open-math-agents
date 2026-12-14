/-
Copyright 2026 Open Math Agents.
Formalization of MathOverflow 398089:
Every internal equivalence relation in a category is an internal groupoid
(Borceux-Janelidze Section 7.1 axioms G1-G7), has subterminal hom-objects
with no nontrivial automorphisms, and is effective in Set (R ≅ X ×_{X/R} X),
while general internal groupoids such as B(Z/2Z) need not be equivalence relations.
Source: https://mathoverflow.net/questions/398089
-/

import Mathlib.Init

namespace OMA.S_mo_398089

/-- Concrete small category. -/
structure SmallCat where
  Obj : Type 1
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- Concrete category of types and functions (Set). -/
def setCat : SmallCat where
  Obj := Type
  Hom A B := A → B
  id _ x := x
  comp f g x := g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- Explicit pullback of a cospan f : A -> C <- B : g in a category C. -/
structure Pullback (C : SmallCat) {A B D : C.Obj}
    (f : C.Hom A D) (g : C.Hom B D) where
  P : C.Obj
  fst : C.Hom P A
  snd : C.Hom P B
  comm : C.comp fst f = C.comp snd g
  lift : ∀ {Z : C.Obj} (u : C.Hom Z A) (v : C.Hom Z B),
    C.comp u f = C.comp v g → C.Hom Z P
  lift_fst : ∀ {Z : C.Obj} (u : C.Hom Z A) (v : C.Hom Z B) (h : C.comp u f = C.comp v g),
    C.comp (lift u v h) fst = u
  lift_snd : ∀ {Z : C.Obj} (u : C.Hom Z A) (v : C.Hom Z B) (h : C.comp u f = C.comp v g),
    C.comp (lift u v h) snd = v
  lift_uniq : ∀ {Z : C.Obj} (u : C.Hom Z A) (v : C.Hom Z B) (h : C.comp u f = C.comp v g)
    (w : C.Hom Z P), C.comp w fst = u → C.comp w snd = v → w = lift u v h

/-- A pair of maps (d0, d1) : R -> X is jointly monic (i.e. (d0, d1) : R -> X x X is a mono). -/
def JointlyMonic {C : SmallCat} {R X : C.Obj} (d0 d1 : C.Hom R X) : Prop :=
  ∀ {Z : C.Obj} (u v : C.Hom Z R),
    C.comp u d0 = C.comp v d0 → C.comp u d1 = C.comp v d1 → u = v

/-- Internal equivalence relation in a category C (nLab / MO-398089 definition):
    maps d0, d1 : R -> X, n : X -> R, tau : R -> R, m : R x_X R -> R with (d0, d1)
    jointly monic and axioms (a) reflexivity, (b) symmetry, (c) transitivity. -/
structure InternalEquivRel (C : SmallCat) where
  X : C.Obj
  R : C.Obj
  d0 : C.Hom R X
  d1 : C.Hom R X
  n : C.Hom X R
  tau : C.Hom R R
  pb : Pullback C d1 d0
  m : C.Hom pb.P R
  mono : JointlyMonic d0 d1
  refl_d0 : C.comp n d0 = C.id X
  refl_d1 : C.comp n d1 = C.id X
  symm_d0 : C.comp tau d0 = d1
  symm_d1 : C.comp tau d1 = d0
  trans_d0 : C.comp m d0 = C.comp pb.fst d0
  trans_d1 : C.comp m d1 = C.comp pb.snd d1

/-- Internal groupoid in a category C (Borceux-Janelidze Section 7.1, axioms G1-G7):
    data (X, R, d0, d1, n, tau, R x_X R, m) satisfying source/target (G1-G3),
    left and right unit laws (G4), associativity (G5), inverse source/target (G6),
    and left and right inverse laws (G7). -/
structure InternalGroupoid (C : SmallCat) where
  X : C.Obj
  R : C.Obj
  d0 : C.Hom R X
  d1 : C.Hom R X
  n : C.Hom X R
  tau : C.Hom R R
  pb : Pullback C d1 d0
  m : C.Hom pb.P R
  g2_d0 : C.comp n d0 = C.id X
  g2_d1 : C.comp n d1 = C.id X
  g3_d0 : C.comp m d0 = C.comp pb.fst d0
  g3_d1 : C.comp m d1 = C.comp pb.snd d1
  g4_left : ∀ (h : C.comp (C.comp d0 n) d1 = C.comp (C.id R) d0),
    C.comp (pb.lift (C.comp d0 n) (C.id R) h) m = C.id R
  g4_right : ∀ (h : C.comp (C.id R) d1 = C.comp (C.comp d1 n) d0),
    C.comp (pb.lift (C.id R) (C.comp d1 n) h) m = C.id R
  g5_assoc : ∀ {Z : C.Obj} (u v w : C.Hom Z R)
    (huv : C.comp u d1 = C.comp v d0)
    (hvw : C.comp v d1 = C.comp w d0)
    (h_l : C.comp (C.comp (pb.lift u v huv) m) d1 = C.comp w d0)
    (h_r : C.comp u d1 = C.comp (C.comp (pb.lift v w hvw) m) d0),
    C.comp (pb.lift (C.comp (pb.lift u v huv) m) w h_l) m =
    C.comp (pb.lift u (C.comp (pb.lift v w hvw) m) h_r) m
  g6_d0 : C.comp tau d0 = d1
  g6_d1 : C.comp tau d1 = d0
  g7_right : ∀ (h : C.comp (C.id R) d1 = C.comp tau d0),
    C.comp (pb.lift (C.id R) tau h) m = C.comp d0 n
  g7_left : ∀ (h : C.comp tau d1 = C.comp (C.id R) d0),
    C.comp (pb.lift tau (C.id R) h) m = C.comp d1 n

/-- Quotient coequalizer X / R of an internal equivalence relation in Set. -/
def setQuotient (E : InternalEquivRel setCat) : Type :=
  Quot (fun a b : E.X => ∃ r : E.R, E.d0 r = a ∧ E.d1 r = b)

/-- Canonical coequalizer projection X -> X / R in Set. -/
def setQuotMk (E : InternalEquivRel setCat) (x : E.X) : setQuotient E :=
  Quot.mk _ x

/-- Kernel pair X x_{X/R} X of the coequalizer projection in Set. -/
def setKernelPair (E : InternalEquivRel setCat) : Type :=
  { p : E.X × E.X // setQuotMk E p.1 = setQuotMk E p.2 }

/-- Canonical comparison map R -> X x_{X/R} X in Set. -/
def setEffectiveMap (E : InternalEquivRel setCat) (r : E.R) : setKernelPair E :=
  ⟨(E.d0 r, E.d1 r), Quot.sound ⟨r, rfl, rfl⟩⟩

/-- Concrete internal equivalence relation in Set: parity (mod 2) on Fin 4. -/
def mod2EquivRel : InternalEquivRel setCat where
  X := Fin 4
  R := { p : Fin 4 × Fin 4 // p.1.val % 2 = p.2.val % 2 }
  d0 r := r.1.1
  d1 r := r.1.2
  n x := ⟨(x, x), rfl⟩
  tau r := ⟨(r.1.2, r.1.1), r.2.symm⟩
  pb :=
    { P := { q : { p : Fin 4 × Fin 4 // p.1.val % 2 = p.2.val % 2 } ×
                 { p : Fin 4 × Fin 4 // p.1.val % 2 = p.2.val % 2 } //
             q.1.1.2 = q.2.1.1 }
      fst q := q.1.1
      snd q := q.1.2
      comm := funext (fun q => q.2)
      lift u v h z := ⟨(u z, v z), congrFun h z⟩
      lift_fst _ _ _ := rfl
      lift_snd _ _ _ := rfl
      lift_uniq u v _ w h1 h2 := by
        funext z
        apply Subtype.ext
        cases h1
        cases h2
        rfl }
  m q := ⟨(q.1.1.1.1, q.1.2.1.2), by rw [q.1.1.2, q.2, q.1.2.2]⟩
  mono u v h0 h1 := by
    funext z
    apply Subtype.ext
    have h0z : (u z).1.1 = (v z).1.1 := congrFun h0 z
    have h1z : (u z).1.2 = (v z).1.2 := congrFun h1 z
    cases hu : (u z).1
    cases hv : (v z).1
    rw [hu, hv] at h0z h1z
    dsimp only at h0z h1z
    rw [h0z, h1z]
  refl_d0 := rfl
  refl_d1 := rfl
  symm_d0 := rfl
  symm_d1 := rfl
  trans_d0 := rfl
  trans_d1 := rfl

/-- Concrete internal groupoid in Set: B(Z/2Z) with X = Unit and R = Bool (xor).
    This is a valid internal groupoid whose (d0, d1) is NOT jointly monic. -/
def bz2InternalGroupoid : InternalGroupoid setCat where
  X := Unit
  R := Bool
  d0 _ := ()
  d1 _ := ()
  n _ := false
  tau b := b
  pb :=
    { P := Bool × Bool
      fst q := q.1
      snd q := q.2
      comm := rfl
      lift u v _ z := (u z, v z)
      lift_fst _ _ _ := rfl
      lift_snd _ _ _ := rfl
      lift_uniq _ _ _ w h1 h2 := by
        funext z
        cases h1
        cases h2
        rfl }
  m q := xor q.1 q.2
  g2_d0 := funext (fun x => by cases x; rfl)
  g2_d1 := funext (fun x => by cases x; rfl)
  g3_d0 := rfl
  g3_d1 := rfl
  g4_left _ := funext (fun b => by cases b <;> rfl)
  g4_right _ := funext (fun b => by cases b <;> rfl)
  g5_assoc u v w _ _ _ _ := funext (fun z => by
    show xor (xor (u z) (v z)) (w z) = xor (u z) (xor (v z) (w z))
    cases u z <;> cases v z <;> cases w z <;> rfl)
  g6_d0 := rfl
  g6_d1 := rfl
  g7_right _ := funext (fun b => by cases b <;> rfl)
  g7_left _ := funext (fun b => by cases b <;> rfl)

/-- Main theorem for MathOverflow 398089:
    1. Every internal equivalence relation E in any category C extends with the exact same
       underlying data (X, R, d0, d1, n, tau, pb, m) to an internal groupoid (G1-G7).
    2. Every internal equivalence relation has subterminal hom-objects: any two parallel
       morphisms Z -> R with the same source and target are equal, so all automorphisms
       are trivial (equal to n ∘ a).
    3. Every internal equivalence relation in Set is effective: the canonical map
       setEffectiveMap E : R -> X x_{X/R} X is a bijection.
    4. Concrete separation witnesses in Set: mod2EquivRel on Fin 4 is an internal
       equivalence relation (hence an internal groupoid with jointly monic (d0, d1)),
       whereas bz2InternalGroupoid is an internal groupoid whose (d0, d1) is NOT jointly
       monic (it has a nontrivial automorphism). -/
theorem main :
    (∀ (C : SmallCat) (E : InternalEquivRel C),
      ∃ G : InternalGroupoid C,
        G.X = E.X ∧ G.R = E.R ∧
        HEq G.d0 E.d0 ∧ HEq G.d1 E.d1 ∧
        HEq G.n E.n ∧ HEq G.tau E.tau ∧ HEq G.m E.m) ∧
    (∀ (C : SmallCat) (E : InternalEquivRel C) {Z : C.Obj} (a : C.Hom Z E.X)
       (u : C.Hom Z E.R),
      C.comp u E.d0 = a → C.comp u E.d1 = a → u = C.comp a E.n) ∧
    (∀ (E : InternalEquivRel setCat),
      (∀ r₁ r₂ : E.R, setEffectiveMap E r₁ = setEffectiveMap E r₂ → r₁ = r₂) ∧
      (∀ kp : setKernelPair E, ∃ r : E.R, setEffectiveMap E r = kp)) ∧
    (JointlyMonic mod2EquivRel.d0 mod2EquivRel.d1 ∧
     ¬ JointlyMonic bz2InternalGroupoid.d0 bz2InternalGroupoid.d1) := by
  sorry

end OMA.S_mo_398089
