import Mathlib.Logic.IsEmpty.Basic

/-!
# Dual of Axiomatic Cohesion for Polynomial Functors over Sets (MO 427297)

We formalize the category `Poly` of polynomial functors over `Set` (`Type`),
its Yoneda identification with the full subcategory of endofunctors on `Type`
given by sums of representables, the adjoint quadruple
`lin ⊣ ev1 ⊣ constPoly ⊣ ev0` (`A y ⊣ ev₁ ⊣ A ⊣ ev₀`), and the underlying
dual axiomatic cohesion (co-cohesion) geometry:
1. Full faithfulness of both embeddings `lin` and `constPoly`;
2. Exactness of `ev0` (finite coproducts) and `ev1` (finite products and coproducts);
3. Dual Nullstellensatz (`ev0 (lin A) ≃ PEmpty`, i.e., terminal in `Set^op`)
   and the canonical inclusion `ev0 P ↪ ev1 P`;
4. The induced adjoint triple of idempotent modalities `L ⊣ R ⊣ S` on `Poly`
   (`P(1)y ⊣ P(1) ⊣ P(0)`), the exact geometric characterization of their
   modal objects (linear and constant polynomials), and the canonical
   constant / non-constant coproduct decomposition `P ≅ P(0) + P_{>0}`.
-/

namespace OMA.S_mo_427297

/-! ### Polynomial Functors, Lenses, and Natural Transformations -/

structure Poly where
  Pos : Type
  Dir : Pos → Type

def eval (P : Poly) (X : Type) : Type :=
  Σ i : P.Pos, P.Dir i → X

def evalMap (P : Poly) {X Y : Type} (f : X → Y) : eval P X → eval P Y :=
  fun ⟨i, g⟩ => ⟨i, fun d => f (g d)⟩

structure PolyNatTrans (P Q : Poly) where
  app : ∀ X : Type, eval P X → eval Q X
  naturality : ∀ {X Y : Type} (f : X → Y) (x : eval P X),
    app Y (evalMap P f x) = evalMap Q f (app X x)

structure PolyHom (P Q : Poly) where
  onPos : P.Pos → Q.Pos
  onDir : ∀ i : P.Pos, Q.Dir (onPos i) → P.Dir i

def polyId (P : Poly) : PolyHom P P :=
  ⟨fun i => i, fun _ d => d⟩

def polyComp {P Q R : Poly} (g : PolyHom Q R) (f : PolyHom P Q) : PolyHom P R :=
  ⟨fun i => g.onPos (f.onPos i), fun i d => f.onDir i (g.onDir (f.onPos i) d)⟩

structure PolyIso (P Q : Poly) where
  toHom : PolyHom P Q
  invHom : PolyHom Q P
  inv_to : polyComp invHom toHom = polyId P
  to_inv : polyComp toHom invHom = polyId Q

def polyHomToNat {P Q : Poly} (f : PolyHom P Q) : PolyNatTrans P Q where
  app _ x := ⟨f.onPos x.1, fun d => x.2 (f.onDir x.1 d)⟩
  naturality _ _ := rfl

def natToPolyHom {P Q : Poly} (α : PolyNatTrans P Q) : PolyHom P Q where
  onPos i := (α.app (P.Dir i) ⟨i, fun d => d⟩).1
  onDir i d := (α.app (P.Dir i) ⟨i, fun d => d⟩).2 d

/-! ### Coproducts and Products in `Poly` -/

def zeroPoly : Poly :=
  ⟨PEmpty, PEmpty.elim⟩

def sumPoly (P Q : Poly) : Poly :=
  ⟨P.Pos ⊕ Q.Pos, Sum.elim P.Dir Q.Dir⟩

def prodPoly (P Q : Poly) : Poly :=
  ⟨P.Pos × Q.Pos, fun p => P.Dir p.1 ⊕ Q.Dir p.2⟩

/-! ### The Four Functors of `Ay ⊣ ev₁ ⊣ A ⊣ ev₀` -/

def lin (A : Type) : Poly :=
  ⟨A, fun _ => PUnit⟩

def linMap {A B : Type} (f : A → B) : PolyHom (lin A) (lin B) :=
  ⟨f, fun _ _ => PUnit.unit⟩

def ev1 (P : Poly) : Type :=
  P.Pos

def ev1Map {P Q : Poly} (f : PolyHom P Q) : ev1 P → ev1 Q :=
  f.onPos

def constPoly (A : Type) : Poly :=
  ⟨A, fun _ => PEmpty⟩

def constPolyMap {A B : Type} (f : A → B) : PolyHom (constPoly A) (constPoly B) :=
  ⟨f, fun _ => PEmpty.elim⟩

def ev0 (P : Poly) : Type :=
  eval P PEmpty

def ev0Map {P Q : Poly} (f : PolyHom P Q) : ev0 P → ev0 Q :=
  (polyHomToNat f).app PEmpty

/-! ### The Three Adjunction Bijections -/

def adjLinEv1To {A : Type} {P : Poly} (f : PolyHom (lin A) P) : A → ev1 P :=
  f.onPos

def adjLinEv1Inv {A : Type} {P : Poly} (g : A → ev1 P) : PolyHom (lin A) P :=
  ⟨g, fun _ _ => PUnit.unit⟩

def adjEv1ConstTo {P : Poly} {A : Type} (f : PolyHom P (constPoly A)) : ev1 P → A :=
  f.onPos

def adjEv1ConstInv {P : Poly} {A : Type} (g : ev1 P → A) : PolyHom P (constPoly A) :=
  ⟨g, fun _ => PEmpty.elim⟩

def adjConstEv0To {A : Type} {P : Poly} (f : PolyHom (constPoly A) P) : A → ev0 P :=
  fun a => ⟨f.onPos a, f.onDir a⟩

def adjConstEv0Inv {A : Type} {P : Poly} (g : A → ev0 P) : PolyHom (constPoly A) P :=
  ⟨fun a => (g a).1, fun a d => (g a).2 d⟩

/-! ### Canonical Comparison and Induced Modalities `L ⊣ R ⊣ S` -/

def ev0ToEv1 (P : Poly) : ev0 P → ev1 P :=
  fun x => x.1

def modL (P : Poly) : Poly :=
  lin (ev1 P)

def modR (P : Poly) : Poly :=
  constPoly (ev1 P)

def modS (P : Poly) : Poly :=
  constPoly (ev0 P)

def nonConstPart (P : Poly) : Poly :=
  ⟨{ i : P.Pos // Nonempty (P.Dir i) }, fun i => P.Dir i.1⟩

/-! ### Main Theorem -/

theorem main :
    -- (1) Yoneda equivalence: PolyHom P Q ≃ PolyNatTrans P Q, and eval P PUnit ≃ ev1 P
    (∀ P Q : Poly,
      (∀ f : PolyHom P Q, natToPolyHom (polyHomToNat f) = f) ∧
      (∀ α : PolyNatTrans P Q, polyHomToNat (natToPolyHom α) = α)) ∧
    (∀ P : Poly,
      Function.Bijective (fun x : eval P PUnit => (x.1 : ev1 P))) ∧
    -- (2) The adjoint quadruple lin ⊣ ev1 ⊣ constPoly ⊣ ev0 with naturality
    (∀ (A : Type) (P : Poly),
      (∀ f : PolyHom (lin A) P, adjLinEv1Inv (adjLinEv1To f) = f) ∧
      (∀ g : A → ev1 P, adjLinEv1To (adjLinEv1Inv g) = g)) ∧
    (∀ {A B : Type} {P Q : Poly} (h : B → A) (k : PolyHom P Q) (f : PolyHom (lin A) P),
      adjLinEv1To (polyComp k (polyComp f (linMap h))) =
        fun b => ev1Map k (adjLinEv1To f (h b))) ∧
    (∀ (P : Poly) (A : Type),
      (∀ f : PolyHom P (constPoly A), adjEv1ConstInv (adjEv1ConstTo f) = f) ∧
      (∀ g : ev1 P → A, adjEv1ConstTo (adjEv1ConstInv g) = g)) ∧
    (∀ {P Q : Poly} {A B : Type} (k : PolyHom Q P) (h : A → B) (f : PolyHom P (constPoly A)),
      adjEv1ConstTo (polyComp (constPolyMap h) (polyComp f k)) =
        fun q => h (adjEv1ConstTo f (ev1Map k q))) ∧
    (∀ (A : Type) (P : Poly),
      (∀ f : PolyHom (constPoly A) P, adjConstEv0Inv (adjConstEv0To f) = f) ∧
      (∀ g : A → ev0 P, adjConstEv0To (adjConstEv0Inv g) = g)) ∧
    (∀ {A B : Type} {P Q : Poly} (h : B → A) (k : PolyHom P Q) (f : PolyHom (constPoly A) P),
      adjConstEv0To (polyComp k (polyComp f (constPolyMap h))) =
        fun b => ev0Map k (adjConstEv0To f (h b))) ∧
    -- (3) Full faithfulness of lin and constPoly
    (∀ A B : Type, Function.Bijective (linMap (A := A) (B := B))) ∧
    (∀ A B : Type, Function.Bijective (constPolyMap (A := A) (B := B))) ∧
    -- (4) Exactness (coproducts for ev0; coproducts and products for ev1)
    (IsEmpty (ev0 zeroPoly)) ∧
    (∀ P Q : Poly,
      ∃ (toSum : ev0 (sumPoly P Q) → ev0 P ⊕ ev0 Q) (fromSum : ev0 P ⊕ ev0 Q → ev0 (sumPoly P Q)),
        (∀ x, fromSum (toSum x) = x) ∧ (∀ y, toSum (fromSum y) = y)) ∧
    (IsEmpty (ev1 zeroPoly)) ∧
    (∀ P Q : Poly, ev1 (sumPoly P Q) = (ev1 P ⊕ ev1 Q) ∧ ev1 (prodPoly P Q) = (ev1 P × ev1 Q)) ∧
    -- (5) Dual Nullstellensatz & canonical monomorphism ev0 P ↪ ev1 P
    (∀ A : Type, IsEmpty (ev0 (lin A))) ∧
    (∀ A : Type,
      Function.Bijective (ev0ToEv1 (constPoly A)) ∧
      ev1 (constPoly A) = A ∧ ev1 (lin A) = A) ∧
    (∀ P : Poly, Function.Injective (ev0ToEv1 P)) ∧
    (∀ {P Q : Poly} (f : PolyHom P Q) (x : ev0 P),
      ev0ToEv1 Q (ev0Map f x) = ev1Map f (ev0ToEv1 P x)) ∧
    (∀ P : Poly, Function.Bijective (ev0ToEv1 P) ↔ ∀ i : P.Pos, IsEmpty (P.Dir i)) ∧
    -- (6) Induced adjoint triple of idempotent modalities L ⊣ R ⊣ S, modal fixed points,
    --     and canonical constant / non-constant decomposition P ≅ S(P) + P_{>0}
    (∀ P Q : Poly,
      ∃ (toLR : PolyHom (modL P) Q → PolyHom P (modR Q))
        (invLR : PolyHom P (modR Q) → PolyHom (modL P) Q),
        (∀ f, invLR (toLR f) = f) ∧ (∀ g, toLR (invLR g) = g)) ∧
    (∀ P Q : Poly,
      ∃ (toRS : PolyHom (modR P) Q → PolyHom P (modS Q))
        (invRS : PolyHom P (modS Q) → PolyHom (modR P) Q),
        (∀ f, invRS (toRS f) = f) ∧ (∀ g, toRS (invRS g) = g)) ∧
    (∀ P : Poly,
      Nonempty (PolyIso (modL (modL P)) (modL P)) ∧
      Nonempty (PolyIso (modR (modR P)) (modR P)) ∧
      Nonempty (PolyIso (modS (modS P)) (modS P))) ∧
    (∀ P : Poly,
      (Nonempty (PolyIso (modL P) P) ↔ ∀ i : P.Pos, ∃ d₀ : P.Dir i, ∀ d : P.Dir i, d = d₀) ∧
      (Nonempty (PolyIso P (modR P)) ↔ ∀ i : P.Pos, IsEmpty (P.Dir i)) ∧
      (Nonempty (PolyIso (modS P) P) ↔ ∀ i : P.Pos, IsEmpty (P.Dir i))) ∧
    (∀ P : Poly,
      Nonempty (PolyIso P (sumPoly (modS P) (nonConstPart P))) ∧
      IsEmpty (ev0 (nonConstPart P))) := by
  sorry

end OMA.S_mo_427297
