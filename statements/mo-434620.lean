import Mathlib

namespace OMA.S_mo_434620

/-- A commutative square of types
```
W --g--> V
|        |
f        q
v        v
U --p--> X
```
is a pushout square if it satisfies the universal property of a pushout. -/
def IsPushoutSquare {W U V X : Type}
    (f : W → U) (g : W → V) (p : U → X) (q : V → X) : Prop :=
  (∀ w : W, p (f w) = q (g w)) ∧
  (∀ (Z : Type) (hU : U → Z) (hV : V → Z),
    (∀ w : W, hU (f w) = hV (g w)) →
    ∃! h : X → Z, (∀ u : U, h (p u) = hU u) ∧ (∀ v : V, h (q v) = hV v))

/-- The equivalence relation on `Option B` collapsing the image of `i : A → B`
to the basepoint `none`, forming the cofiber `B / i(A)`. -/
def cofiberRel {A B : Type} (i : A → B) : Option B → Option B → Prop
  | none, none => True
  | none, some b => ∃ a : A, i a = b
  | some b, none => ∃ a : A, i a = b
  | some b₁, some b₂ => b₁ = b₂ ∨ (∃ a₁ : A, i a₁ = b₁) ∧ (∃ a₂ : A, i a₂ = b₂)

/-- The cofiber `B / i(A)` of a map `i : A → B`, as a quotient of `Option B`. -/
def Cofiber {A B : Type} (i : A → B) : Type :=
  Quot (cofiberRel i)

/-- The basepoint of the cofiber `B / i(A)`. -/
def cofiberBase {A B : Type} (i : A → B) : Cofiber i :=
  Quot.mk (cofiberRel i) none

/-- The canonical inclusion `B → B / i(A)`. -/
def cofiberIn {A B : Type} (i : A → B) (b : B) : Cofiber i :=
  Quot.mk (cofiberRel i) (some b)

/-- Voevodsky's Corollary 2.20(a) for pushout squares: if a square `(f, g, p, q)` is a
pushout square, then `q` induces a basepoint-preserving bijection between the cofibers
`V / g(W)` and `X / p(U)`. -/
theorem main :
    ∀ {W U V X : Type} (f : W → U) (g : W → V) (p : U → X) (q : V → X),
      IsPushoutSquare f g p q →
      ∃ (Φ : Cofiber g → Cofiber p) (Ψ : Cofiber p → Cofiber g),
        Φ (cofiberBase g) = cofiberBase p ∧
        Ψ (cofiberBase p) = cofiberBase g ∧
        (∀ v : V, Φ (cofiberIn g v) = cofiberIn p (q v)) ∧
        (∀ x : Cofiber g, Ψ (Φ x) = x) ∧
        (∀ y : Cofiber p, Φ (Ψ y) = y) := by
  sorry

end OMA.S_mo_434620
