import Mathlib

/-!
# Compositions in globular abelian groups

Simon Henry, *Regular polygraphs and the Simpson conjecture*, Proposition 4.1.3.
https://arxiv.org/abs/1807.02627

The endomorphisms indexed by false and true are the source and target.
The unique strict composition on matching pairs is addition minus the common
boundary. Additive maps commuting with the boundaries preserve composition.
-/

namespace OMA.S_arxiv_1807_02627

structure Globular (A : Type*) [AddCommGroup A] where
  boundary : Bool → ℕ → A →+ A
  below : ∀ ε δ {i j}, i < j → ∀ x, boundary ε i (boundary δ j x) = boundary ε i x
  above : ∀ ε δ {i j}, j ≤ i → ∀ x, boundary ε i (boundary δ j x) = boundary δ j x
  finiteDim : ∀ x, ∃ i, boundary true i x = x

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

def Matching (G : Globular A) (i : ℕ) (x y : A) : Prop :=
  G.boundary true i x = G.boundary false i y

abbrev Composition (G : Globular A) := ∀ i, {p : A × A // Matching G i p.1 p.2} → A

def Composes (G : Globular A) (c : Composition G) (i : ℕ) (x y z : A) : Prop :=
  ∃ h : Matching G i x y, c i ⟨(x, y), h⟩ = z

structure Strict (G : Globular A) (c : Composition G) : Prop where
  leftUnit : ∀ i x, Composes G c i (G.boundary false i x) x x
  rightUnit : ∀ i x, Composes G c i x (G.boundary true i x) x
  source : ∀ i x y z, Composes G c i x y z → G.boundary false i z = G.boundary false i x
  target : ∀ i x y z, Composes G c i x y z → G.boundary true i z = G.boundary true i y
  higher : ∀ ε i j x y z, i < j → Composes G c i x y z →
    Composes G c i (G.boundary ε j x) (G.boundary ε j y) (G.boundary ε j z)
  assoc : ∀ i x y z u v, Composes G c i y z u → Composes G c i x u v →
    ∃ w, Composes G c i x y w ∧ Composes G c i w z v
  interchange : ∀ i j x y z w a b d, i < j →
    Composes G c j x y a → Composes G c j z w b → Composes G c i a b d →
    ∃ p q, Composes G c i x z p ∧ Composes G c i y w q ∧ Composes G c j p q d
  add : ∀ i x y z x' y' z', Composes G c i x y z → Composes G c i x' y' z' →
    Composes G c i (x + x') (y + y') (z + z')

theorem main : ∀ (G : Globular A) (H : Globular B),
    (∃! c : Composition G, Strict G c) ∧
    (∀ c : Composition G, Strict G c → ∀ i p, c i p = p.1.1 + p.1.2 - G.boundary true i p.1.1) ∧
    (∀ c d, Strict G c → Strict H d → ∀ f : A →+ B,
      (∀ ε i x, f (G.boundary ε i x) = H.boundary ε i (f x)) →
      ∀ i x y z, Composes G c i x y z → Composes H d i (f x) (f y) (f z)) := by
  sorry

end OMA.S_arxiv_1807_02627
