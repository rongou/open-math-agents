import Mathlib

/-!
# Does every Tarski plane embed into a 3-dimensional Tarski space?

Source: https://mathoverflow.net/questions/438323 (Taras Banakh, CC BY-SA 4.0).
Credit: @jeremyfo

The source: "By a Tarski space I understand a mathematical structure `(X, B, ≡)` consisting of
set `X`, a betweenness relation `B ⊆ X³` and a congruence relation `≡ ⊆ X² × X²` satisfying all
Tarski's axioms except for the Euclid Axiom, the Axiom of Continuity, and the Dimension
Axioms. In other words, Tarski spaces should satisfy seven Tarski's axioms: (1) Reflexivity of
Congruence, (2) Identity of Congruence, (3) Transitivity Congruence, (4) Identity of
Betweenness, (5) Five Segments, (6) Segment Construction, (7) Inner Pasch Axiom. [...]

Question. Does every Tarski plane embed into a 3-dimensional Tarski space?"

`main` states the positive answer.

Reading choices, where the source leaves something implicit:
* The seven axioms are taken in the form of Schwabhäuser, Szmielew and Tarski, the book the
  source refers to; `Cong a b c d` stands for `ab ≡ cd`.
* A Tarski plane is a Tarski space that satisfies the lower and upper dimension axioms for
  dimension two: there are three non-collinear points, and any three points equidistant from
  two distinct points are collinear.
* A 3-dimensional Tarski space is a Tarski space that satisfies the analogous axioms for
  dimension three: there are three non-collinear points equidistant from two distinct points,
  and any three points equidistant from three distinct points are collinear.
* An embedding is an injective map that preserves and reflects betweenness and congruence.
* The 3-dimensional space is sought in the same universe as the plane (if an embedding
  exists, the downward Löwenheim–Skolem theorem gives one into a space of the cardinality of
  the plane, or countable).

Status (not part of the statement): no answer was posted. In an edit the author notes that
Tarski planes are exactly the Hilbert planes, classified by Pejas (1961), and that the
classification implies a positive answer for the planes satisfying the circle-circle (or,
equivalently, line-circle) intersection property; the general case is left open there.
-/

namespace OMA.S_mo_438323

/-- A Tarski space: a betweenness relation `B` and a congruence relation `Cong`
(`Cong a b c d` for `ab ≡ cd`) satisfying the seven axioms listed in the source. -/
structure IsTarskiSpace {X : Type*} (B : X → X → X → Prop) (Cong : X → X → X → X → Prop) :
    Prop where
  /-- Reflexivity of congruence. -/
  cong_pseudo_refl : ∀ a b, Cong a b b a
  /-- Identity of congruence. -/
  cong_identity : ∀ a b c, Cong a b c c → a = b
  /-- Transitivity of congruence. -/
  cong_inner_trans : ∀ a b p q r s, Cong a b p q → Cong a b r s → Cong p q r s
  /-- Identity of betweenness. -/
  between_identity : ∀ a b, B a b a → a = b
  /-- The five-segment axiom. -/
  five_segment : ∀ a b c d a' b' c' d', a ≠ b → B a b c → B a' b' c' →
    Cong a b a' b' → Cong b c b' c' → Cong a d a' d' → Cong b d b' d' → Cong c d c' d'
  /-- Segment construction. -/
  segment_construction : ∀ q a b c, ∃ x, B q a x ∧ Cong a x b c
  /-- The inner Pasch axiom. -/
  inner_pasch : ∀ a b c p q, B a p c → B b q c → ∃ x, B p x b ∧ B q x a

/-- The points `a`, `b`, `c` are collinear. -/
def Col {X : Type*} (B : X → X → X → Prop) (a b c : X) : Prop :=
  B a b c ∨ B b c a ∨ B c a b

/-- A Tarski plane: a Tarski space of dimension two. -/
structure IsTarskiPlane {X : Type*} (B : X → X → X → Prop) (Cong : X → X → X → X → Prop) :
    Prop extends IsTarskiSpace B Cong where
  /-- Lower dimension axiom: there are three non-collinear points. -/
  lower_dim : ∃ a b c, ¬ Col B a b c
  /-- Upper dimension axiom: three points equidistant from two distinct points are
  collinear. -/
  upper_dim : ∀ a b c p q, p ≠ q → Cong a p a q → Cong b p b q → Cong c p c q → Col B a b c

/-- A 3-dimensional Tarski space. -/
structure IsTarskiSpace3 {X : Type*} (B : X → X → X → Prop) (Cong : X → X → X → X → Prop) :
    Prop extends IsTarskiSpace B Cong where
  /-- Lower dimension axiom: there are three non-collinear points equidistant from two
  distinct points. -/
  lower_dim : ∃ a b c p q, p ≠ q ∧ Cong a p a q ∧ Cong b p b q ∧ Cong c p c q ∧ ¬ Col B a b c
  /-- Upper dimension axiom: three points equidistant from three distinct points are
  collinear. -/
  upper_dim : ∀ a b c p q r, p ≠ q → p ≠ r → q ≠ r →
    Cong a p a q → Cong a p a r → Cong b p b q → Cong b p b r → Cong c p c q → Cong c p c r →
    Col B a b c

universe u

theorem main :
    ∀ (X : Type u) (B : X → X → X → Prop) (Cong : X → X → X → X → Prop),
      IsTarskiPlane B Cong →
      ∃ (Y : Type u) (B' : Y → Y → Y → Prop) (Cong' : Y → Y → Y → Y → Prop) (f : X → Y),
        IsTarskiSpace3 B' Cong' ∧ Function.Injective f ∧
        (∀ x y z, B x y z ↔ B' (f x) (f y) (f z)) ∧
        (∀ a b c d, Cong a b c d ↔ Cong' (f a) (f b) (f c) (f d)) := by
  sorry

end OMA.S_mo_438323
