import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1

/-!
# Splitting off additional spider families S(1^a, 2^b, 3^c, 4^d)

Step H3 of reduction R3.H2.R1.H2.R1.H2.R1.H2.R1 is the inductive step for trees with a vertex
having three distinct neighbours that each have a further neighbour, restricted to trees that are
neither a spider S(1^a, 2^b, 3^c) nor a spider S(1^a, 2^b, 3^c, 4^d) with b odd and d = 2c - 1
or d = 2c + 1.

This reduction splits off three further infinite families of spiders S(1^a, 2^b, 3^c, 4^d) in the
same breadth-first numbering:
- H1: b even and positive with d + 1 = 2c or d = 2c + 1 (removing the parity restriction on b
  for d = 2c ± 1 via complement-and-append extension of a single length-2 leg from the b-1 odd
  center-0 labeling);
- H2: b = 0 with arbitrary c, d (all spiders S(1^a, 3^c, 4^d), via an 8-interval palindromic
  shell center-0 labeling when c + d is odd and a single length-3 or length-4 leg extension when
  c + d is even);
- H3: b odd with d = 2c, d = 2c + 2, or d + 3 = 2c (via single length-4 or length-3 leg
  extensions from the b odd, d = 2c ± 1 center-0 labelings, plus the degenerate c = d = 0 case);
- H4: the remaining inductive step for trees outside all of these families.
-/

namespace OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

open SimpleGraph

/-- A spider S(1^a, 2^b, 3^c, 4^d) with b even and positive and d + 1 = 2c or d = 2c + 1, given
by its breadth-first numbering, is graceful. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree →
    (∃ (a b c d : ℕ) (φ : V → ℕ), (Even b ∧ 0 < b ∧ (d + 1 = 2 * c ∨ d = 2 * c + 1)) ∧
      Function.Injective φ ∧
      (∀ v, φ v ≤ a + 2 * b + 3 * c + 4 * d) ∧ (∀ p ≤ a + 2 * b + 3 * c + 4 * d, ∃ v, φ v = p) ∧
      let E := fun x y : ℕ => (x = 0 ∧ 1 ≤ y ∧ y ≤ a + b + c + d) ∨
        (a < x ∧ x ≤ a + b + c + d ∧ y = x + b + c + d) ∨
        (a + 2 * b + c + d < x ∧ x ≤ a + 2 * b + 2 * c + 2 * d ∧ y = x + c + d) ∨
        (a + 2 * b + 3 * c + 2 * d < x ∧ x ≤ a + 2 * b + 3 * c + 3 * d ∧ y = x + d)
      ∀ u v, T.Adj u v ↔ E (φ u) (φ v) ∨ E (φ v) (φ u)) →
    let m := T.edgeFinset.card
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ m) ∧
      ∀ d ∈ Finset.Icc 1 m, ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d

/-- A spider S(1^a, 2^b, 3^c, 4^d) with b = 0, given by its breadth-first numbering, is graceful. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree →
    (∃ (a b c d : ℕ) (φ : V → ℕ), b = 0 ∧ Function.Injective φ ∧
      (∀ v, φ v ≤ a + 2 * b + 3 * c + 4 * d) ∧ (∀ p ≤ a + 2 * b + 3 * c + 4 * d, ∃ v, φ v = p) ∧
      let E := fun x y : ℕ => (x = 0 ∧ 1 ≤ y ∧ y ≤ a + b + c + d) ∨
        (a < x ∧ x ≤ a + b + c + d ∧ y = x + b + c + d) ∨
        (a + 2 * b + c + d < x ∧ x ≤ a + 2 * b + 2 * c + 2 * d ∧ y = x + c + d) ∨
        (a + 2 * b + 3 * c + 2 * d < x ∧ x ≤ a + 2 * b + 3 * c + 3 * d ∧ y = x + d)
      ∀ u v, T.Adj u v ↔ E (φ u) (φ v) ∨ E (φ v) (φ u)) →
    let m := T.edgeFinset.card
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ m) ∧
      ∀ d ∈ Finset.Icc 1 m, ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d

/-- A spider S(1^a, 2^b, 3^c, 4^d) with b odd and d = 2c, d = 2c + 2, or d + 3 = 2c, given by
its breadth-first numbering, is graceful. -/
def H3 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree →
    (∃ (a b c d : ℕ) (φ : V → ℕ), (Odd b ∧ (d = 2 * c ∨ d = 2 * c + 2 ∨ d + 3 = 2 * c)) ∧
      Function.Injective φ ∧
      (∀ v, φ v ≤ a + 2 * b + 3 * c + 4 * d) ∧ (∀ p ≤ a + 2 * b + 3 * c + 4 * d, ∃ v, φ v = p) ∧
      let E := fun x y : ℕ => (x = 0 ∧ 1 ≤ y ∧ y ≤ a + b + c + d) ∨
        (a < x ∧ x ≤ a + b + c + d ∧ y = x + b + c + d) ∨
        (a + 2 * b + c + d < x ∧ x ≤ a + 2 * b + 2 * c + 2 * d ∧ y = x + c + d) ∨
        (a + 2 * b + 3 * c + 2 * d < x ∧ x ≤ a + 2 * b + 3 * c + 3 * d ∧ y = x + d)
      ∀ u v, T.Adj u v ↔ E (φ u) (φ v) ∨ E (φ v) (φ u)) →
    let m := T.edgeFinset.card
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ m) ∧
      ∀ d ∈ Finset.Icc 1 m, ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d

/-- The remainder: a tree as in the parent step that is not any of the split-off spiders
S(1^a, 2^b, 3^c, 4^d) is graceful, provided every tree with fewer vertices is graceful. -/
def H4 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree →
    (∃ v a b c a' b' c' : V, T.Adj v a ∧ T.Adj v b ∧ T.Adj v c ∧
      T.Adj a a' ∧ T.Adj b b' ∧ T.Adj c c' ∧ a' ≠ v ∧ b' ≠ v ∧ c' ≠ v ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c) →
    ¬ (∃ (a b c : ℕ) (φ : V → ℕ), Function.Injective φ ∧
      (∀ v, φ v ≤ a + 2 * b + 3 * c) ∧ (∀ p ≤ a + 2 * b + 3 * c, ∃ v, φ v = p) ∧
      let E := fun x y : ℕ => (x = 0 ∧ 1 ≤ y ∧ y ≤ a + b + c) ∨
        (a < x ∧ x ≤ a + b + c ∧ y = x + b + c) ∨
        (a + 2 * b + c < x ∧ x ≤ a + 2 * b + 2 * c ∧ y = x + c)
      ∀ u v, T.Adj u v ↔ E (φ u) (φ v) ∨ E (φ v) (φ u)) →
    ¬ (∃ (a b c d : ℕ) (φ : V → ℕ),
      (b = 0 ∨ d + 1 = 2 * c ∨ d = 2 * c + 1 ∨
        (Odd b ∧ (d = 2 * c ∨ d = 2 * c + 2 ∨ d + 3 = 2 * c))) ∧
      Function.Injective φ ∧
      (∀ v, φ v ≤ a + 2 * b + 3 * c + 4 * d) ∧ (∀ p ≤ a + 2 * b + 3 * c + 4 * d, ∃ v, φ v = p) ∧
      let E := fun x y : ℕ => (x = 0 ∧ 1 ≤ y ∧ y ≤ a + b + c + d) ∨
        (a < x ∧ x ≤ a + b + c + d ∧ y = x + b + c + d) ∨
        (a + 2 * b + c + d < x ∧ x ≤ a + 2 * b + 2 * c + 2 * d ∧ y = x + c + d) ∨
        (a + 2 * b + 3 * c + 2 * d < x ∧ x ≤ a + 2 * b + 3 * c + 3 * d ∧ y = x + d)
      ∀ u v, T.Adj u v ↔ E (φ u) (φ v) ∨ E (φ v) (φ u)) →
    (∀ {W : Type} [Fintype W] [DecidableEq W] (S : SimpleGraph W) [DecidableRel S.Adj],
      S.IsTree → Fintype.card W < Fintype.card V →
      ∃ g : W → ℕ, Function.Injective g ∧ (∀ w, g w ≤ S.edgeFinset.card) ∧
        ∀ d ∈ Finset.Icc 1 S.edgeFinset.card, ∃ x y, S.Adj x y ∧ Nat.dist (g x) (g y) = d) →
    let m := T.edgeFinset.card
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ m) ∧
      ∀ d ∈ Finset.Icc 1 m, ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro h₁ h₂ h₃ h₄ V _ _ T _ hT hsp hnot3 hnot4 ih
  by_cases hc : ∃ (a b c d : ℕ) (φ : V → ℕ),
      (b = 0 ∨ d + 1 = 2 * c ∨ d = 2 * c + 1 ∨
        (Odd b ∧ (d = 2 * c ∨ d = 2 * c + 2 ∨ d + 3 = 2 * c))) ∧
      Function.Injective φ ∧
      (∀ v, φ v ≤ a + 2 * b + 3 * c + 4 * d) ∧ (∀ p ≤ a + 2 * b + 3 * c + 4 * d, ∃ v, φ v = p) ∧
      let E := fun x y : ℕ => (x = 0 ∧ 1 ≤ y ∧ y ≤ a + b + c + d) ∨
        (a < x ∧ x ≤ a + b + c + d ∧ y = x + b + c + d) ∨
        (a + 2 * b + c + d < x ∧ x ≤ a + 2 * b + 2 * c + 2 * d ∧ y = x + c + d) ∨
        (a + 2 * b + 3 * c + 2 * d < x ∧ x ≤ a + 2 * b + 3 * c + 3 * d ∧ y = x + d)
      ∀ u v, T.Adj u v ↔ E (φ u) (φ v) ∨ E (φ v) (φ u)
  · obtain ⟨a, b, c, d, φ, hcond, rest⟩ := hc
    rcases hcond with h0 | hd1 | hd2 | h3c
    · exact h₂ T hT ⟨a, b, c, d, φ, h0, rest⟩
    · rcases Nat.even_or_odd b with he | ho
      · rcases Nat.eq_zero_or_pos b with h0 | hb
        · exact h₂ T hT ⟨a, b, c, d, φ, h0, rest⟩
        · exact h₁ T hT ⟨a, b, c, d, φ, ⟨he, hb, Or.inl hd1⟩, rest⟩
      · exact absurd ⟨a, b, c, d, φ, ⟨ho, Or.inl hd1⟩, rest⟩ hnot4
    · rcases Nat.even_or_odd b with he | ho
      · rcases Nat.eq_zero_or_pos b with h0 | hb
        · exact h₂ T hT ⟨a, b, c, d, φ, h0, rest⟩
        · exact h₁ T hT ⟨a, b, c, d, φ, ⟨he, hb, Or.inr hd2⟩, rest⟩
      · exact absurd ⟨a, b, c, d, φ, ⟨ho, Or.inr hd2⟩, rest⟩ hnot4
    · exact h₃ T hT ⟨a, b, c, d, φ, h3c, rest⟩
  · exact h₄ T hT hsp hnot3 hc ih

end OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
