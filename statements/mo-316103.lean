import Mathlib

/-!
# MathOverflow 316103: disjoint-variable small integer roots

Source: https://mathoverflow.net/questions/316103

We interpret recovery as explicitly finding all small integer roots, as in
the small-integer-root bounds of Jochemsz and May (DOI 10.1007/11935230_18).
The two uniqueness conditions make the root set a bijection between the
two boxes. In equal boxes the number of candidate tuples is the square of
the number of roots. Consequently, along any family with this condition,
full enumeration has polynomial cost in the input bit size exactly when
its output size is polynomially bounded. Exhaustive search tests each
candidate with a fixed number of integer arithmetic operations. In the
equal-radius case, polynomial-time explicit enumeration is therefore
equivalent to a polynomial bound on the radius in the input bit size.
Any nonzero univariate eliminant vanishing on all roots must also have
degree at least the number of integers in the corresponding interval.
The formal statement uses integer radii. For positive real radii, the
boxed integer sets are unchanged by taking ceilings.

Neither proposed bound gives such a guarantee. In fact, for arbitrarily
large fixed height exponents there are equal-box instances with all six
monomials, a unit coefficient, scaled height of bit length linear in m,
and more roots than any fixed polynomial in m. The equations for the two
proposed bounds use integer powers after clearing denominators.
The highest-degree part of each example cannot factor into linear forms
over the rationals, which also rules out any factorization of its quadratic.
-/

namespace OMA.S_mo_316103

/-- The coefficients of one bilinear block, in the order x, xy, y. -/
structure Block where
  linearX : ℤ
  mixed : ℤ
  linearY : ℤ

def Block.eval (b : Block) (x y : ℤ) : ℤ :=
  b.linearX * x + b.mixed * x * y + b.linearY * y

/-- The largest absolute coefficient after scaling the two variables. -/
def Block.height (b : Block) (X Y : ℕ) : ℕ :=
  max (b.linearX.natAbs * X) (max (b.mixed.natAbs * X * Y) (b.linearY.natAbs * Y))

def Height (a b : Block) (X Y U V : ℕ) : ℕ :=
  max (a.height X Y) (b.height U V)

abbrev Interval (X : ℕ) := {x : ℤ // |x| < (X : ℤ)}
abbrev Box (X Y : ℕ) := Interval X × Interval Y

def IsRoot {X Y U V : ℕ} (a b : Block) (p : Box X Y) (q : Box U V) : Prop :=
  a.eval p.1.val p.2.val + b.eval q.1.val q.2.val = 0

abbrev Roots (a b : Block) (X Y U V : ℕ) :=
  {r : Box X Y × Box U V // IsRoot a b r.1 r.2}

def TwoWay (a b : Block) (X Y U V : ℕ) : Prop :=
  (∀ p : Box X Y, ∃! q : Box U V, IsRoot a b p q) ∧
  (∀ q : Box U V, ∃! p : Box X Y, IsRoot a b p q)

def FullSupport (b : Block) : Prop :=
  b.linearX ≠ 0 ∧ b.mixed ≠ 0 ∧ b.linearY ≠ 0

/-- Any product of two affine linear factors would split the quadratic part. -/
def NoQuadraticSplit (a b : Block) : Prop :=
  ¬ ∃ u v : Fin 4 → ℚ, ∀ x : Fin 4 → ℚ,
    (a.mixed : ℚ) * x 0 * x 1 + (b.mixed : ℚ) * x 2 * x 3 =
      (∑ i, u i * x i) * (∑ i, v i * x i)

/-- A lower degree bound for a polynomial vanishing on the projection
of the entire root set to one coordinate. -/
def EliminantBound {X : ℕ} {R : Type} (coordinate : R → Interval X) : Prop :=
  ∀ P : Polynomial ℚ, P ≠ 0 → (∀ r, P.eval ((coordinate r).val : ℚ) = 0) →
    2 * X - 1 ≤ P.natDegree

theorem main :
    (∀ (a b : Block) (X Y U V : ℕ), TwoWay a b X Y U V →
      Nat.card (Roots a b X Y U V) = (2 * X - 1) * (2 * Y - 1) ∧
      Nat.card (Roots a b X Y U V) = (2 * U - 1) * (2 * V - 1) ∧
      Nat.card (Box X Y × Box U V) = Nat.card (Roots a b X Y U V) ^ 2) ∧
    (∀ (a b : Block) (X Y U V : ℕ), 0 < X → 0 < Y → 0 < U → 0 < V →
      TwoWay a b X Y U V →
      EliminantBound (fun r : Roots a b X Y U V => r.val.1.1) ∧
      EliminantBound (fun r : Roots a b X Y U V => r.val.1.2) ∧
      EliminantBound (fun r : Roots a b X Y U V => r.val.2.1) ∧
      EliminantBound (fun r : Roots a b X Y U V => r.val.2.2)) ∧
    (∀ k C d : ℕ, ∃ m : ℕ, 0 < m ∧ ∃ a b : Block,
      let X : ℕ := 2 ^ m
      let W := Height a b X X X X
      FullSupport a ∧ FullSupport b ∧ a.linearX = 1 ∧ NoQuadraticSplit a b ∧
      TwoWay a b X X X X ∧
      W = 2 ^ (3 + m * (k + 9)) ∧ X ^ k < W ∧ X ^ 8 < W ∧
      max (X ^ 4) (X ^ 4) < W ∧ max (X ^ 4) (X ^ 2) ^ 3 < W ^ 2 ∧
      C * (m + 1) ^ d < Nat.card (Roots a b X X X X)) := by
  sorry

end OMA.S_mo_316103
