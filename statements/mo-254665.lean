import Mathlib

/-!
# Extension of Tits' theorem on groups with a BN-pair of rank ≥ 3

Sebastien Palcoux asks whether every finite simple group with a subgroup
whose overgroup interval is Boolean of rank at least three is of Lie type.
https://mathoverflow.net/questions/254665

The question describes the Boolean lattice as the subset lattice of a set
of size n. Accordingly, the interval from H through the whole group is
order-isomorphic to the subsets of `Fin n` ordered by inclusion. Simplicity
has its usual group-theoretic meaning, which includes cyclic groups of
prime order. Their subgroup lattices have rank one.

For the question's phrase «of Lie type», we use the classical and
exceptional order formulas tabulated by Dixon and Mortimer (Table A.1)
and Craven, Oliver and Semeraro (Table 9.2), respectively.
https://link.springer.com/book/10.1007/978-1-4612-0731-3
https://doi.org/10.1016/j.aim.2017.10.001

Palcoux includes the Tits group among the simple groups of Lie type in
his related question, where he singles it out as the exception to having
a BN-pair. https://mathoverflow.net/questions/245090

The Artin–Tits simple order theorem makes this an equivalent test on finite simple
groups. The two kinds of equal-order pairs of nonisomorphic simple
groups, PSL₄(2) with PSL₃(4) and odd-field Bₙ with Cₙ, both consist
entirely of groups of Lie type. The small simple derived groups of types
B₂(2), G₂(2) and ²G₂(3) occur as A₁(9), ²A₂ with unitary parameter 3,
and A₁(8), respectively. The parameter q in each unitary formula is the
square root of the size of its field.
https://arxiv.org/abs/math/0409452
https://doi.org/10.1112/plms/s3-60.1.89

Lean accepted the four orders 20160, 126000, 1451520 and 3265920 from
the groups listed in the question and the Tits group order 17971200,
using the corresponding ATLAS orders as controls.
https://brauer.maths.qmul.ac.uk/Atlas/alt/A8/
https://brauer.maths.qmul.ac.uk/Atlas/clas/U35/
https://brauer.maths.qmul.ac.uk/Atlas/clas/S62/
https://brauer.maths.qmul.ac.uk/Atlas/v3/clas/U43/
https://brauer.maths.qmul.ac.uk/Atlas/exc/TF42/

The author points to counterexamples from chains of regular partitions
in alternating groups, constructed in Section 8 of the cited paper. For
the alternating group on 81 points, a Python orbit computation on ordered
pairs found exactly the chain of invariant partitions with block sizes
1, 3, 9, 27 and 81 for the chain stabilizer. An arithmetic search bounded
by the prime valuations of the alternating orders found Lie-type matches
in degrees 5, 6 and 8 and none in degrees 7, 24 and 81.
https://arxiv.org/abs/1911.04516
-/

namespace OMA.S_mo_254665

open scoped BigOperators

/-- The factors q^i - 1, or q^i - (-1)^i in the unitary formulas. -/
def degreeFactor (q i : ℕ) (twisted : Bool) : ℕ :=
  if twisted && decide (i % 2 = 1) then q ^ i + 1 else q ^ i - 1

/-- Simple group orders at field parameter q. Each equality multiplies the
order by the center factor before comparing it with the numerator. -/
def lieTypeOrderAt (q order : ℕ) : Prop :=
  -- A_(m-1) and twisted A_(m-1)
  (∃ m : ℕ, 2 ≤ m ∧ (3 ≤ m ∨ 4 ≤ q) ∧
    order * Nat.gcd m (q - 1) =
      q ^ (m * (m - 1) / 2) * ∏ i ∈ Finset.Icc 2 m, degreeFactor q i false) ∨
  (∃ m : ℕ, 3 ≤ m ∧ (4 ≤ m ∨ 3 ≤ q) ∧
    order * Nat.gcd m (q + 1) =
      q ^ (m * (m - 1) / 2) * ∏ i ∈ Finset.Icc 2 m, degreeFactor q i true) ∨
  -- B_n and C_n have the same order
  (∃ n : ℕ, 2 ≤ n ∧ (3 ≤ n ∨ 3 ≤ q) ∧
    order * Nat.gcd 2 (q - 1) =
      q ^ (n ^ 2) * ∏ i ∈ Finset.Icc 1 n, (q ^ (2 * i) - 1)) ∨
  -- D_n and twisted D_n
  (∃ n : ℕ, 4 ≤ n ∧
    order * Nat.gcd 4 (q ^ n - 1) =
      q ^ (n * (n - 1)) * (q ^ n - 1) * ∏ i ∈ Finset.Icc 1 (n - 1), (q ^ (2 * i) - 1)) ∨
  (∃ n : ℕ, 4 ≤ n ∧
    order * Nat.gcd 4 (q ^ n + 1) =
      q ^ (n * (n - 1)) * (q ^ n + 1) * ∏ i ∈ Finset.Icc 1 (n - 1), (q ^ (2 * i) - 1)) ∨
  -- E₆, twisted E₆, E₇ and E₈
  (order * Nat.gcd 3 (q - 1) =
    q ^ 36 * ∏ i ∈ ({2, 5, 6, 8, 9, 12} : Finset ℕ), degreeFactor q i false) ∨
  (order * Nat.gcd 3 (q + 1) =
    q ^ 36 * ∏ i ∈ ({2, 5, 6, 8, 9, 12} : Finset ℕ), degreeFactor q i true) ∨
  (order * Nat.gcd 2 (q - 1) =
    q ^ 63 * ∏ i ∈ ({2, 6, 8, 10, 12, 14, 18} : Finset ℕ), degreeFactor q i false) ∨
  (order =
    q ^ 120 * ∏ i ∈ ({2, 8, 12, 14, 18, 20, 24, 30} : Finset ℕ), degreeFactor q i false) ∨
  -- F₄, G₂ and triality D₄
  order = q ^ 24 * (q ^ 2 - 1) * (q ^ 6 - 1) * (q ^ 8 - 1) * (q ^ 12 - 1) ∨
  (3 ≤ q ∧ order = q ^ 6 * (q ^ 2 - 1) * (q ^ 6 - 1)) ∨
  order = q ^ 12 * (q ^ 8 + q ^ 4 + 1) * (q ^ 6 - 1) * (q ^ 2 - 1) ∨
  -- Suzuki and Ree families
  (∃ k : ℕ, 1 ≤ k ∧ q = 2 ^ (2 * k + 1) ∧
    (order = q ^ 2 * (q ^ 2 + 1) * (q - 1) ∨
     order = q ^ 12 * (q ^ 6 + 1) * (q ^ 4 - 1) * (q ^ 3 + 1) * (q - 1))) ∨
  (∃ k : ℕ, 1 ≤ k ∧ q = 3 ^ (2 * k + 1) ∧
    order = q ^ 3 * (q ^ 3 + 1) * (q - 1))

/-- Orders of the finite simple groups of Lie type, with the Tits group. -/
def isLieTypeOrder (order : ℕ) : Prop :=
  order = 17971200 ∨
    ∃ p a : ℕ, p.Prime ∧ 1 ≤ a ∧ lieTypeOrderAt (p ^ a) order

/-- Palcoux's proposed extension of Tits' theorem. -/
theorem main :
    ∀ (G : Type*) [Group G] [Finite G] [IsSimpleGroup G] (H : Subgroup G) (n : ℕ),
      3 ≤ n → Nonempty (Set.Icc H (⊤ : Subgroup G) ≃o Set (Fin n)) →
        isLieTypeOrder (Nat.card G) := by
  sorry

end OMA.S_mo_254665
