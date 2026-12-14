import Mathlib.Tactic.Ring

/-!
# MathOverflow 181472: Discriminant of smooth quartic del Pezzo surface in P^4

Source: https://mathoverflow.net/questions/181472
Title: discriminant of smooth quartic del Pezzo surface in P^4

Formalizes the exact equivalence between reducedness of the discriminant of a pencil of
quadrics in P^4 and smoothness of its base locus (a quartic del Pezzo surface), as explained
in the MathOverflow answer:
- In appropriate homogeneous coordinates on P^4(K) (over a field K with char K != 2), a
  pencil of quadrics is given by
      Q_0(x) = sum_{i=0}^4 x_i^2,   Q_1(x) = sum_{i=0}^4 lambda_i * x_i^2,
  with discriminant polynomial
      Delta_lambda(alpha, beta) = prod_{i=0}^4 (alpha + beta * lambda_i).
- The 2 x 5 Jacobian matrix J(x) of (Q_0, Q_1) at x in K^5 has entries
      (2 * x_i,  2 * lambda_i * x_i),
  so rank J(x) = 2 iff some 2 x 2 minor 4 * x_i * x_j * (lambda_j - lambda_i) is nonzero.
- We prove:
  1. The discriminant Delta_lambda has 5 distinct roots in P^1(K) (equivalently, is
     square-free / reduced with no repeated linear factor) iff lambda_0, ..., lambda_4 are
     pairwise distinct.
  2. Smoothness (=>): over any field K with 2 != 0, if lambda_0, ..., lambda_4 are pairwise
     distinct, then the base locus S = V(Q_0, Q_1) subseteq P^4(K) is smooth at every point
     x in S (every nonzero solution has Jacobian rank 2).
  3. Converse / Singularity (<=): over any field K with 2 != 0 containing a square root of -1
     (in particular K = C), if lambda_i = lambda_j for some i != j, then S = V(Q_0, Q_1) has
     an explicit singular point in P^4(K) where every 2 x 2 Jacobian minor vanishes; hence S
     is smooth iff Delta_lambda has 5 distinct roots in P^1(K) iff Delta_lambda is reduced.
  4. Concrete witnesses: for lambda = (0, 1, 2, 3, 4) over Q the pencil has 5 distinct
     discriminant roots and smooth base locus; for lambda = (0, 0, 1, 2, 3) over any field K
     with 2 != 0 and iota^2 = -1, the point (1, iota, 0, 0, 0) is a concrete singular point
     of V(Q_0, Q_1).
-/

namespace OMA.S_mo_181472

/-- A point in affine 5-space K^5 (homogeneous coordinates on P^4(K) when nonzero). -/
abbrev Vec5 (K : Type) : Type := Fin 5 -> K

/-- Nonzero vector in K^5, representing a point of projective space P^4(K). -/
def IsProjectivePoint {K : Type} [Field K] (x : Vec5 K) : Prop :=
  ∃ i : Fin 5, x i ≠ 0

/-- First quadric of the diagonal pencil: Q_0(x) = sum_{i=0}^4 x_i^2. -/
def quadric0 {K : Type} [Field K] (x : Vec5 K) : K :=
  x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4

/-- Second quadric of the diagonal pencil: Q_1(x) = sum_{i=0}^4 lambda_i * x_i^2. -/
def quadric1 {K : Type} [Field K] (lam : Vec5 K) (x : Vec5 K) : K :=
  lam 0 * (x 0 * x 0) + lam 1 * (x 1 * x 1) + lam 2 * (x 2 * x 2) +
  lam 3 * (x 3 * x 3) + lam 4 * (x 4 * x 4)

/-- Base locus S = V(Q_0, Q_1) subseteq P^4(K) of the pencil of quadrics. -/
def OnBaseLocus {K : Type} [Field K] (lam : Vec5 K) (x : Vec5 K) : Prop :=
  IsProjectivePoint x ∧ quadric0 x = 0 ∧ quadric1 lam x = 0

/-- The (i, j) 2 x 2 minor of the 2 x 5 Jacobian matrix of (Q_0, Q_1) at x:
    det [[2 * x_i, 2 * x_j], [2 * lam_i * x_i, 2 * lam_j * x_j]]. -/
def jacobianMinor {K : Type} [Field K] (lam : Vec5 K) (x : Vec5 K) (i j : Fin 5) : K :=
  (2 * x i) * (2 * lam j * x j) - (2 * x j) * (2 * lam i * x i)

/-- A point x on the base locus V(Q_0, Q_1) is smooth iff the 2 x 5 Jacobian matrix has
    full rank 2, i.e. at least one 2 x 2 minor is nonzero. -/
def IsSmoothAt {K : Type} [Field K] (lam : Vec5 K) (x : Vec5 K) : Prop :=
  ∃ i j : Fin 5, jacobianMinor lam x i j ≠ 0

/-- The base locus V(Q_0, Q_1) subseteq P^4(K) is a smooth quartic del Pezzo surface
    iff it is smooth at every point of the base locus. -/
def IsSmoothBaseLocus {K : Type} [Field K] (lam : Vec5 K) : Prop :=
  ∀ x : Vec5 K, OnBaseLocus lam x -> IsSmoothAt lam x

/-- Discriminant polynomial of the diagonal pencil alpha * Q_0 + beta * Q_1:
    Delta_lam(alpha, beta) = prod_{i=0}^4 (alpha + beta * lam_i). -/
def pencilDiscriminant {K : Type} [Field K] (lam : Vec5 K) (a b : K) : K :=
  (a + b * lam 0) * (a + b * lam 1) * (a + b * lam 2) * (a + b * lam 3) * (a + b * lam 4)

/-- The discriminant has 5 distinct roots in P^1(K): there exist 5 pairwise non-proportional
    nonzero pairs (a_k, b_k) in K^2 where pencilDiscriminant vanishes. -/
def HasFiveDistinctDiscRoots {K : Type} [Field K] (lam : Vec5 K) : Prop :=
  ∃ r : Fin 5 -> K × K,
    (∀ k : Fin 5, (r k).1 ≠ 0 ∨ (r k).2 ≠ 0) ∧
    (∀ k : Fin 5, pencilDiscriminant lam (r k).1 (r k).2 = 0) ∧
    (∀ i j : Fin 5, i ≠ j -> (r i).1 * (r j).2 - (r i).2 * (r j).1 ≠ 0)

/-- The 5 eigenvalues lam_0, ..., lam_4 are pairwise distinct (equivalently, the discriminant
    factorization prod_i (alpha + beta * lam_i) is square-free / reduced). -/
def PairwiseDistinct {K : Type} [Field K] (lam : Vec5 K) : Prop :=
  ∀ i j : Fin 5, i ≠ j -> lam i ≠ lam j

/-- Concrete smooth eigenvalue tuple (0, 1, 2, 3, 4) over Q. -/
def smoothLamQ : Vec5 Rat
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 4

/-- Concrete singular eigenvalue tuple (0, 0, 1, 2, 3) over any field K. -/
def singularLam (K : Type) [Field K] : Vec5 K
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 3

/-- Main theorem (MO 181472):
    (1) Over any field K, the pencil discriminant Delta_lam(alpha, beta) has 5 distinct
        roots in P^1(K) iff the 5 eigenvalues lam_0, ..., lam_4 are pairwise distinct.
    (2) Over any field K with 2 != 0, if Delta_lam has 5 distinct roots in P^1(K), then
        the base locus V(Q_0, Q_1) subseteq P^4(K) is smooth at every point.
    (3) Over any field K with 2 != 0 containing iota with iota^2 = -1 (in particular C),
        the base locus V(Q_0, Q_1) subseteq P^4(K) is smooth iff Delta_lam has 5 distinct
        roots in P^1(K) iff lam is pairwise distinct.
    (4) Concrete witnesses:
        - Over Q, smoothLamQ = (0, 1, 2, 3, 4) has 5 distinct discriminant roots and a
          smooth base locus V(Q_0, Q_1) subseteq P^4(Q).
        - Over any field K with 2 != 0 and iota^2 = -1, singularLam K = (0, 0, 1, 2, 3)
          has a concrete singular point on V(Q_0, Q_1) (so ¬ IsSmoothBaseLocus). -/
theorem main :
    (∀ (K : Type) [Field K] (lam : Vec5 K),
      HasFiveDistinctDiscRoots lam ↔ PairwiseDistinct lam) ∧
    (∀ (K : Type) [Field K] (lam : Vec5 K),
      (2 : K) ≠ 0 -> HasFiveDistinctDiscRoots lam -> IsSmoothBaseLocus lam) ∧
    (∀ (K : Type) [Field K] (lam : Vec5 K) (iota : K),
      (2 : K) ≠ 0 -> iota * iota = -1 ->
      (IsSmoothBaseLocus lam ↔ HasFiveDistinctDiscRoots lam) ∧
      (IsSmoothBaseLocus lam ↔ PairwiseDistinct lam)) ∧
    ((HasFiveDistinctDiscRoots smoothLamQ ∧ IsSmoothBaseLocus smoothLamQ) ∧
      (∀ (K : Type) [Field K] (iota : K),
        (2 : K) ≠ 0 -> iota * iota = -1 -> ¬ IsSmoothBaseLocus (singularLam K))) := by
  sorry

end OMA.S_mo_181472
