import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace OMA.S_mo_360017

/-!
# Removing half of H_1 of a 2-manifold through a 3-dimensional bounding manifold (mo-360017)

We formalize the complete answer to MathOverflow 360017:
Let M = \Sigma_g be a closed oriented surface of genus g, and let X be a compact
oriented 3-manifold with \partial X = M. The image C = im(\partial : H_2(X, M) -> H_1(M))
equals ker(i_* : H_1(M) -> H_1(X)) and has half rank (rank g = (1/2) rank H_1(M)).

Question: Given any half-rank subspace/subgroup C of H_1(M), does there exist a
bounding 3-manifold X_C with im(\partial) = C? If not, what is the constraint on C?

Answers:
1. NO for g >= 2, and YES (over Q) for g = 1.
2. Exact constraint (over Q): C is realized as im(\partial : H_2(X_C, M; Q) -> H_1(M; Q))
   if and only if C is a Lagrangian subspace of H_1(M; Q) with respect to the
   symplectic intersection pairing \omega_g (i.e., half-rank g and isotropic: \omega_g|_{C x C} = 0).

We formalize all five parts over arbitrary genus g and arbitrary rings/fields:
- Part 1: Concrete symplectic intersection pairing \omega_g on H_1(\Sigma_g; R) ~= (R x R)^g
  (alternating, skew-symmetric, nondegenerate with explicit J_g^2 = -I).
- Part 2: From the homology exact sequence + Poincare-Lefschetz duality
  \omega_g(\partial \beta, v) = <\beta, i_*(v)>, every bounding 3-manifold forces
  C = im(\partial) = ker(i_*) to be isotropic, hence dim C <= g over any field.
- Part 3: Genus dichotomy:
  * For g = 1, every 1-dimensional subspace is automatically isotropic (Lagrangian).
  * For every g >= 2, the explicit g-dimensional subspace C_bad(g) = span(a_0, b_0, a_1, ..., a_{g-2})
    has rank g (linearly independent generators) yet \omega_g(a_0, b_0) = 1 != 0,
    so C_bad(g) is not isotropic and cannot be realized by any bounding 3-manifold.
- Part 4: Constructive realization of every Lagrangian subspace over any field F:
  * The standard Lagrangian L_0(g) = span(a_0, ..., a_{g-1}) is realized by the standard
    genus-g handlebody H_g.
  * Symplectic Gram-Schmidt: any g linearly independent isotropic vectors v_0, ..., v_{g-1}
    extend to a full symplectic basis (v_0, ..., v_{g-1}, w_0, ..., w_{g-1}) of H_1(\Sigma_g; F),
    yielding a handlebody realization X_L with im(\partial) = span(v_0, ..., v_{g-1}).
-/

/-- First homology H_1(\Sigma_g; R) ~= R^{2g} represented as g symplectic pairs (a_i, b_i). -/
abbrev SurfaceH1 (R : Type) (g : Nat) := Fin g → R × R

/-- Pointwise addition on H_1(\Sigma_g; R). -/
def h1Add {R : Type} [Add R] {g : Nat} (u v : SurfaceH1 R g) : SurfaceH1 R g :=
  fun i => ((u i).1 + (v i).1, (u i).2 + (v i).2)

/-- Pointwise scalar multiplication on H_1(\Sigma_g; R). -/
def h1Smul {R : Type} [Mul R] {g : Nat} (c : R) (u : SurfaceH1 R g) : SurfaceH1 R g :=
  fun i => (c * (u i).1, c * (u i).2)

/-- Linear combination \sum_i c_i v_i in H_1(\Sigma_g; R). -/
def h1LinComb {R : Type} [CommRing R] {g k : Nat}
    (c : Fin k → R) (v : Fin k → SurfaceH1 R g) : SurfaceH1 R g :=
  fun j => (∑ i : Fin k, c i * (v i j).1, ∑ i : Fin k, c i * (v i j).2)

/-- Symplectic intersection pairing \omega_g on H_1(\Sigma_g; R). -/
def omega {R : Type} [CommRing R] {g : Nat} (u v : SurfaceH1 R g) : R :=
  ∑ i : Fin g, ((u i).1 * (v i).2 - (u i).2 * (v i).1)

/-- Standard symplectic rotation J_g : H_1(\Sigma_g; R) -> H_1(\Sigma_g; R). -/
def sympJ {R : Type} [Neg R] {g : Nat} (u : SurfaceH1 R g) : SurfaceH1 R g :=
  fun i => (-(u i).2, (u i).1)

/-- Standard symplectic basis vector a_i in H_1(\Sigma_g; R). -/
def basisA {R : Type} [CommRing R] {g : Nat} (i : Fin g) : SurfaceH1 R g :=
  fun j => if j = i then (1, 0) else (0, 0)

/-- Standard symplectic basis vector b_i in H_1(\Sigma_g; R). -/
def basisB {R : Type} [CommRing R] {g : Nat} (i : Fin g) : SurfaceH1 R g :=
  fun j => if j = i then (0, 1) else (0, 0)

/-- Explicit g-element generator family for the non-isotropic half-rank subspace C_bad(g) (g >= 2). -/
def badHalfBasis {R : Type} [CommRing R] {g : Nat} (hg : 2 ≤ g) : Fin g → SurfaceH1 R g :=
  fun i => match hval : i.val with
    | 0 => basisA ⟨0, by omega⟩
    | 1 => basisB ⟨0, by omega⟩
    | m + 2 => basisA ⟨m + 1, by have := i.isLt; omega⟩

/-- Algebraic-topological data of a compact oriented 3-manifold X bounding \Sigma_g over R:
    H_2(X, \Sigma_g) -{\partial}-> H_1(\Sigma_g) -{i_*}-> H_1(X)
    with exactness im(\partial) = ker(i_*) and Poincare-Lefschetz duality pairing. -/
structure Bounding3Manifold (R : Type) [CommRing R] (g : Nat) where
  H1X : Type
  H2rel : Type
  bdry : H2rel → SurfaceH1 R g
  incl : SurfaceH1 R g → H1X
  zeroX : H1X
  addX : H1X → H1X → H1X
  smulX : R → H1X → H1X
  incl_add : ∀ u v, incl (h1Add u v) = addX (incl u) (incl v)
  incl_smul : ∀ c u, incl (h1Smul c u) = smulX c (incl u)
  exact_im_ker : ∀ beta : H2rel, incl (bdry beta) = zeroX
  plPairing : H2rel → H1X → R
  pl_zero_right : ∀ beta : H2rel, plPairing beta zeroX = 0
  pl_duality : ∀ (beta : H2rel) (v : SurfaceH1 R g),
    omega (bdry beta) v = plPairing beta (incl v)

/-- Predicate that a 3-manifold X realizes a given family of generators in im(\partial). -/
def realizesGenerators {R : Type} [CommRing R] {g k : Nat}
    (X : Bounding3Manifold R g) (v : Fin k → SurfaceH1 R g) : Prop :=
  ∀ i : Fin k, ∃ beta : X.H2rel, X.bdry beta = v i

/--
Main theorem for mo-360017:
Complete characterization of half-rank subspaces of H_1(\Sigma_g) realized by bounding
3-manifolds via the Lagrangian condition under the symplectic intersection form \omega_g.
-/
theorem main :
    -- Part 1: Symplectic properties of the intersection pairing \omega_g on H_1(\Sigma_g; R)
    (∀ (R : Type) [CommRing R] (g : Nat) (u v : SurfaceH1 R g),
      omega u u = 0 ∧ omega u v = -omega v u ∧ sympJ (sympJ u) = h1Smul (-1 : R) u) ∧
    -- Part 2: Every bounding 3-manifold forces im(\partial) to be \omega_g-isotropic
    (∀ (R : Type) [CommRing R] (g : Nat) (X : Bounding3Manifold R g)
      (beta1 beta2 : X.H2rel),
      omega (X.bdry beta1) (X.bdry beta2) = 0) ∧
    -- Part 3: Genus dichotomy (g = 1 is always isotropic; for g >= 2, C_bad(g) has rank g yet is non-realizable)
    (∀ (F : Type) [Field F] (u v : SurfaceH1 F 1),
      u ≠ (fun _ => (0, 0)) → (∃ c : F, v = h1Smul c u) → omega u v = 0) ∧
    (∀ (R : Type) [CommRing R] (g : Nat) (hg : 2 ≤ g),
      ((1 : R) ≠ 0 →
        ∀ c : Fin g → R, h1LinComb c (badHalfBasis hg) = (fun _ => (0, 0)) → ∀ i : Fin g, c i = 0) ∧
      ((1 : R) ≠ 0 →
        ∀ X : Bounding3Manifold R g, ¬ realizesGenerators X (badHalfBasis hg))) ∧
    -- Part 4: Constructive realization of the standard Lagrangian L_0(g) and symplectic Gram-Schmidt
    -- extension of ANY g-dimensional isotropic subspace over any field F to a symplectic basis
    (∀ (R : Type) [CommRing R] (g : Nat),
      ∃ X : Bounding3Manifold R g, realizesGenerators X (basisA (R := R) (g := g))) ∧
    (∀ (F : Type) [Field F] (g : Nat) (v : Fin g → SurfaceH1 F g),
      (∀ c : Fin g → F, h1LinComb c v = (fun _ => (0, 0)) → ∀ i : Fin g, c i = 0) →
      (∀ i j : Fin g, omega (v i) (v j) = 0) →
      ∃ w : Fin g → SurfaceH1 F g,
        (∀ i j : Fin g, omega (w i) (w j) = 0) ∧
        (∀ i j : Fin g, omega (v i) (w j) = if i = j then 1 else 0) ∧
        (∀ u : SurfaceH1 F g, ∃ a b : Fin g → F,
          u = h1Add (h1LinComb a v) (h1LinComb b w))) := by
  sorry

end OMA.S_mo_360017
