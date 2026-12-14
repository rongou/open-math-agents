import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Ring.Int.Defs

/-!
# Injectivity of the Abel Map Away from Singularity (MO 425995)

MathOverflow 425995 asks two questions about the Abel-Jacobi embedding:
  Question 1: Does a smooth projective curve C of genus g >= 1 embed into its Jacobian J(C)
    over a number field K?
    Answer: YES once C has a K-rational base point P_0 (or degree-1 K-divisor), via
    P |-> [P - P_0]; in general without a K-rational point, C embeds into the torsor Pic^1_C,
    not canonically into J(C), because C(Q) can be empty even for smooth curves of genus >= 1.
  Question 2: Identifying two distinct points P_1, P_2 on C to form a nodal curve X with node Q
    and generalized Jacobian 0 -> G_m -> J(X) -> J(C) -> 0 (modulus m = P_1 + P_2), does the
    smooth locus X \ {Q} = C \ {P_1, P_2} embed into J(X)?
    Answer: YES ALWAYS — even when g(C) = 0 (C = P^1), where the ordinary Jacobian J(C) is
    trivial, the generalized Abel-Jacobi map embeds P^1 \ {P_1, P_2} isomorphically onto
    G_m = J(X); and for g(C) >= 1, injectivity already lifts from J(C).

We formalize all four concrete pillars over arbitrary fields K and Z:
  1. General nodal rational curve P^1 / (u ~ v) (g = 0, u != v in K):
     - Explicit generalized Abel-Jacobi map nodalAbelMap u v : P^1 \ {u, v} -> G_m(K)
       (infty |-> 1, a |-> (a - u)/(a - v)) and explicit two-sided inverse nodalAbelInv u v;
     - Serre modulus equivalence: f(t) = c * (t - a)/(t - b) satisfies f(u) = f(v) iff a = b;
     - Unramified immersion: difference quotient (phi(t1) - phi(t2))/(t1 - t2) = (u - v)/((t1 - v)*(t2 - v)) != 0.
  2. Concrete nodal cubic curve X_nod : y^2 = x^2 * (x + 1) over any field K with 2 != 0:
     - Normalization nu(t) = (t^2 - 1, t * (t^2 - 1)) identifies t = 1 and t = -1 to the node (0, 0),
       and restricts to a rational isomorphism A^1 \ {1, -1} -> X_nod \ {(0, 0)};
     - Explicit generalized Abel-Jacobi isomorphism Phi : X_nod \ {(0, 0)} -> G_m(K) \ {1},
       (x, y) |-> (y - x) / (y + x), with inverse z |-> (4*z/(1-z)^2, 4*z*(1+z)/(1-z)^3).
  3. Genus g >= 1 lift through 0 -> G_m -> J(X) -> J(C) -> 0:
     Any generalized Abel-Jacobi lift commuting with the pullback projection J(X) -> J(C)
     inherits injectivity from the ordinary Abel-Jacobi map C \ {P_1, P_2} -> J(C).
  4. Number-field base-point obstruction (Question 1):
     The smooth genus-3 Fermat quartic x^4 + y^4 + z^4 = 0 in P^2 is smooth over every field K
     with 2 != 0 (Jacobian gradient vanishes only at (0, 0, 0)), yet has no nonzero integral
     (hence no Q-rational projective) points.
-/

namespace OMA.S_mo_425995

/-- Points of P^1(K) \ {u, v}: none represents infinity, some a represents affine a != u, v. -/
abbrev P1MinusTwo {K : Type} (u v : K) : Type :=
  Option {a : K // a ≠ u ∧ a ≠ v}

/-- Generalized Abel-Jacobi map P^1(K) \ {u, v} -> G_m(K) for modulus m = (u) + (v). -/
def nodalAbelMap {K : Type} [Field K] (u v : K) : P1MinusTwo u v → K
  | none => 1
  | some a => (a.1 - u) / (a.1 - v)

/-- Explicit rational inverse G_m(K) -> P^1(K) \ {u, v} (for z != 0). -/
def nodalAbelInvVal {K : Type} [Field K] (u v z : K) : K :=
  (z * v - u) / (z - 1)

/-- Concrete affine nodal cubic curve X_nod : y^2 = x^2 * (x + 1) over K. -/
def OnNodalCubic {K : Type} [Field K] (p : K × K) : Prop :=
  p.2 ^ 2 = p.1 ^ 2 * (p.1 + 1)

/-- Normalization morphism nu : A^1(K) -> X_nod(K), t |-> (t^2 - 1, t * (t^2 - 1)). -/
def nodalCubicNorm {K : Type} [Field K] (t : K) : K × K :=
  (t ^ 2 - 1, t * (t ^ 2 - 1))

/-- Explicit generalized Abel-Jacobi map X_nod \ {(0, 0)} -> G_m(K), (x, y) |-> (y - x)/(y + x). -/
def nodalCubicAbel {K : Type} [Field K] (p : K × K) : K :=
  (p.2 - p.1) / (p.2 + p.1)

/-- Explicit inverse G_m(K) \ {1} -> X_nod \ {(0, 0)}, z |-> (4*z/(1-z)^2, 4*z*(1+z)/(1-z)^3). -/
def nodalCubicAbelInv {K : Type} [Field K] (z : K) : K × K :=
  (4 * z / (1 - z) ^ 2, 4 * z * (1 + z) / (1 - z) ^ 3)

/-- Smooth Fermat quartic F(x, y, z) = x^4 + y^4 + z^4 = 0 in P^2 (genus 3). -/
def OnFermatQuartic {R : Type} [CommRing R] (x y z : R) : Prop :=
  x ^ 4 + y ^ 4 + z ^ 4 = 0

/-- Vanishing of the Jacobian gradient (4*x^3, 4*y^3, 4*z^3) of the Fermat quartic. -/
def FermatQuarticSing {R : Type} [CommRing R] (x y z : R) : Prop :=
  4 * x ^ 3 = 0 ∧ 4 * y ^ 3 = 0 ∧ 4 * z ^ 3 = 0

theorem main :
    -- Part 1: Generalized Abel-Jacobi isomorphism on P^1 \ {u, v} -> G_m(K) (g = 0)
    (∀ (K : Type) [Field K] (u v : K), u ≠ v →
      -- (1a) Target lands in G_m(K) = K^* and map is injective
      (∀ p : P1MinusTwo u v, nodalAbelMap u v p ≠ 0) ∧
      (∀ p q : P1MinusTwo u v, nodalAbelMap u v p = nodalAbelMap u v q → p = q) ∧
      -- (1b) Surjectivity onto G_m(K) via explicit rational inverse nodalAbelInvVal
      (∀ z : K, z ≠ 0 →
        (z = 1 → nodalAbelMap u v none = z) ∧
        (z ≠ 1 →
          nodalAbelInvVal u v z ≠ u ∧
          nodalAbelInvVal u v z ≠ v ∧
          (nodalAbelInvVal u v z - u) / (nodalAbelInvVal u v z - v) = z)) ∧
      -- (1c) Serre modulus equivalence: f(t) = c*(t-a)/(t-b) has f(u) = f(v) iff a = b
      (∀ (a b c : K), a ≠ u → a ≠ v → b ≠ u → b ≠ v → c ≠ 0 →
        (c * ((u - a) / (u - b)) = c * ((v - a) / (v - b)) ↔ a = b)) ∧
      -- (1d) Unramified immersion: difference quotient is (u - v)/((t1 - v)*(t2 - v)) != 0
      (∀ (t1 t2 : K), t1 ≠ v → t2 ≠ v → t1 ≠ t2 →
        ((t1 - u) / (t1 - v) - (t2 - u) / (t2 - v)) / (t1 - t2) =
          (u - v) / ((t1 - v) * (t2 - v)) ∧
        (u - v) / ((t1 - v) * (t2 - v)) ≠ 0)) ∧
    -- Part 2: Concrete nodal cubic X_nod : y^2 = x^2 * (x + 1) over any field K with 2 != 0
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 →
      -- (2a) Normalization lands on X_nod and collapses precisely t = 1, -1 to the node (0, 0)
      (∀ t : K, OnNodalCubic (nodalCubicNorm t)) ∧
      (∀ t : K, nodalCubicNorm t = (0, 0) ↔ t = 1 ∨ t = -1) ∧
      -- (2b) Away from the node, nu has explicit inverse (x, y) |-> y / x
      (∀ p : K × K, OnNodalCubic p → p ≠ (0, 0) →
        p.1 ≠ 0 ∧ nodalCubicNorm (p.2 / p.1) = p) ∧
      -- (2c) Explicit generalized Abel-Jacobi isomorphism X_nod \ {(0, 0)} <-> G_m(K) \ {1}
      (∀ p : K × K, OnNodalCubic p → p ≠ (0, 0) →
        p.2 + p.1 ≠ 0 ∧
        nodalCubicAbel p ≠ 0 ∧
        nodalCubicAbel p ≠ 1 ∧
        nodalCubicAbelInv (nodalCubicAbel p) = p) ∧
      (∀ z : K, z ≠ 0 → z ≠ 1 →
        OnNodalCubic (nodalCubicAbelInv z) ∧
        nodalCubicAbelInv z ≠ (0, 0) ∧
        nodalCubicAbel (nodalCubicAbelInv z) = z)) ∧
    -- Part 3: Genus g >= 1 lift through J(X) -> J(C)
    (∀ (S J Jtilde : Type) (alpha : S → J) (alphaTilde : S → Jtilde) (proj : Jtilde → J),
      (∀ s : S, proj (alphaTilde s) = alpha s) →
      (∀ s1 s2 : S, alpha s1 = alpha s2 → s1 = s2) →
      ∀ s1 s2 : S, alphaTilde s1 = alphaTilde s2 → s1 = s2) ∧
    -- Part 4: Number-field base-point obstruction (smooth genus-3 Fermat quartic)
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 →
      ∀ x y z : K, FermatQuarticSing x y z → x = 0 ∧ y = 0 ∧ z = 0) ∧
    (∀ x y z : Int, OnFermatQuartic x y z → x = 0 ∧ y = 0 ∧ z = 0) := by
  sorry

end OMA.S_mo_425995
