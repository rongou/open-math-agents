import Mathlib.Algebra.Ring.Int.Defs

/-!
# Blow-up Exceptional Divisor Intersections (MO 419825)

Let X be a smooth projective variety of dimension n >= 2, L a very ample line bundle on X,
and pi : X_tilde -> X the blow-up along a closed subvariety Z of codimension c >= 2
(dimension d = n - c <= n - 2) with exceptional divisor E.

Question (MathOverflow 419825):
  Is it true that (pi^* L)^(n - i) * E^i = 0 for all 1 <= i <= n - 1?

Answer:
  NO in general (whenever dim Z >= 1, i.e., 2 <= c <= n - 1), and YES if and only if
  dim Z = 0 (blowing up points, c = n).

We formalize four tightly coupled facets over concrete algebraic objects:
  1. Concrete blow-up incidence variety Bl_{P^d}(P^n) inside P^n x P^{c-1} over any
     CommRing R (defined by the 2 x 2 minors x_{d+1+j} * y_k = x_{d+1+k} * y_j), proving
     the exceptional divisor E = P^d x P^{c-1}, unique fiber (isomorphism) away from Z,
     and the geometric disjointness H^(d+1) * E = 0.
  2. Exact Chow-ring intersection numbers on Bl_{P^d}(P^n): uniqueness and closed formula
     blowupIntNum n d i from the three geometric Chow relations (H^n = 1, H^(d+1) * E = 0,
     (H - E)^c = 0) for all n >= 2 and 0 <= d <= n - 2.
  3. Complete dichotomy resolving MO 419825:
     - When d = 0 (point blow-up, c = n): H^(n-i) * E^i = 0 for all 1 <= i <= n - 1,
       and E^n = (-1)^(n - 1).
     - When 1 <= d <= n - 2 (positive-dimensional center, 2 <= c <= n - 1): H^(n-i) * E^i = 0
       for 1 <= i < c, while H^(n-i) * E^i = (-1)^(c-1) * binom (i - 1) (c - 1) != 0 for all
       c <= i <= n - 1; in particular H^(n-c) * E^c = (-1)^(c-1) != 0.
     - Explicit minimal counterexample Bl_{P^1}(P^3) (n = 3, d = 1, c = 2):
       H^3 = 1, H^2 * E = 0, H * E^2 = -1 != 0, E^3 = -2.
  4. Fulton Segre-class intersection formula for a general smooth center Z of codimension c
     and degree deg_L(Z) > 0: vanishing for 1 <= i < c, non-vanishing at i = c, exact
     inversion (1 + h)^c * (1 + h)^(-c) = 1 for the normal bundle O_{P^d}(1)^c, and exact
     agreement with blowupIntNum n d i.
-/

namespace OMA.S_mo_419825

/-- Standard binomial coefficient via Pascal's recurrence. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Alternating sign (-1)^k in Int. -/
def altSign (k : Nat) : Int :=
  if k % 2 = 0 then 1 else -1

/-- Concrete incidence variety Bl_{P^d}(P^n) in P^n x P^{n-d-1} over a commutative ring R.
    Here x : Fin (n + 1) -> R are homogeneous coordinates on P^n,
    Z = {x_{d+1} = ... = x_n = 0} is the linear subspace P^d of codimension c = n - d,
    and y : Fin (n - d) -> R are homogeneous coordinates on P^{c-1}. -/
def InLinearBlowup {R : Type} [CommRing R] (n d : Nat)
    (x : Fin (n + 1) → R) (y : Fin (n - d) → R) : Prop :=
  ∀ (j k : Fin (n - d)) (hj : d + 1 + j.1 < n + 1) (hk : d + 1 + k.1 < n + 1),
    x ⟨d + 1 + j.1, hj⟩ * y k = x ⟨d + 1 + k.1, hk⟩ * y j

/-- Center Z = P^d inside P^n, cut out by x_{d+1} = ... = x_n = 0. -/
def InLinearCenter {R : Type} [CommRing R] (n d : Nat) (x : Fin (n + 1) → R) : Prop :=
  ∀ (j : Fin (n - d)) (hj : d + 1 + j.1 < n + 1), x ⟨d + 1 + j.1, hj⟩ = 0

/-- The three geometric Chow-ring relations on degree-n intersection numbers
    deg i = (pi^* H)^(n - i) * E^i (0 <= i <= n) of Bl_{P^d}(P^n) (codimension c = n - d):
    (1) H^n = 1;
    (2) H^(d+1) * E = 0, so H^(n-i) * E^i = 0 for 1 <= i < n - d;
    (3) (H - E)^(n-d) = 0, so H^(d-m) * E^m * (H - E)^(n-d) = 0 for all 0 <= m <= d. -/
def SatisfiesBlowupChowRelations (n d : Nat) (deg : Nat → Int) : Prop :=
  deg 0 = 1 ∧
  (∀ i : Nat, 1 ≤ i → i < n - d → deg i = 0) ∧
  (∀ m : Nat, m ≤ d →
    (List.range (n - d + 1)).foldl
      (fun acc j => acc + altSign j * (binom (n - d) j : Int) * deg (m + j)) 0 = 0)

/-- Exact closed-form intersection number (pi^* H)^(n - i) * E^i on Bl_{P^d}(P^n). -/
def blowupIntNum (n d i : Nat) : Int :=
  if i = 0 then 1
  else if i < n - d then 0
  else altSign (n - d - 1) * (binom (i - 1) (n - d - 1) : Int)

/-- Fulton's Segre-class formula for (pi^* L)^(n - i) * E^i on a blow-up along a smooth
    codimension-c subvariety Z, given Segre pairings sigma k = int_Z (L|_Z)^(d - k) * s_k(N). -/
def fultonBlowupInt (c : Nat) (sigma : Nat → Int) (i : Nat) : Int :=
  if i < c then 0 else altSign (i - 1) * sigma (i - c)

/-- Segre-class pairings of N_{P^d / P^n} = O_{P^d}(1)^c: s_k(N) = (-1)^k * binom(c+k-1, k) * h^k. -/
def linearNormalSegre (c k : Nat) : Int :=
  altSign k * (binom (c + k - 1) k : Int)

theorem main :
    -- Part 1: Concrete incidence geometry of Bl_{P^d}(P^n) in P^n x P^{c-1}
    (∀ (R : Type) [CommRing R] (n d : Nat), d + 2 ≤ n →
      -- (1a) Exceptional divisor contains all of Z x P^{c-1}
      (∀ (x : Fin (n + 1) → R) (y : Fin (n - d) → R),
        InLinearCenter n d x → InLinearBlowup n d x y) ∧
      -- (1b) Geometric witness for H^(d+1) * E = 0: x_0 = ... = x_d = 0 meets Z only at x = 0
      (∀ (x : Fin (n + 1) → R),
        InLinearCenter n d x →
        (∀ (r : Fin (n + 1)), r.1 ≤ d → x r = 0) →
        ∀ r : Fin (n + 1), x r = 0) ∧
      -- (1c) Blow-up is an isomorphism away from Z: on any chart x_{d+1+j0} = 1,
      --      the fiber point y in P^{c-1} is uniquely determined up to scale by y k = y j0 * x_{d+1+k}
      (∀ (x : Fin (n + 1) → R) (y : Fin (n - d) → R) (j0 : Fin (n - d))
         (hj0 : d + 1 + j0.1 < n + 1),
        InLinearBlowup n d x y →
        x ⟨d + 1 + j0.1, hj0⟩ = 1 →
        ∀ (k : Fin (n - d)) (hk : d + 1 + k.1 < n + 1),
          y k = y j0 * x ⟨d + 1 + k.1, hk⟩)) ∧
    -- Part 2: Exact Chow-ring intersection numbers on Bl_{P^d}(P^n) (existence & uniqueness)
    (∀ (n d : Nat), 2 ≤ n → d + 2 ≤ n →
      SatisfiesBlowupChowRelations n d (blowupIntNum n d) ∧
      ∀ (deg : Nat → Int), SatisfiesBlowupChowRelations n d deg →
        ∀ i : Nat, i ≤ n → deg i = blowupIntNum n d i) ∧
    -- Part 3: Complete resolution of MO 419825
    -- (3a) Point blow-up (d = 0, c = n): vanishing holds for all 1 <= i <= n - 1, E^n = (-1)^(n-1)
    (∀ n : Nat, 2 ≤ n →
      (∀ i : Nat, 1 ≤ i → i ≤ n - 1 → blowupIntNum n 0 i = 0) ∧
      blowupIntNum n 0 n = altSign (n - 1)) ∧
    -- (3b) Positive-dimensional center (1 <= d <= n - 2): vanishes for 1 <= i < c,
    --      strictly nonzero for all c <= i <= n - 1, and equals (-1)^(c-1) at i = c
    (∀ (n d : Nat), 2 ≤ n → 1 ≤ d → d + 2 ≤ n →
      (∀ i : Nat, 1 ≤ i → i < n - d → blowupIntNum n d i = 0) ∧
      (∀ i : Nat, n - d ≤ i → i ≤ n - 1 → blowupIntNum n d i ≠ 0) ∧
      blowupIntNum n d (n - d) = altSign (n - d - 1)) ∧
    -- (3c) Explicit minimal counterexample Bl_{P^1}(P^3) (n = 3, d = 1, c = 2)
    (blowupIntNum 3 1 0 = 1 ∧
     blowupIntNum 3 1 1 = 0 ∧
     blowupIntNum 3 1 2 = -1 ∧
     blowupIntNum 3 1 3 = -2) ∧
    -- Part 4: Fulton Segre-class formula & (1 + h)^c * (1 + h)^(-c) = 1
    (∀ (c : Nat) (sigma : Nat → Int), 2 ≤ c →
      (∀ i : Nat, 1 ≤ i → i < c → fultonBlowupInt c sigma i = 0) ∧
      (sigma 0 ≠ 0 → fultonBlowupInt c sigma c ≠ 0)) ∧
    (∀ (n d i : Nat), 2 ≤ n → d + 2 ≤ n → 1 ≤ i → i ≤ n →
      fultonBlowupInt (n - d) (linearNormalSegre (n - d)) i = blowupIntNum n d i) ∧
    (∀ (c m : Nat), 1 ≤ c → 1 ≤ m →
      (List.range (m + 1)).foldl
        (fun acc j => acc + (binom c j : Int) * linearNormalSegre c (m - j)) 0 = 0) := by
  sorry

end OMA.S_mo_419825
