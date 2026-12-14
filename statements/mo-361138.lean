import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace OMA.S_mo_361138

/-!
# Determining if a morphism is a blowup along a given subvariety (mo-361138)

We formalize the affirmative answer to MathOverflow 361138:
Let pi : X_tilde -> X be a projective birational morphism of smooth varieties which
is an isomorphism outside a smooth closed subvariety Y subset X of codimension
r = n + 1 >= 2, such that the exceptional locus E = pi^{-1}(Y)_red -> Y is a
P^{r-1}-bundle over Y. Then X_tilde is isomorphic over X to the blowup Bl_Y X.

The proof rests on five exact algebraic-geometric pillars formalized below over
arbitrary codimension r = n + 1 >= 2 and any commutative ring R:

1. Discrepancy and adjunction rigidity:
   For any smooth center Y of codimension r = n + 1, local vanishing orders
   k_i >= 1 of a regular system of parameters x_i = t^{k_i} h_i along E = {t = 0}
   force discrepancy a >= (sum_i k_i) - 1 >= r - 1. Combined with adjunction on a
   fiber F ~= P^{r-1}, K_F = (K_{X_tilde} + E)|_F = (a + 1) E|_F with
   deg(K_{P^{r-1}}) = -r and E|_F = O(-m) (m >= 1 by the Negativity Lemma), the
   equation (a + 1) m = r uniquely forces a = r - 1, m = 1, and k_i = 1 for all i.

2. Exact weighted Jacobian factorization:
   Over any CommRing R, the Jacobian matrix of (t^{k_0} h_0, ..., t^{k_n} h_n)
   with respect to (t, u_1, ..., u_n) satisfies the exact determinant identity
     det(weightedPullbackJac t k h dh_t dh_u)
       = t^{(sum_i k_i) - 1} * det(weightedReducedJac t k h dh_t dh_u).
   Thus minimal discrepancy a = r - 1 holds precisely when all k_i = 1 and the
   leading (t = 0) determinant det(leadingJac h dh_u) is a unit at every point of E,
   whereas any k_i >= 2 forces divisibility by t^r.

3. Scheme-theoretic invertibility I_Y O_{X_tilde} = O_{X_tilde}(-E):
   Whenever det(leadingJac h dh_u) is a unit in R, cofactor expansion along
   column 0 produces c_0, ..., c_n in R with sum_i c_i h_i = 1, so (h_0, ..., h_n)
   is the unit ideal and I_Y O_{X_tilde} = (t h_0, ..., t h_n) = (t) is invertible.

4. Exact blowup-factorization Jacobian identity (etaleness of g : X_tilde -> Bl_Y X):
   On the affine chart where h_0 is a unit (h_0 * h0_inv = 1), the induced morphism
   g : X_tilde -> Bl_Y X sending (t, u) to (t' = t h_0, w_i = h_i / h_0) has t = 0
   Jacobian blowupFactorJac satisfying the exact identity
     h_0^n * det(blowupFactorJac h h0_inv dw_t dh_u) = det(leadingJac h dh_u).
   Hence g is etale at every point of E if and only if det(leadingJac h dh_u) is a unit;
   being proper, birational, and etale over the smooth target Bl_Y X, g is an isomorphism.

5. Unique affine blowup chart lift:
   When t is a nonzerodivisor and h_0 * h0_inv = 1, the map x_i = t h_i lifts uniquely
   to the standard blowup chart (t', w_1, ..., w_n) with t' = t h_0 and t' w_i = t h_i.
-/

/-- Jacobian matrix of (t^{k_0} h_0, ..., t^{k_n} h_n) with respect to (t, u_1, ..., u_n). -/
def weightedPullbackJac {R : Type} [CommRing R] {n : Nat}
    (t : R) (k : Fin (n + 1) → Nat)
    (h dh_t : Fin (n + 1) → R) (dh_u : Fin (n + 1) → Fin n → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  fun i => Fin.cases
    ((k i : R) * t ^ (k i - 1) * h i + t ^ (k i) * dh_t i)
    (fun j => t ^ (k i) * dh_u i j)

/-- Reduced Jacobian matrix obtained after factoring out t^{(sum_i k_i) - 1}. -/
def weightedReducedJac {R : Type} [CommRing R] {n : Nat}
    (t : R) (k : Fin (n + 1) → Nat)
    (h dh_t : Fin (n + 1) → R) (dh_u : Fin (n + 1) → Fin n → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  fun i => Fin.cases
    ((k i : R) * h i + t * dh_t i)
    (fun j => dh_u i j)

/-- Leading t = 0 Jacobian matrix for minimal vanishing orders k_i = 1. -/
def leadingJac {R : Type} [CommRing R] {n : Nat}
    (h : Fin (n + 1) → R) (dh_u : Fin (n + 1) → Fin n → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  fun i => Fin.cases (h i) (fun j => dh_u i j)

/-- Jacobian matrix at t = 0 of the canonical factorization g : X_tilde -> Bl_Y X on the h_0-chart. -/
def blowupFactorJac {R : Type} [CommRing R] {n : Nat}
    (h : Fin (n + 1) → R) (h0_inv : R)
    (dw_t : Fin n → R) (dh_u : Fin (n + 1) → Fin n → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Fin.cases
    (Fin.cases (h 0) (fun _ => 0))
    (fun i => Fin.cases (dw_t i)
      (fun j => h0_inv ^ 2 * (h 0 * dh_u i.succ j - h i.succ * dh_u 0 j)))

/--
Main theorem for mo-361138:
Combines discrepancy/adjunction rigidity, exact weighted Jacobian factorization,
scheme-theoretic invertibility of I_Y O_{X_tilde}, exact blowup-factorization
Jacobian identity (etaleness of g : X_tilde -> Bl_Y X), and unique blowup chart lifting.
-/
theorem main :
    -- Part 1: Discrepancy and adjunction rigidity on a P^{r-1}-bundle exceptional divisor
    (∀ (n a m : Nat) (k : Fin (n + 1) → Nat),
      1 ≤ m →
      (∀ i : Fin (n + 1), 1 ≤ k i) →
      (∑ i : Fin (n + 1), k i) - 1 ≤ a →
      (a + 1) * m = n + 1 →
      a = n ∧ m = 1 ∧ ∀ i : Fin (n + 1), k i = 1) ∧
    -- Part 2: Exact weighted Jacobian factorization and higher-order divisibility
    (∀ (R : Type) [CommRing R] (n : Nat) (t : R) (k : Fin (n + 1) → Nat)
      (h dh_t : Fin (n + 1) → R) (dh_u : Fin (n + 1) → Fin n → R),
      (∀ i : Fin (n + 1), 1 ≤ k i) →
      (weightedPullbackJac t k h dh_t dh_u).det =
        t ^ ((∑ i : Fin (n + 1), k i) - 1) * (weightedReducedJac t k h dh_t dh_u).det ∧
      ((∃ i : Fin (n + 1), 2 ≤ k i) →
        t ^ (n + 1) ∣ (weightedPullbackJac t k h dh_t dh_u).det)) ∧
    -- Part 3: Unit leading Jacobian implies (h_0, ..., h_n) = (1), so I_Y O_{X_tilde} = (t)
    (∀ (R : Type) [CommRing R] (n : Nat)
      (h : Fin (n + 1) → R) (dh_u : Fin (n + 1) → Fin n → R),
      IsUnit (leadingJac h dh_u).det →
      ∃ c : Fin (n + 1) → R, ∑ i : Fin (n + 1), c i * h i = 1) ∧
    -- Part 4: Exact blowup-factorization Jacobian identity and etaleness equivalence
    (∀ (R : Type) [CommRing R] (n : Nat)
      (h : Fin (n + 1) → R) (h0_inv : R)
      (dw_t : Fin n → R) (dh_u : Fin (n + 1) → Fin n → R),
      h 0 * h0_inv = 1 →
      (h 0) ^ n * (blowupFactorJac h h0_inv dw_t dh_u).det = (leadingJac h dh_u).det ∧
      (IsUnit (leadingJac h dh_u).det ↔
        IsUnit (blowupFactorJac h h0_inv dw_t dh_u).det)) ∧
    -- Part 5: Unique affine blowup chart factorization when t is a nonzerodivisor
    (∀ (R : Type) [CommRing R] (n : Nat) (t : R)
      (h : Fin (n + 1) → R) (h0_inv : R),
      h 0 * h0_inv = 1 →
      (∀ a b : R, t * a = t * b → a = b) →
      ∃! lift : R × (Fin n → R),
        lift.1 = t * h 0 ∧ ∀ i : Fin n, lift.1 * lift.2 i = t * h i.succ) := by
  sorry

end OMA.S_mo_361138
