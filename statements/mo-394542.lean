import Mathlib.Algebra.BigOperators.Field

open scoped BigOperators

namespace OMA.S_mo_394542

/-!
# Formalization of MO-394542: Cluster Algebras of Type A and X (Fock–Goncharov Ensemble)

For a skew-symmetric exchange matrix `B : Fin n → Fin n → Int` (modeling a
triangulated surface or cluster seed), Fock and Goncharov's cluster ensemble
pairs the A-space (lambda-length coordinates) and X-space (shear coordinates)
via the monomial ensemble map `ensembleMap B lam i = ∏ j, (lam j) ^ (B i j)`.

We formalize:
1. Skew-symmetry preservation and involutivity of exchange matrix mutation `mutMat`.
2. Exact triangulation-independence (mutation equivariance) of the Fock–Goncharov
   ensemble map: `ensembleMap (mutMat B k) (mutA B k lam) = mutX B k (ensembleMap B lam)`.
3. The Casimir / hole-product obstruction: for every nullvector `v` of `B`, the
   image of `ensembleMap B` lands identically in the locus `∏ i, (x i) ^ (v i) = 1`.
4. Mutation invariance of Casimir vectors and of the Casimir product `∏ i, (x i) ^ (v i)`
   across all of X-space.
5. Horocycle / torus gauge invariance of `ensembleMap B` under scaling by any
   right nullvector `u` of `B`.
-/

/-- Positive part `max(z, 0)` of an integer. -/
def intPos (z : Int) : Int :=
  if 0 < z then z else 0

/-- Negative part `max(-z, 0)` of an integer. -/
def intNeg (z : Int) : Int :=
  if z < 0 then -z else 0

/-- Skew-symmetry of an integer exchange matrix `B`. -/
def IsSkewSymm {n : Nat} (B : Fin n → Fin n → Int) : Prop :=
  ∀ i j : Fin n, B j i = -B i j

/-- Fomin–Zelevinsky mutation of an exchange matrix `B` at vertex `k`. -/
def mutMat {n : Nat} (B : Fin n → Fin n → Int) (k i j : Fin n) : Int :=
  if i = k ∨ j = k then
    -B i j
  else
    B i j + intPos (B i k) * intPos (B k j) - intNeg (B i k) * intNeg (B k j)

/-- Fock–Goncharov ensemble (shear) map `p_B : A → X`, `x_i = ∏ j, lam_j^(B_{ij})`. -/
def ensembleMap {n : Nat} {K : Type} [Field K]
    (B : Fin n → Fin n → Int) (lam : Fin n → K) (i : Fin n) : K :=
  ∏ j : Fin n, (lam j) ^ (B i j)

/-- Cluster A-mutation (Ptolemy relation) at vertex `k`. -/
def mutA {n : Nat} {K : Type} [Field K]
    (B : Fin n → Fin n → Int) (k : Fin n) (lam : Fin n → K) (i : Fin n) : K :=
  if i = k then
    ((∏ j : Fin n, (lam j) ^ (intPos (B k j))) +
      (∏ j : Fin n, (lam j) ^ (intNeg (B k j)))) / lam k
  else
    lam i

/-- Cluster X-mutation (shear coordinate flip) at vertex `k`. -/
def mutX {n : Nat} {K : Type} [Field K]
    (B : Fin n → Fin n → Int) (k : Fin n) (x : Fin n → K) (i : Fin n) : K :=
  if i = k then
    (x k)⁻¹
  else if 0 < B i k then
    x i * (1 + (x k)⁻¹) ^ (-B i k)
  else
    x i * (1 + x k) ^ (-B i k)

/-- Linear mutation of a Casimir (hole) vector `v` at vertex `k`. -/
def mutCasimir {n : Nat} (B : Fin n → Fin n → Int) (k : Fin n)
    (v : Fin n → Int) (j : Fin n) : Int :=
  if j = k then
    -v k + ∑ i : Fin n, v i * intPos (B i k)
  else
    v j

theorem main :
    (∀ {n : Nat} (B : Fin n → Fin n → Int) (k : Fin n),
      IsSkewSymm B →
      IsSkewSymm (mutMat B k) ∧ mutMat (mutMat B k) k = B) ∧
    (∀ {n : Nat} {K : Type} [Field K] (B : Fin n → Fin n → Int) (k : Fin n)
      (lam : Fin n → K),
      IsSkewSymm B →
      (∀ j : Fin n, lam j ≠ 0) →
      ensembleMap (mutMat B k) (mutA B k lam) = mutX B k (ensembleMap B lam)) ∧
    (∀ {n : Nat} {K : Type} [Field K] (B : Fin n → Fin n → Int)
      (v : Fin n → Int) (lam : Fin n → K),
      (∀ j : Fin n, (∑ i : Fin n, v i * B i j) = 0) →
      (∀ j : Fin n, lam j ≠ 0) →
      (∏ i : Fin n, (ensembleMap B lam i) ^ (v i)) = 1) ∧
    (∀ {n : Nat} {K : Type} [Field K] (B : Fin n → Fin n → Int) (k : Fin n)
      (v : Fin n → Int) (x : Fin n → K),
      IsSkewSymm B →
      (∀ j : Fin n, (∑ i : Fin n, v i * B i j) = 0) →
      (∀ i : Fin n, x i ≠ 0) →
      1 + x k ≠ 0 →
      (∀ j : Fin n, (∑ i : Fin n, mutCasimir B k v i * mutMat B k i j) = 0) ∧
      (∏ i : Fin n, (mutX B k x i) ^ (mutCasimir B k v i)) =
        ∏ i : Fin n, (x i) ^ (v i)) ∧
    (∀ {n : Nat} {K : Type} [Field K] (B : Fin n → Fin n → Int)
      (u : Fin n → Int) (t : K) (lam : Fin n → K),
      (∀ i : Fin n, (∑ j : Fin n, B i j * u j) = 0) →
      t ≠ 0 →
      ensembleMap B (fun j => t ^ (u j) * lam j) = ensembleMap B lam) := by
  sorry

end OMA.S_mo_394542
