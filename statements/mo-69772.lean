import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Basic

namespace OMA.S_mo_69772

/-!
# Du Val Singularities of Types A and D and Small Representations (MO 69772)

Formalization of the Brieskorn–Slodowy versal deformations and Katz–Vafa
small-representation 3-fold hypersurface deformations answering MathOverflow
69772 ("Du Val singularity of type G=A,D,E and 'small' representations of G")
over any integral domain K with 2 ≠ 0:

1. **Type A_{N-1} (N ≥ 2) — Versal Deformation W_A and Defining Representation**:
   - W_A(x₁, x₂, x₃; a) = ∏_{i : Fin N} (x₁ - a_i) + x₂² + x₃² is S_N-invariant
     and specializes at a = 0 to the A_{N-1} Du Val singularity x₁^N + x₂² + x₃².
   - Brieskorn–Slodowy discriminant theorem: W_A(·; a) = 0 is singular in K³
     if and only if a root e_i - e_j (i ≠ j) vanishes on a (i.e. a_i = a_j).
   - Small representation R = defining N-dimensional representation (weights e_i):
     X_A(x₁, x₂, x₃; a; m) = x₁ - m is S_N-invariant, and the 3-fold
     F_A(x₁, x₂, x₃, t; a, m) = W_A(x₁, x₂, x₃; a) + t · (x₁ - m) = 0 is
     singular in K⁴ if and only if a weight e_i satisfies e_i · a = m (a_i = m).

2. **Type D_N (N ≥ 2) — Versal Deformation W_D and Vector Representation 2N**:
   - Using the manifestly symmetric polynomial
     Q_D(z; a) = ∑_{∅ ≠ S ⊆ Fin N} z^{|S|-1} ∏_{i ∉ S} a_i²
     satisfying z · Q_D(z; a) = ∏_i (z + a_i²) - (∏_i a_i)², the versal
     deformation is
     W_D(x, y, z; a) = x² + y² z - Q_D(z; a) - 2 y ∏_i a_i.
   - W_D is invariant under the full Weyl group W(D_N) = S_N ⋊ (Z/2Z)^{N-1}
     (all permutations and all sign flips with product +1), and specializes at
     a = 0 to the D_N Du Val singularity x² + y² z - z^{N-1}.
   - Brieskorn–Slodowy discriminant theorem: W_D(·; a) = 0 is singular in K³
     if and only if a D_N-root ±e_i ± e_j (i ≠ j) vanishes on a (a_i² = a_j²).
   - Small representation R = 2N-dimensional vector representation (weights ±e_i):
     X_D(x, y, z; a; m) = z + m² is W(D_N)-invariant, and for any invertible
     mass parameter m ∈ K (∃ m', m · m' = 1), the 3-fold
     F_D(x, y, z, t; a, m) = W_D(x, y, z; a) + t · (z + m²) = 0 is singular
     in K⁴ if and only if a weight ±e_i satisfies ±e_i · a = m (a_i = m ∨ a_i = -m).
-/

/-- Brieskorn–Slodowy versal deformation of the A_{N-1} Du Val singularity. -/
def W_A {K : Type} [CommRing K] {N : ℕ} (a : Fin N → K) (x₁ x₂ x₃ : K) : K :=
  (Finset.univ.prod (fun i => x₁ - a i)) + x₂ ^ 2 + x₃ ^ 2

/-- Formal partial derivative ∂W_A / ∂x₁. -/
def dW_A_dx₁ {K : Type} [CommRing K] {N : ℕ} (a : Fin N → K) (x₁ : K) : K :=
  Finset.univ.sum (fun i => (Finset.univ.erase i).prod (fun j => x₁ - a j))

/-- Singularity predicate for the A_{N-1} surface W_A(x₁, x₂, x₃; a) = 0 in K³. -/
def IsSingular_A {K : Type} [CommRing K] {N : ℕ} (a : Fin N → K) : Prop :=
  ∃ x₁ x₂ x₃ : K,
    W_A a x₁ x₂ x₃ = 0 ∧
    dW_A_dx₁ a x₁ = 0 ∧
    2 * x₂ = 0 ∧
    2 * x₃ = 0

/-- Katz–Vafa polynomial X_R for the defining N-dimensional representation of A_{N-1}. -/
def X_A_fund {K : Type} [CommRing K] (m x₁ : K) : K :=
  x₁ - m

/-- Katz–Vafa 3-fold hypersurface W_A(x₁, x₂, x₃; a) + t · X_A_fund(m, x₁) = 0 in K⁴. -/
def F_A_fund {K : Type} [CommRing K] {N : ℕ} (a : Fin N → K) (m x₁ x₂ x₃ t : K) : K :=
  W_A a x₁ x₂ x₃ + t * X_A_fund m x₁

/-- Singularity predicate for the A_{N-1} defining-representation 3-fold F_A_fund = 0 in K⁴. -/
def IsSingular_F_A_fund {K : Type} [CommRing K] {N : ℕ} (a : Fin N → K) (m : K) : Prop :=
  ∃ x₁ x₂ x₃ t : K,
    F_A_fund a m x₁ x₂ x₃ t = 0 ∧
    dW_A_dx₁ a x₁ + t = 0 ∧
    2 * x₂ = 0 ∧
    2 * x₃ = 0 ∧
    X_A_fund m x₁ = 0

/-- Manifestly symmetric polynomial Q_D(z; a) = (∏_i (z + a_i²) - ∏_i a_i²) / z. -/
def Q_D {K : Type} [CommRing K] {N : ℕ} (a : Fin N → K) (z : K) : K :=
  (Finset.univ.powerset.filter (fun s : Finset (Fin N) => s.Nonempty)).sum
    (fun s => z ^ (s.card - 1) * (Finset.univ.filter (fun i => i ∉ s)).prod (fun i => a i ^ 2))

/-- Formal derivative ∂Q_D / ∂z. -/
def dQ_D_dz {K : Type} [CommRing K] {N : ℕ} (a : Fin N → K) (z : K) : K :=
  (Finset.univ.powerset.filter (fun s : Finset (Fin N) => s.Nonempty)).sum
    (fun s => ((s.card - 1 : ℕ) : K) * z ^ (s.card - 2) *
      (Finset.univ.filter (fun i => i ∉ s)).prod (fun i => a i ^ 2))

/-- Brieskorn–Slodowy versal deformation of the D_N Du Val singularity. -/
def W_D {K : Type} [CommRing K] {N : ℕ} (a : Fin N → K) (x y z : K) : K :=
  x ^ 2 + y ^ 2 * z - Q_D a z - 2 * y * (Finset.univ.prod a)

/-- Singularity predicate for the D_N surface W_D(x, y, z; a) = 0 in K³. -/
def IsSingular_D {K : Type} [CommRing K] {N : ℕ} (a : Fin N → K) : Prop :=
  ∃ x y z : K,
    W_D a x y z = 0 ∧
    2 * x = 0 ∧
    2 * y * z - 2 * (Finset.univ.prod a) = 0 ∧
    y ^ 2 - dQ_D_dz a z = 0

/-- Katz–Vafa polynomial X_R for the 2N-dimensional vector representation of D_N. -/
def X_D_vec {K : Type} [CommRing K] (m z : K) : K :=
  z + m ^ 2

/-- Katz–Vafa 3-fold hypersurface W_D(x, y, z; a) + t · (z + m²) = 0 in K⁴. -/
def F_D_vec {K : Type} [CommRing K] {N : ℕ} (a : Fin N → K) (m x y z t : K) : K :=
  W_D a x y z + t * X_D_vec m z

/-- Singularity predicate for the D_N vector-representation 3-fold F_D_vec = 0 in K⁴. -/
def IsSingular_F_D_vec {K : Type} [CommRing K] {N : ℕ} (a : Fin N → K) (m : K) : Prop :=
  ∃ x y z t : K,
    F_D_vec a m x y z t = 0 ∧
    2 * x = 0 ∧
    2 * y * z - 2 * (Finset.univ.prod a) = 0 ∧
    y ^ 2 - dQ_D_dz a z + t = 0 ∧
    X_D_vec m z = 0

/-- Complete formalization of the Brieskorn–Slodowy and Katz–Vafa singularity
    theorems for Du Val singularities of types A_{N-1} and D_N with their
    small representations (MO 69772). -/
theorem main :
    ∀ (K : Type) [CommRing K] [IsDomain K], (2 : K) ≠ 0 →
      -- Part 1: Type A_{N-1} versal deformation and defining representation.
      (∀ (N : ℕ) (a : Fin N → K),
        -- Weyl (S_N) invariance of W_A
        (∀ (σ : Equiv.Perm (Fin N)) (x₁ x₂ x₃ : K),
          W_A (a ∘ σ) x₁ x₂ x₃ = W_A a x₁ x₂ x₃) ∧
        -- Specialization at h = 0 recovers the A_{N-1} Du Val singularity
        (∀ (x₁ x₂ x₃ : K),
          W_A (fun _ : Fin N => (0 : K)) x₁ x₂ x₃ = x₁ ^ N + x₂ ^ 2 + x₃ ^ 2) ∧
        -- Brieskorn–Slodowy discriminant: singular iff a root e_i - e_j vanishes
        (IsSingular_A a ↔ ∃ i j : Fin N, i ≠ j ∧ a i = a j) ∧
        -- Katz–Vafa 3-fold for R = defining rep: singular iff a weight e_i equals m
        (∀ (m : K), IsSingular_F_A_fund a m ↔ ∃ i : Fin N, a i = m)) ∧
      -- Part 2: Type D_N versal deformation and 2N-dimensional vector representation.
      (∀ (N : ℕ), 2 ≤ N → ∀ (a : Fin N → K),
        -- Weyl group W(D_N) = S_N ⋊ (Z/2Z)^{N-1} invariance of W_D
        (∀ (σ : Equiv.Perm (Fin N)) (ε : Fin N → K),
          (∀ i : Fin N, ε i ^ 2 = 1) →
          Finset.univ.prod ε = 1 →
          ∀ (x y z : K),
            W_D (fun i => ε i * a (σ i)) x y z = W_D a x y z) ∧
        -- Specialization at h = 0 recovers the D_N Du Val singularity
        (∀ (x y z : K),
          W_D (fun _ : Fin N => (0 : K)) x y z = x ^ 2 + y ^ 2 * z - z ^ (N - 1)) ∧
        -- Brieskorn–Slodowy discriminant: singular iff a root ±e_i ± e_j vanishes
        (IsSingular_D a ↔ ∃ i j : Fin N, i ≠ j ∧ a i ^ 2 = a j ^ 2) ∧
        -- Katz–Vafa 3-fold for R = vector rep 2N: for any invertible mass m,
        -- singular iff a weight ±e_i satisfies ±e_i · a = m
        (∀ (m : K), (∃ m_inv : K, m * m_inv = 1) →
          (IsSingular_F_D_vec a m ↔ ∃ i : Fin N, a i = m ∨ a i = -m))) := by
  sorry

end OMA.S_mo_69772
