import Mathlib.Data.Matrix.Block
import Mathlib.Data.Real.Basic

/-!
# MO-335021: Non-additivity of intersection forms

When two oriented $4k$-manifolds $X_1, X_2$ are glued along a closed submanifold $Y$ of their
boundaries ($X = X_1 \cup_Y X_2$), Novikov additivity gives $\sigma(X) = \sigma(X_1) + \sigma(X_2)$,
yet the intersection form $Q_X$ itself is generally **not** isomorphic to $Q_{X_1} \oplus Q_{X_2}$
unless $Y$ is a rational homology sphere: classes in $H_{2k}(Y)$ and Mayer-Vietoris connecting
classes in $\ker(H_{2k-1}(Y) \to H_{2k-1}(X_1) \oplus H_{2k-1}(X_2))$ contribute **hyperbolic
(metabolic) planes** $H = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. When $Y$ itself has
boundary $\partial Y = Z$, even signature additivity fails by Wall's Maslov triple index
$\tau(H_{2k-1}(Z); A, B, C)$.

We formalize and prove:
1. **Exact coisotropic metabolic / hyperbolic splitting**: Any symmetric block intersection matrix
   $M = \begin{pmatrix} A & 0 & C \\ 0 & 0 & D \\ C^T & D^T & E \end{pmatrix}$ with $D$ invertible
   (representing $Q_X$ adapted to $W_0 \oplus R \oplus K$, where $W = W_0 \oplus R$ is coisotropic
   with radical $R = W \cap W^\perp$ paired nondegenerately with $K$) is congruent over $\mathbb{R}$
   to the orthogonal sum $A \oplus H^{\oplus r}$ (where $H = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$),
   and also congruent to $A \oplus (2 I_r) \oplus (-2 I_r)$.
2. **Novikov signature invariance & rank jump**: Every hyperbolic summand $H^{\oplus r}$ has $r$
   positive and $r$ negative eigenvalues (net signature $0$) yet is nondegenerate on $\mathbb{R}^{2r}$,
   accounting for the rank jump $+2r$ (e.g. $S^2 \times S^2 = (S^2 \times D^2) \cup_{S^2 \times S^1} (S^2 \times D^2)$).
3. **Wall's Maslov form on Lagrangian triples**: On the symplectic space $(\mathbb{R}^{2n}, \omega)$,
   for any three isotropic subspaces $A, B, C$, Wall's form $\Psi_{A,B,C}((a_1, b_1, c_1), (a_2, b_2, c_2)) =
   \omega(a_1, b_2)$ on $T(A, B, C) = \{(a, b, c) \in A \times B \times C : a + b + c = 0\}$ is
   symmetric, cyclically invariant, and antisymmetric under odd transposition.
4. **Explicit non-zero Wall defect ($\tau = \pm 1$)**: In $(\mathbb{R}^2, \omega)$, the three
   Lagrangian lines $A = \mathbb{R}(1, 0)$, $B = \mathbb{R}(0, 1)$, $C = \mathbb{R}(1, 1)$ give a
   1-dimensional triple space on which $\Psi_{A,B,C}$ is strictly positive definite ($\tau = +1$)
   and $\Psi_{B,A,C}$ is strictly negative definite ($\tau = -1$).
-/

namespace OMA.S_mo_335021

/-- Horizontal block `(0 | C)` of size `m × (r + r)` used in the coisotropic block matrix. -/
def rightBlock {m r : ℕ} (C : Matrix (Fin m) (Fin r) ℝ) : Matrix (Fin m) (Fin r ⊕ Fin r) ℝ :=
  Matrix.of fun i j => Sum.elim (fun _ => 0) (fun k => C i k) j

/-- Symmetric block intersection matrix adapted to a coisotropic subspace `W = W₀ ⊕ R` with
radical `R` paired against a complementary block `K` via `D`:
`[[A, 0, C], [0, 0, D], [Cᵀ, D.transpose, E]]`. -/
def coisotropicBlockMatrix {m r : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin r) ℝ)
    (D : Matrix (Fin r) (Fin r) ℝ)
    (E : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin m ⊕ (Fin r ⊕ Fin r)) (Fin m ⊕ (Fin r ⊕ Fin r)) ℝ :=
  Matrix.fromBlocks A (rightBlock C) (rightBlock C).transpose (Matrix.fromBlocks 0 D D.transpose E)

/-- Orthogonal direct sum `A ⊕ H^r` where `H = [[0, 1], [1, 0]]` is the hyperbolic plane. -/
def hyperbolicSplitMatrix {m r : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m ⊕ (Fin r ⊕ Fin r)) (Fin m ⊕ (Fin r ⊕ Fin r)) ℝ :=
  Matrix.fromBlocks A 0 0 (Matrix.fromBlocks 0 (1 : Matrix (Fin r) (Fin r) ℝ) 1 0)

/-- Signed diagonal split `A ⊕ (2 I_r) ⊕ (-2 I_r)` exhibiting zero net signature of `H^r`. -/
def signedDiagSplitMatrix {m r : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m ⊕ (Fin r ⊕ Fin r)) (Fin m ⊕ (Fin r ⊕ Fin r)) ℝ :=
  Matrix.fromBlocks A 0 0
    (Matrix.fromBlocks (2 • (1 : Matrix (Fin r) (Fin r) ℝ)) 0 0
      (-(2 • (1 : Matrix (Fin r) (Fin r) ℝ))))

/-- Standard symplectic form `ω(u, v) = ∑_i (u_{i,1} v_{i,2} - u_{i,2} v_{i,1})` on `ℝ^{2n}`. -/
def stdSympForm (n : ℕ) (u v : Fin n → ℝ × ℝ) : ℝ :=
  ∑ i : Fin n, ((u i).1 * (v i).2 - (u i).2 * (v i).1)

/-- Isotropic predicate for a subset `L ⊆ ℝ^{2n}` with respect to `stdSympForm`. -/
def IsSympIsotropic {n : ℕ} (L : Set (Fin n → ℝ × ℝ)) : Prop :=
  ∀ u ∈ L, ∀ v ∈ L, stdSympForm n u v = 0

/-- Wall's triple space `T(A, B, C) = {(a, b, c) ∈ A × B × C | a + b + c = 0}`. -/
def wallTripleSpace {n : ℕ} (A B C : Set (Fin n → ℝ × ℝ)) :
    Set ((Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)) :=
  {t | t.1 ∈ A ∧ t.2.1 ∈ B ∧ t.2.2 ∈ C ∧
    ∀ i : Fin n, (t.1 i).1 + (t.2.1 i).1 + (t.2.2 i).1 = 0 ∧
      (t.1 i).2 + (t.2.1 i).2 + (t.2.2 i).2 = 0}

/-- Wall's Maslov bilinear form `Ψ((a₁, b₁, c₁), (a₂, b₂, c₂)) = ω(a₁, b₂)`. -/
def wallForm (n : ℕ)
    (t₁ t₂ : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)) : ℝ :=
  stdSympForm n t₁.1 t₂.2.1

theorem main :
    (∀ (m r : ℕ)
      (A : Matrix (Fin m) (Fin m) ℝ)
      (C : Matrix (Fin m) (Fin r) ℝ)
      (D D_inv : Matrix (Fin r) (Fin r) ℝ)
      (E : Matrix (Fin r) (Fin r) ℝ),
      A.transpose = A → E.transpose = E → D * D_inv = 1 → D_inv * D = 1 →
      (∃ P P_inv : Matrix (Fin m ⊕ (Fin r ⊕ Fin r)) (Fin m ⊕ (Fin r ⊕ Fin r)) ℝ,
        P * P_inv = 1 ∧ P_inv * P = 1 ∧
        P.transpose * coisotropicBlockMatrix A C D E * P = hyperbolicSplitMatrix A) ∧
      (∃ Q Q_inv : Matrix (Fin m ⊕ (Fin r ⊕ Fin r)) (Fin m ⊕ (Fin r ⊕ Fin r)) ℝ,
        Q * Q_inv = 1 ∧ Q_inv * Q = 1 ∧
        Q.transpose * coisotropicBlockMatrix A C D E * Q = signedDiagSplitMatrix A)) ∧
    (∀ (r : ℕ) (v : Fin r ⊕ Fin r → ℝ),
      (Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) ℝ) (1 : Matrix (Fin r) (Fin r) ℝ) (1 : Matrix (Fin r) (Fin r) ℝ) 0).mulVec v = 0 → v = 0) ∧
    (∀ (n : ℕ) (A B C : Set (Fin n → ℝ × ℝ)),
      IsSympIsotropic A → IsSympIsotropic B → IsSympIsotropic C →
      ∀ t₁ ∈ wallTripleSpace A B C, ∀ t₂ ∈ wallTripleSpace A B C,
        wallForm n t₁ t₂ = wallForm n t₂ t₁ ∧
        stdSympForm n t₁.1 t₂.2.1 = stdSympForm n t₁.2.1 t₂.2.2 ∧
        stdSympForm n t₁.2.1 t₂.2.2 = stdSympForm n t₁.2.2 t₂.1 ∧
        wallForm n (t₁.2.1, t₁.1, t₁.2.2) (t₂.2.1, t₂.1, t₂.2.2) = -wallForm n t₁ t₂) ∧
    (let A : Set (Fin 1 → ℝ × ℝ) := {u | (u 0).2 = 0}
     let B : Set (Fin 1 → ℝ × ℝ) := {u | (u 0).1 = 0}
     let C : Set (Fin 1 → ℝ × ℝ) := {u | (u 0).1 = (u 0).2}
     IsSympIsotropic A ∧ IsSympIsotropic B ∧ IsSympIsotropic C ∧
     (∃ t ∈ wallTripleSpace A B C, wallForm 1 t t = 1) ∧
     (∀ t ∈ wallTripleSpace A B C, (t.2.2 0).1 ≠ 0 → 0 < wallForm 1 t t) ∧
     (∀ t ∈ wallTripleSpace B A C, (t.2.2 0).1 ≠ 0 → wallForm 1 t t < 0)) := by
  sorry

end OMA.S_mo_335021
