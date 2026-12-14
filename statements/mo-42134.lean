import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators

/-!
# Self-Linkage and Geometry of $V_n = \{M \in M_n(\mathbb{R}) : s_1(M) = \dots = s_{n-1}(M) = 1\}$

Let $s_1(M) \ge \dots \ge s_n(M) \ge 0$ be the singular values of $M \in M_n(\mathbb{R})$, and let
$V_n = \{M \in M_n(\mathbb{R}) : s_1(M) = \dots = s_{n-1}(M) = 1\}$, which contains both connected
components $SO_n(\mathbb{R})$ and $O_n^-(\mathbb{R})$ of $O_n(\mathbb{R})$.

We formalize the complete geometric answer to Denis Serre's question (`mo-42134`):
1. **Case $n = 2$ (Hopf Join & Self-Linkage)**: Under the conformal/anticonformal decomposition
   of $M_2(\mathbb{R}) \cong \mathbb{R}^2 \times \mathbb{R}^2$, the singular values are
   $s_1(M) = \|u\| + \|w\|$ and $s_2(M) = |\|u\| - \|w\||$. Hence $V_2 = \{\|u\| + \|w\| = 1\}$
   is the join $S^1 * S^1 \cong S^3$, with $SO_2(\mathbb{R}) = \{\|u\| = 1, w = 0\}$ and
   $O_2^-(\mathbb{R}) = \{u = 0, \|w\| = 1\}$ linked as a Hopf link: the explicit bounding disk
   $u \mapsto (u, (1 - \|u\|, 0))$ in $V_2$ has boundary $SO_2(\mathbb{R})$ and intersects
   $O_2^-(\mathbb{R})$ transversely at the single point $\mathrm{diag}(1, -1)$.
2. **General $n$ (Rank-1 Defect Parametrization)**: Every $M(Q, v, \sigma) = Q(I_n - (1 - \sigma) v v^T)$
   with $Q \in O_n(\mathbb{R})$ and $\|v\| = 1$ satisfies $M^T M = I_n - (1 - \sigma^2) v v^T$
   (singular values $(1, \dots, 1, |\sigma|)$ for $|\sigma| \le 1$), equals $Q$ at $\sigma = 1$,
   and hits the Householder reflection $Q(I_n - 2 v v^T) \in O_n(\mathbb{R})$ at $\sigma = -1$.
3. **Unique Parameter Recovery & Dimension Formula (Refuting $n^2 - n + 1$ for $n \ge 3$)**:
   On the open regular locus $0 < \sigma < 1$, the map $(Q, \pm v, \sigma) \mapsto M(Q, v, \sigma)$
   uniquely determines $\sigma$, the rank-$1$ projector $v v^T$ ($\pm v \in \mathbb{RP}^{n-1}$),
   and $Q \in O_n(\mathbb{R})$. Consequently, the regular locus $V_n^\circ \cong O_n(\mathbb{R}) \times
   \mathbb{RP}^{n-1} \times (0, 1)$ has dimension $n(n-1)/2 + (n - 1) + 1 = n(n+1)/2$, which equals
   $n^2 - n + 1$ if and only if $n \in \{1, 2\}$ and is strictly smaller by $(n-1)(n-2)/2$ for all
   $n \ge 3$.
4. **Non-Smoothness Rank-1 Cone Obstruction at $O_n(\mathbb{R})$**: For $n \ge 2$, the Gram-defect
   cone $\{c\, v v^T : c \ge 0, \|v\| = 1\}$ is not closed under addition ($e_0 e_0^T + e_1 e_1^T$
   has rank $2$), obstructing smoothness of $V_n$ along $O_n(\mathbb{R})$.
-/

namespace OMA.S_mo_42134

open scoped BigOperators

/-! ### Part 1: $2 \times 2$ Matrices, Conformal/Anticonformal Coordinates, and Hopf Linkage -/

/-- A $2 \times 2$ real matrix $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$. -/
structure Mat2 where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

/-- Squared Frobenius norm $a^2 + b^2 + c^2 + d^2$. -/
def Mat2.frobSq (M : Mat2) : ℝ :=
  M.a ^ 2 + M.b ^ 2 + M.c ^ 2 + M.d ^ 2

/-- Determinant $a d - b c$. -/
def Mat2.det (M : Mat2) : ℝ :=
  M.a * M.d - M.b * M.c

/-- Conformal/anticonformal coordinates $(u_1, u_2, w_1, w_2)$ of a $2 \times 2$ matrix. -/
noncomputable def Mat2.toHopf (M : Mat2) : ℝ × ℝ × ℝ × ℝ :=
  ((M.a + M.d) / 2, (M.c - M.b) / 2, (M.a - M.d) / 2, (M.b + M.c) / 2)

/-- Reconstruction of a $2 \times 2$ matrix from conformal/anticonformal coordinates. -/
def Mat2.fromHopf (u1 u2 w1 w2 : ℝ) : Mat2 :=
  ⟨u1 + w1, w2 - u2, u2 + w2, u1 - w1⟩

/-- Largest singular value $s_1(M) = \|u\| + \|w\|$ of a $2 \times 2$ matrix. -/
noncomputable def Mat2.s1 (M : Mat2) : ℝ :=
  let h := M.toHopf
  Real.sqrt (h.1 ^ 2 + h.2.1 ^ 2) + Real.sqrt (h.2.2.1 ^ 2 + h.2.2.2 ^ 2)

/-- Smallest singular value $s_2(M) = |\|u\| - \|w\||$ of a $2 \times 2$ matrix. -/
noncomputable def Mat2.s2 (M : Mat2) : ℝ :=
  let h := M.toHopf
  |Real.sqrt (h.1 ^ 2 + h.2.1 ^ 2) - Real.sqrt (h.2.2.1 ^ 2 + h.2.2.2 ^ 2)|

/-- Membership in $SO_2(\mathbb{R})$: $M^T M = I_2$ and $\det M = 1$. -/
def Mat2.isSO2 (M : Mat2) : Prop :=
  M.a ^ 2 + M.c ^ 2 = 1 ∧ M.b ^ 2 + M.d ^ 2 = 1 ∧ M.a * M.b + M.c * M.d = 0 ∧ M.det = 1

/-- Membership in $O_2^-(\mathbb{R})$: $M^T M = I_2$ and $\det M = -1$. -/
def Mat2.isO2Neg (M : Mat2) : Prop :=
  M.a ^ 2 + M.c ^ 2 = 1 ∧ M.b ^ 2 + M.d ^ 2 = 1 ∧ M.a * M.b + M.c * M.d = 0 ∧ M.det = -1

/-- Explicit Seifert bounding disk in $V_2$ with boundary $SO_2(\mathbb{R})$. -/
noncomputable def seifertDisk (u1 u2 : ℝ) : Mat2 :=
  Mat2.fromHopf u1 u2 (1 - Real.sqrt (u1 ^ 2 + u2 ^ 2)) 0

/-! ### Part 2: General $n \times n$ Real Matrices and the Rank-1 Defect Locus $V_n$ -/

/-- $n \times n$ real matrices as functions `Fin n → Fin n → ℝ`. -/
abbrev Mat (n : Nat) := Fin n → Fin n → ℝ

/-- Matrix multiplication on `Mat n`. -/
def matMul {n : Nat} (A B : Mat n) : Mat n :=
  fun i j => ∑ k : Fin n, A i k * B k j

/-- Matrix transpose on `Mat n`. -/
def matTrans {n : Nat} (A : Mat n) : Mat n :=
  fun i j => A j i

/-- Identity matrix $I_n$. -/
def matId (n : Nat) : Mat n :=
  fun i j => if i = j then 1 else 0

/-- Matrix-vector product $A w$. -/
def matVec {n : Nat} (A : Mat n) (w : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j : Fin n, A i j * w j

/-- Standard Euclidean inner product on $\mathbb{R}^n$. -/
def dot {n : Nat} (u v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, u i * v i

/-- Orthogonality $Q^T Q = I_n$ of $Q \in M_n(\mathbb{R})$. -/
def isOrthogonal {n : Nat} (Q : Mat n) : Prop :=
  matMul (matTrans Q) Q = matId n

/-- Unit vector $\|v\|^2 = 1$ in $\mathbb{R}^n$. -/
def isUnitVec {n : Nat} (v : Fin n → ℝ) : Prop :=
  dot v v = 1

/-- Rank-$1$ symmetric defect matrix $I_n - (1 - \sigma) v v^T$. -/
def rank1Defect {n : Nat} (v : Fin n → ℝ) (σ : ℝ) : Mat n :=
  fun i j => (if i = j then 1 else 0) - (1 - σ) * (v i * v j)

/-- Rank-$1$ parametrization $M(Q, v, \sigma) = Q (I_n - (1 - \sigma) v v^T)$ of $V_n$. -/
def vnParam {n : Nat} (Q : Mat n) (v : Fin n → ℝ) (σ : ℝ) : Mat n :=
  matMul Q (rank1Defect v σ)

/-- Complete geometric and dimensional characterization of $V_n$ and the self-linkage of
$SO_n(\mathbb{R})$ and $O_n^-(\mathbb{R})$. -/
theorem main :
    -- (1) Exact n=2 conformal/anticonformal decomposition, singular values, and Hopf linkage.
    (∀ M : Mat2,
      let h := M.toHopf
      Mat2.fromHopf h.1 h.2.1 h.2.2.1 h.2.2.2 = M ∧
      M.s2 ≥ 0 ∧ M.s1 ≥ M.s2 ∧
      M.s1 ^ 2 + M.s2 ^ 2 = M.frobSq ∧
      M.s1 * M.s2 = |M.det| ∧
      (M.isSO2 ↔ M.s1 = 1 ∧ M.s2 = 1 ∧ M.det = 1) ∧
      (M.isO2Neg ↔ M.s1 = 1 ∧ M.s2 = 1 ∧ M.det = -1)) ∧
    (∀ u1 u2 : ℝ, u1 ^ 2 + u2 ^ 2 ≤ 1 →
      (seifertDisk u1 u2).s1 = 1 ∧
      (u1 ^ 2 + u2 ^ 2 = 1 → (seifertDisk u1 u2).isSO2) ∧
      ((seifertDisk u1 u2).isO2Neg ↔ u1 = 0 ∧ u2 = 0)) ∧
    -- (2) General-n rank-1 defect parametrization of V_n: Gram spectrum and Householder endpoint.
    (∀ (n : Nat) (Q : Mat n) (v : Fin n → ℝ) (σ : ℝ),
      isOrthogonal Q → isUnitVec v →
      matMul (matTrans (vnParam Q v σ)) (vnParam Q v σ) = rank1Defect v (σ ^ 2) ∧
      (∀ w : Fin n → ℝ, dot v w = 0 → dot (matVec (vnParam Q v σ) w) (matVec (vnParam Q v σ) w) = dot w w) ∧
      dot (matVec (vnParam Q v σ) v) (matVec (vnParam Q v σ) v) = σ ^ 2 ∧
      vnParam Q v 1 = Q ∧
      isOrthogonal (vnParam Q v (-1))) ∧
    -- (3) Unique parameter recovery on the regular locus 0 < σ < 1 and exact dimension formula
    -- n(n+1)/2, which refutes n^2 - n + 1 for every n ≥ 3.
    (∀ (n : Nat) (Q1 Q2 : Mat n) (v1 v2 : Fin n → ℝ) (σ1 σ2 : ℝ),
      isOrthogonal Q1 → isOrthogonal Q2 → isUnitVec v1 → isUnitVec v2 →
      0 < σ1 → σ1 < 1 → 0 < σ2 → σ2 < 1 →
      vnParam Q1 v1 σ1 = vnParam Q2 v2 σ2 →
      σ1 = σ2 ∧ (∀ i j : Fin n, v1 i * v1 j = v2 i * v2 j) ∧ Q1 = Q2) ∧
    (∀ n : Nat, n ≥ 1 →
      n * (n - 1) / 2 + (n - 1) + 1 = n * (n + 1) / 2 ∧
      (n * (n + 1) / 2 = n * n - n + 1 ↔ n = 1 ∨ n = 2) ∧
      (n ≥ 3 → n * (n + 1) / 2 + (n - 1) * (n - 2) / 2 = n * n - n + 1 ∧
        n * (n + 1) / 2 < n * n - n + 1)) ∧
    -- (4) Rank-1 Gram-defect cone non-smoothness obstruction at O_n(R) for all n ≥ 2.
    (∀ n : Nat, (h : 2 ≤ n) →
      let e0 : Fin n → ℝ := fun i => if i.val = 0 then 1 else 0
      let e1 : Fin n → ℝ := fun i => if i.val = 1 then 1 else 0
      ¬∃ (c : ℝ) (v : Fin n → ℝ), ∀ i j : Fin n,
        e0 i * e0 j + e1 i * e1 j = c * (v i * v j)) := by
  sorry

end OMA.S_mo_42134
