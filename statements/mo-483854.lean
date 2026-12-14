import Mathlib.Data.Matrix.Block

/-!
# Orbit Space of $\mathrm{GL}(V)$ on $\mathrm{Gr}_k(V \wedge V)$ (MathOverflow 483854)

Formalizes the invariant-theoretic and Lie-algebraic structure of the canonical
$\mathrm{GL}(V)$-action on the Grassmannian $\mathrm{Gr}_k(\Lambda^2 V)$ via the
identification $\Lambda^2 K^n \cong \mathrm{Alt}_n(K)$:
- Congruence action of $\mathrm{GL}_n(K)$ on $\mathrm{Alt}_n(K)$, triviality of the
  scalar center $K^\times \cdot I_n$ on every subspace $W \in \mathrm{Gr}_k(\mathrm{Alt}_n)$,
  and inclusion $K \cdot I_n \subseteq \mathfrak{stab}_{\mathfrak{gl}_n}(W)$;
- $\mathrm{GL}_n$-equivariant orthogonality duality
  $\mathrm{Gr}_k(\mathrm{Alt}_n) \leftrightarrow \mathrm{Gr}_{\binom{n}{2}-k}(\mathrm{Alt}_n)$
  and exact basis cardinality $\dim \mathrm{Alt}_n = \binom{n}{2}$;
- Universal lower bound $m(n,k) \ge k(\binom{n}{2} - k) - (n^2 - 1)$ with duality symmetry,
  exact positivity threshold ($n \ge 6, 3 \le k \le \binom{n}{2}-3$ and $n = 5, k = 5$),
  and negativity for $k = 1, 2$;
- Complete infinitesimal stabilizer $\mathfrak{gsp}_{2r}$ of the open $k = 1$ symplectic
  orbit in even dimension $n = 2r$;
- Exact $k = 2$ pencil invariants for $n = 2r$ ($r \ge 4$): congruence-to-similarity
  reduction for $A^{-1} B$, even-multiplicity canonical pencil $J_{2r}^{-1} B_\lambda$,
  exact $\mathrm{GL}_2$-Möbius invariance of cross-ratios, and explicit $(r - 3)$-dimensional
  surjective realization showing $m(2r, 2) \ge r - 3$;
- Complete characterization of the pointwise stabilizer Lie algebra of a regular pencil
  $(J_{2r}, B_\lambda)$ as $\mathfrak{sl}_2(K)^r$ (dimension $3r$, accounting for the exact
  moduli jump $(4r^2 - 2r - 4) - (4r^2 - (3r + 1)) = r - 3$).
-/

namespace OMA.S_mo_483854

/-- Alternating (skew-symmetric with zero diagonal) $n \times n$ matrices,
modeling $\Lambda^2 K^n$. -/
def IsAlt {n : ℕ} {K : Type 0} [Ring K] (A : Matrix (Fin n) (Fin n) K) : Prop :=
  (∀ i j, A i j = -A j i) ∧ (∀ i, A i i = 0)

/-- Congruence action $g \cdot A = g A g^\top$ of $M_n(K)$ on $M_n(K)$. -/
def congAct {n : ℕ} {K : Type 0} [CommRing K]
    (g A : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  g * A * g.transpose

/-- Infinitesimal congruence action $\rho(X)(A) = X A + A X^\top$. -/
def lieCong {ι : Type 0} [Fintype ι] {K : Type 0} [CommRing K]
    (X A : Matrix ι ι K) : Matrix ι ι K :=
  X * A + A * X.transpose

/-- Frobenius bilinear pairing $\langle A, B \rangle = \sum_{i,j} A_{ij} B_{ij}$. -/
def altPairing {n : ℕ} {K : Type 0} [CommRing K]
    (A B : Matrix (Fin n) (Fin n) K) : K :=
  ∑ i : Fin n, ∑ j : Fin n, A i j * B i j

/-- Naive lower bound $\dim \mathrm{Gr}_k(\Lambda^2 K^n) - \dim \mathrm{PGL}_n$
on the maximal dimension $m$ of a smooth submanifold in $\mathrm{Gr}_k(\Lambda^2 V)/\mathrm{GL}(V)$. -/
def naiveModuliBound (n k : ℕ) : ℤ :=
  (k : ℤ) * ((n * (n - 1) / 2 : ℕ) - (k : ℤ)) - ((n : ℤ) * (n : ℤ) - 1)

/-- Standard symplectic matrix $J_{2r} = \begin{pmatrix} 0 & I_r \\ -I_r & 0 \end{pmatrix}$. -/
def sympJ (r : ℕ) (K : Type 0) [CommRing K] : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- Canonical regular skew-symmetric pencil partner
$B_\lambda = \begin{pmatrix} 0 & \operatorname{diag}(\lambda) \\ -\operatorname{diag}(\lambda) & 0 \end{pmatrix}$. -/
def pencilB {r : ℕ} {K : Type 0} [CommRing K] (lam : Fin r → K) :
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K :=
  Matrix.fromBlocks 0 (Matrix.diagonal lam) (-Matrix.diagonal lam) 0

/-- Cross-ratio $\mathrm{CR}(x_1, x_2, x_3, x_4) = \frac{(x_1 - x_3)(x_2 - x_4)}{(x_1 - x_4)(x_2 - x_3)}$. -/
def crossRatio {K : Type 0} [Field K] (x₁ x₂ x₃ x₄ : K) : K :=
  ((x₁ - x₃) * (x₂ - x₄)) / ((x₁ - x₄) * (x₂ - x₃))

theorem main :
    -- (1) Congruence action preserves Alt_n, scalar center acts trivially on Gr_k(Alt_n)
    (∀ (n : ℕ) (K : Type 0) [CommRing K] (g h A : Matrix (Fin n) (Fin n) K),
      (IsAlt A → IsAlt (congAct g A)) ∧
      congAct 1 A = A ∧
      congAct (g * h) A = congAct g (congAct h A)) ∧
    (∀ (n : ℕ) (K : Type 0) [CommRing K] (c : K) (A : Matrix (Fin n) (Fin n) K),
      congAct (c • (1 : Matrix (Fin n) (Fin n) K)) A = (c * c) • A ∧
      lieCong (c • (1 : Matrix (Fin n) (Fin n) K)) A = (2 * c) • A) ∧
    -- (2) GL_n-equivariant pairing duality and dim Alt_n = n(n-1)/2
    (∀ (n : ℕ) (K : Type 0) [CommRing K] (g A B : Matrix (Fin n) (Fin n) K),
      altPairing (congAct g A) B = altPairing A (congAct g.transpose B)) ∧
    (∀ (n : ℕ),
      2 * (Finset.univ.filter (fun p : Fin n × Fin n => p.1.val < p.2.val)).card = n * (n - 1)) ∧
    -- (3) Universal lower bound symmetry, positivity threshold, and k=1,2 negativity
    (∀ (n k : ℕ), k ≤ n * (n - 1) / 2 →
      naiveModuliBound n (n * (n - 1) / 2 - k) = naiveModuliBound n k) ∧
    (∀ (n k : ℕ), 6 ≤ n → 3 ≤ k → k + 3 ≤ n * (n - 1) / 2 →
      1 ≤ naiveModuliBound n k) ∧
    (naiveModuliBound 5 5 = 1 ∧
      (∀ n : ℕ, 2 ≤ n → naiveModuliBound n 1 ≤ 0) ∧
      (∀ n : ℕ, 3 ≤ n → naiveModuliBound n 2 < 0)) ∧
    -- (4) Exact k = 1 open symplectic orbit stabilizer gsp_{2r} in even dimension n = 2r
    (∀ (r : ℕ) (K : Type 0) [CommRing K] (c : K)
      (A B C D : Matrix (Fin r) (Fin r) K),
      lieCong (Matrix.fromBlocks A B C D) (sympJ r K) = c • sympJ r K ↔
        (B.transpose = B ∧ C.transpose = C ∧ A + D.transpose = c • 1)) ∧
    -- (5) Exact k = 2 pencil invariants: congruence-to-similarity, even multiplicity,
    --     Möbius invariance of cross-ratios, and (r - 3)-dimensional surjective realization
    (∀ (n : ℕ) (K : Type 0) [CommRing K]
      (A Ainv B g ginv : Matrix (Fin n) (Fin n) K),
      A * Ainv = 1 → Ainv * A = 1 → g * ginv = 1 → ginv * g = 1 →
      let Ag := congAct g A
      let Bg := congAct g B
      let Aginv := ginv.transpose * Ainv * ginv
      Ag * Aginv = 1 ∧ Aginv * Ag = 1 ∧
      Aginv * Bg = ginv.transpose * (Ainv * B) * g.transpose) ∧
    (∀ (r : ℕ) (K : Type 0) [CommRing K] (lam : Fin r → K),
      sympJ r K * (-sympJ r K) = 1 ∧
      (-sympJ r K) * pencilB lam =
        Matrix.fromBlocks (Matrix.diagonal lam) 0 0 (Matrix.diagonal lam)) ∧
    (∀ (K : Type 0) [Field K] (a b c d x₁ x₂ x₃ x₄ : K),
      a * d - b * c ≠ 0 →
      c * x₁ + d ≠ 0 → c * x₂ + d ≠ 0 → c * x₃ + d ≠ 0 → c * x₄ + d ≠ 0 →
      x₁ ≠ x₄ → x₂ ≠ x₃ →
      crossRatio ((a * x₁ + b) / (c * x₁ + d)) ((a * x₂ + b) / (c * x₂ + d))
        ((a * x₃ + b) / (c * x₃ + d)) ((a * x₄ + b) / (c * x₄ + d)) =
      crossRatio x₁ x₂ x₃ x₄) ∧
    (∀ (K : Type 0) [Field K] (r : ℕ) (t : Fin (r - 3) → K),
      (2 : K) ≠ 0 → (∀ j, t j + 1 ≠ 0) →
      ∃ (lam : Fin r → K),
        ∀ (j : Fin (r - 3)) (h0 : 0 < r) (h1 : 1 < r) (h2 : 2 < r) (hj : j.val + 3 < r),
          crossRatio (lam ⟨0, h0⟩) (lam ⟨1, h1⟩) (lam ⟨2, h2⟩) (lam ⟨j.val + 3, hj⟩) = t j) ∧
    -- (6) Exact pointwise stabilizer Lie algebra of a regular pencil (J_{2r}, B_λ) is sl_2^r
    (∀ (r : ℕ) (K : Type 0) [CommRing K] [IsDomain K]
      (lam : Fin r → K) (A B C D : Matrix (Fin r) (Fin r) K),
      (2 : K) ≠ 0 →
      (∀ i j : Fin r, i ≠ j → lam i ≠ lam j) →
      ((lieCong (Matrix.fromBlocks A B C D) (sympJ r K) = 0 ∧
        lieCong (Matrix.fromBlocks A B C D) (pencilB lam) = 0) ↔
      ((∀ i j : Fin r, i ≠ j → A i j = 0 ∧ B i j = 0 ∧ C i j = 0 ∧ D i j = 0) ∧
        (∀ i : Fin r, D i i = -A i i)))) := by
  sorry

end OMA.S_mo_483854
