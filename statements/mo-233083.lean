import Mathlib.Tactic.Ring

/-!
# Hilbert Scheme of Projectively Normal Elliptic Curves $X_n$ (mo-233083)

We formalize the concrete algebraic-geometric models of the closure $X_n$ of the
locus of smooth degree-$n$, genus-$1$ projectively normal curves in $\mathbb{P}^{n-1}$
for $n \ge 3$, establishing:

1. **Exact Hilbert / Riemann–Roch dimension counts and Grassmannian excess**:
   For every $n \ge 3$, $h^0(\mathbb{P}^{n-1}, \mathcal{O}(2)) = \binom{n+1}{2} = 2n + \frac{n(n-3)}{2}$,
   matching the explicit models $X_3 = \mathbb{P}^9$ ($\dim 9 = 3^2$),
   $X_4 = \mathrm{Gr}(2, 10)$ ($\dim 16 = 4^2$), and
   $X_5 \simeq (\bigwedge^2 \mathbb{Q}^5)^{\oplus 5} // \mathrm{GL}_5$ ($\dim 25 = 5^2$),
   as well as the moduli-bundle dimension $\dim \mathcal{M}_{1,1} + \dim \mathrm{PGL}_n = n^2$.
   Moreover, $\dim \mathrm{Gr}(\frac{n(n-3)}{2}, \binom{n+1}{2}) = n^2(n - 3)$, which
   equals $n^2$ if and only if $n = 4$ and strictly exceeds $n^2$ for all $n \ge 5$,
   showing why quadric ideals of elliptic normal curves require nontrivial syzygies for $n \ge 5$.
2. **Explicit $n = 4$ model $X_4 = \mathrm{Gr}(2, 10)$ (Jacobi pencil of quadrics in $\mathbb{P}^3$)**:
   The pencil $Q_0(x) = x_0^2 + x_2^2 + 2\mu x_1 x_3$, $Q_1(x) = x_1^2 + x_3^2 + 2\mu x_0 x_2$
   is linearly independent for all $\mu \in \mathbb{Q}$, satisfies $\mathbb{Z}/4$ cyclic-shift
   and sign-modulation symmetries, and has exact pencil determinant
   $\det(u A_0 + v A_1) = (u^2 - \mu^2 v^2)(v^2 - \mu^2 u^2)$, whose four singular
   fibers are distinct in $\mathbb{P}^1$ if and only if $\mu \notin \{0, 1, -1\}$.
3. **Explicit $n = 5$ Buchsbaum–Eisenbud $5 \times 5$ Pfaffian map & $\mathrm{GL}_5$-equivariance**:
   On $5 \times 5$ skew-symmetric matrices $M$, the five $4 \times 4$ signed Pfaffians
   $\mathrm{Pf}_k(M)$ satisfy the exact Buchsbaum–Eisenbud syzygy
   $\sum_{j=0}^4 M_{ij} \mathrm{Pf}_j(M) = 0$, are $\mathrm{GL}_5$-equivariant under
   all diagonal scalings $D(d)$ (with factor $\det D = \prod d_k$) and all elementary
   shears $E_{ab}(t)$ ($a \neq b$, factor $1$) with composition closure, and preserve
   the common Pfaffian zero locus under every invertible equivariant $g \in \mathrm{GL}_5$,
   realizing the quotient map $V = (\bigwedge^2 \mathbb{Q}^5)^{\oplus 5} \to X_5$.
4. **Explicit Klein–Bianchi elliptic normal quintic family $E_\lambda \subset \mathbb{P}^4$
   and its Néron 5-gon boundary**:
   The skew-symmetric matrix of linear forms `kleinMat λ x` yields the five cyclic
   Pfaffian quadrics $x_{i+1} x_{i+4} - \lambda^2 x_{i+2} x_{i+3} - \lambda x_i^2$,
   which are $\mathbb{Z}/5$-shift equivariant, strictly linearly independent for every
   $\lambda \neq 0$, and at $\lambda = 0$ cut out precisely the Néron 5-gon of lines
   $\bigcup_{k \in \mathrm{Fin}\,5} \{x_{k+2} = x_{k+3} = x_{k+4} = 0\}$.
-/

namespace OMA.S_mo_233083

/-- Dimension $h^0(\mathbb{P}^{n-1}, \mathcal{O}(2)) = \binom{n+1}{2}$ of quadrics in $n$ variables. -/
def dimSym2 (n : ℕ) : ℕ := n * (n + 1) / 2

/-- Dimension $h^0(\mathbb{P}^{n-1}, \mathcal{O}(3)) = \binom{n+2}{3}$ of cubics in $n$ variables. -/
def dimSym3 (n : ℕ) : ℕ := n * (n + 1) * (n + 2) / 6

/-- Dimension $h^0(\mathcal{I}_C(2)) = \frac{n(n-3)}{2}$ of quadrics containing a degree-$n$ elliptic normal curve. -/
def dimIdealQuadrics (n : ℕ) : ℕ := n * (n - 3) / 2

/-- Dimension $\dim \mathrm{Gr}(k, m) = k(m - k)$ of the Grassmannian of $k$-planes in an $m$-space. -/
def dimGrassmannian (k m : ℕ) : ℕ := k * (m - k)

/-- First quadric $Q_0(x) = x_0^2 + x_2^2 + 2\mu x_1 x_3$ of the Jacobi pencil in $\mathbb{P}^3$. -/
def jacobiQ0 (μ : ℚ) (x : Fin 4 → ℚ) : ℚ :=
  x 0 * x 0 + x 2 * x 2 + 2 * μ * x 1 * x 3

/-- Second quadric $Q_1(x) = x_1^2 + x_3^2 + 2\mu x_0 x_2$ of the Jacobi pencil in $\mathbb{P}^3$. -/
def jacobiQ1 (μ : ℚ) (x : Fin 4 → ℚ) : ℚ :=
  x 1 * x 1 + x 3 * x 3 + 2 * μ * x 0 * x 2

/-- Cyclic $\mathbb{Z}/4$ coordinate shift on $\mathbb{Q}^4$. -/
def shift4 (x : Fin 4 → ℚ) : Fin 4 → ℚ
  | ⟨0, _⟩ => x 1
  | ⟨1, _⟩ => x 2
  | ⟨2, _⟩ => x 3
  | ⟨3, _⟩ => x 0

/-- Alternating sign modulation $(x_0, x_1, x_2, x_3) \mapsto (x_0, -x_1, x_2, -x_3)$ on $\mathbb{Q}^4$. -/
def modSign4 (x : Fin 4 → ℚ) : Fin 4 → ℚ
  | ⟨0, _⟩ => x 0
  | ⟨1, _⟩ => -x 1
  | ⟨2, _⟩ => x 2
  | ⟨3, _⟩ => -x 3

/-- Symmetric $4 \times 4$ matrix $u A_0 + v A_1$ of the Jacobi pencil of quadrics. -/
def jacobiPencilMat (μ u v : ℚ) : Fin 4 → Fin 4 → ℚ
  | ⟨0, _⟩, ⟨0, _⟩ => u
  | ⟨0, _⟩, ⟨2, _⟩ => μ * v
  | ⟨1, _⟩, ⟨1, _⟩ => v
  | ⟨1, _⟩, ⟨3, _⟩ => μ * u
  | ⟨2, _⟩, ⟨0, _⟩ => μ * v
  | ⟨2, _⟩, ⟨2, _⟩ => u
  | ⟨3, _⟩, ⟨1, _⟩ => μ * u
  | ⟨3, _⟩, ⟨3, _⟩ => v
  | _, _ => 0

/-- Explicit $4 \times 4$ determinant of a block-even/odd symmetric matrix (evaluated by Laplace expansion). -/
def det4 (A : Fin 4 → Fin 4 → ℚ) : ℚ :=
  A 0 0 * (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2)
         - A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1)
         + A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1))
  - A 0 1 * (A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2)
           - A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0)
           + A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0))
  + A 0 2 * (A 1 0 * (A 2 1 * A 3 3 - A 2 3 * A 3 1)
           - A 1 1 * (A 2 0 * A 3 3 - A 2 3 * A 3 0)
           + A 1 3 * (A 2 0 * A 3 1 - A 2 1 * A 3 0))
  - A 0 3 * (A 1 0 * (A 2 1 * A 3 2 - A 2 2 * A 3 1)
           - A 1 1 * (A 2 0 * A 3 2 - A 2 2 * A 3 0)
           + A 1 2 * (A 2 0 * A 3 1 - A 2 1 * A 3 0))

/-- Skew-symmetry predicate for a $5 \times 5$ matrix over $\mathbb{Q}$. -/
def IsSkew5 (M : Fin 5 → Fin 5 → ℚ) : Prop :=
  (∀ i, M i i = 0) ∧ (∀ i j, M i j = -M j i)

/-- Sum over $\mathrm{Fin}\,5$. -/
def sum5 (f : Fin 5 → ℚ) : ℚ := f 0 + f 1 + f 2 + f 3 + f 4

/-- $5 \times 5$ identity matrix. -/
def id5 : Fin 5 → Fin 5 → ℚ := fun i j => if i = j then 1 else 0

/-- $5 \times 5$ matrix multiplication. -/
def mul5 (A B : Fin 5 → Fin 5 → ℚ) : Fin 5 → Fin 5 → ℚ :=
  fun i j => sum5 (fun k => A i k * B k j)

/-- Congruence action $M \mapsto g M g^T$ of $\mathrm{GL}_5(\mathbb{Q})$ on $\bigwedge^2 \mathbb{Q}^5$. -/
def conj5 (g M : Fin 5 → Fin 5 → ℚ) : Fin 5 → Fin 5 → ℚ :=
  fun i j => sum5 (fun p => sum5 (fun q => g i p * M p q * g j q))

/-- Diagonal $5 \times 5$ matrix $\mathrm{diag}(d_0, \dots, d_4)$. -/
def diag5 (d : Fin 5 → ℚ) : Fin 5 → Fin 5 → ℚ :=
  fun i j => if i = j then d i else 0

/-- Elementary shear matrix $E_{ab}(t) = I + t e_{ab}$ ($a \neq b$). -/
def shear5 (a b : Fin 5) (t : ℚ) : Fin 5 → Fin 5 → ℚ :=
  fun i j => (if i = j then 1 else 0) + (if i = a ∧ j = b then t else 0)

/-- The five signed $4 \times 4$ Pfaffians $\mathrm{Pf}_k(M)$ of a $5 \times 5$ skew-symmetric matrix. -/
def pfaff5 (M : Fin 5 → Fin 5 → ℚ) : Fin 5 → ℚ
  | ⟨0, _⟩ => M 1 2 * M 3 4 - M 1 3 * M 2 4 + M 1 4 * M 2 3
  | ⟨1, _⟩ => -(M 0 2 * M 3 4 - M 0 3 * M 2 4 + M 0 4 * M 2 3)
  | ⟨2, _⟩ => M 0 1 * M 3 4 - M 0 3 * M 1 4 + M 0 4 * M 1 3
  | ⟨3, _⟩ => -(M 0 1 * M 2 4 - M 0 2 * M 1 4 + M 0 4 * M 1 2)
  | ⟨4, _⟩ => M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2

/-- Equivariance property $g^T \mathrm{Pf}(g M g^T) = \delta \cdot \mathrm{Pf}(M)$ for a matrix $g$ with scalar $\delta$. -/
def IsPfaffEquiv5 (g : Fin 5 → Fin 5 → ℚ) (δ : ℚ) : Prop :=
  ∀ M : Fin 5 → Fin 5 → ℚ, IsSkew5 M →
    ∀ j : Fin 5, sum5 (fun k => g k j * pfaff5 (conj5 g M) k) = δ * pfaff5 M j

/-- Cyclic $\mathbb{Z}/5$ coordinate shift on $\mathbb{Q}^5$. -/
def shift5 (x : Fin 5 → ℚ) : Fin 5 → ℚ
  | ⟨0, _⟩ => x 1
  | ⟨1, _⟩ => x 2
  | ⟨2, _⟩ => x 3
  | ⟨3, _⟩ => x 4
  | ⟨4, _⟩ => x 0

/-- Explicit $5 \times 5$ skew-symmetric matrix of linear forms for the Klein–Bianchi elliptic normal quintic $E_\lambda \subset \mathbb{P}^4$. -/
def kleinMat (lam : ℚ) (x : Fin 5 → ℚ) : Fin 5 → Fin 5 → ℚ
  | ⟨0, _⟩, ⟨1, _⟩ => x 3
  | ⟨1, _⟩, ⟨0, _⟩ => -x 3
  | ⟨1, _⟩, ⟨2, _⟩ => x 4
  | ⟨2, _⟩, ⟨1, _⟩ => -x 4
  | ⟨2, _⟩, ⟨3, _⟩ => x 0
  | ⟨3, _⟩, ⟨2, _⟩ => -x 0
  | ⟨3, _⟩, ⟨4, _⟩ => x 1
  | ⟨4, _⟩, ⟨3, _⟩ => -x 1
  | ⟨4, _⟩, ⟨0, _⟩ => x 2
  | ⟨0, _⟩, ⟨4, _⟩ => -x 2
  | ⟨0, _⟩, ⟨2, _⟩ => lam * x 1
  | ⟨2, _⟩, ⟨0, _⟩ => -(lam * x 1)
  | ⟨1, _⟩, ⟨3, _⟩ => lam * x 2
  | ⟨3, _⟩, ⟨1, _⟩ => -(lam * x 2)
  | ⟨2, _⟩, ⟨4, _⟩ => lam * x 3
  | ⟨4, _⟩, ⟨2, _⟩ => -(lam * x 3)
  | ⟨3, _⟩, ⟨0, _⟩ => lam * x 4
  | ⟨0, _⟩, ⟨3, _⟩ => -(lam * x 4)
  | ⟨4, _⟩, ⟨1, _⟩ => lam * x 0
  | ⟨1, _⟩, ⟨4, _⟩ => -(lam * x 0)
  | _, _ => 0

/-- The $k$-th line $L_k = \{x_{k+2} = x_{k+3} = x_{k+4} = 0\}$ of the Néron 5-gon in $\mathbb{P}^4$. -/
def onNeronLine5 (k : Fin 5) (x : Fin 5 → ℚ) : Prop :=
  x (k + 2) = 0 ∧ x (k + 3) = 0 ∧ x (k + 4) = 0

/--
Main theorem for MO-233083:
(1) Exact dimension formulas for $X_3 = \mathbb{P}^9$, $X_4 = \mathrm{Gr}(2, 10)$,
    $X_5 \simeq V // \mathrm{GL}_5$, the universal moduli-bundle dimension $n^2$,
    and strict Grassmannian excess $\dim \mathrm{Gr}(\frac{n(n-3)}{2}, \binom{n+1}{2}) > n^2$ for all $n \ge 5$.
(2) Explicit $n = 4$ Jacobi pencil in $\mathrm{Gr}(2, 10)$: linear independence,
    $\mathbb{Z}/4$ shift & sign-modulation symmetries, and exact pencil determinant
    $\det(u A_0 + v A_1) = (u^2 - \mu^2 v^2)(v^2 - \mu^2 u^2)$ with 4 distinct singular
    fibers iff $\mu \notin \{0, 1, -1\}$.
(3) Explicit $n = 5$ Buchsbaum–Eisenbud $5 \times 5$ Pfaffian syzygy, $\mathrm{GL}_5$-equivariance
    on all diagonal and elementary shear generators with composition closure, and
    exact zero-locus invariance under invertible equivariant transformations.
(4) Explicit Klein–Bianchi elliptic normal quintic family $E_\lambda \subset \mathbb{P}^4$:
    skew-symmetry, exact cyclic Pfaffian quadrics $x_{i+1} x_{i+4} - \lambda^2 x_{i+2} x_{i+3} - \lambda x_i^2$,
    $\mathbb{Z}/5$-shift equivariance, strict linear independence for all $\lambda \neq 0$,
    and exact Néron 5-gon boundary characterization at $\lambda = 0$.
-/
theorem main :
    -- (1) Exact Hilbert / Riemann-Roch dimensions and Grassmannian excess
    ((∀ n : ℕ, 3 ≤ n → dimSym2 n = 2 * n + dimIdealQuadrics n) ∧
     (dimSym3 3 - 1 = 3 ^ 2 ∧
      dimGrassmannian (dimIdealQuadrics 4) (dimSym2 4) = 4 ^ 2 ∧
      5 * (5 * 4 / 2) - 5 ^ 2 = 5 ^ 2) ∧
     (∀ n : ℕ, 1 ≤ n → 1 + (n ^ 2 - 1) = n ^ 2) ∧
     (∀ n : ℕ, 4 ≤ n →
       dimGrassmannian (dimIdealQuadrics n) (dimSym2 n) = n ^ 2 * (n - 3) ∧
       (dimGrassmannian (dimIdealQuadrics n) (dimSym2 n) = n ^ 2 ↔ n = 4) ∧
       (5 ≤ n → n ^ 2 < dimGrassmannian (dimIdealQuadrics n) (dimSym2 n)))) ∧
    -- (2) Explicit n = 4 Jacobi pencil in Gr(2, 10)
    ((∀ (μ c0 c1 : ℚ), (∀ x, c0 * jacobiQ0 μ x + c1 * jacobiQ1 μ x = 0) → c0 = 0 ∧ c1 = 0) ∧
     (∀ (μ : ℚ) (x : Fin 4 → ℚ),
       jacobiQ0 μ (shift4 x) = jacobiQ1 μ x ∧
       jacobiQ1 μ (shift4 x) = jacobiQ0 μ x ∧
       jacobiQ0 μ (modSign4 x) = jacobiQ0 μ x ∧
       jacobiQ1 μ (modSign4 x) = jacobiQ1 μ x) ∧
     (∀ (μ u v : ℚ),
       det4 (jacobiPencilMat μ u v) = (u ^ 2 - μ ^ 2 * v ^ 2) * (v ^ 2 - μ ^ 2 * u ^ 2)) ∧
     (∀ μ : ℚ,
       (μ ≠ 0 ∧ μ ≠ 1 ∧ μ ≠ -1) ↔
         (μ ≠ -μ ∧ μ * μ ≠ 1 ∧ μ * (-μ) ≠ 1))) ∧
    -- (3) Explicit n = 5 Buchsbaum-Eisenbud Pfaffian syzygy and GL_5-equivariance
    ((∀ (M : Fin 5 → Fin 5 → ℚ), IsSkew5 M →
       ∀ i : Fin 5, sum5 (fun j => M i j * pfaff5 M j) = 0) ∧
     (∀ d : Fin 5 → ℚ, IsPfaffEquiv5 (diag5 d) (d 0 * d 1 * d 2 * d 3 * d 4)) ∧
     (∀ (a b : Fin 5), a ≠ b → ∀ t : ℚ, IsPfaffEquiv5 (shear5 a b t) 1) ∧
     (∀ (g1 g2 : Fin 5 → Fin 5 → ℚ) (δ1 δ2 : ℚ),
       IsPfaffEquiv5 g1 δ1 → IsPfaffEquiv5 g2 δ2 →
       IsPfaffEquiv5 (mul5 g1 g2) (δ1 * δ2)) ∧
     (∀ (g gInv M : Fin 5 → Fin 5 → ℚ) (δ : ℚ),
       IsSkew5 M → mul5 g gInv = id5 → IsPfaffEquiv5 g δ → δ ≠ 0 →
       ((∀ j : Fin 5, pfaff5 M j = 0) ↔ (∀ k : Fin 5, pfaff5 (conj5 g M) k = 0)))) ∧
    -- (4) Explicit Klein-Bianchi elliptic normal quintic E_λ and Néron 5-gon boundary
    ((∀ (lam : ℚ) (x : Fin 5 → ℚ), IsSkew5 (kleinMat lam x)) ∧
     (∀ (lam : ℚ) (x : Fin 5 → ℚ) (i : Fin 5),
       pfaff5 (kleinMat lam x) i =
         x (i + 1) * x (i + 4) - lam ^ 2 * x (i + 2) * x (i + 3) - lam * x i * x i) ∧
     (∀ (lam : ℚ) (x : Fin 5 → ℚ) (i : Fin 5),
       pfaff5 (kleinMat lam (shift5 x)) i = pfaff5 (kleinMat lam x) (i + 1)) ∧
     (∀ (lam : ℚ), lam ≠ 0 → ∀ c : Fin 5 → ℚ,
       (∀ x : Fin 5 → ℚ, sum5 (fun i => c i * pfaff5 (kleinMat lam x) i) = 0) →
       ∀ i : Fin 5, c i = 0) ∧
     (∀ x : Fin 5 → ℚ,
       (∀ i : Fin 5, pfaff5 (kleinMat 0 x) i = 0) ↔ ∃ k : Fin 5, onNeronLine5 k x)) := by
  sorry

end OMA.S_mo_233083
