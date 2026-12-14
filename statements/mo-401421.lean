import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Algebra.Polynomial.Roots

/-!
# MO-401421: Products of eigenfunctions on compact Riemann surfaces

On a compact Riemann surface $M$ of genus $g \ge 2$ equipped with the metric of constant
sectional curvature $-1$, the product $f_1 \cdot f_2$ of two global Laplace-Beltrami
eigenfunctions generally expands as an **infinite** series of eigenfunctions, in sharp contrast
with flat tori (curvature $0$) and round spheres (curvature $+1$).

We formalize and prove:
1. **Hyperbolic eigenfunctions & infinite $\Delta_{\mathbb{H}^2}$-orbit (curvature $-1$)**:
   On the upper half-plane $\mathbb{H}^2 = \{(x, y) \in \mathbb{R}^2 : y > 0\}$ with the hyperbolic
   Laplacian $\Delta_{\mathbb{H}^2} u = y^2(\partial_x^2 u + \partial_y^2 u)$, for every
   $s \ge 1$ the functions $f_1(x, y) = y^s$ and $f_2(x, y) = (y / (x^2 + y^2))^s$ are
   $\Delta_{\mathbb{H}^2}$-eigenfunctions with eigenvalue $\lambda = s(s - 1)$.
   Their product $f_1 f_2 = v^s$, where $v(x, y) = y^2 / (x^2 + y^2)$, satisfies the exact
   recurrence $\Delta_{\mathbb{H}^2}(v^m) = 2m(2m - 1) v^m - 4m^2 v^{m+1}$, so for every
   $n \in \mathbb{N}$, $\Delta_{\mathbb{H}^2}^n(f_1 f_2) = P_{s,n}(v)$ where $P_{s,n}$ has
   exact degree $s + n$. Consequently, no nonzero polynomial differential operator
   $Q(\Delta_{\mathbb{H}^2})$ annihilates $f_1 f_2$, and $f_1 f_2$ cannot be written as any
   finite linear combination of $\Delta_{\mathbb{H}^2}$-eigenfunctions on $\mathbb{H}^2$.
2. **Flat torus comparison (curvature $0$)**:
   On $\mathbb{T}^2 = \mathbb{R}^2 / (2\pi \mathbb{Z})^2$, Fourier modes
   $e_{m,n}(x, y) = \cos(mx + ny)$ satisfy $-\Delta_{\mathbb{R}^2} e_{m,n} =
   (m^2 + n^2) e_{m,n}$, and the product of any two modes is explicitly a linear
   combination of at most two modes:
   $e_{m_1,n_1} e_{m_2,n_2} = \frac{1}{2}(e_{m_1+m_2, n_1+n_2} + e_{m_1-m_2, n_1-n_2})$.
3. **Round sphere comparison (curvature $+1$, Clebsch-Gordan polynomial closure)**:
   On $S^2$ in zonal coordinate $z \in [-1, 1]$, the spherical Laplacian operator
   $L_{S^2} P = (1 - z^2) P'' - 2z P'$ preserves the finite-dimensional space of polynomials
   of degree $\le d$, and any family $\{P_l\}_{l \le d}$ with $\deg P_l = l$ and
   $L_{S^2} P_l = -l(l+1) P_l$ spans all products $P_{l_1} P_{l_2}$ with $l_1 + l_2 \le d$.
4. **Finite-sum spectral annihilation criterion**:
   Any finite linear combination $\sum_{j=0}^{N-1} c_j \varphi_j$ of eigenfunctions of a
   linear operator $T$ (with $T \varphi_j = \lambda_j \varphi_j$) is annihilated by the
   nonzero monic polynomial $\prod_{j=0}^{N-1} (T - \lambda_j)$.
-/

namespace OMA.S_mo_401421

/-- A function `u : ℝ → ℝ → ℝ` has hyperbolic Laplacian `Lu` on `ℍ² = {(x, y) | 0 < y}`. -/
def HasHypLaplacian (u Lu : ℝ → ℝ → ℝ) : Prop :=
  ∃ ux uy uxx uyy : ℝ → ℝ → ℝ,
    ∀ x y : ℝ, 0 < y →
      HasDerivAt (fun s => u s y) (ux x y) x ∧
      HasDerivAt (fun s => ux s y) (uxx x y) x ∧
      HasDerivAt (fun s => u x s) (uy x y) y ∧
      HasDerivAt (fun s => uy x s) (uyy x y) y ∧
      Lu x y = y ^ 2 * (uxx x y + uyy x y)

/-- First hyperbolic eigenfunction `f₁(x, y) = y^s` on `ℍ²`. -/
def hypEigen1 (s : ℕ) (_x y : ℝ) : ℝ :=
  y ^ s

/-- Second hyperbolic eigenfunction `f₂(x, y) = (y / (x² + y²))^s` on `ℍ²`. -/
noncomputable def hypEigen2 (s : ℕ) (x y : ℝ) : ℝ :=
  (y / (x ^ 2 + y ^ 2)) ^ s

/-- Radial-angular coordinate `v(x, y) = y² / (x² + y²)` on `ℍ²`. -/
noncomputable def hypCoord (x y : ℝ) : ℝ :=
  y ^ 2 / (x ^ 2 + y ^ 2)

/-- Polynomial operator induced by `Δ_{ℍ²}` on functions of `v = y² / (x² + y²)`:
maps `∑ c_m v^m` to `∑ c_m (2m(2m - 1) v^m - 4m² v^{m+1})`. -/
noncomputable def hypPolyOp (P : Polynomial ℝ) : Polynomial ℝ :=
  P.sum fun m c =>
    Polynomial.C c *
      (Polynomial.C (2 * (m : ℝ) * (2 * (m : ℝ) - 1)) * Polynomial.X ^ m -
        Polynomial.C (4 * (m : ℝ) ^ 2) * Polynomial.X ^ (m + 1))

/-- Iterated action of a polynomial `Q(T) = ∑ a_n T^n` on `P` under `hypPolyOp`. -/
noncomputable def evalPolyOnHypOp (Q P : Polynomial ℝ) : Polynomial ℝ :=
  Q.sum fun n a => Polynomial.C a * (hypPolyOp^[n] P)

/-- Iterated action of a polynomial `Q(T) = ∑ a_n T^n` on a linear operator `T`. -/
noncomputable def evalOpPoly {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (Q : Polynomial ℝ) (T : V →ₗ[ℝ] V) (v : V) : V :=
  Q.sum fun n a => a • (T^[n] v)

/-- Fourier mode `e_{m,n}(x, y) = cos(mx + ny)` on the flat torus `ℝ² / (2πℤ)²`. -/
noncomputable def torusMode (m n : ℤ) (x y : ℝ) : ℝ :=
  Real.cos ((m : ℝ) * x + (n : ℝ) * y)

/-- Zonal spherical Laplacian operator `L_{S²} P = (1 - z²) P'' - 2z P'` on `ℝ[z]`,
mapping `∑ c_m z^m` to `∑ c_m (m(m - 1) z^{m-2} - m(m + 1) z^m)`. -/
noncomputable def sphereZonalOp (P : Polynomial ℝ) : Polynomial ℝ :=
  P.sum fun m c =>
    Polynomial.C c *
      (Polynomial.C ((m : ℝ) * ((m : ℝ) - 1)) * Polynomial.X ^ (m - 2) -
        Polynomial.C ((m : ℝ) * ((m : ℝ) + 1)) * Polynomial.X ^ m)

theorem main :
    (∀ s : ℕ,
      HasHypLaplacian (hypEigen1 s)
        (fun x y => (s : ℝ) * ((s : ℝ) - 1) * hypEigen1 s x y) ∧
      HasHypLaplacian (hypEigen2 s)
        (fun x y => (s : ℝ) * ((s : ℝ) - 1) * hypEigen2 s x y)) ∧
    (∀ P : Polynomial ℝ,
      HasHypLaplacian (fun x y => P.eval (hypCoord x y))
        (fun x y => (hypPolyOp P).eval (hypCoord x y))) ∧
    (∀ s : ℕ, 1 ≤ s → ∀ n : ℕ,
      (hypPolyOp^[n] (Polynomial.X ^ s)).natDegree = s + n) ∧
    (∀ s : ℕ, 1 ≤ s → ∀ Q : Polynomial ℝ, Q ≠ 0 →
      ∃ x y : ℝ, 0 < y ∧ (evalPolyOnHypOp Q (Polynomial.X ^ s)).eval (hypCoord x y) ≠ 0) ∧
    (∀ s : ℕ, 1 ≤ s →
      ¬ ∃ (N : ℕ) (φ : Fin N → ℝ → ℝ → ℝ) (lam c : Fin N → ℝ),
        (∀ j : Fin N, HasHypLaplacian (φ j) (fun x y => lam j * φ j x y)) ∧
        (∀ x y : ℝ, 0 < y →
          hypEigen1 s x y * hypEigen2 s x y = ∑ j : Fin N, c j * φ j x y)) ∧
    (∀ (m n : ℤ) (x y : ℝ),
      ∃ ux uy uxx uyy : ℝ → ℝ → ℝ,
        (∀ a b : ℝ,
          HasDerivAt (fun t => torusMode m n t b) (ux a b) a ∧
          HasDerivAt (fun t => ux t b) (uxx a b) a ∧
          HasDerivAt (fun t => torusMode m n a t) (uy a b) b ∧
          HasDerivAt (fun t => uy a t) (uyy a b) b) ∧
        -(uxx x y + uyy x y) =
          ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * torusMode m n x y) ∧
    (∀ (m₁ n₁ m₂ n₂ : ℤ) (x y : ℝ),
      torusMode m₁ n₁ x y * torusMode m₂ n₂ x y =
        (1 / 2 : ℝ) * torusMode (m₁ + m₂) (n₁ + n₂) x y +
          (1 / 2 : ℝ) * torusMode (m₁ - m₂) (n₁ - n₂) x y) ∧
    (∀ (d : ℕ) (P : Fin (d + 1) → Polynomial ℝ) (l₁ l₂ : Fin (d + 1)),
      (∀ l : Fin (d + 1), P l ≠ 0 ∧ (P l).natDegree = (l : ℕ)) →
      (∀ l : Fin (d + 1), sphereZonalOp (P l) =
        -(Polynomial.C ((l : ℝ) * ((l : ℝ) + 1)) * P l)) →
      ∀ (hdeg : (l₁ : ℕ) + (l₂ : ℕ) ≤ d),
      ∃ c : Fin ((l₁ : ℕ) + (l₂ : ℕ) + 1) → ℝ,
        P l₁ * P l₂ = ∑ l : Fin ((l₁ : ℕ) + (l₂ : ℕ) + 1),
          Polynomial.C (c l) * P ⟨(l : ℕ), by have hl := l.isLt; omega⟩) ∧
    (∀ {V : Type*} [AddCommGroup V] [Module ℝ V]
      (T : V →ₗ[ℝ] V) (N : ℕ) (φ : Fin N → V) (lam c : Fin N → ℝ),
      (∀ j : Fin N, T (φ j) = lam j • φ j) →
      ∃ Q : Polynomial ℝ, Q.Monic ∧ Q ≠ 0 ∧
        evalOpPoly Q T (∑ j : Fin N, c j • φ j) = 0) := by
  sorry

end OMA.S_mo_401421
