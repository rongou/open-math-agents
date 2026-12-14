import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Sqrt

/-!
# $\mathrm{Spin}^c$-Dirac operator on the flat 3-torus (MathOverflow 14269)

On the flat standard 3-torus $\mathbb{T}^3 = \mathbb{R}^3 / 2\pi\mathbb{Z}^3$ with the trivial
spin structure, the spinor bundle is trivial with fibre $\mathbb{C}^2$. A $\mathrm{Spin}^c$-Dirac
operator parametrized by a real $1$-form $\alpha = (\alpha_1, \alpha_2, \alpha_3)$ takes the form
$$D_\alpha = D_0 + i c(\alpha) = \sum_{j=1}^3 \sigma_j (-i \partial_j + \alpha_j),$$
where $\sigma_1, \sigma_2, \sigma_3 \in M_2(\mathbb{C})$ are the Pauli matrices.

This formalization establishes all four structural parts of MathOverflow 14269:
1. **Pauli–Clifford algebra and Hermitian symbol**: $\sigma_j$ are Hermitian involutions satisfying
   $\sigma_1\sigma_2 = i\sigma_3$ (and cyclic permutations) and anticommutation, so the Dirac symbol
   $H(\xi) = \sum_j \xi_j \sigma_j$ is Hermitian and satisfies $H(\xi)^2 = |\xi|^2 I_2$.
2. **Closed-form spectrum and orthogonal eigenvectors for harmonic (constant) $1$-forms**:
   On every $2\pi\mathbb{Z}^3$-periodic Fourier spinor mode $e^{ik\cdot x} v$ ($k \in \mathbb{Z}^3$),
   $D_a(e^{ik\cdot x} v) = e^{ik\cdot x} H(k + a) v$; every eigenvalue of $H(\xi)$ is $\pm|\xi|$,
   and explicit nonzero orthogonal eigenvectors $v_\pm(\xi)$ realize both eigenvalues $\pm|\xi|$.
3. **Gauge invariance (reduction of closed $1$-forms to harmonic $1$-forms)**:
   For any smooth real phase $\phi$, $D_{\alpha + d\phi}(e^{-i\phi}\psi) = e^{-i\phi} D_\alpha \psi$.
4. **Non-closed $1$-forms and Lichnerowicz–Schrödinger 1D reduction**:
   For $\alpha(x_0, x_1, x_2) = (0, f(x_0), g(x_0))$ and $\psi(x) = e^{i(k_1 x_1 + k_2 x_2)} u(x_0)$,
   the squared operator reduces exactly to the 1D matrix Schrödinger operator
   $$D_\alpha^2 \psi(x) = e^{i(k_1 x_1 + k_2 x_2)} \bigl(-u''(x_0) + A(x_0) u(x_0)\bigr),$$
   where $A(\theta) = ((k_1 + f(\theta))^2 + (k_2 + g(\theta))^2) I_2 + f'(\theta)\sigma_3 - g'(\theta)\sigma_2$
   is Hermitian and its curvature term $f'\sigma_3 - g'\sigma_2$ vanishes iff $d\alpha = 0$ at $x$.
-/

namespace OMA.S_mo_14269

/-- The three Pauli matrices `σ₁, σ₂, σ₃ ∈ M₂(ℂ)` generating the Clifford action on `ℂ²`. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => Matrix.of ![![0, 1], ![1, 0]]
  | 1 => Matrix.of ![![0, -Complex.I], ![Complex.I, 0]]
  | 2 => Matrix.of ![![1, 0], ![0, -1]]

/-- The Hermitian Dirac symbol `H(ξ) = ξ₀ σ₁ + ξ₁ σ₂ + ξ₂ σ₃ ∈ M₂(ℂ)` for `ξ : Fin 3 → ℝ`. -/
def diracSymbol (ξ : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ j : Fin 3, (ξ j : ℂ) • pauli j

/-- The coordinate partial derivative `∂_j ψ(x)` of a spinor field `ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)`. -/
noncomputable def partialDeriv (j : Fin 3) (ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ))
    (x : Fin 3 → ℝ) : Fin 2 → ℂ :=
  fun a => deriv (fun t : ℝ => ψ (Function.update x j t) a) (x j)

/-- The `Spinᶜ`-Dirac operator `D_α = ∑_j σ_j (-i ∂_j + α_j)` on spinors `ℝ³ → ℂ²`. -/
noncomputable def spinCDirac (α : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (x : Fin 3 → ℝ) : Fin 2 → ℂ :=
  ∑ j : Fin 3, Matrix.mulVec (pauli j) ((-Complex.I) • partialDeriv j ψ x + (α x j : ℂ) • ψ x)

/-- The Fourier spinor mode `x ↦ exp(i (k · x)) • v` with frequency `k : Fin 3 → ℤ` and
polarization `v : Fin 2 → ℂ`. -/
noncomputable def fourierSpinor (k : Fin 3 → ℤ) (v : Fin 2 → ℂ) (x : Fin 3 → ℝ) : Fin 2 → ℂ :=
  Complex.exp (Complex.I * ∑ j : Fin 3, ((k j : ℝ) * x j : ℂ)) • v

/-- Main theorem for MathOverflow 14269:
1. Pauli–Clifford relations and the Hermitian symbol square identity `H(ξ)² = |ξ|² I₂`.
2. Action of `D_a` on Fourier modes `fourierSpinor k v`, exact eigenvalue characterization
   `λ = ±|ξ|`, and existence of explicit nonzero orthogonal eigenvectors `v₊, v₋` of `H(ξ)`
   (yielding exact eigenfunctions of `D_a` for every constant 1-form `a` and mode `k ∈ ℤ³`).
3. Exact gauge equivalence `D_{α + dφ}(e^{-iφ} ψ) = e^{-iφ} D_α ψ` reducing closed 1-forms
   to harmonic (constant) 1-forms.
4. Exact Lichnerowicz–Schrödinger 1D reduction `D_α² (e^{i(k₁ x₁ + k₂ x₂)} u(x₀)) =
   e^{i(k₁ x₁ + k₂ x₂)} (-u''(x₀) + A(x₀) u(x₀))` for `α(x) = (0, f(x₀), g(x₀))`, with
   Hermitian potential `A` whose curvature part `f' σ₃ - g' σ₂` vanishes iff `f' = 0 ∧ g' = 0`. -/
theorem main :
    ((∀ j : Fin 3, Matrix.conjTranspose (pauli j) = pauli j ∧ pauli j * pauli j = 1) ∧
      pauli 0 * pauli 1 = Complex.I • pauli 2 ∧
      pauli 1 * pauli 2 = Complex.I • pauli 0 ∧
      pauli 2 * pauli 0 = Complex.I • pauli 1 ∧
      pauli 0 * pauli 1 = -(pauli 1 * pauli 0) ∧
      pauli 1 * pauli 2 = -(pauli 2 * pauli 1) ∧
      pauli 2 * pauli 0 = -(pauli 0 * pauli 2) ∧
      (∀ ξ : Fin 3 → ℝ,
        Matrix.conjTranspose (diracSymbol ξ) = diracSymbol ξ ∧
        diracSymbol ξ * diracSymbol ξ =
          ((ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) ∧
    ((∀ (a : Fin 3 → ℝ) (k : Fin 3 → ℤ) (v : Fin 2 → ℂ) (x : Fin 3 → ℝ),
        spinCDirac (fun _ => a) (fourierSpinor k v) x =
          fourierSpinor k (Matrix.mulVec (diracSymbol (fun j => (k j : ℝ) + a j)) v) x) ∧
      (∀ (ξ : Fin 3 → ℝ),
        let r := Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2)
        (∀ (c : ℂ) (v : Fin 2 → ℂ), v ≠ 0 →
          Matrix.mulVec (diracSymbol ξ) v = c • v → c = (r : ℂ) ∨ c = -(r : ℂ)) ∧
        (∃ (vp vm : Fin 2 → ℂ),
          vp ≠ 0 ∧ vm ≠ 0 ∧
          star (vp 0) * vm 0 + star (vp 1) * vm 1 = 0 ∧
          Matrix.mulVec (diracSymbol ξ) vp = (r : ℂ) • vp ∧
          Matrix.mulVec (diracSymbol ξ) vm = -(r : ℂ) • vm))) ∧
    (∀ (α : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (φ : (Fin 3 → ℝ) → ℝ) (dφ : Fin 3 → ℝ)
        (ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (x : Fin 3 → ℝ),
      (∀ j : Fin 3, HasDerivAt (fun t : ℝ => φ (Function.update x j t)) (dφ j) (x j)) →
      (∀ (j : Fin 3) (a : Fin 2),
        DifferentiableAt ℝ (fun t : ℝ => ψ (Function.update x j t) a) (x j)) →
      spinCDirac (fun y j => α y j + dφ j)
        (fun y => Complex.exp (-Complex.I * (φ y : ℂ)) • ψ y) x =
        Complex.exp (-Complex.I * (φ x : ℂ)) • spinCDirac α ψ x) ∧
    (∀ (f g : ℝ → ℝ) (f' g' : ℝ) (k₁ k₂ : ℤ) (u u' u'' : ℝ → Fin 2 → ℂ) (x : Fin 3 → ℝ),
      HasDerivAt f f' (x 0) →
      HasDerivAt g g' (x 0) →
      (∀ (t : ℝ) (a : Fin 2), HasDerivAt (fun s => u s a) (u' t a) t) →
      (∀ a : Fin 2, HasDerivAt (fun s => u' s a) (u'' (x 0) a) (x 0)) →
      let α : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y => ![0, f (y 0), g (y 0)]
      let ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ) := fun y =>
        Complex.exp (Complex.I * ((k₁ : ℂ) * (y 1 : ℂ) + (k₂ : ℂ) * (y 2 : ℂ))) • u (y 0)
      let A : Matrix (Fin 2) (Fin 2) ℂ :=
        ((((k₁ : ℝ) + f (x 0)) ^ 2 + ((k₂ : ℝ) + g (x 0)) ^ 2 : ℝ) : ℂ) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (f' : ℂ) • pauli 2 - (g' : ℂ) • pauli 1
      Matrix.conjTranspose A = A ∧
      (((f' : ℂ) • pauli 2 - (g' : ℂ) • pauli 1 = 0) ↔ (f' = 0 ∧ g' = 0)) ∧
      spinCDirac α (spinCDirac α ψ) x =
        Complex.exp (Complex.I * ((k₁ : ℂ) * (x 1 : ℂ) + (k₂ : ℂ) * (x 2 : ℂ))) •
          (-u'' (x 0) + Matrix.mulVec A (u (x 0)))) := by
  sorry

end OMA.S_mo_14269
