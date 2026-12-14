import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Polynomial.Derivative

namespace OMA.S_mo_423253

/-- Probabilists' Hermite polynomials `H_m(X) ∈ ℝ[X]`, defined by
`H_0 = 1`, `H_1 = X`, and `H_{m+2} = X H_{m+1} - (m + 1) H_m`. -/
noncomputable def hermitePoly : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | m + 2 =>
      Polynomial.X * hermitePoly (m + 1) -
        Polynomial.C ((m + 1 : ℕ) : ℝ) * hermitePoly m

/-- Scaled Hermite polynomial `H_m(√α X) ∈ ℝ[X]` for the Gaussian measure with
potential `V_α(x) = (α / 2) x^2` (Bakry–Émery curvature `α > 0`). -/
noncomputable def scaledHermitePoly (α : ℝ) (m : ℕ) : Polynomial ℝ :=
  (hermitePoly m).comp (Polynomial.C (Real.sqrt α) * Polynomial.X)

/-- One-dimensional Witten Laplacian `L_α p = p'' - α X p'` associated with the
Gaussian potential `V_α(x) = (α / 2) x^2`. -/
noncomputable def wittenLaplacian1D (α : ℝ) (p : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.derivative (Polynomial.derivative p) -
    Polynomial.C α * Polynomial.X * Polynomial.derivative p

/-- The `k`-th eigenvalue `λ_k` (`0 = λ_0 < λ_1 ≤ λ_2 ≤ ⋯`, counted with multiplicity)
of the `n`-dimensional standard Gaussian Witten Laplacian `Δ_γ f = Δ f - ⟨x, ∇ f⟩`,
characterized as the least integer `m` such that `k < Nat.choose (m + n) n`. -/
noncomputable def gaussianEigenvalue (n k : ℕ) : ℕ :=
  sInf { m : ℕ | k < Nat.choose (m + n) n }

/-- Eigenvalue analysis of the Gaussian / Bakry–Émery Witten Laplacian `Δ_μ f = Δ f - ⟨∇V, ∇f⟩`:
1. Exact eigenfunctions: scaled Hermite polynomials `H_m(√α X)` have degree `m`, are nonzero,
   and their `n`-dimensional tensor products are eigenfunctions of the scaled Gaussian Witten
   Laplacian with eigenvalue `α ∑_i m_i`.
2. Exact multiplicity counting and sharp two-sided Weyl bounds in the `n`-dimensional Gaussian
   case (`c = 1`): the number of eigenvalues `≤ M` is `Nat.choose (M + n) n`, and for all
   `n ≥ 1` and `k ∈ ℕ`,
   `λ_k^n ≤ n! · k < (λ_k + n)^n` and `λ_k ≤ (n! · k)^(1/n) < λ_k + n`.
3. Curvature-only impossibility and `λ_1`-normalized upper bound: under `∇²V ≥ c I_n` alone,
   scaling `α ≥ c` makes `λ_k(α) = α λ_k` arbitrarily large (no upper bound from `k, n, c`
   alone), whereas normalizing by `λ_1(α) = α` yields `λ_k(α) ≤ λ_1(α) (n! · k)^(1/n)`.
4. Bakry–Émery commutator `[L_α, ∂_X] = α ∂_X` and sharp spectral gap `lam = α · deg(p) ≥ α`
   for every nonconstant eigenpolynomial `p`. -/
theorem main :
    (∀ (α : ℝ), 0 < α →
      (∀ m : ℕ,
        scaledHermitePoly α m ≠ 0 ∧
        (scaledHermitePoly α m).natDegree = m ∧
        wittenLaplacian1D α (scaledHermitePoly α m) =
          -Polynomial.C (α * (m : ℝ)) * scaledHermitePoly α m) ∧
      (∀ (n : ℕ) (m : Fin n → ℕ) (x : Fin n → ℝ),
        ∑ i : Fin n,
          Polynomial.eval (x i) (wittenLaplacian1D α (scaledHermitePoly α (m i))) *
            ∏ j ∈ Finset.univ.erase i, Polynomial.eval (x j) (scaledHermitePoly α (m j)) =
          -(α * ∑ i : Fin n, (m i : ℝ)) *
            ∏ i : Fin n, Polynomial.eval (x i) (scaledHermitePoly α (m i)))) ∧
    (∀ (n : ℕ), 1 ≤ n →
      (∀ M : ℕ,
        Fintype.card { m : Fin n → Fin (M + 1) // ∑ i : Fin n, (m i : ℕ) ≤ M } =
          Nat.choose (M + n) n) ∧
      gaussianEigenvalue n 0 = 0 ∧
      gaussianEigenvalue n 1 = 1 ∧
      (∀ k M : ℕ, gaussianEigenvalue n k ≤ M ↔ k < Nat.choose (M + n) n) ∧
      (∀ k : ℕ,
        (gaussianEigenvalue n k) ^ n ≤ Nat.factorial n * k ∧
        Nat.factorial n * k < (gaussianEigenvalue n k + n) ^ n ∧
        (gaussianEigenvalue n k : ℝ) ≤
          ((Nat.factorial n : ℝ) * (k : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) ∧
        ((Nat.factorial n : ℝ) * (k : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) <
          (gaussianEigenvalue n k : ℝ) + (n : ℝ))) ∧
    (∀ (n : ℕ), 1 ≤ n →
      (∀ (c : ℝ) (k : ℕ) (B : ℝ), 0 < c → 1 ≤ k →
        ∃ α : ℝ, c ≤ α ∧ B < α * (gaussianEigenvalue n k : ℝ)) ∧
      (∀ (α : ℝ) (k : ℕ), 0 < α →
        α * (gaussianEigenvalue n k : ℝ) ≤
          (α * (gaussianEigenvalue n 1 : ℝ)) *
            ((Nat.factorial n : ℝ) * (k : ℝ)) ^ ((1 : ℝ) / (n : ℝ)))) ∧
    (∀ (α : ℝ) (p : Polynomial ℝ),
      wittenLaplacian1D α (Polynomial.derivative p) -
        Polynomial.derivative (wittenLaplacian1D α p) =
        Polynomial.C α * Polynomial.derivative p) ∧
    (∀ (α lam : ℝ) (p : Polynomial ℝ), 0 < α → 1 ≤ p.natDegree →
      wittenLaplacian1D α p = -Polynomial.C lam * p →
      lam = α * (p.natDegree : ℝ) ∧ α ≤ lam) := by
  sorry

end OMA.S_mo_423253
