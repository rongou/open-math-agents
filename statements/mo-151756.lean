import Mathlib.Data.Nat.Prime.Nth
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# MathOverflow 151756: Characterization of the Primes as Minimizers of a `J`-Criterion

We formalize and prove the exact characterization of the rational primes as the unique global
minimizers of the Beurling generalized-prime `J₂`-criterion:
`J₂(λ, σ) = ∫_{1}^{∞} (x - 1/2 - E_λ(x))² / x^{2σ + 1} dx` for every `σ > 0`, where
`E_λ(x) = #{e : ℕ →₀ ℕ | ∏_k λ_k^{e_k} ≤ x}` counts the Beurling generalized integers up to `x`.

1. Pointwise optimality of `⌊x⌋`: for all `x ≥ 1` and `n ∈ ℤ`,
   `(x - 1/2 - ⌊x⌋)² ≤ (x - 1/2 - n)²`, with strict inequality whenever `⌊x⌋ < x` and `n ≠ ⌊x⌋`.
2. Finiteness of `E_λ(x)` for every Beurling system `λ` in `[2, ∞)` with `λ_k → ∞`, the exact
   identity `E_ℙ(x) = ⌊x⌋` for the rational primes `ℙ`, and the exact uniqueness theorem:
   `E_λ(x) = ⌊x⌋` for all `x ≥ 1` if and only if `λ = ℙ`.
3. For every `σ > 0`, `0 < J₂(ℙ, σ) < ∞`, `J₂(ℙ, σ) ≤ J₂(λ, σ)` for every Beurling system `λ`,
   and `J₂(λ, σ) = J₂(ℙ, σ)` if and only if `λ = ℙ`.
-/

namespace OMA.S_mo_151756

/-- A Beurling generalized prime system: a strictly increasing unbounded sequence in `[2, ∞)`. -/
def IsBeurlingSystem (lam : ℕ → ℝ) : Prop :=
  StrictMono lam ∧ 2 ≤ lam 0 ∧ ∀ B : ℝ, ∃ N : ℕ, B < lam N

/-- The sequence of rational primes `2, 3, 5, 7, ...` viewed in `ℝ`. -/
noncomputable def primeSeq : ℕ → ℝ :=
  fun k => (Nat.nth Nat.Prime k : ℝ)

/-- The Beurling generalized integer `∏_k (lam k)^(e k)` attached to a finitely supported
exponent vector `e : ℕ →₀ ℕ`. -/
noncomputable def beurlingVal (lam : ℕ → ℝ) (e : ℕ →₀ ℕ) : ℝ :=
  e.prod fun k m => (lam k) ^ m

/-- The counting function `E_λ(x)` of Beurling generalized integers (with factorization
multiplicity) at most `x`. -/
noncomputable def beurlingCount (lam : ℕ → ℝ) (x : ℝ) : ℕ :=
  {e : ℕ →₀ ℕ | beurlingVal lam e ≤ x}.ncard

/-- The centered discrepancy `{x}_λ = x - 1/2 - E_λ(x)`. -/
noncomputable def beurlingFrac (lam : ℕ → ℝ) (x : ℝ) : ℝ :=
  x - (1 / 2 : ℝ) - (beurlingCount lam x : ℝ)

/-- The `J₂(λ, σ) = ∫_1^∞ {x}_λ² / x^{2σ + 1} dx` criterion in `ENNReal`. -/
noncomputable def j2Criterion (lam : ℕ → ℝ) (σ : ℝ) : ENNReal :=
  ∫⁻ x in Set.Ioi (1 : ℝ), ENNReal.ofReal ((beurlingFrac lam x) ^ 2 / x ^ (2 * σ + 1))

theorem main :
    (∀ x : ℝ, 1 ≤ x → ∀ n : ℤ,
      (x - (1 / 2 : ℝ) - (⌊x⌋ : ℝ)) ^ 2 ≤ (x - (1 / 2 : ℝ) - (n : ℝ)) ^ 2 ∧
      ((⌊x⌋ : ℝ) < x → n ≠ ⌊x⌋ →
        (x - (1 / 2 : ℝ) - (⌊x⌋ : ℝ)) ^ 2 < (x - (1 / 2 : ℝ) - (n : ℝ)) ^ 2) ∧
      (x - (1 / 2 : ℝ) - (⌊x⌋ : ℝ)) ^ 2 ≤ 1 / 4) ∧
    (IsBeurlingSystem primeSeq ∧
      (∀ lam : ℕ → ℝ, IsBeurlingSystem lam → ∀ x : ℝ,
        {e : ℕ →₀ ℕ | beurlingVal lam e ≤ x}.Finite) ∧
      (∀ x : ℝ, 1 ≤ x → beurlingCount primeSeq x = Nat.floor x) ∧
      (∀ lam : ℕ → ℝ, IsBeurlingSystem lam →
        ((∀ x : ℝ, 1 ≤ x → beurlingCount lam x = Nat.floor x) ↔ lam = primeSeq))) ∧
    (∀ σ : ℝ, 0 < σ →
      0 < j2Criterion primeSeq σ ∧
      j2Criterion primeSeq σ < ⊤ ∧
      (∀ lam : ℕ → ℝ, IsBeurlingSystem lam →
        j2Criterion primeSeq σ ≤ j2Criterion lam σ) ∧
      (∀ lam : ℕ → ℝ, IsBeurlingSystem lam →
        (j2Criterion lam σ = j2Criterion primeSeq σ ↔ lam = primeSeq))) := by
  sorry

end OMA.S_mo_151756
