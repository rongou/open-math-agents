import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Quantitative equidistribution of finite-field polynomials

Source: https://mathoverflow.net/questions/373935
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

The rank is functional rank with respect to polynomials of degree at
most d−1. The statement asks for a uniform threshold in the number of
variables and includes a polynomial bound in the logarithm of the
reciprocal error when d is smaller than the characteristic. For this
quantitative range, see Milićević, https://arxiv.org/abs/1902.09830,
Theorem 4 and its proof, followed by Fourier inversion on the prime field.
-/

namespace OMA.S_mo_373935

/-- P factors through at most r polynomials of degree strictly below d. -/
def HasRankAtMost {p n : ℕ} (P : MvPolynomial (Fin n) (ZMod p))
    (d r : ℕ) : Prop :=
  ∃ (s : ℕ) (_ : s ≤ r) (Q : Fin s → MvPolynomial (Fin n) (ZMod p))
    (B : (Fin s → ZMod p) → ZMod p),
      (∀ i, (Q i).totalDegree < d) ∧
      ∀ x : Fin n → ZMod p, MvPolynomial.eval x P = B (fun i => MvPolynomial.eval x (Q i))

/-- Every fibre of P has relative error at most δ from its uniform size. -/
def IsEquidistributed {p n : ℕ} [NeZero p]
    (P : MvPolynomial (Fin n) (ZMod p)) (δ : ℝ) : Prop :=
  ∀ c : ZMod p,
    |(((Finset.univ.filter (fun x => MvPolynomial.eval x P = c)).card : ℝ) -
        (p : ℝ) ^ (n - 1))| ≤ δ * (p : ℝ) ^ (n - 1)

theorem main :
    ∀ (p d : ℕ) (hp : p.Prime), 0 < d →
      letI : NeZero p := ⟨hp.ne_zero⟩
      ∃ R : ℝ → ℕ,
        (∀ δ : ℝ, 0 < δ → ∀ n : ℕ, 0 < n →
          ∀ P : MvPolynomial (Fin n) (ZMod p), P.totalDegree = d →
            ¬HasRankAtMost P d (R δ) → IsEquidistributed P δ) ∧
        (d < p → ∃ (C : ℝ) (e : ℕ), 0 < C ∧
          ∀ δ : ℝ, 0 < δ →
            (R δ : ℝ) ≤ C * (1 + Real.log (max 1 δ⁻¹)) ^ e) := by
  sorry

end OMA.S_mo_373935
