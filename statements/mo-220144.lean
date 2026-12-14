import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

/-!
# The inverse Mellin transform of the exponential of the digamma function

Source: https://mathoverflow.net/questions/220144
Cross-post: https://math.stackexchange.com/questions/1487386
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

The question asks for an explicit inverse to `exp (-p ψ(s))` for each real
`p > 0` and proposes support on the unit interval. Here the formula is a
Volterra convolution series in `t = -log x`. Its kernel comes from the
digamma integral https://dlmf.nist.gov/5.9.E13. Both the series and the
Mellin integral are required to converge.
-/

namespace OMA.S_mo_220144

open MeasureTheory Set

noncomputable section

/-- The kernel of the Laplace transform `log s - ψ(s)`. -/
def digammaKernel (t : ℝ) : ℝ :=
  1 / (1 - Real.exp (-t)) - 1 / t

/-- Start with the inverse Laplace transform of `s^(-p)`, then convolve
successively with the digamma kernel on the positive half-line. -/
def convolutionTerm (p : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun t => t ^ (p - 1) / Real.Gamma p
  | n + 1 => fun t =>
      ∫ u in Ioo 0 t, convolutionTerm p n (t - u) * digammaKernel u

/-- The proposed Mellin inverse, with endpoint values chosen to be zero. -/
def inverseMellin (p x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then
    ∑' n : ℕ, p ^ n / (n.factorial : ℝ) * convolutionTerm p n (-Real.log x)
  else 0

theorem main :
    ∀ p : ℝ, 0 < p →
      (∀ t : ℝ, 0 < t →
        Summable (fun n : ℕ => p ^ n / (n.factorial : ℝ) * convolutionTerm p n t)) ∧
      (∀ x : ℝ, 0 ≤ inverseMellin p x) ∧
      ∀ s : ℂ, 0 < s.re →
        MellinConvergent (fun x => (inverseMellin p x : ℂ)) s ∧
        mellin (fun x => (inverseMellin p x : ℂ)) s =
          Complex.exp (-(p : ℂ) * Complex.digamma s) := by
  sorry

end

end OMA.S_mo_220144
