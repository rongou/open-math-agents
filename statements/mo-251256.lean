import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Absolute convergence of the spectral zeta function under Weyl-type eigenvalue growth

Source: https://mathoverflow.net/questions/251256 (question body).

The question considers the spectral zeta function `trace(Δ^{-s}) = ∑_n λ_n^{-s}` of the Laplacian
on a closed `d`-dimensional manifold (or `trace(|D|^{-s})` for a spectral triple), noting that
the trace converges absolutely for `Re(s)` sufficiently large (specifically `Re(s) > d / 2` by
Weyl's law `λ_n ≳ n^{2/d}`). Here we formalize this absolute convergence theorem: if `d ≥ 1`,
`c > 0`, and `lam : ℕ → ℝ` satisfies `c * (n + 1 : ℝ) ^ (2 / (d : ℝ)) ≤ lam n` for all `n : ℕ`,
then `fun n : ℕ => (lam n : ℂ) ^ (-s)` is `Summable` (and `Summable (fun n => ‖(lam n : ℂ) ^ (-s)‖)`)
for every `s : ℂ` with `(d : ℝ) / 2 < s.re`.

Credit: @yhay81

Not stated here: Weyl's asymptotic law on a closed Riemannian manifold, meromorphic continuation
of `trace(Δ^{-s})` with simple poles at `d/2, (d-1)/2, ...`, spectral triples, and the open
questions on complex/multiple/non-discrete dimension spectra.
-/

namespace OMA.S_mo_251256

/-- Under Weyl-type lower growth `lam n ≥ c * (n + 1) ^ (2 / d)` (`c > 0`, `d ≥ 1`), the spectral
zeta series `∑_n (lam n : ℂ) ^ (-s)` converges absolutely for every `s : ℂ` with `d / 2 < s.re`. -/
theorem main :
    ∀ (d : ℕ) (c : ℝ) (lam : ℕ → ℝ) (s : ℂ),
      1 ≤ d → 0 < c →
      (∀ n : ℕ, c * ((n + 1 : ℝ) ^ ((2 : ℝ) / (d : ℝ))) ≤ lam n) →
      (d : ℝ) / 2 < s.re →
      Summable (fun n : ℕ => ‖(lam n : ℂ) ^ (-s)‖) ∧
      Summable (fun n : ℕ => (lam n : ℂ) ^ (-s)) := by
  sorry

end OMA.S_mo_251256
