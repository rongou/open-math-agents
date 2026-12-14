import Mathlib

namespace OMA.S_mo_455775

open Filter MeasureTheory
open scoped Topology

abbrev Space (N : ℕ) := EuclideanSpace ℝ (Fin N)

noncomputable def atRadialInfinity (N : ℕ) : Filter (Space N) :=
  comap (fun x : Space N => ‖x‖) atTop

noncomputable def fractionalLaplacianConstant (N : ℕ) (s : ℝ) : ℝ :=
  Real.rpow 4 s * s * Real.Gamma ((N : ℝ) / 2 + s) /
    (Real.rpow Real.pi ((N : ℝ) / 2) * Real.Gamma (1 - s))

noncomputable def fractionalLaplacianOnTest {N : ℕ} (s : ℝ)
    (φ : Space N → ℝ) (x : Space N) : ℝ :=
  (fractionalLaplacianConstant N s / 2) *
    (∫ y : Space N,
      (2 * φ x - φ (x + y) - φ (x - y)) / Real.rpow ‖y‖ ((N : ℝ) + 2 * s))

structure IsRadialSolution {N : ℕ} (s p : ℝ) (U : Space N → ℝ) : Prop where
  continuous : Continuous U
  radial : ∀ x y : Space N, ‖x‖ = ‖y‖ → U x = U y
  decreasing : ∀ x y : Space N, ‖x‖ < ‖y‖ → U y < U x
  positive : ∀ x : Space N, 0 < U x
  vanishes : Tendsto U (atRadialInfinity N) (𝓝 0)
  equation : ∀ φ : Space N → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    (∫ x : Space N, U x * (fractionalLaplacianOnTest s φ x + φ x)) =
      ∫ x : Space N, Real.rpow (U x) p * φ x

noncomputable def decayWeight {N : ℕ} (s : ℝ) (x : Space N) : ℝ :=
  1 + Real.rpow ‖x‖ ((N : ℝ) + 2 * s)

def HasTwoSidedDecay {N : ℕ} (s : ℝ) (U : Space N → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ c < C ∧
    ∀ x : Space N, c / decayWeight s x ≤ U x ∧ U x ≤ C / decayWeight s x

/--
Exact decay for solutions of fractional Laplacian equation, asked by sadiaz.
https://mathoverflow.net/questions/455775

For the given unique positive radially decreasing solution that vanishes at
infinity, does its product with the displayed decay weight have a finite real
limit as the Euclidean norm tends to infinity?

The displayed equation on Euclidean space is read in the weak sense against
smooth compactly supported real test functions, with Lebesgue measure. The
fractional Laplacian on tests uses the symmetrized singular integral with the
normalization for the Fourier symbol `|ξ|^(2s)` in angular frequency. All real
powers in the equation and decay estimates use `Real.rpow`.

The phrase *unique radially decreasing solution* and the expression `U(|x|)`
specify a profile centered at the origin. The pointwise values in the system and
its bounds use the continuous representative, and decreasing means strictly
decreasing in the radius, as in Proposition 3.1(ii) of the cited paper. The
assertion of uniqueness is a hypothesis about solutions in this class. The
sentence giving the two constants supplies the two-sided estimate as a
hypothesis. Both limits as the norm tends to infinity use the pullback of
`atTop` along the Euclidean norm.

Lemma C.2(ii) of Frank, Lenzmann and Silvestre gives the exact asymptotic after
writing the equation with potential `-U^(p-1)` and eigenvalue `-1`.
https://arxiv.org/pdf/1302.2652#page=33

For `s = 1/2` in dimensions two and three, the singular-integral normalization
was checked numerically against the corresponding Poisson kernel coefficient,
and the upper exponent bounds were checked against three and two, respectively.
-/
theorem main :
    ∀ (N : ℕ), 2 ≤ N →
    ∀ (s p : ℝ), 0 < s ∧ s < 1 →
      1 < p ∧ p < ((N : ℝ) + 2 * s) / ((N : ℝ) - 2 * s) →
    ∀ (U : Space N → ℝ), IsRadialSolution s p U →
      (∀ V : Space N → ℝ, IsRadialSolution s p V → V = U) →
      HasTwoSidedDecay s U →
      ∃ L : ℝ, Tendsto (fun x => decayWeight s x * U x) (atRadialInfinity N) (𝓝 L) := by
  sorry

end OMA.S_mo_455775
