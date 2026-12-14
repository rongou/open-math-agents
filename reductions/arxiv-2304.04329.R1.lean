import OMAStatements.S_arxiv_2304_04329
import Mathlib

/-!
# Parabolic-scaling reduction for arXiv:2304.04329 (Partially parabolic cross-diffusion system)

Reduces `OMA.S_arxiv_2304_04329.main` (weak existence for the unmodified two-species
competing-population cross-diffusion system `d_t rho = Delta rho + div(rho grad mu)`,
`d_t mu = Delta mu + div(mu grad rho)` on an arbitrary bounded Lipschitz domain
`Omega` and arbitrary positive time horizon `T > 0`) into two subgoals:

- `H1`: Exact parabolic scale invariance `(x, t) |-> (x / sqrt T, t / T)` of bounded
  Lipschitz domains, finite Boltzmann entropy initial data (including positive rescaling
  `c * f * log(c * f) = c * (f * log f) + (c * log c) * f`), and full weak solutions
  `IsWeakSolutionFull`, reducing arbitrary `T > 0` to `T = 1` without altering density
  amplitudes `(rho, mu)`.
- `H2`: Unit-time (`T = 1`) weak existence for `IsWeakSolutionFull` across all bounded
  Lipschitz domains and finite-entropy nonnegative initial data.
-/

namespace OMA.R_arxiv_2304_04329_R1

open OMA.S_arxiv_2304_04329 MeasureTheory

def H1 : Prop :=
  ∀ (N : ℕ) (Ω : Set (E (N + 1))) (T : ℝ) (ρ₀ μ₀ : E (N + 1) → ℝ),
    IsBoundedLipschitzDomain Ω →
    0 < T →
    HasFiniteEntropy Ω ρ₀ →
    HasFiniteEntropy Ω μ₀ →
    let s := Real.sqrt T
    let c := s ^ (N + 1) * T
    let Ω' : Set (E (N + 1)) := (fun y : E (N + 1) => s • y) ⁻¹' Ω
    let ρ₀' : E (N + 1) → ℝ := fun y => c * ρ₀ (s • y)
    let μ₀' : E (N + 1) → ℝ := fun y => c * μ₀ (s • y)
    IsBoundedLipschitzDomain Ω' ∧
    HasFiniteEntropy Ω' ρ₀' ∧
    HasFiniteEntropy Ω' μ₀' ∧
    ((∃ (ρ' μ' : E (N + 1) × ℝ → ℝ) (gρ' gμ' : E (N + 1) × ℝ → Fin (N + 1) → ℝ),
        IsWeakSolutionFull Ω' 1 ρ₀' μ₀' ρ' μ' gρ' gμ') →
      ∃ (ρ μ : E (N + 1) × ℝ → ℝ) (gρ gμ : E (N + 1) × ℝ → Fin (N + 1) → ℝ),
        IsWeakSolutionFull Ω T ρ₀ μ₀ ρ μ gρ gμ)

def H2 : Prop :=
  ∀ (N : ℕ) (Ω : Set (E (N + 1))) (ρ₀ μ₀ : E (N + 1) → ℝ),
    IsBoundedLipschitzDomain Ω →
    HasFiniteEntropy Ω ρ₀ →
    HasFiniteEntropy Ω μ₀ →
    ∃ (ρ μ : E (N + 1) × ℝ → ℝ) (gρ gμ : E (N + 1) × ℝ → Fin (N + 1) → ℝ),
      IsWeakSolutionFull Ω 1 ρ₀ μ₀ ρ μ gρ gμ

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2304_04329.main := by
  intro h1 h2 N Ω T ρ₀ μ₀ hΩ hT hρ₀ hμ₀
  obtain ⟨hΩ', hρ₀', hμ₀', hlift⟩ := h1 N Ω T ρ₀ μ₀ hΩ hT hρ₀ hμ₀
  exact hlift (h2 N _ _ _ hΩ' hρ₀' hμ₀')

end OMA.R_arxiv_2304_04329_R1
