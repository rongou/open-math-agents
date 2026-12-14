import Mathlib.Analysis.Complex.RemovableSingularity

/-! # Disproof: The open unit disk is not biholomorphic to any Zariski-open ℂ \ F
Source: https://mathoverflow.net/questions/363506

The question asks whether every (possibly non-compact) Calabi–Yau manifold
(Kähler manifold with trivial canonical bundle) embeds as a smooth
quasi-projective variety. As pointed out in the comments, any open subset of a
Calabi–Yau manifold — in particular the open unit ball in `ℂ^n` (for `n = 1`,
the open unit disk `𝔻 = Metric.ball (0 : ℂ) 1`) — is Kähler with trivial
canonical bundle, yet is not a quasi-projective variety.

In particular, in complex dimension `1`, every nonempty Zariski-open subset of
`𝔸¹_ℂ = ℂ` has the form `ℂ \ F` for a finite set `F : Finset ℂ`. We formalize
the claim that there exists a finite set `F : Finset ℂ` and a holomorphic map
`g : ℂ → ℂ` on `(F : Set ℂ)ᶜ` mapping `(F : Set ℂ)ᶜ` onto the open unit disk
`Metric.ball (0 : ℂ) 1` (in particular, a biholomorphism `ℂ \ F ≃ 𝔻`), and
disprove it in `OMA.disproof` via Riemann's removable singularity theorem and
Liouville's theorem.

Credit: @yhay81
-/

namespace OMA.S_mo_363506

theorem main :
    ∃ (F : Finset ℂ) (g : ℂ → ℂ),
      DifferentiableOn ℂ g (F : Set ℂ)ᶜ ∧
      (∀ z : ℂ, z ∉ F → g z ∈ Metric.ball (0 : ℂ) 1) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, ∃ z : ℂ, z ∉ F ∧ g z = w) := by
  sorry

end OMA.S_mo_363506
