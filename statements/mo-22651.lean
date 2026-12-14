import Mathlib
/-! # Does an isomorphism between infinitesimal neighbourhoods induce a jet of a diffeomorphism?
https://mathoverflow.net/questions/22651

Counterexample to naturality, in the affine coordinate at the point divisor 0 of the Riemann sphere. The projective automorphism z ↦ z/(1+z) acts trivially on the normal line and on the quotient modulo z². A natural second jet from the normal line to the sphere would thus have to be unchanged by postcomposition with this automorphism. Smoothness and derivatives here are real, not necessarily complex. -/
namespace OMA.S_mo_22651
open Filter Topology
noncomputable def mob (z : ℂ) := z / (1 + z)
theorem main :
    (∀ᶠ z in 𝓝 (0 : ℂ), mob z - z = z^2 * (-1 / (1+z))) ∧
    ¬ ∃ f g : ℂ → ℂ, f 0 = 0 ∧ ContDiffAt ℝ 2 f 0 ∧ ContDiffAt ℝ 2 g 0 ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), f (g z) = z) ∧ g 0 = 0 ∧
      (fun z => mob (f z) - f z) =o[𝓝 (0 : ℂ)] (fun z => ‖z‖^2) := by sorry
end OMA.S_mo_22651
