import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! # Costabel's boundary-to-interior regularity equivalence on the unit disc
Source: https://mathoverflow.net/questions/280712
Credit: @yhay81

The question quotes Martin Costabel's regularity result for harmonic functions u ∈ H^1(Ω):
(a) u|_{∂Ω} ∈ H^1(∂Ω) is equivalent to (b) ∂u/∂n|_{∂Ω} ∈ L^2(∂Ω), and each implies
u ∈ H^{3/2}(Ω). As noted in the discussion, on the unit disc Ω = D ⊂ ℝ^2 this is seen
directly via the Fourier expansion u(r, θ) = ∑_{n ∈ ℤ} c_n r^{|n|} e^{i n θ}.
We formalize both the polar-Laplace mode identity (showing each mode is harmonic and
has radial boundary derivative |n| at r = 1, giving the Dirichlet-to-Neumann multiplier)
and Costabel's equivalence (a) ↔ (b) with the implied interior H^{3/2}(D) regularity and
explicit Sobolev norm bounds.
-/
namespace OMA.S_mo_280712

theorem main :
    (∀ (n : ℤ) (a : ℂ) (r θ : ℝ),
      let u : ℝ → ℝ → ℂ := fun ρ φ => a * (ρ : ℂ) ^ n.natAbs * Complex.exp ((n : ℂ) * (φ : ℂ) * Complex.I)
      (r : ℂ) ^ 2 * deriv (fun s => deriv (fun ρ => u ρ θ) s) r +
      (r : ℂ) * deriv (fun ρ => u ρ θ) r +
      deriv (fun s => deriv (fun φ => u r φ) s) θ = 0 ∧
      deriv (fun ρ : ℝ => (ρ : ℂ) ^ n.natAbs) 1 = (n.natAbs : ℂ)) ∧
    (∀ (c : ℤ → ℂ),
      Summable (fun n : ℤ => (1 + (n.natAbs : ℝ)) * ‖c n‖ ^ 2) →
      (Summable (fun n : ℤ => (1 + (n : ℝ) ^ 2) * ‖c n‖ ^ 2) ↔
       Summable (fun n : ℤ => ((n.natAbs : ℝ) * ‖c n‖) ^ 2)) ∧
      (Summable (fun n : ℤ => (1 + (n : ℝ) ^ 2) * ‖c n‖ ^ 2) →
        Summable (fun n : ℤ => (1 + (n.natAbs : ℝ)) ^ 2 * ‖c n‖ ^ 2) ∧
        (∑' n : ℤ, (1 + (n.natAbs : ℝ)) ^ 2 * ‖c n‖ ^ 2) ≤
          2 * ∑' n : ℤ, (1 + (n : ℝ) ^ 2) * ‖c n‖ ^ 2)) := by
  sorry

end OMA.S_mo_280712
