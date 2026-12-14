import Mathlib

/-!
# MathOverflow 333048: Small energy implies a lifting ρ e^{iθ}

Question URL: https://mathoverflow.net/questions/333048
Asker: R. N. Marley

Formalizes the question: for the N-dimensional torus T^N = (ℝ/ℤ)^N and a C¹
(hence H¹) function u : T^N → ℂ, does sufficiently small Ginzburg-Landau energy
  ∫_{T^N} |∇u|² + (1/2) ∫_{T^N} (1 - |u|²)² < ε
imply that |u| is uniformly close to 1?

(Disproved for N = 3 via a small-radius bump function vanishing at (1/2, 1/2, 1/2).)
-/

namespace OMA.S_mo_333048

theorem main :
    ∀ (N : ℕ), 1 ≤ N →
    ∀ (δ : ℝ), 0 < δ →
    ∃ (ε : ℝ), 0 < ε ∧
    ∀ (u : (Fin N → ℝ) → ℂ),
      (∀ i : Fin N, ∀ x, u (Function.update x i (x i + 1)) = u x) →
      ContDiff ℝ 1 u →
      (∫ x in Set.univ.pi (fun _ : Fin N => Set.Icc (0 : ℝ) 1),
          ((∑ i : Fin N, ‖fderiv ℝ u x (Pi.single i (1 : ℝ))‖ ^ 2) +
            (1 / 2 : ℝ) * (1 - ‖u x‖ ^ 2) ^ 2)) < ε →
      ∀ x, |‖u x‖ - 1| < δ := by
  sorry

end OMA.S_mo_333048
