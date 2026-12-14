import Mathlib

/-!
# Proving by hand Grothendieck-Riemann-Roch for O_E(1) over the projective bundle PE over X

Source: https://mathoverflow.net/questions/415055
Credit: @pankajarm

What is stated: the asker gets stuck extracting the fiber integral of
e^y * prod_i (y - x_i)/(1 - e^(-(y - x_i))) over PE and asks whether residue calculus computes it.
Fiber integration over PE, where the x_i (i = 0..r) are the Chern roots of E and y = c_1(O_E(1))
satisfies prod_i (y - x_i) = 0, is the residue (localization) sum
pi_* g(y) = sum_j g(x_j) / prod_{i ne j} (x_j - x_i). For the GRR integrand,
g(x_j) / prod_{i ne j}(x_j - x_i) = e^(x_j) * prod_{i ne j} (1 - e^(x_i - x_j))^(-1).
Writing t_j = e^(x_j), the theorem states that this residue sum
sum_j t_j * prod_{i ne j} (1 - t_i / t_j)^(-1) equals sum_j t_j = ch(E), which is the GRR identity
pi_*(ch(O_E(1)) td(pi)) = ch(E) asked for.
Reading choices: Grothendieck convention (PE = Proj Sym E, so pi_* O_E(1) = E, relative tangent
bundle with Chern roots y - x_i; the asker writes x_i + y, a sign slip of the dual convention).
The identity is stated for generic roots: t_j distinct nonzero complex numbers (the general case
follows by the splitting principle and continuity, as is standard for such Chern root identities).
Asks left out: the derivation of the residue formula for fiber integration itself.
How it is settled: proved, by Lagrange interpolation applied to X^(r+1) minus prod_j (X - t_j),
in the proof file.
-/

namespace OMA.S_mo_415055

theorem main : ∀ (r : ℕ) (t : Fin (r + 1) → ℂ), Function.Injective t → (∀ j, t j ≠ 0) →
    ∑ j, t j * ∏ i ∈ Finset.univ.erase j, (1 - t i / t j)⁻¹ = ∑ j, t j := by sorry

end OMA.S_mo_415055
