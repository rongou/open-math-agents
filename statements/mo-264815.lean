import Mathlib

/-!
# Riemann's explicit formula for square-free numbers

Source: https://mathoverflow.net/questions/264815
Credit: @Eloitor

Dr. Pi asks for the analogue of the explicit formula at half-integers.
Ofir Gorodetsky points to K. M. Bartz, On some connections between zeta-zeros
and square-free integers, Theorem 3 (https://doi.org/10.1007/BF01572078).
See also R. Baillie, https://arxiv.org/abs/1103.6226, §10, (10.3) for the
simple-zero case and the convention for truncating the sum.

We use the full residue at each distinct zero's half-argument. At a simple
zero ρ this gives x^(ρ/2) ζ(ρ/2) / (ρ ζ'(ρ)). The circle integral also
accounts for higher multiplicity and vanishes at removable singularities.
-/

namespace OMA.S_mo_264815

open Filter
open scoped Topology

/-- The residue at s = ρ/2 of the Perron integrand for the square-free count. -/
def HasZeroResidue (x : ℝ) (ρ a : ℂ) : Prop :=
  Tendsto (fun r : ℝ =>
    circleIntegral (fun s : ℂ => riemannZeta s * (x : ℂ) ^ s / (s * riemannZeta (2 * s)))
      (ρ / 2) r / (2 * Real.pi * Complex.I)) (𝓝[>] 0) (𝓝 a)

/-- The same dyadic cutoffs work for every positive half-integer x = m + 1/2.
The poles at 0 and 1 give 1 and x/ζ(2). The critical strip contributes a
symmetric limit, and the trivial zeros −2, −4, … give a separate series. -/
theorem main :
    ∃ (H : ℝ) (T : ℕ → ℝ) (zeros : ℕ → Finset ℂ),
      0 < H ∧
      (∀ j : ℕ, 2 ^ j * H ≤ T j ∧ T j ≤ 2 ^ (j + 1) * H) ∧
      (∀ (j : ℕ) (ρ : ℂ), ρ ∈ zeros j ↔
        ρ ∈ riemannZetaZeros ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < T j) ∧
      ∀ m : ℕ,
        let x : ℝ := (m : ℝ) + 1 / 2
        ∃ (R : ℂ → ℂ) (strip trivialZeros : ℂ),
          (∀ ρ ∈ riemannZetaZeros, HasZeroResidue x ρ (R ρ)) ∧
          Tendsto (fun j => ∑ ρ ∈ zeros j, R ρ) atTop (𝓝 strip) ∧
          HasSum (fun k : ℕ => R (-(2 * ((k : ℂ) + 1)))) trivialZeros ∧
          (∑ n ∈ Finset.Icc 1 m, (ArithmeticFunction.moebius n : ℂ) ^ 2) =
            1 + (x : ℂ) / riemannZeta 2 + strip + trivialZeros := by
  sorry

end OMA.S_mo_264815

