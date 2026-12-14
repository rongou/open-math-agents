import Mathlib

namespace OMA.S_mo_360463

open scoped BigOperators TensorProduct

abbrev F₂ := ZMod 2

/-- The dual mod-2 Steenrod algebra in Milnor's polynomial coordinates.
Variable `i` represents `ξ_(i+1)` and has degree `2^(i+1)-1`. -/
abbrev DualSteenrod := MvPolynomial ℕ F₂

/-- Mod-2 homology of `MO` in its polynomial presentation. Variable `n`
is the degree `n+1` generator from the Thom space of the universal real line. -/
abbrev HomologyMO := MvPolynomial ℕ F₂

noncomputable def xi : ℕ → DualSteenrod
  | 0 => 1
  | i + 1 => MvPolynomial.X i

noncomputable def b : ℕ → HomologyMO
  | 0 => 1
  | n + 1 => MvPolynomial.X n

/-- The series with coefficient `ξ_i` at `t^(2^i)` and zero elsewhere. -/
noncomputable def xiSeries : PowerSeries DualSteenrod :=
  PowerSeries.mk fun m => ∑ i ∈ Finset.range (m + 1),
    if 2 ^ i = m then xi i else 0

/-- The conjugates of the Milnor generators. The recurrence comes from
composing the conjugate series with `xiSeries` to obtain `t`. -/
noncomputable def zeta : ℕ → DualSteenrod
  | 0 => 1
  | n + 1 => ∑ i : Fin (n + 1), zeta i.val * xi (n + 1 - i.val) ^ (2 ^ i.val)
termination_by n => n
decreasing_by exact i.isLt

/-- Thom images of the classes dual to the individual Stiefel–Whitney
classes in the Stiefel–Whitney monomial basis. In the `b` coordinates these
are the mod-2 Newton polynomials, with `z 0` taken to be the unit. -/
noncomputable def z : ℕ → HomologyMO
  | 0 => 1
  | n + 1 => (↑(n + 1) : HomologyMO) * b (n + 1) +
      ∑ k : Fin n, b (n - k.val) * z (k.val + 1)
termination_by n => n
decreasing_by
  have hk := k.isLt
  omega

/-- The left coaction in the `b` coordinates. On the generator `b n`,
the coefficient of `b s` in the second tensor factor is the coefficient
of `t^(n+1)` in `xiSeries^(s+1)`. -/
noncomputable def rho : HomologyMO →ₐ[F₂] DualSteenrod ⊗[F₂] HomologyMO :=
  MvPolynomial.aeval fun n : ℕ =>
    ∑ s ∈ Finset.range (n + 2),
      PowerSeries.coeff (n + 2) (xiSeries ^ (s + 1)) ⊗ₜ[F₂] b s

/--
MathOverflow 360463, asked by user131113.
https://mathoverflow.net/questions/360463

Part 1 asks for the left dual Steenrod coaction on the Thom image of the
dual Stiefel–Whitney class in each degree `2^j - 1`. The formula uses the
Milnor conjugates in the first tensor factor and the indicated powers
of lower-degree Thom images in the second factor.

The question specifies mod-2 coefficients, the Stiefel–Whitney monomial
dual basis, and the tensor order in its displayed coaction. The index `j`
ranges over all natural numbers. The displayed sum includes both endpoints,
with `z 0 = 1` from the dual of `w₀ = 1` and `zeta 0 = 1` from `ξ₀ = 1`.
The standard polynomial presentation of homology uses the real-line
Thom generators described in the answer thread. Greenwood's last comment
identifies the Thom images in these coordinates as Newton polynomials.
The left coaction on the real-line Thom generators is given by the Cartan
coefficient formula in §1 of Pengelley's Immersions up to Cobordism.
https://doi.org/10.1215/ijm/1256050807

For `j = 0, 1, 2, 3, 4`, a symbolic check expanded the left-hand side
by applying the generator coaction to the Newton recurrence. It compared
the resulting monomials modulo 2 with the sum formed independently from
the conjugate recurrence. The two sides agreed in all five degrees.

Not stated here: the mod-p Chern analogue and the update about a left
coaction on BU ask for further formulas. The paper request is bibliographic.
-/
theorem main : ∀ j : ℕ,
    rho (z (2 ^ j - 1)) =
      ∑ i ∈ Finset.range (j + 1), zeta i ⊗ₜ[F₂] z (2 ^ (j - i) - 1) ^ (2 ^ i) := by
  sorry

end OMA.S_mo_360463
