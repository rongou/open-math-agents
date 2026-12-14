import Mathlib

namespace OMA.S_mo_485657

open Filter
open scoped BigOperators Topology

abbrev ClosedPoint (D : Type*) [CommRing D] := { P : Ideal D // P.IsMaximal }

noncomputable def residueSize {D : Type*} [CommRing D] (P : ClosedPoint D) : ℕ :=
  Nat.card (D ⧸ P.val)

noncomputable def factorialIdeal (D : Type*) [CommRing D] (n : ℕ) : Ideal D := by
  classical
  exact ∏ᶠ P : ClosedPoint D,
    if P.val = ⊥ then 1 else
      P.val ^ (∑ k ∈ Finset.Icc 1 n, n / residueSize P ^ k)

noncomputable def bhargavaFactorial (D : Type*) [CommRing D] (n : ℕ) : ℕ :=
  Nat.card (D ⧸ factorialIdeal D n)

def IsArithmeticZeta (D : Type*) [CommRing D] (Z : ℂ → ℂ) : Prop :=
  Meromorphic Z ∧ ∀ s : ℂ, 1 < s.re →
    HasProd (fun P : ClosedPoint D => (1 - (residueSize P : ℂ) ^ (-s))⁻¹) (Z s)

noncomputable def dirichletCoefficient (D : Type*) [CommRing D] (n : ℕ) : ℝ := by
  classical
  exact ∑ᶠ P : ClosedPoint D, ∑ k ∈ Finset.Icc 1 n,
    if residueSize P ^ k ∣ n then Real.log (residueSize P) else 0

noncomputable def zerosUpTo (Z : ℂ → ℂ) (n : ℕ) (T : ℝ) : ℂ := by
  classical
  exact ∑ᶠ ρ : ℂ,
    let order := (meromorphicOrderAt Z ρ).untopD 0
    if 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T ∧ 0 < order then
      (order : ℂ) * riemannZeta ρ * (n : ℂ) ^ ρ / ρ
    else 0

noncomputable def rankDifference (D : Type*) [CommRing D] [IsDedekindDomain D] : ℝ :=
  ((Module.rank ℤ (Additive (ClassGroup D))).toNat : ℝ) -
    ((Module.rank ℤ (Additive Dˣ)).toNat : ℝ)

/--
Brian, MathOverflow 485657, https://mathoverflow.net/questions/485657

For each Dedekind domain of finite type over the integers, the norm of its
Bhargava factorial ideal is asymptotic to the displayed Stirling expression
for some real constants γ_D and C_D. Asymptotic equivalence means the ratio
tends to one as the integer n tends to infinity.

The sentence defining Irr(D) gives Irr(D) = 1 because the spectrum of a domain
is irreducible. The same sentence uses the ranks of the class group and the
global units, here the integer-module ranks of the corresponding additive
groups. The unadorned γ is the Euler–Mascheroni constant. In the definition
of n!_D^D, the full-domain factorial ideal has exponent ∑_{k≥1} ⌊n/N(P)^k⌋
at each nonzero prime ideal P. The definition of arithmetic zeta uses the
closed-point Euler product on Re(s) > 1 and its meromorphic continuation.
Expanding the logarithmic derivative and multiplying by the Riemann zeta
series gives B_D(n) by summing log N(P) over powers N(P)^k dividing n.
The bounds 1 ≤ k ≤ n include every contributing power for n ≥ 1.

The sum defining S_D(n) uses the usual symmetric height cutoff |Im(ρ)| ≤ T
in the stated open strip, counting zeros with their multiplicities. The limit
as T tends to infinity is part of the assertion and the ratio is taken in ℂ.

Numerical check for D = ℤ[1/2]. At n = 1, 2, 4, 8, 16, 32, 64 and 128,
the product over odd primes matched the odd part of n!. For powers of two
from 2 through 128 the factorial ratio between n and n − 1 was one, while
the n log n and B_D terms of the conjecture contribute a growing logarithmic
increment after the linear term is absorbed into a constant.

Not stated here: the requests for stronger Bernoulli denominator asymptotics
and methods of analytic continuation are open-ended requests for references
and techniques.
-/
theorem main :
    ∀ (D : Type*) [CommRing D] [IsDedekindDomain D] [Algebra.FiniteType ℤ D],
    ∃ (Z : ℂ → ℂ) (S : ℕ → ℂ) (γD CD : ℝ),
      IsArithmeticZeta D Z ∧
      (∀ n : ℕ, 0 < n → Tendsto (zerosUpTo Z n) atTop (𝓝 (S n))) ∧
      Tendsto (fun n : ℕ => (bhargavaFactorial D n : ℂ) /
        ((↑(Real.sqrt (2 * Real.pi * n) ^ rankDifference D) : ℂ) * (n : ℂ) ^ n *
          Complex.exp (↑(-(1 + γD - Real.eulerMascheroniConstant) * n +
            (dirichletCoefficient D n + CD) / 2) - S n))) atTop (𝓝 1) := by
  sorry

end OMA.S_mo_485657
