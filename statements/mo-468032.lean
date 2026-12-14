import Mathlib

/-!
# Uniform bound for Bessel functions

Source: https://mathoverflow.net/questions/468032
Credit: @sebastianbachmaier

The whole post (MathOverflow 468032, read through the public API on 30 November 2026, when it
had no answer) reads:
  In NIST the following bound is claimed: $|J_\nu(x)|\le 1$ for all $x,\nu\ge0$. This is trivial
  for integer $\nu$, and it is pretty easy to prove a bound with 1 replaced, say, by 2. Does
  anyone have a reference for the sharp bound 1?
  EDIT: let me clarify that the bound is true, and it follows e.g. by applying a bound by Landau
  $|J_\nu(x)|\le 0.79|x|^{-1/3}$ for $x>2$, plus a more standard estimate for $x<2$. I am looking
  for a simpler and more natural proof; I guess it should exist, since NIST does not even bother
  to give a reference for it.

What is stated: the bound itself, |J_ν(x)| ≤ 1 for all real ν ≥ 0 and x ≥ 0 (NIST Digital
Library of Mathematical Functions, 10.14.1). The post asks for a reference and for a simpler
proof, and says that the bound is true; the statement is the mathematical content.

Reading choices:
* J_ν is the Bessel function of the first kind, defined by its power series (DLMF 10.2.2):
  J_ν(x) = Σ_{m ≥ 0} (-1)^m / (m! Γ(m + ν + 1)) (x/2)^(2m + ν).
  Mathlib has no Bessel functions, so the series is the definition here. For ν ≥ 0 and x ≥ 0 the
  series converges absolutely, Γ(m + ν + 1) > 0, and the real power (x/2)^(2m + ν) is the usual
  one; at x = 0 the convention 0^0 = 1 gives J_0(0) = 1 and J_ν(0) = 0 for ν > 0, as it should.
* 'For all x, ν ≥ 0': both x and ν are nonnegative real numbers.

True according to the post and to DLMF 10.14.1; no formal proof is known to me.
-/

namespace OMA.S_mo_468032

/-- The Bessel function of the first kind `J_ν(x)`, for real `ν ≥ 0` and `x ≥ 0`, by its power
series `Σ_{m ≥ 0} (-1)^m / (m! Γ(m + ν + 1)) (x/2)^(2m + ν)`. -/
noncomputable def besselJ (ν x : ℝ) : ℝ :=
  ∑' m : ℕ, (-1 : ℝ) ^ m / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + ν + 1)) *
    (x / 2) ^ (2 * (m : ℝ) + ν)

/-- `|J_ν(x)| ≤ 1` for all real `ν ≥ 0` and `x ≥ 0`. -/
theorem main : ∀ ν x : ℝ, 0 ≤ ν → 0 ≤ x → |besselJ ν x| ≤ 1 := by
  sorry

end OMA.S_mo_468032
