import Mathlib

namespace OMA.S_mo_511602

abbrev SL2Z := Matrix.SpecialLinearGroup (Fin 2) ℤ

/-- A convergent Laurent expansion at infinity with coefficients beginning at exponent `m`. -/
def HasLaurentExpansion (f : UpperHalfPlane → ℂ) (a : ℕ → ℂ) : Prop :=
  ∃ (w : ℕ) (m : ℤ) (Y : ℝ), 0 < w ∧
    ∀ z : UpperHalfPlane, Y < z.im →
      let q := Function.Periodic.qParam (w : ℝ) (z : ℂ)
      HasSum (fun n : ℕ => a n * q ^ (m + (n : ℤ))) (f z)

/-- Meromorphic modularity of weight `k / 2` with a finite-order multiplier. -/
def IsMeromorphicModular (Γ : Subgroup SL2Z) (k : ℤ) (f : ℂ → ℂ) : Prop :=
  MeromorphicNFOn f UpperHalfPlane.upperHalfPlaneSet ∧
    ∃ r : ℕ, 0 < r ∧
      let F := fun z : UpperHalfPlane => f (z : ℂ) ^ (2 * r)
      (∀ γ ∈ Γ, SlashAction.map (k * (r : ℤ)) γ F = F) ∧
        ∀ γ : SL2Z, ∃ a : ℕ → ℂ,
          HasLaurentExpansion (SlashAction.map (k * (r : ℤ)) γ F) a

/-- The upper-half-plane root of a quadratic polynomial with integer coefficients. -/
def IsCMPoint (z : UpperHalfPlane) : Prop :=
  ∃ a b c : ℤ, 0 < a ∧ (a : ℂ) * (z : ℂ) ^ 2 + (b : ℂ) * (z : ℂ) + (c : ℂ) = 0

/--
Henri Cohen, https://mathoverflow.net/questions/511602

An integral- or half-integral-weight modular form or function on a congruence subgroup
with algebraic Fourier coefficients at infinity has algebraic phase at every CM point
where its value is finite and nonzero. Cohen proves this in Proposition 3.3 of
https://arxiv.org/abs/2606.02904.

The phrase ‘modular form or function of any integral or half-integral weight’ is read
in the classical meromorphic sense, including holomorphic forms and the usual
finite-order multipliers. The integer `k` is twice the weight. Taking a positive
even power removes the multiplier and gives integral weight, so Mathlib's slash
action and a Laurent expansion of each slash translate encode transformation and
meromorphy at the cusps. Normal form fills removable singularities and assigns zero
at poles. The quotient `f(τ)/|f(τ)|` in the question is taken only where it is
defined, which in normal form is exactly where the value is nonzero.

The ‘Fourier expansion at infinity’ uses a positive integral period, allowing an
enlarged cusp width to absorb the rational shift from a multiplier. Algebraicity
over the rationals is required for the coefficients of `f` at infinity. In the
question's quadratic formula for `τ`, the sign of the polynomial can be chosen so
that `a > 0`, and membership in the upper half-plane selects the indicated root.

Numerical checks used 60 factors in the product for Dedekind eta. At `i` and
`ρ = (-1 + i√3)/2`, its phases agreed with `1` and `exp(-iπ/24)` within
`2 × 10⁻¹⁶`. The phase of `Δ(ρ) = η(ρ)^24` agreed with `-1` within
`8 × 10⁻¹⁶`. The constant `3 + 4i` gave the phase `(3 + 4i)/5`.

Not stated here: the equivalent squared quotient is omitted in favor of the phase
itself. The question of prior attribution is bibliographic.
-/
theorem main :
    ∀ (Γ : Subgroup SL2Z) (k : ℤ) (f : ℂ → ℂ) (τ : UpperHalfPlane),
      CongruenceSubgroup.IsCongruenceSubgroup Γ →
      IsMeromorphicModular Γ k f →
      (∃ a : ℕ → ℂ, HasLaurentExpansion (fun z => f (z : ℂ)) a ∧
        ∀ n, IsAlgebraic ℚ (a n)) →
      IsCMPoint τ →
      f (τ : ℂ) ≠ 0 →
      IsAlgebraic ℚ (f (τ : ℂ) / (‖f (τ : ℂ)‖ : ℂ)) := by
  sorry

end OMA.S_mo_511602

