import Mathlib.Algebra.MvPolynomial.Eval

/-! # Can every class in H^4(BT) be realized as the second Chern class of a principal SU(2) bundle?
Source: https://mathoverflow.net/questions/143927
Credit: @yhay81

For a torus `T = U(1)^r` (`r ≥ 1`), the integral cohomology ring of the
classifying space `BT` is the polynomial ring `H^*(BT; ℤ) ≅ ℤ[t₁, ..., t_r]`
with `deg(t_i) = 2`, so `H^4(BT; ℤ) ≅ ℤ[t₁, ..., t_r]_2` consists of
homogeneous quadratic polynomials in `t₁, ..., t_r`.

Every complex vector bundle associated to a principal `SU(2)`-bundle over `BT`
splits as `L ⊕ L^*` for a complex line bundle `L` with `c₁(L) = ∑ a_i t_i`
(`a_i ∈ ℤ`), hence its second Chern class is
`c₂(L ⊕ L^*) = c₁(L) * c₁(L^*) = -(∑ a_i t_i)^2`.

We state the claim that every homogeneous degree-2 class in `ℤ[t₁, ..., t_r]_2`
is of the form `-(∑ a_i t_i)^2` for some `a : Fin r → ℤ`. This is false
(disproved in `OMA.disproof` by `t₁^2`, since evaluating at `t₁ = 1` gives
`1 = -a₁^2 ≤ 0`).
-/

namespace OMA.S_mo_143927

/-- A class `p ∈ ℤ[t₁, ..., t_r]` is realized as the second Chern class
`c₂(L ⊕ L^*) = -(∑ a_i t_i)^2` of a split `SU(2)`-bundle over `BT`. -/
def IsSplitSU2Chern2 {r : ℕ} (p : MvPolynomial (Fin r) ℤ) : Prop :=
  ∃ a : Fin r → ℤ,
    p = -(∑ i : Fin r, MvPolynomial.C (a i) * MvPolynomial.X i) ^ 2

theorem main :
    ∀ (r : ℕ), 1 ≤ r →
      ∀ (p : MvPolynomial (Fin r) ℤ),
        (∃ Q : Fin r → Fin r → ℤ,
          p = ∑ i : Fin r, ∑ j : Fin r,
            MvPolynomial.C (Q i j) * MvPolynomial.X i * MvPolynomial.X j) →
        IsSplitSU2Chern2 p := by
  sorry

end OMA.S_mo_143927
