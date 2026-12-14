import Mathlib

namespace OMA.S_mo_185541

/-- The negative definite quadratic form `-x^2` on `ℚ`. -/
def negSq : QuadraticForm ℚ ℚ :=
  -QuadraticMap.sq (R := ℚ)

/-- A `ℤ`-order in the Clifford algebra `CliffordAlgebra negSq` is a subring that
is finitely generated as a `ℤ`-module and spans the algebra over `ℚ`. -/
def IsZOrder (O : Subring (CliffordAlgebra negSq)) : Prop :=
  Module.Finite ℤ O ∧
  Submodule.span ℚ (O : Set (CliffordAlgebra negSq)) = ⊤

/-- A subring `O` has class number one (for invertible ideals) if every ideal `I` of `O`
admitting an ideal `J` and a nonzero `d : O` with `I * J = Ideal.span {d}` is principal. -/
def HasClassNumberOne (O : Subring (CliffordAlgebra negSq)) : Prop :=
  ∀ I : Ideal O, (∃ (J : Ideal O) (d : O), d ≠ 0 ∧ I * J = Ideal.span {d}) →
    ∃ a : O, I = Ideal.span {a}

/-- Negative answer to the subquestion of MO 185541 ("If a `ℤ`-order of `C_n` has class
number one, is it necessarily maximal?"): for `n = 1`, `C_1 ≅ ℚ(i)` has a non-maximal
`ℤ`-order (namely `ℤ[2i]`) of class number one. -/
theorem main :
    ∃ O : Subring (CliffordAlgebra negSq),
      IsZOrder O ∧
      HasClassNumberOne O ∧
      ∃ O' : Subring (CliffordAlgebra negSq), IsZOrder O' ∧ O < O' := by
  sorry

end OMA.S_mo_185541
