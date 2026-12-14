import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Algebraic proofs of algebraic theorems about algebraically closed fields
Source: https://mathoverflow.net/questions/236113
Credit: @yhay81

MO 236113 discusses elementary algebraic theorems about algebraically closed
fields (`ACF`).

We formalize two foundational algebraic properties of any algebraically closed
field `K` (`[Field K] [IsAlgClosed K]`):
1. `K` is infinite (`Infinite K`), proved purely algebraically by considering
   `1 + ∏ a, (X - C a)`.
2. Every polynomial `p : Polynomial K` splits (`p.Splits`) and every polynomial
   of nonzero degree has a root in `K`.
-/
namespace OMA.S_mo_236113

theorem main :
    ∀ (K : Type) [Field K] [IsAlgClosed K],
      Infinite K ∧
      (∀ p : Polynomial K, p.Splits) ∧
      (∀ p : Polynomial K, p.degree ≠ 0 → ∃ x : K, p.IsRoot x) := by
  sorry

end OMA.S_mo_236113
