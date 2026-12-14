import OMAStatements.S_mo_132610
import Mathlib

/-!
# Reduction R1 of mo-132610: (1+ε)-injective complex Banach spaces

Credit: @bigdegenenergy

Target (open): a complex Banach space `E` that is `(1 + ε)`-injective for every `ε > 0`
is `1`-injective.  This file does NOT solve the target.  It splits it into

* `H1` (special case, provable now): the target for every `E` that is a norm-one retract
  of a dual space, i.e. there are a complex normed space `F` and operators
  `i : E → F*`, `Q : F* → E` with `‖i‖ ≤ 1`, `‖Q‖ ≤ 1` and `Q ∘ i = id`.
  (Equivalently: `E` is the range of a norm-one projection of its bidual.)  This contains
  the classical dual-space case treated in Semadeni's book (`i = Q = id`, lemma
  `dual_case` below).

  Proof idea for `H1` (compactness, no real-scalar trick): pick extensions `T_n : Y → E`
  of `T` with `‖T_n‖ ≤ (1 + 1/n) ‖T‖`.  For `y : Y` and `f : F` the scalars
  `i (T_n y) f` are bounded by `2 ‖T‖ ‖y‖ ‖f‖`, so they converge along a fixed
  non-principal ultrafilter on `ℕ`.  The limit `S y f` is linear in `y` and in `f` and
  `|S y f| ≤ ‖T‖ ‖y‖ ‖f‖`, so `S : Y → F*` is linear with `‖S‖ ≤ ‖T‖`, and
  `S x = i (T x)` for `x` in the subspace.  Then `Q ∘ S` extends `T` and
  `‖Q ∘ S‖ ≤ ‖T‖`.

* `H2` (the open remainder): every complex Banach space that is `(1 + ε)`-injective for
  every `ε > 0` is a norm-one retract of some dual space.  This follows from the target
  (take `F = E*`, `i` the canonical embedding into `E**`, and `Q` a norm-one extension of
  the identity of `E`), so `H2` is no stronger than the target; it is trivially true for
  reflexive `E` and is open exactly for non-reflexive `E`.

Combination: given `E` as in the target, `H2` produces `F`, `i`, `Q`, and `H1` then
applies to `E` with the same hypothesis.  Hence the whole family of extension problems is
reduced to one retraction problem.

The assumptions of each hypothesis are stated explicitly: `E : Type` is a complex Banach
space (normed, complete), `F : Type` is a complex normed space, the subspace in the
definition of injectivity need not be closed, and `ε` ranges over all positive reals.
-/

namespace OMA.R_mo_132610_R1

/-- Special case: if `E` is a norm-one retract of a dual space `F*`, then
`(1 + ε)`-injectivity for all `ε > 0` gives `1`-injectivity. -/
def H1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (i : E →L[ℂ] StrongDual ℂ F) (Q : StrongDual ℂ F →L[ℂ] E),
    ‖i‖ ≤ 1 → ‖Q‖ ≤ 1 → (∀ x : E, Q (i x) = x) →
    (∀ ε : ℝ, 0 < ε → OMA.S_mo_132610.IsInjectiveWith (1 + ε) E) →
    OMA.S_mo_132610.IsInjectiveWith 1 E

/-- Open remainder: `(1 + ε)`-injectivity for all `ε > 0` makes `E` a norm-one retract of
some dual space. -/
def H2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E],
    (∀ ε : ℝ, 0 < ε → OMA.S_mo_132610.IsInjectiveWith (1 + ε) E) →
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℂ F)
      (i : E →L[ℂ] StrongDual ℂ F) (Q : StrongDual ℂ F →L[ℂ] E),
      ‖i‖ ≤ 1 ∧ ‖Q‖ ≤ 1 ∧ ∀ x : E, Q (i x) = x

/-- `H1` contains the classical dual-space case (Semadeni): for a dual space `F*`,
`(1 + ε)`-injectivity for all `ε > 0` gives `1`-injectivity. -/
theorem dual_case (h1 : H1) (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (hε : ∀ ε : ℝ, 0 < ε → OMA.S_mo_132610.IsInjectiveWith (1 + ε) (StrongDual ℂ F)) :
    OMA.S_mo_132610.IsInjectiveWith 1 (StrongDual ℂ F) :=
  h1 (StrongDual ℂ F) F (ContinuousLinearMap.id ℂ (StrongDual ℂ F))
    (ContinuousLinearMap.id ℂ (StrongDual ℂ F)) ContinuousLinearMap.norm_id_le
    ContinuousLinearMap.norm_id_le (fun _ => rfl) hε

/-- Combination: `H2` exhibits `E` as a norm-one retract of a dual space, and `H1` then
upgrades `(1 + ε)`-injectivity for all `ε > 0` to `1`-injectivity. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_132610.main := by
  intro h1 h2 E instE1 instE2 instE3 hε
  obtain ⟨F, instF1, instF2, i, Q, hi, hQ, hQi⟩ := h2 E hε
  exact @h1 E instE1 instE2 instE3 F instF1 instF2 i Q hi hQ hQi hε

end OMA.R_mo_132610_R1
