import OMAStatements.S_mo_265667

/-!
# Reduction R1 for mo-265667: is `Diff¹₀(ℝ^d)` connected?

Credit: @bigdegenenergy (reduction); question by @huddster2000 (MathOverflow 265667).

Split by dimension.

* H1 (the case we can prove now): for `d ≤ 1` the set `diffOneZero d` is connected.
  When `d = 0` it is a single point. When `d = 1`, take `φ = Id + f`. Since `f' → 0` and
  `φ' ≠ 0`, the sign of `φ'` is constant, and `φ - Id` is bounded, so `φ' > 0`. Then
  `1 + t f' > 0` for every `t ∈ [0,1]`. Each `Id + t f` is therefore a strictly increasing
  `C¹` bijection, with a `C¹` inverse by the inverse function theorem. The straight-line path
  `t ↦ (t f, t f')` stays inside the set and is continuous for the sup norms. So the set is
  path-connected.
* H2 (the open remainder): the case `d ≥ 2`.

Combination: every `d` satisfies either `d ≤ 1` or `2 ≤ d`.
-/

namespace OMA.R_mo_265667_R1

/-- The one-dimensional (and trivial zero-dimensional) case. -/
def H1 : Prop := ∀ d : ℕ, d ≤ 1 → IsConnected (OMA.S_mo_265667.diffOneZero d)

/-- The open remainder: dimensions at least two. -/
def H2 : Prop := ∀ d : ℕ, 2 ≤ d → IsConnected (OMA.S_mo_265667.diffOneZero d)

theorem main : H1 → H2 → type_of% @OMA.S_mo_265667.main := by
  intro h1 h2 d
  rcases Nat.lt_or_ge d 2 with h | h
  · exact h1 d (by omega)
  · exact h2 d h

end OMA.R_mo_265667_R1
