import Mathlib

namespace OMA.S_mo_281999

/-- A unitary Virasoro representation on a real inner product space `V` with vacuum vector `vac`,
modeling the conformal structure of a unitary vertex operator algebra (VOA). -/
structure UnitaryVirasoro (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  L : ℤ → (V →ₗ[ℝ] V)
  c : ℝ
  vac : V
  vac_ne_zero : vac ≠ 0
  L0_vac : L 0 vac = 0
  L2_vac : L 2 vac = 0
  vir_2_neg2 : ∀ v : V, L 2 (L (-2) v) - L (-2) (L 2 v) = (4 : ℝ) • L 0 v + (c / 2) • v
  adjoint_2 : ∀ u v : V, @inner ℝ V _ (L (-2) u) v = @inner ℝ V _ u (L 2 v)

/-- The conformal vector `ω = L(-2) vac` of a unitary VOA. -/
def conformalVector {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (U : UnitaryVirasoro V) : V :=
  U.L (-2) U.vac

/-- Two definitions of conformal inclusion for a unitary vertex subalgebra `V' ⊆ V`
(sharing the same vacuum vector, with the coset modes `L - L'` commuting with `L'`):
`V'` and `V` have the same central charge if and only if they have the same conformal vector. -/
theorem main : ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (U U' : UnitaryVirasoro V),
    U'.vac = U.vac →
    (∀ v : V, U'.L 2 ((U.L (-2) - U'.L (-2)) v) = (U.L (-2) - U'.L (-2)) (U'.L 2 v)) →
    (∀ v : V, (U.L 2 - U'.L 2) (U'.L (-2) v) = U'.L (-2) ((U.L 2 - U'.L 2) v)) →
    (U.c = U'.c ↔ conformalVector U = conformalVector U') := by
  sorry

end OMA.S_mo_281999
