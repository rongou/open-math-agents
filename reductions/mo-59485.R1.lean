import OMAStatements.S_mo_59485

/-!
# Reduction R1 for mo-59485 (Lang's conjecture), split by the degree of α over ℚ

Credit: @bigdegenenergy

* H1 is the quadratic case, `(minpoly ℚ α).natDegree = 2`. It is classical and can be proved now.
  Take the primitive integer polynomial `f = a X² + b X + c` with root α. For `p/q` in lowest terms,
  `q² f(p/q)` is a nonzero integer, so `|f(p/q)| ≥ 1/q²`. By the mean value theorem near α this gives
  `|α - p/q| ≥ c_α / q²` (Liouville). That beats `1 / (q² (log q)^(1+ε))` once `(log q)^(1+ε) > 1/c_α`,
  so only finitely many denominators qualify, and each has only finitely many numerators.
* H2 is the open remainder: degree at least 3.

Combination: α is integral over ℚ, because an algebraic number over ℤ is algebraic over ℚ. Since α is
irrational it is not in the range of `ℚ → ℝ`, so `minpoly.two_le_natDegree_iff` gives degree `≥ 2`.
Either the degree is exactly 2 (H1) or it is at least 3 (H2).
-/

namespace OMA.R_mo_59485_R1

/-- Quadratic irrationals (provable now, Liouville-type bound). -/
def H1 : Prop :=
  ∀ α : ℝ, IsAlgebraic ℤ α → Irrational α → (minpoly ℚ α).natDegree = 2 → ∀ ε : ℝ, 0 < ε →
    {r : ℚ | 2 ≤ r.den ∧
      |α - r| < 1 / ((r.den : ℝ) ^ 2 * Real.log r.den ^ (1 + ε))}.Finite

/-- Algebraic numbers of degree at least 3 (the open part of Lang's conjecture). -/
def H2 : Prop :=
  ∀ α : ℝ, IsAlgebraic ℤ α → 3 ≤ (minpoly ℚ α).natDegree → ∀ ε : ℝ, 0 < ε →
    {r : ℚ | 2 ≤ r.den ∧
      |α - r| < 1 / ((r.den : ℝ) ^ 2 * Real.log r.den ^ (1 + ε))}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_mo_59485.main := by
  intro h1 h2 α hα hirr ε hε
  have hQ : IsAlgebraic ℚ α :=
    hα.extendScalars (RingHom.injective_int (algebraMap ℤ ℚ))
  have hint : IsIntegral ℚ α := hQ.isIntegral
  have hnot : α ∉ (algebraMap ℚ ℝ).range := by
    rintro ⟨q, rfl⟩
    exact hirr ⟨q, rfl⟩
  have h2le : 2 ≤ (minpoly ℚ α).natDegree := (minpoly.two_le_natDegree_iff hint).mpr hnot
  rcases Nat.eq_or_lt_of_le h2le with h | h
  · exact h1 α hα hirr h.symm ε hε
  · exact h2 α hα h ε hε

end OMA.R_mo_59485_R1
