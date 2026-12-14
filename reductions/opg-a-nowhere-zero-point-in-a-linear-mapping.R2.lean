import OMAStatements.S_opg_a_nowhere_zero_point_in_a_linear_mapping

/-!
# Reduction R2 of Jaeger's nowhere-zero point conjecture: split by dimension

Credit: @bigdegenenergy

* H1 (provable now, elementary): the conjecture for every finite field with at least four
  elements and every dimension `n ≤ 2`. For `n = 2` fix `x₁ = 1`; each of the two rows of
  the invertible matrix rules out at most one nonzero value of `x₀`, and there are at
  least three nonzero values. The cases `n = 0` and `n = 1` are immediate.
* H2 (open remainder): the conjecture in every dimension `n ≥ 3`. (Alon–Tarsi settled the
  fields of non-prime order; the prime fields `ZMod p`, `p ≥ 5`, stay open.)

Combination: every `n` satisfies either `n ≤ 2` or `3 ≤ n`.
-/

namespace OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R2

/-- Low-dimension slice: Jaeger's statement for `n ≤ 2`. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], 4 ≤ Fintype.card F →
    ∀ (n : ℕ), n ≤ 2 → ∀ (A : Matrix (Fin n) (Fin n) F), IsUnit A.det →
      ∃ x y : Fin n → F, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y

/-- Open remainder: Jaeger's statement for `n ≥ 3`. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], 4 ≤ Fintype.card F →
    ∀ (n : ℕ), 3 ≤ n → ∀ (A : Matrix (Fin n) (Fin n) F), IsUnit A.det →
      ∃ x y : Fin n → F, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y

theorem main : H1 → H2 → type_of% @OMA.S_opg_a_nowhere_zero_point_in_a_linear_mapping.main := by
  intro h1 h2 F _ _ hF n A hA
  by_cases hn : n ≤ 2
  · exact h1 F hF n hn A hA
  · exact h2 F hF n (by omega) A hA

end OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R2
