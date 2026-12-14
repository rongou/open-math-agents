import OMAReductions.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R2

/-
# Wilf's conjecture in the open core (`3 e < m`, `4 ≤ e`): asymptotic large-conductor tail vs bounded-conductor core

Write `m` for the multiplicity `sInf {x : ℕ | 0 < x ∧ x ∈ S}`, `e` for the embedding dimension
`S.embeddingDim`, `c` for the conductor `S.conductor`, and `n` for the sporadic count
`sporadicCount S`. The step `R1.H2.R2.H4` is Wilf's inequality `c ≤ e * n` in the open core
`3 * m < c`, `3 * e < m`, and `4 ≤ e`.

For every fixed embedding dimension `e ≥ 3`, A. Zhai (*An asymptotic result concerning a question of
Wilf*, arXiv:1111.2779) proved that Wilf's conjecture holds for all sufficiently large conductors,
and in fact with a uniform strict density gap `n / c > 1 / e + b_e` once `c` exceeds an explicit
threshold depending only on `e`. Making the Apery downset relative-deficit bound explicit gives the
exact integer conductor threshold

`A(e) = (1 + 256 * (e - 1)^2 * e^2 * (32768 * (e - 1)^2 * e^2)^(e - 1))^e`,

splitting `R1.H2.R2.H4` into two subgoals:

* `H1` (`A(e) ≤ c`): the entire infinite large-conductor tail at every embedding dimension `e ≥ 4`,
  provable via an explicit Apery downset / Kunz polyhedron relative-deficit bound (`n / c > 1 / e`).
* `H2` (`c < A(e)`): the bounded-conductor remainder, which for every fixed embedding dimension
  `e ≥ 4` contains only finitely many numerical semigroups (every element `≥ c` belongs to `S`).
-/

namespace OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R2_H4_R1

open AddSubmonoid WilfNumericalSemigroupConjecture

/-- Asymptotic large-conductor tail for `3 e < m`, `4 ≤ e`:
`c ≥ (1 + 256 (e - 1)^2 e^2 (32768 (e - 1)^2 e^2)^(e - 1))^e`. -/
def H1 : Prop :=
  ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
    3 * sInf {x : ℕ | 0 < x ∧ x ∈ S} < S.conductor →
    3 * S.embeddingDim < sInf {x : ℕ | 0 < x ∧ x ∈ S} →
    4 ≤ S.embeddingDim →
    (1 + 256 * (S.embeddingDim - 1) ^ 2 * S.embeddingDim ^ 2 *
      (32768 * (S.embeddingDim - 1) ^ 2 * S.embeddingDim ^ 2) ^ (S.embeddingDim - 1)) ^ S.embeddingDim ≤
      S.conductor →
    S.conductor ≤ S.embeddingDim * sporadicCount S

/-- Bounded-conductor remainder for `3 e < m`, `4 ≤ e` (finitely many numerical semigroups for each fixed `e ≥ 4`):
`c < (1 + 256 (e - 1)^2 e^2 (32768 (e - 1)^2 e^2)^(e - 1))^e`. -/
def H2 : Prop :=
  ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
    3 * sInf {x : ℕ | 0 < x ∧ x ∈ S} < S.conductor →
    3 * S.embeddingDim < sInf {x : ℕ | 0 < x ∧ x ∈ S} →
    4 ≤ S.embeddingDim →
    S.conductor <
      (1 + 256 * (S.embeddingDim - 1) ^ 2 * S.embeddingDim ^ 2 *
        (32768 * (S.embeddingDim - 1) ^ 2 * S.embeddingDim ^ 2) ^ (S.embeddingDim - 1)) ^ S.embeddingDim →
    S.conductor ≤ S.embeddingDim * sporadicCount S

theorem main : H1 → H2 →
    OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R2.H4 := by
  intro h1 h2 S hS hc hm he
  rcases le_or_gt
      ((1 + 256 * (S.embeddingDim - 1) ^ 2 * S.embeddingDim ^ 2 *
        (32768 * (S.embeddingDim - 1) ^ 2 * S.embeddingDim ^ 2) ^ (S.embeddingDim - 1)) ^ S.embeddingDim)
      S.conductor with h | h
  · exact h1 S hS hc hm he h
  · exact h2 S hS hc hm he h

end OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R2_H4_R1
