import OMAStatements.S_mo_350311
import Mathlib

/-!
# Degree-graded reduction for mo-350311 (Scheme-theoretic Salmon Conjecture)

Reduces `OMA.S_mo_350311.main` (`salmonIdeal = Ideal.span salmonLowDegGenerators`) for
4-state DNA molecular phylogenetic tensors (`4 x 4 x 4` complex tensors of rank at most `4`)
into two algebraic subgoals:

- `H1`: Homogeneity and minimal equation degree `>= 5` (Allman, Landsberg-Manivel):
  every homogeneous component of a polynomial in `salmonIdeal` lies in `salmonIdeal`,
  and no nonzero homogeneous polynomial of degree `<= 4` lies in `salmonIdeal`.
- `H2`: High-degree generation core: every homogeneous polynomial in `salmonIdeal` of
  degree `7`, `8`, or `>= 10` belongs to `Ideal.span salmonLowDegGenerators`.

Degrees `5`, `6`, and `9` lie directly in `salmonLowDegGenerators`, so `H1` and `H2`
together close `OMA.S_mo_350311.main`.
-/

namespace OMA.R_mo_350311_R1

open OMA.S_mo_350311
open scoped BigOperators

def H1 : Prop :=
  (∀ P : MvPolynomial TensorIdx ℂ, P ∈ salmonIdeal →
    ∀ d : ℕ, MvPolynomial.homogeneousComponent d P ∈ salmonIdeal) ∧
  (∀ P : MvPolynomial TensorIdx ℂ, P ∈ salmonIdeal →
    ∀ d : ℕ, d ≤ 4 → P.IsHomogeneous d → P = 0)

def H2 : Prop :=
  ∀ P : MvPolynomial TensorIdx ℂ, P ∈ salmonIdeal →
    ∀ d : ℕ, (d = 7 ∨ d = 8 ∨ 10 ≤ d) → P.IsHomogeneous d →
      P ∈ Ideal.span salmonLowDegGenerators

theorem main : H1 → H2 → type_of% @OMA.S_mo_350311.main := by
  intro h1 h2
  apply le_antisymm
  · intro P hP
    rw [← MvPolynomial.sum_homogeneousComponent P]
    apply Ideal.sum_mem
    intro d _
    set Q := MvPolynomial.homogeneousComponent d P
    have hQ : Q ∈ salmonIdeal := h1.1 P hP d
    have hQhom : Q.IsHomogeneous d := MvPolynomial.homogeneousComponent_isHomogeneous d P
    by_cases hd4 : d ≤ 4
    · rw [h1.2 Q hQ d hd4 hQhom]
      exact Ideal.zero_mem _
    · by_cases hd569 : d = 5 ∨ d = 6 ∨ d = 9
      · apply Ideal.subset_span
        refine ⟨hQ, ?_⟩
        rcases hd569 with rfl | rfl | rfl
        · exact Or.inl hQhom
        · exact Or.inr (Or.inl hQhom)
        · exact Or.inr (Or.inr hQhom)
      · have hdrem : d = 7 ∨ d = 8 ∨ 10 ≤ d := by omega
        exact h2 Q hQ d hdrem hQhom
  · exact Ideal.span_le.mpr (fun _ h => h.1)

end OMA.R_mo_350311_R1
