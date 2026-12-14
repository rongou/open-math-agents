import OMAReductions.R_Bugeaud08_problem_10_8_variants_exceptional_set_dimH_zero_R1_H1_R1

-- Reduction Bugeaud08.problem_10_8.variants.exceptional_set_dimH_zero.R1.H1.R1.H1.R1 of step Bugeaud08.problem_10_8.variants.exceptional_set_dimH_zero.R1.H1.R1.H1
-- Credit: @EN1AK

namespace OMA.R_Bugeaud08_problem_10_8_variants_exceptional_set_dimH_zero_R1_H1_R1_H1_R1

/-- The dynamical cover bound in its usual asymptotic form: for each positive
exponent, one constant works at every sufficiently large dyadic scale. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ∃ (C : ℝ) (N : ℕ),
    ∀ n : ℕ, N ≤ n → ∃ J : Finset ℤ,
      (J.card : ℝ) ≤ C * (2 : ℝ) ^ (ε * n) ∧
      ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ 1 →
        (∀ j q : ℕ, 1 ≤ q → c ≤ q * distToNearestInt ((q * p ^ j : ℕ) * ξ)) →
        ∃ m ∈ J, (m : ℝ) / 2 ^ n ≤ ξ ∧ ξ ≤ ((m : ℝ) + 1) / 2 ^ n

/-- Finitely many initial dyadic scales can be absorbed into the multiplicative
constant.  This normalization is independent of the underlying dynamics. -/
def H2 : Prop :=
  ∀ A : Set ℝ, A ⊆ Set.Icc 0 1 →
    (∀ ε : ℝ, 0 < ε → ∃ (C : ℝ) (N : ℕ), ∀ n : ℕ, N ≤ n → ∃ J : Finset ℤ,
      (J.card : ℝ) ≤ C * (2 : ℝ) ^ (ε * n) ∧
      ∀ ξ ∈ A, ∃ m ∈ J, (m : ℝ) / 2 ^ n ≤ ξ ∧ ξ ≤ ((m : ℝ) + 1) / 2 ^ n) →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, ∃ J : Finset ℤ,
      (J.card : ℝ) ≤ C * (2 : ℝ) ^ (ε * n) ∧
      ∀ ξ ∈ A, ∃ m ∈ J, (m : ℝ) / 2 ^ n ≤ ξ ∧ ξ ≤ ((m : ℝ) + 1) / 2 ^ n

theorem main : H1 → H2 → OMA.R_Bugeaud08_problem_10_8_variants_exceptional_set_dimH_zero_R1_H1_R1.H1 := by
  intro h1 h2 p hp c hc
  let A : Set ℝ := {ξ | 0 ≤ ξ ∧ ξ ≤ 1 ∧
    ∀ j q : ℕ, 1 ≤ q → c ≤ q * distToNearestInt ((q * p ^ j : ℕ) * ξ)}
  have hA : A ⊆ Set.Icc 0 1 := by
    rintro ξ ⟨hξ0, hξ1, _⟩
    exact ⟨hξ0, hξ1⟩
  have heventual : ∀ ε : ℝ, 0 < ε → ∃ (C : ℝ) (N : ℕ),
      ∀ n : ℕ, N ≤ n → ∃ J : Finset ℤ,
        (J.card : ℝ) ≤ C * (2 : ℝ) ^ (ε * n) ∧
        ∀ ξ ∈ A, ∃ m ∈ J,
          (m : ℝ) / 2 ^ n ≤ ξ ∧ ξ ≤ ((m : ℝ) + 1) / 2 ^ n := by
    intro ε hε
    obtain ⟨C, N, hCN⟩ := h1 p hp c hc ε hε
    refine ⟨C, N, fun n hn => ?_⟩
    obtain ⟨J, hJ, hcov⟩ := hCN n hn
    refine ⟨J, hJ, ?_⟩
    rintro ξ ⟨hξ0, hξ1, hξ⟩
    exact hcov ξ hξ0 hξ1 hξ
  intro ε hε
  obtain ⟨C, hC⟩ := h2 A hA heventual ε hε
  refine ⟨C, fun n => ?_⟩
  obtain ⟨J, hJ, hcov⟩ := hC n
  refine ⟨J, hJ, fun ξ hξ0 hξ1 hξ => ?_⟩
  exact hcov ξ ⟨hξ0, hξ1, hξ⟩

end OMA.R_Bugeaud08_problem_10_8_variants_exceptional_set_dimH_zero_R1_H1_R1_H1_R1
