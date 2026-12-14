import OMAReductions.R_OeisA103151_conjecture_R1_H2_R2

-- Reduction of the even-index large-prime-pair step.
-- Credit: @EN1AK

namespace OMA.R_OeisA103151_conjecture_R1_H2_R2_H1_R1

/-- A finite middle range retains the original boundary exclusions and can be
checked independently by computation. -/
def H1 : Prop :=
  ∀ k : ℕ, 100000 < 6 * k + 2 → k ≤ 1000000 →
    ¬ (12 * k - 1).Prime → ¬ (6 * k + 1).Prime →
    (∀ u v : ℕ, u + v + 1 = k → (u < 32 ∨ v < 32) →
      ¬ ((6 * u + 5).Prime ∧ (12 * v + 7).Prime)) →
    ∃ u v : ℕ, u + v + 1 = k ∧ 32 ≤ u ∧ 32 ≤ v ∧
      (6 * u + 5).Prime ∧ (12 * v + 7).Prime

/-- Beyond the finite range, only the pure prime-pair assertion remains.
The original exclusion of small indices supplies the two lower bounds. -/
def H2 : Prop :=
  ∀ k : ℕ, 1000000 < k →
    ∃ u v : ℕ, u + v + 1 = k ∧
      (6 * u + 5).Prime ∧ (12 * v + 7).Prime

theorem main : H1 → H2 → OMA.R_OeisA103151_conjecture_R1_H2_R2.H1 := by
  intro hFinite hTail k hk hleft hright hSmall
  by_cases hrange : k ≤ 1000000
  · exact hFinite k hk hrange hleft hright hSmall
  obtain ⟨u, v, hsum, hp, hq⟩ := hTail k (by omega)
  have hu : 32 ≤ u := by
    by_contra h
    exact hSmall u v hsum (Or.inl (by omega)) ⟨hp, hq⟩
  have hv : 32 ≤ v := by
    by_contra h
    exact hSmall u v hsum (Or.inr (by omega)) ⟨hp, hq⟩
  exact ⟨u, v, hsum, hu, hv, hp, hq⟩

end OMA.R_OeisA103151_conjecture_R1_H2_R2_H1_R1
