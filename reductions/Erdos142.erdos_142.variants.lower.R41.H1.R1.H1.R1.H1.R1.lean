import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H1_R1_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R1_H1_R1_H1_R1

/-- Above an absolute scale, find a sixteenfold density increment on an
affine copy of a smaller block retaining at least half the logarithmic length. -/
def H1 : Prop :=
  ∃ J : ℕ, ∀ j ≥ J, ∀ A : Finset ℕ,
    A ⊆ Finset.Ico (2 ^ j) (2 ^ (j + 1)) →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 10, a + i * d ∈ A) →
    ∃ k < j, j + 1 ≤ 2 * (k + 1) ∧ ∃ B : Finset ℕ,
      B ⊆ Finset.Ico (2 ^ k) (2 ^ (k + 1)) ∧
      (∃ b c q : ℕ, 0 < q ∧ ∀ x ∈ B, ∃ y ∈ A, y + c = b + q * x) ∧
      16 * ((A.card : ℝ) / 2 ^ j) ≤ (B.card : ℝ) / 2 ^ k

/-- Iterating a density gain while retaining half the logarithmic length
bounds the fourth moment of the scale uniformly over all feasible densities. -/
def H2 : Prop :=
  ∀ (D : ℕ → Set ℝ) (J : ℕ),
    (∀ j, ∀ x ∈ D j, 0 ≤ x ∧ x ≤ 1) →
    (∀ j ≥ J, ∀ x ∈ D j, ∃ k < j, j + 1 ≤ 2 * (k + 1) ∧
      ∃ y ∈ D k, 16 * x ≤ y) →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j, ∀ x ∈ D j, x * ((j : ℝ) + 1) ^ 4 ≤ K

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R1_H1_R1.H1 := by
  rintro ⟨J, hinc⟩ hiter
  let D : ℕ → Set ℝ := fun j => {x | ∃ A : Finset ℕ,
    A ⊆ Finset.Ico (2 ^ j) (2 ^ (j + 1)) ∧
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 10, a + i * d ∈ A) ∧
    x = (A.card : ℝ) / 2 ^ j}
  obtain ⟨K, hK, hbound⟩ := hiter D J (by
    rintro j x ⟨A, hA, _, rfl⟩
    constructor
    · positivity
    · apply (div_le_iff₀ (by positivity)).2
      rw [one_mul]
      have h := Finset.card_le_card hA
      rw [Nat.card_Ico, pow_succ] at h
      have hc : A.card ≤ 2 ^ j := by omega
      exact_mod_cast hc) (by
    rintro j hj x ⟨A, hA, hfree, rfl⟩
    obtain ⟨k, hkj, hk, B, hB, ⟨b, c, q, hq, hmap⟩, hgain⟩ :=
      hinc j hj A hA hfree
    refine ⟨k, hkj, hk, _, ⟨B, hB, ?_, rfl⟩, hgain⟩
    rintro ⟨a, d, hd, hprogress⟩
    obtain ⟨y, _, hy⟩ := hmap a (by simpa using hprogress 0 (by decide))
    apply hfree
    refine ⟨y, q * d, Nat.mul_pos hq hd, ?_⟩
    intro i hi
    obtain ⟨z, hz, he⟩ := hmap _ (hprogress i hi)
    have heq : y + i * (q * d) = z := by
      rw [Nat.mul_add] at he
      rw [show q * (i * d) = i * (q * d) by ring] at he
      omega
    exact heq ▸ hz)
  refine ⟨K, hK, ?_⟩
  intro j A hA hfree
  have h := hbound j _ ⟨A, hA, hfree, rfl⟩
  rw [div_mul_eq_mul_div] at h
  exact (div_le_iff₀ (by positivity)).1 h

end OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R1_H1_R1_H1_R1
