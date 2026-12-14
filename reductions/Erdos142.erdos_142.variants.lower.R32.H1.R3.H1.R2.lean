import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H1_R3

namespace OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2

open Filter Real

/-- Supersaturation at inverse polylogarithmic density. A largest colour class
contains many distinct three-term progressions, counted by start and step. -/
def H1 : Prop :=
  ∀ γ : ℝ, 0 < γ → ∀ᶠ N : ℕ in atTop,
    ∀ q : ℕ, (q : ℝ) ≤ 4 * log (N : ℝ) ^ (3 : ℝ) → ∀ c : ℕ → Fin q,
      ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ (∃ j, ∀ x ∈ A, c x = j) ∧
        (N : ℝ)^2 / exp (log (N : ℝ) ^ γ) <
          (((A ×ˢ Finset.Icc 1 N).filter fun p =>
            p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A).card : ℝ)

/-- Extremal three-progression count in a set avoiding a longer progression.
The saving exponent may depend on the forbidden length. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → 5 ∣ k → ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ N : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A) →
      (((A ×ˢ Finset.Icc 1 N).filter fun p =>
        p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A).card : ℝ) ≤
        (N : ℝ)^2 / exp (log (N : ℝ) ^ γ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3.H1 := by
  intro hmany hfew
  refine ⟨1, by norm_num, ?_⟩
  intro k hk hfive
  obtain ⟨γ, hγ, hbound⟩ := hfew k hk hfive
  filter_upwards [hmany γ hγ, hbound] with N hclass hcap
  intro q hq c
  obtain ⟨A, hA, ⟨j, hj⟩, hcount⟩ := hclass q (by convert hq using 1 <;> norm_num) c
  have hap : ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
    by_contra h
    exact (not_lt_of_ge (hcap A hA h)) hcount
  obtain ⟨a, d, hd, hall⟩ := hap
  have ha : a ∈ A := by simpa using hall 0 (by omega)
  refine ⟨a, d, (Finset.mem_Icc.mp (hA ha)).1, hd, ?_⟩
  intro i hi
  exact ⟨(Finset.mem_Icc.mp (hA (hall i hi))).2, (hj _ (hall i hi)).trans (hj _ ha).symm⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2
