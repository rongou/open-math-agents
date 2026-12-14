import OMAReductions.R_Erdos142_erdos_142_variants_lower_R48_H1_R3

namespace OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R3_H1_R1

/-- On a single interval from M to M squared, progression avoidance forces
geometric decay of reciprocal mass in the double logarithmic scale index. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ q D : ℝ, 0 < q ∧ q < 1 ∧ 0 ≤ D ∧
    ∀ (j : ℕ) (B : Finset ℕ),
      B ⊆ Finset.Ico (2 ^ (2 ^ j : ℕ)) (2 ^ (2 ^ (j + 1) : ℕ)) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ B) →
      ∑ n ∈ B, (1 : ℝ) / n ≤ D * q ^ j

/-- A geometric bound on the reciprocal mass of each block yields a finite
logarithmic moment. Choose s positive with two to the s times q below one,
then bound the logarithm by its value at the right endpoint in each block. -/
def H2 : Prop :=
  ∀ q D : ℝ, 0 < q → q < 1 → 0 ≤ D → ∃ s C : ℝ, 0 < s ∧
    ∀ A : Finset ℕ,
      (∀ j : ℕ, ∑ n ∈ A ∩ Finset.Ico (2 ^ (2 ^ j : ℕ)) (2 ^ (2 ^ (j + 1) : ℕ)),
        (1 : ℝ) / n ≤ D * q ^ j) →
      ∑ n ∈ A, (Real.log (n : ℝ)) ^ s / n ≤ C

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R3.H1 := by
  intro hblock hsum k hk
  obtain ⟨q, D, hq, hlt, hD, hb⟩ := hblock k hk
  obtain ⟨s, C, hs, hC⟩ := hsum q D hq hlt hD
  refine ⟨s, C, hs, fun A hA => hC A fun j => ?_⟩
  apply hb j _ (fun n hn => (Finset.mem_inter.mp hn).2)
  rintro ⟨a, d, hd, hall⟩
  exact hA ⟨a, d, hd, fun i hi => (Finset.mem_inter.mp (hall i hi)).1⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R3_H1_R1
