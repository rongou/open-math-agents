import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R1_H1_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R1_H1_R2_H1_R1

/-- A finite density bound on dyadic intervals. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 1 → ∃ C : ℝ, ∀ n : ℕ, ∀ S : Finset ℕ,
    S ⊆ Finset.Ico (2^n) (2^(n+1)) → (S : Set ℕ).IsAPOfLengthFree k →
    (S.card : ℝ) ≤ C * 2^n / ((n : ℝ) + 1)^2

/-- Dyadic counting bounds with square-summable density imply convergence. -/
def H2 : Prop := by
  classical
  exact ∀ A : Set ℕ, ∀ C : ℝ,
    (∀ n : ℕ, (((Finset.Ico (2^n) (2^(n+1))).filter (· ∈ A)).card : ℝ)
      ≤ C * 2^n / ((n : ℝ) + 1)^2) →
    Summable (fun x : ℕ => if x ∈ A then (x : ℝ)⁻¹ else 0)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R1_H1_R2.H1 := by
  classical
  intro hcount hsum k hk ho A ha
  obtain ⟨C, hC⟩ := hcount k hk ho
  apply hsum A C
  intro n
  apply hC n _ (Finset.filter_subset _ _)
  apply (OMA.R_Erdos142_erdos_142_variants_lower_R42.apFree_iff (by omega : 1 < k)).2
  rintro ⟨a, d, hd, h⟩
  apply (OMA.R_Erdos142_erdos_142_variants_lower_R42.apFree_iff (by omega : 1 < k)).1 ha
  exact ⟨a, d, hd, fun i hi => (Finset.mem_filter.mp (h i hi)).2⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R1_H1_R2_H1_R1
