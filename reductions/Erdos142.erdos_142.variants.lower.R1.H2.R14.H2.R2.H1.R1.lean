import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R2_H1_R1

/-- The quantitative progression density estimate on each dyadic shell.
The constant absorbs the finitely many small shells, including zero. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ A : ℕ, ∀ (S : Finset ℕ), (S : Set ℕ).IsAPOfLengthFree k →
    ∀ t : ℕ, (S.filter (fun n => Nat.log 2 n = t)).card * (t + 1) ^ 5 ≤ A * 2 ^ t

/-- Dyadic summation for arbitrary finite sets. On shell t the weight is
at most t cubed over two to the t, leaving an inverse square to sum. -/
def H2 : Prop :=
  ∀ (A : ℕ) (S : Finset ℕ),
    (∀ t : ℕ, (S.filter (fun n => Nat.log 2 n = t)).card * (t + 1) ^ 5 ≤ A * 2 ^ t) →
    ∑ n ∈ S, ((Nat.log 2 n : ℕ) : ℝ) ^ 3 / (n : ℝ) ≤ 2 * (A : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R2.H1 := by
  intro density dyadic k hk
  obtain ⟨A, hA⟩ := density k hk
  refine ⟨2 * A, fun S hS => ?_⟩
  exact_mod_cast dyadic A S (hA S hS)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R2_H1_R1
