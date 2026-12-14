import OMAReductions.R_Erdos142_erdos_142_variants_lower_R22_H1_R3_H1_R1

/-! Reduce the uniform finite bound to summability and a gluing lemma. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R3_H1_R1_H1_R1

/-- The infinite reciprocal-sum progression conjecture, for each fixed length. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ S : Set ℕ, S.IsAPOfLengthFree k →
    Summable (fun a : S ↦ ((a.val : ℕ) : ℝ)⁻¹)

/-- Glue finite examples of arbitrarily large mass into a single free set.
One can discard successively longer initial segments and keep one residue class
of sufficiently narrow geometric shells to separate blocks across gaps. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    (∀ B : ℝ, ∃ A : Finset ℕ, (A : Set ℕ).IsAPOfLengthFree k ∧
      B < ∑ a ∈ A, (a : ℝ)⁻¹) →
    ∃ S : Set ℕ, S.IsAPOfLengthFree k ∧
      ¬ Summable (fun a : S ↦ ((a.val : ℕ) : ℝ)⁻¹)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R3_H1_R1.H1 := by
  intro hinfinite hglue k hk
  by_contra h
  push Not at h
  obtain ⟨S, hfree, hdiv⟩ := hglue k hk h
  exact hdiv (hinfinite k hk S hfree)

end OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R3_H1_R1_H1_R1
