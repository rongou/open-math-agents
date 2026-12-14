import OMAReductions.R_Erdos456_erdos_456_variants_linniks_theorem_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos456_erdos_456_variants_linniks_theorem_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos456_erdos_456_variants_linniks_theorem_R1_H1_R1.H1
  classical
  have hex : ∀ M : ℕ, ∃ ℓ : ℕ, 1 ≤ M → (Nat.Prime ℓ ∧ M ∣ ℓ - 1) := by
    intro M
    by_cases hM : 1 ≤ M
    · obtain ⟨p, hp, -, hmod⟩ := Nat.exists_prime_gt_modEq_one 0 (by omega : M ≠ 0)
      refine ⟨p, fun _ => ⟨hp, ?_⟩⟩
      exact (Nat.modEq_iff_dvd' hp.one_lt.le).mp hmod.symm
    · exact ⟨0, fun h => absurd h hM⟩
  choose f hf using hex
  have hS : (0 : ℝ) ≤ ∑ M ∈ Finset.range 1001, (f M : ℝ) :=
    Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  refine ⟨(∑ M ∈ Finset.range 1001, (f M : ℝ)) + 1, 1, by linarith, le_refl 1, ?_⟩
  intro M hM1 hM2
  obtain ⟨hp, hd⟩ := hf M hM1
  refine ⟨f M, hp, hd, ?_⟩
  have hle : (f M : ℝ) ≤ ∑ M' ∈ Finset.range 1001, (f M' : ℝ) :=
    Finset.single_le_sum (f := fun M' => (f M' : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_range.mpr (by omega))
  have hM : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  rw [pow_one]
  nlinarith
