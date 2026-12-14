import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R12_H2_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R12_H2_R2_H1_R1

open Real

/-- Quantitative Varnavides estimate, counting ordered start and difference
pairs and including constant progressions. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ,
    ∀ (N : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ B : Set ℕ, B ⊆ Set.Icc 1 N → δ * N ≤ (B.ncard : ℝ) →
        (N : ℝ) ^ 2 / exp (C * (1 + log (1 / δ)) ^ D) ≤
          ({p : ℕ × ℕ | ∀ i < k, p.1 + i * p.2 ∈ B}.ncard : ℝ)

/-- The zero-difference pairs contribute at most one pair per interval point. -/
def H2 : Prop :=
  ∀ (k N : ℕ), 2 ≤ k → ∀ B : Set ℕ, B ⊆ Set.Icc 1 N →
    N < {p : ℕ × ℕ | ∀ i < k, p.1 + i * p.2 ∈ B}.ncard →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ B

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R12_H2_R2.H1 := by
  intro hcount hextract k hk
  obtain ⟨C, hC, D, hbound⟩ := hcount k hk
  refine ⟨C, hC, D, ?_⟩
  intro N δ hδ hδone hscale B hB hdense
  have hbase : 0 ≤ log (1 / δ) := log_nonneg ((one_le_div hδ).2 hδone)
  have hscale_pos : 0 < C * (1 + log (1 / δ)) ^ D := by positivity
  have hN : (0 : ℝ) < N := by
    by_contra! h
    have hz : (N : ℝ) = 0 := le_antisymm h (by positivity)
    rw [hz, log_zero] at hscale
    linarith
  have he := exp_lt_exp.mpr hscale
  rw [exp_log hN] at he
  have hlt : (N : ℝ) < (N : ℝ) ^ 2 / exp (C * (1 + log (1 / δ)) ^ D) := by
    apply (lt_div_iff₀ (exp_pos _)).2
    simpa only [pow_two] using mul_lt_mul_of_pos_left he hN
  apply hextract k N (by omega) B hB
  exact_mod_cast hlt.trans_le (hbound N δ hδ hδone B hB hdense)

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R12_H2_R2_H1_R1
