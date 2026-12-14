import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H1_R2_H2_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R2_H2_R1_H1_R1

open Real

/-- Dyadic interval case of the quasipolynomial extremal bound. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ A ⊆ Finset.range (2 ^ n),
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A) →
      (A.card : ℝ) ≤ (2 : ℝ) ^ n * exp (-((n : ℝ) ^ c))

/-- Rounding up to a dyadic interval preserves a strict density margin. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∀ n₀ : ℕ, ∃ C : ℕ, ∀ N m : ℕ, 0 < m →
    (2 + log (m : ℝ)) ^ C ≤ log (N : ℝ) →
    ∃ n ≥ n₀, N ≤ 2 ^ n ∧
      (m : ℝ) * ((2 : ℝ) ^ n * exp (-((n : ℝ) ^ c))) < N

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R2_H2_R1.H1 := by
  intro extremal rounding k hk
  obtain ⟨c, hc, n₀, bound⟩ := extremal k hk
  obtain ⟨C, threshold⟩ := rounding c hc n₀
  refine ⟨C, ?_⟩
  intro N m hm hlog A hA hdense
  obtain ⟨n, hn, hN, hsmall⟩ := threshold N m hm hlog
  by_contra hfree
  have hcard := bound n hn A (hA.trans (Finset.range_mono hN)) hfree
  have hle : (N : ℝ) ≤ (m : ℝ) * A.card := by exact_mod_cast hdense
  exact (not_lt_of_ge (hle.trans (mul_le_mul_of_nonneg_left hcard (by positivity)))) hsmall

end OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R2_H2_R1_H1_R1
