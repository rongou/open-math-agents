import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H3_R2_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R2_H1_R1_H1_R1

open Real

/-- Extremal estimate for progression-free subsets of dyadic intervals. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ K ε : ℝ, 0 < K ∧ 0 < ε ∧ ∀ m : ℕ,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 (2 ^ m) →
    (∀ a d : ℕ, 0 < d → ∃ i < k, a + i * d ∉ A) →
    (A.card : ℝ) ≤ K * (2 : ℝ) ^ m * exp (-((m : ℝ) ^ ε))

/-- Rounding the interval up to a dyadic scale preserves exponential decay
strong enough to beat the reciprocal density. -/
def H2 : Prop :=
  ∀ K ε : ℝ, 0 < K → 0 < ε → ∃ C : ℕ, ∀ N r : ℕ, 0 < N → 0 < r →
    C * (1 + log (r : ℝ)) ^ C ≤ log (N : ℝ) →
    ∃ m : ℕ, N ≤ 2 ^ m ∧
      (r : ℝ) * (K * (2 : ℝ) ^ m * exp (-((m : ℝ) ^ ε))) < N

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R2_H1_R1.H1 := by
  intro hext hscale k hk
  obtain ⟨K, ε, hK, hε, hbound⟩ := hext k hk
  obtain ⟨C, hC⟩ := hscale K ε hK hε
  refine ⟨C, ?_⟩
  intro N r hr hlog A hsub hcard hN
  obtain ⟨m, hm, hsmall⟩ := hC N r hN hr hlog
  by_contra hfree
  push_neg at hfree
  have hdyad : A ⊆ Finset.Icc 1 (2 ^ m) := fun x hx =>
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hsub hx)).1,
      (Finset.mem_Icc.mp (hsub hx)).2.trans hm⟩
  have hlow : (N : ℝ) ≤ (r : ℝ) * A.card := by exact_mod_cast hcard
  exact (not_lt_of_ge (hlow.trans (mul_le_mul_of_nonneg_left
    (hbound m A hdyad hfree) (by positivity)))) hsmall

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R2_H1_R1_H1_R1
