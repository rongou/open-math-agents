import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H2_R3_H2_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R3_H2_R2_H1_R2

open Real Finset

-- Quantitative density form of Szemerédi's theorem on an interval.
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ B : ℕ, ∀ (M q : ℕ) (S : Finset ℕ),
    S ⊆ Icc 1 M → M ≤ q * S.card →
    B * (2 + log (q + 1 : ℝ)) ^ B < log (M : ℝ) →
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

-- A color class has at least the average size on the positive interval.
def H2 : Prop :=
  ∀ (M q : ℕ) (f : ℕ → Fin q), ∃ c : Fin q,
    M ≤ q * ((Icc 1 M).filter fun n => f n = c).card

-- Round an exponential threshold up while retaining a uniform upper bound.
def H3 : Prop :=
  ∀ B : ℕ, ∃ C : ℕ, 1 ≤ C ∧ ∀ q : ℕ, ∃ M : ℕ,
    B * (2 + log (q + 1 : ℝ)) ^ B < log (M : ℝ) ∧
    (M : ℝ) ≤ exp (C * (2 + log (q + 1 : ℝ)) ^ C)

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R3_H2_R2.H1 := by
  intro hdensity hfiber hround k hk
  obtain ⟨B, hB⟩ := hdensity k hk
  obtain ⟨C, hC, hscale⟩ := hround B
  refine ⟨C, hC, ?_⟩
  intro q
  obtain ⟨M, hlo, hhi⟩ := hscale q
  refine ⟨M, hhi, ?_⟩
  intro f
  obtain ⟨c, hc⟩ := hfiber M q f
  obtain ⟨a, d, hd, hall⟩ := hB M q _ (filter_subset _ _) hc hlo
  have hfirst := mem_filter.mp (hall 0 (by omega))
  simp only [Nat.zero_mul, Nat.add_zero] at hfirst
  have hlast := mem_filter.mp (hall (k - 1) (by omega))
  refine ⟨a, d, (mem_Icc.mp hfirst.1).1, hd, (mem_Icc.mp hlast.1).2, ?_⟩
  intro i hi
  exact (mem_filter.mp (hall i hi)).2.trans hfirst.2.symm

end OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R3_H2_R2_H1_R2
