import OMAReductions.R_Erdos142_erdos_142_variants_lower_R11_H2_R2_H2_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R2_H2_R1_H2_R1

open Filter

/-- Some color class carries at least its proportional share of a finite set. -/
def H1 : Prop :=
  ∀ (r : ℕ), 0 < r → ∀ (S : Finset ℕ) (f : ℕ → Fin r),
    ∃ c : Fin r, S.card ≤ r * (S.filter fun x => f x = c).card

/-- The extremal density estimate at the inverse cubic logarithmic scale. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℕ,
    A ⊆ Finset.Icc 1 (4 ^ n) →
    (∀ a d : ℕ, 0 < d → ∃ i < k, a + i * d ∉ A) →
    n ^ 3 * A.card < 4 ^ n

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R2_H2_R1.H2 := by
  classical
  intro hp he k hk
  filter_upwards [he k hk, eventually_ge_atTop 1] with n hn hnpos
  intro f
  let S := Finset.Icc 1 (4 ^ n : ℕ)
  obtain ⟨c, hc⟩ := hp (n ^ 3) (by positivity) S f
  let A := S.filter fun x => f x = c
  have size : 4 ^ n ≤ n ^ 3 * A.card := by
    simpa [S, A, Nat.card_Icc] using hc
  have hit : ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
    by_contra! h
    exact (Nat.not_lt_of_ge size) (hn A (Finset.filter_subset _ _) h)
  obtain ⟨a, d, hd, ha⟩ := hit
  have hbase : a ∈ A := by simpa using ha 0 (by omega)
  refine ⟨a, d, hd, fun i hi => ?_⟩
  obtain ⟨hin, hcol⟩ := Finset.mem_filter.mp (ha i hi)
  exact ⟨hin, hcol.trans (Finset.mem_filter.mp hbase).2.symm⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R2_H2_R1_H2_R1
