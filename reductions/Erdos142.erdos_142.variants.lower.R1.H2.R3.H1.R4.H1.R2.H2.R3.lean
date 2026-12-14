import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2

/-!
# Quarter-interval balance and affine pullback 4-AP-freeness reduction

Raising `A` to `A ≥ 5` (with `B ≥ 1`) forces `exp (A * log (4N / |S|)^B) > exp 5 > 128`,
yielding `128 ≤ N` and ensuring every quarter-interval `q * (N / 4) + j` (`q < 4`, `1 ≤ j ≤ N / 4`)
satisfies the length bound `N / exp(...) ≤ N / 4` (`H1`). Together with quarter-interval
containment and covering (`H2`) and affine pullback preservation of 4-AP-freeness (`H3`),
any density excess on one of the four quarters closes the density increment immediately,
reducing the sparse balanced 4-AP-free problem to the quarter-balanced regime (`H4`).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R3

/-- Real-analytic threshold for `A ≥ 5`, `B ≥ 1`: forces `128 ≤ N` and length bound `≤ N / 4`. -/
def H1 : Prop :=
  ∀ (N s : ℕ) (A B : ℝ), 5 ≤ A → 1 ≤ B → 0 < s → s ≤ N →
    Real.exp (A * Real.log (4 * (N : ℝ) / (s : ℝ)) ^ B) ≤ (N : ℝ) →
    128 ≤ N ∧
      (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (s : ℝ)) ^ B) ≤ ((N / 4 : ℕ) : ℝ)

/-- Containment and covering bound for the four consecutive quarter-intervals of `[1, N]`. -/
def H2 : Prop :=
  ∀ (N : ℕ) (S : Finset ℕ), 16 ≤ N → S ⊆ Finset.Icc 1 N →
    (∀ q < 4, ∀ j ∈ Finset.Icc 1 (N / 4), q * (N / 4) + 1 * j ∈ Finset.Icc 1 N) ∧
    S.card ≤ (∑ q ∈ Finset.range 4,
      ((Finset.Icc 1 (N / 4)).filter (fun j => q * (N / 4) + 1 * j ∈ S)).card) + 3

/-- Every positive-step affine pullback of a 4-AP-free set remains 4-AP-free. -/
def H3 : Prop :=
  ∀ (a d M : ℕ) (S : Finset ℕ), 0 < d → (S : Set ℕ).IsAPOfLengthFree 4 →
    (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S) : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4

/-- Sparse 4-AP-free density increment restricted to `128 ≤ N` and four balanced 4-AP-free quarters. -/
def H4 : Prop :=
  ∃ A B c0 : ℝ, 5 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧
  ∀ (N : ℕ) (S : Finset ℕ), 128 ≤ N → S ⊆ Finset.Icc 1 N →
    (S : Set ℕ).IsAPOfLengthFree 4 → 0 < S.card → S.card ^ 2 < N →
    (∀ q < 4, (((Finset.Icc 1 (N / 4)).filter (fun j => q * (N / 4) + 1 * j ∈ S) : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4) →
    S.card ≤ (∑ q ∈ Finset.range 4,
      ((Finset.Icc 1 (N / 4)).filter (fun j => q * (N / 4) + 1 * j ∈ S)).card) + 3 →
    Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (N : ℝ) →
    (((Finset.Icc 1 (N / 2)).filter (fun j => 0 + 1 * j ∈ S)).card : ℝ) <
      (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) →
    (((Finset.Icc 1 (N / 2)).filter (fun j => N / 2 + 1 * j ∈ S)).card : ℝ) <
      (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) →
    (((Finset.Icc 1 (N / 2)).filter (fun j => 0 + 2 * j ∈ S)).card : ℝ) <
      (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) →
    (((Finset.Icc 1 ((N - 1) / 2)).filter (fun j => 1 + 2 * j ∈ S)).card : ℝ) <
      (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (((N - 1) / 2 : ℕ) : ℝ) →
    (∀ q < 4, (((Finset.Icc 1 (N / 4)).filter (fun j => q * (N / 4) + 1 * j ∈ S)).card : ℝ) <
      (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 4 : ℕ) : ℝ)) →
    ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
      (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
      (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (M : ℝ) ∧
      (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
        (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card : ℝ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2.H2 := by
  intro h1 h2 h3 h4
  rcases h4 with ⟨A, B, c0, hA, hB, hc0, hmain⟩
  refine ⟨A, B, c0, by linarith, hB, hc0, ?_⟩
  intro N S hN16 hSsub hfree hSpos hSsq hexp hb1 hb2 hb3 hb4
  have hSleN : S.card ≤ N := by simpa using Finset.card_le_card hSsub
  obtain ⟨hN128, hlen4⟩ := h1 N S.card A B hA hB hSpos hSleN hexp
  obtain ⟨hcont, hcov⟩ := h2 N S hN16 hSsub
  have hqfree : ∀ q < 4,
      (((Finset.Icc 1 (N / 4)).filter (fun j => q * (N / 4) + 1 * j ∈ S) : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4 :=
    fun q _ => h3 (q * (N / 4)) 1 (N / 4) S (by omega) hfree
  by_cases hqbal :
      ∀ q < 4, (((Finset.Icc 1 (N / 4)).filter (fun j => q * (N / 4) + 1 * j ∈ S)).card : ℝ) <
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 4 : ℕ) : ℝ)
  · exact hmain N S hN128 hSsub hfree hSpos hSsq hqfree hcov hexp hb1 hb2 hb3 hb4 hqbal
  · push_neg at hqbal
    obtain ⟨q, hq4, hge⟩ := hqbal
    exact ⟨q * (N / 4), 1, N / 4, by omega, by omega, hcont q hq4, hlen4, hge⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R3
