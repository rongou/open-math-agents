import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H2_R3_H1_R1_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R3_H1_R1_H1_R1_H1_R1

open Finset Real

/-- A modulus with excess collisions among ordered pairs above its first block. -/
def H1 : Prop :=
  ∀ k : ℕ, 11 ≤ k → ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, 0 < N →
    ∀ A : Finset ℕ, A ⊆ Icc 1 N → (A : Set ℕ).IsAPOfLengthFree k →
    D * N < (A.card : ℝ) * log (N : ℝ) ^ 3 →
    ∃ q : ℕ, 2 ≤ q ∧ q ≤ N ∧
      log (N : ℝ) ^ 3 ≤ 2 * log ((N / q : ℕ) : ℝ) ^ 3 ∧
      let B := A.filter fun x => q ≤ x
      2 * (A.card : ℝ) ^ 2 <
        (q : ℝ) * (((B ×ˢ B).filter fun xy => xy.1 % q = xy.2 % q).card : ℝ)

/-- Partitioning the tail by Euclidean remainder counts points and ordered collisions. -/
def H2 : Prop :=
  ∀ (N q : ℕ) (A : Finset ℕ), 0 < q → A ⊆ Icc 1 N →
    let B := A.filter fun x => q ≤ x
    let F := (range q) ×ˢ ({q} : Finset ℕ)
    let c := fun p : ℕ × ℕ =>
      (((Icc 1 (N / q)).filter fun i => p.1 + p.2 * i ∈ A).card : ℝ)
    (∑ p ∈ F, c p) = B.card ∧
      (∑ p ∈ F, (c p) ^ 2) =
        (((B ×ˢ B).filter fun xy => xy.1 % q = xy.2 % q).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R3_H1_R1_H1_R1.H1 := by
  intro hmod hcount k hk
  obtain ⟨D, hD, h⟩ := hmod k hk
  refine ⟨D, hD, ?_⟩
  intro N hN A hA hf hd
  obtain ⟨q, hq, hqN, hlog, hcol⟩ := h N hN A hA hf hd
  have hqp : 0 < q := by omega
  refine ⟨N / q, Nat.div_pos hqN hqp, Nat.div_lt_self hN (by omega), hlog,
    (range q) ×ˢ ({q} : Finset ℕ), ?_, ?_⟩
  · intro p hp
    have he := mem_singleton.mp (mem_product.mp hp).2
    simpa [he] using hqp
  · dsimp only at hcol ⊢
    obtain ⟨hfirst, hsecond⟩ := hcount N q A hqp hA
    rw [hfirst, hsecond]
    have htail : ((A.filter fun x => q ≤ x).card : ℝ) ≤ A.card := by
      exact_mod_cast Finset.card_filter_le A _
    have hsize : ((N / q : ℕ) : ℝ) * q ≤ N := by
      exact_mod_cast Nat.div_mul_le_self N q
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have hqr : (0 : ℝ) < q := by exact_mod_cast hqp
    apply lt_of_mul_lt_mul_right _ hqr.le
    calc
      _ ≤ (2 * ((A.card : ℝ) / N) * (N / q : ℕ) * A.card) * q := by
        gcongr
      _ = (2 * ((A.card : ℝ) / N) * A.card) * (((N / q : ℕ) : ℝ) * q) := by ring
      _ ≤ (2 * ((A.card : ℝ) / N) * A.card) * N := by gcongr
      _ = 2 * (A.card : ℝ) ^ 2 := by field_simp
      _ < _ := by simpa [mul_comm] using hcol

end OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R3_H1_R1_H1_R1_H1_R1
