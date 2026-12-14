import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H3_R3

/-! A density bound and finite pigeonhole imply the five-term coloring estimate. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R3_H2_R1

open Filter Erdos142 R_Erdos142_erdos_142_variants_lower_R40

/-- The exponent-three logarithmic saving for the five-term extremal function,
specialized to powers of four (Quasipolynomial Bounds for Arithmetic Progressions). -/
def H1 : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ j : ℕ in atTop,
    (r 5 (4 ^ j) : ℝ) * (j : ℝ) ^ 3 ≤ K * 4 ^ j

/-- Some color class occupies at least the average share of a finite interval. -/
def H2 : Prop :=
  ∀ N q : ℕ, ∀ c : ℕ → Fin q, ∃ t : Fin q,
    N ≤ q * ((Finset.Icc 1 N).filter (fun x => c x = t)).card

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R3.H2 := by
  intro hbound hpigeon C hC
  obtain ⟨K, hK, hest⟩ := hbound
  obtain ⟨J, hJ⟩ := exists_nat_gt (C * K)
  filter_upwards [hest, eventually_ge_atTop J] with j hj hjJ
  intro q hq c
  obtain ⟨t, ht⟩ := hpigeon (4 ^ j) q c
  let A := (Finset.Icc 1 (4 ^ j)).filter (fun x => c x = t)
  have hsub : A ⊆ Finset.Icc 1 (4 ^ j) := Finset.filter_subset _ _
  have hlarge : (4 : ℝ) ^ j ≤ (q : ℝ) * A.card := by exact_mod_cast ht
  have hCK : C * K < (j : ℝ) := hJ.trans_le (by exact_mod_cast hjJ)
  have hjpos : (0 : ℝ) < j := (mul_pos hC hK).trans hCK
  have hprog : ¬ (A : Set ℕ).IsAPOfLengthFree ((5 : ℕ) : ℕ∞) := by
    intro hf
    have hcard : (A.card : ℝ) ≤ r 5 (4 ^ j) := by exact_mod_cast card_le_r hsub hf
    have h := calc
      (4 : ℝ) ^ j * (j : ℝ) ^ 3 ≤ (C * j ^ 2 * (r 5 (4 ^ j) : ℝ)) * j ^ 3 := by
        exact mul_le_mul_of_nonneg_right (hlarge.trans (mul_le_mul hq hcard (by positivity)
          (by positivity))) (by positivity)
      _ = (C * j ^ 2) * ((r 5 (4 ^ j) : ℝ) * j ^ 3) := by ring
      _ ≤ (C * j ^ 2) * (K * 4 ^ j) := mul_le_mul_of_nonneg_left hj (by positivity)
    have hs := mul_lt_mul_of_pos_right hCK (show 0 < (4 : ℝ) ^ j * (j : ℝ) ^ 2 by positivity)
    nlinarith only [h, hs]
  rw [apFree_iff (by decide : 1 < 5), not_not] at hprog
  obtain ⟨a, d, hd, ha⟩ := hprog
  have hm (i : ℕ) (hi : i < 5) := Finset.mem_filter.mp (ha i hi : a + i * d ∈ A)
  have ha0 : c a = t := by simpa using (hm 0 (by decide)).2
  exact ⟨a, d, hd, fun i hi => ⟨(hm i hi).1, (hm i hi).2.trans ha0.symm⟩⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R3_H2_R1
