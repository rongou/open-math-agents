import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H4_R3

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R2

open Erdos142 Filter OMA.R_Erdos142_erdos_142_variants_lower_R40

/-- The fixed-length extremal bound restricted to the scales used by the coloring. -/
def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∃ b : ℝ, 0 < b ∧ ∀ᶠ j : ℕ in atTop,
    (r k (4 ^ j) : ℝ) ≤ (4 : ℝ) ^ j / Real.exp ((j : ℝ) ^ b)

/-- Every stretched exponential eventually dominates the quadratic palette budget. -/
def H2 : Prop :=
  ∀ b C : ℝ, 0 < b → 0 < C → ∀ᶠ j : ℕ in atTop,
    C * (j : ℝ) ^ 2 < Real.exp ((j : ℝ) ^ b)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R3.H2 := by
  intro extremal growth k hk C hC
  obtain ⟨b, hb, bound⟩ := extremal k hk
  filter_upwards [bound, growth b C hb hC] with j hj hg
  intro t ht
  let I := Finset.Icc 1 (4 ^ j)
  have hm : (((I.image t).card : ℝ) * r k (4 ^ j)) < (4 : ℝ) ^ j := by
    calc
      _ ≤ ((I.image t).card : ℝ) * ((4 : ℝ) ^ j / Real.exp ((j : ℝ) ^ b)) :=
        mul_le_mul_of_nonneg_left hj (by positivity)
      _ < Real.exp ((j : ℝ) ^ b) * ((4 : ℝ) ^ j / Real.exp ((j : ℝ) ^ b)) :=
        mul_lt_mul_of_pos_right (lt_of_le_of_lt ht hg) (by positivity)
      _ = _ := by field_simp
  have hn : (I.image t).card * r k (4 ^ j) < 4 ^ j := by exact_mod_cast hm
  have hc : (I.image t).card * r k (4 ^ j) < I.card := by simpa [I, Nat.card_Icc] using hn
  obtain ⟨c, _, hbig⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := t) (fun x hx => Finset.mem_image_of_mem t hx) hc
  let S := I.filter fun x => t x = c
  have hfree : ¬ (S : Set ℕ).IsAPOfLengthFree k := by
    intro hf
    exact (not_lt_of_ge (card_le_r (Finset.filter_subset _ _) hf)) hbig
  rw [apFree_iff (by omega : 1 < k)] at hfree
  obtain ⟨a, d, hd, hs⟩ := Classical.not_not.mp hfree
  have hmemb (i : ℕ) (hi : i < k) := Finset.mem_filter.mp (show a + i * d ∈ S from hs i hi)
  have ha : t a = c := by simpa using (hmemb 0 (by omega)).2
  exact ⟨a, d, hd, fun i hi => ⟨(hmemb i hi).1, (hmemb i hi).2.trans ha.symm⟩⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R2
