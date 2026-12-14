import OMAReductions.R_Erdos142_erdos_142_variants_lower_R22_H1_R1_H1_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R1_H1_R2_H1_R1

open Real

/-- Supersaturation, counting constant progressions as well. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ m N : ℕ, 1 ≤ m → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      N * exp (-(m : ℝ)) ≤ S.card →
        (N : ℝ) ^ 2 * exp (-(C * (m : ℝ) ^ D)) ≤
          (((S ×ˢ Finset.range (N + 1)).filter
            (fun p => ∀ i ∈ Finset.range k, p.1 + i * p.2 ∈ S)).card : ℝ)

/-- Above a larger exponential scale the supersaturation count exceeds the diagonal. -/
def H2 : Prop :=
  ∀ C D : ℝ, 0 < C → 0 < D → ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
    ∀ m N : ℕ, 1 ≤ m → exp (A * (m : ℝ) ^ B) ≤ N →
      (N : ℝ) < (N : ℝ) ^ 2 * exp (-(C * (m : ℝ) ^ D))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R1_H1_R2.H1 := by
  intro count scale k hk
  obtain ⟨C, D, hC, hD, hc⟩ := count k hk
  obtain ⟨A, B, hA, hB, hs⟩ := scale C D hC hD
  refine ⟨A, B, hA, hB, ?_⟩
  intro m N hm hN S hS hd
  by_contra hfree
  have hsub : ((S ×ˢ Finset.range (N + 1)).filter
      (fun p => ∀ i ∈ Finset.range k, p.1 + i * p.2 ∈ S)) ⊆
      S ×ˢ ({0} : Finset ℕ) := by
    intro p hp
    obtain ⟨hpS, hall⟩ := Finset.mem_filter.mp hp
    have hz : p.2 = 0 := by
      by_contra hn
      exact hfree ⟨p.1, p.2, Nat.pos_of_ne_zero hn, fun i hi => hall i (Finset.mem_range.mpr hi)⟩
    exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp hpS).1, by simp [hz]⟩
  have hb := Finset.card_le_card hsub
  simp only [Finset.card_product, Finset.card_singleton, mul_one] at hb
  have hn : S.card ≤ N := (Finset.card_le_card hS).trans_eq (Nat.card_Icc 1 N)
  exact (not_lt_of_ge (show (_ : ℝ) ≤ (N : ℝ) by exact_mod_cast hb.trans hn))
    ((hs m N hm hN).trans_le (hc m N hm S hS hd))

end OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R1_H1_R2_H1_R1
