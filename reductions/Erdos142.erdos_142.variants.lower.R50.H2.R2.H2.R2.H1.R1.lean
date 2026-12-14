import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R2_H1_R1

open Filter Real Finset

/-- Quantitative supersaturation including progressions of difference zero. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
    ∀ N : ℕ, 0 < N → ∀ S : Finset ℕ, S ⊆ Icc 1 N → S.Nonempty →
      ∃ P : Finset (ℕ × ℕ),
        (∀ p ∈ P, ∀ j < k, p.1 + j * p.2 ∈ S) ∧
        exp (-A * (log (2 * N / (S.card : ℝ))) ^ B) * (N : ℝ) ^ 2 ≤ P.card

/-- Above the stretched exponential density threshold, the count exceeds N. -/
def H2 : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ c e : ℝ, 0 < c ∧ 0 < e ∧
    ∀ᶠ N : ℕ in atTop, ∀ s : ℝ, s ≤ N →
      exp (-c * (log N) ^ e) * N < s →
      (N : ℝ) < exp (-A * (log (2 * N / s)) ^ B) * (N : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R2.H1 := by
  intro count estimate k hk
  obtain ⟨A, B, hA, hB, hcount⟩ := count k hk
  obtain ⟨c, e, hc, he, hest⟩ := estimate A B hA hB
  refine ⟨1, c, e, zero_lt_one, hc, he, ?_⟩
  filter_upwards [hest, eventually_ge_atTop (1 : ℕ)] with N hN hpos
  intro S hS hdense
  rw [one_mul] at hdense
  have hcard : S.card ≤ N := by simpa [Nat.card_Icc] using card_le_card hS
  have hspos : (0 : ℝ) < S.card :=
    lt_of_le_of_lt (mul_nonneg (exp_pos _).le (Nat.cast_nonneg N)) hdense
  obtain ⟨P, hp, hlarge⟩ := hcount N hpos S hS (card_pos.mp (by exact_mod_cast hspos))
  have hlt : N < P.card := by
    exact_mod_cast (hN S.card (by exact_mod_cast hcard) hdense).trans_le hlarge
  by_contra h
  have hsub : P ⊆ S ×ˢ ({0} : Finset ℕ) := by
    intro p hmem
    have hz : p.2 = 0 := by
      by_contra hn
      exact h ⟨p.1, p.2, Nat.pos_of_ne_zero hn, hp p hmem⟩
    exact mem_product.mpr ⟨by simpa using hp p hmem 0 (by omega), by simp [hz]⟩
  have hle : P.card ≤ S.card := by simpa using card_le_card hsub
  omega

end OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R2_H1_R1
