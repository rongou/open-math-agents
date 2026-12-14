import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H2_R1
import Mathlib

/-! Deduce the six-term criterion from cofinal longer progression bounds. -/
-- Source: reductions/Erdos142.erdos_142.variants.lower.R3.H2.R3.H2.R1.H2.R1.lean

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H2_R1_H3_R1

open Filter Real Finset

/-- Prime-cyclic bounds at arbitrarily large progression lengths. -/
def H1 : Prop :=
  ∀ m : ℕ, 7 ≤ m → ∃ k : ℕ, m ≤ k ∧
    ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ C * (p : ℝ) * exp (-c * log (log (p : ℝ)) ^ (1 + η))

/-- Absorb a fixed factor by halving the positive rate. -/
def H2 : Prop :=
  ∀ C c η : ℝ, 0 < C → 0 < c → 0 < η → ∀ᶠ p : ℕ in atTop,
    C * exp (-c * log (log (p : ℝ)) ^ (1 + η)) ≤
      exp (-(c / 2) * log (log (p : ℝ)) ^ (1 + η))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H2_R1.H3 := by
  intro bounds absorb
  constructor
  · obtain ⟨k, hk, C, c, η, hC, hc, hη, hb⟩ := bounds 7 le_rfl
    refine ⟨1 + η, c / 2, by linarith, by positivity, ?_⟩
    filter_upwards [hb, absorb C c η hC hc hη] with p hp hrate
    intro hprime E
    dsimp only
    intro hdense _
    by_contra hfree
    have hcard := hp hprime.out E (by
      rintro ⟨a, d, hd, h⟩
      exact hfree ⟨a, d, hd, fun i hi => h i (by omega)⟩)
    rw [mul_comm C (p : ℝ), mul_assoc] at hcard
    exact (not_lt_of_ge (hcard.trans
      (mul_le_mul_of_nonneg_left hrate (Nat.cast_nonneg p)))) hdense
  · intro m hm
    obtain ⟨k, hk, C, c, η, hC, hc, hη, hb⟩ := bounds m hm
    refine ⟨C, c, η, hC, hc, hη, ?_⟩
    filter_upwards [hb] with p hp hprime E hfree
    apply hp hprime E
    rintro ⟨a, d, hd, h⟩
    exact hfree ⟨a, d, hd, fun i hi => h i (lt_of_lt_of_le hi hk)⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H2_R1_H3_R1
