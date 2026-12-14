import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2_H2_R1
import Mathlib

/-! A quantitative count of four-term progressions forces decay by diagonal removal. -/
-- Source: reductions/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H1.R2.H2.R1.lean

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2_H2_R1_H2_R1

open Filter Finset
open scoped Classical

/-- Supersaturation in the prime group, counting by the first two entries. -/
def H1 : Prop :=
  ∃ D K : ℝ, 0 < D ∧ 1 ≤ K ∧
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ E : Finset (ZMod p), 0 < E.card →
      (p : ℝ) ^ 2 * Real.exp (-D * (1 + Real.log ((p : ℝ) / E.card)) ^ K) ≤
        (((E.product E).filter (fun z =>
          ∀ i : ℕ, i < 4 → z.1 + (i : ZMod p) * (z.2 - z.1) ∈ E)).card : ℝ)

/-- Scalar inversion of the diagonal bound. -/
def H2 : Prop :=
  ∀ D K : ℝ, 0 < D → 1 ≤ K →
    ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
      ∀ᶠ p : ℕ in atTop, ∀ m : ℕ, m ≤ p →
        (0 < m → (p : ℝ) ^ 2 * Real.exp (-D * (1 + Real.log ((p : ℝ) / m)) ^ K) ≤ m) →
        (m : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2_H2_R1.H2 := by
  classical
  rintro ⟨D, K, hd, hk, count⟩ invert
  obtain ⟨C, c, ε, hC, hc, he, solve⟩ := invert D K hd hk
  refine ⟨C, c, ε, hC, hc, he, ?_⟩
  filter_upwards [count, solve] with p lower upper
  intro hp E free
  letI : NeZero p := ⟨hp.ne_zero⟩
  have small : E.card ≤ p := by
    simpa only [ZMod.card] using (Finset.card_le_univ E)
  apply upper E.card small
  intro pos
  apply (lower hp E pos).trans
  apply Nat.cast_le.mpr
  refine le_trans (card_le_card (t := E.image (fun a => (a, a))) ?_) card_image_le
  intro z hz
  obtain ⟨hm, prog⟩ := mem_filter.mp hz
  have hzero : z.2 - z.1 = 0 := by
    by_contra hn
    exact free ⟨z.1, z.2 - z.1, hn, prog⟩
  exact mem_image.mpr ⟨z.1, (mem_product.mp hm).1, Prod.ext rfl (sub_eq_zero.mp hzero).symm⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2_H2_R1_H2_R1
