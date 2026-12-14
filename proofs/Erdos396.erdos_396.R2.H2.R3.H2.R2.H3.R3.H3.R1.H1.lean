import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R3_H3_R1

-- Shorter proof: ported from the twin step Erdos396.erdos_396.R2.H2.R1.H2.R3.H3.R3.H3.R2.H1 (identical hypothesis statement).
import Mathlib

open Finset

private def good (p d : ℕ) : Finset ℕ :=
  (range (p ^ d)).filter fun c => ∀ r ∈ range d, 2 * ((c / p ^ r) % p) < p

private theorem count_good (p d : ℕ) (hp : 2 ≤ p) :
    (good p d).card ≤ ((p + 1) / 2) ^ d := by
  induction d with
  | zero => simp [good]
  | succ d ih =>
    let two := (p + 1) / 2
    have hsub : good p (d + 1) ⊆ ((good p d).product (range two)).image
        (fun ab => ab.1 * p + ab.2) := by
      intro c hc
      have hc' := mem_filter.mp hc
      have hbound : c < p ^ d * p := by simpa [pow_succ] using hc'.1
      have hlo : 2 * (c % p) < p := by simpa using hc'.2 0 (mem_range.mpr (by omega))
      refine mem_image.mpr ⟨(c / p, c % p), mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · refine mem_filter.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega : 0 < p)).mpr hbound), ?_⟩
        intro r hr
        have h := hc'.2 (r + 1) (mem_range.mpr (by have := mem_range.mp hr; omega))
        simpa [Nat.div_div_eq_div_mul, pow_succ'] using h
      · exact mem_range.mpr (by dsimp [two]; omega)
      · simpa only [Nat.mul_comm] using Nat.div_add_mod c p
    calc
      (good p (d + 1)).card ≤ _ := card_le_card hsub
      _ ≤ ((good p d).product (range two)).card := card_image_le
      _ ≤ ((p + 1) / 2) ^ (d + 1) := by
        simpa [card_product, pow_succ, two] using Nat.mul_le_mul_right two ih

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R3_H3_R1.H1 := by
  exact count_good
