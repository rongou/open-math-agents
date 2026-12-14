import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2_H3_R2
import Mathlib

-- Step Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R2.H3.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R2.H3.R2
-- Credit: @ewre324
-- Reused by lts-wiki: OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2_H3_R2.H2 states the same proposition as OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R3.H2,
-- solved in proofs/Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R3.H3.R3.H2.lean (LTS e2760a0). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e2760a0cd76535425b47f935ecb0b2ee5ca77d68/proofs/Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R3.H3.R3.H2.lean (via LTS Wiki)

/-!
# Proof of `Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R3.H3.R3.H2`

For any fixed slope `m : ℝ`, a non-vertical line of slope `m` is uniquely determined by its
intercept `p 1 - m * p 0`. Hence line-injectivity of `T` makes `t ↦ (t.1 : ℝ²) 1 - m * (t.1 : ℝ²) 0`
injective on the slope-`m` triples of `T`, bounding their count by `S.card`.
-/

open EuclideanGeometry Finset
open scoped BigOperators Classical EuclideanGeometry

private lemma slope_line_mem (m : ℝ) {p q : ℝ²} (hx : p 0 ≠ q 0)
    (heq : p 1 - m * p 0 = q 1 - m * q 0) :
    ∀ w : ℝ², w ∈ line[ℝ, p, q] ↔ w 1 - m * w 0 = p 1 - m * p 0 := by
  intro w
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination -t * heq
  · intro hw
    have h0 : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr hx.symm
    refine ⟨(w 0 - p 0) / (q 0 - p 0), ?_⟩
    rw [AffineMap.lineMap_apply_module]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases i
    · change (1 - (w 0 - p 0) / (q 0 - p 0)) * p 0 + (w 0 - p 0) / (q 0 - p 0) * q 0 = w 0
      field_simp [h0]
      ring
    · change (1 - (w 0 - p 0) / (q 0 - p 0)) * p 1 + (w 0 - p 0) / (q 0 - p 0) * q 1 = w 1
      field_simp [h0]
      linear_combination -(q 0 - p 0) * hw - (w 0 - p 0) * heq

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2_H3_R2.H2 := by
  intro m S T hT_inj hT_x
  let B := T.filter (fun t =>
    (t.1 : ℝ²) 1 - m * (t.1 : ℝ²) 0 = (t.2.1 : ℝ²) 1 - m * (t.2.1 : ℝ²) 0)
  let c : S × S × S → ℝ := fun t => (t.1 : ℝ²) 1 - m * (t.1 : ℝ²) 0
  have hinj : (B : Set (S × S × S)).InjOn c := by
    intro t₁ ht₁ t₂ ht₂ hceq
    have h1 := mem_filter.mp ht₁
    have h2 := mem_filter.mp ht₂
    apply hT_inj h1.1 h2.1
    ext w
    rw [slope_line_mem m (hT_x t₁ h1.1) h1.2 w, slope_line_mem m (hT_x t₂ h2.1) h2.2 w]
    dsimp only [c] at hceq
    rw [hceq]
  have himg_sub : B.image c ⊆ S.image (fun p : ℝ² => p 1 - m * p 0) := by
    intro r hr
    rcases mem_image.mp hr with ⟨t, _, rfl⟩
    exact mem_image.mpr ⟨(t.1 : ℝ²), t.1.2, rfl⟩
  calc B.card
      = (B.image c).card := (card_image_of_injOn hinj).symm
    _ ≤ (S.image (fun p : ℝ² => p 1 - m * p 0)).card := card_le_card himg_sub
    _ ≤ S.card := card_image_le
