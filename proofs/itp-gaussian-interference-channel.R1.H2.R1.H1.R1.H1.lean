import OMAReductions.R_itp_gaussian_interference_channel_R1_H2_R1_H1_R1
import Mathlib

open OMA.S_itp_gaussian_interference_channel
open scoped BigOperators

private lemma cap_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (1 / 2 : ℝ) * log2 (1 + x) ≤ (1 / 2 : ℝ) * log2 (1 + y) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h1x : 0 < 1 + x := by linarith
  have hlog : Real.log (1 + x) ≤ Real.log (1 + y) := Real.log_le_log h1x (by linarith)
  unfold log2
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog hlog2.le) (by norm_num)

private lemma log2_one : log2 1 = 0 := by
  unfold log2
  simp

theorem OMA.solution : OMA.R_itp_gaussian_interference_channel_R1_H2_R1_H1_R1.H1 := by
  intro a b P₁ P₂ R₁ R₂ ha hb hP₁ hP₂ hR₁0 hR₂0 hR₁ hR₂ hsum_a hsum_b
  refine ⟨hR₁0, hR₂0, 1, (fun _ => 1), ?_⟩
  rcases ha with rfl | ha1 <;> rcases hb with rfl | hb1
  · refine ⟨(fun _ => 0), (fun _ => P₁), (fun _ => 0), (fun _ => P₂), ?_⟩
    simp only [one_div] at hR₁ hR₂
    simp
    (repeat' constructor) <;> linarith
  · refine ⟨(fun _ => P₁), (fun _ => 0), (fun _ => 0), (fun _ => P₂), ?_⟩
    have hs := hsum_b hb1
    simp only [one_div] at hR₁ hR₂ hs
    simp [log2_one, ← add_assoc]
    (repeat' constructor) <;> linarith
  · refine ⟨(fun _ => 0), (fun _ => P₁), (fun _ => P₂), (fun _ => 0), ?_⟩
    have hs := hsum_a ha1
    simp only [one_div] at hR₁ hR₂ hs
    simp [log2_one, ← add_assoc]
    (repeat' constructor) <;> linarith
  · refine ⟨(fun _ => P₁), (fun _ => 0), (fun _ => P₂), (fun _ => 0), ?_⟩
    have hsa := hsum_a ha1
    have hsb := hsum_b hb1
    have ha2 : 1 ≤ a ^ 2 := by nlinarith
    have hb2 : 1 ≤ b ^ 2 := by nlinarith
    have hcapP₁ : (1 / 2 : ℝ) * log2 (1 + P₁) ≤ (1 / 2 : ℝ) * log2 (1 + b ^ 2 * P₁) :=
      cap_mono hP₁.le (le_mul_of_one_le_left hP₁.le hb2)
    have hcapP₂ : (1 / 2 : ℝ) * log2 (1 + P₂) ≤ (1 / 2 : ℝ) * log2 (1 + a ^ 2 * P₂) :=
      cap_mono hP₂.le (le_mul_of_one_le_left hP₂.le ha2)
    simp only [one_div] at hR₁ hR₂ hsa hsb hcapP₁ hcapP₂
    simp [log2_one, ← add_assoc]
    (repeat' constructor) <;> linarith
