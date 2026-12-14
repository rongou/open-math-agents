import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H1_R2
import Mathlib.Analysis.PSeries
/-! Summing shell cardinalities against logarithmic increments gives a convergent p-series. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R1

open Finset Real

/-- A fourth-power saving in the dyadic shell index for progression-free sets. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k % 2 = 0 → ∃ A : ℝ, 0 ≤ A ∧
    ∀ (m : ℕ) (S : Finset ℕ), (∀ x ∈ S, Nat.log2 x = m) →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
    (S.card : ℝ) ≤ A * 2 ^ m / ((m : ℝ) + 1) ^ 4

/-- The logarithmic increment is bounded by its derivative scale on each shell. -/
def H2 : Prop :=
  ∀ x : ℕ, log ((x + 1 : ℕ) : ℝ) ^ 3 - log (x : ℝ) ^ 3 ≤
    10 * ((Nat.log2 x : ℝ) + 1) ^ 2 / 2 ^ Nat.log2 x

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R2.H1 := by
  intro hcount hweight k hk he
  obtain ⟨A, hA, h⟩ := hcount k hk he
  let p (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1) ^ 2
  have hp : Summable p := by
    have hs := (summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective
      (show Function.Injective (fun n : ℕ => n + 1) from Nat.succ_injective)
    simpa [p, Function.comp_def] using hs
  refine ⟨(10 * A) * ∑' m, p m, ?_⟩
  intro T hf
  let w (x : ℕ) := log ((x + 1 : ℕ) : ℝ) ^ 3 - log (x : ℝ) ^ 3
  let M := T.image Nat.log2
  have hm : ∀ x ∈ T, Nat.log2 x ∈ M := fun _ hx => mem_image_of_mem _ hx
  change ∑ x ∈ T, w x ≤ _
  rw [← sum_fiberwise_of_maps_to hm w]
  calc
    _ ≤ ∑ m ∈ M, (10 * A) * p m := by
      apply sum_le_sum
      intro m _
      let S := T.filter (fun x => Nat.log2 x = m)
      have hS : ∀ x ∈ S, Nat.log2 x = m := fun _ hx => (mem_filter.mp hx).2
      have hc := h m S hS (by
        rintro ⟨a,d,hd,hi⟩
        exact hf ⟨a,d,hd,fun i hi' => (mem_filter.mp (hi i hi')).1⟩)
      let B : ℝ := 10 * ((m : ℝ) + 1) ^ 2 / 2 ^ m
      calc
        ∑ x ∈ S, w x ≤ ∑ _x ∈ S, B := by
          apply sum_le_sum
          intro x hx
          simpa [w, B, hS x hx] using hweight x
        _ = (S.card : ℝ) * B := by simp
        _ ≤ _ := (mul_le_mul_of_nonneg_right hc (show 0 ≤ B by dsimp [B]; positivity))
        _ = 10 * A * p m := by
          dsimp [B,p]
          field_simp
          <;> ring
    _ = (10 * A) * ∑ m ∈ M, p m := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hp.sum_le_tsum M (fun m _ => by dsimp [p]; positivity)) (by positivity)

end OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R1
