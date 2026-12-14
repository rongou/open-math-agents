import OMAReductions.R_Erdos396_erdos_396_R6_H2_R1

/-! Smooth-window counts from marginal densities and a one-sided correlation bound. -/

namespace OMA.R_Erdos396_erdos_396_R6_H2_R1_H1_R1

open Finset Nat
open scoped Classical

/-- A single translated linear form has a positive density of smooth values.
The constant and threshold can be taken uniformly over finitely many offsets. -/
def H1 : Prop :=
  ∀ M k s : ℕ, 0 < M → 2 ≤ s → ∃ a : ℝ, 0 < a ∧ ∃ N : ℕ, ∀ T ≥ N, ∀ i ≤ k,
    a * T ≤ (((range T).filter fun t =>
      ∀ p : ℕ, p.Prime → p ∣ M * (t + 1) - 1 - i → p ≤ nthRoot s T).card : ℝ)

/-- One-sided correlation estimate between a smooth prefix and the next form.
The intersection retains a fixed fraction of the independent-model prediction. -/
def H2 : Prop :=
  ∀ M j s : ℕ, 0 < M → 2 ≤ s → ∃ b : ℝ, 0 < b ∧ ∃ N : ℕ, ∀ T ≥ N,
    let S := fun i : ℕ => (range T).filter fun t =>
      ∀ p : ℕ, p.Prime → p ∣ M * (t + 1) - 1 - i → p ≤ nthRoot s T
    let A := (range T).filter fun t => ∀ i ≤ j, t ∈ S i
    b * (A.card : ℝ) * ((S (j + 1)).card : ℝ) ≤ ((A ∩ S (j + 1)).card : ℝ) * T

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R6_H2_R1.H1 := by
  classical
  intro single corr k s hs
  let M := (k + 1).factorial * primorial (k + 2)
  have hM : 0 < M := Nat.mul_pos (factorial_pos _) (primorial_pos _)
  let S := fun T i : ℕ => (range T).filter fun t =>
    ∀ p : ℕ, p.Prime → p ∣ M * (t + 1) - 1 - i → p ≤ nthRoot s T
  let A := fun T j : ℕ => (range T).filter fun t => ∀ i ≤ j, t ∈ S T i
  obtain ⟨a, ha, N, hN⟩ := single M k s hM hs
  have bound (j : ℕ) (hj : j ≤ k) :
      ∃ c : ℝ, 0 < c ∧ ∃ B : ℕ, ∀ T ≥ B, c * T ≤ ((A T j).card : ℝ) := by
    induction j with
    | zero =>
      refine ⟨a, ha, N, fun T hT => ?_⟩
      have hEq : A T 0 = S T 0 := by ext t; simp [A, S]
      rw [hEq]
      exact hN T hT 0 (by omega)
    | succ j ih =>
      obtain ⟨c, hc, B, hB⟩ := ih (by omega)
      obtain ⟨b, hb, D, hD⟩ := corr M j s hM hs
      refine ⟨b * c * a, by positivity, max 1 (max B (max D N)), fun T hT => ?_⟩
      have hEq : A T (j + 1) = A T j ∩ S T (j + 1) := by
        ext t
        simp only [A, mem_filter, mem_inter]
        constructor
        · rintro ⟨ht, h⟩
          exact ⟨⟨ht, fun i hi => h i (by omega)⟩, h _ le_rfl⟩
        · rintro ⟨⟨ht, h⟩, he⟩
          refine ⟨ht, fun i hi => ?_⟩
          rcases Nat.lt_or_eq_of_le hi with hl | rfl
          · exact h _ (by omega)
          · exact he
      have hprod := mul_le_mul (hB T (by omega)) (hN T (by omega) (j+1) hj)
        (mul_nonneg ha.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      have hcorr := hD T (by omega)
      change b * ((A T j).card : ℝ) * ((S T (j+1)).card : ℝ) ≤ (((A T j ∩ S T (j+1)).card : ℝ) * T) at hcorr
      rw [← hEq] at hcorr
      have hpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
      apply le_of_mul_le_mul_right _ hpos
      calc
        _ = b * ((c * T) * (a * T)) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hprod hb.le).trans (by simpa only [mul_assoc] using hcorr)
  obtain ⟨c, hc, B, hB⟩ := bound k le_rfl
  refine ⟨c, hc, fun L => ⟨max B L, le_max_right _ _, ?_⟩⟩
  apply (hB _ (le_max_left B L)).trans
  apply Nat.cast_le.mpr
  apply card_le_card
  intro t ht
  obtain ⟨htR, h⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨htR, fun i hi => (mem_filter.mp (h i hi)).2⟩

end OMA.R_Erdos396_erdos_396_R6_H2_R1_H1_R1
