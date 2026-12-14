import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1
import Mathlib

/-! Count large second-derivative coefficients by splitting the total energy at half its required average. -/
-- Source: reductions/Erdos142.erdos_142.variants.lower.R3.H2.R3.H2.R1.H1.R1.lean

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H3_R1

open Filter Real Finset
open scoped BigOperators

/-- A single coefficient is bounded in norm by the group size. -/
def H1 : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (E : Finset (ZMod q)) (ξ : ZMod q → ZMod q → ZMod q),
    let α : ℝ := (E.card : ℝ) / (q : ℝ)
    let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    ∀ h₁ h₂ : ZMod q, ‖∑ x : ZMod q, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
        Complex.exp (2 * π * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 ≤ (q : ℝ) ^ 2

/-- The inverse theorem with a weighted count of large coefficients. -/
def H2 : Prop :=
  ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime],
    ∀ E : Finset (ZMod q),
      let α : ℝ := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      (q : ℝ) * exp (-c * log (log (q : ℝ)) ^ A) < (E.card : ℝ) →
      (∃ ξ : ZMod q → ZMod q → ZMod q,
        let a := fun h₁ h₂ : ZMod q => ‖∑ x : ZMod q, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
            Complex.exp (2 * π * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2
        (q : ℝ) ^ 4 * (α ^ 5 / 10) ^ 16 / 2 ≤
          ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
            if (q : ℝ) ^ 2 * (α ^ 5 / 10) ^ 16 / 2 < a h₁ h₂ then (q : ℝ) ^ 2 else 0) →
      ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod q) * d ∈ E

private lemma many (q : ℕ) [Fact q.Prime] (t : ℝ) (ht : 0 ≤ t)
    (a : ZMod q → ZMod q → ℝ) (ha : ∀ i j, a i j ≤ (q : ℝ) ^ 2)
    (hm : (q : ℝ) ^ 4 * t ≤ ∑ i, ∑ j, a i j) :
    (q : ℝ) ^ 4 * t / 2 ≤ ∑ i, ∑ j,
      if (q : ℝ) ^ 2 * t / 2 < a i j then (q : ℝ) ^ 2 else 0 := by
  let b := (q : ℝ) ^ 2 * t / 2
  have hb : 0 ≤ b := by unfold b; positivity
  have h : (∑ i, ∑ j, a i j) ≤
      ∑ i, ∑ j, (b + if b < a i j then (q : ℝ) ^ 2 else 0) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    split
    · linarith [ha i j]
    · linarith
  simp only [sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at h
  change (q : ℝ) ^ 4 * t / 2 ≤ ∑ i, ∑ j, if b < a i j then (q : ℝ) ^ 2 else 0
  have he : (q : ℝ) * ((q : ℝ) * b) = (q : ℝ) ^ 4 * t / 2 := by unfold b; ring
  linarith

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1.H3 := by
  rintro cap ⟨A, c, hA, hc, step⟩
  refine ⟨A, c, hA, hc, ?_⟩
  filter_upwards [step] with q hq
  intro hp E
  dsimp only
  rintro hd ⟨ξ, hξ⟩
  apply hq E hd
  refine ⟨ξ, ?_⟩
  exact many q ((((E.card : ℝ) / (q : ℝ)) ^ 5 / 10) ^ 16) (by positivity) _ (cap q E ξ) hξ

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H3_R1
