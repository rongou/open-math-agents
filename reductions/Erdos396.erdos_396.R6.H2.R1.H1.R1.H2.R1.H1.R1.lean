import OMAReductions.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H2_R1

/-! Count smooth windows by summing over prime progressions. -/

namespace OMA.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H2_R1_H1_R1

open Finset Nat
open scoped Classical

/-- The reciprocal prime mass between the two root cutoffs stays positive. -/
def H1 : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∃ b : ℝ, 0 < b ∧ ∃ N : ℕ, ∀ T ≥ N,
    b ≤ ∑ q ∈ (range (nthRoot s T + 1)).filter
      (fun q => q.Prime ∧ nthRoot (2*s) T < q), (1 : ℝ) / q

/-- On each prime progression in the band, a positive proportion of the
expected progression length survives the simultaneous smoothness conditions. -/
def H2 : Prop :=
  ∀ M j s : ℕ, 0 < M → 2 ≤ s → ∃ a : ℝ, 0 < a ∧ ∃ N : ℕ, ∀ T ≥ N,
    ∀ q : ℕ, q.Prime → nthRoot (2*s) T < q → q ≤ nthRoot s T →
    let y := nthRoot s T
    let n := fun t i : ℕ => M * (t+1) - 1 - i
    a * T / q ≤ (((range T).filter fun t =>
      (∀ i ≤ j, ∀ p : ℕ, p.Prime → p ∣ n t i → p ≤ y) ∧
      q ∣ n t (j+1) ∧ 0 < n t (j+1) ∧
      ∀ p : ℕ, p.Prime → p ∣ n t (j+1) / q → p ≤ y).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H2_R1.H1 := by
  classical
  intro mass progressions M j s hM hs
  obtain ⟨a, ha, N, hN⟩ := progressions M j s hM hs
  obtain ⟨b, hb, B, hB⟩ := mass s hs
  refine ⟨a*b, mul_pos ha hb, max N B, fun T hT => ?_⟩
  let y := nthRoot s T
  let n := fun t i : ℕ => M * (t+1) - 1 - i
  let P := fun t => ∀ i ≤ j, ∀ p : ℕ, p.Prime → p ∣ n t i → p ≤ y
  let Q := (range (y+1)).filter fun q => q.Prime ∧ nthRoot (2*s) T < q
  let D := fun t q => q ∣ n t (j+1) ∧ 0 < n t (j+1) ∧
    ∀ p : ℕ, p.Prime → p ∣ n t (j+1) / q → p ≤ y
  have hsum : ∑ q ∈ Q, ((range T).filter fun t => P t ∧ D t q).card =
      ∑ t ∈ (range T).filter P, (Q.filter (D t)).card := by
    simp only [← filter_filter]
    simp only [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro t ht
    by_cases h : P t <;> simp [h]
  have hmass : b ≤ ∑ q ∈ Q, (1 : ℝ) / q := hB T (by omega)
  have hcount : ∀ q ∈ Q, a * T / q ≤
      (((range T).filter fun t => P t ∧ D t q).card : ℝ) := by
    intro q hq
    obtain ⟨hr, hp, hl⟩ := mem_filter.mp hq
    exact hN T (by omega) q hp hl (Nat.le_of_lt_succ (mem_range.mp hr))
  have h := Finset.sum_le_sum hcount
  have heq (t : ℕ) : Q.filter (D t) = (range (y+1)).filter (fun q =>
      q.Prime ∧ nthRoot (2*s) T < q ∧ D t q) := by
    ext q
    simp only [Q, mem_filter]
    tauto
  calc
    a*b*T = (a*T)*b := by ring
    _ ≤ (a*T) * ∑ q ∈ Q, (1 : ℝ) / q := mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = ∑ q ∈ Q, a*T/q := by simp [mul_sum, div_eq_mul_inv]
    _ ≤ _ := h
    _ = _ := by
      rw [← Nat.cast_sum, hsum]
      simp only [heq]
      rfl

end OMA.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H2_R1_H1_R1
