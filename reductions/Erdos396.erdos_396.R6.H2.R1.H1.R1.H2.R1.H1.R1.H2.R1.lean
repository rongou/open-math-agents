import OMAReductions.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H2_R1_H1_R1

namespace OMA.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

open Finset Nat
open scoped Classical

/-- Count positive smooth cofactors of the prescribed prime on its progression. -/
def H1 : Prop :=
  ∀ M j s : ℕ, 0 < M → 2 ≤ s → ∃ a : ℝ, 0 < a ∧ ∃ N : ℕ, ∀ T ≥ N,
    ∀ q : ℕ, q.Prime → nthRoot (2*s) T < q → q ≤ nthRoot s T →
    let n := fun t i : ℕ => M * (t+1) - 1 - i
    let S := fun v : ℕ => ∀ p : ℕ, p.Prime → p ∣ v → p ≤ nthRoot s T
    let D := fun t => q ∣ n t (j+1) ∧ 0 < n t (j+1) ∧ S (n t (j+1) / q)
    a * T / q ≤ (((range T).filter D).card : ℝ)

/-- Among progression points with a smooth cofactor and the first k smooth values,
a fixed positive fraction also has a smooth value at offset k. -/
def H2 : Prop :=
  ∀ M j s k : ℕ, 0 < M → 2 ≤ s → k ≤ j → ∃ a : ℝ, 0 < a ∧ ∃ N : ℕ, ∀ T ≥ N,
    ∀ q : ℕ, q.Prime → nthRoot (2*s) T < q → q ≤ nthRoot s T →
    let n := fun t i : ℕ => M * (t+1) - 1 - i
    let S := fun v : ℕ => ∀ p : ℕ, p.Prime → p ∣ v → p ≤ nthRoot s T
    let D := fun t => q ∣ n t (j+1) ∧ 0 < n t (j+1) ∧ S (n t (j+1) / q)
    let A := fun r => (range T).filter fun t => (∀ i < r, S (n t i)) ∧ D t
    a * (A k).card ≤ ((A (k+1)).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  classical
  intro base extend M j s hM hs
  let n := fun t i : ℕ => M * (t+1) - 1 - i
  let S := fun T v : ℕ => ∀ p : ℕ, p.Prime → p ∣ v → p ≤ nthRoot s T
  let D := fun T q t : ℕ => q ∣ n t (j+1) ∧ 0 < n t (j+1) ∧ S T (n t (j+1) / q)
  let A := fun T q r : ℕ => (range T).filter fun t => (∀ i < r, S T (n t i)) ∧ D T q t
  have counts (r : ℕ) (hr : r ≤ j+1) : ∃ a : ℝ, 0 < a ∧ ∃ N : ℕ, ∀ T ≥ N,
      ∀ q : ℕ, q.Prime → nthRoot (2*s) T < q → q ≤ nthRoot s T →
      a * T / q ≤ ((A T q r).card : ℝ) := by
    induction r with
    | zero =>
      obtain ⟨a, ha, N, hb⟩ := base M j s hM hs
      refine ⟨a, ha, N, fun T hT q hp hl hu => ?_⟩
      simpa [A, D, S, n] using hb T hT q hp hl hu
    | succ k ih =>
      obtain ⟨a, ha, N, hb⟩ := ih (by omega)
      obtain ⟨b, hbpos, B, he⟩ := extend M j s k hM hs (by omega)
      refine ⟨b*a, mul_pos hbpos ha, max N B, fun T hT q hp hl hu => ?_⟩
      calc
        b*a*T/q = b*(a*T/q) := by ring
        _ ≤ b*((A T q k).card : ℝ) := mul_le_mul_of_nonneg_left
          (hb T (by omega) q hp hl hu) hbpos.le
        _ ≤ _ := he T (by omega) q hp hl hu
  obtain ⟨a, ha, N, hb⟩ := counts (j+1) le_rfl
  refine ⟨a, ha, N, fun T hT q hp hl hu => ?_⟩
  simpa only [A, D, S, n, Nat.lt_succ_iff] using hb T hT q hp hl hu

end OMA.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
