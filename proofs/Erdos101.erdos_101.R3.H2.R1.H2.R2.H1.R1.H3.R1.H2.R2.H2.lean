import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R1_H3_R1_H2_R2
/- References:
Mathlib, Submodule.finrank_lt_finrank_of_lt, https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/FiniteDimensional/Basic.html
-/

open Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R1_H3_R1_H2_R2.H2 := by
  classical
  intro ι E _ _ _ _ K count base step b hb cap
  let n : ℝ := Fintype.card ι
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have trivialBound (r : ℕ) (W : Submodule ℝ E) : (count r W : ℝ) ≤ n ^ r := by
    induction r generalizing W with
    | zero => rw [base]; split <;> norm_num
    | succ r ih =>
      rw [step, Nat.cast_sum]
      calc
        _ ≤ ∑ _i : ι, n ^ r := sum_le_sum fun i _ => ih (W ⊓ K i)
        _ = n ^ (r+1) := by simp [n, pow_succ, mul_comm]
  have bottom (r : ℕ) : count r ⊥ = 0 := by
    induction r with
    | zero => simp [base]
    | succ r ih => simp [step, ih]
  intro r
  induction r with
  | zero =>
    intro W hr
    have hW : W = ⊥ := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hr)
    simp [hW, bottom]
  | succ r ih =>
    intro W hr
    change n * (count (r+1) W : ℝ) ≤ ((r+1 : ℕ) : ℝ) * b * n ^ (r+1)
    by_cases hW : W = ⊥
    · rw [hW, bottom]
      simp only [Nat.cast_zero, mul_zero]
      positivity
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    let S := univ.filter (fun i => v ∈ K i)
    have hS : (S.card : ℝ) ≤ b := cap v hv0
    let A := (r : ℝ) * b * n ^ r
    let B := n * n ^ r
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have each (i : ι) : n * (count r (W ⊓ K i) : ℝ) ≤
        A + (if v ∈ K i then B else 0) := by
      by_cases hi : v ∈ K i
      · rw [if_pos hi]
        exact (mul_le_mul_of_nonneg_left (trivialBound r _) hn).trans (le_add_of_nonneg_left hA)
      · rw [if_neg hi, add_zero]
        have strict : W ⊓ K i < W := lt_of_le_of_ne inf_le_left (by
          intro he
          have h : v ∈ W ⊓ K i := he.symm ▸ hv
          exact hi h.2)
        have drop := Submodule.finrank_lt_finrank_of_lt strict
        exact ih _ (by omega)
    rw [step, Nat.cast_sum, mul_sum]
    calc
      _ ≤ ∑ i : ι, (A + (if v ∈ K i then B else 0)) := sum_le_sum fun i _ => each i
      _ = n * A + (S.card : ℝ) * B := by
        rw [sum_add_distrib, ← sum_filter]
        simp [n, S]
      _ ≤ n * A + b * B := add_le_add_right (mul_le_mul_of_nonneg_right hS hB) _
      _ = _ := by simp only [A, B, Nat.cast_add, Nat.cast_one, pow_succ]; ring
