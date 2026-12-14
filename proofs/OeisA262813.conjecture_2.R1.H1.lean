import OMAReductions.R_OeisA262813_conjecture_2_R1
/-!
At each of the seven indices 1, 9, 21, 35, 98, 152 and 306 the count `OeisA262813.a` equals one.
For `n ≥ 25` the three sums are truncated to `x < 7`, `y < 18`, `z < 26`, beyond which every
summand vanishes; the truncated sums and the three small cases are evaluated by the kernel.
-/

open Finset

def tt (n x y z : ℕ) : ℕ :=
  if x ^ 3 + y ^ 2 + Nat.triangular z == n then 1 else 0

lemma v {n x y z : ℕ} (h : n < x ^ 3 + y ^ 2 + Nat.triangular z) : tt n x y z = 0 := by
  simp [tt, Nat.ne_of_gt h]

lemma cut {n : ℕ} (lo : 25 ≤ n) (up : n ≤ 306) :
    OeisA262813.a n = ∑ x ∈ range 7, ∑ y ∈ range 18, ∑ z ∈ Ico 1 26, tt n x y z := by
  unfold OeisA262813.a
  change (∑ x ∈ range (n + 1), ∑ y ∈ range (n + 1), ∑ z ∈ Ico 1 (n + 1), tt n x y z) = _
  symm
  refine Eq.trans (b := ∑ x ∈ range 7, ∑ y ∈ range 18, ∑ z ∈ Ico 1 (n + 1), tt n x y z)
    (sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_) ?_
  · apply sum_subset (fun z hz => mem_Ico.mpr ⟨(mem_Ico.mp hz).1, lt_of_lt_of_le (mem_Ico.mp hz).2 (by omega)⟩)
    intro z hz small
    have h : 26 ≤ z := by simp only [mem_Ico] at hz small; omega
    have hm : 26 * 27 ≤ z * (z + 1) := Nat.mul_le_mul h (Nat.succ_le_succ h)
    apply v
    unfold Nat.triangular
    omega
  · refine Eq.trans (b := ∑ x ∈ range 7, ∑ y ∈ range (n + 1), ∑ z ∈ Ico 1 (n + 1), tt n x y z)
      (sum_congr rfl fun x _ => ?_) ?_
    · apply sum_subset (range_mono (by omega))
      intro y _ small
      have h : 18 ≤ y := by simpa using small
      have hb := Nat.pow_le_pow_left h 2
      apply sum_eq_zero
      intro z _
      apply v
      omega
    · apply sum_subset (range_mono (by omega))
      intro x _ small
      have h : 7 ≤ x := by simpa using small
      have hb := Nat.pow_le_pow_left h 3
      apply sum_eq_zero
      intro y _
      apply sum_eq_zero
      intro z _
      apply v
      omega

theorem OMA.solution : OMA.R_OeisA262813_conjecture_2_R1.H1 := by
  intro n hn
  simp only [mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals rw [cut (by omega) (by omega)]
  all_goals decide +kernel
