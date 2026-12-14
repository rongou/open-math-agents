import OMAStatements.S_mo_254162
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_254162.main := by
  intro Q _ _ H c q n N _ hN hunit hneg hformula
  have hp : ∀ k : ℕ, k < N → c^k ∈ H (2*↑k) := by
    intro k
    induction k with
    | zero => simp [hunit]
    | succ k ih =>
      intro _
      obtain ⟨a,s,v,ha,hv,he⟩ := hformula _ _ (ih (by omega))
      have hz : ∑ m ∈ s, q^m * v m = 0 := by
        apply Finset.sum_eq_zero
        intro m hm
        obtain ⟨_, hvm⟩ := hv m hm
        have hm1 : (1:ℤ) ≤ ↑m := by omega
        have hb := mul_le_mul_of_nonneg_right hm1 (show (0:ℤ) ≤ ↑N by positivity)
        have hd : 2*(k:ℤ)+2-2*↑m*↑N < 0 := by nlinarith [show (k:ℤ)+1 < ↑N by omega]
        rw [hneg _ hd, Submodule.mem_bot] at hvm
        simp [hvm]
      rw [pow_succ, he, hz, add_zero]
      convert ha using 1 <;> push_cast <;> ring
  exact ⟨(n+1)/2, le_rfl, by omega, hp _ hN⟩

