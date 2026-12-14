import OMAStatements.S_oeis_a000051

-- Problem: A000051: a(n) = 2^n + 1.
-- Upstream: formal-conjectures statements/oeis-a000051.lean:0 (declaration OMA.S_oeis_a000051.main)
-- Credit: @caa1982 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.A000051Aux

open Equiv Finset

def H (i j : ℕ) : ℤ := if i ≤ j + 1 then 1 else 0

def w {m : ℕ} (σ : Perm (Fin m)) : ℤ := ∏ i, H i.val (σ i).val

lemma H_zero (j : ℕ) : H 0 j = 1 := by simp [H]

lemma H_succ (i j : ℕ) : H (i+1) (j+1) = H i j := by simp [H]

lemma w_decomp_zero {m : ℕ} (e : Perm (Fin (m+1))) :
    w (Perm.decomposeFin.symm (0, e)) = w e := by
  unfold w
  rw [Fin.prod_univ_succ]
  simp [Perm.decomposeFin_symm_apply_zero, Perm.decomposeFin_symm_apply_succ, H_zero, H_succ]

lemma w_decomp_succ {m : ℕ} (q : Fin (m+1)) (e : Perm (Fin (m+1))) :
    w (Perm.decomposeFin.symm (q.succ, e)) = if e 0 = q then w e else 0 := by
  unfold w
  rw [Fin.prod_univ_succ]
  simp only [Perm.decomposeFin_symm_apply_zero, Perm.decomposeFin_symm_apply_succ]
  rw [Fin.val_zero, H_zero, one_mul]
  have key : ∀ i : Fin (m+1), H (i.succ).val (swap 0 q.succ (e i).succ).val
      = if e i = q then (if i = 0 then 1 else 0) else H i.val (e i).val := by
    intro i
    rw [swap_apply_def]
    by_cases h : e i = q
    · simp [h, Fin.succ_ne_zero, H]
    · simp [h, Fin.succ_ne_zero, Fin.succ_inj, H_succ]
  simp only [key]
  split_ifs with h
  · apply Finset.prod_congr rfl
    intro i _
    by_cases hi : e i = q
    · have : i = 0 := e.injective (hi.trans h.symm)
      subst this
      simp [H_zero]
    · simp [hi]
  · apply Finset.prod_eq_zero (i := e.symm q) (Finset.mem_univ _)
    have : e.symm q ≠ 0 := by
      intro h0
      apply h
      rw [← h0]; simp
    simp [this]

lemma sum_weighted {m : ℕ} (f : Fin (m + 2) → ℤ) :
    ∑ σ : Perm (Fin (m + 2)), f (σ 0) * w σ =
      ∑ e : Perm (Fin (m + 1)), (f 0 + f (e 0).succ) * w e := by
  rw [← Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_succ]
  simp only [Perm.decomposeFin_symm_apply_zero, w_decomp_zero, w_decomp_succ]
  rw [sum_comm]
  simp only [mul_ite, mul_zero, Fintype.sum_ite_eq, add_mul, sum_add_distrib]

lemma W_eq (m : ℕ) : ∑ σ : Perm (Fin (m+1)), w σ = 2 ^ m := by
  induction m with
  | zero => simp [w, H]
  | succ m ih =>
    have step := sum_weighted (m := m) (fun _ => 1)
    simp only [one_mul, one_add_one_eq_two, ← mul_sum, ih] at step
    rw [step, pow_succ, mul_comm]

lemma V_eq (m : ℕ) : ∑ σ : Perm (Fin (m+1)), (if σ 0 = Fin.last m then w σ else 0) = 1 := by
  induction m with
  | zero => simp [w, H, Fin.fin_one_eq_zero]
  | succ m ih =>
    rw [← ih]
    simpa [← Fin.succ_last, (Fin.succ_ne_zero _).symm, ite_mul] using
      sum_weighted (m := m) (fun i => if i = Fin.last (m+1) then 1 else 0)

lemma entry (n j k : ℕ) (hj : j ≤ n) (hk : k ≤ n) :
    -⌊(((j:ℚ)+1) - ((k:ℚ)+1) - 2)/((n:ℚ)+1)⌋ = H j k * (if j = 0 ∧ k = n then 2 else 1) := by
  have hn : (0:ℚ) < (n:ℚ)+1 := by positivity
  have hj' : (j:ℚ) ≤ n := by exact_mod_cast hj
  have hk' : (k:ℚ) ≤ n := by exact_mod_cast hk
  rw [neg_eq_iff_eq_neg, Int.floor_eq_iff]
  push_cast
  rw [le_div_iff₀ hn, div_lt_iff₀ hn]
  unfold H
  by_cases h1 : j ≤ k + 1
  · by_cases h2 : j = 0 ∧ k = n
    · obtain ⟨rfl, rfl⟩ := h2
      norm_num
      constructor <;> linarith
    · have h3 : (k:ℚ) + 1 ≤ j + n := by exact_mod_cast (by omega : k + 1 ≤ j + n)
      have h4 : (j:ℚ) ≤ k + 1 := by exact_mod_cast h1
      simp only [if_pos h1, if_neg h2]
      norm_num
      constructor <;> linarith
  · have h4 : (k:ℚ) + 2 ≤ j := by exact_mod_cast (by omega : k + 2 ≤ j)
    simp only [if_neg h1]
    norm_num
    constructor <;> linarith

end OMA.A000051Aux

open OMA.A000051Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a000051.main := by
  intro n M
  rw [← Matrix.permanent_transpose]
  have hprod : ∀ σ : Equiv.Perm (Fin (n+1)), ∏ i, M i (σ i)
      = w σ + (if σ 0 = Fin.last n then w σ else 0) := by
    intro σ
    have hM : ∀ j k : Fin (n+1), M j k = H j.val k.val * (if j = 0 ∧ k = Fin.last n then 2 else 1) := by
      intro j k
      have := entry n j.val k.val (Nat.lt_succ_iff.mp j.isLt) (Nat.lt_succ_iff.mp k.isLt)
      simpa only [Fin.ext_iff, Fin.val_zero, Fin.val_last] using this
    simp only [hM]
    rw [Finset.prod_mul_distrib, Fin.prod_univ_succ (fun i => if i = 0 ∧ σ i = Fin.last n then (2:ℤ) else 1)]
    simp only [Fin.succ_ne_zero, false_and, if_false, Finset.prod_const_one, mul_one, true_and]
    unfold w
    split_ifs <;> ring
  unfold Matrix.permanent
  simp only [Matrix.transpose_apply]
  rw [Finset.sum_congr rfl (fun σ _ => hprod σ), Finset.sum_add_distrib, W_eq, V_eq]
