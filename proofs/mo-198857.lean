import OMAStatements.S_mo_198857

open Finset OMA.S_mo_198857

theorem OMA.solution : type_of% @OMA.S_mo_198857.main := by
  intro b N hb p hp total u tv
  have missing : expectedMissed N p = ∑ i, (1-p i)^N := by
    unfold expectedMissed
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    have single : ∑ k, (if k ≠ i then p k else 0) = 1-p i := by
      rw [←sum_filter,filter_ne',sum_erase_eq_sub (mem_univ i),total]
    calc
      _ = ∑ x : Fin N → Fin b, ∏ j, (if x j ≠ i then p (x j) else 0) := by
        simp only [Fintype.prod_ite_zero,mul_ite,mul_one,mul_zero]
        apply sum_congr rfl
        intro x _
        split_ifs <;> rfl
      _ = ∏ _j : Fin N, ∑ k, (if k ≠ i then p k else 0) :=
        (Fintype.prod_sum (fun (_ : Fin N) k => if k ≠ i then p k else 0)).symm
      _ = _ := by rw [single]; simp
  refine ⟨missing,?_⟩
  have inUnit (i) : p i ≤ 1 := total ▸ single_le_sum (fun j _ => hp j) (mem_univ i)
  have hu : u ≤ 1 := by dsimp [u]; simpa using inv_le_one_of_one_le₀ (by exact_mod_cast hb)
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  rw [missing,show (b:ℝ)*(1-u)^N=∑ _i : Fin b,(1-u)^N by simp,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ i, |p i-u| *N := by
      apply sum_le_sum
      intro i _
      have bound := abs_pow_sub_pow_le (1-p i) (1-u) N
      rw [show 1-p i-(1-u)=-(p i-u) by ring,abs_neg] at bound
      apply bound.trans
      apply mul_le_of_le_one_right (by positivity)
      apply pow_le_one₀ (by positivity)
      exact max_le (abs_le.mpr ⟨by linarith [inUnit i],by linarith [hp i]⟩)
        (abs_le.mpr ⟨by linarith,by linarith⟩)
    _ = _ := by rw [←sum_mul]; dsimp [tv]; ring

