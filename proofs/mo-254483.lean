import OMAStatements.S_mo_254483

open OMA.S_mo_254483
open Finset

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_254483.main) := by
  rintro ⟨C, hC, X0, h⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (max X0 1)
  have hkX : X0 < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
  have hk1 : (1 : ℝ) < k := lt_of_le_of_lt (le_max_right _ _) hk
  have hk1n : 1 ≤ k := by exact_mod_cast hk1.le
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2 : 0 < (Real.log 2)^2 := sq_pos_of_pos hlog
  obtain ⟨q, hq⟩ := exists_nat_gt (max (2 * (k : ℝ)) (C * (k : ℝ)^2 / (Real.log 2)^2))
  have hqk : 2 * (k : ℝ) < q := lt_of_le_of_lt (le_max_left _ _) hq
  have hqC : C * (k : ℝ)^2 / (Real.log 2)^2 < q := lt_of_le_of_lt (le_max_right _ _) hq
  have hqpos : (0 : ℝ) < q := by linarith
  have hqposn : 0 < q := by exact_mod_cast hqpos
  have hkq : k < q := by
    have : (k : ℝ) < q := by linarith
    exact_mod_cast this
  have hz : (k : ℝ) / (q : ℝ) ≤ 1/2 := by
    apply (div_le_iff₀ hqpos).2
    linarith
  have hu := h (k : ℝ) q (1/2) hkX.le (by linarith) hqposn hz (by linarith)
  have hfilter : (Icc 1 k).filter (fun n => n % q = 1) = {1} := by
    ext n
    simp only [mem_filter, mem_Icc, mem_singleton]
    constructor
    · rintro ⟨⟨hn1, hnk⟩, hn⟩
      rw [Nat.mod_eq_of_lt (lt_of_le_of_lt hnk hkq)] at hn
      exact hn
    · rintro rfl
      exact ⟨⟨le_rfl, hk1n⟩, Nat.mod_eq_of_lt (lt_of_le_of_lt hk1n hkq)⟩
  have hLambda : quasiLambda (1/2) 1 = Real.log 2 := by
    unfold quasiLambda
    rw [Nat.divisors_one]
    norm_num [Finset.filter_singleton, ArithmeticFunction.moebius_apply_one]
  have hlower : (Real.log 2)^2 ≤ residueMomentAtReal (k : ℝ) q (1/2) := by
    unfold residueMomentAtReal residueMoment
    rw [Nat.floor_natCast]
    have hm : 1 ∈ range q := mem_range.mpr (lt_of_le_of_lt hk1n hkq)
    have hs := single_le_sum (s := range q)
      (f := fun a => (∑ n ∈ (Icc 1 k).filter (fun n => n % q = a),
        quasiLambda (1/2) n)^2)
      (fun a ha => sq_nonneg _) hm
    simpa only [hfilter, sum_singleton, hLambda] using hs
  have hstrict : C * (k : ℝ)^2 / (q : ℝ) < (Real.log 2)^2 := by
    apply (div_lt_iff₀ hqpos).2
    have hmul := (div_lt_iff₀ hlog2).1 hqC
    simpa only [mul_comm (q : ℝ)] using hmul
  exact (not_lt_of_ge (hlower.trans hu)) hstrict
