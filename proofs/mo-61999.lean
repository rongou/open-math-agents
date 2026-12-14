import OMAStatements.S_mo_61999

open OMA.S_mo_61999

theorem OMA.solution : type_of% @OMA.S_mo_61999.main := by
  intro n T f x
  let S : E n → E n := fun y => T y + f y
  change (∀ k : ℕ, S^[k] x = (T ^ k) x + ∑ i ∈ Finset.range k,
    (T ^ (k - 1 - i)) (f (S^[i] x))) ∧ _
  have hTpow (m : ℕ) (y : E n) : T ((T ^ m) y) = (T ^ (m + 1)) y := by
    rw [pow_succ']
    rfl
  have hformula : ∀ k : ℕ, S^[k] x = (T ^ k) x + ∑ i ∈ Finset.range k,
      (T ^ (k - 1 - i)) (f (S^[i] x)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        change T (S^[k] x) + f (S^[k] x) = _
        nth_rewrite 1 [ih]
        rw [map_add, map_sum, Finset.sum_range_succ]
        have hsum :
            (∑ i ∈ Finset.range k, T ((T ^ (k - 1 - i)) (f (S^[i] x)))) =
              ∑ i ∈ Finset.range k, (T ^ (k - i)) (f (S^[i] x)) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hik : i < k := Finset.mem_range.mp hi
          rw [hTpow, show k - 1 - i + 1 = k - i by omega]
        rw [hTpow k x, hsum]
        simp only [Nat.add_sub_cancel, Nat.sub_self]
        have hone : (T ^ 0) (f (S^[k] x)) = f (S^[k] x) := by simp
        rw [hone]
        abel
  refine ⟨hformula, ?_⟩
  intro a b ha hb hab hT hf
  have hc : 0 ≤ a + b := add_nonneg ha hb
  have hS : ∀ y, ‖S y‖ ≤ (a + b) * ‖y‖ := by
    intro y
    calc
      ‖S y‖ ≤ ‖T y‖ + ‖f y‖ := norm_add_le _ _
      _ ≤ a * ‖y‖ + b * ‖y‖ := add_le_add (hT y) (hf y)
      _ = (a + b) * ‖y‖ := by ring
  have hiter : ∀ k : ℕ, ‖S^[k] x‖ ≤ (a + b) ^ k * ‖x‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        calc
          ‖S (S^[k] x)‖ ≤ (a + b) * ‖S^[k] x‖ := hS _
          _ ≤ (a + b) * ((a + b) ^ k * ‖x‖) :=
            mul_le_mul_of_nonneg_left ih hc
          _ = (a + b) ^ (k + 1) * ‖x‖ := by
            rw [pow_succ]
            ring
  have hgeom : Filter.Tendsto (fun k : ℕ => (a + b) ^ k)
      Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hc hab
  have hlim : Filter.Tendsto (fun k : ℕ => (a + b) ^ k * ‖x‖)
      Filter.atTop (nhds 0) := by
    simpa using hgeom.mul_const ‖x‖
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun k => norm_nonneg (S^[k] x)) hiter hlim
