import OMAStatements.S_mo_131433
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_131433.main := by
  constructor
  · intro N h d h_hi h_lo h_d u
    unfold OMA.S_mo_131433.mixedHodgePoly OMA.S_mo_131433.logHodgePoly
    apply Finset.sum_congr rfl
    intro p hp
    have hpN : p < N := Finset.mem_range.mp hp
    simp only [one_pow, mul_one]
    rw [Finset.sum_comm]
    let f : ℕ → ℤ := fun k => ∑ r ∈ Finset.range N, (-1 : ℤ) ^ k * (h p r k : ℤ) * u ^ p
    have h_lhs :
        (∑ k ∈ Finset.range N, ∑ r ∈ Finset.range N, (-1 : ℤ) ^ k * (h p r k : ℤ) * u ^ p) =
          ∑ k ∈ Finset.Ico p N, f k := by
      symm
      apply Finset.sum_subset
      · intro k hk
        exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
      · intro k hk hk'
        have hlt : k < p := by
          have hkN : k < N := Finset.mem_range.mp hk
          rw [Finset.mem_Ico] at hk'
          omega
        change ∑ r ∈ Finset.range N, (-1 : ℤ) ^ k * (h p r k : ℤ) * u ^ p = 0
        apply Finset.sum_eq_zero
        intro r _
        simp [h_lo p r k hlt]
    have h_rhs :
        (∑ q ∈ Finset.range N, (-1 : ℤ) ^ (p + q) * (d p q : ℤ) * u ^ p) =
          ∑ q ∈ Finset.range (N - p), f (p + q) := by
      have h_rew :
          ∀ q, (-1 : ℤ) ^ (p + q) * (d p q : ℤ) * u ^ p = f (p + q) := by
        intro q
        simp only [f, h_d p q, Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
      simp_rw [h_rew]
      symm
      apply Finset.sum_subset
      · intro q hq
        exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hq; omega)
      · intro q hq hq'
        have hge : N ≤ p + q := by
          have h1 : q < N := Finset.mem_range.mp hq
          have h2 : ¬ q < N - p := by simpa [Finset.mem_range] using hq'
          omega
        change ∑ r ∈ Finset.range N, (-1 : ℤ) ^ (p + q) * (h p r (p + q) : ℤ) * u ^ p = 0
        apply Finset.sum_eq_zero
        intro r _
        simp [h_hi p r (p + q) hge]
    rw [h_lhs, h_rhs, Finset.sum_Ico_eq_sum_range]
  · refine ⟨2,
      fun p q k => if (p = 0 ∧ q = 0 ∧ k = 0) ∨ (p = 1 ∧ q = 1 ∧ k = 1) then 1 else 0,
      fun p q => ∑ r ∈ Finset.range 2,
        if (p = 0 ∧ r = 0 ∧ p + q = 0) ∨ (p = 1 ∧ r = 1 ∧ p + q = 1) then 1 else 0,
      ?_, ?_, ?_, ?_⟩
    · intro p r k hk
      dsimp only
      split_ifs with h
      · omega
      · rfl
    · intro p r k hk
      dsimp only
      split_ifs with h
      · omega
      · rfl
    · intro p q
      rfl
    · intro heq
      have hval := congrArg (fun F => F 1 2) heq
      norm_num [OMA.S_mo_131433.mixedHodgePoly, OMA.S_mo_131433.logHodgePoly,
        Finset.sum_range_succ] at hval
