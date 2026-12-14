import OMAStatements.S_mo_281249
import Mathlib
-- Credit: @pankajarm

open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_281249.main := by
  rintro ⟨E, hadd, -, hext⟩
  let a : ℕ → ℝ≥0 := fun n => 2 ^ (n + 1)
  have hbound : ∀ N : ℕ, (N : ℝ≥0) ≤ E a 0 := by
    intro N
    let b : ℕ → ℝ≥0 := fun n => if n < N then a n else 0
    let r : ℕ → ℝ≥0 := fun n => if n < N then 0 else a n
    have hab : a = b + r := by
      funext n
      simp only [Pi.add_apply, b, r]
      split_ifs <;> simp
    have hb : (∃ C : ℝ≥0, ∀ n, b n ≤ C) := by
      refine ⟨∑ k ∈ Finset.range N, a k, fun n => ?_⟩
      simp only [b]
      split_ifs with h
      · exact Finset.single_le_sum (f := a) (fun _ _ => zero_le) (Finset.mem_range.mpr h)
      · exact zero_le
    have htr : OMA.S_mo_281249.trace b = N := by
      unfold OMA.S_mo_281249.trace
      rw [tsum_eq_sum (s := Finset.range N)]
      · have : ∀ n ∈ Finset.range N, (2 : ℝ≥0)⁻¹ ^ (n + 1) * b n = 1 := by
          intro n hn
          simp only [b, a, if_pos (Finset.mem_range.mp hn)]
          rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)]
        rw [Finset.sum_congr rfl this]
        simp
      · intro n hn
        simp [b, Finset.mem_range.not.mp hn]
    have h1 := congrFun (hadd b r) 0
    rw [← hab, hext b hb] at h1
    rw [h1, Pi.add_apply, htr]
    exact le_self_add
  obtain ⟨N, hN⟩ := exists_nat_gt (E a 0)
  exact absurd (hbound N) (not_le.mpr hN)
