import OMAStatements.S_mo_293371
import Mathlib

open Filter Topology OMA.S_mo_293371 in
theorem OMA.solution : type_of% @OMA.S_mo_293371.main := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := by positivity
  have hsle : Real.sqrt 2 ≤ 3 / 2 := by nlinarith
  have hf : ∀ y, Real.sqrt 2 ≤ y → Real.sqrt 2 ≤ f y := by
    intro y hy
    unfold f
    split_ifs with h
    · exact Real.sqrt_le_sqrt (by linarith)
    · push Not at h
      rw [le_div_iff₀ (by linarith)]
      nlinarith
  have h5 : 2 ≤ Real.sqrt 5 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hx : ∀ n, Real.sqrt 2 ≤ x n := by
    intro n
    induction n with
    | zero =>
      show Real.sqrt 2 ≤ (1 + Real.sqrt 5) / 2
      linarith
    | succ n ih =>
      unfold x at ih ⊢
      rw [Function.iterate_succ_apply']
      exact hf _ ih
  refine ⟨fun n _ => hx n, ?_, ?_⟩
  · have := hx 11
    linarith
  · intro h
    have hev := (tendsto_order.1 h).2 (Real.sqrt 2) hs0
    obtain ⟨n, hn⟩ := hev.exists
    linarith [hx n]
