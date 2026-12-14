import OMAStatements.S_mo_321884
import Mathlib
open OMA.S_mo_321884 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_321884.main := by
  intro E
  have hp : ∀ t k, ‖phase E t k‖ = 1 := fun t k => Complex.norm_exp_ofReal_mul_I _
  refine ⟨hp, ?_, ?_⟩
  · intro n t k
    unfold block; split_ifs <;> simp [hp]
  intro x hx ε hε
  let f := fun k => 4 * ‖x k‖ ^ 2
  have hf : Summable f := hx.mul_left 4
  have ht := hf.hasSum.tendsto_sum_nat
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_order.mp ht).1 (∑' k, f k - ε) (by linarith))
  refine ⟨N, fun n hn t => ?_⟩
  let g := fun k => if k < n then (0:ℝ) else f k
  have hg0 : ∀ k, 0 ≤ g k := by intro k; dsimp [g,f]; split <;> positivity
  have hgf : ∀ k, g k ≤ f k := by intro k; dsimp [g,f]; split <;> first | positivity | rfl
  have hg := hf.of_nonneg_of_le hg0 hgf
  have hb (k : ℕ) : ‖block E n t k * x k - phase E t k * x k‖ ^ 2 ≤ g k := by
    by_cases h : k < n
    · simp [g,block,h]
    · simp only [block,h,if_false,one_mul,g]
      have hh := norm_sub_le (x k) (phase E t k * x k)
      rw [norm_mul,hp,one_mul] at hh
      dsimp [f]
      nlinarith [hh, norm_nonneg (x k), norm_nonneg (x k - phase E t k * x k)]
  apply lt_of_le_of_lt ((hg.of_nonneg_of_le (fun k => sq_nonneg _) hb).tsum_le_tsum hb hg)
  have eq := hg.sum_add_tsum_nat_add n
  have eq' := hf.sum_add_tsum_nat_add n
  have tail (i : ℕ) : g (i+n) = f (i+n) := by simp [g]
  simp only [tail] at eq
  have hz : ∑ k ∈ Finset.range n, g k = 0 := Finset.sum_eq_zero fun k hk => by simp [g,Finset.mem_range.mp hk]
  rw [hz,zero_add] at eq
  have hh := hN n hn
  linarith

