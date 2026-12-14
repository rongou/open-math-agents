import OMAStatements.S_mo_423656
import Mathlib
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_423656.main := by
  intro c N p hc _hN h0 hlast _hinc hmesh
  have hsum (n : ℕ) : (∑ i ∈ Finset.range (N n), (p n (i+1) - p n i)) = 2 * Real.pi := by
    rw [Finset.sum_range_sub, hlast, h0, sub_zero]
  constructor
  · apply tendsto_atTop.2
    intro b
    let M := |b| + 1
    have hM : 0 < M := by dsimp [M]; positivity
    have he : 0 < 2 * Real.pi * c / M := by positivity
    filter_upwards [hmesh _ he] with n hn
    have h := Finset.sum_le_sum (s := Finset.range (N n)) (fun i hi => (hn i (Finset.mem_range.mp hi)).le)
    rw [hsum] at h
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h ⊢
    have ht : 2 * Real.pi * M ≤ (N n : ℝ) * (2 * Real.pi * c) := by
      calc
        _ ≤ ((N n : ℝ) * (2 * Real.pi * c / M)) * M := mul_le_mul_of_nonneg_right h hM.le
        _ = _ := by field_simp
    have hh : M ≤ (N n : ℝ) * c := by nlinarith [Real.pi_pos]
    exact le_trans (by dsimp [M]; linarith [le_abs_self b]) hh
  · have eqn (n : ℕ) : (∑ i ∈ Finset.range (N n), c * (p n (i+1) - p n i)) = (∫ _θ in (0 : ℝ)..2 * Real.pi, c) := by
      rw [← Finset.mul_sum, hsum, intervalIntegral.integral_const]
      simp [mul_comm]
    simpa only [eqn] using (tendsto_const_nhds (x := (∫ _θ in (0 : ℝ)..2 * Real.pi, c)) (f := (atTop : Filter ℕ)))
