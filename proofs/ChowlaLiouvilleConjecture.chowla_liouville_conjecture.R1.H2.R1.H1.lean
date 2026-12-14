import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H2_R1
import Mathlib

/-!
# ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H2.R1.H1: integer bounds give the limit

If `m * |S N| ≤ N` eventually for every `m ≥ 1`, then for `ε > 0` take `m > 1/ε`: eventually
`|S N / N| ≤ 1/m < ε`, so `S N / N → 0`.
-/

namespace ChowlaBridgeStep

def S (d N : ℕ) : ℤ :=
  ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + d)

end ChowlaBridgeStep

open Filter

theorem OMA.solution :
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H2_R1.H1 := by
  intro h d hd
  have key : Tendsto (fun N : ℕ => ((ChowlaBridgeStep.S d N : ℤ) : ℝ) / (N : ℝ)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m0, hm0⟩ := exists_nat_gt (1 / ε)
    obtain ⟨N0, hN0⟩ := h d hd (m0 + 1) (by omega)
    refine ⟨max N0 1, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hb : ((m0 + 1 : ℕ) : ℤ) * |ChowlaBridgeStep.S d N| ≤ (N : ℤ) :=
      hN0 N (le_trans (le_max_left _ _) hN)
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hm : (0 : ℝ) < ((m0 + 1 : ℕ) : ℝ) := by positivity
    have hb' : ((m0 + 1 : ℕ) : ℝ) * |((ChowlaBridgeStep.S d N : ℤ) : ℝ)| ≤ (N : ℝ) := by
      exact_mod_cast hb
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hNpos, div_lt_iff₀ hNpos]
    have hεm : 1 < ε * ((m0 + 1 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ hε] at hm0
      push_cast
      nlinarith
    have h1 : |((ChowlaBridgeStep.S d N : ℤ) : ℝ)| ≤ (N : ℝ) / ((m0 + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hm]
      linarith
    have h2 : (N : ℝ) / ((m0 + 1 : ℕ) : ℝ) < ε * N := by
      rw [div_lt_iff₀ hm]
      nlinarith
    linarith
  refine key.congr fun N => ?_
  simp [ChowlaBridgeStep.S]
