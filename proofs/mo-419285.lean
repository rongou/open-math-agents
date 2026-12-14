import OMAStatements.S_mo_419285
import Mathlib
open OMA.S_mo_419285
theorem OMA.solution : type_of% @OMA.S_mo_419285.main := by
  intro F _ _ Vec Spinor _ _ _ _ n B φ
  obtain ⟨D, hD⟩ : ∃ D, D = B.dirac φ := ⟨_, rfl⟩
  have hV (X : Vec) : B.g (∑ i, B.inner (B.cliff (B.e i) D) φ • B.e i) X = B.inner (B.cliff X D) φ := by
    conv_rhs => rw [B.e_decomp X]
    simp [map_sum, mul_comm]
  rw [← hD]
  refine ⟨hV, ?_⟩
  nth_rw 3 [hD]
  simp only [SpinorBundle.dirac, SpinorBundle.div, map_sum, LinearMap.sum_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := B.lc_metric (B.e i) (∑ i, B.inner (B.cliff (B.e i) D) φ • B.e i) (B.e i)
  rw [hV, hV] at h
  have := B.spinConn_metric (B.e i) (B.cliff (B.e i) D) φ
  rw [B.spinConn_cliff] at this
  simp at this
  linear_combination h - this - B.cliff_skew (B.e i) D (B.spinConn (B.e i) φ)
