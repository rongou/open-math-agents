import OMAStatements.S_arxiv_1804_05479
import Mathlib
theorem hq2aux_1804 (ρ u v : ℝ) (hρ : ρ ≠ 0) (huv : u ≠ v) :
    OMA.S_arxiv_1804_05479.exitRatio (-ρ) u v = -(1 + OMA.S_arxiv_1804_05479.exitRatio ρ u v) := by
  unfold OMA.S_arxiv_1804_05479.exitRatio
  have hA := Real.exp_pos (-2 * ρ * u)
  have hB := Real.exp_pos (-2 * ρ * v)
  have hne : Real.exp (-2 * ρ * v) ≠ Real.exp (-2 * ρ * u) := by
    intro h
    have h1 := Real.exp_injective h
    have h2 : ρ * (u - v) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact hρ h3
    · exact huv (by linarith)
  have hAB : Real.exp (-2 * ρ * v) - Real.exp (-2 * ρ * u) ≠ 0 := sub_ne_zero.2 hne
  have hBA : Real.exp (-2 * ρ * u) - Real.exp (-2 * ρ * v) ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  rw [show -2 * -ρ * u = -(-2 * ρ * u) by ring, show -2 * -ρ * v = -(-2 * ρ * v) by ring,
    Real.exp_neg, Real.exp_neg]
  generalize Real.exp (-2 * ρ * u) = A at *
  generalize Real.exp (-2 * ρ * v) = B at *
  have hA' : A ≠ 0 := hA.ne'
  have hB' : B ≠ 0 := hB.ne'
  rw [inv_sub_inv hB' hA']
  field_simp
  ring

open OMA.S_arxiv_1804_05479 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1804_05479.main := by
  intro x a b d var hbx hxa hd hv
  have hρ : d / var ≠ 0 := div_ne_zero hd hv.ne'
  have e : -d / var = -(d / var) := neg_div _ _
  unfold upperMean lowerMean
  rw [e, hq2aux_1804 _ _ _ hρ (by linarith : a ≠ b), hq2aux_1804 _ _ _ hρ (by linarith : x ≠ b),
    hq2aux_1804 _ _ _ hρ (by linarith : a ≠ x)]
  constructor <;> ring
