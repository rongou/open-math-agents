import OMAStatements.S_arxiv_1906_09863
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1906_09863.main := by
  intro p a I₁ I₂ hp ha0 ha1 h
  have hb0 : 0 < 1 - a := by linarith
  have hmin : IsLocalMin (fun t : ℝ => t ^ p * I₁ + (1 - t) ^ p * I₂) a := by
    filter_upwards [Icc_mem_nhds ha0 ha1] with t ht
    exact h t ht
  have d1 : HasDerivAt (fun t : ℝ => t ^ p) (p * a ^ (p - 1)) a :=
    Real.hasDerivAt_rpow_const (Or.inl ha0.ne')
  have d2 : HasDerivAt (fun t : ℝ => (1 - t) ^ p) (p * (1 - a) ^ (p - 1) * (-1)) a := by
    have hl : HasDerivAt (fun t : ℝ => 1 - t) (-1) a := by
      simpa using (hasDerivAt_id a).const_sub 1
    exact (Real.hasDerivAt_rpow_const (Or.inl hb0.ne')).comp a hl
  have hd := (d1.mul_const I₁).add (d2.mul_const I₂)
  have h0 := hmin.hasDerivAt_eq_zero hd
  have hp0 : p ≠ 0 := by linarith
  have key : a ^ (p - 1) * I₁ = (1 - a) ^ (p - 1) * I₂ := by
    have : p * (a ^ (p - 1) * I₁ - (1 - a) ^ (p - 1) * I₂) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 hp0
    · linarith
  have ea : a ^ p = a ^ (p - 1) * a := by
    rw [← Real.rpow_add_one ha0.ne']; ring_nf
  have eb : (1 - a) ^ p = (1 - a) ^ (p - 1) * (1 - a) := by
    rw [← Real.rpow_add_one hb0.ne']; ring_nf
  have v : a ^ p * I₁ + (1 - a) ^ p * I₂ = a ^ (p - 1) * I₁ := by
    rw [ea, eb]
    have : (1 - a) ^ (p - 1) * (1 - a) * I₂ = (1 - a) * ((1 - a) ^ (p - 1) * I₂) := by ring
    rw [this, ← key]
    ring
  exact ⟨key, v, v.trans key⟩
