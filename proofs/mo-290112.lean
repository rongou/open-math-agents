import OMAStatements.S_mo_290112
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_290112.main := by
  intro K _ H _ μ v h ⟨x, hx⟩ heq
  have hx1 : x ∈ μ ⁻¹' {h} := by rw [heq]; exact hx
  have hx2 : x ^ 2 ∈ μ ⁻¹' {h} := by
    rw [heq]
    show 0 < Multiplicative.toAdd (v (x ^ 2))
    rw [map_pow, toAdd_pow]
    rw [nsmul_eq_mul]; push_cast; omega
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx1 hx2
  have hh : h = 1 := by
    rw [map_pow, hx1, pow_two] at hx2
    exact mul_eq_left.mp hx2
  have h1 : (1 : Kˣ) ∈ μ ⁻¹' {h} := by
    simp [hh]
  rw [heq] at h1
  simp at h1
