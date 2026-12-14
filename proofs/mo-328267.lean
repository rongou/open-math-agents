import OMAStatements.S_mo_328267
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_328267.main := by
  intro n hn G H dG dH C df hg hk hcompat hdf
  have h1 : G⁻¹ * G = 1 := nonsing_inv_mul _ hg
  have h2 : (G + H)⁻¹ * (G + H) = 1 := nonsing_inv_mul _ hk
  have he : dG + dH = (G + H) * C + (dH - H * C) := by rw [hcompat, add_mul]; abel
  rw [hdf, he, mul_add, trace_add, hcompat, ← mul_assoc, h2, one_mul, ← mul_assoc, h1, one_mul]
  abel
