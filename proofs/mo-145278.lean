import OMAStatements.S_mo_145278

theorem OMA.solution : type_of% @OMA.S_mo_145278.main := by
  intro K _
  refine ⟨?_, ?_, ?_⟩
  · intro a b u hu
    unfold OMA.S_mo_145278.septic1
    field_simp [hu]
    ring
  · intro a x
    unfold OMA.S_mo_145278.septic2
    ring
  · intro a w h2 ha hw hpow
    have hmul : 2 * OMA.S_mo_145278.septic2 a ((w + 1) / (w - 1)) = 0 := by
      unfold OMA.S_mo_145278.septic2
      have h1 : (1 + a) * w ^ 7 + (1 - a) = 0 := by
        rw [hpow]
        field_simp [ha]
        ring
      have h2' : 2 * (((w + 1) / (w - 1)) ^ 7 + 21 * ((w + 1) / (w - 1)) ^ 5 +
          35 * ((w + 1) / (w - 1)) ^ 3 + 7 * ((w + 1) / (w - 1)) +
          a * (7 * ((w + 1) / (w - 1)) ^ 6 + 35 * ((w + 1) / (w - 1)) ^ 4 +
            21 * ((w + 1) / (w - 1)) ^ 2 + 1)) =
          128 * ((1 + a) * w ^ 7 + (1 - a)) / (w - 1) ^ 7 := by
        field_simp [hw]
        ring
      rw [h2', h1]
      simp
    exact (mul_eq_zero.mp hmul).resolve_left h2
