import OMAStatements.S_mo_496150

open OMA.S_mo_496150

theorem OMA.solution : type_of% @OMA.S_mo_496150.main := by
  intro G _ v hv_mul hv_inv hv_pow p hp a n c
  constructor
  · intro hc
    refine ⟨(p ^ (-(a + n)))⁻¹ * c, ?_, ?_⟩
    · rw [hv_mul, hv_inv, hv_pow, hp, hc]
      ring
    · group
  · rintro ⟨u, hu, rfl⟩
    rw [hv_mul, hv_pow, hp, hu]
    ring
