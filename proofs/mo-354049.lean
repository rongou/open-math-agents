import OMAStatements.S_mo_354049

section

open OMA.S_mo_354049

theorem OMA.solution : type_of% @OMA.S_mo_354049.main := by
  intro I M U
  refine ⟨?_, ?_, ?_⟩
  · intro s1 s2 h
    rcases s1 with ⟨i1, k1, x1, hi1, hk1⟩
    rcases s2 with ⟨i2, j2, x2, hi2, hj2⟩
    simp only [Cech1.d1, Cech0.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨⟨i1, j2, k1, x1, hi1, hj2, hk1⟩, ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨i, j, k, x, hi, hj, hk⟩ ⟨h1, h2⟩
    simp only [Cech2.d1, Cech2.d2, Cech1.mk.injEq] at h1 h2
    rcases h1 with ⟨rfl, rfl, rfl⟩
    rcases h2 with ⟨_, rfl, _⟩
    rfl
  · intro s0 s2 h
    rcases s0 with ⟨j0, k0, x0, hj0, hk0⟩
    rcases s2 with ⟨i2, j2, x2, hi2, hj2⟩
    simp only [Cech1.d1, Cech1.d0, Cech0.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨⟨i2, j0, k0, x0, hi2, hj0, hk0⟩, ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨i, j, k, x, hi, hj, hk⟩ ⟨h0, h2⟩
    simp only [Cech2.d0, Cech2.d2, Cech1.mk.injEq] at h0 h2
    rcases h0 with ⟨rfl, rfl, rfl⟩
    rcases h2 with ⟨rfl, _, _⟩
    rfl
  · intro s0 s1 h
    rcases s0 with ⟨j0, k0, x0, hj0, hk0⟩
    rcases s1 with ⟨i1, k1, x1, hi1, hk1⟩
    simp only [Cech1.d0, Cech0.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨⟨i1, j0, k0, x0, hi1, hj0, hk0⟩, ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨i, j, k, x, hi, hj, hk⟩ ⟨h0, h1⟩
    simp only [Cech2.d0, Cech2.d1, Cech1.mk.injEq] at h0 h1
    rcases h0 with ⟨rfl, rfl, rfl⟩
    rcases h1 with ⟨rfl, _, _⟩
    rfl

end
