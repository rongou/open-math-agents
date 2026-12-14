import OMAStatements.S_mo_335985

open OMA.S_mo_335985

theorem OMA.solution : type_of% @OMA.S_mo_335985.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z ⟨hx, hy, hz⟩
    refine ⟨?_, ?_, ?_⟩
    · exact (mul_eq_zero.mp hx).resolve_left two_ne_zero
    · exact (mul_eq_zero.mp hy).resolve_left two_ne_zero
    · exact (mul_eq_zero.mp hz).resolve_left two_ne_zero
  · let p0 : ConicPoints ℂ := ⟨(1, Complex.I, 0), by
      refine ⟨Or.inl one_ne_zero, ?_⟩
      simp [Complex.I_sq]⟩
    exact ⟨fun q => (p0, q), fun _ => rfl⟩
  · rintro ⟨s, _⟩
    let q0 : ProjLinePoints ℝ := ⟨(1, 0), Or.inl one_ne_zero⟩
    obtain ⟨⟨x, y, z⟩, hne, hsum⟩ := (s q0).1
    have hx : x = 0 := by nlinarith
    have hy : y = 0 := by nlinarith
    have hz : z = 0 := by nlinarith
    rcases hne with h | h | h
    · exact h hx
    · exact h hy
    · exact h hz
