import OMAStatements.S_oeis_a401268

open OMA.S_oeis_a401268

private theorem lesserTwin_mod_three {p : ℕ} (h : LesserTwin p) (hp : 3 < p) :
    p % 3 = 2 := by
  by_contra hmod
  have hd : 3 ∣ p ∨ 3 ∣ p + 2 := by omega
  rcases hd with hd | hd
  · have := h.1.eq_one_or_self_of_dvd 3 hd
    omega
  · have := h.2.eq_one_or_self_of_dvd 3 hd
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a401268.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p h hp
    have := lesserTwin_mod_three h hp
    omega
  · exact fun _ _ _ h => ⟨⟨h, le_rfl⟩, fun _ hq => hq.2⟩
  · intro p q h hp hq
    have := lesserTwin_mod_three h hp
    have := h.1.eq_two_or_odd
    have := hq.1.1.1.eq_two_or_odd
    have := hq.1.2
    rw [Nat.even_iff]
    omega
  · constructor
    · intro larger finite
      have h5 : LesserTwin 5 := by norm_num [LesserTwin]
      obtain ⟨p, hp, hmax⟩ := Set.exists_max_image _ id finite ⟨5, h5⟩
      have h5p : 5 ≤ p := hmax 5 h5
      obtain ⟨q, hq, hle⟩ := larger p hp (by omega)
      have hqp : q ≤ p := hmax q hq
      omega
    · intro infinite p _ _
      obtain ⟨q, hq, hlt⟩ := infinite.exists_gt ((7 * p + 4) / 3)
      exact ⟨q, hq, hlt.le⟩
