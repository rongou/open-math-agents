import OMAReductions.R_Erdos396_erdos_396_R4_H2_R5_H3_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R5_H3_R2_H2_R1.H2 := by
  intro a u v ha hau huv hv2 hlo hhi p hp
  obtain ⟨d, rfl⟩ : ∃ d, v = u + d := ⟨v - u, by omega⟩
  rw [Nat.add_sub_cancel_left] at hlo hhi
  have e1 : 2 * a * d = 2 * (a * d) := by ring
  rw [e1] at hlo hhi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp
  · rw [hp]
    have hq : (a - 1 + a * u * (u + d)) / u = a * d + u * a := by
      rw [show a * u * (u + d) = u * (a * (u + d)) by ring,
        Nat.add_mul_div_left _ _ (show 0 < u by omega),
        Nat.div_eq_of_lt (show a - 1 < u by omega)]
      all_goals ring
    rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show a * d < u by omega)]
    omega
  · rw [hp]
    have hq : (a - 1 + a * u * (u + d)) / (u + d) = a * u := by
      rw [show a * u * (u + d) = (u + d) * (a * u) by ring,
        Nat.add_mul_div_left _ _ (show 0 < u + d by omega),
        Nat.div_eq_of_lt (show a - 1 < u + d by omega)]
      all_goals ring
    rw [hq]
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    have e2 : (b + 1) * d = b * d + d := by ring
    rw [e2] at hlo hhi
    obtain ⟨c, hc⟩ : ∃ c, u = b * d + c := ⟨u - b * d, by omega⟩
    have key : (b + 1) * u = c + (u + d) * b := by
      rw [hc]
      ring
    rw [key, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show c < u + d by omega)]
    omega
