import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R1_H2_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R1_H2_R2_H2_R1.H1 := by
  intro u v p S hp hu h R x y
  have h1 : ∏ r ∈ S, (1 + r) = (1 + p) * ∏ r ∈ S.erase p, (1 + r) :=
    (Finset.mul_prod_erase S (fun r => 1 + r) hp).symm
  have h2 : ∏ r ∈ S, r = p * ∏ r ∈ S.erase p, r :=
    (Finset.mul_prod_erase S (fun r => r) hp).symm
  have hP : 0 < ∏ r ∈ S.erase p, (1 + r) := Finset.prod_pos (fun r _ => by omega)
  have key : x * (1 + p) = y * p := by
    show u * (∏ r ∈ S.erase p, (1 + r)) * (1 + p) = v * (∏ r ∈ S.erase p, r) * p
    rw [h1, h2] at h
    calc u * (∏ r ∈ S.erase p, (1 + r)) * (1 + p)
        = u * ((1 + p) * ∏ r ∈ S.erase p, (1 + r)) := by ring
      _ = v * (p * ∏ r ∈ S.erase p, r) := h
      _ = v * (∏ r ∈ S.erase p, r) * p := by ring
  have hxpos : 0 < x := by
    show 0 < u * ∏ r ∈ S.erase p, (1 + r)
    exact Nat.mul_pos hu hP
  clear_value x y
  have hlt : x < y := by
    by_contra hc
    push_neg at hc
    nlinarith [hc, Nat.zero_le p]
  obtain ⟨g, rfl⟩ : ∃ g, y = x + g := ⟨y - x, by omega⟩
  have hxg : x = g * p := by nlinarith
  have hg : 0 < g := by omega
  have hyg : x + g = g * (1 + p) := by rw [hxg]; ring
  rw [Nat.add_sub_cancel_left]
  refine ⟨hlt, ⟨p, hxg⟩, ?_, ?_⟩
  · rw [hxg]
    exact Nat.mul_div_cancel_left p hg
  · rw [hyg]
    exact Nat.mul_div_cancel_left (1 + p) hg
