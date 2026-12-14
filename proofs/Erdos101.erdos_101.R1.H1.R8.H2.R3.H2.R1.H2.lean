import OMAReductions.R_Erdos101_erdos_101_R1_H1_R8_H2_R3_H2_R1

open EuclideanGeometry MvPolynomial Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R3_H2_R1.H2 := by
  intro P d m t hP hsum
  by_contra hcon
  push_neg at hcon
  have ht : 0 < t := by
    have h1 := hcon 1 one_ne_zero (by simp)
    simpa using h1
  have hne : (Finset.univ : Finset (Fin m → ↥P)).Nonempty := by
    obtain ⟨p, hp⟩ := hP
    exact ⟨fun _ => ⟨p, hp⟩, Finset.mem_univ _⟩
  refine absurd hsum (not_le.mpr ?_)
  calc _ < ∑ _u : Fin m → ↥P, t := by
          apply Finset.sum_lt_sum_of_nonempty hne
          intro u _
          split_ifs with hG
          · obtain ⟨G, hG0, hGd, hGu⟩ := hG
            refine lt_of_le_of_lt ?_ (hcon G hG0 hGd)
            exact_mod_cast Finset.card_le_card (fun x hx => by
              simp only [Finset.mem_filter] at hx ⊢
              exact ⟨hx.1, hx.2 G hGd hGu⟩)
          · exact ht
    _ = t * (P.card : ℝ) ^ m := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe]
          ring
