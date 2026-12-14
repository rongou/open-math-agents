import OMAReductions.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H2_R1_H1_R1

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H2_R1_H1_R1.H2 := by
  classical
  intro T U sub inj B rich
  let point (x : ℝ) : ℝ² :=
    if h : ∃ p ∈ U, p 0 = x then h.choose else 0
  have recover (p : ℝ²) (hp : p ∈ U) : point (p 0) = p := by
    have h : ∃ q ∈ U, q 0 = p 0 := ⟨p, hp, rfl⟩
    simp only [point, dif_pos h]
    exact inj (sub h.choose_spec.1) (sub hp) h.choose_spec.2
  let f (e : ℝ × ℝ) := line[ℝ, point e.1, point e.2]
  have pair (L : ↥B) : ∃ p q : ℝ², p ∈ U ∧ q ∈ U ∧ p ∈ L.val ∧ q ∈ L.val ∧ p 0 < q 0 := by
    obtain ⟨p, hp, q, hq, hn⟩ := Finset.one_lt_card.mp (rich L.val L.property).2
    obtain ⟨pu, pl⟩ := Finset.mem_filter.mp hp
    obtain ⟨qu, ql⟩ := Finset.mem_filter.mp hq
    have hx : p 0 ≠ q 0 := fun eq => hn (inj (sub pu) (sub qu) eq)
    rcases lt_or_gt_of_ne hx with lt | gt
    · exact ⟨p, q, pu, qu, pl, ql, lt⟩
    · exact ⟨q, p, qu, pu, ql, pl, gt⟩
  choose p q hp hq hpl hql hlt using pair
  let edge (L : ↥B) : ℝ × ℝ := (p L 0, q L 0)
  have decode (L : ↥B) : f (edge L) = L.val := by
    change line[ℝ, point (p L 0), point (q L 0)] = L.val
    rw [recover _ (hp L), recover _ (hq L)]
    obtain ⟨⟨a, _, b, _, _, he⟩, _⟩ := (rich L.val L.property).1
    rw [← he]
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne (he.symm ▸ hpl L) (he.symm ▸ hql L)
      (fun eq => (hlt L).ne (congrArg (fun r : ℝ² => r 0) eq))
  refine ⟨B.attach.image edge, f, ?_, ?_, ?_⟩
  · have hi : Function.Injective edge := fun {L K} h =>
      Subtype.ext ((decode L).symm.trans ((congrArg f h).trans (decode K)))
    rw [Finset.card_image_of_injective _ hi, Finset.card_attach]
  · intro e he d hd eq
    obtain ⟨L, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨K, _, rfl⟩ := Finset.mem_image.mp hd
    exact congrArg edge (Subtype.ext ((decode L).symm.trans (eq.trans (decode K))))
  · intro e he
    obtain ⟨L, _, rfl⟩ := Finset.mem_image.mp he
    rw [decode]
    exact ⟨L.property, hlt L, ⟨p L, hp L, hpl L, rfl⟩, q L, hq L, hql L, rfl⟩
