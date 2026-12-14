import OMAStatements.S_mo_374643

open OMA.S_mo_374643

private theorem weight_pos {r : ℕ} (hr : 0 < r) (c : Composition r) :
    0 < weight c := by
  unfold weight
  have hl : 0 < c.length := c.length_pos_iff.mpr hr
  apply mul_pos
  · exact div_pos (by exact_mod_cast hr) (by exact_mod_cast hl)
  · apply List.prod_pos
    intro a ha
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
    positivity

private theorem support_iff {r : ℕ} (hr : 0 < r) (d : ℕ →₀ ℕ) :
    d ∈ (stieltjesPolynomial r).support ↔ ∃ c : Composition r, exponents c = d := by
  classical
  rw [stieltjesPolynomial, if_neg hr.ne', MvPolynomial.mem_support_iff,
    MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  constructor
  · intro h
    by_contra hn
    apply h
    push_neg at hn
    exact Finset.sum_eq_zero fun c _ => if_neg (hn c)
  · rintro ⟨c, hc⟩
    have hp : 0 < ∑ x : Composition r, if exponents x = d then weight x else 0 := by
      apply Finset.sum_pos'
      · intro x hx
        split
        · exact (weight_pos hr x).le
        · exact le_rfl
      · exact ⟨c, Finset.mem_univ _, by simpa [hc] using weight_pos hr c⟩
    exact hp.ne'

theorem OMA.solution : type_of% @OMA.S_mo_374643.main := by
  classical
  intro r
  by_cases hr : r = 0
  · subst r
    simp [stieltjesPolynomial, MvPolynomial.support_one]
  · have hp : 0 < r := Nat.pos_of_ne_zero hr
    let f : Nat.Partition r → ℕ →₀ ℕ := fun p => p.parts.toFinsupp
    have hf : Function.Injective f := by
      intro p q h
      apply Nat.Partition.ext
      exact Multiset.toFinsupp.injective h
    have he : (stieltjesPolynomial r).support = Finset.univ.image f := by
      ext d
      rw [support_iff hp, Finset.mem_image]
      constructor
      · rintro ⟨c, hc⟩
        exact ⟨Nat.Partition.ofComposition r c, Finset.mem_univ _, hc⟩
      · rintro ⟨p, _, h⟩
        obtain ⟨c, hc⟩ := Nat.Partition.ofComposition_surj p
        exact ⟨c, by change f (Nat.Partition.ofComposition r c) = d; rw [hc, h]⟩
    rw [he, Finset.card_image_of_injective _ hf, Finset.card_univ]
