import OMAStatements.S_mo_117296

theorem OMA.solution : type_of% @OMA.S_mo_117296.main := by
  intro p ℓ hp hℓ
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have key : ∀ n : ℤ, (ℓ : ℤ) ∣ ∑ i ∈ Finset.range p, n ^ i ↔
      ∑ i ∈ Finset.range p, ((n : ZMod ℓ)) ^ i = 0 := by
    intro n
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rfl
  constructor
  · rintro ⟨n, hn⟩
    rw [key] at hn
    set x : ZMod ℓ := (n : ZMod ℓ)
    have hxp : x ^ p = 1 := by
      have := geom_sum_mul x p
      rw [hn, zero_mul] at this
      exact (sub_eq_zero.1 this.symm)
    by_cases hx1 : x = 1
    · left
      rw [hx1] at hn
      simp at hn
      have : (ℓ : ℕ) ∣ p := (ZMod.natCast_eq_zero_iff p ℓ).1 hn
      exact ((Nat.prime_dvd_prime_iff_eq hℓ hp).1 this)
    · right
      have hx0 : x ≠ 0 := by
        intro h; rw [h, zero_pow hp.ne_zero] at hxp; exact zero_ne_one hxp
      have hord : orderOf x = p := by
        rcases (Nat.dvd_prime hp).1 (orderOf_dvd_of_pow_eq_one hxp) with h | h
        · exact absurd (orderOf_eq_one_iff.1 h) hx1
        · exact h
      have hd : orderOf x ∣ ℓ - 1 := ZMod.orderOf_dvd_card_sub_one hx0
      rw [hord] at hd
      exact ((Nat.modEq_iff_dvd' hℓ.one_le).2 hd).symm
  · rintro (rfl | h)
    · refine ⟨1, ?_⟩
      simp
    · have hd : p ∣ Fintype.card (ZMod ℓ)ˣ := by
        rw [ZMod.card_units]
        exact (Nat.modEq_iff_dvd' hℓ.one_le).1 h.symm
      obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card p hd
      set x : ZMod ℓ := (u : ZMod ℓ)
      have hox : orderOf x = p := by rw [orderOf_units]; exact hu
      have hxp : x ^ p = 1 := by rw [← hox]; exact pow_orderOf_eq_one x
      have hx1 : x ≠ 1 := by
        intro h; rw [h, orderOf_one] at hox; exact hp.one_lt.ne hox
      refine ⟨(x.val : ℤ), ?_⟩
      rw [key]
      have hcast : ((x.val : ℤ) : ZMod ℓ) = x := by simp
      rw [hcast]
      have := geom_sum_mul x p
      rw [hxp, sub_self] at this
      rcases mul_eq_zero.1 this with h0 | h0
      · exact h0
      · exact absurd (sub_eq_zero.1 h0) hx1
