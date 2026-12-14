import OMAReductions.R_oeis_a347865_R1

-- Step oeis-a347865.R1.H1: hypothesis H1 of reduction oeis-a347865.R1
-- Credit: @Stewasev
-- H1 := ∀ p : ℕ, Nat.Prime p → (p % 8 = 1 ∨ p % 8 = 3) →     ∃ w x : ℕ, w ^ 2 + 2 * x ^ 2 = p
-- Proof: -2 is a square mod p; Thue's pigeonhole lemma gives x ≡ a*y with |x|,|y| ≤ √p,
-- so p ∣ x^2 + 2 y^2 < 3p, hence x^2 + 2y^2 ∈ {p, 2p}.

theorem OMA.solution : OMA.R_oeis_a347865_R1.H1 := by
  intro p hp hmod
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by rintro rfl; omega
  obtain ⟨a, ha⟩ := (ZMod.exists_sq_eq_neg_two_iff hp2).mpr hmod
  set m := Nat.sqrt p with hm
  have hm2 : m * m ≤ p := Nat.sqrt_le p
  have hm3 : p < (m + 1) * (m + 1) := Nat.lt_succ_sqrt p
  have hmne : m * m ≠ p := by
    intro h
    rcases hp.eq_one_or_self_of_dvd m ⟨m, h.symm⟩ with h1 | h1
    · rw [h1] at h; exact hp.one_lt.ne' (by simpa using h.symm)
    · rw [h1] at h
      have : p * p = p * 1 := by simpa using h
      have := Nat.eq_of_mul_eq_mul_left hp.pos this
      exact hp.one_lt.ne' this
  have hmlt : m * m < p := lt_of_le_of_ne hm2 hmne
  -- pigeonhole
  let s : Finset (ℕ × ℕ) := Finset.range (m + 1) ×ˢ Finset.range (m + 1)
  let f : ℕ × ℕ → ZMod p := fun uv => (uv.1 : ZMod p) - a * (uv.2 : ZMod p)
  have hcard : (Finset.univ : Finset (ZMod p)).card < s.card := by
    simp only [s, Finset.card_product, Finset.card_range, Finset.card_univ, ZMod.card]
    exact hm3
  obtain ⟨⟨u1, v1⟩, h1, ⟨u2, v2⟩, h2, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (f := f) hcard (fun _ _ => Finset.mem_univ _)
  simp only [s, Finset.mem_product, Finset.mem_range] at h1 h2
  change (u1 : ZMod p) - a * (v1 : ZMod p) = (u2 : ZMod p) - a * (v2 : ZMod p) at heq
  set x : ℤ := (u1 : ℤ) - u2 with hx
  set y : ℤ := (v1 : ℤ) - v2 with hy
  have hxy : ((x : ℤ) : ZMod p) = a * ((y : ℤ) : ZMod p) := by
    simp only [hx, hy, Int.cast_sub, Int.cast_natCast]
    linear_combination heq
  have hdvd : (p : ℤ) ∣ x ^ 2 + 2 * y ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hxy]
    linear_combination (-((y : ZMod p)) ^ 2) * ha
  obtain ⟨c, hc⟩ := hdvd
  have hxb : x ^ 2 ≤ (m : ℤ) * m := by
    have h1' : |x| ≤ m := by rw [abs_le]; constructor <;> omega
    nlinarith [abs_nonneg x, sq_abs x]
  have hyb : y ^ 2 ≤ (m : ℤ) * m := by
    have h1' : |y| ≤ m := by rw [abs_le]; constructor <;> omega
    nlinarith [abs_nonneg y, sq_abs y]
  have hmltz : (m : ℤ) * m < p := by exact_mod_cast hmlt
  have hpos : 0 < x ^ 2 + 2 * y ^ 2 := by
    have : x ≠ 0 ∨ y ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      apply hne
      have e1 : u1 = u2 := by omega
      have e2 : v1 = v2 := by omega
      rw [e1, e2]
    rcases this with h | h
    · have := pow_pos (abs_pos.mpr h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg y]
    · have := pow_pos (abs_pos.mpr h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg x]
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hc0 : 0 < c := by
    by_contra h0; push_neg at h0
    nlinarith
  have hc3 : c < 3 := by
    by_contra h0; push_neg at h0
    nlinarith
  have hc12 : c = 1 ∨ c = 2 := by omega
  rcases hc12 with rfl | rfl
  · refine ⟨x.natAbs, y.natAbs, ?_⟩
    have : ((x.natAbs ^ 2 + 2 * y.natAbs ^ 2 : ℕ) : ℤ) = (p : ℤ) := by
      push_cast
      rw [sq_abs, sq_abs]
      linarith
    exact_mod_cast this
  · have hev : Even (x ^ 2) := ⟨p - y ^ 2, by linarith⟩
    obtain ⟨r, hr⟩ := (Int.even_pow.mp hev).1
    refine ⟨y.natAbs, r.natAbs, ?_⟩
    have : ((y.natAbs ^ 2 + 2 * r.natAbs ^ 2 : ℕ) : ℤ) = (p : ℤ) := by
      push_cast
      rw [sq_abs, sq_abs]
      rw [hr] at hc
      nlinarith
    exact_mod_cast this
