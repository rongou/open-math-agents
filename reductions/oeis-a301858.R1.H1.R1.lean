import OMAReductions.R_oeis_a301858_R1

/-!
# Constructive cases for A301858

For primes congruent to 17 modulo 24, a collision in a square of residues
produces a short vector whose norm is a multiple of p. This gives a
representation by x squared plus twice y squared.

For the other prime residue modulo 24, a multiple of five splits by the
3-4-5 identity. The three indicated residues modulo seven admit another
norm-preserving transformation after a sign change or interchange.
The two hypotheses partition the cases left by these constructions.
-/

namespace A301858Congruences

private theorem square_sum_mod_five :
    ∀ x y : ZMod 5, (x ^ 2 + y ^ 2 = 1 ∨ x ^ 2 + y ^ 2 = 4) → x = 0 ∨ y = 0 := by
  decide +kernel

/-- A nonzero multiple of five splits into the two nonzero legs of a
scaled `3, 4, 5` Pythagorean triple. -/
private theorem split_multiple_of_five {z : ℤ} (hz : z ≠ 0) (h : (5 : ℤ) ∣ z) :
    ∃ b c : ℤ, b ≠ 0 ∧ c ≠ 0 ∧ z ^ 2 = b ^ 2 + c ^ 2 := by
  obtain ⟨t, rfl⟩ := h
  have ht : t ≠ 0 := by
    intro ht
    simp [ht] at hz
  refine ⟨3 * t, 4 * t, mul_ne_zero (by decide) ht, mul_ne_zero (by decide) ht, ?_⟩
  ring

theorem five_case {p : ℕ} {x y : ℤ} (hx : Odd x) (hy : Odd y)
    (hxy : 2 * (p : ℤ) = x ^ 2 + y ^ 2) (h5 : p % 5 = 2 ∨ p % 5 = 3) :
    ∃ a b c : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ 2 * (p : ℤ) = a ^ 2 + b ^ 2 + c ^ 2 := by
  have hxy5 : 2 * (p : ZMod 5) = (x : ZMod 5) ^ 2 + (y : ZMod 5) ^ 2 := by
    simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_pow, Int.cast_add]
      using congrArg (fun z : ℤ => (z : ZMod 5)) hxy
  have hres : (x : ZMod 5) ^ 2 + (y : ZMod 5) ^ 2 = 1 ∨
      (x : ZMod 5) ^ 2 + (y : ZMod 5) ^ 2 = 4 := by
    rw [← hxy5]
    rcases h5 with h2 | h3
    · right
      have hp2 : (p : ZMod 5) = ((2 : ℕ) : ZMod 5) :=
        (ZMod.natCast_eq_natCast_iff' p 2 5).2 (by simpa using h2)
      rw [hp2]
      decide
    · left
      have hp3 : (p : ZMod 5) = ((3 : ℕ) : ZMod 5) :=
        (ZMod.natCast_eq_natCast_iff' p 3 5).2 (by simpa using h3)
      rw [hp3]
      decide
  have hx0 : x ≠ 0 := fun h => Int.not_odd_zero (h ▸ hx)
  have hy0 : y ≠ 0 := fun h => Int.not_odd_zero (h ▸ hy)
  rcases square_sum_mod_five (x : ZMod 5) (y : ZMod 5) hres with hd | hd
  · obtain ⟨b, c, hb, hc, hsplit⟩ :=
      split_multiple_of_five hx0 ((ZMod.intCast_zmod_eq_zero_iff_dvd x 5).mp hd)
    exact ⟨y, b, c, hy0, hb, hc, by rw [hxy, hsplit]; ring⟩
  · obtain ⟨b, c, hb, hc, hsplit⟩ :=
      split_multiple_of_five hy0 ((ZMod.intCast_zmod_eq_zero_iff_dvd y 5).mp hd)
    exact ⟨x, b, c, hx0, hb, hc, by rw [hxy, hsplit]; ring⟩

private theorem square_sum_mod_two :
    ∀ u v : ZMod 2, u ^ 2 + v ^ 2 = 1 → u + v = 1 ∧ u - v = 1 := by
  decide +kernel

theorem odd_coordinates {p : ℕ} {u v : ℤ} (h12 : p % 12 = 5)
    (hp : (p : ℤ) = u ^ 2 + v ^ 2) : Odd (u + v) ∧ Odd (u - v) := by
  have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hp2 : (p : ZMod 2) = 1 := ZMod.natCast_eq_one_iff_odd.mpr hpodd
  have hcast : (p : ZMod 2) = (u : ZMod 2) ^ 2 + (v : ZMod 2) ^ 2 := by
    simpa only [Int.cast_natCast, Int.cast_pow, Int.cast_add]
      using congrArg (fun z : ℤ => (z : ZMod 2)) hp
  rw [hp2] at hcast
  obtain ⟨hadd, hsub⟩ := square_sum_mod_two (u : ZMod 2) (v : ZMod 2) hcast.symm
  exact ⟨ZMod.intCast_eq_one_iff_odd.mp (by simpa only [Int.cast_add] using hadd),
    ZMod.intCast_eq_one_iff_odd.mp (by simpa only [Int.cast_sub] using hsub)⟩

end A301858Congruences

namespace A301858Congruences

private theorem ratio_mod_seven : ∀ x y q : ZMod 7,
    (q = 3 ∨ q = 5 ∨ q = 6) →
    2 * q = x ^ 2 + y ^ 2 →
    (x = 3 * y ∨ x = -(3 * y) ∨ y = 3 * x ∨ y = -(3 * x)) := by
  decide +kernel

/-- Write x = 3y + 7t and use the three coordinates y+3t, 3y+6t, and -2t. -/
private theorem rotate_seven {p : ℕ} {x y : ℤ} (hp : p.Prime) (hpbig : 65 < p)
    (hx : Odd x) (hy : Odd y) (hxy : 2 * (p : ℤ) = x ^ 2 + y ^ 2)
    (h : (x : ZMod 7) = 3 * (y : ZMod 7)) :
    ∃ a b c : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
      2 * (p : ℤ) = a ^ 2 + b ^ 2 + c ^ 2 := by
  have hzero : ((x - 3 * y : ℤ) : ZMod 7) = 0 := by
    push_cast
    rw [h, sub_self]
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (x - 3 * y) 7).mp hzero
  have repr : x = 3 * y + 7 * t := by omega
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  have hteven : t % 2 = 0 := by omega
  have htne : t ≠ 0 := by
    intro htzero
    have hdivInt : (5 : ℤ) ∣ (p : ℤ) := by
      refine ⟨y ^ 2, ?_⟩
      rw [repr, htzero] at hxy
      nlinarith
    have hdiv : 5 ∣ p := Int.natCast_dvd_natCast.mp hdivInt
    rcases (Nat.dvd_prime hp).mp hdiv with h | h
    · omega
    · omega
  refine ⟨y + 3 * t, 3 * y + 6 * t, -2 * t, by omega, by omega, by omega, ?_⟩
  calc
    2 * (p : ℤ) = x ^ 2 + y ^ 2 := hxy
    _ = (y + 3 * t) ^ 2 + (3 * y + 6 * t) ^ 2 + (-2 * t) ^ 2 := by
      rw [repr]
      ring

theorem seven_case {p : ℕ} {x y : ℤ} (hp : p.Prime) (hpbig : 65 < p)
    (hx : Odd x) (hy : Odd y) (hxy : 2 * (p : ℤ) = x ^ 2 + y ^ 2)
    (h7 : p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) :
    ∃ a b c : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
      2 * (p : ℤ) = a ^ 2 + b ^ 2 + c ^ 2 := by
  have hcast : 2 * (p : ZMod 7) = (x : ZMod 7) ^ 2 + (y : ZMod 7) ^ 2 := by
    simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_pow, Int.cast_add]
      using congrArg (fun w : ℤ => (w : ZMod 7)) hxy
  have hq : (p : ZMod 7) = 3 ∨ (p : ZMod 7) = 5 ∨ (p : ZMod 7) = 6 := by
    rw [← ZMod.natCast_mod p 7]
    rcases h7 with hh | hh | hh <;> simp [hh]
  rcases ratio_mod_seven (x : ZMod 7) (y : ZMod 7) (p : ZMod 7) hq hcast with h | h | h | h
  · exact rotate_seven hp hpbig hx hy hxy h
  · refine rotate_seven (x := x) (y := -y) hp hpbig hx hy.neg (hxy.trans (by ring)) ?_
    push_cast
    simpa only [mul_neg] using h
  · exact rotate_seven hp hpbig hy hx (hxy.trans (by ring)) h
  · refine rotate_seven (x := y) (y := -x) hp hpbig hy hx.neg (hxy.trans (by ring)) ?_
    push_cast
    simpa only [mul_neg] using h

end A301858Congruences

namespace A301858Congruences

/-- A prime congruent to 17 modulo 24 is congruent to 1 modulo 8, so −2 is a square. -/
theorem sqrt_neg_two_of_mod_seventeen {p : ℕ} (hp : p.Prime) (hbig : 65 < p)
    (h17 : p % 24 = 17) : ∃ r : ZMod p, r ^ 2 = -2 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have h8 : p % 8 = 1 := by
    calc
      p % 8 = (p % 24) % 8 := (Nat.mod_mod_of_dvd p (by decide : 8 ∣ 24)).symm
      _ = 1 := by rw [h17]
  have hs : IsSquare (-2 : ZMod p) :=
    (ZMod.exists_sq_eq_neg_two_iff (p := p) hp2).mpr (Or.inl h8)
  obtain ⟨r, hr⟩ := (isSquare_iff_exists_sq (-2 : ZMod p)).mp hs
  exact ⟨r, hr.symm⟩

end A301858Congruences

namespace A301858Congruences

private theorem difference_sq_le {m : ℕ} (i j : Fin (m + 1)) :
    ((i.val : ℤ) - (j.val : ℤ)) ^ 2 ≤ (m : ℤ) ^ 2 := by
  have hi := i.isLt
  have hj := j.isLt
  have habs : |(i.val : ℤ) - (j.val : ℤ)| ≤ (m : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
  rw [← sq_abs ((i.val : ℤ) - (j.val : ℤ))]
  exact pow_le_pow_left₀ (abs_nonneg _) habs 2

/-- A collision of the residues of `i - r j` gives a nonzero norm below
`3 * p`. A norm of `2 * p` can be divided by two after exchanging coordinates. -/
theorem exists_two_scaled_squares {p : ℕ} (hp : p.Prime) (hbig : 65 < p)
    (hroot : ∃ r : ZMod p, r ^ 2 = -2) : ∃ a b : ℤ, (p : ℤ) = a ^ 2 + 2 * b ^ 2 := by
  letI : NeZero p := ⟨by omega⟩
  obtain ⟨r, hr⟩ := hroot
  let m := Nat.sqrt p
  have hmsq : m ^ 2 < p := by
    apply lt_of_le_of_ne (Nat.sqrt_le' p)
    intro h
    exact (Nat.prime_iff.mp hp).not_isSquare ⟨m, by simpa only [pow_two] using h.symm⟩
  let f (v : Fin (m + 1) × Fin (m + 1)) : ZMod p :=
    (v.1.val : ZMod p) - r * (v.2.val : ZMod p)
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin (m + 1) × Fin (m + 1)) := by
    simpa only [ZMod.card, Fintype.card_prod, Fintype.card_fin, pow_two]
      using Nat.lt_succ_sqrt' p
  obtain ⟨u, v, huv, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let x : ℤ := (u.1.val : ℤ) - (v.1.val : ℤ)
  let y : ℤ := (u.2.val : ℤ) - (v.2.val : ℤ)
  have hdiff : (x : ZMod p) = r * (y : ZMod p) := by
    dsimp only [f] at hf
    dsimp only [x, y]
    simp only [Int.cast_sub, Int.cast_natCast]
    linear_combination hf
  have hmod : ((x ^ 2 + 2 * y ^ 2 : ℤ) : ZMod p) = 0 := by
    simp only [Int.cast_add, Int.cast_pow, Int.cast_mul, Int.cast_ofNat]
    rw [hdiff, mul_pow, hr]
    ring
  have hnorm_pos : 0 < x ^ 2 + 2 * y ^ 2 := by
    by_contra! hnonpos
    have hx : x = 0 := by
      by_contra hne
      nlinarith only [hnonpos, sq_pos_of_ne_zero hne, sq_nonneg y]
    have hy : y = 0 := by
      by_contra hne
      nlinarith only [hnonpos, sq_nonneg x, sq_pos_of_ne_zero hne]
    apply huv
    apply Prod.ext
    · apply Fin.ext
      dsimp only [x] at hx
      exact_mod_cast (sub_eq_zero.mp hx)
    · apply Fin.ext
      dsimp only [y] at hy
      exact_mod_cast (sub_eq_zero.mp hy)
  have hnorm_lt : x ^ 2 + 2 * y ^ 2 < 3 * (p : ℤ) := by
    have hx : x ^ 2 ≤ (m : ℤ) ^ 2 := difference_sq_le u.1 v.1
    have hy : y ^ 2 ≤ (m : ℤ) ^ 2 := difference_sq_le u.2 v.2
    have hm : (m : ℤ) ^ 2 < (p : ℤ) := by exact_mod_cast hmsq
    linarith only [hx, hy, hm]
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hmod
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have hk_pos : 0 < k := by
    by_contra! hnonpos
    have hprod := mul_nonpos_of_nonneg_of_nonpos hp_pos.le hnonpos
    rw [hk] at hnorm_pos
    exact (not_lt_of_ge hprod) hnorm_pos
  have hk_lt : k < 3 := by
    apply (mul_lt_mul_iff_left₀ hp_pos).mp
    calc
      k * (p : ℤ) = (p : ℤ) * k := mul_comm _ _
      _ = x ^ 2 + 2 * y ^ 2 := hk.symm
      _ < 3 * (p : ℤ) := hnorm_lt
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · exact ⟨x, y, by simpa only [mul_one] using hk.symm⟩
  · have htwice : x ^ 2 + 2 * y ^ 2 = 2 * (p : ℤ) := by
      simpa only [mul_comm (p : ℤ) 2] using hk
    have heven : (2 : ℤ) ∣ x ^ 2 := ⟨(p : ℤ) - y ^ 2, by linarith only [htwice]⟩
    obtain ⟨z, hz⟩ := Int.prime_two.dvd_of_dvd_pow heven
    refine ⟨y, z, ?_⟩
    rw [hz] at htwice
    nlinarith only [htwice]

end A301858Congruences

namespace A301858Congruences

/-- A representation of the prime by x squared plus twice y squared
gives three nonzero squares for twice the prime. -/
theorem three_from_scaled_pair {p : ℕ} (hp : p.Prime) (hbig : 65 < p)
    {x y : ℤ} (heq : (p : ℤ) = x ^ 2 + 2 * y ^ 2) :
    ∃ a b c : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
      2 * (p : ℤ) = a ^ 2 + b ^ 2 + c ^ 2 := by
  have hx : x ≠ 0 := by
    intro hzero
    have hdivInt : (2 : ℤ) ∣ (p : ℤ) := ⟨y ^ 2, by simpa [hzero] using heq⟩
    have hdiv : 2 ∣ p := Int.natCast_dvd_natCast.mp hdivInt
    rcases (Nat.dvd_prime hp).mp hdiv with h | h
    · omega
    · omega
  have hy : y ≠ 0 := by
    intro hzero
    have hs : (p : ℤ) = x * x := by simpa [hzero, pow_two] using heq
    have hsNat : p = x.natAbs * x.natAbs := by
      simpa only [Int.natAbs_natCast, Int.natAbs_mul] using congrArg Int.natAbs hs
    have hd : x.natAbs ∣ p := ⟨x.natAbs, hsNat⟩
    rcases (Nat.dvd_prime hp).mp hd with hAbs | hAbs
    · rw [hAbs] at hsNat
      omega
    · rw [hAbs] at hsNat
      have hlt : p < p * p := by
        simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left (show 1 < p by omega) hp.pos
      exact (ne_of_lt hlt) hsNat
  exact ⟨x, x, 2 * y, hx, hx, mul_ne_zero (by decide) hy, by rw [heq]; ring⟩

end A301858Congruences
namespace OMA.R_oeis_a301858_R1_H1_R1

open A301858Congruences

private theorem nonzero_residue {d p : ℕ} (hd : 1 < d) (hsmall : d < p)
    (hp : p.Prime) : p % d ≠ 0 := by
  intro h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with h1 | hp'
  · omega
  · omega

/-- The remaining primes congruent to 5 modulo 24 and 1 modulo 5. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 65 < p → p % 24 = 5 → p % 5 = 1 → (p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) →
    (∃ u v : ℤ, (p : ℤ) = u ^ 2 + v ^ 2) →
      ∃ a b c : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
        2 * (p : ℤ) = a ^ 2 + b ^ 2 + c ^ 2

/-- The remaining primes congruent to 5 modulo 24 and 4 modulo 5. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 65 < p → p % 24 = 5 → p % 5 = 4 → (p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) →
    (∃ u v : ℤ, (p : ℤ) = u ^ 2 + v ^ 2) →
      ∃ a b c : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
        2 * (p : ℤ) = a ^ 2 + b ^ 2 + c ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a301858_R1.H1 := by
  intro h1 h2 p hp hbig h12 hsum
  have h24 : p % 24 = 17 ∨ p % 24 = 5 := by omega
  rcases h24 with h17 | h24
  · obtain ⟨a, b, hab⟩ := exists_two_scaled_squares hp hbig (sqrt_neg_two_of_mod_seventeen hp hbig h17)
    exact three_from_scaled_pair hp hbig hab
  obtain ⟨u, v, huv⟩ := hsum
  obtain ⟨hx, hy⟩ := odd_coordinates h12 huv
  have hxy : 2 * (p : ℤ) = (u + v) ^ 2 + (u - v) ^ 2 := by
    rw [huv]
    ring
  by_cases h5 : p % 5 = 2 ∨ p % 5 = 3
  · exact five_case hx hy hxy h5
  by_cases h7 : p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6
  · exact seven_case hp hbig hx hy hxy h7
  have h5zero : p % 5 ≠ 0 := nonzero_residue (by decide : 1 < 5) (by omega) hp
  have h7zero : p % 7 ≠ 0 := nonzero_residue (by decide : 1 < 7) (by omega) hp
  have hseven : p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4 := by omega
  have hfive : p % 5 = 1 ∨ p % 5 = 4 := by omega
  rcases hfive with hlow | hhigh
  · exact h1 p hp hbig h24 hlow hseven ⟨u, v, huv⟩
  · exact h2 p hp hbig h24 hhigh hseven ⟨u, v, huv⟩

end OMA.R_oeis_a301858_R1_H1_R1
