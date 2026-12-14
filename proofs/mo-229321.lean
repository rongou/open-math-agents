import OMAStatements.S_mo_229321

open OMA.S_mo_229321

namespace MO229321

theorem sum_pow_pos (p : ℕ) [Fact p.Prime] (i : ℕ) (hi : 0 < i) :
    (∑ x : ZMod p, x ^ i) = if (p - 1) ∣ i then -1 else 0 := by
  classical
  have h1 := FiniteField.sum_pow_units (ZMod p) i
  rw [ZMod.card] at h1
  have h0 : ((0 : ZMod p)) ^ i = 0 := zero_pow hi.ne'
  refine (((Finset.sum_erase (Finset.univ : Finset (ZMod p)) (f := fun x => x ^ i) h0).symm).trans
    ?_).trans h1
  refine Finset.sum_bij (fun x hx => Units.mk0 x (Finset.ne_of_mem_erase hx)) ?_ ?_ ?_ ?_
  · intro x _; simp
  · intro x _ y _ hxy; simpa using hxy
  · intro u _
    exact ⟨(u : ZMod p), Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩, by simp⟩
  · intro x _; simp

theorem card_eq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (Nat.card {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 - xy.1} : ℤ)
      = ∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 - x) + 1) := by
  classical
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  push_cast
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [← quadraticChar_card_sqrts hF]
  have hfe : (Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 - x)
      = {y : ZMod p | y ^ 2 = x ^ 3 - x}.toFinset := by
    ext y; simp
  rw [Finset.sum_boole, hfe]

theorem a_cast (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((a p : ℤ) : ZMod p) = -∑ x : ZMod p, (x ^ 3 - x) ^ (p / 2) := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  unfold a
  rw [Int.cast_sub, card_eq p hp2]
  push_cast
  simp only [Finset.sum_add_distrib]
  simp only [quadraticChar_eq_pow_of_char_ne_two' hF, ZMod.card]
  simp

theorem choose_ne (p : ℕ) [Fact p.Prime] (m : ℕ) (hm : 2 * m < p) :
    ((Nat.choose (2 * m) m : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hd
  have hf := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
  have h2 : p ∣ (2 * m).factorial := by
    have : 2 * m - m = m := by omega
    rw [this] at hf
    rw [← hf]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right hd _) _
  have := (Nat.Prime.dvd_factorial (Fact.out : p.Prime)).mp h2
  omega

theorem sum_formula (p : ℕ) [Fact p.Prime] (m : ℕ) (hm : 0 < m) (hp : p = 4 * m + 1) :
    ∑ x : ZMod p, (x ^ 3 - x) ^ (2 * m)
      = -((-1 : ZMod p) ^ m * (Nat.choose (2 * m) m : ZMod p)) := by
  have hfac : ∀ x : ZMod p, (x ^ 3 - x) ^ (2 * m)
      = ∑ j ∈ Finset.range (2 * m + 1),
        ((-1 : ZMod p) ^ (2 * m - j) * (Nat.choose (2 * m) j : ZMod p)) * x ^ (2 * m + 2 * j) := by
    intro x
    have : x ^ 3 - x = x * (x ^ 2 + (-1)) := by ring
    rw [this, mul_pow, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [pow_add, pow_mul]
    ring
  simp only [hfac]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_eq_single m]
  · rw [sum_pow_pos p (2 * m + 2 * m) (by omega)]
    have : p - 1 ∣ 2 * m + 2 * m := by
      rw [hp]; exact ⟨1, by omega⟩
    rw [if_pos this]
    have : 2 * m - m = m := by omega
    rw [this]
    ring
  · intro j hj hjm
    rw [sum_pow_pos p (2 * m + 2 * j) (by omega)]
    have hj' := Finset.mem_range.mp hj
    have : ¬ (p - 1 ∣ 2 * m + 2 * j) := by
      rintro ⟨c, hc⟩
      have hp1 : p - 1 = 4 * m := by omega
      rw [hp1] at hc
      rcases c with _ | _ | c
      · omega
      · apply hjm; omega
      · nlinarith
    rw [if_neg this]
    ring
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

theorem a_ne (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1) : ¬ ((p : ℤ) ∣ a p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨m, hm⟩ : ∃ m, p = 4 * m + 1 := ⟨p / 4, by omega⟩
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; norm_num at hm; exact absurd hm (by simp [hp.one_lt.ne'])
    · exact h
  intro hd
  have h0 : ((a p : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (a p) p).mpr hd
  rw [a_cast p hp2] at h0
  have hh : p / 2 = 2 * m := by omega
  rw [hh, sum_formula p m hm0 hm] at h0
  have h1 : (-1 : ZMod p) ^ m * (Nat.choose (2 * m) m : ZMod p) = 0 := by
    simpa using h0
  rcases mul_eq_zero.mp h1 with h | h
  · have : ((-1 : ZMod p) ^ m) ≠ 0 := pow_ne_zero _ (by simp)
    exact this h
  · exact choose_ne p m (by omega) h

theorem key (p : ℕ) (hp : p.Prime) (z : ℂ)
    (hz : z ^ 2 - (a p : ℂ) * z + (p : ℂ) = 0) :
    ((z / (Real.sqrt p : ℂ)) + (z / (Real.sqrt p : ℂ))⁻¹) ^ 2 = (((a p) ^ 2 : ℤ) : ℂ) / (p : ℂ) := by
  have hs : (Real.sqrt p : ℂ) ^ 2 = (p : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
    simp
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hs0 : (Real.sqrt p : ℂ) ≠ 0 := by
    intro h; rw [h] at hs; simp at hs; exact hp0 hs.symm
  have hz0 : z ≠ 0 := by
    rintro rfl; simp at hz; exact hp.ne_zero hz
  have hu : (z / (Real.sqrt p : ℂ)) + (z / (Real.sqrt p : ℂ))⁻¹ = (a p : ℂ) / (Real.sqrt p : ℂ) := by
    field_simp
    rw [hs]
    linear_combination hz
  rw [hu, div_pow, hs]
  push_cast
  rfl

theorem not_root (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1) (n : ℕ) (hn : 0 < n) (z : ℂ)
    (hz : z ^ 2 - (a p : ℂ) * z + (p : ℂ) = 0) : (z / (Real.sqrt p : ℂ)) ^ n ≠ 1 := by
  intro h1
  set ζ : ℂ := z / (Real.sqrt p : ℂ) with hζ
  have hint : ∀ w : ℂ, w ^ n = 1 → IsIntegral ℤ w := by
    intro w hw
    refine ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 hn.ne', ?_⟩
    simp [hw]
  have hi1 : IsIntegral ℤ ζ := hint ζ h1
  have hi2 : IsIntegral ℤ ζ⁻¹ := hint _ (by rw [inv_pow, h1, inv_one])
  have hi3 : IsIntegral ℤ ((ζ + ζ⁻¹) ^ 2) := (hi1.add hi2).pow 2
  have hk := key p hp z hz
  rw [← hζ] at hk
  have hq : ∃ q : ℚ, (ζ + ζ⁻¹) ^ 2 = (q : ℂ) := by
    refine ⟨((a p) ^ 2 : ℤ) / (p : ℚ), ?_⟩
    rw [hk]; push_cast; rfl
  obtain ⟨k, hk2⟩ := (IsIntegral.exists_int_iff_exists_rat hi3).mp hq
  rw [hk] at hk2
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hk3 : (((a p) ^ 2 : ℤ) : ℂ) = (k : ℂ) * (p : ℂ) := by
    rw [← hk2]; field_simp
  have hk4 : (a p) ^ 2 = k * (p : ℤ) := by exact_mod_cast hk3
  have hd : (p : ℤ) ∣ (a p) ^ 2 := ⟨k, by rw [hk4]; ring⟩
  exact a_ne p hp hp4 (Int.Prime.dvd_pow' hp hd)

end MO229321

open MO229321 in
theorem OMA.solution : type_of% @OMA.S_mo_229321.main := by
  refine ⟨fun p hp hp4 n hn z hz => not_root p hp hp4 n hn z hz, ?_⟩
  set P : Set ℕ := {p : ℕ | p.Prime ∧ p % 4 = 1} with hP
  have hPinf : P.Infinite := by
    refine (Nat.infinite_setOfPred_prime_modEq_one (k := 4) (by norm_num)).mono ?_
    intro p hp
    exact ⟨hp.1, hp.2⟩
  let f : ℕ → ℂ := fun p => (((a p) ^ 2 : ℤ) : ℂ) / (p : ℂ)
  have hinj : Set.InjOn f P := by
    intro p hp q hq hpq
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.1.ne_zero
    have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.1.ne_zero
    simp only [f] at hpq
    rw [div_eq_div_iff hp0 hq0] at hpq
    have h1 : (a p) ^ 2 * (q : ℤ) = (a q) ^ 2 * (p : ℤ) := by exact_mod_cast hpq
    have hd : (p : ℤ) ∣ (a p) ^ 2 * (q : ℤ) := ⟨(a q) ^ 2, by rw [h1]; ring⟩
    rcases (Int.Prime.dvd_mul' hp.1 hd) with h | h
    · exact absurd (Int.Prime.dvd_pow' hp.1 h) (a_ne p hp.1 hp.2)
    · have : p ∣ q := by exact_mod_cast h
      exact (Nat.prime_dvd_prime_iff_eq hp.1 hq.1).mp this
  have himg : (f '' P).Infinite := hPinf.image hinj
  let g : ℂ → ℂ := fun w => (w + w⁻¹) ^ 2
  refine Set.Infinite.of_image g (himg.mono ?_)
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z ^ 2 - (a p : ℂ) * z + (p : ℂ) = 0 := by
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (((a p : ℂ)) ^ 2 - 4 * (p : ℂ))
    refine ⟨((a p : ℂ) + s) / 2, ?_⟩
    linear_combination (1 / 4 : ℂ) * hs.symm
  refine ⟨z / (Real.sqrt p : ℂ), ⟨p, hp.1, hp.2, z, hz, rfl⟩, ?_⟩
  simp only [g, f]
  exact key p hp.1 z hz
