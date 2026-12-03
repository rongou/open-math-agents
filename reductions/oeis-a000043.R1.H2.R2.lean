import OMAReductions.R_oeis_a000043_R1

namespace OMA.R_oeis_a000043_R1_H2_R2

/- This binomial identity is also used in the merged forward implication. -/
lemma binomial_even (k : ℤ) (j : ℕ) :
    ∃ t : ℤ, (k - 1) ^ (2 * j) = 1 - 2 * k * j + t * k ^ 2 := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨1 + 4 * j - 2 * k * j + t * (k - 1) ^ 2, ?_⟩
    have h2 : 2 * (j + 1) = 2 * j + 2 := by ring
    rw [h2, pow_add, ht]
    push_cast
    ring

lemma modEq_square_iff (k e : ℕ) (hk : 1 ≤ k) (he : Even e) :
    (k - 1) ^ e ≡ 1 [MOD k ^ 2] ↔ k ∣ e := by
  obtain ⟨j, hj⟩ := he
  have heq : e = 2 * j := by omega
  rw [heq]
  obtain ⟨t, ht⟩ := binomial_even (k : ℤ) j
  have hk0 : (k : ℤ) ≠ 0 := by omega
  rw [← Int.natCast_modEq_iff]
  push_cast [Nat.cast_sub hk]
  rw [ht, Int.modEq_iff_dvd]
  have hsub : 1 - (1 - 2 * (k : ℤ) * j + t * (k : ℤ) ^ 2) =
      (k : ℤ) * (↑(2*j : ℕ) - t * k) := by push_cast; ring
  rw [hsub, pow_two]
  constructor
  · rintro ⟨r, hr⟩
    have hcancel : ↑(2*j : ℕ) - t * (k : ℤ) = k * r := by
      apply mul_left_cancel₀ hk0
      simpa [mul_assoc] using hr
    exact Int.natCast_dvd_natCast.mp ⟨r + t, by linear_combination hcancel⟩
  · intro hd
    obtain ⟨r, hr⟩ := Int.natCast_dvd_natCast.mpr hd
    exact ⟨r-t, by linear_combination (k : ℤ) * hr⟩

lemma exponent_even {k : ℕ} (hk : 1 < k) : Even (2 ^ k - 2) := by
  obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
  refine ⟨2 ^ c - 1, ?_⟩
  rw [pow_succ]
  have h := Nat.one_le_two_pow (n := c)
  omega

lemma main_filter {k : ℕ} (hk : 1 < k) :
    ((k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD (2 ^ k - 1) * k ^ 2]) ↔
      k ∣ 2 ^ k - 2 ∧ ((k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD 2 ^ k - 1]) := by
  constructor
  · intro h
    exact ⟨(modEq_square_iff k _ (by omega) (exponent_even hk)).mp (Nat.ModEq.of_mul_left _ h),
      Nat.ModEq.of_mul_right _ h⟩
  · rintro ⟨hkdiv,hM⟩
    have hpos : 2 ≤ 2^k := by simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ k))
    have hcop : Nat.Coprime (2 ^ k - 1) (k ^ 2) := by
      apply Nat.Coprime.pow_right
      have hleft := Nat.gcd_dvd_left (2^k-1) k
      have hright := (Nat.gcd_dvd_right (2^k-1) k).trans hkdiv
      have hd := Nat.dvd_sub hleft hright
      rwa [show 2^k-1-(2^k-2) = 1 by omega, Nat.dvd_one] at hd
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
      ⟨hM, (modEq_square_iff k _ (by omega) (exponent_even hk)).mpr hkdiv⟩

lemma repeated_prime_filter {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 1 < k) (hd : p^2 ∣ k) (hkdiv : k ∣ 2^k-2) :
    2^(p-1) ≡ 1 [MOD p^2] := by
  have h2 : Nat.Coprime 2 (p^2) := by
    apply Nat.Coprime.pow_right
    exact (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2)
  have hptwo : 2 ≤ 2^k := by simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ k))
  have hdiv : p^2 ∣ 2^k - 2 := hd.trans hkdiv
  have he : (2 ^ k : ℕ) ≡ 2 [MOD p^2] := ((Nat.modEq_iff_dvd' hptwo).mpr hdiv).symm
  have he' : (2 : ZMod (p^2)) ^ k = 2 := by
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
  have hu : IsUnit (2 : ZMod (p^2)) := (ZMod.isUnit_iff_coprime 2 _).2 h2
  have hpow : (2 : ZMod (p^2)) ^ (k-1) = 1 := by
    apply hu.mul_left_cancel
    rw [mul_one, ← pow_succ']
    rwa [show k-1+1 = k by omega]
  have ho1 := orderOf_dvd_iff_pow_eq_one.mpr hpow
  have ht : (2 : ZMod (p^2)) ^ (p * (p-1)) = 1 := by
    have ht := Nat.ModEq.pow_totient h2
    rw [Nat.totient_prime_pow_succ hp 1, pow_one] at ht
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr ht
  have ho2 := orderOf_dvd_iff_pow_eq_one.mpr ht
  have hpnd : ¬ p ∣ k-1 := by
    intro hh
    have hpk := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hd
    have hd1 := Nat.dvd_sub hpk hh
    rw [show k-(k-1)=1 by omega, Nat.dvd_one] at hd1
    exact hp.ne_one hd1
  have hcop : Nat.Coprime p (orderOf (2 : ZMod (p^2))) :=
    (hp.coprime_iff_not_dvd).mpr (fun h => hpnd (h.trans ho1))
  have hfinal := orderOf_dvd_iff_pow_eq_one.mp (hcop.symm.dvd_of_dvd_mul_left ho2)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  exact_mod_cast hfinal

-- Even candidate exponents are confined to a single class modulo 12.
lemma even_candidate_filter {k : ℕ} (hk : 1 < k) (he : Even k)
    (hkdiv : k ∣ 2^k - 2)
    (hM : (k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD 2 ^ k - 1]) :
    k % 12 = 2 := by
  have h4 : 4 ≤ 2^k := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ k))
  have hk4 : ¬ 4 ∣ k := by
    intro hh
    have hp : 4 ∣ 2^k := by
      change 2^2 ∣ 2^k
      exact pow_dvd_pow 2 (by omega)
    have hm : 4 ∣ 2^k - 2 := hh.trans hkdiv
    have hd := Nat.dvd_sub hp hm
    rw [show 2^k - (2^k-2) = 2 by omega] at hd
    norm_num at hd
  have hk23 : (2^k : ℕ) ≡ 1 [MOD 3] := by
    obtain ⟨r, hr⟩ := he
    have hr' : k = 2*r := by omega
    rw [hr', pow_mul]
    simpa using (show (2^2 : ℕ) ≡ 1 [MOD 3] by decide).pow r
  have hk30 : k % 3 ≠ 0 := by
    intro h
    have hd : 3 ∣ k := Nat.dvd_iff_mod_eq_zero.mpr h
    have hm : (2^k : ℕ) ≡ 2 [MOD 3] :=
      ((Nat.modEq_iff_dvd' (by omega : 2 ≤ 2^k)).mpr (hd.trans hkdiv)).symm
    have hf := hm.symm.trans hk23
    norm_num [Nat.ModEq] at hf
  have hk31 : k % 3 ≠ 1 := by
    intro h
    have hd : 3 ∣ k - 1 := by omega
    have hp : 3 ∣ 2^k-1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 2^k)).mp hk23.symm
    have hm := hM.of_dvd hp
    have hpow : (k - 1) ^ (2 ^ k - 2) ≡ 0 [MOD 3] := by
      have hz := (Nat.modEq_zero_iff_dvd.mpr hd).pow (2^k-2)
      simpa [zero_pow (by omega : 2^k - 2 ≠ 0)] using hz
    have hf := hpow.symm.trans hm
    norm_num [Nat.ModEq] at hf
  obtain ⟨r, hr⟩ := he
  rw [Nat.dvd_iff_mod_eq_zero] at hk4
  omega

lemma power_two_base_forces_fermat {k : ℕ} (hk : 1 < k)
    (hd : k ∣ 2^k - 2) (hpow : ∃ t : ℕ, k-1 = 2^t) :
    k = 2 ∨ ∃ m : ℕ, k = 2^(2^m)+1 := by
  obtain ⟨t, ht⟩ := hpow
  have hk' : k = 2^t + 1 := by omega
  rcases eq_or_ne t 0 with rfl | htn
  · left
    simpa using hk'
  have htpos : 0 < t := Nat.pos_of_ne_zero htn
  have hk_odd : Odd k := by
    have he : Even (2 ^ t) := even_iff_two_dvd.mpr (by
      change 2 ^ 1 ∣ 2 ^ t
      exact pow_dvd_pow _ htpos)
    obtain ⟨r, hr⟩ := he
    exact ⟨r, by omega⟩
  have hd' : k ∣ 2 ^ (2^t) - 1 := by
    have hf : 2 ^ k - 2 = 2 * (2 ^ (2^t) - 1) := by
      rw [hk', pow_succ]
      have := Nat.one_le_two_pow (n := 2^t)
      omega
    rw [hf] at hd
    exact hk_odd.coprime_two_right.dvd_of_dvd_mul_left hd
  have hsq : k ∣ 2^(2*t)-1 := by
    have hpos : 1 ≤ 2^t := Nat.one_le_two_pow
    have h : 2^(2*t)-1 = (2^t+1)*(2^t-1) := by
      obtain ⟨u, hu⟩ : ∃ u, 2^t = u + 1 := ⟨2^t - 1, by omega⟩
      rw [mul_comm 2 t, pow_mul, hu]
      simp only [Nat.add_sub_cancel]
      have hcalc : (u+1)^2 = (u+1+1)*u + 1 := by ring
      omega
    rw [h, ← hk']
    exact dvd_mul_right _ _
  have hg := Nat.dvd_gcd hsq hd'
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at hg
  let g := Nat.gcd (2 * t) (2 ^ t)
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hgt : t < g := by
    by_contra! hle
    have he := Nat.pow_le_pow_right (by decide : 0 < 2) hle
    have hz : 0 < 2^g - 1 := by
      have : 2^1 ≤ 2^g := Nat.pow_le_pow_right (by decide : 0 < 2) hgpos
      norm_num at this
      omega
    have hN : k ≤ 2^g - 1 := Nat.le_of_dvd hz hg
    omega
  have hg_eq : g = 2*t := by
    have hg_dvd : g ∣ 2*t := Nat.gcd_dvd_left _ _
    obtain ⟨a, ha⟩ := hg_dvd
    have ha1 : a = 1 := by
      by_contra h
      have ha0 : a ≠ 0 := by
        intro haz
        rw [haz, mul_zero] at ha
        omega
      have ha2 : 2 ≤ a := by omega
      have hmul := Nat.mul_le_mul_left g ha2
      omega
    simpa [ha1] using ha.symm
  have hdvd : (2*t) ∣ 2^t := by
    rw [← hg_eq]
    exact Nat.gcd_dvd_right _ _
  have htdvd : t ∣ 2^t := (dvd_mul_left t 2).trans hdvd
  obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp htdvd
  exact Or.inr ⟨m, by rw [hk', hm]⟩


/-- Composite exponents for which all the necessary arithmetic tests pass. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 < k → ¬ k.Prime → k ∣ 2^k - 2 →
    (Odd k ∨ k % 12 = 2) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p^2 ∣ k → 2^(p-1) ≡ 1 [MOD p^2]) →
    (¬ ∃ t : ℕ, k-1 = 2^t) →
    ¬ ((k-1) ^ (2^k - 2) ≡ 1 [MOD 2^k - 1])

/-- Prime exponents whose base has a nontrivial odd part. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → (¬ ∃ t : ℕ, p-1 = 2^t) →
    (p-1) ^ (2^p - 2) ≡ 1 [MOD 2^p - 1] → (2^p-1).Prime

lemma prime_passes_base_two {p : ℕ} (hp : p.Prime) : p ∣ 2^p-2 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hpw := ZMod.pow_card (2 : ZMod p)
  have he : (2^p : ℕ) ≡ 2 [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    exact_mod_cast hpw
  have hle : 2 ≤ 2^p := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hp.pos)
  exact (Nat.modEq_iff_dvd' hle).mp he.symm

theorem main : H1 → H2 → OMA.R_oeis_a000043_R1.H2 := by
  intro h1 h2
  have hp {p : ℕ} (hprime : p.Prime)
      (hM : (p - 1) ^ (2 ^ p - 2) ≡ 1 [MOD 2 ^ p - 1]) :
      (2 ^ p - 1).Prime ∨ ∃ m : ℕ, p = 2 ^ (2 ^ m) + 1 := by
    by_cases hb : ∃ t : ℕ, p-1 = 2^t
    · rcases power_two_base_forces_fermat hprime.one_lt (prime_passes_base_two hprime) hb with
        rfl | hf
      · left
        decide
      · exact Or.inr hf
    · exact Or.inl (h2 p hprime hb hM)
  refine ⟨?_, fun p hprime => hp hprime⟩
  intro k hk h
  obtain ⟨hd,hM⟩ := (main_filter hk).mp h
  by_cases hprime : k.Prime
  · exact hp hprime hM
  · by_cases he : ∃ t : ℕ, k-1 = 2^t
    · rcases power_two_base_forces_fermat hk hd he with rfl | hf
      · exact (hprime Nat.prime_two).elim
      · exact Or.inr hf
    · have hm : Odd k ∨ k % 12 = 2 := by
        rcases Nat.even_or_odd k with heven | hodd
        · exact Or.inr (even_candidate_filter hk heven hd hM)
        · exact Or.inl hodd
      exact (h1 k hk hprime hd hm
        (fun p hp hp2 hpdiv => repeated_prime_filter hp hp2 hk hpdiv hd) he hM).elim

end OMA.R_oeis_a000043_R1_H2_R2
