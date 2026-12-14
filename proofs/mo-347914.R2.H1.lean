import OMAReductions.R_mo_347914_R2

/-!
Credit: @bigdegenenergy (proof of the case m ≤ 2); problem from MathOverflow 347914 (@JeremyDevs).
-/

namespace MO347914Aux

theorem jac_one (a p : ℕ) (ha : a ≠ 0) (hp8 : p ≡ 1 [MOD 8]) (hpa : p ≡ 1 [MOD a]) :
    jacobiSym (a : ℤ) p = 1 := by
  obtain ⟨k, M, hM, rfl⟩ := Nat.exists_eq_two_pow_mul_odd ha
  have hp8' : p % 8 = 1 := hp8
  have hp4 : p % 4 = 1 := by omega
  have hpodd : Odd p := by
    rw [Nat.odd_iff]; omega
  have h2 : jacobiSym 2 p = 1 := by
    rw [jacobiSym.at_two hpodd, ZMod.χ₈_nat_mod_eight, hp8']
    rfl
  have hM1 : jacobiSym (M : ℤ) p = 1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' hM hp4]
    have hpM : p ≡ 1 [MOD M] := hpa.of_dvd (Dvd.intro_left _ rfl)
    have : (p : ℤ) % (M : ℤ) = ((1 : ℕ) : ℤ) % (M : ℤ) := Int.natCast_modEq_iff.mpr hpM
    rw [jacobiSym.mod_left' (a₂ := 1) (by simpa using this), jacobiSym.one_left]
  push_cast
  rw [jacobiSym.mul_left, jacobiSym.pow_left, h2, hM1]
  simp

theorem one_case (q : Fin 1 → ℕ) (h : ∀ i, 2 ≤ q i) :
    ∃ A : Fin 1 → ℤ, (∀ i, A i ≠ 0) ∧
      {p : ℕ | p.Prime ∧ ∀ n : ℕ, ¬ (p : ℤ) ∣ ∑ i, A i * (q i : ℤ) ^ n}.Infinite := by
  refine ⟨fun _ => 1, fun _ => one_ne_zero, ?_⟩
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (a + q 0 + 1)
  refine ⟨p, ⟨hpp, ?_⟩, by omega⟩
  intro n hd
  simp only [Fin.sum_univ_one, one_mul] at hd
  have h1 : p ∣ q 0 ^ n := by exact_mod_cast hd
  have h2 := hpp.dvd_of_dvd_pow h1
  have := Nat.le_of_dvd (by have := h 0; omega) h2
  omega

theorem two_case (q : Fin 2 → ℕ) (h : ∀ i, 2 ≤ q i) :
    ∃ A : Fin 2 → ℤ, (∀ i, A i ≠ 0) ∧
      {p : ℕ | p.Prime ∧ ∀ n : ℕ, ¬ (p : ℤ) ∣ ∑ i, A i * (q i : ℤ) ^ n}.Infinite := by
  have h0 := h 0
  have h1 := h 1
  obtain ⟨N, hN⟩ : ∃ N, N = q 0 * q 1 := ⟨_, rfl⟩
  have hNpos : 1 ≤ N := by rw [hN]; nlinarith
  obtain ⟨ℓ, hℓgt, hℓp⟩ := Nat.exists_infinite_primes (8 * N + 1)
  haveI : Fact ℓ.Prime := ⟨hℓp⟩
  have hℓodd : Odd ℓ := hℓp.odd_of_ne_two (by omega)
  have hcop : Nat.Coprime (8 * N) ℓ := by
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd hℓp]
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod ℓ)
    (by rw [ZMod.ringChar_zmod_n]; omega)
  have hca : ((a.val : ℕ) : ZMod ℓ) = a := ZMod.natCast_zmod_val a
  have hJc : jacobiSym ((a.val : ℕ) : ℤ) ℓ = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff]
    simpa [hca] using ha
  have hcne : ¬ ℓ ∣ a.val := by
    intro hd
    apply ha
    rw [← hca, (ZMod.natCast_eq_zero_iff _ _).2 hd]
    exact ⟨0, by simp⟩
  have hccop : Nat.Coprime a.val ℓ :=
    ((Nat.Prime.coprime_iff_not_dvd hℓp).2 hcne).symm
  obtain ⟨x, hx1, hx2⟩ := Nat.chineseRemainder hcop 1 a.val
  haveI : NeZero (8 * N * ℓ) := ⟨by have := hℓp.pos; positivity⟩
  have hxcop : Nat.Coprime x (8 * N * ℓ) := by
    apply Nat.Coprime.mul_right
    · unfold Nat.Coprime; rw [hx1.gcd_eq]; simp
    · unfold Nat.Coprime; rw [hx2.gcd_eq]; exact hccop
  have hunit : IsUnit (x : ZMod (8 * N * ℓ)) := (ZMod.isUnit_iff_coprime x _).2 hxcop
  have hinf := Nat.infinite_setOfPred_prime_and_eq_mod hunit
  refine ⟨![1, -(ℓ : ℤ)], ?_, ?_⟩
  · intro i
    fin_cases i
    · simp
    · simp [hℓp.ne_zero]
  apply Set.Infinite.mono _ hinf
  rintro p ⟨hp, hpx⟩
  have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).1 hpx
  have hp1 : p ≡ 1 [MOD 8 * N] := (hmod.of_mul_right ℓ).trans hx1
  have hp2 : p ≡ a.val [MOD ℓ] := (hmod.of_mul_left (8 * N)).trans hx2
  haveI : Fact p.Prime := ⟨hp⟩
  have hp8 : p ≡ 1 [MOD 8] := hp1.of_mul_right N
  have hpN' : p ≡ 1 [MOD N] := hp1.of_mul_left 8 |>.of_dvd (dvd_refl _)
  have hp8' : p % 8 = 1 := hp8
  have hp4 : p % 4 = 1 := by omega
  have hpmod : p % (8 * N) = 1 := by
    have : p % (8 * N) = 1 % (8 * N) := hp1
    rw [this]; exact Nat.mod_eq_of_lt (by omega)
  have hpgt : N < p := by
    have hdm := Nat.div_add_mod p (8 * N)
    have hp2' := hp.two_le
    by_contra hcon
    push_neg at hcon
    have hlt : p < 8 * N + 1 := by omega
    rcases Nat.lt_or_ge p (8 * N) with hl | hl
    · rw [Nat.mod_eq_of_lt hl] at hpmod; omega
    · have : p = 8 * N := by omega
      rw [this, Nat.mod_self] at hpmod; omega
  have hq0 : ((q 0 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    have : q 0 ≤ N := by rw [hN]; nlinarith
    omega
  have hq1 : ((q 1 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    have : q 1 ≤ N := by rw [hN]; nlinarith
    omega
  have hNne : (((N : ℕ) : ℤ) : ZMod p) ≠ 0 := by
    rw [hN]; push_cast
    exact mul_ne_zero hq0 hq1
  have hJN : jacobiSym (N : ℤ) p = 1 :=
    jac_one N p (by omega) hp8 hpN'
  have hsq : IsSquare (((N : ℕ) : ℤ) : ZMod p) := by
    rw [← legendreSym.eq_one_iff p hNne, jacobiSym.legendreSym.to_jacobiSym]
    exact hJN
  obtain ⟨t, ht⟩ := hsq
  have hJl : jacobiSym (ℓ : ℤ) p = -1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' hℓodd hp4]
    have : (p : ℤ) % (ℓ : ℤ) = ((a.val : ℕ) : ℤ) % (ℓ : ℤ) := Int.natCast_modEq_iff.mpr hp2
    rw [jacobiSym.mod_left' this, hJc]
  have hnsq : ¬ IsSquare (((ℓ : ℕ) : ℤ) : ZMod p) := by
    rw [← legendreSym.eq_neg_one_iff, jacobiSym.legendreSym.to_jacobiSym]
    exact hJl
  refine ⟨hp, ?_⟩
  intro n hd
  have hz : (((1 * (q 0 : ℤ) ^ n + (-(ℓ : ℤ)) * (q 1 : ℤ) ^ n : ℤ)) : ZMod p) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [Fin.sum_univ_two] using hd
  push_cast at hz
  apply hnsq
  have hq1n : ((q 1 : ℕ) : ZMod p) ^ n ≠ 0 := pow_ne_zero _ hq1
  have hNt : ((q 0 : ℕ) : ZMod p) * (q 1 : ℕ) = t * t := by
    rw [hN] at ht; push_cast at ht; exact ht
  have key : (ℓ : ZMod p) * (((q 1 : ℕ) : ZMod p) ^ n) ^ 2 = (t ^ n) ^ 2 := by
    have e1 : (((q 0 : ℕ) : ZMod p) * (q 1 : ℕ)) ^ n = (t * t) ^ n := by rw [hNt]
    have e2 : ((q 0 : ℕ) : ZMod p) ^ n = ℓ * ((q 1 : ℕ) : ZMod p) ^ n := by
      linear_combination hz
    rw [mul_pow, e2, mul_pow] at e1
    linear_combination e1
  refine ⟨t ^ n / ((q 1 : ℕ) : ZMod p) ^ n, ?_⟩
  push_cast
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hq1n hq1n)]
  linear_combination key

end MO347914Aux

theorem OMA.solution : OMA.R_mo_347914_R2.H1 := by
  intro m hm hm2 q _ h2q
  obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
  · exact MO347914Aux.one_case q h2q
  · exact MO347914Aux.two_case q h2q
