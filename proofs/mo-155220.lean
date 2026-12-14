import OMAStatements.S_mo_155220
import Mathlib

lemma key (n p A B : ℕ) (hp : p.Prime) (hn : 2 ≤ n) (hpn : n < p) (hA : A ≠ 0)
    (h : B ^ 2 * n = A ^ 2 * (p * (p + n - 1))) : False := by
  have := Fact.mk hp
  have hq1 : p + n - 1 ≠ 0 := by omega
  have hB : B ≠ 0 := by
    rintro rfl
    simp at h
    rcases h with h | h | h
    · exact hA h
    · exact hp.ne_zero h
    · omega
  have hnd : ¬ p ∣ n := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
  have hqd : ¬ p ∣ p + n - 1 := by
    intro hd
    have h2 : p ∣ (p + n - 1) - p := Nat.dvd_sub hd dvd_rfl
    have h3 : p + n - 1 - p = n - 1 := by omega
    rw [h3] at h2
    have := Nat.le_of_dvd (by omega) h2; omega
  have := congrArg (padicValNat p) h
  rw [padicValNat.mul (pow_ne_zero 2 hB) (by omega), padicValNat.mul (pow_ne_zero 2 hA)
    (Nat.mul_ne_zero hp.ne_zero hq1), padicValNat.mul hp.ne_zero hq1,
    padicValNat.pow, padicValNat.pow, padicValNat.self hp.one_lt,
    padicValNat.eq_zero_of_not_dvd hnd, padicValNat.eq_zero_of_not_dvd hqd] at this
  omega

lemma getint (T s : ℝ) (h : Complex.exp (Complex.I * (T : ℂ) * (s : ℂ)) = 1) :
    ∃ m : ℤ, T * s = 2 * Real.pi * m := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨m, ?_⟩
  have h2 := congrArg Complex.im hm
  simp at h2
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_155220.main := by
  intro n hn
  refine ⟨?_, ?_⟩
  · rintro ⟨T, hT, hall⟩
    obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (n + 1)
    obtain ⟨a, ha⟩ := getint _ _ (hall 1)
    obtain ⟨b, hb⟩ := getint _ _ (hall p)
    have hn1 : ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + n - 1) = n := by push_cast; ring
    rw [hn1] at ha
    have hq : (p : ℝ) * ((p : ℝ) + n - 1) = ((p * (p + n - 1) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
    rw [hq] at hb
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hsn := Real.sq_sqrt hnpos.le
    have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (p * (p + n - 1)))
    have hpi := Real.pi_pos
    have ha0 : a ≠ 0 := by
      rintro rfl
      have : 0 < T * Real.sqrt n := mul_pos hT (Real.sqrt_pos.mpr hnpos)
      rw [Int.cast_zero, mul_zero] at ha; linarith
    have e1 : (T * Real.sqrt n) ^ 2 = (2 * Real.pi * a) ^ 2 := by rw [ha]
    have e2 : (T * Real.sqrt ((p * (p + n - 1) : ℕ) : ℝ)) ^ 2 = (2 * Real.pi * b) ^ 2 := by rw [hb]
    rw [mul_pow, hsn] at e1
    rw [mul_pow, hsq] at e2
    have e3 : ((b ^ 2 * n : ℤ) : ℝ) = ((a ^ 2 * (p * (p + n - 1) : ℕ) : ℤ) : ℝ) := by
      push_cast
      have : (2 * Real.pi) ^ 2 ≠ 0 := by positivity
      apply mul_left_cancel₀ this
      push_cast at e1 e2
      linear_combination ((p : ℝ) * ((p + n - 1 : ℕ) : ℝ)) * e1 - (n : ℝ) * e2
    have e4 : b ^ 2 * (n : ℤ) = a ^ 2 * ((p * (p + n - 1) : ℕ) : ℤ) := by exact_mod_cast e3
    have e5 : b.natAbs ^ 2 * n = a.natAbs ^ 2 * (p * (p + n - 1)) := by
      have := congrArg Int.natAbs e4
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    exact key n p a.natAbs b.natAbs hp hn (by omega) (Int.natAbs_ne_zero.mpr ha0) e5
  · intro k
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hs : Real.sqrt ((k : ℝ) * ((k : ℝ) + n - 1) + (((n : ℝ) - 1) / 2) ^ 2) = k + ((n : ℝ) - 1) / 2 := by
      rw [show (k : ℝ) * ((k : ℝ) + n - 1) + (((n : ℝ) - 1) / 2) ^ 2 = (k + ((n : ℝ) - 1) / 2) ^ 2 by ring]
      exact Real.sqrt_sq (by positivity)
    rw [hs]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have : 2 * Real.pi * Complex.I * (((k : ℝ) + ((((m + 1 : ℕ) : ℝ)) - 1) / 2 : ℝ) : ℂ) =
        (k : ℂ) * (2 * Real.pi * Complex.I) + (m : ℂ) * (Real.pi * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul, Complex.exp_nat_mul]
    rw [Complex.exp_pi_mul_I]
