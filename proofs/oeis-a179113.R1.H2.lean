import OMAReductions.R_oeis_a179113_R1

/-!
Hensel lifting of `2^A ≡ -C` from `p^v` (with `v` the Fermat quotient valuation) to every power
of `p`. Lifting the exponent gives `g = 2^((p-1)p^k)` with `p^(v+k)` exactly dividing `g - 1`;
multiplying `2^A` by a suitable power `g^j` fixes the next `p`-adic digit.
-/

namespace OMA.P_a179113R1H2F1i

/-- The exact valuation of `2^((p-1)p^k) - 1` (lifting the exponent). -/
theorem val_g (p : ℕ) [hp : Fact p.Prime] (hp2 : 2 < p) (k : ℕ) :
    padicValNat p (2 ^ ((p - 1) * p ^ k) - 1) = padicValNat p (2 ^ (p - 1) - 1) + k := by
  have hodd : Odd p := hp.out.odd_of_ne_two (by omega)
  have hlt : 1 < 2 ^ (p - 1) := Nat.one_lt_two_pow (by omega)
  have hdvd : p ∣ 2 ^ (p - 1) - 1 := by
    have h := Nat.ModEq.pow_totient (Nat.coprime_comm.mp ((Nat.coprime_primes hp.out
      Nat.prime_two).mpr (by omega)))
    rw [Nat.totient_prime hp.out] at h
    exact (Nat.modEq_iff_dvd' (by omega)).mp h.symm
  have hnd : ¬ p ∣ 2 ^ (p - 1) := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (hp.out.dvd_of_dvd_pow h)
    omega
  have := padicValNat.pow_sub_pow (x := 2 ^ (p - 1)) (y := 1) hodd hlt (by simpa using hdvd) hnd
    (n := p ^ k) (by positivity)
  rw [one_pow, ← pow_mul, padicValNat.prime_pow] at this
  exact this

theorem one_le_v (p : ℕ) [hp : Fact p.Prime] (hp2 : 2 < p) :
    1 ≤ padicValNat p (2 ^ (p - 1) - 1) := by
  have hlt : 1 < 2 ^ (p - 1) := Nat.one_lt_two_pow (by omega)
  have hdvd : p ∣ 2 ^ (p - 1) - 1 := by
    have h := Nat.ModEq.pow_totient (Nat.coprime_comm.mp ((Nat.coprime_primes hp.out
      Nat.prime_two).mpr (by omega)))
    rw [Nat.totient_prime hp.out] at h
    exact (Nat.modEq_iff_dvd' (by omega)).mp h.symm
  exact one_le_padicValNat_of_dvd (by omega) hdvd

/-- Binomial step: `(1 + q s)^j ≡ 1 + j q s` modulo `q^2`. -/
theorem binom (q s : ℤ) (j : ℕ) : q ^ 2 ∣ (1 + q * s) ^ j - 1 - j * q * s := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨(1 + q * s) * t + j * s ^ 2, ?_⟩
    have e : (1 + q * s) ^ (j + 1) - 1 - ((j + 1 : ℕ) : ℤ) * q * s =
        (1 + q * s) * ((1 + q * s) ^ j - 1 - j * q * s) + j * q ^ 2 * s ^ 2 := by
      push_cast; ring
    rw [e, ht]; ring

/-- One lifting step from `p^e` to `p^(e+1)`, for `e` at least the Fermat quotient valuation. -/
theorem lift (p : ℕ) [hp : Fact p.Prime] (hp2 : 2 < p) (C k A : ℕ)
    (hA : p ^ (padicValNat p (2 ^ (p - 1) - 1) + k) ∣ 2 ^ A + C) :
    ∃ A' : ℕ, p ^ (padicValNat p (2 ^ (p - 1) - 1) + k + 1) ∣ 2 ^ A' + C := by
  have hv1 : 1 ≤ padicValNat p (2 ^ (p - 1) - 1) := one_le_v p hp2
  obtain ⟨e, he⟩ : ∃ e, e = padicValNat p (2 ^ (p - 1) - 1) + k := ⟨_, rfl⟩
  rw [← he] at hA ⊢
  have he1 : 1 ≤ e := by omega
  have hg1 : 1 ≤ 2 ^ ((p - 1) * p ^ k) := Nat.one_le_two_pow
  have hgv : padicValNat p (2 ^ ((p - 1) * p ^ k) - 1) = e := by rw [val_g p hp2 k, he]
  have hg0 : 2 ^ ((p - 1) * p ^ k) - 1 ≠ 0 := by
    intro h0; rw [h0, padicValNat.zero] at hgv; omega
  obtain ⟨s, hs⟩ : p ^ e ∣ 2 ^ ((p - 1) * p ^ k) - 1 := by
    have := pow_padicValNat_dvd (p := p) (n := 2 ^ ((p - 1) * p ^ k) - 1)
    rwa [hgv] at this
  have hsn : ¬ p ∣ s := by
    rintro ⟨u, rfl⟩
    have := pow_succ_padicValNat_not_dvd (p := p) hg0
    rw [hgv] at this
    exact this ⟨u, by rw [hs]; ring⟩
  obtain ⟨t0, ht0⟩ := hA
  have h2 : ¬ p ∣ 2 ^ A := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (hp.out.dvd_of_dvd_pow h)
    omega
  have hu : ((2 ^ A * s : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    rcases (Nat.Prime.dvd_mul hp.out).mp h with h | h
    · exact h2 h
    · exact hsn h
  obtain ⟨j, hj⟩ : ∃ j : ℕ, ((j : ℕ) : ZMod p) =
      (-(t0 : ZMod p)) * ((2 ^ A * s : ℕ) : ZMod p)⁻¹ := ⟨_, ZMod.natCast_zmod_val _⟩
  have hjz : ((t0 + 2 ^ A * j * s : ℕ) : ZMod p) = 0 := by
    have e2 : ((t0 + 2 ^ A * j * s : ℕ) : ZMod p) =
        (t0 : ZMod p) + ((2 ^ A * s : ℕ) : ZMod p) * (j : ZMod p) := by
      push_cast; ring
    rw [e2, hj, mul_comm (-(t0 : ZMod p)), ← mul_assoc, mul_inv_cancel₀ hu]
    ring
  rw [ZMod.natCast_eq_zero_iff] at hjz
  obtain ⟨w, hw⟩ := hjz
  refine ⟨A + j * ((p - 1) * p ^ k), ?_⟩
  rw [← Int.natCast_dvd_natCast]
  have hgz : ((2 ^ ((p - 1) * p ^ k) : ℕ) : ℤ) = 1 + (p : ℤ) ^ e * s := by
    have : 2 ^ ((p - 1) * p ^ k) = 1 + p ^ e * s := by
      generalize p ^ e * s = q at hs ⊢
      generalize 2 ^ ((p - 1) * p ^ k) = q' at hs hg1 ⊢
      omega
    rw [this]; push_cast; ring
  obtain ⟨r, hr⟩ := binom ((p : ℤ) ^ e) s j
  have e1 : ((2 ^ (A + j * ((p - 1) * p ^ k)) + C : ℕ) : ℤ) =
      ((2 ^ A + C : ℕ) : ℤ) + 2 ^ A * (((2 ^ ((p - 1) * p ^ k) : ℕ) : ℤ) ^ j - 1) := by
    push_cast; rw [pow_add, pow_mul' (2 : ℤ) j]; ring
  have e3 : (((2 ^ ((p - 1) * p ^ k) : ℕ) : ℤ) ^ j - 1) =
      (p : ℤ) ^ e * s * j + ((p : ℤ) ^ e) ^ 2 * r := by
    rw [hgz]; linear_combination hr
  have e4 : ((2 ^ A + C : ℕ) : ℤ) = (p : ℤ) ^ e * t0 := by rw [ht0]; push_cast; ring
  have e5 : ((t0 : ℤ) + 2 ^ A * j * s) = p * w := by exact_mod_cast hw
  have e6 : ((p : ℤ) ^ e) ^ 2 = (p : ℤ) ^ (e + 1) * (p : ℤ) ^ (e - 1) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  have key : ((2 ^ (A + j * ((p - 1) * p ^ k)) + C : ℕ) : ℤ) =
      (p : ℤ) ^ (e + 1) * (w + 2 ^ A * (p : ℤ) ^ (e - 1) * r) := by
    rw [e1, e3, e4, e6]
    linear_combination (p : ℤ) ^ e * e5
  rw [key]
  exact Dvd.intro _ rfl

theorem sol : OMA.R_oeis_a179113_R1.H2 := by
  intro p hp hp2 a C ha e
  haveI := Fact.mk hp
  rw [Nat.factorization_def _ hp] at ha
  induction e with
  | zero => exact ⟨a, by simp⟩
  | succ e ih =>
    by_cases h : e + 1 ≤ padicValNat p (2 ^ (p - 1) - 1)
    · exact ⟨a, (pow_dvd_pow p h).trans ha⟩
    · obtain ⟨A, hA⟩ := ih
      obtain ⟨k, rfl⟩ : ∃ k, e = padicValNat p (2 ^ (p - 1) - 1) + k := ⟨e - padicValNat p (2 ^ (p - 1) - 1), by omega⟩
      exact lift p hp2 C k A hA

end OMA.P_a179113R1H2F1i

theorem OMA.solution : OMA.R_oeis_a179113_R1.H2 := OMA.P_a179113R1H2F1i.sol
