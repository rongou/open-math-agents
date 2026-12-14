import OMAReductions.R_mse_948616_R1
import Mathlib

-- Step mse-948616.R1.H2. If d+1 is not squarefree take q >= 2 with q*q | d+1 | n. Validity gives
-- n >= d+1, so n = (d+1)*c with c >= 2 and n - d >= 2. The congruence at a = q says
-- n | q - q^(n-d); since q*q divides both n and q^(n-d), it divides q, which is impossible.

theorem OMA.solution : OMA.R_mse_948616_R1.H2 := by
  intro d hns n hdvd hne hvalid
  obtain ⟨hle, hval⟩ := hvalid
  have hex : ∃ q : ℕ, q * q ∣ d + 1 ∧ ¬ IsUnit q := by
    by_contra hcon
    apply hns
    intro x hx
    by_contra hu
    exact hcon ⟨x, hx, hu⟩
  obtain ⟨q, hq, hqu⟩ := hex
  have hq1 : q ≠ 1 := fun h => hqu (h ▸ isUnit_one)
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at hq
  have hq2 : 2 ≤ q := by omega
  obtain ⟨c, rfl⟩ := hdvd
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hle
  have hc1 : c ≠ 1 := by
    rintro rfl
    exact hne (mul_one _)
  have hmul : (d + 1) * 2 ≤ (d + 1) * c := Nat.mul_le_mul_left _ (by omega)
  have hexp : 2 ≤ (d + 1) * c - d := by omega
  have h := hval (q : ℤ)
  have hdiv : (((d + 1) * c : ℕ) : ℤ) ∣ (q : ℤ) - (q : ℤ) ^ ((d + 1) * c - d) :=
    (Int.modEq_iff_dvd).mp h
  have hqq : ((q : ℤ) * q) ∣ (((d + 1) * c : ℕ) : ℤ) := by
    have : q * q ∣ (d + 1) * c := Dvd.dvd.mul_right hq c
    exact_mod_cast this
  have h1 : ((q : ℤ) * q) ∣ (q : ℤ) - (q : ℤ) ^ ((d + 1) * c - d) := hqq.trans hdiv
  have h2 : ((q : ℤ) * q) ∣ (q : ℤ) ^ ((d + 1) * c - d) := by
    have := pow_dvd_pow (q : ℤ) hexp
    rwa [pow_two] at this
  have h3 : ((q : ℤ) * q) ∣ (q : ℤ) := by
    have := dvd_add h1 h2
    simpa using this
  have h4 : q * q ∣ q := by exact_mod_cast h3
  have h5 := Nat.le_of_dvd (by omega) h4
  nlinarith
