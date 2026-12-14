import OMAReductions.R_Selfridge_selfridge_conjecture_R1_H2_R1_H2_R1

-- Credit: @longvvy

/-!
# Proof of `Selfridge.selfridge_conjecture.R1.H2.R1.H2.R1.H1`

Excludes `p = 3` (`2^2 = 4 ≢ 1 [MOD 9]`), writes every odd prime `p ∉ {2, 3, 5}` as `2 * r + 3`
with `2 ≤ r`, and splits `p ^ 2 ∣ 2 ^ (2 * (r + 1)) - 1` and `p ^ 2 ∣ (2 * k).fib` across coprime
factors using `(2 * k).fib = k.fib * ((k - 1).fib + (k + 1).fib)`.
-/

private lemma fib_coprime_succ (n : ℕ) : Nat.Coprime n.fib (n + 1).fib := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.fib_add_two]
    exact Nat.coprime_add_self_right.mpr ih.symm

private lemma fib_double_eq {k : ℕ} (hk : 1 ≤ k) :
    (2 * k).fib = k.fib * ((k - 1).fib + (k + 1).fib) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h := Nat.fib_add m (m + 1)
  rw [show m + (m + 1) + 1 = 2 * (m + 1) by omega] at h
  rw [show m + 1 - 1 = m by omega, h]
  ring

private lemma sq_dvd_fib_double {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hdvd : p ^ 2 ∣ (2 * k).fib) :
    p ^ 2 ∣ k.fib ∨ p ^ 2 ∣ (k - 1).fib + (k + 1).fib := by
  rw [fib_double_eq hk] at hdvd
  have hnotboth : ¬ (p ∣ k.fib ∧ p ∣ (k - 1).fib + (k + 1).fib) := by
    rintro ⟨h1, h2⟩
    have hstep : (k - 1).fib + (k + 1).fib = 2 * (k - 1).fib + k.fib := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      simp only [Nat.add_sub_cancel]
      rw [Nat.fib_add_two]
      omega
    rw [hstep] at h2
    have h2' : p ∣ 2 * (k - 1).fib := (Nat.dvd_add_left h1).mp h2
    have hkm1 : p ∣ (k - 1).fib := by
      rcases hp.dvd_mul.mp h2' with h2p | hkm1
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2p) hp2
      · exact hkm1
    have hcop : Nat.Coprime (k - 1).fib k.fib := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      simpa using fib_coprime_succ m
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hkm1 h1)
  by_cases h1 : p ∣ k.fib
  · left
    have h2 : ¬ p ∣ (k - 1).fib + (k + 1).fib := fun h => hnotboth ⟨h1, h⟩
    exact ((hp.coprime_iff_not_dvd.mpr h2).pow_left 2).dvd_of_dvd_mul_right hdvd
  · right
    exact ((hp.coprime_iff_not_dvd.mpr h1).pow_left 2).dvd_of_dvd_mul_left hdvd

theorem OMA.solution : OMA.R_Selfridge_selfridge_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro h p hp hp2 hp5 hpow hfib
  by_cases hp3 : p = 3
  · subst hp3
    norm_num [Nat.ModEq] at hpow
  have hp7 : 7 ≤ p := by
    rcases Nat.Prime.eq_two_or_odd hp with rfl | hodd
    · exact absurd rfl hp2
    · have := hp.two_le
      omega
  obtain ⟨r, hr, hp_eq⟩ : ∃ r : ℕ, 2 ≤ r ∧ p = 2 * r + 3 :=
    ⟨(p - 3) / 2, by omega, by
      rcases Nat.Prime.eq_two_or_odd hp with rfl | hodd
      · exact absurd rfl hp2
      · omega⟩
  subst hp_eq
  have hpow_sub : (2 * r + 3) ^ 2 ∣ 2 ^ (2 * (r + 1)) - 1 := by
    have hmod : 2 ^ (2 * (r + 1)) ≡ 1 [MOD (2 * r + 3) ^ 2] := by
      simpa [show (2 * r + 3) - 1 = 2 * (r + 1) by omega] using hpow
    have h1 : 1 ≤ 2 ^ (2 * (r + 1)) := Nat.one_le_pow _ _ (by decide)
    exact (Nat.modEq_iff_dvd' h1).mp hmod.symm
  have hprod : (2 ^ (r + 1) - 1) * (2 ^ (r + 1) + 1) = 2 ^ (2 * (r + 1)) - 1 := by
    have hle : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow _ _ (by decide)
    zify [hle, Nat.one_le_pow (2 * (r + 1)) 2 (by decide)]
    rw [show 2 * (r + 1) = (r + 1) + (r + 1) by omega, pow_add]
    ring
  rw [← hprod] at hpow_sub
  have hnotboth : ¬ ((2 * r + 3) ∣ 2 ^ (r + 1) - 1 ∧ (2 * r + 3) ∣ 2 ^ (r + 1) + 1) := by
    rintro ⟨ha, hb⟩
    have hle : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow _ _ (by decide)
    have hdiff : (2 * r + 3) ∣ (2 ^ (r + 1) + 1) - (2 ^ (r + 1) - 1) := Nat.dvd_sub hb ha
    rw [show (2 ^ (r + 1) + 1) - (2 ^ (r + 1) - 1) = 2 by omega] at hdiff
    have := Nat.le_of_dvd (by decide) hdiff
    omega
  have hwieferich : (2 * r + 3) ^ 2 ∣ 2 ^ (r + 1) - 1 ∨ (2 * r + 3) ^ 2 ∣ 2 ^ (r + 1) + 1 := by
    by_cases ha : (2 * r + 3) ∣ 2 ^ (r + 1) - 1
    · left
      have hb : ¬ (2 * r + 3) ∣ 2 ^ (r + 1) + 1 := fun hb => hnotboth ⟨ha, hb⟩
      exact ((hp.coprime_iff_not_dvd.mpr hb).pow_left 2).dvd_of_dvd_mul_right hpow_sub
    · right
      exact ((hp.coprime_iff_not_dvd.mpr ha).pow_left 2).dvd_of_dvd_mul_left hpow_sub
  obtain ⟨h1, h2, h3, h4⟩ := h r hr hp hwieferich
  rcases hfib with hfib_sub | hfib_add
  · rw [show (2 * r + 3) - 1 = 2 * (r + 1) by omega] at hfib_sub
    rcases sq_dvd_fib_double hp hp2 (by omega) hfib_sub with ha | hb
    · exact h1 ha
    · rw [show r + 1 - 1 = r by omega, show r + 1 + 1 = r + 2 by omega] at hb
      exact h2 hb
  · rw [show (2 * r + 3) + 1 = 2 * (r + 2) by omega] at hfib_add
    rcases sq_dvd_fib_double hp hp2 (by omega) hfib_add with ha | hb
    · exact h3 ha
    · rw [show r + 2 - 1 = r + 1 by omega, show r + 2 + 1 = r + 3 by omega] at hb
      exact h4 hb
