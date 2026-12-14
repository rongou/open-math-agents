import OMAReductions.R_oeis_a348033_R1_H2_R1_H1_R1

namespace OMA.P_oeis_a348033_R1_H2_R1_H1_R1_H1

open ArithmeticFunction Finset

private lemma exists_prime_pow_split {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, n ≠ 0 → ∃ e r : ℕ, ¬ p ∣ r ∧ n = p ^ e * r := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hd : p ∣ n
    · obtain ⟨k, rfl⟩ := hd
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (by intro h; simp [h] at hn)
      have hlt : k < p * k := by have := hp.two_le; nlinarith only [hk1, this]
      obtain ⟨e, r, hnr, hkr⟩ := ih k hlt (by omega)
      exact ⟨e + 1, r, hnr, by rw [hkr, pow_succ']; ring⟩
    · exact ⟨0, n, hd, by simp⟩

private lemma sigma_one_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    sigma 1 (a * b) = sigma 1 a * sigma 1 b :=
  ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop

private lemma sigma_one_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  symm
  refine Finset.sum_bij (fun i _ => p ^ i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    rw [Finset.mem_range] at hi
    exact Nat.mem_divisors.mpr ⟨Nat.pow_dvd_pow p (by omega), pow_ne_zero e hp.ne_zero⟩
  · intro i _ j _ heq
    exact Nat.pow_right_injective hp.two_le heq
  · intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd.1
    exact ⟨i, Finset.mem_range.mpr (by omega), rfl⟩

private lemma sigma_prime_pow_mod_two {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) (e : ℕ) :
    sigma 1 (p ^ e) % 2 = (e + 1) % 2 := by
  rw [sigma_one_prime_pow hp]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ]
    have hpow_odd : Odd (p ^ (e + 1)) := hp_odd.pow
    have hmod1 : p ^ (e + 1) % 2 = 1 := Nat.odd_iff.mp hpow_odd
    omega

private lemma four_dvd_sigma_prime_pow_of_mod_four_eq_three {p : ℕ} (hp : p.Prime)
    (hp3 : p % 4 = 3) (e : ℕ) (he : Odd e) : 4 ∣ sigma 1 (p ^ e) := by
  obtain ⟨k, rfl⟩ := he
  rw [sigma_one_prime_pow hp]
  induction k with
  | zero =>
    simp only [mul_zero, zero_add, Finset.sum_range_succ, Finset.range_one,
      Finset.sum_singleton, pow_zero, pow_one]
    omega
  | succ k ih =>
    have h1 : 2 * (k + 1) + 1 + 1 = (2 * k + 1 + 1) + 2 := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ]
    have hpair : p ^ (2 * k + 2) + p ^ (2 * k + 3) = p ^ (2 * k + 2) * (1 + p) := by
      rw [pow_succ]; ring
    have h4p : 4 ∣ 1 + p := by omega
    have hstep : 4 ∣ p ^ (2 * k + 2) + p ^ (2 * k + 3) := by
      rw [hpair]
      exact dvd_mul_of_dvd_right h4p _
    rw [add_assoc]
    exact dvd_add ih hstep

private lemma odd_sigma_sq_of_odd : ∀ v : ℕ, Odd v → Odd (sigma 1 (v ^ 2)) := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hv
    by_cases hv1 : v = 1
    · subst hv1
      have : sigma 1 (1 ^ 2) = 1 := by simp [ArithmeticFunction.sigma_apply]
      rw [this]
      exact ⟨0, rfl⟩
    · have hv0 : v ≠ 0 := by obtain ⟨t, rfl⟩ := hv; omega
      let p := v.minFac
      have hp : p.Prime := Nat.minFac_prime hv1
      have hpv : p ∣ v := Nat.minFac_dvd v
      have hp_odd : Odd p := by
        rw [Nat.odd_iff]
        by_contra hne
        have h2v : 2 ∣ v := dvd_trans (by omega : 2 ∣ p) hpv
        obtain ⟨t, rfl⟩ := hv; omega
      obtain ⟨k, r, hnpr, hv_eq⟩ := exists_prime_pow_split hp v hv0
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have hkz : k = 0 := by omega
        rw [hkz, pow_zero, one_mul] at hv_eq
        exact hnpr (hv_eq ▸ hpv)
      have hr0 : r ≠ 0 := by intro h; rw [h, mul_zero] at hv_eq; exact hv0 hv_eq
      have hr_odd : Odd r := by
        rw [Nat.odd_iff]
        by_contra hne
        have h2v : 2 ∣ v := hv_eq ▸ dvd_mul_of_dvd_right (by omega : 2 ∣ r) _
        obtain ⟨t, rfl⟩ := hv; omega
      have hpk2 : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
      have hr_lt : r < v := by
        rw [hv_eq]
        have hr1 : 1 ≤ r := by omega
        nlinarith only [hpk2, hr1]
      have hsq : v ^ 2 = p ^ (2 * k) * r ^ 2 := by rw [hv_eq, mul_pow, ← pow_mul, mul_comm k 2]
      have hcop : Nat.Coprime (p ^ (2 * k)) (r ^ 2) :=
        ((hp.coprime_iff_not_dvd.mpr hnpr).pow_left (2 * k)).pow_right 2
      rw [hsq, sigma_one_mul_of_coprime hcop]
      have h1 : Odd (sigma 1 (p ^ (2 * k))) := by
        rw [Nat.odd_iff, sigma_prime_pow_mod_two hp hp_odd (2 * k)]
        omega
      exact h1.mul (ih r hr_lt hr_odd)

private lemma odd_eq_sq_of_odd_sigma :
    ∀ N : ℕ, Odd N → Odd (sigma 1 N) → ∃ t : ℕ, N = t ^ 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN hS
    by_cases hN1 : N = 1
    · exact ⟨1, by rw [hN1]; norm_num⟩
    · have hN0 : N ≠ 0 := by obtain ⟨t, rfl⟩ := hN; omega
      let p := N.minFac
      have hp : p.Prime := Nat.minFac_prime hN1
      have hpN : p ∣ N := Nat.minFac_dvd N
      have hp_odd : Odd p := by
        rw [Nat.odd_iff]
        by_contra hne
        have h2N : 2 ∣ N := dvd_trans (by omega : 2 ∣ p) hpN
        obtain ⟨t, rfl⟩ := hN; omega
      obtain ⟨e, r, hnpr, hN_eq⟩ := exists_prime_pow_split hp N hN0
      have he1 : 1 ≤ e := by
        by_contra he0
        have hez : e = 0 := by omega
        rw [hez, pow_zero, one_mul] at hN_eq
        exact hnpr (hN_eq ▸ hpN)
      have hr0 : r ≠ 0 := by intro h; rw [h, mul_zero] at hN_eq; exact hN0 hN_eq
      have hr_odd : Odd r := by
        rw [Nat.odd_iff]
        by_contra hne
        have h2N : 2 ∣ N := hN_eq ▸ dvd_mul_of_dvd_right (by omega : 2 ∣ r) _
        obtain ⟨t, rfl⟩ := hN; omega
      have hpe2 : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
      have hr_lt : r < N := by
        rw [hN_eq]
        have hr1 : 1 ≤ r := by omega
        nlinarith only [hpe2, hr1]
      have hcop : Nat.Coprime (p ^ e) r := (hp.coprime_iff_not_dvd.mpr hnpr).pow_left e
      rw [hN_eq, sigma_one_mul_of_coprime hcop] at hS
      have hSp_odd : Odd (sigma 1 (p ^ e)) := by
        rw [Nat.odd_iff] at hS ⊢
        by_contra hne
        have h0 : sigma 1 (p ^ e) % 2 = 0 := by omega
        rw [Nat.mul_mod, h0, zero_mul] at hS
        omega
      have hSr_odd : Odd (sigma 1 r) := by
        rw [Nat.odd_iff] at hS ⊢
        by_contra hne
        have h0 : sigma 1 r % 2 = 0 := by omega
        rw [Nat.mul_mod, h0, mul_zero] at hS
        omega
      have he_even : e % 2 = 0 := by
        have h1 := sigma_prime_pow_mod_two hp hp_odd e
        have h2 := Nat.odd_iff.mp hSp_odd
        omega
      obtain ⟨s, hs⟩ := ih r hr_lt hr_odd hSr_odd
      refine ⟨p ^ (e / 2) * s, ?_⟩
      rw [hN_eq, hs, mul_pow, ← pow_mul, show e / 2 * 2 = e by omega]

private lemma odd_eq_prime_mul_sq_of_sigma_mod_four :
    ∀ N : ℕ, Odd N → 2 ∣ sigma 1 N → ¬ 4 ∣ sigma 1 N →
      ∃ q t : ℕ, q.Prime ∧ q % 4 = 1 ∧ N = q * t ^ 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN h2 h4
    by_cases hN1 : N = 1
    · subst hN1
      have : sigma 1 1 = 1 := by simp [ArithmeticFunction.sigma_apply]
      rw [this] at h2
      omega
    · have hN0 : N ≠ 0 := by obtain ⟨t, rfl⟩ := hN; omega
      let p := N.minFac
      have hp : p.Prime := Nat.minFac_prime hN1
      have hpN : p ∣ N := Nat.minFac_dvd N
      have hp_odd : Odd p := by
        rw [Nat.odd_iff]
        by_contra hne
        have h2N : 2 ∣ N := dvd_trans (by omega : 2 ∣ p) hpN
        obtain ⟨t, rfl⟩ := hN; omega
      obtain ⟨e, r, hnpr, hN_eq⟩ := exists_prime_pow_split hp N hN0
      have he1 : 1 ≤ e := by
        by_contra he0
        have hez : e = 0 := by omega
        rw [hez, pow_zero, one_mul] at hN_eq
        exact hnpr (hN_eq ▸ hpN)
      have hr0 : r ≠ 0 := by intro h; rw [h, mul_zero] at hN_eq; exact hN0 hN_eq
      have hr_odd : Odd r := by
        rw [Nat.odd_iff]
        by_contra hne
        have h2N : 2 ∣ N := hN_eq ▸ dvd_mul_of_dvd_right (by omega : 2 ∣ r) _
        obtain ⟨t, rfl⟩ := hN; omega
      have hpe2 : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
      have hr_lt : r < N := by
        rw [hN_eq]
        have hr1 : 1 ≤ r := by omega
        nlinarith only [hpe2, hr1]
      have hcop : Nat.Coprime (p ^ e) r := (hp.coprime_iff_not_dvd.mpr hnpr).pow_left e
      have hsmul : sigma 1 N = sigma 1 (p ^ e) * sigma 1 r := by
        rw [hN_eq, sigma_one_mul_of_coprime hcop]
      rw [hsmul] at h2 h4
      by_cases h2p : 2 ∣ sigma 1 (p ^ e)
      · have hSr_odd : Odd (sigma 1 r) := by
          rw [Nat.odd_iff]
          by_contra hne
          have h2r : 2 ∣ sigma 1 r := by omega
          exact h4 (mul_dvd_mul h2p h2r)
        have h4p : ¬ 4 ∣ sigma 1 (p ^ e) := fun h => h4 (dvd_mul_of_dvd_left h _)
        have he_odd : Odd e := by
          have h1 := sigma_prime_pow_mod_two hp hp_odd e
          have h2' : sigma 1 (p ^ e) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2p
          rw [Nat.odd_iff]
          omega
        have hp_mod4 : p % 4 = 1 := by
          have hp_mod2 : p % 2 = 1 := Nat.odd_iff.mp hp_odd
          by_contra hne
          have hp3 : p % 4 = 3 := by omega
          exact h4p (four_dvd_sigma_prime_pow_of_mod_four_eq_three hp hp3 e he_odd)
        obtain ⟨s, hs⟩ := odd_eq_sq_of_odd_sigma r hr_odd hSr_odd
        obtain ⟨k, rfl⟩ := he_odd
        refine ⟨p, p ^ k * s, hp, hp_mod4, ?_⟩
        rw [hN_eq, hs, mul_pow, ← pow_mul]
        rw [pow_succ, mul_comm k 2]
        ring
      · have hSp_odd : Odd (sigma 1 (p ^ e)) := by rw [Nat.odd_iff]; omega
        have he_even : e % 2 = 0 := by
          have h1 := sigma_prime_pow_mod_two hp hp_odd e
          have h2' := Nat.odd_iff.mp hSp_odd
          omega
        have h2r : 2 ∣ sigma 1 r := by
          rcases Nat.prime_two.dvd_mul.mp h2 with h | h
          · exact (h2p h).elim
          · exact h
        have h4r : ¬ 4 ∣ sigma 1 r := fun h => h4 (dvd_mul_of_dvd_right h _)
        obtain ⟨q, s, hqp, hq4, hr_eq⟩ := ih r hr_lt hr_odd h2r h4r
        refine ⟨q, p ^ (e / 2) * s, hqp, hq4, ?_⟩
        rw [hN_eq, hr_eq, mul_pow, ← pow_mul, show e / 2 * 2 = e by omega]
        ring

private lemma dvd_of_sq_dvd_prime_mul_sq {q : ℕ} (hq : q.Prime) :
    ∀ v t : ℕ, v ^ 2 ∣ q * t ^ 2 → v ∣ t := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro t hdvd
    by_cases hv0 : v = 0
    · subst hv0
      simp only [zero_pow (by decide : 2 ≠ 0), zero_dvd_iff, mul_eq_zero, sq_eq_zero_iff] at hdvd
      rcases hdvd with hq0 | rfl
      · exact (hq.ne_zero hq0).elim
      · exact dvd_refl 0
    · by_cases hv1 : v = 1
      · subst hv1; exact one_dvd t
      · let r := v.minFac
        have hr : r.Prime := Nat.minFac_prime hv1
        have hrv : r ∣ v := Nat.minFac_dvd v
        obtain ⟨v', hv'⟩ := hrv
        have hr_sq_dvd : r ^ 2 ∣ q * t ^ 2 :=
          dvd_trans (by rw [hv', mul_pow]; exact dvd_mul_right _ _) hdvd
        have hrt : r ∣ t := by
          by_contra hnt
          have hcop : Nat.Coprime (r ^ 2) (t ^ 2) :=
            ((hr.coprime_iff_not_dvd.mpr hnt).pow_left 2).pow_right 2
          have hr2q : r ^ 2 ∣ q := hcop.dvd_of_dvd_mul_right hr_sq_dvd
          have hrq : r ∣ q := dvd_trans (dvd_pow_self r (by decide)) hr2q
          have heq : r = q := (hq.eq_one_or_self_of_dvd r hrq).resolve_left hr.ne_one
          rw [heq] at hr2q
          have hle := Nat.le_of_dvd hq.pos hr2q
          have := hq.two_le
          nlinarith
        obtain ⟨t', ht'⟩ := hrt
        have hr2_pos : 0 < r ^ 2 := pow_pos hr.pos 2
        have hsub : v' ^ 2 ∣ q * t' ^ 2 := by
          obtain ⟨m, hm⟩ := hdvd
          refine ⟨m, ?_⟩
          apply Nat.eq_of_mul_eq_mul_left hr2_pos
          calc r ^ 2 * (q * t' ^ 2) = q * (r * t') ^ 2 := by ring
            _ = q * t ^ 2 := by rw [← ht']
            _ = v ^ 2 * m := hm
            _ = (r * v') ^ 2 * m := by rw [hv']
            _ = r ^ 2 * (v' ^ 2 * m) := by ring
        have hv'_lt : v' < v := by
          have hv'1 : 1 ≤ v' := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hv'; exact hv0 hv')
          have hr2 : 2 ≤ r := hr.two_le
          rw [hv']; nlinarith only [hv'1, hr2]
        have hdvd' := ih v' hv'_lt t' hsub
        rw [hv', ht']
        exact mul_dvd_mul_left r hdvd'

theorem main_proof : OMA.R_oeis_a348033_R1_H2_R1_H1_R1.H1 := by
  intro u v hu hv heq
  have hS_odd : Odd (sigma 1 (v ^ 2)) := odd_sigma_sq_of_odd v hv
  have hN_odd : Odd (v ^ 2 * sigma 1 (v ^ 2)) := hv.pow.mul hS_odd
  have h2 : 2 ∣ sigma 1 (v ^ 2 * sigma 1 (v ^ 2)) := by
    rw [heq]
    exact ⟨u ^ 2 * v ^ 2, by ring⟩
  have h4 : ¬ 4 ∣ sigma 1 (v ^ 2 * sigma 1 (v ^ 2)) := by
    rw [heq]
    intro ⟨m, hm⟩
    have huv_odd : Odd (u ^ 2 * v ^ 2) := hu.pow.mul hv.pow
    obtain ⟨k, hk⟩ := huv_odd
    have h2' : 2 * (u ^ 2 * v ^ 2) = 4 * m := by
      rw [← hm]; ring
    rw [hk] at h2'
    omega
  obtain ⟨q, t, hqp, hq4, hNt⟩ :=
    odd_eq_prime_mul_sq_of_sigma_mod_four (v ^ 2 * sigma 1 (v ^ 2)) hN_odd h2 h4
  have hvt : v ∣ t := dvd_of_sq_dvd_prime_mul_sq hqp v t ⟨sigma 1 (v ^ 2), hNt.symm⟩
  obtain ⟨w, rfl⟩ := hvt
  have hv2_pos : 0 < v ^ 2 := by
    obtain ⟨k, rfl⟩ := hv
    positivity
  have hS_eq : sigma 1 (v ^ 2) = q * w ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left hv2_pos
    calc v ^ 2 * sigma 1 (v ^ 2) = q * (v * w) ^ 2 := hNt
      _ = v ^ 2 * (q * w ^ 2) := by ring
  exact ⟨q, w, hqp, hq4, hS_eq⟩

end OMA.P_oeis_a348033_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a348033_R1_H2_R1_H1_R1.H1 :=
  OMA.P_oeis_a348033_R1_H2_R1_H1_R1_H1.main_proof
