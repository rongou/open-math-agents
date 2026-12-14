import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R2_H3_R1
import Mathlib

-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

private lemma mod2_pow {x n : ℕ} (hn : 0 < n) : x ^ n % 2 = x % 2 := by
  rw [Nat.pow_mod]
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h]
  · rw [zero_pow (by omega)]; rfl
  · rw [one_pow]; rfl

private lemma odd_sq8 {u : ℕ} (hu : u % 2 = 1) : u ^ 2 % 8 = 1 := by
  rw [Nat.pow_mod]; generalize h : u % 8 = r
  rcases (by omega : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7) with rfl | rfl | rfl | rfl <;> decide

private lemma cop_eq {u v w p : ℕ} (hp : 0 < p) (huv : u.Coprime v)
    (heq : (u ^ 2) ^ p + (v ^ 2) ^ p = 2 * w ^ p) : u.Coprime w := by
  refine Nat.coprime_of_dvd fun r hr hru hrw => ?_
  have h1 : r ∣ (u ^ 2) ^ p := dvd_pow (dvd_pow hru (by decide : 2 ≠ 0)) (by omega)
  have h2 : r ∣ 2 * w ^ p := dvd_mul_of_dvd_right (dvd_pow hrw (by omega)) 2
  exact hr.not_dvd_one (huv.gcd_eq_one ▸ Nat.dvd_gcd hru
    (hr.dvd_of_dvd_pow (hr.dvd_of_dvd_pow ((Nat.dvd_add_right h1).mp (heq ▸ h2)))))

private lemma p_mod4 {p u v : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (huv : u.Coprime v)
    (hd : p ∣ u ^ 2 + v ^ 2) : p % 4 = 1 := by
  have hp : p.Prime := Fact.out
  have hv0 : (v : ZMod p) ≠ 0 := fun h => by
    have hpv := (ZMod.natCast_eq_zero_iff v p).mp h
    exact hp.not_dvd_one (huv.gcd_eq_one ▸ Nat.dvd_gcd
      (hp.dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_pow hpv (by decide : 2 ≠ 0))).mp hd)) hpv)
  have hsum : (u : ZMod p) ^ 2 + (v : ZMod p) ^ 2 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow] using (ZMod.natCast_eq_zero_iff (u ^ 2 + v ^ 2) p).mpr hd
  have hsq : ((u : ZMod p) * (v : ZMod p)⁻¹) ^ 2 = -1 := by
    rw [mul_pow, inv_pow]; have hv2 := pow_ne_zero 2 hv0
    apply mul_right_cancel₀ hv2; rw [mul_assoc, inv_mul_cancel₀ hv2, mul_one, neg_one_mul]
    exact eq_neg_of_add_eq_zero_left hsum
  have hne3 : p % 4 ≠ 3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one hsq
  have := hp.eq_two_or_odd; omega

private lemma cop_pow {A B C p : ℕ} (hA : 0 < A) (hp : p ≠ 0) (hc : A.Coprime B)
    (h : A * B = C ^ p) : ∃ a, 0 < a ∧ a ∣ C ∧ A = a ^ p := by
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.gcd_eq_one) h
  obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.symm.gcd_eq_one)
    ((Nat.mul_comm B A).trans h)
  have hC : C = a * b := (Nat.pow_left_inj hp).mp (by rw [mul_pow, ← ha, ← hb, h])
  exact ⟨a, Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_pow hp] at ha; omega, ⟨b, hC⟩, ha⟩

private lemma lte_Q {r p u v Q : ℕ} [Fact r.Prime] (hro : Odd r) (hpo : Odd p)
    (hv : 0 < v) (huv : u.Coprime v) (hrS : r ∣ u ^ 2 + v ^ 2) (hQ0 : Q ≠ 0)
    (hSQ : (u ^ 2 + v ^ 2) * Q = (u ^ 2) ^ p + (v ^ 2) ^ p) :
    Q.factorization r = p.factorization r := by
  have hr : r.Prime := Fact.out
  have hnu : ¬ r ∣ u ^ 2 := fun h =>
    hr.not_dvd_one (huv.gcd_eq_one ▸ Nat.dvd_gcd (hr.dvd_of_dvd_pow h)
      (hr.dvd_of_dvd_pow ((Nat.dvd_add_right h).mp hrS)))
  have hS0 : u ^ 2 + v ^ 2 ≠ 0 := (Nat.add_pos_right _ (pow_pos hv 2)).ne'
  have hl := padicValNat.pow_add_pow (p := r) (x := u ^ 2) (y := v ^ 2) hro hrS hnu hpo
  rw [← hSQ, ← Nat.factorization_def _ hr, ← Nat.factorization_def _ hr,
    ← Nat.factorization_def _ hr, Nat.factorization_mul hS0 hQ0, Finsupp.add_apply] at hl
  exact Nat.add_left_cancel hl

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H3_R1.H1 := by
  intro p u v w hp hp5 hv _ hw huv heq
  have hpo_m : p % 2 = 1 := by have := hp.eq_two_or_odd; omega
  have hpo : Odd p := ⟨p / 2, by omega⟩
  have hpar : u % 2 = v % 2 := by
    have h := congrArg (· % 2) heq
    rw [Nat.add_mod, mod2_pow (n := p) (by omega), mod2_pow (n := p) (by omega),
      mod2_pow (n := 2) (by decide), mod2_pow (n := 2) (by decide)] at h
    omega
  have hu2 : u % 2 = 1 := by
    by_contra h
    exact (by decide : ¬ 2 ∣ 1) (huv.gcd_eq_one ▸ Nat.dvd_gcd
      (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega)))
  have hv2 : v % 2 = 1 := by omega
  have hw4 : w % 4 = 1 := by
    have h := congrArg (· % 8) heq
    rw [Nat.add_mod, Nat.pow_mod (u ^ 2), odd_sq8 hu2, Nat.pow_mod (v ^ 2), odd_sq8 hv2, one_pow] at h
    have hwp4 : w ^ p % 4 = 1 := by omega
    have hw2 : w % 2 = 1 := by have := mod2_pow (x := w) (n := p) (by omega); omega
    have hsq4 : w ^ 2 % 4 = 1 := by
      rw [Nat.pow_mod]; generalize h' : w % 4 = r
      rcases (by omega : r = 1 ∨ r = 3) with rfl | rfl <;> decide
    rw [show p = 2 * (p / 2) + 1 by omega, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod (w ^ 2),
      hsq4, one_pow, show (1 : ℕ) % 4 = 1 by decide, one_mul, Nat.mod_mod] at hwp4
    exact hwp4
  have huw : u.Coprime w := cop_eq (p := p) (by omega) huv heq
  have hvw : v.Coprime w := cop_eq (p := p) (by omega) huv.symm (by rw [add_comm]; exact heq)
  refine ⟨hu2, hv2, hw4, huw, hvw, ?_⟩
  set S : ℕ := u ^ 2 + v ^ 2; set M : ℕ := S / 2
  have hS8 : S % 8 = 2 := by dsimp [S]; rw [Nat.add_mod, odd_sq8 hu2, odd_sq8 hv2]
  have hM2 : S = 2 * M := by dsimp [M]; omega
  have hMS : M ∣ u ^ 2 + v ^ 2 := ⟨2, by change S = M * 2; rw [hM2, mul_comm]⟩
  have hM_odd : M % 2 = 1 := by dsimp [M]; omega
  have hS0 : 0 < S := Nat.add_pos_right _ (pow_pos hv 2)
  have hM0 : 0 < M := by omega
  set Q : ℕ := ((u ^ 2) ^ p + (v ^ 2) ^ p) / S
  have hSQ : S * Q = (u ^ 2) ^ p + (v ^ 2) ^ p :=
    Nat.mul_div_cancel' (hpo.nat_add_dvd_pow_add_pow (u ^ 2) (v ^ 2))
  have hMQ : M * Q = w ^ p :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by rw [← mul_assoc, ← hM2, hSQ, heq])
  have hQ0 : Q ≠ 0 := fun h => by rw [h, mul_zero] at hMQ; exact (pow_pos hw p).ne' hMQ.symm
  have hcommon : ∀ {r : ℕ}, r.Prime → r ∣ M → r ∣ Q → r = p := fun {r} hr hrM hrQ => by
    have hr2 : r ≠ 2 := fun h => by rw [h] at hrM; obtain ⟨k, hk⟩ := hrM; omega
    have hval := @lte_Q r p u v Q ⟨hr⟩ (hr.odd_of_ne_two hr2) hpo hv huv
      (dvd_trans hrM hMS) hQ0 hSQ
    exact (Nat.prime_dvd_prime_iff_eq hr hp).mp
      ((hr.dvd_iff_one_le_factorization hp.ne_zero).mpr
        (hval ▸ (hr.dvd_iff_one_le_factorization hQ0).mp hrQ))
  by_cases hpM : p ∣ M
  · have hpw : p ∣ w := hp.dvd_of_dvd_pow (dvd_trans hpM ⟨Q, hMQ.symm⟩)
    have hp4 : p % 4 = 1 := @p_mod4 p u v ⟨hp⟩ hp5 huv (dvd_trans hpM hMS)
    have hvpQ : Q.factorization p = 1 := by
      rw [← hp.factorization_self]
      exact @lte_Q p p u v Q ⟨hp⟩ hpo hpo hv huv (dvd_trans hpM hMS) hQ0 hSQ
    have hpQ : p ∣ Q := (hp.dvd_iff_one_le_factorization hQ0).mpr hvpQ.ge
    have hnp2 : ¬ p ^ 2 ∣ Q := fun h => by
      have := (Nat.Prime.pow_dvd_iff_le_factorization (k := 2) hp hQ0).mp h; omega
    obtain ⟨Q1, hQ1⟩ := hpQ; have ⟨w1, hw1⟩ := hpw
    have hnpQ1 : ¬ p ∣ Q1 := fun ⟨k, hk⟩ => hnp2 ⟨k, by rw [hQ1, hk]; ring⟩
    have hMQ1 : M * Q1 = p ^ (p - 1) * w1 ^ p := Nat.eq_of_mul_eq_mul_left hp.pos (by
      have hpp : p ^ p = p * p ^ (p - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      calc p * (M * Q1) = M * Q := by rw [hQ1]; ring
        _ = (p * w1) ^ p := by rw [hMQ, hw1]
        _ = p * (p ^ (p - 1) * w1 ^ p) := by rw [mul_pow, hpp, mul_assoc])
    obtain ⟨M1, hM1⟩ : p ^ (p - 1) ∣ M :=
      ((hp.coprime_iff_not_dvd.mpr hnpQ1).pow_left _).dvd_of_dvd_mul_right ⟨w1 ^ p, hMQ1⟩
    have hM1Q1 : M1 * Q1 = w1 ^ p :=
      Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) (by rw [← mul_assoc, ← hM1, hMQ1])
    have hcop1 : M1.Coprime Q1 := Nat.coprime_of_dvd fun r hr hrM1 hrQ1 =>
      hnpQ1 (hcommon hr (dvd_trans hrM1 ⟨p ^ (p - 1), by rw [hM1, mul_comm]⟩)
        (dvd_trans hrQ1 ⟨p, by rw [hQ1, mul_comm]⟩) ▸ hrQ1)
    have hM1_pos : 0 < M1 := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hM1; omega
    obtain ⟨a, ha0, haw1, ha⟩ := cop_pow hM1_pos (by omega) hcop1 hM1Q1
    exact ⟨a, ha0, dvd_trans haw1 ⟨p, by rw [hw1, mul_comm]⟩,
      Or.inr ⟨hp4, hpw, by rw [hM2, hM1, ha, ← mul_assoc]⟩⟩
  · have hcop : M.Coprime Q := Nat.coprime_of_dvd fun r hr hrM hrQ =>
      hpM (hcommon hr hrM hrQ ▸ hrM)
    obtain ⟨a, ha0, haw, ha⟩ := cop_pow hM0 (by omega) hcop hMQ
    exact ⟨a, ha0, haw, Or.inl (by rw [hM2, ha])⟩
