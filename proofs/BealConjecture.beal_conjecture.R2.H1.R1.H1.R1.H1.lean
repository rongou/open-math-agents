import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

private lemma exp_desc {n : ℕ} (hn : 2 < n) :
    ∃ d k : ℕ, 0 < k ∧ n = k * d ∧ (d = 4 ∨ (d.Prime ∧ 3 ≤ d)) := by
  by_cases h4 : 4 ∣ n
  · obtain ⟨k, rfl⟩ := h4; exact ⟨4, k, by omega, by ring, Or.inl rfl⟩
  · let m : ℕ := if 2 ∣ n then n / 2 else n
    have hm3 : 3 ≤ m := by dsimp [m]; split_ifs with h2 <;> omega
    have hm_odd : ¬ 2 ∣ m := by dsimp [m]; split_ifs with h2 <;> omega
    have hm_dvd : m ∣ n := by
      dsimp [m]; split_ifs with h2
      · exact ⟨2, by omega⟩
      · exact dvd_rfl
    have hpr : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hne2 : m.minFac ≠ 2 := fun h => hm_odd (h ▸ Nat.minFac_dvd m)
    obtain ⟨k, hk⟩ := dvd_trans (Nat.minFac_dvd m) hm_dvd
    have hk0 : 0 < k := by
      rcases k with _ | k'
      · rw [mul_zero] at hk; omega
      · exact Nat.succ_pos _
    exact ⟨m.minFac, k, hk0, by rw [hk, mul_comm], Or.inr ⟨hpr, by have := hpr.two_le; omega⟩⟩

private lemma not_pow2_pow {u k : ℕ} (hk : 0 < k) (h : ¬ ∃ j : ℕ, 0 < j ∧ u = 2 ^ j) :
    ¬ ∃ j : ℕ, 0 < j ∧ u ^ k = 2 ^ j := by
  rintro ⟨j, hj, hu⟩
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hu ▸ dvd_pow_self u (by omega))
  rcases i with _ | i'
  · rw [pow_zero] at hi; rw [hi, one_pow] at hu
    have : 2 ≤ 2 ^ j := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hj
    omega
  · exact h ⟨i' + 1, Nat.succ_pos _, hi⟩

private lemma cop_sum {u v w i j l : ℕ} (hi : 0 < i) (hl : 0 < l)
    (huv : Nat.Coprime u v) (heq : u ^ i + v ^ j = w ^ l) : Nat.Coprime u w := by
  refine Nat.coprime_of_dvd fun r hr hru hrw => ?_
  have hrui : r ∣ u ^ i := dvd_pow hru (by omega)
  have hrwl : r ∣ w ^ l := dvd_pow hrw (by omega)
  have hrv : r ∣ v := hr.dvd_of_dvd_pow ((Nat.dvd_add_right hrui).mp (heq ▸ hrwl))
  exact hr.not_dvd_one (huv.gcd_eq_one ▸ Nat.dvd_gcd hru hrv)

private lemma odd_sq8 {u : ℕ} (hu : u % 2 = 1) : u ^ 2 % 8 = 1 := by
  rw [Nat.pow_mod]; generalize h : u % 8 = r
  have hr : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by omega
  rcases hr with rfl | rfl | rfl | rfl <;> decide

private lemma odd_pow4_8 {u : ℕ} (hu : u % 2 = 1) : u ^ 4 % 8 = 1 := by
  rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, Nat.pow_mod, odd_sq8 hu]

private lemma odd_pow_odd8 {u e : ℕ} (hu : u % 2 = 1) (he : e % 2 = 1) : u ^ e % 8 = u % 8 := by
  have aux : ∀ m : ℕ, u ^ (2 * m + 1) % 8 = u % 8 := fun m => by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, Nat.mul_mod, ih, odd_sq8 hu, mul_one, Nat.mod_mod]
  rw [show e = 2 * (e / 2) + 1 by omega]; exact aux (e / 2)

private lemma even_pow8 {v e : ℕ} (hv : 2 ∣ v) (he : 3 ≤ e) : v ^ e % 8 = 0 := by
  obtain ⟨t, rfl⟩ := hv
  exact Nat.mod_eq_zero_of_dvd (dvd_trans (⟨t ^ 3, by ring⟩ : 8 ∣ (2 * t) ^ 3) (Nat.pow_dvd_pow _ he))

private lemma exp_odd {e : ℕ} (he : e = 4 ∨ (e.Prime ∧ 3 ≤ e)) (hne : e ≠ 4) : e % 2 = 1 := by
  rcases he with rfl | ⟨hpr, h3⟩
  · exact absurd rfl hne
  · have := hpr.eq_two_or_odd; omega

private lemma norm_odd {a b c x y z p q : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 2 < x) (hy : 2 < y) (hz : 2 < z) (hab : Nat.Coprime a b) (hodd : Odd a)
    (hna : ¬ ∃ j : ℕ, 0 < j ∧ a = 2 ^ j) (hnb : ¬ ∃ j : ℕ, 0 < j ∧ b = 2 ^ j)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpc : p ∣ c) (hqc : q ∣ c) (heq : a ^ x + b ^ y = c ^ z) :
    ∃ a' b' c' x' y' z' : ℕ, 0 < a' ∧ 0 < b' ∧ 6 ≤ c' ∧ Odd a' ∧
      Nat.Coprime a' b' ∧ Nat.Coprime a' c' ∧ Nat.Coprime b' c' ∧
      (x' = 4 ∨ (x'.Prime ∧ 3 ≤ x')) ∧ (y' = 4 ∨ (y'.Prime ∧ 3 ≤ y')) ∧ (z' = 4 ∨ (z'.Prime ∧ 3 ≤ z')) ∧
      ¬ (x' = 3 ∧ y' = 3 ∧ z' = 3) ∧ ¬ (x' = 4 ∧ y' = 4 ∧ z' = 4) ∧
      (¬ ∃ j : ℕ, 0 < j ∧ a' = 2 ^ j) ∧ (¬ ∃ j : ℕ, 0 < j ∧ b' = 2 ^ j) ∧
      (∃ p' q' : ℕ, p'.Prime ∧ q'.Prime ∧ p' ≠ q' ∧ p' ∣ c' ∧ q' ∣ c') ∧
      (2 ∣ c' → ¬ (x' = 4 ∧ y' = 4) ∧ (x' = 4 → b' % 8 = 7) ∧ (y' = 4 → a' % 8 = 7)) ∧
      (2 ∣ b' → (z' = 4 → x' ≠ 4 → a' % 8 = 1) ∧ (x' = 4 → z' ≠ 4 → c' % 8 = 1)) ∧
      a' ^ x' + b' ^ y' = c' ^ z' := by
  obtain ⟨x', kx, hkx, hxeq, hx'⟩ := exp_desc hx
  obtain ⟨y', ky, hky, hyeq, hy'⟩ := exp_desc hy
  obtain ⟨z', kz, hkz, hzeq, hz'⟩ := exp_desc hz
  set a' : ℕ := a ^ kx; set b' : ℕ := b ^ ky; set c' : ℕ := c ^ kz
  have ha' : 0 < a' := pow_pos ha kx
  have hb' : 0 < b' := pow_pos hb ky
  have hc'0 : 0 < c' := pow_pos hc kz
  have hx'3 : 3 ≤ x' := by rcases hx' with rfl | ⟨_, h⟩ <;> omega
  have hy'3 : 3 ≤ y' := by rcases hy' with rfl | ⟨_, h⟩ <;> omega
  have hz'3 : 3 ≤ z' := by rcases hz' with rfl | ⟨_, h⟩ <;> omega
  have heq' : a' ^ x' + b' ^ y' = c' ^ z' := by
    dsimp only [a', b', c']; rw [← pow_mul, ← pow_mul, ← pow_mul, ← hxeq, ← hyeq, ← hzeq]; exact heq
  have hodd' : Odd a' := hodd.pow
  have hab' : Nat.Coprime a' b' := hab.pow kx ky
  have hac' : Nat.Coprime a' c' := cop_sum (i := x') (l := z') (by omega) (by omega) hab' heq'
  have hbc' : Nat.Coprime b' c' := cop_sum (i := y') (l := z') (by omega) (by omega) hab'.symm (by rw [add_comm]; exact heq')
  have hpc' : p ∣ c' := dvd_pow hpc (by omega)
  have hqc' : q ∣ c' := dvd_pow hqc (by omega)
  have hc'6 : 6 ≤ c' := by
    have hdiv : p * q ∣ c' := ((Nat.coprime_primes hp hq).mpr hpq).mul_dvd_of_dvd_of_dvd hpc' hqc'
    have h6 : 6 ≤ p * q := by
      have := hp.two_le; have := hq.two_le
      rcases (by omega : (p = 2 ∧ 3 ≤ q) ∨ (3 ≤ p ∧ q = 2) ∨ (3 ≤ p ∧ 3 ≤ q)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith only [h1, h2]
    exact le_trans h6 (Nat.le_of_dvd hc'0 hdiv)
  have ha2 : a' % 2 = 1 := by obtain ⟨t, ht⟩ := hodd'; omega
  refine ⟨a', b', c', x', y', z', ha', hb', hc'6, hodd', hab', hac', hbc', hx', hy', hz',
    fun ⟨h1, h2, h3⟩ => fermatLastTheoremThree a' b' c' ha'.ne' hb'.ne' hc'0.ne' (by rw [h1, h2, h3] at heq'; exact heq'),
    fun ⟨h1, h2, h3⟩ => fermatLastTheoremFour a' b' c' ha'.ne' hb'.ne' hc'0.ne' (by rw [h1, h2, h3] at heq'; exact heq'),
    not_pow2_pow hkx hna, not_pow2_pow hky hnb, ⟨p, q, hp, hq, hpq, hpc', hqc'⟩, ?_, ?_, heq'⟩
  · intro h2c
    have hc8 : c' ^ z' % 8 = 0 := even_pow8 h2c hz'3
    have hb2 : b' % 2 = 1 := by
      by_contra h; exact (by decide : ¬ 2 ∣ 1) (hbc'.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega)) h2c)
    have hsum8 : (a' ^ x' % 8 + b' ^ y' % 8) % 8 = 0 := by rw [← Nat.add_mod, heq', hc8]
    have h44 : ¬ (x' = 4 ∧ y' = 4) := fun ⟨h1, h2⟩ => by
      rw [h1, h2, odd_pow4_8 ha2, odd_pow4_8 hb2] at hsum8; omega
    refine ⟨h44, fun hx4 => ?_, fun hy4 => ?_⟩
    · rw [hx4, odd_pow4_8 ha2, odd_pow_odd8 hb2 (exp_odd hy' fun h => h44 ⟨hx4, h⟩)] at hsum8; omega
    · rw [hy4, odd_pow4_8 hb2, odd_pow_odd8 ha2 (exp_odd hx' fun h => h44 ⟨h, hy4⟩)] at hsum8; omega
  · intro h2b
    have hb8 : b' ^ y' % 8 = 0 := even_pow8 h2b hy'3
    have hc2 : c' % 2 = 1 := by
      by_contra h; exact (by decide : ¬ 2 ∣ 1) (hbc'.gcd_eq_one ▸ Nat.dvd_gcd h2b (Nat.dvd_of_mod_eq_zero (by omega)))
    have hsum8 : a' ^ x' % 8 = c' ^ z' % 8 := by
      have h := congrArg (· % 8) heq'; rw [Nat.add_mod, hb8, add_zero, Nat.mod_mod] at h; exact h
    refine ⟨fun hz4 hx4 => ?_, fun hx4 hz4 => ?_⟩
    · rw [hz4, odd_pow4_8 hc2, odd_pow_odd8 ha2 (exp_odd hx' hx4)] at hsum8; exact hsum8
    · rw [hx4, odd_pow4_8 ha2, odd_pow_odd8 hc2 (exp_odd hz' hz4)] at hsum8; exact hsum8.symm

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R1.H1 := by
  intro a b c x y z p q ha hb hc hx hy hz hab hna hnb hp hq hpq hpc hqc heq
  by_cases hodd : Odd a
  · exact norm_odd ha hb hc hx hy hz hab hodd hna hnb hp hq hpq hpc hqc heq
  · have hbo : Odd b := by
      rw [Nat.not_odd_iff_even] at hodd; obtain ⟨t, rfl⟩ := hodd
      by_contra h; rw [Nat.not_odd_iff_even] at h; obtain ⟨s, rfl⟩ := h
      exact (by decide : ¬ 2 ∣ 1) (hab.gcd_eq_one ▸ Nat.dvd_gcd ⟨t, by omega⟩ ⟨s, by omega⟩)
    exact norm_odd hb ha hc hy hx hz hab.symm hbo hnb hna hp hq hpq hpc hqc (by rw [add_comm]; exact heq)
