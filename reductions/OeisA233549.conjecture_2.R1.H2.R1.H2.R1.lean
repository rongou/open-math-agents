import OMAReductions.R_OeisA233549_conjecture_2_R1_H2_R1

/-! A first covering prime above the row index can occur at only two kinds of entries.
The least prime divisor of that entry is the cutoff, and the entry has either two or
three prime factors counted with multiplicity. -/

namespace OMA.R_OeisA233549_conjecture_2_R1_H2_R1_H2_R1

/-- A multiple of `r` with all prime factors at least `r`, between `r²` and `r⁴`,
splits into two or three sorted prime factors. -/
theorem split_rough_multiple {m r : ℕ} (hr : 1 < r) (hrd : r ∣ m)
    (hmlo : r ^ 2 ≤ m) (hmhi : m < r ^ 4)
    (hrough : ∀ q : ℕ, q.Prime → q ∣ m → r ≤ q) :
    (∃ q, q.Prime ∧ r ≤ q ∧ m = r * q) ∨
    ∃ q s, q.Prime ∧ s.Prime ∧ r ≤ q ∧ q ≤ s ∧ m = r * q * s := by
  obtain ⟨a, ha⟩ := hrd
  have hra : r ≤ a := by
    have h := hmlo
    rw [pow_two, ha] at h
    exact Nat.le_of_mul_le_mul_left h (by omega)
  by_cases hap : a.Prime
  · exact Or.inl ⟨a, hap, hra, ha⟩
  let q := a.minFac
  have hqprime : q.Prime := Nat.minFac_prime (by omega)
  obtain ⟨s, hs⟩ := Nat.minFac_dvd a
  change a = q * s at hs
  have hrq : r ≤ q :=
    hrough q hqprime ((show q ∣ a from ⟨s, hs⟩).trans (ha ▸ dvd_mul_left a r))
  have hqs : q ≤ s := by
    have h := Nat.minFac_sq_le_self (show 0 < a by omega) hap
    change q ^ 2 ≤ a at h
    rw [pow_two, hs] at h
    exact Nat.le_of_mul_le_mul_left h hqprime.pos
  have hms : m = r * q * s := by rw [ha, hs, mul_assoc]
  by_cases hsp : s.Prime
  · exact Or.inr ⟨q, s, hqprime, hsp, hrq, hqs, hms⟩
  let u := s.minFac
  have huprime : u.Prime := Nat.minFac_prime (by omega)
  obtain ⟨v, hv⟩ := Nat.minFac_dvd s
  change s = u * v at hv
  have hru : r ≤ u :=
    hrough u huprime ((show u ∣ s from ⟨v, hv⟩).trans (hms ▸ dvd_mul_left s (r * q)))
  have huv : u ≤ v := by
    have h := Nat.minFac_sq_le_self (show 0 < s by omega) hsp
    change u ^ 2 ≤ s at h
    rw [pow_two, hv] at h
    exact Nat.le_of_mul_le_mul_left h huprime.pos
  have hge : r ^ 4 ≤ m := by
    rw [hms, hv, show r ^ 4 = r * r * (r * r) by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl hrq) (Nat.mul_le_mul hru (hru.trans huv))
  exact (hmhi.not_ge hge).elim

private theorem four_mul_part_le {n p : ℕ} (hp : p ≤ n) :
    4 * (p * (n - p)) ≤ n ^ 2 := by
  calc
    _ ≤ (p + (n-p)) ^ 2 := by
      zify [hp]
      nlinarith [sq_nonneg (2 * (p : ℤ) - n)]
    _ = n ^ 2 := by rw [Nat.add_sub_of_le hp]

/-- The totient product is at most a quarter of the squared row index. -/
theorem totient_root_bound {n p : ℕ} (hp : p ≤ n) :
    4 * (p.totient * (n - p).totient) ≤ n ^ 2 :=
  (Nat.mul_le_mul_left 4 (Nat.mul_le_mul (Nat.totient_le p) (Nat.totient_le (n-p))))
    |>.trans (four_mul_part_le hp)

private theorem totient_double_le (k : ℕ) : 2 * (2 * k).totient ≤ 2 * k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · simp
    rcases Nat.even_or_odd k with he | ho
    · have he' := he
      obtain ⟨j, hj⟩ := he'
      have hlt : j < k := by omega
      rw [Nat.totient_two_mul_of_even he, show k = 2 * j by omega]
      calc
        _ = 2 * (2 * (2 * j).totient) := by ring
        _ ≤ 2 * (2 * j) := Nat.mul_le_mul_left 2 (ih j hlt)
    · rw [Nat.totient_two_mul_of_odd ho]
      exact Nat.mul_le_mul_left 2 (Nat.totient_le k)

/-- For an odd row and an odd prime index, the other argument is even,
which improves the bound by an additional factor of two. -/
theorem totient_root_bound_odd {n p : ℕ} (hn : n % 2 = 1)
    (hp : p ≤ n) (hpo : Odd p) :
    8 * (p.totient * (n - p).totient) ≤ n ^ 2 := by
  have hpo' := hpo
  obtain ⟨u, hu⟩ := hpo'
  have hqe : Even (n-p) := by
    rw [Nat.even_iff]
    omega
  obtain ⟨j, hj⟩ := hqe
  have ht : 2 * (n-p).totient ≤ n-p := by
    rw [show n-p = 2*j by omega]
    exact totient_double_le j
  calc
    _ = 4 * (p.totient * (2 * (n-p).totient)) := by ring
    _ ≤ 4 * (p * (n-p)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul (Nat.totient_le p) ht)
    _ ≤ _ := four_mul_part_le hp

/-- An odd prime factor of a square plus one is one modulo four. -/
theorem prime_mod_four_of_dvd_square_add_one {q b : ℕ}
    (hq : q.Prime) (hlarge : 2 < q) (hdvd : q ∣ b ^ 2 + 1) : q % 4 = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hz : (b : ZMod q) ^ 2 + 1 = 0 := by
    rw [← Nat.cast_pow, ← Nat.cast_one, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    exact hdvd
  have hne := ZMod.mod_four_ne_three_of_sq_eq_neg_one (eq_neg_of_add_eq_zero_left hz)
  obtain ⟨k,hk⟩ := hq.odd_of_ne_two (by omega)
  omega

/-- Find a surviving entry whenever a row has a rough semiprime with smallest factor r. -/
def H1 : Prop :=
  ∀ n p r q : ℕ, 10000 < n → p < n → p.Prime → n < r → 4 * r ≤ n ^ 2 →
    (n % 2 = 1 → 8 * r ≤ n ^ 2) → r.Prime → r % 4 = 1 → q.Prime → q % 4 = 1 → r < q → r * q % 16 = 1 →
    (p.totient * (n - p).totient) ^ 2 + 1 = r * q →
    ∃ a < n, a.Prime ∧ ∀ d ≤ r, d.Prime → d ≤ a.totient * (n - a).totient →
      ¬ d ∣ (a.totient * (n - a).totient) ^ 2 + 1

/-- Find a surviving entry whenever a row has a rough product of three primes
with smallest factor r. -/
def H2 : Prop :=
  ∀ n p r q s : ℕ, 10000 < n → p < n → p.Prime → n < r → 4 * r ≤ n ^ 2 →
    (n % 2 = 1 → 8 * r ≤ n ^ 2) → r.Prime → r % 4 = 1 → q.Prime → q % 4 = 1 → s.Prime → s % 4 = 1 →
    r ≤ q → q ≤ s → r * q * s % 16 = 1 → (p.totient * (n - p).totient) ^ 2 + 1 = r * q * s →
    ∃ a < n, a.Prime ∧ ∀ d ≤ r, d.Prime → d ≤ a.totient * (n - a).totient →
      ¬ d ∣ (a.totient * (n - a).totient) ^ 2 + 1

theorem main : H1 → H2 → OMA.R_OeisA233549_conjecture_2_R1_H2_R1.H2 := by
  classical
  intro htwo hthree n r hn hnr _ hr hr4 hc
  change ∀ p < n, p.Prime → ∃ d ≤ r, d.Prime ∧ d ≤ p.totient * (n - p).totient ∧
    d ∣ (p.totient * (n - p).totient) ^ 2 + 1 at hc
  change ∀ p < n, p.Prime → ∃ d ≤ r - 1, d.Prime ∧ d ≤ p.totient * (n - p).totient ∧
    d ∣ (p.totient * (n - p).totient) ^ 2 + 1
  by_contra hbad
  simp only [not_forall] at hbad
  obtain ⟨p, hpn, hp, hno⟩ := hbad
  obtain ⟨d, hdr, hdp, hdb, hdm⟩ := hc p hpn hp
  have hdeq : d = r := by
    by_contra hne
    exact hno ⟨d, by omega, hdp, hdb, hdm⟩
  subst d
  let b := p.totient * (n - p).totient
  let m := b ^ 2 + 1
  change r ≤ b at hdb
  change r ∣ m at hdm
  have hrb := (Nat.mul_le_mul_left 4 hdb).trans (totient_root_bound hpn.le)
  have hp2 : 2 < p := by
    by_contra! h
    have hpeq : p = 2 := by have := hp.two_le; omega
    subst p
    change r ≤ (2 : ℕ).totient * (n - 2).totient at hdb
    have hv : (2 : ℕ).totient * (n - 2).totient ≤ n := by
      simpa using (Nat.totient_le (n-2)).trans (Nat.sub_le n 2)
    exact (hdb.trans hv).not_gt hnr
  have hro (h : n % 2 = 1) : 8 * r ≤ n ^ 2 :=
    (Nat.mul_le_mul_left 8 hdb).trans (totient_root_bound_odd h hpn.le
      (hp.odd_of_ne_two (by omega)))
  have hnp : 2 < n - p := by
    by_contra! h
    have hpos : 0 < n - p := Nat.sub_pos_of_lt hpn
    have hsmall : (n - p).totient ≤ 1 := by
      have hcases : n - p = 1 ∨ n - p = 2 := by omega
      rcases hcases with hcase | hcase <;> simp [hcase]
    have hbound : b ≤ n := by
      calc
        b ≤ p * 1 := Nat.mul_le_mul (Nat.totient_le p) hsmall
        _ ≤ n := by simpa using hpn.le
    exact (hdb.trans hbound).not_gt hnr
  have hm16 : m % 16 = 1 := by
    obtain ⟨u, hu⟩ := Nat.totient_even hp2
    obtain ⟨v, hv⟩ := Nat.totient_even hnp
    have he : b = 4 * (u * v) := by
      dsimp [b]
      rw [hu, hv]
      ring
    change (b ^ 2 + 1) % 16 = 1
    rw [he, show (4 * (u*v)) ^ 2 + 1 = 16 * (u*v) ^ 2 + 1 by ring]
    simp
  have hrough (q : ℕ) (hq : q.Prime) (hdvd : q ∣ m) : r ≤ q := by
    by_contra! hqsmall
    exact hno ⟨q, by omega, hq, (Nat.le_of_lt hqsmall).trans hdb, hdvd⟩
  have hmlo : r ^ 2 ≤ m := (Nat.pow_le_pow_left hdb 2).trans (Nat.le_succ _)
  have hb : b ≤ n ^ 2 := by
    have hb' : 4 * b ≤ n ^ 2 := totient_root_bound hpn.le
    omega
  have hmhi : m < r ^ 4 := by
    have h : b ^ 2 ≤ n ^ 4 := by
      rw [show n ^ 4 = (n ^ 2) ^ 2 by ring]
      exact Nat.pow_le_pow_left hb 2
    have hrn := Nat.pow_le_pow_left (show n + 1 ≤ r by omega) 4
    have hg : n ^ 4 + 1 < (n + 1) ^ 4 := by
      have hn' : 0 < n := by omega
      nlinarith only [hn', Nat.zero_le (n ^ 2), Nat.zero_le (n ^ 3)]
    exact (Nat.succ_le_succ h).trans_lt (hg.trans_le hrn)
  have hmod (q : ℕ) (hq : q.Prime) (hqr : r ≤ q) (hdvd : q ∣ m) : q % 4 = 1 :=
    prime_mod_four_of_dvd_square_add_one hq (by omega) hdvd
  have noSurvivor (a : ℕ) (han : a < n) (hap : a.Prime)
      (h : ∀ d ≤ r, d.Prime → d ≤ a.totient * (n - a).totient →
        ¬ d ∣ (a.totient * (n - a).totient) ^ 2 + 1) : False := by
    obtain ⟨u, hur, hup, hua, hud⟩ := hc a han hap
    exact h u hur hup hua hud
  rcases split_rough_multiple (by omega) hdm hmlo hmhi hrough with
      ⟨q,hq,hqr,heq⟩ | ⟨q,s,hq,hs,hqr,hqs,heq⟩
  · have hqmod := hmod q hq hqr (heq ▸ dvd_mul_left q r)
    have hstrict : r < q := by
      by_contra! h
      have hneq : r = q := le_antisymm hqr h
      have hrpos : 0 < r := hr.pos
      have heq' : b ^ 2 + 1 = r ^ 2 := by
        change m = r ^ 2
        simpa only [← hneq, pow_two] using heq
      have hle := Nat.pow_le_pow_left hdb 2
      omega
    obtain ⟨a,han,hap,h⟩ := htwo n p r q hn hpn hp hnr hrb hro hr hr4 hq hqmod hstrict (heq ▸ hm16) heq
    exact noSurvivor a han hap h
  · have hqmod := hmod q hq hqr (heq ▸ dvd_mul_of_dvd_left (dvd_mul_left q r) s)
    have hsmod := hmod s hs (hqr.trans hqs) (heq ▸ dvd_mul_left s (r * q))
    obtain ⟨a,han,hap,h⟩ :=
      hthree n p r q s hn hpn hp hnr hrb hro hr hr4 hq hqmod hs hsmod hqr hqs (heq ▸ hm16) heq
    exact noSurvivor a han hap h

end OMA.R_OeisA233549_conjecture_2_R1_H2_R1_H2_R1
