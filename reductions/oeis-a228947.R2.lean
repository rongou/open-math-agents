-- Reduction oeis-a228947.R2 of A228947: a(n) = sigma(n) - phi(n) - n.
-- Credit: @hafidh561
-- H3 is R1's H3 restricted to `15 ∤ m`; the excluded family is proved outright by `no_fifteen`.
-- (This file re-derives R1's reduction of the other cases so that it can use `no_fifteen`.)
import OMAStatements.S_oeis_a228947
import Mathlib

namespace OMA.R_oeis_a228947_R2

open OMA.S_oeis_a228947 ArithmeticFunction

def H1 : Prop := ∀ m : ℕ, Odd m → m.primeFactors.card = 2 →
  ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

def H2 : Prop := ∀ m : ℕ, Odd m → m.primeFactors.card = 3 →
  ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

def H3 : Prop := ∀ m : ℕ, Odd m → 4 ≤ m.primeFactors.card → ¬ 15 ∣ m →
  ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

/-- `φ(m^2) = m φ(m)`. -/
lemma totient_sq (m : ℕ) : Nat.totient (m ^ 2) = m * Nat.totient m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    simp
  have key := Nat.totient_gcd_mul_totient_mul m m
  rw [Nat.gcd_self] at key
  have hpos : 0 < Nat.totient m := Nat.totient_pos.2 h
  rw [sq]
  have : Nat.totient m * Nat.totient (m * m) = Nat.totient m * (m * Nat.totient m) := by
    rw [key]
    ring
  exact Nat.eq_of_mul_eq_mul_left hpos this



/-! ### Bounds on `σ` of a prime square power -/

lemma three_bound (a : ℕ) (ha : 1 ≤ a) : 13 * 3 ^ (2 * a) ≤ 9 * sigma 1 (3 ^ (2 * a)) := by
  have h2 : 2 ≤ 2 * a := by omega
  rw [sigma_one_apply_prime_pow Nat.prime_three]
  have hsplit : 2 * a + 1 = (2 * a - 2) + 1 + 1 + 1 := by omega
  rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  have e3 : 3 ^ (2 * a) = 9 * 3 ^ (2 * a - 2) := by
    rw [show 2 * a = (2 * a - 2) + 2 by omega, pow_add]
    norm_num
    ring
  have e1 : 3 ^ (2 * a - 2 + 1) = 3 * 3 ^ (2 * a - 2) := by
    rw [pow_succ]
    ring
  have e2 : 3 ^ (2 * a - 2 + 1 + 1) = 9 * 3 ^ (2 * a - 2) := by
    rw [pow_succ, pow_succ]
    ring
  nlinarith [Nat.zero_le (∑ i ∈ Finset.range (2 * a - 2), (3:ℕ) ^ i)]

lemma five_bound (b : ℕ) (hb : 1 ≤ b) : 31 * 5 ^ (2 * b) ≤ 25 * sigma 1 (5 ^ (2 * b)) := by
  have h2 : 2 ≤ 2 * b := by omega
  rw [sigma_one_apply_prime_pow Nat.prime_five]
  have hsplit : 2 * b + 1 = (2 * b - 2) + 1 + 1 + 1 := by omega
  rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  have e3 : 5 ^ (2 * b) = 25 * 5 ^ (2 * b - 2) := by
    rw [show 2 * b = (2 * b - 2) + 2 by omega, pow_add]
    norm_num
    ring
  have e1 : 5 ^ (2 * b - 2 + 1) = 5 * 5 ^ (2 * b - 2) := by
    rw [pow_succ]
    ring
  have e2 : 5 ^ (2 * b - 2 + 1 + 1) = 25 * 5 ^ (2 * b - 2) := by
    rw [pow_succ, pow_succ]
    ring
  nlinarith [Nat.zero_le (∑ i ∈ Finset.range (2 * b - 2), (5:ℕ) ^ i)]

/-! ### `15 ∣ m` is impossible -/

lemma decompose {m : ℕ} (hm0 : m ≠ 0) (h15 : 15 ∣ m) :
    ∃ a b N : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ ¬ 3 ∣ N ∧ ¬ 5 ∣ N ∧ m = 3^a * (5^b * N) := by
  obtain ⟨a, M, h3M, hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 3 (by norm_num)
  have hM0 : M ≠ 0 := by rintro rfl; rw [mul_zero] at hm; exact hm0 hm
  have ha : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · exfalso
      have h3m : (3:ℕ) ∣ M := by
        rw [h, pow_zero, one_mul] at hm
        rw [← hm]
        exact dvd_trans (by norm_num : (3:ℕ) ∣ 15) h15
      exact h3M h3m
    · exact h
  have h5M : (5:ℕ) ∣ M := by
    have h5' : (5:ℕ) ∣ 3^a * M := by
      rw [← hm]
      exact dvd_trans (by norm_num : (5:ℕ) ∣ 15) h15
    refine Nat.Coprime.dvd_of_dvd_mul_left ?_ h5'
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr (by
      intro hd
      have := Nat.prime_five.dvd_of_dvd_pow hd
      norm_num at this)
  obtain ⟨b, N, h5N, hM⟩ := Nat.exists_eq_pow_mul_and_not_dvd hM0 5 (by norm_num)
  have hb : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · exfalso
      have : (5:ℕ) ∣ N := by
        rw [h, pow_zero, one_mul] at hM
        rw [← hM]
        exact h5M
      exact h5N this
    · exact h
  have h3N : ¬ 3 ∣ N := by
    intro hd
    exact h3M (by rw [hM]; exact dvd_mul_of_dvd_right hd _)
  exact ⟨a, b, N, ha, hb, h3N, h5N, by rw [hm, hM]⟩

lemma totient_fifteen {m : ℕ} (hm0 : m ≠ 0) (h15 : 15 ∣ m) : 15 * Nat.totient m ≤ 8 * m := by
  obtain ⟨a, b, N, ha, hb, h3N, h5N, hm'⟩ := decompose hm0 h15
  have hc3N : Nat.Coprime 3 N := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3N
  have hc5N : Nat.Coprime 5 N := (Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr h5N
  have hc35 : Nat.Coprime 3 (5^b) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by
    intro hd
    have := Nat.prime_three.dvd_of_dvd_pow hd
    norm_num at this)
  have hc3M' : Nat.Coprime 3 (5^b * N) := Nat.Coprime.mul_right hc35 hc3N
  have hcopM : Nat.Coprime (3^a) (5^b * N) := hc3M'.pow_left a
  have hcopN : Nat.Coprime (5^b) N := hc5N.pow_left b
  have hφM : Nat.totient (5^b * N) = Nat.totient (5^b) * Nat.totient N :=
    Nat.totient_mul hcopN
  have hφm : Nat.totient m = Nat.totient (3^a) * Nat.totient (5^b * N) := by
    rw [hm']
    exact Nat.totient_mul hcopM
  have hφ3 : Nat.totient (3^a) = 2 * 3^(a-1) := by
    rw [Nat.totient_prime_pow Nat.prime_three (by omega)]
    rw [show (3 - 1 : ℕ) = 2 by norm_num]
    ring
  have hφ5 : Nat.totient (5^b) = 4 * 5^(b-1) := by
    rw [Nat.totient_prime_pow Nat.prime_five (by omega)]
    rw [show (5 - 1 : ℕ) = 4 by norm_num]
    ring
  have hφN : Nat.totient N ≤ N := Nat.totient_le N
  have e3 : (3:ℕ)^a = 3 * 3^(a-1) := by
    obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
    rw [pow_succ]
    simp only [Nat.add_sub_cancel]
    ring
  have e5 : (5:ℕ)^b = 5 * 5^(b-1) := by
    obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
    rw [pow_succ]
    simp only [Nat.add_sub_cancel]
    ring
  have key : Nat.totient m = 8 * (3^(a-1) * (5^(b-1) * Nat.totient N)) := by
    rw [hφm, hφM, hφ3, hφ5]
    ring
  have key2 : m = 15 * (3^(a-1) * (5^(b-1) * N)) := by
    rw [hm', e3, e5]
    ring
  calc 15 * Nat.totient m = 15 * (8 * (3^(a-1) * (5^(b-1) * Nat.totient N))) := by rw [key]
    _ = 8 * (15 * (3^(a-1) * (5^(b-1) * Nat.totient N))) := by ring
    _ ≤ 8 * (15 * (3^(a-1) * (5^(b-1) * N))) := by
        gcongr
    _ = 8 * m := by rw [key2]

lemma sigma_fifteen {m : ℕ} (hm0 : m ≠ 0) (h15 : 15 ∣ m) : 403 * m ^ 2 ≤ 225 * sigma 1 (m ^ 2) := by
  obtain ⟨a, b, N, ha, hb, h3N, h5N, hm'⟩ := decompose hm0 h15
  have hc3N : Nat.Coprime 3 N := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3N
  have hc5N : Nat.Coprime 5 N := (Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr h5N
  have hc35 : Nat.Coprime 3 (5^b) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by
    intro hd
    have := Nat.prime_three.dvd_of_dvd_pow hd
    norm_num at this)
  have hc3M' : Nat.Coprime 3 (5^b * N) := Nat.Coprime.mul_right hc35 hc3N
  have hcopM : Nat.Coprime (3^a) (5^b * N) := hc3M'.pow_left a
  have hcopN : Nat.Coprime (5^b) N := hc5N.pow_left b
  have hm2 : m ^ 2 = 3^(2*a) * (5^b * N)^2 := by
    rw [hm', mul_pow, ← pow_mul]
    rw [show a * 2 = 2 * a by ring]
  have hσm : sigma 1 (m ^ 2) = sigma 1 (3^(2*a)) * sigma 1 ((5^b * N)^2) := by
    rw [hm2]
    exact isMultiplicative_sigma.map_mul_of_coprime (Nat.Coprime.pow (2*a) 2 hc3M')
  have hq : (5^b * N)^2 = 5^(2*b) * N^2 := by
    rw [mul_pow, ← pow_mul]
    rw [show b * 2 = 2 * b by ring]
  have hσq : sigma 1 ((5^b * N)^2) = sigma 1 (5^(2*b)) * sigma 1 (N^2) := by
    rw [hq]
    exact isMultiplicative_sigma.map_mul_of_coprime (Nat.Coprime.pow (2*b) 2 hc5N)
  have hN : N^2 ≤ sigma 1 (N^2) := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have h1 := three_bound a ha
  have h2 := five_bound b hb
  have hm2' : m ^ 2 = 3^(2*a) * (5^(2*b) * N^2) := by
    rw [hm2, hq]
  calc 403 * m ^ 2 = (13 * 3^(2*a)) * (31 * 5^(2*b)) * (N^2) := by rw [hm2']; ring
    _ ≤ (9 * sigma 1 (3^(2*a))) * (25 * sigma 1 (5^(2*b))) * (sigma 1 (N^2)) := by
        gcongr
    _ = 225 * (sigma 1 (3^(2*a)) * (sigma 1 (5^(2*b)) * sigma 1 (N^2))) := by ring
    _ = 225 * sigma 1 (m ^ 2) := by rw [hσm, hσq]

lemma no_fifteen {m : ℕ} (hm0 : m ≠ 0) (h15 : 15 ∣ m) :
    sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2) := by
  have hσ := sigma_fifteen hm0 h15
  have hφ := totient_fifteen hm0 h15
  have hφ' : 15 * (m * Nat.totient m) ≤ 8 * m ^ 2 := by
    have h := Nat.mul_le_mul_right m hφ
    nlinarith [h]
  have htot : Nat.totient (m ^ 2) = m * Nat.totient m := totient_sq m
  have hm2 : (0:ℕ) < m ^ 2 := pow_pos (Nat.pos_of_ne_zero hm0) 2
  intro heq
  rw [htot] at heq
  nlinarith [hσ, hφ']

/-- `φ (2 k) ≤ k`. -/
lemma totient_two_mul_le (k : ℕ) : Nat.totient (2 * k) ≤ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases Nat.even_or_odd k with ⟨j, hj⟩ | hk
    · rcases Nat.eq_zero_or_pos j with h0 | hpos
      · subst h0
        simp at hj
        subst hj
        simp
      · have h2 : 2 ∣ 2 * j := dvd_mul_right 2 j
        have hk : k = 2 * j := by omega
        rw [hk, Nat.totient_mul_of_prime_of_dvd Nat.prime_two h2]
        have := ih j (by omega)
        omega
    · have hc : Nat.Coprime 2 k := Nat.coprime_two_left.mpr hk
      rw [Nat.totient_mul hc, Nat.totient_two, one_mul]
      exact Nat.totient_le k

/-- Even `n ≥ 4`: `a n > 0`. -/
lemma a_pos_of_even {n : ℕ} (he : Even n) (h4 : 4 ≤ n) : 0 < a n := by
  obtain ⟨k, rfl⟩ := he
  have hk : 2 ≤ k := by omega
  have hsig : 1 + k + (k + k) ≤ sigma 1 (k + k) := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have hsub : ({1, k} : Finset ℕ) ⊆ (k + k).properDivisors := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rw [Nat.mem_properDivisors]
      rcases hd with rfl | rfl
      · exact ⟨one_dvd _, by omega⟩
      · exact ⟨⟨2, by ring⟩, by omega⟩
    have h1k : (1 : ℕ) ≠ k := by omega
    have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hsub
    rw [Finset.sum_pair h1k] at hle
    omega
  have hphi : Nat.totient (k + k) ≤ k := by
    have := totient_two_mul_le k
    rwa [two_mul] at this
  unfold a
  push_cast
  omega

/-- For odd `n` that is not a square, `σ n` is even: the divisors pair up as `d, n / d`. -/
lemma sigma_even_of_odd_nonsq {n : ℕ} (hn : Odd n) (hsq : ∀ m, m * m ≠ n) :
    Even (sigma 1 n) := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hn) ⟨0, rfl⟩
  rw [sigma_one_apply, ← ZMod.natCast_eq_zero_iff_even, Nat.cast_sum]
  refine Finset.sum_involution (fun d _ => n / d) ?_ ?_ ?_ ?_
  · intro d hd
    have hd' := Nat.mem_divisors.mp hd
    have hodd_d : Odd d := Odd.of_dvd_nat hn hd'.1
    have hodd_q : Odd (n / d) := Odd.of_dvd_nat hn (Nat.div_dvd_of_dvd hd'.1)
    rw [(ZMod.natCast_eq_one_iff_odd).mpr hodd_d, (ZMod.natCast_eq_one_iff_odd).mpr hodd_q]
    decide
  · intro d hd _ heq
    have hd' := Nat.mem_divisors.mp hd
    apply hsq d
    calc d * d = d * (n / d) := by rw [heq]
      _ = n := Nat.mul_div_cancel' hd'.1
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, hn0⟩
  · intro d hd
    exact Nat.div_div_self (Nat.mem_divisors.mp hd).1 hn0

/-- Odd `n ≥ 3` that is not a square: `a n` is odd. -/
lemma a_ne_zero_of_odd_nonsq {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) (hsq : ∀ m, m * m ≠ n) :
    a n ≠ 0 := by
  obtain ⟨x, hx⟩ := sigma_even_of_odd_nonsq hn hsq
  obtain ⟨y, hy⟩ := Nat.totient_even (by omega : 2 < n)
  obtain ⟨z, hz⟩ := hn
  unfold a
  rw [hx, hy, hz]
  push_cast
  omega

lemma geom_two {p : ℕ} (hp : 3 ≤ p) (k : ℕ) : 2 * (∑ i ∈ Finset.range k, p ^ i) + 1 ≤ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
    nlinarith

/-- Odd prime powers: `σ (p ^ k) < p ^ k + φ (p ^ k)`. -/
lemma a_neg_prime_pow {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 0 < k) : a (p ^ k) < 0 := by
  have h3 : 3 ≤ p := by
    have := hp.two_le
    omega
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hs : sigma 1 (p ^ (j + 1)) = (∑ i ∈ Finset.range j, p ^ i) + p ^ j + p ^ (j + 1) := by
    rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ]
  have ht : Nat.totient (p ^ (j + 1)) = p ^ j * (p - 1) := by
    rw [Nat.totient_prime_pow hp (by omega)]
    simp
  have hg := geom_two h3 j
  have h2 : p ^ j * 2 ≤ p ^ j * (p - 1) := Nat.mul_le_mul_left _ (by omega)
  have hnat : sigma 1 (p ^ (j + 1)) < p ^ (j + 1) + Nat.totient (p ^ (j + 1)) := by
    rw [hs, ht]
    omega
  unfold a
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a228947.main := by
  intro hH1 hH2 hH3 n hn
  constructor
  · intro ha
    by_contra hne
    have key : sigma 1 n = n + Nat.totient n := by
      unfold a at ha
      omega
    rcases Nat.even_or_odd n with he | ho
    · have h4 : 4 ≤ n := by
        obtain ⟨k, hk⟩ := he
        omega
      have := a_pos_of_even he h4
      omega
    · by_cases h1n : n = 1
      · subst h1n
        have : a 1 = -1 := by decide
        omega
      · have h3 : 3 ≤ n := by
          obtain ⟨k, hk⟩ := ho
          omega
        by_cases hsq : ∀ m, m * m ≠ n
        · exact a_ne_zero_of_odd_nonsq ho h3 hsq ha
        · push Not at hsq
          obtain ⟨m, hm⟩ := hsq
          have hmo : Odd m := (Nat.odd_mul.mp (hm ▸ ho)).1
          have hn2 : m ^ 2 = n := by rw [← hm]; ring
          rcases Nat.lt_or_ge m.primeFactors.card 2 with hlt | hge
          · rcases Nat.lt_or_ge m.primeFactors.card 1 with h0 | h1c
            · have h0' : m.primeFactors.card = 0 := by omega
              rw [Finset.card_eq_zero, Nat.primeFactors_eq_empty] at h0'
              rcases h0' with rfl | rfl
              · omega
              · omega
            · have hc1 : m.primeFactors.card = 1 := by omega
              obtain ⟨p, k, hp, hk, hpk⟩ :=
                (isPrimePow_nat_iff m).mp (isPrimePow_iff_card_primeFactors_eq_one.mpr hc1)
              have hp2 : p ≠ 2 := by
                rintro rfl
                rw [← hpk] at hmo
                exact (Nat.not_even_iff_odd.mpr hmo) ((Nat.even_pow' (by omega)).mpr even_two)
              have hn' : n = p ^ (2 * k) := by rw [← hn2, ← hpk]; ring
              have := a_neg_prime_pow hp hp2 (by omega : 0 < 2 * k)
              rw [← hn'] at this
              omega
          · rcases Nat.lt_or_ge m.primeFactors.card 4 with h3c | h4c
            · rcases Nat.lt_or_ge m.primeFactors.card 3 with h2c | h3c'
              · apply hH1 m hmo (by omega)
                rw [hn2]
                exact key
              · apply hH2 m hmo (by omega)
                rw [hn2]
                exact key
            · by_cases h15 : 15 ∣ m
              · have hm0 : m ≠ 0 := by
                  rintro rfl
                  exact (by decide : ¬ Odd (0:ℕ)) hmo
                apply no_fifteen hm0 h15
                rw [hn2]
                exact key
              · apply hH3 m hmo h4c h15
                rw [hn2]
                exact key
  · rintro rfl
    decide

end OMA.R_oeis_a228947_R2
