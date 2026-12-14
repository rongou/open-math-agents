import OMAStatements.S_mo_331984

/-!
# Bounded totient divisibility from Goldbach partitions and cototients

Write a cototient as the difference between a positive integer and its totient.
A Goldbach partition of `m + 1` into distinct primes gives a cototient preimage
of `m`, namely the product of the two primes. Every cototient preimage of
`m > 1` lies below or at `m²`, with equality precisely at prime squares.
More generally, the offsets contributed by moduli supported on two distinct primes
`a,b` are exactly `a^i * b^j * (a+b-1)` for equality witnesses. Their elementary
construction leaves an unbounded inverse problem at the exceptional diagonal
Goldbach partitions. Doubling an offset preserves bounded totient divisibility.
-/

namespace OMA.R_mo_331984_R1

/-- Binary Goldbach, allowing a repeated prime. -/
def H1 : Prop :=
  ∀ s : ℕ, 4 ≤ s → Even s → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s = p + q

/-- At a diagonal Goldbach partition, it suffices to find an unbounded cototient
preimage when the predecessor lies outside the one-prime and two-prime families. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime →
    (¬ ∃ a b i j : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧
      2 * p - 1 = a ^ i * b ^ j * (a + b - 1)) →
    (¬ ∃ q e : ℕ, q.Prime ∧ 0 < e ∧ 2 * p - 1 = q ^ e) →
    ∃ x : ℕ, x = (2 * p - 1) + x.totient

/-- The multiples of a prime divisor account for at least its cofactor
among the nonunits. -/
theorem totient_add_cofactor_le {p : ℕ} (hp : p.Prime) (q : ℕ) :
    (p * q).totient + q ≤ p * q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases hz : q = 0
    · simp [hz]
    by_cases hd : p ∣ q
    · obtain ⟨k, hk⟩ := hd
      have hkpos : 0 < k := by by_contra! h; simp_all
      have hlt : k < q := by
        rw [hk]
        nlinarith [Nat.mul_le_mul_right k hp.two_le]
      have h := Nat.mul_le_mul_left p (ih k hlt)
      rw [Nat.totient_mul_of_prime_of_dvd hp (show p ∣ q from ⟨k, hk⟩), hk]
      simpa only [Nat.mul_add, Nat.mul_assoc] using h
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp hd]
      obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
      rw [ha, Nat.succ_sub_one]
      nlinarith [Nat.mul_le_mul_left a (Nat.totient_le q)]

/-- Every preimage of a cototient larger than one obeys the quadratic bound.
At the endpoint the offset itself is prime. -/
theorem cototient_bound {m x : ℕ} (hm : 1 < m) (hx : x = m + x.totient) :
    x ≤ m ^ 2 ∧ (x = m ^ 2 → m.Prime) := by
  have hx1 : 1 < x := by omega
  have hcomp : ¬ x.Prime := by
    intro hp
    have ht := Nat.totient_prime hp
    omega
  let p := x.minFac
  let q := x / p
  have hp : p.Prime := Nat.minFac_prime (by omega : x ≠ 1)
  have hpq : p * q = x := Nat.mul_div_cancel' (Nat.minFac_dvd x)
  have horder : p ≤ q := Nat.minFac_le_div (by omega) hcomp
  have ht := totient_add_cofactor_le hp q
  rw [hpq] at ht
  have hqm : q ≤ m := by omega
  have hpm := horder.trans hqm
  constructor
  · simpa only [← hpq, pow_two] using Nat.mul_le_mul hpm hqm
  · intro he
    have heq : p = m := by
      by_contra! hn
      have hs : p * q < m * m :=
        calc p * q ≤ p * m := Nat.mul_le_mul_left p hqm
             _ < m * m := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      rw [hpq, he, pow_two] at hs
      omega
    rwa [← heq]

/-- Every prime power has an explicit cototient preimage. -/
theorem prime_power_preimage {p : ℕ} (hp : p.Prime) (e : ℕ) :
    p ^ (e + 1) = p ^ e + (p ^ (e + 1)).totient := by
  rw [Nat.totient_prime_pow_succ hp, pow_succ]
  have h := Nat.sub_add_cancel (show 1 ≤ p by have := hp.two_le; omega)
  calc
    p ^ e * p = p ^ e * ((p - 1) + 1) := by rw [h]
    _ = _ := by ring

/-- Equality in the quadratic bound occurs for precisely the prime offsets. -/
theorem endpoint_iff_prime {m : ℕ} (hm : 1 < m) :
    m ^ 2 = m + (m ^ 2).totient ↔ m.Prime := by
  constructor
  · intro h
    exact (cototient_bound hm h).2 rfl
  · intro hp
    simpa using prime_power_preimage hp 1

/-- A partition into distinct primes gives a preimage with two prime factors. -/
theorem prime_pair_preimage {m p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hs : m + 1 = p + q) :
    p * q = m + (p * q).totient := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).2 hne),
    Nat.totient_prime hp, Nat.totient_prime hq]
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
  rw [ha, hb, Nat.succ_sub_one, Nat.succ_sub_one]
  rw [ha, hb] at hs
  nlinarith

/-- The cototient offsets for a modulus with two distinct prime factors have
an exact parametrization, including arbitrary positive exponents. -/
theorem two_prime_offset_iff {m p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (i j : ℕ) :
    p ^ (i + 1) * q ^ (j + 1) = m + (p ^ (i + 1) * q ^ (j + 1)).totient ↔
      m = p ^ i * q ^ j * (p + q - 1) := by
  have hsum : (p + q - 1) + 1 = p + q := by have := hp.two_le; omega
  have hbase := prime_pair_preimage hp hq hne hsum
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).2 hne),
    Nat.totient_prime hp, Nat.totient_prime hq] at hbase
  rw [Nat.totient_mul (Nat.coprime_pow_primes _ _ hp hq hne),
    Nat.totient_prime_pow_succ hp, Nat.totient_prime_pow_succ hq, pow_succ, pow_succ]
  have heq : p ^ i * p * (q ^ j * q) =
      p ^ i * q ^ j * (p + q - 1) + p ^ i * (p - 1) * (q ^ j * (q - 1)) := by
    calc
      _ = (p ^ i * q ^ j) * (p * q) := by ring
      _ = _ := by rw [hbase]; ring
  omega

/-- The offset bound in the inverse cototient problem is automatic. -/
theorem bounded_preimage_iff {m : ℕ} (hm : 1 < m) :
    (∃ x : ℕ, x = m + x.totient) ↔
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ m ^ 2 - m ∧ (m + n).totient = n := by
  constructor
  · rintro ⟨x, hx⟩
    have hb := (cototient_bound hm hx).1
    have ht := Nat.totient_pos.mpr (show 0 < x by omega)
    exact ⟨x.totient, ht, by omega, by rw [← hx]⟩
  · rintro ⟨n, _, _, hn⟩
    exact ⟨m + n, by rw [hn]⟩

/-- Bounded witnesses lift through doubling even when the original totient
is a proper divisor of the witness. -/
theorem double_witness {m : ℕ}
    (h : ∃ n : ℕ, 1 ≤ n ∧ n ≤ m ^ 2 - m ∧ (m + n).totient ∣ n) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ (2 * m) ^ 2 - 2 * m ∧ (2 * m + n).totient ∣ n := by
  obtain ⟨n, hn, hb, hd⟩ := h
  have hsum : m + n ≤ m ^ 2 := by omega
  refine ⟨2 * n, by omega, ?_, ?_⟩
  · have h := Nat.mul_le_mul_left 2 hsum
    have : 2 * m + 2 * n ≤ (2 * m) ^ 2 := by nlinarith
    omega
  · rw [← Nat.mul_add]
    rcases Nat.even_or_odd (m + n) with he | ho
    · rw [Nat.totient_two_mul_of_even he]
      exact Nat.mul_dvd_mul_left 2 hd
    · rw [Nat.totient_two_mul_of_odd ho]
      exact hd.trans (dvd_mul_left n 2)

/-- Only the diagonal partition can require the exceptional cototient hypothesis. -/
theorem odd_preimage (hg : H1) (hd : H2) {m : ℕ} (hm : 1 < m) (ho : Odd m) :
    ∃ x : ℕ, x = m + x.totient := by
  by_cases hpow : ∃ q e : ℕ, q.Prime ∧ 0 < e ∧ m = q ^ e
  · obtain ⟨q, e, hq, _, rfl⟩ := hpow
    exact ⟨_, prime_power_preimage hq e⟩
  by_cases hfamily : ∃ a b i j : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧
      m = a ^ i * b ^ j * (a + b - 1)
  · obtain ⟨a, b, i, j, ha, hb, hab, hs⟩ := hfamily
    exact ⟨_, (two_prime_offset_iff ha hb hab i j).2 hs⟩
  obtain ⟨k, hk⟩ := ho
  obtain ⟨p, q, hp, hq, hs⟩ := hg (m + 1) (by omega) ⟨k + 1, by omega⟩
  have he : p = q := by
    by_contra hn
    exact hfamily ⟨p, q, 0, 0, hp, hq, hn, by simp; omega⟩
  subst q
  have hpred : 2 * p - 1 = m := by omega
  simpa only [hpred] using hd p hp (by simpa only [hpred] using hfamily)
    (by simpa only [hpred] using hpow)

theorem main : H1 → H2 → type_of% @OMA.S_mo_331984.main := by
  intro hg hd m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    rcases Nat.even_or_odd m with he | ho
    · obtain ⟨k, hk⟩ := he
      by_cases hsmall : k = 1
      · have hm2 : m = 2 := by omega
        obtain ⟨n, hn, hb, hφ⟩ := (bounded_preimage_iff hm).1
          ⟨m ^ 2, (endpoint_iff_prime hm).2 (hm2 ▸ Nat.prime_two)⟩
        exact ⟨n, hn, hb, by rw [hφ]⟩
      · have h := double_witness (ih k (by omega) (by omega))
        simpa only [show 2 * k = m by omega] using h
    · obtain ⟨n, hn, hb, hφ⟩ := (bounded_preimage_iff hm).1 (odd_preimage hg hd hm ho)
      exact ⟨n, hn, hb, by rw [hφ]⟩

end OMA.R_mo_331984_R1
