import OMAStatements.S_oeis_a073411
import Mathlib.Tactic

/-!
For an odd semiprime `x = a * b` with primes `a`, `b` the cototient minus one is
`a + b - 2` when `a ≠ b` and `a - 1` when `a = b`. Hence the sequence contains
`k` exactly when `k + 1` is prime or `k + 2` is a sum of two distinct odd primes.
Goldbach supplies `k + 2 = p + q`; the only case it does not settle is `p = q`,
i.e. `k + 2 = 2 * p` with `p` prime. Then `k + 1 = 2 * p - 1`, and if that is
prime we are done by the prime square `(2 * p - 1) ^ 2`; if `k - 1 = 2 * p - 3`
or `k - 3 = 2 * p - 5` is prime we are done by `3 * (k - 1)` or `5 * (k - 3)`.
What remains are primes `r = p > 5` for which `2 * r - 1` and `2 * r - 3` (or
`2 * r - 3` and `2 * r - 5`) are composite; those are isolated as `H1` and `H2`,
split by `r % 3`. The third of the three numbers is divisible by 3 in each class,
so it never needs to be assumed.
-/

namespace OMA.R_oeis_a073411_R2

open OMA.S_oeis_a073411

/-- Primes `r ≡ 1` mod 3: a distinct prime decomposition of `2 * r` once
`2 * r - 1` and `2 * r - 3` are known composite (`2 * r - 5` is divisible by 3). -/
def H1 : Prop :=
  ∀ r : ℕ, r.Prime → 5 < r → r % 3 = 1 → ¬ (2 * r - 1).Prime → ¬ (2 * r - 3).Prime →
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * r

/-- Primes `r ≡ 2` mod 3: a distinct prime decomposition of `2 * r` once
`2 * r - 3` and `2 * r - 5` are known composite (`2 * r - 1` is divisible by 3). -/
def H2 : Prop :=
  ∀ r : ℕ, r.Prime → 5 < r → r % 3 = 2 → ¬ (2 * r - 3).Prime → ¬ (2 * r - 5).Prime →
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * r

lemma value_sq {s : ℕ} (hs : s.Prime) (hso : Odd s) :
    IsOddSemiprime (s * s) ∧ s * s - Nat.totient (s * s) - 1 = s - 1 := by
  constructor
  · exact ⟨hso.mul hso, s, s, hs, hs, rfl⟩
  · have hφ : Nat.totient (s * s) = s * (s - 1) := by
      rw [Nat.totient_mul_of_prime_of_dvd hs (dvd_refl s), Nat.totient_prime hs]
    have hmul : s * (s - 1) = s * s - s := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    rw [hφ, hmul]
    have hs1 : 1 ≤ s := le_of_lt hs.one_lt
    have hsle : s ≤ s * s := by simpa using Nat.mul_le_mul_left s hs1
    rw [Nat.sub_sub_self hsle]

lemma value_mul {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hne : a ≠ b)
    (hoa : Odd a) (hob : Odd b) :
    IsOddSemiprime (a * b) ∧ a * b - Nat.totient (a * b) - 1 = a + b - 2 := by
  constructor
  · exact ⟨hoa.mul hob, a, b, ha, hb, rfl⟩
  · have hcop : a.Coprime b := (Nat.coprime_primes ha hb).mpr hne
    have hφ : Nat.totient (a * b) = (a - 1) * (b - 1) := by
      rw [Nat.totient_mul hcop, Nat.totient_prime ha, Nat.totient_prime hb]
    have ha1 : 1 ≤ a := le_of_lt ha.one_lt
    have hb1 : 1 ≤ b := le_of_lt hb.one_lt
    have hlin : a + b - 1 = (a - 1) + (b - 1) + 1 := by omega
    have hsum : (a - 1) * (b - 1) + (a + b - 1) = a * b := by
      rw [hlin]
      have hring : (a - 1) * (b - 1) + ((a - 1) + (b - 1) + 1) = ((a - 1) + 1) * ((b - 1) + 1) := by ring
      rw [hring]
      have ha' : (a - 1) + 1 = a := by omega
      have hb' : (b - 1) + 1 = b := by omega
      rw [ha', hb']
    have hkey : a * b - (a - 1) * (b - 1) = a + b - 1 := by omega
    rw [hφ, hkey]
    have ha2 : 2 ≤ a := ha.two_le
    have hb2 : 2 ≤ b := hb.two_le
    omega

lemma odd_of_prime_sum_even {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hne : a ≠ b)
    (hev : Even (a + b)) : Odd a ∧ Odd b := by
  have hmod : (a + b) % 2 = 0 := Nat.even_iff.mp hev
  have ha' := ha.eq_two_or_odd
  have hb' := hb.eq_two_or_odd
  have ha1 : a % 2 = 1 := by omega
  have hb1 : b % 2 = 1 := by omega
  exact ⟨Nat.odd_iff.mpr ha1, Nat.odd_iff.mpr hb1⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a073411.main := by
  intro h1 h2 gold k hk he
  have hEven2 : Even 2 := ⟨1, rfl⟩
  have hEvenS : Even (k + 2) := he.add hEven2
  obtain ⟨p, q, hp, hq, hsum⟩ := gold (k + 2) (by omega) hEvenS
  by_cases hpq : p = q
  · have hk2 : k + 2 = 2 * p := by omega
    have hk1 : k + 1 = 2 * p - 1 := by omega
    have hkm1 : k - 1 = 2 * p - 3 := by omega
    have hkm3 : k - 3 = 2 * p - 5 := by omega
    by_cases hA : (k + 1).Prime
    · obtain ⟨hx, hv⟩ := value_sq hA he.add_one
      exact ⟨(k + 1) * (k + 1), hx, by rw [hv]; omega⟩
    · by_cases hB : (k - 1).Prime
      · have hne31 : 3 ≠ k - 1 := by
          intro h
          have hk4 : k = 4 := by omega
          exact hA (by rw [hk4]; norm_num)
        have hodd : Odd (k - 1) := by
          rw [Nat.odd_iff]
          have hkmod : k % 2 = 0 := Nat.even_iff.mp he
          omega
        obtain ⟨hx, hv⟩ := value_mul (by norm_num : (3 : ℕ).Prime) hB hne31 ⟨1, rfl⟩ hodd
        exact ⟨3 * (k - 1), hx, by rw [hv]; omega⟩
      · by_cases hC : (k - 3).Prime
        · have hne53 : 5 ≠ k - 3 := by
            intro h
            have hk8 : k = 8 := by omega
            exact hB (by rw [hk8]; norm_num)
          have hodd : Odd (k - 3) := by
            rw [Nat.odd_iff]
            have hkmod : k % 2 = 0 := Nat.even_iff.mp he
            have hkne2 : k ≠ 2 := by
              intro h
              exact hA (by rw [h]; norm_num)
            omega
          obtain ⟨hx, hv⟩ := value_mul (by norm_num : (5 : ℕ).Prime) hC hne53 ⟨2, rfl⟩ hodd
          exact ⟨5 * (k - 3), hx, by rw [hv]; omega⟩
        · have hA' : ¬ (2 * p - 1).Prime := by rw [← hk1]; exact hA
          have hB' : ¬ (2 * p - 3).Prime := by rw [← hkm1]; exact hB
          have hC' : ¬ (2 * p - 5).Prime := by rw [← hkm3]; exact hC
          have hp2 : p ≠ 2 := by
            intro h
            have hk2v : k = 2 := by omega
            exact hA (by rw [hk2v]; norm_num)
          have hp3 : p ≠ 3 := by
            intro h
            have hk4v : k = 4 := by omega
            exact hA (by rw [hk4v]; norm_num)
          have hp5ne : p ≠ 5 := by
            intro h
            have hk8v : k = 8 := by omega
            exact hB (by rw [hk8v]; norm_num)
          have hp_odd : p % 2 = 1 := by
            have := (hp.eq_two_or_odd').resolve_left hp2
            rwa [Nat.odd_iff] at this
          have hp5 : 5 < p := by
            have hp2le : 2 ≤ p := hp.two_le
            omega
          have hmod : p % 3 = 1 ∨ p % 3 = 2 := by
            have hlt : p % 3 < 3 := Nat.mod_lt p (by norm_num)
            have hne0 : p % 3 ≠ 0 := by
              intro h
              have hdvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
              have hp3' : 3 = p := (Nat.dvd_prime_two_le hp (by norm_num : 2 ≤ 3)).mp hdvd
              omega
            omega
          rcases hmod with hm | hm
          · obtain ⟨a, b, ha, hb, hoa, hob, hab, hsumab⟩ := h1 p hp hp5 hm hA' hB'
            obtain ⟨hx, hv⟩ := value_mul ha hb hab hoa hob
            exact ⟨a * b, hx, by rw [hv]; omega⟩
          · obtain ⟨a, b, ha, hb, hoa, hob, hab, hsumab⟩ := h2 p hp hp5 hm hB' hC'
            obtain ⟨hx, hv⟩ := value_mul ha hb hab hoa hob
            exact ⟨a * b, hx, by rw [hv]; omega⟩
  · have hEvenPQ : Even (p + q) := by rw [← hsum]; exact hEvenS
    obtain ⟨hoa, hob⟩ := odd_of_prime_sum_even hp hq hpq hEvenPQ
    obtain ⟨hx, hv⟩ := value_mul hp hq hpq hoa hob
    exact ⟨p * q, hx, by rw [hv]; omega⟩

end OMA.R_oeis_a073411_R2
