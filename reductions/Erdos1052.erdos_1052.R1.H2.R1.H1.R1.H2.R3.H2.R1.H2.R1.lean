import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R1

/-!
Reduction of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R3.H2.R1.H2.
Establishes unique-supplier, squarefree odd-part, and seed/kernel disjointness invariants for the
z-free non-Mersenne simple odd primes R, injects new z = 5 and z = 7 self-collision exclusions, and
splits the dyadic mass sum by p % 4 = 1 (reducing to a pure cardinality bound since v2(p + 1) = 1)
versus p % 4 = 3 (where 4 * q <= p + 1 for every odd prime divisor q of p + 1).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R1_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, b, e, m =>
    if e = 0 then 1 % m
    else
      let h := powModFuel fuel b (e / 2) m
      if e % 2 = 0 then (h * h) % m
      else (((h * h) % m) * (b % m)) % m

private lemma powModFuel_eq (fuel b e m : ℕ) (h : e < 2 ^ fuel) :
    powModFuel fuel b e m = b ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0; simp [powModFuel]
  | succ f ih =>
    unfold powModFuel
    split_ifs with he0 hev
    · subst he0; simp
    · have hhalf : e / 2 < 2 ^ f := by rw [pow_succ] at h; omega
      rw [ih (e / 2) hhalf]
      have heq : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [heq, pow_add]
      exact (Nat.mul_mod _ _ _).symm
    · have hhalf : e / 2 < 2 ^ f := by rw [pow_succ] at h; omega
      rw [ih (e / 2) hhalf]
      have heq : e = e / 2 + e / 2 + 1 := by omega
      conv_rhs => rw [heq, pow_add, pow_add, pow_one]
      rw [Nat.mul_mod (b ^ (e / 2) * b ^ (e / 2)) b, Nat.mul_mod (b ^ (e / 2))]

private lemma dvd_one_add_pow_of_powMod {b e q : ℕ} (hq : 1 < q) (he : e < 2 ^ 20)
    (hpm : powModFuel 20 b e q = q - 1) : q ∣ 1 + b ^ e := by
  have h1 : b ^ e % q = q - 1 := by rw [← powModFuel_eq 20 b e q he, hpm]
  have h2 : (1 + b ^ e) % q = 0 := by
    rw [Nat.add_mod, h1, Nat.mod_eq_of_lt hq, show 1 + (q - 1) = q by omega, Nat.mod_self]
  exact Nat.dvd_of_mod_eq_zero h2

private lemma one_add_pow_dvd_of_odd_mul {z e0 e : ℕ} (h : e % (2 * e0) = e0) :
    1 + z ^ e0 ∣ 1 + z ^ e := by
  have hdiv := Nat.div_add_mod e (2 * e0)
  have he : e = e0 * (2 * (e / (2 * e0)) + 1) := by linarith
  rw [he, pow_mul]
  have hd : z ^ e0 + 1 ∣ (z ^ e0) ^ (2 * (e / (2 * e0)) + 1) + 1 := by
    simpa [one_pow] using Odd.nat_add_dvd_pow_add_pow (z ^ e0) 1 ⟨e / (2 * e0), rfl⟩
  simpa only [Nat.add_comm 1] using hd

private lemma v2_succ_eq_one_of_mod4_eq1 {p : ℕ} (hp : p % 4 = 1) :
    (p + 1).factorization 2 = 1 := by
  have h2 : 2 ∣ p + 1 := ⟨p / 2 + 1, by omega⟩
  have h4 : ¬ 2 ^ 2 ∣ p + 1 := by omega
  have hge : 1 ≤ (p + 1).factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd (by omega) h2
  have hlt : ¬ 2 ≤ (p + 1).factorization 2 := fun h =>
    h4 ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr h)
  omega

private lemma four_mul_q_le {p q : ℕ} (hp4 : p % 4 = 3) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqp : q ∣ p + 1) : 4 * q ≤ p + 1 := by
  have h4p : 4 ∣ p + 1 := ⟨p / 4 + 1, by omega⟩
  have hc2q : Nat.Coprime 2 q := (Nat.prime_two.coprime_iff_not_dvd).mpr fun hd =>
    hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hd).symm
  have hc4q : Nat.Coprime 4 q := by
    have := hc2q.pow_left 2
    simpa using this
  exact Nat.le_of_dvd (by omega) (hc4q.mul_dvd_of_dvd_of_dvd h4p hqp)

private lemma z_self_sq_excl {a e z d q r : ℕ} {P : Finset ℕ}
    (hz : z.Prime) (hP_odd : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hE : (2 ^ a + 1) * (1 + z ^ e) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * z ^ e * (∏ p ∈ P, p))
    (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ z)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrz : r ≠ z)
    (hd : d < 2 ^ 20) (hq1 : 1 < q) (hpm : powModFuel 20 z d q = q - 1)
    (hsq : r * r ∣ q + 1) : e % (2 * d) ≠ d := by
  intro hm
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc hdc =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hdc))
  obtain ⟨_, _, _, _, _, hsqP, hfixed, _⟩ := facts hP_odd hK hE
  have hdq : q ∣ 1 + z ^ e :=
    (dvd_one_add_pow_of_powMod hq1 hd hpm).trans (one_add_pow_dvd_of_odd_mul hm)
  have hqP : q ∈ P := hfixed q hq hq2 (Finset.notMem_singleton.mpr hqz) hdq
  exact hsqP r hr hr2 (Finset.notMem_singleton.mpr hrz) q hqP hsq

/-- Pure cardinality bound for z-free non-Mersenne simple primes p = 1 mod 4 with unique-supplier invariants. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 5 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 5 → (n.factorization 5 = 2 ∨ n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5) ∧
      ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38,
        47, 53, 59, 109, 116} : Finset ℕ), n.factorization 5 % (2 * d) ≠ d) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37,
        43, 53, 67, 89, 107, 113} : Finset ℕ), n.factorization 7 % (2 * d) ≠ d) →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
    let R := (P.filter (fun p => p + 1 ≠ 2 ^ (p + 1).factorization 2)).filter
      (fun p => ¬ z ∣ p + 1 ∧ ∃ q ∈ P, q ∣ p + 1)
    (∀ p ∈ R, ∀ q ∈ (p + 1).primeFactors.erase 2,
      q ∈ P ∧ ¬ q * q ∣ p + 1 ∧ (∀ p' ∈ P, q ∣ p' + 1 → p' = p) ∧
      ¬ q ∣ 2 ^ n.factorization 2 + 1 ∧ ¬ q ∣ 1 + z ^ n.factorization z) →
    (R.filter (fun p => p % 4 = 1)).card ≤ C

/-- Dyadic mass bound for z-free non-Mersenne simple primes p = 3 mod 4 (where 4 * q <= p + 1). -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 5 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 5 → (n.factorization 5 = 2 ∨ n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5) ∧
      ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38,
        47, 53, 59, 109, 116} : Finset ℕ), n.factorization 5 % (2 * d) ≠ d) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37,
        43, 53, 67, 89, 107, 113} : Finset ℕ), n.factorization 7 % (2 * d) ≠ d) →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
    let R := (P.filter (fun p => p + 1 ≠ 2 ^ (p + 1).factorization 2)).filter
      (fun p => ¬ z ∣ p + 1 ∧ ∃ q ∈ P, q ∣ p + 1)
    (∀ p ∈ R, ∀ q ∈ (p + 1).primeFactors.erase 2,
      q ∈ P ∧ ¬ q * q ∣ p + 1 ∧ (∀ p' ∈ P, q ∣ p' + 1 → p' = p) ∧
      ¬ q ∣ 2 ^ n.factorization 2 + 1 ∧ ¬ q ∣ 1 + z ^ n.factorization z) →
    (∀ p ∈ R.filter (fun p => p % 4 = 3), ∃ q ∈ P, q ∣ p + 1 ∧ 4 * q ≤ p + 1) →
    ∑ p ∈ R.filter (fun p => p % 4 = 3), (p + 1).factorization 2 ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R1.H2 := by
  rintro ⟨C1, hC1⟩ ⟨C2, hC2⟩
  refine ⟨C1 + C2, ?_⟩
  intro n hn z hz hlo hhi hrep hmod h5 h7
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
  let R := (P.filter (fun p => p + 1 ≠ 2 ^ (p + 1).factorization 2)).filter
    (fun p => ¬ z ∣ p + 1 ∧ ∃ q ∈ P, q ∣ p + 1)
  have hzs : z ^ 2 ∣ n := ((hrep z).mpr rfl).2.2
  have hzmem : z ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hz, (dvd_pow_self z (by decide : 2 ≠ 0)).trans hzs, hn.2.ne'⟩
  have hsimp : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r = 1 := by
    intro r hr hr2 hrz
    have hpr := Nat.prime_of_mem_primeFactors hr
    have hpos := hpr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hf
    exact hrz ((hrep r).mp ⟨hpr, hr2, (hpr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  obtain ⟨hP_odd, hE⟩ := kernel_balance_one hn hzmem (by omega) hsimp
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ n.factorization z → c ∈ ({z} : Finset ℕ) := fun c hc hdc =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hdc))
  obtain ⟨hcl, _, hun, hdisj2, _, hsqP, _, hdisjK⟩ := facts hP_odd hK hE
  have h5' : z = 5 → (n.factorization 5 = 2 ∨ n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5) ∧
      ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38,
        47, 53, 59, 109, 116} : Finset ℕ), n.factorization 5 % (2 * d) ≠ d := by
    intro hz5
    obtain ⟨h5a, h5b⟩ := h5 hz5
    refine ⟨h5a, fun d hd => ?_⟩
    subst hz5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h5b 5 (by decide)
    · exact h5b 6 (by decide)
    · exact h5b 7 (by decide)
    · exact h5b 8 (by decide)
    · exact h5b 10 (by decide)
    · exact h5b 12 (by decide)
    · exact h5b 13 (by decide)
    · exact h5b 14 (by decide)
    · exact h5b 16 (by decide)
    · exact h5b 19 (by decide)
    · exact h5b 20 (by decide)
    · exact h5b 22 (by decide)
    · exact h5b 26 (by decide)
    · exact h5b 28 (by decide)
    · exact h5b 29 (by decide)
    · exact h5b 31 (by decide)
    · exact h5b 32 (by decide)
    · exact h5b 34 (by decide)
    · exact h5b 37 (by decide)
    · exact h5b 38 (by decide)
    · exact z_self_sq_excl hz hP_odd hE (q := 2069) (r := 3) (by norm_num) (by decide) (by decide)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact z_self_sq_excl hz hP_odd hE (q := 107) (r := 3) (by norm_num) (by decide) (by decide)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact z_self_sq_excl hz hP_odd hE (q := 827) (r := 3) (by norm_num) (by decide) (by decide)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact z_self_sq_excl hz hP_odd hE (q := 19403) (r := 3) (by norm_num) (by decide) (by decide)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact z_self_sq_excl hz hP_odd hE (q := 233) (r := 3) (by norm_num) (by decide) (by decide)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7' : z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37,
        43, 53, 67, 89, 107, 113} : Finset ℕ), n.factorization 7 % (2 * d) ≠ d := by
    intro hz7
    obtain ⟨h7a, h7b⟩ := h7 hz7
    refine ⟨h7a, fun d hd => ?_⟩
    subst hz7
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h7b 2 (by decide)
    · exact h7b 3 (by decide)
    · exact h7b 4 (by decide)
    · exact h7b 5 (by decide)
    · exact h7b 7 (by decide)
    · exact h7b 8 (by decide)
    · exact h7b 11 (by decide)
    · exact h7b 13 (by decide)
    · exact h7b 16 (by decide)
    · exact h7b 17 (by decide)
    · exact h7b 19 (by decide)
    · exact h7b 23 (by decide)
    · exact h7b 29 (by decide)
    · exact h7b 31 (by decide)
    · exact h7b 32 (by decide)
    · exact h7b 37 (by decide)
    · exact z_self_sq_excl hz hP_odd hE (q := 20899) (r := 5) (by norm_num) (by decide) (by decide)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact z_self_sq_excl hz hP_odd hE (q := 107) (r := 3) (by norm_num) (by decide) (by decide)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact z_self_sq_excl hz hP_odd hE (q := 20771) (r := 3) (by norm_num) (by decide) (by decide)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact z_self_sq_excl hz hP_odd hE (q := 179) (r := 3) (by norm_num) (by decide) (by decide)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact z_self_sq_excl hz hP_odd hE (q := 1499) (r := 5) (by norm_num) (by decide) (by decide)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact z_self_sq_excl hz hP_odd hE (q := 1583) (r := 3) (by norm_num) (by decide) (by decide)
        (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hinv : ∀ p ∈ R, ∀ q ∈ (p + 1).primeFactors.erase 2,
      q ∈ P ∧ ¬ q * q ∣ p + 1 ∧ (∀ p' ∈ P, q ∣ p' + 1 → p' = p) ∧
      ¬ q ∣ 2 ^ n.factorization 2 + 1 ∧ ¬ q ∣ 1 + z ^ n.factorization z := by
    intro p hpR q hqer
    obtain ⟨hpQ, hnz, _⟩ := Finset.mem_filter.mp hpR
    obtain ⟨hpP, _⟩ := Finset.mem_filter.mp hpQ
    obtain ⟨hq2, hqpf⟩ := Finset.mem_erase.mp hqer
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqpf
    have hqdvd : q ∣ p + 1 := Nat.dvd_of_mem_primeFactors hqpf
    have hqz : q ∉ ({z} : Finset ℕ) := by
      intro hmem
      have heq : q = z := Finset.mem_singleton.mp hmem
      exact hnz (heq ▸ hqdvd)
    refine ⟨hcl q hqp hq2 hqz p hpP hqdvd, hsqP q hqp hq2 hqz p hpP,
      fun p' hp' hq' => hun q hqp hq2 hqz p' hp' p hpP hq' hqdvd,
      fun hd2 => hdisj2 q hqp hq2 hqz hd2 p hpP hqdvd,
      fun hdK => hdisjK q hqp hq2 hqz hdK p hpP hqdvd⟩
  have h4q : ∀ p ∈ R.filter (fun p => p % 4 = 3), ∃ q ∈ P, q ∣ p + 1 ∧ 4 * q ≤ p + 1 := by
    intro p hp
    obtain ⟨hpR, hp4⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, _, q, hqP, hqp⟩ := Finset.mem_filter.mp hpR
    have hqodd := hP_odd q hqP
    exact ⟨q, hqP, hqp, four_mul_q_le hp4 hqodd.1 hqodd.2 hqp⟩
  have hfilt3 : R.filter (fun p => ¬ p % 4 = 1) = R.filter (fun p => p % 4 = 3) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hpR, hne1⟩
      have hpP := (Finset.mem_filter.mp (Finset.mem_filter.mp hpR).1).1
      have hodd := (hP_odd p hpP).1.odd_of_ne_two (hP_odd p hpP).2
      obtain ⟨k, hk⟩ := hodd
      exact ⟨hpR, by omega⟩
    · rintro ⟨hpR, heq3⟩
      exact ⟨hpR, by omega⟩
  have hsum1 : ∑ p ∈ R.filter (fun p => p % 4 = 1), (p + 1).factorization 2 =
      (R.filter (fun p => p % 4 = 1)).card := by
    calc
      ∑ p ∈ R.filter (fun p => p % 4 = 1), (p + 1).factorization 2
          = ∑ _p ∈ R.filter (fun p => p % 4 = 1), 1 :=
        Finset.sum_congr rfl fun p hp => v2_succ_eq_one_of_mod4_eq1 (Finset.mem_filter.mp hp).2
      _ = (R.filter (fun p => p % 4 = 1)).card := by simp
  have hsplit := (Finset.sum_filter_add_sum_filter_not R (fun p => p % 4 = 1)
    (fun p => (p + 1).factorization 2)).symm
  rw [hsum1, hfilt3] at hsplit
  have hb1 := hC1 n hn z hz hlo hhi hrep hmod h5' h7' hinv
  have hb2 := hC2 n hn z hz hlo hhi hrep hmod h5' h7' hinv h4q
  change ∑ p ∈ R, (p + 1).factorization 2 ≤ C1 + C2
  rw [hsplit]
  exact Nat.add_le_add hb1 hb2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R1_H2_R1
