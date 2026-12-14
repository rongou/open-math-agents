import OMAReductions.R_oeis_a225684_R1
import Mathlib

-- Reduction oeis-a225684.R1.H2.R1 of step oeis-a225684.R1.H2
-- Credit: @chinwas

/-!
# Quasi-perfect squares: odd, with at least four prime factors

The parent step says that no square `m²` is quasi-perfect, that is `σ(m²) ≠ 2m² + 1`. This
reduction proves, unconditionally:

1. `not_even_sq`: `m` is odd.
   * `m = 0`: `σ(0) = 0`.
   * `m = 2^c d` with `c ≥ 1` and `d` odd: `σ(m²) = (2^(2c+1) - 1) σ(d²)`, and the equation
     becomes `(2^(2c+1) - 1)(σ(d²) - d²) = d² + 1`. Now `N = 2^(2c+1) - 1` is `≡ 3 (mod 4)`, so it
     has a prime factor `ℓ ≡ 3 (mod 4)` (`exists_prime_three_mod_four`). Then `ℓ ∣ d² + 1` makes
     `-1` a square modulo `ℓ`, which is impossible.
2. `not_card_le_two`: an odd quasi-perfect number has at least three prime factors.
   * None: `σ(1) = 1 ≠ 3`.
   * One, `k = p^e`: `(p - 1)(2p^e + 1) = p^(e+1) - 1` gives `p^e (p - 2) + p = 0`.
   * Two, `k = p^a q^b`: `(p-1)(q-1)(2k + 1) = (p^(a+1) - 1)(q^(b+1) - 1) < pq·k`, so
     `k·((p-2)(q-2) - 2) < 0`, while `(p-2)(q-2) ≥ 3`.
3. `not_card_three`: no odd quasi-perfect square has exactly three prime factors.
   Write `k = p^(2a) q^(2b) r^(2c)` with `p < q < r` and `A = p^(2a)`, `B = q^(2b)`, `C = r^(2c)`.
   * Exactly, `(p-1)(q-1)(r-1)(2ABC + 1) = (pA - 1)(qB - 1)(rC - 1) < pqr·ABC` (`qp_ident`), so
     `D = 2(p-1)(q-1)(r-1) - pqr < 0`, which forces `p = 3`, `q = 5`, `r ≤ 13` (`D_pos`).
   * `r = 7`: `48(2ABC + 1) = (3A-1)(5B-1)(7C-1)` has no solution with `A ≥ 9`, `B ≥ 25`,
     `C ≥ 49` (`size7`; already `σ(3²5²7²)/(3²5²7²) > 2.08`).
   * `r = 11` and `r = 13`: the same with `80` and `96`, splitting `A = 9` from `A ≥ 81`
     (`size11`, `size13`).

So a quasi-perfect number, if one exists, is an odd square with at least four distinct prime
factors. What remains:
- `H1`: odd squares with exactly four distinct prime factors;
- `H2`: odd squares with exactly five distinct prime factors;
- `H3`: odd squares with at least six distinct prime factors.
-/

namespace OMA.R_oeis_a225684_R1_H2_R1

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

/-- No odd square with exactly four distinct prime factors is quasi-perfect. -/
def H1 : Prop :=
  ∀ k : ℕ, Odd k → IsSquare k → k.primeFactors.card = 4 → σ 1 k = 2 * k + 1 → False

/-- No odd square with exactly five distinct prime factors is quasi-perfect. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → IsSquare k → k.primeFactors.card = 5 → σ 1 k = 2 * k + 1 → False

/-- No odd square with at least six distinct prime factors is quasi-perfect. -/
def H3 : Prop :=
  ∀ k : ℕ, Odd k → IsSquare k → 6 ≤ k.primeFactors.card → σ 1 k = 2 * k + 1 → False

section Proof

/-- `σ(p^e) (p - 1) = p · p^e - 1`, in `ℤ`. -/
theorem sigma_pp_mul (p e : ℕ) (hp : p.Prime) :
    (σ 1 (p ^ e) : ℤ) * ((p : ℤ) - 1) = (p : ℤ) * (p : ℤ) ^ e - 1 := by
  rw [sigma_one_apply_prime_pow hp]
  push_cast
  rw [geom_sum_mul, pow_succ, mul_comm]

/-- Every `N ≡ 3 (mod 4)` has a prime factor `ℓ ≡ 3 (mod 4)`. -/
theorem exists_prime_three_mod_four (N : ℕ) (hN : N % 4 = 3) :
    ∃ l, l.Prime ∧ l ∣ N ∧ l % 4 = 3 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    have hlp : N.minFac.Prime := Nat.minFac_prime (by omega)
    obtain ⟨M, hM⟩ := Nat.minFac_dvd N
    generalize N.minFac = l at hlp hM
    by_cases h3 : l % 4 = 3
    · exact ⟨l, hlp, ⟨M, hM⟩, h3⟩
    · rcases hlp.eq_two_or_odd with hl2 | hlo
      · subst hl2; omega
      · have hM3 : M % 4 = 3 := by
          rw [hM, Nat.mul_mod, (by omega : l % 4 = 1)] at hN; omega
        have hM0 : 0 < M := by
          rcases Nat.eq_zero_or_pos M with h0 | h0
          · subst h0; omega
          · exact h0
        have hMlt : M < N := by
          have := hlp.two_le
          rw [hM]; nlinarith
        obtain ⟨q, hq, hqd, hq3⟩ := ih M hMlt hM3
        exact ⟨q, hq, by rw [hM]; exact Dvd.dvd.mul_left hqd l, hq3⟩

/-- No even square is quasi-perfect. -/
theorem not_even_sq (m : ℕ) (he : Even m) (h : σ 1 (m * m) = 2 * (m * m) + 1) : False := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp at h
  obtain ⟨c, d, hd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  have hc : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · rw [pow_zero, one_mul] at he
      exact absurd he (Nat.not_even_iff_odd.2 hd)
    · exact hc
  have hcop : Nat.Coprime (2 ^ (2 * c)) (d * d) :=
    Nat.Coprime.pow_left _ (Nat.Coprime.mul_right (Nat.coprime_two_left.2 hd)
      (Nat.coprime_two_left.2 hd))
  rw [show 2 ^ c * d * (2 ^ c * d) = 2 ^ (2 * c) * (d * d) by ring,
    isMultiplicative_sigma.map_mul_of_coprime hcop] at h
  have e1 := sigma_pp_mul 2 (2 * c) Nat.prime_two
  have h3 := congrArg (fun t : ℕ => (t : ℤ)) h
  push_cast at e1 h3
  obtain ⟨N, hN⟩ : ∃ N, 2 * 2 ^ (2 * c) = N + 1 :=
    ⟨2 * 2 ^ (2 * c) - 1, by have : 0 < 2 ^ (2 * c) := by positivity
                             omega⟩
  obtain ⟨x, hx⟩ := pow_dvd_pow (2 : ℕ) (show 2 ≤ 2 * c by omega)
  rw [show (2 : ℕ) ^ 2 = 4 from rfl] at hx
  have hN4 : N % 4 = 3 := by omega
  have hNz : (N : ℤ) = 2 * (2 : ℤ) ^ (2 * c) - 1 := by
    have := congrArg (fun t : ℕ => (t : ℤ)) hN
    push_cast at this
    linarith
  have key : ((d * d + 1 : ℕ) : ℤ) = (N : ℤ) * ((σ 1 (d * d) : ℤ) - (d : ℤ) * d) := by
    rw [hNz]
    push_cast
    linear_combination -h3 + (σ 1 (d * d) : ℤ) * e1
  have hNd : N ∣ d * d + 1 := Int.natCast_dvd_natCast.1 ⟨_, key⟩
  obtain ⟨l, hl, hld, hl3⟩ := exists_prime_three_mod_four N hN4
  have := Fact.mk hl
  have hz : ((d * d + 1 : ℕ) : ZMod l) = 0 := by
    obtain ⟨t, ht⟩ := hld.trans hNd
    rw [ht]
    push_cast
    rw [ZMod.natCast_self, zero_mul]
  push_cast at hz
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one (y := (d : ZMod l)) (by linear_combination hz) hl3

/-- `(p - 2)(q - 2) ≥ 3` for distinct odd primes. -/
theorem prod_sub_two_ge {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) (hpo : Odd p) (hqo : Odd q)
    (hpq : p ≠ q) : (3 : ℤ) ≤ ((p : ℤ) - 2) * ((q : ℤ) - 2) := by
  rcases Nat.odd_iff.1 hpo with hp2
  rcases Nat.odd_iff.1 hqo with hq2
  rcases (by omega : p = 3 ∨ 5 ≤ p) with rfl | hp5
  · have : 5 ≤ q := by omega
    have : (5 : ℤ) ≤ q := by exact_mod_cast this
    push_cast; nlinarith
  · have hp5' : (5 : ℤ) ≤ p := by exact_mod_cast hp5
    have hq' : (3 : ℤ) ≤ q := by exact_mod_cast hq
    nlinarith

/-- No odd quasi-perfect number has at most two distinct prime factors. -/
theorem not_card_le_two {k : ℕ} (hk : Odd k) (hc : k.primeFactors.card ≤ 2)
    (h : σ 1 k = 2 * k + 1) : False := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk
  have hdecomp := Nat.prod_primeFactors_pow_factorization hk0
  have hodd_of_mem : ∀ p ∈ k.primeFactors, Odd p :=
    fun p hp => hk.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have hpos_of_mem : ∀ p ∈ k.primeFactors, 0 < k.factorization p :=
    fun p hp => (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hk0
      (Nat.dvd_of_mem_primeFactors hp)
  rcases (by omega : k.primeFactors.card = 0 ∨ k.primeFactors.card = 1 ∨
      k.primeFactors.card = 2) with h0 | h1 | h2
  · -- no prime factors: `k = 1`
    rcases Nat.primeFactors_eq_empty.1 (Finset.card_eq_zero.1 h0) with h' | h'
    · exact hk0 h'
    · rw [h', isMultiplicative_sigma.map_one] at h
      omega
  · -- one prime factor: `k = p^e`
    obtain ⟨p, hp⟩ := Finset.card_eq_one.1 h1
    have hmem : p ∈ k.primeFactors := by rw [hp]; exact Finset.mem_singleton_self p
    have hpp := Nat.prime_of_mem_primeFactors hmem
    have hpodd := hodd_of_mem p hmem
    set e := k.factorization p
    rw [hp, Finset.prod_singleton] at hdecomp
    have hp3 : 3 ≤ p := by
      rcases Nat.odd_iff.1 hpodd with h'; have := hpp.two_le; omega
    have hS := sigma_pp_mul p e hpp
    rw [hdecomp] at h
    have hσ : (σ 1 (p ^ e) : ℤ) = 2 * (p : ℤ) ^ e + 1 := by exact_mod_cast h
    rw [hσ] at hS
    have hX : (0 : ℤ) ≤ (p : ℤ) ^ e := by positivity
    have hp3' : (3 : ℤ) ≤ p := by exact_mod_cast hp3
    nlinarith [mul_nonneg hX (by linarith : (0 : ℤ) ≤ (p : ℤ) - 2)]
  · -- two prime factors: `k = p^a q^b`
    obtain ⟨p, q, hpq, hpqs⟩ := Finset.card_eq_two.1 h2
    have hpm : p ∈ k.primeFactors := by rw [hpqs]; simp
    have hqm : q ∈ k.primeFactors := by rw [hpqs]; simp
    have hpp := Nat.prime_of_mem_primeFactors hpm
    have hqp := Nat.prime_of_mem_primeFactors hqm
    have hpodd := hodd_of_mem p hpm
    have hqodd := hodd_of_mem q hqm
    have ha := hpos_of_mem p hpm
    have hb := hpos_of_mem q hqm
    set a := k.factorization p
    set b := k.factorization q
    rw [hpqs, Finset.prod_pair hpq] at hdecomp
    have hp3 : 3 ≤ p := by
      rcases Nat.odd_iff.1 hpodd with h'; have := hpp.two_le; omega
    have hq3 : 3 ≤ q := by
      rcases Nat.odd_iff.1 hqodd with h'; have := hqp.two_le; omega
    have hcop : Nat.Coprime (p ^ a) (q ^ b) :=
      Nat.Coprime.pow a b ((Nat.coprime_primes hpp hqp).2 hpq)
    have hσk : σ 1 k = σ 1 (p ^ a) * σ 1 (q ^ b) := by
      rw [hdecomp]; exact isMultiplicative_sigma.map_mul_of_coprime hcop
    rw [hσk, hdecomp] at h
    have h1' := sigma_pp_mul p a hpp
    have h2' := sigma_pp_mul q b hqp
    have h3 := congrArg (fun t : ℕ => (t : ℤ)) h
    push_cast at h3
    generalize (σ 1 (p ^ a) : ℤ) = S1 at h1' h3
    generalize (σ 1 (q ^ b) : ℤ) = S2 at h2' h3
    have hAp : (p : ℤ) ≤ (p : ℤ) ^ a := by
      exact_mod_cast Nat.le_self_pow (show a ≠ 0 by omega) p
    have hBq : (q : ℤ) ≤ (q : ℤ) ^ b := by
      exact_mod_cast Nat.le_self_pow (show b ≠ 0 by omega) q
    generalize (p : ℤ) ^ a = A at hAp h1' h3
    generalize (q : ℤ) ^ b = B at hBq h2' h3
    have hD := prod_sub_two_ge hp3 hq3 hpodd hqodd hpq
    have hP : (3 : ℤ) ≤ p := by exact_mod_cast hp3
    have hQ : (3 : ℤ) ≤ q := by exact_mod_cast hq3
    generalize (p : ℤ) = P at *
    generalize (q : ℤ) = Q at *
    have E : (P - 1) * (Q - 1) * (2 * (A * B) + 1) = (P * A - 1) * (Q * B - 1) := by
      linear_combination (-((P - 1) * (Q - 1))) * h3 + (S2 * (Q - 1)) * h1' +
        (P * A - 1) * h2'
    have hA0 : 0 ≤ A := by linarith
    have hB0 : 0 ≤ B := by linarith
    have hAB0 : 0 ≤ A * B := mul_nonneg hA0 hB0
    have h5 : A * B * 3 ≤ A * B * ((P - 2) * (Q - 2)) := mul_le_mul_of_nonneg_left hD hAB0
    have hPA : 0 ≤ P * A := mul_nonneg (by linarith) hA0
    have hQB : 0 ≤ Q * B := mul_nonneg (by linarith) hB0
    have hK : 4 ≤ (P - 1) * (Q - 1) := by nlinarith
    linarith

theorem cubic_lt (x y z : ℤ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    (x - 1) * (y - 1) * (z - 1) < x * y * z := by
  nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hy), mul_nonneg (sub_nonneg.2 hy)
    (sub_nonneg.2 hz), mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hz)]

/-- `D = 2(p-1)(q-1)(r-1) - pqr ≥ 1` outside the three exceptional triples. -/
theorem D_pos (p q r : ℕ) (hr : r.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r)
    (hpo : Odd p) (hqo : Odd q) (hro : Odd r) (hns : ¬ (p = 3 ∧ q = 5 ∧ r ≤ 13)) :
    (1 : ℤ) ≤ 2 * ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) - (p : ℤ) * q * r := by
  have hp2 := Nat.odd_iff.1 hpo
  have hq2 := Nat.odd_iff.1 hqo
  have hr2 := Nat.odd_iff.1 hro
  rcases (by omega : 5 ≤ p ∨ p = 3) with hp5 | rfl
  · have u : (0 : ℤ) ≤ (p : ℤ) - 5 := by
      have : (5 : ℤ) ≤ p := by exact_mod_cast hp5
      linarith
    have v : (0 : ℤ) ≤ (q : ℤ) - 7 := by
      have : (7 : ℤ) ≤ q := by exact_mod_cast (show 7 ≤ q by omega)
      linarith
    have w : (0 : ℤ) ≤ (r : ℤ) - 9 := by
      have : (9 : ℤ) ≤ r := by exact_mod_cast (show 9 ≤ r by omega)
      linarith
    nlinarith [mul_nonneg u v, mul_nonneg u w, mul_nonneg v w, mul_nonneg (mul_nonneg u v) w]
  · rcases (by omega : 7 ≤ q ∨ q = 5) with hq7 | rfl
    · have v : (0 : ℤ) ≤ (q : ℤ) - 7 := by
        have : (7 : ℤ) ≤ q := by exact_mod_cast hq7
        linarith
      have w : (0 : ℤ) ≤ (r : ℤ) - 9 := by
        have : (9 : ℤ) ≤ r := by exact_mod_cast (show 9 ≤ r by omega)
        linarith
      push_cast
      nlinarith [mul_nonneg v w]
    · have h13 : 13 < r := by
        by_contra h'
        exact hns ⟨rfl, rfl, by omega⟩
      have hr17 : 17 ≤ r := by
        rcases (by omega : r = 15 ∨ 17 ≤ r) with h15 | h17
        · rw [h15] at hr; norm_num at hr
        · exact h17
      have w : (17 : ℤ) ≤ r := by exact_mod_cast hr17
      push_cast
      nlinarith

/-- The exact identity `(p-1)(q-1)(r-1)(2ABC + 1) = (pA-1)(qB-1)(rC-1)` for a quasi-perfect
`p^(2a) q^(2b) r^(2c)`, with `A = p^(2a)`, `B = q^(2b)`, `C = r^(2c)`. -/
theorem qp_ident (p q r a b c : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h : σ 1 (p ^ (2 * a)) * σ 1 (q ^ (2 * b)) * σ 1 (r ^ (2 * c)) =
      2 * (p ^ (2 * a) * q ^ (2 * b) * r ^ (2 * c)) + 1) :
    ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) *
        (2 * ((p : ℤ) ^ (2 * a) * (q : ℤ) ^ (2 * b) * (r : ℤ) ^ (2 * c)) + 1) =
      ((p : ℤ) * (p : ℤ) ^ (2 * a) - 1) * ((q : ℤ) * (q : ℤ) ^ (2 * b) - 1) *
        ((r : ℤ) * (r : ℤ) ^ (2 * c) - 1) := by
  have e1 := sigma_pp_mul p (2 * a) hp
  have e2 := sigma_pp_mul q (2 * b) hq
  have e3 := sigma_pp_mul r (2 * c) hr
  have h3 := congrArg (fun t : ℕ => (t : ℤ)) h
  push_cast at h3
  generalize (σ 1 (p ^ (2 * a)) : ℤ) = S1 at e1 h3
  generalize (σ 1 (q ^ (2 * b)) : ℤ) = S2 at e2 h3
  generalize (σ 1 (r ^ (2 * c)) : ℤ) = S3 at e3 h3
  generalize (p : ℤ) ^ (2 * a) = A at e1 h3 ⊢
  generalize (q : ℤ) ^ (2 * b) = B at e2 h3 ⊢
  generalize (r : ℤ) ^ (2 * c) = C at e3 h3 ⊢
  generalize (p : ℤ) = P at *
  generalize (q : ℤ) = Q at *
  generalize (r : ℤ) = R at *
  linear_combination (-((P - 1) * (Q - 1) * (R - 1))) * h3 +
    (S2 * (Q - 1) * (S3 * (R - 1))) * e1 + ((P * A - 1) * (S3 * (R - 1))) * e2 +
    ((P * A - 1) * (Q * B - 1)) * e3

/-- The abundancy bound: `(p-1)(q-1)(r-1)σ(k) < pqr k` forces `p = 3`, `q = 5`, `r ≤ 13`. -/
theorem small (p q r a b c : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hpo : Odd p) (hqo : Odd q) (hro : Odd r)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (h : σ 1 (p ^ (2 * a)) * σ 1 (q ^ (2 * b)) * σ 1 (r ^ (2 * c)) =
      2 * (p ^ (2 * a) * q ^ (2 * b) * r ^ (2 * c)) + 1) : p = 3 ∧ q = 5 ∧ r ≤ 13 := by
  by_contra hns
  have hD := D_pos p q r hr hp3 hpq hqr hpo hqo hro hns
  have E := qp_ident p q r a b c hp hq hr h
  have hAp : (p : ℤ) ≤ (p : ℤ) ^ (2 * a) := by exact_mod_cast Nat.le_self_pow (by omega) p
  have hBq : (q : ℤ) ≤ (q : ℤ) ^ (2 * b) := by exact_mod_cast Nat.le_self_pow (by omega) q
  have hCr : (r : ℤ) ≤ (r : ℤ) ^ (2 * c) := by exact_mod_cast Nat.le_self_pow (by omega) r
  generalize (p : ℤ) ^ (2 * a) = A at hAp E
  generalize (q : ℤ) ^ (2 * b) = B at hBq E
  generalize (r : ℤ) ^ (2 * c) = C at hCr E
  have hP : (3 : ℤ) ≤ p := by exact_mod_cast hp3
  have hQ : (3 : ℤ) ≤ q := by exact_mod_cast (show 3 ≤ q by omega)
  have hR : (3 : ℤ) ≤ r := by exact_mod_cast (show 3 ≤ r by omega)
  generalize (p : ℤ) = P at *
  generalize (q : ℤ) = Q at *
  generalize (r : ℤ) = R at *
  have hx : (1 : ℤ) ≤ P * A := by nlinarith
  have hy : (1 : ℤ) ≤ Q * B := by nlinarith
  have hz : (1 : ℤ) ≤ R * C := by nlinarith
  have hlt := cubic_lt (P * A) (Q * B) (R * C) hx hy hz
  have hA0 : (0 : ℤ) ≤ A := by linarith
  have hB0 : (0 : ℤ) ≤ B := by linarith
  have hC0 : (0 : ℤ) ≤ C := by linarith
  have hABC0 : (0 : ℤ) ≤ A * B * C := mul_nonneg (mul_nonneg hA0 hB0) hC0
  have hK : (0 : ℤ) ≤ (P - 1) * (Q - 1) * (R - 1) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have k1 : A * B * C * (2 * (P - 1) * (Q - 1) * (R - 1) - P * Q * R) <
      -((P - 1) * (Q - 1) * (R - 1)) := by
    have : (P * A) * (Q * B) * (R * C) = P * Q * R * (A * B * C) := by ring
    linarith [E, hlt, this]
  have k2 : A * B * C ≤ A * B * C * (2 * (P - 1) * (Q - 1) * (R - 1) - P * Q * R) :=
    le_mul_of_one_le_right hABC0 hD
  linarith

/-- `r = 7`: `48(2ABC + 1) = (3A-1)(5B-1)(7C-1)` is impossible for `A ≥ 9`, `B ≥ 25`, `C ≥ 49`. -/
theorem size7 (A B C : ℤ) (hA : 9 ≤ A) (hB : 25 ≤ B) (hC : 49 ≤ C)
    (E : 48 * (2 * (A * B * C) + 1) = (3 * A - 1) * (5 * B - 1) * (7 * C - 1)) : False := by
  have hAB : 0 ≤ A * B := by nlinarith
  have hAC : 0 ≤ A * C := by nlinarith
  have hBC : 0 ≤ B * C := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left hC hAB
  have h2 := mul_le_mul_of_nonneg_left hB hAC
  have h3 := mul_le_mul_of_nonneg_left hA hBC
  linarith

/-- `r = 11`: `80(2ABC + 1) = (3A-1)(5B-1)(11C-1)` is impossible for `A = 9` or `A ≥ 81`,
`B ≥ 25`, `C ≥ 121`. -/
theorem size11 (A B C : ℤ) (hA : A = 9 ∨ 81 ≤ A) (hB : 25 ≤ B) (hC : 121 ≤ C)
    (E : 80 * (2 * (A * B * C) + 1) = (3 * A - 1) * (5 * B - 1) * (11 * C - 1)) : False := by
  have hBC : 0 ≤ B * C := by nlinarith
  rcases hA with rfl | hA
  · linarith
  · have hAB : 0 ≤ A * B := by nlinarith
    have hAC : 0 ≤ A * C := by nlinarith
    have h1 := mul_le_mul_of_nonneg_left hC hAB
    have h2 := mul_le_mul_of_nonneg_left hB hAC
    have h3 := mul_le_mul_of_nonneg_left hA hBC
    linarith

/-- `r = 13`: `96(2ABC + 1) = (3A-1)(5B-1)(13C-1)` is impossible for `A = 9` or `A ≥ 81`,
`B ≥ 25`, `C ≥ 169`. -/
theorem size13 (A B C : ℤ) (hA : A = 9 ∨ 81 ≤ A) (hB : 25 ≤ B) (hC : 169 ≤ C)
    (E : 96 * (2 * (A * B * C) + 1) = (3 * A - 1) * (5 * B - 1) * (13 * C - 1)) : False := by
  have hBC : 0 ≤ B * C := by nlinarith
  rcases hA with rfl | hA
  · linarith
  · have hAB : 0 ≤ A * B := by nlinarith
    have hAC : 0 ≤ A * C := by nlinarith
    have h1 := mul_le_mul_of_nonneg_left hC hAB
    have h2 := mul_le_mul_of_nonneg_left hB hAC
    have h3 := mul_le_mul_of_nonneg_left hA hBC
    linarith

/-- The core statement, for sorted primes. -/
theorem core (p q r a b c : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hpo : Odd p) (hqo : Odd q) (hro : Odd r)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (h : σ 1 (p ^ (2 * a)) * σ 1 (q ^ (2 * b)) * σ 1 (r ^ (2 * c)) =
      2 * (p ^ (2 * a) * q ^ (2 * b) * r ^ (2 * c)) + 1) : False := by
  obtain ⟨rfl, rfl, hr13⟩ := small p q r a b c hp hq hr hp3 hpq hqr hpo hqo hro ha hb hc h
  have hA : (3 : ℤ) ^ (2 * a) = 9 ∨ (81 : ℤ) ≤ (3 : ℤ) ^ (2 * a) := by
    rcases (by omega : a = 1 ∨ 2 ≤ a) with rfl | ha2
    · left; norm_num
    · right
      have : (3 : ℤ) ^ 4 ≤ (3 : ℤ) ^ (2 * a) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
  have hA9 : (9 : ℤ) ≤ (3 : ℤ) ^ (2 * a) := by rcases hA with h' | h' <;> linarith
  have hB : (25 : ℤ) ≤ (5 : ℤ) ^ (2 * b) := by
    have : (5 : ℤ) ^ 2 ≤ (5 : ℤ) ^ (2 * b) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hr2 := Nat.odd_iff.1 hro
  rcases (by omega : r = 7 ∨ r = 9 ∨ r = 11 ∨ r = 13) with rfl | rfl | rfl | rfl
  · have E := qp_ident 3 5 7 a b c Nat.prime_three (by norm_num) (by norm_num) h
    have hC : (49 : ℤ) ≤ (7 : ℤ) ^ (2 * c) := by
      have : (7 : ℤ) ^ 2 ≤ (7 : ℤ) ^ (2 * c) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    push_cast at E
    exact size7 _ _ _ hA9 hB hC (by linear_combination E)
  · exact absurd hr (by norm_num)
  · have E := qp_ident 3 5 11 a b c Nat.prime_three (by norm_num) (by norm_num) h
    have hC : (121 : ℤ) ≤ (11 : ℤ) ^ (2 * c) := by
      have : (11 : ℤ) ^ 2 ≤ (11 : ℤ) ^ (2 * c) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    push_cast at E
    exact size11 _ _ _ hA hB hC (by linear_combination E)
  · have E := qp_ident 3 5 13 a b c Nat.prime_three (by norm_num) (by norm_num) h
    have hC : (169 : ℤ) ≤ (13 : ℤ) ^ (2 * c) := by
      have : (13 : ℤ) ^ 2 ≤ (13 : ℤ) ^ (2 * c) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    push_cast at E
    exact size13 _ _ _ hA hB hC (by linear_combination E)

/-- No odd quasi-perfect square has exactly three distinct prime factors. -/
theorem not_card_three : ∀ k : ℕ, Odd k → IsSquare k → k.primeFactors.card = 3 →
    σ 1 k = 2 * k + 1 → False := by
  intro k hk hsq hc h
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk
  obtain ⟨m, rfl⟩ := hsq
  have hm0 : m ≠ 0 := by rintro rfl; simp at hk0
  have hpf : (m * m).primeFactors = m.primeFactors := by
    rw [Nat.primeFactors_mul hm0 hm0, Finset.union_self]
  obtain ⟨x, y, z, hxy, hxz, hyz, hs⟩ := Finset.card_eq_three.1 hc
  have hfac : ∀ p, (m * m).factorization p = 2 * m.factorization p := by
    intro p; rw [Nat.factorization_mul hm0 hm0]; simp [two_mul]
  have hdecomp := Nat.prod_primeFactors_pow_factorization hk0
  rw [hs, Finset.prod_insert (by simp [hxy, hxz]), Finset.prod_insert (by simp [hyz]),
    Finset.prod_singleton, hfac x, hfac y, hfac z, ← mul_assoc] at hdecomp
  have mem : ∀ p ∈ ({x, y, z} : Finset ℕ), p.Prime ∧ Odd p ∧ 1 ≤ m.factorization p := by
    intro p hp
    rw [← hs] at hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    refine ⟨hpp, hk.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp), ?_⟩
    rw [hpf] at hp
    exact hpp.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨hxp, hxo, hxa⟩ := mem x (by simp)
  obtain ⟨hyp, hyo, hya⟩ := mem y (by simp)
  obtain ⟨hzp, hzo, hza⟩ := mem z (by simp)
  set a := m.factorization x
  set b := m.factorization y
  set c := m.factorization z
  have hcop : ∀ {u v : ℕ} (e f : ℕ), u.Prime → v.Prime → u ≠ v → Nat.Coprime (u ^ e) (v ^ f) :=
    fun e f hu hv huv => Nat.Coprime.pow e f ((Nat.coprime_primes hu hv).2 huv)
  have hσ : σ 1 (m * m) = σ 1 (x ^ (2 * a)) * σ 1 (y ^ (2 * b)) * σ 1 (z ^ (2 * c)) := by
    rw [hdecomp, isMultiplicative_sigma.map_mul_of_coprime
      (Nat.Coprime.mul_left (hcop _ _ hxp hzp hxz) (hcop _ _ hyp hzp hyz)),
      isMultiplicative_sigma.map_mul_of_coprime (hcop _ _ hxp hyp hxy)]
  have hE : σ 1 (x ^ (2 * a)) * σ 1 (y ^ (2 * b)) * σ 1 (z ^ (2 * c)) =
      2 * (x ^ (2 * a) * y ^ (2 * b) * z ^ (2 * c)) + 1 := by
    rw [← hσ, ← hdecomp]; exact h
  have t3 : ∀ {p : ℕ}, p.Prime → Odd p → 3 ≤ p := fun hp hpo => by
    have := Nat.odd_iff.1 hpo; have := hp.two_le; omega
  rcases (by omega : (x < y ∧ y < z) ∨ (x < z ∧ z < y) ∨ (y < x ∧ x < z) ∨ (y < z ∧ z < x) ∨
      (z < x ∧ x < y) ∨ (z < y ∧ y < x)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact core x y z a b c hxp hyp hzp (t3 hxp hxo) h1 h2 hxo hyo hzo hxa hya hza hE
  · exact core x z y a c b hxp hzp hyp (t3 hxp hxo) h1 h2 hxo hzo hyo hxa hza hya (by linarith [hE])
  · exact core y x z b a c hyp hxp hzp (t3 hyp hyo) h1 h2 hyo hxo hzo hya hxa hza (by linarith [hE])
  · exact core y z x b c a hyp hzp hxp (t3 hyp hyo) h1 h2 hyo hzo hxo hya hza hxa (by linarith [hE])
  · exact core z x y c a b hzp hxp hyp (t3 hzp hzo) h1 h2 hzo hxo hyo hza hxa hya (by linarith [hE])
  · exact core z y x c b a hzp hyp hxp (t3 hzp hzo) h1 h2 hzo hyo hxo hza hya hxa (by linarith [hE])

theorem main : H1 → H2 → H3 → OMA.R_oeis_a225684_R1.H2 := by
  intro h1 h2 h3 m hm
  rw [← sigma_one_apply] at hm
  rcases Nat.even_or_odd m with he | ho
  · exact not_even_sq m he hm
  · have hk : Odd (m * m) := ho.mul ho
    have hsq : IsSquare (m * m) := ⟨m, rfl⟩
    rcases (by omega : (m * m).primeFactors.card ≤ 2 ∨ (m * m).primeFactors.card = 3 ∨
        (m * m).primeFactors.card = 4 ∨ (m * m).primeFactors.card = 5 ∨
        6 ≤ (m * m).primeFactors.card) with hc | hc | hc | hc | hc
    · exact not_card_le_two hk hc hm
    · exact not_card_three (m * m) hk hsq hc hm
    · exact h1 (m * m) hk hsq hc hm
    · exact h2 (m * m) hk hsq hc hm
    · exact h3 (m * m) hk hsq hc hm

end Proof

end OMA.R_oeis_a225684_R1_H2_R1
