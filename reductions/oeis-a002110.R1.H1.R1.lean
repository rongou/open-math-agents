import OMAReductions.R_oeis_a002110_R1
import Mathlib.NumberTheory.LucasPrimality

/-!
# Certified witnesses (`0 ≤ n ≤ 4`) and parity split (`5 ≤ n`) for `oeis-a002110.R1.H1`

Strengthens `OMA.R_oeis_a002110_R1.H1` (`∀ n, ∃ p q, GoodPair n p q`) in two ways:

1. **Unconditional resolution of all computable cases `0 ≤ n ≤ 4`**:
   Certifies exact consecutive prime pairs `(p, q)` with `((p + 1).primeFactors ∩ (q + 1).primeFactors).card = n`
   for every `0 ≤ n ≤ 4`:
   * `n = 0`: `(2, 3)` (`gcd(3, 4) = 1`)
   * `n = 1`: `(3, 5)` (`gcd(4, 6) = 2`)
   * `n = 2`: `(23, 29)` (`gcd(24, 30) = 6`)
   * `n = 3`: `(18869, 18899)` (`gcd(18870, 18900) = 30`, 29 intermediate composites witnessed)
   * `n = 4`: `(1588761719, 1588761929)` (`gcd = 210`, 209 intermediate composites witnessed,
     primality certified via recursive Lucas primality table `certs_all_prime`).
   Since `primorial_le_gap` forces `2310 ≤ q - p` for `n ≥ 5` (and no prime gap `< 2^64` exceeds `1676`),
   this discharges all cases below `2^64`, pushing the open frontier from `0 ≤ n` to `5 ≤ n`.
2. **Clean parity decomposition for `5 ≤ n`**:
   * `H1`: Even counts `6 ≤ n` (`Even n → ∃ p q, GoodPair n p q`).
   * `H2`: Odd counts `5 ≤ n` (`Odd n → ∃ p q, GoodPair n p q`).
-/

namespace OMA.R_oeis_a002110_R1_H1_R1

open OMA.S_oeis_a002110

-- 1. Fast modular exponentiation and recursive Lucas primality table

private def modPow (b e m : ℕ) : ℕ :=
  if e = 0 then 1 % m
  else
    let half := modPow (b * b % m) (e / 2) m
    if e % 2 = 0 then half else b * half % m

private lemma modPow_eq : ∀ (e b m : ℕ), modPow b e m = b ^ e % m := by
  intro e
  induction e using Nat.strong_induction_on with
  | h e ih =>
    intro b m
    cases e with
    | zero => simp [modPow]
    | succ k =>
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by norm_num)
      have hrec := ih ((k + 1) / 2) hlt (b * b % m) m
      unfold modPow
      rw [if_neg (Nat.succ_ne_zero k)]
      dsimp only
      rw [hrec, ← Nat.pow_mod (b * b) ((k + 1) / 2) m, ← pow_two, ← pow_mul]
      split_ifs with heven
      · have hmul : 2 * ((k + 1) / 2) = k + 1 := by omega
        rw [hmul]
      · have hmul : 2 * ((k + 1) / 2) + 1 = k + 1 := by omega
        rw [Nat.mul_mod_mod, ← pow_succ', hmul]

private lemma prime_mem_product {p : ℕ} (hp : p.Prime) (L : List ℕ)
    (pr : ∀ q ∈ L, q.Prime) (dv : p ∣ L.prod) : p ∈ L := by
  induction L with
  | nil => exact (hp.not_dvd_one dv).elim
  | cons a L ih =>
    rw [List.prod_cons] at dv
    rcases hp.dvd_mul.mp dv with left | right
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hp (pr a (by simp))).mp left))
    · exact List.mem_cons.mpr (.inr (ih (fun q hq => pr q (by simp [hq])) right))

private lemma zmod_pow_eq_one_iff {n g e : ℕ} (hn : 1 < n) :
    ((g : ZMod n) ^ e = 1) ↔ modPow g e n = 1 := by
  have : NeZero n := ⟨by omega⟩
  rw [modPow_eq, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod n), ZMod.natCast_eq_natCast_iff]
  change g ^ e % n = 1 % n ↔ g ^ e % n = 1
  rw [Nat.mod_eq_of_lt hn]

private lemma checked_lucas_fast (n g : ℕ) (L : List ℕ) (hn : 1 < n)
    (fact : n - 1 = L.prod) (pr : ∀ q ∈ L, Nat.Prime q)
    (one : modPow g (n - 1) n = 1)
    (rest : ∀ q ∈ L, modPow g ((n - 1) / q) n ≠ 1) : n.Prime := by
  apply lucas_primality n (g : ZMod n) ((zmod_pow_eq_one_iff hn).mpr one)
  intro q hq dv
  have hmem := prime_mem_product hq L pr (fact ▸ dv)
  exact (mt (zmod_pow_eq_one_iff hn).mp) (rest q hmem)

private def primesLt100 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private lemma tiny_primes_lt_10 : ∀ d : Fin 10, Nat.Prime d.val →
    d.val ∈ ([2, 3, 5, 7] : List ℕ) := by
  decide +kernel

private lemma primesLt100_ok : ∀ q ∈ primesLt100, Nat.Prime q := by
  intro q hq
  have hchk : primesLt100.all (fun n =>
      2 ≤ n && n < 100 && ([2, 3, 5, 7] : List ℕ).all (fun d => n ≤ d || n % d != 0)) = true := by
    decide +kernel
  rw [List.all_eq_true] at hchk
  have hok := hchk q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne] at hok
  obtain ⟨⟨hq2, hq100⟩, hdivs⟩ := hok
  by_contra hnp
  have hmp : q.minFac.Prime := Nat.minFac_prime (by omega)
  have hmd : q.minFac ∣ q := Nat.minFac_dvd q
  have hms : q.minFac * q.minFac ≤ q := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hm10 : q.minFac < 10 := by nlinarith
  have hmm := tiny_primes_lt_10 ⟨q.minFac, hm10⟩ hmp
  rcases hdivs q.minFac hmm with hle | hne
  · have := Nat.minFac_le (by omega : 0 < q)
    have : q.minFac = q := by omega
    exact hnp (this ▸ hmp)
  · exact hne (Nat.mod_eq_zero_of_dvd hmd)

private def smallPrimesUsed : List ℕ := [2, 3, 5, 11, 13, 17, 31, 53, 89, 193, 859, 881, 4283]

private lemma smallPrimesUsed_ok : ∀ q ∈ smallPrimesUsed, Nat.Prime q := by
  intro q hq
  have hchk : smallPrimesUsed.all (fun n =>
      2 ≤ n && n < 10000 && (n ∈ primesLt100 || primesLt100.all (fun d => n % d != 0))) = true := by
    decide +kernel
  rw [List.all_eq_true] at hchk
  have hok := hchk q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne] at hok
  obtain ⟨⟨hq2, hq10k⟩, hchoice⟩ := hok
  rcases hchoice with hmem | hdivs
  · exact primesLt100_ok q hmem
  · by_contra hnp
    have hmp : q.minFac.Prime := Nat.minFac_prime (by omega)
    have hmd : q.minFac ∣ q := Nat.minFac_dvd q
    have hms : q.minFac * q.minFac ≤ q := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hm100 : q.minFac < 100 := by nlinarith
    have hcomp : (List.range 100).all (fun d =>
        d < 2 || d ∈ primesLt100 || ([2, 3, 5, 7] : List ℕ).any (fun r => 2 ≤ r && r < d && d % r == 0)) = true := by
      decide +kernel
    rw [List.all_eq_true] at hcomp
    have hc := hcomp q.minFac (List.mem_range.mpr hm100)
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    rcases hc with (h2 | hmem) | ⟨r, _, ⟨hr2, hrlt⟩, hrmod⟩
    · exact absurd hmp.two_le (by omega)
    · exact hdivs q.minFac hmem (Nat.mod_eq_zero_of_dvd hmd)
    · exfalso
      rcases hmp.eq_one_or_self_of_dvd r (Nat.dvd_of_mod_eq_zero hrmod) with rfl | rfl <;> omega

private def lucasCerts : List (ℕ × ℕ × List ℕ) :=
  [
    (18869, 2, [2, 2, 53, 89]),
    (18899, 2, [2, 11, 859]),
    (898621, 2, [2, 2, 3, 5, 17, 881]),
    (1588761719, 17, [2, 31, 31, 193, 4283]),
    (1588761929, 3, [2, 2, 2, 13, 17, 898621])
  ]

private def certPrimes : List ℕ := lucasCerts.map Prod.fst

private lemma lucasCerts_chk :
    lucasCerts.all (fun e =>
      1 < e.1 && e.1 - 1 == e.2.2.prod &&
      modPow e.2.1 (e.1 - 1) e.1 == 1 &&
      e.2.2.all (fun q => (q ∈ smallPrimesUsed || q ∈ certPrimes) && modPow e.2.1 ((e.1 - 1) / q) e.1 != 1)) = true := by
  decide +kernel

private lemma certs_all_prime : ∀ p : ℕ, p ∈ certPrimes → Nat.Prime p := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp
    dsimp only [certPrimes] at hp
    rw [List.mem_map] at hp
    obtain ⟨e, he_mem, rfl⟩ := hp
    have hall := lucasCerts_chk
    rw [List.all_eq_true] at hall
    have he := hall e he_mem
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq,
      beq_iff_eq, bne_iff_ne] at he
    obtain ⟨⟨⟨hgt1, hfact⟩, hone⟩, hrest⟩ := he
    refine checked_lucas_fast e.1 e.2.1 e.2.2 hgt1 hfact (fun q hq => ?_) hone (fun q hq => (hrest q hq).2)
    rcases (hrest q hq).1 with hsm | hcert
    · exact smallPrimesUsed_ok q hsm
    · have hqdvd : q ∣ e.2.2.prod := List.dvd_prod hq
      rw [← hfact] at hqdvd
      have hqle : q ≤ e.1 - 1 := Nat.le_of_dvd (by omega) hqdvd
      exact ih q (by omega) hcert

-- 2. Verified GoodPair n p q witnesses for 0 ≤ n ≤ 4

private lemma primeFactors_mul_prime {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    (p * m).primeFactors = insert p m.primeFactors := by
  rw [Nat.primeFactors_mul hp.ne_zero hm, hp.primeFactors, Finset.singleton_union]

private lemma composite_gap_of_witnesses (p gap : ℕ) (ws : List ℕ)
    (hlen : ws.length = gap - 1)
    (hchk : (List.zipWith (fun d q => 1 < q && q < p + d && (p + d) % q == 0)
      (List.range' 1 (gap - 1)) ws).all id = true) :
    ∀ r : ℕ, p < r → r < p + gap → ¬ r.Prime := by
  intro r hpr hrq hrp
  have hi : r - p - 1 < gap - 1 := by omega
  have h1 : r - p - 1 < (List.range' 1 (gap - 1)).length := by simp [hi]
  have h2 : r - p - 1 < ws.length := by omega
  rw [List.all_eq_true] at hchk
  have hmem : (1 < ws[r - p - 1] && ws[r - p - 1] < p + (1 + (r - p - 1)) &&
      (p + (1 + (r - p - 1))) % ws[r - p - 1] == 0) ∈
      List.zipWith (fun d q => 1 < q && q < p + d && (p + d) % q == 0)
        (List.range' 1 (gap - 1)) ws := by
    rw [List.mem_iff_getElem]
    exact ⟨r - p - 1, by simp [hi, h2], by simp only [List.getElem_zipWith, List.getElem_range', one_mul]⟩
  have hrow := hchk _ hmem
  simp only [id_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrow
  obtain ⟨⟨hq1, hqlt⟩, hmod⟩ := hrow
  have heq : p + (1 + (r - p - 1)) = r := by omega
  rw [heq] at hqlt hmod
  rcases hrp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

private lemma goodPair_0 : GoodPair 0 2 3 := by
  refine ⟨Nat.prime_two, Nat.prime_three, by decide, fun r h1 h2 => by omega, ?_⟩
  rw [← Nat.primeFactors_gcd (by decide : 2 + 1 ≠ 0) (by decide : 3 + 1 ≠ 0)]
  rw [show Nat.gcd (2 + 1) (3 + 1) = 1 by decide]
  simp

private lemma goodPair_1 : GoodPair 1 3 5 := by
  refine ⟨Nat.prime_three, Nat.prime_five, by decide, ?_, ?_⟩
  · intro r h1 h2
    have : r = 4 := by omega
    subst this
    decide
  · rw [← Nat.primeFactors_gcd (by decide : 3 + 1 ≠ 0) (by decide : 5 + 1 ≠ 0)]
    rw [show Nat.gcd (3 + 1) (5 + 1) = 2 by decide, Nat.prime_two.primeFactors]
    simp

private lemma goodPair_2 : GoodPair 2 23 29 := by
  refine ⟨by norm_num, by norm_num, by decide, ?_, ?_⟩
  · intro r h1 h2 hrp
    have : r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num at hrp
  · rw [← Nat.primeFactors_gcd (by decide : 23 + 1 ≠ 0) (by decide : 29 + 1 ≠ 0)]
    rw [show Nat.gcd (23 + 1) (29 + 1) = 2 * 3 by decide,
      primeFactors_mul_prime Nat.prime_two (by decide), Nat.prime_three.primeFactors,
      Finset.card_insert_of_notMem (by decide), Finset.card_singleton]

private lemma goodPair_3 : GoodPair 3 18869 18899 := by
  have hp : Nat.Prime 18869 := certs_all_prime 18869 (by decide +kernel)
  have hq : Nat.Prime 18899 := certs_all_prime 18899 (by decide +kernel)
  have hgap : ∀ r : ℕ, 18869 < r → r < 18899 → ¬ r.Prime := by
    have hchk : (List.zipWith (fun d q => 1 < q && q < 18869 + d && (18869 + d) % q == 0)
        (List.range' 1 (30 - 1)) ([2, 113, 2, 3, 2, 5, 2, 43, 2, 3, 2, 79, 2, 23, 2, 3, 2, 11, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2] : List ℕ)).all id = true := by
      decide +kernel
    exact composite_gap_of_witnesses 18869 30 [2, 113, 2, 3, 2, 5, 2, 43, 2, 3, 2, 79, 2, 23, 2, 3, 2, 11, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2] (by decide +kernel) hchk
  refine ⟨hp, hq, by decide, hgap, ?_⟩
  rw [← Nat.primeFactors_gcd (by decide : 18869 + 1 ≠ 0) (by decide : 18899 + 1 ≠ 0)]
  rw [show Nat.gcd (18869 + 1) (18899 + 1) = 2 * (3 * 5) by decide,
    primeFactors_mul_prime Nat.prime_two (by decide),
    primeFactors_mul_prime Nat.prime_three (by decide), Nat.prime_five.primeFactors,
    Finset.card_insert_of_notMem (by decide), Finset.card_insert_of_notMem (by decide),
    Finset.card_singleton]

private lemma goodPair_4 : GoodPair 4 1588761719 1588761929 := by
  have hp : Nat.Prime 1588761719 := certs_all_prime 1588761719 (by decide +kernel)
  have hq : Nat.Prime 1588761929 := certs_all_prime 1588761929 (by decide +kernel)
  have hgap : ∀ r : ℕ, 1588761719 < r → r < 1588761929 → ¬ r.Prime := by
    have hchk : (List.zipWith (fun d q => 1 < q && q < 1588761719 + d && (1588761719 + d) % q == 0)
        (List.range' 1 (210 - 1)) ([2, 43, 2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2, 13, 2, 3, 2, 137, 2, 97, 2, 3, 2, 2203, 2, 5, 2, 3, 2, 31, 2, 151, 2, 3, 2, 5, 2, 11, 2, 3, 2, 53, 2, 1783, 2, 3, 2, 41, 2, 7, 2, 3, 2, 31883, 2, 5, 2, 3, 2, 11, 2, 29, 2, 3, 2, 5, 2, 107, 2, 3, 2, 563, 2, 2089, 2, 3, 2, 7, 2, 139, 2, 3, 2, 1993, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 19, 2, 3, 2, 47, 2, 11, 2, 3, 2, 19073, 2, 12527, 2, 3, 2, 37, 2, 5, 2, 3, 2, 7, 2, 20129, 2, 3, 2, 5, 2, 83, 2, 3, 2, 2531, 2, 7, 2, 3, 2, 197, 2, 12157, 2, 3, 2, 13, 2, 5, 2, 3, 2, 23, 2, 457, 2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2, 3137, 2, 3, 2, 521, 2, 11, 2, 3, 2, 19, 2, 5, 2, 3, 2, 337, 2, 1049, 2, 3, 2, 5, 2, 37, 2, 3, 2, 11, 2, 19759, 2, 3, 2, 281, 2, 103, 2, 3, 2, 7, 2, 5, 2, 3, 2] : List ℕ)).all id = true := by
      decide +kernel
    exact composite_gap_of_witnesses 1588761719 210 [2, 43, 2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2, 13, 2, 3, 2, 137, 2, 97, 2, 3, 2, 2203, 2, 5, 2, 3, 2, 31, 2, 151, 2, 3, 2, 5, 2, 11, 2, 3, 2, 53, 2, 1783, 2, 3, 2, 41, 2, 7, 2, 3, 2, 31883, 2, 5, 2, 3, 2, 11, 2, 29, 2, 3, 2, 5, 2, 107, 2, 3, 2, 563, 2, 2089, 2, 3, 2, 7, 2, 139, 2, 3, 2, 1993, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 19, 2, 3, 2, 47, 2, 11, 2, 3, 2, 19073, 2, 12527, 2, 3, 2, 37, 2, 5, 2, 3, 2, 7, 2, 20129, 2, 3, 2, 5, 2, 83, 2, 3, 2, 2531, 2, 7, 2, 3, 2, 197, 2, 12157, 2, 3, 2, 13, 2, 5, 2, 3, 2, 23, 2, 457, 2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2, 3137, 2, 3, 2, 521, 2, 11, 2, 3, 2, 19, 2, 5, 2, 3, 2, 337, 2, 1049, 2, 3, 2, 5, 2, 37, 2, 3, 2, 11, 2, 19759, 2, 3, 2, 281, 2, 103, 2, 3, 2, 7, 2, 5, 2, 3, 2] (by decide +kernel) hchk
  refine ⟨hp, hq, by decide, hgap, ?_⟩
  rw [← Nat.primeFactors_gcd (by decide : 1588761719 + 1 ≠ 0) (by decide : 1588761929 + 1 ≠ 0)]
  rw [show Nat.gcd (1588761719 + 1) (1588761929 + 1) = 2 * (3 * (5 * 7)) by decide,
    primeFactors_mul_prime Nat.prime_two (by decide),
    primeFactors_mul_prime Nat.prime_three (by decide),
    primeFactors_mul_prime Nat.prime_five (by decide),
    (by norm_num : Nat.Prime 7).primeFactors,
    Finset.card_insert_of_notMem (by decide), Finset.card_insert_of_notMem (by decide),
    Finset.card_insert_of_notMem (by decide), Finset.card_singleton]

-- 3. Parity split for 5 ≤ n and main reduction

/-- Residual Hypothesis 1 (even counts `6 ≤ n`): existence of a consecutive prime pair
`(p, q)` whose successors share exactly `n` prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → Even n → ∃ p q : ℕ, GoodPair n p q

/-- Residual Hypothesis 2 (odd counts `5 ≤ n`): existence of a consecutive prime pair
`(p, q)` whose successors share exactly `n` prime factors. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → Odd n → ∃ p q : ℕ, GoodPair n p q

theorem main : H1 → H2 → OMA.R_oeis_a002110_R1.H1 := by
  intro h1 h2 n
  by_cases hn4 : n ≤ 4
  · have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, 3, goodPair_0⟩
    · exact ⟨3, 5, goodPair_1⟩
    · exact ⟨23, 29, goodPair_2⟩
    · exact ⟨18869, 18899, goodPair_3⟩
    · exact ⟨1588761719, 1588761929, goodPair_4⟩
  have hn5 : 5 ≤ n := by omega
  rcases Nat.even_or_odd n with hev | hodd
  · have hn6 : 6 ≤ n := by
      obtain ⟨t, rfl⟩ := hev
      omega
    exact h1 n hn6 hev
  · exact h2 n hn5 hodd

end OMA.R_oeis_a002110_R1_H1_R1
