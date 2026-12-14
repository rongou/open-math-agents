-- Credit: @MBimrose
import OMAReductions.R_oeis_a067843_R1_H2_R1

-- Reduction oeis-a067843.R1.H2.R1.H3.R2 of step oeis-a067843.R1.H2.R1.H3

/-!
# Step H3 of A067843 (`b` even, `q ≡ 2 mod 3`): the sharpened 2-adic split

This is the same target as `oeis-a067843.R1.H2.R1.H3.R1` — for a prime `q ≡ 3 (mod 4)`,
`q ≡ 2 (mod 3)`, `q ≥ 7`, `b` even, `b ≥ 2`, with `N = 2 q^b - 3`,
`φ(N) + 2 ≠ φ(q^b) = q^(b-1) (q - 1)` — but with the residual **narrowed by 124 bits** and the
ratio bound **proved**.

## What R1 assumed and what R2 assumes

`R1` split on `64 ∣ q^(b-1)·((q-1)/2) - 1` and left the `64 ∣ …` residue class open (`H1`), which
is about 3.125% of all eligible pairs `(q, b)` and has members like `q = 383, b = 2`.

R2 instead splits on `2^130 ∣ q^(b-1)·((q-1)/2) - 1`.  The intermediate range
`64 ∣ X` but `2^130 ∤ X` is now **proved** below (`medium_v2`): in that regime one has
`v₂(φ N) ≤ 129`, hence `ω(N) ≤ 129`, and the `130`-prime greedy ratio bound
`∏_{p ∣ N} p/(p-1) < 2` (whose input is that every `p ∣ N` satisfies `p ≡ 1, 5, 19, 23 (mod 24)`,
because `6` is a quadratic residue mod `p`) contradicts `2 φ(N) > N > 2 φ(N)`.

* `H2` — two finite greedy ratio facts.  **Both are proved, axiom-clean**, in
  `proofs/oeis-a067843.R1.H2.R1.H3.lean`: `H2.1` is the six-prime bound (used in `small_v2`) and
  `H2.2` is the `130`-prime bound `ratio_bound_130` (worker 6.4.10: 391 lines, no `native_decide`,
  `#print axioms` = `[propext, Classical.choice, Quot.sound]`).  They are kept as a hypothesis only
  because the reduction must be self-contained.
* `H1` — the residual: the same statement restricted to
  `2^130 ∣ q^(b-1)·((q-1)/2) - 1`, i.e. (by the 2-adic law `v₂(q^(b-1)·u - 1) = v₂(q+1) - 1`)
  `q ≡ -1 (mod 2^131)`, so `q ≥ 2.72·10^39`.  **This is the only unproved statement**, and it is
  strictly weaker than R1's `H1`: every pair in R2's `H1` is a pair in R1's.

So relative to R1: `H1` strictly weakened, `H2` extended by the `130`-prime bound (R1 had only the six-prime bound), and the gap between them
decided.  `130` is exact: the product over the `131` smallest admissible primes is
`2.00005716… > 2`, while the first `130` give `1.99894663… < 2`.
-/

namespace OMA.R_oeis_a067843_R1_H2_R1_H3_R2

open Nat Finset
open scoped BigOperators

/-- The residual: as `H3`, but with `2^130 ∣ q^(b-1)·((q-1)/2) - 1` in place of R1's
`64 ∣ …` — equivalently `q ≡ -1 (mod 2^131)`, `q ≥ 2.72·10^39`.  Under the assumed equation this is
`v₂(φ (2 q^b - 3)) ≥ 131`, where the ratio bound can no longer be applied. -/
def H1 : Prop :=
  ∀ q b : ℕ, q.Prime → q % 4 = 3 → q % 3 = 2 → 7 ≤ q → Even b → 2 ≤ b →
    2 ^ 130 ∣ q ^ (b - 1) * ((q - 1) / 2) - 1 →
    Nat.totient (2 * q ^ b - 3) + 2 ≠ Nat.totient (q ^ b)

/-- The two greedy ratio facts.  `H2.1`: an odd `N ≠ 1` not divisible by `3` with at most six
distinct prime factors satisfies `N < 2 φ(N)`.  `H2.2`: at most `130` primes `≡ 1, 5, 19, 23
(mod 24)` give `∏ p/(p-1) < 2`.  Both are proved in `proofs/oeis-a067843.R1.H2.R1.H3.lean`. -/
def H2 : Prop :=
  (∀ N : ℕ, Odd N → ¬ 3 ∣ N → 1 < N → N.primeFactors.card ≤ 6 → N < 2 * Nat.totient N) ∧
    (∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → (∀ p ∈ S, p % 24 ∈ ({1, 5, 19, 23} : Finset ℕ)) →
      S.card ≤ 130 → (∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))) < 2)

lemma two_pow_card_dvd_totient {N : ℕ} (hN : Odd N) (hN1 : 1 < N) :
    2 ^ N.primeFactors.card ∣ Nat.totient N := by
  have hN0 : N ≠ 0 := by omega
  -- Euler's product formula: `φ N = (N / ∏ p, p) * ∏ p, (p - 1)`, so it suffices to find the
  -- `#primeFactors` factors `2` inside the product.
  rw [Nat.totient_eq_div_primeFactors_mul]
  refine Dvd.dvd.mul_left ?_ _
  -- a product of `#s` even numbers is divisible by `2 ^ #s`
  have key : ∀ s : Finset ℕ, (∀ p ∈ s, 2 ∣ p - 1) → 2 ^ s.card ∣ ∏ p ∈ s, (p - 1) := by
    intro s
    induction s using Finset.induction with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hs
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      exact mul_dvd_mul (hs a (Finset.mem_insert_self a s))
        (ih fun p hp => hs p (Finset.mem_insert_of_mem hp))
  refine key N.primeFactors fun p hp => ?_
  have hpodd : Odd p := Odd.of_dvd_nat hN (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨k, hk⟩ := hpodd
  exact ⟨k, by omega⟩


lemma factorization_two_totient {q b : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3) (hb2 : 2 ≤ b)
    (h : Nat.totient (2 * q ^ b - 3) + 2 = Nat.totient (q ^ b)) :
    (Nat.totient (2 * q ^ b - 3)).factorization 2
      = 1 + (q ^ (b - 1) * ((q - 1) / 2) - 1).factorization 2 := by
  have hb0 : 0 < b := by omega
  -- `q = 4 * (q / 4) + 3`, so `q` is odd and `q - 1 = 2 * ((q - 1) / 2)`
  have hqeq : q = 4 * (q / 4) + 3 := by
    have := Nat.div_add_mod q 4
    omega
  have hm : q - 1 = 2 * (2 * (q / 4) + 1) := by omega
  have hdiv : 2 * (2 * (q / 4) + 1) / 2 = 2 * (q / 4) + 1 :=
    Nat.mul_div_right _ (by norm_num : 0 < 2)
  have hq1 : q - 1 = 2 * ((q - 1) / 2) := by
    rw [hm, hdiv]
  have hu : 0 < (q - 1) / 2 := by
    rw [hm, hdiv]
    omega
  -- `φ (q ^ b) = q ^ (b - 1) * (q - 1)`
  have htot : Nat.totient (q ^ b) = q ^ (b - 1) * (q - 1) := Nat.totient_prime_pow hq hb0
  rw [htot] at h
  -- `q ^ (b - 1) * (q - 1) = 2 * (q ^ (b - 1) * ((q - 1) / 2))`
  have hA : q ^ (b - 1) * (q - 1) = 2 * (q ^ (b - 1) * ((q - 1) / 2)) := by
    conv_lhs => rw [hq1]
    ring
  have hu1 : 1 ≤ (q - 1) / 2 := hu
  have hpow3 : 3 ≤ q ^ (b - 1) := by
    have h3 : 3 ≤ q := by omega
    have h1 : 1 ≤ b - 1 := by omega
    calc 3 ≤ q := h3
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ (b - 1) := Nat.pow_le_pow_right hq.pos h1
  have ht : 3 ≤ q ^ (b - 1) * ((q - 1) / 2) := by
    calc 3 = 3 * 1 := by norm_num
      _ ≤ q ^ (b - 1) * ((q - 1) / 2) := Nat.mul_le_mul hpow3 hu1
  have hApos : 0 < q ^ (b - 1) * ((q - 1) / 2) := Nat.mul_pos (pow_pos hq.pos _) hu
  set X := q ^ (b - 1) * ((q - 1) / 2) - 1 with hX
  have hX0 : X ≠ 0 := by omega
  -- the equation turns into `φ N = 2 * X`
  have hphi : Nat.totient (2 * q ^ b - 3) = 2 * X := by omega
  rw [hphi, Nat.factorization_mul (by norm_num : (2 : ℕ) ≠ 0) hX0]
  simp [Nat.Prime.factorization_self Nat.prime_two]

/-- If `q ≡ 2 (mod 3)` and `b` is even then `q ^ b ≡ 1 (mod 3)`. -/
lemma pow_mod_three_of_even {q b : ℕ} (hq3 : q % 3 = 2) (hbe : Even b) : q ^ b % 3 = 1 := by
  have h2b : (2 : ℕ) ^ b % 3 = 1 := by
    obtain ⟨s, rfl⟩ := hbe
    rw [show (2 : ℕ) ^ (s + s) = 4 ^ s by rw [pow_add, ← mul_pow]; norm_num]
    induction s with
    | zero => simp
    | succ k ih => simp [pow_succ, Nat.mul_mod, ih]
  rw [Nat.pow_mod, hq3, h2b]

/-- `q` is odd, hence `q - 1 = 2 * ((q - 1) / 2)`. -/
lemma two_mul_div_two {q : ℕ} (hq : Odd q) : q - 1 = 2 * ((q - 1) / 2) := by
  rcases hq with ⟨t, ht⟩
  omega

/-- **The proved case.**  If `64 ∤ q^(b-1) * ((q-1)/2) - 1` there is no solution. -/
lemma small_v2 (h2 : H2) (q b : ℕ) (hq : q.Prime) (hq4 : q % 4 = 3) (hq3 : q % 3 = 2)
    (hb2 : 2 ≤ b) (hbe : Even b) (h64 : ¬ 64 ∣ q ^ (b - 1) * ((q - 1) / 2) - 1) :
    Nat.totient (2 * q ^ b - 3) + 2 ≠ Nat.totient (q ^ b) := by
  -- set up the notation
  set N := 2 * q ^ b - 3 with hN
  set Q := q ^ (b - 1) * (q - 1) with hQ
  set X := q ^ (b - 1) * ((q - 1) / 2) - 1 with hX
  have hq2 : 2 ≤ q := hq.two_le
  have hqodd : Odd q := by rw [Nat.odd_iff]; omega
  have hq3le : 3 ≤ q := by rcases hqodd with ⟨t, ht⟩; omega
  have hqb : q ≤ q ^ b := Nat.le_self_pow (by omega) q
  have hP2 : 2 ≤ q ^ b := le_trans hq2 hqb
  -- basic shape of N
  have hNodd : Odd N := ⟨q ^ b - 2, by omega⟩
  have hN1 : 1 < N := by omega
  have hN3 : 3 ≤ N := by omega
  -- 3 does not divide N, because q ^ b ≡ 1 (mod 3)
  have hpow3 : q ^ b % 3 = 1 := pow_mod_three_of_even hq3 hbe
  have hNmod : N % 3 = 2 := by omega
  have h3N : ¬ 3 ∣ N := by
    intro hd
    rw [Nat.mod_eq_zero_of_dvd hd] at hNmod
    omega
  intro h
  -- the equation forces `φ N = Q - 2`
  have hfac := factorization_two_totient hq hq4 hb2 h
  rw [← hX] at hfac
  rw [← hN] at hfac
  have hphi : Nat.totient (q ^ b) = Q := Nat.totient_prime_pow hq (by omega)
  rw [hphi] at h
  have hphiN : Nat.totient N = Q - 2 := by omega
  have hQ0 : 0 < Nat.totient N := Nat.totient_pos.mpr (by omega)
  -- hence `v₂(φ N) = 1 + v₂ X ≤ 6`
  have hXpos : 0 < X := by
    have h2 : 1 ≤ (q - 1) / 2 := by omega
    have h3 : 3 ≤ q ^ (b - 1) := by
      calc 3 ≤ q := hq3le
        _ ≤ q ^ (b - 1) := Nat.le_self_pow (by omega) q
    have h4 : 3 ≤ q ^ (b - 1) * ((q - 1) / 2) := by
      calc 3 = 3 * 1 := by norm_num
        _ ≤ q ^ (b - 1) * ((q - 1) / 2) := Nat.mul_le_mul h3 h2
    omega
  have hX0 : X ≠ 0 := hXpos.ne'
  have hXle : X.factorization 2 ≤ 5 := by
    by_cases hle : X.factorization 2 ≤ 5
    · exact hle
    · exfalso
      apply h64
      rw [show (64 : ℕ) = 2 ^ 6 by norm_num]
      exact (Nat.prime_two.pow_dvd_iff_le_factorization (n := X) hX0).mpr (by omega)
  -- so ω(N) ≤ 6
  have hdvd : 2 ^ N.primeFactors.card ∣ Nat.totient N := two_pow_card_dvd_totient hNodd hN1
  have hcard : N.primeFactors.card ≤ 6 := by
    have hle : N.primeFactors.card ≤ (Nat.totient N).factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (n := Nat.totient N) hQ0.ne').mp hdvd
    omega
  -- hence `2 φ(N) > N`
  have hgt : N < 2 * Nat.totient N := h2.1 N hNodd h3N hN1 hcard
  -- but the equation gives `2 φ(N) < N`
  have hQP : Q ≤ q ^ b := by
    rw [hQ]
    calc q ^ (b - 1) * (q - 1) ≤ q ^ (b - 1) * q := Nat.mul_le_mul_left _ (by omega)
      _ = q ^ b := by
        rw [mul_comm, ← Nat.pow_succ']
        congr 1
        omega
  have hQ2 : 2 ≤ Q := by
    have h1 : 1 ≤ q - 1 := by omega
    have h2 : 2 ≤ q ^ (b - 1) := le_trans hq2 (Nat.le_self_pow (by omega) q)
    calc 2 = 2 * 1 := by norm_num
      _ ≤ q ^ (b - 1) * (q - 1) := Nat.mul_le_mul h2 h1
      _ = Q := hQ.symm
  omega

open Nat

lemma isSquare_zmod_three_iff (x : ZMod 3) : IsSquare x ↔ x = 0 ∨ x = 1 := by
  have h : ∀ y : ZMod 3, (∃ r, y = r * r) ↔ y = 0 ∨ y = 1 := by decide
  exact h x

lemma isSquare_zmod_three_nat {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    IsSquare (p : ZMod 3) ↔ p % 3 = 1 := by
  have hpmod : p % 3 = 1 ∨ p % 3 = 2 := by
    have hlt : p % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have hne : p % 3 ≠ 0 := by
      intro h0
      have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      have : p = 3 := (hp.dvd_iff_eq (by norm_num)).mp hd
      exact hp3 this
    omega
  rw [show (p : ZMod 3) = (p % 3 : ℕ) from by rw [ZMod.natCast_mod]]
  rcases hpmod with h | h <;> rw [h] <;> rw [isSquare_zmod_three_iff] <;> decide

lemma isSquare_three_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    IsSquare (3 : ZMod p) ↔ p % 12 = 1 ∨ p % 12 = 11 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (3 : ℕ).Prime := ⟨by norm_num⟩
  have hpodd : p % 2 = 1 := (hp.mod_two_eq_one_iff_ne_two).mpr hp2
  have hpmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  have hp3ne : p % 3 ≠ 0 := by
    intro h0
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    exact hp3 ((hp.dvd_iff_eq (by norm_num)).mp hd)
  have b3 : p % 3 < 3 := Nat.mod_lt _ (by norm_num)
  change IsSquare ((3 : ℕ) : ZMod p) ↔ p % 12 = 1 ∨ p % 12 = 11
  have b12 : p % 12 < 12 := Nat.mod_lt _ (by norm_num)
  have e4 : p % 12 % 4 = p % 4 := Nat.mod_mod_of_dvd p (by norm_num : 4 ∣ 12)
  have e3 : p % 12 % 3 = p % 3 := Nat.mod_mod_of_dvd p (by norm_num : 3 ∣ 12)
  rcases hpmod4 with h4 | h4
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := p) (q := 3) h4 (by norm_num),
      isSquare_zmod_three_nat hp hp3]
    omega
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p := p) (q := 3) h4 (by norm_num) hp3,
      isSquare_zmod_three_nat hp hp3]
    omega

lemma primeFactors_mod24 {q b p : ℕ} (hq : q.Prime) (hq3 : q % 3 = 2) (hb : Even b) (hb2 : 2 ≤ b)
    (hp : p.Prime) (hpN : p ∣ 2 * q ^ b - 3) :
    p % 24 ∈ ({1, 5, 19, 23} : Finset ℕ) := by
  -- `2 * q^b - 3` is odd and at least `5`.
  have hqb : 4 ≤ q ^ b := by
    have h1 : 2 ^ 2 ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb2
    have h2 : 2 ^ b ≤ q ^ b := Nat.pow_le_pow_left hq.two_le b
    omega
  have hN3 : 3 ≤ 2 * q ^ b := by omega
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hodd : (2 * q ^ b - 3) % 2 = 1 := by omega
    have hzero : (2 * q ^ b - 3) % 2 = 0 := Nat.mod_eq_zero_of_dvd hpN
    omega
  have hp3 : p ≠ 3 := by
    rintro rfl
    have hmod0 : (2 * q ^ b - 3) % 3 = 0 := Nat.mod_eq_zero_of_dvd hpN
    have hmod : (2 * q ^ b) % 3 = 0 := by omega
    have hdiv : 3 ∣ 2 * q ^ b := Nat.dvd_of_mod_eq_zero hmod
    have h3p : (3 : ℕ).Prime := by norm_num
    have h3qb : 3 ∣ q ^ b := by
      rcases h3p.dvd_mul.mp hdiv with h | h
      · norm_num at h
      · exact h
    have h3q : 3 ∣ q := h3p.dvd_of_dvd_pow h3qb
    have : q % 3 = 0 := Nat.mod_eq_zero_of_dvd h3q
    omega
  have hp6 : (6 : ZMod p) ≠ 0 := by
    change ((6 : ℕ) : ZMod p) ≠ 0
    intro hzero
    have hd : p ∣ 6 := (ZMod.natCast_eq_zero_iff 6 p).mp hzero
    have hd' : p ∣ 2 * 3 := by rw [show (6 : ℕ) = 2 * 3 from by norm_num] at hd; exact hd
    rcases hp.dvd_mul.mp hd' with h | h
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h)
    · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h)
  -- In `ZMod p`, `2 * q^b = 3`.
  have hN : ((2 * q ^ b - 3 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpN
  have h2qb : (2 : ZMod p) * (q : ZMod p) ^ b = 3 := by
    have h := hN
    rw [Nat.cast_sub hN3] at h
    have h' : ((2 * q ^ b : ℕ) : ZMod p) = 3 := sub_eq_zero.mp h
    simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h'
  -- Hence `6` is a square in `ZMod p`.
  obtain ⟨m, hm⟩ := hb
  have hsq : IsSquare (6 : ZMod p) := by
    refine ⟨2 * (q : ZMod p) ^ m, ?_⟩
    have hgm : (q : ZMod p) ^ b = (q : ZMod p) ^ m * (q : ZMod p) ^ m := by
      rw [hm, pow_add]
    calc (6 : ZMod p) = 2 * 3 := by norm_num
      _ = 2 * ((2 : ZMod p) * (q : ZMod p) ^ b) := by rw [h2qb]
      _ = (2 * (q : ZMod p) ^ m) * (2 * (q : ZMod p) ^ m) := by rw [hgm]; ring
  -- Convert to an equality of Legendre symbols.
  have : Fact p.Prime := ⟨hp⟩
  have h6n : ((6 : ℕ) : ZMod p) ≠ 0 := by simpa using hp6
  have hsym : legendreSym p (6 : ℕ) = 1 := (legendreSym.eq_one_iff' p (a := 6) h6n).mpr hsq
  have hmul : legendreSym p (2 : ℤ) * legendreSym p (3 : ℤ) = 1 := by
    have h := hsym
    rw [show ((6 : ℕ) : ℤ) = 2 * 3 from by norm_num, legendreSym.mul] at h
    exact h
  have h2n : ((2 : ℕ) : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hd)
  have h3n : ((3 : ℕ) : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp hz
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hd)
  have h2z : ((2 : ℤ) : ZMod p) ≠ 0 := by simpa using h2n
  have h3z : ((3 : ℤ) : ZMod p) ≠ 0 := by simpa using h3n
  have hs2 := legendreSym.eq_one_or_neg_one p h2z
  have hs3 := legendreSym.eq_one_or_neg_one p h3z
  have heq : legendreSym p (2 : ℤ) = legendreSym p (3 : ℤ) := by
    rcases hs2 with h2 | h2 <;> rcases hs3 with h3 | h3
    · rw [h2, h3]
    · rw [h2, h3] at hmul; norm_num at hmul
    · rw [h2, h3] at hmul; norm_num at hmul
    · rw [h2, h3]
  have hiff : IsSquare (2 : ZMod p) ↔ IsSquare (3 : ZMod p) := by
    change IsSquare ((2 : ℕ) : ZMod p) ↔ IsSquare ((3 : ℕ) : ZMod p)
    have heq' : legendreSym p ((2 : ℕ) : ℤ) = legendreSym p ((3 : ℕ) : ℤ) := by simpa using heq
    rw [← legendreSym.eq_one_iff' p (a := 2) h2n, ← legendreSym.eq_one_iff' p (a := 3) h3n, heq']
  have hA : IsSquare (2 : ZMod p) ↔ p % 8 = 1 ∨ p % 8 = 7 :=
    ZMod.exists_sq_eq_two_iff hp2
  have hB : IsSquare (3 : ZMod p) ↔ p % 12 = 1 ∨ p % 12 = 11 :=
    isSquare_three_iff hp hp2 hp3
  have hpodd : p % 2 = 1 := (hp.mod_two_eq_one_iff_ne_two).mpr hp2
  have hp3ne : p % 3 ≠ 0 := by
    intro h0
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    exact hp3 ((hp.dvd_iff_eq (by norm_num)).mp hd)
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases h2sq : IsSquare (2 : ZMod p)
  · have h3sq : IsSquare (3 : ZMod p) := hiff.mp h2sq
    have h8 := hA.mp h2sq
    have h12 := hB.mp h3sq
    omega
  · have h3nsq : ¬ IsSquare (3 : ZMod p) := fun h => h2sq (hiff.mpr h)
    have h8 : ¬ (p % 8 = 1 ∨ p % 8 = 7) := fun h => h2sq (hA.mpr h)
    have h12 : ¬ (p % 12 = 1 ∨ p % 12 = 11) := fun h => h3nsq (hB.mpr h)
    have b8 : p % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have b12 : p % 12 < 12 := Nat.mod_lt _ (by norm_num)
    have h8' : p % 8 = 3 ∨ p % 8 = 5 := by omega
    have h12' : p % 12 = 5 ∨ p % 12 = 7 := by omega
    omega

lemma two_mul_totient_gt_130 (h2 : H2) {N : ℕ} (hN : 1 < N)
    (h24 : ∀ p ∈ N.primeFactors, p % 24 ∈ ({1, 5, 19, 23} : Finset ℕ))
    (hcard : N.primeFactors.card ≤ 130) : N < 2 * Nat.totient N := by
  have hS : ∀ p ∈ N.primeFactors, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have h5 : ∀ p ∈ N.primeFactors, 5 ≤ p := by
    intro p hp
    have hpp : p.Prime := hS p hp
    have hmem := h24 p hp
    by_contra hlt
    push Not at hlt
    have hp2 : 2 ≤ p := hpp.two_le
    interval_cases p
    · norm_num at hmem
    · norm_num at hmem
    · norm_num at hmem
  have hpos : (0 : ℚ) < ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
    refine Finset.prod_pos (fun p hp => ?_)
    have h5p : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast h5 p hp
    have h : (0 : ℚ) < (p : ℚ) - 1 := by linarith
    positivity
  have hratio : (∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1))) < 2 :=
    h2.2 _ hS h24 hcard
  have hinv : (∏ p ∈ N.primeFactors, (1 - ((p : ℕ) : ℚ)⁻¹))
      = (∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have h5p : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast h5 p hp
    have hp1 : (p : ℚ) - 1 ≠ 0 := by intro h; linarith
    have hpp : (p : ℚ) ≠ 0 := by intro h; linarith
    field_simp
  have hprod : (1 / 2 : ℚ) < ∏ p ∈ N.primeFactors, (1 - ((p : ℕ) : ℚ)⁻¹) := by
    rw [hinv]
    have h2 : (1 / 2 : ℚ) < 1 / (∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1))) :=
      one_div_lt_one_div_of_lt hpos hratio
    simpa [one_div] using h2
  have hNpos : (0 : ℚ) < (N : ℚ) := by
    have h : 0 < N := by omega
    exact_mod_cast h
  have hQ : (N : ℚ) < 2 * (Nat.totient N : ℚ) := by
    have htot := Nat.totient_eq_mul_prod_factors N
    rw [htot]
    have hmp : (N : ℚ) * (1 / 2) <
        (N : ℚ) * ∏ p ∈ N.primeFactors, (1 - ((p : ℕ) : ℚ)⁻¹) :=
      mul_lt_mul_of_pos_left hprod hNpos
    nlinarith [hmp]
  have hQ' : ((N : ℕ) : ℚ) < ((2 * Nat.totient N : ℕ) : ℚ) := by
    push_cast
    exact hQ
  exact_mod_cast hQ'

/-- **Sharpened boundary.**  If `64 ∣ q^(b-1)·((q-1)/2) - 1` but `2^130 ∤` it, there is no
solution.  Then `ω(N) ≤ 130`, and every prime factor `p` of `N = 2 q^b - 3` is
`≡ 1, 5, 19, 23 (mod 24)` (because `b` even gives `(2 q^(b/2))^2 ≡ 6 (mod p)`, so `6` is a
quadratic residue mod `p`); the `130`-prime product bound then gives `2 φ(N) > N`, while the
equation gives `2 φ(N) = N - 2 q^(b-1) - 1 < N`. -/

lemma medium_v2 (h2 : H2) (q b : ℕ) (hq : q.Prime) (hq4 : q % 4 = 3) (hq3 : q % 3 = 2)
    (hb2 : 2 ≤ b) (hbe : Even b) (h130 : ¬ 2 ^ 130 ∣ q ^ (b - 1) * ((q - 1) / 2) - 1) :
    Nat.totient (2 * q ^ b - 3) + 2 ≠ Nat.totient (q ^ b) := by
  set N := 2 * q ^ b - 3 with hN
  set Q := q ^ (b - 1) * (q - 1) with hQ
  set X := q ^ (b - 1) * ((q - 1) / 2) - 1 with hX
  have hq2 : 2 ≤ q := hq.two_le
  have hqodd : Odd q := by rw [Nat.odd_iff]; omega
  have hq3le : 3 ≤ q := by rcases hqodd with ⟨t, ht⟩; omega
  have hqb : q ≤ q ^ b := Nat.le_self_pow (by omega) q
  have hNodd : Odd N := ⟨q ^ b - 2, by omega⟩
  have hN1 : 1 < N := by omega
  have hpow3 : q ^ b % 3 = 1 := pow_mod_three_of_even hq3 hbe
  have hNmod : N % 3 = 2 := by omega
  have h3N : ¬ 3 ∣ N := by
    intro hd
    rw [Nat.mod_eq_zero_of_dvd hd] at hNmod
    omega
  have hXpos : 0 < X := by
    have h2 : 1 ≤ (q - 1) / 2 := by omega
    have h3 : 3 ≤ q ^ (b - 1) := by
      calc 3 ≤ q := hq3le
        _ ≤ q ^ (b - 1) := Nat.le_self_pow (by omega) q
    have h4 : 3 ≤ q ^ (b - 1) * ((q - 1) / 2) := by
      calc 3 = 3 * 1 := by norm_num
        _ ≤ q ^ (b - 1) * ((q - 1) / 2) := Nat.mul_le_mul h3 h2
    omega
  intro h
  have hfac := factorization_two_totient hq hq4 hb2 h
  rw [← hX] at hfac
  rw [← hN] at hfac
  have hphi : Nat.totient (q ^ b) = Q := Nat.totient_prime_pow hq (by omega)
  rw [hphi] at h
  have hphiN : Nat.totient N = Q - 2 := by omega
  have hQ0 : 0 < Nat.totient N := Nat.totient_pos.mpr (by omega)
  have hdvd : 2 ^ N.primeFactors.card ∣ Nat.totient N := two_pow_card_dvd_totient hNodd hN1
  have hcard : N.primeFactors.card ≤ 130 := by
    by_contra hcon
    push Not at hcon
    have hdvd2 : 2 ^ 131 ∣ Nat.totient N :=
      dvd_trans (pow_dvd_pow 2 (by omega : 131 ≤ N.primeFactors.card)) hdvd
    have hle : 131 ≤ (Nat.totient N).factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (n := Nat.totient N) hQ0.ne').mp hdvd2
    apply h130
    refine (Nat.prime_two.pow_dvd_iff_le_factorization (n := X) hXpos.ne').mpr ?_
    omega
  have h24 : ∀ p ∈ N.primeFactors, p % 24 ∈ ({1, 5, 19, 23} : Finset ℕ) := by
    intro p hp
    have hpp : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hpdvd : p ∣ N := (Nat.mem_primeFactors.mp hp).2.1
    exact primeFactors_mod24 hq hq3 hbe hb2 hpp hpdvd
  have hgt : N < 2 * Nat.totient N := two_mul_totient_gt_130 h2 hN1 h24 hcard
  have hQP : Q ≤ q ^ b := by
    rw [hQ]
    calc q ^ (b - 1) * (q - 1) ≤ q ^ (b - 1) * q := Nat.mul_le_mul_left _ (by omega)
      _ = q ^ b := by
        rw [mul_comm, ← Nat.pow_succ']
        congr 1
        omega
  omega

/-- **The reduction.**  Residual (`H1`) on the `2^130 ∣ X` class; the `ω(N) ≤ 129` case is
`medium_v2` and the `ω(N) ≤ 6` case is `small_v2`, both using the ratio facts in `H2`. -/
theorem main : H1 → H2 → OMA.R_oeis_a067843_R1_H2_R1.H3 := by
  intro h1 h2 q b hq hq4 hq3 _hq7 hbe hb2
  by_cases h130 : 2 ^ 130 ∣ q ^ (b - 1) * ((q - 1) / 2) - 1
  · exact h1 q b hq hq4 hq3 _hq7 hbe hb2 h130
  · by_cases h64 : 64 ∣ q ^ (b - 1) * ((q - 1) / 2) - 1
    · exact medium_v2 h2 q b hq hq4 hq3 hb2 hbe h130
    · exact small_v2 h2 q b hq hq4 hq3 hb2 hbe h64

end OMA.R_oeis_a067843_R1_H2_R1_H3_R2
