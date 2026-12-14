-- Credit: @MBimrose
import OMAReductions.R_oeis_a067843_R1_H2_R1

-- Reduction oeis-a067843.R1.H2.R1.H3.R3 of step oeis-a067843.R1.H2.R1.H3

/-!
# Step H3 of A067843 (`b` even, `q ≡ 2 mod 3`): the residual is the *counting* case `ω(N) ≥ 131`

Same target as `…H3.R1` and `…H3.R2` — for a prime `q ≡ 3 (mod 4)`, `q ≡ 2 (mod 3)`, `q ≥ 7`,
`b` even, `b ≥ 2`, with `N = 2 q^b - 3`,

  `φ(N) + 2 ≠ φ(q^b) = q^(b-1) (q - 1)` (where `φ = Nat.totient`) —

with the residual narrowed to the one case that survives, and **the whole 2-adic side removed**.

## What is proved and what is assumed (explicit, as required)

* **`H2` is assumed only because a reduction must be self-contained, and it is a theorem.**
  `H2` is the single `130`-prime greedy ratio bound `∏_{p ∈ S} p/(p-1) < 2` for
  `S.card ≤ 130` primes `≡ 1, 5, 19, 23 (mod 24)`.  It is **proved, axiom-clean**, in
  `proofs/oeis-a067843.R1.H2.R1.H3.lean` (`ratio_bound_130`, worker 6.4.10: 391 lines, no
  `native_decide`, `#print axioms` = `[propext, Classical.choice, Quot.sound]`).  `130` is exact:
  the product over the `131` smallest admissible primes is `2.00005716… > 2`, the first `130` give
  `1.99894663… < 2`.  **This is the only finite/computational input, and it is not open.**
* **`H1` is the only unproved statement**: `H3` restricted to `ω(N) = #N.primeFactors ≥ 131`.

## Why `H1` is strictly narrower than the residual of R1 *and* of R2

Assume the equation.  Every `p ∣ N` is odd, so `2 ^ ω(N) ∣ φ(N)`; hence `ω(N) ≤ v₂(φ N)`.

* `ω(N) ≤ 130` ⇒ `H2` gives `N < 2 φ(N)`, but the equation gives
  `2 φ(N) = N - 2 q^(b-1) - 1 < N`.  Contradiction — **proved below** (`small_omega`), with no
  hypothesis on `q` and none on `64 ∣ …` or `2^130 ∣ …`.
* `ω(N) ≥ 131` ⇒ by the 2-adic law `v₂(q^(b-1)·((q-1)/2) - 1) = v₂(q+1) - 1` one gets
  `2^131 ∣ q + 1`, i.e. `q ≡ -1 (mod 2^131)`, `q ≥ 2.72·10^39` — so every pair counted by `H1` is a
  pair counted by R2's residual (which asks for `2^130 ∣ q^(b-1)·((q-1)/2) - 1`), and a pair counted
  by R2's residual with `ω(N) ≤ 130` is now **decided** (it is in the first bullet).  Hence
  `H1_R1 ⟹ H1_R2 ⟹ H1`, with both implications strict: the `ω(N) ≥ 131` case contains no pair with
  `ω(N) ≤ 130`, and R2's residual contains pairs with huge `v₂` and few prime factors.

`H1` is the honest frontier: it is a counting statement about the prime factorisation of
`2 q^b - 3`, not a congruence class, and no cardinality-only ratio bound can reach it — the
product `∏ p/(p-1)` is *antitone* in each `p`, so the greedy product is a **maximum**, and `131`
admissible primes above `10^7` already give `∏ p/(p-1) = 1.0000131…` (see ledger L2827).  Nothing in
this file is conjectural: the split is exact and the non-residual case is fully proved.
-/

namespace OMA.R_oeis_a067843_R1_H2_R1_H3_R3

open Nat Finset
open scoped BigOperators

/-- **The residual (the only unproved statement).**  `H3` in the case `ω(N) ≥ 131`, where
`ω(N) = #(N.primeFactors)` and `N = 2 q^b - 3`.  Implied by R2's residual, so this hypothesis is
strictly weaker than R2's `H1`. -/
def H1 : Prop :=
  ∀ q b : ℕ, q.Prime → q % 4 = 3 → q % 3 = 2 → 7 ≤ q → Even b → 2 ≤ b →
    131 ≤ (2 * q ^ b - 3).primeFactors.card →
    Nat.totient (2 * q ^ b - 3) + 2 ≠ Nat.totient (q ^ b)

/-- **The `130`-prime greedy ratio bound** (a theorem, kept as a hypothesis only so that this
reduction is self-contained).  At most `130` primes `≡ 1, 5, 19, 23 (mod 24)` give
`∏ p/(p-1) < 2`; proved axiom-clean in `proofs/oeis-a067843.R1.H2.R1.H3.lean`. -/
def H2 : Prop :=
  ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → (∀ p ∈ S, p % 24 ∈ ({1, 5, 19, 23} : Finset ℕ)) →
    S.card ≤ 130 → (∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))) < 2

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
    h2 _ hS h24 hcard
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

/-- **The non-residual case, unconditionally.**  If `N = 2 q^b - 3` has at most `130` distinct prime
factors, there is no solution: `H2` gives `N < 2 φ(N)`, while the equation gives
`2 φ(N) = N - 2 q^(b-1) - 1 < N`. -/
lemma small_omega (h2 : H2) (q b : ℕ) (hq : q.Prime) (hq3 : q % 3 = 2) (hb2 : 2 ≤ b)
    (hbe : Even b) (hcard : (2 * q ^ b - 3).primeFactors.card ≤ 130) :
    Nat.totient (2 * q ^ b - 3) + 2 ≠ Nat.totient (q ^ b) := by
  set N := 2 * q ^ b - 3 with hN
  set Q := q ^ (b - 1) * (q - 1) with hQ
  have hqb4 : 4 ≤ q ^ b := by
    have h1 : 4 ≤ q ^ 2 := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ q ^ 2 := Nat.pow_le_pow_left hq.two_le 2
    exact le_trans h1 (Nat.pow_le_pow_right (by omega) hb2)
  have hN1 : 1 < N := by omega
  intro h
  have hphi : Nat.totient (q ^ b) = Q := Nat.totient_prime_pow hq (by omega)
  rw [hphi] at h
  have hphiN : Nat.totient N = Q - 2 := by omega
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

/-- **Step `oeis-a067843.R1.H2.R1.H3`: the case `b` even.**  Assuming the residual `H1` (`ω(N) ≥ 131`)
and the `130`-prime ratio bound `H2` (a theorem), the target holds.

The split is exact: `ω(N) ≤ 130` is decided by `small_omega`, `ω(N) ≥ 131` is `H1`. -/
theorem main : H1 → H2 → OMA.R_oeis_a067843_R1_H2_R1.H3 := by
  intro h1 h2 q b hq hq4 hq3 hq7 hbe hb2
  by_cases hcard : 131 ≤ (2 * q ^ b - 3).primeFactors.card
  · exact h1 q b hq hq4 hq3 hq7 hbe hb2 hcard
  · exact small_omega h2 q b hq hq3 hb2 hbe (by omega)

end OMA.R_oeis_a067843_R1_H2_R1_H3_R3
