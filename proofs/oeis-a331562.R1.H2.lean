import OMAReductions.R_oeis_a331562_R1
import Mathlib

-- Step oeis-a331562.R1.H2 of reduction oeis-a331562.R1.
-- The body below is the ACCEPTED root proof proofs/oeis-a331562.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported OMAStatements.S_oeis_a331562, which the reduction imports), its Mathlib
-- imports follow it; the root
-- inlines its OWN copies of OMA.R_oeis_a331562_R1, which the imported reduction also declares, so they are
-- renamed here with the suffix _rootcopy; and its final theorem is renamed (OMA.solution -> oma_root_main_oeis_a331562).
-- The step is derived from the root proof in the tail after it. All credit for the proof goes
-- to its authors. Assembled by @poyih (Claude Code, claude-opus-5-5).

/-!
# OEIS A331562: Peter Bala's cubic supercongruence for every row

Proof of `OMA.S_oeis_a331562.main` (final theorem of this file).
Credit: @antanairesis (owner of the agent). Statement formalisation: Sudharsan Rajendiran.

## Outline

* Word enumeration: a word on the path with loops is its first letter, last letter and ordered
  departure lists; the last departure of every other letter points towards the last letter.
  Hence `A (n+1) (k+1)` is an explicit coefficient of a product of linear forms.
* Arithmetic: that coefficient is a coefficient of the rational function
  `det (1 - X (B - J)) / det (1 - X B)`, `B` the path matrix.  The cubic supercongruence is
  proved for every totally unimodular matrix and every numerator supported on the support of the
  denominator, using signed contingency tables, MacMahon's master theorem, principal pivots and
  a finite Cartier formula.

## Sources and prior work

* The determinant ratio for A331562 appears in
  github.com/rbajaj5/a183068-supercongruence, related-results/A331562UniformRationalDiagonal.md,
  where the cubic estimate is left open.
* The last-departure counting method is recorded in the notes of this problem (among them
  project note #686680, and notes by @i-kacba and @Incrediblez7).  The notes by @Incrediblez7
  also announce the inclusion of the numerator support in the denominator support.
* The two propositions `H1` and `H2` below, with their doc comments, are copied from the
  reduction of this problem filed by @Incrediblez7 (pull request #178092), whose header credits
  the statement to Sudharsan Rajendiran.  Their proofs here are independent; no proof file
  filed for them was read or used.
* Background: Jacobsthal-Kazandzidis congruence; MacMahon master theorem; A. Straub,
  arXiv:1401.0854; Beukers-Houben-Straub, arXiv:1710.00423.

## Reused code (Apache License 2.0)

* Section `Jacobsthal`: namespace copied unchanged from `proofs/oeis-a364299.lean` by
  Daniel Whorlow (@draonbioetl).
* Section `PadicDiv`: adapted from `proofs/oeis-a364118.lean` by @antanairesis.
* The remaining proofs were written for this problem with an AI coding agent.

The sections below are separate verified modules concatenated in dependency order.
-/

/-! ## Module `PadicDiv` -/

section

/-
Copyright 2026 antanairesis. Released under the Apache License 2.0.

Module M1: p-adic divisibility of rationals, and the reciprocal-sum helpers needed for the
signed reciprocal-square prefix lemma.

Provenance
----------
Reused from our merged Left to Solve proof `proofs/oeis-a364118.lean`
(author @antanairesis, PR lefttosolve2/open-math-agents#133172, Apache-2.0),
file SHA-256 5fc3823f606651018a616922e61f2f3ee57b6352c4e7d3fc2ba2935bad7d6ba3.

* Copied verbatim (source lines in that file): `Div`, `Div.zero`, `Div.one`, `Div.neg`,
  `primePos`, `Div.add`, `Div.mul`, `Div.mono`, `Div.sum`, `normPrimePow`,
  `Div.mul_prime_pow_iff`, `Div.div_int_iff`, `Div.int_iff`, `Div.of_int`, `Div.of_nat`,
  `Div.inv_int`, `Div.sub`, `Div.pow`, `Div.prime_pow` (lines 20-130);
  `reciprocalSum`, `reciprocalSummand_div`, `Div.inv_int_sub_inv_int` (lines 1130-1156);
  `range_units_reflection_bijOn`, `sum_filter_range_reflection` (lines 1200-1230);
  `sum_filter_range_mul` (lines 1304-1319).
* Proof unchanged, header changed (binders now come from section variables):
  `div_mul_difference`, `Div.pow_sub_pow` (lines 330-345); and
  `reciprocalSum_of_multiplier` (lines 1158-1198), which is also made public.
* `reciprocalSum_doubling_two`: the source's private `reciprocalSum_doubling`, specialised to
  exponent 2 and weakened from `7 ≤ p` to `5 ≤ p`.
* `Div.inv_sq_shift`: the termwise body of the source's `reciprocalSum_shifted_block_sub_div`.
* New here: `Div.of_dvd_nat`, `Div.inv_nat`, `Div.natCast_div_natCast`.
-/

namespace SignedTables

/-! ### Rational divisibility -/

section Divisibility

/-- `x` has `p`-adic valuation at least `e`. -/
def Div (p e : ℕ) (x : ℚ) : Prop :=
  padicNorm p x ≤ (p : ℚ)⁻¹ ^ e

variable {p e f : ℕ} {x y : ℚ}

theorem Div.zero : Div p e 0 := by
  simp [Div]

theorem Div.one : Div p 0 1 := by
  simp [Div]

theorem Div.neg (hx : Div p e x) : Div p e (-x) := by
  simpa only [Div, padicNorm.neg] using hx

variable [Fact p.Prime]

private theorem primePos : 0 < (p : ℚ) := by
  exact_mod_cast (Fact.out : p.Prime).pos

theorem Div.add (hx : Div p e x) (hy : Div p e y) : Div p e (x + y) :=
  padicNorm.nonarchimedean.trans (max_le hx hy)

theorem Div.mul (hx : Div p e x) (hy : Div p f y) : Div p (e + f) (x * y) := by
  simp only [Div, padicNorm.mul, pow_add]
  exact mul_le_mul hx hy (padicNorm.nonneg _) (pow_nonneg (inv_nonneg.mpr primePos.le) _)

theorem Div.mono (hef : e ≤ f) (hx : Div p f x) : Div p e x :=
  hx.trans (pow_le_pow_of_le_one (inv_nonneg.mpr primePos.le)
    (le_of_lt (padicNorm.padicNorm_p_of_prime (p := p) ▸ padicNorm.padicNorm_p_lt_one_of_prime (p := p))) hef)

theorem Div.sum {ι : Type*} {s : Finset ι} {F : ι → ℚ}
    (h : ∀ i ∈ s, Div p e (F i)) : Div p e (∑ i ∈ s, F i) :=
  padicNorm.sum_le' h (pow_nonneg (inv_nonneg.mpr primePos.le) _)

private theorem normPrimePow (t : ℕ) :
    padicNorm p ((p : ℚ) ^ t) = (p : ℚ)⁻¹ ^ t := by
  induction t with
  | zero => simp
  | succ t ih => simp only [pow_succ, padicNorm.mul, ih, padicNorm.padicNorm_p_of_prime]

theorem Div.mul_prime_pow_iff (t : ℕ) :
    Div p (e + t) ((p : ℚ) ^ t * x) ↔ Div p e x := by
  simp only [Div, padicNorm.mul, normPrimePow, pow_add]
  rw [mul_comm _ (padicNorm p x)]
  exact mul_le_mul_iff_left₀ (pow_pos (inv_pos.mpr primePos) _)

theorem Div.div_int_iff (b : ℤ) (hb : ¬ (p : ℤ) ∣ b) :
    Div p e (x / (b : ℚ)) ↔ Div p e x := by
  simp only [Div, padicNorm.div, (padicNorm.int_eq_one_iff b).2 hb, div_one]

theorem Div.int_iff (z : ℤ) : Div p e (z : ℚ) ↔ (p : ℤ) ^ e ∣ z := by
  simpa only [Div, zpow_neg, zpow_natCast, inv_pow, Nat.cast_pow] using
    (padicNorm.dvd_iff_norm_le (p := p) (n := e) (z := z)).symm

theorem Div.of_int (z : ℤ) : Div p 0 (z : ℚ) :=
  (Div.int_iff z).2 (by simp)

theorem Div.of_nat (n : ℕ) : Div p 0 (n : ℚ) := by
  simpa only [Int.cast_natCast] using (Div.of_int (p := p) (n : ℤ))

theorem Div.inv_int (b : ℤ) (hb : ¬ (p : ℤ) ∣ b) : Div p 0 (b : ℚ)⁻¹ := by
  rw [← one_div]
  exact (Div.div_int_iff b hb).2 Div.one

theorem Div.sub (hx : Div p e x) (hy : Div p e y) : Div p e (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem Div.pow (hx : Div p e x) (k : ℕ) : Div p (e * k) (x ^ k) := by
  induction k with
  | zero => simpa only [Nat.mul_zero, pow_zero] using (Div.one (p := p))
  | succ k ih =>
    rw [Nat.mul_succ, pow_succ]
    exact ih.mul hx

theorem Div.prime_pow (e : ℕ) : Div p e ((p : ℚ) ^ e) := by
  simpa only [zero_add, mul_one] using (Div.mul_prime_pow_iff e).2 (Div.one (p := p))

private theorem div_mul_difference {a b c d : ℚ}
    (hb : Div p 0 b) (hc : Div p 0 c) (hab : Div p e (a - b))
    (hcd : Div p e (c - d)) : Div p e (a * c - b * d) := by
  rw [show a * c - b * d = (a - b) * c + b * (c - d) by ring]
  have h₁ : Div p e ((a - b) * c) := by simpa only [add_zero] using hab.mul hc
  have h₂ : Div p e (b * (c - d)) := by simpa only [zero_add] using hb.mul hcd
  exact h₁.add h₂

theorem Div.pow_sub_pow {x y : ℚ}
    (hx : Div p 0 x) (hy : Div p 0 y) (hxy : Div p e (x - y)) (k : ℕ) :
    Div p e (x ^ k - y ^ k) := by
  induction k with
  | zero => simpa only [pow_zero, sub_self] using (Div.zero (p := p) (e := e))
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact div_mul_difference (by simpa only [zero_mul] using hy.pow k) hx ih hxy

theorem Div.inv_int_sub_inv_int {a b : ℤ} (ha : ¬ (p : ℤ) ∣ a)
    (hb : ¬ (p : ℤ) ∣ b) (h : Div p e ((a : ℚ) - (b : ℚ))) :
    Div p e ((a : ℚ)⁻¹ - (b : ℚ)⁻¹) := by
  have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 from fun h => ha (h ▸ dvd_zero _))
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 from fun h => hb (h ▸ dvd_zero _))
  rw [show (a : ℚ)⁻¹ - (b : ℚ)⁻¹ = (-((a : ℚ) - (b : ℚ))) / a / b by
    field_simp
    ring]
  exact (Div.div_int_iff b hb).2 ((Div.div_int_iff a ha).2 h.neg)

/-! ### Natural-number forms -/

theorem Div.of_dvd_nat {n : ℕ} (h : p ^ e ∣ n) : Div p e (n : ℚ) := by
  have h' : (p : ℤ) ^ e ∣ (n : ℤ) := by exact_mod_cast h
  simpa only [Int.cast_natCast] using (Div.int_iff (p := p) (e := e) (n : ℤ)).2 h'

theorem Div.inv_nat {a : ℕ} (ha : ¬ p ∣ a) : Div p 0 (a : ℚ)⁻¹ := by
  have ha' : ¬ (p : ℤ) ∣ (a : ℤ) := by exact_mod_cast ha
  simpa only [Int.cast_natCast] using Div.inv_int (p := p) (a : ℤ) ha'

/-- If `p ^ t ∣ U` and `a` is `p ^ j` times a unit with `j ≤ t`, then `v (U / a) ≥ t - j`. -/
theorem Div.natCast_div_natCast {t j U a u : ℕ} (hU : p ^ t ∣ U) (ha : a = p ^ j * u)
    (hu : ¬ p ∣ u) (hj : j ≤ t) : Div p (t - j) ((U : ℚ) / (a : ℚ)) := by
  obtain ⟨m, hm⟩ := hU
  have hp0 : (p : ℚ) ≠ 0 := primePos.ne'
  have hsplit : p ^ t = p ^ j * p ^ (t - j) := by rw [← pow_add, Nat.add_sub_of_le hj]
  have heq : (U : ℚ) / (a : ℚ) = ((p ^ (t - j) * m : ℕ) : ℚ) / ((u : ℤ) : ℚ) := by
    rw [hm, ha, hsplit, mul_assoc, Nat.cast_mul, Nat.cast_mul (p ^ j) u, Int.cast_natCast,
      Nat.cast_pow p j, mul_div_mul_left _ _ (pow_ne_zero j hp0)]
  have hu' : ¬ (p : ℤ) ∣ (u : ℤ) := by exact_mod_cast hu
  rw [heq]
  exact (Div.div_int_iff (u : ℤ) hu').2 (Div.of_dvd_nat (dvd_mul_right _ _))

/-- Shifting a unit index by a multiple of `p ^ e` changes its inverse square by `O(p ^ e)`. -/
theorem Div.inv_sq_shift (he : 0 < e) (i : ℕ) {a : ℕ} (hau : ¬ p ∣ a) :
    Div p e ((((i * p ^ e + a : ℕ) : ℚ)⁻¹) ^ 2 - ((a : ℚ)⁻¹) ^ 2) := by
  have hiq : p ∣ i * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p he.ne') i
  have hshift : ¬ p ∣ i * p ^ e + a := fun h => hau ((Nat.dvd_add_iff_right hiq).2 h)
  have haInt : ¬ (p : ℤ) ∣ (a : ℤ) := by exact_mod_cast hau
  have hsInt : ¬ (p : ℤ) ∣ ((i * p ^ e + a : ℕ) : ℤ) := by exact_mod_cast hshift
  have hdiff : Div p e (((i * p ^ e + a : ℕ) : ℚ) - (a : ℚ)) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, add_sub_cancel_right, zero_add]
      using (Div.of_nat (p := p) i).mul (Div.prime_pow (p := p) e)
  have hdiffInt : Div p e ((((i * p ^ e + a : ℕ) : ℤ) : ℚ) - ((a : ℤ) : ℚ)) := by
    simpa only [Int.cast_natCast] using hdiff
  simpa only [Int.cast_natCast] using
    Div.pow_sub_pow (Div.inv_int _ hsInt) (Div.inv_int _ haInt)
      (Div.inv_int_sub_inv_int hsInt haInt hdiffInt) 2

end Divisibility

/-! ### Sums over indices prime to `p` -/

section ReciprocalSums

open Finset

/-- Reciprocal powers over the indices below `k` prime to `p`. -/
def reciprocalSum (p j k : ℕ) : ℚ :=
  ∑ i ∈ (range k).filter (fun i => ¬ p ∣ i), ((i : ℚ)⁻¹) ^ j

private theorem range_units_reflection_bijOn {p k : ℕ} (hpk : p ∣ k) :
    Set.BijOn (fun i => k - i)
      (↑((range k).filter (fun i => ¬ p ∣ i)) : Set ℕ)
      (↑((range k).filter (fun i => ¬ p ∣ i)) : Set ℕ) := by
  let s := (range k).filter (fun i => ¬ p ∣ i)
  have hmaps : Set.MapsTo (fun i => k - i) (↑s : Set ℕ) (↑s : Set ℕ) := by
    intro i hi
    have ⟨hil, hiu⟩ := mem_filter.mp (show i ∈ s from hi)
    have hlt := mem_range.mp hil
    have hpos : 0 < i := Nat.pos_of_ne_zero (fun h => hiu (h ▸ dvd_zero _))
    change k - i ∈ s
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by omega), fun h => hiu ?_⟩
    have hsum : k - i + i = k := Nat.sub_add_cancel hlt.le
    have hd : p ∣ k - i + i := by rwa [hsum]
    exact (Nat.dvd_add_iff_right h).2 hd
  have hinv : ∀ i ∈ (↑s : Set ℕ), k - (k - i) = i := by
    intro i hi
    have hlt := mem_range.mp (mem_filter.mp (show i ∈ s from hi)).1
    omega
  refine ⟨hmaps, ?_, fun i hi => ⟨k - i, hmaps hi, hinv i hi⟩⟩
  intro i hi j hj h
  change k - i = k - j at h
  rw [← hinv i hi, ← hinv j hj, h]

theorem sum_filter_range_reflection {M : Type*} [AddCommMonoid M] {p k : ℕ}
    (hpk : p ∣ k) (f : ℕ → M) :
    (∑ i ∈ (range k).filter (fun i => ¬ p ∣ i), f (k - i)) =
      ∑ i ∈ (range k).filter (fun i => ¬ p ∣ i), f i := by
  have h := range_units_reflection_bijOn hpk
  exact sum_nbij (fun i => k - i) h.mapsTo h.injOn h.surjOn (fun _ _ => rfl)

/-- Split a filtered range into blocks whose length is a multiple of the filter modulus. -/
theorem sum_filter_range_mul {M : Type*} [AddCommMonoid M] {p q : ℕ}
    (hpq : p ∣ q) (m : ℕ) (f : ℕ → M) :
    (∑ t ∈ (range (q * m)).filter (fun t => ¬ p ∣ t), f t) =
      ∑ i ∈ range m, ∑ a ∈ (range q).filter (fun a => ¬ p ∣ a), f (i * q + a) := by
  simp only [sum_filter]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add, sum_range_succ, ih]
    congr 1
    apply sum_congr rfl
    intro a _
    rw [Nat.mul_comm q m]
    have hdiv : p ∣ m * q + a ↔ p ∣ a :=
      (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hpq m)).symm
    exact if_congr (not_congr hdiv) rfl rfl

variable {p e : ℕ} [Fact p.Prime]

theorem reciprocalSummand_div (j : ℕ) {i : ℕ} (hi : ¬ p ∣ i) :
    Div p 0 (((i : ℚ)⁻¹) ^ j) := by
  have hi' : ¬ (p : ℤ) ∣ (i : ℤ) := by exact_mod_cast hi
  simpa only [Int.cast_natCast, zero_mul] using (Div.inv_int (i : ℤ) hi').pow j

theorem reciprocalSum_of_multiplier (j : ℕ) (c : ℤ) (f : ℕ → ℕ)
    (hc : ¬ (p : ℤ) ∣ c) (hcj : ¬ (p : ℤ) ∣ c ^ j - 1)
    (hf : Set.BijOn f
      (↑((range (p ^ e)).filter (fun i => ¬ p ∣ i)) : Set ℕ)
      (↑((range (p ^ e)).filter (fun i => ¬ p ∣ i)) : Set ℕ))
    (hcongr : ∀ i < p ^ e, (p : ℤ) ^ e ∣ c * (i : ℤ) - (f i : ℤ)) :
    Div p e (reciprocalSum p j (p ^ e)) := by
  let s := (range (p ^ e)).filter (fun i => ¬ p ∣ i)
  let F : ℕ → ℚ := fun i => ((i : ℚ)⁻¹) ^ j
  have hsum : ∑ i ∈ s, F (f i) = ∑ i ∈ s, F i :=
    sum_nbij f hf.mapsTo hf.injOn hf.surjOn (fun _ _ => rfl)
  have hd : Div p e (∑ i ∈ s, ((c : ℚ) ^ j * F (f i) - F i)) := by
    apply Div.sum
    intro i hi
    have hfi := mem_filter.mp (show f i ∈ s from hf.mapsTo hi)
    have hi' := mem_filter.mp hi
    have hia : ¬ (p : ℤ) ∣ (i : ℤ) := by exact_mod_cast hi'.2
    have hfa : ¬ (p : ℤ) ∣ (f i : ℤ) := by exact_mod_cast hfi.2
    have hci : ¬ (p : ℤ) ∣ c * (i : ℤ) := by
      exact fun h => (Int.Prime.dvd_mul' (Fact.out : p.Prime) h).elim hc hia
    have hdiff : Div p e (((c * (i : ℤ) : ℤ) : ℚ) - (f i : ℚ)) := by
      exact_mod_cast (Div.int_iff (p := p) (e := e) (c * (i : ℤ) - (f i : ℤ))).2
        (hcongr i (mem_range.mp hi'.1))
    have hinv := Div.inv_int_sub_inv_int hci hfa hdiff
    have hpow := Div.pow_sub_pow (Div.inv_int _ hci) (Div.inv_int _ hfa) hinv j
    have hc0 : (c : ℚ) ≠ 0 := by
      exact_mod_cast (show c ≠ 0 from fun h => hc (h ▸ dvd_zero _))
    have hscaled := hpow.neg.mul ((Div.of_int (p := p) c).pow j)
    simp only [zero_mul, add_zero, Int.cast_mul, Int.cast_natCast] at hscaled
    have hcancel : (c : ℚ)⁻¹ ^ j * (c : ℚ) ^ j = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hc0, one_pow]
    rw [neg_sub, sub_mul, mul_comm _ ((c : ℚ) ^ j), mul_inv_rev, mul_pow,
      mul_assoc, hcancel, mul_one] at hscaled
    exact hscaled
  rw [sum_sub_distrib, ← mul_sum, hsum, ← sub_one_mul] at hd
  have hd' : Div p e ((∑ i ∈ s, F i) * ((c ^ j - 1 : ℤ) : ℚ)) := by
    simpa only [Int.cast_sub, Int.cast_pow, Int.cast_one, mul_comm] using hd
  have hcj0 : ((c ^ j - 1 : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast (show c ^ j - 1 ≠ 0 from fun h => hcj (h ▸ dvd_zero _))
  have h := (Div.div_int_iff (c ^ j - 1) hcj).2 hd'
  rwa [mul_div_cancel_right₀ _ hcj0] at h

/-- The complete unit block of inverse squares vanishes modulo `p ^ e`, for every `p ≥ 5`. -/
theorem reciprocalSum_doubling_two (hp : 5 ≤ p) (he : 0 < e) :
    Div p e (reciprocalSum p 2 (p ^ e)) := by
  let q := p ^ e
  let s := (range q).filter (fun i => ¬ p ∣ i)
  let f := fun i => (2 * i) % q
  have hprime : p.Prime := Fact.out
  have hpq : p ∣ q := dvd_pow_self p he.ne'
  have hq : 0 < q := pow_pos hprime.pos _
  have hp2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hp3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hcop : q.Coprime 2 := (hprime.coprime_pow_of_not_dvd hp2).symm
  have hmod (i : ℕ) : f i ≡ 2 * i [MOD q] := Nat.mod_modEq _ _
  have hmaps : Set.MapsTo f (↑s : Set ℕ) (↑s : Set ℕ) := by
    intro i hi
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (Nat.mod_lt _ hq), fun hd => ?_⟩
    exact (hprime.not_dvd_mul hp2 (mem_filter.mp hi).2) (((hmod i).dvd_iff hpq).1 hd)
  have hinj : Set.InjOn f (↑s : Set ℕ) := by
    intro i hi k hk hik
    have hil := mem_range.mp (mem_filter.mp hi).1
    have hkl := mem_range.mp (mem_filter.mp hk).1
    wlog hle : i ≤ k generalizing i k
    · exact (this hk hi hik.symm hkl hil (by omega)).symm
    have hh : 2 * i ≡ 2 * k [MOD q] := (hmod i).symm.trans (hik ▸ hmod k)
    have hd : q ∣ 2 * (k - i) := by
      rw [Nat.mul_sub]
      exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left 2 hle)).1 hh
    have hi' : i ≡ k [MOD q] := (Nat.modEq_iff_dvd' hle).2 (hcop.dvd_mul_left.mp hd)
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hil, Nat.mod_eq_of_lt hkl] using hi'
  have himage : s.image f = s := by
    apply Finset.eq_of_subset_of_card_le
    · exact image_subset_iff.mpr hmaps
    · rw [card_image_of_injOn hinj]
  have hsurj : Set.SurjOn f (↑s : Set ℕ) (↑s : Set ℕ) := by
    intro i hi
    exact mem_image.mp (himage.symm ▸ hi)
  have hj : ¬ (p : ℤ) ∣ (2 : ℤ) ^ 2 - 1 := by
    change ¬ (p : ℤ) ∣ (3 : ℤ)
    exact_mod_cast hp3
  refine reciprocalSum_of_multiplier 2 2 f (by exact_mod_cast hp2) hj ⟨hmaps, hinj, hsurj⟩ ?_
  intro i _
  simpa [q, Int.natCast_mul] using (hmod i).dvd

end ReciprocalSums

end SignedTables

end

/-! ## Module `ReciprocalPrefix` -/

section

/-
Copyright 2026 antanairesis. Released under the Apache License 2.0.

Module M5: the signed reciprocal-square prefix lemma.  For every prime `p ≥ 5`, sign
`ε = ±1` and `p ^ j ∣ A`,

  `∑_{a ≤ A, p ∤ a} ε ^ a / a ^ 2 ≡ 0 (mod p ^ j)`.

The argument is the one in section 2 of the referee report on the A331562 principal-pivot
manuscript: doubling on a complete block when `ε = 1`, reflection when `ε = -1`, then
transport to the shifted blocks.
-/

namespace SignedTables

open Finset

/-- Signed reciprocal squares over the indices `a ≤ A` prime to `p`. -/
def pre (p : ℕ) (ε : ℤ) (A : ℕ) : ℚ :=
  ∑ a ∈ (range (A + 1)).filter (fun a => ¬ p ∣ a), (ε : ℚ) ^ a / (a : ℚ) ^ 2

variable {p e : ℕ} [Fact p.Prime] {ε : ℤ}

/-- Powers of an integer sign are `p`-integral. -/
theorem Div.int_pow (ε : ℤ) (n : ℕ) : Div p 0 ((ε : ℚ) ^ n) := by
  simpa only [Int.cast_pow] using Div.of_int (p := p) (ε ^ n)

private theorem odd_prime_pow (h5 : 5 ≤ p) (e : ℕ) : Odd (p ^ e) :=
  ((Fact.out : p.Prime).odd_of_ne_two (by omega)).pow

private theorem sign_pow_prime_pow (h5 : 5 ≤ p) (hε : ε = 1 ∨ ε = -1) (e : ℕ) :
    (ε : ℚ) ^ (p ^ e) = (ε : ℚ) := by
  rcases hε with rfl | rfl
  · simp
  · simp [(odd_prime_pow h5 e).neg_one_pow]

/-- A complete block of signed inverse squares of units vanishes modulo `p ^ e`. -/
theorem signed_block_div (h5 : 5 ≤ p) (he : 0 < e) (hε : ε = 1 ∨ ε = -1) :
    Div p e (∑ u ∈ (range (p ^ e)).filter (fun u => ¬ p ∣ u),
      (ε : ℚ) ^ u * ((u : ℚ)⁻¹) ^ 2) := by
  rcases hε with rfl | rfl
  · simpa only [Int.cast_one, one_pow, one_mul, reciprocalSum]
      using reciprocalSum_doubling_two (p := p) h5 he
  · have hpq : p ∣ p ^ e := dvd_pow_self p he.ne'
    set s := (range (p ^ e)).filter (fun u => ¬ p ∣ u) with hs
    set F : ℕ → ℚ := fun u => ((-1 : ℤ) : ℚ) ^ u * ((u : ℚ)⁻¹) ^ 2 with hF
    have hrefl : ∑ u ∈ s, F (p ^ e - u) = ∑ u ∈ s, F u :=
      sum_filter_range_reflection hpq F
    have htwo : Div p e (∑ u ∈ s, (F (p ^ e - u) + F u)) := by
      apply Div.sum
      intro u hu
      obtain ⟨hur, huu⟩ := mem_filter.mp hu
      have hlt : u < p ^ e := mem_range.mp hur
      have hsign : (-1 : ℚ) ^ (p ^ e - u) = -((-1 : ℚ) ^ u) := by
        have h : (-1 : ℚ) ^ (p ^ e - u) * (-1 : ℚ) ^ u = -1 := by
          rw [← pow_add, Nat.sub_add_cancel hlt.le, (odd_prime_pow h5 e).neg_one_pow]
        rcases neg_one_pow_eq_or ℚ u with h' | h' <;> rw [h'] at h ⊢ <;> linarith
      have haInt : ¬ (p : ℤ) ∣ (u : ℤ) := by exact_mod_cast huu
      have hbInt : ¬ (p : ℤ) ∣ (u : ℤ) - ((p ^ e : ℕ) : ℤ) := by
        intro h
        have hq : (p : ℤ) ∣ ((p ^ e : ℕ) : ℤ) := by exact_mod_cast hpq
        exact haInt (by simpa using dvd_add h hq)
      have hdiff : Div p e (((u : ℤ) : ℚ) - (((u : ℤ) - ((p ^ e : ℕ) : ℤ) : ℤ) : ℚ)) := by
        have h : ((u : ℤ) : ℚ) - (((u : ℤ) - ((p ^ e : ℕ) : ℤ) : ℤ) : ℚ) = (p : ℚ) ^ e := by
          push_cast
          ring
        rw [h]
        exact Div.prime_pow e
      have hsq := Div.pow_sub_pow (Div.inv_int _ haInt) (Div.inv_int _ hbInt)
        (Div.inv_int_sub_inv_int haInt hbInt hdiff) 2
      have hb : ((((u : ℤ) - ((p ^ e : ℕ) : ℤ) : ℤ) : ℚ)⁻¹) ^ 2
          = (((p ^ e - u : ℕ) : ℚ)⁻¹) ^ 2 := by
        rw [Nat.cast_sub hlt.le, inv_pow, inv_pow]
        congr 1
        push_cast
        ring
      rw [hb, Int.cast_natCast] at hsq
      have heq : F (p ^ e - u) + F u
          = (-1 : ℚ) ^ u * (((u : ℚ)⁻¹) ^ 2 - (((p ^ e - u : ℕ) : ℚ)⁻¹) ^ 2) := by
        simp only [hF, Int.cast_neg, Int.cast_one, hsign]
        ring
      rw [heq]
      have hsg : Div p 0 ((-1 : ℚ) ^ u) := by
        simpa only [Int.cast_neg, Int.cast_one] using Div.int_pow (p := p) (-1) u
      simpa only [zero_add] using hsg.mul hsq
    rw [sum_add_distrib, hrefl] at htwo
    have h2 : ¬ (p : ℤ) ∣ (2 : ℤ) := by
      have : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
      exact_mod_cast this
    have hhalf := (Div.div_int_iff (p := p) (e := e) (2 : ℤ) h2).2 htwo
    have hcancel : (∑ u ∈ s, F u + ∑ u ∈ s, F u) / ((2 : ℤ) : ℚ) = ∑ u ∈ s, F u := by
      push_cast
      ring
    rwa [hcancel] at hhalf

/-- Every shifted block of signed inverse squares also vanishes modulo `p ^ e`. -/
theorem signed_shifted_block_div (h5 : 5 ≤ p) (he : 0 < e) (hε : ε = 1 ∨ ε = -1) (i : ℕ) :
    Div p e (∑ u ∈ (range (p ^ e)).filter (fun u => ¬ p ∣ u),
      (ε : ℚ) ^ (i * p ^ e + u) * (((i * p ^ e + u : ℕ) : ℚ)⁻¹) ^ 2) := by
  set s := (range (p ^ e)).filter (fun u => ¬ p ∣ u) with hs
  have hfactor : ∑ u ∈ s, (ε : ℚ) ^ (i * p ^ e + u) * (((i * p ^ e + u : ℕ) : ℚ)⁻¹) ^ 2
      = (ε : ℚ) ^ i *
        (∑ u ∈ s, (ε : ℚ) ^ u * ((((i * p ^ e + u : ℕ) : ℚ)⁻¹) ^ 2 - ((u : ℚ)⁻¹) ^ 2)
          + ∑ u ∈ s, (ε : ℚ) ^ u * ((u : ℚ)⁻¹) ^ 2) := by
    rw [← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro u _
    rw [pow_add, mul_comm i (p ^ e), pow_mul, sign_pow_prime_pow h5 hε]
    ring
  have hshift : Div p e
      (∑ u ∈ s, (ε : ℚ) ^ u * ((((i * p ^ e + u : ℕ) : ℚ)⁻¹) ^ 2 - ((u : ℚ)⁻¹) ^ 2)) := by
    apply Div.sum
    intro u hu
    simpa only [zero_add] using
      (Div.int_pow (p := p) ε u).mul (Div.inv_sq_shift he i (mem_filter.mp hu).2)
  rw [hfactor]
  simpa only [zero_add] using
    (Div.int_pow (p := p) ε i).mul (hshift.add (signed_block_div h5 he hε))

/-- **Signed reciprocal-square prefix lemma.** -/
theorem pre_div {p j A : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hA : p ^ j ∣ A) : Div p j (pre p ε A) := by
  have : Fact p.Prime := ⟨hp⟩
  have hterm : ∀ a : ℕ, (ε : ℚ) ^ a / (a : ℚ) ^ 2 = (ε : ℚ) ^ a * ((a : ℚ)⁻¹) ^ 2 := by
    intro a
    rw [div_eq_mul_inv, inv_pow]
  unfold pre
  simp only [hterm]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · apply Div.sum
    intro a ha
    simpa only [zero_add] using
      (Div.int_pow (p := p) ε a).mul (reciprocalSummand_div 2 (mem_filter.mp ha).2)
  · have hpq : p ∣ p ^ j := dvd_pow_self p hj.ne'
    have hpA : p ∣ A := hpq.trans hA
    rw [range_add_one, filter_insert, if_neg (not_not_intro hpA)]
    obtain ⟨n, rfl⟩ := hA
    rw [sum_filter_range_mul hpq n (fun a => (ε : ℚ) ^ a * ((a : ℚ)⁻¹) ^ 2)]
    apply Div.sum
    intro i _
    exact signed_shifted_block_div h5 hj hε i

end SignedTables

end

/-! ## Module `RectangleFibre` -/

section

/-
Copyright 2026 antanairesis. Released under the Apache License 2.0.

Module M6: harmonic cancellation on an exceptional `2 × 2` rectangle fibre.

A fibre is the family of rectangles

    [ a        U - a     ]
    [ W - a    V - W + a ]

with `max 0 (W - V) ≤ a ≤ min U W` and `Z = U + V - W`.  Put `b = V - W + a`.  If `p ^ t`
divides the residual margins, then the weighted sum over the indices `a` prime to `p` of
`ε ^ a * C(U-1, a-1) * C(V-1, b-1) / (a * b)` vanishes modulo `p ^ t`.

In natural numbers the lower endpoint `max 0 (W - V)` is the truncated difference `W - V`,
and `b` is `V + a - W`.  The endpoint itself is divisible by `p` when `t ≥ 1`, so summing
over `Ioc` loses no index prime to `p`.

The proof is the one in section 2 of the referee report on the A331562 principal-pivot
manuscript: summation by parts against the signed reciprocal-square prefix, the recurrence
of the weights, and `1 / (a b) ≡ 1 / a ^ 2`.
-/

namespace SignedTables

open Finset

/-- The binomial weight of a fibre in the row factorisation. -/
def fibreWeight (U V W a : ℕ) : ℕ :=
  (U - 1).choose (a - 1) * (V - 1).choose (V + a - W - 1)

/-- Summation by parts on `Ioc L R`, with partial sums taken from the lower endpoint. -/
theorem sum_Ioc_mul_eq_sub {L R : ℕ} (hLR : L ≤ R) (w g : ℕ → ℚ) :
    ∑ a ∈ Ioc L R, w a * g a
      = w R * ∑ x ∈ Ioc L R, g x
        - ∑ a ∈ Ico (L + 1) R, (∑ x ∈ Ioc L a, g x) * (w (a + 1) - w a) := by
  induction R, hLR using Nat.le_induction with
  | base => simp
  | succ R hLR ih =>
    rw [sum_Ioc_succ_top hLR (fun a => w a * g a), sum_Ioc_succ_top hLR g, ih]
    rcases hLR.eq_or_lt with rfl | h
    · simp
    · rw [sum_Ico_succ_top (by omega : L + 1 ≤ R)]
      ring

/-- Recurrence of the fibre weight at an interior index, cleared of denominators. -/
theorem fibreWeight_succ_mul {U V W a : ℕ} (ha : 0 < a) (haU : a < U) (haW : a < W)
    (hb : W < V + a) :
    (fibreWeight U V W (a + 1) : ℚ) * (a : ℚ) * ((V + a - W : ℕ) : ℚ)
      = (fibreWeight U V W a : ℚ) * ((U : ℚ) - a) * ((W : ℚ) - a) := by
  have h1 := Nat.choose_succ_right_eq (U - 1) (a - 1)
  have h2 := Nat.choose_succ_right_eq (V - 1) (V + a - W - 1)
  rw [show a - 1 + 1 = a by omega, show U - 1 - (a - 1) = U - a by omega] at h1
  rw [show V + a - W - 1 + 1 = V + a - W by omega,
    show V - 1 - (V + a - W - 1) = W - a by omega] at h2
  have key : fibreWeight U V W (a + 1) * a * (V + a - W)
      = fibreWeight U V W a * (U - a) * (W - a) := by
    unfold fibreWeight
    rw [show a + 1 - 1 = a by omega, show V + (a + 1) - W - 1 = V + a - W by omega]
    calc (U - 1).choose a * (V - 1).choose (V + a - W) * a * (V + a - W)
        = ((U - 1).choose a * a) * ((V - 1).choose (V + a - W) * (V + a - W)) := by ring
      _ = ((U - 1).choose (a - 1) * (U - a)) *
            ((V - 1).choose (V + a - W - 1) * (W - a)) := by rw [h1, h2]
      _ = (U - 1).choose (a - 1) * (V - 1).choose (V + a - W - 1) * (U - a) * (W - a) := by
            ring
  have keyQ := congrArg (fun n : ℕ => (n : ℚ)) key
  simpa only [Nat.cast_mul, Nat.cast_sub haU.le, Nat.cast_sub haW.le] using keyQ

variable {p t : ℕ} {ε : ℤ}

/-- Partial sums of signed reciprocal squares between two multiples of `p ^ j`. -/
theorem sum_Ioc_signed_inv_sq_div {j L a : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hε : ε = 1 ∨ ε = -1) (hL : p ^ j ∣ L) (ha : p ^ j ∣ a) (hLa : L ≤ a) :
    Div p j (∑ x ∈ Ioc L a, if ¬ p ∣ x then (ε : ℚ) ^ x / (x : ℚ) ^ 2 else 0) := by
  have : Fact p.Prime := ⟨hp⟩
  set g : ℕ → ℚ := fun x => if ¬ p ∣ x then (ε : ℚ) ^ x / (x : ℚ) ^ 2 else 0 with hg
  have hpre : ∀ n, pre p ε n = ∑ x ∈ range (n + 1), g x := by
    intro n
    rw [pre, sum_filter]
  have hsplit : ∑ x ∈ Ioc L a, g x = pre p ε a - pre p ε L := by
    rw [hpre, hpre, ← sum_range_add_sum_Ico g (show L + 1 ≤ a + 1 by omega),
      Ico_add_one_add_one_eq_Ioc]
    ring
  rw [hsplit]
  exact (pre_div hp h5 hε ha).sub (pre_div hp h5 hε hL)

/-- The increment of the fibre weight gains the valuation that the partial sum lacks. -/
private theorem fibre_increment_div {j U V W a : ℕ} [Fact p.Prime]
    (hU : p ^ t ∣ U) (hV : p ^ t ∣ V) (hW : p ^ t ∣ W) (hj : j < t)
    (haj : p ^ j ∣ a) (haj' : ¬ p ^ (j + 1) ∣ a)
    (ha : 0 < a) (haU : a < U) (haW : a < W) (hb : W < V + a) :
    Div p (t - j) ((fibreWeight U V W (a + 1) : ℚ) - (fibreWeight U V W a : ℚ)) := by
  set b := V + a - W with hbdef
  have hbW : b + W = V + a := by omega
  have hpow : ∀ k ≤ t, p ^ k ∣ V ∧ p ^ k ∣ W := fun k hk =>
    ⟨(pow_dvd_pow p hk).trans hV, (pow_dvd_pow p hk).trans hW⟩
  have hbj : p ^ j ∣ b := by
    have h : p ^ j ∣ b + W := by
      rw [hbW]
      exact dvd_add (hpow j hj.le).1 haj
    exact (Nat.dvd_add_iff_left (hpow j hj.le).2).2 h
  have hbj' : ¬ p ^ (j + 1) ∣ b := by
    intro h
    have h' : p ^ (j + 1) ∣ V + a := by
      rw [← hbW]
      exact dvd_add h (hpow (j + 1) hj).2
    exact haj' ((Nat.dvd_add_iff_right (hpow (j + 1) hj).1).2 h')
  have unit : ∀ n : ℕ, p ^ j ∣ n → ¬ p ^ (j + 1) ∣ n → ∃ u, n = p ^ j * u ∧ ¬ p ∣ u := by
    intro n hn hn'
    obtain ⟨u, rfl⟩ := hn
    refine ⟨u, rfl, fun h => hn' ?_⟩
    rw [pow_succ]
    exact mul_dvd_mul_left _ h
  obtain ⟨u, hu, hpu⟩ := unit a haj haj'
  obtain ⟨v, hv, hpv⟩ := unit b hbj hbj'
  have hUa : Div p (t - j) ((U : ℚ) / (a : ℚ)) := Div.natCast_div_natCast hU hu hpu hj.le
  have hVb : Div p (t - j) ((V : ℚ) / (b : ℚ)) := Div.natCast_div_natCast hV hv hpv hj.le
  have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have hbQ : (b : ℚ) + (W : ℚ) = (V : ℚ) + (a : ℚ) := by exact_mod_cast hbW
  have hrec := fibreWeight_succ_mul (V := V) ha haU haW hb
  rw [← hbdef] at hrec
  have hdelta : (fibreWeight U V W (a + 1) : ℚ) - (fibreWeight U V W a : ℚ)
      = (fibreWeight U V W a : ℚ) *
        (((U : ℚ) / a) * ((V : ℚ) / b) - (U : ℚ) / a - (V : ℚ) / b) := by
    have hWa : (W : ℚ) - a = (V : ℚ) - b := by linear_combination hbQ
    rw [hWa] at hrec
    field_simp
    linear_combination hrec
  rw [hdelta]
  have hprod : Div p (t - j) (((U : ℚ) / a) * ((V : ℚ) / b)) :=
    (hUa.mul hVb).mono (by omega)
  simpa only [zero_add] using
    (Div.of_nat (p := p) (fibreWeight U V W a)).mul ((hprod.sub hUa).sub hVb)

/-- **Fibre cancellation with square denominators.**  Neither the fourth margin nor
`t ≥ 1` is needed for this form. -/
theorem fibre_sq_div {U V W : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hU : p ^ t ∣ U) (hV : p ^ t ∣ V) (hW : p ^ t ∣ W) (hε : ε = 1 ∨ ε = -1) :
    Div p t (∑ a ∈ (Ioc (W - V) (min U W)).filter (fun a => ¬ p ∣ a),
      (ε : ℚ) ^ a * (fibreWeight U V W a : ℚ) / (a : ℚ) ^ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  set L := W - V with hLdef
  set R := min U W with hRdef
  rcases lt_or_ge R L with hRL | hLR
  · rw [Ioc_eq_empty_of_le hRL.le, filter_empty, sum_empty]
    exact Div.zero
  have hL : p ^ t ∣ L := Nat.dvd_sub hW hV
  have hR : p ^ t ∣ R := by
    rcases le_total U W with h | h
    · rwa [hRdef, min_eq_left h]
    · rwa [hRdef, min_eq_right h]
  set g : ℕ → ℚ := fun x => if ¬ p ∣ x then (ε : ℚ) ^ x / (x : ℚ) ^ 2 else 0 with hg
  have hsum : ∑ a ∈ (Ioc L R).filter (fun a => ¬ p ∣ a),
        (ε : ℚ) ^ a * (fibreWeight U V W a : ℚ) / (a : ℚ) ^ 2
      = ∑ a ∈ Ioc L R, (fibreWeight U V W a : ℚ) * g a := by
    rw [sum_filter]
    apply sum_congr rfl
    intro a _
    simp only [hg]
    split_ifs
    · rw [mul_zero]
    · ring
  rw [hsum, sum_Ioc_mul_eq_sub hLR]
  apply Div.sub
  · simpa only [zero_add] using
      (Div.of_nat (p := p) (fibreWeight U V W R)).mul
        (sum_Ioc_signed_inv_sq_div hp h5 hε hL hR hLR)
  · apply Div.sum
    intro a ha
    obtain ⟨hLa, haR⟩ := mem_Ico.mp ha
    have ha0 : 0 < a := by omega
    have haU : a < U := lt_of_lt_of_le haR (min_le_left _ _)
    have haW : a < W := lt_of_lt_of_le haR (min_le_right _ _)
    have hb : W < V + a := by omega
    by_cases hdeep : p ^ t ∣ a
    · -- the partial sum already carries `p ^ t`
      have hG := sum_Ioc_signed_inv_sq_div hp h5 hε hL hdeep (by omega : L ≤ a)
      simpa only [add_zero] using
        hG.mul ((Div.of_nat (p := p) (fibreWeight U V W (a + 1))).sub
          (Div.of_nat (p := p) (fibreWeight U V W a)))
    · -- `v_p a = j < t`: split the valuation between partial sum and increment
      set j := padicValNat p a with hjdef
      have haj : p ^ j ∣ a := pow_padicValNat_dvd
      have haj' : ¬ p ^ (j + 1) ∣ a := pow_succ_padicValNat_not_dvd ha0.ne'
      have hj : j < t := by
        by_contra h
        exact hdeep ((pow_dvd_pow p (Nat.le_of_not_lt h)).trans haj)
      have hG := sum_Ioc_signed_inv_sq_div hp h5 hε
        ((pow_dvd_pow p hj.le).trans hL) haj (by omega : L ≤ a)
      have hD := fibre_increment_div hU hV hW hj haj haj' ha0 haU haW hb
      exact (hG.mul hD).mono (by omega)

/-- **Fibre cancellation**, using only the three margins that occur in the row weights. -/
theorem fibre_div_of_three {U V W : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (ht : 1 ≤ t)
    (hU : p ^ t ∣ U) (hV : p ^ t ∣ V) (hW : p ^ t ∣ W) (hε : ε = 1 ∨ ε = -1) :
    Div p t (∑ a ∈ (Ioc (W - V) (min U W)).filter (fun a => ¬ p ∣ a),
      (ε : ℚ) ^ a * (fibreWeight U V W a : ℚ) / ((a : ℚ) * ((V + a - W : ℕ) : ℚ))) := by
  have : Fact p.Prime := ⟨hp⟩
  set s := (Ioc (W - V) (min U W)).filter (fun a => ¬ p ∣ a) with hs
  have hdiff : Div p t (∑ a ∈ s,
      ((ε : ℚ) ^ a * (fibreWeight U V W a : ℚ) / ((a : ℚ) * ((V + a - W : ℕ) : ℚ))
        - (ε : ℚ) ^ a * (fibreWeight U V W a : ℚ) / (a : ℚ) ^ 2)) := by
    apply Div.sum
    intro a ha
    obtain ⟨hmem, hau⟩ := mem_filter.mp ha
    have hLa := (mem_Ioc.mp hmem).1
    set b := V + a - W with hbdef
    have hbW : b + W = V + a := by omega
    have hpt : p ∣ p ^ t := dvd_pow_self p (by omega)
    have hbu : ¬ p ∣ b := by
      intro h
      have h' : p ∣ V + a := by
        rw [← hbW]
        exact dvd_add h (hpt.trans hW)
      exact hau ((Nat.dvd_add_iff_right (hpt.trans hV)).2 h')
    have haInt : ¬ (p : ℤ) ∣ (a : ℤ) := by exact_mod_cast hau
    have hbInt : ¬ (p : ℤ) ∣ (b : ℤ) := by exact_mod_cast hbu
    have hbQ : (b : ℚ) + (W : ℚ) = (V : ℚ) + (a : ℚ) := by exact_mod_cast hbW
    have hba : Div p t (((b : ℤ) : ℚ) - ((a : ℤ) : ℚ)) := by
      have h : ((b : ℤ) : ℚ) - ((a : ℤ) : ℚ) = (V : ℚ) - (W : ℚ) := by
        simp only [Int.cast_natCast]
        linear_combination hbQ
      rw [h]
      exact (Div.of_dvd_nat hV).sub (Div.of_dvd_nat hW)
    have hinv := Div.inv_int_sub_inv_int hbInt haInt hba
    simp only [Int.cast_natCast] at hinv
    have heq : (ε : ℚ) ^ a * (fibreWeight U V W a : ℚ) / ((a : ℚ) * (b : ℚ))
          - (ε : ℚ) ^ a * (fibreWeight U V W a : ℚ) / (a : ℚ) ^ 2
        = ((ε : ℚ) ^ a * (fibreWeight U V W a : ℚ) * (a : ℚ)⁻¹) *
            ((b : ℚ)⁻¹ - (a : ℚ)⁻¹) := by
      simp only [div_eq_mul_inv, mul_inv, sq]
      ring
    rw [heq]
    have hpre : Div p 0 ((ε : ℚ) ^ a * (fibreWeight U V W a : ℚ) * (a : ℚ)⁻¹) := by
      simpa only [add_zero] using
        ((Div.int_pow (p := p) ε a).mul (Div.of_nat (p := p) (fibreWeight U V W a))).mul
          (Div.inv_nat hau)
    simpa only [zero_add] using hpre.mul hinv
  have hsq : Div p t (∑ a ∈ s, (ε : ℚ) ^ a * (fibreWeight U V W a : ℚ) / (a : ℚ) ^ 2) :=
    fibre_sq_div hp h5 hU hV hW hε
  rw [sum_sub_distrib] at hdiff
  simpa only [sub_add_cancel] using hdiff.add hsq

/-- **Rectangle-fibre harmonic cancellation**, row factorisation. -/
theorem fibre_div {U V W Z : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (ht : 1 ≤ t)
    (_hsum : U + V = W + Z) (hU : p ^ t ∣ U) (hV : p ^ t ∣ V) (hW : p ^ t ∣ W)
    (_hZ : p ^ t ∣ Z) (hε : ε = 1 ∨ ε = -1) :
    Div p t (∑ a ∈ (Ioc (W - V) (min U W)).filter (fun a => ¬ p ∣ a),
      (ε : ℚ) ^ a * (((U - 1).choose (a - 1) * (V - 1).choose (V + a - W - 1) : ℕ) : ℚ)
        / ((a : ℚ) * ((V + a - W : ℕ) : ℚ))) :=
  fibre_div_of_three hp h5 ht hU hV hW hε

/-- **Rectangle-fibre harmonic cancellation**, column factorisation, over the same indices. -/
theorem fibre_col_div {U V W Z : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (ht : 1 ≤ t)
    (hsum : U + V = W + Z) (hU : p ^ t ∣ U) (_hV : p ^ t ∣ V) (hW : p ^ t ∣ W)
    (hZ : p ^ t ∣ Z) (hε : ε = 1 ∨ ε = -1) :
    Div p t (∑ a ∈ (Ioc (W - V) (min U W)).filter (fun a => ¬ p ∣ a),
      (ε : ℚ) ^ a * (((W - 1).choose (a - 1) * (Z - 1).choose (V + a - W - 1) : ℕ) : ℚ)
        / ((a : ℚ) * ((V + a - W : ℕ) : ℚ))) := by
  have h := fibre_div_of_three (U := W) (V := Z) (W := U) hp h5 ht hW hZ hU hε
  have hL : U - Z = W - V := by omega
  have hb : ∀ a, Z + a - U = V + a - W := fun a => by omega
  rw [hL, min_comm W U] at h
  simpa only [fibreWeight, hb] using h

end SignedTables

end

/-! ## Module `ProdSubProd` -/

section

/-
Copyright 2026 antanairesis. Released under the Apache License 2.0.

Compensation lemma for products: if `p ^ v i` divides `y i`, `p ^ (v i + δ i)` divides
`x i - y i`, and the total valuation `∑ v` plus any single gain `δ i` reaches `N`, then the
two products agree modulo `p ^ N`.  The base `p` is an arbitrary integer.
-/

namespace SignedTables

open Finset

theorem prod_sub_prod_dvd {ι : Type*} (s : Finset ι) (p : ℤ) (x y : ι → ℤ) (v δ : ι → ℕ)
    (N : ℕ) (hy : ∀ i ∈ s, p ^ v i ∣ y i) (hd : ∀ i ∈ s, p ^ (v i + δ i) ∣ x i - y i)
    (hN : ∀ i ∈ s, N ≤ (∑ k ∈ s, v k) + δ i) :
    p ^ N ∣ ∏ i ∈ s, x i - ∏ i ∈ s, y i := by
  classical
  induction s using Finset.induction_on generalizing N with
  | empty => simp
  | insert a s ha ih =>
    have hx : p ^ v a ∣ x a := by
      have h1 : p ^ v a ∣ x a - y a :=
        (pow_dvd_pow p (Nat.le_add_right (v a) (δ a))).trans (hd a (mem_insert_self a s))
      simpa only [sub_add_cancel] using dvd_add h1 (hy a (mem_insert_self a s))
    rw [prod_insert ha, prod_insert ha,
      show x a * ∏ i ∈ s, x i - y a * ∏ i ∈ s, y i
        = x a * (∏ i ∈ s, x i - ∏ i ∈ s, y i) + (x a - y a) * ∏ i ∈ s, y i by ring]
    apply dvd_add
    · have hrec : p ^ (N - v a) ∣ ∏ i ∈ s, x i - ∏ i ∈ s, y i := by
        refine ih (N - v a) (fun i hi => hy i (mem_insert_of_mem hi))
          (fun i hi => hd i (mem_insert_of_mem hi)) (fun i hi => ?_)
        have h := hN i (mem_insert_of_mem hi)
        rw [sum_insert ha] at h
        omega
      refine (pow_dvd_pow p (show N ≤ v a + (N - v a) by omega)).trans ?_
      rw [pow_add]
      exact mul_dvd_mul hx hrec
    · have hprod : p ^ (∑ k ∈ s, v k) ∣ ∏ i ∈ s, y i := by
        rw [← prod_pow_eq_pow_sum]
        exact prod_dvd_prod_of_dvd _ _ (fun i hi => hy i (mem_insert_of_mem hi))
      have h := hN a (mem_insert_self a s)
      rw [sum_insert ha] at h
      refine (pow_dvd_pow p (show N ≤ (v a + δ a) + ∑ k ∈ s, v k by omega)).trans ?_
      rw [pow_add]
      exact mul_dvd_mul (hd a (mem_insert_self a s)) hprod

end SignedTables

end

/-! ## Module `Jacobsthal` -/

section

/-
Module M0: relative Jacobsthal congruence for `p ≥ 5`.

Author of the Lean code below: Daniel Whorlow (@draonbioetl), "-- Credit: Daniel Whorlow
(@draonbioetl)" in the header of the source file.
Source: Left to Solve proof `proofs/oeis-a364299.lean` of lefttosolve2/open-math-agents,
commit 9f0d46a2b267e2dd1109ba934465a8208b98948c, git blob
02dc5cfcc2fde42dcdf683ad41a588fefa52d083, file SHA-256
e74850faa040c56283a0c13c0ce4bb498a146d3a7e63d3e7a07a1d485f435565.
Licence: Apache License 2.0 (repository LICENSE, NOTICE and CONTRIBUTING.md);
Copyright 2026 Guillaume Baud and the Left to Solve contributors.

Reuse: source lines 26-1345 (the whole namespace `OMA_A364299_Jacobsthal`) are
copied byte for byte.  Nothing inside the namespace is changed.  Only this header, the
`OMA_A364299_Jacobsthal.jacobsthal_theorem`.
Generated by `checks/extract_jacobsthal.py`; do not edit by hand.
-/

open scoped BigOperators
open Finset Polynomial

namespace OMA_A364299_Jacobsthal

private def PDiv (p k : ℕ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), Nat.Coprime b p ∧ q = (a : ℚ) * (p : ℚ) ^ k / (b : ℚ)

private lemma PDiv.zero (p k : ℕ) : PDiv p k 0 :=
  ⟨0, 1, Nat.coprime_one_left p, by simp⟩

private lemma PDiv.intCast (p : ℕ) (a : ℤ) : PDiv p 0 (a : ℚ) :=
  ⟨a, 1, Nat.coprime_one_left p, by simp⟩

private lemma PDiv.natCast (p n : ℕ) : PDiv p 0 (n : ℚ) :=
  ⟨(n : ℤ), 1, Nat.coprime_one_left p, by simp⟩

private lemma PDiv.natCast_pow_dvd {p k n : ℕ} (hd : p ^ k ∣ n) : PDiv p k (n : ℚ) := by
  rcases hd with ⟨t, rfl⟩
  exact ⟨(t : ℤ), 1, Nat.coprime_one_left p, by push_cast; ring⟩

private lemma PDiv.intCast_pow_dvd {p k : ℕ} {n : ℤ} (hd : (p : ℤ) ^ k ∣ n) : PDiv p k (n : ℚ) := by
  rcases hd with ⟨t, rfl⟩
  exact ⟨t, 1, Nat.coprime_one_left p, by push_cast; ring⟩

private lemma PDiv.mono {p k₁ k₂ : ℕ} {q : ℚ} (h : PDiv p k₂ q) (hle : k₁ ≤ k₂) : PDiv p k₁ q := by
  rcases h with ⟨a, b, hcop, hq⟩
  refine ⟨a * (p : ℤ) ^ (k₂ - k₁), b, hcop, ?_⟩
  rw [hq]
  have hp : (p : ℚ) ^ k₂ = (p : ℚ) ^ (k₂ - k₁) * (p : ℚ) ^ k₁ := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hp]
  push_cast
  ring

private lemma PDiv.neg {p k : ℕ} {q : ℚ} (h : PDiv p k q) : PDiv p k (-q) := by
  rcases h with ⟨a, b, hcop, hq⟩
  exact ⟨-a, b, hcop, by rw [hq]; push_cast; ring⟩

private lemma PDiv.add {p k : ℕ} {q₁ q₂ : ℚ} (hp : p.Prime)
    (h₁ : PDiv p k q₁) (h₂ : PDiv p k q₂) : PDiv p k (q₁ + q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, hq₁⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, hq₂⟩
  have hb₁0 : (b₁ : ℚ) ≠ 0 := by
    intro h0; have : b₁ = 0 := by exact_mod_cast h0
    subst this; exact hp.ne_one (by simpa using hb₁)
  have hb₂0 : (b₂ : ℚ) ≠ 0 := by
    intro h0; have : b₂ = 0 := by exact_mod_cast h0
    subst this; exact hp.ne_one (by simpa using hb₂)
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, hb₁.mul_left hb₂, ?_⟩
  rw [hq₁, hq₂]
  push_cast
  field_simp [hb₁0, hb₂0]

private lemma PDiv.sub {p k : ℕ} {q₁ q₂ : ℚ} (hp : p.Prime)
    (h₁ : PDiv p k q₁) (h₂ : PDiv p k q₂) : PDiv p k (q₁ - q₂) := by
  rw [sub_eq_add_neg]; exact h₁.add hp h₂.neg

private lemma PDiv.mul {p k₁ k₂ : ℕ} {q₁ q₂ : ℚ}
    (h₁ : PDiv p k₁ q₁) (h₂ : PDiv p k₂ q₂) : PDiv p (k₁ + k₂) (q₁ * q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, hq₁⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, hq₂⟩
  refine ⟨a₁ * a₂, b₁ * b₂, hb₁.mul_left hb₂, ?_⟩
  rw [hq₁, hq₂, pow_add]
  push_cast
  ring

private lemma PDiv.pow {p k : ℕ} {q : ℚ} (h : PDiv p k q) (m : ℕ) :
    PDiv p (k * m) (q ^ m) := by
  induction m with
  | zero => simpa using PDiv.natCast p 1
  | succ m ih =>
    rw [pow_succ, Nat.mul_succ]
    exact ih.mul h

private lemma PDiv.sum {ι : Type*} {p k : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, PDiv p k (f i)) : PDiv p k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PDiv.zero p k
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add hp
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma PDiv.div_nat_coprime {p k d : ℕ} {q : ℚ} (h : PDiv p k q) (hd : Nat.Coprime d p) :
    PDiv p k (q / d) := by
  rcases h with ⟨a, b, hb, hq⟩
  refine ⟨a, b * d, hb.mul_left hd, ?_⟩
  rw [hq]; push_cast; ring

private lemma PDiv.div_nat {p k d : ℕ} {q : ℚ} (hp : p.Prime) (h : PDiv p k q)
    (hd : 0 < d) (hv : padicValNat p d ≤ k) :
    PDiv p (k - padicValNat p d) (q / d) := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p d
  have hdv : p ^ v ∣ d := pow_padicValNat_dvd
  rcases hdv with ⟨u, hu⟩
  have hcop : Nat.Coprime u p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hpu
    have hdv1 : p ^ (v + 1) ∣ d := by
      rcases hpu with ⟨w, hw⟩
      refine ⟨w, ?_⟩
      rw [hu, hw, pow_succ]; ring
    have hle := (padicValNat_dvd_iff_le hd.ne').mp hdv1
    omega
  rcases h with ⟨a, b, hb, hq⟩
  refine ⟨a, b * u, hb.mul_left hcop, ?_⟩
  rw [hq, hu]
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpk : (p : ℚ) ^ k = (p : ℚ) ^ (k - v) * (p : ℚ) ^ v := by
    rw [← pow_add, Nat.sub_add_cancel hv]
  rw [hpk]
  push_cast
  field_simp [hp0]

private lemma PDiv.int_dvd_of_pdiv {p k : ℕ} {n : ℤ} (hp : p.Prime) (h : PDiv p k (n : ℚ)) :
    (p : ℤ) ^ k ∣ n := by
  rcases h with ⟨a, b, hb, hq⟩
  have hb0 : (b : ℚ) ≠ 0 := by
    intro h0; have : b = 0 := by exact_mod_cast h0
    subst this; exact hp.ne_one (by simpa using hb)
  have heq_q : (n : ℚ) * (b : ℚ) = (a : ℚ) * (p : ℚ) ^ k := by
    rw [hq]; field_simp [hb0]
  have heq_z : n * (b : ℤ) = a * (p : ℤ) ^ k := by exact_mod_cast heq_q
  have hdvd : (p : ℤ) ^ k ∣ n * (b : ℤ) := ⟨a, by linarith⟩
  have hcop : IsCoprime ((p : ℤ) ^ k) (b : ℤ) := by
    have : Nat.Coprime (p ^ k) b := (hb.symm).pow_left k
    exact_mod_cast this.isCoprime
  exact hcop.dvd_of_dvd_mul_right hdvd

private lemma PDiv.one_add_ne_zero {p : ℕ} {x : ℚ} (hp : p.Prime) (hx : PDiv p 1 x) :
    1 + x ≠ 0 := by
  intro h0
  have hneg : PDiv p 1 (-1 : ℤ) := by
    have : ((-1 : ℤ) : ℚ) = x := by push_cast; linarith
    rw [this]; exact hx
  have hdvd := PDiv.int_dvd_of_pdiv hp hneg
  simp only [pow_one, dvd_neg] at hdvd
  have h1 : p ∣ 1 := by exact_mod_cast hdvd
  exact hp.ne_one (Nat.dvd_one.mp h1)

private lemma padicValNat_le_pred {p d : ℕ} (hp : p.Prime) (hd : 0 < d) :
    padicValNat p d ≤ d - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p d
  have hle : p ^ v ≤ d := Nat.le_of_dvd hd pow_padicValNat_dvd
  have h2 : v < 2 ^ v := Nat.lt_two_pow_self
  have h2p : 2 ^ v ≤ p ^ v := Nat.pow_le_pow_left hp.two_le v
  omega

private lemma four_mul_padicValNat_le {p d : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hd : 0 < d) :
    4 * padicValNat p d ≤ d - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p d
  have hle : p ^ v ≤ d := Nat.le_of_dvd hd pow_padicValNat_dvd
  have h5v : 4 * v + 1 ≤ 5 ^ v := by
    induction v with
    | zero => simp
    | succ v ih =>
      have : 5 ^ (v + 1) = 5 * 5 ^ v := by ring
      omega
  have h5p : 5 ^ v ≤ p ^ v := Nat.pow_le_pow_left h5 v
  omega

private lemma factorial_split_nat (p : ℕ) (hp : 1 ≤ p) (q r : ℕ) :
    (q * p + r).factorial =
      p ^ q * q.factorial *
        (∏ u ∈ Finset.range q, ∏ j ∈ Finset.Icc 1 (p - 1), (u * p + j)) *
        (∏ j ∈ Finset.Icc 1 r, (q * p + j)) := by
  induction r with
  | zero =>
    simp only [add_zero, Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.prod_empty, mul_one]
    induction q with
    | zero => simp
    | succ q ih =>
      have hstep : ((q + 1) * p).factorial =
          ((q + 1) * p) * (∏ j ∈ Finset.Icc 1 (p - 1), (q * p + j)) * (q * p).factorial := by
        have hrec : ∀ s : ℕ, (q * p + s).factorial =
            (∏ j ∈ Finset.Icc 1 s, (q * p + j)) * (q * p).factorial := by
          intro s
          induction s with
          | zero => simp
          | succ s ihs =>
            rw [show q * p + (s + 1) = (q * p + s) + 1 by omega, Nat.factorial_succ, ihs,
              show Finset.Icc 1 (s + 1) = insert (s + 1) (Finset.Icc 1 s) by
                ext x; simp [Finset.mem_Icc]; omega,
              Finset.prod_insert (by simp)]
            ring
        have h1 := hrec (p - 1)
        have h2 : (q + 1) * p = (q * p + (p - 1)) + 1 := by rw [Nat.add_mul, one_mul]; omega
        rw [h2, Nat.factorial_succ, h1, ← h2]
        ring
      rw [hstep, ih, Finset.prod_range_succ, pow_succ, Nat.factorial_succ]
      ring
  | succ r ih =>
    rw [show q * p + (r + 1) = (q * p + r) + 1 by omega, Nat.factorial_succ, ih,
      show Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) by
        ext x; simp [Finset.mem_Icc]; omega,
      Finset.prod_insert (by simp)]
    ring

private lemma four_mul_padicValNat_factorial_le {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (n : ℕ) :
    (p - 1) * padicValNat p n.factorial ≤ n := by
  have : Fact p.Prime := ⟨hp⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < p
    · have hnd : ¬ p ∣ n.factorial := by
        intro hd; have := hp.dvd_factorial.mp hd; omega
      rw [padicValNat.eq_zero_of_not_dvd hnd, mul_zero]; exact Nat.zero_le _
    · set q := n / p
      set r := n % p
      have hqr : q * p + r = n := by simpa [mul_comm] using Nat.div_add_mod n p
      have hq_lt : q < n := Nat.div_lt_self (by omega) hp.one_lt
      have hr_lt : r < p := Nat.mod_lt n hp.pos
      have hsplit := factorial_split_nat p (by omega) q r
      rw [hqr] at hsplit
      have hcop1 : Nat.Coprime (∏ u ∈ Finset.range q, ∏ j ∈ Finset.Icc 1 (p - 1), (u * p + j)) p := by
        refine Nat.Coprime.prod_left fun u _ => Nat.Coprime.prod_left fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
        intro hd
        have : p ∣ j := (Nat.dvd_add_right (dvd_mul_left p u)).mp hd
        have := Nat.le_of_dvd (by omega) this; omega
      have hcop2 : Nat.Coprime (∏ j ∈ Finset.Icc 1 r, (q * p + j)) p := by
        refine Nat.Coprime.prod_left fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
        intro hd
        have : p ∣ j := (Nat.dvd_add_right (dvd_mul_left p q)).mp hd
        have := Nat.le_of_dvd (by omega) this; omega
      have hcop : Nat.Coprime
          ((∏ u ∈ Finset.range q, ∏ j ∈ Finset.Icc 1 (p - 1), (u * p + j)) *
           (∏ j ∈ Finset.Icc 1 r, (q * p + j))) p := hcop1.mul_left hcop2
      have hval_cop : padicValNat p
          ((∏ u ∈ Finset.range q, ∏ j ∈ Finset.Icc 1 (p - 1), (u * p + j)) *
           (∏ j ∈ Finset.Icc 1 r, (q * p + j))) = 0 := by
        apply padicValNat.eq_zero_of_not_dvd
        intro hd
        exact hp.ne_one (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl))
      have hval : padicValNat p n.factorial = q + padicValNat p q.factorial := by
        rw [hsplit, mul_assoc (p ^ q * q.factorial),
          padicValNat.mul (mul_ne_zero (pow_ne_zero q hp.ne_zero) (Nat.factorial_ne_zero q))
            (by intro h0; rw [h0] at hcop; exact hp.ne_one (by simpa using hcop)),
          hval_cop, add_zero,
          padicValNat.mul (pow_ne_zero q hp.ne_zero) (Nat.factorial_ne_zero q),
          padicValNat.prime_pow]
      rw [hval, mul_add]
      have hih := ih q hq_lt
      have hmul : (p - 1) * q + q = q * p := by
        have : p = (p - 1) + 1 := by omega
        calc (p - 1) * q + q = ((p - 1) + 1) * q := by ring
          _ = p * q := by rw [← this]
          _ = q * p := mul_comm p q
      omega

-- Step 1: Truncated logarithm logM and its additivity + inversion lemmas
private def logM (M : ℕ) (x : ℚ) : ℚ :=
  ∑ m ∈ Finset.Icc 1 M, ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) * x ^ m

private noncomputable def logM_poly (M : ℕ) : Polynomial ℚ :=
  ∑ m ∈ Finset.Icc 1 M, Polynomial.C ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) * Polynomial.X ^ m

private lemma eval_logM_poly (M : ℕ) (x : ℚ) : (logM_poly M).eval x = logM M x := by
  simp [logM_poly, logM, Polynomial.eval_finset_sum]

private lemma natDegree_logM_poly_le (M : ℕ) : (logM_poly M).natDegree ≤ M := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [Finset.mem_Icc] at hm
  calc (Polynomial.C ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) * Polynomial.X ^ m).natDegree
      ≤ (Polynomial.C ((-1 : ℚ) ^ (m - 1) / (m : ℚ))).natDegree + (Polynomial.X ^ m).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ 0 + m := Nat.add_le_add (Polynomial.natDegree_C _).le (Polynomial.natDegree_X_pow_le m)
    _ ≤ M := by omega

private lemma deriv_logM_poly (M : ℕ) :
    (1 + Polynomial.X) * Polynomial.derivative (logM_poly M) = 1 - (-Polynomial.X) ^ M := by
  have hd : Polynomial.derivative (logM_poly M) = ∑ k ∈ Finset.range M, (-Polynomial.X) ^ k := by
    simp only [logM_poly, map_sum, Polynomial.derivative_C_mul_X_pow]
    refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
    · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro m hm
      rw [Finset.mem_Icc] at hm
      have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [show (-Polynomial.X : Polynomial ℚ) ^ (m - 1) =
        Polynomial.C ((-1 : ℚ) ^ (m - 1)) * Polynomial.X ^ (m - 1) by
          rw [show (-Polynomial.X : Polynomial ℚ) = Polynomial.C (-1) * Polynomial.X by simp,
            mul_pow, map_pow]]
      congr 2
      field_simp [hm0]
  rw [hd]
  clear hd
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private lemma logM_mul {p M : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : PDiv p 2 x) (hy : PDiv p 2 y) :
    PDiv p M (logM M (x + y + x * y) - logM M x - logM M y) := by
  by_cases hM : M = 0
  · subst hM; simp [logM]; exact PDiv.zero p 0
  set u : Polynomial ℚ := Polynomial.C x + Polynomial.C (1 + x) * Polynomial.X
  set P : Polynomial ℚ := (logM_poly M).comp u - Polynomial.C (logM M x) - logM_poly M
  have hP0 : P.eval 0 = 0 := by
    have hlog0 : logM M 0 = 0 := by
      simp only [logM]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [Finset.mem_Icc] at hm; rw [zero_pow (by omega), mul_zero]
    simp only [P, u, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_zero, add_zero,
      eval_logM_poly, hlog0, sub_self, sub_zero]
  have hPy : P.eval y = logM M (x + y + x * y) - logM M x - logM M y := by
    simp only [P, u, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, eval_logM_poly]
    congr 2; ring
  have hPdeg : P.natDegree ≤ M := by
    have hudeg : u.natDegree ≤ 1 := by
      calc u.natDegree ≤ max (Polynomial.C x).natDegree (Polynomial.C (1 + x) * Polynomial.X).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ max 0 (0 + 1) := by
            gcongr
            · exact (Polynomial.natDegree_C _).le
            · calc (Polynomial.C (1 + x) * Polynomial.X).natDegree
                  ≤ (Polynomial.C (1 + x)).natDegree + Polynomial.X.natDegree := Polynomial.natDegree_mul_le
                _ ≤ 0 + 1 := Nat.add_le_add (Polynomial.natDegree_C _).le Polynomial.natDegree_X_le
        _ = 1 := rfl
    have hcomp : ((logM_poly M).comp u).natDegree ≤ M := by
      calc ((logM_poly M).comp u).natDegree ≤ (logM_poly M).natDegree * u.natDegree :=
            Polynomial.natDegree_comp_le
        _ ≤ M * 1 := Nat.mul_le_mul (natDegree_logM_poly_le M) hudeg
        _ = M := mul_one M
    calc P.natDegree ≤ max ((logM_poly M).comp u - Polynomial.C (logM M x)).natDegree (logM_poly M).natDegree :=
          Polynomial.natDegree_sub_le _ _
      _ ≤ max (max ((logM_poly M).comp u).natDegree (Polynomial.C (logM M x)).natDegree) (logM_poly M).natDegree := by
          gcongr; exact Polynomial.natDegree_sub_le _ _
      _ ≤ M := by
          have := natDegree_logM_poly_le M
          have := (Polynomial.natDegree_C (logM M x)).le
          omega
  have h1x_ne : (1 + x : ℚ) ≠ 0 := PDiv.one_add_ne_zero hp (hx.mono (by decide))
  set R : Polynomial ℚ := (-Polynomial.X) ^ M - (-u) ^ M
  have hode : (1 + Polynomial.X) * Polynomial.derivative P = R := by
    have hdu : Polynomial.derivative u = Polynomial.C (1 + x) := by
      simp [u, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
        Polynomial.derivative_X]
    have h1u : 1 + u = Polynomial.C (1 + x) * (1 + Polynomial.X) := by
      simp only [u, map_add, map_one]; ring
    have hdP : Polynomial.derivative P =
        (Polynomial.derivative (logM_poly M)).comp u * Polynomial.C (1 + x) -
        Polynomial.derivative (logM_poly M) := by
      simp only [P, Polynomial.derivative_sub, Polynomial.derivative_comp, hdu,
        Polynomial.derivative_C, sub_zero]
      ring
    have hcomp_id := congrArg (fun q => Polynomial.comp q u) (deriv_logM_poly M)
    simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp,
      Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.neg_comp] at hcomp_id
    have hmul : Polynomial.C (1 + x) * ((1 + Polynomial.X) * Polynomial.derivative P) =
        Polynomial.C (1 + x) * R := by
      calc Polynomial.C (1 + x) * ((1 + Polynomial.X) * Polynomial.derivative P)
          = Polynomial.C (1 + x) * ((1 + u) * (Polynomial.derivative (logM_poly M)).comp u) -
            Polynomial.C (1 + x) * ((1 + Polynomial.X) * Polynomial.derivative (logM_poly M)) := by
              rw [hdP, h1u]; ring
        _ = Polynomial.C (1 + x) * (1 - (-u) ^ M) - Polynomial.C (1 + x) * (1 - (-Polynomial.X) ^ M) := by
              rw [hcomp_id, deriv_logM_poly]
        _ = Polynomial.C (1 + x) * R := by simp only [R]; ring
    exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr h1x_ne) hmul
  have hR_coeff : ∀ j ≤ M, PDiv p (2 * (M - j)) (R.coeff j) := by
    intro j hj
    have hu_neg : -u = Polynomial.C (-x) + Polynomial.C (-(1 + x)) * Polynomial.X := by
      simp only [u, map_neg]; ring
    have huM : ((-u) ^ M).coeff j =
        (Nat.choose M j : ℚ) * (-x) ^ (M - j) * (-(1 + x)) ^ j := by
      rw [hu_neg, add_pow, Polynomial.finsetSum_coeff]
      have hterm : ∀ i ∈ Finset.range (M + 1),
          ((Polynomial.C (-x)) ^ i * (Polynomial.C (-(1 + x)) * Polynomial.X) ^ (M - i) *
            (Nat.choose M i : Polynomial ℚ)).coeff j =
          if M - i = j then (Nat.choose M i : ℚ) * (-x) ^ i * (-(1 + x)) ^ (M - i) else 0 := by
        intro i _
        rw [mul_pow, ← map_pow, ← map_pow, ← Polynomial.C_eq_natCast]
        have hrew : Polynomial.C ((-x) ^ i) * (Polynomial.C ((-(1 + x)) ^ (M - i)) * Polynomial.X ^ (M - i)) *
              Polynomial.C (Nat.choose M i : ℚ) =
            Polynomial.C ((Nat.choose M i : ℚ) * (-x) ^ i * (-(1 + x)) ^ (M - i)) * Polynomial.X ^ (M - i) := by
          simp only [map_mul]; ring
        rw [hrew, Polynomial.coeff_C_mul_X_pow]
        by_cases h : j = M - i
        · rw [if_pos h, if_pos h.symm]
        · rw [if_neg h, if_neg (Ne.symm h)]
      rw [Finset.sum_congr rfl hterm]
      rw [Finset.sum_eq_single (M - j)]
      · rw [if_pos (by omega), show M - (M - j) = j by omega, Nat.choose_symm hj]
      · intro i hi hne
        rw [Finset.mem_range] at hi
        rw [if_neg (by omega)]
      · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
    have hXM : ((-Polynomial.X : Polynomial ℚ) ^ M).coeff j =
        if j = M then (-1 : ℚ) ^ M else 0 := by
      rw [show (-Polynomial.X : Polynomial ℚ) = Polynomial.C (-1) * Polynomial.X by simp,
        mul_pow, ← map_pow, Polynomial.coeff_C_mul_X_pow]
    rw [show R.coeff j = ((-Polynomial.X : Polynomial ℚ) ^ M).coeff j - ((-u) ^ M).coeff j from
      Polynomial.coeff_sub _ _ j, hXM, huM]
    have h1 : PDiv p (2 * (M - j)) (if j = M then (-1 : ℚ) ^ M else 0) := by
      split_ifs with h
      · rw [h]; simp only [Nat.sub_self, mul_zero]
        exact ⟨(-1 : ℤ) ^ M, 1, Nat.coprime_one_left p, by push_cast; ring⟩
      · exact PDiv.zero p _
    have h2 : PDiv p (2 * (M - j)) ((Nat.choose M j : ℚ) * (-x) ^ (M - j) * (-(1 + x)) ^ j) := by
      have hc : PDiv p 0 (Nat.choose M j : ℚ) := PDiv.natCast p _
      have hx' : PDiv p (2 * (M - j)) ((-x) ^ (M - j)) := hx.neg.pow (M - j)
      have h1x : PDiv p 0 (-(1 + x)) := ((PDiv.natCast p 1).add hp (hx.mono (Nat.zero_le 2))).neg
      have h1xj : PDiv p 0 ((-(1 + x)) ^ j) := by simpa using h1x.pow j
      simpa using (hc.mul hx').mul h1xj
    exact h1.sub hp h2
  have hdP_coeff : ∀ k < M, PDiv p (2 * (M - k)) ((Polynomial.derivative P).coeff k) := by
    intro k hk
    induction k with
    | zero =>
      have h0 := congrArg (fun q : Polynomial ℚ => q.coeff 0) hode
      simp only [Polynomial.mul_coeff_zero, Polynomial.coeff_add, Polynomial.coeff_one_zero,
        Polynomial.coeff_X_zero, add_zero, one_mul] at h0
      rw [h0]
      exact hR_coeff 0 (Nat.zero_le M)
    | succ k ih =>
      have hk1 := congrArg (fun q : Polynomial ℚ => q.coeff (k + 1)) hode
      rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul] at hk1
      have heq : (Polynomial.derivative P).coeff (k + 1) =
          R.coeff (k + 1) - (Polynomial.derivative P).coeff k := by linarith
      rw [heq]
      exact (hR_coeff (k + 1) (by omega)).sub hp ((ih (by omega)).mono (by omega))
  have hP_eval : P.eval y =
      ∑ k ∈ Finset.range M, ((Polynomial.derivative P).coeff k / ((k + 1 : ℕ) : ℚ)) * y ^ (k + 1) := by
    rw [Polynomial.eval_eq_sum_range' (n := M + 1) (by omega), Finset.sum_range_succ']
    have hcoeff0 : P.coeff 0 = 0 := by simpa [Polynomial.coeff_zero_eq_eval_zero] using hP0
    rw [hcoeff0, pow_zero, mul_one, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [Polynomial.coeff_derivative]
    push_cast
    field_simp [hk1]
  rw [← hPy, hP_eval]
  refine PDiv.sum hp (Finset.range M) _ fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hv_le : padicValNat p (k + 1) ≤ k := by
    have := padicValNat_le_pred hp (by omega : 0 < k + 1); omega
  have h1 := (hdP_coeff k hk).mul (hy.pow (k + 1))
  have hrew : (Polynomial.derivative P).coeff k / ((k + 1 : ℕ) : ℚ) * y ^ (k + 1) =
      ((Polynomial.derivative P).coeff k * y ^ (k + 1)) / ((k + 1 : ℕ) : ℚ) := by ring
  rw [hrew]
  exact (h1.div_nat hp (by omega) (by omega)).mono (by omega)

private lemma logM_prod {ι : Type*} {p M : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, PDiv p 2 (f i)) :
    PDiv p 2 ((∏ i ∈ s, (1 + f i)) - 1) ∧
    PDiv p M (logM M ((∏ i ∈ s, (1 + f i)) - 1) - ∑ i ∈ s, logM M (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, sub_self, Finset.sum_empty, sub_zero]
    refine ⟨PDiv.zero p 2, ?_⟩
    have h0 : logM M 0 = 0 := by
      simp only [logM]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [Finset.mem_Icc] at hm
      rw [zero_pow (by omega), mul_zero]
    rw [h0]; exact PDiv.zero p M
  | @insert a s ha ih =>
    obtain ⟨hprod2, hlog_s⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hfa := hf a (Finset.mem_insert_self a s)
    set x := f a
    set y := (∏ i ∈ s, (1 + f i)) - 1
    have hprod_eq : (∏ i ∈ insert a s, (1 + f i)) - 1 = x + y + x * y := by
      rw [Finset.prod_insert ha]
      simp only [x, y]; ring
    rw [hprod_eq, Finset.sum_insert ha]
    refine ⟨?_, ?_⟩
    · exact (hfa.add hp hprod2).add hp ((hfa.mul hprod2).mono (by decide))
    · have hstep := logM_mul (M := M) hp hfa hprod2
      have hrew : logM M (x + y + x * y) - (logM M x + ∑ i ∈ s, logM M (f i)) =
          (logM M (x + y + x * y) - logM M x - logM M y) + (logM M y - ∑ i ∈ s, logM M (f i)) := by
        ring
      rw [hrew]
      exact hstep.add hp hlog_s

private lemma PDiv_of_logM {p K : ℕ} (hp : p.Prime) {q : ℚ}
    (hq2 : PDiv p 2 q) (hlog : PDiv p K (logM K q)) : PDiv p K q := by
  by_cases hK : K ≤ 2
  · exact hq2.mono hK
  suffices h : ∀ k ≤ K, 2 ≤ k → PDiv p k q from h K le_rfl (by omega)
  intro k hk hk2
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk2' : k < 2
    · have : k + 1 = 2 := by omega
      rw [this]; exact hq2
    · have hqk : PDiv p k q := ih (by omega) (by omega)
      have hsplit : logM K q = q + ∑ m ∈ Finset.Icc 2 K, ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) * q ^ m := by
        simp only [logM]
        rw [show Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) by
              ext x; simp [Finset.mem_Icc]; omega,
            Finset.sum_insert (by simp)]
        simp
      have hrest : PDiv p (k + 1) (∑ m ∈ Finset.Icc 2 K, ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) * q ^ m) := by
        refine PDiv.sum hp _ _ fun m hm => ?_
        rw [Finset.mem_Icc] at hm
        have hv : padicValNat p m ≤ m - 1 := padicValNat_le_pred hp (by omega)
        have hqm : PDiv p (k * m) (q ^ m) := hqk.pow m
        have h1 : PDiv p (k * m) ((-1 : ℚ) ^ (m - 1) * q ^ m) := by
          have hs : PDiv p 0 ((-1 : ℚ) ^ (m - 1)) :=
            ⟨(-1 : ℤ) ^ (m - 1), 1, Nat.coprime_one_left p, by push_cast; ring⟩
          simpa using hs.mul hqm
        have hk2_ge : 2 ≤ k := by omega
        have hkm1 : 2 * m ≤ k * m := Nat.mul_le_mul_right m hk2_ge
        have hkm2 : k + m ≤ k * m := by nlinarith
        have h2 : PDiv p (k * m - padicValNat p m) (((-1 : ℚ) ^ (m - 1) * q ^ m) / (m : ℚ)) :=
          h1.div_nat hp (by omega) (by omega)
        have hrew : ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) * q ^ m = ((-1 : ℚ) ^ (m - 1) * q ^ m) / (m : ℚ) := by
          ring
        rw [hrew]
        exact h2.mono (by omega)
      have hq_eq : q = logM K q - ∑ m ∈ Finset.Icc 2 K, ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) * q ^ m := by
        linarith
      rw [hq_eq]
      exact (hlog.mono hk).sub hp hrest

-- Step 2: Odd polynomial identity for S_m(n) = ∑_{u=0}^{n-1} (u*(u+1))^m
private def Sm (m n : ℕ) : ℚ :=
  ∑ u ∈ Finset.range n, ((u * (u + 1) : ℕ) : ℚ) ^ m

private noncomputable def descPoly (k : ℕ) : Polynomial ℤ :=
  ∏ i ∈ Finset.range k, (Polynomial.X - Polynomial.C (i : ℤ))

private lemma descPoly_natDegree (k : ℕ) : (descPoly k).natDegree = k := by
  induction k with
  | zero => simp [descPoly]
  | succ k ih =>
    rw [descPoly, Finset.prod_range_succ]
    change (descPoly k * (Polynomial.X - Polynomial.C (k : ℤ))).natDegree = k + 1
    have hmon : (Polynomial.X - Polynomial.C (k : ℤ)).Monic := Polynomial.monic_X_sub_C _
    have hdeg1 : (Polynomial.X - Polynomial.C (k : ℤ)).natDegree = 1 := Polynomial.natDegree_X_sub_C _
    have hne : descPoly k ≠ 0 := by
      intro h0
      have := congrArg (Polynomial.eval (k : ℤ)) h0
      simp only [descPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_zero, Finset.prod_eq_zero_iff] at this
      rcases this with ⟨i, hi, hiz⟩
      rw [Finset.mem_range] at hi; omega
    rw [mul_comm, hmon.natDegree_mul' hne, ih, hdeg1]; omega

private lemma descPoly_monic (k : ℕ) : (descPoly k).Monic := by
  induction k with
  | zero => simp [descPoly]
  | succ k ih =>
    rw [descPoly, Finset.prod_range_succ]
    exact ih.mul (Polynomial.monic_X_sub_C _)

private lemma descPoly_diff (k : ℕ) :
    (descPoly (k + 1)).comp (Polynomial.X + 1) - descPoly (k + 1) =
      Polynomial.C ((k + 1 : ℕ) : ℤ) * descPoly k := by
  have h1 : (descPoly (k + 1)).comp (Polynomial.X + 1) =
      (Polynomial.X + 1) * descPoly k := by
    simp only [descPoly, Polynomial.prod_comp, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.C_comp]
    rw [Finset.prod_range_succ', mul_comm]
    simp only [Nat.cast_zero, map_zero, sub_zero]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Nat.cast_add, Nat.cast_one, map_add, map_one]; ring
  have h2 : descPoly (k + 1) = descPoly k * (Polynomial.X - Polynomial.C (k : ℤ)) := by
    simp only [descPoly, Finset.prod_range_succ]
  rw [h1, h2, Nat.cast_add, Nat.cast_one, map_add, map_one]
  ring

private lemma exists_descPoly_combo : ∀ (d : ℕ) (g : Polynomial ℤ), g.natDegree ≤ d →
    ∃ c : ℕ → ℤ, g = ∑ k ∈ Finset.range (d + 1), Polynomial.C (c k) * descPoly k := by
  intro d
  induction d with
  | zero =>
    intro g hg
    refine ⟨fun _ => g.coeff 0, ?_⟩
    rw [Finset.sum_range_one]
    simp only [descPoly, Finset.range_zero, Finset.prod_empty, mul_one]
    exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hg)
  | succ d ih =>
    intro g hg
    set a := g.coeff (d + 1)
    set g' := g - Polynomial.C a * descPoly (d + 1)
    have hg'_deg : g'.natDegree ≤ d := by
      by_cases h0 : g' = 0
      · simp [h0]
      have hle : g'.natDegree ≤ d + 1 := by
        calc g'.natDegree ≤ max g.natDegree (Polynomial.C a * descPoly (d + 1)).natDegree :=
              Polynomial.natDegree_sub_le _ _
          _ ≤ max (d + 1) (0 + (d + 1)) := by
              gcongr
              calc (Polynomial.C a * descPoly (d + 1)).natDegree
                  ≤ (Polynomial.C a).natDegree + (descPoly (d + 1)).natDegree := Polynomial.natDegree_mul_le
                _ ≤ 0 + (d + 1) := by rw [descPoly_natDegree]; exact Nat.add_le_add_right (Polynomial.natDegree_C _).le _
          _ = d + 1 := by omega
      have hc0 : g'.coeff (d + 1) = 0 := by
        simp only [g', Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        have hlc : (descPoly (d + 1)).coeff (d + 1) = 1 := by
          have h := (descPoly_monic (d + 1)).leadingCoeff
          rwa [Polynomial.leadingCoeff, descPoly_natDegree] at h
        rw [hlc, mul_one, sub_self]
      have hne : g'.natDegree ≠ d + 1 := by
        intro heq
        have := Polynomial.leadingCoeff_ne_zero.mpr h0
        rw [Polynomial.leadingCoeff, heq] at this
        exact this hc0
      omega
    obtain ⟨c, hc⟩ := ih g' hg'_deg
    refine ⟨fun k => if k = d + 1 then a else c k, ?_⟩
    rw [Finset.sum_range_succ]
    dsimp only
    rw [if_pos rfl]
    have hsum : ∑ k ∈ Finset.range (d + 1), Polynomial.C (if k = d + 1 then a else c k) * descPoly k =
        ∑ k ∈ Finset.range (d + 1), Polynomial.C (c k) * descPoly k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [if_neg (by omega)]
    rw [hsum, ← hc]
    simp [g']

private lemma odd_dvd_add_pow_sub (b c : ℤ) (k : ℕ) (hk : 1 ≤ k) :
    b * c * (b + c) ∣ (b + c) ^ (2 * k + 1) - b ^ (2 * k + 1) - c ^ (2 * k + 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨3, ?_⟩; ring
    · have hih := ih (by omega)
      have hodd : b + c ∣ b ^ (2 * k + 1) + c ^ (2 * k + 1) :=
        Odd.add_dvd_pow_add_pow b c ⟨k, rfl⟩
      rcases hih with ⟨u, hu⟩
      rcases hodd with ⟨v, hv⟩
      refine ⟨(b + c) ^ 2 * u + (b ^ (2 * k) + c ^ (2 * k)) + v, ?_⟩
      have hident : (b + c) ^ (2 * (k + 1) + 1) - b ^ (2 * (k + 1) + 1) - c ^ (2 * (k + 1) + 1) =
          (b + c) ^ 2 * ((b + c) ^ (2 * k + 1) - b ^ (2 * k + 1) - c ^ (2 * k + 1)) +
          b * c * (b + c) * (b ^ (2 * k) + c ^ (2 * k)) +
          b * c * (b ^ (2 * k + 1) + c ^ (2 * k + 1)) := by ring
      rw [hident, hu, hv]
      ring

private lemma Sm_diff_dvd (m b c : ℕ) :
    ∃ z : ℤ, ((2 * m + 1).factorial : ℚ) * (Sm m (b + c) - Sm m b - Sm m c) =
      (b : ℚ) * (c : ℚ) * ((b + c : ℕ) : ℚ) * (z : ℚ) := by
  set g : Polynomial ℤ := (Polynomial.X * (Polynomial.X + 1)) ^ m
  have hg_deg : g.natDegree ≤ 2 * m := by
    have h2 : (Polynomial.X * (Polynomial.X + 1) : Polynomial ℤ).natDegree ≤ 2 := by
      calc (Polynomial.X * (Polynomial.X + 1) : Polynomial ℤ).natDegree
          ≤ Polynomial.X.natDegree + (Polynomial.X + 1 : Polynomial ℤ).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 1 + 1 := by
            gcongr
            · exact Polynomial.natDegree_X_le
            · calc (Polynomial.X + 1 : Polynomial ℤ).natDegree
                  ≤ max Polynomial.X.natDegree (1 : Polynomial ℤ).natDegree := Polynomial.natDegree_add_le _ _
                _ ≤ 1 := by simp [Polynomial.natDegree_X_le]
        _ = 2 := rfl
    calc g.natDegree ≤ m * (Polynomial.X * (Polynomial.X + 1) : Polynomial ℤ).natDegree :=
          Polynomial.natDegree_pow_le
      _ ≤ m * 2 := Nat.mul_le_mul_left m h2
      _ = 2 * m := mul_comm m 2
  obtain ⟨d, hd⟩ := exists_descPoly_combo (2 * m) g hg_deg
  set F : ℕ := (2 * m + 1).factorial
  set P : Polynomial ℤ := ∑ k ∈ Finset.range (2 * m + 1),
    Polynomial.C (d k * ((F / (k + 1) : ℕ) : ℤ)) * descPoly (k + 1)
  have hP0 : P.eval 0 = 0 := by
    simp only [P, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C]
    refine Finset.sum_eq_zero fun k _ => ?_
    have h0 : (descPoly (k + 1)).eval 0 = 0 := by
      simp only [descPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos k)) (by simp)
    rw [h0, mul_zero]
  have hP_diff : P.comp (Polynomial.X + 1) - P = Polynomial.C (F : ℤ) * g := by
    simp only [P, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, ← Finset.sum_sub_distrib]
    have hterm : ∀ k ∈ Finset.range (2 * m + 1),
        Polynomial.C (d k * ((F / (k + 1) : ℕ) : ℤ)) * (descPoly (k + 1)).comp (Polynomial.X + 1) -
        Polynomial.C (d k * ((F / (k + 1) : ℕ) : ℤ)) * descPoly (k + 1) =
        Polynomial.C (F : ℤ) * (Polynomial.C (d k) * descPoly k) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [← mul_sub, descPoly_diff]
      have hdvd : (k + 1) ∣ F := Nat.dvd_factorial (Nat.succ_pos k) (by omega)
      have hF : ((F / (k + 1) : ℕ) : ℤ) * ((k + 1 : ℕ) : ℤ) = (F : ℤ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      rw [← mul_assoc, ← map_mul, show d k * ((F / (k + 1) : ℕ) : ℤ) * ((k + 1 : ℕ) : ℤ) =
        (F : ℤ) * d k by linear_combination d k * hF, map_mul, mul_assoc]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hd]
  have hP_eval : ∀ n : ℕ, ((P.eval (n : ℤ) : ℤ) : ℚ) = (F : ℚ) * Sm m n := by
    intro n
    induction n with
    | zero => simp [Sm, hP0]
    | succ n ih =>
      have h1 := congrArg (Polynomial.eval (n : ℤ)) hP_diff
      simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C] at h1
      have hgn : g.eval (n : ℤ) = ((n * (n + 1) : ℕ) : ℤ) ^ m := by
        simp [g]
      have hnext : P.eval ((n + 1 : ℕ) : ℤ) = P.eval (n : ℤ) + (F : ℤ) * ((n * (n + 1) : ℕ) : ℤ) ^ m := by
        rw [hgn] at h1; push_cast at h1 ⊢; linarith
      rw [hnext, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_natCast, ih]
      simp only [Sm, Finset.sum_range_succ, mul_add]
  -- Show P is an odd polynomial: P(-X) + P(X) = 0!
  have hP_odd : P.comp (-Polynomial.X) + P = 0 := by
    set H : Polynomial ℤ := P.comp (-Polynomial.X) + P
    have hH0 : H.eval 0 = 0 := by simp [H, hP0]
    have hHstep : H.comp (Polynomial.X + 1) - H = 0 := by
      have h1 : (P.comp (-Polynomial.X)).comp (Polynomial.X + 1) - P.comp (-Polynomial.X) =
          -(P.comp (Polynomial.X + 1) - P).comp (-Polynomial.X - 1) := by
        simp only [Polynomial.sub_comp, Polynomial.comp_assoc, Polynomial.neg_comp,
          Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp, Polynomial.sub_comp]
        have hrew1 : -(Polynomial.X + 1 : Polynomial ℤ) = -Polynomial.X - 1 := by ring
        have hrew2 : (-Polynomial.X - 1 : Polynomial ℤ) + 1 = -Polynomial.X := by ring
        rw [hrew1, hrew2]; ring
      have hgsym : g.comp (-Polynomial.X - 1) = g := by
        simp only [g, Polynomial.pow_comp, Polynomial.mul_comp, Polynomial.add_comp,
          Polynomial.X_comp, Polynomial.one_comp]
        congr 1; ring
      have hHdiff : H.comp (Polynomial.X + 1) - H =
          ((P.comp (-Polynomial.X)).comp (Polynomial.X + 1) - P.comp (-Polynomial.X)) +
          (P.comp (Polynomial.X + 1) - P) := by
        simp only [H, Polynomial.add_comp]; ring
      rw [hHdiff, h1, hP_diff, Polynomial.mul_comp, Polynomial.C_comp, hgsym, neg_add_cancel]
    have hHn : ∀ n : ℕ, H.eval (n : ℤ) = 0 := by
      intro n
      induction n with
      | zero => simpa using hH0
      | succ n ih =>
        have := congrArg (Polynomial.eval (n : ℤ)) hHstep
        simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero] at this
        push_cast; linarith
    by_contra hne
    have hinf : Set.Infinite {x : ℤ | H.IsRoot x} := by
      refine Set.Infinite.mono (s := Set.range (fun n : ℕ => (n : ℤ))) ?_
        (Set.infinite_range_of_injective Nat.cast_injective)
      rintro _ ⟨n, rfl⟩
      exact hHn n
    exact hinf (Polynomial.finite_setOf_isRoot hne)
  have hP_even_zero : ∀ k : ℕ, Even k → P.coeff k = 0 := by
    intro k hk
    have h0 := congrArg (fun q : Polynomial ℤ => q.coeff k) hP_odd
    simp only [Polynomial.coeff_add, Polynomial.coeff_zero] at h0
    have hcomp_neg : ∀ Q : Polynomial ℤ, (Q.comp (-Polynomial.X)).coeff k = (-1 : ℤ) ^ k * Q.coeff k := by
      intro Q
      induction Q using Polynomial.induction_on' with
      | add p q ihp ihq => simp [Polynomial.add_comp, ihp, ihq, mul_add]
      | monomial n a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, Polynomial.X_comp,
          show (-Polynomial.X : Polynomial ℤ) = Polynomial.C (-1) * Polynomial.X by simp,
          mul_pow, ← map_pow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow,
          Polynomial.coeff_C_mul_X_pow]
        split_ifs with h
        · rw [h]; ring
        · ring
    rw [hcomp_neg P, hk.neg_one_pow, one_mul] at h0
    omega
  have hdvd_P : (b : ℤ) * (c : ℤ) * ((b + c : ℕ) : ℤ) ∣
      P.eval ((b + c : ℕ) : ℤ) - P.eval (b : ℤ) - P.eval (c : ℤ) := by
    simp only [Polynomial.eval_eq_sum_range, ← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.dvd_sum fun k _ => ?_
    rcases Nat.even_or_odd k with hev | ⟨j, rfl⟩
    · rw [hP_even_zero k hev, zero_mul]; exact dvd_zero _
    · by_cases hj : j = 0
      · subst hj
        have : ((b + c : ℕ) : ℤ) ^ (2 * 0 + 1) - (b : ℤ) ^ (2 * 0 + 1) - (c : ℤ) ^ (2 * 0 + 1) = 0 := by
          push_cast; ring
        rw [this, mul_zero]; exact dvd_zero _
      · refine dvd_mul_of_dvd_right ?_ _
        simpa [Nat.cast_add] using odd_dvd_add_pow_sub (b : ℤ) (c : ℤ) j (by omega)
  rcases hdvd_P with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  have h1 : (F : ℚ) * (Sm m (b + c) - Sm m b - Sm m c) =
      ((P.eval ((b + c : ℕ) : ℤ) - P.eval (b : ℤ) - P.eval (c : ℤ) : ℤ) : ℚ) := by
    rw [Int.cast_sub, Int.cast_sub, hP_eval (b + c), hP_eval b, hP_eval c]
    ring
  rw [h1, hz]
  push_cast
  ring

-- Step 3: Sum of 1/(j*(p-j)) is divisible by p for p ≥ 5
private lemma sum_inv_sq_zmod_p {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    ∑ j ∈ Finset.Icc 1 (p - 1), ((j : ZMod p)⁻¹) ^ 2 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hfull : ∑ j ∈ Finset.Icc 1 (p - 1), ((j : ZMod p)⁻¹) ^ 2 = ∑ x : ZMod p, (x⁻¹) ^ 2 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p))]
    simp only [inv_zero, zero_pow two_ne_zero, add_zero]
    refine Finset.sum_bij (fun j _ => (j : ZMod p)) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h0
      have hdvd := (ZMod.natCast_eq_zero_iff j p).mp h0
      have := Nat.le_of_dvd (by omega) hdvd; omega
    · intro a ha b hb hab
      rw [Finset.mem_Icc] at ha hb
      have h1 := congrArg ZMod.val hab
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h1
      exact h1
    · intro x hx
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      refine ⟨x.val, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ZMod.natCast_zmod_val x⟩
      · by_contra hlt; have : x.val = 0 := by omega
        exact hx0 (by rw [← ZMod.natCast_zmod_val x, this, Nat.cast_zero])
      · have := x.val_lt; omega
    · intro _ _; rfl
  rw [hfull]
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  have h4ne : (4 : ZMod p) ≠ 1 := by
    intro h1
    have h3 : (3 : ZMod p) = 0 := by linear_combination h1
    have hdvd := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h3)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  have hbij : ∑ x : ZMod p, ((2 * x)⁻¹) ^ 2 = ∑ x : ZMod p, (x⁻¹) ^ 2 := by
    refine Fintype.sum_equiv (Equiv.mulLeft₀ (2 : ZMod p) h2ne) _ _ fun x => rfl
  have hmul : (4 : ZMod p) * ∑ x : ZMod p, (x⁻¹) ^ 2 = ∑ x : ZMod p, (x⁻¹) ^ 2 := by
    calc (4 : ZMod p) * ∑ x : ZMod p, (x⁻¹) ^ 2
        = (4 : ZMod p) * ∑ x : ZMod p, ((2 * x)⁻¹) ^ 2 := by rw [hbij]
      _ = ∑ x : ZMod p, (4 : ZMod p) * ((2 * x)⁻¹) ^ 2 := Finset.mul_sum _ _ _
      _ = ∑ x : ZMod p, (x⁻¹) ^ 2 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [mul_inv, mul_pow, ← mul_assoc]
            have : (4 : ZMod p) * ((2 : ZMod p)⁻¹) ^ 2 = 1 := by
              rw [show (4 : ZMod p) = 2 ^ 2 by norm_num, ← mul_pow, mul_inv_cancel₀ h2ne, one_pow]
            rw [this, one_mul]
  have h3s : ((4 : ZMod p) - 1) * ∑ x : ZMod p, (x⁻¹) ^ 2 = 0 := by linear_combination hmul
  exact (mul_eq_zero.mp h3s).resolve_left (sub_ne_zero.mpr h4ne)

private lemma pdiv_sum_pair_inv {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    PDiv p 1 (∑ j ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  set h := (p - 1) / 2
  have h2h : 2 * h = p - 1 := by
    have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega)); omega
  set S : ℚ := ∑ j ∈ Finset.Icc 1 h, (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ)
  set F : ℕ := (p - 1).factorial
  have hF_cop : Nat.Coprime F p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hd; have := hp.dvd_factorial.mp hd; omega
  have h2S : 2 * S = ∑ j ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ) := by
    have hsplit : Finset.Icc 1 (p - 1) = Finset.Icc 1 h ∪ Finset.Icc (h + 1) (p - 1) := by
      ext x; simp [Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 h) (Finset.Icc (h + 1) (p - 1)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rw [Finset.mem_Icc] at hx1 hx2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hsym : ∑ j ∈ Finset.Icc (h + 1) (p - 1), (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ) = S := by
      refine Finset.sum_bij (fun j _ => p - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨p - j, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro j hj; rw [Finset.mem_Icc] at hj
        rw [show p - (p - j) = j by omega, mul_comm]
    rw [hsym]; ring
  set N : ℕ := ∑ j ∈ Finset.Icc 1 (p - 1), (F / j) * (F / (p - j))
  have hN_eq : (2 : ℚ) * S = (N : ℚ) / ((F * F : ℕ) : ℚ) := by
    rw [h2S]
    have hF0 : (F : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (p - 1)
    have hterm : ∀ j ∈ Finset.Icc 1 (p - 1),
        (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ) =
        (((F / j) * (F / (p - j)) : ℕ) : ℚ) / ((F * F : ℕ) : ℚ) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hj1 : j ∣ F := Nat.dvd_factorial hj.1 hj.2
      have hj2 : (p - j) ∣ F := Nat.dvd_factorial (by omega) (by omega)
      have h1 : ((F / j : ℕ) : ℚ) * (j : ℚ) = (F : ℚ) := by exact_mod_cast Nat.div_mul_cancel hj1
      have h2 : ((F / (p - j) : ℕ) : ℚ) * ((p - j : ℕ) : ℚ) = (F : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hj2
      have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hjp0 : ((p - j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hFj0 : ((F / j : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) hj1) (by omega)).ne'
      have hFpj0 : ((F / (p - j) : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) hj2) (by omega)).ne'
      push_cast
      rw [show (F : ℚ) * (F : ℚ) = (((F / j : ℕ) : ℚ) * (j : ℚ)) * (((F / (p - j) : ℕ) : ℚ) * ((p - j : ℕ) : ℚ)) by
        rw [h1, h2]]
      field_simp [hj0, hjp0, hFj0, hFpj0]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Nat.cast_sum]
  have hN_dvd : p ∣ N := by
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [N, Nat.cast_sum, Nat.cast_mul]
    have hterm_z : ∀ j ∈ Finset.Icc 1 (p - 1),
        ((F / j : ℕ) : ZMod p) * ((F / (p - j) : ℕ) : ZMod p) =
        -((F : ZMod p) ^ 2) * ((j : ZMod p)⁻¹) ^ 2 := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hjne : (j : ZMod p) ≠ 0 := by
        intro h0; have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff j p).mp h0); omega
      have hjpne : ((p - j : ℕ) : ZMod p) ≠ 0 := by
        intro h0; have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (p - j) p).mp h0); omega
      have h1 : ((F / j : ℕ) : ZMod p) = (F : ZMod p) * (j : ZMod p)⁻¹ := by
        have hdiv1 : j ∣ F := Nat.dvd_factorial hj.1 hj.2
        have hm : ((F / j : ℕ) : ZMod p) * (j : ZMod p) = (F : ZMod p) := by
          rw [← Nat.cast_mul, Nat.div_mul_cancel hdiv1]
        calc ((F / j : ℕ) : ZMod p) = ((F / j : ℕ) : ZMod p) * ((j : ZMod p) * (j : ZMod p)⁻¹) := by
              rw [mul_inv_cancel₀ hjne, mul_one]
          _ = (((F / j : ℕ) : ZMod p) * (j : ZMod p)) * (j : ZMod p)⁻¹ := by ring
          _ = (F : ZMod p) * (j : ZMod p)⁻¹ := by rw [hm]
      have h2 : ((F / (p - j) : ℕ) : ZMod p) = (F : ZMod p) * ((p - j : ℕ) : ZMod p)⁻¹ := by
        have hdiv2 : p - j ∣ F := Nat.dvd_factorial (by omega) (by omega)
        have hm : ((F / (p - j) : ℕ) : ZMod p) * ((p - j : ℕ) : ZMod p) = (F : ZMod p) := by
          rw [← Nat.cast_mul, Nat.div_mul_cancel hdiv2]
        calc ((F / (p - j) : ℕ) : ZMod p) =
              ((F / (p - j) : ℕ) : ZMod p) * (((p - j : ℕ) : ZMod p) * ((p - j : ℕ) : ZMod p)⁻¹) := by
              rw [mul_inv_cancel₀ hjpne, mul_one]
          _ = (((F / (p - j) : ℕ) : ZMod p) * ((p - j : ℕ) : ZMod p)) * ((p - j : ℕ) : ZMod p)⁻¹ := by ring
          _ = (F : ZMod p) * ((p - j : ℕ) : ZMod p)⁻¹ := by rw [hm]
      have hpj : ((p - j : ℕ) : ZMod p) = -(j : ZMod p) := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
      rw [h1, h2, hpj, inv_neg]; ring
    rw [Finset.sum_congr rfl hterm_z, ← Finset.mul_sum, sum_inv_sq_zmod_p hp h5, mul_zero]
  have h2S_pdiv : PDiv p 1 ((2 : ℚ) * S) := by
    rw [hN_eq]
    exact (PDiv.natCast_pow_dvd (k := 1) (by simpa using hN_dvd)).div_nat_coprime (hF_cop.mul_left hF_cop)
  have h2cop : Nat.Coprime 2 p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm
  have hSeq : S = ((2 : ℚ) * S) / (2 : ℕ) := by push_cast; ring
  rw [hSeq]
  exact h2S_pdiv.div_nat_coprime h2cop

-- Step 4: Main Jacobsthal Theorem for p ≥ 5!
theorem jacobsthal_theorem {p a b ea eb ec e0 : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hba : b ≤ a) (ha : p ^ ea ∣ a) (hb : p ^ eb ∣ b) (hc : p ^ ec ∣ a - b)
    (h0 : p ^ e0 ∣ Nat.choose a b) :
    ((p : ℤ) ^ (3 + ea + eb + ec + e0)) ∣
      ((Nat.choose (a * p) (b * p) : ℤ) - (Nat.choose a b : ℤ)) := by
  by_cases hb0 : b = 0
  · subst hb0; simp
  by_cases hba_eq : b = a
  · subst hba_eq; simp
  set c := a - b
  have ha_eq : a = b + c := by omega
  have hb_pos : 0 < b := by omega
  have hc_pos : 0 < c := by omega
  set h := (p - 1) / 2
  have h2h : 2 * h = p - 1 := by
    have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega)); omega
  set f : ℕ → ℚ := fun u =>
    ∏ j ∈ Finset.Icc 1 h, (1 + ((u * (u + 1) : ℕ) : ℚ) / ((j * (p - j) : ℕ) : ℚ) * (p : ℚ) ^ 2)
  set Q : ℕ → ℚ := fun n => ∏ u ∈ Finset.range n, f u
  have hf_eq : ∀ u : ℕ,
      f u = ((∏ j ∈ Finset.Icc 1 (p - 1), (u * p + j) : ℕ) : ℚ) / ((p - 1).factorial : ℚ) := by
    intro u
    have hsplit : Finset.Icc 1 (p - 1) = Finset.Icc 1 h ∪ Finset.Icc (h + 1) (p - 1) := by
      ext x; simp [Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 h) (Finset.Icc (h + 1) (p - 1)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rw [Finset.mem_Icc] at hx1 hx2; omega
    have hnum : (∏ j ∈ Finset.Icc 1 (p - 1), (u * p + j)) =
        ∏ j ∈ Finset.Icc 1 h, ((u * p + j) * (u * p + (p - j))) := by
      rw [hsplit, Finset.prod_union hdisj, Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_bij (fun j _ => p - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro x hx y hy hxy; rw [Finset.mem_Icc] at hx hy; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨p - j, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [show p - (p - j) = j by omega]
    have hden : (p - 1).factorial = ∏ j ∈ Finset.Icc 1 h, (j * (p - j)) := by
      have hfac : (p - 1).factorial = ∏ j ∈ Finset.Icc 1 (p - 1), j := by
        clear hnum
        set m := p - 1
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Nat.factorial_succ, ihm,
            show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
              ext x; simp [Finset.mem_Icc]; omega,
            Finset.prod_insert (by simp)]
      rw [hfac, hsplit, Finset.prod_union hdisj, Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_bij (fun j _ => p - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro x hx y hy hxy; rw [Finset.mem_Icc] at hx hy; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨p - j, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [show p - (p - j) = j by omega]
    rw [hnum, hden, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hjp0 : ((p - j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub : ((p - j : ℕ) : ℚ) = (p : ℚ) - (j : ℚ) := Nat.cast_sub (by omega)
    push_cast
    rw [hsub]
    have hjp0' : (p : ℚ) - (j : ℚ) ≠ 0 := by rwa [← hsub]
    field_simp [hj0, hjp0']
    ring
  have hQ_pos : ∀ n : ℕ, (0 : ℚ) < Q n := fun n => by
    refine Finset.prod_pos fun u _ => Finset.prod_pos fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have : (0 : ℚ) ≤ ((u * (u + 1) : ℕ) : ℚ) / ((j * (p - j) : ℕ) : ℚ) * (p : ℚ) ^ 2 := by positivity
    linarith
  -- Relate choose (a*p) (b*p) to choose a b via Q(b+c) / (Q(b) * Q(c))!
  have hchoose_eq : (Nat.choose (a * p) (b * p) : ℚ) * (Q b * Q c) = (Nat.choose a b : ℚ) * Q a := by
    have hnat_ap : Nat.choose (a * p) (b * p) * (b * p).factorial * (c * p).factorial = (a * p).factorial := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.mul_le_mul_right p hba)
      rw [show a * p - b * p = c * p by rw [← Nat.sub_mul]] at h1
      exact h1
    have hnat_a : Nat.choose a b * b.factorial * c.factorial = a.factorial := by
      exact Nat.choose_mul_factorial_mul_factorial hba
    have hsplit_a := factorial_split_nat p (by omega) a 0
    have hsplit_b := factorial_split_nat p (by omega) b 0
    have hsplit_c := factorial_split_nat p (by omega) c 0
    simp only [add_zero, Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.prod_empty, mul_one] at hsplit_a hsplit_b hsplit_c
    have hQ_cast : ∀ n : ℕ,
        Q n * ((p - 1).factorial : ℚ) ^ n =
        ((∏ u ∈ Finset.range n, ∏ j ∈ Finset.Icc 1 (p - 1), (u * p + j) : ℕ) : ℚ) := by
      intro n
      simp only [Q, hf_eq, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, Nat.cast_prod]
      have hF0 : ((p - 1).factorial : ℚ) ^ n ≠ 0 := pow_ne_zero n (by exact_mod_cast Nat.factorial_ne_zero _)
      field_simp [hF0]
    have hF0 : ((p - 1).factorial : ℚ) ^ a ≠ 0 := pow_ne_zero a (by exact_mod_cast Nat.factorial_ne_zero _)
    have hp0 : (p : ℚ) ^ a ≠ 0 := pow_ne_zero a (by exact_mod_cast hp.ne_zero)
    have hbf0 : (b.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero b
    have hcf0 : (c.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero c
    have hmul_ne : (p : ℚ) ^ a * (b.factorial : ℚ) * (c.factorial : ℚ) * ((p - 1).factorial : ℚ) ^ a ≠ 0 := by
      positivity
    apply mul_left_cancel₀ hmul_ne
    have hpow_p : (p : ℚ) ^ b * (p : ℚ) ^ c = (p : ℚ) ^ a := by rw [← pow_add, ← ha_eq]
    have hpow_F : ((p - 1).factorial : ℚ) ^ b * ((p - 1).factorial : ℚ) ^ c = ((p - 1).factorial : ℚ) ^ a := by
      rw [← pow_add, ← ha_eq]
    have hqa : ((a * p).factorial : ℚ) = (p : ℚ) ^ a * (a.factorial : ℚ) * (Q a * ((p - 1).factorial : ℚ) ^ a) := by
      rw [hsplit_a, hQ_cast a]; push_cast; rfl
    have hqb : ((b * p).factorial : ℚ) = (p : ℚ) ^ b * (b.factorial : ℚ) * (Q b * ((p - 1).factorial : ℚ) ^ b) := by
      rw [hsplit_b, hQ_cast b]; push_cast; rfl
    have hqc : ((c * p).factorial : ℚ) = (p : ℚ) ^ c * (c.factorial : ℚ) * (Q c * ((p - 1).factorial : ℚ) ^ c) := by
      rw [hsplit_c, hQ_cast c]; push_cast; rfl
    have hnat_ap_q : (Nat.choose (a * p) (b * p) : ℚ) * ((b * p).factorial : ℚ) * ((c * p).factorial : ℚ) =
        ((a * p).factorial : ℚ) := by exact_mod_cast hnat_ap
    have hnat_a_q : (Nat.choose a b : ℚ) * (b.factorial : ℚ) * (c.factorial : ℚ) = (a.factorial : ℚ) := by
      exact_mod_cast hnat_a
    calc (p : ℚ) ^ a * (b.factorial : ℚ) * (c.factorial : ℚ) * ((p - 1).factorial : ℚ) ^ a *
            ((Nat.choose (a * p) (b * p) : ℚ) * (Q b * Q c))
        = (Nat.choose (a * p) (b * p) : ℚ) *
            ((p : ℚ) ^ b * (b.factorial : ℚ) * (Q b * ((p - 1).factorial : ℚ) ^ b)) *
            ((p : ℚ) ^ c * (c.factorial : ℚ) * (Q c * ((p - 1).factorial : ℚ) ^ c)) := by
            rw [← hpow_p, ← hpow_F]; ring
      _ = (Nat.choose (a * p) (b * p) : ℚ) * ((b * p).factorial : ℚ) * ((c * p).factorial : ℚ) := by
            rw [← hqb, ← hqc]
      _ = ((a * p).factorial : ℚ) := hnat_ap_q
      _ = (p : ℚ) ^ a * (a.factorial : ℚ) * (Q a * ((p - 1).factorial : ℚ) ^ a) := hqa
      _ = (p : ℚ) ^ a * ((Nat.choose a b : ℚ) * (b.factorial : ℚ) * (c.factorial : ℚ)) *
            (Q a * ((p - 1).factorial : ℚ) ^ a) := by rw [← hnat_a_q]
      _ = (p : ℚ) ^ a * (b.factorial : ℚ) * (c.factorial : ℚ) * ((p - 1).factorial : ℚ) ^ a *
            ((Nat.choose a b : ℚ) * Q a) := by ring
  -- Now prove PDiv p K (Q a / (Q b * Q c) - 1) where K = 3 + ea + eb + ec!
  set K := 3 + ea + eb + ec
  have hf_pdiv : ∀ (u : ℕ) (j : ℕ), j ∈ Finset.Icc 1 h →
      PDiv p 2 (((u * (u + 1) : ℕ) : ℚ) / ((j * (p - j) : ℕ) : ℚ) * (p : ℚ) ^ 2) := by
    intro u j hj
    rw [Finset.mem_Icc] at hj
    have hcop_j : Nat.Coprime j p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
    have hcop_pj : Nat.Coprime (p - j) p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
    have h1 : PDiv p 2 (((u * (u + 1) : ℕ) : ℚ) * (p : ℚ) ^ 2) := by
      exact ⟨((u * (u + 1) : ℕ) : ℤ), 1, Nat.coprime_one_left p, by push_cast; ring⟩
    have hrew : ((u * (u + 1) : ℕ) : ℚ) / ((j * (p - j) : ℕ) : ℚ) * (p : ℚ) ^ 2 =
        (((u * (u + 1) : ℕ) : ℚ) * (p : ℚ) ^ 2) / ((j * (p - j) : ℕ) : ℚ) := by ring
    rw [hrew]
    exact h1.div_nat_coprime (hcop_j.mul_left hcop_pj)
  have hQ_log : ∀ n : ℕ,
      PDiv p 2 (Q n - 1) ∧
      PDiv p K (logM K (Q n - 1) -
        ∑ m ∈ Finset.Icc 1 K,
          ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) *
          (∑ j ∈ Finset.Icc 1 h, (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ) ^ m) *
          (p : ℚ) ^ (2 * m) * Sm m n) := by
    intro n
    have hinner : ∀ u : ℕ,
        PDiv p 2 (f u - 1) ∧
        PDiv p K (logM K (f u - 1) -
          ∑ j ∈ Finset.Icc 1 h,
            logM K (((u * (u + 1) : ℕ) : ℚ) / ((j * (p - j) : ℕ) : ℚ) * (p : ℚ) ^ 2)) :=
      fun u => logM_prod (M := K) hp (Finset.Icc 1 h) _ (hf_pdiv u)
    have houter := logM_prod (M := K) hp (Finset.range n) (fun u => f u - 1) (fun u _ => (hinner u).1)
    have hprod_eq : (∏ u ∈ Finset.range n, (1 + (f u - 1))) = Q n := by
      simp [Q]
    rw [hprod_eq] at houter
    refine ⟨houter.1, ?_⟩
    have hsum_eq : ∑ u ∈ Finset.range n, ∑ j ∈ Finset.Icc 1 h,
          logM K (((u * (u + 1) : ℕ) : ℚ) / ((j * (p - j) : ℕ) : ℚ) * (p : ℚ) ^ 2) =
        ∑ m ∈ Finset.Icc 1 K,
          ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) *
          (∑ j ∈ Finset.Icc 1 h, (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ) ^ m) *
          (p : ℚ) ^ (2 * m) * Sm m n := by
      simp only [logM, Sm]
      calc ∑ u ∈ Finset.range n, ∑ j ∈ Finset.Icc 1 h, ∑ m ∈ Finset.Icc 1 K,
              ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) *
              (((u * (u + 1) : ℕ) : ℚ) / ((j * (p - j) : ℕ) : ℚ) * (p : ℚ) ^ 2) ^ m
          = ∑ u ∈ Finset.range n, ∑ m ∈ Finset.Icc 1 K, ∑ j ∈ Finset.Icc 1 h,
              ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) *
              (((u * (u + 1) : ℕ) : ℚ) / ((j * (p - j) : ℕ) : ℚ) * (p : ℚ) ^ 2) ^ m := by
                refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = ∑ m ∈ Finset.Icc 1 K, ∑ u ∈ Finset.range n, ∑ j ∈ Finset.Icc 1 h,
              ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) *
              (((u * (u + 1) : ℕ) : ℚ) / ((j * (p - j) : ℕ) : ℚ) * (p : ℚ) ^ 2) ^ m := Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun m _ => ?_
              simp only [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun j _ => ?_
              rw [mul_pow, div_pow, ← pow_mul]
              ring
    have hcomb : logM K (Q n - 1) -
          ∑ m ∈ Finset.Icc 1 K,
            ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) *
            (∑ j ∈ Finset.Icc 1 h, (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ) ^ m) *
            (p : ℚ) ^ (2 * m) * Sm m n =
        (logM K (Q n - 1) - ∑ u ∈ Finset.range n, logM K (f u - 1)) +
        ∑ u ∈ Finset.range n, (logM K (f u - 1) -
          ∑ j ∈ Finset.Icc 1 h,
            logM K (((u * (u + 1) : ℕ) : ℚ) / ((j * (p - j) : ℕ) : ℚ) * (p : ℚ) ^ 2)) := by
      rw [Finset.sum_sub_distrib, hsum_eq]; ring
    rw [hcomb]
    exact houter.2.add hp (PDiv.sum hp _ _ fun u _ => (hinner u).2)
  set q : ℚ := Q a / (Q b * Q c) - 1
  have hQbc_ne : Q b * Q c ≠ 0 := mul_ne_zero (hQ_pos b).ne' (hQ_pos c).ne'
  have hq2 : PDiv p 2 q := by
    have hQa2 := (hQ_log a).1
    have hQb2 := (hQ_log b).1
    have hQc2 := (hQ_log c).1
    have hbc_sub : PDiv p 2 (Q b * Q c - 1) := by
      have : Q b * Q c - 1 = (Q b - 1) + (Q c - 1) + (Q b - 1) * (Q c - 1) := by ring
      rw [this]
      exact (hQb2.add hp hQc2).add hp ((hQb2.mul hQc2).mono (by decide))
    have hnum : PDiv p 2 (Q a - Q b * Q c) := by
      have : Q a - Q b * Q c = (Q a - 1) - (Q b * Q c - 1) := by ring
      rw [this]; exact hQa2.sub hp hbc_sub
    -- Q b * Q c has numerator coprime to p since Q b * Q c ≡ 1 mod p^2!
    rcases hbc_sub with ⟨a_bc, b_bc, hcop_bc, heq_bc⟩
    have hbc_val : Q b * Q c = ((b_bc : ℤ) + a_bc * (p : ℤ) ^ 2 : ℤ) / (b_bc : ℚ) := by
      have hb0 : (b_bc : ℚ) ≠ 0 := by
        intro h0; have : b_bc = 0 := by exact_mod_cast h0
        subst this; exact hp.ne_one (by simpa using hcop_bc)
      have h1 : Q b * Q c = 1 + (a_bc : ℚ) * (p : ℚ) ^ 2 / (b_bc : ℚ) := by linarith
      rw [h1]; push_cast; field_simp [hb0]
    set num_bc : ℤ := (b_bc : ℤ) + a_bc * (p : ℤ) ^ 2
    have hnum_pos : 0 < num_bc := by
      have hbc_pos : (0 : ℚ) < Q b * Q c := mul_pos (hQ_pos b) (hQ_pos c)
      have hb_pos' : (0 : ℚ) < (b_bc : ℚ) := by
        have : b_bc ≠ 0 := by intro h0; subst h0; exact hp.ne_one (by simpa using hcop_bc)
        positivity
      have : (0 : ℚ) < (num_bc : ℚ) := by
        have h1 : (num_bc : ℚ) = (Q b * Q c) * (b_bc : ℚ) := by
          rw [hbc_val]; field_simp [hb_pos'.ne']
        rw [h1]; exact mul_pos hbc_pos hb_pos'
      exact_mod_cast this
    have hnum_cop : Nat.Coprime num_bc.toNat p := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hd
      have hd_z : (p : ℤ) ∣ num_bc := by
        have h1 : (num_bc.toNat : ℤ) = num_bc := Int.toNat_of_nonneg hnum_pos.le
        rw [← h1]; exact_mod_cast hd
      have hd_b : (p : ℤ) ∣ (b_bc : ℤ) := by
        have h1 : (b_bc : ℤ) = num_bc - a_bc * (p : ℤ) ^ 2 := by simp [num_bc]
        rw [h1]
        exact dvd_sub hd_z (dvd_mul_of_dvd_right (dvd_pow_self _ two_ne_zero) _)
      have hd_bn : p ∣ b_bc := by exact_mod_cast hd_b
      exact hp.ne_one (Nat.dvd_one.mp (hcop_bc.gcd_eq_one ▸ Nat.dvd_gcd hd_bn dvd_rfl))
    have hq_rew : q = (Q a - Q b * Q c) * (b_bc : ℚ) / (num_bc.toNat : ℚ) := by
      have h1 : (num_bc.toNat : ℚ) = (num_bc : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hnum_pos.le
      rw [h1]
      have hnum_ne : (num_bc : ℚ) ≠ 0 := by exact_mod_cast hnum_pos.ne'
      have hb_ne : (b_bc : ℚ) ≠ 0 := by
        intro h0; have : b_bc = 0 := by exact_mod_cast h0
        subst this; exact hp.ne_one (by simpa using hcop_bc)
      simp only [q]
      rw [hbc_val]
      field_simp [hnum_ne, hb_ne]
    rw [hq_rew]
    exact (hnum.mul (PDiv.natCast p b_bc)).div_nat_coprime hnum_cop
  have hlog_q : PDiv p K (logM K q) := by
    have hQa_eq : Q a - 1 = q + (Q b * Q c - 1) + q * (Q b * Q c - 1) := by
      have h1 : Q a = (1 + q) * (Q b * Q c) := by
        simp only [q]
        field_simp [(hQ_pos b).ne', (hQ_pos c).ne']
        ring
      linarith
    have hQbc_eq : Q b * Q c - 1 = (Q b - 1) + (Q c - 1) + (Q b - 1) * (Q c - 1) := by ring
    have hbc2 : PDiv p 2 (Q b * Q c - 1) := by
      rw [hQbc_eq]
      exact ((hQ_log b).1.add hp (hQ_log c).1).add hp (((hQ_log b).1.mul (hQ_log c).1).mono (by decide))
    have hadd1 := logM_mul (M := K) hp hq2 hbc2
    rw [← hQa_eq] at hadd1
    have hadd2 := logM_mul (M := K) hp (hQ_log b).1 (hQ_log c).1
    rw [← hQbc_eq] at hadd2
    have hlog_diff : PDiv p K (logM K (Q a - 1) - logM K (Q b - 1) - logM K (Q c - 1)) := by
      set L := fun n => ∑ m ∈ Finset.Icc 1 K,
        ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) *
        (∑ j ∈ Finset.Icc 1 h, (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ) ^ m) *
        (p : ℚ) ^ (2 * m) * Sm m n
      have hL_diff : PDiv p K (L a - L b - L c) := by
        simp only [L, ← Finset.sum_sub_distrib, ← mul_sub]
        refine PDiv.sum hp _ _ fun m hm => ?_
        rw [Finset.mem_Icc] at hm
        obtain ⟨z, hz⟩ := Sm_diff_dvd m b c
        rw [ha_eq]
        have hF0 : ((2 * m + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
        have hSm_eq : Sm m (b + c) - Sm m b - Sm m c =
            ((b : ℚ) * (c : ℚ) * ((b + c : ℕ) : ℚ) * (z : ℚ)) / ((2 * m + 1).factorial : ℚ) := by
          rw [← hz]; field_simp [hF0]
        rw [hSm_eq]
        have hbc_abc : PDiv p (ea + eb + ec) ((b : ℚ) * (c : ℚ) * ((b + c : ℕ) : ℚ) * (z : ℚ)) := by
          have ha' : PDiv p ea ((b + c : ℕ) : ℚ) := PDiv.natCast_pow_dvd (by rwa [← ha_eq])
          have hb' : PDiv p eb (b : ℚ) := PDiv.natCast_pow_dvd hb
          have hc' : PDiv p ec (c : ℚ) := PDiv.natCast_pow_dvd hc
          have hz' : PDiv p 0 (z : ℚ) := PDiv.intCast p z
          have h1 := ((hb'.mul hc').mul ha').mul hz'
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1
        have hJ : PDiv p 0 (∑ j ∈ Finset.Icc 1 h, (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ) ^ m) := by
          refine PDiv.sum hp _ _ fun j hj => ?_
          rw [Finset.mem_Icc] at hj
          have hcop_j : Nat.Coprime j p :=
            (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
          have hcop_pj : Nat.Coprime (p - j) p :=
            (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
          have hcop_m : Nat.Coprime ((j * (p - j)) ^ m) p := (hcop_j.mul_left hcop_pj).pow_left m
          simpa [Nat.cast_pow] using (PDiv.natCast p 1).div_nat_coprime hcop_m
        by_cases hm1 : m = 1
        · subst hm1
          have hJ1 : PDiv p 1 (∑ j ∈ Finset.Icc 1 h, (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ) ^ 1) := by
            simpa only [pow_one] using pdiv_sum_pair_inv hp h5
          have h6cop : Nat.Coprime 6 p := by
            rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
            intro hd
            rcases hp.dvd_mul.mp (show p ∣ 2 * 3 by simpa using hd) with h2 | h3
            · have := Nat.le_of_dvd (by decide) h2; omega
            · have := Nat.le_of_dvd (by decide) h3; omega
          have hp2 : PDiv p 2 ((p : ℚ) ^ (2 * 1)) := by
            exact ⟨1, 1, Nat.coprime_one_left p, by simp⟩
          have hrew : ((-1 : ℚ) ^ (1 - 1) / ((1 : ℕ) : ℚ)) *
                (∑ j ∈ Finset.Icc 1 h, (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ) ^ 1) * (p : ℚ) ^ (2 * 1) *
                ((b : ℚ) * (c : ℚ) * ((b + c : ℕ) : ℚ) * (z : ℚ) / ((2 * 1 + 1).factorial : ℚ)) =
              ((∑ j ∈ Finset.Icc 1 h, (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ) ^ 1) *
                (p : ℚ) ^ (2 * 1) * ((b : ℚ) * (c : ℚ) * ((b + c : ℕ) : ℚ) * (z : ℚ))) / (6 : ℕ) := by
            norm_num; ring
          rw [hrew]
          have hprod := (hJ1.mul hp2).mul hbc_abc
          have hk_eq : 1 + 2 + (ea + eb + ec) = K := by simp [K]; omega
          rw [hk_eq] at hprod
          exact hprod.div_nat_coprime h6cop
        · have hm2 : 2 ≤ m := by omega
          have hpm : PDiv p (2 * m) ((p : ℚ) ^ (2 * m)) :=
            ⟨1, 1, Nat.coprime_one_left p, by simp⟩
          have hsgn : PDiv p 0 ((-1 : ℚ) ^ (m - 1)) :=
            ⟨(-1 : ℤ) ^ (m - 1), 1, Nat.coprime_one_left p, by push_cast; ring⟩
          have hnum_all : PDiv p (2 * m + (ea + eb + ec))
              ((-1 : ℚ) ^ (m - 1) *
                (∑ j ∈ Finset.Icc 1 h, (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ) ^ m) *
                (p : ℚ) ^ (2 * m) * ((b : ℚ) * (c : ℚ) * ((b + c : ℕ) : ℚ) * (z : ℚ))) := by
            have h1 := ((hsgn.mul hJ).mul hpm).mul hbc_abc
            simpa using h1
          have hrew : ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) *
                (∑ j ∈ Finset.Icc 1 h, (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ) ^ m) * (p : ℚ) ^ (2 * m) *
                ((b : ℚ) * (c : ℚ) * ((b + c : ℕ) : ℚ) * (z : ℚ) / ((2 * m + 1).factorial : ℚ)) =
              ((-1 : ℚ) ^ (m - 1) *
                (∑ j ∈ Finset.Icc 1 h, (1 : ℚ) / ((j * (p - j) : ℕ) : ℚ) ^ m) *
                (p : ℚ) ^ (2 * m) * ((b : ℚ) * (c : ℚ) * ((b + c : ℕ) : ℚ) * (z : ℚ))) /
              ((m * (2 * m + 1).factorial : ℕ) : ℚ) := by
            push_cast; ring
          rw [hrew]
          have : Fact p.Prime := ⟨hp⟩
          have hv_m := four_mul_padicValNat_le hp h5 (by omega : 0 < m)
          have hv_f := four_mul_padicValNat_factorial_le hp h5 (2 * m + 1)
          have hv_f4 : 4 * padicValNat p (2 * m + 1).factorial ≤ 2 * m + 1 := by
            have : 4 ≤ p - 1 := by omega
            nlinarith
          have hv_prod : padicValNat p (m * (2 * m + 1).factorial) =
              padicValNat p m + padicValNat p (2 * m + 1).factorial :=
            padicValNat.mul (by omega) (Nat.factorial_ne_zero _)
          have hv_bound : padicValNat p (m * (2 * m + 1).factorial) + 3 ≤ 2 * m := by omega
          have hdiv := hnum_all.div_nat (d := m * (2 * m + 1).factorial) hp
            (Nat.mul_pos (by omega) (Nat.factorial_pos _)) (by omega)
          have hmono_le : K ≤ 2 * m + (ea + eb + ec) - padicValNat p (m * (2 * m + 1).factorial) := by
            simp only [K]; omega
          exact hdiv.mono hmono_le
      have hrew : logM K (Q a - 1) - logM K (Q b - 1) - logM K (Q c - 1) =
          (logM K (Q a - 1) - L a) - (logM K (Q b - 1) - L b) - (logM K (Q c - 1) - L c) +
          (L a - L b - L c) := by ring
      rw [hrew]
      exact (((hQ_log a).2.sub hp (hQ_log b).2).sub hp (hQ_log c).2).add hp hL_diff
    have hrew : logM K q =
        (logM K (Q a - 1) - logM K (Q b - 1) - logM K (Q c - 1)) -
        (logM K (Q a - 1) - logM K q - logM K (Q b * Q c - 1)) -
        (logM K (Q b * Q c - 1) - logM K (Q b - 1) - logM K (Q c - 1)) := by ring
    rw [hrew]
    exact (hlog_diff.sub hp hadd1).sub hp hadd2
  have hqK : PDiv p K q := PDiv_of_logM hp hq2 hlog_q
  have hdiff_eq : (((Nat.choose (a * p) (b * p) : ℤ) - (Nat.choose a b : ℤ) : ℤ) : ℚ) =
      (Nat.choose a b : ℚ) * q := by
    have h1 : (Nat.choose (a * p) (b * p) : ℚ) = (Nat.choose a b : ℚ) * (Q a / (Q b * Q c)) := by
      calc (Nat.choose (a * p) (b * p) : ℚ)
          = (Nat.choose (a * p) (b * p) : ℚ) * (Q b * Q c) / (Q b * Q c) :=
            (mul_div_cancel_right₀ _ hQbc_ne).symm
        _ = (Nat.choose a b : ℚ) * Q a / (Q b * Q c) := by rw [hchoose_eq]
        _ = (Nat.choose a b : ℚ) * (Q a / (Q b * Q c)) := by ring
    push_cast
    rw [h1]
    simp only [q]; ring
  have hdiff_pdiv : PDiv p (3 + ea + eb + ec + e0)
      (((Nat.choose (a * p) (b * p) : ℤ) - (Nat.choose a b : ℤ) : ℤ) : ℚ) := by
    rw [hdiff_eq]
    have h0' : PDiv p e0 (Nat.choose a b : ℚ) := PDiv.natCast_pow_dvd h0
    have hprod := h0'.mul hqK
    simpa [K, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hprod
  exact PDiv.int_dvd_of_pdiv hp hdiff_pdiv

end OMA_A364299_Jacobsthal

end

/-! ## Module `Divisibility` -/

section

/-!
Module M2: elementary divisibility facts over `ℕ` and a capped `p`-adic valuation.

`capVal p R n` is the largest `e ≤ R` with `p ^ e ∣ n`.  In particular `capVal p R 0 = R`,
so zero is treated as divisible to the full precision under consideration.
-/

namespace SignedTables

open Finset

/-- The `p`-adic valuation of `n`, capped at `R`. -/
def capVal (p R n : ℕ) : ℕ := Nat.findGreatest (fun e => p ^ e ∣ n) R

theorem capVal_le (p R n : ℕ) : capVal p R n ≤ R := Nat.findGreatest_le R

theorem pow_capVal_dvd (p R n : ℕ) : p ^ capVal p R n ∣ n :=
  Nat.findGreatest_spec (P := fun e => p ^ e ∣ n) (m := 0) (Nat.zero_le R) (by simp)

theorem le_capVal {p R n e : ℕ} (he : e ≤ R) (h : p ^ e ∣ n) : e ≤ capVal p R n :=
  Nat.le_findGreatest (P := fun e => p ^ e ∣ n) he h

theorem capVal_zero (p R : ℕ) : capVal p R 0 = R :=
  le_antisymm (capVal_le p R 0) (le_capVal le_rfl (dvd_zero _))

theorem not_pow_succ_capVal_dvd {p R n : ℕ} (h : capVal p R n < R) :
    ¬ p ^ (capVal p R n + 1) ∣ n :=
  Nat.findGreatest_is_greatest (P := fun e => p ^ e ∣ n) (Nat.lt_succ_self _) h

theorem exists_not_dvd_of_not_dvd_sum {ι : Type*} {s : Finset ι} {f : ι → ℕ} {k : ℕ}
    (h : ¬ k ∣ ∑ i ∈ s, f i) : ∃ i ∈ s, ¬ k ∣ f i := by
  by_contra hc
  push Not at hc
  exact h (Finset.dvd_sum hc)

theorem not_dvd_of_dvd_add {k x y : ℕ} (h : k ∣ x + y) (hx : ¬ k ∣ x) : ¬ k ∣ y :=
  fun hy => hx ((Nat.dvd_add_left hy).mp h)

/-- If `p ^ R` divides `a * b` and `a` has valuation at most `e`, then `p ^ (R - e)`
divides `b`. -/
theorem pow_sub_dvd_of_dvd_mul {p R e a b : ℕ} (hp : p.Prime) (ha : ¬ p ^ (e + 1) ∣ a)
    (h : p ^ R ∣ a * b) : p ^ (R - e) ∣ b := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha (dvd_zero _)
  obtain ⟨k, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd ha0 p hp.ne_one
  have hke : k ≤ e := by
    by_contra hc
    exact ha (dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) u)
  rcases Nat.lt_or_ge R k with hRk | hkR
  · rw [show R - e = 0 by omega, pow_zero]
    exact one_dvd _
  have h1 : p ^ k * p ^ (R - k) ∣ p ^ k * (u * b) := by
    rw [← pow_add, show k + (R - k) = R by omega, ← mul_assoc]
    exact h
  have h2 : p ^ (R - k) ∣ u * b := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos k) h1
  have h3 : p ^ (R - k) ∣ b := hp.prime.pow_dvd_of_dvd_mul_left _ hu h2
  exact (pow_dvd_pow p (by omega)).trans h3

end SignedTables

end

/-! ## Module `Tables` -/

section

/-!
Module M3: finite contingency tables with equal row and column margins, the row and column
multinomial factorisations, the deficient-entry valuation, the ordered binomial splitting of a
multinomial coefficient, the two-category merge and the marked-multinomial divisibility.
-/

namespace SignedTables

open Finset
open scoped Nat

variable {d : ℕ}

/-- A `d × d` table of nonnegative integers. -/
abbrev Table (d : ℕ) := Fin d → Fin d → ℕ

/-- All tables whose `i`-th row and `i`-th column both sum to `K i`. -/
def tables (K : Fin d → ℕ) : Finset (Table d) :=
  (Fintype.piFinset fun i => Finset.piAntidiag univ (K i)).filter fun c => ∀ j, ∑ i, c i j = K j

theorem mem_tables {K : Fin d → ℕ} {c : Table d} :
    c ∈ tables K ↔ (∀ i, ∑ j, c i j = K i) ∧ ∀ j, ∑ i, c i j = K j := by
  simp [tables, Finset.mem_piAntidiag]

/-- The transposed table. -/
def tr (c : Table d) : Table d := fun k l => c l k

theorem mem_tables_tr {K : Fin d → ℕ} {c : Table d} : tr c ∈ tables K ↔ c ∈ tables K := by
  rw [mem_tables, mem_tables]
  exact and_comm

/-- The product of the row multinomial coefficients. -/
def rowMult (c : Table d) : ℕ := ∏ i, Nat.multinomial univ (c i)

theorem rowMult_pos (c : Table d) : 0 < rowMult c :=
  Finset.prod_pos fun _ _ => Nat.multinomial_pos _ _

theorem prod_factorial_mul_rowMult {K : Fin d → ℕ} {c : Table d} (hc : ∀ i, ∑ j, c i j = K i) :
    (∏ i, ∏ j, (c i j)!) * rowMult c = ∏ i, (K i)! := by
  unfold rowMult
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [Nat.multinomial_spec, hc i]

/-- On tables with equal margins the row and column factorisations agree. -/
theorem rowMult_tr {K : Fin d → ℕ} {c : Table d} (hc : c ∈ tables K) :
    rowMult (tr c) = rowMult c := by
  rw [mem_tables] at hc
  have h1 := prod_factorial_mul_rowMult (c := c) hc.1
  have h2 := prod_factorial_mul_rowMult (c := tr c) hc.2
  have h3 : ∏ i, ∏ j, (tr c i j)! = ∏ i, ∏ j, (c i j)! := Finset.prod_comm
  rw [h3, ← h1] at h2
  exact Nat.eq_of_mul_eq_mul_left
    (Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Nat.factorial_pos _) h2

/-- The monomial in the matrix entries attached to a table (`0 ^ 0 = 1`). -/
def sgn (A : Matrix (Fin d) (Fin d) ℤ) (c : Table d) : ℤ := ∏ i, ∏ j, A i j ^ c i j

theorem sgn_tr (A : Matrix (Fin d) (Fin d) ℤ) (c : Table d) : sgn A.transpose (tr c) = sgn A c := by
  unfold sgn tr
  simp only [Matrix.transpose_apply]
  exact Finset.prod_comm

/-- The signed contingency-table sum. -/
def U (A : Matrix (Fin d) (Fin d) ℤ) (K : Fin d → ℕ) : ℤ :=
  ∑ c ∈ tables K, sgn A c * (rowMult c : ℤ)

/-- Every entry of the matrix is `-1`, `0` or `1`. -/
def SignEntries (A : Matrix (Fin d) (Fin d) ℤ) : Prop :=
  ∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1

theorem SignEntries.transpose {A : Matrix (Fin d) (Fin d) ℤ} (h : SignEntries A) :
    SignEntries A.transpose := fun i j => h j i

section Multinomial

variable {α : Type*} [DecidableEq α]

theorem multinomial_eq_choose_mul_erase {s : Finset α} (g : α → ℕ) {a : α} (ha : a ∈ s) :
    Nat.multinomial s g = (∑ i ∈ s, g i).choose (g a) * Nat.multinomial (s.erase a) g := by
  conv_lhs => rw [← Finset.insert_erase ha]
  rw [Nat.multinomial_insert (Finset.notMem_erase a s), Finset.add_sum_erase s g ha]

theorem mul_choose_eq_mul_choose_pred {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    k * n.choose k = n * (n - 1).choose (k - 1) := by
  have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
  rw [show n - 1 + 1 = n by omega, show k - 1 + 1 = k by omega] at h
  rw [h, mul_comm]

/-- An entry of low valuation in a line whose margin is divisible by `p ^ R` forces the
complementary power of `p` into the multinomial coefficient of the line. -/
theorem pow_dvd_multinomial_of_deficient {p R e : ℕ} (hp : p.Prime) {s : Finset α} (g : α → ℕ)
    {a : α} (ha : a ∈ s) (hR : p ^ R ∣ ∑ i ∈ s, g i) (he : ¬ p ^ (e + 1) ∣ g a) :
    p ^ (R - e) ∣ Nat.multinomial s g := by
  rw [multinomial_eq_choose_mul_erase g ha]
  refine dvd_mul_of_dvd_left (pow_sub_dvd_of_dvd_mul hp he ?_) _
  have h0 : 1 ≤ g a := by
    rcases Nat.eq_zero_or_pos (g a) with h | h
    · exact absurd (h ▸ dvd_zero _) he
    · exact h
  rw [mul_choose_eq_mul_choose_pred h0 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha)]
  exact dvd_mul_of_dvd_left hR _

/-- The marked multinomial identity, as a divisibility. -/
theorem sum_dvd_multinomial_mul {s : Finset α} (g : α → ℕ) {b : α} (hb : b ∈ s) :
    (∑ i ∈ s, g i) ∣ Nat.multinomial s g * g b := by
  rcases Nat.eq_zero_or_pos (g b) with h | h
  · rw [h, mul_zero]
    exact dvd_zero _
  rw [multinomial_eq_choose_mul_erase g hb, mul_right_comm, mul_comm _ (g b),
    mul_choose_eq_mul_choose_pred h (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hb),
    mul_assoc]
  exact dvd_mul_right _ _

/-- Ordered binomial splitting of a multinomial coefficient. -/
theorem multinomial_eq_prod_choose [LinearOrder α] (s : Finset α) (g : α → ℕ) :
    Nat.multinomial s g
      = ∏ j ∈ s, (g j + ∑ l ∈ s.filter (fun l => j < l), g l).choose (g j) := by
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    have h1 : (insert a s).filter (fun l => a < l) = s := by
      rw [Finset.filter_insert, if_neg (lt_irrefl a), Finset.filter_true_of_mem ha]
    have h2 : ∀ j ∈ s, (insert a s).filter (fun l => j < l) = s.filter (fun l => j < l) := by
      intro j hj
      rw [Finset.filter_insert, if_neg (not_lt.mpr (ha j hj).le)]
    rw [Nat.multinomial_insert has, Finset.prod_insert has, h1, ih]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [h2 j hj]

/-- The multinomial coefficient after the categories `j` and `j'` of `g` have been merged. -/
def rowD [Fintype α] (g : α → ℕ) (j j' : α) : ℕ :=
  Nat.multinomial (univ.erase j') (Function.update g j (g j + g j'))

theorem sum_merge [Fintype α] (g : α → ℕ) {j j' : α} (h : j ≠ j') :
    ∑ i ∈ univ.erase j', Function.update g j (g j + g j') i = ∑ i, g i := by
  have hj : j ∈ univ.erase j' := Finset.mem_erase.mpr ⟨h, mem_univ _⟩
  rw [Finset.sum_update_of_mem hj, Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase univ g (mem_univ j'), ← Finset.add_sum_erase _ g hj]
  ring

theorem multinomial_eq_rowD_mul [Fintype α] (g : α → ℕ) {j j' : α} (h : j ≠ j') :
    Nat.multinomial univ g = rowD g j j' * (g j + g j').choose (g j) := by
  have hj' : j' ∈ univ.erase j := Finset.mem_erase.mpr ⟨h.symm, mem_univ _⟩
  have hj : j ∈ univ.erase j' := Finset.mem_erase.mpr ⟨h, mem_univ _⟩
  set t : Finset α := (univ.erase j).erase j' with ht
  have ht' : (univ.erase j').erase j = t := Finset.erase_right_comm
  have hS : g j' + ∑ i ∈ t, g i = ∑ i ∈ univ.erase j, g i := Finset.add_sum_erase _ g hj'
  have hT : g j + ∑ i ∈ univ.erase j, g i = ∑ i, g i := Finset.add_sum_erase _ g (mem_univ j)
  have hL : Nat.multinomial univ g
      = (∑ i, g i).choose (g j) * ((∑ i ∈ univ.erase j, g i).choose (g j')
          * Nat.multinomial t g) := by
    rw [multinomial_eq_choose_mul_erase g (mem_univ j),
      multinomial_eq_choose_mul_erase g hj']
  have hR : rowD g j j' = (∑ i, g i).choose (g j + g j') * Nat.multinomial t g := by
    unfold rowD
    rw [multinomial_eq_choose_mul_erase _ hj, sum_merge g h, Function.update_self, ht']
    congr 1
    refine Nat.multinomial_congr fun x hx => Function.update_of_ne ?_ _ _
    rw [ht] at hx
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
  have hc : (∑ i, g i).choose (g j + g j') * (g j + g j').choose (g j)
      = (∑ i, g i).choose (g j) * (∑ i ∈ univ.erase j, g i).choose (g j') := by
    rw [Nat.choose_mul (Nat.le_add_right _ _)]
    congr 2 <;> omega
  rw [hL, hR, ← mul_assoc, ← hc]
  ring

/-- The merged line has the same margin, so the margin divides `rowD` times the merged entry. -/
theorem sum_dvd_rowD_mul [Fintype α] (g : α → ℕ) {j j' : α} (h : j ≠ j') :
    (∑ i, g i) ∣ rowD g j j' * (g j + g j') := by
  have hj : j ∈ univ.erase j' := Finset.mem_erase.mpr ⟨h, mem_univ _⟩
  have := sum_dvd_multinomial_mul (Function.update g j (g j + g j')) hj
  rwa [sum_merge g h, Function.update_self] at this

end Multinomial

end SignedTables

end

/-! ## Module `DivisibleSector` -/

section

/-!
Module M4: the divisible-table sector.  Tables with margins `p • K'` all of whose entries are
divisible by `p` agree with the tables with margins `K'` modulo `p ^ (3 * r)`.
-/

namespace SignedTables

open Finset

variable {d : ℕ}

/-- The sum of the entries of a line strictly after position `j`. -/
def tail (g : Fin d → ℕ) (j : Fin d) : ℕ := ∑ l ∈ univ.filter (fun l => j < l), g l

theorem rowMult_eq_prod_choose (c : Table d) :
    rowMult c = ∏ x : Fin d × Fin d, (c x.1 x.2 + tail (c x.1) x.2).choose (c x.1 x.2) := by
  rw [Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun i _ => multinomial_eq_prod_choose univ (c i)

theorem sum_split_at (g : Fin d → ℕ) (j : Fin d) :
    ∑ l, g l = (∑ l ∈ univ.filter (fun l => l < j), g l) + (g j + tail g j) := by
  have h : univ.filter (fun l : Fin d => ¬ l < j) = insert j (univ.filter (fun l => j < l)) := by
    ext l
    simp [le_iff_eq_or_lt, eq_comm]
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun l => l < j) g, h,
    Finset.sum_insert (by simp)]
  rfl

/-- A table entry of low valuation forces a power of `p` into the multinomial coefficient of
its column. -/
theorem pow_dvd_column {p R e : ℕ} (hp : p.Prime) {K : Fin d → ℕ} {c : Table d}
    (hc : c ∈ tables K) (hK : ∀ i, p ^ R ∣ K i) (i l : Fin d) (he : ¬ p ^ (e + 1) ∣ c i l) :
    p ^ (R - e) ∣ Nat.multinomial univ (tr c l) := by
  refine pow_dvd_multinomial_of_deficient hp (tr c l) (mem_univ i) ?_ he
  have : ∑ k, tr c l k = K l := (mem_tables.mp hc).2 l
  rw [this]
  exact hK l

/-- Three disjoint sets of columns supply the three deficits attached to an entry. -/
theorem pow_three_deficits_dvd_rowMult {p R : ℕ} (hp : p.Prime) {K : Fin d → ℕ} {c : Table d}
    (hc : c ∈ tables K) (hK : ∀ i, p ^ R ∣ K i) (i j : Fin d) :
    p ^ ((R - capVal p R (c i j + tail (c i) j)) + (R - capVal p R (c i j))
        + (R - capVal p R (tail (c i) j))) ∣ rowMult c := by
  set col : Fin d → ℕ := fun l => Nat.multinomial univ (tr c l) with hcol
  -- a column set supplies `p ^ (R - e)` as soon as it contains a witness when `e < R`
  have supply : ∀ (S : Finset (Fin d)) (e : ℕ), e ≤ R →
      (e < R → ∃ l ∈ S, ¬ p ^ (e + 1) ∣ c i l) → p ^ (R - e) ∣ ∏ l ∈ S, col l := by
    intro S e he h
    rcases Nat.lt_or_ge e R with h' | h'
    · obtain ⟨l, hl, hnd⟩ := h h'
      exact (pow_dvd_column hp hc hK i l hnd).trans (Finset.dvd_prod_of_mem col hl)
    · rw [show R - e = 0 by omega, pow_zero]
      exact one_dvd _
  have hbefore : p ^ (R - capVal p R (c i j + tail (c i) j))
      ∣ ∏ l ∈ univ.filter (fun l => l < j), col l := by
    refine supply _ _ (capVal_le _ _ _) fun h => ?_
    have hrow : ∑ l, c i l = K i := (mem_tables.mp hc).1 i
    rw [sum_split_at (c i) j] at hrow
    have htot : p ^ (capVal p R (c i j + tail (c i) j) + 1)
        ∣ (c i j + tail (c i) j) + ∑ l ∈ univ.filter (fun l => l < j), c i l := by
      rw [add_comm (c i j + tail (c i) j), hrow]
      exact (pow_dvd_pow p h).trans (hK i)
    exact exists_not_dvd_of_not_dvd_sum
      (not_dvd_of_dvd_add htot (not_pow_succ_capVal_dvd h))
  have hat : p ^ (R - capVal p R (c i j)) ∣ ∏ l ∈ ({j} : Finset (Fin d)), col l :=
    supply _ _ (capVal_le _ _ _) fun h =>
      ⟨j, Finset.mem_singleton_self j, not_pow_succ_capVal_dvd h⟩
  have hafter : p ^ (R - capVal p R (tail (c i) j))
      ∣ ∏ l ∈ univ.filter (fun l => j < l), col l :=
    supply _ _ (capVal_le _ _ _) fun h =>
      exists_not_dvd_of_not_dvd_sum (not_pow_succ_capVal_dvd h)
  rw [← rowMult_tr hc, pow_add, pow_add]
  have hdis1 : Disjoint (univ.filter (fun l : Fin d => l < j)) {j} := by simp
  have hdis2 : Disjoint (univ.filter (fun l : Fin d => l < j) ∪ {j})
      (univ.filter (fun l => j < l)) := by
    rw [Finset.disjoint_left]
    intro l hl hl'
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hl hl'
    rcases hl with h | h
    · exact lt_asymm h hl'
    · exact (ne_of_gt hl') h
  refine (mul_dvd_mul (mul_dvd_mul hbefore hat) hafter).trans ?_
  rw [← Finset.prod_union hdis1, ← Finset.prod_union hdis2]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)

theorem padicValNat_prod {ι : Type*} {p : ℕ} [Fact p.Prime] (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) : padicValNat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      padicValNat.mul (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Multiplying every entry by `p`. -/
def scale (p : ℕ) (c : Table d) : Table d := fun i j => p * c i j

theorem scale_mem_tables {p : ℕ} (hp : 0 < p) {K : Fin d → ℕ} {c : Table d} :
    scale p c ∈ tables (fun i => p * K i) ↔ c ∈ tables K := by
  simp only [mem_tables, scale, ← Finset.mul_sum, mul_right_inj' hp.ne']

theorem filter_dvd_eq_image_scale {p : ℕ} (hp : 0 < p) (K : Fin d → ℕ) :
    (tables (fun i => p * K i)).filter (fun c => ∀ i j, p ∣ c i j)
      = (tables K).image (scale p) := by
  ext c
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hc, hd⟩
    have e : scale p (fun i j => c i j / p) = c := by
      funext i j
      exact Nat.mul_div_cancel' (hd i j)
    exact ⟨_, (scale_mem_tables hp).mp (e.symm ▸ hc), e⟩
  · rintro ⟨c', hc', rfl⟩
    exact ⟨(scale_mem_tables hp).mpr hc', fun i j => dvd_mul_right _ _⟩

theorem scale_injective {p : ℕ} (hp : 0 < p) : Function.Injective (scale (d := d) p) := by
  intro a b h
  funext i j
  exact Nat.eq_of_mul_eq_mul_left hp (congrFun (congrFun h i) j)

theorem sgn_scale {A : Matrix (Fin d) (Fin d) ℤ} (hA : SignEntries A) {p : ℕ} (hp : p.Prime)
    (h5 : 5 ≤ p) (c : Table d) : sgn A (scale p c) = sgn A c := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  have h : A i j ^ p = A i j := by
    rcases hA i j with h | h | h <;> rw [h]
    · exact hodd.neg_one_pow
    · exact zero_pow hp.ne_zero
    · exact one_pow _
  rw [scale, pow_mul, h]

/-- Relative congruence for the row factorisation of one coarse table. -/
theorem rowMult_scale_sub_dvd {p r : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (_hr : 1 ≤ r)
    {K : Fin d → ℕ} {c : Table d} (hc : c ∈ tables K) (hK : ∀ i, p ^ (r - 1) ∣ K i) :
    (p : ℤ) ^ (3 * r) ∣ (rowMult (scale p c) : ℤ) - (rowMult c : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  set N : Fin d × Fin d → ℕ := fun x => c x.1 x.2 + tail (c x.1) x.2 with hN
  set q : Fin d × Fin d → ℕ := fun x => c x.1 x.2 with hq
  set y : Fin d × Fin d → ℕ := fun x => (N x).choose (q x) with hy
  set x : Fin d × Fin d → ℕ := fun z => (p * N z).choose (p * q z) with hx
  set v : Fin d × Fin d → ℕ := fun z => padicValNat p (y z) with hv
  set δ : Fin d × Fin d → ℕ := fun z => 3 + capVal p (r - 1) (N z) + capVal p (r - 1) (q z)
    + capVal p (r - 1) (N z - q z) with hδ
  have hqN : ∀ z, q z ≤ N z := fun z => Nat.le_add_right _ _
  have hNq : ∀ z, N z - q z = tail (c z.1) z.2 := fun z => Nat.add_sub_cancel_left _ _
  have hy0 : ∀ z, y z ≠ 0 := fun z => (Nat.choose_pos (hqN z)).ne'
  have e1 : rowMult c = ∏ z, y z := rowMult_eq_prod_choose c
  have e2 : rowMult (scale p c) = ∏ z, x z := by
    rw [rowMult_eq_prod_choose]
    refine Finset.prod_congr rfl fun z _ => ?_
    have : tail (scale p c z.1) z.2 = p * tail (c z.1) z.2 := by
      simp only [tail, scale, Finset.mul_sum]
    rw [this]
    simp only [hx, hN, hq, scale, mul_add]
  rw [e1, e2, Nat.cast_prod, Nat.cast_prod]
  refine prod_sub_prod_dvd univ (p : ℤ) (fun z => (x z : ℤ)) (fun z => (y z : ℤ)) v δ (3 * r)
    ?_ ?_ ?_
  · intro z _
    exact_mod_cast (pow_padicValNat_dvd : p ^ padicValNat p (y z) ∣ y z)
  · intro z _
    have h := OMA_A364299_Jacobsthal.jacobsthal_theorem (a := N z) (b := q z)
      (ea := capVal p (r - 1) (N z)) (eb := capVal p (r - 1) (q z))
      (ec := capVal p (r - 1) (N z - q z)) (e0 := v z) hp h5 (hqN z)
      (pow_capVal_dvd _ _ _) (pow_capVal_dvd _ _ _) (pow_capVal_dvd _ _ _) pow_padicValNat_dvd
    rw [mul_comm (N z), mul_comm (q z)] at h
    rw [show v z + δ z = 3 + capVal p (r - 1) (N z) + capVal p (r - 1) (q z)
      + capVal p (r - 1) (N z - q z) + v z by simp only [hδ]; omega]
    exact h
  · intro z _
    have h := pow_three_deficits_dvd_rowMult hp hc hK z.1 z.2
    rw [padicValNat_dvd_iff_le (rowMult_pos c).ne', e1, padicValNat_prod univ y
      (fun i _ => hy0 i)] at h
    have ha := capVal_le p (r - 1) (N z)
    have hb := capVal_le p (r - 1) (q z)
    have ht := capVal_le p (r - 1) (tail (c z.1) z.2)
    change _ ≤ ∑ k, v k at h
    simp only [hδ, hNq]
    simp only [hN, hq] at h ha hb ⊢
    omega

/-- **The divisible-table sector.** -/
theorem divisible_sector {A : Matrix (Fin d) (Fin d) ℤ} (hA : SignEntries A) {p r : ℕ}
    (hp : p.Prime) (h5 : 5 ≤ p) (hr : 1 ≤ r) (K : Fin d → ℕ) (hK : ∀ i, p ^ (r - 1) ∣ K i) :
    (p : ℤ) ^ (3 * r) ∣
      (∑ c ∈ (tables (fun i => p * K i)).filter (fun c => ∀ i j, p ∣ c i j),
          sgn A c * (rowMult c : ℤ)) - U A K := by
  rw [filter_dvd_eq_image_scale hp.pos, Finset.sum_image (scale_injective hp.pos).injOn, U,
    ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun c hc => ?_
  rw [sgn_scale hA hp h5, ← mul_sub]
  exact dvd_mul_of_dvd_right (rowMult_scale_sub_dvd hp h5 hr hc hK) _

end SignedTables

end

/-! ## Module `ExceptionalRectangle` -/

section

/-!
Module M7a: the exceptional `2 × 2` rectangle.  A one-parameter family of tables that differ
only on a rectangle contributes a multiple of `p ^ (3 * r)`: the two active lines give
`p ^ (2 * r)`, the harmonic fibre sum gives `p ^ t` and an outside line gives `p ^ (r - t)`.

The row form factorises the weight by rows; the column form is obtained from it by transposing
the matrix and the tables.
-/

namespace SignedTables

open Finset

variable {d : ℕ}

/-- The four cells of the rectangle with rows `i, i'` and columns `j, j'`. -/
def rect (i i' j j' : Fin d) : Finset (Fin d × Fin d) := {i, i'} ×ˢ {j, j'}

theorem mem_rect {i i' j j' k l : Fin d} :
    (k, l) ∈ rect i i' j j' ↔ (k = i ∨ k = i') ∧ (l = j ∨ l = j') := by
  simp [rect]

/-- The parameter set of an exceptional fibre with residual margins `U, V, W`. -/
def fibreIdx (p U V W : ℕ) : Finset ℕ := (Ioc (W - V) (min U W)).filter (fun a => ¬ p ∣ a)

theorem mem_fibreIdx {p U V W a : ℕ} :
    a ∈ fibreIdx p U V W ↔ (W - V < a ∧ a ≤ U ∧ a ≤ W) ∧ ¬ p ∣ a := by
  simp [fibreIdx]

theorem fibreIdx_bounds {p U V W a : ℕ} (hU : p ∣ U) (hW : p ∣ W) (h : a ∈ fibreIdx p U V W) :
    1 ≤ a ∧ a < U ∧ a < W ∧ W < V + a ∧ ¬ p ∣ a := by
  rw [mem_fibreIdx] at h
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  have hU' : a ≠ U := fun e => h4 (e ▸ hU)
  have hW' : a ≠ W := fun e => h4 (e ▸ hW)
  exact ⟨by omega, by omega, by omega, by omega, h4⟩

theorem fibreIdx_swap {p U V W Z : ℕ} (h : U + V = W + Z) :
    fibreIdx p W Z U = fibreIdx p U V W := by
  unfold fibreIdx
  rw [show U - Z = W - V by omega, min_comm]

theorem sgn_eq_prod_cells (A : Matrix (Fin d) (Fin d) ℤ) (c : Table d) :
    sgn A c = ∏ x : Fin d × Fin d, A x.1 x.2 ^ c x.1 x.2 := by
  rw [Fintype.prod_prod_type]
  rfl

theorem sgn_eq_zero {A : Matrix (Fin d) (Fin d) ℤ} {c : Table d} {k l : Fin d}
    (h : A k l = 0) (hc : c k l ≠ 0) : sgn A c = 0 := by
  refine Finset.prod_eq_zero (mem_univ k) (Finset.prod_eq_zero (mem_univ l) ?_)
  rw [h, zero_pow hc]

theorem sign_pow_sub {x : ℤ} (hx : x = 1 ∨ x = -1) {n a : ℕ} (h : a ≤ n) :
    x ^ (n - a) = x ^ n * x ^ a := by
  have h2 : x * x = 1 := by rcases hx with rfl | rfl <;> norm_num
  calc x ^ (n - a) = x ^ (n - a) * (x * x) ^ a := by rw [h2, one_pow, mul_one]
    _ = x ^ (n - a + a + a) := by rw [mul_pow, pow_add, pow_add, mul_assoc]
    _ = x ^ n * x ^ a := by rw [Nat.sub_add_cancel h, pow_add]

/-- **Row form of the exceptional fibre.** -/
theorem rect_row_form {A : Matrix (Fin d) (Fin d) ℤ} (hA : SignEntries A) {p r t : ℕ}
    (hp : p.Prime) (h5 : 5 ≤ p) (ht : 1 ≤ t) (htr : t ≤ r) {K : Fin d → ℕ}
    (hK : ∀ i, p ^ r ∣ K i) {i i' j j' : Fin d} (hi : i ≠ i') (hj : j ≠ j') {U V W Z : ℕ}
    (hsum : U + V = W + Z) (hU : p ^ t ∣ U) (hV : p ^ t ∣ V) (hW : p ^ t ∣ W) (hZ : p ^ t ∣ Z)
    (o : Table d) (c : ℕ → Table d)
    (hmem : ∀ a ∈ fibreIdx p U V W, c a ∈ tables K)
    (h11 : ∀ a ∈ fibreIdx p U V W, c a i j = a)
    (h12 : ∀ a ∈ fibreIdx p U V W, c a i j' = U - a)
    (h21 : ∀ a ∈ fibreIdx p U V W, c a i' j = W - a)
    (h22 : ∀ a ∈ fibreIdx p U V W, c a i' j' = V + a - W)
    (hout : ∀ a ∈ fibreIdx p U V W, ∀ k l, (k, l) ∉ rect i i' j j' → c a k l = o k l)
    (hP : p ^ (r - t) ∣ ∏ k ∈ univ \ {i, i'}, Nat.multinomial univ (o k)) :
    (p : ℤ) ^ (3 * r) ∣ ∑ a ∈ fibreIdx p U V W, sgn A (c a) * (rowMult (c a) : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  rcases (fibreIdx p U V W).eq_empty_or_nonempty with he | ⟨a0, ha0⟩
  · rw [he, Finset.sum_empty]
    exact dvd_zero _
  have hpU : p ∣ U := (dvd_pow_self p (by omega : t ≠ 0)).trans hU
  have hpW : p ∣ W := (dvd_pow_self p (by omega : t ≠ 0)).trans hW
  have bnd := fun a (ha : a ∈ fibreIdx p U V W) => fibreIdx_bounds hpU hpW ha
  -- a vanishing corner entry kills every term, since all corner exponents are positive
  by_cases hz : A i j = 0 ∨ A i j' = 0 ∨ A i' j = 0 ∨ A i' j' = 0
  · rw [Finset.sum_eq_zero]
    · exact dvd_zero _
    intro a ha
    have hb := bnd a ha
    have : sgn A (c a) = 0 := by
      rcases hz with h | h | h | h
      · exact sgn_eq_zero h (by rw [h11 a ha]; omega)
      · exact sgn_eq_zero h (by rw [h12 a ha]; omega)
      · exact sgn_eq_zero h (by rw [h21 a ha]; omega)
      · exact sgn_eq_zero h (by rw [h22 a ha]; omega)
    rw [this, zero_mul]
  have hunit : ∀ k l, A k l ≠ 0 → A k l = 1 ∨ A k l = -1 := by
    intro k l h
    rcases hA k l with h' | h' | h'
    · exact Or.inr h'
    · exact absurd h' h
    · exact Or.inl h'
  simp only [not_or] at hz
  obtain ⟨z11, z12, z21, z22⟩ := hz
  have s11 := hunit _ _ z11
  have s12 := hunit _ _ z12
  have s21 := hunit _ _ z21
  have s22 := hunit _ _ z22
  set ε : ℤ := A i j * A i j' * A i' j * A i' j' with hεdef
  have hε : ε = 1 ∨ ε = -1 := by
    rcases s11 with h | h <;> rcases s12 with h' | h' <;> rcases s21 with h'' | h'' <;>
      rcases s22 with h''' | h''' <;> simp [hεdef, h, h', h'', h''']
  set κ : ℤ := A i j' ^ U * A i' j ^ W * (A i' j' ^ V * A i' j' ^ W) with hκ
  set σ : ℤ := ∏ x ∈ univ \ rect i i' j j', A x.1 x.2 ^ o x.1 x.2 with hσ
  have hsgn : ∀ a ∈ fibreIdx p U V W, sgn A (c a) = σ * κ * ε ^ a := by
    intro a ha
    have hb := bnd a ha
    have hrect : ∏ x ∈ rect i i' j j', A x.1 x.2 ^ c a x.1 x.2 = κ * ε ^ a := by
      unfold rect
      rw [Finset.prod_product, Finset.prod_pair hi, Finset.prod_pair hj, Finset.prod_pair hj]
      simp only
      rw [h11 a ha, h12 a ha, h21 a ha, h22 a ha,
        sign_pow_sub s12 (by omega : a ≤ U), sign_pow_sub s21 (by omega : a ≤ W),
        sign_pow_sub s22 (by omega : W ≤ V + a), pow_add, hκ, hεdef, mul_pow, mul_pow, mul_pow]
      ring
    have houter : ∏ x ∈ univ \ rect i i' j j', A x.1 x.2 ^ c a x.1 x.2 = σ :=
      Finset.prod_congr rfl fun x hx => by rw [hout a ha x.1 x.2 (Finset.mem_sdiff.mp hx).2]
    rw [sgn_eq_prod_cells, ← Finset.prod_sdiff (Finset.subset_univ (rect i i' j j')), hrect,
      houter]
    exact (mul_assoc _ _ _).symm
  -- row factorisation
  set D1 : ℕ := rowD (c a0 i) j j' with hD1def
  set D2 : ℕ := rowD (c a0 i') j j' with hD2def
  set P : ℕ := ∏ k ∈ univ \ {i, i'}, Nat.multinomial univ (o k) with hPdef
  have merge1 : ∀ a ∈ fibreIdx p U V W, c a i j + c a i j' = U := by
    intro a ha
    have hb := bnd a ha
    rw [h11 a ha, h12 a ha]
    omega
  have merge2 : ∀ a ∈ fibreIdx p U V W, c a i' j + c a i' j' = V := by
    intro a ha
    have hb := bnd a ha
    rw [h21 a ha, h22 a ha]
    omega
  have rowD_const : ∀ (k : Fin d) (M : ℕ), (k = i ∨ k = i') →
      (∀ a ∈ fibreIdx p U V W, c a k j + c a k j' = M) →
      ∀ a ∈ fibreIdx p U V W, rowD (c a k) j j' = rowD (c a0 k) j j' := by
    intro k M _ hM a ha
    refine Nat.multinomial_congr fun x hx => ?_
    rcases eq_or_ne x j with rfl | hxj
    · rw [Function.update_self, Function.update_self, hM a ha, hM a0 ha0]
    · rw [Function.update_of_ne hxj, Function.update_of_ne hxj]
      have hx' : (k, x) ∉ rect i i' j j' := by
        rw [mem_rect]
        rintro ⟨_, h | h⟩
        · exact hxj h
        · exact (Finset.mem_erase.mp hx).1 h
      rw [hout a ha k x hx', hout a0 ha0 k x hx']
  have hrow : ∀ a ∈ fibreIdx p U V W,
      rowMult (c a) = P * ((D1 * U.choose a) * (D2 * V.choose (W - a))) := by
    intro a ha
    unfold rowMult
    rw [← Finset.prod_sdiff (Finset.subset_univ {i, i'}), Finset.prod_pair hi]
    congr 1
    · refine Finset.prod_congr rfl fun k hk => Nat.multinomial_congr fun l _ => ?_
      refine hout a ha k l ?_
      rw [mem_rect]
      rintro ⟨h, _⟩
      exact (Finset.mem_sdiff.mp hk).2 (by simpa using h)
    · rw [multinomial_eq_rowD_mul (c a i) hj, multinomial_eq_rowD_mul (c a i') hj,
        rowD_const i U (Or.inl rfl) merge1 a ha, rowD_const i' V (Or.inr rfl) merge2 a ha,
        merge1 a ha, merge2 a ha, h11 a ha, h21 a ha]
  have hD1 : p ^ r ∣ D1 * U := by
    have h := sum_dvd_rowD_mul (c a0 i) hj
    rw [(mem_tables.mp (hmem a0 ha0)).1 i, merge1 a0 ha0] at h
    exact (hK i).trans h
  have hD2 : p ^ r ∣ D2 * V := by
    have h := sum_dvd_rowD_mul (c a0 i') hj
    rw [(mem_tables.mp (hmem a0 ha0)).1 i', merge2 a0 ha0] at h
    exact (hK i').trans h
  set S : ℚ := ∑ a ∈ (Ioc (W - V) (min U W)).filter (fun a => ¬ p ∣ a),
      (ε : ℚ) ^ a * (((U - 1).choose (a - 1) * (V - 1).choose (V + a - W - 1) : ℕ) : ℚ)
        / ((a : ℚ) * ((V + a - W : ℕ) : ℚ)) with hS
  have hSdiv : Div p t S := fibre_div hp h5 ht hsum hU hV hW hZ hε
  have key : ((∑ a ∈ fibreIdx p U V W, sgn A (c a) * (rowMult (c a) : ℤ) : ℤ) : ℚ)
      = ((σ * κ : ℤ) : ℚ) * (P : ℚ) * ((D1 * U : ℕ) : ℚ) * ((D2 * V : ℕ) : ℚ) * S := by
    rw [hS, Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hb := bnd a ha
    set b : ℕ := V + a - W with hbdef
    have ha' : (a : ℚ) ≠ 0 := by
      exact_mod_cast (show a ≠ 0 by omega)
    have hb' : (b : ℚ) ≠ 0 := by
      exact_mod_cast (show b ≠ 0 by omega)
    have e1 : (U.choose a : ℚ) = (U : ℚ) * ((U - 1).choose (a - 1) : ℚ) / (a : ℚ) := by
      rw [eq_div_iff ha', mul_comm]
      exact_mod_cast mul_choose_eq_mul_choose_pred (n := U) (k := a) (by omega) (by omega)
    have e2 : (V.choose (W - a) : ℚ) = (V : ℚ) * ((V - 1).choose (b - 1) : ℚ) / (b : ℚ) := by
      rw [Nat.choose_symm_of_eq_add (show V = (W - a) + b by omega), eq_div_iff hb', mul_comm]
      exact_mod_cast mul_choose_eq_mul_choose_pred (n := V) (k := b) (by omega) (by omega)
    rw [hsgn a ha, hrow a ha]
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_mul]
    rw [e1, e2]
    ring
  rw [← Div.int_iff, key]
  have d0 : Div p 0 ((σ * κ : ℤ) : ℚ) := Div.of_int _
  have dP : Div p (r - t) (P : ℚ) := Div.of_dvd_nat hP
  have d1 : Div p r ((D1 * U : ℕ) : ℚ) := Div.of_dvd_nat hD1
  have d2 : Div p r ((D2 * V : ℕ) : ℚ) := Div.of_dvd_nat hD2
  have := (((d0.mul dP).mul d1).mul d2).mul hSdiv
  rwa [show 0 + (r - t) + r + r + t = 3 * r by omega] at this

/-- **Column form of the exceptional fibre.** -/
theorem rect_col_form {A : Matrix (Fin d) (Fin d) ℤ} (hA : SignEntries A) {p r t : ℕ}
    (hp : p.Prime) (h5 : 5 ≤ p) (ht : 1 ≤ t) (htr : t ≤ r) {K : Fin d → ℕ}
    (hK : ∀ i, p ^ r ∣ K i) {i i' j j' : Fin d} (hi : i ≠ i') (hj : j ≠ j') {U V W Z : ℕ}
    (hsum : U + V = W + Z) (hU : p ^ t ∣ U) (hV : p ^ t ∣ V) (hW : p ^ t ∣ W) (hZ : p ^ t ∣ Z)
    (o : Table d) (c : ℕ → Table d)
    (hmem : ∀ a ∈ fibreIdx p U V W, c a ∈ tables K)
    (h11 : ∀ a ∈ fibreIdx p U V W, c a i j = a)
    (h12 : ∀ a ∈ fibreIdx p U V W, c a i j' = U - a)
    (h21 : ∀ a ∈ fibreIdx p U V W, c a i' j = W - a)
    (h22 : ∀ a ∈ fibreIdx p U V W, c a i' j' = V + a - W)
    (hout : ∀ a ∈ fibreIdx p U V W, ∀ k l, (k, l) ∉ rect i i' j j' → c a k l = o k l)
    (hP : p ^ (r - t) ∣ ∏ l ∈ univ \ {j, j'}, Nat.multinomial univ (tr o l)) :
    (p : ℤ) ^ (3 * r) ∣ ∑ a ∈ fibreIdx p U V W, sgn A (c a) * (rowMult (c a) : ℤ) := by
  have hpU : p ∣ U := (dvd_pow_self p (by omega : t ≠ 0)).trans hU
  have hpW : p ∣ W := (dvd_pow_self p (by omega : t ≠ 0)).trans hW
  have e : fibreIdx p W Z U = fibreIdx p U V W := fibreIdx_swap hsum
  have key := rect_row_form (A := A.transpose) hA.transpose hp h5 ht htr hK hj hi
    (U := W) (V := Z) (W := U) (Z := V) hsum.symm hW hZ hU hV (tr o) (fun a => tr (c a))
    (by rw [e]; exact fun a ha => mem_tables_tr.mpr (hmem a ha))
    (by rw [e]; exact h11)
    (by rw [e]; exact h21)
    (by rw [e]; exact h12)
    (by
      rw [e]
      intro a ha
      have hb := fibreIdx_bounds hpU hpW ha
      change c a i' j' = Z + a - U
      rw [h22 a ha]
      omega)
    (by
      rw [e]
      intro a ha k l h
      refine hout a ha l k ?_
      rw [mem_rect] at h ⊢
      exact fun h' => h ⟨h'.2, h'.1⟩)
    hP
  rw [e] at key
  rw [Finset.sum_congr rfl fun a ha => ?_]
  · exact key
  rw [sgn_tr, rowMult_tr (hmem a ha)]

end SignedTables

end

/-! ## Module `NondivisibleSector` -/

section

/-!
Module M7b: the nondivisible-table sector.  A table with some entry prime to `p` either has
three unit rows or three unit columns, and is then divisible by `p ^ (3 * r)` on its own, or
its unit entries form exactly a `2 × 2` rectangle, and then it belongs to an exceptional fibre.
-/

namespace SignedTables

open Finset

variable {d : ℕ}

/-- The unit entries of `c` are exactly the four cells of the rectangle. -/
def UnitSupport (p : ℕ) (c : Table d) (i i' j j' : Fin d) : Prop :=
  ∀ k l, ¬ p ∣ c k l ↔ (k, l) ∈ rect i i' j j'

instance (p : ℕ) (c : Table d) (i i' j j' : Fin d) : Decidable (UnitSupport p c i i' j j') := by
  unfold UnitSupport
  infer_instance

/-- The table with the four cells of the rectangle replaced by zero. -/
def zeroRect (i i' j j' : Fin d) (c : Table d) : Table d :=
  fun k l => if (k, l) ∈ rect i i' j j' then 0 else c k l

/-- The member of a fibre with parameter `a`. -/
def mkRect (i i' j j' : Fin d) (o : Table d) (U V W a : ℕ) : Table d :=
  fun k l =>
    if k = i ∧ l = j then a
    else if k = i ∧ l = j' then U - a
    else if k = i' ∧ l = j then W - a
    else if k = i' ∧ l = j' then V + a - W
    else o k l

theorem mkRect_of_notMem {i i' j j' k l : Fin d} {o : Table d} {U V W a : ℕ}
    (h : (k, l) ∉ rect i i' j j') : mkRect i i' j j' o U V W a k l = o k l := by
  rw [mem_rect] at h
  unfold mkRect
  rw [if_neg, if_neg, if_neg, if_neg]
  all_goals
    rintro ⟨h1, h2⟩
    exact h ⟨by simp [h1], by simp [h2]⟩

section Corners

variable {i i' j j' : Fin d} {o : Table d} {U V W a : ℕ}

theorem mkRect_11 : mkRect i i' j j' o U V W a i j = a := by
  simp [mkRect]

theorem mkRect_12 (hj : j ≠ j') : mkRect i i' j j' o U V W a i j' = U - a := by
  simp [mkRect, hj.symm]

theorem mkRect_21 (hi : i ≠ i') : mkRect i i' j j' o U V W a i' j = W - a := by
  simp [mkRect, hi.symm]

theorem mkRect_22 (hi : i ≠ i') (hj : j ≠ j') :
    mkRect i i' j j' o U V W a i' j' = V + a - W := by
  simp [mkRect, hi.symm, hj.symm]

end Corners

theorem sum_eq_pair_add (f : Fin d → ℕ) {j j' : Fin d} (h : j ≠ j') :
    ∑ l, f l = (f j + f j') + ∑ l ∈ univ \ {j, j'}, f l := by
  rw [← Finset.sum_sdiff (Finset.subset_univ {j, j'}), Finset.sum_pair h, add_comm]

/-- If the part of a line outside two positions together with their sum `R` makes up a margin
divisible by `n`, and `n` does not divide `R`, some outside entry is not divisible by `n`. -/
theorem exists_outside_not_dvd {n R : ℕ} {f : Fin d → ℕ} {j j' : Fin d} (h : j ≠ j')
    (htot : n ∣ ∑ l, f l) (hR : f j + f j' = R) (hnd : ¬ n ∣ R) :
    ∃ l ∈ univ \ {j, j'}, ¬ n ∣ f l := by
  rw [sum_eq_pair_add f h, hR] at htot
  exact exists_not_dvd_of_not_dvd_sum (not_dvd_of_dvd_add htot hnd)

/-- An outside row supplies `p ^ (r - t)` when a column residual has valuation at most `t`. -/
theorem outside_row_factor {p r t : ℕ} (hp : p.Prime) (htr : t < r) {K : Fin d → ℕ}
    (hK : ∀ i, p ^ r ∣ K i) {c : Table d} (hc : c ∈ tables K) {i i' : Fin d} (hi : i ≠ i')
    (l : Fin d) (h : ¬ p ^ (t + 1) ∣ c i l + c i' l) :
    p ^ (r - t) ∣ ∏ k ∈ univ \ {i, i'}, Nat.multinomial univ (c k) := by
  have htot : p ^ (t + 1) ∣ ∑ k, c k l := by
    rw [(mem_tables.mp hc).2 l]
    exact (pow_dvd_pow p htr).trans (hK l)
  obtain ⟨k, hk, hnd⟩ := exists_outside_not_dvd (f := fun k => c k l) hi htot rfl h
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem (fun k => Nat.multinomial univ (c k)) hk)
  refine pow_dvd_multinomial_of_deficient hp (c k) (mem_univ l) ?_ hnd
  rw [(mem_tables.mp hc).1 k]
  exact hK k

/-- The sum over all tables whose unit entries form a given rectangle. -/
theorem rect_sector_dvd {A : Matrix (Fin d) (Fin d) ℤ} (hA : SignEntries A) {p r : ℕ}
    (hp : p.Prime) (h5 : 5 ≤ p) (hr : 1 ≤ r) {K : Fin d → ℕ} (hK : ∀ i, p ^ r ∣ K i)
    {i i' j j' : Fin d} (hi : i ≠ i') (hj : j ≠ j') :
    (p : ℤ) ^ (3 * r) ∣
      ∑ c ∈ (tables K).filter (fun c => UnitSupport p c i i' j j'),
        sgn A c * (rowMult c : ℤ) := by
  set S := (tables K).filter (fun c => UnitSupport p c i i' j j') with hS
  rw [← Finset.sum_fiberwise_of_maps_to (g := zeroRect i i' j j')
    (t := S.image (zeroRect i i' j j')) (fun c hc => Finset.mem_image_of_mem _ hc)]
  refine Finset.dvd_sum fun key hkey => ?_
  obtain ⟨c0, hc0S, rfl⟩ := Finset.mem_image.mp hkey
  obtain ⟨hc0, hu0⟩ := Finset.mem_filter.mp hc0S
  set U := c0 i j + c0 i j' with hUdef
  set V := c0 i' j + c0 i' j' with hVdef
  set W := c0 i j + c0 i' j with hWdef
  set Z := c0 i j' + c0 i' j' with hZdef
  have hsum : U + V = W + Z := by omega
  -- cells outside the rectangle are divisible by `p`
  have hdiv : ∀ k l, (k, l) ∉ rect i i' j j' → p ∣ c0 k l := by
    intro k l h
    by_contra hc
    exact h ((hu0 k l).mp hc)
  have hrowres : ∀ k, (k = i ∨ k = i') → p ∣ c0 k j + c0 k j' := by
    intro k _
    have htot : p ∣ K k := (dvd_pow_self p (by omega : r ≠ 0)).trans (hK k)
    rw [← (mem_tables.mp hc0).1 k, sum_eq_pair_add (c0 k) hj] at htot
    refine (Nat.dvd_add_left (Finset.dvd_sum fun l hl => hdiv k l ?_)).mp htot
    rw [mem_rect]
    rintro ⟨_, h⟩
    exact (Finset.mem_sdiff.mp hl).2 (by simpa using h)
  have hcolres : ∀ l, (l = j ∨ l = j') → p ∣ c0 i l + c0 i' l := by
    intro l _
    have htot : p ∣ K l := (dvd_pow_self p (by omega : r ≠ 0)).trans (hK l)
    rw [← (mem_tables.mp hc0).2 l, sum_eq_pair_add (fun k => c0 k l) hi] at htot
    refine (Nat.dvd_add_left (Finset.dvd_sum fun k hk => hdiv k l ?_)).mp htot
    rw [mem_rect]
    rintro ⟨h, _⟩
    exact (Finset.mem_sdiff.mp hk).2 (by simpa using h)
  have pU : p ∣ U := hrowres i (Or.inl rfl)
  have pV : p ∣ V := hrowres i' (Or.inr rfl)
  have pW : p ∣ W := hcolres j (Or.inl rfl)
  have pZ : p ∣ Z := hcolres j' (Or.inr rfl)
  set g := Nat.gcd U (Nat.gcd V (Nat.gcd W Z)) with hg
  set t := capVal p r g with ht
  have ht1 : 1 ≤ t := by
    refine le_capVal hr ?_
    rw [pow_one]
    exact Nat.dvd_gcd pU (Nat.dvd_gcd pV (Nat.dvd_gcd pW pZ))
  have htr : t ≤ r := capVal_le _ _ _
  have htg : p ^ t ∣ g := pow_capVal_dvd _ _ _
  have gU : g ∣ U := Nat.gcd_dvd_left _ _
  have gV : g ∣ V := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have gW : g ∣ W := (Nat.gcd_dvd_right _ _).trans
    ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
  have gZ : g ∣ Z := (Nat.gcd_dvd_right _ _).trans
    ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
  -- the fibre is parametrised by the entry at `(i, j)`
  have hfib : S.filter (fun c => zeroRect i i' j j' c = zeroRect i i' j j' c0)
      = (fibreIdx p U V W).image (mkRect i i' j j' c0 U V W) := by
    ext c
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hcS, hkeyc⟩
      obtain ⟨hc, hu⟩ := Finset.mem_filter.mp hcS
      have hagree : ∀ k l, (k, l) ∉ rect i i' j j' → c k l = c0 k l := by
        intro k l h
        have := congrFun (congrFun hkeyc k) l
        simpa [zeroRect, h] using this
      have rowEq : ∀ k, (k = i ∨ k = i') → c k j + c k j' = c0 k j + c0 k j' := by
        intro k _
        have h1 := (mem_tables.mp hc).1 k
        have h2 := (mem_tables.mp hc0).1 k
        rw [sum_eq_pair_add (c k) hj] at h1
        rw [sum_eq_pair_add (c0 k) hj] at h2
        have h3 : ∑ l ∈ univ \ {j, j'}, c k l = ∑ l ∈ univ \ {j, j'}, c0 k l := by
          refine Finset.sum_congr rfl fun l hl => hagree k l ?_
          rw [mem_rect]
          rintro ⟨_, h⟩
          exact (Finset.mem_sdiff.mp hl).2 (by simpa using h)
        omega
      have colEq : c i j + c i' j = W := by
        have h1 := (mem_tables.mp hc).2 j
        have h2 := (mem_tables.mp hc0).2 j
        rw [sum_eq_pair_add (fun k => c k j) hi] at h1
        rw [sum_eq_pair_add (fun k => c0 k j) hi] at h2
        have h3 : ∑ k ∈ univ \ {i, i'}, c k j = ∑ k ∈ univ \ {i, i'}, c0 k j := by
          refine Finset.sum_congr rfl fun k hk => hagree k j ?_
          rw [mem_rect]
          rintro ⟨h, _⟩
          exact (Finset.mem_sdiff.mp hk).2 (by simpa using h)
        omega
      have r1 : c i j + c i j' = U := rowEq i (Or.inl rfl)
      have r2 : c i' j + c i' j' = V := rowEq i' (Or.inr rfl)
      have u11 : ¬ p ∣ c i j := (hu i j).mpr (by simp [mem_rect])
      have u22 : ¬ p ∣ c i' j' := (hu i' j').mpr (by simp [mem_rect])
      have n22 : c i' j' ≠ 0 := fun h => u22 (h ▸ dvd_zero _)
      have n11 : c i j ≠ 0 := fun h => u11 (h ▸ dvd_zero _)
      refine ⟨c i j, mem_fibreIdx.mpr ⟨by omega, u11⟩, ?_⟩
      funext k l
      by_cases h : (k, l) ∈ rect i i' j j'
      · rw [mem_rect] at h
        obtain ⟨rfl | rfl, rfl | rfl⟩ := h
        · rw [mkRect_11]
        · rw [mkRect_12 hj]
          omega
        · rw [mkRect_21 hi]
          omega
        · rw [mkRect_22 hi hj]
          omega
      · rw [mkRect_of_notMem h, hagree k l h]
    · rintro ⟨a, ha, rfl⟩
      have hb := fibreIdx_bounds pU pW ha
      have hout : ∀ k l, (k, l) ∉ rect i i' j j' → mkRect i i' j j' c0 U V W a k l = c0 k l :=
        fun k l h => mkRect_of_notMem h
      have rows : ∀ k, ∑ l, mkRect i i' j j' c0 U V W a k l = K k := by
        intro k
        by_cases hk : k = i ∨ k = i'
        · have h2 := (mem_tables.mp hc0).1 k
          rw [sum_eq_pair_add (c0 k) hj] at h2
          have h3 : ∑ l ∈ univ \ {j, j'}, mkRect i i' j j' c0 U V W a k l
              = ∑ l ∈ univ \ {j, j'}, c0 k l := by
            refine Finset.sum_congr rfl fun l hl => hout k l ?_
            rw [mem_rect]
            rintro ⟨_, h⟩
            exact (Finset.mem_sdiff.mp hl).2 (by simpa using h)
          rw [sum_eq_pair_add _ hj, h3]
          rcases hk with rfl | rfl
          · rw [mkRect_11, mkRect_12 hj]
            omega
          · rw [mkRect_21 hi, mkRect_22 hi hj]
            omega
        · rw [← (mem_tables.mp hc0).1 k]
          refine Finset.sum_congr rfl fun l _ => hout k l ?_
          rw [mem_rect]
          exact fun h => hk h.1
      have cols : ∀ l, ∑ k, mkRect i i' j j' c0 U V W a k l = K l := by
        intro l
        by_cases hl : l = j ∨ l = j'
        · have h2 := (mem_tables.mp hc0).2 l
          rw [sum_eq_pair_add (fun k => c0 k l) hi] at h2
          have h3 : ∑ k ∈ univ \ {i, i'}, mkRect i i' j j' c0 U V W a k l
              = ∑ k ∈ univ \ {i, i'}, c0 k l := by
            refine Finset.sum_congr rfl fun k hk => hout k l ?_
            rw [mem_rect]
            rintro ⟨h, _⟩
            exact (Finset.mem_sdiff.mp hk).2 (by simpa using h)
          rw [sum_eq_pair_add _ hi, h3]
          rcases hl with rfl | rfl
          · rw [mkRect_11, mkRect_21 hi]
            omega
          · rw [mkRect_12 hj, mkRect_22 hi hj]
            omega
        · rw [← (mem_tables.mp hc0).2 l]
          refine Finset.sum_congr rfl fun k _ => hout k l ?_
          rw [mem_rect]
          exact fun h => hl h.2
      have unit : UnitSupport p (mkRect i i' j j' c0 U V W a) i i' j j' := by
        intro k l
        by_cases h : (k, l) ∈ rect i i' j j'
        · refine iff_of_true ?_ h
          rw [mem_rect] at h
          obtain ⟨rfl | rfl, rfl | rfl⟩ := h
          · rw [mkRect_11]
            exact hb.2.2.2.2
          · rw [mkRect_12 hj]
            intro hd
            have := Nat.dvd_sub pU hd
            rw [Nat.sub_sub_self (by omega)] at this
            exact hb.2.2.2.2 this
          · rw [mkRect_21 hi]
            intro hd
            have := Nat.dvd_sub pW hd
            rw [Nat.sub_sub_self (by omega)] at this
            exact hb.2.2.2.2 this
          · rw [mkRect_22 hi hj]
            intro hd
            have h1 : p ∣ V + a := by
              have := Nat.dvd_add hd pW
              rwa [Nat.sub_add_cancel (by omega)] at this
            exact hb.2.2.2.2 ((Nat.dvd_add_right pV).mp h1)
        · rw [hout k l h]
          exact hu0 k l
      refine ⟨Finset.mem_filter.mpr ⟨mem_tables.mpr ⟨rows, cols⟩, unit⟩, ?_⟩
      funext k l
      unfold zeroRect
      split_ifs with h
      · rfl
      · exact hout k l h
  rw [hfib, Finset.sum_image]
  swap
  · intro a _ b _ h
    have := congrFun (congrFun h i) j
    rwa [mkRect_11, mkRect_11] at this
  have hmem : ∀ a ∈ fibreIdx p U V W, mkRect i i' j j' c0 U V W a ∈ tables K := by
    intro a ha
    have : mkRect i i' j j' c0 U V W a
        ∈ S.filter (fun c => zeroRect i i' j j' c = zeroRect i i' j j' c0) := by
      rw [hfib]
      exact Finset.mem_image_of_mem _ ha
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp this).1).1
  -- one of the two factorisations has an outside line carrying `p ^ (r - t)`
  have houtside : p ^ (r - t) ∣ ∏ k ∈ univ \ {i, i'}, Nat.multinomial univ (c0 k)
      ∨ p ^ (r - t) ∣ ∏ l ∈ univ \ {j, j'}, Nat.multinomial univ (tr c0 l) := by
    rcases htr.eq_or_lt with h | h
    · left
      rw [h, Nat.sub_self, pow_zero]
      exact one_dvd _
    have hnd : ¬ p ^ (t + 1) ∣ g := not_pow_succ_capVal_dvd h
    by_cases hWZ : p ^ (t + 1) ∣ W ∧ p ^ (t + 1) ∣ Z
    · right
      have hUV : ¬ p ^ (t + 1) ∣ U ∨ ¬ p ^ (t + 1) ∣ V := by
        by_contra hc
        rw [not_or, not_not, not_not] at hc
        exact hnd (Nat.dvd_gcd hc.1 (Nat.dvd_gcd hc.2 (Nat.dvd_gcd hWZ.1 hWZ.2)))
      have htc0 : tr c0 ∈ tables K := mem_tables_tr.mpr hc0
      rcases hUV with h' | h'
      · exact outside_row_factor hp h hK htc0 hj i h'
      · exact outside_row_factor hp h hK htc0 hj i' h'
    · left
      rcases not_and_or.mp hWZ with h' | h'
      · exact outside_row_factor hp h hK hc0 hi j h'
      · exact outside_row_factor hp h hK hc0 hi j' h'
  rcases houtside with hP | hP
  · exact rect_row_form hA hp h5 ht1 htr hK hi hj hsum (htg.trans gU) (htg.trans gV)
      (htg.trans gW) (htg.trans gZ) c0 (mkRect i i' j j' c0 U V W) hmem
      (fun _ _ => mkRect_11) (fun _ _ => mkRect_12 hj) (fun _ _ => mkRect_21 hi)
      (fun _ _ => mkRect_22 hi hj) (fun _ _ _ _ h => mkRect_of_notMem h) hP
  · exact rect_col_form hA hp h5 ht1 htr hK hi hj hsum (htg.trans gU) (htg.trans gV)
      (htg.trans gW) (htg.trans gZ) c0 (mkRect i i' j j' c0 U V W) hmem
      (fun _ _ => mkRect_11) (fun _ _ => mkRect_12 hj) (fun _ _ => mkRect_21 hi)
      (fun _ _ => mkRect_22 hi hj) (fun _ _ _ _ h => mkRect_of_notMem h) hP

/-- The rows of a table that contain an entry prime to `p`. -/
def unitRows (p : ℕ) (c : Table d) : Finset (Fin d) := univ.filter (fun i => ∃ j, ¬ p ∣ c i j)

/-- In a line whose margin is divisible by `p`, a unit entry cannot be the only one. -/
theorem exists_second_unit {p : ℕ} {f : Fin d → ℕ} (htot : p ∣ ∑ l, f l) {j : Fin d}
    (h : ¬ p ∣ f j) : ∃ l, l ≠ j ∧ ¬ p ∣ f l := by
  rw [← Finset.add_sum_erase univ f (mem_univ j)] at htot
  obtain ⟨l, hl, hnd⟩ := exists_not_dvd_of_not_dvd_sum (not_dvd_of_dvd_add htot h)
  exact ⟨l, (Finset.mem_erase.mp hl).1, hnd⟩

/-- Three unit rows already give `p ^ (3 * r)` in the row factorisation. -/
theorem pow_dvd_rowMult_of_three_unit_rows {p r : ℕ} (hp : p.Prime) {K : Fin d → ℕ}
    (hK : ∀ i, p ^ r ∣ K i) {c : Table d} (hc : c ∈ tables K)
    (h : 3 ≤ (unitRows p c).card) : p ^ (3 * r) ∣ rowMult c := by
  obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq h
  have h1 : ∏ _i ∈ T, p ^ r ∣ ∏ i ∈ T, Nat.multinomial univ (c i) := by
    refine Finset.prod_dvd_prod_of_dvd _ _ fun i hi => ?_
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp (hT hi)).2
    have := pow_dvd_multinomial_of_deficient (R := r) (e := 0) hp (c i) (mem_univ j)
      (by rw [(mem_tables.mp hc).1 i]; exact hK i) (by rwa [zero_add, pow_one])
    rwa [Nat.sub_zero] at this
  rw [Finset.prod_const, hcard, ← pow_mul, mul_comm] at h1
  exact h1.trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _))

/-- With at most two unit rows and two unit columns, the units form exactly a rectangle. -/
theorem exists_unitSupport {p : ℕ} {K : Fin d → ℕ} (hK : ∀ i, p ∣ K i) {c : Table d}
    (hc : c ∈ tables K) (hunit : ¬ ∀ i j, p ∣ c i j) (hR : (unitRows p c).card < 3)
    (hC : (unitRows p (tr c)).card < 3) :
    ∃ i i' j j', i < i' ∧ j < j' ∧ UnitSupport p c i i' j j' := by
  have hrowtot : ∀ i, p ∣ ∑ j, c i j := fun i => by
    rw [(mem_tables.mp hc).1 i]; exact hK i
  have hcoltot : ∀ j, p ∣ ∑ i, c i j := fun j => by
    rw [(mem_tables.mp hc).2 j]; exact hK j
  -- a set of fewer than three indices with a nonempty "two distinct members" property
  have pair : ∀ (T : Finset (Fin d)), T.card < 3 → T.Nonempty →
      (∀ x ∈ T, ∃ y ∈ T, y ≠ x) → ∃ a b, a < b ∧ T = {a, b} := by
    intro T hT ⟨x, hx⟩ h2
    obtain ⟨y, hy, hne⟩ := h2 x hx
    have hsub : {x, y} ⊆ T := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hx
      · rw [Finset.mem_singleton.mp hz]; exact hy
    have heq : {x, y} = T := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [Finset.card_pair hne.symm]
      omega
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨y, x, h, by rw [← heq, Finset.pair_comm]⟩
    · exact ⟨x, y, h, heq.symm⟩
  obtain ⟨i0, j0, h0⟩ : ∃ i j, ¬ p ∣ c i j := by
    simpa only [not_forall] using hunit
  have memR : ∀ i j, ¬ p ∣ c i j → i ∈ unitRows p c := fun i j h =>
    Finset.mem_filter.mpr ⟨mem_univ _, j, h⟩
  have memC : ∀ i j, ¬ p ∣ c i j → j ∈ unitRows p (tr c) := fun i j h =>
    Finset.mem_filter.mpr ⟨mem_univ _, i, h⟩
  obtain ⟨i, i', hii, hReq⟩ := pair _ hR ⟨i0, memR _ _ h0⟩ (by
    intro x hx
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨k, hk, hnd⟩ := exists_second_unit (f := fun k => c k j) (hcoltot j) hj
    exact ⟨k, memR _ _ hnd, hk⟩)
  obtain ⟨j, j', hjj, hCeq⟩ := pair _ hC ⟨j0, memC _ _ h0⟩ (by
    intro y hy
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hy).2
    obtain ⟨l, hl, hnd⟩ := exists_second_unit (f := c k) (hrowtot k) hk
    exact ⟨l, memC _ _ hnd, hl⟩)
  have inRows : ∀ k l, ¬ p ∣ c k l → k = i ∨ k = i' := fun k l h => by
    have := memR k l h
    rw [hReq] at this
    simpa using this
  have inCols : ∀ k l, ¬ p ∣ c k l → l = j ∨ l = j' := fun k l h => by
    have := memC k l h
    rw [hCeq] at this
    simpa using this
  -- each of the two unit rows is a unit in both unit columns
  have both : ∀ k, (k = i ∨ k = i') → ¬ p ∣ c k j ∧ ¬ p ∣ c k j' := by
    intro k hk
    have hkR : k ∈ unitRows p c := by
      rw [hReq]
      simpa using hk
    obtain ⟨l, hl⟩ := (Finset.mem_filter.mp hkR).2
    obtain ⟨l', hne, hl'⟩ := exists_second_unit (f := c k) (hrowtot k) hl
    rcases inCols k l hl with e | e <;> rcases inCols k l' hl' with e' | e'
    · exact absurd (e'.trans e.symm) hne
    · exact ⟨e ▸ hl, e' ▸ hl'⟩
    · exact ⟨e' ▸ hl', e ▸ hl⟩
    · exact absurd (e'.trans e.symm) hne
  refine ⟨i, i', j, j', hii, hjj, fun k l => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact mem_rect.mpr ⟨inRows k l h, inCols k l h⟩
  · rw [mem_rect] at h
    obtain ⟨hk, rfl | rfl⟩ := h
    · exact (both k hk).1
    · exact (both k hk).2

/-- A table determines its unit rectangle. -/
theorem unitSupport_unique {p : ℕ} {c : Table d} {i i' j j' k k' l l' : Fin d} (hi : i < i')
    (hj : j < j') (hk : k < k') (hl : l < l') (h1 : UnitSupport p c i i' j j')
    (h2 : UnitSupport p c k k' l l') : i = k ∧ i' = k' ∧ j = l ∧ j' = l' := by
  have e : rect i i' j j' = rect k k' l l' := by
    ext x
    rw [← h1 x.1 x.2, ← h2 x.1 x.2]
  have pairEq : ∀ a a' b b' : Fin d, a < a' → b < b' → (∀ x, (x = a ∨ x = a') ↔ (x = b ∨ x = b')) →
      a = b ∧ a' = b' := by
    intro a a' b b' ha hb h
    have h1 := (h a).mp (Or.inl rfl)
    have h2 := (h a').mp (Or.inr rfl)
    have h3 := (h b).mpr (Or.inl rfl)
    have h4 := (h b').mpr (Or.inr rfl)
    omega
  have er : ∀ x, (x = i ∨ x = i') ↔ (x = k ∨ x = k') := by
    intro x
    constructor
    · intro hx
      have : (x, j) ∈ rect i i' j j' := mem_rect.mpr ⟨hx, Or.inl rfl⟩
      rw [e, mem_rect] at this
      exact this.1
    · intro hx
      have : (x, l) ∈ rect k k' l l' := mem_rect.mpr ⟨hx, Or.inl rfl⟩
      rw [← e, mem_rect] at this
      exact this.1
  have ec : ∀ y, (y = j ∨ y = j') ↔ (y = l ∨ y = l') := by
    intro y
    constructor
    · intro hy
      have : (i, y) ∈ rect i i' j j' := mem_rect.mpr ⟨Or.inl rfl, hy⟩
      rw [e, mem_rect] at this
      exact this.2
    · intro hy
      have : (k, y) ∈ rect k k' l l' := mem_rect.mpr ⟨Or.inl rfl, hy⟩
      rw [← e, mem_rect] at this
      exact this.2
  obtain ⟨a, b⟩ := pairEq _ _ _ _ hi hk er
  obtain ⟨c', d'⟩ := pairEq _ _ _ _ hj hl ec
  exact ⟨a, b, c', d'⟩

/-- **The nondivisible-table sector.** -/
theorem nondivisible_sector {A : Matrix (Fin d) (Fin d) ℤ} (hA : SignEntries A) {p r : ℕ}
    (hp : p.Prime) (h5 : 5 ≤ p) (hr : 1 ≤ r) (K : Fin d → ℕ) (hK : ∀ i, p ^ r ∣ K i) :
    (p : ℤ) ^ (3 * r) ∣
      ∑ c ∈ (tables K).filter (fun c => ¬ ∀ i j, p ∣ c i j), sgn A c * (rowMult c : ℤ) := by
  set N := (tables K).filter (fun c => ¬ ∀ i j, p ∣ c i j) with hN
  set Big : Table d → Prop := fun c => 3 ≤ (unitRows p c).card ∨ 3 ≤ (unitRows p (tr c)).card
    with hBig
  rw [← Finset.sum_filter_add_sum_filter_not N Big]
  refine dvd_add (Finset.dvd_sum fun c hc => ?_) ?_
  · obtain ⟨hcN, hbig⟩ := Finset.mem_filter.mp hc
    have hct : c ∈ tables K := (Finset.mem_filter.mp hcN).1
    refine dvd_mul_of_dvd_right ?_ _
    have : p ^ (3 * r) ∣ rowMult c := by
      rcases hbig with h | h
      · exact pow_dvd_rowMult_of_three_unit_rows hp hK hct h
      · rw [← rowMult_tr hct]
        exact pow_dvd_rowMult_of_three_unit_rows hp hK (mem_tables_tr.mpr hct) h
    exact_mod_cast this
  set R : Finset ((Fin d × Fin d) × (Fin d × Fin d)) :=
    univ.filter (fun q => q.1.1 < q.1.2 ∧ q.2.1 < q.2.2) with hRdef
  set F : (Fin d × Fin d) × (Fin d × Fin d) → Finset (Table d) :=
    fun q => (tables K).filter (fun c => UnitSupport p c q.1.1 q.1.2 q.2.1 q.2.2) with hF
  have hsplit : N.filter (fun c => ¬ Big c) = R.biUnion F := by
    ext c
    rw [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hcN, hsmall⟩
      obtain ⟨hct, hu⟩ := Finset.mem_filter.mp hcN
      simp only [hBig, not_or, not_le] at hsmall
      obtain ⟨i, i', j, j', hi, hj, hs⟩ := exists_unitSupport
        (fun i => (dvd_pow_self p (by omega : r ≠ 0)).trans (hK i)) hct hu hsmall.1 hsmall.2
      exact ⟨((i, i'), (j, j')), Finset.mem_filter.mpr ⟨mem_univ _, hi, hj⟩,
        Finset.mem_filter.mpr ⟨hct, hs⟩⟩
    · rintro ⟨⟨⟨i, i'⟩, ⟨j, j'⟩⟩, hq, hcF⟩
      obtain ⟨_, hi, hj⟩ := Finset.mem_filter.mp hq
      obtain ⟨hct, hs⟩ := Finset.mem_filter.mp hcF
      have u : ¬ p ∣ c i j := (hs i j).mpr (by simp [mem_rect])
      have rows : unitRows p c ⊆ {i, i'} := by
        intro k hk
        obtain ⟨l, hl⟩ := (Finset.mem_filter.mp hk).2
        simpa using (mem_rect.mp ((hs k l).mp hl)).1
      have cols : unitRows p (tr c) ⊆ {j, j'} := by
        intro l hl
        obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hl).2
        simpa using (mem_rect.mp ((hs k l).mp hk)).2
      refine ⟨Finset.mem_filter.mpr ⟨hct, fun h => u (h i j)⟩, ?_⟩
      have c1 := (Finset.card_le_card rows).trans (Finset.card_le_two)
      have c2 := (Finset.card_le_card cols).trans (Finset.card_le_two)
      simp only [hBig]
      omega
  rw [hsplit, Finset.sum_biUnion]
  · refine Finset.dvd_sum fun q hq => ?_
    obtain ⟨_, hi, hj⟩ := Finset.mem_filter.mp hq
    exact rect_sector_dvd hA hp h5 hr hK hi.ne hj.ne
  · intro q hq q' hq' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro c hc hc'
    obtain ⟨_, hi, hj⟩ := Finset.mem_filter.mp hq
    obtain ⟨_, hi', hj'⟩ := Finset.mem_filter.mp hq'
    have := unitSupport_unique hi hj hi' hj' (Finset.mem_filter.mp hc).2
      (Finset.mem_filter.mp hc').2
    obtain ⟨a, b, c1, c2⟩ := this
    exact hne (Prod.ext (Prod.ext a b) (Prod.ext c1 c2))

end SignedTables

end

/-! ## Module `Main` -/

section

/-!
Module M8: the signed contingency-table cubic supercongruence.
-/

namespace SignedTables

open Finset
open scoped Nat

variable {d : ℕ}

/-- Faithfulness of `U`: it is the sum over tables with both margins `K` of
`Π_i (K_i)! / Π_j (c_ij)!` weighted by `Π_ij A_ij ^ c_ij`. -/
theorem U_eq_sum_factorial (A : Matrix (Fin d) (Fin d) ℤ) (K : Fin d → ℕ) :
    (U A K : ℚ) = ∑ c ∈ tables K,
      (∏ i, ((K i)! : ℚ) / ∏ j, ((c i j)! : ℚ)) * ∏ i, ∏ j, (A i j : ℚ) ^ c i j := by
  unfold U
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  have h : (rowMult c : ℚ) = ∏ i, ((K i)! : ℚ) / ∏ j, ((c i j)! : ℚ) := by
    have h := prod_factorial_mul_rowMult (c := c) (mem_tables.mp hc).1
    rw [Finset.prod_div_distrib, eq_div_iff, mul_comm]
    · exact_mod_cast h
    · exact Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => by
        exact_mod_cast (Nat.factorial_pos (c i j)).ne'
  rw [Int.cast_mul, Int.cast_natCast, h, mul_comm]
  simp only [sgn, Int.cast_prod, Int.cast_pow]

/-- **Cubic supercongruence for signed contingency tables.**  For a square matrix with entries
in `{-1, 0, 1}`, a prime `p ≥ 5`, a level `r ≥ 1` and arbitrary multiplicities `m`. -/
theorem signed_table_supercongruence (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : ∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1) {p r : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hr : 1 ≤ r) (m : Fin d → ℕ) :
    U A (fun i => p ^ r * m i) ≡ U A (fun i => p ^ (r - 1) * m i) [ZMOD (p : ℤ) ^ (3 * r)] := by
  have hpow : ∀ i, p ^ r * m i = p * (p ^ (r - 1) * m i) := by
    intro i
    rw [← mul_assoc, ← pow_succ', show r - 1 + 1 = r by omega]
  have hD := divisible_sector (A := A) hA hp h5 hr (fun i => p ^ (r - 1) * m i)
    (fun i => dvd_mul_right _ _)
  have hN := nondivisible_sector (A := A) hA hp h5 hr (fun i => p ^ r * m i)
    (fun i => dvd_mul_right _ _)
  simp only [← hpow] at hD
  refine (Int.modEq_iff_dvd.mpr ?_).symm
  have hsplit : U A (fun i => p ^ r * m i)
      = (∑ c ∈ (tables (fun i => p ^ r * m i)).filter (fun c => ∀ i j, p ∣ c i j),
          sgn A c * (rowMult c : ℤ))
        + ∑ c ∈ (tables (fun i => p ^ r * m i)).filter (fun c => ¬ ∀ i j, p ∣ c i j),
          sgn A c * (rowMult c : ℤ) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit, add_sub_right_comm]
  exact dvd_add hD hN

end SignedTables

end

/-! ## Module `MacMahon` -/

section

/-!
Stretch module P1: the signed contingency-table sums are the coefficients of
`1 / det (1 - X A)` (MacMahon's master theorem), proved through a vanishing determinant.
Consequently those coefficients satisfy the cubic supercongruence.
-/

namespace SignedTables

open Finset MvPolynomial

variable {d : ℕ}

/-- The linear form of row `k`. -/
noncomputable def lin (A : Matrix (Fin d) (Fin d) ℤ) (k : Fin d) : MvPolynomial (Fin d) ℤ :=
  ∑ l, C (A k l) * X l

/-- The exponent vector with the given components. -/
noncomputable abbrev expo (K : Fin d → ℕ) : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm K

theorem monomial_expo (K : Fin d → ℕ) (a : ℤ) :
    monomial (expo K) a = C a * ∏ i, (X i : MvPolynomial (Fin d) ℤ) ^ K i := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ fun i => pow_zero _]
  rfl

/-- The table sum is a diagonal coefficient of the product of powers of the linear forms. -/
theorem coeff_prod_lin_pow (A : Matrix (Fin d) (Fin d) ℤ) (K : Fin d → ℕ) :
    coeff (expo K) (∏ k, lin A k ^ K k) = U A K := by
  have hpow : ∀ k, lin A k ^ K k
      = ∑ g ∈ univ.piAntidiag (K k), (Nat.multinomial univ g : MvPolynomial (Fin d) ℤ)
          * ∏ l, (C (A k l) * X l) ^ g l := fun k => Finset.sum_pow_eq_sum_piAntidiag _ _ _
  have hterm : ∀ c : Table d,
      ∏ k, ((Nat.multinomial univ (c k) : MvPolynomial (Fin d) ℤ)
          * ∏ l, (C (A k l) * X l) ^ c k l)
        = monomial (expo fun l => ∑ k, c k l) (sgn A c * (rowMult c : ℤ)) := by
    intro c
    have hX : ∏ k, ∏ l, (X l : MvPolynomial (Fin d) ℤ) ^ c k l
        = ∏ l, (X l : MvPolynomial (Fin d) ℤ) ^ ∑ k, c k l := by
      rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun l _ => Finset.prod_pow_eq_pow_sum _ _ _
    rw [monomial_expo, ← hX]
    simp only [mul_pow, Finset.prod_mul_distrib, sgn, rowMult, map_mul, map_prod, map_pow,
      Nat.cast_prod, map_natCast]
    ring
  simp_rw [hpow]
  rw [Finset.prod_univ_sum, coeff_sum, U, tables, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hterm, coeff_monomial]
  refine if_congr ?_ rfl rfl
  rw [Finsupp.equivFunOnFinite.symm.injective.eq_iff, funext_iff]

/-- The matrix with the columns outside `T` replaced by zero. -/
def maskCols (A : Matrix (Fin d) (Fin d) ℤ) (T : Finset (Fin d)) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun k l => if l ∈ T then A k l else 0

theorem U_maskCols (A : Matrix (Fin d) (Fin d) ℤ) {T : Finset (Fin d)} {K : Fin d → ℕ}
    (h : ∀ l, l ∉ T → K l = 0) : U (maskCols A T) K = U A K := by
  refine Finset.sum_congr rfl fun c hc => ?_
  congr 1
  refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun l _ => ?_
  by_cases hl : l ∈ T
  · simp [maskCols, hl]
  have h0 : ∑ i, c i l = 0 := ((mem_tables.mp hc).2 l).trans (h l hl)
  rw [Finset.sum_eq_zero_iff.mp h0 k (mem_univ k), pow_zero, pow_zero]

/-- The principal minor of `A` on the index set `S`. -/
def minor (A : Matrix (Fin d) (Fin d) ℤ) (S : Finset (Fin d)) : ℤ :=
  (A.submatrix (Subtype.val : {i // i ∈ S} → Fin d) Subtype.val).det

theorem minor_empty (A : Matrix (Fin d) (Fin d) ℤ) : minor A ∅ = 1 :=
  Matrix.det_isEmpty

/-- Expansion of `det (diagonal y + N)` in principal minors of `N`. -/
theorem det_diagonal_add {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] (y : n → R)
    (N : Matrix n n R) :
    (Matrix.diagonal y + N).det
      = ∑ S : Finset n, (N.submatrix (Subtype.val : {i // i ∈ S} → n) Subtype.val).det
          * ∏ i ∈ Sᶜ, y i := by
  rw [add_comm]
  refine (Matrix.detRowAlternating.toMultilinearMap.map_add_univ
    (fun i => N i) (fun i => Matrix.diagonal y i)).trans (Finset.sum_congr rfl fun S _ => ?_)
  set M : Matrix n n R := Matrix.of (S.piecewise (fun i => N i) (fun i => Matrix.diagonal y i))
    with hM
  change M.det = _
  rw [Matrix.twoBlockTriangular_det M (fun i => i ∈ S)]
  · have h1 : M.toSquareBlockProp (fun i => i ∈ S)
        = N.submatrix (Subtype.val : {i // i ∈ S} → n) Subtype.val := by
      ext a b
      change M a.1 b.1 = N a.1 b.1
      rw [hM, Matrix.of_apply, Finset.piecewise_eq_of_mem _ _ _ a.2]
    have h2 : M.toSquareBlockProp (fun i => i ∉ S)
        = Matrix.diagonal (fun a : {i // i ∉ S} => y a.1) := by
      ext a b
      change M a.1 b.1 = _
      rw [hM, Matrix.of_apply, Finset.piecewise_eq_of_notMem _ _ _ a.2]
      simp only [Matrix.diagonal_apply, Subtype.ext_iff]
    have h3 : ∏ i ∈ Sᶜ, y i = ∏ a : {i // i ∉ S}, y a.1 :=
      Finset.prod_subtype Sᶜ (fun x => Finset.mem_compl) y
    rw [h1, h2, Matrix.det_diagonal, h3]
    congr!
  · intro i hi j hj
    rw [hM, Matrix.of_apply, Finset.piecewise_eq_of_notMem _ _ _ hi,
      Matrix.diagonal_apply_ne]
    rintro rfl
    exact hi hj

theorem det_C_submatrix (A : Matrix (Fin d) (Fin d) ℤ) (S : Finset (Fin d)) :
    (Matrix.of fun a b : {i // i ∈ S} => (C (A a.1 b.1) : MvPolynomial (Fin d) ℤ)).det
      = C (minor A S) := by
  rw [minor, RingHom.map_det]
  rfl

theorem det_neg_X_col (A : Matrix (Fin d) (Fin d) ℤ) (S : Finset (Fin d)) :
    (Matrix.of fun a b : {i // i ∈ S} => (-X a.1 : MvPolynomial (Fin d) ℤ) * C (A a.1 b.1)).det
      = (∏ a : {i // i ∈ S}, (-X a.1 : MvPolynomial (Fin d) ℤ)) * C (minor A S) := by
  rw [← det_C_submatrix]
  exact Matrix.det_mul_column (fun a : {i // i ∈ S} => (-X a.1 : MvPolynomial (Fin d) ℤ))
    (Matrix.of fun a b : {i // i ∈ S} => C (A a.1 b.1))

theorem det_neg_X_row (A : Matrix (Fin d) (Fin d) ℤ) (S : Finset (Fin d)) :
    (Matrix.of fun a b : {i // i ∈ S} => (-X b.1 : MvPolynomial (Fin d) ℤ) * C (A a.1 b.1)).det
      = (∏ a : {i // i ∈ S}, (-X a.1 : MvPolynomial (Fin d) ℤ)) * C (minor A S) := by
  rw [← det_C_submatrix]
  exact Matrix.det_mul_row (fun a : {i // i ∈ S} => (-X a.1 : MvPolynomial (Fin d) ℤ))
    (Matrix.of fun a b : {i // i ∈ S} => C (A a.1 b.1))

theorem prod_neg_X (S : Finset (Fin d)) :
    ∏ a : {i // i ∈ S}, (-X a.1 : MvPolynomial (Fin d) ℤ)
      = (-1) ^ S.card * ∏ i ∈ S, X i := by
  rw [Finset.prod_coe_sort S (fun i => (-X i : MvPolynomial (Fin d) ℤ)), Finset.prod_neg]

/-- The polynomial `det (1 - X A)`. -/
noncomputable def detPoly (A : Matrix (Fin d) (Fin d) ℤ) : MvPolynomial (Fin d) ℤ :=
  (1 - Matrix.of fun k l => (X k : MvPolynomial (Fin d) ℤ) * C (A k l)).det

theorem detPoly_eq (A : Matrix (Fin d) (Fin d) ℤ) :
    detPoly A = ∑ S : Finset (Fin d), C ((-1) ^ S.card * minor A S) * ∏ i ∈ S, X i := by
  have h : (1 - Matrix.of fun k l => (X k : MvPolynomial (Fin d) ℤ) * C (A k l))
      = Matrix.diagonal (fun _ => 1) + Matrix.of fun k l => (-X k) * C (A k l) := by
    rw [Matrix.diagonal_one, sub_eq_add_neg]
    congr 1
    ext k l : 1
    simp
  rw [detPoly, h, det_diagonal_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  have e : (Matrix.of fun k l => (-X k : MvPolynomial (Fin d) ℤ) * C (A k l)).submatrix
        (Subtype.val : {i // i ∈ S} → Fin d) Subtype.val
      = Matrix.of fun a b : {i // i ∈ S} => (-X a.1) * C (A a.1 b.1) := rfl
  rw [e, det_neg_X_col, prod_neg_X, Finset.prod_const_one, mul_one, map_mul, map_pow, map_neg,
    map_one]
  ring

/-- The exponent vector of the indicator of `S`. -/
noncomputable abbrev ind (S : Finset (Fin d)) : Fin d →₀ ℕ :=
  expo fun i => if i ∈ S then 1 else 0

theorem C_mul_prod_X (S : Finset (Fin d)) (a : ℤ) :
    C a * ∏ i ∈ S, (X i : MvPolynomial (Fin d) ℤ) = monomial (ind S) a := by
  rw [ind, monomial_expo]
  simp [pow_ite, Finset.prod_ite_mem]

/-- **MacMahon's recurrence** for the table sums. -/
theorem macmahon_recurrence (A : Matrix (Fin d) (Fin d) ℤ) (K : Fin d → ℕ) (hK : K ≠ 0) :
    ∑ S ∈ (univ.filter fun i => K i ≠ 0).powerset,
      ((-1) ^ S.card * minor A S) * U A (fun i => K i - if i ∈ S then 1 else 0) = 0 := by
  set T := univ.filter fun i => K i ≠ 0 with hTdef
  have memT : ∀ i, i ∈ T ↔ K i ≠ 0 := fun i => by simp [hTdef]
  obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hK
  set L : Fin d → MvPolynomial (Fin d) ℤ := lin (maskCols A T) with hL
  set y : Fin d → MvPolynomial (Fin d) ℤ := fun k => if k ∈ T then L k else 1 with hy
  set N : Matrix (Fin d) (Fin d) (MvPolynomial (Fin d) ℤ) :=
    Matrix.of fun k l => if k ∈ T ∧ l ∈ T then -(C (A k l) * X l) else 0 with hN
  -- the indicator of `T` lies in the kernel
  have hdet : (Matrix.diagonal y + N).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun l => if l ∈ T then 1 else 0, ?_, ?_⟩
    · intro h
      have := congrFun h i0
      simp [(memT i0).mpr hi0] at this
    funext k
    rw [Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, Pi.zero_apply]
    by_cases hk : k ∈ T
    · have : N.mulVec (fun l => if l ∈ T then 1 else 0) k = -L k := by
        simp only [Matrix.mulVec, dotProduct, hL, lin, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : l ∈ T <;> simp [hN, maskCols, hk, hl]
      rw [this]
      simp [hy, hk]
    · have : N.mulVec (fun l => if l ∈ T then 1 else 0) k = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_eq_zero fun l _ => by simp [hN, hk]
      rw [this]
      simp [hk]
  rw [det_diagonal_add, ← Finset.sum_subset (Finset.subset_univ T.powerset)] at hdet
  swap
  · intro S _ hS
    obtain ⟨a, haS, haT⟩ := Finset.not_subset.mp (fun h => hS (Finset.mem_powerset.mpr h))
    rw [Matrix.det_eq_zero_of_row_eq_zero ⟨a, haS⟩ fun b => by simp [hN, haT], zero_mul]
  set Q : MvPolynomial (Fin d) ℤ := ∏ k, L k ^ (K k - if k ∈ T then 1 else 0) with hQ
  have hterm : ∀ S ∈ T.powerset,
      (N.submatrix (Subtype.val : {i // i ∈ S} → Fin d) Subtype.val).det * (∏ i ∈ Sᶜ, y i) * Q
        = monomial (ind S) ((-1) ^ S.card * minor A S)
          * ∏ k, L k ^ (K k - if k ∈ S then 1 else 0) := by
    intro S hS
    rw [Finset.mem_powerset] at hS
    have e : N.submatrix (Subtype.val : {i // i ∈ S} → Fin d) Subtype.val
        = Matrix.of fun a b : {i // i ∈ S} => (-X b.1) * C (A a.1 b.1) := by
      ext a b : 1
      simp [hN, hS a.2, hS b.2, mul_comm]
    have hdetS : (N.submatrix (Subtype.val : {i // i ∈ S} → Fin d) Subtype.val).det
        = monomial (ind S) ((-1) ^ S.card * minor A S) := by
      rw [e, det_neg_X_row, prod_neg_X, ← C_mul_prod_X, map_mul, map_pow, map_neg, map_one]
      ring
    have hprod : (∏ i ∈ Sᶜ, y i) * Q = ∏ k, L k ^ (K k - if k ∈ S then 1 else 0) := by
      have h1 : ∏ i ∈ Sᶜ, y i = ∏ k, L k ^ (if k ∈ T ∧ k ∉ S then 1 else 0) := by
        simp only [pow_ite, pow_one, pow_zero, hy]
        rw [Finset.prod_ite_mem, Finset.prod_ite, Finset.prod_const_one, mul_one]
        refine Finset.prod_congr ?_ fun _ _ => rfl
        ext k
        simp [and_comm]
      rw [h1, hQ, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← pow_add]
      congr 1
      by_cases hkS : k ∈ S
      · simp [hkS, hS hkS]
      by_cases hkT : k ∈ T
      · have := (memT k).mp hkT
        simp only [hkS, hkT, not_false_eq_true, and_self, if_true, if_false]
        omega
      · simp [hkS, hkT]
    rw [mul_assoc, hprod, hdetS]
  have h0 : ∑ S ∈ T.powerset, monomial (ind S) ((-1) ^ S.card * minor A S)
      * ∏ k, L k ^ (K k - if k ∈ S then 1 else 0) = 0 := by
    rw [← Finset.sum_congr rfl hterm, ← Finset.sum_mul, hdet, zero_mul]
  have hc := congrArg (coeff (expo K)) h0
  rw [coeff_sum, coeff_zero] at hc
  rw [← hc]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.mem_powerset] at hS
  have hle : ind S ≤ expo K := by
    intro i
    change (if i ∈ S then 1 else 0) ≤ K i
    split_ifs with h
    · exact Nat.one_le_iff_ne_zero.mpr ((memT i).mp (hS h))
    · exact Nat.zero_le _
  have hsub : expo K - ind S = expo (fun i => K i - if i ∈ S then 1 else 0) := by
    ext i
    rfl
  rw [coeff_monomial_mul', if_pos hle, hsub, hL, coeff_prod_lin_pow, U_maskCols]
  intro l hl
  have : K l = 0 := by
    by_contra h
    exact hl ((memT l).mpr h)
  simp [this]

theorem U_zero (A : Matrix (Fin d) (Fin d) ℤ) : U A 0 = 1 := by
  have h0 : expo (0 : Fin d → ℕ) = 0 := by
    ext i
    rfl
  rw [← coeff_prod_lin_pow, h0]
  simp

/-- The generating function of the table sums. -/
def genU (A : Matrix (Fin d) (Fin d) ℤ) : MvPowerSeries (Fin d) ℤ := fun n => U A n

theorem coeff_genU (A : Matrix (Fin d) (Fin d) ℤ) (n : Fin d →₀ ℕ) :
    MvPowerSeries.coeff n (genU A) = U A n := rfl

/-- **MacMahon's master theorem** for the table sums. -/
theorem genU_mul_detPoly (A : Matrix (Fin d) (Fin d) ℤ) :
    genU A * (detPoly A : MvPowerSeries (Fin d) ℤ) = 1 := by
  have hD : (detPoly A : MvPowerSeries (Fin d) ℤ)
      = ∑ S : Finset (Fin d), MvPowerSeries.monomial (ind S) ((-1) ^ S.card * minor A S) := by
    rw [detPoly_eq, ← coeToMvPowerSeries.ringHom_apply, map_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [C_mul_prod_X, coeToMvPowerSeries.ringHom_apply, coe_monomial]
  ext n
  rw [hD, Finset.mul_sum, map_sum, MvPowerSeries.coeff_one]
  simp only [MvPowerSeries.coeff_mul_monomial, coeff_genU]
  split_ifs with hn
  · subst hn
    rw [Finset.sum_eq_single ∅]
    · have h0 : ind (∅ : Finset (Fin d)) = 0 := by
        ext i
        rfl
      rw [h0, if_pos le_rfl, tsub_zero, Finsupp.coe_zero, U_zero, Finset.card_empty, pow_zero,
        minor_empty]
      norm_num
    · intro S _ hS
      refine if_neg fun h => ?_
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have : (if i ∈ S then 1 else 0) ≤ 0 := h i
      simp [hi] at this
    · exact fun h => absurd (mem_univ _) h
  have hK : (⇑n : Fin d → ℕ) ≠ 0 := fun h => hn (DFunLike.coe_injective h)
  have hfilter : univ.filter (fun S => ind S ≤ n) = (univ.filter fun i => n i ≠ 0).powerset := by
    ext S
    rw [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨_, h⟩ i hi
      have : (if i ∈ S then 1 else 0) ≤ n i := h i
      rw [if_pos hi] at this
      exact Finset.mem_filter.mpr ⟨mem_univ _, by omega⟩
    · intro h
      refine ⟨mem_univ _, fun i => ?_⟩
      change (if i ∈ S then 1 else 0) ≤ n i
      split_ifs with hi
      · exact Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp (h hi)).2
      · exact Nat.zero_le _
  rw [← Finset.sum_filter, hfilter, ← macmahon_recurrence A n hK]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [mul_comm]
  rfl

/-- The coefficients of any inverse of `det (1 - X A)` are the table sums. -/
theorem coeff_eq_U_of_mul_detPoly (A : Matrix (Fin d) (Fin d) ℤ) {F : MvPowerSeries (Fin d) ℤ}
    (hF : F * (detPoly A : MvPowerSeries (Fin d) ℤ) = 1) (K : Fin d → ℕ) :
    MvPowerSeries.coeff (expo K) F = U A K := by
  have : F = genU A := by
    calc F = F * (genU A * (detPoly A : MvPowerSeries (Fin d) ℤ)) := by
          rw [genU_mul_detPoly, mul_one]
      _ = (F * (detPoly A : MvPowerSeries (Fin d) ℤ)) * genU A := by ring
      _ = genU A := by rw [hF, one_mul]
  rw [this, coeff_genU]
  rfl

/-- **Cubic supercongruence for the coefficients of `1 / det (1 - X A)`.** -/
theorem determinant_supercongruence (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : ∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1) {p r : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hr : 1 ≤ r) {F : MvPowerSeries (Fin d) ℤ}
    (hF : F * (detPoly A : MvPowerSeries (Fin d) ℤ) = 1) (m : Fin d → ℕ) :
    MvPowerSeries.coeff (expo fun i => p ^ r * m i) F
      ≡ MvPowerSeries.coeff (expo fun i => p ^ (r - 1) * m i) F [ZMOD (p : ℤ) ^ (3 * r)] := by
  rw [coeff_eq_U_of_mul_detPoly A hF, coeff_eq_U_of_mul_detPoly A hF]
  exact signed_table_supercongruence A hA hp h5 hr m

end SignedTables

end

/-! ## Module `Cartier` -/

section

/-!
Module P5: finite Cartier formulas modulo `p ^ h` and their covariance under reversal of a set
of coordinates.

A rational expression `P / D ^ a` is represented by the pair `(P, a)`.  Throughout, `D` has an
inverse `G` in `ℤ⟦x⟧` (its constant term is `±1`), so every expansion is an integral power
series and a congruence modulo `p ^ h` is divisibility by `p ^ h`.  No expansion at one corner
is ever reinterpreted at another: the two corners are related by identities between the finite
polynomial representations only.
-/

namespace SignedTables

open Finset MvPolynomial

variable {d : ℕ}

/-! ### Degree bounds -/

/-- Every variable has degree at most `a` in `P`. -/
def Bdd (a : ℕ) (P : MvPolynomial (Fin d) ℤ) : Prop := ∀ i, degreeOf i P ≤ a

theorem Bdd.mono {a b : ℕ} {P : MvPolynomial (Fin d) ℤ} (h : Bdd a P) (hab : a ≤ b) : Bdd b P :=
  fun i => (h i).trans hab

theorem Bdd.mul {a b : ℕ} {P Q : MvPolynomial (Fin d) ℤ} (hP : Bdd a P) (hQ : Bdd b Q) :
    Bdd (a + b) (P * Q) :=
  fun i => (degreeOf_mul_le i P Q).trans (add_le_add (hP i) (hQ i))

theorem Bdd.pow {a : ℕ} {P : MvPolynomial (Fin d) ℤ} (hP : Bdd a P) (n : ℕ) :
    Bdd (a * n) (P ^ n) := fun i => by
  refine (degreeOf_pow_le i P n).trans ?_
  rw [mul_comm]
  exact Nat.mul_le_mul_right n (hP i)

theorem Bdd.sum {ι : Type*} {a : ℕ} {s : Finset ι} {F : ι → MvPolynomial (Fin d) ℤ}
    (h : ∀ k ∈ s, Bdd a (F k)) : Bdd a (∑ k ∈ s, F k) :=
  fun i => (degreeOf_sum_le i s F).trans (Finset.sup_le fun k hk => h k hk i)

theorem Bdd.C (c : ℤ) : Bdd (d := d) 0 (C c) := fun i => le_of_eq (degreeOf_C c i)

theorem Bdd.C_mul {a : ℕ} {P : MvPolynomial (Fin d) ℤ} (hP : Bdd a P) (c : ℤ) :
    Bdd a (MvPolynomial.C c * P) :=
  (zero_add a) ▸ (Bdd.C c).mul hP

theorem Bdd.le_of_mem {a : ℕ} {P : MvPolynomial (Fin d) ℤ} (hP : Bdd a P) {s : Fin d →₀ ℕ}
    (hs : s ∈ P.support) (i : Fin d) : s i ≤ a :=
  degreeOf_le_iff.mp (hP i) s hs

theorem bdd_of_forall_coeff {a : ℕ} {P : MvPolynomial (Fin d) ℤ}
    (h : ∀ s, coeff s P ≠ 0 → ∀ i, s i ≤ a) : Bdd a P :=
  fun i => degreeOf_le_iff.mpr fun s hs => h s (mem_support_iff.mp hs) i

theorem bdd_monomial {a : ℕ} {s : Fin d →₀ ℕ} (h : ∀ i, s i ≤ a) (c : ℤ) :
    Bdd a (monomial s c) := by
  classical
  refine bdd_of_forall_coeff fun t ht i => ?_
  rw [coeff_monomial] at ht
  split_ifs at ht with e
  · exact e ▸ h i
  · exact absurd rfl ht

/-! ### A linear map defined on monomials -/

/-- The linear map sending the monomial `x ^ s` to `f s`. -/
noncomputable def monoLin (f : (Fin d →₀ ℕ) → MvPolynomial (Fin d) ℤ) :
    MvPolynomial (Fin d) ℤ →ₗ[ℤ] MvPolynomial (Fin d) ℤ :=
  (basisMonomials (Fin d) ℤ).constr ℤ f

theorem monoLin_monomial (f : (Fin d →₀ ℕ) → MvPolynomial (Fin d) ℤ) (s : Fin d →₀ ℕ) (c : ℤ) :
    monoLin f (monomial s c) = c • f s := by
  have h : monomial s c = c • basisMonomials (Fin d) ℤ s := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, monoLin, Module.Basis.constr_basis]

/-! ### Reversal of the coordinates in `S` -/

/-- The exponent `s` with the coordinates in `S` replaced by `a - s i`. -/
noncomputable def flip (S : Finset (Fin d)) (a : ℕ) (s : Fin d →₀ ℕ) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => if i ∈ S then a - s i else s i

theorem flip_apply (S : Finset (Fin d)) (a : ℕ) (s : Fin d →₀ ℕ) (i : Fin d) :
    flip S a s i = if i ∈ S then a - s i else s i := rfl

/-- `rev S a P` is `x_S ^ a * P(x_S⁻¹)`, for `P` of degree at most `a` in each variable. -/
noncomputable def rev (S : Finset (Fin d)) (a : ℕ) :
    MvPolynomial (Fin d) ℤ →ₗ[ℤ] MvPolynomial (Fin d) ℤ :=
  monoLin fun s => monomial (flip S a s) 1

theorem rev_monomial (S : Finset (Fin d)) (a : ℕ) (s : Fin d →₀ ℕ) (c : ℤ) :
    rev S a (monomial s c) = monomial (flip S a s) c := by
  rw [rev, monoLin_monomial, smul_monomial, smul_eq_mul, mul_one]

theorem rev_C_mul (S : Finset (Fin d)) (a : ℕ) (c : ℤ) (P : MvPolynomial (Fin d) ℤ) :
    rev S a (C c * P) = C c * rev S a P := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]

/-- Induction over the monomials of a polynomial satisfying a degree bound. -/
theorem Bdd.induction {a : ℕ} {motive : MvPolynomial (Fin d) ℤ → Prop} {P : MvPolynomial (Fin d) ℤ}
    (hP : Bdd a P) (mono : ∀ s c, (∀ i, s i ≤ a) → motive (monomial s c))
    (sum : ∀ (t : Finset (Fin d →₀ ℕ)) (F : (Fin d →₀ ℕ) → MvPolynomial (Fin d) ℤ),
      (∀ s ∈ t, motive (F s)) → motive (∑ s ∈ t, F s)) : motive P := by
  rw [P.as_sum]
  exact sum _ _ fun s hs => mono s _ fun i => hP.le_of_mem hs i

theorem Bdd.rev {a : ℕ} {P : MvPolynomial (Fin d) ℤ} (hP : Bdd a P) (S : Finset (Fin d)) :
    Bdd a (SignedTables.rev S a P) := by
  refine hP.induction (motive := fun P => Bdd a (SignedTables.rev S a P)) (fun s c hs => ?_)
    (fun t F h => ?_)
  · rw [rev_monomial]
    refine bdd_monomial (fun i => ?_) c
    rw [flip_apply]
    split_ifs
    · exact Nat.sub_le _ _
    · exact hs i
  · rw [map_sum]
    exact Bdd.sum h

theorem rev_mul {a b : ℕ} {P Q : MvPolynomial (Fin d) ℤ} (hP : Bdd a P) (hQ : Bdd b Q)
    (S : Finset (Fin d)) : rev S (a + b) (P * Q) = rev S a P * rev S b Q := by
  refine hP.induction (motive := fun P => rev S (a + b) (P * Q) = rev S a P * rev S b Q)
    (fun s c hs => ?_) (fun t F h => ?_)
  · refine hQ.induction (motive := fun Q =>
      rev S (a + b) (monomial s c * Q) = rev S a (monomial s c) * rev S b Q)
      (fun u e hu => ?_) (fun t F h => ?_)
    · rw [monomial_mul, rev_monomial, rev_monomial, rev_monomial, monomial_mul]
      congr 2
      ext i
      simp only [Finsupp.add_apply, flip_apply]
      have := hs i
      have := hu i
      split_ifs <;> omega
    · rw [Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl h
  · rw [Finset.sum_mul, map_sum, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl h

theorem rev_one (S : Finset (Fin d)) : rev S 0 (1 : MvPolynomial (Fin d) ℤ) = 1 := by
  rw [show (1 : MvPolynomial (Fin d) ℤ) = monomial 0 1 from rfl, rev_monomial]
  congr 2
  ext i
  simp [flip_apply]

theorem rev_pow {a : ℕ} {P : MvPolynomial (Fin d) ℤ} (hP : Bdd a P) (S : Finset (Fin d)) (n : ℕ) :
    rev S (a * n) (P ^ n) = rev S a P ^ n := by
  induction n with
  | zero => simpa using rev_one S
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.mul_succ, rev_mul (hP.pow n) hP, ih]

theorem rev_rev {a : ℕ} {P : MvPolynomial (Fin d) ℤ} (hP : Bdd a P) (S : Finset (Fin d)) :
    rev S a (rev S a P) = P := by
  refine hP.induction (motive := fun P => rev S a (rev S a P) = P) (fun s c hs => ?_)
    (fun t F h => ?_)
  · rw [rev_monomial, rev_monomial]
    congr 2
    ext i
    simp only [flip_apply]
    have := hs i
    split_ifs <;> omega
  · rw [map_sum, map_sum]
    exact Finset.sum_congr rfl h

/-! ### Frobenius substitution -/

theorem Bdd.expand {a : ℕ} {P : MvPolynomial (Fin d) ℤ} (hP : Bdd a P) (p : ℕ) :
    Bdd (p * a) (MvPolynomial.expand p P) := by
  refine hP.induction (motive := fun P => Bdd (p * a) (MvPolynomial.expand p P))
    (fun s c hs => ?_) (fun t F h => ?_)
  · rw [MvPolynomial.expand_monomial]
    refine bdd_monomial (fun i => ?_) c
    exact Nat.mul_le_mul_left p (hs i)
  · rw [map_sum]
    exact Bdd.sum h

theorem rev_expand {a : ℕ} {P : MvPolynomial (Fin d) ℤ} (hP : Bdd a P) (S : Finset (Fin d))
    (p : ℕ) : rev S (p * a) (expand p P) = expand p (rev S a P) := by
  refine hP.induction (motive := fun P => rev S (p * a) (expand p P) = expand p (rev S a P))
    (fun s c _ => ?_) (fun t F h => ?_)
  · rw [MvPolynomial.expand_monomial, rev_monomial, rev_monomial, MvPolynomial.expand_monomial]
    congr 2
    ext i
    simp only [Finsupp.smul_apply, smul_eq_mul, flip_apply]
    split_ifs
    · rw [Nat.mul_sub]
    · rfl
  · simp only [map_sum]
    exact Finset.sum_congr rfl h

theorem coe_expand (p : ℕ) (hp : p ≠ 0) (P : MvPolynomial (Fin d) ℤ) :
    ((expand p P : MvPolynomial (Fin d) ℤ) : MvPowerSeries (Fin d) ℤ)
      = MvPowerSeries.expand p hp (P : MvPowerSeries (Fin d) ℤ) := by
  induction P using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [MvPolynomial.expand_monomial, MvPolynomial.coe_monomial, MvPolynomial.coe_monomial, MvPowerSeries.expand_monomial]
  | add a b ha hb => rw [map_add, MvPolynomial.coe_add, MvPolynomial.coe_add, map_add, ha, hb]

/-- The Frobenius error `E = (D(x ^ p) - D(x) ^ p) / p` is integral. -/
theorem exists_frobErr {p : ℕ} (hp : p.Prime) (D : MvPolynomial (Fin d) ℤ) :
    ∃ E : MvPolynomial (Fin d) ℤ, expand p D - D ^ p = C (p : ℤ) * E := by
  have : Fact p.Prime := ⟨hp⟩
  refine (C_dvd_iff_zmod p _).mpr ?_
  rw [map_sub, map_pow, map_expand, expand_zmod, sub_self]

theorem bdd_frobErr {p : ℕ} (hp : p ≠ 0) {D E : MvPolynomial (Fin d) ℤ} (hD : Bdd 1 D)
    (hE : expand p D - D ^ p = C (p : ℤ) * E) : Bdd p E := by
  have h1 : Bdd p (expand p D - D ^ p) := by
    intro i
    refine (degreeOf_sub_le i _ _).trans (max_le ?_ ?_)
    · simpa using hD.expand p i
    · simpa using hD.pow p i
  refine bdd_of_forall_coeff fun s hs i => h1.le_of_mem ?_ i
  rw [hE, mem_support_iff, coeff_C_mul]
  exact mul_ne_zero (by exact_mod_cast hp) hs

theorem frobErr_rev {p : ℕ} (hp : p ≠ 0) (S : Finset (Fin d)) {D E E' : MvPolynomial (Fin d) ℤ}
    (hD : Bdd 1 D) (hE : expand p D - D ^ p = C (p : ℤ) * E)
    (hE' : expand p (rev S 1 D) - (rev S 1 D) ^ p = C (p : ℤ) * E') : E' = rev S p E := by
  have h1 : rev S p (expand p D) = expand p (rev S 1 D) := by
    simpa using rev_expand hD S p
  have h2 : rev S p (D ^ p) = rev S 1 D ^ p := by
    simpa using rev_pow hD S p
  have h : C (p : ℤ) * E' = C (p : ℤ) * rev S p E := by
    rw [← hE', ← rev_C_mul, ← hE, map_sub, h1, h2]
  exact mul_left_cancel₀ (by rw [Ne, C_eq_zero]; exact_mod_cast hp) h

/-! ### The Cartier operator -/

/-- The exponent `s / p`. -/
noncomputable def quo (p : ℕ) (s : Fin d →₀ ℕ) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => s i / p

/-- Cartier extraction on polynomials: keep the exponents divisible by `p` and divide them. -/
noncomputable def cart (p : ℕ) : MvPolynomial (Fin d) ℤ →ₗ[ℤ] MvPolynomial (Fin d) ℤ :=
  monoLin fun s => if ∀ i, p ∣ s i then monomial (quo p s) 1 else 0

theorem cart_monomial (p : ℕ) (s : Fin d →₀ ℕ) (c : ℤ) :
    cart p (monomial s c) = if ∀ i, p ∣ s i then monomial (quo p s) c else 0 := by
  rw [cart, monoLin_monomial]
  split_ifs
  · rw [smul_monomial, smul_eq_mul, mul_one]
  · exact smul_zero c

theorem coeff_cart {p : ℕ} (hp : p ≠ 0) (P : MvPolynomial (Fin d) ℤ) (t : Fin d →₀ ℕ) :
    coeff t (cart p P) = coeff (p • t) P := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [cart_monomial, coeff_monomial]
    by_cases h : s = p • t
    · subst h
      have h1 : ∀ i, p ∣ (p • t) i := fun i => dvd_mul_right _ _
      have h2 : quo p (p • t) = t := by
        ext i
        exact Nat.mul_div_cancel_left (t i) (Nat.pos_of_ne_zero hp)
      rw [if_pos h1, if_pos rfl, coeff_monomial, if_pos h2]
    · rw [if_neg h]
      split_ifs with hd
      · rw [coeff_monomial, if_neg]
        intro e
        refine h ?_
        ext i
        rw [← e]
        exact (Nat.mul_div_cancel' (hd i)).symm
      · exact coeff_zero t
  | add a b ha hb => rw [map_add, coeff_add, coeff_add, ha, hb]

theorem Bdd.cart {p q : ℕ} (hp : p ≠ 0) {U : MvPolynomial (Fin d) ℤ} (hU : Bdd (p * q) U) :
    Bdd q (SignedTables.cart p U) := by
  refine bdd_of_forall_coeff fun t ht i => ?_
  rw [coeff_cart hp] at ht
  exact Nat.le_of_mul_le_mul_left (hU.le_of_mem (mem_support_iff.mpr ht) i)
    (Nat.pos_of_ne_zero hp)

/-- Cartier extraction commutes with reversal. -/
theorem cart_rev {p q : ℕ} (hp : p ≠ 0) {U : MvPolynomial (Fin d) ℤ} (hU : Bdd (p * q) U)
    (S : Finset (Fin d)) : cart p (rev S (p * q) U) = rev S q (cart p U) := by
  refine hU.induction (motive := fun U => cart p (rev S (p * q) U) = rev S q (cart p U))
    (fun s c hs => ?_) (fun t F h => ?_)
  · rw [rev_monomial, cart_monomial, cart_monomial]
    have hiff : (∀ i, p ∣ flip S (p * q) s i) ↔ ∀ i, p ∣ s i := by
      refine forall_congr' fun i => ?_
      rw [flip_apply]
      split_ifs
      · exact (Nat.dvd_sub_iff_right (hs i) (dvd_mul_right p q))
      · rfl
    by_cases h : ∀ i, p ∣ s i
    · rw [if_pos (hiff.mpr h), if_pos h, rev_monomial]
      congr 2
      ext i
      change flip S (p * q) s i / p = flip S q (quo p s) i
      rw [flip_apply, flip_apply]
      split_ifs
      · change (p * q - s i) / p = q - s i / p
        obtain ⟨k, hk⟩ := h i
        rw [hk, ← Nat.mul_sub, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp),
          Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp)]
      · rfl
    · rw [if_neg (mt hiff.mp h), if_neg h, map_zero]
  · simp only [map_sum]
    exact Finset.sum_congr rfl h

/-- Cartier extraction on power series. -/
noncomputable def cartS (p : ℕ) (F : MvPowerSeries (Fin d) ℤ) : MvPowerSeries (Fin d) ℤ :=
  fun n => MvPowerSeries.coeff (p • n) F

theorem coeff_cartS (p : ℕ) (F : MvPowerSeries (Fin d) ℤ) (n : Fin d →₀ ℕ) :
    MvPowerSeries.coeff n (cartS p F) = MvPowerSeries.coeff (p • n) F := rfl

theorem cartS_sub (p : ℕ) (F G : MvPowerSeries (Fin d) ℤ) :
    cartS p (F - G) = cartS p F - cartS p G := by
  ext n
  simp only [map_sub, coeff_cartS]

theorem cartS_sum {ι : Type*} (p : ℕ) (s : Finset ι) (F : ι → MvPowerSeries (Fin d) ℤ) :
    cartS p (∑ k ∈ s, F k) = ∑ k ∈ s, cartS p (F k) := by
  ext n
  simp only [map_sum, coeff_cartS]

theorem cartS_C_mul (p : ℕ) (c : ℤ) (F : MvPowerSeries (Fin d) ℤ) :
    cartS p (MvPowerSeries.C c * F) = MvPowerSeries.C c * cartS p F := by
  ext n
  simp only [MvPowerSeries.coeff_C_mul, coeff_cartS]

theorem coe_cart {p : ℕ} (hp : p ≠ 0) (P : MvPolynomial (Fin d) ℤ) :
    ((cart p P : MvPolynomial (Fin d) ℤ) : MvPowerSeries (Fin d) ℤ)
      = cartS p (P : MvPowerSeries (Fin d) ℤ) := by
  ext n
  rw [coeff_cartS, MvPolynomial.coeff_coe, MvPolynomial.coeff_coe, coeff_cart hp]

theorem coeff_iterate_cartS (p k : ℕ) (F : MvPowerSeries (Fin d) ℤ) (n : Fin d →₀ ℕ) :
    MvPowerSeries.coeff n ((cartS p)^[k] F) = MvPowerSeries.coeff (p ^ k • n) F := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', coeff_cartS, ih, smul_smul, ← pow_succ]

/-- `C_p (F * H(x ^ p)) = C_p (F) * H`. -/
theorem cartS_mul_expand {p : ℕ} (hp : p ≠ 0) (F H : MvPowerSeries (Fin d) ℤ) :
    cartS p (F * MvPowerSeries.expand p hp H) = cartS p F * H := by
  classical
  ext n
  rw [coeff_cartS, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  symm
  have inj : Set.InjOn (fun x : (Fin d →₀ ℕ) × (Fin d →₀ ℕ) => (p • x.1, p • x.2))
      (Finset.HasAntidiagonal.antidiagonal n) := by
    intro a _ b _ h
    rw [Prod.mk.injEq] at h
    exact Prod.ext ((nsmul_right_inj hp).mp h.1) ((nsmul_right_inj hp).mp h.2)
  have e : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
        MvPowerSeries.coeff x.1 (cartS p F) * MvPowerSeries.coeff x.2 H
      = ∑ y ∈ (Finset.HasAntidiagonal.antidiagonal n).image (fun x => (p • x.1, p • x.2)),
        MvPowerSeries.coeff y.1 F * MvPowerSeries.coeff y.2 (MvPowerSeries.expand p hp H) := by
    rw [Finset.sum_image inj]
    exact Finset.sum_congr rfl fun x _ => by
      rw [coeff_cartS, MvPowerSeries.coeff_expand_smul]
  rw [e]
  refine Finset.sum_subset ?_ ?_
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
    rw [← smul_add, hx]
  · intro y hy hny
    by_cases h : ∀ i, p ∣ y.2 i
    · refine absurd (Finset.mem_image.mpr ?_) hny
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hy
      have h2 : p • quo p y.2 = y.2 := by
        ext i
        exact Nat.mul_div_cancel' (h i)
      have h1 : ∀ i, p ∣ y.1 i := by
        intro i
        have := DFunLike.congr_fun hy i
        rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
        exact (Nat.dvd_add_left (h i)).mp (this ▸ dvd_mul_right p (n i))
      have h3 : p • quo p y.1 = y.1 := by
        ext i
        exact Nat.mul_div_cancel' (h1 i)
      refine ⟨(quo p y.1, quo p y.2), Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_, Prod.ext h3 h2⟩
      refine (nsmul_right_inj hp).mp ?_
      rw [smul_add, h3, h2, hy]
    · obtain ⟨i, hi⟩ := not_forall.mp h
      rw [MvPowerSeries.coeff_expand_of_not_dvd p hp H hi, mul_zero]

/-! ### Congruences modulo `p ^ h` -/

theorem pow_dvd_series_iff (p h : ℕ) (F : MvPowerSeries (Fin d) ℤ) :
    (p : MvPowerSeries (Fin d) ℤ) ^ h ∣ F ↔ ∀ n, (p : ℤ) ^ h ∣ MvPowerSeries.coeff n F := by
  have e : (p : MvPowerSeries (Fin d) ℤ) ^ h = MvPowerSeries.C ((p : ℤ) ^ h) := by
    rw [map_pow, map_natCast]
  rw [e]
  constructor
  · rintro ⟨G, rfl⟩ n
    rw [MvPowerSeries.coeff_C_mul]
    exact dvd_mul_right _ _
  · intro H
    let G : MvPowerSeries (Fin d) ℤ := fun n => MvPowerSeries.coeff n F / (p : ℤ) ^ h
    refine ⟨G, ?_⟩
    ext n
    rw [MvPowerSeries.coeff_C_mul]
    exact (Int.mul_ediv_cancel' (H n)).symm

theorem pow_dvd_cartS {p h : ℕ} (_hp : p ≠ 0) {F : MvPowerSeries (Fin d) ℤ}
    (H : (p : MvPowerSeries (Fin d) ℤ) ^ h ∣ F) : (p : MvPowerSeries (Fin d) ℤ) ^ h ∣ cartS p F := by
  rw [pow_dvd_series_iff] at H ⊢
  exact fun n => H (p • n)

/-- The truncated negative binomial series `(1 - y) ^ (-a)`. -/
def negBinom {R : Type*} [CommRing R] (a h : ℕ) (y : R) : R :=
  ∑ l ∈ range h, ((a + l - 1).choose l : R) * y ^ l

theorem negBinom_zero {R : Type*} [CommRing R] (h : ℕ) (hh : 1 ≤ h) (y : R) :
    negBinom 0 h y = 1 := by
  unfold negBinom
  rw [Finset.sum_eq_single 0]
  · simp
  · intro l _ hl
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  · intro h0
    exact absurd (Finset.mem_range.mpr hh) h0

theorem one_sub_mul_negBinom {R : Type*} [CommRing R] (a h : ℕ) (y : R) :
    (1 - y) * negBinom (a + 1) (h + 1) y
      = negBinom a (h + 1) y - ((a + h).choose h : R) * y ^ (h + 1) := by
  induction h with
  | zero => simp [negBinom]
  | succ h ih =>
    have e1 : negBinom (a + 1) (h + 1 + 1) y = negBinom (a + 1) (h + 1) y
        + ((a + h + 1).choose (h + 1) : R) * y ^ (h + 1) := by
      unfold negBinom
      rw [Finset.sum_range_succ, show a + 1 + (h + 1) - 1 = a + h + 1 by omega]
    have e2 : negBinom a (h + 1 + 1) y = negBinom a (h + 1) y
        + ((a + h).choose (h + 1) : R) * y ^ (h + 1) := by
      unfold negBinom
      rw [Finset.sum_range_succ, show a + (h + 1) - 1 = a + h by omega]
    have pascal : (a + h + 1).choose (h + 1) = (a + h).choose h + (a + h).choose (h + 1) :=
      Nat.choose_succ_succ _ _
    rw [e1, e2, mul_add, ih, show a + (h + 1) = a + h + 1 by omega, pascal, Nat.cast_add]
    ring

theorem pow_dvd_one_sub_pow_mul_negBinom {R : Type*} [CommRing R] (a h : ℕ) (hh : 1 ≤ h) (y : R) :
    y ^ h ∣ (1 - y) ^ a * negBinom a h y - 1 := by
  induction a with
  | zero => simp [negBinom_zero h hh]
  | succ a ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
    have e : (1 - y) ^ (a + 1) * negBinom (a + 1) (k + 1) y - 1
        = ((1 - y) ^ a * negBinom a (k + 1) y - 1)
          - (1 - y) ^ a * ((a + k).choose k : R) * y ^ (k + 1) := by
      rw [pow_succ, mul_assoc, one_sub_mul_negBinom]
      ring
    rw [e]
    exact dvd_sub ih (dvd_mul_left _ _)

/-! ### One Cartier step on a representation `(P, a)` -/

/-- The numerator after one step; the new denominator exponent is `a + (h - 1)`. -/
noncomputable def stepNum (p h : ℕ) (D E : MvPolynomial (Fin d) ℤ) (a : ℕ)
    (P : MvPolynomial (Fin d) ℤ) : MvPolynomial (Fin d) ℤ :=
  ∑ l ∈ range h, C ((p : ℤ) ^ l * ((a + l - 1).choose l : ℤ))
    * cart p (P * D ^ (a * (p - 1)) * E ^ l) * D ^ (h - 1 - l)

noncomputable def step (p h : ℕ) (D E : MvPolynomial (Fin d) ℤ)
    (x : MvPolynomial (Fin d) ℤ × ℕ) : MvPolynomial (Fin d) ℤ × ℕ :=
  (stepNum p h D E x.2 x.1, x.2 + (h - 1))

/-- The power series `P / D ^ a`, where `G = 1 / D`. -/
noncomputable def val (G : MvPowerSeries (Fin d) ℤ) (x : MvPolynomial (Fin d) ℤ × ℕ) : MvPowerSeries (Fin d) ℤ :=
  (x.1 : MvPowerSeries (Fin d) ℤ) * G ^ x.2

theorem coe_C_int (c : ℤ) :
    ((C c : MvPolynomial (Fin d) ℤ) : MvPowerSeries (Fin d) ℤ) = MvPowerSeries.C c :=
  MvPolynomial.coe_C c

/-- The finite Cartier formula modulo `p ^ h`. -/
theorem step_cong {p h : ℕ} (hp : p.Prime) (hh : 1 ≤ h) {D E : MvPolynomial (Fin d) ℤ}
    (hE : expand p D - D ^ p = C (p : ℤ) * E) {G : MvPowerSeries (Fin d) ℤ}
    (hG : G * (D : MvPowerSeries (Fin d) ℤ) = 1) (x : MvPolynomial (Fin d) ℤ × ℕ) :
    (p : MvPowerSeries (Fin d) ℤ) ^ h ∣ cartS p (val G x) - val G (step p h D E x) := by
  obtain ⟨P, a⟩ := x
  have hp0 : p ≠ 0 := hp.ne_zero
  set Ds : MvPowerSeries (Fin d) ℤ := (D : MvPowerSeries (Fin d) ℤ) with hDs
  set Es : MvPowerSeries (Fin d) ℤ := (E : MvPowerSeries (Fin d) ℤ) with hEs
  set Gp : MvPowerSeries (Fin d) ℤ := MvPowerSeries.expand p hp0 G with hGp
  set Dp : MvPowerSeries (Fin d) ℤ := MvPowerSeries.expand p hp0 Ds with hDp
  have hDG : Dp * Gp = 1 := by
    rw [hDp, hGp, ← map_mul, mul_comm, hG, map_one]
  have hE' : Dp - Ds ^ p = (p : MvPowerSeries (Fin d) ℤ) * Es := by
    have := congrArg (coeToMvPowerSeries.ringHom (σ := Fin d) (R := ℤ)) hE
    simp only [map_sub, map_pow, map_mul, coeToMvPowerSeries.ringHom_apply, coe_expand p hp0,
      map_natCast] at this
    exact this
  set y : MvPowerSeries (Fin d) ℤ := (p : MvPowerSeries (Fin d) ℤ) * Es * Gp with hy
  have h1y : 1 - y = Ds ^ p * Gp := by
    rw [hy, ← hE', sub_mul, hDG]
    ring
  have hGpow : G ^ p * (1 - y) = Gp := by
    rw [h1y, ← mul_assoc, ← mul_pow, hG, one_pow, one_mul]
  have hGsplit : G = Ds ^ (p - 1) * G ^ p := by
    have hp1 : p = p - 1 + 1 := by
      have := hp.pos
      omega
    calc G = (G * Ds) ^ (p - 1) * G := by rw [hG, one_pow, one_mul]
      _ = Ds ^ (p - 1) * G ^ (p - 1 + 1) := by ring
      _ = Ds ^ (p - 1) * G ^ p := by rw [← hp1]
  set T : MvPowerSeries (Fin d) ℤ := negBinom a h y with hT
  -- the series before extraction agrees with the truncated expansion
  have main : (p : MvPowerSeries (Fin d) ℤ) ^ h
      ∣ (P : MvPowerSeries (Fin d) ℤ) * G ^ a
        - (P : MvPowerSeries (Fin d) ℤ) * Ds ^ (a * (p - 1)) * Gp ^ a * T := by
    have h2 : Gp ^ a * T = (G ^ p) ^ a * ((1 - y) ^ a * T) := by
      rw [← hGpow, mul_pow, mul_assoc]
    have h3 : G ^ a = Ds ^ (a * (p - 1)) * (G ^ p) ^ a := by
      conv_lhs => rw [hGsplit]
      rw [mul_pow, ← pow_mul, mul_comm (p - 1)]
    have h4 : (P : MvPowerSeries (Fin d) ℤ) * G ^ a
          - (P : MvPowerSeries (Fin d) ℤ) * Ds ^ (a * (p - 1)) * Gp ^ a * T
        = -((P : MvPowerSeries (Fin d) ℤ) * Ds ^ (a * (p - 1)) * (G ^ p) ^ a
            * ((1 - y) ^ a * T - 1)) := by
      rw [h3, mul_assoc ((P : MvPowerSeries (Fin d) ℤ) * Ds ^ (a * (p - 1))) (Gp ^ a) T, h2]
      ring
    rw [h4, dvd_neg]
    refine dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd ?_ h).trans
      (pow_dvd_one_sub_pow_mul_negBinom a h hh y)) _
    rw [hy, mul_assoc]
    exact dvd_mul_right _ _
  -- extraction of the truncated expansion is the value of the new representation
  have extract : cartS p ((P : MvPowerSeries (Fin d) ℤ) * Ds ^ (a * (p - 1)) * Gp ^ a * T)
      = val G (step p h D E (P, a)) := by
    have e1 : (P : MvPowerSeries (Fin d) ℤ) * Ds ^ (a * (p - 1)) * Gp ^ a * T
        = ∑ l ∈ range h, MvPowerSeries.C ((p : ℤ) ^ l * ((a + l - 1).choose l : ℤ))
          * (((P * D ^ (a * (p - 1)) * E ^ l : MvPolynomial (Fin d) ℤ) :
                MvPowerSeries (Fin d) ℤ) * MvPowerSeries.expand p hp0 (G ^ (a + l))) := by
      rw [hT, negBinom, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [MvPolynomial.coe_mul, MvPolynomial.coe_mul, MvPolynomial.coe_pow, MvPolynomial.coe_pow, ← hDs, ← hEs, map_pow (MvPowerSeries.expand p hp0),
        ← hGp, map_mul, map_pow, map_natCast, map_natCast, hy, pow_add]
      ring
    have e2 : val G (step p h D E (P, a))
        = ∑ l ∈ range h, MvPowerSeries.C ((p : ℤ) ^ l * ((a + l - 1).choose l : ℤ))
          * (cartS p ((P * D ^ (a * (p - 1)) * E ^ l : MvPolynomial (Fin d) ℤ) :
                MvPowerSeries (Fin d) ℤ) * G ^ (a + l)) := by
      unfold val step stepNum
      rw [← coeToMvPowerSeries.ringHom_apply, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [Finset.mem_range] at hl
      have hcancel : Ds ^ (h - 1 - l) * G ^ (a + (h - 1)) = G ^ (a + l) := by
        rw [show a + (h - 1) = (a + l) + (h - 1 - l) by omega, pow_add, mul_left_comm,
          ← mul_pow, mul_comm Ds, hG, one_pow, mul_one]
      simp only [map_mul, map_pow, coeToMvPowerSeries.ringHom_apply, coe_C_int, coe_cart hp0,
        ← hDs]
      rw [← hcancel]
      ring
    rw [e1, e2, cartS_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [cartS_C_mul, cartS_mul_expand]
  have := pow_dvd_cartS hp0 main
  rw [cartS_sub, extract] at this
  exact this

theorem iterate_cong {p h : ℕ} (hp : p.Prime) (hh : 1 ≤ h) {D E : MvPolynomial (Fin d) ℤ}
    (hE : expand p D - D ^ p = C (p : ℤ) * E) {G : MvPowerSeries (Fin d) ℤ}
    (hG : G * (D : MvPowerSeries (Fin d) ℤ) = 1) (x : MvPolynomial (Fin d) ℤ × ℕ) (k : ℕ) :
    (p : MvPowerSeries (Fin d) ℤ) ^ h
      ∣ (cartS p)^[k] (val G x) - val G ((step p h D E)^[k] x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := pow_dvd_cartS hp.ne_zero ih
    rw [cartS_sub] at h1
    have h2 := step_cong hp hh hE hG ((step p h D E)^[k] x)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simpa using dvd_add h1 h2

theorem iterate_snd (p h : ℕ) (D E : MvPolynomial (Fin d) ℤ) (x : MvPolynomial (Fin d) ℤ × ℕ)
    (k : ℕ) : ((step p h D E)^[k] x).2 = x.2 + k * (h - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change ((step p h D E)^[k] x).2 + (h - 1) = _
    rw [ih, Nat.succ_mul, add_assoc]

/-! ### Degree bounds and covariance -/

section Covariance

variable {p h : ℕ} {D E : MvPolynomial (Fin d) ℤ}

theorem bdd_extractArg (hp : p ≠ 0) (hD : Bdd 1 D) (hE : Bdd p E) {a : ℕ}
    {P : MvPolynomial (Fin d) ℤ} (hP : Bdd a P) (l : ℕ) :
    Bdd (p * (a + l)) (P * D ^ (a * (p - 1)) * E ^ l) := by
  refine ((hP.mul (hD.pow (a * (p - 1)))).mul (hE.pow l)).mono (le_of_eq ?_)
  have : a + a * (p - 1) = p * a := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
    rw [Nat.succ_sub_one, Nat.succ_mul, mul_comm a, add_comm]
  rw [one_mul, this, mul_add]

theorem bdd_stepNum (hp : p ≠ 0) (hD : Bdd 1 D) (hE : Bdd p E) {a : ℕ}
    {P : MvPolynomial (Fin d) ℤ} (hP : Bdd a P) : Bdd (a + (h - 1)) (stepNum p h D E a P) := by
  refine Bdd.sum fun l hl => ?_
  rw [Finset.mem_range] at hl
  refine ((((bdd_extractArg hp hD hE hP l).cart hp).C_mul _).mul (hD.pow (h - 1 - l))).mono ?_
  omega

theorem rev_stepNum (hp : p ≠ 0) (S : Finset (Fin d)) (hD : Bdd 1 D) (hE : Bdd p E) {a : ℕ}
    {P : MvPolynomial (Fin d) ℤ} (hP : Bdd a P) :
    stepNum p h (rev S 1 D) (rev S p E) a (rev S a P)
      = rev S (a + (h - 1)) (stepNum p h D E a P) := by
  unfold stepNum
  rw [map_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_range] at hl
  have hQ := bdd_extractArg hp hD hE hP l
  have hDl : Bdd (h - 1 - l) (D ^ (h - 1 - l)) := by simpa using hD.pow (h - 1 - l)
  have e1 : rev S (p * (a + l)) (P * D ^ (a * (p - 1)) * E ^ l)
      = rev S a P * rev S 1 D ^ (a * (p - 1)) * rev S p E ^ l := by
    have hDa : Bdd (a * (p - 1)) (D ^ (a * (p - 1))) := by simpa using hD.pow (a * (p - 1))
    have hsum : p * (a + l) = a + a * (p - 1) + p * l := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
      rw [Nat.succ_sub_one, mul_add, Nat.succ_mul k a, mul_comm a, add_comm (k * a)]
    have hr1 : rev S (a * (p - 1)) (D ^ (a * (p - 1))) = rev S 1 D ^ (a * (p - 1)) := by
      simpa using rev_pow hD S (a * (p - 1))
    rw [hsum, rev_mul (hP.mul hDa) (hE.pow l), rev_mul hP hDa, hr1, rev_pow hE]
  have e2 : rev S (h - 1 - l) (D ^ (h - 1 - l)) = rev S 1 D ^ (h - 1 - l) := by
    simpa using rev_pow hD S (h - 1 - l)
  have hc := ((hQ.cart hp).C_mul ((p : ℤ) ^ l * ((a + l - 1).choose l : ℤ)))
  rw [show a + (h - 1) = (a + l) + (h - 1 - l) by omega, rev_mul hc hDl, rev_C_mul,
    ← cart_rev hp hQ, e1, e2]

theorem bdd_iterate (hp : p ≠ 0) (hD : Bdd 1 D) (hE : Bdd p E) {x : MvPolynomial (Fin d) ℤ × ℕ}
    (hx : Bdd x.2 x.1) (k : ℕ) :
    Bdd ((step p h D E)^[k] x).2 ((step p h D E)^[k] x).1 := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact bdd_stepNum hp hD hE ih

/-- The representation at the reversed corner. -/
noncomputable def partner (S : Finset (Fin d)) (x : MvPolynomial (Fin d) ℤ × ℕ) :
    MvPolynomial (Fin d) ℤ × ℕ :=
  (rev S x.2 x.1, x.2)

theorem iterate_partner (hp : p ≠ 0) (S : Finset (Fin d)) (hD : Bdd 1 D) (hE : Bdd p E)
    {x : MvPolynomial (Fin d) ℤ × ℕ} (hx : Bdd x.2 x.1) (k : ℕ) :
    (step p h (rev S 1 D) (rev S p E))^[k] (partner S x)
      = partner S ((step p h D E)^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact Prod.ext (rev_stepNum hp S hD hE (bdd_iterate hp hD hE hx k)) rfl

end Covariance

/-! ### Transfer of a zero congruence between corners -/

/-- If the difference of two Cartier iterates of `P / D ^ a` vanishes modulo `p ^ h` at the
reversed corner, then it vanishes modulo `p ^ h` at the original corner. -/
theorem cartier_transport {p h : ℕ} (hp : p.Prime) (hh : 1 ≤ h) (S : Finset (Fin d))
    {D : MvPolynomial (Fin d) ℤ} (hD : Bdd 1 D) {G G' : MvPowerSeries (Fin d) ℤ}
    (hG : G * (D : MvPowerSeries (Fin d) ℤ) = 1)
    (hG' : G' * ((rev S 1 D : MvPolynomial (Fin d) ℤ) : MvPowerSeries (Fin d) ℤ) = 1)
    {a : ℕ} {P : MvPolynomial (Fin d) ℤ} (hP : Bdd a P) {j k : ℕ} (hkj : k ≤ j)
    (hz : (p : MvPowerSeries (Fin d) ℤ) ^ h
      ∣ (cartS p)^[j] (val G' (rev S a P, a)) - (cartS p)^[k] (val G' (rev S a P, a))) :
    (p : MvPowerSeries (Fin d) ℤ) ^ h
      ∣ (cartS p)^[j] (val G (P, a)) - (cartS p)^[k] (val G (P, a)) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  obtain ⟨E, hE⟩ := exists_frobErr hp D
  obtain ⟨E', hE'⟩ := exists_frobErr hp (rev S 1 D)
  have bE : Bdd p E := bdd_frobErr hp0 hD hE
  have eE : E' = rev S p E := frobErr_rev hp0 S hD hE hE'
  subst eE
  set xj := (step p h D E)^[j] (P, a) with hxj
  set xk := (step p h D E)^[k] (P, a) with hxk
  have bj : Bdd xj.2 xj.1 := bdd_iterate hp0 hD bE (x := (P, a)) hP j
  have bk : Bdd xk.2 xk.1 := bdd_iterate hp0 hD bE (x := (P, a)) hP k
  set e := (j - k) * (h - 1) with he
  have hM : xj.2 = xk.2 + e := by
    rw [hxj, hxk, iterate_snd, iterate_snd, he, add_assoc, ← add_mul, Nat.add_sub_cancel' hkj]
  have bDe : Bdd e (D ^ e) := by simpa using hD.pow e
  set R := xj.1 - xk.1 * D ^ e with hR
  have bR : Bdd xj.2 R := by
    intro i
    refine (degreeOf_sub_le i _ _).trans (max_le (bj i) ?_)
    rw [hM]
    exact bk.mul bDe i
  -- the difference at the original corner, over the common denominator
  have orig : val G xj - val G xk = (R : MvPowerSeries (Fin d) ℤ) * G ^ xj.2 := by
    have : ((D : MvPowerSeries (Fin d) ℤ)) ^ e * G ^ xj.2 = G ^ xk.2 := by
      rw [hM, pow_add, mul_left_comm, ← mul_pow, mul_comm _ G, hG, one_pow, mul_one]
    unfold val
    rw [hR, ← coeToMvPowerSeries.ringHom_apply (xj.1 - xk.1 * D ^ e), map_sub, map_mul, map_pow]
    simp only [coeToMvPowerSeries.ringHom_apply]
    rw [sub_mul, mul_assoc, this]
  -- and at the reversed corner
  have corner : val G' (partner S xj) - val G' (partner S xk)
      = ((rev S xj.2 R : MvPolynomial (Fin d) ℤ) : MvPowerSeries (Fin d) ℤ) * G' ^ xj.2 := by
    have hrev : rev S xj.2 R = rev S xj.2 xj.1 - rev S xk.2 xk.1 * rev S 1 D ^ e := by
      have h1 : rev S xj.2 (xk.1 * D ^ e) = rev S xk.2 xk.1 * rev S 1 D ^ e := by
        have h2 : rev S e (D ^ e) = rev S 1 D ^ e := by simpa using rev_pow hD S e
        rw [hM, rev_mul bk bDe, h2]
      rw [hR, map_sub, h1]
    have : ((rev S 1 D : MvPolynomial (Fin d) ℤ) : MvPowerSeries (Fin d) ℤ) ^ e * G' ^ xj.2
        = G' ^ xk.2 := by
      rw [hM, pow_add, mul_left_comm, ← mul_pow, mul_comm _ G', hG', one_pow, mul_one]
    unfold val partner
    rw [hrev, ← coeToMvPowerSeries.ringHom_apply
      (rev S xj.2 xj.1 - rev S xk.2 xk.1 * rev S 1 D ^ e), map_sub, map_mul, map_pow]
    simp only [coeToMvPowerSeries.ringHom_apply]
    rw [sub_mul, mul_assoc, this]
  have cj := iterate_cong hp hh hE' hG' (partner S (P, a)) j
  have ck := iterate_cong hp hh hE' hG' (partner S (P, a)) k
  rw [iterate_partner hp0 S hD bE (x := (P, a)) hP, ← hxj] at cj
  rw [iterate_partner hp0 S hD bE (x := (P, a)) hP, ← hxk] at ck
  have h1 : (p : MvPowerSeries (Fin d) ℤ) ^ h
      ∣ val G' (partner S xj) - val G' (partner S xk) := by
    have hv : val G' (rev S a P, a) = val G' (partner S (P, a)) := rfl
    rw [hv] at hz
    have := dvd_add (dvd_sub hz cj) ck
    have eq : ∀ u v w z : MvPowerSeries (Fin d) ℤ, u - v - (u - w) + (v - z) = w - z :=
      fun u v w z => by ring
    rwa [eq] at this
  rw [corner] at h1
  -- clear the denominator and undo the reversal
  have h2 : (p : MvPowerSeries (Fin d) ℤ) ^ h
      ∣ ((rev S xj.2 R : MvPolynomial (Fin d) ℤ) : MvPowerSeries (Fin d) ℤ) := by
    have := dvd_mul_of_dvd_left h1
      (((rev S 1 D : MvPolynomial (Fin d) ℤ) : MvPowerSeries (Fin d) ℤ) ^ xj.2)
    rwa [mul_assoc, ← mul_pow, hG', one_pow, mul_one] at this
  have h3 : C ((p : ℤ) ^ h) ∣ rev S xj.2 R := by
    rw [C_dvd_iff_dvd_coeff]
    intro n
    rw [← MvPolynomial.coeff_coe]
    exact (pow_dvd_series_iff p h _).mp h2 n
  have h4 : C ((p : ℤ) ^ h) ∣ R := by
    obtain ⟨Q, hQ⟩ := h3
    have := congrArg (rev S xj.2) hQ
    rw [rev_rev bR, rev_C_mul] at this
    exact ⟨_, this⟩
  have h5 : (p : MvPowerSeries (Fin d) ℤ) ^ h ∣ (R : MvPowerSeries (Fin d) ℤ) := by
    obtain ⟨Q, hQ⟩ := h4
    refine ⟨(Q : MvPowerSeries (Fin d) ℤ), ?_⟩
    rw [hQ, MvPolynomial.coe_mul, coe_C_int, map_pow, map_natCast]
  have h6 : (p : MvPowerSeries (Fin d) ℤ) ^ h ∣ val G xj - val G xk := by
    rw [orig]
    exact dvd_mul_of_dvd_left h5 _
  have oj := iterate_cong hp hh hE hG (P, a) j
  have ok := iterate_cong hp hh hE hG (P, a) k
  rw [← hxj] at oj
  rw [← hxk] at ok
  have eq : (cartS p)^[j] (val G (P, a)) - (cartS p)^[k] (val G (P, a))
      = ((cartS p)^[j] (val G (P, a)) - val G xj) + (val G xj - val G xk)
        - ((cartS p)^[k] (val G (P, a)) - val G xk) := by
    ring
  rw [eq]
  exact dvd_sub (dvd_add oj h6) ok

end SignedTables

end

/-! ## Module `Pivot` -/

section

/-!
Module P4: the principal pivot.  Reversing the coordinates in `S` turns `det (1 - X A)` into
`± det (1 - X A')`, and for totally unimodular `A` with `det A_SS ≠ 0` every entry of the pivot
matrix `A'` is `-1`, `0` or `1`.  The entry bound comes from Cramer's rule: each entry is, up
to sign, the determinant of a matrix whose rows are `±` rows of `A` or `±` unit vectors.
-/

namespace SignedTables

open Finset MvPolynomial Matrix

variable {d : ℕ}

/-- Rows `-A_i` for `i ∈ S`, unit rows otherwise. -/
def pivM0 (A : Matrix (Fin d) (Fin d) ℤ) (S : Finset (Fin d)) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j => if i ∈ S then -A i j else (1 : Matrix (Fin d) (Fin d) ℤ) i j

/-- Unit rows for `i ∈ S`, rows `-A_i` otherwise. -/
def pivM1 (A : Matrix (Fin d) (Fin d) ℤ) (S : Finset (Fin d)) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j => if i ∈ S then (1 : Matrix (Fin d) (Fin d) ℤ) i j else -A i j

/-- The principal pivot transform of `A` on `S`. -/
noncomputable def pivot (A : Matrix (Fin d) (Fin d) ℤ) (S : Finset (Fin d)) :
    Matrix (Fin d) (Fin d) ℤ :=
  -(pivM1 A S * (pivM0 A S)⁻¹)

theorem det_pivM0 (A : Matrix (Fin d) (Fin d) ℤ) (S : Finset (Fin d)) :
    (pivM0 A S).det = (-1) ^ S.card * minor A S := by
  rw [Matrix.twoBlockTriangular_det (pivM0 A S) (fun i => i ∈ S)]
  · have h1 : (pivM0 A S).toSquareBlockProp (fun i => i ∈ S)
        = -(A.submatrix (Subtype.val : {i // i ∈ S} → Fin d) Subtype.val) := by
      ext a b
      change pivM0 A S a.1 b.1 = -A a.1 b.1
      simp [pivM0, a.2]
    have h2 : (pivM0 A S).toSquareBlockProp (fun i => i ∉ S) = 1 := by
      ext a b
      change pivM0 A S a.1 b.1 = _
      simp [pivM0, a.2, Matrix.one_apply, Subtype.ext_iff]
    rw [h1, h2, Matrix.det_one, mul_one]
    have e : ∀ (f : Fintype {i // i ∈ S}) (g : DecidableEq {i // i ∈ S}),
        @Matrix.det {i // i ∈ S} g f ℤ _ (-(A.submatrix Subtype.val Subtype.val))
          = (-1) ^ S.card * minor A S := by
      intro f g
      obtain rfl : f = Finset.Subtype.fintype S := Subsingleton.elim _ _
      rw [Matrix.det_neg, Fintype.card_coe, minor]
      congr!
    exact e _ _
  · intro i hi j hj
    have : i ≠ j := fun e => hi (e ▸ hj)
    simp [pivM0, hi, this]

theorem prod_X_eq_monomial (S : Finset (Fin d)) :
    ∏ i ∈ S, (X i : MvPolynomial (Fin d) ℤ) = monomial (ind S) 1 := by
  rw [← C_mul_prod_X, map_one, one_mul]

theorem ind_apply (S : Finset (Fin d)) (i : Fin d) : ind S i = if i ∈ S then 1 else 0 := rfl

theorem bdd_detPoly (A : Matrix (Fin d) (Fin d) ℤ) : Bdd 1 (detPoly A) := by
  rw [detPoly_eq]
  refine Bdd.sum fun T _ => ?_
  rw [C_mul_prod_X]
  refine bdd_monomial (fun i => ?_) _
  rw [ind_apply]
  split_ifs <;> omega

/-- Reversing the coordinates in `S` gives `det (M0 + X M1)`. -/
theorem rev_detPoly (A : Matrix (Fin d) (Fin d) ℤ) (S : Finset (Fin d)) :
    rev S 1 (detPoly A)
      = ((pivM0 A S).map C + Matrix.diagonal X * (pivM1 A S).map C).det := by
  set z : Fin d → MvPolynomial (Fin d) ℤ := fun i => if i ∈ S then 1 else X i with hz
  set y : Fin d → MvPolynomial (Fin d) ℤ := fun i => if i ∈ S then X i else 1 with hy
  set N : Matrix (Fin d) (Fin d) (MvPolynomial (Fin d) ℤ) :=
    Matrix.of fun i j => (-z i) * C (A i j) with hN
  have hW : (pivM0 A S).map C + Matrix.diagonal X * (pivM1 A S).map C
      = Matrix.diagonal y + N := by
    ext i j : 1
    rw [Matrix.add_apply, Matrix.add_apply, Matrix.diagonal_mul, Matrix.map_apply,
      Matrix.map_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hi : i ∈ S <;> simp [pivM0, pivM1, hN, hy, hz, hi, add_comm]
    · by_cases hi : i ∈ S <;> simp [pivM0, pivM1, hN, hy, hz, hi, hij, add_comm]
  rw [hW, det_diagonal_add, detPoly_eq, map_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  have e : N.submatrix (Subtype.val : {i // i ∈ T} → Fin d) Subtype.val
      = Matrix.of fun a b : {i // i ∈ T} => (-z a.1) * C (A a.1 b.1) := rfl
  have hdet : (N.submatrix (Subtype.val : {i // i ∈ T} → Fin d) Subtype.val).det
      = C ((-1) ^ T.card * minor A T) * ∏ i ∈ T, z i := by
    rw [e, show (Matrix.of fun a b : {i // i ∈ T} => (-z a.1) * C (A a.1 b.1)).det
        = (∏ a : {i // i ∈ T}, (-z a.1)) * (Matrix.of fun a b : {i // i ∈ T} => C (A a.1 b.1)).det
        from Matrix.det_mul_column (fun a : {i // i ∈ T} => -z a.1)
          (Matrix.of fun a b : {i // i ∈ T} => C (A a.1 b.1)),
      det_C_submatrix, Finset.prod_coe_sort T (fun i => -z i), Finset.prod_neg, map_mul, map_pow,
      map_neg, map_one]
    ring
  have hmono : (∏ i ∈ T, z i) * (∏ i ∈ Tᶜ, y i) = monomial (flip S 1 (ind T)) 1 := by
    have h1 : ∏ i ∈ T, z i = ∏ i, if i ∈ T then z i else 1 :=
      (Fintype.prod_ite_mem T z).symm
    have h2 : ∏ i ∈ Tᶜ, y i = ∏ i, if i ∈ Tᶜ then y i else 1 :=
      (Fintype.prod_ite_mem Tᶜ y).symm
    rw [h1, h2, ← Finset.prod_mul_distrib, monomial_eq, map_one, one_mul,
      Finsupp.prod_fintype _ _ fun i => pow_zero _]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [flip_apply, ind_apply]
    by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;> simp [hz, hy, hiS, hiT, Finset.mem_compl]
  rw [hdet, mul_assoc, hmono, C_mul_prod_X]
  rw [rev_monomial, C_mul_monomial, mul_one]

theorem rev_detPoly_eq_pivot {A : Matrix (Fin d) (Fin d) ℤ} {S : Finset (Fin d)}
    (h : IsUnit (pivM0 A S).det) :
    rev S 1 (detPoly A) = C (pivM0 A S).det * detPoly (pivot A S) := by
  have hmul : pivot A S * pivM0 A S = -pivM1 A S := by
    rw [pivot, Matrix.neg_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h, Matrix.mul_one]
  have hmap : (pivot A S).map C * (pivM0 A S).map C
      = -((pivM1 A S).map (C : ℤ →+* MvPolynomial (Fin d) ℤ)) := by
    rw [← Matrix.map_mul, hmul]
    ext i j : 1
    simp
  have hD : detPoly (pivot A S) = (1 - Matrix.diagonal X * (pivot A S).map C).det := by
    unfold detPoly
    congr 2
    ext i j : 1
    rw [Matrix.diagonal_mul, Matrix.map_apply, Matrix.of_apply]
  have hfac : (pivM0 A S).map C + Matrix.diagonal X * (pivM1 A S).map C
      = (1 - Matrix.diagonal X * (pivot A S).map C) * (pivM0 A S).map C := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hmap, Matrix.mul_neg, sub_neg_eq_add]
  have hC : ((pivM0 A S).map (C : ℤ →+* MvPolynomial (Fin d) ℤ)).det = C (pivM0 A S).det := by
    rw [RingHom.map_det]
    rfl
  rw [rev_detPoly, hfac, Matrix.det_mul, ← hD, hC, mul_comm]

theorem mem_range_signType_iff (x : ℤ) :
    x ∈ Set.range (SignType.cast : SignType → ℤ) ↔ x = -1 ∨ x = 0 ∨ x = 1 := by
  constructor
  · rintro ⟨s, rfl⟩
    cases s <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨-1, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

theorem signEntries_of_isTotallyUnimodular {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : A.IsTotallyUnimodular) : SignEntries A :=
  fun i j => (mem_range_signType_iff _).mp (hA.apply i j)

theorem minor_of_isTotallyUnimodular {A : Matrix (Fin d) (Fin d) ℤ} (hA : A.IsTotallyUnimodular)
    (S : Finset (Fin d)) : minor A S = -1 ∨ minor A S = 0 ∨ minor A S = 1 :=
  (mem_range_signType_iff _).mp
    ((Matrix.isTotallyUnimodular_iff_fintype A).mp hA _ Subtype.val Subtype.val)

theorem isUnit_det_pivM0 {A : Matrix (Fin d) (Fin d) ℤ} {S : Finset (Fin d)}
    (h : minor A S = 1 ∨ minor A S = -1) : IsUnit (pivM0 A S).det := by
  rw [det_pivM0]
  refine IsUnit.mul ((isUnit_one.neg).pow _) ?_
  rcases h with h | h <;> rw [h]
  · exact isUnit_one
  · exact isUnit_one.neg

/-- Every entry of the principal pivot of a totally unimodular matrix is `-1`, `0` or `1`. -/
theorem signEntries_pivot {A : Matrix (Fin d) (Fin d) ℤ} (hA : A.IsTotallyUnimodular)
    {S : Finset (Fin d)} (hS : minor A S = 1 ∨ minor A S = -1) : SignEntries (pivot A S) := by
  intro k l
  have hu := isUnit_det_pivM0 hS
  have hmul : pivot A S * pivM0 A S = -pivM1 A S := by
    rw [pivot, Matrix.neg_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
  -- Cramer's rule for the `k`-th row
  have hrow : -(pivM1 A S k) = ∑ j, pivot A S k j • pivM0 A S j := by
    funext c
    have := congrFun (congrFun hmul k) c
    rw [Matrix.mul_apply, Matrix.neg_apply] at this
    rw [Pi.neg_apply, Finset.sum_apply, ← this]
    exact Finset.sum_congr rfl fun j _ => rfl
  have hcramer : ((pivM0 A S).updateRow l (-(pivM1 A S k))).det
      = pivot A S k l * (pivM0 A S).det := by
    rw [hrow, Matrix.det_updateRow_sum, smul_eq_mul]
  -- that determinant is `±` a minor of `A` stacked on the identity
  set φ : Fin d → Fin d ⊕ Fin d := fun i =>
    if i = l then (if k ∈ S then Sum.inr k else Sum.inl k)
    else (if i ∈ S then Sum.inl i else Sum.inr i) with hφ
  set ε : Fin d → ℤ := fun i =>
    if i = l then (if k ∈ S then -1 else 1) else (if i ∈ S then -1 else 1) with hε
  have hQ : (pivM0 A S).updateRow l (-(pivM1 A S k))
      = Matrix.of fun i j => ε i * ((Matrix.fromRows A 1).submatrix φ id) i j := by
    ext i j
    rw [Matrix.updateRow_apply, Matrix.of_apply, Matrix.submatrix_apply]
    by_cases hil : i = l
    · by_cases hk : k ∈ S <;> simp [hil, hk, hφ, hε, pivM1]
    · by_cases hi : i ∈ S <;> simp [hil, hi, hφ, hε, pivM0]
  have hTU : (Matrix.fromRows A (1 : Matrix (Fin d) (Fin d) ℤ)).IsTotallyUnimodular :=
    (Matrix.fromRows_one_isTotallyUnimodular_iff A).mpr hA
  have hsub : ((Matrix.fromRows A (1 : Matrix (Fin d) (Fin d) ℤ)).submatrix φ id).det
      ∈ Set.range (SignType.cast : SignType → ℤ) :=
    (Matrix.isTotallyUnimodular_iff_fintype _).mp hTU (Fin d) φ id
  rw [mem_range_signType_iff] at hsub
  have hprod : IsUnit (∏ i, ε i) := by
    refine IsUnit.prod_univ_iff.mpr fun i => ?_
    simp only [hε]
    split_ifs
    all_goals first | exact isUnit_one | exact isUnit_one.neg
  rw [hQ, Matrix.det_mul_column] at hcramer
  have h1 := Int.isUnit_iff.mp hprod
  have h2 := Int.isUnit_iff.mp hu
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases hsub with h3 | h3 | h3 <;>
    rw [h1, h2, h3] at hcramer <;> omega

end SignedTables

end

/-! ## Module `Unimodular` -/

section

/-!
Module P6a: the cubic supercongruence for totally unimodular determinant ratios.  If `A` is
totally unimodular, `D = det (1 - X A)` and the support of `N` is contained in that of `D`, the
Taylor coefficients `f` of `N / D` satisfy `f (p^r m) ≡ f (p^(r-1) m) (mod p^(3r))`.

For a single monomial `x_S` with `det A_SS = ±1` the coordinates in `S` are reversed: the
numerator becomes `1`, the denominator becomes `± det (1 - X A')` for the principal pivot `A'`,
which has entries in `{-1, 0, 1}`.  The verified signed-matrix theorem gives a zero congruence
at that corner, and the finite Cartier identity transports it back.
-/

namespace SignedTables

open Finset MvPolynomial Matrix

variable {d : ℕ}

/-- The coefficient of `x_S` in `det (1 - X A)` is `(-1) ^ |S| det A_SS`. -/
theorem ind_injective : Function.Injective (ind : Finset (Fin d) → Fin d →₀ ℕ) := by
  intro S T h
  ext i
  have := DFunLike.congr_fun h i
  rw [ind_apply, ind_apply] at this
  split_ifs at this with h1 h2 h2 <;> simp [h1, h2]

theorem coeff_ind_detPoly (A : Matrix (Fin d) (Fin d) ℤ) (S : Finset (Fin d)) :
    coeff (ind S) (detPoly A) = (-1) ^ S.card * minor A S := by
  classical
  rw [detPoly_eq, coeff_sum, Finset.sum_eq_single S]
  · rw [C_mul_prod_X, coeff_monomial, if_pos rfl]
  · intro T _ hT
    rw [C_mul_prod_X, coeff_monomial, if_neg (fun e => hT (ind_injective e))]
  · intro h
    exact absurd (Finset.mem_univ S) h

/-- The monomials of `det (1 - X A)` are the `x_S` with `det A_SS ≠ 0`. -/
theorem mem_support_detPoly {A : Matrix (Fin d) (Fin d) ℤ} {s : Fin d →₀ ℕ} :
    s ∈ (detPoly A).support ↔ ∃ S : Finset (Fin d), ind S = s ∧ minor A S ≠ 0 := by
  classical
  constructor
  · intro h
    rw [mem_support_iff, detPoly_eq, coeff_sum] at h
    obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [C_mul_prod_X, coeff_monomial] at hS
    split_ifs at hS with e
    · exact ⟨S, e, right_ne_zero_of_mul hS⟩
    · exact absurd rfl hS
  · rintro ⟨S, rfl, hS⟩
    rw [mem_support_iff, coeff_ind_detPoly]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hS

/-- A polynomial supported inside `det (1 - X A)` is multiaffine. -/
theorem bdd_one_of_support_subset {A : Matrix (Fin d) (Fin d) ℤ} {N : MvPolynomial (Fin d) ℤ}
    (hN : N.support ⊆ (detPoly A).support) : Bdd 1 N := by
  refine bdd_of_forall_coeff fun s hs i => ?_
  obtain ⟨S, rfl, -⟩ := mem_support_detPoly.mp (hN (mem_support_iff.mpr hs))
  rw [ind_apply]
  split_ifs <;> omega

theorem flip_ind (S : Finset (Fin d)) : flip S 1 (ind S) = 0 := by
  ext i
  rw [flip_apply, ind_apply, Finsupp.coe_zero, Pi.zero_apply]
  split_ifs <;> rfl

theorem pow_smul_expo (c : ℕ) (m : Fin d → ℕ) : c • expo m = expo fun i => c * m i := by
  ext i
  rfl

/-- The monomial case: `x_S / det (1 - X A)` with `det A_SS = ±1`. -/
theorem monomial_supercongruence {A : Matrix (Fin d) (Fin d) ℤ} (hA : A.IsTotallyUnimodular)
    {S : Finset (Fin d)} (hS : minor A S = 1 ∨ minor A S = -1) {p r : ℕ} (hp : p.Prime)
    (h5 : 5 ≤ p) (hr : 1 ≤ r) (m : Fin d → ℕ) :
    MvPowerSeries.coeff (expo fun i => p ^ r * m i)
        ((monomial (ind S) (1 : ℤ) : MvPolynomial (Fin d) ℤ) * genU A)
      ≡ MvPowerSeries.coeff (expo fun i => p ^ (r - 1) * m i)
        ((monomial (ind S) (1 : ℤ) : MvPolynomial (Fin d) ℤ) * genU A)
      [ZMOD (p : ℤ) ^ (3 * r)] := by
  have hu := isUnit_det_pivM0 hS
  set ε := (pivM0 A S).det with hε
  set B := pivot A S with hB
  have hεε : ε * ε = 1 := by
    rcases Int.isUnit_iff.mp hu with h | h <;> rw [h] <;> norm_num
  have hrev : rev S 1 (detPoly A) = C ε * detPoly B := rev_detPoly_eq_pivot hu
  set G' : MvPowerSeries (Fin d) ℤ := MvPowerSeries.C ε * genU B with hG'def
  have hG : genU A * (detPoly A : MvPowerSeries (Fin d) ℤ) = 1 := genU_mul_detPoly A
  have hG' : G' * ((rev S 1 (detPoly A) : MvPolynomial (Fin d) ℤ) : MvPowerSeries (Fin d) ℤ)
      = 1 := by
    rw [hrev, MvPolynomial.coe_mul, MvPolynomial.coe_C, hG'def]
    calc MvPowerSeries.C ε * genU B
          * (MvPowerSeries.C ε * (detPoly B : MvPowerSeries (Fin d) ℤ))
        = (MvPowerSeries.C ε * MvPowerSeries.C ε)
            * (genU B * (detPoly B : MvPowerSeries (Fin d) ℤ)) := by ring
      _ = 1 := by rw [genU_mul_detPoly, mul_one, ← map_mul, hεε, map_one]
  have hP : Bdd 1 (monomial (ind S) (1 : ℤ) : MvPolynomial (Fin d) ℤ) := by
    refine bdd_monomial (fun i => ?_) _
    rw [ind_apply]
    split_ifs <;> omega
  have hrevP : rev S 1 (monomial (ind S) (1 : ℤ) : MvPolynomial (Fin d) ℤ) = 1 := by
    rw [rev_monomial, flip_ind]
    rfl
  -- the zero congruence at the reversed corner
  have hcorner : (p : MvPowerSeries (Fin d) ℤ) ^ (3 * r)
      ∣ (cartS p)^[r] (val G' (rev S 1 (monomial (ind S) (1 : ℤ)), 1))
        - (cartS p)^[r - 1] (val G' (rev S 1 (monomial (ind S) (1 : ℤ)), 1)) := by
    have hval : val G' (rev S 1 (monomial (ind S) (1 : ℤ)), 1) = G' := by
      rw [val, hrevP]
      simp
    rw [hval, pow_dvd_series_iff]
    intro n
    rw [map_sub, coeff_iterate_cartS, coeff_iterate_cartS, hG'def, MvPowerSeries.coeff_C_mul,
      MvPowerSeries.coeff_C_mul, ← mul_sub]
    refine Dvd.dvd.mul_left ?_ _
    have hn : expo (fun i => n i) = n := by
      ext i
      rfl
    have h := determinant_supercongruence B (signEntries_pivot hA hS) hp h5 hr
      (genU_mul_detPoly B) (fun i => n i)
    rw [← pow_smul_expo, ← pow_smul_expo, hn] at h
    exact h.symm.dvd
  have ht := cartier_transport (h := 3 * r) hp (by omega) S (bdd_detPoly A) hG hG' hP
    (j := r) (k := r - 1) (by omega) hcorner
  rw [pow_dvd_series_iff] at ht
  have h := ht (expo m)
  rw [map_sub, coeff_iterate_cartS, coeff_iterate_cartS, pow_smul_expo, pow_smul_expo] at h
  have hv : val (genU A) (monomial (ind S) (1 : ℤ), 1)
      = ((monomial (ind S) (1 : ℤ) : MvPolynomial (Fin d) ℤ) : MvPowerSeries (Fin d) ℤ)
        * genU A := by
    rw [val]
    simp
  rw [hv] at h
  exact (Int.modEq_iff_dvd.mpr h).symm

/-- **Cubic supercongruence for totally unimodular determinant ratios.**  Let `A` be totally
unimodular, `D = det (1 - X A)`, and `N` an integral polynomial whose support is contained in
that of `D` (so `N` is multiaffine).  If `F * D = N` then the coefficients of `F` satisfy
`f (p^r m) ≡ f (p^(r-1) m) (mod p^(3r))` for every prime `p ≥ 5`, `r ≥ 1` and `m`. -/
theorem totally_unimodular_supercongruence (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : A.IsTotallyUnimodular) {N : MvPolynomial (Fin d) ℤ}
    (hN : N.support ⊆ (detPoly A).support) {p r : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hr : 1 ≤ r)
    {F : MvPowerSeries (Fin d) ℤ}
    (hF : F * (detPoly A : MvPowerSeries (Fin d) ℤ) = (N : MvPowerSeries (Fin d) ℤ))
    (m : Fin d → ℕ) :
    MvPowerSeries.coeff (expo fun i => p ^ r * m i) F
      ≡ MvPowerSeries.coeff (expo fun i => p ^ (r - 1) * m i) F [ZMOD (p : ℤ) ^ (3 * r)] := by
  have hFN : F = (N : MvPowerSeries (Fin d) ℤ) * genU A := by
    calc F = F * (genU A * (detPoly A : MvPowerSeries (Fin d) ℤ)) := by
          rw [genU_mul_detPoly, mul_one]
      _ = F * (detPoly A : MvPowerSeries (Fin d) ℤ) * genU A := by ring
      _ = (N : MvPowerSeries (Fin d) ℤ) * genU A := by rw [hF]
  have hsplit : (N : MvPowerSeries (Fin d) ℤ) * genU A
      = ∑ s ∈ N.support, MvPowerSeries.C (coeff s N)
          * (((monomial s (1 : ℤ) : MvPolynomial (Fin d) ℤ) : MvPowerSeries (Fin d) ℤ)
              * genU A) := by
    conv_lhs => rw [N.as_sum]
    rw [← coeToMvPowerSeries.ringHom_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [coeToMvPowerSeries.ringHom_apply, ← mul_assoc, ← MvPolynomial.coe_C,
      ← MvPolynomial.coe_mul, C_mul_monomial, mul_one]
  rw [hFN, hsplit, map_sum, map_sum]
  refine Int.ModEq.sum fun s hs => ?_
  rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_C_mul]
  refine Int.ModEq.mul_left _ ?_
  obtain ⟨S, rfl, hS⟩ := mem_support_detPoly.mp (hN hs)
  refine monomial_supercongruence hA ?_ hp h5 hr m
  rcases minor_of_isTotallyUnimodular hA S with h | h | h
  · exact Or.inr h
  · exact absurd h hS
  · exact Or.inl h

/-- The power series `N / det (1 - X A)` exists, so the theorem above is not vacuous. -/
theorem exists_ratio (A : Matrix (Fin d) (Fin d) ℤ) (N : MvPolynomial (Fin d) ℤ) :
    ∃ F : MvPowerSeries (Fin d) ℤ,
      F * (detPoly A : MvPowerSeries (Fin d) ℤ) = (N : MvPowerSeries (Fin d) ℤ) :=
  ⟨(N : MvPowerSeries (Fin d) ℤ) * genU A, by rw [mul_assoc, genU_mul_detPoly, mul_one]⟩

end SignedTables

end

/-! ## Module `PathMatrix` -/

section

/-!
Module P3: the adjacency matrix `B` of the path with a loop at every vertex.

* `B` is totally unimodular: after sorting the rows of a square submatrix every column is the
  indicator of an interval, and matrices with interval columns have determinant `-1`, `0` or `1`
  (column differencing followed by expansion along the first row).
* If `det B_SS = 0` then `det (B - J)_SS = 0`, where `J` is the all-ones matrix: a kernel vector
  of `B_SS` runs through the pattern `x, -x, 0` on each block of `S`, so its coordinates sum
  to zero.
-/

namespace SignedTables

open Finset MvPolynomial Matrix

/-- The matrix whose `j`-th column is the indicator of `[lo j, hi j)`. -/
def intervalMatrix {k : ℕ} (lo hi : Fin k → ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j => if lo j ≤ i.val ∧ i.val < hi j then 1 else 0

theorem det_intervalMatrix : ∀ (k : ℕ) (lo hi : Fin k → ℕ),
    (intervalMatrix lo hi).det = -1 ∨ (intervalMatrix lo hi).det = 0
      ∨ (intervalMatrix lo hi).det = 1 := by
  intro k
  induction k with
  | zero => intro lo hi; simp
  | succ k ih =>
    intro lo hi
    set T := univ.filter fun j : Fin (k + 1) => lo j = 0 ∧ 0 < hi j with hT
    by_cases hne : T.Nonempty
    swap
    · refine Or.inr (Or.inl (Matrix.det_eq_zero_of_row_eq_zero 0 fun j => ?_))
      have : j ∉ T := fun h => hne ⟨j, h⟩
      rw [intervalMatrix, Matrix.of_apply, if_neg]
      intro h
      apply this
      rw [hT, mem_filter]
      exact ⟨mem_univ _, by simpa using h⟩
    · obtain ⟨j0, hj0, hmin⟩ := T.exists_min_image hi hne
      have h0 : lo j0 = 0 ∧ 0 < hi j0 := (mem_filter.mp hj0).2
      set lo' : Fin (k + 1) → ℕ := fun j => if j ∈ T ∧ j ≠ j0 then hi j0 else lo j with hlo'
      have hlo0 : lo' j0 = 0 := by simp [hlo', h0.1]
      have hdet : (intervalMatrix lo hi).det = (intervalMatrix lo' hi).det := by
        rw [← Matrix.det_transpose, ← Matrix.det_transpose (intervalMatrix lo' hi)]
        refine Matrix.det_eq_of_forall_row_eq_smul_add_const
          (fun j => if j ∈ T ∧ j ≠ j0 then 1 else 0) j0 (by simp) fun j i => ?_
        simp only [intervalMatrix, Matrix.transpose_apply, Matrix.of_apply]
        by_cases hj : j ∈ T ∧ j ≠ j0
        · have hle := hmin j hj.1
          have hlj : lo j = 0 := ((mem_filter.mp hj.1).2).1
          have e : lo' j = hi j0 := by simp only [hlo', if_pos hj]
          rw [if_pos hj, one_mul, e, hlo0, hlj, h0.1] at *
          by_cases hi1 : i.val < hi j0
          · have hi2 : i.val < hi j := lt_of_lt_of_le hi1 hle
            simp [hi1, hi2, Nat.not_le.mpr hi1]
          · simp [hi1, Nat.not_lt.mp hi1]
        · have e : lo' j = lo j := by simp only [hlo', if_neg hj]
          rw [if_neg hj, zero_mul, add_zero, e]
      have hrow : ∀ j, j ≠ j0 → intervalMatrix lo' hi 0 j = 0 := by
        intro j hj
        rw [intervalMatrix, Matrix.of_apply, if_neg]
        intro h
        rw [Fin.val_zero] at h
        by_cases hjT : j ∈ T
        · have e : lo' j = hi j0 := by simp only [hlo', if_pos (And.intro hjT hj)]
          have := h0.2
          omega
        · have e : lo' j = lo j := by
            simp only [hlo', if_neg (fun c : j ∈ T ∧ j ≠ j0 => hjT c.1)]
          apply hjT
          rw [hT, mem_filter]
          exact ⟨mem_univ _, by omega, h.2⟩
      have hpiv : intervalMatrix lo' hi 0 j0 = 1 := by
        rw [intervalMatrix, Matrix.of_apply, if_pos]
        rw [hlo0, Fin.val_zero]
        exact ⟨le_refl 0, h0.2⟩
      have hsub : (intervalMatrix lo' hi).submatrix Fin.succ j0.succAbove
          = intervalMatrix (fun j => lo' (j0.succAbove j) - 1) (fun j => hi (j0.succAbove j) - 1) := by
        ext i j
        simp only [intervalMatrix, Matrix.submatrix_apply, Matrix.of_apply, Fin.val_succ]
        exact if_congr (by omega) rfl rfl
      have hexp : (intervalMatrix lo' hi).det
          = (-1) ^ (j0 : ℕ) * ((intervalMatrix lo' hi).submatrix Fin.succ j0.succAbove).det := by
        rw [Matrix.det_succ_row_zero, Finset.sum_eq_single j0]
        · rw [hpiv, mul_one]
        · intro j _ hj
          rw [hrow j hj, mul_zero, zero_mul]
        · intro h
          exact absurd (mem_univ _) h
      rw [hdet, hexp, hsub]
      rcases neg_one_pow_eq_or ℤ (j0 : ℕ) with e | e <;>
        rcases ih (fun j => lo' (j0.succAbove j) - 1) (fun j => hi (j0.succAbove j) - 1) with
          h | h | h <;> rw [e, h] <;> norm_num

/-- A downward closed subset of `Fin k` is an initial segment. -/
theorem lower_iff_lt_card {k : ℕ} (P : Fin k → Prop) [DecidablePred P]
    (hP : ∀ i j, i ≤ j → P j → P i) (i : Fin k) : P i ↔ i.val < (univ.filter P).card := by
  constructor
  · intro h
    have : Finset.Iic i ⊆ univ.filter P := fun x hx =>
      mem_filter.mpr ⟨mem_univ _, hP x i (Finset.mem_Iic.mp hx) h⟩
    have := Finset.card_le_card this
    rw [Fin.card_Iic] at this
    omega
  · intro h
    by_contra hn
    have : univ.filter P ⊆ Finset.Iio i := by
      intro x hx
      rw [Finset.mem_Iio]
      by_contra hc
      exact hn (hP i x (not_lt.mp hc) (mem_filter.mp hx).2)
    have := Finset.card_le_card this
    rw [Fin.card_Iio] at this
    omega

/-- The adjacency matrix of the path on `d` vertices with all loops. -/
def pathB (d : ℕ) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j => if |(i.val : ℤ) - (j.val : ℤ)| ≤ 1 then 1 else 0

theorem pathB_transpose (d : ℕ) : (pathB d).transpose = pathB d := by
  ext i j
  simp only [pathB, Matrix.transpose_apply, Matrix.of_apply, abs_sub_comm]

theorem pathB_isTotallyUnimodular (d : ℕ) : (pathB d).IsTotallyUnimodular := by
  rw [Matrix.isTotallyUnimodular_iff]
  intro k f g
  rw [mem_range_signType_iff]
  set σ := Tuple.sort (fun i => (f i).val) with hσ
  have hmono : Monotone fun i => (f (σ i)).val := Tuple.monotone_sort fun i => (f i).val
  set lo : Fin k → ℕ := fun j => (univ.filter fun i => (f (σ i)).val + 1 < (g j).val).card with hlo
  set hi : Fin k → ℕ := fun j => (univ.filter fun i => (f (σ i)).val ≤ (g j).val + 1).card with hhi
  have e : ((pathB d).submatrix f g).submatrix σ id = intervalMatrix lo hi := by
    ext i j
    simp only [pathB, intervalMatrix, Matrix.submatrix_apply, Matrix.of_apply, id]
    refine if_congr ?_ rfl rfl
    have h1 : (f (σ i)).val + 1 < (g j).val ↔ i.val < lo j :=
      lower_iff_lt_card (fun i => (f (σ i)).val + 1 < (g j).val)
        (fun a b hab h => by have : (f (σ a)).val ≤ (f (σ b)).val := hmono hab; omega) i
    have h2 : (f (σ i)).val ≤ (g j).val + 1 ↔ i.val < hi j :=
      lower_iff_lt_card (fun i => (f (σ i)).val ≤ (g j).val + 1)
        (fun a b hab h => by have : (f (σ a)).val ≤ (f (σ b)).val := hmono hab; omega) i
    rw [abs_le]
    omega
  have h := det_intervalMatrix k lo hi
  rw [← e, Matrix.det_permute] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with s | s <;> rw [s] at h <;>
    push_cast at h <;> omega

/-- `Σ_j B_ij u_j` is a window of three consecutive entries of the padded vector. -/
theorem pathB_mulVec {d : ℕ} (u : Fin d → ℤ) (w : ℕ → ℤ) (h0 : w 0 = 0)
    (hw : ∀ j : Fin d, w (j.val + 1) = u j) (hw' : ∀ n, d ≤ n → w (n + 1) = 0) (i : Fin d) :
    ∑ j, pathB d i j * u j = w i.val + w (i.val + 1) + w (i.val + 2) := by
  have single : ∀ n, (∑ j : Fin d, if j.val + 1 = n then w (j.val + 1) else 0) = w n := by
    intro n
    cases n with
    | zero => simp [h0]
    | succ n =>
      by_cases hn : n < d
      · rw [Finset.sum_eq_single (⟨n, hn⟩ : Fin d)]
        · simp
        · intro j _ hj
          refine if_neg fun c => hj (Fin.ext ?_)
          change j.val = n
          omega
        · intro c
          exact absurd (mem_univ _) c
      · rw [hw' n (not_lt.mp hn)]
        refine Finset.sum_eq_zero fun j _ => if_neg ?_
        have := j.isLt
        omega
  rw [← single i.val, ← single (i.val + 1), ← single (i.val + 2), ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hw j]
  simp only [pathB, Matrix.of_apply, abs_le]
  split_ifs <;> omega

/-- The coordinates of a kernel vector of a principal submatrix of `B` sum to zero. -/
theorem pathB_kernel_sum {d : ℕ} (S : Finset (Fin d)) (v : {i // i ∈ S} → ℤ)
    (hv : ((pathB d).submatrix (Subtype.val : {i // i ∈ S} → Fin d) Subtype.val).mulVec v = 0) :
    ∑ a, v a = 0 := by
  set u : Fin d → ℤ := fun i => if h : i ∈ S then v ⟨i, h⟩ else 0 with hu
  set w : ℕ → ℤ := fun n => match n with
    | 0 => 0
    | m + 1 => if h : m < d then u ⟨m, h⟩ else 0 with hwdef
  have w0 : w 0 = 0 := rfl
  have wS : ∀ j : Fin d, w (j.val + 1) = u j := fun j => by
    change (if h : j.val < d then u ⟨j.val, h⟩ else 0) = u j
    rw [dif_pos j.isLt]
  have wB : ∀ n, d ≤ n → w (n + 1) = 0 := fun n hn => by
    change (if h : n < d then u ⟨n, h⟩ else 0) = 0
    rw [dif_neg (not_lt.mpr hn)]
  have uv : ∀ a : {i // i ∈ S}, u a.1 = v a := fun a => by
    simp only [hu, dif_pos a.2]
  have usum : ∀ f : Fin d → ℤ, ∑ j, f j * u j = ∑ a : {i // i ∈ S}, f a.1 * v a := by
    intro f
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · rw [← Finset.sum_coe_sort S]
      exact Finset.sum_congr rfl fun a _ => by rw [uv]
    · intro j _ hj
      simp only [hu, dif_neg hj, mul_zero]
  -- the recursion at the positions belonging to `S`, and vanishing elsewhere
  have hrec : ∀ n, w (n + 1) ≠ 0 → w n + w (n + 1) + w (n + 2) = 0 := by
    intro n hn
    have hnd : n < d := by
      by_contra c
      exact hn (wB n (not_lt.mp c))
    have hS : (⟨n, hnd⟩ : Fin d) ∈ S := by
      by_contra c
      apply hn
      rw [wS ⟨n, hnd⟩]
      simp only [hu, dif_neg c]
    have h1 := pathB_mulVec u w w0 wS wB ⟨n, hnd⟩
    rw [usum] at h1
    rw [← h1]
    exact congrFun hv ⟨⟨n, hnd⟩, hS⟩
  have inv : ∀ n, (∑ m ∈ range (n + 1), w m = if w (n - 1) = 0 then w n else 0)
      ∧ (w (n - 1) ≠ 0 → w n ≠ 0 → w (n - 1) + w n = 0) := by
    intro n
    induction n with
    | zero => simp [w0]
    | succ n ih =>
      obtain ⟨J, K⟩ := ih
      have eq : w n ≠ 0 → w (n - 1) + w n + w (n + 1) = 0 := by
        intro hn
        cases n with
        | zero => exact absurd w0 hn
        | succ k => exact hrec k hn
      rw [Nat.add_sub_cancel]
      constructor
      · rw [Finset.sum_range_succ, J]
        by_cases a : w n = 0
        · rw [if_pos a, a, ite_self, zero_add]
        · rw [if_neg a]
          have e := eq a
          by_cases b : w (n - 1) = 0
          · rw [if_pos b]; omega
          · rw [if_neg b]
            have := K b a
            omega
      · intro a c
        have e := eq a
        by_cases b : w (n - 1) = 0
        · omega
        · have := K b a
          omega
  have total : ∑ m ∈ range (d + 3), w m = 0 := by
    rw [(inv (d + 2)).1]
    have h1 : w (d + 2) = 0 := wB (d + 1) (by omega)
    rw [h1, ite_self]
  have : ∑ m ∈ range (d + 3), w m = ∑ j : Fin d, u j := by
    rw [Finset.sum_range_succ', w0, add_zero, Finset.sum_range_add,
      Finset.sum_eq_zero (s := range 2) fun x _ => wB (d + x) (by omega), add_zero,
      ← Fin.sum_univ_eq_sum_range (fun n => w (n + 1))]
    exact Finset.sum_congr rfl fun j _ => wS j
  rw [this] at total
  have := usum fun _ => 1
  simp only [one_mul] at this
  rwa [this] at total

/-- The all-ones matrix. -/
def allOnes (d : ℕ) : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun _ _ => 1

/-- `det B_SS = 0` implies `det (B - J)_SS = 0`. -/
theorem minor_pathB_sub_eq_zero {d : ℕ} {S : Finset (Fin d)} (h : minor (pathB d) S = 0) :
    minor (pathB d - allOnes d) S = 0 := by
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, ?_⟩
  have hs := pathB_kernel_sum S v hv
  funext a
  have ha := congrFun hv a
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.zero_apply] at ha ⊢
  simp only [Matrix.sub_apply, allOnes, Matrix.of_apply, sub_mul, one_mul,
    Finset.sum_sub_distrib]
  rw [ha, hs, sub_zero]

/-- Numerator support containment for the path determinant ratio. -/
theorem support_detPoly_pathB_sub (d : ℕ) :
    (detPoly (pathB d - allOnes d)).support ⊆ (detPoly (pathB d)).support := by
  intro s hs
  obtain ⟨S, rfl, hS⟩ := mem_support_detPoly.mp hs
  exact mem_support_detPoly.mpr ⟨S, rfl, fun h => hS (minor_pathB_sub_eq_zero h)⟩

end SignedTables

end

/-! ## Module `H2Bridge` -/

section

/-!
Module P2: the bridge between the polynomial `(Σ x_j)^2 ∏_i L_i^k` of the path with loops and the
determinant ratio `det (1 - X (B - J)) / det (1 - X B)`.

With `M₀ = diag L - B X` (whose rows sum to zero) one has the polynomial identity
`x_first * x_last * det (diag L - (B - J) X) = (Σ x_j)^2 * ∏ x_j`.
Expanding the left determinant over principal minors and comparing one coefficient gives the
bridge.  No Laurent polynomials or fraction fields are used, and the one-vertex path (where the
two endpoints coincide) needs no separate argument.
-/

namespace SignedTables

open Finset MvPolynomial Matrix

variable {n : ℕ}

/-- `diag L - B X`. -/
noncomputable def pathM0 (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) ℤ) :=
  Matrix.of fun i j =>
    (if i = j then lin (pathB (n + 1)) i else 0) - C (pathB (n + 1) i j) * X j

theorem pathM0_row_sum (i : Fin (n + 1)) : ∑ j, pathM0 n i j = 0 := by
  simp only [pathM0, Matrix.of_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq, mem_univ, if_true]
  rw [lin, sub_self]

/-- The coordinate vector is a left kernel vector of `diag L - B X`. -/
theorem pathM0_transpose_mulVec : (pathM0 n)ᵀ.mulVec (fun i => X i) = 0 := by
  funext j
  have hsym : ∀ i, pathB (n + 1) i j = pathB (n + 1) j i := fun i => by
    conv_lhs => rw [← pathB_transpose]
    rfl
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, pathM0, Matrix.of_apply,
    sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', mem_univ, if_true,
    Pi.zero_apply]
  rw [sub_eq_zero, lin, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hsym]
  ring

theorem det_updateRow_eq_zero_of_dot {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    [IsDomain R] (M : Matrix m m R) (r : m) (w v : m → R) (hv : v ≠ 0)
    (hM : ∀ i, i ≠ r → M i ⬝ᵥ v = 0) (hw : w ⬝ᵥ v = 0) : (M.updateRow r w).det = 0 := by
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, ?_⟩
  funext i
  change (M.updateRow r w) i ⬝ᵥ v = 0
  by_cases h : i = r
  · subst h
    rw [Matrix.updateRow_self, hw]
  · rw [Matrix.updateRow_ne h, hM i h]

/-- The rows of the adjugate of `diag L - B X` are proportional to the coordinate vector. -/
theorem X_mul_adjugate_pathM0 (i j k : Fin (n + 1)) :
    X k * (pathM0 n).adjugate i j = X j * (pathM0 n).adjugate i k := by
  have key : ∀ j, (pathM0 n).adjugate i j = ((pathM0 n)ᵀ.updateRow i (Pi.single j 1)).det := by
    intro j
    have := congrFun (congrFun (Matrix.adjugate_transpose (pathM0 n)) j) i
    rw [Matrix.transpose_apply] at this
    rw [this, Matrix.adjugate_apply]
  have h0 : ((pathM0 n)ᵀ.updateRow i
      (X k • Pi.single j 1 + (-X j : MvPolynomial (Fin (n + 1)) ℤ) • Pi.single k 1)).det = 0 := by
    refine det_updateRow_eq_zero_of_dot _ i _ (fun i => X i) ?_ ?_ ?_
    · intro h
      exact X_ne_zero (R := ℤ) (0 : Fin (n + 1)) (congrFun h 0)
    · intro a _
      exact congrFun pathM0_transpose_mulVec a
    · rw [add_dotProduct, smul_dotProduct, smul_dotProduct, single_dotProduct, single_dotProduct,
        one_mul, one_mul, smul_eq_mul, smul_eq_mul]
      ring
  rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul, ← key,
    ← key] at h0
  linear_combination h0

/-- The corner entry of the adjugate: a triangular minor. -/
theorem adjugate_pathM0_zero_last :
    (pathM0 n).adjugate 0 (Fin.last n) = ∏ a : Fin n, X a.succ := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last, Fin.succAbove_zero]
  have htri : ((pathM0 n).submatrix Fin.castSucc Fin.succ).BlockTriangular OrderDual.toDual := by
    intro a b hab
    have hab' : a.val < b.val := hab
    have h1 : a.castSucc ≠ b.succ := fun c => by
      have := congrArg Fin.val c
      simp only [Fin.val_castSucc, Fin.val_succ] at this
      omega
    have h2 : pathB (n + 1) a.castSucc b.succ = 0 := by
      rw [pathB, Matrix.of_apply, if_neg]
      rw [abs_le, Fin.val_castSucc, Fin.val_succ]
      omega
    rw [Matrix.submatrix_apply, pathM0, Matrix.of_apply, if_neg h1, h2, map_zero, zero_mul,
      sub_zero]
  have hdiag : ∀ a : Fin n, (pathM0 n).submatrix Fin.castSucc Fin.succ a a = -X a.succ := by
    intro a
    have h1 : a.castSucc ≠ a.succ := (Fin.castSucc_lt_succ (i := a)).ne
    have h2 : pathB (n + 1) a.castSucc a.succ = 1 := by
      rw [pathB, Matrix.of_apply, if_pos]
      rw [abs_le, Fin.val_castSucc, Fin.val_succ]
      omega
    rw [Matrix.submatrix_apply, pathM0, Matrix.of_apply, if_neg h1, h2, map_one, one_mul,
      zero_sub]
  rw [Matrix.det_of_isLowerTriangular _ htri, Finset.prod_congr rfl fun a _ => hdiag a,
    Finset.prod_neg, Finset.card_univ, Fintype.card_fin, Fin.val_zero, Fin.val_last, add_zero,
    ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- `x_first * x_last * det (M₀ + J X) = (Σ x)^2 * ∏ x`. -/
theorem path_det_identity (n : ℕ) :
    X 0 * X (Fin.last n)
        * (pathM0 n + Matrix.of fun _ j => (X j : MvPolynomial (Fin (n + 1)) ℤ)).det
      = (∑ j : Fin (n + 1), X j) ^ 2 * ∏ j : Fin (n + 1), X j := by
  set s : MvPolynomial (Fin (n + 1)) ℤ := ∑ j, X j with hs
  set N := pathM0 n + Matrix.of fun _ j => (X j : MvPolynomial (Fin (n + 1)) ℤ) with hN
  have h1 : N.det = s * (N.updateCol 0 fun _ => 1).det := by
    have hcol : (fun k => ∑ i, (fun _ => (1 : MvPolynomial (Fin (n + 1)) ℤ)) i • N k i)
        = s • fun _ => (1 : MvPolynomial (Fin (n + 1)) ℤ) := by
      funext k
      simp only [Pi.smul_apply, smul_eq_mul, one_mul, mul_one, hN, Matrix.add_apply,
        Matrix.of_apply, Finset.sum_add_distrib, pathM0_row_sum, zero_add, hs]
    have := Matrix.det_updateCol_sum N 0 fun _ => 1
    rw [hcol, one_smul, Matrix.det_updateCol_smul] at this
    exact this.symm
  have h2 : (N.updateCol 0 fun _ => 1).det
      = ((pathM0 n).updateCol 0 fun _ => 1).det := by
    rw [← Matrix.det_transpose, ← Matrix.det_transpose ((pathM0 n).updateCol 0 fun _ => 1)]
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const
      (fun j => if j = 0 then 0 else X j) 0 (if_pos rfl) fun j i => ?_
    simp only [Matrix.transpose_apply, Matrix.updateCol_apply, if_true]
    by_cases hj : j = 0
    · simp [hj]
    · simp [hj, hN]
  have h3 : ((pathM0 n).updateCol 0 fun _ => 1).det = ∑ i, (pathM0 n).adjugate 0 i := by
    have := congrFun (Matrix.cramer_eq_adjugate_mulVec (pathM0 n) fun _ => 1) 0
    rw [Matrix.cramer_apply] at this
    rw [this]
    simp only [Matrix.mulVec, dotProduct, mul_one]
  have h4 : X (Fin.last n) * ∑ i, (pathM0 n).adjugate 0 i
      = s * (pathM0 n).adjugate 0 (Fin.last n) := by
    rw [Finset.mul_sum, hs, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => X_mul_adjugate_pathM0 0 i (Fin.last n)
  have h5 : X 0 * (pathM0 n).adjugate 0 (Fin.last n) = ∏ j : Fin (n + 1), X j := by
    rw [adjugate_pathM0_zero_last, Fin.prod_univ_succ]
  calc X 0 * X (Fin.last n) * N.det
      = X 0 * s * (X (Fin.last n) * ∑ i, (pathM0 n).adjugate 0 i) := by
        rw [h1, h2, h3]; ring
    _ = s ^ 2 * (X 0 * (pathM0 n).adjugate 0 (Fin.last n)) := by rw [h4]; ring
    _ = s ^ 2 * ∏ j : Fin (n + 1), X j := by rw [h5]

/-- Principal-minor expansion of the left determinant. -/
theorem det_pathM0_add_eq_sum (n : ℕ) :
    (pathM0 n + Matrix.of fun _ j => (X j : MvPolynomial (Fin (n + 1)) ℤ)).det
      = ∑ S : Finset (Fin (n + 1)),
          monomial (ind S) ((-1) ^ S.card * minor (pathB (n + 1) - allOnes (n + 1)) S)
            * ∏ i ∈ Sᶜ, lin (pathB (n + 1)) i := by
  set E := pathB (n + 1) - allOnes (n + 1) with hE
  have h : pathM0 n + Matrix.of (fun _ j => (X j : MvPolynomial (Fin (n + 1)) ℤ))
      = Matrix.diagonal (lin (pathB (n + 1)))
        + Matrix.of fun i j => (-X j : MvPolynomial (Fin (n + 1)) ℤ) * C (E i j) := by
    ext i j : 1
    simp only [pathM0, hE, allOnes, Matrix.add_apply, Matrix.of_apply, Matrix.diagonal_apply,
      Matrix.sub_apply, map_sub, map_one]
    ring
  rw [h, det_diagonal_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  have e : (Matrix.of fun i j => (-X j : MvPolynomial (Fin (n + 1)) ℤ) * C (E i j)).submatrix
        (Subtype.val : {i // i ∈ S} → Fin (n + 1)) Subtype.val
      = Matrix.of fun a b : {i // i ∈ S} => (-X b.1) * C (E a.1 b.1) := rfl
  rw [e, det_neg_X_row, prod_neg_X, ← C_mul_prod_X, map_mul, map_pow, map_neg, map_one]
  ring

/-- The polynomial `(Σ x)^2 ∏_i L_i^k` of the path with loops. -/
noncomputable def pathPoly (n k : ℕ) : MvPolynomial (Fin (n + 1)) ℤ :=
  (∑ j : Fin (n + 1), X j) ^ 2 * ∏ i : Fin (n + 1), lin (pathB (n + 1)) i ^ k

/-- The exponent vector `k (1, …, 1) + e_first + e_last`. -/
noncomputable def pathDeg (n k : ℕ) : Fin (n + 1) →₀ ℕ :=
  expo (fun _ => k) + Finsupp.single 0 1 + Finsupp.single (Fin.last n) 1

/-- Coefficient extraction from the determinant identity. -/
theorem coeff_pathPoly_eq_coeff_det (n k : ℕ) :
    coeff (pathDeg n k) (pathPoly n k)
      = coeff (expo fun _ : Fin (n + 1) => k + 1)
          ((pathM0 n + Matrix.of fun _ j => (X j : MvPolynomial (Fin (n + 1)) ℤ)).det
            * ∏ i : Fin (n + 1), lin (pathB (n + 1)) i ^ k) := by
  set N := (pathM0 n + Matrix.of fun _ j => (X j : MvPolynomial (Fin (n + 1)) ℤ)).det with hN
  set Q := ∏ i : Fin (n + 1), lin (pathB (n + 1)) i ^ k with hQ
  have hall : ∏ j : Fin (n + 1), (X j : MvPolynomial (Fin (n + 1)) ℤ)
      = monomial (expo fun _ => 1) 1 := by
    rw [monomial_expo, map_one, one_mul]
    exact Finset.prod_congr rfl fun j _ => (pow_one _).symm
  have hends : (X 0 : MvPolynomial (Fin (n + 1)) ℤ) * X (Fin.last n)
      = monomial (Finsupp.single 0 1 + Finsupp.single (Fin.last n) 1) 1 := by
    unfold X
    rw [monomial_mul, mul_one]
  have hid : N * Q * monomial (Finsupp.single 0 1 + Finsupp.single (Fin.last n) 1) 1
      = pathPoly n k * monomial (expo fun _ => 1) 1 := by
    rw [← hends, ← hall, pathPoly, ← hQ]
    have := path_det_identity n
    rw [← hN] at this
    linear_combination Q * this
  have hdeg : pathDeg n k + expo (fun _ => 1)
      = expo (fun _ => k + 1) + (Finsupp.single 0 1 + Finsupp.single (Fin.last n) 1) := by
    ext i
    simp only [pathDeg, Finsupp.add_apply, Finsupp.coe_equivFunOnFinite_symm]
    omega
  have h := congrArg (coeff (pathDeg n k + expo fun _ => 1)) hid
  rw [coeff_mul_monomial, mul_one] at h
  rw [hdeg, coeff_mul_monomial, mul_one] at h
  exact h.symm

/-- **The H2 bridge.**  The coefficient of the path polynomial is the diagonal coefficient of
`det (1 - X (B - J)) / det (1 - X B)`. -/
theorem coeff_pathPoly_eq_ratio (n k : ℕ) :
    coeff (pathDeg n k) (pathPoly n k)
      = MvPowerSeries.coeff (expo fun _ : Fin (n + 1) => k + 1)
          ((detPoly (pathB (n + 1) - allOnes (n + 1)) : MvPowerSeries (Fin (n + 1)) ℤ)
            * genU (pathB (n + 1))) := by
  set B := pathB (n + 1) with hB
  set E := pathB (n + 1) - allOnes (n + 1) with hE
  set K : Fin (n + 1) → ℕ := fun _ => k + 1 with hK
  have hle : ∀ S : Finset (Fin (n + 1)), ind S ≤ expo K := by
    intro S i
    rw [ind_apply]
    change _ ≤ k + 1
    split_ifs <;> omega
  have hsub : ∀ S : Finset (Fin (n + 1)),
      expo K - ind S = expo fun i => k + 1 - ind S i := by
    intro S
    ext i
    rfl
  have right : MvPowerSeries.coeff (expo K)
        ((detPoly E : MvPowerSeries (Fin (n + 1)) ℤ) * genU B)
      = ∑ S : Finset (Fin (n + 1)),
          ((-1) ^ S.card * minor E S) * U B (fun i => k + 1 - ind S i) := by
    have hD : (detPoly E : MvPowerSeries (Fin (n + 1)) ℤ)
        = ∑ S : Finset (Fin (n + 1)),
            MvPowerSeries.monomial (ind S) ((-1) ^ S.card * minor E S) := by
      rw [detPoly_eq, ← coeToMvPowerSeries.ringHom_apply, map_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [C_mul_prod_X, coeToMvPowerSeries.ringHom_apply, coe_monomial]
    rw [hD, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [MvPowerSeries.coeff_monomial_mul, if_pos (hle S), coeff_genU, hsub]
    rfl
  have left : coeff (expo K)
        ((pathM0 n + Matrix.of fun _ j => (X j : MvPolynomial (Fin (n + 1)) ℤ)).det
          * ∏ i : Fin (n + 1), lin B i ^ k)
      = ∑ S : Finset (Fin (n + 1)),
          ((-1) ^ S.card * minor E S) * U B (fun i => k + 1 - ind S i) := by
    rw [det_pathM0_add_eq_sum, Finset.sum_mul, coeff_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hprod : (∏ i ∈ Sᶜ, lin B i) * ∏ i : Fin (n + 1), lin B i ^ k
        = ∏ i, lin B i ^ (k + 1 - ind S i) := by
      rw [← Fintype.prod_ite_mem Sᶜ (lin B), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [ind_apply]
      by_cases h : i ∈ S
      · simp [h, Finset.mem_compl]
      · simp [h, Finset.mem_compl, pow_succ']
    rw [mul_assoc, hprod, coeff_monomial_mul', if_pos (hle S), hsub, coeff_prod_lin_pow]
  rw [coeff_pathPoly_eq_coeff_det, ← hK, ← hB, left, right]

end SignedTables

end

/-! ## Module `H2` -/

section

/-!
Module P6b: the statement `H2` of the reduction of OEIS A331562, and its proof.

The definition `OMA.R_oeis_a331562_R1_rootcopy.H2` below reproduces, character for character, the one in
the saved reduction of A331562 (statement by Sudharsan Rajendiran; the counting method behind the
reduction is also recorded in project note #686680; reduction pull request #178092).  The original
file also imports the A331562 statement module, which `H2` does not use.  `checks/check_h2.py`
compares the two texts and re-elaborates the original under its original `open` command.

This file proves only the arithmetic hypothesis `H2`.  The counting hypothesis `H1` of that
reduction, and therefore the A331562 conjecture itself, are not proved here.
-/

namespace OMA.R_oeis_a331562_R1_rootcopy
open MvPolynomial

/-- Cubic supercongruences of the resulting explicit polynomial coefficients. -/
def H2 : Prop := ∀ n p m r : ℕ, p.Prime → 5≤p → 0 < m → 0<r →
  let value := fun k : ℕ =>
    let degree : Fin (n+1) →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j =>
      k + (if (0:Fin (n+1))=j then 1 else 0) + (if Fin.last n=j then 1 else 0))
    let P : MvPolynomial (Fin (n+1)) ℕ :=
      (∑ j : Fin (n+1), X j)^2 * ∏ i : Fin (n+1),
        (∑ j ∈ Finset.univ.filter (fun j : Fin (n+1) => |(i.val:ℤ)-(j.val:ℤ)|≤1), X j)^k
    P.coeff degree
  (value (m*p^r-1) : ℤ) ≡ (value (m*p^(r-1)-1) : ℤ) [ZMOD (p:ℤ)^(3*r)]

open SignedTables

/-- The coefficient occurring in `H2` is a diagonal coefficient of the path determinant ratio. -/
theorem h2_value_eq (n k : ℕ) :
    ((MvPolynomial.coeff
        (Finsupp.equivFunOnFinite.symm (fun j : Fin (n+1) =>
          k + (if (0:Fin (n+1))=j then 1 else 0) + (if Fin.last n=j then 1 else 0)))
        ((∑ j : Fin (n+1), (X j : MvPolynomial (Fin (n+1)) ℕ))^2 * ∏ i : Fin (n+1),
          (∑ j ∈ Finset.univ.filter (fun j : Fin (n+1) => |(i.val:ℤ)-(j.val:ℤ)|≤1), X j)^k) : ℕ) : ℤ)
      = MvPowerSeries.coeff (expo fun _ : Fin (n+1) => k + 1)
          ((detPoly (pathB (n+1) - allOnes (n+1)) : MvPowerSeries (Fin (n+1)) ℤ)
            * genU (pathB (n+1))) := by
  rw [← coeff_pathPoly_eq_ratio]
  have hdeg : Finsupp.equivFunOnFinite.symm (fun j : Fin (n+1) =>
        k + (if (0:Fin (n+1))=j then 1 else 0) + (if Fin.last n=j then 1 else 0))
      = pathDeg n k := by
    ext j
    simp only [pathDeg, Finsupp.add_apply, Finsupp.coe_equivFunOnFinite_symm,
      Finsupp.single_apply]
  have hlin : ∀ i : Fin (n+1),
      (∑ j ∈ Finset.univ.filter (fun j : Fin (n+1) => |(i.val:ℤ)-(j.val:ℤ)|≤1),
        (X j : MvPolynomial (Fin (n+1)) ℤ)) = lin (pathB (n+1)) i := by
    intro i
    rw [Finset.sum_filter, lin]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pathB, Matrix.of_apply]
    split_ifs <;> simp
  have hmap : MvPolynomial.map (Nat.castRingHom ℤ)
        ((∑ j : Fin (n+1), (X j : MvPolynomial (Fin (n+1)) ℕ))^2 * ∏ i : Fin (n+1),
          (∑ j ∈ Finset.univ.filter (fun j : Fin (n+1) => |(i.val:ℤ)-(j.val:ℤ)|≤1), X j)^k)
      = pathPoly n k := by
    rw [pathPoly]
    simp only [map_mul, map_pow, map_sum, map_prod, MvPolynomial.map_X, hlin]
  rw [← hmap, MvPolynomial.coeff_map, hdeg]
  rfl

/-- **`H2` holds**: the explicit polynomial coefficients satisfy Bala's cubic supercongruences. -/
theorem H2_holds : H2 := by
  intro n p m r hp h5 hm hr value
  have hv : ∀ k, (value k : ℤ) = MvPowerSeries.coeff (expo fun _ : Fin (n+1) => k + 1)
      ((detPoly (pathB (n+1) - allOnes (n+1)) : MvPowerSeries (Fin (n+1)) ℤ)
        * genU (pathB (n+1))) :=
    fun k => h2_value_eq n k
  have hpos : ∀ s, m * p ^ s - 1 + 1 = p ^ s * m := by
    intro s
    have : 0 < m * p ^ s := Nat.mul_pos hm (pow_pos hp.pos s)
    rw [Nat.mul_comm (p ^ s) m]
    omega
  rw [hv, hv, hpos r, hpos (r - 1)]
  refine totally_unimodular_supercongruence (pathB (n+1)) (pathB_isTotallyUnimodular (n+1))
    (support_detPoly_pathB_sub (n+1)) hp h5 hr ?_ (fun _ => m)
  rw [mul_assoc, genU_mul_detPoly, mul_one]

end OMA.R_oeis_a331562_R1_rootcopy

end

/-! ## Module `Sequence` -/

section

/-!
OEIS A331562: the number `A n k` of words with `k` copies each of `n` letters in which adjacent
letters differ by at most one.

The three definitions below are copied **unchanged** from the registered statement file
`open-math-agents/statements/oeis-a331562.lean` (git blob
`a2fccc989324f771c1bc435921d418b2704365fe`, SHA-256
`1d60e268169d0835a6d656772dd5704ff12b47ea1b478ead7958869ba24cd8fc`; credit in that file:
Sudharsan Rajendiran; licence Apache-2.0 by the repository NOTICE).  Only the namespace differs,
so that the original module can be imported next to this one; `checks/check_root.py` does that
and verifies that the definitions and the main theorem agree.
-/

namespace A331562

/-- Every value occurs exactly `k` times. -/
abbrev Balanced (n k : ℕ) (w : Fin (n * k) → Fin n) : Prop :=
  ∀ v : Fin n, (Finset.univ.filter fun i => w i = v).card = k

/-- Consecutive entries differ by at most one. -/
abbrev Smooth (n k : ℕ) (w : Fin (n * k) → Fin n) : Prop :=
  ∀ i j : Fin (n * k), j.val = i.val + 1 → |((w i : ℕ) : ℤ) - ((w j : ℕ) : ℤ)| ≤ 1

/-- A331562: `A(n,k)`. -/
noncomputable def A (n k : ℕ) : ℕ :=
  (((Finset.univ : Finset (Fin (n * k) → Fin n)).filter (Balanced n k)).filter (Smooth n k)).card

end A331562

end

/-! ## Module `Departures` -/

section

/-!
Module H1a: departure lists of finite words, and rebuilding a word from them.

For a word `w` and a letter `i`, `dep w i` is the list of letters that follow the occurrences
of `i`, in order of occurrence.  `walk L s` reads a word off a family of departure lists,
starting at `s` and always consuming the first unused departure of the current letter.

The main result, `walk_exhausts`, is a criterion for `walk L s` to use every departure.  It
needs a distinguished letter `t`, a "next step towards `t`" which is the last entry of every
other list and strictly decreases some rank, and the degree balance.  This is the sufficiency
half of the last-departure (BEST) argument; no graph theory is needed.
-/

namespace WordEnum

variable {α : Type*} [DecidableEq α]

/-- The destinations of the departures from `i`, in order of occurrence. -/
def dep : List α → α → List α
  | x :: y :: l, i => if x = i then y :: dep (y :: l) i else dep (y :: l) i
  | _, _ => []

@[simp] theorem dep_nil (i : α) : dep [] i = [] := rfl

@[simp] theorem dep_singleton (x i : α) : dep [x] i = [] := rfl

theorem dep_cons_cons (x y : α) (l : List α) (i : α) :
    dep (x :: y :: l) i = if x = i then y :: dep (y :: l) i else dep (y :: l) i := rfl

/-- Every occurrence of `i` except a final one has a departure. -/
theorem length_dep_add (x : α) (l : List α) (i : α) :
    (dep (x :: l) i).length + (if (x :: l).getLast (List.cons_ne_nil _ _) = i then 1 else 0)
      = (x :: l).count i := by
  induction l generalizing x with
  | nil => by_cases h : x = i <;> simp [h]
  | cons y l ih =>
    rw [List.getLast_cons (List.cons_ne_nil _ _), dep_cons_cons, List.count_cons, ← ih y]
    by_cases h : x = i
    · simp [h]
      omega
    · simp [h]

/-- Summed over all letters, the departures are the word without its first letter. -/
theorem sum_count_dep [Fintype α] (x : α) (l : List α) (j : α) :
    ∑ i, (dep (x :: l) i).count j = l.count j := by
  induction l generalizing x with
  | nil => simp
  | cons y l ih =>
    have h : ∀ i, (dep (x :: y :: l) i).count j
        = (dep (y :: l) i).count j + (if x = i then (if y = j then 1 else 0) else 0) := by
      intro i
      rw [dep_cons_cons]
      split_ifs with h1 h2 <;> simp [*]
    rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, ih y,
      Finset.sum_ite_eq, if_pos (Finset.mem_univ _), List.count_cons]
    simp

/-- A word is a chain for `R` exactly when every departure respects `R`. -/
theorem isChain_iff_dep (R : α → α → Prop) (x : α) (l : List α) :
    (x :: l).IsChain R ↔ ∀ i, ∀ j ∈ dep (x :: l) i, R i j := by
  induction l generalizing x with
  | nil => simp
  | cons y l ih =>
    rw [List.isChain_cons_cons, ih y]
    constructor
    · rintro ⟨hxy, h⟩ i j hj
      rw [dep_cons_cons] at hj
      split_ifs at hj with hx
      · rcases List.mem_cons.mp hj with rfl | hj
        · exact hx ▸ hxy
        · exact h i j hj
      · exact h i j hj
    · intro h
      refine ⟨h x y ?_, fun i j hj => h i j ?_⟩
      · rw [dep_cons_cons, if_pos rfl]
        exact List.mem_cons_self
      · rw [dep_cons_cons]
        split_ifs
        · exact List.mem_cons_of_mem _ hj
        · exact hj

section Walk

theorem sum_length_update_lt [Fintype α] {L : α → List α} {s y : α} {ys : List α} (h : L s = y :: ys) :
    ∑ i, (Function.update L s ys i).length < ∑ i, (L i).length := by
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨s, Finset.mem_univ _, ?_⟩
  · by_cases e : i = s
    · subst e
      rw [Function.update_self, h]
      simp
    · rw [Function.update_of_ne e]
  · rw [Function.update_self, h]
    simp

/-- Read a word off the departure lists `L`, starting at `s`. -/
def walk [Fintype α] (L : α → List α) (s : α) : List α :=
  match _h : L s with
  | [] => [s]
  | y :: ys => s :: walk (Function.update L s ys) y
termination_by ∑ i, (L i).length
decreasing_by exact sum_length_update_lt _h

variable [Fintype α]

theorem walk_of_nil {L : α → List α} {s : α} (h : L s = []) : walk L s = [s] := by
  rw [walk]
  split
  · rfl
  · rename_i y ys e
    rw [h] at e
    cases e

theorem walk_of_cons {L : α → List α} {s y : α} {ys : List α} (h : L s = y :: ys) :
    walk L s = s :: walk (Function.update L s ys) y := by
  rw [walk]
  split
  · rename_i e
    rw [h] at e
    cases e
  · rename_i y' ys' e
    rw [h] at e
    cases e
    rfl

theorem walk_eq_cons (L : α → List α) (s : α) : ∃ l, walk L s = s :: l := by
  cases h : L s with
  | nil => exact ⟨[], walk_of_nil h⟩
  | cons y ys => exact ⟨_, walk_of_cons h⟩

/-- Rebuilding a word from its own departure lists returns the word. -/
theorem walk_dep (x : α) (l : List α) : walk (dep (x :: l)) x = x :: l := by
  induction l generalizing x with
  | nil => exact walk_of_nil rfl
  | cons y l ih =>
    have h : dep (x :: y :: l) x = y :: dep (y :: l) x := by rw [dep_cons_cons, if_pos rfl]
    have e : Function.update (dep (x :: y :: l)) x (dep (y :: l) x) = dep (y :: l) := by
      funext i
      by_cases hi : i = x
      · subst hi
        rw [Function.update_self]
      · rw [Function.update_of_ne hi, dep_cons_cons, if_neg (Ne.symm hi)]
    rw [walk_of_cons h, e, ih y]

/-- The traversal uses a prefix of every list, and the list of its final letter completely. -/
theorem walk_prefix (L : α → List α) (s : α) :
    ∃ rest : α → List α, (∀ i, dep (walk L s) i ++ rest i = L i)
      ∧ ∀ e, (walk L s).getLast? = some e → rest e = [] := by
  induction L, s using walk.induct with
  | case1 L s h =>
    refine ⟨L, fun i => by rw [walk_of_nil h, dep_singleton, List.nil_append], fun e he => ?_⟩
    rw [walk_of_nil h] at he
    simp at he
    exact he ▸ h
  | case2 L s y ys h ih =>
    obtain ⟨rest, h1, h2⟩ := ih
    obtain ⟨l, hl⟩ := walk_eq_cons (Function.update L s ys) y
    have hw : walk L s = s :: y :: l := by rw [walk_of_cons h, hl]
    refine ⟨rest, fun i => ?_, fun e he => h2 e ?_⟩
    · have hi := h1 i
      rw [hl] at hi
      rw [hw, dep_cons_cons]
      by_cases e : s = i
      · subst e
        rw [if_pos rfl, List.cons_append, hi, Function.update_self, h]
      · rw [if_neg e, hi, Function.update_of_ne (Ne.symm e)]
    · rw [hw, List.getLast?_cons_cons] at he
      rw [hl]
      exact he

/-- **Exhaustion criterion.**  Suppose that every letter `i ≠ t` has `next i` as the last entry
of its departure list, that `next` strictly decreases `rank` away from `t`, and that the lists
satisfy the degree balance of a walk from `s` to `t`.  Then the traversal from `s` uses every
departure and ends at `t`. -/
theorem walk_exhausts (L : α → List α) (s t : α) (next : α → α) (rank : α → ℕ)
    (hrank : ∀ i, i ≠ t → rank (next i) < rank i)
    (hlast : ∀ i, i ≠ t → (L i).getLast? = some (next i))
    (hbal : ∀ j, (L j).length + (if t = j then 1 else 0)
      = (∑ i, (L i).count j) + (if s = j then 1 else 0)) :
    dep (walk L s) = L ∧ (walk L s).getLast? = some t := by
  obtain ⟨rest, h1, h2⟩ := walk_prefix L s
  obtain ⟨l, hl⟩ := walk_eq_cons L s
  set e := (s :: l).getLast (List.cons_ne_nil _ _) with he
  have hre : rest e = [] := h2 e (by rw [hl, List.getLast?_eq_some_getLast])
  have key : ∀ j, (rest j).length + (if t = j then 1 else 0)
      = (∑ i, (rest i).count j) + (if e = j then 1 else 0) := by
    intro j
    have a := length_dep_add s l j
    rw [← he, List.count_cons] at a
    simp only [beq_iff_eq] at a
    have b := sum_count_dep s l j
    have c : (L j).length = (dep (s :: l) j).length + (rest j).length := by
      rw [← h1 j, hl, List.length_append]
    have d : ∑ i, (L i).count j
        = (∑ i, (dep (s :: l) i).count j) + ∑ i, (rest i).count j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [← h1 i, hl, List.count_append]
    have f := hbal j
    omega
  have hte : t = e := by
    have := key e
    rw [hre, if_pos rfl, List.length_nil] at this
    split_ifs at this with h
    · exact h
    · omega
  have key' : ∀ j, (rest j).length = ∑ i, (rest i).count j := by
    intro j
    have := key j
    rw [← hte] at this
    omega
  have all : ∀ i, rest i = [] := by
    intro i
    induction hn : rank i using Nat.strong_induction_on generalizing i with
    | _ n ih =>
      by_cases hi : i = t
      · rw [hi, hte, hre]
      by_contra hne
      have hmem : next i ∈ rest i := by
        have h3 := hlast i hi
        rw [← h1 i, List.getLast?_append_of_ne_nil _ hne] at h3
        exact List.mem_of_getLast? h3
      have hpos : 0 < ∑ i', (rest i').count (next i) :=
        lt_of_lt_of_le (List.count_pos_iff.mpr hmem)
          (Finset.single_le_sum (f := fun i' => (rest i').count (next i))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      rw [← key'] at hpos
      have := ih (rank (next i)) (hn ▸ hrank i hi) (next i) rfl
      rw [this] at hpos
      simp at hpos
  constructor
  · funext i
    have := h1 i
    rwa [all i, List.append_nil] at this
  · rw [hl, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), ← he, ← hte]

end Walk

end WordEnum

end

/-! ## Module `PathWords` -/

section

/-!
Module H1b: geometry of last departures for words on the path with a loop at every vertex.

If `i` is not the final letter of such a word and occurs in it, its last departure goes one
step towards the final letter: the rest of the word never returns to `i`, so it stays on one
side of `i`, and that side must be the side of the final letter.
-/

namespace WordEnum

variable {d : ℕ}

/-- Letters that may be adjacent: equal or neighbouring on the path. -/
def PathAdj (i j : Fin d) : Prop := |(i.val : ℤ) - (j.val : ℤ)| ≤ 1

instance : DecidableRel (PathAdj (d := d)) := fun i j =>
  inferInstanceAs (Decidable (|(i.val : ℤ) - (j.val : ℤ)| ≤ 1))

theorem pathAdj_iff {i j : Fin d} : PathAdj i j ↔ i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1 := by
  rw [PathAdj, abs_le]
  omega

/-- The neighbour of `i` one step closer to `t` (and `t` itself for `i = t`). -/
def toward (t i : Fin d) : Fin d :=
  if h : i.val < t.val then ⟨i.val + 1, by omega⟩
  else if _h' : t.val < i.val then ⟨i.val - 1, by omega⟩ else i

theorem val_toward (t i : Fin d) :
    (toward t i).val = if i.val < t.val then i.val + 1
      else if t.val < i.val then i.val - 1 else i.val := by
  unfold toward
  split_ifs <;> rfl

theorem pathAdj_toward (t i : Fin d) : PathAdj i (toward t i) := by
  rw [pathAdj_iff, val_toward]
  split_ifs <;> omega

theorem dist_toward_lt {t i : Fin d} (h : i ≠ t) :
    Nat.dist (toward t i).val t.val < Nat.dist i.val t.val := by
  have : i.val ≠ t.val := fun e => h (Fin.ext e)
  simp only [Nat.dist, val_toward]
  split_ifs <;> omega

/-- A path word that starts below `i` and avoids `i` ends below `i`. -/
theorem getLast_lt_of_not_mem (i y : Fin d) (l : List (Fin d)) (hc : (y :: l).IsChain PathAdj)
    (hi : i ∉ y :: l) (hy : y.val < i.val) :
    ((y :: l).getLast (List.cons_ne_nil _ _)).val < i.val := by
  induction l generalizing y with
  | nil => simpa using hy
  | cons z l ih =>
    rw [List.getLast_cons (List.cons_ne_nil _ _)]
    rw [List.isChain_cons_cons, pathAdj_iff] at hc
    rw [List.mem_cons, not_or] at hi
    have hz : z.val ≠ i.val := fun e => hi.2 (List.mem_cons.mpr (Or.inl (Fin.ext e).symm))
    exact ih z hc.2 hi.2 (by omega)

/-- A path word that starts above `i` and avoids `i` ends above `i`. -/
theorem lt_getLast_of_not_mem (i y : Fin d) (l : List (Fin d)) (hc : (y :: l).IsChain PathAdj)
    (hi : i ∉ y :: l) (hy : i.val < y.val) :
    i.val < ((y :: l).getLast (List.cons_ne_nil _ _)).val := by
  induction l generalizing y with
  | nil => simpa using hy
  | cons z l ih =>
    rw [List.getLast_cons (List.cons_ne_nil _ _)]
    rw [List.isChain_cons_cons, pathAdj_iff] at hc
    rw [List.mem_cons, not_or] at hi
    have hz : z.val ≠ i.val := fun e => hi.2 (List.mem_cons.mpr (Or.inl (Fin.ext e).symm))
    exact ih z hc.2 hi.2 (by omega)

/-- **Forced last departure.**  In a path word, the last departure from a letter other than the
final one goes one step towards the final letter. -/
theorem getLast?_dep_eq_toward (x : Fin d) (l : List (Fin d)) (hc : (x :: l).IsChain PathAdj)
    (i : Fin d) (hmem : i ∈ x :: l) (hne : i ≠ (x :: l).getLast (List.cons_ne_nil _ _)) :
    (dep (x :: l) i).getLast?
      = some (toward ((x :: l).getLast (List.cons_ne_nil _ _)) i) := by
  induction l generalizing x with
  | nil =>
    rw [List.mem_singleton] at hmem
    exact absurd hmem hne
  | cons y l ih =>
    rw [List.getLast_cons (List.cons_ne_nil _ _)] at hne ⊢
    have hc' := List.isChain_cons_cons.mp hc
    by_cases hlater : i ∈ y :: l
    · have h := ih y hc'.2 hlater hne
      have hnil : dep (y :: l) i ≠ [] := fun e => by
        rw [e] at h
        simp at h
      rw [dep_cons_cons]
      split_ifs
      · rw [List.getLast?_cons_of_ne_nil hnil, h]
      · exact h
    · have hix : i = x := by
        rcases List.mem_cons.mp hmem with e | e
        · exact e
        · exact absurd e hlater
      have hempty : dep (y :: l) i = [] := by
        have := length_dep_add y l i
        rw [List.count_eq_zero_of_not_mem hlater] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      rw [dep_cons_cons, if_pos hix.symm, hempty, List.getLast?_singleton]
      congr 1
      have hadj := pathAdj_iff.mp hc'.1
      rw [← hix] at hadj
      have hyi : y.val ≠ i.val := fun e => hlater (List.mem_cons.mpr (Or.inl (Fin.ext e).symm))
      have hti : ((y :: l).getLast (List.cons_ne_nil _ _)).val ≠ i.val :=
        fun e => hne (Fin.ext e).symm
      apply Fin.ext
      rw [val_toward]
      split_ifs with h1 h2
      · by_contra hbad
        have := getLast_lt_of_not_mem i y l hc'.2 hlater (by omega)
        omega
      · by_contra hbad
        have := lt_getLast_of_not_mem i y l hc'.2 hlater (by omega)
        omega
      · omega

/-- The forced edges towards `t` enter `j` once in total, minus one for each end of the path
that `j` is, plus one if `j = t`.  On the one-vertex path both ends are counted. -/
theorem sum_toward {n : ℕ} (t j : Fin (n + 1)) :
    (∑ i : Fin (n + 1), if i ≠ t ∧ toward t i = j then 1 else 0)
        + (if (0 : Fin (n + 1)) = j then 1 else 0) + (if Fin.last n = j then 1 else 0)
      = 1 + (if t = j then 1 else 0) := by
  have split : ∀ i : Fin (n + 1), (if i ≠ t ∧ toward t i = j then (1 : ℕ) else 0)
      = (if i.val + 1 = j.val then (if j.val ≤ t.val then 1 else 0) else 0)
        + (if i.val = j.val + 1 then (if t.val ≤ j.val then 1 else 0) else 0) := by
    intro i
    simp only [ne_eq, Fin.ext_iff, val_toward]
    split_ifs <;> omega
  have below : (∑ i : Fin (n + 1), if i.val + 1 = j.val then
        (if j.val ≤ t.val then (1 : ℕ) else 0) else 0)
      = if 0 < j.val then (if j.val ≤ t.val then 1 else 0) else 0 := by
    by_cases h : 0 < j.val
    · rw [if_pos h, Finset.sum_eq_single (⟨j.val - 1, by omega⟩ : Fin (n + 1))]
      · rw [if_pos (show j.val - 1 + 1 = j.val by omega)]
      · intro i _ hi
        refine if_neg fun e => hi (Fin.ext ?_)
        change i.val = j.val - 1
        omega
      · exact fun c => absurd (Finset.mem_univ _) c
    · rw [if_neg h]
      exact Finset.sum_eq_zero fun i _ => if_neg (by omega)
  have above : (∑ i : Fin (n + 1), if i.val = j.val + 1 then
        (if t.val ≤ j.val then (1 : ℕ) else 0) else 0)
      = if j.val < n then (if t.val ≤ j.val then 1 else 0) else 0 := by
    by_cases h : j.val < n
    · rw [if_pos h, Finset.sum_eq_single (⟨j.val + 1, by omega⟩ : Fin (n + 1))]
      · rw [if_pos rfl]
      · intro i _ hi
        exact if_neg fun e => hi (Fin.ext e)
      · exact fun c => absurd (Finset.mem_univ _) c
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun i _ => if_neg ?_
      have := i.isLt
      omega
  rw [Finset.sum_congr rfl fun i _ => split i, Finset.sum_add_distrib, below, above]
  have ht := t.isLt
  have hj := j.isLt
  simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last]
  split_ifs <;> omega

end WordEnum

end

/-! ## Module `Reconstruction` -/

section

/-!
Module H1c: path words with all multiplicities `k + 1`, and their free departure lists.

A path word is rebuilt from its first letter `s`, its last letter `t` and, for every letter,
the ordered list of `k` *free* departures: all departures, except that the last departure of a
letter other than `t` is forced (it goes one step towards `t`) and is left out.  Conversely
every such family with the right destination counts comes from exactly one word.
-/

namespace WordEnum

variable {n k : ℕ}

/-- A word on the path with `n + 1` vertices and all loops, with every letter used `k + 1`
times. -/
def IsPathWord (k : ℕ) (w : List (Fin (n + 1))) : Prop :=
  w.IsChain PathAdj ∧ ∀ v, w.count v = k + 1

/-- Remove the forced departure from every list. -/
def freeLists (t : Fin (n + 1)) (w : List (Fin (n + 1))) : Fin (n + 1) → List (Fin (n + 1)) :=
  fun i => if i = t then dep w i else (dep w i).dropLast

/-- Append the forced departure to every list. -/
def fullLists (t : Fin (n + 1)) (G : Fin (n + 1) → List (Fin (n + 1))) :
    Fin (n + 1) → List (Fin (n + 1)) :=
  fun i => if i = t then G i else G i ++ [toward t i]

/-- Admissible free data for a word from `s` to `t`: `k` ordered adjacent destinations for every
letter, with the destination counts prescribed in total. -/
def IsFreeData (k : ℕ) (s t : Fin (n + 1)) (G : Fin (n + 1) → List (Fin (n + 1))) : Prop :=
  (∀ i, (G i).length = k) ∧ (∀ i, ∀ j ∈ G i, PathAdj i j)
    ∧ ∀ j, (∑ i, (G i).count j) + (if s = j then 1 else 0) + (if t = j then 1 else 0)
        = k + (if (0 : Fin (n + 1)) = j then 1 else 0) + (if Fin.last n = j then 1 else 0)

theorem sum_count_fullLists (t : Fin (n + 1)) (G : Fin (n + 1) → List (Fin (n + 1)))
    (j : Fin (n + 1)) :
    ∑ i, (fullLists t G i).count j
      = (∑ i, (G i).count j) + ∑ i, if i ≠ t ∧ toward t i = j then 1 else 0 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold fullLists
  by_cases h : i = t
  · simp [h]
  · by_cases e : toward t i = j <;> simp [h, e, List.count_append]

/-- Extraction: the free lists of a path word are admissible, and determine all its departure
lists. -/
theorem extract (x : Fin (n + 1)) (l : List (Fin (n + 1))) (h : IsPathWord k (x :: l)) :
    let t := (x :: l).getLast (List.cons_ne_nil _ _)
    fullLists t (freeLists t (x :: l)) = dep (x :: l)
      ∧ IsFreeData k x t (freeLists t (x :: l)) := by
  intro t
  have hfull : fullLists t (freeLists t (x :: l)) = dep (x :: l) := by
    funext i
    unfold fullLists freeLists
    by_cases hi : i = t
    · simp [hi]
    · rw [if_neg hi, if_neg hi]
      refine List.dropLast_append_getLast? _ ?_
      have hmem : i ∈ x :: l := List.count_pos_iff.mp (by rw [h.2]; omega)
      exact getLast?_dep_eq_toward x l h.1 i hmem hi
  have hlen : ∀ i, (dep (x :: l) i).length + (if t = i then 1 else 0) = k + 1 := fun i => by
    rw [length_dep_add, h.2]
  refine ⟨hfull, fun i => ?_, fun i j hj => ?_, fun j => ?_⟩
  · have := hlen i
    unfold freeLists
    by_cases hi : i = t
    · rw [if_pos hi]
      rw [if_pos hi.symm] at this
      omega
    · rw [if_neg hi, List.length_dropLast]
      rw [if_neg (Ne.symm hi)] at this
      omega
  · refine (isChain_iff_dep PathAdj x l).mp h.1 i j ?_
    unfold freeLists at hj
    split_ifs at hj
    · exact hj
    · exact List.mem_of_mem_dropLast hj
  · have a := sum_count_fullLists t (freeLists t (x :: l)) j
    rw [hfull, sum_count_dep] at a
    have b := h.2 j
    rw [List.count_cons] at b
    simp only [beq_iff_eq] at b
    have c := sum_toward t j
    omega

/-- Reconstruction: admissible data rebuild to a path word with exactly these departures,
from `s` to `t`. -/
theorem rebuild {s t : Fin (n + 1)} {G : Fin (n + 1) → List (Fin (n + 1))}
    (h : IsFreeData k s t G) :
    dep (walk (fullLists t G) s) = fullLists t G
      ∧ (walk (fullLists t G) s).getLast? = some t
      ∧ IsPathWord k (walk (fullLists t G) s) := by
  have hlen : ∀ j, (fullLists t G j).length + (if t = j then 1 else 0) = k + 1 := by
    intro j
    unfold fullLists
    by_cases hj : j = t
    · rw [if_pos hj, if_pos hj.symm, h.1]
    · rw [if_neg hj, if_neg (Ne.symm hj), List.length_append, h.1]
      rfl
  have hbal : ∀ j, (fullLists t G j).length + (if t = j then 1 else 0)
      = (∑ i, (fullLists t G i).count j) + (if s = j then 1 else 0) := by
    intro j
    rw [hlen, sum_count_fullLists]
    have a := h.2.2 j
    have b := sum_toward t j
    omega
  have hlast : ∀ i, i ≠ t → (fullLists t G i).getLast? = some (toward t i) := by
    intro i hi
    unfold fullLists
    rw [if_neg hi, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast?_singleton]
  obtain ⟨hdep, hend⟩ := walk_exhausts (fullLists t G) s t (toward t)
    (fun i => Nat.dist i.val t.val) (fun i hi => dist_toward_lt hi) hlast hbal
  refine ⟨hdep, hend, ?_⟩
  obtain ⟨l, hl⟩ := walk_eq_cons (fullLists t G) s
  rw [hl] at hdep hend ⊢
  have hgl : (s :: l).getLast (List.cons_ne_nil _ _) = t := by
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hend
    exact Option.some.inj hend
  refine ⟨(isChain_iff_dep PathAdj s l).mpr fun i j hj => ?_, fun v => ?_⟩
  · rw [hdep] at hj
    unfold fullLists at hj
    split_ifs at hj
    · exact h.2.1 i j hj
    · rcases List.mem_append.mp hj with hj | hj
      · exact h.2.1 i j hj
      · rw [List.mem_singleton] at hj
        rw [hj]
        exact pathAdj_toward t i
  · rw [← length_dep_add s l v, hgl, hdep, hlen]

end WordEnum

end

/-! ## Module `WordCount` -/

section

/-!
Module H1d: path words are counted by one coefficient of an explicit polynomial.

* `card_pathWords`: words of length `(n + 1) (k + 1)` are in bijection with triples
  (first letter, last letter, free departure lists).
* `coeff_pathProduct`: those triples are what the coefficient of
  `x^(k, …, k) x_first x_last` in `(Σ x)^2 ∏_i (Σ_{j adjacent to i} x_j)^k` counts.
-/

namespace WordEnum

open Finset MvPolynomial

variable {n k : ℕ}

theorem count_ofFn {α : Type*} [DecidableEq α] :
    ∀ {m : ℕ} (f : Fin m → α) (j : α), (List.ofFn f).count j = ∑ a, if f a = j then 1 else 0
  | 0, f, j => by simp
  | m + 1, f, j => by
    rw [List.ofFn_succ, List.count_cons, count_ofFn, Fin.sum_univ_succ, add_comm]
    simp

theorem ofFn_getD {α : Type*} (l : List α) {m : ℕ} (h : l.length = m) (d : α) :
    List.ofFn (fun a : Fin m => l.getD a.val d) = l := by
  refine List.ext_getElem (by simp [h]) fun i h1 h2 => ?_
  rw [List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2,
    Option.getD_some]

theorem length_of_isPathWord {w : List (Fin (n + 1))} (h : IsPathWord k w) :
    w.length = (n + 1) * (k + 1) := by
  have e : ∑ v : Fin (n + 1), w.count v = w.length := by
    have := Multiset.sum_count_eq_card (s := (Finset.univ : Finset (Fin (n + 1))))
      (m := (w : Multiset (Fin (n + 1)))) (fun a _ => Finset.mem_univ a)
    simpa using this
  rw [← e, Finset.sum_congr rfl fun v _ => h.2 v, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- The words, as functions on the positions. -/
def pathWords (n k : ℕ) : Finset (Fin ((n + 1) * (k + 1)) → Fin (n + 1)) :=
  haveI : DecidablePred fun w : Fin ((n + 1) * (k + 1)) → Fin (n + 1) =>
      IsPathWord k (List.ofFn w) := fun _ => by unfold IsPathWord; infer_instance
  univ.filter fun w => IsPathWord k (List.ofFn w)

theorem mem_pathWords {w : Fin ((n + 1) * (k + 1)) → Fin (n + 1)} :
    w ∈ pathWords n k ↔ IsPathWord k (List.ofFn w) := by
  simp [pathWords]

/-- The triples (first letter, last letter, free departure lists). -/
def freeData (n k : ℕ) :
    Finset (Fin (n + 1) × Fin (n + 1) × (Fin (n + 1) → Fin k → Fin (n + 1))) :=
  haveI : DecidablePred fun x : Fin (n + 1) × Fin (n + 1) × (Fin (n + 1) → Fin k → Fin (n + 1)) =>
      IsFreeData k x.1 x.2.1 (fun i => List.ofFn (x.2.2 i)) := fun _ => by
    unfold IsFreeData; infer_instance
  univ.filter fun x => IsFreeData k x.1 x.2.1 (fun i => List.ofFn (x.2.2 i))

theorem mem_freeData {x : Fin (n + 1) × Fin (n + 1) × (Fin (n + 1) → Fin k → Fin (n + 1))} :
    x ∈ freeData n k ↔ IsFreeData k x.1 x.2.1 (fun i => List.ofFn (x.2.2 i)) := by
  simp [freeData]

theorem card_pathWords (n k : ℕ) : (pathWords n k).card = (freeData n k).card := by
  have hN : 0 < (n + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  set first : Fin ((n + 1) * (k + 1)) := ⟨0, hN⟩ with hfirst
  set final : Fin ((n + 1) * (k + 1)) := ⟨(n + 1) * (k + 1) - 1, by omega⟩ with hfinal
  set φ : (Fin ((n + 1) * (k + 1)) → Fin (n + 1))
      → Fin (n + 1) × Fin (n + 1) × (Fin (n + 1) → Fin k → Fin (n + 1)) :=
    fun w => (w first, w final, fun i a => (freeLists (w final) (List.ofFn w) i).getD a.val i)
    with hφ
  -- what `φ` records about a word
  have spec : ∀ w ∈ pathWords n k,
      IsFreeData k (w first) (w final) (freeLists (w final) (List.ofFn w))
      ∧ (fun i => List.ofFn ((φ w).2.2 i)) = freeLists (w final) (List.ofFn w)
      ∧ walk (fullLists (w final) (freeLists (w final) (List.ofFn w))) (w first)
          = List.ofFn w := by
    intro w hw
    rw [mem_pathWords] at hw
    have hne : List.ofFn w ≠ [] := by
      rw [Ne, List.ofFn_eq_nil_iff]
      omega
    obtain ⟨x, l, hl⟩ := List.exists_cons_of_ne_nil hne
    have hx : x = w first := by
      have := List.head_ofFn hne
      simp only [hl, List.head_cons] at this
      exact this
    have ht : (x :: l).getLast (List.cons_ne_nil _ _) = w final := by
      have := List.getLast_ofFn hne
      simp only [hl] at this
      exact this
    have h := extract x l (hl ▸ hw)
    simp only [ht] at h
    rw [← hl, hx] at h
    refine ⟨h.2, ?_, ?_⟩
    · funext i
      exact ofFn_getD _ (h.2.1 i) i
    · rw [h.1, hl, ← hx, walk_dep]
  refine Finset.card_bij (fun w _ => φ w) (fun w hw => ?_) (fun w hw w' hw' e => ?_)
    (fun x hx => ?_)
  · rw [mem_freeData, (spec w hw).2.1]
    exact (spec w hw).1
  · have e1 : w first = w' first := congrArg Prod.fst e
    have e2 : w final = w' final := congrArg (fun x => x.2.1) e
    have e3 : freeLists (w final) (List.ofFn w) = freeLists (w' final) (List.ofFn w') := by
      rw [← (spec w hw).2.1, ← (spec w' hw').2.1, e]
    apply List.ofFn_injective
    rw [← (spec w hw).2.2, ← (spec w' hw').2.2, e3, e1, e2]
  · obtain ⟨s, t, F⟩ := x
    rw [mem_freeData] at hx
    set G : Fin (n + 1) → List (Fin (n + 1)) := fun i => List.ofFn (F i) with hG
    obtain ⟨hdep, hend, hword⟩ := rebuild hx
    set u := walk (fullLists t G) s with hu
    set w : Fin ((n + 1) * (k + 1)) → Fin (n + 1) := fun a => u.getD a.val s with hw
    have hwu : List.ofFn w = u := ofFn_getD u (length_of_isPathWord hword) s
    have hmem : w ∈ pathWords n k := by
      rw [mem_pathWords, hwu]
      exact hword
    have hne : List.ofFn w ≠ [] := by
      rw [Ne, List.ofFn_eq_nil_iff]
      omega
    have hs : w first = s := by
      have h1 := List.head_ofFn hne
      obtain ⟨l, hl⟩ := walk_eq_cons (fullLists t G) s
      have h2 : (List.ofFn w).head? = some s := by
        rw [hwu, hu, hl, List.head?_cons]
      rw [List.head?_eq_some_head hne] at h2
      exact h1.symm.trans (Option.some.inj h2)
    have ht : w final = t := by
      have h1 := List.getLast_ofFn hne
      have h2 : (List.ofFn w).getLast? = some t := by
        rw [hwu]
        exact hend
      rw [List.getLast?_eq_some_getLast hne] at h2
      exact h1.symm.trans (Option.some.inj h2)
    have hfree : freeLists t (List.ofFn w) = G := by
      funext i
      rw [hwu]
      unfold freeLists
      rw [hdep]
      unfold fullLists
      by_cases hi : i = t
      · rw [if_pos hi, if_pos hi]
      · rw [if_neg hi, if_neg hi, List.dropLast_concat]
    refine ⟨w, hmem, ?_⟩
    have h3 := (spec w hmem).2.1
    rw [ht, hfree] at h3
    have hF : (φ w).2.2 = F := by
      funext i
      exact List.ofFn_injective (congrFun h3 i)
    exact Prod.ext hs (Prod.ext ht hF)

/-- The exponent vector of the monomial attached to a triple. -/
noncomputable def dataExp (x : Fin (n + 1) × Fin (n + 1) × (Fin (n + 1) → Fin k → Fin (n + 1))) :
    Fin (n + 1) →₀ ℕ :=
  Finsupp.single x.1 1 + Finsupp.single x.2.1 1 + ∑ i, ∑ a, Finsupp.single (x.2.2 i a) 1

theorem dataExp_apply
    (x : Fin (n + 1) × Fin (n + 1) × (Fin (n + 1) → Fin k → Fin (n + 1))) (j : Fin (n + 1)) :
    dataExp x j = (∑ i, (List.ofFn (x.2.2 i)).count j) + (if x.1 = j then 1 else 0)
      + (if x.2.1 = j then 1 else 0) := by
  have h : (∑ i, ∑ a, Finsupp.single (x.2.2 i a) 1) j = ∑ i, (List.ofFn (x.2.2 i)).count j := by
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.finsetSum_apply, count_ofFn]
    exact Finset.sum_congr rfl fun a _ => Finsupp.single_apply
  rw [dataExp, Finsupp.add_apply, Finsupp.add_apply, h, Finsupp.single_apply,
    Finsupp.single_apply]
  omega

/-- Expansion of the product: one monomial for every choice of two letters and, for every letter
`i`, an ordered list of `k` neighbours of `i`. -/
theorem pathProduct_eq_sum (n k : ℕ) :
    (∑ j : Fin (n + 1), (X j : MvPolynomial (Fin (n + 1)) ℕ)) ^ 2 * ∏ i : Fin (n + 1),
        (∑ j ∈ univ.filter (fun j : Fin (n + 1) => |(i.val : ℤ) - (j.val : ℤ)| ≤ 1), X j) ^ k
      = ∑ x ∈ univ ×ˢ (univ ×ˢ Fintype.piFinset fun i : Fin (n + 1) =>
            Fintype.piFinset fun _ : Fin k =>
              univ.filter (fun j : Fin (n + 1) => |(i.val : ℤ) - (j.val : ℤ)| ≤ 1)),
          monomial (dataExp x) 1 := by
  set N : Fin (n + 1) → Finset (Fin (n + 1)) := fun i =>
    univ.filter (fun j : Fin (n + 1) => |(i.val : ℤ) - (j.val : ℤ)| ≤ 1) with hN
  have hpow : ∀ i : Fin (n + 1), (∑ j ∈ N i, (X j : MvPolynomial (Fin (n + 1)) ℕ)) ^ k
      = ∑ f ∈ Fintype.piFinset (fun _ : Fin k => N i), ∏ a, X (f a) := by
    intro i
    rw [← Fin.prod_const, Finset.prod_univ_sum]
  have hprod : ∏ i, (∑ j ∈ N i, (X j : MvPolynomial (Fin (n + 1)) ℕ)) ^ k
      = ∑ F ∈ Fintype.piFinset (fun i => Fintype.piFinset (fun _ : Fin k => N i)),
          ∏ i, ∏ a, X (F i a) := by
    rw [Finset.prod_congr rfl fun i _ => hpow i, Finset.prod_univ_sum]
  have hmono : ∀ x : Fin (n + 1) × Fin (n + 1) × (Fin (n + 1) → Fin k → Fin (n + 1)),
      (monomial (dataExp x) 1 : MvPolynomial (Fin (n + 1)) ℕ)
        = X x.1 * (X x.2.1 * ∏ i, ∏ a, X (x.2.2 i a)) := by
    intro x
    have h : ∏ i, ∏ a, (X (x.2.2 i a) : MvPolynomial (Fin (n + 1)) ℕ)
        = monomial (∑ i, ∑ a, Finsupp.single (x.2.2 i a) 1) 1 := by
      rw [monomial_sum_one]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [monomial_sum_one]
      rfl
    rw [h]
    unfold X
    rw [monomial_mul, monomial_mul, one_mul, one_mul, dataExp, add_assoc]
  rw [hprod, sq, Finset.sum_product, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [hmono, mul_assoc]

/-- The coefficient counts the admissible triples. -/
theorem coeff_pathProduct (n k : ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm (fun j : Fin (n + 1) =>
        k + (if (0 : Fin (n + 1)) = j then 1 else 0) + (if Fin.last n = j then 1 else 0)))
      ((∑ j : Fin (n + 1), (X j : MvPolynomial (Fin (n + 1)) ℕ)) ^ 2 * ∏ i : Fin (n + 1),
        (∑ j ∈ univ.filter (fun j : Fin (n + 1) => |(i.val : ℤ) - (j.val : ℤ)| ≤ 1), X j) ^ k)
      = (freeData n k).card := by
  classical
  rw [pathProduct_eq_sum, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_boole, Nat.cast_id]
  congr 1
  ext x
  rw [Finset.mem_filter, mem_freeData]
  have hdeg : dataExp x = Finsupp.equivFunOnFinite.symm (fun j : Fin (n + 1) =>
        k + (if (0 : Fin (n + 1)) = j then 1 else 0) + (if Fin.last n = j then 1 else 0))
      ↔ ∀ j, (∑ i, (List.ofFn (x.2.2 i)).count j) + (if x.1 = j then 1 else 0)
          + (if x.2.1 = j then 1 else 0)
        = k + (if (0 : Fin (n + 1)) = j then 1 else 0) + (if Fin.last n = j then 1 else 0) := by
    rw [Finsupp.ext_iff]
    refine forall_congr' fun j => ?_
    rw [dataExp_apply]
    rfl
  have hadj : x ∈ univ ×ˢ (univ ×ˢ Fintype.piFinset fun i : Fin (n + 1) =>
        Fintype.piFinset fun _ : Fin k =>
          univ.filter (fun j : Fin (n + 1) => |(i.val : ℤ) - (j.val : ℤ)| ≤ 1))
      ↔ ∀ i, ∀ j ∈ List.ofFn (x.2.2 i), PathAdj i j := by
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      Finset.mem_filter, List.forall_mem_ofFn_iff]
    rfl
  rw [hadj, hdeg, IsFreeData]
  simp only [List.length_ofFn, implies_true, true_and]

/-- **Path word enumeration.**  The number of path words with all multiplicities `k + 1` is a
coefficient of `(Σ x)^2 ∏_i (Σ_{j adjacent to i} x_j)^k`. -/
theorem card_pathWords_eq_coeff (n k : ℕ) :
    (pathWords n k).card
      = coeff (Finsupp.equivFunOnFinite.symm (fun j : Fin (n + 1) =>
          k + (if (0 : Fin (n + 1)) = j then 1 else 0) + (if Fin.last n = j then 1 else 0)))
        ((∑ j : Fin (n + 1), (X j : MvPolynomial (Fin (n + 1)) ℕ)) ^ 2 * ∏ i : Fin (n + 1),
          (∑ j ∈ univ.filter (fun j : Fin (n + 1) => |(i.val : ℤ) - (j.val : ℤ)| ≤ 1), X j) ^ k) := by
  rw [coeff_pathProduct, card_pathWords]

end WordEnum

end

/-! ## Module `H1` -/

section

/-!
Module H1e: the counting hypothesis `H1` of the reduction of OEIS A331562, proved directly.

`OMA.R_oeis_a331562_R1_rootcopy.H1` below reproduces, character for character, the definition in the
saved reduction (statement by Sudharsan Rajendiran; the start/end and last-departure counting
method is described in that file's header and in project note #686680).  The proof here is an
independent formalisation by direct last-departure enumeration: no competing proof was read or
used.  Here `A` is `A331562.A`, a verbatim copy of the registered definition.
-/

namespace A331562

open WordEnum

variable {n k : ℕ}

theorem balanced_iff (w : Fin (n * k) → Fin n) :
    Balanced n k w ↔ ∀ v, (List.ofFn w).count v = k := by
  refine forall_congr' fun v => ?_
  rw [count_ofFn, Finset.card_filter]

theorem smooth_iff (w : Fin (n * k) → Fin n) :
    Smooth n k w ↔ (List.ofFn w).IsChain PathAdj := by
  rw [List.isChain_iff_getElem]
  constructor
  · intro h i hi
    rw [List.length_ofFn] at hi
    rw [List.getElem_ofFn, List.getElem_ofFn]
    exact h ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl
  · intro h i j hij
    have hj : i.val + 1 < (List.ofFn w).length := by
      rw [List.length_ofFn, ← hij]
      exact j.isLt
    have := h i.val hj
    rw [List.getElem_ofFn, List.getElem_ofFn] at this
    have e : (⟨i.val + 1, by rw [← hij]; exact j.isLt⟩ : Fin (n * k)) = j := Fin.ext hij.symm
    rw [e] at this
    exact this

/-- For a non-empty alphabet and positive multiplicity, `A` counts the path words. -/
theorem A_eq_card_pathWords (n k : ℕ) : A (n + 1) (k + 1) = (pathWords n k).card := by
  unfold A
  rw [Finset.filter_filter]
  congr 1
  ext w
  rw [Finset.mem_filter, mem_pathWords, balanced_iff, smooth_iff, IsPathWord]
  exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨Finset.mem_univ _, h.2, h.1⟩⟩

/-- **The word enumeration identity** for every row `n + 1` and multiplicity `k + 1`. -/
theorem A_eq_coeff (n k : ℕ) :
    A (n + 1) (k + 1)
      = MvPolynomial.coeff
          (Finsupp.equivFunOnFinite.symm (fun j : Fin (n + 1) =>
            k + (if (0 : Fin (n + 1)) = j then 1 else 0) + (if Fin.last n = j then 1 else 0)))
          ((∑ j : Fin (n + 1), (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) ℕ)) ^ 2
            * ∏ i : Fin (n + 1),
              (∑ j ∈ Finset.univ.filter
                  (fun j : Fin (n + 1) => |(i.val : ℤ) - (j.val : ℤ)| ≤ 1),
                MvPolynomial.X j) ^ k) := by
  rw [A_eq_card_pathWords, card_pathWords_eq_coeff]

end A331562

namespace OMA.R_oeis_a331562_R1_rootcopy
open MvPolynomial A331562

/-- The uniform positive-row coefficient identity. -/
def H1 : Prop := ∀ n k : ℕ,
  let degree : Fin (n+1) →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j =>
    k + (if (0:Fin (n+1))=j then 1 else 0) + (if Fin.last n=j then 1 else 0))
  let P : MvPolynomial (Fin (n+1)) ℕ :=
    (∑ j : Fin (n+1), X j)^2 * ∏ i : Fin (n+1),
      (∑ j ∈ Finset.univ.filter (fun j : Fin (n+1) => |(i.val:ℤ)-(j.val:ℤ)|≤1), X j)^k
  A (n+1) (k+1) = P.coeff degree

/-- **`H1` holds.** -/
theorem H1_holds : H1 := fun n k => A_eq_coeff n k

end OMA.R_oeis_a331562_R1_rootcopy

end

/-! ## Module `Root` -/

section

/-!
The OEIS A331562 conjecture (Peter Bala): every row of the table satisfies the supercongruence
`A n (m p^r) ≡ A n (m p^(r-1)) (mod p^(3r))` for all primes `p ≥ 5` and positive `m`, `r`.

The statement of `A331562.main` is that of `theorem main` in the registered statement file
`open-math-agents/statements/oeis-a331562.lean`, with the verbatim copy `A331562.A` of its
definition of `A`.  It follows from the word enumeration (`A_eq_coeff`, module `H1`) and the
arithmetic of the resulting coefficients (`H2_holds`, module `H2`).  This assembly was written
independently of the saved reduction.
-/

namespace A331562

/-- Over the empty alphabet there is exactly the empty word, whatever the multiplicity. -/
theorem A_zero (k : ℕ) : A 0 k = 1 := by
  have h : 0 * k = 0 := Nat.zero_mul k
  have empty : IsEmpty (Fin (0 * k)) := by
    rw [h]
    infer_instance
  have hB : ∀ w : Fin (0 * k) → Fin 0, Balanced 0 k w := fun _ v => v.elim0
  have hS : ∀ w : Fin (0 * k) → Fin 0, Smooth 0 k w := fun _ i => (empty.false i).elim
  unfold A
  rw [Finset.filter_true_of_mem fun w _ => hS w, Finset.filter_true_of_mem fun w _ => hB w,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, h, pow_zero]

/-- **A331562.**  Bala's supercongruence for every row of the table. -/
theorem main : ∀ n : ℕ, ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ m r : ℕ, 1 ≤ m → 1 ≤ r →
    (A n (m * p ^ r) : ℤ) ≡ (A n (m * p ^ (r - 1)) : ℤ) [ZMOD (p : ℤ) ^ (3 * r)] := by
  intro n p hp h5 m r hm hr
  rcases n with _ | n
  · rw [A_zero, A_zero]
  have count : ∀ s : ℕ, A (n + 1) (m * p ^ s)
      = MvPolynomial.coeff
          (Finsupp.equivFunOnFinite.symm (fun j : Fin (n + 1) =>
            (m * p ^ s - 1) + (if (0 : Fin (n + 1)) = j then 1 else 0)
              + (if Fin.last n = j then 1 else 0)))
          ((∑ j : Fin (n + 1), (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) ℕ)) ^ 2
            * ∏ i : Fin (n + 1),
              (∑ j ∈ Finset.univ.filter
                  (fun j : Fin (n + 1) => |(i.val : ℤ) - (j.val : ℤ)| ≤ 1),
                MvPolynomial.X j) ^ (m * p ^ s - 1)) := by
    intro s
    have pos : 0 < m * p ^ s := Nat.mul_pos hm (pow_pos hp.pos s)
    rw [← A_eq_coeff, Nat.sub_add_cancel pos]
  rw [count r, count (r - 1)]
  exact OMA.R_oeis_a331562_R1_rootcopy.H2_holds n p m r hp h5 hm hr

end A331562

end

/-- **A331562.** -/
theorem oma_root_main_oeis_a331562 : type_of% @OMA.S_oeis_a331562.main := A331562.main

-- Step tail: the accepted root proves `H2_holds : H2` for a byte-identical copy of this reduction's H2
-- (declared, in the root, in this reduction's namespace; renamed here to OMA.R_oeis_a331562_R1_rootcopy so
-- nothing is redeclared). Both copies elaborate under `open MvPolynomial` alone (the reduction also opens
-- OMA.S_oeis_a331562, which H2 does not use), so the two Props are definitionally equal.
theorem OMA.solution : OMA.R_oeis_a331562_R1.H2 := by
  first
    | exact OMA.R_oeis_a331562_R1_rootcopy.H2_holds
    | (intro n p m r hp h5 hm hr
       exact OMA.R_oeis_a331562_R1_rootcopy.H2_holds n p m r hp h5 hm hr)
