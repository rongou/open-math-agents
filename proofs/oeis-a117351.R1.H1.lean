import OMAReductions.R_oeis_a117351_R1
import Mathlib
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Tactic

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a117351.lean (author @deetilya)
-- The declarations below are copied verbatim from that merged proof (all of it; only its final theorem OMA.solution is renamed to OMA.rootSolution_oeis_a117351), followed by this step's proof.

/-
SPDX-License-Identifier: Apache-2.0
Formal statement by romechenko (upstream commit bc0f92743449cef30a69d44d6ae7588455063bbe).
Proof from @thejaytang (PR #193086, commit 41e0fc5f8fbea39c934e45eedc789c66ab97eb38).
Source: https://github.com/lefttosolve2/open-math-agents/blob/41e0fc5f8fbea39c934e45eedc789c66ab97eb38/proofs/oeis-a117351.lean
Changes: added source attribution and normalized line endings and addressed Lean linter warnings.
-/


-- Original proof by @mariebks, from the Left to Solve submission at
-- https://github.com/mariebks/open-math-agents/blob/4e785f1738bb5bfd00a4d9f2121dc7de4872d4d8/proofs/oeis-a117351.lean

/-!
Finite Euler-product estimates for the two-residue-class prime-pair sieve.

The statements here are deliberately independent of a particular choice of
sieve level.  `P` is the finite set of sieving primes and `h` is the nonzero
difference between the two centers.  At a prime dividing `h` there is one
forbidden residue; otherwise there are two.
-/

namespace GreedyPrimeArray.EulerBounds

open Finset
open scoped BigOperators

noncomputable section

/-- The reciprocal one-dimensional local density. -/
def oneFactor (p : ℕ) : ℝ := (1 - (p : ℝ)⁻¹)⁻¹

/-- Number of forbidden residue classes for a pair separated by `h`. -/
def pairNu (h p : ℕ) : ℝ := if p ∣ h then 1 else 2

/-- Reciprocal local density for the prime-pair sieve. -/
def pairFactor (h p : ℕ) : ℝ :=
  (1 - pairNu h p / (p : ℝ))⁻¹

/-- The factor occurring when absolute values double the Selberg weights. -/
def unsignedFactor (h p : ℕ) : ℝ :=
  1 + 2 * pairNu h p / ((p : ℝ) - pairNu h p)

def mertensProduct (P : Finset ℕ) : ℝ := ∏ p ∈ P, oneFactor p

def pairProduct (P : Finset ℕ) (h : ℕ) : ℝ := ∏ p ∈ P, pairFactor h p

def oneDensity (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 - (p : ℝ)⁻¹)

def pairDensity (P : Finset ℕ) (h : ℕ) : ℝ :=
  ∏ p ∈ P, (1 - pairNu h p / (p : ℝ))

def divisorCorrection (P : Finset ℕ) (h : ℕ) : ℝ :=
  ∏ p ∈ P.filter (fun p => p ∣ h), oneFactor p

def smallDivisorCorrection (P : Finset ℕ) (h cutoff : ℕ) : ℝ :=
  ∏ p ∈ P.filter (fun p => p ∣ h ∧ p ≤ cutoff), oneFactor p

def largeDivisorCorrection (P : Finset ℕ) (h cutoff : ℕ) : ℝ :=
  ∏ p ∈ P.filter (fun p => p ∣ h ∧ cutoff < p), oneFactor p

def unsignedProduct (P : Finset ℕ) (h : ℕ) : ℝ :=
  ∏ p ∈ P, unsignedFactor h p

/-- The slightly smaller unsigned product occurring in direct Bonferroni
tail estimates. -/
def simpleUnsignedProduct (P : Finset ℕ) (h : ℕ) : ℝ :=
  ∏ p ∈ P, (1 + 2 * pairNu h p / (p : ℝ))

/-- Odd sieving primes up to the numerical cutoff `z`. -/
def oddPrimesLE (z : ℕ) : Finset ℕ := (Nat.primesLE z).erase 2

lemma prime_of_mem_oddPrimesLE {z p : ℕ} (hp : p ∈ oddPrimesLE z) : p.Prime := by
  simp only [oddPrimesLE, mem_erase, Nat.mem_primesLE] at hp
  exact hp.2.2

lemma ne_two_of_mem_oddPrimesLE {z p : ℕ} (hp : p ∈ oddPrimesLE z) : p ≠ 2 := by
  simp only [oddPrimesLE, mem_erase] at hp
  exact hp.1

lemma oneFactor_eq (p : ℕ) (hp : 1 < p) :
    oneFactor p = (p : ℝ) / ((p : ℝ) - 1) := by
  rw [oneFactor]
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hpgt : (1 : ℝ) < p := by exact_mod_cast hp
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hp0, hp1]

lemma oneFactor_pos {p : ℕ} (hp : 1 < p) : 0 < oneFactor p := by
  rw [oneFactor_eq p hp]
  exact div_pos (by positivity) (sub_pos.2 (by exact_mod_cast hp))

lemma oneFactor_le_two {p : ℕ} (hp : 1 < p) : oneFactor p ≤ 2 := by
  rw [oneFactor_eq p hp]
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hden : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.2 (by exact_mod_cast hp)
  apply (div_le_iff₀ hden).2
  linarith

lemma one_le_oneFactor {p : ℕ} (hp : 1 < p) : 1 ≤ oneFactor p := by
  rw [oneFactor_eq p hp]
  have hden : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.2 (by exact_mod_cast hp)
  exact (le_div_iff₀ hden).2 (by linarith)

lemma oneDensity_mul_mertensProduct (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) :
    oneDensity P * mertensProduct P = 1 := by
  rw [oneDensity, mertensProduct, ← prod_mul_distrib]
  apply prod_eq_one
  intro p hp
  rw [oneFactor]
  exact mul_inv_cancel₀ (ne_of_gt <| by
    have hpR : (1 : ℝ) < p := by exact_mod_cast (hprime p hp).one_lt
    have hinv : (p : ℝ)⁻¹ < 1 := by
      rw [inv_eq_one_div]
      exact (div_lt_one (by positivity)).2 hpR
    linarith)

lemma oneDensity_eq_mertensProduct_inv (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) :
    oneDensity P = (mertensProduct P)⁻¹ := by
  have hpos : 0 < mertensProduct P := by
    rw [mertensProduct]
    exact prod_pos fun p hp => oneFactor_pos (hprime p hp).one_lt
  rw [inv_eq_one_div]
  exact (eq_div_iff hpos.ne').2 (oneDensity_mul_mertensProduct P hprime)

lemma oneDensity_le_six_div_log_of_lower (z : ℕ)
    (hlog : 0 < Real.log (z + 1))
    (hlower : Real.log (z + 1) / 6 ≤ mertensProduct (oddPrimesLE z)) :
    oneDensity (oddPrimesLE z) ≤ 6 / Real.log (z + 1) := by
  rw [oneDensity_eq_mertensProduct_inv _
    (fun _ hp => prime_of_mem_oddPrimesLE hp)]
  have hMpos : 0 < mertensProduct (oddPrimesLE z) := by
    exact lt_of_lt_of_le (div_pos hlog (by norm_num)) hlower
  have hinv := (inv_le_inv₀ hMpos (div_pos hlog (by norm_num))).2 hlower
  calc
    (mertensProduct (oddPrimesLE z))⁻¹ ≤
        (Real.log (z + 1) / 6)⁻¹ := hinv
    _ = 6 / Real.log (z + 1) := by field_simp

lemma pairNu_pos (h p : ℕ) : 0 < pairNu h p := by
  simp only [pairNu]
  split_ifs <;> norm_num

lemma pairNu_le_two (h p : ℕ) : pairNu h p ≤ 2 := by
  simp only [pairNu]
  split_ifs <;> norm_num

lemma pairNu_lt {h p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    pairNu h p < p := by
  have hp3 : 3 ≤ p := (hp.two_le.eq_or_lt).resolve_left hp2.symm
  have hnu := pairNu_le_two h p
  exact lt_of_le_of_lt hnu (by exact_mod_cast hp3)

lemma pairFactor_pos {h p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    0 < pairFactor h p := by
  rw [pairFactor]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlt := pairNu_lt (h := h) hp hp2
  have : pairNu h p / (p : ℝ) < 1 := (div_lt_one hp0).2 hlt
  positivity

lemma pairFactor_mul_localCorrection_ge_sq {h p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) :
    oneFactor p ^ 2 ≤ pairFactor h p * (if p ∣ h then oneFactor p else 1) := by
  have hp1 : 1 < p := hp.one_lt
  by_cases hd : p ∣ h
  · simp only [hd, if_pos, pairNu, pairFactor]
    rw [oneFactor]
    simp [one_div, pow_two]
  · simp only [hd, if_false, pairNu, pairFactor, mul_one]
    rw [oneFactor]
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hp3 : (3 : ℝ) ≤ p := by
      exact_mod_cast ((hp.two_le.eq_or_lt).resolve_left hp2.symm)
    have hbase : 0 < 1 - (p : ℝ)⁻¹ := by
      have hpcast : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hinv : (p : ℝ)⁻¹ < 1 := by
        rw [inv_eq_one_div]
        exact (div_lt_one hpcast).2 (by exact_mod_cast hp1)
      linarith
    have hpair : 0 < 1 - 2 / (p : ℝ) := by
      rw [sub_pos, div_lt_one hp0]
      linarith
    rw [inv_pow]
    apply (inv_le_inv₀ (sq_pos_of_pos hbase) hpair).2
    rw [sq]
    field_simp
    nlinarith

lemma divisorCorrection_eq_product_ite (P : Finset ℕ) (h : ℕ) :
    divisorCorrection P h =
      ∏ p ∈ P, if p ∣ h then oneFactor p else 1 := by
  rw [divisorCorrection, prod_filter]

/-- The pair-sieve Euler product, after paying only for primes dividing the
shift, dominates the square of the ordinary Mertens product. -/
theorem mertensProduct_sq_le_pair_mul_correction (P : Finset ℕ) (h : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, p ≠ 2) :
    mertensProduct P ^ 2 ≤ pairProduct P h * divisorCorrection P h := by
  rw [mertensProduct, pairProduct, divisorCorrection_eq_product_ite]
  calc
    (∏ p ∈ P, oneFactor p) ^ 2 =
        ∏ p ∈ P, oneFactor p ^ 2 := by rw [prod_pow]
    _ ≤ ∏ p ∈ P, pairFactor h p *
        (if p ∣ h then oneFactor p else 1) := by
      apply prod_le_prod
      · intro p hp
        positivity
      · intro p hp
        exact pairFactor_mul_localCorrection_ge_sq (hprime p hp) (hodd p hp)
    _ = (∏ p ∈ P, pairFactor h p) *
        ∏ p ∈ P, if p ∣ h then oneFactor p else 1 := by
      rw [prod_mul_distrib]

lemma unsignedFactor_le_pairFactor_sq {h p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) :
    unsignedFactor h p ≤ pairFactor h p ^ 2 := by
  let x : ℝ := pairNu h p / p
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hx0 : 0 ≤ x := div_nonneg (pairNu_pos h p).le hp0.le
  have hx1 : x < 1 := (div_lt_one hp0).2 (pairNu_lt (h := h) hp hp2)
  have hden : (0 : ℝ) < 1 - x := sub_pos.2 hx1
  have hrewrite : unsignedFactor h p = 1 + 2 * x / (1 - x) := by
    rw [unsignedFactor]
    dsimp [x]
    field_simp
  rw [hrewrite, pairFactor]
  change 1 + 2 * x / (1 - x) ≤ (1 - x)⁻¹ ^ 2
  rw [inv_pow, inv_eq_one_div]
  apply (le_div_iff₀ (sq_pos_of_pos hden)).2
  field_simp [ne_of_gt hden]
  nlinarith [sq_nonneg x]

/-- The absolute-value (doubled-weight) Euler product costs at most the
square of the reciprocal pair-density product. -/
theorem unsignedProduct_le_pairProduct_sq (P : Finset ℕ) (h : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, p ≠ 2) :
    unsignedProduct P h ≤ pairProduct P h ^ 2 := by
  rw [unsignedProduct, pairProduct, ← prod_pow]
  apply prod_le_prod
  · intro p hp
    have hlocal := pairNu_pos h p
    have hpcast : (0 : ℝ) < p := by exact_mod_cast (hprime p hp).pos
    rw [unsignedFactor]
    have hden : 0 < (p : ℝ) - pairNu h p := sub_pos.2 <|
      pairNu_lt (h := h) (hprime p hp) (hodd p hp)
    positivity
  · intro p hp
    exact unsignedFactor_le_pairFactor_sq (hprime p hp) (hodd p hp)

lemma simpleUnsignedFactor_le_pairFactor_sq {h p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) :
    1 + 2 * pairNu h p / (p : ℝ) ≤ pairFactor h p ^ 2 := by
  let x : ℝ := pairNu h p / p
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hx0 : 0 ≤ x := div_nonneg (pairNu_pos h p).le hp0.le
  have hx1 : x < 1 := (div_lt_one hp0).2 (pairNu_lt (h := h) hp hp2)
  have hden : (0 : ℝ) < 1 - x := sub_pos.2 hx1
  rw [pairFactor, mul_div_assoc]
  change 1 + 2 * x ≤ (1 - x)⁻¹ ^ 2
  rw [inv_pow, inv_eq_one_div]
  apply (le_div_iff₀ (sq_pos_of_pos hden)).2
  have hthree : 0 ≤ 3 - 2 * x := by linarith
  have haux : 0 ≤ x ^ 2 * (3 - 2 * x) := mul_nonneg (sq_nonneg x) hthree
  nlinarith [haux]

theorem simpleUnsignedProduct_le_pairProduct_sq (P : Finset ℕ) (h : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, p ≠ 2) :
    simpleUnsignedProduct P h ≤ pairProduct P h ^ 2 := by
  rw [simpleUnsignedProduct, pairProduct, ← prod_pow]
  apply prod_le_prod
  · intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hprime p hp).pos
    exact add_nonneg zero_le_one <| div_nonneg
      (mul_nonneg (by norm_num) (pairNu_pos h p).le) hp0.le
  · intro p hp
    exact simpleUnsignedFactor_le_pairFactor_sq (hprime p hp) (hodd p hp)

theorem oddPrimes_mertens_sq_le_pair_mul_correction (z h : ℕ) :
    mertensProduct (oddPrimesLE z) ^ 2 ≤
      pairProduct (oddPrimesLE z) h * divisorCorrection (oddPrimesLE z) h :=
  mertensProduct_sq_le_pair_mul_correction _ _
    (fun _ hp => prime_of_mem_oddPrimesLE hp)
    (fun _ hp => ne_two_of_mem_oddPrimesLE hp)

theorem oddPrimes_simpleUnsigned_le_pair_sq (z h : ℕ) :
    simpleUnsignedProduct (oddPrimesLE z) h ≤ pairProduct (oddPrimesLE z) h ^ 2 :=
  simpleUnsignedProduct_le_pairProduct_sq _ _
    (fun _ hp => prime_of_mem_oddPrimesLE hp)
    (fun _ hp => ne_two_of_mem_oddPrimesLE hp)

lemma pairDensity_local_le {h p : ℕ} (hp : p.Prime) (_hp2 : p ≠ 2) :
    1 - pairNu h p / (p : ℝ) ≤
      (1 - (p : ℝ)⁻¹) ^ 2 * (if p ∣ h then oneFactor p else 1) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  by_cases hd : p ∣ h
  · simp only [hd, if_pos, pairNu]
    rw [oneFactor]
    have hbase : 1 - (p : ℝ)⁻¹ ≠ 0 := by
      have : (p : ℝ)⁻¹ < 1 := by
        rw [inv_eq_one_div]
        exact (div_lt_one hp0).2 (by exact_mod_cast hp.one_lt)
      linarith
    field_simp [one_div, hbase]
    exact le_rfl
  · simp only [hd, if_false, pairNu, mul_one]
    rw [div_eq_mul_inv]
    have hnonneg : 0 ≤ ((p : ℝ)⁻¹) ^ 2 := sq_nonneg _
    nlinarith

/-- Direct signed-density form used by Bonferroni: the two-dimensional
density is at most the square of the one-dimensional density, times only
the correction from prime divisors of the shift. -/
theorem pairDensity_le_oneDensity_sq_mul_correction (P : Finset ℕ) (h : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, p ≠ 2) :
    pairDensity P h ≤ oneDensity P ^ 2 * divisorCorrection P h := by
  rw [pairDensity, oneDensity, divisorCorrection_eq_product_ite]
  calc
    (∏ p ∈ P, (1 - pairNu h p / (p : ℝ))) ≤
        ∏ p ∈ P, (1 - (p : ℝ)⁻¹) ^ 2 *
          (if p ∣ h then oneFactor p else 1) := by
      apply prod_le_prod
      · intro p hp
        have hp0 : (0 : ℝ) < p := by exact_mod_cast (hprime p hp).pos
        have hlt := pairNu_lt (h := h) (hprime p hp) (hodd p hp)
        exact (sub_pos.2 ((div_lt_one hp0).2 hlt)).le
      · intro p hp
        exact pairDensity_local_le (hprime p hp) (hodd p hp)
    _ = (∏ p ∈ P, (1 - (p : ℝ)⁻¹)) ^ 2 *
        ∏ p ∈ P, if p ∣ h then oneFactor p else 1 := by
      rw [prod_mul_distrib, prod_pow]

theorem oddPrimes_pairDensity_bound (z h : ℕ) :
    pairDensity (oddPrimesLE z) h ≤ oneDensity (oddPrimesLE z) ^ 2 *
      divisorCorrection (oddPrimesLE z) h :=
  pairDensity_le_oneDensity_sq_mul_correction _ _
    (fun _ hp => prime_of_mem_oddPrimesLE hp)
    (fun _ hp => ne_two_of_mem_oddPrimesLE hp)

lemma oneFactor_le_exp_two_div {p : ℕ} (hp : p.Prime) :
    oneFactor p ≤ Real.exp (2 / (p : ℝ)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hden : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.2 hp1
  rw [oneFactor_eq p hp.one_lt]
  have heq : (p : ℝ) / ((p : ℝ) - 1) = 1 + 1 / ((p : ℝ) - 1) := by
    field_simp
    ring
  rw [heq]
  have hfrac : 1 / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) := by
    apply (div_le_div_iff₀ hden hp0).2
    linarith [show (2 : ℝ) ≤ p by exact_mod_cast hp.two_le]
  calc
    1 + 1 / ((p : ℝ) - 1) ≤ 1 + 2 / (p : ℝ) := by linarith
    _ = 2 / (p : ℝ) + 1 := by ring
    _ ≤ Real.exp (2 / (p : ℝ)) := Real.add_one_le_exp _

/-- A logarithm-free exponential correction bound.  A cutoff argument can
bound the displayed reciprocal sum separately for small and large prime
divisors of `h`. -/
theorem divisorCorrection_le_exp_sum (P : Finset ℕ) (h : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) :
    divisorCorrection P h ≤
      Real.exp (∑ p ∈ P.filter (fun p => p ∣ h), 2 / (p : ℝ)) := by
  rw [divisorCorrection, Real.exp_sum]
  apply prod_le_prod
  · intro p hp
    exact (oneFactor_pos (hprime p (mem_filter.mp hp).1).one_lt).le
  · intro p hp
    exact oneFactor_le_exp_two_div (hprime p (mem_filter.mp hp).1)

lemma divisorCorrection_eq_small_mul_large (P : Finset ℕ) (h cutoff : ℕ) :
    divisorCorrection P h = smallDivisorCorrection P h cutoff *
      largeDivisorCorrection P h cutoff := by
  classical
  let S := P.filter (fun p => p ∣ h ∧ p ≤ cutoff)
  let T := P.filter (fun p => p ∣ h ∧ cutoff < p)
  have hdis : Disjoint S T := by
    refine disjoint_left.2 ?_
    intro p hpS hpT
    simp only [S, T, mem_filter] at hpS hpT
    omega
  have hunion : P.filter (fun p => p ∣ h) = S ∪ T := by
    ext p
    simp only [S, T, mem_filter, mem_union]
    constructor
    · intro hp
      by_cases hpc : p ≤ cutoff
      · exact Or.inl ⟨hp.1, hp.2, hpc⟩
      · exact Or.inr ⟨hp.1, hp.2, by omega⟩
    · rintro (hp | hp) <;> exact ⟨hp.1, hp.2.1⟩
  rw [divisorCorrection, smallDivisorCorrection, largeDivisorCorrection,
    show P.filter (fun p => p ∣ h ∧ p ≤ cutoff) = S by rfl,
    show P.filter (fun p => p ∣ h ∧ cutoff < p) = T by rfl,
    hunion, prod_union hdis]

theorem smallDivisorCorrection_le_mertens_cutoff (P : Finset ℕ)
    (h cutoff : ℕ) (hprime : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, p ≠ 2) :
    smallDivisorCorrection P h cutoff ≤ mertensProduct (oddPrimesLE cutoff) := by
  rw [smallDivisorCorrection, mertensProduct]
  apply prod_le_prod_of_subset_of_one_le
  · intro p hp
    simp only [mem_filter] at hp
    simp only [oddPrimesLE, mem_erase, Nat.mem_primesLE]
    exact ⟨hodd p hp.1, hp.2.2, hprime p hp.1⟩
  · intro p hp
    exact (oneFactor_pos (hprime p (mem_filter.mp hp).1).one_lt).le
  · intro p hp _
    exact one_le_oneFactor (prime_of_mem_oddPrimesLE hp).one_lt

/-- The direct unsigned Bonferroni product is controlled by the elementary
prime reciprocal sum, with no Mertens theorem in this layer. -/
theorem simpleUnsignedProduct_le_exp_sum (P : Finset ℕ) (h : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) :
    simpleUnsignedProduct P h ≤
      Real.exp (∑ p ∈ P, 4 / (p : ℝ)) := by
  rw [simpleUnsignedProduct, Real.exp_sum]
  apply prod_le_prod
  · intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hprime p hp).pos
    exact add_nonneg zero_le_one <| div_nonneg
      (mul_nonneg (by norm_num) (pairNu_pos h p).le) hp0.le
  · intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hprime p hp).pos
    have hfrac : 2 * pairNu h p / (p : ℝ) ≤ 4 / (p : ℝ) := by
      apply (div_le_div_iff₀ hp0 hp0).2
      nlinarith [pairNu_le_two h p]
    calc
      1 + 2 * pairNu h p / (p : ℝ) ≤ 1 + 4 / (p : ℝ) := by linarith
      _ = 4 / (p : ℝ) + 1 := by ring
      _ ≤ Real.exp (4 / (p : ℝ)) := Real.add_one_le_exp _

lemma pairFactor_le_oneFactor_cube {h p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) : pairFactor h p ≤ oneFactor p ^ 3 := by
  let x : ℝ := (p : ℝ)⁻¹
  have hp3 : (3 : ℝ) ≤ p := by
    exact_mod_cast ((hp.two_le.eq_or_lt).resolve_left hp2.symm)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hx0 : 0 < x := by dsimp [x]; positivity
  have hx3 : x ≤ 1 / 3 := by
    dsimp [x]
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp3
  have hnu : pairNu h p / (p : ℝ) ≤ 2 * x := by
    dsimp [x]
    rw [inv_eq_one_div, ← mul_div_assoc]
    apply (div_le_div_iff₀ hp0 hp0).2
    nlinarith [pairNu_le_two h p]
  have hpair : 0 < 1 - pairNu h p / (p : ℝ) :=
    sub_pos.2 ((div_lt_one hp0).2 (pairNu_lt (h := h) hp hp2))
  have htwo : 0 < 1 - 2 * x := by linarith
  have hbase : 0 < 1 - x := by linarith
  have hcubic : (1 - x) ^ 3 ≤ 1 - 2 * x := by
    have hpoly : 0 ≤ 1 - 3 * x + x ^ 2 := by nlinarith [sq_nonneg x]
    have haux : 0 ≤ x * (1 - 3 * x + x ^ 2) := mul_nonneg hx0.le hpoly
    nlinarith [haux]
  rw [pairFactor, oneFactor]
  change (1 - pairNu h p / (p : ℝ))⁻¹ ≤ (1 - x)⁻¹ ^ 3
  rw [inv_pow]
  exact (inv_le_inv₀ hpair (pow_pos hbase 3)).2
    (hcubic.trans (by linarith))

/-- A polynomial Mertens upper bound controls the unsigned Bonferroni
product: six powers suffice uniformly for every shift. -/
theorem simpleUnsignedProduct_le_mertensProduct_six (P : Finset ℕ) (h : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, p ≠ 2) :
    simpleUnsignedProduct P h ≤ mertensProduct P ^ 6 := by
  have hprod : pairProduct P h ≤ mertensProduct P ^ 3 := by
    rw [pairProduct, mertensProduct, ← prod_pow]
    apply prod_le_prod
    · intro p hp
      exact (pairFactor_pos (hprime p hp) (hodd p hp)).le
    · intro p hp
      exact pairFactor_le_oneFactor_cube (hprime p hp) (hodd p hp)
  have hpair0 : 0 ≤ pairProduct P h := by
    rw [pairProduct]
    exact prod_nonneg fun p hp => (pairFactor_pos (hprime p hp) (hodd p hp)).le
  calc
    simpleUnsignedProduct P h ≤ pairProduct P h ^ 2 :=
      simpleUnsignedProduct_le_pairProduct_sq P h hprime hodd
    _ ≤ (mertensProduct P ^ 3) ^ 2 := pow_le_pow_left₀ hpair0 hprod 2
    _ = mertensProduct P ^ 6 := by ring

lemma two_pow_card_primeFactors_le {h : ℕ} (hh : 0 < h) :
    2 ^ h.primeFactors.card ≤ h := by
  have hprod : 2 ^ h.primeFactors.card ≤ ∏ p ∈ h.primeFactors, p := by
    rw [← prod_const]
    exact prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  exact hprod.trans (Nat.le_of_dvd hh (Nat.prod_primeFactors_dvd h))

lemma card_divisor_primes_le (P : Finset ℕ) {h : ℕ} (hh : h ≠ 0)
    (hprime : ∀ p ∈ P, p.Prime) :
    (P.filter fun p => p ∣ h).card ≤ h.primeFactors.card := by
  apply card_le_card
  intro p hp
  simp only [mem_filter] at hp
  exact Nat.mem_primeFactors.mpr ⟨hprime p hp.1, hp.2, hh⟩

/-- Large prime divisors have a small total reciprocal mass; this version
keeps the number of distinct prime factors explicit so band arithmetic may
use `two_pow_card_primeFactors_le`. -/
lemma sum_large_divisor_reciprocals_le (P : Finset ℕ) (h cutoff : ℕ)
    (hcut : 0 < cutoff) :
    (∑ p ∈ P.filter (fun p => p ∣ h ∧ cutoff < p), 2 / (p : ℝ)) ≤
      2 * (P.filter (fun p => p ∣ h ∧ cutoff < p)).card / cutoff := by
  have hterm : ∀ p ∈ P.filter (fun p => p ∣ h ∧ cutoff < p),
      2 / (p : ℝ) ≤ 2 / (cutoff : ℝ) := by
    intro p hp
    simp only [mem_filter] at hp
    exact div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hcut)
      (by exact_mod_cast hp.2.2.le)
  calc
    (∑ p ∈ P.filter (fun p => p ∣ h ∧ cutoff < p), 2 / (p : ℝ)) ≤
        ∑ _p ∈ P.filter (fun p => p ∣ h ∧ cutoff < p),
          2 / (cutoff : ℝ) := sum_le_sum fun p hp => hterm p hp
    _ = 2 * (P.filter (fun p => p ∣ h ∧ cutoff < p)).card / cutoff := by
      simp [mul_div_assoc]
      ring

theorem largeDivisorCorrection_le_exp (P : Finset ℕ) (h cutoff : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hcut : 0 < cutoff) :
    largeDivisorCorrection P h cutoff ≤
      Real.exp (2 * (P.filter (fun p => p ∣ h ∧ cutoff < p)).card / cutoff) := by
  rw [largeDivisorCorrection]
  calc
    (∏ p ∈ P.filter (fun p => p ∣ h ∧ cutoff < p), oneFactor p) ≤
        ∏ p ∈ P.filter (fun p => p ∣ h ∧ cutoff < p),
          Real.exp (2 / (p : ℝ)) := by
      apply prod_le_prod
      · intro p hp
        exact (oneFactor_pos (hprime p (mem_filter.mp hp).1).one_lt).le
      · intro p hp
        exact oneFactor_le_exp_two_div (hprime p (mem_filter.mp hp).1)
    _ = Real.exp (∑ p ∈ P.filter (fun p => p ∣ h ∧ cutoff < p),
          2 / (p : ℝ)) := by rw [Real.exp_sum]
    _ ≤ Real.exp (2 * (P.filter (fun p => p ∣ h ∧ cutoff < p)).card / cutoff) :=
      Real.exp_le_exp.mpr (sum_large_divisor_reciprocals_le P h cutoff hcut)

/-- A crude fully elementary correction bound.  The sharper application can
split this product at a logarithmic cutoff before using this lemma. -/
theorem divisorCorrection_le_two_pow_card (P : Finset ℕ) (h : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) :
    divisorCorrection P h ≤ (2 : ℝ) ^ (P.filter fun p => p ∣ h).card := by
  rw [divisorCorrection, ← prod_const]
  apply prod_le_prod
  · intro p hp
    exact (oneFactor_pos (hprime p (mem_filter.mp hp).1).one_lt).le
  · intro p hp
    exact oneFactor_le_two (hprime p (mem_filter.mp hp).1).one_lt

end

end GreedyPrimeArray.EulerBounds

namespace GreedyPrimeArray.Mertens

open scoped BigOperators

/-- The completely multiplicative real power, bundled for the Euler-product API. -/
noncomputable def natRpowHom (a : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ a
  map_one' := by simp
  map_mul' m n := by
    rw [Nat.cast_mul, Real.mul_rpow] <;> positivity

@[simp] lemma natRpowHom_apply (a : ℝ) (n : ℕ) :
    natRpowHom a n = (n : ℝ) ^ a := rfl

lemma natRpowHom_summable {a : ℝ} (ha : a < -1) :
    Summable (natRpowHom a) := by
  change Summable (fun n : ℕ => (n : ℝ) ^ a)
  exact Real.summable_nat_rpow.mpr ha

lemma finite_euler_eq_smooth_tsum {a : ℝ} (ha : a < -1) (N : ℕ) :
    ∏ p ∈ N.primesBelow, (1 - (p : ℝ) ^ a)⁻¹ =
      ∑' m : N.smoothNumbers, (m : ℝ) ^ a := by
  simpa only [natRpowHom_apply] using
    EulerProduct.prod_primesBelow_geometric_eq_tsum_smoothNumbers
      (natRpowHom_summable ha) N

/-- Every term up to `z` retains at least an `e⁻¹` fraction of its harmonic
term when the exponent is moved to `-1 - 1/log(z+1)`. -/
lemma exp_inv_mul_inv_le_rpow (z n : ℕ) (hz : 1 ≤ z)
    (hn : 1 ≤ n) (hnz : n ≤ z) :
    (Real.exp 1)⁻¹ * (n : ℝ)⁻¹ ≤
      (n : ℝ) ^ (-(1 + (Real.log (z + 1))⁻¹)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hz1 : (1 : ℝ) < (z + 1 : ℕ) := by exact_mod_cast Nat.lt_add_one_iff.mpr hz
  have hlog : 0 < Real.log (z + 1 : ℕ) := Real.log_pos hz1
  have hcast : (n : ℝ) ≤ (z + 1 : ℕ) := by
    exact_mod_cast hnz.trans (Nat.le_add_right z 1)
  have hpow : (n : ℝ) ^ (Real.log (z + 1 : ℕ))⁻¹ ≤ Real.exp 1 := by
    calc
      (n : ℝ) ^ (Real.log (z + 1 : ℕ))⁻¹ ≤
          (z + 1 : ℕ) ^ (Real.log (z + 1 : ℕ))⁻¹ :=
        Real.rpow_le_rpow hnpos.le hcast (inv_nonneg.mpr hlog.le)
      _ = Real.exp 1 := Real.rpow_inv_log (by positivity) (ne_of_gt hz1)
  have hinv : (Real.exp 1)⁻¹ ≤
      ((n : ℝ) ^ (Real.log (z + 1 : ℕ))⁻¹)⁻¹ :=
    (inv_le_inv₀ (Real.exp_pos 1) (Real.rpow_pos_of_pos hnpos _)).2 hpow
  calc
    (Real.exp 1)⁻¹ * (n : ℝ)⁻¹ ≤
        ((n : ℝ) ^ (Real.log (z + 1 : ℕ))⁻¹)⁻¹ * (n : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right hinv (inv_nonneg.mpr hnpos.le)
    _ = (n : ℝ) ^ (-(1 + (Real.log (z + 1))⁻¹)) := by
      rw [← Real.rpow_neg hnpos.le]
      calc
        (n : ℝ) ^ (-(Real.log (z + 1 : ℕ))⁻¹) * (n : ℝ)⁻¹ =
            (n : ℝ) ^ (-(Real.log (z + 1 : ℕ))⁻¹) *
              (n : ℝ) ^ (-1 : ℝ) := by
              congr 1
              exact (Real.rpow_neg_one (n : ℝ)).symm
        _ = (n : ℝ) ^ (-(Real.log (z + 1 : ℕ))⁻¹ + (-1 : ℝ)) :=
              (Real.rpow_add hnpos _ _).symm
        _ = (n : ℝ) ^ (-(1 + (Real.log (z + 1))⁻¹)) := by
          congr 1
          simp only [Nat.cast_add, Nat.cast_one]
          ring

/-- A finite Euler product just to the right of the pole already dominates a
fixed fraction of the harmonic sum.  This is the smooth-number core of the
elementary Mertens lower bound. -/
lemma exp_inv_mul_harmonic_le_euler (z : ℕ) (hz : 1 ≤ z) :
    (Real.exp 1)⁻¹ * (harmonic z : ℝ) ≤
      ∏ p ∈ (z + 1).primesBelow,
        (1 - (p : ℝ) ^ (-(1 + (Real.log (z + 1))⁻¹)))⁻¹ := by
  let a : ℝ := -(1 + (Real.log (z + 1))⁻¹)
  have hz1 : (1 : ℝ) < (z + 1 : ℕ) := by exact_mod_cast Nat.lt_add_one_iff.mpr hz
  have hlog : 0 < Real.log (z + 1 : ℕ) := Real.log_pos hz1
  have ha : a < -1 := by
    dsimp [a]
    have : 0 < (Real.log (z + 1 : ℕ))⁻¹ := inv_pos.mpr hlog
    simp only [Nat.cast_add, Nat.cast_one] at this ⊢
    linarith only [this]
  let I := ↥(Finset.Icc 1 z)
  let e : I ↪ (z + 1).smoothNumbers :=
    { toFun := fun n =>
        ⟨n, Nat.mem_smoothNumbers_of_lt
          (Finset.mem_Icc.mp n.property).1
          (Nat.lt_succ_of_le (Finset.mem_Icc.mp n.property).2)⟩
      inj' := fun x y h => by
        apply Subtype.ext
        exact congrArg (fun q : (z + 1).smoothNumbers => (q : ℕ)) h }
  have hsumm : Summable (fun m : (z + 1).smoothNumbers => (m : ℝ) ^ a) := by
    change Summable (fun m : (z + 1).smoothNumbers =>
      natRpowHom a (m : ℕ))
    exact (natRpowHom_summable ha).subtype (fun n => n ∈ (z + 1).smoothNumbers)
  calc
    (Real.exp 1)⁻¹ * (harmonic z : ℝ) =
        ∑ n : I, (Real.exp 1)⁻¹ * (n : ℝ)⁻¹ := by
      simp [I, harmonic_eq_sum_Icc, Finset.mul_sum]
      exact (Finset.sum_attach (Finset.Icc 1 z)
        (fun i => (Real.exp 1)⁻¹ * (i : ℝ)⁻¹)).symm
    _ ≤ ∑ n : I, (n : ℝ) ^ a := by
      apply Finset.sum_le_sum
      intro n _
      exact exp_inv_mul_inv_le_rpow z n hz
        (Finset.mem_Icc.mp n.property).1 (Finset.mem_Icc.mp n.property).2
    _ = ∑ m ∈ Finset.univ.map e, (m : ℝ) ^ a := by
      symm
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro x _
      rfl
    _ ≤ ∑' m : (z + 1).smoothNumbers, (m : ℝ) ^ a := by
      apply Summable.sum_le_tsum (Finset.univ.map e)
      · intro m _
        positivity
      · exact hsumm
    _ = ∏ p ∈ (z + 1).primesBelow, (1 - (p : ℝ) ^ a)⁻¹ := by
      rw [← finite_euler_eq_smooth_tsum ha]
    _ = ∏ p ∈ (z + 1).primesBelow,
        (1 - (p : ℝ) ^ (-(1 + (Real.log (z + 1))⁻¹)))⁻¹ := by rfl

lemma shiftedFactor_le_oneFactor {p : ℕ} (hp : p.Prime) {a : ℝ}
    (ha : a ≤ -1) :
    (1 - (p : ℝ) ^ a)⁻¹ ≤ EulerBounds.oneFactor p := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := lt_trans zero_lt_one hp1
  have hpow : (p : ℝ) ^ a ≤ (p : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hp1.le ha
  have hinv : (p : ℝ)⁻¹ < 1 := by
    rw [inv_lt_one₀ hp0]
    exact hp1
  have hden1 : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr hinv
  have hdena : 0 < 1 - (p : ℝ) ^ a := lt_of_lt_of_le hden1 (sub_le_sub_left hpow 1)
  rw [EulerBounds.oneFactor]
  exact (inv_le_inv₀ hdena hden1).2 (sub_le_sub_left hpow 1)

/-- The ordinary finite Mertens product dominates an explicit constant times
`log(z+1)`. -/
theorem exp_inv_mul_harmonic_le_mertens_all (z : ℕ) (hz : 1 ≤ z) :
    (Real.exp 1)⁻¹ * (harmonic z : ℝ) ≤
      EulerBounds.mertensProduct (Nat.primesLE z) := by
  calc
    (Real.exp 1)⁻¹ * (harmonic z : ℝ) ≤
        ∏ p ∈ (z + 1).primesBelow,
          (1 - (p : ℝ) ^ (-(1 + (Real.log (z + 1))⁻¹)))⁻¹ :=
      exp_inv_mul_harmonic_le_euler z hz
    _ ≤ ∏ p ∈ (z + 1).primesBelow, EulerBounds.oneFactor p := by
      apply Finset.prod_le_prod
      · intro p hp
        have hprime := Nat.prime_of_mem_primesBelow hp
        have hp1 : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
        have hz1 : (1 : ℝ) < (z + 1 : ℕ) := by
          exact_mod_cast Nat.lt_add_one_iff.mpr hz
        have ha : -(1 + (Real.log (z + 1 : ℕ))⁻¹) ≤ (-1 : ℝ) := by
          have : 0 < (Real.log (z + 1 : ℕ))⁻¹ := inv_pos.mpr (Real.log_pos hz1)
          linarith
        have hpow : (p : ℝ) ^ (-(1 + (Real.log (z + 1 : ℕ))⁻¹)) ≤
            (p : ℝ)⁻¹ := by
          have hr : (p : ℝ) ^ (-(1 + (Real.log (z + 1 : ℕ))⁻¹)) ≤
              (p : ℝ) ^ (-1 : ℝ) := by
            simpa only [Nat.cast_add, Nat.cast_one] using
              Real.rpow_le_rpow_of_exponent_le hp1.le ha
          exact hr.trans_eq (Real.rpow_neg_one (p : ℝ))
        have hinv : (p : ℝ)⁻¹ < 1 := (inv_lt_one₀ (lt_trans zero_lt_one hp1)).2 hp1
        simpa only [Nat.cast_add, Nat.cast_one] using
          (inv_pos.mpr (sub_pos.mpr (hpow.trans_lt hinv))).le
      · intro p hp
        apply shiftedFactor_le_oneFactor (Nat.prime_of_mem_primesBelow hp)
        have hz1 : (1 : ℝ) < (z + 1 : ℕ) := by
          exact_mod_cast Nat.lt_add_one_iff.mpr hz
        have : 0 < (Real.log (z + 1 : ℕ))⁻¹ := inv_pos.mpr (Real.log_pos hz1)
        simp only [Nat.cast_add, Nat.cast_one] at this ⊢
        linarith
    _ = EulerBounds.mertensProduct (Nat.primesLE z) := by
      simp [EulerBounds.mertensProduct, Nat.primesBelow, Nat.primesLE]

lemma mertens_all_eq_two_mul_odd (z : ℕ) (hz : 2 ≤ z) :
    EulerBounds.mertensProduct (Nat.primesLE z) =
      2 * EulerBounds.mertensProduct (EulerBounds.oddPrimesLE z) := by
  have htwo : 2 ∈ Nat.primesLE z := Nat.mem_primesLE.mpr ⟨hz, Nat.prime_two⟩
  rw [EulerBounds.mertensProduct, EulerBounds.oddPrimesLE]
  symm
  calc
    2 * ∏ p ∈ (Nat.primesLE z).erase 2, EulerBounds.oneFactor p =
        EulerBounds.oneFactor 2 *
          ∏ p ∈ (Nat.primesLE z).erase 2, EulerBounds.oneFactor p := by
      norm_num [EulerBounds.oneFactor]
    _ = ∏ p ∈ Nat.primesLE z, EulerBounds.oneFactor p :=
      Finset.mul_prod_erase (Nat.primesLE z) EulerBounds.oneFactor htwo

/-- Explicit lower Mertens bound for the odd-prime product.  The constant `6`
is deliberately generous, keeping the proof elementary. -/
theorem log_div_six_le_mertens_odd (z : ℕ) (hz : 2 ≤ z) :
    Real.log (z + 1) / 6 ≤
      EulerBounds.mertensProduct (EulerBounds.oddPrimesLE z) := by
  have hz1 : (1 : ℝ) ≤ (z + 1 : ℕ) := by
    exact_mod_cast (show 1 ≤ z + 1 by omega)
  have hlog0 : 0 ≤ Real.log (z + 1 : ℕ) := Real.log_nonneg hz1
  have hthird : (1 / 3 : ℝ) ≤ (Real.exp 1)⁻¹ := by
    simpa only [one_div] using
      (inv_le_inv₀ (show (0 : ℝ) < 3 by norm_num) (Real.exp_pos 1)).2
        Real.exp_one_lt_three.le
  have hharm : Real.log (z + 1 : ℕ) ≤ (harmonic z : ℝ) :=
    log_add_one_le_harmonic z
  have hcore : Real.log (z + 1 : ℕ) / 3 ≤
      (Real.exp 1)⁻¹ * (harmonic z : ℝ) := by
    calc
      Real.log (z + 1 : ℕ) / 3 = (1 / 3 : ℝ) * Real.log (z + 1 : ℕ) := by ring
      _ ≤ (Real.exp 1)⁻¹ * (harmonic z : ℝ) :=
        mul_le_mul hthird hharm hlog0 (inv_nonneg.mpr (Real.exp_pos 1).le)
  have hall := exp_inv_mul_harmonic_le_mertens_all z (le_trans (by omega) hz)
  rw [mertens_all_eq_two_mul_odd z hz] at hall
  have : Real.log (z + 1 : ℕ) / 3 ≤
      2 * EulerBounds.mertensProduct (EulerBounds.oddPrimesLE z) := hcore.trans hall
  simp only [Nat.cast_add, Nat.cast_one] at this ⊢
  linarith

/-- Quantitative integral-test bound for the real `p`-series, in the exponent
convention convenient for Euler products. -/
lemma tsum_nat_rpow_le (a : ℝ) (ha : a < -1) :
    (∑' n : ℕ, (n : ℝ) ^ a) ≤ 1 + (-1) / (a + 1) := by
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ a) :=
    Real.summable_nat_rpow.mpr ha
  have hanti : AntitoneOn (fun x : ℝ => x ^ a) (Set.Ici 1) :=
    (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith : a ≤ 0)).mono
      (by intro x hx; exact lt_of_lt_of_le zero_lt_one (Set.mem_Ici.mp hx))
  have hint : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ a) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt ha zero_lt_one
  have hnonneg : ∀ x ∈ Set.Ioi (1 : ℝ), 0 ≤ x ^ a := by
    intro x hx
    exact Real.rpow_nonneg (le_trans zero_le_one hx.le) a
  have htail : (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ a) ≤ (-1) / (a + 1) := by
    calc
      (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ a) ≤
          ∫ x in Set.Ioi (1 : ℝ), x ^ a := by
        simpa [Nat.cast_add, Nat.add_assoc] using
          AntitoneOn.tsum_comp_add_le_integral
            (f := fun x : ℝ => x ^ a) 1
            (by simpa using hanti) (by simpa using hint) (by simpa using hnonneg)
      _ = (-1) / (a + 1) := by
        rw [integral_Ioi_rpow_of_lt ha zero_lt_one]
        norm_num
  rw [← hsum.sum_add_tsum_nat_add 2]
  have hhead : ∑ i ∈ Finset.range 2, (i : ℝ) ^ a = 1 := by
    norm_num [Finset.sum_range_succ, Real.zero_rpow (by linarith : a ≠ 0)]
  rw [hhead]
  simpa only [Nat.cast_add, Nat.cast_ofNat, add_comm] using add_le_add_left htail 1

/-- The shifted finite Euler product is bounded by the elementary integral
estimate for the zeta series. -/
lemma shiftedEuler_le_one_add_log (z : ℕ) (hz : 2 ≤ z) :
    (∏ p ∈ Nat.primesLE z,
      (1 - (p : ℝ) ^ (-(1 + (Real.log z)⁻¹)))⁻¹) ≤
        1 + Real.log z := by
  let a : ℝ := -(1 + (Real.log z)⁻¹)
  have hzreal : (1 : ℝ) < z := by exact_mod_cast hz
  have hlog : 0 < Real.log z := Real.log_pos hzreal
  have ha : a < -1 := by
    dsimp [a]
    have : 0 < (Real.log (z : ℝ))⁻¹ := inv_pos.mpr hlog
    linarith
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ a) :=
    Real.summable_nat_rpow.mpr ha
  calc
    (∏ p ∈ Nat.primesLE z,
      (1 - (p : ℝ) ^ (-(1 + (Real.log z)⁻¹)))⁻¹) =
        ∑' m : (z + 1).smoothNumbers, (m : ℝ) ^ a := by
      rw [← finite_euler_eq_smooth_tsum ha]
      simp [a, Nat.primesBelow, Nat.primesLE]
    _ ≤ ∑' n : ℕ, (n : ℝ) ^ a := by
      exact hsum.tsum_subtype_le (fun n : ℕ => (n : ℝ) ^ a)
        ((z + 1).smoothNumbers) (fun _ => by positivity)
    _ ≤ 1 + (-1) / (a + 1) := tsum_nat_rpow_le a ha
    _ = 1 + Real.log z := by
      dsimp [a]
      rw [show -(1 + (Real.log (z : ℝ))⁻¹) + 1 =
        -(Real.log (z : ℝ))⁻¹ by ring]
      field_simp [hlog.ne']

/-- A robust local comparison.  The hypotheses are tailored to `x = 1/p`
and `y = p^(-1-1/log z)` for primes `p ≥ 5`. -/
lemma localFactor_le_shifted_pow_six {x y : ℝ}
    (_hx0 : 0 ≤ x) (hxy : x ≤ 3 * y) (hy0 : 0 ≤ y) (hy5 : y ≤ 1 / 5) :
    (1 - x)⁻¹ ≤ ((1 - y)⁻¹) ^ 6 := by
  have hx1 : x < 1 := by linarith
  have hy1 : y < 1 := by linarith
  have hq1 : 0 ≤ 3 - 15 * y := by linarith
  have hq2 : 0 ≤ y ^ 2 * (20 - 15 * y) :=
    mul_nonneg (sq_nonneg y) (by linarith)
  have hq3 : 0 ≤ y ^ 4 * (6 - y) :=
    mul_nonneg (by positivity) (by linarith)
  have hpoly : (1 - y) ^ 6 ≤ 1 - 3 * y := by
    rw [← sub_nonneg]
    have hid : 1 - 3 * y - (1 - y) ^ 6 =
        y * ((3 - 15 * y) + y ^ 2 * (20 - 15 * y) + y ^ 4 * (6 - y)) := by ring
    rw [hid]
    exact mul_nonneg hy0 (add_nonneg (add_nonneg hq1 hq2) hq3)
  have hden : (1 - y) ^ 6 ≤ 1 - x :=
    hpoly.trans (sub_le_sub_left hxy 1)
  rw [inv_pow]
  exact (inv_le_inv₀ (sub_pos.mpr hx1) (pow_pos (sub_pos.mpr hy1) 6)).2 hden

lemma oneFactor_le_shifted_pow_six (z p : ℕ) (hz : 3 ≤ z)
    (hp : p ∈ EulerBounds.oddPrimesLE z) (hp3 : p ≠ 3) :
    EulerBounds.oneFactor p ≤
      ((1 - (p : ℝ) ^ (-(1 + (Real.log z)⁻¹)))⁻¹) ^ 6 := by
  have hprime := EulerBounds.prime_of_mem_oddPrimesLE hp
  have hp2 := EulerBounds.ne_two_of_mem_oddPrimesLE hp
  have hptwo : 2 ≤ p := hprime.two_le
  have hpz : p ≤ z := by
    simp only [EulerBounds.oddPrimesLE, Finset.mem_erase, Nat.mem_primesLE] at hp
    exact hp.2.1
  have hp4 : p ≠ 4 := by
    intro h
    subst p
    norm_num at hprime
  have hp5 : 5 ≤ p := by omega
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hprime.one_le
  have hz1 : (1 : ℝ) < z := by exact_mod_cast (lt_of_lt_of_le (by omega : 1 < 3) hz)
  have hlog : 0 < Real.log z := Real.log_pos hz1
  let d : ℝ := (Real.log z)⁻¹
  let x : ℝ := (p : ℝ)⁻¹
  let y : ℝ := (p : ℝ) ^ (-(1 + d))
  have hd0 : 0 ≤ d := (inv_pos.mpr hlog).le
  have hpd : (p : ℝ) ^ d < 3 := by
    calc
      (p : ℝ) ^ d ≤ (z : ℝ) ^ d :=
        Real.rpow_le_rpow hp0.le (by exact_mod_cast hpz) hd0
      _ = Real.exp 1 := by
        dsimp [d]
        exact Real.rpow_inv_log (by positivity) (ne_of_gt hz1)
      _ < 3 := Real.exp_one_lt_three
  have hpinv : (1 / 3 : ℝ) < ((p : ℝ) ^ d)⁻¹ := by
    simpa only [one_div] using
      (inv_lt_inv₀ (show (0 : ℝ) < 3 by norm_num)
        (Real.rpow_pos_of_pos hp0 d)).2 hpd
  have hy_eq : y = x * (p : ℝ) ^ (-d) := by
    dsimp [x, y]
    rw [show -(1 + d) = (-1 : ℝ) + (-d) by ring, Real.rpow_add hp0,
      Real.rpow_neg_one]
  have hxy : x ≤ 3 * y := by
    have hi : (1 / 3 : ℝ) ≤ (p : ℝ) ^ (-d) := by
      rw [Real.rpow_neg hp0.le]
      exact hpinv.le
    have hx0 : 0 ≤ x := by dsimp [x]; positivity
    have hm := mul_le_mul_of_nonneg_left hi hx0
    rw [hy_eq]
    nlinarith
  have ha : -(1 + d) ≤ (-1 : ℝ) := by
    dsimp [d]
    linarith [inv_pos.mpr hlog]
  have hypinv : (p : ℝ)⁻¹ ≤ (1 / 5 : ℝ) := by
    simpa only [one_div] using
      (inv_le_inv₀ hp0 (show (0 : ℝ) < 5 by norm_num)).2 (by exact_mod_cast hp5)
  have hy5 : y ≤ 1 / 5 := by
    dsimp [y]
    exact (Real.rpow_le_rpow_of_exponent_le hp1 ha).trans_eq
      (Real.rpow_neg_one (p : ℝ)) |>.trans hypinv
  rw [EulerBounds.oneFactor]
  exact localFactor_le_shifted_pow_six
    (by positivity) hxy (by positivity) hy5

/-- Polynomial upper Mertens estimate.  The isolated factor at `p = 3`
accounts for the harmless leading constant `2`. -/
theorem mertens_odd_le_two_mul_log_pow_six (z : ℕ) (hz : 3 ≤ z) :
    EulerBounds.mertensProduct (EulerBounds.oddPrimesLE z) ≤
      2 * (1 + Real.log z) ^ 6 := by
  let F : ℕ → ℝ := fun p =>
    (1 - (p : ℝ) ^ (-(1 + (Real.log z)⁻¹)))⁻¹
  have hthree : 3 ∈ EulerBounds.oddPrimesLE z := by
    exact Finset.mem_erase.mpr ⟨by norm_num,
      Nat.mem_primesLE.mpr ⟨hz, by norm_num⟩⟩
  have hlocal : ∏ p ∈ (EulerBounds.oddPrimesLE z).erase 3,
      EulerBounds.oneFactor p ≤
        (∏ p ∈ (EulerBounds.oddPrimesLE z).erase 3, F p) ^ 6 := by
    calc
      ∏ p ∈ (EulerBounds.oddPrimesLE z).erase 3, EulerBounds.oneFactor p ≤
          ∏ p ∈ (EulerBounds.oddPrimesLE z).erase 3, (F p) ^ 6 := by
        apply Finset.prod_le_prod
        · intro p hp
          exact (EulerBounds.oneFactor_pos
            (EulerBounds.prime_of_mem_oddPrimesLE (Finset.mem_of_mem_erase hp)).one_lt).le
        · intro p hp
          exact oneFactor_le_shifted_pow_six z p hz
            (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)
      _ = (∏ p ∈ (EulerBounds.oddPrimesLE z).erase 3, F p) ^ 6 := by
        rw [Finset.prod_pow]
  have hsubset : (EulerBounds.oddPrimesLE z).erase 3 ⊆ Nat.primesLE z := by
    intro p hp
    have hp' := Finset.mem_of_mem_erase hp
    exact (Finset.mem_erase.mp hp').2
  have hFone : ∀ p ∈ Nat.primesLE z, 1 ≤ F p := by
    intro p hp
    have hprime := Nat.prime_of_mem_primesLE hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
    have hz1 : (1 : ℝ) < z := by exact_mod_cast (lt_of_lt_of_le (by omega : 1 < 3) hz)
    have hlog : 0 < Real.log z := Real.log_pos hz1
    have ha : -(1 + (Real.log z)⁻¹) ≤ (-1 : ℝ) := by
      linarith [inv_pos.mpr hlog]
    have hpow : (p : ℝ) ^ (-(1 + (Real.log z)⁻¹)) ≤ (p : ℝ)⁻¹ := by
      have hr := Real.rpow_le_rpow_of_exponent_le hp1.le ha
      exact hr.trans_eq (Real.rpow_neg_one (p : ℝ))
    have hinv : (p : ℝ)⁻¹ < 1 := (inv_lt_one₀ (lt_trans zero_lt_one hp1)).2 hp1
    dsimp [F]
    exact (one_le_inv₀ (sub_pos.mpr (hpow.trans_lt hinv))).2
      (by have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ p) (-(1 + (Real.log z)⁻¹)); linarith)
  have hFprod : ∏ p ∈ (EulerBounds.oddPrimesLE z).erase 3, F p ≤
      ∏ p ∈ Nat.primesLE z, F p :=
    Finset.prod_le_prod_of_subset_of_one_le hsubset
      (fun p hp => (zero_le_one.trans (hFone p (hsubset hp))))
      (fun p hp _ => hFone p hp)
  have hshift : ∏ p ∈ Nat.primesLE z, F p ≤ 1 + Real.log z := by
    exact shiftedEuler_le_one_add_log z (le_trans (by omega) hz)
  have hlognonneg : 0 ≤ 1 + Real.log z := by
    have : 0 ≤ Real.log (z : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ z by omega))
    linarith
  have hFprod0 : 0 ≤ ∏ p ∈ (EulerBounds.oddPrimesLE z).erase 3, F p := by
    apply Finset.prod_nonneg
    intro p hp
    exact zero_le_one.trans (hFone p (hsubset hp))
  have hrest : ∏ p ∈ (EulerBounds.oddPrimesLE z).erase 3,
      EulerBounds.oneFactor p ≤ (1 + Real.log z) ^ 6 :=
    hlocal.trans (pow_le_pow_left₀ hFprod0 (hFprod.trans hshift) 6)
  rw [EulerBounds.mertensProduct]
  rw [← Finset.mul_prod_erase (EulerBounds.oddPrimesLE z) EulerBounds.oneFactor hthree]
  have hfactor : EulerBounds.oneFactor 3 ≤ 2 := EulerBounds.oneFactor_le_two (by norm_num)
  have hrest0 : 0 ≤ ∏ p ∈ (EulerBounds.oddPrimesLE z).erase 3,
      EulerBounds.oneFactor p := by
    apply Finset.prod_nonneg
    intro p hp
    exact (EulerBounds.oneFactor_pos
      (EulerBounds.prime_of_mem_oddPrimesLE (Finset.mem_of_mem_erase hp)).one_lt).le
  exact mul_le_mul hfactor hrest hrest0 (by positivity)

end GreedyPrimeArray.Mertens

/-! Traversal order, parity, and the rank of the unique odd value in each row
of the prime-row, composite-column array. -/

namespace GreedyPrimeArray

open OMA.S_oeis_a117351 Finset

abbrev Greedy (A : ℕ → ℕ → ℕ) :=
  ∀ r c, IsLeast {m | Eligible A r c m} (A r c)

private def diagonalStart (s : ℕ) := s*(s+1)/2

private theorem diagonal_succ (s : ℕ) : diagonalStart (s+1) = diagonalStart s+s+1 := by
  unfold diagonalStart
  rw [show (s+1)*(s+1+1) = s*(s+1)+2*(s+1) by ring]
  omega

private theorem location (r c : ℕ) :
    diagonalStart (r+c) ≤ position r c ∧ position r c < diagonalStart (r+c+1) := by
  change _ ≤ diagonalStart (r+c) + (if _ then c else r) ∧
    diagonalStart (r+c) + (if _ then c else r) < _
  rw [diagonal_succ]
  split <;> omega

theorem earlier_diagonal {r c i j : ℕ} (h : r+c < i+j) : position r c < position i j := by
  have hm : Monotone diagonalStart := monotone_nat_of_le_succ fun n => by rw [diagonal_succ]; omega
  exact ((location r c).2.trans_le (hm h)).trans_le (location i j).1

theorem same_position {r c i j : ℕ} (h : position r c = position i j) : r=i ∧ c=j := by
  have hs : r+c=i+j := by
    rcases lt_trichotomy (r+c) (i+j) with hlt|he|hgt
    · exact False.elim ((earlier_diagonal hlt).ne h)
    · exact he
    · exact False.elim ((earlier_diagonal hgt).ne h.symm)
  simp only [position, hs] at h
  split at h <;> omega

theorem greedy_injective {A : ℕ → ℕ → ℕ} (g : Greedy A) :
    Function.Injective (fun p : ℕ × ℕ => A p.1 p.2) := by
  rintro ⟨r,c⟩ ⟨i,j⟩ he
  change A r c = A i j at he
  rcases lt_trichotomy (position r c) (position i j) with h|h|h
  · exact False.elim ((g i j).1.2.1 r c h he)
  · exact Prod.ext (same_position h).1 (same_position h).2
  · exact False.elim ((g r c).1.2.1 i j h he.symm)

theorem row_prime_odd {A : ℕ → ℕ → ℕ} (g : Greedy A) (r k : ℕ) :
    (∑ i ∈ range (k+2), A r i).Prime ∧ (∑ i ∈ range (k+2), A r i)%2 = 1 := by
  have hp := (g r (k+1)).1.2.2.1 (by omega)
  rw [← sum_range_succ] at hp
  refine ⟨hp,hp.eq_two_or_odd.resolve_left ?_⟩
  have hpos := (g r 0).1.1
  have hlast := (g r (k+1)).1.1
  have hdiff : A r 0 ≠ A r (k+1) := fun h => by
    have he := greedy_injective g (a₁ := (r,0)) (a₂ := (r,k+1)) h
    simp at he
  have hbase : A r 0 ≤ ∑ i ∈ range (k+1), A r i :=
    single_le_sum (f:=A r) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  rw [sum_range_succ]
  omega

theorem tail_even {A : ℕ → ℕ → ℕ} (g : Greedy A) {c : ℕ} (r : ℕ) (hc : 2 ≤ c) :
    A r c % 2 = 0 := by
  obtain ⟨k,rfl⟩ : ∃ k,c=k+2 := ⟨c-2,by omega⟩
  have h₁ := (row_prime_odd g r k).2
  have h₂ := (row_prime_odd g r (k+1)).2
  rw [show k+1+2=k+2+1 by omega,sum_range_succ] at h₂
  omega

def oddColumn (A : ℕ → ℕ → ℕ) (r : ℕ) := if A r 0 % 2 = 1 then 0 else 1
def oddRank (A : ℕ → ℕ → ℕ) (r : ℕ) := A r (oddColumn A r)/2

theorem first_two {A : ℕ → ℕ → ℕ} (g : Greedy A) (r : ℕ) :
    (A r 0+A r 1).Prime ∧ (A r 0+A r 1)%2=1 := by
  simpa [sum_range_succ] using row_prime_odd g r 0

theorem rank_value {A : ℕ → ℕ → ℕ} (g : Greedy A) (r : ℕ) :
    2*oddRank A r+1 = A r (oddColumn A r) := by
  have h := (first_two g r).2
  unfold oddRank oddColumn
  split <;> omega

theorem rank_injective {A : ℕ → ℕ → ℕ} (g : Greedy A) : Function.Injective (oddRank A) := by
  intro i j hij
  have h := (rank_value g i).symm.trans ((congrArg (fun x => 2*x+1) hij).trans (rank_value g j))
  exact congrArg Prod.fst (greedy_injective g (a₁ := (i,oddColumn A i))
    (a₂ := (j,oddColumn A j)) h)

theorem value_of_odd_entry {A : ℕ → ℕ → ℕ} (g : Greedy A) {r c : ℕ}
    (h : A r c % 2 = 1) : A r c = 2*oddRank A r+1 := by
  rw [rank_value g]
  have hc : c ≤ 1 := by by_contra! hc; have := tail_even g r hc; omega
  have hp := (first_two g r).2
  interval_cases c <;> simp only [oddColumn] <;> split <;> omega

theorem before_first_row_bound {i j r : ℕ} (h : position i j < position r 0) : i < r := by
  by_contra! hh
  by_cases he : r+0 < i+j
  · exact (earlier_diagonal he).not_gt h
  · have hi : i=r := by omega
    have hj : j=0 := by omega
    simp [hi,hj] at h

theorem before_third_row_bound {i j r : ℕ} (h : position i j < position r 2) : i ≤ r+2 := by
  by_contra! hh
  exact (earlier_diagonal (show r+2 < i+j by omega)).not_gt h


end GreedyPrimeArray

/-!
Elementary existence lemmas for the greedy prime-row/composite-column array.

The key point is that two different partial sums can always be completed in
opposite ways.  Dirichlet supplies a prime in a residue class chosen so that
the other completed sum has a proper prime divisor.
-/

namespace GreedyPrimeArray

open Nat

/-- If the two partial sums differ, arbitrarily large entries complete the
first sum to a prime and the second sum to a composite number. -/
theorem exists_prime_composite_extension_gt (U V B : ℕ) (hUV : U ≠ V) :
    ∃ x : ℕ, B < x ∧ (U + x).Prime ∧ 2 ≤ V + x ∧ ¬ (V + x).Prime := by
  obtain ⟨q, hq_gt, hq⟩ := Nat.exists_infinite_primes (max U V + 1)
  have hUq : U < q := by omega
  have hVq : V < q := by omega
  let a := if V ≤ U then U - V else q - (V - U)
  have ha_pos : 0 < a := by
    dsimp [a]
    split <;> omega
  have ha_lt : a < q := by
    dsimp [a]
    split <;> omega
  have haq : a.Coprime q := by
    rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]
    intro hd
    have := Nat.le_of_dvd (by omega : 0 < a) hd
    omega
  obtain ⟨p, hp_gt, hp, hpmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (U + q + V + B + 2) hq.ne_zero haq
  have hpU : U < p := by omega
  let x := p - U
  have hxB : B < x := by
    dsimp [x]
    omega
  have hUx : U + x = p := by
    dsimp [x]
    omega
  have hsum_mod : p + V ≡ U [MOD q] := by
    calc
      p + V ≡ a + V [MOD q] := hpmod.add_right V
      _ ≡ U [MOD q] := by
        by_cases hVU : V ≤ U
        · have hEq : (if V ≤ U then U - V else q - (V - U)) + V = U := by
            simp [hVU, Nat.sub_add_cancel hVU]
          rw [hEq]
        · have hEq : (if V ≤ U then U - V else q - (V - U)) + V = q + U := by
            simp [hVU]
            omega
          rw [hEq]
          simp [Nat.add_comm]
  have hq_dvd : q ∣ V + x := by
    have hEq : p + V = U + (V + x) := by
      dsimp [x]
      omega
    rw [hEq] at hsum_mod
    have hz : V + x ≡ 0 [MOD q] := by
      apply Nat.ModEq.add_left_cancel' U
      simpa using hsum_mod
    exact Nat.modEq_zero_iff_dvd.mp hz
  have hq_lt_sum : q < V + x := by
    dsimp [x]
    omega
  have hsum_two : 2 ≤ V + x := by omega
  refine ⟨x, hxB, ?_, hsum_two, ?_⟩
  · simpa [hUx] using hp
  · intro hprime
    rcases (Nat.dvd_prime hprime).mp hq_dvd with hq1 | heq
    · exact hq.ne_one hq1
    · omega

/-- Unboundedness-free form convenient when only positivity is needed. -/
theorem exists_prime_composite_extension (U V : ℕ) (hUV : U ≠ V) :
    ∃ x : ℕ, 0 < x ∧ (U + x).Prime ∧ 2 ≤ V + x ∧ ¬ (V + x).Prime :=
  exists_prime_composite_extension_gt U V 0 hUV

end GreedyPrimeArray

/-!
An independent well-founded construction of the greedy array.  This file
separates the generic recursion from the one remaining geometric fact needed
for existence: at an interior cell the preceding row and column sums differ.
-/

namespace GreedyPrimeArray

open OMA.S_oeis_a117351 Finset

abbrev ArrayFn := ℕ → ℕ → ℕ

noncomputable def stage (t : ℕ) : ArrayFn :=
  Nat.strongRecOn t fun t rec r c =>
    sInf {m | Eligible (fun i j => if h : position i j < t then rec _ h i j else 0) r c m}

noncomputable def canonical (r c : ℕ) := stage (position r c) r c

theorem eligible_congr_of_past {A B : ArrayFn} {r c : ℕ}
    (h : ∀ i j, position i j < position r c → A i j = B i j) (m : ℕ) :
    Eligible A r c m ↔ Eligible B r c m := by
  have hr : (∑ j ∈ range c, A r j) = ∑ j ∈ range c, B r j := by
    apply sum_congr rfl
    intro j hj
    exact h r j (earlier_diagonal (by have := mem_range.mp hj; omega))
  have hc : (∑ i ∈ range r, A i c) = ∑ i ∈ range r, B i c := by
    apply sum_congr rfl
    intro i hi
    exact h i c (earlier_diagonal (by have := mem_range.mp hi; omega))
  simp only [Eligible, hr, hc]
  constructor
  · rintro ⟨hp, fresh, hrow, hcol⟩
    exact ⟨hp, fun i j hij => (h i j hij) ▸ fresh i j hij, hrow, hcol⟩
  · rintro ⟨hp, fresh, hrow, hcol⟩
    exact ⟨hp, fun i j hij => (h i j hij).symm ▸ fresh i j hij, hrow, hcol⟩

theorem canonical_eq_sInf (r c : ℕ) :
    canonical r c = sInf {m | Eligible canonical r c m} := by
  unfold canonical stage
  rw [Nat.strongRecOn_eq]
  congr 1
  ext m
  apply eligible_congr_of_past
  intro i j hij
  simp [hij]

theorem canonical_least {r c : ℕ} (h : ∃ m, Eligible canonical r c m) :
    IsLeast {m | Eligible canonical r c m} (canonical r c) := by
  rw [canonical_eq_sInf]
  exact ⟨Nat.sInf_mem h, fun _ hm => Nat.sInf_le hm⟩

def rowPrefix (A : ArrayFn) (r c : ℕ) := ∑ j ∈ range c, A r j
def colPrefix (A : ArrayFn) (r c : ℕ) := ∑ i ∈ range r, A i c

theorem earlier_coordinate_bound {i j r c : ℕ}
    (h : position i j < position r c) : i ≤ r+c ∧ j ≤ r+c := by
  have hs : i+j ≤ r+c := by
    by_contra! hs
    exact (earlier_diagonal hs).not_gt h
  omega

theorem past_bounded (A : ArrayFn) (r c : ℕ) :
    ∃ N, ∀ i j, position i j < position r c → A i j ≤ N := by
  classical
  let cells := range (r+c+1) ×ˢ range (r+c+1)
  let N := cells.sup fun z => A z.1 z.2
  refine ⟨N, fun i j hij => ?_⟩
  have hb := earlier_coordinate_bound hij
  exact le_sup (f := fun z : ℕ × ℕ => A z.1 z.2)
    (mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩ : (i,j) ∈ cells)

/-- Candidate existence at a cell, assuming either it is on the boundary or
its two preceding partial sums differ. -/
theorem exists_eligible_of_boundary_or_ne (A : ArrayFn) (r c : ℕ)
    (h : r = 0 ∨ c = 0 ∨ rowPrefix A r c ≠ colPrefix A r c) :
    ∃ m, Eligible A r c m := by
  classical
  obtain ⟨N, hN⟩ := past_bounded A r c
  rcases h with rfl | rfl | hne
  · obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N + rowPrefix A 0 c + 1)
    let m := p - rowPrefix A 0 c
    refine ⟨m, by dsimp [m]; omega, ?_, ?_, by omega⟩
    · intro i j hij heq
      have := hN i j hij
      omega
    · intro _
      change (rowPrefix A 0 c + m).Prime
      have : rowPrefix A 0 c + m = p := by dsimp [m]; omega
      simpa [this] using hp
  · let C := colPrefix A r 0
    let m := C + 2 * (N+2)
    refine ⟨m, by dsimp [m]; omega, ?_, by omega, ?_⟩
    · intro i j hij heq
      have := hN i j hij
      dsimp [m] at heq
      omega
    · intro _
      change 2 ≤ C+m ∧ ¬ (C+m).Prime
      have he : C+m = 2*(C+N+2) := by dsimp [m]; ring
      rw [he]
      exact ⟨by omega, by simp [Nat.prime_mul_iff]⟩
  · obtain ⟨m, hmN, hp, hc2, hc⟩ :=
      exists_prime_composite_extension_gt (rowPrefix A r c) (colPrefix A r c) N hne
    refine ⟨m, by omega, ?_, ?_, ?_⟩
    · intro i j hij heq
      have := hN i j hij
      omega
    · intro _
      exact hp
    · intro _
      exact ⟨hc2, hc⟩

/-- Once row/column-prefix separation is known for the canonical array, the
full greedy leastness property follows immediately. -/
theorem canonical_greedy
    (separate : ∀ r c, 0 < r → 0 < c →
      rowPrefix canonical r c ≠ colPrefix canonical r c) :
    Greedy canonical := by
  intro r c
  apply canonical_least
  apply exists_eligible_of_boundary_or_ne
  by_cases hr : r = 0
  · exact Or.inl hr
  by_cases hc : c = 0
  · exact Or.inr (Or.inl hc)
  exact Or.inr (Or.inr (separate r c (Nat.pos_of_ne_zero hr) (Nat.pos_of_ne_zero hc)))

end GreedyPrimeArray

/-! Local consequences of a valid prefix of the canonical construction. -/

namespace GreedyPrimeArray

open OMA.S_oeis_a117351 Finset

def ValidBefore (t : ℕ) :=
  ∀ r c, position r c < t → Eligible canonical r c (canonical r c)

theorem valid_distinct {t : ℕ} (h : ValidBefore t) {r c i j : ℕ}
    (hrc : position r c < t) (hij : position i j < t)
    (he : canonical r c = canonical i j) : r = i ∧ c = j := by
  rcases lt_trichotomy (position r c) (position i j) with hlt | heq | hgt
  · exact False.elim ((h i j hij).2.1 r c hlt he)
  · exact same_position heq
  · exact False.elim ((h r c hrc).2.1 i j hgt he.symm)

theorem rowPrefix_succ (A : ArrayFn) (r c : ℕ) :
    rowPrefix A r (c+1) = rowPrefix A r c + A r c := sum_range_succ _ _

theorem colPrefix_succ (A : ArrayFn) (r c : ℕ) :
    colPrefix A (r+1) c = colPrefix A r c + A r c := sum_range_succ _ _

theorem canonical_zero_zero : canonical 0 0 = 1 := by
  have hel : Eligible canonical 0 0 1 := by
    simp [Eligible, position]
  have hleast := canonical_least ⟨1, hel⟩
  have hpos := hleast.1.1
  have hub := hleast.2 hel
  omega

theorem canonical_zero_one : canonical 0 1 = 2 := by
  have hel : Eligible canonical 0 1 2 := by
    refine ⟨by omega, ?_, ?_, by omega⟩
    · intro i j hij he
      have hb := earlier_coordinate_bound hij
      have hi : i ≤ 1 := hb.1
      have hj : j ≤ 1 := hb.2
      interval_cases i <;> interval_cases j <;>
        simp_all [position, canonical_zero_zero]
    · intro _
      norm_num [canonical_zero_zero]
  have hleast := canonical_least ⟨2, hel⟩
  have hpos := hleast.1.1
  have hne : canonical 0 1 ≠ 1 := by
    intro he
    exact hleast.1.2.1 0 0 (by decide) (by simp [canonical_zero_zero, he])
  have hub := hleast.2 hel
  omega

theorem row_prime_of_valid {t r c : ℕ} (h : ValidBefore t)
    (hpast : position r (c+1) < t) :
    (rowPrefix canonical r (c+2)).Prime ∧ rowPrefix canonical r (c+2) % 2 = 1 := by
  have hp := (h r (c+1) hpast).2.2.1 (by omega)
  change (rowPrefix canonical r (c+1) + canonical r (c+1)).Prime at hp
  rw [← rowPrefix_succ] at hp
  have hp' : (rowPrefix canonical r (c+2)).Prime := by convert hp using 1
  refine ⟨hp', hp'.eq_two_or_odd.resolve_left ?_⟩
  have hfirst := (h r 0 ((earlier_diagonal (by omega : r+0 < r+(c+1))).trans hpast)).1
  have hlast := (h r (c+1) hpast).1
  have hne : canonical r 0 ≠ canonical r (c+1) := by
    intro he
    have eq := valid_distinct h
      ((earlier_diagonal (by omega : r+0 < r+(c+1))).trans hpast) hpast he
    omega
  have hle : canonical r 0 ≤ rowPrefix canonical r (c+1) :=
    single_le_sum (f := canonical r) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (by omega : 0 < c+1))
  rw [rowPrefix_succ]
  omega

theorem tail_even_of_valid {t r c : ℕ} (h : ValidBefore t)
    (hc : 2 ≤ c) (hpast : position r c < t) : canonical r c % 2 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, c=k+2 := ⟨c-2, by omega⟩
  have hprev : position r (k+1) < t :=
    (earlier_diagonal (by omega : r+(k+1) < r+(k+2))).trans hpast
  have ho₁ := (row_prime_of_valid h hprev).2
  have ho₂ := (row_prime_of_valid h hpast).2
  rw [show k+1+2=k+2+1 by omega, rowPrefix_succ] at ho₂
  omega

theorem separate_far {t r c : ℕ} (h : ValidBefore t)
    (hr : 0 < r) (hc : 2 ≤ c) (hcell : position r c = t) :
    rowPrefix canonical r c ≠ colPrefix canonical r c := by
  have hrowCell : position r (c-1) < t := by
    rw [← hcell]
    exact earlier_diagonal (by omega)
  have hrow : (rowPrefix canonical r c).Prime := by
    have := (h r (c-1) hrowCell).2.2.1 (by omega)
    change (rowPrefix canonical r (c-1) + canonical r (c-1)).Prime at this
    rw [← rowPrefix_succ] at this
    simpa [show c-1+1=c by omega] using this
  by_cases hr1 : r = 1
  · subst r
    have htop : position 0 c < t := by rw [← hcell]; exact earlier_diagonal (by omega)
    have heven := tail_even_of_valid h hc htop
    have hcol : colPrefix canonical 1 c = canonical 0 c := by simp [colPrefix]
    intro heq
    rw [heq, hcol] at hrow
    rcases hrow.eq_two_or_odd with hp2 | hpodd
    · have hne : canonical 0 c ≠ canonical 0 1 :=
        ((h 0 c htop).2.1 0 1 (earlier_diagonal (by omega))).symm
      rw [canonical_zero_one] at hne
      omega
    · omega
  · have hr2 : 2 ≤ r := by omega
    have hcolCell : position (r-1) c < t := by
      rw [← hcell]
      exact earlier_diagonal (by omega)
    have hnprime : ¬ (colPrefix canonical r c).Prime := by
      have := (h (r-1) c hcolCell).2.2.2 (by omega)
      change 2 ≤ colPrefix canonical (r-1) c + canonical (r-1) c ∧
        ¬ (colPrefix canonical (r-1) c + canonical (r-1) c).Prime at this
      rw [← colPrefix_succ] at this
      simpa [show r-1+1=r by omega] using this.2
    exact fun heq => hnprime (heq ▸ hrow)

end GreedyPrimeArray

/-! The first-column/second-column separation beyond the finite prefix. -/

namespace GreedyPrimeArray

open OMA.S_oeis_a117351 Finset

noncomputable def rowOddRepresentative (r : ℕ) :=
  if canonical r 0 % 2 = 1 then canonical r 0 else canonical r 1

theorem odd_entry_is_representative {t i j : ℕ} (h : ValidBefore t)
    (hpast : position i j < t) (hodd : canonical i j % 2 = 1) :
    canonical i j = rowOddRepresentative i := by
  have hj : j ≤ 1 := by
    by_contra! hj
    have := tail_even_of_valid h (by omega : 2 ≤ j) hpast
    omega
  interval_cases j
  · simp [rowOddRepresentative, hodd]
  · have hzero : position i 0 < t :=
      (earlier_diagonal (by omega : i+0 < i+1)).trans hpast
    have hnot : canonical i 0 % 2 ≠ 1 := by
      intro hz
      have hs := (row_prime_of_valid h hpast).2
      simp [rowPrefix, sum_range_succ] at hs
      omega
    simp [rowOddRepresentative, hnot]

private def residueStart (C : ℕ) :=
  if C % 3 = 0 then 3 else if C % 3 = 1 then 5 else 1

theorem first_column_linear_bound {t r : ℕ} (hr : 3 ≤ r)
    (h : ValidBefore t) (hcur : position r 0 < t) :
    canonical r 0 ≤ 6*r+5 := by
  classical
  let C := colPrefix canonical r 0
  let candidate := fun k => residueStart C + 6*k
  let prior := (range r).image rowOddRepresentative
  let choices := (range (r+1)).image candidate
  have hstart : 1 ≤ residueStart C ∧ residueStart C ≤ 5 ∧
      residueStart C % 2 = 1 ∧ (C + residueStart C) % 3 = 0 := by
    unfold residueStart
    split
    · omega
    · split <;> omega
  have hchoices : choices.card = r+1 := by
    change ((range (r+1)).image candidate).card = _
    rw [card_image_of_injective _]
    · simp
    · intro a b hab
      dsimp [candidate] at hab
      omega
  have hprior : prior.card ≤ r := by
    simpa using (card_image_le : ((range r).image rowOddRepresentative).card ≤ (range r).card)
  obtain ⟨m, hmChoice, hmPrior⟩ :=
    exists_mem_notMem_of_card_lt_card (s := prior) (t := choices) (by omega)
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hmChoice
  have hklt := mem_range.mp hk
  have hodd : candidate k % 2 = 1 := by dsimp [candidate]; omega
  have hfresh : ∀ i j, position i j < position r 0 → canonical i j ≠ candidate k := by
    intro i j hij heq
    have hi : i < r := before_first_row_bound hij
    have hv := odd_entry_is_representative h (hij.trans hcur) (heq ▸ hodd)
    exact hmPrior (mem_image.mpr ⟨i, mem_range.mpr hi, hv.symm.trans heq⟩)
  have hC : r ≤ C := by
    change r ≤ ∑ i ∈ range r, canonical i 0
    calc
      r = ∑ _i ∈ range r, 1 := by simp
      _ ≤ ∑ i ∈ range r, canonical i 0 := by
        apply sum_le_sum
        intro i hi
        exact (h i 0 ((earlier_diagonal (by have := mem_range.mp hi; omega)).trans hcur)).1
  have hdvd : 3 ∣ C + candidate k :=
    Nat.dvd_of_mod_eq_zero (by dsimp [candidate]; omega)
  have hcomp : ¬ (C + candidate k).Prime := by
    intro hp
    rcases (Nat.dvd_prime hp).mp hdvd with he | he
    · omega
    · dsimp [candidate] at he
      omega
  have hel : Eligible canonical r 0 (candidate k) := by
    refine ⟨by dsimp [candidate]; omega, hfresh, by omega, fun _ => ?_⟩
    have hcanpos : 1 ≤ candidate k := by dsimp [candidate]; omega
    have htwo : 2 ≤ C + candidate k := by omega
    change 2 ≤ C + candidate k ∧ ¬ (C + candidate k).Prime
    exact ⟨htwo, hcomp⟩
  exact (canonical_least ⟨candidate k, hel⟩).2 hel |>.trans (by
    dsimp [candidate]
    omega)

theorem positive_finset_lower (s : Finset ℕ) (hpos : ∀ x∈s, 0 < x) :
    s.card*(s.card+1) ≤ 2*∑ x ∈ s, x := by
  induction s using Finset.strongInductionOn
  rename_i s ih
  by_cases hs : s.Nonempty
  · let M := s.max' hs
    have hM : M ∈ s := max'_mem _ _
    have hsub : s ⊆ Icc 1 M := fun x hx => mem_Icc.mpr ⟨hpos x hx, le_max' _ _ hx⟩
    have hsize : s.card ≤ M := by simpa using card_le_card hsub
    have hold := ih (s.erase M) (erase_ssubset hM)
      (fun x hx => hpos x (mem_of_mem_erase hx))
    have hc := card_erase_add_one hM
    have hsumEq := sum_erase_add (s := s) (fun x : ℕ => x) hM
    rw [← hc] at hsize ⊢
    nlinarith
  · rw [not_nonempty_iff_eq_empty.mp hs]
    simp

theorem distinct_column_lower {t r c : ℕ} (h : ValidBefore t)
    (hpast : ∀ i < r, position i c < t) :
    r*(r+1) ≤ 2*colPrefix canonical r c := by
  classical
  let vals := (range r).image fun i => canonical i c
  have hinj : Set.InjOn (fun i => canonical i c) (range r) := by
    intro i hi j hj he
    exact (valid_distinct h (hpast i (mem_range.mp hi)) (hpast j (mem_range.mp hj)) he).1
  have hcard : vals.card = r := by
    rw [card_image_of_injOn hinj, card_range]
  have hpos : ∀ x ∈ vals, 0 < x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact (h i c (hpast i (mem_range.mp hi))).1
  have hsum := positive_finset_lower vals hpos
  rw [hcard] at hsum
  rwa [sum_image (fun i hi j hj he => hinj hi hj he)] at hsum

theorem separate_first_column_large {t r : ℕ} (hr : 14 ≤ r)
    (h : ValidBefore t) (hcell : position r 1 = t) :
    rowPrefix canonical r 1 ≠ colPrefix canonical r 1 := by
  have hcur : position r 0 < t := by rw [← hcell]; exact earlier_diagonal (by omega)
  have hub := first_column_linear_bound (by omega : 3 ≤ r) h hcur
  have hlow := distinct_column_lower h (r := r) (c := 1)
    (fun i hi => by rw [← hcell]; exact earlier_diagonal (by omega))
  have hrow : rowPrefix canonical r 1 = canonical r 0 := by simp [rowPrefix]
  intro heq
  have heq' : canonical r 0 = colPrefix canonical r 1 := hrow.symm.trans heq
  rw [heq'] at hub
  nlinarith [Nat.zero_le ((r-14)^2)]

end GreedyPrimeArray

/-! The first 23 cells in diagonal traversal. Each record stores its coordinates,
entry, and the two sums preceding it. All records, sums, inverse lookups,
and greedy choices are checked by the Lean kernel. -/

namespace GreedyPrimeArray.Prefix

open OMA.S_oeis_a117351 Finset

structure Cell where
  r : ℕ
  c : ℕ
  value : ℕ
  rowSum : ℕ
  colSum : ℕ
  deriving Inhabited

private def cells : Array Cell := #[⟨0,0,1,0,0⟩, ⟨0,1,2,1,0⟩, ⟨1,0,3,0,1⟩, ⟨2,0,4,0,4⟩, ⟨1,1,8,3,2⟩, ⟨0,2,10,3,0⟩, ⟨0,3,6,13,0⟩, ⟨1,2,12,11,10⟩, ⟨2,1,15,4,10⟩, ⟨3,0,7,0,8⟩, ⟨4,0,5,0,15⟩, ⟨3,1,24,7,25⟩, ⟨2,2,18,19,22⟩, ⟨1,3,14,23,6⟩, ⟨0,4,22,19,0⟩, ⟨0,5,20,41,0⟩, ⟨1,4,16,37,22⟩, ⟨2,3,30,37,20⟩, ⟨3,2,28,31,40⟩, ⟨4,1,26,5,49⟩, ⟨5,0,13,0,20⟩, ⟨6,0,9,0,33⟩, ⟨5,1,40,13,75⟩]
private def indices : Array ℕ := #[23,0,1,2,3,10,6,9,4,21,5,23,7,20,13,8,16,23,12,23,15,23,14,23,11,23,19,23,18,23,17,23,23,23,23,23,23,23,23,23,22]
def cell (k : ℕ) := cells[k]?.getD default
def indexOf (m : ℕ) := indices[m]?.getD 23
def table (r c : ℕ) := (cell (position r c)).value

def passes (k m : ℕ) : Bool :=
  let x := cell k
  decide (0 < m ∧ k ≤ indexOf m ∧ (x.c=0 ∨ (x.rowSum+m).Prime) ∧
    (x.r=0 ∨ (2 ≤ x.colSum+m ∧ ¬(x.colSum+m).Prime)))

def valid (k : ℕ) : Bool :=
  let x := cell k
  decide (position x.r x.c = k ∧ rowPrefix table x.r x.c = x.rowSum ∧
    colPrefix table x.r x.c = x.colSum ∧ indexOf x.value = k ∧ x.value < 41 ∧
    passes k x.value = true ∧ ∀ m : Fin x.value, passes k m = false)

private theorem record (all_valid : ∀ k : Fin 23, valid k = true) {k : ℕ} (hk : k < 23) :
    position (cell k).r (cell k).c = k ∧
    rowPrefix table (cell k).r (cell k).c = (cell k).rowSum ∧
    colPrefix table (cell k).r (cell k).c = (cell k).colSum ∧
    indexOf (cell k).value = k ∧ (cell k).value < 41 ∧ passes k (cell k).value = true ∧
    ∀ m : Fin (cell k).value, passes k m = false := of_decide_eq_true (all_valid ⟨k,hk⟩)

private theorem check_equiv
    (all_valid : ∀ k : Fin 23, valid k = true)
    (inverse_valid : ∀ m : Fin 41, indexOf m < 23 → (cell (indexOf m)).value=m) {r c m : ℕ} (hk : position r c < 23) (hm : m < 41) :
    Eligible table r c m ↔ passes (position r c) m = true := by
  let k := position r c
  have h := record all_valid hk
  have coords := same_position h.1
  have hrow : rowPrefix table r c=(cell k).rowSum := by simpa [coords.1,coords.2,k] using h.2.1
  have hcol : colPrefix table r c=(cell k).colSum := by simpa [coords.1,coords.2,k] using h.2.2.1
  have hf : (∀ i j, position i j < k → table i j ≠ m) ↔ k ≤ indexOf m := by
    constructor
    · intro fresh
      by_contra! he
      have hi := record all_valid (he.trans hk)
      have hv := inverse_valid ⟨m,hm⟩ (he.trans hk)
      apply fresh (cell (indexOf m)).r (cell (indexOf m)).c (hi.1.trans_lt he)
      simpa [table,hi.1] using hv
    · intro he i j hp eq
      have hi := (record all_valid (hp.trans hk)).2.2.2.1
      change (cell (position i j)).value=m at eq
      rw [eq] at hi
      omega
  change (0 < m ∧ (∀ i j, position i j < k → table i j ≠ m) ∧
    (0 < c → (rowPrefix table r c+m).Prime) ∧
    (0 < r → 2 ≤ colPrefix table r c+m ∧ ¬(colPrefix table r c+m).Prime)) ↔ passes k m = true
  change (0 < m ∧ _ ∧ _ ∧ _) ↔ decide (_ ∧ _ ∧ _ ∧ _)=true
  rw [decide_eq_true_eq,hf,hrow,hcol]
  have er : (cell k).r=r := coords.1
  have ec : (cell k).c=c := coords.2
  rw [er,ec]
  have guard (n : ℕ) (Q : Prop) : (0 < n → Q) ↔ n=0 ∨ Q := by
    by_cases hzero : n=0
    · simp [hzero]
    · simp [hzero,Nat.pos_of_ne_zero hzero]
  simp only [guard]

private theorem least_table
    (all_valid : ∀ k : Fin 23, valid k = true)
    (inverse_valid : ∀ m : Fin 41, indexOf m < 23 → (cell (indexOf m)).value=m) {r c : ℕ} (hk : position r c < 23) :
    IsLeast {m | Eligible table r c m} (table r c) := by
  have h := (record all_valid hk).2.2.2.2
  refine ⟨(check_equiv all_valid inverse_valid hk h.1).mpr h.2.1,fun m hm => ?_⟩
  by_contra! hsmall
  have hs : passes (position r c) m = false := h.2.2 ⟨m,hsmall⟩
  have ht := (check_equiv all_valid inverse_valid hk (hsmall.trans h.1)).mp hm
  simp_all

private theorem agrees
    (all_valid : ∀ k : Fin 23, valid k = true)
    (inverse_valid : ∀ m : Fin 41, indexOf m < 23 → (cell (indexOf m)).value=m)
    {r c : ℕ} (hk : position r c < 23) : canonical r c=table r c := by
  have H (n : ℕ) : ∀ i j, position i j=n → n < 23 → canonical i j=table i j := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i j he hn
      have eqv (m : ℕ) := eligible_congr_of_past (A:=canonical) (B:=table) (r:=i) (c:=j)
        (fun u v huv => ih (position u v) (huv.trans_eq he) u v rfl ((huv.trans_eq he).trans hn)) m
      have ht := least_table all_valid inverse_valid (r:=i) (c:=j) (he.trans_lt hn)
      have hc := canonical_least ⟨table i j,(eqv _).mpr ht.1⟩
      exact Nat.le_antisymm (hc.2 ((eqv _).mpr ht.1)) (ht.2 ((eqv _).mp hc.1))
  exact H _ r c rfl hk

theorem early_separation_of_checks
    (all_valid : ∀ k : Fin 23, valid k = true)
    (inverse_valid : ∀ m : Fin 41, indexOf m < 23 → (cell (indexOf m)).value=m)
    (boundary_checks : ∀ r : Fin 6, 0 < r.val → position r 0 < 23 ∧
      (∀ i : Fin r.val, position i 1 < 23) ∧ table r 0 ≠ colPrefix table r 1)
    {r : ℕ} (hr : 0 < r) (ht : r < 6) :
    rowPrefix canonical r 1 ≠ colPrefix canonical r 1 := by
  have h := boundary_checks ⟨r,ht⟩ hr
  have hcol : colPrefix canonical r 1 = colPrefix table r 1 := by
    apply sum_congr rfl
    intro i hi
    exact agrees all_valid inverse_valid (h.2.1 ⟨i,mem_range.mp hi⟩)
  rw [hcol]
  simpa only [rowPrefix,sum_range_one,agrees all_valid inverse_valid h.1] using h.2.2

theorem col_six_of_checks (all_valid : ∀ k : Fin 23, valid k = true)
    (inverse_valid : ∀ m : Fin 41, indexOf m < 23 → (cell (indexOf m)).value=m)
    (positions : ∀ i : Fin 6, position i 1 < 23)
    (total : colPrefix table 6 1 = 115) : colPrefix canonical 6 1 = 115 := by
  calc
    colPrefix canonical 6 1 = colPrefix table 6 1 := by
      apply sum_congr rfl
      intro i hi
      exact agrees all_valid inverse_valid (positions ⟨i,mem_range.mp hi⟩)
    _ = 115 := total

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem certified : ∀ k : Fin 23, valid k = true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem inverses : ∀ m : Fin 41,
    indexOf m < 23 → (cell (indexOf m)).value=m := by decide +kernel

theorem early_separation {r : ℕ} (hr : 0 < r) (ht : r < 6) :
    rowPrefix canonical r 1 ≠ colPrefix canonical r 1 := by
  apply early_separation_of_checks certified inverses _ hr ht
  decide +kernel

theorem col_six : colPrefix canonical 6 1 = 115 := by
  apply col_six_of_checks certified inverses <;> decide +kernel


end GreedyPrimeArray.Prefix

/-! Completion of the independent existence proof for the greedy array. -/

namespace GreedyPrimeArray

open OMA.S_oeis_a117351 Finset

theorem separate_first_column_middle {t r : ℕ} (hr6 : 6 ≤ r) (hr14 : r < 14)
    (h : ValidBefore t) (hcell : position r 1 = t) :
    rowPrefix canonical r 1 ≠ colPrefix canonical r 1 := by
  have hcur : position r 0 < t := by rw [← hcell]; exact earlier_diagonal (by omega)
  have hub := first_column_linear_bound (by omega : 3 ≤ r) h hcur
  have hmono : colPrefix canonical 6 1 ≤ colPrefix canonical r 1 := by
    apply sum_le_sum_of_subset_of_nonneg (range_mono hr6)
    intro i _ _
    exact Nat.zero_le _
  rw [Prefix.col_six] at hmono
  have hrow : rowPrefix canonical r 1 = canonical r 0 := by simp [rowPrefix]
  intro heq
  have heq' : canonical r 0 = colPrefix canonical r 1 := hrow.symm.trans heq
  rw [heq'] at hub
  omega

theorem canonical_admissible : ∀ r c, Eligible canonical r c (canonical r c) := by
  suffices H : ∀ n r c, position r c = n → Eligible canonical r c (canonical r c) by
    exact fun r c => H (position r c) r c rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro r c hpos
    have past : ValidBefore (position r c) := by
      intro i j hij
      exact ih (position i j) (hij.trans_eq hpos) i j rfl
    apply (canonical_least ?_).1
    apply exists_eligible_of_boundary_or_ne
    by_cases hr : r = 0
    · exact Or.inl hr
    by_cases hc : c = 0
    · exact Or.inr (Or.inl hc)
    refine Or.inr (Or.inr ?_)
    by_cases hc1 : c = 1
    · subst c
      by_cases hr6 : r < 6
      · exact Prefix.early_separation (Nat.pos_of_ne_zero hr) hr6
      by_cases hr14 : r < 14
      · exact separate_first_column_middle (by omega) hr14 past rfl
      · exact separate_first_column_large (by omega) past rfl
    · exact separate_far past (Nat.pos_of_ne_zero hr) (by omega) rfl

theorem canonical_is_greedy : Greedy canonical := by
  intro r c
  exact canonical_least ⟨canonical r c, canonical_admissible r c⟩

theorem exists_greedy_array : ∃ A : ℕ → ℕ → ℕ, Greedy A :=
  ⟨canonical, canonical_is_greedy⟩


end GreedyPrimeArray

/-! Selecting distinct row sums from blocks where the odd ranks fill nearly
all of each initial interval. The ranks use zero-based indexing. -/

namespace GreedyPrimeArray

open Finset

def prefixImage (f : ℕ → ℕ) (t : ℕ) := (range t).image f

/-- A rank outside its row's interval is either a hole at the left endpoint
or an excess at the right endpoint. Each rank is charged only once. -/
theorem misplaced_ranks (f : ℕ → ℕ) (hf : Function.Injective f) (a b : ℕ) :
    ((Ico a b).filter fun r => f r ∉ Ico a b).card ≤
      (range a \ prefixImage f a).card + (prefixImage f b \ range b).card := by
  let bad := (Ico a b).filter fun r => f r ∉ Ico a b
  have hsub : bad.image f ⊆
      (range a \ prefixImage f a) ∪ (prefixImage f b \ range b) := by
    intro y hy
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hy
    obtain ⟨hrab, hfr⟩ := mem_filter.mp hr
    obtain ⟨hra, hrb⟩ := mem_Ico.mp hrab
    apply mem_union.mpr
    by_cases hlow : f r < a
    · left
      refine mem_sdiff.mpr ⟨mem_range.mpr hlow, ?_⟩
      rintro h
      obtain ⟨i,hi,hir⟩ := mem_image.mp h
      exact (not_lt_of_ge hra) (hf hir ▸ mem_range.mp hi)
    · right
      refine mem_sdiff.mpr ⟨mem_image.mpr ⟨r,mem_range.mpr hrb,rfl⟩, ?_⟩
      exact fun h => hfr (mem_Ico.mpr ⟨Nat.le_of_not_lt hlow,mem_range.mp h⟩)
  calc
    bad.card = (bad.image f).card := (card_image_of_injective _ hf).symm
    _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _

/-- A block longer than the sum of the three exceptions contains a row
whose rank lies in the block and whose third entry passes the cutoff. -/
theorem exists_good_row (f : ℕ → ℕ) (hf : Function.Injective f) (a b : ℕ)
    (excluded : Finset ℕ)
    (hsize : (range a \ prefixImage f a).card +
      (prefixImage f b \ range b).card + excluded.card < b-a) :
    ∃ r ∈ Ico a b, f r ∈ Ico a b ∧ r ∉ excluded := by
  classical
  by_contra! hall
  have hsub : Ico a b ⊆ ((Ico a b).filter fun r => f r ∉ Ico a b) ∪ excluded := by
    intro r hr
    by_cases hfr : f r ∈ Ico a b
    · exact mem_union_right _ (hall r hr hfr)
    · exact mem_union_left _ (mem_filter.mpr ⟨hr,hfr⟩)
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  rw [Nat.card_Ico] at hcard
  have hbad := misplaced_ranks f hf a b
  omega

/-- Sorting the selected rows by separated blocks sorts their prime centers
also. The first-column entries have an error allowance of one block width. -/
theorem separated_centers {K N w : ℕ} (_hw : 0 < w) (f e : ℕ → ℕ)
    (rows : Fin K → ℕ)
    (hr : ∀ i, rows i ∈ Ico (N+3*i.val*w) (N+3*i.val*w+w))
    (hb : ∀ i, f (rows i) ∈ Ico (N+3*i.val*w) (N+3*i.val*w+w))
    (he : ∀ i, 2*rows i ≤ e (rows i)+w ∧ e (rows i) ≤ 2*rows i+w) :
    StrictMono (fun i => e (rows i)+2*f (rows i)+1) := by
  intro i j hij
  have hs : N+3*i.val*w+3*w ≤ N+3*j.val*w := by
    have hlt : i.val+1 ≤ j.val := hij
    nlinarith [Nat.mul_le_mul_right w (Nat.mul_le_mul_left 3 hlt)]
  have hi := mem_Ico.mp (hr i)
  have hj := mem_Ico.mp (hr j)
  have hfi := mem_Ico.mp (hb i)
  have hfj := mem_Ico.mp (hb j)
  have hei := he i
  have hej := he j
  dsimp
  omega


end GreedyPrimeArray

/-! Counting holes among the odd ranks and the even values outside the first
column, using only finite prefixes. -/

open Finset

namespace GreedyPrimeArray

/-- A set of t distinct ranks has the same number of excesses above the
initial t ranks as it has holes below them. -/
theorem prefix_excess_eq_holes (f : ℕ → ℕ) (hf : Function.Injective f) (t : ℕ) :
    (prefixImage f t \ range t).card = (range t \ prefixImage f t).card := by
  apply card_sdiff_comm
  simp [prefixImage, card_image_of_injective _ hf]

/-- An estimate up to the actual first-column threshold also controls the
holes up to the row index. -/
theorem holes_below_index (used : Finset ℕ) (front t : ℕ) :
    (range t \ used).card ≤ (range front \ used).card + (t-front) := by
  have hsub : range t \ used ⊆ (range front \ used) ∪ Ico front t := by
    intro x hx
    have ht := mem_range.mp (mem_sdiff.mp hx).1
    by_cases hl : x < front
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_range.mpr hl,(mem_sdiff.mp hx).2⟩)
    · exact mem_union_right _ (mem_Ico.mpr ⟨by omega,ht⟩)
  simpa using (card_le_card hsub).trans (card_union_le _ _)

/-- If the represented ranks up to a later threshold contain almost a
full initial segment, very few ranks up to an earlier cutoff can be
missing. This version needs no inverse or rounding argument. -/
theorem missing_below_cutoff (used : Finset ℕ) (cutoff upper gap : ℕ)
    (hbound : used ⊆ range upper) (hcut : cutoff ≤ upper)
    (hfull : upper ≤ used.card + gap) :
    (range cutoff \ used).card ≤ gap := by
  have hsub : range cutoff \ used ⊆ range upper \ used := by
    intro x hx
    rcases mem_sdiff.mp hx with ⟨h,hx⟩
    exact mem_sdiff.mpr ⟨mem_range.mpr ((mem_range.mp h).trans_le hcut),hx⟩
  have h := card_le_card hsub
  rw [card_sdiff_of_subset hbound,card_range] at h
  omega

/-- Eventual strict increase of the first-column even ranks bounds the
number of other even ranks. Only entries at or after 'start' are used. -/
theorem outside_first_column (e : ℕ → ℕ) (start t upper gap : ℕ)
    (hinj : Set.InjOn e (Ico start t : Finset ℕ))
    (hbound : ∀ i ∈ Ico start t, e i < upper)
    (hcut : t ≤ upper) (hfill : upper ≤ (t-start)+gap) :
    (range t \ (Ico start t).image e).card ≤ gap := by
  apply missing_below_cutoff _ t upper gap _ hcut
  · rw [card_image_of_injOn hinj,Nat.card_Ico]
    exact hfill
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (hbound i hi)


end GreedyPrimeArray

namespace GreedyPrimeArray

open OMA.S_oeis_a117351 Finset

def firstSum (A : ℕ → ℕ → ℕ) (r : ℕ) := ∑ i ∈ range r, A i 0

def usedBefore (A : ℕ → ℕ → ℕ) (r c x : ℕ) :=
  ∃ i j, position i j < position r c ∧ A i j = x

def primeWindow (start width : ℕ) := (Ioc start (start+width)).filter Nat.Prime

theorem firstSum_succ (A : ℕ → ℕ → ℕ) (r : ℕ) :
    firstSum A (r+1) = firstSum A r+A r 0 := sum_range_succ _ _

theorem firstSum_lower {A : ℕ → ℕ → ℕ} (g : Greedy A) (r : ℕ) : r ≤ firstSum A r := by
  induction r with
  | zero => omega
  | succ r ih => rw [firstSum_succ]; have := (g r 0).1.1; omega

/-- An unused positive integer below the greedy first-column entry must
make a prime when added to the preceding column sum. -/
theorem small_unused_prime {A : ℕ → ℕ → ℕ} (g : Greedy A) {r x : ℕ}
    (hr : 2 ≤ r) (hx : 0 < x) (hs : x < A r 0) (hu : ¬usedBefore A r 0 x) :
    (firstSum A r+x).Prime := by
  by_contra h
  have hl := firstSum_lower g r
  have eligible : Eligible A r 0 x := by
    refine ⟨hx, fun i j hij heq => hu ⟨i,j,hij,heq⟩, by omega, fun _ => ?_⟩
    change 2 ≤ firstSum A r+x ∧ _
    exact ⟨by omega,h⟩
  exact hs.not_ge ((g r 0).2 eligible)

theorem even_entry_of_even_sums {A : ℕ → ℕ → ℕ} {r : ℕ}
    (h : firstSum A r % 2 = 0) (h' : firstSum A (r+1) % 2 = 0) : A r 0 % 2 = 0 := by
  rw [firstSum_succ] at h'
  omega

theorem first_col_lt_future {A : ℕ → ℕ → ℕ} (g : Greedy A) {r s : ℕ}
    (hr : 3 ≤ r) (hrs : r<s) (hev : firstSum A r % 2 = 0) (hs : A s 0 % 2 = 0) :
    A r 0 < A s 0 := by
  have hor : position r 0 < position s 0 := earlier_diagonal (by omega)
  have hd := (g s 0).1.2.1 r 0 hor
  by_contra! hle
  have hlt : A s 0 < A r 0 := by omega
  have huu : ¬usedBefore A r 0 (A s 0) := by
    rintro ⟨i,j,hij,he⟩
    exact (g s 0).1.2.1 i j (hij.trans hor) he
  have hp := small_unused_prime g (by omega : 2 ≤ r) (g s 0).1.1 hlt huu
  have hl := firstSum_lower g r
  rcases hp.eq_two_or_odd with h|h <;> omega

/-- Every odd rank below the first-column frontier that does not belong to
the earlier rows injects into one short interval of primes. -/
theorem rank_holes_prime_bound {A : ℕ → ℕ → ℕ} (g : Greedy A) {r : ℕ} (hr : 2≤r) :
    (range (A r 0/2) \ prefixImage (oddRank A) r).card ≤ (primeWindow (firstSum A r) (A r 0)).card := by
  classical
  let holes := range (A r 0/2) \ prefixImage (oddRank A) r
  let shift := fun k : ℕ => firstSum A r + (2*k+1)
  have hinj : Function.Injective shift := by intro a b h; dsimp [shift] at h; omega
  have hsub : holes.image shift ⊆ primeWindow (firstSum A r) (A r 0) := by
    intro p hp
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hp
    obtain ⟨hs,hm⟩ := mem_sdiff.mp hk
    have ht := mem_range.mp hs
    have hsmall : 2*k+1 < A r 0 := by omega
    have hnew : ¬usedBefore A r 0 (2*k+1) := by
      rintro ⟨i,j,hij,heq⟩
      have ho : A i j % 2 = 1 := by omega
      have hrep := value_of_odd_entry g ho
      exact hm (mem_image.mpr ⟨i,mem_range.mpr (before_first_row_bound hij),by omega⟩)
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,small_unused_prime g hr (by omega) hsmall hnew⟩
    all_goals dsimp [shift]; omega
  calc
    holes.card = (holes.image shift).card := (card_image_of_injective _ hinj).symm
    _ ≤ _ := card_le_card hsub


end GreedyPrimeArray

namespace GreedyPrimeArray

open OMA.S_oeis_a117351 Finset

noncomputable def outsideEvens (A : ℕ → ℕ → ℕ) (cutoff : ℕ) : Finset ℕ := by
  classical
  exact (range (cutoff+1)).filter fun v => v%2=0 ∧ ∀ i, A i 0 ≠ v

theorem mem_outsideEvens {A : ℕ → ℕ → ℕ} {v cutoff : ℕ} :
    v ∈ outsideEvens A cutoff ↔ v≤cutoff ∧ v%2=0 ∧ ∀ i, A i 0 ≠ v := by
  classical
  simp [outsideEvens]

theorem spent_third_entry {A : ℕ → ℕ → ℕ} (g : Greedy A) {r v cutoff : ℕ}
    (hv : 2<v) (hcut : v≤cutoff) (hev : v%2=0) (hsmall : v < A r 2)
    (hp : (A r 0 + A r 1 + v).Prime) (hfirst : ∀ i ≤ r+2, A i 0 < v) :
    v ∈ outsideEvens A cutoff := by
  have hspent : usedBefore A r 2 v := by
    by_contra hnew
    have hel : Eligible A r 2 v := by
      refine ⟨by omega, fun i j h he => hnew ⟨i,j,h,he⟩, fun _ => ?_,fun _ => ?_⟩
      · simpa [sum_range_succ] using hp
      · let t := ∑ i ∈ range r, A i 2
        have hpar : Even t := by
          apply Finset.even_sum
          intro i _
          exact Nat.even_iff.mpr (tail_even g i (by decide))
        change 2 ≤ t+v ∧ ¬(t+v).Prime
        refine ⟨by omega, fun h => ?_⟩
        have ht := Nat.even_iff.mp hpar
        rcases h.eq_two_or_odd with h|h <;> omega
    exact hsmall.not_ge ((g r 2).2 hel)
  obtain ⟨i,j,hij,heq⟩ := hspent
  apply mem_outsideEvens.mpr
  refine ⟨hcut,hev,fun k hk => ?_⟩
  have he := greedy_injective g (a₁:=(i,j)) (a₂:=(k,0)) (heq.trans hk.symm)
  have hi : i = k := congrArg Prod.fst he
  subst k
  exact (hfirst i (before_third_row_bound hij)).ne hk

theorem few_small_third_entries {A : ℕ → ℕ → ℕ} (g : Greedy A)
    (rows : Finset ℕ) (cutoff : ℕ) :
    (rows.filter fun r => A r 2 ≤ cutoff).card ≤ (outsideEvens A cutoff).card := by
  classical
  let small := rows.filter fun r => A r 2 ≤ cutoff
  have hinj : Function.Injective (fun r => A r 2) := by
    intro r s h
    exact congrArg Prod.fst (greedy_injective g (a₁:=(r,2)) (a₂:=(s,2)) h)
  have hsub : small.image (fun r => A r 2) ⊆ outsideEvens A cutoff := by
    intro v hv
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hv
    refine mem_outsideEvens.mpr ⟨(mem_filter.mp hr).2,tail_even g r (by decide),fun k hk => ?_⟩
    have he := greedy_injective g (a₁:=(k,0)) (a₂:=(r,2)) hk
    have hc : (0:ℕ)=2 := congrArg Prod.snd he
    omega
  calc
    small.card = (small.image (fun r => A r 2)).card := (card_image_of_injective _ hinj).symm
    _ ≤ _ := card_le_card hsub


end GreedyPrimeArray

namespace GreedyPrimeArray

open Filter Topology

noncomputable def primeScale (n : ℕ) : ℝ := n / Real.log n

theorem primeScale_pos {n : ℕ} (hn : 2≤n) : 0 < primeScale n := by
  unfold primeScale
  exact div_pos (by positivity) (Real.log_pos (by exact_mod_cast (show 1<n by omega)))

/-- The same normalization works throughout any fixed proportional interval. -/
theorem primeScale_compare {n m k : ℕ} (hn : 2 ≤ n) (hl : n ≤ m) (hu : m ≤ k*n) :
    primeScale m ≤ k*primeScale n := by
  have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hlogs : Real.log (n:ℝ) ≤ Real.log (m:ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hl)
  have hm : (m:ℝ) ≤ (k:ℝ)*n := by exact_mod_cast hu
  unfold primeScale
  calc
    (m:ℝ) / Real.log m ≤ (m:ℝ) / Real.log n :=
      div_le_div_of_nonneg_left (by positivity) hln hlogs
    _ ≤ ((k:ℝ)*n) / Real.log n := div_le_div_of_nonneg_right hm hln.le
    _ = _ := by ring

/-- On any fixed integer multiple of a growing block width, a constant
multiple of the prime-counting scale eventually fits inside one block. -/
theorem primeScale_lt_block (C : ℝ) {q : ℕ} (hq : 0<q) :
    ∀ᶠ t : ℕ in atTop, C*primeScale (q*t) < t := by
  have ht : Tendsto (fun t : ℕ => Real.log (t:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_gt_atTop (max 0 (C*(q:ℝ))),
    eventually_ge_atTop (2:ℕ)] with t hbig ht2
  have htt : (0:ℝ)<t := by positivity
  have hmul : t ≤ q*t := by nlinarith [Nat.mul_le_mul_right t hq]
  have hlog := Real.log_le_log htt (show (t:ℝ)≤(q*t:ℕ) by exact_mod_cast hmul)
  have hden : 0 < Real.log ((q*t:ℕ):ℝ) := by linarith [le_max_left 0 (C*(q:ℝ))]
  have hc : C*(q:ℝ) < Real.log ((q*t:ℕ):ℝ) := by linarith [le_max_right 0 (C*(q:ℝ))]
  unfold primeScale
  rw [← mul_div_assoc,div_lt_iff₀ hden,Nat.cast_mul]
  rw [Nat.cast_mul] at hc
  nlinarith [mul_lt_mul_of_pos_right hc htt]


end GreedyPrimeArray

namespace GreedyPrimeArray

open Finset Filter

/-- The uniform short-interval form of the one-prime sieve. -/
def IntervalSieveBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ w : ℕ in atTop, ∀ a,
    ((primeWindow a w).card : ℝ) ≤ C*primeScale w

theorem first_front_count {A : ℕ → ℕ → ℕ} (g : Greedy A) {r : ℕ} (hr : 2 ≤ r) :
    A r 0/2 ≤ r + (primeWindow (firstSum A r) (A r 0)).card := by
  have h := card_le_card_sdiff_add_card (s:=range (A r 0/2)) (t:=prefixImage (oddRank A) r)
  have hw := rank_holes_prime_bound g hr
  have hsize : (prefixImage (oddRank A) r).card = r := by simp [prefixImage,card_image_of_injective _ (rank_injective g)]
  rw [card_range,hsize] at h
  omega

theorem first_front_lower {A : ℕ → ℕ → ℕ} (g : Greedy A) (R : ℕ) (hR : 3 ≤ R)
    (heven : ∀ r ≥ R, firstSum A r%2=0) :
    ∀ r ≥ R, 2*(r-R) ≤ A r 0 := by
  have hp {i : ℕ} (hi : R ≤ i) : A i 0%2=0 :=
    even_entry_of_even_sums (heven i hi) (heven (i+1) (by omega))
  have h : ∀ t, 2*t ≤ A (R+t) 0 := by
    intro t
    induction t with
    | zero => omega
    | succ t ih =>
      have hlt := first_col_lt_future g (r:=R+t) (s:=R+t+1) (by omega) (by omega)
        (heven (R+t) (by omega)) (hp (i:=R+t+1) (by omega))
      have hprev := hp (i:=R+t) (by omega)
      have hnext := hp (i:=R+t+1) (by omega)
      have he : R+(t+1) = R+t+1 := by omega
      rw [he]
      omega
  intro r hr
  simpa [Nat.add_sub_of_le hr] using h (r-R)

/-- The estimate at the actual frontier, made uniform on row indices.
The crude linear upper bound is derived from the sieve itself. -/
theorem first_front_estimate {A : ℕ → ℕ → ℕ} (g : Greedy A)
    (sieve : IntervalSieveBound) (R : ℕ) (hR : 3 ≤ R)
    (heven : ∀ r ≥ R, firstSum A r%2=0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop,
      r ≤ A r 0 ∧ A r 0 ≤ 4*r ∧
        ((primeWindow (firstSum A r) (A r 0)).card : ℝ) ≤ C*primeScale r := by
  obtain ⟨C,hC,hbound⟩ := sieve
  have hlow := first_front_lower g R hR heven
  have hge : ∀ᶠ r : ℕ in atTop, r ≤ A r 0 := by
    filter_upwards [eventually_ge_atTop (2*R)] with r hr
    have := hlow r (by omega)
    omega
  have ht : Tendsto (fun r => A r 0) atTop atTop := tendsto_atTop_mono' _ hge tendsto_id
  have hlog : Tendsto (fun r => Real.log (A r 0:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ht)
  refine ⟨4*C, by positivity, ?_⟩
  filter_upwards [hge,ht.eventually hbound,hlog.eventually_gt_atTop (8*C),
    eventually_ge_atTop (3:ℕ)] with r hr hwin hlogs hr3
  have hcount := first_front_count g (r:=r) (by omega)
  have he1 : A r 0 ≤ 2*(r+(primeWindow (firstSum A r) (A r 0)).card)+1 := by omega
  have hw := hwin (firstSum A r)
  have hlogpos : 0 < Real.log (A r 0:ℝ) := by linarith
  have hf : C*primeScale (A r 0) ≤ (A r 0:ℝ)/8 := by
    unfold primeScale
    rw [← mul_div_assoc,div_le_iff₀ hlogpos]
    nlinarith [mul_nonneg (show 0 ≤ (A r 0:ℝ) by positivity) (sub_nonneg.mpr hlogs.le)]
  have he2 : A r 0 ≤ 4*r := by
    have hl : (A r 0:ℝ) ≤ 2*((r:ℝ)+(primeWindow (firstSum A r) (A r 0)).card)+1 := by exact_mod_cast he1
    have : (A r 0:ℝ) ≤ 4*(r:ℝ) := by
      have h3 : (3:ℝ) ≤ r := by exact_mod_cast hr3
      linarith
    exact_mod_cast this
  refine ⟨hr,he2,hw.trans ?_⟩
  have hs := primeScale_compare (k:=4) (by omega : 2 ≤ r) hr he2
  norm_num at hs
  calc C*primeScale (A r 0) ≤ C*(4*primeScale r) := mul_le_mul_of_nonneg_left hs hC.le
       _ = _ := by ring


end GreedyPrimeArray

namespace GreedyPrimeArray

open Finset

/-- A finite defect inequality for any cutoff. Counting even ranks instead
of values reduces the available positions to a single interval. -/
theorem outside_budget {A : ℕ → ℕ → ℕ} (g : Greedy A) (R cut : ℕ) (hR : 3 ≤ R)
    (hev : ∀ r ≥ R, firstSum A r%2=0) (ht : R ≤ cut/2+1) :
    (outsideEvens A cut).card ≤ R+1+
      (primeWindow (firstSum A (cut/2+1)) (A (cut/2+1) 0)).card := by
  classical
  let t := cut/2+1
  let w := (primeWindow (firstSum A t) (A t 0)).card
  let e := fun i => A i 0/2
  let rows := Ico R t
  have hp {r : ℕ} (hr : R ≤ r) : A r 0%2=0 :=
    even_entry_of_even_sums (hev r hr) (hev (r+1) (by omega))
  have hcap : e t ≤ t+w := first_front_count g (r:=t) (by omega)
  have hinj : Set.InjOn e rows := by
    intro i hi j hj he
    have hpi := hp (mem_Ico.mp hi).1
    have hpj := hp (mem_Ico.mp hj).1
    have hval : A i 0=A j 0 := by dsimp [e] at he; omega
    exact congrArg Prod.fst (greedy_injective g (a₁:=(i,0)) (a₂:=(j,0)) hval)
  have hmax : ∀ i ∈ rows, e i < t+w+1 := by
    intro i hi
    obtain ⟨hir,hit⟩ := mem_Ico.mp hi
    have hlt := first_col_lt_future g (r:=i) (s:=t) (by omega) hit (hev i hir) (hp ht)
    dsimp [e] at *
    omega
  have hmiss := outside_first_column e R t (t+w+1) (R+1+w) hinj hmax (by omega) (by omega)
  let bad := outsideEvens A cut
  have hrank : Set.InjOn (fun v : ℕ => v/2) bad := by
    intro v hv y hy h
    change v/2 = y/2 at h
    have h₁ := (mem_outsideEvens.mp hv).2.1
    have h₂ := (mem_outsideEvens.mp hy).2.1
    omega
  have hsub : bad.image (fun v => v/2) ⊆ range t \ rows.image e := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨hc,hpar,hoff⟩ := mem_outsideEvens.mp hv
    refine mem_sdiff.mpr ⟨mem_range.mpr (by dsimp [t]; omega),?_⟩
    rintro h
    obtain ⟨i,hi,he⟩ := mem_image.mp h
    have hi' := hp (mem_Ico.mp hi).1
    apply hoff i
    dsimp [e] at he
    omega
  exact ((card_image_of_injOn hrank).symm.trans_le (card_le_card hsub)).trans hmiss

theorem holes_at_row {A : ℕ → ℕ → ℕ} (g : Greedy A) (R r : ℕ) (hR : 3 ≤ R) (hr : R ≤ r)
    (hev : ∀ i ≥ R, firstSum A i%2=0) :
    (range r \ prefixImage (oddRank A) r).card ≤ 
      (primeWindow (firstSum A r) (A r 0)).card + R := by
  have h₁ := holes_below_index (prefixImage (oddRank A) r) (A r 0/2) r
  have h₂ := rank_holes_prime_bound g (r:=r) (by omega)
  have h₃ := first_front_lower g R hR hev r hr
  omega


end GreedyPrimeArray

namespace GreedyPrimeArray

open Finset Filter

/-- Counts and deviations at the scale used to select blocks of rows. -/
structure RowBounds (A : ℕ → ℕ → ℕ) (N : ℕ) (d : ℝ) : Prop where
  outside : ((outsideEvens A (1000*N)).card : ℝ) ≤ d
  holes : ∀ r, N ≤ r → r ≤ 2*N+2 →
    ((range r \ prefixImage (oddRank A) r).card : ℝ) ≤ d
  firstBelow : ∀ r, N ≤ r → r ≤ 2*N+2 → (A r 0:ℝ) ≤ 2*r+d
  firstAbove : ∀ r, N ≤ r → r ≤ 2*N+2 → (2:ℝ)*r ≤ A r 0+d

private theorem one_le_scale {n : ℕ} (hn : 2 ≤ n) : 1 ≤ primeScale n := by
  unfold primeScale
  rw [le_div_iff₀ (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))]
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < n by positivity)]

theorem eventual_row_bounds {A : ℕ → ℕ → ℕ} (g : Greedy A) (sieve : IntervalSieveBound)
    {R : ℕ} (hR : 3 ≤ R) (heven : ∀ r ≥ R, firstSum A r%2=0) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, RowBounds A N (B*primeScale N) := by
  obtain ⟨C,hC,hf⟩ := first_front_estimate g sieve R hR heven
  obtain ⟨T,hT⟩ := eventually_atTop.mp hf
  let B : ℝ := 1010*C+2*R+4
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max R T)] with N hN
  have hRN : R ≤ N := by omega
  have hTN : T ≤ N := by omega
  have hn : 2 ≤ N := by omega
  have hu := one_le_scale hn
  have hb {r : ℕ} (hl : N ≤ r) (hr : r ≤ 501*N) :
      ((primeWindow (firstSum A r) (A r 0)).card : ℝ) ≤ (501*C)*primeScale N := by
    have hw := (hT r (by omega)).2.2
    have hs := primeScale_compare (k:=501) hn hl hr
    norm_num at hs
    calc
      _ ≤ C*primeScale r := hw
      _ ≤ C*(501*primeScale N) := mul_le_mul_of_nonneg_left hs hC.le
      _ = _ := by ring
  have hX : (0:ℝ) ≤ primeScale N := by linarith
  have hRX : (R:ℝ) ≤ R*primeScale N := le_mul_of_one_le_right (by positivity) hu
  have hCX : 0 ≤ C*primeScale N := mul_nonneg hC.le hX
  constructor
  · let t := (1000*N)/2+1
    have hl : N ≤ t := by dsimp [t]; omega
    have hr : t ≤ 501*N := by dsimp [t]; omega
    have h := outside_budget g R (1000*N) hR heven (hRN.trans hl)
    have h' : ((outsideEvens A (1000*N)).card:ℝ) ≤ R+1+
        ((primeWindow (firstSum A t) (A t 0)).card:ℝ) := by exact_mod_cast h
    dsimp [B]
    nlinarith [hb hl hr]
  · intro r hl hr
    have h := holes_at_row g R r hR (hRN.trans hl) heven
    have h' : ((range r \ prefixImage (oddRank A) r).card:ℝ) ≤ 
        ((primeWindow (firstSum A r) (A r 0)).card:ℝ)+R := by exact_mod_cast h
    dsimp [B]
    nlinarith [hb hl (by omega : r ≤ 501*N)]
  · intro r hl hr
    have h := first_front_count g (r:=r) (by omega)
    have hn' : A r 0 ≤ 2*(r+(primeWindow (firstSum A r) (A r 0)).card)+1 := by omega
    have h' : (A r 0:ℝ) ≤ 2*((r:ℝ)+(primeWindow (firstSum A r) (A r 0)).card)+1 := by
      exact_mod_cast hn'
    dsimp [B]
    nlinarith [hb hl (by omega : r ≤ 501*N)]
  · intro r hl _
    have h := first_front_lower g R hR heven r (hRN.trans hl)
    have hn' : 2*r ≤ A r 0+2*R := by omega
    have h' : (2:ℝ)*r ≤ A r 0+2*R := by exact_mod_cast hn'
    dsimp [B]
    nlinarith


end GreedyPrimeArray

namespace GreedyPrimeArray

open Finset

/-- Candidate differences for the third cell of a row with prime sum P. -/
def primeTranslates (N P : ℕ) :=
  (Icc (5*N) (1000*N)).filter fun v => v%2=0 ∧ (P+v).Prime

structure PrimeCenters (A : ℕ → ℕ → ℕ) (N K : ℕ) where
  center : Fin K → ℕ
  sorted : StrictMono center
  odd : ∀ i, center i%2=1
  bound : ∀ i, center i ≤ 9*N
  charged : ∀ i, primeTranslates N (center i) ⊆ outsideEvens A (1000*N)

theorem select_prime_centers {A : ℕ → ℕ → ℕ} (g : Greedy A) {N K w : ℕ}
    (hN : 3*K*w=N) (hw : 0 < w) (hK : 0 < K) {d : ℝ} (bounds : RowBounds A N d)
    (hwidth : 3*d < w) (hev : ∀ i ≥ N, A i 0%2=0)
    (earlier : ∀ i ≤ 2*N+2, A i 0 < 5*N) : Nonempty (PrimeCenters A N K) := by
  classical
  let f := oddRank A
  let ex := (Ico N (2*N)).filter fun r => A r 2 ≤ 1000*N
  let a := fun i : Fin K => N+3*i.val*w
  have hrange (i : Fin K) : N ≤ a i ∧ a i+w ≤ 2*N := by
    have h := Nat.mul_le_mul_right w (Nat.mul_le_mul_left 3 (show i.val+1 ≤ K from i.isLt))
    dsimp [a]
    constructor <;> nlinarith
  have hex : (ex.card:ℝ) ≤ d := by
    exact (by exact_mod_cast few_small_third_entries g (Ico N (2*N)) (1000*N) :
      (ex.card:ℝ) ≤ (outsideEvens A (1000*N)).card).trans bounds.outside
  have pick (i : Fin K) : ∃ r ∈ Ico (a i) (a i+w), f r ∈ Ico (a i) (a i+w) ∧ r ∉ ex := by
    apply exists_good_row f (rank_injective g)
    have ho := bounds.holes (a i) (hrange i).1 (by have := (hrange i).2; omega)
    have hz := bounds.holes (a i+w) (by have := (hrange i).1; omega) (by have := (hrange i).2; omega)
    rw [prefix_excess_eq_holes f (rank_injective g)]
    have h : ((range (a i) \ prefixImage f (a i)).card:ℝ) +
        ((range (a i+w) \ prefixImage f (a i+w)).card:ℝ)+ex.card < w := by
      change ((range (a i) \ prefixImage f (a i)).card:ℝ) ≤ d at ho
      change ((range (a i+w) \ prefixImage f (a i+w)).card:ℝ) ≤ d at hz
      linarith
    rw [Nat.add_sub_cancel_left]
    exact_mod_cast h
  choose rows hrow hgood using pick
  have hlocal (i : Fin K) : N ≤ rows i ∧ rows i < 2*N := by
    have h := mem_Ico.mp (hrow i)
    have hb := hrange i
    omega
  have hodd (i : Fin K) : 2*f (rows i)+1 = A (rows i) 1 := by
    have he := hev (rows i) (hlocal i).1
    simpa [f,oddColumn,he] using rank_value g (rows i)
  have hthird (i : Fin K) : 1000*N < A (rows i) 2 := by
    by_contra! h
    exact (hgood i).2 (mem_filter.mpr ⟨mem_Ico.mpr (hlocal i),h⟩)
  have happ (i : Fin K) :
      2*rows i ≤ A (rows i) 0+w ∧ A (rows i) 0 ≤ 2*rows i+w := by
    have h := hlocal i
    have hlo := bounds.firstAbove (rows i) h.1 (by omega)
    have hhi := bounds.firstBelow (rows i) h.1 (by omega)
    have hd : 0 ≤ d := (Nat.cast_nonneg _).trans bounds.outside
    have ha : (2:ℝ)*rows i ≤ A (rows i) 0+w := by linarith
    have hb : (A (rows i) 0:ℝ) ≤ 2*rows i+w := by linarith
    exact ⟨by exact_mod_cast ha,by exact_mod_cast hb⟩
  let P := fun i => A (rows i) 0 + 2*f (rows i)+1
  have hP (i : Fin K) : P i = A (rows i) 0+A (rows i) 1 := by
    dsimp [P]; rw [Nat.add_assoc,hodd]
  refine ⟨⟨P,separated_centers hw f (fun r => A r 0) rows hrow (fun i => (hgood i).1) happ,
    fun i => by rw [hP]; exact (first_two g _).2, ?_,?_⟩⟩
  · intro i
    have hf := (mem_Ico.mp (hgood i).1).2
    have hs := (hrange i).2
    have hfirst := earlier (rows i) (by have := (hlocal i).2; omega)
    dsimp [P]
    omega
  · intro i v hv
    rcases mem_filter.mp hv with ⟨hv,he,hp⟩
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hv
    have hNpos : 0 < N := by rw [← hN]; positivity
    apply spent_third_entry g (r:=rows i) (by omega) hhi he (by have := hthird i; omega)
    · rwa [← hP]
    · intro j hj
      exact (earlier j (by have := (hlocal i).2; omega)).trans_le hlo


end GreedyPrimeArray

/-!
# A second-order union bound for translated prime sets

This file isolates the finite combinatorial endgame used for A117351.  A list
`sets` represents the candidate sets attached to a fixed list of distinct
centers.  `pairCost sets` is the sum of all pairwise intersection
cardinalities, with each unordered pair counted once.
-/

namespace GreedyPrimeArray.TranslateUnion

open scoped BigOperators
open Filter

variable {α : Type*} [DecidableEq α]

def unionAll : List (Finset α) → Finset α
  | [] => ∅
  | s :: sets => s ∪ unionAll sets

def cardSum (sets : List (Finset α)) : ℕ :=
  (sets.map Finset.card).sum

def pairCost : List (Finset α) → ℕ
  | [] => 0
  | s :: sets =>
      (sets.map fun t => (s ∩ t).card).sum + pairCost sets

@[simp] lemma unionAll_nil : unionAll ([] : List (Finset α)) = ∅ := rfl

@[simp] lemma unionAll_cons (s : Finset α) (sets : List (Finset α)) :
    unionAll (s :: sets) = s ∪ unionAll sets := rfl

omit [DecidableEq α] in
@[simp] lemma cardSum_nil : cardSum ([] : List (Finset α)) = 0 := rfl

omit [DecidableEq α] in
@[simp] lemma cardSum_cons (s : Finset α) (sets : List (Finset α)) :
    cardSum (s :: sets) = s.card + cardSum sets := by
  simp [cardSum]

@[simp] lemma pairCost_nil : pairCost ([] : List (Finset α)) = 0 := rfl

@[simp] lemma pairCost_cons (s : Finset α) (sets : List (Finset α)) :
    pairCost (s :: sets) =
      (sets.map fun t => (s ∩ t).card).sum + pairCost sets := rfl

lemma unionAll_subset {sets : List (Finset α)} {B : Finset α}
    (h : ∀ s ∈ sets, s ⊆ B) : unionAll sets ⊆ B := by
  induction sets with
  | nil => simp
  | cons s sets ih =>
      simp only [unionAll_cons, Finset.union_subset_iff]
      exact ⟨h s (by simp), ih (fun t ht => h t (by simp [ht]))⟩

lemma card_unionAll_le_cardSum (sets : List (Finset α)) :
    (unionAll sets).card ≤ cardSum sets := by
  induction sets with
  | nil => simp
  | cons s sets ih =>
      rw [unionAll_cons, cardSum_cons]
      exact (Finset.card_union_le s (unionAll sets)).trans
        (Nat.add_le_add_left ih s.card)

lemma inter_unionAll_subset (s : Finset α) (sets : List (Finset α)) :
    s ∩ unionAll sets ⊆ unionAll (sets.map fun t => s ∩ t) := by
  induction sets with
  | nil => simp
  | cons t sets ih =>
      simp only [unionAll_cons, List.map_cons]
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxs, hxu⟩
      rcases Finset.mem_union.mp hxu with hxt | hxrest
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxs, hxt⟩)
      · exact Finset.mem_union_right _ (ih (Finset.mem_inter.mpr ⟨hxs, hxrest⟩))

lemma card_inter_unionAll_le_pairHead (s : Finset α)
    (sets : List (Finset α)) :
    (s ∩ unionAll sets).card ≤
      (sets.map fun t => (s ∩ t).card).sum := by
  exact (Finset.card_le_card (inter_unionAll_subset s sets)).trans
    (by
      have h := card_unionAll_le_cardSum (sets.map fun t => s ∩ t)
      calc
        (unionAll (sets.map fun t => s ∩ t)).card
            ≤ cardSum (sets.map fun t => s ∩ t) := h
        _ = (sets.map fun t => (s ∩ t).card).sum := by
          simp [cardSum, Function.comp_def])

/-- Second-order Bonferroni bound, in the orientation used by the
translation argument. -/
theorem cardSum_le_union_add_pairCost (sets : List (Finset α)) :
    cardSum sets ≤ (unionAll sets).card + pairCost sets := by
  induction sets with
  | nil => simp
  | cons s sets ih =>
      rw [cardSum_cons, unionAll_cons, pairCost_cons]
      have hu := Finset.card_union_add_card_inter s (unionAll sets)
      have hi := card_inter_unionAll_le_pairHead s sets
      omega

/-- If every candidate set is contained in the exceptional set `bad`, the
sum of the single-set sizes is at most `bad.card` plus the pairwise-overlap
cost. -/
theorem cardSum_le_bad_add_pairCost (sets : List (Finset α)) (bad : Finset α)
    (hsub : ∀ s ∈ sets, s ⊆ bad) :
    cardSum sets ≤ bad.card + pairCost sets := by
  have hu : (unionAll sets).card ≤ bad.card :=
    Finset.card_le_card (unionAll_subset hsub)
  exact (cardSum_le_union_add_pairCost sets).trans
    (Nat.add_le_add_right hu (pairCost sets))

omit [DecidableEq α] in
lemma cardSum_lower_of_forall (sets : List (Finset α)) (single : ℕ)
    (h : ∀ s ∈ sets, single ≤ s.card) :
    sets.length * single ≤ cardSum sets := by
  induction sets with
  | nil => simp
  | cons s sets ih =>
      have hs := h s (by simp)
      have ht := ih (fun t ht => h t (by simp [ht]))
      rw [List.length_cons, cardSum_cons]
      rw [Nat.add_mul]
      omega

lemma sum_inter_le_length_mul (s : Finset α) (sets : List (Finset α))
    (pair : ℕ) (h : ∀ t ∈ sets, (s ∩ t).card ≤ pair) :
    (sets.map fun t => (s ∩ t).card).sum ≤ sets.length * pair := by
  induction sets with
  | nil => simp
  | cons t sets ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have ht := h t (by simp)
      have hs := ih (fun u hu => h u (by simp [hu]))
      rw [Nat.add_mul]
      omega

lemma pairCost_le_sq_mul (sets : List (Finset α)) (pair : ℕ)
    (h : sets.Pairwise fun s t => (s ∩ t).card ≤ pair) :
    pairCost sets ≤ sets.length ^ 2 * pair := by
  induction sets with
  | nil => simp
  | cons s sets ih =>
      simp only [List.pairwise_cons] at h
      rw [pairCost_cons, List.length_cons]
      have hhead := sum_inter_le_length_mul s sets pair
        h.1
      have htail := ih h.2
      calc
        (sets.map fun t => (s ∩ t).card).sum + pairCost sets
            ≤ sets.length * pair + sets.length ^ 2 * pair :=
          Nat.add_le_add hhead htail
        _ ≤ (sets.length + 1) ^ 2 * pair := by nlinarith
        _ = (sets.length + 1) ^ 2 * pair := rfl

omit [DecidableEq α] in
lemma cardSum_cast_lower (sets : List (Finset α)) (a : ℝ)
    (h : ∀ s ∈ sets, a ≤ (s.card : ℝ)) :
    (sets.length : ℝ) * a ≤ (cardSum sets : ℝ) := by
  induction sets with
  | nil => simp
  | cons s sets ih =>
      have hs := h s (by simp)
      have ht := ih (fun t ht => h t (by simp [ht]))
      rw [cardSum_cons, List.length_cons]
      push_cast at ht ⊢
      linarith

lemma sum_inter_cast_le_length_mul (s : Finset α)
    (sets : List (Finset α)) (a : ℝ)
    (h : ∀ t ∈ sets, ((s ∩ t).card : ℝ) ≤ a) :
    ((sets.map fun t => (s ∩ t).card).sum : ℝ) ≤ sets.length * a := by
  induction sets with
  | nil => simp
  | cons t sets ih =>
      have ht := h t (by simp)
      have hs := ih (fun u hu => h u (by simp [hu]))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      push_cast at hs ⊢
      linarith

lemma pairCost_cast_le_sq_mul (sets : List (Finset α)) (a : ℝ)
    (ha : 0 ≤ a)
    (h : sets.Pairwise fun s t => ((s ∩ t).card : ℝ) ≤ a) :
    (pairCost sets : ℝ) ≤ (sets.length : ℝ) ^ 2 * a := by
  induction sets with
  | nil => simp
  | cons s sets ih =>
      simp only [List.pairwise_cons] at h
      have hhead := sum_inter_cast_le_length_mul s sets a
        h.1
      have htail := ih h.2
      rw [pairCost_cons, List.length_cons]
      push_cast at hhead htail ⊢
      nlinarith [sq_nonneg (sets.length : ℝ),
        mul_nonneg (sq_nonneg (sets.length : ℝ)) ha]

/-- Fully numerical fixed-family contradiction.  The square is a harmless
upper bound for the number of unordered pairs and keeps the interface simple. -/
theorem no_family_of_card_bounds (sets : List (Finset α)) (bad : Finset α)
    (single pair : ℕ)
    (hsub : ∀ s ∈ sets, s ⊆ bad)
    (hsingle : ∀ s ∈ sets, single ≤ s.card)
    (hpair : sets.Pairwise fun s t => (s ∩ t).card ≤ pair)
    (hgap : bad.card + sets.length ^ 2 * pair < sets.length * single) : False := by
  have hlower := cardSum_lower_of_forall sets single hsingle
  have hupper₁ := cardSum_le_bad_add_pairCost sets bad hsub
  have hupper₂ := pairCost_le_sq_mul sets pair hpair
  omega

/-- Real-scaled wrapper matching asymptotic estimates.  Upstream arguments
choose a fixed `K`, then a sufficiently large scale so that `eps` is small. -/
theorem no_family_of_scaled_bounds (sets : List (Finset α)) (bad : Finset α)
    (c C eps scale : ℝ) (hscale : 0 < scale)
    (heps : 0 ≤ eps)
    (hsub : ∀ s ∈ sets, s ⊆ bad)
    (hsingle : ∀ s ∈ sets, c * scale ≤ (s.card : ℝ))
    (hbad : (bad.card : ℝ) ≤ C * scale)
    (hpair : sets.Pairwise fun s t =>
      ((s ∩ t).card : ℝ) ≤ eps * scale)
    (hgap : C + (sets.length : ℝ) ^ 2 * eps < sets.length * c) : False := by
  have hcomb := cardSum_le_bad_add_pairCost sets bad hsub
  have hsingleSum := cardSum_cast_lower sets (c * scale) hsingle
  have hpairSum := pairCost_cast_le_sq_mul sets (eps * scale)
    (mul_nonneg heps hscale.le) hpair
  have hcombReal : (cardSum sets : ℝ) ≤ bad.card + pairCost sets := by
    exact_mod_cast hcomb
  have hlen : (0 : ℝ) ≤ sets.length := by positivity
  nlinarith [mul_pos hscale (sub_pos.mpr hgap)]

/-- Eventual fixed-`K` wrapper.  In the analytic application, `C` is the
exceptional-set `O` constant, `c` is the single-set lower-bound constant, and
`eps` is chosen from the pairwise `o` estimate after fixing `K`. -/
theorem no_eventual_fixed_family
    (K : ℕ) (c C eps : ℝ)
    (sets : ℕ → List (Finset α)) (bad : ℕ → Finset α) (scale : ℕ → ℝ)
    (heps : 0 ≤ eps)
    (hgap : C + (K : ℝ) ^ 2 * eps < K * c)
    (hlen : ∀ᶠ n in atTop, (sets n).length = K)
    (hscale : ∀ᶠ n in atTop, 0 < scale n)
    (hsub : ∀ᶠ n in atTop, ∀ s ∈ sets n, s ⊆ bad n)
    (hsingle : ∀ᶠ n in atTop, ∀ s ∈ sets n,
      c * scale n ≤ (s.card : ℝ))
    (hbad : ∀ᶠ n in atTop, ((bad n).card : ℝ) ≤ C * scale n)
    (hpair : ∀ᶠ n in atTop, (sets n).Pairwise fun s t =>
      ((s ∩ t).card : ℝ) ≤ eps * scale n) : False := by
  have hfalse : ∀ᶠ _n : ℕ in atTop, False := by
    filter_upwards [hlen, hscale, hsub, hsingle, hbad, hpair] with
      n hnlen hnscale hnsub hnsingle hnbad hnpair
    apply no_family_of_scaled_bounds (sets n) (bad n) c C eps (scale n)
      hnscale heps hnsub hnsingle hnbad hnpair
    simpa [hnlen] using hgap
  rw [eventually_atTop] at hfalse
  obtain ⟨n, hn⟩ := hfalse
  exact hn n le_rfl

end GreedyPrimeArray.TranslateUnion

namespace GreedyPrimeArray

open Finset Filter

def LowerTranslateBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ P, P%2=1 → P ≤ 9*N →
    c*primeScale N ≤ ((primeTranslates N P).card:ℝ)

def PairTranslateBound : Prop :=
  ∀ eps : ℝ, 0 < eps → ∀ᶠ N : ℕ in atTop, ∀ P Q, P%2=1 → Q%2=1 →
    P < Q → Q ≤ 9*N → (((primeTranslates N P) ∩ (primeTranslates N Q)).card:ℝ) ≤ eps*primeScale N

theorem no_eventual_even {A : ℕ → ℕ → ℕ} (g : Greedy A) (sieve : IntervalSieveBound)
    (low : LowerTranslateBound) (pairs : PairTranslateBound) (start : ℕ) :
    ¬∀ r ≥ start, firstSum A r%2=0 := by
  classical
  intro tail
  let R := max start 3
  have hR : 3 ≤ R := le_max_right _ _
  have hev : ∀ r ≥ R, firstSum A r%2=0 := fun r hr => tail r ((le_max_left _ _).trans hr)
  obtain ⟨B,hB,hbounds⟩ := eventual_row_bounds g sieve hR hev
  obtain ⟨c,hc,hlow⟩ := low
  obtain ⟨K,hK⟩ := exists_nat_gt ((B+2)/c)
  have hgap : B+2 < (K:ℝ)*c := (div_lt_iff₀ hc).mp hK
  have hKposR : (0:ℝ) < K := by by_contra! h; nlinarith [mul_nonpos_of_nonpos_of_nonneg h hc.le]
  have hKpos : 0 < K := by exact_mod_cast hKposR
  let eps : ℝ := 1/(K:ℝ)^2
  have heps : 0 < eps := by dsimp [eps]; positivity
  have heq : (K:ℝ)^2*eps=1 := by dsimp [eps]; field_simp
  let q := 3*K
  have hq : 0 < q := by dsimp [q]; positivity
  have ht : Tendsto (fun w : ℕ => q*w) atTop atTop :=
    tendsto_atTop_mono' _ (Eventually.of_forall fun w => by
      change w ≤ q*w
      nlinarith [Nat.mul_le_mul_right w hq]) tendsto_id
  let cap := (range R).sup fun i => A i 0
  have hfalse : ∀ᶠ w : ℕ in atTop, False := by
    filter_upwards [ht.eventually hbounds,ht.eventually hlow,ht.eventually (pairs eps heps),
      ht.eventually_ge_atTop (max (max R 10) (cap+1)),primeScale_lt_block (3*B) hq,
      eventually_ge_atTop (1:ℕ)] with w hb hl hp hlarge hsmall hw
    let N := q*w
    change RowBounds A N (B*primeScale N) at hb
    have hnR : R ≤ N := by change _ ≤ N at hlarge; omega
    have hn10 : 10 ≤ N := by change _ ≤ N at hlarge; omega
    have hncap : cap < N := by change _ ≤ N at hlarge; omega
    have hwN : 3*w ≤ N := by dsimp [N,q]; nlinarith [Nat.mul_le_mul_right w hKpos]
    have hwidth : 3*(B*primeScale N) < w := by simpa [mul_assoc,N] using hsmall
    have hpar {r : ℕ} (hr : R ≤ r) : A r 0%2=0 :=
      even_entry_of_even_sums (hev r hr) (hev (r+1) (by omega))
    have hbound : A (2*N+2) 0 < 5*N := by
      have hbnd := hb.firstBelow (2*N+2) (by omega) le_rfl
      have hr : (3:ℝ)*w ≤ N := by exact_mod_cast hwN
      have hn : (10:ℝ) ≤ N := by exact_mod_cast hn10
      have ha : (A (2*N+2) 0:ℝ) < 5*N := by push_cast at hbnd; linarith
      exact_mod_cast ha
    have hearly : ∀ i ≤ 2*N+2, A i 0 < 5*N := by
      intro i hi
      by_cases hinit : i < R
      · have hx : A i 0 ≤ cap := le_sup (f:=fun j => A j 0) (mem_range.mpr hinit)
        omega
      · rcases hi.eq_or_lt with he|hlt
        · simpa [he] using hbound
        · exact (first_col_lt_future g (r:=i) (s:=2*N+2) (by omega) hlt
            (hev i (by omega)) (hpar (by omega))).trans hbound
    obtain ⟨family⟩ := select_prime_centers g (N:=N) (K:=K) (w:=w) rfl hw hKpos hb hwidth
      (fun i hi => hpar (hnR.trans hi)) hearly
    let sets := List.ofFn (fun i => primeTranslates N (family.center i))
    apply TranslateUnion.no_family_of_scaled_bounds sets (outsideEvens A (1000*N))
      c B eps (primeScale N) (primeScale_pos (by omega)) heps.le
    · intro s hs
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
      exact family.charged i
    · intro s hs
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
      exact hl _ (family.odd i) (family.bound i)
    · exact hb.outside
    · apply List.pairwise_ofFn.mpr
      intro i j hij
      exact hp _ _ (family.odd i) (family.odd j) (family.sorted hij) (family.bound j)
    · simpa [sets,heq] using (show B+1 < (K:ℝ)*c by linarith)
  exact hfalse.exists.elim (fun _ h => h)


end GreedyPrimeArray

namespace GreedyPrimeArray.Sieve

open Finset Filter
open scoped BigOperators Topology

/-- Product of all primes at most `z`, the finite sifting modulus. -/
def primeProduct (z : ℕ) : ℕ :=
  ∏ p ∈ (range (z + 1)).filter Nat.Prime, p

/-- Primes in an arbitrary interval of length `X`. -/
def intervalPrimes (a X : ℕ) : Finset ℕ :=
  (Ioc a (a + X)).filter Nat.Prime

/-- Integers in the same interval surviving sieving by primes at most `z`. -/
def intervalSurvivors (a X z : ℕ) : Finset ℕ :=
  (Ioc a (a + X)).filter fun m => Nat.Coprime (primeProduct z) m

/-- Prime pairs `p, p+h`, with the first prime at most `X`. -/
def primePairs (X h : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun p => p.Prime ∧ (p + h).Prime

/-- Integers surviving the two-residue-class sieve for the polynomial
`p * (p+h)`. -/
def pairSurvivors (X h z : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun p => Nat.Coprime (primeProduct z) (p * (p + h))

lemma prime_coprime_primeProduct {p z : ℕ} (hp : p.Prime) (hzp : z < p) :
    Nat.Coprime (primeProduct z) p := by
  rw [primeProduct, Nat.coprime_prod_left_iff]
  intro q hq
  simp only [mem_filter, mem_range] at hq
  rw [hq.2.coprime_iff_not_dvd]
  intro hdiv
  have heq := (Nat.prime_dvd_prime_iff_eq hq.2 hp).mp hdiv
  omega

lemma pair_coprime_primeProduct {p h z : ℕ} (hp : p.Prime) (hph : (p + h).Prime)
    (hzp : z < p) : Nat.Coprime (primeProduct z) (p * (p + h)) := by
  rw [primeProduct, Nat.coprime_prod_left_iff]
  intro q hq
  simp only [mem_filter, mem_range] at hq
  rw [hq.2.coprime_iff_not_dvd, Nat.Prime.dvd_mul hq.2]
  push Not
  constructor
  · intro hdiv
    have heq := (Nat.prime_dvd_prime_iff_eq hq.2 hp).mp hdiv
    omega
  · intro hdiv
    have heq := (Nat.prime_dvd_prime_iff_eq hq.2 hph).mp hdiv
    omega

/-- Exact finite reduction of an arbitrary prime interval to a sifted set,
with at most `z` small-prime exceptions. -/
theorem intervalPrimes_card_le (a X z : ℕ) :
    (intervalPrimes a X).card ≤ z + (intervalSurvivors a X z).card := by
  classical
  let small := (intervalPrimes a X).filter fun p => p ≤ z
  let large := (intervalPrimes a X).filter fun p => z < p
  have hsplit : intervalPrimes a X ⊆ small ∪ large := by
    intro p hp
    by_cases h : p ≤ z
    · exact mem_union_left _ (mem_filter.mpr ⟨hp, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp, by omega⟩)
  have hsmall : small.card ≤ z := by
    calc
      small.card ≤ (Icc 1 z).card := by
        apply card_le_card
        intro p hp
        simp only [small, mem_filter, intervalPrimes] at hp
        exact mem_Icc.mpr ⟨hp.1.2.one_lt.le, hp.2⟩
      _ ≤ z := by simp
  have hlarge : large ⊆ intervalSurvivors a X z := by
    intro p hp
    simp only [large, mem_filter, intervalPrimes] at hp
    exact mem_filter.mpr ⟨hp.1.1, prime_coprime_primeProduct hp.1.2 hp.2⟩
  calc
    (intervalPrimes a X).card ≤ (small ∪ large).card := card_le_card hsplit
    _ ≤ small.card + large.card := card_union_le _ _
    _ ≤ z + (intervalSurvivors a X z).card :=
      Nat.add_le_add hsmall (card_le_card hlarge)

/-- Exact finite reduction of prime pairs to the two-class sifted set,
again with at most `z` small-prime exceptions. -/
theorem primePairs_card_le (X h z : ℕ) :
    (primePairs X h).card ≤ z + (pairSurvivors X h z).card := by
  classical
  let small := (primePairs X h).filter fun p => p ≤ z
  let large := (primePairs X h).filter fun p => z < p
  have hsplit : primePairs X h ⊆ small ∪ large := by
    intro p hp
    by_cases hz : p ≤ z
    · exact mem_union_left _ (mem_filter.mpr ⟨hp, hz⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp, by omega⟩)
  have hsmall : small.card ≤ z := by
    calc
      small.card ≤ (Icc 1 z).card := by
        apply card_le_card
        intro p hp
        simp only [small, mem_filter, primePairs] at hp
        exact mem_Icc.mpr ⟨hp.1.2.1.one_lt.le, hp.2⟩
      _ ≤ z := by simp
  have hlarge : large ⊆ pairSurvivors X h z := by
    intro p hp
    simp only [large, mem_filter, primePairs] at hp
    exact mem_filter.mpr ⟨hp.1.1,
      pair_coprime_primeProduct hp.1.2.1 hp.1.2.2 hp.2⟩
  calc
    (primePairs X h).card ≤ (small ∪ large).card := card_le_card hsplit
    _ ≤ small.card + large.card := card_union_le _ _
    _ ≤ z + (pairSurvivors X h z).card :=
      Nat.add_le_add hsmall (card_le_card hlarge)

/-- Lean-native uniform interval-bound interface required by the array proof. -/
def UniformIntervalBound (C : ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ a : ℕ,
    ((intervalPrimes a X).card : ℝ) ≤ C * primeScale X

/-- Lean-native uniform `o(X/log X)` prime-pair interface. -/
def UniformPairLittleO : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ h : ℕ,
    0 < h → h ≤ X →
      ((primePairs X h).card : ℝ) ≤ ε * primeScale X


end GreedyPrimeArray.Sieve

namespace GreedyPrimeArray

open Finset Filter

theorem intersect_card_le_prime_pairs {N P Q : ℕ} (hPQ : P < Q) (hQ : Q ≤ 9*N) :
    ((primeTranslates N P) ∩ (primeTranslates N Q)).card ≤ 
      (Sieve.primePairs (1010*N) (Q-P)).card := by
  let both := (primeTranslates N P) ∩ (primeTranslates N Q)
  have sub : both.image (fun v => P+v) ⊆ Sieve.primePairs (1010*N) (Q-P) := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨hp,hq⟩ := mem_inter.mp hv
    obtain ⟨hv,_,h₁⟩ := mem_filter.mp hp
    obtain ⟨_,_,h₂⟩ := mem_filter.mp hq
    have hcap := (mem_Icc.mp hv).2
    have hpos := h₁.pos
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,h₁,?_⟩
    rwa [show P+v+(Q-P)=Q+v by omega]
  have hinj : Function.Injective (fun v : ℕ => P+v) := fun _ _ h => Nat.add_left_cancel h
  exact ((card_image_of_injective both hinj).symm).trans_le (card_le_card sub)

theorem pair_bound_of_uniform (pairs : Sieve.UniformPairLittleO) : PairTranslateBound := by
  intro eps heps
  have ht : Tendsto (fun N : ℕ => 1010*N) atTop atTop :=
    tendsto_atTop_mono' _ (Eventually.of_forall fun N => by change N ≤ 1010*N; omega) tendsto_id
  filter_upwards [ht.eventually (pairs (eps/1010) (by positivity)),eventually_ge_atTop (2:ℕ)]
    with N hp hN
  intro P Q _ _ hPQ hQ
  have hh := hp (Q-P) (by omega) (by omega)
  have hs := primeScale_compare (k:=1010) hN (by omega : N ≤ 1010*N) le_rfl
  have hcard : (((primeTranslates N P) ∩ (primeTranslates N Q)).card:ℝ) ≤ 
      (Sieve.primePairs (1010*N) (Q-P)).card := by exact_mod_cast intersect_card_le_prime_pairs hPQ hQ
  norm_num at hs
  calc
    _ ≤ _ := hcard
    _ ≤ (eps/1010)*primeScale (1010*N) := hh
    _ ≤ (eps/1010)*(1010*primeScale N) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

theorem interval_bound_of_uniform {C : ℝ} (hC : 0 < C) (hu : Sieve.UniformIntervalBound C) :
    IntervalSieveBound := ⟨C,hC,hu⟩


end GreedyPrimeArray

namespace GreedyPrimeArray

open Finset OMA.S_oeis_a117351

theorem small_first_when_odd {A : ℕ → ℕ → ℕ} (g : Greedy A) {r : ℕ}
    (hr : 3 ≤ r) (hs : firstSum A r % 2 = 1) : A r 0 ≤ 2*r+1 := by
  have hcard : (prefixImage (oddRank A) r).card < (range (r+1)).card := by
    simp [prefixImage,card_image_of_injective _ (rank_injective g)]
  obtain ⟨k,hk,ho⟩ := exists_mem_notMem_of_card_lt_card hcard
  have hk' := mem_range.mp hk
  by_contra! he
  have hnew : ¬usedBefore A r 0 (2*k+1) := by
    rintro ⟨i,j,hij,hval⟩
    have hp : A i j % 2 = 1 := by omega
    have hrep := value_of_odd_entry g hp
    exact ho (mem_image.mpr ⟨i,mem_range.mpr (before_first_row_bound hij),by omega⟩)
  have hp := small_unused_prime g (by omega : 2≤r) (show 0<2*k+1 by omega)
    (show 2*k+1<A r 0 by omega) hnew
  have hl := firstSum_lower g r
  rcases hp.eq_two_or_odd with h|h <;> omega

theorem no_eventual_odd {A : ℕ → ℕ → ℕ} (g : Greedy A) (R : ℕ) :
    ¬∀ r≥R, firstSum A r%2=1 := by
  intro htail
  classical
  let s := max R 3
  let extra := (range (s+2)).image (fun j => A 0 (j+2)/2)
  let t := max (extra.sup id) s + 1
  let indices := Ico s (t+1)
  let front := indices.image (fun i => A i 0/2)
  have hpar {i : ℕ} (hi : s ≤ i) : A i 0%2=0 := by
    have h1 := htail i ((le_max_left R 3).trans hi)
    have h2 := htail (i+1) (by omega)
    rw [firstSum_succ] at h2
    omega
  have hinj : Function.Injective (fun j => A 0 (j+2)/2) := by
    intro j k he
    change A 0 (j+2)/2=A 0 (k+2)/2 at he
    have h1 := tail_even g 0 (c:=j+2) (by omega)
    have h2 := tail_even g 0 (c:=k+2) (by omega)
    have hval : A 0 (j+2)=A 0 (k+2) := by omega
    have hpair := greedy_injective g (a₁:=(0,j+2)) (a₂:=(0,k+2)) hval
    have hc : j+2=k+2 := congrArg Prod.snd hpair
    omega
  have hfrontinj : Set.InjOn (fun i => A i 0/2) indices := by
    intro i hi j hj he
    change A i 0/2=A j 0/2 at he
    have pi := hpar (mem_Ico.mp hi).1
    have pj := hpar (mem_Ico.mp hj).1
    have hval : A i 0=A j 0 := by omega
    exact congrArg Prod.fst (greedy_injective g (a₁:=(i,0)) (a₂:=(j,0)) hval)
  have hdis : Disjoint extra front := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    obtain ⟨i,hi,he⟩ := mem_image.mp hy
    have pi := hpar (mem_Ico.mp hi).1
    have pj := tail_even g 0 (c:=j+2) (by omega)
    have hval : A i 0=A 0 (j+2) := by omega
    have hpair := greedy_injective g (a₁:=(i,0)) (a₂:=(0,j+2)) hval
    have hc : (0:ℕ)=j+2 := congrArg Prod.snd hpair
    omega
  have hsub : extra ∪ front ⊆ range (t+1) := by
    intro x hx
    apply mem_range.mpr
    rcases mem_union.mp hx with he|hf
    · have hb : x ≤ extra.sup id := Finset.le_sup (f:=id) he
      dsimp [t]
      omega
    · obtain ⟨i,hti,rfl⟩ := mem_image.mp hf
      obtain ⟨hi,ht⟩ := mem_Ico.mp hti
      have hr : R ≤ i := (le_max_left R 3).trans hi
      have hl := small_first_when_odd g ((le_max_right R 3).trans hi) (htail i hr)
      omega
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hdis,card_range] at hc
  have he : extra.card=s+2 := by simp [extra,card_image_of_injective _ hinj]
  have hf : front.card=t+1-s := by
    change (indices.image (fun i => A i 0/2)).card=t+1-s
    rw [card_image_of_injOn hfrontinj]
    exact Nat.card_Ico ..
  rw [he,hf] at hc
  have hst : s≤t := by dsimp [t]; omega
  omega


end GreedyPrimeArray

namespace GreedyPrimeArray

open Filter OMA.S_oeis_a117351

/-- A missing entry eventually makes a prime at every first-column cell,
thereby fixing the parity of all future prefix sums. -/
theorem missing_parity {A : ℕ → ℕ → ℕ} (g : Greedy A) (m : ℕ) (hm : 0 < m)
    (absent : ∀ i j, A i j ≠ m) :
    ∃ R, ∀ r ≥ R, (firstSum A r + m)%2 = 1 := by
  have hinj : Function.Injective (fun r => A r 0) := by
    intro r s h
    exact congrArg Prod.fst (greedy_injective g (a₁:=(r,0)) (a₂:=(s,0)) h)
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hinj.nat_tendsto_atTop.eventually_gt_atTop m)
  refine ⟨max 3 R, fun r hr => ?_⟩
  have hsmall : m < A r 0 := hR r (by omega)
  have hnew : ¬usedBefore A r 0 m := by
    rintro ⟨i,j,_,h⟩
    exact absent i j h
  have hp := small_unused_prime g (show 2 ≤ r by omega) hm hsmall hnew
  have hl := firstSum_lower g r
  rcases hp.eq_two_or_odd with h|h
  · omega
  · exact h

theorem even_coverage {A : ℕ → ℕ → ℕ} (g : Greedy A) (m : ℕ) (hm : 0 < m)
    (heven : m%2=0) : ∃ i j, A i j = m := by
  by_contra! absent
  obtain ⟨R,hr⟩ := missing_parity g m hm absent
  apply no_eventual_odd g R
  intro r h
  have := hr r h
  omega

/-- The remaining property needed from the sieve is exactly that the
first-column prefix sums cannot be eventually even. -/
theorem permutation_of_even_tail_impossible {A : ℕ → ℕ → ℕ} (g : Greedy A)
    (impossible : ∀ R, ¬∀ r ≥ R, firstSum A r%2=0) :
    ∀ m : ℕ, 0 < m → ∃! p : ℕ × ℕ, A p.1 p.2=m := by
  intro m hm
  have hfound : ∃ i j, A i j=m := by
    by_cases he : m%2=0
    · exact even_coverage g m hm he
    by_contra! absent
    obtain ⟨R,hR⟩ := missing_parity g m hm absent
    apply impossible R
    intro r hr
    have := hR r hr
    omega
  obtain ⟨i,j,hij⟩ := hfound
  exact ⟨(i,j),hij,fun p hp => greedy_injective g (hp.trans hij.symm)⟩


end GreedyPrimeArray

namespace GreedyPrimeArray.PrimeIntervals

open Filter Finset Real
open scoped Nat.Prime Topology

private lemma eventually_log_nat_le_half :
    ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ≤ (N : ℝ) / 2 := by
  have h := (Real.isLittleO_log_id_atTop.comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound
      (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [eventually_ge_atTop 1, h] with N hN hsmall
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  simpa [div_eq_mul_inv, Real.norm_eq_abs, abs_of_nonneg hlog,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ N), mul_comm]
    using hsmall

private lemma eventually_pi_fifteen_mul_le :
    ∀ᶠ N : ℕ in atTop,
      (Nat.primeCounting (15 * N) : ℝ) ≤
        (Real.log 4 + 1) * (15 * N : ℝ) / Real.log (15 * N : ℝ) := by
  have ht : Tendsto (fun N : ℕ => (15 : ℝ) * N) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num)
  have h := ht.eventually (Chebyshev.eventually_primeCounting_le
    (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [h] with N hN
  have hcast : (15 : ℝ) * N = ((15 * N : ℕ) : ℝ) := by norm_num
  have hfloor : ⌊(15 : ℝ) * N⌋₊ = 15 * N := by
    calc
      ⌊(15 : ℝ) * N⌋₊ = ⌊((15 * N : ℕ) : ℝ)⌋₊ :=
        congrArg (fun x : ℝ => ⌊x⌋₊) hcast
      _ = 15 * N := Nat.floor_natCast _
  rw [hfloor] at hN
  simpa [Nat.cast_mul] using hN

theorem eventually_primeCounting_gap :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ) / Real.log N ≤
        (Nat.primeCounting (1000 * N) : ℝ) -
          Nat.primeCounting (15 * N) := by
  filter_upwards [eventually_ge_atTop 1001, eventually_log_nat_le_half,
    eventually_pi_fifteen_mul_le] with N hN hlogsmall hpi15
  have hNpos : (0 : ℝ) < N := by positivity
  have hlogNpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlog1000pos : 0 < Real.log (1000 * N : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < 1000 * N by omega)
  have hmul1000 : (1000 : ℕ) * N ≤ N * N :=
    Nat.mul_le_mul_right N (by omega)
  have hmul1001 : (1001 : ℕ) * N ≤ N * N :=
    Nat.mul_le_mul_right N hN
  have hplus : 1000 * N + 1 ≤ 1001 * N := by omega
  have hlog1000 : Real.log (1000 * N : ℝ) ≤ 2 * Real.log N := by
    calc
      Real.log (1000 * N : ℝ) ≤ Real.log (N * N : ℕ) := by
        apply Real.log_le_log (by positivity)
        exact_mod_cast hmul1000
      _ = 2 * Real.log N := by
        rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
        ring
  have hlog1000p1 : Real.log ((1000 * N + 1 : ℕ) : ℝ) ≤ 2 * Real.log N := by
    calc
      Real.log ((1000 * N + 1 : ℕ) : ℝ) ≤ Real.log (N * N : ℕ) := by
        apply Real.log_le_log (by positivity)
        exact_mod_cast hplus.trans hmul1001
      _ = 2 * Real.log N := by
        rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
        ring
  have hlog1000p1' : Real.log (1000 * (N : ℝ) + 1) ≤ 2 * Real.log N := by
    norm_num [Nat.cast_add, Nat.cast_mul] at hlog1000p1
    exact hlog1000p1
  have hnum : (400 : ℝ) * N ≤
      1000 * (N : ℝ) * Real.log 2 - Real.log (1000 * (N : ℝ) + 1) := by
    have hlogtwo : (1 / 2 : ℝ) < Real.log 2 :=
      (by norm_num : (1 / 2 : ℝ) < 0.6931471803).trans Real.log_two_gt_d9
    have htwolog : 2 * Real.log N ≤ N := by linarith
    nlinarith
  have hpi1000 : (200 : ℝ) * N / Real.log N ≤
      Nat.primeCounting (1000 * N) := by
    have hcheb := Chebyshev.pi_ge (1000 * N)
    norm_num [Nat.cast_add, Nat.cast_mul] at hcheb
    apply le_trans ?_ hcheb
    have hden : Real.log (1000 * N : ℝ) ≤ 2 * Real.log N := hlog1000
    calc
      (200 : ℝ) * N / Real.log N =
          (400 : ℝ) * N / (2 * Real.log N) := by field_simp; ring
      _ ≤ (1000 * (N : ℝ) * Real.log 2 -
          Real.log (1000 * (N : ℝ) + 1)) /
          Real.log (1000 * N : ℝ) := by
        exact div_le_div₀ (le_trans (by positivity) hnum) hnum hlog1000pos hden
  have hcoef : Real.log 4 + 1 ≤ (3 : ℝ) := by
    rw [Real.log_four_eq]
    linarith [Real.log_two_lt_d9]
  have hlog15 : Real.log N ≤ Real.log (15 * N : ℝ) := by
    apply Real.log_le_log hNpos
    nlinarith
  have hpi15' : (Nat.primeCounting (15 * N) : ℝ) ≤
      (45 : ℝ) * N / Real.log N := by
    calc
      (Nat.primeCounting (15 * N) : ℝ) ≤
          (Real.log 4 + 1) * (15 * N : ℝ) / Real.log (15 * N : ℝ) := hpi15
      _ ≤ (45 : ℝ) * N / Real.log N := by
        apply div_le_div₀ (by positivity)
        · nlinarith
        · exact hlogNpos
        · exact hlog15
  have hpi1000' : (200 : ℝ) * ((N : ℝ) / Real.log N) ≤
      Nat.primeCounting (1000 * N) := by
    convert hpi1000 using 1; ring
  have hpi15'' : (Nat.primeCounting (15 * N) : ℝ) ≤
      (45 : ℝ) * ((N : ℝ) / Real.log N) := by
    convert hpi15' using 1; ring
  nlinarith [div_pos hNpos hlogNpos]

def commonPrimes (N : ℕ) : Finset ℕ :=
  (Nat.primesLE (1000 * N)).filter fun q => 15 * N < q

def evenPrimeTranslates (N P : ℕ) : Finset ℕ :=
  (commonPrimes N).image fun q => q - P

lemma card_commonPrimes (N : ℕ) :
    (commonPrimes N).card =
      Nat.primeCounting (1000 * N) - Nat.primeCounting (15 * N) := by
  have hsub : Nat.primesLE (15 * N) ⊆ Nat.primesLE (1000 * N) := by
    intro q hq
    simp only [Nat.mem_primesLE] at hq ⊢
    exact ⟨hq.1.trans (by omega), hq.2⟩
  have heq : commonPrimes N =
      Nat.primesLE (1000 * N) \ Nat.primesLE (15 * N) := by
    ext q
    simp only [commonPrimes, mem_filter, Nat.mem_primesLE, Finset.mem_sdiff]
    constructor
    · rintro ⟨hq, hlow⟩
      exact ⟨hq, fun hsmall => by omega⟩
    · rintro ⟨hq, hsmall⟩
      exact ⟨hq, by by_contra h; apply hsmall; exact ⟨le_of_not_gt h, hq.2⟩⟩
  rw [heq, Finset.card_sdiff_of_subset hsub,
    Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]

lemma card_evenPrimeTranslates (N P : ℕ) (_hN : 1 ≤ N) (hP : P ≤ 9 * N) :
    (evenPrimeTranslates N P).card = (commonPrimes N).card := by
  rw [evenPrimeTranslates]
  apply Finset.card_image_of_injOn
  intro q₁ hq₁ q₂ hq₂ heq
  change q₁ ∈ commonPrimes N at hq₁
  change q₂ ∈ commonPrimes N at hq₂
  simp only [commonPrimes, mem_filter, Nat.mem_primesLE] at hq₁ hq₂
  have hpq₁ : P ≤ q₁ := by omega
  have hpq₂ : P ≤ q₂ := by omega
  calc
    q₁ = P + (q₁ - P) := (Nat.add_sub_of_le hpq₁).symm
    _ = P + (q₂ - P) := by
      exact congrArg (fun x => P + x) heq
    _ = q₂ := Nat.add_sub_of_le hpq₂

lemma mem_evenPrimeTranslates_properties {N P v : ℕ}
    (_hN : 1 ≤ N) (hP : P ≤ 9 * N) (hPodd : Odd P)
    (hv : v ∈ evenPrimeTranslates N P) :
    5 * N ≤ v ∧ v ≤ 1000 * N ∧ Even v ∧ (P + v).Prime := by
  simp only [evenPrimeTranslates, mem_image] at hv
  obtain ⟨q, hq, rfl⟩ := hv
  simp only [commonPrimes, mem_filter, Nat.mem_primesLE] at hq
  have hpq : P ≤ q := by omega
  have hqne : q ≠ 2 := by omega
  have hqodd : Odd q := hq.1.2.odd_of_ne_two hqne
  refine ⟨by omega, by omega, Nat.Odd.sub_odd hqodd hPodd, ?_⟩
  convert hq.1.2 using 1
  omega

/-- Uniform single-translate lower bound.  The common prime window
`(15N,1000N]` injects into the requested even translates for every odd center
`P≤9N`. -/
theorem eventually_evenPrimeTranslates_lower :
    ∀ᶠ N : ℕ in atTop, ∀ P : ℕ, Odd P → P ≤ 9 * N →
      (N : ℝ) / Real.log N ≤ (evenPrimeTranslates N P).card := by
  filter_upwards [eventually_ge_atTop 1, eventually_primeCounting_gap] with N hN hgap
  intro P hPodd hP
  rw [card_evenPrimeTranslates N P hN hP, card_commonPrimes]
  have hcount : Nat.primeCounting (15 * N) ≤ Nat.primeCounting (1000 * N) :=
    Nat.monotone_primeCounting (by omega)
  rw [Nat.cast_sub hcount]
  exact hgap

end GreedyPrimeArray.PrimeIntervals

namespace GreedyPrimeArray

open Finset Filter

theorem lowerTranslateBound : LowerTranslateBound := by
  refine ⟨1,by norm_num,?_⟩
  filter_upwards [PrimeIntervals.eventually_evenPrimeTranslates_lower,
    eventually_ge_atTop (1:ℕ)] with N hb hN
  intro P ho hP
  have hodd : Odd P := Nat.odd_iff.mpr ho
  have sub : PrimeIntervals.evenPrimeTranslates N P ⊆ primeTranslates N P := by
    intro v hv
    obtain ⟨hl,hu,he,hprime⟩ :=
      PrimeIntervals.mem_evenPrimeTranslates_properties hN hP hodd hv
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hu⟩,Nat.even_iff.mp he,hprime⟩
  simpa [primeScale] using (hb P hodd hP).trans (by exact_mod_cast card_le_card sub)

theorem permutation_of_sieve {A : ℕ → ℕ → ℕ} (g : Greedy A) {C : ℝ} (hC : 0 < C)
    (single : Sieve.UniformIntervalBound C) (pairs : Sieve.UniformPairLittleO) :
    ∀ m : ℕ, 0 < m → ∃! p : ℕ × ℕ, A p.1 p.2=m :=
  permutation_of_even_tail_impossible g
    (no_eventual_even g (interval_bound_of_uniform hC single) lowerTranslateBound
      (pair_bound_of_uniform pairs))


end GreedyPrimeArray

namespace GreedyPrimeArray

open Finset Filter OMA.S_oeis_a117351

theorem canonical_front_le {r : ℕ} (hr : 3 ≤ r) : canonical r 0 ≤ 6*r+5 :=
  first_column_linear_bound (t:=position r 0+1) hr
    (fun i j _ => canonical_admissible i j) (by omega)

theorem profile_from_window {N R : ℕ} (hR : 3 ≤ R) (hRN : R ≤ N)
    (hev : ∀ i ≥ R, firstSum canonical i%2=0) {u : ℝ}
    (hc : ∀ a, ((Sieve.intervalPrimes a (4000*N)).card:ℝ) ≤ u) :
    RowBounds canonical N (2*u+2*R+3) := by
  let g := canonical_is_greedy
  have hu : 0 ≤ u := (Nat.cast_nonneg _).trans (hc 0)
  have hr0 : (0:ℝ) ≤ R := by positivity
  have hwin {r : ℕ} (lo : N ≤ r) (hi : r ≤ 501*N) :
      ((primeWindow (firstSum canonical r) (canonical r 0)).card:ℝ) ≤ u := by
    have he := canonical_front_le (r:=r) (by omega)
    have hs : primeWindow (firstSum canonical r) (canonical r 0) ⊆
        Sieve.intervalPrimes (firstSum canonical r) (4000*N) := by
      intro x hx
      obtain ⟨hx,hp⟩ := mem_filter.mp hx
      obtain ⟨hl,hh⟩ := mem_Ioc.mp hx
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,by omega⟩,hp⟩
    exact (by exact_mod_cast card_le_card hs :
      ((primeWindow (firstSum canonical r) (canonical r 0)).card:ℝ) ≤
        (Sieve.intervalPrimes (firstSum canonical r) (4000*N)).card).trans (hc _)
  constructor
  · let t := (1000*N)/2+1
    have hnt : N ≤ t := by dsimp [t]; omega
    have ht : t ≤ 501*N := by dsimp [t]; omega
    have h := outside_budget g R (1000*N) hR hev (hRN.trans hnt)
    have h' : ((outsideEvens canonical (1000*N)).card:ℝ) ≤ (R:ℝ)+1+
        ((primeWindow (firstSum canonical t) (canonical t 0)).card:ℝ) := by exact_mod_cast h
    linarith [hwin hnt ht]
  · intro r hl hr
    have h := holes_at_row g R r hR (hRN.trans hl) hev
    have h' : ((range r \ prefixImage (oddRank canonical) r).card:ℝ) ≤
        ((primeWindow (firstSum canonical r) (canonical r 0)).card:ℝ)+R := by exact_mod_cast h
    linarith [hwin hl (by omega : r ≤ 501*N)]
  · intro r hl hr
    have h := first_front_count g (r:=r) (by omega)
    have hn : canonical r 0 ≤ 2*(r+(primeWindow (firstSum canonical r) (canonical r 0)).card)+1 := by omega
    have h' : (canonical r 0:ℝ) ≤ 2*((r:ℝ)+(primeWindow (firstSum canonical r) (canonical r 0)).card)+1 := by
      exact_mod_cast hn
    linarith [hwin hl (by omega : r ≤ 501*N)]
  · intro r hl _
    have h := first_front_lower g R hR hev r (hRN.trans hl)
    have hn : 2*r ≤ canonical r 0+2*R := by omega
    have h' : (2:ℝ)*r ≤ canonical r 0+2*R := by exact_mod_cast hn
    linarith

theorem impossible_finite_family {R N K w : ℕ} (hR : 3 ≤ R) (hRN : R ≤ N)
    (hN : 3*K*w=N) (hN10 : 10 ≤ N) (hw : 0 < w) (hK : 0 < K)
    (hev : ∀ r ≥ R, firstSum canonical r%2=0)
    (hcap : (range R).sup (fun i => canonical i 0) < N)
    {d l b : ℝ} (hb : RowBounds canonical N d) (hwidth : 3*d < w)
    (hlo : ∀ p : ℕ, p%2=1 → p ≤ 9*N → l ≤ (primeTranslates N p).card)
    (hhi : ∀ p q : ℕ, p < q → q ≤ 9*N →
      (((primeTranslates N p) ∩ (primeTranslates N q)).card:ℝ) ≤ b)
    (hpos : 0 ≤ b) (gap : d+(K:ℝ)^2*b < K*l) : False := by
  classical
  let g := canonical_is_greedy
  have hwN : 3*w ≤ N := by rw [← hN]; nlinarith [Nat.mul_le_mul_right w hK]
  have hpar {r : ℕ} (hr : R ≤ r) : canonical r 0%2=0 :=
    even_entry_of_even_sums (hev r hr) (hev (r+1) (by omega))
  have hbound : canonical (2*N+2) 0 < 5*N := by
    have ha := hb.firstBelow (2*N+2) (by omega) le_rfl
    have hw' : (3:ℝ)*w ≤ N := by exact_mod_cast hwN
    have hn' : (10:ℝ) ≤ N := by exact_mod_cast hN10
    have hn : (canonical (2*N+2) 0:ℝ) < 5*N := by push_cast at ha; linarith
    exact_mod_cast hn
  have hearly : ∀ i ≤ 2*N+2, canonical i 0 < 5*N := by
    intro i hi
    by_cases hinit : i < R
    · have hx := le_sup (f:=fun j => canonical j 0) (mem_range.mpr hinit)
      omega
    · rcases hi.eq_or_lt with he|hlt
      · simpa [he] using hbound
      · exact (first_col_lt_future g (r:=i) (s:=2*N+2) (by omega) hlt
          (hev i (by omega)) (hpar (by omega))).trans hbound
  obtain ⟨family⟩ := select_prime_centers g hN hw hK hb hwidth
    (fun i hi => hpar (hRN.trans hi)) hearly
  let sets := List.ofFn (fun i => primeTranslates N (family.center i))
  apply TranslateUnion.no_family_of_scaled_bounds sets (outsideEvens canonical (1000*N)) l d b 1
    zero_lt_one hpos
  · intro s hs
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
    exact family.charged i
  · intro s hs
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
    simpa using hlo _ (family.odd i) (family.bound i)
  · simpa using hb.outside
  · apply List.pairwise_ofFn.mpr
    intro i j hij
    simpa using hhi _ _ (family.sorted hij) (family.bound j)
  · simpa [sets] using gap


end GreedyPrimeArray

/-! Even and odd truncations of inclusion–exclusion, for a finite weighted
sample in which each observation carries a set of marked conditions. -/

namespace GreedyPrimeArray.TruncatedSieve

open Finset

def term (m n : ℕ) : ℤ := ∑ j ∈ range (m+1), (-1:ℤ)^j * n.choose j

private theorem zero_term (m : ℕ) : term m 0 = 1 := by
  unfold term
  rw [sum_eq_single 0]
  · simp
  · intro j _ hj
    rw [Nat.choose_eq_zero_of_lt (by omega : 0 < j)]
    simp
  · simp

theorem term_even (k n : ℕ) : (if n=0 then (1:ℤ) else 0) ≤ term (2*k) n := by
  cases n with
  | zero => simp [zero_term]
  | succ n =>
    unfold term
    rw [Int.alternating_sum_range_choose_eq_choose]
    simp [pow_mul]

theorem term_odd (k n : ℕ) : term (2*k+1) n ≤ (if n=0 then (1:ℤ) else 0) := by
  cases n with
  | zero => simp [zero_term]
  | succ n =>
    unfold term
    rw [Int.alternating_sum_range_choose_eq_choose]
    simp [pow_succ,pow_mul]

variable {α β : Type*} [DecidableEq β]

noncomputable def moment (sample : Finset α) (all : Finset β) (marks : α → Finset β)
    (weight : α → ℝ) (j : ℕ) :=
  ∑ subset ∈ all.powersetCard j, ∑ x ∈ sample, if subset ⊆ marks x then weight x else 0

theorem moment_eq (sample : Finset α) (all : Finset β) (marks : α → Finset β)
    (weight : α → ℝ) (sub : ∀ x∈sample, marks x ⊆ all) (j : ℕ) :
    moment sample all marks weight j = ∑ x ∈ sample, weight x * ((marks x).card.choose j) := by
  classical
  unfold moment
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  have hfilter : (all.powersetCard j).filter (fun s => s ⊆ marks x) =
      (marks x).powersetCard j := by
    ext s
    simp only [mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨⟨_,hsize⟩,hs⟩
      exact ⟨hs,hsize⟩
    · rintro ⟨hs,hsize⟩
      exact ⟨⟨hs.trans (sub x hx),hsize⟩,hs⟩
  rw [← sum_filter,hfilter]
  simp [card_powersetCard,mul_comm]

private theorem alternating_moments (sample : Finset α) (all : Finset β)
    (marks : α → Finset β) (weight : α → ℝ) (sub : ∀ x∈sample, marks x ⊆ all) (m : ℕ) :
    (∑ j ∈ range (m+1), (-1:ℝ)^j*moment sample all marks weight j) =
      ∑ x ∈ sample, weight x*(term m (marks x).card : ℤ) := by
  simp_rw [moment_eq sample all marks weight sub,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  unfold term
  push_cast
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem upper (sample : Finset α) (all : Finset β) (marks : α → Finset β)
    (weight : α → ℝ) (hw : ∀ x∈sample, 0≤weight x) (sub : ∀ x∈sample, marks x ⊆ all)
    (k : ℕ) :
    (∑ x ∈ sample, if marks x=∅ then weight x else 0) ≤
      ∑ j ∈ range (2*k+1), (-1:ℝ)^j*moment sample all marks weight j := by
  rw [alternating_moments _ _ _ _ sub]
  refine sum_le_sum fun x hx => ?_
  by_cases h : marks x=∅
  · simp [h,zero_term]
  · have hn : (marks x).card ≠ 0 := by simpa using h
    have hz := term_even k (marks x).card
    rw [if_neg hn] at hz
    have hz' : (0:ℝ) ≤ ((term (2*k) (marks x).card:ℤ):ℝ) := by exact_mod_cast hz
    simpa [h] using mul_nonneg (hw x hx) hz'

theorem lower (sample : Finset α) (all : Finset β) (marks : α → Finset β)
    (weight : α → ℝ) (hw : ∀ x∈sample, 0≤weight x) (sub : ∀ x∈sample, marks x ⊆ all)
    (k : ℕ) :
    (∑ j ∈ range (2*k+1+1), (-1:ℝ)^j*moment sample all marks weight j) ≤
      ∑ x ∈ sample, if marks x=∅ then weight x else 0 := by
  rw [alternating_moments _ _ _ _ sub]
  refine sum_le_sum fun x hx => ?_
  by_cases h : marks x=∅
  · simp [h,zero_term]
  · have hn : (marks x).card ≠ 0 := by simpa using h
    have hz := term_odd k (marks x).card
    rw [if_neg hn] at hz
    simpa [h] using mul_nonpos_of_nonneg_of_nonpos (hw x hx)
      (Int.cast_nonpos.mpr hz : ((term _ _ : ℤ):ℝ) ≤ 0)


end GreedyPrimeArray.TruncatedSieve

/-! An exponential bound for truncating the formal inclusion–exclusion
product. It uses the product at twice the absolute weights and avoids
factorial estimates. -/

namespace GreedyPrimeArray.TruncatedSieve

open Finset

theorem truncated_product_bound {α : Type*} [DecidableEq α] (P : Finset α)
    (d : α → ℝ) (hd : ∀ p, 0 ≤ d p) (k : ℕ) :
    (∑ s ∈ P.powerset, if s.card ≤ k then ∏ p ∈ s, -(d p) else 0) ≤
      (P.prod (fun p => (1:ℝ) - d p)) + (1/(2:ℝ)^k) * P.prod (fun p => (1:ℝ)+2*d p) := by
  have hsum : (∑ s ∈ P.powerset, ∏ p ∈ s, -(d p)) = P.prod (fun p => (1:ℝ) - d p) := by
    simpa [sub_eq_add_neg] using (prod_one_add (f:=fun p => -d p) P).symm
  have hsum' : (∑ s ∈ P.powerset, ∏ p ∈ s, ((2 : ℝ)*d p)) = P.prod (fun p => (1:ℝ)+2*d p) :=
    (prod_one_add P).symm
  rw [← hsum,← hsum',mul_sum,← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  have hprod : 0 ≤ ∏ p ∈ s, d p := prod_nonneg (fun p _ => hd p)
  simp only [prod_mul_distrib,prod_const]
  by_cases h : s.card ≤ k
  · rw [if_pos h]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (mul_nonneg (by positivity) hprod))
  · rw [if_neg h]
    have hmag : |∏ p ∈ s, -(d p)| = ∏ p ∈ s, d p := by
      simp [Finset.abs_prod,abs_of_nonneg (hd _)]
    have hneg := neg_abs_le (∏ p ∈ s, -(d p))
    rw [hmag] at hneg
    have hk : (2:ℝ)^k ≤ 2^s.card := pow_le_pow_right₀ (by norm_num) (by omega)
    have hratio : (1:ℝ) ≤ 1/(2:ℝ)^k * (2:ℝ)^s.card := by
      rw [one_div,← div_eq_inv_mul]
      exact (one_le_div (by positivity)).mpr hk
    linarith [mul_le_mul_of_nonneg_right hratio hprod,
      mul_assoc (1/(2:ℝ)^k) ((2:ℝ)^s.card) (∏ p ∈ s, d p)]


end GreedyPrimeArray.TruncatedSieve

namespace GreedyPrimeArray.TruncatedSieve

open Finset

private theorem stratify {β : Type*} [DecidableEq β] (P : Finset β) (k : ℕ)
    (f : Finset β → ℝ) :
    (∑ j ∈ range (k+1), ∑ s ∈ P.powersetCard j, f s) =
    ∑ s ∈ P.powerset, if s.card ≤ k then f s else 0 := by
  classical
  have eqf (j : ℕ) : P.powersetCard j=P.powerset.filter (fun s => s.card=j) := by
    ext s
    simp [mem_powersetCard]
  simp_rw [eqf,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : s.card ≤ k
  · simp [h,mem_range]
  · simp [h,mem_range]

/-- The observed count on each subset is approximated with error at most
two to the number of local conditions. The loss after truncation is uniform
in the local densities, the ambient sample, and its location. -/
theorem sift_with_two_residues {α β : Type*} [DecidableEq β]
    (sample : Finset α) (P : Finset β) (mark : α → Finset β)
    (sub : ∀ x ∈ sample, mark x ⊆ P) (d : β → ℝ) (hd : ∀ p, 0 ≤ d p)
    (X : ℝ) (hX : 0 ≤ X) (k : ℕ)
    (approx : ∀ s ∈ P.powerset,
      |(∑ x ∈ sample, if s ⊆ mark x then (1:ℝ) else 0) -
        X*(∏ p ∈ s, d p)| ≤ 2^s.card) :
    (∑ x ∈ sample, if mark x=∅ then (1:ℝ) else 0) ≤
      X*((P.prod fun p => (1:ℝ)-d p) + 1/(2:ℝ)^(2*k)*∏ p ∈ P, (1+2*d p)) +
      (2*k+1:ℕ)*((2:ℝ)*(P.card+1))^(2*k) := by
  classical
  let L := 2*k
  let obs := fun s : Finset β => ∑ x ∈ sample, if s ⊆ mark x then (1:ℝ) else 0
  let W := fun s : Finset β => ∏ p ∈ s, -d p
  let base : ℝ := 2*(P.card+1)
  have base1 : 1 ≤ base := by dsimp [base]; linarith [Nat.cast_nonneg (α:=ℝ) P.card]
  have hlocal {j : ℕ} (s : Finset β) (hs : s ∈ P.powersetCard j) :
      (-1:ℝ)^j*obs s ≤ X*W s + 2^j := by
    have ht := mem_powersetCard.mp hs
    have h := approx s (mem_powerset.mpr ht.1)
    change |obs s-X*(∏ p ∈ s, d p)| ≤ _ at h
    rw [ht.2] at h
    have habs : |(-1:ℝ)^j * (obs s-X*(∏ p ∈ s, d p))| ≤ 2^j := by simpa using h
    have hu := (le_abs_self _).trans habs
    have hW : W s=(-1:ℝ)^j*(∏ p ∈ s, d p) := by
      dsimp [W]
      simp only [← neg_one_mul (d _),prod_mul_distrib,prod_const,ht.2]
    rw [hW]
    linarith
  have hlevel {j : ℕ} (hj : j ≤ L) :
      (-1:ℝ)^j*moment sample P mark (fun _ => 1) j ≤
        X*(∑ s ∈ P.powersetCard j, W s) + base^L := by
    unfold moment
    rw [mul_sum]
    calc
      _ ≤ ∑ s ∈ P.powersetCard j, (X*W s + 2^j) := sum_le_sum (fun s hs => hlocal s hs)
      _ = X*(∑ s ∈ P.powersetCard j, W s) + ((P.card.choose j:ℕ):ℝ)*2^j := by
        simp [sum_add_distrib,mul_sum,card_powersetCard]
      _ ≤ _ := by
        apply add_le_add_right
        have hc : ((P.card.choose j:ℕ):ℝ) ≤ (P.card:ℝ)^j := by exact_mod_cast Nat.choose_le_pow P.card j
        calc
          _ ≤ (P.card:ℝ)^j*2^j := mul_le_mul_of_nonneg_right hc (by positivity)
          _ = ((P.card:ℝ)*2)^j := (mul_pow ..).symm
          _ ≤ base^j := by gcongr; dsimp [base]; linarith
          _ ≤ base^L := pow_le_pow_right₀ base1 hj
  have hmain := upper sample P mark (fun _ => 1) (fun _ _ => zero_le_one) sub k
  have he := sum_le_sum (s:=range (L+1)) (fun j hj => hlevel (Nat.le_of_lt_succ (mem_range.mp hj)))
  have hsum := (hmain.trans he)
  rw [sum_add_distrib,← mul_sum,stratify, sum_const,card_range,nsmul_eq_mul] at hsum
  exact hsum.trans (add_le_add_left (mul_le_mul_of_nonneg_left (truncated_product_bound P d hd L) hX) _)


end GreedyPrimeArray.TruncatedSieve

/-! The exact local densities of n(n+h), including primes dividing h. -/

namespace GreedyPrimeArray.Residues

open Finset

def isRoot (h : ℕ) {R : Type*} [Ring R] (x : R) := x*(x+h)=0

noncomputable def rootCount (m h : ℕ) := Nat.card {x : ZMod m // isRoot h x}

def localCount (h p : ℕ) : ℕ := if p ∣ h then 1 else 2

theorem mul_rootCount {a b : ℕ} (hcop : a.Coprime b) (h : ℕ) :
    rootCount (a*b) h = rootCount a h * rootCount b h := by
  let e := ZMod.chineseRemainder hcop
  have equiv (x : ZMod (a*b)) :
      isRoot h x ↔ isRoot h (e x).1 ∧ isRoot h (e x).2 := by
    change x*(x+h)=0 ↔ _
    rw [← e.injective.eq_iff, map_zero, map_mul, map_add, map_natCast]
    exact Prod.ext_iff
  let f := e.toEquiv.subtypeEquiv (p:=isRoot h)
    (q:=fun x => isRoot h x.1 ∧ isRoot h x.2) equiv
  change Nat.card _ = Nat.card _ * Nat.card _
  rw [← Nat.card_prod]
  exact Nat.card_congr (f.trans Equiv.subtypeProdEquivProd)

theorem prime_rootCount {p : ℕ} (hp : p.Prime) (h : ℕ) :
    rootCount p h = localCount h p := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  classical
  have e : {x : ZMod p // isRoot h x} ≃ {x : ZMod p // x=0 ∨ x= -(h:ZMod p)} :=
    Equiv.subtypeEquivRight fun x => by simp [isRoot,mul_eq_zero,eq_neg_iff_add_eq_zero]
  rw [rootCount,Nat.card_congr e,Nat.card_eq_fintype_card,localCount]
  split_ifs with hd
  · have hz := (ZMod.natCast_eq_zero_iff h p).mpr hd
    simp [hz]
  · apply Fintype.card_subtype_eq_or_eq_of_ne
    simpa [ZMod.natCast_eq_zero_iff,eq_comm] using hd

theorem one_rootCount (h : ℕ) : rootCount 1 h=1 := by
  let : Unique {x:ZMod 1 // isRoot h x} :=
    { default := ⟨0,by simp [isRoot]⟩, uniq := fun _ => Subsingleton.elim _ _ }
  exact Nat.card_unique

theorem prod_rootCount (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime) (h : ℕ) :
    rootCount (∏ p ∈ S, p) h = ∏ p ∈ S, localCount h p := by
  induction S using Finset.induction_on with
  | empty => simp [one_rootCount]
  | @insert p S hp ih =>
    have hprime := hs p (mem_insert_self ..)
    have hrest : ∀ q ∈ S, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ S, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes hprime (hrest q hq)).mpr (fun e => hp (e ▸ hq))
    simp only [prod_insert hp,mul_rootCount hcop,prime_rootCount hprime,ih hrest]


end GreedyPrimeArray.Residues

namespace GreedyPrimeArray.Residues

open Finset

def tally (m h X : ℕ) : ℕ := ((range X).filter fun x => m ∣ x*(x+h)).card

theorem full_period {m : ℕ} (hm : 0 < m) (h : ℕ) : tally m h m = rootCount m h := by
  let : NeZero m := ⟨hm.ne'⟩
  let f : ↥((range m).filter fun x => m ∣ x*(x+h)) ≃ {x:ZMod m // isRoot h x} :=
    { toFun := fun x => ⟨(x.val:ZMod m), by
        have hd := (ZMod.natCast_eq_zero_iff _ m).mpr (mem_filter.mp x.property).2
        simpa [isRoot] using hd⟩
      invFun := fun x => ⟨x.val.val, mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),
        (ZMod.natCast_eq_zero_iff _ m).mp (by simpa [isRoot] using x.property)⟩⟩
      left_inv := fun x => Subtype.ext (ZMod.val_natCast_of_lt
        (mem_range.mp (mem_filter.mp x.property).1))
      right_inv := fun x => Subtype.ext (ZMod.natCast_zmod_val x.val) }
  exact (Nat.card_eq_fintype_card.trans (Fintype.card_coe _)).symm.trans (Nat.card_congr f)

theorem tally_mono (m h : ℕ) : Monotone (tally m h) := by
  intro a b hab
  apply card_le_card
  exact filter_subset_filter _ (range_mono hab)

theorem tally_sum (m h X : ℕ) :
    tally m h X = ∑ x ∈ range X, if m ∣ x*(x+h) then 1 else 0 := by
  simp [tally]

theorem tally_multiple (m h q : ℕ) : tally m h (q*m) = q*tally m h m := by
  induction q with
  | zero => simp [tally]
  | succ q ih =>
    have hper (x : ℕ) : m ∣ (q*m+x)*(q*m+x+h) ↔ m ∣ x*(x+h) := by
      rw [← ZMod.natCast_eq_zero_iff,← ZMod.natCast_eq_zero_iff]
      simp [Nat.cast_mul,Nat.cast_add]
    rw [Nat.succ_mul,tally_sum,sum_range_add,← tally_sum]
    simp_rw [hper]
    rw [← tally_sum,ih,Nat.succ_mul]

/-- Every complete period has the exact root count. The two endpoints
of the period containing X bound both the count and its linear model. -/
theorem tally_error {m : ℕ} (hm : 0 < m) (h X : ℕ) :
    |(tally m h X:ℝ) - (X:ℝ)*(rootCount m h:ℝ)/m| ≤ rootCount m h := by
  let q := X/m
  have hlo : q*m ≤ X := Nat.div_mul_le_self .. 
  have hhi : X ≤ (q+1)*m := by
    have := Nat.mod_lt X hm
    have := Nat.mod_add_div X m
    dsimp [q]
    rw [Nat.add_mul,one_mul,mul_comm (X/m) m]
    omega
  have hL := tally_mono m h hlo
  have hU := tally_mono m h hhi
  rw [tally_multiple,full_period hm] at hL hU
  have a : (q:ℝ)*rootCount m h ≤ tally m h X := by exact_mod_cast hL
  have b : (tally m h X:ℝ) ≤ ((q:ℝ)+1)*rootCount m h := by exact_mod_cast hU
  have c : (q:ℝ)*(m:ℝ) ≤ X := by exact_mod_cast hlo
  have d : (X:ℝ) ≤ ((q:ℝ)+1)*m := by exact_mod_cast hhi
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have bp : (0:ℝ) ≤ rootCount m h := by positivity
  have lo : (q:ℝ)*rootCount m h ≤ (X:ℝ)*rootCount m h/m := by
    rw [le_div_iff₀ mp]
    nlinarith [mul_le_mul_of_nonneg_right c bp]
  have hi : (X:ℝ)*rootCount m h/m ≤ ((q:ℝ)+1)*rootCount m h := by
    rw [div_le_iff₀ mp]
    nlinarith [mul_le_mul_of_nonneg_right d bp]
  rw [abs_le]
  constructor <;> linarith


end GreedyPrimeArray.Residues

namespace GreedyPrimeArray.Sieve

open Finset Residues

def oddPrimes (z : ℕ) := (Nat.primesLE z).erase 2

def pairMarks (P : Finset ℕ) (h x : ℕ) := P.filter fun p => p ∣ x*(x+h)

noncomputable def pairDensity (h p : ℕ) : ℝ := (localCount h p:ℝ)/p

theorem prod_dvd_iff_each (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) (n : ℕ) :
    (∏ p ∈ s, p) ∣ n ↔ ∀ p ∈ s, p ∣ n := by
  constructor
  · intro hd p h
    exact (dvd_prod_of_mem _ h).trans hd
  · intro h
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hn ih =>
      have hrest : ∀ q ∈ s, q.Prime := fun q hq => hp q (mem_insert_of_mem hq)
      have hprime := hp p (mem_insert_self ..)
      have hcop : p.Coprime (∏ q ∈ s, q) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro q hq
        exact (Nat.coprime_primes hprime (hrest q hq)).mpr (fun eq => hn (eq ▸ hq))
      rw [prod_insert hn]
      exact hcop.mul_dvd_of_dvd_of_dvd (h p (mem_insert_self ..))
        (ih hrest (fun q hq => h q (mem_insert_of_mem hq)))

private theorem marks_iff {s P : Finset ℕ} (hs : s ⊆ P) (hp : ∀ p ∈ P, p.Prime) (h x : ℕ) :
    s ⊆ pairMarks P h x ↔ (∏ p ∈ s, p) ∣ x*(x+h) := by
  rw [prod_dvd_iff_each s (fun p h => hp p (hs h))]
  constructor
  · exact fun h p hp => (mem_filter.mp (h hp)).2
  · exact fun h p hp => mem_filter.mpr ⟨hs hp,h p hp⟩

private theorem subset_approx {s P : Finset ℕ} (hs : s ⊆ P) (hp : ∀ p ∈ P, p.Prime)
    (X h : ℕ) :
    |(∑ x ∈ range X, if s ⊆ pairMarks P h x then (1:ℝ) else 0) -
      (X:ℝ)*(∏ p ∈ s, pairDensity h p)| ≤ 2^s.card := by
  let m := ∏ p ∈ s, p
  have hps : ∀ p ∈ s, p.Prime := fun p h => hp p (hs h)
  have hm : 0 < m := Finset.prod_pos (fun p h => (hps p h).pos)
  have he := tally_error hm h X
  have hf := prod_rootCount s hps h
  change rootCount m h=_ at hf
  have hproduct : (∏ p ∈ s, pairDensity h p)=(rootCount m h:ℝ)/m := by
    rw [hf]
    simp [pairDensity,m,prod_div_distrib]
  have hcap : rootCount m h ≤ 2^s.card := by
    rw [hf,← prod_const (s:=s) (b:=(2:ℕ))]
    exact prod_le_prod' (fun p _ => by simp [localCount]; split <;> omega)
  rw [hproduct,mul_div_assoc']
  simp only [marks_iff hs hp]
  rw [sum_boole]
  exact he.trans (by exact_mod_cast hcap)

theorem pairSurvivors_explicit (X h z k : ℕ) :
    ((pairSurvivors X h z).card:ℝ) ≤
      (X+1:ℕ)*((∏ p ∈ oddPrimes z, (1-pairDensity h p)) +
        1/(2:ℝ)^(2*k)*(∏ p ∈ oddPrimes z, (1+2*pairDensity h p))) +
      (2*k+1:ℕ)*((2:ℝ)*((oddPrimes z).card+1))^(2*k) := by
  classical
  let P := oddPrimes z
  have primeP : ∀ p ∈ P, p.Prime := fun p hp => (Nat.mem_primesLE.mp (mem_of_mem_erase hp)).2
  have hsub : pairSurvivors X h z ⊆ (range (X+1)).filter (fun x => pairMarks P h x=∅) := by
    intro x hx
    obtain ⟨hx,hcop⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_range.mpr (by have := (mem_Icc.mp hx).2; omega),?_⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨hz,hp'⟩ := Nat.mem_primesLE.mp (mem_of_mem_erase hp)
    have hcop' := Nat.coprime_prod_left_iff.mp hcop p
      (mem_filter.mpr ⟨mem_range.mpr (by omega), hp'⟩)
    exact (hp'.coprime_iff_not_dvd.mp hcop') hd
  have hu := TruncatedSieve.sift_with_two_residues (range (X+1)) P (pairMarks P h)
    (fun x _ => filter_subset ..) (pairDensity h) (fun p => by unfold pairDensity; positivity)
    (X+1:ℕ) (by positivity) k (fun s hs => subset_approx (mem_powerset.mp hs) primeP (X+1) h)
  rw [sum_boole] at hu
  exact (by exact_mod_cast card_le_card hsub :
    ((pairSurvivors X h z).card:ℝ) ≤ (((range (X+1)).filter (fun x => pairMarks P h x=∅)).card:ℝ)).trans hu


end GreedyPrimeArray.Sieve

namespace GreedyPrimeArray.Sieve

open Finset

private theorem interval_mult_count (a X m : ℕ) (hm : 0 < m) :
    ((Ioc a (a+X)).filter (fun x => m ∣ x)).card = (a+X)/m-a/m := by
  let f := fun j => j*m
  have eqs : (Ioc a (a+X)).filter (fun x => m ∣ x) =
      (Ioc (a/m) ((a+X)/m)).image f := by
    ext x
    constructor
    · intro h
      obtain ⟨hx,hd⟩ := mem_filter.mp h
      obtain ⟨j,rfl⟩ := hd
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
      exact mem_image.mpr ⟨j,mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hm).mpr (by simpa [mul_comm] using hl),
        (Nat.le_div_iff_mul_le hm).mpr (by simpa [mul_comm] using hu)⟩,Nat.mul_comm ..⟩
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hj
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hm).mp hl,
        (Nat.le_div_iff_mul_le hm).mp hu⟩,dvd_mul_left ..⟩
  rw [eqs,card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_right hm h),Nat.card_Ioc]

theorem interval_mult_error (a X m : ℕ) (hm : 0 < m) :
    |(((Ioc a (a+X)).filter (fun x => m ∣ x)).card:ℝ) - (X:ℝ)/m| ≤ 1 := by
  rw [interval_mult_count a X m hm,Nat.cast_sub (Nat.div_le_div_right (by omega))]
  have hA := Nat.mod_add_div a m
  have hB := Nat.mod_add_div (a+X) m
  have hA' : ((a%m:ℕ):ℝ)+(m:ℝ)*(a/m:ℕ)=a := by exact_mod_cast hA
  have hB' : (((a+X)%m:ℕ):ℝ)+(m:ℝ)*((a+X)/m:ℕ)=(a:ℝ)+X := by exact_mod_cast hB
  have ra : ((a%m:ℕ):ℝ) < m := by exact_mod_cast Nat.mod_lt a hm
  have rb : (((a+X)%m:ℕ):ℝ) < m := by exact_mod_cast Nat.mod_lt (a+X) hm
  have da : (0:ℝ) ≤ (a%m:ℕ) := by positivity
  have db : (0:ℝ) ≤ ((a+X)%m:ℕ) := by positivity
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,← le_sub_iff_add_le',div_le_iff₀ mp]
    nlinarith
  · have h : (((a+X)/m:ℕ):ℝ)-(a/m:ℕ)-1 ≤ (X:ℝ)/m := by
      rw [le_div_iff₀ mp]
      nlinarith
    linarith

def intervalMarks (P : Finset ℕ) (x : ℕ) := P.filter fun p => p ∣ x

theorem intervalSurvivors_explicit (a X z k : ℕ) :
    ((intervalSurvivors a X z).card : ℝ) ≤
      (X:ℝ)*((∏ p ∈ oddPrimes z, (1-1/(p:ℝ))) +
        1/(2:ℝ)^(2*k)*(∏ p ∈ oddPrimes z, (1+2*(1/(p:ℝ))))) +
      (2*k+1:ℕ)*((2:ℝ)*((oddPrimes z).card+1))^(2*k) := by
  classical
  let P := oddPrimes z
  have primeP : ∀ p ∈ P, p.Prime := fun p hp => (Nat.mem_primesLE.mp (mem_of_mem_erase hp)).2
  have hsub : intervalSurvivors a X z ⊆ (Ioc a (a+X)).filter (fun x => intervalMarks P x=∅) := by
    intro x hx
    obtain ⟨hx,hcop⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hx,eq_empty_iff_forall_notMem.mpr ?_⟩
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨hz,hp'⟩ := Nat.mem_primesLE.mp (mem_of_mem_erase hp)
    have hcop' := Nat.coprime_prod_left_iff.mp hcop p (mem_filter.mpr ⟨mem_range.mpr (by omega),hp'⟩)
    exact (hp'.coprime_iff_not_dvd.mp hcop') hd
  have hu := TruncatedSieve.sift_with_two_residues (Ioc a (a+X)) P (intervalMarks P)
    (fun x _ => filter_subset ..) (fun p:ℕ => 1/(p:ℝ)) (fun _ => by positivity)
    X (by positivity) k
  have approx : ∀ s ∈ P.powerset, |(∑ x ∈ Ioc a (a+X), if s ⊆ intervalMarks P x then (1:ℝ) else 0)
      - (X:ℝ)*(∏ p ∈ s, 1/(p:ℝ))| ≤ 2^s.card := by
    intro s hs
    have hP := mem_powerset.mp hs
    have hp : ∀ p ∈ s, p.Prime := fun p hh => primeP p (hP hh)
    let m := ∏ p ∈ s, p
    have hm : 0 < m := prod_pos (fun p h => (hp p h).pos)
    have hiff (x : ℕ) : s ⊆ intervalMarks P x ↔ m ∣ x := by
      rw [show m=∏ p ∈ s, p from rfl,prod_dvd_iff_each s hp]
      constructor
      · exact fun h p hh => (mem_filter.mp (h hh)).2
      · exact fun h p hh => mem_filter.mpr ⟨hP hh,h p hh⟩
    simp only [hiff,sum_boole]
    have hprod : (∏ p ∈ s, 1/(p:ℝ))=1/(m:ℝ) := by simp [m]
    rw [hprod,← div_eq_mul_one_div]
    exact (interval_mult_error a X m hm).trans (one_le_pow₀ (by norm_num))
  have bound := hu approx
  rw [sum_boole] at bound
  exact (by exact_mod_cast card_le_card hsub :
    ((intervalSurvivors a X z).card:ℝ) ≤ (((Ioc a (a+X)).filter (fun x => intervalMarks P x=∅)).card:ℝ)).trans bound


end GreedyPrimeArray.Sieve

/-! Dyadic bands for the elementary two-prime sieve. All powers in the
band endpoints and the truncation remainder have integer exponents. -/

namespace GreedyPrimeArray.Bands

open Filter

def endpoint (t : ℕ) := 2^(t^8)
def level (t : ℕ) := 2^(t^6)

theorem endpoint_mono : Monotone endpoint := fun _ _ h =>
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left h _)

theorem exists_band (T X : ℕ) (h : endpoint T ≤ X) :
    ∃ t ≥ T, endpoint t ≤ X ∧ X < endpoint (t+1) := by
  have ex : ∃ t : ℕ, X < endpoint (t+1) := by
    refine ⟨X, (Nat.lt_pow_self (a:=2) (n:=X) (by decide)).trans_le ?_⟩
    apply Nat.pow_le_pow_right (by decide)
    have := Nat.le_self_pow (a:=X+1) (n:=8) (by decide)
    omega
  let n := Nat.find ex
  have hu : X < endpoint (n+1) := Nat.find_spec ex
  have hn : T ≤ n := by
    by_contra! ht
    exact (not_lt_of_ge ((endpoint_mono ht).trans h)) hu
  refine ⟨n,hn,?_,hu⟩
  by_cases hz : n=0
  · rw [hz]
    exact (endpoint_mono (Nat.zero_le T)).trans h
  · have hpred : n-1 < Nat.find ex := by change n-1 < n; omega
    simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)] using le_of_not_gt (Nat.find_min ex hpred)

theorem log_le_band {t X : ℕ} (ht : 1 ≤ t) (hl : endpoint t ≤ X)
    (hu : X < endpoint (t+1)) : Real.log (X:ℝ) ≤ 256*(t:ℝ)^8 := by
  have xp : 0 < X := (Nat.pow_pos (by decide : 0 < 2) : 0 < endpoint t).trans_le hl
  have hh := Real.log_le_log (by exact_mod_cast xp : 0 < (X:ℝ))
    (by exact_mod_cast hu.le : (X:ℝ) ≤ (endpoint (t+1):ℝ))
  simp only [endpoint,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_add,Nat.cast_one] at hh
  have htwo : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have powle : ((t:ℝ)+1)^8 ≤ (2*(t:ℝ))^8 := by gcongr; linarith
  calc
    _ ≤ ((t:ℝ)+1)^8*Real.log 2 := hh
    _ ≤ ((t:ℝ)+1)^8*1 := mul_le_mul_of_nonneg_left htwo (by positivity)
    _ ≤ _ := by nlinarith [powle]

theorem remainder_bound {t X p : ℕ} (ht : 8 ≤ t) (hx : endpoint t ≤ X)
    (hp : p ≤ level t+1) :
    (2*t+1)*(2*(p+1))^(2*t)*2^t ≤ X := by
  have hb : 2*(p+1) ≤ 2^(t^6+3) := by
    rw [pow_add]
    change p ≤ 2^(t^6)+1 at hp
    have hpos := Nat.pow_pos (n:=t^6) (by decide : 0<2)
    omega
  have he : (2*t+1)+(t^6+3)*(2*t)+t ≤ t^8 := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ht
    ring_nf
    omega
  calc
    _ ≤ 2^(2*t+1)*(2^(t^6+3))^(2*t)*2^t := by
      gcongr
      exact (Nat.lt_pow_self (by decide : 1<2)).le
    _ = 2^((2*t+1)+(t^6+3)*(2*t)+t) := by rw [← pow_mul,← pow_add,← pow_add]
    _ ≤ endpoint t := Nat.pow_le_pow_right (by decide) he
    _ ≤ X := hx

theorem small_prime_bound {t X : ℕ} (ht : 8 ≤ t) (hx : endpoint t ≤ X) :
    level t * 2^t ≤ X := by
  have he : t^6+t ≤ t^8 := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ht
    ring_nf
    omega
  change 2^(t^6)*2^t ≤ X
  rw [← pow_add]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) he).trans hx


end GreedyPrimeArray.Bands

namespace GreedyPrimeArray.Sieve

open Filter Finset Bands

/-- The two Euler products at a single level per band. The first estimate
allows a cubic power of the band parameter beyond the natural target decay. -/
def BandEulerBounds : Prop :=
  ∀ᶠ t : ℕ in atTop, ∀ h, 0 < h → h < endpoint (t+1) →
    ((oddPrimes (level t)).prod (fun p => (1:ℝ)-pairDensity h p)) ≤ 1/(t:ℝ)^9 ∧
    ((oddPrimes (level t)).prod (fun p => (1:ℝ)+2*pairDensity h p)) ≤ 2^t

private theorem population_bound (z : ℕ) : (oddPrimes z).card ≤ z+1 := by
  calc
    _ ≤ (range (z+1)).card := by
      apply card_le_card
      intro p hp
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.mem_primesLE.mp (mem_of_mem_erase hp)).1)
    _ = _ := card_range _

theorem eventually_dyadic_errors (eps : ℝ) (he : 0 < eps) :
    ∀ᶠ t : ℕ in atTop,
      (2/(t:ℝ)^9 + 4/(2:ℝ)^t) * (256*(t:ℝ)^8) ≤ eps := by
  have h₁ : Tendsto (fun t:ℕ => 1/(t:ℝ)) atTop (nhds 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h₂ := tendsto_pow_const_div_const_pow_of_one_lt 8 (by norm_num : (1:ℝ)<2)
  have h₃ := (h₁.const_mul 512).add (h₂.const_mul 1024)
  have hsmall := h₃.eventually_lt_const (by simpa using he)
  filter_upwards [hsmall,eventually_ge_atTop (1:ℕ)] with t h ht
  have hp : (t:ℝ) ≠ 0 := by exact_mod_cast (show t≠0 by omega)
  have eq : (2/(t:ℝ)^9 + 4/(2:ℝ)^t) * (256*(t:ℝ)^8) =
      512*(1/(t:ℝ))+1024*((t:ℝ)^8/2^t) := by field_simp; ring
  rw [eq]
  exact h.le

theorem uniformPairs_of_bands (weights : BandEulerBounds) : UniformPairLittleO := by
  intro eps he
  obtain ⟨T,hT⟩ := eventually_atTop.mp (weights.and (eventually_dyadic_errors eps he))
  filter_upwards [eventually_ge_atTop (endpoint (max T 8))] with X hX
  obtain ⟨t,ht,hlo,hhi⟩ := exists_band _ _ hX
  have ht8 : 8 ≤ t := by omega
  have htt := hT t (by omega)
  intro h hh hcap
  obtain ⟨hsign,habs⟩ := htt.1 h hh (hcap.trans_lt hhi)
  let z := level t
  let p := (oddPrimes z).card
  let err : ℝ := (2*t+1:ℕ)*((2:ℝ)*(p+1))^(2*t)
  have h2 : (0:ℝ) < 2^t := by positivity
  have hz : (z:ℝ) ≤ (X:ℝ)/2^t := by
    rw [le_div_iff₀ h2]
    exact_mod_cast small_prime_bound ht8 hlo
  have herr : err ≤ (X:ℝ)/2^t := by
    rw [le_div_iff₀ h2]
    dsimp [err]
    exact_mod_cast remainder_bound ht8 hlo (population_bound z)
  have ht0 : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hx1 : 2 ≤ X := by
    have hb := endpoint_mono (show 1 ≤ t by omega)
    change 2 ≤ endpoint t at hb
    exact hb.trans hlo
  have hx2 : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hre : (1/(2:ℝ)^(2*t)) * (2:ℝ)^t = 1/(2:ℝ)^t := by
    rw [show 2*t=t+t by omega,pow_add]; field_simp
  have hprod := mul_le_mul_of_nonneg_left habs (by positivity : 0 ≤ 1/(2:ℝ)^(2*t))
  rw [hre] at hprod
  have hsift := pairSurvivors_explicit X h z t
  have hpair : ((primePairs X h).card:ℝ) ≤ z + ((pairSurvivors X h z).card:ℝ) := by
    exact_mod_cast primePairs_card_le X h z
  have htot : ((primePairs X h).card:ℝ) ≤ (X:ℝ)*(2/(t:ℝ)^9+4/(2:ℝ)^t) := by
    have ha := add_le_add hsign hprod
    have hu := mul_le_mul_of_nonneg_left ha (by positivity : (0:ℝ) ≤ (X+1:ℕ))
    have hc : (X+1:ℕ) ≤ 2*(X:ℝ) := by push_cast; linarith
    have hv := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 1/(t:ℝ)^9+1/(2:ℝ)^t)
    change _ ≤ (X+1:ℕ)*_ + err at hsift
    calc
      _ ≤ (z:ℝ) + ((pairSurvivors X h z).card:ℝ) := hpair
      _ ≤ ((X:ℝ)/2^t) + (((X+1:ℕ):ℝ)*_ + err) := add_le_add hz hsift
      _ ≤ ((X:ℝ)/2^t) + (2*(X:ℝ)*(1/(t:ℝ)^9+1/(2:ℝ)^t) + ((X:ℝ)/2^t)) :=
        add_le_add_right (add_le_add (hu.trans hv) herr) _
      _ = _ := by ring
  have hp := Real.log_pos (by exact_mod_cast (show 1 < X by omega) : (1:ℝ)<X)
  have hlog := log_le_band (by omega : 1 ≤ t) hlo hhi
  have ha := (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2/(t:ℝ)^9+4/(2:ℝ)^t)).trans htt.2
  unfold primeScale
  rw [← mul_div_assoc,le_div_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_right htot hp.le,
    mul_le_mul_of_nonneg_left ha (by positivity : (0:ℝ) ≤ X)]


end GreedyPrimeArray.Sieve

namespace GreedyPrimeArray.Sieve

open Finset Filter Bands

private theorem sieve_population (z : ℕ) : (oddPrimes z).card ≤ z+1 := by
  calc
    _ ≤ (range (z+1)).card := by
      apply card_le_card
      intro p hp
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.mem_primesLE.mp (mem_of_mem_erase hp)).1)
    _ = _ := card_range _

private theorem band_count {t X n : ℕ} {main tail q : ℝ} (ht : 8 ≤ t)
    (hl : endpoint t ≤ X) (hn : (n:ℝ) ≤ (level t:ℝ) +
      (((X:ℝ)+1)*(main+1/(2:ℝ)^(2*t)*tail) +
        (2*t+1:ℕ)*((2:ℝ)*((oddPrimes (level t)).card+1))^(2*t)))
    (hs : main ≤ q) (ha : tail ≤ 2^t) (hq : 0 ≤ q) :
    (n:ℝ) ≤ (X:ℝ)*(2*q+4/(2:ℝ)^t) := by
  have h2 : (0:ℝ) < 2^t := by positivity
  have hz : (level t:ℝ) ≤ (X:ℝ)/2^t := by
    rw [le_div_iff₀ h2]
    exact_mod_cast small_prime_bound ht hl
  have herr : ((2*t+1:ℕ):ℝ)*((2:ℝ)*((oddPrimes (level t)).card+1))^(2*t) ≤ (X:ℝ)/2^t := by
    rw [le_div_iff₀ h2]
    exact_mod_cast remainder_bound ht hl (sieve_population _)
  have hx : (1:ℝ) ≤ X := by
    exact_mod_cast (Nat.pow_pos (n:=t^8) (by decide : 0<2)).trans_le hl
  have hre : (1/(2:ℝ)^(2*t)) * (2:ℝ)^t = 1/(2:ℝ)^t := by
    rw [show 2*t=t+t by omega,pow_add]; field_simp
  have hprod := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 1/(2:ℝ)^(2*t))
  rw [hre] at hprod
  have hmain := mul_le_mul_of_nonneg_left (add_le_add hs hprod) (by positivity : (0:ℝ) ≤ (X:ℝ)+1)
  have hsize := mul_le_mul_of_nonneg_right (by linarith : (X:ℝ)+1 ≤ 2*X)
    (by positivity : 0 ≤ q+1/(2:ℝ)^t)
  calc
    (n:ℝ) ≤ _ := hn
    _ ≤ (X:ℝ)/2^t + (2*X*(q+1/(2:ℝ)^t) + X/2^t) :=
      add_le_add hz (add_le_add (hmain.trans hsize) herr)
    _ = _ := by ring

theorem interval_count_band {t X : ℕ} (ht : 8 ≤ t) (hl : endpoint t ≤ X)
    {q : ℝ} (hq : 0 ≤ q)
    (hs : (∏ p ∈ oddPrimes (level t), (1-1/(p:ℝ))) ≤ q)
    (ha : (∏ p ∈ oddPrimes (level t), (1+2*(1/(p:ℝ)))) ≤ 2^t) (a : ℕ) :
    ((intervalPrimes a X).card:ℝ) ≤ (X:ℝ)*(2*q+4/(2:ℝ)^t) := by
  apply band_count ht hl _ hs ha hq
  have hprime : ((intervalPrimes a X).card:ℝ) ≤ (level t:ℝ) +
      ((intervalSurvivors a X (level t)).card:ℝ) := by exact_mod_cast intervalPrimes_card_le a X (level t)
  refine hprime.trans (add_le_add_right ((intervalSurvivors_explicit a X (level t) t).trans ?_) _)
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_right (by linarith)
  apply add_nonneg
  · apply prod_nonneg
    intro p hp
    have hpr := (Nat.mem_primesLE.mp (mem_of_mem_erase hp)).2
    have hpos : (1:ℝ) ≤ p := by exact_mod_cast hpr.one_lt.le
    have := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hpos
    linarith
  · positivity

theorem pair_count_band {t X h : ℕ} (ht : 8 ≤ t) (hl : endpoint t ≤ X)
    {q : ℝ} (hq : 0 ≤ q)
    (hs : (∏ p ∈ oddPrimes (level t), (1-pairDensity h p)) ≤ q)
    (ha : (∏ p ∈ oddPrimes (level t), (1+2*pairDensity h p)) ≤ 2^t) :
    ((primePairs X h).card:ℝ) ≤ (X:ℝ)*(2*q+4/(2:ℝ)^t) := by
  apply band_count ht hl _ hs ha hq
  have hprime : ((primePairs X h).card:ℝ) ≤ (level t:ℝ) +
      ((pairSurvivors X h (level t)).card:ℝ) := by exact_mod_cast primePairs_card_le X h (level t)
  exact hprime.trans (add_le_add_right (by simpa using pairSurvivors_explicit X h (level t) t) _)

theorem eventually_exp_small (j : ℕ) :
    ∀ᶠ t : ℕ in atTop, 1/(2:ℝ)^t ≤ 1/(t:ℝ)^j := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt j (by norm_num : (1:ℝ)<2)).eventually_lt_const
    (by norm_num : (0:ℝ)<1)
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with t ht hpos
  have hp : (0:ℝ)<t := by exact_mod_cast hpos
  apply one_div_le_one_div_of_le (by positivity)
  exact le_of_lt (by simpa using (div_lt_iff₀ (by positivity : (0:ℝ)<2^t)).mp ht)


end GreedyPrimeArray.Sieve

namespace GreedyPrimeArray.Sieve

open Finset Filter Bands

def VariablePrimeCounts : Prop := ∃ A : ℝ, 0<A ∧ ∀ᶠ t : ℕ in atTop,
    ∀ X, endpoint t ≤ X → X < endpoint (t+1) →
    (∀ a, ((intervalPrimes a X).card:ℝ) ≤ A*X/(t:ℝ)^6) ∧
    (∀ h, 0<h → h≤X → ((primePairs X h).card:ℝ) ≤ A*X/(t:ℝ)^11)

def VariableEulerBounds : Prop := ∃ C : ℝ, 0<C ∧ ∀ᶠ t : ℕ in atTop,
    (∏ p ∈ oddPrimes (level t), (1-1/(p:ℝ))) ≤ C/(t:ℝ)^6 ∧
    ∀ h, 0<h → h<endpoint (t+1) →
      (∏ p ∈ oddPrimes (level t), (1-pairDensity h p)) ≤ C/(t:ℝ)^11 ∧
      (∏ p ∈ oddPrimes (level t), (1+2*pairDensity h p)) ≤ 2^t

theorem variableCounts_of_euler (hb : VariableEulerBounds) : VariablePrimeCounts := by
  obtain ⟨C,hC,he⟩ := hb
  refine ⟨2*C+4,by positivity,?_⟩
  filter_upwards [he,eventually_exp_small 6,eventually_exp_small 11,eventually_ge_atTop (8:ℕ)]
    with t ⟨hs,hpairs⟩ herr₁ herr₂ ht
  intro X hl hu
  have h1 : 1<endpoint (t+1) := by
    have hh := endpoint_mono (show 1 ≤ t+1 by omega)
    change 2 ≤ _ at hh
    omega
  have ha := (hpairs 1 (by decide) h1).2
  have ha₁ : (∏ p ∈ oddPrimes (level t), (1+2*(1/(p:ℝ)))) ≤ 2^t := by
    apply le_trans ?_ ha
    apply prod_le_prod (fun _ _ => by positivity)
    intro p hp
    have hpr := (Nat.mem_primesLE.mp (mem_of_mem_erase hp)).2
    have hn : (1:ℝ) ≤ (Residues.localCount 1 p:ℝ) := by
      unfold Residues.localCount
      split <;> norm_num
    unfold pairDensity
    gcongr
  constructor
  · intro a
    have hh := interval_count_band ht hl (by positivity : 0≤C/(t:ℝ)^6) hs ha₁ a
    calc
      _ ≤ _ := hh
      _ ≤ (X:ℝ)*(2*(C/(t:ℝ)^6)+4*(1/(t:ℝ)^6)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_eq_mul_one_div (4:ℝ)]
        exact add_le_add_right (mul_le_mul_of_nonneg_left herr₁ (by norm_num)) _
      _ = _ := by ring
  · intro h hh hcap
    obtain ⟨hs₂,ha₂⟩ := hpairs h hh (hcap.trans_lt hu)
    have hb₂ := pair_count_band ht hl (by positivity : 0≤C/(t:ℝ)^11) hs₂ ha₂
    calc
      _ ≤ _ := hb₂
      _ ≤ (X:ℝ)*(2*(C/(t:ℝ)^11)+4*(1/(t:ℝ)^11)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_eq_mul_one_div (4:ℝ)]
        exact add_le_add_right (mul_le_mul_of_nonneg_left herr₂ (by norm_num)) _
      _ = _ := by ring


end GreedyPrimeArray.Sieve

namespace GreedyPrimeArray.Bands

/-- A block of `3s^5` bands of equal width, on a single sieve scale. -/
def blockSize (s : ℕ) := 3*s^5*endpoint (s^2)

theorem block_lower {s : ℕ} (hs : 1 ≤ s) : endpoint (s^2) ≤ blockSize s := by
  have h1 := Nat.pow_pos (n:=5) hs
  unfold blockSize
  nlinarith [Nat.mul_le_mul_right (endpoint (s^2)) (by omega : 1 ≤ 3*s^5)]

theorem block_upper {s : ℕ} (hs : 8 ≤ s) : 4000*blockSize s < endpoint (s^2+1) := by
  have hpow : s^5 ≤ (2^s)^5 := Nat.pow_le_pow_left (Nat.lt_pow_self (by decide)).le _
  have he : 14+s*5+(s^2)^8 < (s^2+1)^8 := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hs
    ring_nf
    omega
  calc
    4000*blockSize s = 12000*s^5*2^((s^2)^8) := by unfold blockSize endpoint; ring
    _ ≤ 2^14*(2^s)^5*2^((s^2)^8) := by gcongr; norm_num
    _ = 2^(14+s*5+(s^2)^8) := by rw [← pow_mul,← pow_add,← pow_add]
    _ < endpoint (s^2+1) := Nat.pow_lt_pow_right (by decide) he

theorem poly_le_block {s : ℕ} (hs : 8 ≤ s) : s^12 ≤ blockSize s := by
  have hpow : s^12 ≤ (2^s)^12 := Nat.pow_le_pow_left (Nat.lt_pow_self (by decide)).le _
  have he : s*12 ≤ (s^2)^8 := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hs
    ring_nf
    omega
  rw [← pow_mul] at hpow
  exact (hpow.trans (Nat.pow_le_pow_right (by decide : 0<2) he)).trans (block_lower (by omega))

theorem aux_block_comparisons {A D B c s n w : ℝ} (hs : 1 ≤ s) (hn : s^12 ≤ n)
    (hsize : 3*s^5*w=n) (hc : 0<c)
    (hwidth : 9*D < s) (hgap : 256*(D+B)<c*s)
    (_hD : 0≤D) (_hB : 0≤B) (hu : A≤D*(n/s^12)) :
    3*A<w ∧ A+(s^5)^2*(B*n/s^22)<s^5*(c*n/(256*s^16)) := by
  have hp : 0<s := by linarith
  have hN : 0<n := (pow_pos hp 12).trans_le hn
  have h7 : s ≤ s^7 := by simpa using (pow_le_pow_right₀ hs (by decide : 1≤7))
  have hD' : 9*D<s^7 := hwidth.trans_le h7
  have hW : 9*D*n<s^7*n := mul_lt_mul_of_pos_right hD' hN
  have hG : (256*(D+B))*n<c*s*n := mul_lt_mul_of_pos_right hgap hN
  constructor
  · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 3))
    field_simp
    nlinarith [show s^7*n = 3*s^12*w by rw [← hsize]; ring]
  · apply lt_of_le_of_lt (add_le_add_left hu _)
    have hident : D*(n/s^12)+(s^5)^2*(B*n/s^22)=(D+B)*n/s^12 := by field_simp
    rw [hident]
    have hident' : s^5*(c*n/(256*s^16))=c*s*n/(256*s^12) := by field_simp
    rw [hident']
    calc
      (D+B)*n/s^12 = (256*(D+B)*n)/(256*s^12) := by ring
      _ < _ := div_lt_div_of_pos_right hG (by positivity)


end GreedyPrimeArray.Bands

namespace GreedyPrimeArray

open Finset Filter Bands OMA.S_oeis_a117351

theorem no_even_tail_of_variable_counts (counts : Sieve.VariablePrimeCounts) (start : ℕ) :
    ¬∀ r ≥ start, firstSum canonical r%2=0 := by
  classical
  intro tail
  let R := max start 3
  have hR : 3 ≤ R := le_max_right _ _
  have hev : ∀ r ≥ R, firstSum canonical r%2=0 := fun r hr => tail r ((le_max_left _ _).trans hr)
  obtain ⟨A,hA,hcounts⟩ := counts
  obtain ⟨T,hT⟩ := eventually_atTop.mp hcounts
  obtain ⟨c,hc,hlow⟩ := lowerTranslateBound
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hlow
  let D : ℝ := 8000*A+2*R+3
  let B : ℝ := 1010*A
  let cap := (range R).sup fun i => canonical i 0
  obtain ⟨S,hS⟩ := exists_nat_gt (max (9*D) (256*(D+B)/c))
  let s := max S (max T (max N₀ (max (cap+1) (max R 10))))
  have hsS : S ≤ s := le_max_left _ _
  have hsrest : max T (max N₀ (max (cap+1) (max R 10))) ≤ s := le_max_right _ _
  have hs : 8 ≤ s := by omega
  have hs0 : 0<s := by omega
  have hs1 : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hs₁' : 9*D < (s:ℝ) := (lt_of_le_of_lt (le_max_left _ _) hS).trans_le (by exact_mod_cast hsS)
  have hs₂' : 256*(D+B) < c*(s:ℝ) := by
    have hg := (lt_of_le_of_lt (le_max_right _ _) hS).trans_le (by exact_mod_cast hsS : (S:ℝ) ≤ s)
    simpa [mul_comm] using (div_lt_iff₀ hc).mp hg
  let t := s^2
  let N := blockSize s
  let w := endpoint t
  have hst : s ≤ t := Nat.le_self_pow (by decide : 2≠0) s
  have hsN : s ≤ N := (Nat.le_self_pow (by decide : 12≠0) s).trans (poly_le_block hs)
  have hpoly : (s:ℝ)^12 ≤ N := by exact_mod_cast poly_le_block hs
  have hsize : 3*s^5*w = N := rfl
  have hsizeR : (3:ℝ)*(s:ℝ)^5*w = N := by exact_mod_cast hsize
  have hNpos : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hlo : endpoint t ≤ N := block_lower (by omega)
  have hhi : 4000*N < endpoint (t+1) := block_upper hs
  have hRN : R ≤ N := by omega
  have hcap : cap<N := by omega
  have hTt := hT t (by omega)
  let u : ℝ := 4000*A*N/(s:ℝ)^12
  let d : ℝ := 2*u+2*R+3
  have hwin : ∀ a, ((Sieve.intervalPrimes a (4000*N)).card:ℝ) ≤ u := by
    intro a
    have hh := (hTt (4000*N) (by omega) hhi).1 a
    convert hh using 1; push_cast; dsimp [u,t]; push_cast; ring
  have hrows : RowBounds canonical N d := profile_from_window hR hRN hev hwin
  have hu : d ≤ D*((N:ℝ)/(s:ℝ)^12) := by
    have hratio : (1:ℝ) ≤ (N:ℝ)/(s:ℝ)^12 := (le_div_iff₀ (by positivity)).mpr (by simpa using hpoly)
    have ha := mul_le_mul_of_nonneg_left hratio (by positivity : (0:ℝ) ≤ 2*(R:ℝ)+3)
    calc
      d = 8000*A*((N:ℝ)/(s:ℝ)^12)+(2*(R:ℝ)+3)*1 := by dsimp [d,u]; ring
      _ ≤ 8000*A*((N:ℝ)/(s:ℝ)^12)+(2*(R:ℝ)+3)*((N:ℝ)/(s:ℝ)^12) := add_le_add_right ha _
      _ = _ := by dsimp [D]; ring
  let b : ℝ := B*N/(s:ℝ)^22
  let l : ℝ := c*N/(256*(s:ℝ)^16)
  have hcomp := aux_block_comparisons hs1 hpoly hsizeR hc hs₁' hs₂'
    (by dsimp [D]; positivity) (by dsimp [B]; positivity) hu
  apply impossible_finite_family hR hRN hsize (by omega)
    (Nat.pow_pos (by decide : 0<2)) (Nat.pow_pos hs0) hev hcap hrows hcomp.1 (l:=l) (b:=b)
  · intro p hp hbound
    have hh := hN₀ N (by omega) p hp hbound
    apply le_trans _ hh
    have hlog := log_le_band (t:=t) (by omega) hlo (by omega)
    have ht' : (256:ℝ)*(t:ℝ)^8=256*(s:ℝ)^16 := by dsimp [t]; push_cast; ring
    rw [ht'] at hlog
    have hlogpos := Real.log_pos (by exact_mod_cast (show 1<N by omega) : (1:ℝ)<N)
    dsimp [l,primeScale]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) hlogpos hlog
  · intro p q hpq hq
    have hpairs := (hTt (1010*N) (by omega) (by omega)).2 (q-p) (by omega) (by omega)
    have hsub : (((primeTranslates N p) ∩ (primeTranslates N q)).card:ℝ) ≤
        (Sieve.primePairs (1010*N) (q-p)).card := by exact_mod_cast intersect_card_le_prime_pairs hpq hq
    apply hsub.trans
    apply hpairs.trans_eq
    simp only [b,B,t,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    ring
  · dsimp [b,B]; positivity
  · simpa [b,l] using hcomp.2

theorem permutation_of_variable_euler (he : Sieve.VariableEulerBounds) :
    type_of% @OMA.S_oeis_a117351.main :=
  ⟨canonical,canonical_is_greedy,permutation_of_even_tail_impossible canonical_is_greedy
    (no_even_tail_of_variable_counts (Sieve.variableCounts_of_euler he))⟩


end GreedyPrimeArray

namespace GreedyPrimeArray.MertensBandBounds

open Finset Filter
open scoped Topology BigOperators
open GreedyPrimeArray.EulerBounds

noncomputable section

def bandZ (t : ℕ) : ℕ := 2 ^ (t ^ 6)
def bandCutoff (t : ℕ) : ℕ := t ^ 100
def bandHeight (t : ℕ) : ℕ := 2 ^ ((t + 1) ^ 8)

/-- The two band consequences of the lower and upper finite Mertens
estimates.  The separate `Mertens` module proves these from its raw
logarithmic estimates; keeping this interface parametric makes the final
sieve assembly independent of the constants used there. -/
structure MertensBandHypotheses : Prop where
  lower : ∀ᶠ t : ℕ in atTop,
    oneDensity (oddPrimesLE (bandZ t)) ≤ 9 / (t : ℝ) ^ 6
  upper :
    (∀ᶠ t : ℕ in atTop,
      mertensProduct (oddPrimesLE (bandCutoff t)) ≤ (t : ℝ)) ∧
    (∀ᶠ t : ℕ in atTop,
      mertensProduct (oddPrimesLE (bandZ t)) ^ 6 ≤ (2 : ℝ) ^ t)

theorem eventual_lower_of_log_mertens
    (hlower : ∀ z : ℕ, 2 ≤ z →
      Real.log (z + 1) / 6 ≤ mertensProduct (oddPrimesLE z)) :
    ∀ᶠ t : ℕ in atTop,
      oneDensity (oddPrimesLE (bandZ t)) ≤ 9 / (t : ℝ) ^ 6 := by
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
  have htR : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hz : 2 ≤ bandZ t := by
    rw [bandZ]
    exact Nat.one_lt_pow (by
      have : 0 < t ^ 6 := pow_pos (by omega) 6
      omega) (by norm_num)
  have hzpos : (0 : ℝ) < bandZ t := by positivity
  have hlogpos : 0 < Real.log ((bandZ t : ℝ) + 1) :=
    Real.log_pos (by linarith [hzpos])
  have hlogmono : Real.log (bandZ t : ℝ) ≤
      Real.log ((bandZ t : ℝ) + 1) := by
    apply Real.log_le_log hzpos
    linarith
  have hlogeq : Real.log (bandZ t : ℝ) =
      (t : ℝ) ^ 6 * Real.log 2 := by
    simp [bandZ, Real.log_pow]
  have hl2 : (2 / 3 : ℝ) < Real.log 2 :=
    (by norm_num : (2 / 3 : ℝ) < 0.6931471803).trans Real.log_two_gt_d9
  have hnatural := oneDensity_le_six_div_log_of_lower (bandZ t)
    hlogpos (hlower _ hz)
  calc
    oneDensity (oddPrimesLE (bandZ t)) ≤
        6 / Real.log ((bandZ t : ℝ) + 1) := hnatural
    _ ≤ 6 / ((t : ℝ) ^ 6 * Real.log 2) := by
      apply div_le_div_of_nonneg_left (by norm_num)
        (mul_pos (pow_pos htR 6) (Real.log_pos (by norm_num)))
      linarith [hlogmono, hlogeq]
    _ ≤ 9 / (t : ℝ) ^ 6 := by
      have ht6 : 0 < (t : ℝ) ^ 6 := pow_pos htR 6
      have hl2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      field_simp
      nlinarith

theorem eventual_upper_of_poly_mertens
    (hupper : ∀ z : ℕ, 3 ≤ z →
      mertensProduct (oddPrimesLE z) ≤ 2 * (1 + Real.log z) ^ 6) :
    (∀ᶠ t : ℕ in atTop,
      mertensProduct (oddPrimesLE (bandCutoff t)) ≤ (t : ℝ)) ∧
    (∀ᶠ t : ℕ in atTop,
      mertensProduct (oddPrimesLE (bandZ t)) ^ 6 ≤ (2 : ℝ) ^ t) := by
  have hlogO := (Real.isLittleO_pow_log_id_atTop (n := 6)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlogBound := hlogO.bound
    (show (0 : ℝ) < 1 / (2 * 101 ^ 6) by positivity)
  have hlogLarge := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop (1 : ℝ))
  have hexpO := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 216
    (show (1 : ℝ) < 2 by norm_num)
  have hexpBound := hexpO.bound (show (0 : ℝ) < 1 / 128 ^ 6 by positivity)
  constructor
  · filter_upwards [eventually_ge_atTop (3 : ℕ), hlogBound, hlogLarge]
      with t ht hsmall hlog
    have ht0 : (0 : ℝ) < t := by positivity
    have hlog0 : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ t by omega))
    change 1 ≤ Real.log (t : ℝ) at hlog
    have hsmall' : Real.log (t : ℝ) ^ 6 ≤
        (1 / (2 * 101 ^ 6)) * (t : ℝ) := by
      simpa [Real.norm_eq_abs, abs_pow, abs_of_nonneg hlog0,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ t)] using hsmall
    have hz : 3 ≤ bandCutoff t := by
      rw [bandCutoff]
      exact ht.trans (Nat.le_self_pow (a := t) (n := 100) (by norm_num))
    have hu := hupper (bandCutoff t) hz
    have hlogcut : Real.log (bandCutoff t : ℝ) =
        100 * Real.log (t : ℝ) := by simp [bandCutoff, Real.log_pow]
    calc
      mertensProduct (oddPrimesLE (bandCutoff t)) ≤
          2 * (1 + Real.log (bandCutoff t)) ^ 6 := hu
      _ = 2 * (1 + 100 * Real.log (t : ℝ)) ^ 6 := by rw [hlogcut]
      _ ≤ 2 * (101 * Real.log (t : ℝ)) ^ 6 := by
        gcongr
        linarith
      _ ≤ (t : ℝ) := by
        rw [mul_pow]
        nlinarith [show (0 : ℝ) < 2 * 101 ^ 6 by positivity]
  · filter_upwards [eventually_ge_atTop (2 : ℕ), hexpBound] with t ht hsmall
    have ht0 : (0 : ℝ) < t := by positivity
    have hsmall' : (t : ℝ) ^ 216 ≤ (1 / 128 ^ 6) * (2 : ℝ) ^ t := by
      simpa [Real.norm_eq_abs, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (t : ℝ)),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ t)] using hsmall
    have hz : 3 ≤ bandZ t := by
      rw [bandZ]
      have he : 2 ≤ t ^ 6 := ht.trans
        (Nat.le_self_pow (a := t) (n := 6) (by norm_num))
      have : 2 ^ 2 ≤ 2 ^ (t ^ 6) := Nat.pow_le_pow_right (by norm_num) he
      omega
    have hu := hupper (bandZ t) hz
    have hlogz : Real.log (bandZ t : ℝ) =
        (t : ℝ) ^ 6 * Real.log 2 := by simp [bandZ, Real.log_pow]
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hM0 : 0 ≤ mertensProduct (oddPrimesLE (bandZ t)) := by
      rw [mertensProduct]
      exact prod_nonneg fun p hp =>
        (oneFactor_pos (prime_of_mem_oddPrimesLE hp).one_lt).le
    have hM : mertensProduct (oddPrimesLE (bandZ t)) ≤
        2 * (2 * (t : ℝ) ^ 6) ^ 6 := by
      calc
        mertensProduct (oddPrimesLE (bandZ t)) ≤
            2 * (1 + Real.log (bandZ t)) ^ 6 := hu
        _ ≤ 2 * (2 * (t : ℝ) ^ 6) ^ 6 := by
          gcongr
          rw [hlogz]
          have ht6 : (1 : ℝ) ≤ t ^ 6 := by
            exact_mod_cast (Nat.one_le_pow 6 t (by omega))
          nlinarith [mul_le_mul_of_nonneg_left hlog2 (by positivity : (0 : ℝ) ≤ t ^ 6)]
    calc
      mertensProduct (oddPrimesLE (bandZ t)) ^ 6 ≤
          (2 * (2 * (t : ℝ) ^ 6) ^ 6) ^ 6 := pow_le_pow_left₀ hM0 hM 6
      _ = 128 ^ 6 * (t : ℝ) ^ 216 := by ring
      _ ≤ (2 : ℝ) ^ t := by
        nlinarith [show (0 : ℝ) < 128 ^ 6 by positivity]

def BandEulerBounds : Prop :=
  ∀ᶠ t : ℕ in atTop, ∀ h : ℕ, 0 < h → h < bandHeight t →
    pairDensity (oddPrimesLE (bandZ t)) h ≤ 1 / (t : ℝ) ^ 9 ∧
    simpleUnsignedProduct (oddPrimesLE (bandZ t)) h ≤ (2 : ℝ) ^ t

def VariableBandEulerBounds : Prop :=
  ∀ᶠ t : ℕ in atTop,
    oneDensity (oddPrimesLE (bandZ t)) ≤ 243 / (t : ℝ) ^ 6 ∧
    ∀ h : ℕ, 0 < h → h < bandHeight t →
      pairDensity (oddPrimesLE (bandZ t)) h ≤ 243 / (t : ℝ) ^ 11 ∧
      simpleUnsignedProduct (oddPrimesLE (bandZ t)) h ≤ (2 : ℝ) ^ t

private lemma cutoff_growth {t : ℕ} (ht : 2 ≤ t) :
    2 * (t + 1) ^ 8 ≤ t ^ 100 := by
  have hsq : t + 1 ≤ t ^ 2 := by nlinarith
  have h8 := Nat.pow_le_pow_left hsq 8
  have h16 : (t + 1) ^ 8 ≤ t ^ 16 := by
    calc
      (t + 1) ^ 8 ≤ (t ^ 2) ^ 8 := h8
      _ = t ^ 16 := by ring
  have h17 : 2 * t ^ 16 ≤ t ^ 17 := by
    calc
      2 * t ^ 16 ≤ t * t ^ 16 := Nat.mul_le_mul_right _ ht
      _ = t ^ 17 := by ring
  exact (Nat.mul_le_mul_left 2 h16).trans <|
    h17.trans (Nat.pow_le_pow_right (by omega) (by omega))

private lemma large_card_le_bandExponent {t h : ℕ} (hh : 0 < h)
    (hheight : h < bandHeight t) :
    ((oddPrimesLE (bandZ t)).filter
      (fun p => p ∣ h ∧ bandCutoff t < p)).card ≤ (t + 1) ^ 8 := by
  have hcardAll : ((oddPrimesLE (bandZ t)).filter (fun p => p ∣ h)).card ≤
      h.primeFactors.card :=
    card_divisor_primes_le _ hh.ne' (fun _ hp => prime_of_mem_oddPrimesLE hp)
  have hsubset : (oddPrimesLE (bandZ t)).filter
      (fun p => p ∣ h ∧ bandCutoff t < p) ⊆
      (oddPrimesLE (bandZ t)).filter (fun p => p ∣ h) := by
    intro p hp
    simp only [mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1⟩
  have hlarge : ((oddPrimesLE (bandZ t)).filter
      (fun p => p ∣ h ∧ bandCutoff t < p)).card ≤ h.primeFactors.card :=
    (card_le_card hsubset).trans hcardAll
  have hpows : 2 ^ h.primeFactors.card < 2 ^ ((t + 1) ^ 8) :=
    (two_pow_card_primeFactors_le hh).trans_lt hheight
  exact hlarge.trans ((Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpows).le

private lemma largeCorrection_le_three {t h : ℕ} (ht : 2 ≤ t)
    (hh : 0 < h) (hheight : h < bandHeight t) :
    largeDivisorCorrection (oddPrimesLE (bandZ t)) h (bandCutoff t) ≤ 3 := by
  have hcut : 0 < bandCutoff t := by simp [bandCutoff]; positivity
  have hbase := largeDivisorCorrection_le_exp
    (oddPrimesLE (bandZ t)) h (bandCutoff t)
    (fun _ hp => prime_of_mem_oddPrimesLE hp) hcut
  have hcard := large_card_le_bandExponent hh hheight
  have hgrowth := cutoff_growth ht
  have hratio :
      2 * (((oddPrimesLE (bandZ t)).filter
        (fun p => p ∣ h ∧ bandCutoff t < p)).card : ℝ) /
          (bandCutoff t : ℝ) ≤ 1 := by
    apply (div_le_iff₀ (by exact_mod_cast hcut)).2
    have hn : (2 * ((oddPrimesLE (bandZ t)).filter
        (fun p => p ∣ h ∧ bandCutoff t < p)).card : ℕ) ≤ t ^ 100 := by
      exact (Nat.mul_le_mul_left 2 hcard).trans hgrowth
    norm_num [bandCutoff]
    exact_mod_cast hn
  calc
    largeDivisorCorrection (oddPrimesLE (bandZ t)) h (bandCutoff t) ≤
        Real.exp (2 * (((oddPrimesLE (bandZ t)).filter
          (fun p => p ∣ h ∧ bandCutoff t < p)).card : ℝ) /
            (bandCutoff t : ℝ)) := hbase
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hratio
    _ ≤ 3 := Real.exp_one_lt_three.le

private lemma correction_le_three_mul {t h : ℕ} (ht : 2 ≤ t)
    (hh : 0 < h) (hheight : h < bandHeight t)
    (hsmall : mertensProduct (oddPrimesLE (bandCutoff t)) ≤ (t : ℝ)) :
    divisorCorrection (oddPrimesLE (bandZ t)) h ≤ 3 * t := by
  rw [divisorCorrection_eq_small_mul_large]
  have hs := smallDivisorCorrection_le_mertens_cutoff
    (oddPrimesLE (bandZ t)) h (bandCutoff t)
    (fun _ hp => prime_of_mem_oddPrimesLE hp)
    (fun _ hp => ne_two_of_mem_oddPrimesLE hp)
  have hl := largeCorrection_le_three ht hh hheight
  have hlarge0 : 0 ≤ largeDivisorCorrection
      (oddPrimesLE (bandZ t)) h (bandCutoff t) := by
    rw [largeDivisorCorrection]
    exact prod_nonneg fun p hp =>
      (oneFactor_pos (prime_of_mem_oddPrimesLE (mem_filter.mp hp).1).one_lt).le
  have hmertens0 : (0 : ℝ) ≤ mertensProduct
      (oddPrimesLE (bandCutoff t)) := by
    rw [mertensProduct]
    exact prod_nonneg fun p hp =>
      (oneFactor_pos (prime_of_mem_oddPrimesLE hp).one_lt).le
  exact (mul_le_mul hs hl
    hlarge0 hmertens0).trans (by nlinarith [hsmall])

theorem bandEulerBounds_of_mertens (hm : MertensBandHypotheses) :
    BandEulerBounds := by
  filter_upwards [eventually_ge_atTop 243, hm.lower, hm.upper.1, hm.upper.2]
    with t ht hdensity hsmall hunsigned
  intro h hh hheight
  have hcorr := correction_le_three_mul (by omega) hh hheight hsmall
  have hpair := oddPrimes_pairDensity_bound (bandZ t) h
  have hdensity0 : 0 ≤ oneDensity (oddPrimesLE (bandZ t)) := by
    rw [oneDensity]
    apply prod_nonneg
    intro p hp
    have hp1 : (1 : ℝ) < p := by
      exact_mod_cast (prime_of_mem_oddPrimesLE hp).one_lt
    have : (p : ℝ)⁻¹ < 1 := by
      rw [inv_eq_one_div]
      exact (div_lt_one (by positivity)).2 hp1
    linarith
  have hcorr0 : 0 ≤ divisorCorrection (oddPrimesLE (bandZ t)) h := by
    rw [divisorCorrection]
    exact prod_nonneg fun p hp =>
      (oneFactor_pos (prime_of_mem_oddPrimesLE (mem_filter.mp hp).1).one_lt).le
  constructor
  · calc
      pairDensity (oddPrimesLE (bandZ t)) h ≤
          oneDensity (oddPrimesLE (bandZ t)) ^ 2 *
            divisorCorrection (oddPrimesLE (bandZ t)) h := hpair
      _ ≤ (9 / (t : ℝ) ^ 6) ^ 2 * (3 * t) := by
        exact mul_le_mul (pow_le_pow_left₀ hdensity0 hdensity 2) hcorr
          hcorr0 (sq_nonneg _)
      _ ≤ 1 / (t : ℝ) ^ 9 := by
        have ht0 : (0 : ℝ) < t := by positivity
        have htR : (243 : ℝ) ≤ t := by exact_mod_cast ht
        have htSq : (243 : ℝ) ≤ t ^ 2 := by nlinarith [sq_nonneg ((t : ℝ) - 1)]
        field_simp
        nlinarith
  · exact (simpleUnsignedProduct_le_mertensProduct_six
      (oddPrimesLE (bandZ t)) h
      (fun _ hp => prime_of_mem_oddPrimesLE hp)
      (fun _ hp => ne_two_of_mem_oddPrimesLE hp)).trans hunsigned

theorem variableBandEulerBounds_of_mertens (hm : MertensBandHypotheses) :
    VariableBandEulerBounds := by
  filter_upwards [eventually_ge_atTop 2, hm.lower, hm.upper.1, hm.upper.2]
    with t ht hdensity hsmall hunsigned
  constructor
  · exact hdensity.trans (by
      have ht0 : (0 : ℝ) < t := by positivity
      apply div_le_div_of_nonneg_right (by norm_num) (by positivity))
  intro h hh hheight
  have hcorr := correction_le_three_mul ht hh hheight hsmall
  have hpair := oddPrimes_pairDensity_bound (bandZ t) h
  have hdensity0 : 0 ≤ oneDensity (oddPrimesLE (bandZ t)) := by
    rw [oneDensity]
    apply prod_nonneg
    intro p hp
    have hp1 : (1 : ℝ) < p := by
      exact_mod_cast (prime_of_mem_oddPrimesLE hp).one_lt
    have : (p : ℝ)⁻¹ < 1 := by
      rw [inv_eq_one_div]
      exact (div_lt_one (by positivity)).2 hp1
    linarith
  have hcorr0 : 0 ≤ divisorCorrection (oddPrimesLE (bandZ t)) h := by
    rw [divisorCorrection]
    exact prod_nonneg fun p hp =>
      (oneFactor_pos (prime_of_mem_oddPrimesLE (mem_filter.mp hp).1).one_lt).le
  constructor
  · calc
      pairDensity (oddPrimesLE (bandZ t)) h ≤
          oneDensity (oddPrimesLE (bandZ t)) ^ 2 *
            divisorCorrection (oddPrimesLE (bandZ t)) h := hpair
      _ ≤ (9 / (t : ℝ) ^ 6) ^ 2 * (3 * t) :=
        mul_le_mul (pow_le_pow_left₀ hdensity0 hdensity 2) hcorr
          hcorr0 (sq_nonneg _)
      _ = 243 / (t : ℝ) ^ 11 := by
        have ht0 : (0 : ℝ) < t := by positivity
        field_simp
        ring
  · exact (simpleUnsignedProduct_le_mertensProduct_six
      (oddPrimesLE (bandZ t)) h
      (fun _ hp => prime_of_mem_oddPrimesLE hp)
      (fun _ hp => ne_two_of_mem_oddPrimesLE hp)).trans hunsigned

end

end GreedyPrimeArray.MertensBandBounds

namespace GreedyPrimeArray.Sieve

open Finset Filter Bands

private theorem local_nu (h p : ℕ) : (Residues.localCount h p:ℝ)=EulerBounds.pairNu h p := by
  unfold Residues.localCount EulerBounds.pairNu
  split <;> norm_num

theorem variableEuler_of_mertens (hM : MertensBandBounds.MertensBandHypotheses) :
    VariableEulerBounds := by
  refine ⟨243,by norm_num,?_⟩
  filter_upwards [MertensBandBounds.variableBandEulerBounds_of_mertens hM] with t h
  obtain ⟨hs,hp⟩ := h
  refine ⟨by simpa [EulerBounds.oneDensity,EulerBounds.oddPrimesLE,MertensBandBounds.bandZ,oddPrimes,level,one_div] using hs,?_⟩
  intro k hk hcap
  have hh := hp k hk hcap
  simpa only [EulerBounds.pairDensity,EulerBounds.simpleUnsignedProduct,
    pairDensity,local_nu,mul_div_assoc,EulerBounds.oddPrimesLE,MertensBandBounds.bandZ,oddPrimes,level] using hh

theorem pairEuler_of_mertens (hM : MertensBandBounds.MertensBandHypotheses) :
    BandEulerBounds := by
  filter_upwards [GreedyPrimeArray.MertensBandBounds.bandEulerBounds_of_mertens hM] with t h
  intro k hk hcap
  simpa only [EulerBounds.pairDensity,EulerBounds.simpleUnsignedProduct,
    pairDensity,local_nu,mul_div_assoc,EulerBounds.oddPrimesLE,MertensBandBounds.bandZ,oddPrimes,level] using h k hk hcap


end GreedyPrimeArray.Sieve

/-!
# A117351 is a permutation of the positive integers

Credit: @mariebks

The desk's prior contributions on existence and even coverage include board
note 649034 and pull request 152098. This proof builds the array directly
and supplies a counting contradiction for the remaining odd case.

The proof constructs the greedy array. An omitted odd integer would force
the first-column partial sums eventually to be even. Such a tail yields
many distinct prime translates in a set of even values already used away
from the first column. A finite two-residue sieve and a Chebyshev lower
bound give incompatible upper and lower counts. Even integers are covered
by a separate elementary argument.
-/

theorem OMA.rootSolution_oeis_a117351 : type_of% @OMA.S_oeis_a117351.main := by
  apply GreedyPrimeArray.permutation_of_variable_euler
  apply GreedyPrimeArray.Sieve.variableEuler_of_mertens
  exact ⟨GreedyPrimeArray.MertensBandBounds.eventual_lower_of_log_mertens
    GreedyPrimeArray.Mertens.log_div_six_le_mertens_odd,
    GreedyPrimeArray.MertensBandBounds.eventual_upper_of_poly_mertens
    GreedyPrimeArray.Mertens.mertens_odd_le_two_mul_log_pow_six⟩


/-! Step proof (proverF2s for @YevhenDiachenko0). The greedy array is unique: each entry is the least
eligible value, and eligibility at a cell only reads cells of smaller position. -/
namespace F2sA117351
open OMA.S_oeis_a117351 Finset GreedyPrimeArray

theorem greedy_unique {A B : ℕ → ℕ → ℕ} (gA : Greedy A) (gB : Greedy B) : A = B := by
  suffices h : ∀ p r c, position r c = p → A r c = B r c by
    funext r c
    exact h _ r c rfl
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro r c hp
    have prev : ∀ i j, position i j < position r c → A i j = B i j :=
      fun i j hij => ih _ (hp ▸ hij) i j rfl
    have hrow : (range c).sum (A r) = (range c).sum (B r) :=
      sum_congr rfl fun j hj => prev r j (earlier_diagonal (by simp only [Finset.mem_range] at hj; omega))
    have hcol : (range r).sum (fun i => A i c) = (range r).sum (fun i => B i c) :=
      sum_congr rfl fun i hi => prev i c (earlier_diagonal (by simp only [Finset.mem_range] at hi; omega))
    have hset : {m | Eligible A r c m} = {m | Eligible B r c m} := by
      ext m
      simp only [Set.mem_ofPred_eq, Eligible, hrow, hcol]
      constructor
      · rintro ⟨h0, hu, hr, hc⟩
        exact ⟨h0, fun i j hij => by rw [← prev i j hij]; exact hu i j hij, hr, hc⟩
      · rintro ⟨h0, hu, hr, hc⟩
        exact ⟨h0, fun i j hij => by rw [prev i j hij]; exact hu i j hij, hr, hc⟩
    have gA' := gA r c
    rw [hset] at gA'
    exact gA'.unique (gB r c)

end F2sA117351

theorem OMA.solution : OMA.R_oeis_a117351_R1.H1 := by
  intro A g _ m hm _
  obtain ⟨A0, g0, hu⟩ := OMA.rootSolution_oeis_a117351
  obtain ⟨p, hp, _⟩ := hu m hm
  have hAA : A = A0 := F2sA117351.greedy_unique g g0
  refine ⟨p.1, p.2, ?_⟩
  rw [hAA]
  exact hp
