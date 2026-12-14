/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Marcus Buffett (upstream commit 93ae83b2796471780e46a1a8aa66ec3dc39f8072).
Proof from @marcusbuffett (PR #121123, commit 52794fb51ecb7b8c9268120547d1aecb14f76f17).
Source: https://github.com/lefttosolve2/open-math-agents/blob/52794fb51ecb7b8c9268120547d1aecb14f76f17/proofs/arxiv-2606.26440.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_arxiv_2606_26440

open Polynomial Filter
open scoped BigOperators
open OMA.S_arxiv_2606_26440

variable {F : Type*} [Field F]

private def rescale (d : F) (m : ℕ) (v : Fin n → F) : Fin n → F :=
  fun i => v i * d ^ (m - (i : ℕ))

private noncomputable def rescaleEquiv {d : F} (hd : d ≠ 0) (m : ℕ) : (Fin n → F) ≃ (Fin n → F) where
  toFun := rescale d m
  invFun := rescale d⁻¹ m
  left_inv v := by ext i; simp [rescale, inv_pow, pow_ne_zero _ hd]
  right_inv v := by ext i; simp [rescale, inv_pow, pow_ne_zero _ hd]

private theorem monicDegree (v : Fin n → F) : (monicPolynomial n v).natDegree = n := by
  classical
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    simp [monicPolynomial, coeff_X_pow, ne_of_gt hm, hm.le]
  · simp [monicPolynomial, coeff_X_pow]

private theorem scaleMonic (d : F) (v : Fin n → F) :
    monicPolynomial n (rescale d n v) = (monicPolynomial n v).scaleRoots d := by
  classical
  ext i
  by_cases hi : i < n
  · rw [coeff_scaleRoots, monicDegree]
    simp [monicPolynomial, hi,
      coeff_X_pow, Nat.ne_of_lt hi, rescale]
  · have hn := Nat.le_of_not_gt hi
    rcases hn.eq_or_lt with rfl | hn
    · rw [coeff_scaleRoots, monicDegree]
      simp [monicPolynomial, coeff_X_pow]
    · rw [coeff_scaleRoots, monicDegree]
      simp [monicPolynomial, coeff_X_pow, ne_of_gt hn, hn.le]

open scoped Classical in
private theorem scaleNumerator (d : F) (hn : 0 < n) (a : Fin n → F) :
    let A := ofFn n a
    ofFn n (rescale d (n - 1) a) = C (d ^ (n - 1 - A.natDegree)) * A.scaleRoots d := by
  classical
  dsimp
  ext i
  rw [coeff_C_mul, coeff_scaleRoots]
  by_cases hA : i ≤ (ofFn n a).natDegree
  · have hDeg := ofFn_natDegree_lt hn a
    have hi : i < n := by omega
    rw [ofFn_coeff_eq_val_of_lt _ hi, ofFn_coeff_eq_val_of_lt _ hi]
    simp only [rescale]
    have he : n - 1 - i = ((ofFn n a).natDegree - i) + (n - 1 - (ofFn n a).natDegree) := by omega
    rw [he, pow_add]
    ring
  · have hz := coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hA)
    rw [hz, zero_mul, mul_zero]
    by_cases hi : i < n
    · rw [ofFn_coeff_eq_val_of_lt _ hi]
      rw [ofFn_coeff_eq_val_of_lt _ hi] at hz
      simp [rescale, hz]
    · exact ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hi)

private theorem scaleIrreducible (d : F) (hd : d ≠ 0) (P : F[X]) :
    Irreducible (P.scaleRoots d) ↔ Irreducible P := by
  have unit : ∀ Q : F[X], IsUnit (Q.scaleRoots d) ↔ IsUnit Q :=
    fun Q => by simp only [isUnit_iff_degree_eq_zero, degree_scaleRoots]
  constructor
  · intro h
    refine ⟨fun hu => h.not_isUnit ((unit _).2 hu), ?_⟩
    intro a b hab
    have h' : P.scaleRoots d = a.scaleRoots d * b.scaleRoots d := by
      rw [hab, mul_scaleRoots_of_noZeroDivisors]
    exact (h.isUnit_or_isUnit h').imp (unit _).1 (unit _).1
  · intro h
    refine ⟨fun hu => h.not_isUnit ((unit _).1 hu), ?_⟩
    intro a b hab
    have h' : P = a.scaleRoots d⁻¹ * b.scaleRoots d⁻¹ := by
      rw [← mul_scaleRoots_of_noZeroDivisors, ← hab, ← scaleRoots_mul, mul_inv_cancel₀ hd,
        scaleRoots_one]
    have uinv : ∀ Q : F[X], IsUnit (Q.scaleRoots d⁻¹) ↔ IsUnit Q :=
      fun Q => by simp only [isUnit_iff_degree_eq_zero, degree_scaleRoots]
    exact (h.isUnit_or_isUnit h').imp (uinv _).1 (uinv _).1

variable [Fintype F]

private theorem gaussScale (χ : F →*₀ ℂ) (ψ : F → ℂ) (d : F) (hd : d ≠ 0)
    (hn : 0 < n) (v : Fin n → F) :
    gauss χ ψ n (rescale d n v) = χ (d ^ (n * (n - 1))) * gauss χ ψ n v := by
  classical
  unfold gauss
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (rescaleEquiv hd (n - 1)).symm
  intro scaled
  let a := (rescaleEquiv hd (n - 1)).symm scaled
  have ha : scaled = rescale d (n - 1) a := ((rescaleEquiv hd (n - 1)).apply_symm_apply _).symm
  change _ = χ (d ^ (n * (n - 1))) *
    (ψ ((ofFn n a).coeff (n - 1)) * χ ((monicPolynomial n v).resultant (ofFn n a)))
  rw [ha, scaleMonic]
  have hi : n - 1 < n := by omega
  rw [ofFn_coeff_eq_val_of_lt _ hi, ofFn_coeff_eq_val_of_lt _ hi]
  have hcoef : rescale d (n - 1) a ⟨n - 1, hi⟩ = a ⟨n - 1, hi⟩ := by simp [rescale]
  rw [hcoef, scaleNumerator d hn, natDegree_C_mul (pow_ne_zero _ hd), resultant_C_mul_right,
    resultant_scaleRoots, natDegree_scaleRoots, monicDegree, ← mul_assoc, ← pow_mul, ← pow_add]
  rw [show (n - 1 - (ofFn n a).natDegree) * n + n * (ofFn n a).natDegree =
    n * (n - 1) by
      rw [mul_comm (n - 1 - _), ← Nat.mul_add, Nat.sub_add_cancel (by
        have := ofFn_natDegree_lt hn a
        omega)]]
  rw [map_mul]
  ring

private theorem primeSumScale (χ : F →*₀ ℂ) (ψ : F → ℂ) (d : F) (hd : d ≠ 0)
    (hn : 0 < n) :
    primeSum χ ψ n = χ (d ^ (n * (n - 1))) * primeSum χ ψ n := by
  classical
  unfold primeSum
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (rescaleEquiv hd n).symm
  intro scaled
  let v := (rescaleEquiv hd n).symm scaled
  have hv : scaled = rescale d n v := ((rescaleEquiv hd n).apply_symm_apply _).symm
  change (if Irreducible (monicPolynomial n scaled) then gauss χ ψ n scaled else 0) =
    χ (d ^ (n * (n - 1))) * (if Irreducible (monicPolynomial n v) then gauss χ ψ n v else 0)
  have he : Irreducible (monicPolynomial n scaled) ↔ Irreducible (monicPolynomial n v) := by
    rw [hv, scaleMonic, scaleIrreducible d hd]
  by_cases hvI : Irreducible (monicPolynomial n v)
  · rw [if_pos (he.2 hvI), if_pos hvI, hv, gaussScale χ ψ d hd hn]
  · simp [hvI, show ¬ Irreducible (monicPolynomial n scaled) from mt he.1 hvI]

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def quarticExponent (x : ZMod 5) : ℕ := if x = 2 then 1 else
  if x = 3 then 3 else if x = 4 then 2 else 0

private noncomputable def quarticValue (x : ZMod 5) : ℂ :=
  if x = 0 then 0 else Complex.I ^ quarticExponent x

private noncomputable def quartic : ZMod 5 →*₀ ℂ where
  toFun := quarticValue
  map_zero' := by simp [quarticValue]
  map_one' := by
    have h : quarticExponent 1 = 0 := by decide
    simp [quarticValue, h]
  map_mul' a b := by
    by_cases ha : a = 0
    · simp [ha, quarticValue]
    by_cases hb : b = 0
    · simp [hb, quarticValue]
    simp only [quarticValue, if_neg ha, if_neg hb, if_neg (mul_ne_zero ha hb), ← pow_add]
    have h : ∀ a b : ZMod 5, a ≠ 0 → b ≠ 0 →
        quarticExponent (a * b) % 4 = (quarticExponent a + quarticExponent b) % 4 := by
      decide +revert
    rw [Complex.I_pow_eq_pow_mod (quarticExponent (a * b)),
      Complex.I_pow_eq_pow_mod (quarticExponent a + quarticExponent b), h a b ha hb]

private theorem quarticOrder : HasOrder quartic 4 := by
  constructor
  · intro a ha
    change (if a = 0 then 0 else Complex.I ^ quarticExponent a) ^ 4 = 1
    rw [if_neg ha, ← pow_mul, mul_comm, pow_mul, Complex.I_pow_four, one_pow]
  · intro k hk hk'
    refine ⟨2, by decide, ?_⟩
    have hI : quartic 2 = Complex.I := by
      change quarticValue 2 = _
      have h : quarticExponent 2 = 1 := by decide
      simp [quarticValue, show (2 : ZMod 5) ≠ 0 by decide, h]
    rw [hI]
    interval_cases k <;> norm_num [Complex.I_sq, Complex.I_pow_three, Complex.ext_iff]

private theorem manyZeros (ψ : ZMod 5 → ℂ) (k : ℕ) :
    primeSum quartic ψ (4 * k + 2) = 0 := by
  let n := 4 * k + 2
  have hn : 0 < n := by omega
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  have h := primeSumScale quartic ψ 2 h2 hn
  have hpow : (2 : ZMod 5) ^ 4 = 1 := by decide
  have hm : (n * (n - 1)) % 4 = 2 := by
    have h1 : (n - 1) % 4 = 1 := by dsimp [n]; omega
    have h2 : n % 4 = 2 := by dsimp [n]; omega
    rw [Nat.mul_mod, h1, h2]
  have he : (2 : ZMod 5) ^ (n * (n - 1)) = 4 := by
    rw [pow_eq_pow_mod (n * (n - 1)) hpow, hm]
    decide
  rw [he] at h
  have hq : quartic 4 = -1 := by
    change quarticValue 4 = _
    have h : quarticExponent 4 = 2 := by decide
    simp [quarticValue, show (4 : ZMod 5) ≠ 0 by decide, h, Complex.I_sq]
  rw [hq, neg_one_mul] at h
  linear_combination h / 2

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2606_26440.main) := by
  intro main
  obtain ⟨ε, _, he⟩ := main (F := ZMod 5) 5 (by decide) quartic 2 2 (by decide)
    (by decide) (Or.inl quarticOrder)
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  have h := hN (4 * N + 2) (by omega)
  rw [manyZeros, norm_zero, zero_div] at h
  have : 0 < (Fintype.card (ZMod 5) : ℝ) ^ ((1 / 2 + 1 / (2 : ℝ) ^ (2 : ℕ) +
      ε (4 * N + 2)) * ((4 * N + 2 : ℕ) : ℝ)) := by positivity
  linarith
