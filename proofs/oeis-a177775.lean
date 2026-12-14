import OMAStatements.S_oeis_a177775
import Mathlib

/-!
 A177775: q14(n) is odd iff n is q14 power of 2

Source of the Lean proof: the-omega-institute/trureturing (https://github.com/the-omega-institute/trureturing),
commit 2f6852af52bff80c0ef75470fe248a9cc2b8e2b6, files:
  D5/S1/Recurrence/Invariants/CompositionalIterateCongruence.lean
  D5/S1/Recurrence/Parity/DiagonalIterateEven.lean
  D5/S1/Recurrence/Invariants/CubicFifteenSubstitutionParity.lean
  D5/S1/Recurrence/Parity/DiagonalOrdinaryParity.lean
Copyright the trureturing contributors (the-omega-institute).
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
Used and adapted under that licence. Changes: the modules are flattened into one file, their
imports, module headers and axiom printouts are removed, and q14 final bridge to the statement's
definitions is added.
-/

-- Compatibility shims for the pinned Lean toolchain (these lemmas are in newer Lean cores).
noncomputable section
/- Escape audit unfinished for published suppliers: https://github.com/the-omega-institute/trureturing/issues/19089. -/

/-
q4: proof_shape: bind-only; consumer: HannaBilateralReversionParity.regular_subst
Escape audit unfinished: https://github.com/the-omega-institute/trureturing/issues/19114
-/

open PowerSeries
namespace D5.S1.Recurrence.Invariants.CompositionalIterateCongruence
variable {R : Type*} [CommRing R]

def q0 (degree : ℕ) (left right : PowerSeries R) : Prop :=
  ∀ index < degree, coeff index left = coeff index right

private theorem q1 (degree : ℕ) (left right : PowerSeries R) :
    q0 degree left right ↔ (X : PowerSeries R) ^ degree ∣ left - right := by
  simp [q0, X_pow_dvd_iff, map_sub, sub_eq_zero]

private theorem q2 {degree : ℕ} {left right : PowerSeries R}
    (hyp : q0 degree left right) (exponent : ℕ) :
    q0 degree (left ^ exponent) (right ^ exponent) := by
  exact (q1 _ _ _).mpr ((q1 _ _ _).mp hyp |>.trans
    (sub_dvd_pow_sub_pow left right exponent))

private theorem q3 {series : PowerSeries R} (hz : constantCoeff series = 0)
    {index exponent : ℕ} (hi : index < exponent) : coeff index (series ^ exponent) = 0 :=
  X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hz) exponent) index hi

theorem q4 {degree : ℕ} {left right q72 other : PowerSeries R}
    (hz : constantCoeff q72 = 0) (hw : constantCoeff other = 0)
    (outer_agree : q0 degree left right) (q75 : q0 degree q72 other) :
    q0 degree (left.subst q72) (right.subst other) := by
  intro index hi
  rw [coeff_subst' (.of_constantCoeff_zero hz), coeff_subst' (.of_constantCoeff_zero hw)]
  apply finsum_congr
  intro exponent
  by_cases he : exponent < degree
  · rw [outer_agree exponent he, q2 q75 exponent index hi]
  · rw [q3 hz (by omega : index < exponent),
      q3 hw (by omega : index < exponent), smul_zero, smul_zero]

noncomputable def q5 (series : PowerSeries R) : ℕ → PowerSeries R
  | 0 => X
  | count + 1 => (q5 series count).subst series

private theorem q6 (series : PowerSeries R) (hz : constantCoeff series = 0)
    (count : ℕ) : constantCoeff (q5 series count) = 0 := by
  induction count with
  | zero => simp [q5]
  | succ count ih => exact constantCoeff_subst_eq_zero hz _ ih

private theorem q7 {degree : ℕ} {left right : PowerSeries R}
    (hl : constantCoeff left = 0) (hr : constantCoeff right = 0)
    (hyp : q0 degree left right) (count : ℕ) :
    q0 degree (q5 left count) (q5 right count) := by
  induction count with
  | zero => intro index hi; rfl
  | succ count ih => exact q4 hl hr ih hyp

noncomputable def q8 (series : PowerSeries R) : PowerSeries R :=
  X + q5 series 5 * q5 series 6

private theorem q9 {series : PowerSeries R} (hz : constantCoeff series = 0) :
    constantCoeff (q8 series) = 0 := by
  simp [q8, q6 series hz]

private theorem q10 {degree : ℕ} {left right : PowerSeries R}
    (hl : constantCoeff left = 0) (hr : constantCoeff right = 0)
    (hyp : q0 degree left right) : q0 (degree + 1) (q8 left) (q8 right) := by
  have h5 := (q1 _ _ _).mp (q7 hl hr hyp 5)
  have h6 := (q1 _ _ _).mp (q7 hl hr hyp 6)
  have z5 := X_dvd_iff.mpr (q6 right hr 5)
  have z6 := X_dvd_iff.mpr (q6 left hl 6)
  apply (q1 _ _ _).mpr
  have first := mul_dvd_mul h5 z6
  have second := mul_dvd_mul z5 h6
  rw [← pow_succ] at first
  rw [mul_comm X, ← pow_succ] at second
  convert dvd_add first second using 1
  simp [q8]
  ring

noncomputable def q11 : ℕ → PowerSeries R
  | 0 => 0
  | depth + 1 => q8 (q11 depth)

private theorem q12 (depth : ℕ) :
    constantCoeff (q11 (R := R) depth) = 0 := by
  induction depth with
  | zero => simp [q11]
  | succ depth ih => exact q9 ih

private theorem q13 {depth stage : ℕ} (hle : depth ≤ stage) :
    q0 depth (q11 (R := R) depth) (q11 stage) := by
  induction depth generalizing stage with
  | zero => intro index hi; omega
  | succ depth ih =>
    cases stage with
    | zero => omega
    | succ stage =>
      exact q10 (q12 depth) (q12 stage)
        (ih (by omega))

noncomputable def q14 (index : ℕ) : ℤ :=
  coeff index (q11 (R := ℤ) (index + 1))

noncomputable def q15 : PowerSeries ℤ := mk q14

private theorem q16 (depth : ℕ) :
    q0 depth q15 (q11 depth) := by
  intro index hi
  simpa only [q15, coeff_mk, q14] using
    q13 (R := ℤ) (by omega : index + 1 ≤ depth) index (by omega)

theorem q17 : constantCoeff q15 = 0 ∧
    q15 = X + q5 q15 5 * q5 q15 6 := by
  have hz : constantCoeff q15 = 0 := by
    rw [← coeff_zero_eq_constantCoeff]
    rw [q16 1 0 (by omega), coeff_zero_eq_constantCoeff]
    exact q12 1
  refine ⟨hz, ?_⟩
  ext index
  have hg := q16 (index + 2) index (by omega)
  have hs := q10 hz (q12 (index + 1))
    (q16 (index + 1)) index (by omega)
  exact hg.trans hs.symm

private theorem q18 {S : Type*} [CommRing S] (hom : R →+* S)
    (series : PowerSeries R) (hz : constantCoeff series = 0) (count : ℕ) :
    (q5 series count).map hom = q5 (series.map hom) count := by
  induction count with
  | zero => simp [q5]
  | succ count ih =>
    change (q5 series count |>.subst series).map hom =
      (q5 (series.map hom) count).subst (series.map hom)
    rw [show (q5 series count |>.subst series).map hom =
      ((q5 series count).map hom).subst (series.map hom) from
      map_subst (.of_constantCoeff_zero hz) _, ih]

end D5.S1.Recurrence.Invariants.CompositionalIterateCongruence

end

noncomputable section
open PowerSeries
open D5.S1.Recurrence.Invariants.CompositionalIterateCongruence (q5)

namespace D5.S1.Recurrence.Parity.DiagonalIterateEven
variable {R : Type*} [CommRing R]

-- The coefficient perturbation argument follows the private helpers in
-- IterateProductNineModThree; that module exposes no public perturbation API.
private def q0 (n : ℕ) (f g : PowerSeries R) : Prop :=
  ∀ k < n, coeff k f = coeff k g

private theorem q1 (n : ℕ) (f g : PowerSeries R) :
    q0 n f g ↔ (X : PowerSeries R) ^ n ∣ f - g := by
  simp [q0, X_pow_dvd_iff, map_sub, sub_eq_zero]

private theorem q2 {n : ℕ} {f g : PowerSeries R}
    (h : q0 n f g) (k : ℕ) : q0 n (f ^ k) (g ^ k) :=
  (q1 _ _ _).mpr ((q1 _ _ _).mp h |>.trans
    (sub_dvd_pow_sub_pow f g k))

private theorem q19 {f : PowerSeries R} (hf : constantCoeff f = 0)
    {n k : ℕ} (h : n < k) : coeff n (f ^ k) = 0 :=
  X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hf) k) n h

private theorem q20 {n : ℕ} {f g u v : PowerSeries R}
    (hf : constantCoeff f = 0) (hv : constantCoeff v = 0)
    (hfg : q0 n f g) (huv : q0 n u v) :
    q0 (n + 1) (f * u) (g * v) := by
  apply (q1 _ _ _).mpr
  have h1 := mul_dvd_mul (X_dvd_iff.mpr hf) ((q1 _ _ _).mp huv)
  have h2 := mul_dvd_mul ((q1 _ _ _).mp hfg) (X_dvd_iff.mpr hv)
  rw [mul_comm X, ← pow_succ] at h1
  rw [← pow_succ] at h2
  convert dvd_add h1 h2 using 1
  ring

private theorem q4 {n : ℕ} {f g u v : PowerSeries R}
    (hu : constantCoeff u = 0) (hv : constantCoeff v = 0)
    (hfg : q0 n f g) (huv : q0 n u v) :
    q0 n (f.subst u) (g.subst v) := by
  intro k hk
  rw [coeff_subst' (.of_constantCoeff_zero hu), coeff_subst' (.of_constantCoeff_zero hv)]
  apply finsum_congr
  intro e
  by_cases he : e < n
  · rw [hfg e he, q2 huv e k hk]
  · rw [q19 hu (by omega : k < e), q19 hv (by omega : k < e),
      smul_zero, smul_zero]

private theorem q21 (f u : PowerSeries R) (hu : constantCoeff u = 0) (n : ℕ) :
    coeff n (f.subst u) = ∑ k ∈ Finset.range (n + 1), coeff k f * coeff n (u ^ k) := by
  rw [coeff_subst' (.of_constantCoeff_zero hu)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  apply Finset.mem_range.mpr
  by_contra h
  exact hk (by dsimp; rw [q19 hu (by omega), mul_zero])

private theorem q22 {u : PowerSeries R} (hu : constantCoeff u = 0)
    (hu1 : coeff 1 u = 1) (n : ℕ) : coeff n (u ^ n) = 1 := by
  obtain ⟨v, rfl⟩ := X_dvd_iff.mpr hu
  have hv : constantCoeff v = 1 := by simpa using hu1
  simp [mul_pow, coeff_X_pow_mul', hv]

private theorem q23 {n : ℕ} {u v : PowerSeries R}
    (hu : constantCoeff u = 0) (hv : constantCoeff v = 0)
    (h : q0 n u v) (k : ℕ) : coeff n (u ^ (k + 2)) = coeff n (v ^ (k + 2)) := by
  have hh := q20 hu (show constantCoeff (v ^ (k + 1)) = 0 by simp [hv])
    h (q2 h (k + 1)) n (by omega)
  simpa only [← pow_succ'] using hh

private theorem q24 {n : ℕ} {f g u : PowerSeries R}
    (hu : constantCoeff u = 0) (hu1 : coeff 1 u = 1) (h : q0 n f g) :
    coeff n (f.subst u) - coeff n (g.subst u) = coeff n f - coeff n g := by
  rw [q21 f u hu, q21 g u hu, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single n]
  · rw [q22 hu hu1, mul_one, mul_one]
  · intro k hk hkn
    have hk' : k < n := by have := Finset.mem_range.mp hk; omega
    rw [h k hk', sub_self]
  · simp

private theorem q25 {n : ℕ} {u v : PowerSeries R} (f : PowerSeries R)
    (hn : 1 < n) (hu : constantCoeff u = 0) (hv : constantCoeff v = 0)
    (h : q0 n u v) :
    coeff n (f.subst u) - coeff n (f.subst v) =
      coeff 1 f * (coeff n u - coeff n v) := by
  rw [q21 f u hu, q21 f v hv, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single 1]
  · simp only [pow_one, mul_sub]
  · intro k hk hk1
    rcases k with _ | _ | k
    · simp
    · exact (hk1 rfl).elim
    · rw [q23 hu hv h k, sub_self]
  · simp [show 1 < n + 1 by omega]

private theorem q26 {n : ℕ} {f g u v : PowerSeries R}
    (hn : 1 < n) (hu : constantCoeff u = 0) (hv : constantCoeff v = 0)
    (hu1 : coeff 1 u = 1) (hg1 : coeff 1 g = 1)
    (hfg : q0 n f g) (huv : q0 n u v) :
    coeff n (f.subst u) - coeff n (g.subst v) =
      (coeff n f - coeff n g) + (coeff n u - coeff n v) := by
  have h1 := q24 hu hu1 hfg
  have h2 := q25 g hn hu hv huv
  rw [hg1, one_mul] at h2
  linear_combination h1 + h2

private theorem q27 {f : PowerSeries R} (hf : constantCoeff f = 0)
    (hf1 : coeff 1 f = 1) (j : ℕ) :
    constantCoeff (q5 f j) = 0 ∧ coeff 1 (q5 f j) = 1 := by
  induction j with
  | zero => simp [q5]
  | succ j ih =>
    refine ⟨constantCoeff_subst_eq_zero hf _ ih.1, ?_⟩
    rw [q5, q21 _ _ hf]
    simp [Finset.sum_range_succ, hf1, ih.2]

private theorem q7 {n : ℕ} {f g : PowerSeries R}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (h : q0 n f g) (j : ℕ) : q0 n (q5 f j) (q5 g j) := by
  induction j with
  | zero => intro k hk; rfl
  | succ j ih => exact q4 hf hg ih h

private theorem q28 {n : ℕ} {f g : PowerSeries R}
    (hn : 1 < n) (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (hf1 : coeff 1 f = 1) (hg1 : coeff 1 g = 1)
    (h : q0 n f g) (j : ℕ) :
    coeff n (q5 f j) - coeff n (q5 g j) =
      (j : R) * (coeff n f - coeff n g) := by
  induction j with
  | zero => simp [q5]
  | succ j ih =>
    rw [q5, q5, q26 hn hf hg hf1 (q27 hg hg1 j).2
      (q7 hf hg h j) h, ih]
    push_cast
    ring

private noncomputable def q29 (f : PowerSeries R) (n : ℕ) : R :=
  coeff n (q5 f n) - coeff n (q5 f (n - 1))

private theorem q30 {n : ℕ} {f g : PowerSeries R}
    (hn : 1 < n) (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (hf1 : coeff 1 f = 1) (hg1 : coeff 1 g = 1) (h : q0 n f g) :
    q29 f n - q29 g n = coeff n f - coeff n g := by
  have hnext := q28 hn hf hg hf1 hg1 h n
  have hprev := q28 hn hf hg hf1 hg1 h (n - 1)
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hprev
  dsimp only [q29]
  linear_combination hnext - hprev

private theorem q31 {f g : PowerSeries R}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (hf1 : coeff 1 f = 1) (hg1 : coeff 1 g = 1)
    (hf2 : coeff 2 f = 1) (hg2 : coeff 2 g = 1)
    (hfe : ∀ n, 2 < n → q29 f n = 0)
    (hge : ∀ n, 2 < n → q29 g n = 0) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn0 : n = 0
    · subst n; simp only [coeff_zero_eq_constantCoeff, hf, hg]
    by_cases hn1 : n = 1
    · subst n; exact hf1.trans hg1.symm
    by_cases hn2 : n = 2
    · subst n; exact hf2.trans hg2.symm
    have ht := q30 (by omega : 1 < n) hf hg hf1 hg1 ih
    rw [hfe n (by omega), hge n (by omega), sub_self] at ht
    exact sub_eq_zero.mp ht.symm

private noncomputable def q32 (n : ℕ) (f : PowerSeries R) : PowerSeries R :=
  f - C (q29 f n) * X ^ n

private theorem q33 (n : ℕ) (f : PowerSeries R) : q0 n (q32 n f) f := by
  intro k hk
  simp only [q32, map_sub, coeff_C_mul_X_pow, if_neg (show k ≠ n by omega), sub_zero]

private theorem q34 {d : ℕ} {f g : PowerSeries R}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) (h : q0 d f g)
    (n : ℕ) (hn : n < d) : q29 f n = q29 g n := by
  rw [q29, q29, q7 hf hg h n n hn,
    q7 hf hg h (n - 1) n hn]

private theorem q35 {n : ℕ} {f : PowerSeries R} (hn : 2 < n)
    (hf : constantCoeff f = 0) (hf1 : coeff 1 f = 1) (hf2 : coeff 2 f = 1) :
    constantCoeff (q32 n f) = 0 ∧ coeff 1 (q32 n f) = 1 ∧
      coeff 2 (q32 n f) = 1 := by
  refine ⟨?_, (q33 n f 1 (by omega)).trans hf1,
    (q33 n f 2 hn).trans hf2⟩
  simpa only [coeff_zero_eq_constantCoeff, hf] using q33 n f 0 (by omega)

private theorem q36 {n : ℕ} {f : PowerSeries R} (hn : 2 < n)
    (hf : constantCoeff f = 0) (hf1 : coeff 1 f = 1) (hf2 : coeff 2 f = 1) :
    q29 (q32 n f) n = 0 := by
  have hz := q35 hn hf hf1 hf2
  have ht := q30 (by omega : 1 < n) hz.1 hf hz.2.1 hf1 (q33 n f)
  simp only [q32, map_sub, coeff_C_mul_X_pow, ↓reduceIte] at ht
  dsimp only [q32]
  linear_combination ht

private noncomputable def q11 : ℕ → PowerSeries R
  | 0 => X + X ^ 2
  | j + 1 => q32 (j + 3) (q11 j)

private theorem q37 (j : ℕ) :
    constantCoeff (q11 (R := R) j) = 0 ∧
    coeff 1 (q11 (R := R) j) = 1 ∧ coeff 2 (q11 (R := R) j) = 1 := by
  induction j with
  | zero => simp [q11, coeff_X, coeff_X_pow]
  | succ j ih => exact q35 (by omega) ih.1 ih.2.1 ih.2.2

private theorem q38 (j n : ℕ) (hn : 2 < n) (hj : n < j + 3) :
    q29 (q11 (R := R) j) n = 0 := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hnj : n < j + 3
    · exact (q34 (q37 (j + 1)).1
        (q37 j).1 (q33 (j + 3) (q11 j)) n hnj).trans
        (ih hnj)
    · have he : n = j + 3 := by omega
      subst n
      exact q36 (by omega) (q37 j).1
        (q37 j).2.1 (q37 j).2.2

private theorem q13 {j k : ℕ} (hjk : j ≤ k) :
    q0 (j + 3) (q11 (R := R) k) (q11 j) := by
  induction k, hjk using Nat.le_induction with
  | base => intro i hi; rfl
  | succ k hk ih =>
    intro i hi
    exact (q33 (k + 3) (q11 k) i (by omega)).trans (ih i hi)

private noncomputable def q39 : PowerSeries R :=
  mk fun n => coeff n (q11 n)

private theorem q40 (j : ℕ) : q0 (j + 3) (q39 (R := R)) (q11 j) := by
  intro n hn
  simp only [q39, coeff_mk]
  by_cases hnj : n ≤ j
  · exact (q13 hnj n (by omega)).symm
  · exact q13 (by omega : j ≤ n) n hn

private theorem q41 : constantCoeff (q39 (R := R)) = 0 ∧
    coeff 1 (q39 (R := R)) = 1 ∧ coeff 2 (q39 (R := R)) = 1 ∧
    ∀ n, 2 < n → q29 (q39 (R := R)) n = 0 := by
  have hz : constantCoeff (q39 (R := R)) = 0 := by
    simpa only [coeff_zero_eq_constantCoeff, (q37 0).1] using
      q40 (R := R) 0 0 (by omega)
  refine ⟨hz, (q40 0 1 (by omega)).trans (q37 0).2.1,
    (q40 0 2 (by omega)).trans (q37 0).2.2, ?_⟩
  intro n hn
  exact (q34 hz (q37 n).1 (q40 n) n (by omega)).trans
    (q38 n n hn (by omega))

noncomputable def q15 : PowerSeries ℤ := q39

noncomputable def q14 (n : ℕ) : ℤ := coeff n (q5 q15 n)

theorem q17 : constantCoeff q15 = 0 ∧
    coeff 1 q15 = 1 ∧ coeff 2 q15 = 1 ∧
    ∀ n, 2 < n → coeff n (q5 q15 n) =
      coeff n (q5 q15 (n - 1)) := by
  exact ⟨q41.1, q41.2.1, q41.2.2.1,
    fun n hn => sub_eq_zero.mp (q41.2.2.2 n hn)⟩

theorem q42 (f : PowerSeries ℤ)
    (hf : constantCoeff f = 0) (hf1 : coeff 1 f = 1) (hf2 : coeff 2 f = 1)
    (he : ∀ n, 2 < n → coeff n (q5 f n) = coeff n (q5 f (n - 1))) :
    f = q15 :=
  q31 hf q41.1 hf1 q41.2.1 hf2 q41.2.2.1
    (fun n hn => sub_eq_zero.mpr (he n hn)) q41.2.2.2

-- The brief's initial value 4 is inconsistent with g₁=g₂=1; the value is 2.
private noncomputable def q43 : PowerSeries (ZMod 2) := X + X ^ 2

private instance : CharP (PowerSeries (ZMod 2)) 2 :=
  CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (by
    simpa only [map_ofNat, map_zero] using
      congrArg (C (R := ZMod 2)) (show (2 : ZMod 2) = 0 by decide))

private theorem q44 : IsUnit (coeff 1 q43) := by
  simp [q43, coeff_X_pow]

noncomputable def q45 : PowerSeries (ZMod 2) :=
  q43.substInvOfIsUnit q44

theorem q46 : constantCoeff q45 = 0 := constantCoeff_substInvOfIsUnit _ _

theorem q47 : q45 + q45 ^ 2 = X := by
  have he := subst_substInvOfIsUnit_right q43 (by simp [q43]) q44
  change q43.subst q45 = X at he
  simpa only [q43, subst_add (.of_constantCoeff_zero q46),
    subst_pow (.of_constantCoeff_zero q46), subst_X (.of_constantCoeff_zero q46)] using he

private theorem q48 : coeff 1 q45 = 1 := by
  have hc := congrArg (coeff 1) q47
  simpa only [map_add, q19 q46 (by omega : 1 < 2), add_zero, coeff_one_X] using hc

private theorem q49 : coeff 2 q45 = 1 := by
  have hc := congrArg (coeff 2) q47
  simp only [map_add, q22 q46 q48, coeff_X, show (2 : ℕ) ≠ 1 by omega,
    if_false] at hc
  have hz : (2 : ZMod 2) = 0 := by decide
  linear_combination hc - hz

private theorem q50 {f : PowerSeries R}
    (hf : constantCoeff f = 0) (hf1 : coeff 1 f = 1) (j k : ℕ) :
    q5 f (j + k) = (q5 f j).subst (q5 f k) := by
  induction k with
  | zero => simp [q5]
  | succ k ih =>
    change (q5 f (j + k)).subst f = (q5 f j).subst ((q5 f k).subst f)
    rw [ih]
    exact subst_comp_subst_apply (.of_constantCoeff_zero (q27 hf hf1 k).1)
      (.of_constantCoeff_zero hf) (q5 f j)

private theorem q51 (m : ℕ) :
    q5 q45 (m + 1) + q5 q45 (m + 1) ^ 2 = q5 q45 m := by
  induction m with
  | zero => simpa [q5, subst_X (.of_constantCoeff_zero q46)] using q47
  | succ m ih =>
    change (q5 q45 (m + 1)).subst q45 + ((q5 q45 (m + 1)).subst q45) ^ 2 =
      (q5 q45 m).subst q45
    simpa only [subst_add (.of_constantCoeff_zero q46),
      subst_pow (.of_constantCoeff_zero q46)] using
      congrArg (subst q45) ih

private theorem q52 (u : PowerSeries (ZMod 2)) (hu : constantCoeff u = 0)
    (q : ℕ) (he : u + u ^ (2 ^ q) = X) :
    u.subst u + (u.subst u) ^ (2 ^ (q + q)) = X := by
  have hv : u.subst u + (u.subst u) ^ (2 ^ q) = u := by
    simpa only [subst_add (.of_constantCoeff_zero hu), subst_pow (.of_constantCoeff_zero hu),
      subst_X (.of_constantCoeff_zero hu)] using congrArg (subst u) he
  have hw := congrArg (fun v : PowerSeries (ZMod 2) => v ^ (2 ^ q)) hv
  rw [add_pow_char_pow _ _ 2 q, ← pow_mul, ← pow_add] at hw
  have htwo : (2 : PowerSeries (ZMod 2)) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (C (R := ZMod 2)) (show (2 : ZMod 2) = 0 by decide)
  linear_combination hv + hw + he - (u.subst u) ^ (2 ^ q) * htwo

-- Successive doubling opens q14 degree gap far beyond the iteration index.
private theorem q53 (r : ℕ) :
    q5 q45 (2 ^ r) + q5 q45 (2 ^ r) ^ (2 ^ (2 ^ r)) = X := by
  induction r with
  | zero => simpa [q5, subst_X (.of_constantCoeff_zero q46)] using q47
  | succ r ih =>
    have hd := q52 (q5 q45 (2 ^ r)) (q27 q46 q48 _).1 (2 ^ r) ih
    rw [← q50 q46 q48] at hd
    simpa only [pow_succ, Nat.mul_two] using hd

private theorem q54 (r n : ℕ) (hn : n < 2 ^ (2 ^ r)) :
    coeff n (q5 q45 (2 ^ r)) = coeff n (X : PowerSeries (ZMod 2)) := by
  have hc := congrArg (coeff n) (q53 r)
  simpa only [map_add, q19 (q27 q46 q48 _).1 hn, add_zero] using hc

private theorem q55 (f : PowerSeries (ZMod 2)) : f ^ 2 = f.subst (X ^ 2) := by
  have h := MvPowerSeries.map_frobenius_expand (σ := Unit) (R := ZMod 2)
    2 (by decide) (f := f)
  rw [ZMod.frobenius_zmod, MvPowerSeries.map_id] at h
  exact h.symm.trans (expand_apply 2 (by decide) f)

private theorem q56 (n : ℕ) : (¬ ∃ r : ℕ, n = 2 ^ r) →
    ∀ m, coeff n (q5 q45 m) = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn m
    by_cases hn0 : n = 0
    · subst n
      simpa only [coeff_zero_eq_constantCoeff] using (q27 q46 q48 m).1
    have hn1 : n ≠ 1 := by
      intro he
      exact hn ⟨0, by simpa using he⟩
    induction m with
    | zero => simp [q5, coeff_X, hn1]
    | succ m ihm =>
      have hc := congrArg (coeff n) (q51 m)
      rw [map_add, q55, coeff_subst_X_pow (by decide : 2 ≠ 0),
        Algebra.algebraMap_self, RingHom.id_apply] at hc
      by_cases hd : 2 ∣ n
      · have hh : ¬ ∃ r : ℕ, n / 2 = 2 ^ r := by
          rintro ⟨r, hr⟩
          apply hn
          refine ⟨r + 1, ?_⟩
          have he := Nat.mod_eq_zero_of_dvd hd
          rw [pow_succ]
          omega
        rw [if_pos hd, ih (n / 2) (by omega) hh (m + 1), add_zero, ihm] at hc
        exact hc
      · simpa only [if_neg hd, add_zero, ihm] using hc

private theorem q57 (n : ℕ) (hn : 2 ≤ n) : coeff n (q5 q45 n) = 0 := by
  by_cases hp : ∃ r : ℕ, n = 2 ^ r
  · obtain ⟨r, rfl⟩ := hp
    rw [q54 r _ (Nat.lt_two_pow_self : 2 ^ r < 2 ^ (2 ^ r))]
    simp only [coeff_X, if_neg (by omega : 2 ^ r ≠ 1)]
  · exact q56 n hp n

private theorem q58 (n : ℕ) (hn : 2 < n) :
    coeff n (q5 q45 (n - 1)) = 0 := by
  by_cases hp : ∃ r : ℕ, n = 2 ^ r
  · obtain ⟨r, hr⟩ := hp
    have hi : n / 2 < 2 ^ (2 ^ r) := by
      have hbound : n < 2 ^ n := Nat.lt_two_pow_self
      rw [hr] at hbound
      omega
    have hh : coeff (n / 2) (q5 q45 n) = 0 := by
      have hni : n / 2 ≠ 1 := by
        rcases r with _ | _ | r
        · norm_num at hr; omega
        · norm_num at hr; omega
        · have hp : 0 < 2 ^ r := pow_pos (by omega) _
          simp only [pow_succ] at hr
          omega
      have hh' := q54 r (n / 2) hi
      rw [← hr] at hh'
      simpa only [coeff_X, if_neg hni] using hh'
    have hc := congrArg (coeff n) (q51 (n - 1))
    rw [show n - 1 + 1 = n by omega, map_add, q57 n (by omega), zero_add,
      q55, coeff_subst_X_pow (by decide : 2 ≠ 0),
      Algebra.algebraMap_self, RingHom.id_apply] at hc
    rw [hh] at hc
    simpa only [ite_self] using hc.symm
  · exact q56 n hp (n - 1)

private theorem q59 (n : ℕ) (hn : 2 < n) : q29 q45 n = 0 := by
  rw [q29, q57 n (by omega), q58 n hn, sub_self]

private theorem q18 {S : Type*} [CommRing S] (hom : R →+* S)
    {f : PowerSeries R} (hf : constantCoeff f = 0) (m : ℕ) :
    (q5 f m).map hom = q5 (f.map hom) m := by
  induction m with
  | zero => simp [q5]
  | succ m ih =>
    change ((q5 f m).subst f).map hom = (q5 (f.map hom) m).subst (f.map hom)
    rw [map_subst (.of_constantCoeff_zero hf), ih]
    rfl

theorem q60 : q15.map (Int.castRingHom (ZMod 2)) = q45 := by
  let hom := Int.castRingHom (ZMod 2)
  have hg := q17
  have hz : constantCoeff (q15.map hom) = 0 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, hg.1, map_zero]
  have h1 : coeff 1 (q15.map hom) = 1 := by simp [hg.2.1]
  have h2 : coeff 2 (q15.map hom) = 1 := by simp [hg.2.2.1]
  refine q31 hz q46 h1 q48 h2 q49 ?_ q59
  intro n hn
  dsimp only [q29]
  rw [← q18 hom hg.1, ← q18 hom hg.1, coeff_map, coeff_map,
    hg.2.2.2 n hn, sub_self]

end D5.S1.Recurrence.Parity.DiagonalIterateEven

end

noncomputable section
/- Escape audit unfinished for D5.S1.Recurrence.Invariants.CubicFifteenSubstitutionParity.q1, D5.S1.Recurrence.Invariants.CubicFifteenSubstitutionParity.q2, D5.S1.Recurrence.Invariants.CubicFifteenSubstitutionParity.q71, D5.S1.Recurrence.Invariants.CubicFifteenSubstitutionParity.q65: https://github.com/the-omega-institute/trureturing/issues/19794. -/
-- Escape audit unfinished for published theorems: https://github.com/the-omega-institute/trureturing/issues/19129.

/- Escape audit unfinished for these published suppliers: https://github.com/the-omega-institute/trureturing/issues/19133
proof_shape: q64: bind-only; consumer: D5.S1.Recurrence.Invariants.HannaSquareCompositionModFour.q82 (via its live helper chain).
-/

open PowerSeries

namespace D5.S1.Recurrence.Invariants.CubicFifteenSubstitutionParity

theorem q61 (p : ℕ) [Fact p.Prime]
    (f : PowerSeries (ZMod p)) : f ^ p = f.subst (X ^ p) := by
  have h := MvPowerSeries.map_frobenius_expand (σ := Unit) (R := ZMod p)
    p (NeZero.ne p) (f := f)
  rw [ZMod.frobenius_zmod, MvPowerSeries.map_id] at h
  exact h.symm.trans (PowerSeries.expand_apply p (NeZero.ne p) f)

noncomputable def q62 : PowerSeries (ZMod 2) := by
  classical
  exact mk fun n => if ∃ k : ℕ, n = 2 ^ k then 1 else 0

private theorem q63 (n : ℕ) (hn : n ≠ 1) :
    (∃ k : ℕ, n = 2 ^ k) ↔ 2 ∣ n ∧ ∃ k : ℕ, n / 2 = 2 ^ k := by
  constructor
  · rintro ⟨k, rfl⟩
    cases k with
    | zero => simp at hn
    | succ k =>
      rw [pow_succ]
      exact ⟨dvd_mul_left _ _, k, Nat.mul_div_cancel _ (by decide)⟩
  · rintro ⟨hd, k, hk⟩
    refine ⟨k + 1, ?_⟩
    rw [pow_succ, ← hk, Nat.div_mul_cancel hd]

theorem q64 : constantCoeff q62 = 0 := by
  have hz : ¬ ∃ k : ℕ, 0 = 2 ^ k := by
    rintro ⟨k, hk⟩
    exact pow_ne_zero k (by decide : (2 : ℕ) ≠ 0) hk.symm
  simp only [q62, constantCoeff_mk, if_neg hz]

theorem q65 : coeff 1 q62 = 1 := by
  simp only [q62, coeff_mk, if_pos (show ∃ k : ℕ, 1 = 2 ^ k from ⟨0, rfl⟩)]

private theorem q66 : q62 = X + q62 ^ 2 := by
  classical
  rw [q61]
  ext n
  rw [map_add, coeff_subst_X_pow (by decide)]
  by_cases hn : n = 1
  · subst n
    simp [q65]
  · simp only [q62, coeff_mk, coeff_X, if_neg hn, zero_add]
    rw [q63 n hn]
    by_cases hd : 2 ∣ n <;> simp [hd]

theorem q67 {u v : PowerSeries (ZMod 2)}
    (hu : constantCoeff u = 0) (hv : constantCoeff v = 0)
    (h : u + u ^ 2 = v + v ^ 2) : u = v := by
  have hz : (u - v) * (1 + u + v) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hz with he | he
  · exact sub_eq_zero.mp he
  · have hc := congrArg constantCoeff he
    simp [hu, hv] at hc

theorem q68 :
    q62 = X + q62 ^ 2 ∧
    q62 ^ 3 = q62.subst (X ^ 3 + X * q62 ^ 3) := by
  refine ⟨q66, ?_⟩
  let t : PowerSeries (ZMod 2) := X ^ 3 + X * q62 ^ 3
  have ht : constantCoeff t = 0 := by simp [t]
  have hs : HasSubst t := .of_constantCoeff_zero ht
  have hc : q62 + q62 ^ 2 = X := by
    have hz : (2 : PowerSeries (ZMod 2)) = 0 := by
      rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 by decide, map_zero]
    linear_combination q66 + q62 ^ 2 * hz
  have hd : q62 ^ 3 + (q62 ^ 3) ^ 2 = t := by
    dsimp [t]
    have hz : (2 : PowerSeries (ZMod 2)) = 0 := by
      rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 by decide, map_zero]
    linear_combination
      (q62 ^ 4 + q62 ^ 3 +
        (X + 1) * q62 ^ 2 + X * q62 + X ^ 2) * hc -
        (q62 ^ 5 + q62 ^ 4 + X * q62 ^ 3) * hz
  have he := congrArg (subst t) hc
  rw [subst_add hs, subst_pow hs, subst_X hs] at he
  exact q67 (by simp [q64])
    (constantCoeff_subst_eq_zero ht _ q64) (hd.trans he.symm)

section Coefficients

variable {R : Type*} [CommRing R]

private def q0 (n : ℕ) (f g : PowerSeries R) : Prop :=
  ∀ k < n, coeff k f = coeff k g

theorem q1 (n : ℕ) (f g : PowerSeries R) :
    q0 n f g ↔ (X : PowerSeries R) ^ n ∣ f - g := by
  simp [q0, X_pow_dvd_iff, map_sub, sub_eq_zero]

theorem q2 {n : ℕ} {f g : PowerSeries R}
    (h : q0 n f g) (k : ℕ) : q0 n (f ^ k) (g ^ k) :=
  (q1 _ _ _).mpr ((q1 _ _ _).mp h |>.trans
    (sub_dvd_pow_sub_pow f g k))

private theorem q19 {u : PowerSeries R} {d e k : ℕ}
    (hu : (X : PowerSeries R) ^ d ∣ u) (hk : k < d * e) : coeff k (u ^ e) = 0 := by
  apply X_pow_dvd_iff.mp _ k hk
  simpa only [← pow_mul] using pow_dvd_pow_of_dvd hu e

private theorem q69 {n : ℕ} {f g : PowerSeries R}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (h : q0 n f g) : q0 (n + 2) (f ^ 3) (g ^ 3) := by
  obtain ⟨u, hu⟩ := X_dvd_iff.mpr hf
  obtain ⟨v, hv⟩ := X_dvd_iff.mpr hg
  obtain ⟨w, hw⟩ := (q1 _ _ _).mp h
  apply (q1 _ _ _).mpr
  refine ⟨w * (u ^ 2 + u * v + v ^ 2), ?_⟩
  calc
    f ^ 3 - g ^ 3 = (f - g) * (f ^ 2 + f * g + g ^ 2) := by ring
    _ = X ^ (n + 2) * (w * (u ^ 2 + u * v + v ^ 2)) := by
      rw [hw, hu, hv, pow_add]
      ring

private theorem q70 {n : ℕ} {f g : PowerSeries R}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (hf1 : coeff 1 f = 1) (hg1 : coeff 1 g = 1) (h : q0 n f g) :
    coeff (n + 2) (f ^ 3) - coeff (n + 2) (g ^ 3) =
      3 * (coeff n f - coeff n g) := by
  obtain ⟨u, hu⟩ := X_dvd_iff.mpr hf
  obtain ⟨v, hv⟩ := X_dvd_iff.mpr hg
  have hu0 : constantCoeff u = 1 := by simpa [hu] using hf1
  have hv0 : constantCoeff v = 1 := by simpa [hv] using hg1
  obtain ⟨w, hw⟩ := (q1 _ _ _).mp h
  have he : f ^ 3 - g ^ 3 = X ^ (n + 2) * (w * (u ^ 2 + u * v + v ^ 2)) := by
    calc
      f ^ 3 - g ^ 3 = (f - g) * (f ^ 2 + f * g + g ^ 2) := by ring
      _ = _ := by rw [hw, hu, hv, pow_add]; ring
  have hc := congrArg (coeff (n + 2)) he
  have hd := congrArg (coeff n) hw
  simp only [map_sub, coeff_X_pow_mul', le_refl, ↓reduceIte, Nat.sub_self,
    coeff_zero_eq_constantCoeff, map_mul, map_add, map_pow, hu0, hv0,
    one_pow, one_mul] at hc hd
  rw [hd]
  linear_combination hc

theorem q71 {n m d : ℕ} {f g u v : PowerSeries R}
    (hu : constantCoeff u = 0) (hv : constantCoeff v = 0)
    (hud : (X : PowerSeries R) ^ d ∣ u) (hvd : (X : PowerSeries R) ^ d ∣ v)
    (hm : m ≤ d * n) (hfg : q0 n f g) (huv : q0 m u v) :
    q0 m (f.subst u) (g.subst v) := by
  intro k hk
  rw [coeff_subst' (.of_constantCoeff_zero hu), coeff_subst' (.of_constantCoeff_zero hv)]
  apply finsum_congr
  intro e
  by_cases he : e < n
  · rw [hfg e he, q2 huv e k hk]
  · have he' : n ≤ e := by omega
    have hke : k < d * e := lt_of_lt_of_le (lt_of_lt_of_le hk hm) (Nat.mul_le_mul_left d he')
    rw [q19 hud hke, q19 hvd hke, smul_zero, smul_zero]

private noncomputable def q72 (f : PowerSeries R) : PowerSeries R :=
  X ^ 3 + 15 * X * f ^ 3

private theorem q73 (f : PowerSeries R) : constantCoeff (q72 f) = 0 := by
  simp [q72]

private theorem q74 {f : PowerSeries R} (hf : constantCoeff f = 0) :
    (X : PowerSeries R) ^ 3 ∣ q72 f := by
  apply dvd_add (dvd_refl _)
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hf) 3) _

private theorem q75 {n : ℕ} {f g : PowerSeries R}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) (h : q0 n f g) :
    q0 (n + 3) (q72 f) (q72 g) := by
  apply (q1 _ _ _).mpr
  obtain ⟨w, hw⟩ := (q1 _ _ _).mp (q69 hf hg h)
  refine ⟨15 * w, ?_⟩
  have he : q72 f - q72 g = 15 * X * (f ^ 3 - g ^ 3) := by dsimp [q72]; ring
  rw [he, hw, show n + 3 = (n + 2) + 1 by omega, pow_succ]
  ring

private theorem q76 {n : ℕ} {f g : PowerSeries R} (hn : 1 < n)
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) (h : q0 n f g) :
    q0 (n + 3) (f.subst (q72 f)) (g.subst (q72 g)) :=
  q71 (q73 f) (q73 g) (q74 hf) (q74 hg)
    (by omega) h (q75 hf hg h)

private noncomputable def q29 (f : PowerSeries R) : PowerSeries R :=
  f ^ 3 - f.subst (q72 f)

private theorem q34 {n : ℕ} {f g : PowerSeries R} (hn : 1 < n)
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) (h : q0 n f g) :
    q0 (n + 2) (q29 f) (q29 g) := by
  intro k hk
  simp only [q29, map_sub]
  rw [q69 hf hg h k hk, q76 hn hf hg h k (by omega)]

private theorem q30 {n : ℕ} {f g : PowerSeries R} (hn : 1 < n)
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (hf1 : coeff 1 f = 1) (hg1 : coeff 1 g = 1) (h : q0 n f g) :
    coeff (n + 2) (q29 f) - coeff (n + 2) (q29 g) =
      3 * (coeff n f - coeff n g) := by
  have hc := q70 hf hg hf1 hg1 h
  have hr := q76 hn hf hg h (n + 2) (by omega)
  simp only [q29, map_sub]
  linear_combination hc - hr

end Coefficients

private theorem q77 (f : PowerSeries ℤ) (n : ℕ) :
    3 ∣ coeff n (q29 f) := by
  let hom := Int.castRingHom (ZMod 3)
  have h15 : (15 : PowerSeries (ZMod 3)) = 0 := by
    rw [← map_ofNat C 15, show (15 : ZMod 3) = 0 by decide, map_zero]
  have hi : (q72 f).map hom = X ^ 3 := by
    simp only [q72, map_add, map_mul, map_pow, map_X, map_ofNat, h15, zero_mul, add_zero]
  have he : (q29 f).map hom = 0 := by
    simp only [q29, map_sub, map_pow]
    rw [show PowerSeries.map hom (f.subst (q72 f)) =
        (f.map hom).subst ((q72 f).map hom) from
      map_subst (.of_constantCoeff_zero (q73 f)) _, hi,
      q61, sub_self]
  have hc := congrArg (coeff n) he
  simp only [coeff_map, map_zero, hom, Int.coe_castRingHom] at hc
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc

private noncomputable def q78 (n : ℕ) (f : PowerSeries ℤ) : ℤ :=
  -(coeff (n + 2) (q29 f) / 3)

private noncomputable def q32 (n : ℕ) (f : PowerSeries ℤ) : PowerSeries ℤ :=
  f + C (q78 n f) * X ^ n

private theorem q33 (n : ℕ) (f : PowerSeries ℤ) : q0 n (q32 n f) f := by
  intro k hk
  simp only [q32, map_add, coeff_C_mul_X_pow, if_neg (show k ≠ n by omega), add_zero]

private theorem q35 {n : ℕ} {f : PowerSeries ℤ}
    (hn : 1 < n) (hf : constantCoeff f = 0) (hf1 : coeff 1 f = 1) :
    constantCoeff (q32 n f) = 0 ∧ coeff 1 (q32 n f) = 1 := by
  constructor
  · simpa only [coeff_zero_eq_constantCoeff, hf] using q33 n f 0 (by omega)
  · simpa only [hf1] using q33 n f 1 hn

private theorem q36 {n : ℕ} {f : PowerSeries ℤ}
    (hn : 1 < n) (hf : constantCoeff f = 0) (hf1 : coeff 1 f = 1)
    (he : q0 (n + 2) (q29 f) 0) :
    q0 (n + 3) (q29 (q32 n f)) 0 := by
  have hz := q35 hn hf hf1
  have ht := q30 hn hz.1 hf hz.2 hf1 (q33 n f)
  have hc : 3 * q78 n f = -coeff (n + 2) (q29 f) := by
    dsimp [q78]
    rw [mul_neg, Int.mul_ediv_cancel' (q77 f (n + 2))]
  have hcoeff : coeff n (q32 n f) - coeff n f = q78 n f := by
    simp only [q32, map_add, coeff_C_mul_X_pow, ↓reduceIte]
    ring
  rw [hcoeff, hc] at ht
  intro k hk
  by_cases hkn : k < n + 2
  · exact (q34 hn hz.1 hf (q33 n f) k hkn).trans (he k hkn)
  · have hk' : k = n + 2 := by omega
    subst k
    simp only [map_zero]
    linear_combination ht

private noncomputable def q11 : ℕ → PowerSeries ℤ
  | 0 => X
  | j + 1 => q32 (j + 2) (q11 j)

private theorem q79 (j : ℕ) :
    constantCoeff (q11 j) = 0 ∧ coeff 1 (q11 j) = 1 ∧
    q0 (j + 4) (q29 (q11 j)) 0 := by
  induction j with
  | zero =>
    refine ⟨by simp [q11], by simp [q11], ?_⟩
    intro k hk
    simp only [map_zero]
    have hd : (X : PowerSeries ℤ) ^ 4 ∣ q29 (q11 0) := by
      refine ⟨-15, ?_⟩
      simp only [q11, q29]
      rw [subst_X (.of_constantCoeff_zero (q73 _))]
      dsimp [q72]
      ring
    exact X_pow_dvd_iff.mp hd k hk
  | succ j ih =>
    have hz := q35 (by omega : 1 < j + 2) ih.1 ih.2.1
    exact ⟨hz.1, hz.2, q36 (by omega) ih.1 ih.2.1 ih.2.2⟩

private theorem q13 {j k : ℕ} (hjk : j ≤ k) :
    q0 (j + 2) (q11 k) (q11 j) := by
  induction k, hjk using Nat.le_induction with
  | base => intro i hi; rfl
  | succ k hk ih =>
    intro i hi
    exact (q33 (k + 2) (q11 k) i (by omega)).trans (ih i hi)

private noncomputable def q39 : PowerSeries ℤ :=
  mk fun n => coeff n (q11 n)

private theorem q40 (j : ℕ) : q0 (j + 2) q39 (q11 j) := by
  intro n hn
  simp only [q39, coeff_mk]
  by_cases hnj : n ≤ j
  · exact (q13 hnj n (by omega)).symm
  · exact q13 (by omega : j ≤ n) n hn

private theorem q80 : ∃ f : PowerSeries ℤ,
    constantCoeff f = 0 ∧ coeff 1 f = 1 ∧
    f ^ 3 = f.subst (X ^ 3 + 15 * X * f ^ 3) := by
  have hz : constantCoeff q39 = 0 := by
    simpa only [coeff_zero_eq_constantCoeff, q11, constantCoeff_X] using
      q40 0 0 (by omega)
  have h1 : coeff 1 q39 = 1 := by
    simpa only [q11, coeff_one_X] using q40 0 1 (by omega)
  refine ⟨q39, hz, h1, ?_⟩
  change q39 ^ 3 = q39.subst (q72 q39)
  apply sub_eq_zero.mp
  change q29 q39 = 0
  ext n
  exact (q34 (by omega) hz (q79 n).1 (q40 n)
    n (by omega)).trans ((q79 n).2.2 n (by omega))

noncomputable def q15 : PowerSeries ℤ := Classical.choose q80

noncomputable def q14 (n : ℕ) : ℤ := coeff n q15

theorem q17 : constantCoeff q15 = 0 ∧
    coeff 1 q15 = 1 ∧
    q15 ^ 3 =
      q15.subst (X ^ 3 + 15 * X * q15 ^ 3) :=
  Classical.choose_spec q80

private theorem q81 {R : Type*} [CommRing R] [NoZeroDivisors R]
    (h3 : (3 : R) ≠ 0) {f g : PowerSeries R}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (hf1 : coeff 1 f = 1) (hg1 : coeff 1 g = 1)
    (he : q29 f = 0) (he' : q29 g = 0) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn0 : n = 0
    · subst n
      simpa only [coeff_zero_eq_constantCoeff, hf] using hg.symm
    by_cases hn1 : n = 1
    · subst n
      exact hf1.trans hg1.symm
    have ht := q30 (by omega : 1 < n) hf hg hf1 hg1 ih
    rw [he, he', map_zero, sub_self] at ht
    exact sub_eq_zero.mp ((mul_eq_zero.mp ht.symm).resolve_left h3)

theorem q42 (f : PowerSeries ℤ)
    (hf : constantCoeff f = 0) (hf1 : coeff 1 f = 1)
    (he : f ^ 3 = f.subst (X ^ 3 + 15 * X * f ^ 3)) : f = q15 :=
  q81 (by decide) hf q17.1 hf1 q17.2.1
    (sub_eq_zero.mpr he) (sub_eq_zero.mpr q17.2.2)

end D5.S1.Recurrence.Invariants.CubicFifteenSubstitutionParity

end

noncomputable section
open PowerSeries
open D5.S1.Recurrence.Parity.DiagonalIterateEven

namespace D5.S1.Recurrence.Parity.DiagonalOrdinaryParity

theorem q82 (n : ℕ) (_hn : 1 ≤ n) :
    Odd (coeff n q15) ↔ ∃ k : ℕ, n = 2 ^ k := by
  classical
  let P := D5.S1.Recurrence.Invariants.CubicFifteenSubstitutionParity.q62
  have hp : P + P ^ 2 = (X : PowerSeries (ZMod 2)) := by
    have h := D5.S1.Recurrence.Invariants.CubicFifteenSubstitutionParity.q68.1
    have hz : (2 : PowerSeries (ZMod 2)) = 0 := by
      simpa only [map_ofNat, map_zero] using
        congrArg (C (R := ZMod 2)) (show (2 : ZMod 2) = 0 by decide)
    change P = X + P ^ 2 at h
    linear_combination h + P ^ 2 * hz
  have hh : q45 = P :=
    D5.S1.Recurrence.Invariants.CubicFifteenSubstitutionParity.q67
      q46 D5.S1.Recurrence.Invariants.CubicFifteenSubstitutionParity.q64
      (q47.trans hp.symm)
  have hc := congrArg (coeff n) (q60.trans hh)
  rw [coeff_map] at hc
  change ((coeff n q15 : ℤ) : ZMod 2) = coeff n P at hc
  rw [← ZMod.intCast_eq_one_iff_odd, hc]
  simp only [P, D5.S1.Recurrence.Invariants.CubicFifteenSubstitutionParity.q62,
    coeff_mk, ite_eq_left_iff, zero_ne_one, imp_false, not_not]

end D5.S1.Recurrence.Parity.DiagonalOrdinaryParity

end

namespace OMA.P_oeis_a177775

open PowerSeries

theorem q83 (A : PowerSeries ℤ) : ∀ k,
    OMA.S_oeis_a177775.iterate A k =
      D5.S1.Recurrence.Invariants.CompositionalIterateCongruence.q5 A k
  | 0 => rfl
  | k + 1 => by
      rw [OMA.S_oeis_a177775.iterate,
        D5.S1.Recurrence.Invariants.CompositionalIterateCongruence.q5, q83 A k]

theorem q84 (A : PowerSeries ℤ) (hA : OMA.S_oeis_a177775.IsGF A) :
    A = D5.S1.Recurrence.Parity.DiagonalIterateEven.q15 := by
  obtain ⟨h0, h1, h2, h⟩ := hA
  refine D5.S1.Recurrence.Parity.DiagonalIterateEven.q42 A h0 h1 h2 ?_
  intro n hn
  rw [← q83, ← q83]
  exact h n hn

end OMA.P_oeis_a177775

theorem OMA.solution : type_of% @OMA.S_oeis_a177775.main := by
  refine ⟨⟨D5.S1.Recurrence.Parity.DiagonalIterateEven.q15, ?_⟩, ?_⟩
  · obtain ⟨h0, h1, h2, h⟩ := D5.S1.Recurrence.Parity.DiagonalIterateEven.q17
    refine ⟨h0, h1, h2, fun n hn => ?_⟩
    rw [OMA.P_oeis_a177775.q83, OMA.P_oeis_a177775.q83]
    exact h n hn
  · intro A hA n hn
    rw [OMA.P_oeis_a177775.q84 A hA]
    exact D5.S1.Recurrence.Parity.DiagonalOrdinaryParity.q82 n hn
