/-
SPDX-License-Identifier: Apache-2.0
Formal statement by jordanwestfall87-coder (upstream commit 7a134a4b021c535edb9cec4169380bdbde7bbe6c).
Proof from @brennanmceachran (PR #248434, commit f464e0312fbae7f2cf7a6424ab1f45e70ece321d).
Source: https://github.com/lefttosolve2/open-math-agents/blob/f464e0312fbae7f2cf7a6424ab1f45e70ece321d/proofs/mo-507471.lean
Changes: added source attribution, normalized line endings, and addressed Lean warnings.
-/

import OMAStatements.S_mo_507471

/- A disproof of the proposed asymptotic for the alternating tuple sum. -/

namespace HarmonicTuples
open Set Complex

theorem q0 {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (w : ℂ) (hw : w.re < 0) :
    ‖(b : ℂ)^w - (a : ℂ)^w‖ ≤ (‖w‖ * a^(w.re-1)) * (b-a) := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  apply norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun t : ℝ => (t : ℂ)^w) (f' := fun t : ℝ => w * (t : ℂ)^(w-1))
    (a := a) (b := b) _ _ b (right_mem_Icc.mpr hab)
  · intro t ht
    exact (hasDerivAt_ofReal_cpow_const (ha.trans_le ht.1).ne' hw0).hasDerivWithinAt
  · intro t ht
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (ha.trans_le ht.1), sub_re, one_re]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha ht.1 (by linarith)) (norm_nonneg _)

end HarmonicTuples

namespace HarmonicTuples
open Set Complex
open scoped Topology

/-- The least square greater than n, used for the q30 at n+1. -/
def q1 (n : ℕ) := (n.sqrt + 1)^2

lemma q2 (n : ℕ) : n+1 ≤ q1 n := Nat.lt_succ_sqrt' n

lemma q3 (n : ℕ) :
    (q1 n : ℝ) - ((n+1:ℕ):ℝ) ≤ 2 * Real.sqrt ((n+1:ℕ):ℝ) := by
  have hs : (n.sqrt : ℝ)^2 ≤ (n:ℝ) := by exact_mod_cast Nat.sqrt_le' n
  have hu : (n.sqrt : ℝ) ≤ Real.sqrt ((n+1:ℕ):ℝ) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    push_cast
    linarith
  unfold q1
  push_cast at *
  nlinarith

noncomputable def q4 (a : ℕ → ℂ) (n : ℕ) (w : ℂ) :=
  a (n+1) / (n+1:ℕ) * (((n+1:ℕ):ℂ)^w - (q1 n : ℂ)^w)

theorem q5 (a : ℕ → ℂ) (n : ℕ) (w : ℂ) (hw : w.re < 0) :
    ‖q4 a n w‖ ≤ 2*‖w‖ * (‖a (n+1)‖ * ((n+1 : ℕ):ℝ)^(-(3/2):ℝ)) := by
  let t : ℝ := ((n+1:ℕ):ℝ)
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : 1 ≤ t := by dsimp [t]; exact_mod_cast (by omega : 1 ≤ n+1)
  have hle : t ≤ (q1 n : ℝ) := by dsimp [t]; exact_mod_cast q2 n
  have H := q0 ht hle w hw
  have hpow : t^(w.re-1) ≤ t^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  have he : t^(-(3/2):ℝ) = Real.sqrt t / t^2 := by
    rw [Real.sqrt_eq_rpow, show -(3/2:ℝ) = 1/2-2 by norm_num, Real.rpow_sub ht, Real.rpow_two]
  have hnorm : ‖((n+1:ℕ):ℂ)‖ = t := by change ‖(t:ℂ)‖ = t; exact Complex.norm_of_nonneg ht.le
  unfold q4
  rw [norm_mul, norm_div, hnorm, norm_sub_rev]
  change _ * ‖((q1 n:ℝ):ℂ)^w - (t:ℂ)^w‖ ≤ _
  calc
    _ ≤ (‖a (n+1)‖ / t) * ((‖w‖ * t^(-1:ℝ)) * (2*Real.sqrt t)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact H.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)) (q3 n)
        (sub_nonneg.mpr hle) (by positivity))
    _ = _ := by rw [he, Real.rpow_neg_one]; ring

theorem q6 (a : ℕ → ℂ)
    (h : Summable fun n : ℕ => ‖a (n+1)‖ * ((n+1:ℕ):ℝ)^(-(3/2):ℝ)) :
    AnalyticOnNhd ℂ (fun w => ∑' n, q4 a n w) {w : ℂ | w.re < 0} := by
  intro w hw
  let U := {z : ℂ | z.re < 0 ∧ ‖z‖ < ‖w‖+1}
  have ho : IsOpen U := (isOpen_lt continuous_re continuous_const).inter
    (isOpen_lt continuous_norm continuous_const)
  have hm : w ∈ U := ⟨hw, by linarith⟩
  have hd : DifferentiableOn ℂ (fun z => ∑' n, q4 a n z) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm (h.mul_left (2*(‖w‖+1))) ?_ ho ?_
    · intro n z _
      apply DifferentiableAt.differentiableWithinAt
      have hn : ((n+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast (by omega : n+1 ≠ 0)
      have hsq : (q1 n : ℂ) ≠ 0 := by exact_mod_cast (show q1 n ≠ 0 by have := q2 n; omega)
      exact ((differentiableAt_id.const_cpow (.inl hn)).sub
        (differentiableAt_id.const_cpow (.inl hsq))).const_mul _
    · intro n z hz
      exact (q5 a n z hz.1).trans (mul_le_mul_of_nonneg_right (by linarith [hz.2]) (by positivity))
  exact hd.analyticOnNhd ho w hm
end HarmonicTuples

namespace HarmonicTuples
open Complex Set
open scoped Topology

noncomputable def q7 (A : ℕ → ℂ) (n : ℕ) (w : ℂ) :=
  A n * (((n+1 : ℕ) : ℂ)^w - ((n+2 : ℕ) : ℂ)^w)

lemma q8 {A : ℕ → ℂ} {C D q : ℝ} (hC : ∀ n, ‖A n‖ ≤ C)
    (hq : q < 0) {w : ℂ} (hw : w.re ≤ q) (hD : ‖w‖ ≤ D) (n : ℕ) :
    ‖q7 A n w‖ ≤ (C*D) * ((n+1 : ℕ):ℝ)^(q-1) := by
  have ha : 0 < ((n+1 : ℕ):ℝ) := by positivity
  have hab : ((n+1 : ℕ):ℝ) ≤ ((n+2 : ℕ):ℝ) := by exact_mod_cast (by omega : n+1 ≤ n+2)
  have H := q0 ha hab w (hw.trans_lt hq)
  push_cast at H ⊢
  rw [show (n:ℝ)+2-((n:ℝ)+1)=1 by ring, mul_one] at H
  unfold q7
  push_cast
  rw [norm_mul, norm_sub_rev]
  have hbase : 1 ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hCp := (norm_nonneg _).trans (hC n)
  have hDp := (norm_nonneg _).trans hD
  calc
    _ ≤ C * (‖w‖ * ((n:ℝ)+1)^(w.re-1)) := mul_le_mul (hC n) H (norm_nonneg _) ((norm_nonneg _).trans (hC n))
    _ ≤ C * (D * ((n:ℝ)+1)^(q-1)) := by
      gcongr
    _ = _ := by ring

theorem q9 {A : ℕ → ℂ} {C : ℝ} (hC : ∀ n, ‖A n‖ ≤ C) :
    AnalyticOnNhd ℂ (fun w => ∑' n, q7 A n w) {w : ℂ | w.re < 0} := by
  intro w hw
  change w.re < 0 at hw
  let q := w.re/2
  let D := ‖w‖+1
  let U := {z : ℂ | z.re < q ∧ ‖z‖ < D}
  have hopen : IsOpen U := (isOpen_lt continuous_re continuous_const).inter
    (isOpen_lt continuous_norm continuous_const)
  have hmem : w ∈ U := ⟨by dsimp [q]; linarith, by dsimp [D]; linarith⟩
  have hq : q < 0 := by dsimp [q]; linarith
  have hsum := Real.summable_nat_rpow.mpr (show q-1 < -1 by linarith)
  have hshift := (summable_nat_add_iff 1).mpr hsum
  have hc := hshift.mul_left (C*D)
  have hd : DifferentiableOn ℂ (fun w => ∑' n, q7 A n w) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm hc ?_ hopen ?_
    · intro i z _
      apply DifferentiableAt.differentiableWithinAt
      exact ((differentiableAt_id.const_cpow (.inl (by exact_mod_cast (by omega : i+1 ≠ 0)))).sub
        (differentiableAt_id.const_cpow (.inl (by exact_mod_cast (by omega : i+2 ≠ 0))))).const_mul _
    · intro i z hz
      exact q8 hC hq hz.1.le hz.2.le i
  exact hd.analyticOnNhd hopen w hmem

end HarmonicTuples

namespace HarmonicTuples
open Finset Complex

lemma q10 {n k : ℕ} (h : n ∈ Ico (k^2) ((k+1)^2)) :
    q1 n = (k+1)^2 := by
  have hl := Nat.eq_sqrt'.mpr (mem_Ico.mp h)
  rw [q1, ← hl]

lemma q11 (a v : ℕ → ℂ) (k : ℕ) :
    ∑ n ∈ range (k^2), a n * v (q1 n) =
      (∑ j ∈ range k, (∑ n ∈ range ((j+1)^2), a n) * (v ((j+1)^2) - v ((j+2)^2))) +
      (∑ n ∈ range (k^2), a n) * v ((k+1)^2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hle : k^2 ≤ (k+1)^2 := by gcongr; omega
    have hblock : ∑ n ∈ Ico (k^2) ((k+1)^2), a n * v (q1 n) =
        (∑ n ∈ Ico (k^2) ((k+1)^2), a n) * v ((k+1)^2) := by
      rw [sum_mul]
      exact sum_congr rfl fun n hn => by rw [q10 hn]
    change (∑ n ∈ range ((k+1)^2), _) = _
    rw [← sum_range_add_sum_Ico _ hle, ih, hblock, sum_range_succ]
    rw [← sum_range_add_sum_Ico a hle]
    ring

noncomputable def q12 (a : ℕ → ℂ) (k : ℕ) :=
  ∑ n ∈ range (k^2), a (n+1) / (n+1:ℕ)

theorem q13 (a : ℕ → ℂ) (k : ℕ) (w : ℂ) :
    ∑ n ∈ range (k^2), a (n+1) / (n+1:ℕ) * ((n+1:ℕ):ℂ)^w =
    (∑ n ∈ range (k^2), q4 a n w) +
    (∑ j ∈ range k, q7 (fun n => q12 a (n+1)) j (2*w)) +
    q12 a k * ((k+1:ℕ):ℂ)^(2*w) := by
  have split (n : ℕ) : a (n+1) / (n+1:ℕ) * ((n+1:ℕ):ℂ)^w =
      q4 a n w + a (n+1) / (n+1:ℕ) * (q1 n:ℂ)^w := by
    unfold q4
    ring
  simp_rw [split]
  rw [sum_add_distrib, q11 (fun n => a (n+1) / (n+1:ℕ)) (fun n => (n:ℂ)^w)]
  have hpow (b : ℕ) : ((b^2:ℕ):ℂ)^w = (b:ℂ)^(2*w) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (natCast_cpow_natCast_mul b 2 w).symm
  simp_rw [hpow]
  rw [← add_assoc]; rfl

end HarmonicTuples

namespace HarmonicTuples
open Set Complex Filter Finset
open scoped Topology

noncomputable def q14 (a : ℕ → ℂ) (s : ℂ) :=
  (∑' n, q4 a n (1-s)) +
  ∑' j, q7 (fun k => q12 a (k+1)) j (2*(1-s))

theorem q15 {a : ℕ → ℂ} {C : ℝ}
    (hm : ∀ k, ‖q12 a k‖ ≤ C)
    (ha : Summable fun n : ℕ => ‖a (n+1)‖ * ((n+1:ℕ):ℝ)^(-(3/2):ℝ)) :
    AnalyticOnNhd ℂ (q14 a) {s : ℂ | 1 < s.re} := by
  intro s hs
  change 1 < s.re at hs
  have h : (1-s).re < 0 := by simp; linarith
  have h' : (2*(1-s)).re < 0 := by simp; linarith
  have hlin : AnalyticAt ℂ (fun z : ℂ => 1-z) s := analyticAt_const.sub analyticAt_id
  have hlin2 : AnalyticAt ℂ (fun z : ℂ => 2*(1-z)) s := analyticAt_const.mul hlin
  exact ((q6 a ha _ h).comp hlin).add
    ((q9 (fun n => hm (n+1)) _ h').comp (f := fun z : ℂ => 2*(1-z)) (x := s) hlin2)

theorem q16 {a : ℕ → ℂ} {C : ℝ}
    (hm : ∀ k, ‖q12 a k‖ ≤ C)
    (ha : Summable fun n : ℕ => ‖a (n+1)‖ * ((n+1:ℕ):ℝ)^(-(3/2):ℝ))
    (s : ℂ) (hs : 1 < s.re) :
    Tendsto (fun k : ℕ => ∑ n ∈ range (k^2),
      a (n+1) / (n+1:ℕ) * ((n+1:ℕ):ℂ)^(1-s)) atTop (𝓝 (q14 a s)) := by
  let w := 1-s
  have hw : w.re < 0 := by dsimp [w]; simp; linarith
  have hq : (2*w).re < 0 := by simp; linarith
  have hc : Summable (fun n => q4 a n w) :=
    (ha.mul_left (2*‖w‖)).of_norm_bounded (fun n => q5 a n w hw)
  have harr := Real.summable_nat_rpow.mpr (show (2*w).re-1 < -1 by linarith)
  have hab : Summable (fun j => q7 (fun k => q12 a (k+1)) j (2*w)) :=
    (((summable_nat_add_iff 1).mpr harr).mul_left (C*‖2*w‖)).of_norm_bounded
      (fun n => q8 (fun k => hm (k+1)) hq le_rfl le_rfl n)
  have hcast : Tendsto (fun k : ℕ => ((k+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hp : Tendsto (fun k : ℕ => ((k+1:ℕ):ℝ)^(2*w).re) atTop (𝓝 0) := by
    simpa only [neg_neg, Function.comp_def] using (tendsto_rpow_neg_atTop (neg_pos.mpr hq)).comp hcast
  have hrem : Tendsto (fun k : ℕ => q12 a k * ((k+1:ℕ):ℂ)^(2*w)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun k => ?_) (by simpa only [mul_zero] using hp.const_mul C)
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega)]
    exact mul_le_mul_of_nonneg_right (hm k) (by positivity)
  have hlim := (((hc.hasSum.tendsto_sum_nat).comp (tendsto_pow_atTop (by decide : 2 ≠ 0))).add
    hab.hasSum.tendsto_sum_nat).add hrem
  simp_rw [q13]
  simpa [q14, w, Function.comp_def] using hlim

theorem q17 {a : ℕ → ℂ} {C : ℝ}
    (hm : ∀ k, ‖q12 a k‖ ≤ C)
    (ha : Summable fun n : ℕ => ‖a (n+1)‖ * ((n+1:ℕ):ℝ)^(-(3/2):ℝ))
    (s : ℂ) (hs : 1 < s.re) (hL : LSeriesSummable a s) :
    q14 a s = LSeries a s := by
  have hterm (n : ℕ) : a (n+1) / (n+1:ℕ) * ((n+1:ℕ):ℂ)^(1-s) = LSeries.term a s (n+1) := by
    have hn : ((n+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast (by omega : n+1 ≠ 0)
    rw [LSeries.term_of_ne_zero (by omega), cpow_sub _ _ hn, cpow_one]
    field_simp
  have h := q16 hm ha s hs
  simp_rw [hterm] at h
  have hl : HasSum (fun n : ℕ => LSeries.term a s (n+1)) (LSeries a s) := by
    simpa only [sum_range_one, LSeries.term_zero, sub_zero] using
      (hasSum_nat_add_iff' 1 (f := LSeries.term a s)).mpr (show HasSum (LSeries.term a s) (LSeries a s) from hL.LSeriesHasSum)
  exact tendsto_nhds_unique h (hl.tendsto_sum_nat.comp (tendsto_pow_atTop (by decide : 2 ≠ 0)))

end HarmonicTuples

namespace HarmonicTuples
open Finset
open scoped BigOperators

def q18 (B m d : ℕ) : Finset (Fin (m-1) → Fin (B+1)) :=
  univ.filter fun f => (∀ i, 2 ≤ (f i).val) ∧ (∏ i, (f i).val) = d

def q19 (m d : ℕ) : ℕ := (q18 d m d).card

lemma q20 {B m d : ℕ} {f : Fin (m-1) → Fin (B+1)} :
    f ∈ q18 B m d ↔ (∀ i, 2 ≤ (f i).val) ∧ (∏ i, (f i).val) = d := by
  simp [q18]

lemma q21 {B m d : ℕ} {f : Fin (m-1) → Fin (B+1)} (hf : f ∈ q18 B m d)
    (i : Fin (m-1)) : (f i).val ≤ d := by
  obtain ⟨h, he⟩ := q20.mp hf
  rw [← he]
  exact Finset.single_le_prod' (fun j _ => (show 1 ≤ (f j).val by have := h j; omega))
    (Finset.mem_univ i)

lemma q22 {B m d : ℕ} (hd : d ≤ B) : (q18 B m d).card = q19 m d := by
  classical
  let up (f : Fin (m-1) → Fin (d+1)) : Fin (m-1) → Fin (B+1) :=
    fun i => (f i).castLE (by omega)
  have hi : Function.Injective up := fun _ _ he => funext fun i => Fin.ext (congrArg (fun z : Fin (B+1) => z.val) (congrFun he i))
  have him : (q18 d m d).image up = q18 B m d := by
    ext v
    constructor
    · intro h
      obtain ⟨u, hu, rfl⟩ := mem_image.mp h
      have hh := (q20 (f := u)).mp hu
      exact q20.mpr hh
    · intro hv
      let u (i : Fin (m-1)) : Fin (d+1) := ⟨(v i).val, Nat.lt_succ_of_le (q21 hv i)⟩
      have hh := (q20 (f := v)).mp hv
      exact mem_image.mpr ⟨u, (q20 (f := u)).mpr hh, rfl⟩
  rw [← him, card_image_of_injective _ hi]
  rfl

lemma q23 {B m d : ℕ} {f : Fin (m-1) → Fin (B+1)} (hf : f ∈ q18 B m d) :
    2^(m-1) ≤ d := by
  have h := q20.mp hf
  rw [← h.2]
  simpa using (Finset.prod_le_prod (s := (univ : Finset (Fin (m-1))))
    (f := fun _ => (2 : ℕ)) (g := fun j => (f j).val) (by simp) (fun j _ => h.1 j))

lemma q24 {m d : ℕ} (h : Nat.log 2 d + 1 < m) : q19 m d = 0 := by
  have hpow := Nat.lt_pow_succ_log_self (b := 2) (by decide) d
  have hmono : 2^(Nat.log 2 d + 1) ≤ 2^(m-1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  apply Finset.card_eq_zero.mpr
  exact eq_empty_iff_forall_notMem.mpr fun f hf => (not_le_of_gt (hpow.trans_le hmono)) (q23 hf)

end HarmonicTuples

namespace HarmonicTuples
open scoped BigOperators

theorem q25 {ι : Type*} (s : Finset ι) (e : ι → ℕ) :
    (2 + ∑ i ∈ s, e i) * 2 ^ s.card ≤ 2 * ∏ i ∈ s, (2 + e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ]
    have h := Nat.mul_le_mul_left (2 + e i) ih
    nlinarith [Nat.zero_le (e i * (∑ j ∈ s, e j) * 2 ^ s.card)]

theorem q26 {ι : Type*} [Fintype ι] (f : ι → ℕ) (hf : ∀ i, 2 ≤ f i)
    (hprod : (∏ i, f i) < 2 ^ (Fintype.card ι + 1)) : (∑ i, (f i - 2)) ≤ 1 := by
  have h := q25 Finset.univ (fun i => f i - 2)
  have hr : ∀ i, 2 + (f i - 2) = f i := fun i => by have := hf i; omega
  simp only [hr, Finset.card_univ] at h
  rw [pow_succ] at hprod
  by_contra! bad
  have he := Nat.mul_le_mul_right (2 ^ Fintype.card ι) (show 4 ≤ 2 + ∑ i, (f i-2) by omega)
  omega

/-- There is only one endpoint tuple without a 3, and at most one
tuple with a 3 at any given position. -/
theorem q27 {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℕ)
    (hf : ∀ i, 2 ≤ f i) (hp : (∏ i, f i) < 2 ^ (Fintype.card ι + 1)) :
    ∃ j : Option ι, ∀ i, f i = if j = some i then 3 else 2 := by
  classical
  have he := q26 f hf hp
  by_cases hall : ∀ i, f i = 2
  · exact ⟨none, by simpa using hall⟩
  push Not at hall
  obtain ⟨j, hj⟩ := hall
  have hj' := hf j
  refine ⟨some j, fun i => ?_⟩
  have hi := hf i
  by_cases hij : j = i
  · subst i
    simp
    have h := Finset.single_le_sum (f := fun i => f i - 2)
      (s := Finset.univ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  · simp only [Option.some.injEq, if_neg hij]
    have h := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun i => f i - 2) (Finset.subset_univ ({i,j} : Finset ι))
      (fun _ _ _ => Nat.zero_le _)
    simp [Ne.symm hij] at h
    omega

/-- The cardinality bound includes the all-two tuple, so it applies
without deciding whether a single three actually fits the cutoff. -/
theorem q28 {ι : Type*} [Fintype ι] [DecidableEq ι] {b : ℕ}
    (T : Finset (ι → Fin b))
    (hf : ∀ t ∈ T, ∀ i, 2 ≤ (t i).val)
    (hp : ∀ t ∈ T, (∏ i, (t i).val) < 2^(Fintype.card ι + 1)) :
    T.card ≤ Fintype.card ι + 1 := by
  classical
  let toNat (t : ι → Fin b) : ι → ℕ := fun i => (t i).val
  let bump (j : Option ι) : ι → ℕ := fun i => if j = some i then 3 else 2
  have hinj : Function.Injective toNat := fun _ _ h =>
    funext (fun i => Fin.ext (congrFun h i))
  have hs : T.image toNat ⊆ Finset.univ.image bump := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨j, hj⟩ := q27 (toNat u) (hf u hu) (hp u hu)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, (funext hj).symm⟩
  calc
    T.card = (T.image toNat).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (Finset.univ.image bump).card := Finset.card_le_card hs
    _ ≤ (Finset.univ : Finset (Option ι)).card := Finset.card_image_le
    _ = _ := by simp

end HarmonicTuples

namespace HarmonicTuples
open OMA.S_mo_507471 Finset
open scoped BigOperators
noncomputable section

def q29 (m : ℕ) : ℝ := (-1 : ℝ)^m / m

/-- Dirichlet q30 of log(zeta)/(zeta-1), expressed using ordered factorizations. -/
def q30 (d : ℕ) : ℝ :=
  (if d = 1 then 1 else 0) - ∑ m ∈ Icc 2 (Nat.log 2 d + 1), q29 m * q19 m d

def q31 (x m : ℕ) : ℝ := ∑ f ∈ tuples x m, (1 : ℝ) / denominator x m f

theorem q32 {x m d : ℕ} (hd : d ≤ cutoff x) :
    ((tuples x m).filter (fun f => denominator x m f = d)) = q18 (cutoff x) m d := by
  apply Finset.ext
  intro f
  rw [mem_filter, q20]
  change (f ∈ (univ.filter _) ∧ _) ↔ _
  rw [mem_filter]
  simp only [mem_univ, true_and]
  unfold denominator
  constructor
  · rintro ⟨⟨h, _⟩, e⟩
    exact ⟨h, e⟩
  · rintro ⟨h, e⟩
    exact ⟨⟨h, e.le.trans hd⟩, e⟩

theorem q33 (x m : ℕ) :
    q31 x m = ∑ d ∈ range (cutoff x + 1), (q19 m d : ℝ) / d := by
  have hmap : ∀ f ∈ tuples x m, denominator x m f ∈ range (cutoff x + 1) := by
    intro f hf
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hf).2.2)
  unfold q31
  rw [← sum_fiberwise_of_maps_to hmap]
  refine sum_congr rfl fun d hd => ?_
  have he := q32 (x := x) (m := m) (Nat.le_of_lt_succ (mem_range.mp hd))
  calc
    _ = ∑ _f ∈ (tuples x m).filter (fun f => denominator x m f = d), (1:ℝ)/d := by
      apply sum_congr rfl
      intro f hf
      rw [(mem_filter.mp hf).2]
    _ = _ := by
      rw [sum_const, he, q22 (Nat.le_of_lt_succ (mem_range.mp hd))]
      simp [nsmul_eq_mul, div_eq_mul_inv]

theorem q34 {d N : ℕ} (hd : d ≤ N) :
    q30 d = (if d = 1 then 1 else 0) -
        ∑ m ∈ Icc 2 (Nat.log 2 N + 1), q29 m * q19 m d := by
  unfold q30
  congr 1
  apply sum_subset (Icc_subset_Icc_right (Nat.add_le_add_right (Nat.log_monotone hd) 1))
  intro m hm hn
  have hl := (mem_Icc.mp hm).1
  have hz : Nat.log 2 d + 1 < m := by
    by_contra! h
    exact hn (mem_Icc.mpr ⟨hl,h⟩)
  simp [q24 hz]

theorem q35 (x : ℕ) :
    ∑ d ∈ range (cutoff x + 1), q30 d / d =
    1 - ∑ m ∈ Icc 2 (Nat.log 2 (cutoff x)+1), q29 m * q31 x m := by
  have hpos : 1 ≤ cutoff x := by exact (show 0 < (x+1)^2 by positivity)
  calc
    _ = ∑ d ∈ range (cutoff x+1), ((if d=1 then (1:ℝ) else 0)/d -
        ∑ m ∈ Icc 2 (Nat.log 2 (cutoff x)+1), q29 m * (q19 m d / (d:ℝ))) := by
      refine sum_congr rfl fun d hd => ?_
      rw [q34 (Nat.le_of_lt_succ (mem_range.mp hd)), sub_div, sum_div]
      simp_rw [mul_div_assoc]
    _ = _ := by
      rw [sum_sub_distrib, sum_comm (s := range (cutoff x + 1)) (t := Icc 2 (Nat.log 2 (cutoff x)+1))]
      simp_rw [← mul_sum, ← q33]
      simp [ite_div, Nat.lt_succ_of_le hpos]

theorem q36 (x : ℕ) :
    approximateSum x / (2*(x:ℝ)+1) =
      1 - ∑ m ∈ Icc 2 (Nat.log 2 (cutoff x)), q29 m * q31 x m := by
  have hpos : 2*(x:ℝ)+1 ≠ 0 := by positivity
  apply (div_eq_iff hpos).mpr
  unfold approximateSum weightedSum q31 q29
  rw [sub_mul, one_mul, sum_mul]
  congr 1
  apply sum_congr rfl
  intro m _
  rw [mul_assoc, sum_mul]
  congr 1
  apply sum_congr rfl
  intro f _
  ring

end
end HarmonicTuples

namespace HarmonicTuples
open OMA.S_mo_507471 Finset

/-- The normalized site expression differs from the partial Dirichlet sum
by at most the reciprocal of the largest power of two below the cutoff. -/
theorem q37 (x : ℕ) (hx : 1 ≤ x) :
    |approximateSum x / (2*(x:ℝ)+1) -
        ∑ d ∈ range (cutoff x + 1), q30 d / d| ≤
      1 / (2:ℝ)^(Nat.log 2 (cutoff x)) := by
  let M := Nat.log 2 (cutoff x)
  have hM : 1 ≤ M := Nat.log_pos (by decide) (by unfold cutoff; nlinarith)
  have hMN : cutoff x < 2^(M+1) := Nat.lt_pow_succ_log_self (by decide) _
  let T := tuples x (M+1)
  have hcard : T.card ≤ M+1 := by
    apply le_trans (q28 T ?_ ?_)
    · simp
    · intro f hf
      exact (mem_filter.mp hf).2.1
    · intro f hf
      have h := (mem_filter.mp hf).2.2
      simpa using h.trans_lt hMN
  have hprod (f) (hf : f ∈ T) : 2^M ≤ denominator x (M+1) f := by
    have hlow := (mem_filter.mp hf).2.1
    have h := Finset.prod_le_prod (s := (univ : Finset (Fin ((M+1)-1))))
      (f := fun _ => (2 : ℕ)) (g := fun j => (f j).val) (by simp) (fun j _ => hlow j)
    simpa [denominator] using h
  have hpos : 0 < (2:ℝ)^M := by positivity
  have hmax : q31 x (M+1) ≤ (M+1 : ℕ) / (2:ℝ)^M := by
    calc
      _ ≤ ∑ _ ∈ T, (1:ℝ)/(2:ℝ)^M := by
        apply sum_le_sum
        intro f hf
        apply one_div_le_one_div_of_le hpos
        exact_mod_cast hprod f hf
      _ = (T.card:ℝ)/(2:ℝ)^M := by simp [nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ _ := by exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) hpos.le
  have hnon : 0 ≤ q31 x (M+1) := Finset.sum_nonneg fun _ _ => by positivity
  have hmpos : 0 < (M:ℝ)+1 := by positivity
  rw [q36, q35]
  change |(1 - ∑ m ∈ Icc 2 M, q29 m * q31 x m) -
            (1 - ∑ m ∈ Icc 2 (M+1), q29 m * q31 x m)| ≤ 1 / (2:ℝ)^M
  rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ M+1)]
  simp only [sub_sub_sub_cancel_left, add_sub_cancel_left, abs_mul, q29, abs_div,
    abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg hnon, Nat.cast_add, Nat.cast_one,
    abs_of_pos hmpos]
  calc
    _ ≤ (1/((M:ℝ)+1)) * (((M:ℝ)+1)/(2:ℝ)^M) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast hmax
    _ = _ := by field_simp

end HarmonicTuples

namespace HarmonicTuples
open Finset Filter OMA.S_mo_507471
open scoped Topology

noncomputable def q38 (N : ℕ) : ℝ :=
  ∑ d ∈ range (N+1), q30 d / d

theorem q39
    (h : Asymptotics.IsEquivalent atTop approximateSum (fun x : ℕ => (x : ℝ) / Real.log x)) :
    ∃ C : ℝ, ∀ j : ℕ, |q38 (j^2)| ≤ C := by
  obtain ⟨C, hC, hbound⟩ := Asymptotics.isBigO_iff'.mp h.isBigO
  have hlog : ∀ᶠ x : ℕ in atTop, 1 ≤ Real.log (x:ℝ) :=
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1)
  have h : ∀ᶠ x : ℕ in atTop, |q38 ((x+1)^2)| ≤ C + 1 := by
    filter_upwards [hbound,hlog,eventually_ge_atTop (1:ℕ)] with x hb hl hx
    have hden : 0 < 2*(x:ℝ)+1 := by positivity
    have hin : 0 ≤ (x:ℝ)/Real.log x := div_nonneg (by positivity) (by linarith)
    change ‖approximateSum x‖ ≤ C * ‖(x:ℝ)/Real.log x‖ at hb
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hin] at hb
    have hnorm : |approximateSum x / (2*(x:ℝ)+1)| ≤ C := by
      rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
      apply hb.trans
      apply mul_le_mul_of_nonneg_left _ hC.le
      have hdiv := div_le_self (by positivity : 0 ≤ (x:ℝ)) hl
      linarith
    have he := q37 x hx
    change |approximateSum x / _ - q38 ((x+1)^2)| ≤ _ at he
    have hp : 1 ≤ (2:ℝ)^(Nat.log 2 (cutoff x)) := one_le_pow₀ (by norm_num)
    have hrec := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hp
    rw [one_div_one] at hrec
    have habs := abs_le.mp (he.trans hrec)
    have habs' := abs_le.mp hnorm
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨k,hk⟩ := eventually_atTop.mp h
  let A (j : ℕ) := |q38 (j^2)|
  refine ⟨max (C+1) (∑ j ∈ range (k+1), A j), fun j => ?_⟩
  by_cases hj : j ≤ k
  · exact (single_le_sum (f := A) (fun i _ => abs_nonneg _) (mem_range.mpr (by omega))).trans (le_max_right _ _)
  · have hpos : 0 < j := by omega
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    exact (hk i (by omega)).trans (le_max_left _ _)

end HarmonicTuples

namespace HarmonicTuples
open Set Filter Complex

/-- A concrete form of the zero-transfer step for an Euler logarithm
approximated by vertical translates on a disk. -/
theorem q40 {f : ℂ → ℂ} {U : Set ℂ} {c : ℂ} {δ : ℝ}
    (hU : Bornology.IsBounded U) (hf : DiffContOnCl ℂ f U)
    (hc : c ∈ closure U) (hδ : 0 < δ) (hsmall : ‖f c‖ < δ)
    (hbd : ∀ z ∈ frontier U, δ ≤ ‖f z‖) : ∃ z ∈ closure U, f z = 0 := by
  by_contra! h
  have hi := Complex.norm_le_of_forall_mem_frontier_norm_le hU (hf.inv h)
    (C := δ⁻¹) (fun z hz => by
      change ‖(f z)⁻¹‖ ≤ δ⁻¹
      rw [norm_inv]
      exact inv_anti₀ hδ (hbd z hz)) hc
  change ‖(f c)⁻¹‖ ≤ δ⁻¹ at hi
  rw [norm_inv] at hi
  exact (not_le_of_gt hsmall) ((inv_le_inv₀ (norm_pos_iff.mpr (h c hc)) hδ).mp hi)

/-- A logarithm taking a nonzero value over zeta=1 obstructs any
holomorphic extension of its quotient by zeta-1. -/
theorem q41 {Z L F : ℂ → ℂ} {w s₀ : ℂ}
    (hZ : AnalyticOnNhd ℂ Z {s : ℂ | 1 < s.re})
    (hL : AnalyticOnNhd ℂ L {s : ℂ | 1 < s.re})
    (hF : AnalyticOnNhd ℂ F {s : ℂ | 1 < s.re})
    (hw : 1 < w.re)
    (heq : (fun s => (Z s - 1) * F s) =ᶠ[nhds w] L)
    (hs : 1 < s₀.re) (hz : Z s₀ = 1) (hl : L s₀ ≠ 0) : False := by
  have ha : AnalyticOnNhd ℂ (fun s => (Z s - 1) * F s) {s : ℂ | 1 < s.re} :=
    (hZ.sub analyticOnNhd_const).mul hF
  have he := ha.eqOn_of_preconnected_of_eventuallyEq hL
    (convex_halfSpace_re_gt 1).isPreconnected hw heq hs
  exact hl (by simpa [hz] using he.symm)
end HarmonicTuples

namespace HarmonicTuples
open Complex ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt Topology

noncomputable def q42 (n : ℕ) : ℂ := ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) / Real.log n
noncomputable def q43 := LSeries q42

theorem q44 (n : ℕ) (hn : n ≠ 0) : ‖q42 n‖ ≤ 1 := by
  by_cases he : n = 1
  · simp [he, q42]
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  simp only [q42, norm_div, norm_real, Real.norm_eq_abs,
    abs_of_nonneg (vonMangoldt_nonneg (n := n)), abs_of_pos hlog]
  exact (div_le_one hlog).mpr vonMangoldt_le_log

theorem q45 : AnalyticOnNhd ℂ q43 {s : ℂ | 1 < s.re} := by
  have hb := LSeries.abscissaOfAbsConv_le_of_le_const (f := q42) ⟨1,q44⟩
  apply (LSeries_analyticOnNhd q42).mono
  intro s hs
  exact hb.trans_lt (by exact_mod_cast (show 1 < s.re from hs))

theorem q46 {s : ℂ} (hs : 1 < s.re) : exp (q43 s) = riemannZeta s :=
  riemannZeta_eq_exp_LSeries hs

theorem q47 {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ -Complex.log (1-(r:ℂ)*z) = I * (2 * Real.arcsin (r/2) : ℝ) := by
  let θ := 2 * Real.arcsin (r/2)
  let w := I * ((-θ : ℝ) : ℂ)
  have hθ₁ : 0 ≤ θ := by
    dsimp [θ]
    exact mul_nonneg (by norm_num) (Real.arcsin_nonneg.mpr (by linarith))
  have hθ₂ : θ < Real.pi := by
    dsimp [θ]
    linarith [Real.arcsin_lt_pi_div_two.mpr (show r/2 < 1 by linarith)]
  have him : w.im = -θ := by simp [w]
  have hlog : Complex.log (exp w) = w := Complex.log_exp (by rw [him]; linarith) (by rw [him]; linarith [Real.pi_pos])
  have hn : ‖exp w - 1‖ = r := by
    rw [Complex.norm_exp_I_mul_ofReal_sub_one]
    have hs : -θ / 2 = -Real.arcsin (r/2) := by dsimp [θ]; ring
    rw [hs, Real.sin_neg, Real.sin_arcsin (by linarith) (by linarith)]
    rw [show 2 * -(r/2) = -r by ring, norm_neg, Real.norm_of_nonneg hr.le]
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine ⟨(1 - exp w)/(r:ℂ), ?_, ?_⟩
  · rw [norm_div, norm_sub_rev, hn, norm_real, Real.norm_of_nonneg hr.le, div_self hr.ne']
  · rw [show 1-(r:ℂ)*((1-exp w)/(r:ℂ)) = exp w by field_simp; ring, hlog]
    simp [w, θ]

end HarmonicTuples

namespace HarmonicTuples
open Set Filter Complex Finset OMA.S_mo_507471
open scoped Topology

noncomputable def q48 (n : ℕ) : ℂ := q30 n

lemma q49 (j : ℕ) : q12 q48 j = (q38 (j^2) : ℂ) := by
  unfold q12 q38 q48
  push_cast
  rw [Finset.sum_range_succ']
  simp

/-- An absolute convergence estimate and a nonzero Euler logarithm over zeta=1
suffice once the Dirichlet identity is known in a far-right neighborhood. -/
theorem q50
    (ha : Summable fun n : ℕ => ‖q48 (n+1)‖ * ((n+1:ℕ):ℝ)^(-(3/2):ℝ))
    {w s₀ : ℂ} (hw : 1 < w.re)
    (hnear : ∀ᶠ s in 𝓝 w, LSeriesSummable q48 s ∧
      (riemannZeta s-1)*LSeries q48 s = q43 s)
    (hs : 1 < s₀.re) (hz : riemannZeta s₀ = 1) (hl : q43 s₀ ≠ 0) :
    ¬ Asymptotics.IsEquivalent atTop approximateSum (fun x : ℕ => (x : ℝ) / Real.log x) := by
  intro h
  obtain ⟨C,hC⟩ := q39 h
  have hm (j : ℕ) : ‖q12 q48 j‖ ≤ C := by
    rw [q49, norm_real, Real.norm_eq_abs]
    exact hC j
  have hZ : AnalyticOnNhd ℂ riemannZeta {s : ℂ | 1 < s.re} := by
    intro s hs
    have hs' : s ≠ 1 := by intro he; subst s; exact (lt_irrefl (1:ℝ)) hs
    exact differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton s hs'
  apply q41 hZ q45 (q15 hm ha) hw _ hs hz hl
  have ho : ∀ᶠ s : ℂ in 𝓝 w, 1 < s.re := (isOpen_lt continuous_const continuous_re).mem_nhds hw
  filter_upwards [hnear, ho] with s hh hs'
  rw [q17 hm ha s hs' hh.1]
  exact hh.2

end HarmonicTuples

namespace HarmonicTuples
open BigOperators Finset

theorem q51 {ι : Type*} [Fintype ι] (p : ι → Nat.Primes)
    (hp : Function.Injective p) (a : ι → ℕ) (i : ι) :
    (∏ j, (p j).val ^ a j).factorization (p i).val = a i := by
  classical
  rw [Nat.factorization_prod_apply (fun j _ => pow_ne_zero _ (p j).prop.ne_zero)]
  rw [Finset.sum_eq_single i]
  · exact Nat.factorization_pow_self (p i).prop
  · intro j _ hji
    have hj : (p j).val ≠ (p i).val := fun h => hji (hp (Subtype.ext h))
    simp [Nat.factorization_pow, (p j).prop.factorization, hj]
  · simp

theorem q52 {ι : Type*} [Fintype ι] (p : ι → Nat.Primes)
    (hp : Function.Injective p) (a : ι → ℤ)
    (ha : ∑ i, (a i : ℝ) * Real.log (p i).val = 0) : ∀ i, a i = 0 := by
  let plus (i : ι) := (a i).toNat
  let minus (i : ι) := (-(a i)).toNat
  have hsplit (i : ι) : (a i : ℝ) = (plus i : ℝ) - (minus i : ℝ) := by
    exact_mod_cast (show a i = (plus i : ℤ) - (minus i : ℤ) by dsimp [plus,minus]; omega)
  simp_rw [hsplit, sub_mul] at ha
  rw [sum_sub_distrib, sub_eq_zero] at ha
  have exponentiate (e : ι → ℕ) :
      Real.exp (∑ i, (e i : ℝ)*Real.log (p i).val) = ((∏ i, (p i).val ^ e i : ℕ) : ℝ) := by
    rw [Real.exp_sum, Nat.cast_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [Real.exp_nat_mul, Real.exp_log (by exact_mod_cast (p i).prop.pos), Nat.cast_pow]
  have h := congrArg Real.exp ha
  rw [exponentiate, exponentiate] at h
  have he : (∏ i, (p i).val ^ plus i) = ∏ i, (p i).val ^ minus i := by exact_mod_cast h
  intro i
  have hs := congrArg (fun n : ℕ => n.factorization (p i).val) he
  change (∏ j, (p j).val ^ plus j).factorization (p i).val =
    (∏ j, (p j).val ^ minus j).factorization (p i).val at hs
  rw [q51 p hp, q51 p hp] at hs
  dsimp [plus,minus] at hs
  omega

end HarmonicTuples

namespace HarmonicTuples
open UnitAddTorus AddCircle Set Complex MeasureTheory Metric
open scoped Topology BigOperators

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private lemma q53 {d : Type*} [Fintype d] (n : d → ℤ) (x y : UnitAddTorus d) :
    mFourier n (x+y) = mFourier n x * mFourier n y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply,
    smul_add, AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

lemma q54 {d : Type*} [Fintype d] (f : C(UnitAddTorus d,ℂ))
    (n : d → ℤ) (u : UnitAddTorus d) (h : ∀ x, f (u+x) = f x)
    (hu : mFourier (-n) u ≠ 1) : mFourierCoeff f n = 0 := by
  have eq := integral_add_left_eq_self u (μ := volume)
    (f := fun x : UnitAddTorus d => mFourier (-n) x * f x)
  simp only [q53, h, mul_assoc, integral_const_mul] at eq
  change mFourier (-n) u * mFourierCoeff f n = mFourierCoeff f n at eq
  by_contra hn
  exact hu ((mul_eq_right₀ hn).mp eq)

theorem q55 {d : Type*} [Fintype d] (H : AddSubgroup (UnitAddTorus d))
    (h : ∀ n : d → ℤ, n ≠ 0 → ∃ u ∈ H, mFourier n u ≠ 1) : Dense (H : Set (UnitAddTorus d)) := by
  classical
  let S : Set (UnitAddTorus d) := H
  let f : C(UnitAddTorus d,ℂ) := ⟨fun x => (infDist x S : ℝ), continuous_ofReal.comp (continuous_infDist_pt S)⟩
  have fixed {u : UnitAddTorus d} (hu : u ∈ H) (x : UnitAddTorus d) : f (u+x) = f x := by
    have himg : (fun v => u+v) '' S = S := by
      ext v
      constructor
      · rintro ⟨b,hb,rfl⟩
        exact H.add_mem hu hb
      · intro hv
        exact ⟨v-u, H.sub_mem hv hu, by abel⟩
    have hi := infDist_image (x := x) (t := S) (isometry_add_left u)
    change (↑(infDist (u+x) S) : ℂ) = ↑(infDist x S)
    exact_mod_cast (himg ▸ hi)
  have hz (n : d → ℤ) (hn : n ≠ 0) : mFourierCoeff f n = 0 := by
    obtain ⟨u,hu,hh⟩ := h (-n) (neg_ne_zero.mpr hn)
    exact q54 f n u (fixed hu) hh
  have hsum : Summable (mFourierCoeff f) := summable_of_ne_finset_zero (s := {0})
    (fun n hn => hz n (by simpa using hn))
  have const (v : UnitAddTorus d) : mFourierCoeff f 0 = f v := by
    have hh := (hasSum_mFourier_series_apply_of_summable hsum v).tsum_eq
    rw [tsum_eq_single 0 (fun n hn => by rw [hz n hn, zero_smul]), mFourier_zero] at hh
    simpa using hh
  intro x
  apply (mem_closure_iff_infDist_zero ⟨0,H.zero_mem⟩).mpr
  have he := (const x).symm.trans (const 0)
  change ((infDist x S : ℝ):ℂ) = ((infDist 0 S : ℝ):ℂ) at he
  rw [infDist_zero_of_mem (show (0:UnitAddTorus d) ∈ S from H.zero_mem)] at he
  exact_mod_cast he

noncomputable def q56 {d : Type*} (p : d → Nat.Primes) : ℝ →+ UnitAddTorus d where
  toFun t i := (t*Real.log (p i).val : ℝ)
  map_zero' := by ext i; simp
  map_add' a b := by ext i; simp [add_mul]

theorem q57 {d : Type*} [Fintype d] (p : d → Nat.Primes) (n : d → ℤ) (t : ℝ) :
    mFourier n (q56 p t) =
    Complex.exp (2*(Real.pi:ℂ)*I*t*↑(∑ i, (n i:ℝ)*Real.log (p i).val)) := by
  change (∏ i, fourier (n i) ((t*Real.log (p i).val : ℝ) : UnitAddCircle)) = _
  simp only [fourier_coe_apply, ofReal_one, div_one]
  rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

theorem q58 {d : Type*} [Fintype d] (p : d → Nat.Primes) (hp : Function.Injective p) :
    DenseRange (q56 p) := by
  apply q55 (q56 p).range
  intro n hn
  let D := ∑ i, (n i:ℝ)*Real.log (p i).val
  have hD : D ≠ 0 := by
    intro hd
    exact hn (funext (q52 p hp n hd))
  let t := (2*D)⁻¹
  refine ⟨q56 p t, ⟨t,rfl⟩, ?_⟩
  rw [q57]
  change Complex.exp (2*(Real.pi:ℂ)*I*(t:ℂ)*(D:ℂ)) ≠ 1
  have he : 2*(Real.pi:ℂ)*I*(t:ℂ)*(D:ℂ) = Real.pi*I := by
    dsimp [t]
    push_cast
    field_simp [hD]
  rw [he, Complex.exp_pi_mul_I]
  norm_num

end HarmonicTuples

namespace HarmonicTuples
open Set Filter Real Finset
open scoped Topology

noncomputable def q59 (p : Nat.Primes) (x : ℝ) :=
  2*arcsin ((p : ℝ)^(-x)/2)

noncomputable def q60 (x : ℝ) := ∑' p, q59 p x

private lemma q61 (p : Nat.Primes) : (1:ℝ) < p := by exact_mod_cast p.prop.one_lt

lemma q62 (p : Nat.Primes) {x : ℝ} (hx : 0 ≤ x) :
    (p : ℝ)^(-x) ≤ q59 p x ∧ q59 p x ≤ π/2 * (p : ℝ)^(-x) := by
  let r := (p : ℝ)^(-x)
  have hp := q61 p
  have hr : 0 < r := Real.rpow_pos_of_pos (by linarith) _
  have h1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp.le (neg_nonpos.mpr hx)
  have ha : 0 ≤ arcsin (r/2) := arcsin_nonneg.mpr (by positivity)
  have he := sin_arcsin (by linarith : -1 ≤ r/2) (by linarith : r/2 ≤ 1)
  have hl := sin_le ha
  have hu := mul_le_sin ha (arcsin_le_pi_div_two _)
  rw [he] at hl hu
  field_simp [pi_ne_zero] at hu
  change r ≤ 2*arcsin (r/2) ∧ 2*arcsin (r/2) ≤ π/2*r
  constructor <;> linarith

lemma q63 (p : Nat.Primes) : Continuous (q59 p) := by
  unfold q59
  have hp := q61 p
  fun_prop (disch := linarith)

lemma q64 (p : Nat.Primes) {x a : ℝ} (ha : 1 < a) (hx : a ≤ x) :
    ‖q59 p x‖ ≤ π/2 * (p : ℝ)^(-a) := by
  have h := q62 p (show 0 ≤ x by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg ((Real.rpow_nonneg (by positivity) _).trans h.1)]
  exact h.2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (q61 p).le (neg_le_neg hx)) (by positivity))

lemma q65 {a : ℝ} (ha : 1 < a) : Summable fun p : Nat.Primes => π/2 * (p:ℝ)^(-a) :=
  (Nat.Primes.summable_rpow.mpr (by linarith : -a < -1)).mul_left _

lemma q66 {x : ℝ} (hx : 1 < x) : Summable fun p => q59 p x :=
  (q65 hx).of_norm_bounded (fun p => q64 p hx le_rfl)

lemma q67 {a : ℝ} (ha : 1 < a) : ContinuousOn q60 (Ici a) :=
  continuousOn_tsum (fun p => (q63 p).continuousOn) (q65 ha)
    (fun p _ hx => q64 p ha hx)

lemma q68 : Tendsto q60 atTop (𝓝 0) := by
  have h (p : Nat.Primes) : Tendsto (q59 p) atTop (𝓝 0) := by
    have hr := (tendsto_rpow_atBot_of_base_gt_one _ (q61 p)).comp tendsto_neg_atTop_atBot
    have hr2 : Tendsto (fun x : ℝ => (p:ℝ)^(-x)/2) atTop (𝓝 0) := by simpa [Function.comp_def] using hr.div_const 2
    have h := (continuous_arcsin.tendsto 0).comp hr2
    unfold q59
    simpa [Function.comp_def] using h.const_mul 2
  have H := tendsto_tsum_of_dominated_convergence (q65 (by norm_num : (1:ℝ)<2))
    (f := fun x p => q59 p x) (g := fun _ => (0:ℝ)) h
    ((eventually_ge_atTop (2:ℝ)).mono (fun x hx p => q64 p (by norm_num) hx))
  unfold q60
  simpa only [tsum_zero] using H

lemma q69 (T : ℝ) (hT : 0 < T) : ∃ σ : ℝ, 1 < σ ∧ q60 σ = T := by
  classical
  have hfin : ∃ A : Finset Nat.Primes, T < ∑ p ∈ A, (1:ℝ)/p := by
    by_contra! hc
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun p => by positivity) hc)
  obtain ⟨A,hA⟩ := hfin
  have hAt : T < ∑ p ∈ A, q59 p 1 := by
    apply hA.trans_le
    apply sum_le_sum
    intro p _
    simpa [one_div, Real.rpow_neg_one] using (q62 p (by norm_num : (0:ℝ) ≤ 1)).1
  have hct : Continuous (fun x : ℝ => ∑ p ∈ A, q59 p x) :=
    continuous_finsetSum _ fun p _ => q63 p
  have hnear : ∀ᶠ x : ℝ in 𝓝[>] 1, T < ∑ p ∈ A, q59 p x :=
    nhdsWithin_le_nhds (hct.continuousAt.eventually (Ioi_mem_nhds hAt))
  obtain ⟨a,haT,ha⟩ := (hnear.and (self_mem_nhdsWithin : Ioi (1:ℝ) ∈ 𝓝[>] 1)).exists
  have hag : T ≤ q60 a := haT.le.trans ((q66 ha).sum_le_tsum A
    (fun p _ => ((Real.rpow_nonneg (by positivity) _).trans (q62 p (by linarith : 0 ≤ a)).1)))
  have hfar : ∀ᶠ b : ℝ in atTop, q60 b < T := q68 (Iio_mem_nhds hT)
  obtain ⟨b,hb,hab⟩ := (hfar.and (eventually_ge_atTop a)).exists
  obtain ⟨σ,hσ,hval⟩ := intermediate_value_Icc' hab ((q67 ha).mono Icc_subset_Ici_self)
    (show T ∈ Icc (q60 b) (q60 a) from ⟨hb.le,hag⟩)
  exact ⟨σ,lt_of_lt_of_le ha hσ.1,hval⟩

end HarmonicTuples

namespace HarmonicTuples
open Complex Set Filter
open scoped Topology

noncomputable def q70 (z : Nat.Primes → ℂ) (p : Nat.Primes) (s : ℂ) :=
  -Complex.log (1-z p*(p:ℂ)^(-s))

noncomputable def q71 (z : Nat.Primes → ℂ) (s : ℂ) := ∑' p, q70 z p s

lemma q72 (z : Nat.Primes → ℂ) (hz : ∀ p, ‖z p‖ = 1) (p : Nat.Primes)
    {s : ℂ} {a : ℝ} (ha : 1 < a) (hs : a ≤ s.re) :
    ‖q70 z p s‖ ≤ (3/2:ℝ)*(p:ℝ)^(-a) := by
  have he : ‖z p*(p:ℂ)^(-s)‖ = (p:ℝ)^(-s.re) := by
    rw [norm_mul, hz, one_mul, norm_natCast_cpow_of_pos p.prop.pos, neg_re]
  have hhalf : ‖-(z p*(p:ℂ)^(-s))‖ ≤ 1/2 := by
    rw [norm_neg, norm_mul, hz, one_mul]
    exact norm_prime_cpow_le_one_half p (ha.trans_le hs)
  unfold q70
  rw [norm_neg, sub_eq_add_neg]
  refine (Complex.norm_log_one_add_half_le_self hhalf).trans ?_
  rw [norm_neg, he]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast p.prop.one_lt.le) (neg_le_neg hs)) (by norm_num)

lemma q73 {z : Nat.Primes → ℂ} (hz : ∀ p, ‖z p‖ = 1) :
    AnalyticOnNhd ℂ (q71 z) {s : ℂ | 1 < s.re} := by
  intro s hs
  change 1 < s.re at hs
  obtain ⟨a,ha,has⟩ := exists_between hs
  let U := {w : ℂ | a < w.re}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_re
  have hb := (Nat.Primes.summable_rpow.mpr (show -a < -1 by linarith)).mul_left (3/2:ℝ)
  apply (Complex.differentiableOn_tsum_of_summable_norm hb _ ho _).analyticOnNhd ho s has
  · intro p w hw
    have hn : (p:ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
    have hhalf := norm_prime_cpow_le_one_half p (ha.trans (show a < w.re from hw))
    have hsl : 1 - z p*(p:ℂ)^(-w) ∈ slitPlane := by
      rw [sub_eq_add_neg]
      apply mem_slitPlane_of_norm_lt_one
      rw [norm_neg, norm_mul, hz, one_mul]
      exact hhalf.trans_lt (by norm_num)
    exact (((differentiableAt_const _).sub ((differentiableAt_id.neg.const_cpow (.inl hn)).const_mul _)).clog hsl).neg.differentiableWithinAt
  · exact fun p _ hw => q72 z hz p ha (le_of_lt hw)

theorem q74 :
    ∃ (σ : ℝ) (z : Nat.Primes → ℂ), 1 < σ ∧ (∀ p, ‖z p‖ = 1) ∧
      q71 z σ = I*(2*Real.pi : ℝ) := by
  obtain ⟨σ,hσ,he⟩ := q69 (2*Real.pi) (by positivity)
  have hp (p : Nat.Primes) : 0 < (p:ℝ)^(-σ) ∧ (p:ℝ)^(-σ) < 1 := by
    have ht : (1:ℝ) < p := by exact_mod_cast p.prop.one_lt
    exact ⟨Real.rpow_pos_of_pos (by linarith) _, Real.rpow_lt_one_of_one_lt_of_neg ht (by linarith)⟩
  choose z hz hval using fun p => q47 (hp p).1 (hp p).2
  refine ⟨σ,z,hσ,hz,?_⟩
  have h (p : Nat.Primes) : q70 z p σ = I*(q59 p σ : ℝ) := by
    unfold q70
    have hpcast : ((p:ℂ)^(-(σ:ℂ))) = ((p:ℝ)^(-σ) : ℝ) := by
      rw [← Complex.ofReal_neg, Complex.ofReal_cpow (by positivity)]
      rfl
    rw [hpcast, mul_comm (z p)]
    exact hval p
  unfold q71
  simp_rw [h]
  rw [tsum_mul_left, ← Complex.ofReal_tsum, ← he]
  rfl

end HarmonicTuples

namespace HarmonicTuples
open Set AddCircle Complex Filter
open scoped Topology

theorem q75 (y : Nat.Primes → UnitAddCircle) :
    ∃ t : ℕ → ℝ, ∀ p, Tendsto (fun n => ((t n*Real.log p.val : ℝ) : UnitAddCircle)) atTop (𝓝 (y p)) := by
  classical
  let A (n : ℕ) : Finset Nat.Primes := (Finset.range n).subtype Nat.Prime
  have h (n : ℕ) := Metric.denseRange_iff.mp (q58
    (fun p : A n => p.val) Subtype.val_injective) (fun p => y p.val)
    (1/((n:ℝ)+1)) (by positivity)
  choose t ht using h
  refine ⟨t, fun p => ?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [eventually_gt_atTop p.val] with n hn
  have hp : p ∈ A n := Finset.mem_subtype.mpr (Finset.mem_range.mpr hn)
  have hh := (dist_le_pi_dist (fun q : A n => y q.val) (q56 (fun q : A n => q.val) (t n)) ⟨p,hp⟩).trans (ht n).le
  rw [dist_comm]
  exact hh

noncomputable def q76 (t : ℝ) (p : Nat.Primes) : Circle :=
  toCircle ((t*Real.log p.val : ℝ) : UnitAddCircle)

theorem q77 : DenseRange q76 := by
  intro z
  let e := AddCircle.homeomorphCircle (T := (1:ℝ)) one_ne_zero
  obtain ⟨t,ht⟩ := q75 (fun p => e.symm (z p))
  have hseq : Tendsto (fun n => q76 (t n)) atTop (𝓝 z) := by
    apply tendsto_pi_nhds.mpr
    intro p
    have h := (e.continuous.tendsto _).comp (ht p)
    rw [e.apply_symm_apply] at h
    simpa only [e, homeomorphCircle_apply, Function.comp_def, q76] using h
  exact mem_closure_of_tendsto hseq (Eventually.of_forall fun n => ⟨t n,rfl⟩)

theorem q78 (t : ℝ) (p : Nat.Primes) :
    (q76 t p : ℂ) = (p : ℂ)^(I * (2*Real.pi*t : ℝ)) := by
  rw [q76, toCircle_apply_mk, Circle.coe_exp, Complex.cpow_def_of_ne_zero
    (by exact_mod_cast p.prop.ne_zero : (p:ℂ) ≠ 0)]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity)]
  push_cast
  congr 1
  ring

end HarmonicTuples

namespace HarmonicTuples
open Set Complex Filter
open scoped Topology

noncomputable def q79 (z : Nat.Primes → Circle) := q71 (fun p => (z p : ℂ))

theorem q80 (z : Nat.Primes → Circle) (s : ℂ) (hs : 1 < s.re) :
    ContinuousAt (fun q : (Nat.Primes → Circle) × ℂ => q79 q.1 q.2) (z,s) := by
  obtain ⟨a,ha,has⟩ := exists_between hs
  let U := {q : (Nat.Primes → Circle) × ℂ | a < q.2.re}
  have ho : IsOpen U := isOpen_lt continuous_const (continuous_re.comp continuous_snd)
  have hb := (Nat.Primes.summable_rpow.mpr (show -a < -1 by linarith)).mul_left (3/2:ℝ)
  apply ContinuousOn.continuousAt (s := U) _ (ho.mem_nhds has)
  refine continuousOn_tsum (f := fun p (q : (Nat.Primes → Circle) × ℂ) =>
    q70 (fun r => (q.1 r : ℂ)) p q.2) ?_ hb ?_
  · intro p q hq
    have hp : (p:ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
    have hsl : 1 - (q.1 p : ℂ)*(p:ℂ)^(-q.2) ∈ slitPlane := by
      rw [sub_eq_add_neg]
      apply mem_slitPlane_of_norm_lt_one
      rw [norm_neg, norm_mul, Circle.norm_coe, one_mul]
      exact (norm_prime_cpow_le_one_half p (ha.trans (show a < q.2.re from hq))).trans_lt (by norm_num)
    apply ContinuousAt.continuousWithinAt
    have harg : ContinuousAt (fun v : (Nat.Primes → Circle) × ℂ => 1 - (v.1 p : ℂ)*(p:ℂ)^(-v.2)) q := by
      have hev : Continuous (fun v : (Nat.Primes → Circle) × ℂ => (v.1 p : ℂ)) :=
        continuous_subtype_val.comp ((continuous_apply p).comp continuous_fst)
      exact continuousAt_const.sub (hev.continuousAt.mul (continuous_snd.continuousAt.neg.const_cpow (.inl hp)))
    exact (harg.clog hsl).neg
  · exact fun p q hq => q72 _ (fun _ => Circle.norm_coe _) p ha (le_of_lt hq)

theorem q81 (z : Nat.Primes → Circle) :
    Tendsto (fun x : ℝ => q79 z x) atTop (𝓝 0) := by
  have hb := (Nat.Primes.summable_rpow.mpr (show -(2:ℝ) < -1 by norm_num)).mul_left (3/2:ℝ)
  have hpt (p : Nat.Primes) : Tendsto (fun x : ℝ => q70 (fun q => (z q:ℂ)) p x) atTop (𝓝 0) := by
    have hp : (1:ℝ) < p := by exact_mod_cast p.prop.one_lt
    have ht := (tendsto_rpow_atBot_of_base_gt_one _ hp).comp tendsto_neg_atTop_atBot
    apply squeeze_zero_norm' _ (by simpa only [mul_zero, Function.comp_def] using ht.const_mul (3/2:ℝ))
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact q72 _ (fun _ => Circle.norm_coe _) p hx (by simp)
  have h := tendsto_tsum_of_dominated_convergence hb
    (f := fun (x:ℝ) p => q70 (fun q => (z q:ℂ)) p x) (g := fun _ => (0:ℂ)) hpt
    ((eventually_ge_atTop (2:ℝ)).mono fun x hx p => q72 _ (fun _ => Circle.norm_coe _) p (by norm_num) hx)
  simpa only [tsum_zero, q79, q71] using h

theorem q82 {s : ℂ} (hs : 1 < s.re) :
    (∑' p : Nat.Primes, -Complex.log (1-(p:ℂ)^(-s))) = q43 s := by
  unfold q43 q42
  simpa [MulChar.one_apply <| isUnit_of_subsingleton _] using!
    DirichletCharacter.eulerProduct_log_eq_LSeries (1 : DirichletCharacter ℂ 1) hs

theorem q83 (t : ℝ) (s : ℂ) (hs : 1 < s.re) :
    q79 (q76 t) s = q43 (s-I*(2*Real.pi*t : ℝ)) := by
  have hw : 1 < (s-I*(2*Real.pi*t:ℝ)).re := by simpa using hs
  rw [← q82 hw]
  unfold q79 q71
  refine tsum_congr fun p => ?_
  unfold q70
  dsimp only
  rw [q78, ← Complex.cpow_add _ _ (by exact_mod_cast p.prop.ne_zero : (p:ℂ) ≠ 0)]
  rw [show I*(2*Real.pi*t : ℝ) + -s = -(s-I*(2*Real.pi*t : ℝ)) by ring]

end HarmonicTuples

namespace HarmonicTuples
open Complex Set Filter Metric
open scoped Topology

theorem q84 {P : Type*} [TopologicalSpace P] {F : P → ℂ → ℂ} {U : Set ℂ}
    (ho : IsOpen U) (hU : IsPreconnected U)
    (ha : ∀ p, AnalyticOnNhd ℂ (F p) U)
    (hc : ∀ p s, s ∈ U → ContinuousAt (fun q : P × ℂ => F q.1 q.2) (p,s))
    (p : P) {c v : ℂ} (hcU : c ∈ U) (hv : F p c = v)
    (hn : ∃ s ∈ U, F p s ≠ v) : ∀ᶠ q in 𝓝 p, ∃ s ∈ U, F q s = v := by
  have hne : ¬ (∀ᶠ s in 𝓝 c, F p s = v) := by
    intro h
    obtain ⟨s,hs,hns⟩ := hn
    exact hns ((ha p).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hU hcU h hs)
  have hpun := ((ha p c hcU).eventually_eq_or_eventually_ne (g := fun _ => v) analyticAt_const).resolve_left hne
  have hnh : ∀ᶠ s in 𝓝 c, s ∈ U := ho.mem_nhds hcU
  obtain ⟨r,hr,hball⟩ := nhds_basis_closedBall.mem_iff.mp
    (hnh.and (eventually_nhdsWithin_iff.mp hpun))
  have hsub : closedBall c r ⊆ U := fun s hs => (hball hs).1
  have hbd {s} (hs : s ∈ sphere c r) : F p s ≠ v :=
    (hball (sphere_subset_closedBall hs)).2 (ne_of_mem_sphere hs hr.ne')
  have hsn : (sphere c r).Nonempty := NormedSpace.sphere_nonempty.mpr hr.le
  obtain ⟨m,hm,hmin⟩ := (isCompact_sphere c r).exists_isMinOn hsn
    ((((ha p).continuousOn.sub continuousOn_const).norm).mono (sphere_subset_closedBall.trans hsub) :
      ContinuousOn (fun s => ‖F p s - v‖) (sphere c r))
  let δ := ‖F p m-v‖/2
  have hδ : 0 < δ := half_pos (norm_sub_pos_iff.mpr (hbd hm))
  have hed : ∀ᶠ q in 𝓝 p, ∀ s ∈ sphere c r, δ < ‖F q s-v‖ := by
    apply (isCompact_sphere c r).eventually_forall_of_forall_eventually
    intro s hs
    have hlt : δ < ‖F p s-v‖ := (half_lt_self (norm_sub_pos_iff.mpr (hbd hm))).trans_le (hmin hs)
    exact (((hc p s (hsub (sphere_subset_closedBall hs))).sub continuousAt_const).norm).eventually
      (Ioi_mem_nhds hlt)
  have hcent : ContinuousAt (fun q => ‖F q c-v‖) p :=
    (((hc p c hcU).comp (f := fun q : P => (q,c)) (x := p) (continuousAt_id.prodMk continuousAt_const)).sub continuousAt_const).norm
  have hsmall := hcent.eventually (Iio_mem_nhds (show ‖F p c-v‖ < δ by simpa [hv] using hδ))
  filter_upwards [hed,hsmall] with q hq hqsmall
  have hd := ((ha q).differentiableOn.sub (differentiableOn_const v)).diffContOnCl_ball hsub
  obtain ⟨s,hs,hz⟩ := q40 (f := fun s => F q s-v) isBounded_ball hd
    (subset_closure (mem_ball_self hr)) hδ hqsmall (fun s hs => (hq s (frontier_ball_subset_sphere hs)).le)
  exact ⟨s,hsub (closure_ball_subset_closedBall hs),sub_eq_zero.mp hz⟩

end HarmonicTuples

namespace HarmonicTuples
open Set Complex Filter
open scoped Topology

theorem q85 : ∃ s : ℂ, 1 < s.re ∧ q43 s = I*(2*Real.pi:ℝ) := by
  obtain ⟨σ,z,hσ,hz,hval⟩ := q74
  let u (p : Nat.Primes) : Circle := ⟨z p, mem_sphere_zero_iff_norm.mpr (hz p)⟩
  let v : ℂ := I*(2*Real.pi:ℝ)
  have hv : v ≠ 0 := mul_ne_zero I_ne_zero (by dsimp; exact_mod_cast (by positivity : (2*Real.pi:ℝ) ≠ 0))
  have hn : ∃ s ∈ {s : ℂ | 1 < s.re}, q79 u s ≠ v := by
    have h := (q81 u).eventually (isOpen_compl_singleton.mem_nhds (show (0:ℂ) ∈ ({v}ᶜ : Set ℂ) from hv.symm))
    obtain ⟨x,hx,hx'⟩ := (h.and (eventually_gt_atTop (1:ℝ))).exists
    exact ⟨x,hx',hx⟩
  have hstable := q84 (F := q79) (U := {s : ℂ | 1 < s.re})
    (isOpen_lt continuous_const continuous_re) (convex_halfSpace_re_gt 1).isPreconnected
    (fun q => q73 (fun p => Circle.norm_coe (q p))) q80 u hσ hval hn
  have hfreq := mem_closure_iff_frequently.mp (q77 u)
  obtain ⟨_,⟨t,rfl⟩,s,hs,he⟩ := (hfreq.and_eventually hstable).exists
  refine ⟨s-I*(2*Real.pi*t : ℝ), by simpa using hs, ?_⟩
  rwa [q83 t s hs] at he

theorem q86 : ∃ s : ℂ, 1 < s.re ∧ riemannZeta s = 1 ∧ q43 s ≠ 0 := by
  obtain ⟨s,hs,he⟩ := q85
  refine ⟨s,hs,?_,?_⟩
  · rw [← q46 hs, he, mul_comm]
    push_cast
    exact Complex.exp_two_pi_mul_I
  · rw [he]
    exact mul_ne_zero I_ne_zero (by exact_mod_cast (by positivity : (2*Real.pi:ℝ) ≠ 0))

end HarmonicTuples

namespace HarmonicTuples
open Set Complex Metric

noncomputable def q87 (w : ℂ) := (dslope Complex.exp 0 w)⁻¹

lemma q88 (w : ℂ) (hw : ‖w‖ ≤ 3) :
    (exp w-1) * q87 w = w := by
  have hlog : log (exp w) = w := Complex.log_exp
    (by linarith [abs_le.mp ((abs_im_le_norm w).trans hw), Real.pi_gt_three])
    (by linarith [abs_le.mp ((abs_im_le_norm w).trans hw), Real.pi_gt_three])
  by_cases hn : w = 0
  · simp [hn]
  have he : exp w ≠ 1 := by intro h; simp [h, eq_comm, hn] at hlog
  unfold q87
  rw [dslope_of_ne _ hn, slope_def_module]
  simp [smul_eq_mul, sub_ne_zero.mpr he, field]

theorem q89 :
    ∃ c : ℕ → ℂ, Summable (fun n => ‖c n‖*(2:ℝ)^n) ∧
      ∀ w : ℂ, ‖w‖ < 3 → HasSum (fun n => c n*w^n) (q87 w) := by
  have hd : DifferentiableOn ℂ (dslope exp 0) (closedBall 0 (3:ℝ)) :=
    (Complex.differentiableOn_dslope (closedBall_mem_nhds _ (by norm_num))).mpr
      differentiable_exp.differentiableOn
  have hn (w : ℂ) (hw : w ∈ closedBall 0 (3:ℝ)) : dslope exp 0 w ≠ 0 := by
    by_cases hz : w = 0
    · subst w
      simp [dslope_same, Complex.deriv_exp]
    · have h := q88 w (by simpa using hw)
      intro he
      simp [q87, he, eq_comm, hz] at h
  have hd' : DifferentiableOn ℂ q87 (closedBall 0 (3:ℝ)) := hd.inv hn
  have hp := hd'.hasFPowerSeriesOnBall (R := (3:NNReal)) (by norm_num)
  let P := cauchyPowerSeries q87 0 3
  refine ⟨P.coeff, ?_, ?_⟩
  · have hrad : ((2:NNReal):ENNReal) < P.radius := lt_of_lt_of_le (by norm_num : ((2:NNReal):ENNReal) < ((3:NNReal):ENNReal)) hp.r_le
    apply (P.summable_norm_mul_pow hrad).of_nonneg_of_le (fun _ => by positivity)
    intro n
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    change ‖P n (fun _ => (1:ℂ))‖ ≤ ‖P n‖
    simpa only [norm_one, Finset.prod_const_one, mul_one] using (P n).le_opNorm (fun _ => (1:ℂ))
  · intro w hw
    have hh := hp.hasSum (y := w) (by rw [Metric.eball_coe]; simpa using hw)
    simpa [P, FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm] using hh

end HarmonicTuples

namespace HarmonicTuples
open Complex Finset

noncomputable def q90 (r : ℕ) : ℂ := (-1:ℂ)^r / (r+1:ℕ)

@[simp] lemma tally_one (n : ℕ) : q19 1 n = if n=1 then 1 else 0 := by
  classical
  by_cases hn : n=1
  · subst n
    simp [q19, q18]
  · simp [q19, q18, hn, Ne.symm hn]

theorem q91 (n : ℕ) : (q30 n : ℂ) = ∑' r, q90 r * q19 (r+1) n := by
  classical
  rw [tsum_eq_sum (s := range (Nat.log 2 n + 1)) (fun r hr => by
    rw [q24 (by simp only [mem_range, not_lt] at hr; omega : Nat.log 2 n + 1 < r+1)]
    simp)]
  rw [sum_range_succ']
  unfold q30
  push_cast
  rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  have he : Nat.log 2 n + 1 + 1 - 2 = Nat.log 2 n := by omega
  rw [he]
  simp only [zero_add, tally_one, q90, pow_zero, Nat.cast_one, div_one, one_mul]
  rw [sub_eq_add_neg, ← sum_neg_distrib, add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show 2+i = (i+1)+1 by omega]
  unfold q29
  push_cast
  rw [pow_succ (-1:ℂ) (i+1)]
  ring
  split_ifs <;> norm_num

end HarmonicTuples

namespace HarmonicTuples
open Set Finset Complex
open scoped BigOperators

def q92 {r : ℕ} (f : Fin r → ℕ) := ∏ i, (f i + 2)

def q93 (r n : ℕ) := (@q92 r) ⁻¹' ({n} : Set ℕ)

def q94 (r n : ℕ) : q93 r n ≃ ↥(q18 n (r+1) n) := by
  let up (f : q93 r n) (i : Fin r) : Fin (n+1) :=
    ⟨f.val i + 2, by
      have h : q92 f.val = n := f.property
      exact Nat.lt_succ_of_le ((single_le_prod' (fun j _ => (by omega : 1 ≤ f.val j+2)) (mem_univ i)).trans h.le)⟩
  let down (g : ↥(q18 n (r+1) n)) (i : Fin r) : ℕ := (g.val i).val - 2
  have hdown (g : ↥(q18 n (r+1) n)) (i : Fin r) : down g i + 2 = (g.val i).val :=
    Nat.sub_add_cancel ((q20.mp g.property).1 i)
  refine ⟨(fun f => ⟨up f, q20.mpr ⟨fun i => by dsimp [up]; omega, f.property⟩⟩),
    (fun g => ⟨down g, ?_⟩), ?_, ?_⟩
  · change (∏ i, (down g i + 2)) = n
    simp_rw [hdown]
    exact (q20.mp g.property).2
  · intro f
    apply Subtype.ext
    funext i
    exact Nat.add_sub_cancel _ _
  · intro g
    apply Subtype.ext
    funext i
    exact Fin.ext (hdown g i)

theorem q95 (a : ℕ → ℂ) {A : ℂ} (ha : HasSum a A) (r : ℕ) :
    HasSum (fun f : Fin r → ℕ => ∏ i, a (f i)) (A^r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ']
    apply (Fin.consEquiv (fun _ : Fin (r+1) => ℕ)).hasSum_iff.mp
    have h : HasSum (fun b : ℕ × (Fin r → ℕ) => a b.1 * ∏ i, a (b.2 i)) (A*A^r) := by
      apply ha.mul ih
      exact summable_mul_of_summable_norm (f := a) (g := fun f : Fin r → ℕ => ∏ i, a (f i)) ha.summable.norm ih.summable.norm
    simpa only [Function.comp_def, Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero,
      Fin.cons_succ] using h

lemma q96 (a b : ℕ) (s : ℂ) : ((a*b:ℕ):ℂ)^s = (a:ℂ)^s*(b:ℂ)^s := by
  simpa only [Nat.cast_mul, ofReal_natCast] using
    mul_cpow_ofReal_nonneg (Nat.cast_nonneg (α := ℝ) a) (Nat.cast_nonneg (α := ℝ) b) s

lemma q97 {r : ℕ} (f : Fin r → ℕ) (s : ℂ) :
    (q92 f : ℂ)^s = ∏ i, ((f i+2:ℕ):ℂ)^s := by
  unfold q92
  generalize (univ : Finset (Fin r)) = J
  induction J using Finset.induction_on with
  | empty => simp
  | insert i J hi ih => rw [prod_insert hi, prod_insert hi, q96, ih]

theorem q98 {s A : ℂ} (ha : HasSum (fun n : ℕ => ((n+2:ℕ):ℂ)^s) A) (r : ℕ) :
    HasSum (fun n : ℕ => (q19 (r+1) n : ℂ)*(n:ℂ)^s) (A^r) := by
  have h := (q95 _ ha r).tsum_fiberwise (@q92 r)
  apply h.congr_fun
  intro n
  symm
  change (∑' f : q93 r n, ∏ i, ((f.val i+2:ℕ):ℂ)^s) = _
  have he (f : q93 r n) : (∏ i, ((f.val i+2:ℕ):ℂ)^s) = (n:ℂ)^s := by
    rw [← q97, show q92 f.val = n from f.property]
  simp_rw [he]
  rw [← (q94 r n).symm.tsum_eq]
  simp [q19, nsmul_eq_mul]

end HarmonicTuples

namespace HarmonicTuples
open Set MeasureTheory Complex

noncomputable def q99 (x : ℝ) := ∑' n : ℕ, ((n+2:ℕ):ℝ)^(-x)

lemma q100 {x : ℝ} (hx : 1 < x) : q99 x ≤ 1/(x-1) := by
  let f := fun t : ℝ => t ^ (-x)
  have ha : AntitoneOn f (Ici (1:ℝ)) := by
    intro a ha b hb hab
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one ha) hab (by linarith)
  have hi := integrableOn_Ioi_rpow_of_lt (show -x < -1 by linarith) (by norm_num : 0 < (1:ℝ))
  have h := AntitoneOn.tsum_comp_add_le_integral 1 (f := f) (by simpa using ha)
    (by simpa [f] using hi) (fun t ht => Real.rpow_nonneg (by have := ht.out; norm_num at this; linarith) _)
  change q99 x ≤ _
  unfold f at h
  rw [Nat.cast_one, integral_Ioi_rpow_of_lt (by linarith) (by norm_num), Real.one_rpow] at h
  change (∑' n : ℕ, ((n+1+1:ℕ):ℝ)^(-x)) ≤ _
  exact h.trans_eq (by rw [show -x+1 = -(x-1) by ring, neg_div_neg_eq])

lemma q101 {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => ((n+2:ℕ):ℂ)^(-s)) (riemannZeta s-1) := by
  have h := (LSeries_one_eq_riemannZeta hs ▸ (LSeriesSummable_one_iff.mpr hs).LSeriesHasSum :
    HasSum (LSeries.term 1 s) (riemannZeta s))
  have hh := (hasSum_nat_add_iff' 2 (f := LSeries.term 1 s)).mpr h
  simpa [Finset.sum_range_succ, LSeries.term, div_eq_mul_inv, Complex.cpow_neg] using hh

lemma q102 (n : ℕ) (s : ℂ) :
    ‖((n+2:ℕ):ℂ)^(-s)‖ = ((n+2:ℕ):ℝ)^(-s.re) := by
  rw [norm_natCast_cpow_of_pos (by omega), neg_re]

lemma q103 {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s - 1‖ ≤ q99 s.re := by
  rw [← (q101 hs).tsum_eq]
  exact (norm_tsum_le_tsum_norm (q101 hs).summable.norm).trans_eq (tsum_congr fun n => q102 n s)

end HarmonicTuples

namespace HarmonicTuples
open Set Finset Complex

noncomputable def q104 (l : ℕ → ℂ) (r n : ℕ) : ℂ :=
  ∑' f : q93 r n, ∏ i, l (f.val i+2)

noncomputable def q105 (c l : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑' r, c r * q104 l r n

private lemma q106 (a : ℕ → ℝ) {A : ℝ} (ha : HasSum a A) (r : ℕ) :
    HasSum (fun f : Fin r → ℕ => ∏ i, a (f i)) (A^r) := by
  apply Complex.hasSum_ofReal.mp
  simpa only [Complex.ofReal_prod, Complex.ofReal_pow] using
    q95 _ (Complex.hasSum_ofReal.mpr ha) r

private lemma q107 (l : ℕ → ℂ) (s : ℂ) (r n : ℕ) :
    q104 l r n * (n:ℂ)^(-s) =
      ∑' f : q93 r n, ∏ i, (l (f.val i+2)*((f.val i+2:ℕ):ℂ)^(-s)) := by
  rw [q104, ← tsum_mul_right]
  apply tsum_congr
  intro f
  rw [prod_mul_distrib, ← q97, show q92 f.val = n from f.property]

set_option maxHeartbeats 750000 in
theorem q108 {l c : ℕ → ℂ} {s A V : ℂ} {M : ℝ}
    (hA : HasSum (fun k : ℕ => l (k+2)*((k+2:ℕ):ℂ)^(-s)) A)
    (hM : HasSum (fun k : ℕ => ‖l (k+2)*((k+2:ℕ):ℂ)^(-s)‖) M)
    (habs : Summable fun r => ‖c r‖*M^r)
    (hval : HasSum (fun r => c r*A^r) V) :
    HasSum (fun n : ℕ => q105 c l n * (n:ℂ)^(-s)) V := by
  let a (k : ℕ) := l (k+2)*((k+2:ℕ):ℂ)^(-s)
  let major (r n : ℕ) := ∑' f : q93 r n, ∏ i, ‖a (f.val i)‖
  have hrow (r : ℕ) : HasSum (major r) (M^r) :=
    (q106 _ hM r).tsum_fiberwise (@q92 r)
  have hb (r n : ℕ) : ‖q104 l r n * (n:ℂ)^(-s)‖ ≤ major r n := by
    rw [q107]
    apply (norm_tsum_le_tsum_norm _).trans_eq
    · apply tsum_congr
      intro f
      exact norm_prod _ _
    · have h := ((q106 _ hM r).summable.subtype (q93 r n))
      simpa only [norm_prod, a, Function.comp_def] using! h
  let g (rn : ℕ × ℕ) := c rn.1 * (q104 l rn.1 rn.2 * (rn.2:ℂ)^(-s))
  have hbig : Summable (fun rn : ℕ × ℕ => ‖c rn.1‖ * major rn.1 rn.2) := by
    apply (summable_prod_of_nonneg (fun x => mul_nonneg (norm_nonneg _) (tsum_nonneg (fun _ => prod_nonneg fun _ _ => norm_nonneg _)))).mpr
    constructor
    · exact fun r => (hrow r).summable.mul_left (‖c r‖)
    · apply habs.congr
      intro r
      exact ((hrow r).mul_left (‖c r‖)).tsum_eq.symm
  have hg : Summable g := hbig.of_norm_bounded (fun rn => by
    dsimp only [g]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _ _) (norm_nonneg _))
  have hrows (r : ℕ) : HasSum (fun n => g (r,n)) (c r*A^r) := by
    apply HasSum.mul_left
    have h := (q95 _ hA r).tsum_fiberwise (@q92 r)
    exact h.congr_fun (fun n => q107 l s r n)
  have hv : (∑' n, ∑' r, g (r,n)) = V := by
    rw [Summable.tsum_comm (f := fun r n => g (r,n)) hg, ← hval.tsum_eq]
    exact tsum_congr fun r => (hrows r).tsum_eq
  have hsum : HasSum (fun n => ∑' r, g (r,n)) V := hv ▸ hg.prod_symm.prod.hasSum
  apply hsum.congr_fun
  intro n
  rw [q105, ← tsum_mul_right]
  exact tsum_congr fun r => mul_assoc _ _ _

end HarmonicTuples

namespace HarmonicTuples
open Complex Filter Finset
open scoped Topology

noncomputable def q109 (s : ℂ) (k : ℕ) : ℂ := by
  classical exact q42 (k+2) * ((k+2:ℕ):ℂ)^(-s)

lemma q110 {s : ℂ} (hs : 1 < s.re) : HasSum (q109 s) (q43 s) := by
  have H : LSeriesSummable q42 s := LSeriesSummable_of_bounded_of_one_lt_re q44 hs
  have h := (hasSum_nat_add_iff' 2 (f := LSeries.term q42 s)).mpr H.LSeriesHasSum
  have h1 : q42 1 = 0 := by simp [q42]
  have ht (k : ℕ) : LSeries.term q42 s (k+2) = q109 s k := by
    rw [LSeries.term_of_ne_zero (by omega), q109, cpow_neg, div_eq_mul_inv]
  simp only [ht, sum_range_succ, sum_range_zero, LSeries.term_zero,
    LSeries.term_of_ne_zero (by decide : (1:ℕ) ≠ 0), h1, zero_div, add_zero, sub_zero] at h
  exact h

noncomputable def q111 (s : ℂ) : ℝ := ∑' k, ‖q109 s k‖

lemma q112 {s : ℂ} (hs : 1 < s.re) : q111 s ≤ 1/(s.re-1) := by
  apply le_trans _ (q100 hs)
  apply ((q110 hs).summable.norm).tsum_le_tsum _
    ((summable_nat_add_iff 2).mpr (Real.summable_nat_rpow.mpr (show -s.re < -1 by linarith)))
  intro k
  unfold q109
  rw [norm_mul, q102]
  exact mul_le_of_le_one_left (by positivity) (q44 _ (by omega))

lemma q113 {s : ℂ} (hs : 1 < s.re) : ‖q43 s‖ ≤ q111 s := by
  rw [← (q110 hs).tsum_eq]
  exact norm_tsum_le_tsum_norm (q110 hs).summable.norm

lemma q114 {s : ℂ} (hs : 3 < s.re) : Complex.log (riemannZeta s) = q43 s := by
  have h1 : 1 < s.re := by linarith
  rw [← q46 h1]
  have h := (q113 h1).trans (q112 h1)
  have hlt : 1/(s.re-1) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have him := abs_le.mp (le_trans (abs_im_le_norm _) (h.trans hlt.le))
  exact Complex.log_exp (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])

end HarmonicTuples

namespace HarmonicTuples
open Complex Filter Finset
open scoped Topology

lemma q115 (r n : ℕ) : q104 (fun _ => 1) r n = (q19 (r+1) n : ℂ) := by
  rw [q104, ← (q94 r n).symm.tsum_eq]
  simp [q19, nsmul_eq_mul]

lemma q116 (n : ℕ) : q105 q90 (fun _ => 1) n = (q30 n : ℂ) := by
  unfold q105
  simp_rw [q115]
  exact (q91 n).symm

lemma q117 (r : ℕ) : ‖q90 r‖ ≤ 1 := by
  simp only [q90, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : 1 ≤ r+1))

private lemma q118 {b : ℕ → ℂ} {s B : ℂ} (hs : s ≠ 0)
    (h : HasSum (fun n : ℕ => b n * (n:ℂ)^(-s)) B) : LSeriesHasSum b s B := by
  apply h.congr_fun
  intro n
  rw [LSeries.term_of_ne_zero' hs, cpow_neg, div_eq_mul_inv]

lemma q119 {s : ℂ} (hs : 3 < s.re) :
    LSeriesSummable (fun n => (q30 n : ℂ)) s ∧
    (riemannZeta s-1)*LSeries (fun n => (q30 n : ℂ)) s = q43 s := by
  let u := riemannZeta s-1
  have h1 : 1 < s.re := by linarith
  have hM : q99 s.re < 1 := (q100 h1).trans_lt ((div_lt_one (by linarith)).mpr (by linarith))
  have hu : ‖u‖ < 1 := (q103 h1).trans_lt hM
  have hpos : 0 ≤ q99 s.re := tsum_nonneg fun _ => Real.rpow_nonneg (by positivity) _
  have habs : Summable (fun r => ‖q90 r‖ * (q99 s.re)^r) :=
    (summable_geometric_of_lt_one hpos hM).of_nonneg_of_le
      (fun _ => by positivity) (fun r => mul_le_of_le_one_left (by positivity) (q117 r))
  have huSum : Summable (fun r : ℕ => q90 r*u^r) := by
    apply (summable_geometric_of_lt_one (norm_nonneg u) hu).of_norm_bounded
    intro r
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) (q117 r)
  have hA : HasSum (fun k : ℕ => (1:ℂ)*((k+2:ℕ):ℂ)^(-s)) u := by simpa using q101 h1
  have hN : HasSum (fun k : ℕ => ‖(1:ℂ)*((k+2:ℕ):ℂ)^(-s)‖) (q99 s.re) := by
    simp only [one_mul, q102]
    exact ((summable_nat_add_iff 2).mpr (Real.summable_nat_rpow.mpr (by linarith : -s.re < -1))).hasSum
  have h := q108 (l := fun _ => 1) hA hN habs huSum.hasSum
  simp_rw [q116] at h
  have hL := q118 (by intro he; rw [he] at hs; norm_num at hs) h
  refine ⟨hL.LSeriesSummable, ?_⟩
  rw [hL.LSeries_eq, ← q114 hs]
  have ht := Complex.hasSum_taylorSeries_neg_log' (show ‖-u‖ < 1 by simpa using hu)
  have he (r : ℕ) : -(u*(q90 r*u^r)) = (-u)^(r+1) / ((r:ℂ)+1) := by
    unfold q90
    push_cast
    rw [show -u = (-1)*u by ring, mul_pow, pow_succ (-1:ℂ), pow_succ u]
    ring
  have hv := ((huSum.hasSum.mul_left u).neg.congr_fun (fun r => (he r).symm)).unique ht
  have hu' : 1 - -u = riemannZeta s := by dsimp [u]; ring
  rw [hu'] at hv
  exact neg_inj.mp hv

end HarmonicTuples

namespace HarmonicTuples
open Complex Filter Finset
open scoped Topology

lemma q120 {x : ℝ} (hx : 1 < x) : riemannZeta x - 1 ≠ 0 := by
  have hs := (summable_nat_add_iff 2).mpr (Real.summable_nat_rpow.mpr (by linarith : -x < -1))
  have hpos : 0 < q99 x := lt_of_lt_of_le
    (show 0 < (((0:ℕ)+2:ℕ):ℝ)^(-x) by positivity)
    (hs.le_tsum 0 (fun _ _ => Real.rpow_nonneg (by positivity) _))
  have eq : (q99 x : ℂ) = riemannZeta x - 1 := by
    rw [q99, Complex.ofReal_tsum, ← (q101 (s := (x:ℂ)) hx).tsum_eq]
    apply tsum_congr
    intro n
    rw [Complex.ofReal_cpow (by positivity), Complex.ofReal_neg, Complex.ofReal_natCast]
  rw [← eq]
  exact_mod_cast hpos.ne'

lemma q121 :
    Summable fun n : ℕ => ‖(q30 (n+1):ℂ)‖ * ((n+1:ℕ):ℝ)^(-(3/2):ℝ) := by
  obtain ⟨c,hc,heval⟩ := q89
  let g := q105 c q42
  have gh (s : ℂ) (hs : 3/2 ≤ s.re) : LSeriesHasSum g s (q87 (q43 s)) := by
    have hs1 : 1 < s.re := by linarith
    have hm : q111 s ≤ 2 := (q112 hs1).trans ((div_le_iff₀ (by linarith)).mpr (by linarith))
    have hmn : 0 ≤ q111 s := tsum_nonneg fun _ => norm_nonneg _
    have hw := (q113 hs1).trans hm
    have hab : Summable fun r => ‖c r‖*q111 s^r := hc.of_nonneg_of_le
      (fun _ => by positivity) (fun r => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmn hm _) (norm_nonneg _))
    have h := q108 (s := s) (l := q42) (q110 hs1) (q110 hs1).summable.norm.hasSum
      hab (heval _ (by linarith : ‖q43 s‖ < 3))
    apply h.congr_fun
    intro n
    have hs0 : s ≠ 0 := by intro e; rw [e] at hs1; norm_num at hs1
    rw [LSeries.term_of_ne_zero' hs0, cpow_neg, div_eq_mul_inv]
  have heq : (fun x : ℝ => LSeries (fun n => (q30 n:ℂ)) x) =ᶠ[atTop] fun x => LSeries g x := by
    filter_upwards [eventually_gt_atTop (3:ℝ)] with x hx
    apply mul_left_cancel₀ (q120 (by linarith : 1 < x))
    rw [(q119 (s := (x:ℂ)) hx).2, (gh x (by change 3/2 ≤ x; linarith)).LSeries_eq,
      ← q46 (by change 1 < x; linarith)]
    apply Eq.symm
    apply q88
    apply (q113 (by change 1 < x; linarith)).trans
    apply (q112 (by change 1 < x; linarith)).trans
    rw [div_le_iff₀ (by change 0 < x-1; linarith)]
    change 1 ≤ 3*(x-1)
    linarith
  have hf := (q119 (s := 4) (by norm_num)).1.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
  have hg := (gh 4 (by norm_num)).LSeriesSummable.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
  have hcoeff (n : ℕ) := LSeries.eq_of_LSeries_eventually_eq hf hg heq (n := n+1) (by omega)
  let s : ℂ := 3/2
  have hmass := (summable_nat_add_iff 1).mpr (gh s (by norm_num [s])).summable.norm
  apply hmass.congr
  intro n
  rw [LSeries.norm_term_eq, if_neg (by omega), ← hcoeff n]
  rw [Real.rpow_neg (by positivity : 0 ≤ ((n+1:ℕ):ℝ)), div_eq_mul_inv]
  norm_num [s]

end HarmonicTuples

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507471.main) := by
  intro h
  obtain ⟨s, hs, hz, hl⟩ := HarmonicTuples.q86
  apply HarmonicTuples.q50 HarmonicTuples.q121
    (w := (4 : ℂ)) (by norm_num) _ hs hz hl h.1
  have hnear : Filter.Eventually (fun z : ℂ => 3 < z.re) (nhds (4 : ℂ)) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  exact hnear.mono fun _ hu => HarmonicTuples.q119 hu
