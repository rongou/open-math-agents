/-
SPDX-License-Identifier: Apache-2.0
Formal statement by max-otc (upstream commit 26cc12a98016fb85a651e527e926c366942393fb).
Proof from @zachmilam (PR #160316, commit 5e1000b9a7c7296de11a26e4e9fd90af456bb870).
Source: https://github.com/lefttosolve2/open-math-agents/blob/5e1000b9a7c7296de11a26e4e9fd90af456bb870/proofs/oeis-a228043.lean
Changes: added source attribution and removed unused hypotheses, tactics, and a binder name.
-/

import OMAStatements.S_oeis_a228043
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Tactic.Set
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Use
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

section
-- from Basic.lean
/-
Wythoff campaign / F1 / OMAW/Basic.lean : generic seeds q0 a b (no dependence on the statement module).
-/


namespace OMA.Pa


/-! ### Generic seeds (Morrison reframing): `q0 a b` with `q0 0 = a`, `q0 1 = b` -/

/-- The Fibonacci-type sequence with seeds `a, b`. -/
def q0 (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => b
  | (k + 2) => q0 a b k + q0 a b (k + 1)

/-- `q0 a b (k+1) = a F_k + b F_(k+1)`. -/
theorem q1 (a b k : ℕ) : q0 a b (k + 1) = a * Nat.fib k + b * Nat.fib (k + 1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [q0]
    | 1, _ => simp [q0]
    | k + 2, ih =>
      rw [q0, ih k (by omega), ih (k + 1) (by omega)]
      simp only [Nat.fib_add_two]
      ring

/-- Shift: the tail of a Fibonacci-type sequence is Fibonacci-type with the next seeds. -/
theorem q2 (a b k j : ℕ) : q0 a b (k + j) = q0 (q0 a b k) (q0 a b (k + 1)) j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j, ih with
    | 0, _ => rfl
    | 1, _ => rfl
    | j + 2, ih =>
      rw [show k + (j + 2) = (k + j) + 2 by ring, q0, q0, ih j (by omega), ← ih (j + 1) (by omega)]
      rfl

theorem q3 {a b : ℕ} (hb : 1 ≤ b) (k : ℕ) : Nat.fib (k + 1) ≤ q0 a b (k + 1) := by
  rw [q1]; nlinarith [Nat.zero_le (a * Nat.fib k)]

theorem q4 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (k : ℕ) : 0 < q0 a b k := by
  rcases k with _ | k
  · exact ha
  · exact lt_of_lt_of_le (Nat.fib_pos.mpr (Nat.succ_pos k)) (q3 hb k)

end OMA.Pa

end

section
-- from Dual.lean
/-
Wythoff campaign / F1 / Dual.lean : the dual series (YA Theorem D = YM2 L1-L2).

For a positive Fibonacci-type sequence `q0 a b` (seeds `a, b ≥ 1`), with Binet form
`W_k = A φ^k + B ψ^k`, `A = (b - aψ)/√5 > 0`, `B = (aφ - b)/√5`, shift `s`, `A_s = A φ^s`,
`ρ_s = -(B ψ^s)/(A φ^s)`, `t = φ⁻¹`, `p = ψ/φ = -φ⁻²`:
  if `|ρ_s| < 1` then `A_s ∑_{m ≥ 0} 1/W_{s+m} = ∑_{j ≥ 0} ρ_s^j / (1 - t p^j)`.
-/

namespace OMA.Pa

open Real
open scoped goldenRatio

section Dual

variable (a b : ℕ)

/-- Binet coefficients. -/
noncomputable def q5 : ℝ := ((b : ℝ) - a * ψ) / √5
noncomputable def q6 : ℝ := ((a : ℝ) * φ - b) / √5

/-- `t = 1/φ` and `p = ψ/φ`. -/
noncomputable def q7 : ℝ := φ⁻¹
noncomputable def q8 : ℝ := ψ / φ

/-- `ρ_s = -(B ψ^s)/(A φ^s)`. -/
noncomputable def q9 (s : ℕ) : ℝ := -(q6 a b * ψ ^ s) / (q5 a b * φ ^ s)

lemma q10 : (0 : ℝ) < √5 := by positivity

lemma q11 (k : ℕ) : (q0 a b k : ℝ) = q5 a b * φ ^ k + q6 a b * ψ ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ =>
      simp only [q0, pow_zero, mul_one, q5, q6]
      rw [← add_div, eq_div_iff q10.ne', ← goldenRatio_sub_goldenConj]; ring
    | 1, _ =>
      simp only [q0, pow_one, q5, q6]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff q10.ne',
        ← goldenRatio_sub_goldenConj]; ring
    | k + 2, ih =>
      rw [q0, Nat.cast_add, ih k (by omega), ih (k + 1) (by omega)]
      have h1 : φ ^ (k + 2) = φ ^ k + φ ^ (k + 1) := by
        rw [pow_add, goldenRatio_sq]; ring
      have h2 : ψ ^ (k + 2) = ψ ^ k + ψ ^ (k + 1) := by
        rw [pow_add, goldenConj_sq]; ring
      rw [h1, h2]; ring

lemma q12 (ha : 1 ≤ a) : 0 < q5 a b := by
  unfold q5
  have : (0 : ℝ) < (b : ℝ) - a * ψ := by
    have h1 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have h2 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    nlinarith [goldenConj_neg]
  positivity

lemma q13 : 0 < q7 := inv_pos.mpr goldenRatio_pos

lemma q14 : q7 < 1 := inv_lt_one_of_one_lt₀ one_lt_goldenRatio

lemma q15 : |q8| < 1 := by
  unfold q8
  rw [abs_div, abs_of_pos goldenRatio_pos, div_lt_one goldenRatio_pos]
  rw [abs_of_neg goldenConj_neg]
  linarith [neg_one_lt_goldenConj, one_lt_goldenRatio]

lemma q16 (j : ℕ) : |q7 * q8 ^ j| < 1 := by
  rw [abs_mul, abs_of_pos q13, abs_pow]
  have : |q8| ^ j ≤ 1 := pow_le_one₀ (abs_nonneg _) q15.le
  nlinarith [q14, q13, abs_nonneg q8, pow_nonneg (abs_nonneg q8) j]

/-- `W_{s+m} = A_s φ^m (1 - ρ_s p^m)`. -/
lemma q17 (ha : 1 ≤ a) (s m : ℕ) :
    (q0 a b (s + m) : ℝ) = (q5 a b * φ ^ s) * φ ^ m * (1 - q9 a b s * q8 ^ m) := by
  rw [q11, pow_add, pow_add]
  have hAs : q5 a b * φ ^ s ≠ 0 := mul_ne_zero (q12 a b ha).ne' (pow_ne_zero _ goldenRatio_ne_zero)
  have h1 : (q5 a b * φ ^ s) * q9 a b s = -(q6 a b * ψ ^ s) := by
    unfold q9; rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self hAs, mul_one]
  have h2 : φ ^ m * q8 ^ m = ψ ^ m := by
    unfold q8; rw [div_pow ψ φ m, mul_div_cancel₀ _ (pow_ne_zero _ goldenRatio_ne_zero)]
  linear_combination (φ ^ m * q8 ^ m) * h1 - (q6 a b * ψ ^ s) * h2

/-- **Dual series** (YA Theorem D, YM2 L2). -/
theorem q18 (ha : 1 ≤ a) (s : ℕ) (hρ : |q9 a b s| < 1) :
    (q5 a b * φ ^ s) * ∑' m : ℕ, (1 : ℝ) / (q0 a b (s + m) : ℝ) =
      ∑' j : ℕ, (q9 a b s) ^ j / (1 - q7 * q8 ^ j) := by
  set ρ := q9 a b s
  set As := q5 a b * φ ^ s
  have hAs : 0 < As := mul_pos (q12 a b ha) (pow_pos goldenRatio_pos s)
  -- termwise: As / W_{s+m} = ∑_j ρ^j (t p^j)^m
  have hterm : ∀ m : ℕ, As * ((1 : ℝ) / (q0 a b (s + m) : ℝ)) = ∑' j : ℕ, ρ ^ j * (q7 * q8 ^ j) ^ m := by
    intro m
    have hrp : |ρ * q8 ^ m| < 1 := by
      rw [abs_mul, abs_pow]
      have : |q8| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg _) q15.le
      nlinarith [abs_nonneg ρ, pow_nonneg (abs_nonneg q8) m]
    have hgeo := tsum_geometric_of_abs_lt_one hrp
    have hne : (1 - ρ * q8 ^ m) ≠ 0 := by
      intro q339; have : ρ * q8 ^ m = 1 := by linarith
      rw [this, abs_one] at hrp; exact lt_irrefl _ hrp
    have hfun : (fun j : ℕ => ρ ^ j * (q7 * q8 ^ j) ^ m) = fun j => q7 ^ m * (ρ * q8 ^ m) ^ j := by
      funext j; ring
    rw [hfun, tsum_mul_left, hgeo, q17 a b ha s m]
    have hφm : φ ^ m ≠ 0 := pow_ne_zero m goldenRatio_ne_zero
    rw [one_div, mul_inv, mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hAs.ne', one_mul, q7, inv_pow]
  -- summability of the double series
  have hsum : Summable (Function.uncurry fun (m j : ℕ) => ρ ^ j * (q7 * q8 ^ j) ^ m) := by
    have hg : Summable (fun x : ℕ × ℕ => q7 ^ x.1 * |ρ| ^ x.2) := by
      have h1 : Summable (fun m : ℕ => ‖q7 ^ m‖) := by
        simpa [abs_of_pos q13, abs_pow] using
          summable_geometric_of_lt_one q13.le q14
      have h2 : Summable (fun j : ℕ => ‖|ρ| ^ j‖) := by
        simpa [abs_pow] using summable_geometric_of_lt_one (abs_nonneg ρ) hρ
      exact summable_mul_of_summable_norm h1 h2
    refine Summable.of_norm_bounded hg fun x => ?_
    show ‖ρ ^ x.2 * (q7 * q8 ^ x.2) ^ x.1‖ ≤ q7 ^ x.1 * |ρ| ^ x.2
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, abs_mul, abs_pow, abs_of_pos q13, mul_pow, ← pow_mul]
    have h3 : |q8| ^ (x.2 * x.1) ≤ 1 := pow_le_one₀ (abs_nonneg _) q15.le
    have h4 : 0 ≤ |ρ| ^ x.2 := pow_nonneg (abs_nonneg _) _
    have h5 : 0 ≤ q7 ^ x.1 := pow_nonneg q13.le _
    nlinarith [mul_nonneg h4 h5]
  rw [← tsum_mul_left]
  simp_rw [hterm]
  rw [← hsum.tsum_comm]
  refine tsum_congr fun j => ?_
  rw [tsum_mul_left, tsum_geometric_of_abs_lt_one (q16 j), div_eq_mul_inv]

end Dual

end OMA.Pa

end

section
-- from Pade.lean
/-
Wythoff campaign / F1 / Pade.lean : the Padé algebra of ym1/proof.md Section 3 (lemmas L5, L6),
in GENERIC form over a field `K` with parameters `x q : K`, so that the same statements give the real
side (x = 1/φ, q = ψ/φ) and the conjugate side (σx = -φ, σq = 1/q).

  q19 l = 1 - x q^l (l ∈ ℤ);  (q;q)_n = ∏_{j=1}^n (1 - q^j);  [n,i]_q = (q;q)_n / ((q;q)_i (q;q)_{n-i});
  b_i = (-1)^{n-i} q^{e_i} [n,i]_q ∏_{l=n+1}^{2n} lam_{l-i},   e_i = n i + (n-i)(n-i+1)/2;
  R(m) = ∑_{i ≤ n} b_i / lam_{m-i}.
Lemma 3.1 (`q40`): R(m) ∏_{i ≤ n} lam_{m-i} = x^n (q;q)_n ∏_{l=1}^n (q^m - q^{n+l}) for every m ∈ ℤ.
Corollary 3.2 (`q41`): R(m) = 0 for n+1 ≤ m ≤ 2n.
Hypotheses: q ≠ 0, x ≠ 0, q^j ≠ 1 for j ≠ 0, x q^l ≠ 1 for all l.
-/

open Finset Polynomial


namespace OMA.Pa.Pade

variable {K : Type*} [Field K]

section Defs

variable (x q : K)

/-- `q19 l = 1 - x q^l`. -/
def q19 (l : ℤ) : K := 1 - x * q ^ l

/-- `(q;q)_n = ∏_{j=1}^n (1 - q^j)`. -/
def q20 (n : ℕ) : K := ∏ j ∈ range n, (1 - q ^ (j + 1))

/-- Gaussian binomial as a ratio. -/
def q21 (n i : ℕ) : K := q20 q n / (q20 q i * q20 q (n - i))

/-- Exponent `e_i = n i + (n-i)(n-i+1)/2`. -/
def q22 (n i : ℕ) : ℕ := n * i + (n - i) * (n - i + 1) / 2

/-- Padé denominator weights. -/
def q23 (n i : ℕ) : K :=
  (-1) ^ (n - i) * q ^ q22 n i * q21 q n i *
    ∏ l ∈ range n, q19 x q (((n + 1 + l : ℕ) : ℤ) - i)

/-- `R(m) = ∑_{i ≤ n} b_i / lam_{m-i}`. -/
def q24 (n : ℕ) (m : ℤ) : K := ∑ i ∈ range (n + 1), q23 x q n i / q19 x q (m - i)

end Defs

lemma q25 (N : ℕ) : ∑ d ∈ range N, (d + 1) = N * (N + 1) / 2 := by
  have q339 := Finset.sum_range_id_mul_two (N + 1)
  rw [Finset.sum_range_succ'] at q339
  simp only [add_zero] at q339
  have : (∑ d ∈ range N, (d + 1)) * 2 = N * (N + 1) := by rw [q339]; simp [Nat.mul_comm]
  omega

section Lagrange

variable {x q : K} (hq0 : q ≠ 0) (hx0 : x ≠ 0) (hqr : ∀ j : ℤ, j ≠ 0 → q ^ j ≠ 1)
  (hlam : ∀ l : ℤ, x * q ^ l ≠ 1)
include hq0 hx0 hqr hlam

omit hq0 hx0 hqr in
lemma q26 (l : ℤ) : q19 x q l ≠ 0 := by
  unfold q19; intro q339; exact hlam l (by linear_combination -q339)

omit hq0 hx0 hlam in
lemma q27 (n : ℕ) : q20 q n ≠ 0 := by
  unfold q20
  refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  intro q339
  have := hqr ((j + 1 : ℕ) : ℤ) (by omega)
  rw [zpow_natCast] at this
  exact this (by linear_combination -q339)

omit hq0 hx0 hqr hlam in
/-- `∏_{j<k} (1 - q^{k-j}) = (q;q)_k`. -/
lemma q28 (k : ℕ) : ∏ j ∈ range k, (1 - q ^ ((k : ℤ) - j)) = q20 q k := by
  unfold q20
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  congr 1
  rw [← zpow_natCast]
  congr 1
  omega

omit hx0 hqr hlam in
/-- `∏_{k<j≤n} (1 - q^{k-j}) = (-1)^{n-k} (q⁻¹)^{(n-k)(n-k+1)/2} (q;q)_{n-k}`. -/
lemma q29 (n k : ℕ) (hk : k ≤ n) :
    ∏ j ∈ Ico (k + 1) (n + 1), (1 - q ^ ((k : ℤ) - j)) =
      (-1) ^ (n - k) * q⁻¹ ^ ((n - k) * (n - k + 1) / 2) * q20 q (n - k) := by
  have q318 : ∏ j ∈ Ico (k + 1) (n + 1), (1 - q ^ ((k : ℤ) - j)) =
      ∏ d ∈ range (n - k), (1 - q⁻¹ ^ (d + 1)) := by
    rw [Finset.prod_Ico_eq_prod_range]
    rw [show n + 1 - (k + 1) = n - k by omega]
    refine Finset.prod_congr rfl fun d _ => ?_
    congr 1
    rw [inv_pow, ← zpow_natCast, ← zpow_neg]
    congr 1; push_cast; ring
  rw [q318]
  have hterm : ∀ d : ℕ, (1 - q⁻¹ ^ (d + 1)) = (-1) * q⁻¹ ^ (d + 1) * (1 - q ^ (d + 1)) := by
    intro d
    have : q ^ (d + 1) ≠ 0 := pow_ne_zero _ hq0
    rw [inv_pow]
    field_simp
    ring
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    Finset.prod_pow_eq_pow_sum, q25]
  rfl

omit hx0 hlam in
/-- `b_k ∏_{j ≤ n, j ≠ k} (1 - q^{k-j}) = q^{nk} (q;q)_n ∏_{l=n+1}^{2n} lam_{l-k}`. -/
lemma q30 (n k : ℕ) (hk : k ≤ n) :
    q23 x q n k * ∏ j ∈ (range (n + 1)).erase k, (1 - q ^ ((k : ℤ) - j)) =
      q ^ (n * k) * q20 q n * ∏ l ∈ range n, q19 x q (((n + 1 + l : ℕ) : ℤ) - k) := by
  have hsplit : (range (n + 1)).erase k = range k ∪ Ico (k + 1) (n + 1) := by
    ext j; simp only [mem_erase, mem_range, mem_union, mem_Ico]; omega
  have hdisj : Disjoint (range k) (Ico (k + 1) (n + 1)) := by
    rw [Finset.disjoint_left]; intro j hj hj'; simp only [mem_range, mem_Ico] at hj hj'; omega
  rw [hsplit, Finset.prod_union hdisj, q28, q29 hq0 n k hk]
  unfold q23 q21 q22
  have h1 := q27 hqr k
  have h2 := q27 hqr (n - k)
  have hT : q ^ (n * k + (n - k) * (n - k + 1) / 2) * q⁻¹ ^ ((n - k) * (n - k + 1) / 2) = q ^ (n * k) := by
    rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hq0, one_pow, mul_one]
  have hs : ((-1 : K) ^ (n - k)) * (-1) ^ (n - k) = 1 := by
    rw [← mul_pow]; norm_num
  calc _
      = ((-1) ^ (n - k) * (-1) ^ (n - k)) *
          (q ^ (n * k + (n - k) * (n - k + 1) / 2) * q⁻¹ ^ ((n - k) * (n - k + 1) / 2)) *
          (q20 q n / (q20 q k * q20 q (n - k)) * (q20 q k * q20 q (n - k))) *
          ∏ l ∈ range n, q19 x q (((n + 1 + l : ℕ) : ℤ) - k) := by ring
    _ = _ := by
      rw [hs, hT, div_mul_cancel₀ _ (mul_ne_zero h1 h2)]; ring

/-- Left polynomial `∑_i b_i ∏_{j ≠ i} (1 - x q^{-j} Y)`. -/
noncomputable def q31 (n : ℕ) : K[X] :=
  ∑ i ∈ range (n + 1), C (q23 x q n i) *
    ∏ j ∈ (range (n + 1)).erase i, (1 - C (x * q ^ (-(j : ℤ))) * X)

/-- Right polynomial `x^n (q;q)_n ∏_{l=1}^n (Y - q^{n+l})`. -/
noncomputable def q32 (n : ℕ) : K[X] :=
  C (x ^ n * q20 q n) * ∏ l ∈ range n, (X - C (q ^ (n + 1 + l)))

omit hq0 hx0 hqr hlam in
lemma q33 (n : ℕ) : (q31 (x := x) (q := q) n).natDegree ≤ n := by
  unfold q31
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  have : ∀ j ∈ (range (n + 1)).erase i, (1 - C (x * q ^ (-(j : ℤ))) * X : K[X]).natDegree ≤ 1 := by
    intro j _
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le _ _).trans (by simp)
  refine (Finset.sum_le_sum this).trans ?_
  rw [Finset.sum_const, Finset.card_erase_of_mem hi, Finset.card_range]
  simp

omit hq0 hx0 hqr hlam in
lemma q34 (n : ℕ) : (q32 (x := x) (q := q) n).natDegree ≤ n := by
  unfold q32
  refine (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  have : ∀ l ∈ range n, (X - C (q ^ (n + 1 + l)) : K[X]).natDegree ≤ 1 := fun l _ =>
    (natDegree_X_sub_C_le _)
  refine (Finset.sum_le_sum this).trans ?_
  simp

omit hx0 hqr hlam in
lemma q35 (n : ℕ) (m : ℤ) :
    (q31 (x := x) (q := q) n).eval (q ^ m) =
      ∑ i ∈ range (n + 1), q23 x q n i * ∏ j ∈ (range (n + 1)).erase i, q19 x q (m - j) := by
  unfold q31 q19
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [eval_sub, eval_one, eval_mul, eval_C, eval_X, mul_assoc, ← zpow_add₀ hq0]
  ring_nf

omit hq0 hx0 hqr hlam in
lemma q36 (n : ℕ) (m : ℤ) :
    (q32 (x := x) (q := q) n).eval (q ^ m) =
      x ^ n * q20 q n * ∏ l ∈ range n, (q ^ m - q ^ (n + 1 + l)) := by
  unfold q32
  rw [eval_mul, eval_C, eval_prod]
  simp only [eval_sub, eval_X, eval_C]

omit hqr hlam in
/-- Node values of the left polynomial. -/
lemma q37 (n k : ℕ) (hk : k ≤ n) :
    (q31 (x := x) (q := q) n).eval (q ^ k / x) =
      q23 x q n k * ∏ j ∈ (range (n + 1)).erase k, (1 - q ^ ((k : ℤ) - j)) := by
  unfold q31
  rw [eval_finsetSum, Finset.sum_eq_single k]
  · rw [eval_mul, eval_C, eval_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [eval_sub, eval_one, eval_mul, eval_C, eval_X]
    congr 1
    rw [← zpow_natCast q k, mul_comm x, mul_assoc, mul_div_cancel₀ _ hx0, ← zpow_add₀ hq0]
    ring_nf
  · intro i hi hik
    rw [eval_mul, eval_C, eval_prod]
    have hkmem : k ∈ (range (n + 1)).erase i :=
      Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_range.mpr (by omega)⟩
    rw [Finset.prod_eq_zero hkmem, mul_zero]
    rw [eval_sub, eval_one, eval_mul, eval_C, eval_X, ← zpow_natCast q k, mul_comm x, mul_assoc,
      mul_div_cancel₀ _ hx0, ← zpow_add₀ hq0, neg_add_cancel, zpow_zero, sub_self]
  · intro q339; exact absurd (Finset.mem_range.mpr (by omega)) q339

omit hqr hlam in
lemma q38 (n k : ℕ) :
    (q32 (x := x) (q := q) n).eval (q ^ k / x) =
      q ^ (n * k) * q20 q n * ∏ l ∈ range n, q19 x q (((n + 1 + l : ℕ) : ℤ) - k) := by
  unfold q32 q19
  rw [eval_mul, eval_C, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  have hterm : ∀ l : ℕ, x * (q ^ k / x - q ^ (n + 1 + l)) =
      q ^ k * (1 - x * q ^ (((n + 1 + l : ℕ) : ℤ) - k)) := by
    intro l
    rw [zpow_sub₀ hq0, zpow_natCast, zpow_natCast]
    have : q ^ k ≠ 0 := pow_ne_zero _ hq0
    field_simp
  have : x ^ n * ∏ l ∈ range n, (q ^ k / x - q ^ (n + 1 + l)) =
      ∏ l ∈ range n, (q ^ k * (1 - x * q ^ (((n + 1 + l : ℕ) : ℤ) - k))) := by
    rw [← Finset.card_range n, ← Finset.prod_const, Finset.card_range, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l _ => hterm l
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul] at this
  calc x ^ n * q20 q n * ∏ l ∈ range n, (q ^ k / x - q ^ (n + 1 + l))
      = q20 q n * (x ^ n * ∏ l ∈ range n, (q ^ k / x - q ^ (n + 1 + l))) := by ring
    _ = _ := by rw [this, mul_comm k n]; ring

omit hlam in
/-- **Lagrange polynomial identity** (gen. `polyDiff_eq_zero`). -/
theorem q39 (n : ℕ) : q31 (x := x) (q := q) n = q32 (x := x) (q := q) n := by
  classical
  rw [← sub_eq_zero]
  set s := (range (n + 1)).image (fun k : ℕ => q ^ k / x)
  have hinj : Set.InjOn (fun k : ℕ => q ^ k / x) (range (n + 1)) := by
    intro k _ k' _ q339
    simp only at q339
    have h1 : q ^ k = q ^ k' := by
      have := congrArg (· * x) q339; simpa [div_mul_cancel₀ _ hx0] using this
    by_contra hne
    have h2 : q ^ ((k : ℤ) - k') = 1 := by
      rw [zpow_sub₀ hq0, zpow_natCast, zpow_natCast, h1, div_self (pow_ne_zero _ hq0)]
    exact hqr _ (by omega) h2
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ s ?_ ?_
  · intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [eval_sub, q37 hq0 hx0 n k hk', q38 hq0 hx0 n k,
      q30 hq0 hqr n k hk', sub_self]
  · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    exact Nat.lt_succ_of_le ((natDegree_sub_le _ _).trans (max_le (q33 n) (q34 n)))

/-- **Lemma 3.1** (closed form of `R(m)`, every `m ∈ ℤ`). -/
theorem q40 (n : ℕ) (m : ℤ) :
    q24 x q n m * ∏ i ∈ range (n + 1), q19 x q (m - i) =
      x ^ n * q20 q n * ∏ l ∈ range n, (q ^ m - q ^ (n + 1 + l)) := by
  have q339 := congrArg (fun P => P.eval (q ^ m)) (q39 hq0 hx0 hqr n)
  rw [q35 hq0, q36] at q339
  rw [← q339]
  unfold q24
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.mul_prod_erase _ _ hi, div_mul_eq_mul_div, mul_div_assoc, mul_comm (q19 x q (m - i)),
    mul_div_assoc, div_self (q26 hlam _), mul_one]

/-- **Corollary 3.2** (orthogonality): `R(m) = 0` for `n+1 ≤ m ≤ 2n`. -/
theorem q41 (n : ℕ) (m : ℤ) (h1 : (n : ℤ) + 1 ≤ m) (h2 : m ≤ 2 * n) : q24 x q n m = 0 := by
  have q339 := q40 hq0 hx0 hqr hlam n m
  have hprod : ∏ l ∈ range n, (q ^ m - q ^ (n + 1 + l)) = 0 := by
    obtain ⟨l, hl⟩ : ∃ l : ℕ, m = n + 1 + l := ⟨(m - n - 1).toNat, by omega⟩
    refine Finset.prod_eq_zero (i := l) (Finset.mem_range.mpr (by omega)) ?_
    rw [hl, ← zpow_natCast]; push_cast; ring_nf
  rw [hprod, mul_zero] at q339
  have hne : ∏ i ∈ range (n + 1), q19 x q (m - i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => q26 hlam _
  exact (mul_eq_zero.mp q339).resolve_right hne

end Lagrange

end OMA.Pa.Pade

end

section
-- from Tail.lean
/-
Wythoff campaign / F1 / OMAW/Tail.lean : ym1/proof.md Corollaries 3.2-3.3 in series form (L6):
for real `x, q` with `|x| < 1`, `|q| ≤ 1` and `|z| < 1`,
  Q(z) F(z) - P(z) = ∑_{m ≥ 2n+1} R(m) z^m,
with `Q(z) = ∑_{i≤n} b_i z^i`, `p_m = ∑_{i≤m} b_i / lam_{m-i}`, `P(z) = ∑_{m≤n} p_m z^m`, `F(z) = ∑_j z^j / lam_j`.
Also Cor 3.3 (generic): `p_m = R(m) - ∑_{m < i ≤ n} b_i / lam_{m-i}`.
-/

open Finset


namespace OMA.Pa.Pade

section Generic

variable {K : Type*} [Field K] (x q : K)

/-- `p_m = ∑_{i ≤ m} b_i / lam_{m-i}`. -/
def q42 (n m : ℕ) : K := ∑ i ∈ range (m + 1), q23 x q n i / q19 x q ((m : ℤ) - i)

/-- **Corollary 3.3**: for `m ≤ n`, `p_m = R(m) - ∑_{m < i ≤ n} b_i / lam_{m-i}`. -/
theorem q43 (n m : ℕ) (hm : m ≤ n) :
    q42 x q n m = q24 x q n m - ∑ i ∈ Ico (m + 1) (n + 1), q23 x q n i / q19 x q ((m : ℤ) - i) := by
  unfold q42 q24
  rw [eq_sub_iff_add_eq, Finset.range_eq_Ico, Finset.range_eq_Ico,
    Finset.sum_Ico_consecutive _ (Nat.zero_le _) (by omega)]

end Generic

section Real

variable {x q : ℝ} (hx : |x| < 1) (hq : |q| ≤ 1)
include hx hq

/-- Polynomials `Q(z)`, `P(z)` and the series `F(z)`. -/
noncomputable def q44 (x q : ℝ) (n : ℕ) (z : ℝ) : ℝ := ∑ i ∈ range (n + 1), q23 x q n i * z ^ i
noncomputable def q45 (x q : ℝ) (n : ℕ) (z : ℝ) : ℝ := ∑ m ∈ range (n + 1), q42 x q n m * z ^ m
noncomputable def q46 (x q : ℝ) (z : ℝ) : ℝ := ∑' j : ℕ, z ^ j / q19 x q j

omit hx in
lemma q47 (l : ℕ) : 1 - |x| ≤ |q19 x q l| := by
  unfold q19
  have h1 : |x * q ^ (l : ℤ)| ≤ |x| := by
    rw [abs_mul, zpow_natCast, abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg x) (pow_le_one₀ (abs_nonneg q) hq)
  have h2 := abs_sub_abs_le_abs_sub 1 (x * q ^ (l : ℤ))
  rw [abs_one] at h2
  linarith

lemma q48 {z : ℝ} (hz : |z| < 1) : HasSum (fun j : ℕ => z ^ j / q19 x q j) (q46 x q z) := by
  refine Summable.hasSum ?_
  have hpos : 0 < 1 - |x| := by linarith
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (abs_nonneg z) hz).div_const (1 - |x|))
    fun j => ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow]
  exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg z) j) hpos (q47 hq j)

/-- **Cauchy product / Padé tail**: `Q(z) F(z) - P(z) = ∑_{m} R(2n+1+m) z^(2n+1+m)`. -/
theorem q49 (hq0 : q ≠ 0) (hx0 : x ≠ 0) (hqr : ∀ j : ℤ, j ≠ 0 → q ^ j ≠ 1)
    (hlam : ∀ l : ℤ, x * q ^ l ≠ 1) (n : ℕ) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun m : ℕ => q24 x q n ((2 * n + 1 + m : ℕ) : ℤ) * z ^ (2 * n + 1 + m))
      (q44 x q n z * q46 x q z - q45 x q n z) := by
  -- the i-th shifted copy of F
  let g : ℕ → ℕ → ℝ := fun i m => if i ≤ m then q23 x q n i * z ^ m / q19 x q ((m : ℤ) - i) else 0
  have hg : ∀ i ∈ range (n + 1), HasSum (g i) (q23 x q n i * z ^ i * q46 x q z) := by
    intro i _
    have h1 := (q48 hx hq hz).mul_left (q23 x q n i * z ^ i)
    refine (hasSum_nat_add_iff' i).mp ?_
    have hzero : ∑ k ∈ range i, g i k = 0 :=
      Finset.sum_eq_zero fun k hk => by
        simp only [g, if_neg (show ¬ i ≤ k by have := Finset.mem_range.mp hk; omega)]
    rw [hzero, sub_zero]
    have key : ∀ j : ℕ, g i (j + i) = q23 x q n i * z ^ i * (z ^ j / q19 x q j) := by
      intro j
      simp only [g, if_pos (show i ≤ j + i by omega)]
      push_cast
      rw [add_sub_cancel_right, pow_add]
      ring
    simp only [key]
    exact h1
  have hsum := hasSum_sum hg
  rw [← Finset.sum_mul] at hsum
  -- the polynomial P as a finitely supported series
  let pt : ℕ → ℝ := fun m => if m < n + 1 then q42 x q n m * z ^ m else 0
  have hP : HasSum pt (q45 x q n z) := by
    refine (hasSum_nat_add_iff' (n + 1)).mp ?_
    have h0 : (fun j => pt (j + (n + 1))) = fun _ => (0 : ℝ) := by
      funext j; simp only [pt, if_neg (show ¬ j + (n + 1) < n + 1 by omega)]
    have h1 : q45 x q n z - ∑ k ∈ range (n + 1), pt k = 0 := by
      unfold q45
      rw [sub_eq_zero]
      refine Finset.sum_congr rfl fun m hm => ?_
      simp only [pt, if_pos (Finset.mem_range.mp hm)]
    rw [h0, h1]
    exact hasSum_zero
  have hdiff := hsum.sub hP
  have hQ : (∑ i ∈ range (n + 1), q23 x q n i * z ^ i) = q44 x q n z := rfl
  rw [hQ] at hdiff
  -- identify the coefficients
  have hcoef : ∀ m : ℕ, (∑ i ∈ range (n + 1), g i m) - pt m =
      if 2 * n + 1 ≤ m then q24 x q n m * z ^ m else 0 := by
    intro m
    rcases Nat.lt_or_ge m (n + 1) with hm | hm
    · -- m ≤ n: the coefficient is p_m
      have : ∑ i ∈ range (n + 1), g i m = q42 x q n m * z ^ m := by
        unfold q42
        rw [Finset.sum_mul, ← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : m + 1 ≤ n + 1))]
        · refine Finset.sum_congr rfl fun i hi => ?_
          simp only [g, if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
          ring
        · intro i _ hi
          simp only [g, if_neg (show ¬ i ≤ m by simpa [Nat.lt_succ_iff] using hi)]
      rw [this, if_neg (by omega)]
      simp only [pt, if_pos hm, sub_self]
    · have : ∑ i ∈ range (n + 1), g i m = q24 x q n m * z ^ m := by
        unfold q24
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [g, if_pos (show i ≤ m by have := Finset.mem_range.mp hi; omega)]
        ring
      rw [this]
      simp only [pt, if_neg (show ¬ m < n + 1 by omega), sub_zero]
      split_ifs with h2
      · rfl
      · rw [q41 hq0 hx0 hqr hlam n m (by omega) (by omega), zero_mul]
  have hfun : (fun m => (∑ i ∈ range (n + 1), g i m) - pt m) =
      fun m => if 2 * n + 1 ≤ m then q24 x q n m * z ^ m else 0 := funext hcoef
  -- shift by 2n+1
  rw [hfun] at hdiff
  have := (hasSum_nat_add_iff' (2 * n + 1)).mpr hdiff
  have hzero : ∑ k ∈ range (2 * n + 1),
      (if 2 * n + 1 ≤ k then q24 x q n k * z ^ k else (0 : ℝ)) = 0 :=
    Finset.sum_eq_zero fun k hk => by
      simp only [if_neg (show ¬ 2 * n + 1 ≤ k by have := Finset.mem_range.mp hk; omega)]
  rw [hzero, sub_zero] at this
  have hf : (fun m : ℕ => if 2 * n + 1 ≤ m + (2 * n + 1) then q24 x q n ((m + (2 * n + 1) : ℕ) : ℤ) *
      z ^ (m + (2 * n + 1)) else (0 : ℝ)) =
      fun m : ℕ => q24 x q n ((2 * n + 1 + m : ℕ) : ℤ) * z ^ (2 * n + 1 + m) := by
    funext m
    rw [if_pos (by omega), add_comm m]
  rw [hf] at this
  exact this

end Real

end OMA.Pa.Pade

end

section
-- from Linear.lean
/-
Wythoff campaign / F1 / OMAW/Linear.lean : the linear form of ym1/proof.md §5 (shift s = n), real side,
and the parameter facts needed to apply the generic Padé lemmas on both sides:
  real side x = t = φ⁻¹, q = p = ψ/φ;   conjugate side x = -φ, q = φ/ψ.
Main result `q68`: for seeds a ≥ 1 and |ρ_n| < 1,
  Q(ρ) · (A φ^n ∑_m 1/W_{n+m}) - P(ρ) = ∑_m R(2n+1+m) ρ^{2n+1+m}   (HasSum form).
-/

open Finset Real
open scoped goldenRatio


namespace OMA.Pa

open Pade

/-! ### Parameter facts -/

lemma q50 : |q7| = φ⁻¹ := abs_of_pos q13

lemma q51 : |q8| = φ⁻¹ ^ 2 := by
  unfold q8
  rw [abs_div, abs_of_pos goldenRatio_pos, abs_of_neg goldenConj_neg]
  have : -ψ = φ⁻¹ := inv_goldenRatio.symm
  rw [this, sq, div_eq_mul_inv]

lemma q52 : q8 ≠ 0 := by
  unfold q8; exact div_ne_zero goldenConj_ne_zero goldenRatio_ne_zero

lemma q53 : q7 ≠ 0 := q13.ne'

/-- `|φ^k| = 1` only for `k = 0`. -/
lemma q54 {k : ℤ} (hk : k ≠ 0) : φ ^ k ≠ 1 := by
  intro q339
  rcases lt_or_gt_of_ne hk with hk | hk
  · have := zpow_lt_one_of_neg₀ one_lt_goldenRatio hk
    linarith
  · have := one_lt_zpow₀ one_lt_goldenRatio hk
    linarith

lemma q55 (j : ℤ) : |q8 ^ j| = φ ^ (-2 * j) := by
  rw [abs_zpow, q51, ← zpow_natCast, ← zpow_mul, inv_zpow']
  congr 1; push_cast; ring

lemma q56 {j : ℤ} (hj : j ≠ 0) : q8 ^ j ≠ 1 := by
  intro q339
  have := q55 j
  rw [q339, abs_one] at this
  exact q54 (by omega : -2 * j ≠ 0) this.symm

lemma q57 (l : ℤ) : q7 * q8 ^ l ≠ 1 := by
  intro q339
  have h1 : |q7 * q8 ^ l| = φ ^ (-(2 * l + 1)) := by
    rw [abs_mul, q50, q55, ← zpow_neg_one, ← zpow_add₀ goldenRatio_ne_zero]
    congr 1; ring
  rw [q339, abs_one] at h1
  exact q54 (by omega : -(2 * l + 1) ≠ 0) h1.symm

/-- Conjugate parameters: `σ t = -φ`, `σ p = φ/ψ`. -/
noncomputable def q58 : ℝ := -φ
noncomputable def q59 : ℝ := φ / ψ

lemma q60 : q59 ≠ 0 := div_ne_zero goldenRatio_ne_zero goldenConj_ne_zero

lemma q61 (j : ℤ) : |q59 ^ j| = φ ^ (2 * j) := by
  unfold q59
  rw [abs_zpow, abs_div, abs_of_pos goldenRatio_pos, abs_of_neg goldenConj_neg]
  have : -ψ = φ⁻¹ := inv_goldenRatio.symm
  rw [this, div_inv_eq_mul, ← sq, ← zpow_natCast, ← zpow_mul]
  norm_num

lemma q62 {j : ℤ} (hj : j ≠ 0) : q59 ^ j ≠ 1 := by
  intro q339
  have := q61 j
  rw [q339, abs_one] at this
  exact q54 (by omega : 2 * j ≠ 0) this.symm

lemma q63 (l : ℤ) : q58 * q59 ^ l ≠ 1 := by
  intro q339
  have h1 : |q58 * q59 ^ l| = φ ^ (2 * l + 1) := by
    rw [abs_mul, q61, q58, abs_neg, abs_of_pos goldenRatio_pos]
    rw [zpow_add₀ goldenRatio_ne_zero, zpow_one, mul_comm]
  rw [q339, abs_one] at h1
  exact q54 (by omega : 2 * l + 1 ≠ 0) h1.symm

lemma q64 : q58 ≠ 0 := neg_ne_zero.mpr goldenRatio_ne_zero

/-! ### The linear form -/

lemma q65 : |q7| < 1 := by rw [q50]; exact inv_lt_one_of_one_lt₀ one_lt_goldenRatio

lemma q66 : |q8| ≤ 1 := q15.le

/-- The dual series is `F(ρ)` of the Padé file. -/
lemma q67 (a b : ℕ) (ha : 1 ≤ a) (s : ℕ) (hρ : |q9 a b s| < 1) :
    (q5 a b * φ ^ s) * ∑' m : ℕ, (1 : ℝ) / (q0 a b (s + m) : ℝ) = q46 q7 q8 (q9 a b s) := by
  rw [q18 a b ha s hρ]
  unfold q46 q19
  refine tsum_congr fun j => ?_
  rw [zpow_natCast]

/-- **Linear form** (ym1 §5): `Q(ρ)(A_n S_n) - P(ρ) = ∑_{m ≥ 2n+1} R(m) ρ^m`. -/
theorem q68 (a b : ℕ) (ha : 1 ≤ a) (n : ℕ) (hρ : |q9 a b n| < 1) :
    HasSum (fun m : ℕ => q24 q7 q8 n ((2 * n + 1 + m : ℕ) : ℤ) * (q9 a b n) ^ (2 * n + 1 + m))
      (q44 q7 q8 n (q9 a b n) * ((q5 a b * φ ^ n) * ∑' m : ℕ, (1 : ℝ) / (q0 a b (n + m) : ℝ))
        - q45 q7 q8 n (q9 a b n)) := by
  rw [q67 a b ha n hρ]
  exact q49 q65 q66 q52 q53 (fun j hj => q56 hj)
    q57 n hρ

/-! ### The integer-form shape `Λ = a S - b` (ym1 §5) -/

/-- `a_n = Q(ρ) A_n`. -/
noncomputable def q69 (a b n : ℕ) : ℝ := q44 q7 q8 n (q9 a b n) * (q5 a b * φ ^ n)

/-- `H_n = ∑_{k<n} 1/W_k`. -/
noncomputable def q70 (a b n : ℕ) : ℝ := ∑ k ∈ range n, (1 : ℝ) / (q0 a b k : ℝ)

/-- `b_n = a_n H_n + P(ρ)`. -/
noncomputable def q71 (a b n : ℕ) : ℝ := q69 a b n * q70 a b n + q45 q7 q8 n (q9 a b n)

/-- Summability of `1/q0` (positive Fibonacci-type sequence; geometric comparison through the dual series is not
needed: `W_k ≥ F_k`-type growth via the Binet form). -/
lemma q72 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Summable (fun k : ℕ => (1 : ℝ) / (q0 a b k : ℝ)) := by
  -- 1/W_{k+1} ≤ 1/F_{k+1} ≤ ... use W_(k+1) ≥ fib(k+1) and the geometric bound fib(k+2) ≥ φ^k
  have hfib : ∀ k : ℕ, φ ^ k ≤ (Nat.fib (k + 2) : ℝ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      match k, ih with
      | 0, _ => simp
      | 1, _ =>
        simp [Nat.fib_add_two]
        linarith [goldenRatio_lt_two]
      | k + 2, ih =>
        have h1 := ih k (by omega)
        have h2 := ih (k + 1) (by omega)
        have e : φ ^ (k + 2) = φ ^ k + φ ^ (k + 1) := by rw [pow_add, goldenRatio_sq]; ring
        rw [e, show k + 2 + 2 = (k + 2) + 2 from rfl, Nat.fib_add_two, Nat.cast_add]
        have : k + 1 + 2 = k + 2 + 1 := by ring
        rw [this] at h2
        linarith
  have hW : ∀ k : ℕ, (Nat.fib (k + 2) : ℝ) ≤ 2 * (q0 a b (k + 1) : ℝ) := by
    intro k
    have h1 : Nat.fib (k + 2) ≤ 2 * Nat.fib (k + 1) := by
      rw [Nat.fib_add_two]; have := Nat.fib_le_fib_succ (n := k); omega
    have h2 := q3 (a := a) hb k
    exact_mod_cast h1.trans (Nat.mul_le_mul_left 2 h2)
  refine (summable_nat_add_iff 1).mp ?_
  have hgeom : Summable (fun k : ℕ => 2 * (φ⁻¹) ^ k) :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr goldenRatio_pos.le)
      (inv_lt_one_of_one_lt₀ one_lt_goldenRatio)).mul_left 2
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hgeom
  · have := q4 ha hb (k + 1); positivity
  · have hw : (0 : ℝ) < q0 a b (k + 1) := by exact_mod_cast q4 ha hb (k + 1)
    have hb' := (hfib k).trans (hW k)
    rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ hw (pow_pos goldenRatio_pos k)]
    linarith

/-- **`Λ_n = a_n S - b_n = ∑_{m ≥ 2n+1} R(m) ρ^m`** for `S = ∑_k 1/W_k`. -/
theorem q73 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) (hρ : |q9 a b n| < 1) :
    HasSum (fun m : ℕ => q24 q7 q8 n ((2 * n + 1 + m : ℕ) : ℤ) * (q9 a b n) ^ (2 * n + 1 + m))
      (q69 a b n * (∑' k : ℕ, (1 : ℝ) / (q0 a b k : ℝ)) - q71 a b n) := by
  have hsplit := ((q72 a b ha hb).sum_add_tsum_nat_add n).symm
  have q339 := q68 a b ha n hρ
  convert q339 using 1
  unfold q71 q69 q70
  rw [hsplit]
  have : ∀ m : ℕ, q0 a b (m + n) = q0 a b (n + m) := fun m => by rw [add_comm]
  simp_rw [this]
  ring

end OMA.Pa

end

section
-- from YM1Basic.lean
/-!
# YM1: crude analytic bounds for the R3* ledger

Self-contained (only Mathlib).  Everything is stated for explicit real expressions in `φ`, `ψ`, so that the Padé
files can instantiate by unfolding.  The margin of the proof is quadratic (`n^2/16`), hence every constant may be
of size `O(1)^n`: we only use per-factor bounds and exact exponent bookkeeping.

Notation (as in `lean/Dual.lean`): `q7 = φ⁻¹`, `q8 = ψ / φ`; conjugates `σ q7 = -φ`, `σ q8 = φ / ψ`.
-/

namespace OMA.YM1

open Real Finset
open scoped goldenRatio

/-! ## Basic facts about φ -/

lemma q74 : 0 < φ := goldenRatio_pos
lemma q75 : 1 < φ := one_lt_goldenRatio
lemma q76 : 0 < φ⁻¹ := inv_pos.mpr q74
lemma q77 : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ q75
lemma q78 : φ⁻¹ ≤ 1 := q77.le

lemma q79 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma q80 : φ ^ 2 = φ + 1 := by
  unfold goldenRatio; linear_combination q79 / 4

lemma q81 : φ * ψ = -1 := by
  unfold goldenRatio goldenConj; linear_combination (-1 / 4 : ℝ) * q79

lemma q82 : ψ = -φ⁻¹ := by
  have hne : φ ≠ 0 := q74.ne'
  have q339 := q81
  calc ψ = φ⁻¹ * (φ * ψ) := by rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    _ = -φ⁻¹ := by rw [q339]; ring

lemma q83 : φ⁻¹ = φ - 1 := by
  have hne : φ ≠ 0 := q74.ne'
  have q339 : φ * (φ - 1) = 1 := by nlinarith [q80]
  calc φ⁻¹ = φ⁻¹ * (φ * (φ - 1)) := by rw [q339, mul_one]
    _ = φ - 1 := by rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

lemma q84 : |ψ| = φ⁻¹ := by
  rw [q82, abs_neg, abs_of_pos q76]

/-- `1 - φ⁻¹ = φ⁻¹ ^ 2`. -/
lemma q85 : 1 - φ⁻¹ = φ⁻¹ ^ 2 := by
  rw [q83]; nlinarith [q80]

lemma q86 {k : ℕ} (hk : 1 ≤ k) : φ⁻¹ ^ k ≤ φ⁻¹ := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ]
  have : φ⁻¹ ^ m ≤ 1 := pow_le_one₀ q76.le q78
  nlinarith [q76]

lemma q51 : |ψ / φ| = φ⁻¹ ^ 2 := by
  rw [abs_div, q84, abs_of_pos q74, div_eq_mul_inv, sq]

lemma q87 : |φ / ψ| = φ ^ 2 := by
  have : φ / ψ = -(φ ^ 2) := by
    have hne : φ ≠ 0 := q74.ne'
    rw [q82, div_neg, div_eq_mul_inv, inv_inv, sq]
  rw [this, abs_neg, abs_of_pos (by positivity)]

/-- `|q7 * q8^j| = φ⁻¹^(2j+1)`. -/
lemma q88 (j : ℕ) : |φ⁻¹ * (ψ / φ) ^ j| = φ⁻¹ ^ (2 * j + 1) := by
  rw [abs_mul, abs_pow, q51, abs_of_pos q76, ← pow_mul, pow_succ]; ring

/-- `|σ q7 * (σ q8)^j| = φ^(2j+1)`. -/
lemma q89 (j : ℕ) : |(-φ) * (φ / ψ) ^ j| = φ ^ (2 * j + 1) := by
  rw [abs_mul, abs_pow, q87, abs_neg, abs_of_pos q74, ← pow_mul, pow_succ]; ring

lemma q90 (j : ℕ) : |(ψ / φ) ^ j| = φ⁻¹ ^ (2 * j) := by
  rw [abs_pow, q51, ← pow_mul]

lemma q91 (j : ℕ) : |(φ / ψ) ^ j| = φ ^ (2 * j) := by
  rw [abs_pow, q87, ← pow_mul]

/-! ## Per-factor bounds -/

/-- Small factor, upper bound. -/
lemma q92 {y : ℝ} (q339 : |y| ≤ 1) : |1 - y| ≤ 2 := by
  calc |1 - y| ≤ |(1 : ℝ)| + |y| := abs_sub _ _
    _ ≤ 2 := by rw [abs_one]; linarith

/-- Small factor, lower bound: `|y| ≤ φ⁻¹ → φ⁻¹^2 ≤ |1 - y|`. -/
lemma q93 {y : ℝ} (q339 : |y| ≤ φ⁻¹) : φ⁻¹ ^ 2 ≤ |1 - y| := by
  have h1 : 1 - |y| ≤ |1 - y| := by
    have := abs_sub_abs_le_abs_sub (1 : ℝ) y
    rw [abs_one] at this; exact this
  rw [← q85]; linarith

/-- Large factor, upper bound: `1 ≤ |y| → |1 - y| ≤ 2 |y|`. -/
lemma q94 {y : ℝ} (q339 : 1 ≤ |y|) : |1 - y| ≤ 2 * |y| := by
  calc |1 - y| ≤ |(1 : ℝ)| + |y| := abs_sub _ _
    _ ≤ 2 * |y| := by rw [abs_one]; linarith

/-- Large factor, lower bound: `φ ≤ |y| → φ⁻¹^2 |y| ≤ |1 - y|`. -/
lemma q95 {y : ℝ} (q339 : φ ≤ |y|) : φ⁻¹ ^ 2 * |y| ≤ |1 - y| := by
  have h1 : |y| - 1 ≤ |1 - y| := by
    have := abs_sub_abs_le_abs_sub y (1 : ℝ)
    rw [abs_one, abs_sub_comm] at this; exact this
  have hy : 1 ≤ φ⁻¹ * |y| := by
    rw [← inv_mul_cancel₀ q74.ne']
    exact mul_le_mul_of_nonneg_left q339 q76.le
  have : φ⁻¹ ^ 2 * |y| = |y| - φ⁻¹ * |y| := by
    rw [← q85]; ring
  rw [this]; linarith

/-! ## Product bounds -/

lemma q96 (n : ℕ) (f g : ℕ → ℝ) (h0 : ∀ i < n, 0 ≤ f i) (q339 : ∀ i < n, f i ≤ g i) :
    ∏ i ∈ range n, f i ≤ ∏ i ∈ range n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, prod_range_succ]
    have hf : 0 ≤ ∏ i ∈ range n, f i := prod_nonneg (fun i hi => h0 i (by simp at hi; omega))
    apply mul_le_mul (ih (fun i hi => h0 i (by omega)) (fun i hi => q339 i (by omega))) (q339 n (by omega))
      (h0 n (by omega)) (hf.trans (ih (fun i hi => h0 i (by omega)) (fun i hi => q339 i (by omega))))

lemma q97 (n : ℕ) (f g : ℕ → ℝ) (q339 : ∀ i < n, |f i| ≤ g i) :
    |∏ i ∈ range n, f i| ≤ ∏ i ∈ range n, g i := by
  rw [Finset.abs_prod]
  exact q96 n _ _ (fun i _ => abs_nonneg _) q339

lemma q98 (n : ℕ) (f g : ℕ → ℝ) (h0 : ∀ i < n, 0 ≤ g i)
    (q339 : ∀ i < n, g i ≤ |f i|) : ∏ i ∈ range n, g i ≤ |∏ i ∈ range n, f i| := by
  rw [Finset.abs_prod]
  exact q96 n _ _ h0 q339

/-- Exponent bookkeeping: `∏_{j<n} c^(2(a+j)+1) = c^(n(2a+n))`. -/
lemma q99 (c : ℝ) (a n : ℕ) :
    ∏ j ∈ range n, c ^ (2 * (a + j) + 1) = c ^ (n * (2 * a + n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih, ← pow_add]
    congr 1; ring

/-! ### The four Pochhammer-type products, real side -/

/-- `(t p^a; p)_n`, real side: `φ^{-2n} ≤ |·| ≤ 2^n`. -/
lemma q100 (a n : ℕ) :
    φ⁻¹ ^ (2 * n) ≤ |∏ j ∈ range n, (1 - φ⁻¹ * (ψ / φ) ^ (a + j))| ∧
      |∏ j ∈ range n, (1 - φ⁻¹ * (ψ / φ) ^ (a + j))| ≤ 2 ^ n := by
  constructor
  · have := q98 n (fun j => 1 - φ⁻¹ * (ψ / φ) ^ (a + j)) (fun _ => φ⁻¹ ^ 2)
      (fun _ _ => by positivity) (fun j _ => q93 (by
        rw [q88]
        exact q86 (by omega)))
    simpa [prod_const, card_range, ← pow_mul] using this
  · have := q97 n (fun j => 1 - φ⁻¹ * (ψ / φ) ^ (a + j)) (fun _ => 2)
      (fun j _ => q92 (by
        rw [q88]; exact pow_le_one₀ q76.le q78))
    simpa [prod_const, card_range] using this

/-- `(p^{a+1}; p)_n`, real side: `φ^{-2n} ≤ |·| ≤ 2^n`. -/
lemma q101 (a n : ℕ) :
    φ⁻¹ ^ (2 * n) ≤ |∏ j ∈ range n, (1 - (ψ / φ) ^ (a + j + 1))| ∧
      |∏ j ∈ range n, (1 - (ψ / φ) ^ (a + j + 1))| ≤ 2 ^ n := by
  constructor
  · have := q98 n (fun j => 1 - (ψ / φ) ^ (a + j + 1)) (fun _ => φ⁻¹ ^ 2)
      (fun _ _ => by positivity) (fun j _ => q93 (by
        rw [q90]
        exact q86 (by omega)))
    simpa [prod_const, card_range, ← pow_mul] using this
  · have := q97 n (fun j => 1 - (ψ / φ) ^ (a + j + 1)) (fun _ => 2)
      (fun j _ => q92 (by
        rw [q90]; exact pow_le_one₀ q76.le q78))
    simpa [prod_const, card_range] using this

/-! ### Conjugate side -/

lemma q102 (k : ℕ) : 1 ≤ φ ^ k := one_le_pow₀ q75.le

lemma q103 {k : ℕ} (hk : 1 ≤ k) : φ ≤ φ ^ k := by
  calc φ = φ ^ 1 := (pow_one φ).symm
    _ ≤ φ ^ k := pow_le_pow_right₀ q75.le hk

/-- `(σt (σp)^a; σp)_n`: `φ^{-2n} φ^{n(2a+n)} ≤ |·| ≤ 2^n φ^{n(2a+n)}`. -/
lemma q104 (a n : ℕ) :
    φ⁻¹ ^ (2 * n) * φ ^ (n * (2 * a + n)) ≤ |∏ j ∈ range n, (1 - (-φ) * (φ / ψ) ^ (a + j))| ∧
      |∏ j ∈ range n, (1 - (-φ) * (φ / ψ) ^ (a + j))| ≤ 2 ^ n * φ ^ (n * (2 * a + n)) := by
  constructor
  · have := q98 n (fun j => 1 - (-φ) * (φ / ψ) ^ (a + j))
      (fun j => φ⁻¹ ^ 2 * φ ^ (2 * (a + j) + 1)) (fun _ _ => by positivity)
      (fun j _ => by
        have q339 := q95 (y := (-φ) * (φ / ψ) ^ (a + j)) (by
          rw [q89]; exact q103 (by omega))
        rwa [q89] at q339)
    rw [prod_mul_distrib, prod_const, card_range, ← pow_mul, q99] at this
    exact this
  · have := q97 n (fun j => 1 - (-φ) * (φ / ψ) ^ (a + j))
      (fun j => 2 * φ ^ (2 * (a + j) + 1))
      (fun j _ => by
        have q339 := q94 (y := (-φ) * (φ / ψ) ^ (a + j)) (by
          rw [q89]; exact q102 _)
        rwa [q89] at q339)
    rw [prod_mul_distrib, prod_const, card_range, q99] at this
    exact this

/-- `((σp)^{a+1}; σp)_n`: `φ^{-2n} φ^{n(2a+n+1)} ≤ |·| ≤ 2^n φ^{n(2a+n+1)}`. -/
lemma q105 (a n : ℕ) :
    φ⁻¹ ^ (2 * n) * φ ^ (n * (2 * a + n + 1)) ≤ |∏ j ∈ range n, (1 - (φ / ψ) ^ (a + j + 1))| ∧
      |∏ j ∈ range n, (1 - (φ / ψ) ^ (a + j + 1))| ≤ 2 ^ n * φ ^ (n * (2 * a + n + 1)) := by
  have hexp : ∀ m : ℕ, ∏ j ∈ range m, φ ^ (2 * (a + j + 1)) = φ ^ (m * (2 * a + m + 1)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [prod_range_succ, ih, ← pow_add]; congr 1; ring
  constructor
  · have := q98 n (fun j => 1 - (φ / ψ) ^ (a + j + 1))
      (fun j => φ⁻¹ ^ 2 * φ ^ (2 * (a + j + 1))) (fun _ _ => by positivity)
      (fun j _ => by
        have q339 := q95 (y := (φ / ψ) ^ (a + j + 1)) (by
          rw [q91]; exact q103 (by omega))
        rwa [q91] at q339)
    rw [prod_mul_distrib, prod_const, card_range, ← pow_mul, hexp] at this
    exact this
  · have := q97 n (fun j => 1 - (φ / ψ) ^ (a + j + 1))
      (fun j => 2 * φ ^ (2 * (a + j + 1)))
      (fun j _ => by
        have q339 := q94 (y := (φ / ψ) ^ (a + j + 1)) (by
          rw [q91]; exact q102 _)
        rwa [q91] at q339)
    rw [prod_mul_distrib, prod_const, card_range, hexp] at this
    exact this

lemma q106 (n : ℕ) : (n : ℝ) + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => push_cast; rw [pow_succ]; nlinarith [one_le_two_pow n]
where one_le_two_pow (n : ℕ) : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)

end OMA.YM1

end

section
-- from YM1Bounds.lean
/-!
# YM1: Section 6 bounds (ym1/proof.md) for F1's generic Padé objects

Real side `xr = φ⁻¹`, `qr = ψ/φ`; conjugate side `xc = -φ`, `qc = φ/ψ`.  Crude constants (`4^n`), exact quadratic
exponents.
-/

namespace OMA.YM1

open Real Finset OMA.Pa.Pade
open scoped goldenRatio

/-! ## zpow helpers -/

lemma q107 {a : ℝ} (ha0 : 0 < a) (ha1 : a ≠ 1) {j : ℤ} (hj : j ≠ 0) : a ^ j ≠ 1 := by
  intro q339
  have hl := congrArg Real.log q339
  rw [Real.log_zpow, Real.log_one] at hl
  have hla : Real.log a = 0 := by
    rcases mul_eq_zero.mp hl with h1 | h1
    · exact absurd (by exact_mod_cast h1) hj
    · exact h1
  rcases Real.log_eq_zero.mp hla with h2 | h2 | h2
  · linarith
  · exact ha1 h2
  · linarith

lemma q108 : φ⁻¹ ≠ 1 := q77.ne

lemma q109 : φ ≠ 1 := q75.ne'

lemma q110 (l : ℤ) : |(ψ / φ) ^ l| = φ⁻¹ ^ (2 * l) := by
  rw [abs_zpow, q51, zpow_mul, zpow_ofNat]

lemma q111 (l : ℤ) : |φ⁻¹ * (ψ / φ) ^ l| = φ⁻¹ ^ (2 * l + 1) := by
  rw [abs_mul, q110, abs_of_pos q76, zpow_add₀ q76.ne', zpow_one, mul_comm]

lemma q112 (l : ℤ) : |(φ / ψ) ^ l| = φ ^ (2 * l) := by
  rw [abs_zpow, q87, zpow_mul, zpow_ofNat]

lemma q113 (l : ℤ) : |(-φ) * (φ / ψ) ^ l| = φ ^ (2 * l + 1) := by
  rw [abs_mul, q112, abs_neg, abs_of_pos q74, zpow_add₀ q74.ne', zpow_one, mul_comm]

lemma q114 : ψ / φ ≠ 0 := by
  intro q339; have := q51; rw [q339, abs_zero] at this; have := q76; nlinarith [sq_nonneg φ⁻¹]

lemma q115 : φ / ψ ≠ 0 := by
  intro q339; have := q87; rw [q339, abs_zero] at this; have := q74; nlinarith [sq_nonneg φ]

/-- F1's Lagrange hypotheses, real side. -/
theorem q116 :
    ψ / φ ≠ 0 ∧ φ⁻¹ ≠ 0 ∧ (∀ j : ℤ, j ≠ 0 → (ψ / φ) ^ j ≠ 1) ∧ (∀ l : ℤ, φ⁻¹ * (ψ / φ) ^ l ≠ 1) := by
  refine ⟨q114, q76.ne', fun j hj q339 => ?_, fun l q339 => ?_⟩
  · have h1 : |(ψ / φ) ^ j| = 1 := by rw [q339, abs_one]
    rw [q110] at h1
    exact q107 q76 q108 (by omega) h1
  · have h1 : |φ⁻¹ * (ψ / φ) ^ l| = 1 := by rw [q339, abs_one]
    rw [q111] at h1
    exact q107 q76 q108 (by omega) h1

/-- F1's Lagrange hypotheses, conjugate side. -/
theorem q117 :
    φ / ψ ≠ 0 ∧ (-φ) ≠ 0 ∧ (∀ j : ℤ, j ≠ 0 → (φ / ψ) ^ j ≠ 1) ∧ (∀ l : ℤ, (-φ) * (φ / ψ) ^ l ≠ 1) := by
  refine ⟨q115, neg_ne_zero.mpr q74.ne', fun j hj q339 => ?_, fun l q339 => ?_⟩
  · have h1 : |(φ / ψ) ^ j| = 1 := by rw [q339, abs_one]
    rw [q112] at h1
    exact q107 q74 q109 (by omega) h1
  · have h1 : |(-φ) * (φ / ψ) ^ l| = 1 := by rw [q339, abs_one]
    rw [q113] at h1
    exact q107 q74 q109 (by omega) h1

/-! ## Real side: the remainder coefficients `R(m)`, `m ≥ 2n+1` -/

lemma q118 : ψ / φ < 0 := div_neg_of_neg_of_pos (by rw [q82]; exact neg_lt_zero.mpr q76) q74

lemma q119 (k : ℕ) : |(ψ / φ) ^ k| ≤ 1 := by
  rw [q90]; exact pow_le_one₀ q76.le q78

lemma q120 {k : ℕ} (hk : 1 ≤ k) : |(ψ / φ) ^ k| < 1 := by
  rw [q90]; exact pow_lt_one₀ q76.le q77 (by omega)

lemma q121 (k : ℕ) : q19 φ⁻¹ (ψ / φ) (k : ℤ) = 1 - φ⁻¹ * (ψ / φ) ^ k := by
  unfold q19; rw [zpow_natCast]

lemma q122 (k : ℕ) : 0 < q19 φ⁻¹ (ψ / φ) (k : ℤ) := by
  rw [q121]
  have q339 := q88 k
  have : |φ⁻¹ * (ψ / φ) ^ k| < 1 := by
    rw [q339]; exact pow_lt_one₀ q76.le q77 (by omega)
  have := (abs_lt.mp this).2; linarith

lemma q123 (k : ℕ) : φ⁻¹ ^ 2 ≤ |q19 φ⁻¹ (ψ / φ) (k : ℤ)| := by
  rw [q121]; apply q93; rw [q88]; exact q86 (by omega)

lemma q124 (k : ℕ) : |q19 φ⁻¹ (ψ / φ) (k : ℤ)| ≤ 2 := by
  rw [q121]; apply q92; rw [q88]
  exact pow_le_one₀ q76.le q78

lemma q125 (n : ℕ) : |q20 (ψ / φ) n| ≤ 2 ^ n := by
  unfold q20
  have := q97 n (fun j => 1 - (ψ / φ) ^ (j + 1)) (fun _ => 2)
    (fun j _ => q92 (q119 _))
  simpa [prod_const, card_range] using this

lemma q126 (n : ℕ) : 0 < q20 (ψ / φ) n := by
  unfold q20
  apply prod_pos; intro j _
  have := (abs_lt.mp (q120 (k := j + 1) (by omega))).2; linarith

lemma q127 (n : ℕ) :
    (∏ l ∈ range n, φ⁻¹ ^ (2 * (n + 1 + l))) * φ⁻¹ ^ n = φ⁻¹ ^ (n * (3 * n + 2)) := by
  have q339 := q99 φ⁻¹ (n + 1) n
  rw [prod_congr rfl (fun l _ => pow_succ φ⁻¹ (2 * (n + 1 + l))), prod_mul_distrib, prod_const,
    card_range] at q339
  rw [q339]; congr 1; ring

/-- Closed form of `R(m)` on the real side, as a quotient. -/
lemma q128 (n M : ℕ) :
    q24 φ⁻¹ (ψ / φ) n (M : ℤ) =
      (φ⁻¹ ^ n * q20 (ψ / φ) n * ∏ l ∈ range n, ((ψ / φ) ^ M - (ψ / φ) ^ (n + 1 + l))) /
        ∏ i ∈ range (n + 1), q19 φ⁻¹ (ψ / φ) ((M : ℤ) - i) := by
  obtain ⟨h1, h2, h3, h4⟩ := q116
  have hR := q40 h1 h2 h3 h4 n (M : ℤ)
  have hP : ∏ i ∈ range (n + 1), q19 φ⁻¹ (ψ / φ) ((M : ℤ) - i) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => q26 h4 _
  rw [eq_div_iff hP, hR, zpow_natCast]

/-- **(R)** `|R(m)| ≤ 4^n φ² φ^{-3n²}` for `m ≥ 2n+1`. -/
theorem q129 (n : ℕ) (m : ℤ) (hm : 2 * (n : ℤ) + 1 ≤ m) :
    |q24 φ⁻¹ (ψ / φ) n m| ≤ 4 ^ n * φ ^ 2 * φ⁻¹ ^ (3 * n ^ 2) := by
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, m = M := ⟨m.toNat, by omega⟩
  have hM : 2 * n + 1 ≤ M := by omega
  rw [q128, abs_div]
  -- denominator
  have hden : (φ⁻¹ ^ 2) ^ (n + 1) ≤ |∏ i ∈ range (n + 1), q19 φ⁻¹ (ψ / φ) ((M : ℤ) - i)| := by
    have := q98 (n + 1) (fun i => q19 φ⁻¹ (ψ / φ) ((M : ℤ) - i)) (fun _ => φ⁻¹ ^ 2)
      (fun _ _ => by positivity) (fun i hi => by
        have e : (M : ℤ) - i = ((M - i : ℕ) : ℤ) := by omega
        show φ⁻¹ ^ 2 ≤ |q19 φ⁻¹ (ψ / φ) ((M : ℤ) - i)|
        rw [e]; exact q123 _)
    simpa [prod_const, card_range] using this
  -- numerator
  have hwin : ∀ l < n, |(ψ / φ) ^ M - (ψ / φ) ^ (n + 1 + l)| ≤ 2 * φ⁻¹ ^ (2 * (n + 1 + l)) := by
    intro l hl
    have ha : |(ψ / φ) ^ M| ≤ φ⁻¹ ^ (2 * (n + 1 + l)) := by
      rw [q90]; exact pow_le_pow_of_le_one q76.le q78 (by omega)
    have hb : |(ψ / φ) ^ (n + 1 + l)| = φ⁻¹ ^ (2 * (n + 1 + l)) := q90 _
    calc |(ψ / φ) ^ M - (ψ / φ) ^ (n + 1 + l)| ≤ |(ψ / φ) ^ M| + |(ψ / φ) ^ (n + 1 + l)| := abs_sub _ _
      _ ≤ 2 * φ⁻¹ ^ (2 * (n + 1 + l)) := by rw [hb]; linarith
  have hprod := q97 n (fun l => (ψ / φ) ^ M - (ψ / φ) ^ (n + 1 + l))
    (fun l => 2 * φ⁻¹ ^ (2 * (n + 1 + l))) hwin
  rw [prod_mul_distrib, prod_const, card_range] at hprod
  have hnum : |φ⁻¹ ^ n * q20 (ψ / φ) n * ∏ l ∈ range n, ((ψ / φ) ^ M - (ψ / φ) ^ (n + 1 + l))| ≤
      4 ^ n * φ⁻¹ ^ (n * (3 * n + 2)) := by
    rw [abs_mul, abs_mul, abs_pow, abs_of_pos q76, ← q127]
    have hq := q125 n
    have e4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    calc φ⁻¹ ^ n * |q20 (ψ / φ) n| * |∏ l ∈ range n, ((ψ / φ) ^ M - (ψ / φ) ^ (n + 1 + l))|
        ≤ φ⁻¹ ^ n * 2 ^ n * (2 ^ n * ∏ l ∈ range n, φ⁻¹ ^ (2 * (n + 1 + l))) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hq (by positivity)) hprod (abs_nonneg _)
            (by positivity)
      _ = 4 ^ n * ((∏ l ∈ range n, φ⁻¹ ^ (2 * (n + 1 + l))) * φ⁻¹ ^ n) := by rw [e4]; ring
  have hdpos : 0 < (φ⁻¹ ^ 2) ^ (n + 1) := by positivity
  rw [div_le_iff₀ (lt_of_lt_of_le hdpos hden)]
  have key : 4 ^ n * φ⁻¹ ^ (n * (3 * n + 2)) = 4 ^ n * φ ^ 2 * φ⁻¹ ^ (3 * n ^ 2) * (φ⁻¹ ^ 2) ^ (n + 1) := by
    have hinv : φ ^ 2 * φ⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ q74.ne', one_pow]
    rw [← pow_mul]
    calc 4 ^ n * φ⁻¹ ^ (n * (3 * n + 2)) = 4 ^ n * (φ ^ 2 * φ⁻¹ ^ 2) * φ⁻¹ ^ (3 * n ^ 2 + 2 * n) := by
          rw [hinv, mul_one]; congr 2; ring
      _ = 4 ^ n * φ ^ 2 * φ⁻¹ ^ (3 * n ^ 2) * φ⁻¹ ^ (2 * (n + 1)) := by
          rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add, pow_add]; ring
  rw [key] at hnum
  exact hnum.trans (mul_le_mul_of_nonneg_left hden (by positivity))

/-! ## Real side: constant sign, tail bound, nonvanishing -/

/-- The sign exponent of `R(m)` for `m ≥ 2n+1`. -/
def q130 (n : ℕ) : ℕ := ∑ l ∈ range n, (n + 2 + l)

lemma q131 : ψ / φ = -(φ⁻¹ ^ 2) := by
  rw [q82, neg_div, div_eq_mul_inv, sq]

lemma q132 (a M : ℕ) (q339 : a < M) :
    0 < (-1) ^ (a + 1) * ((ψ / φ) ^ M - (ψ / φ) ^ a) := by
  obtain ⟨d, rfl⟩ : ∃ d, M = a + (d + 1) := ⟨M - a - 1, by omega⟩
  set r : ℝ := φ⁻¹ ^ 2 with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by rw [hr]; exact pow_lt_one₀ q76.le q77 (by norm_num)
  have hd : |(-1 : ℝ) ^ (d + 1) * r ^ (d + 1)| < 1 := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (pow_pos hr0 _)]
    exact pow_lt_one₀ hr0.le hr1 (by omega)
  have e : (-1 : ℝ) ^ (a + 1) * ((ψ / φ) ^ (a + (d + 1)) - (ψ / φ) ^ a) =
      r ^ a * (1 - (-1) ^ (d + 1) * r ^ (d + 1)) := by
    rw [q131, ← hr, neg_pow, neg_pow r, pow_add, pow_add (-1 : ℝ) a, pow_add r a]
    have h2 : ((-1 : ℝ) ^ a) * (-1) ^ a = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-((-1 : ℝ) ^ (d + 1) * r ^ a * r ^ (d + 1) - r ^ a)) * h2
  rw [e]
  have := (abs_lt.mp hd).2
  exact mul_pos (pow_pos hr0 _) (by linarith)

/-- **(S)** constant sign of `R(m)`, `m ≥ 2n+1`. -/
theorem q133 (n M : ℕ) (hM : 2 * n + 1 ≤ M) :
    0 < (-1) ^ q130 n * q24 φ⁻¹ (ψ / φ) n (M : ℤ) := by
  rw [q128, mul_div_assoc', q130, ← prod_pow_eq_pow_sum]
  apply div_pos
  · have hp : 0 < ∏ l ∈ range n, ((-1 : ℝ) ^ (n + 2 + l) * ((ψ / φ) ^ M - (ψ / φ) ^ (n + 1 + l))) :=
      prod_pos fun l hl => by
        have := q132 (n + 1 + l) M (by simp at hl; omega)
        rwa [show n + 1 + l + 1 = n + 2 + l by ring] at this
    rw [prod_mul_distrib] at hp
    have : 0 < φ⁻¹ ^ n * q20 (ψ / φ) n := mul_pos (by positivity) (q126 n)
    nlinarith [mul_pos this hp]
  · exact prod_pos fun i hi => by
      have e : (M : ℤ) - i = ((M - i : ℕ) : ℤ) := by simp at hi; omega
      rw [e]; exact q122 _

/-- The real tail term. -/
noncomputable def q134 (n : ℕ) (z : ℝ) (j : ℕ) : ℝ :=
  q24 φ⁻¹ (ψ / φ) n ((2 * n + 1 + j : ℕ) : ℤ) * z ^ (2 * n + 1 + j)

lemma q135 (n : ℕ) (z : ℝ) (j : ℕ) :
    |q134 n z j| ≤ 4 ^ n * φ ^ 2 * φ⁻¹ ^ (3 * n ^ 2) * |z| ^ (2 * n + 1) * |z| ^ j := by
  unfold q134
  rw [abs_mul, abs_pow, mul_assoc _ (|z| ^ (2 * n + 1)), ← pow_add]
  exact mul_le_mul_of_nonneg_right (q129 n _ (by push_cast; omega)) (by positivity)

/-- **(L)** summability and the tail bound. -/
theorem q136 (n : ℕ) (z : ℝ) (hz : |z| ≤ 1 / 2) :
    Summable (q134 n z) ∧
      |∑' j, q134 n z j| ≤ 2 * (4 ^ n * φ ^ 2 * φ⁻¹ ^ (3 * n ^ 2)) * |z| ^ (2 * n + 1) := by
  set B := 4 ^ n * φ ^ 2 * φ⁻¹ ^ (3 * n ^ 2) * |z| ^ (2 * n + 1) with hB
  have hz1 : |z| < 1 := by linarith
  have hg : HasSum (fun j => B * |z| ^ j) (B * (1 - |z|)⁻¹) :=
    (hasSum_geometric_of_lt_one (abs_nonneg z) hz1).mul_left B
  have hle : ∀ j, ‖q134 n z j‖ ≤ B * |z| ^ j := fun j => by
    rw [Real.norm_eq_abs]; exact q135 n z j
  refine ⟨Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hg.summable), ?_⟩
  have q339 := tsum_of_norm_bounded hg hle
  rw [Real.norm_eq_abs] at q339
  have hinv : (1 - |z|)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hB0 : 0 ≤ B := by positivity
  calc |∑' j, q134 n z j| ≤ B * (1 - |z|)⁻¹ := q339
    _ ≤ B * 2 := mul_le_mul_of_nonneg_left hinv hB0
    _ = 2 * (4 ^ n * φ ^ 2 * φ⁻¹ ^ (3 * n ^ 2)) * |z| ^ (2 * n + 1) := by rw [hB]; ring

/-- **(NV)** for `0 < z ≤ 1/2` the tail is nonzero. -/
theorem q137 (n : ℕ) (z : ℝ) (hz0 : 0 < z) (hz1 : z ≤ 1 / 2) :
    ∑' j, q134 n z j ≠ 0 := by
  have hs := (q136 n z (by rw [abs_of_pos hz0]; exact hz1)).1
  have hpos : 0 < ∑' j, (-1) ^ q130 n * q134 n z j := by
    refine (hs.mul_left ((-1) ^ q130 n)).tsum_pos (fun j => ?_) 0 ?_
    · unfold q134; rw [← mul_assoc]
      exact mul_nonneg (q133 n _ (by omega)).le (pow_nonneg hz0.le _)
    · unfold q134; rw [← mul_assoc]
      exact mul_pos (q133 n _ (by omega)) (pow_pos hz0 _)
  rw [tsum_mul_left] at hpos
  intro q339; rw [q339, mul_zero] at hpos; exact lt_irrefl _ hpos

/-! ## Conjugate side: weights `q23` (C1) -/

lemma q138 (i k : ℕ) : 2 * q22 (i + k) i = 2 * (i + k) * i + k * (k + 1) := by
  unfold q22
  rw [show i + k - i = k by omega]
  have q339 : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
  rw [mul_add, Nat.mul_div_cancel' q339]; ring

lemma q139 (i k : ℕ) :
    2 * q22 (i + k) i + (2 * (i + k) + 2 * i * k) + (i + k) * (2 * (k + 1) + (i + k)) + (i ^ 2 + i) =
      4 * (i + k) ^ 2 + 5 * (i + k) := by
  rw [q138]; ring

lemma q140 (k : ℕ) :
    φ⁻¹ ^ (2 * k) * φ ^ (k * (k + 1)) ≤ |q20 (φ / ψ) k| ∧ |q20 (φ / ψ) k| ≤ 2 ^ k * φ ^ (k * (k + 1)) := by
  have q339 := q105 0 k
  simp only [zero_add, mul_zero] at q339
  unfold q20; exact q339

lemma q141 (i k : ℕ) :
    |q21 (φ / ψ) (i + k) i| ≤ 2 ^ (i + k) * φ ^ (2 * (i + k) + 2 * i * k) := by
  unfold q21
  rw [show i + k - i = k by omega, abs_div, abs_mul]
  obtain ⟨hn1, hn2⟩ := q140 (i + k)
  obtain ⟨hi1, hi2⟩ := q140 i
  obtain ⟨hk1, hk2⟩ := q140 k
  have hpi : 0 < φ⁻¹ ^ (2 * i) * φ ^ (i * (i + 1)) := by positivity
  have hpk : 0 < φ⁻¹ ^ (2 * k) * φ ^ (k * (k + 1)) := by positivity
  have hden : (φ⁻¹ ^ (2 * i) * φ ^ (i * (i + 1))) * (φ⁻¹ ^ (2 * k) * φ ^ (k * (k + 1))) ≤
      |q20 (φ / ψ) i| * |q20 (φ / ψ) k| := mul_le_mul hi1 hk1 hpk.le (abs_nonneg _)
  rw [div_le_iff₀ (lt_of_lt_of_le (mul_pos hpi hpk) hden)]
  refine hn2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hden (by positivity)))
  have hinv : φ ^ (2 * i + 2 * k) * φ⁻¹ ^ (2 * i + 2 * k) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ q74.ne', one_pow]
  apply le_of_eq
  calc 2 ^ (i + k) * φ ^ ((i + k) * (i + k + 1))
      = 2 ^ (i + k) * φ ^ ((i + k) * (i + k + 1)) * (φ ^ (2 * i + 2 * k) * φ⁻¹ ^ (2 * i + 2 * k)) := by
        rw [hinv, mul_one]
    _ = 2 ^ (i + k) * φ ^ (2 * (i + k) + 2 * i * k) *
          (φ⁻¹ ^ (2 * i) * φ ^ (i * (i + 1)) * (φ⁻¹ ^ (2 * k) * φ ^ (k * (k + 1)))) := by
        rw [show (i + k) * (i + k + 1) = i * (i + 1) + k * (k + 1) + 2 * i * k by ring,
          show 2 * (i + k) + 2 * i * k = 2 * i + 2 * k + 2 * i * k by ring]
        simp only [pow_add]; ring

lemma q142 (k : ℕ) : q19 (-φ) (φ / ψ) (k : ℤ) = 1 - (-φ) * (φ / ψ) ^ k := by
  unfold q19; rw [zpow_natCast]

lemma q143 (k : ℕ) : |q19 (-φ) (φ / ψ) (k : ℤ)| ≤ 2 * φ ^ (2 * k + 1) := by
  rw [q142]
  have q339 := q94 (y := (-φ) * (φ / ψ) ^ k) (by rw [q89]; exact q102 _)
  rwa [q89] at q339

lemma q144 (k : ℕ) : φ⁻¹ ^ 2 * φ ^ (2 * k + 1) ≤ |q19 (-φ) (φ / ψ) (k : ℤ)| := by
  rw [q142]
  have q339 := q95 (y := (-φ) * (φ / ψ) ^ k) (by rw [q89]; exact q103 (by omega))
  rwa [q89] at q339

/-- For negative arguments `-j`, `j ≥ 1`: `|q19| ≥ φ⁻¹²`. -/
lemma q145 (j : ℕ) (hj : 1 ≤ j) : φ⁻¹ ^ 2 ≤ |q19 (-φ) (φ / ψ) (-(j : ℤ))| := by
  unfold q19
  apply q93
  rw [q113]
  obtain ⟨t, rfl⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
  have e : (2 * (-((t + 1 : ℕ) : ℤ)) + 1) = -((2 * t + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e, zpow_neg, zpow_natCast, ← inv_pow]
  exact q86 (by omega)

/-- **(C1)** `|b_i^σ| φ^(i²+i) ≤ 4^n φ^(4n²+5n)` (here `n = i + k`). -/
theorem q146 (i k : ℕ) :
    |q23 (-φ) (φ / ψ) (i + k) i| * φ ^ (i ^ 2 + i) ≤ 4 ^ (i + k) * φ ^ (4 * (i + k) ^ 2 + 5 * (i + k)) := by
  set n := i + k with hn
  unfold q23
  rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow, q87,
    ← pow_mul]
  have hq := q141 i k
  rw [← hn] at hq
  have hlam : |∏ l ∈ range n, q19 (-φ) (φ / ψ) (((n + 1 + l : ℕ) : ℤ) - i)| ≤
      2 ^ n * φ ^ (n * (2 * (k + 1) + n)) := by
    have := q97 n (fun l => q19 (-φ) (φ / ψ) (((n + 1 + l : ℕ) : ℤ) - i))
      (fun l => 2 * φ ^ (2 * ((k + 1) + l) + 1)) (fun l _ => by
        have e : (((n + 1 + l : ℕ) : ℤ) - i) = ((k + 1 + l : ℕ) : ℤ) := by rw [hn]; push_cast; ring
        show |q19 (-φ) (φ / ψ) (((n + 1 + l : ℕ) : ℤ) - i)| ≤ 2 * φ ^ (2 * ((k + 1) + l) + 1)
        rw [e]; exact q143 _)
    rwa [prod_mul_distrib, prod_const, card_range, q99] at this
  have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  have hexp := q139 i k
  rw [← hn] at hexp
  calc φ ^ (2 * q22 n i) * |q21 (φ / ψ) n i| *
        |∏ l ∈ range n, q19 (-φ) (φ / ψ) (((n + 1 + l : ℕ) : ℤ) - i)| * φ ^ (i ^ 2 + i)
      ≤ φ ^ (2 * q22 n i) * (2 ^ n * φ ^ (2 * n + 2 * i * k)) *
        (2 ^ n * φ ^ (n * (2 * (k + 1) + n))) * φ ^ (i ^ 2 + i) := by
        gcongr
    _ = 4 ^ n * φ ^ (2 * q22 n i + (2 * n + 2 * i * k) + n * (2 * (k + 1) + n) + (i ^ 2 + i)) := by
        rw [h4]; simp only [pow_add]; ring
    _ = 4 ^ n * φ ^ (4 * n ^ 2 + 5 * n) := by rw [hexp]

/-! ## Conjugate side: `R^σ(m)` for `0 ≤ m ≤ n` (C3) -/

lemma q147 {ι : Type*} (s : Finset ι) (f g : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ f i)
    (q339 : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi => h0 i (mem_insert_of_mem hi)
    have hs : ∀ i ∈ s, f i ≤ g i := fun i hi => q339 i (mem_insert_of_mem hi)
    exact mul_le_mul (q339 a (mem_insert_self a s)) (ih hs0 hs) (prod_nonneg hs0)
      ((h0 a (mem_insert_self a s)).trans (q339 a (mem_insert_self a s)))

lemma q148 (c : ℝ) (n : ℕ) :
    (∏ l ∈ range n, c ^ (2 * (n + 1 + l))) * c ^ n = c ^ (n * (3 * n + 2)) := by
  have q339 := q99 c (n + 1) n
  rw [prod_congr rfl (fun l _ => pow_succ c (2 * (n + 1 + l))), prod_mul_distrib, prod_const,
    card_range] at q339
  rw [q339]; congr 1; ring

lemma q149 (n M : ℕ) :
    q24 (-φ) (φ / ψ) n (M : ℤ) * ∏ i ∈ range (n + 1), q19 (-φ) (φ / ψ) ((M : ℤ) - i) =
      (-φ) ^ n * q20 (φ / ψ) n * ∏ l ∈ range n, ((φ / ψ) ^ M - (φ / ψ) ^ (n + 1 + l)) := by
  obtain ⟨h1, h2, h3, h4⟩ := q117
  have hR := q40 h1 h2 h3 h4 n (M : ℤ)
  rw [hR, zpow_natCast]

lemma q150 (n M : ℕ) (hM : M ≤ n) :
    φ⁻¹ ^ (2 * (n + 1)) * φ ^ ((M + 1) ^ 2) ≤ |∏ i ∈ range (n + 1), q19 (-φ) (φ / ψ) ((M : ℤ) - i)| := by
  rw [abs_prod, ← prod_range_mul_prod_Ico _ (show M + 1 ≤ n + 1 by omega)]
  have hA : (φ⁻¹ ^ 2) ^ (M + 1) * φ ^ ((M + 1) ^ 2) ≤ ∏ i ∈ range (M + 1), |q19 (-φ) (φ / ψ) ((M : ℤ) - i)| := by
    rw [← prod_range_reflect]
    have := q96 (M + 1) (fun j => φ⁻¹ ^ 2 * φ ^ (2 * (0 + j) + 1))
      (fun j => |q19 (-φ) (φ / ψ) ((M : ℤ) - ((M + 1 - 1 - j : ℕ) : ℤ))|) (fun _ _ => by positivity)
      (fun j hj => by
        have e : (M : ℤ) - ((M + 1 - 1 - j : ℕ) : ℤ) = ((j : ℕ) : ℤ) := by omega
        show φ⁻¹ ^ 2 * φ ^ (2 * (0 + j) + 1) ≤ |q19 (-φ) (φ / ψ) ((M : ℤ) - ((M + 1 - 1 - j : ℕ) : ℤ))|
        rw [e, zero_add]; exact q144 j)
    rwa [prod_mul_distrib, prod_const, card_range, q99, show (M + 1) * (2 * 0 + (M + 1)) = (M + 1) ^ 2 by ring] at this
  have hB : (φ⁻¹ ^ 2) ^ (n - M) ≤ ∏ i ∈ Ico (M + 1) (n + 1), |q19 (-φ) (φ / ψ) ((M : ℤ) - i)| := by
    have := q147 (Ico (M + 1) (n + 1)) (fun _ => φ⁻¹ ^ 2)
      (fun i => |q19 (-φ) (φ / ψ) ((M : ℤ) - i)|) (fun _ _ => by positivity) (fun i hi => by
        rw [mem_Ico] at hi
        have e : (M : ℤ) - i = -((i - M : ℕ) : ℤ) := by omega
        show φ⁻¹ ^ 2 ≤ |q19 (-φ) (φ / ψ) ((M : ℤ) - i)|
        rw [e]; exact q145 _ (by omega))
    rwa [prod_const, Nat.card_Ico, show n + 1 - (M + 1) = n - M by omega] at this
  calc φ⁻¹ ^ (2 * (n + 1)) * φ ^ ((M + 1) ^ 2)
      = ((φ⁻¹ ^ 2) ^ (M + 1) * φ ^ ((M + 1) ^ 2)) * (φ⁻¹ ^ 2) ^ (n - M) := by
        rw [← pow_mul, ← pow_mul, show 2 * (n + 1) = 2 * (M + 1) + 2 * (n - M) by omega, pow_add]; ring
    _ ≤ _ := mul_le_mul hA hB (by positivity) (prod_nonneg fun _ _ => abs_nonneg _)

/-- **(C3)** `|R^σ(M)| φ^((M+1)²) ≤ 4^n φ^(4n²+5n+2)` for `M ≤ n`. -/
theorem q151 (n M : ℕ) (hM : M ≤ n) :
    |q24 (-φ) (φ / ψ) n (M : ℤ)| * φ ^ ((M + 1) ^ 2) ≤ 4 ^ n * φ ^ (4 * n ^ 2 + 5 * n + 2) := by
  have hE := congrArg (fun t => |t|) (q149 n M)
  simp only [abs_mul] at hE
  have hden := q150 n M hM
  -- numerator bound
  have hwin : ∀ l < n, |(φ / ψ) ^ M - (φ / ψ) ^ (n + 1 + l)| ≤ 2 * φ ^ (2 * (n + 1 + l)) := by
    intro l hl
    have ha : |(φ / ψ) ^ M| ≤ φ ^ (2 * (n + 1 + l)) := by
      rw [q91]; exact pow_le_pow_right₀ q75.le (by omega)
    calc |(φ / ψ) ^ M - (φ / ψ) ^ (n + 1 + l)| ≤ |(φ / ψ) ^ M| + |(φ / ψ) ^ (n + 1 + l)| := abs_sub _ _
      _ ≤ 2 * φ ^ (2 * (n + 1 + l)) := by rw [q91 (n + 1 + l)]; linarith
  have hprod := q97 n (fun l => (φ / ψ) ^ M - (φ / ψ) ^ (n + 1 + l))
    (fun l => 2 * φ ^ (2 * (n + 1 + l))) hwin
  rw [prod_mul_distrib, prod_const, card_range] at hprod
  have hq := (q140 n).2
  have hnum : |(-φ) ^ n| * |q20 (φ / ψ) n| * |∏ l ∈ range n, ((φ / ψ) ^ M - (φ / ψ) ^ (n + 1 + l))| ≤
      4 ^ n * φ ^ (4 * n ^ 2 + 3 * n) := by
    rw [abs_pow, abs_neg, abs_of_pos q74]
    have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    calc φ ^ n * |q20 (φ / ψ) n| * |∏ l ∈ range n, ((φ / ψ) ^ M - (φ / ψ) ^ (n + 1 + l))|
        ≤ φ ^ n * (2 ^ n * φ ^ (n * (n + 1))) * (2 ^ n * ∏ l ∈ range n, φ ^ (2 * (n + 1 + l))) := by
          gcongr
      _ = 4 ^ n * φ ^ (n * (n + 1)) * ((∏ l ∈ range n, φ ^ (2 * (n + 1 + l))) * φ ^ n) := by rw [h4]; ring
      _ = 4 ^ n * φ ^ (4 * n ^ 2 + 3 * n) := by
          rw [q148, mul_assoc, ← pow_add]; congr 2; ring
  have hmain : |q24 (-φ) (φ / ψ) n (M : ℤ)| * (φ⁻¹ ^ (2 * (n + 1)) * φ ^ ((M + 1) ^ 2)) ≤
      4 ^ n * φ ^ (4 * n ^ 2 + 3 * n) := by
    calc |q24 (-φ) (φ / ψ) n (M : ℤ)| * (φ⁻¹ ^ (2 * (n + 1)) * φ ^ ((M + 1) ^ 2))
        ≤ |q24 (-φ) (φ / ψ) n (M : ℤ)| * |∏ i ∈ range (n + 1), q19 (-φ) (φ / ψ) ((M : ℤ) - i)| :=
          mul_le_mul_of_nonneg_left hden (abs_nonneg _)
      _ = _ := hE
      _ ≤ _ := hnum
  have hinv : φ⁻¹ ^ (2 * (n + 1)) * φ ^ (2 * (n + 1)) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ q74.ne', one_pow]
  calc |q24 (-φ) (φ / ψ) n (M : ℤ)| * φ ^ ((M + 1) ^ 2)
      = |q24 (-φ) (φ / ψ) n (M : ℤ)| * (φ⁻¹ ^ (2 * (n + 1)) * φ ^ ((M + 1) ^ 2)) * φ ^ (2 * (n + 1)) := by
        rw [show |q24 (-φ) (φ / ψ) n (M : ℤ)| * (φ⁻¹ ^ (2 * (n + 1)) * φ ^ ((M + 1) ^ 2)) * φ ^ (2 * (n + 1)) =
          |q24 (-φ) (φ / ψ) n (M : ℤ)| * φ ^ ((M + 1) ^ 2) * (φ⁻¹ ^ (2 * (n + 1)) * φ ^ (2 * (n + 1))) by ring,
          hinv, mul_one]
    _ ≤ 4 ^ n * φ ^ (4 * n ^ 2 + 3 * n) * φ ^ (2 * (n + 1)) :=
        mul_le_mul_of_nonneg_right hmain (by positivity)
    _ = 4 ^ n * φ ^ (4 * n ^ 2 + 5 * n + 2) := by rw [mul_assoc, ← pow_add]; congr 2; ring

/-! ## Conjugate side: the full conjugate form (C4, C5) -/

/-- Conjugate Padé denominator evaluated at `w`. -/
noncomputable def q152 (n : ℕ) (w : ℝ) : ℝ := ∑ i ∈ range (n + 1), q23 (-φ) (φ / ψ) n i * w ^ i

/-- Conjugate Padé numerator evaluated at `w` (definition (3.2)). -/
noncomputable def q153 (n : ℕ) (w : ℝ) : ℝ :=
  ∑ m ∈ range (n + 1), (∑ i ∈ range (m + 1), q23 (-φ) (φ / ψ) n i / q19 (-φ) (φ / ψ) ((m : ℤ) - i)) * w ^ m

/-- Corollary 3.3: `p_m = R(m) - ∑_{i>m} b_i / lam_{m-i}`. -/
lemma q154 (n m : ℕ) (hm : m ≤ n) :
    ∑ i ∈ range (m + 1), q23 (-φ) (φ / ψ) n i / q19 (-φ) (φ / ψ) ((m : ℤ) - i) =
      q24 (-φ) (φ / ψ) n (m : ℤ) - ∑ i ∈ Ico (m + 1) (n + 1), q23 (-φ) (φ / ψ) n i / q19 (-φ) (φ / ψ) ((m : ℤ) - i) := by
  unfold q24
  rw [← sum_range_add_sum_Ico _ (show m + 1 ≤ n + 1 by omega)]; ring

lemma q146' (n i : ℕ) (hi : i ≤ n) :
    |q23 (-φ) (φ / ψ) n i| * φ ^ (i ^ 2 + i) ≤ 4 ^ n * φ ^ (4 * n ^ 2 + 5 * n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = i + k := ⟨n - i, by omega⟩
  exact q146 i k

lemma q156 (n s i : ℕ) (hi : i ≤ n) (hs : n ≤ s) :
    2 * s * i + (n ^ 2 + n) ≤ 2 * s * n + (i ^ 2 + i) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = i + k := ⟨n - i, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, s = i + k + t := ⟨s - (i + k), by omega⟩
  rcases k with _ | k
  · simp
  · exact Nat.le.intro (k := (k + 1) * (k + 2 * t)) (by ring)

lemma q157 (n s m : ℕ) (hm : m ≤ n) (hs : n ≤ s) :
    2 * s * m + n ^ 2 ≤ 2 * s * n + (m + 1) ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, s = m + k + t := ⟨s - (m + k), by omega⟩
  exact Nat.le.intro (k := k ^ 2 + 2 * t * k + 2 * m + 1) (by ring)

lemma q158 {a b : ℕ} (q339 : a ≤ b) : φ ^ a ≤ φ ^ b := pow_le_pow_right₀ q75.le q339

/-- Each weight term: `|b_i| q0^i φ^(n²+n) ≤ 4^n φ^(4n²+5n) φ^(2sn) q325^n`. -/
lemma q159 (n s i : ℕ) (hi : i ≤ n) (hs : n ≤ s) (q325 : ℝ) (hCc : 1 ≤ q325) :
    |q23 (-φ) (φ / ψ) n i| * (φ ^ (2 * s) * q325) ^ i * φ ^ (n ^ 2 + n) ≤
      4 ^ n * φ ^ (4 * n ^ 2 + 5 * n) * (φ ^ (2 * s * n) * q325 ^ n) := by
  have hb := q146' n i hi
  have q329 : q325 ^ i ≤ q325 ^ n := pow_le_pow_right₀ hCc hi
  have he : φ ^ (2 * s * i) * φ ^ (n ^ 2 + n) ≤ φ ^ (2 * s * n) * φ ^ (i ^ 2 + i) := by
    rw [← pow_add, ← pow_add]; exact q158 (q156 n s i hi hs)
  have hCc0 : 0 ≤ q325 := by linarith
  calc |q23 (-φ) (φ / ψ) n i| * (φ ^ (2 * s) * q325) ^ i * φ ^ (n ^ 2 + n)
      = |q23 (-φ) (φ / ψ) n i| * (φ ^ (2 * s * i) * φ ^ (n ^ 2 + n)) * q325 ^ i := by
        rw [mul_pow, ← pow_mul]; ring
    _ ≤ |q23 (-φ) (φ / ψ) n i| * (φ ^ (2 * s * n) * φ ^ (i ^ 2 + i)) * q325 ^ n := by gcongr
    _ = (|q23 (-φ) (φ / ψ) n i| * φ ^ (i ^ 2 + i)) * (φ ^ (2 * s * n) * q325 ^ n) := by ring
    _ ≤ 4 ^ n * φ ^ (4 * n ^ 2 + 5 * n) * (φ ^ (2 * s * n) * q325 ^ n) := by gcongr

/-- **(C5)** the sharp conjugate bound (multiplied form). -/
theorem q160 (n s : ℕ) (hs : n ≤ s) (w q325 Bs Ss : ℝ) (hCc : 1 ≤ q325)
    (hw : |w| ≤ φ ^ (2 * s) * q325) :
    |q152 n w * Bs * Ss - q153 n w| * φ ^ (n ^ 2 + n) ≤
      ((n : ℝ) + 1) ^ 2 * 4 ^ n * φ ^ (4 * n ^ 2 + 6 * n + 4) * (φ ^ (2 * s * n) * q325 ^ n) * (|Bs| * |Ss| + 2) := by
  set q0 := φ ^ (2 * s) * q325 with hW
  have hW1 : 1 ≤ q0 := by
    rw [hW]; nlinarith [q102 (2 * s)]
  have hw0 : 0 ≤ |w| := abs_nonneg w
  set Φ := φ ^ (2 * s * n) * q325 ^ n with hΦ
  have hΦ0 : 0 ≤ Φ := by rw [hΦ]; have : 0 ≤ q325 := by linarith
                         positivity
  set A := 4 ^ n * φ ^ (4 * n ^ 2 + 5 * n) with hA
  have hwpow : ∀ j, |w| ^ j ≤ q0 ^ j := fun j => pow_le_pow_left₀ hw0 hw j
  -- (1) the Q part
  have hQ : |q152 n w| * φ ^ (n ^ 2 + n) ≤ ((n : ℝ) + 1) * (A * Φ) := by
    unfold q152
    calc |∑ i ∈ range (n + 1), q23 (-φ) (φ / ψ) n i * w ^ i| * φ ^ (n ^ 2 + n)
        ≤ (∑ i ∈ range (n + 1), |q23 (-φ) (φ / ψ) n i * w ^ i|) * φ ^ (n ^ 2 + n) := by
          gcongr; exact abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ range (n + 1), |q23 (-φ) (φ / ψ) n i| * |w| ^ i * φ ^ (n ^ 2 + n) := by
          rw [sum_mul]; refine sum_congr rfl fun i _ => by rw [abs_mul, abs_pow]
      _ ≤ ∑ i ∈ range (n + 1), A * Φ := by
          refine sum_le_sum fun i hi => ?_
          have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
          calc |q23 (-φ) (φ / ψ) n i| * |w| ^ i * φ ^ (n ^ 2 + n)
              ≤ |q23 (-φ) (φ / ψ) n i| * q0 ^ i * φ ^ (n ^ 2 + n) := by gcongr
            _ ≤ A * Φ := q159 n s i hi' hs q325 hCc
      _ = ((n : ℝ) + 1) * (A * Φ) := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  -- (2) the R part of P
  have hR : ∀ m ∈ range (n + 1), |q24 (-φ) (φ / ψ) n (m : ℤ) * w ^ m| * φ ^ (n ^ 2 + n) ≤
      4 ^ n * φ ^ (4 * n ^ 2 + 6 * n + 2) * Φ := by
    intro m hm
    have hm' : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have hRb := q151 n m hm'
    have he : φ ^ (2 * s * m) * φ ^ (n ^ 2) ≤ φ ^ (2 * s * n) * φ ^ ((m + 1) ^ 2) := by
      rw [← pow_add, ← pow_add]; exact q158 (q157 n s m hm' hs)
    have q329 : q325 ^ m ≤ q325 ^ n := pow_le_pow_right₀ hCc hm'
    rw [abs_mul, abs_pow]
    calc |q24 (-φ) (φ / ψ) n (m : ℤ)| * |w| ^ m * φ ^ (n ^ 2 + n)
        ≤ |q24 (-φ) (φ / ψ) n (m : ℤ)| * q0 ^ m * φ ^ (n ^ 2 + n) := by gcongr
      _ = |q24 (-φ) (φ / ψ) n (m : ℤ)| * (φ ^ (2 * s * m) * φ ^ (n ^ 2)) * q325 ^ m * φ ^ n := by
          rw [hW, mul_pow, ← pow_mul, pow_add]; ring
      _ ≤ |q24 (-φ) (φ / ψ) n (m : ℤ)| * (φ ^ (2 * s * n) * φ ^ ((m + 1) ^ 2)) * q325 ^ n * φ ^ n := by
          gcongr
      _ = (|q24 (-φ) (φ / ψ) n (m : ℤ)| * φ ^ ((m + 1) ^ 2)) * φ ^ n * Φ := by rw [hΦ]; ring
      _ ≤ (4 ^ n * φ ^ (4 * n ^ 2 + 5 * n + 2)) * φ ^ n * Φ := by gcongr
      _ = 4 ^ n * φ ^ (4 * n ^ 2 + 6 * n + 2) * Φ := by
          rw [mul_assoc (4 ^ n), ← pow_add, show 4 * n ^ 2 + 5 * n + 2 + n = 4 * n ^ 2 + 6 * n + 2 by ring]
  -- (3) the correction part of P
  have hcorr : ∀ m ∈ range (n + 1),
      |(∑ i ∈ Ico (m + 1) (n + 1), q23 (-φ) (φ / ψ) n i / q19 (-φ) (φ / ψ) ((m : ℤ) - i)) * w ^ m| *
        φ ^ (n ^ 2 + n) ≤ ((n : ℝ) + 1) * (φ ^ 2 * (A * Φ)) := by
    intro m hm
    rw [abs_mul, abs_pow]
    calc |∑ i ∈ Ico (m + 1) (n + 1), q23 (-φ) (φ / ψ) n i / q19 (-φ) (φ / ψ) ((m : ℤ) - i)| * |w| ^ m *
          φ ^ (n ^ 2 + n)
        ≤ (∑ i ∈ Ico (m + 1) (n + 1), |q23 (-φ) (φ / ψ) n i / q19 (-φ) (φ / ψ) ((m : ℤ) - i)|) * |w| ^ m *
          φ ^ (n ^ 2 + n) := by gcongr; exact abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Ico (m + 1) (n + 1), |q23 (-φ) (φ / ψ) n i / q19 (-φ) (φ / ψ) ((m : ℤ) - i)| * |w| ^ m *
          φ ^ (n ^ 2 + n) := by rw [sum_mul, sum_mul]
      _ ≤ ∑ i ∈ Ico (m + 1) (n + 1), φ ^ 2 * (A * Φ) := by
          refine sum_le_sum fun i hi => ?_
          rw [mem_Ico] at hi
          have hi' : i ≤ n := by omega
          have hlam : φ⁻¹ ^ 2 ≤ |q19 (-φ) (φ / ψ) ((m : ℤ) - i)| := by
            have e : (m : ℤ) - i = -((i - m : ℕ) : ℤ) := by omega
            rw [e]; exact q145 _ (by omega)
          have hlpos : 0 < |q19 (-φ) (φ / ψ) ((m : ℤ) - i)| := lt_of_lt_of_le (by positivity) hlam
          have hdiv : |q23 (-φ) (φ / ψ) n i / q19 (-φ) (φ / ψ) ((m : ℤ) - i)| ≤ φ ^ 2 * |q23 (-φ) (φ / ψ) n i| := by
            rw [abs_div, div_le_iff₀ hlpos]
            have hsq : φ ^ 2 * φ⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ q74.ne', one_pow]
            calc |q23 (-φ) (φ / ψ) n i| = φ ^ 2 * |q23 (-φ) (φ / ψ) n i| * φ⁻¹ ^ 2 := by
                  rw [mul_comm (φ ^ 2), mul_assoc, hsq, mul_one]
              _ ≤ φ ^ 2 * |q23 (-φ) (φ / ψ) n i| * |q19 (-φ) (φ / ψ) ((m : ℤ) - i)| := by gcongr
          have hwm : |w| ^ m ≤ q0 ^ i := (hwpow m).trans (pow_le_pow_right₀ hW1 (by omega))
          calc |q23 (-φ) (φ / ψ) n i / q19 (-φ) (φ / ψ) ((m : ℤ) - i)| * |w| ^ m * φ ^ (n ^ 2 + n)
              ≤ φ ^ 2 * |q23 (-φ) (φ / ψ) n i| * q0 ^ i * φ ^ (n ^ 2 + n) := by gcongr
            _ = φ ^ 2 * (|q23 (-φ) (φ / ψ) n i| * q0 ^ i * φ ^ (n ^ 2 + n)) := by ring
            _ ≤ φ ^ 2 * (A * Φ) :=
                mul_le_mul_of_nonneg_left (q159 n s i hi' hs q325 hCc) (by positivity)
      _ ≤ ∑ i ∈ range (n + 1), φ ^ 2 * (A * Φ) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro i hi; rw [mem_Ico] at hi; rw [mem_range]; omega
          · intro _ _ _; positivity
      _ = ((n : ℝ) + 1) * (φ ^ 2 * (A * Φ)) := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  -- assemble
  have hP : |q153 n w| * φ ^ (n ^ 2 + n) ≤
      ((n : ℝ) + 1) * (4 ^ n * φ ^ (4 * n ^ 2 + 6 * n + 2) * Φ) + ((n : ℝ) + 1) * (((n : ℝ) + 1) * (φ ^ 2 * (A * Φ))) := by
    unfold q153
    rw [sum_congr rfl (fun m hm => by rw [q154 n m (by simp at hm; omega), sub_mul])]
    rw [sum_sub_distrib]
    calc |∑ m ∈ range (n + 1), q24 (-φ) (φ / ψ) n (m : ℤ) * w ^ m -
          ∑ m ∈ range (n + 1), (∑ i ∈ Ico (m + 1) (n + 1), q23 (-φ) (φ / ψ) n i / q19 (-φ) (φ / ψ) ((m : ℤ) - i)) * w ^ m| *
          φ ^ (n ^ 2 + n)
        ≤ (∑ m ∈ range (n + 1), |q24 (-φ) (φ / ψ) n (m : ℤ) * w ^ m| +
          ∑ m ∈ range (n + 1), |(∑ i ∈ Ico (m + 1) (n + 1), q23 (-φ) (φ / ψ) n i / q19 (-φ) (φ / ψ) ((m : ℤ) - i)) * w ^ m|) *
          φ ^ (n ^ 2 + n) := by
          gcongr
          exact (abs_sub _ _).trans (add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _))
      _ = ∑ m ∈ range (n + 1), |q24 (-φ) (φ / ψ) n (m : ℤ) * w ^ m| * φ ^ (n ^ 2 + n) +
          ∑ m ∈ range (n + 1), |(∑ i ∈ Ico (m + 1) (n + 1), q23 (-φ) (φ / ψ) n i / q19 (-φ) (φ / ψ) ((m : ℤ) - i)) * w ^ m| *
          φ ^ (n ^ 2 + n) := by rw [add_mul, sum_mul, sum_mul]
      _ ≤ ∑ m ∈ range (n + 1), 4 ^ n * φ ^ (4 * n ^ 2 + 6 * n + 2) * Φ +
          ∑ m ∈ range (n + 1), ((n : ℝ) + 1) * (φ ^ 2 * (A * Φ)) :=
          add_le_add (sum_le_sum hR) (sum_le_sum hcorr)
      _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  set T := (4 : ℝ) ^ n * φ ^ (4 * n ^ 2 + 6 * n + 4) with hT
  have hAle : A ≤ T := by
    rw [hA, hT]; exact mul_le_mul_of_nonneg_left (q158 (by omega)) (by positivity)
  have hA2 : φ ^ 2 * A ≤ T := by
    rw [hA, hT, mul_left_comm, ← pow_add]
    exact mul_le_mul_of_nonneg_left (q158 (by omega)) (by positivity)
  have hR2 : (4 : ℝ) ^ n * φ ^ (4 * n ^ 2 + 6 * n + 2) ≤ T := by
    rw [hT]; exact mul_le_mul_of_nonneg_left (q158 (by omega)) (by positivity)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hB0 : 0 ≤ |Bs| * |Ss| := by positivity
  have hT0 : 0 ≤ T * Φ := mul_nonneg (by rw [hT]; positivity) hΦ0
  have aux : ∀ X : ℝ, 0 ≤ X → X ≤ T * Φ → ((n : ℝ) + 1) * X ≤ ((n : ℝ) + 1) ^ 2 * (T * Φ) := by
    intro X hX0 hX
    calc ((n : ℝ) + 1) * X ≤ ((n : ℝ) + 1) * (T * Φ) := mul_le_mul_of_nonneg_left hX (by linarith)
      _ ≤ ((n : ℝ) + 1) ^ 2 * (T * Φ) := by
          apply mul_le_mul_of_nonneg_right _ hT0; nlinarith
  have h1 : ((n : ℝ) + 1) * (A * Φ) ≤ ((n : ℝ) + 1) ^ 2 * (T * Φ) :=
    aux _ (mul_nonneg (by rw [hA]; positivity) hΦ0) (mul_le_mul_of_nonneg_right hAle hΦ0)
  have h2 : ((n : ℝ) + 1) * (4 ^ n * φ ^ (4 * n ^ 2 + 6 * n + 2) * Φ) ≤ ((n : ℝ) + 1) ^ 2 * (T * Φ) :=
    aux _ (by positivity) (mul_le_mul_of_nonneg_right hR2 hΦ0)
  have h3 : ((n : ℝ) + 1) * (((n : ℝ) + 1) * (φ ^ 2 * (A * Φ))) ≤ ((n : ℝ) + 1) ^ 2 * (T * Φ) := by
    calc ((n : ℝ) + 1) * (((n : ℝ) + 1) * (φ ^ 2 * (A * Φ))) = ((n : ℝ) + 1) ^ 2 * ((φ ^ 2 * A) * Φ) := by ring
      _ ≤ ((n : ℝ) + 1) ^ 2 * (T * Φ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA2 hΦ0) (by positivity)
  have hfin : |q152 n w * Bs * Ss - q153 n w| * φ ^ (n ^ 2 + n) ≤
      (|q152 n w| * φ ^ (n ^ 2 + n)) * (|Bs| * |Ss|) + |q153 n w| * φ ^ (n ^ 2 + n) := by
    have q339 := abs_sub (q152 n w * Bs * Ss) (q153 n w)
    rw [abs_mul, abs_mul] at q339
    have hp : 0 ≤ φ ^ (n ^ 2 + n) := by positivity
    calc |q152 n w * Bs * Ss - q153 n w| * φ ^ (n ^ 2 + n)
        ≤ (|q152 n w| * |Bs| * |Ss| + |q153 n w|) * φ ^ (n ^ 2 + n) := mul_le_mul_of_nonneg_right q339 hp
      _ = _ := by ring
  calc |q152 n w * Bs * Ss - q153 n w| * φ ^ (n ^ 2 + n)
      ≤ (|q152 n w| * φ ^ (n ^ 2 + n)) * (|Bs| * |Ss|) + |q153 n w| * φ ^ (n ^ 2 + n) := hfin
    _ ≤ (((n : ℝ) + 1) * (A * Φ)) * (|Bs| * |Ss|) +
        (((n : ℝ) + 1) * (4 ^ n * φ ^ (4 * n ^ 2 + 6 * n + 2) * Φ) +
          ((n : ℝ) + 1) * (((n : ℝ) + 1) * (φ ^ 2 * (A * Φ)))) :=
        add_le_add (mul_le_mul_of_nonneg_right hQ hB0) hP
    _ ≤ (((n : ℝ) + 1) ^ 2 * (T * Φ)) * (|Bs| * |Ss|) +
        (((n : ℝ) + 1) ^ 2 * (T * Φ) + ((n : ℝ) + 1) ^ 2 * (T * Φ)) :=
        add_le_add (mul_le_mul_of_nonneg_right h1 hB0) (add_le_add h2 h3)
    _ = ((n : ℝ) + 1) ^ 2 * 4 ^ n * φ ^ (4 * n ^ 2 + 6 * n + 4) * (φ ^ (2 * s * n) * q325 ^ n) * (|Bs| * |Ss| + 2) := by
        rw [hT, hΦ]; ring

/-! ## Denominator products (N) -/

lemma q161 (a b : ℕ) (hab : a ≤ b) :
    ∏ r ∈ Ico a b, φ ^ (2 * r + 1) = φ ^ (b ^ 2 - a ^ 2) := by
  have q339 := prod_range_mul_prod_Ico (fun r => φ ^ (2 * r + 1)) hab
  have hb := q99 φ 0 b
  have ha := q99 φ 0 a
  simp only [zero_add, mul_zero] at hb ha
  rw [ha, hb] at q339
  have hsq : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hab 2
  have e : φ ^ (b * b) = φ ^ (a * a) * φ ^ (b ^ 2 - a ^ 2) := by
    rw [← pow_add]; congr 1; rw [← sq, ← sq]; omega
  rw [e] at q339
  exact mul_left_cancel₀ (pow_ne_zero _ q74.ne') q339

/-- **(N1)** the S1 denominator `X = ∏_{q278 ≤ r ≤ n} V_{2r+1}`: `∏ (φ^(2r+1)+1) ≤ 2^(n+1) φ^((n+1)² - r0²)`. -/
theorem q162 (n q278 : ℕ) (hr0 : q278 ≤ n + 1) :
    ∏ r ∈ Ico q278 (n + 1), (φ ^ (2 * r + 1) + 1) ≤ 2 ^ (n + 1) * φ ^ ((n + 1) ^ 2 - q278 ^ 2) := by
  calc ∏ r ∈ Ico q278 (n + 1), (φ ^ (2 * r + 1) + 1) ≤ ∏ r ∈ Ico q278 (n + 1), (2 * φ ^ (2 * r + 1)) :=
        q147 _ _ _ (fun _ _ => by positivity) (fun r _ => by
          have := q102 (2 * r + 1); linarith)
    _ = 2 ^ (n + 1 - q278) * φ ^ ((n + 1) ^ 2 - q278 ^ 2) := by
        rw [prod_mul_distrib, prod_const, Nat.card_Ico, q161 _ _ hr0]
    _ ≤ 2 ^ (n + 1) * φ ^ ((n + 1) ^ 2 - q278 ^ 2) := by
        gcongr
        · norm_num
        · omega

/-- **(N2)** the partial-sum denominator `D = ∏_{k<s} W_k` with `W_k ≤ A φ^k + |B|`. -/
theorem q163 (A B : ℝ) (hA : 0 ≤ A) (s : ℕ) :
    ∏ k ∈ range s, (A * φ ^ k + |B|) ≤ (A + |B|) ^ s * φ ^ (s * (s - 1) / 2) := by
  calc ∏ k ∈ range s, (A * φ ^ k + |B|) ≤ ∏ k ∈ range s, ((A + |B|) * φ ^ k) :=
        q96 s _ _ (fun _ _ => by positivity) (fun k _ => by
          have := q102 k; nlinarith [abs_nonneg B])
    _ = (A + |B|) ^ s * φ ^ (s * (s - 1) / 2) := by
        rw [prod_mul_distrib, prod_const, card_range, prod_pow_eq_pow_sum, sum_range_id]

/-! ## Packaged forms in YF2's Section 7 shapes -/

lemma q164 : φ⁻¹ ^ 2 ≤ 1 / 2 := by
  rw [← q85, q83]
  have : (3 : ℝ) / 2 ≤ φ := by
    unfold goldenRatio
    have h5 : (2 : ℝ) ≤ √5 := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  linarith

lemma q165 (k : ℕ) : φ⁻¹ ^ k = φ ^ (-(k : ℤ)) := by
  rw [zpow_neg, zpow_natCast, inv_pow]

/-- **hL-form**: for `|z| ≤ φ^{-2s}`, `n ≤ s`, `1 ≤ s`:  `|Λ| ≤ (2φ²) 4^n φ^(-7n² - 2n)`. -/
theorem q166 (n s : ℕ) (hs : n ≤ s) (hs1 : 1 ≤ s) (z : ℝ) (hz : |z| ≤ φ⁻¹ ^ (2 * s)) :
    |∑' j, q134 n z j| ≤ (2 * φ ^ 2) * 4 ^ n * φ ^ ((-7 : ℤ) * (n : ℤ) ^ 2 + (-2) * (n : ℤ)) := by
  have hz2 : |z| ≤ 1 / 2 := hz.trans ((pow_le_pow_of_le_one q76.le q78 (by omega)).trans
    q164)
  have q339 := (q136 n z hz2).2
  have hzp : |z| ^ (2 * n + 1) ≤ φ⁻¹ ^ (4 * n ^ 2 + 2 * n) := by
    calc |z| ^ (2 * n + 1) ≤ (φ⁻¹ ^ (2 * s)) ^ (2 * n + 1) := pow_le_pow_left₀ (abs_nonneg z) hz _
      _ = φ⁻¹ ^ (2 * s * (2 * n + 1)) := by rw [← pow_mul]
      _ ≤ φ⁻¹ ^ (4 * n ^ 2 + 2 * n) := pow_le_pow_of_le_one q76.le q78 (by nlinarith)
  calc |∑' j, q134 n z j| ≤ 2 * (4 ^ n * φ ^ 2 * φ⁻¹ ^ (3 * n ^ 2)) * |z| ^ (2 * n + 1) := q339
    _ ≤ 2 * (4 ^ n * φ ^ 2 * φ⁻¹ ^ (3 * n ^ 2)) * φ⁻¹ ^ (4 * n ^ 2 + 2 * n) := by gcongr
    _ = (2 * φ ^ 2) * 4 ^ n * φ⁻¹ ^ (7 * n ^ 2 + 2 * n) := by
        rw [show 7 * n ^ 2 + 2 * n = 3 * n ^ 2 + (4 * n ^ 2 + 2 * n) by ring, pow_add]; ring
    _ = (2 * φ ^ 2) * 4 ^ n * φ ^ ((-7 : ℤ) * (n : ℤ) ^ 2 + (-2) * (n : ℤ)) := by
        rw [q165]; push_cast; ring_nf

lemma q167 (n : ℕ) : ((n : ℝ) + 1) ^ 2 ≤ 4 ^ n := by
  have q339 := q106 n
  calc ((n : ℝ) + 1) ^ 2 ≤ (2 ^ n) ^ 2 := pow_le_pow_left₀ (by positivity) q339 2
    _ = 4 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

/-- **q329-form** for the shift `s = n + t`:
`|E'| ≤ (φ⁴ (|Bs||Ss| + 2)) (16 q325)^n φ^(5n² + (5+2t)n)`. -/
theorem q168 (n t : ℕ) (w q325 Bs Ss : ℝ) (hCc : 1 ≤ q325)
    (hw : |w| ≤ φ ^ (2 * (n + t)) * q325) :
    |q152 n w * Bs * Ss - q153 n w| ≤
      (φ ^ 4 * (|Bs| * |Ss| + 2)) * (16 * q325) ^ n *
        φ ^ ((5 : ℤ) * (n : ℤ) ^ 2 + ((5 : ℤ) + 2 * t) * (n : ℤ)) := by
  have q339 := q160 n (n + t) (by omega) w q325 Bs Ss hCc hw
  have hp : 0 < φ ^ (n ^ 2 + n) := by positivity
  have hq := q167 n
  have hCc0 : 0 ≤ q325 := by linarith
  rw [← le_div_iff₀ hp] at q339
  refine q339.trans ?_
  rw [div_le_iff₀ hp]
  have e1 : φ ^ ((5 : ℤ) * (n : ℤ) ^ 2 + ((5 : ℤ) + 2 * t) * (n : ℤ)) * φ ^ (n ^ 2 + n) =
      φ ^ (4 * n ^ 2 + 6 * n + 4 + 2 * (n + t) * n) * φ⁻¹ ^ 4 := by
    rw [← zpow_natCast, ← zpow_natCast, q165, ← zpow_add₀ q74.ne',
      ← zpow_add₀ q74.ne']
    congr 1; push_cast; ring
  have e16 : (16 * q325) ^ n = 4 ^ n * 4 ^ n * q325 ^ n := by rw [mul_pow]; norm_num [← mul_pow]
  have hinv : φ ^ 4 * φ⁻¹ ^ 4 = 1 := by rw [← mul_pow, mul_inv_cancel₀ q74.ne', one_pow]
  have hB : 0 ≤ |Bs| * |Ss| + 2 := by positivity
  calc ((n : ℝ) + 1) ^ 2 * 4 ^ n * φ ^ (4 * n ^ 2 + 6 * n + 4) * (φ ^ (2 * (n + t) * n) * q325 ^ n) *
        (|Bs| * |Ss| + 2)
      ≤ 4 ^ n * 4 ^ n * φ ^ (4 * n ^ 2 + 6 * n + 4) * (φ ^ (2 * (n + t) * n) * q325 ^ n) *
        (|Bs| * |Ss| + 2) := by gcongr
    _ = φ ^ 4 * (|Bs| * |Ss| + 2) * (16 * q325) ^ n *
        (φ ^ (4 * n ^ 2 + 6 * n + 4 + 2 * (n + t) * n) * φ⁻¹ ^ 4) := by
        rw [e16, pow_add φ (4 * n ^ 2 + 6 * n + 4)]
        calc 4 ^ n * 4 ^ n * φ ^ (4 * n ^ 2 + 6 * n + 4) * (φ ^ (2 * (n + t) * n) * q325 ^ n) * (|Bs| * |Ss| + 2)
            = 4 ^ n * 4 ^ n * φ ^ (4 * n ^ 2 + 6 * n + 4) * (φ ^ (2 * (n + t) * n) * q325 ^ n) * (|Bs| * |Ss| + 2) *
              (φ ^ 4 * φ⁻¹ ^ 4) := by rw [hinv, mul_one]
          _ = _ := by ring
    _ = _ := by rw [mul_assoc _ (φ ^ ((5 : ℤ) * (n : ℤ) ^ 2 + ((5 : ℤ) + 2 * t) * (n : ℤ))), e1]

end OMA.YM1

end

section
-- from ZPhi.lean
/-!
# YF2: the ring `ℤ[φ]`, its Galois conjugation and the q173 inequality

Elements are integer pairs `x = ⟨a, b⟩ ↦ a + b φ` (real embedding `q171`) with conjugate
`a + b ψ` (`q172`), `ψ = (1 - √5)/2`.  Main facts:
* `q180`, `q181`, `..._add`, `..._neg`, `..._sub`, `..._intCast`: both embeddings are ring maps
  (multiplication `⟨a,b⟩⟨c,d⟩ = ⟨ac + bd, ad + bc + bd⟩`, from `φ² = φ + 1`).
* `q190 : q171 x * q172 x = q173 x` with `q173 ⟨a,b⟩ = a² + ab - b² ∈ ℤ`, multiplicative.
* `q197 : q171 x ≠ 0 → q173 x ≠ 0`, hence
  `q198 : q171 x ≠ 0 → 1 ≤ |q171 x| * |q172 x|`   (the q173 argument), and
  `q199 : q171 x ≠ 0 → |q172 x| ≤ C → 1 / C ≤ |q171 x|`.
* `q201 n = ⟨F(n+1) - F n, F n⟩` with `q171 (q201 n) = φ^n`, `q172 (q201 n) = ψ^n`;
  `|ψ| < 1`, `|ψ^n| ≤ 1`.
-/

namespace OMA.YF2.Golden

open Real
open scoped goldenRatio

/-- An element `a + b φ` of `ℤ[φ]`. -/
structure ZPhi where
  a : ℤ
  b : ℤ
deriving DecidableEq

theorem ZPhi.ext {x y : ZPhi} (h1 : x.a = y.a) (h2 : x.b = y.b) : x = y := by
  cases x; cases y; cases h1; cases h2; rfl

instance : Zero ZPhi := ⟨⟨0, 0⟩⟩
instance : One ZPhi := ⟨⟨1, 0⟩⟩
instance : Add ZPhi := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg ZPhi := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Sub ZPhi := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : Mul ZPhi := ⟨fun x y => ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩⟩

@[simp] lemma zero_a : (0 : ZPhi).a = 0 := rfl
@[simp] lemma zero_b : (0 : ZPhi).b = 0 := rfl
@[simp] lemma one_a : (1 : ZPhi).a = 1 := rfl
@[simp] lemma one_b : (1 : ZPhi).b = 0 := rfl
@[simp] lemma add_a (x y : ZPhi) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_b (x y : ZPhi) : (x + y).b = x.b + y.b := rfl
@[simp] lemma neg_a (x : ZPhi) : (-x).a = -x.a := rfl
@[simp] lemma neg_b (x : ZPhi) : (-x).b = -x.b := rfl
@[simp] lemma sub_a (x y : ZPhi) : (x - y).a = x.a - y.a := rfl
@[simp] lemma sub_b (x y : ZPhi) : (x - y).b = x.b - y.b := rfl
@[simp] lemma mul_a (x y : ZPhi) : (x * y).a = x.a * y.a + x.b * y.b := rfl
@[simp] lemma mul_b (x y : ZPhi) : (x * y).b = x.a * y.b + x.b * y.a + x.b * y.b := rfl

instance : CommRing ZPhi where
  add_assoc x y z := by refine ZPhi.ext ?_ ?_ <;> simp <;> ring
  zero_add x := by refine ZPhi.ext ?_ ?_ <;> simp
  add_zero x := by refine ZPhi.ext ?_ ?_ <;> simp
  add_comm x y := by refine ZPhi.ext ?_ ?_ <;> simp <;> ring
  mul_assoc x y z := by refine ZPhi.ext ?_ ?_ <;> simp <;> ring
  one_mul x := by refine ZPhi.ext ?_ ?_ <;> simp
  mul_one x := by refine ZPhi.ext ?_ ?_ <;> simp
  zero_mul x := by refine ZPhi.ext ?_ ?_ <;> simp
  mul_zero x := by refine ZPhi.ext ?_ ?_ <;> simp
  left_distrib x y z := by refine ZPhi.ext ?_ ?_ <;> simp <;> ring
  right_distrib x y z := by refine ZPhi.ext ?_ ?_ <;> simp <;> ring
  mul_comm x y := by refine ZPhi.ext ?_ ?_ <;> simp <;> ring
  neg_add_cancel x := by refine ZPhi.ext ?_ ?_ <;> simp
  sub_eq_add_neg x y := by refine ZPhi.ext ?_ ?_ <;> simp <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Rational integers inside `ℤ[φ]`. -/
def q169 (n : ℤ) : ZPhi := ⟨n, 0⟩

/-- The element `φ`. -/
def q170 : ZPhi := ⟨0, 1⟩

/-- Real embedding `a + b φ`. -/
noncomputable def q171 (x : ZPhi) : ℝ := x.a + x.b * φ

/-- Conjugate embedding `a + b ψ`. -/
noncomputable def q172 (x : ZPhi) : ℝ := x.a + x.b * ψ

/-- Norm `a² + ab - b²`. -/
def q173 (x : ZPhi) : ℤ := x.a ^ 2 + x.a * x.b - x.b ^ 2

section Embeddings

lemma q174 (x y : ZPhi) : q171 (x + y) = q171 x + q171 y := by
  simp [q171]; ring
lemma q175 (x y : ZPhi) : q172 (x + y) = q172 x + q172 y := by
  simp [q172]; ring
lemma q176 (x : ZPhi) : q171 (-x) = -q171 x := by simp [q171]; ring
lemma q177 (x : ZPhi) : q172 (-x) = -q172 x := by simp [q172]; ring
lemma q178 (x y : ZPhi) : q171 (x - y) = q171 x - q171 y := by
  simp [q171]; ring
lemma q179 (x y : ZPhi) : q172 (x - y) = q172 x - q172 y := by
  simp [q172]; ring
lemma q180 (x y : ZPhi) : q171 (x * y) = q171 x * q171 y := by
  simp only [q171, mul_a, mul_b]; push_cast
  linear_combination (-(x.b : ℝ) * y.b) * goldenRatio_sq
lemma q181 (x y : ZPhi) : q172 (x * y) = q172 x * q172 y := by
  simp only [q172, mul_a, mul_b]; push_cast
  linear_combination (-(x.b : ℝ) * y.b) * goldenConj_sq
@[simp] lemma toReal_zero : q171 0 = 0 := by simp [q171]
@[simp] lemma conjReal_zero : q172 0 = 0 := by simp [q172]
@[simp] lemma toReal_one : q171 1 = 1 := by simp [q171]
@[simp] lemma conjReal_one : q172 1 = 1 := by simp [q172]
@[simp] lemma toReal_ofInt (n : ℤ) : q171 (q169 n) = n := by simp [q171, q169]
@[simp] lemma conjReal_ofInt (n : ℤ) : q172 (q169 n) = n := by simp [q172, q169]
@[simp] lemma toReal_phi : q171 q170 = φ := by simp [q171, q170]
@[simp] lemma conjReal_phi : q172 q170 = ψ := by simp [q172, q170]

lemma q182 {ι : Type*} (s : Finset ι) (f : ι → ZPhi) :
    q171 (∑ i ∈ s, f i) = ∑ i ∈ s, q171 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, q174, ih]
lemma q183 {ι : Type*} (s : Finset ι) (f : ι → ZPhi) :
    q172 (∑ i ∈ s, f i) = ∑ i ∈ s, q172 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, q175, ih]

/-- `q171` bundled as a ring hom. -/
noncomputable def q184 : ZPhi →+* ℝ where
  toFun := q171
  map_one' := toReal_one
  map_mul' := q180
  map_zero' := toReal_zero
  map_add' := q174

/-- `q172` bundled as a ring hom. -/
noncomputable def q185 : ZPhi →+* ℝ where
  toFun := q172
  map_one' := conjReal_one
  map_mul' := q181
  map_zero' := conjReal_zero
  map_add' := q175

lemma q186 (x : ZPhi) (n : ℕ) : q171 (x ^ n) = q171 x ^ n := map_pow q184 x n
lemma q187 (x : ZPhi) (n : ℕ) : q172 (x ^ n) = q172 x ^ n :=
  map_pow q185 x n
lemma q188 (n : ℤ) : q171 (n : ZPhi) = n := map_intCast q184 n
lemma q189 (n : ℤ) : q172 (n : ZPhi) = n := map_intCast q185 n

end Embeddings

section Norm

lemma q190 (x : ZPhi) : q171 x * q172 x = (q173 x : ℝ) := by
  simp only [q171, q172, q173]; push_cast
  have h1 := goldenRatio_add_goldenConj
  have h2 := goldenRatio_mul_goldenConj
  linear_combination ((x.a : ℝ) * x.b) * h1 + ((x.b : ℝ) ^ 2) * h2

lemma q191 (x y : ZPhi) : q173 (x * y) = q173 x * q173 y := by
  have q339 : ((q173 (x * y) : ℤ) : ℝ) = ((q173 x * q173 y : ℤ) : ℝ) := by
    rw [← q190, q180, q181, Int.cast_mul, ← q190,
      ← q190]; ring
  exact_mod_cast q339

lemma q192 : q173 1 = 1 := by simp [q173]

/-- The q173 `ℤ[φ] → ℤ` as a monoid hom. -/
def q193 : ZPhi →* ℤ where
  toFun := q173
  map_one' := q192
  map_mul' := q191

lemma q194 {ι : Type*} (s : Finset ι) (f : ι → ZPhi) :
    q173 (∏ i ∈ s, f i) = ∏ i ∈ s, q173 (f i) := map_prod q193 f s

lemma q195 (x : ZPhi) : (q173 x : ℝ) = q171 x * q172 x := (q190 x).symm

lemma q196 (x : ZPhi) : |(q173 x : ℝ)| = |q171 x| * |q172 x| := by
  rw [q195, abs_mul]

/-- If `a + b φ ≠ 0` then the q173 is a nonzero integer. -/
lemma q197 {x : ZPhi} (hx : q171 x ≠ 0) : q173 x ≠ 0 := by
  intro h0
  have hprod : q171 x * q172 x = 0 := by rw [q190, h0, Int.cast_zero]
  have hc : q172 x = 0 := (mul_eq_zero.mp hprod).resolve_left hx
  by_cases hb : x.b = 0
  · apply hx
    have : (x.a : ℝ) = 0 := by simpa [q172, hb] using hc
    simp [q171, hb, this]
  · have hbR : (x.b : ℝ) ≠ 0 := by exact_mod_cast hb
    simp only [q172] at hc
    have hm : ψ * (x.b : ℝ) = -x.a := by linarith
    have hψ : ψ = ((-x.a / x.b : ℚ) : ℝ) := by
      push_cast
      rw [eq_div_iff hbR]
      exact hm
    exact goldenConj_irrational ⟨_, hψ.symm⟩

/-- The q173 inequality: a nonzero element of `ℤ[φ]` has `|x| |x'| ≥ 1`. -/
theorem q198 {x : ZPhi} (hx : q171 x ≠ 0) :
    1 ≤ |q171 x| * |q172 x| := by
  rw [← abs_mul, q190]
  have q339 : (1 : ℤ) ≤ |q173 x| := Int.one_le_abs (q197 hx)
  have q339' : ((1 : ℤ) : ℝ) ≤ ((|q173 x| : ℤ) : ℝ) := by exact_mod_cast q339
  simpa using q339'

/-- Usable form: a nonzero element with `|x'| ≤ C` has `|x| ≥ 1 / C`. -/
theorem q199 {x : ZPhi} (hx : q171 x ≠ 0) {C : ℝ} (q329 : |q172 x| ≤ C) :
    1 / C ≤ |q171 x| := by
  have h1 := q198 hx
  have hpos : 0 < |q171 x| := abs_pos.mpr hx
  have hCpos : 0 < C := by
    by_contra hC0
    have : |q172 x| ≤ 0 := q329.trans (not_lt.mp hC0)
    nlinarith [abs_nonneg (q172 x)]
  rw [div_le_iff₀ hCpos]
  nlinarith [abs_nonneg (q172 x)]

/-- Contradiction form: `0 < |x| * C < 1` with `|x'| ≤ C` is impossible. -/
theorem q200 {x : ZPhi} {C : ℝ} (q329 : |q172 x| ≤ C)
    (hlt : |q171 x| * C < 1) : q171 x = 0 := by
  by_contra hx
  have h1 := q198 hx
  have := mul_le_mul_of_nonneg_left q329 (abs_nonneg (q171 x))
  linarith

end Norm

section Powers

/-- `φ^n` as an element of `ℤ[φ]`. -/
def q201 (n : ℕ) : ZPhi := ⟨(Nat.fib (n + 1) : ℤ) - Nat.fib n, Nat.fib n⟩

/-- Any real root of `x² = x + 1` has `x^n = (F(n+1) - F n) + F n x`. -/
lemma q202 {x : ℝ} (hx : x ^ 2 = x + 1) (n : ℕ) :
    x ^ n = ((Nat.fib (n + 1) : ℝ) - Nat.fib n) + Nat.fib n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.fib_add_two]
    push_cast
    linear_combination (Nat.fib n : ℝ) * hx

lemma q203 (n : ℕ) : q171 (q201 n) = φ ^ n := by
  rw [q202 goldenRatio_sq n]; simp [q171, q201]

lemma q204 (n : ℕ) : q172 (q201 n) = ψ ^ n := by
  rw [q202 goldenConj_sq n]; simp [q172, q201]

lemma q205 : |ψ| < 1 := by
  rw [abs_of_neg goldenConj_neg]; linarith [neg_one_lt_goldenConj]

lemma q206 (n : ℕ) : |ψ ^ n| ≤ 1 := by
  rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) q205.le

end Powers

end OMA.YF2.Golden

end

section
-- from Norms.lean
/-!
# YF2: Lucas q173 identity, the window content `q224`, `λ_l`, and the closing step (YM1 Sections 0, 4, 5, 7)

Shared definitions (ns `OMA.YF2.Golden`, ring `ZPhi` from `ZPhi.lean`):
* `q209 k := 2 F(k+1) - F k` (`q210 : = φ^k + ψ^k`),  `q211 k := (-1)^((k-1)/2)`,  `q212 k := φ^k - q211 k`,
* `q224 L := ∏_{l<L} q212 (2l+1)`,  `q228 := φ - 1` (= 1/φ),  `q229 := -(1 - φ)^2` (= ψ/φ),  `q19 l := 1 - q228 * q229^l`.
Results:
* `q216 : Odd k → q173 (q212 k) = -q211 k * q209 k`,  `q219 : |q173 (q212 k)| = q209 k`,
* `q217 : φ^j ≤ q209 (j+1)`,  `q225 : |q173 (q224 L)| = ∏ q209 (2l+1)`,  `q226 : φ^(L(L-1)) ≤ |q173 (q224 L)|`,
* `q239 : φ^(2l+1) * q19 l = q212 (2l+1)`,  `q236 : = 1 - φ⁻¹ (ψ/φ)^l`,  `q237 : = 1 - (-φ) (-φ^2)^l`,
  `q223`, `q240`,
* closing step `q242` (and `q241`).
-/

namespace OMA.YF2.Golden

open Real Finset
open scoped goldenRatio

/-! ### Basic identities in `ZPhi` -/

lemma q80 : q170 ^ 2 = q170 + 1 := by refine ZPhi.ext ?_ ?_ <;> simp [q170, pow_two]

lemma q207 : q171 (1 - q170) = ψ := by
  rw [q178, toReal_one, toReal_phi, one_sub_goldenConj]

lemma q208 : q172 (1 - q170) = φ := by
  rw [q179, conjReal_one, conjReal_phi, one_sub_goldenRatio]

/-! ### Lucas numbers and `q212 k` -/

/-- Lucas numbers `L_k = 2 F_(k+1) - F_k`. -/
def q209 (k : ℕ) : ℤ := 2 * (Nat.fib (k + 1) : ℤ) - Nat.fib k

lemma q210 (k : ℕ) : (q209 k : ℝ) = φ ^ k + ψ ^ k := by
  rw [q202 goldenRatio_sq k, q202 goldenConj_sq k, q209]
  push_cast
  have q339 := goldenRatio_add_goldenConj
  linear_combination (Nat.fib k : ℝ) * q339

/-- `ε_k = (-1)^((k-1)/2)`. -/
def q211 (k : ℕ) : ℤ := (-1) ^ ((k - 1) / 2)

/-- `V_k = φ^k - ε_k`. -/
def q212 (k : ℕ) : ZPhi := q170 ^ k - (q211 k : ZPhi)

lemma q213 (k : ℕ) : q171 (q212 k) = φ ^ k - q211 k := by
  rw [q212, q178, q186, toReal_phi, q188]

lemma q214 (k : ℕ) : q172 (q212 k) = ψ ^ k - q211 k := by
  rw [q212, q179, q187, conjReal_phi, q189]

lemma q215 (k : ℕ) : (q211 k : ℝ) ^ 2 = 1 := by
  rw [q211]; push_cast; rw [← pow_mul, mul_comm, pow_mul]; simp

/-- Lucas q173 identity: for odd `k`, `N(V_k) = -ε_k L_k`. -/
theorem q216 {k : ℕ} (hk : Odd k) : q173 (q212 k) = -q211 k * q209 k := by
  have q339 : (q173 (q212 k) : ℝ) = ((-q211 k * q209 k : ℤ) : ℝ) := by
    rw [q195, q213, q214]
    push_cast
    rw [q210]
    have hpk : φ ^ k * ψ ^ k = -1 := by
      rw [← mul_pow, goldenRatio_mul_goldenConj, hk.neg_one_pow]
    have he := q215 k
    linear_combination hpk + he
  exact_mod_cast q339

lemma q217 (j : ℕ) : φ ^ j ≤ (q209 (j + 1) : ℝ) := by
  rw [q210]
  have hψabs : |ψ| = φ - 1 := by
    rw [abs_of_neg goldenConj_neg, ← one_sub_goldenRatio]; ring
  have h1 : |ψ ^ (j + 1)| ≤ φ - 1 := by
    rw [abs_pow, ← hψabs]
    exact pow_le_of_le_one (abs_nonneg _) q205.le (Nat.succ_ne_zero j)
  have h2 : 1 ≤ φ ^ j := one_le_pow₀ one_lt_goldenRatio.le
  have h3 : -(φ - 1) ≤ ψ ^ (j + 1) := by
    have := neg_abs_le (ψ ^ (j + 1)); linarith
  have h4 : φ ^ (j + 1) = φ ^ j * φ := pow_succ _ _
  have hφ1 : 0 ≤ φ - 1 := by linarith [one_lt_goldenRatio]
  nlinarith

lemma q218 (j : ℕ) : 0 < q209 (j + 1) := by
  have q339 := q217 j
  have : (0 : ℝ) < q209 (j + 1) := lt_of_lt_of_le (pow_pos goldenRatio_pos j) q339
  exact_mod_cast this

theorem q219 {k : ℕ} (hk : Odd k) : |q173 (q212 k)| = q209 k := by
  obtain ⟨j, rfl⟩ := hk
  rw [q216 ⟨j, rfl⟩, abs_mul, abs_neg]
  have he : |q211 (2 * j + 1)| = 1 := by simp [q211]
  rw [he, one_mul, abs_of_pos (q218 (2 * j))]

lemma q220 (k : ℕ) : (q209 k : ℝ) ≤ φ ^ k + 1 := by
  rw [q210]
  have q339 := q206 k
  have := le_abs_self (ψ ^ k)
  linarith

/-- Norm of a product of `q212`'s over any index set (S1's `X = ∏_{q278 ≤ r ≤ n} V_(2r+1)`, YM1's `q224`). -/
theorem q221 (s : Finset ℕ) :
    |q173 (∏ r ∈ s, q212 (2 * r + 1))| = ∏ r ∈ s, q209 (2 * r + 1) := by
  have hn : q173 (∏ r ∈ s, q212 (2 * r + 1)) = ∏ r ∈ s, q173 (q212 (2 * r + 1)) := map_prod q193 _ _
  rw [hn, Finset.abs_prod]
  exact Finset.prod_congr rfl (fun r _ => q219 ⟨r, rfl⟩)

/-- Upper bound `|N(∏_{r∈s} V_(2r+1))| ≤ ∏_{r∈s} (φ^(2r+1) + 1)`. -/
theorem q222 (s : Finset ℕ) :
    ((|q173 (∏ r ∈ s, q212 (2 * r + 1))| : ℤ) : ℝ) ≤ ∏ r ∈ s, (φ ^ (2 * r + 1) + 1) := by
  rw [q221]
  push_cast
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h1 := q220 (2 * a + 1)
    have h0 : (0 : ℝ) ≤ q209 (2 * a + 1) := by exact_mod_cast (q218 (2 * a)).le
    have hp : (0 : ℝ) ≤ ∏ r ∈ s, (q209 (2 * r + 1) : ℝ) :=
      Finset.prod_nonneg (fun r _ => by exact_mod_cast (q218 (2 * r)).le)
    exact mul_le_mul h1 ih hp (by linarith)

lemma q223 {k : ℕ} (hk : Odd k) : q171 (q212 k) ≠ 0 := by
  intro h0
  have q339 : (q173 (q212 k) : ℝ) = 0 := by rw [q195, h0, zero_mul]
  have q339' : q173 (q212 k) = 0 := by exact_mod_cast q339
  have := q219 hk
  rw [q339', abs_zero] at this
  obtain ⟨j, rfl⟩ := hk
  exact (q218 (2 * j)).ne' this.symm

/-! ### The window content `q224` -/

/-- `G_L = ∏_{l<L} V_(2l+1)`. -/
def q224 (L : ℕ) : ZPhi := ∏ l ∈ range L, q212 (2 * l + 1)

theorem q225 (L : ℕ) : |q173 (q224 L)| = ∏ l ∈ range L, q209 (2 * l + 1) := by
  have hn : q173 (q224 L) = ∏ l ∈ range L, q173 (q212 (2 * l + 1)) := map_prod q193 _ _
  rw [hn, abs_prod]
  exact prod_congr rfl (fun l _ => q219 ⟨l, rfl⟩)

theorem q226 (L : ℕ) : φ ^ (L * (L - 1)) ≤ ((|q173 (q224 L)| : ℤ) : ℝ) := by
  rw [q225]
  push_cast
  have hsum : ∑ l ∈ range L, 2 * l = L * (L - 1) := by
    rw [← mul_sum, mul_comm, sum_range_id_mul_two]
  rw [← hsum, ← prod_pow_eq_pow_sum]
  exact prod_le_prod_of_nonneg (fun l _ => (pow_pos goldenRatio_pos _).le)
    (fun l _ => q217 (2 * l))
where
  prod_le_prod_of_nonneg {s : Finset ℕ} {f g : ℕ → ℝ} (h0 : ∀ i ∈ s, 0 ≤ f i)
      (h1 : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [prod_insert ha, prod_insert ha]
      have hfa := h0 a (mem_insert_self a s)
      have hga := h1 a (mem_insert_self a s)
      have hrest := ih (fun i hi => h0 i (mem_insert_of_mem hi))
        (fun i hi => h1 i (mem_insert_of_mem hi))
      have hp : 0 ≤ ∏ i ∈ s, f i := prod_nonneg (fun i hi => h0 i (mem_insert_of_mem hi))
      exact mul_le_mul hga hrest hp (hfa.trans hga)

lemma q227 (L : ℕ) : q171 (q224 L) ≠ 0 := by
  rw [q224, show q171 (∏ l ∈ range L, q212 (2 * l + 1)) = ∏ l ∈ range L, q171 (q212 (2 * l + 1)) from
    map_prod q184 _ _]
  exact prod_ne_zero_iff.mpr (fun l _ => q223 ⟨l, rfl⟩)

/-! ### `λ_l = 1 - x q^l` -/

/-- `x = 1/φ = φ - 1`. -/
def q228 : ZPhi := q170 - 1

/-- `q = ψ/φ = -(1 - φ)^2`. -/
def q229 : ZPhi := -(1 - q170) ^ 2

/-- `λ_l = 1 - x q^l`. -/
def q19 (l : ℕ) : ZPhi := 1 - q228 * q229 ^ l

lemma q230 : q170 * q228 = 1 := by
  rw [q228, mul_sub, mul_one, ← pow_two, q80]; ring

lemma q231 : q170 ^ 2 * q229 = -1 := by
  have q339 : q170 * (1 - q170) = -1 := by rw [mul_sub, mul_one, ← pow_two, q80]; ring
  rw [q229, mul_neg, ← mul_pow, q339]; ring

lemma q232 : q171 q228 = φ⁻¹ := by
  rw [q228, q178, toReal_phi, toReal_one, inv_goldenRatio, ← one_sub_goldenRatio]; ring

lemma q233 : q171 q229 = ψ / φ := by
  rw [q229, q176, q186, q207, div_eq_mul_inv, inv_goldenRatio]; ring

lemma q234 : q172 q228 = -φ := by
  rw [q228, q179, conjReal_phi, conjReal_one, ← one_sub_goldenRatio]; ring

lemma q235 : q172 q229 = -φ ^ 2 := by
  rw [q229, q177, q187, q208]

lemma q236 (l : ℕ) : q171 (q19 l) = 1 - φ⁻¹ * (ψ / φ) ^ l := by
  rw [q19, q178, toReal_one, q180, q186, q232, q233]

lemma q237 (l : ℕ) : q172 (q19 l) = 1 - (-φ) * (-φ ^ 2) ^ l := by
  rw [q19, q179, conjReal_one, q181, q187, q234, q235]

lemma q238 (l : ℕ) : q211 (2 * l + 1) = (-1) ^ l := by
  simp [q211]

/-- `φ^(2l+1) λ_l = V_(2l+1)`. -/
theorem q239 (l : ℕ) : q170 ^ (2 * l + 1) * q19 l = q212 (2 * l + 1) := by
  rw [q19, q212, q238, mul_sub, mul_one]
  congr 1
  have q339 : q170 ^ (2 * l + 1) * (q228 * q229 ^ l) = (q170 * q228) * (q170 ^ 2 * q229) ^ l := by ring
  rw [q339, q230, q231, one_mul]
  push_cast; ring

lemma q240 (l : ℕ) : q171 (q19 l) ≠ 0 := by
  intro h0
  have q339 := congrArg q171 (q239 l)
  rw [q180, h0, mul_zero] at q339
  exact q223 ⟨l, rfl⟩ q339.symm

/-! ### Closing step -/

/-- A nonzero element of `ℤ[φ]` has `|N| ≥ 1`; equivalently `|N(x)| < 1` forces `x = 0`. -/
theorem q241 {x : ZPhi} (q339 : |q171 x| * |q172 x| < 1) : q171 x = 0 := by
  by_contra hx
  have := q198 hx
  linarith

/-- Closing step (YM1 Lemma 5.2 + Section 7).  If for every `C > 0` there is `n` with
`Λ_n := u_n S - v_n ≠ 0` (real embedding) and `C |Λ_n| |Λ'_n| < 1` (`Λ'_n := σ(u_n) S - σ(v_n)`), then `S` is irrational. -/
theorem q242 {S : ℝ} (u v : ℕ → ZPhi)
    (q339 : ∀ C : ℝ, 0 < C → ∃ n, q171 (u n) * S - q171 (v n) ≠ 0 ∧
      C * |q171 (u n) * S - q171 (v n)| * |q172 (u n) * S - q172 (v n)| < 1) :
    Irrational S := by
  rintro ⟨r, hr⟩
  have ht : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have hS : (r.den : ℝ) * S = (r.num : ℝ) := by
    rw [← hr, Rat.cast_def]; field_simp
  obtain ⟨n, hne, hlt⟩ := q339 ((r.den : ℝ) ^ 2) (by positivity)
  set Ξ : ZPhi := (r.num : ZPhi) * u n - ((r.den : ℤ) : ZPhi) * v n with hΞ
  have q318 : q171 Ξ = (r.den : ℝ) * (q171 (u n) * S - q171 (v n)) := by
    rw [hΞ, q178, q180, q180, q188, q188, ← hS]
    push_cast; ring
  have q322 : q172 Ξ = (r.den : ℝ) * (q172 (u n) * S - q172 (v n)) := by
    rw [hΞ, q179, q181, q181, q189, q189, ← hS]
    push_cast; ring
  have hΞne : q171 Ξ ≠ 0 := by
    rw [q318]; exact mul_ne_zero ht.ne' hne
  have h1 := q198 hΞne
  rw [q318, q322, abs_mul, abs_mul, abs_of_pos ht] at h1
  nlinarith [abs_nonneg (q171 (u n) * S - q171 (v n)),
    abs_nonneg (q172 (u n) * S - q172 (v n))]

end OMA.YF2.Golden

end

section
-- from Gauss.lean
/-!
# YF2: Gaussian binomial coefficients (not in mathlib 02a839bc or pinned 0df444a)

`q243 n k ∈ ℤ[X]` by the q-Pascal rule `[m+1, k+1] = [m, k] + X^(k+1) [m, k+1]`, `[m, 0] = 1`, `[0, k+1] = 0`.
Integrality is by construction (it is an element of `ℤ[X]`); the content is the product formula
* `q249 : [n, k] (X;X)_k (X;X)_(n-k) = (X;X)_n`  (k ≤ n),  `(X;X)_j = ∏_{i<j} (1 - X^(i+1))`,
so `(X;X)_n / ((X;X)_k (X;X)_(n-k))` is a polynomial with integer coefficients.
Evaluation in any commutative ring (`q251 q n k := aeval q (q243 n k)`, e.g. `q = -ψ²` in `ℤ[φ]`):
* `q257 : [n, k]_q (q;q)_k (q;q)_(n-k) = (q;q)_n`,  `q254` (q-Pascal),
* `q250 : [n, k]_1 = n.choose k`, and the size bound for real `q`:
  `q259 : |[n, k]_q| ≤ choose n k * M ^ (k * (n - k))`, `M = max 1 |q|`.
-/

namespace OMA.YF2.Gauss

open Polynomial Finset

/-- Gaussian binomial `[n, k]` as an integer polynomial. -/
noncomputable def q243 : ℕ → ℕ → ℤ[X]
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, k + 1 => q243 m k + X ^ (k + 1) * q243 m (k + 1)

/-- `(X;X)_j = ∏_{i<j} (1 - X^(i+1))`. -/
noncomputable def q244 (j : ℕ) : ℤ[X] := ∏ i ∈ range j, (1 - X ^ (i + 1))

@[simp] lemma gauss_zero_right (n : ℕ) : q243 n 0 = 1 := by cases n <;> rfl

@[simp] lemma gauss_zero_succ (k : ℕ) : q243 0 (k + 1) = 0 := rfl

lemma q245 (m k : ℕ) :
    q243 (m + 1) (k + 1) = q243 m k + X ^ (k + 1) * q243 m (k + 1) := rfl

lemma q246 : ∀ n k : ℕ, n < k → q243 n k = 0
  | 0, k + 1, _ => rfl
  | m + 1, k + 1, q339 => by
    rw [q245, q246 m k (by omega),
      q246 m (k + 1) (by omega)]
    ring

lemma q247 : ∀ n : ℕ, q243 n n = 1
  | 0 => rfl
  | m + 1 => by rw [q245, q247 m, q246 m (m + 1) (by omega)]; ring

lemma q248 (j : ℕ) : q244 (j + 1) = q244 j * (1 - X ^ (j + 1)) := by
  unfold q244; rw [prod_range_succ]

@[simp] lemma qfact_zero : q244 0 = 1 := by simp [q244]

/-- Product formula: `[n, k] (X;X)_k (X;X)_(n-k) = (X;X)_n`. -/
theorem q249 : ∀ n k : ℕ, k ≤ n → q243 n k * q244 k * q244 (n - k) = q244 n
  | n, 0, _ => by simp
  | 0, k + 1, q339 => absurd q339 (by omega)
  | m + 1, k + 1, q339 => by
    have ih1 := q249 m k (by omega)
    rw [q245, show m + 1 - (k + 1) = m - k by omega, q248 k, q248 m]
    rcases Nat.lt_or_ge k m with hkm | hkm
    · have ih2 := q249 m (k + 1) (by omega)
      have hmk : m - k = (m - (k + 1)) + 1 := by omega
      have hpow : (X : ℤ[X]) ^ (k + 1) * X ^ (m - k) = X ^ (m + 1) := by
        rw [← pow_add]; congr 1; omega
      have hq1 : q244 (m - k) = q244 (m - (k + 1)) * (1 - X ^ (m - k)) := by
        rw [hmk, q248]
      rw [hmk, q248 (m - (k + 1)), ← hmk]
      rw [hq1] at ih1
      rw [q248 k] at ih2
      linear_combination (1 - X ^ (k + 1)) * ih1 +
        (X ^ (k + 1) * (1 - X ^ (m - k))) * ih2 - q244 m * hpow
    · have hk : k = m := by omega
      subst hk
      rw [q246 k (k + 1) (by omega), Nat.sub_self]
      rw [Nat.sub_self] at ih1
      linear_combination (1 - X ^ (k + 1)) * ih1

/-- `[n, k]` at `X = 1` is the ordinary binomial coefficient. -/
theorem q250 : ∀ n k : ℕ, (q243 n k).eval 1 = (n.choose k : ℤ)
  | n, 0 => by simp
  | 0, k + 1 => by simp
  | m + 1, k + 1 => by
    rw [q245, eval_add, eval_mul, eval_pow, eval_X, one_pow, one_mul,
      q250 m k, q250 m (k + 1), Nat.choose_succ_succ]
    push_cast; ring

/-! ### Evaluation in an arbitrary commutative ring -/

section Eval

variable {R : Type*} [CommRing R]

/-- `[n, k]_q := aeval q [n, k]`. -/
noncomputable def q251 (q : R) (n k : ℕ) : R := aeval q (q243 n k)

/-- `(q;q)_j = ∏_{i<j} (1 - q^(i+1))`. -/
def q252 (q : R) (j : ℕ) : R := ∏ i ∈ range j, (1 - q ^ (i + 1))

lemma q253 (q : R) (j : ℕ) : aeval q (q244 j) = q252 q j := by
  simp [q244, q252, map_prod]

lemma q254 (q : R) (m k : ℕ) :
    q251 q (m + 1) (k + 1) = q251 q m k + q ^ (k + 1) * q251 q m (k + 1) := by
  simp [q251, q245]

@[simp] lemma qBinom_zero_right (q : R) (n : ℕ) : q251 q n 0 = 1 := by simp [q251]

lemma q255 (q : R) {n k : ℕ} (q339 : n < k) : q251 q n k = 0 := by
  simp [q251, q246 n k q339]

lemma q256 (q : R) (n : ℕ) : q251 q n n = 1 := by simp [q251, q247]

/-- Product formula in any commutative ring: `[n, k]_q (q;q)_k (q;q)_(n-k) = (q;q)_n`. -/
theorem q257 (q : R) {n k : ℕ} (q339 : k ≤ n) :
    q251 q n k * q252 q k * q252 q (n - k) = q252 q n := by
  have := congrArg (aeval q) (q249 n k q339)
  simpa [map_mul, q253, q251] using this

/-- Divisibility form: `(q;q)_k (q;q)_(n-k) ∣ (q;q)_n` in `R`. -/
theorem q258 (q : R) {n k : ℕ} (q339 : k ≤ n) : q252 q k * q252 q (n - k) ∣ q252 q n :=
  ⟨q251 q n k, by rw [← q257 q q339]; ring⟩

end Eval

/-! ### Size bound for real arguments -/

/-- `|[n, k]_q| ≤ C(n, k) · M^(k (n - k))` with `M = max 1 |q|`. -/
theorem q259 (q : ℝ) :
    ∀ n k : ℕ, |q251 q n k| ≤ (n.choose k : ℝ) * (max 1 |q|) ^ (k * (n - k))
  | n, 0 => by simp
  | 0, k + 1 => by simp [q255 q (Nat.succ_pos k)]
  | m + 1, k + 1 => by
    set M := max 1 |q| with hM
    have hM1 : 1 ≤ M := le_max_left _ _
    have hqM : |q| ≤ M := le_max_right _ _
    have h1 := q259 q m k
    have h2 := q259 q m (k + 1)
    rw [q254, Nat.choose_succ_succ, show m + 1 - (k + 1) = m - k by omega]
    have hqpow : |q ^ (k + 1)| ≤ M ^ (k + 1) := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hqM _
    have hA : (m.choose k : ℝ) * M ^ (k * (m - k)) ≤ (m.choose k : ℝ) * M ^ ((k + 1) * (m - k)) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 (Nat.mul_le_mul_right _ (by omega)))
        (Nat.cast_nonneg _)
    have hB : M ^ (k + 1) * ((m.choose (k + 1) : ℝ) * M ^ ((k + 1) * (m - (k + 1)))) ≤
        (m.choose (k + 1) : ℝ) * M ^ ((k + 1) * (m - k)) := by
      rcases Nat.lt_or_ge k m with hkm | hkm
      · have he : k + 1 + (k + 1) * (m - (k + 1)) = (k + 1) * (m - k) := by
          rw [show m - k = (m - (k + 1)) + 1 by omega]; ring
        rw [← he, pow_add]; apply le_of_eq; ring
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    calc |q251 q m k + q ^ (k + 1) * q251 q m (k + 1)|
        ≤ |q251 q m k| + |q ^ (k + 1)| * |q251 q m (k + 1)| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ (m.choose k : ℝ) * M ^ (k * (m - k)) +
            M ^ (k + 1) * ((m.choose (k + 1) : ℝ) * M ^ ((k + 1) * (m - (k + 1)))) := by
          gcongr
      _ ≤ ((m.choose k + m.choose (k + 1) : ℕ) : ℝ) * M ^ ((k + 1) * (m - k)) := by
          push_cast; linarith

end OMA.YF2.Gauss

end

section
-- from Section7.lean
/-!
# YF2: Section 7 (final limit argument), consuming YM1's Section 6 bounds as hypotheses

`q265` assembles the ledger: if for all `n` with `good n`
* `u_n S - v_n = δ_n Λ_n` and `σ(u_n) S - σ(v_n) = σ(δ_n) Λ'_n` (F1/YL, Lemma 5.1/5.2; `u, v, δ : ℕ → ZPhi`),
* `δ_n ≠ 0`, `Λ_n ≠ 0` (YM1 (NV) / YA positivity); all hypotheses only for `good n`, with `good` unbounded,
* `|Λ_n| ≤ KL CL^n φ^(aL n² + bL n)`, `|Λ'_n| ≤ KC CC^n φ^(aC n² + bC n)`,
  `|N(δ_n)| ≤ KN CN^n φ^(aN n² + bN n - f n)` (YM1 Section 6; integer exponents, `zpow`),
* `aL + aC + aN ≤ 0` (the `φ^{n²}` cancellation) and `f` superlinear (the arithmetic saving:
  `f n = M²`, `M = ⌊(n-2)/5⌋ + 1` for S1, `q263`; or `L(L-1)`, `L = ⌊(n+2)/4⌋`, `q262`),
then `S` is irrational.  Polynomial factors such as `n + 1` are absorbed into `C^n` (`n + 1 ≤ 2^n`).
-/

namespace OMA.YF2.Final

open OMA.YF2.Golden Real Filter
open scoped goldenRatio

/-- `f n / n → ∞` in the form used here. -/
def q260 (f : ℕ → ℕ) : Prop := ∀ k : ℕ, ∃ N, ∀ n ≥ N, k * n ≤ f n

/-- A superlinear exponent beats every exponential: eventually `K C^n < φ^(f n)`. -/
theorem q261 (K C : ℝ) (q329 : 0 ≤ C) {f : ℕ → ℕ} (hf : q260 f) :
    ∀ᶠ n : ℕ in atTop, K * C ^ n < φ ^ (f n) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * (C + 1)) one_lt_goldenRatio
  obtain ⟨N1, hN1⟩ := hf k
  obtain ⟨N2, hN2⟩ := pow_unbounded_of_one_lt |K| (by norm_num : (1 : ℝ) < 2)
  rw [eventually_atTop]
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := le_of_max_le_left hn
  have hn2 : N2 ≤ n := le_of_max_le_right hn
  have hC1 : 0 < C + 1 := by linarith
  have hpow : (2 * (C + 1)) ^ n ≤ φ ^ (f n) := by
    calc (2 * (C + 1)) ^ n ≤ (φ ^ k) ^ n := pow_le_pow_left₀ (by positivity) hk.le n
      _ = φ ^ (k * n) := by rw [← pow_mul]
      _ ≤ φ ^ (f n) := pow_le_pow_right₀ one_lt_goldenRatio.le (hN1 n hn1)
  have hK : |K| < 2 ^ n := lt_of_lt_of_le hN2 (pow_le_pow_right₀ (by norm_num) hn2)
  have hCn : C ^ n ≤ (C + 1) ^ n := pow_le_pow_left₀ q329 (by linarith) n
  have hpos : 0 < (C + 1) ^ n := pow_pos hC1 n
  calc K * C ^ n ≤ |K| * C ^ n := mul_le_mul_of_nonneg_right (le_abs_self K) (pow_nonneg q329 n)
    _ ≤ |K| * (C + 1) ^ n := mul_le_mul_of_nonneg_left hCn (abs_nonneg K)
    _ < 2 ^ n * (C + 1) ^ n := mul_lt_mul_of_pos_right hK hpos
    _ = (2 * (C + 1)) ^ n := (mul_pow 2 (C + 1) n).symm
    _ ≤ φ ^ (f n) := hpow

/-- YM1's window saving `L (L - 1)`, `L = ⌊(n+2)/4⌋`, is superlinear. -/
theorem q262 : q260 (fun n => ((n + 2) / 4) * ((n + 2) / 4 - 1)) := by
  intro k
  refine ⟨4 * (5 * k + 2), fun n hn => ?_⟩
  simp only
  set L := (n + 2) / 4 with hL
  have hLn : n ≤ 4 * L + 1 := by omega
  have hLk : 5 * k + 2 ≤ L := by omega
  obtain ⟨j, hj⟩ : ∃ j, L = j + 1 := ⟨L - 1, by omega⟩
  rw [hj] at hLn hLk ⊢
  simp only [Nat.add_sub_cancel]
  have hj' : 5 * k + 1 ≤ j := by omega
  nlinarith

/-- S1's saving `M²`, `M = ⌊(n-2)/5⌋ + 1`, is superlinear. -/
theorem q263 : q260 (fun n => ((n - 2) / 5 + 1) ^ 2) := by
  intro k
  refine ⟨5 * (6 * k + 1) + 2, fun n hn => ?_⟩
  simp only
  set M := (n - 2) / 5 + 1 with hM
  have hMn : n ≤ 5 * M + 1 := by omega
  have hMk : 6 * k + 1 ≤ M := by omega
  nlinarith

/-- Monotonicity: a pointwise larger exponent is superlinear too. -/
theorem q260.mono {f g : ℕ → ℕ} (hf : q260 f) (hfg : ∀ n, f n ≤ g n) :
    q260 g := fun k => by
  obtain ⟨N, q338⟩ := hf k
  exact ⟨N, fun n hn => (q338 n hn).trans (hfg n)⟩

/-- Exponent bookkeeping: with `a ≤ 0`, `φ^(a n² + b n - f n) ≤ (φ^|b|)^n / φ^(f n)`. -/
lemma q264 (a b : ℤ) (ha : a ≤ 0) (n f : ℕ) :
    φ ^ (a * (n : ℤ) ^ 2 + b * n - f) ≤ (φ ^ b.natAbs) ^ n / φ ^ f := by
  have hφ0 : φ ≠ 0 := goldenRatio_ne_zero
  have hexp : a * (n : ℤ) ^ 2 + b * n - f ≤ ((b.natAbs * n : ℕ) : ℤ) - (f : ℤ) := by
    have h1 : a * (n : ℤ) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha (sq_nonneg _)
    have h2 : b * (n : ℤ) ≤ |b| * n :=
      mul_le_mul_of_nonneg_right (le_abs_self b) (Int.natCast_nonneg n)
    push_cast; linarith
  calc φ ^ (a * (n : ℤ) ^ 2 + b * n - f) ≤ φ ^ (((b.natAbs * n : ℕ) : ℤ) - (f : ℤ)) :=
        zpow_le_zpow_right₀ one_lt_goldenRatio.le hexp
    _ = (φ ^ b.natAbs) ^ n / φ ^ f := by
        rw [zpow_sub₀ hφ0, zpow_natCast, zpow_natCast, ← pow_mul]

/-- **Section 7.**  The ledger closes: under YM1's Section 6 bounds and F1/YL's identities, `S` is irrational. -/
theorem q265 {S : ℝ} (u v δ : ℕ → ZPhi) (Λ Λ' : ℕ → ℝ) (good : ℕ → Prop)
    (hgood : ∀ N : ℕ, ∃ n ≥ N, good n)
    (q318 : ∀ n, good n → q171 (u n) * S - q171 (v n) = q171 (δ n) * Λ n)
    (q322 : ∀ n, good n → q172 (u n) * S - q172 (v n) = q172 (δ n) * Λ' n)
    (hδ : ∀ n, good n → q171 (δ n) ≠ 0) (hΛ : ∀ n, good n → Λ n ≠ 0)
    (KL CL KC CC KN CN : ℝ) (aL bL aC bC aN bN : ℤ) (f : ℕ → ℕ)
    (hCL : 0 ≤ CL) (hCC : 0 ≤ CC) (hCN : 0 ≤ CN)
    (hL : ∀ n, good n → |Λ n| ≤ KL * CL ^ n * φ ^ (aL * (n : ℤ) ^ 2 + bL * n))
    (q329 : ∀ n, good n → |Λ' n| ≤ KC * CC ^ n * φ ^ (aC * (n : ℤ) ^ 2 + bC * n))
    (q338 : ∀ n, good n → |(q173 (δ n) : ℝ)| ≤ KN * CN ^ n * φ ^ (aN * (n : ℤ) ^ 2 + bN * n - f n))
    (hquad : aL + aC + aN ≤ 0) (hf : q260 f) :
    Irrational S := by
  refine q242 u v (fun q325 hCc => ?_)
  set B : ℕ := (bL + bC + bN).natAbs
  set Cb : ℝ := CL * CC * CN * φ ^ B with hCb
  have hCb0 : 0 ≤ Cb := by positivity
  obtain ⟨N, hN0⟩ := eventually_atTop.mp (q261 (q325 * |KL * KC * KN|) Cb hCb0 hf)
  obtain ⟨n, hnN, hn⟩ := hgood N
  have hlim := hN0 n hnN
  refine ⟨n, ?_, ?_⟩
  · rw [q318 n hn]; exact mul_ne_zero (hδ n hn) (hΛ n hn)
  · rw [q318 n hn, q322 n hn, abs_mul, abs_mul]
    have hφpos : (0 : ℝ) < φ := goldenRatio_pos
    have hφ0 : φ ≠ 0 := goldenRatio_ne_zero
    have hnorm : |q171 (δ n)| * |q172 (δ n)| = |(q173 (δ n) : ℝ)| := (q196 _).symm
    have hL' := hL n hn
    have q329' := q329 n hn
    have q338' := q338 n hn
    -- product of the three bounds
    have hprod : |(q173 (δ n) : ℝ)| * |Λ n| * |Λ' n| ≤
        (KN * CN ^ n * φ ^ (aN * (n : ℤ) ^ 2 + bN * n - f n)) *
          (KL * CL ^ n * φ ^ (aL * (n : ℤ) ^ 2 + bL * n)) *
            (KC * CC ^ n * φ ^ (aC * (n : ℤ) ^ 2 + bC * n)) := by
      have e1 := mul_le_mul q338' hL' (abs_nonneg _) ((abs_nonneg _).trans q338')
      exact mul_le_mul e1 q329' (abs_nonneg _)
        (mul_nonneg ((abs_nonneg _).trans q338') ((abs_nonneg _).trans hL'))
    have hexp : φ ^ (aN * (n : ℤ) ^ 2 + bN * n - f n) * φ ^ (aL * (n : ℤ) ^ 2 + bL * n) *
        φ ^ (aC * (n : ℤ) ^ 2 + bC * n) =
        φ ^ ((aL + aC + aN) * (n : ℤ) ^ 2 + (bL + bC + bN) * n - f n) := by
      rw [← zpow_add₀ hφ0, ← zpow_add₀ hφ0]; congr 1; ring
    have hled := q264 (aL + aC + aN) (bL + bC + bN) hquad n (f n)
    have hrhs : (KN * CN ^ n * φ ^ (aN * (n : ℤ) ^ 2 + bN * n - f n)) *
          (KL * CL ^ n * φ ^ (aL * (n : ℤ) ^ 2 + bL * n)) *
            (KC * CC ^ n * φ ^ (aC * (n : ℤ) ^ 2 + bC * n)) =
        (KL * KC * KN) * (CL * CC * CN) ^ n *
          φ ^ ((aL + aC + aN) * (n : ℤ) ^ 2 + (bL + bC + bN) * n - f n) := by
      rw [← hexp, mul_pow, mul_pow]; ring
    have hX : (CL * CC * CN) ^ n *
        φ ^ ((aL + aC + aN) * (n : ℤ) ^ 2 + (bL + bC + bN) * n - f n) ≤ Cb ^ n / φ ^ (f n) := by
      rw [hCb, mul_pow (CL * CC * CN) (φ ^ B) n, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hled (pow_nonneg (by positivity) n)
    have hX0 : 0 ≤ (CL * CC * CN) ^ n *
        φ ^ ((aL + aC + aN) * (n : ℤ) ^ 2 + (bL + bC + bN) * n - f n) :=
      mul_nonneg (pow_nonneg (by positivity) n) (zpow_pos hφpos _).le
    have hfpos : 0 < φ ^ (f n) := pow_pos hφpos _
    have hfinal : (KL * KC * KN) * ((CL * CC * CN) ^ n *
        φ ^ ((aL + aC + aN) * (n : ℤ) ^ 2 + (bL + bC + bN) * n - f n)) ≤
        |KL * KC * KN| * (Cb ^ n / φ ^ (f n)) :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) hX0).trans
        (mul_le_mul_of_nonneg_left hX (abs_nonneg _))
    have hlt : q325 * (|KL * KC * KN| * (Cb ^ n / φ ^ (f n))) < 1 := by
      rw [← mul_div_assoc, ← mul_div_assoc, div_lt_one hfpos, ← mul_assoc]; exact hlim
    calc q325 * (|q171 (δ n)| * |Λ n|) * (|q172 (δ n)| * |Λ' n|)
        = q325 * (|(q173 (δ n) : ℝ)| * |Λ n| * |Λ' n|) := by rw [← hnorm]; ring
      _ ≤ q325 * (|KL * KC * KN| * (Cb ^ n / φ ^ (f n))) := by
          apply mul_le_mul_of_nonneg_left _ hCc.le
          rw [mul_assoc (KL * KC * KN)] at hrhs
          exact (hprod.trans_eq hrhs).trans hfinal
      _ < 1 := hlt

end OMA.YF2.Final

end

section
-- from GDvd.lean
/-!
# YL: the weights `b_i` in `ℤ[φ]` and the bridge to F1's generic weights

* `q267 n i := (-1)^(n-i) q229^(e_i) [n,i]_qZ ∏_{l<n} q19 (n+1+l-i)`: YM1's weight `b_i` (ym1/proof.md (3.1)) in YF2's `ZPhi`, with
  YF2's `q228 = φ - 1 = 1/φ`, `q229 = -(1-φ)^2 = ψ/φ`, `q19 l = 1 - q228 q229^l`, YF2's `q251`, F1's `q22`.
* `q271`     : `q171 (q267 n i) = Pade.q23 φ⁻¹ (ψ/φ) n i`          (F1's real side)
* `q272`   : `q172 (q267 n i) = Pade.q23 (-φ) (-φ^2) n i`     (F1's conjugate side; note `-φ^2 = φ/ψ`, `q273`)
-/

open Finset Real
open scoped goldenRatio

namespace OMA.YL.GDvd

open OMA.YF2.Golden OMA.YF2.Gauss OMA.YL

lemma q266 (k : ℕ) : q228 ^ k * q170 ^ k = 1 := by
  rw [← mul_pow, mul_comm, q230, one_pow]

/-- YM1's weight `b_i` in `ℤ[φ]`. -/
noncomputable def q267 (n i : ℕ) : ZPhi :=
  (-1) ^ (n - i) * q229 ^ OMA.Pa.Pade.q22 n i * q251 q229 n i *
    ∏ l ∈ range n, q19 (n + 1 + l - i)

/-! ### Bridge to F1's generic weights `Pade.q23 x q n i` -/

section Bridge

open OMA.Pa

/-- Image of `q252` under a ring hom to a field. -/
lemma q268 {K : Type*} [Field K] (f : ZPhi →+* K) (j : ℕ) :
    f (q252 q229 j) = Pade.q20 (f q229) j := by
  simp [q252, Pade.q20, map_prod]

/-- Image of `q267` under a ring hom `f : ℤ[φ] → K`, given that the `q`-Pochhammers do not vanish. -/
lemma q269 {K : Type*} [Field K] (f : ZPhi →+* K) (n i : ℕ) (hi : i ≤ n)
    (hpoch : ∀ j, Pade.q20 (f q229) j ≠ 0) :
    f (q267 n i) = Pade.q23 (f q228) (f q229) n i := by
  have hq : f (q251 q229 n i) = Pade.q21 (f q229) n i := by
    have q339 := congrArg f (q257 q229 hi)
    rw [map_mul, map_mul, q268, q268, q268] at q339
    unfold Pade.q21
    rw [eq_div_iff (mul_ne_zero (hpoch i) (hpoch (n - i))), ← q339]; ring
  unfold q267 Pade.q23
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_neg, map_one, hq, map_prod]
  congr 1
  refine prod_congr rfl (fun l _ => ?_)
  unfold q19 Pade.q19
  rw [map_sub, map_one, map_mul, map_pow]
  congr 2
  rw [show ((n + 1 + l : ℕ) : ℤ) - i = ((n + 1 + l - i : ℕ) : ℤ) by omega, zpow_natCast]

lemma q270 {q : ℝ} (hq : |q| ≠ 1) (j : ℕ) : Pade.q20 q j ≠ 0 := by
  unfold Pade.q20
  refine prod_ne_zero_iff.mpr fun k _ => sub_ne_zero.mpr fun q339 => ?_
  have h1 : |q| ^ (k + 1) = 1 := by rw [← abs_pow, ← q339, abs_one]
  exact hq ((pow_eq_one_iff_of_nonneg (abs_nonneg q) (by omega)).mp h1)

/-- F1's real side: `q171 (b_i) = q23 φ⁻¹ (ψ/φ) n i`. -/
theorem q271 (n i : ℕ) (hi : i ≤ n) :
    q171 (q267 n i) = Pade.q23 φ⁻¹ (ψ / φ) n i := by
  have q339 := q269 q184 n i hi (fun j => by
    change Pade.q20 (q171 q229) j ≠ 0
    rw [q233]
    refine q270 ?_ j
    rw [abs_div, abs_of_pos goldenRatio_pos]
    have h1 : |ψ| < 1 := q205
    have h2 : 1 < φ := one_lt_goldenRatio
    intro h3
    rw [div_eq_one_iff_eq goldenRatio_pos.ne'] at h3
    linarith)
  change q171 (q267 n i) = Pade.q23 (q171 q228) (q171 q229) n i at q339
  rwa [q232, q233] at q339

/-- F1's conjugate side: `q172 (b_i) = q23 (-φ) (-φ^2) n i`. -/
theorem q272 (n i : ℕ) (hi : i ≤ n) :
    q172 (q267 n i) = Pade.q23 (-φ) (-φ ^ 2) n i := by
  have q339 := q269 q185 n i hi (fun j => by
    change Pade.q20 (q172 q229) j ≠ 0
    rw [q235]
    refine q270 ?_ j
    rw [abs_neg, abs_of_pos (pow_pos goldenRatio_pos 2)]
    have h2 : 1 < φ := one_lt_goldenRatio
    nlinarith)
  change q172 (q267 n i) = Pade.q23 (q172 q228) (q172 q229) n i at q339
  rwa [q234, q235] at q339

/-- `-φ^2 = φ/ψ`, to match F1's stated conjugate parameters. -/
lemma q273 : -φ ^ 2 = φ / ψ := by
  rw [eq_div_iff goldenConj_ne_zero]
  have : φ * ψ = -1 := goldenRatio_mul_goldenConj
  linear_combination (-φ) * this

end Bridge

end OMA.YL.GDvd

end

section
-- from S1.lean
/-!
# YL: the S1 saving and the integrality Lemma 5.1 (YM1 §5 with F1's S1 graft)

* `q277` : `V_k ∣ V_{5k}` for odd `k` (`x - e ∣ x^5 - e^5`, `e^5 = e`, `ε_{5k} = ε_k`).
* `q279 n := ∏_{q278 ≤ r ≤ n} V_{2r+1}`, `q278 = (n-2)/5 + 1`;  `q281` : `V_{2r+1} ∣ q279 n` for every `r ≤ n` (chain `r ↦ 5r+2`).
* Integrality (Lemma 5.1): explicit `q289 q290 δZ : ℤ[φ]` and, for every ring hom `f : ℤ[φ] →+* ℝ` (with nonvanishing hypotheses),
  `f q289 = f δZ * (Q(ρ_f) Aφ_f)`, `f q290 = f δZ * (Q(ρ_f) Aφ_f H + P(ρ_f))`  (`map_uZ`, `map_vZ`, `q294`).
* `q306` / `q307` : the specialisations in exactly the shape of F1's `q68` (real side) and YM1's (C5)
  (conjugate side, with `-φ^2` for `φ/ψ`, see `GDvd.q273`):
    q171 q289 * (H + Sn) - q171 q290 = q171 δZ * (q44 q7 q8 n ρ * ((q5 a b * φ^n) * Sn) - q45 q7 q8 n ρ),   ρ = q9 a b n.
-/

open Finset Real
open scoped goldenRatio

namespace OMA.YL.S1

open OMA.YF2.Golden OMA.YF2.Gauss OMA.YL.GDvd OMA.Pa OMA.Pa.Pade

/-! ### `V_k ∣ V_{5k}` and the chain lemma -/

lemma q274 {k : ℕ} (hk : Odd k) : q211 (5 * k) = q211 k := by
  obtain ⟨m, rfl⟩ := hk
  unfold q211
  rw [show (5 * (2 * m + 1) - 1) / 2 = (2 * m + 1 - 1) / 2 + 2 * (2 * m + 1) by omega, pow_add, pow_mul]
  simp

lemma q275 (k : ℕ) : q211 k ^ 5 = q211 k := by
  unfold q211
  rcases neg_one_pow_eq_or ℤ ((k - 1) / 2) with q339 | q339 <;> rw [q339] <;> norm_num

lemma q276 (k : ℕ) : ((q211 k : ZPhi)) ^ 5 = (q211 k : ZPhi) := by
  have := congrArg (fun z : ℤ => (z : ZPhi)) (q275 k)
  push_cast at this
  exact this

theorem q277 {k : ℕ} (hk : Odd k) : q212 k ∣ q212 (5 * k) := by
  unfold q212
  rw [q274 hk, mul_comm 5 k, pow_mul]
  have q339 := sub_dvd_pow_sub_pow (q170 ^ k) ((q211 k : ℤ) : ZPhi) 5
  rwa [q276 k] at q339

/-- `q278 = ⌊(n-2)/5⌋ + 1`. -/
def q278 (n : ℕ) : ℕ := (n - 2) / 5 + 1

/-- S1's common multiple `X = ∏_{q278 ≤ r ≤ n} V_{2r+1}`. -/
def q279 (n : ℕ) : ZPhi := ∏ r ∈ Ico (q278 n) (n + 1), q212 (2 * r + 1)

lemma q280 : IsUnit (q212 1) := by
  have : q212 1 = q228 := by unfold q212 q211 q228; simp
  rw [this]
  exact ⟨⟨q228, q170, by rw [mul_comm]; exact q230, q230⟩, rfl⟩

/-- **Chain lemma**: `V_{2r+1} ∣ X` for every `r ≤ n`. -/
theorem q281 (n : ℕ) : ∀ r, r ≤ n → q212 (2 * r + 1) ∣ q279 n := by
  intro r
  induction q339 : n - r using Nat.strong_induction_on generalizing r with
  | _ d ih =>
    intro hr
    by_cases h0 : r = 0
    · subst h0; exact q280.dvd
    by_cases hr0 : q278 n ≤ r
    · exact dvd_prod_of_mem _ (mem_Ico.mpr ⟨hr0, by omega⟩)
    · unfold q278 at hr0
      have h5 : 5 * r + 2 ≤ n := by omega
      have := ih (n - (5 * r + 2)) (by omega) (5 * r + 2) rfl h5
      refine dvd_trans ?_ this
      rw [show 2 * (5 * r + 2) + 1 = 5 * (2 * r + 1) by ring]
      exact q277 (odd_two_mul_add_one r)

/-- The quotient `X / V_{2j+1}` (for `j ≤ n`; junk `0` otherwise). -/
noncomputable def q282 (n j : ℕ) : ZPhi :=
  if q339 : j ≤ n then Classical.choose (q281 n j q339) else 0

lemma q283 {n j : ℕ} (q339 : j ≤ n) : q279 n = q212 (2 * j + 1) * q282 n j := by
  unfold q282; rw [dif_pos q339]; exact Classical.choose_spec (q281 n j q339)

/-! ### The elements of Lemma 5.1 -/

section Forms

variable (a b n : ℕ)

/-- `α = √5 A = b - a ψ = (b - a) + a φ`. -/
def αZ : ZPhi := (b : ZPhi) - (a : ZPhi) + (a : ZPhi) * q170
/-- `σ α = b - a φ = (b - a) + a ψ`. -/
def αcZ : ZPhi := (b : ZPhi) - (a : ZPhi) + (a : ZPhi) * (1 - q170)
/-- `√5 = 2φ - 1`. -/
def q284 : ZPhi := 2 * q170 - 1
/-- `D = ∏_{k<n} W_k`. -/
def q285 : ZPhi := ∏ k ∈ range n, (q0 a b k : ZPhi)
/-- `D H = ∑_{k<n} ∏_{j ≠ k} W_j`. -/
def q286 : ZPhi := ∑ k ∈ range n, ∏ j ∈ (range n).erase k, (q0 a b j : ZPhi)
/-- `X p_m` in `ℤ[φ]`. -/
noncomputable def q287 (m : ℕ) : ZPhi :=
  ∑ i ∈ range (m + 1), q267 n i * q170 ^ (2 * (m - i) + 1) * q282 n (m - i)

/-- `δ a / D` with `δ = √5 α^n X D` and `a = Q(ρ) A φ^n`. -/
noncomputable def q288 : ZPhi :=
  αZ a b * q170 ^ n * q279 n *
    ∑ i ∈ range (n + 1), q267 n i * αcZ a b ^ i * αZ a b ^ (n - i) * q229 ^ (n * i)

noncomputable def q289 : ZPhi := q288 a b n * q285 a b n
noncomputable def q290 : ZPhi :=
  q288 a b n * q286 a b n +
    q284 * q285 a b n * ∑ m ∈ range (n + 1), q287 n m * αcZ a b ^ m * αZ a b ^ (n - m) * q229 ^ (n * m)
noncomputable def δZ : ZPhi := q284 * αZ a b ^ n * q279 n * q285 a b n

lemma q291 (f : ZPhi →+* ℝ) (j : ℕ) : f (OMA.YF2.Golden.q19 j) = Pade.q19 (f q228) (f q229) (j : ℤ) := by
  rw [OMA.YF2.Golden.q19, Pade.q19, map_sub, map_one, map_mul, map_pow, zpow_natCast]

/-- `f (X p_m) = f X * p_m` (needs `f (q19 j) ≠ 0`). -/
lemma q292 (f : ZPhi →+* ℝ) (hlam : ∀ j, f (q19 j) ≠ 0) (hpoch : ∀ j, Pade.q20 (f q229) j ≠ 0)
    {m : ℕ} (hm : m ≤ n) : f (q287 n m) = f (q279 n) * q42 (f q228) (f q229) n m := by
  unfold q287 q42
  rw [map_sum, mul_sum]
  refine sum_congr rfl (fun i hi => ?_)
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hX := congrArg f (q283 (show m - i ≤ n by omega))
  have hV := congrArg f (q239 (m - i))
  rw [map_mul, map_pow] at hV
  rw [map_mul] at hX
  rw [map_mul, map_mul, map_pow, q269 f n i (by omega) hpoch, hX, ← hV,
    show ((m : ℤ) - i) = ((m - i : ℕ) : ℤ) by omega, ← q291]
  field_simp [hlam (m - i)]
  try ring

variable {a b n} in
/-- `α^n ρ^i = σα^i α^(n-i) q^(n i)` for `i ≤ n`. -/
lemma q293 (A Ac q : ℝ) (hA : A ≠ 0) {i : ℕ} (hi : i ≤ n) :
    A ^ n * (Ac * q ^ n / A) ^ i = Ac ^ i * A ^ (n - i) * q ^ (n * i) := by
  rw [div_pow, mul_pow, ← pow_mul,
    show A ^ n = A ^ (n - i) * A ^ i by rw [← pow_add]; congr 1; omega]
  field_simp

/-- The generic statement: for any ring hom `f` to `ℝ`, `f q289 = f δZ * Q(ρ) Aφ` and
`f q290 = f δZ * (Q(ρ) Aφ H + P(ρ))`. -/
theorem q294 (f : ZPhi →+* ℝ) (hα : f (αZ a b) ≠ 0) (hs5 : f q284 ≠ 0)
    (hlam : ∀ j, f (q19 j) ≠ 0) (hpoch : ∀ j, Pade.q20 (f q229) j ≠ 0)
    (hW : ∀ k, (q0 a b k : ℝ) ≠ 0) :
    f (q289 a b n) = f (δZ a b n) *
        (q44 (f q228) (f q229) n (f (αcZ a b) * f q229 ^ n / f (αZ a b)) *
          (f (αZ a b) * f q170 ^ n / f q284)) ∧
      f (q290 a b n) = f (δZ a b n) *
        (q44 (f q228) (f q229) n (f (αcZ a b) * f q229 ^ n / f (αZ a b)) *
            (f (αZ a b) * f q170 ^ n / f q284) * ∑ k ∈ range n, (1 : ℝ) / (q0 a b k : ℝ) +
          q45 (f q228) (f q229) n (f (αcZ a b) * f q229 ^ n / f (αZ a b))) := by
  set ρ := f (αcZ a b) * f q229 ^ n / f (αZ a b) with hρ
  set H := ∑ k ∈ range n, (1 : ℝ) / (q0 a b k : ℝ) with hH
  have hD : f (q285 a b n) = ∏ k ∈ range n, (q0 a b k : ℝ) := by simp [q285, map_prod]
  have hHD : f (q286 a b n) = f (q285 a b n) * H := by
    rw [hD, hH, mul_sum]
    simp only [q286, map_sum, map_prod, map_natCast]
    refine sum_congr rfl (fun k hk => ?_)
    rw [← prod_erase_mul _ _ hk]
    field_simp [hW k]
  have hQsum : f (αZ a b) ^ n * q44 (f q228) (f q229) n ρ =
      ∑ i ∈ range (n + 1), f (q267 n i) * f (αcZ a b) ^ i * f (αZ a b) ^ (n - i) * f q229 ^ (n * i) := by
    unfold q44; rw [mul_sum]
    refine sum_congr rfl (fun i hi => ?_)
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [q269 f n i hi' hpoch, mul_left_comm, hρ, q293 _ _ _ hα hi']
    ring
  have hPsum : f (αZ a b) ^ n * q45 (f q228) (f q229) n ρ * f (q279 n) =
      ∑ m ∈ range (n + 1), f (q287 n m) * f (αcZ a b) ^ m * f (αZ a b) ^ (n - m) * f q229 ^ (n * m) := by
    unfold q45; rw [mul_sum, sum_mul]
    refine sum_congr rfl (fun m hm => ?_)
    have hm' : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
    rw [q292 n f hlam hpoch hm', hρ]
    have := q293 (n := n) (f (αZ a b)) (f (αcZ a b)) (f q229) hα hm'
    calc f (αZ a b) ^ n * (q42 (f q228) (f q229) n m * (f (αcZ a b) * f q229 ^ n / f (αZ a b)) ^ m) * f (q279 n)
        = f (q279 n) * q42 (f q228) (f q229) n m *
            (f (αZ a b) ^ n * (f (αcZ a b) * f q229 ^ n / f (αZ a b)) ^ m) := by ring
      _ = _ := by rw [this]; ring
  have hu : f (q289 a b n) = f (δZ a b n) * (q44 (f q228) (f q229) n ρ * (f (αZ a b) * f q170 ^ n / f q284)) := by
    have e1 : f (q289 a b n) = f (αZ a b) * f q170 ^ n * f (q279 n) *
        (f (αZ a b) ^ n * q44 (f q228) (f q229) n ρ) * f (q285 a b n) := by
      rw [hQsum]; simp [q289, q288, map_mul, map_pow, map_sum]
    rw [e1]
    simp only [δZ, map_mul, map_pow]
    field_simp
    try ring
  refine ⟨hu, ?_⟩
  have e2 : f (q290 a b n) = f (q288 a b n) * f (q286 a b n) +
      f q284 * f (q285 a b n) * (f (αZ a b) ^ n * q45 (f q228) (f q229) n ρ * f (q279 n)) := by
    rw [hPsum]; simp [q290, map_mul, map_add, map_sum, map_pow]
  have hu0 : f (q288 a b n) * f (q285 a b n) = f (q289 a b n) := by simp [q289, map_mul]
  rw [e2, hHD, ← mul_assoc, hu0, hu]
  simp only [δZ, map_mul, map_pow]
  ring

/-- The form identity for any `Sn` (later `Sn = ∑' m, 1/q0 (n+m)`, so `H + Sn = S`). -/
theorem q295 (f : ZPhi →+* ℝ) (hα : f (αZ a b) ≠ 0) (hs5 : f q284 ≠ 0)
    (hlam : ∀ j, f (q19 j) ≠ 0) (hpoch : ∀ j, Pade.q20 (f q229) j ≠ 0)
    (hW : ∀ k, (q0 a b k : ℝ) ≠ 0) (Sn : ℝ) :
    f (q289 a b n) * (∑ k ∈ range n, (1 : ℝ) / (q0 a b k : ℝ) + Sn) - f (q290 a b n) =
      f (δZ a b n) * (q44 (f q228) (f q229) n (f (αcZ a b) * f q229 ^ n / f (αZ a b)) *
          ((f (αZ a b) * f q170 ^ n / f q284) * Sn) -
        q45 (f q228) (f q229) n (f (αcZ a b) * f q229 ^ n / f (αZ a b))) := by
  obtain ⟨hu, hv⟩ := q294 a b n f hα hs5 hlam hpoch hW
  rw [hu, hv]; ring

/-! ### Specialisations -/

lemma q296 (k : ℕ) : q171 (k : ZPhi) = k := map_natCast q184 k
lemma q297 (k : ℕ) : q172 (k : ZPhi) = k := map_natCast q185 k
lemma q298 : q171 (2 : ZPhi) = 2 := map_ofNat q184 2
lemma q299 : q172 (2 : ZPhi) = 2 := map_ofNat q185 2

lemma toReal_αZ : q171 (αZ a b) = (b : ℝ) - a * ψ := by
  have q339 := goldenRatio_add_goldenConj
  rw [αZ, q174, q178, q180, q296, q296, toReal_phi]
  linear_combination (a : ℝ) * q339

lemma toReal_αcZ : q171 (αcZ a b) = (b : ℝ) - a * φ := by
  rw [αcZ, q174, q178, q180, q178, toReal_one, q296, q296, toReal_phi]
  ring

lemma conjReal_αZ : q172 (αZ a b) = (b : ℝ) - a * φ := by
  have q339 := goldenRatio_add_goldenConj
  rw [αZ, q175, q179, q181, q297, q297, conjReal_phi]
  linear_combination (a : ℝ) * q339

lemma conjReal_αcZ : q172 (αcZ a b) = (b : ℝ) - a * ψ := by
  have q339 := goldenRatio_add_goldenConj
  rw [αcZ, q175, q179, q181, q179, conjReal_one, q297, q297,
    conjReal_phi]
  linear_combination (-(a : ℝ)) * q339

lemma q302 : q171 q284 = √5 := by
  rw [q284, q178, q180, q298, toReal_phi, toReal_one, goldenRatio]; ring

lemma q303 : q172 q284 = -√5 := by
  rw [q284, q179, q181, q299, conjReal_phi, conjReal_one, goldenConj]; ring

lemma q270' {q : ℝ} (hq : |q| ≠ 1) (j : ℕ) : Pade.q20 q j ≠ 0 :=
  q270 hq j

lemma q305 (j : ℕ) : q172 (q19 j) ≠ 0 := by
  rw [q237]
  intro q339
  have h1 : |(-φ) * (-φ ^ 2) ^ j| = φ ^ (2 * j + 1) := by
    rw [abs_mul, abs_pow, abs_neg, abs_neg, abs_of_pos goldenRatio_pos,
      abs_of_pos (pow_pos goldenRatio_pos 2), ← pow_mul]; ring
  have h2 : (-φ) * (-φ ^ 2) ^ j = 1 := by linarith
  rw [h2, abs_one] at h1
  have : 1 < φ ^ (2 * j + 1) := one_lt_pow₀ one_lt_goldenRatio (by omega)
  linarith

/-- **Real side**, in the shape of F1's `q68`. -/
theorem q306 (ha : 1 ≤ a) (hb : 1 ≤ b) (Sn : ℝ) :
    q171 (q289 a b n) * (∑ k ∈ range n, (1 : ℝ) / (q0 a b k : ℝ) + Sn) - q171 (q290 a b n) =
      q171 (δZ a b n) * (q44 q7 q8 n (q9 a b n) * ((q5 a b * φ ^ n) * Sn) - q45 q7 q8 n (q9 a b n)) := by
  have hψ : ψ < 0 := goldenConj_neg
  have hαpos : 0 < (b : ℝ) - a * ψ := by
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    nlinarith
  have q339 := q295 a b n q184
    (by change q171 (αZ a b) ≠ 0; rw [toReal_αZ]; exact hαpos.ne')
    (by change q171 q284 ≠ 0; rw [q302]; positivity)
    (fun j => q240 j)
    (fun j => by
      change Pade.q20 (q171 q229) j ≠ 0
      rw [q233]
      refine q270 ?_ j
      rw [abs_div, abs_of_pos goldenRatio_pos]
      have h1 : |ψ| < 1 := q205
      have h2 : 1 < φ := one_lt_goldenRatio
      intro h3
      rw [div_eq_one_iff_eq goldenRatio_pos.ne'] at h3
      linarith)
    (fun k => by exact_mod_cast (q4 ha hb k).ne') Sn
  change q171 (q289 a b n) * _ - q171 (q290 a b n) =
    q171 (δZ a b n) * (q44 (q171 q228) (q171 q229) n (q171 (αcZ a b) * q171 q229 ^ n / q171 (αZ a b)) *
      ((q171 (αZ a b) * q171 q170 ^ n / q171 q284) * Sn) -
      q45 (q171 q228) (q171 q229) n (q171 (αcZ a b) * q171 q229 ^ n / q171 (αZ a b))) at q339
  have hρ : q171 (αcZ a b) * q171 q229 ^ n / q171 (αZ a b) = q9 a b n := by
    rw [toReal_αcZ, q233, toReal_αZ, q9, q6, q5, div_pow]
    field_simp
    try ring
  have hA : q171 (αZ a b) * q171 q170 ^ n / q171 q284 = q5 a b * φ ^ n := by
    rw [toReal_αZ, toReal_phi, q302, q5]; ring
  rw [hρ, hA, q232, q233] at q339
  simpa [q7, q8] using q339

/-- **Conjugate side** (YM1 (C5) shape): `w = σρ`, `Bs = σ(A φ^n) = q6 ψ^n`, base `(-φ, -φ^2)`. -/
theorem q307 (ha : 1 ≤ a) (hb : 1 ≤ b) (Sn : ℝ) :
    q172 (q289 a b n) * (∑ k ∈ range n, (1 : ℝ) / (q0 a b k : ℝ) + Sn) - q172 (q290 a b n) =
      q172 (δZ a b n) *
        (q44 (-φ) (-φ ^ 2) n (((b : ℝ) - a * ψ) * (-φ ^ 2) ^ n / ((b : ℝ) - a * φ)) * ((q6 a b * ψ ^ n) * Sn) -
          q45 (-φ) (-φ ^ 2) n (((b : ℝ) - a * ψ) * (-φ ^ 2) ^ n / ((b : ℝ) - a * φ))) := by
  have hne : (b : ℝ) - a * φ ≠ 0 := by
    intro q339
    have hirr := goldenRatio_irrational.natCast_mul (show a ≠ 0 by omega)
    exact hirr.ne_nat b (by linarith)
  have q339 := q295 a b n q185
    (by change q172 (αZ a b) ≠ 0; rw [conjReal_αZ]; exact hne)
    (by change q172 q284 ≠ 0; rw [q303]; simp)
    (fun j => q305 j)
    (fun j => by
      change Pade.q20 (q172 q229) j ≠ 0
      rw [q235]
      refine q270 ?_ j
      rw [abs_neg, abs_of_pos (pow_pos goldenRatio_pos 2)]
      have h2 : 1 < φ := one_lt_goldenRatio
      nlinarith)
    (fun k => by exact_mod_cast (q4 ha hb k).ne') Sn
  change q172 (q289 a b n) * _ - q172 (q290 a b n) =
    q172 (δZ a b n) * (q44 (q172 q228) (q172 q229) n
        (q172 (αcZ a b) * q172 q229 ^ n / q172 (αZ a b)) *
      ((q172 (αZ a b) * q172 q170 ^ n / q172 q284) * Sn) -
      q45 (q172 q228) (q172 q229) n (q172 (αcZ a b) * q172 q229 ^ n / q172 (αZ a b))) at q339
  have hA : q172 (αZ a b) * q172 q170 ^ n / q172 q284 = q6 a b * ψ ^ n := by
    rw [conjReal_αZ, conjReal_phi, q303, q6]; field_simp; ring
  rw [hA, q234, q235, conjReal_αcZ, conjReal_αZ] at q339
  exact q339

end Forms

end OMA.YL.S1

end

section
-- from Final.lean
/-
Wythoff campaign / F1 / Final.lean : assembly.  `q341`: for seeds 1 ≤ a ≤ b, ∑ 1/q0 a b k is
irrational (YF2's q265 fed with YL's forms q289, q290, δZ, F1's linear form and YM1's bounds).
-/

open Finset Real Filter
open scoped goldenRatio

namespace OMA.Final

open OMA.Pa OMA.Pa.Pade OMA.YF2.Golden OMA.YL.S1 OMA.YM1

section Seeds

variable {a b : ℕ}

lemma q10' : (0 : ℝ) < √5 := by positivity

lemma q309 (ha : 1 ≤ a) : q6 a b ≠ 0 := by
  unfold q6
  intro q339
  have h1 : (a : ℝ) * φ - b = 0 := by
    rcases div_eq_zero_iff.mp q339 with q339 | q339
    · exact q339
    · exact absurd q339 q10'.ne'
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have : φ = ((b / a : ℚ) : ℝ) := by push_cast; rw [eq_div_iff ha']; linarith
  exact goldenRatio_irrational ⟨_, this.symm⟩

/-- `|aφ - b| ≤ b - aψ` (YM1 Lemma 2.1, `|B| ≤ A`) when `a ≤ b`. -/
lemma q310 (hab : a ≤ b) : |(a : ℝ) * φ - b| ≤ (b : ℝ) - a * ψ := by
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hs : φ + ψ = 1 := goldenRatio_add_goldenConj
  rw [abs_le]
  constructor
  · nlinarith [goldenConj_neg, goldenRatio_pos]
  · nlinarith [goldenConj_neg, goldenRatio_pos]

lemma q311 (hab : a ≤ b) : |q6 a b| ≤ q5 a b := by
  unfold q6 q5
  rw [abs_div, abs_of_pos q10']
  exact div_le_div_of_nonneg_right (q310 hab) q10'.le

lemma q312 (ha : 1 ≤ a) (hab : a ≤ b) (n : ℕ) : |q9 a b n| ≤ φ⁻¹ ^ (2 * n) := by
  unfold q9
  have hA := q12 a b ha
  rw [abs_div, abs_neg, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hA, abs_of_pos goldenRatio_pos,
    q84, div_le_iff₀ (by positivity)]
  have h1 := q311 hab
  have e : φ⁻¹ ^ (2 * n) * (q5 a b * φ ^ n) = q5 a b * φ⁻¹ ^ n := by
    rw [pow_mul, sq, mul_pow, ← mul_assoc, mul_comm _ (q5 a b), mul_assoc, mul_assoc, ← mul_pow,
      inv_mul_cancel₀ goldenRatio_ne_zero, one_pow, mul_one]
  rw [e]
  exact mul_le_mul_of_nonneg_right h1 (pow_nonneg q76.le n)

lemma q313 (n : ℕ) : q9 a b (n + 1) = q9 a b n * (ψ / φ) := by
  unfold q9
  have hφ := goldenRatio_ne_zero
  rw [pow_succ, pow_succ]
  by_cases hA : q5 a b = 0
  · simp [hA]
  · field_simp

lemma q314 (ha : 1 ≤ a) (n : ℕ) : q9 a b n ≠ 0 := by
  unfold q9
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (q309 ha) (pow_ne_zero _ goldenConj_ne_zero)))
    (mul_ne_zero (q12 a b ha).ne' (pow_ne_zero _ goldenRatio_ne_zero))

/-- For every `N` there is `n ≥ N` with `ρ_n > 0`. -/
lemma q315 (ha : 1 ≤ a) (N : ℕ) : ∃ n ≥ N, 0 < q9 a b n := by
  rcases lt_or_gt_of_ne (q314 (b := b) ha N) with q339 | q339
  · refine ⟨N + 1, by omega, ?_⟩
    rw [q313]
    have : ψ / φ < 0 := div_neg_of_neg_of_pos goldenConj_neg goldenRatio_pos
    nlinarith
  · exact ⟨N, le_refl N, q339⟩

end Seeds

section Forms

variable (a b : ℕ)

/-- The real linear form `Λ_n = Q(ρ)(A_n S_n) - P(ρ)`. -/
noncomputable def q316 (n : ℕ) : ℝ :=
  q44 q7 q8 n (q9 a b n) * ((q5 a b * φ ^ n) * ∑' m : ℕ, (1 : ℝ) / (q0 a b (n + m) : ℝ)) -
    q45 q7 q8 n (q9 a b n)

lemma q317 (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) :
    ∑' k : ℕ, (1 : ℝ) / (q0 a b k : ℝ) =
      ∑ k ∈ range n, (1 : ℝ) / (q0 a b k : ℝ) + ∑' m : ℕ, (1 : ℝ) / (q0 a b (n + m) : ℝ) := by
  rw [← (q72 a b ha hb).sum_add_tsum_nat_add n]
  congr 1
  refine tsum_congr fun m => ?_
  rw [add_comm m n]

lemma q318 (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) :
    q171 (q289 a b n) * (∑' k : ℕ, (1 : ℝ) / (q0 a b k : ℝ)) - q171 (q290 a b n) =
      q171 (δZ a b n) * q316 a b n := by
  rw [q317 a b ha hb n, q306 a b n ha hb]
  rfl

lemma q319 (ha : 1 ≤ a) (n : ℕ) (hρ : |q9 a b n| < 1) :
    q316 a b n = ∑' j, q134 n (q9 a b n) j := by
  have q339 := q68 a b ha n hρ
  unfold q316
  rw [← q339.tsum_eq]
  rfl

end Forms

section Conj

variable (a b : ℕ)

/-- The conjugate point `w = σ ρ`. -/
noncomputable def q320 (n : ℕ) : ℝ := ((b : ℝ) - a * ψ) * (-φ ^ 2) ^ n / ((b : ℝ) - a * φ)

/-- The conjugate linear form `Λ'_n`. -/
noncomputable def q321 (n : ℕ) : ℝ :=
  q44 (-φ) (-φ ^ 2) n (q320 a b n) * ((q6 a b * ψ ^ n) * ∑' m : ℕ, (1 : ℝ) / (q0 a b (n + m) : ℝ)) -
    q45 (-φ) (-φ ^ 2) n (q320 a b n)

lemma q322 (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) :
    q172 (q289 a b n) * (∑' k : ℕ, (1 : ℝ) / (q0 a b k : ℝ)) - q172 (q290 a b n) =
      q172 (δZ a b n) * q321 a b n := by
  rw [q317 a b ha hb n, q307 a b n ha hb]
  rfl

lemma q323 (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) :
    0 ≤ ∑' m : ℕ, (1 : ℝ) / (q0 a b (n + m) : ℝ) :=
  tsum_nonneg fun m => by have := q4 ha hb (n + m); positivity

lemma q324 (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) :
    ∑' m : ℕ, (1 : ℝ) / (q0 a b (n + m) : ℝ) ≤ ∑' k : ℕ, (1 : ℝ) / (q0 a b k : ℝ) := by
  rw [q317 a b ha hb n]
  have : 0 ≤ ∑ k ∈ range n, (1 : ℝ) / (q0 a b k : ℝ) :=
    Finset.sum_nonneg fun k _ => by have := q4 ha hb k; positivity
  linarith

/-- The constant `q325 = (b - aψ)/|b - aφ| ≥ 1`. -/
noncomputable def q325 : ℝ := ((b : ℝ) - a * ψ) / |(b : ℝ) - a * φ|

lemma q326 (ha : 1 ≤ a) (hab : a ≤ b) : 1 ≤ q325 a b := by
  unfold q325
  have hne : (b : ℝ) - a * φ ≠ 0 := by
    intro q339; apply q309 (b := b) ha; unfold q6; rw [show (a : ℝ) * φ - b = -((b : ℝ) - a * φ) by ring, q339]
    simp
  have hpos : 0 < |(b : ℝ) - a * φ| := abs_pos.mpr hne
  rw [le_div_iff₀ hpos, one_mul, abs_sub_comm]
  exact q310 hab

lemma q327 (ha : 1 ≤ a) (n : ℕ) : |q320 a b n| = φ ^ (2 * n) * q325 a b := by
  unfold q320 q325
  have hbpos : 0 < (b : ℝ) - a * ψ := by
    have : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have h2 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    nlinarith [goldenConj_neg]
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_of_pos hbpos, abs_of_pos (by positivity : (0 : ℝ) < φ ^ 2),
    ← pow_mul]
  ring

lemma q328 (n : ℕ) :
    q321 a b n = q152 n (q320 a b n) * (q6 a b * ψ ^ n) * (∑' m : ℕ, (1 : ℝ) / (q0 a b (n + m) : ℝ)) -
      q153 n (q320 a b n) := by
  unfold q321 q152 q153 q44 q45 q42
  rw [OMA.YL.GDvd.q273]
  ring

lemma q329 (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≤ b) (n : ℕ) :
    |q321 a b n| ≤ (φ ^ 4 * (|q6 a b| * (∑' k : ℕ, (1 : ℝ) / (q0 a b k : ℝ)) + 2)) * (16 * q325 a b) ^ n *
      φ ^ ((5 : ℤ) * (n : ℤ) ^ 2 + 5 * (n : ℤ)) := by
  rw [q328]
  have hw : |q320 a b n| ≤ φ ^ (2 * (n + 0)) * q325 a b := by rw [q327 a b ha, add_zero]
  have q339 := q168 n 0 (q320 a b n) (q325 a b) (q6 a b * ψ ^ n)
    (∑' m : ℕ, (1 : ℝ) / (q0 a b (n + m) : ℝ)) (q326 a b ha hab) hw
  refine q339.trans ?_
  simp only [CharP.cast_eq_zero, mul_zero, add_zero]
  have hS := q323 a b ha hb n
  have hS' := q324 a b ha hb n
  have hBs : |q6 a b * ψ ^ n| ≤ |q6 a b| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (q206 n)
  have hK : φ ^ 4 * (|q6 a b * ψ ^ n| * |∑' m : ℕ, (1 : ℝ) / (q0 a b (n + m) : ℝ)| + 2) ≤
      φ ^ 4 * (|q6 a b| * (∑' k : ℕ, (1 : ℝ) / (q0 a b k : ℝ)) + 2) := by
    rw [abs_of_nonneg hS]
    gcongr
  have hpos : 0 ≤ (16 * q325 a b) ^ n * φ ^ ((5 : ℤ) * (n : ℤ) ^ 2 + 5 * (n : ℤ)) := by
    have := q326 a b ha hab
    positivity
  calc φ ^ 4 * (|q6 a b * ψ ^ n| * |∑' m : ℕ, (1 : ℝ) / (q0 a b (n + m) : ℝ)| + 2) * (16 * q325 a b) ^ n *
        φ ^ ((5 : ℤ) * (n : ℤ) ^ 2 + 5 * (n : ℤ))
      = (φ ^ 4 * (|q6 a b * ψ ^ n| * |∑' m : ℕ, (1 : ℝ) / (q0 a b (n + m) : ℝ)| + 2)) *
        ((16 * q325 a b) ^ n * φ ^ ((5 : ℤ) * (n : ℤ) ^ 2 + 5 * (n : ℤ))) := by ring
    _ ≤ (φ ^ 4 * (|q6 a b| * (∑' k : ℕ, (1 : ℝ) / (q0 a b k : ℝ)) + 2)) *
        ((16 * q325 a b) ^ n * φ ^ ((5 : ℤ) * (n : ℤ) ^ 2 + 5 * (n : ℤ))) :=
          mul_le_mul_of_nonneg_right hK hpos
    _ = _ := by ring

end Conj

section Norm

variable (a b : ℕ)

/-- `D = ∏_{k<n} W_k` (real). -/
noncomputable def q330 (n : ℕ) : ℝ := ∏ k ∈ range n, (q0 a b k : ℝ)

lemma q331 (n : ℕ) : q171 (q285 a b n) = q330 a b n := by
  unfold q285 q330
  rw [show q171 (∏ k ∈ range n, (q0 a b k : ZPhi)) = q184 (∏ k ∈ range n, (q0 a b k : ZPhi)) from rfl,
    map_prod]
  exact Finset.prod_congr rfl fun k _ => map_natCast q184 _

lemma q332 (n : ℕ) : q172 (q285 a b n) = q330 a b n := by
  unfold q285 q330
  rw [show q172 (∏ k ∈ range n, (q0 a b k : ZPhi)) =
      q185 (∏ k ∈ range n, (q0 a b k : ZPhi)) from rfl, map_prod]
  exact Finset.prod_congr rfl fun k _ => map_natCast q185 _

lemma q333 (n : ℕ) : 0 ≤ q330 a b n := Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _

lemma q334 (k : ℕ) : (q0 a b k : ℝ) ≤ q5 a b * φ ^ k + |q6 a b| := by
  rw [q11]
  have : q6 a b * ψ ^ k ≤ |q6 a b| := by
    calc q6 a b * ψ ^ k ≤ |q6 a b * ψ ^ k| := le_abs_self _
      _ = |q6 a b| * |ψ ^ k| := abs_mul _ _
      _ ≤ |q6 a b| := mul_le_of_le_one_right (abs_nonneg _) (q206 k)
  linarith

lemma q335 (ha : 1 ≤ a) (n : ℕ) :
    q330 a b n ≤ (q5 a b + |q6 a b|) ^ n * φ ^ (n * (n - 1) / 2) := by
  refine le_trans ?_ (q163 (q5 a b) (q6 a b) (q12 a b ha).le n)
  exact q96 n _ _ (fun i _ => Nat.cast_nonneg _) (fun i _ => q334 a b i)

lemma q336 (n : ℕ) : |q171 (q279 n)| * |q172 (q279 n)| ≤ 2 ^ (n + 1) * φ ^ ((n + 1) ^ 2 - q278 n ^ 2) := by
  rw [← q196]
  have h1 : ((|q173 (q279 n)| : ℤ) : ℝ) ≤ ∏ r ∈ Ico (q278 n) (n + 1), (φ ^ (2 * r + 1) + 1) :=
    q222 _
  have h2 := q162 n (q278 n) (by unfold q278; omega)
  rw [Int.cast_abs] at h1
  exact h1.trans h2

/-- The multiplier `M = |N(α)|`. -/
noncomputable def q337 : ℝ := |((b : ℝ) - a * ψ) * ((b : ℝ) - a * φ)|

lemma q338 (ha : 1 ≤ a) (n : ℕ) :
    |(q173 (δZ a b n) : ℝ)| ≤ (10 * φ) * (2 * q337 a b * (q5 a b + |q6 a b|) ^ 2) ^ n *
      φ ^ ((2 : ℤ) * (n : ℤ) ^ 2 + 1 * n - ((q278 n ^ 2 : ℕ) : ℤ)) := by
  rw [q196]
  unfold δZ
  simp only [q180, q181, q186, q187, q302, q303, toReal_αZ,
    conjReal_αZ, q331, q332]
  have hX := q336 n
  have hD := q335 a b ha n
  have hD0 := q333 a b n
  set D := q330 a b n
  set X1 := q171 (q279 n)
  set X2 := q172 (q279 n)
  have hM : |(b : ℝ) - a * ψ| ^ n * |(b : ℝ) - a * φ| ^ n = q337 a b ^ n := by
    unfold q337; rw [← mul_pow, abs_mul]
  have key : |√5 * ((b : ℝ) - a * ψ) ^ n * X1 * D| * |-√5 * ((b : ℝ) - a * φ) ^ n * X2 * D| =
      5 * q337 a b ^ n * (|X1| * |X2|) * D ^ 2 := by
    rw [← hM]
    simp only [abs_mul, abs_pow, abs_neg, abs_of_nonneg hD0, abs_of_pos q10']
    have h5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
    linear_combination (|(b : ℝ) - a * ψ| ^ n * |X1| * D * (|(b : ℝ) - a * φ| ^ n * |X2| * D)) * h5
  rw [key]
  -- exponent bookkeeping
  have hD2 : D ^ 2 ≤ ((q5 a b + |q6 a b|) ^ n * φ ^ (n * (n - 1) / 2)) ^ 2 :=
    pow_le_pow_left₀ hD0 hD 2
  have hr0 : q278 n ≤ n + 1 := by unfold q278; omega
  have hexp : φ ^ ((n + 1) ^ 2 - q278 n ^ 2) * (φ ^ (n * (n - 1) / 2)) ^ 2 =
      φ * φ ^ ((2 : ℤ) * (n : ℤ) ^ 2 + 1 * n - ((q278 n ^ 2 : ℕ) : ℤ)) := by
    rw [← pow_mul, ← pow_add, ← zpow_natCast, ← zpow_one_add₀ goldenRatio_ne_zero]
    congr 1
    have h2 : n * (n - 1) / 2 * 2 = n * (n - 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))
    have h3 : q278 n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left hr0 2
    rw [Nat.cast_add, Nat.cast_sub h3, h2]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; push_cast; ring
    · rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  have hMpos : 0 ≤ q337 a b := abs_nonneg _
  have hXpos : 0 ≤ |X1| * |X2| := by positivity
  calc 5 * q337 a b ^ n * (|X1| * |X2|) * D ^ 2
      ≤ 5 * q337 a b ^ n * (2 ^ (n + 1) * φ ^ ((n + 1) ^ 2 - q278 n ^ 2)) *
          ((q5 a b + |q6 a b|) ^ n * φ ^ (n * (n - 1) / 2)) ^ 2 := by
        gcongr
    _ = 5 * 2 * (2 ^ n * q337 a b ^ n * ((q5 a b + |q6 a b|) ^ n) ^ 2) *
          (φ ^ ((n + 1) ^ 2 - q278 n ^ 2) * (φ ^ (n * (n - 1) / 2)) ^ 2) := by ring
    _ = (10 * φ) * (2 * q337 a b * (q5 a b + |q6 a b|) ^ 2) ^ n *
          φ ^ ((2 : ℤ) * (n : ℤ) ^ 2 + 1 * n - ((q278 n ^ 2 : ℕ) : ℤ)) := by
        rw [hexp]; generalize q5 a b + |q6 a b| = E; ring

lemma hδ (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) : q171 (δZ a b n) ≠ 0 := by
  unfold δZ
  simp only [q180, q186, q302, toReal_αZ, q331]
  have h1 : (0 : ℝ) < (b : ℝ) - a * ψ := by
    have : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have h2 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    nlinarith [goldenConj_neg]
  have h2 : q171 (q279 n) ≠ 0 := by
    unfold q279
    rw [show q171 (∏ r ∈ Ico (q278 n) (n + 1), q212 (2 * r + 1)) =
        q184 (∏ r ∈ Ico (q278 n) (n + 1), q212 (2 * r + 1)) from rfl, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun r _ => q223 ⟨r, rfl⟩
  have h3 : q330 a b n ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => by have := q4 ha hb k; positivity
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero q10'.ne' (pow_ne_zero _ h1.ne')) h2) h3

end Norm

section Close

lemma q340 (ha : 1 ≤ a) (hab : a ≤ b) (n : ℕ) (hn : 1 ≤ n) : |q9 a b n| ≤ 1 / 2 := by
  refine (q312 ha hab n).trans ?_
  exact (pow_le_pow_of_le_one q76.le q78 (by omega)).trans q164

/-- **General claim.**  For seeds `1 ≤ a ≤ b`, `∑ 1/W_k(a,b)` is irrational. -/
theorem q341 (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    Irrational (∑' k : ℕ, (1 : ℝ) / (q0 a b k : ℝ)) := by
  have hb : 1 ≤ b := ha.trans hab
  refine OMA.YF2.Final.q265 (q289 a b) (q290 a b) (δZ a b) (q316 a b) (q321 a b)
    (fun n => 1 ≤ n ∧ 0 < q9 a b n) ?_ (fun n _ => q318 a b ha hb n) (fun n _ => q322 a b ha hb n)
    (fun n _ => hδ a b ha hb n) ?_
    (2 * φ ^ 2) 4 (φ ^ 4 * (|q6 a b| * (∑' k : ℕ, (1 : ℝ) / (q0 a b k : ℝ)) + 2)) (16 * q325 a b)
    (10 * φ) (2 * q337 a b * (q5 a b + |q6 a b|) ^ 2) (-7) (-2) 5 5 2 1 (fun n => q278 n ^ 2)
    (by norm_num) (by have := q326 a b ha hab; positivity)
    (by unfold q337; positivity) ?_ (fun n _ => q329 a b ha hb hab n) (fun n _ => q338 a b ha n)
    (by norm_num) ?_
  · intro N
    obtain ⟨n, hn, hρ⟩ := q315 (b := b) ha (N + 1)
    exact ⟨n, by omega, by omega, hρ⟩
  · rintro n ⟨hn, hρ⟩
    have h2 := q340 ha hab n hn
    rw [q319 a b ha n (by linarith)]
    exact q137 n _ hρ ((le_abs_self _).trans h2)
  · rintro n ⟨hn, -⟩
    have h2 := q340 ha hab n hn
    rw [q319 a b ha n (by linarith)]
    exact q166 n n le_rfl hn _ (q312 ha hab n)
  · exact OMA.YF2.Final.q263

/-- **GeneralClaim.**  Every Fibonacci-type `q212 : ℕ → ℕ` with `1 ≤ q212 0 ≤ q212 1` has irrational `∑ 1 / q212 k`. -/
theorem q342 (q212 : ℕ → ℕ) (hV : ∀ k, q212 (k + 2) = q212 k + q212 (k + 1)) (h0 : 1 ≤ q212 0)
    (h01 : q212 0 ≤ q212 1) : Irrational (∑' k : ℕ, (1 : ℝ) / (q212 k : ℝ)) := by
  have hW : q212 = q0 (q212 0) (q212 1) := by
    funext k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      match k, ih with
      | 0, _ => rfl
      | 1, _ => rfl
      | k + 2, ih => rw [hV, q0, ← ih k (by omega), ← ih (k + 1) (by omega)]
  rw [hW]
  exact q341 _ _ h0 h01

/-- Floors used by the real-floor statements. -/
lemma q343 {m : ℕ} (hm : 1 ≤ m) : 1 ≤ ⌊(m : ℝ) * Real.goldenRatio⌋₊ := by
  apply Nat.le_floor
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 := Real.one_lt_goldenRatio
  push_cast
  nlinarith

lemma q344 (m : ℕ) :
    ⌊(m : ℝ) * Real.goldenRatio⌋₊ ≤ ⌊(m : ℝ) * Real.goldenRatio ^ 2⌋₊ := by
  apply Nat.floor_le_floor
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
  rw [Real.goldenRatio_sq]
  linarith

end Close

end OMA.Final

end

section
-- from W43.lean
namespace OMA.Wrap43

open OMA.S_oeis_a228043

theorem q345 : ∀ n : ℕ, 1 ≤ n → Irrational (∑' k : ℕ, (1 : ℝ) / (wythoff n k : ℝ)) := fun n hn =>
  OMA.Final.q342 (wythoff n) (fun _ => rfl)
    (OMA.Final.q343 (OMA.Final.q343 hn)) (OMA.Final.q344 _)

end OMA.Wrap43

theorem OMA.solution : type_of% @OMA.S_oeis_a228043.main := OMA.Wrap43.q345

end
