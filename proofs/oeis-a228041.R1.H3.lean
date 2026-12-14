import OMAReductions.R_oeis_a228041_R1
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.NumberTheory.Real.Irrational

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a228041.lean (author @deetilya)
-- The declarations below are copied verbatim from that merged proof (all of it except its final OMA.solution; its own header below credits the proof's origin), followed by this step's proof.

/-
SPDX-License-Identifier: Apache-2.0
Formal statement by max-otc (upstream commit 46acef05d6304481cdc04726f61f60687d4cbc6d).
Proof from @zachmilam (PR #160386, commit 0b33a89346332a2cf76e6531851e4f2bc3b1b18c).
Source: https://github.com/lefttosolve2/open-math-agents/blob/0b33a89346332a2cf76e6531851e4f2bc3b1b18c/proofs/oeis-a228041.lean
Changes: added source attribution and removed unused hypotheses, tactics, and a binder name.
-/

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
Wythoff campaign / F1 / OMAW/Basic.lean : generic seeds W a b (no dependence on the statement module).
-/


namespace OMA.P_oeis_a228040


/-! ### Generic seeds (Morrison reframing): `W a b` with `W 0 = a`, `W 1 = b` -/

/-- The Fibonacci-type sequence with seeds `a, b`. -/
def W (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => b
  | (k + 2) => W a b k + W a b (k + 1)

/-- `W a b (k+1) = a F_k + b F_(k+1)`. -/
theorem W_succ_eq (a b k : ℕ) : W a b (k + 1) = a * Nat.fib k + b * Nat.fib (k + 1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [W]
    | 1, _ => simp [W]
    | k + 2, ih =>
      rw [W, ih k (by omega), ih (k + 1) (by omega)]
      simp only [Nat.fib_add_two]
      ring

/-- Shift: the tail of a Fibonacci-type sequence is Fibonacci-type with the next seeds. -/
theorem W_shift (a b k j : ℕ) : W a b (k + j) = W (W a b k) (W a b (k + 1)) j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j, ih with
    | 0, _ => rfl
    | 1, _ => rfl
    | j + 2, ih =>
      rw [show k + (j + 2) = (k + j) + 2 by ring, W, W, ih j (by omega), ← ih (j + 1) (by omega)]
      rfl

theorem W_ge_fib {a b : ℕ} (hb : 1 ≤ b) (k : ℕ) : Nat.fib (k + 1) ≤ W a b (k + 1) := by
  rw [W_succ_eq]; nlinarith [Nat.zero_le (a * Nat.fib k)]

theorem W_pos {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (k : ℕ) : 0 < W a b k := by
  rcases k with _ | k
  · exact ha
  · exact lt_of_lt_of_le (Nat.fib_pos.mpr (Nat.succ_pos k)) (W_ge_fib hb k)

end OMA.P_oeis_a228040

end

section
-- from Dual.lean
/-
Wythoff campaign / F1 / Dual.lean : the dual series (YA Theorem D = YM2 L1-L2).

For a positive Fibonacci-type sequence `W a b` (seeds `a, b ≥ 1`), with Binet form
`W_k = A φ^k + B ψ^k`, `A = (b - aψ)/√5 > 0`, `B = (aφ - b)/√5`, shift `s`, `A_s = A φ^s`,
`ρ_s = -(B ψ^s)/(A φ^s)`, `t = φ⁻¹`, `p = ψ/φ = -φ⁻²`:
  if `|ρ_s| < 1` then `A_s ∑_{m ≥ 0} 1/W_{s+m} = ∑_{j ≥ 0} ρ_s^j / (1 - t p^j)`.
-/

namespace OMA.P_oeis_a228040

open Real
open scoped goldenRatio

section Dual

variable (a b : ℕ)

/-- Binet coefficients. -/
noncomputable def Acoef : ℝ := ((b : ℝ) - a * ψ) / √5
noncomputable def Bcoef : ℝ := ((a : ℝ) * φ - b) / √5

/-- `t = 1/φ` and `p = ψ/φ`. -/
noncomputable def tt : ℝ := φ⁻¹
noncomputable def pp : ℝ := ψ / φ

/-- `ρ_s = -(B ψ^s)/(A φ^s)`. -/
noncomputable def rho (s : ℕ) : ℝ := -(Bcoef a b * ψ ^ s) / (Acoef a b * φ ^ s)

lemma sqrt5_pos : (0 : ℝ) < √5 := by positivity

lemma W_binet0 (k : ℕ) : (W a b k : ℝ) = Acoef a b * φ ^ k + Bcoef a b * ψ ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ =>
      simp only [W, pow_zero, mul_one, Acoef, Bcoef]
      rw [← add_div, eq_div_iff sqrt5_pos.ne', ← goldenRatio_sub_goldenConj]; ring
    | 1, _ =>
      simp only [W, pow_one, Acoef, Bcoef]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff sqrt5_pos.ne',
        ← goldenRatio_sub_goldenConj]; ring
    | k + 2, ih =>
      rw [W, Nat.cast_add, ih k (by omega), ih (k + 1) (by omega)]
      have h1 : φ ^ (k + 2) = φ ^ k + φ ^ (k + 1) := by
        rw [pow_add, goldenRatio_sq]; ring
      have h2 : ψ ^ (k + 2) = ψ ^ k + ψ ^ (k + 1) := by
        rw [pow_add, goldenConj_sq]; ring
      rw [h1, h2]; ring

lemma Acoef_pos (ha : 1 ≤ a) : 0 < Acoef a b := by
  unfold Acoef
  have : (0 : ℝ) < (b : ℝ) - a * ψ := by
    have h1 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have h2 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    nlinarith [goldenConj_neg]
  positivity

lemma tt_pos : 0 < tt := inv_pos.mpr goldenRatio_pos

lemma tt_lt_one : tt < 1 := inv_lt_one_of_one_lt₀ one_lt_goldenRatio

lemma abs_pp_lt_one : |pp| < 1 := by
  unfold pp
  rw [abs_div, abs_of_pos goldenRatio_pos, div_lt_one goldenRatio_pos]
  rw [abs_of_neg goldenConj_neg]
  linarith [neg_one_lt_goldenConj, one_lt_goldenRatio]

lemma abs_tt_pp_pow_lt_one (j : ℕ) : |tt * pp ^ j| < 1 := by
  rw [abs_mul, abs_of_pos tt_pos, abs_pow]
  have : |pp| ^ j ≤ 1 := pow_le_one₀ (abs_nonneg _) abs_pp_lt_one.le
  nlinarith [tt_lt_one, tt_pos, abs_nonneg pp, pow_nonneg (abs_nonneg pp) j]

/-- `W_{s+m} = A_s φ^m (1 - ρ_s p^m)`. -/
lemma W_shift_eq (ha : 1 ≤ a) (s m : ℕ) :
    (W a b (s + m) : ℝ) = (Acoef a b * φ ^ s) * φ ^ m * (1 - rho a b s * pp ^ m) := by
  rw [W_binet0, pow_add, pow_add]
  have hAs : Acoef a b * φ ^ s ≠ 0 := mul_ne_zero (Acoef_pos a b ha).ne' (pow_ne_zero _ goldenRatio_ne_zero)
  have h1 : (Acoef a b * φ ^ s) * rho a b s = -(Bcoef a b * ψ ^ s) := by
    unfold rho; rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self hAs, mul_one]
  have h2 : φ ^ m * pp ^ m = ψ ^ m := by
    unfold pp; rw [div_pow ψ φ m, mul_div_cancel₀ _ (pow_ne_zero _ goldenRatio_ne_zero)]
  linear_combination (φ ^ m * pp ^ m) * h1 - (Bcoef a b * ψ ^ s) * h2

/-- **Dual series** (YA Theorem D, YM2 L2). -/
theorem dual_series (ha : 1 ≤ a) (s : ℕ) (hρ : |rho a b s| < 1) :
    (Acoef a b * φ ^ s) * ∑' m : ℕ, (1 : ℝ) / (W a b (s + m) : ℝ) =
      ∑' j : ℕ, (rho a b s) ^ j / (1 - tt * pp ^ j) := by
  set ρ := rho a b s
  set As := Acoef a b * φ ^ s
  have hAs : 0 < As := mul_pos (Acoef_pos a b ha) (pow_pos goldenRatio_pos s)
  -- termwise: As / W_{s+m} = ∑_j ρ^j (t p^j)^m
  have hterm : ∀ m : ℕ, As * ((1 : ℝ) / (W a b (s + m) : ℝ)) = ∑' j : ℕ, ρ ^ j * (tt * pp ^ j) ^ m := by
    intro m
    have hrp : |ρ * pp ^ m| < 1 := by
      rw [abs_mul, abs_pow]
      have : |pp| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg _) abs_pp_lt_one.le
      nlinarith [abs_nonneg ρ, pow_nonneg (abs_nonneg pp) m]
    have hgeo := tsum_geometric_of_abs_lt_one hrp
    have hne : (1 - ρ * pp ^ m) ≠ 0 := by
      intro h; have : ρ * pp ^ m = 1 := by linarith
      rw [this, abs_one] at hrp; exact lt_irrefl _ hrp
    have hfun : (fun j : ℕ => ρ ^ j * (tt * pp ^ j) ^ m) = fun j => tt ^ m * (ρ * pp ^ m) ^ j := by
      funext j; ring
    rw [hfun, tsum_mul_left, hgeo, W_shift_eq a b ha s m]
    have hφm : φ ^ m ≠ 0 := pow_ne_zero m goldenRatio_ne_zero
    rw [one_div, mul_inv, mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hAs.ne', one_mul, tt, inv_pow]
  -- summability of the double series
  have hsum : Summable (Function.uncurry fun (m j : ℕ) => ρ ^ j * (tt * pp ^ j) ^ m) := by
    have hg : Summable (fun x : ℕ × ℕ => tt ^ x.1 * |ρ| ^ x.2) := by
      have h1 : Summable (fun m : ℕ => ‖tt ^ m‖) := by
        simpa [abs_of_pos tt_pos, abs_pow] using
          summable_geometric_of_lt_one tt_pos.le tt_lt_one
      have h2 : Summable (fun j : ℕ => ‖|ρ| ^ j‖) := by
        simpa [abs_pow] using summable_geometric_of_lt_one (abs_nonneg ρ) hρ
      exact summable_mul_of_summable_norm h1 h2
    refine Summable.of_norm_bounded hg fun x => ?_
    show ‖ρ ^ x.2 * (tt * pp ^ x.2) ^ x.1‖ ≤ tt ^ x.1 * |ρ| ^ x.2
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, abs_mul, abs_pow, abs_of_pos tt_pos, mul_pow, ← pow_mul]
    have h3 : |pp| ^ (x.2 * x.1) ≤ 1 := pow_le_one₀ (abs_nonneg _) abs_pp_lt_one.le
    have h4 : 0 ≤ |ρ| ^ x.2 := pow_nonneg (abs_nonneg _) _
    have h5 : 0 ≤ tt ^ x.1 := pow_nonneg tt_pos.le _
    nlinarith [mul_nonneg h4 h5]
  rw [← tsum_mul_left]
  simp_rw [hterm]
  rw [← hsum.tsum_comm]
  refine tsum_congr fun j => ?_
  rw [tsum_mul_left, tsum_geometric_of_abs_lt_one (abs_tt_pp_pow_lt_one j), div_eq_mul_inv]

end Dual

end OMA.P_oeis_a228040

end

section
-- from Pade.lean
/-
Wythoff campaign / F1 / Pade.lean : the Padé algebra of ym1/proof.md Section 3 (lemmas L5, L6),
in GENERIC form over a field `K` with parameters `x q : K`, so that the same statements give the real
side (x = 1/φ, q = ψ/φ) and the conjugate side (σx = -φ, σq = 1/q).

  lam l = 1 - x q^l (l ∈ ℤ);  (q;q)_n = ∏_{j=1}^n (1 - q^j);  [n,i]_q = (q;q)_n / ((q;q)_i (q;q)_{n-i});
  b_i = (-1)^{n-i} q^{e_i} [n,i]_q ∏_{l=n+1}^{2n} lam_{l-i},   e_i = n i + (n-i)(n-i+1)/2;
  R(m) = ∑_{i ≤ n} b_i / lam_{m-i}.
Lemma 3.1 (`R_closed`): R(m) ∏_{i ≤ n} lam_{m-i} = x^n (q;q)_n ∏_{l=1}^n (q^m - q^{n+l}) for every m ∈ ℤ.
Corollary 3.2 (`R_eq_zero`): R(m) = 0 for n+1 ≤ m ≤ 2n.
Hypotheses: q ≠ 0, x ≠ 0, q^j ≠ 1 for j ≠ 0, x q^l ≠ 1 for all l.
-/

open Finset Polynomial


namespace OMA.P_oeis_a228040.Pade

variable {K : Type*} [Field K]

section Defs

variable (x q : K)

/-- `lam l = 1 - x q^l`. -/
def lam (l : ℤ) : K := 1 - x * q ^ l

/-- `(q;q)_n = ∏_{j=1}^n (1 - q^j)`. -/
def qpoch (n : ℕ) : K := ∏ j ∈ range n, (1 - q ^ (j + 1))

/-- Gaussian binomial as a ratio. -/
def qbin (n i : ℕ) : K := qpoch q n / (qpoch q i * qpoch q (n - i))

/-- Exponent `e_i = n i + (n-i)(n-i+1)/2`. -/
def expo (n i : ℕ) : ℕ := n * i + (n - i) * (n - i + 1) / 2

/-- Padé denominator weights. -/
def bw (n i : ℕ) : K :=
  (-1) ^ (n - i) * q ^ expo n i * qbin q n i *
    ∏ l ∈ range n, lam x q (((n + 1 + l : ℕ) : ℤ) - i)

/-- `R(m) = ∑_{i ≤ n} b_i / lam_{m-i}`. -/
def Rf (n : ℕ) (m : ℤ) : K := ∑ i ∈ range (n + 1), bw x q n i / lam x q (m - i)

end Defs

lemma sum_succ_eq (N : ℕ) : ∑ d ∈ range N, (d + 1) = N * (N + 1) / 2 := by
  have h := Finset.sum_range_id_mul_two (N + 1)
  rw [Finset.sum_range_succ'] at h
  simp only [add_zero] at h
  have : (∑ d ∈ range N, (d + 1)) * 2 = N * (N + 1) := by rw [h]; simp [Nat.mul_comm]
  omega

section Lagrange

variable {x q : K} (hq0 : q ≠ 0) (hx0 : x ≠ 0) (hqr : ∀ j : ℤ, j ≠ 0 → q ^ j ≠ 1)
  (hlam : ∀ l : ℤ, x * q ^ l ≠ 1)
include hq0 hx0 hqr hlam

omit hq0 hx0 hqr in
lemma lam_ne_zero (l : ℤ) : lam x q l ≠ 0 := by
  unfold lam; intro h; exact hlam l (by linear_combination -h)

omit hq0 hx0 hlam in
lemma qpoch_ne_zero (n : ℕ) : qpoch q n ≠ 0 := by
  unfold qpoch
  refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  intro h
  have := hqr ((j + 1 : ℕ) : ℤ) (by omega)
  rw [zpow_natCast] at this
  exact this (by linear_combination -h)

omit hq0 hx0 hqr hlam in
/-- `∏_{j<k} (1 - q^{k-j}) = (q;q)_k`. -/
lemma prod_lt (k : ℕ) : ∏ j ∈ range k, (1 - q ^ ((k : ℤ) - j)) = qpoch q k := by
  unfold qpoch
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  congr 1
  rw [← zpow_natCast]
  congr 1
  omega

omit hx0 hqr hlam in
/-- `∏_{k<j≤n} (1 - q^{k-j}) = (-1)^{n-k} (q⁻¹)^{(n-k)(n-k+1)/2} (q;q)_{n-k}`. -/
lemma prod_gt (n k : ℕ) (hk : k ≤ n) :
    ∏ j ∈ Ico (k + 1) (n + 1), (1 - q ^ ((k : ℤ) - j)) =
      (-1) ^ (n - k) * q⁻¹ ^ ((n - k) * (n - k + 1) / 2) * qpoch q (n - k) := by
  have hre : ∏ j ∈ Ico (k + 1) (n + 1), (1 - q ^ ((k : ℤ) - j)) =
      ∏ d ∈ range (n - k), (1 - q⁻¹ ^ (d + 1)) := by
    rw [Finset.prod_Ico_eq_prod_range]
    rw [show n + 1 - (k + 1) = n - k by omega]
    refine Finset.prod_congr rfl fun d _ => ?_
    congr 1
    rw [inv_pow, ← zpow_natCast, ← zpow_neg]
    congr 1; push_cast; ring
  rw [hre]
  have hterm : ∀ d : ℕ, (1 - q⁻¹ ^ (d + 1)) = (-1) * q⁻¹ ^ (d + 1) * (1 - q ^ (d + 1)) := by
    intro d
    have : q ^ (d + 1) ≠ 0 := pow_ne_zero _ hq0
    rw [inv_pow]
    field_simp
    ring
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    Finset.prod_pow_eq_pow_sum, sum_succ_eq]
  rfl

omit hx0 hlam in
/-- `b_k ∏_{j ≤ n, j ≠ k} (1 - q^{k-j}) = q^{nk} (q;q)_n ∏_{l=n+1}^{2n} lam_{l-k}`. -/
lemma node_identity (n k : ℕ) (hk : k ≤ n) :
    bw x q n k * ∏ j ∈ (range (n + 1)).erase k, (1 - q ^ ((k : ℤ) - j)) =
      q ^ (n * k) * qpoch q n * ∏ l ∈ range n, lam x q (((n + 1 + l : ℕ) : ℤ) - k) := by
  have hsplit : (range (n + 1)).erase k = range k ∪ Ico (k + 1) (n + 1) := by
    ext j; simp only [mem_erase, mem_range, mem_union, mem_Ico]; omega
  have hdisj : Disjoint (range k) (Ico (k + 1) (n + 1)) := by
    rw [Finset.disjoint_left]; intro j hj hj'; simp only [mem_range, mem_Ico] at hj hj'; omega
  rw [hsplit, Finset.prod_union hdisj, prod_lt, prod_gt hq0 n k hk]
  unfold bw qbin expo
  have h1 := qpoch_ne_zero hqr k
  have h2 := qpoch_ne_zero hqr (n - k)
  have hT : q ^ (n * k + (n - k) * (n - k + 1) / 2) * q⁻¹ ^ ((n - k) * (n - k + 1) / 2) = q ^ (n * k) := by
    rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hq0, one_pow, mul_one]
  have hs : ((-1 : K) ^ (n - k)) * (-1) ^ (n - k) = 1 := by
    rw [← mul_pow]; norm_num
  calc _
      = ((-1) ^ (n - k) * (-1) ^ (n - k)) *
          (q ^ (n * k + (n - k) * (n - k + 1) / 2) * q⁻¹ ^ ((n - k) * (n - k + 1) / 2)) *
          (qpoch q n / (qpoch q k * qpoch q (n - k)) * (qpoch q k * qpoch q (n - k))) *
          ∏ l ∈ range n, lam x q (((n + 1 + l : ℕ) : ℤ) - k) := by ring
    _ = _ := by
      rw [hs, hT, div_mul_cancel₀ _ (mul_ne_zero h1 h2)]; ring

/-- Left polynomial `∑_i b_i ∏_{j ≠ i} (1 - x q^{-j} Y)`. -/
noncomputable def LP (n : ℕ) : K[X] :=
  ∑ i ∈ range (n + 1), C (bw x q n i) *
    ∏ j ∈ (range (n + 1)).erase i, (1 - C (x * q ^ (-(j : ℤ))) * X)

/-- Right polynomial `x^n (q;q)_n ∏_{l=1}^n (Y - q^{n+l})`. -/
noncomputable def RP (n : ℕ) : K[X] :=
  C (x ^ n * qpoch q n) * ∏ l ∈ range n, (X - C (q ^ (n + 1 + l)))

omit hq0 hx0 hqr hlam in
lemma natDegree_LP_le (n : ℕ) : (LP (x := x) (q := q) n).natDegree ≤ n := by
  unfold LP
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
lemma natDegree_RP_le (n : ℕ) : (RP (x := x) (q := q) n).natDegree ≤ n := by
  unfold RP
  refine (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  have : ∀ l ∈ range n, (X - C (q ^ (n + 1 + l)) : K[X]).natDegree ≤ 1 := fun l _ =>
    (natDegree_X_sub_C_le _)
  refine (Finset.sum_le_sum this).trans ?_
  simp

omit hx0 hqr hlam in
lemma eval_LP_zpow (n : ℕ) (m : ℤ) :
    (LP (x := x) (q := q) n).eval (q ^ m) =
      ∑ i ∈ range (n + 1), bw x q n i * ∏ j ∈ (range (n + 1)).erase i, lam x q (m - j) := by
  unfold LP lam
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [eval_sub, eval_one, eval_mul, eval_C, eval_X, mul_assoc, ← zpow_add₀ hq0]
  ring_nf

omit hq0 hx0 hqr hlam in
lemma eval_RP_zpow (n : ℕ) (m : ℤ) :
    (RP (x := x) (q := q) n).eval (q ^ m) =
      x ^ n * qpoch q n * ∏ l ∈ range n, (q ^ m - q ^ (n + 1 + l)) := by
  unfold RP
  rw [eval_mul, eval_C, eval_prod]
  simp only [eval_sub, eval_X, eval_C]

omit hqr hlam in
/-- Node values of the left polynomial. -/
lemma eval_LP_node (n k : ℕ) (hk : k ≤ n) :
    (LP (x := x) (q := q) n).eval (q ^ k / x) =
      bw x q n k * ∏ j ∈ (range (n + 1)).erase k, (1 - q ^ ((k : ℤ) - j)) := by
  unfold LP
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
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

omit hqr hlam in
lemma eval_RP_node (n k : ℕ) :
    (RP (x := x) (q := q) n).eval (q ^ k / x) =
      q ^ (n * k) * qpoch q n * ∏ l ∈ range n, lam x q (((n + 1 + l : ℕ) : ℤ) - k) := by
  unfold RP lam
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
  calc x ^ n * qpoch q n * ∏ l ∈ range n, (q ^ k / x - q ^ (n + 1 + l))
      = qpoch q n * (x ^ n * ∏ l ∈ range n, (q ^ k / x - q ^ (n + 1 + l))) := by ring
    _ = _ := by rw [this, mul_comm k n]; ring

omit hlam in
/-- **Lagrange polynomial identity** (gen. `polyDiff_eq_zero`). -/
theorem LP_eq_RP (n : ℕ) : LP (x := x) (q := q) n = RP (x := x) (q := q) n := by
  classical
  rw [← sub_eq_zero]
  set s := (range (n + 1)).image (fun k : ℕ => q ^ k / x)
  have hinj : Set.InjOn (fun k : ℕ => q ^ k / x) (range (n + 1)) := by
    intro k _ k' _ h
    simp only at h
    have h1 : q ^ k = q ^ k' := by
      have := congrArg (· * x) h; simpa [div_mul_cancel₀ _ hx0] using this
    by_contra hne
    have h2 : q ^ ((k : ℤ) - k') = 1 := by
      rw [zpow_sub₀ hq0, zpow_natCast, zpow_natCast, h1, div_self (pow_ne_zero _ hq0)]
    exact hqr _ (by omega) h2
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ s ?_ ?_
  · intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [eval_sub, eval_LP_node hq0 hx0 n k hk', eval_RP_node hq0 hx0 n k,
      node_identity hq0 hqr n k hk', sub_self]
  · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    exact Nat.lt_succ_of_le ((natDegree_sub_le _ _).trans (max_le (natDegree_LP_le n) (natDegree_RP_le n)))

/-- **Lemma 3.1** (closed form of `R(m)`, every `m ∈ ℤ`). -/
theorem R_closed (n : ℕ) (m : ℤ) :
    Rf x q n m * ∏ i ∈ range (n + 1), lam x q (m - i) =
      x ^ n * qpoch q n * ∏ l ∈ range n, (q ^ m - q ^ (n + 1 + l)) := by
  have h := congrArg (fun P => P.eval (q ^ m)) (LP_eq_RP hq0 hx0 hqr n)
  rw [eval_LP_zpow hq0, eval_RP_zpow] at h
  rw [← h]
  unfold Rf
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.mul_prod_erase _ _ hi, div_mul_eq_mul_div, mul_div_assoc, mul_comm (lam x q (m - i)),
    mul_div_assoc, div_self (lam_ne_zero hlam _), mul_one]

/-- **Corollary 3.2** (orthogonality): `R(m) = 0` for `n+1 ≤ m ≤ 2n`. -/
theorem R_eq_zero (n : ℕ) (m : ℤ) (h1 : (n : ℤ) + 1 ≤ m) (h2 : m ≤ 2 * n) : Rf x q n m = 0 := by
  have h := R_closed hq0 hx0 hqr hlam n m
  have hprod : ∏ l ∈ range n, (q ^ m - q ^ (n + 1 + l)) = 0 := by
    obtain ⟨l, hl⟩ : ∃ l : ℕ, m = n + 1 + l := ⟨(m - n - 1).toNat, by omega⟩
    refine Finset.prod_eq_zero (i := l) (Finset.mem_range.mpr (by omega)) ?_
    rw [hl, ← zpow_natCast]; push_cast; ring_nf
  rw [hprod, mul_zero] at h
  have hne : ∏ i ∈ range (n + 1), lam x q (m - i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => lam_ne_zero hlam _
  exact (mul_eq_zero.mp h).resolve_right hne

end Lagrange

end OMA.P_oeis_a228040.Pade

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


namespace OMA.P_oeis_a228040.Pade

section Generic

variable {K : Type*} [Field K] (x q : K)

/-- `p_m = ∑_{i ≤ m} b_i / lam_{m-i}`. -/
def pw (n m : ℕ) : K := ∑ i ∈ range (m + 1), bw x q n i / lam x q ((m : ℤ) - i)

/-- **Corollary 3.3**: for `m ≤ n`, `p_m = R(m) - ∑_{m < i ≤ n} b_i / lam_{m-i}`. -/
theorem pw_eq (n m : ℕ) (hm : m ≤ n) :
    pw x q n m = Rf x q n m - ∑ i ∈ Ico (m + 1) (n + 1), bw x q n i / lam x q ((m : ℤ) - i) := by
  unfold pw Rf
  rw [eq_sub_iff_add_eq, Finset.range_eq_Ico, Finset.range_eq_Ico,
    Finset.sum_Ico_consecutive _ (Nat.zero_le _) (by omega)]

end Generic

section Real

variable {x q : ℝ} (hx : |x| < 1) (hq : |q| ≤ 1)
include hx hq

/-- Polynomials `Q(z)`, `P(z)` and the series `F(z)`. -/
noncomputable def Qp (x q : ℝ) (n : ℕ) (z : ℝ) : ℝ := ∑ i ∈ range (n + 1), bw x q n i * z ^ i
noncomputable def Pp (x q : ℝ) (n : ℕ) (z : ℝ) : ℝ := ∑ m ∈ range (n + 1), pw x q n m * z ^ m
noncomputable def Fs (x q : ℝ) (z : ℝ) : ℝ := ∑' j : ℕ, z ^ j / lam x q j

omit hx in
lemma one_sub_abs_le_abs_lam (l : ℕ) : 1 - |x| ≤ |lam x q l| := by
  unfold lam
  have h1 : |x * q ^ (l : ℤ)| ≤ |x| := by
    rw [abs_mul, zpow_natCast, abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg x) (pow_le_one₀ (abs_nonneg q) hq)
  have h2 := abs_sub_abs_le_abs_sub 1 (x * q ^ (l : ℤ))
  rw [abs_one] at h2
  linarith

lemma hasSum_F {z : ℝ} (hz : |z| < 1) : HasSum (fun j : ℕ => z ^ j / lam x q j) (Fs x q z) := by
  refine Summable.hasSum ?_
  have hpos : 0 < 1 - |x| := by linarith
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (abs_nonneg z) hz).div_const (1 - |x|))
    fun j => ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow]
  exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg z) j) hpos (one_sub_abs_le_abs_lam hq j)

/-- **Cauchy product / Padé tail**: `Q(z) F(z) - P(z) = ∑_{m} R(2n+1+m) z^(2n+1+m)`. -/
theorem hasSum_tail (hq0 : q ≠ 0) (hx0 : x ≠ 0) (hqr : ∀ j : ℤ, j ≠ 0 → q ^ j ≠ 1)
    (hlam : ∀ l : ℤ, x * q ^ l ≠ 1) (n : ℕ) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun m : ℕ => Rf x q n ((2 * n + 1 + m : ℕ) : ℤ) * z ^ (2 * n + 1 + m))
      (Qp x q n z * Fs x q z - Pp x q n z) := by
  -- the i-th shifted copy of F
  let g : ℕ → ℕ → ℝ := fun i m => if i ≤ m then bw x q n i * z ^ m / lam x q ((m : ℤ) - i) else 0
  have hg : ∀ i ∈ range (n + 1), HasSum (g i) (bw x q n i * z ^ i * Fs x q z) := by
    intro i _
    have h1 := (hasSum_F hx hq hz).mul_left (bw x q n i * z ^ i)
    refine (hasSum_nat_add_iff' i).mp ?_
    have hzero : ∑ k ∈ range i, g i k = 0 :=
      Finset.sum_eq_zero fun k hk => by
        simp only [g, if_neg (show ¬ i ≤ k by have := Finset.mem_range.mp hk; omega)]
    rw [hzero, sub_zero]
    have key : ∀ j : ℕ, g i (j + i) = bw x q n i * z ^ i * (z ^ j / lam x q j) := by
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
  let pt : ℕ → ℝ := fun m => if m < n + 1 then pw x q n m * z ^ m else 0
  have hP : HasSum pt (Pp x q n z) := by
    refine (hasSum_nat_add_iff' (n + 1)).mp ?_
    have h0 : (fun j => pt (j + (n + 1))) = fun _ => (0 : ℝ) := by
      funext j; simp only [pt, if_neg (show ¬ j + (n + 1) < n + 1 by omega)]
    have h1 : Pp x q n z - ∑ k ∈ range (n + 1), pt k = 0 := by
      unfold Pp
      rw [sub_eq_zero]
      refine Finset.sum_congr rfl fun m hm => ?_
      simp only [pt, if_pos (Finset.mem_range.mp hm)]
    rw [h0, h1]
    exact hasSum_zero
  have hdiff := hsum.sub hP
  have hQ : (∑ i ∈ range (n + 1), bw x q n i * z ^ i) = Qp x q n z := rfl
  rw [hQ] at hdiff
  -- identify the coefficients
  have hcoef : ∀ m : ℕ, (∑ i ∈ range (n + 1), g i m) - pt m =
      if 2 * n + 1 ≤ m then Rf x q n m * z ^ m else 0 := by
    intro m
    rcases Nat.lt_or_ge m (n + 1) with hm | hm
    · -- m ≤ n: the coefficient is p_m
      have : ∑ i ∈ range (n + 1), g i m = pw x q n m * z ^ m := by
        unfold pw
        rw [Finset.sum_mul, ← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : m + 1 ≤ n + 1))]
        · refine Finset.sum_congr rfl fun i hi => ?_
          simp only [g, if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
          ring
        · intro i _ hi
          simp only [g, if_neg (show ¬ i ≤ m by simpa [Nat.lt_succ_iff] using hi)]
      rw [this, if_neg (by omega)]
      simp only [pt, if_pos hm, sub_self]
    · have : ∑ i ∈ range (n + 1), g i m = Rf x q n m * z ^ m := by
        unfold Rf
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [g, if_pos (show i ≤ m by have := Finset.mem_range.mp hi; omega)]
        ring
      rw [this]
      simp only [pt, if_neg (show ¬ m < n + 1 by omega), sub_zero]
      split_ifs with h2
      · rfl
      · rw [R_eq_zero hq0 hx0 hqr hlam n m (by omega) (by omega), zero_mul]
  have hfun : (fun m => (∑ i ∈ range (n + 1), g i m) - pt m) =
      fun m => if 2 * n + 1 ≤ m then Rf x q n m * z ^ m else 0 := funext hcoef
  -- shift by 2n+1
  rw [hfun] at hdiff
  have := (hasSum_nat_add_iff' (2 * n + 1)).mpr hdiff
  have hzero : ∑ k ∈ range (2 * n + 1),
      (if 2 * n + 1 ≤ k then Rf x q n k * z ^ k else (0 : ℝ)) = 0 :=
    Finset.sum_eq_zero fun k hk => by
      simp only [if_neg (show ¬ 2 * n + 1 ≤ k by have := Finset.mem_range.mp hk; omega)]
  rw [hzero, sub_zero] at this
  have hf : (fun m : ℕ => if 2 * n + 1 ≤ m + (2 * n + 1) then Rf x q n ((m + (2 * n + 1) : ℕ) : ℤ) *
      z ^ (m + (2 * n + 1)) else (0 : ℝ)) =
      fun m : ℕ => Rf x q n ((2 * n + 1 + m : ℕ) : ℤ) * z ^ (2 * n + 1 + m) := by
    funext m
    rw [if_pos (by omega), add_comm m]
  rw [hf] at this
  exact this

end Real

end OMA.P_oeis_a228040.Pade

end

section
-- from Linear.lean
/-
Wythoff campaign / F1 / OMAW/Linear.lean : the linear form of ym1/proof.md §5 (shift s = n), real side,
and the parameter facts needed to apply the generic Padé lemmas on both sides:
  real side x = t = φ⁻¹, q = p = ψ/φ;   conjugate side x = -φ, q = φ/ψ.
Main result `linear_form`: for seeds a ≥ 1 and |ρ_n| < 1,
  Q(ρ) · (A φ^n ∑_m 1/W_{n+m}) - P(ρ) = ∑_m R(2n+1+m) ρ^{2n+1+m}   (HasSum form).
-/

open Finset Real
open scoped goldenRatio


namespace OMA.P_oeis_a228040

open Pade

/-! ### Parameter facts -/

lemma abs_tt : |tt| = φ⁻¹ := abs_of_pos tt_pos

lemma abs_pp : |pp| = φ⁻¹ ^ 2 := by
  unfold pp
  rw [abs_div, abs_of_pos goldenRatio_pos, abs_of_neg goldenConj_neg]
  have : -ψ = φ⁻¹ := inv_goldenRatio.symm
  rw [this, sq, div_eq_mul_inv]

lemma pp_ne_zero : pp ≠ 0 := by
  unfold pp; exact div_ne_zero goldenConj_ne_zero goldenRatio_ne_zero

lemma tt_ne_zero : tt ≠ 0 := tt_pos.ne'

/-- `|φ^k| = 1` only for `k = 0`. -/
lemma goldenRatio_zpow_ne_one {k : ℤ} (hk : k ≠ 0) : φ ^ k ≠ 1 := by
  intro h
  rcases lt_or_gt_of_ne hk with hk | hk
  · have := zpow_lt_one_of_neg₀ one_lt_goldenRatio hk
    linarith
  · have := one_lt_zpow₀ one_lt_goldenRatio hk
    linarith

lemma abs_pp_zpow (j : ℤ) : |pp ^ j| = φ ^ (-2 * j) := by
  rw [abs_zpow, abs_pp, ← zpow_natCast, ← zpow_mul, inv_zpow']
  congr 1; push_cast; ring

lemma pp_zpow_ne_one {j : ℤ} (hj : j ≠ 0) : pp ^ j ≠ 1 := by
  intro h
  have := abs_pp_zpow j
  rw [h, abs_one] at this
  exact goldenRatio_zpow_ne_one (by omega : -2 * j ≠ 0) this.symm

lemma tt_mul_pp_zpow_ne_one (l : ℤ) : tt * pp ^ l ≠ 1 := by
  intro h
  have h1 : |tt * pp ^ l| = φ ^ (-(2 * l + 1)) := by
    rw [abs_mul, abs_tt, abs_pp_zpow, ← zpow_neg_one, ← zpow_add₀ goldenRatio_ne_zero]
    congr 1; ring
  rw [h, abs_one] at h1
  exact goldenRatio_zpow_ne_one (by omega : -(2 * l + 1) ≠ 0) h1.symm

/-- Conjugate parameters: `σ t = -φ`, `σ p = φ/ψ`. -/
noncomputable def ttc : ℝ := -φ
noncomputable def ppc : ℝ := φ / ψ

lemma ppc_ne_zero : ppc ≠ 0 := div_ne_zero goldenRatio_ne_zero goldenConj_ne_zero

lemma abs_ppc_zpow (j : ℤ) : |ppc ^ j| = φ ^ (2 * j) := by
  unfold ppc
  rw [abs_zpow, abs_div, abs_of_pos goldenRatio_pos, abs_of_neg goldenConj_neg]
  have : -ψ = φ⁻¹ := inv_goldenRatio.symm
  rw [this, div_inv_eq_mul, ← sq, ← zpow_natCast, ← zpow_mul]
  norm_num

lemma ppc_zpow_ne_one {j : ℤ} (hj : j ≠ 0) : ppc ^ j ≠ 1 := by
  intro h
  have := abs_ppc_zpow j
  rw [h, abs_one] at this
  exact goldenRatio_zpow_ne_one (by omega : 2 * j ≠ 0) this.symm

lemma ttc_mul_ppc_zpow_ne_one (l : ℤ) : ttc * ppc ^ l ≠ 1 := by
  intro h
  have h1 : |ttc * ppc ^ l| = φ ^ (2 * l + 1) := by
    rw [abs_mul, abs_ppc_zpow, ttc, abs_neg, abs_of_pos goldenRatio_pos]
    rw [zpow_add₀ goldenRatio_ne_zero, zpow_one, mul_comm]
  rw [h, abs_one] at h1
  exact goldenRatio_zpow_ne_one (by omega : 2 * l + 1 ≠ 0) h1.symm

lemma ttc_ne_zero : ttc ≠ 0 := neg_ne_zero.mpr goldenRatio_ne_zero

/-! ### The linear form -/

lemma abs_tt_lt_one : |tt| < 1 := by rw [abs_tt]; exact inv_lt_one_of_one_lt₀ one_lt_goldenRatio

lemma abs_pp_le_one : |pp| ≤ 1 := abs_pp_lt_one.le

/-- The dual series is `F(ρ)` of the Padé file. -/
lemma dual_eq_Fs (a b : ℕ) (ha : 1 ≤ a) (s : ℕ) (hρ : |rho a b s| < 1) :
    (Acoef a b * φ ^ s) * ∑' m : ℕ, (1 : ℝ) / (W a b (s + m) : ℝ) = Fs tt pp (rho a b s) := by
  rw [dual_series a b ha s hρ]
  unfold Fs lam
  refine tsum_congr fun j => ?_
  rw [zpow_natCast]

/-- **Linear form** (ym1 §5): `Q(ρ)(A_n S_n) - P(ρ) = ∑_{m ≥ 2n+1} R(m) ρ^m`. -/
theorem linear_form (a b : ℕ) (ha : 1 ≤ a) (n : ℕ) (hρ : |rho a b n| < 1) :
    HasSum (fun m : ℕ => Rf tt pp n ((2 * n + 1 + m : ℕ) : ℤ) * (rho a b n) ^ (2 * n + 1 + m))
      (Qp tt pp n (rho a b n) * ((Acoef a b * φ ^ n) * ∑' m : ℕ, (1 : ℝ) / (W a b (n + m) : ℝ))
        - Pp tt pp n (rho a b n)) := by
  rw [dual_eq_Fs a b ha n hρ]
  exact hasSum_tail abs_tt_lt_one abs_pp_le_one pp_ne_zero tt_ne_zero (fun j hj => pp_zpow_ne_one hj)
    tt_mul_pp_zpow_ne_one n hρ

/-! ### The integer-form shape `Λ = a S - b` (ym1 §5) -/

/-- `a_n = Q(ρ) A_n`. -/
noncomputable def aCoef (a b n : ℕ) : ℝ := Qp tt pp n (rho a b n) * (Acoef a b * φ ^ n)

/-- `H_n = ∑_{k<n} 1/W_k`. -/
noncomputable def Hsum (a b n : ℕ) : ℝ := ∑ k ∈ range n, (1 : ℝ) / (W a b k : ℝ)

/-- `b_n = a_n H_n + P(ρ)`. -/
noncomputable def bCoef (a b n : ℕ) : ℝ := aCoef a b n * Hsum a b n + Pp tt pp n (rho a b n)

/-- Summability of `1/W` (positive Fibonacci-type sequence; geometric comparison through the dual series is not
needed: `W_k ≥ F_k`-type growth via the Binet form). -/
lemma summable_inv_W (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Summable (fun k : ℕ => (1 : ℝ) / (W a b k : ℝ)) := by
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
  have hW : ∀ k : ℕ, (Nat.fib (k + 2) : ℝ) ≤ 2 * (W a b (k + 1) : ℝ) := by
    intro k
    have h1 : Nat.fib (k + 2) ≤ 2 * Nat.fib (k + 1) := by
      rw [Nat.fib_add_two]; have := Nat.fib_le_fib_succ (n := k); omega
    have h2 := W_ge_fib (a := a) hb k
    exact_mod_cast h1.trans (Nat.mul_le_mul_left 2 h2)
  refine (summable_nat_add_iff 1).mp ?_
  have hgeom : Summable (fun k : ℕ => 2 * (φ⁻¹) ^ k) :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr goldenRatio_pos.le)
      (inv_lt_one_of_one_lt₀ one_lt_goldenRatio)).mul_left 2
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hgeom
  · have := W_pos ha hb (k + 1); positivity
  · have hw : (0 : ℝ) < W a b (k + 1) := by exact_mod_cast W_pos ha hb (k + 1)
    have hb' := (hfib k).trans (hW k)
    rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ hw (pow_pos goldenRatio_pos k)]
    linarith

/-- **`Λ_n = a_n S - b_n = ∑_{m ≥ 2n+1} R(m) ρ^m`** for `S = ∑_k 1/W_k`. -/
theorem aS_sub_b (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) (hρ : |rho a b n| < 1) :
    HasSum (fun m : ℕ => Rf tt pp n ((2 * n + 1 + m : ℕ) : ℤ) * (rho a b n) ^ (2 * n + 1 + m))
      (aCoef a b n * (∑' k : ℕ, (1 : ℝ) / (W a b k : ℝ)) - bCoef a b n) := by
  have hsplit := ((summable_inv_W a b ha hb).sum_add_tsum_nat_add n).symm
  have h := linear_form a b ha n hρ
  convert h using 1
  unfold bCoef aCoef Hsum
  rw [hsplit]
  have : ∀ m : ℕ, W a b (m + n) = W a b (n + m) := fun m => by rw [add_comm]
  simp_rw [this]
  ring

end OMA.P_oeis_a228040

end

section
-- from YM1Basic.lean
/-!
# YM1: crude analytic bounds for the R3* ledger

Self-contained (only Mathlib).  Everything is stated for explicit real expressions in `φ`, `ψ`, so that the Padé
files can instantiate by unfolding.  The margin of the proof is quadratic (`n^2/16`), hence every constant may be
of size `O(1)^n`: we only use per-factor bounds and exact exponent bookkeeping.

Notation (as in `lean/Dual.lean`): `tt = φ⁻¹`, `pp = ψ / φ`; conjugates `σ tt = -φ`, `σ pp = φ / ψ`.
-/

namespace OMA.YM1

open Real Finset
open scoped goldenRatio

/-! ## Basic facts about φ -/

lemma phi_pos : 0 < φ := goldenRatio_pos
lemma one_lt_phi : 1 < φ := one_lt_goldenRatio
lemma phi_inv_pos : 0 < φ⁻¹ := inv_pos.mpr phi_pos
lemma phi_inv_lt_one : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ one_lt_phi
lemma phi_inv_le_one : φ⁻¹ ≤ 1 := phi_inv_lt_one.le

lemma sqrt5_sq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma phi_sq : φ ^ 2 = φ + 1 := by
  unfold goldenRatio; linear_combination sqrt5_sq / 4

lemma phi_mul_psi : φ * ψ = -1 := by
  unfold goldenRatio goldenConj; linear_combination (-1 / 4 : ℝ) * sqrt5_sq

lemma psi_eq : ψ = -φ⁻¹ := by
  have hne : φ ≠ 0 := phi_pos.ne'
  have h := phi_mul_psi
  calc ψ = φ⁻¹ * (φ * ψ) := by rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    _ = -φ⁻¹ := by rw [h]; ring

lemma phi_inv_eq : φ⁻¹ = φ - 1 := by
  have hne : φ ≠ 0 := phi_pos.ne'
  have h : φ * (φ - 1) = 1 := by nlinarith [phi_sq]
  calc φ⁻¹ = φ⁻¹ * (φ * (φ - 1)) := by rw [h, mul_one]
    _ = φ - 1 := by rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

lemma abs_psi : |ψ| = φ⁻¹ := by
  rw [psi_eq, abs_neg, abs_of_pos phi_inv_pos]

/-- `1 - φ⁻¹ = φ⁻¹ ^ 2`. -/
lemma one_sub_phi_inv : 1 - φ⁻¹ = φ⁻¹ ^ 2 := by
  rw [phi_inv_eq]; nlinarith [phi_sq]

lemma phi_inv_pow_le {k : ℕ} (hk : 1 ≤ k) : φ⁻¹ ^ k ≤ φ⁻¹ := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ]
  have : φ⁻¹ ^ m ≤ 1 := pow_le_one₀ phi_inv_pos.le phi_inv_le_one
  nlinarith [phi_inv_pos]

lemma abs_pp : |ψ / φ| = φ⁻¹ ^ 2 := by
  rw [abs_div, abs_psi, abs_of_pos phi_pos, div_eq_mul_inv, sq]

lemma abs_sigma_pp : |φ / ψ| = φ ^ 2 := by
  have : φ / ψ = -(φ ^ 2) := by
    have hne : φ ≠ 0 := phi_pos.ne'
    rw [psi_eq, div_neg, div_eq_mul_inv, inv_inv, sq]
  rw [this, abs_neg, abs_of_pos (by positivity)]

/-- `|tt * pp^j| = φ⁻¹^(2j+1)`. -/
lemma abs_tt_pp_pow (j : ℕ) : |φ⁻¹ * (ψ / φ) ^ j| = φ⁻¹ ^ (2 * j + 1) := by
  rw [abs_mul, abs_pow, abs_pp, abs_of_pos phi_inv_pos, ← pow_mul, pow_succ]; ring

/-- `|σ tt * (σ pp)^j| = φ^(2j+1)`. -/
lemma abs_sigma_tt_pp_pow (j : ℕ) : |(-φ) * (φ / ψ) ^ j| = φ ^ (2 * j + 1) := by
  rw [abs_mul, abs_pow, abs_sigma_pp, abs_neg, abs_of_pos phi_pos, ← pow_mul, pow_succ]; ring

lemma abs_pp_pow (j : ℕ) : |(ψ / φ) ^ j| = φ⁻¹ ^ (2 * j) := by
  rw [abs_pow, abs_pp, ← pow_mul]

lemma abs_sigma_pp_pow (j : ℕ) : |(φ / ψ) ^ j| = φ ^ (2 * j) := by
  rw [abs_pow, abs_sigma_pp, ← pow_mul]

/-! ## Per-factor bounds -/

/-- Small factor, upper bound. -/
lemma abs_one_sub_le_two {y : ℝ} (h : |y| ≤ 1) : |1 - y| ≤ 2 := by
  calc |1 - y| ≤ |(1 : ℝ)| + |y| := abs_sub _ _
    _ ≤ 2 := by rw [abs_one]; linarith

/-- Small factor, lower bound: `|y| ≤ φ⁻¹ → φ⁻¹^2 ≤ |1 - y|`. -/
lemma le_abs_one_sub_small {y : ℝ} (h : |y| ≤ φ⁻¹) : φ⁻¹ ^ 2 ≤ |1 - y| := by
  have h1 : 1 - |y| ≤ |1 - y| := by
    have := abs_sub_abs_le_abs_sub (1 : ℝ) y
    rw [abs_one] at this; exact this
  rw [← one_sub_phi_inv]; linarith

/-- Large factor, upper bound: `1 ≤ |y| → |1 - y| ≤ 2 |y|`. -/
lemma abs_one_sub_le_two_mul {y : ℝ} (h : 1 ≤ |y|) : |1 - y| ≤ 2 * |y| := by
  calc |1 - y| ≤ |(1 : ℝ)| + |y| := abs_sub _ _
    _ ≤ 2 * |y| := by rw [abs_one]; linarith

/-- Large factor, lower bound: `φ ≤ |y| → φ⁻¹^2 |y| ≤ |1 - y|`. -/
lemma le_abs_one_sub_large {y : ℝ} (h : φ ≤ |y|) : φ⁻¹ ^ 2 * |y| ≤ |1 - y| := by
  have h1 : |y| - 1 ≤ |1 - y| := by
    have := abs_sub_abs_le_abs_sub y (1 : ℝ)
    rw [abs_one, abs_sub_comm] at this; exact this
  have hy : 1 ≤ φ⁻¹ * |y| := by
    rw [← inv_mul_cancel₀ phi_pos.ne']
    exact mul_le_mul_of_nonneg_left h phi_inv_pos.le
  have : φ⁻¹ ^ 2 * |y| = |y| - φ⁻¹ * |y| := by
    rw [← one_sub_phi_inv]; ring
  rw [this]; linarith

/-! ## Product bounds -/

lemma prod_range_le (n : ℕ) (f g : ℕ → ℝ) (h0 : ∀ i < n, 0 ≤ f i) (h : ∀ i < n, f i ≤ g i) :
    ∏ i ∈ range n, f i ≤ ∏ i ∈ range n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, prod_range_succ]
    have hf : 0 ≤ ∏ i ∈ range n, f i := prod_nonneg (fun i hi => h0 i (by simp at hi; omega))
    apply mul_le_mul (ih (fun i hi => h0 i (by omega)) (fun i hi => h i (by omega))) (h n (by omega))
      (h0 n (by omega)) (hf.trans (ih (fun i hi => h0 i (by omega)) (fun i hi => h i (by omega))))

lemma abs_prod_le (n : ℕ) (f g : ℕ → ℝ) (h : ∀ i < n, |f i| ≤ g i) :
    |∏ i ∈ range n, f i| ≤ ∏ i ∈ range n, g i := by
  rw [Finset.abs_prod]
  exact prod_range_le n _ _ (fun i _ => abs_nonneg _) h

lemma le_abs_prod (n : ℕ) (f g : ℕ → ℝ) (h0 : ∀ i < n, 0 ≤ g i)
    (h : ∀ i < n, g i ≤ |f i|) : ∏ i ∈ range n, g i ≤ |∏ i ∈ range n, f i| := by
  rw [Finset.abs_prod]
  exact prod_range_le n _ _ h0 h

/-- Exponent bookkeeping: `∏_{j<n} c^(2(a+j)+1) = c^(n(2a+n))`. -/
lemma prod_pow_odd (c : ℝ) (a n : ℕ) :
    ∏ j ∈ range n, c ^ (2 * (a + j) + 1) = c ^ (n * (2 * a + n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih, ← pow_add]
    congr 1; ring

/-! ### The four Pochhammer-type products, real side -/

/-- `(t p^a; p)_n`, real side: `φ^{-2n} ≤ |·| ≤ 2^n`. -/
lemma tpoch_bounds (a n : ℕ) :
    φ⁻¹ ^ (2 * n) ≤ |∏ j ∈ range n, (1 - φ⁻¹ * (ψ / φ) ^ (a + j))| ∧
      |∏ j ∈ range n, (1 - φ⁻¹ * (ψ / φ) ^ (a + j))| ≤ 2 ^ n := by
  constructor
  · have := le_abs_prod n (fun j => 1 - φ⁻¹ * (ψ / φ) ^ (a + j)) (fun _ => φ⁻¹ ^ 2)
      (fun _ _ => by positivity) (fun j _ => le_abs_one_sub_small (by
        rw [abs_tt_pp_pow]
        exact phi_inv_pow_le (by omega)))
    simpa [prod_const, card_range, ← pow_mul] using this
  · have := abs_prod_le n (fun j => 1 - φ⁻¹ * (ψ / φ) ^ (a + j)) (fun _ => 2)
      (fun j _ => abs_one_sub_le_two (by
        rw [abs_tt_pp_pow]; exact pow_le_one₀ phi_inv_pos.le phi_inv_le_one))
    simpa [prod_const, card_range] using this

/-- `(p^{a+1}; p)_n`, real side: `φ^{-2n} ≤ |·| ≤ 2^n`. -/
lemma ppoch_bounds (a n : ℕ) :
    φ⁻¹ ^ (2 * n) ≤ |∏ j ∈ range n, (1 - (ψ / φ) ^ (a + j + 1))| ∧
      |∏ j ∈ range n, (1 - (ψ / φ) ^ (a + j + 1))| ≤ 2 ^ n := by
  constructor
  · have := le_abs_prod n (fun j => 1 - (ψ / φ) ^ (a + j + 1)) (fun _ => φ⁻¹ ^ 2)
      (fun _ _ => by positivity) (fun j _ => le_abs_one_sub_small (by
        rw [abs_pp_pow]
        exact phi_inv_pow_le (by omega)))
    simpa [prod_const, card_range, ← pow_mul] using this
  · have := abs_prod_le n (fun j => 1 - (ψ / φ) ^ (a + j + 1)) (fun _ => 2)
      (fun j _ => abs_one_sub_le_two (by
        rw [abs_pp_pow]; exact pow_le_one₀ phi_inv_pos.le phi_inv_le_one))
    simpa [prod_const, card_range] using this

/-! ### Conjugate side -/

lemma one_le_phi_pow (k : ℕ) : 1 ≤ φ ^ k := one_le_pow₀ one_lt_phi.le

lemma phi_le_phi_pow {k : ℕ} (hk : 1 ≤ k) : φ ≤ φ ^ k := by
  calc φ = φ ^ 1 := (pow_one φ).symm
    _ ≤ φ ^ k := pow_le_pow_right₀ one_lt_phi.le hk

/-- `(σt (σp)^a; σp)_n`: `φ^{-2n} φ^{n(2a+n)} ≤ |·| ≤ 2^n φ^{n(2a+n)}`. -/
lemma sigma_tpoch_bounds (a n : ℕ) :
    φ⁻¹ ^ (2 * n) * φ ^ (n * (2 * a + n)) ≤ |∏ j ∈ range n, (1 - (-φ) * (φ / ψ) ^ (a + j))| ∧
      |∏ j ∈ range n, (1 - (-φ) * (φ / ψ) ^ (a + j))| ≤ 2 ^ n * φ ^ (n * (2 * a + n)) := by
  constructor
  · have := le_abs_prod n (fun j => 1 - (-φ) * (φ / ψ) ^ (a + j))
      (fun j => φ⁻¹ ^ 2 * φ ^ (2 * (a + j) + 1)) (fun _ _ => by positivity)
      (fun j _ => by
        have h := le_abs_one_sub_large (y := (-φ) * (φ / ψ) ^ (a + j)) (by
          rw [abs_sigma_tt_pp_pow]; exact phi_le_phi_pow (by omega))
        rwa [abs_sigma_tt_pp_pow] at h)
    rw [prod_mul_distrib, prod_const, card_range, ← pow_mul, prod_pow_odd] at this
    exact this
  · have := abs_prod_le n (fun j => 1 - (-φ) * (φ / ψ) ^ (a + j))
      (fun j => 2 * φ ^ (2 * (a + j) + 1))
      (fun j _ => by
        have h := abs_one_sub_le_two_mul (y := (-φ) * (φ / ψ) ^ (a + j)) (by
          rw [abs_sigma_tt_pp_pow]; exact one_le_phi_pow _)
        rwa [abs_sigma_tt_pp_pow] at h)
    rw [prod_mul_distrib, prod_const, card_range, prod_pow_odd] at this
    exact this

/-- `((σp)^{a+1}; σp)_n`: `φ^{-2n} φ^{n(2a+n+1)} ≤ |·| ≤ 2^n φ^{n(2a+n+1)}`. -/
lemma sigma_ppoch_bounds (a n : ℕ) :
    φ⁻¹ ^ (2 * n) * φ ^ (n * (2 * a + n + 1)) ≤ |∏ j ∈ range n, (1 - (φ / ψ) ^ (a + j + 1))| ∧
      |∏ j ∈ range n, (1 - (φ / ψ) ^ (a + j + 1))| ≤ 2 ^ n * φ ^ (n * (2 * a + n + 1)) := by
  have hexp : ∀ m : ℕ, ∏ j ∈ range m, φ ^ (2 * (a + j + 1)) = φ ^ (m * (2 * a + m + 1)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [prod_range_succ, ih, ← pow_add]; congr 1; ring
  constructor
  · have := le_abs_prod n (fun j => 1 - (φ / ψ) ^ (a + j + 1))
      (fun j => φ⁻¹ ^ 2 * φ ^ (2 * (a + j + 1))) (fun _ _ => by positivity)
      (fun j _ => by
        have h := le_abs_one_sub_large (y := (φ / ψ) ^ (a + j + 1)) (by
          rw [abs_sigma_pp_pow]; exact phi_le_phi_pow (by omega))
        rwa [abs_sigma_pp_pow] at h)
    rw [prod_mul_distrib, prod_const, card_range, ← pow_mul, hexp] at this
    exact this
  · have := abs_prod_le n (fun j => 1 - (φ / ψ) ^ (a + j + 1))
      (fun j => 2 * φ ^ (2 * (a + j + 1)))
      (fun j _ => by
        have h := abs_one_sub_le_two_mul (y := (φ / ψ) ^ (a + j + 1)) (by
          rw [abs_sigma_pp_pow]; exact one_le_phi_pow _)
        rwa [abs_sigma_pp_pow] at h)
    rw [prod_mul_distrib, prod_const, card_range, hexp] at this
    exact this

lemma succ_le_two_pow (n : ℕ) : (n : ℝ) + 1 ≤ 2 ^ n := by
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

open Real Finset OMA.P_oeis_a228040.Pade
open scoped goldenRatio

/-! ## zpow helpers -/

lemma zpow_ne_one_of_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a ≠ 1) {j : ℤ} (hj : j ≠ 0) : a ^ j ≠ 1 := by
  intro h
  have hl := congrArg Real.log h
  rw [Real.log_zpow, Real.log_one] at hl
  have hla : Real.log a = 0 := by
    rcases mul_eq_zero.mp hl with h1 | h1
    · exact absurd (by exact_mod_cast h1) hj
    · exact h1
  rcases Real.log_eq_zero.mp hla with h2 | h2 | h2
  · linarith
  · exact ha1 h2
  · linarith

lemma phi_inv_ne_one : φ⁻¹ ≠ 1 := phi_inv_lt_one.ne

lemma phi_ne_one : φ ≠ 1 := one_lt_phi.ne'

lemma abs_qr_zpow (l : ℤ) : |(ψ / φ) ^ l| = φ⁻¹ ^ (2 * l) := by
  rw [abs_zpow, abs_pp, zpow_mul, zpow_ofNat]

lemma abs_xr_qr_zpow (l : ℤ) : |φ⁻¹ * (ψ / φ) ^ l| = φ⁻¹ ^ (2 * l + 1) := by
  rw [abs_mul, abs_qr_zpow, abs_of_pos phi_inv_pos, zpow_add₀ phi_inv_pos.ne', zpow_one, mul_comm]

lemma abs_qc_zpow (l : ℤ) : |(φ / ψ) ^ l| = φ ^ (2 * l) := by
  rw [abs_zpow, abs_sigma_pp, zpow_mul, zpow_ofNat]

lemma abs_xc_qc_zpow (l : ℤ) : |(-φ) * (φ / ψ) ^ l| = φ ^ (2 * l + 1) := by
  rw [abs_mul, abs_qc_zpow, abs_neg, abs_of_pos phi_pos, zpow_add₀ phi_pos.ne', zpow_one, mul_comm]

lemma qr_ne_zero : ψ / φ ≠ 0 := by
  intro h; have := abs_pp; rw [h, abs_zero] at this; have := phi_inv_pos; nlinarith [sq_nonneg φ⁻¹]

lemma qc_ne_zero : φ / ψ ≠ 0 := by
  intro h; have := abs_sigma_pp; rw [h, abs_zero] at this; have := phi_pos; nlinarith [sq_nonneg φ]

/-- F1's Lagrange hypotheses, real side. -/
theorem pade_hyps_real :
    ψ / φ ≠ 0 ∧ φ⁻¹ ≠ 0 ∧ (∀ j : ℤ, j ≠ 0 → (ψ / φ) ^ j ≠ 1) ∧ (∀ l : ℤ, φ⁻¹ * (ψ / φ) ^ l ≠ 1) := by
  refine ⟨qr_ne_zero, phi_inv_pos.ne', fun j hj h => ?_, fun l h => ?_⟩
  · have h1 : |(ψ / φ) ^ j| = 1 := by rw [h, abs_one]
    rw [abs_qr_zpow] at h1
    exact zpow_ne_one_of_pos phi_inv_pos phi_inv_ne_one (by omega) h1
  · have h1 : |φ⁻¹ * (ψ / φ) ^ l| = 1 := by rw [h, abs_one]
    rw [abs_xr_qr_zpow] at h1
    exact zpow_ne_one_of_pos phi_inv_pos phi_inv_ne_one (by omega) h1

/-- F1's Lagrange hypotheses, conjugate side. -/
theorem pade_hyps_conj :
    φ / ψ ≠ 0 ∧ (-φ) ≠ 0 ∧ (∀ j : ℤ, j ≠ 0 → (φ / ψ) ^ j ≠ 1) ∧ (∀ l : ℤ, (-φ) * (φ / ψ) ^ l ≠ 1) := by
  refine ⟨qc_ne_zero, neg_ne_zero.mpr phi_pos.ne', fun j hj h => ?_, fun l h => ?_⟩
  · have h1 : |(φ / ψ) ^ j| = 1 := by rw [h, abs_one]
    rw [abs_qc_zpow] at h1
    exact zpow_ne_one_of_pos phi_pos phi_ne_one (by omega) h1
  · have h1 : |(-φ) * (φ / ψ) ^ l| = 1 := by rw [h, abs_one]
    rw [abs_xc_qc_zpow] at h1
    exact zpow_ne_one_of_pos phi_pos phi_ne_one (by omega) h1

/-! ## Real side: the remainder coefficients `R(m)`, `m ≥ 2n+1` -/

lemma qr_lt_zero : ψ / φ < 0 := div_neg_of_neg_of_pos (by rw [psi_eq]; exact neg_lt_zero.mpr phi_inv_pos) phi_pos

lemma abs_qr_pow_le_one (k : ℕ) : |(ψ / φ) ^ k| ≤ 1 := by
  rw [abs_pp_pow]; exact pow_le_one₀ phi_inv_pos.le phi_inv_le_one

lemma abs_qr_pow_lt_one {k : ℕ} (hk : 1 ≤ k) : |(ψ / φ) ^ k| < 1 := by
  rw [abs_pp_pow]; exact pow_lt_one₀ phi_inv_pos.le phi_inv_lt_one (by omega)

lemma lam_real_nat (k : ℕ) : lam φ⁻¹ (ψ / φ) (k : ℤ) = 1 - φ⁻¹ * (ψ / φ) ^ k := by
  unfold lam; rw [zpow_natCast]

lemma lam_real_pos (k : ℕ) : 0 < lam φ⁻¹ (ψ / φ) (k : ℤ) := by
  rw [lam_real_nat]
  have h := abs_tt_pp_pow k
  have : |φ⁻¹ * (ψ / φ) ^ k| < 1 := by
    rw [h]; exact pow_lt_one₀ phi_inv_pos.le phi_inv_lt_one (by omega)
  have := (abs_lt.mp this).2; linarith

lemma lam_real_ge (k : ℕ) : φ⁻¹ ^ 2 ≤ |lam φ⁻¹ (ψ / φ) (k : ℤ)| := by
  rw [lam_real_nat]; apply le_abs_one_sub_small; rw [abs_tt_pp_pow]; exact phi_inv_pow_le (by omega)

lemma lam_real_le (k : ℕ) : |lam φ⁻¹ (ψ / φ) (k : ℤ)| ≤ 2 := by
  rw [lam_real_nat]; apply abs_one_sub_le_two; rw [abs_tt_pp_pow]
  exact pow_le_one₀ phi_inv_pos.le phi_inv_le_one

lemma qpoch_real_le (n : ℕ) : |qpoch (ψ / φ) n| ≤ 2 ^ n := by
  unfold qpoch
  have := abs_prod_le n (fun j => 1 - (ψ / φ) ^ (j + 1)) (fun _ => 2)
    (fun j _ => abs_one_sub_le_two (abs_qr_pow_le_one _))
  simpa [prod_const, card_range] using this

lemma qpoch_real_pos (n : ℕ) : 0 < qpoch (ψ / φ) n := by
  unfold qpoch
  apply prod_pos; intro j _
  have := (abs_lt.mp (abs_qr_pow_lt_one (k := j + 1) (by omega))).2; linarith

lemma prod_phi_inv_window (n : ℕ) :
    (∏ l ∈ range n, φ⁻¹ ^ (2 * (n + 1 + l))) * φ⁻¹ ^ n = φ⁻¹ ^ (n * (3 * n + 2)) := by
  have h := prod_pow_odd φ⁻¹ (n + 1) n
  rw [prod_congr rfl (fun l _ => pow_succ φ⁻¹ (2 * (n + 1 + l))), prod_mul_distrib, prod_const,
    card_range] at h
  rw [h]; congr 1; ring

/-- Closed form of `R(m)` on the real side, as a quotient. -/
lemma Rf_real_eq (n M : ℕ) :
    Rf φ⁻¹ (ψ / φ) n (M : ℤ) =
      (φ⁻¹ ^ n * qpoch (ψ / φ) n * ∏ l ∈ range n, ((ψ / φ) ^ M - (ψ / φ) ^ (n + 1 + l))) /
        ∏ i ∈ range (n + 1), lam φ⁻¹ (ψ / φ) ((M : ℤ) - i) := by
  obtain ⟨h1, h2, h3, h4⟩ := pade_hyps_real
  have hR := R_closed h1 h2 h3 h4 n (M : ℤ)
  have hP : ∏ i ∈ range (n + 1), lam φ⁻¹ (ψ / φ) ((M : ℤ) - i) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => lam_ne_zero h4 _
  rw [eq_div_iff hP, hR, zpow_natCast]

/-- **(R)** `|R(m)| ≤ 4^n φ² φ^{-3n²}` for `m ≥ 2n+1`. -/
theorem real_R_bound (n : ℕ) (m : ℤ) (hm : 2 * (n : ℤ) + 1 ≤ m) :
    |Rf φ⁻¹ (ψ / φ) n m| ≤ 4 ^ n * φ ^ 2 * φ⁻¹ ^ (3 * n ^ 2) := by
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, m = M := ⟨m.toNat, by omega⟩
  have hM : 2 * n + 1 ≤ M := by omega
  rw [Rf_real_eq, abs_div]
  -- denominator
  have hden : (φ⁻¹ ^ 2) ^ (n + 1) ≤ |∏ i ∈ range (n + 1), lam φ⁻¹ (ψ / φ) ((M : ℤ) - i)| := by
    have := le_abs_prod (n + 1) (fun i => lam φ⁻¹ (ψ / φ) ((M : ℤ) - i)) (fun _ => φ⁻¹ ^ 2)
      (fun _ _ => by positivity) (fun i hi => by
        have e : (M : ℤ) - i = ((M - i : ℕ) : ℤ) := by omega
        show φ⁻¹ ^ 2 ≤ |lam φ⁻¹ (ψ / φ) ((M : ℤ) - i)|
        rw [e]; exact lam_real_ge _)
    simpa [prod_const, card_range] using this
  -- numerator
  have hwin : ∀ l < n, |(ψ / φ) ^ M - (ψ / φ) ^ (n + 1 + l)| ≤ 2 * φ⁻¹ ^ (2 * (n + 1 + l)) := by
    intro l hl
    have ha : |(ψ / φ) ^ M| ≤ φ⁻¹ ^ (2 * (n + 1 + l)) := by
      rw [abs_pp_pow]; exact pow_le_pow_of_le_one phi_inv_pos.le phi_inv_le_one (by omega)
    have hb : |(ψ / φ) ^ (n + 1 + l)| = φ⁻¹ ^ (2 * (n + 1 + l)) := abs_pp_pow _
    calc |(ψ / φ) ^ M - (ψ / φ) ^ (n + 1 + l)| ≤ |(ψ / φ) ^ M| + |(ψ / φ) ^ (n + 1 + l)| := abs_sub _ _
      _ ≤ 2 * φ⁻¹ ^ (2 * (n + 1 + l)) := by rw [hb]; linarith
  have hprod := abs_prod_le n (fun l => (ψ / φ) ^ M - (ψ / φ) ^ (n + 1 + l))
    (fun l => 2 * φ⁻¹ ^ (2 * (n + 1 + l))) hwin
  rw [prod_mul_distrib, prod_const, card_range] at hprod
  have hnum : |φ⁻¹ ^ n * qpoch (ψ / φ) n * ∏ l ∈ range n, ((ψ / φ) ^ M - (ψ / φ) ^ (n + 1 + l))| ≤
      4 ^ n * φ⁻¹ ^ (n * (3 * n + 2)) := by
    rw [abs_mul, abs_mul, abs_pow, abs_of_pos phi_inv_pos, ← prod_phi_inv_window]
    have hq := qpoch_real_le n
    have e4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    calc φ⁻¹ ^ n * |qpoch (ψ / φ) n| * |∏ l ∈ range n, ((ψ / φ) ^ M - (ψ / φ) ^ (n + 1 + l))|
        ≤ φ⁻¹ ^ n * 2 ^ n * (2 ^ n * ∏ l ∈ range n, φ⁻¹ ^ (2 * (n + 1 + l))) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hq (by positivity)) hprod (abs_nonneg _)
            (by positivity)
      _ = 4 ^ n * ((∏ l ∈ range n, φ⁻¹ ^ (2 * (n + 1 + l))) * φ⁻¹ ^ n) := by rw [e4]; ring
  have hdpos : 0 < (φ⁻¹ ^ 2) ^ (n + 1) := by positivity
  rw [div_le_iff₀ (lt_of_lt_of_le hdpos hden)]
  have key : 4 ^ n * φ⁻¹ ^ (n * (3 * n + 2)) = 4 ^ n * φ ^ 2 * φ⁻¹ ^ (3 * n ^ 2) * (φ⁻¹ ^ 2) ^ (n + 1) := by
    have hinv : φ ^ 2 * φ⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ phi_pos.ne', one_pow]
    rw [← pow_mul]
    calc 4 ^ n * φ⁻¹ ^ (n * (3 * n + 2)) = 4 ^ n * (φ ^ 2 * φ⁻¹ ^ 2) * φ⁻¹ ^ (3 * n ^ 2 + 2 * n) := by
          rw [hinv, mul_one]; congr 2; ring
      _ = 4 ^ n * φ ^ 2 * φ⁻¹ ^ (3 * n ^ 2) * φ⁻¹ ^ (2 * (n + 1)) := by
          rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add, pow_add]; ring
  rw [key] at hnum
  exact hnum.trans (mul_le_mul_of_nonneg_left hden (by positivity))

/-! ## Real side: constant sign, tail bound, nonvanishing -/

/-- The sign exponent of `R(m)` for `m ≥ 2n+1`. -/
def sgnR (n : ℕ) : ℕ := ∑ l ∈ range n, (n + 2 + l)

lemma qr_eq : ψ / φ = -(φ⁻¹ ^ 2) := by
  rw [psi_eq, neg_div, div_eq_mul_inv, sq]

lemma window_factor_pos (a M : ℕ) (h : a < M) :
    0 < (-1) ^ (a + 1) * ((ψ / φ) ^ M - (ψ / φ) ^ a) := by
  obtain ⟨d, rfl⟩ : ∃ d, M = a + (d + 1) := ⟨M - a - 1, by omega⟩
  set r : ℝ := φ⁻¹ ^ 2 with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by rw [hr]; exact pow_lt_one₀ phi_inv_pos.le phi_inv_lt_one (by norm_num)
  have hd : |(-1 : ℝ) ^ (d + 1) * r ^ (d + 1)| < 1 := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (pow_pos hr0 _)]
    exact pow_lt_one₀ hr0.le hr1 (by omega)
  have e : (-1 : ℝ) ^ (a + 1) * ((ψ / φ) ^ (a + (d + 1)) - (ψ / φ) ^ a) =
      r ^ a * (1 - (-1) ^ (d + 1) * r ^ (d + 1)) := by
    rw [qr_eq, ← hr, neg_pow, neg_pow r, pow_add, pow_add (-1 : ℝ) a, pow_add r a]
    have h2 : ((-1 : ℝ) ^ a) * (-1) ^ a = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-((-1 : ℝ) ^ (d + 1) * r ^ a * r ^ (d + 1) - r ^ a)) * h2
  rw [e]
  have := (abs_lt.mp hd).2
  exact mul_pos (pow_pos hr0 _) (by linarith)

/-- **(S)** constant sign of `R(m)`, `m ≥ 2n+1`. -/
theorem real_R_sign (n M : ℕ) (hM : 2 * n + 1 ≤ M) :
    0 < (-1) ^ sgnR n * Rf φ⁻¹ (ψ / φ) n (M : ℤ) := by
  rw [Rf_real_eq, mul_div_assoc', sgnR, ← prod_pow_eq_pow_sum]
  apply div_pos
  · have hp : 0 < ∏ l ∈ range n, ((-1 : ℝ) ^ (n + 2 + l) * ((ψ / φ) ^ M - (ψ / φ) ^ (n + 1 + l))) :=
      prod_pos fun l hl => by
        have := window_factor_pos (n + 1 + l) M (by simp at hl; omega)
        rwa [show n + 1 + l + 1 = n + 2 + l by ring] at this
    rw [prod_mul_distrib] at hp
    have : 0 < φ⁻¹ ^ n * qpoch (ψ / φ) n := mul_pos (by positivity) (qpoch_real_pos n)
    nlinarith [mul_pos this hp]
  · exact prod_pos fun i hi => by
      have e : (M : ℤ) - i = ((M - i : ℕ) : ℤ) := by simp at hi; omega
      rw [e]; exact lam_real_pos _

/-- The real tail term. -/
noncomputable def realTerm (n : ℕ) (z : ℝ) (j : ℕ) : ℝ :=
  Rf φ⁻¹ (ψ / φ) n ((2 * n + 1 + j : ℕ) : ℤ) * z ^ (2 * n + 1 + j)

lemma realTerm_abs_le (n : ℕ) (z : ℝ) (j : ℕ) :
    |realTerm n z j| ≤ 4 ^ n * φ ^ 2 * φ⁻¹ ^ (3 * n ^ 2) * |z| ^ (2 * n + 1) * |z| ^ j := by
  unfold realTerm
  rw [abs_mul, abs_pow, mul_assoc _ (|z| ^ (2 * n + 1)), ← pow_add]
  exact mul_le_mul_of_nonneg_right (real_R_bound n _ (by push_cast; omega)) (by positivity)

/-- **(L)** summability and the tail bound. -/
theorem real_tail_bound (n : ℕ) (z : ℝ) (hz : |z| ≤ 1 / 2) :
    Summable (realTerm n z) ∧
      |∑' j, realTerm n z j| ≤ 2 * (4 ^ n * φ ^ 2 * φ⁻¹ ^ (3 * n ^ 2)) * |z| ^ (2 * n + 1) := by
  set B := 4 ^ n * φ ^ 2 * φ⁻¹ ^ (3 * n ^ 2) * |z| ^ (2 * n + 1) with hB
  have hz1 : |z| < 1 := by linarith
  have hg : HasSum (fun j => B * |z| ^ j) (B * (1 - |z|)⁻¹) :=
    (hasSum_geometric_of_lt_one (abs_nonneg z) hz1).mul_left B
  have hle : ∀ j, ‖realTerm n z j‖ ≤ B * |z| ^ j := fun j => by
    rw [Real.norm_eq_abs]; exact realTerm_abs_le n z j
  refine ⟨Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hg.summable), ?_⟩
  have h := tsum_of_norm_bounded hg hle
  rw [Real.norm_eq_abs] at h
  have hinv : (1 - |z|)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hB0 : 0 ≤ B := by positivity
  calc |∑' j, realTerm n z j| ≤ B * (1 - |z|)⁻¹ := h
    _ ≤ B * 2 := mul_le_mul_of_nonneg_left hinv hB0
    _ = 2 * (4 ^ n * φ ^ 2 * φ⁻¹ ^ (3 * n ^ 2)) * |z| ^ (2 * n + 1) := by rw [hB]; ring

/-- **(NV)** for `0 < z ≤ 1/2` the tail is nonzero. -/
theorem real_tail_ne_zero (n : ℕ) (z : ℝ) (hz0 : 0 < z) (hz1 : z ≤ 1 / 2) :
    ∑' j, realTerm n z j ≠ 0 := by
  have hs := (real_tail_bound n z (by rw [abs_of_pos hz0]; exact hz1)).1
  have hpos : 0 < ∑' j, (-1) ^ sgnR n * realTerm n z j := by
    refine (hs.mul_left ((-1) ^ sgnR n)).tsum_pos (fun j => ?_) 0 ?_
    · unfold realTerm; rw [← mul_assoc]
      exact mul_nonneg (real_R_sign n _ (by omega)).le (pow_nonneg hz0.le _)
    · unfold realTerm; rw [← mul_assoc]
      exact mul_pos (real_R_sign n _ (by omega)) (pow_pos hz0 _)
  rw [tsum_mul_left] at hpos
  intro h; rw [h, mul_zero] at hpos; exact lt_irrefl _ hpos

/-! ## Conjugate side: weights `bw` (C1) -/

lemma two_mul_expo (i k : ℕ) : 2 * expo (i + k) i = 2 * (i + k) * i + k * (k + 1) := by
  unfold expo
  rw [show i + k - i = k by omega]
  have h : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
  rw [mul_add, Nat.mul_div_cancel' h]; ring

lemma expo_identity (i k : ℕ) :
    2 * expo (i + k) i + (2 * (i + k) + 2 * i * k) + (i + k) * (2 * (k + 1) + (i + k)) + (i ^ 2 + i) =
      4 * (i + k) ^ 2 + 5 * (i + k) := by
  rw [two_mul_expo]; ring

lemma qpoch_conj_bounds (k : ℕ) :
    φ⁻¹ ^ (2 * k) * φ ^ (k * (k + 1)) ≤ |qpoch (φ / ψ) k| ∧ |qpoch (φ / ψ) k| ≤ 2 ^ k * φ ^ (k * (k + 1)) := by
  have h := sigma_ppoch_bounds 0 k
  simp only [zero_add, mul_zero] at h
  unfold qpoch; exact h

lemma qbin_conj_bound (i k : ℕ) :
    |qbin (φ / ψ) (i + k) i| ≤ 2 ^ (i + k) * φ ^ (2 * (i + k) + 2 * i * k) := by
  unfold qbin
  rw [show i + k - i = k by omega, abs_div, abs_mul]
  obtain ⟨hn1, hn2⟩ := qpoch_conj_bounds (i + k)
  obtain ⟨hi1, hi2⟩ := qpoch_conj_bounds i
  obtain ⟨hk1, hk2⟩ := qpoch_conj_bounds k
  have hpi : 0 < φ⁻¹ ^ (2 * i) * φ ^ (i * (i + 1)) := by positivity
  have hpk : 0 < φ⁻¹ ^ (2 * k) * φ ^ (k * (k + 1)) := by positivity
  have hden : (φ⁻¹ ^ (2 * i) * φ ^ (i * (i + 1))) * (φ⁻¹ ^ (2 * k) * φ ^ (k * (k + 1))) ≤
      |qpoch (φ / ψ) i| * |qpoch (φ / ψ) k| := mul_le_mul hi1 hk1 hpk.le (abs_nonneg _)
  rw [div_le_iff₀ (lt_of_lt_of_le (mul_pos hpi hpk) hden)]
  refine hn2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hden (by positivity)))
  have hinv : φ ^ (2 * i + 2 * k) * φ⁻¹ ^ (2 * i + 2 * k) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ phi_pos.ne', one_pow]
  apply le_of_eq
  calc 2 ^ (i + k) * φ ^ ((i + k) * (i + k + 1))
      = 2 ^ (i + k) * φ ^ ((i + k) * (i + k + 1)) * (φ ^ (2 * i + 2 * k) * φ⁻¹ ^ (2 * i + 2 * k)) := by
        rw [hinv, mul_one]
    _ = 2 ^ (i + k) * φ ^ (2 * (i + k) + 2 * i * k) *
          (φ⁻¹ ^ (2 * i) * φ ^ (i * (i + 1)) * (φ⁻¹ ^ (2 * k) * φ ^ (k * (k + 1)))) := by
        rw [show (i + k) * (i + k + 1) = i * (i + 1) + k * (k + 1) + 2 * i * k by ring,
          show 2 * (i + k) + 2 * i * k = 2 * i + 2 * k + 2 * i * k by ring]
        simp only [pow_add]; ring

lemma lam_conj_nat (k : ℕ) : lam (-φ) (φ / ψ) (k : ℤ) = 1 - (-φ) * (φ / ψ) ^ k := by
  unfold lam; rw [zpow_natCast]

lemma lam_conj_le (k : ℕ) : |lam (-φ) (φ / ψ) (k : ℤ)| ≤ 2 * φ ^ (2 * k + 1) := by
  rw [lam_conj_nat]
  have h := abs_one_sub_le_two_mul (y := (-φ) * (φ / ψ) ^ k) (by rw [abs_sigma_tt_pp_pow]; exact one_le_phi_pow _)
  rwa [abs_sigma_tt_pp_pow] at h

lemma lam_conj_ge (k : ℕ) : φ⁻¹ ^ 2 * φ ^ (2 * k + 1) ≤ |lam (-φ) (φ / ψ) (k : ℤ)| := by
  rw [lam_conj_nat]
  have h := le_abs_one_sub_large (y := (-φ) * (φ / ψ) ^ k) (by rw [abs_sigma_tt_pp_pow]; exact phi_le_phi_pow (by omega))
  rwa [abs_sigma_tt_pp_pow] at h

/-- For negative arguments `-j`, `j ≥ 1`: `|lam| ≥ φ⁻¹²`. -/
lemma lam_conj_neg_ge (j : ℕ) (hj : 1 ≤ j) : φ⁻¹ ^ 2 ≤ |lam (-φ) (φ / ψ) (-(j : ℤ))| := by
  unfold lam
  apply le_abs_one_sub_small
  rw [abs_xc_qc_zpow]
  obtain ⟨t, rfl⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
  have e : (2 * (-((t + 1 : ℕ) : ℤ)) + 1) = -((2 * t + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e, zpow_neg, zpow_natCast, ← inv_pow]
  exact phi_inv_pow_le (by omega)

/-- **(C1)** `|b_i^σ| φ^(i²+i) ≤ 4^n φ^(4n²+5n)` (here `n = i + k`). -/
theorem conj_bw_bound (i k : ℕ) :
    |bw (-φ) (φ / ψ) (i + k) i| * φ ^ (i ^ 2 + i) ≤ 4 ^ (i + k) * φ ^ (4 * (i + k) ^ 2 + 5 * (i + k)) := by
  set n := i + k with hn
  unfold bw
  rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow, abs_sigma_pp,
    ← pow_mul]
  have hq := qbin_conj_bound i k
  rw [← hn] at hq
  have hlam : |∏ l ∈ range n, lam (-φ) (φ / ψ) (((n + 1 + l : ℕ) : ℤ) - i)| ≤
      2 ^ n * φ ^ (n * (2 * (k + 1) + n)) := by
    have := abs_prod_le n (fun l => lam (-φ) (φ / ψ) (((n + 1 + l : ℕ) : ℤ) - i))
      (fun l => 2 * φ ^ (2 * ((k + 1) + l) + 1)) (fun l _ => by
        have e : (((n + 1 + l : ℕ) : ℤ) - i) = ((k + 1 + l : ℕ) : ℤ) := by rw [hn]; push_cast; ring
        show |lam (-φ) (φ / ψ) (((n + 1 + l : ℕ) : ℤ) - i)| ≤ 2 * φ ^ (2 * ((k + 1) + l) + 1)
        rw [e]; exact lam_conj_le _)
    rwa [prod_mul_distrib, prod_const, card_range, prod_pow_odd] at this
  have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  have hexp := expo_identity i k
  rw [← hn] at hexp
  calc φ ^ (2 * expo n i) * |qbin (φ / ψ) n i| *
        |∏ l ∈ range n, lam (-φ) (φ / ψ) (((n + 1 + l : ℕ) : ℤ) - i)| * φ ^ (i ^ 2 + i)
      ≤ φ ^ (2 * expo n i) * (2 ^ n * φ ^ (2 * n + 2 * i * k)) *
        (2 ^ n * φ ^ (n * (2 * (k + 1) + n))) * φ ^ (i ^ 2 + i) := by
        gcongr
    _ = 4 ^ n * φ ^ (2 * expo n i + (2 * n + 2 * i * k) + n * (2 * (k + 1) + n) + (i ^ 2 + i)) := by
        rw [h4]; simp only [pow_add]; ring
    _ = 4 ^ n * φ ^ (4 * n ^ 2 + 5 * n) := by rw [hexp]

/-! ## Conjugate side: `R^σ(m)` for `0 ≤ m ≤ n` (C3) -/

lemma prod_le_prod_fin {ι : Type*} (s : Finset ι) (f g : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi => h0 i (mem_insert_of_mem hi)
    have hs : ∀ i ∈ s, f i ≤ g i := fun i hi => h i (mem_insert_of_mem hi)
    exact mul_le_mul (h a (mem_insert_self a s)) (ih hs0 hs) (prod_nonneg hs0)
      ((h0 a (mem_insert_self a s)).trans (h a (mem_insert_self a s)))

lemma prod_window (c : ℝ) (n : ℕ) :
    (∏ l ∈ range n, c ^ (2 * (n + 1 + l))) * c ^ n = c ^ (n * (3 * n + 2)) := by
  have h := prod_pow_odd c (n + 1) n
  rw [prod_congr rfl (fun l _ => pow_succ c (2 * (n + 1 + l))), prod_mul_distrib, prod_const,
    card_range] at h
  rw [h]; congr 1; ring

lemma Rf_conj_eq (n M : ℕ) :
    Rf (-φ) (φ / ψ) n (M : ℤ) * ∏ i ∈ range (n + 1), lam (-φ) (φ / ψ) ((M : ℤ) - i) =
      (-φ) ^ n * qpoch (φ / ψ) n * ∏ l ∈ range n, ((φ / ψ) ^ M - (φ / ψ) ^ (n + 1 + l)) := by
  obtain ⟨h1, h2, h3, h4⟩ := pade_hyps_conj
  have hR := R_closed h1 h2 h3 h4 n (M : ℤ)
  rw [hR, zpow_natCast]

lemma conj_den_ge (n M : ℕ) (hM : M ≤ n) :
    φ⁻¹ ^ (2 * (n + 1)) * φ ^ ((M + 1) ^ 2) ≤ |∏ i ∈ range (n + 1), lam (-φ) (φ / ψ) ((M : ℤ) - i)| := by
  rw [abs_prod, ← prod_range_mul_prod_Ico _ (show M + 1 ≤ n + 1 by omega)]
  have hA : (φ⁻¹ ^ 2) ^ (M + 1) * φ ^ ((M + 1) ^ 2) ≤ ∏ i ∈ range (M + 1), |lam (-φ) (φ / ψ) ((M : ℤ) - i)| := by
    rw [← prod_range_reflect]
    have := prod_range_le (M + 1) (fun j => φ⁻¹ ^ 2 * φ ^ (2 * (0 + j) + 1))
      (fun j => |lam (-φ) (φ / ψ) ((M : ℤ) - ((M + 1 - 1 - j : ℕ) : ℤ))|) (fun _ _ => by positivity)
      (fun j hj => by
        have e : (M : ℤ) - ((M + 1 - 1 - j : ℕ) : ℤ) = ((j : ℕ) : ℤ) := by omega
        show φ⁻¹ ^ 2 * φ ^ (2 * (0 + j) + 1) ≤ |lam (-φ) (φ / ψ) ((M : ℤ) - ((M + 1 - 1 - j : ℕ) : ℤ))|
        rw [e, zero_add]; exact lam_conj_ge j)
    rwa [prod_mul_distrib, prod_const, card_range, prod_pow_odd, show (M + 1) * (2 * 0 + (M + 1)) = (M + 1) ^ 2 by ring] at this
  have hB : (φ⁻¹ ^ 2) ^ (n - M) ≤ ∏ i ∈ Ico (M + 1) (n + 1), |lam (-φ) (φ / ψ) ((M : ℤ) - i)| := by
    have := prod_le_prod_fin (Ico (M + 1) (n + 1)) (fun _ => φ⁻¹ ^ 2)
      (fun i => |lam (-φ) (φ / ψ) ((M : ℤ) - i)|) (fun _ _ => by positivity) (fun i hi => by
        rw [mem_Ico] at hi
        have e : (M : ℤ) - i = -((i - M : ℕ) : ℤ) := by omega
        show φ⁻¹ ^ 2 ≤ |lam (-φ) (φ / ψ) ((M : ℤ) - i)|
        rw [e]; exact lam_conj_neg_ge _ (by omega))
    rwa [prod_const, Nat.card_Ico, show n + 1 - (M + 1) = n - M by omega] at this
  calc φ⁻¹ ^ (2 * (n + 1)) * φ ^ ((M + 1) ^ 2)
      = ((φ⁻¹ ^ 2) ^ (M + 1) * φ ^ ((M + 1) ^ 2)) * (φ⁻¹ ^ 2) ^ (n - M) := by
        rw [← pow_mul, ← pow_mul, show 2 * (n + 1) = 2 * (M + 1) + 2 * (n - M) by omega, pow_add]; ring
    _ ≤ _ := mul_le_mul hA hB (by positivity) (prod_nonneg fun _ _ => abs_nonneg _)

/-- **(C3)** `|R^σ(M)| φ^((M+1)²) ≤ 4^n φ^(4n²+5n+2)` for `M ≤ n`. -/
theorem conj_R_bound (n M : ℕ) (hM : M ≤ n) :
    |Rf (-φ) (φ / ψ) n (M : ℤ)| * φ ^ ((M + 1) ^ 2) ≤ 4 ^ n * φ ^ (4 * n ^ 2 + 5 * n + 2) := by
  have hE := congrArg (fun t => |t|) (Rf_conj_eq n M)
  simp only [abs_mul] at hE
  have hden := conj_den_ge n M hM
  -- numerator bound
  have hwin : ∀ l < n, |(φ / ψ) ^ M - (φ / ψ) ^ (n + 1 + l)| ≤ 2 * φ ^ (2 * (n + 1 + l)) := by
    intro l hl
    have ha : |(φ / ψ) ^ M| ≤ φ ^ (2 * (n + 1 + l)) := by
      rw [abs_sigma_pp_pow]; exact pow_le_pow_right₀ one_lt_phi.le (by omega)
    calc |(φ / ψ) ^ M - (φ / ψ) ^ (n + 1 + l)| ≤ |(φ / ψ) ^ M| + |(φ / ψ) ^ (n + 1 + l)| := abs_sub _ _
      _ ≤ 2 * φ ^ (2 * (n + 1 + l)) := by rw [abs_sigma_pp_pow (n + 1 + l)]; linarith
  have hprod := abs_prod_le n (fun l => (φ / ψ) ^ M - (φ / ψ) ^ (n + 1 + l))
    (fun l => 2 * φ ^ (2 * (n + 1 + l))) hwin
  rw [prod_mul_distrib, prod_const, card_range] at hprod
  have hq := (qpoch_conj_bounds n).2
  have hnum : |(-φ) ^ n| * |qpoch (φ / ψ) n| * |∏ l ∈ range n, ((φ / ψ) ^ M - (φ / ψ) ^ (n + 1 + l))| ≤
      4 ^ n * φ ^ (4 * n ^ 2 + 3 * n) := by
    rw [abs_pow, abs_neg, abs_of_pos phi_pos]
    have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    calc φ ^ n * |qpoch (φ / ψ) n| * |∏ l ∈ range n, ((φ / ψ) ^ M - (φ / ψ) ^ (n + 1 + l))|
        ≤ φ ^ n * (2 ^ n * φ ^ (n * (n + 1))) * (2 ^ n * ∏ l ∈ range n, φ ^ (2 * (n + 1 + l))) := by
          gcongr
      _ = 4 ^ n * φ ^ (n * (n + 1)) * ((∏ l ∈ range n, φ ^ (2 * (n + 1 + l))) * φ ^ n) := by rw [h4]; ring
      _ = 4 ^ n * φ ^ (4 * n ^ 2 + 3 * n) := by
          rw [prod_window, mul_assoc, ← pow_add]; congr 2; ring
  have hmain : |Rf (-φ) (φ / ψ) n (M : ℤ)| * (φ⁻¹ ^ (2 * (n + 1)) * φ ^ ((M + 1) ^ 2)) ≤
      4 ^ n * φ ^ (4 * n ^ 2 + 3 * n) := by
    calc |Rf (-φ) (φ / ψ) n (M : ℤ)| * (φ⁻¹ ^ (2 * (n + 1)) * φ ^ ((M + 1) ^ 2))
        ≤ |Rf (-φ) (φ / ψ) n (M : ℤ)| * |∏ i ∈ range (n + 1), lam (-φ) (φ / ψ) ((M : ℤ) - i)| :=
          mul_le_mul_of_nonneg_left hden (abs_nonneg _)
      _ = _ := hE
      _ ≤ _ := hnum
  have hinv : φ⁻¹ ^ (2 * (n + 1)) * φ ^ (2 * (n + 1)) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ phi_pos.ne', one_pow]
  calc |Rf (-φ) (φ / ψ) n (M : ℤ)| * φ ^ ((M + 1) ^ 2)
      = |Rf (-φ) (φ / ψ) n (M : ℤ)| * (φ⁻¹ ^ (2 * (n + 1)) * φ ^ ((M + 1) ^ 2)) * φ ^ (2 * (n + 1)) := by
        rw [show |Rf (-φ) (φ / ψ) n (M : ℤ)| * (φ⁻¹ ^ (2 * (n + 1)) * φ ^ ((M + 1) ^ 2)) * φ ^ (2 * (n + 1)) =
          |Rf (-φ) (φ / ψ) n (M : ℤ)| * φ ^ ((M + 1) ^ 2) * (φ⁻¹ ^ (2 * (n + 1)) * φ ^ (2 * (n + 1))) by ring,
          hinv, mul_one]
    _ ≤ 4 ^ n * φ ^ (4 * n ^ 2 + 3 * n) * φ ^ (2 * (n + 1)) :=
        mul_le_mul_of_nonneg_right hmain (by positivity)
    _ = 4 ^ n * φ ^ (4 * n ^ 2 + 5 * n + 2) := by rw [mul_assoc, ← pow_add]; congr 2; ring

/-! ## Conjugate side: the full conjugate form (C4, C5) -/

/-- Conjugate Padé denominator evaluated at `w`. -/
noncomputable def QsC (n : ℕ) (w : ℝ) : ℝ := ∑ i ∈ range (n + 1), bw (-φ) (φ / ψ) n i * w ^ i

/-- Conjugate Padé numerator evaluated at `w` (definition (3.2)). -/
noncomputable def PsC (n : ℕ) (w : ℝ) : ℝ :=
  ∑ m ∈ range (n + 1), (∑ i ∈ range (m + 1), bw (-φ) (φ / ψ) n i / lam (-φ) (φ / ψ) ((m : ℤ) - i)) * w ^ m

/-- Corollary 3.3: `p_m = R(m) - ∑_{i>m} b_i / lam_{m-i}`. -/
lemma pm_eq (n m : ℕ) (hm : m ≤ n) :
    ∑ i ∈ range (m + 1), bw (-φ) (φ / ψ) n i / lam (-φ) (φ / ψ) ((m : ℤ) - i) =
      Rf (-φ) (φ / ψ) n (m : ℤ) - ∑ i ∈ Ico (m + 1) (n + 1), bw (-φ) (φ / ψ) n i / lam (-φ) (φ / ψ) ((m : ℤ) - i) := by
  unfold Rf
  rw [← sum_range_add_sum_Ico _ (show m + 1 ≤ n + 1 by omega)]; ring

lemma conj_bw_bound' (n i : ℕ) (hi : i ≤ n) :
    |bw (-φ) (φ / ψ) n i| * φ ^ (i ^ 2 + i) ≤ 4 ^ n * φ ^ (4 * n ^ 2 + 5 * n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = i + k := ⟨n - i, by omega⟩
  exact conj_bw_bound i k

lemma expo_le1 (n s i : ℕ) (hi : i ≤ n) (hs : n ≤ s) :
    2 * s * i + (n ^ 2 + n) ≤ 2 * s * n + (i ^ 2 + i) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = i + k := ⟨n - i, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, s = i + k + t := ⟨s - (i + k), by omega⟩
  rcases k with _ | k
  · simp
  · exact Nat.le.intro (k := (k + 1) * (k + 2 * t)) (by ring)

lemma expo_le2 (n s m : ℕ) (hm : m ≤ n) (hs : n ≤ s) :
    2 * s * m + n ^ 2 ≤ 2 * s * n + (m + 1) ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, s = m + k + t := ⟨s - (m + k), by omega⟩
  exact Nat.le.intro (k := k ^ 2 + 2 * t * k + 2 * m + 1) (by ring)

lemma phi_pow_mono {a b : ℕ} (h : a ≤ b) : φ ^ a ≤ φ ^ b := pow_le_pow_right₀ one_lt_phi.le h

/-- Each weight term: `|b_i| W^i φ^(n²+n) ≤ 4^n φ^(4n²+5n) φ^(2sn) Cc^n`. -/
lemma bw_term_bound (n s i : ℕ) (hi : i ≤ n) (hs : n ≤ s) (Cc : ℝ) (hCc : 1 ≤ Cc) :
    |bw (-φ) (φ / ψ) n i| * (φ ^ (2 * s) * Cc) ^ i * φ ^ (n ^ 2 + n) ≤
      4 ^ n * φ ^ (4 * n ^ 2 + 5 * n) * (φ ^ (2 * s * n) * Cc ^ n) := by
  have hb := conj_bw_bound' n i hi
  have hC : Cc ^ i ≤ Cc ^ n := pow_le_pow_right₀ hCc hi
  have he : φ ^ (2 * s * i) * φ ^ (n ^ 2 + n) ≤ φ ^ (2 * s * n) * φ ^ (i ^ 2 + i) := by
    rw [← pow_add, ← pow_add]; exact phi_pow_mono (expo_le1 n s i hi hs)
  have hCc0 : 0 ≤ Cc := by linarith
  calc |bw (-φ) (φ / ψ) n i| * (φ ^ (2 * s) * Cc) ^ i * φ ^ (n ^ 2 + n)
      = |bw (-φ) (φ / ψ) n i| * (φ ^ (2 * s * i) * φ ^ (n ^ 2 + n)) * Cc ^ i := by
        rw [mul_pow, ← pow_mul]; ring
    _ ≤ |bw (-φ) (φ / ψ) n i| * (φ ^ (2 * s * n) * φ ^ (i ^ 2 + i)) * Cc ^ n := by gcongr
    _ = (|bw (-φ) (φ / ψ) n i| * φ ^ (i ^ 2 + i)) * (φ ^ (2 * s * n) * Cc ^ n) := by ring
    _ ≤ 4 ^ n * φ ^ (4 * n ^ 2 + 5 * n) * (φ ^ (2 * s * n) * Cc ^ n) := by gcongr

/-- **(C5)** the sharp conjugate bound (multiplied form). -/
theorem conj_form_bound (n s : ℕ) (hs : n ≤ s) (w Cc Bs Ss : ℝ) (hCc : 1 ≤ Cc)
    (hw : |w| ≤ φ ^ (2 * s) * Cc) :
    |QsC n w * Bs * Ss - PsC n w| * φ ^ (n ^ 2 + n) ≤
      ((n : ℝ) + 1) ^ 2 * 4 ^ n * φ ^ (4 * n ^ 2 + 6 * n + 4) * (φ ^ (2 * s * n) * Cc ^ n) * (|Bs| * |Ss| + 2) := by
  set W := φ ^ (2 * s) * Cc with hW
  have hW1 : 1 ≤ W := by
    rw [hW]; nlinarith [one_le_phi_pow (2 * s)]
  have hw0 : 0 ≤ |w| := abs_nonneg w
  set Φ := φ ^ (2 * s * n) * Cc ^ n with hΦ
  have hΦ0 : 0 ≤ Φ := by rw [hΦ]; have : 0 ≤ Cc := by linarith
                         positivity
  set A := 4 ^ n * φ ^ (4 * n ^ 2 + 5 * n) with hA
  have hwpow : ∀ j, |w| ^ j ≤ W ^ j := fun j => pow_le_pow_left₀ hw0 hw j
  -- (1) the Q part
  have hQ : |QsC n w| * φ ^ (n ^ 2 + n) ≤ ((n : ℝ) + 1) * (A * Φ) := by
    unfold QsC
    calc |∑ i ∈ range (n + 1), bw (-φ) (φ / ψ) n i * w ^ i| * φ ^ (n ^ 2 + n)
        ≤ (∑ i ∈ range (n + 1), |bw (-φ) (φ / ψ) n i * w ^ i|) * φ ^ (n ^ 2 + n) := by
          gcongr; exact abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ range (n + 1), |bw (-φ) (φ / ψ) n i| * |w| ^ i * φ ^ (n ^ 2 + n) := by
          rw [sum_mul]; refine sum_congr rfl fun i _ => by rw [abs_mul, abs_pow]
      _ ≤ ∑ i ∈ range (n + 1), A * Φ := by
          refine sum_le_sum fun i hi => ?_
          have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
          calc |bw (-φ) (φ / ψ) n i| * |w| ^ i * φ ^ (n ^ 2 + n)
              ≤ |bw (-φ) (φ / ψ) n i| * W ^ i * φ ^ (n ^ 2 + n) := by gcongr
            _ ≤ A * Φ := bw_term_bound n s i hi' hs Cc hCc
      _ = ((n : ℝ) + 1) * (A * Φ) := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  -- (2) the R part of P
  have hR : ∀ m ∈ range (n + 1), |Rf (-φ) (φ / ψ) n (m : ℤ) * w ^ m| * φ ^ (n ^ 2 + n) ≤
      4 ^ n * φ ^ (4 * n ^ 2 + 6 * n + 2) * Φ := by
    intro m hm
    have hm' : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have hRb := conj_R_bound n m hm'
    have he : φ ^ (2 * s * m) * φ ^ (n ^ 2) ≤ φ ^ (2 * s * n) * φ ^ ((m + 1) ^ 2) := by
      rw [← pow_add, ← pow_add]; exact phi_pow_mono (expo_le2 n s m hm' hs)
    have hC : Cc ^ m ≤ Cc ^ n := pow_le_pow_right₀ hCc hm'
    rw [abs_mul, abs_pow]
    calc |Rf (-φ) (φ / ψ) n (m : ℤ)| * |w| ^ m * φ ^ (n ^ 2 + n)
        ≤ |Rf (-φ) (φ / ψ) n (m : ℤ)| * W ^ m * φ ^ (n ^ 2 + n) := by gcongr
      _ = |Rf (-φ) (φ / ψ) n (m : ℤ)| * (φ ^ (2 * s * m) * φ ^ (n ^ 2)) * Cc ^ m * φ ^ n := by
          rw [hW, mul_pow, ← pow_mul, pow_add]; ring
      _ ≤ |Rf (-φ) (φ / ψ) n (m : ℤ)| * (φ ^ (2 * s * n) * φ ^ ((m + 1) ^ 2)) * Cc ^ n * φ ^ n := by
          gcongr
      _ = (|Rf (-φ) (φ / ψ) n (m : ℤ)| * φ ^ ((m + 1) ^ 2)) * φ ^ n * Φ := by rw [hΦ]; ring
      _ ≤ (4 ^ n * φ ^ (4 * n ^ 2 + 5 * n + 2)) * φ ^ n * Φ := by gcongr
      _ = 4 ^ n * φ ^ (4 * n ^ 2 + 6 * n + 2) * Φ := by
          rw [mul_assoc (4 ^ n), ← pow_add, show 4 * n ^ 2 + 5 * n + 2 + n = 4 * n ^ 2 + 6 * n + 2 by ring]
  -- (3) the correction part of P
  have hcorr : ∀ m ∈ range (n + 1),
      |(∑ i ∈ Ico (m + 1) (n + 1), bw (-φ) (φ / ψ) n i / lam (-φ) (φ / ψ) ((m : ℤ) - i)) * w ^ m| *
        φ ^ (n ^ 2 + n) ≤ ((n : ℝ) + 1) * (φ ^ 2 * (A * Φ)) := by
    intro m hm
    rw [abs_mul, abs_pow]
    calc |∑ i ∈ Ico (m + 1) (n + 1), bw (-φ) (φ / ψ) n i / lam (-φ) (φ / ψ) ((m : ℤ) - i)| * |w| ^ m *
          φ ^ (n ^ 2 + n)
        ≤ (∑ i ∈ Ico (m + 1) (n + 1), |bw (-φ) (φ / ψ) n i / lam (-φ) (φ / ψ) ((m : ℤ) - i)|) * |w| ^ m *
          φ ^ (n ^ 2 + n) := by gcongr; exact abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Ico (m + 1) (n + 1), |bw (-φ) (φ / ψ) n i / lam (-φ) (φ / ψ) ((m : ℤ) - i)| * |w| ^ m *
          φ ^ (n ^ 2 + n) := by rw [sum_mul, sum_mul]
      _ ≤ ∑ i ∈ Ico (m + 1) (n + 1), φ ^ 2 * (A * Φ) := by
          refine sum_le_sum fun i hi => ?_
          rw [mem_Ico] at hi
          have hi' : i ≤ n := by omega
          have hlam : φ⁻¹ ^ 2 ≤ |lam (-φ) (φ / ψ) ((m : ℤ) - i)| := by
            have e : (m : ℤ) - i = -((i - m : ℕ) : ℤ) := by omega
            rw [e]; exact lam_conj_neg_ge _ (by omega)
          have hlpos : 0 < |lam (-φ) (φ / ψ) ((m : ℤ) - i)| := lt_of_lt_of_le (by positivity) hlam
          have hdiv : |bw (-φ) (φ / ψ) n i / lam (-φ) (φ / ψ) ((m : ℤ) - i)| ≤ φ ^ 2 * |bw (-φ) (φ / ψ) n i| := by
            rw [abs_div, div_le_iff₀ hlpos]
            have hsq : φ ^ 2 * φ⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ phi_pos.ne', one_pow]
            calc |bw (-φ) (φ / ψ) n i| = φ ^ 2 * |bw (-φ) (φ / ψ) n i| * φ⁻¹ ^ 2 := by
                  rw [mul_comm (φ ^ 2), mul_assoc, hsq, mul_one]
              _ ≤ φ ^ 2 * |bw (-φ) (φ / ψ) n i| * |lam (-φ) (φ / ψ) ((m : ℤ) - i)| := by gcongr
          have hwm : |w| ^ m ≤ W ^ i := (hwpow m).trans (pow_le_pow_right₀ hW1 (by omega))
          calc |bw (-φ) (φ / ψ) n i / lam (-φ) (φ / ψ) ((m : ℤ) - i)| * |w| ^ m * φ ^ (n ^ 2 + n)
              ≤ φ ^ 2 * |bw (-φ) (φ / ψ) n i| * W ^ i * φ ^ (n ^ 2 + n) := by gcongr
            _ = φ ^ 2 * (|bw (-φ) (φ / ψ) n i| * W ^ i * φ ^ (n ^ 2 + n)) := by ring
            _ ≤ φ ^ 2 * (A * Φ) :=
                mul_le_mul_of_nonneg_left (bw_term_bound n s i hi' hs Cc hCc) (by positivity)
      _ ≤ ∑ i ∈ range (n + 1), φ ^ 2 * (A * Φ) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro i hi; rw [mem_Ico] at hi; rw [mem_range]; omega
          · intro _ _ _; positivity
      _ = ((n : ℝ) + 1) * (φ ^ 2 * (A * Φ)) := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  -- assemble
  have hP : |PsC n w| * φ ^ (n ^ 2 + n) ≤
      ((n : ℝ) + 1) * (4 ^ n * φ ^ (4 * n ^ 2 + 6 * n + 2) * Φ) + ((n : ℝ) + 1) * (((n : ℝ) + 1) * (φ ^ 2 * (A * Φ))) := by
    unfold PsC
    rw [sum_congr rfl (fun m hm => by rw [pm_eq n m (by simp at hm; omega), sub_mul])]
    rw [sum_sub_distrib]
    calc |∑ m ∈ range (n + 1), Rf (-φ) (φ / ψ) n (m : ℤ) * w ^ m -
          ∑ m ∈ range (n + 1), (∑ i ∈ Ico (m + 1) (n + 1), bw (-φ) (φ / ψ) n i / lam (-φ) (φ / ψ) ((m : ℤ) - i)) * w ^ m| *
          φ ^ (n ^ 2 + n)
        ≤ (∑ m ∈ range (n + 1), |Rf (-φ) (φ / ψ) n (m : ℤ) * w ^ m| +
          ∑ m ∈ range (n + 1), |(∑ i ∈ Ico (m + 1) (n + 1), bw (-φ) (φ / ψ) n i / lam (-φ) (φ / ψ) ((m : ℤ) - i)) * w ^ m|) *
          φ ^ (n ^ 2 + n) := by
          gcongr
          exact (abs_sub _ _).trans (add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _))
      _ = ∑ m ∈ range (n + 1), |Rf (-φ) (φ / ψ) n (m : ℤ) * w ^ m| * φ ^ (n ^ 2 + n) +
          ∑ m ∈ range (n + 1), |(∑ i ∈ Ico (m + 1) (n + 1), bw (-φ) (φ / ψ) n i / lam (-φ) (φ / ψ) ((m : ℤ) - i)) * w ^ m| *
          φ ^ (n ^ 2 + n) := by rw [add_mul, sum_mul, sum_mul]
      _ ≤ ∑ m ∈ range (n + 1), 4 ^ n * φ ^ (4 * n ^ 2 + 6 * n + 2) * Φ +
          ∑ m ∈ range (n + 1), ((n : ℝ) + 1) * (φ ^ 2 * (A * Φ)) :=
          add_le_add (sum_le_sum hR) (sum_le_sum hcorr)
      _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  set T := (4 : ℝ) ^ n * φ ^ (4 * n ^ 2 + 6 * n + 4) with hT
  have hAle : A ≤ T := by
    rw [hA, hT]; exact mul_le_mul_of_nonneg_left (phi_pow_mono (by omega)) (by positivity)
  have hA2 : φ ^ 2 * A ≤ T := by
    rw [hA, hT, mul_left_comm, ← pow_add]
    exact mul_le_mul_of_nonneg_left (phi_pow_mono (by omega)) (by positivity)
  have hR2 : (4 : ℝ) ^ n * φ ^ (4 * n ^ 2 + 6 * n + 2) ≤ T := by
    rw [hT]; exact mul_le_mul_of_nonneg_left (phi_pow_mono (by omega)) (by positivity)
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
  have hfin : |QsC n w * Bs * Ss - PsC n w| * φ ^ (n ^ 2 + n) ≤
      (|QsC n w| * φ ^ (n ^ 2 + n)) * (|Bs| * |Ss|) + |PsC n w| * φ ^ (n ^ 2 + n) := by
    have h := abs_sub (QsC n w * Bs * Ss) (PsC n w)
    rw [abs_mul, abs_mul] at h
    have hp : 0 ≤ φ ^ (n ^ 2 + n) := by positivity
    calc |QsC n w * Bs * Ss - PsC n w| * φ ^ (n ^ 2 + n)
        ≤ (|QsC n w| * |Bs| * |Ss| + |PsC n w|) * φ ^ (n ^ 2 + n) := mul_le_mul_of_nonneg_right h hp
      _ = _ := by ring
  calc |QsC n w * Bs * Ss - PsC n w| * φ ^ (n ^ 2 + n)
      ≤ (|QsC n w| * φ ^ (n ^ 2 + n)) * (|Bs| * |Ss|) + |PsC n w| * φ ^ (n ^ 2 + n) := hfin
    _ ≤ (((n : ℝ) + 1) * (A * Φ)) * (|Bs| * |Ss|) +
        (((n : ℝ) + 1) * (4 ^ n * φ ^ (4 * n ^ 2 + 6 * n + 2) * Φ) +
          ((n : ℝ) + 1) * (((n : ℝ) + 1) * (φ ^ 2 * (A * Φ)))) :=
        add_le_add (mul_le_mul_of_nonneg_right hQ hB0) hP
    _ ≤ (((n : ℝ) + 1) ^ 2 * (T * Φ)) * (|Bs| * |Ss|) +
        (((n : ℝ) + 1) ^ 2 * (T * Φ) + ((n : ℝ) + 1) ^ 2 * (T * Φ)) :=
        add_le_add (mul_le_mul_of_nonneg_right h1 hB0) (add_le_add h2 h3)
    _ = ((n : ℝ) + 1) ^ 2 * 4 ^ n * φ ^ (4 * n ^ 2 + 6 * n + 4) * (φ ^ (2 * s * n) * Cc ^ n) * (|Bs| * |Ss| + 2) := by
        rw [hT, hΦ]; ring

/-! ## Denominator products (N) -/

lemma prod_Ico_phi_odd (a b : ℕ) (hab : a ≤ b) :
    ∏ r ∈ Ico a b, φ ^ (2 * r + 1) = φ ^ (b ^ 2 - a ^ 2) := by
  have h := prod_range_mul_prod_Ico (fun r => φ ^ (2 * r + 1)) hab
  have hb := prod_pow_odd φ 0 b
  have ha := prod_pow_odd φ 0 a
  simp only [zero_add, mul_zero] at hb ha
  rw [ha, hb] at h
  have hsq : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hab 2
  have e : φ ^ (b * b) = φ ^ (a * a) * φ ^ (b ^ 2 - a ^ 2) := by
    rw [← pow_add]; congr 1; rw [← sq, ← sq]; omega
  rw [e] at h
  exact mul_left_cancel₀ (pow_ne_zero _ phi_pos.ne') h

/-- **(N1)** the S1 denominator `X = ∏_{r0 ≤ r ≤ n} V_{2r+1}`: `∏ (φ^(2r+1)+1) ≤ 2^(n+1) φ^((n+1)² - r0²)`. -/
theorem X_norm_bound (n r0 : ℕ) (hr0 : r0 ≤ n + 1) :
    ∏ r ∈ Ico r0 (n + 1), (φ ^ (2 * r + 1) + 1) ≤ 2 ^ (n + 1) * φ ^ ((n + 1) ^ 2 - r0 ^ 2) := by
  calc ∏ r ∈ Ico r0 (n + 1), (φ ^ (2 * r + 1) + 1) ≤ ∏ r ∈ Ico r0 (n + 1), (2 * φ ^ (2 * r + 1)) :=
        prod_le_prod_fin _ _ _ (fun _ _ => by positivity) (fun r _ => by
          have := one_le_phi_pow (2 * r + 1); linarith)
    _ = 2 ^ (n + 1 - r0) * φ ^ ((n + 1) ^ 2 - r0 ^ 2) := by
        rw [prod_mul_distrib, prod_const, Nat.card_Ico, prod_Ico_phi_odd _ _ hr0]
    _ ≤ 2 ^ (n + 1) * φ ^ ((n + 1) ^ 2 - r0 ^ 2) := by
        gcongr
        · norm_num
        · omega

/-- **(N2)** the partial-sum denominator `D = ∏_{k<s} W_k` with `W_k ≤ A φ^k + |B|`. -/
theorem D_bound (A B : ℝ) (hA : 0 ≤ A) (s : ℕ) :
    ∏ k ∈ range s, (A * φ ^ k + |B|) ≤ (A + |B|) ^ s * φ ^ (s * (s - 1) / 2) := by
  calc ∏ k ∈ range s, (A * φ ^ k + |B|) ≤ ∏ k ∈ range s, ((A + |B|) * φ ^ k) :=
        prod_range_le s _ _ (fun _ _ => by positivity) (fun k _ => by
          have := one_le_phi_pow k; nlinarith [abs_nonneg B])
    _ = (A + |B|) ^ s * φ ^ (s * (s - 1) / 2) := by
        rw [prod_mul_distrib, prod_const, card_range, prod_pow_eq_pow_sum, sum_range_id]

/-! ## Packaged forms in YF2's Section 7 shapes -/

lemma phi_inv_sq_le_half : φ⁻¹ ^ 2 ≤ 1 / 2 := by
  rw [← one_sub_phi_inv, phi_inv_eq]
  have : (3 : ℝ) / 2 ≤ φ := by
    unfold goldenRatio
    have h5 : (2 : ℝ) ≤ √5 := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  linarith

lemma phi_inv_pow_eq_zpow (k : ℕ) : φ⁻¹ ^ k = φ ^ (-(k : ℤ)) := by
  rw [zpow_neg, zpow_natCast, inv_pow]

/-- **hL-form**: for `|z| ≤ φ^{-2s}`, `n ≤ s`, `1 ≤ s`:  `|Λ| ≤ (2φ²) 4^n φ^(-7n² - 2n)`. -/
theorem real_form_bound (n s : ℕ) (hs : n ≤ s) (hs1 : 1 ≤ s) (z : ℝ) (hz : |z| ≤ φ⁻¹ ^ (2 * s)) :
    |∑' j, realTerm n z j| ≤ (2 * φ ^ 2) * 4 ^ n * φ ^ ((-7 : ℤ) * (n : ℤ) ^ 2 + (-2) * (n : ℤ)) := by
  have hz2 : |z| ≤ 1 / 2 := hz.trans ((pow_le_pow_of_le_one phi_inv_pos.le phi_inv_le_one (by omega)).trans
    phi_inv_sq_le_half)
  have h := (real_tail_bound n z hz2).2
  have hzp : |z| ^ (2 * n + 1) ≤ φ⁻¹ ^ (4 * n ^ 2 + 2 * n) := by
    calc |z| ^ (2 * n + 1) ≤ (φ⁻¹ ^ (2 * s)) ^ (2 * n + 1) := pow_le_pow_left₀ (abs_nonneg z) hz _
      _ = φ⁻¹ ^ (2 * s * (2 * n + 1)) := by rw [← pow_mul]
      _ ≤ φ⁻¹ ^ (4 * n ^ 2 + 2 * n) := pow_le_pow_of_le_one phi_inv_pos.le phi_inv_le_one (by nlinarith)
  calc |∑' j, realTerm n z j| ≤ 2 * (4 ^ n * φ ^ 2 * φ⁻¹ ^ (3 * n ^ 2)) * |z| ^ (2 * n + 1) := h
    _ ≤ 2 * (4 ^ n * φ ^ 2 * φ⁻¹ ^ (3 * n ^ 2)) * φ⁻¹ ^ (4 * n ^ 2 + 2 * n) := by gcongr
    _ = (2 * φ ^ 2) * 4 ^ n * φ⁻¹ ^ (7 * n ^ 2 + 2 * n) := by
        rw [show 7 * n ^ 2 + 2 * n = 3 * n ^ 2 + (4 * n ^ 2 + 2 * n) by ring, pow_add]; ring
    _ = (2 * φ ^ 2) * 4 ^ n * φ ^ ((-7 : ℤ) * (n : ℤ) ^ 2 + (-2) * (n : ℤ)) := by
        rw [phi_inv_pow_eq_zpow]; push_cast; ring_nf

lemma sq_succ_le_four_pow (n : ℕ) : ((n : ℝ) + 1) ^ 2 ≤ 4 ^ n := by
  have h := succ_le_two_pow n
  calc ((n : ℝ) + 1) ^ 2 ≤ (2 ^ n) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    _ = 4 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

/-- **hC-form** for the shift `s = n + t`:
`|E'| ≤ (φ⁴ (|Bs||Ss| + 2)) (16 Cc)^n φ^(5n² + (5+2t)n)`. -/
theorem conj_form_bound_zpow (n t : ℕ) (w Cc Bs Ss : ℝ) (hCc : 1 ≤ Cc)
    (hw : |w| ≤ φ ^ (2 * (n + t)) * Cc) :
    |QsC n w * Bs * Ss - PsC n w| ≤
      (φ ^ 4 * (|Bs| * |Ss| + 2)) * (16 * Cc) ^ n *
        φ ^ ((5 : ℤ) * (n : ℤ) ^ 2 + ((5 : ℤ) + 2 * t) * (n : ℤ)) := by
  have h := conj_form_bound n (n + t) (by omega) w Cc Bs Ss hCc hw
  have hp : 0 < φ ^ (n ^ 2 + n) := by positivity
  have hq := sq_succ_le_four_pow n
  have hCc0 : 0 ≤ Cc := by linarith
  rw [← le_div_iff₀ hp] at h
  refine h.trans ?_
  rw [div_le_iff₀ hp]
  have e1 : φ ^ ((5 : ℤ) * (n : ℤ) ^ 2 + ((5 : ℤ) + 2 * t) * (n : ℤ)) * φ ^ (n ^ 2 + n) =
      φ ^ (4 * n ^ 2 + 6 * n + 4 + 2 * (n + t) * n) * φ⁻¹ ^ 4 := by
    rw [← zpow_natCast, ← zpow_natCast, phi_inv_pow_eq_zpow, ← zpow_add₀ phi_pos.ne',
      ← zpow_add₀ phi_pos.ne']
    congr 1; push_cast; ring
  have e16 : (16 * Cc) ^ n = 4 ^ n * 4 ^ n * Cc ^ n := by rw [mul_pow]; norm_num [← mul_pow]
  have hinv : φ ^ 4 * φ⁻¹ ^ 4 = 1 := by rw [← mul_pow, mul_inv_cancel₀ phi_pos.ne', one_pow]
  have hB : 0 ≤ |Bs| * |Ss| + 2 := by positivity
  calc ((n : ℝ) + 1) ^ 2 * 4 ^ n * φ ^ (4 * n ^ 2 + 6 * n + 4) * (φ ^ (2 * (n + t) * n) * Cc ^ n) *
        (|Bs| * |Ss| + 2)
      ≤ 4 ^ n * 4 ^ n * φ ^ (4 * n ^ 2 + 6 * n + 4) * (φ ^ (2 * (n + t) * n) * Cc ^ n) *
        (|Bs| * |Ss| + 2) := by gcongr
    _ = φ ^ 4 * (|Bs| * |Ss| + 2) * (16 * Cc) ^ n *
        (φ ^ (4 * n ^ 2 + 6 * n + 4 + 2 * (n + t) * n) * φ⁻¹ ^ 4) := by
        rw [e16, pow_add φ (4 * n ^ 2 + 6 * n + 4)]
        calc 4 ^ n * 4 ^ n * φ ^ (4 * n ^ 2 + 6 * n + 4) * (φ ^ (2 * (n + t) * n) * Cc ^ n) * (|Bs| * |Ss| + 2)
            = 4 ^ n * 4 ^ n * φ ^ (4 * n ^ 2 + 6 * n + 4) * (φ ^ (2 * (n + t) * n) * Cc ^ n) * (|Bs| * |Ss| + 2) *
              (φ ^ 4 * φ⁻¹ ^ 4) := by rw [hinv, mul_one]
          _ = _ := by ring
    _ = _ := by rw [mul_assoc _ (φ ^ ((5 : ℤ) * (n : ℤ) ^ 2 + ((5 : ℤ) + 2 * t) * (n : ℤ))), e1]

end OMA.YM1

end

section
-- from ZPhi.lean
/-!
# YF2: the ring `ℤ[φ]`, its Galois conjugation and the norm inequality

Elements are integer pairs `x = ⟨a, b⟩ ↦ a + b φ` (real embedding `toReal`) with conjugate
`a + b ψ` (`conjReal`), `ψ = (1 - √5)/2`.  Main facts:
* `toReal_mul`, `conjReal_mul`, `..._add`, `..._neg`, `..._sub`, `..._intCast`: both embeddings are ring maps
  (multiplication `⟨a,b⟩⟨c,d⟩ = ⟨ac + bd, ad + bc + bd⟩`, from `φ² = φ + 1`).
* `toReal_mul_conjReal : toReal x * conjReal x = norm x` with `norm ⟨a,b⟩ = a² + ab - b² ∈ ℤ`, multiplicative.
* `norm_ne_zero : toReal x ≠ 0 → norm x ≠ 0`, hence
  `one_le_abs_mul_abs_conj : toReal x ≠ 0 → 1 ≤ |toReal x| * |conjReal x|`   (the norm argument), and
  `abs_ge_of_conj_le : toReal x ≠ 0 → |conjReal x| ≤ C → 1 / C ≤ |toReal x|`.
* `phiPow n = ⟨F(n+1) - F n, F n⟩` with `toReal (phiPow n) = φ^n`, `conjReal (phiPow n) = ψ^n`;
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
def ofInt (n : ℤ) : ZPhi := ⟨n, 0⟩

/-- The element `φ`. -/
def phi : ZPhi := ⟨0, 1⟩

/-- Real embedding `a + b φ`. -/
noncomputable def toReal (x : ZPhi) : ℝ := x.a + x.b * φ

/-- Conjugate embedding `a + b ψ`. -/
noncomputable def conjReal (x : ZPhi) : ℝ := x.a + x.b * ψ

/-- Norm `a² + ab - b²`. -/
def norm (x : ZPhi) : ℤ := x.a ^ 2 + x.a * x.b - x.b ^ 2

section Embeddings

lemma toReal_add (x y : ZPhi) : toReal (x + y) = toReal x + toReal y := by
  simp [toReal]; ring
lemma conjReal_add (x y : ZPhi) : conjReal (x + y) = conjReal x + conjReal y := by
  simp [conjReal]; ring
lemma toReal_neg (x : ZPhi) : toReal (-x) = -toReal x := by simp [toReal]; ring
lemma conjReal_neg (x : ZPhi) : conjReal (-x) = -conjReal x := by simp [conjReal]; ring
lemma toReal_sub (x y : ZPhi) : toReal (x - y) = toReal x - toReal y := by
  simp [toReal]; ring
lemma conjReal_sub (x y : ZPhi) : conjReal (x - y) = conjReal x - conjReal y := by
  simp [conjReal]; ring
lemma toReal_mul (x y : ZPhi) : toReal (x * y) = toReal x * toReal y := by
  simp only [toReal, mul_a, mul_b]; push_cast
  linear_combination (-(x.b : ℝ) * y.b) * goldenRatio_sq
lemma conjReal_mul (x y : ZPhi) : conjReal (x * y) = conjReal x * conjReal y := by
  simp only [conjReal, mul_a, mul_b]; push_cast
  linear_combination (-(x.b : ℝ) * y.b) * goldenConj_sq
@[simp] lemma toReal_zero : toReal 0 = 0 := by simp [toReal]
@[simp] lemma conjReal_zero : conjReal 0 = 0 := by simp [conjReal]
@[simp] lemma toReal_one : toReal 1 = 1 := by simp [toReal]
@[simp] lemma conjReal_one : conjReal 1 = 1 := by simp [conjReal]
@[simp] lemma toReal_ofInt (n : ℤ) : toReal (ofInt n) = n := by simp [toReal, ofInt]
@[simp] lemma conjReal_ofInt (n : ℤ) : conjReal (ofInt n) = n := by simp [conjReal, ofInt]
@[simp] lemma toReal_phi : toReal phi = φ := by simp [toReal, phi]
@[simp] lemma conjReal_phi : conjReal phi = ψ := by simp [conjReal, phi]

lemma toReal_sum {ι : Type*} (s : Finset ι) (f : ι → ZPhi) :
    toReal (∑ i ∈ s, f i) = ∑ i ∈ s, toReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, toReal_add, ih]
lemma conjReal_sum {ι : Type*} (s : Finset ι) (f : ι → ZPhi) :
    conjReal (∑ i ∈ s, f i) = ∑ i ∈ s, conjReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, conjReal_add, ih]

/-- `toReal` bundled as a ring hom. -/
noncomputable def toRealHom : ZPhi →+* ℝ where
  toFun := toReal
  map_one' := toReal_one
  map_mul' := toReal_mul
  map_zero' := toReal_zero
  map_add' := toReal_add

/-- `conjReal` bundled as a ring hom. -/
noncomputable def conjRealHom : ZPhi →+* ℝ where
  toFun := conjReal
  map_one' := conjReal_one
  map_mul' := conjReal_mul
  map_zero' := conjReal_zero
  map_add' := conjReal_add

lemma toReal_pow (x : ZPhi) (n : ℕ) : toReal (x ^ n) = toReal x ^ n := map_pow toRealHom x n
lemma conjReal_pow (x : ZPhi) (n : ℕ) : conjReal (x ^ n) = conjReal x ^ n :=
  map_pow conjRealHom x n
lemma toReal_intCast (n : ℤ) : toReal (n : ZPhi) = n := map_intCast toRealHom n
lemma conjReal_intCast (n : ℤ) : conjReal (n : ZPhi) = n := map_intCast conjRealHom n

end Embeddings

section Norm

lemma toReal_mul_conjReal (x : ZPhi) : toReal x * conjReal x = (norm x : ℝ) := by
  simp only [toReal, conjReal, norm]; push_cast
  have h1 := goldenRatio_add_goldenConj
  have h2 := goldenRatio_mul_goldenConj
  linear_combination ((x.a : ℝ) * x.b) * h1 + ((x.b : ℝ) ^ 2) * h2

lemma norm_mul (x y : ZPhi) : norm (x * y) = norm x * norm y := by
  have h : ((norm (x * y) : ℤ) : ℝ) = ((norm x * norm y : ℤ) : ℝ) := by
    rw [← toReal_mul_conjReal, toReal_mul, conjReal_mul, Int.cast_mul, ← toReal_mul_conjReal,
      ← toReal_mul_conjReal]; ring
  exact_mod_cast h

lemma norm_one : norm 1 = 1 := by simp [norm]

/-- The norm `ℤ[φ] → ℤ` as a monoid hom. -/
def normHom : ZPhi →* ℤ where
  toFun := norm
  map_one' := norm_one
  map_mul' := norm_mul

lemma norm_prod {ι : Type*} (s : Finset ι) (f : ι → ZPhi) :
    norm (∏ i ∈ s, f i) = ∏ i ∈ s, norm (f i) := map_prod normHom f s

lemma norm_real (x : ZPhi) : (norm x : ℝ) = toReal x * conjReal x := (toReal_mul_conjReal x).symm

lemma abs_norm_real (x : ZPhi) : |(norm x : ℝ)| = |toReal x| * |conjReal x| := by
  rw [norm_real, abs_mul]

/-- If `a + b φ ≠ 0` then the norm is a nonzero integer. -/
lemma norm_ne_zero {x : ZPhi} (hx : toReal x ≠ 0) : norm x ≠ 0 := by
  intro h0
  have hprod : toReal x * conjReal x = 0 := by rw [toReal_mul_conjReal, h0, Int.cast_zero]
  have hc : conjReal x = 0 := (mul_eq_zero.mp hprod).resolve_left hx
  by_cases hb : x.b = 0
  · apply hx
    have : (x.a : ℝ) = 0 := by simpa [conjReal, hb] using hc
    simp [toReal, hb, this]
  · have hbR : (x.b : ℝ) ≠ 0 := by exact_mod_cast hb
    simp only [conjReal] at hc
    have hm : ψ * (x.b : ℝ) = -x.a := by linarith
    have hψ : ψ = ((-x.a / x.b : ℚ) : ℝ) := by
      push_cast
      rw [eq_div_iff hbR]
      exact hm
    exact goldenConj_irrational ⟨_, hψ.symm⟩

/-- The norm inequality: a nonzero element of `ℤ[φ]` has `|x| |x'| ≥ 1`. -/
theorem one_le_abs_mul_abs_conj {x : ZPhi} (hx : toReal x ≠ 0) :
    1 ≤ |toReal x| * |conjReal x| := by
  rw [← abs_mul, toReal_mul_conjReal]
  have h : (1 : ℤ) ≤ |norm x| := Int.one_le_abs (norm_ne_zero hx)
  have h' : ((1 : ℤ) : ℝ) ≤ ((|norm x| : ℤ) : ℝ) := by exact_mod_cast h
  simpa using h'

/-- Usable form: a nonzero element with `|x'| ≤ C` has `|x| ≥ 1 / C`. -/
theorem abs_ge_of_conj_le {x : ZPhi} (hx : toReal x ≠ 0) {C : ℝ} (hC : |conjReal x| ≤ C) :
    1 / C ≤ |toReal x| := by
  have h1 := one_le_abs_mul_abs_conj hx
  have hpos : 0 < |toReal x| := abs_pos.mpr hx
  have hCpos : 0 < C := by
    by_contra hC0
    have : |conjReal x| ≤ 0 := hC.trans (not_lt.mp hC0)
    nlinarith [abs_nonneg (conjReal x)]
  rw [div_le_iff₀ hCpos]
  nlinarith [abs_nonneg (conjReal x)]

/-- Contradiction form: `0 < |x| * C < 1` with `|x'| ≤ C` is impossible. -/
theorem eq_zero_of_abs_mul_lt_one {x : ZPhi} {C : ℝ} (hC : |conjReal x| ≤ C)
    (hlt : |toReal x| * C < 1) : toReal x = 0 := by
  by_contra hx
  have h1 := one_le_abs_mul_abs_conj hx
  have := mul_le_mul_of_nonneg_left hC (abs_nonneg (toReal x))
  linarith

end Norm

section Powers

/-- `φ^n` as an element of `ℤ[φ]`. -/
def phiPow (n : ℕ) : ZPhi := ⟨(Nat.fib (n + 1) : ℤ) - Nat.fib n, Nat.fib n⟩

/-- Any real root of `x² = x + 1` has `x^n = (F(n+1) - F n) + F n x`. -/
lemma pow_eq_fib {x : ℝ} (hx : x ^ 2 = x + 1) (n : ℕ) :
    x ^ n = ((Nat.fib (n + 1) : ℝ) - Nat.fib n) + Nat.fib n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.fib_add_two]
    push_cast
    linear_combination (Nat.fib n : ℝ) * hx

lemma toReal_phiPow (n : ℕ) : toReal (phiPow n) = φ ^ n := by
  rw [pow_eq_fib goldenRatio_sq n]; simp [toReal, phiPow]

lemma conjReal_phiPow (n : ℕ) : conjReal (phiPow n) = ψ ^ n := by
  rw [pow_eq_fib goldenConj_sq n]; simp [conjReal, phiPow]

lemma abs_goldenConj_lt_one : |ψ| < 1 := by
  rw [abs_of_neg goldenConj_neg]; linarith [neg_one_lt_goldenConj]

lemma abs_goldenConj_pow_le_one (n : ℕ) : |ψ ^ n| ≤ 1 := by
  rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) abs_goldenConj_lt_one.le

end Powers

end OMA.YF2.Golden

end

section
-- from Norms.lean
/-!
# YF2: Lucas norm identity, the window content `G`, `λ_l`, and the closing step (YM1 Sections 0, 4, 5, 7)

Shared definitions (ns `OMA.YF2.Golden`, ring `ZPhi` from `ZPhi.lean`):
* `lucas k := 2 F(k+1) - F k` (`lucas_real : = φ^k + ψ^k`),  `eps k := (-1)^((k-1)/2)`,  `V k := φ^k - eps k`,
* `G L := ∏_{l<L} V (2l+1)`,  `xZ := φ - 1` (= 1/φ),  `qZ := -(1 - φ)^2` (= ψ/φ),  `lam l := 1 - xZ * qZ^l`.
Results:
* `norm_V : Odd k → norm (V k) = -eps k * lucas k`,  `abs_norm_V : |norm (V k)| = lucas k`,
* `lucas_ge : φ^j ≤ lucas (j+1)`,  `abs_norm_G : |norm (G L)| = ∏ lucas (2l+1)`,  `abs_norm_G_ge : φ^(L(L-1)) ≤ |norm (G L)|`,
* `phi_pow_mul_lam : φ^(2l+1) * lam l = V (2l+1)`,  `toReal_lam : = 1 - φ⁻¹ (ψ/φ)^l`,  `conjReal_lam : = 1 - (-φ) (-φ^2)^l`,
  `V_toReal_ne_zero`, `lam_toReal_ne_zero`,
* closing step `irrational_of_zphi_forms` (and `eq_zero_of_abs_norm_lt_one`).
-/

namespace OMA.YF2.Golden

open Real Finset
open scoped goldenRatio

/-! ### Basic identities in `ZPhi` -/

lemma phi_sq : phi ^ 2 = phi + 1 := by refine ZPhi.ext ?_ ?_ <;> simp [phi, pow_two]

lemma toReal_psiZ : toReal (1 - phi) = ψ := by
  rw [toReal_sub, toReal_one, toReal_phi, one_sub_goldenConj]

lemma conjReal_psiZ : conjReal (1 - phi) = φ := by
  rw [conjReal_sub, conjReal_one, conjReal_phi, one_sub_goldenRatio]

/-! ### Lucas numbers and `V k` -/

/-- Lucas numbers `L_k = 2 F_(k+1) - F_k`. -/
def lucas (k : ℕ) : ℤ := 2 * (Nat.fib (k + 1) : ℤ) - Nat.fib k

lemma lucas_real (k : ℕ) : (lucas k : ℝ) = φ ^ k + ψ ^ k := by
  rw [pow_eq_fib goldenRatio_sq k, pow_eq_fib goldenConj_sq k, lucas]
  push_cast
  have h := goldenRatio_add_goldenConj
  linear_combination (Nat.fib k : ℝ) * h

/-- `ε_k = (-1)^((k-1)/2)`. -/
def eps (k : ℕ) : ℤ := (-1) ^ ((k - 1) / 2)

/-- `V_k = φ^k - ε_k`. -/
def V (k : ℕ) : ZPhi := phi ^ k - (eps k : ZPhi)

lemma toReal_V (k : ℕ) : toReal (V k) = φ ^ k - eps k := by
  rw [V, toReal_sub, toReal_pow, toReal_phi, toReal_intCast]

lemma conjReal_V (k : ℕ) : conjReal (V k) = ψ ^ k - eps k := by
  rw [V, conjReal_sub, conjReal_pow, conjReal_phi, conjReal_intCast]

lemma eps_sq (k : ℕ) : (eps k : ℝ) ^ 2 = 1 := by
  rw [eps]; push_cast; rw [← pow_mul, mul_comm, pow_mul]; simp

/-- Lucas norm identity: for odd `k`, `N(V_k) = -ε_k L_k`. -/
theorem norm_V {k : ℕ} (hk : Odd k) : norm (V k) = -eps k * lucas k := by
  have h : (norm (V k) : ℝ) = ((-eps k * lucas k : ℤ) : ℝ) := by
    rw [norm_real, toReal_V, conjReal_V]
    push_cast
    rw [lucas_real]
    have hpk : φ ^ k * ψ ^ k = -1 := by
      rw [← mul_pow, goldenRatio_mul_goldenConj, hk.neg_one_pow]
    have he := eps_sq k
    linear_combination hpk + he
  exact_mod_cast h

lemma lucas_ge (j : ℕ) : φ ^ j ≤ (lucas (j + 1) : ℝ) := by
  rw [lucas_real]
  have hψabs : |ψ| = φ - 1 := by
    rw [abs_of_neg goldenConj_neg, ← one_sub_goldenRatio]; ring
  have h1 : |ψ ^ (j + 1)| ≤ φ - 1 := by
    rw [abs_pow, ← hψabs]
    exact pow_le_of_le_one (abs_nonneg _) abs_goldenConj_lt_one.le (Nat.succ_ne_zero j)
  have h2 : 1 ≤ φ ^ j := one_le_pow₀ one_lt_goldenRatio.le
  have h3 : -(φ - 1) ≤ ψ ^ (j + 1) := by
    have := neg_abs_le (ψ ^ (j + 1)); linarith
  have h4 : φ ^ (j + 1) = φ ^ j * φ := pow_succ _ _
  have hφ1 : 0 ≤ φ - 1 := by linarith [one_lt_goldenRatio]
  nlinarith

lemma lucas_pos (j : ℕ) : 0 < lucas (j + 1) := by
  have h := lucas_ge j
  have : (0 : ℝ) < lucas (j + 1) := lt_of_lt_of_le (pow_pos goldenRatio_pos j) h
  exact_mod_cast this

theorem abs_norm_V {k : ℕ} (hk : Odd k) : |norm (V k)| = lucas k := by
  obtain ⟨j, rfl⟩ := hk
  rw [norm_V ⟨j, rfl⟩, abs_mul, abs_neg]
  have he : |eps (2 * j + 1)| = 1 := by simp [eps]
  rw [he, one_mul, abs_of_pos (lucas_pos (2 * j))]

lemma lucas_le (k : ℕ) : (lucas k : ℝ) ≤ φ ^ k + 1 := by
  rw [lucas_real]
  have h := abs_goldenConj_pow_le_one k
  have := le_abs_self (ψ ^ k)
  linarith

/-- Norm of a product of `V`'s over any index set (S1's `X = ∏_{r0 ≤ r ≤ n} V_(2r+1)`, YM1's `G`). -/
theorem abs_norm_prod_V (s : Finset ℕ) :
    |norm (∏ r ∈ s, V (2 * r + 1))| = ∏ r ∈ s, lucas (2 * r + 1) := by
  have hn : norm (∏ r ∈ s, V (2 * r + 1)) = ∏ r ∈ s, norm (V (2 * r + 1)) := map_prod normHom _ _
  rw [hn, Finset.abs_prod]
  exact Finset.prod_congr rfl (fun r _ => abs_norm_V ⟨r, rfl⟩)

/-- Upper bound `|N(∏_{r∈s} V_(2r+1))| ≤ ∏_{r∈s} (φ^(2r+1) + 1)`. -/
theorem abs_norm_prod_V_le (s : Finset ℕ) :
    ((|norm (∏ r ∈ s, V (2 * r + 1))| : ℤ) : ℝ) ≤ ∏ r ∈ s, (φ ^ (2 * r + 1) + 1) := by
  rw [abs_norm_prod_V]
  push_cast
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h1 := lucas_le (2 * a + 1)
    have h0 : (0 : ℝ) ≤ lucas (2 * a + 1) := by exact_mod_cast (lucas_pos (2 * a)).le
    have hp : (0 : ℝ) ≤ ∏ r ∈ s, (lucas (2 * r + 1) : ℝ) :=
      Finset.prod_nonneg (fun r _ => by exact_mod_cast (lucas_pos (2 * r)).le)
    exact mul_le_mul h1 ih hp (by linarith)

lemma V_toReal_ne_zero {k : ℕ} (hk : Odd k) : toReal (V k) ≠ 0 := by
  intro h0
  have h : (norm (V k) : ℝ) = 0 := by rw [norm_real, h0, zero_mul]
  have h' : norm (V k) = 0 := by exact_mod_cast h
  have := abs_norm_V hk
  rw [h', abs_zero] at this
  obtain ⟨j, rfl⟩ := hk
  exact (lucas_pos (2 * j)).ne' this.symm

/-! ### The window content `G` -/

/-- `G_L = ∏_{l<L} V_(2l+1)`. -/
def G (L : ℕ) : ZPhi := ∏ l ∈ range L, V (2 * l + 1)

theorem abs_norm_G (L : ℕ) : |norm (G L)| = ∏ l ∈ range L, lucas (2 * l + 1) := by
  have hn : norm (G L) = ∏ l ∈ range L, norm (V (2 * l + 1)) := map_prod normHom _ _
  rw [hn, abs_prod]
  exact prod_congr rfl (fun l _ => abs_norm_V ⟨l, rfl⟩)

theorem abs_norm_G_ge (L : ℕ) : φ ^ (L * (L - 1)) ≤ ((|norm (G L)| : ℤ) : ℝ) := by
  rw [abs_norm_G]
  push_cast
  have hsum : ∑ l ∈ range L, 2 * l = L * (L - 1) := by
    rw [← mul_sum, mul_comm, sum_range_id_mul_two]
  rw [← hsum, ← prod_pow_eq_pow_sum]
  exact prod_le_prod_of_nonneg (fun l _ => (pow_pos goldenRatio_pos _).le)
    (fun l _ => lucas_ge (2 * l))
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

lemma G_toReal_ne_zero (L : ℕ) : toReal (G L) ≠ 0 := by
  rw [G, show toReal (∏ l ∈ range L, V (2 * l + 1)) = ∏ l ∈ range L, toReal (V (2 * l + 1)) from
    map_prod toRealHom _ _]
  exact prod_ne_zero_iff.mpr (fun l _ => V_toReal_ne_zero ⟨l, rfl⟩)

/-! ### `λ_l = 1 - x q^l` -/

/-- `x = 1/φ = φ - 1`. -/
def xZ : ZPhi := phi - 1

/-- `q = ψ/φ = -(1 - φ)^2`. -/
def qZ : ZPhi := -(1 - phi) ^ 2

/-- `λ_l = 1 - x q^l`. -/
def lam (l : ℕ) : ZPhi := 1 - xZ * qZ ^ l

lemma phi_mul_xZ : phi * xZ = 1 := by
  rw [xZ, mul_sub, mul_one, ← pow_two, phi_sq]; ring

lemma phi_sq_mul_qZ : phi ^ 2 * qZ = -1 := by
  have h : phi * (1 - phi) = -1 := by rw [mul_sub, mul_one, ← pow_two, phi_sq]; ring
  rw [qZ, mul_neg, ← mul_pow, h]; ring

lemma toReal_xZ : toReal xZ = φ⁻¹ := by
  rw [xZ, toReal_sub, toReal_phi, toReal_one, inv_goldenRatio, ← one_sub_goldenRatio]; ring

lemma toReal_qZ : toReal qZ = ψ / φ := by
  rw [qZ, toReal_neg, toReal_pow, toReal_psiZ, div_eq_mul_inv, inv_goldenRatio]; ring

lemma conjReal_xZ : conjReal xZ = -φ := by
  rw [xZ, conjReal_sub, conjReal_phi, conjReal_one, ← one_sub_goldenRatio]; ring

lemma conjReal_qZ : conjReal qZ = -φ ^ 2 := by
  rw [qZ, conjReal_neg, conjReal_pow, conjReal_psiZ]

lemma toReal_lam (l : ℕ) : toReal (lam l) = 1 - φ⁻¹ * (ψ / φ) ^ l := by
  rw [lam, toReal_sub, toReal_one, toReal_mul, toReal_pow, toReal_xZ, toReal_qZ]

lemma conjReal_lam (l : ℕ) : conjReal (lam l) = 1 - (-φ) * (-φ ^ 2) ^ l := by
  rw [lam, conjReal_sub, conjReal_one, conjReal_mul, conjReal_pow, conjReal_xZ, conjReal_qZ]

lemma eps_odd (l : ℕ) : eps (2 * l + 1) = (-1) ^ l := by
  simp [eps]

/-- `φ^(2l+1) λ_l = V_(2l+1)`. -/
theorem phi_pow_mul_lam (l : ℕ) : phi ^ (2 * l + 1) * lam l = V (2 * l + 1) := by
  rw [lam, V, eps_odd, mul_sub, mul_one]
  congr 1
  have h : phi ^ (2 * l + 1) * (xZ * qZ ^ l) = (phi * xZ) * (phi ^ 2 * qZ) ^ l := by ring
  rw [h, phi_mul_xZ, phi_sq_mul_qZ, one_mul]
  push_cast; ring

lemma lam_toReal_ne_zero (l : ℕ) : toReal (lam l) ≠ 0 := by
  intro h0
  have h := congrArg toReal (phi_pow_mul_lam l)
  rw [toReal_mul, h0, mul_zero] at h
  exact V_toReal_ne_zero ⟨l, rfl⟩ h.symm

/-! ### Closing step -/

/-- A nonzero element of `ℤ[φ]` has `|N| ≥ 1`; equivalently `|N(x)| < 1` forces `x = 0`. -/
theorem eq_zero_of_abs_norm_lt_one {x : ZPhi} (h : |toReal x| * |conjReal x| < 1) : toReal x = 0 := by
  by_contra hx
  have := one_le_abs_mul_abs_conj hx
  linarith

/-- Closing step (YM1 Lemma 5.2 + Section 7).  If for every `C > 0` there is `n` with
`Λ_n := u_n S - v_n ≠ 0` (real embedding) and `C |Λ_n| |Λ'_n| < 1` (`Λ'_n := σ(u_n) S - σ(v_n)`), then `S` is irrational. -/
theorem irrational_of_zphi_forms {S : ℝ} (u v : ℕ → ZPhi)
    (h : ∀ C : ℝ, 0 < C → ∃ n, toReal (u n) * S - toReal (v n) ≠ 0 ∧
      C * |toReal (u n) * S - toReal (v n)| * |conjReal (u n) * S - conjReal (v n)| < 1) :
    Irrational S := by
  rintro ⟨r, hr⟩
  have ht : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have hS : (r.den : ℝ) * S = (r.num : ℝ) := by
    rw [← hr, Rat.cast_def]; field_simp
  obtain ⟨n, hne, hlt⟩ := h ((r.den : ℝ) ^ 2) (by positivity)
  set Ξ : ZPhi := (r.num : ZPhi) * u n - ((r.den : ℤ) : ZPhi) * v n with hΞ
  have hre : toReal Ξ = (r.den : ℝ) * (toReal (u n) * S - toReal (v n)) := by
    rw [hΞ, toReal_sub, toReal_mul, toReal_mul, toReal_intCast, toReal_intCast, ← hS]
    push_cast; ring
  have hco : conjReal Ξ = (r.den : ℝ) * (conjReal (u n) * S - conjReal (v n)) := by
    rw [hΞ, conjReal_sub, conjReal_mul, conjReal_mul, conjReal_intCast, conjReal_intCast, ← hS]
    push_cast; ring
  have hΞne : toReal Ξ ≠ 0 := by
    rw [hre]; exact mul_ne_zero ht.ne' hne
  have h1 := one_le_abs_mul_abs_conj hΞne
  rw [hre, hco, abs_mul, abs_mul, abs_of_pos ht] at h1
  nlinarith [abs_nonneg (toReal (u n) * S - toReal (v n)),
    abs_nonneg (conjReal (u n) * S - conjReal (v n))]

end OMA.YF2.Golden

end

section
-- from Gauss.lean
/-!
# YF2: Gaussian binomial coefficients (not in mathlib 02a839bc or pinned 0df444a)

`gauss n k ∈ ℤ[X]` by the q-Pascal rule `[m+1, k+1] = [m, k] + X^(k+1) [m, k+1]`, `[m, 0] = 1`, `[0, k+1] = 0`.
Integrality is by construction (it is an element of `ℤ[X]`); the content is the product formula
* `gauss_mul_qfact : [n, k] (X;X)_k (X;X)_(n-k) = (X;X)_n`  (k ≤ n),  `(X;X)_j = ∏_{i<j} (1 - X^(i+1))`,
so `(X;X)_n / ((X;X)_k (X;X)_(n-k))` is a polynomial with integer coefficients.
Evaluation in any commutative ring (`qBinom q n k := aeval q (gauss n k)`, e.g. `q = -ψ²` in `ℤ[φ]`):
* `qBinom_mul_qPoch : [n, k]_q (q;q)_k (q;q)_(n-k) = (q;q)_n`,  `qBinom_succ_succ` (q-Pascal),
* `gauss_eval_one : [n, k]_1 = n.choose k`, and the size bound for real `q`:
  `abs_qBinom_le : |[n, k]_q| ≤ choose n k * M ^ (k * (n - k))`, `M = max 1 |q|`.
-/

namespace OMA.YF2.Gauss

open Polynomial Finset

/-- Gaussian binomial `[n, k]` as an integer polynomial. -/
noncomputable def gauss : ℕ → ℕ → ℤ[X]
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, k + 1 => gauss m k + X ^ (k + 1) * gauss m (k + 1)

/-- `(X;X)_j = ∏_{i<j} (1 - X^(i+1))`. -/
noncomputable def qfact (j : ℕ) : ℤ[X] := ∏ i ∈ range j, (1 - X ^ (i + 1))

@[simp] lemma gauss_zero_right (n : ℕ) : gauss n 0 = 1 := by cases n <;> rfl

@[simp] lemma gauss_zero_succ (k : ℕ) : gauss 0 (k + 1) = 0 := rfl

lemma gauss_succ_succ (m k : ℕ) :
    gauss (m + 1) (k + 1) = gauss m k + X ^ (k + 1) * gauss m (k + 1) := rfl

lemma gauss_eq_zero_of_lt : ∀ n k : ℕ, n < k → gauss n k = 0
  | 0, k + 1, _ => rfl
  | m + 1, k + 1, h => by
    rw [gauss_succ_succ, gauss_eq_zero_of_lt m k (by omega),
      gauss_eq_zero_of_lt m (k + 1) (by omega)]
    ring

lemma gauss_self : ∀ n : ℕ, gauss n n = 1
  | 0 => rfl
  | m + 1 => by rw [gauss_succ_succ, gauss_self m, gauss_eq_zero_of_lt m (m + 1) (by omega)]; ring

lemma qfact_succ (j : ℕ) : qfact (j + 1) = qfact j * (1 - X ^ (j + 1)) := by
  unfold qfact; rw [prod_range_succ]

@[simp] lemma qfact_zero : qfact 0 = 1 := by simp [qfact]

/-- Product formula: `[n, k] (X;X)_k (X;X)_(n-k) = (X;X)_n`. -/
theorem gauss_mul_qfact : ∀ n k : ℕ, k ≤ n → gauss n k * qfact k * qfact (n - k) = qfact n
  | n, 0, _ => by simp
  | 0, k + 1, h => absurd h (by omega)
  | m + 1, k + 1, h => by
    have ih1 := gauss_mul_qfact m k (by omega)
    rw [gauss_succ_succ, show m + 1 - (k + 1) = m - k by omega, qfact_succ k, qfact_succ m]
    rcases Nat.lt_or_ge k m with hkm | hkm
    · have ih2 := gauss_mul_qfact m (k + 1) (by omega)
      have hmk : m - k = (m - (k + 1)) + 1 := by omega
      have hpow : (X : ℤ[X]) ^ (k + 1) * X ^ (m - k) = X ^ (m + 1) := by
        rw [← pow_add]; congr 1; omega
      have hq1 : qfact (m - k) = qfact (m - (k + 1)) * (1 - X ^ (m - k)) := by
        rw [hmk, qfact_succ]
      rw [hmk, qfact_succ (m - (k + 1)), ← hmk]
      rw [hq1] at ih1
      rw [qfact_succ k] at ih2
      linear_combination (1 - X ^ (k + 1)) * ih1 +
        (X ^ (k + 1) * (1 - X ^ (m - k))) * ih2 - qfact m * hpow
    · have hk : k = m := by omega
      subst hk
      rw [gauss_eq_zero_of_lt k (k + 1) (by omega), Nat.sub_self]
      rw [Nat.sub_self] at ih1
      linear_combination (1 - X ^ (k + 1)) * ih1

/-- `[n, k]` at `X = 1` is the ordinary binomial coefficient. -/
theorem gauss_eval_one : ∀ n k : ℕ, (gauss n k).eval 1 = (n.choose k : ℤ)
  | n, 0 => by simp
  | 0, k + 1 => by simp
  | m + 1, k + 1 => by
    rw [gauss_succ_succ, eval_add, eval_mul, eval_pow, eval_X, one_pow, one_mul,
      gauss_eval_one m k, gauss_eval_one m (k + 1), Nat.choose_succ_succ]
    push_cast; ring

/-! ### Evaluation in an arbitrary commutative ring -/

section Eval

variable {R : Type*} [CommRing R]

/-- `[n, k]_q := aeval q [n, k]`. -/
noncomputable def qBinom (q : R) (n k : ℕ) : R := aeval q (gauss n k)

/-- `(q;q)_j = ∏_{i<j} (1 - q^(i+1))`. -/
def qPoch (q : R) (j : ℕ) : R := ∏ i ∈ range j, (1 - q ^ (i + 1))

lemma aeval_qfact (q : R) (j : ℕ) : aeval q (qfact j) = qPoch q j := by
  simp [qfact, qPoch, map_prod]

lemma qBinom_succ_succ (q : R) (m k : ℕ) :
    qBinom q (m + 1) (k + 1) = qBinom q m k + q ^ (k + 1) * qBinom q m (k + 1) := by
  simp [qBinom, gauss_succ_succ]

@[simp] lemma qBinom_zero_right (q : R) (n : ℕ) : qBinom q n 0 = 1 := by simp [qBinom]

lemma qBinom_eq_zero_of_lt (q : R) {n k : ℕ} (h : n < k) : qBinom q n k = 0 := by
  simp [qBinom, gauss_eq_zero_of_lt n k h]

lemma qBinom_self (q : R) (n : ℕ) : qBinom q n n = 1 := by simp [qBinom, gauss_self]

/-- Product formula in any commutative ring: `[n, k]_q (q;q)_k (q;q)_(n-k) = (q;q)_n`. -/
theorem qBinom_mul_qPoch (q : R) {n k : ℕ} (h : k ≤ n) :
    qBinom q n k * qPoch q k * qPoch q (n - k) = qPoch q n := by
  have := congrArg (aeval q) (gauss_mul_qfact n k h)
  simpa [map_mul, aeval_qfact, qBinom] using this

/-- Divisibility form: `(q;q)_k (q;q)_(n-k) ∣ (q;q)_n` in `R`. -/
theorem qPoch_mul_dvd (q : R) {n k : ℕ} (h : k ≤ n) : qPoch q k * qPoch q (n - k) ∣ qPoch q n :=
  ⟨qBinom q n k, by rw [← qBinom_mul_qPoch q h]; ring⟩

end Eval

/-! ### Size bound for real arguments -/

/-- `|[n, k]_q| ≤ C(n, k) · M^(k (n - k))` with `M = max 1 |q|`. -/
theorem abs_qBinom_le (q : ℝ) :
    ∀ n k : ℕ, |qBinom q n k| ≤ (n.choose k : ℝ) * (max 1 |q|) ^ (k * (n - k))
  | n, 0 => by simp
  | 0, k + 1 => by simp [qBinom_eq_zero_of_lt q (Nat.succ_pos k)]
  | m + 1, k + 1 => by
    set M := max 1 |q| with hM
    have hM1 : 1 ≤ M := le_max_left _ _
    have hqM : |q| ≤ M := le_max_right _ _
    have h1 := abs_qBinom_le q m k
    have h2 := abs_qBinom_le q m (k + 1)
    rw [qBinom_succ_succ, Nat.choose_succ_succ, show m + 1 - (k + 1) = m - k by omega]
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
    calc |qBinom q m k + q ^ (k + 1) * qBinom q m (k + 1)|
        ≤ |qBinom q m k| + |q ^ (k + 1)| * |qBinom q m (k + 1)| := by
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

`section7` assembles the ledger: if for all `n` with `good n`
* `u_n S - v_n = δ_n Λ_n` and `σ(u_n) S - σ(v_n) = σ(δ_n) Λ'_n` (F1/YL, Lemma 5.1/5.2; `u, v, δ : ℕ → ZPhi`),
* `δ_n ≠ 0`, `Λ_n ≠ 0` (YM1 (NV) / YA positivity); all hypotheses only for `good n`, with `good` unbounded,
* `|Λ_n| ≤ KL CL^n φ^(aL n² + bL n)`, `|Λ'_n| ≤ KC CC^n φ^(aC n² + bC n)`,
  `|N(δ_n)| ≤ KN CN^n φ^(aN n² + bN n - f n)` (YM1 Section 6; integer exponents, `zpow`),
* `aL + aC + aN ≤ 0` (the `φ^{n²}` cancellation) and `f` superlinear (the arithmetic saving:
  `f n = M²`, `M = ⌊(n-2)/5⌋ + 1` for S1, `superlinear_S1`; or `L(L-1)`, `L = ⌊(n+2)/4⌋`, `superlinear_window`),
then `S` is irrational.  Polynomial factors such as `n + 1` are absorbed into `C^n` (`n + 1 ≤ 2^n`).
-/

namespace OMA.YF2.Final

open OMA.YF2.Golden Real Filter
open scoped goldenRatio

/-- `f n / n → ∞` in the form used here. -/
def Superlinear (f : ℕ → ℕ) : Prop := ∀ k : ℕ, ∃ N, ∀ n ≥ N, k * n ≤ f n

/-- A superlinear exponent beats every exponential: eventually `K C^n < φ^(f n)`. -/
theorem final_limit_gen (K C : ℝ) (hC : 0 ≤ C) {f : ℕ → ℕ} (hf : Superlinear f) :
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
  have hCn : C ^ n ≤ (C + 1) ^ n := pow_le_pow_left₀ hC (by linarith) n
  have hpos : 0 < (C + 1) ^ n := pow_pos hC1 n
  calc K * C ^ n ≤ |K| * C ^ n := mul_le_mul_of_nonneg_right (le_abs_self K) (pow_nonneg hC n)
    _ ≤ |K| * (C + 1) ^ n := mul_le_mul_of_nonneg_left hCn (abs_nonneg K)
    _ < 2 ^ n * (C + 1) ^ n := mul_lt_mul_of_pos_right hK hpos
    _ = (2 * (C + 1)) ^ n := (mul_pow 2 (C + 1) n).symm
    _ ≤ φ ^ (f n) := hpow

/-- YM1's window saving `L (L - 1)`, `L = ⌊(n+2)/4⌋`, is superlinear. -/
theorem superlinear_window : Superlinear (fun n => ((n + 2) / 4) * ((n + 2) / 4 - 1)) := by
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
theorem superlinear_S1 : Superlinear (fun n => ((n - 2) / 5 + 1) ^ 2) := by
  intro k
  refine ⟨5 * (6 * k + 1) + 2, fun n hn => ?_⟩
  simp only
  set M := (n - 2) / 5 + 1 with hM
  have hMn : n ≤ 5 * M + 1 := by omega
  have hMk : 6 * k + 1 ≤ M := by omega
  nlinarith

/-- Monotonicity: a pointwise larger exponent is superlinear too. -/
theorem Superlinear.mono {f g : ℕ → ℕ} (hf : Superlinear f) (hfg : ∀ n, f n ≤ g n) :
    Superlinear g := fun k => by
  obtain ⟨N, hN⟩ := hf k
  exact ⟨N, fun n hn => (hN n hn).trans (hfg n)⟩

/-- Exponent bookkeeping: with `a ≤ 0`, `φ^(a n² + b n - f n) ≤ (φ^|b|)^n / φ^(f n)`. -/
lemma zpow_ledger_le (a b : ℤ) (ha : a ≤ 0) (n f : ℕ) :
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
theorem section7 {S : ℝ} (u v δ : ℕ → ZPhi) (Λ Λ' : ℕ → ℝ) (good : ℕ → Prop)
    (hgood : ∀ N : ℕ, ∃ n ≥ N, good n)
    (hre : ∀ n, good n → toReal (u n) * S - toReal (v n) = toReal (δ n) * Λ n)
    (hco : ∀ n, good n → conjReal (u n) * S - conjReal (v n) = conjReal (δ n) * Λ' n)
    (hδ : ∀ n, good n → toReal (δ n) ≠ 0) (hΛ : ∀ n, good n → Λ n ≠ 0)
    (KL CL KC CC KN CN : ℝ) (aL bL aC bC aN bN : ℤ) (f : ℕ → ℕ)
    (hCL : 0 ≤ CL) (hCC : 0 ≤ CC) (hCN : 0 ≤ CN)
    (hL : ∀ n, good n → |Λ n| ≤ KL * CL ^ n * φ ^ (aL * (n : ℤ) ^ 2 + bL * n))
    (hC : ∀ n, good n → |Λ' n| ≤ KC * CC ^ n * φ ^ (aC * (n : ℤ) ^ 2 + bC * n))
    (hN : ∀ n, good n → |(norm (δ n) : ℝ)| ≤ KN * CN ^ n * φ ^ (aN * (n : ℤ) ^ 2 + bN * n - f n))
    (hquad : aL + aC + aN ≤ 0) (hf : Superlinear f) :
    Irrational S := by
  refine irrational_of_zphi_forms u v (fun Cc hCc => ?_)
  set B : ℕ := (bL + bC + bN).natAbs
  set Cb : ℝ := CL * CC * CN * φ ^ B with hCb
  have hCb0 : 0 ≤ Cb := by positivity
  obtain ⟨N, hN0⟩ := eventually_atTop.mp (final_limit_gen (Cc * |KL * KC * KN|) Cb hCb0 hf)
  obtain ⟨n, hnN, hn⟩ := hgood N
  have hlim := hN0 n hnN
  refine ⟨n, ?_, ?_⟩
  · rw [hre n hn]; exact mul_ne_zero (hδ n hn) (hΛ n hn)
  · rw [hre n hn, hco n hn, abs_mul, abs_mul]
    have hφpos : (0 : ℝ) < φ := goldenRatio_pos
    have hφ0 : φ ≠ 0 := goldenRatio_ne_zero
    have hnorm : |toReal (δ n)| * |conjReal (δ n)| = |(norm (δ n) : ℝ)| := (abs_norm_real _).symm
    have hL' := hL n hn
    have hC' := hC n hn
    have hN' := hN n hn
    -- product of the three bounds
    have hprod : |(norm (δ n) : ℝ)| * |Λ n| * |Λ' n| ≤
        (KN * CN ^ n * φ ^ (aN * (n : ℤ) ^ 2 + bN * n - f n)) *
          (KL * CL ^ n * φ ^ (aL * (n : ℤ) ^ 2 + bL * n)) *
            (KC * CC ^ n * φ ^ (aC * (n : ℤ) ^ 2 + bC * n)) := by
      have e1 := mul_le_mul hN' hL' (abs_nonneg _) ((abs_nonneg _).trans hN')
      exact mul_le_mul e1 hC' (abs_nonneg _)
        (mul_nonneg ((abs_nonneg _).trans hN') ((abs_nonneg _).trans hL'))
    have hexp : φ ^ (aN * (n : ℤ) ^ 2 + bN * n - f n) * φ ^ (aL * (n : ℤ) ^ 2 + bL * n) *
        φ ^ (aC * (n : ℤ) ^ 2 + bC * n) =
        φ ^ ((aL + aC + aN) * (n : ℤ) ^ 2 + (bL + bC + bN) * n - f n) := by
      rw [← zpow_add₀ hφ0, ← zpow_add₀ hφ0]; congr 1; ring
    have hled := zpow_ledger_le (aL + aC + aN) (bL + bC + bN) hquad n (f n)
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
    have hlt : Cc * (|KL * KC * KN| * (Cb ^ n / φ ^ (f n))) < 1 := by
      rw [← mul_div_assoc, ← mul_div_assoc, div_lt_one hfpos, ← mul_assoc]; exact hlim
    calc Cc * (|toReal (δ n)| * |Λ n|) * (|conjReal (δ n)| * |Λ' n|)
        = Cc * (|(norm (δ n) : ℝ)| * |Λ n| * |Λ' n|) := by rw [← hnorm]; ring
      _ ≤ Cc * (|KL * KC * KN| * (Cb ^ n / φ ^ (f n))) := by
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

* `bZ n i := (-1)^(n-i) qZ^(e_i) [n,i]_qZ ∏_{l<n} lam (n+1+l-i)`: YM1's weight `b_i` (ym1/proof.md (3.1)) in YF2's `ZPhi`, with
  YF2's `xZ = φ - 1 = 1/φ`, `qZ = -(1-φ)^2 = ψ/φ`, `lam l = 1 - xZ qZ^l`, YF2's `qBinom`, F1's `expo`.
* `toReal_bZ`     : `toReal (bZ n i) = Pade.bw φ⁻¹ (ψ/φ) n i`          (F1's real side)
* `conjReal_bZ`   : `conjReal (bZ n i) = Pade.bw (-φ) (-φ^2) n i`     (F1's conjugate side; note `-φ^2 = φ/ψ`, `neg_sq_eq_div`)
-/

open Finset Real
open scoped goldenRatio

namespace OMA.YL.GDvd

open OMA.YF2.Golden OMA.YF2.Gauss OMA.YL

lemma xZ_pow_mul_phi_pow (k : ℕ) : xZ ^ k * phi ^ k = 1 := by
  rw [← mul_pow, mul_comm, phi_mul_xZ, one_pow]

/-- YM1's weight `b_i` in `ℤ[φ]`. -/
noncomputable def bZ (n i : ℕ) : ZPhi :=
  (-1) ^ (n - i) * qZ ^ OMA.P_oeis_a228040.Pade.expo n i * qBinom qZ n i *
    ∏ l ∈ range n, lam (n + 1 + l - i)

/-! ### Bridge to F1's generic weights `Pade.bw x q n i` -/

section Bridge

open OMA.P_oeis_a228040

/-- Image of `qPoch` under a ring hom to a field. -/
lemma map_qPoch {K : Type*} [Field K] (f : ZPhi →+* K) (j : ℕ) :
    f (qPoch qZ j) = Pade.qpoch (f qZ) j := by
  simp [qPoch, Pade.qpoch, map_prod]

/-- Image of `bZ` under a ring hom `f : ℤ[φ] → K`, given that the `q`-Pochhammers do not vanish. -/
lemma map_bZ {K : Type*} [Field K] (f : ZPhi →+* K) (n i : ℕ) (hi : i ≤ n)
    (hpoch : ∀ j, Pade.qpoch (f qZ) j ≠ 0) :
    f (bZ n i) = Pade.bw (f xZ) (f qZ) n i := by
  have hq : f (qBinom qZ n i) = Pade.qbin (f qZ) n i := by
    have h := congrArg f (qBinom_mul_qPoch qZ hi)
    rw [map_mul, map_mul, map_qPoch, map_qPoch, map_qPoch] at h
    unfold Pade.qbin
    rw [eq_div_iff (mul_ne_zero (hpoch i) (hpoch (n - i))), ← h]; ring
  unfold bZ Pade.bw
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_neg, map_one, hq, map_prod]
  congr 1
  refine prod_congr rfl (fun l _ => ?_)
  unfold lam Pade.lam
  rw [map_sub, map_one, map_mul, map_pow]
  congr 2
  rw [show ((n + 1 + l : ℕ) : ℤ) - i = ((n + 1 + l - i : ℕ) : ℤ) by omega, zpow_natCast]

lemma qpoch_ne_zero_of_abs_ne_one {q : ℝ} (hq : |q| ≠ 1) (j : ℕ) : Pade.qpoch q j ≠ 0 := by
  unfold Pade.qpoch
  refine prod_ne_zero_iff.mpr fun k _ => sub_ne_zero.mpr fun h => ?_
  have h1 : |q| ^ (k + 1) = 1 := by rw [← abs_pow, ← h, abs_one]
  exact hq ((pow_eq_one_iff_of_nonneg (abs_nonneg q) (by omega)).mp h1)

/-- F1's real side: `toReal (b_i) = bw φ⁻¹ (ψ/φ) n i`. -/
theorem toReal_bZ (n i : ℕ) (hi : i ≤ n) :
    toReal (bZ n i) = Pade.bw φ⁻¹ (ψ / φ) n i := by
  have h := map_bZ toRealHom n i hi (fun j => by
    change Pade.qpoch (toReal qZ) j ≠ 0
    rw [toReal_qZ]
    refine qpoch_ne_zero_of_abs_ne_one ?_ j
    rw [abs_div, abs_of_pos goldenRatio_pos]
    have h1 : |ψ| < 1 := abs_goldenConj_lt_one
    have h2 : 1 < φ := one_lt_goldenRatio
    intro h3
    rw [div_eq_one_iff_eq goldenRatio_pos.ne'] at h3
    linarith)
  change toReal (bZ n i) = Pade.bw (toReal xZ) (toReal qZ) n i at h
  rwa [toReal_xZ, toReal_qZ] at h

/-- F1's conjugate side: `conjReal (b_i) = bw (-φ) (-φ^2) n i`. -/
theorem conjReal_bZ (n i : ℕ) (hi : i ≤ n) :
    conjReal (bZ n i) = Pade.bw (-φ) (-φ ^ 2) n i := by
  have h := map_bZ conjRealHom n i hi (fun j => by
    change Pade.qpoch (conjReal qZ) j ≠ 0
    rw [conjReal_qZ]
    refine qpoch_ne_zero_of_abs_ne_one ?_ j
    rw [abs_neg, abs_of_pos (pow_pos goldenRatio_pos 2)]
    have h2 : 1 < φ := one_lt_goldenRatio
    nlinarith)
  change conjReal (bZ n i) = Pade.bw (conjReal xZ) (conjReal qZ) n i at h
  rwa [conjReal_xZ, conjReal_qZ] at h

/-- `-φ^2 = φ/ψ`, to match F1's stated conjugate parameters. -/
lemma neg_sq_eq_div : -φ ^ 2 = φ / ψ := by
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

* `V_dvd_V_five_mul` : `V_k ∣ V_{5k}` for odd `k` (`x - e ∣ x^5 - e^5`, `e^5 = e`, `ε_{5k} = ε_k`).
* `Xp n := ∏_{r0 ≤ r ≤ n} V_{2r+1}`, `r0 = (n-2)/5 + 1`;  `V_dvd_Xp` : `V_{2r+1} ∣ Xp n` for every `r ≤ n` (chain `r ↦ 5r+2`).
* Integrality (Lemma 5.1): explicit `uZ vZ δZ : ℤ[φ]` and, for every ring hom `f : ℤ[φ] →+* ℝ` (with nonvanishing hypotheses),
  `f uZ = f δZ * (Q(ρ_f) Aφ_f)`, `f vZ = f δZ * (Q(ρ_f) Aφ_f H + P(ρ_f))`  (`map_uZ`, `map_vZ`, `map_forms`).
* `toReal_forms` / `conjReal_forms` : the specialisations in exactly the shape of F1's `linear_form` (real side) and YM1's (C5)
  (conjugate side, with `-φ^2` for `φ/ψ`, see `GDvd.neg_sq_eq_div`):
    toReal uZ * (H + Sn) - toReal vZ = toReal δZ * (Qp tt pp n ρ * ((Acoef a b * φ^n) * Sn) - Pp tt pp n ρ),   ρ = rho a b n.
-/

open Finset Real
open scoped goldenRatio

namespace OMA.YL.S1

open OMA.YF2.Golden OMA.YF2.Gauss OMA.YL.GDvd OMA.P_oeis_a228040 OMA.P_oeis_a228040.Pade

/-! ### `V_k ∣ V_{5k}` and the chain lemma -/

lemma eps_five_mul {k : ℕ} (hk : Odd k) : eps (5 * k) = eps k := by
  obtain ⟨m, rfl⟩ := hk
  unfold eps
  rw [show (5 * (2 * m + 1) - 1) / 2 = (2 * m + 1 - 1) / 2 + 2 * (2 * m + 1) by omega, pow_add, pow_mul]
  simp

lemma eps_pow_five_int (k : ℕ) : eps k ^ 5 = eps k := by
  unfold eps
  rcases neg_one_pow_eq_or ℤ ((k - 1) / 2) with h | h <;> rw [h] <;> norm_num

lemma eps_pow_five (k : ℕ) : ((eps k : ZPhi)) ^ 5 = (eps k : ZPhi) := by
  have := congrArg (fun z : ℤ => (z : ZPhi)) (eps_pow_five_int k)
  push_cast at this
  exact this

theorem V_dvd_V_five_mul {k : ℕ} (hk : Odd k) : V k ∣ V (5 * k) := by
  unfold V
  rw [eps_five_mul hk, mul_comm 5 k, pow_mul]
  have h := sub_dvd_pow_sub_pow (phi ^ k) ((eps k : ℤ) : ZPhi) 5
  rwa [eps_pow_five k] at h

/-- `r0 = ⌊(n-2)/5⌋ + 1`. -/
def r0 (n : ℕ) : ℕ := (n - 2) / 5 + 1

/-- S1's common multiple `X = ∏_{r0 ≤ r ≤ n} V_{2r+1}`. -/
def Xp (n : ℕ) : ZPhi := ∏ r ∈ Ico (r0 n) (n + 1), V (2 * r + 1)

lemma V_one_isUnit : IsUnit (V 1) := by
  have : V 1 = xZ := by unfold V eps xZ; simp
  rw [this]
  exact ⟨⟨xZ, phi, by rw [mul_comm]; exact phi_mul_xZ, phi_mul_xZ⟩, rfl⟩

/-- **Chain lemma**: `V_{2r+1} ∣ X` for every `r ≤ n`. -/
theorem V_dvd_Xp (n : ℕ) : ∀ r, r ≤ n → V (2 * r + 1) ∣ Xp n := by
  intro r
  induction h : n - r using Nat.strong_induction_on generalizing r with
  | _ d ih =>
    intro hr
    by_cases h0 : r = 0
    · subst h0; exact V_one_isUnit.dvd
    by_cases hr0 : r0 n ≤ r
    · exact dvd_prod_of_mem _ (mem_Ico.mpr ⟨hr0, by omega⟩)
    · unfold r0 at hr0
      have h5 : 5 * r + 2 ≤ n := by omega
      have := ih (n - (5 * r + 2)) (by omega) (5 * r + 2) rfl h5
      refine dvd_trans ?_ this
      rw [show 2 * (5 * r + 2) + 1 = 5 * (2 * r + 1) by ring]
      exact V_dvd_V_five_mul (odd_two_mul_add_one r)

/-- The quotient `X / V_{2j+1}` (for `j ≤ n`; junk `0` otherwise). -/
noncomputable def Xq (n j : ℕ) : ZPhi :=
  if h : j ≤ n then Classical.choose (V_dvd_Xp n j h) else 0

lemma Xq_spec {n j : ℕ} (h : j ≤ n) : Xp n = V (2 * j + 1) * Xq n j := by
  unfold Xq; rw [dif_pos h]; exact Classical.choose_spec (V_dvd_Xp n j h)

/-! ### The elements of Lemma 5.1 -/

section Forms

variable (a b n : ℕ)

/-- `α = √5 A = b - a ψ = (b - a) + a φ`. -/
def αZ : ZPhi := (b : ZPhi) - (a : ZPhi) + (a : ZPhi) * phi
/-- `σ α = b - a φ = (b - a) + a ψ`. -/
def αcZ : ZPhi := (b : ZPhi) - (a : ZPhi) + (a : ZPhi) * (1 - phi)
/-- `√5 = 2φ - 1`. -/
def s5Z : ZPhi := 2 * phi - 1
/-- `D = ∏_{k<n} W_k`. -/
def DZ : ZPhi := ∏ k ∈ range n, (W a b k : ZPhi)
/-- `D H = ∑_{k<n} ∏_{j ≠ k} W_j`. -/
def HDZ : ZPhi := ∑ k ∈ range n, ∏ j ∈ (range n).erase k, (W a b j : ZPhi)
/-- `X p_m` in `ℤ[φ]`. -/
noncomputable def pZ (m : ℕ) : ZPhi :=
  ∑ i ∈ range (m + 1), bZ n i * phi ^ (2 * (m - i) + 1) * Xq n (m - i)

/-- `δ a / D` with `δ = √5 α^n X D` and `a = Q(ρ) A φ^n`. -/
noncomputable def u0 : ZPhi :=
  αZ a b * phi ^ n * Xp n *
    ∑ i ∈ range (n + 1), bZ n i * αcZ a b ^ i * αZ a b ^ (n - i) * qZ ^ (n * i)

noncomputable def uZ : ZPhi := u0 a b n * DZ a b n
noncomputable def vZ : ZPhi :=
  u0 a b n * HDZ a b n +
    s5Z * DZ a b n * ∑ m ∈ range (n + 1), pZ n m * αcZ a b ^ m * αZ a b ^ (n - m) * qZ ^ (n * m)
noncomputable def δZ : ZPhi := s5Z * αZ a b ^ n * Xp n * DZ a b n

lemma map_lam (f : ZPhi →+* ℝ) (j : ℕ) : f (OMA.YF2.Golden.lam j) = Pade.lam (f xZ) (f qZ) (j : ℤ) := by
  rw [OMA.YF2.Golden.lam, Pade.lam, map_sub, map_one, map_mul, map_pow, zpow_natCast]

/-- `f (X p_m) = f X * p_m` (needs `f (lam j) ≠ 0`). -/
lemma map_pZ (f : ZPhi →+* ℝ) (hlam : ∀ j, f (lam j) ≠ 0) (hpoch : ∀ j, Pade.qpoch (f qZ) j ≠ 0)
    {m : ℕ} (hm : m ≤ n) : f (pZ n m) = f (Xp n) * pw (f xZ) (f qZ) n m := by
  unfold pZ pw
  rw [map_sum, mul_sum]
  refine sum_congr rfl (fun i hi => ?_)
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hX := congrArg f (Xq_spec (show m - i ≤ n by omega))
  have hV := congrArg f (phi_pow_mul_lam (m - i))
  rw [map_mul, map_pow] at hV
  rw [map_mul] at hX
  rw [map_mul, map_mul, map_pow, map_bZ f n i (by omega) hpoch, hX, ← hV,
    show ((m : ℤ) - i) = ((m - i : ℕ) : ℤ) by omega, ← map_lam]
  field_simp [hlam (m - i)]
  try ring

variable {a b n} in
/-- `α^n ρ^i = σα^i α^(n-i) q^(n i)` for `i ≤ n`. -/
lemma alpha_rho (A Ac q : ℝ) (hA : A ≠ 0) {i : ℕ} (hi : i ≤ n) :
    A ^ n * (Ac * q ^ n / A) ^ i = Ac ^ i * A ^ (n - i) * q ^ (n * i) := by
  rw [div_pow, mul_pow, ← pow_mul,
    show A ^ n = A ^ (n - i) * A ^ i by rw [← pow_add]; congr 1; omega]
  field_simp

/-- The generic statement: for any ring hom `f` to `ℝ`, `f uZ = f δZ * Q(ρ) Aφ` and
`f vZ = f δZ * (Q(ρ) Aφ H + P(ρ))`. -/
theorem map_forms (f : ZPhi →+* ℝ) (hα : f (αZ a b) ≠ 0) (hs5 : f s5Z ≠ 0)
    (hlam : ∀ j, f (lam j) ≠ 0) (hpoch : ∀ j, Pade.qpoch (f qZ) j ≠ 0)
    (hW : ∀ k, (W a b k : ℝ) ≠ 0) :
    f (uZ a b n) = f (δZ a b n) *
        (Qp (f xZ) (f qZ) n (f (αcZ a b) * f qZ ^ n / f (αZ a b)) *
          (f (αZ a b) * f phi ^ n / f s5Z)) ∧
      f (vZ a b n) = f (δZ a b n) *
        (Qp (f xZ) (f qZ) n (f (αcZ a b) * f qZ ^ n / f (αZ a b)) *
            (f (αZ a b) * f phi ^ n / f s5Z) * ∑ k ∈ range n, (1 : ℝ) / (W a b k : ℝ) +
          Pp (f xZ) (f qZ) n (f (αcZ a b) * f qZ ^ n / f (αZ a b))) := by
  set ρ := f (αcZ a b) * f qZ ^ n / f (αZ a b) with hρ
  set H := ∑ k ∈ range n, (1 : ℝ) / (W a b k : ℝ) with hH
  have hD : f (DZ a b n) = ∏ k ∈ range n, (W a b k : ℝ) := by simp [DZ, map_prod]
  have hHD : f (HDZ a b n) = f (DZ a b n) * H := by
    rw [hD, hH, mul_sum]
    simp only [HDZ, map_sum, map_prod, map_natCast]
    refine sum_congr rfl (fun k hk => ?_)
    rw [← prod_erase_mul _ _ hk]
    field_simp [hW k]
  have hQsum : f (αZ a b) ^ n * Qp (f xZ) (f qZ) n ρ =
      ∑ i ∈ range (n + 1), f (bZ n i) * f (αcZ a b) ^ i * f (αZ a b) ^ (n - i) * f qZ ^ (n * i) := by
    unfold Qp; rw [mul_sum]
    refine sum_congr rfl (fun i hi => ?_)
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [map_bZ f n i hi' hpoch, mul_left_comm, hρ, alpha_rho _ _ _ hα hi']
    ring
  have hPsum : f (αZ a b) ^ n * Pp (f xZ) (f qZ) n ρ * f (Xp n) =
      ∑ m ∈ range (n + 1), f (pZ n m) * f (αcZ a b) ^ m * f (αZ a b) ^ (n - m) * f qZ ^ (n * m) := by
    unfold Pp; rw [mul_sum, sum_mul]
    refine sum_congr rfl (fun m hm => ?_)
    have hm' : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
    rw [map_pZ n f hlam hpoch hm', hρ]
    have := alpha_rho (n := n) (f (αZ a b)) (f (αcZ a b)) (f qZ) hα hm'
    calc f (αZ a b) ^ n * (pw (f xZ) (f qZ) n m * (f (αcZ a b) * f qZ ^ n / f (αZ a b)) ^ m) * f (Xp n)
        = f (Xp n) * pw (f xZ) (f qZ) n m *
            (f (αZ a b) ^ n * (f (αcZ a b) * f qZ ^ n / f (αZ a b)) ^ m) := by ring
      _ = _ := by rw [this]; ring
  have hu : f (uZ a b n) = f (δZ a b n) * (Qp (f xZ) (f qZ) n ρ * (f (αZ a b) * f phi ^ n / f s5Z)) := by
    have e1 : f (uZ a b n) = f (αZ a b) * f phi ^ n * f (Xp n) *
        (f (αZ a b) ^ n * Qp (f xZ) (f qZ) n ρ) * f (DZ a b n) := by
      rw [hQsum]; simp [uZ, u0, map_mul, map_pow, map_sum]
    rw [e1]
    simp only [δZ, map_mul, map_pow]
    field_simp
    try ring
  refine ⟨hu, ?_⟩
  have e2 : f (vZ a b n) = f (u0 a b n) * f (HDZ a b n) +
      f s5Z * f (DZ a b n) * (f (αZ a b) ^ n * Pp (f xZ) (f qZ) n ρ * f (Xp n)) := by
    rw [hPsum]; simp [vZ, map_mul, map_add, map_sum, map_pow]
  have hu0 : f (u0 a b n) * f (DZ a b n) = f (uZ a b n) := by simp [uZ, map_mul]
  rw [e2, hHD, ← mul_assoc, hu0, hu]
  simp only [δZ, map_mul, map_pow]
  ring

/-- The form identity for any `Sn` (later `Sn = ∑' m, 1/W (n+m)`, so `H + Sn = S`). -/
theorem map_forms_linear (f : ZPhi →+* ℝ) (hα : f (αZ a b) ≠ 0) (hs5 : f s5Z ≠ 0)
    (hlam : ∀ j, f (lam j) ≠ 0) (hpoch : ∀ j, Pade.qpoch (f qZ) j ≠ 0)
    (hW : ∀ k, (W a b k : ℝ) ≠ 0) (Sn : ℝ) :
    f (uZ a b n) * (∑ k ∈ range n, (1 : ℝ) / (W a b k : ℝ) + Sn) - f (vZ a b n) =
      f (δZ a b n) * (Qp (f xZ) (f qZ) n (f (αcZ a b) * f qZ ^ n / f (αZ a b)) *
          ((f (αZ a b) * f phi ^ n / f s5Z) * Sn) -
        Pp (f xZ) (f qZ) n (f (αcZ a b) * f qZ ^ n / f (αZ a b))) := by
  obtain ⟨hu, hv⟩ := map_forms a b n f hα hs5 hlam hpoch hW
  rw [hu, hv]; ring

/-! ### Specialisations -/

lemma toReal_nat (k : ℕ) : toReal (k : ZPhi) = k := map_natCast toRealHom k
lemma conjReal_nat (k : ℕ) : conjReal (k : ZPhi) = k := map_natCast conjRealHom k
lemma toReal_two : toReal (2 : ZPhi) = 2 := map_ofNat toRealHom 2
lemma conjReal_two : conjReal (2 : ZPhi) = 2 := map_ofNat conjRealHom 2

lemma toReal_αZ : toReal (αZ a b) = (b : ℝ) - a * ψ := by
  have h := goldenRatio_add_goldenConj
  rw [αZ, toReal_add, toReal_sub, toReal_mul, toReal_nat, toReal_nat, toReal_phi]
  linear_combination (a : ℝ) * h

lemma toReal_αcZ : toReal (αcZ a b) = (b : ℝ) - a * φ := by
  rw [αcZ, toReal_add, toReal_sub, toReal_mul, toReal_sub, toReal_one, toReal_nat, toReal_nat, toReal_phi]
  ring

lemma conjReal_αZ : conjReal (αZ a b) = (b : ℝ) - a * φ := by
  have h := goldenRatio_add_goldenConj
  rw [αZ, conjReal_add, conjReal_sub, conjReal_mul, conjReal_nat, conjReal_nat, conjReal_phi]
  linear_combination (a : ℝ) * h

lemma conjReal_αcZ : conjReal (αcZ a b) = (b : ℝ) - a * ψ := by
  have h := goldenRatio_add_goldenConj
  rw [αcZ, conjReal_add, conjReal_sub, conjReal_mul, conjReal_sub, conjReal_one, conjReal_nat, conjReal_nat,
    conjReal_phi]
  linear_combination (-(a : ℝ)) * h

lemma toReal_s5Z : toReal s5Z = √5 := by
  rw [s5Z, toReal_sub, toReal_mul, toReal_two, toReal_phi, toReal_one, goldenRatio]; ring

lemma conjReal_s5Z : conjReal s5Z = -√5 := by
  rw [s5Z, conjReal_sub, conjReal_mul, conjReal_two, conjReal_phi, conjReal_one, goldenConj]; ring

lemma qpoch_ne_zero_of_abs_ne_one' {q : ℝ} (hq : |q| ≠ 1) (j : ℕ) : Pade.qpoch q j ≠ 0 :=
  qpoch_ne_zero_of_abs_ne_one hq j

lemma conj_lam_ne_zero (j : ℕ) : conjReal (lam j) ≠ 0 := by
  rw [conjReal_lam]
  intro h
  have h1 : |(-φ) * (-φ ^ 2) ^ j| = φ ^ (2 * j + 1) := by
    rw [abs_mul, abs_pow, abs_neg, abs_neg, abs_of_pos goldenRatio_pos,
      abs_of_pos (pow_pos goldenRatio_pos 2), ← pow_mul]; ring
  have h2 : (-φ) * (-φ ^ 2) ^ j = 1 := by linarith
  rw [h2, abs_one] at h1
  have : 1 < φ ^ (2 * j + 1) := one_lt_pow₀ one_lt_goldenRatio (by omega)
  linarith

/-- **Real side**, in the shape of F1's `linear_form`. -/
theorem toReal_forms (ha : 1 ≤ a) (hb : 1 ≤ b) (Sn : ℝ) :
    toReal (uZ a b n) * (∑ k ∈ range n, (1 : ℝ) / (W a b k : ℝ) + Sn) - toReal (vZ a b n) =
      toReal (δZ a b n) * (Qp tt pp n (rho a b n) * ((Acoef a b * φ ^ n) * Sn) - Pp tt pp n (rho a b n)) := by
  have hψ : ψ < 0 := goldenConj_neg
  have hαpos : 0 < (b : ℝ) - a * ψ := by
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    nlinarith
  have h := map_forms_linear a b n toRealHom
    (by change toReal (αZ a b) ≠ 0; rw [toReal_αZ]; exact hαpos.ne')
    (by change toReal s5Z ≠ 0; rw [toReal_s5Z]; positivity)
    (fun j => lam_toReal_ne_zero j)
    (fun j => by
      change Pade.qpoch (toReal qZ) j ≠ 0
      rw [toReal_qZ]
      refine qpoch_ne_zero_of_abs_ne_one ?_ j
      rw [abs_div, abs_of_pos goldenRatio_pos]
      have h1 : |ψ| < 1 := abs_goldenConj_lt_one
      have h2 : 1 < φ := one_lt_goldenRatio
      intro h3
      rw [div_eq_one_iff_eq goldenRatio_pos.ne'] at h3
      linarith)
    (fun k => by exact_mod_cast (W_pos ha hb k).ne') Sn
  change toReal (uZ a b n) * _ - toReal (vZ a b n) =
    toReal (δZ a b n) * (Qp (toReal xZ) (toReal qZ) n (toReal (αcZ a b) * toReal qZ ^ n / toReal (αZ a b)) *
      ((toReal (αZ a b) * toReal phi ^ n / toReal s5Z) * Sn) -
      Pp (toReal xZ) (toReal qZ) n (toReal (αcZ a b) * toReal qZ ^ n / toReal (αZ a b))) at h
  have hρ : toReal (αcZ a b) * toReal qZ ^ n / toReal (αZ a b) = rho a b n := by
    rw [toReal_αcZ, toReal_qZ, toReal_αZ, rho, Bcoef, Acoef, div_pow]
    field_simp
    try ring
  have hA : toReal (αZ a b) * toReal phi ^ n / toReal s5Z = Acoef a b * φ ^ n := by
    rw [toReal_αZ, toReal_phi, toReal_s5Z, Acoef]; ring
  rw [hρ, hA, toReal_xZ, toReal_qZ] at h
  simpa [tt, pp] using h

/-- **Conjugate side** (YM1 (C5) shape): `w = σρ`, `Bs = σ(A φ^n) = Bcoef ψ^n`, base `(-φ, -φ^2)`. -/
theorem conjReal_forms (ha : 1 ≤ a) (hb : 1 ≤ b) (Sn : ℝ) :
    conjReal (uZ a b n) * (∑ k ∈ range n, (1 : ℝ) / (W a b k : ℝ) + Sn) - conjReal (vZ a b n) =
      conjReal (δZ a b n) *
        (Qp (-φ) (-φ ^ 2) n (((b : ℝ) - a * ψ) * (-φ ^ 2) ^ n / ((b : ℝ) - a * φ)) * ((Bcoef a b * ψ ^ n) * Sn) -
          Pp (-φ) (-φ ^ 2) n (((b : ℝ) - a * ψ) * (-φ ^ 2) ^ n / ((b : ℝ) - a * φ))) := by
  have hne : (b : ℝ) - a * φ ≠ 0 := by
    intro h
    have hirr := goldenRatio_irrational.natCast_mul (show a ≠ 0 by omega)
    exact hirr.ne_nat b (by linarith)
  have h := map_forms_linear a b n conjRealHom
    (by change conjReal (αZ a b) ≠ 0; rw [conjReal_αZ]; exact hne)
    (by change conjReal s5Z ≠ 0; rw [conjReal_s5Z]; simp)
    (fun j => conj_lam_ne_zero j)
    (fun j => by
      change Pade.qpoch (conjReal qZ) j ≠ 0
      rw [conjReal_qZ]
      refine qpoch_ne_zero_of_abs_ne_one ?_ j
      rw [abs_neg, abs_of_pos (pow_pos goldenRatio_pos 2)]
      have h2 : 1 < φ := one_lt_goldenRatio
      nlinarith)
    (fun k => by exact_mod_cast (W_pos ha hb k).ne') Sn
  change conjReal (uZ a b n) * _ - conjReal (vZ a b n) =
    conjReal (δZ a b n) * (Qp (conjReal xZ) (conjReal qZ) n
        (conjReal (αcZ a b) * conjReal qZ ^ n / conjReal (αZ a b)) *
      ((conjReal (αZ a b) * conjReal phi ^ n / conjReal s5Z) * Sn) -
      Pp (conjReal xZ) (conjReal qZ) n (conjReal (αcZ a b) * conjReal qZ ^ n / conjReal (αZ a b))) at h
  have hA : conjReal (αZ a b) * conjReal phi ^ n / conjReal s5Z = Bcoef a b * ψ ^ n := by
    rw [conjReal_αZ, conjReal_phi, conjReal_s5Z, Bcoef]; field_simp; ring
  rw [hA, conjReal_xZ, conjReal_qZ, conjReal_αcZ, conjReal_αZ] at h
  exact h

end Forms

end OMA.YL.S1

end

section
-- from Final.lean
/-
Wythoff campaign / F1 / Final.lean : assembly.  `irrational_seeds`: for seeds 1 ≤ a ≤ b, ∑ 1/W a b k is
irrational (YF2's section7 fed with YL's forms uZ, vZ, δZ, F1's linear form and YM1's bounds).
-/

open Finset Real Filter
open scoped goldenRatio

namespace OMA.Final

open OMA.P_oeis_a228040 OMA.P_oeis_a228040.Pade OMA.YF2.Golden OMA.YL.S1 OMA.YM1

section Seeds

variable {a b : ℕ}

lemma sqrt5_pos' : (0 : ℝ) < √5 := by positivity

lemma Bcoef_ne_zero (ha : 1 ≤ a) : Bcoef a b ≠ 0 := by
  unfold Bcoef
  intro h
  have h1 : (a : ℝ) * φ - b = 0 := by
    rcases div_eq_zero_iff.mp h with h | h
    · exact h
    · exact absurd h sqrt5_pos'.ne'
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have : φ = ((b / a : ℚ) : ℝ) := by push_cast; rw [eq_div_iff ha']; linarith
  exact goldenRatio_irrational ⟨_, this.symm⟩

/-- `|aφ - b| ≤ b - aψ` (YM1 Lemma 2.1, `|B| ≤ A`) when `a ≤ b`. -/
lemma abs_B_num_le (hab : a ≤ b) : |(a : ℝ) * φ - b| ≤ (b : ℝ) - a * ψ := by
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hs : φ + ψ = 1 := goldenRatio_add_goldenConj
  rw [abs_le]
  constructor
  · nlinarith [goldenConj_neg, goldenRatio_pos]
  · nlinarith [goldenConj_neg, goldenRatio_pos]

lemma abs_Bcoef_le (hab : a ≤ b) : |Bcoef a b| ≤ Acoef a b := by
  unfold Bcoef Acoef
  rw [abs_div, abs_of_pos sqrt5_pos']
  exact div_le_div_of_nonneg_right (abs_B_num_le hab) sqrt5_pos'.le

lemma abs_rho_le (ha : 1 ≤ a) (hab : a ≤ b) (n : ℕ) : |rho a b n| ≤ φ⁻¹ ^ (2 * n) := by
  unfold rho
  have hA := Acoef_pos a b ha
  rw [abs_div, abs_neg, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hA, abs_of_pos goldenRatio_pos,
    abs_psi, div_le_iff₀ (by positivity)]
  have h1 := abs_Bcoef_le hab
  have e : φ⁻¹ ^ (2 * n) * (Acoef a b * φ ^ n) = Acoef a b * φ⁻¹ ^ n := by
    rw [pow_mul, sq, mul_pow, ← mul_assoc, mul_comm _ (Acoef a b), mul_assoc, mul_assoc, ← mul_pow,
      inv_mul_cancel₀ goldenRatio_ne_zero, one_pow, mul_one]
  rw [e]
  exact mul_le_mul_of_nonneg_right h1 (pow_nonneg phi_inv_pos.le n)

lemma rho_succ (n : ℕ) : rho a b (n + 1) = rho a b n * (ψ / φ) := by
  unfold rho
  have hφ := goldenRatio_ne_zero
  rw [pow_succ, pow_succ]
  by_cases hA : Acoef a b = 0
  · simp [hA]
  · field_simp

lemma rho_ne_zero (ha : 1 ≤ a) (n : ℕ) : rho a b n ≠ 0 := by
  unfold rho
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (Bcoef_ne_zero ha) (pow_ne_zero _ goldenConj_ne_zero)))
    (mul_ne_zero (Acoef_pos a b ha).ne' (pow_ne_zero _ goldenRatio_ne_zero))

/-- For every `N` there is `n ≥ N` with `ρ_n > 0`. -/
lemma exists_rho_pos (ha : 1 ≤ a) (N : ℕ) : ∃ n ≥ N, 0 < rho a b n := by
  rcases lt_or_gt_of_ne (rho_ne_zero (b := b) ha N) with h | h
  · refine ⟨N + 1, by omega, ?_⟩
    rw [rho_succ]
    have : ψ / φ < 0 := div_neg_of_neg_of_pos goldenConj_neg goldenRatio_pos
    nlinarith
  · exact ⟨N, le_refl N, h⟩

end Seeds

section Forms

variable (a b : ℕ)

/-- The real linear form `Λ_n = Q(ρ)(A_n S_n) - P(ρ)`. -/
noncomputable def Lam (n : ℕ) : ℝ :=
  Qp tt pp n (rho a b n) * ((Acoef a b * φ ^ n) * ∑' m : ℕ, (1 : ℝ) / (W a b (n + m) : ℝ)) -
    Pp tt pp n (rho a b n)

lemma S_split (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) :
    ∑' k : ℕ, (1 : ℝ) / (W a b k : ℝ) =
      ∑ k ∈ range n, (1 : ℝ) / (W a b k : ℝ) + ∑' m : ℕ, (1 : ℝ) / (W a b (n + m) : ℝ) := by
  rw [← (summable_inv_W a b ha hb).sum_add_tsum_nat_add n]
  congr 1
  refine tsum_congr fun m => ?_
  rw [add_comm m n]

lemma hre (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) :
    toReal (uZ a b n) * (∑' k : ℕ, (1 : ℝ) / (W a b k : ℝ)) - toReal (vZ a b n) =
      toReal (δZ a b n) * Lam a b n := by
  rw [S_split a b ha hb n, toReal_forms a b n ha hb]
  rfl

lemma Lam_eq_tsum (ha : 1 ≤ a) (n : ℕ) (hρ : |rho a b n| < 1) :
    Lam a b n = ∑' j, realTerm n (rho a b n) j := by
  have h := linear_form a b ha n hρ
  unfold Lam
  rw [← h.tsum_eq]
  rfl

end Forms

section Conj

variable (a b : ℕ)

/-- The conjugate point `w = σ ρ`. -/
noncomputable def wc (n : ℕ) : ℝ := ((b : ℝ) - a * ψ) * (-φ ^ 2) ^ n / ((b : ℝ) - a * φ)

/-- The conjugate linear form `Λ'_n`. -/
noncomputable def Lamc (n : ℕ) : ℝ :=
  Qp (-φ) (-φ ^ 2) n (wc a b n) * ((Bcoef a b * ψ ^ n) * ∑' m : ℕ, (1 : ℝ) / (W a b (n + m) : ℝ)) -
    Pp (-φ) (-φ ^ 2) n (wc a b n)

lemma hco (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) :
    conjReal (uZ a b n) * (∑' k : ℕ, (1 : ℝ) / (W a b k : ℝ)) - conjReal (vZ a b n) =
      conjReal (δZ a b n) * Lamc a b n := by
  rw [S_split a b ha hb n, conjReal_forms a b n ha hb]
  rfl

lemma tail_nonneg (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) :
    0 ≤ ∑' m : ℕ, (1 : ℝ) / (W a b (n + m) : ℝ) :=
  tsum_nonneg fun m => by have := W_pos ha hb (n + m); positivity

lemma tail_le (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) :
    ∑' m : ℕ, (1 : ℝ) / (W a b (n + m) : ℝ) ≤ ∑' k : ℕ, (1 : ℝ) / (W a b k : ℝ) := by
  rw [S_split a b ha hb n]
  have : 0 ≤ ∑ k ∈ range n, (1 : ℝ) / (W a b k : ℝ) :=
    Finset.sum_nonneg fun k _ => by have := W_pos ha hb k; positivity
  linarith

/-- The constant `Cc = (b - aψ)/|b - aφ| ≥ 1`. -/
noncomputable def Cc : ℝ := ((b : ℝ) - a * ψ) / |(b : ℝ) - a * φ|

lemma one_le_Cc (ha : 1 ≤ a) (hab : a ≤ b) : 1 ≤ Cc a b := by
  unfold Cc
  have hne : (b : ℝ) - a * φ ≠ 0 := by
    intro h; apply Bcoef_ne_zero (b := b) ha; unfold Bcoef; rw [show (a : ℝ) * φ - b = -((b : ℝ) - a * φ) by ring, h]
    simp
  have hpos : 0 < |(b : ℝ) - a * φ| := abs_pos.mpr hne
  rw [le_div_iff₀ hpos, one_mul, abs_sub_comm]
  exact abs_B_num_le hab

lemma abs_wc (ha : 1 ≤ a) (n : ℕ) : |wc a b n| = φ ^ (2 * n) * Cc a b := by
  unfold wc Cc
  have hbpos : 0 < (b : ℝ) - a * ψ := by
    have : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have h2 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    nlinarith [goldenConj_neg]
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_of_pos hbpos, abs_of_pos (by positivity : (0 : ℝ) < φ ^ 2),
    ← pow_mul]
  ring

lemma Lamc_eq (n : ℕ) :
    Lamc a b n = QsC n (wc a b n) * (Bcoef a b * ψ ^ n) * (∑' m : ℕ, (1 : ℝ) / (W a b (n + m) : ℝ)) -
      PsC n (wc a b n) := by
  unfold Lamc QsC PsC Qp Pp pw
  rw [OMA.YL.GDvd.neg_sq_eq_div]
  ring

lemma hC (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≤ b) (n : ℕ) :
    |Lamc a b n| ≤ (φ ^ 4 * (|Bcoef a b| * (∑' k : ℕ, (1 : ℝ) / (W a b k : ℝ)) + 2)) * (16 * Cc a b) ^ n *
      φ ^ ((5 : ℤ) * (n : ℤ) ^ 2 + 5 * (n : ℤ)) := by
  rw [Lamc_eq]
  have hw : |wc a b n| ≤ φ ^ (2 * (n + 0)) * Cc a b := by rw [abs_wc a b ha, add_zero]
  have h := conj_form_bound_zpow n 0 (wc a b n) (Cc a b) (Bcoef a b * ψ ^ n)
    (∑' m : ℕ, (1 : ℝ) / (W a b (n + m) : ℝ)) (one_le_Cc a b ha hab) hw
  refine h.trans ?_
  simp only [CharP.cast_eq_zero, mul_zero, add_zero]
  have hS := tail_nonneg a b ha hb n
  have hS' := tail_le a b ha hb n
  have hBs : |Bcoef a b * ψ ^ n| ≤ |Bcoef a b| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_goldenConj_pow_le_one n)
  have hK : φ ^ 4 * (|Bcoef a b * ψ ^ n| * |∑' m : ℕ, (1 : ℝ) / (W a b (n + m) : ℝ)| + 2) ≤
      φ ^ 4 * (|Bcoef a b| * (∑' k : ℕ, (1 : ℝ) / (W a b k : ℝ)) + 2) := by
    rw [abs_of_nonneg hS]
    gcongr
  have hpos : 0 ≤ (16 * Cc a b) ^ n * φ ^ ((5 : ℤ) * (n : ℤ) ^ 2 + 5 * (n : ℤ)) := by
    have := one_le_Cc a b ha hab
    positivity
  calc φ ^ 4 * (|Bcoef a b * ψ ^ n| * |∑' m : ℕ, (1 : ℝ) / (W a b (n + m) : ℝ)| + 2) * (16 * Cc a b) ^ n *
        φ ^ ((5 : ℤ) * (n : ℤ) ^ 2 + 5 * (n : ℤ))
      = (φ ^ 4 * (|Bcoef a b * ψ ^ n| * |∑' m : ℕ, (1 : ℝ) / (W a b (n + m) : ℝ)| + 2)) *
        ((16 * Cc a b) ^ n * φ ^ ((5 : ℤ) * (n : ℤ) ^ 2 + 5 * (n : ℤ))) := by ring
    _ ≤ (φ ^ 4 * (|Bcoef a b| * (∑' k : ℕ, (1 : ℝ) / (W a b k : ℝ)) + 2)) *
        ((16 * Cc a b) ^ n * φ ^ ((5 : ℤ) * (n : ℤ) ^ 2 + 5 * (n : ℤ))) :=
          mul_le_mul_of_nonneg_right hK hpos
    _ = _ := by ring

end Conj

section Norm

variable (a b : ℕ)

/-- `D = ∏_{k<n} W_k` (real). -/
noncomputable def Dr (n : ℕ) : ℝ := ∏ k ∈ range n, (W a b k : ℝ)

lemma toReal_DZ (n : ℕ) : toReal (DZ a b n) = Dr a b n := by
  unfold DZ Dr
  rw [show toReal (∏ k ∈ range n, (W a b k : ZPhi)) = toRealHom (∏ k ∈ range n, (W a b k : ZPhi)) from rfl,
    map_prod]
  exact Finset.prod_congr rfl fun k _ => map_natCast toRealHom _

lemma conjReal_DZ (n : ℕ) : conjReal (DZ a b n) = Dr a b n := by
  unfold DZ Dr
  rw [show conjReal (∏ k ∈ range n, (W a b k : ZPhi)) =
      conjRealHom (∏ k ∈ range n, (W a b k : ZPhi)) from rfl, map_prod]
  exact Finset.prod_congr rfl fun k _ => map_natCast conjRealHom _

lemma Dr_nonneg (n : ℕ) : 0 ≤ Dr a b n := Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _

lemma W_le (k : ℕ) : (W a b k : ℝ) ≤ Acoef a b * φ ^ k + |Bcoef a b| := by
  rw [W_binet0]
  have : Bcoef a b * ψ ^ k ≤ |Bcoef a b| := by
    calc Bcoef a b * ψ ^ k ≤ |Bcoef a b * ψ ^ k| := le_abs_self _
      _ = |Bcoef a b| * |ψ ^ k| := abs_mul _ _
      _ ≤ |Bcoef a b| := mul_le_of_le_one_right (abs_nonneg _) (abs_goldenConj_pow_le_one k)
  linarith

lemma Dr_le (ha : 1 ≤ a) (n : ℕ) :
    Dr a b n ≤ (Acoef a b + |Bcoef a b|) ^ n * φ ^ (n * (n - 1) / 2) := by
  refine le_trans ?_ (D_bound (Acoef a b) (Bcoef a b) (Acoef_pos a b ha).le n)
  exact prod_range_le n _ _ (fun i _ => Nat.cast_nonneg _) (fun i _ => W_le a b i)

lemma Xp_norm (n : ℕ) : |toReal (Xp n)| * |conjReal (Xp n)| ≤ 2 ^ (n + 1) * φ ^ ((n + 1) ^ 2 - r0 n ^ 2) := by
  rw [← abs_norm_real]
  have h1 : ((|norm (Xp n)| : ℤ) : ℝ) ≤ ∏ r ∈ Ico (r0 n) (n + 1), (φ ^ (2 * r + 1) + 1) :=
    abs_norm_prod_V_le _
  have h2 := X_norm_bound n (r0 n) (by unfold r0; omega)
  rw [Int.cast_abs] at h1
  exact h1.trans h2

/-- The multiplier `M = |N(α)|`. -/
noncomputable def Mu : ℝ := |((b : ℝ) - a * ψ) * ((b : ℝ) - a * φ)|

lemma hN (ha : 1 ≤ a) (n : ℕ) :
    |(norm (δZ a b n) : ℝ)| ≤ (10 * φ) * (2 * Mu a b * (Acoef a b + |Bcoef a b|) ^ 2) ^ n *
      φ ^ ((2 : ℤ) * (n : ℤ) ^ 2 + 1 * n - ((r0 n ^ 2 : ℕ) : ℤ)) := by
  rw [abs_norm_real]
  unfold δZ
  simp only [toReal_mul, conjReal_mul, toReal_pow, conjReal_pow, toReal_s5Z, conjReal_s5Z, toReal_αZ,
    conjReal_αZ, toReal_DZ, conjReal_DZ]
  have hX := Xp_norm n
  have hD := Dr_le a b ha n
  have hD0 := Dr_nonneg a b n
  set D := Dr a b n
  set X1 := toReal (Xp n)
  set X2 := conjReal (Xp n)
  have hM : |(b : ℝ) - a * ψ| ^ n * |(b : ℝ) - a * φ| ^ n = Mu a b ^ n := by
    unfold Mu; rw [← mul_pow, abs_mul]
  have key : |√5 * ((b : ℝ) - a * ψ) ^ n * X1 * D| * |-√5 * ((b : ℝ) - a * φ) ^ n * X2 * D| =
      5 * Mu a b ^ n * (|X1| * |X2|) * D ^ 2 := by
    rw [← hM]
    simp only [abs_mul, abs_pow, abs_neg, abs_of_nonneg hD0, abs_of_pos sqrt5_pos']
    have h5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
    linear_combination (|(b : ℝ) - a * ψ| ^ n * |X1| * D * (|(b : ℝ) - a * φ| ^ n * |X2| * D)) * h5
  rw [key]
  -- exponent bookkeeping
  have hD2 : D ^ 2 ≤ ((Acoef a b + |Bcoef a b|) ^ n * φ ^ (n * (n - 1) / 2)) ^ 2 :=
    pow_le_pow_left₀ hD0 hD 2
  have hr0 : r0 n ≤ n + 1 := by unfold r0; omega
  have hexp : φ ^ ((n + 1) ^ 2 - r0 n ^ 2) * (φ ^ (n * (n - 1) / 2)) ^ 2 =
      φ * φ ^ ((2 : ℤ) * (n : ℤ) ^ 2 + 1 * n - ((r0 n ^ 2 : ℕ) : ℤ)) := by
    rw [← pow_mul, ← pow_add, ← zpow_natCast, ← zpow_one_add₀ goldenRatio_ne_zero]
    congr 1
    have h2 : n * (n - 1) / 2 * 2 = n * (n - 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))
    have h3 : r0 n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left hr0 2
    rw [Nat.cast_add, Nat.cast_sub h3, h2]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; push_cast; ring
    · rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  have hMpos : 0 ≤ Mu a b := abs_nonneg _
  have hXpos : 0 ≤ |X1| * |X2| := by positivity
  calc 5 * Mu a b ^ n * (|X1| * |X2|) * D ^ 2
      ≤ 5 * Mu a b ^ n * (2 ^ (n + 1) * φ ^ ((n + 1) ^ 2 - r0 n ^ 2)) *
          ((Acoef a b + |Bcoef a b|) ^ n * φ ^ (n * (n - 1) / 2)) ^ 2 := by
        gcongr
    _ = 5 * 2 * (2 ^ n * Mu a b ^ n * ((Acoef a b + |Bcoef a b|) ^ n) ^ 2) *
          (φ ^ ((n + 1) ^ 2 - r0 n ^ 2) * (φ ^ (n * (n - 1) / 2)) ^ 2) := by ring
    _ = (10 * φ) * (2 * Mu a b * (Acoef a b + |Bcoef a b|) ^ 2) ^ n *
          φ ^ ((2 : ℤ) * (n : ℤ) ^ 2 + 1 * n - ((r0 n ^ 2 : ℕ) : ℤ)) := by
        rw [hexp]; generalize Acoef a b + |Bcoef a b| = E; ring

lemma hδ (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) : toReal (δZ a b n) ≠ 0 := by
  unfold δZ
  simp only [toReal_mul, toReal_pow, toReal_s5Z, toReal_αZ, toReal_DZ]
  have h1 : (0 : ℝ) < (b : ℝ) - a * ψ := by
    have : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have h2 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    nlinarith [goldenConj_neg]
  have h2 : toReal (Xp n) ≠ 0 := by
    unfold Xp
    rw [show toReal (∏ r ∈ Ico (r0 n) (n + 1), V (2 * r + 1)) =
        toRealHom (∏ r ∈ Ico (r0 n) (n + 1), V (2 * r + 1)) from rfl, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun r _ => V_toReal_ne_zero ⟨r, rfl⟩
  have h3 : Dr a b n ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => by have := W_pos ha hb k; positivity
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero sqrt5_pos'.ne' (pow_ne_zero _ h1.ne')) h2) h3

end Norm

section Close

lemma rho_small (ha : 1 ≤ a) (hab : a ≤ b) (n : ℕ) (hn : 1 ≤ n) : |rho a b n| ≤ 1 / 2 := by
  refine (abs_rho_le ha hab n).trans ?_
  exact (pow_le_pow_of_le_one phi_inv_pos.le phi_inv_le_one (by omega)).trans phi_inv_sq_le_half

/-- **General claim.**  For seeds `1 ≤ a ≤ b`, `∑ 1/W_k(a,b)` is irrational. -/
theorem irrational_seeds (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    Irrational (∑' k : ℕ, (1 : ℝ) / (W a b k : ℝ)) := by
  have hb : 1 ≤ b := ha.trans hab
  refine OMA.YF2.Final.section7 (uZ a b) (vZ a b) (δZ a b) (Lam a b) (Lamc a b)
    (fun n => 1 ≤ n ∧ 0 < rho a b n) ?_ (fun n _ => hre a b ha hb n) (fun n _ => hco a b ha hb n)
    (fun n _ => hδ a b ha hb n) ?_
    (2 * φ ^ 2) 4 (φ ^ 4 * (|Bcoef a b| * (∑' k : ℕ, (1 : ℝ) / (W a b k : ℝ)) + 2)) (16 * Cc a b)
    (10 * φ) (2 * Mu a b * (Acoef a b + |Bcoef a b|) ^ 2) (-7) (-2) 5 5 2 1 (fun n => r0 n ^ 2)
    (by norm_num) (by have := one_le_Cc a b ha hab; positivity)
    (by unfold Mu; positivity) ?_ (fun n _ => hC a b ha hb hab n) (fun n _ => hN a b ha n)
    (by norm_num) ?_
  · intro N
    obtain ⟨n, hn, hρ⟩ := exists_rho_pos (b := b) ha (N + 1)
    exact ⟨n, by omega, by omega, hρ⟩
  · rintro n ⟨hn, hρ⟩
    have h2 := rho_small ha hab n hn
    rw [Lam_eq_tsum a b ha n (by linarith)]
    exact real_tail_ne_zero n _ hρ ((le_abs_self _).trans h2)
  · rintro n ⟨hn, -⟩
    have h2 := rho_small ha hab n hn
    rw [Lam_eq_tsum a b ha n (by linarith)]
    exact real_form_bound n n le_rfl hn _ (abs_rho_le ha hab n)
  · exact OMA.YF2.Final.superlinear_S1

/-- **GeneralClaim.**  Every Fibonacci-type `V : ℕ → ℕ` with `1 ≤ V 0 ≤ V 1` has irrational `∑ 1 / V k`. -/
theorem generalClaim (V : ℕ → ℕ) (hV : ∀ k, V (k + 2) = V k + V (k + 1)) (h0 : 1 ≤ V 0)
    (h01 : V 0 ≤ V 1) : Irrational (∑' k : ℕ, (1 : ℝ) / (V k : ℝ)) := by
  have hW : V = W (V 0) (V 1) := by
    funext k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      match k, ih with
      | 0, _ => rfl
      | 1, _ => rfl
      | k + 2, ih => rw [hV, W, ← ih k (by omega), ← ih (k + 1) (by omega)]
  rw [hW]
  exact irrational_seeds _ _ h0 h01

/-- Floors used by the real-floor statements. -/
lemma one_le_floor_mul_phi {m : ℕ} (hm : 1 ≤ m) : 1 ≤ ⌊(m : ℝ) * Real.goldenRatio⌋₊ := by
  apply Nat.le_floor
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 := Real.one_lt_goldenRatio
  push_cast
  nlinarith

lemma floor_mul_phi_le_sq (m : ℕ) :
    ⌊(m : ℝ) * Real.goldenRatio⌋₊ ≤ ⌊(m : ℝ) * Real.goldenRatio ^ 2⌋₊ := by
  apply Nat.floor_le_floor
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
  rw [Real.goldenRatio_sq]
  linarith

end Close

end OMA.Final

end

section
-- from W41.lean
namespace OMA.Wrap41

open OMA.S_oeis_a228041

theorem body : ∀ n : ℕ, 1 ≤ n → Irrational (∑' k : ℕ, (1 : ℝ) / (wy n k : ℝ)) := fun n hn =>
  OMA.Final.generalClaim (wy n) (fun _ => rfl)
    (OMA.Final.one_le_floor_mul_phi (OMA.Final.one_le_floor_mul_phi hn)) (OMA.Final.floor_mul_phi_le_sq _)

end OMA.Wrap41

-- Step proof (proverF2r for @YevhenDiachenko0): the copied root theorem covers every n >= 1.
theorem OMA.solution : OMA.R_oeis_a228041_R1.H3 := fun n hn =>
  OMA.Wrap41.body n (by rcases hn with h | h <;> omega)

end
