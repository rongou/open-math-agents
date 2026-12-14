import OMAStatements.S_mo_436469
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.NumberTheory.Transcendental.Liouville.Residual
import Mathlib.Tactic.Order

-- Credit: @diam5752 (mathematical argument and Lean proof)
-- Source: https://github.com/diam5752/open-math-agents/blob/f74e5313dac3b3944202a81765a5d7855dfb2897/proofs/mo-436469.lean
-- Adapted to use the definitions from the statement and omit auxiliary results.

open OMA.S_mo_436469 (HasApproximants HasCommonApproximants testLinear)

namespace MO436469

open Polynomial Finset

/-- A finite real interval, partitioned into equal half-open subintervals. -/
private theorem close_pair {α : Type*} [Fintype α]
    (f : α → ℝ) (N : ℕ) (hN : 0 < N) (L : ℝ) (hL : 0 < L)
    (hf : ∀ x, 0 ≤ f x ∧ f x < L)
    (hcard : N < Fintype.card α) :
    ∃ x y : α, x ≠ y ∧ |f x - f y| < L / N := by
  classical
  let g (x : α) : ℝ := f x * N / L
  have hg0 (x : α) : 0 ≤ g x := by
    dsimp [g]
    have := (hf x).1
    positivity
  have hgN (x : α) : g x < N := by
    dsimp [g]
    apply (div_lt_iff₀ hL).2
    have hn : (0 : ℝ) < N := by exact_mod_cast hN
    nlinarith [(hf x).2]
  have hfloor0 (x : α) : 0 ≤ ⌊g x⌋ := Int.floor_nonneg.mpr (hg0 x)
  have hfloorN (x : α) : ⌊g x⌋ < (N : ℤ) := by
    apply Int.floor_lt.mpr
    exact_mod_cast hgN x
  let bin (x : α) : Fin N := ⟨(⌊g x⌋).toNat, by
    have := hfloor0 x
    have := hfloorN x
    omega⟩
  obtain ⟨x, y, hxy, hbin⟩ := Fintype.exists_ne_map_eq_of_card_lt bin (by simpa using hcard)
  refine ⟨x, y, hxy, ?_⟩
  have hval : (⌊g x⌋).toNat = (⌊g y⌋).toNat := congrArg Fin.val hbin
  have hfloor : ⌊g x⌋ = ⌊g y⌋ := by
    have := hfloor0 x
    have := hfloor0 y
    omega
  have hgap := Int.abs_sub_lt_one_of_floor_eq_floor hfloor
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hscale : |g x - g y| = |f x - f y| * N / L := by
    dsimp [g]
    rw [← sub_div, ← sub_mul, abs_div, abs_mul, abs_of_pos hn, abs_of_pos hL]
  rw [hscale] at hgap
  apply (lt_div_iff₀ hn).2
  exact (div_lt_one hL).mp hgap

private noncomputable def boxPolynomial (k B : ℕ) (c : Fin (k + 1) → Fin (B + 1)) : Polynomial ℤ :=
  Polynomial.ofFn (k + 1) (fun i => (c i).val)

private theorem boxPolynomial_injective (k B : ℕ) :
    Function.Injective (boxPolynomial k B) := by
  intro c d h
  have h' := (Polynomial.injective_ofFn (k + 1)) h
  funext i
  apply Fin.ext
  have hi := congrFun h' i
  exact_mod_cast hi

private theorem boxPolynomial_eval (a : ℝ) (k B : ℕ)
    (c : Fin (k + 1) → Fin (B + 1)) :
    aeval a (boxPolynomial k B c) = ∑ i : Fin (k + 1), ((c i).val : ℝ) * a ^ i.val := by
  simp [boxPolynomial, Polynomial.ofFn_eq_sum_monomial]

/-- The finite geometric sum used in the coefficient-box estimate. -/
def powerSum (a : ℝ) (k : ℕ) : ℝ := ∑ i : Fin (k + 1), |a| ^ i.val

theorem powerSum_pos (a : ℝ) (k : ℕ) : 0 < powerSum a k := by
  unfold powerSum
  apply Finset.sum_pos'
  · intro i hi
    positivity
  · exact ⟨0, Finset.mem_univ _, by simp⟩

private theorem boxPolynomial_eval_bound (a : ℝ) (k B : ℕ)
    (c : Fin (k + 1) → Fin (B + 1)) :
    |aeval a (boxPolynomial k B c)| ≤ (B : ℝ) * powerSum a k := by
  rw [boxPolynomial_eval, powerSum, Finset.mul_sum]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
  apply mul_le_mul_of_nonneg_right
  · exact_mod_cast Nat.le_of_lt_succ (c i).isLt
  · positivity

/-- Integer-polynomial Dirichlet approximation, with an explicit coefficient box. -/
theorem exists_box_polynomial (a : ℝ) (ha : Transcendental ℤ a)
    (k B : ℕ) (hB : 1 ≤ B) :
    ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ k ∧
      (∀ l : ℕ, |(p.coeff l : ℝ)| ≤ B) ∧
      0 < |aeval a p| ∧ |aeval a p| ≤ 4 * powerSum a k / (B : ℝ) ^ k := by
  classical
  let R : ℝ := (B : ℝ) * powerSum a k
  have hB0 : 0 < B := by omega
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB0
  have hS : 0 < powerSum a k := powerSum_pos a k
  have hR : 0 < R := mul_pos hBr hS
  let f (c : Fin (k + 1) → Fin (B + 1)) : ℝ :=
    aeval a (boxPolynomial k B c) + R
  have hf (c : Fin (k + 1) → Fin (B + 1)) : 0 ≤ f c ∧ f c < 4 * R := by
    have hc := boxPolynomial_eval_bound a k B c
    change |aeval a (boxPolynomial k B c)| ≤ R at hc
    rcases abs_le.mp hc with ⟨hl, hu⟩
    dsimp [f]
    constructor <;> linarith
  have hcard : B ^ (k + 1) < Fintype.card (Fin (k + 1) → Fin (B + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_lt_pow_left (Nat.lt_succ_self B) (Nat.succ_ne_zero k)
  obtain ⟨c, d, hcd, hgap⟩ := close_pair f (B ^ (k + 1))
    (pow_pos hB0 _) (4 * R) (by positivity) hf hcard
  let p := boxPolynomial k B c - boxPolynomial k B d
  have hp : p ≠ 0 := by
    intro hp0
    apply hcd
    apply boxPolynomial_injective k B
    exact sub_eq_zero.mp hp0
  have hdeg : p.natDegree ≤ k := by
    apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le
    · exact Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (by omega) _)
    · exact Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (by omega) _)
  have heval : aeval a p ≠ 0 := by
    intro h
    exact hp ((transcendental_iff.mp ha) p h)
  refine ⟨p, hp, hdeg, ?_, abs_pos.mpr heval, ?_⟩
  · intro l
    by_cases hl : l < k + 1
    · have hc : ((c ⟨l, hl⟩).val : ℝ) ≤ B := by
        exact_mod_cast Nat.le_of_lt_succ (c ⟨l, hl⟩).isLt
      have hd : ((d ⟨l, hl⟩).val : ℝ) ≤ B := by
        exact_mod_cast Nat.le_of_lt_succ (d ⟨l, hl⟩).isLt
      simp only [p, Polynomial.coeff_sub, boxPolynomial,
        Polynomial.ofFn_coeff_eq_val_of_lt _ hl, Int.cast_sub, Int.cast_natCast]
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (c ⟨l, hl⟩).val,
        Nat.cast_nonneg (α := ℝ) (d ⟨l, hl⟩).val]
    · have hl' : k + 1 ≤ l := by omega
      simp [p, boxPolynomial, Polynomial.ofFn_coeff_eq_zero_of_ge _ hl']
  · have hleft : |f c - f d| = |aeval a p| := by
      simp [f, p, map_sub]
    rw [hleft] at hgap
    have hright : 4 * R / (B ^ (k + 1) : ℕ) =
        4 * powerSum a k / (B : ℝ) ^ k := by
      push_cast
      dsimp [R]
      rw [pow_succ]
      field_simp [ne_of_gt hBr]
    exact (hright ▸ hgap).le

private theorem transcendental_ne_zero (a : ℝ) (ha : Transcendental ℤ a) : a ≠ 0 := by
  intro h
  have hX : aeval a (X : Polynomial ℤ) = 0 := by simpa using h
  exact Polynomial.X_ne_zero ((transcendental_iff.mp ha) X hX)

/-- Padding with a power of `X` gives the exact degree required in the question. -/
theorem exists_exact_degree_polynomial (a : ℝ) (ha : Transcendental ℤ a)
    (k B : ℕ) (hB : 1 ≤ B) :
    ∃ p : Polynomial ℤ, p.natDegree = k ∧
      (∀ l : ℕ, |(p.coeff l : ℝ)| ≤ B) ∧
      0 < |aeval a p| ∧
      |aeval a p| ≤ 4 * powerSum a k * (max 1 |a|) ^ k / (B : ℝ) ^ k := by
  obtain ⟨q, hq, hdeg, hcoeff, hpos, hsmall⟩ := exists_box_polynomial a ha k B hB
  let d := k - q.natDegree
  let p := q * X ^ d
  have ha0 : a ≠ 0 := transcendental_ne_zero a ha
  have heval : aeval a p = aeval a q * a ^ d := by simp [p]
  have hpow : |a| ^ d ≤ (max 1 |a|) ^ k := by
    calc
      |a| ^ d ≤ (max 1 |a|) ^ d :=
        pow_le_pow_left₀ (abs_nonneg a) (le_max_right 1 |a|) d
      _ ≤ (max 1 |a|) ^ k :=
        pow_le_pow_right₀ (le_max_left 1 |a|) (Nat.sub_le _ _)
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · simp [p, d, Polynomial.natDegree_mul_X_pow _ hq, Nat.add_sub_of_le hdeg]
  · intro l
    simp only [p, Polynomial.coeff_mul_X_pow']
    split_ifs
    · exact hcoeff _
    · simp
  · rw [heval, abs_mul, abs_pow]
    exact mul_pos hpos (pow_pos (abs_pos.mpr ha0) _)
  · rw [heval, abs_mul, abs_pow]
    calc
      |aeval a q| * |a| ^ d ≤
          (4 * powerSum a k / (B : ℝ) ^ k) * (max 1 |a|) ^ k := by
        apply mul_le_mul hsmall hpow
        · positivity
        · exact div_nonneg (by have := powerSum_pos a k; positivity) (by positivity)
      _ = 4 * powerSum a k * (max 1 |a|) ^ k / (B : ℝ) ^ k := by ring

theorem norm_aeval_ofReal (a : ℝ) (p : Polynomial ℤ) :
    ‖aeval (a : ℂ) p‖ = |aeval a p| := by
  change ‖aeval (Complex.ofRealHom.toIntAlgHom a) p‖ = _
  rw [Polynomial.aeval_algHom_apply]
  exact Complex.norm_real _

/-- Every transcendental real number satisfies the exact complex-valued hypotheses. -/
theorem real_transcendental_hasApproximants (a : ℝ) (ha : Transcendental ℤ a) :
    HasApproximants (a : ℂ) := by
  have ha0 : a ≠ 0 := transcendental_ne_zero a ha
  have habs : 0 < |a| := abs_pos.mpr ha0
  intro k hk
  let C := 4 * powerSum a k * (max 1 |a|) ^ k
  let V := max 1 C / |a|
  have hC : 0 < C := by
    dsimp [C]
    have := powerSum_pos a k
    have : 0 < max 1 |a| := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  have hV : 0 < V := div_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) habs
  have hbase : V * |a| = max 1 C := by
    dsimp [V]
    exact div_mul_cancel₀ _ (ne_of_gt habs)
  refine ⟨1, V, by norm_num, hV, ?_⟩
  intro n hn
  have hB : 1 ≤ n ^ n := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  obtain ⟨p, hdeg, hcoeff, hpos, hsmall⟩ := exists_exact_degree_polynomial a ha k (n ^ n) hB
  have hconst : C ≤ (V * |a|) ^ (n * k) := by
    rw [hbase]
    apply (le_max_right 1 C).trans
    simpa using pow_le_pow_right₀ (le_max_left 1 C)
      (show 1 ≤ n * k from Nat.mul_pos hn (by omega))
  have hden : ((n ^ n : ℕ) : ℝ) ^ k = (n : ℝ) ^ (k * n) := by
    rw [Nat.cast_pow, ← pow_mul, Nat.mul_comm]
  refine ⟨p, hdeg, ?_, ?_, ?_⟩
  · rwa [norm_aeval_ofReal]
  · rw [norm_aeval_ofReal, Complex.norm_real]
    change |aeval a p| ≤ (V * |a|) ^ (n * k) / (n : ℝ) ^ (k * n)
    change |aeval a p| ≤ C / ((n ^ n : ℕ) : ℝ) ^ k at hsmall
    rw [hden] at hsmall
    exact hsmall.trans (div_le_div_of_nonneg_right hconst (by positivity))
  · intro l
    simpa using hcoeff l

private theorem powerSum_le (a : ℝ) (ha : |a| ≤ 1) (k : ℕ) :
    powerSum a k ≤ k + 1 := by
  calc
    powerSum a k ≤ ∑ _i : Fin (k + 1), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      exact pow_le_one₀ (abs_nonneg a) ha
    _ = k + 1 := by simp

private theorem four_mul_succ_le_pow (k : ℕ) (hk : 2 ≤ k) :
    (4 : ℝ) * (k + 1) ≤ 4 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      rw [pow_succ]
      push_cast
      have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith

/-- Uniform constants `U = 1`, `V = 8` on the fixed interval `[1/2,1]`. -/
theorem real_transcendental_uniform_approximation (a : ℝ) (ha : Transcendental ℤ a)
    (ha0 : (1 : ℝ) / 2 ≤ a) (ha1 : a ≤ 1) :
    ∀ k : ℕ, 1 < k → ∀ n : ℕ, 0 < n → ∃ p : Polynomial ℤ,
      p.natDegree = k ∧
      0 < ‖aeval (a : ℂ) p‖ ∧
      ‖aeval (a : ℂ) p‖ ≤ (8 * ‖(a : ℂ)‖) ^ (n * k) / (n : ℝ) ^ (k * n) ∧
      ∀ l : ℕ, |(p.coeff l : ℝ)| ≤ (n : ℝ) ^ n := by
  intro k hk n hn
  have han : 0 ≤ a := by linarith
  have habs : |a| ≤ 1 := by rwa [abs_of_nonneg han]
  have hmax : max 1 |a| = 1 := max_eq_left habs
  have hB : 1 ≤ n ^ n := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  obtain ⟨p, hdeg, hcoeff, hpos, hsmall⟩ := exists_exact_degree_polynomial a ha k (n ^ n) hB
  have hconst : 4 * powerSum a k * max 1 |a| ^ k ≤ (8 * |a|) ^ (n * k) := by
    rw [hmax, one_pow, mul_one]
    calc
      4 * powerSum a k ≤ 4 * (k + 1) := by linarith [powerSum_le a habs k]
      _ ≤ 4 ^ k := four_mul_succ_le_pow k (by omega)
      _ ≤ (8 * |a|) ^ k := by
        apply pow_le_pow_left₀ (by norm_num)
        rw [abs_of_nonneg han]
        linarith
      _ ≤ (8 * |a|) ^ (n * k) := by
        apply pow_le_pow_right₀
        · rw [abs_of_nonneg han]
          linarith
        · nlinarith
  have hden : ((n ^ n : ℕ) : ℝ) ^ k = (n : ℝ) ^ (k * n) := by
    rw [Nat.cast_pow, ← pow_mul, Nat.mul_comm]
  refine ⟨p, hdeg, ?_, ?_, ?_⟩
  · rwa [norm_aeval_ofReal]
  · rw [norm_aeval_ofReal, Complex.norm_real]
    rw [hden] at hsmall
    exact hsmall.trans (div_le_div_of_nonneg_right hconst (by positivity))
  · intro l
    simpa using hcoeff l

end MO436469


namespace MO436469

open Filter
open scoped Topology

/-- A fixed power of the index does not prevent `(C/n)^n` from tending to zero. -/
theorem tendsto_nat_pow_mul_div_pow (C : ℝ) (hC : 0 ≤ C) (k : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ k * (C / (n : ℝ)) ^ n) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun n : ℕ => C / (n : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_const_div_pow C 1 (by decide)
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity)
    (Filter.Eventually.mono (hdiv.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2))
      fun n hn => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg hC (Nat.cast_nonneg n)) hn n) (by positivity))
  exact tendsto_pow_const_mul_const_pow_of_lt_one k (by norm_num) (by norm_num)

theorem tendsto_div_pow (C : ℝ) (hC : 0 ≤ C) :
    Tendsto (fun n : ℕ => (C / (n : ℝ)) ^ n) atTop (𝓝 0) := by
  simpa using tendsto_nat_pow_mul_div_pow C hC 0

def heightSeq (C : ℝ) (n : ℕ) : ℝ := (C * n) ^ n

noncomputable def errorSeq (D : ℝ) (n : ℕ) : ℝ := (D / (n : ℝ) ^ 2) ^ n

theorem heightSeq_nonneg (C : ℝ) (hC : 0 ≤ C) (n : ℕ) : 0 ≤ heightSeq C n := by
  unfold heightSeq
  positivity

theorem errorSeq_nonneg (D : ℝ) (hD : 0 ≤ D) (n : ℕ) : 0 ≤ errorSeq D n := by
  unfold errorSeq
  positivity

theorem errorSeq_le (D : ℝ) (hD : 0 ≤ D) (n : ℕ) (hn : 1 ≤ n) :
    errorSeq D n ≤ (D / (n : ℝ)) ^ n := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  unfold errorSeq
  apply pow_le_pow_left₀ (by positivity)
  apply div_le_div_of_nonneg_left hD hn0
  nlinarith

theorem errorSeq_tendsto (D : ℝ) (hD : 0 ≤ D) :
    Tendsto (errorSeq D) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (errorSeq_nonneg D hD))
    ((eventually_ge_atTop 1).mono fun n hn => errorSeq_le D hD n hn)
  exact tendsto_div_pow D hD

theorem adjacent_height_error_le (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (n : ℕ) (hn : 1 ≤ n) :
    heightSeq C (n + 1) * errorSeq D n ≤
      (2 * C) * ((n : ℝ) * ((2 * C * D) / (n : ℝ)) ^ n) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hbase : C * ((n : ℝ) + 1) * (D / (n : ℝ) ^ 2) ≤
      (2 * C * D) / (n : ℝ) := by
    have hfrac : ((n : ℝ) + 1) / n ≤ 2 := by
      apply (div_le_iff₀ hn0).2
      linarith
    calc
      C * ((n : ℝ) + 1) * (D / (n : ℝ) ^ 2) =
          (C * D / n) * (((n : ℝ) + 1) / n) := by ring
      _ ≤ (C * D / n) * 2 := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = _ := by ring
  calc
    heightSeq C (n + 1) * errorSeq D n =
        (C * ((n : ℝ) + 1)) *
          (C * ((n : ℝ) + 1) * (D / (n : ℝ) ^ 2)) ^ n := by
      simp only [heightSeq, errorSeq, Nat.cast_add, Nat.cast_one, pow_succ, mul_pow]
      ring
    _ ≤ (2 * C * n) * (((2 * C * D) / (n : ℝ)) ^ n) := by
      apply mul_le_mul
      · simpa [mul_assoc, mul_comm, mul_left_comm] using
          mul_le_mul_of_nonneg_left (by linarith : (n : ℝ) + 1 ≤ 2 * n) hC
      · exact pow_le_pow_left₀ (by positivity) hbase n
      · positivity
      · positivity
    _ = _ := by ring

theorem height_adjacent_error_le (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (n : ℕ) (hn : 1 ≤ n) :
    heightSeq C n * errorSeq D (n + 1) ≤
      D * ((C * D) / (n : ℝ)) ^ n := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn10 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hbase : (C * n) * (D / ((n : ℝ) + 1) ^ 2) ≤
      (C * D) / (n : ℝ) := by
    have hfrac : (n : ℝ) / ((n : ℝ) + 1) ^ 2 ≤ 1 / n := by
      apply (div_le_div_iff₀ (sq_pos_of_pos hn10) hn0).2
      nlinarith
    calc
      (C * n) * (D / ((n : ℝ) + 1) ^ 2) =
          (C * D) * ((n : ℝ) / ((n : ℝ) + 1) ^ 2) := by ring
      _ ≤ (C * D) * (1 / n) := mul_le_mul_of_nonneg_left hfrac (mul_nonneg hC hD)
      _ = _ := by ring
  have hfactor : D / ((n : ℝ) + 1) ^ 2 ≤ D := by
    exact div_le_self hD (by nlinarith)
  calc
    heightSeq C n * errorSeq D (n + 1) =
        (D / ((n : ℝ) + 1) ^ 2) *
          ((C * n) * (D / ((n : ℝ) + 1) ^ 2)) ^ n := by
      simp only [heightSeq, errorSeq, Nat.cast_add, Nat.cast_one, pow_succ, mul_pow]
      ring
    _ ≤ D * ((C * D) / (n : ℝ)) ^ n := by
      exact mul_le_mul hfactor (pow_le_pow_left₀ (by positivity) hbase n)
        (by positivity) hD

theorem adjacent_height_error_tendsto (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    Tendsto (fun n : ℕ => heightSeq C (n + 1) * errorSeq D n +
      heightSeq C n * errorSeq D (n + 1)) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun n : ℕ => heightSeq C (n + 1) * errorSeq D n)
      atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n =>
      mul_nonneg (heightSeq_nonneg C hC _) (errorSeq_nonneg D hD _))
      ((eventually_ge_atTop 1).mono fun n hn => adjacent_height_error_le C D hC hD n hn)
    simpa using (tendsto_nat_pow_mul_div_pow (2 * C * D) (by positivity) 1).const_mul
      (2 * C)
  have h₂ : Tendsto (fun n : ℕ => heightSeq C n * errorSeq D (n + 1))
      atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n =>
      mul_nonneg (heightSeq_nonneg C hC _) (errorSeq_nonneg D hD _))
      ((eventually_ge_atTop 1).mono fun n hn => height_adjacent_error_le C D hC hD n hn)
    simpa using (tendsto_div_pow (C * D) (mul_nonneg hC hD)).const_mul D
  simpa using h₁.add h₂

end MO436469


namespace MO436469

open Filter Polynomial
open scoped Topology

theorem int_eq_zero_of_abs_cast_lt_one (b : ℤ) (h : |(b : ℝ)| < 1) : b = 0 := by
  have hb : -(1 : ℤ) < b ∧ b < 1 := by exact_mod_cast (abs_lt.mp h)
  omega

/-- At a nonreal point, the integer span of `1` and that point is discrete. -/
theorem integer_linear_small (a : ℂ) (ha : a.im ≠ 0) (b c : ℤ)
    (h : ‖(b : ℂ) * a + (c : ℂ)‖ < min 1 |a.im|) :
    (b : ℂ) * a + (c : ℂ) = 0 := by
  have him : |(b : ℝ)| * |a.im| < |a.im| := by
    calc
      |(b : ℝ)| * |a.im| = |((b : ℂ) * a + (c : ℂ)).im| := by
        simp [Complex.mul_im, abs_mul]
      _ ≤ ‖(b : ℂ) * a + (c : ℂ)‖ := Complex.abs_im_le_norm _
      _ < |a.im| := h.trans_le (min_le_right _ _)
  have hb : b = 0 := int_eq_zero_of_abs_cast_lt_one b (by
    have hpos := abs_pos.mpr ha
    nlinarith)
  have hc : c = 0 := int_eq_zero_of_abs_cast_lt_one c (by
    simpa [hb, Complex.norm_intCast] using h.trans_le (min_le_left _ _))
  simp [hb, hc]

/-- Consecutive quadratic approximants cannot approach a nonreal point this fast. -/
theorem quadratic_rigidity (a : ℂ) (ha : a.im ≠ 0)
    (q r s : ℕ → ℤ) (H e : ℕ → ℝ)
    (hH : ∀ n, 0 ≤ H n) (_he : ∀ n, 0 ≤ e n)
    (hq : ∀ n, q n ≠ 0)
    (hqb : ∀ n, |(q n : ℝ)| ≤ H n)
    (hz : ∀ n, 0 < ‖(q n : ℂ) * a ^ 2 + (r n : ℂ) * a + (s n : ℂ)‖)
    (hzb : ∀ n, ‖(q n : ℂ) * a ^ 2 + (r n : ℂ) * a + (s n : ℂ)‖ ≤ e n)
    (he0 : Tendsto e atTop (𝓝 0))
    (hcross0 : Tendsto (fun n => H (n + 1) * e n + H n * e (n + 1))
      atTop (𝓝 0)) : False := by
  let z : ℕ → ℂ := fun n => (q n : ℂ) * a ^ 2 + (r n : ℂ) * a + (s n : ℂ)
  let w : ℕ → ℂ := fun n => (q n : ℂ) * z (n + 1) - (q (n + 1) : ℂ) * z n
  have hwbound (n : ℕ) : ‖w n‖ ≤ H (n + 1) * e n + H n * e (n + 1) := by
    calc
      ‖w n‖ ≤ ‖(q n : ℂ) * z (n + 1)‖ + ‖(q (n + 1) : ℂ) * z n‖ :=
        norm_sub_le _ _
      _ = |(q n : ℝ)| * ‖z (n + 1)‖ + |(q (n + 1) : ℝ)| * ‖z n‖ := by
        simp [Complex.norm_intCast]
      _ ≤ H n * e (n + 1) + H (n + 1) * e n := by
        exact add_le_add
          (mul_le_mul (hqb n) (hzb (n + 1)) (norm_nonneg _) (hH n))
          (mul_le_mul (hqb (n + 1)) (hzb n) (norm_nonneg _) (hH (n + 1)))
      _ = _ := add_comm _ _
  have hw0 : Tendsto (fun n => ‖w n‖) atTop (𝓝 0) :=
    squeeze_zero (fun n => norm_nonneg _) hwbound hcross0
  have hsmall : ∀ᶠ n in atTop, ‖w n‖ < min 1 |a.im| :=
    hw0.eventually_lt_const (lt_min zero_lt_one (abs_pos.mpr ha))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsmall
  have hwzero (n : ℕ) (hn : N ≤ n) : w n = 0 := by
    have heq : w n = ((q n * r (n + 1) - q (n + 1) * r n : ℤ) : ℂ) * a +
        ((q n * s (n + 1) - q (n + 1) * s n : ℤ) : ℂ) := by
      simp only [w, z, Int.cast_sub, Int.cast_mul]
      ring
    rw [heq]
    apply integer_linear_small a ha
    rw [← heq]
    exact hN n hn
  have hqc (n : ℕ) : (q n : ℂ) ≠ 0 := by exact_mod_cast hq n
  have hstep (n : ℕ) (hn : N ≤ n) : z (n + 1) / (q (n + 1) : ℂ) = z n / (q n : ℂ) := by
    apply (div_eq_div_iff (hqc (n + 1)) (hqc n)).2
    have hmul := sub_eq_zero.mp (hwzero n hn)
    simpa only [w, mul_comm] using hmul
  have hratio (n : ℕ) (hn : N ≤ n) : z n / (q n : ℂ) = z N / (q N : ℂ) := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (hstep n hn).trans ih
  have hqone (n : ℕ) : (1 : ℝ) ≤ |(q n : ℝ)| := by
    by_contra hn
    exact hq n (int_eq_zero_of_abs_cast_lt_one _ (lt_of_not_ge hn))
  have hlower : 0 < ‖z N / (q N : ℂ)‖ := by
    exact norm_pos_iff.mpr (div_ne_zero (norm_pos_iff.mp (hz N)) (hqc N))
  have hevent : ∀ᶠ n in atTop, e n < ‖z N / (q N : ℂ)‖ :=
    he0.eventually_lt_const hlower
  obtain ⟨n, hnN, hne⟩ := (hevent.and (eventually_ge_atTop N)).exists
  have hbound : ‖z N / (q N : ℂ)‖ ≤ e n := by
    rw [← hratio n hne, norm_div, Complex.norm_intCast]
    exact (div_le_self (norm_nonneg _) (hqone n)).trans (hzb n)
  exact (not_lt_of_ge hbound) hnN

theorem quadratic_aeval (a : ℂ) (p : Polynomial ℤ) (hp : p.natDegree = 2) :
    aeval a p = (p.coeff 2 : ℂ) * a ^ 2 + (p.coeff 1 : ℂ) * a + (p.coeff 0 : ℂ) := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  simp [hp, Finset.sum_range_succ]
  ring

theorem im_eq_zero_of_approximants {a : ℂ} (ha : HasApproximants a) : a.im = 0 := by
  by_contra hnonreal
  obtain ⟨U, V, hU, hV, happ⟩ := ha 2 (by decide)
  have hchoose (n : ℕ) := happ (n + 1) (Nat.succ_pos n)
  choose p hp hpos hsmall hcoeff using hchoose
  let C := U ^ 2
  let D := (V * ‖a‖) ^ 2
  let H : ℕ → ℝ := fun n => heightSeq C (n + 1)
  let e : ℕ → ℝ := fun n => errorSeq D (n + 1)
  have hC : 0 ≤ C := sq_nonneg U
  have hD : 0 ≤ D := sq_nonneg _
  have hheight (n : ℕ) : H n = U ^ ((n + 1) * 2) * ((n + 1 : ℕ) : ℝ) ^ (n + 1) := by
    simp only [H, heightSeq, C, mul_pow, ← pow_mul]
    rw [Nat.mul_comm 2 (n + 1)]
  have herror (n : ℕ) : e n = (V * ‖a‖) ^ ((n + 1) * 2) /
      ((n + 1 : ℕ) : ℝ) ^ (2 * (n + 1)) := by
    simp only [e, errorSeq, D, div_pow, ← pow_mul]
    rw [Nat.mul_comm 2 (n + 1)]
  apply quadratic_rigidity a hnonreal (fun n => (p n).coeff 2)
    (fun n => (p n).coeff 1) (fun n => (p n).coeff 0) H e
  · intro n
    exact heightSeq_nonneg C hC _
  · intro n
    exact errorSeq_nonneg D hD _
  · intro n
    have hp0 : p n ≠ 0 := by
      intro hz
      have h := hp n
      simp [hz] at h
    rw [← hp n, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hp0
  · intro n
    rw [hheight]
    exact hcoeff n 2
  · intro n
    rw [← quadratic_aeval a (p n) (hp n)]
    exact hpos n
  · intro n
    rw [← quadratic_aeval a (p n) (hp n), herror]
    exact hsmall n
  · exact (errorSeq_tendsto D hD).comp (tendsto_add_atTop_nat 1)
  · exact (adjacent_height_error_tendsto C D hC hD).comp (tendsto_add_atTop_nat 1)

end MO436469


/-!
# Algebraic numbers cannot satisfy the MO 436469 hypotheses

The proof uses an integer normalization of the minimal polynomial, the product
formula for its resultant, and a coefficient bound at each of its other roots.
-/

namespace MO436469

open Polynomial
open scoped nonZeroDivisors

/-- Clear denominators of the minimal polynomial.  Every integer polynomial
whose value at `a` is nonzero has a nonzero resultant with this normalization. -/
lemma exists_integer_annihilator {a : ℂ} (ha : IsAlgebraic ℚ a) :
    ∃ F : Polynomial ℤ, F ≠ 0 ∧ aeval a F = 0 ∧
      ∀ p : Polynomial ℤ, aeval a p ≠ 0 → F.resultant p ≠ 0 := by
  have hai : IsIntegral ℚ a := isAlgebraic_iff_isIntegral.mp ha
  let m : Polynomial ℚ := minpoly ℚ a
  let F : Polynomial ℤ := IsLocalization.integerNormalization ℤ⁰ m
  have hm : m ≠ 0 := minpoly.ne_zero hai
  have hF : F ≠ 0 := by
    exact mt IsFractionRing.integerNormalization_eq_zero_iff.mp hm
  have hFa : aeval a F = 0 :=
    IsLocalization.integerNormalization_aeval_eq_zero ℤ⁰ m (minpoly.aeval ℚ a)
  refine ⟨F, hF, hFa, ?_⟩
  intro p hpa
  have hnot : ¬m ∣ p.map (algebraMap ℤ ℚ) := by
    intro h
    have he := (minpoly.dvd_iff).mp h
    exact hpa (by simpa only [aeval_map_algebraMap] using he)
  have hcop : IsCoprime m (p.map (algebraMap ℤ ℚ)) :=
    (minpoly.irreducible hai).coprime_iff_not_dvd.mpr hnot
  obtain ⟨c, hc, hFc⟩ := IsLocalization.integerNormalization_spec ℤ⁰ m
  have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
  have hcopF : IsCoprime (F.map (algebraMap ℤ ℚ))
      (p.map (algebraMap ℤ ℚ)) := by
    change IsCoprime ((IsLocalization.integerNormalization ℤ⁰ m).map _) _
    rw [hFc, ← IsScalarTower.algebraMap_smul ℚ c m, smul_eq_C_mul]
    apply (isCoprime_mul_unit_left_left ?_ _ _).mpr hcop
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
      change (c : ℚ) ≠ 0
      exact_mod_cast hc0))
  have hr := Polynomial.resultant_ne_zero _ _ hcopF
  intro hres
  apply hr
  have hIQ : Function.Injective (algebraMap ℤ ℚ) := Int.cast_injective
  simp only [natDegree_map_eq_of_injective hIQ, resultant_map_map, hres, map_zero]

/-- Evaluation at a fixed complex point is bounded linearly by a bound for
the integer coefficients. -/
lemma norm_aeval_le_coeff_bound (p : Polynomial ℤ) (z : ℂ) (k : ℕ)
    (hk : p.natDegree ≤ k) (B : ℝ)
    (hcoeff : ∀ i : ℕ, |(p.coeff i : ℝ)| ≤ B) :
    ‖aeval z p‖ ≤ B * ∑ i ∈ Finset.range (k + 1), ‖z‖ ^ i := by
  rw [aeval_eq_sum_range' (lt_of_le_of_lt hk (Nat.lt_succ_self k))]
  calc
    ‖∑ i ∈ Finset.range (k + 1), p.coeff i • z ^ i‖
        ≤ ∑ i ∈ Finset.range (k + 1), ‖p.coeff i • z ^ i‖ := norm_sum_le _ _
    _ = ∑ i ∈ Finset.range (k + 1), |(p.coeff i : ℝ)| * ‖z‖ ^ i := by
      simp [zsmul_eq_mul, norm_pow]
    _ ≤ ∑ i ∈ Finset.range (k + 1), B * ‖z‖ ^ i := by
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hcoeff i) (pow_nonneg (norm_nonneg z) i)
    _ = B * ∑ i ∈ Finset.range (k + 1), ‖z‖ ^ i := by rw [Finset.mul_sum]

/-- The product of evaluations at a fixed finite multiset of points has the
corresponding power growth in the coefficient bound. -/
lemma norm_prod_aeval_le_coeff_bound (s : Multiset ℂ) (p : Polynomial ℤ)
    (k : ℕ) (hk : p.natDegree ≤ k) (B : ℝ) (hB : 0 ≤ B)
    (hcoeff : ∀ i : ℕ, |(p.coeff i : ℝ)| ≤ B) :
    ‖(s.map (fun z => aeval z p)).prod‖ ≤
      B ^ s.card *
        (s.map (fun z => ∑ i ∈ Finset.range (k + 1), ‖z‖ ^ i)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons z s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, norm_mul,
      pow_succ]
    calc
      ‖aeval z p‖ * ‖(s.map (fun w => aeval w p)).prod‖
          ≤ (B * ∑ i ∈ Finset.range (k + 1), ‖z‖ ^ i) *
            (B ^ s.card *
              (s.map (fun w => ∑ i ∈ Finset.range (k + 1), ‖w‖ ^ i)).prod) := by
        apply mul_le_mul (norm_aeval_le_coeff_bound p z k hk B hcoeff) ih (norm_nonneg _)
        exact mul_nonneg hB (Finset.sum_nonneg fun i _ => pow_nonneg (norm_nonneg z) i)
      _ = B ^ s.card * B *
          ((∑ i ∈ Finset.range (k + 1), ‖z‖ ^ i) *
            (s.map (fun w => ∑ i ∈ Finset.range (k + 1), ‖w‖ ^ i)).prod) := by ring

/-- A fixed integer annihilator gives a polynomial-evaluation lower bound,
provided its resultant with the evaluated polynomial is nonzero. -/
lemma exists_resultant_bound (a : ℂ) (F : Polynomial ℤ) (hF : F ≠ 0)
    (hFa : aeval a F = 0) :
    ∃ D : ℕ, ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (p : Polynomial ℤ) (B : ℝ), p.natDegree = k → 0 ≤ B →
        (∀ i : ℕ, |(p.coeff i : ℝ)| ≤ B) → F.resultant p ≠ 0 →
        1 ≤ C * ‖aeval a p‖ * B ^ D := by
  classical
  let Fc : Polynomial ℂ := F.map (algebraMap ℤ ℂ)
  have hIC : Function.Injective (algebraMap ℤ ℂ) := Int.cast_injective
  have hFc : Fc ≠ 0 := (Polynomial.map_ne_zero_iff hIC).mpr hF
  have hamem : a ∈ Fc.roots := by
    rw [Polynomial.mem_roots hFc]
    simpa only [Polynomial.IsRoot, Fc, eval_map_algebraMap] using hFa
  let s := Fc.roots.erase a
  have hs : a ::ₘ s = Fc.roots := Multiset.cons_erase hamem
  refine ⟨s.card, ?_⟩
  intro k
  let T : ℂ → ℝ := fun z => ∑ i ∈ Finset.range (k + 1), ‖z‖ ^ i
  have hT (z : ℂ) : 0 ≤ T z :=
    Finset.sum_nonneg fun i _ => pow_nonneg (norm_nonneg z) i
  let A : ℝ := ‖Fc.leadingCoeff‖ ^ k * (s.map T).prod
  have hA : 0 ≤ A := by
    apply mul_nonneg (pow_nonneg (norm_nonneg _) _)
    apply Multiset.prod_nonneg
    intro r hr
    obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hr
    exact hT z
  refine ⟨A + 1, by positivity, ?_⟩
  intro p B hpk hB hcoeff hres
  have hInt : (1 : ℝ) ≤ ‖((F.resultant p : ℤ) : ℂ)‖ := by
    simpa only [Complex.norm_intCast, Int.norm_eq_abs] using
      (show (1 : ℝ) ≤ |(F.resultant p : ℝ)| by exact_mod_cast Int.one_le_abs hres)
  have hformula := Polynomial.resultant_eq_prod_eval
    Fc (p.map (algebraMap ℤ ℂ)) k
    (by simpa only [natDegree_map_eq_of_injective hIC, hpk] using (le_rfl : k ≤ k))
    (IsAlgClosed.splits Fc)
  have hformula' : ((F.resultant p : ℤ) : ℂ) =
      Fc.leadingCoeff ^ k *
        (Fc.roots.map (fun z => aeval z p)).prod := by
    have hcast : (algebraMap ℤ ℂ) (F.resultant p) = ((F.resultant p : ℤ) : ℂ) := by simp
    rw [← hcast]
    simpa only [Fc, natDegree_map_eq_of_injective hIC, ← hpk, resultant_map_map,
      eval_map_algebraMap] using hformula
  rw [hformula', ← hs, Multiset.map_cons, Multiset.prod_cons,
    norm_mul, norm_mul, norm_pow] at hInt
  have hprod := norm_prod_aeval_le_coeff_bound s p k hpk.le B hB hcoeff
  calc
    1 ≤ ‖Fc.leadingCoeff‖ ^ k *
        (‖aeval a p‖ * ‖(s.map (fun z => aeval z p)).prod‖) := hInt
    _ ≤ ‖Fc.leadingCoeff‖ ^ k *
        (‖aeval a p‖ * (B ^ s.card * (s.map T).prod)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
        (pow_nonneg (norm_nonneg _) _)
    _ = A * ‖aeval a p‖ * B ^ s.card := by dsimp [A]; ring
    _ ≤ (A + 1) * ‖aeval a p‖ * B ^ s.card := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hB _)
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- A single sufficiently large index makes the resultant estimate impossible.
This elementary estimate avoids any asymptotic or limit argument. -/
lemma exists_scale_small (D : ℕ) (C U W : ℝ) (hC : 0 < C) (hU : 0 < U)
    (hW : 0 ≤ W) :
    ∃ n : ℕ, 0 < n ∧
      C * (W ^ (n * (D + 2)) / (n : ℝ) ^ ((D + 2) * n)) *
        (U ^ (n * (D + 2)) * (n : ℝ) ^ n) ^ D < 1 := by
  let A := W ^ (D + 2) * U ^ ((D + 2) * D)
  have hA : 0 ≤ A := mul_nonneg (pow_nonneg hW _) (pow_nonneg hU.le _)
  obtain ⟨n, hn⟩ := exists_nat_gt (max A (max C 1))
  have hAn : A < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
  have hCn : C < (n : ℝ) :=
    lt_of_le_of_lt ((le_max_left C 1).trans (le_max_right A (max C 1))) hn
  have hn1 : (1 : ℝ) < n :=
    lt_of_le_of_lt ((le_max_right C 1).trans (le_max_right A (max C 1))) hn
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans hn1
  have hnNat : 0 < n := Nat.cast_pos.mp hn0
  have hnum : W ^ (n * (D + 2)) *
      (U ^ (n * (D + 2)) * (n : ℝ) ^ n) ^ D =
      A ^ n * (n : ℝ) ^ (D * n) := by
    simp only [A, mul_pow, ← pow_mul, Nat.mul_comm, Nat.mul_left_comm,
      mul_assoc]
  have hden : (n : ℝ) ^ ((D + 2) * n) =
      (n : ℝ) ^ (D * n) * (n : ℝ) ^ (2 * n) := by
    rw [Nat.add_mul, pow_add]
  have hident :
      C * (W ^ (n * (D + 2)) / (n : ℝ) ^ ((D + 2) * n)) *
          (U ^ (n * (D + 2)) * (n : ℝ) ^ n) ^ D =
        C * A ^ n / (n : ℝ) ^ (2 * n) := by
    calc
      _ = C * (W ^ (n * (D + 2)) *
          (U ^ (n * (D + 2)) * (n : ℝ) ^ n) ^ D) /
          (n : ℝ) ^ ((D + 2) * n) := by ring
      _ = C * (A ^ n * (n : ℝ) ^ (D * n)) /
          ((n : ℝ) ^ (D * n) * (n : ℝ) ^ (2 * n)) := by rw [hnum, hden]
      _ = _ := by field_simp [hn0.ne']
  have hpow : A ^ n ≤ (n : ℝ) ^ n := pow_le_pow_left₀ hA hAn.le n
  have hnPow : (n : ℝ) ≤ (n : ℝ) ^ n := le_self_pow₀ hn1.le hnNat.ne'
  refine ⟨n, hnNat, ?_⟩
  rw [hident]
  calc
    C * A ^ n / (n : ℝ) ^ (2 * n)
        ≤ C * (n : ℝ) ^ n / (n : ℝ) ^ (2 * n) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow hC.le) (pow_nonneg hn0.le _)
    _ = C / (n : ℝ) ^ n := by
      rw [two_mul, pow_add]
      field_simp [hn0.ne']
    _ ≤ C / (n : ℝ) := div_le_div_of_nonneg_left hC.le hn0 hnPow
    _ < 1 := (div_lt_one hn0).mpr hCn

/-- The source hypothesis implies transcendence over the rational numbers. -/
theorem transcendental_of_approximants {a : ℂ} (ha : HasApproximants a) :
    Transcendental ℚ a := by
  intro halg
  obtain ⟨F, hF, hFa, hFres⟩ := exists_integer_annihilator halg
  obtain ⟨D, hD⟩ := exists_resultant_bound a F hF hFa
  obtain ⟨C, hC, hbound⟩ := hD (D + 2)
  obtain ⟨U, V, hU, hV, happ⟩ := ha (D + 2) (by omega)
  obtain ⟨n, hn, hsmall⟩ := exists_scale_small D C U (V * ‖a‖) hC hU
    (mul_nonneg hV.le (norm_nonneg a))
  obtain ⟨p, hpk, hp0, hpval, hpcoeff⟩ := happ n hn
  have hres := hFres p (norm_pos_iff.mp hp0)
  have hB : 0 ≤ U ^ (n * (D + 2)) * (n : ℝ) ^ n := by positivity
  have hbase := hbound p (U ^ (n * (D + 2)) * (n : ℝ) ^ n)
    hpk hB hpcoeff hres
  have hupper :
      C * ‖aeval a p‖ * (U ^ (n * (D + 2)) * (n : ℝ) ^ n) ^ D ≤
      C * ((V * ‖a‖) ^ (n * (D + 2)) / (n : ℝ) ^ ((D + 2) * n)) *
        (U ^ (n * (D + 2)) * (n : ℝ) ^ n) ^ D :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpval hC.le) (pow_nonneg hB _)
  exact (not_le_of_gt hsmall) (hbase.trans hupper)

end MO436469


/-!
# No uniform positive transcendence bound in MathOverflow question 436469

Liouville numbers can be chosen arbitrarily close to a prescribed rational
number.  On the interval `(1/2,1)`, this makes the value of the integer
polynomial `q * X - (q - 1)` arbitrarily small, for every fixed `q ≥ 2`.

The final bridge to the approximation hypotheses uses the uniform constants
`U = 1`, `V = 8` established in `real_transcendental_uniform_approximation`.
-/

namespace MO436469

open Polynomial

/-- Liouville numbers in `(1/2,1)` make a linear integer polynomial of any
prescribed coefficient height `q ≥ 2` arbitrarily small and nonzero. -/
theorem exists_liouville_small_linear (q : ℕ) (hq : 2 ≤ q)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ a : ℝ, (1 : ℝ) / 2 < a ∧ a < 1 ∧ Liouville a ∧
      0 < |(q : ℝ) * a - ((q : ℝ) - 1)| ∧
      |(q : ℝ) * a - ((q : ℝ) - 1)| < ε := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  let r : ℝ := ((q : ℝ) - 1) / q
  have hr1 : r < 1 := by
    dsimp [r]
    apply (div_lt_one hq0).2
    linarith
  have hrhalf : (1 : ℝ) / 2 ≤ r := by
    dsimp [r]
    apply (le_div_iff₀ hq0).2
    linarith
  have hinc : 0 < ε / q := div_pos hε hq0
  have hinterval : r < min 1 (r + ε / q) :=
    lt_min hr1 (lt_add_of_pos_right _ hinc)
  obtain ⟨a, haLio, har, hab⟩ := dense_liouville.exists_between hinterval
  have ha1 : a < 1 := lt_of_lt_of_le hab (min_le_left _ _)
  have haeps : a < r + ε / q := lt_of_lt_of_le hab (min_le_right _ _)
  have hqr : (q : ℝ) * r = (q : ℝ) - 1 := by
    dsimp [r]
    field_simp
  have hqeps : (q : ℝ) * (ε / q) = ε := by field_simp
  have hmul := mul_lt_mul_of_pos_left har hq0
  have hmul2 := mul_lt_mul_of_pos_left haeps hq0
  have hpos : 0 < (q : ℝ) * a - ((q : ℝ) - 1) := by nlinarith
  have hlt : (q : ℝ) * a - ((q : ℝ) - 1) < ε := by nlinarith
  refine ⟨a, lt_of_le_of_lt hrhalf har, ha1, haLio, ?_, ?_⟩
  · simpa only [abs_of_pos hpos] using hpos
  · simpa only [abs_of_pos hpos] using hlt

theorem testLinear_eval (q : ℕ) (a : ℝ) :
    aeval a (testLinear q) = (q : ℝ) * a - ((q : ℝ) - 1) := by
  simp [testLinear]

/-- All real transcendental numbers in the fixed interval satisfy exactly
the same approximation constants. -/
theorem real_transcendental_hasCommonApproximants (a : ℝ)
    (ha : Transcendental ℤ a) (ha0 : (1 : ℝ) / 2 ≤ a) (ha1 : a ≤ 1) :
    HasCommonApproximants (a : ℂ) :=
  real_transcendental_uniform_approximation a ha ha0 ha1

/-- At any prescribed height `q ≥ 2`, a fixed degree-one integer polynomial
has arbitrarily small nonzero values on numbers satisfying the source
hypothesis with the same constants `U_k=1`, `V_k=8`. -/
theorem exists_common_approximant_small_value (q : ℕ) (hq : 2 ≤ q)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ a : ℝ, (1 : ℝ) / 2 < a ∧ a < 1 ∧ Liouville a ∧
      HasCommonApproximants (a : ℂ) ∧
      0 < ‖aeval (a : ℂ) (testLinear q)‖ ∧
      ‖aeval (a : ℂ) (testLinear q)‖ < ε := by
  obtain ⟨a, haHalf, haOne, haLio, haPos, haSmall⟩ :=
    exists_liouville_small_linear q hq ε hε
  refine ⟨a, haHalf, haOne, haLio,
    real_transcendental_hasCommonApproximants a haLio.transcendental
      haHalf.le haOne.le, ?_, ?_⟩
  · simpa only [norm_aeval_ofReal, testLinear_eval] using haPos
  · simpa only [norm_aeval_ofReal, testLinear_eval] using haSmall

/-- No positive common lower bound exists, even for one fixed polynomial of
degree one and a prescribed coefficient height. This does not deny an
individual number's nonexplicit lower-bound function. -/
theorem no_uniform_positive_lower_bound (q : ℕ) (hq : 2 ≤ q) :
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ a : ℝ, (1 : ℝ) / 2 < a → a < 1 →
        HasCommonApproximants (a : ℂ) →
        c ≤ ‖aeval (a : ℂ) (testLinear q)‖ := by
  rintro ⟨c, hc, hbound⟩
  obtain ⟨a, haHalf, haOne, _, haCommon, _, haSmall⟩ :=
    exists_common_approximant_small_value q hq c hc
  exact (not_lt_of_ge (hbound a haHalf haOne haCommon)) haSmall

end MO436469


namespace MO436469

open Polynomial

/-- Complete classification for the positive-index reading of the source. -/
theorem classification (a : ℂ) :
    HasApproximants a ↔ a.im = 0 ∧ Transcendental ℚ a := by
  constructor
  · intro ha
    exact ⟨im_eq_zero_of_approximants ha, transcendental_of_approximants ha⟩
  · rintro ⟨him, ht⟩
    have hre : (a.re : ℂ) = a := by
      apply Complex.ext <;> simp [him]
    have htZ : Transcendental ℤ a :=
      ht.restrictScalars (show Function.Injective (algebraMap ℤ ℚ) from Int.cast_injective)
    have htr : Transcendental ℤ a.re := by
      apply (transcendental_algebraMap_iff
        (R := ℤ) (S := ℝ) (A := ℂ) Complex.ofReal_injective).mp
      change Transcendental ℤ (a.re : ℂ)
      simpa only [hre] using htZ
    simpa only [hre] using real_transcendental_hasApproximants a.re htr

/-- The classification together with a precise negative answer to the request
for a common transcendence measure from the supplied approximation constants. -/
theorem complete_answer :
    (∀ a : ℂ, HasApproximants a ↔ a.im = 0 ∧ Transcendental ℚ a) ∧
    (∀ q : ℕ, 2 ≤ q → ¬ ∃ c : ℝ, 0 < c ∧
      ∀ a : ℝ, (1 : ℝ) / 2 < a → a < 1 →
        HasCommonApproximants (a : ℂ) →
        c ≤ ‖aeval (a : ℂ) (testLinear q)‖) := by
  exact ⟨classification, no_uniform_positive_lower_bound⟩

end MO436469

theorem OMA.solution : type_of% @OMA.S_mo_436469.main := by
  exact MO436469.complete_answer
