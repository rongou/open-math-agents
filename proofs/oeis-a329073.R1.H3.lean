import OMAReductions.R_oeis_a329073_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


-- Reduction oeis-a329073.R1.H3.R1 of step oeis-a329073.R1.H3
-- Credit: @MK-Henry
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- The step is Sun's series sum_k (40k+13) U_k/(-50)^k = 55 sqrt(15)/(9 pi),
-- U_k = T_k(4,1) T_k(1,-1)^2. It is a 5-isogenous image of Ramanujan's series
--   sum_k (20k+3) C(4k,2k) C(2k,k)^2/(-1024)^k = 8/pi:
-- the two points have nomes -exp(-pi/sqrt 5) and -exp(-pi sqrt 5).
-- H1 is Ramanujan's series (Legendre relation, Clausen's formula, modular transformations of
-- degree 2 and 5 of 2F1(1/4,3/4;1;x)).
-- H2 is the transfer: Sun's sum is 55 sqrt(15)/72 times Ramanujan's sum. Its proof needs no pi:
-- the period H of the 30B family satisfies H = A * T(x) for an explicit algebraic map x(z) and
-- multiplier A (T the generating series of C(4k,2k) C(2k,k)^2), with x(-1/5) = -1/1024 and
-- A(-1/5) = 5 sqrt(5)/12, and Sun's weighted sum is (22/15)(5H - H')(-1/5) by an exact Laurent
-- certificate on the fibre.
-- Both proofs are complete in Lean; together they exceed the size cap of one proof file.

namespace OMA.R_oeis_a329073_R1_H3_R1

open OMA.S_oeis_a329073

/-- Ramanujan's series for `8/π` (level 2, `N = 5`). -/
def H1 : Prop :=
  HasSum (fun k : ℕ => (20 * (k : ℝ) + 3) *
    (((4 * k).choose (2 * k) : ℝ) * ((2 * k).choose k : ℝ) ^ 2) / (-1024 : ℝ) ^ k) (8 / Real.pi)

/-- Transfer: Sun's sum is `55√15/72` times the sum of Ramanujan's series. -/
def H2 : Prop :=
  ∀ S : ℝ, HasSum (fun k : ℕ => (20 * (k : ℝ) + 3) *
      (((4 * k).choose (2 * k) : ℝ) * ((2 * k).choose k : ℝ) ^ 2) / (-1024 : ℝ) ^ k) S →
    HasSum (fun k : ℕ => (40 * (k : ℝ) + 13) / (-50 : ℝ) ^ k * (U k : ℝ))
      (55 * Real.sqrt 15 / 72 * S)

theorem main : H1 → H2 → OMA.R_oeis_a329073_R1.H3 := by
  intro h1 h2
  have h := h2 _ h1
  have e : 55 * Real.sqrt 15 / 72 * (8 / Real.pi) = 55 * Real.sqrt 15 / (9 * Real.pi) := by
    have hp : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  rw [e] at h
  exact h

end OMA.R_oeis_a329073_R1_H3_R1


namespace OMACombCase1


-- Step oeis-a329073.R1.H3.R1.H1: Ramanujan's series
--   sum_k (20k+3) C(4k,2k) C(2k,k)^2 / (-1024)^k = 8/pi.
-- Credit: @MK-Henry
--
-- Attribution. The Legendre relation, Clausen's formula and the pullback lemma in this file are
-- adapted from facebookresearch/atlas-lean, MathlibExt/Analysis/Ramanujan/ReciprocalPi1103
-- (commit 1ee9d39b38b745e434e2322439e2528fcabf6004); the lemma quarter_pochhammer_product is taken from
-- MathlibExt/Analysis/Ramanujan/ReciprocalPiSeries.lean of the same commit.
-- Copyright (c) Meta Platforms, Inc. and affiliates. Licensed under the Apache License 2.0
-- (http://www.apache.org/licenses/LICENSE-2.0).
-- Modifications: ported to the pinned Mathlib, generalised to negative arguments, namespaces
-- changed, combined into one file. The per-section notes below give the details.

-- ===== RamLegendre =====
section
/-
Derived from facebookresearch/atlas-lean, commit 1ee9d39b38b745e434e2322439e2528fcabf6004,
file MathlibExt/Analysis/Ramanujan/ReciprocalPi1103/Legendre.lean.
Copyright (c) Meta Platforms, Inc. and affiliates. Licensed under the Apache License 2.0.
Modified for the A329073 project: converted to an ordinary Lean file, namespace changed,
an equation-lemma tag removed, the power series lemmas made public.
-/
/-!
# The Legendre (Wronskian) relation for `₂F₁(1/4, 3/4; 1; x)`

Let `F(x) = ₂F₁(1/4, 3/4; 1; x) = ∑ aₙ xⁿ`, `aₙ = (1/4)ₙ (3/4)ₙ / (n!)²`. Here `₂F₁` is Mathlib's
`ordinaryHypergeometric` and `aₙ` its `ordinaryHypergeometricCoefficient`; `F` and `a` are local
names, definitionally equal to them. `legendre_relation_ordinaryHypergeometric`: for `0 < x < 1`,

  `x (1 - x) (F(x) F'(1 - x) + F(1 - x) F'(x)) = 1 / (√2 π)`.

Proof outline.
* `g(x) := x (1 - x) F'(x)` satisfies `g' = (3/16) F` (the Gauss ODE in self-adjoint form),
  proved coefficientwise from `(n+1)² aₙ₊₁ = (n² + n + 3/16) aₙ`.
* `W(x) := F(x) g(1-x) + F(1-x) g(x)` therefore has `W' = 0` on `(0,1)`, so `W` is constant.
* As `x → 0⁺`: `F(x) → 1`, `g(1-x) → L`, `x F(1-x) → 0`, so `W → L`, where
  `L = lim (n+1) aₙ₊₁ = 1/(Γ(1/4) Γ(3/4)) = 1/(√2 π)` (Euler's limit formula for `Γ` and the
  reflection formula), and the two boundary limits come from Abel's limit theorem.
-/


open Filter Topology Finset Real

noncomputable section

namespace A329073.Ram

-- Mathlib's ordinary hypergeometric coefficient at the parameters of the quarter period.
abbrev a := ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 4) 1

lemma a_eq_ordinaryHypergeometricCoefficient :
    a = ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 4) 1 := rfl

private lemma ascPochhammer_eval_eq_prod (s : ℝ) (n : ℕ) :
    (ascPochhammer ℝ n).eval s = ∏ j ∈ range n, (s + j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ]

-- Product form of the coefficients: `aₙ = (1/4)ₙ (3/4)ₙ / (n!)²`.
lemma a_eq_prod (n : ℕ) :
    a n = (∏ j ∈ range n, ((1 / 4 : ℝ) + j)) * (∏ j ∈ range n, ((3 / 4 : ℝ) + j)) /
      ((Nat.factorial n : ℝ) ^ 2) := by
  change (n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (1 / 4) * (ascPochhammer ℝ n).eval (3 / 4) *
    ((ascPochhammer ℝ n).eval 1)⁻¹ = _
  rw [ascPochhammer_eval_eq_prod, ascPochhammer_eval_eq_prod, ascPochhammer_eval_one]
  have hf : (Nat.factorial n : ℝ) ≠ 0 := by positivity
  field_simp

-- `F = ₂F₁(1/4, 3/4; 1; ·)`, Mathlib's `ordinaryHypergeometric` (`F_eq_ordinaryHypergeometric`
-- is `rfl`).
def F (x : ℝ) : ℝ := ordinaryHypergeometric (1 / 4 : ℝ) (3 / 4 : ℝ) (1 : ℝ) x

-- `F` as the power series `∑ aₙ xⁿ`; `rw [F]` uses this equation.
lemma F_eq_tsum (x : ℝ) : F x = ∑' n : ℕ, a n * x ^ n := by
  change ordinaryHypergeometric (1 / 4 : ℝ) (3 / 4 : ℝ) (1 : ℝ) x = _
  rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq]
  exact tsum_congr fun n => smul_eq_mul _ _


-- The series `∑ aₙ xⁿ` folds back to `F x`.
@[simp] lemma tsum_a_mul_pow (x : ℝ) : ∑' n : ℕ, a n * x ^ n = F x := (F_eq_tsum x).symm

/- The termwise derivative series of `F`. -/
def F1 (x : ℝ) : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) * a (n + 1) * x ^ n

lemma a_zero : a 0 = 1 := by simp [a_eq_prod]

lemma a_succ (n : ℕ) :
    a (n + 1) = a n * (((1 / 4 : ℝ) + n) * ((3 / 4 : ℝ) + n) / ((n : ℝ) + 1) ^ 2) := by
  simp only [a_eq_prod, prod_range_succ, Nat.factorial_succ]
  push_cast
  have h1 : (Nat.factorial n : ℝ) ≠ 0 := by positivity
  have h2 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp

lemma a_rec (n : ℕ) : ((n : ℝ) + 1) ^ 2 * a (n + 1) = ((n : ℝ) ^ 2 + n + 3 / 16) * a n := by
  rw [a_succ]
  have h2 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

lemma a_nonneg (n : ℕ) : 0 ≤ a n := by
  rw [a_eq_prod]
  apply div_nonneg _ (by positivity)
  apply mul_nonneg <;> apply prod_nonneg <;> intro j _ <;> positivity

private lemma a_le_one (n : ℕ) : a n ≤ 1 := by
  induction n with
  | zero => simp [a_zero]
  | succ n ih =>
    rw [a_succ]
    have hq0 : 0 ≤ ((1 / 4 : ℝ) + n) * ((3 / 4 : ℝ) + n) / ((n : ℝ) + 1) ^ 2 := by positivity
    have hq1 : ((1 / 4 : ℝ) + n) * ((3 / 4 : ℝ) + n) / ((n : ℝ) + 1) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    calc a n * _ ≤ 1 * 1 := mul_le_mul ih hq1 hq0 zero_le_one
      _ = 1 := by norm_num

/-! ### Generic facts on real power series with linearly bounded coefficients -/

lemma ps_summable (c : ℕ → ℝ) (C : ℝ) (hc : ∀ n, |c n| ≤ C * ((n : ℝ) + 1)) {x : ℝ}
    (hx : |x| < 1) : Summable (fun n => c n * x ^ n) := by
  have hx' : ‖|x|‖ < 1 := by simpa using hx
  have hs : Summable (fun n : ℕ => C * ((n : ℝ) ^ 1 * |x| ^ n) + C * ((n : ℝ) ^ 0 * |x| ^ n)) :=
    ((summable_pow_mul_geometric_of_norm_lt_one 1 hx').mul_left C).add
      ((summable_pow_mul_geometric_of_norm_lt_one 0 hx').mul_left C)
  refine Summable.of_norm_bounded hs (fun n => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have := mul_le_mul_of_nonneg_right (hc n) (pow_nonneg (abs_nonneg x) n)
  calc |c n| * |x| ^ n ≤ C * ((n : ℝ) + 1) * |x| ^ n := this
    _ = _ := by ring

lemma ps_hasDerivAt (c : ℕ → ℝ) (C : ℝ) (hc : ∀ n, |c n| ≤ C * ((n : ℝ) + 1)) {x : ℝ}
    (hx : |x| < 1) :
    HasDerivAt (fun y => ∑' n : ℕ, c n * y ^ n)
      (∑' n : ℕ, ((n : ℝ) + 1) * c (n + 1) * x ^ n) x := by
  have hC : 0 ≤ C := by
    have := hc 0
    simp only [CharP.cast_eq_zero, zero_add, mul_one] at this
    exact (abs_nonneg _).trans this
  set r : ℝ := (|x| + 1) / 2 with hr
  have hr0 : 0 ≤ r := by positivity
  have hxr : |x| < r := by rw [hr]; linarith
  have hr1 : r < 1 := by rw [hr]; linarith
  have hr' : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1
  set t : Set ℝ := Set.Ioo (-r) r
  have hxt : x ∈ t := ⟨by linarith [neg_abs_le x], lt_of_le_of_lt (le_abs_self x) hxr⟩
  set u : ℕ → ℝ := fun n => C * ((n : ℝ) + 1) * (n * r ^ (n - 1))
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    have hs : Summable (fun n : ℕ => C * ((n : ℝ) ^ 2 * r ^ n) + 3 * C * ((n : ℝ) ^ 1 * r ^ n)
        + 2 * C * ((n : ℝ) ^ 0 * r ^ n)) :=
      (((summable_pow_mul_geometric_of_norm_lt_one 2 hr').mul_left C).add
        ((summable_pow_mul_geometric_of_norm_lt_one 1 hr').mul_left (3 * C))).add
        ((summable_pow_mul_geometric_of_norm_lt_one 0 hr').mul_left (2 * C))
    refine hs.congr (fun n => ?_)
    simp only [u, Nat.add_sub_cancel]
    push_cast
    ring
  have hg : ∀ n y, y ∈ t → HasDerivAt (fun z => c n * z ^ n) (c n * ((n : ℝ) * y ^ (n - 1))) y :=
    fun n y _ => (hasDerivAt_pow n y).const_mul (c n)
  have hg' : ∀ n y, y ∈ t → ‖c n * ((n : ℝ) * y ^ (n - 1))‖ ≤ u n := by
    intro n y hy
    have hy' : |y| ≤ r := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    have h1 : |y| ^ (n - 1) ≤ r ^ (n - 1) := pow_le_pow_left₀ (abs_nonneg y) hy' _
    have h2 : (n : ℝ) * |y| ^ (n - 1) ≤ n * r ^ (n - 1) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
    exact mul_le_mul (hc n) h2 (by positivity) (by positivity)
  have hg0 : Summable (fun n => c n * x ^ n) := ps_summable c C hc hx
  have key := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg' hxt hg0
    hxt
  have hsum : Summable (fun n => c n * ((n : ℝ) * x ^ (n - 1))) :=
    Summable.of_norm_bounded hu (fun n => hg' n x hxt)
  rw [hsum.tsum_eq_zero_add] at key
  refine key.congr_deriv ?_
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
  refine tsum_congr fun n => ?_
  push_cast
  ring

/-! ### Derivative of `F` -/

lemma abs_a_le (n : ℕ) : |a n| ≤ 1 * ((n : ℝ) + 1) := by
  rw [abs_of_nonneg (a_nonneg n)]
  have := a_le_one n
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith

lemma F_hasDerivAt {x : ℝ} (hx : |x| < 1) : HasDerivAt F (F1 x) x := by
  rw [show F = fun y => ∑' n : ℕ, a n * y ^ n from funext F_eq_tsum]
  exact ps_hasDerivAt a 1 abs_a_le hx

private lemma abs_b_le (n : ℕ) : |((n : ℝ) + 1) * a (n + 1)| ≤ 1 * ((n : ℝ) + 1) := by
  rw [abs_of_nonneg (by have := a_nonneg (n + 1); positivity)]
  have := a_le_one (n + 1)
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith

lemma F1_hasDerivAt {x : ℝ} (hx : |x| < 1) :
    HasDerivAt F1
      (∑' n : ℕ, ((n : ℝ) + 1) * (((n + 1 : ℕ) : ℝ) + 1) * a (n + 1 + 1) * x ^ n) x := by
  have := ps_hasDerivAt (fun n => ((n : ℝ) + 1) * a (n + 1)) 1 abs_b_le hx
  exact this.congr_deriv (tsum_congr fun n => by ring)

lemma F_zero : F 0 = 1 := by
  rw [F_eq_tsum]
  rw [tsum_eq_single 0 (fun n hn => by simp [hn])]
  simp [a_zero]

/-! ### The self-adjoint Gauss ODE: `(x(1-x)F')' = (3/16) F` -/

/- `e n = n aₙ`. -/
def e (n : ℕ) : ℝ := n * a n

/- coefficients of `x (1 - x) F'(x)`. -/
private def d : ℕ → ℝ
  | 0 => 0
  | n + 1 => e (n + 1) - e n

private lemma d_zero : d 0 = 0 := rfl

private lemma d_succ (n : ℕ) : d (n + 1) = e (n + 1) - e n := rfl

private lemma abs_e_le (n : ℕ) : |e n| ≤ 1 * ((n : ℝ) + 1) := by
  unfold e
  rw [abs_of_nonneg (by have := a_nonneg n; positivity)]
  have := a_le_one n
  have := a_nonneg n
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith

private lemma abs_d_le (n : ℕ) : |d n| ≤ 2 * ((n : ℝ) + 1) := by
  cases n with
  | zero => simp [d]
  | succ n =>
    rw [d_succ]
    have h1 := abs_e_le (n + 1)
    have h2 := abs_e_le n
    push_cast at h1 ⊢
    calc |e (n + 1) - e n| ≤ |e (n + 1)| + |e n| := abs_sub _ _
      _ ≤ 2 * ((n : ℝ) + 1 + 1) := by linarith

private lemma tsum_e {x : ℝ} (hx : |x| < 1) : ∑' n : ℕ, e n * x ^ n = x * F1 x := by
  have hs : Summable (fun n => e n * x ^ n) := ps_summable e 1 abs_e_le hx
  rw [hs.tsum_eq_zero_add, F1, ← tsum_mul_left]
  simp only [e, Nat.cast_zero, zero_mul, pow_zero, mul_one, zero_add]
  congr 1
  ext n
  push_cast
  ring

private lemma g_eq {x : ℝ} (hx : |x| < 1) : x * (1 - x) * F1 x = ∑' n : ℕ, d n * x ^ n := by
  have hs : Summable (fun n => d n * x ^ n) := ps_summable d 2 abs_d_le hx
  have hse : Summable (fun n => e n * x ^ n) := ps_summable e 1 abs_e_le hx
  have hse1 : Summable (fun n => e (n + 1) * x ^ (n + 1)) :=
    (summable_nat_add_iff (f := fun n => e n * x ^ n) 1).mpr hse
  have hse2 : Summable (fun n => x * (e n * x ^ n)) := hse.mul_left x
  have h1 : ∑' n : ℕ, e (n + 1) * x ^ (n + 1) = x * F1 x := by
    rw [← tsum_e hx, hse.tsum_eq_zero_add]
    simp [e]
  rw [hs.tsum_eq_zero_add, d_zero, zero_mul, zero_add]
  have : (fun n : ℕ => d (n + 1) * x ^ (n + 1)) =
      fun n : ℕ => e (n + 1) * x ^ (n + 1) - x * (e n * x ^ n) := by
    funext n; rw [d_succ]; ring
  rw [this, hse1.tsum_sub hse2, h1, tsum_mul_left, tsum_e hx]
  ring

private lemma d_succ_mul (n : ℕ) : ((n : ℝ) + 1) * d (n + 1) = 3 / 16 * a n := by
  rw [d_succ]
  simp only [e]
  have := a_rec n
  push_cast
  nlinarith

/- `g(x) = x (1 - x) F'(x)`. -/
def g (x : ℝ) : ℝ := x * (1 - x) * F1 x

lemma g_hasDerivAt {x : ℝ} (hx : |x| < 1) : HasDerivAt g (3 / 16 * F x) x := by
  have hd := ps_hasDerivAt d 2 abs_d_le hx
  have heq : (fun y => ∑' n : ℕ, d n * y ^ n) =ᶠ[𝓝 x] g := by
    have hopen : IsOpen {y : ℝ | |y| < 1} := isOpen_lt continuous_abs continuous_const
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact (g_eq hy).symm
  have hd' := hd.congr_of_eventuallyEq heq.symm
  refine hd'.congr_deriv ?_
  rw [F_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [d_succ_mul]
  ring

/-! ### The Wronskian is constant on `(0,1)` -/

/- `W(x) = F(x) g(1-x) + F(1-x) g(x)`. -/
private def W (x : ℝ) : ℝ := F x * g (1 - x) + F (1 - x) * g x

lemma abs_lt_one_of_mem {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : |x| < 1 :=
  abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩

lemma abs_one_sub_lt_one_of_mem {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : |1 - x| < 1 :=
  abs_lt.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩

private lemma W_hasDerivAt {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : HasDerivAt W 0 x := by
  have h1 := F_hasDerivAt (abs_lt_one_of_mem hx)
  have h2 := (g_hasDerivAt (abs_one_sub_lt_one_of_mem hx)).comp_const_sub 1 x
  have h3 := (F_hasDerivAt (abs_one_sub_lt_one_of_mem hx)).comp_const_sub 1 x
  have h4 := g_hasDerivAt (abs_lt_one_of_mem hx)
  have := (h1.mul h2).add (h3.mul h4)
  have hfun : W = ((F * fun x => g (1 - x)) + (fun x => F (1 - x)) * g) := by
    funext y; simp [W]
  rw [hfun]
  refine this.congr_deriv ?_
  simp only [g]
  ring

private lemma W_const {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    W x = W y := by
  refine isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun z hz => (W_hasDerivAt hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (W_hasDerivAt hz).deriv) hx hy

/-! ### The constant: `(n+1) aₙ₊₁ → 1/(√2 π)` -/

private lemma Gamma_quarter_mul_Gamma_three_quarter :
    Real.Gamma (1 / 4) * Real.Gamma (3 / 4) = √2 * π := by
  have h := Real.Gamma_mul_Gamma_one_sub (1 / 4)
  have h34 : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
  have hpi : π * (1 / 4) = π / 4 := by ring
  rw [h34, hpi, Real.sin_pi_div_four] at h
  rw [h]
  have hs : (√2 : ℝ) ≠ 0 := by positivity
  have hs2 : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp
  linarith [hs2]

private lemma prod_pos_of_pos {s : ℝ} (hs : 0 < s) (m : ℕ) : 0 < ∏ j ∈ range m, (s + j) :=
  prod_pos (fun j _ => by positivity)

private lemma b_eq (n : ℕ) (hn : n ≠ 0) :
    ((n : ℝ) + 1) * a (n + 1) =
      ((n : ℝ) / (n + 1)) / (Real.GammaSeq (1 / 4) n * Real.GammaSeq (3 / 4) n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hP1 := prod_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4) (n + 1)
  have hP3 := prod_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 4) (n + 1)
  have hrp : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) = n := by
    rw [← Real.rpow_add hn']
    norm_num
  have h14 : (0 : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn' _
  have h34 : (0 : ℝ) < (n : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hn' _
  have hf : (0 : ℝ) < (Nat.factorial n : ℝ) := by positivity
  simp only [a_eq_prod, Real.GammaSeq, Nat.factorial_succ]
  push_cast
  field_simp
  exact hrp

/- `L = 1/(√2 π)`. -/
lemma tendsto_b :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * a (n + 1)) atTop (𝓝 (1 / (√2 * π))) := by
  have hG1 := Real.GammaSeq_tendsto_Gamma (1 / 4)
  have hG3 := Real.GammaSeq_tendsto_Gamma (3 / 4)
  have hq : Tendsto (fun n : ℕ => (n : ℝ) / (n + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop (1 : ℝ)
  have hne : Real.Gamma (1 / 4) * Real.Gamma (3 / 4) ≠ 0 := by
    rw [Gamma_quarter_mul_Gamma_three_quarter]; positivity
  have hlim := hq.div (hG1.mul hG3) hne
  rw [Gamma_quarter_mul_Gamma_three_quarter] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact (b_eq n hn).symm

private lemma tendsto_a : Tendsto a atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h := tendsto_b.mul (tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
  rw [mul_zero] at h
  refine h.congr (fun n => ?_)
  simp only [Function.comp_apply]
  have : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-! ### Abel's limit in the form `(1 - y) ∑ bₙ yⁿ → lim bₙ` -/

private lemma abel_mul_one_sub (b : ℕ → ℝ) {L : ℝ} (hb : Tendsto b atTop (𝓝 L)) :
    Tendsto (fun y => (1 - y) * ∑' n : ℕ, b n * y ^ n) (𝓝[<] 1) (𝓝 L) := by
  obtain ⟨B, hB⟩ := (isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto b hb))
  have hB' : ∀ n, |b n| ≤ B * ((n : ℝ) + 1) := by
    intro n
    have h := hB (b n) ⟨n, rfl⟩
    rw [Real.norm_eq_abs] at h
    have hB0 : 0 ≤ B := (abs_nonneg _).trans h
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    nlinarith
  set f : ℕ → ℝ := fun n => b n - (if n = 0 then 0 else b (n - 1))
  have hf0 : f 0 = b 0 := by simp [f]
  have hf_succ : ∀ n, f (n + 1) = b (n + 1) - b n := fun n => by simp [f]
  have hpart : ∀ n, ∑ i ∈ range (n + 1), f i = b n := by
    intro n
    induction n with
    | zero => simp [f]
    | succ n ih => rw [sum_range_succ, ih]; simp [f]
  have hf : Tendsto (fun n => ∑ i ∈ range n, f i) atTop (𝓝 L) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simpa [hpart] using hb
  have habel := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hf
  refine habel.congr' ?_
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
  filter_upwards [hmem] with y hy
  have hy1 : |y| < 1 := abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩
  have hs : Summable (fun n => b n * y ^ n) := ps_summable b B hB' hy1
  -- `∑ f n yⁿ = (1 - y) ∑ b n yⁿ`
  have hS := hs.hasSum
  set S := ∑' n : ℕ, b n * y ^ n
  have h1 : HasSum (fun n => b (n + 1) * y ^ (n + 1)) (S - b 0) := by
    have := (hasSum_nat_add_iff' (f := fun n => b n * y ^ n) 1).mpr hS
    rw [Finset.sum_range_one, pow_zero, mul_one] at this
    exact this
  have h2 : HasSum (fun n => y * (b n * y ^ n)) (y * S) := hS.mul_left y
  have h3 : HasSum (fun n => f (n + 1) * y ^ (n + 1)) (S - b 0 - y * S) := by
    have hfe : (fun n => f (n + 1) * y ^ (n + 1)) =
        (fun n => b (n + 1) * y ^ (n + 1) - y * (b n * y ^ n)) := by
      funext n
      rw [hf_succ]
      ring
    rw [hfe]
    exact h1.sub h2
  have h3' : HasSum (fun n => f (n + 1) * y ^ (n + 1))
      ((1 - y) * S - ∑ i ∈ range 1, f i * y ^ i) := by
    rw [Finset.sum_range_one, pow_zero, mul_one, hf0]
    have e : (1 - y) * S - b 0 = S - b 0 - y * S := by ring
    rw [e]
    exact h3
  exact ((hasSum_nat_add_iff' (f := fun n => f n * y ^ n) 1).mp h3').tsum_eq

/-! ### Boundary behaviour at `x → 0⁺` -/

lemma tendsto_one_sub : Tendsto (fun x : ℝ => 1 - x) (𝓝[>] 0) (𝓝[<] 1) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have : Tendsto (fun x : ℝ => 1 - x) (𝓝 0) (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_id
    rw [sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [Set.mem_Iio]
    have : (0 : ℝ) < x := hx
    linarith

lemma tendsto_W : Tendsto W (𝓝[>] 0) (𝓝 (1 / (√2 * π))) := by
  have hF0 : Tendsto F (𝓝[>] 0) (𝓝 1) := by
    have := (F_hasDerivAt (x := 0) (by simp)).continuousAt.tendsto
    rw [F_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hF10 : Tendsto (fun x => (1 - x) * F1 x) (𝓝[>] 0) (𝓝 ((1 - 0) * F1 0)) := by
    have h := (F1_hasDerivAt (x := 0) (by simp)).continuousAt.tendsto
    exact ((tendsto_const_nhds.sub tendsto_id).mul h).mono_left nhdsWithin_le_nhds
  -- `(1 - y) F'(y) → L` and `(1 - y) F(y) → 0` as `y → 1⁻`
  have hAb := abel_mul_one_sub _ tendsto_b
  have hAa := abel_mul_one_sub _ tendsto_a
  have hg1 : Tendsto (fun y => g y) (𝓝[<] 1) (𝓝 (1 * (1 / (√2 * π)))) := by
    have hy : Tendsto (fun y : ℝ => y) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
    refine (hy.mul hAb).congr (fun y => ?_)
    simp only [g, F1]
    ring
  have hA := hg1.comp tendsto_one_sub
  have hB := hAa.comp tendsto_one_sub
  have hlim := (hF0.mul hA).add (hB.mul hF10)
  simp only [one_mul, zero_mul, add_zero] at hlim
  refine hlim.congr (fun x => ?_)
  simp only [Function.comp_apply, W, g, F_eq_tsum]
  ring

/-! ### Main theorem -/

private lemma W_eq {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : W x = 1 / (√2 * π) := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hev : (fun _ : ℝ => W (1 / 2)) =ᶠ[𝓝[>] 0] W := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with y hy
    exact W_const hhalf hy
  have h := tendsto_W.congr' hev.symm
  rw [W_const hx hhalf]
  exact tendsto_nhds_unique tendsto_const_nhds h

private lemma deriv_F {x : ℝ} (hx : |x| < 1) : deriv F x = F1 x := (F_hasDerivAt hx).deriv

-- Legendre's relation in terms of `F`; see `legendre_relation_ordinaryHypergeometric`.
lemma legendre_relation {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    x * (1 - x) * (F x * deriv F (1 - x) + F (1 - x) * deriv F x) = 1 / (√2 * π) := by
  have hx : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
  rw [deriv_F (abs_lt_one_of_mem hx), deriv_F (abs_one_sub_lt_one_of_mem hx), ← W_eq hx]
  simp only [W, g]
  ring

/-! ### Agreement with Mathlib's definition -/

lemma F_eq_ordinaryHypergeometric :
    F = fun x : ℝ => ordinaryHypergeometric (1 / 4 : ℝ) (3 / 4 : ℝ) (1 : ℝ) x := rfl

end A329073.Ram
end
end

-- ===== RamHyper =====
section
/-
Derived from facebookresearch/atlas-lean, commit 1ee9d39b38b745e434e2322439e2528fcabf6004,
files MathlibExt/Analysis/Ramanujan/ReciprocalPi1103/HypergeometricCoefficients.lean and
HypergeometricReduction.lean.
Copyright (c) Meta Platforms, Inc. and affiliates. Licensed under the Apache License 2.0.
Modified for the A329073 project: the generalized hypergeometric series is replaced by
`FormalMultilinearSeries.ofScalars` of an explicit coefficient, and the termwise derivative
is proved on the whole interval `(-1, 1)`.
-/
open Filter Topology

noncomputable section

namespace A329073.Ram

/-- `c n = (1/4)ₙ (1/2)ₙ (3/4)ₙ / (n!)³`, the coefficients of `₃F₂(1/2, 1/4, 3/4; 1, 1; ·)`. -/
def c (n : ℕ) : ℝ := (ascPochhammer ℝ n).eval (1 / 4) * (ascPochhammer ℝ n).eval (1 / 2) *
      (ascPochhammer ℝ n).eval (3 / 4) / (n.factorial : ℝ) ^ 3

/-- The formal series of `₃F₂(1/2, 1/4, 3/4; 1, 1; ·)`. -/
def Gs : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c

/-- `P z = ₃F₂(1/2, 1/4, 3/4; 1, 1; z)`. -/
def P (z : ℝ) : ℝ := Gs.sum z

private lemma ascPochhammer_eval_pos_le {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval a ∧ (ascPochhammer ℝ n).eval a ≤ n.factorial := by
  refine ⟨ascPochhammer_pos n a ha0, ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      mul_comm ((n : ℝ) + 1)]
    exact mul_le_mul ih (by linarith) (by positivity) (by positivity)

lemma c_nonneg (n : ℕ) : 0 ≤ c n := by
  unfold c
  have h1 := (ascPochhammer_eval_pos_le (a := 1 / 4) (by norm_num) (by norm_num) n).1
  have h2 := (ascPochhammer_eval_pos_le (a := 1 / 2) (by norm_num) (by norm_num) n).1
  have h3 := (ascPochhammer_eval_pos_le (a := 3 / 4) (by norm_num) (by norm_num) n).1
  positivity

lemma c_le_one (n : ℕ) : c n ≤ 1 := by
  unfold c
  obtain ⟨h1, h1'⟩ := ascPochhammer_eval_pos_le (a := 1 / 4) (by norm_num) (by norm_num) n
  obtain ⟨h2, h2'⟩ := ascPochhammer_eval_pos_le (a := 1 / 2) (by norm_num) (by norm_num) n
  obtain ⟨h3, h3'⟩ := ascPochhammer_eval_pos_le (a := 3 / 4) (by norm_num) (by norm_num) n
  rw [div_le_one (by positivity)]
  calc _ ≤ (n.factorial : ℝ) * n.factorial * n.factorial := by gcongr
    _ = (n.factorial : ℝ) ^ 3 := by ring

lemma P_eq_tsum (z : ℝ) : P z = ∑' n : ℕ, c n * z ^ n := by
  refine tsum_congr fun n => ?_
  rw [Gs, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

private lemma abs_c_le (n : ℕ) : |c n| ≤ 1 * ((n : ℝ) + 1) := by
  rw [abs_of_nonneg (c_nonneg n)]
  have := c_le_one n
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith

/-- The termwise derivative of `P`. -/
def P1 (x : ℝ) : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) * c (n + 1) * x ^ n

lemma P_hasDerivAt {x : ℝ} (hx : |x| < 1) : HasDerivAt P (P1 x) x := by
  rw [show P = fun y => ∑' n : ℕ, c n * y ^ n from funext P_eq_tsum]
  exact ps_hasDerivAt c 1 abs_c_le hx

/-- Applying `a + b z d/dz` multiplies the `n`th coefficient by `a + b n`. -/
lemma hasSum_weighted {x : ℝ} (hx : |x| < 1) (a b : ℝ) :
    HasSum (fun n : ℕ => (a + b * n) * c n * x ^ n) (a * P x + b * x * P1 x) := by
  have h0 : Summable (fun n => c n * x ^ n) := ps_summable c 1 abs_c_le hx
  have hb : ∀ n : ℕ, |(n : ℝ) * c n| ≤ 1 * ((n : ℝ) + 1) := by
    intro n
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg (c_nonneg n)]
    have := c_le_one n
    have := c_nonneg n
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    nlinarith
  have h1 : Summable (fun n : ℕ => ((n : ℝ) * c n) * x ^ n) :=
    ps_summable (fun n : ℕ => (n : ℝ) * c n) 1 hb hx
  have hP1 : x * P1 x = ∑' n : ℕ, ((n : ℝ) * c n) * x ^ n := by
    rw [h1.tsum_eq_zero_add, P1, ← tsum_mul_left]
    simp only [Nat.cast_zero, zero_mul, pow_zero, mul_one, zero_add]
    congr 1
    ext n
    push_cast
    ring
  have h := (h0.hasSum.mul_left a).add (h1.hasSum.mul_left b)
  rw [P_eq_tsum, mul_assoc b, hP1]
  have hfe : (fun n : ℕ => (a + b * n) * c n * x ^ n) =
      (fun n : ℕ => a * (c n * x ^ n) + b * (((n : ℝ) * c n) * x ^ n)) := by
    funext n
    ring
  rw [hfe]
  exact h

end A329073.Ram
end
end

-- ===== RamClausenFormal =====
section
/-
Derived from facebookresearch/atlas-lean, commit 1ee9d39b38b745e434e2322439e2528fcabf6004,
file MathlibExt/Analysis/Ramanujan/ReciprocalPi1103/ClausenFormal.lean.
Copyright (c) Meta Platforms, Inc. and affiliates. Licensed under the Apache License 2.0.
Modified for the A329073 project: converted to an ordinary Lean file, namespace changed,
the local abbreviation Xp expanded, the coefficients replaced by `A329073.Ram.c`.
-/
/-!
# Clausen's relation for `₂F₁(1/4, 3/4; 1; ·)` as an identity of formal power series

Let `f = ∑ aₙ Xⁿ` with `aₙ = (1/4)ₙ (3/4)ₙ / (n!)²` (Mathlib's
`ordinaryHypergeometricCoefficient (1/4) (3/4) 1`) and `G = ∑ cₙ Xⁿ` with
`cₙ = (1/2)ₙ (1/4)ₙ (3/4)ₙ / (n!)³` (`generalizedHypergeometricCoefficient {1/2, 1/4, 3/4} {1, 1}`).
`powerSeries_clausen` proves `f² = G(4X(1 - X))` in `ℝ⟦X⟧`.

The proof works with the Euler operator `θ = X · d/dX`. The series `f` satisfies
`θ² f = X (θ + 1/4)(θ + 3/4) f` and `G` satisfies `θ³ G = X (θ + 1/4)(θ + 1/2)(θ + 3/4) G`.
A third order operator `T` with triple indicial root `0` at `X = 0` annihilates `f²` (symmetric
square of the equation for `f`) and `G(4X(1 - X))` (chain rule for substitution), and a power
series annihilated by `T` is determined by its constant coefficient.
-/


open PowerSeries Nat
namespace A329073.Ram

noncomputable section

/- The Euler operator `θ = X · d/dX` on `ℝ⟦X⟧`. -/
private def th (f : ℝ⟦X⟧) : ℝ⟦X⟧ := PowerSeries.X * PowerSeries.derivative ℝ f


private lemma th_add (f g : ℝ⟦X⟧) : th (f + g) = th f + th g := by
  simp [th, mul_add]

private lemma th_sub (f g : ℝ⟦X⟧) : th (f - g) = th f - th g := by
  simp [th, mul_sub]

private lemma th_neg (f : ℝ⟦X⟧) : th (-f) = -th f := by
  simp [th]

private lemma th_mul (f g : ℝ⟦X⟧) : th (f * g) = th f * g + f * th g := by
  simp only [th, Derivation.leibniz, smul_eq_mul]; ring

private lemma th_C_mul (r : ℝ) (f : ℝ⟦X⟧) : th (PowerSeries.C r * f) = PowerSeries.C r * th f := by
  rw [th_mul]; simp [th]

private lemma th_ofNat_mul (k : ℕ) [k.AtLeastTwo] (f : ℝ⟦X⟧) :
    th ((no_index (OfNat.ofNat k : ℝ⟦X⟧)) * f) = (OfNat.ofNat k : ℝ⟦X⟧) * th f := by
  rw [← map_ofNat (PowerSeries.C (R := ℝ)) k, th_C_mul]


private lemma th_one : th 1 = 0 := by simp [th]

private lemma th_X : th (PowerSeries.X : ℝ⟦X⟧) = (PowerSeries.X : ℝ⟦X⟧) := by simp [th]

private lemma th_X_mul (f : ℝ⟦X⟧) : th ((PowerSeries.X : ℝ⟦X⟧) * f) = (PowerSeries.X : ℝ⟦X⟧) * f + (PowerSeries.X : ℝ⟦X⟧) * th f := by
  rw [th_mul, th_X]

private lemma th_ofNat (k : ℕ) [k.AtLeastTwo] : th (no_index (OfNat.ofNat k : ℝ⟦X⟧)) = 0 := by
  have := th_ofNat_mul k 1
  rwa [mul_one, th_one, mul_zero] at this

private lemma coeff_th (f : ℝ⟦X⟧) (n : ℕ) : coeff n (th f) = (n : ℝ) * coeff n f := by
  cases n with
  | zero => simp [th]
  | succ m =>
    simp only [th, coeff_succ_X_mul, coeff_derivative]
    push_cast; ring

private lemma coeff_ofNat_mul (k : ℕ) [k.AtLeastTwo] (n : ℕ) (f : ℝ⟦X⟧) :
    coeff n ((no_index (OfNat.ofNat k : ℝ⟦X⟧)) * f) = (OfNat.ofNat k : ℝ) * coeff n f := by
  rw [← map_ofNat (PowerSeries.C (R := ℝ)) k, coeff_C_mul]

/-! ### The two series -/

/- The power series of `₂F₁(1/4, 3/4; 1; ·)`. -/
private def fSerF : ℝ⟦X⟧ := PowerSeries.mk (ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 4) 1)

/- The power series `∑ cₙ Xⁿ` of `₃F₂(1/2, 1/4, 3/4; 1, 1; ·)`. -/
private def GSer : ℝ⟦X⟧ := PowerSeries.mk c

private lemma A_succ (n : ℕ) :
    ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 4) 1 (n + 1) * ((n : ℝ) + 1) ^ 2 =
      ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 4) 1 n *
        (((n : ℝ) + 1 / 4) * ((n : ℝ) + 3 / 4)) := by
  have h1 : (ascPochhammer ℝ n).eval (1 : ℝ) = (n ! : ℝ) := by
    rw [ascPochhammer_eval_one]
  have hn : (n ! : ℝ) ≠ 0 := by positivity
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval, h1,
    Nat.factorial_succ]
  push_cast
  field_simp
  ring

private lemma c_succ (n : ℕ) :
    c (n + 1) * ((n : ℝ) + 1) ^ 3 =
      c n * (((n : ℝ) + 1 / 2) * ((n : ℝ) + 1 / 4) * ((n : ℝ) + 3 / 4)) := by
  have hn : (n ! : ℝ) ≠ 0 := by positivity
  simp only [c]
  simp only [ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/- The hypergeometric equation, scaled to integer coefficients:
`16 θ² f = X (16 θ² f + 16 θ f + 3 f)`. -/
private lemma fSerF_ode :
    16 * th (th fSerF) = (PowerSeries.X : ℝ⟦X⟧) * (16 * th (th fSerF) + 16 * th fSerF + 3 * fSerF) := by
  ext n
  cases n with
  | zero => rw [coeff_zero_X_mul, coeff_ofNat_mul, coeff_th]; simp
  | succ m =>
    simp only [coeff_succ_X_mul, coeff_ofNat_mul, coeff_th, map_add, fSerF, coeff_mk]
    have := A_succ m
    push_cast
    linear_combination 16 * this

/- The `₃F₂` equation, scaled to integer coefficients:
`32 θ³ G = X (32 θ³ G + 48 θ² G + 22 θ G + 3 G)`. -/
private lemma GSer_ode :
    32 * th (th (th GSer)) =
      (PowerSeries.X : ℝ⟦X⟧) * (32 * th (th (th GSer)) + 48 * th (th GSer) + 22 * th GSer + 3 * GSer) := by
  ext n
  cases n with
  | zero => rw [coeff_zero_X_mul, coeff_ofNat_mul, coeff_th]; simp
  | succ m =>
    simp only [coeff_succ_X_mul, coeff_ofNat_mul, coeff_th, map_add, GSer, coeff_mk]
    have := c_succ m
    push_cast
    linear_combination 32 * this

/-! ### The third order operator and uniqueness -/

/- Eight times the operator `θ³ - X (2θ³ + 3θ² + 7/4 θ + 3/8) + X² (θ³ + 3θ² + 11/4 θ + 3/4)`.
On coefficients it reads `8 n³ wₙ - (lower order terms in wₙ₋₁, wₙ₋₂)`, so its indicial roots
at `X = 0` are `0, 0, 0`. -/
private def T (w : ℝ⟦X⟧) : ℝ⟦X⟧ :=
  8 * th (th (th w)) -
    (PowerSeries.X : ℝ⟦X⟧) * (16 * th (th (th w)) + 24 * th (th w) + 14 * th w + 3 * w) +
    (PowerSeries.X : ℝ⟦X⟧) * ((PowerSeries.X : ℝ⟦X⟧) * (8 * th (th (th w)) + 24 * th (th w) + 22 * th w + 6 * w))

private lemma T_sub (a b : ℝ⟦X⟧) : T (a - b) = T a - T b := by
  simp only [T, th_sub]; ring

/- A power series annihilated by `T` with zero constant term vanishes. -/
private lemma eq_zero_of_T (w : ℝ⟦X⟧) (h : T w = 0) (h0 : coeff 0 w = 0) : w = 0 := by
  have key : ∀ n, coeff n w = 0 ∧ coeff (n + 1) w = 0 := by
    intro n
    induction n with
    | zero =>
      refine ⟨h0, ?_⟩
      have := congrArg (coeff 1) h
      simp only [T, map_add, map_sub, coeff_ofNat_mul, coeff_th, coeff_succ_X_mul,
        coeff_zero_X_mul, map_zero, h0] at this
      push_cast at this
      linarith
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have := congrArg (coeff (m + 2)) h
      simp only [T, map_add, map_sub, coeff_ofNat_mul, coeff_th, coeff_succ_X_mul,
        map_zero, ih.1, ih.2] at this
      push_cast at this
      have hm : ((m : ℝ) + 2) ^ 3 ≠ 0 := by positivity
      have : coeff (m + 2) w * (8 * ((m : ℝ) + 2) ^ 3) = 0 := by linear_combination this
      rcases mul_eq_zero.1 this with h' | h'
      · exact h'
      · exact absurd h' (by positivity)
  ext n
  simpa using (key n).1

/-! ### `T` kills `f²` -/

private lemma T_fSerF_sq : T (fSerF * fSerF) = 0 := by
  set f := fSerF with hf
  have E1 := fSerF_ode
  rw [← hf] at E1
  have E2 := congrArg th E1
  simp only [th_ofNat_mul, th_X_mul, th_add] at E2
  have g1 : th (f * f) = 2 * f * th f := by rw [th_mul]; ring
  have g2 : th (th (f * f)) = 2 * th f * th f + 2 * f * th (th f) := by
    rw [g1]; simp only [th_mul, th_ofNat]; ring
  have g3 : th (th (th (f * f))) = 6 * th f * th (th f) + 2 * f * th (th (th f)) := by
    rw [g2]; simp only [th_add, th_mul, th_ofNat]; ring
  simp only [T]
  rw [g3, g2, g1]
  linear_combination f * (1 - (PowerSeries.X : ℝ⟦X⟧)) * E2 - ((PowerSeries.X : ℝ⟦X⟧) * f + 3 * (PowerSeries.X : ℝ⟦X⟧) * th f - 3 * th f) * E1

/-! ### `T` kills `G ∘ (4X(1-X))` -/

/- The substituted polynomial `y = 4X - 4X²`. -/
private def ySerF : ℝ⟦X⟧ := 4 * (PowerSeries.X : ℝ⟦X⟧) - 4 * (PowerSeries.X : ℝ⟦X⟧) ^ 2

private lemma hasSubst_yF : HasSubst ySerF :=
  HasSubst.of_constantCoeff_zero' (by simp [ySerF])

/- The pulled back series `V = G(4X - 4X²)`. -/
private def VSerF : ℝ⟦X⟧ := GSer.subst ySerF

private lemma derivative_y : PowerSeries.derivative ℝ ySerF = 4 - 8 * (PowerSeries.X : ℝ⟦X⟧) := by
  have h4 : PowerSeries.derivative ℝ (4 : ℝ⟦X⟧) = 0 := by
    rw [← map_ofNat (PowerSeries.C (R := ℝ)) 4]; simp
  simp only [ySerF, map_sub, Derivation.leibniz, smul_eq_mul, h4, derivative_X, pow_two]
  ring

private lemma subst_y_X : ((PowerSeries.X : ℝ⟦X⟧)).subst ySerF = ySerF := subst_X hasSubst_yF

/- Chain rule for `θ` along `y = 4X(1 - X)`: `(1 - X) θ (H ∘ y) = (1 - 2X) (θ H) ∘ y`. -/
private lemma th_subst_aux (H : ℝ⟦X⟧) :
    (1 - (PowerSeries.X : ℝ⟦X⟧)) * th (H.subst ySerF) = (1 - 2 * (PowerSeries.X : ℝ⟦X⟧)) * (th H).subst ySerF := by
  have hc := derivative_subst (f := H) hasSubst_yF
  rw [th, th, hc, derivative_y, subst_mul hasSubst_yF, subst_y_X]
  simp only [ySerF]
  ring

private lemma one_sub_X_ne : (1 - (PowerSeries.X : ℝ⟦X⟧)) ≠ 0 := by
  intro h
  have := congrArg PowerSeries.constantCoeff h
  simp at this

private lemma constantCoeff_one_sub_X : PowerSeries.constantCoeff (1 - (PowerSeries.X : ℝ⟦X⟧)) ≠ 0 := by simp

/- `ρ = (1 - 2X)/(1 - X)`. -/
private def rho : ℝ⟦X⟧ := (1 - 2 * (PowerSeries.X : ℝ⟦X⟧)) * (1 - (PowerSeries.X : ℝ⟦X⟧))⁻¹

private lemma rho_spec : (1 - (PowerSeries.X : ℝ⟦X⟧)) * rho = 1 - 2 * (PowerSeries.X : ℝ⟦X⟧) := by
  rw [rho, mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ constantCoeff_one_sub_X, mul_one]

private lemma th_subst (H : ℝ⟦X⟧) : th (H.subst ySerF) = rho * (th H).subst ySerF := by
  apply mul_left_cancel₀ one_sub_X_ne
  rw [th_subst_aux, ← mul_assoc, rho_spec]

private lemma T_VSerF : T VSerF = 0 := by
  set W0 := GSer.subst ySerF
  set W1 := (th GSer).subst ySerF
  set W2 := (th (th GSer)).subst ySerF
  set W3 := (th (th (th GSer))).subst ySerF
  set r0 := rho
  set r1 := th rho
  set r2 := th (th rho)
  have d0 : th W0 = r0 * W1 := th_subst _
  have d1 : th W1 = r0 * W2 := th_subst _
  have d2 : th W2 = r0 * W3 := th_subst _
  have hS0 : (1 - (PowerSeries.X : ℝ⟦X⟧)) * r0 = 1 - 2 * (PowerSeries.X : ℝ⟦X⟧) := rho_spec
  have hS1' := congrArg th hS0
  simp only [th_mul, th_sub, th_one, th_X, th_ofNat] at hS1'
  have hS1 : -((PowerSeries.X : ℝ⟦X⟧) * r0) + (1 - (PowerSeries.X : ℝ⟦X⟧)) * r1 = -(2 * (PowerSeries.X : ℝ⟦X⟧)) := by linear_combination hS1'
  have hS2' := congrArg th hS1
  simp only [th_mul, th_sub, th_one, th_X, th_ofNat, th_add, th_neg] at hS2'
  have hS2 : -((PowerSeries.X : ℝ⟦X⟧) * r0) - 2 * (PowerSeries.X : ℝ⟦X⟧) * r1 + (1 - (PowerSeries.X : ℝ⟦X⟧)) * r2 = -(2 * (PowerSeries.X : ℝ⟦X⟧)) := by
    linear_combination hS2'
  have hGO' := congrArg (substAlgHom hasSubst_yF) GSer_ode
  simp only [map_mul, map_add, map_ofNat, coe_substAlgHom, subst_y_X] at hGO'
  have hGO : 32 * W3 = ySerF * (32 * W3 + 48 * W2 + 22 * W1 + 3 * W0) := hGO'
  have hy : ySerF = 4 * (PowerSeries.X : ℝ⟦X⟧) - 4 * (PowerSeries.X : ℝ⟦X⟧) ^ 2 := rfl
  rw [hy] at hGO
  have hV1 : th VSerF = r0 * W1 := d0
  have hV2 : th (th VSerF) = r1 * W1 + r0 ^ 2 * W2 := by
    rw [hV1, th_mul, d1]; ring
  have hV3 : th (th (th VSerF)) = r2 * W1 + 3 * r0 * r1 * W2 + r0 ^ 3 * W3 := by
    rw [hV2, th_add, th_mul, th_mul, d1, pow_two, th_mul, d2]; ring
  have hne : (1 - (PowerSeries.X : ℝ⟦X⟧)) ^ 5 * (32 * (1 - 2 * (PowerSeries.X : ℝ⟦X⟧)) ^ 2) ≠ 0 := by
    intro h
    rw [show (32 : ℝ⟦X⟧) = PowerSeries.C 32 from (map_ofNat _ 32).symm] at h
    have := congrArg PowerSeries.constantCoeff h
    simp at this
  apply (_root_.mul_eq_zero.1 ?_).resolve_left hne
  simp only [T]
  rw [hV3, hV2, hV1]
  have hW0 : VSerF = W0 := rfl
  rw [hW0]
  linear_combination (-8 * r0 ^ 3 * ((PowerSeries.X : ℝ⟦X⟧) - 1) ^ 7) * hGO
    + (256 * W1 * ((PowerSeries.X : ℝ⟦X⟧) - 1) ^ 6 * (2 * (PowerSeries.X : ℝ⟦X⟧) - 1) ^ 2) * hS2
    + (256 * ((PowerSeries.X : ℝ⟦X⟧) - 1) ^ 5 * (2 * (PowerSeries.X : ℝ⟦X⟧) - 1) ^ 2 * (W1 * (PowerSeries.X : ℝ⟦X⟧) + 3 * W2 * (PowerSeries.X : ℝ⟦X⟧) * r0 - 3 * W2 * r0)) * hS1
    + (-32 * (PowerSeries.X : ℝ⟦X⟧) * ((PowerSeries.X : ℝ⟦X⟧) - 1) ^ 5 * (3 * W0 * (PowerSeries.X : ℝ⟦X⟧) ^ 2 * r0 ^ 2 + 6 * W0 * (PowerSeries.X : ℝ⟦X⟧) ^ 2 * r0 + 12 * W0 * (PowerSeries.X : ℝ⟦X⟧) ^ 2
        - 6 * W0 * (PowerSeries.X : ℝ⟦X⟧) * r0 ^ 2 - 9 * W0 * (PowerSeries.X : ℝ⟦X⟧) * r0 - 12 * W0 * (PowerSeries.X : ℝ⟦X⟧) + 3 * W0 * r0 ^ 2 + 3 * W0 * r0
        + 3 * W0 + 22 * W1 * (PowerSeries.X : ℝ⟦X⟧) ^ 2 * r0 ^ 2 + 44 * W1 * (PowerSeries.X : ℝ⟦X⟧) ^ 2 * r0 + 64 * W1 * (PowerSeries.X : ℝ⟦X⟧) ^ 2
        - 44 * W1 * (PowerSeries.X : ℝ⟦X⟧) * r0 ^ 2 - 66 * W1 * (PowerSeries.X : ℝ⟦X⟧) * r0 - 64 * W1 * (PowerSeries.X : ℝ⟦X⟧) + 22 * W1 * r0 ^ 2
        + 22 * W1 * r0 + 16 * W1 + 48 * W2 * (PowerSeries.X : ℝ⟦X⟧) ^ 2 * r0 ^ 2 + 96 * W2 * (PowerSeries.X : ℝ⟦X⟧) ^ 2 * r0
        - 96 * W2 * (PowerSeries.X : ℝ⟦X⟧) * r0 ^ 2 - 144 * W2 * (PowerSeries.X : ℝ⟦X⟧) * r0 + 48 * W2 * r0 ^ 2 + 48 * W2 * r0)) * hS0

/-! ### The formal Clausen identity -/

/- `f² = G(4X - 4X²)` in `ℝ⟦X⟧`. -/
private lemma fSerF_sq_eq : fSerF * fSerF = VSerF := by
  have h := eq_zero_of_T (fSerF * fSerF - VSerF) (by rw [T_sub, T_fSerF_sq, T_VSerF, sub_zero]) ?_
  · exact sub_eq_zero.1 h
  · have hv : coeff 0 VSerF = 1 := by
      rw [VSerF, coeff_subst' hasSubst_yF, finsum_eq_single _ 0]
      · simp [GSer, c]
      · intro d hd
        simp [coeff_zero_eq_constantCoeff_apply, ySerF, zero_pow hd]
    rw [map_sub, hv]
    simp [coeff_mul, fSerF, ordinaryHypergeometricCoefficient]

/- **Clausen's relation for $_2F_1(1/4, 3/4; 1)$ as formal power series.** Let
$$
f = \sum_{n \ge 0} \frac{(1/4)_n (3/4)_n}{(n!)^2} X^n, \qquad
G = \sum_{n \ge 0} \frac{(1/2)_n (1/4)_n (3/4)_n}{(n!)^3} X^n
$$
in $\mathbb{R}[[X]]$, where $(x)_n = x(x+1)\cdots(x+n-1)$ is the rising factorial; these are the
coefficient series of ${}_2F_1(\tfrac14, \tfrac34; 1; \cdot)$ and
${}_3F_2(\tfrac12, \tfrac14, \tfrac34; 1, 1; \cdot)$. Then
$$
f^2 = G\bigl(4X(1 - X)\bigr),
$$
where the right side is the substitution of the power series $4X(1-X)$, which has zero constant
term, into $G$.

Source: J. Guillera, The fastest series for 1/π due to Ramanujan. Proofs from modular
polynomials, arXiv:1911.03968v13, §1.2 (Clausen's relation, case $s = 4$). -/
lemma powerSeries_clausen :
    PowerSeries.mk (ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 4) 1) ^ 2 =
      (PowerSeries.mk c).subst
        ((4 : ℝ⟦X⟧) * PowerSeries.X * (1 - PowerSeries.X)) := by
  have hy : (4 : ℝ⟦X⟧) * PowerSeries.X * (1 - PowerSeries.X) = ySerF := by
    simp only [ySerF]; ring
  rw [hy, sq]
  exact fSerF_sq_eq

end

end A329073.Ram
end

-- ===== RamClausen =====
section
/-
Derived from facebookresearch/atlas-lean, commit 1ee9d39b38b745e434e2322439e2528fcabf6004,
file MathlibExt/Analysis/Ramanujan/ReciprocalPi1103/ClausenAnalytic.lean.
Copyright (c) Meta Platforms, Inc. and affiliates. Licensed under the Apache License 2.0.
Modified for the A329073 project: converted to an ordinary Lean file, namespace changed,
the coefficients replaced by `A329073.Ram.c` and the series by `A329073.Ram.P`.
-/
/-!
# Clausen's relation for `₂F₁(1/4, 3/4; 1; x)` on the real line

For real `x` with `(1 - √2)/2 < x < 1/2`,
`₂F₁(1/4, 3/4; 1; x)² = ₃F₂(1/2, 1/4, 3/4; 1, 1; 4x(1 - x))`
(`clausen_relation`). Here `₂F₁` is Mathlib's `ordinaryHypergeometric` and `₃F₂` is the sum of
the generalized hypergeometric series `generalizedHypergeometricSeries {1/2, 1/4, 3/4} {1, 1}`;
on this interval `|x| < 1` and `|4x(1 - x)| < 1`, so both are sums of absolutely convergent
series.

The formal identity `powerSeries_clausen` gives the equality for `0 < x < 1/5`, where the
double series is absolutely convergent; the identity theorem for real analytic functions then
extends it to the whole interval.
-/


open PowerSeries Nat Filter Topology Set
namespace A329073.Ram

noncomputable section

/-! ### The power series of the formal identity -/

/- The power series of `₂F₁(1/4, 3/4; 1; ·)`. -/
private def fSer : ℝ⟦X⟧ := PowerSeries.mk (ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 4) 1)

/- The substituted polynomial `y = 4X(1 - X)`. -/
private def ySer : ℝ⟦X⟧ := 4 * PowerSeries.X * (1 - PowerSeries.X)

private lemma hasSubst_y : HasSubst ySer :=
  HasSubst.of_constantCoeff_zero' (by simp [ySer])

/- The pulled back series `G(4X(1 - X))`. -/
private def VSer : ℝ⟦X⟧ := (PowerSeries.mk c).subst ySer

private lemma fSer_sq_eqA : fSer * fSer = VSer := by
  rw [← sq]
  exact powerSeries_clausen

/-! ### The series of `₂F₁(1/4, 3/4; 1; ·)` -/

/- Mathlib's hypergeometric series for the parameters `1/4, 3/4, 1`. -/
private abbrev Fp : FormalMultilinearSeries ℝ ℝ ℝ :=
  ordinaryHypergeometricSeries ℝ (1 / 4 : ℝ) (3 / 4) 1

private lemma Fp_radius : Fp.radius = 1 := by
  apply ordinaryHypergeometricSeries_radius_eq_one
  intro k
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> linarith

private lemma Fp_apply (x : ℝ) (n : ℕ) :
    (Fp n fun _ => x) = ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 4) 1 n * x ^ n := by
  rw [Fp, ordinaryHypergeometricSeries_apply_eq, smul_eq_mul]

private lemma mem_eball_of_abs_lt {x : ℝ} {r : ENNReal} (hr : 1 ≤ r) (hx : |x| < 1) :
    x ∈ Metric.eball (0 : ℝ) r := by
  rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero]
  exact lt_of_lt_of_le (by rwa [ENNReal.ofReal_lt_one]) hr

private lemma F_eq_tsumA (x : ℝ) :
    ordinaryHypergeometric (1 / 4 : ℝ) (3 / 4) 1 x =
      ∑' n, ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 4) 1 n * x ^ n := by
  change Fp.sum x = _
  simp only [FormalMultilinearSeries.sum, Fp_apply]

private lemma summable_norm_A (x : ℝ) (hx : |x| < 1) :
    Summable fun n => ‖ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 4) 1 n * x ^ n‖ := by
  have := Fp.summable_norm_apply (x := x) (mem_eball_of_abs_lt (by rw [Fp_radius]) hx)
  simpa only [Fp_apply] using this

private lemma F_sq_eq_tsum (x : ℝ) (hx : |x| < 1) :
    ordinaryHypergeometric (1 / 4 : ℝ) (3 / 4) 1 x ^ 2 =
      ∑' m, coeff m (fSer * fSer) * x ^ m := by
  rw [F_eq_tsumA, sq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (summable_norm_A x hx)
      (summable_norm_A x hx)]
  refine tsum_congr fun m => ?_
  rw [coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp : p.1 + p.2 = m := by simpa using hp
  simp only [fSer, coeff_mk]
  rw [← hp, pow_add]
  ring

/-! ### Polynomials evaluated through their coefficients -/

private lemma hasSum_coe_poly (P : Polynomial ℝ) (x : ℝ) :
    HasSum (fun m => coeff m (P : ℝ⟦X⟧) * x ^ m) (P.eval x) := by
  rw [Polynomial.eval_eq_sum_range]
  have : HasSum (fun m => coeff m (P : ℝ⟦X⟧) * x ^ m)
      (∑ m ∈ Finset.range (P.natDegree + 1), coeff m (P : ℝ⟦X⟧) * x ^ m) :=
    hasSum_sum_of_ne_finset_zero ?_
  · simpa only [Polynomial.coeff_coe] using this
  · intro m hm
    simp only [Finset.mem_range, not_lt] at hm
    simp [Polynomial.coeff_coe,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < m)]

/- `4X - 4X²` as a polynomial (it equals `4X(1 - X)`). -/
private def yPoly : Polynomial ℝ :=
  Polynomial.C 4 * Polynomial.X - Polynomial.C 4 * Polynomial.X ^ 2

/- `4X + 4X²` as a polynomial (coefficientwise absolute value of `yPoly`). -/
private def yAbsPoly : Polynomial ℝ :=
  Polynomial.C 4 * Polynomial.X + Polynomial.C 4 * Polynomial.X ^ 2

private lemma yPoly_coe : (yPoly : ℝ⟦X⟧) = ySer := by
  simp only [yPoly, ySer, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_X, Polynomial.coe_pow]
  rw [map_ofNat]
  ring

private lemma abs_coeff_y_le (n : ℕ) : |coeff n ySer| ≤ coeff n (yAbsPoly : ℝ⟦X⟧) := by
  rw [← yPoly_coe, Polynomial.coeff_coe, Polynomial.coeff_coe]
  rcases n with _ | _ | _ | n <;>
    simp [yPoly, yAbsPoly, Polynomial.coeff_X, Polynomial.coeff_X_pow]

/- Coefficients of powers are dominated by the powers of a dominating series. -/
private lemma abs_coeff_pow_le (p q : ℝ⟦X⟧) (h : ∀ n, |coeff n p| ≤ coeff n q) (d : ℕ) :
    ∀ m, |coeff m (p ^ d)| ≤ coeff m (q ^ d) := by
  induction d with
  | zero =>
    intro m
    simp only [pow_zero, coeff_one]
    split_ifs <;> simp
  | succ d ih =>
    intro m
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (ih _) (h _) (abs_nonneg _) ((abs_nonneg _).trans (ih _))

private lemma coeff_ySer_pow_eq_zero {d m : ℕ} (h : m < d) : coeff m (ySer ^ d) = 0 := by
  have : ySer = PowerSeries.X * (4 - 4 * PowerSeries.X) := by simp only [ySer]; ring
  rw [this, mul_pow, coeff_X_pow_mul']
  split_ifs with h'
  · omega
  · rfl

/-! ### The rearrangement for small `x` -/

private lemma rhs_small (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 5) :
    ∑' d, c d * (4 * x * (1 - x)) ^ d = ∑' m, coeff m VSer * x ^ m := by
  set s : ℕ → ℕ → ℝ := fun d m => c d * (coeff m (ySer ^ d) * x ^ m) with hs
  set g : ℕ → ℕ → ℝ :=
    fun d m => c d * (coeff m ((yAbsPoly : ℝ⟦X⟧) ^ d) * x ^ m) with hg
  have hrow : ∀ d, HasSum (s d) (c d * (4 * x * (1 - x)) ^ d) := by
    intro d
    have := (hasSum_coe_poly (yPoly ^ d) x).mul_left (c d)
    simp only [Polynomial.coe_pow, yPoly_coe, Polynomial.eval_pow] at this
    have e : Polynomial.eval x yPoly = 4 * x * (1 - x) := by
      simp [yPoly]
      try ring
    rw [e] at this
    exact this
  have hgrow : ∀ d, HasSum (g d) (c d * (4 * x + 4 * x ^ 2) ^ d) := by
    intro d
    have := (hasSum_coe_poly (yAbsPoly ^ d) x).mul_left (c d)
    simp only [Polynomial.coe_pow, Polynomial.eval_pow] at this
    have e : Polynomial.eval x yAbsPoly = 4 * x + 4 * x ^ 2 := by
      simp [yAbsPoly]
    rw [e] at this
    exact this
  have hbound : ∀ d m, ‖s d m‖ ≤ g d m := by
    intro d m
    simp only [hs, hg, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (c_nonneg d),
      abs_of_nonneg (pow_nonneg hx0.le m)]
    gcongr
    · exact c_nonneg d
    · exact abs_coeff_pow_le _ _ abs_coeff_y_le d m
  have hg0 : 0 ≤ Function.uncurry g := by
    intro p
    exact (norm_nonneg _).trans (hbound p.1 p.2)
  have hr0 : 0 ≤ 4 * x + 4 * x ^ 2 := by positivity
  have hr1 : 4 * x + 4 * x ^ 2 < 1 := by nlinarith
  have hgsum : Summable (Function.uncurry g) := by
    rw [summable_prod_of_nonneg hg0]
    refine ⟨fun d => (hgrow d).summable, ?_⟩
    simp only [Function.uncurry_apply_pair, fun d => (hgrow d).tsum_eq]
    refine Summable.of_nonneg_of_le
      (fun d => mul_nonneg (c_nonneg d) (pow_nonneg hr0 d))
      (fun d => ?_) (summable_geometric_of_lt_one hr0 hr1)
    calc c d * (4 * x + 4 * x ^ 2) ^ d ≤ 1 * (4 * x + 4 * x ^ 2) ^ d :=
          mul_le_mul_of_nonneg_right (c_le_one d) (pow_nonneg hr0 d)
      _ = _ := one_mul _
  have hssum : Summable (Function.uncurry s) :=
    Summable.of_norm_bounded hgsum (fun p => hbound p.1 p.2)
  calc ∑' d, c d * (4 * x * (1 - x)) ^ d = ∑' d, ∑' m, s d m :=
        tsum_congr fun d => (hrow d).tsum_eq.symm
    _ = ∑' m, ∑' d, s d m := (hssum.tsum_comm).symm
    _ = ∑' m, coeff m VSer * x ^ m := by
      refine tsum_congr fun m => ?_
      have hz : ∀ d ∉ Finset.range (m + 1), s d m = 0 := by
        intro d hd
        simp only [Finset.mem_range, not_lt] at hd
        simp [hs, coeff_ySer_pow_eq_zero (by omega : m < d)]
      rw [tsum_eq_sum hz, VSer, coeff_subst' hasSubst_y,
        finsum_eq_sum_of_support_subset (s := Finset.range (m + 1)), Finset.sum_mul]
      · refine Finset.sum_congr rfl fun d _ => ?_
        simp [hs, smul_eq_mul]; ring
      · intro d hd
        simp only [Function.mem_support] at hd
        simp only [Finset.coe_range, Set.mem_Iio]
        by_contra hcon
        exact hd (by rw [coeff_ySer_pow_eq_zero (by omega), smul_zero])

/- Clausen's relation near `0`. -/
private lemma clausen_small (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 5) :
    ordinaryHypergeometric (1 / 4 : ℝ) (3 / 4) 1 x ^ 2 =
      ∑' d, c d * (4 * x * (1 - x)) ^ d := by
  rw [F_sq_eq_tsum x (by rw [abs_lt]; constructor <;> linarith), fSer_sq_eqA, rhs_small x hx0 hx1]

/-! ### Analytic continuation -/

/- The series of `₃F₂(1/2, 1/4, 3/4; 1, 1; ·)`. -/
private abbrev Gp : FormalMultilinearSeries ℝ ℝ ℝ := Gs

private lemma one_le_Gp_radius : 1 ≤ Gp.radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
  refine FormalMultilinearSeries.le_radius_of_bound _ 1 fun n => ?_
  rw [Gp, Gs, FormalMultilinearSeries.ofScalars_norm,
    Real.norm_eq_abs, abs_of_nonneg (c_nonneg n)]
  have hr' : (r : ℝ) < 1 := by exact_mod_cast (ENNReal.coe_lt_one_iff.mp hr)
  calc c n * (r : ℝ) ^ n ≤ 1 * 1 :=
        mul_le_mul (c_le_one n) (pow_le_one₀ r.2 hr'.le)
          (by positivity) zero_le_one
    _ = 1 := one_mul 1

/-- **Clausen's relation for $_2F_1(1/4, 3/4; 1)$.** For every real $x$ with
$(1 - \sqrt{2})/2 < x < 1/2$,
$$
{}_2F_1\Bigl(\tfrac14, \tfrac34; 1; x\Bigr)^2
  = {}_3F_2\Bigl(\tfrac12, \tfrac14, \tfrac34; 1, 1; 4x(1-x)\Bigr).
$$
Here ${}_2F_1$ is `ordinaryHypergeometric`, and ${}_3F_2(a; b; z)$ is the sum at $z$ of the
generalized hypergeometric series with upper parameters $a$ and lower parameters $b$, that is,
$$
{}_3F_2\Bigl(\tfrac12, \tfrac14, \tfrac34; 1, 1; z\Bigr)
  = \sum_{n \ge 0} \frac{(1/2)_n (1/4)_n (3/4)_n}{(n!)^3} z^n,
$$
with $(y)_n = y(y+1)\cdots(y+n-1)$ the rising factorial. On this interval $|x| < 1$ and
$|4x(1-x)| < 1$, so both sides are sums of absolutely convergent series; the interval is the set
of real $x < 1/2$ with $|4x(1-x)| < 1$.

Source: J. Guillera, The fastest series for 1/π due to Ramanujan. Proofs from modular
polynomials, arXiv:1911.03968v13, §1.2 (Clausen's relation, case $s = 4$, stated there for
$\operatorname{Re} x < 1/2$). -/
lemma clausen_relation (x : ℝ) (hx0 : (1 - Real.sqrt 2) / 2 < x) (hx1 : x < 1 / 2) :
    ordinaryHypergeometric (1 / 4 : ℝ) (3 / 4) 1 x ^ 2 =
      P (4 * x * (1 - x)) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs3 : Real.sqrt 2 < 3 := by nlinarith
  have hs1 : 1 < Real.sqrt 2 := by nlinarith
  set U := Ioo ((1 - Real.sqrt 2) / 2) (1 / 2 : ℝ) with hU
  have hyr : ∀ t ∈ U, |4 * t * (1 - t)| < 1 := by
    intro t ht
    obtain ⟨h0, h1⟩ := ht
    have hneg : (2 * t - 1 - Real.sqrt 2) * (2 * t - 1 + Real.sqrt 2) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by linarith)
    rw [abs_lt]; constructor <;> nlinarith
  have htr : ∀ t ∈ U, |t| < 1 := by
    intro t ht
    rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
  have hF :
      AnalyticOnNhd ℝ (fun t : ℝ => ordinaryHypergeometric (1 / 4 : ℝ) (3 / 4) 1 t ^ 2) U := by
    intro t ht
    have hb := Fp.hasFPowerSeriesOnBall (by rw [Fp_radius]; exact zero_lt_one)
    exact (hb.analyticAt_of_mem (mem_eball_of_abs_lt (by rw [Fp_radius]) (htr t ht))).pow 2
  have hG : AnalyticOnNhd ℝ (fun t : ℝ => Gp.sum (4 * t * (1 - t))) U := by
    intro t ht
    have hb := Gp.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one one_le_Gp_radius)
    have h1 : AnalyticAt ℝ Gp.sum (4 * t * (1 - t)) :=
      hb.analyticAt_of_mem (mem_eball_of_abs_lt one_le_Gp_radius (hyr t ht))
    have h2 : AnalyticAt ℝ (fun t : ℝ => 4 * t * (1 - t)) t := by fun_prop
    exact AnalyticAt.comp (f := fun t : ℝ => 4 * t * (1 - t)) h1 h2
  have hev : (fun t : ℝ => ordinaryHypergeometric (1 / 4 : ℝ) (3 / 4) 1 t ^ 2) =ᶠ[𝓝 (1 / 10 : ℝ)]
      (fun t : ℝ => Gp.sum (4 * t * (1 - t))) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10)
      (by norm_num : (1 / 10 : ℝ) < 1 / 5)] with t ht
    rw [clausen_small t ht.1 ht.2]; exact (P_eq_tsum _).symm
  have h10 : (1 / 10 : ℝ) ∈ U := ⟨by linarith, by norm_num⟩
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG isPreconnected_Ioo h10 hev ⟨hx0, hx1⟩

end

end A329073.Ram
end

-- ===== RamPullback =====
section
/-
Derived from facebookresearch/atlas-lean, commit 1ee9d39b38b745e434e2322439e2528fcabf6004,
file MathlibExt/Analysis/Ramanujan/ReciprocalPi1103/PullbackExtension.lean.
Copyright (c) Meta Platforms, Inc. and affiliates. Licensed under the Apache License 2.0.
Modified for the A329073 project: converted to an ordinary Lean file, namespace changed, and the
pullback statement generalized to a parametrized pair `(p, A)` with multiplier `√R`.
-/
open Filter Topology Finset Real

noncomputable section

namespace A329073.Ram

lemma F_ge_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) : 1 ≤ F x := by
  have hs : Summable (fun n => a n * x ^ n) :=
    ps_summable a 1 abs_a_le (abs_lt.mpr ⟨by linarith, hx1⟩)
  have h := hs.le_tsum 0 (fun n _ => mul_nonneg (a_nonneg n) (pow_nonneg hx0 n))
  rw [F_eq_tsum]
  simpa [a_zero] using h

lemma F_tendsto_zero : Tendsto F (𝓝 0) (𝓝 1) := by
  have h := (F_hasDerivAt (x := 0) (by simp)).continuousAt.tendsto
  rwa [F_zero] at h

lemma g_tendsto_zero : Tendsto g (𝓝 0) (𝓝 0) := by
  have h := (g_hasDerivAt (x := 0) (by simp)).continuousAt.tendsto
  have h0 : g 0 = 0 := by simp [g]
  rwa [h0] at h

/- A function that is constant on `(0,b)` and tends to `L` at `0⁺` equals `L` there. -/
lemma eq_of_const_of_tendsto {b L : ℝ} (f : ℝ → ℝ)
    (hc : ∀ x ∈ Set.Ioo (0 : ℝ) b, ∀ y ∈ Set.Ioo (0 : ℝ) b, f x = f y)
    (hl : Tendsto f (𝓝[>] 0) (𝓝 L)) : ∀ x ∈ Set.Ioo (0 : ℝ) b, f x = L := by
  intro x hx
  have hb : (0 : ℝ) < b := hx.1.trans hx.2
  have hev : f =ᶠ[𝓝[>] 0] fun _ => f x := by
    filter_upwards [Ioo_mem_nhdsGT hb] with y hy
    exact hc y hy x hx
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hl

lemma const_of_deriv_zero {b : ℝ} (f : ℝ → ℝ)
    (hd : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivAt f 0 x) :
    ∀ x ∈ Set.Ioo (0 : ℝ) b, ∀ y ∈ Set.Ioo (0 : ℝ) b, f x = f y := by
  intro x hx y hy
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) hx hy

/-- **Parametrized pullback, multiplier form.** Let `p` map `(0,b)` into `(0,1)`, `A` into
`(-1,1)`, `N ≠ 0`. If `N² p(1-p) A' = d A(1-A) p'`, `K p' = p(1-p) N'` and
`K' = (3/16)(p' N - d A'/N)` on `(0,b)`, and `p, A, K → 0`, `N → 1` at `0⁺`, then
`F(A) N = F(p)` on `(0,b)`. -/
lemma pullback_core {b d : ℝ} (p pd A Ad N Nd K Kd : ℝ → ℝ)
    (hp : ∀ x ∈ Set.Ioo (0 : ℝ) b, p x ∈ Set.Ioo (0 : ℝ) 1)
    (hA : ∀ x ∈ Set.Ioo (0 : ℝ) b, |A x| < 1)
    (hN : ∀ x ∈ Set.Ioo (0 : ℝ) b, N x ≠ 0)
    (hpd0 : ∀ x ∈ Set.Ioo (0 : ℝ) b, pd x ≠ 0)
    (hpd : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivAt p (pd x) x)
    (hAd : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivAt A (Ad x) x)
    (hNd : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivAt N (Nd x) x)
    (hKd : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivAt K (Kd x) x)
    (hrel : ∀ x ∈ Set.Ioo (0 : ℝ) b,
      N x ^ 2 * (p x * (1 - p x) * Ad x) = d * (A x * (1 - A x)) * pd x)
    (hK : ∀ x ∈ Set.Ioo (0 : ℝ) b, K x * pd x = p x * (1 - p x) * Nd x)
    (hode : ∀ x ∈ Set.Ioo (0 : ℝ) b, Kd x = 3 / 16 * (pd x * N x - d * Ad x / N x))
    (hp0 : Tendsto p (𝓝[>] 0) (𝓝 0)) (hA0 : Tendsto A (𝓝[>] 0) (𝓝 0))
    (hN0 : Tendsto N (𝓝[>] 0) (𝓝 1)) (hK0 : Tendsto K (𝓝[>] 0) (𝓝 0)) :
    ∀ x ∈ Set.Ioo (0 : ℝ) b, F (A x) * N x = F (p x) := by
  have hpabs : ∀ x ∈ Set.Ioo (0 : ℝ) b, |p x| < 1 := fun x hx =>
    abs_lt.mpr ⟨by linarith [(hp x hx).1], (hp x hx).2⟩
  have hFp : ∀ x ∈ Set.Ioo (0 : ℝ) b, 0 < F (p x) := fun x hx =>
    lt_of_lt_of_le one_pos (F_ge_one (hp x hx).1.le (hp x hx).2)
  set Φ : ℝ → ℝ := fun t => F (A t) * N t with hΦ
  set Φd : ℝ → ℝ := fun t => F1 (A t) * Ad t * N t + F (A t) * Nd t with hΦd
  set Y : ℝ → ℝ := fun t => d * g (A t) / N t + K t * F (A t) with hY
  have hΦD : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivAt Φ (Φd x) x := fun x hx =>
    ((F_hasDerivAt (hA x hx)).comp x (hAd x hx)).fun_mul (hNd x hx)
  -- `p' Y = p(1-p) Φ'`
  have hYΦ : ∀ x ∈ Set.Ioo (0 : ℝ) b, pd x * Y x = p x * (1 - p x) * Φd x := by
    intro x hx
    have hN0 := hN x hx
    have e : pd x * Y x - p x * (1 - p x) * Φd x =
        F1 (A x) / N x * (d * (A x * (1 - A x)) * pd x - N x ^ 2 * (p x * (1 - p x) * Ad x))
          + F (A x) * (K x * pd x - p x * (1 - p x) * Nd x) := by
      simp only [hY, hΦd, g]
      field_simp
      ring
    rw [hrel x hx, hK x hx] at e
    simp only [sub_self, mul_zero, add_zero] at e
    linarith
  -- `Y' = (3/16) p' Φ`
  have hYD : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivAt Y (3 / 16 * pd x * Φ x) x := by
    intro x hx
    have hN0 := hN x hx
    have h1 := (((g_hasDerivAt (hA x hx)).comp x (hAd x hx)).const_mul d).fun_div (hNd x hx) hN0
    have h2 := (hKd x hx).fun_mul ((F_hasDerivAt (hA x hx)).comp x (hAd x hx))
    refine (h1.fun_add h2).congr_deriv ?_
    have b2 : (K x * Ad x - d * (A x * (1 - A x)) * Nd x / N x ^ 2) * pd x = 0 := by
      have e : (K x * Ad x - d * (A x * (1 - A x)) * Nd x / N x ^ 2) * pd x =
          Ad x * (K x * pd x - p x * (1 - p x) * Nd x)
            - Nd x / N x ^ 2 * (d * (A x * (1 - A x)) * pd x
              - N x ^ 2 * (p x * (1 - p x) * Ad x)) := by
        field_simp
        ring
      rw [e, hrel x hx, hK x hx]
      ring
    have b2' := (mul_eq_zero.1 b2).resolve_right (hpd0 x hx)
    apply sub_eq_zero.1
    calc _ = F (A x) * (Kd x - 3 / 16 * (pd x * N x - d * Ad x / N x))
          + F1 (A x) * (K x * Ad x - d * (A x * (1 - A x)) * Nd x / N x ^ 2) := by
          simp only [g, Function.comp, hΦ]
          field_simp
          ring
      _ = 0 := by rw [hode x hx, b2']; ring
  -- the Wronskian `F(p) Y - g(p) Φ` vanishes
  set Wr : ℝ → ℝ := fun t => F (p t) * Y t - g (p t) * Φ t with hWr
  have hWd : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivAt Wr 0 x := by
    intro x hx
    have h1 := (F_hasDerivAt (hpabs x hx)).comp x (hpd x hx)
    have h2 := (g_hasDerivAt (hpabs x hx)).comp x (hpd x hx)
    have := (h1.fun_mul (hYD x hx)).fun_sub (h2.fun_mul (hΦD x hx))
    refine this.congr_deriv ?_
    have := hYΦ x hx
    simp only [g, Function.comp]
    linear_combination (F1 (p x)) * this
  have hlimF : Tendsto (fun t => F (A t)) (𝓝[>] 0) (𝓝 1) := F_tendsto_zero.comp hA0
  have hlimY : Tendsto Y (𝓝[>] 0) (𝓝 0) := by
    have := (((g_tendsto_zero.comp hA0).const_mul d).div hN0 one_ne_zero).add (hK0.mul hlimF)
    simpa using this
  have hlimW : Tendsto Wr (𝓝[>] 0) (𝓝 0) := by
    have := ((F_tendsto_zero.comp hp0).mul hlimY).sub ((g_tendsto_zero.comp hp0).mul
      (hlimF.mul hN0))
    simpa using this
  have hW0 := eq_of_const_of_tendsto Wr (const_of_deriv_zero Wr hWd) hlimW
  -- hence `Φ / F(p)` is constant
  have hrd : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivAt (fun t => Φ t / F (p t)) 0 x := by
    intro x hx
    have h := (hΦD x hx).fun_div ((F_hasDerivAt (hpabs x hx)).comp x (hpd x hx))
      (hFp x hx).ne'
    refine h.congr_deriv ?_
    have hw := hW0 x hx
    have hy := hYΦ x hx
    simp only [hWr, g] at hw
    have hpos : 0 < p x * (1 - p x) := mul_pos (hp x hx).1 (by linarith [(hp x hx).2])
    have key : p x * (1 - p x) * (Φd x * F (p x) - Φ x * (F1 (p x) * pd x)) = 0 := by
      linear_combination (-(F (p x))) * hy + pd x * hw
    have key' := (mul_eq_zero.1 key).resolve_left hpos.ne'
    show (Φd x * F (p x) - Φ x * (F1 (p x) * pd x)) / F (p x) ^ 2 = 0
    rw [key', zero_div]
  have hrl : Tendsto (fun t => Φ t / F (p t)) (𝓝[>] 0) (𝓝 1) := by
    have h : Tendsto (fun t => Φ t / F (p t)) (𝓝[>] 0) (𝓝 (1 * 1 / 1)) :=
      (hlimF.mul hN0).div (F_tendsto_zero.comp hp0) one_ne_zero
    rwa [mul_one, div_one] at h
  intro x hx
  have := eq_of_const_of_tendsto _ (const_of_deriv_zero _ hrd) hrl x hx
  have hF := (hFp x hx).ne'
  field_simp at this
  simpa [hΦ] using this

/-- **Parametrized pullback, square root form.** Let `p` map `(0,b)` into `(0,1)`, `A` into
`(-1,1)`, and `R > 0`. If `R p(1-p) A' = d A(1-A) p'`, `2 k p' = p(1-p) R'` and
`k' R - k R'/2 = (3/16)(p' R² - d A' R)` on `(0,b)`, and `p, A, k → 0`, `R → 1` at `0⁺`, then
`F(A) √R = F(p)` on `(0,b)`. -/
lemma pullback_general {b d : ℝ} (p pd A Ad R Rd k kd : ℝ → ℝ)
    (hp : ∀ x ∈ Set.Ioo (0 : ℝ) b, p x ∈ Set.Ioo (0 : ℝ) 1)
    (hA : ∀ x ∈ Set.Ioo (0 : ℝ) b, |A x| < 1)
    (hR : ∀ x ∈ Set.Ioo (0 : ℝ) b, 0 < R x)
    (hpd0 : ∀ x ∈ Set.Ioo (0 : ℝ) b, pd x ≠ 0)
    (hpd : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivAt p (pd x) x)
    (hAd : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivAt A (Ad x) x)
    (hRd : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivAt R (Rd x) x)
    (hkd : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivAt k (kd x) x)
    (hrel : ∀ x ∈ Set.Ioo (0 : ℝ) b,
      R x * (p x * (1 - p x) * Ad x) = d * (A x * (1 - A x)) * pd x)
    (hk : ∀ x ∈ Set.Ioo (0 : ℝ) b, 2 * k x * pd x = p x * (1 - p x) * Rd x)
    (hode : ∀ x ∈ Set.Ioo (0 : ℝ) b,
      kd x * R x - k x * Rd x / 2 = 3 / 16 * (pd x * R x ^ 2 - d * Ad x * R x))
    (hp0 : Tendsto p (𝓝[>] 0) (𝓝 0)) (hA0 : Tendsto A (𝓝[>] 0) (𝓝 0))
    (hR0 : Tendsto R (𝓝[>] 0) (𝓝 1)) (hk0 : Tendsto k (𝓝[>] 0) (𝓝 0)) :
    ∀ x ∈ Set.Ioo (0 : ℝ) b, F (A x) * √(R x) = F (p x) := by
  have hNpos : ∀ x ∈ Set.Ioo (0 : ℝ) b, 0 < √(R x) := fun x hx => Real.sqrt_pos.2 (hR x hx)
  have hNsq : ∀ x ∈ Set.Ioo (0 : ℝ) b, √(R x) ^ 2 = R x := fun x hx => Real.sq_sqrt (hR x hx).le
  have hN0 : Tendsto (fun t => √(R t)) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun t => √(R t)) (𝓝[>] 0) (𝓝 √1) := (Real.continuous_sqrt.tendsto 1).comp hR0
    rwa [Real.sqrt_one] at this
  refine pullback_core p pd A Ad (fun t => √(R t)) (fun t => Rd t / (2 * √(R t)))
    (fun t => k t / √(R t))
    (fun t => (kd t * √(R t) - k t * (Rd t / (2 * √(R t)))) / √(R t) ^ 2)
    hp hA (fun x hx => (hNpos x hx).ne') hpd0 hpd hAd
    (fun x hx => (hRd x hx).sqrt (hR x hx).ne')
    (fun x hx => (hkd x hx).fun_div ((hRd x hx).sqrt (hR x hx).ne') (hNpos x hx).ne')
    (fun x hx => by (try beta_reduce); rw [hNsq x hx]; exact hrel x hx) ?_ ?_ hp0 hA0 hN0 ?_
  · intro x hx
    try beta_reduce
    have h0 := (hNpos x hx).ne'
    have e : k x / √(R x) * pd x - p x * (1 - p x) * (Rd x / (2 * √(R x))) =
        (2 * k x * pd x - p x * (1 - p x) * Rd x) / (2 * √(R x)) := by
      field_simp
      try ring
    rw [hk x hx, sub_self, zero_div] at e
    linarith
  · intro x hx
    try beta_reduce
    have h0 := (hNpos x hx).ne'
    have hode' := hode x hx
    have hNsq' := hNsq x hx
    generalize √(R x) = N at h0 hNsq' ⊢
    rw [← hNsq'] at hode'
    have e : (kd x * N - k x * (Rd x / (2 * N))) / N ^ 2 -
        3 / 16 * (pd x * N - d * Ad x / N) =
        (kd x * N ^ 2 - k x * Rd x / 2 - 3 / 16 * (pd x * (N ^ 2) ^ 2 - d * Ad x * N ^ 2)) /
          N ^ 3 := by
      field_simp
      try ring
    rw [hode', sub_self, zero_div] at e
    linarith
  · have : Tendsto (fun t => k t / √(R t)) (𝓝[>] 0) (𝓝 (0 / 1)) := hk0.div hN0 one_ne_zero
    rwa [zero_div] at this

/-- First-order data of a pullback identity at an interior point. -/
lemma pullback_jet {b : ℝ} {p pd A Ad R Rd : ℝ → ℝ} {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) b)
    (hid : ∀ x ∈ Set.Ioo (0 : ℝ) b, F (A x) * √(R x) = F (p x))
    (hp : |p u| < 1) (hA : |A u| < 1) (hR : 0 < R u)
    (hpd : HasDerivAt p (pd u) u) (hAd : HasDerivAt A (Ad u) u) (hRd : HasDerivAt R (Rd u) u) :
    F (A u) * √(R u) = F (p u) ∧
      F1 (A u) * Ad u * √(R u) + F (A u) * (Rd u / (2 * √(R u))) = F1 (p u) * pd u := by
  refine ⟨hid u hu, ?_⟩
  have hl := ((F_hasDerivAt hA).comp u hAd).fun_mul (hRd.sqrt hR.ne')
  have hr := (F_hasDerivAt hp).comp u hpd
  have hev : (fun x => F (A x) * √(R x)) =ᶠ[𝓝 u] (fun x => F (p x)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with x hx
    exact hid x hx
  exact hl.unique (hr.congr_of_eventuallyEq hev)

lemma tendsto_of_hasDerivAt_zero {f : ℝ → ℝ} {f' L : ℝ} (h : HasDerivAt f f' 0) (hL : f 0 = L) :
    Tendsto f (𝓝[>] 0) (𝓝 L) :=
  hL ▸ h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

end A329073.Ram
end
end

-- ===== RamDeg2 =====
section
/-
A329073 project: the two branches of the degree-2 transformation of `₂F₁(1/4, 3/4; 1; ·)`,
  F(t²) √(1+3t) = F(8t(1+t)/(1+3t)²)  and  F(-8t(1-t)/(1-3t)²) √(1/(1-3t)) = F(t²),
proved with `pullback_general` (which is derived from facebookresearch/atlas-lean,
commit 1ee9d39b38b745e434e2322439e2528fcabf6004, Apache License 2.0).
-/
open Filter Topology Real

noncomputable section

namespace A329073.Ram

lemma hd_lin (a b t : ℝ) : HasDerivAt (fun t : ℝ => a + b * t) b t := by
  have := ((hasDerivAt_id' t).const_mul b).const_add a
  simpa using this

lemma hd_of {f g : ℝ → ℝ} {f' g' x : ℝ} (h : HasDerivAt g g' x) (hf : ∀ y, f y = g y)
    (hd : f' = g') : HasDerivAt f f' x := by
  rw [show f = g from funext hf, hd]
  exact h

lemma hd_sq (t : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t :=
  hd_of ((hasDerivAt_id' t).fun_pow 2) (fun y => rfl) (by norm_num)

/-! ### Positive branch -/

lemma hd_p2 {t : ℝ} (ht : 1 + 3 * t ≠ 0) :
    HasDerivAt (fun t : ℝ => 8 * t * (1 + t) / (1 + 3 * t) ^ 2) (8 * (1 - t) / (1 + 3 * t) ^ 3) t := by
  have h1 := ((hasDerivAt_id' t).const_mul 8).fun_mul (hd_lin 1 1 t)
  have h2 := (hd_lin 1 3 t).fun_pow 2
  refine hd_of (h1.fun_div h2 (pow_ne_zero 2 ht)) (fun y => by ring) ?_
  try simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
  rw [div_eq_div_iff (pow_ne_zero 3 ht) (pow_ne_zero 2 (pow_ne_zero 2 ht))]
  ring

lemma hd_k2 {t : ℝ} (ht : 1 + 3 * t ≠ 0) :
    HasDerivAt (fun t : ℝ => 3 * t * (1 - t ^ 2) / (2 * (1 + 3 * t)))
      (3 * (1 - 3 * t ^ 2 - 6 * t ^ 3) / (2 * (1 + 3 * t) ^ 2)) t := by
  have h1 := ((hasDerivAt_id' t).const_mul 3).fun_mul ((hd_sq t).const_sub 1)
  have h2 := (hd_lin 1 3 t).const_mul 2
  refine hd_of (h1.fun_div h2 (mul_ne_zero two_ne_zero ht)) (fun y => by ring) ?_
  try simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
  rw [div_eq_div_iff (mul_ne_zero two_ne_zero (pow_ne_zero 2 ht))
    (pow_ne_zero 2 (mul_ne_zero two_ne_zero ht))]
  ring

/-- `F(t²) √(1+3t) = F(8t(1+t)/(1+3t)²)` for `0 < t < 1/2`. -/
lemma deg2_pos : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
    F (t ^ 2) * √(1 + 3 * t) = F (8 * t * (1 + t) / (1 + 3 * t) ^ 2) := by
  have hpos : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), 1 + 3 * t ≠ 0 := fun t ht => by
    linarith [ht.1]
  refine pullback_general (b := 1 / 2) (d := 2)
    (fun t => 8 * t * (1 + t) / (1 + 3 * t) ^ 2) (fun t => 8 * (1 - t) / (1 + 3 * t) ^ 3)
    (fun t => t ^ 2) (fun t => 2 * t) (fun t => 1 + 3 * t) (fun _ => 3)
    (fun t => 3 * t * (1 - t ^ 2) / (2 * (1 + 3 * t)))
    (fun t => 3 * (1 - 3 * t ^ 2 - 6 * t ^ 3) / (2 * (1 + 3 * t) ^ 2))
    ?_ ?_ ?_ ?_ (fun t ht => hd_p2 (hpos t ht)) (fun t _ => hd_sq t) (fun t _ => hd_lin 1 3 t)
    (fun t ht => hd_k2 (hpos t ht)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro t ht
    try beta_reduce
    obtain ⟨h0, h1⟩ := ht
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    nlinarith
  · intro t ht
    try beta_reduce
    obtain ⟨h0, h1⟩ := ht
    rw [abs_lt]; constructor <;> nlinarith
  · intro t ht
    try beta_reduce
    linarith [ht.1]
  · intro t ht
    try beta_reduce
    obtain ⟨h0, h1⟩ := ht
    have : 0 < 8 * (1 - t) / (1 + 3 * t) ^ 3 := by
      apply div_pos <;> [linarith; positivity]
    exact this.ne'
  · intro t ht
    try beta_reduce
    have := hpos t ht
    field_simp
    ring
  · intro t ht
    try beta_reduce
    have := hpos t ht
    field_simp
    ring
  · intro t ht
    try beta_reduce
    have := hpos t ht
    field_simp
    ring
  · exact tendsto_of_hasDerivAt_zero (hd_p2 (by norm_num)) (by norm_num)
  · exact tendsto_of_hasDerivAt_zero (hd_sq 0) (by norm_num)
  · exact tendsto_of_hasDerivAt_zero (hd_lin 1 3 0) (by norm_num)
  · exact tendsto_of_hasDerivAt_zero (hd_k2 (by norm_num)) (by norm_num)

/-! ### Negative branch -/

lemma hd_A2m {t : ℝ} (ht : 1 - 3 * t ≠ 0) :
    HasDerivAt (fun t : ℝ => -8 * t * (1 - t) / (1 - 3 * t) ^ 2)
      (-8 * (1 + t) / (1 - 3 * t) ^ 3) t := by
  have ht' : 1 + -3 * t ≠ 0 := by intro h; apply ht; linarith
  have h1 := ((hasDerivAt_id' t).const_mul (-8)).fun_mul (hd_lin 1 (-1) t)
  have h2 := (hd_lin 1 (-3) t).fun_pow 2
  refine hd_of (h1.fun_div h2 (pow_ne_zero 2 ht')) (fun y => by ring) ?_
  try simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
  rw [div_eq_div_iff (pow_ne_zero 3 ht) (pow_ne_zero 2 (pow_ne_zero 2 ht'))]
  ring

lemma hd_R2m {t : ℝ} (ht : 1 - 3 * t ≠ 0) :
    HasDerivAt (fun t : ℝ => 1 / (1 - 3 * t)) (3 / (1 - 3 * t) ^ 2) t := by
  have ht' : 1 + -3 * t ≠ 0 := by intro h; apply ht; linarith
  refine hd_of ((hasDerivAt_const t (1 : ℝ)).fun_div (hd_lin 1 (-3) t) ht') (fun y => by ring) ?_
  rw [div_eq_div_iff (pow_ne_zero 2 ht) (pow_ne_zero 2 ht')]
  ring

lemma hd_k2m {t : ℝ} (ht : 1 - 3 * t ≠ 0) :
    HasDerivAt (fun t : ℝ => 3 * t * (1 - t ^ 2) / (4 * (1 - 3 * t) ^ 2))
      (3 * (3 * t ^ 3 - 3 * t ^ 2 + 3 * t + 1) / (4 * (1 - 3 * t) ^ 3)) t := by
  have ht' : 1 + -3 * t ≠ 0 := by intro h; apply ht; linarith
  have h1 := ((hasDerivAt_id' t).const_mul 3).fun_mul ((hd_sq t).const_sub 1)
  have h2 := ((hd_lin 1 (-3) t).fun_pow 2).const_mul 4
  refine hd_of (h1.fun_div h2 (mul_ne_zero four_ne_zero (pow_ne_zero 2 ht'))) (fun y => by ring) ?_
  try simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
  rw [div_eq_div_iff (mul_ne_zero four_ne_zero (pow_ne_zero 3 ht))
    (pow_ne_zero 2 (mul_ne_zero four_ne_zero (pow_ne_zero 2 ht')))]
  ring

/-- `F(-8t(1-t)/(1-3t)²) √(1/(1-3t)) = F(t²)` for `0 < t < 1/50`. -/
lemma deg2_neg : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 50),
    F (-8 * t * (1 - t) / (1 - 3 * t) ^ 2) * √(1 / (1 - 3 * t)) = F (t ^ 2) := by
  have hpos : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 50), 1 - 3 * t ≠ 0 := fun t ht => by
    linarith [ht.2]
  refine pullback_general (b := 1 / 50) (d := 1 / 2)
    (fun t => t ^ 2) (fun t => 2 * t)
    (fun t => -8 * t * (1 - t) / (1 - 3 * t) ^ 2) (fun t => -8 * (1 + t) / (1 - 3 * t) ^ 3)
    (fun t => 1 / (1 - 3 * t)) (fun t => 3 / (1 - 3 * t) ^ 2)
    (fun t => 3 * t * (1 - t ^ 2) / (4 * (1 - 3 * t) ^ 2))
    (fun t => 3 * (3 * t ^ 3 - 3 * t ^ 2 + 3 * t + 1) / (4 * (1 - 3 * t) ^ 3))
    ?_ ?_ ?_ ?_ (fun t _ => hd_sq t) (fun t ht => hd_A2m (hpos t ht))
    (fun t ht => hd_R2m (hpos t ht)) (fun t ht => hd_k2m (hpos t ht)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro t ht
    try beta_reduce
    obtain ⟨h0, h1⟩ := ht
    constructor <;> nlinarith
  · intro t ht
    try beta_reduce
    obtain ⟨h0, h1⟩ := ht
    have hd : 0 < (1 - 3 * t) ^ 2 := by nlinarith
    rw [abs_lt, lt_div_iff₀ hd, div_lt_iff₀ hd]
    constructor <;> nlinarith
  · intro t ht
    try beta_reduce
    obtain ⟨h0, h1⟩ := ht
    apply div_pos one_pos
    linarith
  · intro t ht
    try beta_reduce
    exact (mul_pos two_pos ht.1).ne'
  · intro t ht
    try beta_reduce
    have := hpos t ht
    field_simp
    ring
  · intro t ht
    try beta_reduce
    have := hpos t ht
    field_simp
    ring
  · intro t ht
    try beta_reduce
    have := hpos t ht
    field_simp
    ring
  · exact tendsto_of_hasDerivAt_zero (hd_sq 0) (by norm_num)
  · exact tendsto_of_hasDerivAt_zero (hd_A2m (by norm_num)) (by norm_num)
  · exact tendsto_of_hasDerivAt_zero (hd_R2m (by norm_num)) (by norm_num)
  · exact tendsto_of_hasDerivAt_zero (hd_k2m (by norm_num)) (by norm_num)

end A329073.Ram
end
end

-- ===== RamDeg5 =====
section
/-
A329073 project: the degree-5 transformation of `₂F₁(1/4, 3/4; 1; ·)` in the Hauptmodul
`w = η(2τ)η(10τ)³/(η(τ)³η(5τ))` of `Γ₀(10)`:
  F(A5 w) √(R5 w) = F(p5 w)  for `0 < w < 1`,
proved with `pullback_general` (which is derived from facebookresearch/atlas-lean,
commit 1ee9d39b38b745e434e2322439e2528fcabf6004, Apache License 2.0).
-/
open Filter Topology Real

noncomputable section

namespace A329073.Ram

def p5 (w : ℝ) : ℝ :=
  64 * w * (1 + 5 * w) ^ 5 / ((1 + 8 * w + 20 * w ^ 2) * (1 + 30 * w + 100 * w ^ 2) ^ 2)
def p5d (w : ℝ) : ℝ :=
  64 * (1 + 5 * w) ^ 4 / ((1 + 8 * w + 20 * w ^ 2) ^ 2 * (1 + 30 * w + 100 * w ^ 2) ^ 3)
def A5 (w : ℝ) : ℝ :=
  64 * w ^ 5 * (1 + 5 * w) / ((1 + 6 * w + 4 * w ^ 2) ^ 2 * (1 + 8 * w + 20 * w ^ 2))
def A5d (w : ℝ) : ℝ :=
  320 * w ^ 4 * (1 + 4 * w) ^ 4 / ((1 + 6 * w + 4 * w ^ 2) ^ 3 * (1 + 8 * w + 20 * w ^ 2) ^ 2)
def R5 (w : ℝ) : ℝ := (1 + 30 * w + 100 * w ^ 2) / (1 + 6 * w + 4 * w ^ 2)
def R5d (w : ℝ) : ℝ := 24 * (1 + 8 * w + 20 * w ^ 2) / (1 + 6 * w + 4 * w ^ 2) ^ 2
def k5 (w : ℝ) : ℝ := 12 * w * (1 + 4 * w) * (1 + 5 * w) * (1 + 8 * w + 20 * w ^ 2) /
  ((1 + 6 * w + 4 * w ^ 2) ^ 2 * (1 + 30 * w + 100 * w ^ 2))
def k5d (w : ℝ) : ℝ := -12 * (160000 * w ^ 8 + 32000 * w ^ 7 - 90400 * w ^ 6 - 63120 * w ^ 5
  - 18912 * w ^ 4 - 3276 * w ^ 3 - 374 * w ^ 2 - 28 * w - 1) /
  ((1 + 6 * w + 4 * w ^ 2) ^ 3 * (1 + 30 * w + 100 * w ^ 2) ^ 2)

lemma hd_quad (a b c w : ℝ) : HasDerivAt (fun w : ℝ => a + b * w + c * w ^ 2) (b + 2 * c * w) w := by
  refine hd_of (((hasDerivAt_id' w).const_mul b |>.const_add a).fun_add ((hd_sq w).const_mul c))
    (fun y => by ring) ?_
  try simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
  ring

/-- Nonvanishing of the quadratic factors near `[0, 1]`. -/
lemma quad_pos {a b c w : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hw : 0 ≤ w) :
    0 < a + b * w + c * w ^ 2 := by positivity

lemma hd_p5 {w : ℝ} (h6 : 1 + 8 * w + 20 * w ^ 2 ≠ 0) (h30 : 1 + 30 * w + 100 * w ^ 2 ≠ 0) :
    HasDerivAt p5 (p5d w) w := by
  have h1 := ((hasDerivAt_id' w).const_mul 64).fun_mul ((hd_lin 1 5 w).fun_pow 5)
  have h2 := (hd_quad 1 8 20 w).fun_mul ((hd_quad 1 30 100 w).fun_pow 2)
  refine hd_of (h1.fun_div h2 (mul_ne_zero h6 (pow_ne_zero 2 h30))) (fun y => by unfold p5; ring) ?_
  unfold p5d
  try simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
  rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 h6) (pow_ne_zero 3 h30))
    (pow_ne_zero 2 (mul_ne_zero h6 (pow_ne_zero 2 h30)))]
  ring

lemma hd_A5 {w : ℝ} (h4 : 1 + 6 * w + 4 * w ^ 2 ≠ 0) (h8 : 1 + 8 * w + 20 * w ^ 2 ≠ 0) :
    HasDerivAt A5 (A5d w) w := by
  have h1 := (((hasDerivAt_id' w).fun_pow 5).const_mul 64).fun_mul (hd_lin 1 5 w)
  have h2 := ((hd_quad 1 6 4 w).fun_pow 2).fun_mul (hd_quad 1 8 20 w)
  refine hd_of (h1.fun_div h2 (mul_ne_zero (pow_ne_zero 2 h4) h8)) (fun y => by unfold A5; ring) ?_
  unfold A5d
  try simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
  rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 3 h4) (pow_ne_zero 2 h8))
    (pow_ne_zero 2 (mul_ne_zero (pow_ne_zero 2 h4) h8))]
  ring

lemma hd_R5 {w : ℝ} (h4 : 1 + 6 * w + 4 * w ^ 2 ≠ 0) : HasDerivAt R5 (R5d w) w := by
  refine hd_of ((hd_quad 1 30 100 w).fun_div (hd_quad 1 6 4 w) h4) (fun y => by unfold R5; ring) ?_
  unfold R5d
  rw [div_eq_div_iff (pow_ne_zero 2 h4) (pow_ne_zero 2 h4)]
  ring

lemma hd_k5 {w : ℝ} (h4 : 1 + 6 * w + 4 * w ^ 2 ≠ 0) (h30 : 1 + 30 * w + 100 * w ^ 2 ≠ 0) :
    HasDerivAt k5 (k5d w) w := by
  have h1 := ((((hasDerivAt_id' w).const_mul 12).fun_mul (hd_lin 1 4 w)).fun_mul
    (hd_lin 1 5 w)).fun_mul (hd_quad 1 8 20 w)
  have h2 := ((hd_quad 1 6 4 w).fun_pow 2).fun_mul (hd_quad 1 30 100 w)
  refine hd_of (h1.fun_div h2 (mul_ne_zero (pow_ne_zero 2 h4) h30)) (fun y => by unfold k5; ring) ?_
  unfold k5d
  try simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
  rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 3 h4) (pow_ne_zero 2 h30))
    (pow_ne_zero 2 (mul_ne_zero (pow_ne_zero 2 h4) h30))]
  ring

set_option maxRecDepth 20000 in
/-- `F(A5 w) √(R5 w) = F(p5 w)` for `0 < w < 1`. -/
lemma deg5 : ∀ w ∈ Set.Ioo (0 : ℝ) 1, F (A5 w) * √(R5 w) = F (p5 w) := by
  have q4 : ∀ w ∈ Set.Ioo (0 : ℝ) 1, 0 < 1 + 6 * w + 4 * w ^ 2 := fun w hw =>
    quad_pos one_pos (by norm_num) (by norm_num) hw.1.le
  have q8 : ∀ w ∈ Set.Ioo (0 : ℝ) 1, 0 < 1 + 8 * w + 20 * w ^ 2 := fun w hw =>
    quad_pos one_pos (by norm_num) (by norm_num) hw.1.le
  have q30 : ∀ w ∈ Set.Ioo (0 : ℝ) 1, 0 < 1 + 30 * w + 100 * w ^ 2 := fun w hw =>
    quad_pos one_pos (by norm_num) (by norm_num) hw.1.le
  refine pullback_general (b := 1) (d := 5) p5 p5d A5 A5d R5 R5d k5 k5d ?_ ?_ ?_ ?_
    (fun w hw => hd_p5 (q8 w hw).ne' (q30 w hw).ne') (fun w hw => hd_A5 (q4 w hw).ne' (q8 w hw).ne')
    (fun w hw => hd_R5 (q4 w hw).ne') (fun w hw => hd_k5 (q4 w hw).ne' (q30 w hw).ne')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw
    try beta_reduce
    have h4 := q4 w hw; have h8 := q8 w hw; have h30 := q30 w hw
    have hw0 := hw.1
    refine ⟨by unfold p5; positivity, ?_⟩
    have e : 1 - p5 w = (1 + 4 * w) / ((1 + 8 * w + 20 * w ^ 2) * (1 + 30 * w + 100 * w ^ 2) ^ 2) := by
      unfold p5; field_simp; ring
    have : 0 < 1 - p5 w := by rw [e]; positivity
    linarith
  · intro w hw
    try beta_reduce
    have h4 := q4 w hw; have h8 := q8 w hw
    have hw0 := hw.1
    have e : 1 - A5 w = (1 + 4 * w) ^ 5 / ((1 + 6 * w + 4 * w ^ 2) ^ 2 * (1 + 8 * w + 20 * w ^ 2)) := by
      unfold A5; field_simp; ring
    have h1 : 0 < 1 - A5 w := by rw [e]; positivity
    have h2 : 0 < A5 w := by unfold A5; positivity
    rw [abs_lt]; constructor <;> linarith
  · intro w hw
    try beta_reduce
    have h4 := q4 w hw; have h30 := q30 w hw
    unfold R5; positivity
  · intro w hw
    try beta_reduce
    have h8 := q8 w hw; have h30 := q30 w hw
    have hw0 := hw.1
    have : 0 < p5d w := by unfold p5d; positivity
    exact this.ne'
  · intro w hw
    try beta_reduce
    have h4 := (q4 w hw).ne'; have h8 := (q8 w hw).ne'; have h30 := (q30 w hw).ne'
    unfold R5 p5 A5d A5 p5d
    apply sub_eq_zero.1
    refine (mul_eq_zero.1 ?_).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 h4)
      (pow_ne_zero 4 h8)) (pow_ne_zero 4 h30))
    have e4 := mul_inv_cancel₀ h4
    have e8 := mul_inv_cancel₀ h8
    have e30 := mul_inv_cancel₀ h30
    simp only [div_eq_mul_inv, mul_inv, ← inv_pow]
    generalize (1 + 6 * w + 4 * w ^ 2)⁻¹ = U4 at e4 ⊢
    generalize (1 + 8 * w + 20 * w ^ 2)⁻¹ = U8 at e8 ⊢
    generalize (1 + 30 * w + 100 * w ^ 2)⁻¹ = U30 at e30 ⊢
    linear_combination (U8^4*U30^4*(20*w^2 + 8*w + 1)^4*(100*w^2 + 30*w + 1)^4*(U4^3*(4*w^2 + 6*w + 1)^3 + U4^2*(4*w^2 + 6*w + 1)^2 + U4*(4*w^2 + 6*w + 1) + 1)*(-327680000000000000*w^22 - 1081344000000000000*w^21 - 1666252800000000000*w^20 - 1590886400000000000*w^19 - 1052968960000000000*w^18 - 512048947200000000*w^17 - 189135605760000000*w^16 - 54089777152000000*w^15 - 12092903424000000*w^14 - 2118153011200000*w^13 - 289261289472000*w^12 - 30412741017600*w^11 - 2406594641920*w^10 - 138000465920*w^9 - 5375262720*w^8 - 125829120*w^7 - 1310720*w^6) + U8^4*U30^3*(20*w^2 + 8*w + 1)^4*(100*w^2 + 30*w + 1)^4*(U4^3*(4*w^2 + 6*w + 1)^3 + U4^2*(4*w^2 + 6*w + 1)^2 + U4*(4*w^2 + 6*w + 1) + 1)*(20480000000*w^16 + 24576000000*w^15 + 12288000000*w^14 + 3276800000*w^13 + 491520000*w^12 + 39321600*w^11 + 1310720*w^10) + U8^3*U30^3*(U4*(4*w^2 + 6*w + 1) + 1)*(4*w^2 + 6*w + 1)^2*(20*w^2 + 8*w + 1)^4*(100*w^2 + 30*w + 1)^4*(-64000000*w^10 - 64000000*w^9 - 25600000*w^8 - 5120000*w^7 - 512000*w^6 - 20480*w^5) + U8^3*U30^2*(20*w^2 + 8*w + 1)^4*(100*w^2 + 30*w + 1)^4*(U4^3*(4*w^2 + 6*w + 1)^3 + U4^2*(4*w^2 + 6*w + 1)^2 + U4*(4*w^2 + 6*w + 1) + 1)*(1638400000000*w^16 + 3768320000000*w^15 + 3907584000000*w^14 + 2408448000000*w^13 + 978790400000*w^12 + 274797568000*w^11 + 54221926400*w^10 + 7486689280*w^9 + 704225280*w^8 + 42516480*w^7 + 1454080*w^6 + 20480*w^5)) * e4 + (U30^4*(100*w^2 + 30*w + 1)^4*(U8^3*(20*w^2 + 8*w + 1)^3 + U8^2*(20*w^2 + 8*w + 1)^2 + U8*(20*w^2 + 8*w + 1) + 1)*(-327680000000000000*w^22 - 1081344000000000000*w^21 - 1666252800000000000*w^20 - 1590886400000000000*w^19 - 1052968960000000000*w^18 - 512048947200000000*w^17 - 189135605760000000*w^16 - 54089777152000000*w^15 - 12092903424000000*w^14 - 2118153011200000*w^13 - 289261289472000*w^12 - 30412741017600*w^11 - 2406594641920*w^10 - 138000465920*w^9 - 5375262720*w^8 - 125829120*w^7 - 1310720*w^6) + U30^3*(4*w^2 + 6*w + 1)^2*(20*w^2 + 8*w + 1)*(100*w^2 + 30*w + 1)^4*(U8^2*(20*w^2 + 8*w + 1)^2 + U8*(20*w^2 + 8*w + 1) + 1)*(-64000000*w^10 - 64000000*w^9 - 25600000*w^8 - 5120000*w^7 - 512000*w^6 - 20480*w^5) + U30^3*(100*w^2 + 30*w + 1)^4*(U8^3*(20*w^2 + 8*w + 1)^3 + U8^2*(20*w^2 + 8*w + 1)^2 + U8*(20*w^2 + 8*w + 1) + 1)*(20480000000*w^16 + 24576000000*w^15 + 12288000000*w^14 + 3276800000*w^13 + 491520000*w^12 + 39321600*w^11 + 1310720*w^10) + U30^2*(20*w^2 + 8*w + 1)*(100*w^2 + 30*w + 1)^4*(U8^2*(20*w^2 + 8*w + 1)^2 + U8*(20*w^2 + 8*w + 1) + 1)*(1638400000000*w^16 + 3768320000000*w^15 + 3907584000000*w^14 + 2408448000000*w^13 + 978790400000*w^12 + 274797568000*w^11 + 54221926400*w^10 + 7486689280*w^9 + 704225280*w^8 + 42516480*w^7 + 1454080*w^6 + 20480*w^5)) * e8 + ((U30*(100*w^2 + 30*w + 1) + 1)*(20*w^2 + 8*w + 1)*(100*w^2 + 30*w + 1)^2*(1638400000000*w^16 + 3768320000000*w^15 + 3907584000000*w^14 + 2408448000000*w^13 + 978790400000*w^12 + 274797568000*w^11 + 54221926400*w^10 + 7486689280*w^9 + 704225280*w^8 + 42516480*w^7 + 1454080*w^6 + 20480*w^5) + (4*w^2 + 6*w + 1)^2*(20*w^2 + 8*w + 1)*(100*w^2 + 30*w + 1)*(U30^2*(100*w^2 + 30*w + 1)^2 + U30*(100*w^2 + 30*w + 1) + 1)*(-64000000*w^10 - 64000000*w^9 - 25600000*w^8 - 5120000*w^7 - 512000*w^6 - 20480*w^5) + (100*w^2 + 30*w + 1)*(U30^2*(100*w^2 + 30*w + 1)^2 + U30*(100*w^2 + 30*w + 1) + 1)*(20480000000*w^16 + 24576000000*w^15 + 12288000000*w^14 + 3276800000*w^13 + 491520000*w^12 + 39321600*w^11 + 1310720*w^10) + (U30^3*(100*w^2 + 30*w + 1)^3 + U30^2*(100*w^2 + 30*w + 1)^2 + U30*(100*w^2 + 30*w + 1) + 1)*(-327680000000000000*w^22 - 1081344000000000000*w^21 - 1666252800000000000*w^20 - 1590886400000000000*w^19 - 1052968960000000000*w^18 - 512048947200000000*w^17 - 189135605760000000*w^16 - 54089777152000000*w^15 - 12092903424000000*w^14 - 2118153011200000*w^13 - 289261289472000*w^12 - 30412741017600*w^11 - 2406594641920*w^10 - 138000465920*w^9 - 5375262720*w^8 - 125829120*w^7 - 1310720*w^6)) * e30
  · intro w hw
    try beta_reduce
    have h4 := (q4 w hw).ne'; have h8 := (q8 w hw).ne'; have h30 := (q30 w hw).ne'
    unfold k5 p5d p5 R5d
    apply sub_eq_zero.1
    refine (mul_eq_zero.1 ?_).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h4)
      (pow_ne_zero 2 h8)) (pow_ne_zero 4 h30))
    have e4 := mul_inv_cancel₀ h4
    have e8 := mul_inv_cancel₀ h8
    have e30 := mul_inv_cancel₀ h30
    simp only [div_eq_mul_inv, mul_inv, ← inv_pow]
    generalize (1 + 6 * w + 4 * w ^ 2)⁻¹ = U4 at e4 ⊢
    generalize (1 + 8 * w + 20 * w ^ 2)⁻¹ = U8 at e8 ⊢
    generalize (1 + 30 * w + 100 * w ^ 2)⁻¹ = U30 at e30 ⊢
    linear_combination (U8^2*U30^4*(U4*(4*w^2 + 6*w + 1) + 1)*(20*w^2 + 8*w + 1)^2*(100*w^2 + 30*w + 1)^4*(19200000000000*w^14 + 46080000000000*w^13 + 50880000000000*w^12 + 34176000000000*w^11 + 15552000000000*w^10 + 5050752000000*w^9 + 1200556800000*w^8 + 210585600000*w^7 + 27103680000*w^6 + 2508480000*w^5 + 160527360*w^4 + 6626304*w^3 + 155136*w^2 + 1536*w) + U8*U30^2*(U4*(4*w^2 + 6*w + 1) + 1)*(20*w^2 + 8*w + 1)^2*(100*w^2 + 30*w + 1)^4*(-96000000*w^8 - 134400000*w^7 - 81600000*w^6 - 27840000*w^5 - 5760000*w^4 - 721920*w^3 - 50688*w^2 - 1536*w)) * e4 + (U30^4*(U8*(20*w^2 + 8*w + 1) + 1)*(100*w^2 + 30*w + 1)^4*(19200000000000*w^14 + 46080000000000*w^13 + 50880000000000*w^12 + 34176000000000*w^11 + 15552000000000*w^10 + 5050752000000*w^9 + 1200556800000*w^8 + 210585600000*w^7 + 27103680000*w^6 + 2508480000*w^5 + 160527360*w^4 + 6626304*w^3 + 155136*w^2 + 1536*w) + U30^2*(20*w^2 + 8*w + 1)*(100*w^2 + 30*w + 1)^4*(-96000000*w^8 - 134400000*w^7 - 81600000*w^6 - 27840000*w^5 - 5760000*w^4 - 721920*w^3 - 50688*w^2 - 1536*w)) * e8 + ((U30*(100*w^2 + 30*w + 1) + 1)*(20*w^2 + 8*w + 1)*(100*w^2 + 30*w + 1)^2*(-96000000*w^8 - 134400000*w^7 - 81600000*w^6 - 27840000*w^5 - 5760000*w^4 - 721920*w^3 - 50688*w^2 - 1536*w) + (U30^3*(100*w^2 + 30*w + 1)^3 + U30^2*(100*w^2 + 30*w + 1)^2 + U30*(100*w^2 + 30*w + 1) + 1)*(19200000000000*w^14 + 46080000000000*w^13 + 50880000000000*w^12 + 34176000000000*w^11 + 15552000000000*w^10 + 5050752000000*w^9 + 1200556800000*w^8 + 210585600000*w^7 + 27103680000*w^6 + 2508480000*w^5 + 160527360*w^4 + 6626304*w^3 + 155136*w^2 + 1536*w)) * e30
  · intro w hw
    try beta_reduce
    have h4 := (q4 w hw).ne'; have h8 := (q8 w hw).ne'; have h30 := (q30 w hw).ne'
    unfold k5d R5 k5 R5d p5d A5d
    apply sub_eq_zero.1
    refine (mul_eq_zero.1 ?_).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 h4)
      (pow_ne_zero 2 h8)) (pow_ne_zero 3 h30))
    have e4 := mul_inv_cancel₀ h4
    have e8 := mul_inv_cancel₀ h8
    have e30 := mul_inv_cancel₀ h30
    simp only [div_eq_mul_inv, mul_inv, ← inv_pow]
    generalize (1 + 6 * w + 4 * w ^ 2)⁻¹ = U4 at e4 ⊢
    generalize (1 + 8 * w + 20 * w ^ 2)⁻¹ = U8 at e8 ⊢
    generalize (1 + 30 * w + 100 * w ^ 2)⁻¹ = U30 at e30 ⊢
    linear_combination (U8^2*U30^3*(U4*(4*w^2 + 6*w + 1) + 1)*(4*w^2 + 6*w + 1)^2*(20*w^2 + 8*w + 1)^2*(100*w^2 + 30*w + 1)^3*(-75000000*w^8 - 105000000*w^7 - 62250000*w^6 - 20250000*w^5 - 3907500*w^4 - 450000*w^3 - 29400*w^2 - 960*w - 12) + U8^2*(20*w^2 + 8*w + 1)^2*(100*w^2 + 30*w + 1)^3*(U4^3*(4*w^2 + 6*w + 1)^3 + U4^2*(4*w^2 + 6*w + 1)^2 + U4*(4*w^2 + 6*w + 1) + 1)*(7680000*w^10 + 9984000*w^9 + 5260800*w^8 + 1420800*w^7 + 202800*w^6 + 13800*w^5 + 300*w^4) + U30^2*(20*w^2 + 8*w + 1)^2*(100*w^2 + 30*w + 1)^3*(U4^3*(4*w^2 + 6*w + 1)^3 + U4^2*(4*w^2 + 6*w + 1)^2 + U4*(4*w^2 + 6*w + 1) + 1)*(-192000000*w^10 - 96000000*w^9 + 95040000*w^8 + 107904000*w^7 + 46502400*w^6 + 11496960*w^5 + 1855104*w^4 + 207552*w^3 + 15768*w^2 + 696*w + 12) + U30*(20*w^2 + 8*w + 1)^2*(100*w^2 + 30*w + 1)^3*(U4^3*(4*w^2 + 6*w + 1)^3 + U4^2*(4*w^2 + 6*w + 1)^2 + U4*(4*w^2 + 6*w + 1) + 1)*(-1152000*w^7 - 1440000*w^6 - 771840*w^5 - 226944*w^4 - 38592*w^3 - 3600*w^2 - 144*w)) * e4 + (U30^3*(U8*(20*w^2 + 8*w + 1) + 1)*(4*w^2 + 6*w + 1)^2*(100*w^2 + 30*w + 1)^3*(-75000000*w^8 - 105000000*w^7 - 62250000*w^6 - 20250000*w^5 - 3907500*w^4 - 450000*w^3 - 29400*w^2 - 960*w - 12) + (U8*(20*w^2 + 8*w + 1) + 1)*(100*w^2 + 30*w + 1)^3*(7680000*w^10 + 9984000*w^9 + 5260800*w^8 + 1420800*w^7 + 202800*w^6 + 13800*w^5 + 300*w^4)) * e8 + ((U30*(100*w^2 + 30*w + 1) + 1)*(20*w^2 + 8*w + 1)^2*(100*w^2 + 30*w + 1)*(-192000000*w^10 - 96000000*w^9 + 95040000*w^8 + 107904000*w^7 + 46502400*w^6 + 11496960*w^5 + 1855104*w^4 + 207552*w^3 + 15768*w^2 + 696*w + 12) + (4*w^2 + 6*w + 1)^2*(U30^2*(100*w^2 + 30*w + 1)^2 + U30*(100*w^2 + 30*w + 1) + 1)*(-75000000*w^8 - 105000000*w^7 - 62250000*w^6 - 20250000*w^5 - 3907500*w^4 - 450000*w^3 - 29400*w^2 - 960*w - 12) + (20*w^2 + 8*w + 1)^2*(100*w^2 + 30*w + 1)^2*(-1152000*w^7 - 1440000*w^6 - 771840*w^5 - 226944*w^4 - 38592*w^3 - 3600*w^2 - 144*w)) * e30
  · exact tendsto_of_hasDerivAt_zero (hd_p5 (by norm_num) (by norm_num)) (by norm_num [p5])
  · exact tendsto_of_hasDerivAt_zero (hd_A5 (by norm_num) (by norm_num)) (by norm_num [A5])
  · exact tendsto_of_hasDerivAt_zero (hd_R5 (by norm_num)) (by norm_num [R5])
  · exact tendsto_of_hasDerivAt_zero (hd_k5 (by norm_num) (by norm_num)) (by norm_num [k5])

end A329073.Ram
end
end

-- ===== RamAlg =====
section
/-
A329073 project: the elimination step for Ramanujan's (20k+3)-series. All quantities are
abstract reals; the hypotheses are the first-order data of the transformations, Legendre's
relation, Clausen's relation and identities among the algebraic constants.
-/
namespace A329073.Ram

lemma final_alg {Fa Da Fb Db Fg Dg F0 D0 P0 P1 σp σm σ5 Q pi : ℝ}
    {S SP2 RM cPDP cADM cRDM R5c cAD5 cRD5 cPD5 AL BE V X0 : ℝ}
    (hσp : σp ≠ 0) (hσm : σm ≠ 0) (hσ5 : σ5 ≠ 0) (hQ : Q ≠ 0) (hpi : pi ≠ 0)
    (hPDP : cPDP ≠ 0) (hADM : cADM ≠ 0) (hPD5 : cPD5 ≠ 0) (hRM : RM ≠ 0) (hR5 : R5c ≠ 0)
    (hSP2 : SP2 ≠ 0) (hV : V ≠ 0)
    (J1 : Fa * σp = Fg)
    (J2 : Da * (2 * S) * σp + Fa * (3 / (2 * σp)) = Dg * cPDP)
    (J3 : F0 * σm = Fa)
    (J4 : D0 * cADM * σm + F0 * (cRDM / (2 * σm)) = Da * (2 * S))
    (J5 : Fg * σ5 = Fb)
    (J6 : Dg * cAD5 * σ5 + Fg * (cRD5 / (2 * σ5)) = Db * cPD5)
    (Leg : AL * BE * (Fa * Db + Fb * Da) = 1 / (Q * pi))
    (C1 : F0 ^ 2 = P0) (C2 : P1 * (4 - 8 * X0) = 2 * F0 * D0)
    (s1 : σp ^ 2 = SP2) (s2 : σm ^ 2 = RM) (s3 : σ5 ^ 2 = R5c) (s4 : Q * σp * σ5 = V)
    (hX : 4 - 8 * X0 = V) (hV2 : V ^ 2 = 20)
    (e1 : 2 * S * cAD5 = cPDP * cPD5)
    (I1 : S + 16 * AL * BE * cADM * RM = 0)
    (I2 : (6 * V * cADM * RM + 10 * cRDM) * SP2 * cPDP * cPD5 * R5c =
      8 * AL * BE * V ^ 2 * cADM * RM ^ 2 * (3 * cAD5 * R5c + cRD5 * SP2 * cPDP)) :
    3 * P0 + 20 * (-1 / 4) * P1 = 8 / pi := by
  subst J1 J5
  have hDg : Dg = (Da * (2 * S) * σp + Fa * (3 / (2 * σp))) / cPDP := by
    rw [J2]; field_simp
  have hDb : Db = (Dg * cAD5 * σ5 + Fa * σp * (cRD5 / (2 * σ5))) / cPD5 := by
    rw [J6]; field_simp
  have hD0 : D0 = (Da * (2 * S) - F0 * (cRDM / (2 * σm))) / (cADM * σm) := by
    rw [← J4]; field_simp; ring
  have hF0 : F0 = Fa / σm := by
    rw [← J3]; field_simp
  have hP1 : P1 = 2 * F0 * D0 / V := by
    rw [← C2, hX]; field_simp
  set e2 := 3 * cAD5 / (2 * SP2 * cPDP * cPD5) + cRD5 / (2 * R5c * cPD5) with he2
  -- the Legendre side
  have K1 : Q * (Fa * Db + Fa * σp * σ5 * Da) = V * (2 * (Fa * Da) + e2 * Fa ^ 2) := by
    calc Q * (Fa * Db + Fa * σp * σ5 * Da)
        = (Q * σp * σ5) * (Fa * Da * (1 + 2 * S * cAD5 / (cPDP * cPD5)) +
            Fa ^ 2 * (3 * cAD5 / (2 * σp ^ 2 * cPDP * cPD5) + cRD5 / (2 * σ5 ^ 2 * cPD5))) := by
          rw [hDb, hDg]; field_simp; ring
      _ = V * (2 * (Fa * Da) + e2 * Fa ^ 2) := by
          rw [s4, s1, s3, e1, he2]; field_simp; ring
  have hinv : 8 / pi = 8 * AL * BE * (Q * (Fa * Db + Fa * σp * σ5 * Da)) := by
    have : 1 / pi = Q * (1 / (Q * pi)) := by field_simp
    rw [div_eq_mul_one_div 8 pi, this, ← Leg]; ring
  -- the Clausen side
  set c1 := 3 / RM + 10 / V * cRDM / (2 * cADM * RM ^ 2) with hc1
  set c2 := 10 / V * (2 * S) / (cADM * RM) with hc2
  have K2 : 3 * P0 + 20 * (-1 / 4) * P1 = c1 * Fa ^ 2 - c2 * (Fa * Da) := by
    calc 3 * P0 + 20 * (-1 / 4) * P1
        = 3 * Fa ^ 2 / σm ^ 2 - 10 / V * (2 * S * (Fa * Da) - Fa ^ 2 * cRDM / (2 * σm ^ 2)) /
            (cADM * σm ^ 2) := by
          rw [← C1, hP1, hD0, hF0]; field_simp; ring
      _ = c1 * Fa ^ 2 - c2 * (Fa * Da) := by
          rw [s2, hc1, hc2]; field_simp; ring
  -- the coefficients agree
  have hc2' : -c2 = 16 * AL * BE * V := by
    have e : 16 * AL * BE * V + c2 = (16 * AL * BE * cADM * RM * V ^ 2 + 20 * S) / (V * cADM * RM) := by
      rw [hc2]; field_simp; ring
    have e' : 16 * AL * BE * cADM * RM * V ^ 2 + 20 * S = 20 * (S + 16 * AL * BE * cADM * RM) := by
      rw [hV2]; ring
    rw [e', I1, mul_zero, zero_div] at e
    linarith
  have hc1' : c1 = 8 * AL * BE * V * e2 := by
    have e : c1 - 8 * AL * BE * V * e2 =
        ((6 * V * cADM * RM + 10 * cRDM) * SP2 * cPDP * cPD5 * R5c -
          8 * AL * BE * V ^ 2 * cADM * RM ^ 2 * (3 * cAD5 * R5c + cRD5 * SP2 * cPDP)) /
        (2 * V * cADM * RM ^ 2 * SP2 * cPDP * cPD5 * R5c) := by
      rw [hc1, he2]; field_simp; ring
    rw [I2, sub_self, zero_div] at e
    linarith
  rw [K2, hinv, K1, hc1']
  linear_combination (Fa * Da) * hc2'

end A329073.Ram
end

-- ===== RamFinal =====
section
/-
A329073 project: Ramanujan's series
  Σ (20k+3) C(4k,2k) C(2k,k)² / (-1024)^k = 8/π.
Uses the ports of facebookresearch/atlas-lean (commit 1ee9d39b38b745e434e2322439e2528fcabf6004,
Apache License 2.0) in RamLegendre, RamHyper, RamClausenFormal, RamClausen, RamPullback;
the lemma `quarter_pochhammer_product` below is taken from atlas-lean file
MathlibExt/Analysis/Ramanujan/ReciprocalPiSeries.lean (Copyright (c) Meta Platforms, Inc. and
affiliates, Apache License 2.0).
-/
open Filter Topology Real

noncomputable section

namespace A329073.Ram

/-! ### The algebraic numbers -/

def rr : ℝ := √(2 + √5)
def ss : ℝ := (rr - 2) / (3 * rr + 2)
def ww : ℝ := (rr + 1) * (rr ^ 2 - 2) / 10

lemma sqrt5_sq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma sqrt5_bounds : 2.236 < √5 ∧ √5 < 2.237 := by
  have h0 := Real.sqrt_nonneg 5
  have h := sqrt5_sq
  constructor <;> nlinarith

lemma rr_sq : rr ^ 2 = 2 + √5 := Real.sq_sqrt (by positivity)

lemma rr_pos : 0 < rr := Real.sqrt_pos.2 (by positivity)

lemma rr4 : rr ^ 4 = 4 * rr ^ 2 + 1 := by
  linear_combination (rr ^ 2 - 2 + √5) * rr_sq + sqrt5_sq

lemma rr_bounds : 2.058 < rr ∧ rr < 2.059 := by
  have h := rr_sq
  have h5 := sqrt5_bounds
  have h0 := rr_pos
  constructor <;> nlinarith

lemma ss_pos : 0 < ss := by
  have := rr_bounds
  unfold ss
  apply div_pos <;> linarith

lemma ss_lt : ss < 1 / 50 := by
  have := rr_bounds
  unfold ss
  rw [div_lt_iff₀ (by linarith)]
  linarith

lemma one_add_3ss_pos : 0 < 1 + 3 * ss := by have := ss_pos; linarith

lemma one_sub_3ss_pos : 0 < 1 - 3 * ss := by have := ss_lt; linarith

lemma ss_poly : ss = (-101 + 256 * rr + 48 * rr ^ 2 - 72 * rr ^ 3) / 209 := by
  have := rr_bounds
  rw [ss, div_eq_div_iff (by linarith) (by norm_num)]
  linear_combination (216) * rr4

lemma ww_pos : 0 < ww := by
  have := rr_bounds
  have h := rr_sq
  have h5 := sqrt5_bounds
  unfold ww
  apply div_pos _ (by norm_num)
  apply mul_pos <;> linarith

lemma ww_lt : ww < 1 := by
  have := rr_bounds
  have h := rr_sq
  have h5 := sqrt5_bounds
  unfold ww
  rw [div_lt_iff₀ (by norm_num)]
  nlinarith

lemma q6w : 0 < 1 + 6 * ww + 4 * ww ^ 2 := quad_pos one_pos (by norm_num) (by norm_num) ww_pos.le
lemma q8w : 0 < 1 + 8 * ww + 20 * ww ^ 2 := quad_pos one_pos (by norm_num) (by norm_num) ww_pos.le
lemma q30w : 0 < 1 + 30 * ww + 100 * ww ^ 2 :=
  quad_pos one_pos (by norm_num) (by norm_num) ww_pos.le

/-! ### The algebraic constants as polynomials in `rr` (certificates modulo `rr⁴ - 4rr² - 1`) -/

lemma cPDP_eq : 8 * (1 - ss) / (1 + 3 * ss) ^ 3 = ((1995552 / 9129329) * rr ^ 3 + (4319904 / 9129329) * rr ^ 2 + (8073088 / 9129329) * rr + 15748598 / 9129329) := by
  rw [div_eq_iff (pow_ne_zero 3 one_add_3ss_pos.ne'), ss_poly]
  linear_combination ((20110566408192 / 83344647990241) * rr ^ 8 + (3313546444800 / 83344647990241) * rr ^ 7 - (112967586054144 / 83344647990241) * rr ^ 6 - (90762437716992 / 83344647990241) * rr ^ 5 - (213058210166784 / 83344647990241) * rr ^ 4 + (83591977107456 / 83344647990241) * rr ^ 3 + (1762742649883392 / 83344647990241) * rr ^ 2 + (1130604642819072 / 83344647990241) * rr - 1002050519242752 / 83344647990241) * rr4

lemma cADM_eq : -8 * (1 + ss) / (1 - 3 * ss) ^ 3 = (-(9 / 16) * rr ^ 3 - (3 / 4) * rr ^ 2 - (1 / 4) * rr) := by
  rw [div_eq_iff (pow_ne_zero 3 one_sub_3ss_pos.ne'), ss_poly]
  linear_combination ((5668704 / 9129329) * rr ^ 8 - (3779136 / 9129329) * rr ^ 7 - (42830208 / 9129329) * rr ^ 6 + (28553472 / 9129329) * rr ^ 5 + (104206176 / 9129329) * rr ^ 4 - (69470784 / 9129329) * rr ^ 3 - (83856384 / 9129329) * rr ^ 2 + (55904256 / 9129329) * rr + 864 / 209) * rr4

lemma cRDM_eq : 3 / (1 - 3 * ss) ^ 2 = ((27 / 64) * rr ^ 2 + (9 / 16) * rr + 3 / 16) := by
  rw [div_eq_iff (pow_ne_zero 2 one_sub_3ss_pos.ne'), ss_poly]
  linear_combination (-(19683 / 43681) * rr ^ 4 + (78732 / 43681) * rr ^ 2 - 81891 / 43681) * rr4

lemma RM_eq : 1 / (1 - 3 * ss) = ((3 / 8) * rr + 1 / 4) := by
  rw [div_eq_iff (one_sub_3ss_pos.ne'), ss_poly]
  linear_combination (-81 / 209) * rr4

lemma X0_eq : -8 * ss * (1 - ss) / (1 - 3 * ss) ^ 2 = (-(1 / 4) * rr ^ 2 + 1) := by
  rw [div_eq_iff (pow_ne_zero 2 one_sub_3ss_pos.ne'), ss_poly]
  linear_combination ((11664 / 43681) * rr ^ 4 - (15552 / 43681) * rr ^ 3 - (36288 / 43681) * rr ^ 2 + (55296 / 43681) * rr + 11664 / 43681) * rr4

lemma GAM_eq : 8 * ss * (1 + ss) / (1 + 3 * ss) ^ 2 = ((11472 / 43681) * rr ^ 3 - (5728 / 43681) * rr ^ 2 - (58624 / 43681) * rr + 47304 / 43681) := by
  rw [div_eq_iff (pow_ne_zero 2 one_add_3ss_pos.ne'), ss_poly]
  linear_combination (-(535237632 / 1908029761) * rr ^ 5 + (980895744 / 1908029761) * rr ^ 4 + (3806134272 / 1908029761) * rr ^ 3 - (4903690752 / 1908029761) * rr ^ 2 - (7974153216 / 1908029761) * rr + 4229756928 / 1908029761) * rr4

lemma R5c_eq : R5 ww = ((540 / 209) * rr ^ 3 + (360 / 209) * rr ^ 2 - (1920 / 209) * rr - 235 / 209) := by
  unfold R5
  rw [div_eq_iff (q6w.ne')]
  unfold ww
  linear_combination (-(108 / 1045) * rr ^ 5 - (288 / 1045) * rr ^ 4 + (12 / 95) * rr ^ 3 + (168 / 1045) * rr ^ 2 - (672 / 1045) * rr + 1092 / 1045) * rr4

lemma cAD5_eq : A5d ww = ((144435960 / 9129329) * rr ^ 3 - (22989840 / 9129329) * rr ^ 2 - (611437320 / 9129329) * rr + 98021360 / 9129329) := by
  unfold A5d
  rw [div_eq_iff ((mul_pos (pow_pos q6w 3) (pow_pos q8w 2)).ne')]
  unfold ww
  linear_combination (-(28887192 / 713228828125) * rr ^ 29 - (284273952 / 713228828125) * rr ^ 28 - (669461424 / 713228828125) * rr ^ 27 + (961077944 / 713228828125) * rr ^ 26 + (983543192 / 713228828125) * rr ^ 25 - (715568072 / 28529153125) * rr ^ 24 - (73837768 / 28529153125) * rr ^ 23 + (116534190312 / 713228828125) * rr ^ 22 - (94510613264 / 713228828125) * rr ^ 21 - (470979540032 / 713228828125) * rr ^ 20 + (202702955952 / 142645765625) * rr ^ 19 + (11232697904 / 7507671875) * rr ^ 18 - (4745927971736 / 713228828125) * rr ^ 17 + (740081216792 / 713228828125) * rr ^ 16 + (12606218584216 / 713228828125) * rr ^ 15 - (1183841323376 / 64838984375) * rr ^ 14 - (17553049351976 / 713228828125) * rr ^ 13 + (38047864547856 / 713228828125) * rr ^ 12 + (3727200350776 / 713228828125) * rr ^ 11 - (4527751515312 / 64838984375) * rr ^ 10 + (21871621589768 / 713228828125) * rr ^ 9 + (22715915281868 / 713228828125) * rr ^ 8 - (19377554838712 / 713228828125) * rr ^ 7 + (849959384552 / 142645765625) * rr ^ 6 - (108521901536 / 28529153125) * rr ^ 5 + (1715202332072 / 713228828125) * rr ^ 4 - (2917913648 / 64838984375) * rr ^ 3 - (8591427888 / 142645765625) * rr ^ 2 + (5839730184 / 713228828125) * rr - 603881328 / 713228828125) * rr4

lemma cRD5_eq : R5d ww = (-(210000 / 43681) * rr ^ 3 + (645840 / 43681) * rr ^ 2 - (535200 / 43681) * rr + 537720 / 43681) := by
  unfold R5d
  rw [div_eq_iff ((pow_pos q6w 2).ne')]
  unfold ww
  linear_combination ((336 / 43681) * rr ^ 11 + (38832 / 5460125) * rr ^ 10 - (325632 / 5460125) * rr ^ 9 + (163656 / 1092025) * rr ^ 8 + (130176 / 1092025) * rr ^ 7 - (6005136 / 5460125) * rr ^ 6 + (7090848 / 5460125) * rr ^ 5 - (2073744 / 5460125) * rr ^ 4 - (29104608 / 5460125) * rr ^ 3 + (43814208 / 5460125) * rr ^ 2 + (4624896 / 5460125) * rr - 26101056 / 5460125) * rr4

lemma cPD5_eq : p5d ww = (-(100863880 / 9129329) * rr ^ 3 - (64154320 / 9129329) * rr ^ 2 + (452091000 / 9129329) * rr + 220671280 / 9129329) := by
  unfold p5d
  rw [div_eq_iff ((mul_pos (pow_pos q8w 2) (pow_pos q30w 3)).ne')]
  unfold ww
  linear_combination ((20172776 / 45646645) * rr ^ 29 + (214558624 / 45646645) * rr ^ 28 + (622900944 / 45646645) * rr ^ 27 - (1040195048 / 45646645) * rr ^ 26 - (8200046472 / 45646645) * rr ^ 25 - (4781106408 / 45646645) * rr ^ 24 + (41720833048 / 45646645) * rr ^ 23 + (58284637768 / 45646645) * rr ^ 22 - (23855704560 / 9129329) * rr ^ 21 - (48895371136 / 9129329) * rr ^ 20 + (43393011760 / 9129329) * rr ^ 19 + (31767363376 / 2402455) * rr ^ 18 - (270742175448 / 45646645) * rr ^ 17 - (986439756168 / 45646645) * rr ^ 16 + (13375225832 / 2402455) * rr ^ 15 + (1104532810896 / 45646645) * rr ^ 14 - (201436106152 / 45646645) * rr ^ 13 - (842312393424 / 45646645) * rr ^ 12 + (12254558856 / 4149695) * rr ^ 11 + (422169586064 / 45646645) * rr ^ 10 - (11986960984 / 9129329) * rr ^ 9 - (131453255108 / 45646645) * rr ^ 8 + (8702562536 / 45646645) * rr ^ 7 + (4949354504 / 9129329) * rr ^ 6 + (821138432 / 9129329) * rr ^ 5 - (3726534808 / 45646645) * rr ^ 4 - (1175216624 / 45646645) * rr ^ 3 + (246400272 / 45646645) * rr ^ 2 + (174387336 / 45646645) * rr - 44134256 / 45646645) * rr4

lemma A5v_eq : A5 ww = ((11472 / 43681) * rr ^ 3 - (5728 / 43681) * rr ^ 2 - (58624 / 43681) * rr + 47304 / 43681) := by
  unfold A5
  rw [div_eq_iff ((mul_pos (pow_pos q6w 2) q8w).ne')]
  unfold ww
  linear_combination (-(11472 / 136503125) * rr ^ 17 - (63104 / 136503125) * rr ^ 16 + (12688 / 136503125) * rr ^ 15 + (5807 / 2481875) * rr ^ 14 - (131074 / 27300625) * rr ^ 13 - (924817 / 136503125) * rr ^ 12 + (5168246 / 136503125) * rr ^ 11 - (4333042 / 136503125) * rr ^ 10 - (4007796 / 27300625) * rr ^ 9 + (63584 / 218405) * rr ^ 8 + (32441744 / 136503125) * rr ^ 7 - (106808432 / 136503125) * rr ^ 6 + (9521664 / 136503125) * rr ^ 5 + (20074136 / 27300625) * rr ^ 4 - (5248 / 11875) * rr ^ 3 + (6310704 / 136503125) * rr ^ 2 - (772832 / 136503125) * rr + 47304 / 136503125) * rr4

lemma P5v_eq : p5 ww = (-(11472 / 43681) * rr ^ 3 - (5728 / 43681) * rr ^ 2 + (58624 / 43681) * rr + 47304 / 43681) := by
  unfold p5
  rw [div_eq_iff ((mul_pos q8w (pow_pos q30w 2)).ne')]
  unfold ww
  linear_combination ((11472 / 218405) * rr ^ 17 + (14912 / 43681) * rr ^ 16 + (56048 / 218405) * rr ^ 15 - (521767 / 218405) * rr ^ 14 - (833482 / 218405) * rr ^ 13 + (1569263 / 218405) * rr ^ 12 + (3126206 / 218405) * rr ^ 11 - (565506 / 43681) * rr ^ 10 - (1152724 / 43681) * rr ^ 9 + (324472 / 19855) * rr ^ 8 + (5718656 / 218405) * rr ^ 7 - (3106896 / 218405) * rr ^ 6 - (2915776 / 218405) * rr ^ 5 + (1538312 / 218405) * rr ^ 4 + (745664 / 218405) * rr ^ 3 - (334832 / 218405) * rr ^ 2 - (11872 / 19855) * rr + 47304 / 218405) * rr4

lemma e1_id : 2 * ss * A5d ww = 8 * (1 - ss) / (1 + 3 * ss) ^ 3 * p5d ww := by
  rw [cAD5_eq, cPDP_eq, cPD5_eq, ss_poly]
  linear_combination (-(707232314839680 / 83344647990241) * rr ^ 2 + (143934720 / 9129329) * rr + 4340160826149760 / 83344647990241) * rr4

lemma I1_id : ss + 16 * ss ^ 2 * (1 - ss ^ 2) * (-8 * (1 + ss) / (1 - 3 * ss) ^ 3) * (1 / (1 - 3 * ss)) = 0 := by
  rw [cADM_eq, RM_eq, ss_poly]
  linear_combination ((90699264 / 1908029761) * rr ^ 12 - (60466176 / 1908029761) * rr ^ 11 - (1048080384 / 1908029761) * rr ^ 10 + (347680512 / 1908029761) * rr ^ 9 + (4551759360 / 1908029761) * rr ^ 8 - (226188288 / 1908029761) * rr ^ 7 - (9348561864 / 1908029761) * rr ^ 6 - (1739152944 / 1908029761) * rr ^ 5 + (506546784 / 100422619) * rr ^ 4 + (218610666 / 100422619) * rr ^ 3 - (3793377696 / 1908029761) * rr ^ 2 - (1995578744 / 1908029761) * rr + 101 / 209) * rr4

lemma I2_id : (6 * (2 * rr ^ 2 - 4) * (-8 * (1 + ss) / (1 - 3 * ss) ^ 3) * (1 / (1 - 3 * ss)) +
      10 * (3 / (1 - 3 * ss) ^ 2)) * (1 + 3 * ss) * (8 * (1 - ss) / (1 + 3 * ss) ^ 3) * p5d ww * R5 ww =
    8 * ss ^ 2 * (1 - ss ^ 2) * (2 * rr ^ 2 - 4) ^ 2 * (-8 * (1 + ss) / (1 - 3 * ss) ^ 3) *
      (1 / (1 - 3 * ss)) ^ 2 * (3 * A5d ww * R5 ww + R5d ww * (1 + 3 * ss) *
        (8 * (1 - ss) / (1 + 3 * ss) ^ 3)) := by
  rw [cADM_eq, RM_eq, cRDM_eq, cPDP_eq, cPD5_eq, R5c_eq, cAD5_eq, cRD5_eq, ss_poly]
  linear_combination (-(6157453222860226560000 / 159024068785448665562401) * rr ^ 26 + (9712328287870113546240 / 159024068785448665562401) * rr ^ 25 + (117065003875563924357120 / 159024068785448665562401) * rr ^ 24 - (839892726421000610918400 / 159024068785448665562401) * rr ^ 23 - (1217499807041869803356160 / 159024068785448665562401) * rr ^ 22 + (17306963340669252059074560 / 159024068785448665562401) * rr ^ 21 + (12327532405316273741644800 / 159024068785448665562401) * rr ^ 20 - (170212586538493263751096320 / 159024068785448665562401) * rr ^ 19 - (110154774095553496372485120 / 159024068785448665562401) * rr ^ 18 + (968489497692690504850889280 / 159024068785448665562401) * rr ^ 17 + (680393648001581366678680320 / 159024068785448665562401) * rr ^ 16 - (3448206879207519553329631680 / 159024068785448665562401) * rr ^ 15 - (2745522102560422482438143040 / 159024068785448665562401) * rr ^ 14 + (7878836288154570202040538240 / 159024068785448665562401) * rr ^ 13 + (7242323767016447975712799680 / 159024068785448665562401) * rr ^ 12 - (11386422215795700832937113260 / 159024068785448665562401) * rr ^ 11 - (12374660624278405620843359280 / 159024068785448665562401) * rr ^ 10 + (9966253361695289699293990020 / 159024068785448665562401) * rr ^ 9 + (13658764004502861422815452450 / 159024068785448665562401) * rr ^ 8 - (4856481088521427690585635960 / 159024068785448665562401) * rr ^ 7 - (548733461030493342845475930 / 8369687830813087661179) * rr ^ 6 - (9315806789671003007634195 / 8369687830813087661179) * rr ^ 5 + (463517743636555386964225770 / 14456733525949878687491) * rr ^ 4 + (240857577114088285617908055 / 14456733525949878687491) * rr ^ 3 + (365369403135504731642903310 / 159024068785448665562401) * rr ^ 2 - (37391201216271024235498500 / 159024068785448665562401) * rr - 143941060931507943000 / 3640577568861717121) * rr4

lemma A5_id : A5 ww = 8 * ss * (1 + ss) / (1 + 3 * ss) ^ 2 := by
  rw [A5v_eq, GAM_eq]

lemma P5_id : p5 ww = 1 - ss ^ 2 := by
  rw [P5v_eq, ss_poly]
  linear_combination ((5184 / 43681) * rr ^ 2 - (6912 / 43681) * rr - 13824 / 43681) * rr4

lemma R10_id : (1 + 3 * ss) * R5 ww = 10 := by
  rw [R5c_eq, ss_poly]
  linear_combination (-(116640 / 43681) * rr ^ 2 + 414720 / 43681) * rr4


/-! ### Clausen's relation with first-order data -/

lemma clausen_F (x : ℝ) (h0 : (1 - √2) / 2 < x) (h1 : x < 1 / 2) : F x ^ 2 = P (4 * x * (1 - x)) :=
  clausen_relation x h0 h1

lemma clausen_jet {x : ℝ} (h0 : (1 - √2) / 2 < x) (h1 : x < 1 / 2) :
    F x ^ 2 = P (4 * x * (1 - x)) ∧ P1 (4 * x * (1 - x)) * (4 - 8 * x) = 2 * F x * F1 x := by
  refine ⟨clausen_F x h0 h1, ?_⟩
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hs3 : √2 < 3 := by nlinarith
  have hs1 : 1 < √2 := by nlinarith
  have hx : |x| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hz : |4 * x * (1 - x)| < 1 := by
    have hneg : (2 * x - 1 - √2) * (2 * x - 1 + √2) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by linarith)
    rw [abs_lt]; constructor <;> nlinarith
  have hd4 : HasDerivAt (fun y : ℝ => 4 * y * (1 - y)) (4 - 8 * x) x := by
    exact hd_of (((hasDerivAt_id' x).const_mul 4).fun_mul ((hasDerivAt_id' x).const_sub 1))
      (fun y => rfl) (by ring)
  have lhs := (P_hasDerivAt hz).comp x hd4
  have rhs := (F_hasDerivAt hx).fun_pow 2
  have hev : (P ∘ fun y : ℝ => 4 * y * (1 - y)) =ᶠ[𝓝 x] (fun y => F y ^ 2) := by
    filter_upwards [Ioo_mem_nhds h0 h1] with y hy
    exact (clausen_F y hy.1 hy.2).symm
  have := lhs.unique (rhs.congr_of_eventuallyEq hev)
  norm_num at this
  linear_combination this

/-! ### The terms -/

lemma factorial_four_succ (n : ℕ) :
    ((4 * (n + 1)).factorial : ℝ) =
      (4 * n + 4 : ℝ) * (4 * n + 3) * (4 * n + 2) * (4 * n + 1) * (4 * n).factorial := by
  rw [show 4 * (n + 1) = 4 * n + 4 by omega]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  push_cast
  ring

lemma quarter_pochhammer_product (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 / 4) * (ascPochhammer ℝ n).eval (1 / 2) *
      (ascPochhammer ℝ n).eval (3 / 4) = (4 * n).factorial / ((256 : ℝ) ^ n * n.factorial) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    simp only [ascPochhammer_succ_eval]
    rw [show ∀ a b c x y z : ℝ, a * x * (b * y) * (c * z) = a * b * c * (x * y * z) by
      intros; ring, ih, factorial_four_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      pow_succ]
    have hn : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring

lemma term_eq (k : ℕ) :
    (20 * (k : ℝ) + 3) * (((4 * k).choose (2 * k) : ℝ) * ((2 * k).choose k : ℝ) ^ 2) /
      (-1024 : ℝ) ^ k = (3 + 20 * (k : ℝ)) * c k * (-1 / 4) ^ k := by
  have h1 : ((4 * k).choose (2 * k) : ℝ) = (4 * k).factorial / ((2 * k).factorial * (2 * k).factorial) := by
    rw [Nat.cast_choose ℝ (show 2 * k ≤ 4 * k by omega), show 4 * k - 2 * k = 2 * k by omega]
  have h2 : ((2 * k).choose k : ℝ) = (2 * k).factorial / (k.factorial * k.factorial) := by
    rw [Nat.cast_choose ℝ (show k ≤ 2 * k by omega), show 2 * k - k = k by omega]
  have hc : c k = (4 * k).factorial / ((256 : ℝ) ^ k * k.factorial) / (k.factorial : ℝ) ^ 3 := by
    rw [c, quarter_pochhammer_product]
  have e1 : (-1024 : ℝ) ^ k = 256 ^ k * (-4) ^ k := by rw [← mul_pow]; norm_num
  have e2 : (-1 / 4 : ℝ) ^ k = 1 / (-4) ^ k := by rw [← one_div_pow]; norm_num
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have h2k : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
  have h4 : ((-4 : ℝ)) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [h1, h2, hc, e1, e2]
  field_simp
  ring

/-! ### The value -/

lemma abs_x0 : |(-8 * ss * (1 - ss) / (1 - 3 * ss) ^ 2)| < 1 := by
  have h0 := ss_pos
  have h1 := ss_lt
  have hd : 0 < (1 - 3 * ss) ^ 2 := by nlinarith
  rw [abs_lt, lt_div_iff₀ hd, div_lt_iff₀ hd]
  constructor <;> nlinarith

lemma abs_gam : |8 * ss * (1 + ss) / (1 + 3 * ss) ^ 2| < 1 := by
  have h0 := ss_pos
  have h1 := ss_lt
  have hd : 0 < (1 + 3 * ss) ^ 2 := by positivity
  rw [abs_lt, lt_div_iff₀ hd, div_lt_iff₀ hd]
  constructor <;> nlinarith

lemma abs_ss2 : |ss ^ 2| < 1 := by
  have h0 := ss_pos
  have h1 := ss_lt
  rw [abs_lt]; constructor <;> nlinarith

set_option maxHeartbeats 2000000 in
lemma main_value : 3 * P (-1 / 4) + 20 * (-1 / 4) * P1 (-1 / 4) = 8 / π := by
  have h0 := ss_pos
  have h1 := ss_lt
  have hb := rr_bounds
  have hw0 := ww_pos
  have hw1 := ww_lt
  -- the three transformations at the special point
  obtain ⟨J1, J2⟩ := pullback_jet (b := 1 / 2) (p := fun t => 8 * t * (1 + t) / (1 + 3 * t) ^ 2)
    (pd := fun t => 8 * (1 - t) / (1 + 3 * t) ^ 3) (A := fun t => t ^ 2) (Ad := fun t => 2 * t)
    (R := fun t => 1 + 3 * t) (Rd := fun _ => 3) (u := ss) ⟨h0, by linarith⟩ deg2_pos abs_gam
    abs_ss2 one_add_3ss_pos (hd_p2 one_add_3ss_pos.ne') (hd_sq ss) (hd_lin 1 3 ss)
  obtain ⟨J3, J4⟩ := pullback_jet (b := 1 / 50) (p := fun t => t ^ 2) (pd := fun t => 2 * t)
    (A := fun t => -8 * t * (1 - t) / (1 - 3 * t) ^ 2)
    (Ad := fun t => -8 * (1 + t) / (1 - 3 * t) ^ 3) (R := fun t => 1 / (1 - 3 * t))
    (Rd := fun t => 3 / (1 - 3 * t) ^ 2) (u := ss) ⟨h0, h1⟩ deg2_neg abs_ss2 abs_x0
    (div_pos one_pos one_sub_3ss_pos) (hd_sq ss) (hd_A2m one_sub_3ss_pos.ne')
    (hd_R2m one_sub_3ss_pos.ne')
  have hp5 : |p5 ww| < 1 := by rw [P5_id]; rw [abs_lt]; constructor <;> nlinarith
  have hA5 : |A5 ww| < 1 := by rw [A5_id]; exact abs_gam
  have hR5 : 0 < R5 ww := by unfold R5; have := q6w; have := q30w; positivity
  obtain ⟨J5, J6⟩ := pullback_jet (b := 1) (p := p5) (pd := p5d) (A := A5) (Ad := A5d) (R := R5)
    (Rd := R5d) (u := ww) ⟨hw0, hw1⟩ deg5 hp5 hA5 hR5 (hd_p5 q8w.ne' q30w.ne')
    (hd_A5 q6w.ne' q8w.ne') (hd_R5 q6w.ne')
  beta_reduce at J1 J2 J3 J4
  rw [A5_id, P5_id] at J5 J6
  -- Legendre's relation at `ss²`
  have hL := legendre_relation (x := ss ^ 2) (by positivity) (by nlinarith)
  rw [(F_hasDerivAt abs_ss2).deriv,
    (F_hasDerivAt (show |1 - ss ^ 2| < 1 by rw [abs_lt]; constructor <;> nlinarith)).deriv] at hL
  -- Clausen's relation at `x₀`
  have hx0 := X0_eq
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  obtain ⟨C1, C2⟩ := clausen_jet (x := -8 * ss * (1 - ss) / (1 - 3 * ss) ^ 2)
    (by
      rw [hx0]
      have h15 : 7 / 5 < √2 := by nlinarith
      have hr2 : rr ^ 2 < 4.24 := by nlinarith [hb.1, hb.2]
      linarith) (by
      rw [hx0]
      have hr2 : 4.2 < rr ^ 2 := by nlinarith [hb.1, hb.2]
      linarith)
  have hZ : 4 * (-8 * ss * (1 - ss) / (1 - 3 * ss) ^ 2) * (1 - (-8 * ss * (1 - ss) / (1 - 3 * ss) ^ 2))
      = -1 / 4 := by
    rw [hx0]; linear_combination (-1 / 4) * rr4
  rw [hZ] at C1 C2
  -- the square roots
  have hσp := Real.sqrt_pos.2 one_add_3ss_pos
  have hσm := Real.sqrt_pos.2 (div_pos one_pos one_sub_3ss_pos)
  have hσ5 := Real.sqrt_pos.2 hR5
  have hQ : 0 < √2 := by positivity
  have hV : 0 < 2 * rr ^ 2 - 4 := by nlinarith
  have s4 : √2 * √(1 + 3 * ss) * √(R5 ww) = 2 * rr ^ 2 - 4 := by
    have e : (√2 * √(1 + 3 * ss) * √(R5 ww)) ^ 2 = (2 * rr ^ 2 - 4) ^ 2 := by
      rw [mul_pow, mul_pow, hs2, Real.sq_sqrt one_add_3ss_pos.le, Real.sq_sqrt hR5.le]
      linear_combination 2 * R10_id - 4 * rr4
    exact (pow_left_inj₀ (mul_pos (mul_pos hQ hσp) hσ5).le hV.le two_ne_zero).1 e
  have hPDP : 0 < 8 * (1 - ss) / (1 + 3 * ss) ^ 3 := by
    apply div_pos (by linarith) (by positivity)
  have hADM : -8 * (1 + ss) / (1 - 3 * ss) ^ 3 < 0 := by
    apply div_neg_of_neg_of_pos (by linarith) (pow_pos one_sub_3ss_pos 3)
  have hPD5 : 0 < p5d ww := by
    unfold p5d; have := q8w; have := q30w; positivity
  exact final_alg (S := ss) (V := 2 * rr ^ 2 - 4) hσp.ne' hσm.ne' hσ5.ne' hQ.ne' Real.pi_pos.ne'
    hPDP.ne' hADM.ne hPD5.ne' (div_pos one_pos one_sub_3ss_pos).ne' hR5.ne' one_add_3ss_pos.ne'
    hV.ne' J1 J2 J3 J4 J5 J6 hL C1 C2 (Real.sq_sqrt one_add_3ss_pos.le)
    (Real.sq_sqrt (div_pos one_pos one_sub_3ss_pos).le) (Real.sq_sqrt hR5.le) s4
    (by rw [hx0]; ring) (by linear_combination 4 * rr4) e1_id I1_id I2_id

/-- **Ramanujan's series** `Σ (20k+3) C(4k,2k) C(2k,k)² / (-1024)^k = 8/π`. -/
lemma ramanujan_20 : HasSum (fun k : ℕ => (20 * (k : ℝ) + 3) * (((4 * k).choose (2 * k) : ℝ) *
    ((2 * k).choose k : ℝ) ^ 2) / (-1024 : ℝ) ^ k) (8 / Real.pi) := by
  have hs := hasSum_weighted (x := -1 / 4) (by norm_num [abs_of_neg]) 3 20
  rw [main_value] at hs
  have hfe : (fun k : ℕ => (20 * (k : ℝ) + 3) * (((4 * k).choose (2 * k) : ℝ) *
      ((2 * k).choose k : ℝ) ^ 2) / (-1024 : ℝ) ^ k) =
      (fun n : ℕ => (3 + 20 * (n : ℝ)) * c n * (-1 / 4) ^ n) := funext term_eq
  rw [hfe]
  exact hs

end A329073.Ram
end
end

theorem oeis_a329073_R1_H3_case1Proof : OMA.R_oeis_a329073_R1_H3_R1.H1 := A329073.Ram.ramanujan_20

end OMACombCase1


namespace OMACombCase2


-- Step oeis-a329073.R1.H3.R1.H2: Sun's series is 55 sqrt(15)/72 times Ramanujan's series.
-- Credit: @MK-Henry
-- Modules shared with A329105, A328786 and A329107 (same project), inlined.
section
namespace A329105.CartierResidue
open scoped BigOperators
open AddMonoidAlgebra
variable {G : Type*} [AddCommGroup G]
abbrev Laurent (G : Type*) := AddMonoidAlgebra ℤ G
noncomputable def act (f : Laurent G) (v : G → ℤ) (e : G) : ℤ :=
 f.coeff.sum fun a c => c * v (e - a)
@[simp] lemma act_single (a : G) (c : ℤ) (v : G → ℤ) (e : G) :
   act (single a c : Laurent G) v e = c * v (e - a) := by
 simp [act, Finsupp.sum_single_index]
@[simp] lemma act_add (f g : Laurent G) (v : G → ℤ) (e : G) :
   act (f + g) v e = act f v e + act g v e := by
 classical
 simp only [act, coeff_add]
 exact Finsupp.sum_add_index (fun _ _ => zero_mul _) (fun _ _ _ _ => add_mul _ _ _)
@[simp] lemma act_add_right (f : Laurent G) (v w : G → ℤ) (e : G) :
   act f (v + w) e = act f v e + act f w e := by
 simp only [act, Finsupp.sum, Pi.add_apply, mul_add, Finset.sum_add_distrib]
@[simp] lemma act_one (v : G → ℤ) (e : G) : act (1 : Laurent G) v e = v e := by
 change act (single 0 1 : Laurent G) v e = _
 simp
lemma induction_single_add {R : Type*} [Semiring R] {P : AddMonoidAlgebra R G → Prop} (f : AddMonoidAlgebra R G)
   (hs : ∀ a c, P (single a c))
   (ha : ∀ a b, P a → P b → P (a+b)) : P f := by
 have h : ∀ fc : G →₀ R, P (ofCoeff fc) := by
   intro fc
   induction fc using Finsupp.induction_linear with
   | zero => simpa using hs 0 0
   | add f g hf hg => exact ha (ofCoeff f) (ofCoeff g) hf hg
   | single a c => exact hs a c
 exact h f.coeff
lemma act_coeff (f g : Laurent G) (e : G) : act f g.coeff e = (f*g).coeff e := by
 rw [coeff_mul_apply_left]
 simp only [act, sub_eq_add_neg, add_comm e]
@[simp] lemma act_zsmul_left (f : Laurent G) (k : ℤ) (v : G → ℤ) (e : G) :
   act (k • f) v e = k * act f v e := by
 induction f using induction_single_add with
 | hs a c => simp [smul_single, mul_assoc]
 | ha f g hf hg => simp only [smul_add, act_add, hf, hg, mul_add]
lemma coeff_int_mul (f : Laurent G) (z : ℤ) (a : G) :
   ((z : Laurent G)*f).coeff a = z*f.coeff a := by
 have hz : (z : Laurent G) = z • (1 : Laurent G) := by simp [zsmul_eq_mul]
 rw [hz, ← act_coeff, act_zsmul_left, act_one]
@[simp] lemma act_int_mul (f : Laurent G) (k : ℤ) (v : G → ℤ) (e : G) :
   act f (fun a => k * v a) e = k * act f v e := by
 simp only [act, Finsupp.sum, Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro a _
 ring
noncomputable def logPolyOver {R : Type*} [CommRing R] (w : G →+ ℤ) (f : AddMonoidAlgebra R G) : AddMonoidAlgebra R G :=
 ofCoeff (Finsupp.onFinset f.coeff.support (fun a => (w a : R) * f.coeff a) (by
   intro a ha
   exact Finsupp.mem_support_iff.mpr (fun h => ha (by rw [h, mul_zero]))))
@[simp] lemma logPolyOver_coeff {R : Type*} [CommRing R] (w : G →+ ℤ) (f : AddMonoidAlgebra R G) (a : G) :
   (logPolyOver w f).coeff a = (w a : R) * f.coeff a := rfl
lemma logPolyOver_add {R : Type*} [CommRing R] (w : G →+ ℤ) (f g : AddMonoidAlgebra R G) :
   logPolyOver w (f+g) = logPolyOver w f + logPolyOver w g := by
 ext e
 simp [mul_add]
lemma logPolyOver_single {R : Type*} [CommRing R] (w : G →+ ℤ) (a : G) (c : R) :
   logPolyOver w (single a c) = single a ((w a:R)*c) := by
 classical
 ext e
 by_cases h : a=e
 · subst e; simp
 · simp [coeff_single, h]
lemma logPolyOver_mul {R : Type*} [CommRing R] (w : G →+ ℤ) (f g : AddMonoidAlgebra R G) :
   logPolyOver w (f*g) = logPolyOver w f*g + f*logPolyOver w g := by
 induction f using induction_single_add with
 | hs a c =>
   induction g using induction_single_add with
   | hs b d => simp only [single_mul_single, logPolyOver_single, map_add, Int.cast_add, ← single_add]; congr 1; ring
   | ha f g hf hg => simp only [mul_add, logPolyOver_add, hf, hg]; abel
 | ha f g hf hg => simp only [add_mul, logPolyOver_add, hf, hg]; abel
noncomputable abbrev logPoly (w : G →+ ℤ) (f : Laurent G) : Laurent G := logPolyOver w f
@[simp] lemma logPoly_coeff (w : G →+ ℤ) (f : Laurent G) (a : G) :
   (logPoly w f).coeff a = w a * f.coeff a := by
 simpa only [Int.cast_id] using logPolyOver_coeff w f a
lemma logPoly_add (w : G →+ ℤ) (f g : Laurent G) :
   logPoly w (f+g) = logPoly w f + logPoly w g := logPolyOver_add w f g
lemma logPoly_single (w : G →+ ℤ) (a : G) (c : ℤ) :
   logPoly w (single a c) = single a (w a*c) := by
 simpa only [Int.cast_id] using logPolyOver_single w a c
lemma logPoly_mul (w : G →+ ℤ) (f g : Laurent G) :
   logPoly w (f*g) = logPoly w f*g + f*logPoly w g := logPolyOver_mul w f g
@[simp] lemma act_sub_right (f : Laurent G) (v w : G → ℤ) (e : G) :
   act f (v - w) e = act f v e - act f w e := by
 simp only [act, Finsupp.sum, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
abbrev XYZ := ℤ × ℤ × ℤ
def xExp : XYZ →+ ℤ where
 toFun := Prod.fst
 map_zero' := rfl
 map_add' _ _ := rfl
def yExp : XYZ →+ ℤ where
 toFun e := e.2.1
 map_zero' := rfl
 map_add' _ _ := rfl
def zExp : XYZ →+ ℤ where
 toFun e := e.2.2
 map_zero' := rfl
 map_add' _ _ := rfl
end A329105.CartierResidue
end
section
namespace A329105.SparseLaurent
open AddMonoidAlgebra A329105.CartierResidue
abbrev Exp := ℤ × ℤ × ℤ × ℤ
abbrev Term := Exp × ℤ
abbrev Data := List Term
noncomputable def eval (xs : Data) : Laurent Exp :=
 (xs.map (fun t => single t.1 t.2)).sum
@[simp] lemma eval_nil : eval [] = 0 := rfl
@[simp] lemma eval_cons (t : Term) (xs : Data) :
   eval (t::xs)=single t.1 t.2+eval xs := rfl
@[simp] lemma eval_append (xs ys : Data) : eval (xs++ys)=eval xs+eval ys := by
 simp [eval]
@[simp] lemma eval_perm {xs ys : Data} (h : xs.Perm ys) : eval xs=eval ys :=
 (h.map _).sum_eq
def insertHead (t : Term) : Data → Data
 | [] => if t.2=0 then [] else [t]
 | u::us => if t.1=u.1 then
     if t.2+u.2=0 then us else (t.1,t.2+u.2)::us
   else if t.2=0 then u::us else t::u::us
private lemma eval_insert (t : Term) (xs : Data) : eval (insertHead t xs)=single t.1 t.2+eval xs := by
 rcases xs with _|⟨u,us⟩
 · simp only [insertHead]; split <;> simp_all
 · simp only [insertHead]; split
   · rename_i h
     simp only [eval_cons,← h]
     split <;> rename_i hh
     · have hz : single t.1 t.2 + (single t.1 u.2 : Laurent Exp) = 0 := by
         rw [← single_add,hh,single_zero]
       simp only [← add_assoc,hz,zero_add]
     · rw [eval_cons,← add_assoc,← single_add]
   · split <;> simp_all
def leExp (a b : Exp) : Bool :=
 if a.1≠b.1 then decide (a.1< b.1)
 else if a.2.1≠b.2.1 then decide (a.2.1< b.2.1)
 else if a.2.2.1≠b.2.2.1 then decide (a.2.2.1< b.2.2.1)
 else decide (a.2.2.2≤ b.2.2.2)
def mergeFuel : ℕ → Data → Data → Data
 | 0, xs, ys => xs++ys
 | _+1, [], ys => ys
 | _+1, xs, [] => xs
 | n+1, x::xs, y::ys =>
   if x.1=y.1 then insertHead (x.1,x.2+y.2) (mergeFuel n xs ys)
   else if leExp x.1 y.1 then x::mergeFuel n xs (y::ys) else y::mergeFuel n (x::xs) ys
private lemma eval_mergeFuel (n : ℕ) (xs ys : Data) : eval (mergeFuel n xs ys)=eval xs+eval ys := by
 induction n generalizing xs ys with
 | zero => simp [mergeFuel]
 | succ n ih =>
   cases xs with
   | nil => simp [mergeFuel]
   | cons x xs =>
     cases ys with
     | nil => simp [mergeFuel]
     | cons y ys =>
       simp only [mergeFuel]
       split
       · rename_i h
         simp only [eval_insert,ih,eval_cons,← h,single_add]
         abel
       · split <;> simp only [eval_cons,ih] <;> abel
def merge (xs ys : Data) : Data := mergeFuel (xs.length+ys.length) xs ys
@[simp] lemma eval_merge (xs ys : Data) : eval (merge xs ys)=eval xs+eval ys := eval_mergeFuel _ xs ys
def mulTerm (t u : Term) : Term := (t.1+u.1,t.2*u.2)
def paramExp : Exp →+ ℤ :=
 { toFun := fun e => e.2.2.2
   map_zero' := rfl
   map_add' := fun _ _ => rfl }
def xExp : Exp →+ ℤ :=
 { toFun := Prod.fst
   map_zero' := rfl
   map_add' := fun _ _ => rfl }
def yExp : Exp →+ ℤ :=
 { toFun := fun e => e.2.1
   map_zero' := rfl
   map_add' := fun _ _ => rfl }
end A329105.SparseLaurent
end
section
namespace A329105.PackedLaurent
open AddMonoidAlgebra A329105.CartierResidue
open scoped Pointwise
open SparseLaurent (Exp)
inductive Form where
 | atom (e : Exp) (n : ℤ)
 | add (x y : Form)
 | mul (x y : Form)
namespace Form
def constant (n : ℤ) := Form.atom 0 n
def scale (n : ℤ) (x : Form) := Form.mul (constant n) x
def sub (x y : Form) := Form.add x (scale (-1) y)
def pow (x : Form) : ℕ → Form
 | 0 => constant 1
 | n+1 => Form.mul x (pow x n)
def sum (xs : List Form) : Form := xs.foldr Form.add (constant 0)
def subst (f : Exp →+ Exp) : Form → Form
 | .atom e n => .atom (f e) n
 | .add x y => .add (subst f x) (subst f y)
 | .mul x y => .mul (subst f x) (subst f y)
def logDiff (f : Exp →+ ℤ) : Form → Form
 | .atom e n => .atom e (f e*n)
 | .add x y => .add (logDiff f x) (logDiff f y)
 | .mul x y => .add (.mul (logDiff f x) y) (.mul x (logDiff f y))
noncomputable def denotation : Form → Laurent Exp
 | .atom e n => single e n
 | .add x y => denotation x + denotation y
 | .mul x y => denotation x * denotation y
@[simp] lemma denote_subst (f : Exp →+ Exp) (x : Form) :
   denotation (subst f x) = mapDomainRingHom ℤ f (denotation x) := by
 induction x with
 | atom e n => change _ = mapDomain f (single e n : Laurent Exp); rw [mapDomain_single]; rfl
 | add x y hx hy => simp only [subst,denotation,hx,hy,map_add]
 | mul x y hx hy => simp only [subst,denotation,hx,hy,map_mul]
@[simp] lemma denote_logDiff (f : Exp →+ ℤ) (x : Form) :
   denotation (logDiff f x) = logPoly f (denotation x) := by
 induction x <;> simp only [logDiff,denotation,logPoly_add,logPoly_mul,logPoly_single, *]
def boundCoord (w : Exp →+ ℤ) : Form → ℕ
 | .atom e _ => (w e).natAbs
 | .add x y => max (boundCoord w x) (boundCoord w y)
 | .mul x y => boundCoord w x + boundCoord w y
def zExp : Exp →+ ℤ where
 toFun e := e.2.2.1
 map_zero' := rfl
 map_add' _ _ := rfl
def radius (x : Form) := max (boundCoord SparseLaurent.xExp x)
 (max (boundCoord SparseLaurent.yExp x) (boundCoord zExp x))
def box (n : ℕ) : Set Exp := {e | e.1.natAbs≤ n ∧ e.2.1.natAbs≤ n ∧ e.2.2.1.natAbs≤ n}
private lemma support_coord (w : Exp →+ ℤ) (x : Form) {e : Exp}
   (he : e ∈ (denotation x).coeff.support) : (w e).natAbs ≤ boundCoord w x := by
 classical
 induction x generalizing e with
 | atom v c =>
   have hv : e=v := Finset.mem_singleton.mp (Finsupp.support_single_subset he)
   subst e
   rfl
 | add x y hx hy =>
   change e ∈ ((denotation x).coeff+(denotation y).coeff).support at he
   rcases Finset.mem_union.mp (Finsupp.support_add he) with h|h
   · exact (hx h).trans (le_max_left ..)
   · exact (hy h).trans (le_max_right ..)
 | mul x y hx hy =>
   have hm := support_coeff_mul_subset (denotation x) (denotation y) he
   obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hm
   rw [map_add]
   exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (hx ha) (hy hb))
lemma support_denotation (x : Form) : ↑(denotation x).coeff.support ⊆ box (radius x) := by
 intro e he
 exact ⟨(support_coord SparseLaurent.xExp x he).trans (le_max_left ..),
   (support_coord SparseLaurent.yExp x he).trans ((le_max_left ..).trans (le_max_right ..)),
   (support_coord zExp x he).trans ((le_max_right ..).trans (le_max_right ..))⟩
def weight : Exp →+ ℤ where
 toFun e := e.1+9*e.2.1+81*e.2.2.1+729*e.2.2.2
 map_zero' := by decide
 map_add' a b := by
   rcases a with ⟨a₁,a₂,a₃,a₄⟩
   rcases b with ⟨b₁,b₂,b₃,b₄⟩
   change (a₁+b₁)+9*(a₂+b₂)+81*(a₃+b₃)+729*(a₄+b₄)=_
   change _ = (a₁+9*a₂+81*a₃+729*a₄)+(b₁+9*b₂+81*b₃+729*b₄)
   ring
lemma weight_inj : Set.InjOn weight (box 4) := by
 rintro ⟨a,b,c,d⟩ ha ⟨e,f,g,h⟩ hb hw
 change a+9*b+81*c+729*d=e+9*f+81*g+729*h at hw
 change a.natAbs≤ 4 ∧ b.natAbs≤ 4 ∧ c.natAbs≤ 4 at ha
 change e.natAbs≤ 4 ∧ f.natAbs≤ 4 ∧ g.natAbs≤ 4 at hb
 have h₁ : a=e := by
   have hh : a-e=9*((f-b)+9*(g-c)+81*(h-d)) := by linarith
   omega
 have h₂ : b=f := by
   have hh : b-f=9*((g-c)+9*(h-d)) := by linarith
   omega
 have h₃ : c=g := by
   have hh : c-g=9*(h-d) := by linarith
   omega
 have h₄ : d=h := by linarith
 cases h₁; cases h₂; cases h₃; cases h₄; rfl
def lowest : Form → ℤ
 | .atom e _ => weight e
 | .add x y => min (lowest x) (lowest y)
 | .mul x y => lowest x + lowest y
def pack {S : Type*} [Ring S] (t : S) : Form → S
 | .atom _ n => n
 | .add x y =>
   let l := min (lowest x) (lowest y)
   t^((lowest x-l).toNat)*pack t x + t^((lowest y-l).toNat)*pack t y
 | .mul x y => pack t x*pack t y
def pack2 (bits : ℕ) : Form → ℤ
 | .atom _ n => n
 | .add x y =>
   let l := min (lowest x) (lowest y)
   (pack2 bits x <<< (bits*(lowest x-l).toNat)) +
     (pack2 bits y <<< (bits*(lowest y-l).toNat))
 | .mul x y => pack2 bits x*pack2 bits y
lemma pack2_eq (bits : ℕ) (x : Form) : pack2 bits x = pack ((2 : ℤ)^bits) x := by
 induction x with
 | atom e n => rfl
 | add x y hx hy =>
   simp only [pack2,pack,Int.shiftLeft_eq',Int.natCast_pow,hx,hy,pow_mul]
   ring
 | mul x y hx hy => simp only [pack2,pack,hx,hy]
def mass : Form → ℕ
 | .atom _ n => n.natAbs
 | .add x y => mass x+mass y
 | .mul x y => mass x*mass y
noncomputable def majorant (t : Polynomial ℕ) : Form → Polynomial ℕ
 | .atom _ n => Polynomial.C n.natAbs
 | .add x y =>
   let l := min (lowest x) (lowest y)
   t^((lowest x-l).toNat)*majorant t x + t^((lowest y-l).toNat)*majorant t y
 | .mul x y => majorant t x*majorant t y
lemma eval_pack (B : ℤ) (x : Form) : (pack (Polynomial.X : Polynomial ℤ) x).eval B = pack B x := by
 induction x <;> simp [pack, *]
lemma eval_majorant (x : Form) : (majorant Polynomial.X x).eval 1 = mass x := by
 induction x <;> simp [majorant,mass, *]
private def Dominated (p : Polynomial ℤ) (q : Polynomial ℕ) :=
 ∀ n, (p.coeff n).natAbs ≤ q.coeff n
private lemma Dominated.add {p p' : Polynomial ℤ} {q q' : Polynomial ℕ}
   (h : Dominated p q) (h' : Dominated p' q') : Dominated (p+p') (q+q') := by
 intro n
 rw [Polynomial.coeff_add,Polynomial.coeff_add]
 exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (h n) (h' n))
private lemma abs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
   (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | @insert a s ha ih =>
   simp only [Finset.sum_insert ha]
   exact (Int.natAbs_add_le ..).trans (Nat.add_le_add_left ih _)
private lemma Dominated.mul {p p' : Polynomial ℤ} {q q' : Polynomial ℕ}
   (h : Dominated p q) (h' : Dominated p' q') : Dominated (p*p') (q*q') := by
 intro n
 rw [Polynomial.coeff_mul,Polynomial.coeff_mul]
 apply (abs_sum_le _ _).trans
 apply Finset.sum_le_sum
 intro i _
 rw [Int.natAbs_mul]
 exact Nat.mul_le_mul (h i.1) (h' i.2)
private lemma Dominated.shift {p : Polynomial ℤ} {q : Polynomial ℕ} (h : Dominated p q) (a : ℕ) :
   Dominated (Polynomial.X^a*p) (Polynomial.X^a*q) := by
 intro n
 rw [Polynomial.coeff_X_pow_mul',Polynomial.coeff_X_pow_mul']
 split_ifs with h₀
 · exact h _
 · simp
private lemma pack_dominated (x : Form) : Dominated (pack Polynomial.X x) (majorant Polynomial.X x) := by
 induction x with
 | atom e c =>
   intro n
   simp only [pack,majorant,← Polynomial.C_eq_intCast c,Polynomial.coeff_C]
   split_ifs <;> simp
 | add x y hx hy => exact (hx.shift _).add (hy.shift _)
 | mul x y hx hy => exact hx.mul hy
lemma pack_coeff_le (x : Form) (n : ℕ) : ((pack (Polynomial.X : Polynomial ℤ) x).coeff n).natAbs ≤ mass x := by
 apply (pack_dominated x n).trans
 rw [← eval_majorant x]
 by_cases hn : n ≤ (majorant Polynomial.X x).natDegree
 · simp only [Polynomial.eval_eq_sum_range, one_pow, mul_one]
   exact Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_range_succ_iff.mpr hn)
 · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
   exact Nat.zero_le _
private lemma polynomial_zero_of_eval (B : ℤ) (hB : B≠0) (p : Polynomial ℤ)
   (h : p.eval B=0) (hb : ∀ n, (p.coeff n).natAbs < B.natAbs) : p=0 := by
 ext n
 rw [Polynomial.coeff_zero]
 induction n generalizing p with
 | zero =>
   have he := congrArg (Polynomial.eval B) p.X_mul_divX_add
   simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,h] at he
   have hd : B ∣ p.coeff 0 := ⟨-p.divX.eval B,by linear_combination he⟩
   by_contra hn
   exact (not_le_of_gt (hb 0)) (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr hd))
 | succ n ih =>
   have he := congrArg (Polynomial.eval B) p.X_mul_divX_add
   simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,h] at he
   have hd : B ∣ p.coeff 0 := ⟨-p.divX.eval B,by linear_combination he⟩
   have h₀ : p.coeff 0=0 := by
     by_contra hn
     exact (not_le_of_gt (hb 0)) (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr hd))
   rw [h₀,add_zero] at he
   rw [← Polynomial.coeff_divX]
   exact ih p.divX ((mul_eq_zero.mp he).resolve_left hB) (by intro j; rw [Polynomial.coeff_divX]; exact hb _)
lemma pack_correct (x : Form) :
   LaurentPolynomial.T (lowest x) * Polynomial.toLaurent (pack Polynomial.X x) =
     mapDomainRingHom ℤ weight (denotation x) := by
 induction x with
 | atom e c =>
   simp only [lowest,pack,denotation,← Polynomial.C_eq_intCast c,Polynomial.toLaurent_C]
   change (single (weight e) 1 : Laurent ℤ) * single 0 c = mapDomain weight (single e c : Laurent Exp)
   simp [mapDomain_single]
 | add x y hx hy =>
   let m := min (lowest x) (lowest y)
   have hm₁ : m+(((lowest x-m).toNat : ℕ):ℤ)=lowest x := by dsimp [m]; omega
   have hm₂ : m+(((lowest y-m).toNat : ℕ):ℤ)=lowest y := by dsimp [m]; omega
   simp only [lowest,pack,denotation,map_add,map_mul,Polynomial.toLaurent_X_pow,mul_add]
   change LaurentPolynomial.T m * (LaurentPolynomial.T ((lowest x-m).toNat : ℕ) * _) +
     LaurentPolynomial.T m * (LaurentPolynomial.T ((lowest y-m).toNat : ℕ) * _) = _
   rw [← mul_assoc,← LaurentPolynomial.T_add,hm₁,hx,← mul_assoc,← LaurentPolynomial.T_add,hm₂,hy]
 | mul x y hx hy =>
   simp only [lowest,pack,denotation,map_mul,LaurentPolynomial.T_add,← hx,← hy]
   ring
lemma zero_of_pack_zero_inBox (B : ℤ) (hB : B≠0) (x : Form)
   (hx : ↑(denotation x).coeff.support ⊆ box 4)
   (hm : mass x < B.natAbs) (h : pack B x=0) : denotation x=0 := by
 have hp : pack Polynomial.X x=0 := polynomial_zero_of_eval B hB _ (by rwa [eval_pack])
   (fun n => (pack_coeff_le x n).trans_lt hm)
 have he := pack_correct x
 rw [hp,map_zero,mul_zero] at he
 have hz : (Finsupp.mapDomain weight (denotation x).coeff) = Finsupp.mapDomain weight (0 : (Exp →₀ ℤ)) := by
   have h := congrArg (fun P : Laurent ℤ => P.coeff) he.symm
   change Finsupp.mapDomain weight (denotation x).coeff = 0 at h
   rwa [Finsupp.mapDomain_zero]
 exact AddMonoidAlgebra.coeff_injective (Finsupp.mapDomain_injOn (box 4) weight_inj hx (by simp) hz)
lemma zero_of_pack_zero (B : ℤ) (hB : B≠0) (x : Form) (hr : radius x ≤ 4)
   (hm : mass x < B.natAbs) (h : pack B x=0) : denotation x=0 := by
 apply zero_of_pack_zero_inBox B hB x _ hm h
 intro e he
 have ⟨a,b,c⟩ := support_denotation x he
 exact ⟨a.trans hr,b.trans hr,c.trans hr⟩
end Form
end A329105.PackedLaurent
end
section
namespace A328786.ParamPacked
open A329105
open PackedLaurent (Form)
open PackedLaurent.Form (denotation mass)
open AddMonoidAlgebra A329105.CartierResidue
open SparseLaurent (Exp)
variable (weight : Exp →+ ℤ)
def lowest : Form → ℤ
 | .atom e _ => weight e
 | .add x y => min (lowest x) (lowest y)
 | .mul x y => lowest x + lowest y
def pack {S : Type*} [Ring S] (t : S) : Form → S
 | .atom _ n => n
 | .add x y =>
   let l := min (lowest weight x) (lowest weight y)
   t^((lowest weight x-l).toNat)*pack t x + t^((lowest weight y-l).toNat)*pack t y
 | .mul x y => pack t x*pack t y
def pack2 (bits : ℕ) : Form → ℤ
 | .atom _ n => n
 | .add x y =>
   let l := min (lowest weight x) (lowest weight y)
   (pack2 bits x <<< (bits*(lowest weight x-l).toNat)) +
     (pack2 bits y <<< (bits*(lowest weight y-l).toNat))
 | .mul x y => pack2 bits x*pack2 bits y
def pack2WithLowest (bits : ℕ) : Form → ℤ × ℤ
 | .atom e n => (weight e,n)
 | .add x y =>
   let (a,A) := pack2WithLowest bits x
   let (b,B) := pack2WithLowest bits y
   let l := min a b
   (l,(A <<< (bits*(a-l).toNat))+(B <<< (bits*(b-l).toNat)))
 | .mul x y =>
   let (a,A) := pack2WithLowest bits x
   let (b,B) := pack2WithLowest bits y
   (a+b,A*B)
lemma pack2WithLowest_correct (bits : ℕ) (f : Form) : pack2WithLowest weight bits f=(lowest weight f,pack2 weight bits f) := by
 induction f with
 | atom e n => rfl
 | add x y hx hy => simp only [pack2WithLowest,hx,hy,lowest,pack2]
 | mul x y hx hy => simp only [pack2WithLowest,hx,hy,lowest,pack2]
lemma pack2_eq (bits : ℕ) (x : Form) : pack2 weight bits x = pack weight ((2 : ℤ)^bits) x := by
 induction x with
 | atom e n => rfl
 | add x y hx hy =>
   simp only [pack2,pack,Int.shiftLeft_eq',Int.natCast_pow,hx,hy,pow_mul]
   ring
 | mul x y hx hy => simp only [pack2,pack,hx,hy]
noncomputable def majorant (t : Polynomial ℕ) : Form → Polynomial ℕ
 | .atom _ n => Polynomial.C n.natAbs
 | .add x y =>
   let l := min (lowest weight x) (lowest weight y)
   t^((lowest weight x-l).toNat)*majorant t x + t^((lowest weight y-l).toNat)*majorant t y
 | .mul x y => majorant t x*majorant t y
lemma eval_pack (B : ℤ) (x : Form) : (pack weight (Polynomial.X : Polynomial ℤ) x).eval B = pack weight B x := by
 induction x <;> simp [pack, *]
lemma eval_majorant (x : Form) : (majorant weight Polynomial.X x).eval 1 = mass x := by
 induction x <;> simp [majorant,mass, *]
private def Dominated (p : Polynomial ℤ) (q : Polynomial ℕ) :=
 ∀ n, (p.coeff n).natAbs ≤ q.coeff n
private lemma Dominated.add {p p' : Polynomial ℤ} {q q' : Polynomial ℕ}
   (h : Dominated p q) (h' : Dominated p' q') : Dominated (p+p') (q+q') := by
 intro n
 rw [Polynomial.coeff_add,Polynomial.coeff_add]
 exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (h n) (h' n))
private lemma abs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
   (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | @insert a s ha ih =>
   simp only [Finset.sum_insert ha]
   exact (Int.natAbs_add_le ..).trans (Nat.add_le_add_left ih _)
private lemma Dominated.mul {p p' : Polynomial ℤ} {q q' : Polynomial ℕ}
   (h : Dominated p q) (h' : Dominated p' q') : Dominated (p*p') (q*q') := by
 intro n
 rw [Polynomial.coeff_mul,Polynomial.coeff_mul]
 apply (abs_sum_le _ _).trans
 apply Finset.sum_le_sum
 intro i _
 rw [Int.natAbs_mul]
 exact Nat.mul_le_mul (h i.1) (h' i.2)
private lemma Dominated.shift {p : Polynomial ℤ} {q : Polynomial ℕ} (h : Dominated p q) (a : ℕ) :
   Dominated (Polynomial.X^a*p) (Polynomial.X^a*q) := by
 intro n
 rw [Polynomial.coeff_X_pow_mul',Polynomial.coeff_X_pow_mul']
 split_ifs with h₀
 · exact h _
 · simp
private lemma pack_dominated (x : Form) : Dominated (pack weight Polynomial.X x) (majorant weight Polynomial.X x) := by
 induction x with
 | atom e c =>
   intro n
   simp only [pack,majorant,← Polynomial.C_eq_intCast c,Polynomial.coeff_C]
   split_ifs <;> simp
 | add x y hx hy => exact (hx.shift _).add (hy.shift _)
 | mul x y hx hy => exact hx.mul hy
lemma pack_coeff_le (x : Form) (n : ℕ) : ((pack weight (Polynomial.X : Polynomial ℤ) x).coeff n).natAbs ≤ mass x := by
 apply (pack_dominated weight x n).trans
 rw [← eval_majorant weight x]
 by_cases hn : n ≤ (majorant weight Polynomial.X x).natDegree
 · simp only [Polynomial.eval_eq_sum_range, one_pow, mul_one]
   exact Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_range_succ_iff.mpr hn)
 · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
   exact Nat.zero_le _
private lemma polynomial_zero_of_eval (B : ℤ) (hB : B≠0) (p : Polynomial ℤ)
   (h : p.eval B=0) (hb : ∀ n, (p.coeff n).natAbs < B.natAbs) : p=0 := by
 ext n
 rw [Polynomial.coeff_zero]
 induction n generalizing p with
 | zero =>
   have he := congrArg (Polynomial.eval B) p.X_mul_divX_add
   simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,h] at he
   have hd : B ∣ p.coeff 0 := ⟨-p.divX.eval B,by linear_combination he⟩
   by_contra hn
   exact (not_le_of_gt (hb 0)) (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr hd))
 | succ n ih =>
   have he := congrArg (Polynomial.eval B) p.X_mul_divX_add
   simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,h] at he
   have hd : B ∣ p.coeff 0 := ⟨-p.divX.eval B,by linear_combination he⟩
   have h₀ : p.coeff 0=0 := by
     by_contra hn
     exact (not_le_of_gt (hb 0)) (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr hd))
   rw [h₀,add_zero] at he
   rw [← Polynomial.coeff_divX]
   exact ih p.divX ((mul_eq_zero.mp he).resolve_left hB) (by intro j; rw [Polynomial.coeff_divX]; exact hb _)
lemma pack_correct (x : Form) :
   LaurentPolynomial.T (lowest weight x) * Polynomial.toLaurent (pack weight Polynomial.X x) =
     mapDomainRingHom ℤ weight (denotation x) := by
 induction x with
 | atom e c =>
   simp only [lowest,pack,denotation,← Polynomial.C_eq_intCast c,Polynomial.toLaurent_C]
   change (single (weight e) 1 : Laurent ℤ) * single 0 c = mapDomain weight (single e c : Laurent Exp)
   simp [mapDomain_single]
 | add x y hx hy =>
   let m := min (lowest weight x) (lowest weight y)
   have hm₁ : m+(((lowest weight x-m).toNat : ℕ):ℤ)=lowest weight x := by dsimp [m]; omega
   have hm₂ : m+(((lowest weight y-m).toNat : ℕ):ℤ)=lowest weight y := by dsimp [m]; omega
   simp only [lowest,pack,denotation,map_add,map_mul,Polynomial.toLaurent_X_pow,mul_add]
   change LaurentPolynomial.T m * (LaurentPolynomial.T ((lowest weight x-m).toNat : ℕ) * _) +
     LaurentPolynomial.T m * (LaurentPolynomial.T ((lowest weight y-m).toNat : ℕ) * _) = _
   rw [← mul_assoc,← LaurentPolynomial.T_add,hm₁,hx,← mul_assoc,← LaurentPolynomial.T_add,hm₂,hy]
 | mul x y hx hy =>
   simp only [lowest,pack,denotation,map_mul,LaurentPolynomial.T_add,← hx,← hy]
   ring
lemma zero_of_pack_zero (B : ℤ) (hB : B≠0) (x : Form) (box : Set Exp)
   (hi : Set.InjOn weight box) (hx : ↑(denotation x).coeff.support ⊆ box)
   (hm : mass x < B.natAbs) (h : pack weight B x=0) : denotation x=0 := by
 have hp : pack weight Polynomial.X x=0 := polynomial_zero_of_eval B hB _ (by rwa [eval_pack])
   (fun n => (pack_coeff_le weight x n).trans_lt hm)
 have he := pack_correct weight x
 rw [hp,map_zero,mul_zero] at he
 have hz : (Finsupp.mapDomain weight (denotation x).coeff) = Finsupp.mapDomain weight (0 : (Exp →₀ ℤ)) := by
   have h := congrArg (fun P : Laurent ℤ => P.coeff) he.symm
   change Finsupp.mapDomain weight (denotation x).coeff = 0 at h
   rwa [Finsupp.mapDomain_zero]
 exact AddMonoidAlgebra.coeff_injective (Finsupp.mapDomain_injOn box hi hx (by simp) hz)
end A328786.ParamPacked
end
section
namespace A329073.H3
open A329105 CartierResidue AddMonoidAlgebra
open PackedLaurent (Form)
open PackedLaurent.Form (denotation mass add mul sub scale)
open A328786.ParamPacked
open SparseLaurent (Exp)
def encW (h : ℕ) : Exp →+ ℤ where
 toFun e := e.1+(2*(h:ℤ)+1)*e.2.1
 map_zero' := by simp
 map_add' e f := by
   rcases e with ⟨a,b,c,d⟩
   rcases f with ⟨u,v,w,s⟩
   change (a+u)+(2*(h:ℤ)+1)*(b+v)=(a+(2*(h:ℤ)+1)*b)+(u+(2*(h:ℤ)+1)*v)
   ring
def boxW (h : ℕ) : Set Exp := {e | e.1.natAbs≤ h ∧ e.2.2.1=0 ∧ e.2.2.2=0}
lemma encW_inj (h : ℕ) : Set.InjOn (encW h) (boxW h) := by
 rintro ⟨i,j,k,l⟩ hi ⟨a,b,c,d⟩ hj hw
 change i+(2*(h:ℤ)+1)*j=a+(2*(h:ℤ)+1)*b at hw
 change i.natAbs≤ h ∧ k=0 ∧ l=0 at hi
 change a.natAbs≤ h ∧ c=0 ∧ d=0 at hj
 have hk : i-a=(2*(h:ℤ)+1)*(b-j) := by linarith
 have h1 : |i| ≤ h := by rw [Int.abs_eq_natAbs]; exact_mod_cast hi.1
 have h2 : |a| ≤ h := by rw [Int.abs_eq_natAbs]; exact_mod_cast hj.1
 have hb : b-j=0 := by
   by_contra hne
   have h3 : (1:ℤ) ≤ |b-j| := Int.one_le_abs hne
   have h4 : |i-a| = (2*(h:ℤ)+1)*|b-j| := by
     rw [hk,abs_mul,abs_of_pos (by positivity)]
   have h5 : |i-a| ≤ |i|+|a| := abs_sub _ _
   have h6 : (0:ℤ) ≤ h := Int.natCast_nonneg h
   nlinarith
 have hb' : j=b := by linarith
 have hi' : i=a := by rw [hb'] at hk; linarith
 rw [hi',hb',hi.2.1,hi.2.2,hj.2.1,hj.2.2]
def lastW : Exp →+ ℤ where
 toFun e := e.2.2.2
 map_zero' := rfl
 map_add' _ _ := rfl
def zW : Exp →+ ℤ where
 toFun e := e.2.2.1
 map_zero' := rfl
 map_add' _ _ := rfl
def nzB (w : Exp →+ ℤ) : Form → ℕ
 | .atom e n => if n=0 then 0 else (w e).natAbs
 | .add a b => max (nzB w a) (nzB w b)
 | .mul a b => nzB w a+nzB w b
lemma nzB_coord (w : Exp →+ ℤ) (f : Form) (e : Exp)
   (he : e ∈ (denotation f).coeff.support) : (w e).natAbs≤ nzB w f := by
 classical
 induction f generalizing e with
 | atom a n =>
   have he' : e=a := Finset.mem_singleton.mp (Finsupp.support_single_subset he)
   subst e
   have hn : n≠0 := by
     intro hn
     subst n
     simp [denotation] at he
   simp [nzB,hn]
 | add a b ha hb =>
   change e ∈ ((denotation a).coeff+(denotation b).coeff).support at he
   change _≤ max (nzB w a) (nzB w b)
   rcases Finset.mem_union.mp (Finsupp.support_add he) with h|h
   · exact (ha _ h).trans (le_max_left ..)
   · exact (hb _ h).trans (le_max_right ..)
 | mul a b ha hb =>
   obtain ⟨s,hs,t,ht,rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset (denotation a) (denotation b) he)
   change _≤ nzB w a+nzB w b
   rw [map_add]
   exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (ha _ hs) (hb _ ht))
def digitW (h : ℕ) (e : ℤ) : Exp :=
 (((e+h)%(2*(h:ℤ)+1))-h,(e+h)/(2*(h:ℤ)+1),0,0)
lemma digitW_weight (h : ℕ) (e : ℤ) : encW h (digitW h e)=e := by
 change ((e+h)%(2*(h:ℤ)+1))-h+(2*(h:ℤ)+1)*((e+h)/(2*(h:ℤ)+1))=e
 have := Int.emod_add_mul_ediv (e+h) (2*(h:ℤ)+1)
 linarith
def takeW (h bits : ℕ) : ℕ → ℤ → ℤ → Form
 | 0,v,e => Form.atom (digitW h e) v
 | n+1,v,e =>
   if v=0 then Form.atom (digitW h e) 0 else
     let len : ℕ := 2^n
     let radix := (1:ℤ) <<< (bits*len)
     let lo := v % radix
     let lo' := if lo < radix/2 then lo else lo-radix
     let hi := (v / radix) + (if lo=lo' then 0 else 1)
     add (takeW h bits n lo' e) (takeW h bits n hi (e+len))
lemma takeW_lowest (h bits n : ℕ) (v e : ℤ) : lowest (encW h) (takeW h bits n v e)=e := by
 induction n generalizing v e with
 | zero => exact digitW_weight h e
 | succ n ih =>
   by_cases hv : v=0
   · simp [takeW,hv,lowest,digitW_weight]
   · simp only [takeW,hv,if_false,lowest,ih]
     have hn : 0 ≤ ((2^n : ℕ):ℤ) := Int.natCast_nonneg _
     omega
lemma pack_takeW (h bits n : ℕ) (v e : ℤ) : pack (encW h) ((2:ℤ)^bits) (takeW h bits n v e)=v := by
 induction n generalizing v e with
 | zero => rfl
 | succ n ih =>
   by_cases hz : v=0
   · simp [takeW,hz,pack]
   · let len : ℕ := 2^n
     let radix := (1:ℤ) <<< (bits*len)
     let lo := v % radix
     let lo' := if lo < radix/2 then lo else lo-radix
     let hi := (v / radix)+(if lo=lo' then 0 else 1)
     have he : pack (encW h) ((2:ℤ)^bits) (takeW h bits (n+1) v e)=lo'+radix*hi := by
       simp only [takeW,hz,if_false,pack,takeW_lowest]
       have hn : 0 ≤ ((2^n : ℕ):ℤ) := Int.natCast_nonneg _
       rw [show min e (e+((2^n:ℕ):ℤ))=e by omega]
       rw [show (e+((2^n:ℕ):ℤ)-e).toNat=(2^n:ℕ) by rw [add_sub_cancel_left,Int.toNat_natCast]]
       simp only [sub_self,Int.toNat_zero,pow_zero,one_mul,ih]
       have hr : ((2:ℤ)^bits)^len=radix := by simp [radix,Int.shiftLeft_eq',pow_mul]
       rw [hr]
     rw [he]
     have h' := Int.emod_add_mul_ediv v radix
     change lo+radix*(v/radix)=v at h'
     by_cases hl : lo < radix/2
     · have hk : lo'=lo := if_pos hl
       simpa [hi,hk] using h'
     · have hk : lo'=lo-radix := if_neg hl
       have hne : lo≠lo-radix := by
         have hr : radix≠0 := by simp [radix,Int.shiftLeft_eq']
         omega
       simp only [hi,hk,if_neg hne,mul_add,mul_one]
       linarith
def quotW (h bits n : ℕ) (E P : Form) : Form :=
 takeW h bits n ((pack2WithLowest (encW h) bits E).2/(pack2WithLowest (encW h) bits P).2)
   (lowest (encW h) E-lowest (encW h) P)
def residW (h bits n : ℕ) (E P : Form) : Form := sub E (mul P (quotW h bits n E P))
def checkW (h bits n : ℕ) (E P : Form) : Bool :=
 decide (nzB SparseLaurent.xExp (residW h bits n E P)≤ h) &&
 decide (nzB zW (residW h bits n E P)=0) &&
 decide (nzB lastW (residW h bits n E P)=0) &&
 decide (mass (residW h bits n E P) < 2^bits) &&
 ((pack2WithLowest (encW h) bits E).2 % (pack2WithLowest (encW h) bits P).2 == 0)
private lemma pack_subW (h : ℕ) (B : ℤ) (x y : Form) (hl : lowest (encW h) x=lowest (encW h) y) :
   pack (encW h) B (sub x y)=pack (encW h) B x-pack (encW h) B y := by
 simp only [sub,scale,PackedLaurent.Form.constant,pack,lowest,map_zero,zero_add,←hl,min_self,sub_self,
   Int.toNat_zero,pow_zero,one_mul,Int.cast_id,neg_one_mul,sub_eq_add_neg]
lemma exact_of_checkW (h bits n : ℕ) (E P : Form) (hc : checkW h bits n E P=true) :
   denotation E=denotation P*denotation (quotW h bits n E P) := by
 simp only [checkW,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
 obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := hc
 set R := residW h bits n E P with hR
 have boxed : ↑(denotation R).coeff.support ⊆ boxW h := by
   intro e he
   have a₁ := (nzB_coord SparseLaurent.xExp R e he).trans h1
   have a₂ := nzB_coord zW R e he
   have a₃ := nzB_coord lastW R e he
   rw [h2] at a₂
   rw [h3] at a₃
   exact ⟨a₁,Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero a₂),Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero a₃)⟩
 have hB : ((2:ℤ)^bits).natAbs=2^bits := by rw [Int.natAbs_pow]; rfl
 have packed : pack (encW h) ((2:ℤ)^bits) R=0 := by
   simp only [pack2WithLowest_correct,pack2_eq] at h5
   have hL : lowest (encW h) (mul P (quotW h bits n E P))=lowest (encW h) E := by
     change lowest (encW h) P+lowest (encW h) (takeW h bits n _ _)=_
     rw [takeW_lowest]
     ring
   rw [hR]
   unfold residW
   rw [pack_subW _ _ _ _ hL.symm]
   change pack (encW h) _ E-pack (encW h) _ P*pack (encW h) _ (quotW h bits n E P)=0
   unfold quotW
   rw [pack_takeW]
   simp only [pack2WithLowest_correct,pack2_eq]
   have he := Int.emod_add_mul_ediv (pack (encW h) ((2:ℤ)^bits) E) (pack (encW h) ((2:ℤ)^bits) P)
   rw [h5,zero_add] at he
   exact sub_eq_zero.mpr he.symm
 have hZ : denotation R=0 := zero_of_pack_zero (encW h) ((2:ℤ)^bits) (pow_ne_zero bits (by decide))
   R (boxW h) (encW_inj h) boxed (by rw [hB]; exact h4) packed
 have hneg : (single (0:Exp) (-1):Laurent Exp)= -1 := by
   change (AddMonoidAlgebra.singleZeroRingHom : ℤ →+* Laurent Exp) (-1)=_
   rw [map_neg,map_one]
 change denotation E+single (0:Exp) (-1)*(denotation P*denotation (quotW h bits n E P))=0 at hZ
 rw [hneg,neg_one_mul,←sub_eq_add_neg,sub_eq_zero] at hZ
 exact hZ
end A329073.H3
end
section
namespace A329073.H3
open A329105
open PackedLaurent (Form)
open PackedLaurent.Form (denotation mass add mul sub scale pow constant logDiff sum)
def formOf (l : List (ℤ × ℤ × ℤ)) : Form := sum (l.map fun (i,j,c) => .atom (i,j,0,0) c)
def phiL : List (ℤ × ℤ × ℤ) := [
 (6,0,3600),(5,0,2400),(4,0,400),(3,2,120),(2,2,52),(1,2,-8),
 (0,4,1),(0,2,-4)]
def phiF : Form := formOf phiL
def YL : List (ℤ × ℤ × ℤ) := [
 (3,-2,-869400),(2,-1,29700),(2,-2,-3103200),(1,-1,-92160),(1,-2,10855200),(0,0,-14076),
 (0,-1,-1001460),(0,-2,12700000),(-1,1,495),(-1,0,-68700),(-1,-1,622520),(-1,-2,-14333600),
 (-2,1,-1050),(-2,0,224620),(-2,-1,2153700),(-2,-2,-15412800),(-3,1,-21315),(-3,0,282290),
 (-3,-1,-139500),(-3,-2,3310200),(-4,1,13265),(-4,0,-394200),(-4,-1,-1225800),(-4,-2,5743200),
 (-5,1,50890),(-5,0,-338872),(-5,-1,-194800),(-5,-2,336200),(-6,1,-13251),(-6,0,190700),
 (-6,-1,221900),(-6,-2,-788800),(-7,1,-34387),(-7,0,152350),(-7,-1,53800),(-7,-2,-126800),
 (-8,1,2598),(-8,0,-34000),(-8,-1,-14500),(-8,-2,43200),(-9,1,8859),(-9,0,-29700),
 (-9,-1,-4200),(-9,-2,9200),(-10,1,-4),(-10,0,2440),(-10,-1,300),(-10,-2,-800),
 (-11,1,-1009),(-11,0,2750),(-11,-1,100),(-11,-2,-200),(-12,1,-23),(-12,0,-60),
 (-13,1,52),(-13,0,-120),(-14,1,1),(-15,1,-1),(-15,0,2)]
def YF : Form := formOf YL
def dxF (f : Form) : Form := mul (.atom (-1,0,0,0) 1) (logDiff SparseLaurent.xExp f)
def dyF (f : Form) : Form := mul (.atom (0,-1,0,0) 1) (logDiff SparseLaurent.yExp f)
def aF : Form := dyF phiF
def bF : Form := scale (-1) (dxF phiF)
def dF (f : Form) : Form := add (mul aF (dxF f)) (mul bF (dyF f))
def daF : Form := dF aF
def Y1F : Form := dF YF
def Y2F : Form := sub (mul aF (dF Y1F)) (mul Y1F daF)
def Y3F : Form := sub (mul aF (dF Y2F)) (scale 3 (mul Y2F daF))
def Y4F : Form := sub (mul aF (dF Y3F)) (scale 5 (mul Y3F daF))
def numHF : Form := formOf [
 (8,0,2700),(7,0,-2340),(6,0,2613),(5,0,1386),(4,0,311),(3,0,112),
 (2,0,15),(1,0,2),(0,0,1)]
def denHF : Form := formOf [
 (10,0,3600),(9,0,-4440),(8,0,-1631),(7,0,1970),(6,0,671),(5,0,-124),
 (4,0,-49),(3,0,2),(2,0,1)]
def YYF : Form := mul (pow YF 2) (pow (sub YF (constant 1024)) 2)
def QF : Form := add (sub (pow YF 2) (scale 1216 YF)) (constant 983040)
def schwarzF : Form :=
 sub (sub (mul (mul numHF (pow aF 4)) (mul (pow Y1F 2) YYF))
   (mul (mul denHF QF) (mul (pow Y1F 4) (pow aF 2))))
   (mul (mul denHF (sub (scale 2 (mul Y1F Y3F)) (scale 3 (pow Y2F 2)))) YYF)
def DeltaF : Form := formOf [(2,0,20),(3,0,60)]
def YtL : List (ℤ × ℤ × ℤ) := [
 (8,-1,106920000),(7,-1,-119880000),(6,0,-50673600),(6,-1,-4795200000),
 (5,1,1782000),(5,0,-281102400),(5,-1,-1810440000),(4,1,-4935600),
 (4,0,638121600),(4,-1,12314400000),(3,2,-869400),(3,1,-61930800),
 (3,0,1527852000),(3,-1,8914584000),(2,2,-3103200),(2,1,17322000),
 (2,0,-651776000),(2,-1,-6519608000),(1,2,10855200),(1,1,141672400),
 (1,0,-2053103200),(1,-1,-7413376000),(0,2,12700000),(0,1,34704000),
 (0,0,-284452800),(0,-1,-107160000),(-1,2,-14333600),(-1,1,-76338000),
 (-1,0,870591200),(-1,-1,1824640000),(-2,2,-15412800),(-2,1,-36204000),
 (-2,0,319520000),(-2,-1,439824000),(-3,2,3310200),(-3,1,9418000),
 (-3,0,-127580000),(-3,-1,-152328000),(-4,2,5743200),(-4,1,7666000),
 (-4,0,-76096000),(-4,-1,-66416000),(-5,2,336200),(-5,1,206000),
 (-5,0,3876000),(-5,-1,1720000),(-6,2,-788800),(-6,1,-542000),
 (-6,0,7360000),(-6,-1,3560000),(-7,2,-126800),(-7,1,-66000),
 (-7,0,524000),(-7,-1,272000),(-8,2,43200),(-8,1,12000),
 (-8,0,-312000),(-8,-1,-64000),(-9,2,9200),(-9,1,2000),
 (-9,0,-40800),(-9,-1,-8000),(-10,2,-800),(-10,0,4800),
 (-11,2,-200),(-11,0,800)]
def YtF : Form := formOf YtL
def Z1F : Form := sub (mul DeltaF (dF YtF)) (scale 2 (mul YtF (dF DeltaF)))
def muAF : Form := formOf [
 (13,0,-414099),(12,0,-8209539),(11,0,12165606),(10,0,35621262),(9,0,-21612915),(8,0,-49315419),
 (7,0,-2741716),(6,0,21529436),(5,0,11278415),(4,0,2188463),(3,0,161438),(2,0,4422),
 (1,0,7),(0,0,-1)]
def muBF : Form := formOf [
 (12,0,943299),(11,0,-1930284),(10,0,-12332412),(9,0,7514640),(8,0,26967195),(7,0,2911968),
 (6,0,-15769864),(5,0,-9543496),(4,0,-2040223),(3,0,-157044),(2,0,-4412),(1,0,-8),
 (0,0,1)]
def wF : Form := .atom (0,1,0,0) 1
def zF : Form := .atom (1,0,0,0) 1
def linF (c0 c1 : ℤ) : Form := formOf [(0,0,c0),(1,0,c1)]
def muCoreF : Form := add (mul (scale 2 wF) muAF) (mul muBF (add (mul wF wF) DeltaF))
def muFacF : Form :=
 mul (pow zF 14) (mul (linF (-1) 1) (mul (pow (linF 1 1) 3) (mul (linF 1 3) (mul (linF 1 4)
   (mul (linF (-1) 5) (formOf [(3,0,5),(2,0,-15),(1,0,-5),(0,0,-1)]))))))
def muDenF : Form := mul (pow zF 16) (mul (linF (-1) 1) (mul (linF 1 3) (mul (linF 1 4) (linF (-1) 5))))
def muF : Form :=
 sub (mul (mul Y1F Z1F) (mul (pow muDenF 2) wF))
   (scale 60 (mul (pow DeltaF 3) (mul (pow aF 2) (mul muFacF muCoreF))))
end A329073.H3
end
section
namespace A329073.H3
open A329105
open PackedLaurent (Form)
open PackedLaurent.Form (denotation)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma schwarz_exact : denotation schwarzF=denotation phiF*denotation (quotW 150 268 14 schwarzF phiF) :=
 exact_of_checkW 150 268 14 _ _ (by decide +kernel)
end A329073.H3
end
section
namespace A329073.H3
open A329105
open PackedLaurent (Form)
open PackedLaurent.Form (denotation)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mu_exact : denotation muF=denotation phiF*denotation (quotW 150 124 12 muF phiF) :=
 exact_of_checkW 150 124 12 _ _ (by decide +kernel)
end A329073.H3
end
section
namespace A329073.H3
end A329073.H3
end
section
namespace A329073.H3
noncomputable section
def hc (k : ℕ) : ℝ := (Nat.choose (4*k) (2*k) : ℝ)*(Nat.choose (2*k) k : ℝ)^2
def TR (x : ℝ) : ℝ := ∑' k : ℕ, hc k*x^k
def Tθ (j : ℕ) (x : ℝ) : ℝ := ∑' k : ℕ, (k:ℝ)^j*hc k*x^k
lemma Tθ_zero (x : ℝ) : Tθ 0 x=TR x := by simp [Tθ,TR]
lemma hc_nonneg (k : ℕ) : 0 ≤ hc k := by unfold hc; positivity
lemma hc_eq (k : ℕ) : hc k=(Nat.centralBinom (2*k):ℝ)*(Nat.centralBinom k:ℝ)^2 := by
 unfold hc
 rw [Nat.centralBinom_eq_two_mul_choose,Nat.centralBinom_eq_two_mul_choose,
   show 2*(2*k)=4*k by ring]
lemma hc_le (k : ℕ) : hc k ≤ 256^k := by
 unfold hc
 have h1 : (Nat.choose (4*k) (2*k) : ℝ) ≤ 16^k := by
   have h := Nat.choose_le_two_pow (4*k) (2*k)
   have e : (2:ℕ)^(4*k)=16^k := by rw [pow_mul]; norm_num
   rw [e] at h
   exact_mod_cast h
 have h2 : (Nat.choose (2*k) k : ℝ) ≤ 4^k := by
   have h := Nat.choose_le_two_pow (2*k) k
   have e : (2:ℕ)^(2*k)=4^k := by rw [pow_mul]; norm_num
   rw [e] at h
   exact_mod_cast h
 calc _ ≤ (16:ℝ)^k*(4^k)^2 := by gcongr
   _ = 256^k := by
     rw [show (256:ℝ)=16*4*4 by norm_num,mul_pow,mul_pow]
     ring
lemma hc_succ (k : ℕ) :
   ((k:ℝ)+1)^3*hc (k+1)=4*(4*k+1)*(4*k+2)*(4*k+3)*hc k := by
 rw [hc_eq,hc_eq,show 2*(k+1)=2*k+1+1 by ring]
 have e1 := Nat.succ_mul_centralBinom_succ (2*k+1)
 have e2 := Nat.succ_mul_centralBinom_succ (2*k)
 have e3 := Nat.succ_mul_centralBinom_succ k
 have f1 : ((2*k+1+1 : ℕ):ℝ)*(Nat.centralBinom (2*k+1+1):ℝ)=
     2*(2*((2*k+1:ℕ):ℝ)+1)*(Nat.centralBinom (2*k+1):ℝ) := by exact_mod_cast e1
 have f2 : ((2*k+1 : ℕ):ℝ)*(Nat.centralBinom (2*k+1):ℝ)=
     2*(2*((2*k:ℕ):ℝ)+1)*(Nat.centralBinom (2*k):ℝ) := by exact_mod_cast e2
 have f3 : ((k+1 : ℕ):ℝ)*(Nat.centralBinom (k+1):ℝ)=
     2*(2*(k:ℝ)+1)*(Nat.centralBinom k:ℝ) := by exact_mod_cast e3
 set C := (Nat.centralBinom (2*k+1+1):ℝ)
 set B := (Nat.centralBinom (2*k+1):ℝ)
 set A := (Nat.centralBinom (2*k):ℝ)
 set E := (Nat.centralBinom (k+1):ℝ)
 set D := (Nat.centralBinom k:ℝ)
 push_cast at f1 f2 f3 ⊢
 linear_combination (((k:ℝ)+1)*C*(((k:ℝ)+1)*E+2*(2*(k:ℝ)+1)*D))*f3+
   (2*(2*(k:ℝ)+1)^2*D^2)*f1+(4*(2*(k:ℝ)+1)*(4*(k:ℝ)+3)*D^2)*f2
lemma summable_Tθ (j : ℕ) {x : ℝ} (hx : |x| < 1/256) :
   Summable (fun k : ℕ => (k:ℝ)^j*hc k*x^k) := by
 have hr : ‖256*|x|‖ < 1 := by
   rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
   linarith
 refine Summable.of_norm_bounded (summable_pow_mul_geometric_of_norm_lt_one j hr) (fun k => ?_)
 rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,abs_pow,abs_of_nonneg (hc_nonneg k),Nat.abs_cast,
   mul_pow,mul_assoc]
 have h0 : 0 ≤ |x|^k := by positivity
 have h1 : 0 ≤ (k:ℝ)^j := by positivity
 exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hc_le k) h0) h1
lemma hasSum_Tθ (j : ℕ) {x : ℝ} (hx : |x| < 1/256) :
   HasSum (fun k : ℕ => (k:ℝ)^j*hc k*x^k) (Tθ j x) :=
 (summable_Tθ j hx).hasSum
lemma hasDerivAt_Tθ_tsum (j : ℕ) {x : ℝ} (hx : |x| < 1/256) :
   HasDerivAt (Tθ j) (∑' k : ℕ, (k:ℝ)^j*hc k*((k:ℝ)*x^(k-1))) x := by
 set ρ : ℝ := (|x|+1/256)/2 with hρ
 have hρ0 : 0 < ρ := by rw [hρ]; positivity
 have hxρ : |x| < ρ := by rw [hρ]; linarith
 have hρ1 : ‖256*ρ‖ < 1 := by
   rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
   rw [hρ]; linarith
 let u : ℕ → ℝ := fun k => (k:ℝ)^j*256^k*((k:ℝ)*ρ^(k-1))
 have hu : Summable u := by
   refine ((summable_pow_mul_geometric_of_norm_lt_one (j+1) hρ1).mul_left (1/ρ)).congr (fun k => ?_)
   rcases k with _|k
   · simp [u]
   · simp only [u,Nat.add_sub_cancel]
     push_cast
     field_simp <;> ring
 have ht : IsOpen (Set.Ioo (-ρ) ρ) := isOpen_Ioo
 have hxt : x ∈ Set.Ioo (-ρ) ρ := ⟨by linarith [neg_abs_le x],lt_of_le_of_lt (le_abs_self x) hxρ⟩
 unfold Tθ
 refine hasDerivAt_tsum_of_isPreconnected (g := fun (k : ℕ) (y : ℝ) => (k:ℝ)^j*hc k*y^k)
   (g' := fun (k : ℕ) (y : ℝ) => (k:ℝ)^j*hc k*((k:ℝ)*y^(k-1))) hu ht isPreconnected_Ioo
   (fun k y _ => (hasDerivAt_pow k y).const_mul _) (fun k y hy => ?_) hxt
   (summable_Tθ j hx) hxt
 have hy : |y| ≤ ρ := abs_le.mpr ⟨hy.1.le,hy.2.le⟩
 simp only [u,Real.norm_eq_abs,abs_mul,abs_pow,Nat.abs_cast,abs_of_nonneg (hc_nonneg k)]
 gcongr
 exact hc_le k
lemma mul_deriv_tsum (j : ℕ) (x : ℝ) :
   x*(∑' k : ℕ, (k:ℝ)^j*hc k*((k:ℝ)*x^(k-1)))=Tθ (j+1) x := by
 rw [← tsum_mul_left]
 unfold Tθ
 congr 1
 funext k
 rcases k with _|k
 · simp
 · simp only [Nat.add_sub_cancel]
   push_cast
   ring
lemma hasDerivAt_Tθ (j : ℕ) {x : ℝ} (hx : |x| < 1/256) (hx0 : x≠0) :
   HasDerivAt (Tθ j) (Tθ (j+1) x/x) x := by
 have h := hasDerivAt_Tθ_tsum j hx
 have e := mul_deriv_tsum j x
 convert h using 1
 rw [← e]
 field_simp
lemma Tθ_ode {x : ℝ} (hx : |x| < 1/256) :
   Tθ 3 x=4*x*(64*Tθ 3 x+96*Tθ 2 x+44*Tθ 1 x+6*Tθ 0 x) := by
 have h3 := hasSum_Tθ 3 hx
 have h2 := hasSum_Tθ 2 hx
 have h1 := hasSum_Tθ 1 hx
 have h0 := hasSum_Tθ 0 hx
 have hs : HasSum (fun k : ℕ => ((k+1:ℕ):ℝ)^3*hc (k+1)*x^(k+1)) (Tθ 3 x) := by
   have := (hasSum_nat_add_iff' 1).mpr h3
   simpa using this
 have hr : HasSum (fun k : ℕ => ((k+1:ℕ):ℝ)^3*hc (k+1)*x^(k+1))
     (4*x*(64*Tθ 3 x+96*Tθ 2 x+44*Tθ 1 x+6*Tθ 0 x)) := by
   have hc' := ((((h3.mul_left 64).add (h2.mul_left 96)).add (h1.mul_left 44)).add
     (h0.mul_left 6)).mul_left (4*x)
   have hf : (fun k : ℕ => ((k+1:ℕ):ℝ)^3*hc (k+1)*x^(k+1))=(fun i : ℕ => 4*x*(64*((i:ℝ)^3*hc i*x^i)+
       96*((i:ℝ)^2*hc i*x^i)+44*((i:ℝ)^1*hc i*x^i)+6*((i:ℝ)^0*hc i*x^i))) := by
     funext k
     push_cast
     have e := hc_succ k
     linear_combination x^(k+1)*e
   rw [hf]
   exact hc'
 exact hs.unique hr
end
end A329073.H3
namespace A329073.H3
def Jet3 (S : Set ℝ) (f f1 f2 f3 : ℝ → ℝ) : Prop :=
 ∀ t ∈ S, HasDerivAt f (f1 t) t ∧ HasDerivAt f1 (f2 t) t ∧ HasDerivAt f2 (f3 t) t
def Jet4 (S : Set ℝ) (f f1 f2 f3 f4 : ℝ → ℝ) : Prop :=
 Jet3 S f f1 f2 f3 ∧ ∀ t ∈ S, HasDerivAt f3 (f4 t) t
lemma Jet4.tail {S : Set ℝ} {f f1 f2 f3 f4 : ℝ → ℝ} (h : Jet4 S f f1 f2 f3 f4) :
   Jet3 S f1 f2 f3 f4 := fun t ht => ⟨(h.1 t ht).2.1,(h.1 t ht).2.2,h.2 t ht⟩
lemma Jet3.mul {S : Set ℝ} {f f1 f2 f3 g g1 g2 g3 : ℝ → ℝ}
   (hf : Jet3 S f f1 f2 f3) (hg : Jet3 S g g1 g2 g3) :
   Jet3 S (fun t => f t*g t) (fun t => f1 t*g t+f t*g1 t)
     (fun t => f2 t*g t+2*(f1 t*g1 t)+f t*g2 t)
     (fun t => f3 t*g t+3*(f2 t*g1 t)+3*(f1 t*g2 t)+f t*g3 t) := by
 intro t ht
 obtain ⟨a0,a1,a2⟩ := hf t ht
 obtain ⟨b0,b1,b2⟩ := hg t ht
 refine ⟨a0.mul b0,?_,?_⟩
 · exact ((a1.mul b0).add (a0.mul b1)).congr_deriv (by (try simp only [Function.comp_apply,Pi.pow_apply,Pi.neg_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.inv_apply,Nat.cast_ofNat]); first | ring1 | (field_simp [h] <;> ring))
 · exact (((a2.mul b0).add ((a1.mul b1).const_mul 2)).add (a0.mul b2)).congr_deriv (by (try simp only [Function.comp_apply,Pi.pow_apply,Pi.neg_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.inv_apply,Nat.cast_ofNat]); first | ring1 | (field_simp [h] <;> ring))
lemma Jet3.const_mul {S : Set ℝ} {f f1 f2 f3 : ℝ → ℝ} (c : ℝ) (hf : Jet3 S f f1 f2 f3) :
   Jet3 S (fun t => c*f t) (fun t => c*f1 t) (fun t => c*f2 t) (fun t => c*f3 t) := by
 intro t ht
 obtain ⟨a0,a1,a2⟩ := hf t ht
 exact ⟨a0.const_mul c,a1.const_mul c,a2.const_mul c⟩
lemma Jet3.congr {S : Set ℝ} {f g f1 f2 f3 : ℝ → ℝ} (hS : IsOpen S) (hf : Jet3 S f f1 f2 f3)
   (he : ∀ t ∈ S, f t=g t) : Jet3 S g f1 f2 f3 := by
 intro t ht
 obtain ⟨a0,a1,a2⟩ := hf t ht
 refine ⟨a0.congr_of_eventuallyEq ?_,a1,a2⟩
 filter_upwards [hS.mem_nhds ht] with s hs
 exact (he s hs).symm
lemma Jet3.comp {S V : Set ℝ} {x x1 x2 x3 φ φ1 φ2 φ3 : ℝ → ℝ}
   (hφ : Jet3 V φ φ1 φ2 φ3) (hx : Jet3 S x x1 x2 x3) (hm : ∀ t ∈ S, x t ∈ V) :
   Jet3 S (fun t => φ (x t)) (fun t => φ1 (x t)*x1 t)
     (fun t => φ2 (x t)*x1 t^2+φ1 (x t)*x2 t)
     (fun t => φ3 (x t)*x1 t^3+3*(φ2 (x t)*x1 t*x2 t)+φ1 (x t)*x3 t) := by
 intro t ht
 obtain ⟨a0,a1,a2⟩ := hφ (x t) (hm t ht)
 obtain ⟨b0,b1,b2⟩ := hx t ht
 refine ⟨a0.comp t b0,?_,?_⟩
 · exact ((a1.comp t b0).mul b1).congr_deriv (by (try simp only [Function.comp_apply,Pi.pow_apply,Pi.neg_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.inv_apply,Nat.cast_ofNat]); first | ring1 | (field_simp [h] <;> ring))
 · exact (((a2.comp t b0).mul (b1.pow 2)).add ((a1.comp t b0).mul b2)).congr_deriv (by (try simp only [Function.comp_apply,Pi.pow_apply,Pi.neg_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.inv_apply,Nat.cast_ofNat]); first | ring1 | (field_simp [h] <;> ring))
lemma Jet3.inv {S : Set ℝ} {f f1 f2 f3 : ℝ → ℝ} (hf : Jet3 S f f1 f2 f3) (h0 : ∀ t ∈ S, f t≠0) :
   Jet3 S (fun t => (f t)⁻¹) (fun t => -f1 t/f t^2) (fun t => (2*f1 t^2-f t*f2 t)/f t^3)
     (fun t => (-(f t^2*f3 t)+6*(f t*f1 t*f2 t)-6*f1 t^3)/f t^4) := by
 intro t ht
 obtain ⟨a0,a1,a2⟩ := hf t ht
 have h := h0 t ht
 refine ⟨?_,?_,?_⟩
 · exact a0.inv h
 · exact ((a1.neg).div (a0.pow 2) (pow_ne_zero 2 h)).congr_deriv (by (try simp only [Function.comp_apply,Pi.pow_apply,Pi.neg_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.inv_apply,Nat.cast_ofNat]); first | ring1 | (field_simp [h] <;> ring))
 · exact ((((a1.pow 2).const_mul 2).sub (a0.mul a2)).div (a0.pow 3) (pow_ne_zero 3 h)).congr_deriv (by (try simp only [Function.comp_apply,Pi.pow_apply,Pi.neg_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.inv_apply,Nat.cast_ofNat]); first | ring1 | (field_simp [h] <;> ring))
lemma Jet4.inv {S : Set ℝ} {f f1 f2 f3 f4 : ℝ → ℝ} (hf : Jet4 S f f1 f2 f3 f4) (h0 : ∀ t ∈ S, f t≠0) :
   Jet4 S (fun t => (f t)⁻¹) (fun t => -f1 t/f t^2) (fun t => (2*f1 t^2-f t*f2 t)/f t^3)
     (fun t => (-(f t^2*f3 t)+6*(f t*f1 t*f2 t)-6*f1 t^3)/f t^4)
     (fun t => (-(f t^3*f4 t)+8*(f t^2*f1 t*f3 t)+6*(f t^2*f2 t^2)-36*(f t*f1 t^2*f2 t)
       +24*f1 t^4)/f t^5) := by
 refine ⟨hf.1.inv h0,fun t ht => ?_⟩
 obtain ⟨a0,a1,a2⟩ := hf.1 t ht
 have a3 := hf.2 t ht
 have h := h0 t ht
 have e := ((((a0.pow 2).mul a3).neg.add ((((a0.mul a1).mul a2).const_mul 6))).sub
   ((a1.pow 3).const_mul 6)).div (a0.pow 4) (pow_ne_zero 4 h)
 exact e.congr_deriv (by (try simp only [Function.comp_apply,Pi.pow_apply,Pi.neg_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.inv_apply,Nat.cast_ofNat]); first | ring1 | (field_simp [h] <;> ring))
noncomputable def hS (u u1 u2 : ℝ) : ℝ := (u2/u-3/2*(u1/u)^2)/2
lemma pullback {S V : Set ℝ} {x x1 x2 x3 x4 φ φ1 φ2 φ3 I I1 Jp Jp1 : ℝ → ℝ}
   (hSo : IsOpen S) (hx : Jet4 S x x1 x2 x3 x4) (hm : ∀ t ∈ S, x t ∈ V)
   (hu : ∀ t ∈ S, x1 t≠0) (hφ : Jet3 V φ φ1 φ2 φ3)
   (hode : ∀ y ∈ V, φ3 y+4*I y*φ1 y+2*I1 y*φ y=0)
   (hI : ∀ y ∈ V, HasDerivAt I (I1 y) y) (hJ : ∀ t ∈ S, HasDerivAt Jp (Jp1 t) t)
   (hsch : ∀ t ∈ S, Jp t=x1 t^2*I (x t)+hS (x1 t) (x2 t) (x3 t)) :
   ∃ ψ1 ψ2 ψ3 : ℝ → ℝ, Jet3 S (fun t => φ (x t)/x1 t) ψ1 ψ2 ψ3 ∧
     ∀ t ∈ S, ψ3 t+4*Jp t*ψ1 t+2*Jp1 t*(φ (x t)/x1 t)=0 := by
 have hc := hφ.comp hx.1 hm
 have hv := hx.tail.inv hu
 have hp := hc.mul hv
 refine ⟨_,_,_,hp.congr hSo (fun t _ => by simp [div_eq_mul_inv]),fun t ht => ?_⟩
 obtain ⟨b0,b1,b2⟩ := hx.1 t ht
 have b3 := hx.2 t ht
 obtain ⟨c0,_,_⟩ := hφ (x t) (hm t ht)
 have h := hu t ht
 have hi := hI (x t) (hm t ht)
 have hr : HasDerivAt (fun s => x1 s^2*I (x s)+hS (x1 s) (x2 s) (x3 s))
     (2*x1 t*x2 t*I (x t)+x1 t^2*(I1 (x t)*x1 t)+
       (x4 t/x1 t-x3 t*x2 t/x1 t^2-3*(x2 t/x1 t)*(x3 t/x1 t-x2 t^2/x1 t^2))/2) t := by
   have e := ((b1.pow 2).mul (hi.comp t b0)).add
     ((((b3.div b1 h).sub (((b2.div b1 h).pow 2).const_mul (3/2)))).div_const 2)
   exact e.congr_deriv (by simp only [Function.comp_apply,Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Nat.cast_ofNat]; field_simp [h]; first | ring1 | linear_combination (3*x2 t^3-3*x1 t*x2 t*x3 t)*(mul_inv_cancel₀ h))
 have hJ' : HasDerivAt Jp (2*x1 t*x2 t*I (x t)+x1 t^2*(I1 (x t)*x1 t)+
       (x4 t/x1 t-x3 t*x2 t/x1 t^2-3*(x2 t/x1 t)*(x3 t/x1 t-x2 t^2/x1 t^2))/2) t := by
   refine hr.congr_of_eventuallyEq ?_
   filter_upwards [hSo.mem_nhds ht] with s hs
   exact hsch s hs
 rw [(hJ t ht).unique hJ',hsch t ht]
 have ho := hode (x t) (hm t ht)
 have h3 : φ3 (x t)=-(4*I (x t)*φ1 (x t)+2*I1 (x t)*φ (x t)) := by linarith
 simp only [hS]
 rw [h3]
 field_simp [h] <;> ring
end A329073.H3
namespace A329073.H3
noncomputable section
def IT (x : ℝ) : ℝ := (61440*x^2-304*x+1)/(4*x^2*(1-256*x)^2)
def IT1 (x : ℝ) : ℝ := ((122880*x-304)*(4*x^2*(1-256*x)^2)-
 (61440*x^2-304*x+1)*(8*x*(1-256*x)^2-2048*x^2*(1-256*x)))/(4*x^2*(1-256*x)^2)^2
lemma hasDerivAt_IT (x : ℝ) (hx : x≠0) (hx' : 1-256*x≠0) : HasDerivAt IT (IT1 x) x := by
 have hn : HasDerivAt (fun x : ℝ => 61440*x^2-304*x+1) (122880*x-304) x := by
   have := (((hasDerivAt_pow 2 x).const_mul 61440).sub ((hasDerivAt_id' x).const_mul 304)).add_const 1
   refine this.congr_deriv ?_
   (try simp only [Function.comp_apply,Pi.pow_apply,Pi.neg_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.inv_apply,Nat.cast_ofNat]) <;> push_cast <;> ring
 have hd : HasDerivAt (fun x : ℝ => 4*x^2*(1-256*x)^2) (8*x*(1-256*x)^2-2048*x^2*(1-256*x)) x := by
   have := ((hasDerivAt_pow 2 x).const_mul 4).mul ((((hasDerivAt_id' x).const_mul 256).const_sub 1).pow 2)
   refine this.congr_deriv ?_
   (try simp only [Function.comp_apply,Pi.pow_apply,Pi.neg_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.inv_apply,Nat.cast_ofNat]) <;> push_cast <;> ring
 exact hn.div hd (by positivity)
def V : Set ℝ := Set.Ioo (-1/256) 0
def rT (y : ℝ) : ℝ := Real.sqrt (1-256*y)
def φT (y : ℝ) : ℝ := y*rT y*TR y
def T1f (y : ℝ) : ℝ := Tθ 1 y/y
def T2f (y : ℝ) : ℝ := (Tθ 2 y-Tθ 1 y)/y^2
def T3f (y : ℝ) : ℝ := (Tθ 3 y-3*Tθ 2 y+2*Tθ 1 y)/y^3
lemma V_abs {y : ℝ} (hy : y ∈ V) : |y| < 1/256 := abs_lt.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
lemma jetT : Jet3 V TR T1f T2f T3f := by
 intro y hy
 have ha := V_abs hy
 have h0 : y≠0 := hy.2.ne
 have e : Tθ 0=TR := funext Tθ_zero
 have d0 : HasDerivAt (Tθ 0) (Tθ 1 y/y) y := hasDerivAt_Tθ 0 ha h0
 have d1 : HasDerivAt (Tθ 1) (Tθ 2 y/y) y := hasDerivAt_Tθ 1 ha h0
 have d2 : HasDerivAt (Tθ 2) (Tθ 3 y/y) y := hasDerivAt_Tθ 2 ha h0
 rw [e] at d0
 refine ⟨d0,?_,?_⟩
 · refine (d1.div (hasDerivAt_id' y) h0).congr_deriv ?_
   unfold T2f; field_simp <;> ring
 · refine ((d2.sub d1).div ((hasDerivAt_id' y).pow 2) (pow_ne_zero 2 h0)).congr_deriv ?_
   unfold T3f; simp only [Pi.pow_apply,Pi.sub_apply,Nat.cast_ofNat]; field_simp [h0] <;> ring
def rT1 (y : ℝ) : ℝ := -128/rT y
def r2 (y : ℝ) : ℝ := -16384/rT y^3
def r3 (y : ℝ) : ℝ := -6291456/rT y^5
lemma rT_pos {y : ℝ} (hy : y ∈ V) : 0 < rT y := Real.sqrt_pos.mpr (by linarith [hy.2])
lemma jetR : Jet3 V rT rT1 r2 r3 := by
 intro y hy
 have hp := rT_pos hy
 have hr : HasDerivAt rT (rT1 y) y := by
   have := (((hasDerivAt_id' y).const_mul 256).const_sub 1).sqrt (by linarith [hy.2])
   refine this.congr_deriv ?_
   unfold rT1 rT; field_simp <;> ring
 refine ⟨hr,?_,?_⟩
 · refine ((hasDerivAt_const y (-128:ℝ)).div hr hp.ne').congr_deriv ?_
   unfold rT1 r2; field_simp <;> ring
 · refine ((hasDerivAt_const y (-16384:ℝ)).div (hr.pow 3) (pow_ne_zero 3 hp.ne')).congr_deriv ?_
   unfold rT1 r3; simp only [Pi.pow_apply,Nat.cast_ofNat]; field_simp [hp.ne'] <;> ring
lemma jetId : Jet3 V (fun y => y) (fun _ => 1) (fun _ => 0) (fun _ => 0) := by
 intro y _
 exact ⟨hasDerivAt_id' y,hasDerivAt_const y 1,hasDerivAt_const y 0⟩
lemma phiT_normal : ∃ φ1 φ2 φ3 : ℝ → ℝ, Jet3 V φT φ1 φ2 φ3 ∧
   ∀ y ∈ V, φ3 y+4*IT y*φ1 y+2*IT1 y*φT y=0 := by
 have hJ := (jetId.mul jetR).mul jetT
 refine ⟨_,_,_,hJ,fun y hy => ?_⟩
 have ha := V_abs hy
 have h0 : y≠0 := hy.2.ne
 have h1 : 1-256*y≠0 := by linarith [hy.2]
 have hode := Tθ_ode ha
 have hT3 : Tθ 3 y=4*y*(96*Tθ 2 y+44*Tθ 1 y+6*TR y)/(1-256*y) := by
   rw [eq_div_iff h1,← Tθ_zero]; linear_combination hode
 have hr2 : rT y^2=1-256*y := Real.sq_sqrt (by linarith [hy.2])
 have hp := (rT_pos hy).ne'
 simp only [φT,T1f,T2f,T3f,rT1,r2,r3,IT,IT1]
 rw [hT3,← hr2]
 generalize Tθ 1 y=a at *
 generalize Tθ 2 y=b at *
 generalize TR y=c at *
 generalize rT y=r at *
 have hy' : y=(1-r^2)/256 := by linarith
 subst hy'
 have : 1-r^2≠0 := by intro h; apply h0; rw [h]; ring
 field_simp <;> ring
end
end A329073.H3
end
section
namespace A329073.H3
open A329105 CartierResidue AddMonoidAlgebra
open PackedLaurent (Form)
open PackedLaurent.Form (denotation add mul sub scale pow constant logDiff sum)
open SparseLaurent (Exp)
noncomputable section
def ev2 (x y : ℝ) : Form → ℝ
 | .atom e c => (c:ℝ)*x^e.1*y^e.2.1
 | .add f g => ev2 x y f+ev2 x y g
 | .mul f g => ev2 x y f*ev2 x y g
private def mono2 (x y : ℝ) (hx : x≠0) (hy : y≠0) : Multiplicative Exp →* ℝ where
 toFun e := x^((Multiplicative.toAdd e).1)*y^((Multiplicative.toAdd e).2.1)
 map_one' := by change x^(0:ℤ)*y^(0:ℤ)=1; simp
 map_mul' e f := by
   change x^((e.toAdd).1+(f.toAdd).1)*y^((e.toAdd).2.1+(f.toAdd).2.1)=_
   rw [zpow_add₀ hx,zpow_add₀ hy]
   change _=(x^(e.toAdd.1)*y^(e.toAdd.2.1))*(x^(f.toAdd.1)*y^(f.toAdd.2.1))
   ring
def evRing2 (x y : ℝ) (hx : x≠0) (hy : y≠0) : Laurent Exp →+* ℝ :=
 liftNCRingHom (Int.castRingHom ℝ) (mono2 x y hx hy) (fun _ _ => Commute.all ..)
lemma evRing2_denotation (x y : ℝ) (hx : x≠0) (hy : y≠0) (f : Form) :
   evRing2 x y hx hy (denotation f)=ev2 x y f := by
 induction f with
 | atom e c =>
   change evRing2 x y hx hy (single e c)=_
   rw [evRing2,liftNCRingHom_single]
   change (c:ℝ)*(x^e.1*y^e.2.1)=_
   simp only [ev2]
   ring
 | add f g hf hg => simp only [denotation,map_add,hf,hg,ev2]
 | mul f g hf hg => simp only [denotation,map_mul,hf,hg,ev2]
lemma ev2_zero_of_exact {E P Q : Form} (h : denotation E=denotation P*denotation Q)
   {x y : ℝ} (hx : x≠0) (hy : y≠0) (hP : ev2 x y P=0) : ev2 x y E=0 := by
 have e := congrArg (evRing2 x y hx hy) h
 rw [map_mul,evRing2_denotation,evRing2_denotation] at e
 rw [e,hP,zero_mul]
lemma ev2_formOf (x y : ℝ) (l : List (ℤ × ℤ × ℤ)) :
   ev2 x y (formOf l)=(l.map fun p => (p.2.2:ℝ)*x^p.1*y^p.2.1).sum := by
 induction l with
 | nil => simp [formOf,sum,ev2,constant]
 | cons p l ih =>
   rcases p with ⟨i,j,c⟩
   change ev2 x y (formOf l) = _ at ih
   change (c:ℝ)*x^i*y^j+ev2 x y (formOf l)=_
   rw [ih]
   simp
lemma ev2_logx_formOf (x y : ℝ) (l : List (ℤ × ℤ × ℤ)) :
   ev2 x y (logDiff SparseLaurent.xExp (formOf l))=
     (l.map fun p => (p.1:ℝ)*(p.2.2:ℝ)*x^p.1*y^p.2.1).sum := by
 induction l with
 | nil => simp [formOf,sum,ev2,constant,logDiff]
 | cons p l ih =>
   rcases p with ⟨i,j,c⟩
   change (((i*c:ℤ)):ℝ)*x^i*y^j+ev2 x y (logDiff SparseLaurent.xExp (formOf l))=_
   rw [ih]
   simp
lemma ev2_logy_formOf (x y : ℝ) (l : List (ℤ × ℤ × ℤ)) :
   ev2 x y (logDiff SparseLaurent.yExp (formOf l))=
     (l.map fun p => (p.2.1:ℝ)*(p.2.2:ℝ)*x^p.1*y^p.2.1).sum := by
 induction l with
 | nil => simp [formOf,sum,ev2,constant,logDiff]
 | cons p l ih =>
   rcases p with ⟨i,j,c⟩
   change (((j*c:ℤ)):ℝ)*x^i*y^j+ev2 x y (logDiff SparseLaurent.yExp (formOf l))=_
   rw [ih]
   simp
lemma ev_phi (t w : ℝ) : ev2 t w phiF=
   3600*t^6+2400*t^5+400*t^4+120*t^3*w^2+52*t^2*w^2-8*t*w^2+w^4-4*w^2 := by
 rw [phiF,ev2_formOf]
 simp [phiL]
 ring
lemma ev_aF (t w : ℝ) (hw : w≠0) : ev2 t w aF=4*w^3+2*(120*t^3+52*t^2-8*t-4)*w := by
 change ((1:ℤ):ℝ)*t^(0:ℤ)*w^(-1:ℤ)*ev2 t w (logDiff SparseLaurent.yExp (formOf phiL))=_
 rw [ev2_logy_formOf]
 simp [phiL]
 field_simp [hw] <;> ring
lemma ev_bF (t w : ℝ) (ht : t≠0) : ev2 t w bF=
   -(21600*t^5+12000*t^4+1600*t^3+360*t^2*w^2+104*t*w^2-8*w^2) := by
 change ((-1:ℤ):ℝ)*t^(0:ℤ)*w^(0:ℤ)*(((1:ℤ):ℝ)*t^(-1:ℤ)*w^(0:ℤ)*
   ev2 t w (logDiff SparseLaurent.xExp (formOf phiL)))=_
 rw [ev2_logx_formOf]
 simp [phiL]
 field_simp [ht] <;> ring
lemma ev_dF (x y : ℝ) (f : Form) :
   ev2 x y (dF f)=ev2 x y aF*ev2 x y (dxF f)+ev2 x y bF*ev2 x y (dyF f) := rfl
lemma hasDerivAt_ev2 (W : ℝ → ℝ) {t w' : ℝ} (ht : t≠0) (hW : W t≠0) (hWd : HasDerivAt W w' t)
   (f : Form) : HasDerivAt (fun s => ev2 s (W s) f)
     (ev2 t (W t) (dxF f)+ev2 t (W t) (dyF f)*w') t := by
 induction f with
 | atom e c =>
   rcases e with ⟨i,j,k,l⟩
   have h1 := (hasDerivAt_zpow i t (Or.inl ht)).const_mul (c:ℝ)
   have h2 := (hasDerivAt_zpow j (W t) (Or.inl hW)).comp t hWd
   refine (h1.mul h2).congr_deriv ?_
   simp only [dxF,dyF,logDiff,ev2,SparseLaurent.xExp,SparseLaurent.yExp,AddMonoidHom.coe_mk,
     ZeroHom.coe_mk,Function.comp_apply]
   rw [zpow_sub_one₀ ht,zpow_sub_one₀ hW]
   push_cast
   simp only [zpow_neg,zpow_one,zpow_zero]
   ring
 | add f g hf hg =>
   refine (hf.add hg).congr_deriv ?_
   simp only [dxF,dyF,logDiff,ev2]
   ring
 | mul f g hf hg =>
   refine (hf.mul hg).congr_deriv ?_
   simp only [dxF,dyF,logDiff,ev2]
   ring
def P1 (t : ℝ) : ℝ := (1-t)*(1+3*t)
def P2 (t : ℝ) : ℝ := (1+3*t)*(1+4*t)*(1-5*t)
def P3 (t : ℝ) : ℝ := (1-t)*(1+4*t)*(1-5*t)
def s1 (t : ℝ) : ℝ := Real.sqrt (P1 t)
def s2 (t : ℝ) : ℝ := Real.sqrt (P2 t)
def s3 (t : ℝ) : ℝ := Real.sqrt (P3 t)
def wc (t : ℝ) : ℝ := s1 t+s2 t
def evc (f : Form) (t : ℝ) : ℝ := ev2 t (wc t) f
section pos
variable {t : ℝ} (h1 : -1/4 < t) (h2 : t < 1/5)
include h1 h2
lemma P1_pos : 0 < P1 t := by unfold P1; apply mul_pos <;> linarith
lemma P2_pos : 0 < P2 t := by unfold P2; apply mul_pos; apply mul_pos; all_goals linarith
lemma P3_pos : 0 < P3 t := by unfold P3; apply mul_pos; apply mul_pos; all_goals linarith
lemma s1_pos : 0 < s1 t := Real.sqrt_pos.mpr (P1_pos h1 h2)
lemma s2_pos : 0 < s2 t := Real.sqrt_pos.mpr (P2_pos h1 h2)
lemma s3_pos : 0 < s3 t := Real.sqrt_pos.mpr (P3_pos h1 h2)
lemma wc_pos : 0 < wc t := add_pos (s1_pos h1 h2) (s2_pos h1 h2)
lemma s1_sq : s1 t^2=P1 t := Real.sq_sqrt (P1_pos h1 h2).le
lemma s2_sq : s2 t^2=P2 t := Real.sq_sqrt (P2_pos h1 h2).le
lemma s3_sq : s3 t^2=P3 t := Real.sq_sqrt (P3_pos h1 h2).le
lemma ev_phi_wc : evc phiF t=0 := by
 have a := s1_sq h1 h2
 have b := s2_sq h1 h2
 unfold evc wc
 rw [ev_phi]
 unfold P1 at a
 unfold P2 at b
 set u := s1 t
 set v := s2 t
 linear_combination (u^2+4*u*v+6*v^2+120*t^3+49*t^2-6*t-3)*a+
   (4*u*v+v^2+60*t^3+11*t^2+6*t+3)*b
lemma ev_aF_wc : evc aF t=8*wc t*s1 t*s2 t := by
 have a := s1_sq h1 h2
 have b := s2_sq h1 h2
 unfold evc
 rw [ev_aF _ _ (wc_pos h1 h2).ne']
 unfold wc
 unfold P1 at a
 unfold P2 at b
 linear_combination (4*(s1 t+s2 t))*a+(4*(s1 t+s2 t))*b
lemma aF_pos : 0 < evc aF t := by
 rw [ev_aF_wc h1 h2]
 have := wc_pos h1 h2; have := s1_pos h1 h2; have := s2_pos h1 h2
 positivity
def wd (t : ℝ) : ℝ := (2-6*t)/(2*s1 t)+(2-46*t-180*t^2)/(2*s2 t)
lemma hasDerivAt_wc : HasDerivAt wc (wd t) t := by
 have d1 : HasDerivAt P1 (2-6*t) t := by
   have := ((hasDerivAt_id' t).const_sub 1).mul (((hasDerivAt_id' t).const_mul 3).const_add 1)
   exact this.congr_deriv (by ring)
 have d2 : HasDerivAt P2 (2-46*t-180*t^2) t := by
   have := ((((hasDerivAt_id' t).const_mul 3).const_add 1).mul
     (((hasDerivAt_id' t).const_mul 4).const_add 1)).mul (((hasDerivAt_id' t).const_mul 5).const_sub 1)
   exact this.congr_deriv (by simp only [Pi.mul_apply]; ring)
 exact (d1.sqrt (P1_pos h1 h2).ne').add (d2.sqrt (P2_pos h1 h2).ne')
lemma wd_tangent (h3 : t≠0) : evc aF t*wd t=evc bF t := by
 have a := s1_sq h1 h2
 have b := s2_sq h1 h2
 have p1 := s1_pos h1 h2
 have p2 := s2_pos h1 h2
 unfold evc
 rw [ev_aF _ _ (wc_pos h1 h2).ne',ev_bF _ _ h3]
 have e : wd t=((2-6*t)*s2 t+(2-46*t-180*t^2)*s1 t)/(2*s1 t*s2 t) := by
   unfold wd; field_simp [p1.ne',p2.ne'] <;> ring
 rw [e,mul_div_assoc',div_eq_iff (by positivity)]
 unfold wc
 unfold P1 at a
 unfold P2 at b
 set u := s1 t
 set v := s2 t
 linear_combination (-8*(90*u^2*t^2+23*u^2*t-u^2+180*u*v*t^2+46*u*v*t-2*u*v+90*v^2*t^2+26*v^2*t
   -2*v^2+5400*t^5+3450*t^4+289*t^3-159*t^2-21*t+1))*a+
   (-8*(6*u*v*t-2*u*v+3*v^2*t-v^2-270*t^4+111*t^3+139*t^2+21*t-1))*b
lemma hasDerivAt_evc (h3 : t≠0) (f : Form) : HasDerivAt (evc f) (evc (dF f) t/evc aF t) t := by
 have h := hasDerivAt_ev2 wc h3 (wc_pos h1 h2).ne' (hasDerivAt_wc h1 h2) f
 refine h.congr_deriv ?_
 have ha := (aF_pos h1 h2).ne'
 have ht := wd_tangent h1 h2 h3
 unfold evc at ha ht ⊢
 rw [ev_dF,eq_div_iff ha,← ht]
 ring
end pos
end
end A329073.H3
namespace A329073.H3
open A329105
open PackedLaurent (Form)
def qm (d : ℚ) (p q : ℚ × ℚ) : ℚ × ℚ := (p.1*q.1+d*p.2*q.2,p.1*q.2+p.2*q.1)
def qpow (d : ℚ) (p : ℚ × ℚ) : ℕ → ℚ × ℚ
 | 0 => (1,0)
 | n+1 => qm d p (qpow d p n)
def evQ (d x : ℚ) (w wi : ℚ × ℚ) : Form → ℚ × ℚ
 | .atom e c =>
   let yy := if 0 ≤ e.2.1 then qpow d w e.2.1.toNat else qpow d wi (-e.2.1).toNat
   ((c:ℚ)*x^e.1*yy.1,(c:ℚ)*x^e.1*yy.2)
 | .add f g => ((evQ d x w wi f).1+(evQ d x w wi g).1,(evQ d x w wi f).2+(evQ d x w wi g).2)
 | .mul f g => qm d (evQ d x w wi f) (evQ d x w wi g)
noncomputable def ιq (r : ℝ) (p : ℚ × ℚ) : ℝ := (p.1:ℝ)+(p.2:ℝ)*r
lemma ιq_qm {r : ℝ} {d : ℚ} (hr : r^2=d) (p q : ℚ × ℚ) : ιq r (qm d p q)=ιq r p*ιq r q := by
 unfold ιq qm
 push_cast
 linear_combination (-((p.2:ℝ)*(q.2:ℝ)))*hr
lemma ιq_qpow {r : ℝ} {d : ℚ} (hr : r^2=d) (p : ℚ × ℚ) (n : ℕ) : ιq r (qpow d p n)=ιq r p^n := by
 induction n with
 | zero => simp [qpow,ιq]
 | succ n ih => rw [qpow,ιq_qm hr,ih,pow_succ']
lemma evQ_sound {r : ℝ} {d : ℚ} (hr : r^2=d) (x : ℚ) (w wi : ℚ × ℚ) (hw : ιq r w≠0)
   (hwi : ιq r wi=(ιq r w)⁻¹) (f : Form) : ev2 (x:ℝ) (ιq r w) f=ιq r (evQ d x w wi f) := by
 induction f with
 | atom e c =>
   rcases e with ⟨i,j,k,l⟩
   have hy : ιq r (if 0 ≤ j then qpow d w j.toNat else qpow d wi (-j).toNat)=ιq r w^j := by
     split_ifs with hj
     · rw [ιq_qpow hr,← zpow_natCast,Int.toNat_of_nonneg hj]
     · rw [ιq_qpow hr,hwi,inv_pow,← zpow_natCast,Int.toNat_of_nonneg (by omega),← zpow_neg,neg_neg]
   simp only [ev2,evQ]
   rw [← hy]
   unfold ιq
   push_cast
   ring
 | add f g hf hg =>
   simp only [ev2,evQ,hf,hg]
   unfold ιq
   push_cast
   ring
 | mul f g hf hg =>
   simp only [ev2,evQ,hf,hg]
   rw [ιq_qm hr]
end A329073.H3
namespace A329073.H3
open A329105
open PackedLaurent (Form)
open PackedLaurent.Form (denotation add mul sub scale pow constant logDiff sum)
noncomputable section
lemma ev2_const (x y : ℝ) (n : ℤ) : ev2 x y (constant n)=n := by simp [constant,ev2]
lemma ev2_scale (x y : ℝ) (n : ℤ) (f : Form) : ev2 x y (scale n f)=n*ev2 x y f := by
 simp [scale,ev2_const,ev2]
lemma ev2_sub (x y : ℝ) (f g : Form) : ev2 x y (sub f g)=ev2 x y f-ev2 x y g := by
 simp [sub,ev2_scale,ev2]; ring
lemma ev2_pow (x y : ℝ) (f : Form) (n : ℕ) : ev2 x y (pow f n)=ev2 x y f^n := by
 induction n with
 | zero => simp [pow,ev2_const]
 | succ n ih => simp only [pow,ev2,ih]; ring
def Jw : Set ℝ := Set.Ioo (-21/100) 0
lemma Jw_dom {t : ℝ} (ht : t ∈ Jw) : -1/4 < t ∧ t < 1/5 ∧ t≠0 :=
 ⟨by linarith [ht.1],by linarith [ht.2],ht.2.ne⟩
def Ad (t : ℝ) : ℝ := evc aF t
def y5 (t : ℝ) : ℝ := evc YF t/4
def y1 (t : ℝ) : ℝ := evc Y1F t/(4*Ad t)
def y2 (t : ℝ) : ℝ := evc Y2F t/(4*Ad t^3)
def y3 (t : ℝ) : ℝ := evc Y3F t/(4*Ad t^5)
def y4 (t : ℝ) : ℝ := evc Y4F t/(4*Ad t^7)
lemma ev_Y2 (t : ℝ) : evc Y2F t=Ad t*evc (dF Y1F) t-evc Y1F t*evc daF t := by
 unfold evc Ad; rw [Y2F,ev2_sub]; rfl
lemma ev_Y3 (t : ℝ) : evc Y3F t=Ad t*evc (dF Y2F) t-3*(evc Y2F t*evc daF t) := by
 unfold evc Ad; rw [Y3F,ev2_sub,ev2_scale]; push_cast; rfl
lemma ev_Y4 (t : ℝ) : evc Y4F t=Ad t*evc (dF Y3F) t-5*(evc Y3F t*evc daF t) := by
 unfold evc Ad; rw [Y4F,ev2_sub,ev2_scale]; push_cast; rfl
lemma jet_y : Jet4 Jw y5 y1 y2 y3 y4 := by
 refine ⟨fun t ht => ?_,fun t ht => ?_⟩
 all_goals obtain ⟨h1,h2,h3⟩ := Jw_dom ht
 all_goals have hA := (aF_pos h1 h2).ne'
 all_goals have D := hasDerivAt_evc h1 h2 h3
 · refine ⟨?_,?_,?_⟩
   · refine ((D YF).div_const 4).congr_deriv ?_
     unfold y1 Ad; rw [Y1F]; field_simp [hA] <;> ring
   · refine ((D Y1F).div ((D aF).const_mul 4) (mul_ne_zero (by norm_num) hA)).congr_deriv ?_
     unfold y2 Ad; rw [ev_Y2,daF]; unfold Ad; (try simp only [Pi.pow_apply]); field_simp [hA] <;> ring
   · refine ((D Y2F).div (((D aF).pow 3).const_mul 4) (mul_ne_zero (by norm_num) (pow_ne_zero _ hA))).congr_deriv ?_
     unfold y3 Ad; rw [ev_Y3,daF]; unfold Ad; (try simp only [Pi.pow_apply]); field_simp [hA] <;> ring
 · refine ((D Y3F).div (((D aF).pow 5).const_mul 4) (mul_ne_zero (by norm_num) (pow_ne_zero _ hA))).congr_deriv ?_
   unfold y4 Ad; rw [ev_Y4,daF]; unfold Ad; (try simp only [Pi.pow_apply]); field_simp [hA] <;> ring
def nH (t : ℝ) : ℝ := 2700*t^8-2340*t^7+2613*t^6+1386*t^5+311*t^4+112*t^3+15*t^2+2*t+1
def dH (t : ℝ) : ℝ := t^2*((1-t)*(1+4*t)*(1-5*t))^2*(3*t+1)^2
def IH (t : ℝ) : ℝ := nH t/(4*dH t)
def Iy (y : ℝ) : ℝ := (y^2-304*y+61440)/(4*y^2*(y-256)^2)
lemma ev_numH (x y : ℝ) : ev2 x y numHF=nH x := by
 rw [numHF,ev2_formOf]; simp; unfold nH; ring
lemma ev_denH (x y : ℝ) : ev2 x y denHF=dH x := by
 rw [denHF,ev2_formOf]; simp; unfold dH; ring
lemma dH_pos {t : ℝ} (ht : t ∈ Jw) : 0 < dH t := by
 obtain ⟨h1,h2,h3⟩ := Jw_dom ht
 unfold dH
 have a : 0 < (1-t)*(1+4*t)*(1-5*t) := by
   apply mul_pos; apply mul_pos; all_goals linarith
 have b : (3*t+1)≠0 := by linarith
 positivity
lemma schwarz_y {t : ℝ} (ht : t ∈ Jw) (hY1 : evc Y1F t≠0) (hY : evc YF t≠0)
   (hY' : evc YF t-1024≠0) : IH t=y1 t^2*Iy (y5 t)+hS (y1 t) (y2 t) (y3 t) := by
 obtain ⟨h1,h2,h3⟩ := Jw_dom ht
 have E := ev2_zero_of_exact schwarz_exact h3 (wc_pos h1 h2).ne' (ev_phi_wc h1 h2)
 simp only [schwarzF,YYF,QF,ev2_sub,ev2_scale,ev2_pow,ev2,ev2_const,ev_numH,ev_denH] at E
 have hA := (aF_pos h1 h2).ne'
 have hd := (dH_pos ht).ne'
 unfold evc at hY1 hY hY' hA
 unfold IH y1 y2 y3 y5 Ad evc
 set A := ev2 t (wc t) aF
 set Y := ev2 t (wc t) YF
 set Y1 := ev2 t (wc t) Y1F
 set Y2 := ev2 t (wc t) Y2F
 set Y3 := ev2 t (wc t) Y3F
 have hYY : Y^2*(Y-1024)^2≠0 := mul_ne_zero (pow_ne_zero _ hY) (pow_ne_zero _ hY')
 have hn : nH t=dH t*((Y^2-1216*Y+983040)*Y1^4*A^2+(2*Y1*Y3-3*Y2^2)*(Y^2*(Y-1024)^2))/
     (A^4*Y1^2*(Y^2*(Y-1024)^2)) := by
   rw [eq_div_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hA) (pow_ne_zero _ hY1)) hYY)]
   push_cast at E
   linear_combination E
 rw [hn]
 unfold Iy hS
 rw [show Y/4-256=(Y-1024)/4 by ring]
 field_simp [hA,hY1,hY,hY',hd] <;> ring
def x5 (t : ℝ) : ℝ := (y5 t)⁻¹
def x1 (t : ℝ) : ℝ := -y1 t/y5 t^2
def x2 (t : ℝ) : ℝ := (2*y1 t^2-y5 t*y2 t)/y5 t^3
def x3 (t : ℝ) : ℝ := (-(y5 t^2*y3 t)+6*(y5 t*y1 t*y2 t)-6*y1 t^3)/y5 t^4
def x4 (t : ℝ) : ℝ := (-(y5 t^3*y4 t)+8*(y5 t^2*y1 t*y3 t)+6*(y5 t^2*y2 t^2)-
 36*(y5 t*y1 t^2*y2 t)+24*y1 t^4)/y5 t^5
lemma schwarz_x {t : ℝ} (hy : y5 t≠0) (hy1 : y1 t≠0) (hy2 : y5 t-256≠0)
   (h : IH t=y1 t^2*Iy (y5 t)+hS (y1 t) (y2 t) (y3 t)) :
   IH t=x1 t^2*IT (x5 t)+hS (x1 t) (x2 t) (x3 t) := by
 rw [h]
 unfold x1 x2 x3 x5 IT Iy hS
 have e : 1-256*(y5 t)⁻¹=(y5 t-256)/y5 t := by field_simp [hy]
 rw [e]
 field_simp [hy,hy1,hy2] <;> ring
def Apol (t : ℝ) : ℝ := -414099*t^13-8209539*t^12+12165606*t^11+35621262*t^10-21612915*t^9-
 49315419*t^8-2741716*t^7+21529436*t^6+11278415*t^5+2188463*t^4+161438*t^3+4422*t^2+7*t-1
def Bpol (t : ℝ) : ℝ := 943299*t^12-1930284*t^11-12332412*t^10+7514640*t^9+26967195*t^8+
 2911968*t^7-15769864*t^6-9543496*t^5-2040223*t^4-157044*t^3-4412*t^2-8*t+1
def Q4 (u : ℝ) : ℝ := 2*u^4-6*u^3+3*u^2+6*u-3
def S6 (u : ℝ) : ℝ := 5*u^6-20*u^5+30*u^4-35*u^2+20*u-4
lemma uid (u : ℝ) : (Apol ((u^2-1)/(u^2+3))+Bpol ((u^2-1)/(u^2+3))*(4*u/(u^2+3)))=
   16384*(u-1)^8*Q4 u^3*S6 u/(u^2+3)^13 := by
 have : u^2+3≠0 := by positivity
 unfold Apol Bpol Q4 S6
 field_simp [this] <;> ring
lemma Q4_pos {u : ℝ} (h0 : 11/20 < u) (h1 : u < 1) : 0 < Q4 u := by
 unfold Q4
 obtain ⟨v,rfl⟩ : ∃ v, u=11/20+v := ⟨u-11/20,by ring⟩
 have a : 0 < v := by linarith
 have b : 0 < 9/20-v := by linarith
 nlinarith [mul_pos a b,mul_pos (mul_pos a a) b,mul_pos (mul_pos a a) (mul_pos a b),pow_pos a 4,
   pow_pos a 3,pow_pos a 2]
lemma S6_neg {u : ℝ} (h0 : 11/20 < u) (h1 : u < 1) : S6 u < 0 := by
 unfold S6
 obtain ⟨v,rfl⟩ : ∃ v, u=11/20+v := ⟨u-11/20,by ring⟩
 have a : 0 < v := by linarith
 have b : 0 < 9/20-v := by linarith
 nlinarith [mul_pos a b,mul_pos (mul_pos a a) b,mul_pos (mul_pos a a) (mul_pos a b),pow_pos a 4,
   pow_pos a 3,pow_pos a 2,pow_pos a 5,pow_pos a 6,mul_pos (pow_pos a 4) b,mul_pos (pow_pos a 5) b,
   mul_pos (pow_pos a 3) b]
lemma core_ne {t : ℝ} (h : -21/100 < t) (h' : t < 0) : Apol t+Bpol t*s1 t≠0 := by
 have h1 : -1/4 < t := by linarith
 have h2 : t < 1/5 := by linarith
 have hs := s1_sq h1 h2
 have hs0 := s1_pos h1 h2
 unfold P1 at hs
 set s := s1 t
 clear_value s
 have ht1 : 0 < 1-t := by linarith
 set u := s/(1-t) with hu
 have hu0 : 0 < u := div_pos hs0 ht1
 have ht1' : 1-t≠0 := ht1.ne'
 have hu2 : u^2=(1+3*t)/(1-t) := by
   rw [hu,div_pow,hs,div_eq_div_iff (pow_ne_zero 2 ht1') ht1']; ring
 have ht' : t=(u^2-1)/(u^2+3) := by
   rw [eq_div_iff (by positivity),hu2]; field_simp [ht1'] <;> ring
 have hsu : s=4*u/(u^2+3) := by
   rw [eq_div_iff (by positivity),hu2,hu]; field_simp [ht1'] <;> ring
 have hlt : u < 1 := by
   have : u^2 < 1 := by rw [hu2,div_lt_one ht1]; linarith
   nlinarith
 have hgt : 11/20 < u := by
   have : (11/20)^2 < u^2 := by rw [hu2,lt_div_iff₀ ht1]; linarith
   nlinarith
 clear_value u
 rw [hsu,ht',uid]
 have q := Q4_pos hgt hlt
 have r := S6_neg hgt hlt
 have : u-1≠0 := by linarith
 apply div_ne_zero _ (by positivity)
 apply mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ this)) (pow_ne_zero _ q.ne'))
 exact r.ne
lemma ev_core (x w : ℝ) : ev2 x w muCoreF=2*w*Apol x+Bpol x*(w^2+(20*x^2+60*x^3)) := by
 simp only [muCoreF,ev2,ev2_scale,muAF,muBF,DeltaF,wF,ev2_formOf]
 simp
 unfold Apol Bpol
 ring
lemma ev_fac (x w : ℝ) : ev2 x w muFacF=
   x^14*(-1+x)*(1+x)^3*(1+3*x)*(1+4*x)*(-1+5*x)*(5*x^3-15*x^2-5*x-1) := by
 simp only [muFacF,ev2,ev2_pow,linF,zF,ev2_formOf]
 simp
 ring
lemma Y1_ne {t : ℝ} (ht : t ∈ Jw) : evc Y1F t≠0 := by
 obtain ⟨h1,h2,h3⟩ := Jw_dom ht
 have E := ev2_zero_of_exact mu_exact h3 (wc_pos h1 h2).ne' (ev_phi_wc h1 h2)
 simp only [muF,ev2_sub,ev2_scale,ev2_pow,ev2,ev_core,ev_fac] at E
 intro h0
 unfold evc at h0
 rw [h0] at E
 have hA := (aF_pos h1 h2).ne'
 unfold evc at hA
 have hw := (wc_pos h1 h2)
 have hs1 := s1_pos h1 h2
 have hsq : wc t^2+(20*t^2+60*t^3)=2*s1 t*wc t := by
   have a := s1_sq h1 h2; have b := s2_sq h1 h2
   unfold wc; unfold P1 at a; unfold P2 at b
   linear_combination b-a
 rw [hsq] at E
 have hc := core_ne ht.1 ht.2
 have hcub : 5*t^3-15*t^2-5*t-1 < 0 := by nlinarith [sq_nonneg (t+1/6),sq_nonneg t]
 have hD : (20*t^2+60*t^3)≠0 := by
   have ht2 : 0 < t^2 := lt_of_le_of_ne (sq_nonneg t) (Ne.symm (pow_ne_zero 2 h3))
   have h13 : 0 < 1+3*t := by linarith [ht.1]
   have : 0 < 20*t^2+60*t^3 := by nlinarith [mul_pos ht2 h13]
   exact this.ne'
 have key : (20*t^2+60*t^3)^3*(ev2 t (wc t) aF^2*(t^14*(-1+t)*(1+t)^3*(1+3*t)*(1+4*t)*(-1+5*t)*
     (5*t^3-15*t^2-5*t-1)*(2*wc t*(Apol t+Bpol t*s1 t))))=0 := by
   have e : ev2 t (wc t) DeltaF=20*t^2+60*t^3 := by
     (rw [DeltaF,ev2_formOf]; simp) <;> ring
   rw [e] at E
   push_cast at E
   linear_combination -E/60
 have n1 : (-1+t)≠0 := by intro h; linarith
 have n2 : (1+t)≠0 := by intro h; linarith
 have n3 : (1+3*t)≠0 := by intro h; linarith
 have n4 : (1+4*t)≠0 := by intro h; linarith
 have n5 : (-1+5*t)≠0 := by intro h; linarith
 revert key
 apply mul_ne_zero (pow_ne_zero _ hD)
 apply mul_ne_zero (pow_ne_zero _ hA)
 apply mul_ne_zero _ (mul_ne_zero (mul_ne_zero two_ne_zero hw.ne') hc)
 exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
   (pow_ne_zero _ h3) n1) (pow_ne_zero _ n2)) n3) n4) n5) hcub.ne
lemma wc_z0 : wc (-1/5)=ιq (Real.sqrt 3) (2/5,2/5) := by
 unfold wc s1 s2 P1 P2 ιq
 have e1 : (1-(-1/5:ℝ))*(1+3*(-1/5))=(2/5*Real.sqrt 3)^2 := by
   rw [mul_pow,Real.sq_sqrt (by norm_num)]; norm_num
 have e2 : (1+3*(-1/5:ℝ))*(1+4*(-1/5))*(1-5*(-1/5))=(2/5)^2 := by norm_num
 rw [e1,e2,Real.sqrt_sq (by positivity),Real.sqrt_sq (by norm_num)]
 (try simp only [Function.comp_apply,Pi.pow_apply,Pi.neg_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.inv_apply,Nat.cast_ofNat]) <;> push_cast <;> ring
lemma ιq3_inv : ιq (Real.sqrt 3) (-5/4,5/4)=(ιq (Real.sqrt 3) (2/5,2/5))⁻¹ := by
 have h : Real.sqrt 3^2=3 := Real.sq_sqrt (by norm_num)
 symm
 apply inv_eq_of_mul_eq_one_right
 unfold ιq
 push_cast
 linear_combination (1/2)*h
lemma ιq3_ne : ιq (Real.sqrt 3) (2/5,2/5)≠0 := by
 unfold ιq; push_cast; positivity
lemma evc_z0 (f : Form) : evc f (-1/5)=ιq (Real.sqrt 3) (evQ 3 (-1/5) (2/5,2/5) (-5/4,5/4) f) := by
 unfold evc
 rw [wc_z0]
 have hr : Real.sqrt 3^2=((3:ℚ):ℝ) := by rw [Real.sq_sqrt (by norm_num)]; norm_num
 have h := evQ_sound hr (-1/5) _ _ ιq3_ne ιq3_inv f
 rw [show ((-1/5:ℚ):ℝ)=-1/5 by push_cast; ring] at h
 exact h
set_option maxRecDepth 100000 in
lemma evQ_Y : evQ 3 (-1/5) (2/5,2/5) (-5/4,5/4) YF=(-4096,0) := by decide +kernel
set_option maxRecDepth 100000 in
lemma evQ_Y1 : evQ 3 (-1/5) (2/5,2/5) (-5/4,5/4) Y1F=(-786432/5,-786432/5) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma evQ_Y2 : evQ 3 (-1/5) (2/5,2/5) (-5/4,5/4) Y2F=(-752156147712/15625,-82141249536/3125) := by
 decide +kernel
set_option maxRecDepth 100000 in
lemma evQ_a : evQ 3 (-1/5) (2/5,2/5) (-5/4,5/4) aF=(192/125,64/125) := by decide +kernel
lemma y5_z0 : y5 (-1/5)=-1024 := by
 unfold y5; rw [evc_z0,evQ_Y]; unfold ιq; norm_num
lemma Ad_z0 : Ad (-1/5)=192/125+64/125*Real.sqrt 3 := by
 unfold Ad; rw [evc_z0,evQ_a]; unfold ιq; (try simp only [Function.comp_apply,Pi.pow_apply,Pi.neg_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.inv_apply,Nat.cast_ofNat]) <;> push_cast <;> ring
lemma y1_z0 : y1 (-1/5)=-25600*Real.sqrt 3 := by
 have h : Real.sqrt 3^2=3 := Real.sq_sqrt (by norm_num)
 have hp : 0 < Real.sqrt 3 := by positivity
 unfold y1; rw [Ad_z0,evc_z0,evQ_Y1]; unfold ιq; push_cast
 rw [div_eq_iff (by positivity)]
 linear_combination (262144/5)*h
lemma y2_z0 : y2 (-1/5)=-2016000+640000*Real.sqrt 3/3 := by
 have h : Real.sqrt 3^2=3 := Real.sq_sqrt (by norm_num)
 have hp : 0 < Real.sqrt 3 := by positivity
 unfold y2; rw [Ad_z0,evc_z0,evQ_Y2]; unfold ιq; push_cast
 rw [div_eq_iff (by positivity)]
 linear_combination (-1073741824/9375*Real.sqrt 3^2+805306368/15625*Real.sqrt 3+98515812352/15625)*h
end
end A329073.H3
namespace A329073.H3
open A329105
open PackedLaurent (Form)
open PackedLaurent.Form (denotation add mul sub scale pow constant logDiff sum)
noncomputable section
def J : Set ℝ := Set.Ioo (-33/163) 0
lemma J_sub {t : ℝ} (ht : t ∈ J) : t ∈ Jw := ⟨by linarith [ht.1],ht.2⟩
lemma y1_ne {t : ℝ} (ht : t ∈ Jw) : y1 t≠0 := by
 obtain ⟨h1,h2,_⟩ := Jw_dom ht
 unfold y1 Ad
 exact div_ne_zero (Y1_ne ht) (by have := aF_pos h1 h2; positivity)
lemma z0_mem : (-1/5:ℝ) ∈ Jw := ⟨by norm_num,by norm_num⟩
lemma y1_neg {t : ℝ} (ht : t ∈ Jw) : y1 t < 0 := by
 by_contra hc
 push_neg at hc
 have hcont : ContinuousOn y1 (Set.uIcc (-1/5) t) := by
   intro s hs
   have hsJ : s ∈ Jw := (Set.OrdConnected.uIcc_subset (Set.ordConnected_Ioo) z0_mem ht) hs
   exact ((jet_y.1 s hsJ).2.1).continuousAt.continuousWithinAt
 have h0 : (0:ℝ) ∈ Set.uIcc (y1 (-1/5)) (y1 t) := by
   rw [y1_z0]
   rw [Set.mem_uIcc]
   left
   exact ⟨by have : 0 < Real.sqrt 3 := by positivity
             linarith,hc⟩
 obtain ⟨c,hc1,hc2⟩ := intermediate_value_uIcc hcont h0
 exact y1_ne ((Set.OrdConnected.uIcc_subset (Set.ordConnected_Ioo) z0_mem ht) hc1) hc2
lemma y5_anti : StrictAntiOn y5 Jw := by
 apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
 · intro s hs
   exact ((jet_y.1 s hs).1).continuousAt.continuousWithinAt
 · intro s hs
   rw [interior_Ioo] at hs
   rw [((jet_y.1 s hs).1).deriv]
   exact y1_neg hs
lemma wc_t1 : wc (-33/163)=ιq (Real.sqrt 414346) (112/163,16/26569) := by
 unfold wc s1 s2 P1 P2 ιq
 have e1 : (1-(-33/163:ℝ))*(1+3*(-33/163))=(112/163)^2 := by norm_num
 have e2 : (1+3*(-33/163:ℝ))*(1+4*(-33/163))*(1-5*(-33/163))=(16/26569*Real.sqrt 414346)^2 := by
   rw [mul_pow,Real.sq_sqrt (by norm_num)]; norm_num
 rw [e1,e2,Real.sqrt_sq (by norm_num),Real.sqrt_sq (by positivity)]
 (try simp only [Function.comp_apply,Pi.pow_apply,Pi.neg_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.inv_apply,Nat.cast_ofNat]) <;> push_cast <;> ring
lemma ιq1_ne : ιq (Real.sqrt 414346) (112/163,16/26569)≠0 := by
 unfold ιq; push_cast; positivity
lemma ιq1_inv : ιq (Real.sqrt 414346) (185983/87120,-163/87120)=
   (ιq (Real.sqrt 414346) (112/163,16/26569))⁻¹ := by
 have h : Real.sqrt 414346^2=414346 := Real.sq_sqrt (by norm_num)
 symm
 apply inv_eq_of_mul_eq_one_right
 unfold ιq
 push_cast
 linear_combination (-163/87120*(16/26569))*h
set_option maxRecDepth 100000 in
lemma evQ_Yt1 : evQ 414346 (-33/163) (112/163,16/26569) (185983/87120,-163/87120) YF=
   (-1885770426454103948288/1015071305168003193,-2873498357210120192/1015071305168003193) := by
 decide +kernel
lemma evc_t1 (f : PackedLaurent.Form) : evc f (-33/163)=
   ιq (Real.sqrt 414346) (evQ 414346 (-33/163) (112/163,16/26569) (185983/87120,-163/87120) f) := by
 unfold evc
 rw [wc_t1]
 have hr : Real.sqrt 414346^2=((414346:ℚ):ℝ) := by rw [Real.sq_sqrt (by norm_num)]; norm_num
 have h := evQ_sound hr (-33/163) _ _ ιq1_ne ιq1_inv f
 rw [show ((-33/163:ℚ):ℝ)=-33/163 by push_cast; ring] at h
 exact h
lemma y5_t1 : y5 (-33/163) < -256 := by
 unfold y5
 rw [evc_t1,evQ_Yt1]
 unfold ιq
 have : 0 ≤ Real.sqrt 414346 := Real.sqrt_nonneg _
 push_cast
 nlinarith
lemma t1_mem : (-33/163:ℝ) ∈ Jw := ⟨by norm_num,by norm_num⟩
lemma y5_lt {t : ℝ} (ht : t ∈ J) : y5 t < -256 :=
 lt_trans (y5_anti t1_mem (J_sub ht) ht.1) y5_t1
lemma x5_mem {t : ℝ} (ht : t ∈ J) : x5 t ∈ V := by
 have h := y5_lt ht
 unfold x5 V
 constructor
 · rw [inv_eq_one_div,lt_div_iff_of_neg (by linarith)]; linarith
 · exact inv_lt_zero.mpr (by linarith)
lemma hasDerivAt_poly (p : Polynomial ℝ) (f f' : ℝ → ℝ) (hf : ∀ t, f t=p.eval t)
   (hf' : ∀ t, f' t=p.derivative.eval t) (t : ℝ) : HasDerivAt f (f' t) t := by
 rw [show f=fun t => p.eval t from funext hf,hf']
 exact p.hasDerivAt t
open Polynomial in
lemma hasDerivAt_nH (t : ℝ) : HasDerivAt nH (21600*t^7-16380*t^6+15678*t^5+6930*t^4+1244*t^3+
   336*t^2+30*t+2) t := by
 apply hasDerivAt_poly (C 2700*X^8-C 2340*X^7+C 2613*X^6+C 1386*X^5+C 311*X^4+C 112*X^3+C 15*X^2+
   C 2*X+1) nH (fun t => 21600*t^7-16380*t^6+15678*t^5+6930*t^4+1244*t^3+336*t^2+30*t+2)
 · intro s; simp [nH]
 · intro s; first | (simp; ring1) | simp
open Polynomial in
lemma hasDerivAt_dH (t : ℝ) : HasDerivAt dH (36000*t^9-39960*t^8-13048*t^7+13790*t^6+4026*t^5-
   620*t^4-196*t^3+6*t^2+2*t) t := by
 apply hasDerivAt_poly (C 3600*X^10-C 4440*X^9-C 1631*X^8+C 1970*X^7+C 671*X^6-C 124*X^5-C 49*X^4+
   C 2*X^3+X^2) dH
   (fun t => 36000*t^9-39960*t^8-13048*t^7+13790*t^6+4026*t^5-620*t^4-196*t^3+6*t^2+2*t)
 · intro s; simp; unfold dH; ring
 · intro s; first | (simp; ring1) | simp
def IH1 (t : ℝ) : ℝ := ((21600*t^7-16380*t^6+15678*t^5+6930*t^4+1244*t^3+336*t^2+30*t+2)*(4*dH t)-
 nH t*(4*(36000*t^9-39960*t^8-13048*t^7+13790*t^6+4026*t^5-620*t^4-196*t^3+6*t^2+2*t)))/(4*dH t)^2
lemma hasDerivAt_IH {t : ℝ} (ht : t ∈ Jw) : HasDerivAt IH (IH1 t) t :=
 (hasDerivAt_nH t).div ((hasDerivAt_dH t).const_mul 4) (by have := dH_pos ht; positivity)
def Pden (t : ℝ) : ℝ := t*(t-1)*(4*t+1)*(5*t-1)
def Pg (t : ℝ) : ℝ := (50*t^3-38*t^2-3*t+1)/Pden t
def Pgd (t : ℝ) : ℝ := (-1000*t^6+1520*t^5-642*t^4-94*t^3+13*t^2+4*t-1)/Pden t^2
def Pgdd (t : ℝ) : ℝ := (40000*t^9-91200*t^8+84240*t^7-22036*t^6-2358*t^5-1044*t^4+498*t^3-90*t^2-
 12*t+2)/Pden t^3
lemma lin_ne {t : ℝ} (ht : t ∈ Jw) : t≠0 ∧ t-1≠0 ∧ 4*t+1≠0 ∧ 5*t-1≠0 ∧ 1-t≠0 ∧ 1+4*t≠0 ∧
   1-5*t≠0 ∧ 3*t+1≠0 ∧ 1+3*t≠0 := by
 obtain ⟨h1,h2,h3⟩ := Jw_dom ht
 refine ⟨h3,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> intro h <;> linarith
lemma den_ne {t : ℝ} (ht : t ∈ Jw) : Pden t≠0 := by
 obtain ⟨a,b,c,d,-⟩ := lin_ne ht
 unfold Pden
 exact mul_ne_zero (mul_ne_zero (mul_ne_zero a b) c) d
open Polynomial in
lemma hasDerivAt_Pden (t : ℝ) : HasDerivAt Pden (80*t^3-57*t^2-4*t+1) t := by
 apply hasDerivAt_poly (C 20*X^4-C 19*X^3-C 2*X^2+X) Pden (fun t => 80*t^3-57*t^2-4*t+1)
 · intro s; simp; unfold Pden; ring
 · intro s; first | (simp; ring1) | simp
open Polynomial in
lemma hasDerivAt_Pg {t : ℝ} (ht : t ∈ Jw) : HasDerivAt Pg (Pgd t) t := by
 have hn := hasDerivAt_poly (C 50*X^3-C 38*X^2-C 3*X+1) (fun t => 50*t^3-38*t^2-3*t+1)
   (fun t => 150*t^2-76*t-3) (fun s => by simp) (fun s => by first | (simp; ring1) | simp) t
 refine (hn.div (hasDerivAt_Pden t) (den_ne ht)).congr_deriv ?_
 have hD := den_ne ht
 unfold Pgd; field_simp [hD]; unfold Pden; ring
open Polynomial in
lemma hasDerivAt_Pgd {t : ℝ} (ht : t ∈ Jw) : HasDerivAt Pgd (Pgdd t) t := by
 have hn := hasDerivAt_poly (-C 1000*X^6+C 1520*X^5-C 642*X^4-C 94*X^3+C 13*X^2+C 4*X-1)
   (fun t => -1000*t^6+1520*t^5-642*t^4-94*t^3+13*t^2+4*t-1)
   (fun t => -6000*t^5+7600*t^4-2568*t^3-282*t^2+26*t+4) (fun s => by simp)
   (fun s => by first | (simp; ring1) | simp) t
 refine (hn.div ((hasDerivAt_Pden t).pow 2) (pow_ne_zero 2 (den_ne ht))).congr_deriv ?_
 have hD := den_ne ht
 simp only [Pi.pow_apply,Nat.cast_ofNat]
 unfold Pgdd; field_simp [hD]; unfold Pden; ring
def hg (t : ℝ) : ℝ := (t*s3 t)⁻¹
def hg1 (t : ℝ) : ℝ := -Pg t*hg t
def hg2 (t : ℝ) : ℝ := (Pg t^2-Pgd t)*hg t
def hg3 (t : ℝ) : ℝ := (-Pg t^3+3*(Pg t*Pgd t)-Pgdd t)*hg t
lemma jet_hg : Jet3 Jw hg hg1 hg2 hg3 := by
 intro t ht
 obtain ⟨h1,h2,h3⟩ := Jw_dom ht
 obtain ⟨a,b,c,d,e1,e2,e3,-⟩ := lin_ne ht
 have hs := s3_pos h1 h2
 have hP := hasDerivAt_Pg ht
 have hPd := hasDerivAt_Pgd ht
 have hd3 : HasDerivAt P3 ((-1)*(1+4*t)*(1-5*t)+(1-t)*4*(1-5*t)+(1-t)*(1+4*t)*(-5)) t := by
   have := (((hasDerivAt_id' t).const_sub 1).mul (((hasDerivAt_id' t).const_mul 4).const_add 1)).mul
     (((hasDerivAt_id' t).const_mul 5).const_sub 1)
   exact this.congr_deriv (by simp only [Pi.mul_apply]; ring)
 have hs3 : HasDerivAt s3 (((-1)*(1+4*t)*(1-5*t)+(1-t)*4*(1-5*t)+(1-t)*(1+4*t)*(-5))/(2*s3 t)) t :=
   hd3.sqrt (P3_pos h1 h2).ne'
 have h0 : HasDerivAt hg (hg1 t) t := by
   refine (((hasDerivAt_id' t).mul hs3).inv (mul_ne_zero h3 hs.ne')).congr_deriv ?_
   have hsq := s3_sq h1 h2
   unfold P3 at hsq
   have e : ((-1)*(1+4*t)*(1-5*t)+(1-t)*4*(1-5*t)+(1-t)*(1+4*t)*(-5))/(2*s3 t)=
       ((-1)*(1+4*t)*(1-5*t)+(1-t)*4*(1-5*t)+(1-t)*(1+4*t)*(-5))*s3 t/(2*((1-t)*(1+4*t)*(1-5*t))) := by
     rw [← hsq]; field_simp [hs.ne']
   have hp := (P3_pos h1 h2).ne'
   have hD := den_ne ht
   simp only [Pi.mul_apply]
   rw [e]
   unfold hg1 hg Pg
   rw [show (1-t)*(1+4*t)*(1-5*t)=P3 t from rfl]
   field_simp [hp,hD,h3,hs.ne']
   unfold P3 Pden
   ring
 refine ⟨h0,?_,?_⟩
 · refine (hP.neg.mul h0).congr_deriv ?_
   simp only [Pi.neg_apply]
   unfold hg1 hg2; ring
 · refine (((hP.pow 2).sub hPd).mul h0).congr_deriv ?_
   simp only [Pi.pow_apply,Pi.sub_apply,Nat.cast_ofNat]
   unfold hg1 hg3; ring
def p3 (t : ℝ) : ℝ := (t-1)*(3*t+1)^3*(4*t+1)*(5*t-1)
def p2 (t : ℝ) : ℝ := 3*t*(3*t+1)^3*(30*t^2-19*t-1)
def p1 (t : ℝ) : ℝ := t*(3*t+1)*(1170*t^4+231*t^3-215*t^2-71*t-3)
def p0 (t : ℝ) : ℝ := t*(1620*t^5+999*t^4-36*t^3-102*t^2-24*t-1)
def opL (t G0 G1 G2 G3 : ℝ) : ℝ :=
 p3 t*(t^3*G3+3*t^2*G2+t*G1)+p2 t*(t^2*G2+t*G1)+p1 t*(t*G1)+p0 t*G0
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma gauge_identity {t ψ0 ψ1 ψ2 ψ3 g : ℝ} (ht : t ∈ Jw)
   (hN : ψ3+4*IH t*ψ1+2*IH1 t*ψ0=0) :
   opL t (5*ψ0*g) (5*ψ1*g+5*ψ0*(-Pg t*g)) (5*ψ2*g+2*(5*ψ1*(-Pg t*g))+5*ψ0*((Pg t^2-Pgd t)*g))
     (5*ψ3*g+3*(5*ψ2*(-Pg t*g))+3*(5*ψ1*((Pg t^2-Pgd t)*g))+
       5*ψ0*((-Pg t^3+3*(Pg t*Pgd t)-Pgdd t)*g))=0 := by
 have hD := den_ne ht
 have hH := (dH_pos ht).ne'
 have e : ψ3=-(4*IH t*ψ1+2*IH1 t*ψ0) := by linarith
 rw [e]
 unfold opL IH IH1 Pg Pgd Pgdd p3 p2 p1 p0 nH
 field_simp [hD,hH]
 unfold Pden dH
 ring
lemma Jet3.derivs {S : Set ℝ} {f f1 f2 f3 : ℝ → ℝ} (hS : IsOpen S) (h : Jet3 S f f1 f2 f3)
   {t : ℝ} (ht : t ∈ S) :
   deriv f t=f1 t ∧ deriv (deriv f) t=f2 t ∧ deriv (deriv (deriv f)) t=f3 t := by
 have e1 : deriv f =ᶠ[nhds t] f1 := by
   filter_upwards [hS.mem_nhds ht] with s hs
   exact (h s hs).1.deriv
 have e2 : deriv (deriv f) =ᶠ[nhds t] f2 := by
   filter_upwards [hS.mem_nhds ht] with s hs
   have e : deriv f =ᶠ[nhds s] f1 := by
     filter_upwards [hS.mem_nhds hs] with r hr
     exact (h r hr).1.deriv
   rw [e.deriv_eq]
   exact (h s hs).2.1.deriv
 refine ⟨(h t ht).1.deriv,?_,?_⟩
 · rw [e1.deriv_eq]; exact (h t ht).2.1.deriv
 · rw [e2.deriv_eq]; exact (h t ht).2.2.deriv
lemma jet_x : Jet4 J x5 x1 x2 x3 x4 := by
 have hy : Jet4 J y5 y1 y2 y3 y4 :=
   ⟨fun t ht => jet_y.1 t (J_sub ht),fun t ht => jet_y.2 t (J_sub ht)⟩
 exact hy.inv (fun t ht h => by have := y5_lt ht; linarith)
lemma sch_J {t : ℝ} (ht : t ∈ J) : IH t=x1 t^2*IT (x5 t)+hS (x1 t) (x2 t) (x3 t) := by
 have hy := y5_lt ht
 have hY1 := Y1_ne (J_sub ht)
 have hY : evc YF t≠0 := by unfold y5 at hy; intro h; rw [h] at hy; linarith
 have hY' : evc YF t-1024≠0 := by unfold y5 at hy; intro h; linarith
 exact schwarz_x (by linarith) (y1_ne (J_sub ht)) (by linarith) (schwarz_y (J_sub ht) hY1 hY hY')
def A5 (t : ℝ) : ℝ := 5*x5 t*Real.sqrt (1-256*x5 t)/(s3 t*t*deriv x5 t)
def G5 (t : ℝ) : ℝ := A5 t*TR (x5 t)
lemma x1_ne {t : ℝ} (ht : t ∈ J) : x1 t≠0 := by
 unfold x1
 have a := y1_ne (J_sub ht)
 have b := y5_lt ht
 exact div_ne_zero (neg_ne_zero.mpr a) (pow_ne_zero 2 (by intro h; linarith))
lemma G5_eq {t : ℝ} (ht : t ∈ J) : G5 t=5*(φT (x5 t)/x1 t)*hg t := by
 have dx : deriv x5 t=x1 t := (jet_x.1 t ht).1.deriv
 obtain ⟨h1,h2,h3⟩ := Jw_dom (J_sub ht)
 have hs := (s3_pos h1 h2).ne'
 have hx := x1_ne ht
 unfold G5 A5 φT hg rT
 rw [dx]
 field_simp [hs,hx,h3] <;> ring
lemma G5_ode : ∀ t ∈ J,
   opL t (G5 t) (deriv G5 t) (deriv (deriv G5) t) (deriv (deriv (deriv G5)) t)=0 := by
 obtain ⟨φ1,φ2,φ3,hφ,hode⟩ := phiT_normal
 have hI : ∀ y ∈ V, HasDerivAt IT (IT1 y) y :=
   fun y hy => hasDerivAt_IT y hy.2.ne (by linarith [hy.2])
 obtain ⟨ψ1,ψ2,ψ3,hψ,hN⟩ := pullback (I := IT) (I1 := IT1) (Jp := IH) (Jp1 := IH1) isOpen_Ioo jet_x
   (fun t ht => x5_mem ht) (fun t ht => x1_ne ht) hφ hode hI (fun t ht => hasDerivAt_IH (J_sub ht))
   (fun t ht => sch_J ht)
 have hg' : Jet3 J hg hg1 hg2 hg3 := fun t ht => jet_hg t (J_sub ht)
 have hG := ((hψ.const_mul 5).mul hg').congr isOpen_Ioo (g := G5) (fun t ht => (G5_eq ht).symm)
 intro t ht
 obtain ⟨d1,d2,d3⟩ := hG.derivs isOpen_Ioo ht
 rw [d1,d2,d3,G5_eq ht]
 exact gauge_identity (ψ0 := φT (x5 t)/x1 t) (ψ1 := ψ1 t) (ψ2 := ψ2 t) (ψ3 := ψ3 t) (g := hg t)
   (J_sub ht) (hN t ht)
end
end A329073.H3
namespace A329073.H3
noncomputable section
lemma z0_J : (-1/5:ℝ) ∈ J := ⟨by norm_num,by norm_num⟩
lemma s3_z0 : s3 (-1/5)=2/5*Real.sqrt 3 := by
 unfold s3 P3
 rw [show (1-(-1/5:ℝ))*(1+4*(-1/5))*(1-5*(-1/5))=(2/5*Real.sqrt 3)^2 by
   rw [mul_pow,Real.sq_sqrt (by norm_num)]; norm_num]
 exact Real.sqrt_sq (by positivity)
lemma x5_z0 : x5 (-1/5)=-1/1024 := by unfold x5; rw [y5_z0]; norm_num
lemma x1_z0 : x1 (-1/5)=25/1024*Real.sqrt 3 := by unfold x1; rw [y5_z0,y1_z0]; ring
lemma deriv_x5_z0 : deriv x5 (-1/5)=25*Real.sqrt 3/1024 := by
 rw [(jet_x.1 _ z0_J).1.deriv,x1_z0]; ring
lemma x2_z0 : x2 (-1/5)=-7125/4096-625/3072*Real.sqrt 3 := by
 have h : Real.sqrt 3^2=3 := Real.sq_sqrt (by norm_num)
 unfold x2; rw [y5_z0,y1_z0,y2_z0,div_eq_iff (by norm_num)]
 linear_combination 1310720000*h
lemma rT_z0 : rT (x5 (-1/5))=Real.sqrt 5/2 := by
 unfold rT; rw [x5_z0]
 rw [show (1-256*(-1/1024):ℝ)=(Real.sqrt 5/2)^2 by rw [div_pow,Real.sq_sqrt (by norm_num)]; norm_num]
 exact Real.sqrt_sq (by positivity)
lemma A5_z0 : A5 (-1/5)=5*Real.sqrt 5/12 := by
 have h : Real.sqrt 3^2=3 := Real.sq_sqrt (by norm_num)
 have e := rT_z0
 unfold rT at e
 unfold A5
 rw [deriv_x5_z0,s3_z0,e,x5_z0,div_eq_iff (by positivity)]
 linear_combination (5*Real.sqrt 5/6144)*h
lemma deriv_A5_z0 : deriv A5 (-1/5)=(100*Real.sqrt 5-75*Real.sqrt 15)/48 := by
 have h3 : Real.sqrt 3^2=3 := Real.sq_sqrt (by norm_num)
 have h5 : Real.sqrt 5^2=5 := Real.sq_sqrt (by norm_num)
 have h15 : Real.sqrt 15=Real.sqrt 3*Real.sqrt 5 := by
   rw [← Real.sqrt_mul (by norm_num)]; norm_num
 have hz := z0_J
 obtain ⟨b0,b1,_⟩ := jet_x.1 _ hz
 have hm := x5_mem hz
 obtain ⟨c0,_,_⟩ := jetR _ hm
 obtain ⟨g0,_,_⟩ := jet_hg _ (J_sub hz)
 have hi := b1.inv (x1_ne hz)
 have D := (((((b0.const_mul 5).mul (c0.comp _ b0)).mul g0).mul hi))
 have heq : A5 =ᶠ[nhds (-1/5)] fun t => 5*x5 t*(rT ∘ x5) t*hg t*(x1 t)⁻¹ := by
   filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht
   have dx : deriv x5 t=x1 t := (jet_x.1 t ht).1.deriv
   obtain ⟨h1,h2,h3'⟩ := Jw_dom (J_sub ht)
   have hs := (s3_pos h1 h2).ne'
   have hx := x1_ne ht
   simp only [Function.comp_apply]
   unfold A5 hg rT
   rw [dx]
   field_simp [hs,hx,h3'] <;> ring
 rw [(D.congr_of_eventuallyEq heq).deriv]
 have v_hg : hg (-1/5)=-25*Real.sqrt 3/6 := by
   unfold hg; rw [s3_z0]
   apply inv_eq_of_mul_eq_one_right
   linear_combination (1/3)*h3
 have v_hg1 : hg1 (-1/5)=-(10/3)*(-25*Real.sqrt 3/6) := by
   unfold hg1; rw [v_hg]; unfold Pg Pden; ring
 have v_x1i : (x1 (-1/5))⁻¹=1024*Real.sqrt 3/75 := by
   rw [x1_z0]; apply inv_eq_of_mul_eq_one_right; linear_combination (1/3)*h3
 have v_r1 : rT1 (x5 (-1/5))=-256*Real.sqrt 5/5 := by
   unfold rT1; rw [rT_z0,div_eq_iff (by positivity)]; linear_combination (128/5)*h5
 have v_x2i : -x2 (-1/5)/x1 (-1/5)^2=-x2 (-1/5)*((x1 (-1/5))⁻¹)^2 := by
   rw [inv_pow,div_eq_mul_inv]
 rw [v_x2i]
 simp only [Function.comp_apply,Pi.mul_apply,Pi.inv_apply]
 rw [v_hg,v_hg1,v_x1i,v_r1,rT_z0,x1_z0,x2_z0,x5_z0,h15]
 linear_combination (125*Real.sqrt 3^2*Real.sqrt 5/324-25*Real.sqrt 3*Real.sqrt 5/48+
   25*Real.sqrt 5/36)*h3
lemma z0_identities :
   (22/15)*(5*A5 (-1/5)-deriv A5 (-1/5))=3*(55*Real.sqrt 15/72) ∧
   -(22/15)*A5 (-1/5)*deriv x5 (-1/5)=20*(55*Real.sqrt 15/72)*(-1/1024) := by
 have h15 : Real.sqrt 15=Real.sqrt 3*Real.sqrt 5 := by
   rw [← Real.sqrt_mul (by norm_num)]; norm_num
 rw [A5_z0,deriv_A5_z0,deriv_x5_z0,h15]
 constructor <;> ring
end
end A329073.H3
end
section
namespace A329073.H3
open Filter Topology
open A329105
open PackedLaurent (Form)
noncomputable section
lemma analyticAt_sqrt_comp {f : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x) (hx : 0 < f x) :
   AnalyticAt ℝ (fun y => Real.sqrt (f y)) x := by
 have h : AnalyticAt ℝ (fun y => Real.exp (Real.log (f y)*(1/2))) x :=
   ((hf.log hx).mul analyticAt_const).rexp'
 refine h.congr ?_
 filter_upwards [hf.continuousAt.eventually (isOpen_Ioi.mem_nhds hx)] with y hy
 rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hy]
def Tser : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ hc
lemma T_eq_sum : TR=Tser.sum := by
 funext x
 unfold TR Tser FormalMultilinearSeries.sum
 congr 1
 funext n
 rw [FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul]
lemma Tser_radius {ρ : ℝ} (h0 : 0 ≤ ρ) (h : ρ < 1/256) : ENNReal.ofReal ρ ≤ Tser.radius := by
 refine FormalMultilinearSeries.le_radius_of_bound _ 1 (r := ρ.toNNReal) (fun n => ?_)
 rw [Tser,FormalMultilinearSeries.ofScalars_norm,Real.norm_eq_abs,abs_of_nonneg (hc_nonneg n),
   Real.coe_toNNReal ρ h0]
 calc hc n*ρ^n ≤ 256^n*ρ^n := by gcongr; exact hc_le n
   _ = (256*ρ)^n := (mul_pow _ _ _).symm
   _ ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
lemma analyticAt_T {x : ℝ} (hx : |x| < 1/256) : AnalyticAt ℝ TR x := by
 set ρ : ℝ := (|x|+1/256)/2 with hρ
 have hρ0 : 0 < ρ := by positivity
 have hrad := Tser_radius hρ0.le (by rw [hρ]; linarith)
 have hp := Tser.hasFPowerSeriesOnBall (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hρ0) hrad)
 rw [T_eq_sum]
 refine hp.analyticAt_of_mem (Metric.mem_eball.mpr (lt_of_lt_of_le ?_ hrad))
 rw [edist_dist,Real.dist_0_eq_abs,ENNReal.ofReal_lt_ofReal_iff hρ0]
 rw [hρ]; linarith
lemma TR_zero : TR 0=1 := by
 unfold TR
 rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
 simp [hc]
lemma analyticAt_ev2 (W : ℝ → ℝ) {t : ℝ} (ht : t≠0) (hW : AnalyticAt ℝ W t) (hW0 : W t≠0)
   (f : Form) : AnalyticAt ℝ (fun s => ev2 s (W s) f) t := by
 induction f with
 | atom e c =>
   have h1 : AnalyticAt ℝ (fun s : ℝ => s^e.1) t := (analyticAt_id).zpow ht
   have h2 : AnalyticAt ℝ (fun s => W s^e.2.1) t := hW.zpow hW0
   exact (analyticAt_const.mul h1).mul h2
 | add f g hf hg => exact hf.add hg
 | mul f g hf hg => exact hf.mul hg
lemma analyticAt_P {t : ℝ} : AnalyticAt ℝ P1 t ∧ AnalyticAt ℝ P2 t ∧ AnalyticAt ℝ P3 t := by
 exact ⟨by unfold P1; fun_prop,by unfold P2; fun_prop,by unfold P3; fun_prop⟩
lemma analyticAt_wc {t : ℝ} (h1 : -1/4 < t) (h2 : t < 1/5) : AnalyticAt ℝ wc t :=
 (analyticAt_sqrt_comp analyticAt_P.1 (P1_pos h1 h2)).add
   (analyticAt_sqrt_comp analyticAt_P.2.1 (P2_pos h1 h2))
lemma analyticAt_s3 {t : ℝ} (h1 : -1/4 < t) (h2 : t < 1/5) : AnalyticAt ℝ s3 t :=
 analyticAt_sqrt_comp analyticAt_P.2.2 (P3_pos h1 h2)
lemma analyticAt_x5 {t : ℝ} (ht : t ∈ J) : AnalyticAt ℝ x5 t := by
 obtain ⟨h1,h2,h3⟩ := Jw_dom (J_sub ht)
 have hy : AnalyticAt ℝ y5 t :=
   (analyticAt_ev2 wc h3 (analyticAt_wc h1 h2) (wc_pos h1 h2).ne' YF).div_const (c := 4)
 have := y5_lt ht
 exact hy.inv (by linarith)
lemma analyticAt_G5 {t : ℝ} (ht : t ∈ J) : AnalyticAt ℝ G5 t := by
 obtain ⟨h1,h2,h3⟩ := Jw_dom (J_sub ht)
 have hxJ : AnalyticOnNhd ℝ x5 J := fun s hs => analyticAt_x5 hs
 have hx := hxJ t ht
 have hdx : AnalyticAt ℝ (deriv x5) t := hxJ.deriv t ht
 have hd0 : deriv x5 t≠0 := by rw [(jet_x.1 t ht).1.deriv]; exact x1_ne ht
 have hV := x5_mem ht
 have hr : AnalyticAt ℝ (fun s => Real.sqrt (1-256*x5 s)) t :=
   analyticAt_sqrt_comp (analyticAt_const.sub (analyticAt_const.mul hx)) (by linarith [hV.2])
 have hA : AnalyticAt ℝ A5 t :=
   ((analyticAt_const.mul hx).mul hr).div (((analyticAt_s3 h1 h2).mul analyticAt_id).mul hdx)
     (mul_ne_zero (mul_ne_zero (s3_pos h1 h2).ne' h3) hd0)
 have hT : AnalyticAt ℝ (TR ∘ x5) t := (analyticAt_T (by
   rw [abs_lt]; constructor <;> linarith [hV.1,hV.2])).comp hx
 exact hA.mul hT
def YpR (t w : ℝ) : ℝ :=
 -869400*t^18 +29700*t^17*w -3103200*t^17 -92160*t^16*w +10855200*t^16 -14076*t^15*w^2 -
 1001460*t^15*w +12700000*t^15 +495*t^14*w^3 -68700*t^14*w^2 +622520*t^14*w -14333600*t^14 -
 1050*t^13*w^3 +224620*t^13*w^2 +2153700*t^13*w -15412800*t^13 -21315*t^12*w^3 +
 282290*t^12*w^2 -139500*t^12*w +3310200*t^12 +13265*t^11*w^3 -394200*t^11*w^2 -
 1225800*t^11*w +5743200*t^11 +50890*t^10*w^3 -338872*t^10*w^2 -194800*t^10*w +336200*t^10 -
 13251*t^9*w^3 +190700*t^9*w^2 +221900*t^9*w -788800*t^9 -34387*t^8*w^3 +152350*t^8*w^2 +
 53800*t^8*w -126800*t^8 +2598*t^7*w^3 -34000*t^7*w^2 -14500*t^7*w +43200*t^7 +8859*t^6*w^3 -
 29700*t^6*w^2 -4200*t^6*w +9200*t^6 -4*t^5*w^3 +2440*t^5*w^2 +300*t^5*w -800*t^5 -
 1009*t^4*w^3 +2750*t^4*w^2 +100*t^4*w -200*t^4 -23*t^3*w^3 -60*t^3*w^2 +52*t^2*w^3 -
 120*t^2*w^2 +t*w^3 -w^3 +2*w^2
def S1p (t : ℝ) : ℝ := -646*t^10 + 254*t^9 - 102*t^8 + 42*t^7 - 18*t^6 + 8*t^5 - 4*t^4 + 2*t^3 - 2*t^2 + t + 1
def S2p (t : ℝ) : ℝ := -169776*t^10 - 37746*t^9 - 9882*t^8 - 2268*t^7 - 648*t^6 - 162*t^5 - 54*t^4 - 18*t^3 - 12*t^2 + t + 1
def q1p (t : ℝ) : ℝ :=
 -417316*t^9 +328168*t^8 -196300*t^7 +106080*t^6 -54996*t^5 +28048*t^4 -14668*t^3 +7760*t^2 -
 5412*t +3340
def q2p (t : ℝ) : ℝ :=
 -28823890176*t^9 -12816729792*t^8 -4780213380*t^7 -1516115880*t^6 -488899476*t^5 -
 148750992*t^4 -48516408*t^3 -16329600*t^2 -7655472*t -1377000
def h0p (t : ℝ) : ℝ :=
 -2450090757505766760*t^34 +3580138541996308320*t^33 +108146097650062766280*t^32 +
 5328985026842157520*t^31 -260817738138618014200*t^30 -108104013569702087112*t^29 +
 129411583369613707640*t^28 +87135843227508137216*t^27 -1864255982901677544*t^26 -
 12625375144935895552*t^25 -3004756796607435488*t^24 -96498626182697880*t^23 +
 29635826842116352*t^22 +24653037407642864*t^21 +28757960406873496*t^20 +
 812042313029768*t^19 -9511944073446640*t^18 -2424129702115968*t^17 +974590048168296*t^16 +
 424680826298144*t^15 +791313979112*t^14 -16821403644320*t^13 -1567243475048*t^12 -
 406891384384*t^11 -289193706856*t^10 +116433404632*t^9 +103694752000*t^8 -5350973272*t^7 -
 14541459216*t^6 -1220231464*t^5 +814363768*t^4 +118390840*t^3 -15322296*t^2 -2747288*t +16
def Mp (t w E : ℝ) : ℝ :=
 495*E^2*t^14 -1050*E^2*t^13 -21315*E^2*t^12 +13265*E^2*t^11 +50890*E^2*t^10 -13251*E^2*t^9 -
 34387*E^2*t^8 +2598*E^2*t^7 +8859*E^2*t^6 -4*E^2*t^5 -1009*E^2*t^4 -23*E^2*t^3 +52*E^2*t^2 +
 E^2*t -E^2 -14076*E*t^15 +1485*E*t^14*w -68700*E*t^14 -3150*E*t^13*w +224620*E*t^13 -
 63945*E*t^12*w +282290*E*t^12 +39795*E*t^11*w -394200*E*t^11 +152670*E*t^10*w -
 338872*E*t^10 -39753*E*t^9*w +190700*E*t^9 -103161*E*t^8*w +152350*E*t^8 +7794*E*t^7*w -
 34000*E*t^7 +26577*E*t^6*w -29700*E*t^6 -12*E*t^5*w +2440*E*t^5 -3027*E*t^4*w +2750*E*t^4 -
 69*E*t^3*w -60*E*t^3 +156*E*t^2*w -120*E*t^2 +3*E*t*w -3*E*w +2*E +29700*t^17 -92160*t^16 -
 28152*t^15*w -1001460*t^15 +1485*t^14*w^2 -137400*t^14*w +622520*t^14 -3150*t^13*w^2 +
 449240*t^13*w +2153700*t^13 -63945*t^12*w^2 +564580*t^12*w -139500*t^12 +39795*t^11*w^2 -
 788400*t^11*w -1225800*t^11 +152670*t^10*w^2 -677744*t^10*w -194800*t^10 -39753*t^9*w^2 +
 381400*t^9*w +221900*t^9 -103161*t^8*w^2 +304700*t^8*w +53800*t^8 +7794*t^7*w^2 -
 68000*t^7*w -14500*t^7 +26577*t^6*w^2 -59400*t^6*w -4200*t^6 -12*t^5*w^2 +4880*t^5*w +
 300*t^5 -3027*t^4*w^2 +5500*t^4*w +100*t^4 -69*t^3*w^2 -120*t^3*w +156*t^2*w^2 -240*t^2*w +
 3*t*w^2 -3*w^2 +4*w
lemma YF_eq (t w : ℝ) (ht : t≠0) (hw : w≠0) : ev2 t w YF=YpR t w/(t^15*w^2) := by
 rw [YF,ev2_formOf]
 simp [YL]
 unfold YpR
 field_simp [ht,hw]
 ring
lemma YpR_shift (t w E : ℝ) : YpR t (w+E)=YpR t w+E*Mp t w E := by unfold YpR Mp; ring
lemma YpR_trunc (t : ℝ) : YpR t (S1p t+S2p t)=t^10*h0p t := by unfold YpR S1p S2p h0p; ring
lemma P1_trunc (t : ℝ) : P1 t-S1p t^2=t^11*q1p t := by unfold P1 S1p q1p; ring
lemma P2_trunc (t : ℝ) : P2 t-S2p t^2=t^11*q2p t := by unfold P2 S2p q2p; ring
def Rp (t : ℝ) : ℝ := q1p t/(s1 t+S1p t)+q2p t/(s2 t+S2p t)
def hp (t : ℝ) : ℝ := h0p t+t*Rp t*Mp t (S1p t+S2p t) (t^11*Rp t)
def g5 (t : ℝ) : ℝ := 4*wc t^2/hp t
lemma wc_decomp {t : ℝ} (h1 : -1/4 < t) (h2 : t < 1/5) (ha : s1 t+S1p t≠0) (hb : s2 t+S2p t≠0) :
   wc t=S1p t+S2p t+t^11*Rp t := by
 have a := s1_sq h1 h2
 have b := s2_sq h1 h2
 have ea : t^11*(q1p t/(s1 t+S1p t))=s1 t-S1p t := by
   rw [mul_div_assoc',div_eq_iff ha,← P1_trunc]; linear_combination -a
 have eb : t^11*(q2p t/(s2 t+S2p t))=s2 t-S2p t := by
   rw [mul_div_assoc',div_eq_iff hb,← P2_trunc]; linear_combination -b
 unfold wc Rp
 linear_combination -ea-eb
lemma x5_factor {t : ℝ} (h1 : -1/4 < t) (h2 : t < 1/5) (h3 : t≠0) (ha : s1 t+S1p t≠0)
   (hb : s2 t+S2p t≠0) (hh : hp t≠0) : x5 t=t^5*g5 t := by
 have hw := (wc_pos h1 h2).ne'
 have e : YpR t (wc t)=t^10*hp t := by
   rw [wc_decomp h1 h2 ha hb,YpR_shift,YpR_trunc]; unfold hp; ring
 unfold x5 y5 evc g5
 rw [YF_eq _ _ h3 hw,e]
 field_simp [h3,hw,hh] <;> ring
lemma S_at0 : S1p 0=1 ∧ S2p 0=1 ∧ h0p 0=16 ∧ wc 0=2 := by
 refine ⟨by unfold S1p; norm_num,by unfold S2p; norm_num,by unfold h0p; norm_num,?_⟩
 unfold wc s1 s2 P1 P2; norm_num
lemma analyticAt_hp : AnalyticAt ℝ hp 0 ∧ hp 0=16 := by
 have h1 : (-1/4:ℝ) < 0 := by norm_num
 have h2 : (0:ℝ) < 1/5 := by norm_num
 obtain ⟨e1,e2,e3,-⟩ := S_at0
 have s10 : s1 0=1 := by unfold s1 P1; norm_num
 have s20 : s2 0=1 := by unfold s2 P2; norm_num
 have hs1 := analyticAt_sqrt_comp (analyticAt_P (t := 0)).1 (P1_pos h1 h2)
 have hs2 := analyticAt_sqrt_comp (analyticAt_P (t := 0)).2.1 (P2_pos h1 h2)
 have hS1 : AnalyticAt ℝ S1p 0 := by unfold S1p; fun_prop
 have hS2 : AnalyticAt ℝ S2p 0 := by unfold S2p; fun_prop
 have hR : AnalyticAt ℝ Rp 0 := by
   have q1a : AnalyticAt ℝ q1p 0 := by unfold q1p; fun_prop
   have q2a : AnalyticAt ℝ q2p 0 := by unfold q2p; fun_prop
   exact (q1a.div (hs1.add hS1) (by
     show s1 0+S1p 0≠0
     rw [s10,e1]; norm_num)).add (q2a.div (hs2.add hS2) (by
     show s2 0+S2p 0≠0
     rw [s20,e2]; norm_num))
 have hM : ∀ {a b c : ℝ → ℝ}, AnalyticAt ℝ a 0 → AnalyticAt ℝ b 0 → AnalyticAt ℝ c 0 →
     AnalyticAt ℝ (fun t => Mp (a t) (b t) (c t)) 0 := by
   intro a b c ha hb hc
   unfold Mp
   fun_prop
 have h0a : AnalyticAt ℝ h0p 0 := by unfold h0p; fun_prop
 refine ⟨h0a.add ((analyticAt_id.mul hR).mul (hM analyticAt_id (hS1.add hS2)
   ((analyticAt_id.pow 11).mul hR))),?_⟩
 unfold hp
 rw [e3]; ring
lemma analyticAt_g5 : AnalyticAt ℝ g5 0 ∧ g5 0=1 := by
 obtain ⟨ha,h16⟩ := analyticAt_hp
 have hw := analyticAt_wc (t := 0) (by norm_num) (by norm_num)
 refine ⟨(analyticAt_const.mul (hw.pow 2)).div ha (by rw [h16]; norm_num),?_⟩
 unfold g5
 rw [h16,S_at0.2.2.2]; norm_num
def At (t : ℝ) : ℝ := 5*g5 t*Real.sqrt (1-256*(t^5*g5 t))/(s3 t*(5*g5 t+t*deriv g5 t))
def F0 (t : ℝ) : ℝ := At t*TR (t^5*g5 t)
lemma analyticAt_F0 : AnalyticAt ℝ F0 0 ∧ F0 0=1 := by
 obtain ⟨hg,hg1⟩ := analyticAt_g5
 have hdg : AnalyticAt ℝ (deriv g5) 0 := hg.deriv
 have hs3 := analyticAt_s3 (t := 0) (by norm_num) (by norm_num)
 have s30 : s3 0=1 := by unfold s3 P3; norm_num
 have hx : AnalyticAt ℝ (fun t => t^5*g5 t) 0 := (analyticAt_id.pow 5).mul hg
 have hr : AnalyticAt ℝ (fun t => Real.sqrt (1-256*(t^5*g5 t))) 0 :=
   analyticAt_sqrt_comp (analyticAt_const.sub (analyticAt_const.mul hx)) (by simp)
 have hA : AnalyticAt ℝ At 0 :=
   ((analyticAt_const.mul hg).mul hr).div (hs3.mul ((analyticAt_const.mul hg).add
     (analyticAt_id.mul hdg))) (by
       show s3 0*(5*g5 0+0*deriv g5 0)≠0
       rw [s30,hg1]; norm_num)
 have hT : AnalyticAt ℝ (TR ∘ fun t => t^5*g5 t) 0 := (analyticAt_T (by simp)).comp hx
 refine ⟨hA.mul hT,?_⟩
 unfold F0 At
 simp [hg1,s30,TR_zero]
lemma G5_eq_F0 : ∃ ε > 0, ∀ t, -ε < t → t < 0 → G5 t=F0 t := by
 obtain ⟨hg,hg1⟩ := analyticAt_g5
 obtain ⟨hha,hh16⟩ := analyticAt_hp
 have c0 : ∀ᶠ t in 𝓝 (0:ℝ), -1/4 < t ∧ t < 1/5 ∧ s1 t+S1p t≠0 ∧ s2 t+S2p t≠0 ∧ hp t≠0 ∧
     AnalyticAt ℝ g5 t ∧ (-33/163 < t) := by
   have s1c : ContinuousAt (fun t => s1 t+S1p t) 0 :=
     ((analyticAt_sqrt_comp (analyticAt_P (t := 0)).1 (P1_pos (by norm_num) (by norm_num))).add
       (by unfold S1p; fun_prop)).continuousAt
   have s2c : ContinuousAt (fun t => s2 t+S2p t) 0 :=
     ((analyticAt_sqrt_comp (analyticAt_P (t := 0)).2.1 (P2_pos (by norm_num) (by norm_num))).add
       (by unfold S2p; fun_prop)).continuousAt
   have v1 : s1 0+S1p 0≠0 := by
     rw [S_at0.1]; unfold s1 P1; norm_num
   have v2 : s2 0+S2p 0≠0 := by
     rw [S_at0.2.1]; unfold s2 P2; norm_num
   filter_upwards [Ioi_mem_nhds (show (-1/4:ℝ) < 0 by norm_num),
     Iio_mem_nhds (show (0:ℝ) < 1/5 by norm_num), s1c.eventually_ne v1, s2c.eventually_ne v2,
     hha.continuousAt.eventually_ne (y := 0) (by rw [hh16]; norm_num), hg.eventually_analyticAt,
     Ioi_mem_nhds (show (-33/163:ℝ) < 0 by norm_num)] with t a b c d e f g
   exact ⟨a,b,c,d,e,f,g⟩
 obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp c0
 refine ⟨ε,hε,fun t ht1 ht2 => ?_⟩
 have hd : ∀ s, -ε < s → s < 0 → x5 s=s^5*g5 s := by
   intro s hs1 hs2
   obtain ⟨a,b,c,d,e,-⟩ := hball (by rw [Real.dist_0_eq_abs,abs_lt]; constructor <;> linarith)
   exact x5_factor a b hs2.ne c d e
 obtain ⟨a,b,c,d,e,f,g⟩ := hball (by rw [Real.dist_0_eq_abs,abs_lt]; constructor <;> linarith)
 have heq : x5 =ᶠ[𝓝 t] fun s => s^5*g5 s := by
   filter_upwards [Ioo_mem_nhds ht1 ht2] with s hs
   exact hd s hs.1 hs.2
 have hder : deriv x5 t=5*t^4*g5 t+t^5*deriv g5 t := by
   rw [heq.deriv_eq]
   have := ((hasDerivAt_pow 5 t).mul f.differentiableAt.hasDerivAt)
   rw [show (fun s => s^5*g5 s)=(fun x : ℝ => x^5)*g5 from rfl,this.deriv]
   push_cast; ring
 have htJ : t ∈ J := ⟨g,ht2⟩
 have hs3 := (s3_pos a b).ne'
 have hx1 : deriv x5 t≠0 := by rw [(jet_x.1 t htJ).1.deriv]; exact x1_ne htJ
 have hden : 5*g5 t+t*deriv g5 t≠0 := by
   intro h0; apply hx1; rw [hder]
   linear_combination t^4*h0
 unfold G5 F0 A5 At
 rw [hder,hd t ht1 ht2]
 congr 1
 rw [div_eq_div_iff (by rw [← hder]; exact mul_ne_zero (mul_ne_zero hs3 ht2.ne) hx1)
   (mul_ne_zero hs3 hden)]
 ring
lemma G5_extends_ode : ∃ (δ : ℝ) (Gx : ℝ → ℝ), 0 < δ ∧ AnalyticOnNhd ℝ Gx (Set.Ioo (-33/163) δ) ∧
   Gx 0=1 ∧ (∀ t ∈ J, Gx t=G5 t) ∧
   ∀ t ∈ J, opL t (Gx t) (deriv Gx t) (deriv (deriv Gx) t) (deriv (deriv (deriv Gx)) t)=0 := by
 obtain ⟨hF,hF1⟩ := analyticAt_F0
 obtain ⟨ε0,hε0,hE⟩ := G5_eq_F0
 obtain ⟨ε1,hε1,hball⟩ := Metric.eventually_nhds_iff.mp hF.eventually_analyticAt
 set ε := min (min ε0 ε1) (1/10) with hε
 have hεp : 0 < ε := lt_min (lt_min hε0 hε1) (by norm_num)
 have hε0' : ε ≤ ε0 := (min_le_left _ _).trans (min_le_left _ _)
 have hε1' : ε ≤ ε1 := (min_le_left _ _).trans (min_le_right _ _)
 have hε2 : ε ≤ 1/10 := min_le_right _ _
 let Gx : ℝ → ℝ := fun t => if t < 0 then G5 t else F0 t
 have hGJ : ∀ t ∈ J, Gx t=G5 t := fun t ht => by simp [Gx,ht.2]
 have hGJe : ∀ t ∈ J, Gx =ᶠ[𝓝 t] G5 := by
   intro t ht
   filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
   exact hGJ s hs
 have hGF : ∀ s, -ε < s → s < ε → Gx s=F0 s := by
   intro s h1 h2
   by_cases hs : s < 0
   · simp only [Gx,hs,if_true]; exact hE s (by linarith) hs
   · simp only [Gx,hs,if_false]
 refine ⟨ε,Gx,hεp,fun t ht => ?_,by simp [Gx,hF1],hGJ,fun t ht => ?_⟩
 · by_cases h : t < 0
   · exact (analyticAt_G5 (t := t) ⟨ht.1,h⟩).congr (hGJe t ⟨ht.1,h⟩).symm
   · push_neg at h
     have hF' : AnalyticAt ℝ F0 t :=
       hball (by rw [Real.dist_0_eq_abs,abs_of_nonneg h]; linarith [ht.2])
     refine hF'.congr ?_
     filter_upwards [Ioo_mem_nhds (show -ε < t by linarith) ht.2] with s hs
     exact (hGF s hs.1 hs.2).symm
 · have e0 := hGJe t ht
   have e1 := e0.deriv
   have e2 := e1.deriv
   rw [hGJ t ht,e0.deriv_eq,e1.deriv_eq,e2.deriv_eq]
   exact G5_ode t ht
end
end A329073.H3
end
section
namespace A329073.H3
open AddMonoidAlgebra
variable {𝕜 G : Type*} [NormedField 𝕜] [AddMonoid G]
noncomputable def N (f : AddMonoidAlgebra 𝕜 G) : ℝ := f.coeff.sum fun _ c => ‖c‖
lemma N_nonneg (f : AddMonoidAlgebra 𝕜 G) : 0 ≤ N f :=
 Finset.sum_nonneg fun _ _ => norm_nonneg _
lemma N_zero : N (0 : AddMonoidAlgebra 𝕜 G) = 0 := by simp [N]
lemma N_single (e : G) (r : 𝕜) : N (single e r) = ‖r‖ := by
 simp only [N, coeff_single]
 exact Finsupp.sum_single_index (by simp)
private lemma N_eq_of_subset (f : AddMonoidAlgebra 𝕜 G) (S : Finset G) (h : f.coeff.support ⊆ S) :
   N f = ∑ e ∈ S, ‖f.coeff e‖ :=
 Finsupp.sum_of_support_subset _ h _ (fun _ _ => norm_zero)
lemma N_add (f g : AddMonoidAlgebra 𝕜 G) : N (f + g) ≤ N f + N g := by
 classical
 let S := f.coeff.support ∪ g.coeff.support
 have hs : (f + g).coeff.support ⊆ S := by
   rw [coeff_add]; exact Finsupp.support_add
 rw [N_eq_of_subset _ S hs, N_eq_of_subset f S Finset.subset_union_left,
   N_eq_of_subset g S Finset.subset_union_right, ← Finset.sum_add_distrib]
 exact Finset.sum_le_sum fun e _ => by rw [coeff_add, Finsupp.add_apply]; exact norm_add_le _ _
lemma N_neg (f : AddMonoidAlgebra 𝕜 G) : N (-f) = N f := by
 simp only [N]
 rw [show (-f).coeff = -f.coeff from rfl, Finsupp.sum, Finsupp.support_neg]
 exact Finset.sum_congr rfl fun e _ => by rw [Finsupp.neg_apply, norm_neg]
lemma coeff_le_N (f : AddMonoidAlgebra 𝕜 G) (e : G) : ‖f.coeff e‖ ≤ N f := by
 by_cases h : e ∈ f.coeff.support
 · exact Finset.single_le_sum (f := fun e => ‖f.coeff e‖) (fun _ _ => norm_nonneg _) h
 · rw [Finsupp.notMem_support_iff.mp h, norm_zero]; exact N_nonneg f
lemma N_single_add (m : G) (r : 𝕜) (x : AddMonoidAlgebra 𝕜 G) (hm : m ∉ x.coeff.support) :
   N (single m r + x) = ‖r‖ + N x := by
 classical
 by_cases hr : r = 0
 · simp [hr, N_zero]
 have hd : Disjoint (single m r).coeff.support x.coeff.support := by
   rw [coeff_single, Finsupp.support_single_ne_zero _ hr]
   exact Finset.disjoint_singleton_left.mpr hm
 simp only [N, coeff_add]
 rw [Finsupp.sum_add_index_of_disjoint hd]
 rw [show ((single m r).coeff.sum fun _ c => ‖c‖) = ‖r‖ from N_single m r]
lemma N_single_mul (m : G) (r : 𝕜) (g : AddMonoidAlgebra 𝕜 G) : N (single m r * g) ≤ ‖r‖ * N g := by
 induction g using AddMonoidAlgebra.induction with
 | zero => simp [N_zero]
 | single_add a b x ha _ ih =>
   rw [mul_add, N_single_add a b x ha, single_mul_single]
   calc N (single (m + a) (r * b) + single m r * x) ≤ N (single (m + a) (r * b)) + N (single m r * x) :=
         N_add _ _
     _ ≤ ‖r‖ * ‖b‖ + ‖r‖ * N x := by rw [N_single, norm_mul]; exact add_le_add le_rfl ih
     _ = ‖r‖ * (‖b‖ + N x) := by ring
lemma N_mul (f g : AddMonoidAlgebra 𝕜 G) : N (f * g) ≤ N f * N g := by
 induction f using AddMonoidAlgebra.induction with
 | zero => simp [N_zero]
 | single_add a b x ha _ ih =>
   rw [add_mul, N_single_add a b x ha]
   calc N (single a b * g + x * g) ≤ N (single a b * g) + N (x * g) := N_add _ _
     _ ≤ ‖b‖ * N g + N x * N g := add_le_add (N_single_mul a b g) ih
     _ = (‖b‖ + N x) * N g := by ring
lemma N_one : N (1 : AddMonoidAlgebra 𝕜 G) = 1 := by
 rw [one_def, N_single, norm_one]
lemma N_pow (f : AddMonoidAlgebra 𝕜 G) (k : ℕ) : N (f ^ k) ≤ N f ^ k := by
 induction k with
 | zero => rw [pow_zero, pow_zero, N_one]
 | succ k ih =>
   rw [pow_succ, pow_succ]
   exact (N_mul _ _).trans (mul_le_mul_of_nonneg_right ih (N_nonneg f))
end A329073.H3
end
section
namespace A329073.H3
def T {R : Type*} [CommRing R] (k : ℕ) (b c : R) : R :=
 ∑ i ∈ Finset.range (k / 2 + 1), ((k.choose (2 * i) * (2 * i).choose i : ℕ) : R) * b ^ (k - 2 * i) * c ^ i
def ck {R : Type*} [CommRing R] (k : ℕ) (a : R) : R := T k a 1 * T k (a + 3) (a + 3) ^ 2
def lam {R : Type*} [CommRing R] (a : R) : R := (a + 3) * (a - 1) ^ 2 * (a + 2)
noncomputable def Hfam (a : ℝ) : ℝ := ∑' k, ck k a / lam a ^ k
noncomputable def dck (k : ℕ) : ℝ := deriv (fun a : ℝ => ck k a) (-4)
noncomputable def dval : ℝ := ∑' k : ℕ, (dck k + 95 * k * ck k (-4 : ℝ) / 50) / 50 ^ k
end A329073.H3
end
section
namespace A329073.H3
open AddMonoidAlgebra
section General
variable {R : Type*} [CommRing R]
abbrev Lau (R : Type*) [CommRing R] := AddMonoidAlgebra R ℤ
noncomputable def tri (b c : R) : Lau R := single 1 1 + single 0 b + single (-1) c
lemma ct_add (x y : Lau R) (e : ℤ) : (x + y).coeff e = x.coeff e + y.coeff e := by
 rw [coeff_add]; rfl
lemma ct_sum {ι : Type*} (s : Finset ι) (f : ι → Lau R) (e : ℤ) :
   (∑ i ∈ s, f i).coeff e = ∑ i ∈ s, (f i).coeff e := by
 rw [coeff_sum, Finsupp.finset_sum_apply]
lemma ct_single_zero_mul (r : R) (x : Lau R) : (single 0 r * x).coeff 0 = r * x.coeff 0 :=
 coeff_single_zero_mul x r 0
lemma ct_mul_single_zero (r : R) (x : Lau R) : (x * single 0 r).coeff 0 = x.coeff 0 * r :=
 coeff_mul_single_zero x r 0
private lemma natCast_lau (n : ℕ) : (n : Lau R) = single 0 (n : R) := by
 rw [← map_natCast (singleZeroRingHom : R →+* Lau R)]; rfl
private lemma ct_uv (c : R) (j : ℕ) : ((single 1 1 + single (-1) c : Lau R) ^ j).coeff 0 =
   if Even j then (j.choose (j / 2) : R) * c ^ (j / 2) else 0 := by
 classical
 rw [add_pow, ct_sum]
 have hterm (l : ℕ) : (single (1:ℤ) (1:R)) ^ l * single (-1) c ^ (j - l) * (j.choose l : Lau R) =
     single ((l:ℤ) - (j - l : ℕ)) (c ^ (j - l) * (j.choose l : R)) := by
   rw [single_pow, single_pow, natCast_lau, single_mul_single, single_mul_single]
   congr 1
   · simp only [nsmul_eq_mul, mul_one, mul_neg, add_zero]; ring
   · ring
 simp only [hterm, coeff_single_apply]
 split_ifs with he
 · obtain ⟨r, hr⟩ := he
   rw [Finset.sum_eq_single r]
   · rw [if_pos (by omega), show j - r = r by omega, show j / 2 = r by omega]; ring
   · intro l _ hl; rw [if_neg (by omega)]
   · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
 · refine Finset.sum_eq_zero fun l hl => if_neg ?_
   intro h; apply he; exact ⟨l, by omega⟩
private lemma even_sum (k : ℕ) (h : ℕ → R) :
   (∑ j ∈ Finset.range (k + 1), if Even j then h (j / 2) else 0) =
     ∑ i ∈ Finset.range (k / 2 + 1), h i := by
 classical
 rw [← Finset.sum_filter]
 have hs : (Finset.range (k + 1)).filter Even = (Finset.range (k / 2 + 1)).image (fun i => 2 * i) := by
   ext j
   simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Nat.even_iff]
   constructor
   · intro ⟨h1, h2⟩; exact ⟨j / 2, by omega, by omega⟩
   · rintro ⟨i, hi, rfl⟩; omega
 rw [hs, Finset.sum_image (fun a _ b _ hab => by omega)]
 exact Finset.sum_congr rfl fun i _ => by rw [Nat.mul_div_cancel_left i two_pos]
lemma ct_tri (b c : R) (k : ℕ) : (tri b c ^ k).coeff 0 = T k b c := by
 have ht : tri b c = (single 1 1 + single (-1) c) + single 0 b := by rw [tri]; abel
 rw [ht, add_pow, ct_sum]
 have hterm (j : ℕ) : ((single (1:ℤ) (1:R) + single (-1) c) ^ j * single 0 b ^ (k - j) * (k.choose j : Lau R)).coeff 0
     = (if Even j then (j.choose (j / 2) : R) * c ^ (j / 2) else 0) * (b ^ (k - j) * (k.choose j : R)) := by
   rw [single_pow, natCast_lau, mul_assoc, single_mul_single, smul_zero, add_zero, ct_mul_single_zero, ct_uv]
 simp only [hterm]
 have h2 : ∀ j ∈ Finset.range (k + 1), (if Even j then (j.choose (j / 2) : R) * c ^ (j / 2) else 0) *
     (b ^ (k - j) * (k.choose j : R)) =
     if Even j then (fun i => ((k.choose (2 * i) * (2 * i).choose i : ℕ) : R) * b ^ (k - 2 * i) * c ^ i) (j / 2)
       else 0 := by
   intro j _
   split_ifs with he
   · obtain ⟨r, hr⟩ := he
     subst hr
     rw [show (r + r) / 2 = r by omega, show r + r = 2 * r by ring]
     push_cast; ring
   · rw [zero_mul]
 rw [Finset.sum_congr rfl h2]
 exact even_sum k (fun i => ((k.choose (2 * i) * (2 * i).choose i : ℕ) : R) * b ^ (k - 2 * i) * c ^ i)
lemma T_map {S : Type*} [CommRing S] (f : R →+* S) (k : ℕ) (b c : R) : f (T k b c) = T k (f b) (f c) := by
 simp [T, map_sum, map_mul, map_pow, map_natCast]
lemma T_neg (k : ℕ) (b c : R) : T k (-b) c = (-1) ^ k * T k b c := by
 rw [T, T, Finset.mul_sum]
 refine Finset.sum_congr rfl fun i hi => ?_
 have hi' : 2 * i ≤ k := by have := Finset.mem_range.mp hi; omega
 have : (-b) ^ (k - 2 * i) = (-1) ^ k * b ^ (k - 2 * i) := by
   rw [neg_pow, show (-1:R) ^ k = (-1) ^ (k - 2 * i) * (-1) ^ (2 * i) by rw [← pow_add]; congr 1; omega,
     pow_mul, neg_one_sq, one_pow, mul_one]
 rw [this]; ring
end General
section Deriv
lemma hasDerivAt_ct (A B : Lau ℝ) (n : ℕ) (Q : Lau ℝ) (a : ℝ) :
   HasDerivAt (fun a : ℝ => ((A + single 0 a * B) ^ n * Q).coeff 0)
     ((n : ℝ) * ((A + single 0 a * B) ^ (n - 1) * B * Q).coeff 0) a := by
 induction n generalizing Q with
 | zero => simpa using hasDerivAt_const a ((Q).coeff 0)
 | succ n ih =>
   have hf : (fun a : ℝ => ((A + single 0 a * B) ^ (n + 1) * Q).coeff 0) =
       fun a => ((A + single 0 a * B) ^ n * (A * Q)).coeff 0 + a * ((A + single 0 a * B) ^ n * (B * Q)).coeff 0 := by
     funext a
     have e : (A + single 0 a * B) ^ (n + 1) * Q = (A + single 0 a * B) ^ n * (A * Q) +
         single 0 a * ((A + single 0 a * B) ^ n * (B * Q)) := by ring
     rw [e, ct_add, ct_single_zero_mul]
   rw [hf]
   refine HasDerivAt.congr_deriv ((ih (A * Q)).add ((hasDerivAt_id' a).mul (ih (B * Q)))) ?_
   symm
   rw [one_mul]
   rcases n with _ | n
   · simp
   · have h2 : (A + single 0 a * B) ^ (n + 1) * B * Q = (A + single 0 a * B) ^ n * B * (A * Q) +
         single 0 a * ((A + single 0 a * B) ^ n * B * (B * Q)) := by ring
     have h4 : (A + single 0 a * B) ^ (n + 1) * (B * Q) = (A + single 0 a * B) ^ (n + 1) * B * Q := by ring
     simp only [Nat.add_sub_cancel, h4]
     rw [h2, ct_add, ct_single_zero_mul]
     push_cast; ring
end Deriv
end A329073.H3
end
section
namespace A329073.H3
open AddMonoidAlgebra
variable {𝕜 : Type*} [NormedField 𝕜]
lemma N_tri (b c : 𝕜) : N (tri b c) ≤ 1 + ‖b‖ + ‖c‖ := by
 unfold tri
 calc N (single 1 1 + single 0 b + single (-1) c) ≤ N (single (1:ℤ) (1:𝕜) + single 0 b) + N (single (-1) c) :=
       N_add _ _
   _ ≤ N (single (1:ℤ) (1:𝕜)) + N (single (0:ℤ) b) + N (single (-1) c) := add_le_add (N_add _ _) le_rfl
   _ = 1 + ‖b‖ + ‖c‖ := by rw [N_single, N_single, N_single, norm_one]
lemma sq_tri (c : 𝕜) : tri c c ^ 2 = single 2 1 + single 1 (2 * c) + single 0 (c ^ 2 + 2 * c) +
   single (-1) (2 * c ^ 2) + single (-2) (c ^ 2) := by
 unfold tri
 rw [two_mul c, two_mul (c ^ 2), sq c]
 simp only [sq, add_mul, mul_add, single_mul_single, single_add, Int.reduceAdd, Int.reduceNeg, zero_add,
   add_zero, mul_one, one_mul]
 abel
lemma N_add_le' {G : Type*} [AddMonoid G] {a b : AddMonoidAlgebra 𝕜 G} {x y : ℝ} (ha : N a ≤ x) (hb : N b ≤ y) :
   N (a + b) ≤ x + y := (N_add a b).trans (add_le_add ha hb)
lemma N_sq_tri (c : 𝕜) : N (tri c c ^ 2) ≤ ‖(1:𝕜)‖ + ‖2 * c‖ + ‖c ^ 2 + 2 * c‖ + ‖2 * c ^ 2‖ + ‖c ^ 2‖ := by
 rw [sq_tri]
 exact N_add_le' (N_add_le' (N_add_le' (N_add_le' (N_single _ _).le (N_single _ _).le) (N_single _ _).le)
   (N_single _ _).le) (N_single _ _).le
lemma N_pow_sq {G : Type*} [AddMonoid G] (f : AddMonoidAlgebra 𝕜 G) (M Q : ℝ) (hM : N f ≤ M) (hQ : N (f ^ 2) ≤ Q)
   (hM1 : 1 ≤ M) (hQ1 : 1 ≤ Q) (k : ℕ) : N (f ^ k) ^ 2 ≤ M ^ 2 * Q ^ k := by
 have hN0 := N_nonneg f
 have hQ0 : (0:ℝ) ≤ Q := by linarith
 have h2 (j : ℕ) : N (f ^ (2 * j)) ≤ Q ^ j := by
   rw [pow_mul]; exact (N_pow _ j).trans (pow_le_pow_left₀ (N_nonneg _) hQ j)
 rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
 · have := h2 j
   calc N (f ^ (2 * j)) ^ 2 ≤ (Q ^ j) ^ 2 := pow_le_pow_left₀ (N_nonneg _) this 2
     _ = 1 * Q ^ (2 * j) := by ring
     _ ≤ M ^ 2 * Q ^ (2 * j) := mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg hQ0 _)
 · have h1 : N (f ^ (2 * j + 1)) ≤ Q ^ j * M := by
     rw [pow_succ]
     exact (N_mul _ _).trans (mul_le_mul (h2 j) hM hN0 (pow_nonneg hQ0 _))
   calc N (f ^ (2 * j + 1)) ^ 2 ≤ (Q ^ j * M) ^ 2 := pow_le_pow_left₀ (N_nonneg _) h1 2
     _ = M ^ 2 * Q ^ (2 * j) * 1 := by ring
     _ ≤ M ^ 2 * Q ^ (2 * j) * Q := mul_le_mul_of_nonneg_left hQ1 (by positivity)
     _ = M ^ 2 * Q ^ (2 * j + 1) := by ring
lemma T_le (b c : 𝕜) (k : ℕ) : ‖T k b c‖ ≤ N (tri b c ^ k) := by
 rw [← ct_tri]; exact coeff_le_N _ _
end A329073.H3
end
section
namespace A329105.BiquadraticCertificate
open PackedLaurent.Form CartierResidue AddMonoidAlgebra
open SparseLaurent (Exp)
noncomputable section
abbrev LF (R : Type*) [CommRing R] := AddMonoidAlgebra R Exp
abbrev evalF {R : Type*} [CommRing R] (f : PackedLaurent.Form) : LF R :=
 AddMonoidAlgebra.mapRingHom _ (Int.castRingHom R) (denotation f)
private lemma eval_form_scale {R : Type*} [CommRing R] (n : ℤ) (f : PackedLaurent.Form) :
   evalF (R:=R) (scale n f)=(n:LF R)*evalF f := by
 have h : (single (0:Exp) n : Laurent Exp)=(n:Laurent Exp) := rfl
 simp only [evalF,scale,constant,denotation,map_mul,h,map_intCast]
structure Pair where
 re : PackedLaurent.Form
 im : PackedLaurent.Form
namespace Pair
def zero : Pair := ⟨constant 0,constant 0⟩
def add (a b : Pair) : Pair := ⟨PackedLaurent.Form.add a.re b.re,PackedLaurent.Form.add a.im b.im⟩
def smul (n : ℤ) (a : Pair) : Pair := ⟨scale n a.re,scale n a.im⟩
def mul (k : ℤ) (a b : Pair) : Pair :=
 ⟨PackedLaurent.Form.add (.mul a.re b.re) (scale k (.mul a.im b.im)),
   PackedLaurent.Form.add (.mul a.re b.im) (.mul a.im b.re)⟩
variable {R : Type*} [CommRing R]
def eval (r : LF R) (p : Pair) : LF R := evalF p.re+r*evalF p.im
lemma eval_zero (r : LF R) : eval r zero=0 := by
 simp only [evalF,eval,zero,constant,denotation,single_zero,map_zero,mul_zero,add_zero]
lemma eval_add (r : LF R) (a b : Pair) : eval r (add a b)=eval r a+eval r b := by
 simp only [evalF,eval,add,denotation,map_add]
 ring
lemma eval_smul (r : LF R) (n : ℤ) (a : Pair) : eval r (smul n a)=(n:LF R)*eval r a := by
 simp only [eval,smul,eval_form_scale]
 ring
lemma eval_mul (r : LF R) (n : ℤ) (hn : r^2=(n:LF R)) (a b : Pair) : eval r (mul n a b)=eval r a*eval r b := by
 simp only [mul,eval,eval_form_scale,evalF,denotation,map_add,map_mul]
 linear_combination -(evalF a.im*evalF b.im)*hn
end Pair
structure BiForm where
 re : Pair
 im : Pair
namespace BiForm
def zero : BiForm := ⟨Pair.zero,Pair.zero⟩
def atom (e : Exp) (a b c d : ℤ) : BiForm := ⟨⟨.atom e a,.atom e b⟩,⟨.atom e c,.atom e d⟩⟩
def const (a b c d : ℤ) : BiForm := atom 0 a b c d
def add (a b : BiForm) : BiForm := ⟨Pair.add a.re b.re,Pair.add a.im b.im⟩
def scale (n : ℤ) (a : BiForm) : BiForm := ⟨Pair.smul n a.re,Pair.smul n a.im⟩
def sub (a b : BiForm) : BiForm := add a (scale (-1) b)
def sum (xs : List BiForm) : BiForm := xs.foldr add zero
def mapForm (f : PackedLaurent.Form → PackedLaurent.Form) (a : BiForm) : BiForm :=
 ⟨⟨f a.re.re,f a.re.im⟩,⟨f a.im.re,f a.im.im⟩⟩
def logDiff (f : Exp →+ ℤ) := mapForm (PackedLaurent.Form.logDiff f)
variable {R : Type*} [CommRing R]
def eval (r₃ r₅ : LF R) (a : BiForm) : LF R := Pair.eval r₃ a.re+r₅*Pair.eval r₃ a.im
@[simp] lemma eval_zero (r₃ r₅ : LF R) : eval r₃ r₅ zero=0 := by simp [zero,eval,Pair.eval_zero]
@[simp] lemma eval_add (r₃ r₅ : LF R) (a b : BiForm) :
   eval r₃ r₅ (add a b)=eval r₃ r₅ a+eval r₃ r₅ b := by
 simp only [eval,add,Pair.eval_add]
 ring
@[simp] lemma eval_scale (r₃ r₅ : LF R) (n : ℤ) (a : BiForm) :
   eval r₃ r₅ (scale n a)=(n:LF R)*eval r₃ r₅ a := by
 simp only [eval,scale,Pair.eval_smul]
 ring
@[simp] lemma eval_sub (r₃ r₅ : LF R) (a b : BiForm) :
   eval r₃ r₅ (sub a b)=eval r₃ r₅ a-eval r₃ r₅ b := by
 simp [sub,sub_eq_add_neg]
@[simp] lemma eval_sum (r₃ r₅ : LF R) (xs : List BiForm) :
   eval r₃ r₅ (sum xs)=(xs.map (eval r₃ r₅)).sum := by
 induction xs with
 | nil => simp [sum]
 | cons a xs ih =>
   change eval r₃ r₅ (add a (sum xs))=eval r₃ r₅ a+(xs.map (eval r₃ r₅)).sum
   rw [eval_add,ih]
end BiForm
end
end A329105.BiquadraticCertificate
end
section
namespace A329073.GraphData
open A329105.BiquadraticCertificate A329105.BiquadraticCertificate.BiForm
def h2 : BiForm := sum [
 atom (0,0,0,0) 2 (-1) 2 (-1),
 atom (0,0,1,0) 11 7 5 3,
 atom (1,0,0,0) (-1) 0 (-1) 0,
 atom (1,0,1,0) 2 0 0 0
]
end A329073.GraphData
end
section
namespace A329105.IntegralTransform
open PackedLaurent.Form AddMonoidAlgebra
open PackedLaurent (Form)
open SparseLaurent (Exp)
noncomputable section
abbrev LF (R : Type*) [CommRing R] := AddMonoidAlgebra R Exp
abbrev castForm (R : Type*) [CommRing R] (f : Form) : LF R :=
 mapRingHom _ (Int.castRingHom R) (denotation f)
variable {R : Type*} [CommRing R]
@[simp] lemma cast_atom (e : Exp) (a : ℤ) : castForm R (.atom e a)=single e (a:R) := by
 simp only [castForm,denotation,mapRingHom_single,Int.coe_castRingHom]
@[simp] lemma cast_add (f g : Form) : castForm R (.add f g)=castForm R f+castForm R g := by
 simp only [castForm,denotation,map_add]
@[simp] lemma cast_mul (f g : Form) : castForm R (.mul f g)=castForm R f*castForm R g := by
 simp only [castForm,denotation,map_mul]
end
end A329105.IntegralTransform
end
section
namespace A329105.GraphMoment
end A329105.GraphMoment
end
section
namespace A329105.ToricGraphMoment
open AddMonoidAlgebra CartierResidue
noncomputable section
variable {R G : Type*} [CommRing R] [AddCommGroup G]
abbrev LA (R G : Type*) [Semiring R] [AddMonoid G] := AddMonoidAlgebra R G
private def logAdd (w : G →+ ℤ) : LA R G →+ LA R G where
 toFun := logPolyOver w
 map_zero' := by ext e; simp
 map_add' := logPolyOver_add w
def logDer (w : G →+ ℤ) : Derivation ℤ (LA R G) (LA R G) where
 toFun := logAdd w
 map_add' := map_add (logAdd w)
 map_smul' a s := by
   change logAdd w (a • s)=a • logAdd w s
   exact map_zsmul (logAdd w) a s
 map_one_eq_zero' := by
   change logPolyOver w (single 0 1 : LA R G)=0
   rw [logPolyOver_single,map_zero,Int.cast_zero,zero_mul,single_zero]
 leibniz' x y := by
   change logPolyOver w (x*y)=x*logPolyOver w y+y*logPolyOver w x
   rw [logPolyOver_mul, mul_comm (logPolyOver w x) y,add_comm]
@[simp] lemma logDer_coeff (w : G →+ ℤ) (f : LA R G) (e : G) :
   (logDer w f).coeff e=(w e:R)*f.coeff e := rfl
abbrev XYZ := CartierResidue.XYZ
def xWeight : XYZ →+ ℤ where
 toFun := Prod.fst
 map_zero' := rfl
 map_add' _ _ := rfl
def yWeight : XYZ →+ ℤ where
 toFun e := e.2.1
 map_zero' := rfl
 map_add' _ _ := rfl
def zWeight : XYZ →+ ℤ where
 toFun e := e.2.2
 map_zero' := rfl
 map_add' _ _ := rfl
end
end A329105.ToricGraphMoment
end
section
namespace A329105.ToricSymmetries
noncomputable section
end
end A329105.ToricSymmetries
end
section
namespace A329105.OrdinaryRatios
end A329105.OrdinaryRatios
end
section
namespace A329105.PaddedBlocks
end A329105.PaddedBlocks
end
section
namespace A329105
open PowerSeries
open scoped BigOperators
namespace PeriodEquation
variable {R : Type*} [CommRing R]
def operator : Fin 7 → Fin 4 → ℤ :=
 ![![0,0,0,1], ![-1,-3,-3,7], ![-24,-80,-84,-10], ![-102,-428,-504,-178],
   ![-36,-414,-810,-387], ![999,1863,891,27], ![1620,3510,2430,540]]
noncomputable def euler (H : PowerSeries R) : PowerSeries R := X * derivative R H
@[simp] lemma coeff_euler (H : PowerSeries R) (n : ℕ) :
   coeff n (euler H) = (n:R)*coeff n H := by
 cases n with
 | zero => simp [euler]
 | succ n =>
   rw [euler,← pow_one (X : PowerSeries R),coeff_X_pow_mul',
     if_pos (by omega : 1≤ n+1),Nat.add_sub_cancel,coeff_derivative]
   push_cast
   ring
@[simp] lemma coeff_iterate_euler (H : PowerSeries R) (k n : ℕ) :
   coeff n ((euler (R:=R))^[k] H) = (n:R)^k * coeff n H := by
 induction k with
 | zero => simp
 | succ k ih => rw [Function.iterate_succ_apply', coeff_euler, ih, pow_succ', mul_assoc]
noncomputable def row (j : Fin 7) (H : PowerSeries R) : PowerSeries R :=
 ∑ k : Fin 4, C (operator j k : R) * ((euler (R:=R))^[k.val] H)
noncomputable def applyOperator (H : PowerSeries R) : PowerSeries R :=
 ∑ j : Fin 7, X^j.val * row j H
private lemma row_zero (H : PowerSeries R) : row 0 H = (euler (R:=R))^[3] H := by
 simp [row,Fin.sum_univ_succ, operator]
private lemma row_congr_coeff (j : Fin 7) (n : ℕ) (H K : PowerSeries R)
   (h : coeff n H = coeff n K) : coeff n (row j H)=coeff n (row j K) := by
 simp only [row,map_sum,coeff_C_mul,coeff_iterate_euler,h]
lemma unique_solution [IsDomain R] [CharZero R] (H K : PowerSeries R)
   (hH : applyOperator H=0) (hK : applyOperator K=0)
   (h₀ : constantCoeff H=constantCoeff K) : H=K := by
 ext n
 induction n using Nat.strong_induction_on with
 | h n ih =>
   by_cases hn : n=0
   · simpa only [hn,coeff_zero_eq_constantCoeff] using h₀
   have he := congrArg (coeff n) (hH.trans hK.symm)
   simp only [applyOperator,Fin.sum_univ_succ (n:=6),Fin.val_zero,pow_zero,one_mul,row_zero,map_add,map_sum,
     coeff_iterate_euler] at he
   have ht : (∑ i : Fin 6, coeff n (X^i.succ.val*row i.succ H)) =
       ∑ i : Fin 6, coeff n (X^i.succ.val*row i.succ K) := by
     apply Finset.sum_congr rfl
     intro i _
     by_cases hi : i.succ.val≤ n
     · rw [coeff_X_pow_mul', coeff_X_pow_mul',if_pos hi,if_pos hi]
       exact row_congr_coeff i.succ _ H K (ih _ (by have := i.val; change i.val+1≤ n at hi; change n-(i.val+1)< n; omega))
     · rw [coeff_X_pow_mul', coeff_X_pow_mul',if_neg hi,if_neg hi]
   rw [ht,add_left_inj] at he
   have hne : (n:R)^3≠0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hn)
   exact mul_left_cancel₀ hne he
end PeriodEquation
end A329105
end
section
namespace A329105.PFCertificate
open SparseLaurent (Exp paramExp xExp yExp)
open PackedLaurent (Form)
open PackedLaurent.Form
def parameter : Form := atom (0,0,0,1) 1
def derivParam (x : Form) : Form := mul (atom (0,0,0,-1) 1) (logDiff paramExp x)
abbrev Lxyz := ℤ × ℤ × ℤ
abbrev Witness := ℕ × Lxyz × Bool × List ℤ
set_option maxHeartbeats 0 in
def witnesses : List Witness := [
 (1,(0,1,0),true,[1656,-1524,-2054,689,1374,517,-226,-309,-110,-13]),
 (1,(0,1,1),true,[432,-648,-324,586,178,-164,-64,2,2]),
 (2,(0,1,0),true,[111888,-150120,-191412,188110,223148,-56765,-154248,-37354,43810,27174,464,-3560,-1042,-93]),
 (2,(0,1,1),true,[33696,-74880,-16944,91976,21190,-44758,-28053,3223,11468,4224,-509,-553,-80]),
 (2,(0,1,2),true,[0,-3888,4536,4860,-4302,-3360,942,1068,174,-24,-6]),
 (2,(0,2,0),true,[10944,-20568,-10772,28674,6969,-12987,-4872,342,921,921,378,50]),
 (2,(0,2,1),true,[5472,-16800,4112,19808,-4474,-10918,-748,2420,974,146,8]),
 (2,(0,2,2),true,[0,-1296,1944,972,-1758,-534,492,192,-6,-6]),
 (2,(1,0,0),false,[271296,-257472,-515232,334912,462924,-120676,-215400,-10652,43864,11156,-2760,-1668,-276,-16]),
 (2,(1,1,0),false,[177120,-184608,-313944,244492,269824,-102285,-122830,6553,25236,3269,-2102,-669,-56]),
 (2,(1,1,0),true,[-10800,25560,-3300,-32834,15012,20299,-9484,-8403,1822,2021,204,-83,-14]),
 (2,(1,1,1),false,[109440,-120000,-187904,165232,153944,-76664,-67048,11112,13256,24,-1208,-184]),
 (2,(1,1,1),true,[0,11520,-15648,-16352,22032,11504,-10994,-4890,1964,940,-42,-34]),
 (2,(1,2,0),false,[5184,-6048,-6480,5736,4480,-1256,-1424,-232,32,8]),
 (2,(1,2,0),true,[-4176,4920,4492,-3386,-3434,-137,1201,604,-8,-65,-11]),
 (2,(1,2,1),false,[2592,-3024,-3240,2868,2240,-628,-712,-116,16,4]),
 (3,(0,1,0),true,[-1026432,-2906496,2847744,8448912,-416360,-9334160,-3835804,4106873,3519323,-207102,-1096465,-284979,118497,68995,3377,-4658,-1176,-89]),
 (3,(0,1,1),true,[-1589760,-1088640,4211712,3949216,-3056896,-4998008,-506720,2417318,1363730,-226696,-437994,-94456,38710,18664,682,-758,-104]),
 (3,(0,1,2),true,[-556416,244800,1182720,-9248,-1031448,-410220,321740,300492,36972,-53992,-26544,-1620,2068,636,60]),
 (3,(0,1,3),true,[-41472,38016,74304,-42432,-63296,9320,25732,4432,-3268,-1304,-68,32,4]),
 (3,(0,2,0),true,[-1067904,-193536,2535840,1521120,-2028616,-2221072,152126,1103870,466474,-96310,-144178,-40226,5174,5790,1340,108]),
 (3,(0,2,1),true,[-1022976,123264,2457024,585984,-2163936,-1315240,581580,809700,160000,-139380,-79296,-5156,6384,1884,164]),
 (3,(0,2,2),true,[-289152,211008,566528,-187936,-500824,-40684,196412,84460,-15940,-20956,-4364,900,492,56]),
 (3,(0,2,3),true,[-20736,24192,31104,-28992,-24400,10760,10176,-328,-1552,-264,32,8]),
 (3,(0,3,0),true,[-252288,179712,512064,-196688,-440984,22568,165248,30495,-15982,-3163,108,-727,-326,-37]),
 (3,(0,3,1),true,[-220032,194880,408896,-235648,-337848,66100,127792,12918,-12986,-3056,-612,-346,-58]),
 (3,(0,3,2),true,[-51840,60480,77760,-72480,-61000,26900,25440,-820,-3880,-660,80,20]),
 (3,(0,3,3),true,[-3456,5184,3456,-5984,-2072,2484,868,-344,-144,4,4]),
 (3,(1,0,0),false,[3960576,-7959168,-5800896,16411776,5522576,-15195496,-5304836,7515820,3667296,-1728224,-1358264,18568,212128,48968,-6052,-4116,-624,-32]),
 (3,(1,1,0),false,[2488320,-5294592,-3103488,10941696,2066432,-10157728,-1865584,5194368,1503824,-1384384,-630496,126848,112160,10080,-5808,-1536,-112]),
 (3,(1,1,0),true,[145152,-62208,-606528,144192,1097616,-96720,-1028636,-71828,524700,121704,-132240,-53568,9936,7848,780,-172,-28]),
 (3,(1,1,1),false,[1437696,-3241728,-1469952,6770560,246016,-6261808,-59232,3251536,310144,-947552,-203840,130720,45696,-4464,-3424,-368]),
 (3,(1,1,1),true,[82944,-34560,-366336,114240,677056,-161104,-623376,73996,315856,7744,-84752,-13544,9520,2544,-160,-68]),
 (3,(1,1,2),true,[0,0,9216,-21504,256,27392,-6976,-15040,3248,4304,-352,-544,-16,16]),
 (3,(1,2,0),false,[58752,-136512,-14112,171232,34312,-120484,-75990,50424,56640,-5424,-18348,-3288,1928,788,82]),
 (3,(2,1,0),true,[0,34560,-62208,-39744,97856,28688,-63504,-19644,18876,8100,-1668,-1236,-108,28,4]),
 (3,(2,1,1),true,[0,27648,-55296,-20736,82432,6464,-52096,-5296,16160,3248,-1984,-592,32,16]),
 (3,(2,1,2),true,[0,4608,-10752,128,13696,-3488,-7520,1624,2152,-176,-272,-8,8])
]
def lambda : Form := mul (mul parameter (pow (sub parameter (constant 4)) 2)) (sub parameter (constant 1))
def family : Form :=
 sub (mul (mul (sum [atom (1,0,0,0) 1,atom (-1,0,0,0) 1,parameter,constant (-3)])
   (sum [atom (0,1,0,0) 1,parameter,atom (0,-1,0,1) 1]))
   (sum [atom (0,0,1,0) 1,parameter,atom (0,0,-1,1) 1])) lambda
def thetaNumerator : ℕ → Form
 | 0 => scale (-1) lambda
 | k+1 =>
   let b := thetaNumerator k
   mul (sub (constant 4) parameter)
     (sub (mul (derivParam b) family) (scale (k+1 : ℤ) (mul b (derivParam family))))
def thetaTarget : Form := sum <| (List.ofFn fun j : Fin 7 => (List.ofFn fun k : Fin 4 =>
 let r := PeriodEquation.operator j k
 if r=0 then constant 0 else scale r (mul (mul (thetaNumerator k) (pow family (3-k.val)))
   (pow (sub parameter (constant 4)) (6-j.val))))).flatten
def sg (b : Bool) : ℤ := if b then -1 else 1
def flip (x y z : Bool) : Exp →+ Exp where
 toFun e := (sg x*e.1,sg y*e.2.1,sg z*e.2.2.1,
   e.2.2.2+(if y then e.2.1 else 0)+(if z then e.2.2.1 else 0))
 map_zero' := by simp
 map_add' e f := by
   rcases e with ⟨a,b,c,d⟩
   rcases f with ⟨e,f,g,h⟩
   cases y <;> cases z <;> simp [sg, Prod.ext_iff,mul_add] <;> ring
def swapYZ : Exp →+ Exp where
 toFun e := (e.1,e.2.2.1,e.2.1,e.2.2.2)
 map_zero' := rfl
 map_add' _ _ := rfl
def signs : List (Bool × Bool × Bool) :=
 [false,true].flatMap fun x => [false,true].flatMap fun y => [false,true].map fun z => (x,y,z)
def symSum (p : Form) : Form :=
 let r := sum (signs.map fun (x,y,z) => subst (flip x y z) p)
 add r (subst swapYZ r)
def equivariant (e : Lxyz) (i : Bool) : Form :=
 sum <| signs.map fun (x,y,z) => atom (flip x y z (e.1,e.2.1,e.2.2,0)) (sg (if i then y else x))
def column (k : ℕ) (e : Lxyz) (i : Bool) : Form :=
 let p := equivariant e i
 let deriv := logDiff (if i then yExp else xExp)
 let b := sub (mul (deriv p) family) (scale k (mul p (deriv family)))
 let v := if i || e.2.1 != e.2.2 then add b (subst swapYZ b) else b
 mul v (pow family (3-k))
def polynomialAt (p : Form) (cs : List ℤ) : Form :=
 cs.foldr (fun a s => add (constant a) (mul p s)) (constant 0)
def leftSide : Form := mul parameter (symSum thetaTarget)
def rightSide : Form := scale 2 (sum <| witnesses.map fun (k,e,i,cs) =>
 mul (polynomialAt (sub parameter (constant 3)) cs) (column k e i))
def difference : Form := sub leftSide rightSide
def bits : ℕ := 62
def checkOK : Bool := pack2 bits difference == 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma radius_bound : radius difference ≤ 4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma mass_bound : mass difference < ((2 : ℤ)^bits).natAbs := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma check : checkOK = true := by rfl
lemma identity : denotation leftSide = denotation rightSide := by
 have h : pack2 bits difference = 0 := eq_of_beq check
 rw [pack2_eq] at h
 have hz := zero_of_pack_zero _ (pow_ne_zero _ (by norm_num)) difference radius_bound mass_bound h
 have hr : (AddMonoidAlgebra.single 0 (-1) : A329105.CartierResidue.Laurent Exp) = -1 := by
   rw [AddMonoidAlgebra.single_neg]
   rfl
 change denotation leftSide + AddMonoidAlgebra.single 0 (-1) * denotation rightSide = 0 at hz
 rw [hr,neg_one_mul,← sub_eq_add_neg] at hz
 exact sub_eq_zero.mp hz
end A329105.PFCertificate
end
section
namespace A329105.LaurentDerivative
variable {R : Type*} [CommRing R]
noncomputable def euler (s : LaurentSeries R) : LaurentSeries R :=
 HahnSeries.ofSuppBddBelow (fun n => n • s.coeff n) ⟨s.order,fun n h => by
   exact le_of_not_gt (fun hl => h (by dsimp only; rw [HahnSeries.coeff_eq_zero_of_lt_order hl,smul_zero]))⟩
@[simp] lemma coeff_euler (s : LaurentSeries R) (n : ℤ) : (euler s).coeff n = n • s.coeff n := rfl
private lemma supp_euler (s : LaurentSeries R) : (euler s).support ⊆ s.support := by
 intro n hn
 contrapose! hn
 simp only [HahnSeries.mem_support,ne_eq,not_not] at hn ⊢
 simp [hn]
private noncomputable def eulerAdd : LaurentSeries R →+ LaurentSeries R where
 toFun := euler
 map_zero' := by ext1; funext n; simp only [coeff_euler,HahnSeries.coeff_zero,smul_zero]
 map_add' s t := by ext1; funext n; simp only [coeff_euler,HahnSeries.coeff_add,smul_add]
noncomputable def eulerDeriv [Algebra ℤ (LaurentSeries R)] : Derivation ℤ (LaurentSeries R) (LaurentSeries R) where
 toFun := eulerAdd
 map_add' := map_add eulerAdd
 map_smul' c s := by
   rw [Algebra.smul_def c s, eq_intCast (algebraMap ℤ (LaurentSeries R)) c, ← zsmul_eq_mul]
   exact map_zsmul eulerAdd c s
 map_one_eq_zero' := by
   ext1; funext n
   change (euler 1).coeff n = _
   simp only [coeff_euler,HahnSeries.coeff_zero,HahnSeries.coeff_one]
   split_ifs with h
   · subst n; simp
   · simp
 leibniz' s t := by
   change euler (s*t)=s*euler t+t*euler s
   rw [mul_comm t]
   ext1; funext n
   simp only [coeff_euler,HahnSeries.coeff_add',Pi.add_apply]
   rw [HahnSeries.coeff_mul,HahnSeries.coeff_mul_right' t.isPWO_support (supp_euler t),
     HahnSeries.coeff_mul_left' s.isPWO_support (supp_euler s),Finset.smul_sum,← Finset.sum_add_distrib]
   apply Finset.sum_congr rfl
   intro ij hij
   rw [← (Finset.mem_antidiagonal.mp hij).2.2]
   simp only [coeff_euler,add_smul,zsmul_eq_mul]
   ring
open scoped PowerSeries
variable [Algebra ℤ (LaurentSeries R)]
end A329105.LaurentDerivative
end
section
namespace A329105.CuspSeries
open AddMonoidAlgebra CartierResidue
open PackedLaurent (Form)
open PackedLaurent.Form PFCertificate
open SparseLaurent (Exp)
open scoped PowerSeries
abbrev Coeff := Laurent XYZ
abbrev Series := LaurentSeries Coeff
noncomputable def ins : Coeff⟦X⟧ →+* Series := HahnSeries.ofPowerSeries ℤ Coeff
noncomputable def logAdd (w : XYZ →+ ℤ) : Coeff →+ Coeff where
 toFun := logPoly w
 map_zero' := by ext; simp
 map_add' := logPoly_add w
lemma log_one (w : XYZ →+ ℤ) : logPoly w (1:Coeff)=0 := by
 change logPoly w (single 0 1)=0
 rw [logPoly_single,map_zero,zero_mul,single_zero]
private noncomputable def logSeriesAdd (w : XYZ →+ ℤ) : Series →+ Series where
 toFun s := s.map (logAdd w)
 map_zero' := by ext1; funext n; simp only [HahnSeries.map_coeff,HahnSeries.coeff_zero,map_zero]
 map_add' s t := by ext1; funext n; simp only [HahnSeries.map_coeff,HahnSeries.coeff_add,map_add]
noncomputable def logTorus (w : XYZ →+ ℤ) : Derivation ℤ Series Series where
 toFun := logSeriesAdd w
 map_add' := map_add (logSeriesAdd w)
 map_smul' c s := by
   change logSeriesAdd w ((algebraMap ℤ Series c)*s) = c • logSeriesAdd w s
   rw [eq_intCast (algebraMap ℤ Series) c,← zsmul_eq_mul,map_zsmul]
 map_one_eq_zero' := by
   ext1; funext n
   change ((1:Series).map (logAdd w)).coeff n = _
   simp only [HahnSeries.map_coeff,HahnSeries.coeff_zero,HahnSeries.coeff_one]
   split_ifs with h
   · exact log_one w
   · exact map_zero (logAdd w)
 leibniz' s t := by
   change (s*t).map (logAdd w) = s*t.map (logAdd w)+t*s.map (logAdd w)
   rw [mul_comm t]
   ext1; funext n
   simp only [HahnSeries.map_coeff,HahnSeries.coeff_add',Pi.add_apply]
   rw [HahnSeries.coeff_mul,HahnSeries.coeff_mul_right' t.isPWO_support,
     HahnSeries.coeff_mul_left' s.isPWO_support]
   · simp only [HahnSeries.map_coeff,map_sum,← Finset.sum_add_distrib]
     apply Finset.sum_congr rfl
     intro ij _
     exact (logPoly_mul w _ _).trans (add_comm _ _)
   all_goals exact Function.support_comp_subset (map_zero (logAdd w)) _
@[simp] lemma coeff_logTorus (w : XYZ →+ ℤ) (s : Series) (n : ℤ) :
   (logTorus w s).coeff n = logPoly w (s.coeff n) := rfl
noncomputable abbrev euler := LaurentDerivative.euler (R:=Coeff)
noncomputable abbrev eulerDeriv : Derivation ℤ Series Series := LaurentDerivative.eulerDeriv
@[simp] lemma coeff_euler (s : Series) (n : ℤ) : (euler s).coeff n = n • s.coeff n :=
 LaurentDerivative.coeff_euler s n
noncomputable def ctCoeff : Coeff →+ ℤ where
 toFun f := f.coeff 0
 map_zero' := rfl
 map_add' _ _ := rfl
noncomputable def ct : Series →+ LaurentSeries ℤ where
 toFun s := s.map ctCoeff
 map_zero' := by ext; rfl
 map_add' _ _ := by ext; rfl
@[simp] lemma coeff_ct (s : Series) (n : ℤ) : (ct s).coeff n = (s.coeff n).coeff 0 := rfl
@[simp] lemma ct_logTorus (w : XYZ →+ ℤ) (s : Series) : ct (logTorus w s)=0 := by
 ext1; funext n
 simp
noncomputable def t : Seriesˣ where
 val := HahnSeries.single 1 1
 inv := HahnSeries.single (-1) 1
 val_inv := by simp [HahnSeries.single_mul_single]
 inv_val := by simp [HahnSeries.single_mul_single]
@[simp] lemma ins_X : ins PowerSeries.X = (t:Series) := HahnSeries.ofPowerSeries_X ..
noncomputable def cPlus : Coeff⟦X⟧ := 1+4*PowerSeries.X
noncomputable def cMinus : Coeff⟦X⟧ := 1+3*PowerSeries.X
private lemma unit_cPlus : IsUnit cPlus := by
 rw [PowerSeries.isUnit_iff_constantCoeff]
 simp [cPlus]
noncomputable def cUnit : Seriesˣ := t⁻¹ * Units.map ins.toMonoidHom unit_cPlus.unit
@[simp] lemma val_cUnit : (cUnit:Series) = (↑t⁻¹:Series)*ins cPlus := by
 simp [cUnit,IsUnit.unit_spec]
private noncomputable def monomial : Multiplicative Exp →* Series where
 toFun e :=
   let x := Multiplicative.toAdd e
   HahnSeries.C (single (x.1,x.2.1,x.2.2.1) (1:ℤ)) * (↑(cUnit^x.2.2.2):Series)
 map_one' := by simp; rfl
 map_mul' e f := by
   change HahnSeries.C (single _ (1:ℤ)) * (↑(cUnit^((Multiplicative.toAdd e).2.2.2+(Multiplicative.toAdd f).2.2.2)):Series) = _
   rw [zpow_add,Units.val_mul]
   rw [show (single ((Multiplicative.toAdd (e*f)).1,(Multiplicative.toAdd (e*f)).2.1,(Multiplicative.toAdd (e*f)).2.2.1) (1:ℤ) : Coeff) =
     single ((Multiplicative.toAdd e).1,(Multiplicative.toAdd e).2.1,(Multiplicative.toAdd e).2.2.1) 1 *
     single ((Multiplicative.toAdd f).1,(Multiplicative.toAdd f).2.1,(Multiplicative.toAdd f).2.2.1) 1 by simp [single_mul_single]]
   rw [map_mul]
   change _ = (HahnSeries.C (single _ (1:ℤ)) * (↑(cUnit^((Multiplicative.toAdd e).2.2.2)):Series)) *
     (HahnSeries.C (single _ (1:ℤ)) * (↑(cUnit^((Multiplicative.toAdd f).2.2.2)):Series))
   ring
noncomputable def specialize : Laurent Exp →+* Series :=
 liftNCRingHom (Int.castRingHom Series) monomial (fun _ _ => Commute.all _ _)
noncomputable def value (f : Form) := specialize (denotation f)
@[simp] lemma atom_value (e : Exp) (n : ℤ) : value (atom e n) =
   (n:Series)* (HahnSeries.C (single (e.1,e.2.1,e.2.2.1) (1:ℤ)) * (↑(cUnit^e.2.2.2):Series)) := by
 simp [value,specialize,denotation,liftNCRingHom_single,monomial]
@[simp] lemma value_add (f g : Form) : value (Form.add f g) = value f+value g := map_add ..
@[simp] lemma value_mul (f g : Form) : value (Form.mul f g) = value f*value g := map_mul ..
private lemma origin_one : (single ((0,0,0):XYZ) (1:ℤ):Coeff)=1 := rfl
@[simp] lemma value_constant (n : ℤ) : value (constant n) = (n:Series) := by
 rw [constant,atom_value]
 simp [origin_one]
@[simp] lemma value_scale (n : ℤ) (f : Form) : value (scale n f) = (n:Series)*value f := by
 simp [scale]
@[simp] lemma value_sub (f g : Form) : value (PackedLaurent.Form.sub f g) = value f-value g := by
 simp only [PackedLaurent.Form.sub,value_add,value_scale,Int.cast_neg,Int.cast_one,sub_eq_add_neg]
 ring
@[simp] lemma value_pow (f : Form) (k : ℕ) : value (PackedLaurent.Form.pow f k) = value f^k := by
 induction k with
 | zero => simp [PackedLaurent.Form.pow]
 | succ k ih => simp [PackedLaurent.Form.pow,ih,pow_succ']
@[simp] lemma value_sum (fs : List Form) : value (PackedLaurent.Form.sum fs) = (fs.map value).sum := by
 induction fs with
 | nil => simp [PackedLaurent.Form.sum]
 | cons f fs ih =>
   change value (Form.add f (PackedLaurent.Form.sum fs)) = _
   rw [value_add,ih,List.map_cons,List.sum_cons]
@[simp] lemma value_parameter : value PFCertificate.parameter = (cUnit:Series) := by
 simp [PFCertificate.parameter,origin_one]
@[simp] lemma ins_C (r : Coeff) : ins (PowerSeries.C r) = HahnSeries.C r := HahnSeries.ofPowerSeries_C _
noncomputable def axis (v : XYZ) : Coeff := single v 1
noncomputable def PA : Coeff⟦X⟧ :=
 1+PowerSeries.X*(1+PowerSeries.C (axis (1,0,0))+PowerSeries.C (axis (-1,0,0)))
noncomputable def PB (v : XYZ) : Coeff⟦X⟧ :=
 cPlus+PowerSeries.X*PowerSeries.C (axis v)+cPlus*PowerSeries.C (axis (-v))
noncomputable def lambdaBar : Coeff⟦X⟧ := cPlus*cMinus
noncomputable def familyBar : Coeff⟦X⟧ :=
 PowerSeries.X*PA*PB (0,1,0)*PB (0,0,1)-lambdaBar
private lemma tc : (t:Series)*(cUnit:Series)=ins cPlus := by
 rw [val_cUnit,← mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,one_mul]
lemma tc4 : (t:Series)*((cUnit:Series)-4)=1 := by
 rw [mul_sub,tc,cPlus,map_add,map_mul,ins_X,map_one,map_ofNat]
 ring
private lemma tc1 : (t:Series)*((cUnit:Series)-1)=ins cMinus := by
 rw [mul_sub,tc]
 simp only [cPlus,cMinus,map_add,map_mul,ins_X,map_one,map_ofNat]
 ring
lemma scaled_lambda : (t:Series)^4*value PFCertificate.lambda = ins lambdaBar := by
 simp only [PFCertificate.lambda,value_mul,value_pow,value_sub,value_parameter,value_constant,Int.cast_ofNat]
 calc
   _ = ((t:Series)*(cUnit:Series))*((t:Series)*((cUnit:Series)-4))^2*
     ((t:Series)*((cUnit:Series)-1)) := by ring
   _ = _ := by rw [tc,tc4,tc1,one_pow,mul_one,lambdaBar,map_mul]
lemma scaled_family : (t:Series)^4*value PFCertificate.family = ins familyBar := by
 have hx : (t:Series)*(HahnSeries.C (axis (1,0,0))+HahnSeries.C (axis (-1,0,0))+
     (cUnit:Series)-3)=ins PA := by
   rw [mul_sub,mul_add,mul_add,tc]
   simp only [PA,map_add,map_mul,map_one,ins_X,ins_C,cPlus,map_ofNat]
   ring
 have hy (v : XYZ) : (t:Series)*(HahnSeries.C (axis v)+(cUnit:Series)+
     HahnSeries.C (axis (-v))*(cUnit:Series))=ins (PB v) := by
   rw [mul_add,mul_add,tc,show (t:Series)*(HahnSeries.C (axis (-v))*(cUnit:Series)) =
     ((t:Series)*(cUnit:Series))*HahnSeries.C (axis (-v)) by ring,tc]
   simp only [PB,map_add,map_mul,ins_X,ins_C]
   ring
 simp only [PFCertificate.family,value_sub,value_mul,value_sum,value_parameter,
   List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,atom_value,value_constant,Int.cast_one,
   Int.cast_neg,Int.cast_ofNat,zpow_zero,zpow_one,Units.val_one,one_mul,mul_one,add_zero]
 have hy₁ := hy (0,1,0)
 have hy₂ := hy (0,0,1)
 clear hy
 simp only [show -((0,1,0):XYZ) = (0,-1,0) by rfl,show -((0,0,1):XYZ) = (0,0,-1) by rfl,axis] at hx hy₁ hy₂
 rw [mul_sub,scaled_lambda,familyBar,map_sub,map_mul,map_mul,map_mul,ins_X, ← hx, ← hy₁, ← hy₂]
 ring
lemma constant_family : PowerSeries.constantCoeff familyBar = -1 := by
 simp [familyBar,lambdaBar,cPlus,cMinus]
private lemma unit_family : IsUnit familyBar := by
 rw [PowerSeries.isUnit_iff_constantCoeff,constant_family]
 simp
lemma value_family_isUnit : IsUnit (value PFCertificate.family) := by
 have h := unit_family.map ins
 rw [← scaled_family] at h
 exact isUnit_of_mul_isUnit_right h
noncomputable def psi : Coeff⟦X⟧ := -lambdaBar*(↑unit_family.unit⁻¹:Coeff⟦X⟧)
lemma psi_mul_family : psi*familyBar = -lambdaBar := by
 have h : (↑unit_family.unit⁻¹:Coeff⟦X⟧)*familyBar=1 := by
   calc
     _ = (↑unit_family.unit⁻¹:Coeff⟦X⟧)*(↑unit_family.unit:Coeff⟦X⟧) := congrArg _ unit_family.unit_spec.symm
     _ = 1 := by rw [← Units.val_mul,inv_mul_cancel,Units.val_one]
 rw [psi,mul_assoc,h,mul_one]
lemma psi_constant : PowerSeries.constantCoeff psi=1 := by
 have h := congrArg PowerSeries.constantCoeff psi_mul_family
 rw [map_mul,constant_family,map_neg] at h
 simpa [lambdaBar,cPlus,cMinus] using h
lemma psi_matches_certificate : ins psi * value PFCertificate.family = -value PFCertificate.lambda := by
 have he := congrArg ins psi_mul_family
 rw [map_mul,map_neg,← scaled_family,← scaled_lambda] at he
 apply (t^4).isUnit.mul_left_cancel
 push_cast
 linear_combination he
noncomputable def ctPS : Coeff⟦X⟧ →+ ℤ⟦X⟧ where
 toFun g := PowerSeries.mk fun n => (PowerSeries.coeff n g).coeff 0
 map_zero' := by apply PowerSeries.ext; intro n; simp
 map_add' g h := by
   apply PowerSeries.ext
   intro n
   simp only [PowerSeries.coeff_mk,map_add,coeff_add,Finsupp.add_apply]
@[simp] lemma coeff_ctPS (g : Coeff⟦X⟧) (n : ℕ) :
   PowerSeries.coeff n (ctPS g) = (PowerSeries.coeff n g).coeff 0 := by
 simp [ctPS]
noncomputable def period : ℤ⟦X⟧ := ctPS psi
lemma constant_period : PowerSeries.constantCoeff period=1 := by
 rw [← PowerSeries.coeff_zero_eq_constantCoeff,period,coeff_ctPS,
   PowerSeries.coeff_zero_eq_constantCoeff,psi_constant]
 simp
end A329105.CuspSeries
end
section
namespace A329105.CuspPrecision
end A329105.CuspPrecision
end
section
namespace A329105.CartierResidue
open AddMonoidAlgebra
variable {G : Type*} [AddCommGroup G]
@[simp] lemma act_sub_left (f g : Laurent G) (v : G → ℤ) (e : G) :
   act (f-g) v e = act f v e - act g v e := by
 have h := act_add (f-g) g v e
 rw [sub_add_cancel] at h
 omega
open scoped Pointwise
end A329105.CartierResidue
end
section
namespace A329105.CartierResidue
end A329105.CartierResidue
end
section
namespace A329105.CartierResidue
end A329105.CartierResidue
end
section
namespace A329105.CartierResidue
end A329105.CartierResidue
end
section
namespace A329105.CuspMomentCuts
noncomputable section
end
end A329105.CuspMomentCuts
end
section
namespace A329105.CuspFamilySupport
noncomputable section
end
end A329105.CuspFamilySupport
end
section
namespace A329105.CuspMomentConnection
noncomputable section
end
end A329105.CuspMomentConnection
end
section
namespace A329105.MomentPolynomials
open PowerSeries CuspSeries CuspPrecision CuspMomentCuts
open scoped PowerSeries
noncomputable section
abbrev ZP := Polynomial ℤ
abbrev LP := Polynomial Coeff
def ca : LP := 1+Polynomial.X*(1+Polynomial.C (axis (1,0,0))+Polynomial.C (axis (-1,0,0)))
def c4 : LP := 1+4*Polynomial.X
def cb (v : CartierResidue.XYZ) : LP := c4+Polynomial.X*Polynomial.C (axis v)+c4*Polynomial.C (axis (-v))
def ctPoly (f : LP) : ZP :=
 ⟨AddMonoidAlgebra.ofCoeff (f.toFinsupp.coeff.mapRange ctCoeff (map_zero ctCoeff))⟩
@[simp] lemma ctPoly_coeff (f : LP) (n : ℕ) : (ctPoly f).coeff n=ctCoeff (f.coeff n) := by
 rw [ctPoly,Polynomial.coeff_ofFinsupp]
 change (Finsupp.mapRange ctCoeff (map_zero ctCoeff) f.toFinsupp.coeff) n=ctCoeff (f.coeff n)
 rw [Finsupp.mapRange_apply,Polynomial.toFinsupp_apply]
end
end A329105.MomentPolynomials
end
section
namespace A329105.FiniteMomentEvaluation
open Polynomial CuspSeries MomentPolynomials ToricGraphMoment
noncomputable section
variable {R : Type*} [CommRing R]
abbrev Torus (R : Type*) [CommRing R] := LA R XYZ
abbrev scalar (R : Type*) [CommRing R] : R →+* Torus R := AddMonoidAlgebra.singleZeroRingHom
abbrev coeffMap (R : Type*) [CommRing R] : Coeff →+* Torus R := AddMonoidAlgebra.mapRingHom _ (Int.castRingHom R)
def evaluate (t : R) : LP →+* Torus R := Polynomial.eval₂RingHom (coeffMap R) (scalar R t)
private lemma ctPoly_add (f g : LP) : ctPoly (f+g)=ctPoly f+ctPoly g := by
 ext n
 simp only [ctPoly_coeff,Polynomial.coeff_add,map_add]
private lemma ctPoly_mono (k : ℕ) (u : Coeff) : ctPoly (monomial k u) = monomial k (ctCoeff u) := by
 ext n
 simp only [ctPoly_coeff,coeff_monomial]
 split_ifs <;> simp
lemma coeff_scal_mul (a : R) (F : Torus R) (e : XYZ) : (scalar R a*F).coeff e=a*F.coeff e := by
 change (AddMonoidAlgebra.single (0:XYZ) a*F).coeff e=_
 rw [AddMonoidAlgebra.coeff_single_mul_apply]
 simp
lemma coeff_at (t : R) (f : LP) : (evaluate t f).coeff 0=(ctPoly f).eval₂ (Int.castRingHom R) t := by
 induction f using Polynomial.induction_on' with
 | add f g hf hg => simp only [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,ctPoly_add,eval₂_add,hf,hg]
 | monomial n a =>
   rw [evaluate,Polynomial.coe_eval₂RingHom,eval₂_monomial,←map_pow,mul_comm,coeff_scal_mul,
     ctPoly_mono,eval₂_monomial,AddMonoidAlgebra.coeff_mapRingHom]
   change t^n*(Int.castRingHom R (a.coeff 0))=(Int.castRingHom R (a.coeff 0))*t^n
   exact mul_comm _ _
end
end A329105.FiniteMomentEvaluation
end
section
namespace A329105.DiagonalLaurent
noncomputable section
end
end A329105.DiagonalLaurent
end
section
namespace A329105.FixedToricSymmetries
noncomputable section
end
end A329105.FixedToricSymmetries
end
section
namespace A329105.GraphPolynomialData
noncomputable section
end
end A329105.GraphPolynomialData
end
section
namespace A329105.ConcreteGraphMoments
open BiquadraticCertificate BiquadraticCertificate.BiForm GraphPolynomialData
open ToricGraphMoment FiniteMomentEvaluation DiagonalLaurent AddMonoidAlgebra
open SparseLaurent (Exp)
noncomputable section
def exponent : Exp →+ XYZ where
 toFun e := (e.1,e.2.1,e.2.2.1)
 map_zero' := rfl
 map_add' _ _ := rfl
abbrev dropParam (R : Type*) [CommRing R] : LF R →+* Torus R := mapDomainRingHom R exponent
lemma drop_single {R : Type*} [CommRing R] (e : Exp) (c : R) :
   dropParam R (single e c)=single (exponent e) c := by
 change mapDomain exponent (single e c)=_
 rw [mapDomain_single]
variable {R : Type*} [CommRing R]
abbrev graphPart (r₃ r₅ : LF R) (h : BiForm) : Torus R := dropParam R (eval r₃ r₅ h)
end
end A329105.ConcreteGraphMoments
end
section
namespace A329105.CertificateTransfer
noncomputable section
end
end A329105.CertificateTransfer
end
section
namespace A329105.ProjectedCertificate
noncomputable section
end
end A329105.ProjectedCertificate
end
section
namespace A329105.SparseCheck
open PackedLaurent (Form)
open PackedLaurent.Form (denotation)
open SparseLaurent AddMonoidAlgebra
noncomputable section
private lemma eval_shift (t : Term) (xs : Data) :
   eval (xs.map (mulTerm t))=single t.1 t.2*eval xs := by
 induction xs with
 | nil => simp
 | cons _ xs ih => simp [mulTerm,single_mul_single,mul_add,ih]
private def convolution (a b : Data) : Data :=
 a.foldr (fun t rest => merge (b.map (mulTerm t)) rest) []
private lemma eval_convolution (a b : Data) : eval (convolution a b)=eval a*eval b := by
 induction a with
 | nil => simp [convolution]
 | cons t ts ih =>
   change eval (merge (b.map (mulTerm t)) (convolution ts b))=_
   rw [eval_merge,eval_shift,eval_cons,ih,add_mul]
def collect : Form → Data
 | .atom e a => if a=0 then [] else [(e,a)]
 | .add a b => merge (collect a) (collect b)
 | .mul a b => convolution (collect a) (collect b)
@[simp] lemma eval_collect (f : Form) : eval (collect f)=denotation f := by
 induction f with
 | atom e a => by_cases h : a=0 <;> simp [collect,denotation,h]
 | add a b ha hb => rw [collect,eval_merge,ha,hb,denotation]
 | mul a b ha hb => rw [collect,eval_convolution,ha,hb,denotation]
end
end A329105.SparseCheck
end
section
namespace A329073.Projection
noncomputable section
end
end A329073.Projection
end
section
namespace A329073.LaurentGraph
open A329105
open BiquadraticCertificate BiquadraticCertificate.BiForm ConcreteGraphMoments
open ToricGraphMoment FiniteMomentEvaluation AddMonoidAlgebra
open IntegralTransform (castForm)
open SparseLaurent (Exp)
open CartierResidue (induction_single_add logPolyOver_single logPolyOver_add)
open GraphData
noncomputable section
abbrev Form := PackedLaurent.Form
def mul5 (a b : BiForm) : BiForm :=
 ⟨Pair.add (Pair.mul 3 a.re b.re) (Pair.smul 5 (Pair.mul 3 a.im b.im)),
   Pair.add (Pair.mul 3 a.re b.im) (Pair.mul 3 a.im b.re)⟩
variable {R : Type*} [CommRing R]
@[simp] lemma eval_mul5 (r₃ r₅ : LF R) (h₃ : r₃^2=3) (h₅ : r₅^2=5) (a b : BiForm) :
   eval r₃ r₅ (mul5 a b)=eval r₃ r₅ a*eval r₃ r₅ b := by
 have h3 : r₃^2=((3:ℤ):LF R) := by simpa only [Int.cast_ofNat] using h₃
 simp only [mul5,eval,Pair.eval_add,Pair.eval_smul,Pair.eval_mul r₃ 3 h3,Int.cast_ofNat]
 linear_combination -(Pair.eval r₃ a.im*Pair.eval r₃ b.im)*h₅
def mono (a b c n : ℤ) := atom (a,b,c,0) n 0 0 0
def XForm := sum [mono 1 0 0 1,mono 0 0 0 (-4),mono (-1) 0 0 1]
def BForm (y : Bool) := if y then sum [mono 0 1 0 1,mono 0 0 0 (-1),mono 0 (-1) 0 (-1)]
 else sum [mono 0 0 1 1,mono 0 0 0 (-1),mono 0 0 (-1) (-1)]
def FForm : BiForm := sub (mul5 (mul5 XForm (BForm true)) (BForm false)) (mono 0 0 0 50)
def dxForm (w : XYZ →+ ℤ) (e : XYZ) : BiForm :=
 let m := mono e.1 e.2.1 e.2.2 1
 let w' := w.comp exponent
 sub (mul5 FForm (logDiff w' m)) (mul5 m (logDiff w' FForm))
private lemma log_single {G : Type*} [AddCommGroup G] (w : G →+ ℤ) (e : G) (a : R) :
   logDer w (single e a)=single e ((w e:R)*a) := logPolyOver_single w e a
private lemma cast_log (w : Exp →+ ℤ) (f : Form) :
   castForm R (PackedLaurent.Form.logDiff w f)=logDer w (castForm R f) := by
 induction f with
 | atom e a => simp only [PackedLaurent.Form.logDiff,IntegralTransform.cast_atom,Int.cast_mul,log_single]
 | add a b ha hb => simp only [PackedLaurent.Form.logDiff,IntegralTransform.cast_add,map_add,ha,hb]
 | mul a b ha hb =>
   simp only [PackedLaurent.Form.logDiff,IntegralTransform.cast_add,IntegralTransform.cast_mul,ha,hb,Derivation.leibniz,smul_eq_mul]
   ring
private lemma drop_log (w : XYZ →+ ℤ) (a : LF R) :
   dropParam R (logDer (w.comp exponent) a)=logDer w (dropParam R a) := by
 induction a using induction_single_add with
 | hs e c => rw [log_single,drop_single,drop_single,log_single]; rfl
 | ha a b ha hb => simp only [map_add,ha,hb]
abbrev value (x y : R) (a : BiForm) : Torus R := graphPart (singleZeroRingHom x) (singleZeroRingHom y) a
private lemma root_sq (x : R) (n : ℕ) (h : x^2=(n:R)) : ((singleZeroRingHom : R →+* LF R) x)^2=(n:LF R) := by
 rw [← map_pow,h,map_natCast]
variable (x y : R)
@[simp] lemma value_atom (e : Exp) (n : ℤ) : value x y (atom e n 0 0 0) = single (exponent e) (n:R) := by
 simp only [value,graphPart,eval,Pair.eval,atom,IntegralTransform.cast_atom,
   Int.cast_zero,single_zero,mul_zero,add_zero,drop_single]
@[simp] lemma value_add (a b : BiForm) : value x y (add a b)=value x y a+value x y b := by simp only [value,graphPart,eval_add,map_add]
@[simp] lemma value_sub (a b : BiForm) : value x y (sub a b)=value x y a-value x y b := by simp only [value,graphPart,eval_sub,map_sub]
@[simp] lemma value_mul5 (hx : x^2=3) (hy : y^2=5) (a b : BiForm) : value x y (mul5 a b)=value x y a*value x y b := by
 have h₃ : ((singleZeroRingHom : R →+* LF R) x)^2=3 := root_sq x 3 hx
 have h₅ : ((singleZeroRingHom : R →+* LF R) y)^2=5 := root_sq y 5 hy
 simp only [value,graphPart,eval_mul5 _ _ h₃ h₅,map_mul]
@[simp] lemma value_scale (n : ℤ) (a : BiForm) : value x y (scale n a)=(n:Torus R)*value x y a := by
 simp only [value,graphPart,eval_scale,map_mul,map_intCast]
@[simp] lemma value_sum (l : List BiForm) : value x y (sum l)=(l.map (value x y)).sum := by
 induction l with
 | nil => simp [sum,value,graphPart,eval_zero]
 | cons a l ih => change value x y (add a (sum l))=value x y a+(l.map (value x y)).sum; rw [value_add,ih]
@[simp] lemma value_log (w : XYZ →+ ℤ) (a : BiForm) :
   value x y (logDiff (w.comp exponent) a)=logDer w (value x y a) := by
 unfold value graphPart
 rw [← drop_log]
 have hs (r : R) : logDer (w.comp exponent) ((singleZeroRingHom : R →+* LF R) r)=0 := by
   change logDer (w.comp exponent) (single 0 r)=0
   rw [log_single,map_zero,Int.cast_zero,zero_mul,single_zero]
 apply congrArg (dropParam R)
 simp only [logDiff,mapForm,eval,Pair.eval,cast_log,map_add,
   Derivation.leibniz,smul_eq_mul,hs,mul_zero,add_zero]
def XPoly : Torus R := single (1,0,0) 1-4+single (-1,0,0) 1
def BPoly (y : Bool) : Torus R := if y then single (0,1,0) 1-1-single (0,-1,0) 1
 else single (0,0,1) 1-1-single (0,0,-1) 1
def FL : Torus R := XPoly*BPoly true*BPoly false-50
lemma mono_zero (n : ℤ) : (single (0:XYZ) (n:R):Torus R)=(n:Torus R) := by
 change scalar R (n:R)=(n:Torus R)
 exact map_intCast _ _
lemma mono_mul (e : XYZ) (n : ℤ) : (single e (n:R):Torus R)=(n:Torus R)*single e 1 := by
 rw [←map_intCast (scalar R) n]
 change single e (n:R)=single 0 (n:R)*single e 1
 rw [single_mul_single,zero_add,mul_one]
@[simp] lemma F_eval (hx : x^2=3) (hy : y^2=5) : value x y FForm=(FL:Torus R) := by
 simp only [FForm,XForm,BForm,FL,XPoly,BPoly,if_true,Bool.false_eq_true,if_false,value_sum,value_add,value_sub,
   value_mul5 x y hx hy,value_scale,mono,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
   add_zero,value_atom,exponent,AddMonoidHom.coe_mk,ZeroHom.coe_mk,mono_zero,Int.cast_one]
 rw [mono_mul (0,-1,0) (-1),mono_mul (0,0,-1) (-1)]
 rw [show (single (0,0,0) ((-4:ℤ):R):Torus R)=(-4:ℤ) from mono_zero (-4),
     show (single (0,0,0) ((-1:ℤ):R):Torus R)=(-1:ℤ) from mono_zero (-1),
     show (single (0,0,0) ((50:ℤ):R):Torus R)=(50:ℤ) from mono_zero 50]
 push_cast
 ring
def EForm (y : Bool) : BiForm := if y then add (mono 0 0 0 1) (mono 0 (-1) 0 1)
 else add (mono 0 0 0 1) (mono 0 0 (-1) 1)
def TForm : BiForm := add (add (mul5 (BForm true) (BForm false))
 (mul5 XForm (add (mul5 (EForm true) (BForm false)) (mul5 (BForm true) (EForm false))))) (mono 0 0 0 95)
def WForm : BiForm := add (scale 10 TForm) (scale 17 FForm)
def UForm : BiForm := add (scale 27 FForm) (mono 0 0 0 2000)
@[simp] lemma value_mono (a b c n : ℤ) : value x y (mono a b c n)=single (a,b,c) (n:R) := by
 rw [mono,value_atom]; rfl
@[simp] lemma value_const (a b c d : ℤ) : value x y (const a b c d)=scalar R ((a:R)+x*(b:R)+y*((c:R)+x*(d:R))) := by
 change dropParam R (eval (singleZeroRingHom x) (singleZeroRingHom y) (atom 0 a b c d)) = _
 simp only [eval,Pair.eval,atom,IntegralTransform.cast_atom]
 change dropParam R ((single (0:Exp) (a:R))+single 0 x*single 0 (b:R)+single 0 y*(single 0 (c:R)+single 0 x*single 0 (d:R))) = _
 simp only [map_add,map_mul,drop_single]
 rfl
@[simp] lemma dx_eval (hx : x^2=3) (hy : y^2=5) (w : XYZ →+ ℤ) (e : XYZ) :
   value x y (dxForm w e)=FL*logDer w (single e 1)-single e 1*logDer w (FL:Torus R) := by
 rcases e with ⟨i,j,k⟩
 simp only [dxForm,value_sub,value_mul5 x y hx hy,value_log,F_eval x y hx hy,value_mono,Int.cast_one]
def check (h : BiForm) : Bool :=
 (SparseCheck.collect h.re.re).isEmpty && (SparseCheck.collect h.re.im).isEmpty &&
 (SparseCheck.collect h.im.re).isEmpty && (SparseCheck.collect h.im.im).isEmpty
private lemma checked_component (f : Form) (h : (SparseCheck.collect f).isEmpty=true) : evalF (R:=R) f=0 := by
 have hz : SparseCheck.collect f=[] := List.isEmpty_iff.mp h
 have h0 := SparseCheck.eval_collect f
 rw [hz,SparseLaurent.eval_nil] at h0
 simp [evalF,←h0]
lemma checked (h : BiForm) (hh : check h=true) : value x y h=0 := by
 simp only [check,Bool.and_eq_true] at hh
 simp only [value,graphPart,eval,Pair.eval,checked_component _ hh.1.1.1,checked_component _ hh.1.1.2,
   checked_component _ hh.1.2,checked_component _ hh.2,map_zero,add_zero,mul_zero]
end
end A329073.LaurentGraph
end
section
namespace A329073.H3
open AddMonoidAlgebra A329105 A329105.ToricGraphMoment A329073.LaurentGraph
abbrev Tor := AddMonoidAlgebra ℝ (ℤ × ℤ × ℤ)
def ex : ℤ →+ ℤ × ℤ × ℤ := AddMonoidHom.inl ℤ (ℤ × ℤ)
def ey : ℤ →+ ℤ × ℤ × ℤ := (AddMonoidHom.inr ℤ (ℤ × ℤ)).comp (AddMonoidHom.inl ℤ ℤ)
def ez : ℤ →+ ℤ × ℤ × ℤ := (AddMonoidHom.inr ℤ (ℤ × ℤ)).comp (AddMonoidHom.inr ℤ ℤ)
noncomputable def ι (e : ℤ →+ ℤ × ℤ × ℤ) : Lau ℝ →+* Tor := mapDomainRingHom ℝ e
lemma ι_single (e : ℤ →+ ℤ × ℤ × ℤ) (n : ℤ) (r : ℝ) : ι e (single n r) = single (e n) r := by
 rw [ι, mapDomainRingHom_apply, mapDomain_single]
lemma tor_add (x y : Tor) (e : ℤ × ℤ × ℤ) : (x + y).coeff e = x.coeff e + y.coeff e := by
 rw [coeff_add]; rfl
lemma ct_three (f g h : Lau ℝ) : (ι ex f * ι ey g * ι ez h).coeff 0 = f.coeff 0 * g.coeff 0 * h.coeff 0 := by
 classical
 induction f using CartierResidue.induction_single_add with
 | ha f1 f2 i1 i2 => simp only [map_add, add_mul, tor_add, i1, i2, ct_add]
 | hs a r =>
   induction g using CartierResidue.induction_single_add with
   | ha g1 g2 i1 i2 => simp only [map_add, add_mul, mul_add, tor_add, i1, i2, ct_add]
   | hs b s =>
     induction h using CartierResidue.induction_single_add with
     | ha h1 h2 i1 i2 => simp only [map_add, mul_add, tor_add, i1, i2, ct_add]
     | hs c t =>
       simp only [ι_single, single_mul_single, coeff_single_apply]
       by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> simp [ha, hb, hc, ex, ey, ez]
lemma N_ι (e : ℤ →+ ℤ × ℤ × ℤ) (f : Lau ℝ) : N (ι e f) ≤ N f := by
 induction f using AddMonoidAlgebra.induction with
 | zero => simp [N_zero]
 | single_add m r x hm _ ih =>
   rw [map_add, ι_single, N_single_add m r x hm]
   exact (N_add _ _).trans (by rw [N_single]; linarith)
noncomputable def Xl : Lau ℝ := tri (-4) 1
noncomputable def Yl : Lau ℝ := tri (-1) (-1)
noncomputable def Bl : Lau ℝ := 1 + single (-1) 1
private lemma const_tor (r : ℝ) : (single (0 : ℤ × ℤ × ℤ) r : Tor) = singleZeroRingHom r := rfl
lemma XPoly_eq : (XPoly : Tor) = ι ex Xl := by
 rw [Xl, tri, map_add, map_add, ι_single, ι_single, ι_single, XPoly]
 have h0 : ex 0 = 0 := map_zero ex
 rw [h0, const_tor, map_neg, map_ofNat (singleZeroRingHom : ℝ →+* Tor) 4, show ex 1 = (1,0,0) from rfl, show ex (-1) = (-1,0,0) from rfl]
 abel
lemma BPoly_true_eq : (BPoly true : Tor) = ι ey Yl := by
 rw [Yl, tri, map_add, map_add, ι_single, ι_single, ι_single, BPoly, if_pos rfl]
 have h0 : ey 0 = 0 := map_zero ey
 rw [h0, const_tor, map_neg, map_one (singleZeroRingHom : ℝ →+* Tor), single_neg, show ey 1 = (0,1,0) from rfl, show ey (-1) = (0,-1,0) from rfl]
 abel
lemma BPoly_false_eq : (BPoly false : Tor) = ι ez Yl := by
 rw [Yl, tri, map_add, map_add, ι_single, ι_single, ι_single, BPoly, if_neg (by decide)]
 have h0 : ez 0 = 0 := map_zero ez
 rw [h0, const_tor, map_neg, map_one (singleZeroRingHom : ℝ →+* Tor), single_neg, show ez 1 = (0,0,1) from rfl, show ez (-1) = (0,0,-1) from rfl]
 abel
lemma Lam_eq : (FL : Tor) + 50 = ι ex Xl * ι ey Yl * ι ez Yl := by
 rw [FL, ← XPoly_eq, ← BPoly_true_eq, ← BPoly_false_eq]; ring
noncomputable def mom (k : ℕ) (P : Tor) : ℝ := (((FL : Tor) + 50) ^ k * P).coeff 0
lemma mom_add (k : ℕ) (P Q : Tor) : mom k (P + Q) = mom k P + mom k Q := by
 simp only [mom, mul_add, tor_add]
lemma mom_smul (k : ℕ) (r : ℝ) (P : Tor) : mom k (singleZeroRingHom r * P) = r * mom k P := by
 rw [mom, mom, mul_left_comm]
 exact coeff_single_zero_mul _ r 0
lemma mom_sub (k : ℕ) (P Q : Tor) : mom k (P - Q) = mom k P - mom k Q := by
 have := mom_add k (P - Q) Q
 rw [sub_add_cancel] at this; linarith
lemma mom_intCast (k : ℕ) (n : ℤ) (P : Tor) : mom k ((n : Tor) * P) = n * mom k P := by
 rw [← map_intCast (singleZeroRingHom : ℝ →+* Tor), mom_smul]
lemma mom_one (k : ℕ) : mom k 1 = ck k (-4 : ℝ) := by
 rw [mom, mul_one, Lam_eq, mul_pow, mul_pow, ← map_pow, ← map_pow, ← map_pow, ct_three, Xl, Yl,
   ct_tri, ct_tri, ck, show (-4 : ℝ) + 3 = -1 by norm_num]
 ring
lemma mom_FL (k : ℕ) : mom k FL = ck (k + 1) (-4 : ℝ) - 50 * ck k (-4 : ℝ) := by
 have h : (FL : Tor) = ((FL : Tor) + 50) - singleZeroRingHom (50:ℝ) * 1 := by
   rw [mul_one, map_ofNat (singleZeroRingHom : ℝ →+* Tor) 50]; ring
 rw [h, mom_sub, mom_smul, ← mom_one, ← mom_one]
 simp only [mom, mul_one, pow_succ]
noncomputable def Vd : Tor :=
 ι ey Yl * ι ez Yl + ι ex Xl * (ι ey Bl * ι ez Yl + ι ey Yl * ι ez Bl)
lemma mom_Vd (k : ℕ) : mom k Vd = T k (-4 : ℝ) 1 * T (k + 1) (-1 : ℝ) (-1) ^ 2 +
   2 * T (k + 1) (-4 : ℝ) 1 * (Yl ^ k * Bl).coeff 0 * T (k + 1) (-1 : ℝ) (-1) := by
 have h : ((FL : Tor) + 50) ^ k * Vd = ι ex (Xl ^ k) * ι ey (Yl ^ (k + 1)) * ι ez (Yl ^ (k + 1)) +
     ι ex (Xl ^ (k + 1)) * ι ey (Yl ^ k * Bl) * ι ez (Yl ^ (k + 1)) +
     ι ex (Xl ^ (k + 1)) * ι ey (Yl ^ (k + 1)) * ι ez (Yl ^ k * Bl) := by
   rw [Lam_eq, Vd]; simp only [map_mul, map_pow]; ring
 rw [mom, h, tor_add, tor_add, ct_three, ct_three, ct_three, Xl, Yl, ct_tri, ct_tri, ct_tri]
 ring
private lemma hX (n : ℕ) (a : ℝ) : HasDerivAt (fun a : ℝ => T n a 1) (n * T (n - 1) a 1) a := by
 have h := hasDerivAt_ct (single 1 1 + single (-1) 1) 1 n 1 a
 have e (a : ℝ) : (single 1 1 + single (-1) 1 + single 0 a : Lau ℝ) = tri a 1 := by
   rw [tri]; abel
 simp only [mul_one, e, ct_tri] at h
 exact h
private lemma hY (n : ℕ) (c : ℝ) : HasDerivAt (fun c : ℝ => T n c c) ((n : ℝ) * (tri c c ^ (n - 1) * Bl).coeff 0) c := by
 have h := hasDerivAt_ct (single 1 1) Bl n 1 c
 have e (c : ℝ) : (single 1 1 + single 0 c * Bl : Lau ℝ) = tri c c := by
   rw [tri, Bl, mul_add, mul_one, single_mul_single, zero_add, mul_one]; abel
 simp only [e, mul_one, ct_tri] at h
 exact h
lemma hasDerivAt_ck (n : ℕ) : HasDerivAt (fun a : ℝ => ck n a)
   (n * T (n - 1) (-4 : ℝ) 1 * T n (-1 : ℝ) (-1) ^ 2 +
     T n (-4 : ℝ) 1 * (2 * T n (-1 : ℝ) (-1) * ((n : ℝ) * (Yl ^ (n - 1) * Bl).coeff 0))) (-4) := by
 have h1 := hX n (-4)
 have h2 := ((hY n (-4 + 3)).comp (-4 : ℝ) ((hasDerivAt_id (-4 : ℝ)).add_const 3)).pow 2
 have h : HasDerivAt (fun a : ℝ => ck n a) _ (-4) := h1.mul h2
 refine h.congr_deriv ?_
 symm
 simp only [Yl, id, Function.comp, show (-4 : ℝ) + 3 = -1 by norm_num, Nat.cast_ofNat, mul_one, pow_one,
   show (2 - 1 : ℕ) = 1 from rfl]
 try ring
lemma dck_succ (k : ℕ) : dck (k + 1) = (k + 1) * mom k Vd := by
 rw [dck, (hasDerivAt_ck (k + 1)).deriv, mom_Vd, Nat.add_sub_cancel]
 push_cast; ring
lemma dck_zero : dck 0 = 0 := by
 rw [dck, (hasDerivAt_ck 0).deriv]; simp
lemma N_Lam_pow (k : ℕ) : N ((((FL : Tor) + 50)) ^ k) ≤ 9 * 42 ^ k := by
 rw [Lam_eq, mul_pow, mul_pow, ← map_pow, ← map_pow, ← map_pow]
 have hX : N (Xl ^ k) ≤ 6 ^ k := (N_pow _ k).trans (pow_le_pow_left₀ (N_nonneg _)
   ((N_tri _ _).trans (by simp only [Real.norm_eq_abs]; norm_num)) k)
 have hY : N (Yl ^ k) ^ 2 ≤ 3 ^ 2 * 7 ^ k :=
   N_pow_sq Yl 3 7 ((N_tri _ _).trans (by simp only [Real.norm_eq_abs]; norm_num))
     ((N_sq_tri _).trans (by simp only [Real.norm_eq_abs]; norm_num)) (by norm_num)
     (by norm_num) k
 have hYn := N_nonneg (Yl ^ k)
 calc N (ι ex (Xl ^ k) * ι ey (Yl ^ k) * ι ez (Yl ^ k))
     ≤ N (ι ex (Xl ^ k)) * N (ι ey (Yl ^ k)) * N (ι ez (Yl ^ k)) :=
       (N_mul _ _).trans (mul_le_mul_of_nonneg_right (N_mul _ _) (N_nonneg _))
   _ ≤ N (Xl ^ k) * N (Yl ^ k) * N (Yl ^ k) :=
       mul_le_mul (mul_le_mul (N_ι _ _) (N_ι _ _) (N_nonneg _) (N_nonneg _)) (N_ι _ _) (N_nonneg _)
         (mul_nonneg (N_nonneg _) (N_nonneg _))
   _ = N (Xl ^ k) * N (Yl ^ k) ^ 2 := by ring
   _ ≤ 6 ^ k * (3 ^ 2 * 7 ^ k) := mul_le_mul hX hY (by positivity) (by positivity)
   _ = 9 * 42 ^ k := by rw [show (42:ℝ) = 6 * 7 by norm_num, mul_pow]; ring
lemma mom_le (k : ℕ) (P : Tor) : |mom k P| ≤ 9 * 42 ^ k * N P := by
 rw [mom, ← Real.norm_eq_abs]
 exact (coeff_le_N _ _).trans ((N_mul _ _).trans (mul_le_mul_of_nonneg_right (N_Lam_pow k) (N_nonneg _)))
end A329073.H3
end
section
namespace A329073.H3
open AddMonoidAlgebra A329105 A329105.ToricGraphMoment A329073.LaurentGraph
noncomputable def wt (k : ℕ) : ℝ := ((k : ℝ) + 1) / 50 ^ (k + 2)
lemma summable_lin_geom : Summable (fun k : ℕ => ((k : ℝ) + 1) * (21 / 25 : ℝ) ^ k) := by
 have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := (21 / 25 : ℝ)) (by norm_num [abs_of_pos])
 have h2 := summable_geometric_of_lt_one (r := (21 / 25 : ℝ)) (by norm_num) (by norm_num)
 refine (h1.add h2).congr fun k => ?_
 ring
lemma summable_of_bound (f : ℕ → ℝ) (C : ℝ) (h : ∀ k, |f k| ≤ C * (((k : ℝ) + 1) * (42 / 50 : ℝ) ^ k)) :
   Summable f := by
 refine Summable.of_norm_bounded (summable_lin_geom.mul_left C) fun k => ?_
 rw [Real.norm_eq_abs]; convert h k using 3; norm_num
lemma summable_wt (P : Tor) : Summable (fun k => wt k * mom k P) := by
 refine summable_of_bound _ (9 * N P / 2500) fun k => ?_
 rw [abs_mul, wt, abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ (k:ℝ) + 1),
   abs_of_pos (by positivity : (0:ℝ) < 50 ^ (k + 2))]
 have hm := mom_le k P
 have hN := N_nonneg P
 rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
 calc ((k:ℝ) + 1) * |mom k P| ≤ ((k:ℝ) + 1) * (9 * 42 ^ k * N P) :=
       mul_le_mul_of_nonneg_left hm (by positivity)
   _ = 9 * N P / 2500 * (((k:ℝ) + 1) * (42 / 50) ^ k) * 50 ^ (k + 2) := by
       rw [div_pow, pow_add]; field_simp; try ring
private lemma ct_sub (x y : Tor) : (x - y).coeff 0 = x.coeff 0 - y.coeff 0 := by
 rw [sub_eq_add_neg, tor_add, show (-y).coeff 0 = -y.coeff 0 from rfl, ← sub_eq_add_neg]
private lemma ct_C (r : ℝ) (x : Tor) : (singleZeroRingHom r * x).coeff 0 = r * x.coeff 0 :=
 coeff_single_zero_mul x r 0
private lemma ct_logDer (w : (ℤ × ℤ × ℤ) →+ ℤ) (x : Tor) : (logDer w x).coeff 0 = 0 := by
 rw [logDer_coeff, map_zero, Int.cast_zero, zero_mul]
lemma exact_step (w : (ℤ × ℤ × ℤ) →+ ℤ) (M : Tor) (k : ℕ) :
   ((k : ℝ) + 1) * mom k (FL * logDer w M - M * logDer w FL) =
     ((k : ℝ) + 2) * mom (k + 1) (logDer w M) - 50 * (((k : ℝ) + 1) * mom k (logDer w M)) := by
 set L : Tor := (FL : Tor) + 50 with hL
 have hFL : (FL : Tor) = L - singleZeroRingHom (50:ℝ) := by
   rw [hL, map_ofNat (singleZeroRingHom : ℝ →+* Tor) 50]; ring
 have h50 : logDer w (singleZeroRingHom (50:ℝ) : Tor) = 0 := by
   rw [show (singleZeroRingHom (50:ℝ) : Tor) = ((50:ℕ) : Tor) by
     rw [map_ofNat (singleZeroRingHom : ℝ →+* Tor) 50]; norm_cast]
   exact (logDer w).map_natCast 50
 have hθ : logDer w (FL : Tor) = logDer w L := by rw [hFL, map_sub, h50, sub_zero]
 have hp : logDer w (L ^ (k + 1)) = singleZeroRingHom ((k:ℝ) + 1) * (L ^ k * logDer w L) := by
   rw [Derivation.leibniz_pow, Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul,
     ← map_natCast (singleZeroRingHom : ℝ →+* Tor) (k + 1)]
   push_cast
   try ring
 have hl : logDer w (L ^ (k + 1) * M) = L ^ (k + 1) * logDer w M + M * logDer w (L ^ (k + 1)) := by
   rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
 have A1 : mom k (FL * logDer w M) = mom (k + 1) (logDer w M) - 50 * mom k (logDer w M) := by
   simp only [mom, ← hL]
   rw [hFL, show L ^ k * ((L - singleZeroRingHom 50) * logDer w M) =
     L ^ (k + 1) * logDer w M - singleZeroRingHom (50:ℝ) * (L ^ k * logDer w M) by ring, ct_sub, ct_C]
 have A2 : ((k : ℝ) + 1) * mom k (M * logDer w FL) = -mom (k + 1) (logDer w M) := by
   simp only [mom, ← hL]
   rw [← ct_C, hθ, show singleZeroRingHom ((k:ℝ) + 1) * (L ^ k * (M * logDer w L)) =
     logDer w (L ^ (k + 1) * M) - L ^ (k + 1) * logDer w M by rw [hl, hp]; ring, ct_sub, ct_logDer, zero_sub]
 rw [mom_sub, mul_sub, A2, A1]; ring
lemma exact_sum (w : (ℤ × ℤ × ℤ) →+ ℤ) (M : Tor) :
   HasSum (fun k => wt k * mom k (FL * logDer w M - M * logDer w FL)) 0 := by
 have hg : Summable (fun k : ℕ => ((k : ℝ) + 1) * mom k (logDer w M) / 50 ^ (k + 1)) := by
   refine summable_of_bound _ (9 * N (logDer w M) / 50) fun k => ?_
   rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (k:ℝ) + 1),
     abs_of_pos (by positivity : (0:ℝ) < 50 ^ (k + 1)), div_le_iff₀ (by positivity)]
   have hm := mom_le k (logDer w M)
   have hN := N_nonneg (logDer w M)
   calc ((k:ℝ) + 1) * |mom k (logDer w M)| ≤ ((k:ℝ) + 1) * (9 * 42 ^ k * N (logDer w M)) :=
         mul_le_mul_of_nonneg_left hm (by positivity)
     _ = 9 * N (logDer w M) / 50 * (((k:ℝ) + 1) * (42 / 50) ^ k) * 50 ^ (k + 1) := by
         rw [div_pow, pow_succ]; field_simp; try ring
 have hterm : (fun k => wt k * mom k (FL * logDer w M - M * logDer w FL)) = fun k : ℕ =>
     ((((k + 1 : ℕ) : ℝ) + 1) * mom (k + 1) (logDer w M) / 50 ^ (k + 1 + 1)) -
       (((k : ℝ) + 1) * mom k (logDer w M) / 50 ^ (k + 1)) := by
   funext k
   have := exact_step w M k
   rw [wt, div_mul_eq_mul_div, this]
   push_cast
   rw [show k + 2 = k + 1 + 1 by ring, pow_succ (50:ℝ) (k + 1)]
   field_simp
   try ring
 have h0 : ((((0 : ℕ) : ℝ) + 1) * mom 0 (logDer w M) / 50 ^ (0 + 1)) = 0 := by
   rw [mom, pow_zero, one_mul]
   simp [logDer_coeff]
 have hs := hg.hasSum
 have h1 := (hasSum_nat_add_iff' 1).mpr hs
 simp only [Finset.range_one, Finset.sum_singleton, h0, sub_zero] at h1
 rw [hterm]
 convert h1.sub hs using 1
 all_goals first | rfl | ring | (funext k; ring)
end A329073.H3
end
section
namespace A329073.LaurentSymmetry
noncomputable section
end
end A329073.LaurentSymmetry
end
section
namespace A329073.ProjectedGraphData
open A329105.BiquadraticCertificate A329105.BiquadraticCertificate.BiForm
def rawGraph : BiForm := sum [
 atom (-1,-1,-1,0) (-2640) 80 (-432) (-336),
 atom (-1,-1,0,0) (-240) 1680 592 496,
 atom (-1,-1,1,0) 6240 1520 1856 1168,
 atom (-1,-1,2,0) (-2800) (-1600) (-1424) (-832),
 atom (-1,0,-1,0) (-6360) 120 (-3752) 360,
 atom (-1,0,0,0) (-48320) 11680 (-19248) 3440,
 atom (-1,0,1,0) 54600 23240 26536 9800,
 atom (-1,0,2,0) (-6640) (-3360) (-2864) (-1440),
 atom (-1,1,-1,0) (-160) (-1920) 112 (-688),
 atom (-1,1,0,0) (-26960) (-17600) (-13392) (-7072),
 atom (-1,1,1,0) 33560 22040 14664 9384,
 atom (-1,1,2,0) 200 (-120) 344 24,
 atom (-1,2,-1,0) 2280 1320 1160 584,
 atom (-1,2,0,0) (-880) (-560) (-80) (-144),
 atom (-1,2,1,0) (-5240) (-3000) (-2280) (-1192),
 atom (-1,2,2,0) 2960 1680 1200 688,
 atom (0,-1,-1,0) (-2400) 480 (-2688) 1664,
 atom (0,-1,0,0) (-38720) 20480 (-37472) 21056,
 atom (0,-1,1,0) 14080 (-2880) 6304 (-2272),
 atom (0,-1,2,0) 320 800 384 608,
 atom (0,0,-1,0) 6240 (-4160) 1856 (-640),
 atom (0,0,0,0) 4960 (-3680) 6144 (-3840),
 atom (0,0,1,0) (-9120) 3840 (-10688) 1920,
 atom (0,0,2,0) 5280 1920 1952 640,
 atom (0,1,-1,0) 560 400 (-368) 112,
 atom (0,1,0,0) 2480 1840 2928 2128,
 atom (0,1,1,0) (-7040) (-7360) 544 (-416),
 atom (0,1,2,0) (-320) 160 (-256) 224,
 atom (0,2,-1,0) (-1280) (-800) (-704) (-416),
 atom (0,2,0,0) 960 800 64 96,
 atom (0,2,1,0) 2720 1600 992 448,
 atom (0,2,2,0) (-1440) (-800) (-608) (-352),
 atom (1,-1,-1,0) 720 (-400) 720 (-400),
 atom (1,-1,0,0) 880 (-400) 240 (-400),
 atom (1,-1,1,0) (-1760) 400 (-800) 400,
 atom (1,-1,2,0) 240 0 80 0,
 atom (1,0,-1,0) (-1560) 920 (-1448) 872,
 atom (1,0,0,0) 5600 (-2880) (-1232) 848,
 atom (1,0,1,0) 1320 (-920) 1544 (-1016),
 atom (1,0,2,0) (-560) 0 (-176) 64,
 atom (1,1,-1,0) 320 (-160) 112 (-48),
 atom (1,1,0,0) (-80) 0 (-272) 128,
 atom (1,1,1,0) 280 120 (-216) 104,
 atom (1,1,2,0) 200 40 24 (-136),
 atom (1,2,-1,0) 40 40 8 8,
 atom (1,2,0,0) (-80) (-80) (-48) (-48),
 atom (1,2,1,0) 40 40 56 56,
 atom (1,2,2,0) (-80) (-80) 16 16
]
end A329073.ProjectedGraphData
end
section
namespace A329073.RowCertificate
open A329105
open BiquadraticCertificate BiquadraticCertificate.BiForm
open ToricGraphMoment FiniteMomentEvaluation AddMonoidAlgebra LaurentGraph LaurentSymmetry
open Projection
open ProjectedGraphData (rawGraph)
open ConcreteGraphMoments (graphPart dropParam drop_single)
noncomputable section
def part (f : PackedLaurent.Form) : BiForm := ⟨⟨f,PackedLaurent.Form.constant 0⟩,Pair.zero⟩
variable {R : Type*} [CommRing R]
abbrev rat (R : Type*) [CommRing R] (f : PackedLaurent.Form) : Torus R := dropParam R (evalF f)
private lemma evalF_zero : evalF (R:=R) (PackedLaurent.Form.constant 0)=0 := by
 simp only [evalF,PackedLaurent.Form.constant,PackedLaurent.Form.denotation,single_zero,map_zero]
@[simp] lemma value_part (x y : R) (f : PackedLaurent.Form) : value x y (part f)=rat R f := by
 simp only [value,graphPart,part,eval,Pair.eval,Pair.zero,evalF_zero,mul_zero,add_zero]
private lemma drop_scalar (r : R) : dropParam R ((singleZeroRingHom : R →+* LF R) r)=scalar R r := by
 change dropParam R (single 0 r)=single 0 r
 rw [drop_single]
 rfl
lemma value_split (x y : R) (G : BiForm) :
   value x y G=rat R G.re.re+scalar R x*rat R G.re.im+scalar R y*(rat R G.im.re+scalar R x*rat R G.im.im) := by
 change dropParam R (evalF G.re.re+singleZeroRingHom x*evalF G.re.im+
   singleZeroRingHom y*(evalF G.im.re+singleZeroRingHom x*evalF G.im.im))=_
 simp only [map_add,map_mul,drop_scalar]
end
end A329073.RowCertificate
end
section
namespace A329073.H3
open AddMonoidAlgebra A329105 A329105.ToricGraphMoment A329073.LaurentGraph
open A329105.BiquadraticCertificate A329105.BiquadraticCertificate.BiForm
open A329073.ProjectedGraphData (rawGraph)
open A329073.RowCertificate (part rat value_part)
abbrev ExData := ℤ × (ℤ × ℤ × ℤ) × ((ℤ × ℤ × ℤ) →+ ℤ)
def exTerm (q : ExData) : BiForm := scale q.1 (dxForm q.2.2 q.2.1)
def exacts : List ExData := [
 (240,(-1,-1,-1),yWeight),
 ((-288),(-1,-1,-1),zWeight),
 (48,(-1,-1,0),yWeight),
 ((-288),(-1,-1,0),zWeight),
 (144,(-1,-1,1),yWeight),
 (288,(-1,-1,1),zWeight),
 (240,(-1,0,-1),yWeight),
 ((-144),(-1,0,-1),zWeight),
 (4960,(-1,0,0),xWeight),
 (48,(-1,0,0),yWeight),
 ((-144),(-1,0,0),zWeight),
 ((-6800),(-1,0,1),xWeight),
 (144,(-1,0,1),yWeight),
 (144,(-1,0,1),zWeight),
 ((-240),(-1,1,-1),yWeight),
 (4960,(-1,1,0),xWeight),
 ((-48),(-1,1,0),yWeight),
 ((-6320),(-1,1,1),xWeight),
 ((-144),(-1,1,1),yWeight),
 (720,(0,-1,-1),yWeight),
 ((-504),(0,-1,-1),zWeight),
 (2264,(0,-1,0),yWeight),
 ((-504),(0,-1,0),zWeight),
 ((-608),(0,-1,1),yWeight),
 (504,(0,-1,1),zWeight),
 (720,(0,0,-1),yWeight),
 (408,(0,0,-1),zWeight),
 ((-480),(0,0,0),xWeight),
 (1144,(0,0,0),yWeight),
 (4568,(0,0,0),zWeight),
 (480,(0,0,1),xWeight),
 (1312,(0,0,1),yWeight),
 (472,(0,0,1),zWeight),
 ((-720),(0,1,-1),yWeight),
 ((-880),(0,1,-1),zWeight),
 (496,(0,1,0),yWeight),
 ((-440),(0,1,0),zWeight),
 ((-880),(0,1,1),xWeight),
 ((-1272),(0,1,1),yWeight),
 (320,(1,0,0),xWeight)]
def certForm : BiForm := sub (sub (sub (scale 120 UForm) (scale 440 WForm))
 (add (scale 6 (part rawGraph.re.re)) (scale 5 (part rawGraph.re.im)))) (sum (exacts.map exTerm))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma certForm_checked : check certForm = true := by decide +kernel
end A329073.H3
end
section
namespace A329073.H3
open AddMonoidAlgebra A329105 A329105.ToricGraphMoment A329073.LaurentGraph
open A329105.BiquadraticCertificate A329105.BiquadraticCertificate.BiForm
open A329073.ProjectedGraphData (rawGraph)
open A329073.RowCertificate (part rat value_part)
private lemma hx : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma hy : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
noncomputable def r0 : Tor := rat ℝ rawGraph.re.re
noncomputable def r1 : Tor := rat ℝ rawGraph.re.im
lemma hs_eq' {ι : Type*} {f g : ι → ℝ} {a b : ℝ} (h : HasSum f a) (hf : ∀ k, g k = f k) (ha : b = a) :
   HasSum g b := by
 rw [ha, show g = f from funext hf]; exact h
lemma vX : value (Real.sqrt 3) (Real.sqrt 5) XForm = (XPoly : Tor) := by
 simp only [XForm, XPoly, value_sum, value_mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
   add_zero, Int.cast_one]
 rw [show (single (0,0,0) ((-4:ℤ):ℝ) : Tor) = ((-4:ℤ) : Tor) from mono_zero (-4)]
 push_cast; ring
lemma vB (b : Bool) : value (Real.sqrt 3) (Real.sqrt 5) (BForm b) = (BPoly b : Tor) := by
 cases b <;>
 · simp only [BForm, BPoly, Bool.false_eq_true, if_true, if_false, value_sum, value_mono, List.map_cons,
     List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one]
   rw [show (single (0,0,0) ((-1:ℤ):ℝ) : Tor) = ((-1:ℤ) : Tor) from mono_zero (-1)]
   first
   | rw [mono_mul (0,-1,0) (-1)]
   | rw [mono_mul (0,0,-1) (-1)]
   push_cast; ring
lemma vE (b : Bool) : value (Real.sqrt 3) (Real.sqrt 5) (EForm b) = if b then ι ey Bl else ι ez Bl := by
 cases b <;>
 · simp only [EForm, Bool.false_eq_true, if_true, if_false, value_add, value_mono, Int.cast_one, Bl,
     map_add, map_one, ι_single]
   rfl
lemma value_TForm : value (Real.sqrt 3) (Real.sqrt 5) TForm = Vd + 95 := by
 simp only [TForm, value_add, value_mul5 _ _ hx hy, vX, vB, vE, if_true, Bool.false_eq_true, if_false,
   value_mono, XPoly_eq, BPoly_true_eq, BPoly_false_eq, Vd]
 rw [show (single (0,0,0) ((95:ℤ):ℝ) : Tor) = ((95:ℤ) : Tor) from mono_zero 95]
 push_cast; ring
lemma value_UForm : value (Real.sqrt 3) (Real.sqrt 5) UForm = 27 * FL + 2000 := by
 simp only [UForm, value_add, value_scale, F_eval _ _ hx hy, value_mono]
 rw [show (single (0,0,0) ((2000:ℤ):ℝ) : Tor) = ((2000:ℤ) : Tor) from mono_zero 2000]
 push_cast; ring
lemma value_WForm : value (Real.sqrt 3) (Real.sqrt 5) WForm = 10 * (Vd + 95) + 17 * FL := by
 simp only [WForm, value_add, value_scale, F_eval _ _ hx hy, value_TForm]
 push_cast; ring
lemma cert_identity : (120 : Tor) * (27 * FL + 2000) - 440 * (10 * (Vd + 95) + 17 * FL) =
   6 * r0 + 5 * r1 + value (Real.sqrt 3) (Real.sqrt 5) (sum (exacts.map exTerm)) := by
 have h := checked (Real.sqrt 3) (Real.sqrt 5) certForm certForm_checked
 simp only [certForm, value_sub, value_add, value_scale, value_part, value_UForm, value_WForm] at h
 rw [r0, r1]
 push_cast at h
 linear_combination h
lemma exacts_hasSum (xs : List ExData) : HasSum (fun k => wt k * mom k (value (Real.sqrt 3) (Real.sqrt 5) (sum (xs.map exTerm)))) 0 := by
 induction xs with
 | nil =>
   have : value (Real.sqrt 3) (Real.sqrt 5) (sum (([] : List ExData).map exTerm)) = 0 := by simp [value_sum]
   have h0 (k : ℕ) : wt k * mom k 0 = 0 := by simp [mom]
   rw [this]
   simp only [h0]
   exact hasSum_zero
 | cons q qs ih =>
   have hv : value (Real.sqrt 3) (Real.sqrt 5) (sum ((q :: qs).map exTerm)) = (q.1 : Tor) * (FL * logDer q.2.2 (single q.2.1 1) -
       single q.2.1 1 * logDer q.2.2 FL) + value (Real.sqrt 3) (Real.sqrt 5) (sum (qs.map exTerm)) := by
     rw [value_sum, value_sum, List.map_cons, List.map_cons, List.sum_cons, exTerm, value_scale,
       dx_eval _ _ hx hy]
   simp only [hv, mom_add, mom_intCast, mul_add]
   have h1 := (exact_sum q.2.2 (single q.2.1 1)).mul_left (q.1 : ℝ)
   simp only [mul_zero] at h1
   refine hs_eq' (h1.add ih) (fun k => ?_) (by ring)
   ring
end A329073.H3
end
section
namespace A329105
open Polynomial
noncomputable def T (k : ℕ) (b c : ℤ) : ℤ :=
 ((Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) ^ k).coeff k
end A329105
end
section
namespace A329105
end A329105
end
section
namespace A329105
end A329105
end
section
namespace A329105
end A329105
end
section
namespace A329105
end A329105
end
section
namespace A329105
open CartierResidue AddMonoidAlgebra
section Tensor
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
end Tensor
noncomputable def shiftedTri (b c : ℤ) : Laurent ℤ :=
 LaurentPolynomial.T (-1) * (Polynomial.toLaurent
   (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c))
lemma shiftedTri_explicit (b c : ℤ) : shiftedTri b c =
   single 1 1 + single 0 b + single (-1) c := by
 simp only [shiftedTri, map_add, map_mul, Polynomial.toLaurent_X_pow,
   Polynomial.toLaurent_X, Polynomial.toLaurent_C, LaurentPolynomial.T, LaurentPolynomial.C,
   mul_add, single_mul_single]
 norm_num
lemma shiftedTri_moment (b c : ℤ) (k : ℕ) : (shiftedTri b c ^ k).coeff 0 = T k b c := by
 rw [shiftedTri, mul_pow, LaurentPolynomial.T_pow, ← map_pow]
 unfold LaurentPolynomial.T
 rw [coeff_single_mul_apply, one_mul]
 simp only [mul_neg, mul_one, neg_neg, add_zero, LaurentPolynomial.coeff_toLaurent]
 exact Finsupp.mapDomain_apply (Nat.castEmbedding (R := ℤ)).injective _ k
@[simp] lemma const_coeff_off_zero {A : Type*} [AddCommGroup A] (z : ℤ) (e : A) (he : e ≠ 0) :
   (z : Laurent A).coeff e = 0 := by
 have h : ((1 : Laurent A).coeff e) = 0 := by
   change (single (0 : A) 1 : Laurent A).coeff e = 0
   simp [coeff_single, Ne.symm he]
 simpa only [mul_one, h, mul_zero] using coeff_int_mul (1 : Laurent A) z e
end A329105
end
section
namespace A329073.H3
open AddMonoidAlgebra A329105 A329105.ToricGraphMoment A329073.LaurentGraph
def GraphVanishing : Prop := HasSum (fun k => wt k * mom k r0) 0 ∧ HasSum (fun k => wt k * mom k r1) 0
lemma T_int (k : ℕ) (b c : ℤ) : T k b c = OMA.S_oeis_a329073.T k b c := by
 rw [← ct_tri, show (tri b c : Lau ℤ) = shiftedTri b c by rw [shiftedTri_explicit]; rfl, shiftedTri_moment]
 rfl
lemma T_real (k : ℕ) (b c : ℤ) : T k (b : ℝ) (c : ℝ) = ((T k b c : ℤ) : ℝ) := (T_map (Int.castRingHom ℝ) k b c).symm
lemma ck_eq_U (k : ℕ) : ck k (-4 : ℝ) = (-1) ^ k * (OMA.S_oeis_a329073.U k : ℝ) := by
 have e1 : T k (-4 : ℝ) 1 = (-1) ^ k * (OMA.S_oeis_a329073.T k 4 1 : ℝ) := by
   have := T_real k (-4) 1
   push_cast at this
   rw [this, T_neg, ← T_int]; push_cast; ring
 have e2 : T k (-1 : ℝ) (-1) = (-1) ^ k * (OMA.S_oeis_a329073.T k 1 (-1) : ℝ) := by
   have := T_real k (-1) (-1)
   push_cast at this
   rw [this, T_neg, ← T_int]; push_cast; ring
 rw [ck, show (-4 : ℝ) + 3 = -1 by norm_num, e1, e2, OMA.S_oeis_a329073.U]
 push_cast
 have h : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
 linear_combination ((OMA.S_oeis_a329073.T k 4 1 : ℝ) * (OMA.S_oeis_a329073.T k 1 (-1) : ℝ) ^ 2 * (-1) ^ k) * h
private lemma ck_le (k : ℕ) : |ck k (-4 : ℝ)| ≤ 9 * 42 ^ k := by
 have := mom_le k 1
 rw [mom_one, N_one, mul_one] at this
 exact this
lemma summable_A : Summable (fun k : ℕ => ck k (-4 : ℝ) / 50 ^ k) := by
 refine summable_of_bound _ 9 fun k => ?_
 rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 50 ^ k), div_le_iff₀ (by positivity)]
 have e : 9 * (((k:ℝ) + 1) * (42 / 50) ^ k) * 50 ^ k = 9 * 42 ^ k * ((k:ℝ) + 1) := by
   rw [div_pow]; field_simp; try ring
 rw [e]
 nlinarith [ck_le k, pow_nonneg (show (0:ℝ) ≤ 42 by norm_num) k, (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
lemma summable_B : Summable (fun k : ℕ => (k : ℝ) * ck k (-4 : ℝ) / 50 ^ k) := by
 refine summable_of_bound _ 9 fun k => ?_
 rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg k), abs_of_pos (by positivity : (0:ℝ) < 50 ^ k),
   div_le_iff₀ (by positivity)]
 calc (k : ℝ) * |ck k (-4 : ℝ)| ≤ ((k:ℝ) + 1) * (9 * 42 ^ k) :=
       mul_le_mul (by linarith) (ck_le k) (abs_nonneg _) (by positivity)
   _ = 9 * (((k:ℝ) + 1) * (42 / 50) ^ k) * 50 ^ k := by
     rw [div_pow]; field_simp; try ring
lemma summable_D : Summable (fun k : ℕ => dck k / 50 ^ k) := by
 refine (summable_nat_add_iff 1).mp ?_
 refine summable_of_bound _ (9 * N Vd / 50) fun k => ?_
 rw [dck_succ, abs_div, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (k:ℝ) + 1),
   abs_of_pos (by positivity : (0:ℝ) < 50 ^ (k + 1)), div_le_iff₀ (by positivity)]
 have hm := mom_le k Vd
 have hN := N_nonneg Vd
 calc ((k:ℝ) + 1) * |mom k Vd| ≤ ((k:ℝ) + 1) * (9 * 42 ^ k * N Vd) := mul_le_mul_of_nonneg_left hm (by positivity)
   _ = 9 * N Vd / 50 * (((k:ℝ) + 1) * (42 / 50) ^ k) * 50 ^ (k + 1) := by
     rw [div_pow, pow_succ]; field_simp; try ring
lemma sun_of_graph (hG : GraphVanishing) :
   Summable (fun k : ℕ => (40 * (k : ℝ) + 13) / (-50 : ℝ) ^ k * (OMA.S_oeis_a329073.U k : ℝ)) ∧
   ∑' k : ℕ, (40 * (k : ℝ) + 13) / (-50 : ℝ) ^ k * (OMA.S_oeis_a329073.U k : ℝ) =
     110 / 3 * dval + 22 / 3 * Hfam (-4) := by
 obtain ⟨A, hA⟩ := summable_A
 obtain ⟨B, hB⟩ := summable_B
 obtain ⟨D, hD⟩ := summable_D
 have key : HasSum (fun k => wt k * mom k ((120 : Tor) * (27 * FL + 2000) - 440 * (10 * (Vd + 95) + 17 * FL))) 0 := by
   rw [cert_identity]
   have h6 : (6 : Tor) = ((6 : ℤ) : Tor) := by norm_num
   have h5 : (5 : Tor) = ((5 : ℤ) : Tor) := by norm_num
   have := ((hG.1.mul_left 6).add (hG.2.mul_left 5)).add (exacts_hasSum exacts)
   simp only [mul_zero, add_zero] at this
   refine hs_eq' this (fun k => ?_) rfl
   rw [mom_add, mom_add, h6, h5, mom_intCast, mom_intCast]; push_cast; ring
 have htot (k : ℕ) : mom k ((120 : Tor) * (27 * FL + 2000) - 440 * (10 * (Vd + 95) + 17 * FL)) =
     -4240 * mom k FL - 4400 * mom k Vd - 178000 * mom k 1 := by
   have e : (120 : Tor) * (27 * FL + 2000) - 440 * (10 * (Vd + 95) + 17 * FL) =
       singleZeroRingHom (-4240 : ℝ) * FL + singleZeroRingHom (-4400 : ℝ) * Vd +
         singleZeroRingHom (-178000 : ℝ) * 1 := by
     simp only [map_neg, map_ofNat]; ring
   rw [e, mom_add, mom_add, mom_smul, mom_smul, mom_smul]; ring
 have s1 : HasSum (fun k : ℕ => ((k : ℝ) + 1) * ck (k + 1) (-4 : ℝ) / 50 ^ (k + 2)) (B / 50) := by
   have := ((hasSum_nat_add_iff' 1).mpr hB).div_const 50
   simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, zero_div, sub_zero] at this
   refine hs_eq' this (fun k => ?_) rfl
   push_cast; field_simp; try ring
 have s2 : HasSum (fun k : ℕ => ((k : ℝ) + 1) * ck k (-4 : ℝ) / 50 ^ (k + 2)) ((B + A) / 2500) := by
   refine hs_eq' ((hB.add hA).div_const 2500) (fun k => ?_) rfl
   field_simp; try ring
 have s3 : HasSum (fun k : ℕ => dck (k + 1) / 50 ^ (k + 2)) (D / 50) := by
   have := ((hasSum_nat_add_iff' 1).mpr hD).div_const 50
   simp only [Finset.range_one, Finset.sum_singleton, dck_zero, zero_div, sub_zero] at this
   refine hs_eq' this (fun k => ?_) rfl
   field_simp; try ring
 have comb := ((s1.mul_left (-4240)).add (s2.mul_left 34000)).sub (s3.mul_left 4400)
 have heq : (fun k => wt k * mom k ((120 : Tor) * (27 * FL + 2000) - 440 * (10 * (Vd + 95) + 17 * FL))) =
     fun k : ℕ => -4240 * (((k : ℝ) + 1) * ck (k + 1) (-4 : ℝ) / 50 ^ (k + 2)) + 34000 * (((k : ℝ) + 1) * ck k (-4 : ℝ) / 50 ^ (k + 2))
       - 4400 * (dck (k + 1) / 50 ^ (k + 2)) := by
   funext k
   rw [htot, mom_FL, mom_one, wt, dck_succ]
   field_simp
   try ring
 rw [heq] at key
 have hrel : -4240 * (B / 50) + 34000 * ((B + A) / 2500) - 4400 * (D / 50) = 0 := comb.unique key
 have hS : HasSum (fun k : ℕ => (40 * (k : ℝ) + 13) / (-50 : ℝ) ^ k * (OMA.S_oeis_a329073.U k : ℝ))
     (40 * B + 13 * A) := by
   refine hs_eq' ((hB.mul_left 40).add (hA.mul_left 13)) (fun k => ?_) rfl
   have hu := ck_eq_U k
   have h1 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
   have hU : (OMA.S_oeis_a329073.U k : ℝ) = (-1) ^ k * ck k (-4 : ℝ) := by
     rw [hu]; linear_combination (-(OMA.S_oeis_a329073.U k : ℝ)) * h1
   rw [hU, show (-50 : ℝ) ^ k = (-1) ^ k * 50 ^ k by rw [← mul_pow]; norm_num]
   have hne : ((-1 : ℝ) ^ k) ≠ 0 := pow_ne_zero _ (by norm_num)
   rw [show (40 * (k : ℝ) + 13) / ((-1) ^ k * 50 ^ k) * ((-1) ^ k * ck k (-4 : ℝ)) =
     ((-1) ^ k * ((40 * (k : ℝ) + 13) * ck k (-4 : ℝ))) / ((-1) ^ k * 50 ^ k) by ring, mul_div_mul_left _ _ hne]
   ring
 have hH : Hfam (-4) = A := by
   rw [Hfam, show lam (-4 : ℝ) = 50 by norm_num [lam]]; exact hA.tsum_eq
 have hdv : dval = D + 95 / 50 * B := by
   rw [dval]
   refine HasSum.tsum_eq ?_
   refine hs_eq' (hD.add (hB.mul_left (95 / 50))) (fun k => ?_) rfl
   field_simp; try ring
 refine ⟨hS.summable, ?_⟩
 rw [hS.tsum_eq, hH, hdv]
 linarith
end A329073.H3
end
section
namespace A329073.H3
open AddMonoidAlgebra A329105 A329105.ToricGraphMoment
noncomputable def ct (X : Tor) : ℝ := X.coeff 0
lemma ct_add' (X Y : Tor) : ct (X + Y) = ct X + ct Y := tor_add X Y 0
lemma ct_sub' (X Y : Tor) : ct (X - Y) = ct X - ct Y := by
 have := ct_add' (X - Y) Y; rw [sub_add_cancel] at this; linarith
lemma ct_natCast (n : ℕ) (X : Tor) : ct ((n : Tor) * X) = n * ct X := by
 rw [← map_natCast (singleZeroRingHom : ℝ →+* Tor)]; exact coeff_single_zero_mul X _ 0
lemma ct_θ (w : (ℤ × ℤ × ℤ) →+ ℤ) (X : Tor) : ct (logDer w X) = 0 := by
 rw [ct, logDer_coeff, map_zero, Int.cast_zero, zero_mul]
lemma ct_le (X : Tor) : |ct X| ≤ N X := by rw [← Real.norm_eq_abs]; exact coeff_le_N X 0
def Decay (ψ : Tor) (C q : ℝ) : Prop := 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ k, N (ψ ^ k) ≤ C * q ^ k
lemma hs_eq {ι : Type*} {f g : ι → ℝ} {a b : ℝ} (h : HasSum f a) (hf : ∀ k, g k = f k) (ha : b = a) :
   HasSum g b := by
 rw [ha, show g = f from funext hf]; exact h
lemma decay_ct {ψ : Tor} {C q : ℝ} (h : Decay ψ C q) (Y : Tor) (k : ℕ) :
   |ct (ψ ^ k * Y)| ≤ C * N Y * q ^ k := by
 have h1 := (ct_le (ψ ^ k * Y)).trans (N_mul _ _)
 have h2 := mul_le_mul_of_nonneg_right (h.2.2.2 k) (N_nonneg Y)
 linarith [show C * q ^ k * N Y = C * N Y * q ^ k by ring]
lemma summable_poly_geo {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) (j : ℕ) :
   Summable (fun k : ℕ => ((k : ℝ) + 1) ^ j * q ^ k) := by
 set r := (1 + q) / 2 with hr
 have hr0 : 0 < r := by positivity
 have hr1 : r < 1 := by rw [hr]; linarith
 have hqr : q ≤ r := by rw [hr]; linarith
 have h := (summable_nat_add_iff 1).mpr (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) j
   (by rw [Real.norm_eq_abs, abs_of_pos hr0]; exact hr1))
 refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (h.mul_left (1 / r))
 have e : 1 / r * (((k + 1 : ℕ) : ℝ) ^ j * r ^ (k + 1)) = ((k : ℝ) + 1) ^ j * r ^ k := by
   push_cast; rw [pow_succ]; field_simp; try ring
 rw [e]
 exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hqr k) (by positivity)
lemma decay_summable {ψ : Tor} {C q : ℝ} (h : Decay ψ C q) (Y : Tor) (j : ℕ) :
   Summable (fun k : ℕ => ((k : ℝ) + 1) ^ j * ct (ψ ^ k * Y)) := by
 refine Summable.of_norm_bounded ((summable_poly_geo h.2.1 h.2.2.1 j).mul_left (C * N Y)) fun k => ?_
 rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ((k:ℝ) + 1) ^ j)]
 have := decay_ct h Y k
 calc ((k:ℝ) + 1) ^ j * |ct (ψ ^ k * Y)| ≤ ((k:ℝ) + 1) ^ j * (C * N Y * q ^ k) :=
       mul_le_mul_of_nonneg_left this (by positivity)
   _ = C * N Y * (((k:ℝ) + 1) ^ j * q ^ k) := by ring
lemma tele0 (b : ℕ → ℝ) (hb : Summable b) : HasSum (fun k => b k - b (k + 1)) (b 0) := by
 have h1 := hb.hasSum
 have h2 := (hasSum_nat_add_iff' 1).mpr h1
 simp only [Finset.range_one, Finset.sum_singleton] at h2
 have h3 := h1.sub h2
 rwa [sub_sub_cancel] at h3
lemma tele1 (b : ℕ → ℝ) (h : Summable fun k : ℕ => ((k : ℝ) + 1) * b k) (hb : Summable b) :
   HasSum (fun k : ℕ => ((k : ℝ) + 1) * (b k - b (k + 1))) (∑' k, b k) := by
 have ha := h.hasSum
 have ha1 := (hasSum_nat_add_iff' 1).mpr ha
 have hb1 := (hasSum_nat_add_iff' 1).mpr hb.hasSum
 simp only [Finset.range_one, Finset.sum_singleton] at ha1 hb1
 refine hs_eq ((ha.sub ha1).add hb1) (fun k => ?_) ?_
 · push_cast; ring
 · push_cast; ring
lemma tele2 (c : ℕ → ℝ) (h : Summable fun m : ℕ => ((m : ℝ) + 1) * ((m : ℝ) + 2) * c m) :
   HasSum (fun m : ℕ => ((m : ℝ) + 1) * (((m : ℝ) + 2) * c m - (m : ℝ) * c (m - 1))) 0 := by
 set g : ℕ → ℝ := fun m : ℕ => ((m : ℝ) + 1) * ((m : ℝ) + 2) * c m
 have hg := tele0 g h
 refine (hasSum_nat_add_iff' 1).mp ?_
 simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero, zero_sub]
 refine hs_eq hg.neg (fun m => ?_) ?_
 · simp only [g, Nat.add_sub_cancel]; push_cast; ring
 · simp only [g]; push_cast; ring
section Alg
variable (w : (ℤ × ℤ × ℤ) →+ ℤ)
lemma θ_pow (ψ : Tor) (k : ℕ) : logDer w (ψ ^ (k + 1)) = ((k : Tor) + 1) * (ψ ^ k * logDer w ψ) := by
 rw [Derivation.leibniz_pow, Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]; push_cast; ring
lemma alg1 (ψ X : Tor) (k : ℕ) : ((k : ℝ) + 1) * ct (ψ ^ k * ((1 - ψ) * logDer w X + X * logDer w ψ)) =
   ((k : ℝ) + 1) * ct (ψ ^ k * logDer w X) - ((k + 1 : ℕ) + 1) * ct (ψ ^ (k + 1) * logDer w X) := by
 have hl : logDer w (ψ ^ (k + 1) * X) = ψ ^ (k + 1) * logDer w X + X * logDer w (ψ ^ (k + 1)) := by
   rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
 have e : ((k + 1 : ℕ) : Tor) * (ψ ^ k * ((1 - ψ) * logDer w X + X * logDer w ψ)) =
     ((k + 1 : ℕ) : Tor) * (ψ ^ k * logDer w X) - ((k + 1 : ℕ) : Tor) * (ψ ^ (k + 1) * logDer w X) +
       (logDer w (ψ ^ (k + 1) * X) - ψ ^ (k + 1) * logDer w X) := by
   rw [hl, θ_pow]; push_cast; ring
 have := congrArg ct e
 rw [ct_natCast, ct_add', ct_sub', ct_sub', ct_natCast, ct_natCast, ct_θ] at this
 push_cast at this ⊢
 linarith
lemma alg_rho (u ρ P : Tor) (m : ℕ) :
   ρ ^ m * ((1 - u) * (1 - ρ) * logDer w P - P * logDer w ((1 - u) * (1 - ρ))) =
     (1 - u) * logDer w (ρ ^ m * (1 - ρ) * P) + ρ ^ m * (1 - ρ) * P * logDer w u +
       (1 - u) * (((m : Tor) + 2) * (ρ ^ m * (P * logDer w ρ)) - (m : Tor) * (ρ ^ (m - 1) * (P * logDer w ρ))) := by
 rcases m with _ | j
 · simp only [pow_zero, Derivation.leibniz, smul_eq_mul, map_sub, Derivation.map_one_eq_zero]
   push_cast; ring
 · simp only [Derivation.leibniz, smul_eq_mul, map_sub, Derivation.map_one_eq_zero, θ_pow, Nat.add_sub_cancel]
   push_cast; ring
end Alg
section Double
variable {u ρ : Tor} {Cu qu Cρ qρ : ℝ}
def Good (u ρ X : Tor) : Prop := ∃ G : ℕ → ℝ,
 (∀ m, HasSum (fun k : ℕ => ((k : ℝ) + 1) * ct (u ^ k * (ρ ^ m * X))) (G m)) ∧ HasSum (fun m : ℕ => ((m : ℝ) + 1) * G m) 0
lemma good_add {X Y : Tor} (hX : Good u ρ X) (hY : Good u ρ Y) : Good u ρ (X + Y) := by
 obtain ⟨G, h1, h2⟩ := hX
 obtain ⟨H, k1, k2⟩ := hY
 refine ⟨fun m => G m + H m, fun m => ?_, ?_⟩
 · refine hs_eq ((h1 m).add (k1 m)) (fun k => ?_) rfl
   rw [mul_add, mul_add, ct_add', mul_add]
 · refine hs_eq (h2.add k2) (fun m => ?_) (by simp)
   ring
lemma good_exact (hu : Decay u Cu qu) (hρ : Decay ρ Cρ qρ) (w : (ℤ × ℤ × ℤ) →+ ℤ) (P : Tor) :
   Good u ρ ((1 - u) * (1 - ρ) * logDer w P - P * logDer w ((1 - u) * (1 - ρ))) := by
 set Y := P * logDer w ρ
 set c : ℕ → ℝ := fun m => ∑' k, ct (u ^ k * (ρ ^ m * Y))
 refine ⟨fun m : ℕ => ((m : ℝ) + 2) * c m - (m : ℝ) * c (m - 1), fun m => ?_, ?_⟩
 ·
   set X := ρ ^ m * (1 - ρ) * P
   set Z := ((m : Tor) + 2) * (ρ ^ m * Y) - (m : Tor) * (ρ ^ (m - 1) * Y)
   have hsplit (k : ℕ) : ((k : ℝ) + 1) * ct (u ^ k * (ρ ^ m * ((1 - u) * (1 - ρ) * logDer w P -
       P * logDer w ((1 - u) * (1 - ρ))))) =
       (((k : ℝ) + 1) * ct (u ^ k * ((1 - u) * logDer w X + X * logDer w u))) +
         ((k : ℝ) + 1) * (ct (u ^ k * Z) - ct (u ^ (k + 1) * Z)) := by
     rw [alg_rho w u ρ P m]
     have e : u ^ k * ((1 - u) * logDer w X + X * logDer w u + (1 - u) * Z) =
         u ^ k * ((1 - u) * logDer w X + X * logDer w u) + (u ^ k * Z - u ^ (k + 1) * Z) := by ring
     rw [e, ct_add', ct_sub']; ring
   have hA : HasSum (fun k : ℕ => ((k : ℝ) + 1) * ct (u ^ k * ((1 - u) * logDer w X + X * logDer w u))) 0 := by
     have hs : Summable (fun k : ℕ => ((k : ℝ) + 1) * ct (u ^ k * logDer w X)) := by
       simpa using decay_summable hu (logDer w X) 1
     have h0 := tele0 _ hs
     simp only [Nat.cast_zero, zero_add, one_mul, pow_zero, ct_θ] at h0
     refine hs_eq h0 (fun k => ?_) rfl
     rw [alg1 w u X k]
     all_goals (push_cast; ring)
   have hB : HasSum (fun k : ℕ => ((k : ℝ) + 1) * (ct (u ^ k * Z) - ct (u ^ (k + 1) * Z))) (∑' k, ct (u ^ k * Z)) :=
     tele1 _ (by simpa using decay_summable hu Z 1) (by simpa using decay_summable hu Z 0)
   have hZ : ∑' k, ct (u ^ k * Z) = ((m : ℝ) + 2) * c m - (m : ℝ) * c (m - 1) := by
     have s1 : Summable (fun k => ct (u ^ k * (ρ ^ m * Y))) := by simpa using decay_summable hu (ρ ^ m * Y) 0
     have s2 : Summable (fun k => ct (u ^ k * (ρ ^ (m - 1) * Y))) := by
       simpa using decay_summable hu (ρ ^ (m - 1) * Y) 0
     have e (k : ℕ) : ct (u ^ k * Z) = ((m : ℝ) + 2) * ct (u ^ k * (ρ ^ m * Y)) -
         (m : ℝ) * ct (u ^ k * (ρ ^ (m - 1) * Y)) := by
       have : u ^ k * Z = (((m + 2 : ℕ)) : Tor) * (u ^ k * (ρ ^ m * Y)) - (m : Tor) * (u ^ k * (ρ ^ (m - 1) * Y)) := by
         simp only [Z]; push_cast; ring
       rw [this, ct_sub', ct_natCast, ct_natCast]; push_cast; ring
     simp only [e]
     rw [(s1.mul_left _).tsum_sub (s2.mul_left _), tsum_mul_left, tsum_mul_left]
   refine hs_eq (hA.add hB) (fun k => ?_) (by beta_reduce; rw [hZ]; ring)
   rw [hsplit]
 ·
   refine tele2 c ?_
   have hc (m : ℕ) : |c m| ≤ Cu / (1 - qu) * (N Y * Cρ) * qρ ^ m := by
     have hs : Summable (fun k => |ct (u ^ k * (ρ ^ m * Y))|) := by
       simpa using (decay_summable hu (ρ ^ m * Y) 0).abs
     have hgeo := summable_geometric_of_lt_one hu.2.1 hu.2.2.1
     have hN : N (ρ ^ m * Y) ≤ N Y * (Cρ * qρ ^ m) := by
       rw [mul_comm]; exact (N_mul _ _).trans (mul_le_mul_of_nonneg_left (hρ.2.2.2 m) (N_nonneg Y))
     calc |c m| ≤ ∑' k, |ct (u ^ k * (ρ ^ m * Y))| := by
           simp only [c, ← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm (by simpa using hs)
       _ ≤ ∑' k, Cu * N (ρ ^ m * Y) * qu ^ k := hs.tsum_le_tsum (fun k => decay_ct hu _ k) (hgeo.mul_left _)
       _ = Cu * N (ρ ^ m * Y) / (1 - qu) := by rw [tsum_mul_left, tsum_geometric_of_lt_one hu.2.1 hu.2.2.1]; ring
       _ ≤ Cu * (N Y * (Cρ * qρ ^ m)) / (1 - qu) := by
           gcongr
           · linarith [hu.2.2.1]
           · exact hu.1
       _ = Cu / (1 - qu) * (N Y * Cρ) * qρ ^ m := by ring
   refine Summable.of_norm_bounded ((summable_poly_geo hρ.2.1 hρ.2.2.1 2).mul_left (2 * (Cu / (1 - qu) * (N Y * Cρ))))
     fun m => ?_
   have hK : 0 ≤ Cu / (1 - qu) * (N Y * Cρ) :=
     mul_nonneg (div_nonneg hu.1 (by linarith [hu.2.2.1])) (mul_nonneg (N_nonneg Y) hρ.1)
   rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ((m:ℝ) + 1) * ((m:ℝ) + 2))]
   calc ((m:ℝ) + 1) * ((m:ℝ) + 2) * |c m| ≤ ((m:ℝ) + 1) * ((m:ℝ) + 2) * (Cu / (1 - qu) * (N Y * Cρ) * qρ ^ m) :=
         mul_le_mul_of_nonneg_left (hc m) (by positivity)
     _ ≤ 2 * (Cu / (1 - qu) * (N Y * Cρ)) * (((m:ℝ) + 1) ^ 2 * qρ ^ m) := by
         have : ((m:ℝ) + 1) * ((m:ℝ) + 2) ≤ 2 * ((m:ℝ) + 1) ^ 2 := by nlinarith
         have hq := pow_nonneg hρ.2.1 m
         nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg hK hq)]
lemma claim1 (hρ : Decay ρ Cρ qρ) (Y : Tor) : HasSum (fun m : ℕ => ((m : ℝ) + 1) * ct (ρ ^ m * ((1 - ρ) ^ 2 * Y))) (ct Y) := by
 set b : ℕ → ℝ := fun m => ct (ρ ^ m * ((1 - ρ) * Y))
 have hb : Summable b := by simpa using decay_summable hρ ((1 - ρ) * Y) 0
 have h1 := tele1 b (by simpa using decay_summable hρ ((1 - ρ) * Y) 1) hb
 have h0 := tele0 (fun m => ct (ρ ^ m * Y)) (by simpa using decay_summable hρ Y 0)
 simp only [pow_zero, one_mul] at h0
 have hb' : ∑' m, b m = ct Y := by
   rw [← h0.tsum_eq]; congr 1; funext m
   simp only [b]; rw [← ct_sub']; congr 1; ring
 rw [← hb']
 refine hs_eq h1 (fun m => ?_) rfl
 simp only [b]; rw [← ct_sub']; congr 2; ring
lemma double_tele (hu : Decay u Cu qu) (hρ : Decay ρ Cρ qρ) (R : Tor) (hR : Good u ρ ((1 - ρ) ^ 2 * R)) :
   HasSum (fun k : ℕ => ((k : ℝ) + 1) * ct (u ^ k * R)) 0 := by
 obtain ⟨G, hG1, hG2⟩ := hR
 set Y := (1 - ρ) ^ 2 * R
 set f : ℕ × ℕ → ℝ := fun p => ((p.1 : ℝ) + 1) * (((p.2 : ℝ) + 1) * ct (u ^ p.1 * (ρ ^ p.2 * Y)))
 have hf : Summable f := by
   have ha := summable_poly_geo hu.2.1 hu.2.2.1 1
   have hb := summable_poly_geo hρ.2.1 hρ.2.2.1 1
   have hab := summable_mul_of_summable_norm (f := fun k : ℕ => Cu * (((k : ℝ) + 1) ^ 1 * qu ^ k))
     (g := fun m : ℕ => Cρ * N Y * (((m : ℝ) + 1) ^ 1 * qρ ^ m))
     (by simpa [Real.norm_eq_abs, abs_of_nonneg, hu.1, hu.2.1] using (ha.mul_left Cu).abs)
     (by simpa using ((hb.mul_left (Cρ * N Y)).abs))
   refine Summable.of_norm_bounded hab fun p => ?_
   rw [Real.norm_eq_abs]
   have h1 : |ct (u ^ p.1 * (ρ ^ p.2 * Y))| ≤ Cu * qu ^ p.1 * (Cρ * qρ ^ p.2 * N Y) := by
     refine (ct_le _).trans ((N_mul _ _).trans (mul_le_mul (hu.2.2.2 _) ((N_mul _ _).trans
       (mul_le_mul_of_nonneg_right (hρ.2.2.2 _) (N_nonneg _))) (N_nonneg _) ?_))
     exact mul_nonneg hu.1 (pow_nonneg hu.2.1 _)
   simp only [f, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (p.1 : ℝ) + 1),
     abs_of_nonneg (by positivity : (0:ℝ) ≤ (p.2 : ℝ) + 1), pow_one]
   calc ((p.1 : ℝ) + 1) * (((p.2 : ℝ) + 1) * |ct (u ^ p.1 * (ρ ^ p.2 * Y))|)
       ≤ ((p.1 : ℝ) + 1) * (((p.2 : ℝ) + 1) * (Cu * qu ^ p.1 * (Cρ * qρ ^ p.2 * N Y))) := by gcongr
     _ = Cu * (((p.1 : ℝ) + 1) * qu ^ p.1) * (Cρ * N Y * (((p.2 : ℝ) + 1) * qρ ^ p.2)) := by ring
 have hS := hf.hasSum
 have hk : HasSum (fun k : ℕ => ((k : ℝ) + 1) * ct (u ^ k * R)) (∑' p, f p) := by
   refine hS.prod_fiberwise fun k => ?_
   have := (claim1 hρ (u ^ k * R)).mul_left ((k : ℝ) + 1)
   refine hs_eq this (fun m => ?_) rfl
   simp only [f, Y]
   rw [show u ^ k * (ρ ^ m * ((1 - ρ) ^ 2 * R)) = ρ ^ m * ((1 - ρ) ^ 2 * (u ^ k * R)) by ring]
 have hm : HasSum (fun m : ℕ => ((m : ℝ) + 1) * G m) (∑' p, f p) := by
   have hS' : HasSum (f ∘ Equiv.prodComm ℕ ℕ) (∑' p, f p) := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hS
   refine hS'.prod_fiberwise fun m => ?_
   refine hs_eq ((hG1 m).mul_left ((m : ℝ) + 1)) (fun k => ?_) rfl
   simp only [Function.comp, Equiv.prodComm_apply, Prod.swap, f]; ring
 rw [hm.unique hG2] at hk
 exact hk
end Double
end A329073.H3
end
section
namespace A329073.H3
open A329105.BiquadraticCertificate A329105.BiquadraticCertificate.BiForm
def Qx : BiForm := sum [
 atom (-1,0,0,0) (-1524) 912 (-764) 456,
 atom (-1,0,1,0) (-3164) (-2408) (-1452) (-1056),
 atom (-1,0,2,0) 8724 5068 3900 2268,
 atom (-1,1,0,0) (-232) (-4) (-72) (-20),
 atom (-1,1,1,0) (-6172) (-3564) (-2756) (-1596),
 atom (-1,1,2,0) 7872 4544 3520 2032,
 atom (0,0,0,0) 1248 (-828) 704 (-444),
 atom (0,0,1,0) (-812) 712 (-220) 224,
 atom (0,0,2,0) 632 288 304 128,
 atom (0,1,0,0) 484 216 180 120,
 atom (0,1,1,0) (-1496) (-944) (-672) (-416),
 atom (0,1,2,0) 1056 624 464 272,
 atom (1,0,0,0) (-412) 192 (-324) 120,
 atom (1,0,1,0) 388 (-448) 52 (-72),
 atom (1,0,2,0) (-28) 28 12 44,
 atom (1,1,0,0) 64 36 32 4,
 atom (1,1,1,0) (-36) 36 (-60) (-12),
 atom (1,1,2,0) 16 (-16) (-48) (-32),
 atom (2,0,0,0) 32 (-20) 32 (-20),
 atom (2,0,1,0) (-68) 40 (-4) 0,
 atom (2,0,2,0) 8 0 0 0,
 atom (2,1,0,0) (-4) 0 (-4) 0,
 atom (2,1,1,0) 16 0 8 0,
 atom (2,1,2,0) (-16) 0 0 0
]
def Qy : BiForm := sum [
 atom (0,-1,0,0) (-4152) 2208 (-1416) 736,
 atom (0,-1,1,0) 308 (-652) 252 (-356),
 atom (0,-1,2,0) 1352 832 600 368,
 atom (0,0,0,0) (-212) (-92) (-308) 68,
 atom (0,0,1,0) (-1692) (-692) (-700) (-324),
 atom (0,0,2,0) 592 312 272 136,
 atom (0,1,0,0) 152 112 80 40,
 atom (0,1,1,0) (-1128) (-648) (-528) (-288),
 atom (0,1,2,0) (-12) (-12) (-4) (-4),
 atom (1,-1,0,0) 1080 (-624) 360 (-208),
 atom (1,-1,1,0) (-460) 236 (-420) 228,
 atom (1,-1,2,0) 0 (-56) 0 (-24),
 atom (1,0,0,0) (-100) 36 (-52) 20,
 atom (1,0,1,0) 580 (-84) 68 (-4),
 atom (1,0,2,0) (-160) (-56) (-48) 8,
 atom (1,1,0,0) (-40) (-16) (-16) (-8),
 atom (1,1,1,0) (-40) (-16) (-16) (-24),
 atom (1,1,2,0) 140 76 36 20
]
def Qz : BiForm := sum [
 atom (0,0,-1,0) (-408) 232 (-72) 40,
 atom (0,0,0,0) (-532) (-292) (-60) (-236),
 atom (0,0,1,0) 1084 644 484 284,
 atom (0,0,2,0) (-476) (-276) (-212) (-124),
 atom (0,1,-1,0) (-4) (-4) (-12) 4,
 atom (0,1,0,0) (-236) (-236) (-124) (-92),
 atom (0,1,1,0) (-1328) (-728) (-600) (-320),
 atom (0,1,2,0) 932 532 412 236,
 atom (1,0,-1,0) 120 (-56) 24 (-8),
 atom (1,0,0,0) 60 (-84) (-44) (-44),
 atom (1,0,1,0) (-180) 28 (-92) (-28),
 atom (1,0,2,0) 60 28 68 36,
 atom (1,1,-1,0) 20 12 12 4,
 atom (1,1,0,0) 60 68 28 20,
 atom (1,1,1,0) (-80) (-56) (-56) (-48),
 atom (1,1,2,0) 60 44 4 4
]
end A329073.H3
end
section
namespace A329073.H3
open A329105.BiquadraticCertificate A329105.BiquadraticCertificate.BiForm
def PhiData : BiForm := sum [
 atom (-1,-1,-1,0) 2 (-1) 2 (-1),
 atom (-1,-1,0,0) 13 6 7 2,
 atom (-1,-1,1,0) 9 8 3 4,
 atom (-1,-1,2,0) (-11) (-7) (-5) (-3),
 atom (-1,0,-1,0) 2 (-1) 2 (-1),
 atom (-1,0,0,0) 13 6 7 2,
 atom (-1,0,1,0) 9 8 3 4,
 atom (-1,0,2,0) (-11) (-7) (-5) (-3),
 atom (-1,1,-1,0) (-2) 1 (-2) 1,
 atom (-1,1,0,0) (-13) (-6) (-7) (-2),
 atom (-1,1,1,0) (-9) (-8) (-3) (-4),
 atom (-1,1,2,0) 11 7 5 3,
 atom (0,-1,-1,0) (-9) 4 (-9) 4,
 atom (0,-1,0,0) (-51) (-24) (-29) (-8),
 atom (0,-1,1,0) (-33) (-32) (-11) (-16),
 atom (0,-1,2,0) 42 28 20 12,
 atom (0,0,-1,0) (-9) 4 (-9) 4,
 atom (0,0,0,0) (-151) 26 (-129) 42,
 atom (0,0,1,0) (-583) (-382) (-261) (-166),
 atom (0,0,2,0) 42 28 20 12,
 atom (0,1,-1,0) 9 (-4) 9 (-4),
 atom (0,1,0,0) 51 24 29 8,
 atom (0,1,1,0) 33 32 11 16,
 atom (0,1,2,0) (-42) (-28) (-20) (-12),
 atom (1,-1,-1,0) 6 (-1) 6 (-1),
 atom (1,-1,0,0) 9 6 11 2,
 atom (1,-1,1,0) (-3) 8 (-1) 4,
 atom (1,-1,2,0) (-3) (-7) (-5) (-3),
 atom (1,0,-1,0) 6 (-1) 6 (-1),
 atom (1,0,0,0) 59 6 61 2,
 atom (1,0,1,0) (-103) 8 (-1) 4,
 atom (1,0,2,0) (-3) (-7) (-5) (-3),
 atom (1,1,-1,0) (-6) 1 (-6) 1,
 atom (1,1,0,0) (-9) (-6) (-11) (-2),
 atom (1,1,1,0) 3 (-8) 1 (-4),
 atom (1,1,2,0) 3 7 5 3,
 atom (2,-1,-1,0) (-1) 0 (-1) 0,
 atom (2,-1,0,0) 1 0 (-1) 0,
 atom (2,-1,1,0) 3 0 1 0,
 atom (2,-1,2,0) (-2) 0 0 0,
 atom (2,0,-1,0) (-1) 0 (-1) 0,
 atom (2,0,0,0) 1 0 (-1) 0,
 atom (2,0,1,0) 3 0 1 0,
 atom (2,0,2,0) (-2) 0 0 0,
 atom (2,1,-1,0) 1 0 1 0,
 atom (2,1,0,0) (-1) 0 1 0,
 atom (2,1,1,0) (-3) 0 (-1) 0,
 atom (2,1,2,0) 2 0 0 0
]
def TXData : BiForm := sum [
 atom (-1,-1,-1,0) (-67720) 39240 (-29288) 16968,
 atom (-1,-1,0,0) (-66360) 11800 (-28360) 4520,
 atom (-1,-1,1,0) (-532120) (-410200) (-238600) (-183080),
 atom (-1,-1,2,0) 1014160 617200 453280 276160,
 atom (-1,-1,3,0) 2217920 1276800 991840 571040,
 atom (-1,-1,4,0) (-1616720) (-933280) (-723024) (-417376),
 atom (-1,0,-1,0) (-71480) 40920 (-31416) 17976,
 atom (-1,0,0,0) (-1126120) 573080 (-483800) 244840,
 atom (-1,0,1,0) (-1409640) (-1378840) (-619480) (-622920),
 atom (-1,0,2,0) (-6702480) (-3771280) (-2995840) (-1687520),
 atom (-1,0,3,0) 24933840 14389040 11150800 6434960,
 atom (-1,0,4,0) (-3095360) (-1786960) (-1384288) (-799152),
 atom (-1,1,-1,0) 63960 (-37560) 27160 (-15960),
 atom (-1,1,0,0) (-23800) (-17720) (-19880) (-2600),
 atom (-1,1,1,0) (-1177000) (-595240) (-527480) (-265560),
 atom (-1,1,2,0) (-14463600) (-8380080) (-6468000) (-3747840),
 atom (-1,1,3,0) 18473200 10669040 8261520 4771280,
 atom (-1,1,4,0) 138080 79600 61760 35600,
 atom (-1,2,-1,0) 3760 (-1680) 2128 (-1008),
 atom (-1,2,0,0) 46560 25120 21440 10880,
 atom (-1,2,1,0) 1178720 686240 526880 307040,
 atom (-1,2,2,0) (-381760) (-222720) (-170880) (-99520),
 atom (-1,2,3,0) (-2618320) (-1511440) (-1170960) (-675920),
 atom (-1,2,4,0) 1478640 853680 661264 381776,
 atom (0,-1,-1,0) 70400 (-41760) 30848 (-18272),
 atom (0,-1,0,0) 118400 35840 51840 16640,
 atom (0,-1,1,0) 9600 128480 4160 57440,
 atom (0,-1,2,0) (-675200) (-448640) (-301760) (-200640),
 atom (0,-1,3,0) (-691200) (-389280) (-308800) (-174240),
 atom (0,-1,4,0) 659200 380160 294784 169984,
 atom (0,0,-1,0) 77440 (-41920) 34496 (-18624),
 atom (0,0,0,0) 840640 (-175040) 365760 (-72320),
 atom (0,0,1,0) 1168480 1330720 501600 607200,
 atom (0,0,2,0) (-4666240) (-2884960) (-2094720) (-1285600),
 atom (0,0,3,0) 203520 134080 90880 60160,
 atom (0,0,4,0) 1261760 728000 564288 325568,
 atom (0,1,-1,0) (-63360) 41600 (-27200) 17920,
 atom (0,1,0,0) 128640 82880 63680 33600,
 atom (0,1,1,0) 2360480 1276160 1062880 566720,
 atom (0,1,2,0) (-3642240) (-2048480) (-1628800) (-916320),
 atom (0,1,3,0) 1415520 807840 632480 361440,
 atom (0,1,4,0) (-56640) (-32320) (-25280) (-14400),
 atom (0,2,-1,0) (-7040) 160 (-3648) 352,
 atom (0,2,0,0) (-187840) (-108320) (-85120) (-47840),
 atom (0,2,1,0) (-421280) (-251040) (-188640) (-112160),
 atom (0,2,2,0) 535840 313920 240160 140160,
 atom (0,2,3,0) 850080 490240 380320 219200,
 atom (0,2,4,0) (-602560) (-347840) (-269504) (-155584),
 atom (1,-1,-1,0) (-23760) 16080 (-11280) 7504,
 atom (1,-1,0,0) (-17840) (-9840) (-9520) (-3440),
 atom (1,-1,1,0) 137920 29120 62080 13120,
 atom (1,-1,2,0) 18640 48240 10000 20720,
 atom (1,-1,3,0) (-191920) (-119920) (-86320) (-53360),
 atom (1,-1,4,0) 83680 48800 37280 21792,
 atom (1,0,-1,0) (-32880) 12720 (-15600) 6128,
 atom (1,0,0,0) (-4640) (-79840) (-19040) (-26080),
 atom (1,0,1,0) 446720 161120 181280 84800,
 atom (1,0,2,0) 369040 301840 172880 129680,
 atom (1,0,3,0) (-499920) (-301520) (-222800) (-134800),
 atom (1,0,4,0) 160320 93120 71680 41664,
 atom (1,1,-1,0) 14640 (-19440) 6960 (-8880),
 atom (1,1,0,0) (-135760) (-66960) (-59600) (-30800),
 atom (1,1,1,0) 175680 119680 73920 55360,
 atom (1,1,2,0) (-105840) (-92240) (-51120) (-39760),
 atom (1,1,3,0) 194320 120720 87440 53520,
 atom (1,1,4,0) (-7040) (-4480) (-2880) (-1920),
 atom (1,2,-1,0) 9120 3360 4320 1376,
 atom (1,2,0,0) 70400 41600 32320 18240,
 atom (1,2,1,0) (-114400) (-61600) (-50400) (-27680),
 atom (1,2,2,0) (-151200) (-90400) (-67680) (-40160),
 atom (1,2,3,0) 243200 140800 108480 63040,
 atom (1,2,4,0) (-76640) (-44320) (-34400) (-19872),
 atom (2,-1,-1,0) 3200 (-2400) 1792 (-1312),
 atom (2,-1,0,0) (-1600) 3200 0 960,
 atom (2,-1,1,0) (-800) 8000 (-800) 3840,
 atom (2,-1,2,0) 8800 (-7200) 3040 (-2720),
 atom (2,-1,3,0) (-10400) (-1600) (-4320) (-960),
 atom (2,-1,4,0) 3200 1600 1536 704,
 atom (2,0,-1,0) 6400 (-960) 3264 (-704),
 atom (2,0,0,0) (-84320) 42080 (-28320) 13280,
 atom (2,0,1,0) 40960 (-8640) 32640 (-12160),
 atom (2,0,2,0) 26720 13120 12320 5760,
 atom (2,0,3,0) (-32160) (-14560) (-14240) (-6560),
 atom (2,0,4,0) 6080 3200 2752 1408,
 atom (2,1,-1,0) 0 3840 (-320) 1920,
 atom (2,1,0,0) (-1920) (-9920) (-1920) (-3840),
 atom (2,1,1,0) (-640) 4960 640 1760,
 atom (2,1,2,0) (-24480) (-7680) (-8160) (-4800),
 atom (2,1,3,0) 15040 5440 6400 2560,
 atom (2,1,4,0) (-320) 0 (-320) 0,
 atom (2,2,-1,0) (-3200) (-1440) (-1472) (-608),
 atom (2,2,0,0) 8320 4320 3520 2080,
 atom (2,2,1,0) 4640 1440 1760 800,
 atom (2,2,2,0) (-18720) (-9920) (-8480) (-4480),
 atom (2,2,3,0) 12960 7360 5920 3200,
 atom (2,2,4,0) (-2880) (-1600) (-1216) (-704),
 atom (3,-1,-1,0) (-520) (-120) (-232) 8,
 atom (3,-1,0,0) (-120) (-840) (-40) (-280),
 atom (3,-1,1,0) 760 120 360 (-120),
 atom (3,-1,2,0) (-480) 1440 (-240) 400,
 atom (3,-1,3,0) 240 (-720) 80 (-240),
 atom (3,-1,4,0) (-80) 0 (-16) 64,
 atom (3,0,-1,0) (-440) (-40) (-184) 56,
 atom (3,0,0,0) 9320 (-7000) 3160 (-2280),
 atom (3,0,1,0) (-7160) 3800 (-6440) 3880,
 atom (3,0,2,0) 6880 (-2400) 720 560,
 atom (3,0,3,0) (-640) (-800) 0 (-320),
 atom (3,0,4,0) 0 80 (-32) 48,
 atom (3,1,-1,0) 600 200 280 40,
 atom (3,1,0,0) (-1240) 680 (-360) 280,
 atom (3,1,1,0) 2120 (-440) 1240 120,
 atom (3,1,2,0) (-1760) (-1280) (-1200) (-240),
 atom (3,1,3,0) 1280 640 (-160) 160,
 atom (3,1,4,0) 160 80 0 (-80),
 atom (3,2,-1,0) (-80) (-80) (-48) (-48),
 atom (3,2,0,0) 160 160 0 0,
 atom (3,2,1,0) 320 320 0 0,
 atom (3,2,2,0) (-160) (-160) (-160) (-160),
 atom (3,2,3,0) 80 80 80 80,
 atom (3,2,4,0) (-80) (-80) 16 16
]
def TYData : BiForm := sum [
 atom (-1,-1,-1,0) 35880 (-20760) 19000 (-10984),
 atom (-1,-1,0,0) 14680 (-11560) 10280 (-7320),
 atom (-1,-1,1,0) (-102040) 1080 (-47800) 1720,
 atom (-1,-1,2,0) (-61680) (-59840) (-28320) (-26320),
 atom (-1,-1,3,0) 7040 7120 3120 3200,
 atom (-1,-1,4,0) 37920 21760 16960 9728,
 atom (-1,0,-1,0) (-79920) 46160 (-39920) 23056,
 atom (-1,0,0,0) (-49120) 26240 (-27680) 15040,
 atom (-1,0,1,0) (-32240) (-144720) (-11920) (-66160),
 atom (-1,0,2,0) (-47280) 14160 (-19760) 5520,
 atom (-1,0,3,0) 269440 151520 120640 67680,
 atom (-1,0,4,0) (-126480) (-72880) (-56560) (-32592),
 atom (-1,1,-1,0) (-4080) 2320 (-960) 544,
 atom (-1,1,0,0) (-9880) 1560 (-3560) 200,
 atom (-1,1,1,0) (-118160) (-71280) (-53760) (-31360),
 atom (-1,1,2,0) (-85320) (-52760) (-38200) (-23560),
 atom (-1,1,3,0) 141760 82880 63440 37040,
 atom (-1,1,4,0) (-25320) (-14680) (-11320) (-6568),
 atom (0,-1,-1,0) (-164880) 95520 (-86896) 50272,
 atom (0,-1,0,0) (-2059600) 1196480 (-1040240) 603840,
 atom (0,-1,1,0) 902400 (-724240) 370560 (-304720),
 atom (0,-1,2,0) (-746400) (-199680) (-333120) (-89600),
 atom (0,-1,3,0) 3160400 1802640 1413520 806000,
 atom (0,-1,4,0) (-148640) (-84960) (-66528) (-37984),
 atom (0,0,-1,0) 362400 (-209440) 181024 (-104608),
 atom (0,0,0,0) 203200 (-101120) 120000 (-62080),
 atom (0,0,1,0) 34400 616160 7840 279840,
 atom (0,0,2,0) 220000 (-94880) 89440 (-37280),
 atom (0,0,3,0) (-1051200) (-583360) (-471360) (-260160),
 atom (0,0,4,0) 495200 284960 221472 127456,
 atom (0,1,-1,0) 16320 (-9200) 3616 (-2032),
 atom (0,1,0,0) 40000 (-8080) 17760 (-3600),
 atom (0,1,1,0) 149600 81840 68480 35600,
 atom (0,1,2,0) 2937600 1718880 1313600 768960,
 atom (0,1,3,0) (-527200) (-311040) (-236160) (-138880),
 atom (0,1,4,0) 98960 57520 44208 25744,
 atom (1,-1,-1,0) 124560 (-72480) 64176 (-37216),
 atom (1,-1,0,0) 1089200 (-614720) 559600 (-316640),
 atom (1,-1,1,0) (-1351200) 727760 (-499200) 264880,
 atom (1,-1,2,0) (-126000) (-413680) (-45680) (-191440),
 atom (1,-1,3,0) 53200 69040 22640 30960,
 atom (1,-1,4,0) 26080 13440 11808 5952,
 atom (1,0,-1,0) (-256320) 148800 (-128064) 74304,
 atom (1,0,0,0) (-72000) 9280 (-64320) 22720,
 atom (1,0,1,0) 358400 (-301440) 151360 (-129600),
 atom (1,0,2,0) (-182400) 173120 (-66560) 68800,
 atom (1,0,3,0) 166400 59840 78080 24640,
 atom (1,0,4,0) (-84160) (-46720) (-37632) (-20928),
 atom (1,1,-1,0) (-3600) 1920 144 (-64),
 atom (1,1,0,0) (-14800) 9920 (-6160) 4320,
 atom (1,1,1,0) (-272000) (-138960) (-121920) (-61520),
 atom (1,1,2,0) 178800 76880 81840 34160,
 atom (1,1,3,0) (-131600) (-65040) (-57520) (-29520),
 atom (1,1,4,0) (-16000) (-9920) (-7008) (-4512),
 atom (2,-1,-1,0) (-34320) 19680 (-17264) 9888,
 atom (2,-1,0,0) (-128080) 79040 (-69680) 42880,
 atom (2,-1,1,0) 314240 (-163920) 113600 (-57040),
 atom (2,-1,2,0) (-104320) 64960 (-65760) 39680,
 atom (2,-1,3,0) 4560 (-18480) 2320 (-9040),
 atom (2,-1,4,0) 1760 2080 928 1184,
 atom (2,0,-1,0) 64800 (-38560) 32416 (-19232),
 atom (2,0,0,0) (-9280) 10240 7360 (-1920),
 atom (2,0,1,0) (-144160) 67680 (-55520) 25760,
 atom (2,0,2,0) 77280 (-62240) 31200 (-25120),
 atom (2,0,3,0) 13760 25920 2240 13760,
 atom (2,0,4,0) (-8480) (-6240) (-4192) (-2976),
 atom (2,1,-1,0) (-1920) 400 (-1056) 272,
 atom (2,1,0,0) 5280 (-1840) 3200 (-880),
 atom (2,1,1,0) 4160 (-4080) 4640 (-1360),
 atom (2,1,2,0) 320 11840 2240 7520,
 atom (2,1,3,0) (-2560) (-7520) (-160) (-1760),
 atom (2,1,4,0) (-2480) (-1040) (-1168) (-304),
 atom (3,-1,-1,0) 3240 (-1800) 1592 (-888),
 atom (3,-1,0,0) (-2600) 1000 (-760) 120,
 atom (3,-1,1,0) (-6600) 3800 (-2760) 1400,
 atom (3,-1,2,0) 8000 (-3600) 3440 (-1440),
 atom (3,-1,3,0) (-2800) 800 (-1280) 560,
 atom (3,-1,4,0) 320 0 96 (-64),
 atom (3,0,-1,0) (-5520) 3440 (-2768) 1712,
 atom (3,0,0,0) 4000 (-1600) 480 0,
 atom (3,0,1,0) 12400 (-7600) 3920 (-2640),
 atom (3,0,2,0) (-11600) 6000 (-5200) 2480,
 atom (3,0,3,0) 3200 (-800) 2240 (-800),
 atom (3,0,4,0) (-560) (-80) (-144) 16,
 atom (3,1,-1,0) 480 (-80) 208 (-32),
 atom (3,1,0,0) (-600) 200 (-520) 120,
 atom (3,1,1,0) (-400) 0 (-800) 80,
 atom (3,1,2,0) 2200 (-600) 840 (-200),
 atom (3,1,3,0) (-1200) 400 (-160) 160,
 atom (3,1,4,0) 40 (-40) 24 (-56)
]
def TZData : BiForm := sum [
 atom (-1,-1,-1,0) 5200 (-3360) 2080 (-1360),
 atom (-1,-1,0,0) (-4800) 5280 (-3040) 2880,
 atom (-1,-1,1,0) 78000 39360 33920 18160,
 atom (-1,-1,2,0) (-92800) (-53280) (-41760) (-23680),
 atom (-1,-1,3,0) 28800 16640 12880 7440,
 atom (-1,0,-1,0) 6000 (-3840) 2480 (-1600),
 atom (-1,0,0,0) (-8000) 5120 (-4320) 2720,
 atom (-1,0,1,0) 34000 13440 14400 6480,
 atom (-1,0,2,0) (-36000) (-20320) (-16320) (-8960),
 atom (-1,0,3,0) 11000 6360 4920 2840,
 atom (-1,1,-1,0) (-4400) 2880 (-1680) 1120,
 atom (-1,1,0,0) 1600 (-5440) 1760 (-3040),
 atom (-1,1,1,0) (-122000) (-65280) (-53440) (-29840),
 atom (-1,1,2,0) 149600 86240 67200 38400,
 atom (-1,1,3,0) (-46600) (-26920) (-20840) (-12040),
 atom (-1,2,-1,0) (-800) 480 (-400) 240,
 atom (-1,2,0,0) 3200 160 1280 160,
 atom (-1,2,1,0) 44000 25920 19520 11680,
 atom (-1,2,2,0) (-56800) (-32960) (-25440) (-14720),
 atom (-1,2,3,0) 17800 10280 7960 4600,
 atom (0,-1,-1,0) (-20480) 14480 (-8320) 6000,
 atom (0,-1,0,0) 14240 (-27840) 9760 (-14400),
 atom (0,-1,1,0) (-308720) (-151680) (-133680) (-70400),
 atom (0,-1,2,0) 371360 213440 167840 94400,
 atom (0,-1,3,0) (-116080) (-67120) (-51920) (-30000),
 atom (0,0,-1,0) (-165600) 98320 (-98880) 58320,
 atom (0,0,0,0) 72800 (-62560) 27680 (-25120),
 atom (0,0,1,0) (-1391200) (-772720) (-624160) (-344560),
 atom (0,0,2,0) 190400 111360 87040 48640,
 atom (0,0,3,0) 1049200 605520 469200 270800,
 atom (0,1,-1,0) 8160 (-7440) 4960 (-4080),
 atom (0,1,0,0) (-18880) 16320 (-11840) 9280,
 atom (0,1,1,0) (-183760) (-155360) (-88400) (-65760),
 atom (0,1,2,0) (-675520) (-384320) (-304640) (-170560),
 atom (0,1,3,0) (-1931440) (-1115440) (-863760) (-498800),
 atom (0,2,-1,0) 3520 (-2240) 1760 (-1120),
 atom (0,2,0,0) (-20160) (-3680) (-8320) (-2080),
 atom (0,2,1,0) (-163520) (-96960) (-72320) (-43840),
 atom (0,2,2,0) 219360 127680 98400 56960,
 atom (0,2,3,0) (-69680) (-40240) (-31120) (-18000),
 atom (1,-1,-1,0) 4080 (-7200) 2160 (-3520),
 atom (1,-1,0,0) 15360 32800 6720 14560,
 atom (1,-1,1,0) 64720 16000 25840 9120,
 atom (1,-1,2,0) (-93760) (-55200) (-45120) (-22560),
 atom (1,-1,3,0) 32480 19200 14560 8480,
 atom (1,0,-1,0) 82800 (-52320) 51120 (-31680),
 atom (1,0,0,0) (-60000) 105760 (-2400) 32800,
 atom (1,0,1,0) 30400 (-43280) 35520 (-33680),
 atom (1,0,2,0) (-239200) (-129760) (-108320) (-55520),
 atom (1,0,3,0) (-160000) (-92320) (-72160) (-41760),
 atom (1,1,-1,0) 4240 3680 400 2560,
 atom (1,1,0,0) 46880 9760 19360 5280,
 atom (1,1,1,0) (-123040) (-39280) (-51360) (-20720),
 atom (1,1,2,0) 421920 238240 193120 103200,
 atom (1,1,3,0) (-230560) (-132320) (-102080) (-58720),
 atom (1,2,-1,0) (-1920) 1920 (-960) 960,
 atom (1,2,0,0) 32160 11840 13920 5760,
 atom (1,2,1,0) (-5680) (-720) (-3280) 400,
 atom (1,2,2,0) (-25760) (-16640) (-12000) (-7040),
 atom (1,2,3,0) 11680 6720 5120 3040,
 atom (2,-1,-1,0) (-320) (-240) (-320) 240,
 atom (2,-1,0,0) (-6240) (-9280) (-3040) (-3520),
 atom (2,-1,1,0) 3920 7040 2320 2560,
 atom (2,-1,2,0) 1440 2880 1440 320,
 atom (2,-1,3,0) (-1520) (-1840) (-720) (-560),
 atom (2,0,-1,0) (-12000) 5520 (-7360) 3920,
 atom (2,0,0,0) 23200 (-19360) 4320 (-4320),
 atom (2,0,1,0) (-33600) (-12720) (-20480) (-3760),
 atom (2,0,2,0) 48000 26560 17600 8640,
 atom (2,0,3,0) (-9200) (-5680) (-8080) (-4400),
 atom (2,1,-1,0) (-3360) (-400) (-1120) (-560),
 atom (2,1,0,0) 15680 12800 8000 5120,
 atom (2,1,1,0) (-27440) (-20800) (-11120) (-7680),
 atom (2,1,2,0) 13120 6400 8320 6400,
 atom (2,1,3,0) (-6160) (-3600) (-240) (-80),
 atom (2,2,-1,0) (-320) (-960) (-160) (-480),
 atom (2,2,0,0) (-5440) (-1120) (-2560) (-800),
 atom (2,2,1,0) 11520 5760 4800 1920,
 atom (2,2,2,0) (-6560) (-2880) (-3360) (-1920),
 atom (2,2,3,0) 1680 1040 560 240,
 atom (3,-1,-1,0) 160 320 80 80,
 atom (3,-1,0,0) 320 640 160 160,
 atom (3,-1,1,0) (-160) (-320) (-80) (-80),
 atom (3,-1,2,0) (-320) (-640) (-160) (-160),
 atom (3,-1,3,0) 160 320 80 80,
 atom (3,0,-1,0) 0 160 0 0,
 atom (3,0,0,0) 800 1120 320 320,
 atom (3,0,1,0) (-400) (-560) (-320) (-320),
 atom (3,0,2,0) 0 (-320) (-160) (-160),
 atom (3,0,3,0) 200 360 40 40,
 atom (3,1,-1,0) (-320) (-480) (-160) (-160),
 atom (3,1,0,0) 160 (-160) 0 0,
 atom (3,1,1,0) (-80) 80 (-160) (-160),
 atom (3,1,2,0) 640 960 160 160,
 atom (3,1,3,0) (-120) (-280) (-120) (-120),
 atom (3,2,-1,0) 160 160 80 80,
 atom (3,2,0,0) (-480) (-480) (-160) (-160),
 atom (3,2,1,0) 240 240 240 240,
 atom (3,2,2,0) (-320) (-320) 0 0,
 atom (3,2,3,0) (-40) (-40) 40 40
]
def RHData : BiForm := sum [
 atom (-1,-1,-1,0) (-106560) 60480 (-32832) 18496,
 atom (-1,-1,0,0) (-225920) 22080 (-84480) 320,
 atom (-1,-1,1,0) (-2224640) (-1479040) (-1009920) (-652800),
 atom (-1,-1,2,0) 3438720 2016320 1532800 904640,
 atom (-1,-1,3,0) 9015040 5202240 4031360 2326720,
 atom (-1,-1,4,0) (-6315200) (-3646080) (-2824256) (-1630592),
 atom (-1,0,-1,0) (-581600) 332960 (-275424) 157728,
 atom (-1,0,0,0) (-4732960) 2417760 (-2063200) 1050400,
 atom (-1,0,1,0) (-5631520) (-6040480) (-2468000) (-2730400),
 atom (-1,0,2,0) (-27143040) (-15109760) (-12127680) (-6763840),
 atom (-1,0,3,0) 100857120 58187680 45105440 26021920,
 atom (-1,0,4,0) (-12887360) (-7439360) (-5763392) (-3326976),
 atom (-1,1,-1,0) 221920 (-129440) 98080 (-57184),
 atom (-1,1,0,0) (-128320) (-86400) (-86720) (-21760),
 atom (-1,1,1,0) (-5668640) (-2927200) (-2538720) (-1307040),
 atom (-1,1,2,0) (-57597280) (-33386400) (-25756000) (-14932000),
 atom (-1,1,3,0) 74273440 42900000 33216480 19185120,
 atom (-1,1,4,0) 451040 259680 201760 116128,
 atom (-1,2,-1,0) 11840 (-4800) 6912 (-3072),
 atom (-1,2,0,0) 199040 101120 90880 44160,
 atom (-1,2,1,0) 4890880 2848640 2185600 1274880,
 atom (-1,2,2,0) (-1754240) (-1022720) (-785280) (-456960),
 atom (-1,2,3,0) (-10402080) (-6004640) (-4652000) (-2685280),
 atom (-1,2,4,0) 5914560 3414720 2645056 1527104,
 atom (0,-1,-1,0) (-459840) 272960 (-257472) 152000,
 atom (0,-1,0,0) (-7707840) 4817920 (-3914560) 2424320,
 atom (0,-1,1,0) 2413120 (-2989760) 964160 (-1270720),
 atom (0,-1,2,0) (-4200960) (-1739520) (-1868160) (-783360),
 atom (0,-1,3,0) 9412480 5384960 4211200 2407040,
 atom (0,-1,4,0) 2042240 1180800 913024 528000,
 atom (0,0,-1,0) 1096960 (-612160) 466560 (-259648),
 atom (0,0,0,0) 4466560 (-1354880) 2053760 (-638080),
 atom (0,0,1,0) (-753280) 4696640 (-458880) 2169920,
 atom (0,0,2,0) (-17023360) (-11473920) (-7672960) (-5096960),
 atom (0,0,3,0) 806080 624960 354880 283200,
 atom (0,0,4,0) 7027840 4051840 3143040 1812096,
 atom (0,1,-1,0) (-155520) 99840 (-74496) 47232,
 atom (0,1,0,0) 599040 364480 278400 157120,
 atom (0,1,1,0) 9305280 4810560 4171840 2146240,
 atom (0,1,2,0) (-5520640) (-2855680) (-2479360) (-1271680),
 atom (0,1,3,0) (-4172480) (-2474560) (-1869760) (-1104960),
 atom (0,1,4,0) 169280 100800 75712 45376,
 atom (0,2,-1,0) (-14080) (-8320) (-7552) (-3072),
 atom (0,2,0,0) (-832000) (-448000) (-373760) (-199680),
 atom (0,2,1,0) (-2339200) (-1392000) (-1043840) (-624000),
 atom (0,2,2,0) 3020800 1766400 1354240 788480,
 atom (0,2,3,0) 3121600 1800000 1396800 804800,
 atom (0,2,4,0) (-2410240) (-1391360) (-1078016) (-622336),
 atom (1,-1,-1,0) 419520 (-254400) 220224 (-132928),
 atom (1,-1,0,0) 4346880 (-2367040) 2227200 (-1222080),
 atom (1,-1,1,0) (-4594240) 3091520 (-1645120) 1148480,
 atom (1,-1,2,0) (-804480) (-1682560) (-323200) (-773120),
 atom (1,-1,3,0) (-424960) (-126720) (-196480) (-55680),
 atom (1,-1,4,0) 439040 248960 196352 110976,
 atom (1,0,-1,0) (-825600) 436800 (-370176) 195008,
 atom (1,0,0,0) (-546560) 140800 (-343040) 117760,
 atom (1,0,1,0) 3342080 (-734400) 1472640 (-313920),
 atom (1,0,2,0) (-210240) 1380800 (-8000) 571840,
 atom (1,0,3,0) (-1974080) (-1336000) (-867520) (-607680),
 atom (1,0,4,0) 304640 185600 136192 82944,
 atom (1,1,-1,0) 61120 (-55360) 30016 (-25536),
 atom (1,1,0,0) (-414720) (-189120) (-185600) (-84800),
 atom (1,1,1,0) (-877440) (-234240) (-397440) (-107520),
 atom (1,1,2,0) 1979520 891520 895360 390400,
 atom (1,1,3,0) (-671360) (-306560) (-288640) (-138880),
 atom (1,1,4,0) (-92160) (-57600) (-39552) (-25728),
 atom (1,2,-1,0) 28800 21120 13440 9344,
 atom (1,2,0,0) 410240 213760 184960 96000,
 atom (1,2,1,0) (-480320) (-249280) (-214720) (-109120),
 atom (1,2,2,0) (-707840) (-428160) (-318720) (-188800),
 atom (1,2,3,0) 1019520 590080 454400 264320,
 atom (1,2,4,0) (-306560) (-177280) (-137600) (-79488),
 atom (2,-1,-1,0) (-125760) 68160 (-63168) 35264,
 atom (2,-1,0,0) (-543680) 291840 (-290880) 161280,
 atom (2,-1,1,0) 1269440 (-595520) 460480 (-202560),
 atom (2,-1,2,0) (-376320) 242560 (-245120) 149120,
 atom (2,-1,3,0) (-29440) (-87680) (-10880) (-42240),
 atom (2,-1,4,0) 19840 14720 9856 7552,
 atom (2,0,-1,0) 236800 (-136000) 113280 (-64064),
 atom (2,0,0,0) (-281600) 131840 (-66560) 28160,
 atom (2,0,1,0) (-547200) 185280 (-173440) 39360,
 atom (2,0,2,0) 608000 (-90240) 244480 (-42880),
 atom (2,0,3,0) (-110400) 22720 (-80320) 11200,
 atom (2,0,4,0) (-9600) (-12160) (-5760) (-6272),
 atom (2,1,-1,0) (-21120) 15360 (-9984) 6528,
 atom (2,1,0,0) 76160 4160 37120 1600,
 atom (2,1,1,0) (-95680) (-79680) (-23360) (-29120),
 atom (2,1,2,0) (-44160) 42240 9600 36480,
 atom (2,1,3,0) 25280 (-22720) 24000 2880,
 atom (2,1,4,0) (-11200) (-4160) (-5952) (-1216),
 atom (2,2,-1,0) (-14080) (-9600) (-6528) (-4352),
 atom (2,2,0,0) 11520 12800 3840 5120,
 atom (2,2,1,0) 64640 28800 26240 10880,
 atom (2,2,2,0) (-101120) (-51200) (-47360) (-25600),
 atom (2,2,3,0) 58560 33600 25920 13760,
 atom (2,2,4,0) (-11520) (-6400) (-4864) (-2816),
 atom (3,-1,-1,0) 11520 (-6400) 5760 (-3200),
 atom (3,-1,0,0) (-9600) 3200 (-2560) 0,
 atom (3,-1,1,0) (-24000) 14400 (-9920) 4800,
 atom (3,-1,2,0) 28800 (-11200) 12160 (-4800),
 atom (3,-1,3,0) (-9600) 1600 (-4480) 1600,
 atom (3,-1,4,0) 960 0 320 0,
 atom (3,0,-1,0) (-23840) 14240 (-11808) 7072,
 atom (3,0,0,0) 56480 (-29920) 15840 (-7840),
 atom (3,0,1,0) 19360 (-17440) (-11360) 3680,
 atom (3,0,2,0) (-18880) 13120 (-18560) 11520,
 atom (3,0,3,0) 11040 (-4960) 9120 (-4320),
 atom (3,0,4,0) (-2240) 0 (-704) 256,
 atom (3,1,-1,0) 3040 (-1440) 1312 (-608),
 atom (3,1,0,0) (-6720) 2880 (-3520) 1600,
 atom (3,1,1,0) 6560 (-1440) 1120 160,
 atom (3,1,2,0) 4320 (-3680) (-800) (-1120),
 atom (3,1,3,0) (-160) 3040 (-1760) 800,
 atom (3,1,4,0) 800 160 96 (-544),
 atom (3,2,-1,0) 320 320 128 128,
 atom (3,2,0,0) (-1280) (-1280) (-640) (-640),
 atom (3,2,1,0) 2240 2240 960 960,
 atom (3,2,2,0) (-1920) (-1920) (-640) (-640),
 atom (3,2,3,0) 160 160 480 480,
 atom (3,2,4,0) (-320) (-320) 64 64
]
end A329073.H3
end
section
namespace A329073.H3
open A329105 A329105.ToricGraphMoment A329105.ConcreteGraphMoments
open A329105.BiquadraticCertificate A329105.BiquadraticCertificate.BiForm
open A329073.LaurentGraph A329073.GraphData
open A329073.ProjectedGraphData (rawGraph)
def gterm (w : (ℤ × ℤ × ℤ) →+ ℤ) (Q : BiForm) : BiForm :=
 sub (mul5 PhiData (logDiff (w.comp exponent) Q)) (mul5 Q (logDiff (w.comp exponent) PhiData))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma phi_checked : check (sub (mul5 FForm h2) PhiData) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma tx_checked : check (sub (gterm xWeight Qx) TXData) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma ty_checked : check (sub (gterm yWeight Qy) TYData) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma tz_checked : check (sub (gterm zWeight Qz) TZData) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rh_checked : check (sub (mul5 rawGraph (mul5 h2 h2)) RHData) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma sum_checked : check (sub RHData (scale 4 (add (add TXData TYData) TZData))) = true := by decide +kernel
def h2Cert : BiForm := sub h2 (sum [
 add (add (mono 0 0 0 2) (mono 0 0 1 11)) (add (mono 1 0 0 (-1)) (mono 1 0 1 2)),
 mul5 (const 0 1 0 0) (add (mono 0 0 0 (-1)) (mono 0 0 1 7)),
 mul5 (const 0 0 1 0) (add (add (mono 0 0 0 2) (mono 0 0 1 5)) (mono 1 0 0 (-1))),
 mul5 (const 0 1 0 0) (mul5 (const 0 0 1 0) (add (mono 0 0 0 (-1)) (mono 0 0 1 3)))])
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma h2Cert_checked : check h2Cert = true := by decide +kernel
end A329073.H3
end
section
namespace A329073.H3
open AddMonoidAlgebra A329105 A329105.ToricGraphMoment A329105.ConcreteGraphMoments
open A329105.BiquadraticCertificate A329105.BiquadraticCertificate.BiForm
open A329073.LaurentGraph A329073.GraphData
open A329073.ProjectedGraphData (rawGraph)
noncomputable abbrev Cr : ℝ →+* Tor := singleZeroRingHom
noncomputable def sm (e : ℤ × ℤ × ℤ) : Tor := single e 1
lemma single_eq (e : ℤ × ℤ × ℤ) (r : ℝ) : (single e r : Tor) = Cr r * sm e := by
 rw [sm, show Cr r = single 0 r from rfl, single_mul_single, zero_add, mul_one]
lemma θ_C (w : (ℤ × ℤ × ℤ) →+ ℤ) (r : ℝ) : logDer w (Cr r) = 0 := by
 apply coeff_injective; ext e
 rw [logDer_coeff, coeff_zero, Finsupp.zero_apply]
 change (w e : ℝ) * (single (0 : ℤ × ℤ × ℤ) r).coeff e = 0
 rw [coeff_single_apply]
 split_ifs with h
 · rw [← h, map_zero, Int.cast_zero, zero_mul]
 · rw [mul_zero]
lemma θ_Cmul (w : (ℤ × ℤ × ℤ) →+ ℤ) (r : ℝ) (X : Tor) : logDer w (Cr r * X) = Cr r * logDer w X := by
 rw [Derivation.leibniz, θ_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
lemma conv (w : (ℤ × ℤ × ℤ) →+ ℤ) (c M M' Φ Q : Tor) (hc : logDer w c = 0) (hMM : M * M' = 1) :
   c * M * Φ * logDer w Q - Q * logDer w (c * M * Φ) =
     c * M ^ 2 * (Φ * logDer w (Q * M') - Q * M' * logDer w Φ) := by
 have hθ : M * logDer w M' + M' * logDer w M = 0 := by
   have := congrArg (logDer w) hMM
   rwa [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at this
 simp only [Derivation.leibniz, smul_eq_mul, hc, mul_zero, add_zero]
 linear_combination (-(c * M * Φ * logDer w Q - Q * c * M * logDer w Φ - c * Φ * Q * logDer w M)) * hMM -
   (c * Φ * Q * M) * hθ
lemma rho_N (e0 e1 e2 e3 : ℤ × ℤ × ℤ) (μ a1 a2 a3 : ℝ) (hμ : μ ≠ 0) :
   N (1 - Cr (1 / μ) * single (-e0) 1 * (single e0 μ + single e1 a1 + single e2 a2 + single e3 a3)) ≤
     (|a1| + |a2| + |a3|) / |μ| := by
 have hs (e : ℤ × ℤ × ℤ) (a : ℝ) : Cr (1 / μ) * single (-e0) 1 * single e a = single (e - e0) (a / μ) := by
   rw [show Cr (1 / μ) = (single 0 (1 / μ) : Tor) from rfl, single_mul_single, single_mul_single]
   congr 1
   · abel
   · field_simp
 rw [mul_add, mul_add, mul_add, hs, hs, hs, hs, sub_self, div_self hμ, ← one_def]
 rw [show (1 : Tor) - (1 + single (e1 - e0) (a1 / μ) + single (e2 - e0) (a2 / μ) + single (e3 - e0) (a3 / μ)) =
   -(single (e1 - e0) (a1 / μ) + single (e2 - e0) (a2 / μ) + single (e3 - e0) (a3 / μ)) by ring, N_neg]
 refine ((N_add _ _).trans (add_le_add (N_add _ _) le_rfl)).trans (le_of_eq ?_)
 rw [N_single, N_single, N_single, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_div]
 ring
lemma vH (x y : ℝ) (hx : x ^ 2 = 3) (hy : y ^ 2 = 5) : value x y h2 =
   single (0,0,0) (2 - x + 2 * y - x * y) + single (0,0,1) (11 + 7 * x + 5 * y + 3 * (x * y)) +
     single (1,0,0) (-1 - y) + single (1,0,1) 2 := by
 have h := checked x y h2Cert h2Cert_checked
 simp only [h2Cert, value_sub, value_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
   value_add, value_mul5 x y hx hy, value_const, value_mono, sub_eq_zero] at h
 rw [h]
 simp only [single_eq, map_add, map_sub, map_mul, map_neg, map_intCast, map_one, map_zero, map_ofNat,
   Int.cast_ofNat, Int.cast_one, Int.cast_zero, Int.cast_neg, mul_zero, mul_one, zero_add, add_zero]
 ring
noncomputable def uL : Tor := Cr (1 / 50) * ((FL : Tor) + 50)
lemma decay_u : Decay uL 9 (21 / 25) := by
 refine ⟨by norm_num, by norm_num, by norm_num, fun k => ?_⟩
 rw [uL, mul_pow, ← map_pow]
 refine (N_mul _ _).trans ?_
 rw [show Cr ((1 / 50) ^ k) = (single 0 ((1 / 50) ^ k) : Tor) from rfl, N_single, Real.norm_eq_abs,
   abs_of_pos (by positivity)]
 calc (1 / 50 : ℝ) ^ k * N (((FL : Tor) + 50) ^ k) ≤ (1 / 50) ^ k * (9 * 42 ^ k) :=
       mul_le_mul_of_nonneg_left (N_Lam_pow k) (by positivity)
   _ = 9 * (21 / 25) ^ k := by rw [show (21 / 25 : ℝ) = 1 / 50 * 42 by norm_num, mul_pow]; ring
lemma graph_conj (x y : ℝ) (hx : x ^ 2 = 3) (hy : y ^ 2 = 5) (e0 : ℤ × ℤ × ℤ) (μ q : ℝ) (hμ : μ ≠ 0)
   (hq : q < 1) (hρq : N (1 - Cr (1 / μ) * single (-e0) 1 * value x y h2) ≤ q) :
   HasSum (fun k => wt k * mom k (value x y rawGraph)) 0 := by
 have k0 := checked x y _ phi_checked
 simp only [value_sub, value_mul5 x y hx hy, F_eval x y hx hy, sub_eq_zero] at k0
 have kx := checked x y _ tx_checked
 simp only [gterm, value_sub, value_mul5 x y hx hy, value_log, sub_eq_zero] at kx
 have ky := checked x y _ ty_checked
 simp only [gterm, value_sub, value_mul5 x y hx hy, value_log, sub_eq_zero] at ky
 have kz := checked x y _ tz_checked
 simp only [gterm, value_sub, value_mul5 x y hx hy, value_log, sub_eq_zero] at kz
 have kr := checked x y _ rh_checked
 simp only [value_sub, value_mul5 x y hx hy, sub_eq_zero] at kr
 have ks := checked x y _ sum_checked
 simp only [value_sub, value_add, value_scale, sub_eq_zero] at ks
 have hid : value x y rawGraph * (value x y h2 * value x y h2) = 4 *
     ((FL * value x y h2 * logDer xWeight (value x y Qx) - value x y Qx * logDer xWeight (FL * value x y h2)) +
      (FL * value x y h2 * logDer yWeight (value x y Qy) - value x y Qy * logDer yWeight (FL * value x y h2)) +
      (FL * value x y h2 * logDer zWeight (value x y Qz) - value x y Qz * logDer zWeight (FL * value x y h2))) := by
   rw [kr, ks, ← kx, ← ky, ← kz, ← k0]; push_cast; try ring
 set H := value x y h2
 set R := value x y rawGraph
 set M : Tor := single e0 1
 set M' : Tor := single (-e0) 1
 have hMM : M * M' = 1 := by
   show single e0 1 * single (-e0) 1 = (1 : Tor)
   rw [single_mul_single, add_neg_cancel, mul_one]; exact AddMonoidAlgebra.one_def.symm
 set ρ : Tor := 1 - Cr (1 / μ) * M' * H with hρdef
 set Φh : Tor := (1 - uL) * (1 - ρ)
 have hρ : Decay ρ 1 q := by
   refine ⟨by norm_num, (N_nonneg _).trans hρq, hq, fun k => ?_⟩
   rw [one_mul]; exact (N_pow _ k).trans (pow_le_pow_left₀ (N_nonneg _) hρq k)
 have hFL : (FL : Tor) = Cr (-50) * (1 - uL) := by
   have h1 : Cr (-50) * Cr (1 / 50) = -1 := by
     rw [← map_mul, show (-50 : ℝ) * (1 / 50) = -1 by norm_num, map_neg, map_one]
   rw [uL, mul_sub, mul_one, ← mul_assoc, h1, map_neg, map_ofNat Cr 50]; ring
 have h1ρ : 1 - ρ = Cr (1 / μ) * M' * H := by rw [hρdef]; ring
 have hH : H = Cr μ * M * (1 - ρ) := by
   rw [h1ρ, show Cr μ * M * (Cr (1 / μ) * M' * H) = Cr μ * Cr (1 / μ) * (M * M') * H by ring, ← map_mul,
     mul_one_div_cancel hμ, map_one, hMM]; ring
 have hΦ : (FL : Tor) * H = Cr (-50 * μ) * M * Φh := by
   rw [hFL, hH, map_mul]; ring
 rw [hΦ] at hid
 have hc (w : (ℤ × ℤ × ℤ) →+ ℤ) : logDer w (Cr (-50 * μ)) = 0 := θ_C w _
 rw [conv _ _ M M' Φh _ (hc _) hMM, conv _ _ M M' Φh _ (hc _) hMM, conv _ _ M M' Φh _ (hc _) hMM] at hid
 set P := fun (Q : BiForm) => Cr (-200 / μ) * (value x y Q * M')
 have hE (w : (ℤ × ℤ × ℤ) →+ ℤ) (Q : BiForm) : Φh * logDer w (P Q) - P Q * logDer w Φh =
     Cr (-200 / μ) * (Φh * logDer w (value x y Q * M') - value x y Q * M' * logDer w Φh) := by
   simp only [P, θ_Cmul]; ring
 have hconst : (4 : Tor) * Cr (1 / μ) ^ 2 * Cr (-50 * μ) = Cr (-200 / μ) := by
   rw [show (4 : Tor) = Cr 4 from (map_ofNat Cr 4).symm, ← map_pow, ← map_mul, ← map_mul]; congr 1; field_simp; try ring
 have hMM2 : M' ^ 2 * M ^ 2 = 1 := by rw [← mul_pow, mul_comm, hMM, one_pow]
 have hgood : Good uL ρ ((1 - ρ) ^ 2 * R) := by
   have heq : (1 - ρ) ^ 2 * R = (Φh * logDer xWeight (P Qx) - P Qx * logDer xWeight Φh) +
       (Φh * logDer yWeight (P Qy) - P Qy * logDer yWeight Φh) +
       (Φh * logDer zWeight (P Qz) - P Qz * logDer zWeight Φh) := by
     rw [hE, hE, hE, h1ρ, ← hconst]
     linear_combination (Cr (1 / μ) ^ 2 * M' ^ 2) * hid +
       (4 * Cr (1 / μ) ^ 2 * Cr (-50 * μ) * (Φh * logDer xWeight (value x y Qx * M') -
         value x y Qx * M' * logDer xWeight Φh + (Φh * logDer yWeight (value x y Qy * M') -
         value x y Qy * M' * logDer yWeight Φh) + (Φh * logDer zWeight (value x y Qz * M') -
         value x y Qz * M' * logDer zWeight Φh))) * hMM2
   rw [heq]
   exact good_add (good_add (good_exact decay_u hρ _ _) (good_exact decay_u hρ _ _)) (good_exact decay_u hρ _ _)
 have hT := (double_tele decay_u hρ R hgood).mul_left (1 / 2500)
 simp only [mul_zero] at hT
 refine hs_eq hT (fun k => ?_) rfl
 have : ct (uL ^ k * R) = (1 / 50) ^ k * mom k R := by
   rw [uL, mul_pow, ← map_pow, mul_assoc, ct, show Cr ((1 / 50) ^ k) = (single 0 ((1 / 50) ^ k) : Tor) from rfl,
     coeff_single_zero_mul, mom]
 rw [this, wt, pow_add, div_pow, one_pow]
 field_simp
 try ring
end A329073.H3
end
section
namespace A329073.H3
open AddMonoidAlgebra
lemma T_differentiable (k : ℕ) {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) :
   Differentiable ℂ (fun w => T k (f w) (g w)) := by
 unfold T
 exact Differentiable.fun_sum fun i _ => by fun_prop
lemma T_differentiable_real (k : ℕ) {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
   Differentiable ℝ (fun w => T k (f w) (g w)) := by
 unfold T
 exact Differentiable.fun_sum fun i _ => by fun_prop
lemma ck_differentiable (k : ℕ) : Differentiable ℂ (fun w : ℂ => ck k w) := by
 unfold ck
 exact (T_differentiable k differentiable_id (differentiable_const _)).mul
   ((T_differentiable k (differentiable_id.add_const _) (differentiable_id.add_const _)).pow 2)
lemma ck_differentiable_real (k : ℕ) : Differentiable ℝ (fun w : ℝ => ck k w) := by
 unfold ck
 exact (T_differentiable_real k differentiable_id (differentiable_const _)).mul
   ((T_differentiable_real k (differentiable_id.add_const _) (differentiable_id.add_const _)).pow 2)
noncomputable def Fc (k : ℕ) (w : ℂ) : ℂ := ck k w / lam w ^ k
def disc : Set ℂ := Metric.ball (-4) (1 / 100)
private lemma disc_bounds {w : ℂ} (hw : w ∈ disc) :
   ‖w‖ ≤ 4 + 1 / 100 ∧ ‖w + 3‖ ≤ 1 + 1 / 100 ∧ ‖w + 5‖ ≤ 1 + 1 / 100 ∧
     (1 - 1 / 100) * (5 - 1 / 100) ^ 2 * (2 - 1 / 100) ≤ ‖lam w‖ := by
 have h : ‖w + 4‖ < 1 / 100 := by
   have := Metric.mem_ball.mp hw; rwa [dist_eq_norm, sub_neg_eq_add] at this
 have n4 : ‖(4 : ℂ)‖ = 4 := by norm_num
 have n1 : ‖(1 : ℂ)‖ = 1 := by norm_num
 have n5 : ‖(5 : ℂ)‖ = 5 := by norm_num
 have n2 : ‖(2 : ℂ)‖ = 2 := by norm_num
 have a1 : ‖w‖ ≤ ‖w + 4‖ + 4 := by
   have := norm_sub_le (w + 4) 4; rw [add_sub_cancel_right, n4] at this; exact this
 have a2 : ‖w + 3‖ ≤ ‖w + 4‖ + 1 := by
   have := norm_sub_le (w + 4) 1; rw [n1, show w + 4 - 1 = w + 3 by ring] at this; exact this
 have a3 : ‖w + 5‖ ≤ ‖w + 4‖ + 1 := by
   have := norm_add_le (w + 4) 1; rw [n1, show w + 4 + 1 = w + 5 by ring] at this; exact this
 have b1 : 1 - ‖w + 4‖ ≤ ‖w + 3‖ := by
   have := norm_sub_norm_le (1 : ℂ) (-(w + 3)); rw [n1, norm_neg, show (1 : ℂ) - -(w + 3) = w + 4 by ring] at this
   linarith
 have b2 : 5 - ‖w + 4‖ ≤ ‖w - 1‖ := by
   have := norm_sub_norm_le (5 : ℂ) (-(w - 1)); rw [n5, norm_neg, show (5 : ℂ) - -(w - 1) = w + 4 by ring] at this
   linarith
 have b3 : 2 - ‖w + 4‖ ≤ ‖w + 2‖ := by
   have := norm_sub_norm_le (2 : ℂ) (-(w + 2)); rw [n2, norm_neg, show (2 : ℂ) - -(w + 2) = w + 4 by ring] at this
   linarith
 refine ⟨by linarith, by linarith, by linarith, ?_⟩
 unfold lam; rw [norm_mul, norm_mul, norm_pow]
 have c1 : (1 - 1 / 100 : ℝ) ≤ ‖w + 3‖ := by linarith
 have c2 : (5 - 1 / 100 : ℝ) ≤ ‖w - 1‖ := by linarith
 have c3 : (2 - 1 / 100 : ℝ) ≤ ‖w + 2‖ := by linarith
 have c2' : (5 - 1 / 100 : ℝ) ^ 2 ≤ ‖w - 1‖ ^ 2 := pow_le_pow_left₀ (by norm_num) c2 2
 exact mul_le_mul (mul_le_mul c1 c2' (by norm_num) (norm_nonneg _)) c3 (by norm_num) (by positivity)
lemma lam_ne_zero {w : ℂ} (hw : w ∈ disc) : lam w ≠ 0 := by
 have := (disc_bounds hw).2.2.2
 intro h; rw [h, norm_zero] at this; norm_num at this
lemma Fc_le (k : ℕ) {w : ℂ} (hw : w ∈ disc) : ‖Fc k w‖ ≤ (151 / 50) ^ 2 * (9 / 10) ^ k := by
 obtain ⟨h1, h2, h3, h4⟩ := disc_bounds hw
 set L : ℝ := (1 - 1 / 100) * (5 - 1 / 100) ^ 2 * (2 - 1 / 100)
 have hL : 0 < L := by norm_num [L]
 have tX : ‖T k w 1‖ ≤ (6 + 1 / 100) ^ k := by
   refine (T_le _ _ k).trans ((N_pow _ k).trans (pow_le_pow_left₀ (N_nonneg _) ((N_tri _ _).trans ?_) k))
   rw [norm_one]; linarith
 set c := w + 3
 have hM : N (tri c c) ≤ 151 / 50 := (N_tri _ _).trans (by linarith)
 have hQ : N (tri c c ^ 2) ≤ 1 + 2 * (1 + 1 / 100) + 4 * (1 + 1 / 100) ^ 2 := by
   refine (N_sq_tri c).trans ?_
   have e1 : ‖c ^ 2 + 2 * c‖ ≤ (1 + 1 / 100) ^ 2 := by
     rw [show c ^ 2 + 2 * c = c * (w + 5) by ring]
     calc ‖c * (w + 5)‖ = ‖c‖ * ‖w + 5‖ := norm_mul _ _
       _ ≤ (1 + 1 / 100) * (1 + 1 / 100) := mul_le_mul h2 h3 (norm_nonneg _) (by norm_num)
       _ = (1 + 1 / 100) ^ 2 := by ring
   have e2 : ‖c‖ ^ 2 ≤ (1 + 1 / 100) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
   simp only [norm_one, norm_mul, norm_pow, Complex.norm_ofNat]
   nlinarith [norm_nonneg c]
 have tY : ‖T k c c‖ ^ 2 ≤ (151 / 50) ^ 2 * (1 + 2 * (1 + 1 / 100) + 4 * (1 + 1 / 100) ^ 2) ^ k :=
   (pow_le_pow_left₀ (norm_nonneg _) (T_le c c k) 2).trans
     (N_pow_sq _ _ _ hM hQ (by norm_num) (by norm_num) k)
 have hck : ‖ck k w‖ ≤ (151 / 50) ^ 2 * ((6 + 1 / 100) * (1 + 2 * (1 + 1 / 100) + 4 * (1 + 1 / 100) ^ 2)) ^ k := by
   unfold ck; rw [norm_mul, norm_pow, mul_pow]
   calc ‖T k w 1‖ * ‖T k c c‖ ^ 2 ≤ (6 + 1 / 100) ^ k * ((151 / 50) ^ 2 * (1 + 2 * (1 + 1 / 100) +
         4 * (1 + 1 / 100) ^ 2) ^ k) := mul_le_mul tX tY (by positivity) (by positivity)
     _ = _ := by ring
 have hρ : (6 + 1 / 100 : ℝ) * (1 + 2 * (1 + 1 / 100) + 4 * (1 + 1 / 100) ^ 2) ≤ 9 / 10 * L := by norm_num [L]
 unfold Fc; rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (hL.trans_le h4) k)]
 calc ‖ck k w‖ ≤ (151 / 50) ^ 2 * ((6 + 1 / 100) * (1 + 2 * (1 + 1 / 100) + 4 * (1 + 1 / 100) ^ 2)) ^ k := hck
   _ ≤ (151 / 50) ^ 2 * (9 / 10 * L) ^ k := by gcongr
   _ = (151 / 50) ^ 2 * (9 / 10) ^ k * L ^ k := by rw [mul_pow]; ring
   _ ≤ (151 / 50) ^ 2 * (9 / 10) ^ k * ‖lam w‖ ^ k := by gcongr
lemma summable_bound : Summable (fun k : ℕ => (151 / 50 : ℝ) ^ 2 * (9 / 10) ^ k) :=
 (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
lemma disc_open : IsOpen disc := Metric.isOpen_ball
lemma mem_disc : (-4 : ℂ) ∈ disc := Metric.mem_ball_self (by norm_num)
lemma lam_pow_differentiable (k : ℕ) : Differentiable ℂ (fun w : ℂ => lam w ^ k) := by
 unfold lam; fun_prop
lemma Fc_diff (k : ℕ) : DifferentiableOn ℂ (Fc k) disc := fun w hw =>
 ((ck_differentiable k w).div (lam_pow_differentiable k w) (pow_ne_zero k (lam_ne_zero hw))).differentiableWithinAt
noncomputable def fr (k : ℕ) (a : ℝ) : ℝ := ck k a / lam a ^ k
lemma Fc_ofReal (k : ℕ) (x : ℝ) : Fc k (x : ℂ) = (fr k x : ℂ) := by
 have h1 : ((ck k x : ℝ) : ℂ) = ck k (x : ℂ) := by
   have := T_map Complex.ofRealHom k x 1
   have h2 := T_map Complex.ofRealHom k (x + 3) (x + 3)
   simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_one, Complex.ofReal_add, Complex.ofReal_ofNat] at this h2
   unfold ck; push_cast; rw [this, h2]
 have h3 : ((lam x : ℝ) : ℂ) = lam (x : ℂ) := by unfold lam; push_cast; ring
 unfold Fc fr; push_cast; rw [h1, h3]
lemma lam_hasDerivAt : HasDerivAt (fun a : ℝ => lam a) (-95) (-4) := by
 have h : HasDerivAt (fun a : ℝ => lam a) _ (-4) :=
   (((hasDerivAt_id' (-4 : ℝ)).add_const 3).mul (((hasDerivAt_id' (-4 : ℝ)).sub_const 1).pow 2)).mul
     ((hasDerivAt_id' (-4 : ℝ)).add_const 2)
 refine h.congr_deriv ?_
 norm_num
lemma fr_hasDerivAt (k : ℕ) : HasDerivAt (fr k) ((dck k + 95 * k * ck k (-4 : ℝ) / 50) / 50 ^ k) (-4) := by
 have hc : HasDerivAt (fun a : ℝ => ck k a) (dck k) (-4) := (ck_differentiable_real k (-4)).hasDerivAt
 have hl : lam (-4 : ℝ) = 50 := by norm_num [lam]
 have h : HasDerivAt (fr k) _ (-4) := hc.div (lam_hasDerivAt.pow k) (by rw [hl]; norm_num)
 refine h.congr_deriv ?_
 symm
 rw [hl]
 rcases k with _ | k
 · simp
 · rw [pow_succ]; push_cast; field_simp; try ring
lemma hasDerivAt_Hfam : HasDerivAt Hfam dval (-4) := by
 set G : ℂ → ℂ := fun w => ∑' k, Fc k w
 have hD := Complex.differentiableOn_tsum_of_summable_norm summable_bound Fc_diff disc_open (fun k w hw => Fc_le k hw)
 have hS := Complex.hasSum_deriv_of_summable_norm summable_bound Fc_diff disc_open (fun k w hw => Fc_le k hw) mem_disc
 have hG : HasDerivAt G (deriv G (-4)) ((-4 : ℝ) : ℂ) := by
   push_cast
   exact (hD.differentiableAt (disc_open.mem_nhds mem_disc)).hasDerivAt
 have hR := hG.real_of_complex
 have hfun : (fun x : ℝ => (G x).re) = Hfam := by
   funext x
   simp only [G, Fc_ofReal, ← Complex.ofReal_tsum, Complex.ofReal_re]
   rfl
 rw [hfun] at hR
 refine hR.congr_deriv ?_
 symm
 rw [← hS.tsum_eq, Complex.re_tsum hS.summable, dval]
 congr 1
 funext k
 have hk : HasDerivAt (Fc k) (deriv (Fc k) (-4)) ((-4 : ℝ) : ℂ) := by
   push_cast
   exact ((Fc_diff k).differentiableAt (disc_open.mem_nhds mem_disc)).hasDerivAt
 have hr := hk.real_of_complex
 have hfk : (fun x : ℝ => (Fc k x).re) = fr k := by
   funext x; rw [Fc_ofReal, Complex.ofReal_re]
 rw [hfk] at hr
 exact (fr_hasDerivAt k).unique hr
end A329073.H3
end
section
namespace A329073.H3
open AddMonoidAlgebra A329105 A329105.ToricGraphMoment A329073.LaurentGraph A329073.GraphData
open A329073.ProjectedGraphData (rawGraph)
open A329073.RowCertificate (rat value_split)
private lemma s3_bounds : 1.7320508 < Real.sqrt 3 ∧ Real.sqrt 3 < 1.7320509 := by
 have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
 have h0 := Real.sqrt_nonneg 3
 constructor <;> nlinarith
private lemma s5_bounds : 2.2360679 < Real.sqrt 5 ∧ Real.sqrt 5 < 2.2360680 := by
 have h := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
 have h0 := Real.sqrt_nonneg 5
 constructor <;> nlinarith
private lemma conj_case (ε δ : ℝ) (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1) :
   HasSum (fun k => wt k * mom k (value (ε * Real.sqrt 3) (δ * Real.sqrt 5) rawGraph)) 0 := by
 obtain ⟨a1, a2⟩ := s3_bounds
 obtain ⟨b1, b2⟩ := s5_bounds
 set s := Real.sqrt 3
 set t := Real.sqrt 5
 have hs : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
 have ht : t ^ 2 = 5 := Real.sq_sqrt (by norm_num)
 have p1 : 3.8729832 < s * t := by nlinarith
 have p2 : s * t < 3.8729835 := by nlinarith
 have hx : (ε * s) ^ 2 = 3 := by rcases hε with rfl | rfl <;> simp [hs]
 have hy : (δ * t) ^ 2 = 5 := by rcases hδ with rfl | rfl <;> simp [ht]
 have H := vH _ _ hx hy
 rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl
 ·
   refine graph_conj _ _ hx hy (0,0,1) (11 + 7 * (1 * s) + 5 * (1 * t) + 3 * (1 * s * (1 * t))) (1 / 2)
     (ne_of_gt (by nlinarith)) (by norm_num) ?_
   rw [H, show ∀ a b c d : Tor, a + b + c + d = b + a + c + d from fun a b c d => by abel]
   refine (rho_N _ _ _ _ _ _ _ _ (ne_of_gt (by nlinarith))).trans ?_
   rw [div_le_iff₀ (abs_pos.mpr (ne_of_gt (by nlinarith))), abs_of_pos (by nlinarith : (0:ℝ) < 11 + 7 * (1 * s) + 5 * (1 * t) + 3 * (1 * s * (1 * t))),
     abs_of_pos (by nlinarith : (0:ℝ) < 2 - 1 * s + 2 * (1 * t) - 1 * s * (1 * t)),
     abs_of_neg (by nlinarith : -1 - 1 * t < (0:ℝ)), abs_of_pos (by norm_num : (0:ℝ) < 2)]
   nlinarith
 ·
   refine graph_conj _ _ hx hy (1,0,1) 2 (24 / 25) (by norm_num) (by norm_num) ?_
   rw [H, show ∀ a b c d : Tor, a + b + c + d = d + a + b + c from fun a b c d => by abel]
   refine (rho_N _ _ _ _ _ _ _ _ (by norm_num)).trans ?_
   rw [div_le_iff₀ (by norm_num), abs_of_pos (by norm_num : (0:ℝ) < 2),
     abs_of_neg (by nlinarith : 2 - 1 * s + 2 * (-1 * t) - 1 * s * (-1 * t) < (0:ℝ)),
     abs_of_pos (by nlinarith : (0:ℝ) < 11 + 7 * (1 * s) + 5 * (-1 * t) + 3 * (1 * s * (-1 * t))),
     abs_of_pos (by nlinarith : (0:ℝ) < -1 - -1 * t)]
   nlinarith
 ·
   refine graph_conj _ _ hx hy (0,0,0) (2 - -1 * s + 2 * (1 * t) - -1 * s * (1 * t)) (24 / 25)
     (ne_of_gt (by nlinarith)) (by norm_num) ?_
   rw [H]
   refine (rho_N _ _ _ _ _ _ _ _ (ne_of_gt (by nlinarith))).trans ?_
   rw [div_le_iff₀ (abs_pos.mpr (ne_of_gt (by nlinarith))),
     abs_of_pos (by nlinarith : (0:ℝ) < 2 - -1 * s + 2 * (1 * t) - -1 * s * (1 * t)),
     abs_of_neg (by nlinarith : 11 + 7 * (-1 * s) + 5 * (1 * t) + 3 * (-1 * s * (1 * t)) < (0:ℝ)),
     abs_of_neg (by nlinarith : -1 - 1 * t < (0:ℝ)), abs_of_pos (by norm_num : (0:ℝ) < 2)]
   nlinarith
 ·
   refine graph_conj _ _ hx hy (0,0,0) (2 - -1 * s + 2 * (-1 * t) - -1 * s * (-1 * t)) (24 / 25)
     (ne_of_lt (by nlinarith)) (by norm_num) ?_
   rw [H]
   refine (rho_N _ _ _ _ _ _ _ _ (ne_of_lt (by nlinarith))).trans ?_
   rw [div_le_iff₀ (abs_pos.mpr (ne_of_lt (by nlinarith))),
     abs_of_neg (by nlinarith : 2 - -1 * s + 2 * (-1 * t) - -1 * s * (-1 * t) < (0:ℝ)),
     abs_of_neg (by nlinarith : 11 + 7 * (-1 * s) + 5 * (-1 * t) + 3 * (-1 * s * (-1 * t)) < (0:ℝ)),
     abs_of_pos (by nlinarith : (0:ℝ) < -1 - -1 * t), abs_of_pos (by norm_num : (0:ℝ) < 2)]
   nlinarith
lemma graph_vanishing : GraphVanishing := by
 set S : Tor → ℝ := fun P => ∑' k, wt k * mom k P
 have key (ε δ : ℝ) (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1) :
     S r0 + ε * Real.sqrt 3 * S r1 + δ * Real.sqrt 5 * (S (rat ℝ rawGraph.im.re) + ε * Real.sqrt 3 * S (rat ℝ rawGraph.im.im)) = 0 := by
   have h := conj_case ε δ hε hδ
   rw [value_split] at h
   have h' : HasSum (fun k => wt k * mom k r0 + ε * Real.sqrt 3 * (wt k * mom k r1) +
       δ * Real.sqrt 5 * (wt k * mom k (rat ℝ rawGraph.im.re) + ε * Real.sqrt 3 * (wt k * mom k (rat ℝ rawGraph.im.im))))
       (S r0 + ε * Real.sqrt 3 * S r1 + δ * Real.sqrt 5 * (S (rat ℝ rawGraph.im.re) + ε * Real.sqrt 3 * S (rat ℝ rawGraph.im.im))) :=
     (((summable_wt r0).hasSum.add ((summable_wt r1).hasSum.mul_left _)).add
       (((summable_wt (rat ℝ rawGraph.im.re)).hasSum.add ((summable_wt (rat ℝ rawGraph.im.im)).hasSum.mul_left _)).mul_left _))
   refine h'.unique ?_
   refine hs_eq h (fun k => ?_) rfl
   simp only [r0, r1, mom_add, mom_smul]
   ring
 have k1 := key 1 1 (Or.inl rfl) (Or.inl rfl)
 have k2 := key (-1) 1 (Or.inr rfl) (Or.inl rfl)
 have k3 := key 1 (-1) (Or.inl rfl) (Or.inr rfl)
 have k4 := key (-1) (-1) (Or.inr rfl) (Or.inr rfl)
 have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
 have h0 : S r0 = 0 := by linarith
 have h1 : Real.sqrt 3 * S r1 = 0 := by linarith
 have h1' : S r1 = 0 := by
   rcases mul_eq_zero.mp h1 with h | h
   · exact absurd h hs.ne'
   · exact h
 exact ⟨h0 ▸ (summable_wt r0).hasSum, h1' ▸ (summable_wt r1).hasSum⟩
lemma sun_certificate :
   HasDerivAt Hfam dval (-4) ∧
   Summable (fun k : ℕ => (40 * (k : ℝ) + 13) / (-50 : ℝ) ^ k * (OMA.S_oeis_a329073.U k : ℝ)) ∧
   ∑' k : ℕ, (40 * (k : ℝ) + 13) / (-50 : ℝ) ^ k * (OMA.S_oeis_a329073.U k : ℝ) =
     110 / 3 * dval + 22 / 3 * Hfam (-4) :=
 ⟨hasDerivAt_Hfam, sun_of_graph graph_vanishing⟩
end A329073.H3
end
section
namespace A329073.H3
open AddMonoidAlgebra
section General
variable {R : Type*} [CommRing R]
noncomputable def tri3 (r b s : R) : Lau R := single 1 r + single 0 b + single (-1) s
lemma natCast_lau' (n : ℕ) : (n : Lau R) = single 0 (n : R) := by
 rw [← map_natCast (singleZeroRingHom : R →+* Lau R)]; rfl
lemma ct_uv3 (r s : R) (j : ℕ) : ((single 1 r + single (-1) s : Lau R) ^ j).coeff 0 =
   if Even j then (j.choose (j / 2) : R) * (r * s) ^ (j / 2) else 0 := by
 classical
 rw [add_pow, ct_sum]
 have hterm (l : ℕ) : (single (1:ℤ) r) ^ l * single (-1) s ^ (j - l) * (j.choose l : Lau R) =
     single ((l:ℤ) - (j - l : ℕ)) (r ^ l * s ^ (j - l) * (j.choose l : R)) := by
   rw [single_pow, single_pow, natCast_lau', single_mul_single, single_mul_single]
   congr 1
   simp only [nsmul_eq_mul, mul_one, mul_neg, add_zero]; ring
 simp only [hterm, coeff_single_apply]
 split_ifs with he
 · obtain ⟨q, hq⟩ := he
   rw [Finset.sum_eq_single q]
   · rw [if_pos (by omega), show j - q = q by omega, show j / 2 = q by omega]; ring
   · intro l _ hl; rw [if_neg (by omega)]
   · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
 · refine Finset.sum_eq_zero fun l hl => if_neg ?_
   intro h; apply he; exact ⟨l, by omega⟩
lemma even_sum' (k : ℕ) (h : ℕ → R) :
   (∑ j ∈ Finset.range (k + 1), if Even j then h (j / 2) else 0) =
     ∑ i ∈ Finset.range (k / 2 + 1), h i := by
 classical
 rw [← Finset.sum_filter]
 have hs : (Finset.range (k + 1)).filter Even = (Finset.range (k / 2 + 1)).image (fun i => 2 * i) := by
   ext j
   simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Nat.even_iff]
   constructor
   · intro ⟨h1, h2⟩; exact ⟨j / 2, by omega, by omega⟩
   · rintro ⟨i, hi, rfl⟩; omega
 rw [hs, Finset.sum_image (fun a _ b _ hab => by omega)]
 exact Finset.sum_congr rfl fun i _ => by rw [Nat.mul_div_cancel_left i two_pos]
lemma ct_tri3 (r b s : R) (k : ℕ) : (tri3 r b s ^ k).coeff 0 = T k b (r * s) := by
 have ht : tri3 r b s = (single 1 r + single (-1) s) + single 0 b := by rw [tri3]; abel
 rw [ht, add_pow, ct_sum]
 have hterm (j : ℕ) : ((single (1:ℤ) r + single (-1) s) ^ j * single 0 b ^ (k - j) * (k.choose j : Lau R)).coeff 0
     = (if Even j then (j.choose (j / 2) : R) * (r * s) ^ (j / 2) else 0) * (b ^ (k - j) * (k.choose j : R)) := by
   rw [single_pow, natCast_lau', mul_assoc, single_mul_single, smul_zero, add_zero, ct_mul_single_zero, ct_uv3]
 simp only [hterm]
 have h2 : ∀ j ∈ Finset.range (k + 1), (if Even j then (j.choose (j / 2) : R) * (r * s) ^ (j / 2) else 0) *
     (b ^ (k - j) * (k.choose j : R)) =
     if Even j then (fun i => ((k.choose (2 * i) * (2 * i).choose i : ℕ) : R) * b ^ (k - 2 * i) * (r * s) ^ i) (j / 2)
       else 0 := by
   intro j _
   split_ifs with he
   · obtain ⟨q, hq⟩ := he
     subst hq
     rw [show (q + q) / 2 = q by omega, show q + q = 2 * q by ring]
     push_cast; ring
   · rw [zero_mul]
 rw [Finset.sum_congr rfl h2]
 exact even_sum' k (fun i => ((k.choose (2 * i) * (2 * i).choose i : ℕ) : R) * b ^ (k - 2 * i) * (r * s) ^ i)
lemma sq_tri3 (r b s : R) : tri3 r b s ^ 2 = single 2 (r ^ 2) + single 1 (2 * r * b) + single 0 (b ^ 2 + 2 * r * s) +
   single (-1) (2 * b * s) + single (-2) (s ^ 2) := by
 unfold tri3
 have e1 : single (0:ℤ) (b ^ 2 + 2 * r * s) = single 0 (b * b) + single 0 (r * s) + single 0 (s * r) := by
   rw [← single_add, ← single_add]; congr 1; ring
 have e2 : single (1:ℤ) (2 * r * b) = single 1 (r * b) + single 1 (b * r) := by
   rw [← single_add]; congr 1; ring
 have e3 : single (-1:ℤ) (2 * b * s) = single (-1) (b * s) + single (-1) (s * b) := by
   rw [← single_add]; congr 1; ring
 rw [e1, e2, e3, sq r, sq s]
 simp only [sq, add_mul, mul_add, single_mul_single, Int.reduceAdd, Int.reduceNeg, zero_add, add_zero]
 abel
end General
section Norm
variable {𝕜 : Type*} [NormedField 𝕜]
lemma N_tri3 (r b s : 𝕜) : N (tri3 r b s) ≤ ‖r‖ + ‖b‖ + ‖s‖ := by
 unfold tri3
 exact N_add_le' (N_add_le' (N_single _ _).le (N_single _ _).le) (N_single _ _).le
lemma N_sq_tri3 (r b s : 𝕜) : N (tri3 r b s ^ 2) ≤
   ‖r ^ 2‖ + ‖2 * r * b‖ + ‖b ^ 2 + 2 * r * s‖ + ‖2 * b * s‖ + ‖s ^ 2‖ := by
 rw [sq_tri3]
 exact N_add_le' (N_add_le' (N_add_le' (N_add_le' (N_single _ _).le (N_single _ _).le) (N_single _ _).le)
   (N_single _ _).le) (N_single _ _).le
lemma N_pow_sq' {G : Type*} [AddMonoid G] (f : AddMonoidAlgebra 𝕜 G) (M Q : ℝ) (hM : N f ≤ M)
   (hQ : N (f ^ 2) ≤ Q) (k : ℕ) : Q * N (f ^ k) ^ 2 ≤ (M ^ 2 + Q) * Q ^ k := by
 have hN0 := N_nonneg f
 have hQ0 : 0 ≤ Q := (N_nonneg _).trans hQ
 have hM0 : 0 ≤ M := hN0.trans hM
 have h2 (j : ℕ) : N (f ^ (2 * j)) ≤ Q ^ j := by
   rw [pow_mul]; exact (N_pow _ j).trans (pow_le_pow_left₀ (N_nonneg _) hQ j)
 rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
 · have h := pow_le_pow_left₀ (N_nonneg _) (h2 j) 2
   have hq : 0 ≤ Q ^ (2 * j) := pow_nonneg hQ0 _
   calc Q * N (f ^ (2 * j)) ^ 2 ≤ Q * (Q ^ j) ^ 2 := mul_le_mul_of_nonneg_left h hQ0
     _ = Q * Q ^ (2 * j) := by ring
     _ ≤ (M ^ 2 + Q) * Q ^ (2 * j) := mul_le_mul_of_nonneg_right (by nlinarith) hq
 · have h1 : N (f ^ (2 * j + 1)) ≤ Q ^ j * M := by
     rw [pow_succ]
     exact (N_mul _ _).trans (mul_le_mul (h2 j) hM hN0 (pow_nonneg hQ0 _))
   have h := pow_le_pow_left₀ (N_nonneg _) h1 2
   have hq : 0 ≤ Q ^ (2 * j + 1) := pow_nonneg hQ0 _
   calc Q * N (f ^ (2 * j + 1)) ^ 2 ≤ Q * (Q ^ j * M) ^ 2 := mul_le_mul_of_nonneg_left h hQ0
     _ = M ^ 2 * Q ^ (2 * j + 1) := by ring
     _ ≤ (M ^ 2 + Q) * Q ^ (2 * j + 1) := mul_le_mul_of_nonneg_right (by nlinarith) hq
lemma T_le3 (r b s : 𝕜) (k : ℕ) : ‖T k b (r * s)‖ ≤ N (tri3 r b s ^ k) := by
 rw [← ct_tri3]; exact coeff_le_N _ _
end Norm
end A329073.H3
end
section
namespace A329073.H3
open Filter Topology
def Qk {R : Type*} [CommRing R] (k : ℕ) (z : R) : R :=
 T k (1 + z) (z * z) * T k (1 + 4 * z) (z * (1 + 4 * z)) ^ 2
def Dz {R : Type*} [CommRing R] (z : R) : R := (1 + 4 * z) * (1 + 3 * z)
noncomputable def gC (k : ℕ) (z : ℂ) : ℂ := Qk k z * (Dz z)⁻¹ ^ k
noncomputable def tC (k : ℕ) (z : ℂ) : ℂ := z ^ k * gC k z
noncomputable def HC (z : ℂ) : ℂ := ∑' k, tC k z
noncomputable def tl (m : ℕ) (z : ℂ) : ℂ := ∑' j, z ^ j * gC (j + m) z
noncomputable def tR (k : ℕ) (x : ℝ) : ℝ := x ^ k * (Qk k x * (Dz x)⁻¹ ^ k)
noncomputable def Hz (x : ℝ) : ℝ := ∑' k, tR k x
def U : Set ℂ := {z | -33/163 < z.re ∧ z.re < 1/50 ∧ |z.im| < 1/1000}
lemma U_open : IsOpen U := by
 have h1 : IsOpen {z : ℂ | -33/163 < z.re} := isOpen_lt continuous_const Complex.continuous_re
 have h2 : IsOpen {z : ℂ | z.re < 1/50} := isOpen_lt Complex.continuous_re continuous_const
 have h3 : IsOpen {z : ℂ | |z.im| < 1/1000} :=
   isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
 exact h1.inter (h2.inter h3)
lemma ofReal_mem_U {x : ℝ} (h1 : -33/163 < x) (h2 : x < 1/50) : (x : ℂ) ∈ U :=
 ⟨by simpa using h1, by simpa using h2, by simp⟩
lemma combine {P Ph Z Zh W Wh F Fl E El c : ℝ} (hP : P ≤ Ph) (hP0 : 0 ≤ P) (hZ : Z ≤ Zh) (hZ0 : 0 ≤ Z)
   (hW : W ≤ Wh) (hW0 : 0 ≤ W) (hF : Fl ≤ F) (hFl : 0 < Fl) (hE : El ≤ E) (hc : 0 ≤ c)
   (hpoly : Ph * Zh ^ 2 ≤ Fl * (c * El - Ph * Wh)) : P * (Z ^ 2 + F * W) ≤ c * (F * E) := by
 have hPh : 0 ≤ Ph := hP0.trans hP
 have a1 : P * Z ^ 2 ≤ Ph * Zh ^ 2 := mul_le_mul hP (pow_le_pow_left₀ hZ0 hZ 2) (sq_nonneg _) hPh
 have a2 : P * W ≤ Ph * Wh := mul_le_mul hP hW hW0 hPh
 have hK : 0 ≤ c * El - Ph * Wh := by
   by_contra h
   push_neg at h
   have := mul_neg_of_pos_of_neg hFl h
   nlinarith [mul_nonneg hPh (sq_nonneg Zh)]
 have F0 : 0 ≤ F := hFl.le.trans hF
 calc P * (Z ^ 2 + F * W) = P * Z ^ 2 + F * (P * W) := by ring
   _ ≤ Ph * Zh ^ 2 + F * (Ph * Wh) := add_le_add a1 (mul_le_mul_of_nonneg_left a2 F0)
   _ ≤ Fl * (c * El - Ph * Wh) + F * (Ph * Wh) := by linarith
   _ ≤ F * (c * El - Ph * Wh) + F * (Ph * Wh) := by nlinarith [mul_le_mul_of_nonneg_right hF hK]
   _ = c * (F * El) := by ring
   _ ≤ c * (F * E) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE F0) hc
lemma poly1 (x : ℝ) (h1 : -33/163 < x) (h2 : x < 1/50) :
   ((|x| + 1/1000) * (2 * (|x| + 1/1000) + (1 + x) + 1/1000)) * (|x| + 1/1000) ^ 2 ≤
     (1 + 4 * x) * (49/50 * (1 + 3 * x) - ((|x| + 1/1000) * (2 * (|x| + 1/1000) + (1 + x) + 1/1000)) *
       (2 * (|x| + 1/1000) + (|1 + 6 * x| + 6/1000) + 3 * (1 + 4 * x + 4/1000))) := by
 rcases le_total 0 x with hx | hx
 · rw [abs_of_nonneg hx, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 + 6 * x)]
   have a : 0 ≤ x := hx
   have b : 0 ≤ 1/50 - x := by linarith
   nlinarith [mul_nonneg a b, mul_nonneg (mul_nonneg a b) a, mul_nonneg (mul_nonneg a b) b,
     mul_nonneg (mul_nonneg a a) (mul_nonneg b b), mul_nonneg (mul_nonneg a a) a, pow_nonneg a 4]
 · rw [abs_of_nonpos hx]
   rcases le_total 0 (1 + 6 * x) with h6 | h6
   · rw [abs_of_nonneg h6]
     have a : 0 ≤ x + 1/6 := by linarith
     have b : 0 ≤ -x := by linarith
     nlinarith [mul_nonneg a b, mul_nonneg (mul_nonneg a b) a, mul_nonneg (mul_nonneg a b) b,
       mul_nonneg (mul_nonneg a a) (mul_nonneg b b), mul_nonneg (mul_nonneg a a) a, mul_nonneg (mul_nonneg b b) b]
   · rw [abs_of_nonpos h6]
     have a : 0 ≤ x + 33/163 := by linarith
     have b : 0 ≤ -1/6 - x := by linarith
     nlinarith [mul_nonneg a b, mul_nonneg (mul_nonneg a b) a, mul_nonneg (mul_nonneg a b) b,
       mul_nonneg (mul_nonneg a a) (mul_nonneg b b), mul_nonneg (mul_nonneg a a) a, mul_nonneg (mul_nonneg b b) b]
lemma poly2 (x : ℝ) (h1 : -33/163 < x) (h2 : x < 1/50) :
   (2 * (|x| + 1/1000) + (1 + x) + 1/1000) * (|x| + 1/1000) ^ 2 ≤
     (1 + 4 * x) * (5 * (1 + 3 * x) - (2 * (|x| + 1/1000) + (1 + x) + 1/1000) *
       (2 * (|x| + 1/1000) + (|1 + 6 * x| + 6/1000) + 3 * (1 + 4 * x + 4/1000))) := by
 rcases le_total 0 x with hx | hx
 · rw [abs_of_nonneg hx, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 + 6 * x)]
   have a : 0 ≤ x := hx
   have b : 0 ≤ 1/50 - x := by linarith
   nlinarith [mul_nonneg a b, mul_nonneg (mul_nonneg a b) a, mul_nonneg (mul_nonneg a b) b, mul_nonneg a a]
 · rw [abs_of_nonpos hx]
   have a : 0 ≤ x + 33/163 := by linarith
   have b : 0 ≤ -x := by linarith
   rcases le_total 0 (1 + 6 * x) with h6 | h6
   · rw [abs_of_nonneg h6]
     nlinarith [mul_nonneg a b, mul_nonneg (mul_nonneg a b) a, mul_nonneg (mul_nonneg a b) b, mul_nonneg a a]
   · rw [abs_of_nonpos h6]
     nlinarith [mul_nonneg a b, mul_nonneg (mul_nonneg a b) a, mul_nonneg (mul_nonneg a b) b, mul_nonneg a a]
lemma nb_lin (a b : ℝ) (z : ℂ) : ‖(a : ℂ) + b * z‖ ≤ |a + b * z.re| + |b| * |z.im| := by
 have hre : ((a : ℂ) + b * z).re = a + b * z.re := by simp
 have him : ((a : ℂ) + b * z).im = b * z.im := by simp
 have := Complex.norm_le_abs_re_add_abs_im ((a : ℂ) + b * z)
 rwa [hre, him, abs_mul] at this
lemma nl_lin (a b : ℝ) (z : ℂ) : |a + b * z.re| ≤ ‖(a : ℂ) + b * z‖ := by
 have hre : ((a : ℂ) + b * z).re = a + b * z.re := by simp
 have := Complex.abs_re_le_norm ((a : ℂ) + b * z)
 rwa [hre] at this
lemma key_bound {z : ℂ} (hz : z ∈ U) : Dz z ≠ 0 ∧ ∃ B : ℝ, 0 ≤ B ∧ B ≤ 5 ∧ ‖z‖ * B ≤ 49/50 ∧
   ∀ k, ‖gC k z‖ ≤ 9 * B ^ k := by
 obtain ⟨h1, h2, h3⟩ := hz
 set x := z.re with hx
 have hy : |z.im| ≤ 1/1000 := h3.le
 have eA : (1 : ℂ) + z = ((1:ℝ) : ℂ) + ((1:ℝ) : ℂ) * z := by push_cast; ring
 have eF : (1 : ℂ) + 4 * z = ((1:ℝ) : ℂ) + ((4:ℝ) : ℂ) * z := by push_cast; ring
 have eS : (1 : ℂ) + 6 * z = ((1:ℝ) : ℂ) + ((6:ℝ) : ℂ) * z := by push_cast; ring
 have eE : (1 : ℂ) + 3 * z = ((1:ℝ) : ℂ) + ((3:ℝ) : ℂ) * z := by push_cast; ring
 have hZ : ‖z‖ ≤ |x| + 1/1000 := (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)
 have hA : ‖1 + z‖ ≤ (1 + x) + 1/1000 := by
   rw [eA]; refine (nb_lin 1 1 z).trans ?_
   rw [abs_of_pos (by linarith : (0:ℝ) < 1 + 1 * x)]; norm_num; linarith
 have hFu : ‖1 + 4 * z‖ ≤ (1 + 4 * x) + 4/1000 := by
   rw [eF]; refine (nb_lin 1 4 z).trans ?_
   rw [abs_of_pos (by linarith : (0:ℝ) < 1 + 4 * x)]; norm_num; linarith
 have hFl : 1 + 4 * x ≤ ‖1 + 4 * z‖ := by
   rw [eF]; refine le_trans ?_ (nl_lin 1 4 z); exact le_abs_self _
 have hSu : ‖1 + 6 * z‖ ≤ |1 + 6 * x| + 6/1000 := by
   rw [eS]; refine (nb_lin 1 6 z).trans ?_; norm_num; linarith
 have hEl : 1 + 3 * x ≤ ‖1 + 3 * z‖ := by
   rw [eE]; refine le_trans ?_ (nl_lin 1 3 z); exact le_abs_self _
 set Z := ‖z‖
 set A := ‖1 + z‖
 set F := ‖1 + 4 * z‖
 set S := ‖1 + 6 * z‖
 set E := ‖1 + 3 * z‖
 have hF0 : 0 < F := by linarith
 have hE0 : 0 < E := by linarith
 have hZ0 : 0 ≤ Z := norm_nonneg _
 have hA0 : 0 ≤ A := norm_nonneg _
 have hS0 : 0 ≤ S := norm_nonneg _
 have hD : ‖Dz z‖ = F * E := by rw [Dz, norm_mul]
 have hDne : Dz z ≠ 0 := by
   intro h; rw [h, norm_zero] at hD; nlinarith
 refine ⟨hDne, ?_⟩
 set Na := 2 * Z + A
 set W := 2 * Z + S + 3 * F
 set Qb := Z ^ 2 + F * W
 have hQb : 0 < Qb := by
   simp only [Qb, W]; nlinarith [mul_pos hF0 hF0, mul_nonneg hZ0 hF0.le, mul_nonneg hF0.le hS0, sq_nonneg Z]
 have hNa0 : 0 ≤ Na := by simp only [Na]; linarith
 have hW0 : 0 ≤ W := by simp only [W]; linarith
 have hFE : 0 < F * E := mul_pos hF0 hE0
 have hT1 (k : ℕ) : ‖T k (1 + z) (z * z)‖ ≤ Na ^ k := by
   refine (T_le3 z (1 + z) z k).trans ((N_pow _ k).trans (pow_le_pow_left₀ (N_nonneg _) ((N_tri3 _ _ _).trans ?_) k))
   simp only [Na, Z, A]; linarith
 have hM : N (tri3 z (1 + 4 * z) (1 + 4 * z)) ≤ Z + 2 * F := by
   refine (N_tri3 _ _ _).trans ?_; simp only [Z, F]; linarith
 have hQ : N (tri3 z (1 + 4 * z) (1 + 4 * z) ^ 2) ≤ Qb := by
   refine (N_sq_tri3 _ _ _).trans (le_of_eq ?_)
   rw [show (1 + 4 * z) ^ 2 + 2 * z * (1 + 4 * z) = (1 + 4 * z) * (1 + 6 * z) by ring]
   simp only [norm_mul, norm_pow, Complex.norm_ofNat, Qb, W, Z, F, S]
   ring
 have hT2 (k : ℕ) : ‖T k (1 + 4 * z) (z * (1 + 4 * z))‖ ^ 2 ≤ 9 * Qb ^ k := by
   have h := N_pow_sq' _ _ _ hM hQ k
   have hle := pow_le_pow_left₀ (norm_nonneg _) (T_le3 z (1 + 4 * z) (1 + 4 * z) k) 2
   have hM2 : (Z + 2 * F) ^ 2 + Qb ≤ 9 * Qb := by
     simp only [Qb, W]; nlinarith [mul_nonneg hZ0 hF0.le, mul_nonneg hF0.le hS0]
   have hq : 0 ≤ Qb ^ k := pow_nonneg hQb.le k
   have : Qb * N (tri3 z (1 + 4 * z) (1 + 4 * z) ^ k) ^ 2 ≤ Qb * (9 * Qb ^ k) := by
     calc _ ≤ ((Z + 2 * F) ^ 2 + Qb) * Qb ^ k := h
       _ ≤ (9 * Qb) * Qb ^ k := mul_le_mul_of_nonneg_right hM2 hq
       _ = Qb * (9 * Qb ^ k) := by ring
   exact hle.trans (le_of_mul_le_mul_left this hQb)
 refine ⟨Na * Qb / (F * E), div_nonneg (mul_nonneg hNa0 hQb.le) hFE.le, ?_, ?_, ?_⟩
 · rw [div_le_iff₀ hFE]
   refine combine (P := Na) (Ph := 2 * (|x| + 1/1000) + (1 + x) + 1/1000) (Zh := |x| + 1/1000)
     (Wh := 2 * (|x| + 1/1000) + (|1 + 6 * x| + 6/1000) + 3 * (1 + 4 * x + 4/1000)) (Fl := 1 + 4 * x)
     (El := 1 + 3 * x) ?_ hNa0 hZ hZ0 ?_ hW0 hFl (by linarith) hEl (by norm_num) (poly2 x h1 h2)
   · simp only [Na]; linarith
   · simp only [W]; linarith
 · rw [← mul_div_assoc, div_le_iff₀ hFE, ← mul_assoc]
   refine combine (P := Z * Na) (Ph := (|x| + 1/1000) * (2 * (|x| + 1/1000) + (1 + x) + 1/1000))
     (Zh := |x| + 1/1000)
     (Wh := 2 * (|x| + 1/1000) + (|1 + 6 * x| + 6/1000) + 3 * (1 + 4 * x + 4/1000)) (Fl := 1 + 4 * x)
     (El := 1 + 3 * x) ?_ (mul_nonneg hZ0 hNa0) hZ hZ0 ?_ hW0 hFl (by linarith) hEl (by norm_num) (poly1 x h1 h2)
   · exact mul_le_mul hZ (by simp only [Na]; linarith) hNa0 (by positivity)
   · simp only [W]; linarith
 · intro k
   have hgk : ‖gC k z‖ = ‖T k (1 + z) (z * z)‖ * ‖T k (1 + 4 * z) (z * (1 + 4 * z))‖ ^ 2 * (F * E)⁻¹ ^ k := by
     rw [gC, Qk, norm_mul, norm_mul, norm_pow, norm_pow, norm_inv, hD]
   rw [hgk]
   have i1 := hT1 k
   have i2 := hT2 k
   have hfe : 0 ≤ (F * E)⁻¹ ^ k := pow_nonneg (inv_nonneg.mpr hFE.le) k
   calc ‖T k (1 + z) (z * z)‖ * ‖T k (1 + 4 * z) (z * (1 + 4 * z))‖ ^ 2 * (F * E)⁻¹ ^ k
       ≤ Na ^ k * (9 * Qb ^ k) * (F * E)⁻¹ ^ k :=
         mul_le_mul_of_nonneg_right (mul_le_mul i1 i2 (sq_nonneg _) (pow_nonneg hNa0 k)) hfe
     _ = 9 * (Na * Qb / (F * E)) ^ k := by ring
lemma Qk_differentiable (k : ℕ) : Differentiable ℂ (fun w : ℂ => Qk k w) := by
 unfold Qk
 exact (T_differentiable k (f := fun w => 1 + w) (g := fun w => w * w) (by fun_prop) (by fun_prop)).mul
   ((T_differentiable k (f := fun w => 1 + 4 * w) (g := fun w => w * (1 + 4 * w)) (by fun_prop) (by fun_prop)).pow 2)
lemma gC_diff (k : ℕ) : DifferentiableOn ℂ (gC k) U := fun w hw => by
 have hD : DifferentiableAt ℂ (fun w : ℂ => Dz w) w := by unfold Dz; fun_prop
 exact ((Qk_differentiable k w).mul ((hD.inv (key_bound hw).1).pow k)).differentiableWithinAt
lemma tC_diff (k : ℕ) : DifferentiableOn ℂ (tC k) U :=
 ((differentiable_id.pow k).differentiableOn).mul (gC_diff k)
lemma tC_le (k : ℕ) {z : ℂ} (hz : z ∈ U) : ‖tC k z‖ ≤ 9 * (49/50 : ℝ) ^ k := by
 obtain ⟨-, B, hB0, -, hzB, hg⟩ := key_bound hz
 rw [tC, norm_mul, norm_pow]
 calc ‖z‖ ^ k * ‖gC k z‖ ≤ ‖z‖ ^ k * (9 * B ^ k) := mul_le_mul_of_nonneg_left (hg k) (by positivity)
   _ = 9 * (‖z‖ * B) ^ k := by ring
   _ ≤ 9 * (49/50 : ℝ) ^ k :=
     mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hB0) hzB k) (by norm_num)
lemma tl_term_le (m j : ℕ) {z : ℂ} (hz : z ∈ U) : ‖z ^ j * gC (j + m) z‖ ≤ 9 * 5 ^ m * (49/50 : ℝ) ^ j := by
 obtain ⟨-, B, hB0, hB5, hzB, hg⟩ := key_bound hz
 rw [norm_mul, norm_pow]
 calc ‖z‖ ^ j * ‖gC (j + m) z‖ ≤ ‖z‖ ^ j * (9 * B ^ (j + m)) := mul_le_mul_of_nonneg_left (hg _) (by positivity)
   _ = 9 * B ^ m * (‖z‖ * B) ^ j := by ring
   _ ≤ 9 * 5 ^ m * (49/50 : ℝ) ^ j :=
     mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB0 hB5 m) (by norm_num))
       (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hB0) hzB j) (pow_nonneg (mul_nonneg (norm_nonneg _) hB0) j)
       (by positivity)
lemma summable_geo9 (c : ℝ) : Summable (fun k : ℕ => c * (49/50 : ℝ) ^ k) :=
 (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
lemma HC_diff : DifferentiableOn ℂ HC U :=
 Complex.differentiableOn_tsum_of_summable_norm (summable_geo9 9) tC_diff U_open (fun k w hw => tC_le k hw)
lemma tl_diff (m : ℕ) : DifferentiableOn ℂ (tl m) U :=
 Complex.differentiableOn_tsum_of_summable_norm (summable_geo9 (9 * 5 ^ m))
   (fun j => ((differentiable_id.pow j).differentiableOn).mul (gC_diff (j + m))) U_open
   (fun j w hw => tl_term_le m j hw)
lemma HC_split (m : ℕ) {z : ℂ} (hz : z ∈ U) :
   HC z = ∑ k ∈ Finset.range m, tC k z + z ^ m * tl m z := by
 have hs : Summable (fun k => tC k z) :=
   Summable.of_norm (Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => tC_le k hz) (summable_geo9 9))
 rw [HC, ← hs.sum_add_tsum_nat_add m, tl, ← tsum_mul_left]
 congr 1
 refine tsum_congr fun j => ?_
 simp only [tC, pow_add]; ring
lemma Qk_ofReal (k : ℕ) (x : ℝ) : ((Qk k x : ℝ) : ℂ) = Qk k (x : ℂ) := by
 unfold Qk
 have h1 := T_map Complex.ofRealHom k (1 + x) (x * x)
 have h2 := T_map Complex.ofRealHom k (1 + 4 * x) (x * (1 + 4 * x))
 simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul,
   Complex.ofReal_ofNat] at h1 h2
 push_cast
 rw [h1, h2]
lemma tC_ofReal (k : ℕ) (x : ℝ) : tC k (x : ℂ) = ((tR k x : ℝ) : ℂ) := by
 have hD : ((Dz x : ℝ) : ℂ) = Dz (x : ℂ) := by unfold Dz; push_cast; ring
 unfold tC gC tR
 push_cast
 rw [Qk_ofReal, hD]
lemma Hz_eq_re (x : ℝ) : Hz x = (HC (x : ℂ)).re := by
 simp only [HC, tC_ofReal, ← Complex.ofReal_tsum, Complex.ofReal_re]
 rfl
lemma Hz_analytic : AnalyticOnNhd ℝ Hz (Set.Ioo (-33/163) (1/50)) := by
 intro x hx
 have hU : (x : ℂ) ∈ U := ofReal_mem_U hx.1 hx.2
 have hC : AnalyticAt ℂ HC (x : ℂ) := HC_diff.analyticAt (U_open.mem_nhds hU)
 have hR : AnalyticAt ℝ HC (Complex.ofRealCLM x) := hC.restrictScalars
 have h := (Complex.reCLM.analyticAt _).comp (hR.comp (Complex.ofRealCLM.analyticAt x))
 have e : Hz = Complex.reCLM ∘ HC ∘ Complex.ofRealCLM := by
   funext y; simp only [Function.comp, Complex.reCLM_apply, Complex.ofRealCLM_apply, Hz_eq_re]
 rw [e]; exact h
lemma T_hom {R : Type*} [CommRing R] (k : ℕ) (l b c : R) : T k (l * b) (l ^ 2 * c) = l ^ k * T k b c := by
 unfold T
 rw [Finset.mul_sum]
 refine Finset.sum_congr rfl fun i hi => ?_
 have hi' : 2 * i ≤ k := by have := Finset.mem_range.mp hi; omega
 have : l ^ k = l ^ (k - 2 * i) * (l ^ 2) ^ i := by rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hi']
 rw [this, mul_pow, mul_pow]; ring
lemma tR_eq (k : ℕ) {x : ℝ} (hx : x ≠ 0) (hD : Dz x ≠ 0) :
   tR k x = ck k (1 + 1 / x) / lam (1 + 1 / x) ^ k := by
 have hx1 : x * (1 / x) = 1 := mul_one_div_cancel hx
 have ha1 : 1 + x = x * (1 + 1 / x) := by linear_combination (-1) * hx1
 have ha2 : x * x = x ^ 2 * 1 := by ring
 have ha3 : 1 + 4 * x = x * (1 + 1 / x + 3) := by linear_combination (-1) * hx1
 have ha4 : x * (1 + 4 * x) = x ^ 2 * (1 + 1 / x + 3) := by linear_combination (-x) * hx1
 have hl : lam (1 + 1 / x) = Dz x / x ^ 4 := by unfold lam Dz; field_simp; ring
 unfold tR Qk ck
 rw [ha1, ha2, ha4, ha3, T_hom, T_hom, hl, div_pow, div_div_eq_mul_div, eq_div_iff (pow_ne_zero k hD)]
 have h2 : (Dz x)⁻¹ ^ k * Dz x ^ k = 1 := by rw [← mul_pow, inv_mul_cancel₀ hD, one_pow]
 linear_combination (x ^ k * (x ^ k * T k (1 + 1 / x) 1) * (x ^ k * T k (1 + 1 / x + 3) (1 + 1 / x + 3)) ^ 2) * h2
lemma Hz_eq_Hfam {x : ℝ} (hx : x ≠ 0) (hD : Dz x ≠ 0) : Hz x = Hfam (1 + 1 / x) := by
 rw [Hz, Hfam]
 exact tsum_congr fun k => tR_eq k hx hD
lemma Dz_pos {x : ℝ} (h1 : -33/163 < x) : 0 < Dz x := by
 unfold Dz; apply mul_pos <;> linarith
end A329073.H3
end
section
namespace A329073.H3
open scoped PowerSeries
open AddMonoidAlgebra A329105.CuspSeries A329105.MomentPolynomials A329105.FiniteMomentEvaluation
noncomputable section
def Pm : LP := Polynomial.X * ca * cb (0,1,0) * cb (0,0,1)
def pk (k : ℕ) : ZP := ctPoly (Pm ^ k)
section Sep
variable {R : Type*} [CommRing R]
def jx : ℤ →+ ℤ × ℤ × ℤ := AddMonoidHom.inl ℤ (ℤ × ℤ)
def jy : ℤ →+ ℤ × ℤ × ℤ := (AddMonoidHom.inr ℤ (ℤ × ℤ)).comp (AddMonoidHom.inl ℤ ℤ)
def jz : ℤ →+ ℤ × ℤ × ℤ := (AddMonoidHom.inr ℤ (ℤ × ℤ)).comp (AddMonoidHom.inr ℤ ℤ)
def emb (e : ℤ →+ ℤ × ℤ × ℤ) : Lau R →+* Torus R := mapDomainRingHom R e
lemma emb_single (e : ℤ →+ ℤ × ℤ × ℤ) (n : ℤ) (r : R) : emb e (single n r) = single (e n) r := by
 rw [emb, mapDomainRingHom_apply, mapDomain_single]
lemma tor_add' (x y : Torus R) (e : ℤ × ℤ × ℤ) : (x + y).coeff e = x.coeff e + y.coeff e := by
 rw [coeff_add]; rfl
lemma lau_add' (x y : Lau R) (e : ℤ) : (x + y).coeff e = x.coeff e + y.coeff e := by
 rw [coeff_add]; rfl
lemma ct_three' (f g h : Lau R) : (emb jx f * emb jy g * emb jz h).coeff 0 = f.coeff 0 * g.coeff 0 * h.coeff 0 := by
 classical
 induction f using A329105.CartierResidue.induction_single_add with
 | ha f1 f2 i1 i2 => simp only [map_add, add_mul, tor_add', i1, i2, lau_add']
 | hs a r =>
   induction g using A329105.CartierResidue.induction_single_add with
   | ha g1 g2 i1 i2 => simp only [map_add, add_mul, mul_add, tor_add', i1, i2, lau_add']
   | hs b s =>
     induction h using A329105.CartierResidue.induction_single_add with
     | ha h1 h2 i1 i2 => simp only [map_add, mul_add, tor_add', i1, i2, lau_add']
     | hs c u =>
       simp only [emb_single, single_mul_single, coeff_single_apply]
       by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> simp [ha, hb, hc, jx, jy, jz]
lemma single_scalar (v : ℤ × ℤ × ℤ) (c : R) : (single v c : Torus R) = scalar R c * single v 1 := by
 change _ = single 0 c * single v 1
 rw [single_mul_single, zero_add, mul_one]
lemma emb_tri3 (e : ℤ →+ ℤ × ℤ × ℤ) (r b s : R) : emb e (tri3 r b s) =
   scalar R r * single (e 1) 1 + scalar R b + scalar R s * single (e (-1)) 1 := by
 rw [tri3, map_add, map_add, emb_single, emb_single, emb_single, map_zero e, single_scalar (e 1),
   single_scalar (e (-1))]
 rfl
lemma evX' (t : R) : evaluate t Polynomial.X = scalar R t := by
 rw [evaluate, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
lemma evAxis' (t : R) (v : ℤ × ℤ × ℤ) : evaluate t (Polynomial.C (axis v)) = single v 1 := by
 rw [evaluate, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, axis, mapRingHom_single, map_one]
lemma ev_ca (t : R) : evaluate t ca = emb jx (tri3 t (1 + t) t) := by
 rw [emb_tri3]
 simp only [ca, map_add, map_mul, map_one, evX', evAxis']
 rw [show jx 1 = (1,0,0) from rfl, show jx (-1) = (-1,0,0) from rfl]
 ring
lemma ev_cb (t : R) (e : ℤ →+ ℤ × ℤ × ℤ) : evaluate t (cb (e 1)) = emb e (tri3 t (1 + 4 * t) (1 + 4 * t)) := by
 rw [emb_tri3]
 simp only [cb, c4, map_add, map_mul, map_one, map_ofNat, evX', evAxis']
 rw [show -(e 1) = e (-1) by rw [map_neg]]
 ring
lemma sep_eval (t : R) (k : ℕ) : (pk k).eval₂ (Int.castRingHom R) t =
   t ^ k * (T k (1 + t) (t * t) * T k (1 + 4 * t) (t * (1 + 4 * t)) ^ 2) := by
 rw [pk, ← coeff_at, map_pow]
 have h1 : evaluate t Pm = scalar R t * (emb jx (tri3 t (1 + t) t) * emb jy (tri3 t (1 + 4 * t) (1 + 4 * t)) *
     emb jz (tri3 t (1 + 4 * t) (1 + 4 * t))) := by
   rw [Pm, map_mul, map_mul, map_mul, evX', ev_ca, show ((0,1,0) : ℤ × ℤ × ℤ) = jy 1 from rfl, ev_cb,
     show ((0,0,1) : ℤ × ℤ × ℤ) = jz 1 from rfl, ev_cb]
   ring
 rw [h1, mul_pow, ← map_pow, coeff_scal_mul, mul_pow, mul_pow, ← map_pow, ← map_pow, ← map_pow, ct_three',
   ct_tri3, ct_tri3]
 ring
end Sep
def scaleS : ZP := (1 + 4 * Polynomial.X) * (1 + 3 * Polynomial.X)
lemma scaleS_unit : IsUnit ((scaleS : ZP) : ℤ⟦X⟧) := by
 rw [PowerSeries.isUnit_iff_constantCoeff]
 simp [scaleS]
def linv : ℤ⟦X⟧ := ↑scaleS_unit.unit⁻¹
lemma linv_mul : linv * (scaleS : ℤ⟦X⟧) = 1 := by
 rw [linv]
 exact scaleS_unit.val_inv_mul
lemma coe_nat' {R : Type*} [Semiring R] (n : ℕ) : ((n : Polynomial R) : PowerSeries R) = (n : PowerSeries R) :=
 map_natCast Polynomial.coeToPowerSeries.ringHom n
lemma ct_swap' (s : ℤ⟦X⟧) (F : Coeff⟦X⟧) : ctPS (PowerSeries.map (Int.castRingHom Coeff) s * F) = s * ctPS F := by
 apply PowerSeries.ext
 intro n
 rw [coeff_ctPS]
 change ctCoeff (PowerSeries.coeff n (PowerSeries.map (Int.castRingHom Coeff) s * F)) = _
 rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
 apply Finset.sum_congr rfl
 intro i hi
 rw [PowerSeries.coeff_map, coeff_ctPS]
 exact A329105.CartierResidue.coeff_int_mul (PowerSeries.coeff i.2 F) (PowerSeries.coeff i.1 s) 0
lemma mapScale' : PowerSeries.map (Int.castRingHom Coeff) ((scaleS : ZP) : ℤ⟦X⟧) = lambdaBar := by
 have h4 := coe_nat' (R := ℤ) 4
 have h3 := coe_nat' (R := ℤ) 3
 simp only [Nat.cast_ofNat] at h4 h3
 have he : ((scaleS : ZP) : ℤ⟦X⟧) = (1 + 4 * PowerSeries.X) * (1 + 3 * PowerSeries.X) := by
   simp only [scaleS, Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X, h4, h3]
 rw [he]
 simp only [lambdaBar, cPlus, cMinus, map_mul, map_add, map_one, map_ofNat, PowerSeries.map_X]
lemma Pm_coe : ((Pm : LP) : Coeff⟦X⟧) = PowerSeries.X * PA * PB (0,1,0) * PB (0,0,1) := by
 have ha : ((ca : LP) : Coeff⟦X⟧) = PA := by simp [ca, PA]
 have h4 := coe_nat' (R := Coeff) 4
 simp only [Nat.cast_ofNat] at h4
 have hc : ((c4 : LP) : Coeff⟦X⟧) = cPlus := by
   simp only [c4, cPlus, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_one, Polynomial.coe_X, h4]
 have hb (v : ℤ × ℤ × ℤ) : ((cb v : LP) : Coeff⟦X⟧) = PB v := by
   simp only [cb, PB, Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C, hc]
 simp only [Pm, Polynomial.coe_mul, Polynomial.coe_X, ha, hb]
lemma ctPS_coe (g : LP) : ctPS (g : Coeff⟦X⟧) = ((ctPoly g : ZP) : ℤ⟦X⟧) := by
 apply PowerSeries.ext
 intro n
 rw [coeff_ctPS, Polynomial.coeff_coe, Polynomial.coeff_coe, ctPoly_coeff]
 rfl
lemma period_coeff (n : ℕ) : PowerSeries.coeff n period =
   ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (linv ^ k * ((pk k : ZP) : ℤ⟦X⟧)) := by
 have hL : PowerSeries.map (Int.castRingHom Coeff) linv * lambdaBar = 1 := by
   rw [← mapScale', ← map_mul, linv_mul, map_one]
 set L : Coeff⟦X⟧ := PowerSeries.map (Int.castRingHom Coeff) linv with hLd
 set u : Coeff⟦X⟧ := ((Pm : LP) : Coeff⟦X⟧) * L with hud
 have hrec : psi = 1 + u * psi := by
   have h := psi_mul_family
   rw [familyBar, ← Pm_coe] at h
   rw [hud]
   linear_combination (-L) * h - psi * hL + hL
 have hsum (N : ℕ) : psi = ∑ k ∈ Finset.range N, u ^ k + u ^ N * psi := by
   induction N with
   | zero => simp
   | succ N ih =>
     rw [Finset.sum_range_succ]
     linear_combination ih + u ^ N * hrec
 have hu : u = PowerSeries.X * (PA * PB (0,1,0) * PB (0,0,1) * L) := by
   rw [hud, Pm_coe]; ring
 have htail : PowerSeries.coeff n (u ^ (n + 1) * psi) = 0 := by
   rw [hu, mul_pow, mul_assoc, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
 have hk (k : ℕ) : ctPS (u ^ k) = linv ^ k * ((pk k : ZP) : ℤ⟦X⟧) := by
   rw [hud, hLd, mul_pow, ← map_pow, ← Polynomial.coe_pow, mul_comm, ct_swap', ctPS_coe, pk]
 rw [period, hsum (n + 1), map_add, map_sum, map_add, map_sum]
 simp only [hk]
 rw [coeff_ctPS, htail]
 simp
end
end A329073.H3
end
section
namespace A329073.H3
open Filter Topology
variable {𝕜 : Type*} [RCLike 𝕜]
noncomputable def tau (f : 𝕜 → 𝕜) : PowerSeries 𝕜 := PowerSeries.mk fun n => iteratedDeriv n f 0 / n.factorial
lemma coeff_tau (f : 𝕜 → 𝕜) (n : ℕ) : PowerSeries.coeff n (tau f) = iteratedDeriv n f 0 / n.factorial := by
 simp [tau]
lemma an_id : AnalyticAt 𝕜 (fun z : 𝕜 => z) 0 := analyticAt_id
lemma an_mul {f g : 𝕜 → 𝕜} {x : 𝕜} (hf : AnalyticAt 𝕜 f x) (hg : AnalyticAt 𝕜 g x) :
   AnalyticAt 𝕜 (fun z => f z * g z) x := hf.mul hg
lemma an_add {f g : 𝕜 → 𝕜} {x : 𝕜} (hf : AnalyticAt 𝕜 f x) (hg : AnalyticAt 𝕜 g x) :
   AnalyticAt 𝕜 (fun z => f z + g z) x := hf.add hg
lemma an_pow {f : 𝕜 → 𝕜} {x : 𝕜} (hf : AnalyticAt 𝕜 f x) (k : ℕ) : AnalyticAt 𝕜 (fun z => f z ^ k) x := hf.pow k
lemma an_inv {f : 𝕜 → 𝕜} {x : 𝕜} (hf : AnalyticAt 𝕜 f x) (h0 : f x ≠ 0) : AnalyticAt 𝕜 (fun z => (f z)⁻¹) x :=
 hf.inv h0
lemma tau_congr {f g : 𝕜 → 𝕜} (h : f =ᶠ[𝓝 0] g) : tau f = tau g := by
 ext n; rw [coeff_tau, coeff_tau, h.iteratedDeriv_eq n]
lemma tau_add {f g : 𝕜 → 𝕜} (hf : AnalyticAt 𝕜 f 0) (hg : AnalyticAt 𝕜 g 0) :
   tau (fun z => f z + g z) = tau f + tau g := by
 ext n
 rw [coeff_tau, map_add, coeff_tau, coeff_tau, iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]
lemma tau_const (c : 𝕜) : tau (fun _ => c) = PowerSeries.C c := by
 ext n
 rw [coeff_tau, iteratedDeriv_const, PowerSeries.coeff_C]
 split_ifs with h <;> simp [h]
lemma tau_id : tau (fun z : 𝕜 => z) = PowerSeries.X := by
 ext n
 rw [coeff_tau, iteratedDeriv_fun_id_zero, PowerSeries.coeff_X]
 split_ifs with h <;> simp [h]
lemma tau_mul {f g : 𝕜 → 𝕜} (hf : AnalyticAt 𝕜 f 0) (hg : AnalyticAt 𝕜 g 0) :
   tau (fun z => f z * g z) = tau f * tau g := by
 ext n
 rw [coeff_tau, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, PowerSeries.coeff_mul,
   Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
 refine Finset.sum_congr rfl fun i hi => ?_
 try dsimp only
 have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
 rw [coeff_tau, coeff_tau, Nat.cast_choose 𝕜 hin]
 have h1 : (i.factorial : 𝕜) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
 have h2 : ((n - i).factorial : 𝕜) ≠ 0 := by exact_mod_cast (n - i).factorial_ne_zero
 have h3 : (n.factorial : 𝕜) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
 field_simp
 try ring
lemma tau_pow {f : 𝕜 → 𝕜} (hf : AnalyticAt 𝕜 f 0) (k : ℕ) : tau (fun z => f z ^ k) = tau f ^ k := by
 induction k with
 | zero => simpa using tau_const (1 : 𝕜)
 | succ k ih =>
   have e : (fun z => f z ^ (k + 1)) = fun z => f z ^ k * f z := funext fun z => pow_succ _ _
   rw [e, tau_mul (an_pow hf k) hf, ih, pow_succ]
lemma tau_sum {ι : Type*} (s : Finset ι) (f : ι → 𝕜 → 𝕜) (hf : ∀ i ∈ s, AnalyticAt 𝕜 (f i) 0) :
   tau (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, tau (f i) := by
 classical
 induction s using Finset.induction_on with
 | empty => simpa using tau_const (0 : 𝕜)
 | insert a s ha ih =>
   have hs : ∀ i ∈ s, AnalyticAt 𝕜 (f i) 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
   have e : (fun z => ∑ i ∈ insert a s, f i z) = fun z => f a z + ∑ i ∈ s, f i z :=
     funext fun z => Finset.sum_insert ha
   have han : AnalyticAt 𝕜 (fun z => ∑ i ∈ s, f i z) 0 := Finset.analyticAt_fun_sum s hs
   rw [e, tau_add (hf a (Finset.mem_insert_self a s)) han, ih hs, Finset.sum_insert ha]
lemma tau_deriv (f : 𝕜 → 𝕜) : tau (deriv f) = PowerSeries.derivative 𝕜 (tau f) := by
 ext n
 rw [coeff_tau, PowerSeries.coeff_derivative, coeff_tau, ← iteratedDeriv_succ', Nat.factorial_succ]
 have h3 : (n.factorial : 𝕜) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
 have h4 : ((n : 𝕜) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
 push_cast
 field_simp
 try ring
lemma tau_eq_zero {f : 𝕜 → 𝕜} (h : f =ᶠ[𝓝 0] fun _ => 0) : tau f = 0 := by
 rw [tau_congr h, tau_const, map_zero]
lemma tau_inv {f : 𝕜 → 𝕜} (hf : AnalyticAt 𝕜 f 0) (h0 : f 0 ≠ 0) :
   tau (fun z => (f z)⁻¹) * tau f = 1 := by
 rw [← tau_mul (an_inv hf h0) hf]
 have hev : ∀ᶠ z in 𝓝 (0 : 𝕜), f z ≠ 0 := hf.continuousAt.eventually_ne h0
 rw [tau_congr (g := fun _ => (1 : 𝕜)) (hev.mono fun z hz => inv_mul_cancel₀ hz), tau_const, map_one]
lemma tau_poly' (p : Polynomial ℤ) : AnalyticAt 𝕜 (fun z : 𝕜 => p.eval₂ (Int.castRingHom 𝕜) z) 0 ∧
   tau (fun z : 𝕜 => p.eval₂ (Int.castRingHom 𝕜) z) = PowerSeries.map (Int.castRingHom 𝕜) (p : PowerSeries ℤ) := by
 induction p using Polynomial.induction_on' with
 | add p q hp hq =>
   have e : (fun z : 𝕜 => (p + q).eval₂ (Int.castRingHom 𝕜) z) =
       fun z => p.eval₂ (Int.castRingHom 𝕜) z + q.eval₂ (Int.castRingHom 𝕜) z :=
     funext fun z => Polynomial.eval₂_add _ _
   rw [e, tau_add hp.1 hq.1, hp.2, hq.2, Polynomial.coe_add, map_add]
   exact ⟨an_add hp.1 hq.1, rfl⟩
 | monomial n a =>
   have e : (fun z : 𝕜 => (Polynomial.monomial n a).eval₂ (Int.castRingHom 𝕜) z) =
       fun z => (a : 𝕜) * z ^ n := funext fun z => by rw [Polynomial.eval₂_monomial]; rfl
   rw [e, tau_mul analyticAt_const (an_pow an_id n), tau_const, tau_pow an_id, tau_id]
   refine ⟨an_mul analyticAt_const (an_pow an_id n), ?_⟩
   ext m
   rw [PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_monomial]
   rcases eq_or_ne m n with h | h
   · subst h; simp
   · simp [h, Ne.symm h]
lemma tau_hasSum {f : 𝕜 → 𝕜} (hf : AnalyticAt 𝕜 f 0) :
   ∀ᶠ z in 𝓝 (0 : 𝕜), HasSum (fun n => PowerSeries.coeff n (tau f) * z ^ n) (f z) := by
 filter_upwards [hf.hasFPowerSeriesAt.eventually_hasSum] with z hz
 rw [zero_add] at hz
 have e : (fun n : ℕ => FormalMultilinearSeries.ofScalars 𝕜
     (fun n => iteratedDeriv n f 0 / n.factorial) n (fun _ => z)) =
     fun n => PowerSeries.coeff n (tau f) * z ^ n :=
   funext fun n => by rw [FormalMultilinearSeries.ofScalars_apply_eq, coeff_tau, smul_eq_mul]
 rw [e] at hz
 exact hz
end A329073.H3
end
section
namespace A329073.H3
open scoped PowerSeries
open Filter Topology A329105.CuspSeries A329105.MomentPolynomials
lemma zero_mem_U : (0 : ℂ) ∈ U := by simpa using ofReal_mem_U (x := 0) (by norm_num) (by norm_num)
lemma U_nhds : U ∈ 𝓝 (0 : ℂ) := U_open.mem_nhds zero_mem_U
lemma an_U {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) : AnalyticAt ℂ f 0 := hf.analyticAt U_nhds
lemma Dz_eval (z : ℂ) : scaleS.eval₂ (Int.castRingHom ℂ) z = Dz z := by
 change Polynomial.eval₂RingHom (Int.castRingHom ℂ) z scaleS = _
 simp only [scaleS, map_mul, map_add, map_one, map_ofNat, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Dz]
lemma Dz_an : AnalyticAt ℂ (fun z : ℂ => Dz z) 0 ∧
   tau (fun z : ℂ => Dz z) = PowerSeries.map (Int.castRingHom ℂ) ((scaleS : ZP) : ℤ⟦X⟧) := by
 have hP := tau_poly' (𝕜 := ℂ) scaleS
 have e : (fun z : ℂ => scaleS.eval₂ (Int.castRingHom ℂ) z) = fun z => Dz z := funext Dz_eval
 rw [e] at hP
 exact hP
lemma Dz0 : Dz (0 : ℂ) ≠ 0 := by simp [Dz]
lemma Dinv_an : AnalyticAt ℂ (fun z : ℂ => (Dz z)⁻¹) 0 := an_inv Dz_an.1 Dz0
lemma tau_Dinv : tau (fun z : ℂ => (Dz z)⁻¹) = PowerSeries.map (Int.castRingHom ℂ) linv := by
 have hinv := tau_inv Dz_an.1 Dz0
 rw [Dz_an.2] at hinv
 have hl : PowerSeries.map (Int.castRingHom ℂ) linv * PowerSeries.map (Int.castRingHom ℂ) ((scaleS : ZP) : ℤ⟦X⟧) = 1 := by
   rw [← map_mul, linv_mul, map_one]
 calc tau (fun z : ℂ => (Dz z)⁻¹) = tau (fun z : ℂ => (Dz z)⁻¹) *
       (PowerSeries.map (Int.castRingHom ℂ) ((scaleS : ZP) : ℤ⟦X⟧) * PowerSeries.map (Int.castRingHom ℂ) linv) := by
         rw [mul_comm (PowerSeries.map (Int.castRingHom ℂ) ((scaleS : ZP) : ℤ⟦X⟧)), hl, mul_one]
   _ = (tau (fun z : ℂ => (Dz z)⁻¹) * PowerSeries.map (Int.castRingHom ℂ) ((scaleS : ZP) : ℤ⟦X⟧)) *
       PowerSeries.map (Int.castRingHom ℂ) linv := by ring
   _ = PowerSeries.map (Int.castRingHom ℂ) linv := by rw [hinv, one_mul]
lemma tC_fun (k : ℕ) : tC k = fun z => (pk k).eval₂ (Int.castRingHom ℂ) z * ((Dz z)⁻¹) ^ k := by
 funext z
 rw [tC, gC, sep_eval, Qk]
 ring
lemma tau_tC (k : ℕ) : tau (tC k) = PowerSeries.map (Int.castRingHom ℂ) (linv ^ k * ((pk k : ZP) : ℤ⟦X⟧)) := by
 rw [tC_fun k, tau_mul (tau_poly' (pk k)).1 (an_pow Dinv_an k), (tau_poly' (pk k)).2, tau_pow Dinv_an, tau_Dinv,
   map_mul, map_pow]
 ring
lemma tau_HC : tau HC = PowerSeries.map (Int.castRingHom ℂ) period := by
 ext n
 have hsplit : HC =ᶠ[𝓝 0] fun z => ∑ k ∈ Finset.range (n + 1), tC k z + z ^ (n + 1) * tl (n + 1) z :=
   Filter.eventually_of_mem U_nhds fun z hz => HC_split (n + 1) hz
 have hA : AnalyticAt ℂ (fun z => ∑ k ∈ Finset.range (n + 1), tC k z) 0 :=
   Finset.analyticAt_fun_sum _ fun k _ => an_U (tC_diff k)
 have hT : AnalyticAt ℂ (tl (n + 1)) 0 := an_U (tl_diff (n + 1))
 have hB : AnalyticAt ℂ (fun z => z ^ (n + 1) * tl (n + 1) z) 0 := an_mul (an_pow an_id (n + 1)) hT
 rw [tau_congr hsplit, tau_add hA hB, tau_sum (Finset.range (n + 1)) tC (fun k _ => an_U (tC_diff k)),
   tau_mul (an_pow an_id (n + 1)) hT, tau_pow an_id, tau_id, map_add, PowerSeries.coeff_X_pow_mul',
   if_neg (by omega), add_zero, map_sum, PowerSeries.coeff_map, period_coeff, map_sum]
 refine Finset.sum_congr rfl fun k _ => ?_
 rw [tau_tC, PowerSeries.coeff_map]
lemma Hz_hasSum : ∀ᶠ x in 𝓝 (0 : ℝ),
   HasSum (fun n => ((PowerSeries.coeff n period : ℤ) : ℝ) * x ^ n) (Hz x) := by
 have h := tau_hasSum (an_U HC_diff)
 rw [tau_HC] at h
 have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 0) (𝓝 0) := by
   simpa using Complex.continuous_ofReal.tendsto (0 : ℝ)
 filter_upwards [ht.eventually h] with x hx
 have hre := Complex.reCLM.hasSum hx
 rw [Hz_eq_re]
 have e : (fun n => Complex.reCLM (PowerSeries.coeff n (PowerSeries.map (Int.castRingHom ℂ) period) * (x : ℂ) ^ n)) =
     fun n => ((PowerSeries.coeff n period : ℤ) : ℝ) * x ^ n := by
   funext n
   rw [PowerSeries.coeff_map, Complex.reCLM_apply, eq_intCast,
     show ((PowerSeries.coeff n period : ℤ) : ℂ) * (x : ℂ) ^ n = ((((PowerSeries.coeff n period : ℤ) : ℝ) * x ^ n : ℝ) : ℂ)
       by push_cast; ring, Complex.ofReal_re]
 rw [e] at hre
 simpa [Complex.reCLM_apply] using hre
end A329073.H3
end
section
namespace A329073.H3
def q3 (t : ℝ) : ℝ := (t-1)*(3*t+1)^3*(4*t+1)*(5*t-1)
def q2 (t : ℝ) : ℝ := 3*t*(3*t+1)^3*(30*t^2-19*t-1)
def q1 (t : ℝ) : ℝ := t*(3*t+1)*(1170*t^4+231*t^3-215*t^2-71*t-3)
def q0 (t : ℝ) : ℝ := t*(1620*t^5+999*t^4-36*t^3-102*t^2-24*t-1)
def opL1 (t G0 G1 G2 G3 : ℝ) : ℝ :=
 q3 t*(t^3*G3+3*t^2*G2+t*G1)+q2 t*(t^2*G2+t*G1)+q1 t*(t*G1)+q0 t*G0
end A329073.H3
end
section
namespace A329105.CuspSeries
open AddMonoidAlgebra CartierResidue
open PackedLaurent (Form)
open PackedLaurent.Form PFCertificate
open SparseLaurent (Exp paramExp)
private lemma dMul (D : Derivation ℤ Series Series) (a b : Series) : D (a*b)=a*D b+b*D a := by
 simpa only [smul_eq_mul] using D.leibniz a b
private lemma dPow (D : Derivation ℤ Series Series) (a : Series) (n : ℕ) :
   D (a^n) = (n:Series)*a^(n-1)*D a := by
 rw [D.leibniz_pow,nsmul_eq_mul,smul_eq_mul,mul_assoc]
private lemma dUnit (D : Derivation ℤ Series Series) (u : Seriesˣ) (z : ℤ) :
   D (↑(u^z):Series) = (z:Series)*(↑(u^z):Series)*(↑u⁻¹:Series)*D (u:Series) := by
 let L : ℤ →+ Series := {
   toFun := fun n => D (↑(u^n):Series)*(↑((u^n)⁻¹):Series)
   map_zero' := by simp [Derivation.map_one_eq_zero]
   map_add' := fun a b => by
     simp only [zpow_add, mul_inv_rev, Units.val_mul,dMul]
     have ha : (↑(u^a):Series)*(↑((u^a)⁻¹):Series)=1 := by rw [← Units.val_mul,mul_inv_cancel,Units.val_one]
     have hb : (↑(u^b):Series)*(↑((u^b)⁻¹):Series)=1 := by rw [← Units.val_mul,mul_inv_cancel,Units.val_one]
     linear_combination D (↑(u^b):Series)*(↑((u^b)⁻¹):Series)*ha +
       D (↑(u^a):Series)*(↑((u^a)⁻¹):Series)*hb
 }
 have he : L z = z • L 1 := by
   rw [← map_zsmul,zsmul_eq_mul,Int.cast_id,mul_one]
 change D (↑(u^z):Series)*(↑((u^z)⁻¹):Series)=z • (D (↑(u^(1:ℤ)):Series)*(↑((u^(1:ℤ))⁻¹):Series)) at he
 have h := congrArg (fun x : Series => x*(↑(u^z):Series)) he
 simp only [zpow_one,zsmul_eq_mul,mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,mul_one] at h
 rw [Units.val_mul] at h
 linear_combination h
private lemma euler_C (c : Coeff) : eulerDeriv (HahnSeries.C c)=0 := by
 ext1; funext n
 change (euler _).coeff n = _
 simp only [coeff_euler,HahnSeries.C_apply,HahnSeries.coeff_single,HahnSeries.coeff_zero]
 split_ifs with h
 · subst n; simp
 · simp
private lemma euler_t_inv : eulerDeriv (↑t⁻¹:Series) = -(↑t⁻¹:Series) := by
 ext1; funext n
 change (euler (HahnSeries.single (-1) 1 : Series)).coeff n =
   (-(HahnSeries.single (-1) 1 : Series)).coeff n
 simp only [coeff_euler,HahnSeries.coeff_neg,HahnSeries.coeff_single]
 split_ifs with h
 · subst n; simp
 · simp
private lemma c_eq : (cUnit:Series) = 4+(↑t⁻¹:Series) := by
 apply t.isUnit.mul_left_cancel
 have h := tc4
 have he : (t:Series)*(↑t⁻¹:Series)=1 := by rw [← Units.val_mul,mul_inv_cancel,Units.val_one]
 linear_combination h-he
private lemma euler_c : eulerDeriv (cUnit:Series) = 4-(cUnit:Series) := by
 rw [c_eq,map_add,(show eulerDeriv (4:Series)=0 from eulerDeriv.map_natCast 4),euler_t_inv]
 ring
private lemma log_C (w : XYZ →+ ℤ) (c : Coeff) :
   logTorus w (HahnSeries.C c)=HahnSeries.C (logPoly w c) := by
 ext1; funext n
 simp only [coeff_logTorus,HahnSeries.C_apply,HahnSeries.coeff_single]
 split_ifs
 · rfl
 · exact map_zero (logAdd w)
private lemma log_t_inv (w : XYZ →+ ℤ) : logTorus w (↑t⁻¹:Series) = 0 := by
 ext1; funext n
 simp only [coeff_logTorus,HahnSeries.coeff_zero]
 change logPoly w ((HahnSeries.single (-1) (1:Coeff)).coeff n)=0
 simp only [HahnSeries.coeff_single]
 split_ifs
 · exact log_one w
 · exact map_zero (logAdd w)
lemma log_c (w : XYZ →+ ℤ) : logTorus w (cUnit:Series)=0 := by
 rw [c_eq,map_add,(show logTorus w (4:Series)=0 from (logTorus w).map_natCast 4),log_t_inv,add_zero]
def xyz : Exp →+ XYZ where
 toFun e := (e.1,e.2.1,e.2.2.1)
 map_zero' := rfl
 map_add' _ _ := rfl
lemma log_value (w : XYZ →+ ℤ) (g : Form) :
   logTorus w (value g) = value (logDiff (w.comp xyz) g) := by
 induction g with
 | atom e n =>
   rw [logDiff,atom_value,atom_value,dMul,(logTorus w).map_intCast,mul_zero,add_zero,dMul,
     dUnit,log_c,mul_zero,mul_zero,zero_add,log_C,logPoly_single,mul_one]
   have he : (single (xyz e) (w (xyz e)) : Coeff) = ((w (xyz e):ℤ):Coeff)*single (xyz e) 1 := by
     ext i
     simp only [coeff_int_mul,coeff_single,Finsupp.single_apply]
     split_ifs <;> ring
   change (n:Series)*((↑(cUnit^e.2.2.2):Series)*HahnSeries.C (single (xyz e) (w (xyz e)))) =
     (↑(w (xyz e)*n):Series)*(HahnSeries.C (single (xyz e) (1:ℤ))*(↑(cUnit^e.2.2.2):Series))
   rw [he,map_mul,map_intCast,Int.cast_mul]
   ring
 | add g h hg hh => simp only [value_add,map_add,logDiff,hg,hh]
 | mul g h hg hh => simp only [value_mul,dMul,logDiff,value_add,hg,hh]; ring
lemma euler_value (g : Form) : eulerDeriv (value g) =
   (4-(cUnit:Series))*(↑cUnit⁻¹:Series)*value (logDiff paramExp g) := by
 induction g with
 | atom e n =>
   rw [logDiff,atom_value,atom_value,dMul,eulerDeriv.map_intCast,mul_zero,add_zero,dMul,
     euler_C,mul_zero,add_zero,dUnit,euler_c]
   rw [show paramExp e=e.2.2.2 from rfl, Int.cast_mul]
   ring
 | add g h hg hh => simp only [value_add,map_add,logDiff,hg,hh,mul_add]
 | mul g h hg hh => simp only [value_mul,dMul,logDiff,value_add,hg,hh]; ring
open scoped BigOperators
noncomputable def seriesOperator (q : Series) : Series :=
 ∑ j : Fin 7, ∑ k : Fin 4,
   (PeriodEquation.operator j k : Series)*(t:Series)^j.val*(eulerDeriv^[k.val] q)
noncomputable def familyUnit : Seriesˣ := value_family_isUnit.unit
@[simp] lemma familyUnit_val : (familyUnit:Series)=value family := value_family_isUnit.unit_spec
private lemma value_atom_zero (n : ℤ) : value (atom 0 n) = (n:Series) := value_constant n
private lemma swap_family : value (subst swapYZ family)=value family := by
 let x := Form.sum [atom (1,0,0,0) 1,atom (-1,0,0,0) 1,parameter,constant (-3)]
 let y := Form.sum [atom (0,1,0,0) 1,parameter,atom (0,-1,0,1) 1]
 let z := Form.sum [atom (0,0,1,0) 1,parameter,atom (0,0,-1,1) 1]
 change value (Form.sub (Form.mul (Form.mul x z) y) lambda) =
   value (Form.sub (Form.mul (Form.mul x y) z) lambda)
 simp only [value_sub,value_mul]
 ring
private lemma swap_deriv (i : Bool) (g : Form) :
   subst swapYZ (logDiff (if i then SparseLaurent.yExp else SparseLaurent.xExp) g) =
   logDiff ((if i then CartierResidue.zExp else CartierResidue.xExp).comp xyz) (subst swapYZ g) := by
 induction g with
 | atom e n => cases i <;> rfl
 | add g h hg hh => simp only [subst,logDiff,hg,hh]
 | mul g h hg hh => simp only [subst,logDiff,hg,hh]
private lemma value_polynomialAt (w : XYZ →+ ℤ) (cs : List ℤ) :
   logTorus w (value (polynomialAt (Form.sub parameter (constant 3)) cs))=0 := by
 induction cs with
 | nil => simp [polynomialAt,Derivation.map_zero]
 | cons a cs ih =>
   change logTorus w (value (Form.add (constant a)
     (Form.mul (Form.sub parameter (constant 3)) (polynomialAt (Form.sub parameter (constant 3)) cs))))=0
   simp only [value_add,value_mul,value_constant,value_sub,value_parameter,map_add,dMul,ih,
     Derivation.map_intCast,map_sub,log_c,mul_zero,sub_zero,add_zero]
private lemma exact_pole (D : Derivation ℤ Series Series) (a u : Series) (ha : D a=0)
   (k : ℕ) (hk : k≤ 3) :
   a*(D u*value family-(k:Series)*u*D (value family))*value family^(3-k)*((↑familyUnit⁻¹:Series)^4) =
     D (a*u*(↑familyUnit⁻¹:Series)^k) := by
 let F : Series := value family
 let v : Series := ↑familyUnit⁻¹
 have hv : F*v=1 := by
   change value family*(↑familyUnit⁻¹:Series)=1
   rw [← familyUnit_val,← Units.val_mul,mul_inv_cancel,Units.val_one]
 have hdv : D v = -v^2*D F := by
   rw [D.leibniz_of_mul_eq_one (by rw [mul_comm,hv] : v*F=1),smul_eq_mul]
 have hp : D (v^k)=-(k:Series)*v^(k+1)*D F := by
   cases k with
   | zero => simp [Derivation.map_one_eq_zero]
   | succ k => rw [dPow,Nat.add_sub_cancel,hdv,show k+1+1=k+2 by omega,pow_add]; ring
 have hcancel : F^(3-k)*v^4=v^(k+1) := by
   conv_lhs => rw [show (4:ℕ)=3-k+(k+1) by omega,pow_add,← mul_assoc,← mul_pow,hv,one_pow,one_mul]
 change a*(D u*F-(k:Series)*u*D F)*F^(3-k)*v^4=D (a*u*v^k)
 rw [mul_assoc (a*(D u*F-(k:Series)*u*D F)),hcancel,dMul,dMul,ha,hp,mul_zero,add_zero,pow_succ]
 linear_combination a*D u*v^k*hv
private lemma column_ct (a : Series) (ha : ∀ w, logTorus w a=0)
   (k : ℕ) (hk : k≤ 3) (e : Lxyz) (i : Bool) :
   ct (a*value (column k e i)*(↑familyUnit⁻¹:Series)^4)=0 := by
 let p := equivariant e i
 let w := if i then CartierResidue.yExp else CartierResidue.xExp
 let w' := if i then CartierResidue.zExp else CartierResidue.xExp
 let b := Form.sub (Form.mul (logDiff (if i then SparseLaurent.yExp else SparseLaurent.xExp) p) family)
   (Form.scale k (Form.mul p (logDiff (if i then SparseLaurent.yExp else SparseLaurent.xExp) family)))
 have hlog : w.comp xyz = if i then SparseLaurent.yExp else SparseLaurent.xExp := by cases i <;> rfl
 have hb : value b = logTorus w (value p)*value family-
     (k:Series)*value p*logTorus w (value family) := by
   simp only [b,value_sub,value_mul,value_scale,Int.cast_natCast,log_value,hlog]
   ring
 have hb' : value (subst swapYZ b) = logTorus w' (value (subst swapYZ p))*value family-
     (k:Series)*value (subst swapYZ p)*logTorus w' (value family) := by
   simp only [b,Form.sub,Form.scale,Form.constant,subst,map_zero,value_add,value_mul,value_atom_zero,
     Int.cast_natCast,swap_deriv,swap_family,← log_value,w']
   ring
 change ct (a*value (Form.mul (if i || e.2.1 != e.2.2 then Form.add b (subst swapYZ b) else b)
   (Form.pow family (3-k)))*(↑familyUnit⁻¹:Series)^4)=0
 split_ifs
 · simp only [value_mul,value_pow,value_add,mul_add,add_mul,map_add,hb,hb',← mul_assoc]
   rw [exact_pole _ _ _ (ha w) k hk,exact_pole _ _ _ (ha w') k hk,ct_logTorus,ct_logTorus,add_zero]
 · simp only [value_mul,value_pow,hb]
   have he := congrArg ct (exact_pole (logTorus w) a (value p) (ha w) k hk)
   rw [ct_logTorus] at he
   simpa only [mul_assoc] using he
private lemma witness_bound : ∀ x ∈ witnesses, x.1≤ 3 := by decide +kernel
lemma right_residue_zero (a : Series) (ha : ∀ w, logTorus w a=0) :
   ct (a*value rightSide*(↑familyUnit⁻¹:Series)^4)=0 := by
 let I : Series →+ LaurentSeries ℤ := {
   toFun x := ct ((a*2)*x*(↑familyUnit⁻¹:Series)^4)
   map_zero' := by simp
   map_add' x y := by simp [mul_add,add_mul]
 }
 simp only [rightSide,value_scale,Int.cast_ofNat,value_sum,List.map_map,← mul_assoc]
 change I (List.map _ witnesses).sum=0
 rw [map_list_sum,List.map_map]
 apply List.sum_eq_zero
 intro y hy
 obtain ⟨⟨k,e,i,cs⟩,hx,rfl⟩ := List.mem_map.mp hy
 change ct ((a*2)*value (Form.mul (polynomialAt (Form.sub parameter (constant 3)) cs) (column k e i))*_)=0
 rw [value_mul,← mul_assoc]
 apply column_ct _ _ k (witness_bound _ hx) e i
 intro w
 have h2 : logTorus w (2:Series)=0 := (logTorus w).map_natCast 2
 simp only [dMul,h2,ha,value_polynomialAt,mul_zero,add_zero]
lemma symmetrized_residue_zero :
   ct ((t:Series)^6*value (symSum thetaTarget)*(↑familyUnit⁻¹:Series)^4)=0 := by
 let a : Series := (t:Series)^6*(↑cUnit⁻¹:Series)
 have ha (w : XYZ →+ ℤ) : logTorus w a=0 := by
   have ht : logTorus w (t:Series)=0 := by
     have h := (logTorus w).leibniz_of_mul_eq_one
       (show (t:Series)*(↑t⁻¹:Series)=1 by rw [← Units.val_mul,mul_inv_cancel,Units.val_one])
     rw [h,log_t_inv,smul_zero]
   have hc : logTorus w (↑cUnit⁻¹:Series)=0 := by
     have h := (logTorus w).leibniz_of_mul_eq_one
       (show (↑cUnit⁻¹:Series)*(cUnit:Series)=1 by rw [← Units.val_mul,inv_mul_cancel,Units.val_one])
     rw [h,log_c,smul_zero]
   simp only [a,dMul,dPow,ht,hc,mul_zero,add_zero]
 have hr := right_residue_zero a ha
 have he : value leftSide = value rightSide := congrArg specialize PFCertificate.identity
 rw [←he,leftSide,value_mul,value_parameter] at hr
 have hc : (↑cUnit⁻¹:Series)*(cUnit:Series)=1 := by rw [← Units.val_mul,inv_mul_cancel,Units.val_one]
 have hac : a*(cUnit:Series)=(t:Series)^6 := by
   change ((t:Series)^6*(↑cUnit⁻¹:Series))*(cUnit:Series)=_
   rw [mul_assoc,hc,mul_one]
 rwa [← mul_assoc a (cUnit:Series),hac] at hr
end A329105.CuspSeries
end
section
namespace A329105.CuspSeries
open AddMonoidAlgebra CartierResidue
open scoped PowerSeries
private lemma coeff_lower (q : Coeff⟦X⟧) (n : ℤ) (hn : n<0) : (ins q).coeff n=0 := by
 rw [ins,HahnSeries.ofPowerSeries_apply,HahnSeries.embDomain_notin_image_support]
 rintro ⟨i,hi,he⟩
 change (i:ℤ)=n at he
 omega
private lemma coeff_iterate (q : Series) (k : ℕ) (n : ℤ) :
   ((eulerDeriv^[k] q).coeff n).coeff 0 = n^k*(q.coeff n).coeff 0 := by
 induction k with
 | zero => simp
 | succ k ih =>
   rw [Function.iterate_succ_apply']
   change ((euler (eulerDeriv^[k] q)).coeff n).coeff 0 = _
   rw [coeff_euler,zsmul_eq_mul,coeff_int_mul,ih,pow_succ',mul_assoc]
lemma coeff_times_t (q : Series) (j : ℕ) (a : ℤ) (n : ℤ) :
   ((((a:Series)*(t:Series)^j*q).coeff n).coeff 0) = a*(q.coeff (n-j)).coeff 0 := by
 have ha : (a:Series)=HahnSeries.single 0 (a:Coeff) :=
   (map_intCast (HahnSeries.C : Coeff →+* Series) a).symm
 have ht : (t:Series)^j=HahnSeries.single (j:ℤ) (1:Coeff) := by
   rw [← ins_X,← map_pow]
   exact HahnSeries.ofPowerSeries_X_pow _
 rw [ha,ht,mul_assoc,HahnSeries.coeff_single_zero_mul,HahnSeries.coeff_single_mul,one_mul,coeff_int_mul]
lemma operator_constant_term (q : Coeff⟦X⟧) (n : ℕ) :
   (ct (seriesOperator (ins q))).coeff n = PowerSeries.coeff n (PeriodEquation.applyOperator (ctPS q)) := by
 simp only [coeff_ct,seriesOperator,HahnSeries.coeff_sum,map_sum,
   PeriodEquation.applyOperator,PeriodEquation.row]
 apply Finset.sum_congr rfl
 intro j _
 rw [PowerSeries.coeff_X_pow_mul']
 by_cases hj : j.val≤ n
 · rw [if_pos hj,map_sum]
   apply Finset.sum_congr rfl
   intro k _
   rw [coeff_times_t,coeff_iterate,PowerSeries.coeff_C_mul,PeriodEquation.coeff_iterate_euler,coeff_ctPS]
   have he : (n:ℤ)-(j.val:ℤ)=(↑(n-j.val):ℤ) := (Int.natCast_sub hj).symm
   rw [he,show (ins q).coeff (↑(n-j.val):ℤ)=PowerSeries.coeff (n-j.val) q from HahnSeries.ofPowerSeries_apply_coeff _ _]
   simp only [Int.cast_id]
 · rw [if_neg hj]
   apply Finset.sum_eq_zero
   intro k _
   rw [coeff_times_t,coeff_iterate,coeff_lower q _ (by omega)]
   simp
lemma period_equation_of_cusp_operator (h : ct (seriesOperator (ins psi))=0) :
   PeriodEquation.applyOperator period=0 := by
 apply PowerSeries.ext
 intro n
 rw [period,← operator_constant_term,h,HahnSeries.coeff_zero,map_zero]
lemma period_equation_of_symmetry
   (h : ct ((t:Series)^6*value (PFCertificate.symSum PFCertificate.thetaTarget)*
       (↑familyUnit⁻¹:Series)^4) = (16:ℕ) • ct (seriesOperator (ins psi))) :
   PeriodEquation.applyOperator period=0 := by
 apply period_equation_of_cusp_operator
 rw [symmetrized_residue_zero] at h
 ext1; funext n
 have he := congrArg (HahnSeries.coeff.addMonoidHom (R:=ℤ) n) h
 rw [map_zero,map_nsmul,nsmul_eq_mul] at he
 have hn : (16:ℤ)≠0 := by decide
 exact (mul_eq_zero.mp he.symm).resolve_left hn
end A329105.CuspSeries
end
section
namespace A329105.CuspSymmetry
open AddMonoidAlgebra CartierResidue CuspSeries PFCertificate
open PackedLaurent (Form)
open PackedLaurent.Form
open SparseLaurent (Exp paramExp)
private def error (s : Exp →+ Exp) := Form.sub (subst s family) family
private lemma equal_of_bounds (s : Exp →+ Exp) (hr : radius (error s) ≤ 4)
   (hm : mass (error s) < ((2:ℤ)^bits).natAbs) (hp : pack2 bits (error s)=0) :
   denotation (subst s family)=denotation family := by
 rw [pack2_eq] at hp
 have hz := zero_of_pack_zero _ (pow_ne_zero _ (by norm_num)) _ hr hm hp
 change denotation (subst s family) + (single 0 (-1) : Laurent Exp)*denotation family=0 at hz
 have h : (single 0 (-1) : Laurent Exp)= -1 := by rw [single_neg]; rfl
 rw [h,neg_one_mul,← sub_eq_add_neg] at hz
 exact sub_eq_zero.mp hz
private lemma flip_denotation (x y z : Bool) : denotation (subst (flip x y z) family)=denotation family := by
 cases x <;> cases y <;> cases z <;> apply equal_of_bounds <;> decide +kernel
lemma flip_family (x y z : Bool) : value (subst (flip x y z) family)=value family :=
 congrArg specialize (flip_denotation x y z)
private lemma subst_logDiff (s : Exp →+ Exp) (w : Exp →+ ℤ) (g : Form) :
   subst s (logDiff (w.comp s) g)=logDiff w (subst s g) := by
 induction g with
 | atom e n => rfl
 | add g h hg hh => simp only [subst,logDiff,hg,hh]
 | mul g h hg hh => simp only [subst,logDiff,hg,hh]
private lemma logPoly_sub (u v : Exp →+ ℤ) (g : Laurent Exp) :
   logPoly (u-v) g=logPoly u g-logPoly v g := by
 ext e
 simp [sub_mul,coeff_sub,Finsupp.sub_apply]
lemma parameter_chain_rule_shifted (s : Exp →+ Exp) (w : XYZ →+ ℤ)
   (hs : paramExp.comp s=paramExp-(w.comp xyz).comp s) (g : Form) :
   value (logDiff paramExp (subst s g)) =
     value (subst s (logDiff paramExp g))-logTorus w (value (subst s g)) := by
 rw [← subst_logDiff s paramExp,log_value,← subst_logDiff s (w.comp xyz),hs]
 simp only [value,denote_subst,denote_logDiff,logPoly_sub,map_sub]
private noncomputable def factor : Series := (4-(cUnit:Series))*(↑cUnit⁻¹:Series)
private lemma log_factor (w : XYZ →+ ℤ) : logTorus w factor=0 := by
 have h : logTorus w (↑cUnit⁻¹:Series)=0 := by
   rw [(logTorus w).leibniz_of_mul_eq_one
     (show (↑cUnit⁻¹:Series)*(cUnit:Series)=1 by rw [← Units.val_mul,inv_mul_cancel,Units.val_one]),log_c,smul_zero]
 have h4 : logTorus w (4:Series)=0 := (logTorus w).map_natCast 4
 simp only [factor,Derivation.leibniz,smul_eq_mul,h,h4,map_sub,log_c,mul_zero,add_zero,sub_zero]
noncomputable def transformedEuler (w : XYZ →+ ℤ) : Derivation ℤ Series Series :=
 eulerDeriv + factor • logTorus w
lemma transformedEuler_value (s : Exp →+ Exp) (w : XYZ →+ ℤ)
   (hs : paramExp.comp s=paramExp-(w.comp xyz).comp s) (g : Form) :
   transformedEuler w (value (subst s g)) = factor*value (subst s (logDiff paramExp g)) := by
 simp only [transformedEuler,Derivation.add_apply,Derivation.smul_apply,smul_eq_mul,
   euler_value,parameter_chain_rule_shifted s w hs,factor]
 ring
@[simp] private lemma val_mul_subst (s : Exp →+ Exp) (g h : Form) :
   value (subst s (Form.mul g h))=value (subst s g)*value (subst s h) := by
 rw [subst,value_mul]
@[simp] private lemma val_constant_subst (s : Exp →+ Exp) (n : ℤ) :
   value (subst s (Form.constant n))=(n:Series) := by
 rw [Form.constant,subst,map_zero]
 exact value_constant n
@[simp] private lemma val_scale_subst (s : Exp →+ Exp) (n : ℤ) (g : Form) :
   value (subst s (Form.scale n g))=(n:Series)*value (subst s g) := by
 simp only [Form.scale,val_mul_subst,val_constant_subst]
@[simp] private lemma val_sub_subst (s : Exp →+ Exp) (g h : Form) :
   value (subst s (Form.sub g h))=value (subst s g)-value (subst s h) := by
 simp only [Form.sub,subst,value_add,val_scale_subst]
 ring
@[simp] private lemma val_pow_subst (s : Exp →+ Exp) (g : Form) (k : ℕ) :
   value (subst s (Form.pow g k))=value (subst s g)^k := by
 induction k with
 | zero => simp [Form.pow]
 | succ k ih => simp only [Form.pow,val_mul_subst,ih,pow_succ']
private lemma val_param_subst (s : Exp →+ Exp) (hs : ∀ j : ℤ, s (0,0,0,j)=(0,0,0,j)) :
   value (subst s parameter)=(cUnit:Series) := by
 rw [show subst s parameter=parameter by simp only [parameter,subst,hs],value_parameter]
private lemma val_deriv_subst (s : Exp →+ Exp) (hs : ∀ j : ℤ, s (0,0,0,j)=(0,0,0,j)) (g : Form) :
   value (subst s (derivParam g))=(↑cUnit⁻¹:Series)*value (subst s (logDiff paramExp g)) := by
 have ho : (single ((0,0,0):XYZ) (1:ℤ):Coeff)=1 := rfl
 have hc := map_one (HahnSeries.C : Coeff →+* Series)
 simp only [derivParam,subst,hs,value_mul,atom_value,Int.cast_one,one_mul,zpow_neg_one,ho,hc]
private lemma dMul (D : Derivation ℤ Series Series) (a b : Series) : D (a*b)=a*D b+b*D a := by
 simpa only [smul_eq_mul] using D.leibniz a b
private lemma dPow (D : Derivation ℤ Series Series) (a : Series) (n : ℕ) :
   D (a^n) = (n:Series)*a^(n-1)*D a := by
 rw [D.leibniz_pow,nsmul_eq_mul,smul_eq_mul,mul_assoc]
lemma transformed_numerator (s : Exp →+ Exp) (w : XYZ →+ ℤ)
   (hs : paramExp.comp s=paramExp-(w.comp xyz).comp s)
   (hc : ∀ j : ℤ, s (0,0,0,j)=(0,0,0,j))
   (hf : value (subst s family)=value family) (n : ℕ) :
   value (subst s (thetaNumerator n))=value family^(n+1)*((transformedEuler w)^[n] (ins psi)) := by
 have hl : value (subst s lambda)=value lambda := by
   simp only [lambda,val_mul_subst,val_pow_subst,val_sub_subst,val_param_subst s hc,val_constant_subst,
     value_mul,value_pow,value_sub,value_parameter,value_constant]
 induction n with
 | zero =>
   simp only [thetaNumerator,val_scale_subst,hl,Nat.zero_add,pow_one,Function.iterate_zero_apply]
   linear_combination -psi_matches_certificate
 | succ n ih =>
   have h₀ (g : Form) : (4-(cUnit:Series))*value (subst s (derivParam g)) =
       transformedEuler w (value (subst s g)) := by
     rw [val_deriv_subst s hc,transformedEuler_value s w hs,factor,mul_assoc]
   simp only [thetaNumerator,val_mul_subst,val_sub_subst,val_constant_subst,
     val_param_subst s hc,val_scale_subst,Int.cast_ofNat]
   push_cast
   calc
     _ = transformedEuler w (value (subst s (thetaNumerator n)))*value family-
         ((n:Series)+1)*value (subst s (thetaNumerator n))*transformedEuler w (value family) := by
       rw [←hf]
       linear_combination value (subst s family)*h₀ (thetaNumerator n) -
         ((n:Series)+1)*value (subst s (thetaNumerator n))*h₀ family
     _ = _ := by
       rw [ih,dMul,dPow,Nat.add_sub_cancel,Function.iterate_succ_apply',pow_succ (value family) (n+1)]
       push_cast
       ring
@[simp] lemma ct_euler_coeff (s : Series) (n : ℤ) :
   (ct (eulerDeriv s)).coeff n = n*(ct s).coeff n := by
 change ((euler s).coeff n).coeff 0=n*(s.coeff n).coeff 0
 rw [coeff_euler,zsmul_eq_mul,coeff_int_mul]
lemma ct_iterate_transformed (w : XYZ →+ ℤ) (r : ℕ) (g : Series) :
   ct (((transformedEuler w)^[r]) g)=ct (eulerDeriv^[r] g) := by
 have hz (q : Series) : ct (factor*logTorus w q)=0 := by
   have h := (logTorus w).leibniz factor q
   rw [log_factor,smul_zero,add_zero,smul_eq_mul] at h
   rw [←h,ct_logTorus]
 induction r with
 | zero => rfl
 | succ r ih =>
   rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
   ext1; funext n
   simp only [transformedEuler,Derivation.add_apply,Derivation.smul_apply,smul_eq_mul,
     map_add,hz,add_zero,ct_euler_coeff]
   exact congrArg (fun q : LaurentSeries ℤ => n*q.coeff n) ih
private lemma subst_comp (s u : Exp →+ Exp) (g : Form) : subst s (subst u g)=subst (s.comp u) g := by
 induction g with
 | atom e n => rfl
 | add g h hg hh => simp only [subst,hg,hh]
 | mul g h hg hh => simp only [subst,hg,hh]
private lemma val_sum_subst (s : Exp →+ Exp) (gs : List Form) :
   value (subst s (Form.sum gs))=(gs.map fun g=>value (subst s g)).sum := by
 induction gs with
 | nil => simp [Form.sum]
 | cons g gs ih =>
   change value (Form.add (subst s g) (subst s (Form.sum gs))) = _
   rw [value_add,ih,List.map_cons,List.sum_cons]
private lemma transformed_term (s : Exp →+ Exp) (w : XYZ →+ ℤ)
   (hs : paramExp.comp s=paramExp-(w.comp xyz).comp s)
   (hc : ∀ j : ℤ, s (0,0,0,j)=(0,0,0,j))
   (hf : value (subst s family)=value family) :
   ct ((t:Series)^6*value (subst s thetaTarget)*(↑familyUnit⁻¹:Series)^4) =
     ct (seriesOperator (ins psi)) := by
 have h₀ (j : Fin 7) : (t:Series)^6*((cUnit:Series)-4)^(6-j.val)=(t:Series)^j.val := by
   have hj : j.val≤ 6 := by omega
   rw [show (6:ℕ)=j.val+(6-j.val) by omega,pow_add,
     show j.val+(6-j.val)-j.val=6-j.val by omega,mul_assoc,←mul_pow,tc4,one_pow,mul_one]
 have huv : value family*(↑familyUnit⁻¹:Series)=1 := by
   rw [← familyUnit_val,← Units.val_mul,mul_inv_cancel,Units.val_one]
 have h₁ (k : Fin 4) : value family^(k.val+1)*value family^(3-k.val)*(↑familyUnit⁻¹:Series)^4=1 := by
   rw [← pow_add,show k.val+1+(3-k.val)=4 by omega,←mul_pow,huv,one_pow]
 ext1; funext n
 simp only [coeff_ct,thetaTarget,val_sum_subst,List.map_flatten,List.sum_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_apply,
   seriesOperator,Finset.mul_sum,Finset.sum_mul,HahnSeries.coeff_sum,map_sum]
 apply Finset.sum_congr rfl
 intro j _
 apply Finset.sum_congr rfl
 intro k _
 split_ifs with h
 · simp [h]
 · simp only [val_scale_subst,val_mul_subst,val_pow_subst,val_param_subst s hc,val_sub_subst,val_constant_subst,Int.cast_ofNat,
     hf,transformed_numerator s w hs hc hf]
   have he : (t:Series)^6*((PeriodEquation.operator j k : Series)*
       (value family^(k.val+1)*((transformedEuler w)^[k.val] (ins psi))*value family^(3-k.val)*
         ((cUnit:Series)-4)^(6-j.val)))*(↑familyUnit⁻¹:Series)^4 =
       (PeriodEquation.operator j k : Series)*(t:Series)^j.val*((transformedEuler w)^[k.val] (ins psi)) := by
     calc
       _ = ((t:Series)^6*((cUnit:Series)-4)^(6-j.val)) *
           (value family^(k.val+1)*value family^(3-k.val)*(↑familyUnit⁻¹:Series)^4) *
           ((PeriodEquation.operator j k : Series)*((transformedEuler w)^[k.val] (ins psi))) := by ring
       _ = _ := by rw [h₀,h₁]; ring
   rw [he,coeff_times_t,coeff_times_t]
   exact congrArg (fun q : LaurentSeries ℤ => PeriodEquation.operator j k*q.coeff (n-j.val))
     (ct_iterate_transformed w k.val (ins psi))
private lemma transformed_term_concrete (sw x y z : Bool) :
   ct ((t:Series)^6*value (subst (if sw then swapYZ.comp (flip x y z) else flip x y z) thetaTarget)*
       (↑familyUnit⁻¹:Series)^4)=ct (seriesOperator (ins psi)) := by
 let w := (if y then (if sw then CartierResidue.zExp else CartierResidue.yExp) else 0)+
   (if z then (if sw then CartierResidue.yExp else CartierResidue.zExp) else 0)
 apply transformed_term _ w
 · ext e
   cases sw <;> cases y <;> cases z <;>
     simp [w,paramExp,PFCertificate.flip,sg,swapYZ,xyz,CartierResidue.yExp,CartierResidue.zExp,sub_eq_add_neg,add_assoc] <;> ring
 · intro j
   cases sw <;> cases x <;> cases y <;> cases z <;> simp [PFCertificate.flip,sg,swapYZ]
 · cases sw
   · exact flip_family x y z
   · change value (subst (swapYZ.comp (flip x y z)) family)=value family
     rw [← subst_comp]
     apply congrArg specialize
     rw [denote_subst,flip_denotation x y z,← denote_subst]
     apply equal_of_bounds <;> decide +kernel
lemma period_equation : PeriodEquation.applyOperator period=0 := by
 apply period_equation_of_symmetry
 let M : Series →+ LaurentSeries ℤ := {
   toFun x := ct ((t:Series)^6*x*(↑familyUnit⁻¹:Series)^4)
   map_zero' := by simp
   map_add' x y := by simp [mul_add,add_mul]
 }
 change M (value (symSum thetaTarget)) = _
 simp only [symSum,value_add,map_add,value_sum,val_sum_subst,map_list_sum,List.map_map]
 have h (sw x y z : Bool) : M (value (subst (if sw then swapYZ.comp (flip x y z) else flip x y z) thetaTarget))=
     ct (seriesOperator (ins psi)) := transformed_term_concrete sw x y z
 have h₀ (x y z : Bool) := h false x y z
 have h₁ (x y z : Bool) := h true x y z
 simp only [Bool.false_eq_true,if_false] at h₀
 simp only [if_true] at h₁
 simp only [Function.comp_apply,subst_comp,h₀,h₁,signs,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,
   List.nil_append,List.cons_append,List.append_nil,List.sum_cons,List.sum_nil]
 abel
end A329105.CuspSymmetry
end
section
namespace A329073.H3
open scoped PowerSeries
open Filter Topology A329105.PeriodEquation
noncomputable section
def lq3 : Polynomial ℤ := (Polynomial.X - 1) * (3 * Polynomial.X + 1) ^ 3 * (4 * Polynomial.X + 1) * (5 * Polynomial.X - 1)
def lq2 : Polynomial ℤ := 3 * Polynomial.X * (3 * Polynomial.X + 1) ^ 3 * (30 * Polynomial.X ^ 2 - 19 * Polynomial.X - 1)
def lq1 : Polynomial ℤ := Polynomial.X * (3 * Polynomial.X + 1) *
 (1170 * Polynomial.X ^ 4 + 231 * Polynomial.X ^ 3 - 215 * Polynomial.X ^ 2 - 71 * Polynomial.X - 3)
def lq0 : Polynomial ℤ := Polynomial.X *
 (1620 * Polynomial.X ^ 5 + 999 * Polynomial.X ^ 4 - 36 * Polynomial.X ^ 3 - 102 * Polynomial.X ^ 2 - 24 * Polynomial.X - 1)
def lr3 : Polynomial ℤ := lq3 * Polynomial.X ^ 3
def lr2 : Polynomial ℤ := 3 * lq3 * Polynomial.X ^ 2 + lq2 * Polynomial.X ^ 2
def lr1 : Polynomial ℤ := (lq3 + lq2 + lq1) * Polynomial.X
def ev (p : Polynomial ℤ) (z : ℝ) : ℝ := p.eval₂ (Int.castRingHom ℝ) z
def φ : Polynomial ℤ →+* PowerSeries ℝ :=
 (PowerSeries.map (Int.castRingHom ℝ)).comp Polynomial.coeToPowerSeries.ringHom
lemma φX : φ Polynomial.X = PowerSeries.X := by simp [φ]
lemma tau_ev (p : Polynomial ℤ) : AnalyticAt ℝ (ev p) 0 ∧ tau (ev p) = φ p := tau_poly' p
lemma opL1_eq (z a b c d : ℝ) : opL1 z a b c d = ev lq0 z * a + ev lr1 z * b + ev lr2 z * c + ev lr3 z * d := by
 have hv (p : Polynomial ℤ) : ev p z = Polynomial.eval₂RingHom (Int.castRingHom ℝ) z p := rfl
 rw [hv, hv, hv, hv]
 simp only [lq0, lr1, lr2, lr3, lq1, lq2, lq3, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one,
   Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
 unfold opL1 q3 q2 q1 q0
 ring
lemma ao_sum (g : PowerSeries ℝ) : applyOperator g =
   ∑ k : Fin 4, (∑ j : Fin 7, PowerSeries.C (operator j k : ℝ) * PowerSeries.X ^ (j : ℕ)) * (euler (R := ℝ))^[k] g := by
 unfold applyOperator row
 simp only [Finset.mul_sum, Finset.sum_mul]
 rw [Finset.sum_comm]
 refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
 ring
lemma ao_split (g : PowerSeries ℝ) : applyOperator g = φ lq0 * g + φ lq1 * euler g + φ lq2 * euler (euler g) +
   φ lq3 * euler (euler (euler g)) := by
 rw [ao_sum, Fin.sum_univ_four]
 have e0 : (∑ j : Fin 7, PowerSeries.C (operator j 0 : ℝ) * PowerSeries.X ^ (j : ℕ)) = φ lq0 := by
   simp [Fin.sum_univ_seven, operator, lq0, φX, map_ofNat] <;> ring
 have e1 : (∑ j : Fin 7, PowerSeries.C (operator j 1 : ℝ) * PowerSeries.X ^ (j : ℕ)) = φ lq1 := by
   simp [Fin.sum_univ_seven, operator, lq1, φX, map_ofNat] <;> ring
 have e2 : (∑ j : Fin 7, PowerSeries.C (operator j 2 : ℝ) * PowerSeries.X ^ (j : ℕ)) = φ lq2 := by
   simp [Fin.sum_univ_seven, operator, lq2, φX, map_ofNat] <;> ring
 have e3 : (∑ j : Fin 7, PowerSeries.C (operator j 3 : ℝ) * PowerSeries.X ^ (j : ℕ)) = φ lq3 := by
   simp [Fin.sum_univ_seven, operator, lq3, φX, map_ofNat] <;> ring
 rw [e0, e1, e2, e3]
 rfl
lemma dX (h : PowerSeries ℝ) : PowerSeries.derivative ℝ (PowerSeries.X * h) =
   h + PowerSeries.X * PowerSeries.derivative ℝ h := by
 rw [Derivation.leibniz, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul, mul_one]; ring
lemma ao_D (g : PowerSeries ℝ) : applyOperator g = φ lq0 * g + φ lr1 * PowerSeries.derivative ℝ g +
   φ lr2 * PowerSeries.derivative ℝ (PowerSeries.derivative ℝ g) +
   φ lr3 * PowerSeries.derivative ℝ (PowerSeries.derivative ℝ (PowerSeries.derivative ℝ g)) := by
 rw [ao_split]
 simp only [euler, dX, Derivation.leibniz, PowerSeries.derivative_X, smul_eq_mul, lr1, lr2, lr3, map_mul, map_add,
   map_pow, map_ofNat, φX, Derivation.map_one_eq_zero, mul_zero, add_zero, zero_add]
 ring
lemma eu_map (H : PowerSeries ℤ) (k : ℕ) : (euler (R := ℝ))^[k] (PowerSeries.map (Int.castRingHom ℝ) H) =
   PowerSeries.map (Int.castRingHom ℝ) ((euler (R := ℤ))^[k] H) := by
 ext n
 simp [coeff_iterate_euler, PowerSeries.coeff_map]
lemma ao_map (H : PowerSeries ℤ) :
   applyOperator (PowerSeries.map (Int.castRingHom ℝ) H) = PowerSeries.map (Int.castRingHom ℝ) (applyOperator H) := by
 simp only [applyOperator, row, map_sum, map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C, eu_map, eq_intCast,
   Int.cast_id, map_intCast]
lemma tau_solution (G : ℝ → ℝ) (hG : AnalyticAt ℝ G 0)
   (hL : ∀ᶠ z in 𝓝 (0 : ℝ), opL1 z (G z) (deriv G z) (deriv (deriv G) z) (deriv (deriv (deriv G)) z) = 0) :
   applyOperator (tau G) = 0 := by
 have h1 : AnalyticAt ℝ (deriv G) 0 := hG.deriv
 have h2 : AnalyticAt ℝ (deriv (deriv G)) 0 := h1.deriv
 have h3 : AnalyticAt ℝ (deriv (deriv (deriv G))) 0 := h2.deriv
 have e : (fun z => opL1 z (G z) (deriv G z) (deriv (deriv G) z) (deriv (deriv (deriv G)) z)) =
     fun z => ((ev lq0 z * G z + ev lr1 z * deriv G z) + ev lr2 z * deriv (deriv G) z) +
       ev lr3 z * deriv (deriv (deriv G)) z := funext fun z => opL1_eq _ _ _ _ _
 have ht := tau_eq_zero (f := fun z => opL1 z (G z) (deriv G z) (deriv (deriv G) z) (deriv (deriv (deriv G)) z)) hL
 rw [e] at ht
 have a0 := an_mul (tau_ev lq0).1 hG
 have a1 := an_mul (tau_ev lr1).1 h1
 have a2 := an_mul (tau_ev lr2).1 h2
 have a3 := an_mul (tau_ev lr3).1 h3
 rw [tau_add (an_add (an_add a0 a1) a2) a3, tau_add (an_add a0 a1) a2, tau_add a0 a1,
   tau_mul (tau_ev lq0).1 hG, tau_mul (tau_ev lr1).1 h1, tau_mul (tau_ev lr2).1 h2, tau_mul (tau_ev lr3).1 h3,
   (tau_ev lq0).2, (tau_ev lr1).2, (tau_ev lr2).2, (tau_ev lr3).2] at ht
 simp only [tau_deriv] at ht
 rw [ao_D]
 exact ht
lemma Lop_analytic_vanish (G : ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ) (hG : AnalyticOnNhd ℝ G (Set.Ioo (-33/163) δ))
   (hL : ∀ z ∈ Set.Ioo (-33/163 : ℝ) 0, opL1 z (G z) (deriv G z) (deriv (deriv G) z) (deriv (deriv (deriv G)) z) = 0) :
   ∀ᶠ z in 𝓝 (0 : ℝ), opL1 z (G z) (deriv G z) (deriv (deriv G) z) (deriv (deriv (deriv G)) z) = 0 := by
 have h0 : AnalyticAt ℝ G 0 := hG 0 ⟨by norm_num, hδ⟩
 have h1 : AnalyticAt ℝ (deriv G) 0 := h0.deriv
 have h2 : AnalyticAt ℝ (deriv (deriv G)) 0 := h1.deriv
 have h3 : AnalyticAt ℝ (deriv (deriv (deriv G))) 0 := h2.deriv
 have e : (fun z => opL1 z (G z) (deriv G z) (deriv (deriv G) z) (deriv (deriv (deriv G)) z)) =
     fun z => ((ev lq0 z * G z + ev lr1 z * deriv G z) + ev lr2 z * deriv (deriv G) z) +
       ev lr3 z * deriv (deriv (deriv G)) z := funext fun z => opL1_eq _ _ _ _ _
 have hA : AnalyticAt ℝ (fun z => opL1 z (G z) (deriv G z) (deriv (deriv G) z) (deriv (deriv (deriv G)) z)) 0 := by
   rw [e]
   exact an_add (an_add (an_add (an_mul (tau_ev lq0).1 h0) (an_mul (tau_ev lr1).1 h1)) (an_mul (tau_ev lr2).1 h2))
     (an_mul (tau_ev lr3).1 h3)
 rcases hA.eventually_eq_zero_or_eventually_ne_zero with h | h
 · exact h
 · exfalso
   have hmem : Set.Ioo (-33/163 : ℝ) 0 ∈ 𝓝[<] (0 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
   have hne : ∀ᶠ z in 𝓝[<] (0 : ℝ),
       opL1 z (G z) (deriv G z) (deriv (deriv G) z) (deriv (deriv (deriv G)) z) ≠ 0 :=
     h.filter_mono (nhdsWithin_mono _ fun z hz => ne_of_lt (Set.mem_Iio.mp hz))
   obtain ⟨z, hz1, hz2⟩ := (hne.and hmem).exists
   exact hz1 (hL z hz2)
lemma period_unique (G : ℝ → ℝ) (δ : ℝ) (hδ : 0 < δ) (hG : AnalyticOnNhd ℝ G (Set.Ioo (-33/163) δ))
   (h0 : G 0 = 1)
   (hL : ∀ z ∈ Set.Ioo (-33/163 : ℝ) 0, opL1 z (G z) (deriv G z) (deriv (deriv G) z) (deriv (deriv (deriv G)) z) = 0) :
   ∀ z ∈ Set.Ioo (-33/163 : ℝ) 0, G z = Hz z := by
 have hG0 : AnalyticAt ℝ G 0 := hG 0 ⟨by norm_num, hδ⟩
 have hsol := tau_solution G hG0 (Lop_analytic_vanish G hδ hG hL)
 have hper : applyOperator (PowerSeries.map (Int.castRingHom ℝ) A329105.CuspSeries.period) = 0 := by
   rw [ao_map, A329105.CuspSymmetry.period_equation, map_zero]
 have hc : PowerSeries.constantCoeff (tau G) = PowerSeries.constantCoeff (PowerSeries.map (Int.castRingHom ℝ) A329105.CuspSeries.period) := by
   rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
     coeff_tau, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, A329105.CuspSeries.constant_period]
   simp [h0]
 have hτ : tau G = PowerSeries.map (Int.castRingHom ℝ) A329105.CuspSeries.period := unique_solution _ _ hsol hper hc
 have hev : G =ᶠ[𝓝 0] Hz := by
   filter_upwards [tau_hasSum hG0, Hz_hasSum] with x hx hy
   rw [hτ] at hx
   have e : (fun n => PowerSeries.coeff n (PowerSeries.map (Int.castRingHom ℝ) A329105.CuspSeries.period) * x ^ n) =
       fun n => ((PowerSeries.coeff n A329105.CuspSeries.period : ℤ) : ℝ) * x ^ n := by
     funext n; rw [PowerSeries.coeff_map, eq_intCast]
   rw [e] at hx
   exact hx.unique hy
 set S := Set.Ioo (-33/163 : ℝ) (min δ (1/50))
 have hS : IsPreconnected S := isPreconnected_Ioo
 have h0S : (0 : ℝ) ∈ S := ⟨by norm_num, lt_min hδ (by norm_num)⟩
 have hGS : AnalyticOnNhd ℝ G S := fun x hx => hG x ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩
 have hHS : AnalyticOnNhd ℝ Hz S := fun x hx => Hz_analytic x ⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩
 have heq := hGS.eqOn_of_preconnected_of_eventuallyEq hHS hS h0S hev
 intro z hz
 exact heq ⟨hz.1, hz.2.trans (lt_min hδ (by norm_num))⟩
end
end A329073.H3
end
section
namespace A329073.H3
open Filter Topology
def PeriodUnique : Prop := ∀ (G : ℝ → ℝ) (δ : ℝ), 0 < δ → AnalyticOnNhd ℝ G (Set.Ioo (-33/163) δ) → G 0 = 1 →
 (∀ z ∈ Set.Ioo (-33/163 : ℝ) 0, opL z (G z) (deriv G z) (deriv (deriv G) z) (deriv (deriv (deriv G)) z) = 0) →
 ∀ z ∈ Set.Ioo (-33/163 : ℝ) 0, G z = Hfam (1 + 1/z)
lemma hasDerivAt_A5_z0 : HasDerivAt A5 (deriv A5 (-1/5)) (-1/5) := by
 have hz := z0_J
 obtain ⟨b0,b1,_⟩ := jet_x.1 _ hz
 have hm := x5_mem hz
 obtain ⟨c0,_,_⟩ := jetR _ hm
 obtain ⟨g0,_,_⟩ := jet_hg _ (J_sub hz)
 have hi := b1.inv (x1_ne hz)
 have D := (((((b0.const_mul 5).mul (c0.comp _ b0)).mul g0).mul hi))
 have heq : A5 =ᶠ[nhds (-1/5)] fun t => 5*x5 t*(rT ∘ x5) t*hg t*(x1 t)⁻¹ := by
   filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht
   have dx : deriv x5 t=x1 t := (jet_x.1 t ht).1.deriv
   obtain ⟨h1,h2,h3'⟩ := Jw_dom (J_sub ht)
   have hs := (s3_pos h1 h2).ne'
   have hx := x1_ne ht
   simp only [Function.comp_apply]
   unfold A5 hg rT
   rw [dx]
   field_simp [hs,hx,h3'] <;> ring
 exact (D.congr_of_eventuallyEq heq).differentiableAt.hasDerivAt
lemma mem_J_of_near {a : ℝ} (h1 : -5 < a) (h2 : a < -79/20) : (a-1)⁻¹ ∈ J := by
 have hne : a-1 ≠ 0 := by intro h; linarith
 have e : (a-1)*(a-1)⁻¹ = 1 := mul_inv_cancel₀ hne
 have ha : a - 1 < 0 := by linarith
 show -33/163 < (a-1)⁻¹ ∧ (a-1)⁻¹ < 0
 constructor
 · by_contra hc
   push_neg at hc
   nlinarith
 · by_contra hc
   push_neg at hc
   nlinarith
lemma sun_of_ramanujan (hU : PeriodUnique) : ∀ S : ℝ,
   HasSum (fun k : ℕ => (20 * (k:ℝ) + 3) * (((4*k).choose (2*k) : ℝ) * ((2*k).choose k : ℝ)^2) / (-1024:ℝ)^k) S →
   HasSum (fun k : ℕ => (40 * (k : ℝ) + 13) / (-50 : ℝ) ^ k * (OMA.S_oeis_a329073.U k : ℝ))
     (55 * Real.sqrt 15 / 72 * S) := by
 intro S hS
 obtain ⟨hH, hsum, htsum⟩ := sun_certificate
 obtain ⟨δ, Gx, hδ, hA, h0, hGJ, hL⟩ := G5_extends_ode
 have hEq : ∀ z ∈ J, G5 z = Hfam (1 + 1/z) := fun z hz => (hGJ z hz).symm.trans (hU Gx δ hδ hA h0 hL z hz)
 have hm : |x5 (-1/5)| < 1/256 := by rw [x5_z0, abs_lt]; constructor <;> norm_num
 have hne : x5 (-1/5) ≠ 0 := by rw [x5_z0]; norm_num
 have hT : HasDerivAt TR (Tθ 1 (x5 (-1/5)) / x5 (-1/5)) (x5 (-1/5)) := by
   have h := hasDerivAt_Tθ 0 hm hne
   rwa [show Tθ 0 = TR from funext Tθ_zero] at h
 have hx5 : HasDerivAt x5 (deriv x5 (-1/5)) (-1/5) := (jet_x.1 _ z0_J).1.differentiableAt.hasDerivAt
 have hG5 : HasDerivAt G5 (deriv A5 (-1/5) * TR (x5 (-1/5)) +
     A5 (-1/5) * (Tθ 1 (x5 (-1/5)) / x5 (-1/5) * deriv x5 (-1/5))) (-1/5) := by
   have e : G5 = fun t => A5 t * (TR ∘ x5) t := rfl
   rw [e]
   exact hasDerivAt_A5_z0.mul (hT.comp (-1/5) hx5)
 have hz0 : ((-4:ℝ) - 1)⁻¹ = -1/5 := by norm_num
 have hφ : HasDerivAt (fun a : ℝ => (a - 1)⁻¹) (-1/25) (-4) := by
   have h := ((hasDerivAt_id' (-4:ℝ)).sub_const 1).inv (by norm_num)
   exact h.congr_deriv (by norm_num)
 have h2 : HasDerivAt G5 (deriv A5 (-1/5) * TR (x5 (-1/5)) +
     A5 (-1/5) * (Tθ 1 (x5 (-1/5)) / x5 (-1/5) * deriv x5 (-1/5))) (((-4:ℝ) - 1)⁻¹) := by
   rw [hz0]; exact hG5
 have hcomp := h2.comp (-4) hφ
 have hev : Hfam =ᶠ[𝓝 (-4)] fun a : ℝ => G5 ((a - 1)⁻¹) := by
   filter_upwards [Ioo_mem_nhds (show (-5:ℝ) < -4 by norm_num) (show (-4:ℝ) < -79/20 by norm_num)] with a ha
   rw [hEq _ (mem_J_of_near ha.1 ha.2), one_div, inv_inv, show 1 + (a - 1) = a by ring]
 have hdval := hH.unique (hcomp.congr_of_eventuallyEq hev)
 have hH4 : Hfam (-4) = G5 (-1/5) := by
   rw [hev.eq_of_nhds]; show G5 (((-4:ℝ) - 1)⁻¹) = G5 (-1/5); rw [hz0]
 have hm' : |(-1/1024:ℝ)| < 1/256 := by rw [abs_lt]; constructor <;> norm_num
 have hR := ((hasSum_Tθ 0 hm').mul_left 3).add ((hasSum_Tθ 1 hm').mul_left 20)
 have e : (fun k : ℕ => (20 * (k:ℝ) + 3) * (((4*k).choose (2*k) : ℝ) * ((2*k).choose k : ℝ)^2) / (-1024:ℝ)^k) =
     fun k : ℕ => 3 * ((k:ℝ)^0*hc k*(-1/1024:ℝ)^k) + 20 * ((k:ℝ)^1*hc k*(-1/1024:ℝ)^k) := by
   funext k
   rw [show (-1/1024:ℝ) = (-1024)⁻¹ by norm_num, inv_pow]
   simp only [hc, pow_zero, pow_one]
   ring
 have hR' : HasSum (fun k : ℕ => (20 * (k:ℝ) + 3) * (((4*k).choose (2*k) : ℝ) * ((2*k).choose k : ℝ)^2) /
     (-1024:ℝ)^k) (3 * Tθ 0 (-1/1024) + 20 * Tθ 1 (-1/1024)) := by rw [e]; exact hR
 have hSv := hS.unique hR'
 rw [Tθ_zero] at hSv
 have hs3 := z0_identities
 have key : ∑' k : ℕ, (40 * (k : ℝ) + 13) / (-50 : ℝ) ^ k * (OMA.S_oeis_a329073.U k : ℝ) =
     55 * Real.sqrt 15 / 72 * S := by
   rw [htsum, hdval, hH4, hSv]
   unfold G5
   rw [x5_z0]
   linear_combination TR (-1/1024) * hs3.1 + (-1024 * Tθ 1 (-1/1024)) * hs3.2
 rw [← key]
 exact hsum.hasSum
lemma period_unique_holds : PeriodUnique := by
 unfold PeriodUnique
 intro G δ hδ hG h0 hL z hz
 have hL1 : ∀ z ∈ Set.Ioo (-33/163 : ℝ) 0,
     opL1 z (G z) (deriv G z) (deriv (deriv G) z) (deriv (deriv (deriv G)) z) = 0 := by
   intro w hw
   have h := hL w hw
   unfold opL p3 p2 p1 p0 at h
   unfold opL1 q3 q2 q1 q0
   exact h
 rw [period_unique G δ hδ hG h0 hL1 z hz]
 exact Hz_eq_Hfam hz.2.ne (Dz_pos hz.1).ne'
lemma sun_ramanujan : ∀ S : ℝ,
   HasSum (fun k : ℕ => (20 * (k:ℝ) + 3) * (((4*k).choose (2*k) : ℝ) * ((2*k).choose k : ℝ)^2) / (-1024:ℝ)^k) S →
   HasSum (fun k : ℕ => (40 * (k : ℝ) + 13) / (-50 : ℝ) ^ k * (OMA.S_oeis_a329073.U k : ℝ))
     (55 * Real.sqrt 15 / 72 * S) :=
 sun_of_ramanujan period_unique_holds
end A329073.H3
end
theorem oeis_a329073_R1_H3_case2Proof : OMA.R_oeis_a329073_R1_H3_R1.H2 := A329073.H3.sun_ramanujan

end OMACombCase2


theorem OMA.solution : OMA.R_oeis_a329073_R1.H3 :=
  OMA.R_oeis_a329073_R1_H3_R1.main OMACombCase1.oeis_a329073_R1_H3_case1Proof OMACombCase2.oeis_a329073_R1_H3_case2Proof
