import OMAReductions.R_mo_119134_R1_H2_R1
import Mathlib

-- Step mo-119134.R1.H2.R1.H1. Its premise (a rational relation a*F0(1)+b*F1(1) = q*e) never holds:
-- below, lin_irrational (my generalization of the merged root proof's limit_irrational) shows
-- a*f0+b*f1 is irrational. The merged root proof proofs/mo-119134.lean is
-- copied verbatim below (credit to its authors as stated in its header), with its final
-- theorem renamed from OMA.solution to OMA.rootSolution_mo_119134.
/-
SPDX-License-Identifier: Apache-2.0
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Formal statement by @ashikul, based on the question of Alex on MathOverflow (https://mathoverflow.net/questions/119134, CC BY-SA).
Proof adapted from @xor2k, lefttosolve2/open-math-agents PR #226056.
Source: https://github.com/xor2k/open-math-agents/blob/745f9cc79b2d97471feebbd6ef6a78b545e0931a/proofs/mo-119134.lean
Source commit: 745f9cc79b2d97471feebbd6ef6a78b545e0931a
PR commit credit: xor2k (@xor2k).
Changes: added attribution and normalized line endings.
-/


open Filter Finset
open scoped Topology Nat

namespace OMA_Helpers

private noncomputable def mass (n : ℕ) : ℝ :=
  Real.exp (-(1 / 2)) * ((1 / 2) ^ n / (n ! : ℝ))

private theorem mass_pos (n : ℕ) : 0 < mass n := by
  unfold mass
  positivity

private theorem mass_sum : HasSum mass 1 := by
  have H := (NormedSpace.expSeries_div_hasSum_exp (1 / 2 : ℝ)).mul_left
    (Real.exp (-(1 / 2)))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at H
  exact H

private theorem mass_le_one (n : ℕ) : mass n ≤ 1 := by
  rw [← mass_sum.tsum_eq]
  exact mass_sum.summable.le_tsum n (fun i _ => (mass_pos i).le)

private theorem mass_step (n : ℕ) :
    (n + 1 : ℝ) * mass (n + 1) = (1 / 2) * mass n := by
  simp only [mass, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have h : (0 : ℝ) < (n ! : ℝ) := by positivity
  field_simp

private noncomputable def limit (n : ℕ) : ℝ :=
  ∑' k : ℕ, mass k * mass (k + n)

private theorem term_sum (n : ℕ) : Summable (fun k : ℕ => mass k * mass (k + n)) := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (mass_pos k).le (mass_pos _).le) (fun k => ?_) mass_sum.summable
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (mass_le_one (k + n)) (mass_pos k).le

private theorem limit_pos (n : ℕ) : 0 < limit n := by
  refine lt_of_lt_of_le (show 0 < mass 0 * mass (0 + n) from mul_pos (mass_pos _) (mass_pos _)) ?_
  exact (term_sum n).le_tsum 0 (fun k _ => mul_nonneg (mass_pos _).le (mass_pos _).le)

private theorem limit_step (n : ℕ) :
    limit n = 2 * (n + 1 : ℝ) * limit (n + 1) + limit (n + 2) := by
  have H (k : ℕ) : mass k * mass (k + n) =
      2 * ((k : ℝ) + n + 1) * (mass k * mass (k + (n + 1))) := by
    have Hk := mass_step (k + n)
    push_cast at Hk
    rw [Nat.add_assoc] at Hk
    linear_combination -2 * mass k * Hk
  have H₀ : mass 0 * mass (0 + n) =
      2 * (n + 1 : ℝ) * (mass 0 * mass (0 + (n + 1))) := by
    simpa using H 0
  have H₁ (k : ℕ) : mass (k + 1) * mass ((k + 1) + n) =
      2 * (n + 1 : ℝ) * (mass (k + 1) * mass ((k + 1) + (n + 1))) +
        mass k * mass (k + (n + 2)) := by
    rw [H]
    have he : k + 1 + (n + 1) = k + (n + 2) := by omega
    rw [he]
    push_cast
    linear_combination 2 * mass (k + (n + 2)) * mass_step k
  have hs₀ := (term_sum n).tsum_eq_zero_add
  have hs₁ := (term_sum (n + 1)).tsum_eq_zero_add
  have hs : Summable (fun k : ℕ => mass (k + 1) * mass (k + 1 + (n + 1))) :=
    (summable_nat_add_iff 1).2 (term_sum (n + 1))
  have hs₂ :
      (∑' k : ℕ, mass (k + 1) * mass (k + 1 + n)) =
      2 * (n + 1 : ℝ) * (∑' k : ℕ, mass (k + 1) * mass (k + 1 + (n + 1))) +
        limit (n + 2) := by
    simp_rw [H₁]
    rw [(hs.mul_left _).tsum_add (term_sum (n + 2)), tsum_mul_left]
    rfl
  change limit n = _ at hs₀
  change limit (n + 1) = _ at hs₁
  rw [hs₀, hs₁, H₀, hs₂]
  ring

private def pairs : ((ℕ × ℕ) ⊕ (ℕ × ℕ)) ≃ (ℕ × ℕ) where
  toFun := Sum.elim (fun p => (p.2, p.2 + p.1)) (fun p => (p.2 + p.1 + 1, p.2))
  invFun p := if p.1 ≤ p.2 then Sum.inl (p.2 - p.1, p.1) else Sum.inr (p.1 - p.2 - 1, p.2)
  left_inv := by
    rintro (⟨n,k⟩ | ⟨n,k⟩)
    · simp
    · change (if k + n + 1 ≤ k then _ else _) = _
      simp [show ¬ k + n + 1 ≤ k by omega, show k + n + 1 - k - 1 = n by omega]
  right_inv := by
    rintro ⟨a,b⟩
    by_cases h : a ≤ b
    · simp [h, show a + (b - a) = b by omega]
    · simp [h, show b + (a - b - 1) + 1 = a by omega]

private theorem limit_sum : Summable limit ∧ 2 * (∑' n, limit n) - limit 0 = 1 := by
  let f : ℕ × ℕ → ℝ := fun p => mass p.1 * mass p.2
  have hn : Summable (fun n => ‖mass n‖) := by
    simpa only [Real.norm_eq_abs, abs_of_pos (mass_pos _)] using mass_sum.summable
  have hf : Summable f := summable_mul_of_summable_norm hn hn
  have ht : ∑' p, f p = 1 := by
    have ht := mass_sum.summable.tsum_mul_tsum mass_sum.summable hf
    rw [mass_sum.tsum_eq, mul_one] at ht
    exact ht.symm
  have he : Summable (f ∘ pairs) := pairs.summable_iff.mpr hf
  have hleft : Summable ((f ∘ pairs) ∘ (Sum.inl : ℕ × ℕ → _)) :=
    he.comp_injective Sum.inl_injective
  have hright : Summable ((f ∘ pairs) ∘ (Sum.inr : ℕ × ℕ → _)) :=
    he.comp_injective Sum.inr_injective
  have hl : Summable (fun p : ℕ × ℕ => mass p.2 * mass (p.2 + p.1)) := hleft
  have hr : Summable (fun p : ℕ × ℕ => mass p.2 * mass (p.2 + (p.1 + 1))) := by
    have H := hright
    change Summable (fun p : ℕ × ℕ => mass (p.2 + p.1 + 1) * mass p.2) at H
    simpa only [Nat.add_assoc, mul_comm (mass (_ + (_ + 1)))] using H
  have hs : Summable limit := hl.prod
  refine ⟨hs, ?_⟩
  have H := pairs.tsum_eq f
  change (∑' i, (f ∘ pairs) i) = _ at H
  rw [ht, Summable.tsum_sum hleft hright] at H
  change (∑' p : ℕ × ℕ, mass p.2 * mass (p.2 + p.1)) +
    (∑' p : ℕ × ℕ, mass (p.2 + p.1 + 1) * mass p.2) = 1 at H
  simp_rw [Nat.add_assoc, mul_comm (mass (_ + (_ + 1)))] at H
  rw [hl.tsum_prod, hr.tsum_prod] at H
  change (∑' n, limit n) + (∑' n : ℕ, limit (n + 1)) = 1 at H
  linarith [hs.tsum_eq_zero_add]

private theorem choose_limit (j k : ℕ) (sign : Bool) :
    Tendsto (fun m : ℕ => ((if sign then m + j else m - j).choose k : ℝ) *
      (1 / (2 * (m : ℝ))) ^ k) atTop (𝓝 ((1 / 2 : ℝ) ^ k / (k ! : ℝ))) := by
  let a : ℕ → ℕ := fun m => if sign then m + j else m - j
  have H (i : ℕ) : Tendsto (fun m : ℕ => ((a m - i : ℕ) : ℝ) /
      (2 * (m : ℝ))) atTop (𝓝 (1 / 2)) := by
    let c : ℝ := ((if sign then (j : ℝ) else -(j : ℝ)) - i)
    have ht : Tendsto (fun m : ℕ => 1 / 2 + (c / 2) / (m : ℝ)) atTop
        (𝓝 (1 / 2 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)
    rw [add_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop (j + i + 1)] with m hm
    have hm₀ : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have he : ((a m - i : ℕ) : ℝ) = (m : ℝ) + c := by
      cases sign
      · simp only [a, c, Bool.false_eq_true, if_false]
        rw [Nat.cast_sub (show i ≤ m - j by omega), Nat.cast_sub (show j ≤ m by omega)]
        ring
      · simp only [a, c, if_true]
        rw [Nat.cast_sub (show i ≤ m + j by omega), Nat.cast_add]
        ring
    rw [he]
    field_simp
  have hp : Tendsto (fun m : ℕ => ∏ i ∈ range k, ((a m - i : ℕ) : ℝ) /
      (2 * (m : ℝ))) atTop (𝓝 ((1 / 2 : ℝ) ^ k)) := by
    simpa only [Finset.prod_const, Finset.card_range] using
      (tendsto_finsetProd (range k) (fun i _ => H i))
  refine (hp.div_const (k ! : ℝ)).congr' (Eventually.of_forall fun m => ?_)
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, ← Nat.cast_prod,
    ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose]
  rw [Nat.cast_mul]
  change (↑(k !) * ↑((a m).choose k) / (2 * (m : ℝ)) ^ k) / ↑(k !) =
    ↑((a m).choose k) * (1 / (2 * (m : ℝ))) ^ k
  rw [div_pow, one_pow, div_div, mul_comm _ (k ! : ℝ), ← div_div,
    mul_div_cancel_left₀ _ (by positivity : (k ! : ℝ) ≠ 0)]
  ring

private theorem failure_limit (d : ℕ) :
    Tendsto (fun m : ℕ => (1 - 1 / (2 * (m : ℝ))) ^ (2 * m - d))
      atTop (𝓝 (Real.exp (-1))) := by
  let u : ℕ → ℝ := fun m => 1 - 1 / (2 * (m : ℝ))
  have hu : Tendsto u atTop (𝓝 (1 : ℝ)) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ))
    simpa only [u, div_div, sub_zero, mul_comm (2 : ℝ)] using h
  have hp : Tendsto (fun m : ℕ => u m ^ m) atTop (𝓝 (Real.exp (-(1 / 2)))) := by
    convert Real.tendsto_one_add_div_pow_exp (-(1 / 2)) using 2
    unfold u
    ring
  have h := (hp.mul hp).div (hu.pow d) (by simp)
  rw [← Real.exp_add, one_pow, div_one, show -(1 / 2 : ℝ) + -(1 / 2) = -1 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (d + 1)] with m hm
  have hm₀ : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hu₀ : u m ≠ 0 := by
    unfold u
    have : 1 / (2 * (m : ℝ)) < 1 := (div_lt_iff₀ (by linarith)).2 (by linarith)
    linarith
  change u m ^ m * u m ^ m / u m ^ d = u m ^ (2 * m - d)
  rw [← pow_add, div_eq_mul_inv, ← pow_sub₀ _ hu₀ (show d ≤ m + m by omega)]
  rw [two_mul]

private noncomputable def summand (r s m k : ℕ) : ℝ :=
  if k < m - r - s + 1 then
    ((m + r).choose k : ℝ) * ((m - r).choose (k + s) : ℝ) *
    (1 / (2 * (m : ℝ))) ^ (2 * k + s) *
    (1 - 1 / (2 * (m : ℝ))) ^ (2 * m - (2 * k + s))
  else 0

private theorem limit_probability (r s : ℕ) :
    Tendsto (fun m => OMA.S_mo_119134.netGainProbability m r s) atTop (𝓝 (limit s)) := by
  have hs : Summable (fun k : ℕ => (1 : ℝ) ^ k / (k ! : ℝ)) :=
    Real.summable_pow_div_factorial 1
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := summand r s)
    (g := fun k => mass k * mass (k + s)) hs
  have ht (k : ℕ) : Tendsto (fun m => summand r s m k) atTop
      (𝓝 (mass k * mass (k + s))) := by
    have h := ((choose_limit r k true).mul (choose_limit r (k + s) false)).mul
      (failure_limit (2 * k + s))
    have he : ((1 / 2 : ℝ) ^ k / (k ! : ℝ)) * ((1 / 2 : ℝ) ^ (k + s) / ((k + s)! : ℝ)) *
        Real.exp (-1) = mass k * mass (k + s) := by
      rw [mass, mass, show (-1 : ℝ) = -(1 / 2) + -(1 / 2) by norm_num, Real.exp_add]
      ring
    rw [he] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (r + s + k)] with m hm
    simp only [summand, if_pos (show k < m - r - s + 1 by omega), if_true,
      Bool.false_eq_true, if_false]
    rw [show 2 * k + s = k + (k + s) by omega, pow_add]
    ring
  have hb : ∀ᶠ m : ℕ in atTop, ∀ k, ‖summand r s m k‖ ≤ (1 : ℝ) ^ k / (k ! : ℝ) := by
    filter_upwards [eventually_ge_atTop (r + 1)] with m hm
    intro k
    unfold summand
    split_ifs with hk
    · let p : ℝ := 1 / (2 * (m : ℝ))
      have hm₀ : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      have hp₀ : 0 ≤ p := by positivity
      have hp₁ : p ≤ 1 := (div_le_iff₀ (by linarith)).2 (by linarith)
      have hc (j : ℕ) (hj : j ≤ 2 * m) (l : ℕ) :
          (j.choose l : ℝ) * p ^ l ≤ 1 / (l ! : ℝ) := by
        have hn : (j : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hj
        have H := mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div (α := ℝ) l j)
          (pow_nonneg hp₀ l)
        calc
          _ ≤ (j : ℝ) ^ l / (l ! : ℝ) * p ^ l := H
          _ = ((j : ℝ) * p) ^ l / (l ! : ℝ) := by rw [mul_pow]; ring
          _ ≤ _ := by
            have hbase : (j : ℝ) * p ≤ 1 := by
              change (j : ℝ) * (1 / (2 * (m : ℝ))) ≤ 1
              rw [mul_one_div]
              exact (div_le_iff₀ (by linarith : 0 < 2 * (m : ℝ))).2 (by simpa using hn)
            exact div_le_div_of_nonneg_right
              (by simpa using pow_le_pow_left₀ (by positivity : 0 ≤ (j : ℝ) * p) hbase l)
              (by positivity)
      change ‖((m + r).choose k : ℝ) * ((m - r).choose (k + s) : ℝ) *
        p ^ (2 * k + s) * (1 - p) ^ (2 * m - (2 * k + s))‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [sub_nonneg.mpr hp₁])]
      have h₁ := hc (m + r) (by omega) k
      have h₂ := hc (m - r) (by omega) (k + s)
      have h₃ : (1 - p) ^ (2 * m - (2 * k + s)) ≤ 1 :=
        pow_le_one₀ (sub_nonneg.mpr hp₁) (by linarith)
      have h₄ : (1 : ℝ) / ((k + s)! : ℝ) ≤ 1 := by
        apply (div_le_iff₀ (by positivity)).2
        simp only [one_mul]
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero (k + s))
      calc
        _ = (((m + r).choose k : ℝ) * p ^ k) *
            (((m - r).choose (k + s) : ℝ) * p ^ (k + s)) *
            (1 - p) ^ (2 * m - (2 * k + s)) := by
              nth_rw 1 [show 2 * k + s = k + (k + s) by omega]
              rw [pow_add]
              ring
        _ ≤ (1 / (k ! : ℝ)) * 1 * 1 := by
          gcongr
          exact h₂.trans h₄
        _ = _ := by simp
    · simp
  refine (h ht hb).congr' (Eventually.of_forall fun m => ?_)
  rw [tsum_eq_sum (s := range (m - r - s + 1))]
  · exact sum_congr rfl fun k hk => if_pos (mem_range.mp hk)
  · intro k hk
    exact if_neg (fun h => hk (mem_range.mpr h))

private def coefficient (a b : ℤ) : ℕ → ℤ
  | 0 => a
  | 1 => b
  | n + 2 => coefficient a b n - 2 * (n + 1 : ℤ) * coefficient a b (n + 1)

private theorem coefficient_step (a b : ℤ) (n : ℕ) :
    (coefficient a b (n + 2) : ℝ) =
      (coefficient a b n : ℝ) - 2 * (n + 1 : ℝ) * (coefficient a b (n + 1) : ℝ) := by
  simp only [coefficient, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_add,
    Int.cast_natCast, Int.cast_one]

private theorem limit_coeff (n : ℕ) :
    limit n = (coefficient 1 0 n : ℝ) * limit 0 + (coefficient 0 1 n : ℝ) * limit 1 := by
  let P (n : ℕ) := limit n = (coefficient 1 0 n : ℝ) * limit 0 +
    (coefficient 0 1 n : ℝ) * limit 1
  have H (n : ℕ) : P n ∧ P (n + 1) := by
    induction n with
    | zero => simp [P, coefficient]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      change P (n + 2)
      unfold P
      rw [coefficient_step, coefficient_step]
      have h₀ : P n := ih.1
      have h₁ : P (n + 1) := ih.2
      unfold P at h₀ h₁
      linear_combination -(limit_step n) + h₀ - 2 * (n + 1 : ℝ) * h₁
  exact (H n).1

private theorem abs_sub_opposite (x y : ℝ) (h : x * y ≤ 0) : |x - y| = |x| + |y| := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have hy : 0 ≤ y := by
      by_contra! hy
      exact (not_lt_of_ge h) (mul_pos_of_neg_of_neg hx hy)
    rw [abs_of_nonpos hx.le, abs_of_nonneg hy, abs_of_nonpos (by linarith : x - y ≤ 0)]
    ring
  · simp [hx]
  · have hy : y ≤ 0 := by
      by_contra! hy
      exact (not_lt_of_ge h) (mul_pos hx hy)
    rw [abs_of_nonneg hx.le, abs_of_nonpos hy, abs_of_nonneg (by linarith : 0 ≤ x - y)]
    ring

private def weight : ℕ → ℤ
  | 0 => 1
  | _ + 1 => 2

private theorem weight_le (k : ℕ) : |(weight k : ℝ)| ≤ 2 := by
  cases k <;> norm_num [weight]

private theorem weighted_prefix (f : ℕ → ℝ) (n : ℕ) (hn : 0 < n) :
    (∑ k ∈ range n, (weight k : ℝ) * f k) = 2 * (∑ k ∈ range n, f k) - f 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      simp [weight]
      ring
    | succ n =>
      rw [sum_range_succ, sum_range_succ (f := f), ih (Nat.succ_pos n)]
      change 2 * (∑ k ∈ range (n + 1), f k) - f 0 + (2 : ℝ) * f (n + 1) = _
      ring

private theorem tail_bounds (N : ℕ) :
    2 * limit N < 2 * (∑' k : ℕ, limit (k + N)) ∧
      2 * (∑' k : ℕ, limit (k + N)) ≤ 4 * limit N := by
  have he : Summable (fun k : ℕ => limit (k + N)) :=
    (summable_nat_add_iff N).2 limit_sum.1
  constructor
  · have h := he.sum_le_tsum (range 2) (fun k _ => (limit_pos (k + N)).le)
    simp only [sum_range_succ, sum_range_zero, zero_add] at h
    linarith [limit_pos (1 + N)]
  · have hstep (n : ℕ) : limit (n + 1) ≤ limit n / 2 := by
      have hp := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (limit_pos (n + 1)).le
      linarith [limit_step n, limit_pos (n + 2)]
    have hb (k : ℕ) : limit (k + N) ≤ limit N * (1 / 2 : ℝ) ^ k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show k + 1 + N = k + N + 1 by omega, pow_succ]
        linarith [hstep (k + N), ih]
    have hg := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    have h := he.tsum_le_tsum hb (hg.mul_left (limit N))
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h
    norm_num at h
    linarith

private theorem limit_irrational (s : ℕ) : Irrational (limit s) := by
  rw [irrational_iff_ne_rational]
  intro a b hb hrat
  let A := coefficient 1 0
  let B := coefficient 0 1
  let d (n k : ℕ) : ℤ := A k * B n - B k * A n
  let v (n : ℕ) : ℝ := d n s
  have vstep (n : ℕ) : v (n + 2) = v n - 2 * (n + 1 : ℝ) * v (n + 1) := by
    simp only [v, d, A, B, Int.cast_sub, Int.cast_mul, coefficient_step]
    ring
  have vzero : v s = 0 := by simp only [v, d, mul_comm, sub_self, Int.cast_zero]
  have hw (n : ℕ) : |v (n + 1) * limit n - v n * limit (n + 1)| = limit s := by
    induction n with
    | zero =>
      have h : v 1 * limit 0 - v 0 * limit 1 = limit s := by
        rw [limit_coeff s]
        have h₀ : v 0 = -(B s : ℝ) := by
          simp [v, d, A, B, coefficient]
        have h₁ : v 1 = (A s : ℝ) := by
          simp [v, d, A, B, coefficient]
        rw [h₀, h₁]
        ring
      rw [Nat.zero_add, h, abs_of_pos (limit_pos s)]
    | succ n ih =>
      rw [vstep]
      have h : (v n - 2 * (n + 1 : ℝ) * v (n + 1)) * limit (n + 1) -
          v (n + 1) * limit (n + 2) =
          -(v (n + 1) * limit n - v n * limit (n + 1)) := by
        linear_combination v (n + 1) * limit_step n
      rw [h, abs_neg, ih]
  have vone : |v (s + 1)| = 1 := by
    have H := hw s
    rw [vzero, zero_mul, sub_zero, abs_mul, abs_of_pos (limit_pos s)] at H
    exact (mul_left_inj' (ne_of_gt (limit_pos s))).mp (by simpa only [one_mul] using H)
  have vsign (n : ℕ) (hn : s ≤ n) : v n * v (n + 1) ≤ 0 := by
    induction n, hn using Nat.le_induction with
    | base => simp [vzero]
    | succ n hn ih =>
      rw [vstep]
      have H := mul_nonneg (show 0 ≤ 2 * (n + 1 : ℝ) by positivity) (sq_nonneg (v (n + 1)))
      nlinarith only [ih, H]
  have vgrow (n : ℕ) (hn : s + 1 ≤ n) : 2 * (n : ℝ) * |v n| ≤ |v (n + 1)| := by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
    rw [show k + 1 + 1 = k + 2 by omega, vstep]
    have H : v k * (2 * (k + 1 : ℝ) * v (k + 1)) ≤ 0 := by
      calc
        _ = (2 * (k + 1 : ℝ)) * (v k * v (k + 1)) := by ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (vsign k (by omega))
    rw [abs_sub_opposite _ _ H, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (k + 1 : ℝ)),
      Nat.cast_succ]
    linarith [abs_nonneg (v k)]
  have vlarge (j : ℕ) : (j + 1 : ℝ) ≤ |v (s + 1 + j)| := by
    induction j with
    | zero => simpa using vone.ge
    | succ j ih =>
      have h := vgrow (s + 1 + j) (by omega)
      have hh : (1 : ℝ) ≤ (s + 1 + j : ℕ) := by exact_mod_cast (show 1 ≤ s + 1 + j by omega)
      have h₂ := mul_nonneg (sub_nonneg.mpr hh) (abs_nonneg (v (s + 1 + j)))
      push_cast
      change (j : ℝ) + 1 + 1 ≤ |v ((s + 1 + j) + 1)|
      nlinarith only [h, h₂, ih, Nat.cast_nonneg (α := ℝ) j]
  let W (n : ℕ) := ∑ k ∈ range n, |v k|
  have Wnonneg (n : ℕ) : 0 ≤ W n := sum_nonneg (fun _ _ => abs_nonneg _)
  have Wbound (n : ℕ) (hn : s + 2 ≤ n) : W n ≤ W (s + 2) + |v n| / 2 := by
    induction n, hn using Nat.le_induction with
    | base => linarith [abs_nonneg (v (s + 2))]
    | succ n hn ih =>
      change (∑ k ∈ range (n + 1), |v k|) ≤ W (s + 2) + |v (n + 1)| / 2
      rw [sum_range_succ]
      change W n + |v n| ≤ _
      have h₂ : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
      have h₃ := mul_nonneg (sub_nonneg.mpr h₂) (abs_nonneg (v n))
      nlinarith only [ih, vgrow n (by omega), h₃, abs_nonneg (v n)]
  obtain ⟨j, hj⟩ := exists_nat_gt (2 * W (s + 2) + 3 * |(b : ℝ)| * limit s + 1)
  let N := s + 1 + j
  have hj₁ : 1 < (j : ℝ) := by
    linarith [Wnonneg (s + 2), mul_nonneg (by positivity : 0 ≤ 3 * |(b : ℝ)|)
      (limit_pos s).le]
  have hN : s + 2 ≤ N := by
    have H : 1 < j := by exact_mod_cast hj₁
    dsimp [N]
    omega
  have hN₀ : 0 < N := by omega
  have habs : 0 < |v N| := by linarith [vlarge j]
  have hW : W N ≤ |v N| := by
    have H := Wbound N hN
    have h : (j + 1 : ℝ) ≤ |v N| := vlarge j
    nlinarith only [H, h, hj, mul_nonneg (by positivity : 0 ≤ 3 * |(b : ℝ)|)
      (limit_pos s).le]
  have hsmall : 2 * (N : ℝ) * |v N| * limit N ≤ limit s := by
    have H := hw N
    have hx : (v (N + 1) * limit N) * (v N * limit (N + 1)) ≤ 0 := by
      calc
        _ = (limit N * limit (N + 1)) * (v N * v (N + 1)) := by ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (limit_pos N).le (limit_pos _).le) (vsign N (by omega))
    rw [abs_sub_opposite _ _ hx, abs_mul, abs_of_pos (limit_pos N)] at H
    exact (mul_le_mul_of_nonneg_right (vgrow N (by omega)) (limit_pos N).le).trans
      (by linarith [abs_nonneg (v N * limit (N + 1))])
  let C : ℤ := ∑ k ∈ range N, weight k * d k s
  let D : ℤ := ∑ k ∈ range N, weight k * d N k
  let T : ℝ := 2 * ∑' k : ℕ, limit (k + N)
  have hC : |(C : ℝ)| ≤ 2 * |v N| := by
    have he : (C : ℝ) = ∑ k ∈ range N, (weight k : ℝ) * v k := by
      simp only [C, Int.cast_sum, Int.cast_mul, v]
    rw [he]
    calc
      _ ≤ ∑ k ∈ range N, |(weight k : ℝ) * v k| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ range N, 2 * |v k| := by
        apply sum_le_sum
        intro k hk
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (weight_le k) (abs_nonneg _)
      _ = 2 * W N := by rw [mul_sum]
      _ ≤ _ := by linarith
  have htotal : (∑ k ∈ range N, (weight k : ℝ) * limit k) + T = 1 := by
    rw [weighted_prefix _ _ hN₀]
    have h := limit_sum.1.sum_add_tsum_nat_add N
    unfold T
    linarith [limit_sum.2]
  have hdet (k : ℕ) : v N * limit k =
      (d N k : ℝ) * limit s + v k * limit N := by
    simp only [v, d, A, B, Int.cast_sub, Int.cast_mul]
    rw [limit_coeff k, limit_coeff s, limit_coeff N]
    ring
  have hrel : v N = (D : ℝ) * limit s + (v N * T + (C : ℝ) * limit N) := by
    calc
      v N = v N * ((∑ k ∈ range N, (weight k : ℝ) * limit k) + T) := by
        rw [htotal, mul_one]
      _ = (D : ℝ) * limit s + (v N * T + (C : ℝ) * limit N) := by
        simp only [mul_add, C, D, Int.cast_sum, Int.cast_mul, mul_sum, sum_mul]
        simp_rw [mul_left_comm (v N), hdet, mul_add, sum_add_distrib, mul_assoc]
        ring
  let R : ℝ := v N * T + (C : ℝ) * limit N
  have hlo : 2 * limit N < T := (tail_bounds N).1
  have hhi : T ≤ 4 * limit N := (tail_bounds N).2
  have hT : 0 ≤ T := by linarith [limit_pos N]
  have hRne : R ≠ 0 := by
    have HH : |(C : ℝ) * limit N| < |v N * T| := by
      rw [abs_mul, abs_mul, abs_of_pos (limit_pos N), abs_of_nonneg hT]
      calc
        _ ≤ (2 * |v N|) * limit N := mul_le_mul_of_nonneg_right hC (limit_pos N).le
        _ = |v N| * (2 * limit N) := by ring
        _ < _ := mul_lt_mul_of_pos_left hlo habs
    intro he
    change v N * T + (C : ℝ) * limit N = 0 at he
    have hh : (C : ℝ) * limit N = -(v N * T) := by linarith only [he]
    rw [hh, abs_neg] at HH
    exact (lt_irrefl _) HH
  have hRle : |R| ≤ 6 * (|v N| * limit N) := by
    calc
      _ ≤ |v N * T| + |(C : ℝ) * limit N| := abs_add_le _ _
      _ = |v N| * T + |(C : ℝ)| * limit N := by
        rw [abs_mul (v N) T, abs_mul (C : ℝ) (limit N), abs_of_nonneg hT,
          abs_of_pos (limit_pos N)]
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hhi (abs_nonneg (v N)),
        mul_le_mul_of_nonneg_right hC (limit_pos N).le]
  have hb₀ : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hab : (b : ℝ) * limit s = a := by
    rw [hrat, mul_comm]
    exact div_mul_cancel₀ _ hb₀
  let z : ℤ := b * d N s - D * a
  have hz : (z : ℝ) = (b : ℝ) * R := by
    change v N = (D : ℝ) * limit s + R at hrel
    simp only [z, Int.cast_sub, Int.cast_mul]
    change (b : ℝ) * v N - (D : ℝ) * a = (b : ℝ) * R
    linear_combination (b : ℝ) * hrel + (D : ℝ) * hab
  have hz₀ : z ≠ 0 := by
    intro h
    have H := mul_ne_zero hb₀ hRne
    exact H (by simpa [h] using hz.symm)
  have hz₁ : (1 : ℝ) ≤ |(z : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hz₀
  have hNj : (j : ℝ) ≤ N := by exact_mod_cast (show j ≤ N by dsimp [N]; omega)
  have hNt : 3 * |(b : ℝ)| * limit s < N := by linarith [Wnonneg (s + 2)]
  have hcontr : |(z : ℝ)| < 1 := by
    rw [hz, abs_mul]
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN₀
    apply (lt_of_mul_lt_mul_left ?_ hNpos.le)
    have h₁ := mul_le_mul_of_nonneg_left hRle
      (show 0 ≤ (N : ℝ) * |(b : ℝ)| by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hsmall
      (show 0 ≤ 3 * |(b : ℝ)| by positivity)
    nlinarith only [h₁, h₂, hNt]
  exact (not_lt_of_ge hz₁) hcontr

end OMA_Helpers

theorem OMA.rootSolution_mo_119134 : type_of% @OMA.S_mo_119134.main := by
  intro r s
  exact ⟨OMA_Helpers.limit s, OMA_Helpers.limit_probability r s, OMA_Helpers.limit_irrational s⟩

namespace OMA_Helpers

/-! Step H2: the irrationality argument of `limit_irrational` above, run for an arbitrary
nonzero integer combination of `limit 0` and `limit 1` instead of `limit s`. The sequence
`v` below plays the role of `d n s`; a sign change of `v` replaces the zero `v s = 0`. -/

private theorem f_eq_limit (s : ℕ) :
    Real.exp (-1) * ∑' k : ℕ, 1 / ((2 : ℝ) ^ (2 * k + s) * (k.factorial : ℝ) *
      ((k + s).factorial : ℝ)) = limit s := by
  unfold limit
  rw [← tsum_mul_left]
  congr 1
  funext k
  unfold mass
  have h1 : Real.exp (-1) = Real.exp (-(1 / 2)) * Real.exp (-(1 / 2)) := by
    rw [← Real.exp_add]; norm_num
  rw [h1]
  have hk : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have hks : (0 : ℝ) < ((k + s).factorial : ℝ) := by positivity
  have hk' := hk.ne'
  have hks' := hks.ne'
  have e1 : ((1:ℝ) / 2) ^ (k * 2) * 2 ^ (k * 2) = 1 := by rw [← mul_pow]; norm_num
  have e2 : ((1:ℝ) / 2) ^ s * 2 ^ s = 1 := by rw [← mul_pow]; norm_num
  first
    | (simp only [div_pow, one_pow]; field_simp; ring1)
    | (field_simp; ring_nf; linear_combination (-(((1:ℝ) / 2) ^ s * 2 ^ s)) * e1 - e2)

private theorem lin_irrational (α β : ℤ) (hαβ : α ≠ 0 ∨ β ≠ 0) :
    Irrational ((α : ℝ) * limit 0 + (β : ℝ) * limit 1) := by
  rw [irrational_iff_ne_rational]
  intro a b hb hrat
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = (α : ℝ) * limit 0 + (β : ℝ) * limit 1 := ⟨_, rfl⟩
  rw [← hxdef] at hrat
  let A := coefficient 1 0
  let B := coefficient 0 1
  let d (n k : ℕ) : ℤ := A k * B n - B k * A n
  let vz (n : ℕ) : ℤ := α * B n - β * A n
  let v (n : ℕ) : ℝ := vz n
  have vstep (n : ℕ) : v (n + 2) = v n - 2 * (n + 1 : ℝ) * v (n + 1) := by
    simp only [v, vz, A, B, Int.cast_sub, Int.cast_mul, coefficient_step]
    ring
  have vzstep (n : ℕ) : vz (n + 2) = vz n - 2 * ((n : ℤ) + 1) * vz (n + 1) := by
    have h := vstep n
    simp only [v] at h
    exact_mod_cast h
  have hw (n : ℕ) : |v (n + 1) * limit n - v n * limit (n + 1)| = |x| := by
    induction n with
    | zero =>
      have h₀ : v 0 = -(β : ℝ) := by simp [v, vz, A, B, coefficient]
      have h₁ : v 1 = (α : ℝ) := by simp [v, vz, A, B, coefficient]
      rw [Nat.zero_add, h₀, h₁, hxdef]
      congr 1
      ring
    | succ n ih =>
      rw [vstep]
      have h : (v n - 2 * (n + 1 : ℝ) * v (n + 1)) * limit (n + 1) -
          v (n + 1) * limit (n + 2) =
          -(v (n + 1) * limit n - v n * limit (n + 1)) := by
        linear_combination v (n + 1) * limit_step n
      rw [h, abs_neg, ih]
  have e0 : vz 0 = -β := by simp [vz, A, B, coefficient]
  have e1 : vz 1 = α := by simp [vz, A, B, coefficient]
  have back (m : ℕ) (h1 : vz (m + 1) = 0) (h2 : vz (m + 2) = 0) : vz m = 0 := by
    have h := vzstep m
    rw [h1, h2, mul_zero, sub_zero] at h
    exact h.symm
  have nondeg (n : ℕ) : vz n ≠ 0 ∨ vz (n + 1) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have hall : ∀ k, vz k = 0 ∧ vz (k + 1) = 0 → vz 0 = 0 ∧ vz 1 = 0 := by
      intro k
      induction k with
      | zero => exact id
      | succ k ih => exact fun hk => ih ⟨back k hk.1 hk.2, hk.1⟩
    obtain ⟨h0, h1⟩ := hall n hcon
    rcases hαβ with h | h
    · exact h (by rw [← e1]; exact h1)
    · exact h (by rw [e0] at h0; omega)
  have exists_change : ∃ s0, vz s0 * vz (s0 + 1) ≤ 0 := by
    by_contra hcon
    push_neg at hcon
    have dec (n : ℕ) : vz (n + 1) ^ 2 < vz n ^ 2 := by
      have p1 := hcon n
      have p2 := hcon (n + 1)
      have hn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
      rw [show n + 1 + 1 = n + 2 from rfl, vzstep n] at p2
      have hw0 : vz (n + 1) ≠ 0 := by
        intro h; rw [h, mul_zero] at p1; exact lt_irrefl 0 p1
      have hsq := mul_nonneg hn (sq_nonneg (vz (n + 1)))
      rcases lt_or_gt_of_ne hw0 with hneg | hpos
      · have hu : vz n < 2 * vz (n + 1) := by
          by_contra hc
          push_neg at hc
          have h5 := mul_le_mul_of_nonpos_left hc hneg.le
          nlinarith
        nlinarith [sq_nonneg (vz n - 2 * vz (n + 1)),
          mul_pos_of_neg_of_neg (sub_neg.mpr hu) hneg, mul_pos_of_neg_of_neg hneg hneg]
      · have hu : 2 * vz (n + 1) < vz n := by
          by_contra hc
          push_neg at hc
          have h5 := mul_le_mul_of_nonneg_left hc hpos.le
          nlinarith
        nlinarith [sq_nonneg (vz n - 2 * vz (n + 1)),
          mul_pos (sub_pos.mpr hu) hpos, mul_pos hpos hpos]
    have bound (n : ℕ) : vz n ^ 2 + (n : ℤ) ≤ vz 0 ^ 2 := by
      induction n with
      | zero => simp
      | succ n ih =>
        have h := dec n
        push_cast
        linarith
    have h1 := bound ((vz 0 ^ 2).toNat + 1)
    have h2 := sq_nonneg (vz ((vz 0 ^ 2).toNat + 1))
    have h3 : (((vz 0 ^ 2).toNat : ℕ) : ℤ) = vz 0 ^ 2 := Int.toNat_of_nonneg (sq_nonneg _)
    simp only [Nat.cast_add, Nat.cast_one, h3] at h1
    linarith
  obtain ⟨s0, hs0⟩ := exists_change
  have vsign (n : ℕ) (hn : s0 ≤ n) : v n * v (n + 1) ≤ 0 := by
    induction n, hn using Nat.le_induction with
    | base =>
      show (vz s0 : ℝ) * (vz (s0 + 1) : ℝ) ≤ 0
      exact_mod_cast hs0
    | succ n hn ih =>
      rw [vstep]
      have H := mul_nonneg (show 0 ≤ 2 * (n + 1 : ℝ) by positivity) (sq_nonneg (v (n + 1)))
      nlinarith only [ih, H]
  have vgrow (n : ℕ) (hn : s0 + 1 ≤ n) : 2 * (n : ℝ) * |v n| ≤ |v (n + 1)| := by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
    rw [show k + 1 + 1 = k + 2 by omega, vstep]
    have H : v k * (2 * (k + 1 : ℝ) * v (k + 1)) ≤ 0 := by
      calc
        _ = (2 * (k + 1 : ℝ)) * (v k * v (k + 1)) := by ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (vsign k (by omega))
    rw [abs_sub_opposite _ _ H, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (k + 1 : ℝ)),
      Nat.cast_succ]
    linarith [abs_nonneg (v k)]
  obtain ⟨s1, hs1, hv1⟩ : ∃ s1, s0 + 1 ≤ s1 ∧ 1 ≤ |v s1| := by
    rcases nondeg (s0 + 1) with h | h
    · refine ⟨s0 + 1, le_rfl, ?_⟩
      show (1 : ℝ) ≤ |((vz (s0 + 1) : ℤ) : ℝ)|
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs h
    · refine ⟨s0 + 1 + 1, by omega, ?_⟩
      show (1 : ℝ) ≤ |((vz (s0 + 1 + 1) : ℤ) : ℝ)|
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs h
  have vlarge (j : ℕ) : (j + 1 : ℝ) ≤ |v (s1 + j)| := by
    induction j with
    | zero => simpa using hv1
    | succ j ih =>
      have h := vgrow (s1 + j) (by omega)
      have hh : (1 : ℝ) ≤ (s1 + j : ℕ) := by exact_mod_cast (show 1 ≤ s1 + j by omega)
      have h₂ := mul_nonneg (sub_nonneg.mpr hh) (abs_nonneg (v (s1 + j)))
      push_cast
      change (j : ℝ) + 1 + 1 ≤ |v ((s1 + j) + 1)|
      nlinarith only [h, h₂, ih, Nat.cast_nonneg (α := ℝ) j]
  let W (n : ℕ) := ∑ k ∈ range n, |v k|
  have Wnonneg (n : ℕ) : 0 ≤ W n := sum_nonneg (fun _ _ => abs_nonneg _)
  have Wbound (n : ℕ) (hn : s1 + 1 ≤ n) : W n ≤ W (s1 + 1) + |v n| / 2 := by
    induction n, hn using Nat.le_induction with
    | base => linarith [abs_nonneg (v (s1 + 1))]
    | succ n hn ih =>
      change (∑ k ∈ range (n + 1), |v k|) ≤ W (s1 + 1) + |v (n + 1)| / 2
      rw [sum_range_succ]
      change W n + |v n| ≤ _
      have h₂ : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
      have h₃ := mul_nonneg (sub_nonneg.mpr h₂) (abs_nonneg (v n))
      nlinarith only [ih, vgrow n (by omega), h₃, abs_nonneg (v n)]
  obtain ⟨j, hj⟩ := exists_nat_gt (2 * W (s1 + 1) + 3 * |(b : ℝ)| * |x| + 1)
  let N := s1 + j
  have hj₁ : 1 < (j : ℝ) := by
    linarith [Wnonneg (s1 + 1), mul_nonneg (by positivity : 0 ≤ 3 * |(b : ℝ)|) (abs_nonneg x)]
  have hN : s1 + 1 ≤ N := by
    have H : 1 < j := by exact_mod_cast hj₁
    dsimp [N]
    omega
  have hN₀ : 0 < N := by omega
  have habs : 0 < |v N| := by linarith [vlarge j]
  have hW : W N ≤ |v N| := by
    have H := Wbound N hN
    have h : (j + 1 : ℝ) ≤ |v N| := vlarge j
    nlinarith only [H, h, hj, mul_nonneg (by positivity : 0 ≤ 3 * |(b : ℝ)|) (abs_nonneg x)]
  have hsmall : 2 * (N : ℝ) * |v N| * limit N ≤ |x| := by
    have H := hw N
    have hx' : (v (N + 1) * limit N) * (v N * limit (N + 1)) ≤ 0 := by
      calc
        _ = (limit N * limit (N + 1)) * (v N * v (N + 1)) := by ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (limit_pos N).le (limit_pos _).le) (vsign N (by omega))
    rw [abs_sub_opposite _ _ hx', abs_mul, abs_of_pos (limit_pos N)] at H
    exact (mul_le_mul_of_nonneg_right (vgrow N (by omega)) (limit_pos N).le).trans
      (by linarith [abs_nonneg (v N * limit (N + 1))])
  let C : ℤ := ∑ k ∈ range N, weight k * vz k
  let D : ℤ := ∑ k ∈ range N, weight k * d N k
  let T : ℝ := 2 * ∑' k : ℕ, limit (k + N)
  have hC : |(C : ℝ)| ≤ 2 * |v N| := by
    have he : (C : ℝ) = ∑ k ∈ range N, (weight k : ℝ) * v k := by
      simp only [C, Int.cast_sum, Int.cast_mul, v]
    rw [he]
    calc
      _ ≤ ∑ k ∈ range N, |(weight k : ℝ) * v k| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ range N, 2 * |v k| := by
        apply sum_le_sum
        intro k hk
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (weight_le k) (abs_nonneg _)
      _ = 2 * W N := by rw [mul_sum]
      _ ≤ _ := by linarith
  have htotal : (∑ k ∈ range N, (weight k : ℝ) * limit k) + T = 1 := by
    rw [weighted_prefix _ _ hN₀]
    have h := limit_sum.1.sum_add_tsum_nat_add N
    unfold T
    linarith [limit_sum.2]
  have hdet (k : ℕ) : v N * limit k = (d N k : ℝ) * x + v k * limit N := by
    simp only [v, vz, d, A, B, Int.cast_sub, Int.cast_mul]
    rw [limit_coeff k, limit_coeff N, hxdef]
    ring
  have hrel : v N = (D : ℝ) * x + (v N * T + (C : ℝ) * limit N) := by
    calc
      v N = v N * ((∑ k ∈ range N, (weight k : ℝ) * limit k) + T) := by
        rw [htotal, mul_one]
      _ = (D : ℝ) * x + (v N * T + (C : ℝ) * limit N) := by
        simp only [mul_add, C, D, Int.cast_sum, Int.cast_mul, mul_sum, sum_mul]
        simp_rw [mul_left_comm (v N), hdet, mul_add, sum_add_distrib, mul_assoc]
        ring
  let R : ℝ := v N * T + (C : ℝ) * limit N
  have hlo : 2 * limit N < T := (tail_bounds N).1
  have hhi : T ≤ 4 * limit N := (tail_bounds N).2
  have hT : 0 ≤ T := by linarith [limit_pos N]
  have hRne : R ≠ 0 := by
    have HH : |(C : ℝ) * limit N| < |v N * T| := by
      rw [abs_mul, abs_mul, abs_of_pos (limit_pos N), abs_of_nonneg hT]
      calc
        _ ≤ (2 * |v N|) * limit N := mul_le_mul_of_nonneg_right hC (limit_pos N).le
        _ = |v N| * (2 * limit N) := by ring
        _ < _ := mul_lt_mul_of_pos_left hlo habs
    intro he
    change v N * T + (C : ℝ) * limit N = 0 at he
    have hh : (C : ℝ) * limit N = -(v N * T) := by linarith only [he]
    rw [hh, abs_neg] at HH
    exact (lt_irrefl _) HH
  have hRle : |R| ≤ 6 * (|v N| * limit N) := by
    calc
      _ ≤ |v N * T| + |(C : ℝ) * limit N| := abs_add_le _ _
      _ = |v N| * T + |(C : ℝ)| * limit N := by
        rw [abs_mul (v N) T, abs_mul (C : ℝ) (limit N), abs_of_nonneg hT,
          abs_of_pos (limit_pos N)]
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hhi (abs_nonneg (v N)),
        mul_le_mul_of_nonneg_right hC (limit_pos N).le]
  have hb₀ : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hab : (b : ℝ) * x = a := by
    rw [hrat, mul_comm]
    exact div_mul_cancel₀ _ hb₀
  let z : ℤ := b * vz N - D * a
  have hz : (z : ℝ) = (b : ℝ) * R := by
    change v N = (D : ℝ) * x + R at hrel
    simp only [z, Int.cast_sub, Int.cast_mul]
    change (b : ℝ) * v N - (D : ℝ) * a = (b : ℝ) * R
    linear_combination (b : ℝ) * hrel + (D : ℝ) * hab
  have hz₀ : z ≠ 0 := by
    intro h
    have H := mul_ne_zero hb₀ hRne
    exact H (by simpa [h] using hz.symm)
  have hz₁ : (1 : ℝ) ≤ |(z : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hz₀
  have hNj : (j : ℝ) ≤ N := by exact_mod_cast (show j ≤ N by dsimp [N]; omega)
  have hNt : 3 * |(b : ℝ)| * |x| < N := by linarith [Wnonneg (s1 + 1)]
  have hcontr : |(z : ℝ)| < 1 := by
    rw [hz, abs_mul]
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN₀
    apply (lt_of_mul_lt_mul_left ?_ hNpos.le)
    have h₁ := mul_le_mul_of_nonneg_left hRle
      (show 0 ≤ (N : ℝ) * |(b : ℝ)| by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hsmall
      (show 0 ≤ 3 * |(b : ℝ)| by positivity)
    nlinarith only [h₁, h₂, hNt]
  exact (not_lt_of_ge hz₁) hcontr

end OMA_Helpers

theorem OMA_Helpers.no_rational_relation (a b : ℤ) (q : ℚ) (hab : a ≠ 0 ∨ b ≠ 0) :
    (a:ℂ) * (∑' k : ℕ, (1:ℂ)^(2*k+0) / ((2:ℂ)^(2*k+0) * k.factorial * (k+0).factorial)) +
      (b:ℂ) * (∑' k : ℕ, (1:ℂ)^(2*k+1) / ((2:ℂ)^(2*k+1) * k.factorial * (k+1).factorial)) ≠
      (q:ℂ) * Complex.exp 1 := by
  have arg (s : ℕ) : (∑' k : ℕ, (1:ℂ)^(2*k+s) / ((2:ℂ)^(2*k+s) * k.factorial * (k+s).factorial)) =
      ((Real.exp 1 * OMA_Helpers.limit s : ℝ) : ℂ) := by
    have h1 : Real.exp 1 * OMA_Helpers.limit s = ∑' k : ℕ,
        1 / ((2:ℝ)^(2*k+s) * (k.factorial:ℝ) * ((k+s).factorial:ℝ)) := by
      rw [← OMA_Helpers.f_eq_limit s, ← mul_assoc, ← Real.exp_add]
      norm_num
    rw [h1]
    simp [Complex.ofReal_tsum]
  intro hrel
  rw [arg 0, arg 1] at hrel
  have hreal : (a:ℝ) * (Real.exp 1 * OMA_Helpers.limit 0) + (b:ℝ) * (Real.exp 1 * OMA_Helpers.limit 1) =
      (q:ℝ) * Real.exp 1 := by
    apply Complex.ofReal_injective
    push_cast at hrel ⊢
    linear_combination hrel
  have hx : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have hlim : (a:ℝ) * OMA_Helpers.limit 0 + (b:ℝ) * OMA_Helpers.limit 1 = (q:ℝ) := by
    apply mul_left_cancel₀ hx
    linear_combination hreal
  exact (OMA_Helpers.lin_irrational a b hab).ne_rat q hlim

theorem OMA.solution : OMA.R_mo_119134_R1_H2_R1.H1 := by
  intro a b q hab hrel
  exact absurd hrel (OMA_Helpers.no_rational_relation a b q hab)
