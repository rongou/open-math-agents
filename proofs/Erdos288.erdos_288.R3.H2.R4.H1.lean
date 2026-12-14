import OMAReductions.R_Erdos288_erdos_288_R3_H2_R4
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/11c0371472634b423843126e682338bed473c4bc/proofs/oeis-a090905.lean (via LTS Wiki)
namespace Erdos288PrimeInterval

open Finset Real ArithmeticFunction
open scoped Chebyshev

/-! ### Part 1: Effective Nagura's theorem -/

private noncomputable def T (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, Real.log (n : ℝ)

private lemma floor_div_nat_eq {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 0 < m) :
    ⌊x / (m : ℝ)⌋₊ = ⌊x⌋₊ / m := by
  apply le_antisymm
  · rw [Nat.le_div_iff_mul_le hm]
    apply Nat.le_floor
    have h1 : (⌊x / (m : ℝ)⌋₊ : ℝ) ≤ x / (m : ℝ) := Nat.floor_le (by positivity)
    have h2 : (⌊x / (m : ℝ)⌋₊ : ℝ) * (m : ℝ) ≤ x :=
      (le_div_iff₀ (by exact_mod_cast hm)).mp h1
    exact_mod_cast h2
  · rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by exact_mod_cast hm)]
    have h1 : (⌊x⌋₊ / m * m : ℕ) ≤ ⌊x⌋₊ := Nat.div_mul_le_self ⌊x⌋₊ m
    have h2 : ((⌊x⌋₊ / m : ℕ) : ℝ) * (m : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
    exact h2.trans (Nat.floor_le hx)

private lemma T_eq_sum_psi {x : ℝ} (hx : 0 ≤ x) :
    T x = ∑ m ∈ Icc 1 ⌊x⌋₊, ψ (x / (m : ℝ)) := by
  unfold T
  have hlog : ∀ n ∈ Icc 1 ⌊x⌋₊, Real.log (n : ℝ) = ∑ d ∈ n.divisors, Λ d := fun n _ =>
    (ArithmeticFunction.vonMangoldt_sum (n := n)).symm
  rw [Finset.sum_congr rfl hlog]
  have h1 : ∑ n ∈ Icc 1 ⌊x⌋₊, ∑ d ∈ n.divisors, Λ d =
      ∑ m ∈ Icc 1 ⌊x⌋₊, ∑ d ∈ Icc 1 (⌊x⌋₊ / m), Λ d := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.1 / p.2, p.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨n, d⟩ hp
      simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨hn1, hnx⟩, ⟨hdn, _⟩⟩ := hp
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
      have hqpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hdpos
      refine ⟨⟨hqpos, (Nat.div_le_self n d).trans hnx⟩, ⟨hdpos, ?_⟩⟩
      rw [Nat.le_div_iff_mul_le hqpos]
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
      omega
    · rintro ⟨n1, d1⟩ hp1 ⟨n2, d2⟩ hp2 heq
      simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hp1 hp2
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq ⊢
      rcases heq with ⟨hq, rfl⟩
      have h1 : n1 = d1 * (n1 / d1) := (Nat.mul_div_cancel' hp1.2.1).symm
      have h2 : n2 = d1 * (n2 / d1) := (Nat.mul_div_cancel' hp2.2.1).symm
      exact ⟨by rw [h1, h2, hq], rfl⟩
    · rintro ⟨m, d⟩ hp
      simp only [mem_sigma, mem_Icc] at hp
      obtain ⟨⟨hm1, hmx⟩, ⟨hd1, hdm⟩⟩ := hp
      refine ⟨⟨m * d, d⟩, ?_, ?_⟩
      · simp only [mem_sigma, mem_Icc, Nat.mem_divisors]
        have hmd_le : m * d ≤ ⌊x⌋₊ := by
          have := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mp hdm
          linarith
        exact ⟨⟨by nlinarith, hmd_le⟩, ⟨dvd_mul_left d m, by positivity⟩⟩
      · simp [Nat.mul_div_cancel _ (by omega : 0 < d)]
    · intro _ _; rfl
  rw [h1]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmpos : 0 < m := (mem_Icc.mp hm).1
  rw [Chebyshev.psi, ← Icc_add_one_left_eq_Ioc, zero_add, floor_div_nat_eq hx hmpos]

private lemma T_eq_sum_psi_of_le {x : ℝ} (hx : 0 ≤ x) {N : ℕ} (hN : ⌊x⌋₊ ≤ N) :
    T x = ∑ m ∈ Icc 1 N, ψ (x / (m : ℝ)) := by
  rw [T_eq_sum_psi hx]
  refine Finset.sum_subset (Icc_subset_Icc_right hN) fun m hm hnot => ?_
  simp only [mem_Icc] at hm hnot
  have hgt : ⌊x⌋₊ < m := by omega
  apply Chebyshev.psi_eq_zero_of_lt_two
  have hxm : x < (m : ℝ) := Nat.lt_of_floor_lt hgt
  have hdiv : x / (m : ℝ) < 1 := (div_lt_one (by exact_mod_cast (by omega : 0 < m))).mpr hxm
  linarith

private lemma sum_log_bounds (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n + 1 ≤ ∑ k ∈ Icc 1 n, Real.log (k : ℝ) ∧
    ∑ k ∈ Icc 1 n, Real.log (k : ℝ) ≤ (n : ℝ) * Real.log n - n + 1 + Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    constructor
    · have hstep : Real.log (((k : ℝ) + 1) / k) ≤ ((k : ℝ) + 1) / k - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hk1pos.ne' hkpos.ne'] at hstep
      have hmul : (k : ℝ) * (Real.log ((k : ℝ) + 1) - Real.log k) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hstep hkpos.le
        have hsimp : (k : ℝ) * (((k : ℝ) + 1) / k - 1) = 1 := by field_simp; ring
        linarith
      push_cast
      linarith [ih.1]
    · have hstep : Real.log ((k : ℝ) / ((k : ℝ) + 1)) ≤ (k : ℝ) / ((k : ℝ) + 1) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hkpos.ne' hk1pos.ne'] at hstep
      have hmul : ((k : ℝ) + 1) * (Real.log k - Real.log ((k : ℝ) + 1)) ≤ -1 := by
        have := mul_le_mul_of_nonneg_left hstep hk1pos.le
        have hsimp : ((k : ℝ) + 1) * ((k : ℝ) / ((k : ℝ) + 1) - 1) = -1 := by field_simp; ring
        linarith
      push_cast
      linarith [ih.2]

private lemma T_bounds {x : ℝ} (hx : 1 ≤ x) :
    x * Real.log x - x + 1 - Real.log x ≤ T x ∧
    T x ≤ x * Real.log x - x + 1 + Real.log x := by
  set n := ⌊x⌋₊
  have hn1 : 1 ≤ n := Nat.le_floor (by norm_cast)
  have hnx : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxn : x - 1 < (n : ℝ) := Nat.sub_one_lt_floor x
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hxpos : (0 : ℝ) < x := by linarith
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have hlogle : Real.log n ≤ Real.log x := Real.log_le_log hnpos hnx
  have ⟨hlo, hhi⟩ := sum_log_bounds n hn1
  unfold T
  constructor
  · have h1 : Real.log (x / n) ≤ x / n - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hxpos.ne' hnpos.ne'] at h1
    have h2 : (n : ℝ) * (Real.log x - Real.log n) ≤ x - n := by
      have := mul_le_mul_of_nonneg_left h1 hnpos.le
      have hsimp : (n : ℝ) * (x / n - 1) = x - n := by field_simp
      linarith
    have h3 : (x - n) * Real.log x ≤ Real.log x := by nlinarith
    nlinarith
  · have h1 : Real.log ((n : ℝ) / x) ≤ (n : ℝ) / x - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hnpos.ne' hxpos.ne'] at h1
    have h2 : x * (Real.log n - Real.log x) ≤ (n : ℝ) - x := by
      have := mul_le_mul_of_nonneg_left h1 hxpos.le
      have hsimp : x * ((n : ℝ) / x - 1) = (n : ℝ) - x := by field_simp
      linarith
    nlinarith

private noncomputable def U (x : ℝ) : ℝ :=
  T x - T (x / 2) - T (x / 3) - T (x / 5) + T (x / 30)

private noncomputable def A_const : ℝ :=
  Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30

private lemma log_thirty : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
  have h30 : (30 : ℝ) = 2 * 3 * 5 := by norm_num
  rw [h30, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

private lemma A_const_bounds : (921 : ℝ) / 1000 < A_const ∧ A_const < (922 : ℝ) / 1000 := by
  unfold A_const
  rw [log_thirty]
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  have h3lo := Real.log_three_gt_d9
  have h3hi := Real.log_three_lt_d9
  have h5lo := Real.log_five_gt_d9
  have h5hi := Real.log_five_lt_d9
  constructor <;> linarith

private lemma U_bounds {x : ℝ} (hx : 30 ≤ x) :
    A_const * x - 5 * Real.log x ≤ U x ∧ U x ≤ A_const * x + 5 * Real.log x := by
  have hxpos : (0 : ℝ) < x := by linarith
  have h1 := T_bounds (x := x) (by linarith)
  have h2 := T_bounds (x := x / 2) (by linarith)
  have h3 := T_bounds (x := x / 3) (by linarith)
  have h5 := T_bounds (x := x / 5) (by linarith)
  have h30 := T_bounds (x := x / 30) (by linarith)
  rw [Real.log_div hxpos.ne' (by norm_num)] at h2 h3 h5 h30
  have h2lo := Real.log_two_gt_d9
  have h3lo := Real.log_three_gt_d9
  have h5lo := Real.log_five_gt_d9
  have hl30 := log_thirty
  unfold U A_const
  constructor <;> linarith

private noncomputable def uBlock (x : ℝ) (k : ℕ) : ℝ :=
  let b := 30 * k
  (ψ (x / (b + 1 : ℕ)) - ψ (x / (b + 6 : ℕ))) +
  (ψ (x / (b + 7 : ℕ)) - ψ (x / (b + 10 : ℕ))) +
  (ψ (x / (b + 11 : ℕ)) - ψ (x / (b + 12 : ℕ))) +
  (ψ (x / (b + 13 : ℕ)) - ψ (x / (b + 15 : ℕ))) +
  (ψ (x / (b + 17 : ℕ)) - ψ (x / (b + 18 : ℕ))) +
  (ψ (x / (b + 19 : ℕ)) - ψ (x / (b + 20 : ℕ))) +
  (ψ (x / (b + 23 : ℕ)) - ψ (x / (b + 24 : ℕ))) +
  (ψ (x / (b + 29 : ℕ)) - ψ (x / (b + 30 : ℕ)))

private lemma psi_div_anti {x : ℝ} (hx : 0 ≤ x) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    ψ (x / (b : ℝ)) ≤ ψ (x / (a : ℝ)) := by
  apply Chebyshev.psi_mono
  exact div_le_div_of_nonneg_left hx (by exact_mod_cast ha) (by exact_mod_cast hab)

private lemma uBlock_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : 0 ≤ uBlock x k := by
  unfold uBlock
  have h1 := psi_div_anti hx (a := 30 * k + 1) (b := 30 * k + 6) (by omega) (by omega)
  have h2 := psi_div_anti hx (a := 30 * k + 7) (b := 30 * k + 10) (by omega) (by omega)
  have h3 := psi_div_anti hx (a := 30 * k + 11) (b := 30 * k + 12) (by omega) (by omega)
  have h4 := psi_div_anti hx (a := 30 * k + 13) (b := 30 * k + 15) (by omega) (by omega)
  have h5 := psi_div_anti hx (a := 30 * k + 17) (b := 30 * k + 18) (by omega) (by omega)
  have h6 := psi_div_anti hx (a := 30 * k + 19) (b := 30 * k + 20) (by omega) (by omega)
  have h7 := psi_div_anti hx (a := 30 * k + 23) (b := 30 * k + 24) (by omega) (by omega)
  have h8 := psi_div_anti hx (a := 30 * k + 29) (b := 30 * k + 30) (by omega) (by omega)
  linarith

private lemma uBlock_zero_ge {x : ℝ} (hx : 0 ≤ x) :
    ψ x - ψ (x / 6) + ψ (x / 7) - ψ (x / 10) ≤ uBlock x 0 := by
  unfold uBlock
  have h3 := psi_div_anti hx (a := 11) (b := 12) (by omega) (by omega)
  have h4 := psi_div_anti hx (a := 13) (b := 15) (by omega) (by omega)
  have h5 := psi_div_anti hx (a := 17) (b := 18) (by omega) (by omega)
  have h6 := psi_div_anti hx (a := 19) (b := 20) (by omega) (by omega)
  have h7 := psi_div_anti hx (a := 23) (b := 24) (by omega) (by omega)
  have h8 := psi_div_anti hx (a := 29) (b := 30) (by omega) (by omega)
  simp only [mul_zero, zero_add, Nat.cast_one, div_one, Nat.cast_ofNat] at h3 h4 h5 h6 h7 h8 ⊢
  linarith

private lemma uBlock_le_diff {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    uBlock x k ≤ ψ (x / (30 * k + 1 : ℕ)) - ψ (x / (30 * k + 30 : ℕ)) := by
  unfold uBlock
  have h1 := psi_div_anti hx (a := 30 * k + 6) (b := 30 * k + 7) (by omega) (by omega)
  have h2 := psi_div_anti hx (a := 30 * k + 10) (b := 30 * k + 11) (by omega) (by omega)
  have h3 := psi_div_anti hx (a := 30 * k + 12) (b := 30 * k + 13) (by omega) (by omega)
  have h4 := psi_div_anti hx (a := 30 * k + 15) (b := 30 * k + 17) (by omega) (by omega)
  have h5 := psi_div_anti hx (a := 30 * k + 18) (b := 30 * k + 19) (by omega) (by omega)
  have h6 := psi_div_anti hx (a := 30 * k + 20) (b := 30 * k + 23) (by omega) (by omega)
  have h7 := psi_div_anti hx (a := 30 * k + 24) (b := 30 * k + 29) (by omega) (by omega)
  linarith

private lemma sum_Icc_mul_succ (c M : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ Icc 1 (c * (M + 1)), f m =
    (∑ m ∈ Icc 1 (c * M), f m) + ∑ j ∈ range c, f (c * M + j + 1) := by
  have hcm : c * (M + 1) = c * M + c := by ring
  have hsplit : Icc 1 (c * (M + 1)) = Icc 1 (c * M) ∪ Icc (c * M + 1) (c * (M + 1)) := by
    ext m; simp only [mem_Icc, mem_union]; omega
  rw [hsplit, Finset.sum_union (by
    rw [Finset.disjoint_left]; intro m hm1 hm2
    simp only [mem_Icc] at hm1 hm2; omega)]
  congr 1
  refine Finset.sum_bij (fun m _ => m - (c * M + 1)) ?_ ?_ ?_ ?_
  · intro m hm; simp only [mem_Icc, mem_range] at hm ⊢; omega
  · intro m1 hm1 m2 hm2 heq; simp only [mem_Icc] at hm1 hm2; omega
  · intro j hj; simp only [mem_range] at hj
    refine ⟨c * M + j + 1, ?_, by omega⟩
    simp only [mem_Icc]; omega
  · intro m hm; simp only [mem_Icc] at hm
    congr 1; omega

private lemma sum_uBlock_eq (x : ℝ) (M : ℕ) :
    (∑ m ∈ Icc 1 (30 * M), ψ (x / (m : ℝ))) -
    (∑ m ∈ Icc 1 (15 * M), ψ (x / 2 / (m : ℝ))) -
    (∑ m ∈ Icc 1 (10 * M), ψ (x / 3 / (m : ℝ))) -
    (∑ m ∈ Icc 1 (6 * M), ψ (x / 5 / (m : ℝ))) +
    (∑ m ∈ Icc 1 M, ψ (x / 30 / (m : ℝ))) =
    ∑ k ∈ range M, uBlock x k := by
  let f : ℕ → ℝ := fun n => ψ (x / (n : ℝ))
  have hdiv : ∀ (a b : ℕ), ψ (x / (a : ℝ) / (b : ℝ)) = f (a * b) := by
    intro a b; simp only [f, div_div, Nat.cast_mul]
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ← ih]
    rw [sum_Icc_mul_succ 30 M, sum_Icc_mul_succ 15 M, sum_Icc_mul_succ 10 M, sum_Icc_mul_succ 6 M]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 1)]
    have hf30 : ∑ j ∈ range 30, ψ (x / ((30 * M + j + 1 : ℕ) : ℝ)) =
        ∑ j ∈ range 30, f (30 * M + j + 1) := rfl
    have hf2 : ∀ j : ℕ, ψ (x / 2 / ((15 * M + j + 1 : ℕ) : ℝ)) = f (30 * M + (2 * j + 2)) := by
      intro j; rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, hdiv]; congr 1; ring
    have hf3 : ∀ j : ℕ, ψ (x / 3 / ((10 * M + j + 1 : ℕ) : ℝ)) = f (30 * M + (3 * j + 3)) := by
      intro j; rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, hdiv]; congr 1; ring
    have hf5 : ∀ j : ℕ, ψ (x / 5 / ((6 * M + j + 1 : ℕ) : ℝ)) = f (30 * M + (5 * j + 5)) := by
      intro j; rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, hdiv]; congr 1; ring
    have hf30' : ψ (x / 30 / ((M + 1 : ℕ) : ℝ)) = f (30 * M + 30) := by
      rw [show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, hdiv]; congr 1
    rw [hf30, hf30']
    simp only [hf2, hf3, hf5]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp only [uBlock, show ∀ n : ℕ, ψ (x / (n : ℝ)) = f n from fun _ => rfl]
    simp only [Nat.add_assoc]
    ring

private lemma U_eq_sum_uBlock {x : ℝ} (hx : 0 ≤ x) :
    U x = ∑ k ∈ range (⌊x⌋₊ + 1), uBlock x k := by
  set M := ⌊x⌋₊ + 1
  have hM30 : ⌊x⌋₊ ≤ 30 * M := by omega
  have hM15 : ⌊x / 2⌋₊ ≤ 15 * M := by
    have : ⌊x / 2⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith)
    omega
  have hM10 : ⌊x / 3⌋₊ ≤ 10 * M := by
    have : ⌊x / 3⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith)
    omega
  have hM6 : ⌊x / 5⌋₊ ≤ 6 * M := by
    have : ⌊x / 5⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith)
    omega
  have hM1 : ⌊x / 30⌋₊ ≤ M := by
    have : ⌊x / 30⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith)
    omega
  unfold U
  rw [T_eq_sum_psi_of_le hx hM30,
      T_eq_sum_psi_of_le (by linarith) hM15,
      T_eq_sum_psi_of_le (by linarith) hM10,
      T_eq_sum_psi_of_le (by linarith) hM6,
      T_eq_sum_psi_of_le (by linarith) hM1]
  exact sum_uBlock_eq x M

private lemma U_le_psi_aux {x : ℝ} (hx : 0 ≤ x) (M : ℕ) :
    ∑ k ∈ range (M + 1), uBlock x k ≤ ψ x - ψ (x / (30 * M + 30 : ℕ)) := by
  induction M with
  | zero =>
    simp only [Finset.sum_range_one, mul_zero, zero_add]
    have := uBlock_le_diff hx 0
    simpa using this
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have h1 := uBlock_le_diff hx (M + 1)
    have h2 := psi_div_anti hx (a := 30 * M + 30) (b := 30 * (M + 1) + 1) (by omega) (by omega)
    linarith

private lemma U_le_psi' {x : ℝ} (hx : 0 ≤ x) : U x ≤ ψ x := by
  rw [U_eq_sum_uBlock hx]
  have h1 := U_le_psi_aux hx ⌊x⌋₊
  have h2 := Chebyshev.psi_nonneg (x / (30 * ⌊x⌋₊ + 30 : ℕ))
  linarith

private lemma psi_sub_le_U {x : ℝ} (hx : 0 ≤ x) :
    ψ x - ψ (x / 6) + ψ (x / 7) - ψ (x / 10) ≤ U x := by
  rw [U_eq_sum_uBlock hx]
  have h0 : uBlock x 0 ≤ ∑ k ∈ range (⌊x⌋₊ + 1), uBlock x k := by
    refine Finset.single_le_sum (fun k _ => uBlock_nonneg hx k) (by simp)
  linarith [uBlock_zero_ge hx]

private lemma psi_le_linear_sqrt :
    ∀ x : ℝ, 0 ≤ x → ψ x ≤ (108 : ℝ) / 100 * x + 20 * Real.sqrt x := by
  intro x hx
  induction hN : ⌊x⌋₊ using Nat.strong_induction_on generalizing x with
  | h N ih =>
    by_cases hx210 : x < 210
    · by_cases hx1 : x < 1
      · rw [Chebyshev.psi_eq_zero_of_lt_two (by linarith)]
        positivity
      · push Not at hx1
        have hpsi := Chebyshev.psi_le hx1
        have hlog4 : Real.log 4 < 139 / 100 := by
          have : (4 : ℝ) = 2 ^ 2 := by norm_num
          rw [this, Real.log_pow]
          push_cast
          linarith [Real.log_two_lt_d9]
        have hlogx : Real.log x ≤ 56 / 10 := by
          have h1 : Real.log x ≤ Real.log 256 := Real.log_le_log (by linarith) (by linarith)
          have h2 : (256 : ℝ) = 2 ^ 8 := by norm_num
          rw [h2, Real.log_pow] at h1
          push_cast at h1
          linarith [Real.log_two_lt_d9]
        have hsq210 : Real.sqrt x ≤ 15 := by
          rw [Real.sqrt_le_iff]
          constructor <;> linarith
        have hxsq : x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx).symm
        nlinarith [Real.sqrt_nonneg x]
    · push Not at hx210
      have h6lt : ⌊x / 6⌋₊ < N := by
        rw [← hN]
        have : x / 6 + 1 ≤ x := by linarith
        have hfl := Nat.floor_le_floor this
        rw [Nat.floor_add_one (by positivity)] at hfl
        omega
      have h10lt : ⌊x / 10⌋₊ < N := by
        rw [← hN]
        have : x / 10 + 1 ≤ x := by linarith
        have hfl := Nat.floor_le_floor this
        rw [Nat.floor_add_one (by positivity)] at hfl
        omega
      have ih6 := ih ⌊x / 6⌋₊ h6lt (x / 6) (by positivity) rfl
      have ih10 := ih ⌊x / 10⌋₊ h10lt (x / 10) (by positivity) rfl
      have hU := U_bounds (x := x) (by linarith)
      have hU7 := U_bounds (x := x / 7) (by linarith)
      have hpsi7 := U_le_psi' (x := x / 7) (by positivity)
      have hmain := psi_sub_le_U hx
      have hA := A_const_bounds
      have hAx : A_const * x ≤ (922 : ℝ) / 1000 * x := by nlinarith
      have hAx7 : (921 : ℝ) / 1000 * (x / 7) ≤ A_const * (x / 7) := by nlinarith
      have hlog7 : Real.log (x / 7) ≤ Real.log x :=
        Real.log_le_log (by positivity) (by linarith)
      have hsq6 : Real.sqrt (x / 6) ≤ (41 : ℝ) / 100 * Real.sqrt x := by
        rw [Real.sqrt_div hx, div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
        have : (1 : ℝ) ≤ (41 / 100 : ℝ) * Real.sqrt 6 := by
          have h1 : (100 / 41 : ℝ) ≤ Real.sqrt 6 := by
            rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
          linarith
        nlinarith [Real.sqrt_nonneg x]
      have hsq10 : Real.sqrt (x / 10) ≤ (32 : ℝ) / 100 * Real.sqrt x := by
        rw [Real.sqrt_div hx, div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
        have : (1 : ℝ) ≤ (32 / 100 : ℝ) * Real.sqrt 10 := by
          have h1 : (100 / 32 : ℝ) ≤ Real.sqrt 10 := by
            rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
          linarith
        nlinarith [Real.sqrt_nonneg x]
      have hlog_sq : 10 * Real.log x ≤ (54 : ℝ) / 10 * Real.sqrt x := by
        have h1 : Real.log (x / 210) = 2 * Real.log (Real.sqrt (x / 210)) := by
          nth_rw 1 [← Real.sq_sqrt (by positivity : 0 ≤ x / 210)]
          rw [Real.log_pow]
          push_cast
          rfl
        have h2 : Real.log (Real.sqrt (x / 210)) ≤ Real.sqrt (x / 210) - 1 :=
          Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity))
        have h3 : Real.log x = Real.log (x / 210) + Real.log 210 := by
          rw [Real.log_div (by linarith) (by norm_num)]; ring
        have h210 : Real.log 210 ≤ 56 / 10 := by
          have ha : Real.log 210 ≤ Real.log 256 := Real.log_le_log (by norm_num) (by norm_num)
          have hb : (256 : ℝ) = 2 ^ 8 := by norm_num
          rw [hb, Real.log_pow] at ha
          push_cast at ha
          linarith [Real.log_two_lt_d9]
        have hsq210 : (144 / 10 : ℝ) ≤ Real.sqrt 210 := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        have hsqx : (144 / 10 : ℝ) ≤ Real.sqrt x := by
          rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
        have hsqdiv : Real.sqrt (x / 210) = Real.sqrt x / Real.sqrt 210 := Real.sqrt_div hx 210
        have hsqdiv_le : Real.sqrt (x / 210) ≤ Real.sqrt x / (144 / 10) := by
          rw [hsqdiv]
          exact div_le_div_of_nonneg_left (Real.sqrt_nonneg x) (by norm_num) hsq210
        linarith
      linarith

private lemma theta_lt_theta_six_fifths {x : ℝ} (hx : 1200000 ≤ x) :
    θ x < θ (6 * x / 5) := by
  let y : ℝ := 6 * x / 5
  have hy_def : y = 6 * x / 5 := rfl
  have hy : 1440000 ≤ y := by linarith
  have hxpos : (0 : ℝ) < x := by linarith
  have hypos : (0 : ℝ) < y := by linarith
  have h1 : θ x ≤ (108 : ℝ) / 100 * x + 20 * Real.sqrt x :=
    (Chebyshev.theta_le_psi x).trans (psi_le_linear_sqrt x hxpos.le)
  have h2 : A_const * y - 5 * Real.log y ≤ ψ y :=
    (U_bounds (x := y) (by linarith)).1.trans (U_le_psi' hypos.le)
  have h3 : ψ y - θ y ≤ ψ (y ^ (2 : ℝ)⁻¹) + ψ (y ^ (3 : ℝ)⁻¹) + ψ (y ^ (5 : ℝ)⁻¹) :=
    Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi y
  have hy1 : 1 ≤ y := by linarith
  have hpow3 : y ^ (3 : ℝ)⁻¹ ≤ y ^ (2 : ℝ)⁻¹ :=
    Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)
  have hpow5 : y ^ (5 : ℝ)⁻¹ ≤ y ^ (2 : ℝ)⁻¹ :=
    Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)
  have hpsi3 : ψ (y ^ (3 : ℝ)⁻¹) ≤ ψ (y ^ (2 : ℝ)⁻¹) := Chebyshev.psi_mono hpow3
  have hpsi5 : ψ (y ^ (5 : ℝ)⁻¹) ≤ ψ (y ^ (2 : ℝ)⁻¹) := Chebyshev.psi_mono hpow5
  have hysq : y ^ (2 : ℝ)⁻¹ = Real.sqrt y := by
    rw [← one_div, Real.sqrt_eq_rpow]
  have hpsi_sq : ψ (Real.sqrt y) ≤ (108 : ℝ) / 100 * Real.sqrt y + 20 * Real.sqrt (Real.sqrt y) :=
    psi_le_linear_sqrt (Real.sqrt y) (Real.sqrt_nonneg y)
  have hsqy_le : Real.sqrt y ≤ (11 : ℝ) / 10 * Real.sqrt x := by
    have : Real.sqrt y = Real.sqrt (6 / 5) * Real.sqrt x := by
      rw [← Real.sqrt_mul (by norm_num)]; congr 1; linarith
    rw [this]
    have h65 : Real.sqrt (6 / 5 : ℝ) ≤ 11 / 10 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num
    nlinarith [Real.sqrt_nonneg x]
  have h4 : (Real.sqrt (Real.sqrt y)) ^ 4 = y := by
    calc (Real.sqrt (Real.sqrt y)) ^ 4 = ((Real.sqrt (Real.sqrt y)) ^ 2) ^ 2 := by ring
      _ = (Real.sqrt y) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg y)]
      _ = y := Real.sq_sqrt hypos.le
  have hsq4_le : Real.sqrt (Real.sqrt y) ≤ (4 : ℝ) / 100 * Real.sqrt x := by
    have h4rhs : ((4 : ℝ) / 100 * Real.sqrt x) ^ 4 = (4 / 100 : ℝ) ^ 4 * x ^ 2 := by
      calc ((4 : ℝ) / 100 * Real.sqrt x) ^ 4 = (4 / 100 : ℝ) ^ 4 * ((Real.sqrt x) ^ 2) ^ 2 := by ring
        _ = (4 / 100 : ℝ) ^ 4 * x ^ 2 := by rw [Real.sq_sqrt hxpos.le]
    have hcmp : (Real.sqrt (Real.sqrt y)) ^ 4 ≤ ((4 : ℝ) / 100 * Real.sqrt x) ^ 4 := by
      rw [h4, h4rhs, hy_def]
      nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hcmp
  have hlogy : Real.log y ≤ 4 * Real.sqrt (Real.sqrt y) := by
    have h1 : Real.log y = 4 * Real.log (Real.sqrt (Real.sqrt y)) := by
      nth_rw 1 [← h4]
      rw [Real.log_pow]
      push_cast
      rfl
    have h2 : Real.log (Real.sqrt (Real.sqrt y)) ≤ Real.sqrt (Real.sqrt y) - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hypos))
    linarith
  have hA := A_const_bounds
  have hAy : (921 : ℝ) / 1000 * y ≤ A_const * y := by nlinarith
  have hsqx_le : 27 * Real.sqrt x < (252 : ℝ) / 10000 * x := by
    have hsq : (27 * Real.sqrt x) ^ 2 < ((252 : ℝ) / 10000 * x) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hxpos.le]
      nlinarith
    nlinarith [Real.sqrt_nonneg x]
  rw [hysq] at h3 hpsi3 hpsi5
  linarith

private lemma exists_prime_of_theta_lt {x y : ℝ} (hxy : θ x < θ y) :
    ∃ p : ℕ, p.Prime ∧ ⌊x⌋₊ < p ∧ p ≤ ⌊y⌋₊ := by
  by_contra h
  push Not at h
  have hle : θ y ≤ θ x := by
    unfold Chebyshev.theta
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [mem_filter, mem_Ioc] at hp ⊢
      refine ⟨⟨hp.1.1, ?_⟩, hp.2⟩
      by_contra hgt
      push Not at hgt
      exact absurd hp.1.2 (not_le.mpr (h p hp.2 hgt))
    · intro p _ _
      exact Real.log_natCast_nonneg p
  linarith

private lemma exists_prime_nagura_large {n : ℕ} (hn : 1200000 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ 5 * p ≤ 6 * n := by
  have hx : (1200000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlt := theta_lt_theta_six_fifths hx
  obtain ⟨p, hp, hnp, hpn⟩ := exists_prime_of_theta_lt hlt
  rw [Nat.floor_natCast] at hnp
  refine ⟨p, hp, hnp, ?_⟩
  have hp_le : (p : ℝ) ≤ 6 * (n : ℝ) / 5 := (Nat.le_floor_iff (by positivity)).mp hpn
  have h5p : (5 * p : ℝ) ≤ 6 * (n : ℝ) := by linarith
  exact_mod_cast h5p

private def checkLadder (lo : ℕ) : List ℕ → Bool
  | [] => true
  | p :: t => decide (lo < p ∧ 5 * p ≤ 6 * lo) && checkLadder p t

private def lastOr (lo : ℕ) : List ℕ → ℕ
  | [] => lo
  | p :: t => lastOr p t

private lemma exists_prime_of_ladder {n : ℕ} :
    ∀ (L : List ℕ) (lo : ℕ),
      lo ≤ n →
      (∀ p ∈ L, p.Prime) →
      checkLadder lo L = true →
      n < lastOr lo L →
      ∃ p : ℕ, p.Prime ∧ n < p ∧ 5 * p ≤ 6 * n := by
  intro L
  induction L with
  | nil =>
    intro lo hlon _ _ hlt
    simp only [lastOr] at hlt
    omega
  | cons a t ih =>
    intro lo hlon hpr hchk hlt
    simp only [checkLadder, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have ha_pr : a.Prime := hpr a (by simp)
    by_cases hna : n < a
    · exact ⟨a, ha_pr, hna, by omega⟩
    · push Not at hna
      simp only [lastOr] at hlt
      exact ih a hna (fun p hp => hpr p (by simp [hp])) hchk.2 hlt

private lemma ladder1 {n : ℕ} (hl : 25 ≤ n) (hh : n < 251) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ 5 * p ≤ 6 * n := by
  let L : List ℕ := [29, 31, 37, 43, 47, 53, 61, 73, 83, 97, 113, 131, 157, 181, 211, 251]
  refine exists_prime_of_ladder L 25 hl ?_ rfl ?_
  · intro p hp
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · exact hh

private lemma ladder2 {n : ℕ} (hl : 251 ≤ n) (hh : n < 4159) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ 5 * p ≤ 6 * n := by
  let L : List ℕ := [293, 349, 409, 487, 577, 691, 829, 991, 1187, 1423, 1699, 2029, 2423, 2903, 3469, 4159]
  refine exists_prime_of_ladder L 251 hl ?_ rfl ?_
  · intro p hp
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · exact hh

private lemma ladder3 {n : ℕ} (hl : 4159 ≤ n) (hh : n < 76387) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ 5 * p ≤ 6 * n := by
  let L : List ℕ := [4987, 5981, 7177, 8609, 10321, 12379, 14851, 17807, 21347, 25609, 30727, 36871, 44221, 53051, 63659, 76387]
  refine exists_prime_of_ladder L 4159 hl ?_ rfl ?_
  · intro p hp
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · exact hh

private lemma ladder4 {n : ℕ} (hl : 76387 ≤ n) (hh : n < 1411297) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ 5 * p ≤ 6 * n := by
  let L : List ℕ := [91639, 109961, 131947, 158329, 189989, 227977, 273569, 328277, 393931, 472711, 567209, 680633, 816743, 980081, 1176089, 1411297]
  refine exists_prime_of_ladder L 76387 hl ?_ rfl ?_
  · intro p hp
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · exact hh

end Erdos288PrimeInterval

open Erdos288PrimeInterval in
theorem OMA.solution : OMA.R_Erdos288_erdos_288_R3_H2_R4.H1 := by
  intro n hn
  by_cases h1 : n < 251
  · exact ladder1 hn h1
  by_cases h2 : n < 4159
  · exact ladder2 (by omega) h2
  by_cases h3 : n < 76387
  · exact ladder3 (by omega) h3
  by_cases h4 : n < 1411297
  · exact ladder4 (by omega) h4
  exact exists_prime_nagura_large (by omega)
