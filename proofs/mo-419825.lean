import OMAStatements.S_mo_419825
import Mathlib

open OMA.S_mo_419825
open Finset

namespace OMA.P_mo_419825

@[simp] theorem bin_eq (n k : Nat) : binom n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih => cases k <;> simp [binom, Nat.choose_succ_succ, ih]

@[simp] theorem sign_eq (k : Nat) : altSign k = (-1 : Int)^k := by
  simp [altSign, neg_one_pow_eq_ite, Nat.even_iff]

theorem fold_sum (f : Nat → Int) (n : Nat) :
    (List.range n).foldl (fun a j => a + f j) 0 = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, sum_range_succ]; rfl

theorem diff (k a : Nat) :
    (∑ j ∈ range (k+2), ((-1 : Int)^j * ((k+1).choose j : Int) * ((a+j).choose k : Int))) = 0 := by
  induction k generalizing a with
  | zero => simp [Finset.sum_range_succ]
  | succ k ih =>
    let f : Nat → Nat → Int := fun j _ => (-1)^j * ((a+j).choose (k+1) : Int)
    rw [show (k+1+2) = (k+1)+2 by omega]
    calc
      _ = (∑ j ∈ range (k+3), ((k+1+1).choose j : Int) * f j (k+1+1-j)) := by
        apply sum_congr rfl
        intro j _
        dsimp [f]
        ring
      _ = (∑ j ∈ range (k+2), ((k+1).choose j : Int) * f j (k+1+1-j)) +
          ∑ j ∈ range (k+2), ((k+1).choose j : Int) * f (j+1) (k+1-j) := by
        rw [Finset.sum_choose_succ_mul]
      _ = -(∑ j ∈ range (k+2), (-1 : Int)^j * ((k+1).choose j : Int) * ((a+j).choose k : Int)) := by
        rw [← sum_add_distrib, ← sum_neg_distrib]
        apply sum_congr rfl
        intro j _
        dsimp [f]
        rw [show a+(j+1) = a+j+1 by omega, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
        ring
      _ = 0 := by rw [ih]; simp

theorem sign_mul_self (k : Nat) : (-1 : Int)^k * (-1 : Int)^k = 1 := by
  rw [← mul_pow]; norm_num

theorem deg_pos (n d i : Nat) (hc : d+2 ≤ n) (hi : 0 < i) :
    blowupIntNum n d i = (-1 : Int)^(n-d-1) * ((i-1).choose (n-d-1) : Int) := by
  by_cases h : i < n-d
  · simp [blowupIntNum, hi.ne', h, Nat.choose_eq_zero_of_lt (show i-1 < n-d-1 by omega)]
  · simp [blowupIntNum, hi.ne', h]

theorem chow (n d : Nat) (hc : d+2 ≤ n) :
    SatisfiesBlowupChowRelations n d (blowupIntNum n d) := by
  refine ⟨by simp [blowupIntNum], fun i hi hlt => by simp [blowupIntNum, show i ≠ 0 by omega, hlt], ?_⟩
  intro m hm
  rw [fold_sum]
  simp only [sign_eq, bin_eq]
  by_cases hz : m = 0
  · subst m
    simp only [zero_add]
    rw [sum_range_succ]
    have h : (∑ j ∈ range (n-d), (-1 : Int)^j * ((n-d).choose j : Int) * blowupIntNum n d j) = 1 := by
      rw [sum_eq_single 0]
      · simp [blowupIntNum]
      · intro j hj hj0
        simp [blowupIntNum, hj0, mem_range.mp hj]
      · simp [show 0 < n-d by omega]
    rw [h, Nat.choose_self, Nat.cast_one, mul_one, deg_pos n d (n-d) hc (by omega), Nat.choose_self, Nat.cast_one, mul_one]
    have hp : (-1 : Int)^(n-d) = (-1 : Int)^(n-d-1) * (-1) := by
      rw [← pow_succ]; congr 1; omega
    rw [hp]
    have hh := sign_mul_self (n-d-1)
    nlinarith only [hh]
  · simp_rw [fun j : Nat => deg_pos n d (m+j) hc (by omega)]
    simp_rw [show ∀ j : Nat, m+j-1 = (m-1)+j by intro j; omega]
    have hh := diff (n-d-1) (m-1)
    rw [show n-d-1+2 = n-d+1 by omega, show n-d-1+1 = n-d by omega] at hh
    calc
      _ = (-1 : Int)^(n-d-1) * (∑ j ∈ range (n-d+1), (-1 : Int)^j * ((n-d).choose j : Int) * (((m-1)+j).choose (n-d-1) : Int)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        ring
      _ = 0 := by rw [hh, mul_zero]

theorem unique_chow (n d : Nat) (hc : d+2 ≤ n) (deg : Nat → Int)
    (h : SatisfiesBlowupChowRelations n d deg) (i : Nat) (hi : i ≤ n) :
    deg i = blowupIntNum n d i := by
  have hb := chow n d hc
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hz : i = 0
    · subst i; exact h.1.trans hb.1.symm
    by_cases hl : i < n-d
    · exact (h.2.1 i (by omega) hl).trans (hb.2.1 i (by omega) hl).symm
    let m := i-(n-d)
    have hm : m ≤ d := by dsimp [m]; omega
    have he : m+(n-d) = i := by dsimp [m]; omega
    have ha := h.2.2 m hm
    have hb' := hb.2.2 m hm
    rw [fold_sum, sum_range_succ, he] at ha hb'
    simp only [sign_eq, bin_eq, Nat.choose_self, Nat.cast_one, mul_one] at ha hb'
    have hsum : (∑ j ∈ range (n-d), (-1 : Int)^j * ((n-d).choose j : Int) * deg (m+j)) =
        ∑ j ∈ range (n-d), (-1 : Int)^j * ((n-d).choose j : Int) * blowupIntNum n d (m+j) := by
      apply sum_congr rfl
      intro j hj
      rw [ih (m+j) (by have := mem_range.mp hj; omega) (by have := mem_range.mp hj; omega)]
    rw [hsum] at ha
    have hd : (-1 : Int)^(n-d) * (deg i - blowupIntNum n d i) = 0 := by linarith
    exact sub_eq_zero.mp (neg_one_pow_mul_eq_zero_iff.mp hd)

theorem coeff_sub_pow (c j : Nat) :
    PowerSeries.coeff j ((1 - PowerSeries.X : PowerSeries Int)^c) = (-1 : Int)^j * (c.choose j : Int) := by
  have h : (1 - Polynomial.X : Polynomial Int) = Polynomial.C (-1) * (Polynomial.X + Polynomial.C (-1)) := by
    rw [map_neg, map_one]; ring
  calc
    _ = ((1 - Polynomial.X : Polynomial Int)^c).coeff j := by
      rw [← Polynomial.coeff_coe]
      simp
    _ = _ := by
      rw [h, mul_pow, ← map_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
      by_cases hj : j ≤ c
      · have hp : (-1 : Int)^c = (-1 : Int)^j * (-1 : Int)^(c-j) := by
          rw [← pow_add]; congr 1; omega
        rw [hp, ← mul_assoc, mul_assoc ((-1 : Int)^j), sign_mul_self, mul_one]
      · simp [Nat.choose_eq_zero_of_lt (by omega : c < j)]

theorem segre_inv (c m : Nat) (hc : 1 ≤ c) (hm : 1 ≤ m) :
    (∑ j ∈ range (m+1), (binom c j : Int) * linearNormalSegre c (m-j)) = 0 := by
  have h := PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one Int (c-1)
  rw [show c-1+1 = c by omega, mul_comm] at h
  have hh := congrArg (PowerSeries.coeff m) h
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, PowerSeries.coeff_one, if_neg (by omega)] at hh
  simp only [coeff_sub_pow, PowerSeries.coeff_mk] at hh
  have hzero : (-1 : Int)^m * (∑ j ∈ range (m+1), (-1 : Int)^j * (c.choose j : Int) * ((c-1+(m-j)).choose (c-1) : Int)) = 0 := by rw [hh, mul_zero]
  rw [mul_sum] at hzero
  convert hzero using 1
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ m := by have := mem_range.mp hj; omega
  simp only [linearNormalSegre, bin_eq, sign_eq]
  rw [show c+(m-j)-1 = c-1+(m-j) by omega, ← Nat.choose_symm_of_eq_add (show c-1+(m-j) = (c-1)+(m-j) by rfl)]
  have hp : (-1 : Int)^m = (-1 : Int)^(m-j) * (-1 : Int)^j := by
    rw [← pow_add]; congr 1; omega
  rw [hp]
  have hs := sign_mul_self j
  calc
    _ = (c.choose j : Int) * ((-1 : Int)^(m-j) * ((c-1+(m-j)).choose (c-1) : Int)) * ((-1 : Int)^j * (-1 : Int)^j) := by rw [hs, mul_one]
    _ = _ := by ac_rfl

end OMA.P_mo_419825

open OMA.P_mo_419825

theorem OMA.solution : type_of% @OMA.S_mo_419825.main := by
  refine ⟨?_, ?_, ?_, ?_, by decide, ?_, ?_, ?_⟩
  · intro R _ n d hd
    refine ⟨?_, ?_, ?_⟩
    · intro x y hx j k hj hk
      rw [hx j hj, hx k hk, zero_mul, zero_mul]
    · intro x hx hl r
      by_cases hr : r.val ≤ d
      · exact hl r hr
      · let j : Fin (n-d) := ⟨r.val-(d+1), by have := r.isLt; omega⟩
        have hj : d+1+j.val < n+1 := by dsimp [j]; have := r.isLt; omega
        convert hx j hj using 2
        apply Fin.ext
        dsimp [j]
        omega
    · intro x y j hj h hx k hk
      have hh := h j k hj hk
      rw [hx, one_mul, mul_comm] at hh
      exact hh
  · intro n d hn hd
    exact ⟨chow n d hd, fun deg h i hi => unique_chow n d hd deg h i hi⟩
  · intro n hn
    refine ⟨fun i hi hh => by simp [blowupIntNum, show i ≠ 0 by omega, show i < n by omega], ?_⟩
    simp [blowupIntNum, show n ≠ 0 by omega]
  · intro n d hn hd h
    refine ⟨fun i hi hh => by simp [blowupIntNum, show i ≠ 0 by omega, hh], ?_, ?_⟩
    · intro i hi hh
      rw [deg_pos n d i h (by omega)]
      simp [Nat.choose_ne_zero (by omega : n-d-1 ≤ i-1)]
    · simp [blowupIntNum, show n-d ≠ 0 by omega]
  · intro c sigma hc
    exact ⟨fun i _ h => by simp [fultonBlowupInt, h], fun h => by simp [fultonBlowupInt, h]⟩
  · intro n d i hn hd hi hni
    by_cases h : i < n-d
    · simp [fultonBlowupInt, blowupIntNum, show i ≠ 0 by omega, h]
    · simp only [fultonBlowupInt, blowupIntNum, if_neg h, if_neg (show i ≠ 0 by omega), linearNormalSegre, sign_eq, bin_eq]
      rw [show n-d+(i-(n-d))-1 = i-1 by omega, Nat.choose_symm_of_eq_add (show i-1 = (i-(n-d))+(n-d-1) by omega)]
      rw [show i-1 = (n-d-1)+(i-(n-d)) by omega, pow_add, mul_assoc, ← mul_assoc ((-1 : Int)^(i-(n-d))) , sign_mul_self, one_mul]
  · intro c m hc hm
    rw [fold_sum]
    exact segre_inv c m hc hm
