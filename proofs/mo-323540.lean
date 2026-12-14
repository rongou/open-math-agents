import OMAStatements.S_mo_323540
import Mathlib.Tactic

open OMA.S_mo_323540
open scoped BigOperators

namespace OMA.P_mo_323540

def eps (i j k l : Fin 4) : ℤ :=
  match i.val, j.val, k.val, l.val with
  | 0, 1, 2, 3 | 0, 2, 3, 1 | 0, 3, 1, 2 | 1, 0, 3, 2
  | 1, 2, 0, 3 | 1, 3, 2, 0 | 2, 0, 1, 3 | 2, 1, 3, 0
  | 2, 3, 0, 1 | 3, 0, 2, 1 | 3, 1, 0, 2 | 3, 2, 1, 0 => 1
  | 0, 1, 3, 2 | 0, 2, 1, 3 | 0, 3, 2, 1 | 1, 0, 2, 3
  | 1, 2, 3, 0 | 1, 3, 0, 2 | 2, 0, 3, 1 | 2, 1, 0, 3
  | 2, 3, 1, 0 | 3, 0, 1, 2 | 3, 1, 2, 0 | 3, 2, 0, 1 => -1
  | _, _, _, _ => 0

theorem eps_eq : ∀ i j k l, leviCivita4 i j k l = eps i j k l := by decide +kernel

def six {K : Type} [CommRing K] (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → K) : K :=
  f 0 1 2 3 - f 0 2 1 3 + f 0 3 1 2 + f 1 2 0 3 - f 1 3 0 2 + f 2 3 0 1

set_option maxHeartbeats 2000000 in
theorem contract {K : Type} [CommRing K] (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → K)
    (hl : ∀ i j k l, f j i k l = -f i j k l)
    (hr : ∀ i j k l, f i j l k = -f i j k l) :
    (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
      (leviCivita4 i j k l : K) * f i j k l) = 4 * six f := by
  simp only [Fin.sum_univ_four, eps_eq, eps, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
    Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, one_mul, zero_add, add_zero, six,
    hl 0 1, hl 0 2, hl 0 3, hl 1 2, hl 1 3, hl 2 3,
    hr _ _ 0 1, hr _ _ 0 2, hr _ _ 0 3, hr _ _ 1 2, hr _ _ 1 3, hr _ _ 2 3]
  ring

theorem euler_six {K : Type} [CommRing K] (T : AlgCurv4 K) :
    eulerForm4 T = 4 * six (fun i j k l =>
      4 * six (fun a b c d => T.R i j a b * T.R k l c d)) := by
  let f i j k l := ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
    (leviCivita4 a b c d : K) * (T.R i j a b * T.R k l c d)
  have hl i j k l : f j i k l = -f i j k l := by
    simp only [f, T.skew_left i j, neg_mul, mul_neg, Finset.sum_neg_distrib]
  have hr i j k l : f i j l k = -f i j k l := by
    simp only [f, T.skew_left k l, mul_neg, Finset.sum_neg_distrib]
  have hf i j k l : f i j k l = 4 * six (fun a b c d => T.R i j a b * T.R k l c d) := by
    apply contract
    · intro a b c d
      rw [T.skew_right i j a b, neg_mul]
    · intro a b c d
      rw [T.skew_right k l c d, mul_neg]
  calc
    eulerForm4 T = ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        (leviCivita4 i j k l : K) * f i j k l := by
      simp only [eulerForm4, f, Finset.mul_sum, mul_assoc]
    _ = 4 * six f := contract f hl hr
    _ = _ := by simp only [six, hf]

set_option maxHeartbeats 3000000 in
theorem euler_id {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (T : AlgCurv4 K) :
    eulerForm4 T = 4 * (normCurvSq4 T - 4 * normRicciSq4 T + (scalar4 T)^2) := by
  have zl i k l : T.R i i k l = 0 := by
    apply (mul_eq_zero.mp _).resolve_left h2
    linear_combination T.skew_left i i k l
  have zr i j k : T.R i j k k = 0 := by rw [T.pair_symm k k i j, zl]
  have hb : T.R 0 3 1 2 = T.R 0 2 1 3 - T.R 0 1 2 3 := by
    have h := T.bianchi 0 1 2 3
    rw [T.skew_right 0 2 1 3] at h
    linear_combination h
  simp only [euler_six, six, normCurvSq4, normRicciSq4, scalar4, ricci4,
    Fin.sum_univ_four, zl, zr, zero_mul, add_zero, zero_add, neg_zero, neg_neg,
    T.skew_left 0 1, T.skew_left 0 2, T.skew_left 0 3, T.skew_left 1 2, T.skew_left 1 3, T.skew_left 2 3,
    T.skew_right _ _ 0 1, T.skew_right _ _ 0 2, T.skew_right _ _ 0 3, T.skew_right _ _ 1 2, T.skew_right _ _ 1 3, T.skew_right _ _ 2 3,
    T.pair_symm 0 1 0 2, T.pair_symm 0 1 0 3, T.pair_symm 0 1 1 2, T.pair_symm 0 1 1 3, T.pair_symm 0 1 2 3,
    T.pair_symm 0 2 0 3, T.pair_symm 0 2 1 2, T.pair_symm 0 2 1 3, T.pair_symm 0 2 2 3,
    T.pair_symm 0 3 1 2, T.pair_symm 0 3 1 3, T.pair_symm 0 3 2 3,
    T.pair_symm 1 2 1 3, T.pair_symm 1 2 2 3,
    T.pair_symm 1 3 2 3,
    hb]
  ring

def sg {K : Type} [CommRing K] (i : Fin 4) : K := reflectSign i

theorem sg_sq {K : Type} [CommRing K] (i : Fin 4) : sg i * sg i = (1 : K) := by
  by_cases h : i = 0 <;> simp [sg, reflectSign, h]

theorem int_eps_sign : ∀ i j k l, leviCivita4 i j k l *
    reflectSign i * reflectSign j * reflectSign k * reflectSign l =
      -leviCivita4 i j k l := by decide +kernel

theorem eps_sign {K : Type} [CommRing K] (i j k l : Fin 4) :
    (leviCivita4 i j k l : K) * sg i * sg j * sg k * sg l =
      -(leviCivita4 i j k l : K) := by
  simpa only [sg, Int.cast_mul, Int.cast_neg] using
    congrArg (fun z : ℤ => (z : K)) (int_eps_sign i j k l)

def reflected {K : Type} [CommRing K] (T : AlgCurv4 K) : AlgCurv4 K where
  R i j k l := sg i * sg j * sg k * sg l * T.R i j k l
  skew_left i j k l := by rw [T.skew_left]; ring
  skew_right i j k l := by rw [T.skew_right]; ring
  pair_symm i j k l := by rw [T.pair_symm]; ring
  bianchi i j k l := by
    have h := T.bianchi i j k l
    linear_combination (sg i * sg j * sg k * sg l) * h

theorem reflection {K : Type} [CommRing K] (T : AlgCurv4 K) :
    ∃ T' : AlgCurv4 K, IsReflected4 T T' ∧
      normCurvSq4 T' = normCurvSq4 T ∧ normRicciSq4 T' = normRicciSq4 T ∧
      scalar4 T' = scalar4 T ∧ eulerForm4 T' = eulerForm4 T ∧
      pontForm4 T' = -pontForm4 T := by
  have hr i j k l : (reflected T).R i j k l = sg i * sg j * sg k * sg l * T.R i j k l := rfl
  have ric i j : ricci4 (reflected T) i j = sg i * sg j * ricci4 T i j := by
    simp only [ricci4, Finset.mul_sum, hr]
    refine Finset.sum_congr rfl fun k _ => ?_
    calc
      _ = (sg k * sg k) * (sg i * sg j * T.R k i k j) := by ring
      _ = _ := by rw [sg_sq, one_mul]
  have sq (i j : Fin 4) (x : K) : (sg i * sg j * x) * (sg i * sg j * x) = x * x := by
    calc
      _ = (sg i * sg i) * (sg j * sg j) * (x * x) := by ring
      _ = _ := by simp only [sg_sq, one_mul]
  have re i j k l a b c d :
      (leviCivita4 i j k l : K) * (leviCivita4 a b c d : K) *
        (reflected T).R i j a b * (reflected T).R k l c d =
      (leviCivita4 i j k l : K) * (leviCivita4 a b c d : K) *
        T.R i j a b * T.R k l c d := by
    rw [hr, hr]
    calc
      _ = ((leviCivita4 i j k l : K) * sg i * sg j * sg k * sg l) *
          ((leviCivita4 a b c d : K) * sg a * sg b * sg c * sg d) *
          T.R i j a b * T.R k l c d := by ring
      _ = _ := by simp only [eps_sign, neg_mul_neg]
  have rp i j k l a b :
      (leviCivita4 k l a b : K) * (reflected T).R i j k l * (reflected T).R i j a b =
      -((leviCivita4 k l a b : K) * T.R i j k l * T.R i j a b) := by
    rw [hr, hr]
    calc
      _ = (sg i * sg i) * (sg j * sg j) *
          ((leviCivita4 k l a b : K) * sg k * sg l * sg a * sg b) *
          T.R i j k l * T.R i j a b := by ring
      _ = _ := by simp only [sg_sq, one_mul, eps_sign, neg_mul]
  have rc i j k l : (reflected T).R i j k l * (reflected T).R i j k l =
      T.R i j k l * T.R i j k l := by
    rw [hr]
    calc
      _ = (sg i * sg i) * (sg j * sg j) * (sg k * sg k) * (sg l * sg l) *
          (T.R i j k l * T.R i j k l) := by ring
      _ = _ := by simp only [sg_sq, one_mul]
  refine ⟨reflected T, fun _ _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [normCurvSq4, rc]
  · simp only [normRicciSq4, ric, sq]
  · simp only [scalar4, ric, sg_sq, one_mul]
  · simp only [eulerForm4, re]
  · simp only [pontForm4, rp, Finset.sum_neg_distrib]

def delta {K : Type} [CommRing K] (i j : Fin 4) : K := if i.val = j.val then 1 else 0

def wedge {K : Type} [CommRing K] (a b i j : Fin 4) : K :=
  delta a i * delta b j - delta a j * delta b i

set_option maxHeartbeats 2000000 in
def sample {K : Type} [CommRing K] (x y z : K) : AlgCurv4 K where
  R i j k l := x * wedge 0 1 i j * wedge 0 1 k l +
    y * wedge 0 2 i j * wedge 0 2 k l + z * wedge 2 3 i j * wedge 2 3 k l
  skew_left i j k l := by unfold wedge; ring
  skew_right i j k l := by unfold wedge; ring
  pair_symm i j k l := by ring
  bianchi i j k l := by unfold wedge; ring

set_option maxHeartbeats 3000000 in
theorem sample_even {K : Type} [CommRing K] (x y z : K) :
    normCurvSq4 (sample x y z) = 4 * (x^2 + y^2 + z^2) ∧
    normRicciSq4 (sample x y z) = (x+y)^2 + x^2 + (y+z)^2 + z^2 ∧
    scalar4 (sample x y z) = 2 * (x+y+z) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [normCurvSq4, normRicciSq4, scalar4, ricci4,
      Fin.sum_univ_four, sample, wedge, delta, Fin.coe_ofNat_eq_mod] <;> ring

set_option maxHeartbeats 3000000 in
theorem sample_pont {K : Type} [CommRing K] (x y z : K) : pontForm4 (sample x y z) = 0 := by
  let T := sample x y z
  have h (i j : Fin 4) :
      (∑ k : Fin 4, ∑ l : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
        (leviCivita4 k l a b : K) * T.R i j k l * T.R i j a b) =
      4 * six (fun k l a b => T.R i j k l * T.R i j a b) := by
    simp only [mul_assoc]
    apply contract
    · intro k l a b
      rw [T.skew_right i j k l, neg_mul]
    · intro k l a b
      rw [T.skew_right i j a b, mul_neg]
  change (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, ∑ a : Fin 4,
    ∑ b : Fin 4, (leviCivita4 k l a b : K) * T.R i j k l * T.R i j a b) = 0
  simp only [h, six]
  norm_num [Fin.sum_univ_four, T, sample, wedge, delta, Fin.coe_ofNat_eq_mod]

theorem characterization {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (a b c d : K) :
    (∃ p q : K, ∀ T : AlgCurv4 K,
      a * normCurvSq4 T + b * normRicciSq4 T + c * (scalar4 T)^2 + d * pontForm4 T =
        p * eulerForm4 T + q * pontForm4 T) ↔ (b = -4 * a ∧ c = a) := by
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by ring]
    exact mul_ne_zero h2 h2
  constructor
  · rintro ⟨p, q, h⟩
    have eval (x y z : K) := h (sample x y z)
    simp only [euler_id h2, sample_pont, mul_zero, add_zero,
      (sample_even _ _ _).1, (sample_even _ _ _).2.1, (sample_even _ _ _).2.2] at eval
    have h1 := eval 1 0 0
    have h2' := eval 1 1 0
    have h8 : (8 : K) ≠ 0 := by
      rw [show (8 : K) = 2 * 4 by ring]
      exact mul_ne_zero h2 h4
    constructor
    · have hz : (8 : K) * (b - -4 * a) = 0 := by
        linear_combination 16 * h1 - 4 * h2'
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left h8)
    · have hz : (8 : K) * (c - a) = 0 := by
        linear_combination 2 * h2' - 6 * h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left h8)
  · rintro ⟨hb, hc⟩
    subst b
    subst c
    refine ⟨a / 4, d, fun T => ?_⟩
    rw [euler_id h2]
    field_simp [h4] <;> ring

end OMA.P_mo_323540

open OMA.P_mo_323540

theorem OMA.solution : type_of% @OMA.S_mo_323540.main := by
  refine ⟨fun K _ h2 => euler_id h2, fun K _ T => reflection T,
    fun K _ h2 _ => characterization h2, ?_⟩
  intro K _ h2 _
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨p, q, h⟩
    have hh := (characterization h2 1 0 0 0).mp ⟨p, q, fun T => by simpa using h T⟩
    exact zero_ne_one hh.2
  · rintro ⟨p, q, h⟩
    have hh := (characterization h2 0 1 0 0).mp ⟨p, q, fun T => by simpa using h T⟩
    exact (one_ne_zero : (1 : K) ≠ 0) (by simpa using hh.1)
  · rintro ⟨p, q, h⟩
    have hh := (characterization h2 0 0 1 0).mp ⟨p, q, fun T => by simpa using h T⟩
    exact one_ne_zero hh.2
