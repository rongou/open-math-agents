import OMAStatements.S_mo_12310
import Mathlib

open Finset Polynomial

lemma OMA.key12310 {R : Type} [Fintype R] [DecidableEq R] (d : R → ℕ) (k : ℕ) :
    2 * ((((univ : Finset R).powersetCard k).filter
        (fun T => (∑ j ∈ T, d j) % 2 = 1)).card : ℤ) =
      (Nat.choose (Fintype.card R) k : ℤ) -
        coeff (((1 - X) ^ (univ.filter fun j => d j % 2 = 1).card *
          (1 + X) ^ (Fintype.card R - (univ.filter fun j => d j % 2 = 1).card)) : ℤ[X]) k := by
  have hA : ((1 - X) ^ (univ.filter fun j => d j % 2 = 1).card *
          (1 + X) ^ (Fintype.card R - (univ.filter fun j => d j % 2 = 1).card) : ℤ[X]) =
        ∏ j : R, (1 + C ((-1 : ℤ) ^ d j) * X) := by
    have h1 : ∀ j : R, (1 + C ((-1 : ℤ) ^ d j) * X : ℤ[X]) =
        if d j % 2 = 1 then (1 - X) else (1 + X) := by
      intro j
      split_ifs with h
      · rw [(Nat.odd_iff.mpr h).neg_one_pow]
        simp [sub_eq_add_neg]
      · rw [(Nat.even_iff.mpr (by omega)).neg_one_pow]
        simp
    rw [Finset.prod_congr rfl (fun j _ => h1 j), Finset.prod_ite, Finset.prod_const,
      Finset.prod_const]
    have h2 : (univ.filter fun j : R => ¬ d j % 2 = 1).card =
        Fintype.card R - (univ.filter fun j => d j % 2 = 1).card := by
      have := Finset.card_filter_add_card_filter_not (s := (univ : Finset R))
        (fun j => d j % 2 = 1)
      rw [Finset.card_univ] at this
      omega
    rw [h2]
  have hB : coeff (∏ j : R, (1 + C ((-1 : ℤ) ^ d j) * X) : ℤ[X]) k =
      ∑ T ∈ (univ : Finset R).powersetCard k, (-1 : ℤ) ^ (∑ j ∈ T, d j) := by
    rw [Finset.prod_one_add, Polynomial.finsetSum_coeff, Finset.powersetCard_eq_filter,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, Polynomial.coeff_C_mul_X_pow,
      Finset.prod_pow_eq_pow_sum]
    simp [eq_comm]
  have hC : (Nat.choose (Fintype.card R) k : ℤ) =
      ∑ T ∈ (univ : Finset R).powersetCard k, (1 : ℤ) := by
    simp [Finset.card_powersetCard]
  rw [hA, hB, Finset.card_filter, hC, ← Finset.sum_sub_distrib]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  split_ifs with h
  · rw [(Nat.odd_iff.mpr h).neg_one_pow]
    norm_num
  · rw [(Nat.even_iff.mpr (by omega)).neg_one_pow]
    norm_num

theorem OMA.solution : type_of% @OMA.S_mo_12310.main := by
  intro L R _ _ _ adj m
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  exact OMA.key12310 (fun j => OMA.S_mo_12310.degreeInto adj S j) (m - S.card)
