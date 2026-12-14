import OMAStatements.S_mo_330932
import Mathlib

open Polynomial in
theorem OMA.W2686.c0 {R : Type*} [CommRing R] (q : R[X]) :
    ((1 + X) * q - 1).coeff 0 = q.coeff 0 - 1 := by
  simp [add_mul, coeff_one_zero]

open Polynomial in
theorem OMA.W2686.cs {R : Type*} [CommRing R] (q : R[X]) (n : ℕ) :
    ((1 + X) * q - 1).coeff (n + 1) = q.coeff (n + 1) + q.coeff n := by
  rw [coeff_sub, add_mul, one_mul, coeff_add, coeff_X_mul, coeff_one]
  simp

open Polynomial in
theorem OMA.W2686.A {R : Type*} [CommRing R] (m : ℕ) (q : R[X]) :
    X ^ (m + 1) ∣ (1 + X) * q - 1 ↔ ∀ j ≤ m, q.coeff j = (-1) ^ j := by
  rw [X_pow_dvd_iff]
  constructor
  · intro h j hj
    induction j with
    | zero =>
      have := h 0 (by omega)
      rw [OMA.W2686.c0] at this
      simp only [pow_zero]
      linear_combination this
    | succ j ih =>
      have := h (j + 1) (by omega)
      rw [OMA.W2686.cs] at this
      rw [pow_succ, ← ih (by omega)]
      linear_combination this
  · intro h d hd
    cases d with
    | zero => rw [OMA.W2686.c0, h 0 (by omega)]; simp
    | succ j => rw [OMA.W2686.cs, h (j + 1) (by omega), h j (by omega)]; ring

open Polynomial in
theorem OMA.W2686.B {R : Type*} [CommRing R] [Nontrivial R] (m : ℕ) (q : R[X])
    (h : X ^ (m + 1) ∣ (1 + X) * q - 1) : m ≤ q.natDegree := by
  apply le_natDegree_of_ne_zero
  rw [(OMA.W2686.A m q).mp h m le_rfl]
  exact ((isUnit_one.neg).pow m).ne_zero

theorem OMA.W2686.z2 (j : ℕ) : ((-1 : ZMod 2)) ^ j = 1 := by
  have : (-1 : ZMod 2) = 1 := by decide
  rw [this, one_pow]

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_330932.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m q h
    exact ⟨(OMA.W2686.A m q).mp h, OMA.W2686.B m q h⟩
  · intro m
    intro q₀
    have hc : ∀ n, q₀.coeff n = if n ≤ m then (-1 : ℤ) ^ n else 0 := by
      intro n
      simp only [q₀, finsetSum_coeff, coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq]
      simp [Finset.mem_range, Nat.lt_succ_iff]
    have hd : X ^ (m + 1) ∣ (1 + X) * q₀ - 1 :=
      (OMA.W2686.A m q₀).mpr fun j hj => by rw [hc, if_pos hj]
    refine ⟨hd, le_antisymm ?_ (OMA.W2686.B m q₀ hd)⟩
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [hc, if_neg]
    exact not_le.mpr (by exact_mod_cast hn)
  · intro n q h
    refine ⟨fun j hj => ?_, OMA.W2686.B n q h⟩
    rw [(OMA.W2686.A n q).mp h j hj, OMA.W2686.z2]
  · intro m
    intro q₀
    have hc : ∀ n, q₀.coeff n = if n ≤ m then (1 : ZMod 2) else 0 := by
      intro n
      simp only [q₀, finsetSum_coeff, coeff_X_pow]
      rw [Finset.sum_ite_eq]
      simp [Finset.mem_range, Nat.lt_succ_iff]
    have hd : X ^ (m + 1) ∣ (1 + X) * q₀ - 1 :=
      (OMA.W2686.A m q₀).mpr fun j hj => by rw [hc, if_pos hj, OMA.W2686.z2]
    refine ⟨hd, le_antisymm ?_ (OMA.W2686.B m q₀ hd)⟩
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [hc, if_neg]
    exact not_le.mpr (by exact_mod_cast hn)
