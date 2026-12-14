import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
import Mathlib

/-!
Proof of `OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1`:
Crofton arc-length identity on curved tails `Mb '' Jr` and straight tails `Jr` (`6 <= n`,
`0 < tau <= 1/1000`).
-/

namespace CurvH4H1Helpers

namespace Erdos114MobiusH2

open Polynomial Matrix DualNumber TrivSqZeroExt Metric Set

section PolyAndCompanion

/-- Centered monic polynomial of degree n from its n - 1 lower coefficients. -/
noncomputable def polyOf {n : ℕ} (a : Fin (n - 1) → ℂ) : ℂ[X] :=
  X ^ n + ∑ k : Fin (n - 1), C (a k) * X ^ (k : ℕ)

/-- Extract the lower n - 1 coefficients of a polynomial. -/
def coeffsOf (n : ℕ) (p : ℂ[X]) : Fin (n - 1) → ℂ :=
  fun k => p.coeff k

lemma coeff_polyOf {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) (k : ℕ) :
    (polyOf a).coeff k =
      if k = n then 1
      else if h : k < n - 1 then a ⟨k, h⟩
      else 0 := by
  unfold polyOf
  rw [coeff_add, coeff_X_pow, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hkn : k = n
  · have hsum : (∑ x : Fin (n - 1), if k = (x : ℕ) then a x else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      have hne : k ≠ (x : ℕ) := by omega
      simp [hne]
    rw [if_pos hkn, hsum, add_zero, if_pos hkn]
  · by_cases hk : k < n - 1
    · have hsum : (∑ x : Fin (n - 1), if k = (x : ℕ) then a x else 0) = a ⟨k, hk⟩ := by
        rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · intro x _ hx
          have hne : k ≠ (x : ℕ) := fun h => hx (Fin.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [if_neg hkn, zero_add, hsum, if_neg hkn, dif_pos hk]
    · have hsum : (∑ x : Fin (n - 1), if k = (x : ℕ) then a x else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        have hne : k ≠ (x : ℕ) := by omega
        simp [hne]
      rw [if_neg hkn, zero_add, hsum, if_neg hkn, dif_neg hk]

lemma natDegree_polyOf {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) :
    (polyOf a).natDegree = n := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_polyOf hn]
    have h1 : k ≠ n := by omega
    have h2 : ¬ k < n - 1 := by omega
    simp [h1, h2]
  · apply le_natDegree_of_ne_zero
    rw [coeff_polyOf hn]
    simp

lemma monic_polyOf {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) :
    (polyOf a).Monic := by
  rw [Monic, leadingCoeff, natDegree_polyOf hn, coeff_polyOf hn]
  simp

lemma coeff_sub_one_polyOf {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) :
    (polyOf a).coeff (n - 1) = 0 := by
  rw [coeff_polyOf hn]
  have h1 : n - 1 ≠ n := by omega
  simp [h1]

lemma polyOf_coeffsOf {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hm : p.Monic) (hd : p.natDegree = n) (hc : p.coeff (n - 1) = 0) :
    polyOf (coeffsOf n p) = p := by
  apply Polynomial.ext
  intro k
  rw [coeff_polyOf hn]
  by_cases hkn : k = n
  · subst hkn
    simp [← hd, hm.coeff_natDegree]
  · by_cases hk : k < n - 1
    · simp [hkn, hk, coeffsOf]
    · by_cases hk1 : k = n - 1
      · subst hk1
        simp [hkn, hc]
      · have hgt : p.natDegree < k := by omega
        simp [hkn, hk, coeff_eq_zero_of_natDegree_lt hgt]

lemma coeffsOf_polyOf {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) :
    coeffsOf n (polyOf a) = a := by
  ext k
  simp only [coeffsOf, coeff_polyOf hn]
  have h1 : (k : ℕ) ≠ n := by omega
  simp [h1, k.isLt]

/-- Monic derivative of a degree-n polynomial over C. -/
noncomputable def monicDeriv (n : ℕ) (p : ℂ[X]) : ℂ[X] :=
  C ((n : ℂ)⁻¹) * derivative p

lemma natDegree_derivative_of_monic {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hm : p.Monic) (hd : p.natDegree = n) :
    (derivative p).natDegree = n - 1 := by
  apply le_antisymm
  · rw [← hd]; exact natDegree_derivative_le p
  · apply le_natDegree_of_ne_zero
    rw [coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ n), ← hd, hm.coeff_natDegree, one_mul]
    rw [hd]
    have hcast : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by
      have : (n - 1) + 1 = n := by omega
      exact_mod_cast this
    rw [hcast]
    exact Nat.cast_ne_zero.mpr (by omega)

lemma leadingCoeff_derivative_of_monic {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hm : p.Monic) (hd : p.natDegree = n) :
    (derivative p).leadingCoeff = (n : ℂ) := by
  rw [leadingCoeff, natDegree_derivative_of_monic hn hm hd, coeff_derivative,
    Nat.sub_add_cancel (by omega : 1 ≤ n), ← hd, hm.coeff_natDegree, one_mul, hd]
  have : (n - 1) + 1 = n := by omega
  exact_mod_cast this

lemma monicDeriv_eq_mul_inv_leadingCoeff {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hm : p.Monic) (hd : p.natDegree = n) :
    monicDeriv n p = derivative p * C (derivative p).leadingCoeff⁻¹ := by
  rw [monicDeriv, leadingCoeff_derivative_of_monic hn hm hd, mul_comm]

lemma monic_monicDeriv {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hm : p.Monic) (hd : p.natDegree = n) :
    (monicDeriv n p).Monic := by
  rw [monicDeriv_eq_mul_inv_leadingCoeff hn hm hd]
  have hne : derivative p ≠ 0 := by
    intro h
    have hlc := leadingCoeff_derivative_of_monic hn hm hd
    rw [h, leadingCoeff_zero] at hlc
    exact (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)) hlc.symm
  exact monic_mul_leadingCoeff_inv hne

lemma natDegree_monicDeriv {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hm : p.Monic) (hd : p.natDegree = n) :
    (monicDeriv n p).natDegree = n - 1 := by
  rw [monicDeriv, natDegree_C_mul (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)))]
  exact natDegree_derivative_of_monic hn hm hd

lemma coeff_monicDeriv {n : ℕ} (p : ℂ[X]) (k : ℕ) :
    (monicDeriv n p).coeff k = (n : ℂ)⁻¹ * (p.coeff (k + 1) * ((k + 1 : ℕ) : ℂ)) := by
  rw [monicDeriv, coeff_C_mul, coeff_derivative]
  push_cast
  rfl

/-- Companion matrix of a polynomial g of degree m over any commutative ring R. -/
def companion {R : Type*} [CommRing R] (m : ℕ) (g : R[X]) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j =>
    if (j : ℕ) + 1 = m then -g.coeff i
    else if (i : ℕ) = (j : ℕ) + 1 then 1
    else 0

lemma companion_mulVec_single {R : Type*} [CommRing R] {m : ℕ} (g : R[X])
    (k : ℕ) (hk : k + 1 < m) :
    companion m g *ᵥ Pi.single ⟨k, by omega⟩ (1 : R) = Pi.single ⟨k + 1, hk⟩ 1 := by
  ext i
  simp only [mulVec, dotProduct, companion, of_apply, Pi.single_apply]
  rw [Finset.sum_eq_single ⟨k, by omega⟩]
  · have hne : k + 1 ≠ m := by omega
    simp only [hne, ite_false, ite_true, mul_one]
    by_cases hi : (i : ℕ) = k + 1
    · have hfi : i = ⟨k + 1, hk⟩ := Fin.ext hi
      subst hfi; simp
    · have hfi : i ≠ ⟨k + 1, hk⟩ := fun h => hi (congr_arg Fin.val h)
      simp [hi, hfi]
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma companion_pow_mulVec_zero {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) (g : R[X]) :
    ∀ (k : ℕ) (hk : k < m),
      (companion m g ^ k) *ᵥ Pi.single ⟨0, hm⟩ (1 : R) = Pi.single ⟨k, hk⟩ 1 := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [pow_zero, one_mulVec]
  | succ k ih =>
    intro hk
    rw [pow_succ', ← mulVec_mulVec, ih (by omega)]
    exact companion_mulVec_single g k hk

lemma companion_pow_m_mulVec_zero {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) (g : R[X]) :
    (companion m g ^ m) *ᵥ Pi.single ⟨0, hm⟩ (1 : R) = fun i : Fin m => -g.coeff i := by
  have hpow : companion m g ^ m = companion m g * companion m g ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  rw [hpow, ← mulVec_mulVec, companion_pow_mulVec_zero hm g (m - 1) (by omega)]
  ext i
  simp only [mulVec, dotProduct, companion, of_apply, Pi.single_apply]
  rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
  · have h1 : m - 1 + 1 = m := by omega
    simp [h1]
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma aeval_companion_self_mulVec_zero {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m)
    {g : R[X]} (hg_monic : g.Monic) (hg_deg : g.natDegree = m) :
    (aeval (companion m g) g) *ᵥ Pi.single ⟨0, hm⟩ (1 : R) = 0 := by
  have hg_eq : g = X ^ m + ∑ k : Fin m, C (g.coeff k) * X ^ (k : ℕ) := by
    apply Polynomial.ext
    intro k
    rw [coeff_add, coeff_X_pow, finsetSum_coeff]
    simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hkm : k = m
    · have hsum : (∑ x : Fin m, if k = (x : ℕ) then g.coeff x else 0) = 0 := by
        apply Finset.sum_eq_zero; intro x _; simp [show k ≠ (x : ℕ) by omega]
      rw [hsum, add_zero, if_pos hkm, hkm, ← hg_deg, hg_monic.coeff_natDegree]
    · by_cases hk : k < m
      · have hsum : (∑ x : Fin m, if k = (x : ℕ) then g.coeff x else 0) = g.coeff k := by
          rw [Finset.sum_eq_single ⟨k, hk⟩]
          · simp
          · intro x _ hx; simp [show k ≠ (x : ℕ) by intro h; exact hx (Fin.ext h.symm)]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [if_neg hkm, zero_add, hsum]
      · have hsum : (∑ x : Fin m, if k = (x : ℕ) then g.coeff x else 0) = 0 := by
          apply Finset.sum_eq_zero; intro x _; simp [show k ≠ (x : ℕ) by omega]
        rw [hsum, add_zero, if_neg hkm, coeff_eq_zero_of_natDegree_lt (by omega)]
  have h1 := congr_arg (fun q => aeval (companion m g) q *ᵥ Pi.single ⟨0, hm⟩ (1 : R)) hg_eq
  rw [h1]
  simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C]
  rw [add_mulVec, sum_mulVec]
  rw [companion_pow_m_mulVec_zero hm g]
  ext i
  simp only [Pi.add_apply, Finset.sum_apply, Pi.zero_apply]
  have hterm : ∀ k : Fin m,
      ((algebraMap R (Matrix (Fin m) (Fin m) R) (g.coeff k) * companion m g ^ (k : ℕ)) *ᵥ
        Pi.single ⟨0, hm⟩ (1 : R)) i = if i = k then g.coeff k else 0 := by
    intro k
    rw [← mulVec_mulVec, companion_pow_mulVec_zero hm g k k.isLt]
    rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik]
  simp_rw [hterm]
  simp

lemma aeval_companion_of_natDegree_lt {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m)
    (g : R[X]) {r : R[X]} (hr : r.natDegree < m) :
    (aeval (companion m g) r) *ᵥ Pi.single ⟨0, hm⟩ (1 : R) = fun i : Fin m => r.coeff i := by
  have hr_eq : r = ∑ k : Fin m, C (r.coeff k) * X ^ (k : ℕ) := by
    apply Polynomial.ext
    intro k
    rw [finsetSum_coeff]
    simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hk : k < m
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro x _ hx; simp [show k ≠ (x : ℕ) by intro h; exact hx (Fin.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
      · intro x _; simp [show k ≠ (x : ℕ) by omega]
  have h1 := congr_arg (fun q => aeval (companion m g) q *ᵥ Pi.single ⟨0, hm⟩ (1 : R)) hr_eq
  rw [h1]
  simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X]
  rw [sum_mulVec]
  ext i
  simp only [Finset.sum_apply]
  have hterm : ∀ k : Fin m,
      ((algebraMap R (Matrix (Fin m) (Fin m) R) (r.coeff k) * companion m g ^ (k : ℕ)) *ᵥ
        Pi.single ⟨0, hm⟩ (1 : R)) i = if i = k then r.coeff k else 0 := by
    intro k
    rw [← mulVec_mulVec, companion_pow_mulVec_zero hm g k k.isLt]
    rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik]
  simp_rw [hterm]
  simp

lemma modByMonic_coeff_eq_aeval_companion {R : Type*} [CommRing R] [Nontrivial R] {m : ℕ} (hm : 0 < m)
    {g : R[X]} (hg_monic : g.Monic) (hg_deg : g.natDegree = m) (h : R[X]) (k : Fin m) :
    (h %ₘ g).coeff k = (aeval (companion m g) h) k ⟨0, hm⟩ := by
  have hdiv := (modByMonic_add_div h g).symm
  have h0 : (aeval (companion m g) h) *ᵥ Pi.single ⟨0, hm⟩ (1 : R) =
      (aeval (companion m g) (h %ₘ g)) *ᵥ Pi.single ⟨0, hm⟩ (1 : R) := by
    conv_lhs => rw [hdiv]
    rw [map_add, map_mul, add_mulVec]
    have hcomm : aeval (companion m g) g * aeval (companion m g) (h /ₘ g) =
        aeval (companion m g) (h /ₘ g) * aeval (companion m g) g := by
      rw [← map_mul, ← map_mul, mul_comm]
    rw [hcomm, ← mulVec_mulVec,
      aeval_companion_self_mulVec_zero hm hg_monic hg_deg, mulVec_zero, add_zero]
  have hdeg : (h %ₘ g).natDegree < m := by
    by_cases hrem : h %ₘ g = 0
    · rw [hrem, natDegree_zero]; exact hm
    · have hlt : (h %ₘ g).degree < g.degree := degree_modByMonic_lt h hg_monic
      rw [← hg_deg]
      exact (natDegree_lt_iff_degree_lt hrem).mpr (by rwa [← degree_eq_natDegree hg_monic.ne_zero])
  rw [aeval_companion_of_natDegree_lt hm g hdeg] at h0
  have hk := congr_fun h0 k
  simp only [mulVec, dotProduct, Pi.single_apply] at hk
  rw [Finset.sum_eq_single ⟨0, hm⟩] at hk
  · simpa using hk.symm
  · intro j _ hj; simp [hj]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

lemma vandermonde_mul_companion {R : Type*} [CommRing R] {m : ℕ}
    (c : Fin m → R) (g : R[X]) (hg_monic : g.Monic) (hg_deg : g.natDegree = m)
    (hroot : ∀ i : Fin m, g.eval (c i) = 0) :
    vandermonde c * companion m g = diagonal c * vandermonde c := by
  ext i j
  rw [mul_apply, diagonal_mul, vandermonde_apply]
  by_cases hj : (j : ℕ) + 1 = m
  · have hsum : (∑ k : Fin m, vandermonde c i k * companion m g k j) =
        -∑ k : Fin m, g.coeff k * c i ^ (k : ℕ) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      simp [vandermonde_apply, companion, hj, mul_comm]
    rw [hsum]
    have heval : g.eval (c i) = c i ^ m + ∑ k : Fin m, g.coeff k * c i ^ (k : ℕ) := by
      rw [eval_eq_sum_range, hg_deg, Finset.sum_range_succ, ← hg_deg, hg_monic.coeff_natDegree,
        one_mul, add_comm, hg_deg, Fin.sum_univ_eq_sum_range (fun k => g.coeff k * c i ^ k)]
    rw [hroot i] at heval
    have hpowm : -(∑ k : Fin m, g.coeff k * c i ^ (k : ℕ)) = c i ^ m := by
      calc -(∑ k : Fin m, g.coeff k * c i ^ (k : ℕ))
          = c i ^ m - (c i ^ m + ∑ k : Fin m, g.coeff k * c i ^ (k : ℕ)) := by ring
        _ = c i ^ m - 0 := by rw [← heval]
        _ = c i ^ m := sub_zero _
    rw [hpowm, show c i ^ m = c i ^ ((j : ℕ) + 1) by rw [hj], pow_succ']
  · have hlt : (j : ℕ) + 1 < m := by omega
    rw [Finset.sum_eq_single ⟨(j : ℕ) + 1, hlt⟩]
    · simp [vandermonde_apply, companion, hj, pow_succ']
    · intro k _ hk
      have hne : (k : ℕ) ≠ (j : ℕ) + 1 := fun h => hk (Fin.ext h)
      simp [companion, hj, hne]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma vandermonde_mul_aeval_companion {R : Type*} [CommRing R] {m : ℕ}
    (c : Fin m → R) (g : R[X]) (hg_monic : g.Monic) (hg_deg : g.natDegree = m)
    (hroot : ∀ i : Fin m, g.eval (c i) = 0) (p : R[X]) :
    vandermonde c * aeval (companion m g) p = diagonal (fun i => p.eval (c i)) * vandermonde c := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [map_add, mul_add, eval_add]
    rw [ih₁, ih₂, ← diagonal_add, add_mul]
  | monomial k a =>
    simp only [aeval_monomial, eval_monomial]
    have hpow : ∀ k : ℕ, vandermonde c * companion m g ^ k =
        diagonal (fun i => c i ^ k) * vandermonde c := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← mul_assoc, ih, mul_assoc,
          vandermonde_mul_companion c g hg_monic hg_deg hroot,
          ← mul_assoc, diagonal_mul_diagonal]
        simp_rw [← pow_succ]
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, hpow k]
    ext i j
    simp [diagonal_mul, mul_assoc]

lemma charpoly_aeval_companion_of_isUnit_vandermonde {R : Type*} [CommRing R] {m : ℕ}
    (c : Fin m → R) (g : R[X]) (hg_monic : g.Monic) (hg_deg : g.natDegree = m)
    (hroot : ∀ i : Fin m, g.eval (c i) = 0) (hV : IsUnit (vandermonde c).det) (p : R[X]) :
    (aeval (companion m g) p).charpoly = ∏ i : Fin m, (X - C (p.eval (c i))) := by
  obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det (vandermonde c)).mpr hV
  have hUinv : (↑(U⁻¹) : Matrix (Fin m) (Fin m) R) * (↑U : Matrix (Fin m) (Fin m) R) = 1 := by
    exact_mod_cast U.inv_mul
  have hUinv' : (↑U : Matrix (Fin m) (Fin m) R) * (↑(U⁻¹) : Matrix (Fin m) (Fin m) R) = 1 := by
    exact_mod_cast U.mul_inv
  have hconj : aeval (companion m g) p =
      (↑(U⁻¹) : Matrix (Fin m) (Fin m) R) * (diagonal (fun i => p.eval (c i)) * (↑U : Matrix (Fin m) (Fin m) R)) := by
    have h1 := vandermonde_mul_aeval_companion c g hg_monic hg_deg hroot p
    rw [← hU] at h1
    calc aeval (companion m g) p
        = 1 * aeval (companion m g) p := (one_mul _).symm
      _ = ((↑(U⁻¹) : Matrix (Fin m) (Fin m) R) * (↑U : Matrix (Fin m) (Fin m) R)) * aeval (companion m g) p := by
            rw [hUinv]
      _ = (↑(U⁻¹) : Matrix (Fin m) (Fin m) R) * ((↑U : Matrix (Fin m) (Fin m) R) * aeval (companion m g) p) := by
            rw [mul_assoc]
      _ = (↑(U⁻¹) : Matrix (Fin m) (Fin m) R) * (diagonal (fun i => p.eval (c i)) * (↑U : Matrix (Fin m) (Fin m) R)) := by
            rw [h1]
  rw [hconj, Matrix.charpoly_mul_comm, mul_assoc, hUinv', mul_one, Matrix.charpoly_diagonal]

end PolyAndCompanion

section CriticalPolyAndDualIdentity

/-- Critical-value polynomial of a degree-n polynomial p. -/
noncomputable def critPolyOfPoly (n : ℕ) (p : ℂ[X]) : ℂ[X] :=
  (aeval (companion (n - 1) (monicDeriv n p)) p).charpoly

/-- Critical-value polynomial of a centered monic polynomial given by its lower coefficients. -/
noncomputable def critPoly {n : ℕ} (a : Fin (n - 1) → ℂ) : ℂ[X] :=
  critPolyOfPoly n (polyOf a)

/-- Remainder vector field: lower n - 1 coefficients of p^2 % derivative p. -/
noncomputable def remCoeffs {n : ℕ} (a : Fin (n - 1) → ℂ) : Fin (n - 1) → ℂ :=
  fun k => ((polyOf a) ^ 2 % derivative (polyOf a)).coeff k

lemma remCoeffs_eq_aeval_companion {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) (k : Fin (n - 1)) :
    remCoeffs a k =
      (aeval (companion (n - 1) (monicDeriv n (polyOf a))) ((polyOf a) ^ 2)) k ⟨0, by omega⟩ := by
  unfold remCoeffs
  rw [Polynomial.mod_def]
  rw [← monicDeriv_eq_mul_inv_leadingCoeff hn (monic_polyOf hn a) (natDegree_polyOf hn a)]
  exact modByMonic_coeff_eq_aeval_companion (by omega)
    (monic_monicDeriv hn (monic_polyOf hn a) (natDegree_polyOf hn a))
    (natDegree_monicDeriv hn (monic_polyOf hn a) (natDegree_polyOf hn a))
    ((polyOf a) ^ 2) k

/-- Regularity helper: coefficient k of a product of polynomials with smooth coefficients is smooth. -/
lemma contDiff_coeff_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p q : E → ℂ[X]} (hp : ∀ k, ContDiff ℂ 1 (fun x => (p x).coeff k))
    (hq : ∀ k, ContDiff ℂ 1 (fun x => (q x).coeff k)) (k : ℕ) :
    ContDiff ℂ 1 (fun x => (p x * q x).coeff k) := by
  simp_rw [coeff_mul]
  exact ContDiff.sum fun ij _ => (hp ij.1).mul (hq ij.2)

lemma contDiff_coeff_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) {p : ι → E → ℂ[X]}
    (hp : ∀ i ∈ s, ∀ k, ContDiff ℂ 1 (fun x => (p i x).coeff k)) :
    ∀ k, ContDiff ℂ 1 (fun x => (∏ i ∈ s, p i x).coeff k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    simp only [Finset.prod_empty, coeff_one]
    exact contDiff_const
  | insert a s ha ih =>
    intro k
    have heq : (fun x => (∏ i ∈ insert a s, p i x).coeff k) =
        fun x => (p a x * ∏ i ∈ s, p i x).coeff k := by
      ext x; rw [Finset.prod_insert ha]
    rw [heq]
    exact contDiff_coeff_mul (hp a (Finset.mem_insert_self a s))
      (ih fun i hi => hp i (Finset.mem_insert_of_mem hi)) k

lemma contDiff_charpoly_coeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {M : E → Matrix (Fin m) (Fin m) ℂ}
    (hM : ∀ i j, ContDiff ℂ 1 (fun x => M x i j)) (k : ℕ) :
    ContDiff ℂ 1 (fun x => (M x).charpoly.coeff k) := by
  have heq : (fun x => (M x).charpoly.coeff k) =
      fun x => ∑ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i : Fin m, (charmatrix (M x)) (σ i) i).coeff k := by
    ext x
    rw [Matrix.charpoly, Matrix.det_apply, finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Units.smul_def, coeff_smul, zsmul_eq_mul]
  rw [heq]
  refine ContDiff.sum fun σ _ => contDiff_const.mul ?_
  refine contDiff_coeff_prod Finset.univ (fun i _ r => ?_) k
  by_cases h : σ i = i
  · have hcm : (fun x => (charmatrix (M x) (σ i) i).coeff r) =
        fun x => (X - C (M x (σ i) i)).coeff r := by
      ext x; simp [charmatrix, h]
    rw [hcm]
    simp_rw [coeff_sub, coeff_X, coeff_C]
    exact contDiff_const.sub (by split_ifs <;> [exact hM (σ i) i; exact contDiff_const])
  · have hcm : (fun x => (charmatrix (M x) (σ i) i).coeff r) =
        fun x => (-C (M x (σ i) i)).coeff r := by
      ext x; simp [charmatrix, h]
    rw [hcm]
    simp_rw [coeff_neg, coeff_C]
    have hdiff : ContDiff ℂ 1 (fun x => if r = 0 then M x (σ i) i else 0) := by
      split_ifs
      · exact hM (σ i) i
      · exact contDiff_const
    exact hdiff.neg

lemma contDiff_matrix_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {A B : E → Matrix (Fin m) (Fin m) ℂ}
    (hA : ∀ i j, ContDiff ℂ 1 (fun x => A x i j))
    (hB : ∀ i j, ContDiff ℂ 1 (fun x => B x i j)) :
    ∀ i j, ContDiff ℂ 1 (fun x => (A x * B x) i j) := by
  intro i j
  have heq : (fun x => (A x * B x) i j) = fun x => ∑ k : Fin m, A x i k * B x k j := by
    ext x; rw [Matrix.mul_apply]
  rw [heq]
  exact ContDiff.sum fun k _ => (hA i k).mul (hB k j)

lemma contDiff_matrix_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {A : E → Matrix (Fin m) (Fin m) ℂ}
    (hA : ∀ i j, ContDiff ℂ 1 (fun x => A x i j)) :
    ∀ (d : ℕ) (i j : Fin m), ContDiff ℂ 1 (fun x => (A x ^ d) i j) := by
  intro d
  induction d with
  | zero =>
    intro i j
    simp only [pow_zero]
    exact contDiff_const
  | succ d ih =>
    intro i j
    simp_rw [pow_succ]
    exact contDiff_matrix_mul ih hA i j

lemma contDiff_aeval_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m N : ℕ} {A : E → Matrix (Fin m) (Fin m) ℂ} {p : E → ℂ[X]}
    (hA : ∀ i j, ContDiff ℂ 1 (fun x => A x i j))
    (hp : ∀ k, ContDiff ℂ 1 (fun x => (p x).coeff k))
    (hdeg : ∀ x, (p x).natDegree ≤ N) :
    ∀ i j, ContDiff ℂ 1 (fun x => (aeval (A x) (p x)) i j) := by
  intro i j
  have heq : (fun x => (aeval (A x) (p x)) i j) =
      fun x => ∑ k ∈ Finset.range (N + 1), (p x).coeff k * (A x ^ k) i j := by
    ext x
    have hpeq : p x = ∑ k ∈ Finset.range (N + 1), C ((p x).coeff k) * X ^ k := by
      apply Polynomial.ext
      intro r
      rw [finsetSum_coeff]
      simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hr : r < N + 1
      · rw [Finset.sum_eq_single r]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_range.mpr hr) h
      · rw [Finset.sum_eq_zero]
        · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg x) (by omega))
        · intro b hb; simp [show r ≠ b by have := Finset.mem_range.mp hb; omega]
    have h1 := congr_arg (fun q => (aeval (A x) q) i j) hpeq
    rw [h1]
    simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X, Matrix.sum_apply,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_apply, smul_eq_mul]
  rw [heq]
  exact ContDiff.sum fun k _ => (hp k).mul (contDiff_matrix_pow hA k i j)

lemma contDiff_companion_monicDeriv_polyOf {n : ℕ} (hn : 2 ≤ n) (i j : Fin (n - 1)) :
    ContDiff ℂ 1 (fun a : Fin (n - 1) → ℂ =>
      companion (n - 1) (monicDeriv n (polyOf a)) i j) := by
  simp only [companion, of_apply]
  split_ifs
  · simp_rw [coeff_monicDeriv, coeff_polyOf hn]
    have hcoeff : ContDiff ℂ 1 (fun a : Fin (n - 1) → ℂ =>
        if (i : ℕ) + 1 = n then (1 : ℂ)
        else if h : (i : ℕ) + 1 < n - 1 then a ⟨(i : ℕ) + 1, h⟩
        else 0) := by
      split_ifs
      · exact contDiff_const
      · exact contDiff_apply ℂ ℂ _
      · exact contDiff_const
    exact (contDiff_const.mul (hcoeff.mul contDiff_const)).neg
  · exact contDiff_const
  · exact contDiff_const

lemma contDiff_polyOf_coeff {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ContDiff ℂ 1 (fun a : Fin (n - 1) → ℂ => (polyOf a).coeff k) := by
  simp_rw [coeff_polyOf hn]
  split_ifs
  · exact contDiff_const
  · exact contDiff_apply ℂ ℂ _
  · exact contDiff_const

lemma contDiff_critPoly_coeff {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ContDiff ℂ 1 (fun a : Fin (n - 1) → ℂ => (critPoly a).coeff k) := by
  apply contDiff_charpoly_coeff
  exact contDiff_aeval_entry
    (contDiff_companion_monicDeriv_polyOf hn)
    (contDiff_polyOf_coeff hn)
    (fun a => le_of_eq (natDegree_polyOf hn a))

lemma differentiable_critPoly_coeff {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    Differentiable ℂ (fun a : Fin (n - 1) → ℂ => (critPoly a).coeff k) :=
  (contDiff_critPoly_coeff hn k).differentiable (by simp)

lemma contDiff_remCoeffs {n : ℕ} (hn : 2 ≤ n) :
    ContDiff ℂ 1 (fun a : Fin (n - 1) → ℂ => remCoeffs a) := by
  rw [contDiff_pi]
  intro k
  simp_rw [remCoeffs_eq_aeval_companion hn, sq]
  exact contDiff_aeval_entry
    (contDiff_companion_monicDeriv_polyOf hn)
    (fun r => contDiff_coeff_mul (contDiff_polyOf_coeff hn) (contDiff_polyOf_coeff hn) r)
    (fun a => by
      have := natDegree_mul_le (p := polyOf a) (q := polyOf a)
      exact le_trans this (by rw [natDegree_polyOf hn a]))
    k ⟨0, by omega⟩

lemma differentiable_remCoeffs {n : ℕ} (hn : 2 ≤ n) :
    Differentiable ℂ (fun a : Fin (n - 1) → ℂ => remCoeffs a) :=
  (contDiff_remCoeffs hn).differentiable (by simp)

/-- Dual-number lift predicate for connecting DualNumber ℂ algebra to HasDerivAt at 0. -/
def IsDualLift (f : ℝ → ℂ) (d : DualNumber ℂ) : Prop :=
  f 0 = d.fst ∧ HasDerivAt f d.snd 0

lemma isDualLift_const (c : ℂ) : IsDualLift (fun _ => c) (inl c) :=
  ⟨rfl, hasDerivAt_const 0 c⟩

lemma isDualLift_affine (x v : ℂ) :
    IsDualLift (fun t : ℝ => x + (t : ℂ) * v) (inl x + inr v) := by
  constructor
  · simp
  · have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * v) (1 * v) 0 := h1.mul_const v
    simpa [one_mul] using h2.const_add x

lemma isDualLift_add {f g : ℝ → ℂ} {d₁ d₂ : DualNumber ℂ}
    (hf : IsDualLift f d₁) (hg : IsDualLift g d₂) :
    IsDualLift (fun t => f t + g t) (d₁ + d₂) :=
  ⟨by simp [hf.1, hg.1], hf.2.add hg.2⟩

lemma isDualLift_neg {f : ℝ → ℂ} {d : DualNumber ℂ}
    (hf : IsDualLift f d) : IsDualLift (fun t => -f t) (-d) :=
  ⟨by simp [hf.1], hf.2.neg⟩

lemma isDualLift_sub {f g : ℝ → ℂ} {d₁ d₂ : DualNumber ℂ}
    (hf : IsDualLift f d₁) (hg : IsDualLift g d₂) :
    IsDualLift (fun t => f t - g t) (d₁ - d₂) :=
  ⟨by simp [hf.1, hg.1], hf.2.sub hg.2⟩

lemma isDualLift_mul {f g : ℝ → ℂ} {d₁ d₂ : DualNumber ℂ}
    (hf : IsDualLift f d₁) (hg : IsDualLift g d₂) :
    IsDualLift (fun t => f t * g t) (d₁ * d₂) := by
  constructor
  · simp [hf.1, hg.1]
  · have h : HasDerivAt (fun t => f t * g t) (d₁.snd * g 0 + f 0 * d₂.snd) 0 := hf.2.mul hg.2
    rw [hf.1, hg.1] at h
    refine h.congr_deriv ?_
    rw [DualNumber.snd_mul]
    ring

lemma isDualLift_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {d : ι → DualNumber ℂ}
    (h : ∀ i ∈ s, IsDualLift (f i) (d i)) :
    IsDualLift (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDualLift_const 0
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact isDualLift_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma isDualLift_poly_mul {p q : ℝ → ℂ[X]} {pd qd : (DualNumber ℂ)[X]}
    (hp : ∀ k, IsDualLift (fun t => (p t).coeff k) (pd.coeff k))
    (hq : ∀ k, IsDualLift (fun t => (q t).coeff k) (qd.coeff k)) (k : ℕ) :
    IsDualLift (fun t => (p t * q t).coeff k) ((pd * qd).coeff k) := by
  simp_rw [coeff_mul]
  exact isDualLift_sum _ fun ij _ => isDualLift_mul (hp ij.1) (hq ij.2)

lemma isDualLift_poly_prod {ι : Type*} (s : Finset ι) {p : ι → ℝ → ℂ[X]}
    {pd : ι → (DualNumber ℂ)[X]}
    (hp : ∀ i ∈ s, ∀ k, IsDualLift (fun t => (p i t).coeff k) ((pd i).coeff k)) :
    ∀ k, IsDualLift (fun t => (∏ i ∈ s, p i t).coeff k) ((∏ i ∈ s, pd i).coeff k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    simp only [Finset.prod_empty, coeff_one]
    split_ifs <;> [exact isDualLift_const 1; exact isDualLift_const 0]
  | insert a s ha ih =>
    intro k
    simp_rw [Finset.prod_insert ha]
    exact isDualLift_poly_mul (hp a (Finset.mem_insert_self a s))
      (ih fun i hi => hp i (Finset.mem_insert_of_mem hi)) k

lemma isDualLift_charpoly {m : ℕ} {M : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {Md : Matrix (Fin m) (Fin m) (DualNumber ℂ)}
    (hM : ∀ i j, IsDualLift (fun t => M t i j) (Md i j)) (k : ℕ) :
    IsDualLift (fun t => (M t).charpoly.coeff k) ((Md.charpoly).coeff k) := by
  have hL : (fun t => (M t).charpoly.coeff k) =
      fun t => ∑ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i : Fin m, (charmatrix (M t)) (σ i) i).coeff k := by
    ext t
    rw [Matrix.charpoly, Matrix.det_apply, finsetSum_coeff]
    apply Finset.sum_congr rfl; intro σ _; rw [Units.smul_def, coeff_smul, zsmul_eq_mul]
  have hR : (Md.charpoly).coeff k =
      ∑ σ : Equiv.Perm (Fin m),
        inl ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i : Fin m, (charmatrix Md) (σ i) i).coeff k := by
    rw [Matrix.charpoly, Matrix.det_apply, finsetSum_coeff]
    apply Finset.sum_congr rfl; intro σ _
    rw [Units.smul_def, coeff_smul, zsmul_eq_mul]
    have hcast : ((Equiv.Perm.sign σ : ℤ) : DualNumber ℂ) = inl ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
      rw [← map_intCast (inlHom ℂ ℂ)]; rfl
    rw [hcast]
  rw [hL, hR]
  refine isDualLift_sum Finset.univ fun σ _ => isDualLift_mul (isDualLift_const _) ?_
  refine isDualLift_poly_prod Finset.univ (fun i _ r => ?_) k
  by_cases h : σ i = i
  · have hcm1 : (fun t => (charmatrix (M t) (σ i) i).coeff r) =
        fun t => (X - C (M t (σ i) i)).coeff r := by ext t; simp [charmatrix, h]
    have hcm2 : (charmatrix Md (σ i) i).coeff r = (X - C (Md (σ i) i)).coeff r := by
      simp [charmatrix, h]
    rw [hcm1, hcm2]
    simp_rw [coeff_sub, coeff_X, coeff_C]
    refine isDualLift_sub ?_ ?_
    · split_ifs <;> [exact isDualLift_const 1; exact isDualLift_const 0]
    · split_ifs <;> [exact hM (σ i) i; exact isDualLift_const 0]
  · have hcm1 : (fun t => (charmatrix (M t) (σ i) i).coeff r) =
        fun t => (-C (M t (σ i) i)).coeff r := by ext t; simp [charmatrix, h]
    have hcm2 : (charmatrix Md (σ i) i).coeff r = (-C (Md (σ i) i)).coeff r := by
      simp [charmatrix, h]
    rw [hcm1, hcm2]
    simp_rw [coeff_neg, coeff_C]
    exact isDualLift_neg (by split_ifs <;> [exact hM (σ i) i; exact isDualLift_const 0])

lemma isDualLift_matrix_mul {m : ℕ} {A B : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {Ad Bd : Matrix (Fin m) (Fin m) (DualNumber ℂ)}
    (hA : ∀ i j, IsDualLift (fun t => A t i j) (Ad i j))
    (hB : ∀ i j, IsDualLift (fun t => B t i j) (Bd i j)) :
    ∀ i j, IsDualLift (fun t => (A t * B t) i j) ((Ad * Bd) i j) := by
  intro i j
  simp_rw [Matrix.mul_apply]
  exact isDualLift_sum Finset.univ fun k _ => isDualLift_mul (hA i k) (hB k j)

lemma isDualLift_matrix_pow {m : ℕ} {A : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {Ad : Matrix (Fin m) (Fin m) (DualNumber ℂ)}
    (hA : ∀ i j, IsDualLift (fun t => A t i j) (Ad i j)) :
    ∀ (d : ℕ) (i j : Fin m), IsDualLift (fun t => (A t ^ d) i j) ((Ad ^ d) i j) := by
  intro d
  induction d with
  | zero =>
    intro i j
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> [exact isDualLift_const 1; exact isDualLift_const 0]
  | succ d ih =>
    intro i j
    simp_rw [pow_succ]
    exact isDualLift_matrix_mul ih hA i j

lemma isDualLift_aeval {m N : ℕ} {A : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {Ad : Matrix (Fin m) (Fin m) (DualNumber ℂ)}
    {p : ℝ → ℂ[X]} {pd : (DualNumber ℂ)[X]}
    (hA : ∀ i j, IsDualLift (fun t => A t i j) (Ad i j))
    (hp : ∀ k, IsDualLift (fun t => (p t).coeff k) (pd.coeff k))
    (hdeg : ∀ t, (p t).natDegree ≤ N) (hdegd : pd.natDegree ≤ N) :
    ∀ i j, IsDualLift (fun t => (aeval (A t) (p t)) i j) ((aeval Ad pd) i j) := by
  intro i j
  have hpeq : ∀ t, (aeval (A t) (p t)) i j =
      ∑ k ∈ Finset.range (N + 1), (p t).coeff k * (A t ^ k) i j := by
    intro t
    have h1 : p t = ∑ k ∈ Finset.range (N + 1), C ((p t).coeff k) * X ^ k := by
      apply Polynomial.ext; intro r
      rw [finsetSum_coeff]; simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hr : r < N + 1
      · rw [Finset.sum_eq_single r]; · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_range.mpr hr) h
      · rw [Finset.sum_eq_zero]
        · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg t) (by omega))
        · intro b hb; simp [show r ≠ b by have := Finset.mem_range.mp hb; omega]
    have h2 := congr_arg (fun q => (aeval (A t) q) i j) h1
    rw [h2]
    simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X, Matrix.sum_apply,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_apply, smul_eq_mul]
  have hdeq : (aeval Ad pd) i j =
      ∑ k ∈ Finset.range (N + 1), pd.coeff k * (Ad ^ k) i j := by
    have h1 : pd = ∑ k ∈ Finset.range (N + 1), C (pd.coeff k) * X ^ k := by
      apply Polynomial.ext; intro r
      rw [finsetSum_coeff]; simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hr : r < N + 1
      · rw [Finset.sum_eq_single r]; · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_range.mpr hr) h
      · rw [Finset.sum_eq_zero]
        · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegd (by omega))
        · intro b hb; simp [show r ≠ b by have := Finset.mem_range.mp hb; omega]
    have h2 := congr_arg (fun q => (aeval Ad q) i j) h1
    rw [h2]
    simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X, Matrix.sum_apply,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_apply, smul_eq_mul]
  simp_rw [hpeq, hdeq]
  exact isDualLift_sum (Finset.range (N + 1)) fun k _ =>
    isDualLift_mul (hp k) (isDualLift_matrix_pow hA k i j)

/-- Taylor expansion of a polynomial lifted to DualNumber ℂ. -/
lemma eval_map_inl_add_inr (q : ℂ[X]) (x y : ℂ) :
    (q.map (inlHom ℂ ℂ)).eval (inl x + inr y) =
      inl (q.eval x) + inr (y * q.derivative.eval x) := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [Polynomial.map_add, eval_add, derivative_add, ih₁, ih₂]
    ext <;> simp [mul_add]
  | monomial k a =>
    simp only [Polynomial.map_monomial, eval_monomial, derivative_monomial, inlHom_apply]
    have hpow : ∀ k : ℕ, (inl x + inr y : DualNumber ℂ) ^ k =
        inl (x ^ k) + inr ((k : ℂ) * x ^ (k - 1) * y) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih]
        ext
        · simp [pow_succ]
        · simp only [DualNumber.snd_mul, fst_add, fst_inl, fst_inr, add_zero,
            snd_add, snd_inl, snd_inr, zero_add]
          cases k with
          | zero => simp
          | succ k =>
            simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
            ring
    rw [hpow k]
    ext
    · simp
    · simp only [DualNumber.snd_mul, fst_inl, snd_inl, fst_add, fst_inr, add_zero,
        snd_add, snd_inr, zero_add, zero_mul]
      cases k with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel]
        ring

lemma eval_eps_mul_map_inl (q : ℂ[X]) (x y : ℂ) :
    (C (eps : DualNumber ℂ) * q.map (inlHom ℂ ℂ)).eval (inl x + inr y) =
      inr (q.eval x) := by
  rw [eval_mul, eval_C, eval_map_inl_add_inr]
  ext
  · simp
  · simp

/-- Perturbation sequence making a finite tuple of complex numbers pairwise distinct. -/
lemma exists_perturbation_injective {m : ℕ} (c : Fin m → ℂ) :
    ∃ N : ℕ, ∀ k ≥ N,
      Function.Injective (fun i : Fin m =>
        c i + ((1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ((i : ℂ) - ((m - 1 : ℕ) : ℂ) / 2)) := by
  let bad : Set ℕ := {k : ℕ | ∃ i j : Fin m, i ≠ j ∧
    c i + ((1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ((i : ℂ) - ((m - 1 : ℕ) : ℂ) / 2) =
    c j + ((1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ((j : ℂ) - ((m - 1 : ℕ) : ℂ) / 2)}
  have hfin : bad.Finite := by
    have hsub : bad ⊆ ⋃ p ∈ (Finset.univ.offDiag : Finset (Fin m × Fin m)),
        {k : ℕ | c p.1 + ((1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ((p.1 : ℂ) - ((m - 1 : ℕ) : ℂ) / 2) =
                 c p.2 + ((1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ((p.2 : ℂ) - ((m - 1 : ℕ) : ℂ) / 2)} := by
      intro k hk
      rcases hk with ⟨i, j, hij, heq⟩
      exact Set.mem_biUnion (x := (i, j))
        (Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩) heq
    refine Set.Finite.subset ?_ hsub
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun p hp => ?_
    have hij : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have hdiff_ne : ((p.1 : ℂ) - (p.2 : ℂ)) ≠ 0 := by
      intro h
      have h1 : (p.1 : ℂ) = (p.2 : ℂ) := sub_eq_zero.mp h
      exact hij (Fin.ext (Nat.cast_injective h1))
    refine Set.Subsingleton.finite fun k₁ hk₁ k₂ hk₂ => ?_
    dsimp only [Set.mem_ofPred_eq] at hk₁ hk₂
    have h1 : (((1 / ((k₁ + 1 : ℕ) : ℝ) : ℝ) : ℂ) - ((1 / ((k₂ + 1 : ℕ) : ℝ) : ℝ) : ℂ)) *
        ((p.1 : ℂ) - (p.2 : ℂ)) = 0 := by
      linear_combination hk₁ - hk₂
    have h2 : ((1 / ((k₁ + 1 : ℕ) : ℝ) : ℝ) : ℂ) = ((1 / ((k₂ + 1 : ℕ) : ℝ) : ℝ) : ℂ) :=
      sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hdiff_ne)
    have h3 : (1 : ℝ) / ((k₁ + 1 : ℕ) : ℝ) = 1 / ((k₂ + 1 : ℕ) : ℝ) := Complex.ofReal_injective h2
    have h4 : ((k₁ + 1 : ℕ) : ℝ) = ((k₂ + 1 : ℕ) : ℝ) := by
      have := congr_arg Inv.inv h3
      simpa using this
    exact Nat.succ_injective (Nat.cast_injective h4)
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun k hk i j hij => ?_⟩
  by_contra hne
  have hmem : k ∈ bad := ⟨i, j, hne, hij⟩
  have hle := hN hmem
  omega

/-- Helper: product over a List equals Finset product over Fin L.length. -/
lemma list_prod_eq_fin_prod {R : Type*} [CommMonoid R] (L : List R) :
    L.prod = ∏ i : Fin L.length, L[i] := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.prod_cons, ih]
    symm
    exact Fin.prod_univ_succ (fun i : Fin (L.length + 1) => (a :: L)[i])

/-- Every monic degree-m polynomial over C splits into m linear factors. -/
lemma exists_roots_prod_of_monic {m : ℕ} {g : ℂ[X]} (hg_monic : g.Monic) (hg_deg : g.natDegree = m) :
    ∃ c : Fin m → ℂ, g = ∏ i : Fin m, (X - C (c i)) := by
  have hsp : g.Splits := IsAlgClosed.splits g
  have hcard : g.roots.card = m := by rw [← hg_deg]; exact hsp.natDegree_eq_card_roots.symm
  let L := g.roots.toList
  have hlen : L.length = m := by rw [Multiset.length_toList, hcard]
  refine ⟨fun i => L[i.cast hlen.symm], ?_⟩
  have hprod := hsp.eq_prod_roots_of_monic hg_monic
  conv_lhs => rw [hprod]
  have hml : g.roots = Multiset.ofList L := (Multiset.coe_toList g.roots).symm
  conv_lhs => rw [hml]
  rw [Multiset.map_coe, Multiset.prod_coe, list_prod_eq_fin_prod]
  refine Finset.prod_equiv (finCongr (by simp [hlen])) (by simp) fun i _ => ?_
  simp

/-- For every monic degree-n polynomial p over C, critPolyOfPoly n p = prod_i (X - C (p.eval (c i))). -/
lemma critPolyOfPoly_eq_prod {n : ℕ} (_hn : 2 ≤ n) {p : ℂ[X]}
    (_hm : p.Monic) (_hd : p.natDegree = n)
    {c : Fin (n - 1) → ℂ} (hg : monicDeriv n p = ∏ i : Fin (n - 1), (X - C (c i))) :
    critPolyOfPoly n p = ∏ i : Fin (n - 1), (X - C (p.eval (c i))) := by
  obtain ⟨N, hN⟩ := exists_perturbation_injective c
  let cseq : ℕ → Fin (n - 1) → ℂ := fun k i =>
    c i + ((1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ((i : ℂ) - ((n - 1 - 1 : ℕ) : ℂ) / 2)
  let gseq : ℕ → ℂ[X] := fun k => ∏ i : Fin (n - 1), (X - C (cseq k i))
  have htend_c : ∀ i : Fin (n - 1), Filter.Tendsto (fun k : ℕ => cseq k i) Filter.atTop (nhds (c i)) := by
    intro i
    have h0 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa [Nat.cast_add, Nat.cast_one] using h
    have h1 : Filter.Tendsto (fun k : ℕ => ((1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ)) Filter.atTop (nhds 0) := by
      have h := (Complex.continuous_ofReal.tendsto 0).comp h0
      simpa [Function.comp_def] using h
    simpa [cseq] using tendsto_const_nhds.add (h1.mul tendsto_const_nhds)
  have heq_ev : ∀ k ≥ N,
      (aeval (companion (n - 1) (gseq k)) p).charpoly =
        ∏ i : Fin (n - 1), (X - C (p.eval (cseq k i))) := by
    intro k hk
    have hmon : (gseq k).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
    have hdeg : (gseq k).natDegree = n - 1 := by
      rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
      simp
    have hroot : ∀ i : Fin (n - 1), (gseq k).eval (cseq k i) = 0 := by
      intro i
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have hV : IsUnit (vandermonde (cseq k)).det :=
      isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr (hN k hk))
    exact charpoly_aeval_companion_of_isUnit_vandermonde (cseq k) (gseq k) hmon hdeg hroot hV p
  apply Polynomial.ext
  intro r
  have hLHS : Filter.Tendsto (fun k => ((aeval (companion (n - 1) (gseq k)) p).charpoly).coeff r)
      Filter.atTop (nhds ((critPolyOfPoly n p).coeff r)) := by
    have hcont : Continuous (fun v : Fin (n - 1) → ℂ =>
        ((aeval (companion (n - 1) (∏ i : Fin (n - 1), (X - C (v i)))) p).charpoly).coeff r) := by
      refine (contDiff_charpoly_coeff (m := n - 1) ?_ r).continuous
      refine contDiff_aeval_entry ?_ (fun _ => contDiff_const) (fun _ => le_rfl)
      intro i j
      simp only [companion, of_apply]
      split_ifs
      · refine (contDiff_coeff_prod Finset.univ (fun l _ s => ?_) i).neg
        simp_rw [coeff_sub, coeff_X, coeff_C]
        exact contDiff_const.sub
          (by split_ifs <;> [exact contDiff_apply ℂ ℂ l; exact contDiff_const])
      · exact contDiff_const
      · exact contDiff_const
    have htc : Filter.Tendsto cseq Filter.atTop (nhds c) := tendsto_pi_nhds.mpr htend_c
    have hlim := (hcont.tendsto c).comp htc
    have hval : ((aeval (companion (n - 1) (∏ i : Fin (n - 1), (X - C (c i)))) p).charpoly).coeff r =
        (critPolyOfPoly n p).coeff r := by
      unfold critPolyOfPoly
      rw [← hg]
    rwa [hval] at hlim
  have hRHS : Filter.Tendsto (fun k => (∏ i : Fin (n - 1), (X - C (p.eval (cseq k i)))).coeff r)
      Filter.atTop (nhds ((∏ i : Fin (n - 1), (X - C (p.eval (c i)))).coeff r)) := by
    have hp_cd_all : ∀ q : ℂ[X], ContDiff ℂ 1 (fun z : ℂ => q.eval z) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ => simp_rw [eval_add]; exact ih₁.add ih₂
      | monomial k a => simp_rw [eval_monomial]; exact contDiff_const.mul (contDiff_id.pow k)
    have hcont : Continuous (fun v : Fin (n - 1) → ℂ =>
        (∏ i : Fin (n - 1), (X - C (p.eval (v i)))).coeff r) := by
      refine (contDiff_coeff_prod Finset.univ (fun l _ s => ?_) r).continuous
      simp_rw [coeff_sub, coeff_X, coeff_C]
      refine contDiff_const.sub ?_
      split_ifs
      · exact (hp_cd_all p).comp (contDiff_apply ℂ ℂ l)
      · exact contDiff_const
    exact (hcont.tendsto c).comp (tendsto_pi_nhds.mpr htend_c)
  have hLHS' : Filter.Tendsto (fun k => (∏ i : Fin (n - 1), (X - C (p.eval (cseq k i)))).coeff r)
      Filter.atTop (nhds ((critPolyOfPoly n p).coeff r)) := by
    refine hLHS.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N] with k hk
    rw [heq_ev k hk]
  exact tendsto_nhds_unique hLHS' hRHS

/-- RHS polynomial of the critical-value PDE: -X^2 * C' + (m * X - C.coeff (m - 1)) * C. -/
noncomputable def critRHS (m : ℕ) (P : ℂ[X]) : ℂ[X] :=
  -(X ^ 2 * derivative P) + (C (m : ℂ) * X - C (P.coeff (m - 1))) * P

lemma prod_X_sub_C_coeff_sub_one {ι : Type*} (s : Finset ι) (v : ι → ℂ) (hs : 1 ≤ s.card) :
    (∏ i ∈ s, (X - C (v i))).coeff (s.card - 1) = -∑ i ∈ s, v i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    simp only [Nat.add_sub_cancel]
    by_cases hs0 : s = ∅
    · subst hs0
      simp
    · have hs1 : 1 ≤ s.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hs0)
      have hmon : (∏ i ∈ s, (X - C (v i))).Monic :=
        monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
      have hdeg : (∏ i ∈ s, (X - C (v i))).natDegree = s.card := by
        rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
        simp
      rw [sub_mul, coeff_sub, coeff_C_mul]
      have hX : (X * ∏ i ∈ s, (X - C (v i))).coeff s.card =
          (∏ i ∈ s, (X - C (v i))).coeff (s.card - 1) := by
        conv_lhs => rw [show s.card = (s.card - 1) + 1 by omega]
        rw [coeff_X_mul]
      have hc1 : (∏ i ∈ s, (X - C (v i))).coeff s.card = 1 := by
        rw [← hdeg]; exact hmon.coeff_natDegree
      rw [hX, ih hs1, hc1, mul_one]
      ring

lemma prod_dual_sq_eq {ι : Type*} (s : Finset ι) (v : ι → ℂ) :
    ∏ i ∈ s, (X - C (inl (v i) + inr ((v i) ^ 2))) =
      (∏ i ∈ s, (X - C (v i))).map (inlHom ℂ ℂ) +
      C (eps : DualNumber ℂ) *
        (-(X ^ 2 * derivative (∏ i ∈ s, (X - C (v i)))) +
          (C (s.card : ℂ) * X + C (∑ i ∈ s, v i)) * (∏ i ∈ s, (X - C (v i)))).map
            (inlHom ℂ ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
      Finset.card_insert_of_notMem ha, ih]
    set P : ℂ[X] := ∏ i ∈ s, (X - C (v i))
    set S : ℂ := ∑ i ∈ s, v i
    set R : ℂ[X] := -(X ^ 2 * derivative P) + (C (s.card : ℂ) * X + C S) * P
    have hlin : X - C (inl (v a) + inr ((v a) ^ 2)) =
        (X - C (v a)).map (inlHom ℂ ℂ) -
          C (eps : DualNumber ℂ) * (C ((v a) ^ 2)).map (inlHom ℂ ℂ) := by
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, inlHom_apply, C_add, ← C_mul]
      have hinr : inr ((v a) ^ 2) = (eps : DualNumber ℂ) * inl ((v a) ^ 2) := by
        ext <;> simp
      rw [hinr]
      ring
    have heps2 : (C (eps : DualNumber ℂ)) * C (eps : DualNumber ℂ) = 0 := by
      rw [← C_mul]
      have : (eps : DualNumber ℂ) * eps = 0 := by ext <;> simp
      rw [this, map_zero]
    rw [hlin]
    set A : (DualNumber ℂ)[X] := (X - C (v a)).map (inlHom ℂ ℂ)
    set B : (DualNumber ℂ)[X] := (C ((v a) ^ 2)).map (inlHom ℂ ℂ)
    set E : (DualNumber ℂ)[X] := C (eps : DualNumber ℂ)
    set P' : (DualNumber ℂ)[X] := P.map (inlHom ℂ ℂ)
    set R' : (DualNumber ℂ)[X] := R.map (inlHom ℂ ℂ)
    have hexpand : (A - E * B) * (P' + E * R') =
        ((X - C (v a)) * P).map (inlHom ℂ ℂ) +
          E * ((X - C (v a)) * R - C ((v a) ^ 2) * P).map (inlHom ℂ ℂ) := by
      have h1 : (A - E * B) * (P' + E * R') = A * P' + E * (A * R' - B * P') - (E * E) * (B * R') := by
        rw [sub_mul, mul_add, mul_add, mul_sub]
        have h2 : E * B * (E * R') = (E * E) * (B * R') := by
          rw [mul_assoc, mul_left_comm B E, ← mul_assoc]
        have h3 : A * (E * R') = E * (A * R') := by rw [← mul_assoc, mul_comm A E, mul_assoc]
        have h4 : E * B * P' = E * (B * P') := by rw [mul_assoc]
        rw [h2, h3, h4]
        abel
      rw [h1, heps2, zero_mul, sub_zero]
      simp only [A, B, P', R', Polynomial.map_mul, Polynomial.map_sub]
    rw [hexpand]
    congr 2
    apply congr_arg (Polynomial.map (inlHom ℂ ℂ))
    have hderiv : derivative ((X - C (v a)) * P) = P + (X - C (v a)) * derivative P := by
      rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
    rw [hderiv]
    simp only [R, Nat.cast_add, Nat.cast_one, map_add, map_one, map_pow]
    ring

/-- Dual-number algebraic identity at a polynomial with distinct critical points. -/
lemma dual_critPoly_eq_of_distinct_crit {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ)
    {c : Fin (n - 1) → ℂ} (hc_inj : Function.Injective c)
    (hg : monicDeriv n (polyOf a) = ∏ i : Fin (n - 1), (X - C (c i))) :
    let p := polyOf a
    let R := p ^ 2 % derivative p
    let pd : (DualNumber ℂ)[X] := p.map (inlHom ℂ ℂ) + C eps * R.map (inlHom ℂ ℂ)
    let gd : (DualNumber ℂ)[X] :=
      (monicDeriv n p).map (inlHom ℂ ℂ) + C eps * (monicDeriv n R).map (inlHom ℂ ℂ)
    ∀ k : ℕ, (((aeval (companion (n - 1) gd) pd).charpoly).coeff k).snd =
      (critRHS (n - 1) (critPoly a)).coeff k := by
  intro p R pd gd k
  set g := monicDeriv n p
  have hg_mon : g.Monic := monic_monicDeriv hn (monic_polyOf hn a) (natDegree_polyOf hn a)
  have hg_deg : g.natDegree = n - 1 := natDegree_monicDeriv hn (monic_polyOf hn a) (natDegree_polyOf hn a)
  have hR_eq : R = p ^ 2 %ₘ g := by
    dsimp only [R, g, p]
    rw [Polynomial.mod_def, ← monicDeriv_eq_mul_inv_leadingCoeff hn (monic_polyOf hn a) (natDegree_polyOf hn a)]
  have hR_deg : R.natDegree < n - 1 := by
    rw [hR_eq]
    by_cases hrem : p ^ 2 %ₘ g = 0
    · rw [hrem, natDegree_zero]; omega
    · have hlt : (p ^ 2 %ₘ g).degree < g.degree := degree_modByMonic_lt (p ^ 2) hg_mon
      rw [← hg_deg]
      exact (natDegree_lt_iff_degree_lt hrem).mpr (by rwa [← degree_eq_natDegree hg_mon.ne_zero])
  have hgd_deg_R : (monicDeriv n R).natDegree < n - 1 := by
    have h1 : (monicDeriv n R).natDegree ≤ (derivative R).natDegree := by
      rw [monicDeriv]; exact natDegree_C_mul_le _ _
    have h2 : (derivative R).natDegree ≤ R.natDegree - 1 := natDegree_derivative_le R
    omega
  have hinj : Function.Injective (inlHom ℂ ℂ) := TrivSqZeroExt.inl_injective
  have hgd_mon : gd.Monic := by
    have hgm : (g.map (inlHom ℂ ℂ)).natDegree = n - 1 := by
      rw [natDegree_map_eq_of_injective hinj _, hg_deg]
    have hlt : (C (eps : DualNumber ℂ) * (monicDeriv n R).map (inlHom ℂ ℂ)).natDegree <
        (g.map (inlHom ℂ ℂ)).natDegree := by
      rw [hgm]
      calc (C (eps : DualNumber ℂ) * (monicDeriv n R).map (inlHom ℂ ℂ)).natDegree
          ≤ ((monicDeriv n R).map (inlHom ℂ ℂ)).natDegree := natDegree_C_mul_le _ _
        _ = (monicDeriv n R).natDegree := natDegree_map_eq_of_injective hinj _
        _ < n - 1 := hgd_deg_R
    exact (hg_mon.map (inlHom ℂ ℂ)).add_of_left (degree_lt_degree hlt)
  have hgd_deg : gd.natDegree = n - 1 := by
    have hgm : (g.map (inlHom ℂ ℂ)).natDegree = n - 1 := by
      rw [natDegree_map_eq_of_injective hinj _, hg_deg]
    have hlt : (C (eps : DualNumber ℂ) * (monicDeriv n R).map (inlHom ℂ ℂ)).natDegree <
        (g.map (inlHom ℂ ℂ)).natDegree := by
      rw [hgm]
      calc (C (eps : DualNumber ℂ) * (monicDeriv n R).map (inlHom ℂ ℂ)).natDegree
          ≤ ((monicDeriv n R).map (inlHom ℂ ℂ)).natDegree := natDegree_C_mul_le _ _
        _ = (monicDeriv n R).natDegree := natDegree_map_eq_of_injective hinj _
        _ < n - 1 := hgd_deg_R
    dsimp only [gd]
    rw [natDegree_add_eq_left_of_natDegree_lt hlt, hgm]
  have hg_root : ∀ i : Fin (n - 1), g.eval (c i) = 0 := by
    intro i; rw [show g = ∏ j : Fin (n - 1), (X - C (c j)) from hg, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hg_deriv_ne : ∀ i : Fin (n - 1), g.derivative.eval (c i) ≠ 0 := by
    intro i
    rw [show g = ∏ j : Fin (n - 1), (X - C (c j)) from hg, derivative_prod_finset, eval_finsetSum]
    rw [Finset.sum_eq_single i]
    · simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, eval_prod]
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp only [eval_sub, eval_X, eval_C]
      exact sub_ne_zero.mpr (fun h => hji (hc_inj h.symm))
    · intro j _ hji
      rw [eval_mul, eval_prod]
      have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩
      have hz : ∏ l ∈ Finset.univ.erase j, (X - C (c l)).eval (c i) = 0 :=
        Finset.prod_eq_zero hi_mem (by simp)
      rw [hz, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  let δ : Fin (n - 1) → ℂ := fun i => -((monicDeriv n R).eval (c i) / g.derivative.eval (c i))
  let cd : Fin (n - 1) → DualNumber ℂ := fun i => inl (c i) + inr (δ i)
  have hgd_root : ∀ i : Fin (n - 1), gd.eval (cd i) = 0 := by
    intro i
    dsimp only [gd, cd]
    rw [eval_add, eval_map_inl_add_inr, eval_eps_mul_map_inl, hg_root i]
    ext
    · simp
    · simp only [snd_add, snd_inl, snd_inr, zero_add, δ, snd_zero]
      rw [neg_mul, div_mul_cancel₀ _ (hg_deriv_ne i), neg_add_cancel]
  have hV_unit : IsUnit (vandermonde cd).det := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    have hfst : fst (vandermonde cd).det = (vandermonde c).det := by
      have hmap : (vandermonde cd).map (TrivSqZeroExt.fstHom ℂ ℂ ℂ) = vandermonde c := by
        ext i j
        simp only [Matrix.map_apply, vandermonde_apply, map_pow, fstHom_apply, cd,
          fst_add, fst_inl, fst_inr, add_zero]
      rw [← hmap]
      exact AlgHom.map_det (TrivSqZeroExt.fstHom ℂ ℂ ℂ) (vandermonde cd)
    rw [hfst]
    exact isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hc_inj)
  have hchar := charpoly_aeval_companion_of_isUnit_vandermonde cd gd hgd_mon hgd_deg hgd_root hV_unit pd
  have hp_eval : ∀ i : Fin (n - 1), pd.eval (cd i) = inl (p.eval (c i)) + inr ((p.eval (c i)) ^ 2) := by
    intro i
    dsimp only [pd, cd]
    rw [eval_add, eval_map_inl_add_inr, eval_eps_mul_map_inl]
    have hp'_zero : p.derivative.eval (c i) = 0 := by
      have h1 := hg_root i
      dsimp only [g, monicDeriv] at h1
      rw [eval_mul, eval_C] at h1
      exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
    have hR_eval : R.eval (c i) = (p.eval (c i)) ^ 2 := by
      have hdiv := modByMonic_add_div (p ^ 2) g
      have he := congr_arg (eval (c i)) hdiv
      rw [eval_add, eval_mul, hg_root i, zero_mul, add_zero, eval_pow] at he
      rw [hR_eq, he]
    rw [hp'_zero, mul_zero, hR_eval]
    ext <;> simp
  simp_rw [hp_eval] at hchar
  rw [hchar, prod_dual_sq_eq]
  have hcp : critPoly a = ∏ i : Fin (n - 1), (X - C (p.eval (c i))) :=
    critPolyOfPoly_eq_prod hn (monic_polyOf hn a) (natDegree_polyOf hn a) hg
  rw [hcp]
  have hcoeff_m1 : (∏ i : Fin (n - 1), (X - C (p.eval (c i)))).coeff (n - 1 - 1) =
      -∑ i : Fin (n - 1), p.eval (c i) := by
    have := prod_X_sub_C_coeff_sub_one Finset.univ (fun i : Fin (n - 1) => p.eval (c i)) (by simp; omega)
    simpa using this
  rw [coeff_add, coeff_map, coeff_C_mul, coeff_map]
  simp only [inlHom_apply, snd_add, snd_inl, zero_add, DualNumber.snd_mul, fst_eps, snd_eps,
    zero_mul, one_mul, fst_inl, Finset.card_univ, Fintype.card_fin]
  simp only [critRHS, hcoeff_m1, map_neg, sub_neg_eq_add]

/-- Extend the fderiv identity to all centered monic polynomials by density. -/
lemma fderiv_critPoly_remCoeffs {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) (k : ℕ) :
    fderiv ℂ (fun x : Fin (n - 1) → ℂ => (critPoly x).coeff k) a (remCoeffs a) =
      (critRHS (n - 1) (critPoly a)).coeff k := by
  obtain ⟨c, hc⟩ := exists_roots_prod_of_monic
    (monic_monicDeriv hn (monic_polyOf hn a) (natDegree_polyOf hn a))
    (natDegree_monicDeriv hn (monic_polyOf hn a) (natDegree_polyOf hn a))
  obtain ⟨N, hN⟩ := exists_perturbation_injective c
  let cseq : ℕ → Fin (n - 1) → ℂ := fun j i =>
    c i + ((1 / ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ((i : ℂ) - ((n - 1 - 1 : ℕ) : ℂ) / 2)
  let gseq : ℕ → ℂ[X] := fun j => ∏ i : Fin (n - 1), (X - C (cseq j i))
  let aseq : ℕ → Fin (n - 1) → ℂ := fun j r =>
    if (r : ℕ) = 0 then a ⟨0, by omega⟩
    else (n : ℂ) / ((r : ℕ) : ℂ) * (gseq j).coeff ((r : ℕ) - 1)
  have hsum_zero : ∑ i : Fin (n - 1), ((i : ℂ) - ((n - 1 - 1 : ℕ) : ℂ) / 2) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_nat : (∑ i : Fin (n - 1), (i : ℂ)) = ((n - 1 : ℕ) : ℂ) * ((n - 1 - 1 : ℕ) : ℂ) / 2 := by
      have h := Finset.sum_range_id (n - 1)
      have h2 : 2 * (∑ i ∈ Finset.range (n - 1), i) = (n - 1) * (n - 1 - 1) := by
        rw [h, Nat.mul_div_cancel' (Nat.even_mul_pred_self (n - 1)).two_dvd]
      have h3 : (2 : ℂ) * (∑ i : Fin (n - 1), (i : ℂ)) = ((n - 1 : ℕ) : ℂ) * ((n - 1 - 1 : ℕ) : ℂ) := by
        rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℂ))]
        have h2c : ((2 * ∑ i ∈ Finset.range (n - 1), i : ℕ) : ℂ) = (((n - 1) * (n - 1 - 1) : ℕ) : ℂ) :=
          congr_arg Nat.cast h2
        push_cast at h2c
        exact h2c
      linear_combination h3 / 2
    rw [hsum_nat]
    ring
  have hsum_c : ∑ i : Fin (n - 1), c i = 0 := by
    have h1 := prod_X_sub_C_coeff_sub_one Finset.univ c (by simp; omega)
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    rw [← hc, coeff_monicDeriv, Nat.sub_add_cancel (by omega : 1 ≤ n - 1)] at h1
    have h2 : (polyOf a).coeff (n - 1) = 0 := coeff_sub_one_polyOf hn a
    rw [h2, zero_mul, mul_zero] at h1
    exact neg_eq_zero.mp h1.symm
  have hgseq_m1 : ∀ j, (gseq j).coeff (n - 1 - 1) = 0 := by
    intro j
    have h1 := prod_X_sub_C_coeff_sub_one Finset.univ (cseq j) (by simp; omega)
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    rw [h1]
    have hsum : ∑ i : Fin (n - 1), cseq j i = 0 := by
      simp only [cseq, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_c, hsum_zero, mul_zero, add_zero]
    rw [hsum, neg_zero]
  have hmd_aseq : ∀ j, monicDeriv n (polyOf (aseq j)) = gseq j := by
    intro j
    have hg_mon : (gseq j).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
    have hg_deg : (gseq j).natDegree = n - 1 := by
      rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
      simp
    apply Polynomial.ext
    intro r
    rw [coeff_monicDeriv, coeff_polyOf hn]
    by_cases hr : r + 1 = n
    · have hrm : r = n - 1 := by omega
      subst hrm
      have h1 : (n - 1 + 1 : ℕ) = n := by omega
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [h1, ite_true, one_mul, inv_mul_cancel₀ hn0]
      rw [← hg_deg, hg_mon.coeff_natDegree]
    · by_cases hr1 : r + 1 < n - 1
      · simp only [hr, hr1, dite_true, ite_false, aseq]
        have hne0 : r + 1 ≠ 0 := Nat.succ_ne_zero r
        simp only [hne0, ite_false, Nat.add_sub_cancel]
        have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hr0 : ((r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hne0
        field_simp
      · by_cases hrm1 : r = n - 1 - 1
        · subst hrm1
          simp only [hr, hr1, dite_false, ite_false, zero_mul, mul_zero]
          exact (hgseq_m1 j).symm
        · have hgt : (gseq j).natDegree < r := by omega
          simp only [hr, hr1, dite_false, ite_false, zero_mul, mul_zero]
          exact (coeff_eq_zero_of_natDegree_lt hgt).symm
  have htend_c : ∀ i : Fin (n - 1), Filter.Tendsto (fun j : ℕ => cseq j i) Filter.atTop (nhds (c i)) := by
    intro i
    have h0 : Filter.Tendsto (fun j : ℕ => (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa [Nat.cast_add, Nat.cast_one] using h
    have h1 : Filter.Tendsto (fun j : ℕ => ((1 / ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ)) Filter.atTop (nhds 0) := by
      have h := (Complex.continuous_ofReal.tendsto 0).comp h0
      simpa [Function.comp_def] using h
    simpa [cseq] using tendsto_const_nhds.add (h1.mul tendsto_const_nhds)
  have htend_g : ∀ r : ℕ, Filter.Tendsto (fun j : ℕ => (gseq j).coeff r) Filter.atTop
      (nhds ((monicDeriv n (polyOf a)).coeff r)) := by
    intro r
    have hcont : Continuous (fun v : Fin (n - 1) → ℂ => (∏ i : Fin (n - 1), (X - C (v i))).coeff r) := by
      refine (contDiff_coeff_prod Finset.univ (fun l _ s => ?_) r).continuous
      simp_rw [coeff_sub, coeff_X, coeff_C]
      exact contDiff_const.sub
        (by split_ifs <;> [exact contDiff_apply ℂ ℂ l; exact contDiff_const])
    have hlim := (hcont.tendsto c).comp (tendsto_pi_nhds.mpr htend_c)
    rwa [← hc] at hlim
  have htend_a : Filter.Tendsto aseq Filter.atTop (nhds a) := by
    rw [tendsto_pi_nhds]
    intro r
    by_cases hr0 : (r : ℕ) = 0
    · have hr' : r = ⟨0, by omega⟩ := Fin.ext hr0
      rw [hr']
      simp only [aseq, ite_true]
      exact tendsto_const_nhds
    · simp only [aseq, hr0, ite_false]
      have hlim := (tendsto_const_nhds (x := (n : ℂ) / ((r : ℕ) : ℂ))).mul (htend_g ((r : ℕ) - 1))
      have hval : (n : ℂ) / ((r : ℕ) : ℂ) * (monicDeriv n (polyOf a)).coeff ((r : ℕ) - 1) = a r := by
        rw [coeff_monicDeriv, Nat.sub_add_cancel (by omega : 1 ≤ (r : ℕ)), coeff_polyOf hn]
        have h1 : (r : ℕ) ≠ n := by omega
        simp only [h1, ite_false, r.isLt, dite_true, Fin.eta]
        have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hr0' : ((r : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr0
        field_simp
      rwa [hval] at hlim
  have hLHS_eq : ∀ b : Fin (n - 1) → ℂ,
      let pb := polyOf b
      let Rb := pb ^ 2 % derivative pb
      let pbd : (DualNumber ℂ)[X] := pb.map (inlHom ℂ ℂ) + C eps * Rb.map (inlHom ℂ ℂ)
      let gbd : (DualNumber ℂ)[X] :=
        (monicDeriv n pb).map (inlHom ℂ ℂ) + C eps * (monicDeriv n Rb).map (inlHom ℂ ℂ)
      (((aeval (companion (n - 1) gbd) pbd).charpoly).coeff k).snd =
        fderiv ℂ (fun x : Fin (n - 1) → ℂ => (critPoly x).coeff k) b (remCoeffs b) := by
    intro b pb Rb pbd gbd
    have hinj : Function.Injective (inlHom ℂ ℂ) := TrivSqZeroExt.inl_injective
    have hR_deg : Rb.natDegree < n - 1 := by
      have hR_eq : Rb = pb ^ 2 %ₘ monicDeriv n pb := by
        dsimp only [Rb, pb]
        rw [Polynomial.mod_def, ← monicDeriv_eq_mul_inv_leadingCoeff hn (monic_polyOf hn b) (natDegree_polyOf hn b)]
      rw [hR_eq]
      by_cases hrem : pb ^ 2 %ₘ monicDeriv n pb = 0
      · rw [hrem, natDegree_zero]; omega
      · have hmon := monic_monicDeriv hn (monic_polyOf hn b) (natDegree_polyOf hn b)
        have hdeg := natDegree_monicDeriv hn (monic_polyOf hn b) (natDegree_polyOf hn b)
        have hlt : (pb ^ 2 %ₘ monicDeriv n pb).degree < (monicDeriv n pb).degree :=
          degree_modByMonic_lt (pb ^ 2) hmon
        rw [← hdeg]
        exact (natDegree_lt_iff_degree_lt hrem).mpr (by rwa [← degree_eq_natDegree hmon.ne_zero])
    have hRb_eq : ∀ r : ℕ, Rb.coeff r = if h : r < n - 1 then remCoeffs b ⟨r, h⟩ else 0 := by
      intro r
      split_ifs with h
      · rfl
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
    have hlift_p : ∀ r : ℕ,
        IsDualLift (fun t : ℝ => (polyOf (b + (t : ℂ) • remCoeffs b)).coeff r) (pbd.coeff r) := by
      intro r
      dsimp only [pbd, pb]
      rw [coeff_add, coeff_map, coeff_C_mul, coeff_map, inlHom_apply, hRb_eq, coeff_polyOf hn]
      simp_rw [coeff_polyOf hn]
      by_cases h1 : r = n
      · have h2' : ¬ n < n - 1 := by omega
        simp only [h1, ite_true, h2', dite_false, map_zero, mul_zero, add_zero]
        exact isDualLift_const 1
      · by_cases h2 : r < n - 1
        · simp only [h1, ite_false, h2, dite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            inlHom_apply]
          have heq : inl (b ⟨r, h2⟩) + eps * inl (remCoeffs b ⟨r, h2⟩) =
              inl (b ⟨r, h2⟩) + inr (remCoeffs b ⟨r, h2⟩) := by
            ext <;> simp
          rw [heq]
          exact isDualLift_affine (b ⟨r, h2⟩) (remCoeffs b ⟨r, h2⟩)
        · simp only [h1, ite_false, h2, dite_false, map_zero, mul_zero, add_zero]
          exact isDualLift_const 0
    have hlift_comp : ∀ i j : Fin (n - 1),
        IsDualLift (fun t : ℝ => companion (n - 1) (monicDeriv n (polyOf (b + (t : ℂ) • remCoeffs b))) i j)
          (companion (n - 1) gbd i j) := by
      intro i j
      simp only [companion, of_apply]
      split_ifs
      · refine isDualLift_neg ?_
        dsimp only [gbd, pb]
        rw [coeff_add, coeff_map, coeff_C_mul, coeff_map]
        simp_rw [coeff_monicDeriv]
        have hmul := isDualLift_mul (isDualLift_const (n : ℂ)⁻¹)
          (isDualLift_mul (hlift_p ((i : ℕ) + 1)) (isDualLift_const (((i : ℕ) + 1 : ℕ) : ℂ)))
        have heq : inl (n : ℂ)⁻¹ * (pbd.coeff ((i : ℕ) + 1) * inl (((i : ℕ) + 1 : ℕ) : ℂ)) =
            inlHom ℂ ℂ ((n : ℂ)⁻¹ * ((polyOf b).coeff ((i : ℕ) + 1) * (((i : ℕ) + 1 : ℕ) : ℂ))) +
            eps * inlHom ℂ ℂ ((n : ℂ)⁻¹ * (Rb.coeff ((i : ℕ) + 1) * (((i : ℕ) + 1 : ℕ) : ℂ))) := by
          dsimp only [pbd, pb]
          rw [coeff_add, coeff_map, coeff_C_mul, coeff_map]
          ext <;> simp [inlHom_apply]
        rwa [heq] at hmul
      · exact isDualLift_const 1
      · exact isDualLift_const 0
    have hpbd_deg : pbd.natDegree ≤ n := by
      calc pbd.natDegree
          ≤ max (pb.map (inlHom ℂ ℂ)).natDegree
              (C (eps : DualNumber ℂ) * Rb.map (inlHom ℂ ℂ)).natDegree := natDegree_add_le _ _
        _ ≤ n := by
            apply max_le
            · rw [natDegree_map_eq_of_injective hinj _, natDegree_polyOf hn b]
            · calc (C (eps : DualNumber ℂ) * Rb.map (inlHom ℂ ℂ)).natDegree
                  ≤ (Rb.map (inlHom ℂ ℂ)).natDegree := natDegree_C_mul_le _ _
                _ = Rb.natDegree := natDegree_map_eq_of_injective hinj _
                _ ≤ n := by omega
    have hlift_cp := isDualLift_charpoly
      (isDualLift_aeval hlift_comp hlift_p (fun t => le_of_eq (natDegree_polyOf hn _)) hpbd_deg) k
    have hderiv_line : HasDerivAt (fun t : ℝ => (critPoly (b + (t : ℂ) • remCoeffs b)).coeff k)
        (((aeval (companion (n - 1) gbd) pbd).charpoly).coeff k).snd 0 := hlift_cp.2
    have hfderiv : HasDerivAt (fun t : ℝ => (critPoly (b + (t : ℂ) • remCoeffs b)).coeff k)
        (fderiv ℂ (fun x : Fin (n - 1) → ℂ => (critPoly x).coeff k) b (remCoeffs b)) 0 := by
      have hfd := ((differentiable_critPoly_coeff hn k b).hasFDerivAt).restrictScalars ℝ
      have hline : HasDerivAt (fun t : ℝ => b + (t : ℂ) • remCoeffs b) (remCoeffs b) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
        have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) • remCoeffs b) ((1 : ℂ) • remCoeffs b) 0 :=
          h1.smul_const (remCoeffs b)
        simpa [one_smul] using h2.const_add b
      have hb0 : b + ((0 : ℝ) : ℂ) • remCoeffs b = b := by simp
      rw [← hb0] at hfd
      have hcomp := hfd.comp_hasDerivAt 0 hline
      rw [hb0] at hcomp
      exact hcomp
    exact hderiv_line.unique hfderiv
  have hcont_LHS : Continuous (fun b : Fin (n - 1) → ℂ =>
      fderiv ℂ (fun x : Fin (n - 1) → ℂ => (critPoly x).coeff k) b (remCoeffs b)) := by
    have hdiff_cp : ContDiff ℂ 1 (fun x : Fin (n - 1) → ℂ => (critPoly x).coeff k) :=
      contDiff_critPoly_coeff hn k
    have hcont_fd : Continuous (fun b : Fin (n - 1) → ℂ =>
        fderiv ℂ (fun x : Fin (n - 1) → ℂ => (critPoly x).coeff k) b) :=
      hdiff_cp.continuous_fderiv (by simp)
    exact Continuous.clm_apply hcont_fd (differentiable_remCoeffs hn).continuous
  have hcont_RHS : Continuous (fun b : Fin (n - 1) → ℂ => (critRHS (n - 1) (critPoly b)).coeff k) := by
    have h1 : ∀ r, Continuous (fun b : Fin (n - 1) → ℂ => (critPoly b).coeff r) :=
      fun r => (differentiable_critPoly_coeff hn r).continuous
    have hRHS_eq : (fun b : Fin (n - 1) → ℂ => (critRHS (n - 1) (critPoly b)).coeff k) =
        fun b =>
          -((X ^ 2 * derivative (critPoly b)).coeff k) +
          ((C ((n - 1 : ℕ) : ℂ) * X - C ((critPoly b).coeff (n - 1 - 1))) * critPoly b).coeff k := by
      ext b; simp [critRHS]
    rw [hRHS_eq]
    have hder : ∀ r, Continuous (fun b : Fin (n - 1) → ℂ => (derivative (critPoly b)).coeff r) := by
      intro r; simp_rw [coeff_derivative]; exact (h1 (r + 1)).mul continuous_const
    have hmul : ∀ {p q : (Fin (n - 1) → ℂ) → ℂ[X]},
        (∀ r, Continuous (fun b => (p b).coeff r)) →
        (∀ r, Continuous (fun b => (q b).coeff r)) →
        ∀ r, Continuous (fun b => (p b * q b).coeff r) := by
      intro p q hp hq r
      simp_rw [coeff_mul]
      exact continuous_finsetSum _ fun ij _ => (hp ij.1).mul (hq ij.2)
    refine (hmul (fun _ => continuous_const) hder k).neg.add (hmul (fun r => ?_) h1 k)
    simp_rw [coeff_sub, coeff_C_mul, coeff_X, coeff_C]
    exact continuous_const.sub (by split_ifs <;> [exact h1 (n - 1 - 1); exact continuous_const])
  have hLimL := (hcont_LHS.tendsto a).comp htend_a
  have hLimR := (hcont_RHS.tendsto a).comp htend_a
  have hLimL' : Filter.Tendsto (fun j => (critRHS (n - 1) (critPoly (aseq j))).coeff k)
      Filter.atTop (nhds (fderiv ℂ (fun x => (critPoly x).coeff k) a (remCoeffs a))) := by
    refine hLimL.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N] with j hj
    dsimp only [Function.comp_def]
    rw [← hLHS_eq (aseq j)]
    exact dual_critPoly_eq_of_distinct_crit hn (aseq j) (hN j hj) (hmd_aseq j) k
  exact tendsto_nhds_unique hLimL' hLimR

/-- Along any curve solving γ' = i * τ * remCoeffs(γ), critPoly(γ) solves the critical-value PDE. -/
lemma hasDerivWithinAt_critPoly_of_ode {n : ℕ} (hn : 2 ≤ n) (τ : ℝ)
    {γ : ℝ → Fin (n - 1) → ℂ} {S : Set ℝ} {s : ℝ}
    (hγ : HasDerivWithinAt γ (fun j => Complex.I * (τ : ℂ) * remCoeffs (γ s) j) S s) (k : ℕ) :
    HasDerivWithinAt (fun t => (critPoly (γ t)).coeff k)
      (Complex.I * (τ : ℂ) * (critRHS (n - 1) (critPoly (γ s))).coeff k) S s := by
  have hfd := ((differentiable_critPoly_coeff hn k (γ s)).hasFDerivAt).restrictScalars ℝ
  have hcomp := hfd.comp_hasDerivWithinAt s hγ
  have hval : (fderiv ℂ (fun x : Fin (n - 1) → ℂ => (critPoly x).coeff k) (γ s)).restrictScalars ℝ
      (fun j => Complex.I * (τ : ℂ) * remCoeffs (γ s) j) =
      Complex.I * (τ : ℂ) * (critRHS (n - 1) (critPoly (γ s))).coeff k := by
    change fderiv ℂ (fun x : Fin (n - 1) → ℂ => (critPoly x).coeff k) (γ s)
      ((Complex.I * (τ : ℂ)) • remCoeffs (γ s)) = _
    rw [map_smul, smul_eq_mul, fderiv_critPoly_remCoeffs hn (γ s) k]
  rw [hval] at hcomp
  exact hcomp

end CriticalPolyAndDualIdentity

section CriticalCompactness

lemma rootMultiplicity_derivative_of_pos {p : ℂ[X]} (hp : p ≠ 0) {ξ : ℂ}
    (hpos : 1 ≤ p.rootMultiplicity ξ) :
    p.derivative.rootMultiplicity ξ = p.rootMultiplicity ξ - 1 := by
  set k := p.rootMultiplicity ξ
  obtain ⟨q, hq_eq, hq_ndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp ξ
  have hq_eval : q.eval ξ ≠ 0 := by
    intro h
    exact hq_ndvd (dvd_iff_isRoot.mpr h)
  have hp' : p.derivative = (X - C ξ) ^ (k - 1) * (C (k : ℂ) * q + (X - C ξ) * q.derivative) := by
    rw [hq_eq, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
      sub_zero, mul_one]
    have hpow : (X - C ξ) ^ k = (X - C ξ) ^ (k - 1) * (X - C ξ) := by
      rw [← pow_succ, Nat.sub_add_cancel hpos]
    conv_lhs => rw [hpow]
    ring
  have hfac_eval : (C (k : ℂ) * q + (X - C ξ) * q.derivative).eval ξ ≠ 0 := by
    simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul, add_zero]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hq_eval
  have hfac_ne : C (k : ℂ) * q + (X - C ξ) * q.derivative ≠ 0 := by
    intro h; rw [h, eval_zero] at hfac_eval; exact hfac_eval rfl
  rw [hp', rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero ξ)) hfac_ne),
    rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero_iff.mpr (fun hr => absurd hr hfac_eval), add_zero]

/-- Step 1 of lem:critical-compactness: centered monic with all critical values 0 equals X^n. -/
lemma centered_monic_eq_X_pow_of_critVal_zero {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hm : p.Monic) (hd : p.natDegree = n) (hc : p.coeff (n - 1) = 0)
    (hcv : ∀ c : ℂ, p.derivative.IsRoot c → p.eval c = 0) :
    p = X ^ n := by
  have hp_ne : p ≠ 0 := hm.ne_zero
  have hp'_deg : p.derivative.natDegree = n - 1 := natDegree_derivative_of_monic hn hm hd
  have hp'_ne : p.derivative ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hp'_deg; omega
  have hsp : p.Splits := IsAlgClosed.splits p
  have hsp' : p.derivative.Splits := IsAlgClosed.splits p.derivative
  let S : Finset ℂ := p.roots.toFinset
  have hsum_p : ∑ ξ ∈ S, p.rootMultiplicity ξ = n := by
    have h1 : ∑ ξ ∈ S, Multiset.count ξ p.roots = p.roots.card :=
      Multiset.toFinset_sum_count_eq p.roots
    simp_rw [count_roots] at h1
    rw [h1, ← hd]
    exact hsp.natDegree_eq_card_roots.symm
  have hsub : p.derivative.roots.toFinset ⊆ S := by
    intro c hc'
    rw [Multiset.mem_toFinset, mem_roots hp'_ne] at hc'
    rw [Multiset.mem_toFinset, mem_roots hp_ne]
    exact hcv c hc'
  have hsum_p' : ∑ ξ ∈ S, p.derivative.rootMultiplicity ξ = n - 1 := by
    have h1 : ∑ ξ ∈ p.derivative.roots.toFinset, p.derivative.rootMultiplicity ξ = n - 1 := by
      have h0 : ∑ ξ ∈ p.derivative.roots.toFinset, Multiset.count ξ p.derivative.roots =
          p.derivative.roots.card := Multiset.toFinset_sum_count_eq p.derivative.roots
      simp_rw [count_roots] at h0
      rw [h0, ← hp'_deg]
      exact hsp'.natDegree_eq_card_roots.symm
    rw [← h1]
    apply (Finset.sum_subset hsub _).symm
    intro ξ _ hnot
    rw [Multiset.mem_toFinset, mem_roots hp'_ne] at hnot
    exact rootMultiplicity_eq_zero_iff.mpr (fun hr => absurd hr hnot)
  have hpos_S : ∀ ξ ∈ S, 1 ≤ p.rootMultiplicity ξ := by
    intro ξ hξ
    rw [Multiset.mem_toFinset, mem_roots hp_ne] at hξ
    exact Nat.pos_of_ne_zero (fun h => hp_ne (rootMultiplicity_eq_zero_iff.mp h hξ))
  have hsum_sub : ∑ ξ ∈ S, p.derivative.rootMultiplicity ξ + S.card = ∑ ξ ∈ S, p.rootMultiplicity ξ := by
    have hcongr : ∑ ξ ∈ S, p.derivative.rootMultiplicity ξ = ∑ ξ ∈ S, (p.rootMultiplicity ξ - 1) :=
      Finset.sum_congr rfl fun ξ hξ => rootMultiplicity_derivative_of_pos hp_ne (hpos_S ξ hξ)
    rw [hcongr]
    have hadd : ∑ ξ ∈ S, ((p.rootMultiplicity ξ - 1) + 1) = ∑ ξ ∈ S, p.rootMultiplicity ξ :=
      Finset.sum_congr rfl fun ξ hξ => Nat.sub_add_cancel (hpos_S ξ hξ)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hadd
    exact hadd
  rw [hsum_p', hsum_p] at hsum_sub
  have hScard : S.card = 1 := by omega
  obtain ⟨ξ, hS⟩ := Finset.card_eq_one.mp hScard
  have hmult : p.rootMultiplicity ξ = n := by
    rw [hS, Finset.sum_singleton] at hsum_p
    exact hsum_p
  have hroots : p.roots = Multiset.replicate n ξ := by
    ext z
    rw [count_roots, Multiset.count_replicate]
    by_cases hz : z = ξ
    · subst hz; simp [hmult]
    · have hnot : z ∉ S := by rw [hS, Finset.mem_singleton]; exact hz
      rw [Multiset.mem_toFinset, mem_roots hp_ne] at hnot
      simp [Ne.symm hz, rootMultiplicity_eq_zero_iff.mpr (fun hr => absurd hr hnot)]
  have hpeq : p = (X - C ξ) ^ n := by
    rw [hsp.eq_prod_roots_of_monic hm, hroots, Multiset.map_replicate, Multiset.prod_replicate]
  have hcoeff : ((X - C ξ) ^ n).coeff (n - 1) = -(n : ℂ) * ξ := by
    have h1 := prod_X_sub_C_coeff_sub_one (Finset.univ : Finset (Fin n)) (fun _ => ξ) (by simp; omega)
    simp only [Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    rw [h1]
    ring
  rw [hpeq, hcoeff] at hc
  have hξ0 : ξ = 0 := by
    have hne : -(n : ℂ) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
    exact (mul_eq_zero.mp hc).resolve_left hne
  rw [hpeq, hξ0, map_zero, sub_zero]

/-- Step 2 of lem:critical-compactness: uniform coefficient bound from critical-value bound. -/
lemma exists_coeff_bound_of_critVal_bound {n : ℕ} (hn : 2 ≤ n) {M : ℝ} (hM : 0 ≤ M) :
    ∃ R : ℝ, 0 < R ∧ ∀ a : Fin (n - 1) → ℂ,
      (∀ c : ℂ, (polyOf a).derivative.IsRoot c → ‖(polyOf a).eval c‖ ≤ M) → ‖a‖ ≤ R := by
  by_contra hcontra
  push Not at hcontra
  have hseq : ∀ k : ℕ, ∃ a : Fin (n - 1) → ℂ,
      (∀ c : ℂ, (polyOf a).derivative.IsRoot c → ‖(polyOf a).eval c‖ ≤ M) ∧
      ((k + 1 : ℕ) : ℝ) ^ n < ‖a‖ := by
    intro k
    exact hcontra (((k + 1 : ℕ) : ℝ) ^ n) (by positivity)
  choose aseq ha_cv ha_norm using hseq
  have hne : (Finset.univ : Finset (Fin (n - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let Kseq : ℕ → ℝ := fun k =>
    Finset.univ.sup' hne (fun j : Fin (n - 1) => ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)))
  have hK_gt : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) < Kseq k := by
    intro k
    have hex : ∃ j : Fin (n - 1), ((k + 1 : ℕ) : ℝ) ^ n < ‖aseq k j‖ := by
      by_contra hall
      push Not at hall
      have hle : ‖aseq k‖ ≤ ((k + 1 : ℕ) : ℝ) ^ n :=
        (pi_norm_le_iff_of_nonneg (by positivity)).mpr hall
      linarith [ha_norm k]
    obtain ⟨j, hj⟩ := hex
    have hj_le : ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)) ≤ Kseq k :=
      Finset.le_sup' (fun j : Fin (n - 1) => ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)))
        (Finset.mem_univ j)
    have hpos_k : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have hpow_le : ((k + 1 : ℕ) : ℝ) ^ (n - (j : ℕ)) ≤ ((k + 1 : ℕ) : ℝ) ^ n :=
      pow_le_pow_right₀ hpos_k (Nat.sub_le n j)
    have hlt_j : ((k + 1 : ℕ) : ℝ) ^ (n - (j : ℕ)) < ‖aseq k j‖ := lt_of_le_of_lt hpow_le hj
    have hexp_pos : (0 : ℝ) < 1 / ((n - (j : ℕ) : ℕ) : ℝ) := by
      have : 0 < n - (j : ℕ) := by omega
      positivity
    have hpow_lt : (((k + 1 : ℕ) : ℝ) ^ (n - (j : ℕ))) ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)) <
        ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)) :=
      Real.rpow_lt_rpow (by positivity) hlt_j hexp_pos
    have hsimp : (((k + 1 : ℕ) : ℝ) ^ (n - (j : ℕ))) ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)) =
        ((k + 1 : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have hne0 : ((n - (j : ℕ) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [mul_one_div_cancel hne0, Real.rpow_one]
    rw [hsimp] at hpow_lt
    exact lt_of_lt_of_le hpow_lt hj_le
  have hK_pos : ∀ k : ℕ, 0 < Kseq k := fun k => lt_trans (by positivity) (hK_gt k)
  let bseq : ℕ → Fin (n - 1) → ℂ := fun k j =>
    (((Kseq k ^ (n - (j : ℕ)))⁻¹ : ℝ) : ℂ) * aseq k j
  have hb_sphere : ∀ k : ℕ, bseq k ∈ Metric.sphere (0 : Fin (n - 1) → ℂ) 1 := by
    intro k
    rw [mem_sphere_zero_iff_norm]
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      simp only [bseq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (pow_pos (hK_pos k) _))]
      have hj_le : ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)) ≤ Kseq k :=
        Finset.le_sup' (fun j : Fin (n - 1) => ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)))
          (Finset.mem_univ j)
      have hpow : ‖aseq k j‖ ≤ Kseq k ^ (n - (j : ℕ)) := by
        have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hj_le
          (Nat.cast_nonneg (n - (j : ℕ)))
        rw [← Real.rpow_mul (norm_nonneg _), Real.rpow_natCast] at h1
        have hne0 : ((n - (j : ℕ) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rwa [one_div_mul_cancel hne0, Real.rpow_one] at h1
      rw [inv_mul_le_iff₀ (pow_pos (hK_pos k) _), mul_one]
      exact hpow
    · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hne
        (fun j : Fin (n - 1) => ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)))
      have hnorm_j0 : ‖bseq k j₀‖ = 1 := by
        simp only [bseq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (pow_pos (hK_pos k) _))]
        have hpow : ‖aseq k j₀‖ = Kseq k ^ (n - (j₀ : ℕ)) := by
          have h1 : (‖aseq k j₀‖ ^ (1 / ((n - (j₀ : ℕ) : ℕ) : ℝ))) ^ ((n - (j₀ : ℕ) : ℕ) : ℝ) =
              Kseq k ^ ((n - (j₀ : ℕ) : ℕ) : ℝ) := by rw [← hj₀]
          rw [← Real.rpow_mul (norm_nonneg _), Real.rpow_natCast] at h1
          have hne0 : ((n - (j₀ : ℕ) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rwa [one_div_mul_cancel hne0, Real.rpow_one] at h1
        rw [hpow, inv_mul_cancel₀ (ne_of_gt (pow_pos (hK_pos k) _))]
      rw [← hnorm_j0]
      exact norm_le_pi_norm (bseq k) j₀
  obtain ⟨b, hb_mem, φ, hφ_mono, hφ_tend⟩ := (isCompact_sphere (0 : Fin (n - 1) → ℂ) 1).tendsto_subseq hb_sphere
  -- Critical values of polyOf (bseq k) are bounded by (Kseq k)⁻¹ ^ n * M
  have hb_cv : ∀ k : ℕ, ∀ c : ℂ, (polyOf (bseq k)).derivative.IsRoot c →
      ‖(polyOf (bseq k)).eval c‖ ≤ (Kseq k ^ n)⁻¹ * M := by
    intro k c hc
    have hscale_eval : ∀ z : ℂ, (polyOf (bseq k)).eval z =
        ((Kseq k : ℂ) ^ n)⁻¹ * (polyOf (aseq k)).eval ((Kseq k : ℂ) * z) := by
      intro z
      simp only [polyOf, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C,
        mul_pow, mul_add, Finset.mul_sum]
      have hK0 : (Kseq k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hK_pos k))
      congr 1
      · field_simp
      · apply Finset.sum_congr rfl
        intro j _
        simp only [bseq, Complex.ofReal_inv, Complex.ofReal_pow]
        have hsub : n = (n - (j : ℕ)) + (j : ℕ) := by omega
        calc ((Kseq k : ℂ) ^ (n - (j : ℕ)))⁻¹ * aseq k j * z ^ (j : ℕ)
            = ((Kseq k : ℂ) ^ (n - (j : ℕ)) * (Kseq k : ℂ) ^ (j : ℕ))⁻¹ *
                (aseq k j * ((Kseq k : ℂ) ^ (j : ℕ) * z ^ (j : ℕ))) := by field_simp
          _ = ((Kseq k : ℂ) ^ n)⁻¹ * (aseq k j * ((Kseq k : ℂ) ^ (j : ℕ) * z ^ (j : ℕ))) := by
                rw [← pow_add, ← hsub]
    have hscale_deriv : ∀ z : ℂ, (polyOf (bseq k)).derivative.eval z =
        ((Kseq k : ℂ) ^ (n - 1))⁻¹ * (polyOf (aseq k)).derivative.eval ((Kseq k : ℂ) * z) := by
      intro z
      have hK0 : (Kseq k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hK_pos k))
      have hd1 : HasDerivAt (fun w : ℂ => (polyOf (bseq k)).eval w) ((polyOf (bseq k)).derivative.eval z) z :=
        Polynomial.hasDerivAt (polyOf (bseq k)) z
      have hd2 : HasDerivAt (fun w : ℂ => ((Kseq k : ℂ) ^ n)⁻¹ * (polyOf (aseq k)).eval ((Kseq k : ℂ) * w))
          (((Kseq k : ℂ) ^ n)⁻¹ * ((polyOf (aseq k)).derivative.eval ((Kseq k : ℂ) * z) * (Kseq k : ℂ))) z := by
        have hlin : HasDerivAt (fun w : ℂ => (Kseq k : ℂ) * w) ((Kseq k : ℂ) * 1) z :=
          (hasDerivAt_id z).const_mul (Kseq k : ℂ)
        rw [mul_one] at hlin
        exact ((Polynomial.hasDerivAt (polyOf (aseq k)) ((Kseq k : ℂ) * z)).comp z hlin).const_mul _
      have heq_f : (fun w : ℂ => (polyOf (bseq k)).eval w) =
          fun w : ℂ => ((Kseq k : ℂ) ^ n)⁻¹ * (polyOf (aseq k)).eval ((Kseq k : ℂ) * w) :=
        funext hscale_eval
      rw [heq_f] at hd1
      have huniq := hd1.unique hd2
      rw [huniq]
      have hpow : (Kseq k : ℂ) ^ n = (Kseq k : ℂ) ^ (n - 1) * (Kseq k : ℂ) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
      rw [hpow]
      field_simp
    have hc_a : (polyOf (aseq k)).derivative.IsRoot ((Kseq k : ℂ) * c) := by
      rw [IsRoot] at hc ⊢
      rw [hscale_deriv c] at hc
      have hne0 : ((Kseq k : ℂ) ^ (n - 1))⁻¹ ≠ 0 :=
        inv_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (ne_of_gt (hK_pos k))))
      exact (mul_eq_zero.mp hc).resolve_left hne0
    rw [hscale_eval c, norm_mul, norm_inv, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt (hK_pos k))]
    exact mul_le_mul_of_nonneg_left (ha_cv k _ hc_a) (inv_nonneg.mpr (pow_nonneg (le_of_lt (hK_pos k)) _))
  -- Therefore critPoly (bseq (φ k)) → X^(n-1) AND critPoly (bseq (φ k)) → critPoly b
  have hcrit_eq : critPoly b = X ^ (n - 1) := by
    apply Polynomial.ext
    intro r
    have hlim1 : Filter.Tendsto (fun k => (critPoly (bseq (φ k))).coeff r) Filter.atTop
        (nhds ((critPoly b).coeff r)) :=
      ((differentiable_critPoly_coeff hn r).continuous.tendsto b).comp hφ_tend
    have hlim2 : Filter.Tendsto (fun k => (critPoly (bseq (φ k))).coeff r) Filter.atTop
        (nhds ((X ^ (n - 1) : ℂ[X]).coeff r)) := by
      have hfactor : ∀ k : ℕ, ∃ v : Fin (n - 1) → ℂ,
          critPoly (bseq (φ k)) = ∏ i : Fin (n - 1), (X - C (v i)) ∧
          ∀ i, ‖v i‖ ≤ (((φ k + 1 : ℕ) : ℝ) ^ n)⁻¹ * M := by
        intro k
        obtain ⟨c, hc⟩ := exists_roots_prod_of_monic
          (monic_monicDeriv hn (monic_polyOf hn (bseq (φ k))) (natDegree_polyOf hn (bseq (φ k))))
          (natDegree_monicDeriv hn (monic_polyOf hn (bseq (φ k))) (natDegree_polyOf hn (bseq (φ k))))
        refine ⟨fun i => (polyOf (bseq (φ k))).eval (c i),
          critPolyOfPoly_eq_prod hn (monic_polyOf hn _) (natDegree_polyOf hn _) hc, fun i => ?_⟩
        have hroot : (polyOf (bseq (φ k))).derivative.IsRoot (c i) := by
          have h1 : (monicDeriv n (polyOf (bseq (φ k)))).eval (c i) = 0 := by
            rw [hc, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
          rw [monicDeriv, eval_mul, eval_C] at h1
          exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
        refine le_trans (hb_cv (φ k) (c i) hroot) ?_
        apply mul_le_mul_of_nonneg_right _ hM
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (le_of_lt (hK_gt (φ k))) n)
      choose v hv_eq hv_bound using hfactor
      have hv_tend : Filter.Tendsto v Filter.atTop (nhds 0) := by
        rw [tendsto_pi_nhds]
        intro i
        change Filter.Tendsto (fun k => v k i) Filter.atTop (nhds 0)
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun k => norm_nonneg _) (fun k => hv_bound k i) ?_
        have h0 : Filter.Tendsto (fun k : ℕ => (((φ k + 1 : ℕ) : ℝ) ^ n)⁻¹ * M) Filter.atTop (nhds (0 * M)) := by
          refine Filter.Tendsto.mul_const M ?_
          have h1 : Filter.Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) := by
            have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
            simpa [one_div, Nat.cast_add, Nat.cast_one] using h
          have h2 : Filter.Tendsto (fun k : ℕ => (((φ k + 1 : ℕ) : ℝ)⁻¹) ^ n) Filter.atTop (nhds (0 ^ n)) :=
            (h1.comp hφ_mono.tendsto_atTop).pow n
          rw [zero_pow (by omega : n ≠ 0)] at h2
          simpa [inv_pow] using h2
        simpa using h0
      have hcont : Continuous (fun w : Fin (n - 1) → ℂ => (∏ i : Fin (n - 1), (X - C (w i))).coeff r) := by
        refine (contDiff_coeff_prod Finset.univ (fun l _ s => ?_) r).continuous
        simp_rw [coeff_sub, coeff_X, coeff_C]
        exact contDiff_const.sub
          (by split_ifs <;> [exact contDiff_apply ℂ ℂ l; exact contDiff_const])
      have hlim := (hcont.tendsto 0).comp hv_tend
      have hzero : (∏ i : Fin (n - 1), (X - C ((0 : Fin (n - 1) → ℂ) i))) = X ^ (n - 1) := by
        simp
      rw [hzero] at hlim
      simpa [Function.comp_def, hv_eq] using hlim
    exact tendsto_nhds_unique hlim1 hlim2
  -- Every critical value of polyOf b is a root of critPoly b = X^(n-1), hence 0
  have hb_cv0 : ∀ c : ℂ, (polyOf b).derivative.IsRoot c → (polyOf b).eval c = 0 := by
    intro c hc
    obtain ⟨cs, hcs⟩ := exists_roots_prod_of_monic
      (monic_monicDeriv hn (monic_polyOf hn b) (natDegree_polyOf hn b))
      (natDegree_monicDeriv hn (monic_polyOf hn b) (natDegree_polyOf hn b))
    have hc_mem : ∃ i : Fin (n - 1), c = cs i := by
      have h1 : (monicDeriv n (polyOf b)).eval c = 0 := by
        rw [monicDeriv, eval_mul, eval_C, hc, mul_zero]
      rw [hcs, eval_prod, Finset.prod_eq_zero_iff] at h1
      obtain ⟨i, _, hi⟩ := h1
      exact ⟨i, sub_eq_zero.mp (by simpa using hi)⟩
    obtain ⟨i, rfl⟩ := hc_mem
    have hprod := critPolyOfPoly_eq_prod hn (monic_polyOf hn b) (natDegree_polyOf hn b) hcs
    have hev : (critPoly b).eval ((polyOf b).eval (cs i)) = 0 := by
      change (critPolyOfPoly n (polyOf b)).eval _ = 0
      rw [hprod, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [hcrit_eq, eval_pow, eval_X] at hev
    exact eq_zero_of_pow_eq_zero hev
  have hb_Xn : polyOf b = X ^ n :=
    centered_monic_eq_X_pow_of_critVal_zero hn (monic_polyOf hn b) (natDegree_polyOf hn b)
      (coeff_sub_one_polyOf hn b) hb_cv0
  have hb_zero : b = 0 := by
    rw [← coeffsOf_polyOf hn b, hb_Xn]
    ext j
    simp only [coeffsOf, coeff_X_pow, Pi.zero_apply]
    have hne : (j : ℕ) ≠ n := by omega
    simp [hne]
  rw [mem_sphere_zero_iff_norm, hb_zero, norm_zero] at hb_mem
  norm_num at hb_mem

end CriticalCompactness

section ODEAndGlobalExtension

/-- Monic polynomial of degree m from its m lower coefficients. -/
noncomputable def monicPoly (m : ℕ) (y : Fin m → ℂ) : ℂ[X] :=
  X ^ m + ∑ k : Fin m, C (y k) * X ^ (k : ℕ)

lemma coeff_monicPoly (m : ℕ) (y : Fin m → ℂ) (k : ℕ) :
    (monicPoly m y).coeff k =
      if k = m then 1
      else if h : k < m then y ⟨k, h⟩
      else 0 := by
  unfold monicPoly
  rw [coeff_add, coeff_X_pow, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hkm : k = m
  · have hsum : (∑ x : Fin m, if k = (x : ℕ) then y x else 0) = 0 := by
      apply Finset.sum_eq_zero; intro x _; simp [show k ≠ (x : ℕ) by omega]
    rw [if_pos hkm, hsum, add_zero, if_pos hkm]
  · by_cases hk : k < m
    · have hsum : (∑ x : Fin m, if k = (x : ℕ) then y x else 0) = y ⟨k, hk⟩ := by
        rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · intro x _ hx; simp [show k ≠ (x : ℕ) by intro h; exact hx (Fin.ext h.symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [if_neg hkm, zero_add, hsum, if_neg hkm, dif_pos hk]
    · have hsum : (∑ x : Fin m, if k = (x : ℕ) then y x else 0) = 0 := by
        apply Finset.sum_eq_zero; intro x _; simp [show k ≠ (x : ℕ) by omega]
      rw [if_neg hkm, zero_add, hsum, if_neg hkm, dif_neg hk]

lemma monicPoly_of_monic {m : ℕ} {P : ℂ[X]} (hm : P.Monic) (hd : P.natDegree = m) :
    monicPoly m (fun k : Fin m => P.coeff k) = P := by
  apply Polynomial.ext
  intro k
  rw [coeff_monicPoly]
  by_cases hkm : k = m
  · subst hkm; simp [← hd, hm.coeff_natDegree]
  · by_cases hk : k < m
    · simp [hkm, hk]
    · have hgt : P.natDegree < k := by omega
      simp [hkm, hk, coeff_eq_zero_of_natDegree_lt hgt]

/-- Vector field for the critical-value polynomial ODE on Fin m → ℂ. -/
noncomputable def critVF (m : ℕ) (τ : ℝ) (y : Fin m → ℂ) : Fin m → ℂ :=
  fun k => Complex.I * (τ : ℂ) * (critRHS m (monicPoly m y)).coeff k

lemma contDiff_critVF (m : ℕ) (τ : ℝ) : ContDiff ℂ 1 (critVF m τ) := by
  rw [contDiff_pi]
  intro k
  unfold critVF
  refine contDiff_const.mul ?_
  have h1 : ∀ r, ContDiff ℂ 1 (fun y : Fin m → ℂ => (monicPoly m y).coeff r) := by
    intro r
    simp_rw [coeff_monicPoly]
    split_ifs
    · exact contDiff_const
    · exact contDiff_apply ℂ ℂ _
    · exact contDiff_const
  have hder : ∀ r, ContDiff ℂ 1 (fun y : Fin m → ℂ => (derivative (monicPoly m y)).coeff r) := by
    intro r; simp_rw [coeff_derivative]; exact (h1 (r + 1)).mul contDiff_const
  have hRHS_eq : (fun y : Fin m → ℂ => (critRHS m (monicPoly m y)).coeff k) =
      fun y => -((X ^ 2 * derivative (monicPoly m y)).coeff k) +
        ((C (m : ℂ) * X - C ((monicPoly m y).coeff (m - 1))) * monicPoly m y).coeff k := by
    ext y; simp [critRHS]
  rw [hRHS_eq]
  refine (contDiff_coeff_mul (fun _ => contDiff_const) hder k).neg.add
    (contDiff_coeff_mul (fun r => ?_) h1 k)
  simp_rw [coeff_sub, coeff_C_mul, coeff_X, coeff_C]
  exact contDiff_const.sub
    (by split_ifs <;> [exact h1 (m - 1); exact contDiff_const])

/-- Any ContDiff ℂ 1 function on a finite-dimensional space is Lipschitz on every closed ball. -/
lemma lipschitzOnWith_closedBall_of_contDiff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → F} (hf : ContDiff ℂ 1 f) (x₀ : E) (R : ℝ) :
    ∃ K : NNReal, LipschitzOnWith K f (closedBall x₀ R) := by
  have hcd : ContDiff ℝ 1 f := hf.restrict_scalars ℝ
  have hcont : ContinuousOn (fun x => ‖fderiv ℝ f x‖) (closedBall x₀ R) :=
    (hcd.continuous_fderiv (by simp)).norm.continuousOn
  obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn hcont
  let K : NNReal := ⟨max C 0, le_max_right _ _⟩
  refine ⟨K, (convex_closedBall x₀ R).lipschitzOnWith_of_nnnorm_fderiv_le
    (fun x _ => hcd.differentiable (by simp) x) (fun x hx => ?_)⟩
  have h1 : ‖fderiv ℝ f x‖ ≤ C := by
    have := hC x hx
    rwa [Real.norm_of_nonneg (norm_nonneg _)] at this
  exact NNReal.coe_le_coe.mp (le_trans h1 (le_max_left _ _))

/-- Product rule for the Möbius critical-value polynomial M_poly(s) = prod (X - C (w_j s)). -/
lemma hasDerivAt_prod_X_sub_C_of_sq {ι : Type*} (s_set : Finset ι)
    {w : ι → ℝ → ℂ} {c : ℂ} {s : ℝ}
    (hw : ∀ j ∈ s_set, HasDerivAt (w j) (c * (w j s) ^ 2) s) :
    ∀ k : ℕ, HasDerivAt (fun t => (∏ j ∈ s_set, (X - C (w j t))).coeff k)
      (c * (-(X ^ 2 * derivative (∏ j ∈ s_set, (X - C (w j s)))) +
        (C (s_set.card : ℂ) * X + C (∑ j ∈ s_set, w j s)) * (∏ j ∈ s_set, (X - C (w j s)))).coeff k) s := by
  classical
  induction s_set using Finset.induction_on with
  | empty =>
    intro k
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, map_zero, zero_mul,
      Finset.sum_empty, add_zero, derivative_one, mul_zero, neg_zero, coeff_zero, coeff_one]
    exact hasDerivAt_const s _
  | insert a t ha ih =>
    intro k
    have hwa := hw a (Finset.mem_insert_self a t)
    have hwt := ih (fun j hj => hw j (Finset.mem_insert_of_mem hj))
    have hmul_eq : (fun u => (∏ j ∈ insert a t, (X - C (w j u))).coeff k) =
        fun u => ((X - C (w a u)) * ∏ j ∈ t, (X - C (w j u))).coeff k := by
      ext u; rw [Finset.prod_insert ha]
    rw [hmul_eq]
    set P : ℝ → ℂ[X] := fun u => ∏ j ∈ t, (X - C (w j u))
    set S : ℂ := ∑ j ∈ t, w j s
    set R : ℂ[X] := -(X ^ 2 * derivative (P s)) + (C (t.card : ℂ) * X + C S) * P s
    have hlin_deriv : ∀ r : ℕ, HasDerivAt (fun u => (X - C (w a u)).coeff r)
        (c * (-C ((w a s) ^ 2)).coeff r) s := by
      intro r
      simp_rw [coeff_sub, coeff_X, coeff_C, coeff_neg, coeff_C]
      by_cases hr0 : r = 0
      · subst hr0
        simp only [one_ne_zero, ite_false, ite_true, zero_sub]
        have hneg : HasDerivAt (fun u => -w a u) (-(c * w a s ^ 2)) s := hwa.neg
        refine hneg.congr_deriv ?_
        ring
      · simp only [hr0, ite_false, sub_zero, neg_zero, mul_zero]
        exact hasDerivAt_const s _
    have hsum_deriv : HasDerivAt (fun u => ((X - C (w a u)) * P u).coeff k)
        (c * ((X - C (w a s)) * R - C ((w a s) ^ 2) * P s).coeff k) s := by
      simp_rw [coeff_mul]
      refine (HasDerivAt.fun_sum fun ij _ => (hlin_deriv ij.1).mul (hwt ij.2)).congr_deriv ?_
      rw [coeff_sub, coeff_mul, coeff_mul, mul_sub, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro ij _
      simp only [coeff_neg]
      ring
    refine hsum_deriv.congr_deriv ?_
    congr 1
    apply congr_arg (fun q : ℂ[X] => q.coeff k)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have hderiv : derivative ((X - C (w a s)) * P s) = P s + (X - C (w a s)) * derivative (P s) := by
      rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
    rw [hderiv]
    dsimp only [P, R, S]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one, map_pow]
    ring

/-- Möbius evolution function w(r, τ, s) = r / (1 - i τ s r). -/
noncomputable def mobiusVal (τ : ℝ) (r : ℝ) (s : ℝ) : ℂ :=
  (r : ℂ) / (1 - Complex.I * (τ : ℂ) * (s : ℂ) * (r : ℂ))

lemma mobiusVal_denom_ne_zero (τ r s : ℝ) :
    1 - Complex.I * (τ : ℂ) * (s : ℂ) * (r : ℂ) ≠ 0 := by
  intro h
  have hre := congr_arg Complex.re h
  simp [Complex.sub_re, Complex.mul_re] at hre

lemma norm_mobiusVal_le_one {τ r s : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) :
    ‖mobiusVal τ r s‖ ≤ 1 := by
  unfold mobiusVal
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
  have hden_ge : 1 ≤ ‖1 - Complex.I * (τ : ℂ) * (s : ℂ) * (r : ℂ)‖ := by
    have hre : (1 - Complex.I * (τ : ℂ) * (s : ℂ) * (r : ℂ)).re = 1 := by
      simp [Complex.sub_re, Complex.mul_re]
    calc (1 : ℝ) = |(1 - Complex.I * (τ : ℂ) * (s : ℂ) * (r : ℂ)).re| := by rw [hre, abs_one]
      _ ≤ ‖1 - Complex.I * (τ : ℂ) * (s : ℂ) * (r : ℂ)‖ := Complex.abs_re_le_norm _
  have hr_abs : |r| ≤ 1 := abs_le.mpr hr
  exact (div_le_one (lt_of_lt_of_le zero_lt_one hden_ge)).mpr (le_trans hr_abs hden_ge)

lemma hasDerivAt_mobiusVal (τ r s : ℝ) :
    HasDerivAt (mobiusVal τ r) (Complex.I * (τ : ℂ) * (mobiusVal τ r s) ^ 2) s := by
  unfold mobiusVal
  have hden_deriv : HasDerivAt (fun t : ℝ => 1 - Complex.I * (τ : ℂ) * (t : ℂ) * (r : ℂ))
      (-(Complex.I * (τ : ℂ) * (r : ℂ))) s := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => (Complex.I * (τ : ℂ)) * (t : ℂ) * (r : ℂ))
        ((Complex.I * (τ : ℂ)) * 1 * (r : ℂ)) s :=
      (h1.const_mul (Complex.I * (τ : ℂ))).mul_const (r : ℂ)
    simpa [mul_one] using h2.const_sub 1
  have hdiv := (hasDerivAt_const s (r : ℂ)).div hden_deriv (mobiusVal_denom_ne_zero τ r s)
  refine hdiv.congr_deriv ?_
  have hne := mobiusVal_denom_ne_zero τ r s
  field_simp
  ring

/-- Uniqueness of critical-value polynomial along any solution of P' = i τ R_P on [s₀, 1]. -/
lemma critPoly_eq_mobius_of_ode {n : ℕ} (hn : 2 ≤ n) (τ : ℝ)
    {s₀ : ℝ} (_hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    {α : ℝ → Fin (n - 1) → ℂ}
    (hα_ode : ∀ s ∈ Icc s₀ 1,
      HasDerivWithinAt α (fun k => Complex.I * (τ : ℂ) * remCoeffs (α s) k) (Icc s₀ 1) s)
    {r : Fin (n - 1) → ℝ}
    (hinit : critPoly (α 1) = ∏ j : Fin (n - 1), (X - C (mobiusVal τ (r j) 1))) :
    ∀ s ∈ Icc s₀ 1, critPoly (α s) = ∏ j : Fin (n - 1), (X - C (mobiusVal τ (r j) s)) := by
  let Mpoly : ℝ → ℂ[X] := fun s => ∏ j : Fin (n - 1), (X - C (mobiusVal τ (r j) s))
  let cvec : ℝ → Fin (n - 1) → ℂ := fun s k => (critPoly (α s)).coeff k
  let mvec : ℝ → Fin (n - 1) → ℂ := fun s k => (Mpoly s).coeff k
  -- Time-reversed trajectories on [0, 1 - s₀]
  let f₁ : ℝ → Fin (n - 1) → ℂ := fun t => cvec (1 - t)
  let f₂ : ℝ → Fin (n - 1) → ℂ := fun t => mvec (1 - t)
  have hc_mon : ∀ s, (critPoly (α s)).Monic := fun s => Matrix.charpoly_monic _
  have hc_deg : ∀ s, (critPoly (α s)).natDegree = n - 1 := by
    intro s; rw [critPoly, critPolyOfPoly, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hm_mon : ∀ s, (Mpoly s).Monic := fun s => monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have hm_deg : ∀ s, (Mpoly s).natDegree = n - 1 := by
    intro s; rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)]; simp
  have hc_deriv : ∀ s ∈ Icc s₀ 1,
      HasDerivWithinAt cvec (critVF (n - 1) τ (cvec s)) (Icc s₀ 1) s := by
    intro s hs
    rw [hasDerivWithinAt_pi]
    intro k
    have h1 := hasDerivWithinAt_critPoly_of_ode hn τ (hα_ode s hs) k
    have hmp : monicPoly (n - 1) (cvec s) = critPoly (α s) :=
      monicPoly_of_monic (hc_mon s) (hc_deg s)
    have hder_eq : critVF (n - 1) τ (cvec s) k =
        Complex.I * (τ : ℂ) * (critRHS (n - 1) (critPoly (α s))).coeff k := by
      dsimp only [critVF]
      rw [hmp]
    rw [hder_eq]
    dsimp only [cvec]
    exact h1
  have hm_deriv : ∀ s : ℝ, HasDerivAt mvec (critVF (n - 1) τ (mvec s)) s := by
    intro s
    rw [hasDerivAt_pi]
    intro k
    have h1 := hasDerivAt_prod_X_sub_C_of_sq Finset.univ (w := fun j => mobiusVal τ (r j))
      (c := Complex.I * (τ : ℂ)) (s := s) (fun j _ => hasDerivAt_mobiusVal τ (r j) s) k
    have hmp : monicPoly (n - 1) (mvec s) = Mpoly s :=
      monicPoly_of_monic (hm_mon s) (hm_deg s)
    have hcm1 : (Mpoly s).coeff (n - 1 - 1) = -∑ j : Fin (n - 1), mobiusVal τ (r j) s := by
      have := prod_X_sub_C_coeff_sub_one Finset.univ (fun j : Fin (n - 1) => mobiusVal τ (r j) s)
        (by simp; omega)
      simpa [Mpoly] using this
    refine h1.congr_deriv ?_
    simp only [critVF, hmp, critRHS, Finset.card_univ, Fintype.card_fin, hcm1, map_neg,
      sub_neg_eq_add]
    rfl
  have hf₁_cont : ContinuousOn f₁ (Icc 0 (1 - s₀)) := by
    have hc_cont : ContinuousOn cvec (Icc s₀ 1) :=
      fun s hs => (hc_deriv s hs).continuousWithinAt
    refine hc_cont.comp (continuous_const.sub continuous_id).continuousOn fun t ht => ?_
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hf₂_cont : ContinuousOn f₂ (Icc 0 (1 - s₀)) := by
    have hm_cont : Continuous mvec := continuous_iff_continuousAt.mpr fun s => (hm_deriv s).continuousAt
    exact (hm_cont.comp (continuous_const.sub continuous_id)).continuousOn
  -- Bound both trajectories on the compact interval [0, 1 - s₀]
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hf₁_cont
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hf₂_cont
  let B : ℝ := max (max B₁ B₂) 1
  obtain ⟨K, hK⟩ := lipschitzOnWith_closedBall_of_contDiff
    (contDiff_critVF (n - 1) τ).neg (0 : Fin (n - 1) → ℂ) B
  have hf₁_mem : ∀ t ∈ Ico 0 (1 - s₀), f₁ t ∈ closedBall (0 : Fin (n - 1) → ℂ) B := by
    intro t ht
    rw [mem_closedBall_zero_iff]
    exact le_trans (hB₁ t (Ico_subset_Icc_self ht)) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hf₂_mem : ∀ t ∈ Ico 0 (1 - s₀), f₂ t ∈ closedBall (0 : Fin (n - 1) → ℂ) B := by
    intro t ht
    rw [mem_closedBall_zero_iff]
    exact le_trans (hB₂ t (Ico_subset_Icc_self ht)) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hf₁_deriv : ∀ t ∈ Ico 0 (1 - s₀),
      HasDerivWithinAt f₁ (-critVF (n - 1) τ (f₁ t)) (Ici t) t := by
    intro t ht
    have hsub : 1 - t ∈ Icc s₀ 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h1 := hc_deriv (1 - t) hsub
    have hlin : HasDerivWithinAt (fun u : ℝ => 1 - u) (-1) (Icc t (1 - s₀)) t :=
      ((hasDerivAt_id t).const_sub 1).hasDerivWithinAt
    have hmaps : MapsTo (fun u : ℝ => 1 - u) (Icc t (1 - s₀)) (Icc s₀ 1) := by
      intro u hu; exact ⟨by linarith [hu.2], by linarith [ht.1, hu.1]⟩
    have hcomp := h1.scomp t hlin hmaps
    rw [neg_one_smul] at hcomp
    have hnhds : Icc t (1 - s₀) ∈ nhdsWithin t (Ici t) :=
      Icc_mem_nhdsGE ht.2
    exact hcomp.mono_of_mem_nhdsWithin hnhds
  have hf₂_deriv : ∀ t ∈ Ico 0 (1 - s₀),
      HasDerivWithinAt f₂ (-critVF (n - 1) τ (f₂ t)) (Ici t) t := by
    intro t _
    have hcomp := (hm_deriv (1 - t)).scomp t ((hasDerivAt_id t).const_sub 1)
    rw [neg_one_smul] at hcomp
    exact hcomp.hasDerivWithinAt
  have hinit_f : dist (f₁ 0) (f₂ 0) ≤ 0 := by
    have h0 : f₁ 0 = f₂ 0 := by
      ext k
      simp only [f₁, f₂, cvec, mvec, Mpoly, sub_zero, hinit]
    rw [h0, dist_self]
  have hdist := dist_le_of_trajectories_ODE_of_mem (v := fun _ y => -critVF (n - 1) τ y)
    (s := fun _ => closedBall 0 B)
    (fun _ _ => hK) hf₁_cont hf₁_deriv hf₁_mem hf₂_cont hf₂_deriv hf₂_mem hinit_f
  intro s hs
  have ht : 1 - s ∈ Icc 0 (1 - s₀) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hd0 : dist (f₁ (1 - s)) (f₂ (1 - s)) ≤ 0 := by
    simpa using hdist (1 - s) ht
  have heq_vec : cvec s = mvec s := by
    have := dist_le_zero.mp hd0
    simpa [f₁, f₂] using this
  change critPoly (α s) = Mpoly s
  rw [← monicPoly_of_monic (hc_mon s) (hc_deg s), ← monicPoly_of_monic (hm_mon s) (hm_deg s)]
  exact congr_arg (monicPoly (n - 1)) heq_vec

/-- Forward uniqueness of critical-value polynomial along any solution of P' = i τ R_P on [0, 1]. -/
lemma critPoly_eq_mobius_of_ode_fwd {n : ℕ} (hn : 2 ≤ n) (τ : ℝ)
    {α : ℝ → Fin (n - 1) → ℂ}
    (hα_ode : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt α (fun k => Complex.I * (τ : ℂ) * remCoeffs (α s) k) (Icc 0 1) s)
    {r : Fin (n - 1) → ℝ}
    (hinit : critPoly (α 0) = ∏ j : Fin (n - 1), (X - C (mobiusVal τ (r j) 0))) :
    ∀ s ∈ Icc (0 : ℝ) 1, critPoly (α s) = ∏ j : Fin (n - 1), (X - C (mobiusVal τ (r j) s)) := by
  let Mpoly : ℝ → ℂ[X] := fun s => ∏ j : Fin (n - 1), (X - C (mobiusVal τ (r j) s))
  let cvec : ℝ → Fin (n - 1) → ℂ := fun s k => (critPoly (α s)).coeff k
  let mvec : ℝ → Fin (n - 1) → ℂ := fun s k => (Mpoly s).coeff k
  have hc_mon : ∀ s, (critPoly (α s)).Monic := fun s => Matrix.charpoly_monic _
  have hc_deg : ∀ s, (critPoly (α s)).natDegree = n - 1 := by
    intro s; rw [critPoly, critPolyOfPoly, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hm_mon : ∀ s, (Mpoly s).Monic := fun s => monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have hm_deg : ∀ s, (Mpoly s).natDegree = n - 1 := by
    intro s; rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)]; simp
  have hc_deriv_icc : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt cvec (critVF (n - 1) τ (cvec s)) (Icc 0 1) s := by
    intro s hs
    rw [hasDerivWithinAt_pi]
    intro k
    have h1 := hasDerivWithinAt_critPoly_of_ode hn τ (hα_ode s hs) k
    have hmp : monicPoly (n - 1) (cvec s) = critPoly (α s) :=
      monicPoly_of_monic (hc_mon s) (hc_deg s)
    have hder_eq : critVF (n - 1) τ (cvec s) k =
        Complex.I * (τ : ℂ) * (critRHS (n - 1) (critPoly (α s))).coeff k := by
      dsimp only [critVF]
      rw [hmp]
    rw [hder_eq]
    dsimp only [cvec]
    exact h1
  have hm_deriv : ∀ s : ℝ, HasDerivAt mvec (critVF (n - 1) τ (mvec s)) s := by
    intro s
    rw [hasDerivAt_pi]
    intro k
    have h1 := hasDerivAt_prod_X_sub_C_of_sq Finset.univ (w := fun j => mobiusVal τ (r j))
      (c := Complex.I * (τ : ℂ)) (s := s) (fun j _ => hasDerivAt_mobiusVal τ (r j) s) k
    have hmp : monicPoly (n - 1) (mvec s) = Mpoly s :=
      monicPoly_of_monic (hm_mon s) (hm_deg s)
    have hcm1 : (Mpoly s).coeff (n - 1 - 1) = -∑ j : Fin (n - 1), mobiusVal τ (r j) s := by
      have := prod_X_sub_C_coeff_sub_one Finset.univ (fun j : Fin (n - 1) => mobiusVal τ (r j) s)
        (by simp; omega)
      simpa [Mpoly] using this
    refine h1.congr_deriv ?_
    simp only [critVF, hmp, critRHS, Finset.card_univ, Fintype.card_fin, hcm1, map_neg,
      sub_neg_eq_add]
    rfl
  have hc_cont : ContinuousOn cvec (Icc 0 1) :=
    fun s hs => (hc_deriv_icc s hs).continuousWithinAt
  have hm_cont : Continuous mvec :=
    continuous_iff_continuousAt.mpr fun s => (hm_deriv s).continuousAt
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hc_cont
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hm_cont.continuousOn
  let B : ℝ := max (max B₁ B₂) 1
  obtain ⟨K, hK⟩ := lipschitzOnWith_closedBall_of_contDiff
    (contDiff_critVF (n - 1) τ) (0 : Fin (n - 1) → ℂ) B
  have hc_mem : ∀ t ∈ Ico (0 : ℝ) 1, cvec t ∈ closedBall (0 : Fin (n - 1) → ℂ) B := by
    intro t ht
    rw [mem_closedBall_zero_iff]
    exact le_trans (hB₁ t (Ico_subset_Icc_self ht)) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hm_mem : ∀ t ∈ Ico (0 : ℝ) 1, mvec t ∈ closedBall (0 : Fin (n - 1) → ℂ) B := by
    intro t ht
    rw [mem_closedBall_zero_iff]
    exact le_trans (hB₂ t (Ico_subset_Icc_self ht)) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hc_deriv : ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt cvec (critVF (n - 1) τ (cvec t)) (Ici t) t := by
    intro t ht
    have hnhds : Icc (0 : ℝ) 1 ∈ nhdsWithin t (Ici t) := by
      refine mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, ht.2, ?_⟩
      rintro u ⟨hu1, hu2⟩
      exact ⟨le_trans ht.1 hu2, le_of_lt hu1⟩
    exact (hc_deriv_icc t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin hnhds
  have hm_deriv_w : ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt mvec (critVF (n - 1) τ (mvec t)) (Ici t) t :=
    fun t _ => (hm_deriv t).hasDerivWithinAt
  have hinit_d : dist (cvec 0) (mvec 0) ≤ 0 := by
    have h0 : cvec 0 = mvec 0 := by
      ext k
      simp only [cvec, mvec, Mpoly, hinit]
    rw [h0, dist_self]
  have hdist := dist_le_of_trajectories_ODE_of_mem (v := fun _ y => critVF (n - 1) τ y)
    (s := fun _ => closedBall 0 B)
    (fun _ _ => hK) hc_cont hc_deriv hc_mem hm_cont.continuousOn hm_deriv_w hm_mem hinit_d
  intro s hs
  have hd0 : dist (cvec s) (mvec s) ≤ 0 := (hdist s hs).trans_eq (zero_mul _)
  have heq_vec : cvec s = mvec s := dist_le_zero.mp hd0
  change critPoly (α s) = Mpoly s
  rw [← monicPoly_of_monic (hc_mon s) (hc_deg s), ← monicPoly_of_monic (hm_mon s) (hm_deg s)]
  exact congr_arg (monicPoly (n - 1)) heq_vec

lemma P1_critVals_le_one {n : ℕ} (hn : 6 ≤ n) (τ : ℝ) (F : ℂ[X]) (P : ℝ → ℂ[X])
    (hFm : F.Monic) (hFd : F.natDegree = n) (hFc : F.coeff (n - 1) = 0)
    (hFcv : ∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1)
    (hP0 : P 0 = F)
    (hflow : ∀ s ∈ Icc (0 : ℝ) 1, (P s).Monic ∧ (P s).natDegree = n ∧
      ∀ k : ℕ, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
        (Complex.I * (τ : ℂ) * ((P s) ^ 2 % derivative (P s)).coeff k) (Icc 0 1) s) :
    (P 1).coeff (n - 1) = 0 ∧
      ∀ x : ℂ, (P 1).derivative.IsRoot x → ‖(P 1).eval x‖ ≤ 1 := by
  have hn2 : 2 ≤ n := by omega
  have hP_coeff : ∀ s ∈ Icc (0 : ℝ) 1, (P s).coeff (n - 1) = 0 := by
    have hderiv0 : ∀ s ∈ Icc (0 : ℝ) 1,
        HasFDerivWithinAt (fun t : ℝ => (P t).coeff (n - 1)) (0 : ℝ →L[ℝ] ℂ) (Icc 0 1) s := by
      intro s hs
      obtain ⟨hPm, hPd, hPd_flow⟩ := hflow s hs
      have hrem0 : ((P s) ^ 2 % derivative (P s)).coeff (n - 1) = 0 := by
        rw [Polynomial.mod_def, ← monicDeriv_eq_mul_inv_leadingCoeff hn2 hPm hPd]
        have hmon := monic_monicDeriv hn2 hPm hPd
        have hdeg := natDegree_monicDeriv hn2 hPm hPd
        by_cases h0 : (P s) ^ 2 %ₘ monicDeriv n (P s) = 0
        · rw [h0, coeff_zero]
        · have hlt : ((P s) ^ 2 %ₘ monicDeriv n (P s)).natDegree < n - 1 := by
            rw [← hdeg]
            exact (natDegree_lt_iff_degree_lt h0).mpr
              (by rw [← degree_eq_natDegree hmon.ne_zero]; exact degree_modByMonic_lt _ hmon)
          exact coeff_eq_zero_of_natDegree_lt (by omega)
      have hd := hPd_flow (n - 1)
      rw [hrem0, mul_zero] at hd
      simpa using hd.hasFDerivWithinAt
    intro s hs
    have hnorm := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le (C := 0) hderiv0
      (fun _ _ => by simp) (left_mem_Icc.mpr zero_le_one) hs
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero, hP0, hFc] at hnorm
    exact hnorm
  have hP1c : (P 1).coeff (n - 1) = 0 := hP_coeff 1 (right_mem_Icc.mpr zero_le_one)
  let α : ℝ → Fin (n - 1) → ℂ := fun s => coeffsOf n (P s)
  have hpoly_eq : ∀ s ∈ Icc (0 : ℝ) 1, polyOf (α s) = P s := by
    intro s hs
    obtain ⟨hPm, hPd, _⟩ := hflow s hs
    exact polyOf_coeffsOf hn2 hPm hPd (hP_coeff s hs)
  have hα_ode : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt α (fun k => Complex.I * (τ : ℂ) * remCoeffs (α s) k) (Icc 0 1) s := by
    intro s hs
    rw [hasDerivWithinAt_pi]
    intro k
    have hd := (hflow s hs).2.2 k
    refine hd.congr_deriv ?_
    simp only [remCoeffs, hpoly_eq s hs]
  obtain ⟨cF, hcF⟩ := exists_roots_prod_of_monic
    (monic_monicDeriv hn2 hFm hFd) (natDegree_monicDeriv hn2 hFm hFd)
  let r : Fin (n - 1) → ℝ := fun i => (F.eval (cF i)).re
  have hr_mem : ∀ i : Fin (n - 1), r i ∈ Icc (-1 : ℝ) 1 := by
    intro i
    have hroot : F.derivative.IsRoot (cF i) := by
      have h1 : (monicDeriv n F).eval (cF i) = 0 := by
        rw [hcF, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      rw [monicDeriv, eval_mul, eval_C] at h1
      exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
    exact abs_le.mp (hFcv (cF i) hroot).2
  have hFeq : ∀ i : Fin (n - 1), F.eval (cF i) = (r i : ℂ) := by
    intro i
    have hroot : F.derivative.IsRoot (cF i) := by
      have h1 : (monicDeriv n F).eval (cF i) = 0 := by
        rw [hcF, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      rw [monicDeriv, eval_mul, eval_C] at h1
      exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
    apply Complex.ext
    · rfl
    · simpa using (hFcv (cF i) hroot).1
  have hinit : critPoly (α 0) = ∏ j : Fin (n - 1), (X - C (mobiusVal τ (r j) 0)) := by
    have h0 : polyOf (α 0) = F := by rw [hpoly_eq 0 (left_mem_Icc.mpr zero_le_one), hP0]
    have hprod := critPolyOfPoly_eq_prod hn2 hFm hFd hcF
    change critPolyOfPoly n (polyOf (α 0)) = _
    rw [h0, hprod]
    apply Finset.prod_congr rfl
    intro j _
    simp [mobiusVal, hFeq j]
  have hcrit1 := critPoly_eq_mobius_of_ode_fwd hn2 τ hα_ode hinit 1 (right_mem_Icc.mpr zero_le_one)
  refine ⟨hP1c, fun x hx => ?_⟩
  obtain ⟨hP1m, hP1d, _⟩ := hflow 1 (right_mem_Icc.mpr zero_le_one)
  obtain ⟨c1, hc1⟩ := exists_roots_prod_of_monic
    (monic_monicDeriv hn2 hP1m hP1d) (natDegree_monicDeriv hn2 hP1m hP1d)
  have hx_mem : ∃ i : Fin (n - 1), x = c1 i := by
    have h1 : (monicDeriv n (P 1)).eval x = 0 := by rw [monicDeriv, eval_mul, eval_C, hx, mul_zero]
    rw [hc1, eval_prod, Finset.prod_eq_zero_iff] at h1
    obtain ⟨i, _, hi⟩ := h1
    exact ⟨i, sub_eq_zero.mp (by simpa using hi)⟩
  obtain ⟨i, rfl⟩ := hx_mem
  have hprod1 := critPolyOfPoly_eq_prod hn2 hP1m hP1d hc1
  have hev : (critPoly (α 1)).eval ((P 1).eval (c1 i)) = 0 := by
    change (critPolyOfPoly n (polyOf (α 1))).eval _ = 0
    rw [hpoly_eq 1 (right_mem_Icc.mpr zero_le_one), hprod1, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  rw [hcrit1, eval_prod, Finset.prod_eq_zero_iff] at hev
  obtain ⟨j, _, hj⟩ := hev
  have hval : (P 1).eval (c1 i) = mobiusVal τ (r j) 1 := sub_eq_zero.mp (by simpa using hj)
  rw [hval]
  exact norm_mobiusVal_le_one (hr_mem j)

end ODEAndGlobalExtension

end Erdos114MobiusH2

namespace CurvH3H1Helpers

open Polynomial Complex MeasureTheory Set Filter Real
open scoped BigOperators Topology

section ElementaryIntegrals

lemma integral_abs_sin_sub_Ioo (α : ℝ) :
    ∫ θ in Ioo (0 : ℝ) Real.pi, |Real.sin (α - θ)| = 2 := by
  have hioo : ∫ θ in Ioo (0 : ℝ) Real.pi, |Real.sin (α - θ)| =
      ∫ θ in (0 : ℝ)..Real.pi, |Real.sin (α - θ)| := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hioo, intervalIntegral.integral_comp_sub_left (fun u => |Real.sin u|) α, sub_zero]
  set k : ℤ := Int.floor (α / Real.pi)
  let β : ℝ := α - (k : ℝ) * Real.pi
  have hk_le : (k : ℝ) ≤ α / Real.pi := Int.floor_le _
  have hk_lt : α / Real.pi < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hβ0 : 0 ≤ β := by
    dsimp [β]
    have hmul := (le_div_iff₀ Real.pi_pos).mp hk_le
    linarith
  have hβ_pi : β < Real.pi := by
    dsimp [β]
    have hmul := (div_lt_iff₀ Real.pi_pos).mp hk_lt
    linarith
  have hper : ∀ u : ℝ, |Real.sin (u + (k : ℝ) * Real.pi)| = |Real.sin u| := by
    intro u
    rw [Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hshift : ∫ u in (α - Real.pi)..α, |Real.sin u| = ∫ v in (β - Real.pi)..β, |Real.sin v| := by
    have heq := intervalIntegral.integral_comp_add_right (fun u : ℝ => |Real.sin u|) ((k : ℝ) * Real.pi)
      (a := β - Real.pi) (b := β)
    have ha : β - Real.pi + (k : ℝ) * Real.pi = α - Real.pi := by dsimp [β]; ring
    have hb : β + (k : ℝ) * Real.pi = α := by dsimp [β]; ring
    rw [ha, hb] at heq
    calc ∫ u in (α - Real.pi)..α, |Real.sin u|
        = ∫ x in (β - Real.pi)..β, |Real.sin (x + (k : ℝ) * Real.pi)| := heq.symm
      _ = ∫ v in (β - Real.pi)..β, |Real.sin v| := by
          refine intervalIntegral.integral_congr fun v _ => hper v
  rw [hshift]
  have hint_sin : Continuous (fun v : ℝ => |Real.sin v|) := Real.continuous_sin.abs
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint_sin.intervalIntegrable (β - Real.pi) 0) (hint_sin.intervalIntegrable 0 β)]
  have h1 : ∫ v in (β - Real.pi)..0, |Real.sin v| = 1 + Real.cos β := by
    have hcon : EqOn (fun v => |Real.sin v|) (fun v => -Real.sin v) (uIcc (β - Real.pi) 0) := by
      intro v hv
      rw [uIcc_of_le (by linarith : β - Real.pi ≤ 0)] at hv
      have hv_nonpos : Real.sin v ≤ 0 := by
        rw [← neg_nonneg, ← Real.sin_neg]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hv.2]) (by linarith [hv.1])
      exact abs_of_nonpos hv_nonpos
    rw [intervalIntegral.integral_congr hcon, intervalIntegral.integral_neg, integral_sin,
      Real.cos_zero, Real.cos_sub_pi]
    ring
  have h2 : ∫ v in (0 : ℝ)..β, |Real.sin v| = 1 - Real.cos β := by
    have hcon : EqOn (fun v => |Real.sin v|) Real.sin (uIcc 0 β) := by
      intro v hv
      rw [uIcc_of_le hβ0] at hv
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hv.1 (by linarith [hv.2]))
    rw [intervalIntegral.integral_congr hcon, integral_sin, Real.cos_zero]
  rw [h1, h2]
  ring

lemma integral_ncard_strictMono {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hf' : ∀ r ∈ Ioo a b, HasDerivAt f (f' r) r)
    (hint : IntervalIntegrable f' volume a b) (hmono : StrictMonoOn f (Icc a b))
    (hnn : ∀ r ∈ Ioo a b, 0 ≤ f' r) :
    Integrable (fun h : ℝ => (({r ∈ Ioo a b | f r = h}).ncard : ℝ)) ∧
      ∫ h : ℝ, (({r ∈ Ioo a b | f r = h}).ncard : ℝ) = ∫ r in Ioo a b, |f' r| := by
  have hae : (fun h : ℝ => (({r ∈ Ioo a b | f r = h}).ncard : ℝ)) =ᵐ[volume]
      (Ioo (f a) (f b)).indicator (fun _ => (1 : ℝ)) := by
    have hsub : {h : ℝ | (({r ∈ Ioo a b | f r = h}).ncard : ℝ) ≠
        (Ioo (f a) (f b)).indicator (fun _ => (1 : ℝ)) h} ⊆ {f a, f b} := by
      intro h hne
      by_contra hnot
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
      by_cases hmem : h ∈ Ioo (f a) (f b)
      · have hiv : Ioo (f a) (f b) ⊆ f '' Ioo a b := by
          intro y hy
          have hsub_iv := intermediate_value_Icc hab hcont
          obtain ⟨r, hr, rfl⟩ := hsub_iv ⟨hy.1.le, hy.2.le⟩
          have hr_oo : r ∈ Ioo a b := by
            rcases eq_or_lt_of_le hr.1 with rfl | h1
            · exfalso; linarith [hy.1]
            rcases eq_or_lt_of_le hr.2 with rfl | h2
            · exfalso; linarith [hy.2]
            exact ⟨h1, h2⟩
          exact ⟨r, hr_oo, rfl⟩
        obtain ⟨r, hr, rfl⟩ := hiv hmem
        have hsing : {x ∈ Ioo a b | f x = f r} = {r} := by
          ext x
          simp only [mem_setOf_eq, mem_singleton_iff]
          constructor
          · intro ⟨hx, heq⟩; exact hmono.injOn (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hr) heq
          · rintro rfl; exact ⟨hr, rfl⟩
        simp only [mem_setOf_eq, hsing, Set.ncard_singleton, Nat.cast_one,
          indicator_of_mem hmem] at hne
        exact hne rfl
      · have hempty : {x ∈ Ioo a b | f x = h} = ∅ := by
          ext x
          simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
          intro hx heq
          have h1 : f a < f x := hmono (left_mem_Icc.mpr hab) (Ioo_subset_Icc_self hx) hx.1
          have h2 : f x < f b := hmono (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr hab) hx.2
          rw [heq] at h1 h2
          exact hmem ⟨h1, h2⟩
        simp only [mem_setOf_eq, hempty, Set.ncard_empty, Nat.cast_zero,
          indicator_of_notMem hmem] at hne
        exact hne rfl
    have h0 : volume ({f a, f b} : Set ℝ) = 0 :=
      (Set.finite_insert.mpr (Set.finite_singleton (f b))).measure_zero _
    exact eventuallyEq_iff_exists_mem.mpr
      ⟨({f a, f b} : Set ℝ)ᶜ, mem_ae_iff.mpr (by simpa using h0), fun h hh => by
        by_contra hne; exact hh (hsub hne)⟩
  have hind_int : Integrable ((Ioo (f a) (f b)).indicator (fun _ => (1 : ℝ))) :=
    ((integrableOn_const (C := (1 : ℝ)) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      measurableSet_Ioo)
  refine ⟨hind_int.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
    mul_one]
  have hle_fab : f a ≤ f b := by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hlt).le
  rw [Real.volume_real_Ioo_of_le hle_fab, ← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hab hcont hf' hint, intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  exact (abs_of_nonneg (hnn r hr)).symm

lemma integral_ncard_strictAnti {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hf' : ∀ r ∈ Ioo a b, HasDerivAt f (f' r) r)
    (hint : IntervalIntegrable f' volume a b) (hanti : StrictAntiOn f (Icc a b))
    (hnp : ∀ r ∈ Ioo a b, f' r ≤ 0) :
    Integrable (fun h : ℝ => (({r ∈ Ioo a b | f r = h}).ncard : ℝ)) ∧
      ∫ h : ℝ, (({r ∈ Ioo a b | f r = h}).ncard : ℝ) = ∫ r in Ioo a b, |f' r| := by
  have hneg := integral_ncard_strictMono hab hcont.neg (fun r hr => (hf' r hr).neg) hint.neg
    (fun x hx y hy hxy => neg_lt_neg (hanti hx hy hxy)) (fun r hr => neg_nonneg.mpr (hnp r hr))
  have hncard_eq : (fun h : ℝ => (({r ∈ Ioo a b | f r = h}).ncard : ℝ)) =
      fun h : ℝ => (({r ∈ Ioo a b | (-f) r = -h}).ncard : ℝ) := by
    ext h; congr 2; ext r; simp [neg_inj]
  rw [hncard_eq]
  have hint_neg : Integrable (fun h : ℝ => (({r ∈ Ioo a b | (-f) r = -h}).ncard : ℝ)) :=
    hneg.1.comp_neg
  refine ⟨hint_neg, ?_⟩
  rw [integral_neg_eq_self (fun h : ℝ => (({r ∈ Ioo a b | (-f) r = h}).ncard : ℝ)), hneg.2]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
  simp [abs_neg]

lemma ncard_iUnion_finset {ι α : Type*} (s : Finset ι) (f : ι → Set α)
    (hdisj : Pairwise fun i j => Disjoint (f i) (f j)) (hfin : ∀ i ∈ s, (f i).Finite) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hdisj_i : Disjoint (f i) (⋃ j ∈ s, f j) := by
      rw [Set.disjoint_iUnion₂_right]
      intro j hj
      exact hdisj (fun h => hi (h.symm ▸ hj))
    have hfin_i : (f i).Finite := hfin i (Finset.mem_insert_self i s)
    have hfin_s : (⋃ j ∈ s, f j).Finite :=
      Set.Finite.biUnion s.finite_toSet fun j hj => hfin j (Finset.mem_insert_of_mem hj)
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi, Set.ncard_union_eq hdisj_i hfin_i hfin_s,
      ih (fun j hj => hfin j (Finset.mem_insert_of_mem hj))]

lemma integrableOn_Ioi_rpow_neg {a : ℝ} (ha : 0 < a) {α : ℝ} (hα : 1 < α) :
    IntegrableOn (fun r : ℝ => r ^ (-α)) (Ioi a) ∧
      ∫ r in Ioi a, r ^ (-α) = a ^ (1 - α) / (α - 1) := by
  let g : ℝ → ℝ := fun r => -(r ^ (1 - α)) / (α - 1)
  have hα1 : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
  have h0 : 0 < α - 1 := sub_pos.mpr hα
  have hderiv : ∀ r ∈ Ici a, HasDerivAt g (r ^ (-α)) r := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le ha hr
    have hd : HasDerivAt (fun x : ℝ => x ^ (1 - α)) ((1 - α) * r ^ ((1 - α) - 1)) r :=
      hasDerivAt_rpow_const (Or.inl hr_pos.ne')
    have hd2 : HasDerivAt g (-((1 - α) * r ^ ((1 - α) - 1)) / (α - 1)) r :=
      (hd.neg).div_const (α - 1)
    refine hd2.congr_deriv ?_
    have hexp : (1 - α) - 1 = -α := by ring
    rw [hexp]
    field_simp [hα1]
    ring
  have hnn : ∀ r ∈ Ioi a, 0 ≤ r ^ (-α) := fun r hr =>
    Real.rpow_nonneg (lt_trans ha hr).le _
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => r ^ (-(α - 1))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop h0
    have h2 : g = (fun r : ℝ => -(r ^ (-(α - 1))) / (α - 1)) := by
      ext r; dsimp [g]; congr 2; ring
    rw [h2]
    simpa using (h1.neg).div_const (α - 1)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnn hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn hlim, zero_sub]
  dsimp [g]
  ring

lemma setIntegral_Ioi_split {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi a)) :
    ∫ x in Ioi a, f x = (∫ x in Ioo a b, f x) + ∫ x in Ioi b, f x := by
  have hdisj : Disjoint (Ioo a b) (Ioi b) :=
    Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2, mem_Ioi.mp h2]
  have hdiff : (Ioi a \ {b} : Set ℝ) = Ioo a b ∪ Ioi b := by
    ext x
    simp only [mem_diff, mem_Ioi, mem_singleton_iff, mem_union, mem_Ioo]
    constructor
    · rintro ⟨hx, hne⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
    · rintro (⟨h1, h2⟩ | h)
      · exact ⟨h1, h2.ne⟩
      · exact ⟨by linarith, h.ne'⟩
  have hae : (Ioi a : Set ℝ) =ᵐ[volume] (Ioo a b ∪ Ioi b : Set ℝ) := by
    rw [← hdiff]
    exact (diff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right (volume_singleton : volume ({b} : Set ℝ) = 0))).symm
  rw [setIntegral_congr_set hae, setIntegral_union hdisj measurableSet_Ioi
    (hf.mono_set (fun x hx => hx.1)) (hf.mono_set (Ioi_subset_Ioi hab))]

lemma integral_ncard_finite_zeros :
    ∀ (k : ℕ) {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℝ},
    ContinuousOn f (Icc a b) →
    (∀ r ∈ Ioo a b, HasDerivAt f (f' r) r) →
    ContinuousOn f' (Icc a b) →
    ({r ∈ Ioo a b | f' r = 0}).Finite →
    ({r ∈ Ioo a b | f' r = 0}).ncard ≤ k →
    Integrable (fun h : ℝ => (({r ∈ Ioc a b | f r = h}).ncard : ℝ)) ∧
      ∫ h : ℝ, (({r ∈ Ioc a b | f r = h}).ncard : ℝ) = ∫ r in Ioo a b, |f' r| ∧
      ∀ h : ℝ, {r ∈ Ioc a b | f r = h}.Finite := by
  intro k
  induction k with
  | zero =>
    intro a b hab f f' hcont hf' hcont' hfin hk
    rcases eq_or_lt_of_le hab with rfl | hlt
    · refine ⟨?_, ?_, ?_⟩ <;> simp
    have hle0 : ({r ∈ Ioo a b | f' r = 0}).ncard = 0 := Nat.eq_zero_of_le_zero hk
    have hempty : {r ∈ Ioo a b | f' r = 0} = ∅ := (Set.ncard_eq_zero hfin).mp hle0
    have hno0 : ∀ r ∈ Ioo a b, f' r ≠ 0 := fun r hr hz => by
      have : r ∈ ({r ∈ Ioo a b | f' r = 0} : Set ℝ) := ⟨hr, hz⟩
      rw [hempty] at this
      exact this
    have hioc_ioo : (fun h : ℝ => (({r ∈ Ioc a b | f r = h}).ncard : ℝ)) =ᵐ[volume]
        (fun h : ℝ => (({r ∈ Ioo a b | f r = h}).ncard : ℝ)) := by
      have hsub : {h : ℝ | (({r ∈ Ioc a b | f r = h}).ncard : ℝ) ≠
          (({r ∈ Ioo a b | f r = h}).ncard : ℝ)} ⊆ {f b} := by
        intro h hne
        by_contra hnot
        have heq : {r ∈ Ioc a b | f r = h} = {r ∈ Ioo a b | f r = h} := by
          ext r; simp only [mem_setOf_eq, mem_Ioc, mem_Ioo]; constructor
          · rintro ⟨⟨h1, h2⟩, hfr⟩
            refine ⟨⟨h1, lt_of_le_of_ne h2 ?_⟩, hfr⟩
            rintro rfl; exact hnot hfr.symm
          · rintro ⟨⟨h1, h2⟩, hfr⟩; exact ⟨⟨h1, h2.le⟩, hfr⟩
        exact hne (by rw [heq])
      exact eventuallyEq_iff_exists_mem.mpr ⟨({f b} : Set ℝ)ᶜ, mem_ae_iff.mpr (by simp), fun h hh => by
        by_contra hne; exact hh (hsub hne)⟩
    have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have hint : IntervalIntegrable f' volume a b := hcont'.intervalIntegrable_of_Icc hab
    have hsign : (∀ r ∈ Ioo a b, 0 < f' r) ∨ (∀ r ∈ Ioo a b, f' r < 0) := by
      rcases lt_or_gt_of_ne (hno0 ((a + b) / 2) hmid) with hneg | hpos
      · right
        intro r hr
        have hu_sub : uIcc r ((a + b) / 2) ⊆ Ioo a b := fun c hc =>
          ⟨lt_of_lt_of_le (lt_min hr.1 hmid.1) hc.1, lt_of_le_of_lt hc.2 (max_lt hr.2 hmid.2)⟩
        by_contra hge; push Not at hge
        have hiv := intermediate_value_uIcc (hcont'.mono (hu_sub.trans Ioo_subset_Icc_self))
        have h0m : (0 : ℝ) ∈ uIcc (f' r) (f' ((a + b) / 2)) := by
          rw [uIcc_of_ge (hneg.le.trans hge)]; exact ⟨hneg.le, hge⟩
        obtain ⟨c, hc, hce⟩ := hiv h0m
        exact hno0 c (hu_sub hc) hce
      · left
        intro r hr
        have hu_sub : uIcc r ((a + b) / 2) ⊆ Ioo a b := fun c hc =>
          ⟨lt_of_lt_of_le (lt_min hr.1 hmid.1) hc.1, lt_of_le_of_lt hc.2 (max_lt hr.2 hmid.2)⟩
        by_contra hle; push Not at hle
        have hiv := intermediate_value_uIcc (hcont'.mono (hu_sub.trans Ioo_subset_Icc_self))
        have h0m : (0 : ℝ) ∈ uIcc (f' r) (f' ((a + b) / 2)) := by
          rw [uIcc_of_le (hle.trans hpos.le)]; exact ⟨hle, hpos.le⟩
        obtain ⟨c, hc, hce⟩ := hiv h0m
        exact hno0 c (hu_sub hc) hce
    rcases hsign with hpos | hneg
    · have hmono : StrictMonoOn f (Icc a b) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc a b) hcont fun r hr => ?_
        rw [interior_Icc] at hr
        rw [(hf' r hr).deriv]
        exact hpos r hr
      have hres := integral_ncard_strictMono hab hcont hf' hint hmono fun r hr => (hpos r hr).le
      refine ⟨hres.1.congr hioc_ioo.symm, (integral_congr_ae hioc_ioo).trans hres.2, fun h => ?_⟩
      have hsub : {r ∈ Ioc a b | f r = h} ⊆ {b} ∪ {r ∈ Ioo a b | f r = h} := by
        rintro r ⟨⟨h1, h2⟩, hfr⟩
        rcases eq_or_lt_of_le h2 with rfl | h2'
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨h1, h2'⟩, hfr⟩
      refine ((Set.finite_singleton b).union ?_).subset hsub
      exact Set.Subsingleton.finite fun r1 hr1 r2 hr2 =>
        hmono.injOn (Ioo_subset_Icc_self hr1.1) (Ioo_subset_Icc_self hr2.1) (hr1.2.trans hr2.2.symm)
    · have hanti : StrictAntiOn f (Icc a b) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc a b) hcont fun r hr => ?_
        rw [interior_Icc] at hr
        rw [(hf' r hr).deriv]
        exact hneg r hr
      have hres := integral_ncard_strictAnti hab hcont hf' hint hanti fun r hr => (hneg r hr).le
      refine ⟨hres.1.congr hioc_ioo.symm, (integral_congr_ae hioc_ioo).trans hres.2, fun h => ?_⟩
      have hsub : {r ∈ Ioc a b | f r = h} ⊆ {b} ∪ {r ∈ Ioo a b | f r = h} := by
        rintro r ⟨⟨h1, h2⟩, hfr⟩
        rcases eq_or_lt_of_le h2 with rfl | h2'
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨h1, h2'⟩, hfr⟩
      refine ((Set.finite_singleton b).union ?_).subset hsub
      exact Set.Subsingleton.finite fun r1 hr1 r2 hr2 =>
        hanti.injOn (Ioo_subset_Icc_self hr1.1) (Ioo_subset_Icc_self hr2.1) (hr1.2.trans hr2.2.symm)
  | succ k ih =>
    intro a b hab f f' hcont hf' hcont' hfin hk
    by_cases hzero : ({r ∈ Ioo a b | f' r = 0}).ncard = 0
    · by_cases heq : a = b
      · subst heq; refine ⟨?_, ?_, ?_⟩ <;> simp
      have hle0 : ({r ∈ Ioo a b | f' r = 0}).ncard ≤ 0 := le_of_eq hzero
      have hempty : {r ∈ Ioo a b | f' r = 0} = ∅ := (Set.ncard_eq_zero hfin).mp hzero
      -- Delegate to k = 0 via ih on [a, a] + [a, b]
      have h1 := ih hab hcont hf' hcont' hfin (hle0.trans (Nat.zero_le k))
      exact h1
    have hne : ({r ∈ Ioo a b | f' r = 0}).Nonempty := Set.nonempty_of_ncard_ne_zero hzero
    let S₀ : Finset ℝ := hfin.toFinset
    have hS₀_ne : S₀.Nonempty := hfin.toFinset_nonempty.mpr hne
    let c : ℝ := S₀.min' hS₀_ne
    have hc_mem : c ∈ ({r ∈ Ioo a b | f' r = 0} : Set ℝ) :=
      hfin.mem_toFinset.mp (Finset.min'_mem S₀ hS₀_ne)
    have hc : c ∈ Ioo a b := hc_mem.1
    have hfin_ac : ({r ∈ Ioo a c | f' r = 0}).Finite :=
      hfin.subset fun r hr => ⟨⟨hr.1.1, hr.1.2.trans hc.2⟩, hr.2⟩
    have hemp_ac : ({r ∈ Ioo a c | f' r = 0}).ncard = 0 := by
      refine (Set.ncard_eq_zero hfin_ac).mpr ?_
      ext r
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
      intro hrac hz
      have hmemS : r ∈ S₀ := by
        simpa [S₀] using ⟨⟨hrac.1, hrac.2.trans hc.2⟩, hz⟩
      exact not_le_of_gt hrac.2 (Finset.min'_le S₀ r hmemS)
    have hfin_cb : ({r ∈ Ioo c b | f' r = 0}).Finite :=
      hfin.subset fun r hr => ⟨⟨hc.1.trans hr.1.1, hr.1.2⟩, hr.2⟩
    have hcard_cb : ({r ∈ Ioo c b | f' r = 0}).ncard ≤ k := by
      have hsub : {r ∈ Ioo c b | f' r = 0} ⊆ {r ∈ Ioo a b | f' r = 0} \ {c} := by
        rintro r ⟨⟨h1, h2⟩, hz⟩
        exact ⟨⟨⟨hc.1.trans h1, h2⟩, hz⟩, h1.ne'⟩
      have hle1 := Set.ncard_le_ncard hsub (hfin.subset Set.diff_subset)
      have hdiff := Set.ncard_diff_singleton_of_mem hc_mem
      omega
    have hac_res := ih hc.1.le (hcont.mono (Icc_subset_Icc_right hc.2.le))
      (fun r hr => hf' r ⟨hr.1, hr.2.trans hc.2⟩) (hcont'.mono (Icc_subset_Icc_right hc.2.le))
      hfin_ac (le_trans (le_of_eq hemp_ac) (Nat.zero_le k))
    have hcb_res := ih hc.2.le (hcont.mono (Icc_subset_Icc_left hc.1.le))
      (fun r hr => hf' r ⟨hc.1.trans hr.1, hr.2⟩) (hcont'.mono (Icc_subset_Icc_left hc.1.le))
      hfin_cb hcard_cb
    have hsplit_ncard : ∀ h : ℝ,
        ({r ∈ Ioc a b | f r = h}).ncard =
          ({r ∈ Ioc a c | f r = h}).ncard + ({r ∈ Ioc c b | f r = h}).ncard := by
      intro h
      have hunion : {r ∈ Ioc a b | f r = h} =
          {r ∈ Ioc a c | f r = h} ∪ {r ∈ Ioc c b | f r = h} := by
        ext r; simp only [mem_setOf_eq, mem_union, mem_Ioc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hfr⟩
          rcases le_or_gt r c with hrc | hrc
          · exact Or.inl ⟨⟨h1, hrc⟩, hfr⟩
          · exact Or.inr ⟨⟨hrc, h2⟩, hfr⟩
        · rintro (⟨⟨h1, h2⟩, hfr⟩ | ⟨⟨h1, h2⟩, hfr⟩)
          · exact ⟨⟨h1, h2.trans hc.2.le⟩, hfr⟩
          · exact ⟨⟨hc.1.trans h1, h2⟩, hfr⟩
      have hdisj : Disjoint {r ∈ Ioc a c | f r = h} {r ∈ Ioc c b | f r = h} :=
        Set.disjoint_left.mpr fun r h1 h2 => not_lt_of_ge h1.1.2 h2.1.1
      rw [hunion, Set.ncard_union_eq hdisj (hac_res.2.2 h) (hcb_res.2.2 h)]
    have hsum_fn : (fun h : ℝ => (({r ∈ Ioc a b | f r = h}).ncard : ℝ)) =
        fun h : ℝ => (({r ∈ Ioc a c | f r = h}).ncard : ℝ) +
          (({r ∈ Ioc c b | f r = h}).ncard : ℝ) := by
      ext h; exact_mod_cast hsplit_ncard h
    refine ⟨?_, ?_, ?_⟩
    · rw [hsum_fn]; exact hac_res.1.add hcb_res.1
    · rw [hsum_fn, integral_add hac_res.1 hcb_res.1, hac_res.2.1, hcb_res.2.1]
      have habs : IntervalIntegrable (fun r => |f' r|) volume a b :=
        hcont'.abs.intervalIntegrable_of_Icc hab
      have habs1 : IntervalIntegrable (fun r => |f' r|) volume a c :=
        habs.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ⟨hc.1.le, hc.2.le⟩))
      have habs2 : IntervalIntegrable (fun r => |f' r|) volume c b :=
        habs.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc ⟨hc.1.le, hc.2.le⟩) right_mem_uIcc)
      have hsp := intervalIntegral.integral_add_adjacent_intervals habs1 habs2
      rw [intervalIntegral.integral_of_le hc.1.le, intervalIntegral.integral_of_le hc.2.le,
        intervalIntegral.integral_of_le hab,
        MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.integral_Ioc_eq_integral_Ioo] at hsp
      exact hsp
    · intro h
      have hunion : {r ∈ Ioc a b | f r = h} =
          {r ∈ Ioc a c | f r = h} ∪ {r ∈ Ioc c b | f r = h} := by
        ext r; simp only [mem_setOf_eq, mem_union, mem_Ioc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hfr⟩
          rcases le_or_gt r c with hrc | hrc
          · exact Or.inl ⟨⟨h1, hrc⟩, hfr⟩
          · exact Or.inr ⟨⟨hrc, h2⟩, hfr⟩
        · rintro (⟨⟨h1, h2⟩, hfr⟩ | ⟨⟨h1, h2⟩, hfr⟩)
          · exact ⟨⟨h1, h2.trans hc.2.le⟩, hfr⟩
          · exact ⟨⟨hc.1.trans h1, h2⟩, hfr⟩
      rw [hunion]
      exact (hac_res.2.2 h).union (hcb_res.2.2 h)

end ElementaryIntegrals

section BranchConstruction

private noncomputable def arm_σ (b : Bool) : ℝ := if b then -1 else 1

private noncomputable def arm_φ₀ (n : ℕ) (j : Bool × Fin n) : ℝ :=
  ((if j.1 then 1 else 0 : ℝ) + 2 * (j.2 : ℝ)) * Real.pi / (n : ℝ)

private noncomputable def arm_ω (n : ℕ) (j : Bool × Fin n) : ℂ :=
  Complex.exp ((arm_φ₀ n j : ℂ) * Complex.I)

private lemma arm_σ_sq (b : Bool) : arm_σ b ^ 2 = 1 := by
  cases b <;> norm_num [arm_σ]

private lemma arm_σ_abs (b : Bool) : |arm_σ b| = 1 := by
  cases b <;> norm_num [arm_σ]

private lemma arm_σ_ne_zero (b : Bool) : (arm_σ b : ℂ) ≠ 0 := by
  cases b <;> simp [arm_σ]

private lemma norm_arm_σ (b : Bool) : ‖(arm_σ b : ℂ)‖ = 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, arm_σ_abs]

private lemma norm_arm_ω (n : ℕ) (j : Bool × Fin n) : ‖arm_ω n j‖ = 1 := by
  dsimp [arm_ω]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma arm_ω_pow {n : ℕ} (hn : 1 ≤ n) (j : Bool × Fin n) :
    (arm_ω n j) ^ n = (arm_σ j.1 : ℂ) := by
  dsimp [arm_ω, arm_φ₀]
  rw [← Complex.exp_nat_mul]
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : (n : ℂ) * (((((if j.1 then 1 else 0 : ℝ) + 2 * (j.2 : ℝ)) * Real.pi / (n : ℝ) : ℝ) : ℂ) *
      Complex.I) =
      (((if j.1 then 1 else 0 : ℝ) : ℂ) * Real.pi * Complex.I) +
        (j.2 : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hn_ne]
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  cases j.1 <;> simp [arm_σ]

private lemma arm_ω_inj {n : ℕ} (hn : 1 ≤ n) (b : Bool) :
    Function.Injective (fun k : Fin n => arm_ω n (b, k)) := by
  intro k₁ k₂ h
  dsimp [arm_ω] at h
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨m, hm⟩ := h
  have h1 : arm_φ₀ n (b, k₁) - arm_φ₀ n (b, k₂) = 2 * (m : ℝ) * Real.pi := by
    have hre := congr_arg Complex.im hm
    norm_num [Complex.add_im, Complex.mul_im] at hre
    linarith
  have h2 : (((k₁ : ℝ) - (k₂ : ℝ)) : ℝ) = (m : ℝ) * (n : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h3 : (2 * ((k₁ : ℝ) - (k₂ : ℝ)) * Real.pi) / (n : ℝ) = 2 * (m : ℝ) * Real.pi := by
      calc (2 * ((k₁ : ℝ) - (k₂ : ℝ)) * Real.pi) / (n : ℝ)
          = arm_φ₀ n (b, k₁) - arm_φ₀ n (b, k₂) := by dsimp [arm_φ₀]; ring
        _ = 2 * (m : ℝ) * Real.pi := h1
    field_simp [hn_pos.ne', hpi] at h3 ⊢
    linarith
  have hk1 : (k₁ : ℝ) < (n : ℝ) := by exact_mod_cast k₁.isLt
  have hk2 : (k₂ : ℝ) < (n : ℝ) := by exact_mod_cast k₂.isLt
  have hbd : |(m : ℝ)| < 1 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hdiff : |(k₁ : ℝ) - (k₂ : ℝ)| < (n : ℝ) := by
      rw [abs_lt]; constructor <;> linarith [show (0 : ℝ) ≤ (k₁ : ℝ) by positivity,
        show (0 : ℝ) ≤ (k₂ : ℝ) by positivity]
    rw [h2, abs_mul, abs_of_pos hn_pos] at hdiff
    rw [← div_lt_one hn_pos] at hdiff; rwa [mul_div_cancel_right₀ _ hn_pos.ne'] at hdiff
  have hm0 : m = 0 := by
    have hlt := abs_lt.mp hbd
    have hm1 : (-1 : ℤ) < m := by exact_mod_cast hlt.1
    have hm2 : m < (1 : ℤ) := by exact_mod_cast hlt.2
    omega
  rw [hm0, Int.cast_zero, zero_mul, sub_eq_zero] at h2
  exact Fin.ext (Nat.cast_injective h2)

private lemma X_pow_sub_C_eq_prod {n : ℕ} (hn : 1 ≤ n) (b : Bool) :
    (X ^ n - C (arm_σ b : ℂ) : ℂ[X]) = ∏ k : Fin n, (X - C (arm_ω n (b, k))) := by
  let p : ℂ[X] := X ^ n - C (arm_σ b : ℂ)
  have hp_mon : p.Monic := monic_X_pow_sub_C _ (by omega)
  have hp_deg : p.natDegree = n := natDegree_X_pow_sub_C
  have hp_sp : p.Splits := IsAlgClosed.splits p
  have hp_card : p.roots.card = n := by rw [← hp_deg]; exact hp_sp.natDegree_eq_card_roots.symm
  let S : Finset ℂ := Finset.univ.map ⟨fun k : Fin n => arm_ω n (b, k), arm_ω_inj hn b⟩
  have hS_card : S.card = n := by simp [S]
  have hS_sub : S.val ≤ p.roots := by
    rw [Multiset.le_iff_count]
    intro z
    by_cases hz : z ∈ S
    · have hz_root : p.IsRoot z := by
        simp only [S, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and] at hz
        obtain ⟨k, rfl⟩ := hz
        simp [p, arm_ω_pow hn]
      have hz_mem : z ∈ p.roots := (mem_roots hp_mon.ne_zero).mpr hz_root
      have hcnt1 : S.val.count z = 1 := Multiset.count_eq_one_of_mem S.nodup hz
      have hcnt2 : 1 ≤ p.roots.count z := Multiset.count_pos.mpr hz_mem
      omega
    · have hcnt0 : S.val.count z = 0 := Multiset.count_eq_zero.mpr hz
      omega
  have hroots_eq : p.roots = S.val := by
    symm
    exact Multiset.eq_of_le_of_card_le hS_sub (by simp [hp_card, hS_card])
  have hprod := hp_sp.eq_prod_roots_of_monic hp_mon
  change p = _
  rw [hprod, hroots_eq]
  simp only [S, Finset.map_val, Multiset.map_map, Function.comp_def]
  change (Multiset.map (fun k : Fin n => X - C (arm_ω n (b, k))) Finset.univ.val).prod = _
  rfl

private lemma monic_eval_norm_le_bound {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, ‖Q.eval z‖ ≤ R → ‖z‖ ≤ M := by
  let B : ℝ := ∑ k ∈ Finset.range n, ‖Q.coeff k‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨max 1 (B + max R 0 + 1), by positivity, fun z hz => ?_⟩
  by_cases hz1 : ‖z‖ ≤ 1
  · exact le_trans hz1 (le_max_left _ _)
  push Not at hz1
  have hsplit : Q.eval z = z ^ n + ∑ k ∈ Finset.range n, Q.coeff k * z ^ k := by
    rw [eval_eq_sum_range, hQd, Finset.sum_range_succ, ← hQd, hQm.coeff_natDegree, hQd]
    simp [add_comm]
  have hrem_le : ‖∑ k ∈ Finset.range n, Q.coeff k * z ^ k‖ ≤ B * ‖z‖ ^ (n - 1) := by
    calc ‖∑ k ∈ Finset.range n, Q.coeff k * z ^ k‖
        ≤ ∑ k ∈ Finset.range n, ‖Q.coeff k * z ^ k‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.range n, ‖Q.coeff k‖ * ‖z‖ ^ k := by simp [norm_mul, norm_pow]
      _ ≤ ∑ k ∈ Finset.range n, ‖Q.coeff k‖ * ‖z‖ ^ (n - 1) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_range] at hk
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1.le (by omega)) (norm_nonneg _)
      _ = B * ‖z‖ ^ (n - 1) := by rw [← Finset.sum_mul]
  have hge_pow : ‖z‖ ^ (n - 1) * (‖z‖ - B) ≤ ‖Q.eval z‖ := by
    have htri := norm_sub_le (z ^ n) (-(∑ k ∈ Finset.range n, Q.coeff k * z ^ k))
    have heq : z ^ n - (-(∑ k ∈ Finset.range n, Q.coeff k * z ^ k)) = Q.eval z := by
      rw [sub_neg_eq_add, hsplit]
    rw [heq, norm_neg] at htri
    have hpow_n : ‖z‖ ^ n = ‖z‖ ^ (n - 1) * ‖z‖ := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
    calc ‖z‖ ^ (n - 1) * (‖z‖ - B)
        = ‖z‖ ^ n - B * ‖z‖ ^ (n - 1) := by rw [hpow_n]; ring
      _ ≤ ‖z ^ n‖ - ‖∑ k ∈ Finset.range n, Q.coeff k * z ^ k‖ := by
          rw [norm_pow]; linarith [hrem_le]
      _ ≤ ‖Q.eval z‖ := by
          have htri2 := norm_add_le (Q.eval z) (-(∑ k ∈ Finset.range n, Q.coeff k * z ^ k))
          have hadd : Q.eval z + -(∑ k ∈ Finset.range n, Q.coeff k * z ^ k) = z ^ n := by
            rw [hsplit]; ring
          rw [hadd, norm_neg] at htri2
          linarith
  by_cases hzB : ‖z‖ ≤ B
  · exact le_trans hzB (le_trans (by linarith [le_max_right R 0]) (le_max_right _ _))
  push Not at hzB
  have h1pow : (1 : ℝ) ≤ ‖z‖ ^ (n - 1) := one_le_pow₀ hz1.le
  have hlin : ‖z‖ - B ≤ ‖z‖ ^ (n - 1) * (‖z‖ - B) :=
    le_mul_of_one_le_left (sub_pos.mpr hzB).le h1pow
  have hbd : ‖z‖ - B ≤ max R 0 := le_trans (le_trans hlin hge_pow) (le_trans hz (le_max_left R 0))
  exact le_trans (by linarith) (le_max_right _ _)

private lemma hasStrictDerivAt_poly_eval (Q : ℂ[X]) (z : ℂ) :
    HasStrictDerivAt (fun w => Q.eval w) (Q.derivative.eval z) z := by
  have ha := (AnalyticOnNhd.eval_polynomial Q z trivial).hasStrictDerivAt
  rwa [Polynomial.deriv] at ha

private lemma poly_deriv_ne_zero_of_one_lt {Q : ℂ[X]}
    (hQcv : ∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1) {z : ℂ}
    (hz : 1 < ‖Q.eval z‖) : Q.derivative.eval z ≠ 0 := by
  intro h0
  exact not_le_of_gt hz (hQcv z h0)

private lemma lift_unique_right {Q : ℂ[X]}
    (hQcv : ∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1)
    {a b r₀ : ℝ} (hr₀ : r₀ ∈ Icc a b)
    {γ : ℝ → ℂ} (hγ_cont : ContinuousOn γ (Icc a b)) (hγ_gt : ∀ r ∈ Icc a b, 1 < ‖γ r‖)
    {z₁ z₂ : ℝ → ℂ} (hz₁c : ContinuousOn z₁ (Icc a b)) (hz₂c : ContinuousOn z₂ (Icc a b))
    (hz₁e : ∀ r ∈ Icc a b, Q.eval (z₁ r) = γ r) (hz₂e : ∀ r ∈ Icc a b, Q.eval (z₂ r) = γ r)
    (heq₀ : z₁ r₀ = z₂ r₀) : ∀ r ∈ Icc r₀ b, z₁ r = z₂ r := by
  let T : Set ℝ := {t ∈ Icc r₀ b | ∀ u ∈ Icc r₀ t, z₁ u = z₂ u}
  have hr₀_mem : r₀ ∈ T := ⟨⟨le_rfl, hr₀.2⟩, fun u hu => by
    have : u = r₀ := le_antisymm hu.2 hu.1
    subst this; exact heq₀⟩
  have hT_ne : T.Nonempty := ⟨r₀, hr₀_mem⟩
  have hT_bdd : BddAbove T := ⟨b, fun _ ht => ht.1.2⟩
  let t : ℝ := sSup T
  have ht_ge : r₀ ≤ t := le_csSup hT_bdd hr₀_mem
  have ht_le : t ≤ b := csSup_le hT_ne fun _ ht => ht.1.2
  have ht_icc : t ∈ Icc a b := ⟨le_trans hr₀.1 ht_ge, ht_le⟩
  have ht_eq : z₁ t = z₂ t := by
    rcases eq_or_lt_of_le ht_ge with htr | hlt
    · rw [← htr]; exact heq₀
    · let u : ℕ → ℝ := fun k => t - (t - r₀) / ((k + 2 : ℕ) : ℝ)
      have hu_mem : ∀ k : ℕ, u k ∈ Icc a b := fun k => by
        have hpos : 0 < ((k + 2 : ℕ) : ℝ) := by positivity
        have hle1 : (t - r₀) / ((k + 2 : ℕ) : ℝ) ≤ t - r₀ :=
          div_le_self (sub_pos.mpr hlt).le (by exact_mod_cast (by omega : 1 ≤ k + 2))
        have hlt_u : u k < t := by dsimp [u]; linarith [div_pos (sub_pos.mpr hlt) hpos]
        exact ⟨le_trans hr₀.1 (by dsimp [u]; linarith), le_trans hlt_u.le ht_le⟩
      have hu_eq : ∀ k : ℕ, z₁ (u k) = z₂ (u k) := fun k => by
        have hpos : 0 < ((k + 2 : ℕ) : ℝ) := by positivity
        have hlt_u : u k < t := by dsimp [u]; linarith [div_pos (sub_pos.mpr hlt) hpos]
        obtain ⟨s, hsT, hsu⟩ := exists_lt_of_lt_csSup hT_ne hlt_u
        have hle1 : (t - r₀) / ((k + 2 : ℕ) : ℝ) ≤ t - r₀ :=
          div_le_self (sub_pos.mpr hlt).le (by exact_mod_cast (by omega : 1 ≤ k + 2))
        exact hsT.2 (u k) ⟨by dsimp [u]; linarith, hsu.le⟩
      have hu_lim : Tendsto u atTop (𝓝[Icc a b] t) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall hu_mem⟩
        have h0 : Tendsto (fun k : ℕ => (t - r₀) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
          have hinv : Tendsto (fun k : ℕ => ((k + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
            (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2) |> tendsto_inv_atTop_zero.comp
          simpa [div_eq_mul_inv] using hinv.const_mul (t - r₀)
        simpa [u] using tendsto_const_nhds.sub h0
      have h1 : Tendsto (fun k => z₁ (u k)) atTop (𝓝 (z₁ t)) :=
        (hz₁c t ht_icc).tendsto.comp hu_lim
      have h2 : Tendsto (fun k => z₂ (u k)) atTop (𝓝 (z₂ t)) :=
        (hz₂c t ht_icc).tendsto.comp hu_lim
      have h1' : Tendsto (fun k => z₂ (u k)) atTop (𝓝 (z₁ t)) :=
        h1.congr fun k => hu_eq k
      exact tendsto_nhds_unique h1' h2
  have ht_all : t ∈ T := by
    refine ⟨⟨ht_ge, ht_le⟩, fun u hu => ?_⟩
    rcases eq_or_lt_of_le hu.2 with rfl | hut
    · exact ht_eq
    · obtain ⟨s, hsT, hsu⟩ := exists_lt_of_lt_csSup hT_ne hut
      exact hsT.2 u ⟨hu.1, hsu.le⟩
  have htb : t = b := by
    by_contra hne
    have hltb : t < b := lt_of_le_of_ne ht_le hne
    have hne0 : Q.derivative.eval (z₁ t) ≠ 0 := by
      apply poly_deriv_ne_zero_of_one_lt hQcv
      rw [hz₁e t ht_icc]
      exact hγ_gt t ht_icc
    let hStrict := hasStrictDerivAt_poly_eval Q (z₁ t)
    let e := (hStrict.hasStrictFDerivAt_equiv hne0).toOpenPartialHomeomorph (fun w => Q.eval w)
    have hsrc1 : z₁ t ∈ e.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
    have hsrc2 : z₂ t ∈ e.source := by rw [← ht_eq]; exact hsrc1
    have hop : e.source ∈ 𝓝 (z₁ t) := e.open_source.mem_nhds hsrc1
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hop
    have hcont1 : ∀ᶠ u in 𝓝[Icc a b] t, z₁ u ∈ Metric.ball (z₁ t) δ :=
      (hz₁c t ht_icc) (Metric.ball_mem_nhds (z₁ t) hδ_pos)
    have hcont2 : ∀ᶠ u in 𝓝[Icc a b] t, z₂ u ∈ Metric.ball (z₁ t) δ := by
      rw [ht_eq]
      exact (hz₂c t ht_icc) (Metric.ball_mem_nhds (z₂ t) hδ_pos)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hcont1 hcont2
    obtain ⟨δ₁, hδ₁, h1⟩ := hcont1
    obtain ⟨δ₂, hδ₂, h2⟩ := hcont2
    let δ₀ : ℝ := min (min δ₁ δ₂) (b - t) / 2
    have hδ₀ : 0 < δ₀ := by positivity
    let t₁ : ℝ := t + δ₀
    have ht₁_mem : t₁ ∈ T := by
      refine ⟨⟨by linarith, by dsimp [t₁, δ₀]; linarith [min_le_right (min δ₁ δ₂) (b - t)]⟩, ?_⟩
      intro u hu
      rcases le_or_gt u t with hut | htu
      · exact ht_all.2 u ⟨hu.1, hut⟩
      · have hu_icc : u ∈ Icc a b := ⟨le_trans hr₀.1 hu.1, by
          dsimp [t₁, δ₀] at hu
          linarith [hu.2, min_le_right (min δ₁ δ₂) (b - t)]⟩
        have hdist : dist u t < min δ₁ δ₂ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr htu)]
          dsimp [t₁, δ₀] at hu ⊢
          linarith [hu.2, min_le_left (min δ₁ δ₂) (b - t)]
        have hz1_src : z₁ u ∈ e.source := hball (h1 (lt_of_lt_of_le hdist (min_le_left _ _)) hu_icc)
        have hz2_src : z₂ u ∈ e.source := hball (h2 (lt_of_lt_of_le hdist (min_le_right _ _)) hu_icc)
        have heval : (e : ℂ → ℂ) (z₁ u) = (e : ℂ → ℂ) (z₂ u) := by
          change Q.eval (z₁ u) = Q.eval (z₂ u)
          rw [hz₁e u hu_icc, hz₂e u hu_icc]
        exact e.injOn hz1_src hz2_src heval
    have hle_t : t₁ ≤ t := le_csSup hT_bdd ht₁_mem
    dsimp [t₁] at hle_t
    linarith
  rw [htb] at ht_all
  exact ht_all.2

private lemma lift_unique_Icc {Q : ℂ[X]}
    (hQcv : ∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1)
    {a b r₀ : ℝ} (hr₀ : r₀ ∈ Icc a b)
    {γ : ℝ → ℂ} (hγ_cont : ContinuousOn γ (Icc a b)) (hγ_gt : ∀ r ∈ Icc a b, 1 < ‖γ r‖)
    {z₁ z₂ : ℝ → ℂ} (hz₁c : ContinuousOn z₁ (Icc a b)) (hz₂c : ContinuousOn z₂ (Icc a b))
    (hz₁e : ∀ r ∈ Icc a b, Q.eval (z₁ r) = γ r) (hz₂e : ∀ r ∈ Icc a b, Q.eval (z₂ r) = γ r)
    (heq₀ : z₁ r₀ = z₂ r₀) : EqOn z₁ z₂ (Icc a b) := by
  intro r hr
  rcases le_or_gt r₀ r with hge | hlt
  · exact lift_unique_right hQcv hr₀ hγ_cont hγ_gt hz₁c hz₂c hz₁e hz₂e heq₀ r ⟨hge, hr.2⟩
  · have hmap : MapsTo Neg.neg (Icc (-b) (-a)) (Icc a b) := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hneg_r₀ : -r₀ ∈ Icc (-b) (-a) := ⟨by linarith [hr₀.2], by linarith [hr₀.1]⟩
    have hright := lift_unique_right hQcv hneg_r₀
      (hγ_cont.comp continuous_neg.continuousOn hmap)
      (fun s hs => hγ_gt (-s) (hmap hs))
      (hz₁c.comp continuous_neg.continuousOn hmap)
      (hz₂c.comp continuous_neg.continuousOn hmap)
      (fun s hs => hz₁e (-s) (hmap hs))
      (fun s hs => hz₂e (-s) (hmap hs))
      (by simp [heq₀])
      (-r) ⟨by linarith, by linarith [hr.1]⟩
    simpa using hright

private lemma exists_branch_from_root {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n)
    (hQcv : ∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1)
    {σ : ℂ} (hσ : ‖σ‖ = 1) {z₀ : ℂ} (hz₀ : Q.eval z₀ = σ * (2 : ℂ)) :
    ∃ z : ℝ → ℂ, ContinuousOn z (Ici 2) ∧ AnalyticOnNhd ℝ z (Ioi 2) ∧
      z 2 = z₀ ∧ (∀ r ∈ Ici (2 : ℝ), Q.eval (z r) = σ * (r : ℂ)) ∧
      (∀ r ∈ Ioi (2 : ℝ), HasDerivAt z (σ / Q.derivative.eval (z r)) r) := by
  let γ : ℝ → ℂ := fun r => σ * (r : ℂ)
  have hγ_cont : Continuous γ := continuous_const.mul Complex.continuous_ofReal
  have hγ_gt : ∀ {a b : ℝ}, 1 < a → ∀ r ∈ Icc a b, 1 < ‖γ r‖ := by
    intro a b ha r hr
    dsimp [γ]
    rw [norm_mul, hσ, one_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.1])]
    exact lt_of_lt_of_le ha hr.1
  let S_good : Set ℝ := {b : ℝ | 2 ≤ b ∧ ∃ z : ℝ → ℂ, ContinuousOn z (Icc 2 b) ∧
    z 2 = z₀ ∧ ∀ r ∈ Icc 2 b, Q.eval (z r) = σ * (r : ℂ)}
  have h2_mem : (2 : ℝ) ∈ S_good := ⟨le_rfl, fun _ => z₀, continuousOn_const, rfl, fun r hr => by
    have : r = 2 := le_antisymm hr.2 hr.1
    subst this; exact hz₀⟩
  have h_unbdd : ¬ BddAbove S_good := by
    intro hbdd
    let b_ast : ℝ := sSup S_good
    have hb_ge2 : 2 ≤ b_ast := le_csSup hbdd h2_mem
    obtain ⟨M, hM0, hM⟩ := monic_eval_norm_le_bound hn hQm hQd b_ast
    have hK : IsCompact (Metric.closedBall (0 : ℂ) M) := isCompact_closedBall 0 M
    have hseq : ∀ k : ℕ, ∃ b ∈ S_good, b_ast - 1 / ((k + 1 : ℕ) : ℝ) < b ∧ b ≤ b_ast := by
      intro k
      have hpos : 0 < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
      obtain ⟨b, hbS, hblt⟩ := exists_lt_of_lt_csSup ⟨2, h2_mem⟩ (by linarith : b_ast - 1 / ((k + 1 : ℕ) : ℝ) < b_ast)
      exact ⟨b, hbS, hblt, le_csSup hbdd hbS⟩
    let b_seq : ℕ → ℝ := fun k => (hseq k).choose
    have hb_mem : ∀ k : ℕ, b_seq k ∈ S_good := fun k => (hseq k).choose_spec.1
    have hb_gt : ∀ k : ℕ, b_ast - 1 / ((k + 1 : ℕ) : ℝ) < b_seq k := fun k => (hseq k).choose_spec.2.1
    have hb_le : ∀ k : ℕ, b_seq k ≤ b_ast := fun k => (hseq k).choose_spec.2.2
    let z_seq : ℕ → ℝ → ℂ := fun k => (hb_mem k).2.choose
    have hz_prop : ∀ k : ℕ, ContinuousOn (z_seq k) (Icc 2 (b_seq k)) ∧ z_seq k 2 = z₀ ∧
        ∀ r ∈ Icc 2 (b_seq k), Q.eval (z_seq k r) = σ * (r : ℂ) :=
      fun k => (hb_mem k).2.choose_spec
    let w_seq : ℕ → ℂ := fun k => z_seq k (b_seq k)
    have hw_mem : ∀ k : ℕ, w_seq k ∈ Metric.closedBall (0 : ℂ) M := by
      intro k
      rw [mem_closedBall_zero_iff]
      apply hM
      have hev := (hz_prop k).2.2 (b_seq k) ⟨(hb_mem k).1, le_rfl⟩
      rw [hev, norm_mul, hσ, one_mul, Complex.norm_real, Real.norm_of_nonneg (le_trans zero_le_two (hb_mem k).1)]
      exact hb_le k
    obtain ⟨w_ast, _, φ, hφ_mono, hφ_lim⟩ := hK.tendsto_subseq hw_mem
    have hb_lim : Tendsto b_seq atTop (𝓝 b_ast) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
        (fun k => (hb_gt k).le) hb_le
      have h0 : Tendsto (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
        have hinv : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
        simpa [one_div] using hinv
      simpa using tendsto_const_nhds.sub h0
    have hQ_ast : Q.eval w_ast = σ * (b_ast : ℂ) := by
      have h1 : Tendsto (fun k => Q.eval (w_seq (φ k))) atTop (𝓝 (Q.eval w_ast)) :=
        Q.continuous.continuousAt.tendsto.comp hφ_lim
      have h2 : Tendsto (fun k => Q.eval (w_seq (φ k))) atTop (𝓝 (σ * (b_ast : ℂ))) := by
        have heq : (fun k => Q.eval (w_seq (φ k))) = fun k => σ * (b_seq (φ k) : ℂ) := by
          ext k; exact (hz_prop (φ k)).2.2 (b_seq (φ k)) ⟨(hb_mem (φ k)).1, le_rfl⟩
        rw [heq]
        exact (hγ_cont.continuousAt.tendsto).comp (hb_lim.comp hφ_mono.tendsto_atTop)
      exact tendsto_nhds_unique h1 h2
    have hne0 : Q.derivative.eval w_ast ≠ 0 := by
      apply poly_deriv_ne_zero_of_one_lt hQcv
      rw [hQ_ast, norm_mul, hσ, one_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    let hStrict := hasStrictDerivAt_poly_eval Q w_ast
    let e := (hStrict.hasStrictFDerivAt_equiv hne0).toOpenPartialHomeomorph (fun w => Q.eval w)
    have hw_src : w_ast ∈ e.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
    have hγ_tgt : σ * (b_ast : ℂ) ∈ e.target := by
      rw [← hQ_ast]
      exact HasStrictFDerivAt.image_mem_toOpenPartialHomeomorph_target _
    have htgt_pre : γ ⁻¹' e.target ∈ 𝓝 b_ast :=
      hγ_cont.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hγ_tgt)
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp htgt_pre
    have hev_src : ∀ᶠ k in atTop, w_seq (φ k) ∈ e.source :=
      hφ_lim (e.open_source.mem_nhds hw_src)
    have hev_near : ∀ᶠ k in atTop, b_ast - δ / 2 < b_seq (φ k) :=
      (hb_lim.comp hφ_mono.tendsto_atTop) (Ioi_mem_nhds (by linarith))
    obtain ⟨k₀, hk₀_src, hk₀_near⟩ := (hev_src.and hev_near).exists
    let bk : ℝ := b_seq (φ k₀)
    let zk : ℝ → ℂ := z_seq (φ k₀)
    let b_new : ℝ := b_ast + δ / 2
    have hbk_le : bk ≤ b_new := by dsimp [bk, b_new]; linarith [hb_le (φ k₀)]
    have hmap_tgt : MapsTo γ (Icc bk b_new) e.target := by
      intro t ht
      apply hδ_ball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1, hk₀_near], by dsimp [b_new] at ht; linarith [ht.2]⟩
    have hsymm_bk : e.symm (σ * (bk : ℂ)) = zk bk := by
      have hq : Q.eval (zk bk) = σ * (bk : ℂ) := (hz_prop (φ k₀)).2.2 bk ⟨(hb_mem (φ k₀)).1, le_rfl⟩
      have h1 : e (zk bk) = σ * (bk : ℂ) := hq
      rw [← h1]
      exact e.left_inv hk₀_src
    let z_new : ℝ → ℂ := fun t => if t ≤ bk then zk t else e.symm (γ t)
    have hcont_left : ContinuousOn z_new (Icc 2 bk) :=
      (hz_prop (φ k₀)).1.congr fun t ht => by dsimp only [z_new]; rw [if_pos ht.2]
    have hcont_right : ContinuousOn z_new (Icc bk b_new) := by
      have hcomp : ContinuousOn (fun t => e.symm (γ t)) (Icc bk b_new) :=
        e.continuousOn_symm.comp hγ_cont.continuousOn hmap_tgt
      refine hcomp.congr fun t ht => ?_
      dsimp [z_new]
      by_cases hle : t ≤ bk
      · have htb : t = bk := le_antisymm hle ht.1
        subst htb
        rw [if_pos le_rfl]
        exact hsymm_bk.symm
      · rw [if_neg hle]
    have hunion : Icc 2 b_new = Icc 2 bk ∪ Icc bk b_new := by
      ext t; simp only [mem_Icc, mem_union]
      constructor
      · intro ⟨h1, h2⟩
        rcases le_or_gt t bk with h | h
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨h.le, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans hbk_le⟩
        · exact ⟨(hb_mem (φ k₀)).1.trans h1, h2⟩
    have hcont_new : ContinuousOn z_new (Icc 2 b_new) := by
      rw [hunion]
      exact hcont_left.union_of_isClosed hcont_right isClosed_Icc isClosed_Icc
    have hz_new_mem : b_new ∈ S_good := by
      refine ⟨by dsimp [b_new]; linarith, z_new, hcont_new, ?_, ?_⟩
      · dsimp only [z_new]; rw [if_pos (hb_mem (φ k₀)).1]; exact (hz_prop (φ k₀)).2.1
      · intro t ht
        dsimp [z_new]
        split_ifs with hle
        · exact (hz_prop (φ k₀)).2.2 t ⟨ht.1, hle⟩
        · have ht_mem : t ∈ Icc bk b_new := ⟨le_of_not_ge hle, ht.2⟩
          exact e.right_inv (hmap_tgt ht_mem)
    have hle_ast : b_new ≤ b_ast := le_csSup hbdd hz_new_mem
    dsimp [b_new] at hle_ast
    linarith
  have hex_ge : ∀ r : ℝ, 2 ≤ r → ∃ b ∈ S_good, r < b := fun r _ =>
    not_bddAbove_iff.mp h_unbdd r
  let z : ℝ → ℂ := fun r => if hr : 2 ≤ r then (hex_ge r hr).choose_spec.1.2.choose r else 0
  have hz_agree : ∀ b ∈ S_good, ∀ zb : ℝ → ℂ, ContinuousOn zb (Icc 2 b) → zb 2 = z₀ →
      (∀ r ∈ Icc 2 b, Q.eval (zb r) = σ * (r : ℂ)) → EqOn z zb (Icc 2 b) := by
    intro b hb zb hzc hz2 hze r hr
    have hr2 : 2 ≤ r := hr.1
    have hb' := (hex_ge r hr2).choose_spec.1
    let b' := (hex_ge r hr2).choose
    let z' := hb'.2.choose
    have hz'p := hb'.2.choose_spec
    have hrb' : r < b' := (hex_ge r hr2).choose_spec.2
    have hmin_eq : z r = z' r := by dsimp [z, b', z']; exact dif_pos hr2
    rw [hmin_eq]
    let m := min b b'
    have hrm : r ∈ Icc 2 m := ⟨hr2, le_min hr.2 hrb'.le⟩
    have h2m : (2 : ℝ) ∈ Icc 2 m := ⟨le_rfl, le_min hb.1 hb'.1⟩
    exact lift_unique_Icc hQcv h2m hγ_cont.continuousOn (hγ_gt (by norm_num))
      (hz'p.1.mono (Icc_subset_Icc_right (min_le_right _ _)))
      (hzc.mono (Icc_subset_Icc_right (min_le_left _ _)))
      (fun u hu => hz'p.2.2 u ⟨hu.1, hu.2.trans (min_le_right _ _)⟩)
      (fun u hu => hze u ⟨hu.1, hu.2.trans (min_le_left _ _)⟩)
      (by rw [hz'p.2.1, hz2]) hrm
  have hz_eval : ∀ r ∈ Ici (2 : ℝ), Q.eval (z r) = σ * (r : ℂ) := by
    intro r hr
    have hr2 : 2 ≤ r := hr
    have hb' := (hex_ge r hr2).choose_spec.1
    have hrb' : r < (hex_ge r hr2).choose := (hex_ge r hr2).choose_spec.2
    have hsp := hb'.2.choose_spec
    change Q.eval (if hr' : 2 ≤ r then (hex_ge r hr').choose_spec.1.2.choose r else 0) = _
    rw [dif_pos hr2]
    exact hsp.2.2 r ⟨hr2, hrb'.le⟩
  have hz_2 : z 2 = z₀ := by
    have h2mem := h2_mem
    exact hz_agree 2 h2mem (fun _ => z₀) continuousOn_const rfl (fun r hr => by
      have : r = 2 := le_antisymm hr.2 hr.1; subst this; exact hz₀) (left_mem_Icc.mpr le_rfl)
  have hz_cont_icc : ∀ b : ℝ, 2 ≤ b → ContinuousOn z (Icc 2 b) := by
    intro b hb
    obtain ⟨b', hb'S, hlt'⟩ := hex_ge b hb
    let z' := hb'S.2.choose
    have hz'p := hb'S.2.choose_spec
    exact (hz'p.1.mono (Icc_subset_Icc_right hlt'.le)).congr
      fun {r} hr => hz_agree b' hb'S z' hz'p.1 hz'p.2.1 hz'p.2.2 ⟨hr.1, hr.2.trans hlt'.le⟩
  have hz_cont : ContinuousOn z (Ici 2) := by
    intro r hr
    have hnhds : Icc 2 (r + 1) ∈ nhdsWithin r (Ici 2) := by
      refine mem_nhdsWithin.mpr ⟨Iio (r + 1), isOpen_Iio, mem_Iio.mpr (by linarith), ?_⟩
      rintro u ⟨hu1, hu2⟩
      exact ⟨mem_Ici.mp hu2, le_of_lt (mem_Iio.mp hu1)⟩
    exact ((hz_cont_icc (r + 1) (by linarith [mem_Ici.mp hr])) r ⟨mem_Ici.mp hr, by linarith⟩).mono_of_mem_nhdsWithin hnhds
  have hz_an_der : ∀ r₀ ∈ Ioi (2 : ℝ), AnalyticAt ℝ z r₀ ∧
      HasDerivAt z (σ / Q.derivative.eval (z r₀)) r₀ := by
    intro r₀ hr₀
    have hr₀_ici : r₀ ∈ Ici (2 : ℝ) := (mem_Ioi.mp hr₀).le
    have hne0 : Q.derivative.eval (z r₀) ≠ 0 := by
      apply poly_deriv_ne_zero_of_one_lt hQcv
      rw [hz_eval r₀ hr₀_ici, norm_mul, hσ, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [mem_Ioi.mp hr₀])]
      exact lt_trans one_lt_two hr₀
    have ha_poly : AnalyticAt ℂ (fun w => Q.eval w) (z r₀) :=
      AnalyticOnNhd.eval_polynomial Q (z r₀) trivial
    have hder_ne : deriv (fun w => Q.eval w) (z r₀) ≠ 0 := by
      rwa [Polynomial.deriv]
    let g := ha_poly.hasStrictDerivAt.localInverse (fun w => Q.eval w)
      (deriv (fun w => Q.eval w) (z r₀)) (z r₀) hder_ne
    have hg_an : AnalyticAt ℝ g (σ * (r₀ : ℂ)) := by
      have ha1 := (ha_poly.analyticAt_localInverse hder_ne).restrictScalars (𝕜 := ℝ)
      rwa [hz_eval r₀ hr₀_ici] at ha1
    have hγ_an : AnalyticAt ℝ γ r₀ :=
      analyticAt_const.mul (Complex.ofRealCLM.analyticAt r₀)
    have hcomp_an : AnalyticAt ℝ (g ∘ γ) r₀ := AnalyticAt.comp (g := g) hg_an hγ_an
    have hz_contAt : ContinuousAt z r₀ :=
      (hz_cont r₀ hr₀_ici).continuousAt (Ici_mem_nhds hr₀)
    have hev_left : ∀ᶠ r in 𝓝 r₀, z r = g (γ r) := by
      have hev_w : ∀ᶠ w in 𝓝 (z r₀), g (Q.eval w) = w :=
        ha_poly.hasStrictDerivAt.eventually_left_inverse hder_ne
      have hev_r : ∀ᶠ r in 𝓝 r₀, g (Q.eval (z r)) = z r := hz_contAt.eventually hev_w
      have hev_ge : ∀ᶠ r in 𝓝 r₀, 2 ≤ r := Ici_mem_nhds hr₀
      filter_upwards [hev_r, hev_ge] with r hr_inv hr2
      rw [← hr_inv, hz_eval r hr2]
    have hz_an : AnalyticAt ℝ z r₀ := hcomp_an.congr (hev_left.mono fun r hr => hr.symm)
    have hg_der : HasDerivAt g (Q.derivative.eval (z r₀))⁻¹ (σ * (r₀ : ℂ)) := by
      have hd : HasDerivAt g (deriv (fun w => Q.eval w) (z r₀))⁻¹ (Q.eval (z r₀)) :=
        (ha_poly.hasStrictDerivAt.to_localInverse hder_ne).hasDerivAt
      rwa [Polynomial.deriv, hz_eval r₀ hr₀_ici] at hd
    have hγ_der : HasDerivAt γ σ r₀ := by
      simpa using (Complex.ofRealCLM.hasDerivAt).const_mul σ
    have hcomp_der : HasDerivAt (g ∘ γ) (σ / Q.derivative.eval (z r₀)) r₀ := by
      have hd := hg_der.scomp r₀ hγ_der
      refine hd.congr_deriv ?_
      rw [smul_eq_mul, div_eq_mul_inv]
    exact ⟨hz_an, hcomp_der.congr_of_eventuallyEq hev_left⟩
  exact ⟨z, hz_cont, fun r hr => (hz_an_der r hr).1, hz_2, hz_eval, fun r hr => (hz_an_der r hr).2⟩

set_option maxHeartbeats 2400000 in
private lemma branch_asymptotic {n : ℕ} (hn : 6 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n)
    (b : Bool) {z : ℝ → ℂ} (hz_cont : ContinuousOn z (Ici 2))
    (hz_eval : ∀ r ∈ Ici (2 : ℝ), Q.eval (z r) = (arm_σ b : ℂ) * (r : ℂ)) :
    (∃ k : Fin n, Tendsto (fun r : ℝ => z r / ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ))
        atTop (𝓝 (arm_ω n (b, k)))) ∧
      (∃ C₀ ≥ (0 : ℝ), ∃ R₀ ≥ (2 : ℝ), ∀ r ≥ R₀, ‖z r‖ ≤ 2 * r ^ (1 / (n : ℝ))) ∧
      (Q.coeff (n - 1) = 0 → ∃ k : Fin n, ∃ C ≥ (0 : ℝ), ∃ R₀ ≥ (2 : ℝ),
        ∀ r ≥ R₀, ‖z r - ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * arm_ω n (b, k)‖ ≤
          C * r ^ (-1 / (n : ℝ))) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  let B : ℝ := ∑ m ∈ Finset.range n, ‖Q.coeff m‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let R_bd : ℝ := max 2 ((2 * B + 1) ^ n)
  have hR_bd : 2 ≤ R_bd := le_max_left _ _
  have hz_bd : ∀ r ≥ R_bd, ‖z r‖ ≤ 2 * r ^ (1 / (n : ℝ)) := by
    intro r hr
    by_contra hgt
    push Not at hgt
    have hr_pos : 0 < r := by linarith
    have hr1 : 1 ≤ r ^ (1 / (n : ℝ)) := Real.one_le_rpow (by linarith) (by positivity)
    have hzr_ge1 : 1 ≤ ‖z r‖ := by linarith
    have hzr_ge2B : 2 * B ≤ ‖z r‖ := by
      have hpow_le : 2 * B + 1 ≤ r ^ (1 / (n : ℝ)) := by
        have h1 : (2 * B + 1 : ℝ) ^ n ≤ r := le_trans (le_max_right _ _) hr
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ 1 / (n : ℝ))
        rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          mul_one_div_cancel hn_pos.ne', Real.rpow_one] at h2
      linarith
    have hsplit : Q.eval (z r) = z r ^ n + ∑ m ∈ Finset.range n, Q.coeff m * z r ^ m := by
      rw [eval_eq_sum_range, hQd, Finset.sum_range_succ, ← hQd, hQm.coeff_natDegree, hQd]
      simp [add_comm]
    have hrem : ‖∑ m ∈ Finset.range n, Q.coeff m * z r ^ m‖ ≤ B * ‖z r‖ ^ (n - 1) := by
      calc ‖∑ m ∈ Finset.range n, Q.coeff m * z r ^ m‖
          ≤ ∑ m ∈ Finset.range n, ‖Q.coeff m‖ * ‖z r‖ ^ m := by
            refine (norm_sum_le _ _).trans_eq ?_; simp [norm_mul, norm_pow]
        _ ≤ ∑ m ∈ Finset.range n, ‖Q.coeff m‖ * ‖z r‖ ^ (n - 1) := by
            refine Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hzr_ge1 (by rw [Finset.mem_range] at hm; omega)) (norm_nonneg _)
        _ = B * ‖z r‖ ^ (n - 1) := by rw [← Finset.sum_mul]
    have hlow : (1 / 2 : ℝ) * ‖z r‖ ^ n ≤ ‖Q.eval (z r)‖ := by
      have htri := norm_sub_le (z r ^ n) (-(∑ m ∈ Finset.range n, Q.coeff m * z r ^ m))
      have heq : z r ^ n - (-(∑ m ∈ Finset.range n, Q.coeff m * z r ^ m)) = Q.eval (z r) := by
        rw [sub_neg_eq_add, hsplit]
      rw [heq, norm_neg] at htri
      have hBhalf : B * ‖z r‖ ^ (n - 1) ≤ (1 / 2 : ℝ) * ‖z r‖ ^ n := by
        have hpn : ‖z r‖ ^ n = ‖z r‖ ^ (n - 1) * ‖z r‖ := by
          conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ]
        rw [hpn]
        have : B ≤ (1 / 2 : ℝ) * ‖z r‖ := by linarith
        nlinarith [pow_nonneg (norm_nonneg (z r)) (n - 1)]
      have htri2 := norm_add_le (Q.eval (z r)) (-(∑ m ∈ Finset.range n, Q.coeff m * z r ^ m))
      have hadd2 : Q.eval (z r) + -(∑ m ∈ Finset.range n, Q.coeff m * z r ^ m) = z r ^ n := by
        rw [hsplit]; ring
      rw [hadd2, norm_neg, norm_pow] at htri2
      linarith
    have hpow_gt : (2 ^ n : ℝ) * r < ‖z r‖ ^ n := by
      have hlt' : (2 * r ^ (1 / (n : ℝ))) ^ n < ‖z r‖ ^ n :=
        pow_lt_pow_left₀ hgt (by positivity) (by omega)
      have hpow_r : (r ^ (1 / (n : ℝ))) ^ n = r := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le,
          one_div_mul_cancel (Nat.cast_ne_zero.mpr (by intro h0; rw [h0] at hn; omega)), Real.rpow_one]
      rwa [mul_pow, hpow_r] at hlt'
    have h2n : (2 : ℝ) < (1 / 2 : ℝ) * (2 ^ n : ℝ) := by
      have : (64 : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hn : 2 ^ 6 ≤ 2 ^ n)
      linarith
    have hev : ‖Q.eval (z r)‖ = r := by
      rw [hz_eval r (mem_Ici.mpr (by linarith [hR_bd])), norm_mul, norm_arm_σ, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hr_pos.le]
    nlinarith
  let u : ℝ → ℂ := fun r => z r / ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ)
  have hu_pow_sub : ∀ r ≥ R_bd, (u r) ^ n - (arm_σ b : ℂ) =
      -(∑ m ∈ Finset.range n, Q.coeff m * (z r) ^ m) / (r : ℂ) := by
    intro r hr
    have hr_pos : 0 < r := by linarith [hR_bd]
    have hpow_r : ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) ^ n = (r : ℂ) := by
      rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le,
        one_div_mul_cancel (Nat.cast_ne_zero.mpr (by intro h0; rw [h0] at hn; omega)), Real.rpow_one]
    have hsplit : Q.eval (z r) = z r ^ n + ∑ m ∈ Finset.range n, Q.coeff m * z r ^ m := by
      rw [eval_eq_sum_range, hQd, Finset.sum_range_succ, ← hQd, hQm.coeff_natDegree, hQd]
      simp [add_comm]
    have heq_r : z r ^ n - (arm_σ b : ℂ) * (r : ℂ) = -(∑ m ∈ Finset.range n, Q.coeff m * z r ^ m) := by
      have := hz_eval r (mem_Ici.mpr (by linarith [hR_bd]))
      rw [hsplit] at this
      linear_combination this
    dsimp [u]
    rw [div_pow, hpow_r]
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    field_simp [hrc]
    linear_combination heq_r
  have hu_pow_rate : ∃ C₁ ≥ (0 : ℝ), ∀ r ≥ R_bd,
      ‖(u r) ^ n - (arm_σ b : ℂ)‖ ≤ C₁ * r ^ (-1 / (n : ℝ)) := by
    refine ⟨B * 2 ^ (n - 1), by positivity, fun r hr => ?_⟩
    have hr_pos : 0 < r := by linarith [hR_bd]
    have hr1 : 1 ≤ r ^ (1 / (n : ℝ)) := Real.one_le_rpow (by linarith) (by positivity)
    rw [hu_pow_sub r hr, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have hnum : ‖∑ m ∈ Finset.range n, Q.coeff m * (z r) ^ m‖ ≤
        B * (2 * r ^ (1 / (n : ℝ))) ^ (n - 1) := by
      calc ‖∑ m ∈ Finset.range n, Q.coeff m * (z r) ^ m‖
          ≤ ∑ m ∈ Finset.range n, ‖Q.coeff m‖ * ‖z r‖ ^ m := by
            refine (norm_sum_le _ _).trans_eq ?_; simp [norm_mul, norm_pow]
        _ ≤ ∑ m ∈ Finset.range n, ‖Q.coeff m‖ * (2 * r ^ (1 / (n : ℝ))) ^ (n - 1) := by
            refine Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            have hzr_le : ‖z r‖ ^ m ≤ (2 * r ^ (1 / (n : ℝ))) ^ m :=
              pow_le_pow_left₀ (norm_nonneg _) (hz_bd r hr) m
            exact hzr_le.trans (pow_le_pow_right₀ (by linarith) (by rw [Finset.mem_range] at hm; omega))
        _ = B * (2 * r ^ (1 / (n : ℝ))) ^ (n - 1) := by rw [← Finset.sum_mul]
    have hdiv_r : (r ^ (1 / (n : ℝ))) ^ (n - 1) / r = r ^ (-1 / (n : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le, Nat.cast_sub hn1, Nat.cast_one,
        ← Real.rpow_sub_one hr_pos.ne']
      congr 1; field_simp [hn_pos.ne']; ring
    calc ‖∑ m ∈ Finset.range n, Q.coeff m * (z r) ^ m‖ / r
        ≤ B * (2 * r ^ (1 / (n : ℝ))) ^ (n - 1) / r := div_le_div_of_nonneg_right hnum hr_pos.le
      _ = (B * 2 ^ (n - 1)) * ((r ^ (1 / (n : ℝ))) ^ (n - 1) / r) := by rw [mul_pow]; ring
      _ = (B * 2 ^ (n - 1)) * r ^ (-1 / (n : ℝ)) := by rw [hdiv_r]
  obtain ⟨C₁, hC₁, hrate1⟩ := hu_pow_rate
  let pairs := (Finset.univ : Finset (Fin n)).offDiag
  have hpairs_ne : pairs.Nonempty := by
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
    simp [pairs]
  let d_sep : ℝ := pairs.inf' hpairs_ne fun p => ‖arm_ω n (b, p.1) - arm_ω n (b, p.2)‖
  have hd_sep : 0 < d_sep := by
    rw [Finset.lt_inf'_iff]
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    exact norm_pos_iff.mpr (sub_ne_zero.mpr fun heq => hne (arm_ω_inj hn1 b heq))
  let δ : ℝ := d_sep / 2
  let ε₀ : ℝ := min (δ / 2) (1 / 4)
  have hε₀ : 0 < ε₀ := by positivity
  have hu_fact : ∀ r : ℝ, (u r) ^ n - (arm_σ b : ℂ) = ∏ k : Fin n, (u r - arm_ω n (b, k)) := by
    intro r
    have hev := congr_arg (eval (u r)) (X_pow_sub_C_eq_prod hn1 b)
    simpa [Polynomial.eval_prod] using hev
  have hu_near_any : ∃ R₂, 3 ≤ R₂ ∧ R_bd ≤ R₂ ∧ ∀ r ≥ R₂, ∃ k : Fin n, ‖u r - arm_ω n (b, k)‖ < ε₀ := by
    let M₁ : ℝ := (C₁ + 1) / ε₀ ^ n
    have hM₁ : 0 < M₁ := by positivity
    let R₂ : ℝ := max 3 (max R_bd (M₁ ^ n + 1))
    refine ⟨R₂, le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _), fun r hr => ?_⟩
    have hr_bd : R_bd ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hr
    have hr_pos : 0 < r := by linarith [hR_bd]
    have hprod_lt : ∏ k : Fin n, ‖u r - arm_ω n (b, k)‖ < ε₀ ^ n := by
      have h1 : ∏ k : Fin n, ‖u r - arm_ω n (b, k)‖ = ‖(u r) ^ n - (arm_σ b : ℂ)‖ := by
        rw [hu_fact r, norm_prod]
      rw [h1]
      have h2 : M₁ ^ n < r := by linarith [le_trans (le_max_right R_bd (M₁ ^ n + 1)) (le_max_right 3 _)]
      have h3 : M₁ < r ^ (1 / (n : ℝ)) := by
        have h4 := Real.rpow_lt_rpow (by positivity) h2 (by positivity : 0 < 1 / (n : ℝ))
        rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          mul_one_div_cancel hn_pos.ne', Real.rpow_one] at h4
      have h4 : r ^ (-1 / (n : ℝ)) < M₁⁻¹ := by
        rw [show (-1 / (n : ℝ)) = -(1 / (n : ℝ)) by ring, Real.rpow_neg hr_pos.le]
        exact inv_strictAnti₀ hM₁ h3
      have h5 : C₁ * r ^ (-1 / (n : ℝ)) < (C₁ + 1) * M₁⁻¹ := by
        calc C₁ * r ^ (-1 / (n : ℝ)) ≤ C₁ * M₁⁻¹ := mul_le_mul_of_nonneg_left h4.le hC₁
          _ < (C₁ + 1) * M₁⁻¹ := mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr hM₁)
      have h6 : (C₁ + 1) * M₁⁻¹ = ε₀ ^ n := by
        dsimp [M₁]; field_simp [(by positivity : C₁ + 1 ≠ 0)]
      exact (hrate1 r hr_bd).trans_lt (h5.trans_eq h6)
    by_contra hnone
    push Not at hnone
    have hge_pow : ε₀ ^ n ≤ ∏ k : Fin n, ‖u r - arm_ω n (b, k)‖ := by
      have : (ε₀ ^ n : ℝ) = ∏ _ : Fin n, ε₀ := by simp
      rw [this]
      exact Finset.prod_le_prod (fun _ _ => hε₀.le) (fun k _ => hnone k)
    exact not_lt_of_ge hge_pow hprod_lt
  obtain ⟨R₂, hR₂_3, hR₂_bd, hnear⟩ := hu_near_any
  obtain ⟨k₀, hk₀⟩ := hnear R₂ le_rfl
  have hk₀_all : ∀ r ≥ R₂, ‖u r - arm_ω n (b, k₀)‖ < ε₀ := by
    by_contra hbad
    push Not at hbad
    let S_esc : Set ℝ := {r : ℝ | R₂ ≤ r ∧ ε₀ ≤ ‖u r - arm_ω n (b, k₀)‖}
    have hSne : S_esc.Nonempty := hbad
    have hSbdd : BddBelow S_esc := ⟨R₂, fun _ hr => hr.1⟩
    let r₁ : ℝ := sInf S_esc
    have hr₁_ge : R₂ ≤ r₁ := le_csInf hSne fun _ hr => hr.1
    have hu_cont : ContinuousOn u (Ici 2) := by
      refine hz_cont.div ?_ fun r hr => Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by linarith [mem_Ici.mp hr]) _).ne'
      exact Complex.continuous_ofReal.continuousOn.comp
        ((continuousOn_id.rpow_const fun r hr => Or.inl (by linarith [mem_Ici.mp hr] : r ≠ 0))) (mapsTo_univ _ _)
    have hr₁_gt2 : 2 < r₁ := by linarith [hR₂_3, hr₁_ge]
    have hr₁_ici : r₁ ∈ Ici (2 : ℝ) := hr₁_gt2.le
    have hu_cont_r₁ : ContinuousAt (fun r => ‖u r - arm_ω n (b, k₀)‖) r₁ :=
      ((hu_cont r₁ hr₁_ici).continuousAt (Ici_mem_nhds hr₁_gt2)).sub continuousAt_const |>.norm
    have hr₁_ge_eps : ε₀ ≤ ‖u r₁ - arm_ω n (b, k₀)‖ := by
      by_contra hlt
      push Not at hlt
      obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp (hu_cont_r₁ (Iio_mem_nhds hlt))
      obtain ⟨r, hr_mem, hr_lt⟩ := exists_lt_of_csInf_lt hSne (by linarith : r₁ < r₁ + η)
      have hdist : dist r r₁ < η := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hSbdd hr_mem))]
        linarith
      exact not_le_of_gt (hball hdist) hr_mem.2
    have hr₁_le_eps : ‖u r₁ - arm_ω n (b, k₀)‖ ≤ ε₀ := by
      by_cases hgt : R₂ < r₁
      · have hlt : ∀ r ∈ Ico R₂ r₁, ‖u r - arm_ω n (b, k₀)‖ < ε₀ := fun r hr => by
          by_contra hge
          push Not at hge
          exact not_lt_of_ge (csInf_le hSbdd ⟨hr.1, hge⟩) hr.2
        let seq : ℕ → ℝ := fun m => r₁ - (r₁ - R₂) / ((m + 2 : ℕ) : ℝ)
        have hseq_lim : Tendsto seq atTop (𝓝 r₁) := by
          have h0 : Tendsto (fun m : ℕ => (r₁ - R₂) / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
            have hinv := tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2))
            simpa [div_eq_mul_inv] using hinv.const_mul (r₁ - R₂)
          simpa [seq] using tendsto_const_nhds.sub h0
        have hseq_lt : ∀ m : ℕ, ‖u (seq m) - arm_ω n (b, k₀)‖ < ε₀ := fun m => by
          have hpos : 0 < ((m + 2 : ℕ) : ℝ) := by positivity
          have hle1 : (r₁ - R₂) / ((m + 2 : ℕ) : ℝ) ≤ r₁ - R₂ :=
            div_le_self (sub_pos.mpr hgt).le (by exact_mod_cast (by omega : 1 ≤ m + 2))
          exact hlt (seq m) ⟨by dsimp [seq]; linarith, by dsimp [seq]; linarith [div_pos (sub_pos.mpr hgt) hpos]⟩
        exact le_of_tendsto (hu_cont_r₁.tendsto.comp hseq_lim) (Eventually.of_forall fun m => (hseq_lt m).le)
      · have hr₁_eq : r₁ = R₂ := le_antisymm (not_lt.mp hgt) hr₁_ge
        rw [hr₁_eq]
        exact hk₀.le
    obtain ⟨k₁, hk₁⟩ := hnear r₁ hr₁_ge
    have hk_ne : k₁ ≠ k₀ := by
      rintro rfl
      linarith
    have hp_mem : (k₀, k₁) ∈ pairs :=
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ k₀, Finset.mem_univ k₁, hk_ne.symm⟩
    have hsep : d_sep ≤ ‖arm_ω n (b, k₀) - arm_ω n (b, k₁)‖ :=
      Finset.inf'_le (f := fun p : Fin n × Fin n => ‖arm_ω n (b, p.1) - arm_ω n (b, p.2)‖) hp_mem
    have htri : ‖arm_ω n (b, k₀) - arm_ω n (b, k₁)‖ ≤
        ‖u r₁ - arm_ω n (b, k₀)‖ + ‖u r₁ - arm_ω n (b, k₁)‖ := by
      calc ‖arm_ω n (b, k₀) - arm_ω n (b, k₁)‖
          = ‖(u r₁ - arm_ω n (b, k₁)) - (u r₁ - arm_ω n (b, k₀))‖ := by ring_nf
        _ ≤ ‖u r₁ - arm_ω n (b, k₁)‖ + ‖u r₁ - arm_ω n (b, k₀)‖ := norm_sub_le _ _
        _ = ‖u r₁ - arm_ω n (b, k₀)‖ + ‖u r₁ - arm_ω n (b, k₁)‖ := add_comm _ _
    have hlt_sep : ‖arm_ω n (b, k₀) - arm_ω n (b, k₁)‖ < d_sep := by
      dsimp only [ε₀, δ] at hr₁_le_eps hk₁
      have hmin : min (d_sep / 2 / 2) (1 / 4 : ℝ) ≤ d_sep / 4 := (min_le_left _ _).trans_eq (by ring)
      linarith
    linarith
  have hoth_ge : ∀ r ≥ R₂, ∀ k : Fin n, k ≠ k₀ → δ ≤ ‖u r - arm_ω n (b, k)‖ := by
    intro r hr k hk
    have hp_mem : (k₀, k) ∈ pairs :=
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ k₀, Finset.mem_univ k, hk.symm⟩
    have hsep : d_sep ≤ ‖arm_ω n (b, k₀) - arm_ω n (b, k)‖ :=
      Finset.inf'_le (f := fun p : Fin n × Fin n => ‖arm_ω n (b, p.1) - arm_ω n (b, p.2)‖) hp_mem
    have htri : ‖arm_ω n (b, k₀) - arm_ω n (b, k)‖ ≤
        ‖u r - arm_ω n (b, k₀)‖ + ‖u r - arm_ω n (b, k)‖ := by
      calc ‖arm_ω n (b, k₀) - arm_ω n (b, k)‖
          = ‖(u r - arm_ω n (b, k)) - (u r - arm_ω n (b, k₀))‖ := by ring_nf
        _ ≤ ‖u r - arm_ω n (b, k)‖ + ‖u r - arm_ω n (b, k₀)‖ := norm_sub_le _ _
        _ = ‖u r - arm_ω n (b, k₀)‖ + ‖u r - arm_ω n (b, k)‖ := add_comm _ _
    have hlt_eps : ‖u r - arm_ω n (b, k₀)‖ < ε₀ := hk₀_all r hr
    dsimp only [ε₀, δ] at hlt_eps ⊢
    have hmin : min (d_sep / 2 / 2) (1 / 4 : ℝ) ≤ d_sep / 4 := (min_le_left _ _).trans_eq (by ring)
    linarith
  have hu_rate_k₀ : ∃ C₂ ≥ (0 : ℝ), ∀ r ≥ R₂,
      ‖u r - arm_ω n (b, k₀)‖ ≤ C₂ * r ^ (-1 / (n : ℝ)) := by
    refine ⟨C₁ / δ ^ (n - 1), by positivity, fun r hr => ?_⟩
    have hprod_oth : δ ^ (n - 1) ≤ ∏ k ∈ Finset.univ.erase k₀, ‖u r - arm_ω n (b, k)‖ := by
      have hcard : (Finset.univ.erase k₀).card = n - 1 := by simp
      calc δ ^ (n - 1) = ∏ _ ∈ Finset.univ.erase k₀, δ := by rw [Finset.prod_const, hcard]
        _ ≤ ∏ k ∈ Finset.univ.erase k₀, ‖u r - arm_ω n (b, k)‖ :=
            Finset.prod_le_prod (fun _ _ => by positivity) fun k hk =>
              hoth_ge r hr k (Finset.ne_of_mem_erase hk)
    have hsplit_p : ‖u r - arm_ω n (b, k₀)‖ * ∏ k ∈ Finset.univ.erase k₀, ‖u r - arm_ω n (b, k)‖ =
        ‖(u r) ^ n - (arm_σ b : ℂ)‖ := by
      rw [hu_fact r, norm_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
    have hmul_le : ‖u r - arm_ω n (b, k₀)‖ * δ ^ (n - 1) ≤ C₁ * r ^ (-1 / (n : ℝ)) := by
      calc ‖u r - arm_ω n (b, k₀)‖ * δ ^ (n - 1)
          ≤ ‖u r - arm_ω n (b, k₀)‖ * ∏ k ∈ Finset.univ.erase k₀, ‖u r - arm_ω n (b, k)‖ :=
            mul_le_mul_of_nonneg_left hprod_oth (norm_nonneg _)
        _ = ‖(u r) ^ n - (arm_σ b : ℂ)‖ := hsplit_p
        _ ≤ C₁ * r ^ (-1 / (n : ℝ)) := hrate1 r (le_trans hR₂_bd hr)
    rw [show C₁ / δ ^ (n - 1) * r ^ (-1 / (n : ℝ)) = (C₁ * r ^ (-1 / (n : ℝ))) / δ ^ (n - 1) by ring,
      le_div_iff₀ (by positivity)]
    exact hmul_le
  obtain ⟨C₂, hC₂, hu_rate⟩ := hu_rate_k₀
  have hu_tend : Tendsto u atTop (𝓝 (arm_ω n (b, k₀))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlim0 : Tendsto (fun r : ℝ => C₂ * r ^ (-1 / (n : ℝ))) atTop (𝓝 0) := by
      have hpow0 : Tendsto (fun r : ℝ => r ^ (-1 / (n : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by positivity : 0 < 1 / (n : ℝ))).congr fun r => by rw [neg_div]
      simpa using hpow0.const_mul C₂
    obtain ⟨R₃, hR₃⟩ := Metric.tendsto_atTop.mp hlim0 ε hε
    refine ⟨max R₂ R₃, fun r hr => ?_⟩
    rw [dist_eq_norm]
    have h1 := hu_rate r (le_trans (le_max_left _ _) hr)
    have h2 := hR₃ r (le_trans (le_max_right _ _) hr)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC₂ (Real.rpow_nonneg (by linarith [le_trans hR₂_bd (le_trans (le_max_left _ _) hr)]) _))] at h2
    exact lt_of_le_of_lt h1 h2
  refine ⟨⟨k₀, hu_tend⟩, ⟨2, by positivity, R_bd, hR_bd, hz_bd⟩, fun hQc => ?_⟩
  let B' : ℝ := ∑ m ∈ Finset.range (n - 1), ‖Q.coeff m‖
  have hB' : 0 ≤ B' := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hu_pow_rate2 : ∀ r ≥ R_bd,
      ‖(u r) ^ n - (arm_σ b : ℂ)‖ ≤ (B' * 2 ^ (n - 2)) * r ^ (-2 / (n : ℝ)) := by
    intro r hr
    have hr_pos : 0 < r := by linarith
    have hsum_eq : ∑ m ∈ Finset.range n, Q.coeff m * (z r) ^ m =
        ∑ m ∈ Finset.range (n - 1), Q.coeff m * (z r) ^ m := by
      have hn_eq : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hn_eq, Finset.sum_range_succ, show n - 1 = n - 1 from rfl, hQc, zero_mul, add_zero]
    rw [hu_pow_sub r hr, hsum_eq, norm_div, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hr_pos.le]
    have hnum : ‖∑ m ∈ Finset.range (n - 1), Q.coeff m * (z r) ^ m‖ ≤
        B' * (2 * r ^ (1 / (n : ℝ))) ^ (n - 2) := by
      calc ‖∑ m ∈ Finset.range (n - 1), Q.coeff m * (z r) ^ m‖
          ≤ ∑ m ∈ Finset.range (n - 1), ‖Q.coeff m‖ * ‖z r‖ ^ m := by
            refine (norm_sum_le _ _).trans_eq ?_; simp [norm_mul, norm_pow]
        _ ≤ ∑ m ∈ Finset.range (n - 1), ‖Q.coeff m‖ * (2 * r ^ (1 / (n : ℝ))) ^ (n - 2) := by
            refine Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            have hr1 : 1 ≤ r ^ (1 / (n : ℝ)) := Real.one_le_rpow (by linarith) (by positivity)
            exact (pow_le_pow_left₀ (norm_nonneg _) (hz_bd r hr) m).trans
              (pow_le_pow_right₀ (by linarith) (by rw [Finset.mem_range] at hm; omega))
        _ = B' * (2 * r ^ (1 / (n : ℝ))) ^ (n - 2) := by rw [← Finset.sum_mul]
    have hdiv_r : (r ^ (1 / (n : ℝ))) ^ (n - 2) / r = r ^ (-2 / (n : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le, ← Real.rpow_sub_one hr_pos.ne']
      congr 1; push_cast [show (2 : ℕ) ≤ n by omega]; field_simp [hn_pos.ne']; ring
    calc ‖∑ m ∈ Finset.range (n - 1), Q.coeff m * (z r) ^ m‖ / r
        ≤ B' * (2 * r ^ (1 / (n : ℝ))) ^ (n - 2) / r := div_le_div_of_nonneg_right hnum hr_pos.le
      _ = (B' * 2 ^ (n - 2)) * ((r ^ (1 / (n : ℝ))) ^ (n - 2) / r) := by rw [mul_pow]; ring
      _ = (B' * 2 ^ (n - 2)) * r ^ (-2 / (n : ℝ)) := by rw [hdiv_r]
  refine ⟨k₀, (B' * 2 ^ (n - 2)) / δ ^ (n - 1), by positivity, R₂, le_trans hR_bd hR₂_bd, fun r hr => ?_⟩
  have hr_pos : 0 < r := by linarith [le_trans hR_bd hR₂_bd]
  have hprod_oth : δ ^ (n - 1) ≤ ∏ k ∈ Finset.univ.erase k₀, ‖u r - arm_ω n (b, k)‖ := by
    have hcard : (Finset.univ.erase k₀).card = n - 1 := by simp
    calc δ ^ (n - 1) = ∏ _ ∈ Finset.univ.erase k₀, δ := by rw [Finset.prod_const, hcard]
      _ ≤ ∏ k ∈ Finset.univ.erase k₀, ‖u r - arm_ω n (b, k)‖ :=
          Finset.prod_le_prod (fun _ _ => by positivity) fun k hk =>
            hoth_ge r hr k (Finset.ne_of_mem_erase hk)
  have hsplit_p : ‖u r - arm_ω n (b, k₀)‖ * ∏ k ∈ Finset.univ.erase k₀, ‖u r - arm_ω n (b, k)‖ =
      ‖(u r) ^ n - (arm_σ b : ℂ)‖ := by
    rw [hu_fact r, norm_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
  have hu2 : ‖u r - arm_ω n (b, k₀)‖ ≤ ((B' * 2 ^ (n - 2)) / δ ^ (n - 1)) * r ^ (-2 / (n : ℝ)) := by
    rw [show ((B' * 2 ^ (n - 2)) / δ ^ (n - 1)) * r ^ (-2 / (n : ℝ)) =
        (B' * 2 ^ (n - 2) * r ^ (-2 / (n : ℝ))) / δ ^ (n - 1) by ring,
      le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hprod_oth (norm_nonneg (u r - arm_ω n (b, k₀)))
    rw [hsplit_p] at h1
    exact h1.trans (hu_pow_rate2 r (le_trans hR₂_bd hr))
  have hzr_eq : z r - ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * arm_ω n (b, k₀) =
      ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * (u r - arm_ω n (b, k₀)) := by
    have hrn0 : ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hr_pos _).ne'
    dsimp [u]; field_simp [hrn0]
  rw [hzr_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le _)]
  have hmul_r : r ^ (1 / (n : ℝ)) * (((B' * 2 ^ (n - 2)) / δ ^ (n - 1)) * r ^ (-2 / (n : ℝ))) =
      ((B' * 2 ^ (n - 2)) / δ ^ (n - 1)) * r ^ (-1 / (n : ℝ)) := by
    rw [mul_left_comm, ← Real.rpow_add hr_pos]
    congr 2; ring
  exact (mul_le_mul_of_nonneg_left hu2 (Real.rpow_nonneg hr_pos.le _)).trans_eq hmul_r

private lemma poly_inj_near_omega {n : ℕ} (hn : 6 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) (b : Bool) (k : Fin n) :
    ∃ ε₁ > (0 : ℝ), ∃ R₁ ≥ (2 : ℝ), ∀ r ≥ R₁,
      Set.InjOn (fun z => Q.eval z)
        (Metric.ball (((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * arm_ω n (b, k)) (ε₁ * r ^ (1 / (n : ℝ)))) := by
  have hn1 : 1 ≤ n := by omega
  let ω := arm_ω n (b, k)
  have hω_norm : ‖ω‖ = 1 := norm_arm_ω n (b, k)
  have hval_ω : (∑ i ∈ Finset.range n, ω ^ i * ω ^ (n - 1 - i)) = (n : ℂ) * ω ^ (n - 1) := by
    have hterm : ∀ i ∈ Finset.range n, ω ^ i * ω ^ (n - 1 - i) = ω ^ (n - 1) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [← pow_add, show i + (n - 1 - i) = n - 1 by omega]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have htel : ∀ (m : ℕ) (a b : ℂ), a ^ m - b ^ m = (a - b) * ∑ i ∈ Finset.range m, a ^ i * b ^ (m - 1 - i) := by
    intro m a b
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      simp only [Nat.succ_sub_one]
      have h1 : (a - b) * ∑ i ∈ Finset.range m, a ^ i * b ^ (m - i) =
          b * ((a - b) * ∑ i ∈ Finset.range m, a ^ i * b ^ (m - 1 - i)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [show m - i = (m - 1 - i) + 1 by omega, pow_succ]
        ring
      rw [mul_add, h1, ← ih, show m - m = 0 by omega, pow_zero, mul_one, pow_succ, pow_succ]
      ring
  have hpow_sub : ∀ (m : ℕ), m ≤ n → ∀ {a b : ℂ}, ‖a‖ ≤ 2 → ‖b‖ ≤ 2 →
      ‖a ^ m - b ^ m‖ ≤ (n : ℝ) * (2 : ℝ) ^ n * ‖a - b‖ := by
    intro m hm a b ha hb
    rw [htel m a b, norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc ‖∑ i ∈ Finset.range m, a ^ i * b ^ (m - 1 - i)‖
        ≤ ∑ i ∈ Finset.range m, ‖a ^ i * b ^ (m - 1 - i)‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ Finset.range m, (2 : ℝ) ^ n := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [norm_mul, norm_pow, norm_pow]
          calc ‖a‖ ^ i * ‖b‖ ^ (m - 1 - i)
              ≤ (2 : ℝ) ^ i * (2 : ℝ) ^ (m - 1 - i) :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha i)
                  (pow_le_pow_left₀ (norm_nonneg _) hb _) (by positivity) (by positivity)
            _ = (2 : ℝ) ^ (i + (m - 1 - i)) := (pow_add 2 i _).symm
            _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by rw [Finset.mem_range] at hi; omega)
      _ = (m : ℝ) * (2 : ℝ) ^ n := by simp
      _ ≤ (n : ℝ) * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
  let D_ε : ℝ := 4 * ((n : ℝ) + 1) ^ 2 * (4 : ℝ) ^ n
  have hD_ε : 0 < D_ε := by positivity
  let ε₁ : ℝ := min (1 / D_ε) (1 / 2)
  have hε₁ : 0 < ε₁ := by positivity
  let C_R : ℝ := ∑ m ∈ Finset.range n, ‖Q.coeff m‖ * (m : ℝ) * 2 ^ (m - 1)
  have hC_R : 0 ≤ C_R := Finset.sum_nonneg fun _ _ => by positivity
  let R₁ : ℝ := max 2 ((C_R + 1) ^ n)
  refine ⟨ε₁, hε₁, R₁, le_max_left _ _, fun r hr z₁ hz₁ z₂ hz₂ heq => ?_⟩
  have hr_pos : 0 < r := by linarith [le_max_left (2 : ℝ) ((C_R + 1) ^ n)]
  have hrn_pos : 0 < r ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos hr_pos _
  have hrn_ge1 : 1 ≤ r ^ (1 / (n : ℝ)) := Real.one_le_rpow (by linarith [le_max_left (2 : ℝ) ((C_R + 1) ^ n)]) (by positivity)
  by_contra hne
  let v₁ : ℂ := z₁ / ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ)
  let v₂ : ℂ := z₂ / ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ)
  have hv₁ : ‖v₁ - ω‖ < ε₁ := by
    rw [Metric.mem_ball, dist_eq_norm] at hz₁
    have heqv : v₁ - ω = (z₁ - ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * ω) / ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) := by
      have hrn0 : ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrn_pos.ne'
      dsimp [v₁]; rw [sub_div, mul_div_cancel_left₀ _ hrn0]
    rwa [heqv, norm_div, Complex.norm_real, Real.norm_of_nonneg hrn_pos.le, div_lt_iff₀ hrn_pos]
  have hv₂ : ‖v₂ - ω‖ < ε₁ := by
    rw [Metric.mem_ball, dist_eq_norm] at hz₂
    have heqv : v₂ - ω = (z₂ - ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * ω) / ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) := by
      have hrn0 : ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrn_pos.ne'
      dsimp [v₂]; rw [sub_div, mul_div_cancel_left₀ _ hrn0]
    rwa [heqv, norm_div, Complex.norm_real, Real.norm_of_nonneg hrn_pos.le, div_lt_iff₀ hrn_pos]
  have hmain_v : (n : ℝ) / 2 < ‖∑ i ∈ Finset.range n, v₁ ^ i * v₂ ^ (n - 1 - i)‖ := by
    have hv₁_2 : ‖v₁‖ ≤ 2 := by
      have := norm_le_norm_sub_add v₁ ω; linarith [hv₁, hω_norm, min_le_right (1 / D_ε) (1 / 2 : ℝ)]
    have hv₂_2 : ‖v₂‖ ≤ 2 := by
      have := norm_le_norm_sub_add v₂ ω; linarith [hv₂, hω_norm, min_le_right (1 / D_ε) (1 / 2 : ℝ)]
    have hω_2 : ‖ω‖ ≤ 2 := by linarith [hω_norm]
    have hdiff_bd : ‖(∑ i ∈ Finset.range n, v₁ ^ i * v₂ ^ (n - 1 - i)) - (n : ℂ) * ω ^ (n - 1)‖ ≤ 1 / 2 := by
      rw [← hval_ω, ← Finset.sum_sub_distrib]
      calc ‖∑ i ∈ Finset.range n, (v₁ ^ i * v₂ ^ (n - 1 - i) - ω ^ i * ω ^ (n - 1 - i))‖
          ≤ ∑ i ∈ Finset.range n, ‖v₁ ^ i * v₂ ^ (n - 1 - i) - ω ^ i * ω ^ (n - 1 - i)‖ := norm_sum_le _ _
        _ ≤ ∑ _ ∈ Finset.range n, 2 * (n : ℝ) * (4 : ℝ) ^ n * ε₁ := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [Finset.mem_range] at hi
            have hsplit_i : v₁ ^ i * v₂ ^ (n - 1 - i) - ω ^ i * ω ^ (n - 1 - i) =
                (v₁ ^ i - ω ^ i) * v₂ ^ (n - 1 - i) + ω ^ i * (v₂ ^ (n - 1 - i) - ω ^ (n - 1 - i)) := by ring
            rw [hsplit_i]
            have hb1 : ‖v₁ ^ i - ω ^ i‖ ≤ (n : ℝ) * (2 : ℝ) ^ n * ε₁ :=
              (hpow_sub i (by omega) hv₁_2 hω_2).trans (mul_le_mul_of_nonneg_left hv₁.le (by positivity))
            have hb2 : ‖v₂ ^ (n - 1 - i) - ω ^ (n - 1 - i)‖ ≤ (n : ℝ) * (2 : ℝ) ^ n * ε₁ :=
              (hpow_sub (n - 1 - i) (by omega) hv₂_2 hω_2).trans (mul_le_mul_of_nonneg_left hv₂.le (by positivity))
            have hv2p : ‖v₂ ^ (n - 1 - i)‖ ≤ (2 : ℝ) ^ n := by
              rw [norm_pow]
              exact (pow_le_pow_left₀ (norm_nonneg _) hv₂_2 _).trans (pow_le_pow_right₀ (by norm_num) (by omega))
            have h24 : (2 : ℝ) ^ n * (2 : ℝ) ^ n = (4 : ℝ) ^ n := by rw [← mul_pow]; norm_num
            have h2le4 : (2 : ℝ) ^ n ≤ (4 : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
            have ht1 : ‖(v₁ ^ i - ω ^ i) * v₂ ^ (n - 1 - i)‖ ≤ (n : ℝ) * (4 : ℝ) ^ n * ε₁ := by
              rw [norm_mul]
              calc ‖v₁ ^ i - ω ^ i‖ * ‖v₂ ^ (n - 1 - i)‖
                  ≤ ((n : ℝ) * (2 : ℝ) ^ n * ε₁) * (2 : ℝ) ^ n :=
                    mul_le_mul hb1 hv2p (norm_nonneg _) (by positivity)
                _ = (n : ℝ) * ((2 : ℝ) ^ n * (2 : ℝ) ^ n) * ε₁ := by ring
                _ = (n : ℝ) * (4 : ℝ) ^ n * ε₁ := by rw [h24]
            have ht2 : ‖ω ^ i * (v₂ ^ (n - 1 - i) - ω ^ (n - 1 - i))‖ ≤ (n : ℝ) * (4 : ℝ) ^ n * ε₁ := by
              rw [norm_mul, norm_pow, hω_norm, one_pow, one_mul]
              exact hb2.trans (by gcongr)
            exact (norm_add_le _ _).trans (by linarith)
        _ = 2 * (n : ℝ) ^ 2 * (4 : ℝ) ^ n * ε₁ := by simp; ring
        _ ≤ 2 * (n : ℝ) ^ 2 * (4 : ℝ) ^ n * (1 / D_ε) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        _ ≤ 1 / 2 := by
            rw [mul_one_div, div_le_iff₀ hD_ε]; dsimp [D_ε]
            nlinarith [show (0 : ℝ) ≤ (4 : ℝ) ^ n by positivity, Nat.cast_nonneg (α := ℝ) n]
    have htri := norm_le_norm_sub_add ((n : ℂ) * ω ^ (n - 1)) (∑ i ∈ Finset.range n, v₁ ^ i * v₂ ^ (n - 1 - i))
    rw [norm_mul, Complex.norm_natCast, norm_pow, hω_norm, one_pow, mul_one, norm_sub_rev] at htri
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 3 ≤ n by omega)
    linarith
  have hz₁_bd : ‖z₁‖ ≤ 2 * r ^ (1 / (n : ℝ)) := by
    rw [Metric.mem_ball, dist_eq_norm] at hz₁
    change ‖z₁ - ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * ω‖ < ε₁ * r ^ (1 / (n : ℝ)) at hz₁
    have htri := norm_le_norm_sub_add z₁ (((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * ω)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrn_pos.le, hω_norm, mul_one] at htri
    have hle : ε₁ ≤ 1 / 2 := min_le_right _ _
    have hmul : ε₁ * r ^ (1 / (n : ℝ)) ≤ (1 / 2) * r ^ (1 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hle hrn_pos.le
    linarith only [htri, hz₁, hmul, hrn_pos]
  have hz₂_bd : ‖z₂‖ ≤ 2 * r ^ (1 / (n : ℝ)) := by
    rw [Metric.mem_ball, dist_eq_norm] at hz₂
    change ‖z₂ - ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * ω‖ < ε₁ * r ^ (1 / (n : ℝ)) at hz₂
    have htri := norm_le_norm_sub_add z₂ (((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * ω)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrn_pos.le, hω_norm, mul_one] at htri
    have hle : ε₁ ≤ 1 / 2 := min_le_right _ _
    have hmul : ε₁ * r ^ (1 / (n : ℝ)) ≤ (1 / 2) * r ^ (1 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hle hrn_pos.le
    linarith only [htri, hz₂, hmul, hrn_pos]
  have hpow_n_ge : ((n : ℝ) / 2) * (r ^ (1 / (n : ℝ))) ^ (n - 1) * ‖z₁ - z₂‖ < ‖z₁ ^ n - z₂ ^ n‖ := by
    have hscale : ∑ i ∈ Finset.range n, z₁ ^ i * z₂ ^ (n - 1 - i) =
        ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) ^ (n - 1) * ∑ i ∈ Finset.range n, v₁ ^ i * v₂ ^ (n - 1 - i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i hi
      rw [Finset.mem_range] at hi
      dsimp [v₁, v₂]
      rw [div_pow, div_pow, div_mul_div_comm, ← pow_add, show i + (n - 1 - i) = n - 1 by omega]
      have hrn0 : ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrn_pos.ne'
      field_simp [hrn0]
    rw [htel n z₁ z₂, norm_mul, hscale, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hrn_pos.le]
    have hpos_d : 0 < ‖z₁ - z₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hpos_r : 0 < (r ^ (1 / (n : ℝ))) ^ (n - 1) := pow_pos hrn_pos _
    have hstep1 : (n : ℝ) / 2 * (r ^ (1 / (n : ℝ))) ^ (n - 1) <
        (r ^ (1 / (n : ℝ))) ^ (n - 1) * ‖∑ i ∈ Finset.range n, v₁ ^ i * v₂ ^ (n - 1 - i)‖ := by
      rw [mul_comm ((n : ℝ) / 2) _]
      exact mul_lt_mul_of_pos_left hmain_v hpos_r
    calc ((n : ℝ) / 2) * (r ^ (1 / (n : ℝ))) ^ (n - 1) * ‖z₁ - z₂‖
        < ((r ^ (1 / (n : ℝ))) ^ (n - 1) * ‖∑ i ∈ Finset.range n, v₁ ^ i * v₂ ^ (n - 1 - i)‖) * ‖z₁ - z₂‖ :=
          mul_lt_mul_of_pos_right hstep1 hpos_d
      _ = ‖z₁ - z₂‖ * ((r ^ (1 / (n : ℝ))) ^ (n - 1) * ‖∑ i ∈ Finset.range n, v₁ ^ i * v₂ ^ (n - 1 - i)‖) :=
          mul_comm _ _
  have hrem_le : ‖(∑ m ∈ Finset.range n, Q.coeff m * z₁ ^ m) -
      (∑ m ∈ Finset.range n, Q.coeff m * z₂ ^ m)‖ ≤
      C_R * (r ^ (1 / (n : ℝ))) ^ (n - 2) * ‖z₁ - z₂‖ := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ m ∈ Finset.range n, ‖Q.coeff m * z₁ ^ m - Q.coeff m * z₂ ^ m‖
        = ∑ m ∈ Finset.range n, ‖Q.coeff m‖ * ‖z₁ ^ m - z₂ ^ m‖ := by
          apply Finset.sum_congr rfl; intro m _; rw [← mul_sub, norm_mul]
      _ ≤ ∑ m ∈ Finset.range n, (‖Q.coeff m‖ * (m : ℝ) * 2 ^ (m - 1)) *
            (r ^ (1 / (n : ℝ))) ^ (n - 2) * ‖z₁ - z₂‖ := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [Finset.mem_range] at hm
          rcases Nat.eq_zero_or_pos m with rfl | hm_pos
          · simp
          rw [htel m z₁ z₂, norm_mul]
          have hsum_m : ‖∑ i ∈ Finset.range m, z₁ ^ i * z₂ ^ (m - 1 - i)‖ ≤
              (m : ℝ) * (2 * r ^ (1 / (n : ℝ))) ^ (m - 1) := by
            calc ‖∑ i ∈ Finset.range m, z₁ ^ i * z₂ ^ (m - 1 - i)‖
                ≤ ∑ i ∈ Finset.range m, ‖z₁‖ ^ i * ‖z₂‖ ^ (m - 1 - i) := by
                  refine (norm_sum_le _ _).trans_eq ?_; simp [norm_mul, norm_pow]
              _ ≤ ∑ _ ∈ Finset.range m, (2 * r ^ (1 / (n : ℝ))) ^ (m - 1) := by
                  refine Finset.sum_le_sum fun i hi => ?_
                  rw [Finset.mem_range] at hi
                  calc ‖z₁‖ ^ i * ‖z₂‖ ^ (m - 1 - i)
                      ≤ (2 * r ^ (1 / (n : ℝ))) ^ i * (2 * r ^ (1 / (n : ℝ))) ^ (m - 1 - i) :=
                        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz₁_bd i)
                          (pow_le_pow_left₀ (norm_nonneg _) hz₂_bd (m - 1 - i))
                          (pow_nonneg (norm_nonneg _) _) (by positivity)
                    _ = (2 * r ^ (1 / (n : ℝ))) ^ (m - 1) := by
                        rw [← pow_add, show i + (m - 1 - i) = m - 1 by omega]
              _ = (m : ℝ) * (2 * r ^ (1 / (n : ℝ))) ^ (m - 1) := by simp
          have hpow_m : (r ^ (1 / (n : ℝ))) ^ (m - 1) ≤ (r ^ (1 / (n : ℝ))) ^ (n - 2) :=
            pow_le_pow_right₀ hrn_ge1 (by omega)
          have h2m : (2 * r ^ (1 / (n : ℝ))) ^ (m - 1) = 2 ^ (m - 1) * (r ^ (1 / (n : ℝ))) ^ (m - 1) :=
            mul_pow _ _ _
          have hstep : ‖∑ i ∈ Finset.range m, z₁ ^ i * z₂ ^ (m - 1 - i)‖ ≤
              (m : ℝ) * 2 ^ (m - 1) * (r ^ (1 / (n : ℝ))) ^ (n - 2) := by
            calc ‖∑ i ∈ Finset.range m, z₁ ^ i * z₂ ^ (m - 1 - i)‖
                ≤ (m : ℝ) * (2 * r ^ (1 / (n : ℝ))) ^ (m - 1) := hsum_m
              _ = (m : ℝ) * 2 ^ (m - 1) * (r ^ (1 / (n : ℝ))) ^ (m - 1) := by rw [h2m]; ring
              _ ≤ (m : ℝ) * 2 ^ (m - 1) * (r ^ (1 / (n : ℝ))) ^ (n - 2) :=
                  mul_le_mul_of_nonneg_left hpow_m (by positivity)
          calc ‖Q.coeff m‖ * (‖z₁ - z₂‖ * ‖∑ i ∈ Finset.range m, z₁ ^ i * z₂ ^ (m - 1 - i)‖)
              ≤ ‖Q.coeff m‖ * (‖z₁ - z₂‖ * ((m : ℝ) * 2 ^ (m - 1) * (r ^ (1 / (n : ℝ))) ^ (n - 2))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep (norm_nonneg _)) (norm_nonneg _)
            _ = (‖Q.coeff m‖ * (m : ℝ) * 2 ^ (m - 1)) * (r ^ (1 / (n : ℝ))) ^ (n - 2) * ‖z₁ - z₂‖ := by ring
      _ = C_R * (r ^ (1 / (n : ℝ))) ^ (n - 2) * ‖z₁ - z₂‖ := by
          dsimp only [C_R]; rw [← Finset.sum_mul, ← Finset.sum_mul]
  have hC_R_le : C_R ≤ r ^ (1 / (n : ℝ)) := by
    have h1 : (C_R + 1 : ℝ) ^ n ≤ r := le_trans (le_max_right _ _) hr
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ 1 / (n : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (by intro h0; rw [h0] at hn; omega)), Real.rpow_one] at h2
    linarith
  have hrem_lt_main : C_R * (r ^ (1 / (n : ℝ))) ^ (n - 2) * ‖z₁ - z₂‖ <
      ((n : ℝ) / 2) * (r ^ (1 / (n : ℝ))) ^ (n - 1) * ‖z₁ - z₂‖ := by
    have hn_ge6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow_succ : (r ^ (1 / (n : ℝ))) ^ (n - 1) = (r ^ (1 / (n : ℝ))) ^ (n - 2) * r ^ (1 / (n : ℝ)) := by
      conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
    rw [hpow_succ]
    have hpos_d : 0 < ‖z₁ - z₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hpos_p : 0 < (r ^ (1 / (n : ℝ))) ^ (n - 2) := pow_pos hrn_pos _
    have hstep1 : C_R < (n : ℝ) / 2 * r ^ (1 / (n : ℝ)) := by
      have hn_gt1 : (1 : ℝ) < (n : ℝ) / 2 := by linarith only [hn_ge6]
      have hlt : 1 * r ^ (1 / (n : ℝ)) < (n : ℝ) / 2 * r ^ (1 / (n : ℝ)) :=
        mul_lt_mul_of_pos_right hn_gt1 hrn_pos
      linarith only [hC_R_le, hlt]
    have hstep2 : C_R * (r ^ (1 / (n : ℝ))) ^ (n - 2) <
        ((n : ℝ) / 2) * ((r ^ (1 / (n : ℝ))) ^ (n - 2) * r ^ (1 / (n : ℝ))) := by
      calc C_R * (r ^ (1 / (n : ℝ))) ^ (n - 2)
          < ((n : ℝ) / 2 * r ^ (1 / (n : ℝ))) * (r ^ (1 / (n : ℝ))) ^ (n - 2) :=
            mul_lt_mul_of_pos_right hstep1 hpos_p
        _ = ((n : ℝ) / 2) * ((r ^ (1 / (n : ℝ))) ^ (n - 2) * r ^ (1 / (n : ℝ))) := by ring
    exact mul_lt_mul_of_pos_right hstep2 hpos_d
  have hQ_eq : (z₁ ^ n - z₂ ^ n) + ((∑ m ∈ Finset.range n, Q.coeff m * z₁ ^ m) -
      (∑ m ∈ Finset.range n, Q.coeff m * z₂ ^ m)) = 0 := by
    have h1 : Q.eval z₁ = z₁ ^ n + ∑ m ∈ Finset.range n, Q.coeff m * z₁ ^ m := by
      rw [eval_eq_sum_range, hQd, Finset.sum_range_succ, ← hQd, hQm.coeff_natDegree, hQd]
      simp [add_comm]
    have h2 : Q.eval z₂ = z₂ ^ n + ∑ m ∈ Finset.range n, Q.coeff m * z₂ ^ m := by
      rw [eval_eq_sum_range, hQd, Finset.sum_range_succ, ← hQd, hQm.coeff_natDegree, hQd]
      simp [add_comm]
    linear_combination heq - h1 + h2
  have hnorm_eq : ‖z₁ ^ n - z₂ ^ n‖ =
      ‖(∑ m ∈ Finset.range n, Q.coeff m * z₁ ^ m) - (∑ m ∈ Finset.range n, Q.coeff m * z₂ ^ m)‖ := by
    have hneg : z₁ ^ n - z₂ ^ n = -((∑ m ∈ Finset.range n, Q.coeff m * z₁ ^ m) -
        (∑ m ∈ Finset.range n, Q.coeff m * z₂ ^ m)) := eq_neg_of_add_eq_zero_left hQ_eq
    rw [hneg, norm_neg]
  linarith only [hpow_n_ge, hrem_le, hrem_lt_main, hnorm_eq]

private structure BranchData (n : ℕ) (Q : ℂ[X]) where
  z : (Bool × Fin n) → ℝ → ℂ
  cont : ∀ j, ContinuousOn (z j) (Ici 2)
  analytic : ∀ j, AnalyticOnNhd ℝ (z j) (Ioi 2)
  eval_eq : ∀ j, ∀ r ∈ Ici (2 : ℝ), Q.eval (z j r) = (arm_σ j.1 : ℂ) * (r : ℂ)
  hasDeriv : ∀ j, ∀ r ∈ Ioi (2 : ℝ), HasDerivAt (z j) ((arm_σ j.1 : ℂ) / Q.derivative.eval (z j r)) r
  tendsto_omega : ∀ j, Tendsto (fun r : ℝ => z j r / ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ))
    atTop (𝓝 (arm_ω n j))
  norm_bd : ∀ j, ∃ R₀ ≥ (2 : ℝ), ∀ r ≥ R₀, ‖z j r‖ ≤ 2 * r ^ (1 / (n : ℝ))
  rate_zero : Q.coeff (n - 1) = 0 → ∀ j, ∃ C ≥ (0 : ℝ), ∃ R₀ ≥ (2 : ℝ),
    ∀ r ≥ R₀, ‖z j r - ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * arm_ω n j‖ ≤ C * r ^ (-1 / (n : ℝ))
  disjoint : ∀ j₁ j₂ : Bool × Fin n, ∀ r₁ ∈ Ici (2 : ℝ), ∀ r₂ ∈ Ici (2 : ℝ),
    z j₁ r₁ = z j₂ r₂ → j₁ = j₂ ∧ r₁ = r₂
  roots_eq : ∀ b : Bool, ∀ r ∈ Ioi (2 : ℝ),
    (Q - C ((arm_σ b : ℂ) * (r : ℂ))).roots =
      (Finset.univ.image (fun k : Fin n => z (b, k) r)).val
  preimage_iff : ∀ b : Bool, ∀ r ∈ Ioi (2 : ℝ), ∀ w : ℂ,
    Q.eval w = (arm_σ b : ℂ) * (r : ℂ) ↔ ∃ k : Fin n, w = z (b, k) r

private noncomputable def branchDeriv {n : ℕ} {Q : ℂ[X]} (bQ : BranchData n Q)
    (j : Bool × Fin n) (r : ℝ) : ℂ :=
  (arm_σ j.1 : ℂ) / Q.derivative.eval (bQ.z j r)

private lemma mkBranchData_for_bool {n : ℕ} (hn : 6 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n)
    (hQcv : ∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1)
    (b : Bool) :
    ∃ z : Fin n → ℝ → ℂ,
      (∀ k, ContinuousOn (z k) (Ici 2)) ∧
      (∀ k, AnalyticOnNhd ℝ (z k) (Ioi 2)) ∧
      (∀ k, ∀ r ∈ Ici (2 : ℝ), Q.eval (z k r) = (arm_σ b : ℂ) * (r : ℂ)) ∧
      (∀ k, ∀ r ∈ Ioi (2 : ℝ), HasDerivAt (z k) ((arm_σ b : ℂ) / Q.derivative.eval (z k r)) r) ∧
      (∀ k, Tendsto (fun r : ℝ => z k r / ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ)) atTop (𝓝 (arm_ω n (b, k)))) ∧
      (∀ k, ∃ R₀ ≥ (2 : ℝ), ∀ r ≥ R₀, ‖z k r‖ ≤ 2 * r ^ (1 / (n : ℝ))) ∧
      (Q.coeff (n - 1) = 0 → ∀ k, ∃ C ≥ (0 : ℝ), ∃ R₀ ≥ (2 : ℝ),
        ∀ r ≥ R₀, ‖z k r - ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * arm_ω n (b, k)‖ ≤ C * r ^ (-1 / (n : ℝ))) ∧
      (∀ k₁ k₂, ∀ r ∈ Ici (2 : ℝ), z k₁ r = z k₂ r → k₁ = k₂) := by
  have hn1 : 1 ≤ n := by omega
  let p2 : ℂ[X] := Q - C ((arm_σ b : ℂ) * (2 : ℂ))
  have hp2_mon : p2.Monic := by
    have hdegC : (C ((arm_σ b : ℂ) * (2 : ℂ))).degree < Q.degree := by
      rw [Polynomial.degree_eq_natDegree hQm.ne_zero, hQd]
      exact degree_C_le.trans_lt (by exact_mod_cast hn1)
    exact hQm.sub_of_left hdegC
  have hp2_deg : p2.natDegree = n := by
    simpa [p2, hQd] using (natDegree_sub_C : (Q - C ((arm_σ b : ℂ) * (2 : ℂ))).natDegree = Q.natDegree)
  have hp2_nodup : p2.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro a
    by_contra hgt
    push Not at hgt
    have h2 : 2 ≤ p2.rootMultiplicity a := by rwa [← Polynomial.count_roots]
    have hdvd : (X - C a) ^ 2 ∣ p2 :=
      (pow_dvd_pow (X - C a) h2).trans (pow_rootMultiplicity_dvd p2 a)
    obtain ⟨q, hq⟩ := hdvd
    have hder0 : p2.derivative.eval a = 0 := by
      rw [hq, derivative_mul, derivative_pow]
      simp
    have hroot : p2.IsRoot a := by
      rw [hq]; simp
    have hev : Q.eval a = (arm_σ b : ℂ) * (2 : ℂ) := by
      have h1 : p2.eval a = 0 := hroot
      simp only [p2, eval_sub, eval_C] at h1
      exact sub_eq_zero.mp h1
    have hderQ : Q.derivative.eval a = 0 := by
      simpa [p2] using hder0
    have hgt1 : 1 < ‖Q.eval a‖ := by
      rw [hev, norm_mul, norm_arm_σ, one_mul]; norm_num
    exact poly_deriv_ne_zero_of_one_lt hQcv hgt1 hderQ
  have hp2_sp : p2.Splits := IsAlgClosed.splits p2
  have hp2_card : p2.roots.card = n := by
    rw [← hp2_deg]; exact hp2_sp.natDegree_eq_card_roots.symm
  let L : List ℂ := p2.roots.toList
  have hlen : L.length = n := by rw [Multiset.length_toList, hp2_card]
  let z₀ : Fin n → ℂ := fun i => L[i.cast hlen.symm]
  have hz₀_mem : ∀ i : Fin n, z₀ i ∈ p2.roots := fun i => by
    have hm : L[i.cast hlen.symm] ∈ L := List.getElem_mem _
    rwa [← Multiset.mem_toList]
  have hz₀_eval : ∀ i : Fin n, Q.eval (z₀ i) = (arm_σ b : ℂ) * (2 : ℂ) := fun i => by
    have hr := (mem_roots hp2_mon.ne_zero).mp (hz₀_mem i)
    simp only [IsRoot, p2, eval_sub, eval_C] at hr
    exact sub_eq_zero.mp hr
  have hz₀_inj : Function.Injective z₀ := by
    intro i j hij
    have hL_nodup : L.Nodup := Multiset.coe_nodup.mp (by simpa [L, Multiset.coe_toList] using hp2_nodup)
    have hidx : (i.cast hlen.symm : Fin L.length).1 = (j.cast hlen.symm : Fin L.length).1 :=
      (hL_nodup.getElem_inj_iff).mp hij
    exact Fin.ext hidx
  have hbr : ∀ i : Fin n, ∃ z : ℝ → ℂ, ContinuousOn z (Ici 2) ∧ AnalyticOnNhd ℝ z (Ioi 2) ∧
      z 2 = z₀ i ∧ (∀ r ∈ Ici (2 : ℝ), Q.eval (z r) = (arm_σ b : ℂ) * (r : ℂ)) ∧
      (∀ r ∈ Ioi (2 : ℝ), HasDerivAt z ((arm_σ b : ℂ) / Q.derivative.eval (z r)) r) :=
    fun i => exists_branch_from_root hn1 hQm hQd hQcv (norm_arm_σ b) (hz₀_eval i)
  let z_init : Fin n → ℝ → ℂ := fun i => (hbr i).choose
  have hz_init_prop : ∀ i : Fin n, ContinuousOn (z_init i) (Ici 2) ∧
      AnalyticOnNhd ℝ (z_init i) (Ioi 2) ∧ z_init i 2 = z₀ i ∧
      (∀ r ∈ Ici (2 : ℝ), Q.eval (z_init i r) = (arm_σ b : ℂ) * (r : ℂ)) ∧
      (∀ r ∈ Ioi (2 : ℝ), HasDerivAt (z_init i) ((arm_σ b : ℂ) / Q.derivative.eval (z_init i r)) r) :=
    fun i => (hbr i).choose_spec
  have hinit_inj : ∀ i₁ i₂ : Fin n, ∀ r ∈ Ici (2 : ℝ), z_init i₁ r = z_init i₂ r → i₁ = i₂ := by
    intro i₁ i₂ r hr heq
    have h2r : (2 : ℝ) ≤ r := hr
    have hγ_cont : ContinuousOn (fun t : ℝ => (arm_σ b : ℂ) * (t : ℂ)) (Icc 2 r) :=
      (continuous_const.mul Complex.continuous_ofReal).continuousOn
    have hγ_gt : ∀ t ∈ Icc (2 : ℝ) r, 1 < ‖(arm_σ b : ℂ) * (t : ℂ)‖ := fun t ht => by
      rw [norm_mul, norm_arm_σ, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [ht.1])]
      linarith [ht.1]
    have heq2 := lift_unique_Icc hQcv (right_mem_Icc.mpr h2r) hγ_cont hγ_gt
      ((hz_init_prop i₁).1.mono Icc_subset_Ici_self)
      ((hz_init_prop i₂).1.mono Icc_subset_Ici_self)
      (fun t ht => (hz_init_prop i₁).2.2.2.1 t ht.1)
      (fun t ht => (hz_init_prop i₂).2.2.2.1 t ht.1)
      heq (left_mem_Icc.mpr h2r)
    rw [(hz_init_prop i₁).2.2.1, (hz_init_prop i₂).2.2.1] at heq2
    exact hz₀_inj heq2
  have hasymp : ∀ i : Fin n, _ := fun i =>
    branch_asymptotic hn hQm hQd b (hz_init_prop i).1 (hz_init_prop i).2.2.2.1
  let κ : Fin n → Fin n := fun i => (hasymp i).1.choose
  have hκ_tend : ∀ i : Fin n, Tendsto (fun r : ℝ => z_init i r / ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ))
      atTop (𝓝 (arm_ω n (b, κ i))) := fun i => (hasymp i).1.choose_spec
  have hκ_inj : Function.Injective κ := by
    intro i j hij
    let k := κ i
    have hk_j : κ j = k := hij.symm
    obtain ⟨ε₁, hε₁, R₁, hR₁, hinj⟩ := poly_inj_near_omega hn hQm hQd b k
    have hi_ball : ∀ᶠ r in atTop,
        z_init i r ∈ Metric.ball (((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * arm_ω n (b, k)) (ε₁ * r ^ (1 / (n : ℝ))) := by
      have hev := (hκ_tend i).eventually (Metric.ball_mem_nhds (arm_ω n (b, k)) hε₁)
      filter_upwards [hev, eventually_ge_atTop R₁] with r hr hrR
      have hr_pos : 0 < r := by linarith
      have hrn_pos : 0 < r ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos hr_pos _
      simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hr ⊢
      have heqv : z_init i r - ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * arm_ω n (b, k) =
          ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * (z_init i r / ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) - arm_ω n (b, k)) := by
        have hrn0 : ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrn_pos.ne'
        field_simp [hrn0]
      rw [heqv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrn_pos.le, mul_comm (r ^ (1 / (n : ℝ)))]
      exact mul_lt_mul_of_pos_right hr hrn_pos
    have hj_ball : ∀ᶠ r in atTop,
        z_init j r ∈ Metric.ball (((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * arm_ω n (b, k)) (ε₁ * r ^ (1 / (n : ℝ))) := by
      have hev := (hk_j ▸ hκ_tend j).eventually (Metric.ball_mem_nhds (arm_ω n (b, k)) hε₁)
      filter_upwards [hev, eventually_ge_atTop R₁] with r hr hrR
      have hr_pos : 0 < r := by linarith
      have hrn_pos : 0 < r ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos hr_pos _
      simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hr ⊢
      have heqv : z_init j r - ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * arm_ω n (b, k) =
          ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * (z_init j r / ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) - arm_ω n (b, k)) := by
        have hrn0 : ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrn_pos.ne'
        field_simp [hrn0]
      rw [heqv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrn_pos.le, mul_comm (r ^ (1 / (n : ℝ)))]
      exact mul_lt_mul_of_pos_right hr hrn_pos
    obtain ⟨r, hri, hrj, hrR⟩ := (hi_ball.and (hj_ball.and (eventually_ge_atTop R₁))).exists
    have heval_eq : Q.eval (z_init i r) = Q.eval (z_init j r) := by
      rw [(hz_init_prop i).2.2.2.1 r (mem_Ici.mpr (by linarith [hR₁, hrR])),
        (hz_init_prop j).2.2.2.1 r (mem_Ici.mpr (by linarith [hR₁, hrR]))]
    have hz_eq := hinj r hrR hri hrj heval_eq
    exact hinit_inj i j r (mem_Ici.mpr (by linarith [hR₁, hrR])) hz_eq
  have hκ_bij : Function.Bijective κ :=
    (Fintype.bijective_iff_injective_and_card κ).mpr ⟨hκ_inj, rfl⟩
  let eκ := Equiv.ofBijective κ hκ_bij
  let z : Fin n → ℝ → ℂ := fun k => z_init (eκ.symm k)
  refine ⟨z, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun k => (hz_init_prop (eκ.symm k)).1
  · exact fun k => (hz_init_prop (eκ.symm k)).2.1
  · exact fun k r hr => (hz_init_prop (eκ.symm k)).2.2.2.1 r hr
  · exact fun k r hr => (hz_init_prop (eκ.symm k)).2.2.2.2 r hr
  · intro k
    have hk : κ (eκ.symm k) = k := eκ.apply_symm_apply k
    simpa [z, hk] using hκ_tend (eκ.symm k)
  · intro k
    obtain ⟨_, _, R₀, hR₀, hbd⟩ := (hasymp (eκ.symm k)).2.1
    exact ⟨R₀, hR₀, hbd⟩
  · intro hQc k
    obtain ⟨k', C, hC, R₀, hR₀, hrate⟩ := (hasymp (eκ.symm k)).2.2 hQc
    have hk_eq : k' = k := by
      have h1 : Tendsto (fun r : ℝ => z k r / ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ)) atTop
          (𝓝 (arm_ω n (b, k))) := by
        have hk : κ (eκ.symm k) = k := eκ.apply_symm_apply k
        simpa [z, hk] using hκ_tend (eκ.symm k)
      have h2 : Tendsto (fun r : ℝ => z k r / ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ)) atTop
          (𝓝 (arm_ω n (b, k'))) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hlim0 : Tendsto (fun r : ℝ => C * r ^ (-1 / (n : ℝ))) atTop (𝓝 0) := by
          have hpow0 := tendsto_rpow_neg_atTop (by positivity : 0 < 1 / (n : ℝ))
          simpa [neg_div, one_div] using hpow0.const_mul C
        obtain ⟨R₃, hR₃⟩ := Metric.tendsto_atTop.mp hlim0 ε hε
        refine ⟨max R₀ R₃, fun r hr => ?_⟩
        have hrR₀ : R₀ ≤ r := le_trans (le_max_left _ _) hr
        have hrR₃ : R₃ ≤ r := le_trans (le_max_right _ _) hr
        have hr_pos : 0 < r := by linarith [hR₀, hrR₀]
        have hrn_pos : 0 < r ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos hr_pos _
        rw [dist_eq_norm]
        have hdiv_eq : z k r / ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) - arm_ω n (b, k') =
            (z k r - ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * arm_ω n (b, k')) /
              ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) := by
          have hrn0 : ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrn_pos.ne'
          field_simp [hrn0]
        rw [hdiv_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hrn_pos.le]
        have h1_le : C * r ^ (-1 / (n : ℝ)) / r ^ (1 / (n : ℝ)) ≤ C * r ^ (-1 / (n : ℝ)) :=
          div_le_self (mul_nonneg hC (Real.rpow_nonneg hr_pos.le _))
            (Real.one_le_rpow (by linarith [hR₀, hrR₀]) (by positivity))
        have h2_lt := hR₃ r hrR₃
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC (Real.rpow_nonneg hr_pos.le _))] at h2_lt
        exact lt_of_le_of_lt (div_le_div_of_nonneg_right (hrate r hrR₀) hrn_pos.le)
          (lt_of_le_of_lt h1_le h2_lt)
      exact arm_ω_inj hn1 b (tendsto_nhds_unique h2 h1)
    subst hk_eq
    exact ⟨C, hC, R₀, hR₀, hrate⟩
  · intro k₁ k₂ r hr heq
    exact eκ.symm.injective (hinit_inj (eκ.symm k₁) (eκ.symm k₂) r hr heq)

set_option maxHeartbeats 2400000 in
private noncomputable def mkBranchData {n : ℕ} (hn : 6 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n)
    (hQcv : ∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1) : BranchData n Q := by
  classical
  have hn1 : 1 ≤ n := by omega
  let zf := (mkBranchData_for_bool hn hQm hQd hQcv false).choose
  have hfp := (mkBranchData_for_bool hn hQm hQd hQcv false).choose_spec
  let zt := (mkBranchData_for_bool hn hQm hQd hQcv true).choose
  have htp := (mkBranchData_for_bool hn hQm hQd hQcv true).choose_spec
  let z : (Bool × Fin n) → ℝ → ℂ := fun j => if j.1 then zt j.2 else zf j.2
  have hz_disj : ∀ j₁ j₂ : Bool × Fin n, ∀ r₁ ∈ Ici (2 : ℝ), ∀ r₂ ∈ Ici (2 : ℝ),
      z j₁ r₁ = z j₂ r₂ → j₁ = j₂ ∧ r₁ = r₂ := by
    intro j₁ j₂ r₁ hr₁ r₂ hr₂ heq
    have hev1 : Q.eval (z j₁ r₁) = (arm_σ j₁.1 : ℂ) * (r₁ : ℂ) := by
      dsimp only [z]
      cases hb : j₁.1 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte]
      · exact hfp.2.2.1 j₁.2 r₁ hr₁
      · exact htp.2.2.1 j₁.2 r₁ hr₁
    have hev2 : Q.eval (z j₂ r₂) = (arm_σ j₂.1 : ℂ) * (r₂ : ℂ) := by
      dsimp only [z]
      cases hb : j₂.1 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte]
      · exact hfp.2.2.1 j₂.2 r₂ hr₂
      · exact htp.2.2.1 j₂.2 r₂ hr₂
    have hre : arm_σ j₁.1 * r₁ = arm_σ j₂.1 * r₂ := by
      have h1 := congr_arg Complex.re (hev1.symm.trans (congr_arg (eval · Q) heq |>.trans hev2))
      simpa using h1
    have hb_eq : j₁.1 = j₂.1 := by
      cases h1 : j₁.1 <;> cases h2 : j₂.1
      · rfl
      · simp [arm_σ, h1, h2] at hre; linarith [mem_Ici.mp hr₁, mem_Ici.mp hr₂]
      · simp [arm_σ, h1, h2] at hre; linarith [mem_Ici.mp hr₁, mem_Ici.mp hr₂]
      · rfl
    have hr_eq : r₁ = r₂ := by
      rw [hb_eq] at hre
      cases h2 : j₂.1 <;> simp [arm_σ, h2] at hre <;> linarith
    subst hr_eq
    have hk_eq : j₁.2 = j₂.2 := by
      dsimp only [z] at heq
      cases h1 : j₁.1
      · have h2 : j₂.1 = false := hb_eq.symm.trans h1
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at heq
        exact hfp.2.2.2.2.2.2.2 j₁.2 j₂.2 r₁ hr₁ heq
      · have h2 : j₂.1 = true := hb_eq.symm.trans h1
        simp only [h1, h2, ↓reduceIte] at heq
        exact htp.2.2.2.2.2.2.2 j₁.2 j₂.2 r₁ hr₁ heq
    exact ⟨Prod.ext hb_eq hk_eq, rfl⟩
  have hroots : ∀ b : Bool, ∀ r ∈ Ioi (2 : ℝ),
      (Q - C ((arm_σ b : ℂ) * (r : ℂ))).roots =
        (Finset.univ.image (fun k : Fin n => z (b, k) r)).val := by
    intro b r hr
    let p : ℂ[X] := Q - C ((arm_σ b : ℂ) * (r : ℂ))
    have hp_mon : p.Monic := by
      have hdegC : (C ((arm_σ b : ℂ) * (r : ℂ))).degree < Q.degree := by
        rw [Polynomial.degree_eq_natDegree hQm.ne_zero, hQd]
        exact degree_C_le.trans_lt (by exact_mod_cast hn1)
      exact hQm.sub_of_left hdegC
    have hp_deg : p.natDegree = n := by
      simpa [p, hQd] using (natDegree_sub_C : (Q - C ((arm_σ b : ℂ) * (r : ℂ))).natDegree = Q.natDegree)
    have hp_sp : p.Splits := IsAlgClosed.splits p
    have hp_card : p.roots.card = n := by
      rw [← hp_deg]; exact hp_sp.natDegree_eq_card_roots.symm
    let S : Finset ℂ := Finset.univ.image (fun k : Fin n => z (b, k) r)
    have hS_inj : Function.Injective (fun k : Fin n => z (b, k) r) := fun k₁ k₂ h =>
      ((hz_disj (b, k₁) (b, k₂) r (mem_Ioi.mp hr).le r (mem_Ioi.mp hr).le h).1 |> congr_arg Prod.snd)
    have hS_card : S.card = n := by
      dsimp [S]
      rw [Finset.card_image_of_injective _ hS_inj, Finset.card_fin]
    have hS_sub : S.val ≤ p.roots := by
      rw [Multiset.le_iff_count]
      intro w
      by_cases hw : w ∈ S
      · simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hw
        obtain ⟨k, rfl⟩ := hw
        have hw_root : p.IsRoot (z (b, k) r) := by
          simp only [IsRoot, p, eval_sub, eval_C]
          have hev : Q.eval (z (b, k) r) = (arm_σ b : ℂ) * (r : ℂ) := by
            dsimp only [z]; cases b <;> [exact hfp.2.2.1 k r (mem_Ioi.mp hr).le; exact htp.2.2.1 k r (mem_Ioi.mp hr).le]
          rw [hev, sub_self]
        have hw_mem : z (b, k) r ∈ p.roots := (mem_roots hp_mon.ne_zero).mpr hw_root
        have hcnt1 : S.val.count (z (b, k) r) = 1 := Multiset.count_eq_one_of_mem S.nodup (Finset.mem_val.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩))
        have hcnt2 : 1 ≤ p.roots.count (z (b, k) r) := Multiset.count_pos.mpr hw_mem
        omega
      · have hcnt0 : S.val.count w = 0 := Multiset.count_eq_zero.mpr hw
        omega
    symm
    exact Multiset.eq_of_le_of_card_le hS_sub (by rw [Finset.card_val, hS_card, hp_card])
  refine
    { z := z
      cont := by rintro ⟨_ | _, k⟩ <;> [exact hfp.1 k; exact htp.1 k]
      analytic := by rintro ⟨_ | _, k⟩ <;> [exact hfp.2.1 k; exact htp.2.1 k]
      eval_eq := by rintro ⟨_ | _, k⟩ r hr <;> [exact hfp.2.2.1 k r hr; exact htp.2.2.1 k r hr]
      hasDeriv := by rintro ⟨_ | _, k⟩ r hr <;> [exact hfp.2.2.2.1 k r hr; exact htp.2.2.2.1 k r hr]
      tendsto_omega := by rintro ⟨_ | _, k⟩ <;> [exact hfp.2.2.2.2.1 k; exact htp.2.2.2.2.1 k]
      norm_bd := by rintro ⟨_ | _, k⟩ <;> [exact hfp.2.2.2.2.2.1 k; exact htp.2.2.2.2.2.1 k]
      rate_zero := by intro hQc; rintro ⟨_ | _, k⟩ <;> [exact hfp.2.2.2.2.2.2.1 hQc k; exact htp.2.2.2.2.2.2.1 hQc k]
      disjoint := hz_disj
      roots_eq := hroots
      preimage_iff := fun b r hr w => by
        let p : ℂ[X] := Q - C ((arm_σ b : ℂ) * (r : ℂ))
        have hp_mon : p.Monic := by
          have hdegC : (C ((arm_σ b : ℂ) * (r : ℂ))).degree < Q.degree := by
            rw [Polynomial.degree_eq_natDegree hQm.ne_zero, hQd]
            exact degree_C_le.trans_lt (by exact_mod_cast hn1)
          exact hQm.sub_of_left hdegC
        have hr_mem : Q.eval w = (arm_σ b : ℂ) * (r : ℂ) ↔ w ∈ p.roots := by
          rw [mem_roots hp_mon.ne_zero]
          simp [IsRoot, p, sub_eq_zero]
        rw [hr_mem, hroots b r hr]
        simp only [Finset.mem_val, Finset.mem_image, Finset.mem_univ, true_and]
        exact exists_congr fun _ => eq_comm }

end BranchConstruction

section AsymptoticBounds

private lemma branch_deriv_ne_zero {n : ℕ} {Q : ℂ[X]} (bQ : BranchData n Q)
    (hQcv : ∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1)
    (j : Bool × Fin n) {r : ℝ} (hr : r ∈ Ioi (2 : ℝ)) :
    Q.derivative.eval (bQ.z j r) ≠ 0 := by
  apply poly_deriv_ne_zero_of_one_lt hQcv
  rw [bQ.eval_eq j r (mem_Ioi.mp hr).le, norm_mul, norm_arm_σ, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [mem_Ioi.mp hr])]
  exact lt_trans one_lt_two hr

private lemma branch_deriv_asymptotic {n : ℕ} (hn : 6 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n)
    (bQ : BranchData n Q) (j : Bool × Fin n) :
    Tendsto (fun r : ℝ => (n : ℂ) * ((r ^ (1 - 1 / (n : ℝ)) : ℝ) : ℂ) * branchDeriv bQ j r)
      atTop (𝓝 (arm_ω n j)) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let B' : ℝ := ∑ m ∈ Finset.range (n - 1), (m + 1 : ℝ) * ‖Q.coeff (m + 1)‖
  have hQ_deriv_split : ∀ w : ℂ,
      Q.derivative.eval w = (n : ℂ) * w ^ (n - 1) +
        ∑ m ∈ Finset.range (n - 1), ((m + 1 : ℕ) : ℂ) * Q.coeff (m + 1) * w ^ m := by
    intro w
    have hdeg_d : Q.derivative.natDegree = n - 1 := by
      rw [Polynomial.natDegree_derivative, hQd]
    have hlead_d : Q.derivative.coeff (n - 1) = (n : ℂ) := by
      rw [coeff_derivative, show (n - 1) + 1 = n by omega, ← hQd, hQm.coeff_natDegree, hQd,
        one_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      ring
    rw [eval_eq_sum_range, hdeg_d, Finset.sum_range_succ, hlead_d]
    have hsum : ∑ m ∈ Finset.range (n - 1), Q.derivative.coeff m * w ^ m =
        ∑ m ∈ Finset.range (n - 1), ((m + 1 : ℕ) : ℂ) * Q.coeff (m + 1) * w ^ m := by
      apply Finset.sum_congr rfl; intro m _
      rw [coeff_derivative]; push_cast; ring
    rw [hsum, add_comm]
  obtain ⟨R₀, hR₀, hz_bd⟩ := bQ.norm_bd j
  have hder_ratio : Tendsto (fun r : ℝ =>
      Q.derivative.eval (bQ.z j r) / ((n : ℂ) * ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) ^ (n - 1)))
      atTop (𝓝 ((arm_ω n j) ^ (n - 1))) := by
    let u : ℝ → ℂ := fun r => bQ.z j r / ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ)
    have hmain : Tendsto (fun r : ℝ => (u r) ^ (n - 1)) atTop (𝓝 ((arm_ω n j) ^ (n - 1))) :=
      (bQ.tendsto_omega j).pow (n - 1)
    have hrem_tend : Tendsto (fun r : ℝ =>
        (∑ m ∈ Finset.range (n - 1), ((m + 1 : ℕ) : ℂ) * Q.coeff (m + 1) * (bQ.z j r) ^ m) /
          ((n : ℂ) * ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) ^ (n - 1)))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hle_rem : ∀ᶠ r in atTop,
          ‖(∑ m ∈ Finset.range (n - 1), ((m + 1 : ℕ) : ℂ) * Q.coeff (m + 1) * (bQ.z j r) ^ m) /
            ((n : ℂ) * ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) ^ (n - 1))‖ ≤
            (B' * 2 ^ (n - 2) / (n : ℝ)) * r ^ (-1 / (n : ℝ)) := by
        filter_upwards [eventually_ge_atTop R₀] with r hr
        have hr_pos : 0 < r := by linarith
        have hrn_pos : 0 < r ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos hr_pos _
        have hrn1 : 1 ≤ r ^ (1 / (n : ℝ)) := Real.one_le_rpow (by linarith) (by positivity)
        rw [norm_div, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hrn_pos.le]
        have hnum : ‖∑ m ∈ Finset.range (n - 1), ((m + 1 : ℕ) : ℂ) * Q.coeff (m + 1) * (bQ.z j r) ^ m‖ ≤
            B' * (2 * r ^ (1 / (n : ℝ))) ^ (n - 2) := by
          calc ‖∑ m ∈ Finset.range (n - 1), ((m + 1 : ℕ) : ℂ) * Q.coeff (m + 1) * (bQ.z j r) ^ m‖
              ≤ ∑ m ∈ Finset.range (n - 1), (m + 1 : ℝ) * ‖Q.coeff (m + 1)‖ * ‖bQ.z j r‖ ^ m := by
                refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun m _ => ?_)
                rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Nat.cast_add, Nat.cast_one]
            _ ≤ ∑ m ∈ Finset.range (n - 1), (m + 1 : ℝ) * ‖Q.coeff (m + 1)‖ *
                  (2 * r ^ (1 / (n : ℝ))) ^ (n - 2) := by
                refine Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact (pow_le_pow_left₀ (norm_nonneg _) (hz_bd r hr) m).trans
                  (pow_le_pow_right₀ (by linarith) (by rw [Finset.mem_range] at hm; omega))
            _ = B' * (2 * r ^ (1 / (n : ℝ))) ^ (n - 2) := by rw [← Finset.sum_mul]
        have hpow_div : (r ^ (1 / (n : ℝ))) ^ (n - 2) / (r ^ (1 / (n : ℝ))) ^ (n - 1) =
            r ^ (-1 / (n : ℝ)) := by
          have h1 : (r ^ (1 / (n : ℝ))) ^ (n - 1) = (r ^ (1 / (n : ℝ))) ^ (n - 2) * r ^ (1 / (n : ℝ)) := by
            conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
          rw [h1, div_mul_eq_div_div, div_self (pow_ne_zero _ hrn_pos.ne'), one_div,
            ← Real.rpow_neg hr_pos.le]
          congr 1; ring
        calc ‖∑ m ∈ Finset.range (n - 1), ((m + 1 : ℕ) : ℂ) * Q.coeff (m + 1) * (bQ.z j r) ^ m‖ /
              ((n : ℝ) * (r ^ (1 / (n : ℝ))) ^ (n - 1))
            ≤ (B' * (2 * r ^ (1 / (n : ℝ))) ^ (n - 2)) / ((n : ℝ) * (r ^ (1 / (n : ℝ))) ^ (n - 1)) :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ = (B' * 2 ^ (n - 2) / (n : ℝ)) *
                ((r ^ (1 / (n : ℝ))) ^ (n - 2) / (r ^ (1 / (n : ℝ))) ^ (n - 1)) := by
              rw [mul_pow]; ring
          _ = (B' * 2 ^ (n - 2) / (n : ℝ)) * r ^ (-1 / (n : ℝ)) := by rw [hpow_div]
      have h0 : Tendsto (fun r : ℝ => (B' * 2 ^ (n - 2) / (n : ℝ)) * r ^ (-1 / (n : ℝ))) atTop (𝓝 0) := by
        have hpow0 := tendsto_rpow_neg_atTop (by positivity : 0 < 1 / (n : ℝ))
        simpa [neg_div, one_div] using hpow0.const_mul (B' * 2 ^ (n - 2) / (n : ℝ))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (Eventually.of_forall fun _ => norm_nonneg _) hle_rem
    have hsplit_eq : ∀ᶠ r in atTop,
        Q.derivative.eval (bQ.z j r) / ((n : ℂ) * ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) ^ (n - 1)) =
          (u r) ^ (n - 1) +
            (∑ m ∈ Finset.range (n - 1), ((m + 1 : ℕ) : ℂ) * Q.coeff (m + 1) * (bQ.z j r) ^ m) /
              ((n : ℂ) * ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) ^ (n - 1)) := by
      filter_upwards [eventually_ge_atTop R₀] with r hr
      have hr_pos : 0 < r := by linarith
      have hrn0 : ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hr_pos _).ne'
      rw [hQ_deriv_split, add_div]
      congr 1
      dsimp [u]
      rw [div_pow]
      field_simp [hn_ne, pow_ne_zero (n - 1) hrn0]
    simpa using (hmain.add hrem_tend).congr' (hsplit_eq.mono fun _ h => h.symm)
  have hinv_tend : Tendsto (fun r : ℝ =>
      (arm_σ j.1 : ℂ) / (Q.derivative.eval (bQ.z j r) /
        ((n : ℂ) * ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) ^ (n - 1))))
      atTop (𝓝 ((arm_σ j.1 : ℂ) / (arm_ω n j) ^ (n - 1))) := by
    refine tendsto_const_nhds.div hder_ratio ?_
    exact pow_ne_zero _ fun h => by
      have hn1_norm := norm_arm_ω n j
      rw [h, norm_zero] at hn1_norm
      norm_num at hn1_norm
  have hlim_eq : (arm_σ j.1 : ℂ) / (arm_ω n j) ^ (n - 1) = arm_ω n j := by
    rw [show (arm_σ j.1 : ℂ) = arm_ω n j ^ n from (arm_ω_pow hn1 j).symm]
    have hne : arm_ω n j ≠ 0 := fun h => by
      have hn1_norm := norm_arm_ω n j
      rw [h, norm_zero] at hn1_norm
      norm_num at hn1_norm
    have hn_pow : arm_ω n j ^ n = arm_ω n j ^ ((n - 1) + 1) := by congr 1; omega
    rw [hn_pow, pow_succ]
    field_simp [pow_ne_zero (n - 1) hne]
  rw [hlim_eq] at hinv_tend
  refine hinv_tend.congr' ?_
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with r hr
  have hr_pos : 0 < r := by linarith
  have hpow_r : (r ^ (1 / (n : ℝ))) ^ (n - 1) = r ^ (1 - 1 / (n : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]
    congr 1; rw [Nat.cast_sub hn1, Nat.cast_one]; field_simp [hn_pos.ne']
  dsimp [branchDeriv]
  rw [← Complex.ofReal_pow, hpow_r]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

private lemma branch_diff_tendsto_zero {n : ℕ} (hn : 6 ≤ n) {G F : ℂ[X]}
    (hGc : G.coeff (n - 1) = 0) (hFc : F.coeff (n - 1) = 0)
    (bG : BranchData n G) (bF : BranchData n F) (j : Bool × Fin n) :
    (∃ C ≥ (0 : ℝ), ∃ R₀ ≥ (3 : ℝ), ∀ r ≥ R₀, ‖bG.z j r - bF.z j r‖ ≤ C * r ^ (-1 / (n : ℝ))) ∧
      Tendsto (fun r : ℝ => bG.z j r - bF.z j r) atTop (𝓝 0) := by
  obtain ⟨CG, hCG, RG, hRG, hrateG⟩ := bG.rate_zero hGc j
  obtain ⟨CF, hCF, RF, hRF, hrateF⟩ := bF.rate_zero hFc j
  let R₀ := max 3 (max RG RF)
  have hrate : ∀ r ≥ R₀, ‖bG.z j r - bF.z j r‖ ≤ (CG + CF) * r ^ (-1 / (n : ℝ)) := by
    intro r hr
    have h1 := hrateG r (le_trans (le_trans (le_max_left _ _) (le_max_right 3 _)) hr)
    have h2 := hrateF r (le_trans (le_trans (le_max_right _ _) (le_max_right 3 _)) hr)
    calc ‖bG.z j r - bF.z j r‖
        = ‖(bG.z j r - ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * arm_ω n j) -
            (bF.z j r - ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * arm_ω n j)‖ := by ring_nf
      _ ≤ ‖bG.z j r - ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * arm_ω n j‖ +
            ‖bF.z j r - ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * arm_ω n j‖ := norm_sub_le _ _
      _ ≤ CG * r ^ (-1 / (n : ℝ)) + CF * r ^ (-1 / (n : ℝ)) := add_le_add h1 h2
      _ = (CG + CF) * r ^ (-1 / (n : ℝ)) := by ring
  refine ⟨⟨CG + CF, add_nonneg hCG hCF, R₀, le_max_left _ _, hrate⟩, ?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim0 : Tendsto (fun r : ℝ => (CG + CF) * r ^ (-1 / (n : ℝ))) atTop (𝓝 0) := by
    have hpow0 := tendsto_rpow_neg_atTop (by positivity : 0 < 1 / (n : ℝ))
    have heq : (fun r : ℝ => (CG + CF) * r ^ (-1 / (n : ℝ))) = fun r => (CG + CF) * r ^ (-(1 / (n : ℝ))) := by
      ext r; congr 2; ring
    rw [heq]; simpa [mul_zero] using hpow0.const_mul (CG + CF)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop R₀] with r hr
  exact hrate r hr

private lemma branch_deriv_diff_bound {n : ℕ} (hn : 6 ≤ n) {G F : ℂ[X]}
    (hGm : G.Monic) (hGd : G.natDegree = n) (hGc : G.coeff (n - 1) = 0)
    (hGcv : ∀ x : ℂ, G.derivative.IsRoot x → ‖G.eval x‖ ≤ 1)
    (hFm : F.Monic) (hFd : F.natDegree = n) (hFc : F.coeff (n - 1) = 0)
    (hFcv : ∀ x : ℂ, F.derivative.IsRoot x → ‖F.eval x‖ ≤ 1)
    (bG : BranchData n G) (bF : BranchData n F) (j : Bool × Fin n) :
    ∃ C ≥ (0 : ℝ), ∀ r ∈ Ici (3 : ℝ),
      ‖branchDeriv bG j r - branchDeriv bF j r‖ ≤ C * r ^ (-1 - 1 / (n : ℝ)) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  obtain ⟨Cd, hCd, Rd, hRd, hdiff_rate⟩ := (branch_diff_tendsto_zero hn hGc hFc bG bF j).1
  obtain ⟨RG, hRG, hbdG⟩ := bG.norm_bd j
  obtain ⟨RF, hRF, hbdF⟩ := bF.norm_bd j
  have hasympG : ∀ᶠ r in atTop,
      ‖(n : ℂ) * ((r ^ (1 - 1 / (n : ℝ)) : ℝ) : ℂ) * branchDeriv bG j r - arm_ω n j‖ < 1 / 2 :=
    ((branch_deriv_asymptotic hn hGm hGd bG j).eventually (Metric.ball_mem_nhds (arm_ω n j) (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ hr => by simpa [Metric.mem_ball, dist_eq_norm] using hr
  have hasympF : ∀ᶠ r in atTop,
      ‖(n : ℂ) * ((r ^ (1 - 1 / (n : ℝ)) : ℝ) : ℂ) * branchDeriv bF j r - arm_ω n j‖ < 1 / 2 :=
    ((branch_deriv_asymptotic hn hFm hFd bF j).eventually (Metric.ball_mem_nhds (arm_ω n j) (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ hr => by simpa [Metric.mem_ball, dist_eq_norm] using hr
  obtain ⟨Ra, hRa⟩ := eventually_atTop.mp (hasympG.and hasympF)
  let R₁ : ℝ := max (max 3 Rd) (max (max RG RF) Ra)
  have hQ_deriv_split : ∀ (Q : ℂ[X]), Q.Monic → Q.natDegree = n → Q.coeff (n - 1) = 0 →
      ∀ w : ℂ, Q.derivative.eval w = (n : ℂ) * w ^ (n - 1) +
        ∑ m ∈ Finset.range (n - 2), ((m + 1 : ℕ) : ℂ) * Q.coeff (m + 1) * w ^ m := by
    intro Q hQm hQd hQc w
    have hdeg_d : Q.derivative.natDegree = n - 1 := by
      rw [Polynomial.natDegree_derivative, hQd]
    have hlead_d : Q.derivative.coeff (n - 1) = (n : ℂ) := by
      rw [coeff_derivative, show (n - 1) + 1 = n by omega, ← hQd, hQm.coeff_natDegree, hQd,
        one_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      ring
    have hn1_eq : n - 1 = (n - 2) + 1 := by omega
    rw [eval_eq_sum_range, hdeg_d, Finset.sum_range_succ, hlead_d, hn1_eq, Finset.sum_range_succ]
    have htop0 : Q.derivative.coeff (n - 2) = 0 := by
      rw [coeff_derivative, show (n - 2) + 1 = n - 1 by omega, hQc, zero_mul]
    rw [htop0, zero_mul, add_zero]
    have hsum : ∑ m ∈ Finset.range (n - 2), Q.derivative.coeff m * w ^ m =
        ∑ m ∈ Finset.range (n - 2), ((m + 1 : ℕ) : ℂ) * Q.coeff (m + 1) * w ^ m := by
      apply Finset.sum_congr rfl; intro m _
      rw [coeff_derivative]; push_cast; ring
    rw [hsum, add_comm]
  let BG' : ℝ := ∑ m ∈ Finset.range (n - 2), (m + 1 : ℝ) * ‖G.coeff (m + 1)‖
  let BF' : ℝ := ∑ m ∈ Finset.range (n - 2), (m + 1 : ℝ) * ‖F.coeff (m + 1)‖
  let C_asymp : ℝ := (9 / 4 : ℝ) / (n : ℝ) ^ 2 *
    ((n : ℝ) * (n - 1 : ℕ) * 2 ^ (n - 2) * Cd + (BG' + BF') * 2 ^ (n - 3))
  have hC_asymp : 0 ≤ C_asymp := by
    have : 0 ≤ BG' := Finset.sum_nonneg fun _ _ => by positivity
    have : 0 ≤ BF' := Finset.sum_nonneg fun _ _ => by positivity
    positivity
  have hbound_tail : ∀ r ≥ R₁,
      ‖branchDeriv bG j r - branchDeriv bF j r‖ ≤ C_asymp * r ^ (-1 - 1 / (n : ℝ)) := by
    intro r hr
    have hr_pos : 0 < r := by
      linarith [(le_max_left (3 : ℝ) Rd).trans (le_max_left (max 3 Rd) (max (max RG RF) Ra))]
    have hRa_r := hRa r (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hr)
    have hG_norm_lt : ‖(n : ℂ) * ((r ^ (1 - 1 / (n : ℝ)) : ℝ) : ℂ) * branchDeriv bG j r‖ < 3 / 2 := by
      have h1 := norm_le_norm_sub_add
        ((n : ℂ) * ((r ^ (1 - 1 / (n : ℝ)) : ℝ) : ℂ) * branchDeriv bG j r) (arm_ω n j)
      rw [norm_arm_ω] at h1
      linarith [hRa_r.1]
    have hF_norm_lt : ‖(n : ℂ) * ((r ^ (1 - 1 / (n : ℝ)) : ℝ) : ℂ) * branchDeriv bF j r‖ < 3 / 2 := by
      have h1 := norm_le_norm_sub_add
        ((n : ℂ) * ((r ^ (1 - 1 / (n : ℝ)) : ℝ) : ℂ) * branchDeriv bF j r) (arm_ω n j)
      rw [norm_arm_ω] at h1
      linarith [hRa_r.2]
    have hG_inv_bd : ‖G.derivative.eval (bG.z j r)‖⁻¹ ≤ (3 / 2 : ℝ) / ((n : ℝ) * r ^ (1 - 1 / (n : ℝ))) := by
      have h1 : ‖(n : ℂ) * ((r ^ (1 - 1 / (n : ℝ)) : ℝ) : ℂ) * branchDeriv bG j r‖ =
          (n : ℝ) * r ^ (1 - 1 / (n : ℝ)) * ‖G.derivative.eval (bG.z j r)‖⁻¹ := by
        dsimp [branchDeriv]
        rw [norm_mul, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le _), norm_arm_σ]; simp only [one_div]
      exact (le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) * r ^ (1 - 1 / (n : ℝ)))).mpr
        (by rw [mul_comm, ← h1]; exact hG_norm_lt.le)
    have hF_inv_bd : ‖F.derivative.eval (bF.z j r)‖⁻¹ ≤ (3 / 2 : ℝ) / ((n : ℝ) * r ^ (1 - 1 / (n : ℝ))) := by
      have h1 : ‖(n : ℂ) * ((r ^ (1 - 1 / (n : ℝ)) : ℝ) : ℂ) * branchDeriv bF j r‖ =
          (n : ℝ) * r ^ (1 - 1 / (n : ℝ)) * ‖F.derivative.eval (bF.z j r)‖⁻¹ := by
        dsimp [branchDeriv]
        rw [norm_mul, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le _), norm_arm_σ]; simp only [one_div]
      exact (le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) * r ^ (1 - 1 / (n : ℝ)))).mpr
        (by rw [mul_comm, ← h1]; exact hF_norm_lt.le)
    have htel : ∀ (m : ℕ) (a b : ℂ), a ^ m - b ^ m = (a - b) * ∑ i ∈ Finset.range m, a ^ i * b ^ (m - 1 - i) := by
      intro m a b
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]; simp only [Nat.succ_sub_one]
        have h1 : (a - b) * ∑ i ∈ Finset.range m, a ^ i * b ^ (m - i) =
            b * ((a - b) * ∑ i ∈ Finset.range m, a ^ i * b ^ (m - 1 - i)) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          rw [show m - i = (m - 1 - i) + 1 by omega, pow_succ]; ring
        rw [mul_add, h1, ← ih, show m - m = 0 by omega, pow_zero, mul_one, pow_succ, pow_succ]; ring
    have hzG := hbdG r (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hr)
    have hzF := hbdF r (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hr)
    have hzd := hdiff_rate r (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr)
    have hmain_num : ‖(n : ℂ) * (bF.z j r) ^ (n - 1) - (n : ℂ) * (bG.z j r) ^ (n - 1)‖ ≤
        ((n : ℝ) * (n - 1 : ℕ) * 2 ^ (n - 2) * Cd) * r ^ ((n - 3 : ℤ) / (n : ℝ)) := by
      rw [← mul_sub, norm_mul, Complex.norm_natCast, htel (n - 1) (bF.z j r) (bG.z j r), norm_mul]
      have hsum_bd : ‖∑ i ∈ Finset.range (n - 1), (bF.z j r) ^ i * (bG.z j r) ^ (n - 1 - 1 - i)‖ ≤
          (n - 1 : ℕ) * (2 * r ^ (1 / (n : ℝ))) ^ (n - 2) := by
        calc ‖∑ i ∈ Finset.range (n - 1), (bF.z j r) ^ i * (bG.z j r) ^ (n - 1 - 1 - i)‖
            ≤ ∑ i ∈ Finset.range (n - 1), ‖bF.z j r‖ ^ i * ‖bG.z j r‖ ^ (n - 1 - 1 - i) := by
              refine (norm_sum_le _ _).trans_eq ?_; simp [norm_mul, norm_pow]
          _ ≤ ∑ _ ∈ Finset.range (n - 1), (2 * r ^ (1 / (n : ℝ))) ^ (n - 2) := by
              refine Finset.sum_le_sum fun i hi => ?_
              rw [Finset.mem_range] at hi
              calc ‖bF.z j r‖ ^ i * ‖bG.z j r‖ ^ (n - 1 - 1 - i)
                  ≤ (2 * r ^ (1 / (n : ℝ))) ^ i * (2 * r ^ (1 / (n : ℝ))) ^ (n - 1 - 1 - i) :=
                    mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hzF i)
                      (pow_le_pow_left₀ (norm_nonneg _) hzG _) (pow_nonneg (norm_nonneg _) _) (by positivity)
                _ = (2 * r ^ (1 / (n : ℝ))) ^ (n - 2) := by
                    rw [← pow_add, show i + (n - 1 - 1 - i) = n - 2 by omega]
          _ = (n - 1 : ℕ) * (2 * r ^ (1 / (n : ℝ))) ^ (n - 2) := by simp
      have hpow_comb : r ^ (-1 / (n : ℝ)) * (r ^ (1 / (n : ℝ))) ^ (n - 2) =
          r ^ ((n - 3 : ℤ) / (n : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le, ← Real.rpow_add hr_pos]
        congr 1; push_cast [show 2 ≤ n by omega]; field_simp [hn_pos.ne']; ring
      have hzd' : ‖bF.z j r - bG.z j r‖ ≤ Cd * r ^ (-1 / (n : ℝ)) := by
        simpa [norm_sub_rev] using hzd
      calc (n : ℝ) * (‖bF.z j r - bG.z j r‖ *
              ‖∑ i ∈ Finset.range (n - 1), (bF.z j r) ^ i * (bG.z j r) ^ (n - 1 - 1 - i)‖)
          ≤ (n : ℝ) * (Cd * r ^ (-1 / (n : ℝ)) * ((n - 1 : ℕ) * (2 * r ^ (1 / (n : ℝ))) ^ (n - 2))) := by
            gcongr
        _ = ((n : ℝ) * (n - 1 : ℕ) * 2 ^ (n - 2) * Cd) *
              (r ^ (-1 / (n : ℝ)) * (r ^ (1 / (n : ℝ))) ^ (n - 2)) := by rw [mul_pow]; ring
        _ = ((n : ℝ) * (n - 1 : ℕ) * 2 ^ (n - 2) * Cd) * r ^ ((n - 3 : ℤ) / (n : ℝ)) := by rw [hpow_comb]
    have hrem_bd : ∀ (Q : ℂ[X]) (zQ : ℂ), ‖zQ‖ ≤ 2 * r ^ (1 / (n : ℝ)) →
        ‖∑ m ∈ Finset.range (n - 2), ((m + 1 : ℕ) : ℂ) * Q.coeff (m + 1) * zQ ^ m‖ ≤
          (∑ m ∈ Finset.range (n - 2), (m + 1 : ℝ) * ‖Q.coeff (m + 1)‖) *
            2 ^ (n - 3) * r ^ ((n - 3 : ℤ) / (n : ℝ)) := by
      intro Q zQ hzQ
      have hpow_m : (r ^ (1 / (n : ℝ))) ^ (n - 3) = r ^ ((n - 3 : ℤ) / (n : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]
        congr 1; rw [Int.cast_sub]; push_cast [show 3 ≤ n by omega]; norm_num; ring
      calc ‖∑ m ∈ Finset.range (n - 2), ((m + 1 : ℕ) : ℂ) * Q.coeff (m + 1) * zQ ^ m‖
          ≤ ∑ m ∈ Finset.range (n - 2), (m + 1 : ℝ) * ‖Q.coeff (m + 1)‖ * ‖zQ‖ ^ m := by
            refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun m _ => ?_)
            rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Nat.cast_add, Nat.cast_one]
        _ ≤ ∑ m ∈ Finset.range (n - 2), (m + 1 : ℝ) * ‖Q.coeff (m + 1)‖ *
              (2 * r ^ (1 / (n : ℝ))) ^ (n - 3) := by
            refine Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact (pow_le_pow_left₀ (norm_nonneg _) hzQ m).trans
              (pow_le_pow_right₀ (by linarith [Real.one_le_rpow (by linarith [le_trans (le_max_left 3 Rd) (le_trans (le_max_left _ _) hr)] : 1 ≤ r) (by positivity : 0 ≤ 1 / (n : ℝ))])
                (by rw [Finset.mem_range] at hm; omega))
        _ = (∑ m ∈ Finset.range (n - 2), (m + 1 : ℝ) * ‖Q.coeff (m + 1)‖) *
              2 ^ (n - 3) * r ^ ((n - 3 : ℤ) / (n : ℝ)) := by
            rw [← Finset.sum_mul, mul_pow, hpow_m]; ring
    have hnum_diff : ‖F.derivative.eval (bF.z j r) - G.derivative.eval (bG.z j r)‖ ≤
        ((n : ℝ) * (n - 1 : ℕ) * 2 ^ (n - 2) * Cd + (BG' + BF') * 2 ^ (n - 3)) *
          r ^ ((n - 3 : ℤ) / (n : ℝ)) := by
      rw [hQ_deriv_split F hFm hFd hFc, hQ_deriv_split G hGm hGd hGc]
      have hrearr : ((n : ℂ) * (bF.z j r) ^ (n - 1) +
            ∑ m ∈ Finset.range (n - 2), ((m + 1 : ℕ) : ℂ) * F.coeff (m + 1) * (bF.z j r) ^ m) -
          ((n : ℂ) * (bG.z j r) ^ (n - 1) +
            ∑ m ∈ Finset.range (n - 2), ((m + 1 : ℕ) : ℂ) * G.coeff (m + 1) * (bG.z j r) ^ m) =
          ((n : ℂ) * (bF.z j r) ^ (n - 1) - (n : ℂ) * (bG.z j r) ^ (n - 1)) +
          ((∑ m ∈ Finset.range (n - 2), ((m + 1 : ℕ) : ℂ) * F.coeff (m + 1) * (bF.z j r) ^ m) -
           (∑ m ∈ Finset.range (n - 2), ((m + 1 : ℕ) : ℂ) * G.coeff (m + 1) * (bG.z j r) ^ m)) := by ring
      rw [hrearr]
      have hremG := hrem_bd G (bG.z j r) hzG
      have hremF := hrem_bd F (bF.z j r) hzF
      have h1 := norm_add_le
        ((n : ℂ) * (bF.z j r) ^ (n - 1) - (n : ℂ) * (bG.z j r) ^ (n - 1))
        ((∑ m ∈ Finset.range (n - 2), ((m + 1 : ℕ) : ℂ) * F.coeff (m + 1) * (bF.z j r) ^ m) -
         (∑ m ∈ Finset.range (n - 2), ((m + 1 : ℕ) : ℂ) * G.coeff (m + 1) * (bG.z j r) ^ m))
      have h2 := norm_sub_le
        (∑ m ∈ Finset.range (n - 2), ((m + 1 : ℕ) : ℂ) * F.coeff (m + 1) * (bF.z j r) ^ m)
        (∑ m ∈ Finset.range (n - 2), ((m + 1 : ℕ) : ℂ) * G.coeff (m + 1) * (bG.z j r) ^ m)
      linarith [h1, h2, hmain_num, hremG, hremF]
    have h3r : 3 ≤ r := le_trans (le_trans (le_max_left 3 Rd) (le_max_left _ _)) hr
    have hGne : G.derivative.eval (bG.z j r) ≠ 0 :=
      branch_deriv_ne_zero bG hGcv j (mem_Ioi.mpr (by linarith [h3r]))
    have hFne : F.derivative.eval (bF.z j r) ≠ 0 :=
      branch_deriv_ne_zero bF hFcv j (mem_Ioi.mpr (by linarith [h3r]))
    have hfrac_id : branchDeriv bG j r - branchDeriv bF j r =
        (arm_σ j.1 : ℂ) * (F.derivative.eval (bF.z j r) - G.derivative.eval (bG.z j r)) /
          (G.derivative.eval (bG.z j r) * F.derivative.eval (bF.z j r)) := by
      dsimp [branchDeriv]
      field_simp [hGne, hFne]
    rw [hfrac_id, norm_div, norm_mul, norm_mul, norm_arm_σ, one_mul, div_eq_mul_inv, mul_inv]
    have hpow_comb : r ^ ((n - 3 : ℤ) / (n : ℝ)) *
        ((r ^ (1 - 1 / (n : ℝ)))⁻¹ * (r ^ (1 - 1 / (n : ℝ)))⁻¹) = r ^ (-1 - 1 / (n : ℝ)) := by
      rw [← Real.rpow_neg hr_pos.le, ← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]
      congr 1; push_cast [show 3 ≤ n by omega]; field_simp [hn_pos.ne']; ring
    calc ‖F.derivative.eval (bF.z j r) - G.derivative.eval (bG.z j r)‖ *
          (‖G.derivative.eval (bG.z j r)‖⁻¹ * ‖F.derivative.eval (bF.z j r)‖⁻¹)
        ≤ (((n : ℝ) * (n - 1 : ℕ) * 2 ^ (n - 2) * Cd + (BG' + BF') * 2 ^ (n - 3)) *
            r ^ ((n - 3 : ℤ) / (n : ℝ))) *
          (((3 / 2 : ℝ) / ((n : ℝ) * r ^ (1 - 1 / (n : ℝ)))) *
            ((3 / 2 : ℝ) / ((n : ℝ) * r ^ (1 - 1 / (n : ℝ))))) := by
          gcongr
      _ = C_asymp * (r ^ ((n - 3 : ℤ) / (n : ℝ)) *
            ((r ^ (1 - 1 / (n : ℝ)))⁻¹ * (r ^ (1 - 1 / (n : ℝ)))⁻¹)) := by
          dsimp [C_asymp]; ring
      _ = C_asymp * r ^ (-1 - 1 / (n : ℝ)) := by rw [hpow_comb]
  have hcont_diff : ContinuousOn (fun r => ‖branchDeriv bG j r - branchDeriv bF j r‖) (Icc 3 R₁) := by
    have hzG_c : ContinuousOn (fun r => G.derivative.eval (bG.z j r)) (Icc 3 R₁) :=
      G.derivative.continuous.continuousOn.comp
        ((bG.cont j).mono fun _ h => mem_Ici.mpr (by linarith [h.1])) (mapsTo_univ _ _)
    have hzF_c : ContinuousOn (fun r => F.derivative.eval (bF.z j r)) (Icc 3 R₁) :=
      F.derivative.continuous.continuousOn.comp
        ((bF.cont j).mono fun _ h => mem_Ici.mpr (by linarith [h.1])) (mapsTo_univ _ _)
    have hdG_c : ContinuousOn (branchDeriv bG j) (Icc 3 R₁) :=
      continuousOn_const.div hzG_c fun r hr => branch_deriv_ne_zero bG hGcv j (mem_Ioi.mpr (by linarith [hr.1]))
    have hdF_c : ContinuousOn (branchDeriv bF j) (Icc 3 R₁) :=
      continuousOn_const.div hzF_c fun r hr => branch_deriv_ne_zero bF hFcv j (mem_Ioi.mpr (by linarith [hr.1]))
    exact (hdG_c.sub hdF_c).norm
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_diff
  let M_icc := max M₀ 0
  let C_tot := max C_asymp (M_icc * R₁ ^ (1 + 1 / (n : ℝ)))
  refine ⟨C_tot, le_trans hC_asymp (le_max_left _ _), fun r hr => ?_⟩
  rcases le_or_gt r R₁ with hr_le | hr_gt
  · have hr_pos : 0 < r := by linarith [mem_Ici.mp hr]
    have hbd_r : ‖branchDeriv bG j r - branchDeriv bF j r‖ ≤ M_icc := by
      have h1 := hM₀ r ⟨hr, hr_le⟩
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left _ _)
    have hrpow_le : r ^ (1 + 1 / (n : ℝ)) ≤ R₁ ^ (1 + 1 / (n : ℝ)) :=
      Real.rpow_le_rpow hr_pos.le hr_le (by positivity)
    have h1_le : 1 ≤ R₁ ^ (1 + 1 / (n : ℝ)) * r ^ (-1 - 1 / (n : ℝ)) := by
      rw [show (-1 - 1 / (n : ℝ)) = -(1 + 1 / (n : ℝ)) by ring, Real.rpow_neg hr_pos.le,
        ← div_eq_mul_inv]
      exact (one_le_div (Real.rpow_pos_of_pos hr_pos _)).mpr hrpow_le
    have h2 : M_icc ≤ (M_icc * R₁ ^ (1 + 1 / (n : ℝ))) * r ^ (-1 - 1 / (n : ℝ)) := by
      calc M_icc = M_icc * 1 := (mul_one _).symm
        _ ≤ M_icc * (R₁ ^ (1 + 1 / (n : ℝ)) * r ^ (-1 - 1 / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left h1_le (le_max_right _ _)
        _ = (M_icc * R₁ ^ (1 + 1 / (n : ℝ))) * r ^ (-1 - 1 / (n : ℝ)) := by ring
    exact hbd_r.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg hr_pos.le _)))
  · exact (hbound_tail r hr_gt.le).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith [mem_Ici.mp hr]) _))

end AsymptoticBounds

section CroftonRays

private noncomputable def badTheta (n : ℕ) : Set ℝ :=
  {θ ∈ Ioo (0 : ℝ) Real.pi | ∃ j : Bool × Fin n, Real.sin (arm_φ₀ n j - θ) = 0}

private lemma badTheta_finite (n : ℕ) : (badTheta n).Finite := by
  have hsub : badTheta n ⊆ ⋃ j : Bool × Fin n,
      {θ ∈ Ioo (0 : ℝ) Real.pi | Real.sin (arm_φ₀ n j - θ) = 0} := by
    rintro θ ⟨hθ, j, hj⟩
    exact Set.mem_iUnion.mpr ⟨j, hθ, hj⟩
  refine Set.Finite.subset (Set.finite_iUnion fun j => ?_) hsub
  let lo : ℤ := Int.floor (arm_φ₀ n j / Real.pi - 1)
  let hi : ℤ := Int.ceil (arm_φ₀ n j / Real.pi)
  refine (Finset.finite_toSet ((Finset.Icc lo hi).image
    fun k : ℤ => arm_φ₀ n j - (k : ℝ) * Real.pi)).subset ?_
  rintro θ ⟨hθ, hsin⟩
  rw [Real.sin_eq_zero_iff] at hsin
  obtain ⟨k, hk⟩ := hsin
  have hθ_eq : θ = arm_φ₀ n j - (k : ℝ) * Real.pi := by linarith
  have hk_lo : lo ≤ k := by
    have hlt : arm_φ₀ n j - (k : ℝ) * Real.pi < Real.pi := by linarith [hθ.2]
    have hdiv : arm_φ₀ n j / Real.pi - 1 < (k : ℝ) := by
      rw [sub_lt_iff_lt_add, div_lt_iff₀ Real.pi_pos]; linarith
    have hfl := Int.floor_le (arm_φ₀ n j / Real.pi - 1)
    have hcast : (lo : ℝ) < (k : ℝ) := by linarith
    exact (Int.cast_lt.mp hcast).le
  have hk_hi : k ≤ hi := by
    have hgt : 0 < arm_φ₀ n j - (k : ℝ) * Real.pi := by linarith [hθ.1]
    have hdiv : (k : ℝ) < arm_φ₀ n j / Real.pi := by
      rw [lt_div_iff₀ Real.pi_pos]; linarith
    exact Int.le_ceil_iff.mpr (by linarith [hdiv])
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_Icc]
  exact ⟨k, ⟨hk_lo, hk_hi⟩, hθ_eq.symm⟩

private lemma one_ray_crofton_eval {n : ℕ} (hn : 6 ≤ n) {G F : ℂ[X]}
    (hGm : G.Monic) (hGd : G.natDegree = n) (hGc : G.coeff (n - 1) = 0)
    (hGcv : ∀ x : ℂ, G.derivative.IsRoot x → ‖G.eval x‖ ≤ 1)
    (hFm : F.Monic) (hFd : F.natDegree = n) (hFc : F.coeff (n - 1) = 0)
    (hFcv : ∀ x : ℂ, F.derivative.IsRoot x → ‖F.eval x‖ ≤ 1)
    (bG : BranchData n G) (bF : BranchData n F)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi \ badTheta n) (j : Bool × Fin n) :
    let fG : ℝ → ℝ := fun r => (bG.z j r * Complex.exp (-(θ : ℂ) * Complex.I)).im
    let fF : ℝ → ℝ := fun r => (bF.z j r * Complex.exp (-(θ : ℂ) * Complex.I)).im
    let f'G : ℝ → ℝ := fun r => (branchDeriv bG j r * Complex.exp (-(θ : ℂ) * Complex.I)).im
    let f'F : ℝ → ℝ := fun r => (branchDeriv bF j r * Complex.exp (-(θ : ℂ) * Complex.I)).im
    (∀ h : ℝ, {r ∈ Ioi (3 : ℝ) | fG r = h}.Finite ∧ {r ∈ Ioi (3 : ℝ) | fF r = h}.Finite) ∧
      Integrable (fun h : ℝ =>
        (({r ∈ Ioi (3 : ℝ) | fG r = h}).ncard : ℝ) - (({r ∈ Ioi (3 : ℝ) | fF r = h}).ncard : ℝ)) ∧
      IntegrableOn (fun r : ℝ => |f'G r| - |f'F r|) (Ioi 3) ∧
      ∫ h : ℝ, ((({r ∈ Ioi (3 : ℝ) | fG r = h}).ncard : ℝ) -
        (({r ∈ Ioi (3 : ℝ) | fF r = h}).ncard : ℝ)) =
        ∫ r in Ioi (3 : ℝ), (|f'G r| - |f'F r|) := by
  intro fG fF f'G f'F
  have hn1 : 1 ≤ n := by omega
  have hsin_ne : Real.sin (arm_φ₀ n j - θ) ≠ 0 := fun h => hθ.2 ⟨hθ.1, j, h⟩
  have hrot_analytic : ∀ {Q : ℂ[X]} (bQ : BranchData n Q),
      (∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1) →
      AnalyticOnNhd ℝ (fun r => (branchDeriv bQ j r * Complex.exp (-(θ : ℂ) * Complex.I)).im) (Ioi 2) := by
    intro Q bQ hQcv r hr
    have ha_z : AnalyticAt ℝ (bQ.z j) r := bQ.analytic j r hr
    have ha_Qd : AnalyticAt ℝ (fun w => Q.derivative.eval w) (bQ.z j r) :=
      (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) Q.derivative (bQ.z j r) trivial).restrictScalars (𝕜 := ℝ)
    have ha_comp : AnalyticAt ℝ (fun t => Q.derivative.eval (bQ.z j t)) r := ha_Qd.comp ha_z
    have hne0 : Q.derivative.eval (bQ.z j r) ≠ 0 := branch_deriv_ne_zero bQ hQcv j hr
    have ha_inv : AnalyticAt ℝ (fun t => (Q.derivative.eval (bQ.z j t))⁻¹) r := ha_comp.inv hne0
    have ha_br : AnalyticAt ℝ (fun t => branchDeriv bQ j t * Complex.exp (-(θ : ℂ) * Complex.I)) r := by
      have heq : (fun t => branchDeriv bQ j t * Complex.exp (-(θ : ℂ) * Complex.I)) =
          fun t => ((arm_σ j.1 : ℂ) * (Q.derivative.eval (bQ.z j t))⁻¹) *
            Complex.exp (-(θ : ℂ) * Complex.I) := by
        ext t; dsimp [branchDeriv]; rw [div_eq_mul_inv]
      rw [heq]
      exact (analyticAt_const.mul ha_inv).mul analyticAt_const
    exact (Complex.imCLM.analyticAt _).comp ha_br
  have hf_cont : ∀ {Q : ℂ[X]} (bQ : BranchData n Q),
      ContinuousOn (fun r => (bQ.z j r * Complex.exp (-(θ : ℂ) * Complex.I)).im) (Ici 2) := by
    intro Q bQ
    exact Complex.continuous_im.continuousOn.comp
      ((bQ.cont j).mul continuousOn_const) (mapsTo_univ _ _)
  have hf'_cont : ∀ {Q : ℂ[X]} (bQ : BranchData n Q),
      (∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1) →
      ContinuousOn (fun r => (branchDeriv bQ j r * Complex.exp (-(θ : ℂ) * Complex.I)).im) (Ioi 2) := by
    intro Q bQ hQcv r hr
    exact (hrot_analytic bQ hQcv r hr).continuousAt.continuousWithinAt
  have hf_deriv : ∀ {Q : ℂ[X]} (bQ : BranchData n Q),
      ∀ r ∈ Ioi (2 : ℝ),
        HasDerivAt (fun t => (bQ.z j t * Complex.exp (-(θ : ℂ) * Complex.I)).im)
          ((branchDeriv bQ j r * Complex.exp (-(θ : ℂ) * Complex.I)).im) r := by
    intro Q bQ r hr
    have hd1 : HasDerivAt (fun t => bQ.z j t * Complex.exp (-(θ : ℂ) * Complex.I))
        (branchDeriv bQ j r * Complex.exp (-(θ : ℂ) * Complex.I)) r :=
      (bQ.hasDeriv j r hr).mul_const _
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt r hd1
  have hlim_der : ∀ {Q : ℂ[X]} (bQ : BranchData n Q), Q.Monic → Q.natDegree = n →
      Tendsto (fun r : ℝ => (n : ℝ) * r ^ (1 - 1 / (n : ℝ)) *
        (branchDeriv bQ j r * Complex.exp (-(θ : ℂ) * Complex.I)).im)
        atTop (𝓝 (Real.sin (arm_φ₀ n j - θ))) := by
    intro Q bQ hQm hQd
    have h1 := (branch_deriv_asymptotic hn hQm hQd bQ j).mul_const (Complex.exp (-(θ : ℂ) * Complex.I))
    have h2 := Complex.continuous_im.continuousAt.tendsto.comp h1
    have hlim_eq : (arm_ω n j * Complex.exp (-(θ : ℂ) * Complex.I)).im = Real.sin (arm_φ₀ n j - θ) := by
      dsimp [arm_ω]
      rw [← Complex.exp_add, show (arm_φ₀ n j : ℂ) * Complex.I + -(θ : ℂ) * Complex.I =
        ((arm_φ₀ n j - θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_im]
    rw [hlim_eq] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with r _
    simp only [Function.comp_apply, Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re,
      Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, add_zero, mul_zero]
    ring
  have hlim_val : ∀ {Q : ℂ[X]} (bQ : BranchData n Q),
      Tendsto (fun r : ℝ => (bQ.z j r * Complex.exp (-(θ : ℂ) * Complex.I)).im / r ^ (1 / (n : ℝ)))
        atTop (𝓝 (Real.sin (arm_φ₀ n j - θ))) := by
    intro Q bQ
    have h1 := (bQ.tendsto_omega j).mul_const (Complex.exp (-(θ : ℂ) * Complex.I))
    have h2 := Complex.continuous_im.continuousAt.tendsto.comp h1
    have hlim_eq : (arm_ω n j * Complex.exp (-(θ : ℂ) * Complex.I)).im = Real.sin (arm_φ₀ n j - θ) := by
      dsimp [arm_ω]
      rw [← Complex.exp_add, show (arm_φ₀ n j : ℂ) * Complex.I + -(θ : ℂ) * Complex.I =
        ((arm_φ₀ n j - θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_im]
    rw [hlim_eq] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with r hr
    have hdiv_im : (bQ.z j r / ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)).im =
        (bQ.z j r * Complex.exp (-(θ : ℂ) * Complex.I)).im / r ^ (1 / (n : ℝ)) := by
      rw [div_mul_eq_mul_div, Complex.div_ofReal_im]
    exact hdiv_im
  have hsign_ex : ∃ R₁ : ℝ, 3 < R₁ ∧
      (((∀ r ∈ Ici R₁, 0 < f'G r ∧ 0 < f'F r) ∧
        Tendsto fG atTop atTop ∧ Tendsto fF atTop atTop) ∨
       ((∀ r ∈ Ici R₁, f'G r < 0 ∧ f'F r < 0) ∧
        Tendsto fG atTop atBot ∧ Tendsto fF atTop atBot)) := by
    rcases lt_or_gt_of_ne hsin_ne with hneg | hpos
    · have hG := (hlim_der bG hGm hGd) (Iio_mem_nhds (by linarith : Real.sin (arm_φ₀ n j - θ) < 0))
      have hF := (hlim_der bF hFm hFd) (Iio_mem_nhds (by linarith : Real.sin (arm_φ₀ n j - θ) < 0))
      obtain ⟨RG, hRG⟩ := eventually_atTop.mp hG
      obtain ⟨RF, hRF⟩ := eventually_atTop.mp hF
      let R₁ : ℝ := max 4 (max RG RF)
      refine ⟨R₁, by dsimp [R₁]; linarith [le_max_left (4 : ℝ) (max RG RF)], Or.inr ⟨fun r hr => ?_, ?_, ?_⟩⟩
      · have hr_pos : 0 < r := by dsimp [R₁] at hr; linarith [mem_Ici.mp hr, le_max_left (4 : ℝ) (max RG RF)]
        have hmul_pos : 0 < (n : ℝ) * r ^ (1 - 1 / (n : ℝ)) := by positivity
        have h1 := hRG r (le_trans (le_trans (le_max_left _ _) (le_max_right 4 _)) (mem_Ici.mp hr))
        have h2 := hRF r (le_trans (le_trans (le_max_right _ _) (le_max_right 4 _)) (mem_Ici.mp hr))
        exact ⟨neg_of_mul_neg_right h1 hmul_pos.le, neg_of_mul_neg_right h2 hmul_pos.le⟩
      · have hpow_top : Tendsto (fun r : ℝ => r ^ (1 / (n : ℝ))) atTop atTop :=
          tendsto_rpow_atTop (by positivity)
        have hmul := Tendsto.neg_mul_atTop hneg (hlim_val bG) hpow_top
        refine hmul.congr' ?_
        filter_upwards [eventually_ge_atTop (3 : ℝ)] with r hr
        have hrn : r ^ (1 / (n : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
        exact div_mul_cancel₀ _ hrn
      · have hpow_top : Tendsto (fun r : ℝ => r ^ (1 / (n : ℝ))) atTop atTop :=
          tendsto_rpow_atTop (by positivity)
        have hmul := Tendsto.neg_mul_atTop hneg (hlim_val bF) hpow_top
        refine hmul.congr' ?_
        filter_upwards [eventually_ge_atTop (3 : ℝ)] with r hr
        have hrn : r ^ (1 / (n : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
        exact div_mul_cancel₀ _ hrn
    · have hG := (hlim_der bG hGm hGd) (Ioi_mem_nhds (by linarith : 0 < Real.sin (arm_φ₀ n j - θ)))
      have hF := (hlim_der bF hFm hFd) (Ioi_mem_nhds (by linarith : 0 < Real.sin (arm_φ₀ n j - θ)))
      obtain ⟨RG, hRG⟩ := eventually_atTop.mp hG
      obtain ⟨RF, hRF⟩ := eventually_atTop.mp hF
      let R₁ : ℝ := max 4 (max RG RF)
      refine ⟨R₁, by dsimp [R₁]; linarith [le_max_left (4 : ℝ) (max RG RF)], Or.inl ⟨fun r hr => ?_, ?_, ?_⟩⟩
      · have hr_pos : 0 < r := by dsimp [R₁] at hr; linarith [mem_Ici.mp hr, le_max_left (4 : ℝ) (max RG RF)]
        have hmul_pos : 0 < (n : ℝ) * r ^ (1 - 1 / (n : ℝ)) := by positivity
        have h1 := hRG r (le_trans (le_trans (le_max_left _ _) (le_max_right 4 _)) (mem_Ici.mp hr))
        have h2 := hRF r (le_trans (le_trans (le_max_right _ _) (le_max_right 4 _)) (mem_Ici.mp hr))
        exact ⟨pos_of_mul_pos_right h1 hmul_pos.le, pos_of_mul_pos_right h2 hmul_pos.le⟩
      · have hpow_top : Tendsto (fun r : ℝ => r ^ (1 / (n : ℝ))) atTop atTop :=
          tendsto_rpow_atTop (by positivity)
        have hmul := Tendsto.pos_mul_atTop hpos (hlim_val bG) hpow_top
        refine hmul.congr' ?_
        filter_upwards [eventually_ge_atTop (3 : ℝ)] with r hr
        have hrn : r ^ (1 / (n : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
        exact div_mul_cancel₀ _ hrn
      · have hpow_top : Tendsto (fun r : ℝ => r ^ (1 / (n : ℝ))) atTop atTop :=
          tendsto_rpow_atTop (by positivity)
        have hmul := Tendsto.pos_mul_atTop hpos (hlim_val bF) hpow_top
        refine hmul.congr' ?_
        filter_upwards [eventually_ge_atTop (3 : ℝ)] with r hr
        have hrn : r ^ (1 / (n : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
        exact div_mul_cancel₀ _ hrn
  obtain ⟨R₁, hR₁_3, htail⟩ := hsign_ex
  have hfin_zeros : ∀ {Q : ℂ[X]} (bQ : BranchData n Q),
      (∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1) →
      (branchDeriv bQ j R₁ * Complex.exp (-(θ : ℂ) * Complex.I)).im ≠ 0 →
      {r ∈ Ioo (3 : ℝ) R₁ | (branchDeriv bQ j r * Complex.exp (-(θ : ℂ) * Complex.I)).im = 0}.Finite := by
    intro Q bQ hQcv hne_R1
    by_contra hinf
    have hinf' : Set.Infinite {r ∈ Ioo (3 : ℝ) R₁ |
        (branchDeriv bQ j r * Complex.exp (-(θ : ℂ) * Complex.I)).im = 0} := hinf
    have hsubK : {r ∈ Ioo (3 : ℝ) R₁ |
        (branchDeriv bQ j r * Complex.exp (-(θ : ℂ) * Complex.I)).im = 0} ⊆ Icc 3 R₁ :=
      fun _ hr => Ioo_subset_Icc_self hr.1
    obtain ⟨r₀, hr₀_icc, hr₀_acc⟩ := hinf'.exists_accPt_of_subset_isCompact isCompact_Icc hsubK
    rw [accPt_iff_frequently_nhdsNE] at hr₀_acc
    have hfreq : ∃ᶠ r in 𝓝[≠] r₀,
        (branchDeriv bQ j r * Complex.exp (-(θ : ℂ) * Complex.I)).im = 0 :=
      hr₀_acc.mono fun _ hr => hr.2
    have hpre : IsPreconnected (Ioi (2 : ℝ)) := (convex_Ioi (2 : ℝ)).isPreconnected
    have heq0 := (hrot_analytic bQ hQcv).eqOn_zero_of_preconnected_of_frequently_eq_zero
      hpre (mem_Ioi.mpr (by linarith [hr₀_icc.1])) hfreq
    exact hne_R1 (heq0 (mem_Ioi.mpr (by linarith [hR₁_3] : 2 < R₁)))
  have hne_R1_G : f'G R₁ ≠ 0 := by
    rcases htail with ⟨hpos, _⟩ | ⟨hneg, _⟩
    · exact (hpos R₁ (mem_Ici.mpr le_rfl)).1.ne'
    · exact (hneg R₁ (mem_Ici.mpr le_rfl)).1.ne
  have hne_R1_F : f'F R₁ ≠ 0 := by
    rcases htail with ⟨hpos, _⟩ | ⟨hneg, _⟩
    · exact (hpos R₁ (mem_Ici.mpr le_rfl)).2.ne'
    · exact (hneg R₁ (mem_Ici.mpr le_rfl)).2.ne
  have hfin_G_zeros := hfin_zeros bG hGcv hne_R1_G
  have hfin_F_zeros := hfin_zeros bF hFcv hne_R1_F
  have hIoc_G := integral_ncard_finite_zeros _ hR₁_3.le
    ((hf_cont bG).mono fun _ h => mem_Ici.mpr (by linarith [h.1]))
    (fun r hr => hf_deriv bG r (mem_Ioi.mpr (by linarith [hr.1])))
    ((hf'_cont bG hGcv).mono fun _ h => mem_Ioi.mpr (by linarith [h.1]))
    hfin_G_zeros le_rfl
  have hIoc_F := integral_ncard_finite_zeros _ hR₁_3.le
    ((hf_cont bF).mono fun _ h => mem_Ici.mpr (by linarith [h.1]))
    (fun r hr => hf_deriv bF r (mem_Ioi.mpr (by linarith [hr.1])))
    ((hf'_cont bF hFcv).mono fun _ h => mem_Ioi.mpr (by linarith [h.1]))
    hfin_F_zeros le_rfl
  obtain ⟨Cd, _, hbd_der⟩ := branch_deriv_diff_bound hn hGm hGd hGc hGcv hFm hFd hFc hFcv bG bF j
  have hIoi_int : IntegrableOn (fun r : ℝ => |f'G r| - |f'F r|) (Ioi 3) := by
    obtain ⟨hrpow_int, _⟩ := integrableOn_Ioi_rpow_neg (by norm_num : (0 : ℝ) < 3)
      (lt_add_of_pos_right 1 (by positivity) : (1 : ℝ) < 1 + 1 / (n : ℝ))
    have hrpow_int' : IntegrableOn (fun r : ℝ => Cd * r ^ (-1 - 1 / (n : ℝ))) (Ioi 3) := by
      have heq : (fun r : ℝ => Cd * r ^ (-1 - 1 / (n : ℝ))) =
          fun r => Cd * r ^ (-(1 + 1 / (n : ℝ))) := by
        ext r; congr 2; ring
      rw [heq]; exact hrpow_int.const_mul Cd
    refine hrpow_int'.mono' ?_ ?_
    · have hcont_sub : ContinuousOn (fun r : ℝ => |f'G r| - |f'F r|) (Ioi 3) :=
        ((hf'_cont bG hGcv).mono (Ioi_subset_Ioi (by norm_num))).abs.sub
          ((hf'_cont bF hFcv).mono (Ioi_subset_Ioi (by norm_num))).abs
      exact hcont_sub.aestronglyMeasurable measurableSet_Ioi
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun r hr => ?_
      rw [Real.norm_eq_abs]
      have h1 : |(|f'G r| - |f'F r|)| ≤ |f'G r - f'F r| := abs_abs_sub_abs_le_abs_sub _ _
      have h2 : |f'G r - f'F r| ≤ ‖branchDeriv bG j r - branchDeriv bF j r‖ := by
        have him : f'G r - f'F r = ((branchDeriv bG j r - branchDeriv bF j r) *
            Complex.exp (-(θ : ℂ) * Complex.I)).im := by
          dsimp [f'G, f'F]; simp [sub_mul]
        rw [him]
        calc |((branchDeriv bG j r - branchDeriv bF j r) * Complex.exp (-(θ : ℂ) * Complex.I)).im|
            ≤ ‖(branchDeriv bG j r - branchDeriv bF j r) * Complex.exp (-(θ : ℂ) * Complex.I)‖ :=
              Complex.abs_im_le_norm _
          _ = ‖branchDeriv bG j r - branchDeriv bF j r‖ := by
              rw [norm_mul, show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact h1.trans (h2.trans (hbd_der r (mem_Ioi.mp hr).le))
  have hdiff_lim : Tendsto (fun r : ℝ => fG r - fF r) atTop (𝓝 0) := by
    have h1 := (branch_diff_tendsto_zero hn hGc hFc bG bF j).2.mul_const (Complex.exp (-(θ : ℂ) * Complex.I))
    have h2 := Complex.continuous_im.continuousAt.tendsto.comp h1
    simpa only [Function.comp_def, Complex.sub_im, sub_mul, zero_mul, Complex.zero_im] using h2
  have hpos_lemma : ∀ {gG gF g'G g'F : ℝ → ℝ},
      ContinuousOn gG (Ici R₁) → ContinuousOn gF (Ici R₁) →
      (∀ r ∈ Ici R₁, HasDerivAt gG (g'G r) r ∧ HasDerivAt gF (g'F r) r) →
      (∀ r ∈ Ici R₁, 0 < g'G r ∧ 0 < g'F r) →
      Tendsto gG atTop atTop → Tendsto gF atTop atTop →
      Tendsto (fun r => gG r - gF r) atTop (𝓝 0) →
      IntegrableOn (fun r => g'G r - g'F r) (Ioi R₁) →
      (∀ h : ℝ, {r ∈ Ioi R₁ | gG r = h}.Finite ∧ {r ∈ Ioi R₁ | gF r = h}.Finite) ∧
      Integrable (fun h : ℝ =>
        (({r ∈ Ioi R₁ | gG r = h}).ncard : ℝ) - (({r ∈ Ioi R₁ | gF r = h}).ncard : ℝ)) ∧
      ∫ h : ℝ, ((({r ∈ Ioi R₁ | gG r = h}).ncard : ℝ) -
        (({r ∈ Ioi R₁ | gF r = h}).ncard : ℝ)) =
        ∫ r in Ioi R₁, (g'G r - g'F r) := by
    intro gG gF g'G g'F hgGc hgFc hgd hgs hGt hFt hgdiff hgint
    have hmonoG : StrictMonoOn gG (Ici R₁) := strictMonoOn_of_deriv_pos (convex_Ici R₁) hgGc
      fun r hr => by
        rw [interior_Ici] at hr
        rw [(hgd r (mem_Ici.mpr (mem_Ioi.mp hr).le)).1.deriv]
        exact (hgs r (mem_Ici.mpr (mem_Ioi.mp hr).le)).1
    have hmonoF : StrictMonoOn gF (Ici R₁) := strictMonoOn_of_deriv_pos (convex_Ici R₁) hgFc
      fun r hr => by
        rw [interior_Ici] at hr
        rw [(hgd r (mem_Ici.mpr (mem_Ioi.mp hr).le)).2.deriv]
        exact (hgs r (mem_Ici.mpr (mem_Ioi.mp hr).le)).2
    have hfib : ∀ {g : ℝ → ℝ}, ContinuousOn g (Ici R₁) → StrictMonoOn g (Ici R₁) →
        Tendsto g atTop atTop →
        (∀ h : ℝ, {r ∈ Ioi R₁ | g r = h}.Finite) ∧
        (fun h : ℝ => (({r ∈ Ioi R₁ | g r = h}).ncard : ℝ)) =
          (Ioi (g R₁)).indicator (fun _ => (1 : ℝ)) := by
      intro g hgc hgm hgt
      refine ⟨fun h => Set.Subsingleton.finite fun r1 hr1 r2 hr2 =>
        hgm.injOn (mem_Ici.mpr (mem_Ioi.mp hr1.1).le) (mem_Ici.mpr (mem_Ioi.mp hr2.1).le) (hr1.2.trans hr2.2.symm), ?_⟩
      ext h
      by_cases hh : g R₁ < h
      · have hev : ∀ᶠ r in atTop, h ≤ g r := hgt (Ici_mem_atTop h)
        obtain ⟨b, hgb, hRb⟩ := (hev.and (eventually_ge_atTop (R₁ + 1))).exists
        have hR₁b : R₁ ≤ b := by linarith
        obtain ⟨r, hr_icc, rfl⟩ := intermediate_value_Icc hR₁b (hgc.mono fun _ hx => hx.1)
          ⟨hh.le, hgb⟩
        have hr_gt : R₁ < r := lt_of_le_of_ne hr_icc.1 fun heq => by rw [← heq] at hh; exact lt_irrefl _ hh
        have hsing : {x ∈ Ioi R₁ | g x = g r} = {r} := by
          ext x; simp only [mem_setOf_eq, mem_singleton_iff]
          constructor
          · intro ⟨hx, heq⟩; exact hgm.injOn (mem_Ici.mpr hx.le) hr_icc.1 heq
          · rintro rfl; exact ⟨hr_gt, rfl⟩
        rw [hsing, Set.ncard_singleton, Nat.cast_one, Set.indicator_of_mem (mem_Ioi.mpr hh)]
      · have hemp : {x ∈ Ioi R₁ | g x = h} = ∅ := by
          ext x; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
          intro hx heq
          have h1 : g R₁ < g x := hgm (mem_Ici.mpr le_rfl) (mem_Ici.mpr (mem_Ioi.mp hx).le) hx
          rw [heq] at h1
          exact hh h1
        rw [hemp, Set.ncard_empty, Nat.cast_zero, Set.indicator_of_notMem (mt mem_Ioi.mp hh)]
    obtain ⟨hfinG_t, hfibG⟩ := hfib hgGc hmonoG hGt
    obtain ⟨hfinF_t, hfibF⟩ := hfib hgFc hmonoF hFt
    have hsub_ind : ∃ I_int : Integrable (fun h : ℝ =>
        (Ioi (gG R₁)).indicator (fun _ => (1 : ℝ)) h - (Ioi (gF R₁)).indicator (fun _ => (1 : ℝ)) h),
        ∫ h : ℝ, ((Ioi (gG R₁)).indicator (fun _ => (1 : ℝ)) h -
          (Ioi (gF R₁)).indicator (fun _ => (1 : ℝ)) h) = gF R₁ - gG R₁ := by
      rcases le_or_gt (gG R₁) (gF R₁) with hle | hlt
      · have heq : (fun h : ℝ => (Ioi (gG R₁)).indicator (fun _ => (1 : ℝ)) h -
            (Ioi (gF R₁)).indicator (fun _ => (1 : ℝ)) h) =
            (Ioc (gG R₁) (gF R₁)).indicator (fun _ => (1 : ℝ)) := by
          ext h
          by_cases h1 : gG R₁ < h <;> by_cases h2 : gF R₁ < h
          · simp [h1, h2, not_le.mpr h2]
          · have h2le : h ≤ gF R₁ := not_lt.mp h2
            simp [h1, h2, h2le]
          · exact False.elim (h1 (lt_of_le_of_lt hle h2))
          · simp [h1, h2]
        have hint : Integrable ((Ioc (gG R₁) (gF R₁)).indicator (fun _ => (1 : ℝ))) :=
          (integrableOn_const (C := (1 : ℝ)) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
            measurableSet_Ioc
        refine ⟨by rwa [heq], ?_⟩
        rw [heq, integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
          Real.volume_real_Ioc_of_le hle]
      · have heq : (fun h : ℝ => (Ioi (gG R₁)).indicator (fun _ => (1 : ℝ)) h -
            (Ioi (gF R₁)).indicator (fun _ => (1 : ℝ)) h) =
            fun h => -((Ioc (gF R₁) (gG R₁)).indicator (fun _ => (1 : ℝ)) h) := by
          ext h
          by_cases h1 : gG R₁ < h <;> by_cases h2 : gF R₁ < h
          · simp [h1, h2, not_le.mpr h1]
          · exact False.elim (h2 (lt_trans hlt h1))
          · have h1le : h ≤ gG R₁ := not_lt.mp h1
            simp [h1, h2, h1le]
          · simp [h1, h2]
        have hint : Integrable (fun h => -((Ioc (gF R₁) (gG R₁)).indicator (fun _ => (1 : ℝ)) h)) :=
          ((integrableOn_const (C := (1 : ℝ)) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
            measurableSet_Ioc).neg
        refine ⟨by rwa [heq], ?_⟩
        rw [heq, integral_neg, integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul,
          mul_one, Real.volume_real_Ioc_of_le hlt.le]
        ring
    obtain ⟨hI_int, hI_eval⟩ := hsub_ind
    have heq_ncard : (fun h : ℝ => (({r ∈ Ioi R₁ | gG r = h}).ncard : ℝ) - (({r ∈ Ioi R₁ | gF r = h}).ncard : ℝ)) =
        fun h : ℝ => (Ioi (gG R₁)).indicator (fun _ => (1 : ℝ)) h -
          (Ioi (gF R₁)).indicator (fun _ => (1 : ℝ)) h := by
      ext h; rw [congr_fun hfibG h, congr_fun hfibF h]
    refine ⟨fun h => ⟨hfinG_t h, hfinF_t h⟩, ?_, ?_⟩
    · rw [heq_ncard]; exact hI_int
    · rw [heq_ncard, hI_eval]
      have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
        (fun r hr => (hgd r hr).1.sub (hgd r hr).2) hgint hgdiff
      rw [hftc, zero_sub]
      simp only [Pi.sub_apply]
      ring
  have htail_int : (∀ h : ℝ, {r ∈ Ioi R₁ | fG r = h}.Finite ∧ {r ∈ Ioi R₁ | fF r = h}.Finite) ∧
      Integrable (fun h : ℝ =>
        (({r ∈ Ioi R₁ | fG r = h}).ncard : ℝ) - (({r ∈ Ioi R₁ | fF r = h}).ncard : ℝ)) ∧
      ∫ h : ℝ, ((({r ∈ Ioi R₁ | fG r = h}).ncard : ℝ) -
        (({r ∈ Ioi R₁ | fF r = h}).ncard : ℝ)) =
        ∫ r in Ioi R₁, (|f'G r| - |f'F r|) := by
    rcases htail with ⟨hpos, hGt, hFt⟩ | ⟨hneg, hGt, hFt⟩
    · have hint_R₁ : IntegrableOn (fun r => f'G r - f'F r) (Ioi R₁) := by
        have heq : EqOn (fun r => f'G r - f'F r) (fun r => |f'G r| - |f'F r|) (Ioi R₁) := by
          intro r hr
          dsimp only
          rw [abs_of_pos (hpos r (mem_Ici.mpr (mem_Ioi.mp hr).le)).1, abs_of_pos (hpos r (mem_Ici.mpr (mem_Ioi.mp hr).le)).2]
        exact (hIoi_int.mono_set (Ioi_subset_Ioi hR₁_3.le)).congr_fun heq.symm measurableSet_Ioi
      obtain ⟨h1, h2, h3⟩ := hpos_lemma
        ((hf_cont bG).mono fun _ h => mem_Ici.mpr (by linarith [mem_Ici.mp h, hR₁_3]))
        ((hf_cont bF).mono fun _ h => mem_Ici.mpr (by linarith [mem_Ici.mp h, hR₁_3]))
        (fun r hr => ⟨hf_deriv bG r (mem_Ioi.mpr (by linarith [mem_Ici.mp hr, hR₁_3])),
          hf_deriv bF r (mem_Ioi.mpr (by linarith [mem_Ici.mp hr, hR₁_3]))⟩)
        hpos hGt hFt hdiff_lim hint_R₁
      refine ⟨h1, h2, h3.trans ?_⟩
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      rw [abs_of_pos (hpos r (mem_Ici.mpr (mem_Ioi.mp hr).le)).1, abs_of_pos (hpos r (mem_Ici.mpr (mem_Ioi.mp hr).le)).2]
    · have hint_R₁ : IntegrableOn (fun r => (-f'G r) - (-f'F r)) (Ioi R₁) := by
        have heq : EqOn (fun r => (-f'G r) - (-f'F r)) (fun r => |f'G r| - |f'F r|) (Ioi R₁) := by
          intro r hr
          dsimp only
          rw [abs_of_neg (hneg r (mem_Ici.mpr (mem_Ioi.mp hr).le)).1, abs_of_neg (hneg r (mem_Ici.mpr (mem_Ioi.mp hr).le)).2]
        exact (hIoi_int.mono_set (Ioi_subset_Ioi hR₁_3.le)).congr_fun heq.symm measurableSet_Ioi
      have hGt' : Tendsto (-fG) atTop atTop := tendsto_neg_atBot_atTop.comp hGt
      have hFt' : Tendsto (-fF) atTop atTop := tendsto_neg_atBot_atTop.comp hFt
      have hdiff' : Tendsto (fun r => (-fG) r - (-fF) r) atTop (𝓝 0) := by
        have heq : (fun r => (-fG) r - (-fF) r) = fun r => -(fG r - fF r) := by ext r; simp; ring
        rw [heq]; simpa using hdiff_lim.neg
      obtain ⟨h1, h2, h3⟩ := hpos_lemma
        ((hf_cont bG).neg.mono fun _ h => mem_Ici.mpr (by linarith [mem_Ici.mp h, hR₁_3]))
        ((hf_cont bF).neg.mono fun _ h => mem_Ici.mpr (by linarith [mem_Ici.mp h, hR₁_3]))
        (fun r hr => ⟨(hf_deriv bG r (mem_Ioi.mpr (by linarith [mem_Ici.mp hr, hR₁_3]))).neg,
          (hf_deriv bF r (mem_Ioi.mpr (by linarith [mem_Ici.mp hr, hR₁_3]))).neg⟩)
        (fun r hr => ⟨neg_pos.mpr (hneg r hr).1, neg_pos.mpr (hneg r hr).2⟩)
        hGt' hFt' hdiff' hint_R₁
      have hfin_orig : ∀ h : ℝ, {r ∈ Ioi R₁ | fG r = h}.Finite ∧ {r ∈ Ioi R₁ | fF r = h}.Finite := by
        intro h
        have hG_eq : {r ∈ Ioi R₁ | fG r = h} = {r ∈ Ioi R₁ | (-fG) r = -h} := by ext r; simp [neg_inj]
        have hF_eq : {r ∈ Ioi R₁ | fF r = h} = {r ∈ Ioi R₁ | (-fF) r = -h} := by ext r; simp [neg_inj]
        rw [hG_eq, hF_eq]; exact h1 (-h)
      have hncard_comp : (fun h : ℝ =>
          (({r ∈ Ioi R₁ | fG r = h}).ncard : ℝ) - (({r ∈ Ioi R₁ | fF r = h}).ncard : ℝ)) =
          fun h : ℝ => (({r ∈ Ioi R₁ | (-fG) r = -h}).ncard : ℝ) -
            (({r ∈ Ioi R₁ | (-fF) r = -h}).ncard : ℝ) := by
        ext h; congr 2 <;> [congr 1; congr 1] <;> ext r <;> simp [neg_inj]
      refine ⟨hfin_orig, ?_, ?_⟩
      · rw [hncard_comp]; exact h2.comp_neg
      · rw [hncard_comp, integral_neg_eq_self (fun h : ℝ =>
          (({r ∈ Ioi R₁ | (-fG) r = h}).ncard : ℝ) - (({r ∈ Ioi R₁ | (-fF) r = h}).ncard : ℝ)), h3]
        refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        rw [abs_of_neg (hneg r (mem_Ici.mpr (mem_Ioi.mp hr).le)).1, abs_of_neg (hneg r (mem_Ici.mpr (mem_Ioi.mp hr).le)).2]
  have hfin_all : ∀ h : ℝ, {r ∈ Ioi (3 : ℝ) | fG r = h}.Finite ∧ {r ∈ Ioi (3 : ℝ) | fF r = h}.Finite := by
    intro h
    have hunionG : {r ∈ Ioi (3 : ℝ) | fG r = h} =
        {r ∈ Ioc 3 R₁ | fG r = h} ∪ {r ∈ Ioi R₁ | fG r = h} := by
      ext r; simp only [mem_setOf_eq, mem_union, mem_Ioi, mem_Ioc]
      constructor
      · rintro ⟨hr, hfr⟩
        rcases le_or_gt r R₁ with hle | hlt
        · exact Or.inl ⟨⟨hr, hle⟩, hfr⟩
        · exact Or.inr ⟨hlt, hfr⟩
      · rintro (⟨⟨hr, _⟩, hfr⟩ | ⟨hr, hfr⟩)
        · exact ⟨hr, hfr⟩
        · exact ⟨lt_trans hR₁_3 hr, hfr⟩
    have hunionF : {r ∈ Ioi (3 : ℝ) | fF r = h} =
        {r ∈ Ioc 3 R₁ | fF r = h} ∪ {r ∈ Ioi R₁ | fF r = h} := by
      ext r; simp only [mem_setOf_eq, mem_union, mem_Ioi, mem_Ioc]
      constructor
      · rintro ⟨hr, hfr⟩
        rcases le_or_gt r R₁ with hle | hlt
        · exact Or.inl ⟨⟨hr, hle⟩, hfr⟩
        · exact Or.inr ⟨hlt, hfr⟩
      · rintro (⟨⟨hr, _⟩, hfr⟩ | ⟨hr, hfr⟩)
        · exact ⟨hr, hfr⟩
        · exact ⟨lt_trans hR₁_3 hr, hfr⟩
    rw [hunionG, hunionF]
    exact ⟨(hIoc_G.2.2 h).union (htail_int.1 h).1, (hIoc_F.2.2 h).union (htail_int.1 h).2⟩
  have hsplit_ncard : ∀ h : ℝ,
      ((({r ∈ Ioi (3 : ℝ) | fG r = h}).ncard : ℝ) - (({r ∈ Ioi (3 : ℝ) | fF r = h}).ncard : ℝ)) =
        ((({r ∈ Ioc 3 R₁ | fG r = h}).ncard : ℝ) - (({r ∈ Ioc 3 R₁ | fF r = h}).ncard : ℝ)) +
        ((({r ∈ Ioi R₁ | fG r = h}).ncard : ℝ) - (({r ∈ Ioi R₁ | fF r = h}).ncard : ℝ)) := by
    intro h
    have hspQ : ∀ {g : ℝ → ℝ}, {r ∈ Ioc 3 R₁ | g r = h}.Finite → {r ∈ Ioi R₁ | g r = h}.Finite →
        ({r ∈ Ioi (3 : ℝ) | g r = h}).ncard =
          ({r ∈ Ioc 3 R₁ | g r = h}).ncard + ({r ∈ Ioi R₁ | g r = h}).ncard := by
      intro g hf1 hf2
      have hunion : {r ∈ Ioi (3 : ℝ) | g r = h} =
          {r ∈ Ioc 3 R₁ | g r = h} ∪ {r ∈ Ioi R₁ | g r = h} := by
        ext r; simp only [mem_setOf_eq, mem_union, mem_Ioi, mem_Ioc]
        constructor
        · rintro ⟨hr, hfr⟩
          rcases le_or_gt r R₁ with hle | hlt
          · exact Or.inl ⟨⟨hr, hle⟩, hfr⟩
          · exact Or.inr ⟨hlt, hfr⟩
        · rintro (⟨⟨hr, _⟩, hfr⟩ | ⟨hr, hfr⟩)
          · exact ⟨hr, hfr⟩
          · exact ⟨lt_trans hR₁_3 hr, hfr⟩
      have hdisj : Disjoint {r ∈ Ioc 3 R₁ | g r = h} {r ∈ Ioi R₁ | g r = h} :=
        Set.disjoint_left.mpr fun r h1 h2 => not_lt_of_ge h1.1.2 h2.1
      rw [hunion, Set.ncard_union_eq hdisj hf1 hf2]
    have hG := hspQ (hIoc_G.2.2 h) (htail_int.1 h).1
    have hF := hspQ (hIoc_F.2.2 h) (htail_int.1 h).2
    have hG' : (({r ∈ Ioi (3 : ℝ) | fG r = h}).ncard : ℝ) =
        (({r ∈ Ioc 3 R₁ | fG r = h}).ncard : ℝ) + (({r ∈ Ioi R₁ | fG r = h}).ncard : ℝ) := by
      rw [← Nat.cast_add]; exact congr_arg (Nat.cast : ℕ → ℝ) hG
    have hF' : (({r ∈ Ioi (3 : ℝ) | fF r = h}).ncard : ℝ) =
        (({r ∈ Ioc 3 R₁ | fF r = h}).ncard : ℝ) + (({r ∈ Ioi R₁ | fF r = h}).ncard : ℝ) := by
      rw [← Nat.cast_add]; exact congr_arg (Nat.cast : ℕ → ℝ) hF
    linarith
  have hfun_eq : (fun h : ℝ =>
      (({r ∈ Ioi (3 : ℝ) | fG r = h}).ncard : ℝ) - (({r ∈ Ioi (3 : ℝ) | fF r = h}).ncard : ℝ)) =
      fun h : ℝ => ((({r ∈ Ioc 3 R₁ | fG r = h}).ncard : ℝ) - (({r ∈ Ioc 3 R₁ | fF r = h}).ncard : ℝ)) +
        ((({r ∈ Ioi R₁ | fG r = h}).ncard : ℝ) - (({r ∈ Ioi R₁ | fF r = h}).ncard : ℝ)) :=
    funext hsplit_ncard
  have hIoc_G1 : Integrable (fun h : ℝ => (({r ∈ Ioc 3 R₁ | fG r = h}).ncard : ℝ)) := hIoc_G.1
  have hIoc_F1 : Integrable (fun h : ℝ => (({r ∈ Ioc 3 R₁ | fF r = h}).ncard : ℝ)) := hIoc_F.1
  have hIoc_sub : Integrable (fun h : ℝ =>
      (({r ∈ Ioc 3 R₁ | fG r = h}).ncard : ℝ) - (({r ∈ Ioc 3 R₁ | fF r = h}).ncard : ℝ)) :=
    hIoc_G1.sub hIoc_F1
  refine ⟨hfin_all, ?_, hIoi_int, ?_⟩
  · rw [hfun_eq]
    exact hIoc_sub.add htail_int.2.1
  · rw [hfun_eq, integral_add hIoc_sub htail_int.2.1, integral_sub hIoc_G1 hIoc_F1]
    dsimp only [fG, fF]
    rw [hIoc_G.2.1, hIoc_F.2.1, htail_int.2.2]
    have hIoo_G : IntegrableOn (fun r => |f'G r|) (Ioo 3 R₁) :=
      ((hf'_cont bG hGcv).mono (fun _ h => mem_Ioi.mpr (by linarith [h.1]))).abs.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hIoo_F : IntegrableOn (fun r => |f'F r|) (Ioo 3 R₁) :=
      ((hf'_cont bF hFcv).mono (fun _ h => mem_Ioi.mpr (by linarith [h.1]))).abs.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    rw [← integral_sub hIoo_G hIoo_F, ← setIntegral_Ioi_split hR₁_3.le hIoi_int]

private lemma N_Jr_eq_sum_branches {n : ℕ} {Q : ℂ[X]} (bQ : BranchData n Q)
    (θ h : ℝ)
    (hfin : ∀ j : Bool × Fin n,
      {r ∈ Ioi (3 : ℝ) | (bQ.z j r * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}.Finite) :
    let Jr : Set ℂ := {w | w.im = 0 ∧ 3 < |w.re|}
    let N : ℂ[X] → Set ℂ → ℝ → ℝ → ℝ := fun P S θ h => (({x : ℝ | P.eval
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ S}).ncard : ℝ)
    N Q Jr θ h = ∑ j : Bool × Fin n, (({r ∈ Ioi (3 : ℝ) |
      (bQ.z j r * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard : ℝ) := by
  intro Jr N
  let arm_x : (Bool × Fin n) → Set ℝ := fun j =>
    (fun r => (bQ.z j r * Complex.exp (-(θ : ℂ) * Complex.I)).re) ''
      {r ∈ Ioi (3 : ℝ) | (bQ.z j r * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}
  have hset_eq : {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Jr} =
      ⋃ j ∈ (Finset.univ : Finset (Bool × Fin n)), arm_x j := by
    ext x
    simp only [mem_setOf_eq, Finset.mem_univ, Set.mem_iUnion, exists_prop, true_and, arm_x, mem_image]
    constructor
    · intro hx
      have him : (Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0 :=
        hx.1
      have hre : 3 < |(Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).re| :=
        hx.2
      let w := Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))
      have hw_form : ∃ (b : Bool) (r : ℝ), r ∈ Ioi (3 : ℝ) ∧ w = (arm_σ b : ℂ) * (r : ℂ) := by
        rcases le_or_gt 0 w.re with h0 | h0
        · refine ⟨false, w.re, ?_, ?_⟩
          · dsimp [w] at h0 hre ⊢; rwa [abs_of_nonneg h0] at hre
          · exact Complex.ext (by simp [arm_σ]) (by simpa [arm_σ] using him)
        · refine ⟨true, -w.re, ?_, ?_⟩
          · dsimp [w] at h0 hre ⊢; rwa [abs_of_neg h0] at hre
          · exact Complex.ext (by simp [arm_σ]) (by simpa [arm_σ] using him)
      obtain ⟨b, r, hr, hw_eq⟩ := hw_form
      obtain ⟨k, hk⟩ := (bQ.preimage_iff b r (mem_Ioi.mpr (by linarith [mem_Ioi.mp hr])) _).mp hw_eq
      refine ⟨(b, k), r, ⟨hr, ?_⟩, ?_⟩
      · have hmul : bQ.z (b, k) r * Complex.exp (-(θ : ℂ) * Complex.I) = (x : ℂ) + (h : ℂ) * Complex.I := by
          rw [← hk, mul_comm (Complex.exp ((θ : ℂ) * Complex.I)), mul_assoc, ← Complex.exp_add]
          simp [add_comm]
        rw [hmul]; simp
      · have hmul : bQ.z (b, k) r * Complex.exp (-(θ : ℂ) * Complex.I) = (x : ℂ) + (h : ℂ) * Complex.I := by
          rw [← hk, mul_comm (Complex.exp ((θ : ℂ) * Complex.I)), mul_assoc, ← Complex.exp_add]
          simp [add_comm]
        rw [hmul]; simp
    · rintro ⟨j, r, ⟨hr, him⟩, hre⟩
      have hrot : bQ.z j r * Complex.exp (-(θ : ℂ) * Complex.I) = (x : ℂ) + (h : ℂ) * Complex.I :=
        Complex.ext (by rw [hre]; simp) (by rw [him]; simp)
      have hz_eq : Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) = bQ.z j r := by
        rw [← hrot, mul_left_comm, ← Complex.exp_add]
        simp
      rw [hz_eq, bQ.eval_eq j r (mem_Ici.mpr (by linarith [mem_Ioi.mp hr]))]
      refine ⟨by simp, ?_⟩
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      rw [abs_mul, arm_σ_abs, one_mul, abs_of_pos (by linarith [mem_Ioi.mp hr])]
      exact hr
  have hdisj : Pairwise fun j₁ j₂ => Disjoint (arm_x j₁) (arm_x j₂) := by
    intro j₁ j₂ hj
    rw [Set.disjoint_left]
    rintro x ⟨r₁, ⟨hr₁, him₁⟩, hre₁⟩ ⟨r₂, ⟨hr₂, him₂⟩, hre₂⟩
    have hrot1 : bQ.z j₁ r₁ * Complex.exp (-(θ : ℂ) * Complex.I) = (x : ℂ) + (h : ℂ) * Complex.I :=
      Complex.ext (by dsimp only at hre₁; rw [hre₁]; simp) (by rw [him₁]; simp)
    have hrot2 : bQ.z j₂ r₂ * Complex.exp (-(θ : ℂ) * Complex.I) = (x : ℂ) + (h : ℂ) * Complex.I :=
      Complex.ext (by dsimp only at hre₂; rw [hre₂]; simp) (by rw [him₂]; simp)
    have hz_eq : bQ.z j₁ r₁ = bQ.z j₂ r₂ := by
      have h0 : bQ.z j₁ r₁ * Complex.exp (-(θ : ℂ) * Complex.I) =
          bQ.z j₂ r₂ * Complex.exp (-(θ : ℂ) * Complex.I) := hrot1.trans hrot2.symm
      exact mul_right_cancel₀ (Complex.exp_ne_zero _) h0
    exact hj (bQ.disjoint j₁ j₂ r₁ (mem_Ici.mpr (by linarith [mem_Ioi.mp hr₁])) r₂ (mem_Ici.mpr (by linarith [mem_Ioi.mp hr₂])) hz_eq).1
  have hcard_arm : ∀ j : Bool × Fin n,
      (arm_x j).ncard = ({r ∈ Ioi (3 : ℝ) | (bQ.z j r * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard := by
    intro j
    refine Set.ncard_image_of_injOn ?_
    rintro r₁ ⟨hr₁, him₁⟩ r₂ ⟨hr₂, him₂⟩ hre
    have hrot : bQ.z j r₁ * Complex.exp (-(θ : ℂ) * Complex.I) =
        bQ.z j r₂ * Complex.exp (-(θ : ℂ) * Complex.I) :=
      Complex.ext (by dsimp only at hre; rw [hre]) (by rw [him₁, him₂])
    have hz_eq := mul_right_cancel₀ (Complex.exp_ne_zero _) hrot
    exact (bQ.disjoint j j r₁ (mem_Ici.mpr (by linarith [mem_Ioi.mp hr₁])) r₂ (mem_Ici.mpr (by linarith [mem_Ioi.mp hr₂])) hz_eq).2
  have hfin_arm : ∀ j ∈ (Finset.univ : Finset (Bool × Fin n)), (arm_x j).Finite :=
    fun j _ => (hfin j).image _
  dsimp [N]
  rw [hset_eq, ncard_iUnion_finset _ arm_x hdisj hfin_arm]
  push_cast
  exact Finset.sum_congr rfl fun j _ => by rw [hcard_arm j]

private lemma integral_abs_rot_im_Ioo (z : ℂ) :
    ∫ θ in Ioo (0 : ℝ) Real.pi, |(z * Complex.exp (-(θ : ℂ) * Complex.I)).im| = 2 * ‖z‖ := by
  have him : ∀ θ : ℝ, (z * Complex.exp (-(θ : ℂ) * Complex.I)).im =
      ‖z‖ * Real.sin (Complex.arg z - θ) := by
    intro θ
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [mul_assoc, ← Complex.exp_add, show (Complex.arg z : ℂ) * Complex.I + -(θ : ℂ) * Complex.I =
      ((Complex.arg z - θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
  have habs : ∀ θ : ℝ, |(z * Complex.exp (-(θ : ℂ) * Complex.I)).im| =
      ‖z‖ * |Real.sin (Complex.arg z - θ)| := by
    intro θ; rw [him θ, abs_mul, abs_of_nonneg (norm_nonneg z)]
  simp_rw [habs]
  rw [integral_const_mul, integral_abs_sin_sub_Ioo, mul_comm]


lemma straight_ray_crofton {n : ℕ} (hn : 6 ≤ n) {G F : ℂ[X]}
    (hGm : G.Monic) (hGd : G.natDegree = n) (hGc : G.coeff (n - 1) = 0)
    (hGcv : ∀ x : ℂ, G.derivative.IsRoot x → ‖G.eval x‖ ≤ 1)
    (hFm : F.Monic) (hFd : F.natDegree = n) (hFc : F.coeff (n - 1) = 0)
    (hFcv : ∀ x : ℂ, F.derivative.IsRoot x → ‖F.eval x‖ ≤ 1) :
    let N : ℂ[X] → Set ℂ → ℝ → ℝ → ℝ := fun P S θ h => (({x : ℝ | P.eval
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ S}).ncard : ℝ)
    let Jr : Set ℂ := {w | w.im = 0 ∧ 3 < |w.re|}
    let S : ℂ[X] → ℂ → ℝ := fun P w =>
      ((P - C w).roots.map (fun z => (‖P.derivative.eval z‖)⁻¹)).sum
    (∀ᵐ θ ∂(volume.restrict (Ioo (0 : ℝ) Real.pi)),
        Integrable (fun h : ℝ => N G Jr θ h - N F Jr θ h)) ∧
      IntegrableOn (fun θ : ℝ => ∫ h : ℝ, (N G Jr θ h - N F Jr θ h)) (Ioo (0 : ℝ) Real.pi) ∧
      (1 / 2 : ℝ) * ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, (N G Jr θ h - N F Jr θ h) =
        ∫ r in Ioi (3 : ℝ), ((S G (r : ℂ) - S F (r : ℂ)) +
          (S G ((-r : ℝ) : ℂ) - S F ((-r : ℝ) : ℂ))) := by
  intro N Jr S
  let bG := mkBranchData hn hGm hGd hGcv
  let bF := mkBranchData hn hFm hFd hFcv
  let f'G : (Bool × Fin n) → ℝ → ℝ → ℝ := fun j θ r =>
    (branchDeriv bG j r * Complex.exp (-(θ : ℂ) * Complex.I)).im
  let f'F : (Bool × Fin n) → ℝ → ℝ → ℝ := fun j θ r =>
    (branchDeriv bF j r * Complex.exp (-(θ : ℂ) * Complex.I)).im
  have hprod_int : ∀ j : Bool × Fin n,
      Integrable (fun p : ℝ × ℝ => |f'G j p.1 p.2| - |f'F j p.1 p.2|)
        ((volume.restrict (Ioo (0 : ℝ) Real.pi)).prod (volume.restrict (Ioi (3 : ℝ)))) := by
    intro j
    obtain ⟨Cd, hCd, hbd⟩ := branch_deriv_diff_bound hn hGm hGd hGc hGcv hFm hFd hFc hFcv bG bF j
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => |f'G j p.1 p.2| - |f'F j p.1 p.2|)
        ((volume.restrict (Ioo (0 : ℝ) Real.pi)).prod (volume.restrict (Ioi (3 : ℝ)))) := by
      rw [Measure.prod_restrict]
      have hdG_c : ContinuousOn (branchDeriv bG j) (Ioi 3) :=
        continuousOn_const.div (G.derivative.continuous.continuousOn.comp
          ((bG.cont j).mono (Ioi_subset_Ici (by norm_num : (2 : ℝ) ≤ 3))) (mapsTo_univ _ _))
          fun r hr => branch_deriv_ne_zero bG hGcv j (mem_Ioi.mpr (by linarith [mem_Ioi.mp hr]))
      have hdF_c : ContinuousOn (branchDeriv bF j) (Ioi 3) :=
        continuousOn_const.div (F.derivative.continuous.continuousOn.comp
          ((bF.cont j).mono (Ioi_subset_Ici (by norm_num : (2 : ℝ) ≤ 3))) (mapsTo_univ _ _))
          fun r hr => branch_deriv_ne_zero bF hFcv j (mem_Ioi.mpr (by linarith [mem_Ioi.mp hr]))
      have hcont_p : ContinuousOn (fun p : ℝ × ℝ => |f'G j p.1 p.2| - |f'F j p.1 p.2|)
          (Ioo (0 : ℝ) Real.pi ×ˢ Ioi (3 : ℝ)) := by
        have hcexp : Continuous (fun θ : ℝ => Complex.exp (-(θ : ℂ) * Complex.I)) :=
          Complex.continuous_exp.comp (Complex.continuous_ofReal.neg.mul continuous_const)
        have h1 : ContinuousOn (fun p : ℝ × ℝ => f'G j p.1 p.2) (Ioo (0 : ℝ) Real.pi ×ˢ Ioi (3 : ℝ)) :=
          Complex.continuous_im.continuousOn.comp
            ((hdG_c.comp continuous_snd.continuousOn fun p hp => hp.2).mul
              (hcexp.comp continuous_fst).continuousOn) (mapsTo_univ _ _)
        have h2 : ContinuousOn (fun p : ℝ × ℝ => f'F j p.1 p.2) (Ioo (0 : ℝ) Real.pi ×ˢ Ioi (3 : ℝ)) :=
          Complex.continuous_im.continuousOn.comp
            ((hdF_c.comp continuous_snd.continuousOn fun p hp => hp.2).mul
              (hcexp.comp continuous_fst).continuousOn) (mapsTo_univ _ _)
        exact h1.abs.sub h2.abs
      exact hcont_p.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioi)
    rw [MeasureTheory.integrable_prod_iff' hm]
    refine ⟨(ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr => ?_), ?_⟩
    · have hcont_θ : Continuous (fun θ : ℝ => |f'G j θ r| - |f'F j θ r|) := by
        have hcexp : Continuous (fun θ : ℝ => Complex.exp (-(θ : ℂ) * Complex.I)) :=
          Complex.continuous_exp.comp (Complex.continuous_ofReal.neg.mul continuous_const)
        exact (Complex.continuous_im.comp (continuous_const.mul hcexp)).abs.sub
          (Complex.continuous_im.comp (continuous_const.mul hcexp)).abs
      exact hcont_θ.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    · obtain ⟨hrpow_int, _⟩ := integrableOn_Ioi_rpow_neg (by norm_num : (0 : ℝ) < 3)
        (lt_add_of_pos_right 1 (by positivity) : (1 : ℝ) < 1 + 1 / (n : ℝ))
      have hdom : IntegrableOn (fun r : ℝ => Real.pi * Cd * r ^ (-1 - 1 / (n : ℝ))) (Ioi 3) := by
        have heq : (fun r : ℝ => Real.pi * Cd * r ^ (-1 - 1 / (n : ℝ))) =
            fun r => (Real.pi * Cd) * r ^ (-(1 + 1 / (n : ℝ))) := by
          ext r; congr 2; ring
        rw [heq]; exact hrpow_int.const_mul (Real.pi * Cd)
      refine hdom.mono' (hm.norm.comp_quasiMeasurePreserving
        MeasureTheory.Measure.measurePreserving_swap.quasiMeasurePreserving).integral_prod_right' ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun r hr => ?_
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hle_pt : ∀ θ : ℝ, ‖|f'G j θ r| - |f'F j θ r|‖ ≤ Cd * r ^ (-1 - 1 / (n : ℝ)) := by
        intro θ
        rw [Real.norm_eq_abs]
        have h1 : |(|f'G j θ r| - |f'F j θ r|)| ≤ |f'G j θ r - f'F j θ r| := abs_abs_sub_abs_le_abs_sub _ _
        have h2 : |f'G j θ r - f'F j θ r| ≤ ‖branchDeriv bG j r - branchDeriv bF j r‖ := by
          have him : f'G j θ r - f'F j θ r = ((branchDeriv bG j r - branchDeriv bF j r) *
              Complex.exp (-(θ : ℂ) * Complex.I)).im := by
            dsimp [f'G, f'F]; simp [sub_mul]
          rw [him]
          calc |((branchDeriv bG j r - branchDeriv bF j r) * Complex.exp (-(θ : ℂ) * Complex.I)).im|
              ≤ ‖(branchDeriv bG j r - branchDeriv bF j r) * Complex.exp (-(θ : ℂ) * Complex.I)‖ :=
                Complex.abs_im_le_norm _
            _ = ‖branchDeriv bG j r - branchDeriv bF j r‖ := by
                rw [norm_mul, show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact h1.trans (h2.trans (hbd r (mem_Ici.mpr (mem_Ioi.mp hr).le)))
      calc ∫ θ in Ioo (0 : ℝ) Real.pi, ‖|f'G j θ r| - |f'F j θ r|‖
          ≤ ∫ _ in Ioo (0 : ℝ) Real.pi, (Cd * r ^ (-1 - 1 / (n : ℝ))) := by
            refine setIntegral_mono_on ?_ (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)) measurableSet_Ioo fun θ _ => hle_pt θ
            have hcont_θ : Continuous (fun θ : ℝ => ‖|f'G j θ r| - |f'F j θ r|‖) := by
              have hcexp : Continuous (fun θ : ℝ => Complex.exp (-(θ : ℂ) * Complex.I)) :=
                Complex.continuous_exp.comp (Complex.continuous_ofReal.neg.mul continuous_const)
              exact ((Complex.continuous_im.comp (continuous_const.mul hcexp)).abs.sub
                (Complex.continuous_im.comp (continuous_const.mul hcexp)).abs).norm
            exact hcont_θ.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
        _ = Real.pi * Cd * r ^ (-1 - 1 / (n : ℝ)) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le Real.pi_pos.le, sub_zero]
            ring
  have hθ_ae : ∀ᵐ θ ∂(volume.restrict (Ioo (0 : ℝ) Real.pi)), θ ∈ Ioo (0 : ℝ) Real.pi \ badTheta n := by
    have hmem : ∀ᵐ θ ∂(volume.restrict (Ioo (0 : ℝ) Real.pi)), θ ∈ Ioo (0 : ℝ) Real.pi :=
      ae_restrict_mem measurableSet_Ioo
    have hnbad : ∀ᵐ θ ∂(volume.restrict (Ioo (0 : ℝ) Real.pi)), θ ∉ badTheta n := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine eventually_iff_exists_mem.mpr ⟨(badTheta n)ᶜ, mem_ae_iff.mpr ?_, fun _ h _ => h⟩
      simpa using (badTheta_finite n).measure_zero volume
    exact hmem.and hnbad
  have hae_int_h : ∀ᵐ θ ∂(volume.restrict (Ioo (0 : ℝ) Real.pi)),
      Integrable (fun h : ℝ => N G Jr θ h - N F Jr θ h) := by
    filter_upwards [hθ_ae] with θ hθ_diff
    have hray := fun j : Bool × Fin n =>
      one_ray_crofton_eval hn hGm hGd hGc hGcv hFm hFd hFc hFcv bG bF hθ_diff j
    have hNG := fun h : ℝ => N_Jr_eq_sum_branches bG θ h (fun j => ((hray j).1 h).1)
    have hNF := fun h : ℝ => N_Jr_eq_sum_branches bF θ h (fun j => ((hray j).1 h).2)
    have hdiff_eq : (fun h : ℝ => N G Jr θ h - N F Jr θ h) =
        fun h : ℝ => ∑ j : Bool × Fin n,
          ((({r ∈ Ioi (3 : ℝ) | (bG.z j r * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard : ℝ) -
           (({r ∈ Ioi (3 : ℝ) | (bF.z j r * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard : ℝ)) := by
      ext h
      have h1 : N G Jr θ h = ∑ j : Bool × Fin n, (({r ∈ Ioi (3 : ℝ) |
          (bG.z j r * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard : ℝ) := hNG h
      have h2 : N F Jr θ h = ∑ j : Bool × Fin n, (({r ∈ Ioi (3 : ℝ) |
          (bF.z j r * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard : ℝ) := hNF h
      rw [h1, h2, ← Finset.sum_sub_distrib]
    rw [hdiff_eq]
    exact MeasureTheory.integrable_finsetSum _ fun j _ => (hray j).2.1
  have hθ_int_eq : (fun θ : ℝ => ∫ h : ℝ, (N G Jr θ h - N F Jr θ h))
      =ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)]
      fun θ => ∑ j : Bool × Fin n, ∫ r in Ioi (3 : ℝ), (|f'G j θ r| - |f'F j θ r|) := by
    filter_upwards [hθ_ae] with θ hθ_diff
    have hray := fun j : Bool × Fin n =>
      one_ray_crofton_eval hn hGm hGd hGc hGcv hFm hFd hFc hFcv bG bF hθ_diff j
    have hNG := fun h : ℝ => N_Jr_eq_sum_branches bG θ h (fun j => ((hray j).1 h).1)
    have hNF := fun h : ℝ => N_Jr_eq_sum_branches bF θ h (fun j => ((hray j).1 h).2)
    have hdiff_eq : (fun h : ℝ => N G Jr θ h - N F Jr θ h) =
        fun h : ℝ => ∑ j : Bool × Fin n,
          ((({r ∈ Ioi (3 : ℝ) | (bG.z j r * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard : ℝ) -
           (({r ∈ Ioi (3 : ℝ) | (bF.z j r * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard : ℝ)) := by
      ext h
      have h1 : N G Jr θ h = ∑ j : Bool × Fin n, (({r ∈ Ioi (3 : ℝ) |
          (bG.z j r * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard : ℝ) := hNG h
      have h2 : N F Jr θ h = ∑ j : Bool × Fin n, (({r ∈ Ioi (3 : ℝ) |
          (bF.z j r * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard : ℝ) := hNF h
      rw [h1, h2, ← Finset.sum_sub_distrib]
    rw [hdiff_eq, integral_finset_sum _ fun j _ => (hray j).2.1]
    exact Finset.sum_congr rfl fun j _ => (hray j).2.2.2
  have houter_congr : ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, (N G Jr θ h - N F Jr θ h) =
      ∫ θ in Ioo (0 : ℝ) Real.pi, ∑ j : Bool × Fin n,
        ∫ r in Ioi (3 : ℝ), (|f'G j θ r| - |f'F j θ r|) :=
    integral_congr_ae hθ_int_eq
  have hsum_int : ∀ j : Bool × Fin n,
      IntegrableOn (fun θ : ℝ => ∫ r in Ioi (3 : ℝ), (|f'G j θ r| - |f'F j θ r|))
        (Ioo (0 : ℝ) Real.pi) :=
    fun j => (hprod_int j).integral_prod_left
  have hint_θ : IntegrableOn (fun θ : ℝ => ∫ h : ℝ, (N G Jr θ h - N F Jr θ h)) (Ioo (0 : ℝ) Real.pi) :=
    (MeasureTheory.integrable_finsetSum _ fun j _ => hsum_int j).congr hθ_int_eq.symm
  have hswap_j : ∀ j : Bool × Fin n,
      (∫ θ in Ioo (0 : ℝ) Real.pi, ∫ r in Ioi (3 : ℝ), (|f'G j θ r| - |f'F j θ r|)) =
        2 * ∫ r in Ioi (3 : ℝ), (‖branchDeriv bG j r‖ - ‖branchDeriv bF j r‖) := by
    intro j
    rw [MeasureTheory.integral_integral_swap (hprod_int j)]
    have hinner : ∀ r ∈ Ioi (3 : ℝ),
        (∫ θ in Ioo (0 : ℝ) Real.pi, (|f'G j θ r| - |f'F j θ r|)) =
          2 * (‖branchDeriv bG j r‖ - ‖branchDeriv bF j r‖) := by
      intro r _
      have hcexp : Continuous (fun θ : ℝ => Complex.exp (-(θ : ℂ) * Complex.I)) :=
        Complex.continuous_exp.comp (Complex.continuous_ofReal.neg.mul continuous_const)
      have hiG : IntegrableOn (fun θ : ℝ => |f'G j θ r|) (Ioo (0 : ℝ) Real.pi) :=
        (Complex.continuous_im.comp (continuous_const.mul hcexp)).abs.continuousOn.integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      have hiF : IntegrableOn (fun θ : ℝ => |f'F j θ r|) (Ioo (0 : ℝ) Real.pi) :=
        (Complex.continuous_im.comp (continuous_const.mul hcexp)).abs.continuousOn.integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      rw [integral_sub hiG hiF, integral_abs_rot_im_Ioo (branchDeriv bG j r),
        integral_abs_rot_im_Ioo (branchDeriv bF j r)]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul]
  have hnorm_int : ∀ j : Bool × Fin n,
      IntegrableOn (fun r : ℝ => ‖branchDeriv bG j r‖ - ‖branchDeriv bF j r‖) (Ioi 3) := by
    intro j
    obtain ⟨Cd, _, hbd⟩ := branch_deriv_diff_bound hn hGm hGd hGc hGcv hFm hFd hFc hFcv bG bF j
    obtain ⟨hrpow_int, _⟩ := integrableOn_Ioi_rpow_neg (by norm_num : (0 : ℝ) < 3)
      (lt_add_of_pos_right 1 (by positivity) : (1 : ℝ) < 1 + 1 / (n : ℝ))
    have hrpow_int' : IntegrableOn (fun r : ℝ => Cd * r ^ (-1 - 1 / (n : ℝ))) (Ioi 3) := by
      have heq : (fun r : ℝ => Cd * r ^ (-1 - 1 / (n : ℝ))) =
          fun r => Cd * r ^ (-(1 + 1 / (n : ℝ))) := by
        ext r; congr 2; ring
      rw [heq]; exact hrpow_int.const_mul Cd
    refine hrpow_int'.mono' ?_ ?_
    · have hdG_c : ContinuousOn (branchDeriv bG j) (Ioi 3) :=
        continuousOn_const.div (G.derivative.continuous.continuousOn.comp
          ((bG.cont j).mono (Ioi_subset_Ici (by norm_num : (2 : ℝ) ≤ 3))) (mapsTo_univ _ _))
          fun r hr => branch_deriv_ne_zero bG hGcv j (mem_Ioi.mpr (by linarith [mem_Ioi.mp hr]))
      have hdF_c : ContinuousOn (branchDeriv bF j) (Ioi 3) :=
        continuousOn_const.div (F.derivative.continuous.continuousOn.comp
          ((bF.cont j).mono (Ioi_subset_Ici (by norm_num : (2 : ℝ) ≤ 3))) (mapsTo_univ _ _))
          fun r hr => branch_deriv_ne_zero bF hFcv j (mem_Ioi.mpr (by linarith [mem_Ioi.mp hr]))
      exact (hdG_c.norm.sub hdF_c.norm).aestronglyMeasurable measurableSet_Ioi
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun r hr => ?_
      rw [Real.norm_eq_abs]
      exact (abs_norm_sub_norm_le _ _).trans (hbd r (mem_Ici.mpr (mem_Ioi.mp hr).le))
  have hS_match : ∀ (Q : ℂ[X]) (bQ : BranchData n Q) (b : Bool) (r : ℝ), r ∈ Ioi (3 : ℝ) →
      ∑ k : Fin n, ‖branchDeriv bQ (b, k) r‖ = S Q (arm_σ b * r) := by
    intro Q bQ b r hr
    have hr2 : r ∈ Ioi (2 : ℝ) := mem_Ioi.mpr (by linarith [mem_Ioi.mp hr])
    dsimp [S]
    rw [bQ.roots_eq b r hr2]
    have hinj : Function.Injective (fun k : Fin n => bQ.z (b, k) r) := fun k₁ k₂ h =>
      ((bQ.disjoint (b, k₁) (b, k₂) r (mem_Ioi.mp hr2).le r (mem_Ioi.mp hr2).le h).1 |> congr_arg Prod.snd)
    change _ = (Multiset.map (fun z => ‖Q.derivative.eval z‖⁻¹)
      (Finset.univ.image (fun k : Fin n => bQ.z (b, k) r)).val).sum
    rw [← Finset.sum_eq_multiset_sum, Finset.sum_image (fun k₁ _ k₂ _ h => hinj h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [branchDeriv]
    rw [norm_div, norm_arm_σ, one_div]
  refine ⟨hae_int_h, hint_θ, ?_⟩
  rw [houter_congr, integral_finset_sum _ fun j _ => hsum_int j]
  simp_rw [hswap_j, ← Finset.mul_sum, ← mul_assoc]
  norm_num
  rw [← integral_finset_sum _ fun j _ => hnorm_int j]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hsplit_sum : ∀ f : (Bool × Fin n) → ℝ,
      (∑ j : Bool × Fin n, f j) = (∑ k : Fin n, f (false, k)) + ∑ k : Fin n, f (true, k) := by
    intro f
    rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rw [Finset.sum_sub_distrib, hsplit_sum (fun j => ‖branchDeriv bG j r‖),
    hsplit_sum (fun j => ‖branchDeriv bF j r‖), hS_match G bG false r hr,
    hS_match G bG true r hr, hS_match F bF false r hr, hS_match F bF true r hr]
  simp only [arm_σ, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_one_mul]
  ring

end CroftonRays

end CurvH3H1Helpers

section CurvedArmCrofton

open CurvH3H1Helpers
open Polynomial Complex MeasureTheory Set Filter Real Metric
open scoped BigOperators Topology

noncomputable def Mb (τ : ℝ) (w : ℂ) : ℂ := w / (1 - Complex.I * (τ : ℂ) * w)

def Jr : Set ℂ := {w | w.im = 0 ∧ 3 < |w.re|}

noncomputable def polyS (Q : ℂ[X]) (w : ℂ) : ℝ :=
  ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum

noncomputable def N_count (Q : ℂ[X]) (S : Set ℂ) (θ h : ℝ) : ℝ :=
  (({x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ S}).ncard : ℝ)

noncomputable def curvGamma (τ : ℝ) (b : Bool) (u : ℝ) : ℂ :=
  (arm_σ b : ℂ) / ((u : ℂ) - Complex.I * (τ : ℂ) * (arm_σ b : ℂ))

noncomputable def curvGammaDeriv (τ : ℝ) (b : Bool) (u : ℝ) : ℂ :=
  -(arm_σ b : ℂ) / ((u : ℂ) - Complex.I * (τ : ℂ) * (arm_σ b : ℂ)) ^ 2

lemma curvGamma_denom_ne_zero {τ : ℝ} (hτ : 0 < τ) (b : Bool) (u : ℝ) :
    (u : ℂ) - Complex.I * (τ : ℂ) * (arm_σ b : ℂ) ≠ 0 := by
  intro h0
  have him := congr_arg Complex.im h0
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, add_zero, zero_sub, Complex.zero_im] at him
  cases b <;> simp [arm_σ] at him <;> linarith

lemma normSq_curvGamma_denom (τ : ℝ) (b : Bool) (u : ℝ) :
    Complex.normSq ((u : ℂ) - Complex.I * (τ : ℂ) * (arm_σ b : ℂ)) = u ^ 2 + τ ^ 2 := by
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Complex.sub_im, Complex.mul_im, one_mul,
    add_zero, zero_sub]
  have hsq : arm_σ b * arm_σ b = 1 := by rw [← sq]; exact arm_σ_sq b
  linear_combination τ ^ 2 * hsq

lemma norm_curvGamma {τ : ℝ} (hτ : 0 < τ) (b : Bool) (u : ℝ) :
    ‖curvGamma τ b u‖ = 1 / Real.sqrt (u ^ 2 + τ ^ 2) := by
  dsimp [curvGamma]
  rw [norm_div, norm_arm_σ]
  congr 1
  rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, normSq_curvGamma_denom]

lemma one_lt_norm_curvGamma {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 1000) (b : Bool)
    {u : ℝ} (hu : u ∈ Icc (-1 / 4 : ℝ) (1 / 2)) :
    1 < ‖curvGamma τ b u‖ := by
  rw [norm_curvGamma hτ0]
  have hu2 : u ^ 2 ≤ 1 / 4 := by
    have ha : |u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
    calc u ^ 2 = |u| ^ 2 := (sq_abs u).symm
      _ ≤ (1 / 2 : ℝ) ^ 2 := by gcongr
      _ = 1 / 4 := by norm_num
  have hτ2 : τ ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by nlinarith
  have hpos : 0 < u ^ 2 + τ ^ 2 := by positivity
  have hlt1 : u ^ 2 + τ ^ 2 < 1 := by linarith
  have hsq_pos : 0 < Real.sqrt (u ^ 2 + τ ^ 2) := Real.sqrt_pos.mpr hpos
  have hsq_lt1 : Real.sqrt (u ^ 2 + τ ^ 2) < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hpos.le hlt1
  exact one_lt_one_div hsq_pos hsq_lt1

lemma norm_curvGammaDeriv {τ : ℝ} (hτ : 0 < τ) (b : Bool) (u : ℝ) :
    ‖curvGammaDeriv τ b u‖ = 1 / (u ^ 2 + τ ^ 2) := by
  dsimp [curvGammaDeriv]
  rw [norm_div, norm_neg, norm_arm_σ, norm_pow, ← Complex.normSq_eq_norm_sq, normSq_curvGamma_denom]

lemma analyticOnNhd_curvGamma {τ : ℝ} (hτ : 0 < τ) (b : Bool) :
    AnalyticOnNhd ℝ (curvGamma τ b) univ := by
  intro u _
  unfold curvGamma
  exact analyticAt_const.div ((Complex.ofRealCLM.analyticAt u).sub analyticAt_const)
    (curvGamma_denom_ne_zero hτ b u)

lemma hasDerivAt_curvGamma {τ : ℝ} (hτ : 0 < τ) (b : Bool) (u : ℝ) :
    HasDerivAt (curvGamma τ b) (curvGammaDeriv τ b u) u := by
  have hd : HasDerivAt (fun t : ℝ => (t : ℂ) - Complex.I * (τ : ℂ) * (arm_σ b : ℂ)) 1 u :=
    (Complex.ofRealCLM.hasDerivAt).sub_const _
  have hdiv := (hasDerivAt_const u (arm_σ b : ℂ)).div hd (curvGamma_denom_ne_zero hτ b u)
  refine hdiv.congr_deriv ?_
  dsimp [curvGammaDeriv]
  ring

lemma Mb_eq_curvGamma {τ : ℝ} (hτ : 0 < τ) (b : Bool) {u : ℝ} (hu : u ≠ 0) :
    Mb τ ((arm_σ b : ℂ) * ((u⁻¹ : ℝ) : ℂ)) = curvGamma τ b u := by
  dsimp [Mb, curvGamma]
  have huc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  rw [Complex.ofReal_inv]
  field_simp [huc]

lemma mem_Mb_Jr_iff {τ : ℝ} (hτ : 0 < τ) (w : ℂ) :
    w ∈ Mb τ '' Jr ↔ ∃ (b : Bool) (u : ℝ), u ∈ Ioo (0 : ℝ) (1 / 3) ∧ w = curvGamma τ b u := by
  constructor
  · rintro ⟨v, ⟨hv_im, hv_re⟩, rfl⟩
    rcases le_or_gt 0 v.re with h0 | h0
    · have hgt3 : 3 < v.re := by rwa [abs_of_nonneg h0] at hv_re
      refine ⟨false, v.re⁻¹, ⟨inv_pos.mpr (by linarith), ?_⟩, ?_⟩
      · simpa only [one_div] using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 3) hgt3
      · have hv_eq : v = (arm_σ false : ℂ) * (((v.re⁻¹)⁻¹ : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [arm_σ, hv_im, inv_inv]
        conv_lhs => rw [hv_eq]
        exact Mb_eq_curvGamma hτ false (inv_ne_zero (by linarith))
    · have hgt3 : 3 < -v.re := by rwa [abs_of_neg h0] at hv_re
      refine ⟨true, (-v.re)⁻¹, ⟨inv_pos.mpr (by linarith), ?_⟩, ?_⟩
      · simpa only [one_div] using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 3) hgt3
      · have hv_eq : v = (arm_σ true : ℂ) * ((((-v.re)⁻¹)⁻¹ : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [arm_σ, hv_im, inv_inv]
        conv_lhs => rw [hv_eq]
        exact Mb_eq_curvGamma hτ true (inv_ne_zero (by linarith))
  · rintro ⟨b, u, hu, rfl⟩
    refine ⟨(arm_σ b : ℂ) * ((u⁻¹ : ℝ) : ℂ), ⟨?_, ?_⟩, Mb_eq_curvGamma hτ b hu.1.ne'⟩
    · simp
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      rw [abs_mul, arm_σ_abs, one_mul, abs_of_pos (inv_pos.mpr hu.1)]
      exact (lt_inv_comm₀ hu.1 (by norm_num)).mp (by simpa only [one_div] using hu.2)

lemma curvGamma_inj {τ : ℝ} (hτ : 0 < τ) {b₁ b₂ : Bool} {u₁ u₂ : ℝ}
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂)
    (heq : curvGamma τ b₁ u₁ = curvGamma τ b₂ u₂) : b₁ = b₂ ∧ u₁ = u₂ := by
  have hinv : (curvGamma τ b₁ u₁)⁻¹ = (curvGamma τ b₂ u₂)⁻¹ := congr_arg Inv.inv heq
  have hre : ∀ (b : Bool) (u : ℝ), (curvGamma τ b u)⁻¹.re = arm_σ b * u := by
    intro b u
    dsimp [curvGamma]
    rw [inv_div]
    have hdiv : ((u : ℂ) - Complex.I * (τ : ℂ) * (arm_σ b : ℂ)) / (arm_σ b : ℂ) =
        ((arm_σ b : ℂ) * (u : ℂ) - Complex.I * (τ : ℂ)) := by
      have hsq : (arm_σ b : ℂ) * (arm_σ b : ℂ) = 1 := by exact_mod_cast (by rw [← sq]; exact arm_σ_sq b)
      have hb0 : (arm_σ b : ℂ) ≠ 0 := arm_σ_ne_zero b
      field_simp [hb0]
      linear_combination -(u : ℂ) * hsq
    rw [hdiv]
    simp
  have hmul := congr_arg Complex.re hinv
  rw [hre b₁ u₁, hre b₂ u₂] at hmul
  have hb : b₁ = b₂ := by
    cases h1 : b₁ <;> cases h2 : b₂
    · rfl
    · simp [arm_σ, h1, h2] at hmul; linarith
    · simp [arm_σ, h1, h2] at hmul; linarith
    · rfl
  subst hb
  refine ⟨rfl, ?_⟩
  cases h1 : b₁ <;> simp [arm_σ, h1] at hmul <;> linarith

set_option maxHeartbeats 800000 in
private lemma exists_curv_lift_right {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n)
    (hQcv : ∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1)
    {b_end : ℝ} (hb_end : 0 ≤ b_end)
    {γ : ℝ → ℂ} (hγ_cont : ContinuousOn γ (Icc 0 b_end))
    (hγ_gt : ∀ u ∈ Icc 0 b_end, 1 < ‖γ u‖)
    {z₀ : ℂ} (hz₀ : Q.eval z₀ = γ 0) :
    ∃ z : ℝ → ℂ, ContinuousOn z (Icc 0 b_end) ∧ z 0 = z₀ ∧
      ∀ u ∈ Icc 0 b_end, Q.eval (z u) = γ u := by
  let S_r : Set ℝ := {b ∈ Icc 0 b_end | ∃ z : ℝ → ℂ, ContinuousOn z (Icc 0 b) ∧
    z 0 = z₀ ∧ ∀ u ∈ Icc 0 b, Q.eval (z u) = γ u}
  have h0_mem : (0 : ℝ) ∈ S_r :=
    ⟨⟨le_rfl, hb_end⟩, fun _ => z₀, continuousOn_const, rfl, fun u hu => by
      have : u = 0 := le_antisymm hu.2 hu.1
      subst this; exact hz₀⟩
  have hbdd : BddAbove S_r := ⟨b_end, fun _ hb => hb.1.2⟩
  let b_ast : ℝ := sSup S_r
  have hb_ge0 : 0 ≤ b_ast := le_csSup hbdd h0_mem
  have hb_le_end : b_ast ≤ b_end := csSup_le ⟨0, h0_mem⟩ fun _ hb => hb.1.2
  have hb_ast_icc : b_ast ∈ Icc 0 b_end := ⟨hb_ge0, hb_le_end⟩
  have hγ_bdd : BddAbove ((fun u => ‖γ u‖) '' Icc 0 b_end) :=
    isCompact_Icc.bddAbove_image hγ_cont.norm
  let R_max : ℝ := max 1 (sSup ((fun u => ‖γ u‖) '' Icc 0 b_end))
  have hR_bd : ∀ u ∈ Icc 0 b_end, ‖γ u‖ ≤ R_max := fun u hu =>
    le_trans (le_csSup hγ_bdd (mem_image_of_mem _ hu)) (le_max_right _ _)
  obtain ⟨M, _, hM⟩ := monic_eval_norm_le_bound hn hQm hQd R_max
  have hK : IsCompact (closedBall (0 : ℂ) M) := isCompact_closedBall 0 M
  have hseq : ∀ k : ℕ, ∃ b ∈ S_r, b_ast - 1 / ((k + 1 : ℕ) : ℝ) < b ∧ b ≤ b_ast := by
    intro k
    have hpos : 0 < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
    obtain ⟨b, hbS, hblt⟩ :=
      exists_lt_of_lt_csSup ⟨0, h0_mem⟩ (by linarith : b_ast - 1 / ((k + 1 : ℕ) : ℝ) < b_ast)
    exact ⟨b, hbS, hblt, le_csSup hbdd hbS⟩
  let b_seq : ℕ → ℝ := fun k => (hseq k).choose
  have hb_mem : ∀ k : ℕ, b_seq k ∈ S_r := fun k => (hseq k).choose_spec.1
  have hb_gt : ∀ k : ℕ, b_ast - 1 / ((k + 1 : ℕ) : ℝ) < b_seq k := fun k => (hseq k).choose_spec.2.1
  have hb_le : ∀ k : ℕ, b_seq k ≤ b_ast := fun k => (hseq k).choose_spec.2.2
  let z_seq : ℕ → ℝ → ℂ := fun k => (hb_mem k).2.choose
  have hz_prop : ∀ k : ℕ, ContinuousOn (z_seq k) (Icc 0 (b_seq k)) ∧ z_seq k 0 = z₀ ∧
      ∀ u ∈ Icc 0 (b_seq k), Q.eval (z_seq k u) = γ u := fun k => (hb_mem k).2.choose_spec
  let w_seq : ℕ → ℂ := fun k => z_seq k (b_seq k)
  have hw_mem : ∀ k : ℕ, w_seq k ∈ closedBall (0 : ℂ) M := by
    intro k
    rw [mem_closedBall_zero_iff]
    apply hM
    rw [(hz_prop k).2.2 (b_seq k) ⟨(hb_mem k).1.1, le_rfl⟩]
    exact hR_bd (b_seq k) (hb_mem k).1
  obtain ⟨w_ast, _, φ, hφ_mono, hφ_lim⟩ := hK.tendsto_subseq hw_mem
  have hb_lim : Tendsto b_seq atTop (𝓝 b_ast) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
      (fun k => (hb_gt k).le) hb_le
    have h0 : Tendsto (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa [one_div] using hinv
    simpa using tendsto_const_nhds.sub h0
  have hQ_ast : Q.eval w_ast = γ b_ast := by
    have h1 : Tendsto (fun k => Q.eval (w_seq (φ k))) atTop (𝓝 (Q.eval w_ast)) :=
      Q.continuous.continuousAt.tendsto.comp hφ_lim
    have h2 : Tendsto (fun k => Q.eval (w_seq (φ k))) atTop (𝓝 (γ b_ast)) := by
      have heq : (fun k => Q.eval (w_seq (φ k))) = fun k => γ (b_seq (φ k)) := by
        ext k; exact (hz_prop (φ k)).2.2 (b_seq (φ k)) ⟨(hb_mem (φ k)).1.1, le_rfl⟩
      rw [heq]
      have hb_within : Tendsto (fun k => b_seq (φ k)) atTop (𝓝[Icc 0 b_end] b_ast) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hb_lim.comp hφ_mono.tendsto_atTop) (Eventually.of_forall fun k => (hb_mem (φ k)).1)
      exact (hγ_cont b_ast hb_ast_icc).tendsto.comp hb_within
    exact tendsto_nhds_unique h1 h2
  have hne0 : Q.derivative.eval w_ast ≠ 0 :=
    poly_deriv_ne_zero_of_one_lt hQcv (by rw [hQ_ast]; exact hγ_gt b_ast hb_ast_icc)
  let hStrict := hasStrictDerivAt_poly_eval Q w_ast
  let e := (hStrict.hasStrictFDerivAt_equiv hne0).toOpenPartialHomeomorph (fun w => Q.eval w)
  have hw_src : w_ast ∈ e.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
  have hγ_tgt : γ b_ast ∈ e.target := by
    rw [← hQ_ast]; exact HasStrictFDerivAt.image_mem_toOpenPartialHomeomorph_target _
  have htgt_pre : γ ⁻¹' e.target ∈ 𝓝[Icc 0 b_end] b_ast :=
    (hγ_cont b_ast hb_ast_icc).preimage_mem_nhdsWithin (e.open_target.mem_nhds hγ_tgt)
  rw [Metric.mem_nhdsWithin_iff] at htgt_pre
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := htgt_pre
  have hev_src : ∀ᶠ k in atTop, w_seq (φ k) ∈ e.source :=
    hφ_lim (e.open_source.mem_nhds hw_src)
  have hev_near : ∀ᶠ k in atTop, b_ast - δ / 2 < b_seq (φ k) :=
    (hb_lim.comp hφ_mono.tendsto_atTop) (Ioi_mem_nhds (by linarith))
  obtain ⟨k₀, hk₀_src, hk₀_near⟩ := (hev_src.and hev_near).exists
  let bk : ℝ := b_seq (φ k₀)
  let zk : ℝ → ℂ := z_seq (φ k₀)
  let b_new : ℝ := min b_end (b_ast + δ / 2)
  have hbk_le_ast : bk ≤ b_ast := hb_le (φ k₀)
  have hbk_le : bk ≤ b_new := le_min (hb_mem (φ k₀)).1.2 (by linarith)
  have hmap_tgt : MapsTo γ (Icc bk b_new) e.target := by
    intro t ht
    refine hδ_ball ⟨?_, ⟨(hb_mem (φ k₀)).1.1.trans ht.1, ht.2.trans (min_le_left _ _)⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1, hk₀_near], by dsimp [b_new] at ht; linarith [ht.2, min_le_right b_end (b_ast + δ / 2)]⟩
  have hsymm_bk : e.symm (γ bk) = zk bk := by
    have hq : Q.eval (zk bk) = γ bk := (hz_prop (φ k₀)).2.2 bk ⟨(hb_mem (φ k₀)).1.1, le_rfl⟩
    change e (zk bk) = γ bk at hq
    rw [← hq]
    exact e.left_inv hk₀_src
  let z_new : ℝ → ℂ := fun t => if t ≤ bk then zk t else e.symm (γ t)
  have hcont_left : ContinuousOn z_new (Icc 0 bk) :=
    (hz_prop (φ k₀)).1.congr fun t ht => by dsimp [z_new]; rw [if_pos ht.2]
  have hcont_right : ContinuousOn z_new (Icc bk b_new) := by
    have hcomp : ContinuousOn (fun t => e.symm (γ t)) (Icc bk b_new) :=
      e.continuousOn_symm.comp (hγ_cont.mono fun t ht =>
        ⟨(hb_mem (φ k₀)).1.1.trans ht.1, ht.2.trans (min_le_left _ _)⟩) hmap_tgt
    refine hcomp.congr fun t ht => ?_
    dsimp [z_new]
    by_cases hle : t ≤ bk
    · have htb : t = bk := le_antisymm hle ht.1
      subst htb
      rw [if_pos le_rfl]
      exact hsymm_bk.symm
    · rw [if_neg hle]
  have hunion : Icc 0 b_new = Icc 0 bk ∪ Icc bk b_new := by
    ext t; simp only [mem_Icc, mem_union]
    constructor
    · intro ⟨h1, h2⟩
      rcases le_or_gt t bk with h | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h.le, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.trans hbk_le⟩
      · exact ⟨(hb_mem (φ k₀)).1.1.trans h1, h2⟩
  have hcont_new : ContinuousOn z_new (Icc 0 b_new) := by
    rw [hunion]
    exact hcont_left.union_of_isClosed hcont_right isClosed_Icc isClosed_Icc
  have hz_new_mem : b_new ∈ S_r := by
    refine ⟨⟨(hb_mem (φ k₀)).1.1.trans hbk_le, min_le_left _ _⟩, z_new, hcont_new, ?_, ?_⟩
    · dsimp [z_new, zk]; rw [if_pos (hb_mem (φ k₀)).1.1, (hz_prop (φ k₀)).2.1]
    · intro t ht
      dsimp [z_new]
      split_ifs with hle
      · exact (hz_prop (φ k₀)).2.2 t ⟨ht.1, hle⟩
      · have ht_mem : t ∈ Icc bk b_new := ⟨le_of_not_ge hle, ht.2⟩
        exact e.right_inv (hmap_tgt ht_mem)
  have hle_ast : b_new ≤ b_ast := le_csSup hbdd hz_new_mem
  have hb_ast_eq : b_ast = b_end := by
    by_contra hne
    have hlt : b_ast < b_end := lt_of_le_of_ne hb_le_end hne
    have hlt_new : b_ast < b_new := lt_min hlt (by linarith)
    linarith
  have hb_new_eq : b_new = b_end := by
    dsimp [b_new]; rw [hb_ast_eq]; exact min_eq_left (by linarith)
  rw [hb_new_eq] at hz_new_mem
  exact hz_new_mem.2

private lemma exists_curv_lift_Icc {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n)
    (hQcv : ∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1)
    {γ γ' : ℝ → ℂ}
    (hγ_an : AnalyticOnNhd ℝ γ univ)
    (hγ_der : ∀ u : ℝ, HasDerivAt γ (γ' u) u)
    (hγ_gt : ∀ u ∈ Icc (-1 / 4 : ℝ) (1 / 2), 1 < ‖γ u‖)
    {z₀ : ℂ} (hz₀ : Q.eval z₀ = γ 0) :
    ∃ z : ℝ → ℂ, ContinuousOn z (Icc (-1 / 8) (1 / 2)) ∧
      AnalyticOnNhd ℝ z (Ioo (-1 / 8) (1 / 2)) ∧
      z 0 = z₀ ∧
      (∀ u ∈ Icc (-1 / 8 : ℝ) (1 / 2), Q.eval (z u) = γ u) ∧
      (∀ u ∈ Ioo (-1 / 8 : ℝ) (1 / 2), HasDerivAt z (γ' u / Q.derivative.eval (z u)) u) := by
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun x => (hγ_an x trivial).continuousAt
  obtain ⟨z_r, hz_r_cont, hz_r_0, hz_r_ev⟩ := exists_curv_lift_right hn hQm hQd hQcv
    (by norm_num : (0 : ℝ) ≤ 1 / 2) hγ_cont.continuousOn
    (fun u hu => hγ_gt u ⟨by linarith [hu.1], hu.2⟩) hz₀
  obtain ⟨z_l, hz_l_cont, hz_l_0, hz_l_ev⟩ := exists_curv_lift_right hn hQm hQd hQcv
    (by norm_num : (0 : ℝ) ≤ 1 / 8) (hγ_cont.comp continuous_neg).continuousOn
    (fun u hu => hγ_gt (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩) (by simpa using hz₀)
  let z : ℝ → ℂ := fun u => if 0 ≤ u then z_r u else z_l (-u)
  have hz_cont_r : ContinuousOn z (Icc 0 (1 / 2)) :=
    hz_r_cont.congr fun u hu => by simp [z, hu.1]
  have hz_cont_l : ContinuousOn z (Icc (-1 / 8) 0) := by
    have hmap : MapsTo Neg.neg (Icc (-1 / 8 : ℝ) 0) (Icc 0 (1 / 8)) := fun u hu =>
      ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hcomp : ContinuousOn (fun u => z_l (-u)) (Icc (-1 / 8) 0) :=
      hz_l_cont.comp continuous_neg.continuousOn hmap
    refine hcomp.congr fun u hu => ?_
    dsimp [z]
    by_cases h0 : 0 ≤ u
    · have hu0 : u = 0 := le_antisymm hu.2 h0
      subst hu0
      simp [hz_r_0, hz_l_0]
    · rw [if_neg h0]
  have hunion : Icc (-1 / 8 : ℝ) (1 / 2) = Icc (-1 / 8) 0 ∪ Icc 0 (1 / 2) := by
    ext u; simp only [mem_Icc, mem_union]; constructor
    · intro ⟨h1, h2⟩
      rcases le_or_gt u 0 with h | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h.le, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
  have hz_cont : ContinuousOn z (Icc (-1 / 8) (1 / 2)) := by
    rw [hunion]
    exact hz_cont_l.union_of_isClosed hz_cont_r isClosed_Icc isClosed_Icc
  have hz_0 : z 0 = z₀ := by simp [z, hz_r_0]
  have hz_ev : ∀ u ∈ Icc (-1 / 8 : ℝ) (1 / 2), Q.eval (z u) = γ u := by
    intro u hu
    dsimp [z]
    split_ifs with h0
    · exact hz_r_ev u ⟨h0, hu.2⟩
    · simpa using hz_l_ev (-u) ⟨by linarith [not_le.mp h0], by linarith [hu.1]⟩
  have hz_an_der : ∀ u₀ ∈ Ioo (-1 / 8 : ℝ) (1 / 2), AnalyticAt ℝ z u₀ ∧
      HasDerivAt z (γ' u₀ / Q.derivative.eval (z u₀)) u₀ := by
    intro u₀ hu₀
    have hu₀_icc : u₀ ∈ Icc (-1 / 8 : ℝ) (1 / 2) := Ioo_subset_Icc_self hu₀
    have hne0 : Q.derivative.eval (z u₀) ≠ 0 :=
      poly_deriv_ne_zero_of_one_lt hQcv
        (by rw [hz_ev u₀ hu₀_icc]; exact hγ_gt u₀ ⟨by linarith [hu₀.1], hu₀.2.le⟩)
    have ha_poly : AnalyticAt ℂ (fun w => Q.eval w) (z u₀) :=
      AnalyticOnNhd.eval_polynomial Q (z u₀) trivial
    have hder_ne : deriv (fun w => Q.eval w) (z u₀) ≠ 0 := by rwa [Polynomial.deriv]
    let g := ha_poly.hasStrictDerivAt.localInverse (fun w => Q.eval w)
      (deriv (fun w => Q.eval w) (z u₀)) (z u₀) hder_ne
    have hg_an : AnalyticAt ℝ g (γ u₀) := by
      have ha1 := (ha_poly.analyticAt_localInverse hder_ne).restrictScalars (𝕜 := ℝ)
      rwa [hz_ev u₀ hu₀_icc] at ha1
    have hcomp_an : AnalyticAt ℝ (g ∘ γ) u₀ := AnalyticAt.comp (g := g) hg_an (hγ_an u₀ trivial)
    have hz_contAt : ContinuousAt z u₀ :=
      (hz_cont u₀ hu₀_icc).continuousAt (Icc_mem_nhds hu₀.1 hu₀.2)
    have hev_left : ∀ᶠ u in 𝓝 u₀, z u = g (γ u) := by
      have hev_w : ∀ᶠ w in 𝓝 (z u₀), g (Q.eval w) = w :=
        ha_poly.hasStrictDerivAt.eventually_left_inverse hder_ne
      have hev_u : ∀ᶠ u in 𝓝 u₀, g (Q.eval (z u)) = z u := hz_contAt.eventually hev_w
      have hev_mem : ∀ᶠ u in 𝓝 u₀, u ∈ Icc (-1 / 8 : ℝ) (1 / 2) := Icc_mem_nhds hu₀.1 hu₀.2
      filter_upwards [hev_u, hev_mem] with u hu_inv hu_icc
      rw [← hu_inv, hz_ev u hu_icc]
    have hz_an : AnalyticAt ℝ z u₀ := hcomp_an.congr (hev_left.mono fun u hu => hu.symm)
    have hg_der : HasDerivAt g (Q.derivative.eval (z u₀))⁻¹ (γ u₀) := by
      have hd : HasDerivAt g (deriv (fun w => Q.eval w) (z u₀))⁻¹ (Q.eval (z u₀)) :=
        (ha_poly.hasStrictDerivAt.to_localInverse hder_ne).hasDerivAt
      rwa [Polynomial.deriv, hz_ev u₀ hu₀_icc] at hd
    have hcomp_der : HasDerivAt (g ∘ γ) (γ' u₀ / Q.derivative.eval (z u₀)) u₀ := by
      have hd := hg_der.scomp u₀ (hγ_der u₀)
      refine hd.congr_deriv ?_
      rw [smul_eq_mul, div_eq_mul_inv, mul_comm]
    exact ⟨hz_an, hcomp_der.congr_of_eventuallyEq hev_left⟩
  exact ⟨z, hz_cont, fun u hu => (hz_an_der u hu).1, hz_0, hz_ev, fun u hu => (hz_an_der u hu).2⟩

private structure CurvBranchData (n : ℕ) (τ : ℝ) (Q : ℂ[X]) where
  z : (Bool × Fin n) → ℝ → ℂ
  cont : ∀ j, ContinuousOn (z j) (Icc (-1 / 8) (1 / 2))
  analytic : ∀ j, AnalyticOnNhd ℝ (z j) (Ioo (-1 / 8) (1 / 2))
  eval_eq : ∀ j, ∀ u ∈ Icc (-1 / 8 : ℝ) (1 / 2), Q.eval (z j u) = curvGamma τ j.1 u
  hasDeriv : ∀ j, ∀ u ∈ Ioo (-1 / 8 : ℝ) (1 / 2),
    HasDerivAt (z j) (curvGammaDeriv τ j.1 u / Q.derivative.eval (z j u)) u
  disjoint : ∀ j₁ j₂ : Bool × Fin n, ∀ u₁ ∈ Ioo (0 : ℝ) (1 / 3), ∀ u₂ ∈ Ioo (0 : ℝ) (1 / 3),
    z j₁ u₁ = z j₂ u₂ → j₁ = j₂ ∧ u₁ = u₂
  inj_k : ∀ b : Bool, ∀ k₁ k₂ : Fin n, ∀ u ∈ Icc (0 : ℝ) (1 / 3),
    z (b, k₁) u = z (b, k₂) u → k₁ = k₂
  roots_eq : ∀ b : Bool, ∀ u ∈ Icc (0 : ℝ) (1 / 3),
    (Q - C (curvGamma τ b u)).roots = (Finset.univ.image (fun k : Fin n => z (b, k) u)).val
  preimage_iff : ∀ b : Bool, ∀ u ∈ Icc (0 : ℝ) (1 / 3), ∀ w : ℂ,
    Q.eval w = curvGamma τ b u ↔ ∃ k : Fin n, w = z (b, k) u

private noncomputable def curvBranchDeriv {n : ℕ} {τ : ℝ} {Q : ℂ[X]}
    (bQ : CurvBranchData n τ Q) (j : Bool × Fin n) (u : ℝ) : ℂ :=
  curvGammaDeriv τ j.1 u / Q.derivative.eval (bQ.z j u)

set_option maxHeartbeats 800000 in
private lemma mkCurvBranchData_for_bool {n : ℕ} (hn : 6 ≤ n) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ ≤ 1 / 1000) {Q : ℂ[X]} (hQm : Q.Monic) (hQd : Q.natDegree = n)
    (hQcv : ∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1) (b : Bool) :
    ∃ z : Fin n → ℝ → ℂ,
      (∀ k, ContinuousOn (z k) (Icc (-1 / 8) (1 / 2))) ∧
      (∀ k, AnalyticOnNhd ℝ (z k) (Ioo (-1 / 8) (1 / 2))) ∧
      (∀ k, ∀ u ∈ Icc (-1 / 8 : ℝ) (1 / 2), Q.eval (z k u) = curvGamma τ b u) ∧
      (∀ k, ∀ u ∈ Ioo (-1 / 8 : ℝ) (1 / 2),
        HasDerivAt (z k) (curvGammaDeriv τ b u / Q.derivative.eval (z k u)) u) ∧
      (∀ k₁ k₂, ∀ u ∈ Icc (-1 / 8 : ℝ) (1 / 2), z k₁ u = z k₂ u → k₁ = k₂) := by
  have hn1 : 1 ≤ n := by omega
  let p0 : ℂ[X] := Q - C (curvGamma τ b 0)
  have hp0_mon : p0.Monic := by
    have hdegC : (C (curvGamma τ b 0)).degree < Q.degree := by
      rw [degree_eq_natDegree hQm.ne_zero, hQd]
      exact degree_C_le.trans_lt (by exact_mod_cast (by omega : 0 < n))
    exact hQm.sub_of_left hdegC
  have hp0_deg : p0.natDegree = n := by
    simpa [p0, hQd] using (natDegree_sub_C : (Q - C (curvGamma τ b 0)).natDegree = Q.natDegree)
  have hp0_nodup : p0.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro a
    by_contra hgt
    push Not at hgt
    have h2 : 2 ≤ p0.rootMultiplicity a := by rwa [← Polynomial.count_roots]
    have hdvd : (X - C a) ^ 2 ∣ p0 := (pow_dvd_pow (X - C a) h2).trans (pow_rootMultiplicity_dvd p0 a)
    obtain ⟨q, hq⟩ := hdvd
    have hder0 : p0.derivative.eval a = 0 := by rw [hq, derivative_mul, derivative_pow]; simp
    have hroot : p0.IsRoot a := by rw [hq]; simp
    have hev : Q.eval a = curvGamma τ b 0 := by
      have h1 : p0.eval a = 0 := hroot
      simp only [p0, eval_sub, eval_C] at h1
      exact sub_eq_zero.mp h1
    have hderQ : Q.derivative.eval a = 0 := by simpa [p0] using hder0
    have hgt1 : 1 < ‖Q.eval a‖ := by
      rw [hev]
      exact one_lt_norm_curvGamma hτ0 hτ1 b (by norm_num)
    exact poly_deriv_ne_zero_of_one_lt hQcv hgt1 hderQ
  have hp0_sp : p0.Splits := IsAlgClosed.splits p0
  have hp0_card : p0.roots.card = n := by rw [← hp0_deg]; exact hp0_sp.natDegree_eq_card_roots.symm
  let L : List ℂ := p0.roots.toList
  have hlen : L.length = n := by rw [Multiset.length_toList, hp0_card]
  let z₀ : Fin n → ℂ := fun i => L[i.cast hlen.symm]
  have hz₀_mem : ∀ i : Fin n, z₀ i ∈ p0.roots := fun i => by
    have hm : L[i.cast hlen.symm] ∈ L := List.getElem_mem _
    rwa [← Multiset.mem_toList]
  have hz₀_eval : ∀ i : Fin n, Q.eval (z₀ i) = curvGamma τ b 0 := fun i => by
    have hr := (mem_roots hp0_mon.ne_zero).mp (hz₀_mem i)
    simp only [IsRoot, p0, eval_sub, eval_C] at hr
    exact sub_eq_zero.mp hr
  have hz₀_inj : Function.Injective z₀ := by
    intro i j hij
    have hL_nodup : L.Nodup := Multiset.coe_nodup.mp (by simpa [L, Multiset.coe_toList] using hp0_nodup)
    exact Fin.ext ((hL_nodup.getElem_inj_iff).mp hij)
  have hbr : ∀ i : Fin n, ∃ z : ℝ → ℂ, ContinuousOn z (Icc (-1 / 8) (1 / 2)) ∧
      AnalyticOnNhd ℝ z (Ioo (-1 / 8) (1 / 2)) ∧ z 0 = z₀ i ∧
      (∀ u ∈ Icc (-1 / 8 : ℝ) (1 / 2), Q.eval (z u) = curvGamma τ b u) ∧
      (∀ u ∈ Ioo (-1 / 8 : ℝ) (1 / 2),
        HasDerivAt z (curvGammaDeriv τ b u / Q.derivative.eval (z u)) u) := fun i =>
    exists_curv_lift_Icc hn1 hQm hQd hQcv (analyticOnNhd_curvGamma hτ0 b)
      (hasDerivAt_curvGamma hτ0 b) (fun u hu => one_lt_norm_curvGamma hτ0 hτ1 b hu) (hz₀_eval i)
  let z : Fin n → ℝ → ℂ := fun i => (hbr i).choose
  have hz_prop : ∀ i : Fin n, ContinuousOn (z i) (Icc (-1 / 8) (1 / 2)) ∧
      AnalyticOnNhd ℝ (z i) (Ioo (-1 / 8) (1 / 2)) ∧ z i 0 = z₀ i ∧
      (∀ u ∈ Icc (-1 / 8 : ℝ) (1 / 2), Q.eval (z i u) = curvGamma τ b u) ∧
      (∀ u ∈ Ioo (-1 / 8 : ℝ) (1 / 2),
        HasDerivAt (z i) (curvGammaDeriv τ b u / Q.derivative.eval (z i u)) u) :=
    fun i => (hbr i).choose_spec
  refine ⟨z, fun i => (hz_prop i).1, fun i => (hz_prop i).2.1,
    fun i => (hz_prop i).2.2.2.1, fun i => (hz_prop i).2.2.2.2, ?_⟩
  intro k₁ k₂ u hu heq
  have hγ_cont : ContinuousOn (curvGamma τ b) (Icc (-1 / 8) (1 / 2)) :=
    (analyticOnNhd_curvGamma hτ0 b).continuousOn.mono (subset_univ _)
  have hγ_gt : ∀ t ∈ Icc (-1 / 8 : ℝ) (1 / 2), 1 < ‖curvGamma τ b t‖ := fun t ht =>
    one_lt_norm_curvGamma hτ0 hτ1 b ⟨by linarith [ht.1], ht.2⟩
  have heq0 : z k₁ 0 = z k₂ 0 := lift_unique_Icc hQcv hu hγ_cont hγ_gt (hz_prop k₁).1 (hz_prop k₂).1
    (hz_prop k₁).2.2.2.1 (hz_prop k₂).2.2.2.1 heq ⟨by norm_num, by norm_num⟩
  rw [(hz_prop k₁).2.2.1, (hz_prop k₂).2.2.1] at heq0
  exact hz₀_inj heq0

set_option maxHeartbeats 2400000 in
private noncomputable def mkCurvBranchData {n : ℕ} (hn : 6 ≤ n) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ ≤ 1 / 1000) {Q : ℂ[X]} (hQm : Q.Monic) (hQd : Q.natDegree = n)
    (hQcv : ∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1) : CurvBranchData n τ Q := by
  classical
  have hf := mkCurvBranchData_for_bool hn hτ0 hτ1 hQm hQd hQcv false
  have ht := mkCurvBranchData_for_bool hn hτ0 hτ1 hQm hQd hQcv true
  let zf := hf.choose
  let zt := ht.choose
  have hfp := hf.choose_spec
  have htp := ht.choose_spec
  let z : (Bool × Fin n) → ℝ → ℂ := fun j => if j.1 then zt j.2 else zf j.2
  have hz_eval : ∀ j, ∀ u ∈ Icc (-1 / 8 : ℝ) (1 / 2), Q.eval (z j u) = curvGamma τ j.1 u := by
    rintro ⟨_ | _, k⟩ u hu
    · exact hfp.2.2.1 k u hu
    · exact htp.2.2.1 k u hu
  have hz_disj : ∀ j₁ j₂ : Bool × Fin n, ∀ u₁ ∈ Ioo (0 : ℝ) (1 / 3), ∀ u₂ ∈ Ioo (0 : ℝ) (1 / 3),
      z j₁ u₁ = z j₂ u₂ → j₁ = j₂ ∧ u₁ = u₂ := by
    intro j₁ j₂ u₁ hu₁ u₂ hu₂ heq
    have hu₁_icc : u₁ ∈ Icc (-1 / 8 : ℝ) (1 / 2) := ⟨by linarith [hu₁.1], by linarith [hu₁.2]⟩
    have hu₂_icc : u₂ ∈ Icc (-1 / 8 : ℝ) (1 / 2) := ⟨by linarith [hu₂.1], by linarith [hu₂.2]⟩
    have hγ_eq : curvGamma τ j₁.1 u₁ = curvGamma τ j₂.1 u₂ := by
      rw [← hz_eval j₁ u₁ hu₁_icc, ← hz_eval j₂ u₂ hu₂_icc, heq]
    obtain ⟨hb_eq, hu_eq⟩ := curvGamma_inj hτ0 hu₁.1 hu₂.1 hγ_eq
    subst hu_eq
    have hk_eq : j₁.2 = j₂.2 := by
      cases h1 : j₁.1
      · have h2 : j₂.1 = false := by rw [← hb_eq, h1]
        dsimp only [z] at heq
        rw [h1, h2] at heq
        simp only [Bool.false_eq_true, ↓reduceIte] at heq
        exact hfp.2.2.2.2 j₁.2 j₂.2 u₁ hu₁_icc heq
      · have h2 : j₂.1 = true := by rw [← hb_eq, h1]
        dsimp only [z] at heq
        rw [h1, h2] at heq
        simp only [↓reduceIte] at heq
        exact htp.2.2.2.2 j₁.2 j₂.2 u₁ hu₁_icc heq
    exact ⟨Prod.ext hb_eq hk_eq, rfl⟩
  have hz_same : ∀ b : Bool, ∀ k₁ k₂ : Fin n, ∀ u ∈ Icc (0 : ℝ) (1 / 3),
      z (b, k₁) u = z (b, k₂) u → k₁ = k₂ := by
    intro b k₁ k₂ u hu heq
    have hu_icc : u ∈ Icc (-1 / 8 : ℝ) (1 / 2) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    cases b
    · dsimp only [z] at heq
      simp only [Bool.false_eq_true, ↓reduceIte] at heq
      exact hfp.2.2.2.2 k₁ k₂ u hu_icc heq
    · dsimp only [z] at heq
      simp only [↓reduceIte] at heq
      exact htp.2.2.2.2 k₁ k₂ u hu_icc heq
  have hroots : ∀ b : Bool, ∀ u ∈ Icc (0 : ℝ) (1 / 3),
      (Q - C (curvGamma τ b u)).roots =
        (Finset.univ.image (fun k : Fin n => z (b, k) u)).val := by
    intro b u hu
    have hu_icc : u ∈ Icc (-1 / 8 : ℝ) (1 / 2) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    let p : ℂ[X] := Q - C (curvGamma τ b u)
    have hp_mon : p.Monic := by
      have hdegC : (C (curvGamma τ b u)).degree < Q.degree := by
        rw [degree_eq_natDegree hQm.ne_zero, hQd]
        exact degree_C_le.trans_lt (by exact_mod_cast (by omega : 0 < n))
      exact hQm.sub_of_left hdegC
    have hp_deg : p.natDegree = n := by
      simpa [p, hQd] using (natDegree_sub_C : (Q - C (curvGamma τ b u)).natDegree = Q.natDegree)
    have hp_sp : p.Splits := IsAlgClosed.splits p
    have hp_card : p.roots.card = n := by rw [← hp_deg]; exact hp_sp.natDegree_eq_card_roots.symm
    let S : Finset ℂ := Finset.univ.image (fun k : Fin n => z (b, k) u)
    have hS_inj : Function.Injective (fun k : Fin n => z (b, k) u) := fun k₁ k₂ h =>
      hz_same b k₁ k₂ u hu h
    have hS_card : S.card = n := by
      dsimp [S]; rw [Finset.card_image_of_injective _ hS_inj, Finset.card_fin]
    have hS_sub : S.val ≤ p.roots := by
      rw [Multiset.le_iff_count]
      intro w
      by_cases hw : w ∈ S
      · simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hw
        obtain ⟨k, rfl⟩ := hw
        have hw_root : p.IsRoot (z (b, k) u) := by
          simp only [IsRoot, p, eval_sub, eval_C]
          rw [hz_eval (b, k) u hu_icc, sub_self]
        have hw_mem : z (b, k) u ∈ p.roots := (mem_roots hp_mon.ne_zero).mpr hw_root
        have hcnt1 : S.val.count (z (b, k) u) = 1 := Multiset.count_eq_one_of_mem S.nodup (Finset.mem_val.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩))
        have hcnt2 : 1 ≤ p.roots.count (z (b, k) u) := Multiset.count_pos.mpr hw_mem
        omega
      · have hcnt0 : S.val.count w = 0 := Multiset.count_eq_zero.mpr hw
        omega
    symm
    exact Multiset.eq_of_le_of_card_le hS_sub (by rw [Finset.card_val, hS_card, hp_card])
  refine
    { z := z
      cont := by rintro ⟨_ | _, k⟩ <;> [exact hfp.1 k; exact htp.1 k]
      analytic := by rintro ⟨_ | _, k⟩ <;> [exact hfp.2.1 k; exact htp.2.1 k]
      eval_eq := hz_eval
      hasDeriv := by rintro ⟨_ | _, k⟩ u hu <;> [exact hfp.2.2.2.1 k u hu; exact htp.2.2.2.1 k u hu]
      disjoint := hz_disj
      inj_k := hz_same
      roots_eq := hroots
      preimage_iff := fun b u hu w => by
        let p : ℂ[X] := Q - C (curvGamma τ b u)
        have hp_mon : p.Monic := by
          have hdegC : (C (curvGamma τ b u)).degree < Q.degree := by
            rw [degree_eq_natDegree hQm.ne_zero, hQd]
            exact degree_C_le.trans_lt (by exact_mod_cast (by omega : 0 < n))
          exact hQm.sub_of_left hdegC
        have hr_mem : Q.eval w = curvGamma τ b u ↔ w ∈ p.roots := by
          rw [mem_roots hp_mon.ne_zero]
          simp [IsRoot, p, sub_eq_zero]
        rw [hr_mem, hroots b u hu]
        simp only [Finset.mem_val, Finset.mem_image, Finset.mem_univ, true_and]
        exact exists_congr fun _ => eq_comm }

private lemma curvBranch_deriv_ne_zero {n : ℕ} {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 1000)
    {Q : ℂ[X]} (bQ : CurvBranchData n τ Q)
    (hQcv : ∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1)
    (j : Bool × Fin n) {u : ℝ} (hu : u ∈ Icc (-1 / 8 : ℝ) (1 / 2)) :
    Q.derivative.eval (bQ.z j u) ≠ 0 := by
  apply poly_deriv_ne_zero_of_one_lt hQcv
  rw [bQ.eval_eq j u hu]
  exact one_lt_norm_curvGamma hτ0 hτ1 j.1 ⟨by linarith [hu.1], hu.2⟩

private lemma one_curv_crofton_eval {n : ℕ} {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 1000)
    {Q : ℂ[X]} (hQcv : ∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1)
    (bQ : CurvBranchData n τ Q) (j : Bool × Fin n)
    {θ : ℝ} (hθ_ne : (curvBranchDeriv bQ j (1 / 4) * Complex.exp (-(θ : ℂ) * Complex.I)).im ≠ 0) :
    let f : ℝ → ℝ := fun u => (bQ.z j u * Complex.exp (-(θ : ℂ) * Complex.I)).im
    let f' : ℝ → ℝ := fun u => (curvBranchDeriv bQ j u * Complex.exp (-(θ : ℂ) * Complex.I)).im
    (∀ h : ℝ, {u ∈ Ioo (0 : ℝ) (1 / 3) | f u = h}.Finite) ∧
      Integrable (fun h : ℝ => (({u ∈ Ioo (0 : ℝ) (1 / 3) | f u = h}).ncard : ℝ)) ∧
      ∫ h : ℝ, (({u ∈ Ioo (0 : ℝ) (1 / 3) | f u = h}).ncard : ℝ) =
        ∫ u in Ioo (0 : ℝ) (1 / 3), |f' u| := by
  intro f f'
  have hf_cont : ContinuousOn f (Icc 0 (1 / 3)) :=
    Complex.continuous_im.continuousOn.comp
      (((bQ.cont j).mono fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩).mul continuousOn_const)
      (mapsTo_univ _ _)
  have hf'_an : AnalyticOnNhd ℝ f' (Ioo (-1 / 8) (1 / 2)) := by
    intro u hu
    have ha_z : AnalyticAt ℝ (bQ.z j) u := bQ.analytic j u hu
    have ha_Qd : AnalyticAt ℝ (fun w => Q.derivative.eval w) (bQ.z j u) :=
      (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) Q.derivative (bQ.z j u) trivial).restrictScalars (𝕜 := ℝ)
    have hne0 : Q.derivative.eval (bQ.z j u) ≠ 0 :=
      curvBranch_deriv_ne_zero hτ0 hτ1 bQ hQcv j (Ioo_subset_Icc_self hu)
    have ha_inv : AnalyticAt ℝ (fun t => (Q.derivative.eval (bQ.z j t))⁻¹) u := (ha_Qd.comp ha_z).inv hne0
    have ha_g' : AnalyticAt ℝ (curvGammaDeriv τ j.1) u := by
      unfold curvGammaDeriv
      exact analyticAt_const.div (((Complex.ofRealCLM.analyticAt u).sub analyticAt_const).pow 2)
        (pow_ne_zero 2 (curvGamma_denom_ne_zero hτ0 j.1 u))
    have ha_br : AnalyticAt ℝ (fun t => curvBranchDeriv bQ j t * Complex.exp (-(θ : ℂ) * Complex.I)) u := by
      have heq : (fun t => curvBranchDeriv bQ j t * Complex.exp (-(θ : ℂ) * Complex.I)) =
          fun t => (curvGammaDeriv τ j.1 t * (Q.derivative.eval (bQ.z j t))⁻¹) *
            Complex.exp (-(θ : ℂ) * Complex.I) := by
        ext t; dsimp [curvBranchDeriv]; rw [div_eq_mul_inv]
      rw [heq]
      exact (ha_g'.mul ha_inv).mul analyticAt_const
    exact (Complex.imCLM.analyticAt _).comp ha_br
  have hf'_cont : ContinuousOn f' (Icc 0 (1 / 3)) := fun u hu =>
    (hf'_an u ⟨by linarith [hu.1], by linarith [hu.2]⟩).continuousAt.continuousWithinAt
  have hf_deriv : ∀ u ∈ Ioo (0 : ℝ) (1 / 3), HasDerivAt f (f' u) u := by
    intro u hu
    have hd1 : HasDerivAt (fun t => bQ.z j t * Complex.exp (-(θ : ℂ) * Complex.I))
        (curvBranchDeriv bQ j u * Complex.exp (-(θ : ℂ) * Complex.I)) u :=
      (bQ.hasDeriv j u ⟨by linarith [hu.1], by linarith [hu.2]⟩).mul_const _
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hd1
  have hfin_zeros : {u ∈ Ioo (0 : ℝ) (1 / 3) | f' u = 0}.Finite := by
    by_contra hinf
    have hinf' : Set.Infinite {u ∈ Ioo (0 : ℝ) (1 / 3) | f' u = 0} := hinf
    have hsubK : {u ∈ Ioo (0 : ℝ) (1 / 3) | f' u = 0} ⊆ Icc 0 (1 / 3) :=
      fun _ hu => Ioo_subset_Icc_self hu.1
    obtain ⟨u₀, hu₀_icc, hu₀_acc⟩ := hinf'.exists_accPt_of_subset_isCompact isCompact_Icc hsubK
    rw [accPt_iff_frequently_nhdsNE] at hu₀_acc
    have hfreq : ∃ᶠ u in 𝓝[≠] u₀, f' u = 0 := hu₀_acc.mono fun _ hu => hu.2
    have hpre : IsPreconnected (Ioo (-1 / 8 : ℝ) (1 / 2)) := isPreconnected_Ioo
    have heq0 := hf'_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
      hpre ⟨by linarith [hu₀_icc.1], by linarith [hu₀_icc.2]⟩ hfreq
    exact hθ_ne (heq0 (by norm_num : (1 / 4 : ℝ) ∈ Ioo (-1 / 8 : ℝ) (1 / 2)))
  have hres := integral_ncard_finite_zeros _ (by norm_num : (0 : ℝ) ≤ 1 / 3)
    hf_cont hf_deriv hf'_cont hfin_zeros le_rfl
  have hioc_ioo : (fun h : ℝ => (({u ∈ Ioo (0 : ℝ) (1 / 3) | f u = h}).ncard : ℝ)) =ᵐ[volume]
      (fun h : ℝ => (({u ∈ Ioc (0 : ℝ) (1 / 3) | f u = h}).ncard : ℝ)) := by
    have hsub : {h : ℝ | (({u ∈ Ioo (0 : ℝ) (1 / 3) | f u = h}).ncard : ℝ) ≠
        (({u ∈ Ioc (0 : ℝ) (1 / 3) | f u = h}).ncard : ℝ)} ⊆ {f (1 / 3)} := by
      intro h hne
      by_contra hnot
      have heq : {u ∈ Ioo (0 : ℝ) (1 / 3) | f u = h} = {u ∈ Ioc (0 : ℝ) (1 / 3) | f u = h} := by
        ext u; simp only [mem_setOf_eq, mem_Ioo, mem_Ioc]; constructor
        · rintro ⟨⟨h1, h2⟩, hfu⟩; exact ⟨⟨h1, h2.le⟩, hfu⟩
        · rintro ⟨⟨h1, h2⟩, hfu⟩
          refine ⟨⟨h1, lt_of_le_of_ne h2 ?_⟩, hfu⟩
          rintro rfl; exact hnot (Set.mem_singleton_iff.mpr hfu.symm)
      exact hne (by rw [heq])
    exact eventuallyEq_iff_exists_mem.mpr ⟨({f (1 / 3)} : Set ℝ)ᶜ, mem_ae_iff.mpr (by simp),
      fun h hh => by by_contra hne; exact hh (hsub hne)⟩
  refine ⟨fun h => (hres.2.2 h).subset fun u hu => ⟨⟨hu.1.1, hu.1.2.le⟩, hu.2⟩,
    hres.1.congr hioc_ioo.symm, (integral_congr_ae hioc_ioo).trans hres.2.1⟩

private lemma N_Mb_Jr_eq_sum_branches {n : ℕ} {τ : ℝ} (hτ0 : 0 < τ) {Q : ℂ[X]}
    (bQ : CurvBranchData n τ Q) (θ h : ℝ)
    (hfin : ∀ j : Bool × Fin n,
      {u ∈ Ioo (0 : ℝ) (1 / 3) | (bQ.z j u * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}.Finite) :
    N_count Q (Mb τ '' Jr) θ h = ∑ j : Bool × Fin n,
      (({u ∈ Ioo (0 : ℝ) (1 / 3) | (bQ.z j u * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard : ℝ) := by
  let arm_x : (Bool × Fin n) → Set ℝ := fun j =>
    (fun u => (bQ.z j u * Complex.exp (-(θ : ℂ) * Complex.I)).re) ''
      {u ∈ Ioo (0 : ℝ) (1 / 3) | (bQ.z j u * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}
  have hset_eq : {x : ℝ | Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈
        Mb τ '' Jr} =
      ⋃ j ∈ (Finset.univ : Finset (Bool × Fin n)), arm_x j := by
    ext x
    simp only [mem_setOf_eq, Finset.mem_univ, Set.mem_iUnion, exists_prop, true_and, arm_x, mem_image]
    constructor
    · intro hx
      change Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ Mb τ '' Jr at hx
      rw [mem_Mb_Jr_iff hτ0] at hx
      obtain ⟨b, u, hu, hw_eq⟩ := hx
      obtain ⟨k, hk⟩ := (bQ.preimage_iff b u (Ioo_subset_Icc_self hu) _).mp hw_eq
      have hmul : bQ.z (b, k) u * Complex.exp (-(θ : ℂ) * Complex.I) = (x : ℂ) + (h : ℂ) * Complex.I := by
        rw [← hk, mul_comm (Complex.exp ((θ : ℂ) * Complex.I)), mul_assoc, ← Complex.exp_add]
        simp [add_comm]
      exact ⟨(b, k), u, ⟨hu, by rw [hmul]; simp⟩, by rw [hmul]; simp⟩
    · rintro ⟨j, u, ⟨hu, him⟩, hre⟩
      have hrot : bQ.z j u * Complex.exp (-(θ : ℂ) * Complex.I) = (x : ℂ) + (h : ℂ) * Complex.I :=
        Complex.ext (hre.trans (by simp)) (him.trans (by simp))
      have hz_eq : Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) = bQ.z j u := by
        rw [← hrot, mul_left_comm, ← Complex.exp_add]; simp
      rw [hz_eq, bQ.eval_eq j u ⟨by linarith [hu.1], by linarith [hu.2]⟩]
      exact (mem_Mb_Jr_iff hτ0 _).mpr ⟨j.1, u, hu, rfl⟩
  have hdisj : Pairwise fun j₁ j₂ => Disjoint (arm_x j₁) (arm_x j₂) := by
    intro j₁ j₂ hj
    rw [Set.disjoint_left]
    rintro x ⟨u₁, ⟨hu₁, him₁⟩, hre₁⟩ ⟨u₂, ⟨hu₂, him₂⟩, hre₂⟩
    have hrot1 : bQ.z j₁ u₁ * Complex.exp (-(θ : ℂ) * Complex.I) = (x : ℂ) + (h : ℂ) * Complex.I :=
      Complex.ext (hre₁.trans (by simp)) (him₁.trans (by simp))
    have hrot2 : bQ.z j₂ u₂ * Complex.exp (-(θ : ℂ) * Complex.I) = (x : ℂ) + (h : ℂ) * Complex.I :=
      Complex.ext (hre₂.trans (by simp)) (him₂.trans (by simp))
    have hz_eq : bQ.z j₁ u₁ = bQ.z j₂ u₂ :=
      mul_right_cancel₀ (Complex.exp_ne_zero _) (hrot1.trans hrot2.symm)
    exact hj (bQ.disjoint j₁ j₂ u₁ hu₁ u₂ hu₂ hz_eq).1
  have hcard_arm : ∀ j : Bool × Fin n,
      (arm_x j).ncard = ({u ∈ Ioo (0 : ℝ) (1 / 3) |
        (bQ.z j u * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard := by
    intro j
    refine Set.ncard_image_of_injOn ?_
    rintro u₁ ⟨hu₁, him₁⟩ u₂ ⟨hu₂, him₂⟩ hre
    have hrot : bQ.z j u₁ * Complex.exp (-(θ : ℂ) * Complex.I) =
        bQ.z j u₂ * Complex.exp (-(θ : ℂ) * Complex.I) :=
      Complex.ext hre (him₁.trans him₂.symm)
    exact (bQ.disjoint j j u₁ hu₁ u₂ hu₂ (mul_right_cancel₀ (Complex.exp_ne_zero _) hrot)).2
  have hfin_arm : ∀ j ∈ (Finset.univ : Finset (Bool × Fin n)), (arm_x j).Finite :=
    fun j _ => (hfin j).image _
  dsimp [N_count]
  rw [hset_eq, ncard_iUnion_finset _ arm_x hdisj hfin_arm]
  push_cast
  exact Finset.sum_congr rfl fun j _ => by rw [hcard_arm j]

private lemma change_of_var_u_rho {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 1000)
    (F : ℝ → ℝ) (hF_cont : ContinuousOn F (Icc 0 (1 / 3))) :
    let s : ℝ := 3 / Real.sqrt (1 + 9 * τ ^ 2)
    let g : ℝ → ℝ := fun ρ => Real.sqrt (1 - τ ^ 2 * ρ ^ 2) / ρ
    IntegrableOn (fun ρ : ℝ => F (g ρ) / (ρ ^ 2 * Real.sqrt (1 - τ ^ 2 * ρ ^ 2))) (Ioo s τ⁻¹) ∧
      ∫ u in Ioo (0 : ℝ) (1 / 3), F u =
        ∫ ρ in Ioo s τ⁻¹, F (g ρ) / (ρ ^ 2 * Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) := by
  intro s g
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hs_lt : s < τ⁻¹ := by
    have hsq : s ^ 2 < τ⁻¹ ^ 2 := by
      dsimp [s]
      rw [div_pow, Real.sq_sqrt (by positivity), inv_pow, ← one_div (τ ^ 2),
        div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h1 := Real.sqrt_lt_sqrt (sq_nonneg s) hsq
    rwa [Real.sqrt_sq hs_pos.le, Real.sqrt_sq (inv_pos.mpr hτ0).le] at h1
  have h1_sub_pos : ∀ ρ ∈ Ioo s τ⁻¹, 0 < 1 - τ ^ 2 * ρ ^ 2 := by
    intro ρ hρ
    have hρ_pos : 0 < ρ := hs_pos.trans hρ.1
    have hτρ : τ * ρ < 1 := by
      calc τ * ρ < τ * τ⁻¹ := mul_lt_mul_of_pos_left hρ.2 hτ0
        _ = 1 := mul_inv_cancel₀ hτ0.ne'
    nlinarith [mul_pos hτ0 hρ_pos]
  have himg : g '' Ioo s τ⁻¹ = Ioo (0 : ℝ) (1 / 3) := by
    ext u; constructor
    · rintro ⟨ρ, hρ, rfl⟩
      have hρ_pos : 0 < ρ := hs_pos.trans hρ.1
      have hsub := h1_sub_pos ρ hρ
      refine ⟨div_pos (Real.sqrt_pos.mpr hsub) hρ_pos, ?_⟩
      have hsq_lt : (g ρ) ^ 2 < (1 / 3 : ℝ) ^ 2 := by
        dsimp [g]
        rw [div_pow, Real.sq_sqrt hsub.le]
        have hs2 : s ^ 2 < ρ ^ 2 := pow_lt_pow_left₀ hρ.1 hs_pos.le (by norm_num)
        have hs_eq : s ^ 2 = 9 / (1 + 9 * τ ^ 2) := by
          dsimp [s]; rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
        have hlt_inv : 1 / ρ ^ 2 < 1 / s ^ 2 :=
          one_div_lt_one_div_of_lt (sq_pos_of_pos hs_pos) hs2
        have h1_s2 : 1 / s ^ 2 = 1 / 9 + τ ^ 2 := by
          rw [hs_eq, one_div_div]; ring
        rw [h1_s2] at hlt_inv
        have heq : (1 - τ ^ 2 * ρ ^ 2) / ρ ^ 2 = 1 / ρ ^ 2 - τ ^ 2 := by
          field_simp [hρ_pos.ne']
        linarith [show (1 / 3 : ℝ) ^ 2 = 1 / 9 by norm_num]
      have h1 := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
      rwa [Real.sqrt_sq (div_pos (Real.sqrt_pos.mpr hsub) hρ_pos).le,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)] at h1
    · intro hu
      let D : ℝ := u ^ 2 + τ ^ 2
      have hD_pos : 0 < D := by positivity
      let ρ : ℝ := 1 / Real.sqrt D
      have hρ_pos : 0 < ρ := by positivity
      have hD_lo : τ ^ 2 < D := by dsimp [D]; nlinarith [sq_pos_of_pos hu.1]
      have hD_hi : D < 1 / 9 + τ ^ 2 := by
        dsimp [D]; nlinarith [hu.1, hu.2]
      have hs2_inv : 1 / s ^ 2 = 1 / 9 + τ ^ 2 := by
        dsimp [s]; rw [div_pow, Real.sq_sqrt (by positivity), one_div_div]; ring
      have hρ2_eq : ρ ^ 2 = 1 / D := by
        dsimp [ρ]; rw [div_pow, one_pow, Real.sq_sqrt hD_pos.le]
      have hρ2_lo : s ^ 2 < ρ ^ 2 := by
        have h1 : D < 1 / s ^ 2 := by rwa [hs2_inv]
        rw [hρ2_eq, lt_div_iff₀ hD_pos]
        rw [lt_div_iff₀ (sq_pos_of_pos hs_pos)] at h1
        linarith
      have hρ2_hi : ρ ^ 2 < τ⁻¹ ^ 2 := by
        rw [hρ2_eq, inv_pow, ← one_div (τ ^ 2)]
        exact one_div_lt_one_div_of_lt (sq_pos_of_pos hτ0) hD_lo
      have hρ_s : s < ρ := by
        have h := Real.sqrt_lt_sqrt (sq_nonneg s) hρ2_lo
        rwa [Real.sqrt_sq hs_pos.le, Real.sqrt_sq hρ_pos.le] at h
      have hρ_τ : ρ < τ⁻¹ := by
        have h := Real.sqrt_lt_sqrt (sq_nonneg ρ) hρ2_hi
        rwa [Real.sqrt_sq hρ_pos.le, Real.sqrt_sq (inv_pos.mpr hτ0).le] at h
      refine ⟨ρ, ⟨hρ_s, hρ_τ⟩, ?_⟩
      dsimp [g, ρ]
      have h1_sub : 1 - τ ^ 2 * (1 / Real.sqrt D) ^ 2 = u ^ 2 / D := by
        rw [div_pow, one_pow, Real.sq_sqrt hD_pos.le]
        dsimp [D]
        field_simp [hD_pos.ne']
        ring
      rw [h1_sub, Real.sqrt_div (sq_nonneg u), Real.sqrt_sq hu.1.le]
      have hsqD : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
      field_simp [hsqD]
  have hg_anti : StrictAntiOn g (Ioo s τ⁻¹) := by
    intro ρ₁ hρ₁ ρ₂ hρ₂ h12
    have hρ₁_pos : 0 < ρ₁ := hs_pos.trans hρ₁.1
    have hρ₂_pos : 0 < ρ₂ := hs_pos.trans hρ₂.1
    have hsub1 : 0 < 1 - τ ^ 2 * ρ₁ ^ 2 := h1_sub_pos ρ₁ hρ₁
    have hsub2 : 0 < 1 - τ ^ 2 * ρ₂ ^ 2 := h1_sub_pos ρ₂ hρ₂
    have hsq_lt : Real.sqrt (1 - τ ^ 2 * ρ₂ ^ 2) < Real.sqrt (1 - τ ^ 2 * ρ₁ ^ 2) := by
      refine Real.sqrt_lt_sqrt hsub2.le ?_
      have : ρ₁ ^ 2 < ρ₂ ^ 2 := pow_lt_pow_left₀ h12 hρ₁_pos.le (by norm_num)
      nlinarith [sq_pos_of_pos hτ0]
    have hinv_lt : ρ₂⁻¹ < ρ₁⁻¹ := inv_strictAnti₀ hρ₁_pos h12
    dsimp [g]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul hsq_lt hinv_lt.le (inv_pos.mpr hρ₂_pos) (Real.sqrt_nonneg _)
  have hg_deriv : ∀ ρ ∈ Ioo s τ⁻¹,
      HasDerivWithinAt g (-1 / (ρ ^ 2 * Real.sqrt (1 - τ ^ 2 * ρ ^ 2))) (Ioo s τ⁻¹) ρ := by
    intro ρ hρ
    have hρ_pos : 0 < ρ := hs_pos.trans hρ.1
    have hsub : 0 < 1 - τ ^ 2 * ρ ^ 2 := h1_sub_pos ρ hρ
    have hsq_ne : Real.sqrt (1 - τ ^ 2 * ρ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsub).ne'
    have hd_inner : HasDerivAt (fun x : ℝ => 1 - τ ^ 2 * x ^ 2) (-(τ ^ 2 * (2 * ρ))) ρ := by
      have h1 := ((hasDerivAt_pow 2 ρ).const_mul (τ ^ 2)).const_sub (1 : ℝ)
      simpa using h1
    have hd_sqrt : HasDerivAt (fun x : ℝ => Real.sqrt (1 - τ ^ 2 * x ^ 2))
        (-(τ ^ 2 * (2 * ρ)) / (2 * Real.sqrt (1 - τ ^ 2 * ρ ^ 2))) ρ :=
      hd_inner.sqrt hsub.ne'
    have hd_div := hd_sqrt.div (hasDerivAt_id ρ) hρ_pos.ne'
    refine hd_div.hasDerivWithinAt.congr_deriv ?_
    dsimp only [id]
    field_simp [hρ_pos.ne', hsq_ne]
    rw [Real.sq_sqrt hsub.le]
    ring
  have hF_int : IntegrableOn F (Ioo (0 : ℝ) (1 / 3)) :=
    hF_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hcov_int : IntegrableOn (fun ρ : ℝ => |-1 / (ρ ^ 2 * Real.sqrt (1 - τ ^ 2 * ρ ^ 2))| • F (g ρ))
      (Ioo s τ⁻¹) :=
    (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      hg_deriv hg_anti.injOn F).mp (himg ▸ hF_int)
  have hcov_eq := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    hg_deriv hg_anti.injOn F
  rw [himg] at hcov_eq
  have heq_fn : EqOn (fun ρ : ℝ => |-1 / (ρ ^ 2 * Real.sqrt (1 - τ ^ 2 * ρ ^ 2))| • F (g ρ))
      (fun ρ : ℝ => F (g ρ) / (ρ ^ 2 * Real.sqrt (1 - τ ^ 2 * ρ ^ 2))) (Ioo s τ⁻¹) := by
    intro ρ hρ
    have hρ_pos : 0 < ρ := hs_pos.trans hρ.1
    have hsq_pos : 0 < Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := Real.sqrt_pos.mpr (h1_sub_pos ρ hρ)
    dsimp only
    rw [smul_eq_mul, abs_div, abs_neg, abs_one, abs_of_pos (mul_pos (sq_pos_of_pos hρ_pos) hsq_pos)]
    ring
  refine ⟨hcov_int.congr_fun heq_fn measurableSet_Ioo, ?_⟩
  rw [hcov_eq]
  exact setIntegral_congr_fun measurableSet_Ioo heq_fn

private lemma curvGamma_at_g {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 1000)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (3 / Real.sqrt (1 + 9 * τ ^ 2)) τ⁻¹) :
    let u := Real.sqrt (1 - τ ^ 2 * ρ ^ 2) / ρ
    u ^ 2 + τ ^ 2 = ρ⁻¹ ^ 2 ∧
      curvGamma τ false u = (ρ : ℂ) * Complex.exp (Complex.I * (Real.arcsin (τ * ρ) : ℂ)) ∧
      curvGamma τ true u =
        (ρ : ℂ) * Complex.exp (Complex.I * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ)) := by
  intro u
  have hs_pos : 0 < 3 / Real.sqrt (1 + 9 * τ ^ 2) := by positivity
  have hρ_pos : 0 < ρ := hs_pos.trans hρ.1
  have hτρ_pos : 0 < τ * ρ := mul_pos hτ0 hρ_pos
  have hτρ_lt1 : τ * ρ < 1 := by
    calc τ * ρ < τ * τ⁻¹ := mul_lt_mul_of_pos_left hρ.2 hτ0
      _ = 1 := mul_inv_cancel₀ hτ0.ne'
  have hsub_pos : 0 < 1 - τ ^ 2 * ρ ^ 2 := by nlinarith
  have hu2 : u ^ 2 + τ ^ 2 = ρ⁻¹ ^ 2 := by
    dsimp [u]
    rw [div_pow, Real.sq_sqrt hsub_pos.le]
    field_simp [hρ_pos.ne']
    ring
  have hsin : Real.sin (Real.arcsin (τ * ρ)) = τ * ρ :=
    Real.sin_arcsin (by linarith) hτρ_lt1.le
  have hcos : Real.cos (Real.arcsin (τ * ρ)) = Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := by
    rw [Real.cos_arcsin]; congr 1; ring
  have hexp_pos : Complex.exp (Complex.I * (Real.arcsin (τ * ρ) : ℂ)) =
      (Real.sqrt (1 - τ ^ 2 * ρ ^ 2) : ℂ) + Complex.I * ((τ * ρ : ℝ) : ℂ) := by
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I, hcos, hsin]
    ring
  have hexp_neg : Complex.exp (Complex.I * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ)) =
      -(Real.sqrt (1 - τ ^ 2 * ρ ^ 2) : ℂ) + Complex.I * ((τ * ρ : ℝ) : ℂ) := by
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I, Real.cos_pi_sub, Real.sin_pi_sub, hcos, hsin]
    push_cast; ring
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_pos.ne'
  refine ⟨hu2, ?_, ?_⟩
  · dsimp [curvGamma, arm_σ]
    simp only [Bool.false_eq_true, ↓reduceIte, Complex.ofReal_one, mul_one]
    rw [hexp_pos]
    have hmul : ((u : ℂ) - Complex.I * (τ : ℂ)) *
        ((ρ : ℂ) * ((Real.sqrt (1 - τ ^ 2 * ρ ^ 2) : ℂ) + Complex.I * ((τ * ρ : ℝ) : ℂ))) = 1 := by
      dsimp [u]
      have hsq : ((Real.sqrt (1 - τ ^ 2 * ρ ^ 2) : ℝ) : ℂ) ^ 2 = (1 - τ ^ 2 * ρ ^ 2 : ℝ) := by
        exact_mod_cast Real.sq_sqrt hsub_pos.le
      calc (((Real.sqrt (1 - τ ^ 2 * ρ ^ 2) / ρ : ℝ) : ℂ) - Complex.I * (τ : ℂ)) *
            ((ρ : ℂ) * ((Real.sqrt (1 - τ ^ 2 * ρ ^ 2) : ℂ) + Complex.I * ((τ * ρ : ℝ) : ℂ)))
          = ((Real.sqrt (1 - τ ^ 2 * ρ ^ 2) : ℂ) ^ 2 + ((τ : ℂ) * (ρ : ℂ)) ^ 2) := by
            push_cast; field_simp [hρc]; ring_nf; rw [Complex.I_sq]; ring
        _ = ((1 - τ ^ 2 * ρ ^ 2 : ℝ) : ℂ) + ((τ ^ 2 * ρ ^ 2 : ℝ) : ℂ) := by
            rw [hsq]; push_cast; ring
        _ = 1 := by push_cast; ring
    exact div_eq_of_eq_mul (by simpa [arm_σ] using curvGamma_denom_ne_zero hτ0 false u)
      (by rw [mul_comm]; exact hmul.symm)
  · dsimp [curvGamma, arm_σ]
    simp only [↓reduceIte, Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one, sub_neg_eq_add]
    rw [hexp_neg]
    have hmul : ((u : ℂ) + Complex.I * (τ : ℂ)) *
        ((ρ : ℂ) * (-(Real.sqrt (1 - τ ^ 2 * ρ ^ 2) : ℂ) + Complex.I * ((τ * ρ : ℝ) : ℂ))) = -1 := by
      dsimp [u]
      have hsq : ((Real.sqrt (1 - τ ^ 2 * ρ ^ 2) : ℝ) : ℂ) ^ 2 = (1 - τ ^ 2 * ρ ^ 2 : ℝ) := by
        exact_mod_cast Real.sq_sqrt hsub_pos.le
      calc (((Real.sqrt (1 - τ ^ 2 * ρ ^ 2) / ρ : ℝ) : ℂ) + Complex.I * (τ : ℂ)) *
            ((ρ : ℂ) * (-(Real.sqrt (1 - τ ^ 2 * ρ ^ 2) : ℂ) + Complex.I * ((τ * ρ : ℝ) : ℂ)))
          = -((Real.sqrt (1 - τ ^ 2 * ρ ^ 2) : ℂ) ^ 2 + ((τ : ℂ) * (ρ : ℂ)) ^ 2) := by
            push_cast; field_simp [hρc]; ring_nf; rw [Complex.I_sq]; ring
        _ = -(((1 - τ ^ 2 * ρ ^ 2 : ℝ) : ℂ) + ((τ ^ 2 * ρ ^ 2 : ℝ) : ℂ)) := by
            rw [hsq]; push_cast; ring
        _ = -1 := by push_cast; ring
    exact div_eq_of_eq_mul (by simpa [arm_σ] using curvGamma_denom_ne_zero hτ0 true u)
      (by rw [mul_comm]; exact hmul.symm)

private lemma curved_arm_crofton {n : ℕ} (hn : 6 ≤ n) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 1000)
    {Q : ℂ[X]} (hQm : Q.Monic) (hQd : Q.natDegree = n)
    (hQcv : ∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1) :
    let s : ℝ := 3 / Real.sqrt (1 + 9 * τ ^ 2)
    (∀ᵐ θ ∂(volume.restrict (Ioo (0 : ℝ) Real.pi)), Integrable (fun h : ℝ => N_count Q (Mb τ '' Jr) θ h)) ∧
      IntegrableOn (fun θ : ℝ => ∫ h : ℝ, N_count Q (Mb τ '' Jr) θ h) (Ioo (0 : ℝ) Real.pi) ∧
      IntegrableOn (fun ρ : ℝ =>
        (polyS Q ((ρ : ℂ) * Complex.exp (Complex.I * (Real.arcsin (τ * ρ) : ℂ))) +
         polyS Q ((ρ : ℂ) * Complex.exp (Complex.I * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ)))) /
          Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) (Ioo s τ⁻¹) ∧
      (1 / 2 : ℝ) * ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, N_count Q (Mb τ '' Jr) θ h =
        ∫ ρ in Ioo s τ⁻¹,
          (polyS Q ((ρ : ℂ) * Complex.exp (Complex.I * (Real.arcsin (τ * ρ) : ℂ))) +
           polyS Q ((ρ : ℂ) * Complex.exp (Complex.I * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ)))) /
            Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := by
  intro s
  let bQ := mkCurvBranchData hn hτ0 hτ1 hQm hQd hQcv
  let badθ : Set ℝ := {θ ∈ Ioo (0 : ℝ) Real.pi |
    ∃ j : Bool × Fin n, (curvBranchDeriv bQ j (1 / 4) * Complex.exp (-(θ : ℂ) * Complex.I)).im = 0}
  have hbadθ_fin : badθ.Finite := by
    have hsub : badθ ⊆ ⋃ j : Bool × Fin n,
        {θ ∈ Ioo (0 : ℝ) Real.pi |
          (curvBranchDeriv bQ j (1 / 4) * Complex.exp (-(θ : ℂ) * Complex.I)).im = 0} := by
      rintro θ ⟨hθ, j, hj⟩; exact Set.mem_iUnion.mpr ⟨j, hθ, hj⟩
    refine Set.Finite.subset (Set.finite_iUnion fun j => ?_) hsub
    let w := curvBranchDeriv bQ j (1 / 4)
    have hw_ne : w ≠ 0 := by
      dsimp [w, curvBranchDeriv]
      refine div_ne_zero ?_ (curvBranch_deriv_ne_zero hτ0 hτ1 bQ hQcv j (by norm_num))
      dsimp [curvGammaDeriv]
      exact div_ne_zero (neg_ne_zero.mpr (arm_σ_ne_zero j.1))
        (pow_ne_zero 2 (curvGamma_denom_ne_zero hτ0 j.1 (1 / 4)))
    have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    let lo : ℤ := Int.floor (Complex.arg w / Real.pi - 1)
    let hi : ℤ := Int.ceil (Complex.arg w / Real.pi)
    refine (Finset.finite_toSet ((Finset.Icc lo hi).image
      fun k : ℤ => Complex.arg w - (k : ℝ) * Real.pi)).subset ?_
    rintro θ ⟨hθ, him⟩
    have him' : ‖w‖ * Real.sin (Complex.arg w - θ) = 0 := by
      have h0 : (w * Complex.exp (-(θ : ℂ) * Complex.I)).im =
          ‖w‖ * Real.sin (Complex.arg w - θ) := by
        conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
        rw [mul_assoc, ← Complex.exp_add,
          show (Complex.arg w : ℂ) * Complex.I + -(θ : ℂ) * Complex.I =
            ((Complex.arg w - θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.exp_ofReal_mul_I_im]
      rwa [h0] at him
    have hsin : Real.sin (Complex.arg w - θ) = 0 := (mul_eq_zero.mp him').resolve_left hw_norm_pos.ne'
    rw [Real.sin_eq_zero_iff] at hsin
    obtain ⟨k, hk⟩ := hsin
    have hθ_eq : θ = Complex.arg w - (k : ℝ) * Real.pi := by linarith
    have hk_lo : lo ≤ k := by
      have hdiv : Complex.arg w / Real.pi - 1 < (k : ℝ) := by
        rw [sub_lt_iff_lt_add, div_lt_iff₀ Real.pi_pos]; linarith [hθ.2]
      have hfl : (lo : ℝ) ≤ Complex.arg w / Real.pi - 1 := Int.floor_le (Complex.arg w / Real.pi - 1)
      have hlt : ((lo : ℤ) : ℝ) < ((k + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact Int.le_of_lt_add_one (Int.cast_lt.mp hlt)
    have hk_hi : k ≤ hi := by
      have hdiv : (k : ℝ) < Complex.arg w / Real.pi := by
        rw [lt_div_iff₀ Real.pi_pos]; linarith [hθ.1]
      exact Int.le_ceil_iff.mpr (by linarith : (k : ℝ) - 1 < Complex.arg w / Real.pi)
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_Icc]
    exact ⟨k, ⟨hk_lo, hk_hi⟩, hθ_eq.symm⟩
  have hθ_ae : ∀ᵐ θ ∂(volume.restrict (Ioo (0 : ℝ) Real.pi)), θ ∈ Ioo (0 : ℝ) Real.pi \ badθ := by
    have hmem : ∀ᵐ θ ∂(volume.restrict (Ioo (0 : ℝ) Real.pi)), θ ∈ Ioo (0 : ℝ) Real.pi :=
      ae_restrict_mem measurableSet_Ioo
    have hnbad : ∀ᵐ θ ∂(volume.restrict (Ioo (0 : ℝ) Real.pi)), θ ∉ badθ := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine eventually_iff_exists_mem.mpr ⟨badθᶜ, mem_ae_iff.mpr ?_, fun _ h _ => h⟩
      simpa using hbadθ_fin.measure_zero volume
    exact hmem.and hnbad
  let f' : (Bool × Fin n) → ℝ → ℝ → ℝ := fun j θ u =>
    (curvBranchDeriv bQ j u * Complex.exp (-(θ : ℂ) * Complex.I)).im
  have hprod_int : ∀ j : Bool × Fin n,
      Integrable (fun p : ℝ × ℝ => |f' j p.1 p.2|)
        ((volume.restrict (Ioo (0 : ℝ) Real.pi)).prod (volume.restrict (Ioo (0 : ℝ) (1 / 3)))) := by
    intro j
    rw [Measure.prod_restrict]
    have hd_c : ContinuousOn (curvBranchDeriv bQ j) (Icc 0 (1 / 3)) :=
      (continuousOn_const.div
        (((Complex.continuous_ofReal.continuousOn).sub continuousOn_const).pow 2)
        fun u _ => pow_ne_zero 2 (curvGamma_denom_ne_zero hτ0 j.1 u)).div
        (Q.derivative.continuous.continuousOn.comp
          ((bQ.cont j).mono fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩) (mapsTo_univ _ _))
        fun u hu => curvBranch_deriv_ne_zero hτ0 hτ1 bQ hQcv j ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hcont_p : ContinuousOn (fun p : ℝ × ℝ => |f' j p.1 p.2|)
        (Icc (0 : ℝ) Real.pi ×ˢ Icc (0 : ℝ) (1 / 3)) := by
      have hcexp : Continuous (fun θ : ℝ => Complex.exp (-(θ : ℂ) * Complex.I)) :=
        Complex.continuous_exp.comp ((Complex.continuous_ofReal.neg).mul continuous_const)
      have h1 : ContinuousOn (fun p : ℝ × ℝ => f' j p.1 p.2)
          (Icc (0 : ℝ) Real.pi ×ˢ Icc (0 : ℝ) (1 / 3)) :=
        Complex.continuous_im.continuousOn.comp
          ((hd_c.comp continuous_snd.continuousOn fun p hp => hp.2).mul
            (hcexp.comp continuous_fst).continuousOn) (mapsTo_univ _ _)
      exact h1.abs
    exact (hcont_p.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hae_int_h : ∀ᵐ θ ∂(volume.restrict (Ioo (0 : ℝ) Real.pi)),
      Integrable (fun h : ℝ => N_count Q (Mb τ '' Jr) θ h) := by
    filter_upwards [hθ_ae] with θ hθ_diff
    have hθ_ne : ∀ j : Bool × Fin n,
        (curvBranchDeriv bQ j (1 / 4) * Complex.exp (-(θ : ℂ) * Complex.I)).im ≠ 0 :=
      fun j hj => hθ_diff.2 ⟨hθ_diff.1, j, hj⟩
    have hray := fun j => one_curv_crofton_eval hτ0 hτ1 hQcv bQ j (hθ_ne j)
    have hN := fun h : ℝ => N_Mb_Jr_eq_sum_branches hτ0 bQ θ h (fun j => (hray j).1 h)
    rw [show (fun h : ℝ => N_count Q (Mb τ '' Jr) θ h) = fun h => ∑ j : Bool × Fin n,
      (({u ∈ Ioo (0 : ℝ) (1 / 3) |
        (bQ.z j u * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard : ℝ) from funext hN]
    exact MeasureTheory.integrable_finsetSum _ fun j _ => (hray j).2.1
  have hθ_int_eq : (fun θ : ℝ => ∫ h : ℝ, N_count Q (Mb τ '' Jr) θ h)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)]
      fun θ => ∑ j : Bool × Fin n, ∫ u in Ioo (0 : ℝ) (1 / 3), |f' j θ u| := by
    filter_upwards [hθ_ae] with θ hθ_diff
    have hθ_ne : ∀ j : Bool × Fin n,
        (curvBranchDeriv bQ j (1 / 4) * Complex.exp (-(θ : ℂ) * Complex.I)).im ≠ 0 :=
      fun j hj => hθ_diff.2 ⟨hθ_diff.1, j, hj⟩
    have hray := fun j => one_curv_crofton_eval hτ0 hτ1 hQcv bQ j (hθ_ne j)
    have hN := fun h : ℝ => N_Mb_Jr_eq_sum_branches hτ0 bQ θ h (fun j => (hray j).1 h)
    rw [show (fun h : ℝ => N_count Q (Mb τ '' Jr) θ h) = fun h => ∑ j : Bool × Fin n,
      (({u ∈ Ioo (0 : ℝ) (1 / 3) |
        (bQ.z j u * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard : ℝ) from funext hN,
      integral_finset_sum _ fun j _ => (hray j).2.1]
    exact Finset.sum_congr rfl fun j _ => (hray j).2.2
  have hsum_int : ∀ j : Bool × Fin n,
      IntegrableOn (fun θ : ℝ => ∫ u in Ioo (0 : ℝ) (1 / 3), |f' j θ u|) (Ioo (0 : ℝ) Real.pi) :=
    fun j => (hprod_int j).integral_prod_left
  have hint_θ : IntegrableOn (fun θ : ℝ => ∫ h : ℝ, N_count Q (Mb τ '' Jr) θ h)
      (Ioo (0 : ℝ) Real.pi) :=
    (MeasureTheory.integrable_finsetSum _ fun j _ => hsum_int j).congr hθ_int_eq.symm
  have hswap_j : ∀ j : Bool × Fin n,
      (∫ θ in Ioo (0 : ℝ) Real.pi, ∫ u in Ioo (0 : ℝ) (1 / 3), |f' j θ u|) =
        2 * ∫ u in Ioo (0 : ℝ) (1 / 3), ‖curvBranchDeriv bQ j u‖ := by
    intro j
    rw [MeasureTheory.integral_integral_swap (hprod_int j)]
    have hinner : ∀ u ∈ Ioo (0 : ℝ) (1 / 3),
        (∫ θ in Ioo (0 : ℝ) Real.pi, |f' j θ u|) = 2 * ‖curvBranchDeriv bQ j u‖ :=
      fun u _ => integral_abs_rot_im_Ioo (curvBranchDeriv bQ j u)
    rw [setIntegral_congr_fun measurableSet_Ioo hinner, integral_const_mul]
  let F_u : ℝ → ℝ := fun u =>
    (polyS Q (curvGamma τ false u) + polyS Q (curvGamma τ true u)) / (u ^ 2 + τ ^ 2)
  have hF_u_cont : ContinuousOn F_u (Icc 0 (1 / 3)) := by
    have hS_cont : ∀ b : Bool, ContinuousOn (fun u => polyS Q (curvGamma τ b u)) (Icc 0 (1 / 3)) := by
      intro b
      have heq : EqOn (fun u => polyS Q (curvGamma τ b u))
          (fun u => ∑ k : Fin n, ‖Q.derivative.eval (bQ.z (b, k) u)‖⁻¹) (Icc 0 (1 / 3)) := by
        intro u hu
        dsimp [polyS]
        rw [bQ.roots_eq b u hu]
        have hinj : Function.Injective (fun k : Fin n => bQ.z (b, k) u) := fun k₁ k₂ h =>
          bQ.inj_k b k₁ k₂ u hu h
        change (Multiset.map (fun z => ‖Q.derivative.eval z‖⁻¹)
          (Finset.univ.image (fun k : Fin n => bQ.z (b, k) u)).val).sum = _
        rw [← Finset.sum_eq_multiset_sum, Finset.sum_image (fun k₁ _ k₂ _ h => hinj h)]
      refine ContinuousOn.congr ?_ heq
      refine continuousOn_finset_sum Finset.univ fun k _ => ?_
      refine ContinuousOn.inv₀ ?_ fun u hu => norm_ne_zero_iff.mpr
        (curvBranch_deriv_ne_zero hτ0 hτ1 bQ hQcv (b, k) ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      exact (Q.derivative.continuous.continuousOn.comp
        ((bQ.cont (b, k)).mono fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩)
        (mapsTo_univ _ _)).norm
    refine ((hS_cont false).add (hS_cont true)).div ?_ fun u _ => by positivity
    exact (continuous_pow 2).continuousOn.add continuousOn_const
  obtain ⟨hcov_int, hcov_eq⟩ := change_of_var_u_rho hτ0 hτ1 F_u hF_u_cont
  have hFu_match : ∀ u ∈ Ioo (0 : ℝ) (1 / 3),
      (∑ j : Bool × Fin n, ‖curvBranchDeriv bQ j u‖) = F_u u := by
    intro u hu
    have hu_icc : u ∈ Icc (0 : ℝ) (1 / 3) := Ioo_subset_Icc_self hu
    have hS_b : ∀ b : Bool,
        ∑ k : Fin n, ‖curvBranchDeriv bQ (b, k) u‖ = polyS Q (curvGamma τ b u) / (u ^ 2 + τ ^ 2) := by
      intro b
      dsimp [polyS]
      rw [bQ.roots_eq b u hu_icc]
      have hinj : Function.Injective (fun k : Fin n => bQ.z (b, k) u) := fun k₁ k₂ h =>
        ((bQ.disjoint (b, k₁) (b, k₂) u hu u hu h).1 |> congr_arg Prod.snd)
      change ∑ k : Fin n, ‖curvBranchDeriv bQ (b, k) u‖ =
        (Multiset.map (fun z => ‖Q.derivative.eval z‖⁻¹)
          (Finset.univ.image (fun k : Fin n => bQ.z (b, k) u)).val).sum / (u ^ 2 + τ ^ 2)
      rw [← Finset.sum_eq_multiset_sum, Finset.sum_image (fun k₁ _ k₂ _ h => hinj h), Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [curvBranchDeriv]
      rw [norm_div, norm_curvGammaDeriv hτ0 b u]
      ring
    rw [Fintype.sum_prod_type, Fintype.sum_bool, hS_b true, hS_b false]
    dsimp [F_u]; ring
  have hcov_match : EqOn (fun ρ : ℝ => F_u (Real.sqrt (1 - τ ^ 2 * ρ ^ 2) / ρ) /
        (ρ ^ 2 * Real.sqrt (1 - τ ^ 2 * ρ ^ 2)))
      (fun ρ : ℝ =>
        (polyS Q ((ρ : ℂ) * Complex.exp (Complex.I * (Real.arcsin (τ * ρ) : ℂ))) +
         polyS Q ((ρ : ℂ) * Complex.exp (Complex.I * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ)))) /
          Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) (Ioo s τ⁻¹) := by
    intro ρ hρ
    obtain ⟨hu2, hg0, hg1⟩ := curvGamma_at_g hτ0 hτ1 hρ
    have hs_pos : 0 < s := by dsimp [s]; positivity
    have hρ_pos : 0 < ρ := hs_pos.trans hρ.1
    dsimp [F_u]
    rw [hg0, hg1, hu2]
    field_simp [hρ_pos.ne']
  refine ⟨hae_int_h, hint_θ, hcov_int.congr_fun hcov_match measurableSet_Ioo, ?_⟩
  have houter_congr : ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, N_count Q (Mb τ '' Jr) θ h =
      ∫ θ in Ioo (0 : ℝ) Real.pi, ∑ j : Bool × Fin n, ∫ u in Ioo (0 : ℝ) (1 / 3), |f' j θ u| :=
    integral_congr_ae hθ_int_eq
  have hnorm_int_u : ∀ j : Bool × Fin n,
      IntegrableOn (fun u : ℝ => ‖curvBranchDeriv bQ j u‖) (Ioo 0 (1 / 3)) := by
    intro j
    have hd_c : ContinuousOn (curvBranchDeriv bQ j) (Icc 0 (1 / 3)) :=
      (continuousOn_const.div
        (((Complex.continuous_ofReal.continuousOn).sub continuousOn_const).pow 2)
        fun u _ => pow_ne_zero 2 (curvGamma_denom_ne_zero hτ0 j.1 u)).div
        (Q.derivative.continuous.continuousOn.comp
          ((bQ.cont j).mono fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩) (mapsTo_univ _ _))
        fun u hu => curvBranch_deriv_ne_zero hτ0 hτ1 bQ hQcv j ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact hd_c.norm.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [houter_congr, integral_finset_sum _ fun j _ => hsum_int j]
  simp_rw [hswap_j, ← Finset.mul_sum, ← mul_assoc]
  rw [show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul]
  dsimp only [s] at hcov_match ⊢
  rw [← integral_finset_sum _ fun j _ => hnorm_int_u j,
    setIntegral_congr_fun measurableSet_Ioo hFu_match, hcov_eq]
  exact setIntegral_congr_fun measurableSet_Ioo hcov_match

end CurvedArmCrofton

section MainTheorem

open CurvH3H1Helpers
open Polynomial Complex MeasureTheory Set Filter Real Metric

lemma polyS_X_pow_eq {n : ℕ} (hn : 1 ≤ n) {w : ℂ} (hw : w ≠ 0) :
    polyS (X ^ n) w = ‖w‖ ^ (1 / (n : ℝ) - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let r : ℝ := ‖w‖
  have hr : 0 < r := norm_pos_iff.mpr hw
  let z₀ : ℂ := ((r ^ (1 / (n : ℝ)) : ℝ) : ℂ) *
    Complex.exp (((Complex.arg w / (n : ℝ) : ℝ) : ℂ) * Complex.I)
  have hz₀_pow : z₀ ^ n = w := by
    dsimp [z₀]
    rw [mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hr.le,
      one_div_mul_cancel hn_pos.ne', Real.rpow_one, ← Complex.exp_nat_mul]
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : (n : ℂ) * (((Complex.arg w / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
        (Complex.arg w : ℂ) * Complex.I := by
      push_cast; field_simp [hn_ne]
    rw [harg]
    exact Complex.norm_mul_exp_arg_mul_I w
  have hz₀_ne : z₀ ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega : n ≠ 0)] at hz₀_pow; exact hw hz₀_pow.symm
  let ζ : Fin n → ℂ := fun k => z₀ * Complex.exp (((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I)
  have hζ_pow : ∀ k : Fin n, (ζ k) ^ n = w := by
    intro k
    dsimp [ζ]
    rw [mul_pow, hz₀_pow, ← Complex.exp_nat_mul]
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : (n : ℂ) * (((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
        ((k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp [hn_ne]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hζ_inj : Function.Injective ζ := by
    intro k₁ k₂ h
    dsimp [ζ] at h
    have hexp := mul_left_cancel₀ hz₀_ne h
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨m, hm⟩ := hexp
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num] at hm
    have h1 : 2 * Real.pi * (k₁ : ℝ) / (n : ℝ) - 2 * Real.pi * (k₂ : ℝ) / (n : ℝ) =
        2 * (m : ℝ) * Real.pi := by
      have hre := congr_arg Complex.im hm
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero, Complex.add_im, Complex.mul_re, Complex.intCast_re,
        Complex.intCast_im, zero_mul, sub_zero] at hre
      linarith
    have h2 : ((k₁ : ℝ) - (k₂ : ℝ)) = (m : ℝ) * (n : ℝ) := by
      have h3 : (2 * Real.pi) * (((k₁ : ℝ) - (k₂ : ℝ)) / (n : ℝ)) = (2 * Real.pi) * (m : ℝ) := by linear_combination h1
      exact (div_eq_iff hn_pos.ne').mp (mul_left_cancel₀ (by positivity) h3)
    have hbd : |(m : ℝ)| < 1 := by
      have hk1 : (k₁ : ℝ) < (n : ℝ) := by exact_mod_cast k₁.isLt
      have hk2 : (k₂ : ℝ) < (n : ℝ) := by exact_mod_cast k₂.isLt
      have hdiff : |(k₁ : ℝ) - (k₂ : ℝ)| < (n : ℝ) := by
        rw [abs_lt]; constructor <;> linarith [show (0 : ℝ) ≤ k₁ by positivity, show (0 : ℝ) ≤ k₂ by positivity]
      rw [h2, abs_mul, abs_of_pos hn_pos] at hdiff
      exact (mul_lt_iff_lt_one_left hn_pos).mp hdiff
    have hm0 : m = 0 := by
      rw [abs_lt] at hbd
      have hm_gt : -1 < m := by exact_mod_cast hbd.1
      have hm_lt : m < 1 := by exact_mod_cast hbd.2
      omega
    rw [hm0, Int.cast_zero, zero_mul, sub_eq_zero] at h2
    exact Fin.ext (Nat.cast_injective h2)
  let p : ℂ[X] := X ^ n - C w
  have hp_mon : p.Monic := monic_X_pow_sub_C w (by omega)
  have hp_deg : p.natDegree = n := natDegree_X_pow_sub_C
  have hp_sp : p.Splits := IsAlgClosed.splits p
  have hp_card : p.roots.card = n := by rw [← hp_deg]; exact hp_sp.natDegree_eq_card_roots.symm
  let S : Finset ℂ := Finset.univ.image ζ
  have hS_card : S.card = n := by
    dsimp [S]; rw [Finset.card_image_of_injective _ hζ_inj, Finset.card_fin]
  have hS_sub : S.val ≤ p.roots := by
    rw [Multiset.le_iff_count]
    intro z
    by_cases hz : z ∈ S
    · simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hz
      obtain ⟨k, rfl⟩ := hz
      have hroot : p.IsRoot (ζ k) := by simp [IsRoot, p, hζ_pow k]
      have hmem : ζ k ∈ p.roots := (mem_roots hp_mon.ne_zero).mpr hroot
      have hcnt1 : S.val.count (ζ k) = 1 := Multiset.count_eq_one_of_mem S.nodup (Finset.mem_val.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩))
      have hcnt2 : 1 ≤ p.roots.count (ζ k) := Multiset.count_pos.mpr hmem
      omega
    · have hcnt0 : S.val.count z = 0 := Multiset.count_eq_zero.mpr hz
      omega
  have hroots_eq : p.roots = S.val := by
    symm; exact Multiset.eq_of_le_of_card_le hS_sub (by rw [Finset.card_val, hS_card, hp_card])
  dsimp [polyS]
  change (Multiset.map (fun z => ‖(X ^ n : ℂ[X]).derivative.eval z‖⁻¹) p.roots).sum = _
  rw [hroots_eq]
  change (Multiset.map (fun z => ‖(X ^ n : ℂ[X]).derivative.eval z‖⁻¹) S.val).sum = _
  rw [← Finset.sum_eq_multiset_sum, Finset.sum_image (fun k₁ _ k₂ _ h => hζ_inj h)]
  have hterm : ∀ k : Fin n, ‖(X ^ n : ℂ[X]).derivative.eval (ζ k)‖⁻¹ =
      (n : ℝ)⁻¹ * r ^ (1 / (n : ℝ) - 1) := by
    intro k
    have hnorm_ζ : ‖ζ k‖ = r ^ (1 / (n : ℝ)) := by
      dsimp [ζ, z₀]
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
    rw [Polynomial.derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X, norm_mul,
      Complex.norm_natCast, norm_pow, hnorm_ζ, mul_inv]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, ← Real.rpow_neg hr.le]
    congr 1
    push_cast [show 1 ≤ n by omega]
    field_simp [hn_pos.ne']
    ring
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]

lemma prove_H1 :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro n hn τ F P hτ0 hτ1 hFm hFd hFc hFcv_raw hP0 hflow
  intro N₀ D₀ Jr₀ Mb₀ S₀ s₀
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hGc, hGcv⟩ := Erdos114MobiusH2.P1_critVals_le_one hn τ F P hFm hFd hFc hFcv_raw hP0 hflow
  obtain ⟨hGm, hGd, _⟩ := hflow 1 (right_mem_Icc.mpr zero_le_one)
  have hXm : (X ^ n : ℂ[X]).Monic := monic_X_pow n
  have hXd : (X ^ n : ℂ[X]).natDegree = n := natDegree_X_pow n
  have hXc : (X ^ n : ℂ[X]).coeff (n - 1) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have hXcv : ∀ x : ℂ, (X ^ n : ℂ[X]).derivative.IsRoot x → ‖(X ^ n : ℂ[X]).eval x‖ ≤ 1 := by
    intro x hx
    rw [IsRoot, Polynomial.derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X] at hx
    have hx0 : x ^ (n - 1) = 0 := (mul_eq_zero.mp hx).resolve_left (Nat.cast_ne_zero.mpr (by omega))
    have hx' : x = 0 := eq_zero_of_pow_eq_zero hx0
    rw [hx', eval_pow, eval_X, zero_pow (by omega), norm_zero]
    norm_num
  obtain ⟨hae_str, hint_θ_str, heq_str⟩ :=
    straight_ray_crofton hn hGm hGd hGc hGcv hXm hXd hXc hXcv
  obtain ⟨hae_curv_G, hint_θ_curv_G, hint_ρ_G, heq_curv_G⟩ :=
    curved_arm_crofton hn hτ0 hτ1 hGm hGd hGcv
  obtain ⟨hae_curv_X, hint_θ_curv_X, hint_ρ_X, heq_curv_X⟩ :=
    curved_arm_crofton hn hτ0 hτ1 hXm hXd hXcv
  have hS_norm_pos : ∀ {ρ : ℝ} {φ : ℝ}, 0 < ρ →
      polyS (X ^ n) ((ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) = ρ ^ (1 / (n : ℝ) - 1) := by
    intro ρ φ hρ
    have hw : (ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne') (Complex.exp_ne_zero _)
    rw [polyS_X_pow_eq hn1 hw, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hS_real_pos : ∀ {r : ℝ}, 3 < r → polyS (X ^ n) (r : ℂ) = r ^ (1 / (n : ℝ) - 1) := by
    intro r hr
    rw [polyS_X_pow_eq hn1 (Complex.ofReal_ne_zero.mpr (by linarith)), Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have hS_real_neg : ∀ {r : ℝ}, 3 < r → polyS (X ^ n) ((-r : ℝ) : ℂ) = r ^ (1 / (n : ℝ) - 1) := by
    intro r hr
    rw [polyS_X_pow_eq hn1 (Complex.ofReal_ne_zero.mpr (by linarith)), Complex.norm_real,
      Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
  have hae_split : ∀ᵐ θ ∂(volume.restrict (Ioo (0 : ℝ) Real.pi)),
      (∫ h : ℝ, (N₀ (X ^ n) Jr₀ θ h - N₀ (P 1) Jr₀ θ h -
        N₀ (X ^ n) (Mb₀ '' Jr₀) θ h + N₀ (P 1) (Mb₀ '' Jr₀) θ h)) =
      (∫ h : ℝ, N_count (P 1) (Mb τ '' Jr) θ h) -
      (∫ h : ℝ, N_count (X ^ n) (Mb τ '' Jr) θ h) -
      (∫ h : ℝ, (N_count (P 1) Jr θ h - N_count (X ^ n) Jr θ h)) := by
    filter_upwards [hae_str, hae_curv_G, hae_curv_X] with θ h1 h2 h3
    have hfun : (fun h : ℝ => N₀ (X ^ n) Jr₀ θ h - N₀ (P 1) Jr₀ θ h -
        N₀ (X ^ n) (Mb₀ '' Jr₀) θ h + N₀ (P 1) (Mb₀ '' Jr₀) θ h) =
        fun h : ℝ => (N_count (P 1) (Mb τ '' Jr) θ h - N_count (X ^ n) (Mb τ '' Jr) θ h) -
          (N_count (P 1) Jr θ h - N_count (X ^ n) Jr θ h) := by
      ext h
      change N_count (X ^ n) Jr θ h - N_count (P 1) Jr θ h -
          N_count (X ^ n) (Mb τ '' Jr) θ h + N_count (P 1) (Mb τ '' Jr) θ h = _
      ring
    have h23 : Integrable (fun h : ℝ => N_count (P 1) (Mb τ '' Jr) θ h - N_count (X ^ n) (Mb τ '' Jr) θ h) :=
      h2.sub h3
    change Integrable (fun h : ℝ => N_count (P 1) Jr θ h - N_count (X ^ n) Jr θ h) at h1
    rw [hfun, integral_sub h23 h1, integral_sub h2 h3]
  have hLHS : D₀ (fun θ h => N₀ (X ^ n) Jr₀ θ h - N₀ (P 1) Jr₀ θ h -
        N₀ (X ^ n) (Mb₀ '' Jr₀) θ h + N₀ (P 1) (Mb₀ '' Jr₀) θ h) =
      (1 / 2 : ℝ) * (∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, N_count (P 1) (Mb τ '' Jr) θ h) -
      (1 / 2 : ℝ) * (∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, N_count (X ^ n) (Mb τ '' Jr) θ h) -
      (1 / 2 : ℝ) * (∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, (N_count (P 1) Jr θ h - N_count (X ^ n) Jr θ h)) := by
    change (1 / 2 : ℝ) * ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ,
        (N₀ (X ^ n) Jr₀ θ h - N₀ (P 1) Jr₀ θ h - N₀ (X ^ n) (Mb₀ '' Jr₀) θ h + N₀ (P 1) (Mb₀ '' Jr₀) θ h) = _
    have hθ23 : IntegrableOn
        (fun θ : ℝ => (∫ h : ℝ, N_count (P 1) (Mb τ '' Jr) θ h) -
          (∫ h : ℝ, N_count (X ^ n) (Mb τ '' Jr) θ h)) (Ioo (0 : ℝ) Real.pi) :=
      hint_θ_curv_G.sub hint_θ_curv_X
    change IntegrableOn (fun θ : ℝ => ∫ h : ℝ, (N_count (P 1) Jr θ h - N_count (X ^ n) Jr θ h))
      (Ioo (0 : ℝ) Real.pi) at hint_θ_str
    rw [integral_congr_ae hae_split, integral_sub hθ23 hint_θ_str,
      integral_sub hint_θ_curv_G hint_θ_curv_X]
    ring
  change (1 / 2 : ℝ) * ∫ θ in Ioo (0 : ℝ) Real.pi,
      ∫ h : ℝ, (N_count (P 1) Jr θ h - N_count (X ^ n) Jr θ h) =
    ∫ r in Ioi (3 : ℝ), ((polyS (P 1) (r : ℂ) - polyS (X ^ n) (r : ℂ)) +
      (polyS (P 1) ((-r : ℝ) : ℂ) - polyS (X ^ n) ((-r : ℝ) : ℂ))) at heq_str
  rw [hLHS, heq_curv_G, heq_curv_X, heq_str]
  have hs_pos : 0 < 3 / Real.sqrt (1 + 9 * τ ^ 2) := by positivity
  have hcurv_sub : (∫ ρ in Ioo (3 / Real.sqrt (1 + 9 * τ ^ 2)) τ⁻¹,
        (polyS (P 1) ((ρ : ℂ) * Complex.exp (Complex.I * (Real.arcsin (τ * ρ) : ℂ))) +
         polyS (P 1) ((ρ : ℂ) * Complex.exp (Complex.I * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ)))) /
          Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) -
      (∫ ρ in Ioo (3 / Real.sqrt (1 + 9 * τ ^ 2)) τ⁻¹,
        (polyS (X ^ n) ((ρ : ℂ) * Complex.exp (Complex.I * (Real.arcsin (τ * ρ) : ℂ))) +
         polyS (X ^ n) ((ρ : ℂ) * Complex.exp (Complex.I * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ)))) /
          Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) =
      ∫ ρ in Ioo s₀ τ⁻¹,
        ((S₀ (P 1) ((ρ : ℂ) * Complex.exp (Complex.I * (Real.arcsin (τ * ρ) : ℂ))) -
            ρ ^ (1 / (n : ℝ) - 1)) +
         (S₀ (P 1) ((ρ : ℂ) * Complex.exp (Complex.I * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ))) -
            ρ ^ (1 / (n : ℝ) - 1))) /
          Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := by
    rw [← integral_sub hint_ρ_G hint_ρ_X]
    refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ => ?_
    have hρ_pos : 0 < ρ := hs_pos.trans hρ.1
    change _ = ((polyS (P 1) ((ρ : ℂ) * Complex.exp (Complex.I * (Real.arcsin (τ * ρ) : ℂ))) -
        ρ ^ (1 / (n : ℝ) - 1)) +
      (polyS (P 1) ((ρ : ℂ) * Complex.exp (Complex.I * ((Real.pi - Real.arcsin (τ * ρ) : ℝ) : ℂ))) -
        ρ ^ (1 / (n : ℝ) - 1))) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)
    rw [hS_norm_pos hρ_pos, hS_norm_pos hρ_pos]
    ring
  have hstr_eq : (∫ r in Ioi (3 : ℝ),
        ((polyS (P 1) (r : ℂ) - polyS (X ^ n) (r : ℂ)) +
         (polyS (P 1) ((-r : ℝ) : ℂ) - polyS (X ^ n) ((-r : ℝ) : ℂ)))) =
      ∫ r in Ioi (3 : ℝ),
        ((S₀ (P 1) (r : ℂ) - r ^ (1 / (n : ℝ) - 1)) +
         (S₀ (P 1) ((-r : ℝ) : ℂ) - r ^ (1 / (n : ℝ) - 1))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    change ((polyS (P 1) (r : ℂ) - polyS (X ^ n) (r : ℂ)) +
      (polyS (P 1) ((-r : ℝ) : ℂ) - polyS (X ^ n) ((-r : ℝ) : ℂ))) = _
    rw [hS_real_pos hr, hS_real_neg hr]
    rfl
  change _ - _ = _
  rw [hcurv_sub, hstr_eq]

end MainTheorem

end CurvH4H1Helpers

open Polynomial MeasureTheory

theorem OMA.solution :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
  exact CurvH4H1Helpers.prove_H1
