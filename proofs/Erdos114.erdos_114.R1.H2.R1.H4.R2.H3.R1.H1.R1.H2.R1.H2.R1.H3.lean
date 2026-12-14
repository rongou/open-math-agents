import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
Proof of OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H2_R1.H3
(Complex Moebius flow F_beta and holomorphic square-root Jacobian u(beta, z) = sqrt(Phi_beta'(z))
on |beta| < 1/3, lem:mobius-deformation and Step 1 of lem:curvature-general).
-/

namespace Erdos114ComplexMobiusH1

open Polynomial Matrix DualNumber TrivSqZeroExt Metric Set Filter Topology
open scoped Real NNReal Classical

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
    {p q : E → ℂ[X]} (hp : ∀ k, ContDiff ℂ 2 (fun x => (p x).coeff k))
    (hq : ∀ k, ContDiff ℂ 2 (fun x => (q x).coeff k)) (k : ℕ) :
    ContDiff ℂ 2 (fun x => (p x * q x).coeff k) := by
  simp_rw [coeff_mul]
  exact ContDiff.sum fun ij _ => (hp ij.1).mul (hq ij.2)

lemma contDiff_coeff_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) {p : ι → E → ℂ[X]}
    (hp : ∀ i ∈ s, ∀ k, ContDiff ℂ 2 (fun x => (p i x).coeff k)) :
    ∀ k, ContDiff ℂ 2 (fun x => (∏ i ∈ s, p i x).coeff k) := by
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
    (hM : ∀ i j, ContDiff ℂ 2 (fun x => M x i j)) (k : ℕ) :
    ContDiff ℂ 2 (fun x => (M x).charpoly.coeff k) := by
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
    have hdiff : ContDiff ℂ 2 (fun x => if r = 0 then M x (σ i) i else 0) := by
      split_ifs
      · exact hM (σ i) i
      · exact contDiff_const
    exact hdiff.neg

lemma contDiff_matrix_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {A B : E → Matrix (Fin m) (Fin m) ℂ}
    (hA : ∀ i j, ContDiff ℂ 2 (fun x => A x i j))
    (hB : ∀ i j, ContDiff ℂ 2 (fun x => B x i j)) :
    ∀ i j, ContDiff ℂ 2 (fun x => (A x * B x) i j) := by
  intro i j
  have heq : (fun x => (A x * B x) i j) = fun x => ∑ k : Fin m, A x i k * B x k j := by
    ext x; rw [Matrix.mul_apply]
  rw [heq]
  exact ContDiff.sum fun k _ => (hA i k).mul (hB k j)

lemma contDiff_matrix_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {A : E → Matrix (Fin m) (Fin m) ℂ}
    (hA : ∀ i j, ContDiff ℂ 2 (fun x => A x i j)) :
    ∀ (d : ℕ) (i j : Fin m), ContDiff ℂ 2 (fun x => (A x ^ d) i j) := by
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
    (hA : ∀ i j, ContDiff ℂ 2 (fun x => A x i j))
    (hp : ∀ k, ContDiff ℂ 2 (fun x => (p x).coeff k))
    (hdeg : ∀ x, (p x).natDegree ≤ N) :
    ∀ i j, ContDiff ℂ 2 (fun x => (aeval (A x) (p x)) i j) := by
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
    ContDiff ℂ 2 (fun a : Fin (n - 1) → ℂ =>
      companion (n - 1) (monicDeriv n (polyOf a)) i j) := by
  simp only [companion, of_apply]
  split_ifs
  · simp_rw [coeff_monicDeriv, coeff_polyOf hn]
    have hcoeff : ContDiff ℂ 2 (fun a : Fin (n - 1) → ℂ =>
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
    ContDiff ℂ 2 (fun a : Fin (n - 1) → ℂ => (polyOf a).coeff k) := by
  simp_rw [coeff_polyOf hn]
  split_ifs
  · exact contDiff_const
  · exact contDiff_apply ℂ ℂ _
  · exact contDiff_const

lemma contDiff_critPoly_coeff {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ContDiff ℂ 2 (fun a : Fin (n - 1) → ℂ => (critPoly a).coeff k) := by
  apply contDiff_charpoly_coeff
  exact contDiff_aeval_entry
    (contDiff_companion_monicDeriv_polyOf hn)
    (contDiff_polyOf_coeff hn)
    (fun a => le_of_eq (natDegree_polyOf hn a))

lemma differentiable_critPoly_coeff {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    Differentiable ℂ (fun a : Fin (n - 1) → ℂ => (critPoly a).coeff k) :=
  (contDiff_critPoly_coeff hn k).differentiable (by simp)

lemma contDiff_remCoeffs {n : ℕ} (hn : 2 ≤ n) :
    ContDiff ℂ 2 (fun a : Fin (n - 1) → ℂ => remCoeffs a) := by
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
    have hp_cd_all : ∀ q : ℂ[X], ContDiff ℂ 2 (fun z : ℂ => q.eval z) := by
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
    have hdiff_cp : ContDiff ℂ 2 (fun x : Fin (n - 1) → ℂ => (critPoly x).coeff k) :=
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

lemma contDiff_critVF (m : ℕ) (τ : ℝ) : ContDiff ℂ 2 (critVF m τ) := by
  rw [contDiff_pi]
  intro k
  unfold critVF
  refine contDiff_const.mul ?_
  have h1 : ∀ r, ContDiff ℂ 2 (fun y : Fin m → ℂ => (monicPoly m y).coeff r) := by
    intro r
    simp_rw [coeff_monicPoly]
    split_ifs
    · exact contDiff_const
    · exact contDiff_apply ℂ ℂ _
    · exact contDiff_const
  have hder : ∀ r, ContDiff ℂ 2 (fun y : Fin m → ℂ => (derivative (monicPoly m y)).coeff r) := by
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

/-- Any ContDiff ℂ 2 function on a finite-dimensional space is Lipschitz on every closed ball. -/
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


/-- Radial clamp onto closedBall 0 M in ℂ. -/
noncomputable def clampC (M : ℝ) (z : ℂ) : ℂ :=
  if ‖z‖ ≤ M then z else ((M / ‖z‖ : ℝ) : ℂ) * z

lemma norm_clampC_le {M : ℝ} (hM : 0 ≤ M) (z : ℂ) : ‖clampC M z‖ ≤ M := by
  unfold clampC
  split_ifs with h
  · exact h
  · have hpos : 0 < ‖z‖ := lt_of_le_of_lt hM (not_le.mp h)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hM (le_of_lt hpos)),
      div_mul_cancel₀ _ (ne_of_gt hpos)]

lemma clampC_of_norm_le {M : ℝ} {z : ℂ} (hz : ‖z‖ ≤ M) : clampC M z = z :=
  if_pos hz

lemma lipschitzWith_clampC {M : ℝ} (hM : 0 ≤ M) : LipschitzWith 2 (clampC M) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro z w
  simp only [NNReal.coe_ofNat, dist_eq_norm]
  unfold clampC
  split_ifs with hz hw hw
  · linarith [norm_nonneg (z - w)]
  · have hwpos : 0 < ‖w‖ := lt_of_le_of_lt hM (not_le.mp hw)
    have h1 : ‖w - ((M / ‖w‖ : ℝ) : ℂ) * w‖ = ‖w‖ - M := by
      have heq : w - ((M / ‖w‖ : ℝ) : ℂ) * w = ((1 - M / ‖w‖ : ℝ) : ℂ) * w := by
        push_cast; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by
        rw [sub_nonneg, div_le_one hwpos]; exact le_of_lt (not_le.mp hw)),
        sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hwpos)]
    calc ‖z - ((M / ‖w‖ : ℝ) : ℂ) * w‖
        = ‖(z - w) + (w - ((M / ‖w‖ : ℝ) : ℂ) * w)‖ := by ring_nf
      _ ≤ ‖z - w‖ + ‖w - ((M / ‖w‖ : ℝ) : ℂ) * w‖ := norm_add_le _ _
      _ = ‖z - w‖ + (‖w‖ - M) := by rw [h1]
      _ ≤ ‖z - w‖ + (‖w‖ - ‖z‖) := by linarith
      _ ≤ ‖z - w‖ + ‖z - w‖ := by linarith [norm_sub_norm_le w z, norm_sub_rev z w]
      _ = 2 * ‖z - w‖ := by ring
  · have hzpos : 0 < ‖z‖ := lt_of_le_of_lt hM (not_le.mp hz)
    have h1 : ‖((M / ‖z‖ : ℝ) : ℂ) * z - z‖ = ‖z‖ - M := by
      rw [norm_sub_rev]
      have heq : z - ((M / ‖z‖ : ℝ) : ℂ) * z = ((1 - M / ‖z‖ : ℝ) : ℂ) * z := by
        push_cast; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by
        rw [sub_nonneg, div_le_one hzpos]; exact le_of_lt (not_le.mp hz)),
        sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hzpos)]
    calc ‖((M / ‖z‖ : ℝ) : ℂ) * z - w‖
        = ‖(((M / ‖z‖ : ℝ) : ℂ) * z - z) + (z - w)‖ := by ring_nf
      _ ≤ ‖((M / ‖z‖ : ℝ) : ℂ) * z - z‖ + ‖z - w‖ := norm_add_le _ _
      _ = (‖z‖ - M) + ‖z - w‖ := by rw [h1]
      _ ≤ (‖z‖ - ‖w‖) + ‖z - w‖ := by linarith
      _ ≤ ‖z - w‖ + ‖z - w‖ := by linarith [norm_sub_norm_le z w]
      _ = 2 * ‖z - w‖ := by ring
  · have hzpos : 0 < ‖z‖ := lt_of_le_of_lt hM (not_le.mp hz)
    have hwpos : 0 < ‖w‖ := lt_of_le_of_lt hM (not_le.mp hw)
    have hdecomp : ((M / ‖z‖ : ℝ) : ℂ) * z - ((M / ‖w‖ : ℝ) : ℂ) * w =
        ((M / ‖z‖ : ℝ) : ℂ) * (z - w) + (((M / ‖z‖ - M / ‖w‖ : ℝ) : ℂ)) * w := by
      push_cast; ring
    rw [hdecomp]
    have hM_le_z : M / ‖z‖ ≤ 1 := (div_le_one hzpos).mpr (le_of_lt (not_le.mp hz))
    have hdiff : |M / ‖z‖ - M / ‖w‖| * ‖w‖ ≤ ‖z - w‖ := by
      have h1 : M / ‖z‖ - M / ‖w‖ = M * (‖w‖ - ‖z‖) / (‖z‖ * ‖w‖) := by field_simp
      rw [h1, abs_div, abs_mul, abs_of_nonneg hM, abs_of_pos (mul_pos hzpos hwpos)]
      calc M * |‖w‖ - ‖z‖| / (‖z‖ * ‖w‖) * ‖w‖
          = (M / ‖z‖) * |‖w‖ - ‖z‖| := by field_simp
        _ ≤ 1 * |‖w‖ - ‖z‖| := mul_le_mul_of_nonneg_right hM_le_z (abs_nonneg _)
        _ = |‖z‖ - ‖w‖| := by rw [one_mul, abs_sub_comm]
        _ ≤ ‖z - w‖ := abs_norm_sub_norm_le z w
    calc ‖((M / ‖z‖ : ℝ) : ℂ) * (z - w) + (((M / ‖z‖ - M / ‖w‖ : ℝ) : ℂ)) * w‖
        ≤ ‖((M / ‖z‖ : ℝ) : ℂ) * (z - w)‖ + ‖(((M / ‖z‖ - M / ‖w‖ : ℝ) : ℂ)) * w‖ := norm_add_le _ _
      _ = (M / ‖z‖) * ‖z - w‖ + |M / ‖z‖ - M / ‖w‖| * ‖w‖ := by
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (div_nonneg hM (le_of_lt hzpos))]
      _ ≤ 1 * ‖z - w‖ + ‖z - w‖ := add_le_add (mul_le_mul_of_nonneg_right hM_le_z (norm_nonneg _)) hdiff
      _ = 2 * ‖z - w‖ := by ring

/-- Coordinatewise radial clamp onto closedBall 0 M in Fin m → ℂ. -/
noncomputable def clampVec {m : ℕ} (M : ℝ) (a : Fin m → ℂ) : Fin m → ℂ :=
  fun k => clampC M (a k)

lemma clampVec_mem_closedBall {m : ℕ} {M : ℝ} (hM : 0 ≤ M) (a : Fin m → ℂ) :
    clampVec M a ∈ closedBall (0 : Fin m → ℂ) M := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hM]
  intro k
  exact norm_clampC_le hM (a k)

lemma clampVec_of_norm_le {m : ℕ} {M : ℝ} {a : Fin m → ℂ} (ha : ‖a‖ ≤ M) :
    clampVec M a = a := by
  ext k
  exact clampC_of_norm_le (le_trans (norm_le_pi_norm a k) ha)

lemma lipschitzWith_clampVec {m : ℕ} {M : ℝ} (hM : 0 ≤ M) : LipschitzWith 2 (clampVec (m := m) M) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro a b
  rw [dist_pi_le_iff (mul_nonneg (by norm_num) dist_nonneg)]
  intro k
  have h1 := (lipschitzWith_clampC hM).dist_le_mul (a k) (b k)
  exact le_trans h1 (mul_le_mul_of_nonneg_left (dist_le_pi_dist a b k) (by norm_num))

end ODEAndGlobalExtension

section VariationalGronwall

lemma norm_sub_sub_fderiv_le_of_lipschitzOnWith {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G : E → F} {S : Set E} {L_D : ℝ≥0}
    (hS : Convex ℝ S)
    (hG_diff : ∀ x ∈ S, DifferentiableAt ℂ G x)
    (hG'_lip : LipschitzOnWith L_D (fderiv ℂ G) S)
    {p q : E} (hp : p ∈ S) (hq : q ∈ S) :
    ‖G q - G p - fderiv ℂ G p (q - p)‖ ≤ (L_D : ℝ) * ‖q - p‖ ^ 2 := by
  let h : E → F := fun y => G y - fderiv ℂ G p y
  have hh_sub : h q - h p = G q - G p - fderiv ℂ G p (q - p) := by
    simp only [h, map_sub]; abel
  rw [← hh_sub]
  have hseg : segment ℝ p q ⊆ S := hS.segment_subset hp hq
  have hseg_conv : Convex ℝ (segment ℝ p q) := convex_segment p q
  have hderiv : ∀ y ∈ segment ℝ p q,
      HasFDerivWithinAt h ((fderiv ℂ G y - fderiv ℂ G p).restrictScalars ℝ) (segment ℝ p q) y := by
    intro y hy
    have h1 := ((hG_diff y (hseg hy)).hasFDerivAt.sub
      (fderiv ℂ G p).hasFDerivAt).restrictScalars ℝ
    exact h1.hasFDerivWithinAt
  have hbound : ∀ y ∈ segment ℝ p q,
      ‖(fderiv ℂ G y - fderiv ℂ G p).restrictScalars ℝ‖ ≤ (L_D : ℝ) * ‖q - p‖ := by
    intro y hy
    have hnorm : ‖(fderiv ℂ G y - fderiv ℂ G p).restrictScalars ℝ‖ ≤ ‖fderiv ℂ G y - fderiv ℂ G p‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x =>
        (fderiv ℂ G y - fderiv ℂ G p).le_opNorm x
    have hlip : ‖fderiv ℂ G y - fderiv ℂ G p‖ ≤ (L_D : ℝ) * ‖y - p‖ := by
      simpa [dist_eq_norm] using hG'_lip.dist_le_mul y (hseg hy) p hp
    have hy_le : ‖y - p‖ ≤ ‖q - p‖ := by
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hy
      have hsub : a • p + b • q - p = b • (q - p) := by
        have ha' : a = 1 - b := by linarith
        rw [ha', sub_smul, one_smul, smul_sub]; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg hb]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    exact le_trans hnorm (le_trans hlip (mul_le_mul_of_nonneg_left hy_le L_D.coe_nonneg))
  have hmvt := hseg_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbound
    (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)
  simpa [sq, mul_assoc] using hmvt

lemma gronwallBound_le_add_mul_exp {δ K e t : ℝ}
    (hδ : 0 ≤ δ) (hK : 0 ≤ K) (he : 0 ≤ e) (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    gronwallBound δ K e t ≤ (δ + e) * Real.exp K := by
  rw [gronwallBound]
  split_ifs with hK0
  · simp only [hK0, Real.exp_zero, mul_one]
    have : e * t ≤ e := mul_le_of_le_one_right he ht1
    linarith
  · have hK_pos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    have hKt : K * t ≤ K := mul_le_of_le_one_right hK ht1
    have hexp_mono : Real.exp (K * t) ≤ Real.exp K := Real.exp_le_exp.mpr hKt
    have hexp_le : (Real.exp (K * t) - 1) / K ≤ Real.exp K := by
      rw [div_le_iff₀ hK_pos]
      have h1 := Real.add_one_le_exp (-K)
      have h2 : Real.exp K * Real.exp (-K) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos K).le
      nlinarith
    have hterm1 : δ * Real.exp (K * t) ≤ δ * Real.exp K :=
      mul_le_mul_of_nonneg_left hexp_mono hδ
    have hterm2 : e / K * (Real.exp (K * t) - 1) ≤ e * Real.exp K := by
      rw [show e / K * (Real.exp (K * t) - 1) = e * ((Real.exp (K * t) - 1) / K) by ring]
      exact mul_le_mul_of_nonneg_left hexp_le he
    linarith

lemma hasDerivAt_radial_ode_solution {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : ℂ × E → E} {r₁ C : ℝ} (_hr₁ : 0 < r₁) (_hC : 0 ≤ C)
    {M_G M_D : ℝ} (hM_G : 0 ≤ M_G) (hM_D : 0 ≤ M_D)
    {L_G L_D : ℝ≥0}
    (hG_diff : ∀ p ∈ closedBall (0 : ℂ) r₁ ×ˢ closedBall (0 : E) C, DifferentiableAt ℂ G p)
    (hG_bound : ∀ p ∈ closedBall (0 : ℂ) r₁ ×ˢ closedBall (0 : E) C, ‖G p‖ ≤ M_G)
    (hG'_bound : ∀ p ∈ closedBall (0 : ℂ) r₁ ×ˢ closedBall (0 : E) C, ‖fderiv ℂ G p‖ ≤ M_D)
    (hG_lip : LipschitzOnWith L_G G (closedBall (0 : ℂ) r₁ ×ˢ closedBall (0 : E) C))
    (hG'_lip : LipschitzOnWith L_D (fderiv ℂ G) (closedBall (0 : ℂ) r₁ ×ˢ closedBall (0 : E) C))
    {γ : ℂ → ℝ → E} {x₀ : E}
    (hγ0 : ∀ β ∈ closedBall (0 : ℂ) r₁, γ β 0 = x₀)
    (hγ_mem : ∀ β ∈ closedBall (0 : ℂ) r₁, ∀ t ∈ Icc (0 : ℝ) 1, ‖γ β t‖ ≤ C)
    (hγ_ode : ∀ β ∈ closedBall (0 : ℂ) r₁, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (γ β) (β • G ((t : ℂ) * β, γ β t)) (Icc 0 1) t)
    {β₀ : ℂ} (hβ₀ : β₀ ∈ ball (0 : ℂ) r₁) :
    HasDerivAt (fun β => γ β 1) (G (β₀, γ β₀ 1)) β₀ := by
  let S : Set (ℂ × E) := closedBall (0 : ℂ) r₁ ×ˢ closedBall (0 : E) C
  have hS_conv : Convex ℝ S := (convex_closedBall (0 : ℂ) r₁).prod (convex_closedBall (0 : E) C)
  have hβ₀_cl : β₀ ∈ closedBall (0 : ℂ) r₁ := ball_subset_closedBall hβ₀
  have hmem_S : ∀ β ∈ closedBall (0 : ℂ) r₁, ∀ t ∈ Icc (0 : ℝ) 1, ((t : ℂ) * β, γ β t) ∈ S := by
    intro β hβ t ht
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff] at hβ ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact le_trans (mul_le_of_le_one_left (norm_nonneg β) ht.2) hβ
    · rw [mem_closedBall_zero_iff]
      exact hγ_mem β hβ t ht
  let w : ℝ → E := fun t => (t : ℂ) • G ((t : ℂ) * β₀, γ β₀ t)
  have hw_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt w
        (G ((t : ℂ) * β₀, γ β₀ t) +
          β₀ • fderiv ℂ G ((t : ℂ) * β₀, γ β₀ t) ((t : ℂ), w t)) (Icc 0 1) t := by
    intro t ht
    have ht_deriv : HasDerivWithinAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) (Icc 0 1) t :=
      (Complex.ofRealCLM.hasDerivAt).hasDerivWithinAt
    have hp_deriv : HasDerivWithinAt (fun s : ℝ => ((s : ℂ) * β₀, γ β₀ s))
        (β₀, β₀ • G ((t : ℂ) * β₀, γ β₀ t)) (Icc 0 1) t := by
      refine HasDerivWithinAt.prodMk ?_ (hγ_ode β₀ hβ₀_cl t ht)
      simpa using ht_deriv.mul_const β₀
    have hG_at : HasFDerivAt G ((fderiv ℂ G ((t : ℂ) * β₀, γ β₀ t)).restrictScalars ℝ)
        ((t : ℂ) * β₀, γ β₀ t) :=
      (hG_diff _ (hmem_S β₀ hβ₀_cl t ht)).hasFDerivAt.restrictScalars ℝ
    have hGp_deriv : HasDerivWithinAt (fun s : ℝ => G ((s : ℂ) * β₀, γ β₀ s))
        (β₀ • fderiv ℂ G ((t : ℂ) * β₀, γ β₀ t) (1, G ((t : ℂ) * β₀, γ β₀ t))) (Icc 0 1) t := by
      have hcomp := hG_at.comp_hasDerivWithinAt t hp_deriv
      refine hcomp.congr_deriv ?_
      change fderiv ℂ G ((t : ℂ) * β₀, γ β₀ t) (β₀, β₀ • G ((t : ℂ) * β₀, γ β₀ t)) = _
      have hv : (β₀, β₀ • G ((t : ℂ) * β₀, γ β₀ t)) = β₀ • ((1 : ℂ), G ((t : ℂ) * β₀, γ β₀ t)) :=
        Prod.ext (by simp) rfl
      rw [hv, map_smul]
    have hsmul := ht_deriv.smul hGp_deriv
    refine hsmul.congr_deriv ?_
    rw [one_smul, add_comm]
    congr 1
    rw [smul_comm (t : ℂ) β₀, ← map_smul]
    congr 1
    congr 1
    exact Prod.ext (by simp) rfl
  have hδ_pos : 0 < r₁ - ‖β₀‖ := by
    rw [mem_ball_zero_iff] at hβ₀; linarith
  let K_lip : ℝ := ‖β₀‖ * (L_G : ℝ)
  let C_1 : ℝ := (‖β₀‖ * (L_G : ℝ) + M_G) * Real.exp K_lip
  let K_1 : ℝ := max 1 C_1
  let K_D : ℝ := ‖β₀‖ * M_D
  let C_2 : ℝ := (‖β₀‖ * (L_D : ℝ) * K_1 ^ 2 + (L_G : ℝ) * K_1) * Real.exp K_D
  have hquad : ∀ h : ℂ, ‖h‖ < r₁ - ‖β₀‖ →
      ‖γ (β₀ + h) 1 - γ β₀ 1 - h • G (β₀, γ β₀ 1)‖ ≤ C_2 * ‖h‖ ^ 2 := by
    intro h hh
    have hβh_cl : β₀ + h ∈ closedBall (0 : ℂ) r₁ := by
      rw [mem_closedBall_zero_iff]
      exact le_of_lt (lt_of_le_of_lt (norm_add_le β₀ h) (by linarith))
    let δ : ℝ → E := fun t => γ (β₀ + h) t - γ β₀ t
    let δ' : ℝ → E := fun s =>
      (β₀ + h) • G ((s : ℂ) * (β₀ + h), γ (β₀ + h) s) - β₀ • G ((s : ℂ) * β₀, γ β₀ s)
    have hδ_cont : ContinuousOn δ (Icc 0 1) :=
      ContinuousOn.sub (fun t ht => (hγ_ode (β₀ + h) hβh_cl t ht).continuousWithinAt)
        (fun t ht => (hγ_ode β₀ hβ₀_cl t ht).continuousWithinAt)
    have hδ_bound : ∀ t ∈ Icc (0 : ℝ) 1, ‖δ t‖ ≤ C_1 * ‖h‖ := by
      intro t ht
      have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
        (f := δ) (f' := δ') (a := 0) (b := 1) (δ := 0) (K := K_lip)
        («ε» := (‖β₀‖ * (L_G : ℝ) + M_G) * ‖h‖)
        hδ_cont
        (fun s hs => by
          have hs_cl : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
          have hsub_nhds : Icc s 1 ∈ 𝓝[Ici s] s :=
            Icc_mem_nhdsGE_of_mem ⟨le_rfl, hs.2⟩
          have hd1 := ((hγ_ode (β₀ + h) hβh_cl s hs_cl).mono
            (Icc_subset_Icc_left hs.1)).mono_of_mem_nhdsWithin hsub_nhds
          have hd2 := ((hγ_ode β₀ hβ₀_cl s hs_cl).mono
            (Icc_subset_Icc_left hs.1)).mono_of_mem_nhdsWithin hsub_nhds
          exact hd1.sub hd2)
        (by simp [δ, hγ0 _ hβh_cl, hγ0 _ hβ₀_cl])
        (fun s hs => by
          have hs_cl : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
          have hrew : δ' s =
              β₀ • (G ((s : ℂ) * (β₀ + h), γ (β₀ + h) s) - G ((s : ℂ) * β₀, γ β₀ s)) +
                h • G ((s : ℂ) * (β₀ + h), γ (β₀ + h) s) := by
            dsimp only [δ']; rw [add_smul, smul_sub]; abel
          rw [hrew]
          have h1 : ‖β₀ • (G ((s : ℂ) * (β₀ + h), γ (β₀ + h) s) - G ((s : ℂ) * β₀, γ β₀ s))‖ ≤
              ‖β₀‖ * ((L_G : ℝ) * max (s * ‖h‖) ‖δ s‖) := by
            rw [norm_smul]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg β₀)
            have hlip := hG_lip.dist_le_mul
              _ (hmem_S (β₀ + h) hβh_cl s hs_cl) _ (hmem_S β₀ hβ₀_cl s hs_cl)
            rw [dist_eq_norm, dist_eq_norm] at hlip
            refine le_trans hlip (mul_le_mul_of_nonneg_left ?_ L_G.coe_nonneg)
            rw [Prod.norm_def]
            have hfst : ‖(s : ℂ) * (β₀ + h) - (s : ℂ) * β₀‖ = s * ‖h‖ := by
              rw [← mul_sub, add_sub_cancel_left, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg hs.1]
            simp [hfst, δ]
          have hmax : max (s * ‖h‖) ‖δ s‖ ≤ ‖h‖ + ‖δ s‖ := by
            refine max_le ?_ (le_add_of_nonneg_left (norm_nonneg h))
            have : s * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right (le_of_lt hs.2) (norm_nonneg h)
            linarith [norm_nonneg (δ s)]
          have h1' : ‖β₀ • (G ((s : ℂ) * (β₀ + h), γ (β₀ + h) s) - G ((s : ℂ) * β₀, γ β₀ s))‖ ≤
              ‖β₀‖ * ((L_G : ℝ) * (‖h‖ + ‖δ s‖)) :=
            le_trans h1 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmax L_G.coe_nonneg)
              (norm_nonneg β₀))
          have h2 : ‖h • G ((s : ℂ) * (β₀ + h), γ (β₀ + h) s)‖ ≤ M_G * ‖h‖ := by
            rw [norm_smul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hG_bound _ (hmem_S (β₀ + h) hβh_cl s hs_cl))
              (norm_nonneg h)
          calc ‖β₀ • (G ((s : ℂ) * (β₀ + h), γ (β₀ + h) s) - G ((s : ℂ) * β₀, γ β₀ s)) +
                  h • G ((s : ℂ) * (β₀ + h), γ (β₀ + h) s)‖
              ≤ ‖β₀‖ * ((L_G : ℝ) * (‖h‖ + ‖δ s‖)) + M_G * ‖h‖ :=
                le_trans (norm_add_le _ _) (add_le_add h1' h2)
            _ = K_lip * ‖δ s‖ + (‖β₀‖ * (L_G : ℝ) + M_G) * ‖h‖ := by
                dsimp only [K_lip]; ring)
        t ht
      have hK_nn : 0 ≤ K_lip := mul_nonneg (norm_nonneg β₀) L_G.coe_nonneg
      have hε_nn : 0 ≤ (‖β₀‖ * (L_G : ℝ) + M_G) * ‖h‖ :=
        mul_nonneg (add_nonneg hK_nn hM_G) (norm_nonneg h)
      calc ‖δ t‖ ≤ gronwallBound 0 K_lip ((‖β₀‖ * (L_G : ℝ) + M_G) * ‖h‖) (t - 0) := hgron
        _ ≤ (0 + (‖β₀‖ * (L_G : ℝ) + M_G) * ‖h‖) * Real.exp K_lip := by
            rw [sub_zero]; exact gronwallBound_le_add_mul_exp le_rfl hK_nn hε_nn ht.1 ht.2
        _ = C_1 * ‖h‖ := by dsimp only [C_1]; ring
    let Δ : ℝ → E := fun t => δ t - h • w t
    let Δ' : ℝ → E := fun s =>
      δ' s - h • (G ((s : ℂ) * β₀, γ β₀ s) + β₀ • fderiv ℂ G ((s : ℂ) * β₀, γ β₀ s) ((s : ℂ), w s))
    have hΔ_cont : ContinuousOn Δ (Icc 0 1) :=
      hδ_cont.sub (continuousOn_const.smul (fun t ht => (hw_deriv t ht).continuousWithinAt))
    have hΔ_gron := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := Δ) (f' := Δ') (a := 0) (b := 1) (δ := 0) (K := K_D)
      («ε» := (‖β₀‖ * (L_D : ℝ) * K_1 ^ 2 + (L_G : ℝ) * K_1) * ‖h‖ ^ 2)
      hΔ_cont
      (fun s hs => by
        have hs_cl : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
        have hsub_nhds : Icc s 1 ∈ 𝓝[Ici s] s :=
          Icc_mem_nhdsGE_of_mem ⟨le_rfl, hs.2⟩
        have hd1 := ((hγ_ode (β₀ + h) hβh_cl s hs_cl).mono
          (Icc_subset_Icc_left hs.1)).mono_of_mem_nhdsWithin hsub_nhds
        have hd2 := ((hγ_ode β₀ hβ₀_cl s hs_cl).mono
          (Icc_subset_Icc_left hs.1)).mono_of_mem_nhdsWithin hsub_nhds
        have hdw := ((hw_deriv s hs_cl).mono
          (Icc_subset_Icc_left hs.1)).mono_of_mem_nhdsWithin hsub_nhds
        exact (hd1.sub hd2).sub (hdw.const_smul h))
      (by simp [Δ, δ, w, hγ0 _ hβh_cl, hγ0 _ hβ₀_cl])
      (fun s hs => by
        have hs_cl : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
        let p : ℂ × E := ((s : ℂ) * β₀, γ β₀ s)
        let q : ℂ × E := ((s : ℂ) * (β₀ + h), γ (β₀ + h) s)
        have hpS : p ∈ S := hmem_S β₀ hβ₀_cl s hs_cl
        have hqS : q ∈ S := hmem_S (β₀ + h) hβh_cl s hs_cl
        have hqp : q - p = ((s : ℂ) * h, δ s) :=
          Prod.ext (by simp [p, q]; ring) (by simp [p, q, δ])
        have hqp_norm : ‖q - p‖ ≤ K_1 * ‖h‖ := by
          rw [hqp, Prod.norm_def]
          refine max_le ?_ ?_
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
            have hs1 : s ≤ 1 := le_of_lt hs.2
            have h1K : 1 ≤ K_1 := le_max_left _ _
            exact le_trans (mul_le_mul_of_nonneg_right hs1 (norm_nonneg h))
              (by simpa using mul_le_mul_of_nonneg_right h1K (norm_nonneg h))
          · exact le_trans (hδ_bound s hs_cl)
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg h))
        have hrew : Δ' s =
            β₀ • (G q - G p - fderiv ℂ G p (q - p)) +
              β₀ • fderiv ℂ G p (0, Δ s) +
              h • (G q - G p) := by
          have hlin : fderiv ℂ G p (q - p) - fderiv ℂ G p (0, Δ s) =
              h • fderiv ℂ G p ((s : ℂ), w s) := by
            rw [← map_sub, ← map_smul]
            congr 1
            rw [hqp]
            exact Prod.ext (by simp [mul_comm]) (by simp [Δ])
          have hlin' : β₀ • fderiv ℂ G p (q - p) - β₀ • fderiv ℂ G p (0, Δ s) =
              h • (β₀ • fderiv ℂ G p ((s : ℂ), w s)) := by
            rw [← smul_sub, hlin, smul_comm]
          dsimp only [Δ', δ', p, q]
          rw [add_smul, smul_add, smul_sub, smul_sub, smul_sub]
          have := hlin'
          rw [← sub_eq_zero] at this ⊢
          calc _ = (β₀ • fderiv ℂ G p (q - p) - β₀ • fderiv ℂ G p (0, Δ s) -
              h • (β₀ • fderiv ℂ G p ((s : ℂ), w s))) := by abel
            _ = 0 := this
        rw [hrew]
        have ht1 : ‖β₀ • (G q - G p - fderiv ℂ G p (q - p))‖ ≤
            ‖β₀‖ * (L_D : ℝ) * (K_1 * ‖h‖) ^ 2 := by
          rw [norm_smul]
          have hrem := norm_sub_sub_fderiv_le_of_lipschitzOnWith hS_conv hG_diff hG'_lip hpS hqS
          have hsq : ‖q - p‖ ^ 2 ≤ (K_1 * ‖h‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hqp_norm 2
          calc ‖β₀‖ * ‖G q - G p - fderiv ℂ G p (q - p)‖
              ≤ ‖β₀‖ * ((L_D : ℝ) * ‖q - p‖ ^ 2) := mul_le_mul_of_nonneg_left hrem (norm_nonneg β₀)
            _ ≤ ‖β₀‖ * ((L_D : ℝ) * (K_1 * ‖h‖) ^ 2) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq L_D.coe_nonneg) (norm_nonneg β₀)
            _ = ‖β₀‖ * (L_D : ℝ) * (K_1 * ‖h‖) ^ 2 := by ring
        have ht2 : ‖β₀ • fderiv ℂ G p (0, Δ s)‖ ≤ K_D * ‖Δ s‖ := by
          rw [norm_smul]
          have h1 := ContinuousLinearMap.le_opNorm (fderiv ℂ G p) ((0 : ℂ), Δ s)
          have h2 : ‖((0 : ℂ), Δ s)‖ = ‖Δ s‖ := by simp [Prod.norm_def]
          rw [h2] at h1
          have h3 := le_trans h1 (mul_le_mul_of_nonneg_right (hG'_bound p hpS) (norm_nonneg _))
          calc ‖β₀‖ * ‖fderiv ℂ G p (0, Δ s)‖
              ≤ ‖β₀‖ * (M_D * ‖Δ s‖) := mul_le_mul_of_nonneg_left h3 (norm_nonneg β₀)
            _ = K_D * ‖Δ s‖ := by dsimp only [K_D]; ring
        have ht3 : ‖h • (G q - G p)‖ ≤ (L_G : ℝ) * K_1 * ‖h‖ ^ 2 := by
          rw [norm_smul]
          have hlip := hG_lip.dist_le_mul q hqS p hpS
          rw [dist_eq_norm, dist_eq_norm] at hlip
          calc ‖h‖ * ‖G q - G p‖
              ≤ ‖h‖ * ((L_G : ℝ) * ‖q - p‖) := mul_le_mul_of_nonneg_left hlip (norm_nonneg h)
            _ ≤ ‖h‖ * ((L_G : ℝ) * (K_1 * ‖h‖)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqp_norm L_G.coe_nonneg)
                  (norm_nonneg h)
            _ = (L_G : ℝ) * K_1 * ‖h‖ ^ 2 := by ring
        calc ‖β₀ • (G q - G p - fderiv ℂ G p (q - p)) +
                β₀ • fderiv ℂ G p (0, Δ s) + h • (G q - G p)‖
            ≤ ‖β₀ • (G q - G p - fderiv ℂ G p (q - p)) + β₀ • fderiv ℂ G p (0, Δ s)‖ +
                ‖h • (G q - G p)‖ := norm_add_le _ _
          _ ≤ (‖β₀ • (G q - G p - fderiv ℂ G p (q - p))‖ + ‖β₀ • fderiv ℂ G p (0, Δ s)‖) +
                ‖h • (G q - G p)‖ := add_le_add (norm_add_le _ _) le_rfl
          _ ≤ ‖β₀‖ * (L_D : ℝ) * (K_1 * ‖h‖) ^ 2 + K_D * ‖Δ s‖ + (L_G : ℝ) * K_1 * ‖h‖ ^ 2 := by
              linarith
          _ = K_D * ‖Δ s‖ + (‖β₀‖ * (L_D : ℝ) * K_1 ^ 2 + (L_G : ℝ) * K_1) * ‖h‖ ^ 2 := by ring)
      1 (right_mem_Icc.mpr zero_le_one)
    have hΔ1 : Δ 1 = γ (β₀ + h) 1 - γ β₀ 1 - h • G (β₀, γ β₀ 1) := by
      simp [Δ, δ, w]
    rw [← hΔ1]
    have hKD_nn : 0 ≤ K_D := mul_nonneg (norm_nonneg β₀) hM_D
    have hε_nn : 0 ≤ (‖β₀‖ * (L_D : ℝ) * K_1 ^ 2 + (L_G : ℝ) * K_1) * ‖h‖ ^ 2 := by positivity
    calc ‖Δ 1‖ ≤ gronwallBound 0 K_D ((‖β₀‖ * (L_D : ℝ) * K_1 ^ 2 + (L_G : ℝ) * K_1) * ‖h‖ ^ 2) (1 - 0) :=
          hΔ_gron
      _ ≤ (0 + (‖β₀‖ * (L_D : ℝ) * K_1 ^ 2 + (L_G : ℝ) * K_1) * ‖h‖ ^ 2) * Real.exp K_D := by
          rw [sub_zero]; exact gronwallBound_le_add_mul_exp le_rfl hKD_nn hε_nn zero_le_one le_rfl
      _ = C_2 * ‖h‖ ^ 2 := by dsimp only [C_2]; ring
  rw [hasDerivAt_iff_isLittleO]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hC2_nn : 0 ≤ C_2 := by positivity
  let δ₀ : ℝ := min (r₁ - ‖β₀‖) (c / (C_2 + 1))
  have hδ₀_pos : 0 < δ₀ := lt_min hδ_pos (div_pos hc (by linarith))
  filter_upwards [Metric.ball_mem_nhds β₀ hδ₀_pos] with β hβ
  have hh_lt : ‖β - β₀‖ < r₁ - ‖β₀‖ := by
    rw [Metric.mem_ball, dist_eq_norm] at hβ
    exact lt_of_lt_of_le hβ (min_le_left _ _)
  have hh_le : ‖β - β₀‖ ≤ c / (C_2 + 1) := by
    rw [Metric.mem_ball, dist_eq_norm] at hβ
    exact le_of_lt (lt_of_lt_of_le hβ (min_le_right _ _))
  have hq := hquad (β - β₀) hh_lt
  rw [add_sub_cancel] at hq
  calc ‖γ β 1 - γ β₀ 1 - (β - β₀) • G (β₀, γ β₀ 1)‖
      ≤ C_2 * ‖β - β₀‖ ^ 2 := hq
    _ = (C_2 * ‖β - β₀‖) * ‖β - β₀‖ := by ring
    _ ≤ c * ‖β - β₀‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have h1 : C_2 * ‖β - β₀‖ ≤ C_2 * (c / (C_2 + 1)) :=
          mul_le_mul_of_nonneg_left hh_le hC2_nn
        have h2 : C_2 * (c / (C_2 + 1)) ≤ c := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith : 0 < C_2 + 1)]
          nlinarith
        exact le_trans h1 h2

/-- Radial antiderivative of a holomorphic function on a disk. -/
lemma hasDerivAt_radial_integral {R : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R)) {β₀ : ℂ} (hβ₀ : β₀ ∈ ball (0 : ℂ) R) :
    HasDerivAt (fun β => ∫ t in (0 : ℝ)..1, β * f ((t : ℂ) * β)) (f β₀) β₀ := by
  have hf_an : AnalyticOnNhd ℂ f (ball (0 : ℂ) R) := hf.analyticOnNhd isOpen_ball
  have hf_cd : ContDiffOn ℂ 2 f (ball (0 : ℂ) R) := hf_an.contDiffOn isOpen_ball.uniqueDiffOn
  have hr_pos : 0 < (R - ‖β₀‖) / 2 := by rw [mem_ball_zero_iff] at hβ₀; linarith
  let r : ℝ := (R - ‖β₀‖) / 2
  let R₀ : ℝ := ‖β₀‖ + r
  have hR₀_lt : R₀ < R := by rw [mem_ball_zero_iff] at hβ₀; dsimp only [R₀, r]; linarith
  have hcl_sub : closedBall (0 : ℂ) R₀ ⊆ ball (0 : ℂ) R := closedBall_subset_ball hR₀_lt
  have hf_cont : ContinuousOn f (closedBall (0 : ℂ) R₀) := hf_cd.continuousOn.mono hcl_sub
  have hf'_cont : ContinuousOn (deriv f) (closedBall (0 : ℂ) R₀) := by
    have h1 : ContinuousOn (fderiv ℂ f) (ball (0 : ℂ) R) := by
      have hfw := hf_cd.continuousOn_fderivWithin isOpen_ball.uniqueDiffOn (by norm_num)
      exact hfw.congr fun x hx => (fderivWithin_of_isOpen isOpen_ball hx).symm
    exact (h1.mono hcl_sub).clm_apply (continuousOn_const : ContinuousOn (fun _ : ℂ => (1 : ℂ)) _)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn hf_cont
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn hf'_cont
  let M : ℝ := max M₀ 0 + R₀ * max M₁ 0
  have hmem_R₀ : ∀ β ∈ ball β₀ r, ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * β ∈ closedBall (0 : ℂ) R₀ := by
    intro β hβ t ht
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    have hβ_le : ‖β‖ ≤ R₀ := by
      rw [mem_ball, dist_eq_norm] at hβ
      have := norm_sub_norm_le β β₀
      dsimp only [R₀]; linarith
    exact le_trans (mul_le_of_le_one_left (norm_nonneg β) ht.2) hβ_le
  have hleib := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun β (t : ℝ) => β * f ((t : ℂ) * β))
    (F' := fun β (t : ℝ) => f ((t : ℂ) * β) + β * ((t : ℂ) * deriv f ((t : ℂ) * β)))
    (a := (0 : ℝ)) (b := 1) (x₀ := β₀) (s := ball β₀ r)
    (bound := fun _ => M) (μ := MeasureTheory.volume)
    (Metric.ball_mem_nhds β₀ hr_pos)
    (by
      filter_upwards [Metric.ball_mem_nhds β₀ hr_pos] with β hβ
      have hcont : ContinuousOn (fun t : ℝ => β * f ((t : ℂ) * β)) (Icc 0 1) :=
        continuousOn_const.mul (hf_cont.comp
          (Complex.continuous_ofReal.mul continuous_const).continuousOn
          (fun t ht => hmem_R₀ β hβ t ht))
      exact (hcont.mono (by rw [Set.uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_uIoc)
    (by
      have hcont : ContinuousOn (fun t : ℝ => β₀ * f ((t : ℂ) * β₀)) (uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        exact continuousOn_const.mul (hf_cont.comp
          (Complex.continuous_ofReal.mul continuous_const).continuousOn
          (fun t ht => hmem_R₀ β₀ (mem_ball_self hr_pos) t ht))
      exact hcont.intervalIntegrable)
    (by
      have hcont : ContinuousOn (fun t : ℝ => f ((t : ℂ) * β₀) +
          β₀ * ((t : ℂ) * deriv f ((t : ℂ) * β₀))) (Icc 0 1) := by
        refine (hf_cont.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
          (fun t ht => hmem_R₀ β₀ (mem_ball_self hr_pos) t ht)).add ?_
        exact continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul
          (hf'_cont.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
            (fun t ht => hmem_R₀ β₀ (mem_ball_self hr_pos) t ht)))
      exact (hcont.mono (by rw [Set.uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_uIoc)
    (by
      refine Filter.Eventually.of_forall fun t ht β hβ => ?_
      rw [Set.uIoc_of_le zero_le_one] at ht
      have ht_cl : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
      have hm := hmem_R₀ β hβ t ht_cl
      have h1 : ‖f ((t : ℂ) * β)‖ ≤ max M₀ 0 := le_trans (hM₀ _ hm) (le_max_left _ _)
      have h2 : ‖deriv f ((t : ℂ) * β)‖ ≤ max M₁ 0 := le_trans (hM₁ _ hm) (le_max_left _ _)
      have hβ_le : ‖β‖ ≤ R₀ := by
        rw [mem_ball, dist_eq_norm] at hβ
        have := norm_sub_norm_le β β₀
        dsimp only [R₀]; linarith
      have ht_le : ‖(t : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg ht_cl.1]; exact ht_cl.2
      calc ‖f ((t : ℂ) * β) + β * ((t : ℂ) * deriv f ((t : ℂ) * β))‖
          ≤ ‖f ((t : ℂ) * β)‖ + ‖β * ((t : ℂ) * deriv f ((t : ℂ) * β))‖ := norm_add_le _ _
        _ = ‖f ((t : ℂ) * β)‖ + ‖β‖ * (‖(t : ℂ)‖ * ‖deriv f ((t : ℂ) * β)‖) := by
            rw [norm_mul, norm_mul]
        _ ≤ max M₀ 0 + R₀ * (1 * max M₁ 0) := by
            refine add_le_add h1 ?_
            have hmul1 : ‖(t : ℂ)‖ * ‖deriv f ((t : ℂ) * β)‖ ≤ 1 * max M₁ 0 :=
              mul_le_mul ht_le h2 (norm_nonneg _) zero_le_one
            exact mul_le_mul hβ_le hmul1 (by positivity) (by positivity)
        _ = M := by dsimp only [M]; ring)
    intervalIntegrable_const
    (by
      refine Filter.Eventually.of_forall fun t ht β hβ => ?_
      rw [Set.uIoc_of_le zero_le_one] at ht
      have ht_cl : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
      have hm : (t : ℂ) * β ∈ ball (0 : ℂ) R := hcl_sub (hmem_R₀ β hβ t ht_cl)
      have hf_at : HasDerivAt f (deriv f ((t : ℂ) * β)) ((t : ℂ) * β) :=
        (hf.differentiableAt (isOpen_ball.mem_nhds hm)).hasDerivAt
      have hlin : HasDerivAt (fun b : ℂ => (t : ℂ) * b) (t : ℂ) β := by
        simpa using (hasDerivAt_id β).const_mul (t : ℂ)
      have hcomp := hf_at.comp β hlin
      have hprod := (hasDerivAt_id β).mul hcomp
      refine hprod.congr_deriv ?_
      simp only [Function.comp_apply, id_eq]; ring)
  refine hleib.2.congr_deriv ?_
  have hftc : ∫ t in (0 : ℝ)..1, (f ((t : ℂ) * β₀) + β₀ * ((t : ℂ) * deriv f ((t : ℂ) * β₀))) =
      ((1 : ℝ) : ℂ) * f (((1 : ℝ) : ℂ) * β₀) - ((0 : ℝ) : ℂ) * f (((0 : ℝ) : ℂ) * β₀) := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => (t : ℂ) * f ((t : ℂ) * β₀))
      (f' := fun t : ℝ => f ((t : ℂ) * β₀) + β₀ * ((t : ℂ) * deriv f ((t : ℂ) * β₀)))
      (fun t ht => by
        rw [Set.uIcc_of_le zero_le_one] at ht
        have hm : (t : ℂ) * β₀ ∈ ball (0 : ℂ) R := hcl_sub (hmem_R₀ β₀ (mem_ball_self hr_pos) t ht)
        have hf_at : HasDerivAt f (deriv f ((t : ℂ) * β₀)) ((t : ℂ) * β₀) :=
          (hf.differentiableAt (isOpen_ball.mem_nhds hm)).hasDerivAt
        have ht_at : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
        have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * β₀) β₀ t := by
          simpa using ht_at.mul_const β₀
        have hcomp' : HasDerivAt (fun s : ℝ => f ((s : ℂ) * β₀)) (deriv f ((t : ℂ) * β₀) * β₀) t :=
          HasDerivAt.comp t hf_at hlin
        have hprod := ht_at.mul hcomp'
        refine hprod.congr_deriv ?_
        ring)
      hleib.1
  simpa using hftc

end VariationalGronwall

/-! ### Section B: Complex Moebius Polynomial Flow on |beta| < 1/2 -/

section ComplexMobiusFlow

lemma hasDerivWithinAt_critPoly_of_ode_complex {n : ℕ} (hn : 2 ≤ n) (β : ℂ)
    {γ : ℝ → Fin (n - 1) → ℂ} {S : Set ℝ} {s : ℝ}
    (hγ : HasDerivWithinAt γ (β • remCoeffs (γ s)) S s) (k : ℕ) :
    HasDerivWithinAt (fun t => (critPoly (γ t)).coeff k)
      (β * (critRHS (n - 1) (critPoly (γ s))).coeff k) S s := by
  have hfd := ((differentiable_critPoly_coeff hn k (γ s)).hasFDerivAt).restrictScalars ℝ
  have hcomp := hfd.comp_hasDerivWithinAt s hγ
  refine hcomp.congr_deriv ?_
  change fderiv ℂ (fun x : Fin (n - 1) → ℂ => (critPoly x).coeff k) (γ s) (β • remCoeffs (γ s)) = _
  rw [map_smul, smul_eq_mul, fderiv_critPoly_remCoeffs hn (γ s) k]

noncomputable def critVF_complex (m : ℕ) (β : ℂ) (y : Fin m → ℂ) : Fin m → ℂ :=
  fun k => β * (critRHS m (monicPoly m y)).coeff k

lemma contDiff_critVF_complex (m : ℕ) (β : ℂ) : ContDiff ℂ 1 (critVF_complex m β) := by
  rw [contDiff_pi]
  intro k
  unfold critVF_complex
  refine contDiff_const.mul ?_
  have h1 : ∀ r, ContDiff ℂ 2 (fun y : Fin m → ℂ => (monicPoly m y).coeff r) := by
    intro r
    simp_rw [coeff_monicPoly]
    split_ifs
    · exact contDiff_const
    · exact contDiff_apply ℂ ℂ _
    · exact contDiff_const
  have hder : ∀ r, ContDiff ℂ 2 (fun y : Fin m → ℂ => (derivative (monicPoly m y)).coeff r) := by
    intro r; simp_rw [coeff_derivative]; exact (h1 (r + 1)).mul contDiff_const
  have hRHS_eq : (fun y : Fin m → ℂ => (critRHS m (monicPoly m y)).coeff k) =
      fun y => -((X ^ 2 * derivative (monicPoly m y)).coeff k) +
        ((C (m : ℂ) * X - C ((monicPoly m y).coeff (m - 1))) * monicPoly m y).coeff k := by
    ext y; simp [critRHS]
  rw [hRHS_eq]
  have h2 : ContDiff ℂ 2 (fun y : Fin m → ℂ =>
      -((X ^ 2 * derivative (monicPoly m y)).coeff k) +
        ((C (m : ℂ) * X - C ((monicPoly m y).coeff (m - 1))) * monicPoly m y).coeff k) := by
    refine (contDiff_coeff_mul (fun _ => contDiff_const) hder k).neg.add
      (contDiff_coeff_mul (fun r => ?_) h1 k)
    simp_rw [coeff_sub, coeff_C_mul, coeff_X, coeff_C]
    exact contDiff_const.sub (by split_ifs <;> [exact h1 (m - 1); exact contDiff_const])
  exact h2.of_le (by norm_num)

noncomputable def mobiusC (β v : ℂ) (s : ℝ) : ℂ :=
  v / (1 - (s : ℂ) * β * v)

lemma norm_one_sub_ge_half {β v : ℂ} {s : ℝ}
    (hβ : ‖β‖ ≤ 1 / 2) (hv : ‖v‖ ≤ 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 / 2 : ℝ) ≤ ‖1 - (s : ℂ) * β * v‖ := by
  have hprod : ‖(s : ℂ) * β * v‖ ≤ 1 / 2 := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    calc s * ‖β‖ * ‖v‖ ≤ 1 * (1 / 2) * 1 := by
          refine mul_le_mul (mul_le_mul hs.2 hβ (norm_nonneg _) zero_le_one) hv (norm_nonneg _) (by positivity)
      _ = 1 / 2 := by ring
  have htri := norm_sub_norm_le (1 : ℂ) ((s : ℂ) * β * v)
  rw [norm_one] at htri
  linarith

lemma mobiusC_denom_ne_zero {β v : ℂ} {s : ℝ}
    (hβ : ‖β‖ ≤ 1 / 2) (hv : ‖v‖ ≤ 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    1 - (s : ℂ) * β * v ≠ 0 := by
  intro h0
  have := norm_one_sub_ge_half hβ hv hs
  rw [h0, norm_zero] at this
  linarith

lemma norm_mobiusC_le_two {β v : ℂ} {s : ℝ}
    (hβ : ‖β‖ ≤ 1 / 2) (hv : ‖v‖ ≤ 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖mobiusC β v s‖ ≤ 2 := by
  rw [mobiusC, norm_div]
  have hden := norm_one_sub_ge_half hβ hv hs
  rw [div_le_iff₀ (by linarith)]
  linarith

lemma hasDerivAt_mobiusC {β v : ℂ} {s : ℝ} (hden : 1 - (s : ℂ) * β * v ≠ 0) :
    HasDerivAt (mobiusC β v) (β * (mobiusC β v s) ^ 2) s := by
  have h1 : HasDerivAt (fun t : ℝ => (1 : ℂ) - (t : ℂ) * β * v) (-(β * v)) s := by
    have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) s := Complex.ofRealCLM.hasDerivAt
    have hmul : HasDerivAt (fun t : ℝ => (t : ℂ) * β * v) (β * v) s := by
      simpa [mul_assoc] using (ht.mul_const β).mul_const v
    exact hmul.const_sub 1
  have h2 := (hasDerivAt_const s v).div h1 hden
  refine h2.congr_deriv ?_
  simp only [mobiusC]
  field_simp [hden]
  ring

lemma critPoly_eq_mobiusC_of_ode {n : ℕ} (hn : 2 ≤ n) {β : ℂ} (hβ : ‖β‖ ≤ 1 / 2)
    {s₁ : ℝ} (hs₁ : s₁ ∈ Icc (0 : ℝ) 1)
    {γ : ℝ → Fin (n - 1) → ℂ}
    (hγ_ode : ∀ s ∈ Icc (0 : ℝ) s₁,
      HasDerivWithinAt γ (β • remCoeffs (γ s)) (Icc 0 s₁) s)
    {v : Fin (n - 1) → ℂ} (hv : ∀ j, ‖v j‖ ≤ 1)
    (hinit : critPoly (γ 0) = ∏ j : Fin (n - 1), (X - C (v j))) :
    ∀ s ∈ Icc (0 : ℝ) s₁, critPoly (γ s) = ∏ j : Fin (n - 1), (X - C (mobiusC β (v j) s)) := by
  let Mpoly : ℝ → ℂ[X] := fun s => ∏ j : Fin (n - 1), (X - C (mobiusC β (v j) s))
  let cvec : ℝ → Fin (n - 1) → ℂ := fun s k => (critPoly (γ s)).coeff k
  let mvec : ℝ → Fin (n - 1) → ℂ := fun s k => (Mpoly s).coeff k
  have hc_mon : ∀ s, (critPoly (γ s)).Monic := fun s => Matrix.charpoly_monic _
  have hc_deg : ∀ s, (critPoly (γ s)).natDegree = n - 1 := by
    intro s; rw [critPoly, critPolyOfPoly, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hm_mon : ∀ s, (Mpoly s).Monic := fun s => monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have hm_deg : ∀ s, (Mpoly s).natDegree = n - 1 := by
    intro s; rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)]; simp
  have hc_deriv : ∀ s ∈ Icc (0 : ℝ) s₁,
      HasDerivWithinAt cvec (critVF_complex (n - 1) β (cvec s)) (Icc 0 s₁) s := by
    intro s hs
    rw [hasDerivWithinAt_pi]
    intro k
    have h1 := hasDerivWithinAt_critPoly_of_ode_complex hn β (hγ_ode s hs) k
    have hmp : monicPoly (n - 1) (cvec s) = critPoly (γ s) :=
      monicPoly_of_monic (hc_mon s) (hc_deg s)
    have hder_eq : critVF_complex (n - 1) β (cvec s) k =
        β * (critRHS (n - 1) (critPoly (γ s))).coeff k := by
      dsimp only [critVF_complex]; rw [hmp]
    rw [hder_eq]; exact h1
  have hm_deriv : ∀ s ∈ Icc (0 : ℝ) s₁,
      HasDerivAt mvec (critVF_complex (n - 1) β (mvec s)) s := by
    intro s hs
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, le_trans hs.2 hs₁.2⟩
    rw [hasDerivAt_pi]
    intro k
    have h1 := hasDerivAt_prod_X_sub_C_of_sq Finset.univ (w := fun j => mobiusC β (v j))
      (c := β) (s := s) (fun j _ => hasDerivAt_mobiusC (mobiusC_denom_ne_zero hβ (hv j) hs01)) k
    have hmp : monicPoly (n - 1) (mvec s) = Mpoly s :=
      monicPoly_of_monic (hm_mon s) (hm_deg s)
    have hcm1 : (Mpoly s).coeff (n - 1 - 1) = -∑ j : Fin (n - 1), mobiusC β (v j) s := by
      have := prod_X_sub_C_coeff_sub_one Finset.univ (fun j : Fin (n - 1) => mobiusC β (v j) s)
        (by simp; omega)
      simpa [Mpoly] using this
    refine h1.congr_deriv ?_
    simp only [critVF_complex, hmp, critRHS, Finset.card_univ, Fintype.card_fin, hcm1, map_neg,
      sub_neg_eq_add]
    rfl
  have hc_cont : ContinuousOn cvec (Icc 0 s₁) := fun s hs => (hc_deriv s hs).continuousWithinAt
  have hm_cont : ContinuousOn mvec (Icc 0 s₁) := fun s hs => (hm_deriv s hs).continuousAt.continuousWithinAt
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hc_cont
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hm_cont
  let B : ℝ := max (max B₁ B₂) 1
  obtain ⟨K, hK⟩ := lipschitzOnWith_closedBall_of_contDiff (contDiff_critVF_complex (n - 1) β) 0 B
  have huniq := ODE_solution_unique_of_mem_Icc_right
    (v := fun _ => critVF_complex (n - 1) β) (s := fun _ => closedBall 0 B)
    (f := cvec) (g := mvec) (K := K) (a := 0) (b := s₁)
    (fun _ _ => hK)
    hc_cont
    (fun s hs => by
      have hs_cl : s ∈ Icc (0 : ℝ) s₁ := Ico_subset_Icc_self hs
      have hsub_nhds : Icc s s₁ ∈ 𝓝[Ici s] s := Icc_mem_nhdsGE_of_mem ⟨le_rfl, hs.2⟩
      exact ((hc_deriv s hs_cl).mono (Icc_subset_Icc_left hs.1)).mono_of_mem_nhdsWithin hsub_nhds)
    (fun s hs => by
      rw [mem_closedBall_zero_iff]
      exact le_trans (hB₁ s (Ico_subset_Icc_self hs)) (le_trans (le_max_left _ _) (le_max_left _ _)))
    hm_cont
    (fun s hs => (hm_deriv s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (fun s hs => by
      rw [mem_closedBall_zero_iff]
      exact le_trans (hB₂ s (Ico_subset_Icc_self hs)) (le_trans (le_max_right _ _) (le_max_left _ _)))
    (by
      ext k
      dsimp only [cvec, mvec, Mpoly]
      rw [hinit]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      simp [mobiusC])
  intro s hs
  have heq : cvec s = mvec s := huniq hs
  change critPoly (γ s) = Mpoly s
  rw [← monicPoly_of_monic (hc_mon s) (hc_deg s), ← monicPoly_of_monic (hm_mon s) (hm_deg s)]
  exact congr_arg (monicPoly (n - 1)) heq

lemma exists_complex_mobius_flow {n : ℕ} (hn : 2 ≤ n) (F : ℂ[X])
    (hFm : F.Monic) (hFd : F.natDegree = n) (hFc : F.coeff (n - 1) = 0)
    (hFcv : ∀ x : ℂ, F.derivative.IsRoot x → ‖F.eval x‖ ≤ 1) :
    ∃ (R : ℝ) (α : ℂ → Fin (n - 1) → ℂ),
      0 ≤ R ∧
      α 0 = coeffsOf n F ∧
      (∀ β ∈ closedBall (0 : ℂ) (1 / 2), ‖α β‖ ≤ R) ∧
      (∀ β ∈ ball (0 : ℂ) (1 / 2), HasDerivAt α (remCoeffs (α β)) β) := by
  let a₀ : Fin (n - 1) → ℂ := coeffsOf n F
  have hpolyF : polyOf a₀ = F := polyOf_coeffsOf hn hFm hFd hFc
  obtain ⟨cF, hcF⟩ := exists_roots_prod_of_monic (monic_monicDeriv hn hFm hFd) (natDegree_monicDeriv hn hFm hFd)
  let v : Fin (n - 1) → ℂ := fun j => F.eval (cF j)
  have hv : ∀ j, ‖v j‖ ≤ 1 := by
    intro j
    apply hFcv (cF j)
    have h1 : (monicDeriv n F).eval (cF j) = 0 := by
      rw [hcF, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    rw [monicDeriv, eval_mul, eval_C] at h1
    exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
  have hcritF : critPoly a₀ = ∏ j : Fin (n - 1), (X - C (v j)) := by
    change critPolyOfPoly n (polyOf a₀) = _
    rw [hpolyF, critPolyOfPoly_eq_prod hn hFm hFd hcF]
  obtain ⟨R, hR_nn, hR_bound⟩ := exists_coeff_bound_of_critVal_bound hn (by norm_num : (0 : ℝ) ≤ 2)
  have hR1_nn : 0 ≤ R + 1 := by linarith
  have ha₀_norm : ‖a₀‖ ≤ R := by
    apply hR_bound a₀
    intro c hc
    rw [hpolyF] at hc ⊢
    exact le_trans (hFcv c hc) (by norm_num)
  have hrem_cd1 : ContDiff ℂ 1 (remCoeffs (n := n)) := (contDiff_remCoeffs hn).of_le (by norm_num)
  obtain ⟨K₀, hK₀⟩ := lipschitzOnWith_closedBall_of_contDiff hrem_cd1 0 (R + 1)
  obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall (0 : Fin (n - 1) → ℂ) (R + 1)).exists_bound_of_continuousOn
    hrem_cd1.continuous.continuousOn
  let L : NNReal := ⟨max L₀ 1, le_trans zero_le_one (le_max_right _ _)⟩
  have hexists_γ : ∀ β ∈ closedBall (0 : ℂ) (1 / 2),
      ∃ γ : ℝ → Fin (n - 1) → ℂ,
        γ 0 = a₀ ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ R) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (β • remCoeffs (γ t)) (Icc 0 1) t) := by
    intro β hβ
    rw [mem_closedBall_zero_iff] at hβ
    let V_cut : (Fin (n - 1) → ℂ) → (Fin (n - 1) → ℂ) := fun a => β • remCoeffs (clampVec (R + 1) a)
    have hV_bound : ∀ a, ‖V_cut a‖ ≤ L := by
      intro a
      rw [norm_smul]
      have h1 : ‖remCoeffs (clampVec (R + 1) a)‖ ≤ L :=
        le_trans (hL₀ _ (clampVec_mem_closedBall hR1_nn a)) (le_max_left _ _)
      exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith)) h1
    have hV_lip : LipschitzWith (K₀ * 2) V_cut := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro a b
      rw [dist_eq_norm, ← smul_sub, norm_smul]
      have h1 := hK₀.dist_le_mul _ (clampVec_mem_closedBall hR1_nn a) _ (clampVec_mem_closedBall hR1_nn b)
      have h2 := (lipschitzWith_clampVec (m := n - 1) hR1_nn).dist_le_mul a b
      rw [dist_eq_norm] at h1
      calc ‖β‖ * ‖remCoeffs (clampVec (R + 1) a) - remCoeffs (clampVec (R + 1) b)‖
          ≤ 1 * ((K₀ : ℝ) * (2 * dist a b)) :=
            mul_le_mul (by linarith) (le_trans h1 (mul_le_mul_of_nonneg_left h2 K₀.coe_nonneg))
              (norm_nonneg _) zero_le_one
        _ = ((K₀ * 2 : NNReal) : ℝ) * dist a b := by push_cast; ring
    have hPL : IsPicardLindelof (fun _ => V_cut) (tmin := (0 : ℝ)) (tmax := 1)
        ⟨0, left_mem_Icc.mpr zero_le_one⟩ a₀ L 0 L (K₀ * 2) := by
      refine IsPicardLindelof.of_time_independent (fun x _ => hV_bound x) hV_lip.lipschitzOnWith ?_
      simp
    obtain ⟨γ_fs, hγ_fix⟩ := ODE.FunSpace.exists_isFixedPt_next hPL (mem_closedBall_self le_rfl)
    let γ : ℝ → Fin (n - 1) → ℂ := γ_fs.compProj
    have hγ_cont : Continuous γ := ODE.FunSpace.continuous_compProj γ_fs
    have hγ_picard : ∀ t ∈ Icc (0 : ℝ) 1, γ t = ODE.picard (fun _ => V_cut) 0 a₀ γ t := by
      intro t ht
      have h1 := congr_arg (fun f : ODE.FunSpace _ _ _ _ => f.compProj t) hγ_fix
      dsimp only [γ]
      rw [← h1, ODE.FunSpace.compProj_apply, ODE.FunSpace.next_apply, projIcc_of_mem _ ht]
    have hγ0 : γ 0 = a₀ := by
      rw [hγ_picard 0 (left_mem_Icc.mpr zero_le_one), ODE.picard_apply₀]
    have hγ_deriv_cut : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (V_cut (γ s)) (Icc 0 1) s := by
      intro s hs
      have hpic := ODE.hasDerivWithinAt_picard_Icc (E := Fin (n - 1) → ℂ)
        (f := fun _ => V_cut) (tmin := 0) (tmax := 1) (t₀ := 0) (u := univ)
        (left_mem_Icc.mpr zero_le_one)
        (hV_lip.continuous.comp _root_.continuous_snd).continuousOn
        hγ_cont.continuousOn (fun _ _ => mem_univ _) a₀ hs
      exact hpic.congr (fun t ht => hγ_picard t ht) (hγ_picard s hs)
    let S_good : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | ∀ t ∈ Icc 0 s, ‖γ t‖ ≤ R + 1}
    have h0_mem : (0 : ℝ) ∈ S_good := by
      refine ⟨left_mem_Icc.mpr zero_le_one, fun t ht => ?_⟩
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      rw [ht0, hγ0]; linarith
    have hS_bdd : BddAbove S_good := ⟨1, fun s hs => hs.1.2⟩
    let s₁ : ℝ := sSup S_good
    have hs₁_mem_Icc : s₁ ∈ Icc (0 : ℝ) 1 := by
      refine ⟨le_csSup hS_bdd h0_mem, csSup_le ⟨0, h0_mem⟩ (fun s hs => hs.1.2)⟩
    have hs₁_mem_S : s₁ ∈ S_good := by
      refine ⟨hs₁_mem_Icc, fun t ht => ?_⟩
      by_cases hts : t < s₁
      · obtain ⟨s, hs_mem, hs_gt⟩ := exists_lt_of_lt_csSup ⟨0, h0_mem⟩ hts
        exact hs_mem.2 t ⟨ht.1, le_of_lt hs_gt⟩
      · have hteq : t = s₁ := le_antisymm ht.2 (not_lt.mp hts)
        subst hteq
        by_contra hgt
        push Not at hgt
        have hev : ∀ᶠ u in nhds s₁, R + 1 < ‖γ u‖ :=
          hγ_cont.norm.continuousAt.eventually (Ioi_mem_nhds hgt)
        rw [Metric.eventually_nhds_iff] at hev
        obtain ⟨δ, hδ_pos, hδ⟩ := hev
        obtain ⟨s, hs_mem, hs_gt⟩ := exists_lt_of_lt_csSup ⟨0, h0_mem⟩ (sub_lt_self s₁ hδ_pos)
        have hdist_s : dist s s₁ < δ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_csSup hS_bdd hs_mem))]
          linarith
        have h1 := hδ hdist_s
        have h2 := hs_mem.2 s ⟨hs_mem.1.1, le_rfl⟩
        linarith
    have hγ_ode_s₁ : ∀ s ∈ Icc (0 : ℝ) s₁, HasDerivWithinAt γ (β • remCoeffs (γ s)) (Icc 0 s₁) s := by
      intro s hs
      have hs_01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, le_trans hs.2 hs₁_mem_Icc.2⟩
      have h1 := (hγ_deriv_cut s hs_01).mono (Icc_subset_Icc_right hs₁_mem_Icc.2)
      have hclamp : V_cut (γ s) = β • remCoeffs (γ s) := by
        dsimp only [V_cut]; rw [clampVec_of_norm_le (hs₁_mem_S.2 s hs)]
      rwa [hclamp] at h1
    have hcrit_s₁ := critPoly_eq_mobiusC_of_ode hn hβ hs₁_mem_Icc hγ_ode_s₁ hv (by rw [hγ0]; exact hcritF)
    have hnorm_s₁ : ∀ s ∈ Icc (0 : ℝ) s₁, ‖γ s‖ ≤ R := by
      intro s hs
      apply hR_bound (γ s)
      intro c hc
      obtain ⟨cs, hcs⟩ := exists_roots_prod_of_monic
        (monic_monicDeriv hn (monic_polyOf hn (γ s)) (natDegree_polyOf hn (γ s)))
        (natDegree_monicDeriv hn (monic_polyOf hn (γ s)) (natDegree_polyOf hn (γ s)))
      have hc_mem : ∃ i : Fin (n - 1), c = cs i := by
        have h1 : (monicDeriv n (polyOf (γ s))).eval c = 0 := by
          rw [monicDeriv, eval_mul, eval_C, hc, mul_zero]
        rw [hcs, eval_prod, Finset.prod_eq_zero_iff] at h1
        obtain ⟨i, _, hi⟩ := h1
        exact ⟨i, sub_eq_zero.mp (by simpa using hi)⟩
      obtain ⟨i, rfl⟩ := hc_mem
      have hprod := critPolyOfPoly_eq_prod hn (monic_polyOf hn (γ s)) (natDegree_polyOf hn (γ s)) hcs
      have hev : (critPoly (γ s)).eval ((polyOf (γ s)).eval (cs i)) = 0 := by
        change (critPolyOfPoly n (polyOf (γ s))).eval _ = 0
        rw [hprod, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      rw [hcrit_s₁ s hs, eval_prod, Finset.prod_eq_zero_iff] at hev
      obtain ⟨j, _, hj⟩ := hev
      have hval : (polyOf (γ s)).eval (cs i) = mobiusC β (v j) s := sub_eq_zero.mp (by simpa using hj)
      rw [hval]
      exact norm_mobiusC_le_two hβ (hv j) ⟨hs.1, le_trans hs.2 hs₁_mem_Icc.2⟩
    have hs₁_one : s₁ = 1 := by
      by_contra hne1
      have hlt1 : s₁ < 1 := lt_of_le_of_ne hs₁_mem_Icc.2 hne1
      have hlt : ‖γ s₁‖ < R + 1 := by linarith [hnorm_s₁ s₁ ⟨hs₁_mem_Icc.1, le_rfl⟩]
      have hev : ∀ᶠ u in nhds s₁, ‖γ u‖ < R + 1 :=
        hγ_cont.norm.continuousAt.eventually (Iio_mem_nhds hlt)
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ_pos, hδ⟩ := hev
      let s₂ : ℝ := min 1 (s₁ + δ / 2)
      have hs₂_gt : s₁ < s₂ := lt_min hlt1 (by linarith)
      have hs₂_mem : s₂ ∈ S_good := by
        refine ⟨⟨le_trans hs₁_mem_Icc.1 (le_of_lt hs₂_gt), min_le_left _ _⟩, fun t ht => ?_⟩
        by_cases hts : t ≤ s₁
        · exact hs₁_mem_S.2 t ⟨ht.1, hts⟩
        · have hdist : dist t s₁ < δ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (not_le.mp hts))]
            have : t ≤ s₁ + δ / 2 := le_trans ht.2 (min_le_right _ _)
            linarith
          exact le_of_lt (hδ hdist)
      exact not_lt_of_ge (le_csSup hS_bdd hs₂_mem) hs₂_gt
    rw [hs₁_one] at hnorm_s₁ hγ_ode_s₁
    exact ⟨γ, hγ0, hnorm_s₁, hγ_ode_s₁⟩
  let γ_fun : ℂ → ℝ → Fin (n - 1) → ℂ := fun β =>
    if hβ : β ∈ closedBall (0 : ℂ) (1 / 2) then Classical.choose (hexists_γ β hβ) else fun _ => a₀
  have hγ_spec : ∀ β (hβ : β ∈ closedBall (0 : ℂ) (1 / 2)),
      γ_fun β 0 = a₀ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ‖γ_fun β t‖ ≤ R) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (γ_fun β) (β • remCoeffs (γ_fun β t)) (Icc 0 1) t) := by
    intro β hβ
    simp only [γ_fun, dif_pos hβ]
    exact Classical.choose_spec (hexists_γ β hβ)
  let α : ℂ → Fin (n - 1) → ℂ := fun β => γ_fun β 1
  have hα0 : α 0 = a₀ := by
    have h0_mem : (0 : ℂ) ∈ closedBall (0 : ℂ) (1 / 2) := mem_closedBall_self (by norm_num)
    have hspec := hγ_spec 0 h0_mem
    have hderiv0 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (γ_fun 0) 0 (Icc 0 1) t := by
      intro t ht; simpa using hspec.2.2 t ht
    have hconst : γ_fun 0 1 = γ_fun 0 0 :=
      (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
        (fun t ht => (hderiv0 t ht).differentiableWithinAt)
        (fun t ht => by
          rw [(hderiv0 t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
          simp)
        (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
    rw [← hspec.1]; exact hconst
  let G : ℂ × (Fin (n - 1) → ℂ) → (Fin (n - 1) → ℂ) := fun p => remCoeffs p.2
  have hG_cd2 : ContDiff ℂ 2 G := (contDiff_remCoeffs hn).comp contDiff_snd
  have hG_cd1 : ContDiff ℂ 1 G := hG_cd2.of_le (by norm_num)
  have hG'_cd1 : ContDiff ℂ 1 (fderiv ℂ G) := hG_cd2.fderiv_right (by norm_num)
  let S_comp : Set (ℂ × (Fin (n - 1) → ℂ)) := closedBall (0 : ℂ) (1 / 2) ×ˢ closedBall (0 : Fin (n - 1) → ℂ) R
  have hS_sub : S_comp ⊆ closedBall (0 : ℂ × (Fin (n - 1) → ℂ)) (max (1 / 2) R) := by
    intro p hp
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le (le_trans (mem_closedBall_zero_iff.mp hp.1) (le_max_left _ _))
      (le_trans (mem_closedBall_zero_iff.mp hp.2) (le_max_right _ _))
  obtain ⟨L_G, hL_G⟩ := lipschitzOnWith_closedBall_of_contDiff hG_cd1 0 (max (1 / 2) R)
  obtain ⟨L_D, hL_D⟩ := lipschitzOnWith_closedBall_of_contDiff hG'_cd1 0 (max (1 / 2) R)
  obtain ⟨M_G0, hM_G0⟩ := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn
    hG_cd1.continuous.continuousOn
  obtain ⟨M_D0, hM_D0⟩ := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn
    hG'_cd1.continuous.continuousOn
  refine ⟨R, α, hR_nn.le, hα0, fun β hβ => (hγ_spec β hβ).2.1 1 (right_mem_Icc.mpr zero_le_one), ?_⟩
  intro β₀ hβ₀
  exact hasDerivAt_radial_ode_solution (G := G) (r₁ := 1 / 2) (C := R) (by norm_num) hR_nn.le
    (le_max_right M_G0 0) (le_max_right M_D0 0)
    (fun p _ => hG_cd1.differentiable (by simp) p)
    (fun p hp => le_trans (hM_G0 p hp) (le_max_left _ _))
    (fun p hp => le_trans (hM_D0 p hp) (le_max_left _ _))
    (hL_G.mono hS_sub) (hL_D.mono hS_sub)
    (fun β hβ => (hγ_spec β hβ).1)
    (fun β hβ t ht => (hγ_spec β hβ).2.1 t ht)
    (fun β hβ t ht => (hγ_spec β hβ).2.2 t ht)
    hβ₀

lemma complex_flow_eq_P1 {n : ℕ} (hn : 2 ≤ n) {τ : ℝ} (hτ : 0 < τ) (hτ_lt : τ < 1 / 2)
    {F : ℂ[X]} (hFm : F.Monic) (hFd : F.natDegree = n) (hFc : F.coeff (n - 1) = 0)
    {P : ℝ → ℂ[X]} (hP0 : P 0 = F)
    (hflow : ∀ s ∈ Icc (0 : ℝ) 1, (P s).Monic ∧ (P s).natDegree = n ∧
      ∀ k : ℕ, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
        (Complex.I * (τ : ℂ) * ((P s) ^ 2 % derivative (P s)).coeff k) (Icc 0 1) s)
    {α : ℂ → Fin (n - 1) → ℂ} (hα0 : α 0 = coeffsOf n F)
    (hα_deriv : ∀ β ∈ ball (0 : ℂ) (1 / 2), HasDerivAt α (remCoeffs (α β)) β) :
    polyOf (α (Complex.I * (τ : ℂ))) = P 1 := by
  have hPc : ∀ s ∈ Icc (0 : ℝ) 1, (P s).coeff (n - 1) = 0 := by
    have hderiv0 : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t : ℝ => (P t).coeff (n - 1)) 0 (Icc 0 1) s := by
      intro s hs
      have h1 := (hflow s hs).2.2 (n - 1)
      have hrem0 : ((P s) ^ 2 % derivative (P s)).coeff (n - 1) = 0 := by
        rw [Polynomial.mod_def, ← monicDeriv_eq_mul_inv_leadingCoeff hn (hflow s hs).1 (hflow s hs).2.1]
        have hmon := monic_monicDeriv hn (hflow s hs).1 (hflow s hs).2.1
        have hdeg := natDegree_monicDeriv hn (hflow s hs).1 (hflow s hs).2.1
        by_cases h0 : (P s) ^ 2 %ₘ monicDeriv n (P s) = 0
        · rw [h0, coeff_zero]
        · have hlt : ((P s) ^ 2 %ₘ monicDeriv n (P s)).natDegree < n - 1 := by
            rw [← hdeg]
            exact (natDegree_lt_iff_degree_lt h0).mpr
              (by rw [← degree_eq_natDegree hmon.ne_zero]; exact degree_modByMonic_lt _ hmon)
          exact coeff_eq_zero_of_natDegree_lt hlt
      rwa [hrem0, mul_zero] at h1
    intro s hs
    have hconst := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun t ht => (hderiv0 t ht).differentiableWithinAt)
      (fun t ht => by
        rw [(hderiv0 t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
        simp)
      hs (left_mem_Icc.mpr zero_le_one)
    rw [hconst, hP0, hFc]
  let f₁ : ℝ → Fin (n - 1) → ℂ := fun s => coeffsOf n (P s)
  let f₂ : ℝ → Fin (n - 1) → ℂ := fun s => α ((s : ℂ) * (Complex.I * (τ : ℂ)))
  let V : (Fin (n - 1) → ℂ) → (Fin (n - 1) → ℂ) := fun a => (Complex.I * (τ : ℂ)) • remCoeffs a
  have hf₁_ode : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f₁ (V (f₁ s)) (Icc 0 1) s := by
    intro s hs
    rw [hasDerivWithinAt_pi]
    intro k
    have hpoly : polyOf (f₁ s) = P s := polyOf_coeffsOf hn (hflow s hs).1 (hflow s hs).2.1 (hPc s hs)
    have h1 := (hflow s hs).2.2 k
    simpa [f₁, V, remCoeffs, coeffsOf, hpoly] using h1
  have hf₂_ode : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f₂ (V (f₂ s)) s := by
    intro s hs
    have hmem : (s : ℂ) * (Complex.I * (τ : ℂ)) ∈ ball (0 : ℂ) (1 / 2) := by
      rw [mem_ball_zero_iff, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I,
        Complex.norm_real, Real.norm_of_nonneg hs.1, Real.norm_of_nonneg hτ.le, one_mul]
      calc s * τ ≤ 1 * τ := mul_le_mul_of_nonneg_right hs.2 hτ.le
        _ < 1 / 2 := by linarith
    have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) * (Complex.I * (τ : ℂ))) (Complex.I * (τ : ℂ)) s := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const (Complex.I * (τ : ℂ))
    have hfd := ((hα_deriv _ hmem).hasFDerivAt).restrictScalars ℝ
    have hcomp := hfd.comp_hasDerivAt s hlin
    refine hcomp.congr_deriv ?_
    change (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (remCoeffs (f₂ s))) (Complex.I * (τ : ℂ)) = V (f₂ s)
    simp [V]
  have hf₁_cont : ContinuousOn f₁ (Icc 0 1) := fun s hs => (hf₁_ode s hs).continuousWithinAt
  have hf₂_cont : ContinuousOn f₂ (Icc 0 1) := fun s hs => (hf₂_ode s hs).continuousAt.continuousWithinAt
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hf₁_cont
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hf₂_cont
  let B : ℝ := max (max B₁ B₂) 1
  have hrem_cd1 : ContDiff ℂ 1 (remCoeffs (n := n)) := (contDiff_remCoeffs hn).of_le (by norm_num)
  have hV_cd : ContDiff ℂ 1 V := hrem_cd1.const_smul (Complex.I * (τ : ℂ))
  obtain ⟨K, hK⟩ := lipschitzOnWith_closedBall_of_contDiff hV_cd 0 B
  have huniq := ODE_solution_unique_of_mem_Icc_right
    (v := fun _ => V) (s := fun _ => closedBall 0 B)
    (f := f₁) (g := f₂) (K := K) (a := 0) (b := 1)
    (fun _ _ => hK)
    hf₁_cont
    (fun s hs => by
      have hs_cl : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
      have hsub_nhds : Icc s 1 ∈ 𝓝[Ici s] s := Icc_mem_nhdsGE_of_mem ⟨le_rfl, hs.2⟩
      exact ((hf₁_ode s hs_cl).mono (Icc_subset_Icc_left hs.1)).mono_of_mem_nhdsWithin hsub_nhds)
    (fun s hs => by
      rw [mem_closedBall_zero_iff]
      exact le_trans (hB₁ s (Ico_subset_Icc_self hs)) (le_trans (le_max_left _ _) (le_max_left _ _)))
    hf₂_cont
    (fun s hs => (hf₂_ode s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (fun s hs => by
      rw [mem_closedBall_zero_iff]
      exact le_trans (hB₂ s (Ico_subset_Icc_self hs)) (le_trans (le_max_right _ _) (le_max_left _ _)))
    (by simp [f₁, f₂, hP0, hα0])
  have h1 : f₁ 1 = f₂ 1 := huniq (right_mem_Icc.mpr zero_le_one)
  have hpoly1 : polyOf (f₁ 1) = P 1 :=
    polyOf_coeffsOf hn (hflow 1 (right_mem_Icc.mpr zero_le_one)).1
      (hflow 1 (right_mem_Icc.mpr zero_le_one)).2.1 (hPc 1 (right_mem_Icc.mpr zero_le_one))
  rw [← hpoly1, h1]
  simp [f₂]

end ComplexMobiusFlow

/-! ### Section C: Quotient Polynomial qPoly and Regularity -/

section QuotientPoly

noncomputable def qPoly (n : ℕ) (p : ℂ[X]) : ℂ[X] :=
  C ((n : ℂ)⁻¹) * (p ^ 2 /ₘ monicDeriv n p)

lemma sq_eq_mod_add_derivative_mul_qPoly {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hm : p.Monic) (hd : p.natDegree = n) :
    p ^ 2 = p ^ 2 % derivative p + derivative p * qPoly n p := by
  have hdiv := Polynomial.modByMonic_add_div (p ^ 2) (monicDeriv n p)
  have hmod : p ^ 2 % derivative p = p ^ 2 %ₘ monicDeriv n p := by
    rw [Polynomial.mod_def, ← monicDeriv_eq_mul_inv_leadingCoeff hn hm hd]
  rw [hmod]
  conv_lhs => rw [← hdiv]
  congr 1
  unfold qPoly monicDeriv
  ring

lemma natDegree_divByMonic_monicDeriv_le {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hm : p.Monic) (hd : p.natDegree = n) :
    (p ^ 2 /ₘ monicDeriv n p).natDegree ≤ n + 1 := by
  have hmon := monic_monicDeriv hn hm hd
  have hdeg := natDegree_monicDeriv hn hm hd
  have h1 := Polynomial.natDegree_divByMonic (p ^ 2) hmon
  have hsq : (p ^ 2).natDegree = 2 * n := by rw [Polynomial.natDegree_pow, hd]
  rw [h1, hsq, hdeg]
  omega

lemma natDegree_qPoly_le {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hm : p.Monic) (hd : p.natDegree = n) :
    (qPoly n p).natDegree ≤ n + 1 := by
  unfold qPoly
  exact le_trans (natDegree_C_mul_le _ _) (natDegree_divByMonic_monicDeriv_le hn hm hd)

lemma contDiff_qPoly_coeff {n : ℕ} (hn : 2 ≤ n) :
    ∀ k : ℕ, ContDiff ℂ 2 (fun a : Fin (n - 1) → ℂ => (qPoly n (polyOf a)).coeff k) := by
  let qraw : (Fin (n - 1) → ℂ) → ℂ[X] := fun a => (polyOf a) ^ 2 /ₘ monicDeriv n (polyOf a)
  have hqraw : ∀ d : ℕ, ∀ k : ℕ, n + 2 - d ≤ k →
      ContDiff ℂ 2 (fun a : Fin (n - 1) → ℂ => (qraw a).coeff k) := by
    intro d
    induction d with
    | zero =>
      intro k hk
      have h0 : (fun a : Fin (n - 1) → ℂ => (qraw a).coeff k) = fun _ => 0 := by
        ext a
        apply coeff_eq_zero_of_natDegree_lt
        dsimp only [qraw]
        have := natDegree_divByMonic_monicDeriv_le hn (monic_polyOf hn a) (natDegree_polyOf hn a)
        omega
      rw [h0]
      exact contDiff_const
    | succ d ih =>
      intro k hk
      by_cases hk_ge : n + 2 - d ≤ k
      · exact ih k hk_ge
      · have heq : (fun a : Fin (n - 1) → ℂ => (qraw a).coeff k) =
            fun a => (polyOf a * polyOf a).coeff ((n - 1) + k) -
              ∑ j ∈ Finset.range (n - 1), (monicDeriv n (polyOf a)).coeff j * (qraw a).coeff ((n - 1) + k - j) := by
          ext a
          rw [← sq]
          have hm := monic_polyOf hn a
          have hd := natDegree_polyOf hn a
          have hmon := monic_monicDeriv hn hm hd
          have hdeg := natDegree_monicDeriv hn hm hd
          have hdiv := Polynomial.modByMonic_add_div ((polyOf a) ^ 2) (monicDeriv n (polyOf a))
          have hrem0 : ((polyOf a) ^ 2 %ₘ monicDeriv n (polyOf a)).coeff ((n - 1) + k) = 0 := by
            by_cases h0 : (polyOf a) ^ 2 %ₘ monicDeriv n (polyOf a) = 0
            · rw [h0, coeff_zero]
            · have hlt : ((polyOf a) ^ 2 %ₘ monicDeriv n (polyOf a)).natDegree < n - 1 := by
                rw [← hdeg]
                exact (natDegree_lt_iff_degree_lt h0).mpr
                  (by rw [← degree_eq_natDegree hmon.ne_zero]; exact degree_modByMonic_lt _ hmon)
              exact coeff_eq_zero_of_natDegree_lt (by omega)
          have hcoeff := congr_arg (fun P : ℂ[X] => P.coeff ((n - 1) + k)) hdiv
          rw [coeff_add, hrem0, zero_add] at hcoeff
          rw [← hcoeff, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
            (monicDeriv n (polyOf a)).coeff i * (qraw a).coeff j)]
          have hsub : Finset.range (n - 1 + k + 1) =
              (Finset.range (n - 1) ∪ {n - 1}) ∪ Finset.Ico n (n - 1 + k + 1) := by
            ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
            omega
          rw [hsub, Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
          · have htop : (monicDeriv n (polyOf a)).coeff (n - 1) = 1 := by
              rw [← hdeg]; exact hmon.leadingCoeff
            have htail : ∑ x ∈ Finset.Ico n (n - 1 + k + 1),
                (monicDeriv n (polyOf a)).coeff x * (qraw a).coeff (n - 1 + k - x) = 0 := by
              apply Finset.sum_eq_zero
              intro x hx
              rw [Finset.mem_Ico] at hx
              rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
            rw [htop, one_mul, Nat.add_sub_cancel_left, htail, add_zero]
            ring
          · rw [Finset.disjoint_singleton_right, Finset.mem_range]; omega
          · rw [Finset.disjoint_left]
            intro x hx hx2
            simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton] at hx
            rw [Finset.mem_Ico] at hx2
            omega
        rw [heq]
        refine (contDiff_coeff_mul (contDiff_polyOf_coeff hn) (contDiff_polyOf_coeff hn) ((n - 1) + k)).sub ?_
        refine ContDiff.sum fun j hj => ?_
        rw [Finset.mem_range] at hj
        have hmd : ContDiff ℂ 2 (fun a : Fin (n - 1) → ℂ => (monicDeriv n (polyOf a)).coeff j) := by
          simp_rw [coeff_monicDeriv]
          exact contDiff_const.mul ((contDiff_polyOf_coeff hn (j + 1)).mul contDiff_const)
        exact hmd.mul (ih ((n - 1) + k - j) (by omega))
  intro k
  simp_rw [qPoly, coeff_C_mul]
  exact contDiff_const.mul (hqraw (n + 2) k (by omega))

end QuotientPoly

/-! ### Section D: Regularity of Q and Source Flow Phi_beta(z) -/

section SourceFlowAndU

lemma norm_le_of_eval_le {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]} (hm : p.Monic) (hd : p.natDegree = n)
    {R B : ℝ} (hR : 0 ≤ R) (hcoeff : ∀ k < n, ‖p.coeff k‖ ≤ R) {w : ℂ} (hw : ‖p.eval w‖ ≤ B) :
    ‖w‖ ≤ max 1 ((n : ℝ) * R + B) := by
  by_cases hw1 : ‖w‖ ≤ 1
  · exact le_trans hw1 (le_max_left _ _)
  · push Not at hw1
    have hw_pos : 0 < ‖w‖ := lt_trans zero_lt_one hw1
    have hpow_pos : 0 < ‖w‖ ^ (n - 1) := pow_pos hw_pos _
    have heval : p.eval w = w ^ n + ∑ k ∈ Finset.range n, p.coeff k * w ^ k := by
      rw [Polynomial.eval_eq_sum_range, hd, Finset.sum_range_succ, ← hd, hm.coeff_natDegree, one_mul, add_comm]
    have hwn : ‖w‖ ^ n ≤ B + ∑ k ∈ Finset.range n, R * ‖w‖ ^ (n - 1) := by
      have h1 : w ^ n = p.eval w - ∑ k ∈ Finset.range n, p.coeff k * w ^ k := by
        rw [heval]; ring
      calc ‖w‖ ^ n = ‖w ^ n‖ := (norm_pow w n).symm
        _ ≤ ‖p.eval w‖ + ‖∑ k ∈ Finset.range n, p.coeff k * w ^ k‖ := by
            rw [h1]; exact norm_sub_le _ _
        _ ≤ B + ∑ k ∈ Finset.range n, ‖p.coeff k * w ^ k‖ :=
            add_le_add hw (norm_sum_le _ _)
        _ ≤ B + ∑ k ∈ Finset.range n, R * ‖w‖ ^ (n - 1) := by
            refine add_le_add le_rfl (Finset.sum_le_sum fun k hk => ?_)
            rw [Finset.mem_range] at hk
            rw [norm_mul, norm_pow]
            exact mul_le_mul (hcoeff k hk)
              (pow_le_pow_right₀ hw1.le (by omega)) (by positivity) hR
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hwn
    have hpow_eq : ‖w‖ ^ n = ‖w‖ * ‖w‖ ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    have h1_le : 1 ≤ ‖w‖ ^ (n - 1) := one_le_pow₀ hw1.le
    have hB_le : B ≤ B * ‖w‖ ^ (n - 1) := by
      have hB_nn : 0 ≤ B := le_trans (norm_nonneg _) hw
      nlinarith
    have hle : ‖w‖ * ‖w‖ ^ (n - 1) ≤ ((n : ℝ) * R + B) * ‖w‖ ^ (n - 1) := by
      nlinarith
    exact le_trans (le_of_mul_le_mul_right hle hpow_pos) (le_max_right _ _)

lemma contDiffOn_qPoly_eval {n : ℕ} (hn : 2 ≤ n) {α : ℂ → Fin (n - 1) → ℂ}
    (hα_deriv : ∀ β ∈ ball (0 : ℂ) (1 / 2), HasDerivAt α (remCoeffs (α β)) β) :
    ContDiffOn ℂ 2 (fun p : ℂ × ℂ => (qPoly n (polyOf (α p.1))).eval p.2) (ball (0 : ℂ) (1 / 2) ×ˢ univ) ∧
    ContDiffOn ℂ 2 (fun p : ℂ × ℂ => (qPoly n (polyOf (α p.1))).derivative.eval p.2) (ball (0 : ℂ) (1 / 2) ×ˢ univ) := by
  have hα_diff : DifferentiableOn ℂ α (ball (0 : ℂ) (1 / 2)) :=
    fun β hβ => (hα_deriv β hβ).differentiableAt.differentiableWithinAt
  have hα_cd2 : ContDiffOn ℂ 2 α (ball (0 : ℂ) (1 / 2)) :=
    (hα_diff.analyticOnNhd isOpen_ball).contDiffOn isOpen_ball.uniqueDiffOn
  refine ⟨?_, ?_⟩
  · have heq : (fun p : ℂ × ℂ => (qPoly n (polyOf (α p.1))).eval p.2) =
        fun p => ∑ k ∈ Finset.range (n + 2), (qPoly n (polyOf (α p.1))).coeff k * p.2 ^ k := by
      ext p
      have hlt : (qPoly n (polyOf (α p.1))).natDegree < n + 2 :=
        lt_of_le_of_lt (natDegree_qPoly_le hn (monic_polyOf hn (α p.1)) (natDegree_polyOf hn (α p.1))) (by omega)
      exact Polynomial.eval_eq_sum_range' hlt p.2
    rw [heq]
    refine ContDiffOn.sum fun k _ => ?_
    have hcoeff : ContDiffOn ℂ 2 (fun p : ℂ × ℂ => (qPoly n (polyOf (α p.1))).coeff k) (ball (0 : ℂ) (1 / 2) ×ˢ univ) :=
      ((contDiff_qPoly_coeff hn k).contDiffOn.comp (hα_cd2.comp contDiffOn_fst (fun p hp => hp.1)) (fun _ _ => mem_univ _))
    exact hcoeff.mul (contDiffOn_snd.pow k)
  · have heq : (fun p : ℂ × ℂ => (qPoly n (polyOf (α p.1))).derivative.eval p.2) =
        fun p => ∑ k ∈ Finset.range (n + 2), ((k + 1 : ℂ) * (qPoly n (polyOf (α p.1))).coeff (k + 1)) * p.2 ^ k := by
      ext p
      have hdeg : (qPoly n (polyOf (α p.1))).derivative.natDegree < n + 2 := by
        have h1 := natDegree_qPoly_le hn (monic_polyOf hn (α p.1)) (natDegree_polyOf hn (α p.1))
        have h2 := natDegree_derivative_le (p := qPoly n (polyOf (α p.1)))
        omega
      rw [Polynomial.eval_eq_sum_range' hdeg]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [coeff_derivative]; ring
    rw [heq]
    refine ContDiffOn.sum fun k _ => ?_
    have hcoeff : ContDiffOn ℂ 2 (fun p : ℂ × ℂ => (qPoly n (polyOf (α p.1))).coeff (k + 1)) (ball (0 : ℂ) (1 / 2) ×ˢ univ) :=
      ((contDiff_qPoly_coeff hn (k + 1)).contDiffOn.comp (hα_cd2.comp contDiffOn_fst (fun p hp => hp.1)) (fun _ _ => mem_univ _))
    exact (contDiffOn_const.mul hcoeff).mul (contDiffOn_snd.pow k)

lemma lip_bounds_of_contDiffOn_box {Q : ℂ × ℂ → ℂ}
    (hQ_cd2 : ContDiffOn ℂ 2 Q (ball (0 : ℂ) (1 / 2) ×ˢ univ))
    {r₁ C : ℝ} (hr₁ : r₁ < 1 / 2) :
    ∃ (M_G M_D : ℝ) (L_G L_D : ℝ≥0), 0 ≤ M_G ∧ 0 ≤ M_D ∧
      (∀ p ∈ closedBall (0 : ℂ) r₁ ×ˢ closedBall (0 : ℂ) C, ‖Q p‖ ≤ M_G) ∧
      (∀ p ∈ closedBall (0 : ℂ) r₁ ×ˢ closedBall (0 : ℂ) C, ‖fderiv ℂ Q p‖ ≤ M_D) ∧
      LipschitzOnWith L_G Q (closedBall (0 : ℂ) r₁ ×ˢ closedBall (0 : ℂ) C) ∧
      LipschitzOnWith L_D (fderiv ℂ Q) (closedBall (0 : ℂ) r₁ ×ˢ closedBall (0 : ℂ) C) := by
  let S_box : Set (ℂ × ℂ) := closedBall (0 : ℂ) r₁ ×ˢ closedBall (0 : ℂ) C
  have hS_sub : S_box ⊆ ball (0 : ℂ) (1 / 2) ×ˢ univ :=
    prod_mono (closedBall_subset_ball hr₁) (subset_univ _)
  have hS_comp : IsCompact S_box := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hS_conv : Convex ℝ S_box := (convex_closedBall _ _).prod (convex_closedBall _ _)
  have hopen : IsOpen (ball (0 : ℂ) (1 / 2) ×ˢ (univ : Set ℂ)) := isOpen_ball.prod isOpen_univ
  have hQ_cont : ContinuousOn Q S_box := hQ_cd2.continuousOn.mono hS_sub
  have hQ'_cd1 : ContDiffOn ℂ 1 (fderiv ℂ Q) (ball (0 : ℂ) (1 / 2) ×ˢ univ) := by
    have h1 := hQ_cd2.fderivWithin hopen.uniqueDiffOn (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    exact h1.congr fun p hp => (fderivWithin_of_isOpen hopen hp).symm
  have hQ'_cont : ContinuousOn (fun p => ‖fderiv ℂ Q p‖) S_box :=
    (hQ'_cd1.continuousOn.mono hS_sub).norm
  have hQ''_cont : ContinuousOn (fun p => ‖fderiv ℂ (fderiv ℂ Q) p‖) S_box := by
    have h1 := hQ'_cd1.continuousOn_fderivWithin hopen.uniqueDiffOn (by norm_num)
    exact ((h1.mono hS_sub).congr fun p hp => (fderivWithin_of_isOpen hopen (hS_sub hp)).symm).norm
  obtain ⟨M_G0, hM_G0⟩ := hS_comp.exists_bound_of_continuousOn hQ_cont
  obtain ⟨M_D0, hM_D0⟩ := hS_comp.exists_bound_of_continuousOn hQ'_cont
  obtain ⟨M_D2, hM_D2⟩ := hS_comp.exists_bound_of_continuousOn hQ''_cont
  have hMD0_le : ∀ p ∈ S_box, ‖fderiv ℂ Q p‖ ≤ M_D0 := fun p hp => by
    have := hM_D0 p hp; rwa [Real.norm_of_nonneg (norm_nonneg (fderiv ℂ Q p))] at this
  have hMD2_le : ∀ p ∈ S_box, ‖fderiv ℂ (fderiv ℂ Q) p‖ ≤ M_D2 := fun p hp => by
    have := hM_D2 p hp; rwa [Real.norm_of_nonneg (ContinuousLinearMap.opNorm_nonneg (fderiv ℂ (fderiv ℂ Q) p))] at this
  let L_G : ℝ≥0 := ⟨max M_D0 0, le_max_right _ _⟩
  let L_D : ℝ≥0 := ⟨max M_D2 0, le_max_right _ _⟩
  refine ⟨max M_G0 0, max M_D0 0, L_G, L_D, le_max_right _ _, le_max_right _ _,
    fun p hp => le_trans (hM_G0 p hp) (le_max_left _ _),
    fun p hp => le_trans (hMD0_le p hp) (le_max_left _ _), ?_, ?_⟩
  · refine hS_conv.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun p hp => (hQ_cd2.differentiableOn (by norm_num) p (hS_sub hp)).differentiableAt
        (hopen.mem_nhds (hS_sub hp)) |>.restrictScalars ℝ)
      (fun p hp => ?_)
    have h1 : ‖fderiv ℝ Q p‖ ≤ ‖fderiv ℂ Q p‖ := by
      have hdiff : DifferentiableAt ℂ Q p :=
        (hQ_cd2.differentiableOn (by norm_num) p (hS_sub hp)).differentiableAt (hopen.mem_nhds (hS_sub hp))
      rw [hdiff.hasFDerivAt.restrictScalars ℝ |>.fderiv]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (fderiv ℂ Q p)) fun x => (fderiv ℂ Q p).le_opNorm x
    exact NNReal.coe_le_coe.mp (le_trans h1 (le_trans (hMD0_le p hp) (le_max_left _ _)))
  · refine hS_conv.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun p hp => (hQ'_cd1.differentiableOn (by norm_num) p (hS_sub hp)).differentiableAt
        (hopen.mem_nhds (hS_sub hp)) |>.restrictScalars ℝ)
      (fun p hp => ?_)
    have h1 : ‖fderiv ℝ (fderiv ℂ Q) p‖ ≤ ‖fderiv ℂ (fderiv ℂ Q) p‖ := by
      have hdiff : DifferentiableAt ℂ (fderiv ℂ Q) p :=
        (hQ'_cd1.differentiableOn (by norm_num) p (hS_sub hp)).differentiableAt (hopen.mem_nhds (hS_sub hp))
      rw [hdiff.hasFDerivAt.restrictScalars ℝ |>.fderiv]
      exact ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg (fderiv ℂ (fderiv ℂ Q) p))
        fun x => (fderiv ℂ (fderiv ℂ Q) p).le_opNorm x
    exact NNReal.coe_le_coe.mp (le_trans h1 (le_trans (hMD2_le p hp) (le_max_left _ _)))

lemma hasDerivWithinAt_eval_polyOf_flow {n : ℕ} (hn : 2 ≤ n)
    {α : ℂ → Fin (n - 1) → ℂ}
    (hα_deriv : ∀ β ∈ ball (0 : ℂ) (1 / 2), HasDerivAt α (remCoeffs (α β)) β)
    {β : ℂ} (hβ : β ∈ ball (0 : ℂ) (1 / 2))
    {φ : ℝ → ℂ} {S : Set ℝ} {t : ℝ} {φ' : ℂ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hφ : HasDerivWithinAt φ φ' S t) :
    HasDerivWithinAt (fun s : ℝ => (polyOf (α ((s : ℂ) * β))).eval (φ s))
      (β * ((polyOf (α ((t : ℂ) * β))) ^ 2 % derivative (polyOf (α ((t : ℂ) * β)))).eval (φ t) +
        (polyOf (α ((t : ℂ) * β))).derivative.eval (φ t) * φ') S t := by
  let F_ : ℂ → ℂ[X] := fun b => polyOf (α b)
  have hF_mon : ∀ b, (F_ b).Monic := fun b => monic_polyOf hn (α b)
  have hF_deg : ∀ b, (F_ b).natDegree = n := fun b => natDegree_polyOf hn (α b)
  have htβ : (t : ℂ) * β ∈ ball (0 : ℂ) (1 / 2) := by
    rw [mem_ball_zero_iff] at hβ ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg β) ht.2) hβ
  have hrem0_ge : ∀ m : ℕ, n - 1 ≤ m →
      ((F_ ((t : ℂ) * β)) ^ 2 % derivative (F_ ((t : ℂ) * β))).coeff m = 0 := by
    intro m hm
    rw [Polynomial.mod_def, ← monicDeriv_eq_mul_inv_leadingCoeff hn (hF_mon ((t : ℂ) * β)) (hF_deg ((t : ℂ) * β))]
    have hmon := monic_monicDeriv hn (hF_mon ((t : ℂ) * β)) (hF_deg ((t : ℂ) * β))
    have hdeg := natDegree_monicDeriv hn (hF_mon ((t : ℂ) * β)) (hF_deg ((t : ℂ) * β))
    by_cases h0 : (F_ ((t : ℂ) * β)) ^ 2 %ₘ monicDeriv n (F_ ((t : ℂ) * β)) = 0
    · rw [h0, coeff_zero]
    · have hlt : ((F_ ((t : ℂ) * β)) ^ 2 %ₘ monicDeriv n (F_ ((t : ℂ) * β))).natDegree < n - 1 := by
        rw [← hdeg]
        exact (natDegree_lt_iff_degree_lt h0).mpr
          (by rw [← degree_eq_natDegree hmon.ne_zero]; exact degree_modByMonic_lt _ hmon)
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hcoeff_deriv : ∀ k : ℕ, HasDerivWithinAt (fun s : ℝ => (F_ ((s : ℂ) * β)).coeff k)
      (β * ((F_ ((t : ℂ) * β)) ^ 2 % derivative (F_ ((t : ℂ) * β))).coeff k) S t := by
    intro k
    simp_rw [F_, coeff_polyOf hn]
    split_ifs with hkn hk
    · rw [hrem0_ge k (by omega), mul_zero]; exact hasDerivWithinAt_const t S 1
    · have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * β) β t := by
        simpa using Complex.ofRealCLM.hasDerivAt.mul_const β
      have hcomp := ((hasDerivAt_pi.mp (hα_deriv _ htβ)) ⟨k, hk⟩).comp t hlin
      refine (hcomp.hasDerivWithinAt).congr_deriv ?_
      dsimp only [remCoeffs]; ring
    · rw [hrem0_ge k (by omega), mul_zero]; exact hasDerivWithinAt_const t S 0
  have heval_eq : (fun s : ℝ => (F_ ((s : ℂ) * β)).eval (φ s)) =
      fun s : ℝ => ∑ k ∈ Finset.range (n + 1), (F_ ((s : ℂ) * β)).coeff k * (φ s) ^ k := by
    ext s
    have hlt : (F_ ((s : ℂ) * β)).natDegree < n + 1 := by rw [hF_deg]; omega
    exact Polynomial.eval_eq_sum_range' hlt (φ s)
  change HasDerivWithinAt (fun s : ℝ => (F_ ((s : ℂ) * β)).eval (φ s)) _ S t
  rw [heval_eq]
  have hsum := HasDerivWithinAt.fun_sum (u := Finset.range (n + 1)) fun k _ =>
    (hcoeff_deriv k).mul (hφ.pow k)
  refine hsum.congr_deriv ?_
  have hrem_eval : ((F_ ((t : ℂ) * β)) ^ 2 % derivative (F_ ((t : ℂ) * β))).eval (φ t) =
      ∑ k ∈ Finset.range (n + 1),
        ((F_ ((t : ℂ) * β)) ^ 2 % derivative (F_ ((t : ℂ) * β))).coeff k * (φ t) ^ k := by
    apply Polynomial.eval_eq_sum_range'
    rw [Polynomial.mod_def, ← monicDeriv_eq_mul_inv_leadingCoeff hn (hF_mon ((t : ℂ) * β)) (hF_deg ((t : ℂ) * β))]
    have hmon := monic_monicDeriv hn (hF_mon ((t : ℂ) * β)) (hF_deg ((t : ℂ) * β))
    have hdeg := natDegree_monicDeriv hn (hF_mon ((t : ℂ) * β)) (hF_deg ((t : ℂ) * β))
    by_cases h0 : (F_ ((t : ℂ) * β)) ^ 2 %ₘ monicDeriv n (F_ ((t : ℂ) * β)) = 0
    · rw [h0, natDegree_zero]; omega
    · have hlt : ((F_ ((t : ℂ) * β)) ^ 2 %ₘ monicDeriv n (F_ ((t : ℂ) * β))).natDegree < n - 1 := by
        rw [← hdeg]
        exact (natDegree_lt_iff_degree_lt h0).mpr
          (by rw [← degree_eq_natDegree hmon.ne_zero]; exact degree_modByMonic_lt _ hmon)
      omega
  have hder_eval : (F_ ((t : ℂ) * β)).derivative.eval (φ t) =
      ∑ k ∈ Finset.range (n + 1), (F_ ((t : ℂ) * β)).coeff k * ((k : ℂ) * (φ t) ^ (k - 1)) := by
    have hlt_der : (F_ ((t : ℂ) * β)).derivative.natDegree < n + 1 := by
      have h1 := natDegree_derivative_le (p := F_ ((t : ℂ) * β))
      rw [hF_deg] at h1; omega
    rw [Polynomial.eval_eq_sum_range' hlt_der]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
    conv_lhs => rw [Finset.sum_range_succ]
    have htop : (F_ ((t : ℂ) * β)).derivative.coeff n = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      have h1 := natDegree_derivative_le (p := F_ ((t : ℂ) * β))
      rw [hF_deg] at h1; omega
    rw [htop, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff_derivative]; push_cast; ring
  rw [hrem_eval, hder_eval, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.pow_apply]; ring

lemma exists_source_flow_single {n : ℕ} (hn : 2 ≤ n) {F : ℂ[X]}
    (hFm : F.Monic) (hFd : F.natDegree = n)
    {R : ℝ} (hR_nn : 0 ≤ R) {α : ℂ → Fin (n - 1) → ℂ}
    (hF0 : polyOf (α 0) = F)
    (hα_bound : ∀ β ∈ closedBall (0 : ℂ) (1 / 2), ‖α β‖ ≤ R)
    (hα_deriv : ∀ β ∈ ball (0 : ℂ) (1 / 2), HasDerivAt α (remCoeffs (α β)) β)
    {β : ℂ} (hβ : β ∈ ball (0 : ℂ) (1 / 3)) {z : ℂ} (hz : ‖F.eval z‖ ≤ 3) :
    let F_ : ℂ → ℂ[X] := fun b => polyOf (α b)
    let Q : ℂ × ℂ → ℂ := fun p => (qPoly n (F_ p.1)).eval p.2
    let B_φ : ℝ → ℝ := fun r => max 1 ((n : ℝ) * R + 3 / (1 - 3 * r))
    ∃ φ : ℝ → ℂ,
      φ 0 = z ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ‖φ t‖ ≤ B_φ ‖β‖) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (F_ ((t : ℂ) * β)).eval (φ t) = F.eval z / (1 - (t : ℂ) * β * F.eval z)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (β * Q ((t : ℂ) * β, φ t)) (Icc 0 1) t) := by
  intro F_ Q B_φ
  have hF_mon : ∀ b, (F_ b).Monic := fun b => monic_polyOf hn (α b)
  have hF_deg : ∀ b, (F_ b).natDegree = n := fun b => natDegree_polyOf hn (α b)
  have hQ_cd2 : ContDiffOn ℂ 2 Q (ball (0 : ℂ) (1 / 2) ×ˢ univ) :=
    (contDiffOn_qPoly_eval hn hα_deriv).1
  have hβ_lt : ‖β‖ < 1 / 3 := mem_ball_zero_iff.mp hβ
  have hβ_half : β ∈ ball (0 : ℂ) (1 / 2) := mem_ball_zero_iff.mpr (by linarith)
  let r₁ : ℝ := max ‖β‖ (1 / 4)
  have hr₁_lt : r₁ < 1 / 2 := max_lt (by linarith) (by norm_num)
  let C_φ : ℝ := B_φ ‖β‖ + 1
  have hB_nn : 0 ≤ B_φ ‖β‖ := le_trans zero_le_one (le_max_left _ _)
  have hC_φ_nn : 0 ≤ C_φ := by linarith
  obtain ⟨M_Q, _, L_Q, _, _, _, hM_Q, _, hL_Q, _⟩ := lip_bounds_of_contDiffOn_box hQ_cd2 hr₁_lt (C := C_φ)
  let V : ℝ → ℂ → ℂ := fun t w => β * Q ((t : ℂ) * β, clampC C_φ w)
  let L_V : ℝ≥0 := ⟨max (‖β‖ * M_Q) 1, le_trans zero_le_one (le_max_right _ _)⟩
  let K_V : ℝ≥0 := ⟨‖β‖, norm_nonneg β⟩ * (L_Q * 2)
  have htβ_mem : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * β ∈ closedBall (0 : ℂ) r₁ := by
    intro t ht
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact le_trans (mul_le_of_le_one_left (norm_nonneg β) ht.2) (le_max_left _ _)
  have hV_cont : ContinuousOn (fun p : ℝ × ℂ => V p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ univ) := by
    refine continuousOn_const.mul ?_
    refine hQ_cd2.continuousOn.comp ?_ (fun p hp => ⟨closedBall_subset_ball hr₁_lt (htβ_mem p.1 hp.1), mem_univ _⟩)
    exact (Complex.continuous_ofReal.comp _root_.continuous_fst |>.mul continuous_const).prodMk
      ((lipschitzWith_clampC hC_φ_nn).continuous.comp _root_.continuous_snd) |>.continuousOn
  have hV_lip : ∀ t ∈ Icc (0 : ℝ) 1, LipschitzOnWith K_V (V t) (closedBall z L_V) := by
    intro t ht
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro w₁ _ w₂ _
    rw [dist_eq_norm, ← mul_sub, norm_mul]
    have h1 := hL_Q.dist_le_mul ((t : ℂ) * β, clampC C_φ w₁)
      ⟨htβ_mem t ht, mem_closedBall_zero_iff.mpr (norm_clampC_le hC_φ_nn w₁)⟩
      ((t : ℂ) * β, clampC C_φ w₂)
      ⟨htβ_mem t ht, mem_closedBall_zero_iff.mpr (norm_clampC_le hC_φ_nn w₂)⟩
    rw [dist_eq_norm] at h1
    have hdist_prod : dist ((t : ℂ) * β, clampC C_φ w₁) ((t : ℂ) * β, clampC C_φ w₂) ≤
        2 * dist w₁ w₂ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact (lipschitzWith_clampC hC_φ_nn).dist_le_mul w₁ w₂
    have hK_eq : (K_V : ℝ) = ‖β‖ * ((L_Q : ℝ) * 2) := by
      dsimp only [K_V]; push_cast; rfl
    rw [hK_eq]
    calc ‖β‖ * ‖Q ((t : ℂ) * β, clampC C_φ w₁) - Q ((t : ℂ) * β, clampC C_φ w₂)‖
        ≤ ‖β‖ * ((L_Q : ℝ) * (2 * dist w₁ w₂)) :=
          mul_le_mul_of_nonneg_left (le_trans h1 (mul_le_mul_of_nonneg_left hdist_prod L_Q.coe_nonneg))
            (norm_nonneg β)
      _ = ‖β‖ * ((L_Q : ℝ) * 2) * dist w₁ w₂ := by ring
  have hV_cont_t : ∀ w ∈ closedBall z L_V, ContinuousOn (V · w) (Icc 0 1) := by
    intro w _
    refine continuousOn_const.mul (hQ_cd2.continuousOn.comp ?_
      (fun t ht => ⟨closedBall_subset_ball hr₁_lt (htβ_mem t ht), mem_univ _⟩))
    exact ((Complex.continuous_ofReal.mul continuous_const).prodMk continuous_const).continuousOn
  have hV_norm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ closedBall z L_V, ‖V t w‖ ≤ L_V := by
    intro t ht w _
    rw [norm_mul]
    have h1 := hM_Q ((t : ℂ) * β, clampC C_φ w)
      ⟨htβ_mem t ht, mem_closedBall_zero_iff.mpr (norm_clampC_le hC_φ_nn w)⟩
    exact le_trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg β)) (le_max_left _ _)
  have hPL : IsPicardLindelof V (tmin := (0 : ℝ)) (tmax := 1)
      ⟨0, left_mem_Icc.mpr zero_le_one⟩ z L_V 0 L_V K_V :=
    ⟨hV_lip, hV_cont_t, hV_norm, by simp⟩
  obtain ⟨φ_fs, hφ_fix⟩ := ODE.FunSpace.exists_isFixedPt_next hPL (mem_closedBall_self le_rfl)
  let φ : ℝ → ℂ := φ_fs.compProj
  have hφ_cont : Continuous φ := ODE.FunSpace.continuous_compProj φ_fs
  have hφ_picard : ∀ t ∈ Icc (0 : ℝ) 1, φ t = ODE.picard V 0 z φ t := by
    intro t ht
    have h1 := congr_arg (fun f : ODE.FunSpace _ _ _ _ => f.compProj t) hφ_fix
    dsimp only [φ]
    rw [← h1, ODE.FunSpace.compProj_apply, ODE.FunSpace.next_apply, projIcc_of_mem _ ht]
  have hφ0 : φ 0 = z := by rw [hφ_picard 0 (left_mem_Icc.mpr zero_le_one), ODE.picard_apply₀]
  have hφ_deriv_cut : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (V s (φ s)) (Icc 0 1) s := by
    intro s hs
    have hpic := ODE.hasDerivWithinAt_picard_Icc (E := ℂ) (f := V) (tmin := 0) (tmax := 1)
      (t₀ := 0) (u := univ) (left_mem_Icc.mpr zero_le_one) hV_cont hφ_cont.continuousOn
      (fun _ _ => mem_univ _) z hs
    exact hpic.congr (fun t ht => hφ_picard t ht) (hφ_picard s hs)
  have hcons : ∀ {s₁ : ℝ}, s₁ ∈ Icc (0 : ℝ) 1 → (∀ t ∈ Icc (0 : ℝ) s₁, ‖φ t‖ ≤ C_φ) →
      ∀ t ∈ Icc (0 : ℝ) s₁, (F_ ((t : ℂ) * β)).eval (φ t) = F.eval z / (1 - (t : ℂ) * β * F.eval z) := by
    intro s₁ hs₁ hle
    let H : ℝ → ℂ := fun t => (F_ ((t : ℂ) * β)).eval (φ t)
    let m : ℝ → ℂ := fun t => F.eval z / (1 - (t : ℂ) * β * F.eval z)
    have hden : ∀ t ∈ Icc (0 : ℝ) 1, 1 - (t : ℂ) * β * F.eval z ≠ 0 := by
      intro t ht h0
      have hprod : ‖(t : ℂ) * β * F.eval z‖ < 1 := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        calc t * ‖β‖ * ‖F.eval z‖ ≤ 1 * ‖β‖ * 3 := by
              refine mul_le_mul (mul_le_mul ht.2 le_rfl (norm_nonneg _) zero_le_one) hz (norm_nonneg _) (by positivity)
          _ < 1 := by linarith
      have htri := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * β * F.eval z)
      rw [h0, norm_zero, norm_one] at htri
      linarith
    have hH_ode : ∀ t ∈ Icc (0 : ℝ) s₁, HasDerivWithinAt H (β * (H t) ^ 2) (Icc 0 s₁) t := by
      intro t ht
      have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, le_trans ht.2 hs₁.2⟩
      have hφ_t : HasDerivWithinAt φ (β * Q ((t : ℂ) * β, φ t)) (Icc 0 s₁) t := by
        have h1 := (hφ_deriv_cut t ht01).mono (Icc_subset_Icc_right hs₁.2)
        have hc : V t (φ t) = β * Q ((t : ℂ) * β, φ t) := by
          dsimp only [V]; rw [clampC_of_norm_le (hle t ht)]
        rwa [hc] at h1
      have h1 := hasDerivWithinAt_eval_polyOf_flow hn hα_deriv hβ_half ht01 hφ_t
      refine h1.congr_deriv ?_
      have hsq := congr_arg (fun P : ℂ[X] => P.eval (φ t))
        (sq_eq_mod_add_derivative_mul_qPoly hn (hF_mon ((t : ℂ) * β)) (hF_deg ((t : ℂ) * β)))
      simp only [eval_pow, eval_add, eval_mul] at hsq
      dsimp only [H, Q, F_] at hsq ⊢
      rw [hsq]; ring
    have hm_ode : ∀ t ∈ Icc (0 : ℝ) s₁, HasDerivAt m (β * (m t) ^ 2) t := fun t ht =>
      hasDerivAt_mobiusC (hden t ⟨ht.1, le_trans ht.2 hs₁.2⟩)
    have hH_cont : ContinuousOn H (Icc 0 s₁) := fun t ht => (hH_ode t ht).continuousWithinAt
    have hm_cont : ContinuousOn m (Icc 0 s₁) := fun t ht => (hm_ode t ht).continuousAt.continuousWithinAt
    obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hH_cont
    obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hm_cont
    let B : ℝ := max (max B₁ B₂) 1
    have hsq_cd : ContDiff ℂ 1 (fun y : ℂ => β * y ^ 2) := contDiff_const.mul (contDiff_id.pow 2)
    obtain ⟨K, hK⟩ := lipschitzOnWith_closedBall_of_contDiff hsq_cd 0 B
    have huniq := ODE_solution_unique_of_mem_Icc_right
      (v := fun _ (y : ℂ) => β * y ^ 2) (s := fun _ => closedBall 0 B)
      (f := H) (g := m) (K := K) (a := 0) (b := s₁)
      (fun _ _ => hK) hH_cont
      (fun s hs => by
        have hs_cl : s ∈ Icc (0 : ℝ) s₁ := Ico_subset_Icc_self hs
        have hsub_nhds : Icc s s₁ ∈ 𝓝[Ici s] s := Icc_mem_nhdsGE_of_mem ⟨le_rfl, hs.2⟩
        exact ((hH_ode s hs_cl).mono (Icc_subset_Icc_left hs.1)).mono_of_mem_nhdsWithin hsub_nhds)
      (fun s hs => mem_closedBall_zero_iff.mpr (le_trans (hB₁ s (Ico_subset_Icc_self hs)) (le_trans (le_max_left _ _) (le_max_left _ _))))
      hm_cont
      (fun s hs => (hm_ode s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
      (fun s hs => mem_closedBall_zero_iff.mpr (le_trans (hB₂ s (Ico_subset_Icc_self hs)) (le_trans (le_max_right _ _) (le_max_left _ _))))
      (by simp [H, m, hφ0, F_, hF0])
    intro t ht; exact huniq ht
  have hz_norm : ‖z‖ ≤ B_φ ‖β‖ := by
    have hcoeff : ∀ k < n, ‖F.coeff k‖ ≤ R := by
      intro k hk
      rw [← hF0, coeff_polyOf hn]
      split_ifs with hkn hk'
      · omega
      · exact le_trans (norm_le_pi_norm (α 0) ⟨k, hk'⟩) (hα_bound 0 (mem_closedBall_self (by norm_num)))
      · rw [norm_zero]; exact hR_nn
    have h3_le : (3 : ℝ) ≤ 3 / (1 - 3 * ‖β‖) := by
      rw [le_div_iff₀ (by linarith : 0 < 1 - 3 * ‖β‖)]
      nlinarith [norm_nonneg β]
    exact le_trans (norm_le_of_eval_le (by omega) hFm hFd hR_nn hcoeff hz)
      (max_le_max_left 1 (by linarith))
  let S_good : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | ∀ t ∈ Icc 0 s, ‖φ t‖ ≤ C_φ}
  have h0_mem : (0 : ℝ) ∈ S_good := by
    refine ⟨left_mem_Icc.mpr zero_le_one, fun t ht => ?_⟩
    rw [le_antisymm ht.2 ht.1, hφ0]; linarith
  have hS_bdd : BddAbove S_good := ⟨1, fun s hs => hs.1.2⟩
  let s₁ : ℝ := sSup S_good
  have hs₁_mem_Icc : s₁ ∈ Icc (0 : ℝ) 1 :=
    ⟨le_csSup hS_bdd h0_mem, csSup_le ⟨0, h0_mem⟩ (fun s hs => hs.1.2)⟩
  have hs₁_mem_S : s₁ ∈ S_good := by
    refine ⟨hs₁_mem_Icc, fun t ht => ?_⟩
    by_cases hts : t < s₁
    · obtain ⟨s, hs_mem, hs_gt⟩ := exists_lt_of_lt_csSup ⟨0, h0_mem⟩ hts
      exact hs_mem.2 t ⟨ht.1, le_of_lt hs_gt⟩
    · have hteq : t = s₁ := le_antisymm ht.2 (not_lt.mp hts)
      subst hteq
      by_contra hgt
      push Not at hgt
      have hev : ∀ᶠ u in nhds s₁, C_φ < ‖φ u‖ :=
        hφ_cont.norm.continuousAt.eventually (Ioi_mem_nhds hgt)
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ_pos, hδ⟩ := hev
      obtain ⟨s, hs_mem, hs_gt⟩ := exists_lt_of_lt_csSup ⟨0, h0_mem⟩ (sub_lt_self s₁ hδ_pos)
      have hdist_s : dist s s₁ < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_csSup hS_bdd hs_mem))]
        linarith
      linarith [hδ hdist_s, hs_mem.2 s ⟨hs_mem.1.1, le_rfl⟩]
  have hnorm_s₁ : ∀ t ∈ Icc (0 : ℝ) s₁, ‖φ t‖ ≤ B_φ ‖β‖ := by
    intro t ht
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, le_trans ht.2 hs₁_mem_Icc.2⟩
    have hev := hcons hs₁_mem_Icc hs₁_mem_S.2 t ht
    have hden_ge : 1 - 3 * ‖β‖ ≤ ‖1 - (t : ℂ) * β * F.eval z‖ := by
      have hprod : ‖(t : ℂ) * β * F.eval z‖ ≤ 3 * ‖β‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        calc t * ‖β‖ * ‖F.eval z‖ ≤ 1 * ‖β‖ * 3 := by
              refine mul_le_mul (mul_le_mul ht01.2 le_rfl (norm_nonneg _) zero_le_one) hz (norm_nonneg _) (by positivity)
          _ = 3 * ‖β‖ := by ring
      have htri := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * β * F.eval z)
      rw [norm_one] at htri; linarith
    have hval_le : ‖(F_ ((t : ℂ) * β)).eval (φ t)‖ ≤ 3 / (1 - 3 * ‖β‖) := by
      rw [hev, norm_div]
      exact div_le_div₀ (by norm_num) hz (by linarith) hden_ge
    have hcoeff : ∀ k < n, ‖(F_ ((t : ℂ) * β)).coeff k‖ ≤ R := by
      intro k hk
      dsimp only [F_]
      rw [coeff_polyOf hn]
      split_ifs with hkn hk'
      · omega
      · have htβ_half : (t : ℂ) * β ∈ closedBall (0 : ℂ) (1 / 2) := by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
          exact le_trans (mul_le_of_le_one_left (norm_nonneg β) ht01.2) (by linarith)
        exact le_trans (norm_le_pi_norm (α ((t : ℂ) * β)) ⟨k, hk'⟩) (hα_bound _ htβ_half)
      · rw [norm_zero]; exact hR_nn
    exact norm_le_of_eval_le (by omega) (hF_mon _) (hF_deg _) hR_nn hcoeff hval_le
  have hs₁_one : s₁ = 1 := by
    by_contra hne1
    have hlt1 : s₁ < 1 := lt_of_le_of_ne hs₁_mem_Icc.2 hne1
    have hlt : ‖φ s₁‖ < C_φ := by linarith [hnorm_s₁ s₁ ⟨hs₁_mem_Icc.1, le_rfl⟩]
    have hev : ∀ᶠ u in nhds s₁, ‖φ u‖ < C_φ :=
      hφ_cont.norm.continuousAt.eventually (Iio_mem_nhds hlt)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    let s₂ : ℝ := min 1 (s₁ + δ / 2)
    have hs₂_gt : s₁ < s₂ := lt_min hlt1 (by linarith)
    have hs₂_mem : s₂ ∈ S_good := by
      refine ⟨⟨le_trans hs₁_mem_Icc.1 (le_of_lt hs₂_gt), min_le_left _ _⟩, fun t ht => ?_⟩
      by_cases hts : t ≤ s₁
      · exact hs₁_mem_S.2 t ⟨ht.1, hts⟩
      · have hdist : dist t s₁ < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (not_le.mp hts))]
          linarith [le_trans ht.2 (min_le_right _ _)]
        exact le_of_lt (hδ hdist)
    exact not_lt_of_ge (le_csSup hS_bdd hs₂_mem) hs₂_gt
  have hcons1 := hcons hs₁_mem_Icc hs₁_mem_S.2
  rw [hs₁_one] at hnorm_s₁ hcons1
  refine ⟨φ, hφ0, hnorm_s₁, hcons1, fun t ht => ?_⟩
  have h1 := hφ_deriv_cut t ht
  have hle_t : ‖φ t‖ ≤ C_φ := le_trans (hnorm_s₁ t ht) (by linarith)
  have hc : V t (φ t) = β * Q ((t : ℂ) * β, φ t) := by
    dsimp only [V]; rw [clampC_of_norm_le hle_t]
  rwa [hc] at h1

/-! ### Section E: Derivative Transport and Root-Sum Identity -/

lemma derivative_transport_identity {n : ℕ} (hn : 2 ≤ n) {F : ℂ[X]}
    {α : ℂ → Fin (n - 1) → ℂ}
    (hF0 : polyOf (α 0) = F)
    (hα_deriv : ∀ β ∈ ball (0 : ℂ) (1 / 2), HasDerivAt α (remCoeffs (α β)) β)
    {r : ℝ} (hr : r ∈ Icc (-3 : ℝ) 3)
    {β : ℂ} (hβ : β ∈ ball (0 : ℂ) (1 / 3))
    {z : ℂ} (hz_eq : F.eval z = (r : ℂ))
    {φ : ℝ → ℂ} (hφ0 : φ 0 = z)
    (hφ_cons : ∀ t ∈ Icc (0 : ℝ) 1, (polyOf (α ((t : ℂ) * β))).eval (φ t) = (r : ℂ) / (1 - (t : ℂ) * β * (r : ℂ)))
    (hφ_ode : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt φ (β * (qPoly n (polyOf (α ((t : ℂ) * β)))).eval (φ t)) (Icc 0 1) t) :
    let F_ : ℂ → ℂ[X] := fun b => polyOf (α b)
    let Q' : ℂ × ℂ → ℂ := fun p => (qPoly n (F_ p.1)).derivative.eval p.2
    let u_val : ℂ := Complex.exp ((1 / 2 : ℂ) * ∫ t in (0 : ℝ)..1, β * Q' ((t : ℂ) * β, φ t))
    (F_ β).derivative.eval (φ 1) * (1 - β * (r : ℂ)) ^ 2 * u_val ^ 2 = F.derivative.eval z := by
  intro F_ Q' u_val
  have hF_mon : ∀ b, (F_ b).Monic := fun b => monic_polyOf hn (α b)
  have hF_deg : ∀ b, (F_ b).natDegree = n := fun b => natDegree_polyOf hn (α b)
  have hQ'_cd2 : ContDiffOn ℂ 2 Q' (ball (0 : ℂ) (1 / 2) ×ˢ univ) :=
    (contDiffOn_qPoly_eval hn hα_deriv).2
  have hβ_half : β ∈ ball (0 : ℂ) (1 / 2) := ball_subset_ball (by norm_num) hβ
  let D : ℝ → ℂ := fun t => (F_ ((t : ℂ) * β)).derivative.eval (φ t)
  have hD_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt D
        (β * (2 * ((r : ℂ) / (1 - (t : ℂ) * β * (r : ℂ))) -
          Q' ((t : ℂ) * β, φ t)) * D t) (Icc 0 1) t := by
    intro t ht
    have htβ : (t : ℂ) * β ∈ ball (0 : ℂ) (1 / 2) := by
      rw [mem_ball_zero_iff] at hβ_half ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg β) ht.2) hβ_half
    have hrem0_ge : ∀ m : ℕ, n - 1 ≤ m →
        ((F_ ((t : ℂ) * β)) ^ 2 % derivative (F_ ((t : ℂ) * β))).coeff m = 0 := by
      intro m hm
      rw [Polynomial.mod_def, ← monicDeriv_eq_mul_inv_leadingCoeff hn (hF_mon ((t : ℂ) * β)) (hF_deg ((t : ℂ) * β))]
      have hmon := monic_monicDeriv hn (hF_mon ((t : ℂ) * β)) (hF_deg ((t : ℂ) * β))
      have hdeg := natDegree_monicDeriv hn (hF_mon ((t : ℂ) * β)) (hF_deg ((t : ℂ) * β))
      by_cases h0 : (F_ ((t : ℂ) * β)) ^ 2 %ₘ monicDeriv n (F_ ((t : ℂ) * β)) = 0
      · rw [h0, coeff_zero]
      · have hlt : ((F_ ((t : ℂ) * β)) ^ 2 %ₘ monicDeriv n (F_ ((t : ℂ) * β))).natDegree < n - 1 := by
          rw [← hdeg]
          exact (natDegree_lt_iff_degree_lt h0).mpr
            (by rw [← degree_eq_natDegree hmon.ne_zero]; exact degree_modByMonic_lt _ hmon)
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    have hcoeff_deriv : ∀ k : ℕ, HasDerivWithinAt (fun s : ℝ => (F_ ((s : ℂ) * β)).derivative.coeff k)
        (β * ((F_ ((t : ℂ) * β)) ^ 2 % derivative (F_ ((t : ℂ) * β))).derivative.coeff k) (Icc 0 1) t := by
      intro k
      simp_rw [coeff_derivative]
      have hbase : HasDerivWithinAt (fun s : ℝ => (F_ ((s : ℂ) * β)).coeff (k + 1))
          (β * ((F_ ((t : ℂ) * β)) ^ 2 % derivative (F_ ((t : ℂ) * β))).coeff (k + 1)) (Icc 0 1) t := by
        simp_rw [F_, coeff_polyOf hn]
        split_ifs with hkn hk
        · rw [hrem0_ge (k + 1) (by omega), mul_zero]; exact hasDerivWithinAt_const t _ 1
        · have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * β) β t := by
            simpa using Complex.ofRealCLM.hasDerivAt.mul_const β
          have hcomp := ((hasDerivAt_pi.mp (hα_deriv _ htβ)) ⟨k + 1, hk⟩).comp t hlin
          refine (hcomp.hasDerivWithinAt).congr_deriv ?_
          dsimp only [remCoeffs]; ring
        · rw [hrem0_ge (k + 1) (by omega), mul_zero]; exact hasDerivWithinAt_const t _ 0
      refine (hbase.mul_const ((k : ℂ) + 1)).congr_deriv ?_; ring
    have heval_eq : D = fun s : ℝ => ∑ k ∈ Finset.range n, (F_ ((s : ℂ) * β)).derivative.coeff k * (φ s) ^ k := by
      ext s
      have hlt : (F_ ((s : ℂ) * β)).derivative.natDegree < n := by
        have h1 := natDegree_derivative_le (p := F_ ((s : ℂ) * β))
        rw [hF_deg] at h1; omega
      exact Polynomial.eval_eq_sum_range' hlt (φ s)
    rw [heval_eq]
    have hsum := HasDerivWithinAt.fun_sum (u := Finset.range n) fun k _ =>
      (hcoeff_deriv k).mul ((hφ_ode t ht).pow k)
    refine hsum.congr_deriv ?_
    have hpoly_der := congr_arg Polynomial.derivative
      (sq_eq_mod_add_derivative_mul_qPoly hn (hF_mon ((t : ℂ) * β)) (hF_deg ((t : ℂ) * β)))
    have hpoly_der' : 2 * F_ ((t : ℂ) * β) * (F_ ((t : ℂ) * β)).derivative =
        ((F_ ((t : ℂ) * β)) ^ 2 % derivative (F_ ((t : ℂ) * β))).derivative +
        (F_ ((t : ℂ) * β)).derivative.derivative * qPoly n (F_ ((t : ℂ) * β)) +
        (F_ ((t : ℂ) * β)).derivative * (qPoly n (F_ ((t : ℂ) * β))).derivative := by
      rw [derivative_pow, derivative_add, derivative_mul] at hpoly_der
      simpa [Nat.cast_ofNat, map_ofNat, pow_one, mul_assoc, add_assoc] using hpoly_der
    have hev_der := congr_arg (fun P : ℂ[X] => P.eval (φ t)) hpoly_der'
    simp only [eval_mul, eval_add, eval_ofNat] at hev_der
    have hrem'_eval : ((F_ ((t : ℂ) * β)) ^ 2 % derivative (F_ ((t : ℂ) * β))).derivative.eval (φ t) =
        ∑ k ∈ Finset.range n,
          ((F_ ((t : ℂ) * β)) ^ 2 % derivative (F_ ((t : ℂ) * β))).derivative.coeff k * (φ t) ^ k := by
      apply Polynomial.eval_eq_sum_range'
      refine lt_of_le_of_lt (natDegree_derivative_le (p := (F_ ((t : ℂ) * β)) ^ 2 % derivative (F_ ((t : ℂ) * β)))) ?_
      rw [Polynomial.mod_def, ← monicDeriv_eq_mul_inv_leadingCoeff hn (hF_mon ((t : ℂ) * β)) (hF_deg ((t : ℂ) * β))]
      have hmon := monic_monicDeriv hn (hF_mon ((t : ℂ) * β)) (hF_deg ((t : ℂ) * β))
      have hdeg := natDegree_monicDeriv hn (hF_mon ((t : ℂ) * β)) (hF_deg ((t : ℂ) * β))
      by_cases h0 : (F_ ((t : ℂ) * β)) ^ 2 %ₘ monicDeriv n (F_ ((t : ℂ) * β)) = 0
      · rw [h0, natDegree_zero]; omega
      · have hlt : ((F_ ((t : ℂ) * β)) ^ 2 %ₘ monicDeriv n (F_ ((t : ℂ) * β))).natDegree < n - 1 := by
          rw [← hdeg]
          exact (natDegree_lt_iff_degree_lt h0).mpr
            (by rw [← degree_eq_natDegree hmon.ne_zero]; exact degree_modByMonic_lt _ hmon)
        omega
    have hder2_eval : (F_ ((t : ℂ) * β)).derivative.derivative.eval (φ t) =
        ∑ k ∈ Finset.range n,
          (F_ ((t : ℂ) * β)).derivative.coeff k * ((k : ℂ) * (φ t) ^ (k - 1)) := by
      have hlt_der2 : (F_ ((t : ℂ) * β)).derivative.derivative.natDegree < n := by
        have h1 := natDegree_derivative_le (p := F_ ((t : ℂ) * β))
        have h2 := natDegree_derivative_le (p := (F_ ((t : ℂ) * β)).derivative)
        rw [hF_deg] at h1; omega
      rw [Polynomial.eval_eq_sum_range' hlt_der2]
      have hnd : n = (n - 1) + 1 := by omega
      conv_rhs => rw [hnd, Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
      conv_lhs => rw [hnd, Finset.sum_range_succ]
      have htop : (F_ ((t : ℂ) * β)).derivative.derivative.coeff (n - 1) = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        have h1 := natDegree_derivative_le (p := F_ ((t : ℂ) * β))
        have h2 := natDegree_derivative_le (p := (F_ ((t : ℂ) * β)).derivative)
        rw [hF_deg] at h1; omega
      rw [htop, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [coeff_derivative]; push_cast; ring
    have hsum_eq : ∑ k ∈ Finset.range n,
        (β * ((F_ ((t : ℂ) * β)) ^ 2 % derivative (F_ ((t : ℂ) * β))).derivative.coeff k * (φ t) ^ k +
          (F_ ((t : ℂ) * β)).derivative.coeff k * ((k : ℂ) * (φ t) ^ (k - 1) * (β * (qPoly n (F_ ((t : ℂ) * β))).eval (φ t)))) =
        β * (((F_ ((t : ℂ) * β)) ^ 2 % derivative (F_ ((t : ℂ) * β))).derivative.eval (φ t) +
          (F_ ((t : ℂ) * β)).derivative.derivative.eval (φ t) * (qPoly n (F_ ((t : ℂ) * β))).eval (φ t)) := by
      rw [hrem'_eval, hder2_eval, mul_add, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    simp only [Pi.pow_apply]
    change ∑ k ∈ Finset.range n,
        (β * ((F_ ((t : ℂ) * β)) ^ 2 % derivative (F_ ((t : ℂ) * β))).derivative.coeff k * (φ t) ^ k +
          (F_ ((t : ℂ) * β)).derivative.coeff k * ((k : ℂ) * (φ t) ^ (k - 1) * (β * (qPoly n (F_ ((t : ℂ) * β))).eval (φ t)))) = _
    rw [hsum_eq]
    have hFev := hφ_cons t ht
    have hDt : ∑ k ∈ Finset.range n, (F_ ((t : ℂ) * β)).derivative.coeff k * (φ t) ^ k =
        (F_ ((t : ℂ) * β)).derivative.eval (φ t) := (congr_fun heval_eq t).symm
    rw [hDt]
    dsimp only [D, Q', F_] at hev_der ⊢
    rw [hFev] at hev_der
    linear_combination β * hev_der.symm
  let g_int : ℝ → ℂ := fun s => β * Q' ((s : ℂ) * β, φ s)
  have hg_cont : ContinuousOn g_int (Icc 0 1) := by
    refine continuousOn_const.mul (hQ'_cd2.continuousOn.comp
      ((Complex.continuous_ofReal.mul continuous_const).continuousOn.prodMk
        (fun s hs => (hφ_ode s hs).continuousWithinAt))
      (fun s hs => ⟨mem_ball_zero_iff.mpr (by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs.2)
          (lt_trans (mem_ball_zero_iff.mp hβ) (by norm_num))), mem_univ _⟩))
  let E_fun : ℝ → ℂ := fun t => Complex.exp (∫ s in (0 : ℝ)..t, g_int s)
  let R_fun : ℝ → ℂ := fun t => D t * (1 - (t : ℂ) * β * (r : ℂ)) ^ 2 * E_fun t
  have hR_cont : ContinuousOn R_fun (Icc 0 1) := by
    have hD_cont : ContinuousOn D (Icc 0 1) := fun t ht => (hD_deriv t ht).continuousWithinAt
    have hE_cont : ContinuousOn E_fun (Icc 0 1) := by
      have hg_uIcc : ContinuousOn g_int (uIcc 0 1) := by rwa [Set.uIcc_of_le zero_le_one]
      have hint_cont : ContinuousOn (fun t : ℝ => ∫ s in (0 : ℝ)..t, g_int s) (Icc 0 1) := by
        rw [← Set.uIcc_of_le zero_le_one]
        exact intervalIntegral.continuousOn_primitive_interval (hg_uIcc.integrableOn_compact isCompact_uIcc)
      exact hint_cont.cexp
    have hfac_cont : ContinuousOn (fun u : ℝ => (1 - (u : ℂ) * β * (r : ℂ)) ^ 2) (Icc 0 1) :=
      ((continuous_const.sub ((Complex.continuous_ofReal.mul continuous_const).mul continuous_const)).pow 2).continuousOn
    exact (hD_cont.mul hfac_cont).mul hE_cont
  have hR_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt R_fun 0 t := by
    intro t ht
    have ht_cl : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hD_at : HasDerivAt D (β * (2 * ((r : ℂ) / (1 - (t : ℂ) * β * (r : ℂ))) -
        Q' ((t : ℂ) * β, φ t)) * D t) t :=
      (hD_deriv t ht_cl).hasDerivAt hnhds
    have hE_at : HasDerivAt E_fun (g_int t * E_fun t) t := by
      have hsm := hg_cont.stronglyMeasurableAtFilter_nhdsWithin (μ := MeasureTheory.volume) measurableSet_Icc t
      rw [nhdsWithin_eq_nhds.mpr hnhds] at hsm
      have hint : HasDerivAt (fun u : ℝ => ∫ s in (0 : ℝ)..u, g_int s) (g_int t) t :=
        intervalIntegral.integral_hasDerivAt_right
          ((hg_cont.mono (by rw [Set.uIcc_of_le ht_cl.1]; exact Icc_subset_Icc_right ht_cl.2)).intervalIntegrable)
          hsm
          (hg_cont.continuousAt hnhds)
      simpa [E_fun, mul_comm] using hint.cexp
    have hfac_at : HasDerivAt (fun u : ℝ => (1 - (u : ℂ) * β * (r : ℂ)) ^ 2)
        (2 * (1 - (t : ℂ) * β * (r : ℂ)) * (-(β * (r : ℂ)))) t := by
      have hlin : HasDerivAt (fun u : ℝ => (1 : ℂ) - (u : ℂ) * β * (r : ℂ)) (-(β * (r : ℂ))) t := by
        have ht1 : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
        have hmul : HasDerivAt (fun u : ℝ => (u : ℂ) * β * (r : ℂ)) (β * (r : ℂ)) t := by
          simpa [mul_assoc] using (ht1.mul_const β).mul_const (r : ℂ)
        exact hmul.const_sub 1
      have hsq : (fun u : ℝ => (1 - (u : ℂ) * β * (r : ℂ)) ^ 2) =
          fun u : ℝ => (1 - (u : ℂ) * β * (r : ℂ)) * (1 - (u : ℂ) * β * (r : ℂ)) := by ext u; ring
      rw [hsq]
      exact (hlin.mul hlin).congr_deriv (by ring)
    have hprod := (hD_at.mul hfac_at).mul hE_at
    refine hprod.congr_deriv ?_
    have hden : 1 - (t : ℂ) * β * (r : ℂ) ≠ 0 := by
      intro h0
      have hprod_lt : ‖(t : ℂ) * β * (r : ℂ)‖ < 1 := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg ht_cl.1, Real.norm_eq_abs]
        calc t * ‖β‖ * |r| ≤ 1 * ‖β‖ * 3 := by
              refine mul_le_mul (mul_le_mul ht_cl.2 le_rfl (norm_nonneg _) zero_le_one) (abs_le.mpr hr) (abs_nonneg _) (by positivity)
          _ < 1 := by linarith [mem_ball_zero_iff.mp hβ]
      have htri := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * β * (r : ℂ))
      rw [h0, norm_zero, norm_one] at htri; linarith
    have hden' : 1 - β * (r : ℂ) * (t : ℂ) ≠ 0 := by convert hden using 1; ring
    simp only [Pi.mul_apply, g_int]
    field_simp [hden, hden']
    ring
  have hR_const : R_fun 1 = R_fun 0 := by
    apply Complex.ext
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun t => (R_fun t).re) (fun _ => 0) zero_lt_one
        (Complex.continuous_re.comp_continuousOn hR_cont)
        (fun t ht => (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hR_deriv t ht)).congr_deriv (by simp))
      linarith
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun t => (R_fun t).im) (fun _ => 0) zero_lt_one
        (Complex.continuous_im.comp_continuousOn hR_cont)
        (fun t ht => (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hR_deriv t ht)).congr_deriv (by simp))
      linarith
  have hE1 : E_fun 1 = u_val ^ 2 := by
    dsimp only [E_fun, u_val, g_int]
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  have hR0 : R_fun 0 = F.derivative.eval z := by
    simp [R_fun, D, E_fun, hφ0, F_, hF0]
  have hR1 : R_fun 1 = (F_ β).derivative.eval (φ 1) * (1 - β * (r : ℂ)) ^ 2 * u_val ^ 2 := by
    simp [R_fun, D, hE1]
  rw [← hR1, hR_const, hR0]

private lemma prove_H1_u_cont {n : ℕ} {R : ℝ} {F : ℂ[X]}
    {F_ : ℂ → ℂ[X]} {Q Q' : ℂ × ℂ → ℂ} {φ_fun : ℂ → ℂ → ℝ → ℂ}
    (hQ_cd2 : ContDiffOn ℂ 2 Q (ball (0 : ℂ) (1 / 2) ×ˢ univ))
    (hQ'_cd2 : ContDiffOn ℂ 2 Q' (ball (0 : ℂ) (1 / 2) ×ˢ univ))
    (hφ_spec : ∀ {β z : ℂ}, β ∈ ball (0 : ℂ) (1 / 3) → z ∈ {z : ℂ | ‖F.eval z‖ ≤ 3} →
      φ_fun β z 0 = z ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ‖φ_fun β z t‖ ≤ max 1 ((n : ℝ) * R + 3 / (1 - 3 * ‖β‖))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (F_ ((t : ℂ) * β)).eval (φ_fun β z t) = F.eval z / (1 - (t : ℂ) * β * F.eval z)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (φ_fun β z) (β * Q ((t : ℂ) * β, φ_fun β z t)) (Icc 0 1) t)) :
    ContinuousOn (Function.uncurry (fun β z =>
      Complex.exp (1 / 2 * ∫ t in (0 : ℝ)..1, β * Q' ((t : ℂ) * β, φ_fun β z t))))
      (ball (0 : ℂ) (1 / 3) ×ˢ {z : ℂ | ‖F.eval z‖ ≤ 3}) := by
  let Kset : Set ℂ := {z : ℂ | ‖F.eval z‖ ≤ 3}
  let B_φ : ℝ → ℝ := fun r => max 1 ((n : ℝ) * R + 3 / (1 - 3 * r))
  let J : ℂ → ℂ → ℂ := fun β z => ∫ t in (0 : ℝ)..1, β * Q' ((t : ℂ) * β, φ_fun β z t)
  let u : ℂ → ℂ → ℂ := fun β z => Complex.exp (1 / 2 * J β z)
  change ContinuousOn (Function.uncurry u) (ball (0 : ℂ) (1 / 3) ×ˢ Kset)
  intro p₀ hp₀
  rcases p₀ with ⟨β₀, z₀⟩
  rcases hp₀ with ⟨hβ₀, hz₀⟩
  let r₁ : ℝ := (‖β₀‖ + 1 / 3) / 2
  have hβ₀_lt : ‖β₀‖ < r₁ := by dsimp only [r₁]; linarith [mem_ball_zero_iff.mp hβ₀]
  have hr₁_pos : 0 < r₁ := lt_of_le_of_lt (norm_nonneg β₀) hβ₀_lt
  have hr₁_lt3 : r₁ < 1 / 3 := by dsimp only [r₁]; linarith [mem_ball_zero_iff.mp hβ₀]
  have hr₁_lt2 : r₁ < 1 / 2 := by linarith
  obtain ⟨M_Q, _, L_Q, _, hM_Q_nn, _, hM_Q, _, hL_Q, _⟩ :=
    lip_bounds_of_contDiffOn_box hQ_cd2 hr₁_lt2 (C := B_φ r₁)
  have hB_mono : ∀ β ∈ closedBall (0 : ℂ) r₁, B_φ ‖β‖ ≤ B_φ r₁ := by
    intro β hβ
    rw [mem_closedBall_zero_iff] at hβ
    apply max_le_max_left 1
    have : 3 / (1 - 3 * ‖β‖) ≤ 3 / (1 - 3 * r₁) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    linarith
  have hφ_unif : ∀ β ∈ closedBall (0 : ℂ) r₁, ∀ z ∈ Kset, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖φ_fun β z t - φ_fun β₀ z₀ t‖ ≤
        (‖z - z₀‖ + (r₁ * (L_Q : ℝ) + M_Q) * ‖β - β₀‖) * Real.exp (r₁ * (L_Q : ℝ)) := by
    intro β hβ z hz t ht
    have hβ3 : β ∈ ball (0 : ℂ) (1 / 3) := closedBall_subset_ball hr₁_lt3 hβ
    have hsp := hφ_spec hβ3 hz
    have hsp0 := hφ_spec hβ₀ hz₀
    let d : ℝ → ℂ := fun s => φ_fun β z s - φ_fun β₀ z₀ s
    let d' : ℝ → ℂ := fun s => β * Q ((s : ℂ) * β, φ_fun β z s) - β₀ * Q ((s : ℂ) * β₀, φ_fun β₀ z₀ s)
    have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := d) (f' := d') (a := 0) (b := 1) (δ := ‖z - z₀‖) (K := r₁ * (L_Q : ℝ))
      («ε» := (r₁ * (L_Q : ℝ) + M_Q) * ‖β - β₀‖)
      (ContinuousOn.sub (fun s hs => (hsp.2.2.2 s hs).continuousWithinAt)
        (fun s hs => (hsp0.2.2.2 s hs).continuousWithinAt))
      (fun s hs => by
        have hs_cl : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
        have hsub_nhds : Icc s 1 ∈ 𝓝[Ici s] s := Icc_mem_nhdsGE_of_mem ⟨le_rfl, hs.2⟩
        exact (((hsp.2.2.2 s hs_cl).mono (Icc_subset_Icc_left hs.1)).mono_of_mem_nhdsWithin hsub_nhds).sub
          (((hsp0.2.2.2 s hs_cl).mono (Icc_subset_Icc_left hs.1)).mono_of_mem_nhdsWithin hsub_nhds))
      (by simp [d, hsp.1, hsp0.1])
      (fun s hs => by
        have hs_cl : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
        have hrew : d' s = β * (Q ((s : ℂ) * β, φ_fun β z s) - Q ((s : ℂ) * β₀, φ_fun β₀ z₀ s)) +
            (β - β₀) * Q ((s : ℂ) * β₀, φ_fun β₀ z₀ s) := by dsimp only [d']; ring
        rw [hrew]
        have hp1 : ((s : ℂ) * β, φ_fun β z s) ∈ closedBall (0 : ℂ) r₁ ×ˢ closedBall (0 : ℂ) (B_φ r₁) :=
          ⟨mem_closedBall_zero_iff.mpr (by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
            exact le_trans (mul_le_of_le_one_left (norm_nonneg β) hs_cl.2) (mem_closedBall_zero_iff.mp hβ)),
           mem_closedBall_zero_iff.mpr (le_trans (hsp.2.1 s hs_cl) (hB_mono β hβ))⟩
        have hp0 : ((s : ℂ) * β₀, φ_fun β₀ z₀ s) ∈ closedBall (0 : ℂ) r₁ ×ˢ closedBall (0 : ℂ) (B_φ r₁) :=
          ⟨mem_closedBall_zero_iff.mpr (by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
            exact le_trans (mul_le_of_le_one_left (norm_nonneg β₀) hs_cl.2) hβ₀_lt.le),
           mem_closedBall_zero_iff.mpr (le_trans (hsp0.2.1 s hs_cl) (hB_mono β₀ (mem_closedBall_zero_iff.mpr hβ₀_lt.le)))⟩
        have hlip := hL_Q.dist_le_mul _ hp1 _ hp0
        rw [dist_eq_norm, dist_eq_norm, Prod.norm_def] at hlip
        have hfst : ‖(s : ℂ) * β - (s : ℂ) * β₀‖ ≤ ‖β - β₀‖ := by
          rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
          exact mul_le_of_le_one_left (norm_nonneg _) hs_cl.2
        have hmax : max ‖(s : ℂ) * β - (s : ℂ) * β₀‖ ‖d s‖ ≤ ‖β - β₀‖ + ‖d s‖ :=
          max_le (le_add_of_le_of_nonneg hfst (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
        have h1 : ‖β * (Q ((s : ℂ) * β, φ_fun β z s) - Q ((s : ℂ) * β₀, φ_fun β₀ z₀ s))‖ ≤
            r₁ * ((L_Q : ℝ) * (‖β - β₀‖ + ‖d s‖)) := by
          rw [norm_mul]
          exact mul_le_mul (mem_closedBall_zero_iff.mp hβ)
            (le_trans hlip (mul_le_mul_of_nonneg_left hmax L_Q.coe_nonneg)) (norm_nonneg _) hr₁_pos.le
        have h2 : ‖(β - β₀) * Q ((s : ℂ) * β₀, φ_fun β₀ z₀ s)‖ ≤ M_Q * ‖β - β₀‖ := by
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hM_Q _ hp0) (norm_nonneg _)
        calc ‖β * (Q ((s : ℂ) * β, φ_fun β z s) - Q ((s : ℂ) * β₀, φ_fun β₀ z₀ s)) +
                (β - β₀) * Q ((s : ℂ) * β₀, φ_fun β₀ z₀ s)‖
            ≤ r₁ * ((L_Q : ℝ) * (‖β - β₀‖ + ‖d s‖)) + M_Q * ‖β - β₀‖ :=
              le_trans (norm_add_le _ _) (add_le_add h1 h2)
          _ = (r₁ * (L_Q : ℝ)) * ‖d s‖ + (r₁ * (L_Q : ℝ) + M_Q) * ‖β - β₀‖ := by ring)
      t ht
    have hK_nn : 0 ≤ r₁ * (L_Q : ℝ) := mul_nonneg hr₁_pos.le L_Q.coe_nonneg
    have hε_nn : 0 ≤ (r₁ * (L_Q : ℝ) + M_Q) * ‖β - β₀‖ := mul_nonneg (add_nonneg hK_nn hM_Q_nn) (norm_nonneg _)
    rw [sub_zero] at hgron
    exact le_trans hgron (gronwallBound_le_add_mul_exp (norm_nonneg _) hK_nn hε_nn ht.1 ht.2)
  have hJ_cont : ContinuousWithinAt (Function.uncurry J) (ball (0 : ℂ) (1 / 3) ×ˢ Kset) (β₀, z₀) := by
    let S_box : Set (ℂ × ℂ) := closedBall (0 : ℂ) r₁ ×ˢ closedBall (0 : ℂ) (B_φ r₁)
    have hS_sub : S_box ⊆ ball (0 : ℂ) (1 / 2) ×ˢ univ :=
      prod_mono (closedBall_subset_ball hr₁_lt2) (subset_univ _)
    have hQ'_uc : UniformContinuousOn Q' S_box :=
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).uniformContinuousOn_of_continuous
        (hQ'_cd2.continuousOn.mono hS_sub)
    obtain ⟨M_Q', hM_Q'⟩ := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn
      (hQ'_cd2.continuousOn.mono hS_sub)
    rw [Metric.continuousWithinAt_iff]
    intro e he
    have he2 : 0 < e / (2 * (r₁ + 1)) := div_pos he (by positivity)
    rw [Metric.uniformContinuousOn_iff] at hQ'_uc
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hQ'_uc (e / (2 * (r₁ + 1))) he2
    let C_exp : ℝ := Real.exp (r₁ * (L_Q : ℝ))
    let C_β : ℝ := (r₁ * (L_Q : ℝ) + M_Q) * C_exp + 1
    let δ₂ : ℝ := min (r₁ - ‖β₀‖) (min (δ₁ / (2 * (C_exp + C_β))) (e / (2 * (max M_Q' 0 + 1))))
    have hδ₂_pos : 0 < δ₂ := lt_min (by linarith) (lt_min (div_pos hδ₁_pos (by positivity))
      (div_pos he (by positivity)))
    refine ⟨δ₂, hδ₂_pos, fun p hp hdist => ?_⟩
    rcases p with ⟨β, z⟩
    rcases hp with ⟨hβ3, hz⟩
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, max_lt_iff] at hdist
    dsimp only at hdist
    have hβ_cl : β ∈ closedBall (0 : ℂ) r₁ := by
      rw [mem_closedBall_zero_iff]
      have h1 : ‖β - β₀‖ < r₁ - ‖β₀‖ := lt_of_lt_of_le hdist.1 (min_le_left _ _)
      linarith [norm_sub_norm_le β β₀]
    have hφ_int : ∀ β' ∈ ball (0 : ℂ) (1 / 3), ∀ z' ∈ Kset,
        IntervalIntegrable (fun t : ℝ => β' * Q' ((t : ℂ) * β', φ_fun β' z' t)) MeasureTheory.volume 0 1 := by
      intro β' hβ' z' hz'
      have hcont : ContinuousOn (fun t : ℝ => β' * Q' ((t : ℂ) * β', φ_fun β' z' t)) (uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        refine continuousOn_const.mul (hQ'_cd2.continuousOn.comp
          ((Complex.continuous_ofReal.mul continuous_const).continuousOn.prodMk
            (fun t ht => ((hφ_spec hβ' hz').2.2.2 t ht).continuousWithinAt))
          (fun t ht => ⟨mem_ball_zero_iff.mpr (by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
            exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2)
              (lt_trans (mem_ball_zero_iff.mp hβ') (by norm_num))), mem_univ _⟩))
      exact hcont.intervalIntegrable
    rw [dist_eq_norm]
    change ‖J β z - J β₀ z₀‖ < e
    rw [show J β z - J β₀ z₀ = ∫ t in (0 : ℝ)..1,
        (β * Q' ((t : ℂ) * β, φ_fun β z t) - β₀ * Q' ((t : ℂ) * β₀, φ_fun β₀ z₀ t)) from
      (intervalIntegral.integral_sub (hφ_int β hβ3 z hz) (hφ_int β₀ hβ₀ z₀ hz₀)).symm]
    have hbd : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖β * Q' ((t : ℂ) * β, φ_fun β z t) - β₀ * Q' ((t : ℂ) * β₀, φ_fun β₀ z₀ t)‖ ≤
          r₁ * (e / (2 * (r₁ + 1))) + (max M_Q' 0) * ‖β - β₀‖ := by
      intro t ht
      have hp1 : ((t : ℂ) * β, φ_fun β z t) ∈ S_box :=
        ⟨mem_closedBall_zero_iff.mpr (by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
          exact le_trans (mul_le_of_le_one_left (norm_nonneg β) ht.2) (mem_closedBall_zero_iff.mp hβ_cl)),
         mem_closedBall_zero_iff.mpr (le_trans ((hφ_spec hβ3 hz).2.1 t ht) (hB_mono β hβ_cl))⟩
      have hp0 : ((t : ℂ) * β₀, φ_fun β₀ z₀ t) ∈ S_box :=
        ⟨mem_closedBall_zero_iff.mpr (by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
          exact le_trans (mul_le_of_le_one_left (norm_nonneg β₀) ht.2) hβ₀_lt.le),
         mem_closedBall_zero_iff.mpr (le_trans ((hφ_spec hβ₀ hz₀).2.1 t ht)
           (hB_mono β₀ (mem_closedBall_zero_iff.mpr hβ₀_lt.le)))⟩
      have hdist_p : dist ((t : ℂ) * β, φ_fun β z t) ((t : ℂ) * β₀, φ_fun β₀ z₀ t) < δ₁ := by
        rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, max_lt_iff]
        dsimp only
        have hδ_le : δ₂ ≤ δ₁ / (2 * (C_exp + C_β)) := le_trans (min_le_right _ _) (min_le_left _ _)
        have hC_ge1 : (1 : ℝ) ≤ C_exp := Real.one_le_exp (mul_nonneg hr₁_pos.le L_Q.coe_nonneg)
        have hCβ_ge1 : (1 : ℝ) ≤ C_β := by dsimp only [C_β]; linarith [mul_nonneg (add_nonneg (mul_nonneg hr₁_pos.le L_Q.coe_nonneg) hM_Q_nn) (by linarith : (0 : ℝ) ≤ C_exp)]
        refine ⟨?_, ?_⟩
        · rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
          have h1 : t * ‖β - β₀‖ ≤ ‖β - β₀‖ := mul_le_of_le_one_left (norm_nonneg _) ht.2
          have h2 : δ₁ / (2 * (C_exp + C_β)) < δ₁ := by
            rw [div_lt_iff₀ (by linarith)]; nlinarith
          have hβ_lt_δ2 : ‖β - β₀‖ < δ₂ := hdist.1
          linarith
        · have h1 : ‖φ_fun β z t - φ_fun β₀ z₀ t‖ ≤
              (‖z - z₀‖ + (r₁ * (L_Q : ℝ) + M_Q) * ‖β - β₀‖) * C_exp := hφ_unif β hβ_cl z hz t ht
          have h2 : (‖z - z₀‖ + (r₁ * (L_Q : ℝ) + M_Q) * ‖β - β₀‖) * C_exp ≤
              (C_exp + C_β) * max ‖β - β₀‖ ‖z - z₀‖ := by
            have hle1 : ‖z - z₀‖ ≤ max ‖β - β₀‖ ‖z - z₀‖ := le_max_right _ _
            have hle2 : ‖β - β₀‖ ≤ max ‖β - β₀‖ ‖z - z₀‖ := le_max_left _ _
            have hmax_nn : 0 ≤ max ‖β - β₀‖ ‖z - z₀‖ := le_trans (norm_nonneg _) hle1
            have hnn : 0 ≤ (r₁ * (L_Q : ℝ) + M_Q) * C_exp := by positivity
            have ha : ‖z - z₀‖ * C_exp ≤ max ‖β - β₀‖ ‖z - z₀‖ * C_exp :=
              mul_le_mul_of_nonneg_right hle1 (by linarith)
            have hb : ((r₁ * (L_Q : ℝ) + M_Q) * C_exp) * ‖β - β₀‖ ≤
                ((r₁ * (L_Q : ℝ) + M_Q) * C_exp) * max ‖β - β₀‖ ‖z - z₀‖ :=
              mul_le_mul_of_nonneg_left hle2 hnn
            have hc : (r₁ * (L_Q : ℝ) + M_Q) * C_exp ≤ C_β := by dsimp only [C_β]; linarith
            have hd : ((r₁ * (L_Q : ℝ) + M_Q) * C_exp) * max ‖β - β₀‖ ‖z - z₀‖ ≤
                C_β * max ‖β - β₀‖ ‖z - z₀‖ :=
              mul_le_mul_of_nonneg_right hc hmax_nn
            linarith
          have h3 : max ‖β - β₀‖ ‖z - z₀‖ < δ₂ := max_lt hdist.1 hdist.2
          have h4 : (C_exp + C_β) * δ₂ ≤ δ₁ / 2 := by
            have : (C_exp + C_β) * (δ₁ / (2 * (C_exp + C_β))) = δ₁ / 2 := by
              field_simp [show C_exp + C_β ≠ 0 by linarith]
            nlinarith
          have h5 : (C_exp + C_β) * max ‖β - β₀‖ ‖z - z₀‖ < (C_exp + C_β) * δ₂ :=
            mul_lt_mul_of_pos_left h3 (by linarith)
          linarith
      have hQ'_lt : ‖Q' ((t : ℂ) * β, φ_fun β z t) - Q' ((t : ℂ) * β₀, φ_fun β₀ z₀ t)‖ <
          e / (2 * (r₁ + 1)) := by
        simpa [dist_eq_norm] using hδ₁ _ hp1 _ hp0 hdist_p
      have hrew : β * Q' ((t : ℂ) * β, φ_fun β z t) - β₀ * Q' ((t : ℂ) * β₀, φ_fun β₀ z₀ t) =
          β * (Q' ((t : ℂ) * β, φ_fun β z t) - Q' ((t : ℂ) * β₀, φ_fun β₀ z₀ t)) +
            (β - β₀) * Q' ((t : ℂ) * β₀, φ_fun β₀ z₀ t) := by ring
      rw [hrew]
      have h1 : ‖β * (Q' ((t : ℂ) * β, φ_fun β z t) - Q' ((t : ℂ) * β₀, φ_fun β₀ z₀ t))‖ ≤
          r₁ * (e / (2 * (r₁ + 1))) := by
        rw [norm_mul]
        exact mul_le_mul (mem_closedBall_zero_iff.mp hβ_cl) hQ'_lt.le (norm_nonneg _) hr₁_pos.le
      have h2 : ‖(β - β₀) * Q' ((t : ℂ) * β₀, φ_fun β₀ z₀ t)‖ ≤ max M_Q' 0 * ‖β - β₀‖ := by
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (le_trans (hM_Q' _ hp0) (le_max_left _ _)) (norm_nonneg _)
      exact le_trans (norm_add_le _ _) (add_le_add h1 h2)
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := r₁ * (e / (2 * (r₁ + 1))) + (max M_Q' 0) * ‖β - β₀‖)
      (fun t ht => by
        rw [Set.uIoc_of_le zero_le_one] at ht
        exact hbd t (Ioc_subset_Icc_self ht))
    rw [sub_zero, abs_one, mul_one] at hint_le
    have hterm1 : r₁ * (e / (2 * (r₁ + 1))) < e / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hterm2 : max M_Q' 0 * ‖β - β₀‖ < e / 2 := by
      have hδ_le : δ₂ ≤ e / (2 * (max M_Q' 0 + 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
      have h1 : ‖β - β₀‖ < e / (2 * (max M_Q' 0 + 1)) := lt_of_lt_of_le hdist.1 hδ_le
      have h2 : max M_Q' 0 * (e / (2 * (max M_Q' 0 + 1))) < e / 2 := by
        rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [le_max_right M_Q' 0]
      have h3 : max M_Q' 0 * ‖β - β₀‖ ≤ max M_Q' 0 * (e / (2 * (max M_Q' 0 + 1))) :=
        mul_le_mul_of_nonneg_left h1.le (le_max_right M_Q' 0)
      linarith
    linarith
  exact (hJ_cont.const_mul (1 / 2 : ℂ)).cexp

private lemma prove_H1_root_sum {n : ℕ} (hn2 : 2 ≤ n) {R : ℝ} {F : ℂ[X]}
    (hFm : F.Monic) (hFd : F.natDegree = n)
    {α : ℂ → Fin (n - 1) → ℂ}
    (hF0 : polyOf (α 0) = F)
    (hα_deriv : ∀ β ∈ ball (0 : ℂ) (1 / 2), HasDerivAt α (remCoeffs (α β)) β)
    (hQ_cd2 : ContDiffOn ℂ 2 (fun p : ℂ × ℂ => (qPoly n (polyOf (α p.1))).eval p.2)
      (ball (0 : ℂ) (1 / 2) ×ˢ univ))
    {φ_fun : ℂ → ℂ → ℝ → ℂ}
    (hφ_spec : ∀ {β z : ℂ}, β ∈ ball (0 : ℂ) (1 / 3) → z ∈ {z : ℂ | ‖F.eval z‖ ≤ 3} →
      φ_fun β z 0 = z ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ‖φ_fun β z t‖ ≤ max 1 ((n : ℝ) * R + 3 / (1 - 3 * ‖β‖))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (polyOf (α ((t : ℂ) * β))).eval (φ_fun β z t) = F.eval z / (1 - (t : ℂ) * β * F.eval z)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (φ_fun β z)
        (β * (qPoly n (polyOf (α ((t : ℂ) * β)))).eval (φ_fun β z t)) (Icc 0 1) t))
    {r : ℝ} (hr : r ∈ Set.Icc (-3 : ℝ) 3)
    (hreg : ∀ z : ℂ, F.eval z = (r : ℂ) → F.derivative.eval z ≠ 0)
    {β : ℂ} (hβ : β ∈ Metric.ball (0 : ℂ) (1 / 3)) :
    let F_ : ℂ → ℂ[X] := fun b => polyOf (α b)
    let Q' : ℂ × ℂ → ℂ := fun p => (qPoly n (F_ p.1)).derivative.eval p.2
    let u : ℂ → ℂ → ℂ := fun b z => Complex.exp (1 / 2 * ∫ t in (0 : ℝ)..1, b * Q' ((t : ℂ) * b, φ_fun b z t))
    let M : ℂ → ℂ → ℂ := fun b w => w / (1 - b * w)
    let S : ℂ[X] → ℂ → ℝ := fun P w => ((P - C w).roots.map (fun z => ‖P.derivative.eval z‖⁻¹)).sum
    S (F_ β) (M β (r : ℂ)) / ‖1 - β * (r : ℂ)‖ ^ 2 =
      ((F - C (r : ℂ)).roots.map (fun z => ‖u β z‖ ^ 2 / ‖F.derivative.eval z‖)).sum := by
  intro F_ Q' u M S
  have hF_mon : ∀ b, (F_ b).Monic := fun b => monic_polyOf hn2 (α b)
  have hF_deg : ∀ b, (F_ b).natDegree = n := fun b => natDegree_polyOf hn2 (α b)
  let Q : ℂ × ℂ → ℂ := fun p => (qPoly n (F_ p.1)).eval p.2
  let Kset : Set ℂ := {z : ℂ | ‖F.eval z‖ ≤ 3}
  let B_φ : ℝ → ℝ := fun r => max 1 ((n : ℝ) * R + 3 / (1 - 3 * r))
  let Φ : ℂ → ℂ → ℂ := fun b z => φ_fun b z 1
  have hΦ_inj : Set.InjOn (Φ β) Kset := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have hsp1 := hφ_spec hβ hz₁
    have hsp2 := hφ_spec hβ hz₂
    let f₁ : ℝ → ℂ := fun s => φ_fun β z₁ (1 - s)
    let f₂ : ℝ → ℂ := fun s => φ_fun β z₂ (1 - s)
    let r₁ : ℝ := max ‖β‖ (1 / 4)
    have hr₁_lt2 : r₁ < 1 / 2 := max_lt (by linarith [mem_ball_zero_iff.mp hβ]) (by norm_num)
    obtain ⟨_, _, L_Q, _, _, _, _, _, hL_Q, _⟩ := lip_bounds_of_contDiffOn_box hQ_cd2 hr₁_lt2 (C := B_φ ‖β‖)
    let K_rev : ℝ≥0 := ⟨‖β‖, norm_nonneg β⟩ * L_Q
    have hlip_rev : ∀ s ∈ Ico (0 : ℝ) 1,
        LipschitzOnWith K_rev (fun w => -(β * Q (((1 - s : ℝ) : ℂ) * β, w))) (closedBall (0 : ℂ) (B_φ ‖β‖)) := by
      intro s hs
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro w₁ hw₁ w₂ hw₂
      rw [dist_eq_norm, neg_sub_neg, ← mul_sub, norm_mul]
      have hs_mem : ((1 - s : ℝ) : ℂ) * β ∈ closedBall (0 : ℂ) r₁ := by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hs.2])]
        exact le_trans (mul_le_of_le_one_left (norm_nonneg β) (by linarith [hs.1])) (le_max_left _ _)
      have h1 := hL_Q.dist_le_mul (((1 - s : ℝ) : ℂ) * β, w₂) ⟨hs_mem, hw₂⟩
        (((1 - s : ℝ) : ℂ) * β, w₁) ⟨hs_mem, hw₁⟩
      rw [dist_eq_norm, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm] at h1
      have hK_eq : (K_rev : ℝ) = ‖β‖ * (L_Q : ℝ) := by dsimp only [K_rev]; push_cast; rfl
      rw [hK_eq]
      calc ‖β‖ * ‖Q (((1 - s : ℝ) : ℂ) * β, w₂) - Q (((1 - s : ℝ) : ℂ) * β, w₁)‖
          ≤ ‖β‖ * ((L_Q : ℝ) * dist w₁ w₂) := mul_le_mul_of_nonneg_left h1 (norm_nonneg β)
        _ = ‖β‖ * (L_Q : ℝ) * dist w₁ w₂ := by ring
    have hf1_cont : ContinuousOn f₁ (Icc 0 1) := by
      have hcont1 : ContinuousOn (φ_fun β z₁) (Icc 0 1) := fun s hs => (hsp1.2.2.2 s hs).continuousWithinAt
      exact hcont1.comp (continuous_const.sub continuous_id).continuousOn
        (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    have hf2_cont : ContinuousOn f₂ (Icc 0 1) := by
      have hcont2 : ContinuousOn (φ_fun β z₂) (Icc 0 1) := fun s hs => (hsp2.2.2.2 s hs).continuousWithinAt
      exact hcont2.comp (continuous_const.sub continuous_id).continuousOn
        (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    have huniq := ODE_solution_unique_of_mem_Icc_right
      (v := fun s w => -(β * Q (((1 - s : ℝ) : ℂ) * β, w)))
      (s := fun _ => closedBall (0 : ℂ) (B_φ ‖β‖))
      (f := f₁) (g := f₂) (K := K_rev) (a := 0) (b := 1)
      hlip_rev hf1_cont
      (fun s hs => by
        have hs1 : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
        have hlin : HasDerivWithinAt (fun u : ℝ => 1 - u) (-1) (Icc s 1) s :=
          ((hasDerivAt_id s).const_sub 1).hasDerivWithinAt
        have hcomp := (hsp1.2.2.2 (1 - s) hs1).scomp s hlin (fun u hu => ⟨by linarith [hu.2], by linarith [hs.1, hu.1]⟩)
        have hsub_nhds : Icc s 1 ∈ 𝓝[Ici s] s := Icc_mem_nhdsGE_of_mem ⟨le_rfl, hs.2⟩
        simpa [f₁, Function.comp_def] using hcomp.mono_of_mem_nhdsWithin hsub_nhds)
      (fun s hs => mem_closedBall_zero_iff.mpr (hsp1.2.1 (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩))
      hf2_cont
      (fun s hs => by
        have hs1 : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
        have hlin : HasDerivWithinAt (fun u : ℝ => 1 - u) (-1) (Icc s 1) s :=
          ((hasDerivAt_id s).const_sub 1).hasDerivWithinAt
        have hcomp := (hsp2.2.2.2 (1 - s) hs1).scomp s hlin (fun u hu => ⟨by linarith [hu.2], by linarith [hs.1, hu.1]⟩)
        have hsub_nhds : Icc s 1 ∈ 𝓝[Ici s] s := Icc_mem_nhdsGE_of_mem ⟨le_rfl, hs.2⟩
        simpa [f₂, Function.comp_def] using hcomp.mono_of_mem_nhdsWithin hsub_nhds)
      (fun s hs => mem_closedBall_zero_iff.mpr (hsp2.2.1 (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩))
      (by simpa [f₁, f₂, Φ] using hEq)
    simpa [f₁, f₂, hsp1.1, hsp2.1] using huniq (right_mem_Icc.mpr zero_le_one)
  have hFr_mon : (F - C (r : ℂ)).Monic :=
    hFm.sub_of_left (Polynomial.degree_lt_degree (by rw [natDegree_C, hFd]; omega))
  have hFr_deg : (F - C (r : ℂ)).natDegree = n := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C, hFd]; omega), hFd]
  have hFβ_mon : (F_ β - C ((r : ℂ) / (1 - β * (r : ℂ)))).Monic :=
    (hF_mon β).sub_of_left (Polynomial.degree_lt_degree (by rw [natDegree_C, hF_deg]; omega))
  have hFβ_deg : (F_ β - C ((r : ℂ) / (1 - β * (r : ℂ)))).natDegree = n := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C, hF_deg]; omega), hF_deg]
  have hFr_card : (F - C (r : ℂ)).roots.card = n := by
    rw [← hFr_deg]; exact (IsAlgClosed.splits (F - C (r : ℂ))).natDegree_eq_card_roots.symm
  have hFβ_card : (F_ β - C ((r : ℂ) / (1 - β * (r : ℂ)))).roots.card = n := by
    rw [← hFβ_deg]; exact (IsAlgClosed.splits _).natDegree_eq_card_roots.symm
  have hFr_nodup : (F - C (r : ℂ)).roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro z
    rw [Polynomial.count_roots]
    by_contra hgt
    push Not at hgt
    have hdvd : (X - C z) ^ 2 ∣ F - C (r : ℂ) :=
      dvd_trans (pow_dvd_pow _ (by omega)) (Polynomial.pow_rootMultiplicity_dvd _ _)
    obtain ⟨q, hq⟩ := hdvd
    have hz_ev : F.eval z = (r : ℂ) := by
      have h1 := congr_arg (fun P : ℂ[X] => P.eval z) hq
      simp only [eval_sub, eval_C, eval_mul, eval_pow, eval_X, sub_self, zero_pow (by norm_num : 2 ≠ 0),
        zero_mul] at h1
      exact sub_eq_zero.mp h1
    have hder0 : F.derivative.eval z = 0 := by
      have h1 := congr_arg (fun P : ℂ[X] => P.derivative.eval z) hq
      simp [derivative_sub, derivative_C, derivative_mul, derivative_pow, derivative_X] at h1
      exact h1
    exact hreg z hz_ev hder0
  have hmem_K : ∀ z : ℂ, F.eval z = (r : ℂ) → z ∈ Kset := by
    intro z hz_ev
    show ‖F.eval z‖ ≤ 3
    rw [hz_ev, Complex.norm_real, Real.norm_eq_abs, abs_le]; exact hr
  have hmap_nodup : ((F - C (r : ℂ)).roots.map (Φ β)).Nodup := by
    refine Multiset.Nodup.map_on ?_ hFr_nodup
    intro z₁ hz₁ z₂ hz₂ hEq
    have hz1_ev : F.eval z₁ = (r : ℂ) := sub_eq_zero.mp (by simpa [mem_roots hFr_mon.ne_zero, IsRoot] using hz₁)
    have hz2_ev : F.eval z₂ = (r : ℂ) := sub_eq_zero.mp (by simpa [mem_roots hFr_mon.ne_zero, IsRoot] using hz₂)
    exact hΦ_inj (hmem_K z₁ hz1_ev) (hmem_K z₂ hz2_ev) hEq
  have hmap_sub : ∀ w ∈ (F - C (r : ℂ)).roots.map (Φ β), w ∈ (F_ β - C ((r : ℂ) / (1 - β * (r : ℂ)))).roots := by
    intro w hw
    rw [Multiset.mem_map] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    have hz_ev : F.eval z = (r : ℂ) := sub_eq_zero.mp (by simpa [mem_roots hFr_mon.ne_zero, IsRoot] using hz)
    rw [mem_roots hFβ_mon.ne_zero, IsRoot, eval_sub, eval_C, sub_eq_zero]
    simpa [Φ, hz_ev] using (hφ_spec hβ (hmem_K z hz_ev)).2.2.1 1 (right_mem_Icc.mpr zero_le_one)
  have hroots_eq : (F_ β - C ((r : ℂ) / (1 - β * (r : ℂ)))).roots = (F - C (r : ℂ)).roots.map (Φ β) := by
    have hle : (F - C (r : ℂ)).roots.map (Φ β) ≤ (F_ β - C ((r : ℂ) / (1 - β * (r : ℂ)))).roots :=
      (Multiset.le_iff_subset hmap_nodup).mpr hmap_sub
    exact (Multiset.eq_of_le_of_card_le hle (by rw [Multiset.card_map, hFr_card, hFβ_card])).symm
  dsimp only [S, M]
  rw [hroots_eq, Multiset.map_map, div_eq_mul_inv, ← Multiset.sum_map_mul_right]
  congr 1
  refine Multiset.map_congr rfl fun z hz => ?_
  have hz_ev : F.eval z = (r : ℂ) := sub_eq_zero.mp (by simpa [mem_roots hFr_mon.ne_zero, IsRoot] using hz)
  have hsp := hφ_spec hβ (hmem_K z hz_ev)
  have hpt := derivative_transport_identity hn2 hF0 hα_deriv hr hβ hz_ev hsp.1
    (fun t ht => by simpa [hz_ev] using hsp.2.2.1 t ht) hsp.2.2.2
  have hnorm := congr_arg (fun c : ℂ => ‖c‖) hpt
  simp only [norm_mul, norm_pow] at hnorm
  have hF'_pos : 0 < ‖F.derivative.eval z‖ := norm_pos_iff.mpr (hreg z hz_ev)
  have hden_pos : 0 < ‖1 - β * (r : ℂ)‖ := by
    have hprod_lt : ‖β * (r : ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖β‖ * |r| ≤ ‖β‖ * 3 := mul_le_mul_of_nonneg_left (abs_le.mpr hr) (norm_nonneg _)
        _ < 1 := by linarith [mem_ball_zero_iff.mp hβ]
    have htri := norm_sub_norm_le (1 : ℂ) (β * (r : ℂ))
    rw [norm_one] at htri; linarith
  have hu_pos : 0 < ‖u β z‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hFβ'_pos : 0 < ‖(F_ β).derivative.eval (Φ β z)‖ := by
    by_contra h0
    have hzero : ‖(F_ β).derivative.eval (Φ β z)‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
    change ‖(F_ β).derivative.eval (Φ β z)‖ * ‖1 - β * (r : ℂ)‖ ^ 2 * ‖u β z‖ ^ 2 = ‖F.derivative.eval z‖ at hnorm
    rw [hzero, zero_mul, zero_mul] at hnorm
    linarith
  dsimp only [Function.comp_apply]
  change ‖(F_ β).derivative.eval (Φ β z)‖ * ‖1 - β * (r : ℂ)‖ ^ 2 * ‖u β z‖ ^ 2 = ‖F.derivative.eval z‖ at hnorm
  field_simp [hF'_pos.ne', hden_pos.ne', hFβ'_pos.ne']
  linarith


theorem prove_H1 :
    ∀ n : ℕ, 5 ≤ n → n ≤ 7 → ∀ (τ : ℝ) (F : ℂ[X]) (P : ℝ → ℂ[X]),
      0 < τ → τ ≤ (if n = 5 then (1/143:ℝ) else if n = 6 then 1/213 else 1/259) →
      F.Monic → F.natDegree = n → F.coeff (n - 1) = 0 →
      (∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) →
      P 0 = F →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, (P s).Monic ∧ (P s).natDegree = n ∧
        ∀ k : ℕ, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
          (Complex.I * (τ : ℂ) * ((P s) ^ 2 % derivative (P s)).coeff k) (Set.Icc 0 1) s) →
      let M : ℂ → ℂ → ℂ := fun β w => w / (1 - β * w)
      let S : ℂ[X] → ℂ → ℝ := fun Q w =>
        ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
      ∃ (F_ : ℂ → ℂ[X]) (u : ℂ → ℂ → ℂ),
        (∀ β ∈ Metric.ball (0 : ℂ) (1 / 3), (F_ β).Monic ∧ (F_ β).natDegree = n) ∧
        F_ (Complex.I * (τ : ℂ)) = P 1 ∧
        ContinuousOn (Function.uncurry u)
          (Metric.ball (0 : ℂ) (1 / 3) ×ˢ {z : ℂ | ‖F.eval z‖ ≤ 3}) ∧
        (∀ z : ℂ, ‖F.eval z‖ ≤ 3 →
          DifferentiableOn ℂ (fun β => u β z) (Metric.ball (0 : ℂ) (1 / 3)) ∧ u 0 z = 1) ∧
        (∀ r ∈ Set.Icc (-3 : ℝ) 3, (∀ z : ℂ, F.eval z = (r : ℂ) → F.derivative.eval z ≠ 0) →
          ∀ β ∈ Metric.ball (0 : ℂ) (1 / 3),
            S (F_ β) (M β (r : ℂ)) / ‖1 - β * (r : ℂ)‖ ^ 2 =
              ((F - C (r : ℂ)).roots.map (fun z => ‖u β z‖ ^ 2 / ‖F.derivative.eval z‖)).sum) := by
  intro n hn hn7 τ F P hτ hτ0 hFm hFd hFc hFre hP0 hflow
  have hn2 : 2 ≤ n := by omega
  have hFcv : ∀ x : ℂ, F.derivative.IsRoot x → ‖F.eval x‖ ≤ 1 := by
    intro x hx
    obtain ⟨him, hre⟩ := hFre x hx
    have heq : F.eval x = ((F.eval x).re : ℂ) := Complex.ext rfl (by simpa using him)
    rw [heq, Complex.norm_real, Real.norm_eq_abs]; exact hre
  obtain ⟨R, α, hR_nn, hα0, hα_bound, hα_deriv⟩ := exists_complex_mobius_flow hn2 F hFm hFd hFc hFcv
  let F_ : ℂ → ℂ[X] := fun β => polyOf (α β)
  have hF0 : F_ 0 = F := by dsimp only [F_]; rw [hα0]; exact polyOf_coeffsOf hn2 hFm hFd hFc
  have hF_mon : ∀ β, (F_ β).Monic := fun β => monic_polyOf hn2 (α β)
  have hF_deg : ∀ β, (F_ β).natDegree = n := fun β => natDegree_polyOf hn2 (α β)
  have hτ_lt : τ < 1 / 2 := by
    have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have : τ ≤ 1 / 128 := by
      have hn_cases : n = 5 ∨ n = 6 ∨ n = 7 := by omega
      rcases hn_cases with h | h | h <;> rw [h] at hτ0 <;> norm_num at hτ0 <;> linarith
    linarith
  have hF_P1 : F_ (Complex.I * (τ : ℂ)) = P 1 :=
    complex_flow_eq_P1 hn2 hτ hτ_lt hFm hFd hFc hP0 hflow hα0 hα_deriv
  let Q : ℂ × ℂ → ℂ := fun p => (qPoly n (F_ p.1)).eval p.2
  let Q' : ℂ × ℂ → ℂ := fun p => (qPoly n (F_ p.1)).derivative.eval p.2
  have hQ_cd2 : ContDiffOn ℂ 2 Q (ball (0 : ℂ) (1 / 2) ×ˢ univ) := (contDiffOn_qPoly_eval hn2 hα_deriv).1
  have hQ'_cd2 : ContDiffOn ℂ 2 Q' (ball (0 : ℂ) (1 / 2) ×ˢ univ) := (contDiffOn_qPoly_eval hn2 hα_deriv).2
  let Kset : Set ℂ := {z : ℂ | ‖F.eval z‖ ≤ 3}
  let B_φ : ℝ → ℝ := fun r => max 1 ((n : ℝ) * R + 3 / (1 - 3 * r))
  have hB_φ_nn : ∀ r, 0 ≤ B_φ r := fun r => le_trans zero_le_one (le_max_left _ _)
  let φ_fun : ℂ → ℂ → ℝ → ℂ := fun β z =>
    if h : β ∈ ball (0 : ℂ) (1 / 3) ∧ z ∈ Kset then
      Classical.choose (exists_source_flow_single hn2 hFm hFd hR_nn hF0 hα_bound hα_deriv h.1 h.2)
    else fun _ => z
  have hφ_spec : ∀ {β z}, β ∈ ball (0 : ℂ) (1 / 3) → z ∈ Kset →
      φ_fun β z 0 = z ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ‖φ_fun β z t‖ ≤ B_φ ‖β‖) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (F_ ((t : ℂ) * β)).eval (φ_fun β z t) = F.eval z / (1 - (t : ℂ) * β * F.eval z)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (φ_fun β z) (β * Q ((t : ℂ) * β, φ_fun β z t)) (Icc 0 1) t) := by
    intro β z hβ hz
    simp only [φ_fun, dif_pos (And.intro hβ hz)]
    exact Classical.choose_spec (exists_source_flow_single hn2 hFm hFd hR_nn hF0 hα_bound hα_deriv hβ hz)
  let Φ : ℂ → ℂ → ℂ := fun β z => φ_fun β z 1
  -- Scaling invariance
  have hφ_scale : ∀ {β z}, β ∈ ball (0 : ℂ) (1 / 3) → z ∈ Kset → ∀ t ∈ Icc (0 : ℝ) 1,
      φ_fun β z t = Φ ((t : ℂ) * β) z := by
    intro β z hβ hz t ht
    have htβ : (t : ℂ) * β ∈ ball (0 : ℂ) (1 / 3) := by
      rw [mem_ball_zero_iff] at hβ ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg β) ht.2) hβ
    let f₁ : ℝ → ℂ := fun s => φ_fun β z (s * t)
    let f₂ : ℝ → ℂ := fun s => φ_fun ((t : ℂ) * β) z s
    have hsp1 := hφ_spec hβ hz
    have hsp2 := hφ_spec htβ hz
    let r₁ : ℝ := max ‖β‖ (1 / 4)
    have hr₁_lt : r₁ < 1 / 2 := max_lt (by linarith [mem_ball_zero_iff.mp hβ]) (by norm_num)
    let C₀ : ℝ := max (B_φ ‖β‖) (B_φ ‖(t : ℂ) * β‖)
    obtain ⟨_, _, L_Q, _, _, _, _, _, hL_Q, _⟩ := lip_bounds_of_contDiffOn_box hQ_cd2 hr₁_lt (C := C₀)
    let K_u : ℝ≥0 := ⟨‖(t : ℂ) * β‖, norm_nonneg _⟩ * L_Q
    have hlip_u : ∀ s ∈ Ico (0 : ℝ) 1,
        LipschitzOnWith K_u (fun w => ((t : ℂ) * β) * Q ((s : ℂ) * ((t : ℂ) * β), w)) (closedBall (0 : ℂ) C₀) := by
      intro s hs
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro w₁ hw₁ w₂ hw₂
      rw [dist_eq_norm, ← mul_sub, norm_mul]
      have hs_mem : (s : ℂ) * ((t : ℂ) * β) ∈ closedBall (0 : ℂ) r₁ := by
        rw [mem_closedBall_zero_iff, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hs.1, Real.norm_of_nonneg ht.1]
        have hst : s * (t * ‖β‖) ≤ 1 * (1 * ‖β‖) :=
          mul_le_mul (le_of_lt hs.2) (mul_le_mul ht.2 le_rfl (norm_nonneg _) zero_le_one)
            (mul_nonneg ht.1 (norm_nonneg β)) zero_le_one
        exact le_trans (by linarith) (le_max_left _ _)
      have h1 := hL_Q.dist_le_mul ((s : ℂ) * ((t : ℂ) * β), w₁) ⟨hs_mem, hw₁⟩
        ((s : ℂ) * ((t : ℂ) * β), w₂) ⟨hs_mem, hw₂⟩
      rw [dist_eq_norm, Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at h1
      have hK_eq : (K_u : ℝ) = ‖(t : ℂ) * β‖ * (L_Q : ℝ) := by dsimp only [K_u]; push_cast; rfl
      rw [hK_eq]
      calc ‖(t : ℂ) * β‖ * ‖Q ((s : ℂ) * ((t : ℂ) * β), w₁) - Q ((s : ℂ) * ((t : ℂ) * β), w₂)‖
          ≤ ‖(t : ℂ) * β‖ * ((L_Q : ℝ) * dist w₁ w₂) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = ‖(t : ℂ) * β‖ * (L_Q : ℝ) * dist w₁ w₂ := by ring
    have hf1_cont : ContinuousOn f₁ (Icc 0 1) := by
      have hcont1 : ContinuousOn (φ_fun β z) (Icc 0 1) := fun s hs => (hsp1.2.2.2 s hs).continuousWithinAt
      exact hcont1.comp (continuous_id.mul continuous_const).continuousOn
        (fun s hs => ⟨mul_nonneg hs.1 ht.1, mul_le_one₀ hs.2 ht.1 ht.2⟩)
    have hf1_deriv : ∀ s ∈ Ico (0 : ℝ) 1,
        HasDerivWithinAt f₁ (((t : ℂ) * β) * Q ((s : ℂ) * ((t : ℂ) * β), f₁ s)) (Ici s) s := by
      intro s hs
      have hst : s * t ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hs.1 ht.1, mul_le_one₀ (le_of_lt hs.2) ht.1 ht.2⟩
      have hlin : HasDerivWithinAt (fun u : ℝ => u * t) t (Icc s 1) s := by
        simpa using (hasDerivAt_id s).mul_const t |>.hasDerivWithinAt
      have hmaps : Set.MapsTo (fun u : ℝ => u * t) (Icc s 1) (Icc (0 : ℝ) 1) := fun u hu =>
          ⟨mul_nonneg (le_trans hs.1 hu.1) ht.1, mul_le_one₀ hu.2 ht.1 ht.2⟩
      have hcomp := (hsp1.2.2.2 (s * t) hst).scomp s hlin hmaps
      have hsub_nhds : Icc s 1 ∈ 𝓝[Ici s] s := Icc_mem_nhdsGE_of_mem ⟨le_rfl, hs.2⟩
      refine (hcomp.mono_of_mem_nhdsWithin hsub_nhds).congr_deriv ?_
      dsimp only [f₁]
      rw [Complex.real_smul]
      push_cast; rw [mul_assoc]; ring
    have huniq := ODE_solution_unique_of_mem_Icc_right
      (v := fun s w => ((t : ℂ) * β) * Q ((s : ℂ) * ((t : ℂ) * β), w))
      (s := fun _ => closedBall (0 : ℂ) C₀)
      (f := f₁) (g := f₂) (K := K_u) (a := 0) (b := 1)
      hlip_u hf1_cont hf1_deriv
      (fun s hs => mem_closedBall_zero_iff.mpr (le_trans (hsp1.2.1 (s * t)
        ⟨mul_nonneg hs.1 ht.1, mul_le_one₀ (le_of_lt hs.2) ht.1 ht.2⟩) (le_max_left _ _)))
      (fun s hs => (hsp2.2.2.2 s hs).continuousWithinAt)
      (fun s hs => by
        have hsub_nhds : Icc s 1 ∈ 𝓝[Ici s] s := Icc_mem_nhdsGE_of_mem ⟨le_rfl, hs.2⟩
        exact ((hsp2.2.2.2 s (Ico_subset_Icc_self hs)).mono (Icc_subset_Icc_left hs.1)).mono_of_mem_nhdsWithin hsub_nhds)
      (fun s hs => mem_closedBall_zero_iff.mpr (le_trans (hsp2.2.1 s (Ico_subset_Icc_self hs)) (le_max_right _ _)))
      (by simp [f₁, f₂, hsp1.1, hsp2.1])
    simpa [f₁, f₂, Φ] using huniq (right_mem_Icc.mpr zero_le_one)
  -- Holomorphicity of β ↦ Φ β z
  have hΦ_diff : ∀ z ∈ Kset, DifferentiableOn ℂ (fun β => Φ β z) (ball (0 : ℂ) (1 / 3)) := by
    intro z hz β₀ hβ₀
    let r₁ : ℝ := (‖β₀‖ + 1 / 3) / 2
    have hβ₀_lt : ‖β₀‖ < r₁ := by dsimp only [r₁]; linarith [mem_ball_zero_iff.mp hβ₀]
    have hr₁_pos : 0 < r₁ := lt_of_le_of_lt (norm_nonneg β₀) hβ₀_lt
    have hr₁_lt3 : r₁ < 1 / 3 := by dsimp only [r₁]; linarith [mem_ball_zero_iff.mp hβ₀]
    have hr₁_lt2 : r₁ < 1 / 2 := by linarith
    obtain ⟨M_Q, M_D, L_Q, L_D, hM_Q_nn, hM_D_nn, hM_Q, hM_D, hL_Q, hL_D⟩ :=
      lip_bounds_of_contDiffOn_box hQ_cd2 hr₁_lt2 (C := B_φ r₁)
    have hB_mono : ∀ β ∈ closedBall (0 : ℂ) r₁, B_φ ‖β‖ ≤ B_φ r₁ := by
      intro β hβ
      rw [mem_closedBall_zero_iff] at hβ
      apply max_le_max_left 1
      have : 3 / (1 - 3 * ‖β‖) ≤ 3 / (1 - 3 * r₁) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
      linarith
    have hopen : IsOpen (ball (0 : ℂ) (1 / 2) ×ˢ (univ : Set ℂ)) := isOpen_ball.prod isOpen_univ
    have hderiv := hasDerivAt_radial_ode_solution (G := Q) (r₁ := r₁) (C := B_φ r₁)
      hr₁_pos (hB_φ_nn r₁) hM_Q_nn hM_D_nn
      (fun p hp => (hQ_cd2.differentiableOn (by norm_num) p
        ⟨closedBall_subset_ball hr₁_lt2 hp.1, mem_univ _⟩).differentiableAt
        (hopen.mem_nhds ⟨closedBall_subset_ball hr₁_lt2 hp.1, mem_univ _⟩))
      hM_Q hM_D hL_Q hL_D
      (γ := fun β => φ_fun β z) (x₀ := z)
      (fun β hβ => (hφ_spec (closedBall_subset_ball hr₁_lt3 hβ) hz).1)
      (fun β hβ t ht => le_trans ((hφ_spec (closedBall_subset_ball hr₁_lt3 hβ) hz).2.1 t ht) (hB_mono β hβ))
      (fun β hβ t ht => (hφ_spec (closedBall_subset_ball hr₁_lt3 hβ) hz).2.2.2 t ht)
      (mem_ball_zero_iff.mpr hβ₀_lt)
    exact hderiv.differentiableAt.differentiableWithinAt
  let J : ℂ → ℂ → ℂ := fun β z => ∫ t in (0 : ℝ)..1, β * Q' ((t : ℂ) * β, φ_fun β z t)
  let u : ℂ → ℂ → ℂ := fun β z => Complex.exp ((1 / 2 : ℂ) * J β z)
  have hu0 : ∀ z, u 0 z = 1 := by intro z; simp [u, J]
  have hu_diff : ∀ z ∈ Kset, DifferentiableOn ℂ (fun β => u β z) (ball (0 : ℂ) (1 / 3)) := by
    intro z hz
    let f : ℂ → ℂ := fun s => Q' (s, Φ s z)
    have hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) (1 / 3)) := by
      intro s hs
      have hopen : IsOpen (ball (0 : ℂ) (1 / 2) ×ˢ (univ : Set ℂ)) := isOpen_ball.prod isOpen_univ
      have hs2 : s ∈ ball (0 : ℂ) (1 / 2) := ball_subset_ball (by norm_num) hs
      have hQ'_at : DifferentiableAt ℂ Q' (s, Φ s z) :=
        (hQ'_cd2.differentiableOn (by norm_num) (s, Φ s z) ⟨hs2, mem_univ _⟩).differentiableAt
          (hopen.mem_nhds ⟨hs2, mem_univ _⟩)
      exact hQ'_at.differentiableWithinAt.comp s
        (differentiableWithinAt_id.prodMk (hΦ_diff z hz s hs)) (fun _ _ => mem_univ _)
    have hJ_eq : ∀ β ∈ ball (0 : ℂ) (1 / 3), J β z = ∫ t in (0 : ℝ)..1, β * f ((t : ℂ) * β) := by
      intro β hβ
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      simp only [f, hφ_scale hβ hz t ht]
    intro β hβ
    have hJ_at := hasDerivAt_radial_integral hf_diff hβ
    have hJ_diff : DifferentiableWithinAt ℂ (fun b => J b z) (ball (0 : ℂ) (1 / 3)) β :=
      hJ_at.differentiableAt.differentiableWithinAt.congr hJ_eq (hJ_eq β hβ)
    exact (hJ_diff.const_mul (1 / 2 : ℂ)).cexp
  have hu_cont : ContinuousOn (Function.uncurry u) (ball (0 : ℂ) (1 / 3) ×ˢ Kset) :=
    prove_H1_u_cont hQ_cd2 hQ'_cd2 hφ_spec
  refine ⟨F_, u, fun β _ => ⟨hF_mon β, hF_deg β⟩, hF_P1, hu_cont,
    fun z hz => ⟨hu_diff z hz, hu0 z⟩, ?_⟩
  intro r hr hreg β hβ
  exact prove_H1_root_sum hn2 hFm hFd hF0 hα_deriv hQ_cd2 hφ_spec hr hreg hβ

end SourceFlowAndU

end Erdos114ComplexMobiusH1

theorem OMA.solution :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H2_R1.H3 :=
  Erdos114ComplexMobiusH1.prove_H1
