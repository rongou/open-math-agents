import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
Proof of OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1
(Holomorphic Moebius ODE continuation F_beta on ball 0 (2/5)):
- Companion matrix representation of p^2 % p' and the critical-value polynomial C_p.
- Dual-number algebraic identity and density extension for the evolution PDE of C_{P(s)}.
- Critical-value compactness bound (lem:critical-compactness) for centered monic polynomials.
- Global ray continuation on [0, 1] for all beta in ball 0 (2/5) via Picard-Lindelof and Gronwall.
- Local holomorphic Picard iteration on disks ball 0 delta and radial extension to ball 0 (2/5).
-/

namespace Erdos114ComplexMobiusH1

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
lemma hasDerivWithinAt_critPoly_of_ode {n : ℕ} (hn : 2 ≤ n) (c : ℂ)
    {γ : ℝ → Fin (n - 1) → ℂ} {S : Set ℝ} {s : ℝ}
    (hγ : HasDerivWithinAt γ (fun j => c * remCoeffs (γ s) j) S s) (k : ℕ) :
    HasDerivWithinAt (fun t => (critPoly (γ t)).coeff k)
      (c * (critRHS (n - 1) (critPoly (γ s))).coeff k) S s := by
  have hfd := ((differentiable_critPoly_coeff hn k (γ s)).hasFDerivAt).restrictScalars ℝ
  have hcomp := hfd.comp_hasDerivWithinAt s hγ
  have hval : (fderiv ℂ (fun x : Fin (n - 1) → ℂ => (critPoly x).coeff k) (γ s)).restrictScalars ℝ
      (fun j => c * remCoeffs (γ s) j) =
      c * (critRHS (n - 1) (critPoly (γ s))).coeff k := by
    change fderiv ℂ (fun x : Fin (n - 1) → ℂ => (critPoly x).coeff k) (γ s)
      (c • remCoeffs (γ s)) = _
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
noncomputable def critVF (m : ℕ) (c : ℂ) (y : Fin m → ℂ) : Fin m → ℂ :=
  fun k => c * (critRHS m (monicPoly m y)).coeff k

lemma contDiff_critVF (m : ℕ) (c : ℂ) : ContDiff ℂ 1 (critVF m c) := by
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


section ComplexMobiusContinuation

/-- Complex Möbius evolution function w(c, r, s) = r / (1 - c * s * r). -/
noncomputable def mobiusValC (c : ℂ) (r : ℝ) (s : ℝ) : ℂ :=
  (r : ℂ) / (1 - c * (s : ℂ) * (r : ℂ))

lemma mobiusValC_denom_norm_ge {c : ℂ} {r s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hr : |r| ≤ 1) :
    1 - ‖c‖ ≤ ‖1 - c * (s : ℂ) * (r : ℂ)‖ := by
  have hcsr : ‖c * (s : ℂ) * (r : ℂ)‖ ≤ ‖c‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have hs_abs : |s| ≤ 1 := by rw [abs_of_nonneg hs.1]; exact hs.2
    calc ‖c‖ * |s| * |r| ≤ ‖c‖ * 1 * 1 := by
          gcongr
      _ = ‖c‖ := by ring
  have hsub := norm_sub_norm_le (1 : ℂ) (c * (s : ℂ) * (r : ℂ))
  rw [norm_one] at hsub
  linarith

lemma mobiusValC_denom_ne_zero {c : ℂ} {r s : ℝ} (hc : ‖c‖ < 1)
    (hs : s ∈ Icc (0 : ℝ) 1) (hr : |r| ≤ 1) :
    1 - c * (s : ℂ) * (r : ℂ) ≠ 0 := by
  have hge := mobiusValC_denom_norm_ge (c := c) hs hr
  have hpos : 0 < ‖1 - c * (s : ℂ) * (r : ℂ)‖ := by linarith
  exact norm_pos_iff.mp hpos

lemma norm_mobiusValC_le {c : ℂ} {r s : ℝ} (hc : ‖c‖ < 1)
    (hs : s ∈ Icc (0 : ℝ) 1) (hr : |r| ≤ 1) :
    ‖mobiusValC c r s‖ ≤ 1 / (1 - ‖c‖) := by
  unfold mobiusValC
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
  have hge := mobiusValC_denom_norm_ge (c := c) hs hr
  have hpos : 0 < 1 - ‖c‖ := by linarith
  calc |r| / ‖1 - c * (s : ℂ) * (r : ℂ)‖
      ≤ 1 / ‖1 - c * (s : ℂ) * (r : ℂ)‖ := div_le_div_of_nonneg_right hr (norm_nonneg _)
    _ ≤ 1 / (1 - ‖c‖) := one_div_le_one_div_of_le hpos hge

lemma hasDerivAt_mobiusValC {c : ℂ} {r s : ℝ} (hc : ‖c‖ < 1)
    (hs : s ∈ Icc (0 : ℝ) 1) (hr : |r| ≤ 1) :
    HasDerivAt (mobiusValC c r) (c * (mobiusValC c r s) ^ 2) s := by
  unfold mobiusValC
  have hden_deriv : HasDerivAt (fun t : ℝ => 1 - c * (t : ℂ) * (r : ℂ))
      (-(c * (r : ℂ))) s := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => c * (t : ℂ) * (r : ℂ)) (c * 1 * (r : ℂ)) s :=
      (h1.const_mul c).mul_const (r : ℂ)
    simpa [mul_one] using h2.const_sub 1
  have hne := mobiusValC_denom_ne_zero hc hs hr
  have hdiv := (hasDerivAt_const s (r : ℂ)).div hden_deriv hne
  refine hdiv.congr_deriv ?_
  field_simp
  ring

/-- Forward-in-time uniqueness of critical-value polynomial along y' = c • remCoeffs y on [0, s₁]. -/
lemma critPoly_eq_mobiusC_of_ode {n : ℕ} (hn : 2 ≤ n) {c : ℂ} (hc : ‖c‖ < 1)
    {s₁ : ℝ} (hs₁ : s₁ ∈ Icc (0 : ℝ) 1)
    {α : ℝ → Fin (n - 1) → ℂ}
    (hα_ode : ∀ s ∈ Icc 0 s₁,
      HasDerivWithinAt α (c • remCoeffs (α s)) (Icc 0 s₁) s)
    {r : Fin (n - 1) → ℝ} (hr : ∀ j, |r j| ≤ 1)
    (hinit : critPoly (α 0) = ∏ j : Fin (n - 1), (X - C (r j : ℂ))) :
    ∀ s ∈ Icc 0 s₁, critPoly (α s) = ∏ j : Fin (n - 1), (X - C (mobiusValC c (r j) s)) := by
  let Mpoly : ℝ → ℂ[X] := fun s => ∏ j : Fin (n - 1), (X - C (mobiusValC c (r j) s))
  let cvec : ℝ → Fin (n - 1) → ℂ := fun s k => (critPoly (α s)).coeff k
  let mvec : ℝ → Fin (n - 1) → ℂ := fun s k => (Mpoly s).coeff k
  have hc_mon : ∀ s, (critPoly (α s)).Monic := fun s => Matrix.charpoly_monic _
  have hc_deg : ∀ s, (critPoly (α s)).natDegree = n - 1 := by
    intro s; rw [critPoly, critPolyOfPoly, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hm_mon : ∀ s, (Mpoly s).Monic := fun s => monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have hm_deg : ∀ s, (Mpoly s).natDegree = n - 1 := by
    intro s; rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)]; simp
  have hc_deriv : ∀ s ∈ Icc 0 s₁,
      HasDerivWithinAt cvec (critVF (n - 1) c (cvec s)) (Icc 0 s₁) s := by
    intro s hs
    rw [hasDerivWithinAt_pi]
    intro k
    have h1 := hasDerivWithinAt_critPoly_of_ode hn c (hα_ode s hs) k
    have hmp : monicPoly (n - 1) (cvec s) = critPoly (α s) :=
      monicPoly_of_monic (hc_mon s) (hc_deg s)
    have hder_eq : critVF (n - 1) c (cvec s) k =
        c * (critRHS (n - 1) (critPoly (α s))).coeff k := by
      dsimp only [critVF]; rw [hmp]
    rw [hder_eq]
    exact h1
  have hm_deriv : ∀ s ∈ Icc 0 s₁,
      HasDerivAt mvec (critVF (n - 1) c (mvec s)) s := by
    intro s hs
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, le_trans hs.2 hs₁.2⟩
    rw [hasDerivAt_pi]
    intro k
    have h1 := hasDerivAt_prod_X_sub_C_of_sq Finset.univ (w := fun j => mobiusValC c (r j))
      (c := c) (s := s) (fun j _ => hasDerivAt_mobiusValC hc hs01 (hr j)) k
    have hmp : monicPoly (n - 1) (mvec s) = Mpoly s :=
      monicPoly_of_monic (hm_mon s) (hm_deg s)
    have hcm1 : (Mpoly s).coeff (n - 1 - 1) = -∑ j : Fin (n - 1), mobiusValC c (r j) s := by
      have := prod_X_sub_C_coeff_sub_one Finset.univ (fun j : Fin (n - 1) => mobiusValC c (r j) s)
        (by simp; omega)
      simpa [Mpoly] using this
    refine h1.congr_deriv ?_
    simp only [critVF, hmp, critRHS, Finset.card_univ, Fintype.card_fin, hcm1, map_neg,
      sub_neg_eq_add]
    rfl
  have hc_cont : ContinuousOn cvec (Icc 0 s₁) :=
    fun s hs => (hc_deriv s hs).continuousWithinAt
  have hm_cont : ContinuousOn mvec (Icc 0 s₁) :=
    fun s hs => (hm_deriv s hs).continuousAt.continuousWithinAt
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hc_cont
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hm_cont
  let B : ℝ := max (max B₁ B₂) 1
  obtain ⟨K, hK⟩ := lipschitzOnWith_closedBall_of_contDiff
    (contDiff_critVF (n - 1) c) (0 : Fin (n - 1) → ℂ) B
  have hc_mem : ∀ t ∈ Ico 0 s₁, cvec t ∈ closedBall (0 : Fin (n - 1) → ℂ) B := by
    intro t ht
    rw [mem_closedBall_zero_iff]
    exact le_trans (hB₁ t (Ico_subset_Icc_self ht)) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hm_mem : ∀ t ∈ Ico 0 s₁, mvec t ∈ closedBall (0 : Fin (n - 1) → ℂ) B := by
    intro t ht
    rw [mem_closedBall_zero_iff]
    exact le_trans (hB₂ t (Ico_subset_Icc_self ht)) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hc_deriv_Ici : ∀ t ∈ Ico 0 s₁,
      HasDerivWithinAt cvec (critVF (n - 1) c (cvec t)) (Ici t) t := by
    intro t ht
    have h1 := hc_deriv t (Ico_subset_Icc_self ht)
    have hnhds : Icc 0 s₁ ∈ nhdsWithin t (Ici t) :=
      Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (fun u hu => ⟨le_trans ht.1 hu.1, hu.2⟩)
    exact h1.mono_of_mem_nhdsWithin hnhds
  have hm_deriv_Ici : ∀ t ∈ Ico 0 s₁,
      HasDerivWithinAt mvec (critVF (n - 1) c (mvec t)) (Ici t) t :=
    fun t ht => (hm_deriv t (Ico_subset_Icc_self ht)).hasDerivWithinAt
  have hinit_f : dist (cvec 0) (mvec 0) ≤ 0 := by
    have h0 : cvec 0 = mvec 0 := by
      ext k
      simp only [cvec, mvec, Mpoly, mobiusValC, Complex.ofReal_zero, mul_zero, zero_mul, sub_zero,
        div_one, hinit]
    rw [h0, dist_self]
  have hdist := dist_le_of_trajectories_ODE_of_mem (v := fun _ y => critVF (n - 1) c y)
    (s := fun _ => closedBall 0 B)
    (fun _ _ => hK) hc_cont hc_deriv_Ici hc_mem hm_cont hm_deriv_Ici hm_mem hinit_f
  intro s hs
  have hd0 : dist (cvec s) (mvec s) ≤ 0 := by simpa using hdist s hs
  have heq_vec : cvec s = mvec s := dist_le_zero.mp hd0
  change critPoly (α s) = Mpoly s
  rw [← monicPoly_of_monic (hc_mon s) (hc_deg s), ← monicPoly_of_monic (hm_mon s) (hm_deg s)]
  exact congr_arg (monicPoly (n - 1)) heq_vec

/-- ODE uniqueness for y' = c • remCoeffs y on [a, b] when both solutions stay bounded. -/
lemma ode_eq_of_mem_closedBall {n : ℕ} (hn : 2 ≤ n) (c : ℂ) {a b M : ℝ}
    {f₁ f₂ : ℝ → Fin (n - 1) → ℂ}
    (hf₁_mem : ∀ t ∈ Icc a b, f₁ t ∈ closedBall (0 : Fin (n - 1) → ℂ) M)
    (hf₂_mem : ∀ t ∈ Icc a b, f₂ t ∈ closedBall (0 : Fin (n - 1) → ℂ) M)
    (hf₁_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt f₁ (c • remCoeffs (f₁ t)) (Icc a b) t)
    (hf₂_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt f₂ (c • remCoeffs (f₂ t)) (Icc a b) t)
    (hinit : f₁ a = f₂ a) :
    ∀ t ∈ Icc a b, f₁ t = f₂ t := by
  have hV_cd : ContDiff ℂ 1 (fun y : Fin (n - 1) → ℂ => c • remCoeffs y) := by
    rw [contDiff_pi]
    intro k
    exact contDiff_const.mul ((contDiff_pi.mp (contDiff_remCoeffs hn)) k)
  obtain ⟨K, hK⟩ := lipschitzOnWith_closedBall_of_contDiff hV_cd 0 M
  have hf₁_cont : ContinuousOn f₁ (Icc a b) := fun t ht => (hf₁_deriv t ht).continuousWithinAt
  have hf₂_cont : ContinuousOn f₂ (Icc a b) := fun t ht => (hf₂_deriv t ht).continuousWithinAt
  have hf₁_Ici : ∀ t ∈ Ico a b, HasDerivWithinAt f₁ (c • remCoeffs (f₁ t)) (Ici t) t := by
    intro t ht
    have hnhds : Icc a b ∈ nhdsWithin t (Ici t) :=
      Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (fun u hu => ⟨le_trans ht.1 hu.1, hu.2⟩)
    exact (hf₁_deriv t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin hnhds
  have hf₂_Ici : ∀ t ∈ Ico a b, HasDerivWithinAt f₂ (c • remCoeffs (f₂ t)) (Ici t) t := by
    intro t ht
    have hnhds : Icc a b ∈ nhdsWithin t (Ici t) :=
      Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (fun u hu => ⟨le_trans ht.1 hu.1, hu.2⟩)
    exact (hf₂_deriv t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin hnhds
  have hdist := dist_le_of_trajectories_ODE_of_mem (v := fun _ y => c • remCoeffs y)
    (s := fun _ => closedBall 0 M)
    (fun _ _ => hK) hf₁_cont hf₁_Ici (fun t ht => hf₁_mem t (Ico_subset_Icc_self ht))
    hf₂_cont hf₂_Ici (fun t ht => hf₂_mem t (Ico_subset_Icc_self ht))
    (by rw [hinit, dist_self])
  intro t ht
  exact dist_le_zero.mp (by simpa using hdist t ht)

/-- Local holomorphic ODE solver on ball 0 δ via complex Picard iteration. -/
lemma exists_holomorphic_ode_ball {n : ℕ} (hn : 2 ≤ n)
    {R M_V : ℝ} {K_V : NNReal} (_hR : 0 ≤ R) (_hM_V : 0 ≤ M_V)
    (hV_bound : ∀ y ∈ closedBall (0 : Fin (n - 1) → ℂ) (R + 1), ‖remCoeffs y‖ ≤ M_V)
    (hV_lip : LipschitzOnWith K_V (remCoeffs (n := n)) (closedBall 0 (R + 1)))
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_M : δ * M_V ≤ 1) (hδ_K : δ * (K_V : ℝ) ≤ 1 / 2)
    (y₀ : Fin (n - 1) → ℂ) (hy₀ : ‖y₀‖ ≤ R) :
    ∃ ψ : ℂ → Fin (n - 1) → ℂ,
      ψ 0 = y₀ ∧
      (∀ z ∈ ball (0 : ℂ) δ, ‖ψ z‖ ≤ R + 1) ∧
      (∀ z ∈ ball (0 : ℂ) δ, HasDerivAt ψ (remCoeffs (ψ z)) z) := by
  let V : (Fin (n - 1) → ℂ) → (Fin (n - 1) → ℂ) := remCoeffs
  have hV_cd : ContDiff ℂ 1 V := contDiff_remCoeffs hn
  have hV_diff : Differentiable ℂ V := hV_cd.differentiable (by simp)
  have hV_cont : Continuous V := hV_cd.continuous
  let picardStep : (ℂ → Fin (n - 1) → ℂ) → (ℂ → Fin (n - 1) → ℂ) :=
    fun g z => y₀ + z • ∫ t in (0 : ℝ)..1, V (g ((t : ℂ) * z))
  let ψ : ℕ → ℂ → Fin (n - 1) → ℂ := fun m => Nat.rec (fun _ => y₀) (fun _ g => picardStep g) m
  have hψ_zero : ∀ z, ψ 0 z = y₀ := fun _ => rfl
  have hψ_succ : ∀ m z, ψ (m + 1) z = y₀ + z • ∫ t in (0 : ℝ)..1, V (ψ m ((t : ℂ) * z)) :=
    fun _ _ => rfl
  have hstep_diff : ∀ g : ℂ → Fin (n - 1) → ℂ,
      DifferentiableOn ℂ g (ball 0 δ) → DifferentiableOn ℂ (picardStep g) (ball 0 δ) := by
    intro g hg_diff
    have hH_diff : DifferentiableOn ℂ (fun z => ∫ t in (0 : ℝ)..1, V (g ((t : ℂ) * z))) (ball 0 δ) := by
      intro z₀ hz₀
      rw [mem_ball_zero_iff] at hz₀
      let r : ℝ := (δ - ‖z₀‖) / 2
      have hr_pos : 0 < r := by dsimp [r]; linarith
      let ρ : ℝ := ‖z₀‖ + r
      have hρ_lt : ρ < δ := by dsimp [ρ, r]; linarith
      have hcb_sub : closedBall (0 : ℂ) ρ ⊆ ball 0 δ := fun w hw => by
        rw [mem_ball_zero_iff]
        exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp hw) hρ_lt
      have hmem_mul : ∀ x ∈ closedBall z₀ r, ∀ t ∈ Icc (0 : ℝ) 1,
          (t : ℂ) * x ∈ closedBall (0 : ℂ) ρ := by
        intro x hx t ht
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ht.1]
        have hx_le : ‖x‖ ≤ ρ := by
          have := mem_closedBall_iff_norm.mp hx
          have htri := norm_sub_norm_le x z₀
          linarith
        calc t * ‖x‖ ≤ 1 * ρ := mul_le_mul ht.2 hx_le (norm_nonneg _) zero_le_one
          _ = ρ := one_mul ρ
      have hdg_cont : ContinuousOn (deriv g) (ball 0 δ) :=
        (hg_diff.deriv isOpen_ball).continuousOn
      have hfdV_cont : Continuous (fderiv ℂ V) := hV_cd.continuous_fderiv (by simp)
      have hW_cont : ContinuousOn (fun w => fderiv ℂ V (g w) (deriv g w)) (ball 0 δ) :=
        (hfdV_cont.comp_continuousOn hg_diff.continuousOn).clm_apply hdg_cont
      obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn (hW_cont.mono hcb_sub)
      let B' : ℝ := max B 0
      let F : ℂ → ℝ → Fin (n - 1) → ℂ := fun x t => V (g ((t : ℂ) * x))
      let F' : ℂ → ℝ → Fin (n - 1) → ℂ :=
        fun x t => (t : ℂ) • fderiv ℂ V (g ((t : ℂ) * x)) (deriv g ((t : ℂ) * x))
      have hF_cont : ∀ x ∈ closedBall z₀ r, ContinuousOn (F x) (Icc 0 1) := by
        intro x hx
        refine hV_cont.comp_continuousOn (hg_diff.continuousOn.comp ?_ (fun t ht => hcb_sub (hmem_mul x hx t ht)))
        exact (Complex.continuous_ofReal.mul continuous_const).continuousOn
      have hF'_cont : ContinuousOn (F' z₀) (Icc 0 1) := by
        have hmul_cont : ContinuousOn (fun t : ℝ => (t : ℂ) * z₀) (Icc 0 1) :=
          (Complex.continuous_ofReal.mul continuous_const).continuousOn
        have hcomp_cont : ContinuousOn (fun t : ℝ => fderiv ℂ V (g ((t : ℂ) * z₀)) (deriv g ((t : ℂ) * z₀))) (Icc 0 1) :=
          hW_cont.comp hmul_cont (fun t ht => hcb_sub (hmem_mul z₀ (mem_closedBall_self (le_of_lt hr_pos)) t ht))
        exact Complex.continuous_ofReal.continuousOn.smul hcomp_cont
      have hhasDeriv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (a := (0 : ℝ)) (b := 1) (μ := MeasureTheory.volume)
        (F := F) (F' := F') (bound := fun _ => B') (x₀ := z₀) (s := closedBall z₀ r)
        (closedBall_mem_nhds z₀ hr_pos)
        (Filter.eventually_of_mem (closedBall_mem_nhds z₀ hr_pos) fun x hx => by
          rw [uIoc_of_le zero_le_one]
          exact ((hF_cont x hx).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
        ((hF_cont z₀ (mem_closedBall_self (le_of_lt hr_pos))).intervalIntegrable_of_Icc zero_le_one)
        (by
          rw [uIoc_of_le zero_le_one]
          exact (hF'_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
        (Filter.Eventually.of_forall fun t ht x hx => by
          rw [uIoc_of_le zero_le_one] at ht
          have ht01 : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
          dsimp only [F']
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht01.1]
          have h1 := hB ((t : ℂ) * x) (hmem_mul x hx t ht01)
          calc t * ‖fderiv ℂ V (g ((t : ℂ) * x)) (deriv g ((t : ℂ) * x))‖
              ≤ 1 * B' := mul_le_mul ht01.2 (le_trans h1 (le_max_left _ _)) (norm_nonneg _) zero_le_one
            _ = B' := one_mul B')
        intervalIntegrable_const
        (Filter.Eventually.of_forall fun t ht x hx => by
          rw [uIoc_of_le zero_le_one] at ht
          have ht01 : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
          have htx : (t : ℂ) * x ∈ ball 0 δ := hcb_sub (hmem_mul x hx t ht01)
          have h1 : HasDerivAt (fun w : ℂ => (t : ℂ) * w) (t : ℂ) x := by
            simpa [mul_one] using (hasDerivAt_id x).const_mul (t : ℂ)
          have h2 : HasDerivAt g (deriv g ((t : ℂ) * x)) ((t : ℂ) * x) :=
            (hg_diff.differentiableAt (isOpen_ball.mem_nhds htx)).hasDerivAt
          have h3 : HasDerivAt (fun w : ℂ => g ((t : ℂ) * w)) ((t : ℂ) • deriv g ((t : ℂ) * x)) x :=
            h2.scomp x h1
          have h4 := (hV_diff (g ((t : ℂ) * x))).hasFDerivAt.comp_hasDerivAt x h3
          simpa only [F, F', Function.comp_def, map_smul] using h4)
      exact hhasDeriv.2.differentiableAt.differentiableWithinAt
    exact (differentiableOn_const y₀).add (differentiableOn_id.smul hH_diff)
  have hψ_prop : ∀ m : ℕ,
      DifferentiableOn ℂ (ψ m) (ball 0 δ) ∧
      ∀ z ∈ ball (0 : ℂ) δ, ‖ψ m z - y₀‖ ≤ 1 := by
    intro m
    induction m with
    | zero =>
      refine ⟨differentiableOn_const y₀, fun z _ => ?_⟩
      simp [hψ_zero]
    | succ m ih =>
      refine ⟨hstep_diff (ψ m) ih.1, fun z hz => ?_⟩
      rw [hψ_succ, add_sub_cancel_left, norm_smul]
      have hz_lt : ‖z‖ < δ := mem_ball_zero_iff.mp hz
      have hint_norm : ‖∫ t in (0 : ℝ)..1, V (ψ m ((t : ℂ) * z))‖ ≤ M_V := by
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
          (C := M_V) (f := fun t : ℝ => V (ψ m ((t : ℂ) * z))) (fun t ht => by
            rw [uIoc_of_le zero_le_one] at ht
            have htz : (t : ℂ) * z ∈ ball 0 δ := by
              rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (le_of_lt ht.1)]
              calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
                _ = ‖z‖ := one_mul _
                _ < δ := hz_lt
            have hmemR1 : ψ m ((t : ℂ) * z) ∈ closedBall (0 : Fin (n - 1) → ℂ) (R + 1) := by
              rw [mem_closedBall_zero_iff]
              have h1 := ih.2 _ htz
              have htri := norm_sub_norm_le (ψ m ((t : ℂ) * z)) y₀
              linarith
            exact hV_bound _ hmemR1)
        simpa [sub_zero, abs_one, mul_one] using hle
      calc ‖z‖ * ‖∫ t in (0 : ℝ)..1, V (ψ m ((t : ℂ) * z))‖
          ≤ δ * M_V := mul_le_mul (le_of_lt hz_lt) hint_norm (norm_nonneg _) (le_of_lt hδ_pos)
        _ ≤ 1 := hδ_M
  have hψ_mem : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) δ, ψ m z ∈ closedBall (0 : Fin (n - 1) → ℂ) (R + 1) := by
    intro m z hz
    rw [mem_closedBall_zero_iff]
    have h1 := (hψ_prop m).2 z hz
    have htri := norm_sub_norm_le (ψ m z) y₀
    linarith
  have hψ_cauchy : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) δ, ‖ψ (m + 1) z - ψ m z‖ ≤ (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero =>
      intro z hz
      simpa [hψ_zero] using (hψ_prop 1).2 z hz
    | succ m ih =>
      intro z hz
      have hz_lt : ‖z‖ < δ := mem_ball_zero_iff.mp hz
      have hdiff_eq : ψ (m + 2) z - ψ (m + 1) z =
          z • ∫ t in (0 : ℝ)..1, (V (ψ (m + 1) ((t : ℂ) * z)) - V (ψ m ((t : ℂ) * z))) := by
        rw [hψ_succ (m + 1), hψ_succ m, add_sub_add_left_eq_sub, ← smul_sub]
        congr 1
        have hcont1 : ContinuousOn (fun t : ℝ => V (ψ (m + 1) ((t : ℂ) * z))) (Icc 0 1) :=
          hV_cont.comp_continuousOn ((hψ_prop (m + 1)).1.continuousOn.comp
            (Complex.continuous_ofReal.mul continuous_const).continuousOn
            (fun t ht => by
              rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
              calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
                _ = ‖z‖ := one_mul _
                _ < δ := hz_lt))
        have hcont2 : ContinuousOn (fun t : ℝ => V (ψ m ((t : ℂ) * z))) (Icc 0 1) :=
          hV_cont.comp_continuousOn ((hψ_prop m).1.continuousOn.comp
            (Complex.continuous_ofReal.mul continuous_const).continuousOn
            (fun t ht => by
              rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
              calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
                _ = ‖z‖ := one_mul _
                _ < δ := hz_lt))
        exact (intervalIntegral.integral_sub
          (hcont1.intervalIntegrable_of_Icc zero_le_one)
          (hcont2.intervalIntegrable_of_Icc zero_le_one)).symm
      rw [hdiff_eq, norm_smul]
      have hint_le : ‖∫ t in (0 : ℝ)..1, (V (ψ (m + 1) ((t : ℂ) * z)) - V (ψ m ((t : ℂ) * z)))‖ ≤
          (K_V : ℝ) * (1 / 2 : ℝ) ^ m := by
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
          (C := (K_V : ℝ) * (1 / 2 : ℝ) ^ m)
          (f := fun t : ℝ => V (ψ (m + 1) ((t : ℂ) * z)) - V (ψ m ((t : ℂ) * z))) (fun t ht => by
            rw [uIoc_of_le zero_le_one] at ht
            have htz : (t : ℂ) * z ∈ ball 0 δ := by
              rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (le_of_lt ht.1)]
              calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
                _ = ‖z‖ := one_mul _
                _ < δ := hz_lt
            have hlip := hV_lip.dist_le_mul _ (hψ_mem (m + 1) _ htz) _ (hψ_mem m _ htz)
            rw [dist_eq_norm, dist_eq_norm] at hlip
            exact le_trans hlip (mul_le_mul_of_nonneg_left (ih _ htz) K_V.coe_nonneg))
        simpa [sub_zero, abs_one, mul_one] using hle
      calc ‖z‖ * ‖∫ t in (0 : ℝ)..1, (V (ψ (m + 1) ((t : ℂ) * z)) - V (ψ m ((t : ℂ) * z)))‖
          ≤ δ * ((K_V : ℝ) * (1 / 2 : ℝ) ^ m) :=
            mul_le_mul (le_of_lt hz_lt) hint_le (norm_nonneg _) (le_of_lt hδ_pos)
        _ = (δ * (K_V : ℝ)) * (1 / 2 : ℝ) ^ m := by ring
        _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_right hδ_K (by positivity)
        _ = (1 / 2 : ℝ) ^ (m + 1) := by ring
  have hconv : ∀ z ∈ ball (0 : ℂ) δ, ∃ y : Fin (n - 1) → ℂ,
      Filter.Tendsto (fun m => ψ m z) Filter.atTop (nhds y) := by
    intro z hz
    have hc : CauchySeq (fun m => ψ m z) :=
      cauchySeq_of_le_geometric_two (C := 2) (fun m => by
        rw [dist_eq_norm, norm_sub_rev]
        have h := hψ_cauchy m z hz
        calc ‖ψ (m + 1) z - ψ m z‖ ≤ (1 / 2 : ℝ) ^ m := h
          _ = 2 / 2 / 2 ^ m := by rw [one_div, inv_pow, div_self (by norm_num : (2 : ℝ) ≠ 0), one_div])
    exact cauchySeq_tendsto_of_complete hc
  classical
  let ψ_lim : ℂ → Fin (n - 1) → ℂ :=
    fun z => if hz : z ∈ ball (0 : ℂ) δ then Classical.choose (hconv z hz) else y₀
  have hψ_tendsto : ∀ z ∈ ball (0 : ℂ) δ,
      Filter.Tendsto (fun m => ψ m z) Filter.atTop (nhds (ψ_lim z)) := by
    intro z hz
    simp only [ψ_lim, dif_pos hz]
    exact Classical.choose_spec (hconv z hz)
  have hdist_tail : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) δ,
      dist (ψ m z) (ψ_lim z) ≤ 2 * (1 / 2 : ℝ) ^ m := by
    intro m z hz
    have hle : ∀ k : ℕ, dist (ψ m z) (ψ (m + k) z) ≤ 2 * (1 / 2 : ℝ) ^ m := by
      intro k
      have h1 := dist_le_range_sum_dist (fun j => ψ (m + j) z) k
      have h2 : ∑ j ∈ Finset.range k, dist (ψ (m + j) z) (ψ (m + (j + 1)) z) ≤
          ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ (m + j) := by
        apply Finset.sum_le_sum
        intro j _
        rw [dist_eq_norm, norm_sub_rev]
        exact hψ_cauchy (m + j) z hz
      have h3 : ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ (m + j) =
          (1 / 2 : ℝ) ^ m * ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _; rw [pow_add]
      have h4 : ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hnn : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
        have heq : ((1 / 2 : ℝ) ^ k - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ k := by ring
        linarith
      calc dist (ψ m z) (ψ (m + k) z)
          ≤ ∑ j ∈ Finset.range k, dist (ψ (m + j) z) (ψ (m + (j + 1)) z) := by
            simpa [add_zero] using h1
        _ ≤ ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ (m + j) := h2
        _ = (1 / 2 : ℝ) ^ m * ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j := h3
        _ ≤ (1 / 2 : ℝ) ^ m * 2 := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = 2 * (1 / 2 : ℝ) ^ m := by ring
    have htend : Filter.Tendsto (fun k => dist (ψ m z) (ψ (m + k) z))
        Filter.atTop (nhds (dist (ψ m z) (ψ_lim z))) := by
      have hshift : Filter.Tendsto (fun k => ψ (m + k) z) Filter.atTop (nhds (ψ_lim z)) := by
        simpa only [Function.comp_def, add_comm] using (hψ_tendsto z hz).comp (Filter.tendsto_add_atTop_nat m)
      exact (continuous_const.dist continuous_id).continuousAt.tendsto.comp hshift
    exact le_of_tendsto htend (Filter.Eventually.of_forall hle)
  have hunif : TendstoUniformlyOn ψ ψ_lim Filter.atTop (ball 0 δ) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro e he
    have ht0 : Filter.Tendsto (fun m : ℕ => 2 * (1 / 2 : ℝ) ^ m) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht0) e he
    refine Filter.eventually_atTop.mpr ⟨N, fun m hm z hz => ?_⟩
    rw [dist_comm]
    have h1 := hdist_tail m z hz
    have h2 := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
    exact lt_of_le_of_lt h1 h2
  have hψ_lim_diff : DifferentiableOn ℂ ψ_lim (ball 0 δ) :=
    hunif.tendstoLocallyUniformlyOn.differentiableOn
      (Filter.Eventually.of_forall fun m => (hψ_prop m).1) isOpen_ball
  have hψ_lim_mem : ∀ z ∈ ball (0 : ℂ) δ, ‖ψ_lim z‖ ≤ R + 1 := by
    intro z hz
    exact le_of_tendsto (hψ_tendsto z hz).norm
      (Filter.Eventually.of_forall fun m => mem_closedBall_zero_iff.mp (hψ_mem m z hz))
  have hψ_lim_zero : ψ_lim 0 = y₀ := by
    have h0 : (0 : ℂ) ∈ ball 0 δ := mem_ball_self hδ_pos
    have hconst : ∀ m, ψ m 0 = y₀ := by
      intro m
      cases m with
      | zero => rfl
      | succ m => simp [hψ_succ]
    have h1 : Filter.Tendsto (fun m => ψ m 0) Filter.atTop (nhds y₀) := by
      simp_rw [hconst]; exact tendsto_const_nhds
    exact tendsto_nhds_unique (hψ_tendsto 0 h0) h1
  have hψ_lim_int : ∀ z ∈ ball (0 : ℂ) δ,
      ψ_lim z = y₀ + z • ∫ t in (0 : ℝ)..1, V (ψ_lim ((t : ℂ) * z)) := by
    intro z hz
    have hz_lt : ‖z‖ < δ := mem_ball_zero_iff.mp hz
    have hmul_cont : ContinuousOn (fun t : ℝ => (t : ℂ) * z) (Icc 0 1) :=
      (Complex.continuous_ofReal.mul continuous_const).continuousOn
    have hmul_maps : MapsTo (fun t : ℝ => (t : ℂ) * z) (Icc 0 1) (ball 0 δ) := by
      intro t ht
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        _ = ‖z‖ := one_mul _
        _ < δ := hz_lt
    have hcont_lim : ContinuousOn (fun t : ℝ => V (ψ_lim ((t : ℂ) * z))) (Icc 0 1) :=
      hV_cont.comp_continuousOn (hψ_lim_diff.continuousOn.comp hmul_cont hmul_maps)
    have hint_tend : Filter.Tendsto
        (fun m => ∫ t in (0 : ℝ)..1, V (ψ m ((t : ℂ) * z)))
        Filter.atTop (nhds (∫ t in (0 : ℝ)..1, V (ψ_lim ((t : ℂ) * z)))) := by
      rw [Metric.tendsto_atTop]
      intro e he
      have ht0 : Filter.Tendsto (fun m : ℕ => (K_V : ℝ) * (2 * (1 / 2 : ℝ) ^ m)) Filter.atTop (nhds 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2).const_mul (K_V : ℝ)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht0) e he
      refine ⟨N, fun m hm => ?_⟩
      have hcont_m : ContinuousOn (fun t : ℝ => V (ψ m ((t : ℂ) * z))) (Icc 0 1) :=
        hV_cont.comp_continuousOn ((hψ_prop m).1.continuousOn.comp hmul_cont hmul_maps)
      rw [dist_eq_norm, ← intervalIntegral.integral_sub
        (hcont_m.intervalIntegrable_of_Icc zero_le_one)
        (hcont_lim.intervalIntegrable_of_Icc zero_le_one)]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := (K_V : ℝ) * (2 * (1 / 2 : ℝ) ^ m))
        (f := fun t : ℝ => V (ψ m ((t : ℂ) * z)) - V (ψ_lim ((t : ℂ) * z))) (fun t ht => by
          rw [uIoc_of_le zero_le_one] at ht
          have htz : (t : ℂ) * z ∈ ball 0 δ := by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (le_of_lt ht.1)]
            calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
              _ = ‖z‖ := one_mul _
              _ < δ := hz_lt
          have hlip := hV_lip.dist_le_mul _ (hψ_mem m _ htz) _
            (mem_closedBall_zero_iff.mpr (hψ_lim_mem _ htz))
          rw [dist_eq_norm] at hlip
          exact le_trans hlip (mul_le_mul_of_nonneg_left (hdist_tail m _ htz) K_V.coe_nonneg))
      have h2 := hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
      have hle' : ‖∫ t in (0 : ℝ)..1, (V (ψ m ((t : ℂ) * z)) - V (ψ_lim ((t : ℂ) * z)))‖ ≤
          (K_V : ℝ) * (2 * (1 / 2 : ℝ) ^ m) := by
        simpa [sub_zero, abs_one, mul_one] using hle
      exact lt_of_le_of_lt hle' h2
    have hRHS_tend : Filter.Tendsto (fun m => ψ (m + 1) z) Filter.atTop
        (nhds (y₀ + z • ∫ t in (0 : ℝ)..1, V (ψ_lim ((t : ℂ) * z)))) := by
      simp_rw [hψ_succ]
      exact tendsto_const_nhds.add (hint_tend.const_smul z)
    have hLHS_tend : Filter.Tendsto (fun m => ψ (m + 1) z) Filter.atTop (nhds (ψ_lim z)) :=
      (hψ_tendsto z hz).comp (Filter.tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique hLHS_tend hRHS_tend
  have hderiv_ne : ∀ z ∈ ball (0 : ℂ) δ, z ≠ 0 → deriv ψ_lim z = V (ψ_lim z) := by
    intro z hz hzne
    have hz_lt : ‖z‖ < δ := mem_ball_zero_iff.mp hz
    let η : ℝ := min (1 / 2) ((δ - ‖z‖) / (2 * (‖z‖ + 1)))
    have hη_pos : 0 < η := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have hray_in : ∀ s ∈ Icc (0 : ℝ) (1 + η), (s : ℂ) * z ∈ ball (0 : ℂ) δ := by
      intro s hs
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
      have hη_le : η ≤ (δ - ‖z‖) / (2 * (‖z‖ + 1)) := min_le_right _ _
      have h1 : η * ‖z‖ ≤ (δ - ‖z‖) / 2 := by
        have hle1 : ‖z‖ / (‖z‖ + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        calc η * ‖z‖ ≤ ((δ - ‖z‖) / (2 * (‖z‖ + 1))) * ‖z‖ :=
              mul_le_mul_of_nonneg_right hη_le (norm_nonneg _)
          _ = ((δ - ‖z‖) / 2) * (‖z‖ / (‖z‖ + 1)) := by field_simp
          _ ≤ ((δ - ‖z‖) / 2) * 1 := mul_le_mul_of_nonneg_left hle1 (by linarith)
          _ = (δ - ‖z‖) / 2 := mul_one _
      calc s * ‖z‖ ≤ (1 + η) * ‖z‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
        _ = ‖z‖ + η * ‖z‖ := by ring
        _ ≤ ‖z‖ + (δ - ‖z‖) / 2 := by linarith
        _ < δ := by linarith
    have hev_eq : (fun s : ℝ => ψ_lim ((s : ℂ) * z)) =ᶠ[nhds (1 : ℝ)]
        (fun s : ℝ => y₀ + z • ∫ u in (0 : ℝ)..s, V (ψ_lim ((u : ℂ) * z))) := by
      filter_upwards [Ioo_mem_nhds (by linarith : 1 - η < 1) (by linarith : 1 < 1 + η)] with s hs
      have hs_pos : 0 < s := by
        have : η ≤ 1 / 2 := min_le_left _ _
        linarith [hs.1]
      have hsz : (s : ℂ) * z ∈ ball 0 δ := hray_in s ⟨le_of_lt hs_pos, le_of_lt hs.2⟩
      rw [hψ_lim_int ((s : ℂ) * z) hsz]
      congr 1
      have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1) (c := s)
        (fun u : ℝ => V (ψ_lim ((u : ℂ) * z))) (ne_of_gt hs_pos)
      have harg : (fun t : ℝ => V (ψ_lim ((t : ℂ) * ((s : ℂ) * z)))) =
          (fun t : ℝ => V (ψ_lim (((s * t : ℝ) : ℂ) * z))) := by
        ext t; congr 2; push_cast; ring
      rw [harg, hcomp, mul_zero, mul_one]
      rw [← Complex.coe_smul (s⁻¹ : ℝ), smul_smul]
      congr 1
      calc ((s : ℂ) * z) * ((s⁻¹ : ℝ) : ℂ)
          = (((s * s⁻¹ : ℝ) : ℂ)) * z := by push_cast; ring
        _ = z := by rw [mul_inv_cancel₀ (ne_of_gt hs_pos), Complex.ofReal_one, one_mul]
    have hcont_ray : ContinuousOn (fun u : ℝ => V (ψ_lim ((u : ℂ) * z))) (Icc 0 (1 + η)) :=
      hV_cont.comp_continuousOn (hψ_lim_diff.continuousOn.comp
        ((Complex.continuous_ofReal.mul continuous_const).continuousOn : ContinuousOn (fun u : ℝ => (u : ℂ) * z) (Icc 0 (1 + η)))
        hray_in)
    have hderiv_int : HasDerivAt (fun s : ℝ => y₀ + z • ∫ u in (0 : ℝ)..s, V (ψ_lim ((u : ℂ) * z)))
        (z • V (ψ_lim z)) 1 := by
      have hcont_at : ContinuousAt (fun u : ℝ => V (ψ_lim ((u : ℂ) * z))) 1 :=
        hcont_ray.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
      have hsm := ContinuousOn.stronglyMeasurableAtFilter (μ := MeasureTheory.volume)
        isOpen_Ioo (hcont_ray.mono Ioo_subset_Icc_self) 1 ⟨zero_lt_one, by linarith⟩
      have hint1 := intervalIntegral.integral_hasDerivAt_right
        (f := fun u : ℝ => V (ψ_lim ((u : ℂ) * z))) (a := 0) (b := 1)
        ((hcont_ray.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc zero_le_one)
        hsm
        hcont_at
      simpa using (hint1.const_smul z).const_add y₀
    have hderiv_ray1 : HasDerivAt (fun s : ℝ => ψ_lim ((s : ℂ) * z)) (z • V (ψ_lim z)) 1 :=
      hderiv_int.congr_of_eventuallyEq hev_eq
    have hψ_at : HasDerivAt ψ_lim (deriv ψ_lim z) z :=
      (hψ_lim_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hsmul_eq : z • deriv ψ_lim z = z • V (ψ_lim z) := by
      ext k
      have h1 : HasDerivAt (fun s : ℝ => ψ_lim ((s : ℂ) * z) k) (z * V (ψ_lim z) k) 1 :=
        (hasDerivAt_pi.mp hderiv_ray1) k
      have hψ_k : HasDerivAt (fun w : ℂ => ψ_lim w k) (deriv ψ_lim z k) z :=
        (hasDerivAt_pi.mp hψ_at) k
      have hfd_k : HasFDerivAt (fun w : ℂ => ψ_lim w k)
          ((ContinuousLinearMap.toSpanSingleton ℂ (deriv ψ_lim z k)).restrictScalars ℝ)
          (((1 : ℝ) : ℂ) * z) := by
        simpa [one_mul] using hψ_k.hasFDerivAt.restrictScalars ℝ
      have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z 1 := by
        simpa [one_mul] using (Complex.ofRealCLM.hasDerivAt (x := (1 : ℝ))).mul_const z
      have h2 : HasDerivAt (fun s : ℝ => ψ_lim ((s : ℂ) * z) k) (z * deriv ψ_lim z k) 1 := by
        have hcomp := hfd_k.comp_hasDerivAt (1 : ℝ) hlin
        refine hcomp.congr_deriv ?_
        change z • deriv ψ_lim z k = z * deriv ψ_lim z k
        exact smul_eq_mul _ _
      exact h2.unique h1
    have hinv := congr_arg (fun v => z⁻¹ • v) hsmul_eq
    simpa [inv_smul_smul₀ hzne] using hinv
  have hderiv_all : ∀ z ∈ ball (0 : ℂ) δ, HasDerivAt ψ_lim (V (ψ_lim z)) z := by
    intro z hz
    have hψ_at : HasDerivAt ψ_lim (deriv ψ_lim z) z :=
      (hψ_lim_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    by_cases hzne : z = 0
    · subst hzne
      have hdg_cont : ContinuousAt (deriv ψ_lim) 0 :=
        ((hψ_lim_diff.deriv isOpen_ball).continuousOn).continuousAt (isOpen_ball.mem_nhds hz)
      have hVψ_cont : ContinuousAt (fun w => V (ψ_lim w)) 0 :=
        (hV_cont.comp_continuousOn hψ_lim_diff.continuousOn).continuousAt (isOpen_ball.mem_nhds hz)
      let seq : ℕ → ℂ := fun k => Complex.ofReal (δ / (2 * ((k : ℝ) + 1)))
      have hseq_tend : Filter.Tendsto seq Filter.atTop (nhds (0 : ℂ)) := by
        have hr : Filter.Tendsto (fun k : ℕ => δ / (2 * ((k : ℝ) + 1))) Filter.atTop (nhds 0) := by
          have h1 : Filter.Tendsto (fun k : ℕ => (k : ℝ) + 1) Filter.atTop Filter.atTop :=
            Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
          have h2 : Filter.Tendsto (fun k : ℕ => 2 * ((k : ℝ) + 1)) Filter.atTop Filter.atTop :=
            Filter.Tendsto.const_mul_atTop (by norm_num) h1
          exact tendsto_const_nhds.div_atTop h2
        have hcomp := (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp hr
        simpa only [Function.comp_def, Complex.ofReal_zero] using hcomp
      have hseq_eq : ∀ k : ℕ, deriv ψ_lim (seq k) = V (ψ_lim (seq k)) := by
        intro k
        have hpos : 0 < δ / (2 * ((k : ℝ) + 1)) := div_pos hδ_pos (by positivity)
        have hlt : δ / (2 * ((k : ℝ) + 1)) < δ := by
          rw [div_lt_iff₀ (by positivity)]
          nlinarith
        have hmem : seq k ∈ ball (0 : ℂ) δ := by
          rw [mem_ball_zero_iff]
          dsimp only [seq]
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
          exact hlt
        have hne : seq k ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
        exact hderiv_ne (seq k) hmem hne
      have h0_eq : deriv ψ_lim 0 = V (ψ_lim 0) := by
        have h1 := hdg_cont.tendsto.comp hseq_tend
        have h2 := hVψ_cont.tendsto.comp hseq_tend
        have h1' : Filter.Tendsto (fun k => V (ψ_lim (seq k))) Filter.atTop (nhds (deriv ψ_lim 0)) := by
          simpa [Function.comp_def, hseq_eq] using h1
        exact tendsto_nhds_unique h1' h2
      rwa [h0_eq] at hψ_at
    · rw [hderiv_ne z hz hzne] at hψ_at
      exact hψ_at
  exact ⟨ψ_lim, hψ_lim_zero, hψ_lim_mem, hderiv_all⟩

/-- Global ray continuation of the Möbius ODE along [0, 1] for any β ∈ ball 0 (2/5). -/
lemma exists_global_ray_mobius {n : ℕ} (hn2 : 2 ≤ n)
    {R M_V : ℝ} {K_V : NNReal} (hR_pos : 0 < R) (hM_V_pos : 0 < M_V)
    (hR_bound : ∀ a : Fin (n - 1) → ℂ,
      (∀ c : ℂ, (polyOf a).derivative.IsRoot c → ‖(polyOf a).eval c‖ ≤ 5 / 3) → ‖a‖ ≤ R)
    (hV_bound : ∀ y ∈ closedBall (0 : Fin (n - 1) → ℂ) (R + 1), ‖remCoeffs y‖ ≤ M_V)
    (hK_V : LipschitzOnWith K_V (remCoeffs (n := n)) (closedBall 0 (R + 1)))
    {aF : Fin (n - 1) → ℂ} (haF_norm : ‖aF‖ ≤ R)
    {r : Fin (n - 1) → ℝ} (hr_abs : ∀ j, |r j| ≤ 1)
    (hcritF : critPoly aF = ∏ j : Fin (n - 1), (X - C (r j : ℂ)))
    {β : ℂ} (hβ : β ∈ ball (0 : ℂ) (2 / 5)) :
    ∃ α : ℝ → Fin (n - 1) → ℂ,
      α 0 = aF ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ‖α t‖ ≤ R) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt α (β • remCoeffs (α t)) (Icc 0 1) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, critPoly (α t) = ∏ j : Fin (n - 1), (X - C (mobiusValC β (r j) t))) := by
  have hR1_pos : 0 ≤ R + 1 := by linarith
  have hβ_lt : ‖β‖ < 2 / 5 := mem_ball_zero_iff.mp hβ
  have hβ_lt1 : ‖β‖ < 1 := by linarith
  let V_cut : (Fin (n - 1) → ℂ) → (Fin (n - 1) → ℂ) :=
    fun a => β • remCoeffs (clampVec (R + 1) a)
  let L : NNReal := ⟨M_V, le_of_lt hM_V_pos⟩
  have hV_cut_bound : ∀ a : Fin (n - 1) → ℂ, ‖V_cut a‖ ≤ L := by
    intro a
    dsimp only [V_cut, L]
    rw [norm_smul]
    have h1 := hV_bound _ (clampVec_mem_closedBall hR1_pos a)
    calc ‖β‖ * ‖remCoeffs (clampVec (R + 1) a)‖
        ≤ 1 * M_V := mul_le_mul (le_of_lt hβ_lt1) h1 (norm_nonneg _) zero_le_one
      _ = M_V := one_mul M_V
  have hV_cut_lip : LipschitzWith (K_V * 2) V_cut := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro a b
    dsimp only [V_cut]
    rw [dist_eq_norm, ← smul_sub, norm_smul]
    have h1 := hK_V.dist_le_mul _ (clampVec_mem_closedBall hR1_pos a) _ (clampVec_mem_closedBall hR1_pos b)
    rw [dist_eq_norm] at h1
    have h2 := (lipschitzWith_clampVec (m := n - 1) hR1_pos).dist_le_mul a b
    calc ‖β‖ * ‖remCoeffs (clampVec (R + 1) a) - remCoeffs (clampVec (R + 1) b)‖
        ≤ 1 * ((K_V : ℝ) * dist (clampVec (R + 1) a) (clampVec (R + 1) b)) :=
          mul_le_mul (le_of_lt hβ_lt1) h1 (norm_nonneg _) zero_le_one
      _ ≤ (K_V : ℝ) * (2 * dist a b) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left h2 K_V.coe_nonneg
      _ = ((K_V * 2 : NNReal) : ℝ) * dist a b := by push_cast; ring
  have hPL : IsPicardLindelof (fun _ => V_cut) (tmin := (0 : ℝ)) (tmax := 1)
      ⟨0, left_mem_Icc.mpr zero_le_one⟩ aF L 0 L (K_V * 2) := by
    refine IsPicardLindelof.of_time_independent (fun x _ => hV_cut_bound x) hV_cut_lip.lipschitzOnWith ?_
    simp
  obtain ⟨α_fs, hα_fix⟩ := ODE.FunSpace.exists_isFixedPt_next hPL (mem_closedBall_self le_rfl)
  let α : ℝ → Fin (n - 1) → ℂ := α_fs.compProj
  have hα_cont : Continuous α := ODE.FunSpace.continuous_compProj α_fs
  have hα_picard : ∀ t ∈ Icc (0 : ℝ) 1, α t = ODE.picard (fun _ => V_cut) 0 aF α t := by
    intro t ht
    have h1 := congr_arg (fun f : ODE.FunSpace _ _ _ _ => f.compProj t) hα_fix
    dsimp only [α]
    rw [← h1, ODE.FunSpace.compProj_apply, ODE.FunSpace.next_apply, projIcc_of_mem _ ht]
  have hα_zero : α 0 = aF := by
    rw [hα_picard 0 (left_mem_Icc.mpr zero_le_one), ODE.picard_apply₀]
  have hα_deriv_cut : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt α (V_cut (α s)) (Icc 0 1) s := by
    intro s hs
    have hpic := ODE.hasDerivWithinAt_picard_Icc (E := Fin (n - 1) → ℂ)
      (f := fun _ => V_cut) (tmin := 0) (tmax := 1) (t₀ := 0) (u := univ)
      (left_mem_Icc.mpr zero_le_one)
      (hV_cut_lip.continuous.comp _root_.continuous_snd).continuousOn
      hα_cont.continuousOn (fun _ _ => mem_univ _) aF hs
    exact hpic.congr (fun t ht => hα_picard t ht) (hα_picard s hs)
  let S_good : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | ∀ t ∈ Icc 0 s, ‖α t‖ ≤ R + 1}
  have h0_mem : (0 : ℝ) ∈ S_good := by
    refine ⟨left_mem_Icc.mpr zero_le_one, fun t ht => ?_⟩
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    rw [ht0, hα_zero]; linarith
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
      have hcont_at : ContinuousAt (fun u => ‖α u‖) s₁ := hα_cont.norm.continuousAt
      have hev : ∀ᶠ u in nhds s₁, R + 1 < ‖α u‖ := hcont_at.eventually (Ioi_mem_nhds hgt)
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨rad, hrad_pos, hrad⟩ := hev
      by_cases hs₁0 : s₁ = 0
      · rw [hs₁0, hα_zero] at hgt; linarith
      · obtain ⟨s, hs_mem, hs_gt⟩ := exists_lt_of_lt_csSup ⟨0, h0_mem⟩ (by linarith : s₁ - rad < s₁)
        have hs_dist : dist s s₁ < rad := by
          rw [Real.dist_eq, abs_of_nonpos (by linarith [le_csSup hS_bdd hs_mem])]; linarith
        have h1 := hrad hs_dist
        have h2 := hs_mem.2 s ⟨hs_mem.1.1, le_rfl⟩
        linarith
  have hα_ode_s₁ : ∀ s ∈ Icc 0 s₁,
      HasDerivWithinAt α (β • remCoeffs (α s)) (Icc 0 s₁) s := by
    intro s hs
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, le_trans hs.2 hs₁_mem_Icc.2⟩
    have h1 := (hα_deriv_cut s hs01).mono (Icc_subset_Icc_right hs₁_mem_Icc.2)
    have hclamp : V_cut (α s) = β • remCoeffs (α s) := by
      dsimp only [V_cut]
      rw [clampVec_of_norm_le (hs₁_mem_S.2 s hs)]
    rwa [hclamp] at h1
  have hcrit_s₁ := critPoly_eq_mobiusC_of_ode hn2 hβ_lt1 hs₁_mem_Icc hα_ode_s₁ hr_abs
    (by rw [hα_zero]; exact hcritF)
  have hnorm_of_crit : ∀ t ∈ Icc (0 : ℝ) s₁, ‖α t‖ ≤ R := by
    intro t ht
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, le_trans ht.2 hs₁_mem_Icc.2⟩
    apply hR_bound (α t)
    intro c hc
    have hmon := monic_polyOf hn2 (α t)
    have hdeg := natDegree_polyOf hn2 (α t)
    obtain ⟨cs, hcs⟩ := exists_roots_prod_of_monic
      (monic_monicDeriv hn2 hmon hdeg) (natDegree_monicDeriv hn2 hmon hdeg)
    have hc_mem : ∃ i : Fin (n - 1), c = cs i := by
      have h1 : (monicDeriv n (polyOf (α t))).eval c = 0 := by
        rw [monicDeriv, eval_mul, eval_C, hc, mul_zero]
      rw [hcs, eval_prod, Finset.prod_eq_zero_iff] at h1
      obtain ⟨i, _, hi⟩ := h1
      exact ⟨i, sub_eq_zero.mp (by simpa using hi)⟩
    obtain ⟨i, rfl⟩ := hc_mem
    have hprod := critPolyOfPoly_eq_prod hn2 hmon hdeg hcs
    have hev : (critPoly (α t)).eval ((polyOf (α t)).eval (cs i)) = 0 := by
      change (critPolyOfPoly n (polyOf (α t))).eval _ = 0
      rw [hprod, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [hcrit_s₁ t ht, eval_prod, Finset.prod_eq_zero_iff] at hev
    obtain ⟨j, _, hj⟩ := hev
    have hval : (polyOf (α t)).eval (cs i) = mobiusValC β (r j) t :=
      sub_eq_zero.mp (by simpa using hj)
    rw [hval]
    have hle := norm_mobiusValC_le hβ_lt1 ht01 (hr_abs j)
    have h1 : 1 / (1 - ‖β‖) ≤ 5 / 3 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    exact le_trans hle h1
  have hnorm_s₁ : ‖α s₁‖ ≤ R := hnorm_of_crit s₁ ⟨hs₁_mem_Icc.1, le_rfl⟩
  have hs₁_eq_one : s₁ = 1 := by
    by_contra hne
    have hs₁_lt : s₁ < 1 := lt_of_le_of_ne hs₁_mem_Icc.2 hne
    have hcont_at : ContinuousAt (fun u => ‖α u‖) s₁ := hα_cont.norm.continuousAt
    have hev : ∀ᶠ u in nhds s₁, ‖α u‖ < R + 1 := hcont_at.eventually (Iio_mem_nhds (by linarith))
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨rad, hrad_pos, hrad⟩ := hev
    let s₂ : ℝ := min 1 (s₁ + rad / 2)
    have hs₂_gt : s₁ < s₂ := lt_min hs₁_lt (by linarith)
    have hs₂_mem : s₂ ∈ S_good := by
      refine ⟨⟨le_trans hs₁_mem_Icc.1 (le_of_lt hs₂_gt), min_le_left _ _⟩, fun t ht => ?_⟩
      by_cases hts : t ≤ s₁
      · exact hs₁_mem_S.2 t ⟨ht.1, hts⟩
      · push Not at hts
        have hdist : dist t s₁ < rad := by
          rw [Real.dist_eq, abs_of_pos (by linarith)]
          have : s₂ ≤ s₁ + rad / 2 := min_le_right _ _
          linarith [ht.2]
        exact le_of_lt (hrad hdist)
    exact not_lt.mpr (le_csSup hS_bdd hs₂_mem) hs₂_gt
  rw [hs₁_eq_one] at hnorm_of_crit hα_ode_s₁ hcrit_s₁
  exact ⟨α, hα_zero, hnorm_of_crit, hα_ode_s₁, hcrit_s₁⟩

/-- Main theorem proving H1 (holomorphic Moebius ODE continuation F_beta on ball 0 (2/5)). -/
theorem prove_H1 :
    ∀ n : ℕ, 28 ≤ n → ∀ (τ : ℝ) (F : ℂ[X]) (P : ℝ → ℂ[X]),
      0 < τ → τ ≤ 1 / (128 * (n : ℝ) ^ 2) →
      F.Monic → F.natDegree = n → F.coeff (n - 1) = 0 →
      (∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) →
      P 0 = F →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, (P s).Monic ∧ (P s).natDegree = n ∧
        ∀ k : ℕ, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
          (Complex.I * (τ : ℂ) * ((P s) ^ 2 % derivative (P s)).coeff k) (Set.Icc 0 1) s) →
      ∃ Fβ : ℂ → ℂ[X],
        Fβ 0 = F ∧
        Fβ (Complex.I * (τ : ℂ)) = P 1 ∧
        (∀ β ∈ Metric.ball (0 : ℂ) (2 / 5), (Fβ β).Monic ∧ (Fβ β).natDegree = n) ∧
        (∀ k : ℕ, DifferentiableOn ℂ (fun β => (Fβ β).coeff k) (Metric.ball (0 : ℂ) (2 / 5))) ∧
        (∀ β ∈ Metric.ball (0 : ℂ) (2 / 5), ∀ x : ℂ, (Fβ β).derivative.IsRoot x →
          ‖(Fβ β).eval x‖ ≤ 5 / 3) ∧
        (∀ β ∈ Metric.closedBall (0 : ℂ) (1 / 3), ∀ x : ℂ, (Fβ β).derivative.IsRoot x →
          ‖(Fβ β).eval x‖ ≤ 3 / 2) := by
  intro n hn τ F P hτ hτ_le hFm hFd hFc hFre hP0 hflow
  have hn2 : 2 ≤ n := by omega
  let aF : Fin (n - 1) → ℂ := coeffsOf n F
  have hpolyF : polyOf aF = F := polyOf_coeffsOf hn2 hFm hFd hFc
  obtain ⟨cF, hcF⟩ := exists_roots_prod_of_monic
    (monic_monicDeriv hn2 hFm hFd) (natDegree_monicDeriv hn2 hFm hFd)
  have hF_roots_r : ∀ j : Fin (n - 1), ∃ r : ℝ, |r| ≤ 1 ∧ F.eval (cF j) = (r : ℂ) := by
    intro j
    have hroot : F.derivative.IsRoot (cF j) := by
      have h1 : (monicDeriv n F).eval (cF j) = 0 := by
        rw [hcF, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
      rw [monicDeriv, eval_mul, eval_C] at h1
      exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
    obtain ⟨him, hre⟩ := hFre (cF j) hroot
    refine ⟨(F.eval (cF j)).re, hre, ?_⟩
    exact Complex.ext rfl (by simp [him])
  choose r hr_abs hr_eq using hF_roots_r
  have hcritF : critPoly aF = ∏ j : Fin (n - 1), (X - C (r j : ℂ)) := by
    change critPolyOfPoly n (polyOf aF) = _
    rw [hpolyF, critPolyOfPoly_eq_prod hn2 hFm hFd hcF]
    apply Finset.prod_congr rfl
    intro j _
    rw [hr_eq j]
  obtain ⟨R, hR_pos, hR_bound⟩ := exists_coeff_bound_of_critVal_bound (n := n) hn2 (M := 5 / 3) (by norm_num)
  have hR1_pos : 0 ≤ R + 1 := by linarith
  have haF_norm : ‖aF‖ ≤ R := by
    apply hR_bound aF
    intro c hc
    rw [hpolyF] at hc ⊢
    obtain ⟨him, hre⟩ := hFre c hc
    have hnorm : ‖F.eval c‖ = |(F.eval c).re| := by
      have heq : F.eval c = ((F.eval c).re : ℂ) := Complex.ext rfl (by simp [him])
      calc ‖F.eval c‖ = ‖((F.eval c).re : ℂ)‖ := congr_arg norm heq
        _ = |(F.eval c).re| := by rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    linarith
  have hV_cd : ContDiff ℂ 1 (remCoeffs (n := n)) := contDiff_remCoeffs hn2
  obtain ⟨K_V, hK_V⟩ := lipschitzOnWith_closedBall_of_contDiff hV_cd 0 (R + 1)
  obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall (0 : Fin (n - 1) → ℂ) (R + 1)).exists_bound_of_continuousOn
    hV_cd.continuous.continuousOn
  let M_V : ℝ := max L₀ 1
  have hM_V_ge : 1 ≤ M_V := le_max_right _ _
  have hM_V_pos : 0 < M_V := lt_of_lt_of_le zero_lt_one hM_V_ge
  have hV_bound : ∀ y ∈ closedBall (0 : Fin (n - 1) → ℂ) (R + 1), ‖remCoeffs y‖ ≤ M_V :=
    fun y hy => le_trans (hL₀ y hy) (le_max_left _ _)
  have hray_exists : ∀ β ∈ ball (0 : ℂ) (2 / 5),
      ∃ α : ℝ → Fin (n - 1) → ℂ,
        α 0 = aF ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ‖α t‖ ≤ R) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt α (β • remCoeffs (α t)) (Icc 0 1) t) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, critPoly (α t) = ∏ j : Fin (n - 1), (X - C (mobiusValC β (r j) t))) :=
    fun β hβ => exists_global_ray_mobius hn2 hR_pos hM_V_pos hR_bound hV_bound hK_V haF_norm hr_abs hcritF hβ
  classical
  let α_ray : ∀ β ∈ ball (0 : ℂ) (2 / 5), ℝ → Fin (n - 1) → ℂ :=
    fun β hβ => Classical.choose (hray_exists β hβ)
  have hα_spec : ∀ β (hβ : β ∈ ball (0 : ℂ) (2 / 5)),
      α_ray β hβ 0 = aF ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ‖α_ray β hβ t‖ ≤ R) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (α_ray β hβ) (β • remCoeffs (α_ray β hβ t)) (Icc 0 1) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, critPoly (α_ray β hβ t) = ∏ j : Fin (n - 1), (X - C (mobiusValC β (r j) t))) :=
    fun β hβ => Classical.choose_spec (hray_exists β hβ)
  let φ : ℂ → Fin (n - 1) → ℂ := fun β => if h : β ∈ ball (0 : ℂ) (2 / 5) then α_ray β h 1 else 0
  have hφ_eq : ∀ β (hβ : β ∈ ball (0 : ℂ) (2 / 5)), φ β = α_ray β hβ 1 :=
    fun β hβ => dif_pos hβ
  have hφ_norm : ∀ β ∈ ball (0 : ℂ) (2 / 5), ‖φ β‖ ≤ R := by
    intro β hβ; rw [hφ_eq β hβ]; exact (hα_spec β hβ).2.1 1 (right_mem_Icc.mpr zero_le_one)
  have hray_scale : ∀ β (hβ : β ∈ ball (0 : ℂ) (2 / 5)), ∀ t ∈ Icc (0 : ℝ) 1,
      φ ((t : ℂ) * β) = α_ray β hβ t := by
    intro β hβ t ht
    have htβ : (t : ℂ) * β ∈ ball (0 : ℂ) (2 / 5) := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      calc t * ‖β‖ ≤ 1 * ‖β‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        _ = ‖β‖ := one_mul _
        _ < 2 / 5 := mem_ball_zero_iff.mp hβ
    rw [hφ_eq _ htβ]
    let g₁ : ℝ → Fin (n - 1) → ℂ := α_ray ((t : ℂ) * β) htβ
    let g₂ : ℝ → Fin (n - 1) → ℂ := fun u => α_ray β hβ (t * u)
    have hg₂_mem : ∀ u ∈ Icc (0 : ℝ) 1, g₂ u ∈ closedBall (0 : Fin (n - 1) → ℂ) R := by
      intro u hu
      rw [mem_closedBall_zero_iff]
      exact (hα_spec β hβ).2.1 (t * u) ⟨mul_nonneg ht.1 hu.1, mul_le_one₀ ht.2 hu.1 hu.2⟩
    have hg₂_deriv : ∀ u ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt g₂ (((t : ℂ) * β) • remCoeffs (g₂ u)) (Icc 0 1) u := by
      intro u hu
      have htu : t * u ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg ht.1 hu.1, mul_le_one₀ ht.2 hu.1 hu.2⟩
      have h1 := (hα_spec β hβ).2.2.1 (t * u) htu
      have hlin : HasDerivWithinAt (fun v : ℝ => t * v) t (Icc 0 1) u := by
        simpa [mul_one] using ((hasDerivAt_id u).const_mul t).hasDerivWithinAt
      have hmaps : MapsTo (fun v : ℝ => t * v) (Icc 0 1) (Icc 0 1) :=
        fun v hv => ⟨mul_nonneg ht.1 hv.1, mul_le_one₀ ht.2 hv.1 hv.2⟩
      have hcomp := h1.scomp u hlin hmaps
      refine hcomp.congr_deriv ?_
      rw [← Complex.coe_smul t, smul_smul]
    have heq := ode_eq_of_mem_closedBall hn2 ((t : ℂ) * β) (M := R)
      (fun u hu => mem_closedBall_zero_iff.mpr ((hα_spec _ htβ).2.1 u hu))
      hg₂_mem
      (hα_spec _ htβ).2.2.1
      hg₂_deriv
      (by simp only [g₂, mul_zero, (hα_spec _ htβ).1, (hα_spec β hβ).1])
      1 (right_mem_Icc.mpr zero_le_one)
    simpa [g₁, g₂, mul_one] using heq
  let δ : ℝ := min (1 / M_V) (min (1 / (2 * (K_V : ℝ) + 1)) (1 / 5))
  have hδ_pos : 0 < δ :=
    lt_min (div_pos zero_lt_one hM_V_pos)
      (lt_min (div_pos zero_lt_one (by positivity)) (by norm_num))
  have hδ_M : δ * M_V ≤ 1 := by
    calc δ * M_V ≤ (1 / M_V) * M_V := mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt hM_V_pos)
      _ = 1 := one_div_mul_cancel (ne_of_gt hM_V_pos)
  have hδ_K : δ * (K_V : ℝ) ≤ 1 / 2 := by
    have h1 : δ ≤ 1 / (2 * (K_V : ℝ) + 1) := le_trans (min_le_right _ _) (min_le_left _ _)
    calc δ * (K_V : ℝ) ≤ (1 / (2 * (K_V : ℝ) + 1)) * (K_V : ℝ) :=
          mul_le_mul_of_nonneg_right h1 K_V.coe_nonneg
      _ ≤ 1 / 2 := by
          rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith [K_V.coe_nonneg]
  have hδ_le : δ ≤ 1 / 5 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hbase : ∀ β ∈ ball (0 : ℂ) δ, HasDerivAt φ (remCoeffs (φ β)) β := by
    obtain ⟨ψ₀, hψ₀_zero, hψ₀_norm, hψ₀_deriv⟩ :=
      exists_holomorphic_ode_ball hn2 (le_of_lt hR_pos) (le_of_lt hM_V_pos) hV_bound hK_V
        hδ_pos hδ_M hδ_K aF haF_norm
    have hagree : ∀ β ∈ ball (0 : ℂ) δ, φ β = ψ₀ β := by
      intro β hβ
      have hβ25 : β ∈ ball (0 : ℂ) (2 / 5) :=
        Metric.ball_subset_ball (by linarith) hβ
      rw [hφ_eq β hβ25]
      let g₂ : ℝ → Fin (n - 1) → ℂ := fun t => ψ₀ ((t : ℂ) * β)
      have htz_in : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * β ∈ ball (0 : ℂ) δ := by
        intro t ht
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        calc t * ‖β‖ ≤ 1 * ‖β‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
          _ = ‖β‖ := one_mul _
          _ < δ := mem_ball_zero_iff.mp hβ
      have hg₂_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt g₂ (β • remCoeffs (g₂ t)) (Icc 0 1) t := by
        intro t ht
        have h1 := (hψ₀_deriv _ (htz_in t ht)).hasFDerivAt.restrictScalars ℝ
        have hlin : HasDerivAt (fun u : ℝ => (u : ℂ) * β) β t := by
          simpa [one_mul] using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const β
        have hcomp := h1.comp_hasDerivAt t hlin
        exact hcomp.hasDerivWithinAt
      have heq := ode_eq_of_mem_closedBall hn2 β (M := R + 1)
        (fun t ht => mem_closedBall_zero_iff.mpr (by linarith [(hα_spec β hβ25).2.1 t ht]))
        (fun t ht => mem_closedBall_zero_iff.mpr (hψ₀_norm _ (htz_in t ht)))
        (hα_spec β hβ25).2.2.1
        hg₂_deriv
        (by simp [(hα_spec β hβ25).1, hψ₀_zero])
        1 (right_mem_Icc.mpr zero_le_one)
      simpa [g₂] using heq
    intro β hβ
    have hev : φ =ᶠ[nhds β] ψ₀ :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hβ) hagree
    have h1 := (hψ₀_deriv β hβ).congr_of_eventuallyEq hev
    rwa [← hagree β hβ] at h1
  have hind_step : ∀ r : ℝ, δ ≤ r → r ≤ 2 / 5 →
      (∀ β ∈ ball (0 : ℂ) r, HasDerivAt φ (remCoeffs (φ β)) β) →
      ∀ β ∈ ball (0 : ℂ) (min (2 / 5) (r + δ / 2)), HasDerivAt φ (remCoeffs (φ β)) β := by
    intro r hr_ge hr_le hih β hβ
    by_cases hlt : ‖β‖ < r
    · exact hih β (mem_ball_zero_iff.mpr hlt)
    · push Not at hlt
      have hβ_lt_min : ‖β‖ < min (2 / 5) (r + δ / 2) := mem_ball_zero_iff.mp hβ
      have hβ_lt25 : ‖β‖ < 2 / 5 := lt_of_lt_of_le hβ_lt_min (min_le_left _ _)
      have hβ_lt_r : ‖β‖ < r + δ / 2 := lt_of_lt_of_le hβ_lt_min (min_le_right _ _)
      have hβ_pos : 0 < ‖β‖ := by linarith
      let s₀ : ℝ := r - δ / 4
      have hs₀_pos : 0 < s₀ := by dsimp [s₀]; linarith
      have hs₀_lt_r : s₀ < r := by dsimp [s₀]; linarith
      let β₀ : ℂ := ((s₀ / ‖β‖ : ℝ) : ℂ) * β
      have hβ₀_norm : ‖β₀‖ = s₀ := by
        dsimp [β₀]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (div_pos hs₀_pos hβ_pos), div_mul_cancel₀ _ (ne_of_gt hβ_pos)]
      have hβ₀_in_r : β₀ ∈ ball (0 : ℂ) r := by
        rw [mem_ball_zero_iff, hβ₀_norm]; exact hs₀_lt_r
      have hβ₀_in_25 : β₀ ∈ ball (0 : ℂ) (2 / 5) :=
        Metric.ball_subset_ball hr_le hβ₀_in_r
      have hdiff_lt : ‖β - β₀‖ < δ := by
        have h1 : β - β₀ = ((1 - s₀ / ‖β‖ : ℝ) : ℂ) * β := by
          dsimp [β₀]; push_cast; ring
        rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hnn : 0 ≤ 1 - s₀ / ‖β‖ := by
          rw [sub_nonneg, div_le_one hβ_pos]; linarith
        rw [abs_of_nonneg hnn]
        have h2 : (1 - s₀ / ‖β‖) * ‖β‖ = ‖β‖ - s₀ := by
          field_simp
        rw [h2]
        dsimp [s₀]
        linarith
      obtain ⟨ψ, hψ_zero, hψ_norm, hψ_deriv⟩ :=
        exists_holomorphic_ode_ball hn2 (le_of_lt hR_pos) (le_of_lt hM_V_pos) hV_bound hK_V
          hδ_pos hδ_M hδ_K (φ β₀) (hφ_norm β₀ hβ₀_in_25)
      have hcont_proj : ContinuousAt (fun z : ℂ => ((s₀ / ‖z‖ : ℝ) : ℂ) * z - β₀) β := by
        have h1 : ContinuousAt (fun z : ℂ => s₀ / ‖z‖) β :=
          continuousAt_const.div continuous_norm.continuousAt (ne_of_gt hβ_pos)
        exact ((Complex.continuous_ofReal.continuousAt.comp h1).mul continuousAt_id).sub continuousAt_const
      have hproj_at_β : ((s₀ / ‖β‖ : ℝ) : ℂ) * β - β₀ = 0 := sub_self β₀
      have hev1 : ∀ᶠ z in nhds β, z ∈ ball (0 : ℂ) (2 / 5) :=
        isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hβ_lt25)
      have hev2 : ∀ᶠ z in nhds β, s₀ < ‖z‖ :=
        continuous_norm.continuousAt.eventually (Ioi_mem_nhds (by linarith))
      have hev3 : ∀ᶠ z in nhds β, z - β₀ ∈ ball (0 : ℂ) δ :=
        (continuousAt_id.sub continuousAt_const).eventually
          (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hdiff_lt))
      have hev4 : ∀ᶠ z in nhds β, ((s₀ / ‖z‖ : ℝ) : ℂ) * z - β₀ ∈ ball (0 : ℂ) δ :=
        hcont_proj.eventually (by dsimp only; rw [hproj_at_β]; exact isOpen_ball.mem_nhds (mem_ball_self hδ_pos))
      have hagree : φ =ᶠ[nhds β] (fun z => ψ (z - β₀)) := by
        filter_upwards [hev1, hev2, hev3, hev4] with z hz25 hzs₀ hz_δ hzproj_δ
        have hz_pos : 0 < ‖z‖ := lt_trans hs₀_pos hzs₀
        let t₀ : ℝ := s₀ / ‖z‖
        have ht₀_pos : 0 < t₀ := div_pos hs₀_pos hz_pos
        have ht₀_lt1 : t₀ < 1 := (div_lt_one hz_pos).mpr hzs₀
        let z₀ : ℂ := (t₀ : ℂ) * z
        have hz₀_norm : ‖z₀‖ = s₀ := by
          dsimp [z₀, t₀]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (div_pos hs₀_pos hz_pos), div_mul_cancel₀ _ (ne_of_gt hz_pos)]
        have hz₀_in_r : z₀ ∈ ball (0 : ℂ) r := by rw [mem_ball_zero_iff, hz₀_norm]; exact hs₀_lt_r
        have hstepA : φ z₀ = ψ (z₀ - β₀) := by
          let f₁ : ℝ → Fin (n - 1) → ℂ := fun u => φ (β₀ + (u : ℂ) * (z₀ - β₀))
          let f₂ : ℝ → Fin (n - 1) → ℂ := fun u => ψ ((u : ℂ) * (z₀ - β₀))
          have hseg_r : ∀ u ∈ Icc (0 : ℝ) 1, β₀ + (u : ℂ) * (z₀ - β₀) ∈ ball (0 : ℂ) r := by
            intro u hu
            have hconv := (convex_ball (0 : ℂ) r) hβ₀_in_r hz₀_in_r
              (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
            convert hconv using 1
            simp only [Complex.real_smul]
            push_cast
            ring
          have hseg_δ : ∀ u ∈ Icc (0 : ℝ) 1, (u : ℂ) * (z₀ - β₀) ∈ ball (0 : ℂ) δ := by
            intro u hu
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu.1]
            calc u * ‖z₀ - β₀‖ ≤ 1 * ‖z₀ - β₀‖ := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)
              _ = ‖z₀ - β₀‖ := one_mul _
              _ < δ := mem_ball_zero_iff.mp hzproj_δ
          have hf₁_deriv : ∀ u ∈ Icc (0 : ℝ) 1,
              HasDerivWithinAt f₁ ((z₀ - β₀) • remCoeffs (f₁ u)) (Icc 0 1) u := by
            intro u hu
            have h1 := (hih _ (hseg_r u hu)).hasFDerivAt.restrictScalars ℝ
            have hlin : HasDerivAt (fun v : ℝ => β₀ + (v : ℂ) * (z₀ - β₀)) (z₀ - β₀) u := by
              simpa [one_mul] using ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const (z₀ - β₀)).const_add β₀
            exact (h1.comp_hasDerivAt u hlin).hasDerivWithinAt
          have hf₂_deriv : ∀ u ∈ Icc (0 : ℝ) 1,
              HasDerivWithinAt f₂ ((z₀ - β₀) • remCoeffs (f₂ u)) (Icc 0 1) u := by
            intro u hu
            have h1 := (hψ_deriv _ (hseg_δ u hu)).hasFDerivAt.restrictScalars ℝ
            have hlin : HasDerivAt (fun v : ℝ => (v : ℂ) * (z₀ - β₀)) (z₀ - β₀) u := by
              simpa [one_mul] using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const (z₀ - β₀)
            exact (h1.comp_hasDerivAt u hlin).hasDerivWithinAt
          have heq := ode_eq_of_mem_closedBall hn2 (z₀ - β₀) (M := R + 1)
            (fun u hu => mem_closedBall_zero_iff.mpr (by
              linarith [hφ_norm _ (Metric.ball_subset_ball hr_le (hseg_r u hu))]))
            (fun u hu => mem_closedBall_zero_iff.mpr (hψ_norm _ (hseg_δ u hu)))
            hf₁_deriv hf₂_deriv
            (by simp [f₁, hψ_zero])
            1 (right_mem_Icc.mpr zero_le_one)
          simpa [f₁, f₂] using heq
        have hray_δ : ∀ t ∈ Icc t₀ 1, (t : ℂ) * z - β₀ ∈ ball (0 : ℂ) δ := by
          intro t ht
          have h1m : 0 < 1 - t₀ := by linarith
          let lam : ℝ := (t - t₀) / (1 - t₀)
          have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr ht.1) (le_of_lt h1m)
          have hlam1 : lam ≤ 1 := (div_le_one h1m).mpr (sub_le_sub_right ht.2 t₀)
          have hconv := (convex_ball (0 : ℂ) δ) hzproj_δ hz_δ
            (sub_nonneg.mpr hlam1) hlam0 (sub_add_cancel 1 lam)
          convert hconv using 1
          have ht_eq : t = (1 - lam) * t₀ + lam := by
            dsimp [lam]; field_simp; ring
          simp only [Complex.real_smul]
          have htc : (t : ℂ) = ((1 - lam : ℝ) : ℂ) * (t₀ : ℂ) + (lam : ℂ) := by exact_mod_cast ht_eq
          rw [htc]
          dsimp only [t₀]
          push_cast
          ring
        let g₁ : ℝ → Fin (n - 1) → ℂ := α_ray z hz25
        let g₂ : ℝ → Fin (n - 1) → ℂ := fun t => ψ ((t : ℂ) * z - β₀)
        have hg₁_deriv : ∀ t ∈ Icc t₀ 1,
            HasDerivWithinAt g₁ (z • remCoeffs (g₁ t)) (Icc t₀ 1) t := by
          intro t ht
          have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨le_trans (le_of_lt ht₀_pos) ht.1, ht.2⟩
          exact ((hα_spec z hz25).2.2.1 t ht01).mono (Icc_subset_Icc_left (le_of_lt ht₀_pos))
        have hg₂_deriv : ∀ t ∈ Icc t₀ 1,
            HasDerivWithinAt g₂ (z • remCoeffs (g₂ t)) (Icc t₀ 1) t := by
          intro t ht
          have h1 := (hψ_deriv _ (hray_δ t ht)).hasFDerivAt.restrictScalars ℝ
          have hlin : HasDerivAt (fun u : ℝ => (u : ℂ) * z - β₀) z t := by
            simpa [one_mul] using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z).sub_const β₀
          exact (h1.comp_hasDerivAt t hlin).hasDerivWithinAt
        have hinit_B : g₁ t₀ = g₂ t₀ := by
          dsimp only [g₁, g₂]
          rw [← hray_scale z hz25 t₀ ⟨le_of_lt ht₀_pos, le_of_lt ht₀_lt1⟩]
          exact hstepA
        have heqB := ode_eq_of_mem_closedBall hn2 z (M := R + 1)
          (fun t ht => mem_closedBall_zero_iff.mpr (by
            linarith [(hα_spec z hz25).2.1 t ⟨le_trans (le_of_lt ht₀_pos) ht.1, ht.2⟩]))
          (fun t ht => mem_closedBall_zero_iff.mpr (hψ_norm _ (hray_δ t ht)))
          hg₁_deriv hg₂_deriv hinit_B
          1 ⟨le_of_lt ht₀_lt1, le_rfl⟩
        rw [hφ_eq z hz25]
        simpa [g₁, g₂] using heqB
      have hψ_at : HasDerivAt (fun z => ψ (z - β₀)) (remCoeffs (ψ (β - β₀))) β := by
        have h1 := hψ_deriv (β - β₀) (mem_ball_zero_iff.mpr hdiff_lt)
        have h2 : HasDerivAt (fun z : ℂ => z - β₀) 1 β := (hasDerivAt_id β).sub_const β₀
        simpa only [Function.comp_def, one_smul] using h1.scomp β h2
      have hφ_at := hψ_at.congr_of_eventuallyEq hagree
      have hval : φ β = ψ (β - β₀) := hagree.self_of_nhds
      rwa [← hval] at hφ_at
  have hcover : ∀ k : ℕ, ∀ β ∈ ball (0 : ℂ) (min (2 / 5) (δ + (k : ℝ) * (δ / 2))),
      HasDerivAt φ (remCoeffs (φ β)) β := by
    intro k
    induction k with
    | zero =>
      intro β hβ
      have hmin : min (2 / 5) (δ + (0 : ℕ) * (δ / 2)) = δ := by
        simp only [Nat.cast_zero, zero_mul, add_zero]
        exact min_eq_right (by linarith)
      rw [hmin] at hβ
      exact hbase β hβ
    | succ k ih =>
      have hr_ge : δ ≤ min (2 / 5) (δ + (k : ℝ) * (δ / 2)) :=
        le_min (by linarith) (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
      have hstep := hind_step (min (2 / 5) (δ + (k : ℝ) * (δ / 2))) hr_ge (min_le_left _ _) ih
      intro β hβ
      refine hstep β (Metric.ball_subset_ball ?_ hβ)
      refine le_min (min_le_left _ _) ?_
      rcases le_total (2 / 5 : ℝ) (δ + (k : ℝ) * (δ / 2)) with hle | hle
      · rw [min_eq_left hle]
        exact le_trans (min_le_left _ _) (by linarith)
      · rw [min_eq_right hle]
        have heq : δ + ((k + 1 : ℕ) : ℝ) * (δ / 2) = δ + (k : ℝ) * (δ / 2) + δ / 2 := by
          push_cast; ring
        rw [← heq]
        exact min_le_right _ _
  have hφ_deriv_all : ∀ β ∈ ball (0 : ℂ) (2 / 5), HasDerivAt φ (remCoeffs (φ β)) β := by
    obtain ⟨k, hk⟩ := exists_nat_gt ((2 / 5 : ℝ) / (δ / 2))
    have hge : (2 / 5 : ℝ) ≤ δ + (k : ℝ) * (δ / 2) := by
      have h1 : (2 / 5 : ℝ) < (k : ℝ) * (δ / 2) := (div_lt_iff₀ (by linarith)).mp hk
      linarith
    intro β hβ
    exact hcover k β (by rwa [min_eq_left hge])
  have hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) (2 / 5)) :=
    fun β hβ => (hφ_deriv_all β hβ).differentiableAt.differentiableWithinAt
  let Fβ : ℂ → ℂ[X] := fun β => polyOf (φ β)
  refine ⟨Fβ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (2 / 5) := mem_ball_self (by norm_num)
    dsimp only [Fβ]
    rw [hφ_eq 0 h0]
    have hconst : α_ray 0 h0 1 = aF := by
      have heq := ode_eq_of_mem_closedBall hn2 (0 : ℂ) (M := R)
        (fun t ht => mem_closedBall_zero_iff.mpr ((hα_spec 0 h0).2.1 t ht))
        (fun _ _ => mem_closedBall_zero_iff.mpr haF_norm)
        (hα_spec 0 h0).2.2.1
        (fun t _ => by simpa using hasDerivWithinAt_const t (Icc (0 : ℝ) 1) aF)
        (hα_spec 0 h0).1
        1 (right_mem_Icc.mpr zero_le_one)
      exact heq
    rw [hconst, hpolyF]
  · have hIτ_mem : Complex.I * (τ : ℂ) ∈ ball (0 : ℂ) (2 / 5) := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hτ]
      have hn_ge : (28 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h1 : 1 / (128 * (n : ℝ) ^ 2) < 2 / 5 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      exact lt_of_le_of_lt hτ_le h1
    have hP_cent : ∀ s ∈ Icc (0 : ℝ) 1, (P s).coeff (n - 1) = 0 := by
      have hderiv0 : ∀ s ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt (fun t : ℝ => (P t).coeff (n - 1)) 0 (Icc 0 1) s := by
        intro s hs
        obtain ⟨hPm, hPd, hPk⟩ := hflow s hs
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
            exact coeff_eq_zero_of_natDegree_lt hlt
        simpa [hrem0] using hPk (n - 1)
      intro s hs
      have hconst := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
        (f := fun t : ℝ => (P t).coeff (n - 1))
        (fun u hu => (hderiv0 u hu).differentiableWithinAt)
        (fun u hu => by
          have huniq := (hderiv0 u hu).hasFDerivWithinAt.fderivWithin
            (uniqueDiffOn_Icc zero_lt_one u hu)
          rw [huniq]
          ext; simp)
        hs (left_mem_Icc.mpr zero_le_one)
      rw [hconst, hP0, hFc]
    let pvec : ℝ → Fin (n - 1) → ℂ := fun s => coeffsOf n (P s)
    have hpvec_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt pvec ((Complex.I * (τ : ℂ)) • remCoeffs (pvec s)) (Icc 0 1) s := by
      intro s hs
      obtain ⟨hPm, hPd, hPk⟩ := hflow s hs
      have hPeq : polyOf (pvec s) = P s := polyOf_coeffsOf hn2 hPm hPd (hP_cent s hs)
      rw [hasDerivWithinAt_pi]
      intro k
      have h1 := hPk (k : ℕ)
      have hrem_eq : remCoeffs (pvec s) k = ((P s) ^ 2 % derivative (P s)).coeff (k : ℕ) := by
        dsimp only [remCoeffs]
        rw [hPeq]
      rw [Pi.smul_apply, smul_eq_mul, hrem_eq]
      exact h1
    have hpvec_cont : ContinuousOn pvec (Icc 0 1) :=
      fun s hs => (hpvec_deriv s hs).continuousWithinAt
    obtain ⟨B_P, hB_P⟩ := isCompact_Icc.exists_bound_of_continuousOn hpvec_cont
    let M_P : ℝ := max R B_P
    have heq := ode_eq_of_mem_closedBall hn2 (Complex.I * (τ : ℂ)) (M := M_P)
      (fun t ht => mem_closedBall_zero_iff.mpr (le_trans ((hα_spec _ hIτ_mem).2.1 t ht) (le_max_left _ _)))
      (fun t ht => mem_closedBall_zero_iff.mpr (le_trans (hB_P t ht) (le_max_right _ _)))
      (hα_spec _ hIτ_mem).2.2.1
      hpvec_deriv
      (by simp only [pvec, hP0, (hα_spec _ hIτ_mem).1]; rfl)
      1 (right_mem_Icc.mpr zero_le_one)
    dsimp only [Fβ]
    rw [hφ_eq _ hIτ_mem, heq]
    obtain ⟨hP1m, hP1d, _⟩ := hflow 1 (right_mem_Icc.mpr zero_le_one)
    exact polyOf_coeffsOf hn2 hP1m hP1d (hP_cent 1 (right_mem_Icc.mpr zero_le_one))
  · intro β _
    exact ⟨monic_polyOf hn2 (φ β), natDegree_polyOf hn2 (φ β)⟩
  · intro k
    have hcoeff : (fun β => (Fβ β).coeff k) =
        fun β => if k = n then 1 else if h : k < n - 1 then φ β ⟨k, h⟩ else 0 := by
      ext β; exact coeff_polyOf hn2 (φ β) k
    rw [hcoeff]
    split_ifs with hkn hk
    · exact differentiableOn_const 1
    · exact (differentiableOn_pi.mp hφ_diff) ⟨k, hk⟩
    · exact differentiableOn_const 0
  · intro β hβ x hx
    have hβ_lt : ‖β‖ < 2 / 5 := mem_ball_zero_iff.mp hβ
    have hβ_lt1 : ‖β‖ < 1 := by linarith
    have hmon := monic_polyOf hn2 (φ β)
    have hdeg := natDegree_polyOf hn2 (φ β)
    obtain ⟨cs, hcs⟩ := exists_roots_prod_of_monic
      (monic_monicDeriv hn2 hmon hdeg) (natDegree_monicDeriv hn2 hmon hdeg)
    have hx_mem : ∃ i : Fin (n - 1), x = cs i := by
      have h1 : (monicDeriv n (Fβ β)).eval x = 0 := by
        rw [monicDeriv, eval_mul, eval_C, hx, mul_zero]
      rw [hcs, eval_prod, Finset.prod_eq_zero_iff] at h1
      obtain ⟨i, _, hi⟩ := h1
      exact ⟨i, sub_eq_zero.mp (by simpa using hi)⟩
    obtain ⟨i, rfl⟩ := hx_mem
    have hprod := critPolyOfPoly_eq_prod hn2 hmon hdeg hcs
    have hev : (critPoly (φ β)).eval ((Fβ β).eval (cs i)) = 0 := by
      change (critPolyOfPoly n (polyOf (φ β))).eval _ = 0
      rw [hprod, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Fβ])
    rw [hφ_eq β hβ, (hα_spec β hβ).2.2.2 1 (right_mem_Icc.mpr zero_le_one),
      eval_prod, Finset.prod_eq_zero_iff] at hev
    obtain ⟨j, _, hj⟩ := hev
    have hval : (Fβ β).eval (cs i) = mobiusValC β (r j) 1 :=
      sub_eq_zero.mp (by simpa using hj)
    rw [hval]
    have hle := norm_mobiusValC_le hβ_lt1 (right_mem_Icc.mpr zero_le_one) (hr_abs j)
    have h1 : 1 / (1 - ‖β‖) ≤ 5 / 3 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    exact le_trans hle h1
  · intro β hβ x hx
    have hβ_le : ‖β‖ ≤ 1 / 3 := mem_closedBall_zero_iff.mp hβ
    have hβ_ball : β ∈ ball (0 : ℂ) (2 / 5) :=
      Metric.closedBall_subset_ball (by norm_num) hβ
    have hβ_lt1 : ‖β‖ < 1 := by linarith
    have hmon := monic_polyOf hn2 (φ β)
    have hdeg := natDegree_polyOf hn2 (φ β)
    obtain ⟨cs, hcs⟩ := exists_roots_prod_of_monic
      (monic_monicDeriv hn2 hmon hdeg) (natDegree_monicDeriv hn2 hmon hdeg)
    have hx_mem : ∃ i : Fin (n - 1), x = cs i := by
      have h1 : (monicDeriv n (Fβ β)).eval x = 0 := by
        rw [monicDeriv, eval_mul, eval_C, hx, mul_zero]
      rw [hcs, eval_prod, Finset.prod_eq_zero_iff] at h1
      obtain ⟨i, _, hi⟩ := h1
      exact ⟨i, sub_eq_zero.mp (by simpa using hi)⟩
    obtain ⟨i, rfl⟩ := hx_mem
    have hprod := critPolyOfPoly_eq_prod hn2 hmon hdeg hcs
    have hev : (critPoly (φ β)).eval ((Fβ β).eval (cs i)) = 0 := by
      change (critPolyOfPoly n (polyOf (φ β))).eval _ = 0
      rw [hprod, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Fβ])
    rw [hφ_eq β hβ_ball, (hα_spec β hβ_ball).2.2.2 1 (right_mem_Icc.mpr zero_le_one),
      eval_prod, Finset.prod_eq_zero_iff] at hev
    obtain ⟨j, _, hj⟩ := hev
    have hval : (Fβ β).eval (cs i) = mobiusValC β (r j) 1 :=
      sub_eq_zero.mp (by simpa using hj)
    rw [hval]
    have hle := norm_mobiusValC_le hβ_lt1 (right_mem_Icc.mpr zero_le_one) (hr_abs j)
    have h1 : 1 / (1 - ‖β‖) ≤ 3 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    exact le_trans hle h1

end ComplexMobiusContinuation

end Erdos114ComplexMobiusH1

theorem OMA.solution :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 :=
  Erdos114ComplexMobiusH1.prove_H1
