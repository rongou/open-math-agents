import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H4_R1
import Mathlib

/-!
Proof of OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1
(exterior inverse expansion and fibre-average identity eq:curvature-fibre-average for G = P 1
on rho > 1):
1. Forward Moebius ODE uniqueness for the critical-value polynomial C_{P(s)} on [0, 1], showing
   every critical value of G = P 1 lies in closedBall 0 1.
2. Global holomorphic exterior branch phi on ball 0 1 solving u^n G(phi(u) / u) = 1 with phi(0) = 1,
   constructed by maximal-radius continuation, local implicit function theorem, and radial projection.
3. Nonvanishing derivative factor psi(u) = phi(u) - u phi'(u), holomorphic logarithm and square root
   g(u) = 1 + sum_{j >= 2} h_j u^j on ball 0 1, and distinctness of the n fibre roots.
-/

namespace Erdos114H1Proof

namespace Part1Mobius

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



/-- Forward uniqueness of critical-value polynomial along any solution of P' = i τ R_P on [0, 1]. -/
lemma critPoly_eq_mobius_forward {n : ℕ} (hn : 2 ≤ n) (τ : ℝ)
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
  have hc_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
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
    fun s hs => (hc_deriv s hs).continuousWithinAt
  have hm_cont : ContinuousOn mvec (Icc 0 1) :=
    (continuous_iff_continuousAt.mpr fun s => (hm_deriv s).continuousAt).continuousOn
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hc_cont
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hm_cont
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
  have hc_deriv_Ici : ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt cvec (critVF (n - 1) τ (cvec t)) (Ici t) t := by
    intro t ht
    have h1 := hc_deriv t (Ico_subset_Icc_self ht)
    have hsub : Icc t 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left ht.1
    exact (h1.mono hsub).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE ht.2)
  have hm_deriv_Ici : ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt mvec (critVF (n - 1) τ (mvec t)) (Ici t) t :=
    fun t _ => (hm_deriv t).hasDerivWithinAt
  have hinit_f : dist (cvec 0) (mvec 0) ≤ 0 := by
    have h0 : cvec 0 = mvec 0 := by
      ext k; simp only [cvec, mvec, Mpoly, hinit]
    rw [h0, dist_self]
  have hdist := dist_le_of_trajectories_ODE_of_mem (v := fun _ y => critVF (n - 1) τ y)
    (s := fun _ => closedBall 0 B)
    (fun _ _ => hK) hc_cont hc_deriv_Ici hc_mem hm_cont hm_deriv_Ici hm_mem hinit_f
  intro s hs
  have hd0 : dist (cvec s) (mvec s) ≤ 0 := by simpa using hdist s hs
  have heq_vec : cvec s = mvec s := dist_le_zero.mp hd0
  change critPoly (α s) = Mpoly s
  rw [← monicPoly_of_monic (hc_mon s) (hc_deg s), ← monicPoly_of_monic (hm_mon s) (hm_deg s)]
  exact congr_arg (monicPoly (n - 1)) heq_vec

/-- Every critical value of P 1 along the Moebius ODE lies in closedBall 0 1. -/
lemma critVal_bound_at_one {n : ℕ} (hn : 2 ≤ n) (τ : ℝ) (F : ℂ[X]) (P : ℝ → ℂ[X])
    (hFm : F.Monic) (hFd : F.natDegree = n) (hFc : F.coeff (n - 1) = 0)
    (hFre : ∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1)
    (hP0 : P 0 = F)
    (hflow : ∀ s ∈ Icc (0 : ℝ) 1, (P s).Monic ∧ (P s).natDegree = n ∧
      ∀ k : ℕ, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
        (Complex.I * (τ : ℂ) * ((P s) ^ 2 % derivative (P s)).coeff k) (Icc 0 1) s) :
    ∀ x : ℂ, (P 1).derivative.IsRoot x → ‖(P 1).eval x‖ ≤ 1 := by
  have hcentered : ∀ s ∈ Icc (0 : ℝ) 1, (P s).coeff (n - 1) = 0 := by
    have hderiv0 : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t : ℝ => (P t).coeff (n - 1)) 0 (Icc 0 1) s := by
      intro s hs
      obtain ⟨hPm, hPd, hPder⟩ := hflow s hs
      have hmd_mon := monic_monicDeriv hn hPm hPd
      have hmd_deg := natDegree_monicDeriv hn hPm hPd
      have hder_ne : derivative (P s) ≠ 0 := by
        intro h0
        have h1 := monicDeriv_eq_mul_inv_leadingCoeff hn hPm hPd
        rw [h0, zero_mul] at h1
        exact hmd_mon.ne_zero h1
      have hdeg_lt : ((P s) ^ 2 % derivative (P s)).degree < (derivative (P s)).degree :=
        Polynomial.degree_mod_lt _ hder_ne
      have hder_deg : (derivative (P s)).natDegree = n - 1 := by
        have h1 := monicDeriv_eq_mul_inv_leadingCoeff hn hPm hPd
        have hlc : (derivative (P s)).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hder_ne
        have h2 : (monicDeriv n (P s)).natDegree = (derivative (P s)).natDegree := by
          rw [h1, mul_comm, natDegree_C_mul (inv_ne_zero hlc)]
        rw [← h2, hmd_deg]
      have hcoeff0 : ((P s) ^ 2 % derivative (P s)).coeff (n - 1) = 0 := by
        apply Polynomial.coeff_eq_zero_of_degree_lt
        rwa [Polynomial.degree_eq_natDegree hder_ne, hder_deg] at hdeg_lt
      simpa [hcoeff0] using hPder (n - 1)
    have hconst : ∀ s ∈ Icc (0 : ℝ) 1, (P s).coeff (n - 1) = (P 0).coeff (n - 1) := by
      intro s hs
      exact (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
        (fun t ht => (hderiv0 t ht).differentiableWithinAt)
        (fun t ht => by
          have hd := (hderiv0 t ht).hasFDerivWithinAt
          rw [hd.fderivWithin (uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1) t ht)]
          ext; simp)
        hs ⟨le_rfl, zero_le_one⟩
    intro s hs
    rw [hconst s hs, hP0, hFc]
  let α : ℝ → Fin (n - 1) → ℂ := fun s => coeffsOf n (P s)
  have hpolyOf_α : ∀ s ∈ Icc (0 : ℝ) 1, polyOf (α s) = P s := by
    intro s hs
    obtain ⟨hPm, hPd, _⟩ := hflow s hs
    exact polyOf_coeffsOf hn hPm hPd (hcentered s hs)
  have hα_ode : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt α (fun k => Complex.I * (τ : ℂ) * remCoeffs (α s) k) (Icc 0 1) s := by
    intro s hs
    rw [hasDerivWithinAt_pi]
    intro k
    have h1 := (hflow s hs).2.2 k
    have hrem : remCoeffs (α s) k = ((P s) ^ 2 % derivative (P s)).coeff k := by
      unfold remCoeffs
      rw [hpolyOf_α s hs]
    rw [hrem]
    exact h1
  obtain ⟨c₀, hc₀⟩ := exists_roots_prod_of_monic
    (monic_monicDeriv hn hFm hFd) (natDegree_monicDeriv hn hFm hFd)
  have hc₀_root : ∀ j : Fin (n - 1), F.derivative.IsRoot (c₀ j) := by
    intro j
    have h0 : (monicDeriv n F).eval (c₀ j) = 0 := by
      rw [hc₀, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    have h1 := monicDeriv_eq_mul_inv_leadingCoeff hn hFm hFd
    have hder_ne : F.derivative ≠ 0 := by
      intro h0'
      rw [h0', zero_mul] at h1
      exact (monic_monicDeriv hn hFm hFd).ne_zero h1
    rw [h1, eval_mul, eval_C] at h0
    exact (mul_eq_zero.mp h0).resolve_right (inv_ne_zero (leadingCoeff_ne_zero.mpr hder_ne))
  let r : Fin (n - 1) → ℝ := fun j => (F.eval (c₀ j)).re
  have hr_mem : ∀ j : Fin (n - 1), r j ∈ Icc (-1 : ℝ) 1 := by
    intro j
    exact abs_le.mp (hFre (c₀ j) (hc₀_root j)).2
  have hF_eval_r : ∀ j : Fin (n - 1), F.eval (c₀ j) = mobiusVal τ (r j) 0 := by
    intro j
    unfold mobiusVal
    have him : (F.eval (c₀ j)).im = 0 := (hFre (c₀ j) (hc₀_root j)).1
    apply Complex.ext
    · simp [r]
    · simp [him]
  have hinit : critPoly (α 0) = ∏ j : Fin (n - 1), (X - C (mobiusVal τ (r j) 0)) := by
    unfold critPoly
    rw [hpolyOf_α 0 ⟨le_rfl, zero_le_one⟩, hP0, critPolyOfPoly_eq_prod hn hFm hFd hc₀]
    apply Finset.prod_congr rfl
    intro j _
    rw [hF_eval_r j]
  have hcrit1 := critPoly_eq_mobius_forward hn τ hα_ode hinit 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨hP1m, hP1d, _⟩ := hflow 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨c₁, hc₁⟩ := exists_roots_prod_of_monic
    (monic_monicDeriv hn hP1m hP1d) (natDegree_monicDeriv hn hP1m hP1d)
  have hcrit1_prod : critPoly (α 1) = ∏ j : Fin (n - 1), (X - C ((P 1).eval (c₁ j))) := by
    unfold critPoly
    rw [hpolyOf_α 1 ⟨zero_le_one, le_rfl⟩, critPolyOfPoly_eq_prod hn hP1m hP1d hc₁]
  intro x hx
  have hmd_eval : (monicDeriv n (P 1)).eval x = 0 := by
    rw [monicDeriv_eq_mul_inv_leadingCoeff hn hP1m hP1d, eval_mul, hx, zero_mul]
  rw [hc₁, eval_prod] at hmd_eval
  obtain ⟨j₀, _, hj₀⟩ := Finset.prod_eq_zero_iff.mp hmd_eval
  have hx_eq : x = c₁ j₀ := by
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hj₀
    exact hj₀
  have heval_zero : (∏ j : Fin (n - 1), (X - C (mobiusVal τ (r j) 1))).eval ((P 1).eval x) = 0 := by
    rw [← hcrit1, hcrit1_prod, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hx_eq])
  rw [eval_prod] at heval_zero
  obtain ⟨j₁, _, hj₁⟩ := Finset.prod_eq_zero_iff.mp heval_zero
  have hval_eq : (P 1).eval x = mobiusVal τ (r j₁) 1 := by
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hj₁
    exact hj₁
  rw [hval_eq]
  exact norm_mobiusVal_le_one (hr_mem j₁)

end Part1Mobius

namespace Part2Exterior

open Polynomial Metric Set Filter Topology Finset


section InvertedPoly

/-- Homogenized polynomial H(u, v) = u^n G(v / u) = sum_{k=0}^n a_k u^{n-k} v^k. -/
noncomputable def Hpoly (n : ℕ) (G : ℂ[X]) (u v : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), G.coeff k * u ^ (n - k) * v ^ k

noncomputable def Hpoly_u (n : ℕ) (G : ℂ[X]) (u v : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), G.coeff k * ((n - k : ℕ) : ℂ) * u ^ (n - k - 1) * v ^ k

noncomputable def Hpoly_v (n : ℕ) (G : ℂ[X]) (u v : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), G.coeff k * u ^ (n - k) * ((k : ℂ) * v ^ (k - 1))

lemma Hpoly_zero {n : ℕ} {G : ℂ[X]} (hGm : G.Monic) (hGd : G.natDegree = n) (v : ℂ) :
    Hpoly n G 0 v = v ^ n := by
  unfold Hpoly
  rw [Finset.sum_eq_single n]
  · have hc : G.coeff n = 1 := by rw [← hGd]; exact hGm.leadingCoeff
    simp [hc]
  · intro k hk hne
    have hlt : k < n := by
      have := Finset.mem_range.mp hk
      omega
    have hpos : 0 < n - k := by omega
    rw [zero_pow hpos.ne', mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

lemma Hpoly_v_zero {n : ℕ} {G : ℂ[X]} (hGm : G.Monic) (hGd : G.natDegree = n) (v : ℂ) :
    Hpoly_v n G 0 v = (n : ℂ) * v ^ (n - 1) := by
  unfold Hpoly_v
  rw [Finset.sum_eq_single n]
  · have hc : G.coeff n = 1 := by rw [← hGd]; exact hGm.leadingCoeff
    simp [hc]
  · intro k hk hne
    have hlt : k < n := by
      have := Finset.mem_range.mp hk
      omega
    have hpos : 0 < n - k := by omega
    rw [zero_pow hpos.ne', mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

lemma Hpoly_eq_mul_eval {n : ℕ} {G : ℂ[X]} (hGd : G.natDegree = n)
    {u : ℂ} (hu : u ≠ 0) (v : ℂ) :
    Hpoly n G u v = u ^ n * G.eval (v / u) := by
  unfold Hpoly
  rw [Polynomial.eval_eq_sum_range' (by omega : G.natDegree < n + 1), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [div_pow]
  have hpow : u ^ n = u ^ (n - k) * u ^ k := by rw [← pow_add, Nat.sub_add_cancel hle]
  have huk : u ^ k ≠ 0 := pow_ne_zero k hu
  rw [hpow]
  field_simp [huk]

lemma eval_derivative_eq_sum {n : ℕ} {G : ℂ[X]} (hGd : G.natDegree = n) (x : ℂ) :
    G.derivative.eval x = ∑ k ∈ Finset.range (n + 1), G.coeff k * ((k : ℂ) * x ^ (k - 1)) := by
  have h1 : HasDerivAt (fun z : ℂ => G.eval z) (G.derivative.eval x) x := G.hasDerivAt x
  have h2 : HasDerivAt (fun z : ℂ => ∑ k ∈ Finset.range (n + 1), G.coeff k * z ^ k)
      (∑ k ∈ Finset.range (n + 1), G.coeff k * ((k : ℂ) * x ^ (k - 1))) x :=
    HasDerivAt.fun_sum (u := Finset.range (n + 1))
      (A := fun k z => G.coeff k * z ^ k)
      (A' := fun k => G.coeff k * ((k : ℂ) * x ^ (k - 1)))
      (fun k _ => (hasDerivAt_pow k x).const_mul (G.coeff k))
  have heq : (fun z : ℂ => G.eval z) = (fun z : ℂ => ∑ k ∈ Finset.range (n + 1), G.coeff k * z ^ k) := by
    ext z
    exact Polynomial.eval_eq_sum_range' (by omega : G.natDegree < n + 1) z
  rw [heq] at h1
  exact h1.unique h2

lemma Hpoly_v_eq_mul_deriv {n : ℕ} (hn : 1 ≤ n) {G : ℂ[X]} (hGd : G.natDegree = n)
    {u : ℂ} (hu : u ≠ 0) (v : ℂ) :
    Hpoly_v n G u v = u ^ (n - 1) * G.derivative.eval (v / u) := by
  unfold Hpoly_v
  rw [eval_derivative_eq_sum hGd, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · rw [div_pow]
    have hpow : u ^ (n - 1) = u ^ (n - k) * u ^ (k - 1) := by
      rw [← pow_add]
      congr 1
      omega
    have huk : u ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) hu
    rw [hpow]
    field_simp [huk]

lemma Hpoly_v_ne_zero_of_eq_one {n : ℕ} (hn : 2 ≤ n) {G : ℂ[X]}
    (hGm : G.Monic) (hGd : G.natDegree = n)
    (hGcrit : ∀ x : ℂ, G.derivative.IsRoot x → ‖G.eval x‖ ≤ 1)
    {u v : ℂ} (hu : u ∈ ball (0 : ℂ) 1) (hH : Hpoly n G u v = 1) :
    Hpoly_v n G u v ≠ 0 := by
  by_cases hu0 : u = 0
  · subst hu0
    rw [Hpoly_zero hGm hGd] at hH
    rw [Hpoly_v_zero hGm hGd]
    have hv0 : v ≠ 0 := by
      intro hv
      rw [hv, zero_pow (by omega)] at hH
      exact zero_ne_one hH
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hv0)
  · rw [Hpoly_eq_mul_eval hGd hu0] at hH
    rw [Hpoly_v_eq_mul_deriv (by omega) hGd hu0]
    refine mul_ne_zero (pow_ne_zero _ hu0) ?_
    intro hroot
    have hle : ‖G.eval (v / u)‖ ≤ 1 := hGcrit (v / u) hroot
    have hu_lt : ‖u‖ < 1 := by simpa [mem_ball_zero_iff] using hu
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hnorm := congr_arg norm hH
    rw [norm_mul, norm_pow, norm_one] at hnorm
    have hpow_lt : ‖u‖ ^ n < 1 := pow_lt_one₀ hu_pos.le hu_lt (by omega)
    have hprod_lt : ‖u‖ ^ n * ‖G.eval (v / u)‖ < 1 := by
      calc ‖u‖ ^ n * ‖G.eval (v / u)‖ ≤ ‖u‖ ^ n * 1 :=
            mul_le_mul_of_nonneg_left hle (pow_nonneg hu_pos.le n)
        _ = ‖u‖ ^ n := mul_one _
        _ < 1 := hpow_lt
    linarith

lemma hasStrictFDerivAt_Hpoly (n : ℕ) (G : ℂ[X]) (u₀ v₀ : ℂ) :
    HasStrictFDerivAt (fun p : ℂ × ℂ => Hpoly n G p.1 p.2)
      (Hpoly_u n G u₀ v₀ • ContinuousLinearMap.fst ℂ ℂ ℂ +
        Hpoly_v n G u₀ v₀ • ContinuousLinearMap.snd ℂ ℂ ℂ) (u₀, v₀) := by
  have hterm : ∀ k ∈ Finset.range (n + 1),
      HasStrictFDerivAt (fun p : ℂ × ℂ => G.coeff k * p.1 ^ (n - k) * p.2 ^ k)
        ((G.coeff k * ((n - k : ℕ) : ℂ) * u₀ ^ (n - k - 1) * v₀ ^ k) •
            ContinuousLinearMap.fst ℂ ℂ ℂ +
          (G.coeff k * u₀ ^ (n - k) * ((k : ℂ) * v₀ ^ (k - 1))) •
            ContinuousLinearMap.snd ℂ ℂ ℂ) (u₀, v₀) := by
    intro k _
    have h1 := (hasStrictDerivAt_pow (n - k) u₀).comp_hasStrictFDerivAt (u₀, v₀)
      (hasStrictFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := (u₀, v₀)))
    have h2 := (hasStrictDerivAt_pow k v₀).comp_hasStrictFDerivAt (u₀, v₀)
      (hasStrictFDerivAt_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := (u₀, v₀)))
    have h1c := h1.const_mul (G.coeff k)
    have hmul := h1c.mul h2
    refine hmul.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨du, dv⟩
    simp only [FunLike.coe_add, FunLike.coe_smul, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    ring
  have hsum := HasStrictFDerivAt.fun_sum hterm
  refine hsum.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨du, dv⟩
  simp only [FunLike.coe_sum, FunLike.coe_add, FunLike.coe_smul,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Hpoly_u, Hpoly_v,
    Finset.sum_add_distrib, Finset.sum_mul]

/-- Invertible lower-triangular linear map (du, dv) ↦ (du, a * du + b * dv) when b ≠ 0. -/
noncomputable def lowerTriCLE (a b : ℂ) (hb : b ≠ 0) : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) where
  toFun p := (p.1, a * p.1 + b * p.2)
  invFun p := (p.1, b⁻¹ * (p.2 - a * p.1))
  map_add' p q := by
    ext
    · simp
    · simp; ring
  map_smul' c p := by
    ext
    · simp
    · simp; ring
  left_inv p := by
    ext
    · rfl
    · dsimp; field_simp [hb]; ring
  right_inv p := by
    ext
    · rfl
    · dsimp; field_simp [hb]; ring
  continuous_toFun :=
    continuous_fst.prodMk ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
  continuous_invFun :=
    continuous_fst.prodMk (continuous_const.mul (continuous_snd.sub (continuous_const.mul continuous_fst)))

/-- Invertible scalar multiplication CLE on ℂ. -/
noncomputable def mulCLE (c : ℂ) (hc : c ≠ 0) : ℂ ≃L[ℂ] ℂ where
  toFun z := c * z
  invFun z := c⁻¹ * z
  map_add' x y := mul_add c x y
  map_smul' a x := by simp [smul_eq_mul]; ring
  left_inv z := by dsimp; field_simp [hc]
  right_inv z := by dsimp; field_simp [hc]
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

lemma hasStrictFDerivAt_Phi (n : ℕ) (G : ℂ[X]) (u₀ v₀ : ℂ) (hb : Hpoly_v n G u₀ v₀ ≠ 0) :
    HasStrictFDerivAt (fun p : ℂ × ℂ => (p.1, Hpoly n G p.1 p.2))
      ((lowerTriCLE (Hpoly_u n G u₀ v₀) (Hpoly_v n G u₀ v₀) hb : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)))
      (u₀, v₀) := by
  have h := (hasStrictFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := (u₀, v₀))).prodMk
    (hasStrictFDerivAt_Hpoly n G u₀ v₀)
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨du, dv⟩
  ext <;> simp [lowerTriCLE]

/-- Local implicit function theorem for H(u, v) = 1 at any (u₀, v₀) with u₀ ∈ ball 0 1. -/
lemma exists_local_implicit {n : ℕ} (hn : 2 ≤ n) {G : ℂ[X]}
    (hGm : G.Monic) (hGd : G.natDegree = n)
    (hGcrit : ∀ x : ℂ, G.derivative.IsRoot x → ‖G.eval x‖ ≤ 1)
    {u₀ v₀ : ℂ} (hu₀ : u₀ ∈ ball (0 : ℂ) 1) (hH₀ : Hpoly n G u₀ v₀ = 1) :
    ∃ (δ ε : ℝ) (ψ : ℂ → ℂ),
      0 < δ ∧ 0 < ε ∧ ball u₀ δ ⊆ ball (0 : ℂ) 1 ∧
      ψ u₀ = v₀ ∧
      DifferentiableOn ℂ ψ (ball u₀ δ) ∧
      (∀ u ∈ ball u₀ δ, Hpoly n G u (ψ u) = 1) ∧
      (∀ u ∈ ball u₀ δ, ∀ v ∈ ball v₀ ε, Hpoly n G u v = 1 → v = ψ u) := by
  have hb : Hpoly_v n G u₀ v₀ ≠ 0 := Hpoly_v_ne_zero_of_eq_one hn hGm hGd hGcrit hu₀ hH₀
  let Φ : ℂ × ℂ → ℂ × ℂ := fun p => (p.1, Hpoly n G p.1 p.2)
  have hΦ := hasStrictFDerivAt_Phi n G u₀ v₀ hb
  let e := hΦ.toOpenPartialHomeomorph Φ
  have hsrc : (u₀, v₀) ∈ e.source := hΦ.mem_toOpenPartialHomeomorph_source
  have htgt : (u₀, (1 : ℂ)) ∈ e.target := by
    have h1 : Φ (u₀, v₀) = (u₀, 1) := Prod.ext rfl hH₀
    rw [← h1]
    exact e.map_source hsrc
  have hsrc_open : IsOpen e.source := e.open_source
  rw [Metric.isOpen_iff] at hsrc_open
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := hsrc_open (u₀, v₀) hsrc
  have htgt_open : IsOpen e.target := e.open_target
  rw [Metric.isOpen_iff] at htgt_open
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := htgt_open (u₀, (1 : ℂ)) htgt
  obtain ⟨r₃, hr₃_pos, hr₃_sub⟩ := Metric.isOpen_iff.mp isOpen_ball u₀ hu₀
  let δ := min (min r₁ r₂) r₃
  have hδ_pos : 0 < δ := lt_min (lt_min hr₁_pos hr₂_pos) hr₃_pos
  have hδ_sub : ball u₀ δ ⊆ ball (0 : ℂ) 1 :=
    (Metric.ball_subset_ball (min_le_right _ _)).trans hr₃_sub
  let ψ : ℂ → ℂ := fun u => (e.symm (u, (1 : ℂ))).2
  have hmem_tgt : ∀ u ∈ ball u₀ δ, (u, (1 : ℂ)) ∈ e.target := by
    intro u hu
    apply hr₂_sub
    rw [Metric.mem_ball, Prod.dist_eq, dist_self]
    have h1 : dist u u₀ < δ := Metric.mem_ball.mp hu
    exact max_lt (lt_of_lt_of_le h1 (le_trans (min_le_left _ _) (min_le_right _ _))) hr₂_pos
  have hsymm_eq : ∀ u ∈ ball u₀ δ, e.symm (u, (1 : ℂ)) = (u, ψ u) := by
    intro u hu
    have hri : Φ (e.symm (u, (1 : ℂ))) = (u, (1 : ℂ)) := e.right_inv (hmem_tgt u hu)
    have hfst : (e.symm (u, (1 : ℂ))).1 = u := congr_arg Prod.fst hri
    exact Prod.ext hfst rfl
  have hH_eq : ∀ u ∈ ball u₀ δ, Hpoly n G u (ψ u) = 1 := by
    intro u hu
    have hri : Φ (e.symm (u, (1 : ℂ))) = (u, (1 : ℂ)) := e.right_inv (hmem_tgt u hu)
    rw [hsymm_eq u hu] at hri
    exact congr_arg Prod.snd hri
  have hψ₀ : ψ u₀ = v₀ := by
    have h1 : e.symm (u₀, (1 : ℂ)) = (u₀, v₀) := by
      have h2 : Φ (u₀, v₀) = (u₀, 1) := Prod.ext rfl hH₀
      rw [← h2]
      exact e.left_inv hsrc
    exact congr_arg Prod.snd h1
  have hdiff : DifferentiableOn ℂ ψ (ball u₀ δ) := by
    intro u hu
    have hbu : u ∈ ball (0 : ℂ) 1 := hδ_sub hu
    have hbu_H : Hpoly n G u (ψ u) = 1 := hH_eq u hu
    have hbu_v : Hpoly_v n G u (ψ u) ≠ 0 := Hpoly_v_ne_zero_of_eq_one hn hGm hGd hGcrit hbu hbu_H
    have hΦu := hasStrictFDerivAt_Phi n G u (ψ u) hbu_v
    have hinv_fderiv : HasFDerivAt e.symm
        ((lowerTriCLE (Hpoly_u n G u (ψ u)) (Hpoly_v n G u (ψ u)) hbu_v).symm : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ))
        (u, (1 : ℂ)) := by
      have hcont : ContinuousAt e.symm (u, (1 : ℂ)) :=
        e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (hmem_tgt u hu))
      have hleft : ∀ᶠ y in nhds (u, (1 : ℂ)), Φ (e.symm y) = y := by
        filter_upwards [e.open_target.mem_nhds (hmem_tgt u hu)] with y hy
        exact e.right_inv hy
      have hΦu' : HasFDerivAt Φ
          ((lowerTriCLE (Hpoly_u n G u (ψ u)) (Hpoly_v n G u (ψ u)) hbu_v : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)))
          (e.symm (u, (1 : ℂ))) := by
        rw [hsymm_eq u hu]
        exact hΦu.hasFDerivAt
      exact hΦu'.of_local_left_inverse hcont hleft
    have hcomp : DifferentiableAt ℂ (fun w : ℂ => (e.symm (w, (1 : ℂ))).2) u := by
      have h1 : DifferentiableAt ℂ (fun w : ℂ => (w, (1 : ℂ))) u :=
        differentiableAt_id.prodMk (differentiableAt_const (1 : ℂ))
      have h2 : DifferentiableAt ℂ e.symm (u, (1 : ℂ)) := hinv_fderiv.differentiableAt
      exact (differentiableAt_snd (𝕜 := ℂ)).comp u (h2.comp u h1)
    exact hcomp.differentiableWithinAt
  have huniq : ∀ u ∈ ball u₀ δ, ∀ v ∈ ball v₀ r₁, Hpoly n G u v = 1 → v = ψ u := by
    intro u hu v hv hHuv
    have huv_src : (u, v) ∈ e.source := by
      apply hr₁_sub
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt
        (lt_of_lt_of_le (Metric.mem_ball.mp hu) (le_trans (min_le_left _ _) (min_le_left _ _)))
        (Metric.mem_ball.mp hv)
    have h1 : e.symm (u, (1 : ℂ)) = (u, v) := by
      have h2 : Φ (u, v) = (u, 1) := Prod.ext rfl hHuv
      rw [← h2]
      exact e.left_inv huv_src
    exact (congr_arg Prod.snd h1).symm
  exact ⟨δ, r₁, ψ, hδ_pos, hr₁_pos, hδ_sub, hψ₀, hdiff, hH_eq, huniq⟩

/-- Uniqueness of continuous solutions of H(u, φ u) = 1 on any connected open subset of ball 0 1. -/
lemma eqOn_of_Hpoly_eq_one {n : ℕ} (hn : 2 ≤ n) {G : ℂ[X]}
    (hGm : G.Monic) (hGd : G.natDegree = n)
    (hGcrit : ∀ x : ℂ, G.derivative.IsRoot x → ‖G.eval x‖ ≤ 1)
    {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsPreconnected U) (hU_sub : U ⊆ ball (0 : ℂ) 1)
    {φ₁ φ₂ : ℂ → ℂ} (hφ₁_cont : ContinuousOn φ₁ U) (hφ₂_cont : ContinuousOn φ₂ U)
    (hφ₁_H : ∀ u ∈ U, Hpoly n G u (φ₁ u) = 1)
    (hφ₂_H : ∀ u ∈ U, Hpoly n G u (φ₂ u) = 1)
    {u₀ : ℂ} (hu₀ : u₀ ∈ U) (heq₀ : φ₁ u₀ = φ₂ u₀) :
    EqOn φ₁ φ₂ U := by
  let A : Set ℂ := {u ∈ U | φ₁ u = φ₂ u}
  have hA_open : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    obtain ⟨huU, hueq⟩ := hu
    obtain ⟨δ, ε, ψ, hδ, hε, _, _, _, _, huniq⟩ :=
      exists_local_implicit hn hGm hGd hGcrit (hU_sub huU) (hφ₁_H u huU)
    have h1 : ContinuousAt φ₁ u := hφ₁_cont.continuousAt (hU_open.mem_nhds huU)
    have h2 : ContinuousAt φ₂ u := hφ₂_cont.continuousAt (hU_open.mem_nhds huU)
    have hmem1 : ∀ᶠ w in nhds u, φ₁ w ∈ ball (φ₁ u) ε :=
      h1.eventually (Metric.ball_mem_nhds _ hε)
    have hmem2 : ∀ᶠ w in nhds u, φ₂ w ∈ ball (φ₁ u) ε := by
      rw [hueq]
      exact h2.eventually (Metric.ball_mem_nhds _ hε)
    filter_upwards [hU_open.mem_nhds huU, Metric.ball_mem_nhds u hδ, hmem1, hmem2] with w hwU hwδ hw1 hw2
    refine ⟨hwU, ?_⟩
    rw [huniq w hwδ (φ₁ w) hw1 (hφ₁_H w hwU), huniq w hwδ (φ₂ w) hw2 (hφ₂_H w hwU)]
  have hB_open : IsOpen (U \ A) := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    obtain ⟨huU, huA⟩ := hu
    have hne : φ₁ u ≠ φ₂ u := fun h => huA ⟨huU, h⟩
    have h1 : ContinuousAt φ₁ u := hφ₁_cont.continuousAt (hU_open.mem_nhds huU)
    have h2 : ContinuousAt φ₂ u := hφ₂_cont.continuousAt (hU_open.mem_nhds huU)
    have hne_ev : ∀ᶠ w in nhds u, φ₁ w ≠ φ₂ w :=
      ((h1.sub h2).eventually_ne (sub_ne_zero.mpr hne)).mono fun w hw => sub_ne_zero.mp hw
    filter_upwards [hU_open.mem_nhds huU, hne_ev] with w hwU hwne
    exact ⟨hwU, fun h => hwne h.2⟩
  have hsub : U ⊆ A ∪ (U \ A) := fun u hu => by
    by_cases h : u ∈ A
    · exact Or.inl h
    · exact Or.inr ⟨hu, h⟩
  have hdisj : (U ∩ (A ∩ (U \ A))).Nonempty → False := by
    rintro ⟨u, _, huA, _, huNA⟩
    exact huNA huA
  intro u hu
  by_contra hne
  have h1 : (U ∩ A).Nonempty := ⟨u₀, hu₀, hu₀, heq₀⟩
  have h2 : (U ∩ (U \ A)).Nonempty := ⟨u, hu, hu, fun h => hne h.2⟩
  exact hdisj (hU_conn A (U \ A) hA_open hB_open hsub h1 h2)

/-- Uniform Cauchy root bound for H(u, v) = 1 on closedBall 0 1. -/
lemma norm_le_of_Hpoly_eq_one {n : ℕ} (hn : 1 ≤ n) {G : ℂ[X]}
    (hGm : G.Monic) (hGd : G.natDegree = n)
    {u v : ℂ} (hu : ‖u‖ ≤ 1) (hH : Hpoly n G u v = 1) :
    ‖v‖ ≤ 2 + ∑ k ∈ Finset.range n, ‖G.coeff k‖ := by
  set M : ℝ := 2 + ∑ k ∈ Finset.range n, ‖G.coeff k‖
  have hM_ge : 2 ≤ M := by
    have : 0 ≤ ∑ k ∈ Finset.range n, ‖G.coeff k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  by_contra hlt
  push Not at hlt
  have hv_gt1 : 1 < ‖v‖ := by linarith
  have hv_pos : 0 < ‖v‖ := by linarith
  have hsplit : Hpoly n G u v = v ^ n + ∑ k ∈ Finset.range n, G.coeff k * u ^ (n - k) * v ^ k := by
    unfold Hpoly
    rw [Finset.sum_range_succ, add_comm]
    congr 1
    have hc : G.coeff n = 1 := by rw [← hGd]; exact hGm.leadingCoeff
    simp [hc]
  have hvn : v ^ n = 1 - ∑ k ∈ Finset.range n, G.coeff k * u ^ (n - k) * v ^ k :=
    eq_sub_of_add_eq (hsplit.symm.trans hH)
  have hnorm_vn : ‖v‖ ^ n ≤ 1 + ∑ k ∈ Finset.range n, ‖G.coeff k‖ * ‖v‖ ^ (n - 1) := by
    calc ‖v‖ ^ n = ‖v ^ n‖ := (norm_pow v n).symm
      _ = ‖1 - ∑ k ∈ Finset.range n, G.coeff k * u ^ (n - k) * v ^ k‖ := by rw [hvn]
      _ ≤ ‖(1 : ℂ)‖ + ‖∑ k ∈ Finset.range n, G.coeff k * u ^ (n - k) * v ^ k‖ := norm_sub_le _ _
      _ ≤ 1 + ∑ k ∈ Finset.range n, ‖G.coeff k * u ^ (n - k) * v ^ k‖ := by
            rw [norm_one]; gcongr; exact norm_sum_le _ _
      _ ≤ 1 + ∑ k ∈ Finset.range n, ‖G.coeff k‖ * ‖v‖ ^ (n - 1) := by
            gcongr with k hk
            rw [norm_mul, norm_mul, norm_pow, norm_pow]
            have hup : ‖u‖ ^ (n - k) ≤ 1 := pow_le_one₀ (norm_nonneg u) hu
            have hvp : ‖v‖ ^ k ≤ ‖v‖ ^ (n - 1) := by
              have hk' : k ≤ n - 1 := by
                have := Finset.mem_range.mp hk
                omega
              exact pow_le_pow_right₀ hv_gt1.le hk'
            calc ‖G.coeff k‖ * ‖u‖ ^ (n - k) * ‖v‖ ^ k
                ≤ ‖G.coeff k‖ * 1 * ‖v‖ ^ (n - 1) := by
                  have h1 : ‖G.coeff k‖ * ‖u‖ ^ (n - k) ≤ ‖G.coeff k‖ * 1 :=
                    mul_le_mul_of_nonneg_left hup (norm_nonneg _)
                  exact mul_le_mul h1 hvp (pow_nonneg hv_pos.le _) (by positivity)
              _ = ‖G.coeff k‖ * ‖v‖ ^ (n - 1) := by rw [mul_one]
  have h1_le : (1 : ℝ) ≤ ‖v‖ ^ (n - 1) := one_le_pow₀ hv_gt1.le
  have hbound : 1 + ∑ k ∈ Finset.range n, ‖G.coeff k‖ * ‖v‖ ^ (n - 1) < ‖v‖ ^ n := by
    rw [← Finset.sum_mul]
    have hpow_eq : ‖v‖ ^ n = ‖v‖ * ‖v‖ ^ (n - 1) := by
      conv_lhs => rw [show n = 1 + (n - 1) by omega, pow_add, pow_one]
    rw [hpow_eq]
    have hcoeff_lt : 1 + ∑ k ∈ Finset.range n, ‖G.coeff k‖ < ‖v‖ := by linarith
    calc 1 + (∑ k ∈ Finset.range n, ‖G.coeff k‖) * ‖v‖ ^ (n - 1)
        ≤ 1 * ‖v‖ ^ (n - 1) + (∑ k ∈ Finset.range n, ‖G.coeff k‖) * ‖v‖ ^ (n - 1) := by
          gcongr; linarith
      _ = (1 + ∑ k ∈ Finset.range n, ‖G.coeff k‖) * ‖v‖ ^ (n - 1) := by ring
      _ < ‖v‖ * ‖v‖ ^ (n - 1) := mul_lt_mul_of_pos_right hcoeff_lt (pow_pos hv_pos _)
  linarith

/-- Radial projection onto sphere 0 R₀ does not increase distance to any point on sphere 0 R₀. -/
lemma norm_radialProj_sub_le {R₀ : ℝ} (hR₀ : 0 < R₀) {u w : ℂ}
    (hu : ‖u‖ = R₀) (hw : R₀ ≤ ‖w‖) :
    ‖((R₀ / ‖w‖ : ℝ) : ℂ) * w - u‖ ≤ ‖w - u‖ := by
  have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le hR₀ hw
  set t : ℝ := R₀ / ‖w‖
  have ht_pos : 0 < t := div_pos hR₀ hw_pos
  have htw_norm : ‖(t : ℂ) * w‖ = R₀ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    exact div_mul_cancel₀ R₀ hw_pos.ne'
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hsq1 : ‖w - u‖ ^ 2 = ‖w‖ ^ 2 - 2 * (w.re * u.re + w.im * u.im) + ‖u‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  have hsq2 : ‖(t : ℂ) * w - u‖ ^ 2 =
      ‖(t : ℂ) * w‖ ^ 2 - 2 * (((t : ℂ) * w).re * u.re + ((t : ℂ) * w).im * u.im) + ‖u‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  rw [hsq1, hsq2, htw_norm, hu]
  have hre : ((t : ℂ) * w).re = t * w.re := by simp
  have him : ((t : ℂ) * w).im = t * w.im := by simp
  rw [hre, him]
  have hcs : w.re * u.re + w.im * u.im ≤ ‖w‖ * R₀ := by
    have h1 : (w.re * u.re + w.im * u.im) ^ 2 ≤ (w.re ^ 2 + w.im ^ 2) * (u.re ^ 2 + u.im ^ 2) := by
      nlinarith [sq_nonneg (w.re * u.im - w.im * u.re)]
    have h2 : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h3 : u.re ^ 2 + u.im ^ 2 = R₀ ^ 2 := by
      rw [← hu, Complex.sq_norm, Complex.normSq_apply]; ring
    rw [h2, h3, ← mul_pow] at h1
    exact le_of_sq_le_sq h1 (by positivity)
  have h1mt : 1 - t = (‖w‖ - R₀) / ‖w‖ := by
    dsimp only [t]; field_simp [hw_pos.ne']
  have hnonneg : 0 ≤ (‖w‖ - R₀) * (‖w‖ + R₀) - 2 * (1 - t) * (w.re * u.re + w.im * u.im) := by
    rw [h1mt]
    have hle1 : 2 * ((‖w‖ - R₀) / ‖w‖) * (w.re * u.re + w.im * u.im) ≤
        2 * ((‖w‖ - R₀) / ‖w‖) * (‖w‖ * R₀) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    have hsimp : 2 * ((‖w‖ - R₀) / ‖w‖) * (‖w‖ * R₀) = (‖w‖ - R₀) * (2 * R₀) := by
      field_simp [hw_pos.ne']
    rw [hsimp] at hle1
    have hle2 : (‖w‖ - R₀) * (2 * R₀) ≤ (‖w‖ - R₀) * (‖w‖ + R₀) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  linarith

/-- Local extension of a branch φ₀ on ball 0 R₀ across any boundary point u₀ ∈ sphere 0 R₀. -/
lemma exists_boundary_extension {n : ℕ} (hn : 2 ≤ n) {G : ℂ[X]}
    (hGm : G.Monic) (hGd : G.natDegree = n)
    (hGcrit : ∀ x : ℂ, G.derivative.IsRoot x → ‖G.eval x‖ ≤ 1)
    {R₀ : ℝ} (hR₀_pos : 0 < R₀) (hR₀_lt : R₀ < 1)
    {φ₀ : ℂ → ℂ} (hφ₀_diff : DifferentiableOn ℂ φ₀ (ball (0 : ℂ) R₀))
    (hφ₀_H : ∀ u ∈ ball (0 : ℂ) R₀, Hpoly n G u (φ₀ u) = 1)
    {u₀ : ℂ} (hu₀ : u₀ ∈ Metric.sphere (0 : ℂ) R₀) :
    ∃ (δ : ℝ) (ψ : ℂ → ℂ), 0 < δ ∧ ball u₀ δ ⊆ ball (0 : ℂ) 1 ∧
      DifferentiableOn ℂ ψ (ball u₀ δ) ∧
      (∀ u ∈ ball u₀ δ, Hpoly n G u (ψ u) = 1) ∧
      EqOn φ₀ ψ (ball (0 : ℂ) R₀ ∩ ball u₀ δ) := by
  set M : ℝ := 2 + ∑ k ∈ Finset.range n, ‖G.coeff k‖
  have hu₀_norm : ‖u₀‖ = R₀ := by simpa [Metric.mem_sphere] using hu₀
  have hu₀_ball : u₀ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hu₀_norm]; exact hR₀_lt
  let seq : ℕ → ℂ := fun m => (((1 - 1 / ((m + 2 : ℕ) : ℝ)) : ℝ) : ℂ) * u₀
  have hseq_in : ∀ m : ℕ, seq m ∈ ball (0 : ℂ) R₀ := by
    intro m
    rw [mem_ball_zero_iff]
    dsimp only [seq]
    rw [norm_mul, Complex.norm_real, hu₀_norm]
    have hm_pos : (0 : ℝ) < (m + 2 : ℕ) := Nat.cast_pos.mpr (by omega)
    have h1 : 0 < 1 - 1 / ((m + 2 : ℕ) : ℝ) := by
      have : 1 / ((m + 2 : ℕ) : ℝ) < 1 := by
        rw [div_lt_one hm_pos]; exact_mod_cast (by omega : 1 < m + 2)
      linarith
    have h2 : 1 - 1 / ((m + 2 : ℕ) : ℝ) < 1 := by
      have : 0 < 1 / ((m + 2 : ℕ) : ℝ) := div_pos zero_lt_one hm_pos
      linarith
    rw [Real.norm_of_nonneg h1.le]
    nlinarith
  have hseq_tend : Tendsto seq atTop (nhds u₀) := by
    have h1 : Tendsto (fun m : ℕ => (1 : ℝ) - 1 / ((m + 2 : ℕ) : ℝ)) atTop (nhds 1) := by
      have h0 : Tendsto (fun m : ℕ => 1 / ((m + 2 : ℕ) : ℝ)) atTop (nhds 0) := by
        have hbase := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        have hshift : Tendsto (fun m : ℕ => (1 : ℝ) / ((m + 1 : ℕ) + 1 : ℝ)) atTop (nhds 0) :=
          hbase.comp (tendsto_add_atTop_nat 1)
        refine hshift.congr fun m => ?_
        push_cast; ring
      simpa using tendsto_const_nhds.sub h0
    have h2 : Tendsto (fun m : ℕ => (((1 - 1 / ((m + 2 : ℕ) : ℝ)) : ℝ) : ℂ)) atTop (nhds (1 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 1).comp h1
    simpa [seq, one_mul] using h2.mul_const u₀
  have hφ_mem : ∀ m : ℕ, φ₀ (seq m) ∈ closedBall (0 : ℂ) M := by
    intro m
    rw [mem_closedBall_zero_iff]
    have hm_le : ‖seq m‖ ≤ 1 :=
      le_trans (le_of_lt (mem_ball_zero_iff.mp (hseq_in m))) hR₀_lt.le
    exact norm_le_of_Hpoly_eq_one (by omega) hGm hGd hm_le (hφ₀_H _ (hseq_in m))
  obtain ⟨v₀, _, ns, hns_mono, hns_tend⟩ :=
    (isCompact_closedBall (0 : ℂ) M).tendsto_subseq hφ_mem
  have hH₀ : Hpoly n G u₀ v₀ = 1 := by
    have hcont_H : Continuous (fun p : ℂ × ℂ => Hpoly n G p.1 p.2) :=
      continuous_finsetSum _ fun k _ =>
        (continuous_const.mul (continuous_fst.pow _)).mul (continuous_snd.pow _)
    have htend_pair : Tendsto (fun j => (seq (ns j), φ₀ (seq (ns j)))) atTop (nhds (u₀, v₀)) :=
      (hseq_tend.comp hns_mono.tendsto_atTop).prodMk_nhds hns_tend
    have htend_H : Tendsto ((fun p : ℂ × ℂ => Hpoly n G p.1 p.2) ∘
        (fun j => (seq (ns j), φ₀ (seq (ns j))))) atTop (nhds (Hpoly n G u₀ v₀)) :=
      (hcont_H.tendsto (u₀, v₀)).comp htend_pair
    have hconst : ((fun p : ℂ × ℂ => Hpoly n G p.1 p.2) ∘
        (fun j => (seq (ns j), φ₀ (seq (ns j))))) = fun _ => (1 : ℂ) := by
      funext j; exact hφ₀_H _ (hseq_in (ns j))
    rw [hconst] at htend_H
    exact tendsto_nhds_unique htend_H tendsto_const_nhds
  obtain ⟨δ, ε, ψ, hδ, hε, hδ_sub, _, hψ_diff, hψ_H, hψ_uniq⟩ :=
    exists_local_implicit hn hGm hGd hGcrit hu₀_ball hH₀
  have hev1 : ∀ᶠ j in atTop, seq (ns j) ∈ ball u₀ δ :=
    (hseq_tend.comp hns_mono.tendsto_atTop).eventually (Metric.ball_mem_nhds u₀ hδ)
  have hev2 : ∀ᶠ j in atTop, φ₀ (seq (ns j)) ∈ ball v₀ ε :=
    hns_tend.eventually (Metric.ball_mem_nhds v₀ hε)
  obtain ⟨j, hj1, hj2⟩ := (hev1.and hev2).exists
  have heq_j : φ₀ (seq (ns j)) = ψ (seq (ns j)) :=
    hψ_uniq _ hj1 _ hj2 (hφ₀_H _ (hseq_in (ns j)))
  have hagree_int : EqOn φ₀ ψ (ball (0 : ℂ) R₀ ∩ ball u₀ δ) :=
    eqOn_of_Hpoly_eq_one hn hGm hGd hGcrit
      (isOpen_ball.inter isOpen_ball)
      ((convex_ball (0 : ℂ) R₀).inter (convex_ball u₀ δ)).isPreconnected
      (Set.inter_subset_right.trans hδ_sub)
      (hφ₀_diff.continuousOn.mono Set.inter_subset_left)
      (hψ_diff.continuousOn.mono Set.inter_subset_right)
      (fun w hw => hφ₀_H w hw.1)
      (fun w hw => hψ_H w hw.2)
      ⟨hseq_in (ns j), hj1⟩ heq_j
  exact ⟨δ, ψ, hδ, hδ_sub, hψ_diff, hψ_H, hagree_int⟩

/-- Global holomorphic branch φ on ball 0 1 solving H(u, φ u) = 1 with φ 0 = 1. -/
lemma exists_global_branch {n : ℕ} (hn : 2 ≤ n) {G : ℂ[X]}
    (hGm : G.Monic) (hGd : G.natDegree = n)
    (hGcrit : ∀ x : ℂ, G.derivative.IsRoot x → ‖G.eval x‖ ≤ 1) :
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧
      φ 0 = 1 ∧ ∀ u ∈ ball (0 : ℂ) 1, Hpoly n G u (φ u) = 1 := by
  classical
  let S : Set ℝ := {R : ℝ | 0 < R ∧ R ≤ 1 ∧
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball (0 : ℂ) R) ∧
      φ 0 = 1 ∧ ∀ u ∈ ball (0 : ℂ) R, Hpoly n G u (φ u) = 1}
  have hS_ne : S.Nonempty := by
    have hH0 : Hpoly n G 0 1 = 1 := by rw [Hpoly_zero hGm hGd, one_pow]
    obtain ⟨δ, _, ψ, hδ, _, _, hψ0, hdiff, hH, _⟩ :=
      exists_local_implicit hn hGm hGd hGcrit (Metric.mem_ball_self zero_lt_one) hH0
    refine ⟨min δ 1, lt_min hδ zero_lt_one, min_le_right _ _, ψ, ?_, hψ0, ?_⟩
    · exact hdiff.mono (Metric.ball_subset_ball (min_le_left _ _))
    · intro u hu
      exact hH u (Metric.ball_subset_ball (min_le_left _ _) hu)
  have hS_bdd : BddAbove S := ⟨1, fun _ hR => hR.2.1⟩
  let R₀ : ℝ := sSup S
  have hR₀_pos : 0 < R₀ := by
    obtain ⟨R, hR⟩ := hS_ne
    exact lt_of_lt_of_le hR.1 (le_csSup hS_bdd hR)
  have hR₀_le : R₀ ≤ 1 := csSup_le hS_ne fun _ hR => hR.2.1
  have hR₀_mem : ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball (0 : ℂ) R₀) ∧
      φ 0 = 1 ∧ ∀ u ∈ ball (0 : ℂ) R₀, Hpoly n G u (φ u) = 1 := by
    let φ₀ : ℂ → ℂ := fun u =>
      if h : ∃ R ∈ S, u ∈ ball (0 : ℂ) R then
        (Classical.choose (Classical.choose_spec h).1.2.2) u
      else 0
    have hagree : ∀ R (hR : R ∈ S) (φR : ℂ → ℂ),
        DifferentiableOn ℂ φR (ball (0 : ℂ) R) → φR 0 = 1 →
        (∀ u ∈ ball (0 : ℂ) R, Hpoly n G u (φR u) = 1) →
        EqOn φ₀ φR (ball (0 : ℂ) R) := by
      intro R hR φR hdiffR h0R hHR u hu
      have hex : ∃ R' ∈ S, u ∈ ball (0 : ℂ) R' := ⟨R, hR, hu⟩
      dsimp only [φ₀]
      rw [dif_pos hex]
      let R' := Classical.choose hex
      have hR' : R' ∈ S := (Classical.choose_spec hex).1
      have huR' : u ∈ ball (0 : ℂ) R' := (Classical.choose_spec hex).2
      have hspecR' := Classical.choose_spec hR'.2.2
      have hm_pos : 0 < min R R' := lt_min hR.1 hR'.1
      have hu_min : u ∈ ball (0 : ℂ) (min R R') := by
        rw [mem_ball_zero_iff] at hu huR' ⊢
        exact lt_min hu huR'
      have h0_min : (0 : ℂ) ∈ ball (0 : ℂ) (min R R') := Metric.mem_ball_self hm_pos
      exact eqOn_of_Hpoly_eq_one hn hGm hGd hGcrit isOpen_ball
        (convex_ball (0 : ℂ) (min R R')).isPreconnected
        (Metric.ball_subset_ball (le_trans (min_le_left _ _) hR.2.1))
        (hspecR'.1.continuousOn.mono (Metric.ball_subset_ball (min_le_right _ _)))
        (hdiffR.continuousOn.mono (Metric.ball_subset_ball (min_le_left _ _)))
        (fun w hw => hspecR'.2.2 w (Metric.ball_subset_ball (min_le_right _ _) hw))
        (fun w hw => hHR w (Metric.ball_subset_ball (min_le_left _ _) hw))
        h0_min (hspecR'.2.1.trans h0R.symm) hu_min
    refine ⟨φ₀, ?_, ?_, ?_⟩
    · intro u hu
      have hlt : ‖u‖ < R₀ := mem_ball_zero_iff.mp hu
      obtain ⟨R, hR, hltR⟩ := exists_lt_of_lt_csSup hS_ne hlt
      obtain ⟨φR, hdiffR, h0R, hHR⟩ := hR.2.2
      have huR : u ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr hltR
      have hda : DifferentiableAt ℂ φR u :=
        hdiffR.differentiableAt (isOpen_ball.mem_nhds huR)
      have hda₀ : DifferentiableAt ℂ φ₀ u :=
        hda.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ball.mem_nhds huR)
          (fun w hw => hagree R hR φR hdiffR h0R hHR hw))
      exact hda₀.differentiableWithinAt
    · obtain ⟨R, hR⟩ := hS_ne
      obtain ⟨φR, hdiffR, h0R, hHR⟩ := hR.2.2
      rw [hagree R hR φR hdiffR h0R hHR (Metric.mem_ball_self hR.1), h0R]
    · intro u hu
      have hlt : ‖u‖ < R₀ := mem_ball_zero_iff.mp hu
      obtain ⟨R, hR, hltR⟩ := exists_lt_of_lt_csSup hS_ne hlt
      obtain ⟨φR, hdiffR, h0R, hHR⟩ := hR.2.2
      have huR : u ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr hltR
      rw [hagree R hR φR hdiffR h0R hHR huR]
      exact hHR u huR
  by_cases hR₀_eq : R₀ = 1
  · rwa [hR₀_eq] at hR₀_mem
  · exfalso
    have hR₀_lt : R₀ < 1 := lt_of_le_of_ne hR₀_le hR₀_eq
    obtain ⟨φ₀, hφ₀_diff, hφ₀_0, hφ₀_H⟩ := hR₀_mem
    have hext : ∀ u₀ ∈ Metric.sphere (0 : ℂ) R₀,
        ∃ (δ : ℝ) (ψ : ℂ → ℂ), 0 < δ ∧ ball u₀ δ ⊆ ball (0 : ℂ) 1 ∧
          DifferentiableOn ℂ ψ (ball u₀ δ) ∧
          (∀ u ∈ ball u₀ δ, Hpoly n G u (ψ u) = 1) ∧
          EqOn φ₀ ψ (ball (0 : ℂ) R₀ ∩ ball u₀ δ) :=
      fun _ hu₀ => exists_boundary_extension hn hGm hGd hGcrit hR₀_pos hR₀_lt hφ₀_diff hφ₀_H hu₀
    choose δf ψf hδf_pos hδf_sub hψf_diff hψf_H hψf_agree using hext
    have hcov : Metric.sphere (0 : ℂ) R₀ ⊆ ⋃ u₀ : Metric.sphere (0 : ℂ) R₀,
        ball (u₀ : ℂ) (δf u₀ u₀.2) := by
      intro u hu
      exact Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (hδf_pos u hu)⟩
    obtain ⟨F, hF⟩ := (isCompact_sphere (0 : ℂ) R₀).elim_finite_subcover
      (fun u₀ : Metric.sphere (0 : ℂ) R₀ => ball (u₀ : ℂ) (δf u₀ u₀.2))
      (fun _ => isOpen_ball) hcov
    let U : Set ℂ := ball (0 : ℂ) R₀ ∪ ⋃ u₀ ∈ F, ball (u₀ : ℂ) (δf u₀ u₀.2)
    have hU_open : IsOpen U :=
      isOpen_ball.union (isOpen_biUnion fun _ _ => isOpen_ball)
    have hclosed_sub : closedBall (0 : ℂ) R₀ ⊆ U := by
      intro u hu
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hu) with hlt | heq
      · exact Or.inl (mem_ball_zero_iff.mpr hlt)
      · exact Or.inr (hF (by simpa [Metric.mem_sphere] using heq))
    have hpair : ∀ u₁ ∈ F, ∀ u₂ ∈ F,
        EqOn (ψf u₁ u₁.2) (ψf u₂ u₂.2)
          (ball (u₁ : ℂ) (δf u₁ u₁.2) ∩ ball (u₂ : ℂ) (δf u₂ u₂.2)) := by
      intro u₁ _ u₂ _ w hw
      have hne_inter : (ball (0 : ℂ) R₀ ∩ (ball (u₁ : ℂ) (δf u₁ u₁.2) ∩ ball (u₂ : ℂ) (δf u₂ u₂.2))).Nonempty := by
        by_cases hw_lt : ‖w‖ < R₀
        · exact ⟨w, mem_ball_zero_iff.mpr hw_lt, hw⟩
        · push Not at hw_lt
          have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le hR₀_pos hw_lt
          let w' : ℂ := ((R₀ / ‖w‖ : ℝ) : ℂ) * w
          have hw'_1 : w' ∈ ball (u₁ : ℂ) (δf u₁ u₁.2) := by
            rw [Metric.mem_ball, dist_eq_norm]
            exact lt_of_le_of_lt
              (norm_radialProj_sub_le hR₀_pos (by rw [← dist_zero_right]; exact Metric.mem_sphere.mp u₁.2) hw_lt)
              (by simpa [Metric.mem_ball, dist_eq_norm] using hw.1)
          have hw'_2 : w' ∈ ball (u₂ : ℂ) (δf u₂ u₂.2) := by
            rw [Metric.mem_ball, dist_eq_norm]
            exact lt_of_le_of_lt
              (norm_radialProj_sub_le hR₀_pos (by rw [← dist_zero_right]; exact Metric.mem_sphere.mp u₂.2) hw_lt)
              (by simpa [Metric.mem_ball, dist_eq_norm] using hw.2)
          have hcont : ContinuousAt (fun t : ℝ => (t : ℂ) * w') 1 :=
            (Complex.continuous_ofReal.mul continuous_const).continuousAt
          have h1 : ((1 : ℝ) : ℂ) * w' = w' := by simp
          have hev1 : ∀ᶠ (t : ℝ) in nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ)),
              (t : ℂ) * w' ∈ ball (u₁ : ℂ) (δf u₁ u₁.2) :=
            (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually
              (by rw [h1]; exact isOpen_ball.mem_nhds hw'_1)
          have hev2 : ∀ᶠ (t : ℝ) in nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ)),
              (t : ℂ) * w' ∈ ball (u₂ : ℂ) (δf u₂ u₂.2) :=
            (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually
              (by rw [h1]; exact isOpen_ball.mem_nhds hw'_2)
          have hev3 : ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ)), t ∈ Set.Ioo (0 : ℝ) 1 :=
            Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)
          have : (nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ))).NeBot := nhdsWithin_Iio_neBot le_rfl
          obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := ((hev1.and hev2).and hev3).exists
          refine ⟨(t : ℂ) * w', ?_, ht1, ht2⟩
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht3.1.le]
          have hw'_norm : ‖w'‖ = R₀ := by
            dsimp only [w']
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hR₀_pos.le hw_pos.le)]
            exact div_mul_cancel₀ R₀ hw_pos.ne'
          rw [hw'_norm]
          nlinarith [ht3.2]
      obtain ⟨w₀, hw₀_ball, hw₀_1, hw₀_2⟩ := hne_inter
      have heq₀ : ψf u₁ u₁.2 w₀ = ψf u₂ u₂.2 w₀ := by
        rw [← hψf_agree u₁ u₁.2 ⟨hw₀_ball, hw₀_1⟩, hψf_agree u₂ u₂.2 ⟨hw₀_ball, hw₀_2⟩]
      exact eqOn_of_Hpoly_eq_one hn hGm hGd hGcrit
        (isOpen_ball.inter isOpen_ball)
        ((convex_ball (u₁ : ℂ) (δf u₁ u₁.2)).inter (convex_ball (u₂ : ℂ) (δf u₂ u₂.2))).isPreconnected
        (Set.inter_subset_left.trans (hδf_sub u₁ u₁.2))
        ((hψf_diff u₁ u₁.2).continuousOn.mono Set.inter_subset_left)
        ((hψf_diff u₂ u₂.2).continuousOn.mono Set.inter_subset_right)
        (fun z hz => hψf_H u₁ u₁.2 z hz.1)
        (fun z hz => hψf_H u₂ u₂.2 z hz.2)
        ⟨hw₀_1, hw₀_2⟩ heq₀ hw
    let φ₁ : ℂ → ℂ := fun u =>
      if h : u ∈ ball (0 : ℂ) R₀ then φ₀ u
      else if h2 : ∃ u₀ ∈ F, u ∈ ball (u₀ : ℂ) (δf u₀ u₀.2) then
        let v := Classical.choose h2
        ψf (v : ℂ) v.2 u
      else 0
    have hφ₁_ball : EqOn φ₁ φ₀ (ball (0 : ℂ) R₀) := by
      intro u hu; dsimp only [φ₁]; rw [dif_pos hu]
    have hφ₁_patch : ∀ u₀ ∈ F, EqOn φ₁ (ψf u₀ u₀.2) (ball (u₀ : ℂ) (δf u₀ u₀.2)) := by
      intro u₀ hu₀ u hu
      dsimp only [φ₁]
      by_cases h0 : u ∈ ball (0 : ℂ) R₀
      · rw [dif_pos h0]
        exact hψf_agree u₀ u₀.2 ⟨h0, hu⟩
      · rw [dif_neg h0]
        have hex : ∃ v ∈ F, u ∈ ball (v : ℂ) (δf v v.2) := ⟨u₀, hu₀, hu⟩
        rw [dif_pos hex]
        exact hpair (Classical.choose hex) (Classical.choose_spec hex).1 u₀ hu₀
          ⟨(Classical.choose_spec hex).2, hu⟩
    have hφ₁_diff : DifferentiableOn ℂ φ₁ U := by
      intro u hu
      rcases hu with h0 | h1
      · have hda : DifferentiableAt ℂ φ₀ u := hφ₀_diff.differentiableAt (isOpen_ball.mem_nhds h0)
        exact (hda.congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds h0) fun w hw => hφ₁_ball hw)).differentiableWithinAt
      · simp only [Set.mem_iUnion] at h1
        obtain ⟨u₀, hu₀, hu⟩ := h1
        have hda : DifferentiableAt ℂ (ψf u₀ u₀.2) u :=
          (hψf_diff u₀ u₀.2).differentiableAt (isOpen_ball.mem_nhds hu)
        exact (hda.congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds hu)
            fun w hw => hφ₁_patch u₀ hu₀ hw)).differentiableWithinAt
    have hφ₁_H : ∀ u ∈ U, Hpoly n G u (φ₁ u) = 1 := by
      intro u hu
      rcases hu with h0 | h1
      · rw [hφ₁_ball h0]; exact hφ₀_H u h0
      · simp only [Set.mem_iUnion] at h1
        obtain ⟨u₀, hu₀, hu⟩ := h1
        rw [hφ₁_patch u₀ hu₀ hu]; exact hψf_H u₀ u₀.2 u hu
    obtain ⟨η, hη_pos, hη_sub⟩ :=
      (isCompact_closedBall (0 : ℂ) R₀).exists_thickening_subset_open hU_open hclosed_sub
    let R₁ : ℝ := min 1 (R₀ + η / 2)
    have hR₁_gt : R₀ < R₁ := lt_min hR₀_lt (by linarith)
    have hR₁_sub : ball (0 : ℂ) R₁ ⊆ U := by
      intro u hu
      have hu_lt : ‖u‖ < R₁ := mem_ball_zero_iff.mp hu
      by_cases hle : ‖u‖ ≤ R₀
      · exact hclosed_sub (mem_closedBall_zero_iff.mpr hle)
      · push Not at hle
        apply hη_sub
        rw [Metric.mem_thickening_iff]
        have hu_pos : 0 < ‖u‖ := lt_trans hR₀_pos hle
        refine ⟨((R₀ / ‖u‖ : ℝ) : ℂ) * u, ?_, ?_⟩
        · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (div_nonneg hR₀_pos.le hu_pos.le), div_mul_cancel₀ R₀ hu_pos.ne']
        · rw [dist_eq_norm]
          have heq : u - ((R₀ / ‖u‖ : ℝ) : ℂ) * u = (((1 - R₀ / ‖u‖ : ℝ)) : ℂ) * u := by
            push_cast; ring
          rw [heq, norm_mul, Complex.norm_real]
          have hpos1 : 0 < 1 - R₀ / ‖u‖ := by
            have : R₀ / ‖u‖ < 1 := (div_lt_one hu_pos).mpr hle
            linarith
          rw [Real.norm_of_nonneg hpos1.le]
          have hcalc : (1 - R₀ / ‖u‖) * ‖u‖ = ‖u‖ - R₀ := by field_simp [hu_pos.ne']
          rw [hcalc]
          have : R₁ ≤ R₀ + η / 2 := min_le_right _ _
          linarith
    have hR₁_mem : R₁ ∈ S :=
      ⟨lt_trans hR₀_pos hR₁_gt, min_le_left _ _, φ₁,
        hφ₁_diff.mono hR₁_sub,
        by rw [hφ₁_ball (Metric.mem_ball_self hR₀_pos), hφ₀_0],
        fun u hu => hφ₁_H u (hR₁_sub hu)⟩
    exact absurd (le_csSup hS_bdd hR₁_mem) (not_le.mpr hR₁_gt)

end InvertedPoly

section PowerSeriesAndSqrt

/-- Power series expansion on the open unit disk for any holomorphic function on ball 0 1. -/
lemma exists_power_series_on_unit_ball {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    ∃ c : ℕ → ℂ,
      c 0 = f 0 ∧
      c 1 = deriv f 0 ∧
      (∀ k : ℕ, c k = iteratedDeriv k f 0 / (k.factorial : ℂ)) ∧
      (∀ u ∈ ball (0 : ℂ) 1, Summable (fun k : ℕ => ‖c k‖ * ‖u‖ ^ k)) ∧
      (∀ u ∈ ball (0 : ℂ) 1, HasSum (fun k : ℕ => c k * u ^ k) (f u)) := by
  let R₀ : NNReal := ⟨1 / 2, by norm_num⟩
  have hR₀_pos : (0 : NNReal) < R₀ := by change (0 : ℝ) < 1 / 2; norm_num
  have hR₀_sub : closedBall (0 : ℂ) (R₀ : ℝ) ⊆ ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball (by change (1 / 2 : ℝ) < 1; norm_num)
  let p₀ : FormalMultilinearSeries ℂ ℂ ℂ := cauchyPowerSeries f 0 R₀
  have hp₀ : HasFPowerSeriesOnBall f p₀ 0 R₀ :=
    (hf.mono hR₀_sub).hasFPowerSeriesOnBall hR₀_pos
  let c : ℕ → ℂ := fun k => p₀ k (fun _ => 1)
  have hp₀_apply : ∀ k : ℕ, ∀ z : ℂ, p₀ k (fun _ => z) = c k * z ^ k := by
    intro k z
    have h1 : (fun _ : Fin k => z) = (fun _ : Fin k => z • (1 : ℂ)) := by ext; simp
    rw [h1, ContinuousMultilinearMap.map_smul_univ]
    simp [c, Finset.prod_const, mul_comm]
  have hhasSum_all : ∀ u ∈ ball (0 : ℂ) 1, HasSum (fun k : ℕ => c k * u ^ k) (f u) := by
    intro u hu
    have hu_lt : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
    let R : NNReal := ⟨(‖u‖ + 1) / 2, by positivity⟩
    have hR_pos : (0 : NNReal) < R := by
      change (0 : ℝ) < (‖u‖ + 1) / 2
      linarith [norm_nonneg u]
    have hR_lt1 : (R : ℝ) < 1 := by
      change (‖u‖ + 1) / 2 < 1
      linarith
    have hu_ltR : ‖u‖ < (R : ℝ) := by
      change ‖u‖ < (‖u‖ + 1) / 2
      linarith
    have hpR : HasFPowerSeriesOnBall f (cauchyPowerSeries f 0 R) 0 R :=
      (hf.mono (Metric.closedBall_subset_ball hR_lt1)).hasFPowerSeriesOnBall hR_pos
    have hp_eq : cauchyPowerSeries f 0 R = p₀ :=
      hpR.hasFPowerSeriesAt.eq_formalMultilinearSeries hp₀.hasFPowerSeriesAt
    rw [hp_eq] at hpR
    have hu_eball : u ∈ Metric.eball (0 : ℂ) (R : ENNReal) := by
      rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
      exact ENNReal.coe_lt_coe.mpr (by exact_mod_cast hu_ltR)
    have hs := hpR.hasSum hu_eball
    rw [zero_add] at hs
    simpa only [hp₀_apply] using hs
  have hc0 : c 0 = f 0 := by
    have hs := hhasSum_all 0 (Metric.mem_ball_self zero_lt_one)
    have h1 : HasSum (fun k : ℕ => c k * (0 : ℂ) ^ k) (c 0) := by
      rw [hasSum_iff_tendsto_nat_of_summable_norm]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with N hN
        rw [Finset.sum_eq_single 0]
        · simp
        · intro k _ hk; simp [zero_pow hk]
        · intro h; exact absurd (Finset.mem_range.mpr hN) h
      · refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
        simp only [Finset.mem_singleton] at hk
        simp [zero_pow hk]
    exact h1.unique hs
  have hc1 : c 1 = deriv f 0 := by
    have hda : HasDerivAt f (p₀ 1 (fun _ => 1)) 0 := hp₀.hasFPowerSeriesAt.hasDerivAt
    exact hda.deriv.symm
  have hsumm : ∀ u ∈ ball (0 : ℂ) 1, Summable (fun k : ℕ => ‖c k‖ * ‖u‖ ^ k) := by
    intro u hu
    have hu_lt : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
    let r : ℝ := (‖u‖ + 1) / 2
    have hr_pos : 0 < r := by dsimp only [r]; linarith [norm_nonneg u]
    have hr_lt1 : r < 1 := by dsimp only [r]; linarith
    have hu_ltr : ‖u‖ < r := by dsimp only [r]; linarith
    have hr_ball : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      exact hr_lt1
    have htend0 : Tendsto (fun k : ℕ => ‖c k * (r : ℂ) ^ k‖) atTop (nhds 0) := by
      simpa using ((hhasSum_all (r : ℂ) hr_ball).summable.tendsto_atTop_zero).norm
    have hbdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, ‖c k‖ * r ^ k ≤ B := by
      have hev : ∀ᶠ k in atTop, ‖c k * (r : ℂ) ^ k‖ ≤ 1 := by
        have := htend0.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
        filter_upwards [this] with k hk
        rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hk
        exact hk.le
      rw [Filter.eventually_atTop] at hev
      obtain ⟨K, hK⟩ := hev
      let B' := max 1 (∑ k ∈ Finset.range K, ‖c k‖ * r ^ k)
      refine ⟨B', le_trans zero_le_one (le_max_left _ _), fun k => ?_⟩
      by_cases hk : k < K
      · exact le_trans
          (Finset.single_le_sum (f := fun j => ‖c j‖ * r ^ j)
            (fun j _ => mul_nonneg (norm_nonneg (c j)) (pow_nonneg hr_pos.le j))
            (Finset.mem_range.mpr hk))
          (le_max_right _ _)
      · push Not at hk
        have h1 := hK k hk
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] at h1
        exact le_trans h1 (le_max_left _ _)
    obtain ⟨B, _, hB⟩ := hbdd
    have hgeom : Summable (fun k : ℕ => B * (‖u‖ / r) ^ k) :=
      (summable_geometric_of_lt_one (div_nonneg (norm_nonneg u) hr_pos.le)
        ((div_lt_one hr_pos).mpr hu_ltr)).mul_left B
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))
      (fun k => ?_) hgeom
    calc ‖c k‖ * ‖u‖ ^ k = (‖c k‖ * r ^ k) * (‖u‖ / r) ^ k := by
          rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hr_pos.ne']
      _ ≤ B * (‖u‖ / r) ^ k :=
          mul_le_mul_of_nonneg_right (hB k) (pow_nonneg (div_nonneg (norm_nonneg u) hr_pos.le) k)
  have hc_deriv : ∀ k : ℕ, c k = iteratedDeriv k f 0 / (k.factorial : ℂ) := by
    intro k
    have hfat := hp₀.factorial_smul (1 : ℂ) k
    have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [eq_div_iff hfac]
    have hmul : (k.factorial : ℂ) • p₀ k (fun _ => 1) = iteratedDeriv k f 0 := by
      simpa [nsmul_eq_mul, iteratedDeriv_eq_iteratedFDeriv] using hfat
    simpa [c, smul_eq_mul, mul_comm] using hmul
  exact ⟨c, hc0, hc1, hc_deriv, hsumm, hhasSum_all⟩

/-- Existence of a holomorphic square root g on ball 0 1 for a nonvanishing holomorphic ψ
with ψ 0 = 1 and deriv ψ 0 = 0. -/
lemma exists_holo_sqrt_on_unit_ball {ψ : ℂ → ℂ}
    (hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1))
    (hψ_ne : ∀ u ∈ ball (0 : ℂ) 1, ψ u ≠ 0)
    (hψ_0 : ψ 0 = 1) (hψ'_0 : deriv ψ 0 = 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
      g 0 = 1 ∧ deriv g 0 = 0 ∧ ∀ u ∈ ball (0 : ℂ) 1, g u ^ 2 = ψ u := by
  let q : ℂ → ℂ := fun u => deriv ψ u / ψ u
  have hq_diff : DifferentiableOn ℂ q (ball (0 : ℂ) 1) :=
    (hψ_diff.deriv isOpen_ball).div hψ_diff hψ_ne
  obtain ⟨c, _, _, _, hc_summ, hc_sum⟩ := exists_power_series_on_unit_ball hq_diff
  let L : ℂ → ℂ := fun u => ∑' k : ℕ, (c k / ((k + 1 : ℕ) : ℂ)) * u ^ (k + 1)
  have hL_0 : L 0 = 0 := by
    simp [L]
  have hL_deriv : ∀ u ∈ ball (0 : ℂ) 1, HasDerivAt L (q u) u := by
    intro u hu
    have hu_lt : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
    let r : ℝ := (‖u‖ + 1) / 2
    have hr_pos : 0 < r := by dsimp only [r]; linarith [norm_nonneg u]
    have hr_lt1 : r < 1 := by dsimp only [r]; linarith
    have hu_ballr : u ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff]; dsimp only [r]; linarith
    have hr_ball1 : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      exact hr_lt1
    have hsumm_r : Summable (fun k : ℕ => ‖c k‖ * r ^ k) := by
      simpa [Complex.norm_real, Real.norm_of_nonneg hr_pos.le] using hc_summ (r : ℂ) hr_ball1
    let SN : ℕ → ℂ → ℂ := fun N z => ∑ k ∈ Finset.range N, (c k / ((k + 1 : ℕ) : ℂ)) * z ^ (k + 1)
    let SN' : ℕ → ℂ → ℂ := fun N z => ∑ k ∈ Finset.range N, c k * z ^ k
    have hSN_deriv : ∀ N : ℕ, ∀ z ∈ ball (0 : ℂ) r, HasDerivAt (SN N) (SN' N z) z := by
      intro N z _
      have h1 := HasDerivAt.fun_sum (u := Finset.range N)
        (A := fun k w => (c k / ((k + 1 : ℕ) : ℂ)) * w ^ (k + 1))
        (A' := fun k => (c k / ((k + 1 : ℕ) : ℂ)) * (((k + 1 : ℕ) : ℂ) * z ^ k))
        (fun k _ => by
          simpa [Nat.add_sub_cancel] using (hasDerivAt_pow (k + 1) z).const_mul (c k / ((k + 1 : ℕ) : ℂ)))
      refine h1.congr_deriv ?_
      apply Finset.sum_congr rfl
      intro k _
      have hne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      field_simp [hne]
    have hSN'_unif : TendstoUniformlyOn SN' q atTop (ball (0 : ℂ) r) := by
      have h1 := tendstoUniformlyOn_tsum_nat hsumm_r (f := fun k z => c k * z ^ k)
        (s := ball (0 : ℂ) r) fun k z hz => by
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg z) (le_of_lt (mem_ball_zero_iff.mp hz)) k)
            (norm_nonneg _)
      refine h1.congr_right fun z hz => ?_
      exact (hc_sum z (Metric.ball_subset_ball hr_lt1.le hz)).tsum_eq
    have hSN_pt : ∀ z ∈ ball (0 : ℂ) r, Tendsto (fun N => SN N z) atTop (nhds (L z)) := by
      intro z hz
      have hsumm_z : Summable (fun k : ℕ => (c k / ((k + 1 : ℕ) : ℂ)) * z ^ (k + 1)) := by
        refine Summable.of_norm_bounded (g := fun k => ‖c k‖ * r ^ k) hsumm_r fun k => ?_
        rw [norm_mul, norm_div, norm_pow]
        have hden : (1 : ℝ) ≤ ‖((k + 1 : ℕ) : ℂ)‖ := by
          rw [Complex.norm_natCast]
          exact_mod_cast Nat.succ_pos k
        have hdiv_le : ‖c k‖ / ‖((k + 1 : ℕ) : ℂ)‖ ≤ ‖c k‖ :=
          div_le_self (norm_nonneg _) hden
        have hzp : ‖z‖ ^ (k + 1) ≤ r ^ k := by
          have hz_lt : ‖z‖ < r := mem_ball_zero_iff.mp hz
          calc ‖z‖ ^ (k + 1) = ‖z‖ ^ k * ‖z‖ := pow_succ _ _
            _ ≤ r ^ k * 1 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hz_lt.le k)
                (le_trans hz_lt.le hr_lt1.le) (norm_nonneg z) (pow_nonneg hr_pos.le k)
            _ = r ^ k := mul_one _
        exact mul_le_mul hdiv_le hzp (pow_nonneg (norm_nonneg z) _) (norm_nonneg _)
      exact hsumm_z.hasSum.tendsto_sum_nat
    exact hasDerivAt_of_tendstoLocallyUniformlyOn isOpen_ball hSN'_unif.tendstoLocallyUniformlyOn
      (Filter.Eventually.of_forall hSN_deriv) hSN_pt hu_ballr
  have hψ_exp : ∀ u ∈ ball (0 : ℂ) 1, ψ u = Complex.exp (L u) := by
    intro u hu
    let F : ℝ → ℂ := fun t => ψ ((t : ℂ) * u) * Complex.exp (-L ((t : ℂ) * u))
    have hF_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F 0 t := by
      intro t ht
      have htu : (t : ℂ) * u ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        have hu_lt : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
        calc t * ‖u‖ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg u)
          _ = ‖u‖ := one_mul _
          _ < 1 := hu_lt
      have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * u) u t := by
        simpa [one_mul] using Complex.ofRealCLM.hasDerivAt.mul_const u
      have hψ_da : HasDerivAt ψ (deriv ψ ((t : ℂ) * u)) ((t : ℂ) * u) :=
        hψ_diff.hasDerivAt (isOpen_ball.mem_nhds htu)
      have h1 : HasDerivAt (fun s : ℝ => ψ ((s : ℂ) * u)) (deriv ψ ((t : ℂ) * u) * u) t :=
        ((hψ_da.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin).congr_deriv (by simp [mul_comm])
      have hL_da : HasDerivAt L (q ((t : ℂ) * u)) ((t : ℂ) * u) := hL_deriv ((t : ℂ) * u) htu
      have hL_comp : HasDerivAt (fun s : ℝ => L ((s : ℂ) * u)) (q ((t : ℂ) * u) * u) t := by
        have h := (hL_da.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
        refine h.congr_deriv ?_
        simp
        ring
      have h2 : HasDerivAt (fun s : ℝ => Complex.exp (-L ((s : ℂ) * u)))
          (Complex.exp (-L ((t : ℂ) * u)) * (-(q ((t : ℂ) * u) * u))) t :=
        hL_comp.neg.cexp
      have h3 := h1.mul h2
      refine h3.congr_deriv ?_
      have hne := hψ_ne _ htu
      dsimp only [q]
      field_simp [hne]
      ring
    have hF_const : F 1 = F 0 :=
      (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
        (fun t ht => (hF_deriv t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have hd := (hF_deriv t ht).hasFDerivAt.hasFDerivWithinAt (s := Icc (0 : ℝ) 1)
          rw [hd.fderivWithin (uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1) t ht)]
          ext; simp)
        ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
    have hF1 : F 1 = ψ u * Complex.exp (-L u) := by simp [F]
    have hF0 : F 0 = 1 := by simp [F, hψ_0, hL_0]
    rw [hF1, hF0] at hF_const
    calc ψ u = ψ u * Complex.exp (-L u) * Complex.exp (L u) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = 1 * Complex.exp (L u) := by rw [hF_const]
      _ = Complex.exp (L u) := one_mul _
  let g : ℂ → ℂ := fun u => Complex.exp (L u / 2)
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro u hu
    have hda : HasDerivAt g (Complex.exp (L u / 2) * (q u / 2)) u :=
      ((hL_deriv u hu).div_const 2).cexp
    exact hda.differentiableAt.differentiableWithinAt
  · simp [g, hL_0]
  · have hda : HasDerivAt g (Complex.exp (L 0 / 2) * (q 0 / 2)) 0 :=
      ((hL_deriv 0 (Metric.mem_ball_self zero_lt_one)).div_const 2).cexp
    rw [hda.deriv]
    simp [q, hψ'_0]
  · intro u hu
    dsimp only [g]
    rw [sq, ← Complex.exp_add, add_halves, ← hψ_exp u hu]

end PowerSeriesAndSqrt

section FibreAverage

/-- Main exterior inverse expansion and fibre-average identity for any monic polynomial G of
degree n >= 2 whose critical values all lie in closedBall 0 1. -/
theorem exterior_fibre_average {n : ℕ} (hn : 2 ≤ n) {G : ℂ[X]}
    (hGm : G.Monic) (hGd : G.natDegree = n)
    (hGcrit : ∀ x : ℂ, G.derivative.IsRoot x → ‖G.eval x‖ ≤ 1) :
    let S : ℂ[X] → ℂ → ℝ := fun Q w =>
      ((Q - C w).roots.map (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum
    ∃ (φ g : ℂ → ℂ) (h : ℕ → ℂ),
      DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧ φ 0 = 1 ∧
      (∀ u ∈ ball (0 : ℂ) 1, u ≠ 0 → u ^ n * G.eval (φ u / u) = 1) ∧
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧ g 0 = 1 ∧
      (∀ u ∈ ball (0 : ℂ) 1, g u ^ 2 = φ u - u * deriv φ u) ∧
      h n = iteratedDeriv n g 0 / (n.factorial : ℂ) ∧
      (∀ r : ℝ, 1 < r → Summable (fun j : ℕ => ‖h (j + 2)‖ * r ^ (-(((j + 2 : ℕ) : ℝ))))) ∧
      ∀ ρ : ℝ, 1 < ρ → ∀ θ : ℝ,
        S G ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
          (ρ ^ (1 / (n : ℝ) - 1) / (n : ℝ)) *
            ∑ ν : Fin n,
              ‖(1 : ℂ) + ∑' j : ℕ,
                h (j + 2) *
                  ((ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
                  Complex.exp (-Complex.I *
                    ((((j + 2 : ℕ) : ℝ) * (θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) /
                      (n : ℝ) : ℝ) : ℂ))‖ ^ 2 := by
  intro S
  obtain ⟨φ, hφ_diff, hφ_0, hφ_H⟩ := exists_global_branch hn hGm hGd hGcrit
  let ψ : ℂ → ℂ := fun u => φ u - u * deriv φ u
  have hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) :=
    hφ_diff.sub (differentiableOn_id.mul (hφ_diff.deriv isOpen_ball))
  have hψ_0 : ψ 0 = 1 := by simp [ψ, hφ_0]
  have hψ'_0 : deriv ψ 0 = 0 := by
    have h1 : HasDerivAt φ (deriv φ 0) 0 := hφ_diff.hasDerivAt (isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
    have h2 : HasDerivAt (deriv φ) (deriv (deriv φ) 0) 0 :=
      (hφ_diff.deriv isOpen_ball).hasDerivAt (isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
    have h3 : HasDerivAt ψ (deriv φ 0 - (1 * deriv φ 0 + 0 * deriv (deriv φ) 0)) 0 :=
      h1.sub ((hasDerivAt_id (0 : ℂ)).mul h2)
    rw [h3.deriv]
    ring
  have hderiv_id : ∀ u ∈ ball (0 : ℂ) 1, u ≠ 0 →
      u ^ (n - 1) * G.derivative.eval (φ u / u) * ψ u = (n : ℂ) := by
    intro u hu hu0
    have hopen : IsOpen (ball (0 : ℂ) 1 \ {(0 : ℂ)}) := isOpen_ball.sdiff isClosed_singleton
    have hmem : u ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)} := ⟨hu, hu0⟩
    have hφ_da : HasDerivAt φ (deriv φ u) u := hφ_diff.hasDerivAt (isOpen_ball.mem_nhds hu)
    have hquot_da : HasDerivAt (fun w : ℂ => φ w / w) ((deriv φ u * u - φ u * 1) / u ^ 2) u :=
      hφ_da.div (hasDerivAt_id u) hu0
    have hG_da : HasDerivAt (fun w : ℂ => G.eval (φ w / w))
        (G.derivative.eval (φ u / u) * ((deriv φ u * u - φ u * 1) / u ^ 2)) u :=
      HasDerivAt.comp (h₂ := fun z : ℂ => G.eval z) (h := fun w : ℂ => φ w / w) u
        (G.hasDerivAt (φ u / u)) hquot_da
    have hprod_da : HasDerivAt (fun w : ℂ => w ^ n * G.eval (φ w / w))
        (((n : ℂ) * u ^ (n - 1)) * G.eval (φ u / u) +
          u ^ n * (G.derivative.eval (φ u / u) * ((deriv φ u * u - φ u * 1) / u ^ 2))) u :=
      (hasDerivAt_pow n u).mul hG_da
    have hconst_ev : (fun w : ℂ => w ^ n * G.eval (φ w / w)) =ᶠ[nhds u] (fun _ => (1 : ℂ)) := by
      filter_upwards [hopen.mem_nhds hmem] with w hw
      rw [← Hpoly_eq_mul_eval hGd hw.2, hφ_H w hw.1]
    have hzero_da : HasDerivAt (fun w : ℂ => w ^ n * G.eval (φ w / w)) 0 u :=
      (hasDerivAt_const u (1 : ℂ)).congr_of_eventuallyEq hconst_ev
    have heq0 := hprod_da.unique hzero_da
    have hGu : u ^ n * G.eval (φ u / u) = 1 := by
      rw [← Hpoly_eq_mul_eval hGd hu0, hφ_H u hu]
    have hpow_u : u ^ n = u * u ^ (n - 1) := by
      conv_lhs => rw [show n = 1 + (n - 1) by omega, pow_add, pow_one]
    have hmul_u := congr_arg (fun z => u * z) heq0
    simp only [mul_zero, mul_add] at hmul_u
    have hterm1 : u * ((n : ℂ) * u ^ (n - 1) * G.eval (φ u / u)) = (n : ℂ) := by
      calc u * ((n : ℂ) * u ^ (n - 1) * G.eval (φ u / u))
          = (n : ℂ) * ((u * u ^ (n - 1)) * G.eval (φ u / u)) := by ring
        _ = (n : ℂ) * (u ^ n * G.eval (φ u / u)) := by rw [← hpow_u]
        _ = (n : ℂ) * 1 := by rw [hGu]
        _ = (n : ℂ) := mul_one _
    have hterm2 : u * (u ^ n * (G.derivative.eval (φ u / u) * ((deriv φ u * u - φ u * 1) / u ^ 2))) =
        -(u ^ (n - 1) * G.derivative.eval (φ u / u) * ψ u) := by
      dsimp only [ψ]
      rw [hpow_u]
      field_simp [hu0]
      ring
    rw [hterm1, hterm2] at hmul_u
    linear_combination -hmul_u
  have hψ_ne : ∀ u ∈ ball (0 : ℂ) 1, ψ u ≠ 0 := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0; rw [hψ_0]; exact one_ne_zero
    · intro h0
      have h1 := hderiv_id u hu hu0
      rw [h0, mul_zero] at h1
      exact Nat.cast_ne_zero.mpr (by omega) h1.symm
  obtain ⟨g, hg_diff, hg_0, hg'_0, hg_sq⟩ :=
    exists_holo_sqrt_on_unit_ball hψ_diff hψ_ne hψ_0 hψ'_0
  obtain ⟨h, hh0, hh1, hh_deriv, hh_summ, hh_sum⟩ := exists_power_series_on_unit_ball hg_diff
  have hh0_eq : h 0 = 1 := hh0.trans hg_0
  have hh1_eq : h 1 = 0 := hh1.trans hg'_0
  have hsumm_r : ∀ r : ℝ, 1 < r →
      Summable (fun j : ℕ => ‖h (j + 2)‖ * r ^ (-(((j + 2 : ℕ) : ℝ)))) := by
    intro r hr
    have hr_pos : 0 < r := by linarith
    have hinv_ball : ((r⁻¹ : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
      exact inv_lt_one_of_one_lt₀ hr
    have hs := hh_summ ((r⁻¹ : ℝ) : ℂ) hinv_ball
    have hs_shift : Summable (fun j : ℕ => ‖h (j + 2)‖ * ‖((r⁻¹ : ℝ) : ℂ)‖ ^ (j + 2)) :=
      hs.comp_injective (fun a b hab => by omega)
    refine hs_shift.congr fun j => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
      Real.rpow_neg hr_pos.le, Real.rpow_natCast, inv_pow]
  have hg_expand : ∀ u ∈ ball (0 : ℂ) 1,
      g u = (1 : ℂ) + ∑' j : ℕ, h (j + 2) * u ^ (j + 2) := by
    intro u hu
    have hs := hh_sum u hu
    have hs2 : HasSum (fun j : ℕ => h (j + 2) * u ^ (j + 2))
        (g u - ∑ k ∈ Finset.range 2, h k * u ^ k) :=
      (hasSum_nat_add_iff' 2).mpr hs
    have hsum2 : ∑ k ∈ Finset.range 2, h k * u ^ k = 1 := by
      simp [Finset.sum_range_succ, hh0_eq, hh1_eq]
    rw [hsum2] at hs2
    have heq := hs2.tsum_eq
    linear_combination -heq
  refine ⟨φ, g, h, hφ_diff, hφ_0, fun u hu hu0 => by rw [← Hpoly_eq_mul_eval hGd hu0, hφ_H u hu], hg_diff, hg_0, hg_sq, hh_deriv n, hsumm_r, ?_⟩
  intro ρ hρ θ
  have hρ_pos : 0 < ρ := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let α : Fin n → ℝ := fun ν => (θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) / (n : ℝ)
  let e_neg : Fin n → ℂ := fun ν => Complex.exp (-Complex.I * (α ν : ℂ))
  let u_ray : ℝ → Fin n → ℂ := fun t ν => (t : ℂ) * e_neg ν
  let z_ray : ℝ → Fin n → ℂ := fun t ν => φ (u_ray t ν) / u_ray t ν
  have he_norm : ∀ ν : Fin n, ‖e_neg ν‖ = 1 := by
    intro ν
    dsimp only [e_neg]
    have : -Complex.I * (α ν : ℂ) = ((-(α ν) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have he_ne : ∀ ν : Fin n, e_neg ν ≠ 0 := fun ν => Complex.exp_ne_zero _
  have hu_in : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ ν : Fin n, u_ray t ν ∈ ball (0 : ℂ) 1 := by
    intro t ht ν
    rw [mem_ball_zero_iff]
    dsimp only [u_ray]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le, he_norm, mul_one]
    exact ht.2
  have hu_ne : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ ν : Fin n, u_ray t ν ≠ 0 := by
    intro t ht ν
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.1.ne') (he_ne ν)
  have he_pow : ∀ ν : Fin n, (e_neg ν) ^ n = Complex.exp (-Complex.I * (θ : ℂ)) := by
    intro ν
    dsimp only [e_neg, α]
    rw [← Complex.exp_nat_mul]
    have hexp : (n : ℂ) * (-Complex.I * (((θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) / (n : ℝ) : ℝ) : ℂ)) =
        -Complex.I * (θ : ℂ) + (-(ν : ℕ) : ℤ) * (2 * Real.pi * Complex.I) := by
      have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hn_c]
      ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hG_zray : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ ν : Fin n,
      G.eval (z_ray t ν) = (((t ^ n)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
    intro t ht ν
    have hH := hφ_H (u_ray t ν) (hu_in t ht ν)
    rw [Hpoly_eq_mul_eval hGd (hu_ne t ht ν)] at hH
    have hpow : (u_ray t ν) ^ n = ((t ^ n : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) := by
      dsimp only [u_ray]
      rw [mul_pow, he_pow ν]
      push_cast; rfl
    rw [hpow] at hH
    have h1 : G.eval (z_ray t ν) = (((t ^ n : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)))⁻¹ :=
      eq_inv_of_mul_eq_one_right hH
    rw [h1, mul_inv, ← Complex.exp_neg, neg_mul, neg_neg]
    push_cast; rfl
  have hz_inj : ∀ t ∈ Ioo (0 : ℝ) 1, Function.Injective (z_ray t) := by
    intro t₀ ht₀ ν μ h_eq
    by_contra hne_νμ
    let A : Set ℝ := {t ∈ Ioo (0 : ℝ) 1 | z_ray t ν = z_ray t μ}
    have hz_cont : ∀ i : Fin n, ContinuousOn (fun t : ℝ => z_ray t i) (Ioo 0 1) := by
      intro i
      have hu_cont : ContinuousOn (fun t : ℝ => u_ray t i) (Ioo 0 1) :=
        (Complex.continuous_ofReal.mul continuous_const).continuousOn
      have hφ_comp : ContinuousOn (fun t : ℝ => φ (u_ray t i)) (Ioo 0 1) :=
        hφ_diff.continuousOn.comp hu_cont (fun t ht => hu_in t ht i)
      exact hφ_comp.div hu_cont (fun t ht => hu_ne t ht i)
    have hA_open : IsOpen A := by
      rw [isOpen_iff_mem_nhds]
      intro t ht
      obtain ⟨ht_ioo, hzt_eq⟩ := ht
      set z₀ := z_ray t ν
      have hG'_ne : G.derivative.eval z₀ ≠ 0 := by
        intro hroot
        have hle := hGcrit z₀ hroot
        rw [hG_zray t ht_ioo ν] at hle
        have hnorm_rhs : ‖(((t ^ n)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = (t ^ n)⁻¹ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg ht_ioo.1.le n))]
          have : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := mul_comm _ _
          rw [this, Complex.norm_exp_ofReal_mul_I, mul_one]
        rw [hnorm_rhs] at hle
        have htn_lt : t ^ n < 1 := pow_lt_one₀ ht_ioo.1.le ht_ioo.2 (by omega)
        have htn_pos : 0 < t ^ n := pow_pos ht_ioo.1 n
        have : 1 < (t ^ n)⁻¹ := one_lt_inv₀ htn_pos |>.mpr htn_lt
        linarith
      have hG_fderiv : HasStrictFDerivAt (fun z : ℂ => G.eval z)
          ((mulCLE (G.derivative.eval z₀) hG'_ne : ℂ →L[ℂ] ℂ)) z₀ := by
        refine (G.hasStrictDerivAt z₀).hasStrictFDerivAt.congr_fderiv ?_
        apply ContinuousLinearMap.ext
        intro w
        simp [mulCLE, mul_comm]
      let eG := hG_fderiv.toOpenPartialHomeomorph (fun z : ℂ => G.eval z)
      have hz₀_src : z₀ ∈ eG.source := hG_fderiv.mem_toOpenPartialHomeomorph_source
      have hcont1 : ContinuousAt (fun s => z_ray s ν) t :=
        (hz_cont ν).continuousAt (isOpen_Ioo.mem_nhds ht_ioo)
      have hcont2 : ContinuousAt (fun s => z_ray s μ) t :=
        (hz_cont μ).continuousAt (isOpen_Ioo.mem_nhds ht_ioo)
      have hev1 : ∀ᶠ s in nhds t, z_ray s ν ∈ eG.source :=
        hcont1.eventually (eG.open_source.mem_nhds hz₀_src)
      have hev2 : ∀ᶠ s in nhds t, z_ray s μ ∈ eG.source := by
        have : z_ray t μ ∈ eG.source := by rwa [← hzt_eq]
        exact hcont2.eventually (eG.open_source.mem_nhds this)
      filter_upwards [isOpen_Ioo.mem_nhds ht_ioo, hev1, hev2] with s hs hs1 hs2
      refine ⟨hs, ?_⟩
      have hGe : eG (z_ray s ν) = eG (z_ray s μ) := by
        change G.eval (z_ray s ν) = G.eval (z_ray s μ)
        rw [hG_zray s hs ν, hG_zray s hs μ]
      exact eG.injOn hs1 hs2 hGe
    have hB_open : IsOpen (Ioo (0 : ℝ) 1 \ A) := by
      rw [isOpen_iff_mem_nhds]
      intro t ht
      obtain ⟨ht_ioo, htA⟩ := ht
      have hne : z_ray t ν ≠ z_ray t μ := fun h => htA ⟨ht_ioo, h⟩
      have hcont1 : ContinuousAt (fun s => z_ray s ν) t :=
        (hz_cont ν).continuousAt (isOpen_Ioo.mem_nhds ht_ioo)
      have hcont2 : ContinuousAt (fun s => z_ray s μ) t :=
        (hz_cont μ).continuousAt (isOpen_Ioo.mem_nhds ht_ioo)
      have hev : ∀ᶠ s in nhds t, z_ray s ν ≠ z_ray s μ :=
        ((hcont1.sub hcont2).eventually_ne (sub_ne_zero.mpr hne)).mono fun s hs => sub_ne_zero.mp hs
      filter_upwards [isOpen_Ioo.mem_nhds ht_ioo, hev] with s hs hsne
      exact ⟨hs, fun h => hsne h.2⟩
    have hA_all : ∀ t ∈ Ioo (0 : ℝ) 1, z_ray t ν = z_ray t μ := by
      intro t ht
      by_contra hne
      have h1 : (Ioo (0 : ℝ) 1 ∩ A).Nonempty := ⟨t₀, ht₀, ht₀, h_eq⟩
      have h2 : (Ioo (0 : ℝ) 1 ∩ (Ioo (0 : ℝ) 1 \ A)).Nonempty := ⟨t, ht, ht, fun h => hne h.2⟩
      have hsub : Ioo (0 : ℝ) 1 ⊆ A ∪ (Ioo (0 : ℝ) 1 \ A) := fun s hs => by
        by_cases h : s ∈ A
        · exact Or.inl h
        · exact Or.inr ⟨hs, h⟩
      obtain ⟨s, _, hsA, _, hsNA⟩ := isPreconnected_Ioo A (Ioo 0 1 \ A) hA_open hB_open hsub h1 h2
      exact hsNA hsA
    have htend : ∀ i : Fin n, Tendsto (fun t : ℝ => (t : ℂ) * z_ray t i)
        (nhdsWithin 0 (Ioi 0)) (nhds ((e_neg i)⁻¹)) := by
      intro i
      have hφ_cont0 : ContinuousAt φ 0 :=
        hφ_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
      have hu_tend0 : Tendsto (fun t : ℝ => u_ray t i) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        have h1 : Tendsto (fun t : ℝ => (t : ℂ)) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
          (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
        simpa [u_ray] using h1.mul_const (e_neg i)
      have hφ_tend : Tendsto (fun t : ℝ => φ (u_ray t i) * (e_neg i)⁻¹)
          (nhdsWithin 0 (Ioi 0)) (nhds (1 * (e_neg i)⁻¹)) := by
        rw [← hφ_0]
        exact (hφ_cont0.tendsto.comp hu_tend0).mul_const (e_neg i)⁻¹
      rw [one_mul] at hφ_tend
      refine hφ_tend.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      dsimp only [z_ray, u_ray]
      have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
      field_simp [ht_c, he_ne i]
    have : (nhdsWithin (0 : ℝ) (Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have heq_ev : (fun t : ℝ => (t : ℂ) * z_ray t ν) =ᶠ[nhdsWithin 0 (Ioi 0)]
        (fun t : ℝ => (t : ℂ) * z_ray t μ) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      rw [hA_all t ht]
    have hinv_eq : (e_neg ν)⁻¹ = (e_neg μ)⁻¹ :=
      tendsto_nhds_unique (htend ν) ((htend μ).congr' heq_ev.symm)
    have he_eq : e_neg ν = e_neg μ := inv_injective hinv_eq
    have hexp_eq : Complex.exp (-Complex.I * (α ν : ℂ) - (-Complex.I * (α μ : ℂ))) = 1 := by
      rw [Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)]
      exact he_eq
    rw [Complex.exp_eq_one_iff] at hexp_eq
    obtain ⟨k, hk⟩ := hexp_eq
    have him := congr_arg Complex.im hk
    simp only [Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
      mul_zero, zero_mul, sub_zero, add_zero, neg_zero, mul_one] at him
    have hdiff : ((μ : ℕ) : ℝ) - ((ν : ℕ) : ℝ) = (k : ℝ) * (n : ℝ) := by
      dsimp only [α] at him
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have h2pi_ne : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      have h1 : 2 * Real.pi * (((μ : ℕ) : ℝ) - ((ν : ℕ) : ℝ)) = 2 * Real.pi * ((k : ℝ) * (n : ℝ)) := by
        field_simp [hn_ne] at him
        linarith
      exact mul_left_cancel₀ h2pi_ne h1
    have hdiff_int : ((μ : ℕ) : ℤ) - ((ν : ℕ) : ℤ) = k * (n : ℤ) := by
      exact_mod_cast hdiff
    have hlt_n : |((μ : ℕ) : ℤ) - ((ν : ℕ) : ℤ)| < (n : ℤ) := by
      rw [abs_lt]
      omega
    rw [hdiff_int, abs_mul, abs_of_pos (by exact_mod_cast (by omega : 0 < n) : (0 : ℤ) < n)] at hlt_n
    have hk0 : k = 0 := by
      by_contra hk_ne
      have : 1 ≤ |k| := Int.one_le_abs hk_ne
      nlinarith
    rw [hk0, zero_mul] at hdiff_int
    have hval : (μ : ℕ) = (ν : ℕ) := by omega
    exact hne_νμ (Fin.ext hval.symm)
  let t : ℝ := ρ ^ (-(1 / (n : ℝ)))
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hρ_pos _
  have ht_lt1 : t < 1 := by
    dsimp only [t]
    rw [Real.rpow_neg hρ_pos.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hρ (by positivity))
  have ht_ioo : t ∈ Ioo (0 : ℝ) 1 := ⟨ht_pos, ht_lt1⟩
  have ht_pow_n : t ^ n = ρ⁻¹ := by
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le]
    have hexp : -(1 / (n : ℝ)) * (n : ℝ) = -1 := by field_simp [hn_pos.ne']
    rw [hexp, Real.rpow_neg_one]
  set w : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hz_eval : ∀ ν : Fin n, G.eval (z_ray t ν) = w := by
    intro ν
    rw [hG_zray t ht_ioo ν, ht_pow_n, inv_inv]
  let Q : ℂ[X] := G - C w
  have hQ_monic : Q.Monic := by
    have hlt : (C w).natDegree < G.natDegree := by rw [natDegree_C, hGd]; omega
    exact hGm.sub_of_left (Polynomial.degree_lt_degree hlt)
  have hQ_deg : Q.natDegree = n := by
    have hlt : (C w).natDegree < G.natDegree := by rw [natDegree_C, hGd]; omega
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hGd]
  have hQ_ne : Q ≠ 0 := hQ_monic.ne_zero
  have hQ_card : Q.roots.card = n := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hQ_deg]
  have hroots_eq : Q.roots = (Finset.univ.image (z_ray t)).val := by
    symm
    apply Multiset.eq_of_le_of_card_le
    · rw [Multiset.le_iff_subset (Finset.nodup _)]
      intro z hz
      rw [Finset.mem_val, Finset.mem_image] at hz
      obtain ⟨ν, _, rfl⟩ := hz
      rw [Polynomial.mem_roots hQ_ne, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C,
        hz_eval ν, sub_self]
    · rw [hQ_card, Finset.card_val, Finset.card_image_of_injective _ (hz_inj t ht_ioo),
        Finset.card_univ, Fintype.card_fin]
  dsimp only [S]
  change (Q.roots.map (fun z => (‖G.derivative.eval z‖)⁻¹)).sum = _
  rw [hroots_eq]
  have hsum_img : ((Finset.univ.image (z_ray t)).val.map (fun z => (‖G.derivative.eval z‖)⁻¹)).sum =
      ∑ ν : Fin n, (‖G.derivative.eval (z_ray t ν)‖)⁻¹ := by
    change ∑ z ∈ Finset.univ.image (z_ray t), (‖G.derivative.eval z‖)⁻¹ = _
    rw [Finset.sum_image (fun a _ b _ h => hz_inj t ht_ioo h)]
  rw [hsum_img, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ν _
  have hid := hderiv_id (u_ray t ν) (hu_in t ht_ioo ν) (hu_ne t ht_ioo ν)
  have hnorm_id := congr_arg norm hid
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast] at hnorm_id
  have hu_norm : ‖u_ray t ν‖ = t := by
    dsimp only [u_ray]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, he_norm ν, mul_one]
  rw [hu_norm] at hnorm_id
  have hψ_norm : ‖ψ (u_ray t ν)‖ = ‖g (u_ray t ν)‖ ^ 2 := by
    rw [← hg_sq (u_ray t ν) (hu_in t ht_ioo ν), norm_pow]
  rw [hψ_norm] at hnorm_id
  have hinv_eq : (‖G.derivative.eval (z_ray t ν)‖)⁻¹ = (t ^ (n - 1) / (n : ℝ)) * ‖g (u_ray t ν)‖ ^ 2 := by
    have hmul : ‖G.derivative.eval (z_ray t ν)‖ * ((t ^ (n - 1) / (n : ℝ)) * ‖g (u_ray t ν)‖ ^ 2) = 1 := by
      have : ‖G.derivative.eval (z_ray t ν)‖ * ((t ^ (n - 1) / (n : ℝ)) * ‖g (u_ray t ν)‖ ^ 2) =
          (t ^ (n - 1) * ‖G.derivative.eval (z_ray t ν)‖ * ‖g (u_ray t ν)‖ ^ 2) / (n : ℝ) := by ring
      rw [this, hnorm_id, div_self hn_pos.ne']
    exact (eq_inv_of_mul_eq_one_right hmul).symm
  rw [hinv_eq]
  have ht_pow_nm1 : t ^ (n - 1) = ρ ^ (1 / (n : ℝ) - 1) := by
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le]
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    field_simp [hn_pos.ne']
    ring
  rw [ht_pow_nm1]
  congr 1
  congr 1
  rw [hg_expand (u_ray t ν) (hu_in t ht_ioo ν)]
  congr 1
  congr 1
  apply tsum_congr
  intro j
  dsimp only [u_ray, e_neg, α]
  rw [mul_pow, ← Complex.exp_nat_mul]
  have ht_pow_j : ((t : ℂ) ^ (j + 2)) = ((ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) := by
    norm_cast
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le]
    congr 1
    ring
  rw [ht_pow_j, ← mul_assoc]
  congr 1
  congr 1
  push_cast
  ring

end FibreAverage


end Part2Exterior

end Erdos114H1Proof

theorem OMA.solution :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro n hn5 hn7 G hGm hGd hGcrit
  exact Erdos114H1Proof.Part2Exterior.exterior_fibre_average (by omega) hGm hGd hGcrit
