import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
import Mathlib

/-!
Proof of `OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1`:
Bounded-interval Crofton perturbation bound (`≤ 40 n τ`) given the circle-critical-value
universal length bound `H2`, via holomorphic Möbius continuation `(F_β, Φ_β)` on `‖β‖ < 1 / 3`
and Parseval/Cauchy-Schwarz on `u(β) = √(Φ_β')`.
-/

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
lemma contDiff1_remCoeffs {n : ℕ} (hn : 2 ≤ n) : ContDiff ℂ 1 (fun a : Fin (n - 1) → ℂ => remCoeffs a) :=
  (contDiff_remCoeffs hn).of_le (by norm_num)

end ODEAndGlobalExtension
end Erdos114MobiusH2

namespace CurvH3R1H2Helpers

open Polynomial Complex MeasureTheory Set Filter Real Metric
open scoped BigOperators Topology NNReal

section ComplexMobiusFamily

open Erdos114MobiusH2

noncomputable def mobiusValC (β : ℂ) (r : ℝ) (s : ℝ) : ℂ :=
  (r : ℂ) / (1 - (s : ℂ) * β * (r : ℂ))

lemma mobiusValC_denom_ne_zero {β : ℂ} (hβ : ‖β‖ ≤ 11 / 20)
    {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    1 - (s : ℂ) * β * (r : ℂ) ≠ 0 := by
  have hs_n : ‖(s : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hs.1]
    exact hs.2
  have hr_n : ‖(r : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact hr
  have hprod : ‖(s : ℂ) * β * (r : ℂ)‖ ≤ 11 / 20 := by
    rw [norm_mul, norm_mul]
    calc ‖(s : ℂ)‖ * ‖β‖ * ‖(r : ℂ)‖
        ≤ 1 * (11 / 20) * 1 := by gcongr
      _ = 11 / 20 := by ring
  intro h0
  have h1 : (1 : ℂ) = (s : ℂ) * β * (r : ℂ) := sub_eq_zero.mp h0
  have hn : ‖(1 : ℂ)‖ ≤ 11 / 20 := by rw [h1]; exact hprod
  norm_num at hn

lemma norm_mobiusValC_le {β : ℂ} (hβ : ‖β‖ ≤ 11 / 20)
    {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖mobiusValC β r s‖ ≤ (1 - ‖β‖)⁻¹ := by
  have hs_n : ‖(s : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hs.1]
    exact hs.2
  have hr_n : ‖(r : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact hr
  have hden_lo : 1 - ‖β‖ ≤ ‖1 - (s : ℂ) * β * (r : ℂ)‖ := by
    have hsub := norm_sub_norm_le (1 : ℂ) ((s : ℂ) * β * (r : ℂ))
    rw [norm_one] at hsub
    have hprod : ‖(s : ℂ) * β * (r : ℂ)‖ ≤ ‖β‖ := by
      rw [norm_mul, norm_mul]
      calc ‖(s : ℂ)‖ * ‖β‖ * ‖(r : ℂ)‖
          ≤ 1 * ‖β‖ * 1 := by gcongr
        _ = ‖β‖ := by ring
    linarith
  have hpos : 0 < 1 - ‖β‖ := by linarith
  dsimp only [mobiusValC]
  rw [norm_div]
  calc ‖(r : ℂ)‖ / ‖1 - (s : ℂ) * β * (r : ℂ)‖
      ≤ 1 / (1 - ‖β‖) := div_le_div₀ zero_le_one hr_n hpos hden_lo
    _ = (1 - ‖β‖)⁻¹ := one_div _

lemma hasDerivAt_mobiusValC {β : ℂ} (hβ : ‖β‖ ≤ 11 / 20)
    {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ => mobiusValC β r t) (β * (mobiusValC β r s) ^ 2) s := by
  have hden : 1 - (s : ℂ) * β * (r : ℂ) ≠ 0 := mobiusValC_denom_ne_zero hβ hr hs
  have hlin : HasDerivAt (fun t : ℝ => (1 : ℂ) - (t : ℂ) * β * (r : ℂ)) (-β * (r : ℂ)) s := by
    have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    have h1 := ((ht.mul_const β).mul_const (r : ℂ)).const_sub (1 : ℂ)
    exact h1.congr_deriv (by ring)
  have hdiv := (hasDerivAt_const s (r : ℂ)).div hlin hden
  exact hdiv.congr_deriv (by
    dsimp only [mobiusValC]
    field_simp [hden]
    ring)

noncomputable def critVFC (m : ℕ) (β : ℂ) (y : Fin m → ℂ) : Fin m → ℂ :=
  fun k => β * (critRHS m (monicPoly m y)).coeff k

lemma contDiff_critVFC (m : ℕ) (β : ℂ) : ContDiff ℂ 1 (critVFC m β) := by
  suffices h : ContDiff ℂ 2 (critVFC m β) from h.of_le one_le_two
  rw [contDiff_pi]
  intro k
  unfold critVFC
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

lemma hasDerivWithinAt_critPoly_of_complex_ode {n : ℕ} (hn : 2 ≤ n) (β : ℂ)
    {γ : ℝ → Fin (n - 1) → ℂ} {S : Set ℝ} {s : ℝ}
    (hγ : HasDerivWithinAt γ (β • remCoeffs (γ s)) S s) (k : ℕ) :
    HasDerivWithinAt (fun t => (critPoly (γ t)).coeff k)
      (β * (critRHS (n - 1) (critPoly (γ s))).coeff k) S s := by
  have hfd := ((differentiable_critPoly_coeff hn k (γ s)).hasFDerivAt).restrictScalars ℝ
  have hcomp := hfd.comp_hasDerivWithinAt s hγ
  have hval : (fderiv ℂ (fun x : Fin (n - 1) → ℂ => (critPoly x).coeff k) (γ s)).restrictScalars ℝ
      (β • remCoeffs (γ s)) =
      β * (critRHS (n - 1) (critPoly (γ s))).coeff k := by
    change fderiv ℂ (fun x : Fin (n - 1) → ℂ => (critPoly x).coeff k) (γ s)
      (β • remCoeffs (γ s)) = _
    rw [map_smul, smul_eq_mul, fderiv_critPoly_remCoeffs hn (γ s) k]
  simpa [Function.comp_def, hval] using hcomp

lemma critPoly_eq_mobius_of_complex_ode {n : ℕ} (hn : 2 ≤ n) {β : ℂ} (hβ : ‖β‖ ≤ 11 / 20)
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {α : ℝ → Fin (n - 1) → ℂ}
    (hα_cont : ContinuousOn α (Icc 0 b))
    (hα_ode : ∀ s ∈ Icc (0 : ℝ) b,
      HasDerivWithinAt α (β • remCoeffs (α s)) (Icc 0 b) s)
    {r : Fin (n - 1) → ℝ} (hr : ∀ j : Fin (n - 1), r j ∈ Icc (-1 : ℝ) 1)
    (hinit : critPoly (α 0) = ∏ j : Fin (n - 1), (X - C (mobiusValC β (r j) 0))) :
    ∀ s ∈ Icc (0 : ℝ) b, critPoly (α s) = ∏ j : Fin (n - 1), (X - C (mobiusValC β (r j) s)) := by
  let Mpoly : ℝ → ℂ[X] := fun s => ∏ j : Fin (n - 1), (X - C (mobiusValC β (r j) s))
  let cvec : ℝ → Fin (n - 1) → ℂ := fun s k => (critPoly (α s)).coeff k
  let mvec : ℝ → Fin (n - 1) → ℂ := fun s k => (Mpoly s).coeff k
  have hc_mon : ∀ s, (critPoly (α s)).Monic := fun s => Matrix.charpoly_monic _
  have hc_deg : ∀ s, (critPoly (α s)).natDegree = n - 1 := fun s => by
    rw [critPoly, critPolyOfPoly, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hm_mon : ∀ s, (Mpoly s).Monic := fun s =>
    monic_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)
  have hm_deg : ∀ s, (Mpoly s).natDegree = n - 1 := fun s => by
    dsimp only [Mpoly]
    rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)]
    simp [natDegree_X_sub_C]
  have hc_deriv_icc : ∀ s ∈ Icc (0 : ℝ) b,
      HasDerivWithinAt cvec (critVFC (n - 1) β (cvec s)) (Icc 0 b) s := by
    intro s hs
    rw [hasDerivWithinAt_pi]
    intro k
    have hk := hasDerivWithinAt_critPoly_of_complex_ode hn β (hα_ode s hs) k
    have hcp : monicPoly (n - 1) (cvec s) = critPoly (α s) :=
      monicPoly_of_monic (hc_mon s) (hc_deg s)
    refine hk.congr_deriv ?_
    simp only [critVFC, hcp]
  have hm_deriv : ∀ s ∈ Icc (0 : ℝ) b,
      HasDerivWithinAt mvec (critVFC (n - 1) β (mvec s)) (Icc 0 b) s := by
    intro s hs
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hb1⟩
    rw [hasDerivWithinAt_pi]
    intro k
    have h1 := hasDerivAt_prod_X_sub_C_of_sq Finset.univ (w := fun j => mobiusValC β (r j))
      (c := β) (s := s) (fun j _ => hasDerivAt_mobiusValC hβ (hr j) hs01) k
    have hmp : monicPoly (n - 1) (mvec s) = Mpoly s :=
      monicPoly_of_monic (hm_mon s) (hm_deg s)
    have hcm1 : (Mpoly s).coeff (n - 1 - 1) = -∑ j : Fin (n - 1), mobiusValC β (r j) s := by
      have := prod_X_sub_C_coeff_sub_one Finset.univ (fun j : Fin (n - 1) => mobiusValC β (r j) s)
        (by simp; omega)
      simpa [Mpoly] using this
    refine (h1.hasDerivWithinAt (s := Icc 0 b)).congr_deriv ?_
    simp only [critVFC, hmp, critRHS, Finset.card_univ, Fintype.card_fin, hcm1, map_neg,
      sub_neg_eq_add, Mpoly]
  have hc_cont : ContinuousOn cvec (Icc 0 b) :=
    fun s hs => (hc_deriv_icc s hs).continuousWithinAt
  have hm_cont : ContinuousOn mvec (Icc 0 b) :=
    fun s hs => (hm_deriv s hs).continuousWithinAt
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hc_cont
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hm_cont
  let B : ℝ := max (max B₁ B₂) 1
  obtain ⟨K, hK⟩ := lipschitzOnWith_closedBall_of_contDiff
    (contDiff_critVFC (n - 1) β) (0 : Fin (n - 1) → ℂ) B
  have hc_mem : ∀ t ∈ Ico (0 : ℝ) b, cvec t ∈ closedBall (0 : Fin (n - 1) → ℂ) B := fun t ht => by
    rw [mem_closedBall_zero_iff]
    exact le_trans (hB₁ t (Ico_subset_Icc_self ht)) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hm_mem : ∀ t ∈ Ico (0 : ℝ) b, mvec t ∈ closedBall (0 : Fin (n - 1) → ℂ) B := fun t ht => by
    rw [mem_closedBall_zero_iff]
    exact le_trans (hB₂ t (Ico_subset_Icc_self ht)) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hc_deriv : ∀ t ∈ Ico (0 : ℝ) b,
      HasDerivWithinAt cvec (critVFC (n - 1) β (cvec t)) (Ici t) t := by
    intro t ht
    have hnhds : Icc (0 : ℝ) b ∈ nhdsWithin t (Ici t) := by
      refine mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, ht.2, ?_⟩
      rintro u ⟨hu1, hu2⟩
      exact ⟨le_trans ht.1 hu2, le_of_lt hu1⟩
    exact (hc_deriv_icc t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin hnhds
  have hm_deriv_w : ∀ t ∈ Ico (0 : ℝ) b,
      HasDerivWithinAt mvec (critVFC (n - 1) β (mvec t)) (Ici t) t := by
    intro t ht
    have hnhds : Icc (0 : ℝ) b ∈ nhdsWithin t (Ici t) := by
      refine mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, ht.2, ?_⟩
      rintro u ⟨hu1, hu2⟩
      exact ⟨le_trans ht.1 hu2, le_of_lt hu1⟩
    exact (hm_deriv t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin hnhds
  have hinit_d : dist (cvec 0) (mvec 0) ≤ 0 := by
    have h0 : cvec 0 = mvec 0 := by
      ext k
      simp only [cvec, mvec, Mpoly, hinit]
    rw [h0, dist_self]
  have hdist := dist_le_of_trajectories_ODE_of_mem (v := fun _ y => critVFC (n - 1) β y)
    (s := fun _ => closedBall 0 B)
    (fun _ _ => hK) hc_cont hc_deriv hc_mem hm_cont hm_deriv_w hm_mem hinit_d
  intro s hs
  have hd0 : dist (cvec s) (mvec s) ≤ 0 := by simpa only [zero_mul] using hdist s hs
  have heq_vec : cvec s = mvec s := dist_le_zero.mp hd0
  change critPoly (α s) = Mpoly s
  rw [← monicPoly_of_monic (hc_mon s) (hc_deg s), ← monicPoly_of_monic (hm_mon s) (hm_deg s)]
  exact congr_arg (monicPoly (n - 1)) heq_vec

lemma F_critPoly_eq_mobius_roots {n : ℕ} (hn : 2 ≤ n) (F : ℂ[X])
    (hFm : F.Monic) (hFd : F.natDegree = n) (hFc : F.coeff (n - 1) = 0)
    (hFcv : ∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) :
    ∃ r : Fin (n - 1) → ℝ, (∀ j : Fin (n - 1), r j ∈ Icc (-1 : ℝ) 1) ∧
      ∀ β : ℂ, critPoly (coeffsOf n F) = ∏ j : Fin (n - 1), (X - C (mobiusValC β (r j) 0)) := by
  have hF_eq : polyOf (coeffsOf n F) = F := polyOf_coeffsOf hn hFm hFd hFc
  obtain ⟨cF, hcF⟩ := exists_roots_prod_of_monic
    (monic_monicDeriv hn hFm hFd) (natDegree_monicDeriv hn hFm hFd)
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
  refine ⟨r, hr_mem, fun β => ?_⟩
  have hcp := critPolyOfPoly_eq_prod hn (monic_polyOf hn (coeffsOf n F))
    (natDegree_polyOf hn (coeffsOf n F)) (by rwa [hF_eq])
  change critPolyOfPoly n (polyOf (coeffsOf n F)) = _
  rw [hcp]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [hF_eq, hFeq j]
  simp [mobiusValC]

lemma critVals_bound_of_critPoly_eq_mobius {n : ℕ} (hn : 2 ≤ n) {β : ℂ} (hβ : ‖β‖ ≤ 11 / 20)
    {a : Fin (n - 1) → ℂ} {r : Fin (n - 1) → ℝ} (hr : ∀ j, r j ∈ Icc (-1 : ℝ) 1)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hcp : critPoly a = ∏ j : Fin (n - 1), (X - C (mobiusValC β (r j) s))) :
    ∀ x : ℂ, (polyOf a).derivative.IsRoot x → ‖(polyOf a).eval x‖ ≤ (1 - ‖β‖)⁻¹ := by
  intro x hx
  have hm := monic_polyOf hn a
  have hd := natDegree_polyOf hn a
  obtain ⟨cA, hcA⟩ := exists_roots_prod_of_monic
    (monic_monicDeriv hn hm hd) (natDegree_monicDeriv hn hm hd)
  have hprod := critPolyOfPoly_eq_prod hn hm hd hcA
  have hmonDeriv_zero : (monicDeriv n (polyOf a)).eval x = 0 := by
    rw [monicDeriv, eval_mul, eval_C, hx, mul_zero]
  rw [hcA, eval_prod, Finset.prod_eq_zero_iff] at hmonDeriv_zero
  obtain ⟨j₀, _, hj₀⟩ := hmonDeriv_zero
  have hx_eq : x = cA j₀ := sub_eq_zero.mp (by simpa using hj₀)
  have hcrit_eval : (critPoly a).eval ((polyOf a).eval x) = 0 := by
    change (critPolyOfPoly n (polyOf a)).eval _ = 0
    rw [hprod, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hx_eq])
  rw [hcp, eval_prod, Finset.prod_eq_zero_iff] at hcrit_eval
  obtain ⟨k₀, _, hk₀⟩ := hcrit_eval
  have hev : (polyOf a).eval x = mobiusValC β (r k₀) s := sub_eq_zero.mp (by simpa using hk₀)
  rw [hev]
  exact norm_mobiusValC_le hβ (hr k₀) hs

lemma hasDerivWithinAt_patch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {vf : ℝ → E → E} {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b)
    (hfg : f m = g m)
    (hf : ∀ s ∈ Icc a m, HasDerivWithinAt f (vf s (f s)) (Icc a m) s)
    (hg : ∀ s ∈ Icc m b, HasDerivWithinAt g (vf s (g s)) (Icc m b) s) :
    let h := fun s => if s ≤ m then f s else g s
    ∀ s ∈ Icc a b, HasDerivWithinAt h (vf s (h s)) (Icc a b) s := by
  intro h s hs
  have hunion : Icc a b = Icc a m ∪ Icc m b := (Icc_union_Icc_eq_Icc ham hmb).symm
  have hleft_eq : EqOn h f (Icc a m) := fun t ht => if_pos ht.2
  have hright_eq : EqOn h g (Icc m b) := fun t ht => by
    by_cases htm : t ≤ m
    · have heq : t = m := le_antisymm htm ht.1
      subst heq; simp [h, hfg]
    · simp [h, htm]
  rcases lt_trichotomy s m with hsm | rfl | hms
  · have hm_mem : Icc a m ∈ 𝓝[Icc a b] s := by
      refine mem_nhdsWithin.mpr ⟨Iio m, isOpen_Iio, hsm, ?_⟩
      intro t ⟨ht1, ht2⟩
      exact ⟨ht2.1, le_of_lt ht1⟩
    have hf' := (hf s ⟨hs.1, hsm.le⟩).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun t ht => hleft_eq ht) (hleft_eq ⟨hs.1, hsm.le⟩)
    have hval1 : vf s (f s) = vf s (h s) := congrArg (vf s) (hleft_eq ⟨hs.1, hsm.le⟩).symm
    rw [hval1] at hf'
    exact hf'.mono_of_mem_nhdsWithin hm_mem
  · have hf' := (hf s ⟨ham, le_rfl⟩).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun t ht => hleft_eq ht) (hleft_eq ⟨ham, le_rfl⟩)
    have hg' := (hg s ⟨le_rfl, hmb⟩).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun t ht => hright_eq ht) (hright_eq ⟨le_rfl, hmb⟩)
    have hval1 : vf s (f s) = vf s (h s) := by simp [h]
    have hval2 : vf s (g s) = vf s (h s) := by simp [h, hfg]
    rw [hval1] at hf'; rw [hval2] at hg'
    rw [hunion]
    exact hf'.union hg'
  · have hm_mem : Icc m b ∈ 𝓝[Icc a b] s := by
      refine mem_nhdsWithin.mpr ⟨Ioi m, isOpen_Ioi, hms, ?_⟩
      intro t ⟨ht1, ht2⟩
      exact ⟨le_of_lt ht1, ht2.2⟩
    have hg' := (hg s ⟨hms.le, hs.2⟩).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun t ht => hright_eq ht) (hright_eq ⟨hms.le, hs.2⟩)
    have hval2 : vf s (g s) = vf s (h s) := congrArg (vf s) (hright_eq ⟨hms.le, hs.2⟩).symm
    rw [hval2] at hg'
    exact hg'.mono_of_mem_nhdsWithin hm_mem

lemma hasDerivWithinAt_singleton_any {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (v : E) (a : ℝ) :
    HasDerivWithinAt f v (Icc a a) a := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hemp : Icc a a \ {a} = ∅ := by ext x; simp
  simp [hemp]

lemma exists_global_ode_complex {n : ℕ} (hn : 2 ≤ n) (F : ℂ[X])
    (hFm : F.Monic) (hFd : F.natDegree = n) (hFc : F.coeff (n - 1) = 0)
    (hFcv : ∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) :
    ∃ R_coeff : ℝ, 0 < R_coeff ∧ ∀ β ∈ closedBall (0 : ℂ) (11 / 20),
      ∃ y : ℝ → Fin (n - 1) → ℂ,
        y 0 = coeffsOf n F ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ‖y s‖ ≤ R_coeff) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (β • remCoeffs (y s)) (Icc 0 1) s) := by
  obtain ⟨R_coeff, hR_pos, hR_bd⟩ := exists_coeff_bound_of_critVal_bound hn (M := (20 / 9 : ℝ)) (by norm_num)
  obtain ⟨r, hr_mem, hF_cp⟩ := F_critPoly_eq_mobius_roots hn F hFm hFd hFc hFcv
  have h0_mem : ‖coeffsOf n F‖ ≤ R_coeff := by
    apply hR_bd
    have hcp0 := hF_cp 0
    have h20 : (1 - ‖(0 : ℂ)‖)⁻¹ ≤ (20 / 9 : ℝ) := by norm_num
    intro x hx
    exact (critVals_bound_of_critPoly_eq_mobius hn (β := 0) (by norm_num) hr_mem
      (left_mem_Icc.mpr zero_le_one) hcp0 x hx).trans h20
  let R_box : ℝ := R_coeff + 1
  have hrem_cont : Continuous (remCoeffs (n := n)) :=
    (differentiable_remCoeffs hn).continuous
  obtain ⟨L_raw, hL_raw⟩ := (isCompact_closedBall (0 : Fin (n - 1) → ℂ) R_box).exists_bound_of_continuousOn
    hrem_cont.continuousOn
  obtain ⟨K_vf, hK_vf⟩ := lipschitzOnWith_closedBall_of_contDiff
    (contDiff1_remCoeffs hn) (0 : Fin (n - 1) → ℂ) R_box
  let L_vf : ℝ≥0 := ⟨max L_raw 1, by positivity⟩
  let N : ℕ := Nat.ceil (L_vf : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  have hN_ge : (L_vf : ℝ) ≤ N := le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_succ _)
  refine ⟨R_coeff, hR_pos, fun β hβ => ?_⟩
  rw [mem_closedBall_zero_iff] at hβ
  have hstep_claim : ∀ k : ℕ, k ≤ N →
      ∃ y : ℝ → Fin (n - 1) → ℂ,
        y 0 = coeffsOf n F ∧
        (∀ s ∈ Icc (0 : ℝ) ((k : ℝ) / (N : ℝ)), ‖y s‖ ≤ R_coeff) ∧
        (∀ s ∈ Icc (0 : ℝ) ((k : ℝ) / (N : ℝ)),
          HasDerivWithinAt y (β • remCoeffs (y s)) (Icc 0 ((k : ℝ) / (N : ℝ))) s) := by
    intro k hkN
    induction k with
    | zero =>
      refine ⟨fun _ => coeffsOf n F, rfl, fun _ _ => h0_mem, fun s hs => ?_⟩
      simp only [Nat.cast_zero, zero_div] at hs ⊢
      have hs0 : s = 0 := le_antisymm hs.2 hs.1
      subst hs0
      exact hasDerivWithinAt_singleton_any _ _ 0
    | succ k ih =>
      obtain ⟨y_prev, hy0, hy_bd, hy_ode⟩ := ih (Nat.le_of_succ_le hkN)
      let tmin : ℝ := (k : ℝ) / (N : ℝ)
      let tmax : ℝ := ((k + 1 : ℕ) : ℝ) / (N : ℝ)
      have ht_le : tmin ≤ tmax := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (Nat.cast_nonneg N)
      have ht0_mem : (0 : ℝ) ≤ tmin := div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N)
      have htmax_le1 : tmax ≤ 1 := by
        dsimp only [tmax]
        rw [div_le_one (by positivity)]
        exact_mod_cast hkN
      let t₀ : Icc tmin tmax := ⟨tmin, left_mem_Icc.mpr ht_le⟩
      let x₀ : Fin (n - 1) → ℂ := y_prev tmin
      have hx₀_bd : ‖x₀‖ ≤ R_coeff := hy_bd tmin ⟨ht0_mem, le_rfl⟩
      have hball_sub : closedBall x₀ ((1 : ℝ≥0) : ℝ) ⊆ closedBall (0 : Fin (n - 1) → ℂ) R_box := by
        intro z hz
        rw [mem_closedBall_iff_norm] at hz
        rw [mem_closedBall_zero_iff]
        calc ‖z‖ ≤ ‖z - x₀‖ + ‖x₀‖ := by simpa using norm_add_le (z - x₀) x₀
          _ ≤ 1 + R_coeff := add_le_add hz hx₀_bd
          _ = R_box := by dsimp [R_box]; ring
      let vf : ℝ → (Fin (n - 1) → ℂ) → (Fin (n - 1) → ℂ) := fun _ x => β • remCoeffs x
      have hPL : IsPicardLindelof vf t₀ x₀ 1 0 L_vf K_vf := {
        lipschitzOnWith := fun _ _ => by
          refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
          rw [dist_eq_norm, dist_eq_norm]
          dsimp only [vf]
          rw [← smul_sub, norm_smul]
          have hβ1 : ‖β‖ ≤ 1 := by linarith
          have hl := hK_vf.dist_le_mul x (hball_sub hx) y (hball_sub hy)
          rw [dist_eq_norm, dist_eq_norm] at hl
          calc ‖β‖ * ‖remCoeffs x - remCoeffs y‖
              ≤ 1 * ((K_vf : ℝ) * ‖x - y‖) := mul_le_mul hβ1 hl (norm_nonneg _) zero_le_one
            _ = (K_vf : ℝ) * ‖x - y‖ := one_mul _
        continuousOn := fun _ _ => continuousOn_const
        norm_le := fun _ _ x hx => by
          dsimp only [vf]
          rw [norm_smul]
          have hβ1 : ‖β‖ ≤ 1 := by linarith
          have hr1 : ‖remCoeffs x‖ ≤ L_raw := hL_raw x (hball_sub hx)
          calc ‖β‖ * ‖remCoeffs x‖ ≤ 1 * (L_vf : ℝ) :=
                mul_le_mul hβ1 (hr1.trans (le_max_left _ _)) (norm_nonneg _) zero_le_one
            _ = (L_vf : ℝ) := one_mul _
        mul_max_le := by
          have hsub : max (tmax - t₀) (t₀ - tmin) = 1 / (N : ℝ) := by
            dsimp only [t₀, tmin, tmax]
            have h1 : ((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
              push_cast; ring
            rw [h1, sub_self, max_eq_left (by positivity)]
          rw [hsub]
          have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
          calc (L_vf : ℝ) * (1 / (N : ℝ)) = (L_vf : ℝ) / (N : ℝ) := by ring
            _ ≤ 1 := (div_le_one hN0).mpr hN_ge
            _ = ((1 : ℝ≥0) : ℝ) - ((0 : ℝ≥0) : ℝ) := by norm_num
      }
      obtain ⟨α, hα0, hα_ode⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
      let y_new : ℝ → Fin (n - 1) → ℂ := fun s => if s ≤ tmin then y_prev s else α s
      have hy_patch := hasDerivWithinAt_patch ht0_mem ht_le (hα0.symm) hy_ode hα_ode
      have hy_cont : ContinuousOn y_new (Icc 0 tmax) := fun s hs => (hy_patch s hs).continuousWithinAt
      have hy_new0 : y_new 0 = coeffsOf n F := by
        dsimp only [y_new]
        rw [if_pos ht0_mem, hy0]
      have hcp_init : critPoly (y_new 0) = ∏ j : Fin (n - 1), (X - C (mobiusValC β (r j) 0)) := by
        rw [hy_new0]; exact hF_cp β
      have hcp_all := critPoly_eq_mobius_of_complex_ode hn hβ (le_trans ht0_mem ht_le) htmax_le1
        hy_cont hy_patch hr_mem hcp_init
      have hy_bd_new : ∀ s ∈ Icc (0 : ℝ) tmax, ‖y_new s‖ ≤ R_coeff := by
        intro s hs
        apply hR_bd
        have h1b : (1 - ‖β‖)⁻¹ ≤ (20 / 9 : ℝ) := by
          have hpos : (0 : ℝ) < 1 - ‖β‖ := by linarith
          rw [← one_div, one_div_le hpos (by norm_num)]
          linarith
        intro x hx
        exact (critVals_bound_of_critPoly_eq_mobius hn hβ hr_mem ⟨hs.1, hs.2.trans htmax_le1⟩
          (hcp_all s hs) x hx).trans h1b
      exact ⟨y_new, hy_new0, hy_bd_new, hy_patch⟩
  obtain ⟨y, hy0, hy_bd, hy_ode⟩ := hstep_claim N le_rfl
  have hNN : (N : ℝ) / (N : ℝ) = 1 := div_self (Nat.cast_ne_zero.mpr hN_pos.ne')
  rw [hNN] at hy_bd hy_ode
  exact ⟨y, hy0, hy_bd, hy_ode⟩

lemma ode_complex_eq_of_sol {n : ℕ} (hn : 2 ≤ n) {β : ℂ} (hβ : ‖β‖ ≤ 11 / 20)
    {y₁ y₂ : ℝ → Fin (n - 1) → ℂ}
    (h1_0 : y₁ 0 = y₂ 0)
    (h1_ode : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y₁ (β • remCoeffs (y₁ s)) (Icc 0 1) s)
    (h2_ode : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y₂ (β • remCoeffs (y₂ s)) (Icc 0 1) s) :
    ∀ s ∈ Icc (0 : ℝ) 1, y₁ s = y₂ s := by
  have hc1 : ContinuousOn y₁ (Icc 0 1) := fun s hs => (h1_ode s hs).continuousWithinAt
  have hc2 : ContinuousOn y₂ (Icc 0 1) := fun s hs => (h2_ode s hs).continuousWithinAt
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hc1
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hc2
  let B : ℝ := max (max B₁ B₂) 1
  obtain ⟨K, hK⟩ := lipschitzOnWith_closedBall_of_contDiff
    (contDiff1_remCoeffs hn) (0 : Fin (n - 1) → ℂ) B
  have hK' : LipschitzOnWith K (fun x => β • remCoeffs (n := n) x) (closedBall (0 : Fin (n - 1) → ℂ) B) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul]
    have hl := hK.dist_le_mul x hx y hy
    rw [dist_eq_norm, dist_eq_norm] at hl
    calc ‖β‖ * ‖remCoeffs x - remCoeffs y‖ ≤ 1 * ((K : ℝ) * ‖x - y‖) :=
          mul_le_mul (by linarith) hl (norm_nonneg _) zero_le_one
      _ = (K : ℝ) * ‖x - y‖ := one_mul _
  have hm1 : ∀ t ∈ Ico (0 : ℝ) 1, y₁ t ∈ closedBall (0 : Fin (n - 1) → ℂ) B := fun t ht => by
    rw [mem_closedBall_zero_iff]
    exact le_trans (hB₁ t (Ico_subset_Icc_self ht)) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hm2 : ∀ t ∈ Ico (0 : ℝ) 1, y₂ t ∈ closedBall (0 : Fin (n - 1) → ℂ) B := fun t ht => by
    rw [mem_closedBall_zero_iff]
    exact le_trans (hB₂ t (Ico_subset_Icc_self ht)) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hd1 : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt y₁ (β • remCoeffs (y₁ t)) (Ici t) t := by
    intro t ht
    have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝[Ici t] t := by
      refine mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, ht.2, ?_⟩
      rintro u ⟨hu1, hu2⟩; exact ⟨le_trans ht.1 hu2, le_of_lt hu1⟩
    exact (h1_ode t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin hnhds
  have hd2 : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt y₂ (β • remCoeffs (y₂ t)) (Ici t) t := by
    intro t ht
    have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝[Ici t] t := by
      refine mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, ht.2, ?_⟩
      rintro u ⟨hu1, hu2⟩; exact ⟨le_trans ht.1 hu2, le_of_lt hu1⟩
    exact (h2_ode t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin hnhds
  have hdist := dist_le_of_trajectories_ODE_of_mem (v := fun _ y => β • remCoeffs (n := n) y)
    (s := fun _ => closedBall (0 : Fin (n - 1) → ℂ) B)
    (fun _ _ => hK') hc1 hd1 hm1 hc2 hd2 hm2 (by rw [h1_0, dist_self])
  intro s hs
  exact dist_le_zero.mp (by simpa only [zero_mul] using hdist s hs)

lemma remCoeffs_hasDerivAt_linear_exists {n : ℕ} (hn : 2 ≤ n) (β : ℂ)
    {y : ℝ → Fin (n - 1) → ℂ} (hy_cont : ContinuousOn y (Icc 0 1)) :
    ∃ z : ℝ → Fin (n - 1) → ℂ,
      z 0 = 0 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt z
        (remCoeffs (y s) + β • (fderiv ℂ remCoeffs (y s) (z s))) (Icc 0 1) s) := by
  let L_op : ℝ → (Fin (n - 1) → ℂ) →L[ℂ] (Fin (n - 1) → ℂ) := fun s =>
    β • fderiv ℂ (remCoeffs (n := n)) (y s)
  let c₀ : ℝ → (Fin (n - 1) → ℂ) := fun s => remCoeffs (y s)
  have hrem_cd : ContDiff ℂ 2 (remCoeffs (n := n)) := contDiff_remCoeffs hn
  have hfderiv_cont : Continuous (fun x : Fin (n - 1) → ℂ => fderiv ℂ (remCoeffs (n := n)) x) :=
    hrem_cd.continuous_fderiv (by simp)
  have hL_cont : ContinuousOn (fun s => L_op s) (Icc 0 1) :=
    (continuousOn_const (c := β)).smul (hfderiv_cont.continuousOn.comp hy_cont (mapsTo_univ _ _))
  have hc₀_cont : ContinuousOn c₀ (Icc 0 1) :=
    (differentiable_remCoeffs hn).continuous.continuousOn.comp hy_cont (mapsTo_univ _ _)
  obtain ⟨K_op, hK_op⟩ := isCompact_Icc.exists_bound_of_continuousOn hL_cont
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₀_cont
  let Knn : ℝ≥0 := ⟨max K_op 1, by positivity⟩
  let vf : ℝ → (Fin (n - 1) → ℂ) → (Fin (n - 1) → ℂ) := fun s z => c₀ s + L_op s z
  let N : ℕ := 2 * Nat.ceil (Knn : ℝ) + 2
  have hN_pos : 0 < N := by positivity
  have hN_ge : 2 * (Knn : ℝ) ≤ N := by
    have h1 : (Knn : ℝ) ≤ Nat.ceil (Knn : ℝ) := Nat.le_ceil _
    have h2 : (2 : ℝ) * Nat.ceil (Knn : ℝ) ≤ N := by
      exact_mod_cast (by omega : 2 * Nat.ceil (Knn : ℝ) ≤ 2 * Nat.ceil (Knn : ℝ) + 2)
    linarith
  have hstep : ∀ k : ℕ, k ≤ N →
      ∃ z : ℝ → Fin (n - 1) → ℂ, z 0 = 0 ∧
        ∀ s ∈ Icc (0 : ℝ) ((k : ℝ) / (N : ℝ)),
          HasDerivWithinAt z (vf s (z s)) (Icc 0 ((k : ℝ) / (N : ℝ))) s := by
    intro k hkN
    induction k with
    | zero =>
      refine ⟨fun _ => 0, rfl, fun s hs => ?_⟩
      simp only [Nat.cast_zero, zero_div] at hs ⊢
      have hs0 : s = 0 := le_antisymm hs.2 hs.1
      subst hs0
      exact hasDerivWithinAt_singleton_any _ _ 0
    | succ k ih =>
      obtain ⟨z_prev, hz0, hz_ode⟩ := ih (Nat.le_of_succ_le hkN)
      let tmin : ℝ := (k : ℝ) / (N : ℝ)
      let tmax : ℝ := ((k + 1 : ℕ) : ℝ) / (N : ℝ)
      have ht_le : tmin ≤ tmax := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (Nat.cast_nonneg N)
      have ht0_mem : (0 : ℝ) ≤ tmin := div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N)
      have htmax_le1 : tmax ≤ 1 := by
        dsimp only [tmax]; rw [div_le_one (by positivity)]; exact_mod_cast hkN
      let t₀ : Icc tmin tmax := ⟨tmin, left_mem_Icc.mpr ht_le⟩
      let x₀ : Fin (n - 1) → ℂ := z_prev tmin
      let C₁ : ℝ := max C₀ 0 + (Knn : ℝ) * ‖x₀‖
      have hC₁_nn : 0 ≤ C₁ := by positivity
      let R_step : ℝ≥0 := ⟨max (2 * C₁ / (N : ℝ)) 1, by positivity⟩
      let M_step : ℝ≥0 := ⟨C₁ + (Knn : ℝ) * (R_step : ℝ), by positivity⟩
      have hPL : IsPicardLindelof vf t₀ x₀ R_step 0 M_step Knn := {
        lipschitzOnWith := fun s hs => by
          have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨le_trans ht0_mem hs.1, hs.2.trans htmax_le1⟩
          refine LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
          rw [dist_eq_norm, dist_eq_norm]
          dsimp only [vf]
          rw [add_sub_add_left_eq_sub, ← map_sub]
          exact (ContinuousLinearMap.le_opNorm (L_op s) (x - y)).trans
            (mul_le_mul_of_nonneg_right ((hK_op s hs01).trans (le_max_left _ _)) (norm_nonneg _))
        continuousOn := fun x _ => by
          have hsub : Icc tmin tmax ⊆ Icc (0 : ℝ) 1 := fun s hs => ⟨le_trans ht0_mem hs.1, hs.2.trans htmax_le1⟩
          refine (hc₀_cont.mono hsub).add ?_
          exact (hL_cont.mono hsub).clm_apply continuousOn_const
        norm_le := fun s hs x hx => by
          have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨le_trans ht0_mem hs.1, hs.2.trans htmax_le1⟩
          rw [mem_closedBall_iff_norm] at hx
          have hx_norm : ‖x‖ ≤ ‖x₀‖ + (R_step : ℝ) := by
            calc ‖x‖ = ‖(x - x₀) + x₀‖ := by ring_nf
              _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
              _ ≤ (R_step : ℝ) + ‖x₀‖ := add_le_add hx le_rfl
              _ = ‖x₀‖ + (R_step : ℝ) := by ring
          dsimp only [vf]
          calc ‖c₀ s + (L_op s) x‖ ≤ ‖c₀ s‖ + ‖(L_op s) x‖ := norm_add_le _ _
            _ ≤ C₀ + ‖L_op s‖ * ‖x‖ := add_le_add (hC₀ s hs01) (ContinuousLinearMap.le_opNorm _ _)
            _ ≤ max C₀ 0 + (Knn : ℝ) * (‖x₀‖ + (R_step : ℝ)) := by
                refine add_le_add (le_max_left _ _) ?_
                exact mul_le_mul ((hK_op s hs01).trans (le_max_left _ _)) hx_norm (norm_nonneg _) (by positivity)
            _ = (M_step : ℝ) := by
                change max C₀ 0 + (Knn : ℝ) * (‖x₀‖ + (R_step : ℝ)) = C₁ + (Knn : ℝ) * (R_step : ℝ)
                dsimp only [C₁]; ring
        mul_max_le := by
          have hsub : max (tmax - t₀) (t₀ - tmin) = 1 / (N : ℝ) := by
            dsimp only [t₀, tmin, tmax]
            have h1 : ((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by push_cast; ring
            rw [h1, sub_self, max_eq_left (by positivity)]
          rw [hsub]
          have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
          have h1 : C₁ * (1 / (N : ℝ)) ≤ (R_step : ℝ) / 2 := by
            have hle : 2 * C₁ / (N : ℝ) ≤ (R_step : ℝ) := le_max_left _ _
            linarith [show C₁ * (1 / (N : ℝ)) = (2 * C₁ / (N : ℝ)) / 2 by ring]
          have h2 : (Knn : ℝ) * (R_step : ℝ) * (1 / (N : ℝ)) ≤ (R_step : ℝ) / 2 := by
            have hKN : (Knn : ℝ) / (N : ℝ) ≤ 1 / 2 := by
              rw [div_le_div_iff₀ hN0 zero_lt_two]
              linarith
            calc (Knn : ℝ) * (R_step : ℝ) * (1 / (N : ℝ)) = ((Knn : ℝ) / (N : ℝ)) * (R_step : ℝ) := by ring
              _ ≤ (1 / 2) * (R_step : ℝ) := mul_le_mul_of_nonneg_right hKN (R_step.2)
              _ = (R_step : ℝ) / 2 := by ring
          calc (M_step : ℝ) * (1 / (N : ℝ))
              = C₁ * (1 / (N : ℝ)) + (Knn : ℝ) * (R_step : ℝ) * (1 / (N : ℝ)) := by
                  rw [show (M_step : ℝ) = C₁ + (Knn : ℝ) * (R_step : ℝ) from rfl]; ring
            _ ≤ (R_step : ℝ) / 2 + (R_step : ℝ) / 2 := add_le_add h1 h2
            _ = ((R_step : ℝ≥0) : ℝ) - ((0 : ℝ≥0) : ℝ) := by norm_num
      }
      obtain ⟨α, hα0, hα_ode⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
      let z_new : ℝ → Fin (n - 1) → ℂ := fun s => if s ≤ tmin then z_prev s else α s
      have hz_patch := hasDerivWithinAt_patch ht0_mem ht_le (hα0.symm) hz_ode hα_ode
      have hz_new0 : z_new 0 = 0 := by dsimp only [z_new]; rw [if_pos ht0_mem, hz0]
      exact ⟨z_new, hz_new0, hz_patch⟩
  obtain ⟨z, hz0, hz_ode⟩ := hstep N le_rfl
  have hNN : (N : ℝ) / (N : ℝ) = 1 := div_self (Nat.cast_ne_zero.mpr hN_pos.ne')
  rw [hNN] at hz_ode
  exact ⟨z, hz0, fun s hs => by
    have hd := hz_ode s hs
    simpa [vf, c₀, L_op] using hd⟩

lemma ode_complex_hasDerivAt_param {n : ℕ} (hn : 2 ≤ n) (F : ℂ[X])
    (hFm : F.Monic) (hFd : F.natDegree = n) (hFc : F.coeff (n - 1) = 0)
    (hFcv : ∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) :
    ∃ (R_coeff : ℝ), 0 < R_coeff ∧
      ∃ (a : ℂ → Fin (n - 1) → ℂ) (y_raw : ℂ → ℝ → Fin (n - 1) → ℂ) (r_cv : Fin (n - 1) → ℝ),
      (∀ j : Fin (n - 1), r_cv j ∈ Icc (-1 : ℝ) 1) ∧
      DifferentiableOn ℂ a (ball (0 : ℂ) (11 / 20)) ∧
      (∀ β ∈ closedBall (0 : ℂ) (11 / 20),
        critPoly (a β) = ∏ j : Fin (n - 1), (X - C (mobiusValC β (r_cv j) 1))) ∧
      (∀ β ∈ closedBall (0 : ℂ) (11 / 20), y_raw β 0 = coeffsOf n F) ∧
      (∀ β ∈ closedBall (0 : ℂ) (11 / 20), y_raw β 1 = a β) ∧
      (∀ β ∈ closedBall (0 : ℂ) (11 / 20), ∀ s ∈ Icc (0 : ℝ) 1, ‖y_raw β s‖ ≤ R_coeff) ∧
      (∀ β ∈ closedBall (0 : ℂ) (11 / 20), ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (y_raw β) (β • remCoeffs (y_raw β s)) (Icc 0 1) s) := by
  classical
  obtain ⟨R_coeff, hR_pos, hex⟩ := exists_global_ode_complex hn F hFm hFd hFc hFcv
  obtain ⟨r_cv, hr_mem, hF_cp⟩ := F_critPoly_eq_mobius_roots hn F hFm hFd hFc hFcv
  let y_raw : ℂ → ℝ → Fin (n - 1) → ℂ := fun β =>
    if h : β ∈ closedBall (0 : ℂ) (11 / 20) then (hex β h).choose else fun _ => coeffsOf n F
  have hy_prop : ∀ β (hβ : β ∈ closedBall (0 : ℂ) (11 / 20)),
      y_raw β 0 = coeffsOf n F ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ‖y_raw β s‖ ≤ R_coeff) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (y_raw β) (β • remCoeffs (y_raw β s)) (Icc 0 1) s) := by
    intro β hβ
    have hy_eq : y_raw β = (hex β hβ).choose := dif_pos hβ
    rw [hy_eq]
    exact (hex β hβ).choose_spec
  let a : ℂ → Fin (n - 1) → ℂ := fun β => y_raw β 1
  have h0_mem : (0 : ℂ) ∈ closedBall (0 : ℂ) (11 / 20) := by
    rw [mem_closedBall_zero_iff, norm_zero]; norm_num
  have ha0 : a 0 = coeffsOf n F := by
    have h1 := hy_prop 0 h0_mem
    have hconst_ode : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun _ : ℝ => coeffsOf n F) ((0 : ℂ) • remCoeffs (coeffsOf n F)) (Icc 0 1) s := by
      intro s _
      rw [zero_smul]
      exact hasDerivWithinAt_const s _ _
    have heq := ode_complex_eq_of_sol hn (by norm_num) (h1.1.trans rfl) h1.2.2 hconst_ode
    exact heq 1 (right_mem_Icc.mpr zero_le_one)
  have hcp_beta : ∀ β ∈ closedBall (0 : ℂ) (11 / 20),
      critPoly (a β) = ∏ j : Fin (n - 1), (X - C (mobiusValC β (r_cv j) 1)) := by
    intro β hβ
    have hβn : ‖β‖ ≤ 11 / 20 := by simpa [mem_closedBall_zero_iff] using hβ
    have hp := hy_prop β hβ
    have hcont : ContinuousOn (y_raw β) (Icc 0 1) := fun s hs => (hp.2.2 s hs).continuousWithinAt
    have hinit : critPoly (y_raw β 0) = ∏ j : Fin (n - 1), (X - C (mobiusValC β (r_cv j) 0)) := by
      rw [hp.1]; exact hF_cp β
    exact critPoly_eq_mobius_of_complex_ode hn hβn zero_le_one le_rfl hcont hp.2.2 hr_mem hinit 1
      (right_mem_Icc.mpr zero_le_one)
  have ha_P : ∀ τ : ℝ, ∀ P : ℝ → ℂ[X], 0 < τ → τ ≤ 1 / 1000 → P 0 = F →
      (∀ s ∈ Icc (0 : ℝ) 1, (P s).Monic ∧ (P s).natDegree = n ∧
        ∀ k : ℕ, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
          (Complex.I * (τ : ℂ) * ((P s) ^ 2 % derivative (P s)).coeff k) (Icc 0 1) s) →
      polyOf (a (Complex.I * (τ : ℂ))) = P 1 := by
    intro τ P hτ hτ1 hP0 hflow
    let β : ℂ := Complex.I * (τ : ℂ)
    have hβn : ‖β‖ ≤ 11 / 20 := by
      dsimp only [β]
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hτ.le]
      linarith
    have hβ : β ∈ closedBall (0 : ℂ) (11 / 20) := mem_closedBall_zero_iff.mpr hβn
    have hP_coeff : ∀ s ∈ Icc (0 : ℝ) 1, (P s).coeff (n - 1) = 0 := by
      have hderiv0 : ∀ s ∈ Icc (0 : ℝ) 1,
          HasFDerivWithinAt (fun t : ℝ => (P t).coeff (n - 1)) (0 : ℝ →L[ℝ] ℂ) (Icc 0 1) s := by
        intro s hs
        obtain ⟨hPm, hPd, hPd_flow⟩ := hflow s hs
        have hrem0 : ((P s) ^ 2 % derivative (P s)).coeff (n - 1) = 0 := by
          rw [Polynomial.mod_def, ← monicDeriv_eq_mul_inv_leadingCoeff hn hPm hPd]
          have hmon := monic_monicDeriv hn hPm hPd
          have hdeg := natDegree_monicDeriv hn hPm hPd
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
    let α : ℝ → Fin (n - 1) → ℂ := fun s => coeffsOf n (P s)
    have hpoly_eq : ∀ s ∈ Icc (0 : ℝ) 1, polyOf (α s) = P s := fun s hs =>
      polyOf_coeffsOf hn (hflow s hs).1 (hflow s hs).2.1 (hP_coeff s hs)
    have hα_ode : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt α (β • remCoeffs (α s)) (Icc 0 1) s := by
      intro s hs
      rw [hasDerivWithinAt_pi]
      intro k
      have hd := (hflow s hs).2.2 k
      refine hd.congr_deriv ?_
      change Complex.I * (τ : ℂ) * ((P s) ^ 2 % (P s).derivative).coeff k =
        (β • remCoeffs (α s)) k
      simp only [remCoeffs, hpoly_eq s hs, Pi.smul_apply, smul_eq_mul, β]
    have hα0 : y_raw β 0 = α 0 := by rw [(hy_prop β hβ).1]; simp [α, hP0]
    have heq := ode_complex_eq_of_sol hn hβn hα0 (hy_prop β hβ).2.2 hα_ode
    have ha_eq : a β = α 1 := heq 1 (right_mem_Icc.mpr zero_le_one)
    rw [ha_eq, hpoly_eq 1 (right_mem_Icc.mpr zero_le_one)]
  have hrem_cont : Continuous (remCoeffs (n := n)) := (differentiable_remCoeffs hn).continuous
  obtain ⟨L_rem, hL_rem⟩ := (isCompact_closedBall (0 : Fin (n - 1) → ℂ) R_coeff).exists_bound_of_continuousOn
    hrem_cont.continuousOn
  obtain ⟨K_rem, hK_rem⟩ := lipschitzOnWith_closedBall_of_contDiff
    (contDiff1_remCoeffs hn) (0 : Fin (n - 1) → ℂ) R_coeff
  have hfd_cont : Continuous (fun x : Fin (n - 1) → ℂ => fderiv ℂ (remCoeffs (n := n)) x) :=
    (contDiff_remCoeffs hn).continuous_fderiv (by simp)
  have hfd_cd1 : ContDiff ℂ 1 (fun x : Fin (n - 1) → ℂ => fderiv ℂ (remCoeffs (n := n)) x) := by
    have h2 : ContDiff ℂ (1 + 1) (remCoeffs (n := n)) := contDiff_remCoeffs hn
    exact h2.fderiv_right (by norm_num)
  obtain ⟨K_fd, hK_fd⟩ := lipschitzOnWith_closedBall_of_contDiff hfd_cd1 (0 : Fin (n - 1) → ℂ) R_coeff
  obtain ⟨M_fd, hM_fd⟩ := (isCompact_closedBall (0 : Fin (n - 1) → ℂ) R_coeff).exists_bound_of_continuousOn
    hfd_cont.continuousOn
  have hy_lip : ∀ β₁ ∈ closedBall (0 : ℂ) (11 / 20), ∀ β₂ ∈ closedBall (0 : ℂ) (11 / 20),
      ∀ s ∈ Icc (0 : ℝ) 1, ‖y_raw β₁ s - y_raw β₂ s‖ ≤
        gronwallBound 0 K_rem (max L_rem 0 * ‖β₁ - β₂‖) s := by
    intro β₁ hβ₁ β₂ hβ₂ s hs
    have hp1 := hy_prop β₁ hβ₁
    have hp2 := hy_prop β₂ hβ₂
    have hK' : LipschitzOnWith K_rem (fun x => β₁ • remCoeffs (n := n) x) (closedBall (0 : Fin (n - 1) → ℂ) R_coeff) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul]
      have hl := hK_rem.dist_le_mul x hx y hy
      rw [dist_eq_norm, dist_eq_norm] at hl
      have hβn : ‖β₁‖ ≤ 1 := by rw [mem_closedBall_zero_iff] at hβ₁; linarith
      calc ‖β₁‖ * ‖remCoeffs x - remCoeffs y‖ ≤ 1 * ((K_rem : ℝ) * ‖x - y‖) :=
            mul_le_mul hβn hl (norm_nonneg _) zero_le_one
        _ = (K_rem : ℝ) * ‖x - y‖ := one_mul _
    have hc1 : ContinuousOn (y_raw β₁) (Icc 0 1) := fun t ht => (hp1.2.2 t ht).continuousWithinAt
    have hc2 : ContinuousOn (y_raw β₂) (Icc 0 1) := fun t ht => (hp2.2.2 t ht).continuousWithinAt
    have hd1 : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt (y_raw β₁) (β₁ • remCoeffs (y_raw β₁ t)) (Ici t) t := by
      intro t ht
      have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝[Ici t] t := by
        refine mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, ht.2, ?_⟩
        rintro u ⟨hu1, hu2⟩; exact ⟨le_trans ht.1 hu2, le_of_lt hu1⟩
      exact (hp1.2.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin hnhds
    have hd2 : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt (y_raw β₂) (β₂ • remCoeffs (y_raw β₂ t)) (Ici t) t := by
      intro t ht
      have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝[Ici t] t := by
        refine mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, ht.2, ?_⟩
        rintro u ⟨hu1, hu2⟩; exact ⟨le_trans ht.1 hu2, le_of_lt hu1⟩
      exact (hp2.2.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin hnhds
    have hmem1 : ∀ t ∈ Ico (0 : ℝ) 1, y_raw β₁ t ∈ closedBall (0 : Fin (n - 1) → ℂ) R_coeff := fun t ht =>
      mem_closedBall_zero_iff.mpr (hp1.2.1 t (Ico_subset_Icc_self ht))
    have hmem2 : ∀ t ∈ Ico (0 : ℝ) 1, y_raw β₂ t ∈ closedBall (0 : Fin (n - 1) → ℂ) R_coeff := fun t ht =>
      mem_closedBall_zero_iff.mpr (hp2.2.1 t (Ico_subset_Icc_self ht))
    have hb2 : ∀ t ∈ Ico (0 : ℝ) 1,
        dist (β₂ • remCoeffs (y_raw β₂ t)) (β₁ • remCoeffs (y_raw β₂ t)) ≤ max L_rem 0 * ‖β₁ - β₂‖ := by
      intro t ht
      rw [dist_eq_norm, ← sub_smul, norm_smul, norm_sub_rev]
      have hle := hL_rem (y_raw β₂ t) (hmem2 t ht)
      calc ‖β₁ - β₂‖ * ‖remCoeffs (y_raw β₂ t)‖
          ≤ ‖β₁ - β₂‖ * max L_rem 0 := mul_le_mul_of_nonneg_left (hle.trans (le_max_left _ _)) (norm_nonneg _)
        _ = max L_rem 0 * ‖β₁ - β₂‖ := mul_comm _ _
    have hdist := dist_le_of_approx_trajectories_ODE_of_mem (v := fun _ x => β₁ • remCoeffs (n := n) x)
      (s := fun _ => closedBall (0 : Fin (n - 1) → ℂ) R_coeff) (fun _ _ => hK')
      hc1 hd1 (show ∀ t ∈ Ico (0 : ℝ) 1,
        dist (β₁ • remCoeffs (y_raw β₁ t)) (β₁ • remCoeffs (n := n) (y_raw β₁ t)) ≤ (0 : ℝ)
        from fun _ _ => by rw [dist_self]) hmem1
      hc2 hd2 hb2 hmem2 (by rw [hp1.1, hp2.1, dist_self])
    have hg_eq := hdist s hs
    rw [dist_eq_norm, sub_zero, zero_add] at hg_eq
    exact hg_eq
  have ha_diff : DifferentiableOn ℂ a (ball (0 : ℂ) (11 / 20)) := by
    intro β₀ hβ₀
    have hβ₀_cb : β₀ ∈ closedBall (0 : ℂ) (11 / 20) := ball_subset_closedBall hβ₀
    have hp0 := hy_prop β₀ hβ₀_cb
    have hc0 : ContinuousOn (y_raw β₀) (Icc 0 1) := fun s hs => (hp0.2.2 s hs).continuousWithinAt
    obtain ⟨z, hz0, hz_ode⟩ := remCoeffs_hasDerivAt_linear_exists hn β₀ hc0
    have hz_cont : ContinuousOn z (Icc 0 1) := fun s hs => (hz_ode s hs).continuousWithinAt
    let K_lin : ℝ≥0 := ⟨max M_fd 0, by positivity⟩
    let C_lip_val : ℝ := if (K_rem : ℝ) = 0 then max L_rem 0 else max L_rem 0 / (K_rem : ℝ) * (Real.exp (K_rem : ℝ) - 1)
    have hC_lip_nn : 0 ≤ C_lip_val := by
      dsimp only [C_lip_val]
      split_ifs with hK0
      · exact le_max_right _ _
      · have hpos : 0 < (K_rem : ℝ) := lt_of_le_of_ne K_rem.2 (Ne.symm hK0)
        have hexp : 0 ≤ Real.exp (K_rem : ℝ) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
        positivity
    have hy_lip_s : ∀ β ∈ ball (0 : ℂ) (11 / 20), ∀ s ∈ Icc (0 : ℝ) 1,
        ‖y_raw β s - y_raw β₀ s‖ ≤ C_lip_val * ‖β - β₀‖ := by
      intro β hβ s hs
      have h1 := hy_lip β (ball_subset_closedBall hβ) β₀ hβ₀_cb s hs
      by_cases hK0 : (K_rem : ℝ) = 0
      · simp only [gronwallBound_K0, hK0, zero_add, C_lip_val, ↓reduceIte] at h1 ⊢
        calc ‖y_raw β s - y_raw β₀ s‖ ≤ max L_rem 0 * ‖β - β₀‖ * s := h1
          _ ≤ max L_rem 0 * ‖β - β₀‖ * 1 := by gcongr; exact hs.2
          _ = max L_rem 0 * ‖β - β₀‖ := mul_one _
      · simp only [gronwallBound_of_K_ne_0 hK0, zero_mul, zero_add, C_lip_val, hK0, ↓reduceIte] at h1 ⊢
        have hpos : 0 < (K_rem : ℝ) := lt_of_le_of_ne K_rem.2 (Ne.symm hK0)
        have hexp : Real.exp ((K_rem : ℝ) * s) - 1 ≤ Real.exp (K_rem : ℝ) - 1 := by
          gcongr; nlinarith [hs.2]
        calc ‖y_raw β s - y_raw β₀ s‖
            ≤ max L_rem 0 * ‖β - β₀‖ / (K_rem : ℝ) * (Real.exp ((K_rem : ℝ) * s) - 1) := h1
          _ ≤ max L_rem 0 * ‖β - β₀‖ / (K_rem : ℝ) * (Real.exp (K_rem : ℝ) - 1) := by
              gcongr
          _ = max L_rem 0 / (K_rem : ℝ) * (Real.exp (K_rem : ℝ) - 1) * ‖β - β₀‖ := by ring
    let C_err : ℝ := (K_rem : ℝ) * C_lip_val + (K_fd : ℝ) * C_lip_val ^ 2
    let C_tot : ℝ := if (K_lin : ℝ) = 0 then C_err else C_err / (K_lin : ℝ) * (Real.exp (K_lin : ℝ) - 1)
    have hC_err_nn : 0 ≤ C_err := by positivity
    have hE_bd : ∀ β ∈ ball (0 : ℂ) (11 / 20),
        ‖a β - a β₀ - (β - β₀) • z 1‖ ≤ C_tot * ‖β - β₀‖ ^ 2 := by
      intro β hβ
      let h : ℂ := β - β₀
      let E : ℝ → Fin (n - 1) → ℂ := fun s => (y_raw β s - y_raw β₀ s) - h • z s
      have hpβ := hy_prop β (ball_subset_closedBall hβ)
      have hcβ : ContinuousOn (y_raw β) (Icc 0 1) := fun s hs => (hpβ.2.2 s hs).continuousWithinAt
      have hE_cont : ContinuousOn E (Icc 0 1) := (hcβ.sub hc0).sub ((continuousOn_const (c := h)).smul hz_cont)
      let v : ℝ → (Fin (n - 1) → ℂ) → (Fin (n - 1) → ℂ) :=
        fun s w => β₀ • fderiv ℂ (remCoeffs (n := n)) (y_raw β₀ s) w
      have hv_lip : ∀ t ∈ Ico (0 : ℝ) 1, LipschitzOnWith K_lin (v t) univ := by
        intro t ht
        refine LipschitzOnWith.of_dist_le_mul fun w₁ _ w₂ _ => ?_
        rw [dist_eq_norm, dist_eq_norm]
        dsimp only [v]
        rw [← smul_sub, norm_smul, ← map_sub]
        have hβ₀_n : ‖β₀‖ ≤ 1 := by rw [mem_closedBall_zero_iff] at hβ₀_cb; linarith
        have hfd_n : ‖fderiv ℂ (remCoeffs (n := n)) (y_raw β₀ t)‖ ≤ M_fd :=
          hM_fd _ (mem_closedBall_zero_iff.mpr (hp0.2.1 t (Ico_subset_Icc_self ht)))
        calc ‖β₀‖ * ‖fderiv ℂ (remCoeffs (n := n)) (y_raw β₀ t) (w₁ - w₂)‖
            ≤ 1 * (M_fd * ‖w₁ - w₂‖) := mul_le_mul hβ₀_n
              ((ContinuousLinearMap.le_opNorm (fderiv ℂ (remCoeffs (n := n)) (y_raw β₀ t)) (w₁ - w₂)).trans
                (mul_le_mul_of_nonneg_right hfd_n (norm_nonneg _)))
              (norm_nonneg _) zero_le_one
          _ ≤ (K_lin : ℝ) * ‖w₁ - w₂‖ := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      let E' : ℝ → Fin (n - 1) → ℂ := fun s =>
        (β • remCoeffs (y_raw β s) - β₀ • remCoeffs (y_raw β₀ s)) -
          h • (remCoeffs (y_raw β₀ s) + β₀ • fderiv ℂ (remCoeffs (n := n)) (y_raw β₀ s) (z s))
      have hE_deriv : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt E (E' t) (Ici t) t := by
        intro t ht
        have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝[Ici t] t := by
          refine mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, ht.2, ?_⟩
          rintro u ⟨hu1, hu2⟩; exact ⟨le_trans ht.1 hu2, le_of_lt hu1⟩
        have hd_b := (hpβ.2.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin hnhds
        have hd_0 := (hp0.2.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin hnhds
        have hd_z := (hz_ode t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin hnhds
        exact (hd_b.sub hd_0).sub (hd_z.const_smul h)
      have hE_err : ∀ t ∈ Ico (0 : ℝ) 1, dist (E' t) (v t (E t)) ≤ C_err * ‖h‖ ^ 2 := by
        intro t ht
        have ht1 : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
        have heq : E' t - v t (E t) =
            h • (remCoeffs (y_raw β t) - remCoeffs (y_raw β₀ t)) +
            β₀ • (remCoeffs (y_raw β t) - remCoeffs (y_raw β₀ t) -
              fderiv ℂ (remCoeffs (n := n)) (y_raw β₀ t) (y_raw β t - y_raw β₀ t)) := by
          dsimp only [E', v, E, h]
          ext k
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            ContinuousLinearMap.map_sub, ContinuousLinearMap.map_smul]
          ring
        rw [dist_eq_norm, heq]
        have hmem_b : y_raw β t ∈ closedBall (0 : Fin (n - 1) → ℂ) R_coeff :=
          mem_closedBall_zero_iff.mpr (hpβ.2.1 t ht1)
        have hmem_0 : y_raw β₀ t ∈ closedBall (0 : Fin (n - 1) → ℂ) R_coeff :=
          mem_closedBall_zero_iff.mpr (hp0.2.1 t ht1)
        have hlip_y := hy_lip_s β hβ t ht1
        have hT1 : ‖h • (remCoeffs (y_raw β t) - remCoeffs (y_raw β₀ t))‖ ≤
            (K_rem : ℝ) * C_lip_val * ‖h‖ ^ 2 := by
          rw [norm_smul]
          have hl := hK_rem.dist_le_mul (y_raw β t) hmem_b (y_raw β₀ t) hmem_0
          rw [dist_eq_norm, dist_eq_norm] at hl
          calc ‖h‖ * ‖remCoeffs (y_raw β t) - remCoeffs (y_raw β₀ t)‖
              ≤ ‖h‖ * ((K_rem : ℝ) * (C_lip_val * ‖h‖)) := by
                gcongr; exact hl.trans (mul_le_mul_of_nonneg_left hlip_y K_rem.2)
            _ = (K_rem : ℝ) * C_lip_val * ‖h‖ ^ 2 := by ring
        have hT2 : ‖β₀ • (remCoeffs (y_raw β t) - remCoeffs (y_raw β₀ t) -
            fderiv ℂ (remCoeffs (n := n)) (y_raw β₀ t) (y_raw β t - y_raw β₀ t))‖ ≤
            (K_fd : ℝ) * C_lip_val ^ 2 * ‖h‖ ^ 2 := by
          rw [norm_smul]
          let y₀ := y_raw β₀ t
          let y₁ := y_raw β t
          let seg := segment ℝ y₀ y₁
          have hseg_sub : seg ⊆ closedBall (0 : Fin (n - 1) → ℂ) R_coeff :=
            (convex_closedBall (0 : Fin (n - 1) → ℂ) R_coeff).segment_subset hmem_0 hmem_b
          let g_rem : (Fin (n - 1) → ℂ) → (Fin (n - 1) → ℂ) := fun x =>
            remCoeffs x - fderiv ℂ (remCoeffs (n := n)) y₀ x
          have hg_deriv : ∀ x ∈ seg, HasFDerivWithinAt g_rem
              ((fderiv ℂ (remCoeffs (n := n)) x - fderiv ℂ (remCoeffs (n := n)) y₀).restrictScalars ℝ) seg x := by
            intro x _
            have h1 := ((differentiable_remCoeffs hn x).hasFDerivAt.restrictScalars ℝ).sub
              ((fderiv ℂ (remCoeffs (n := n)) y₀).hasFDerivAt.restrictScalars ℝ)
            exact h1.hasFDerivWithinAt
          have hg_bd : ∀ x ∈ seg,
              ‖(fderiv ℂ (remCoeffs (n := n)) x - fderiv ℂ (remCoeffs (n := n)) y₀).restrictScalars ℝ‖ ≤
                (K_fd : ℝ) * ‖y₁ - y₀‖ := by
            intro x hx
            change ‖fderiv ℂ (remCoeffs (n := n)) x - fderiv ℂ (remCoeffs (n := n)) y₀‖ ≤ _
            have hl := hK_fd.dist_le_mul x (hseg_sub hx) y₀ hmem_0
            rw [dist_eq_norm, dist_eq_norm] at hl
            have hx_sub : ‖x - y₀‖ ≤ ‖y₁ - y₀‖ := by
              rcases hx with ⟨a, b, ha, hb, hab, rfl⟩
              have heq : (a • y₀ + b • y₁) - y₀ = b • (y₁ - y₀) := by
                conv_lhs => rhs; rw [← one_smul ℝ y₀, ← hab]
                simp only [add_smul, smul_sub]
                abel
              rw [heq, norm_smul, Real.norm_of_nonneg hb]
              exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
            exact hl.trans (mul_le_mul_of_nonneg_left hx_sub K_fd.2)
          have hmv := (convex_segment y₀ y₁).norm_image_sub_le_of_norm_hasFDerivWithin_le
            hg_deriv hg_bd (left_mem_segment ℝ y₀ y₁) (right_mem_segment ℝ y₀ y₁)
          have hgeq : g_rem y₁ - g_rem y₀ = remCoeffs y₁ - remCoeffs y₀ -
              fderiv ℂ (remCoeffs (n := n)) y₀ (y₁ - y₀) := by
            dsimp only [g_rem]
            rw [map_sub]
            abel
          rw [hgeq] at hmv
          have hβ₀_n : ‖β₀‖ ≤ 1 := by rw [mem_closedBall_zero_iff] at hβ₀_cb; linarith
          have hsq : ‖y₁ - y₀‖ * ‖y₁ - y₀‖ ≤ (C_lip_val * ‖h‖) ^ 2 := by
            rw [← sq]
            exact pow_le_pow_left₀ (norm_nonneg _) hlip_y 2
          calc ‖β₀‖ * ‖remCoeffs y₁ - remCoeffs y₀ - fderiv ℂ (remCoeffs (n := n)) y₀ (y₁ - y₀)‖
              ≤ 1 * ((K_fd : ℝ) * ‖y₁ - y₀‖ * ‖y₁ - y₀‖) := mul_le_mul hβ₀_n hmv (norm_nonneg _) zero_le_one
            _ ≤ (K_fd : ℝ) * (C_lip_val * ‖h‖) ^ 2 := by
                rw [one_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left hsq K_fd.2
            _ = (K_fd : ℝ) * C_lip_val ^ 2 * ‖h‖ ^ 2 := by ring
        exact (norm_add_le _ _).trans (by linarith [hT1, hT2])
      have hdist := dist_le_of_approx_trajectories_ODE_of_mem (v := v) (s := fun _ => univ)
        hv_lip hE_cont hE_deriv hE_err (fun _ _ => trivial)
        continuousOn_const (fun t _ => (hasDerivWithinAt_const t (Ici t) (0 : Fin (n - 1) → ℂ)))
        (fun t _ => by
          dsimp only [v]; rw [map_zero, smul_zero, dist_self])
        (fun _ _ => trivial)
        (by dsimp [E]; rw [hpβ.1, hp0.1, hz0, sub_self, smul_zero, sub_self, dist_zero_right, norm_zero])
      have h1 := hdist 1 (right_mem_Icc.mpr zero_le_one)
      dsimp only [E] at h1
      rw [dist_zero_right] at h1
      by_cases hK0 : (K_lin : ℝ) = 0
      · simp only [gronwallBound_K0, add_zero, sub_zero, hK0, zero_add, C_tot, ↓reduceIte] at h1 ⊢
        simpa [h] using h1
      · simp only [gronwallBound_of_K_ne_0 hK0, add_zero, sub_zero, zero_mul, zero_add, mul_one, C_tot, hK0, ↓reduceIte] at h1 ⊢
        calc ‖a β - a β₀ - h • z 1‖ ≤ C_err * ‖h‖ ^ 2 / (K_lin : ℝ) * (Real.exp (K_lin : ℝ) - 1) := h1
          _ = C_err / (K_lin : ℝ) * (Real.exp (K_lin : ℝ) - 1) * ‖h‖ ^ 2 := by ring
    have hhas : HasDerivAt a (z 1) β₀ := by
      rw [hasDerivAt_iff_isLittleO_nhds_zero]
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      rw [Metric.eventually_nhds_iff]
      let δ₀ : ℝ := 11 / 20 - ‖β₀‖
      let r_lim : ℝ := min δ₀ (c / (max C_tot 1))
      have hr_lim_pos : 0 < r_lim := lt_min (sub_pos.mpr (by simpa [mem_ball_zero_iff] using hβ₀))
        (div_pos hc (by positivity))
      refine ⟨r_lim, hr_lim_pos, fun {h} hh => ?_⟩
      rw [dist_zero_right] at hh
      have hmem : β₀ + h ∈ ball (0 : ℂ) (11 / 20) := by
        rw [mem_ball_zero_iff]
        calc ‖β₀ + h‖ ≤ ‖β₀‖ + ‖h‖ := norm_add_le _ _
          _ < ‖β₀‖ + (11 / 20 - ‖β₀‖) := add_lt_add_right (hh.trans_le (min_le_left _ _)) _
          _ = 11 / 20 := by ring
      have hbd := hE_bd (β₀ + h) hmem
      simp only [add_sub_cancel_left] at hbd
      have hC_le : C_tot * ‖h‖ ≤ c := by
        have h1 : ‖h‖ < c / max C_tot 1 := hh.trans_le (min_le_right _ _)
        have hm_pos : 0 < max C_tot 1 := by positivity
        have h2 : max C_tot 1 * ‖h‖ ≤ c := by
          rw [← le_div_iff₀' hm_pos]; exact h1.le
        calc C_tot * ‖h‖ ≤ max C_tot 1 * ‖h‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
          _ ≤ c := h2
      calc ‖a (β₀ + h) - a β₀ - h • z 1‖ ≤ C_tot * ‖h‖ ^ 2 := hbd
        _ = (C_tot * ‖h‖) * ‖h‖ := by ring
        _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hC_le (norm_nonneg _)
    exact hhas.differentiableAt.differentiableWithinAt
  exact ⟨R_coeff, hR_pos, a, y_raw, r_cv, hr_mem, ha_diff, hcp_beta,
    fun β hβ => (hy_prop β hβ).1, fun β _ => rfl,
    fun β hβ s hs => (hy_prop β hβ).2.1 s hs, fun β hβ s hs => (hy_prop β hβ).2.2 s hs⟩

end ComplexMobiusFamily

end CurvH3R1H2Helpers

namespace CurvH1H1Helpers

namespace Lemma4Core

open Polynomial MeasureTheory Filter Topology Set
open scoped ENNReal NNReal


end Lemma4Core
open Polynomial MeasureTheory Filter Topology Set Real Complex
open scoped BigOperators ENNReal NNReal Topology
namespace ElemIntHelpers

open MeasureTheory Set Filter Real
open scoped Topology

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
    ((MeasureTheory.integrableOn_const (C := (1 : ℝ)) (s := Ioo (f a) (f b)) (hs := measure_Ioo_lt_top.ne)).integrable_indicator measurableSet_Ioo)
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
    exact (diff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right (MeasureTheory.measure_singleton b))).symm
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

lemma integral_abs_rot_im_Ioo (z : ℂ) :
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

end ElemIntHelpers
section ExtendedHelpers
lemma roots_of_monic_eq_image {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hPm : P.Monic) (hPd : P.natDegree = n) {w : ℂ}
    {γ : Fin n → ℂ} (hinj : Function.Injective γ) (hev : ∀ j : Fin n, P.eval (γ j) = w)
    {z : ℂ} (hz : P.eval z = w) : ∃ j : Fin n, z = γ j := by
  let q := P - C w
  have hq_deg : q.natDegree = n := by rw [Polynomial.natDegree_sub_C, hPd]
  have hq_mon : q.Monic := hPm.sub_of_left <| Polynomial.degree_C_le.trans_lt <| by
    rw [Polynomial.degree_eq_natDegree hPm.ne_zero, hPd]; exact_mod_cast hn
  let S : Finset ℂ := Finset.univ.image γ
  have hS_card : S.card = n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hS_sub : S ⊆ q.roots.toFinset := by
    intro u hu
    rw [Finset.mem_image] at hu
    obtain ⟨j, _, rfl⟩ := hu
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_mon.ne_zero]
    simp [q, hev j]
  have hcard_le : q.roots.toFinset.card ≤ n := by
    calc q.roots.toFinset.card ≤ q.roots.card := Multiset.toFinset_card_le _
      _ ≤ q.natDegree := Polynomial.card_roots' q
      _ = n := hq_deg
  have hS_eq : S = q.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hS_sub (by linarith)
  have hz_mem : z ∈ q.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_mon.ne_zero]
    simp [q, hz]
  rw [← hS_eq, Finset.mem_image] at hz_mem
  obtain ⟨j, _, hjeq⟩ := hz_mem
  exact ⟨j, hjeq.symm⟩





open Polynomial Complex MeasureTheory Set Filter Real
open scoped BigOperators Topology

lemma integral_ncard_finite_zeros_Ioo {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc a b))
    (hf' : ∀ r ∈ Ioo a b, HasDerivAt f (f' r) r)
    (hcont' : ContinuousOn f' (Icc a b))
    (hfin_z : ({r ∈ Ioo a b | f' r = 0}).Finite) :
    Integrable (fun h : ℝ => (({r ∈ Ioo a b | f r = h}).ncard : ℝ)) ∧
      ∫ h : ℝ, (({r ∈ Ioo a b | f r = h}).ncard : ℝ) = ∫ r in Ioo a b, |f' r| ∧
      ∀ h : ℝ, {r ∈ Ioo a b | f r = h}.Finite := by
  obtain ⟨hint_ioc, heq_ioc, hfin_ioc⟩ :=
    ElemIntHelpers.integral_ncard_finite_zeros ({r ∈ Ioo a b | f' r = 0}).ncard hab hcont hf'
      hcont' hfin_z le_rfl
  have hae : (fun h : ℝ => (({r ∈ Ioo a b | f r = h}).ncard : ℝ)) =ᵐ[volume]
      fun h : ℝ => (({r ∈ Ioc a b | f r = h}).ncard : ℝ) := by
    have hsub : {h : ℝ | (({r ∈ Ioo a b | f r = h}).ncard : ℝ) ≠
        (({r ∈ Ioc a b | f r = h}).ncard : ℝ)} ⊆ {f b} := by
      intro h hne
      by_contra hnot
      have heq : {r ∈ Ioo a b | f r = h} = {r ∈ Ioc a b | f r = h} := by
        ext r; simp only [mem_setOf_eq, mem_Ioo, mem_Ioc]; constructor
        · rintro ⟨⟨h1, h2⟩, hfr⟩; exact ⟨⟨h1, h2.le⟩, hfr⟩
        · rintro ⟨⟨h1, h2⟩, hfr⟩
          refine ⟨⟨h1, lt_of_le_of_ne h2 ?_⟩, hfr⟩
          rintro rfl; exact hnot (Set.mem_singleton_iff.mpr hfr.symm)
      exact hne (by rw [heq])
    exact eventuallyEq_iff_exists_mem.mpr
      ⟨({f b} : Set ℝ)ᶜ, mem_ae_iff.mpr (by simp), fun h hh => by
        by_contra hne; exact hh (hsub hne)⟩
  refine ⟨hint_ioc.congr hae.symm, (integral_congr_ae hae).trans heq_ioc, fun h => ?_⟩
  exact (hfin_ioc h).subset fun r hr => ⟨⟨hr.1.1, hr.1.2.le⟩, hr.2⟩

end ExtendedHelpers
end CurvH1H1Helpers
namespace CurvH1H2Helpers

open Polynomial Complex MeasureTheory Set Filter Real
open scoped BigOperators

section SetsAndMobius

noncomputable def linePt (θ h x : ℝ) : ℂ :=
  Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)

def Rset : Set ℂ := {w | w.im = 0}

def Ib : Set ℂ := {w | w.im = 0 ∧ |w.re| ≤ 3}

def Jr : Set ℂ := {w | w.im = 0 ∧ 3 < |w.re|}

noncomputable def Mb (τ : ℝ) (w : ℂ) : ℂ := w / (1 - Complex.I * (τ : ℂ) * w)

def U_theta (n : ℕ) : Set ℝ :=
  {θ ∈ Ioo (0 : ℝ) Real.pi | Real.sin ((n : ℝ) * θ) ≠ 0}

lemma continuous_linePt : Continuous (fun p : (ℝ × ℝ) × ℝ => linePt p.1.1 p.1.2 p.2) := by
  dsimp [linePt]
  fun_prop

lemma linePt_norm_ge_abs_h (θ h x : ℝ) : |h| ≤ ‖linePt θ h x‖ := by
  have hexp : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have him : |((x : ℂ) + (h : ℂ) * Complex.I).im| = |h| := by simp
  calc |h| = |((x : ℂ) + (h : ℂ) * Complex.I).im| := him.symm
    _ ≤ ‖(x : ℂ) + (h : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
    _ = ‖Complex.exp ((θ : ℂ) * Complex.I)‖ * ‖(x : ℂ) + (h : ℂ) * Complex.I‖ := by rw [hexp, one_mul]
    _ = ‖linePt θ h x‖ := by rw [← norm_mul, linePt]

lemma U_theta_measurableSet (n : ℕ) : MeasurableSet (U_theta n) := by
  have hcont : Continuous (fun θ : ℝ => Real.sin ((n : ℝ) * θ)) := by fun_prop
  exact (isOpen_Ioo.inter ((isClosed_singleton.isOpen_compl).preimage hcont)).measurableSet

lemma ae_mem_U_theta {n : ℕ} (hn : 0 < n) :
    ∀ᵐ θ ∂(volume.restrict (Ioo (0 : ℝ) Real.pi)), θ ∈ U_theta n := by
  let Z : Set ℝ := Set.range (fun k : ℤ => (k : ℝ) * Real.pi / (n : ℝ))
  have hZ : Z.Countable := Set.countable_range _
  have haeZ : ∀ᵐ θ ∂(volume.restrict (Ioo (0 : ℝ) Real.pi)), θ ∉ Z :=
    hZ.ae_notMem (volume.restrict (Ioo (0 : ℝ) Real.pi))
  have haeIoo : ∀ᵐ θ ∂(volume.restrict (Ioo (0 : ℝ) Real.pi)), θ ∈ Ioo (0 : ℝ) Real.pi :=
    ae_restrict_mem measurableSet_Ioo
  refine (haeIoo.and haeZ).mono fun θ ⟨hθ_ioo, hθ_notZ⟩ => ?_
  refine ⟨hθ_ioo, fun hsin => hθ_notZ ?_⟩
  rw [Real.sin_eq_zero_iff] at hsin
  obtain ⟨k, hk⟩ := hsin
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨k, ?_⟩
  rw [div_eq_iff hn0]
  linarith [hk]

lemma one_sub_I_mul_tau_mul_ne_zero (τ : ℝ) {w : ℂ} (hw : w ∈ Rset) :
    1 - Complex.I * (τ : ℂ) * w ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  have him : w.im = 0 := hw
  simp [him] at hre

lemma Mb_injOn (τ : ℝ) : Set.InjOn (Mb τ) Rset := by
  intro w₁ hw₁ w₂ hw₂ h
  dsimp [Mb] at h
  rw [div_eq_div_iff (one_sub_I_mul_tau_mul_ne_zero τ hw₁)
    (one_sub_I_mul_tau_mul_ne_zero τ hw₂)] at h
  linear_combination h

lemma Rset_eq_union : Rset = Ib ∪ Jr := by
  ext w
  simp only [Rset, Ib, Jr, mem_setOf_eq, mem_union]
  constructor
  · intro him
    rcases le_or_gt |w.re| 3 with hle | hgt
    · exact Or.inl ⟨him, hle⟩
    · exact Or.inr ⟨him, hgt⟩
  · rintro (⟨him, _⟩ | ⟨him, _⟩) <;> exact him

lemma disjoint_Ib_Jr : Disjoint Ib Jr := by
  rw [Set.disjoint_left]
  intro w hw1 hw2
  exact not_lt_of_ge hw1.2 hw2.2

lemma Mb_image_Rset_eq_union (τ : ℝ) : Mb τ '' Rset = Mb τ '' Ib ∪ Mb τ '' Jr := by
  rw [Rset_eq_union, Set.image_union]

lemma disjoint_Mb_Ib_Jr (τ : ℝ) : Disjoint (Mb τ '' Ib) (Mb τ '' Jr) := by
  rw [Set.disjoint_left]
  rintro w ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, heq⟩
  have h1 : w₁ ∈ Rset := hw₁.1
  have h2 : w₂ ∈ Rset := hw₂.1
  have hweq : w₁ = w₂ := Mb_injOn τ h1 h2 heq.symm
  subst hweq
  exact not_lt_of_ge hw₁.2 hw₂.2

lemma mem_Mb_image_Rset_iff {τ : ℝ} (hτ : 0 < τ) (w : ℂ) :
    w ∈ Mb τ '' Rset ↔ w ≠ Complex.I / (τ : ℂ) ∧ w.im - τ * (w.re ^ 2 + w.im ^ 2) = 0 := by
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz_im : z.im = 0 := hz
    have hden := one_sub_I_mul_tau_mul_ne_zero τ hz
    refine ⟨?_, ?_⟩
    · intro hEq
      dsimp [Mb] at hEq
      rw [div_eq_div_iff hden hτc] at hEq
      have hI : Complex.I = 0 := by
        have hIsq : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
        have hEq' : z * (τ : ℂ) = Complex.I - (Complex.I * Complex.I) * (τ : ℂ) * z := by
          linear_combination hEq
        rw [hIsq] at hEq'
        linear_combination -hEq'
      exact Complex.I_ne_zero hI
    · set r : ℝ := z.re
      have hz_eq : z = (r : ℂ) := Complex.ext rfl hz_im
      set d : ℝ := 1 + τ ^ 2 * r ^ 2
      have hd_pos : 0 < d := by positivity
      have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
      have hmul : (1 - Complex.I * (τ : ℂ) * (r : ℂ)) * (1 + Complex.I * (τ : ℂ) * (r : ℂ)) =
          (d : ℂ) := by
        dsimp [d]
        push_cast
        linear_combination (norm := skip) (-(τ : ℂ) ^ 2 * (r : ℂ) ^ 2) * Complex.I_sq
        ring
      have hwd : Mb τ z * (d : ℂ) = (r : ℂ) + Complex.I * ((τ * r ^ 2 : ℝ) : ℂ) := by
        dsimp [Mb]
        rw [hz_eq]
        have hden' : 1 - Complex.I * (τ : ℂ) * (r : ℂ) ≠ 0 := hz_eq ▸ hden
        calc
          (r : ℂ) / (1 - Complex.I * (τ : ℂ) * (r : ℂ)) * (d : ℂ)
              = (r : ℂ) / (1 - Complex.I * (τ : ℂ) * (r : ℂ)) *
                  ((1 - Complex.I * (τ : ℂ) * (r : ℂ)) * (1 + Complex.I * (τ : ℂ) * (r : ℂ))) := by
                rw [hmul]
          _ = (r : ℂ) * (1 + Complex.I * (τ : ℂ) * (r : ℂ)) := by
                rw [← mul_assoc, div_mul_cancel₀ _ hden']
          _ = (r : ℂ) + Complex.I * ((τ * r ^ 2 : ℝ) : ℂ) := by push_cast; ring
      have hre := congrArg Complex.re hwd
      have him := congrArg Complex.im hwd
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.add_re, Complex.I_re, zero_mul, add_zero] at hre
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
        Complex.add_im, Complex.I_im, one_mul, zero_add] at him
      have hpoly : d ^ 2 * ((Mb τ z).im - τ * ((Mb τ z).re ^ 2 + (Mb τ z).im ^ 2)) = 0 := by
        calc
          d ^ 2 * ((Mb τ z).im - τ * ((Mb τ z).re ^ 2 + (Mb τ z).im ^ 2))
              = d * ((Mb τ z).im * d) - τ * (((Mb τ z).re * d) ^ 2 + ((Mb τ z).im * d) ^ 2) := by
                ring
          _ = d * (τ * r ^ 2) - τ * (r ^ 2 + (τ * r ^ 2) ^ 2) := by rw [hre, him]
          _ = (1 + τ ^ 2 * r ^ 2) * (τ * r ^ 2) - τ * (r ^ 2 + (τ * r ^ 2) ^ 2) := by dsimp [d]
          _ = 0 := by ring
      exact (mul_eq_zero.mp hpoly).resolve_left (pow_ne_zero 2 (hd_ne_zero_of_pos hd_pos))
  · rintro ⟨hne, heq⟩
    have hden : 1 + Complex.I * (τ : ℂ) * w ≠ 0 := by
      intro h0
      apply hne
      have hIτ : Complex.I * (τ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hτc
      apply mul_left_cancel₀ hIτ
      calc
        Complex.I * (τ : ℂ) * w = -1 := by linear_combination h0
        _ = Complex.I * Complex.I := by rw [← Complex.I_sq]; ring
        _ = Complex.I * (τ : ℂ) * (Complex.I / (τ : ℂ)) := by
              rw [mul_assoc, mul_div_cancel₀ _ hτc]
    let den : ℂ := 1 + Complex.I * (τ : ℂ) * w
    let z : ℂ := w / den
    have hns : 0 < Complex.normSq den := Complex.normSq_pos.mpr hden
    have hmul_conj : z * (Complex.normSq den : ℂ) = w * starRingEnd ℂ den := by
      dsimp [z]
      rw [div_mul_eq_mul_div, ← Complex.mul_conj den, mul_comm den _, ← mul_assoc,
        mul_div_cancel_right₀ _ (show den ≠ 0 from hden)]
    have him_eq : z.im * Complex.normSq den = 0 := by
      have h1 := congrArg Complex.im hmul_conj
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero,
        Complex.conj_re, Complex.conj_im, den, Complex.add_re, Complex.one_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        one_mul, Complex.add_im, Complex.one_im, zero_add] at h1
      nlinarith [heq]
    have hz : z ∈ Rset := by
      dsimp [Rset]
      exact (mul_eq_zero.mp him_eq).resolve_right hns.ne'
    refine ⟨z, hz, ?_⟩
    dsimp [Mb]
    have h1z : 1 - Complex.I * (τ : ℂ) * z ≠ 0 := one_sub_I_mul_tau_mul_ne_zero τ hz
    have hden_eq : 1 - Complex.I * (τ : ℂ) * z = 1 / den := by
      dsimp [z, den]
      have hden' : 1 + Complex.I * (τ : ℂ) * w ≠ 0 := hden
      field_simp [hden']
      ring
    rw [hden_eq, div_div_eq_mul_div, div_one]
    dsimp [z]
    rw [div_mul_cancel₀ _ hden]
where
  hd_ne_zero_of_pos {d : ℝ} (hd : 0 < d) : d ≠ 0 := hd.ne'

lemma norm_le_of_mem_Mb_image_Rset {τ : ℝ} (hτ : 0 < τ) {w : ℂ} (hw : w ∈ Mb τ '' Rset) :
    ‖w‖ ≤ 1 / τ := by
  obtain ⟨_, heq⟩ := (mem_Mb_image_Rset_iff hτ w).mp hw
  have hsq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have him : w.im ≤ ‖w‖ := (le_abs_self w.im).trans (Complex.abs_im_le_norm w)
  have hτn : τ * ‖w‖ ^ 2 ≤ ‖w‖ := by nlinarith
  rcases eq_or_lt_of_le (norm_nonneg w) with h0 | hpos
  · rw [← h0]; positivity
  · rw [le_div_iff₀ hτ]
    nlinarith

lemma Ib_subset_closedBall : Ib ⊆ Metric.closedBall (0 : ℂ) 3 := by
  intro w hw
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖w‖ ^ 2 = w.re ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hw.1]
    ring
  have hle : ‖w‖ ^ 2 ≤ 3 ^ 2 := by
    rw [hsq, ← sq_abs]
    nlinarith [hw.2, abs_nonneg w.re]
  nlinarith [norm_nonneg w]

lemma sigmaClosed_Ib : ∃ K : ℕ → Set ℂ, (∀ k, IsClosed (K k)) ∧ Ib = ⋃ k, K k := by
  refine ⟨fun _ => Ib, fun _ => ?_, (Set.iUnion_const Ib).symm⟩
  exact (isClosed_eq Complex.continuous_im continuous_const).inter
    (isClosed_le Complex.continuous_re.abs continuous_const)

lemma sigmaClosed_Rset : ∃ K : ℕ → Set ℂ, (∀ k, IsClosed (K k)) ∧ Rset = ⋃ k, K k :=
  ⟨fun _ => Rset, fun _ => isClosed_eq Complex.continuous_im continuous_const,
    (Set.iUnion_const Rset).symm⟩

lemma sigmaClosed_Jr : ∃ K : ℕ → Set ℂ, (∀ k, IsClosed (K k)) ∧ Jr = ⋃ k, K k := by
  let K : ℕ → Set ℂ := fun k => {w | w.im = 0 ∧ 3 + 1 / ((k : ℝ) + 1) ≤ |w.re|}
  refine ⟨K, fun k => ?_, ?_⟩
  · exact (isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_re.abs)
  · ext w
    simp only [Jr, K, mem_setOf_eq, mem_iUnion]
    constructor
    · rintro ⟨him, hgt⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
      exact ⟨k, him, by linarith⟩
    · rintro ⟨k, him, hle⟩
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      exact ⟨him, by linarith⟩

lemma continuousOn_Mb (τ : ℝ) : ContinuousOn (Mb τ) Rset := by
  refine continuousOn_id.div ?_ fun w hw => one_sub_I_mul_tau_mul_ne_zero τ hw
  exact continuousOn_const.sub ((continuousOn_const.mul continuousOn_id))

lemma isCompact_Ib : IsCompact Ib := by
  have heq : Ib = (fun x : ℝ => (x : ℂ)) '' Icc (-3 : ℝ) 3 := by
    ext w
    simp only [Ib, mem_setOf_eq, mem_image, mem_Icc]
    constructor
    · rintro ⟨him, hle⟩
      exact ⟨w.re, abs_le.mp hle, Complex.ext rfl him.symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨rfl, abs_le.mpr hx⟩
  rw [heq]
  exact isCompact_Icc.image Complex.continuous_ofReal

lemma sigmaClosed_Mb_Ib (τ : ℝ) :
    ∃ K : ℕ → Set ℂ, (∀ k, IsClosed (K k)) ∧ Mb τ '' Ib = ⋃ k, K k := by
  have hsub : Ib ⊆ Rset := fun _ hw => hw.1
  have hcomp : IsCompact (Mb τ '' Ib) :=
    isCompact_Ib.image_of_continuousOn ((continuousOn_Mb τ).mono hsub)
  exact ⟨fun _ => Mb τ '' Ib, fun _ => hcomp.isClosed, (Set.iUnion_const _).symm⟩

lemma sigmaClosed_Mb_Jr (τ : ℝ) :
    ∃ K : ℕ → Set ℂ, (∀ k, IsClosed (K k)) ∧ Mb τ '' Jr = ⋃ k, K k := by
  let Jk : ℕ → Set ℝ := fun k =>
    Icc (3 + 1 / ((k : ℝ) + 1)) ((k : ℝ) + 4) ∪
      Icc (-((k : ℝ) + 4)) (-(3 + 1 / ((k : ℝ) + 1)))
  let K : ℕ → Set ℂ := fun k => Mb τ '' ((fun x : ℝ => (x : ℂ)) '' Jk k)
  refine ⟨K, fun k => ?_, ?_⟩
  · have hcomp_real : IsCompact (Jk k) := isCompact_Icc.union isCompact_Icc
    have hcomp_c : IsCompact ((fun x : ℝ => (x : ℂ)) '' Jk k) :=
      hcomp_real.image Complex.continuous_ofReal
    have hsub : (fun x : ℝ => (x : ℂ)) '' Jk k ⊆ Rset := by
      rintro w ⟨x, _, rfl⟩
      rfl
    exact (hcomp_c.image_of_continuousOn ((continuousOn_Mb τ).mono hsub)).isClosed
  · have hJr_eq : Jr = ⋃ k : ℕ, (fun x : ℝ => (x : ℂ)) '' Jk k := by
      ext w
      simp only [Jr, Jk, mem_setOf_eq, mem_iUnion, mem_image, mem_union, mem_Icc]
      constructor
      · rintro ⟨him, hgt⟩
        obtain ⟨k₁, hk₁⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
        obtain ⟨k₂, hk₂⟩ := exists_nat_ge |w.re|
        let k := max k₁ k₂
        have hk1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((k₁ : ℝ) + 1) := by
          gcongr
          exact_mod_cast le_max_left k₁ k₂
        have h3 : 3 + 1 / ((k : ℝ) + 1) ≤ |w.re| := by linarith
        have h4 : |w.re| ≤ (k : ℝ) + 4 := by
          have : (k₂ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right k₁ k₂
          linarith
        refine ⟨k, w.re, ?_, Complex.ext rfl him.symm⟩
        rcases le_total 0 w.re with hnn | hnp
        · left
          rw [abs_of_nonneg hnn] at h3 h4
          exact ⟨h3, h4⟩
        · right
          rw [abs_of_nonpos hnp] at h3 h4
          exact ⟨by linarith, by linarith⟩
      · rintro ⟨k, x, hx, rfl⟩
        refine ⟨rfl, ?_⟩
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        rcases hx with ⟨hlo, _⟩ | ⟨_, hhi⟩
        · have hx0 : 0 ≤ x := by linarith
          rw [Complex.ofReal_re, abs_of_nonneg hx0]
          linarith
        · have hx0 : x ≤ 0 := by linarith
          rw [Complex.ofReal_re, abs_of_nonpos hx0]
          linarith
    rw [hJr_eq, Set.image_iUnion]

lemma sigmaClosed_Mb_Rset (τ : ℝ) :
    ∃ K : ℕ → Set ℂ, (∀ k, IsClosed (K k)) ∧ Mb τ '' Rset = ⋃ k, K k := by
  obtain ⟨K₁, hK₁, hU₁⟩ := sigmaClosed_Mb_Ib τ
  obtain ⟨K₂, hK₂, hU₂⟩ := sigmaClosed_Mb_Jr τ
  refine ⟨fun k => K₁ k ∪ K₂ k, fun k => (hK₁ k).union (hK₂ k), ?_⟩
  rw [Mb_image_Rset_eq_union, hU₁, hU₂]
  ext w
  simp only [mem_union, mem_iUnion]
  constructor
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · exact ⟨k, Or.inl hk⟩
    · exact ⟨k, Or.inr hk⟩
  · rintro ⟨k, hk | hk⟩
    · exact Or.inl ⟨k, hk⟩
    · exact Or.inr ⟨k, hk⟩

end SetsAndMobius

section SigmaClosedMeasurability

private lemma sum_range_ite_le (k M : ℕ) (hk : k ≤ M) :
    ∑ m ∈ Finset.range M, (if m + 1 ≤ k then (1 : ℝ) else 0) = (k : ℝ) := by
  induction M generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this
    simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · have h1 : (if M + 1 ≤ M + 1 then (1 : ℝ) else 0) = 1 := if_pos le_rfl
      have h2 : ∑ m ∈ Finset.range M, (if m + 1 ≤ M + 1 then (1 : ℝ) else 0) =
          ∑ m ∈ Finset.range M, (if m + 1 ≤ M then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_range] at hm
        have ha : m + 1 ≤ M + 1 := by omega
        have hb : m + 1 ≤ M := by omega
        simp [ha, hb]
      rw [h1, h2, ih M le_rfl]
      push_cast
      ring
    · have hkM : k ≤ M := by omega
      have h1 : (if M + 1 ≤ k then (1 : ℝ) else 0) = 0 := if_neg (by omega)
      rw [h1, add_zero, ih k hkM]

private lemma exists_disjoint_rat_Icc_of_finset (t : Finset ℝ) :
    ∃ F : Finset (ℚ × ℚ), F.card = t.card ∧ (∀ ab ∈ F, ab.1 ≤ ab.2) ∧
      (F : Set (ℚ × ℚ)).PairwiseDisjoint (fun ab => Icc (ab.1 : ℝ) (ab.2 : ℝ)) ∧
      ∀ ab ∈ F, ∃ x ∈ t, x ∈ Icc (ab.1 : ℝ) (ab.2 : ℝ) := by
  by_cases hle1 : t.card ≤ 1
  · rcases t.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, rfl, by simp, by simp, by simp⟩
    · have hcard1 : t.card = 1 := le_antisymm hle1 (Finset.card_pos.mpr hne)
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard1
      obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (sub_one_lt x)
      obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (lt_add_one x)
      refine ⟨{(a, b)}, by simp, ?_, by simp, ?_⟩
      · intro ab hab
        rw [Finset.mem_singleton] at hab
        subst hab
        exact_mod_cast (ha2.trans hb1).le
      · intro ab hab
        rw [Finset.mem_singleton] at hab
        subst hab
        exact ⟨x, Finset.mem_singleton_self x, ha2.le, hb1.le⟩
  · have h1lt : 1 < t.card := Nat.lt_of_not_ge hle1
    obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := Finset.one_lt_card.mp h1lt
    let P : Finset (ℝ × ℝ) := t.offDiag
    have hP : P.Nonempty := ⟨(x₀, y₀), Finset.mem_offDiag.mpr ⟨hx₀, hy₀, hxy₀⟩⟩
    let d : ℝ := P.inf' hP (fun p => |p.1 - p.2|)
    have hd_pos : 0 < d := (Finset.lt_inf'_iff hP).mpr fun p hp =>
      abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_offDiag.mp hp).2.2)
    let δ : ℝ := d / 3
    have hδ_pos : 0 < δ := by positivity
    let aq : ℝ → ℚ := fun x => Classical.choose (exists_rat_btwn (sub_lt_self x hδ_pos))
    let bq : ℝ → ℚ := fun x => Classical.choose (exists_rat_btwn (lt_add_of_pos_right x hδ_pos))
    have haq : ∀ x, x - δ < (aq x : ℝ) ∧ (aq x : ℝ) < x := fun x =>
      Classical.choose_spec (exists_rat_btwn (sub_lt_self x hδ_pos))
    have hbq : ∀ x, x < (bq x : ℝ) ∧ (bq x : ℝ) < x + δ := fun x =>
      Classical.choose_spec (exists_rat_btwn (lt_add_of_pos_right x hδ_pos))
    let iv : ℝ → ℚ × ℚ := fun x => (aq x, bq x)
    have hiv_disj : ∀ x ∈ t, ∀ y ∈ t, x ≠ y →
        Disjoint (Icc ((iv x).1 : ℝ) ((iv x).2 : ℝ)) (Icc ((iv y).1 : ℝ) ((iv y).2 : ℝ)) := by
      intro x hx y hy hxy
      have hd_le : 3 * δ ≤ |x - y| := by
        have hmem : (x, y) ∈ P := Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩
        have hinf := Finset.inf'_le (fun p : ℝ × ℝ => |p.1 - p.2|) hmem
        dsimp [δ, d]
        linarith
      rw [Set.disjoint_left]
      intro z hzx hzy
      have hzx1 : x - δ < z := (haq x).1.trans_le hzx.1
      have hzx2 : z < x + δ := hzx.2.trans_lt (hbq x).2
      have hzy1 : y - δ < z := (haq y).1.trans_le hzy.1
      have hzy2 : z < y + δ := hzy.2.trans_lt (hbq y).2
      have h1 : |x - z| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
      have h2 : |z - y| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
      have htri : |x - y| ≤ |x - z| + |z - y| := by
        simpa [sub_add_sub_cancel] using abs_add_le (x - z) (z - y)
      linarith
    have hiv_inj : Set.InjOn iv (t : Set ℝ) := by
      intro x hx y hy heq
      by_contra hne
      have hdisj := hiv_disj x hx y hy hne
      have hx_mem : x ∈ Icc ((iv x).1 : ℝ) ((iv x).2 : ℝ) := ⟨(haq x).2.le, (hbq x).1.le⟩
      have hy_mem : x ∈ Icc ((iv y).1 : ℝ) ((iv y).2 : ℝ) := by rw [← heq]; exact hx_mem
      exact Set.disjoint_left.mp hdisj hx_mem hy_mem
    refine ⟨t.image iv, Finset.card_image_of_injOn hiv_inj, ?_, ?_, ?_⟩
    · intro ab hab
      rw [Finset.mem_image] at hab
      obtain ⟨x, _, rfl⟩ := hab
      exact_mod_cast ((haq x).2.trans (hbq x).1).le
    · intro ab₁ hab₁ ab₂ hab₂ hne
      rw [Finset.mem_coe, Finset.mem_image] at hab₁ hab₂
      obtain ⟨x, hx, rfl⟩ := hab₁
      obtain ⟨y, hy, rfl⟩ := hab₂
      have hxy : x ≠ y := fun h => hne (by rw [h])
      exact hiv_disj x hx y hy hxy
    · intro ab hab
      rw [Finset.mem_image] at hab
      obtain ⟨x, hx, rfl⟩ := hab
      exact ⟨x, hx, (haq x).2.le, (hbq x).1.le⟩

open Classical in
lemma stronglyMeasurable_ncard_indicator_of_sigmaClosed
    {U : Set ℝ} (hU : MeasurableSet U)
    {M : ℕ} {g : ℝ × ℝ → ℝ → ℂ} (hg : Continuous (Function.uncurry g))
    {S : Set ℂ} (hS : ∃ K : ℕ → Set ℂ, (∀ k, IsClosed (K k)) ∧ S = ⋃ k, K k)
    (hfin : ∀ θ ∈ U, ∀ h : ℝ, {x : ℝ | g (θ, h) x ∈ S}.Finite)
    (hle : ∀ θ ∈ U, ∀ h : ℝ, {x : ℝ | g (θ, h) x ∈ S}.ncard ≤ M) :
    StronglyMeasurable (fun p : ℝ × ℝ =>
      if p.1 ∈ U then (({x : ℝ | g p x ∈ S}).ncard : ℝ) else 0) := by
  classical
  obtain ⟨K, hK_closed, hS_eq⟩ := hS
  let hitK : ℕ → ℚ → ℚ → Set (ℝ × ℝ) := fun k a b =>
    {p | ∃ x ∈ Icc (a : ℝ) (b : ℝ), g p x ∈ K k}
  have hitK_closed : ∀ k a b, IsClosed (hitK k a b) := by
    intro k a b
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro p₀ hp₀
    have hsub : ({p₀} : Set (ℝ × ℝ)) ×ˢ Icc (a : ℝ) (b : ℝ) ⊆
        (Function.uncurry g ⁻¹' K k)ᶜ := by
      rintro ⟨p, x⟩ ⟨hp, hx⟩ hmem
      rw [mem_singleton_iff] at hp
      subst hp
      exact hp₀ ⟨x, hx, hmem⟩
    have hopen : IsOpen (Function.uncurry g ⁻¹' K k)ᶜ :=
      ((hK_closed k).preimage hg).isOpen_compl
    obtain ⟨u, v, huo, _, hpu, hIv, huv⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_Icc hopen hsub
    refine mem_nhds_iff.mpr ⟨u, ?_, huo, hpu rfl⟩
    intro p hp ⟨x, hx, hgx⟩
    exact huv (Set.mk_mem_prod hp (hIv hx)) hgx
  let hit : ℚ → ℚ → Set (ℝ × ℝ) := fun a b =>
    {p | ∃ x ∈ Icc (a : ℝ) (b : ℝ), g p x ∈ S}
  have hit_meas : ∀ a b, MeasurableSet (hit a b) := by
    intro a b
    have heq : hit a b = ⋃ k : ℕ, hitK k a b := by
      ext p
      simp only [hit, hitK, hS_eq, mem_setOf_eq, mem_iUnion]
      exact ⟨fun ⟨x, hx, k, hxk⟩ => ⟨k, x, hx, hxk⟩, fun ⟨k, x, hx, hxk⟩ => ⟨x, hx, k, hxk⟩⟩
    rw [heq]
    exact MeasurableSet.iUnion fun k => (hitK_closed k a b).measurableSet
  let goodF : ℕ → Finset (ℚ × ℚ) → Prop := fun m F =>
    F.card = m ∧ (∀ ab ∈ F, ab.1 ≤ ab.2) ∧
      (F : Set (ℚ × ℚ)).PairwiseDisjoint (fun ab => Icc (ab.1 : ℝ) (ab.2 : ℝ))
  let B : ℕ → Set (ℝ × ℝ) := fun m =>
    {p | p.1 ∈ U} ∩ ⋃ (F : Finset (ℚ × ℚ)) (_ : goodF m F), ⋂ ab ∈ F, hit ab.1 ab.2
  have hB_meas : ∀ m, MeasurableSet (B m) := by
    intro m
    refine (hU.preimage measurable_fst).inter ?_
    refine MeasurableSet.iUnion fun F => MeasurableSet.iUnion fun _ => ?_
    exact Finset.measurableSet_biInter F fun ab _ => hit_meas ab.1 ab.2
  have hB_iff : ∀ m, ∀ p : ℝ × ℝ, p.1 ∈ U → 1 ≤ m →
      (p ∈ B m ↔ m ≤ ({x : ℝ | g p x ∈ S}).ncard) := by
    intro m p hpU hm
    let A : Set ℝ := {x : ℝ | g p x ∈ S}
    have hA_fin : A.Finite := hfin p.1 hpU p.2
    constructor
    · intro hpB
      simp only [B, mem_inter_iff, mem_setOf_eq, mem_iUnion, mem_iInter] at hpB
      obtain ⟨_, F, ⟨hcard, _, hdisj⟩, hhit⟩ := hpB
      let ψ : ℚ × ℚ → ℝ := fun ab =>
        if h : p ∈ hit ab.1 ab.2 then Classical.choose h else 0
      have hψ_mem : ∀ ab ∈ (F : Set (ℚ × ℚ)), ψ ab ∈ A := by
        intro ab hab
        have hp_hit : p ∈ hit ab.1 ab.2 := hhit ab hab
        dsimp [ψ]
        rw [dif_pos hp_hit]
        exact (Classical.choose_spec hp_hit).2
      have hψ_inj : Set.InjOn ψ (F : Set (ℚ × ℚ)) := by
        intro ab₁ hab₁ ab₂ hab₂ heq
        by_contra hne
        have hp₁ : p ∈ hit ab₁.1 ab₁.2 := hhit ab₁ hab₁
        have hp₂ : p ∈ hit ab₂.1 ab₂.2 := hhit ab₂ hab₂
        have hx₁ : ψ ab₁ ∈ Icc (ab₁.1 : ℝ) (ab₁.2 : ℝ) := by
          dsimp [ψ]; rw [dif_pos hp₁]; exact (Classical.choose_spec hp₁).1
        have hx₂ : ψ ab₂ ∈ Icc (ab₂.1 : ℝ) (ab₂.2 : ℝ) := by
          dsimp [ψ]; rw [dif_pos hp₂]; exact (Classical.choose_spec hp₂).1
        rw [← heq] at hx₂
        exact Set.disjoint_left.mp (hdisj hab₁ hab₂ hne) hx₁ hx₂
      have hle_nc : (F : Set (ℚ × ℚ)).ncard ≤ A.ncard :=
        Set.ncard_le_ncard_of_injOn ψ hψ_mem hψ_inj hA_fin
      rwa [Set.ncard_coe_finset, hcard] at hle_nc
    · intro hm_le
      have hm_le_card : m ≤ hA_fin.toFinset.card := by
        rwa [← Set.ncard_coe_finset, hA_fin.coe_toFinset]
      obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hm_le_card
      obtain ⟨F, hF_card, hF_le, hF_disj, hF_hit⟩ := exists_disjoint_rat_Icc_of_finset t
      refine ⟨hpU, mem_iUnion.mpr ⟨F, mem_iUnion.mpr ⟨⟨hF_card.trans ht_card, hF_le, hF_disj⟩, ?_⟩⟩⟩
      refine mem_iInter₂.mpr fun ab hab => ?_
      obtain ⟨x, hxt, hx_Icc⟩ := hF_hit ab hab
      have hxA : x ∈ A := by
        have := ht_sub hxt
        rwa [Set.Finite.mem_toFinset] at this
      exact ⟨x, hx_Icc, hxA⟩
  have heq_sum : (fun p : ℝ × ℝ => if p.1 ∈ U then (({x : ℝ | g p x ∈ S}).ncard : ℝ) else 0) =
      fun p : ℝ × ℝ => ∑ m ∈ Finset.range M, (B (m + 1)).indicator (fun _ => (1 : ℝ)) p := by
    ext p
    by_cases hpU : p.1 ∈ U
    · rw [if_pos hpU]
      have hkM : ({x : ℝ | g p x ∈ S}).ncard ≤ M := hle p.1 hpU p.2
      have hsum : ∑ m ∈ Finset.range M, (B (m + 1)).indicator (fun _ => (1 : ℝ)) p =
          ∑ m ∈ Finset.range M, (if m + 1 ≤ ({x : ℝ | g p x ∈ S}).ncard then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hmem : p ∈ B (m + 1)
        · have hle_m := (hB_iff (m + 1) p hpU (by omega)).mp hmem
          rw [indicator_of_mem hmem, if_pos hle_m]
        · have hnot : ¬ (m + 1 ≤ ({x : ℝ | g p x ∈ S}).ncard) :=
            fun h => hmem ((hB_iff (m + 1) p hpU (by omega)).mpr h)
          rw [indicator_of_notMem hmem, if_neg hnot]
      rw [hsum, sum_range_ite_le _ M hkM]
    · rw [if_neg hpU]
      symm
      refine Finset.sum_eq_zero fun m _ => ?_
      have hnot : p ∉ B (m + 1) := fun h => hpU h.1
      exact indicator_of_notMem hnot _
  rw [heq_sum]
  refine Finset.stronglyMeasurable_fun_sum _ fun m _ => ?_
  exact (measurable_const.indicator (hB_meas (m + 1))).stronglyMeasurable

end SigmaClosedMeasurability

section PolynomialRootsAndBounds

private lemma re_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma im_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, ih]

noncomputable def Q_rot (Q : ℂ[X]) (θ h : ℝ) : ℂ[X] :=
  Q.comp (C (Complex.exp ((θ : ℂ) * Complex.I)) * (X + C ((h : ℂ) * Complex.I)))

noncomputable def uPoly (q : ℂ[X]) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (q.coeff k).re * X ^ k

noncomputable def vPoly (q : ℂ[X]) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (q.coeff k).im * X ^ k

lemma eval_Q_rot (Q : ℂ[X]) (θ h x : ℝ) :
    (Q_rot Q θ h).eval (x : ℂ) = Q.eval (linePt θ h x) := by
  simp [Q_rot, linePt, Polynomial.eval_comp]

lemma Q_rot_natDegree_and_coeff {Q : ℂ[X]} {n : ℕ} (hQ_monic : Q.Monic) (hQ_deg : Q.natDegree = n)
    (θ h : ℝ) :
    (Q_rot Q θ h).natDegree = n ∧
      (Q_rot Q θ h).coeff n = Complex.exp ((((n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
  let a : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let b : ℂ := a * ((h : ℂ) * Complex.I)
  have ha : a ≠ 0 := Complex.exp_ne_zero _
  have hlin_eq : C a * (X + C ((h : ℂ) * Complex.I)) = C a * X + C b := by
    rw [mul_add, ← C_mul]
  have hlin_deg : (C a * (X + C ((h : ℂ) * Complex.I))).natDegree = 1 := by
    rw [hlin_eq, natDegree_linear ha]
  have hlin_lc : (C a * (X + C ((h : ℂ) * Complex.I))).leadingCoeff = a := by
    rw [hlin_eq, leadingCoeff_linear ha]
  have hdeg : (Q_rot Q θ h).natDegree = n := by
    rw [Q_rot, natDegree_comp, hQ_deg, hlin_deg, mul_one]
  refine ⟨hdeg, ?_⟩
  conv_lhs => rw [← hdeg, coeff_natDegree]
  have hlc : (Q_rot Q θ h).leadingCoeff = a ^ n := by
    rw [Q_rot, leadingCoeff_comp (hlin_deg ▸ one_ne_zero), hQ_monic.leadingCoeff, one_mul,
      hlin_lc, hQ_deg]
  rw [hlc]
  dsimp [a]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma uPoly_eval {q : ℂ[X]} {n : ℕ} (hq : q.natDegree = n) (x : ℝ) :
    (uPoly q n).eval x = (q.eval (x : ℂ)).re := by
  have hsum : q = ∑ k ∈ Finset.range (n + 1), C (q.coeff k) * X ^ k := by
    conv_lhs => rw [q.as_sum_range_C_mul_X_pow, hq]
  conv_rhs => rw [hsum]
  simp only [uPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, re_finset_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hpow : ((x : ℂ) ^ k) = ((x ^ k : ℝ) : ℂ) := by push_cast; rfl
  rw [hpow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

lemma vPoly_eval {q : ℂ[X]} {n : ℕ} (hq : q.natDegree = n) (x : ℝ) :
    (vPoly q n).eval x = (q.eval (x : ℂ)).im := by
  have hsum : q = ∑ k ∈ Finset.range (n + 1), C (q.coeff k) * X ^ k := by
    conv_lhs => rw [q.as_sum_range_C_mul_X_pow, hq]
  conv_rhs => rw [hsum]
  simp only [vPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, im_finset_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hpow : ((x : ℂ) ^ k) = ((x ^ k : ℝ) : ℂ) := by push_cast; rfl
  rw [hpow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]

lemma uPoly_coeff (q : ℂ[X]) (n k : ℕ) :
    (uPoly q n).coeff k = if k < n + 1 then (q.coeff k).re else 0 := by
  simp [uPoly, finsetSum_coeff]

lemma vPoly_coeff (q : ℂ[X]) (n k : ℕ) :
    (vPoly q n).coeff k = if k < n + 1 then (q.coeff k).im else 0 := by
  simp [vPoly, finsetSum_coeff]

lemma uPoly_natDegree_le (q : ℂ[X]) (n : ℕ) : (uPoly q n).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [uPoly_coeff, if_neg (by omega)]

lemma vPoly_natDegree_le (q : ℂ[X]) (n : ℕ) : (vPoly q n).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [vPoly_coeff, if_neg (by omega)]

private lemma sq_coeff_two_mul {p : ℝ[X]} {n : ℕ} (hdeg : p.natDegree ≤ n) :
    (p ^ 2).coeff (2 * n) = p.coeff n ^ 2 := by
  rw [sq, Polynomial.coeff_mul, Finset.sum_eq_single (n, n)]
  · ring
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    have hlt : n < i ∨ n < j := by
      by_cases hi : n < i
      · exact Or.inl hi
      · refine Or.inr ?_
        by_contra hj
        exact hne (Prod.ext (by omega) (by omega))
    rcases hlt with hi | hj
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hi), zero_mul]
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hj), mul_zero]
  · intro hmem
    exfalso
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hmem
    omega

lemma N_Rset_finite_and_le {Q : ℂ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hQ_monic : Q.Monic) (hQ_deg : Q.natDegree = n) {θ : ℝ} (hθ : θ ∈ U_theta n) (h : ℝ) :
    {x : ℝ | Q.eval (linePt θ h x) ∈ Rset}.Finite ∧
      {x : ℝ | Q.eval (linePt θ h x) ∈ Rset}.ncard ≤ n := by
  obtain ⟨hq_deg, hq_coeff⟩ := Q_rot_natDegree_and_coeff hQ_monic hQ_deg θ h
  let v := vPoly (Q_rot Q θ h) n
  have hv_deg : v.natDegree ≤ n := vPoly_natDegree_le _ _
  have hv_coeff_n : v.coeff n = Real.sin ((n : ℝ) * θ) := by
    rw [vPoly_coeff, if_pos (Nat.lt_succ_self n), hq_coeff, Complex.exp_ofReal_mul_I_im]
  have hv_ne : v ≠ 0 := by
    intro h0
    rw [h0, coeff_zero] at hv_coeff_n
    exact hθ.2 hv_coeff_n.symm
  have hsub : {x : ℝ | Q.eval (linePt θ h x) ∈ Rset} ⊆ (v.roots.toFinset : Set ℝ) := by
    intro x hx
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hv_ne]
    show v.eval x = 0
    rw [vPoly_eval hq_deg x, eval_Q_rot]
    exact hx
  have hfin : {x : ℝ | Q.eval (linePt θ h x) ∈ Rset}.Finite :=
    v.roots.toFinset.finite_toSet.subset hsub
  refine ⟨hfin, ?_⟩
  calc
    {x : ℝ | Q.eval (linePt θ h x) ∈ Rset}.ncard
        ≤ (v.roots.toFinset : Set ℝ).ncard :=
          Set.ncard_le_ncard hsub v.roots.toFinset.finite_toSet
    _ = v.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ v.roots.card := Multiset.toFinset_card_le _
    _ ≤ v.natDegree := Polynomial.card_roots' v
    _ ≤ n := hv_deg

lemma N_Mb_Rset_finite_and_le {τ : ℝ} (hτ : 0 < τ) {Q : ℂ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hQ_monic : Q.Monic) (hQ_deg : Q.natDegree = n) (θ h : ℝ) :
    {x : ℝ | Q.eval (linePt θ h x) ∈ Mb τ '' Rset}.Finite ∧
      {x : ℝ | Q.eval (linePt θ h x) ∈ Mb τ '' Rset}.ncard ≤ 2 * n := by
  obtain ⟨hq_deg, hq_coeff⟩ := Q_rot_natDegree_and_coeff hQ_monic hQ_deg θ h
  let u := uPoly (Q_rot Q θ h) n
  let v := vPoly (Q_rot Q θ h) n
  let P : ℝ[X] := v - C τ * (u ^ 2 + v ^ 2)
  have hu_deg : u.natDegree ≤ n := uPoly_natDegree_le _ _
  have hv_deg : v.natDegree ≤ n := vPoly_natDegree_le _ _
  have hu_coeff_n : u.coeff n = Real.cos ((n : ℝ) * θ) := by
    rw [uPoly_coeff, if_pos (Nat.lt_succ_self n), hq_coeff, Complex.exp_ofReal_mul_I_re]
  have hv_coeff_n : v.coeff n = Real.sin ((n : ℝ) * θ) := by
    rw [vPoly_coeff, if_pos (Nat.lt_succ_self n), hq_coeff, Complex.exp_ofReal_mul_I_im]
  have hv_coeff_2n : v.coeff (2 * n) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hu2_coeff_2n : (u ^ 2).coeff (2 * n) = Real.cos ((n : ℝ) * θ) ^ 2 := by
    rw [sq_coeff_two_mul hu_deg, hu_coeff_n]
  have hv2_coeff_2n : (v ^ 2).coeff (2 * n) = Real.sin ((n : ℝ) * θ) ^ 2 := by
    rw [sq_coeff_two_mul hv_deg, hv_coeff_n]
  have hP_coeff_2n : P.coeff (2 * n) = -τ := by
    simp only [P, coeff_sub, coeff_C_mul, coeff_add]
    rw [hv_coeff_2n, hu2_coeff_2n, hv2_coeff_2n, Real.cos_sq_add_sin_sq]
    ring
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, coeff_zero] at hP_coeff_2n
    linarith
  have hP_deg : P.natDegree ≤ 2 * n := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    have hv_k : v.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hu2_deg : (u ^ 2).natDegree ≤ 2 * n := by
      calc
        (u ^ 2).natDegree ≤ 2 * u.natDegree := natDegree_pow_le
        _ ≤ 2 * n := Nat.mul_le_mul_left 2 hu_deg
    have hv2_deg : (v ^ 2).natDegree ≤ 2 * n := by
      calc
        (v ^ 2).natDegree ≤ 2 * v.natDegree := natDegree_pow_le
        _ ≤ 2 * n := Nat.mul_le_mul_left 2 hv_deg
    have hu2_k : (u ^ 2).coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hv2_k : (v ^ 2).coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [P, hv_k, hu2_k, hv2_k]
  have hsub : {x : ℝ | Q.eval (linePt θ h x) ∈ Mb τ '' Rset} ⊆ (P.roots.toFinset : Set ℝ) := by
    intro x hx
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
    have hmem := (mem_Mb_image_Rset_iff hτ _).mp hx
    show P.eval x = 0
    simp only [P, eval_sub, eval_C, eval_mul, eval_add, eval_pow]
    rw [uPoly_eval hq_deg x, vPoly_eval hq_deg x, eval_Q_rot]
    exact hmem.2
  have hfin : {x : ℝ | Q.eval (linePt θ h x) ∈ Mb τ '' Rset}.Finite :=
    P.roots.toFinset.finite_toSet.subset hsub
  refine ⟨hfin, ?_⟩
  calc
    {x : ℝ | Q.eval (linePt θ h x) ∈ Mb τ '' Rset}.ncard
        ≤ (P.roots.toFinset : Set ℝ).ncard :=
          Set.ncard_le_ncard hsub P.roots.toFinset.finite_toSet
    _ = P.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ 2 * n := hP_deg

lemma N_eq_zero_of_subset_closedBall {Q : ℂ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hQ_monic : Q.Monic) (hQ_deg : Q.natDegree = n)
    {R : ℝ} (hR : 0 ≤ R) {S : Set ℂ} (hS : S ⊆ Metric.closedBall (0 : ℂ) R)
    {θ h : ℝ} (hh : max 1 (∑ k ∈ Finset.range n, ‖Q.coeff k‖ + R + 1) ≤ |h|) :
    ({x : ℝ | Q.eval (linePt θ h x) ∈ S}).ncard = 0 := by
  set M_Q : ℝ := ∑ k ∈ Finset.range n, ‖Q.coeff k‖
  have hempty : {x : ℝ | Q.eval (linePt θ h x) ∈ S} = ∅ := by
    ext x
    simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
    intro hxS
    have hball := hS hxS
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    let z := linePt θ h x
    have hz_ge : max 1 (M_Q + R + 1) ≤ ‖z‖ := hh.trans (linePt_norm_ge_abs_h θ h x)
    have hz1 : 1 ≤ ‖z‖ := (le_max_left _ _).trans hz_ge
    have hz_gt : M_Q + R < ‖z‖ := by linarith [(le_max_right _ _).trans hz_ge]
    have hsum : Q.eval z = z ^ n + ∑ k ∈ Finset.range n, Q.coeff k * z ^ k := by
      have h0 := congrArg (Polynomial.eval z) hQ_monic.as_sum
      simpa [hQ_deg, Polynomial.eval_finsetSum] using h0
    have hle : ‖z‖ ^ n ≤ ‖Q.eval z‖ + ∑ k ∈ Finset.range n, ‖Q.coeff k‖ * ‖z‖ ^ k := by
      calc
        ‖z‖ ^ n = ‖z ^ n‖ := (norm_pow z n).symm
        _ = ‖Q.eval z - ∑ k ∈ Finset.range n, Q.coeff k * z ^ k‖ := by
              rw [hsum, add_sub_cancel_right]
        _ ≤ ‖Q.eval z‖ + ‖∑ k ∈ Finset.range n, Q.coeff k * z ^ k‖ := norm_sub_le _ _
        _ ≤ ‖Q.eval z‖ + ∑ k ∈ Finset.range n, ‖Q.coeff k * z ^ k‖ := by
              gcongr; exact norm_sum_le _ _
        _ = ‖Q.eval z‖ + ∑ k ∈ Finset.range n, ‖Q.coeff k‖ * ‖z‖ ^ k := by
              congr 1
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [norm_mul, norm_pow]
    have hterm : ∑ k ∈ Finset.range n, ‖Q.coeff k‖ * ‖z‖ ^ k ≤ M_Q * ‖z‖ ^ (n - 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => ?_
      have hkn : k ≤ n - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hkn) (norm_nonneg _)
    have hpow : ‖z‖ ^ n = ‖z‖ * ‖z‖ ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
    have h1 : (1 : ℝ) ≤ ‖z‖ ^ (n - 1) := one_le_pow₀ hz1
    have hpos : 0 < ‖z‖ ^ (n - 1) := by positivity
    nlinarith
  rw [hempty, Set.ncard_empty]

end PolynomialRootsAndBounds
section CroftonLinearity

noncomputable def D_fn (g : ℝ → ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, g θ h

def DIntegrable (n : ℕ) (g : ℝ → ℝ → ℝ) : Prop :=
  (∀ θ ∈ U_theta n, Integrable (g θ)) ∧
    IntegrableOn (fun θ => ∫ h : ℝ, g θ h) (Ioo (0 : ℝ) Real.pi)

lemma DIntegrable.add {n : ℕ} (hn : 0 < n) {f g : ℝ → ℝ → ℝ}
    (hf : DIntegrable n f) (hg : DIntegrable n g) :
    DIntegrable n (fun θ h => f θ h + g θ h) := by
  refine ⟨fun θ hθ => (hf.1 θ hθ).add (hg.1 θ hθ), ?_⟩
  have hae : (fun θ => ∫ h : ℝ, f θ h + g θ h) =ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)]
      fun θ => (∫ h : ℝ, f θ h) + (∫ h : ℝ, g θ h) := by
    filter_upwards [ae_mem_U_theta hn] with θ hθ
    exact integral_add (hf.1 θ hθ) (hg.1 θ hθ)
  exact (hf.2.add hg.2).congr_fun_ae hae.symm

lemma DIntegrable.sub {n : ℕ} (hn : 0 < n) {f g : ℝ → ℝ → ℝ}
    (hf : DIntegrable n f) (hg : DIntegrable n g) :
    DIntegrable n (fun θ h => f θ h - g θ h) := by
  refine ⟨fun θ hθ => (hf.1 θ hθ).sub (hg.1 θ hθ), ?_⟩
  have hae : (fun θ => ∫ h : ℝ, f θ h - g θ h) =ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)]
      fun θ => (∫ h : ℝ, f θ h) - (∫ h : ℝ, g θ h) := by
    filter_upwards [ae_mem_U_theta hn] with θ hθ
    exact integral_sub (hf.1 θ hθ) (hg.1 θ hθ)
  exact (hf.2.sub hg.2).congr_fun_ae hae.symm

lemma D_fn_add {n : ℕ} (hn : 0 < n) {f g : ℝ → ℝ → ℝ}
    (hf : DIntegrable n f) (hg : DIntegrable n g) :
    D_fn (fun θ h => f θ h + g θ h) = D_fn f + D_fn g := by
  dsimp [D_fn]
  have hae : (fun θ => ∫ h : ℝ, f θ h + g θ h) =ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)]
      fun θ => (∫ h : ℝ, f θ h) + (∫ h : ℝ, g θ h) := by
    filter_upwards [ae_mem_U_theta hn] with θ hθ
    exact integral_add (hf.1 θ hθ) (hg.1 θ hθ)
  rw [integral_congr_ae hae, integral_add hf.2 hg.2]
  ring

lemma D_fn_sub {n : ℕ} (hn : 0 < n) {f g : ℝ → ℝ → ℝ}
    (hf : DIntegrable n f) (hg : DIntegrable n g) :
    D_fn (fun θ h => f θ h - g θ h) = D_fn f - D_fn g := by
  dsimp [D_fn]
  have hae : (fun θ => ∫ h : ℝ, f θ h - g θ h) =ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)]
      fun θ => (∫ h : ℝ, f θ h) - (∫ h : ℝ, g θ h) := by
    filter_upwards [ae_mem_U_theta hn] with θ hθ
    exact integral_sub (hf.1 θ hθ) (hg.1 θ hθ)
  rw [integral_congr_ae hae, integral_sub hf.2 hg.2]
  ring

lemma D_fn_congr_ae {n : ℕ} (hn : 0 < n) {f g : ℝ → ℝ → ℝ}
    (hfg : ∀ θ ∈ U_theta n, f θ =ᵐ[volume] g θ) :
    D_fn f = D_fn g := by
  dsimp [D_fn]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_U_theta hn] with θ hθ
  exact integral_congr_ae (hfg θ hθ)

open Classical in
lemma dIntegrable_of_bound_support_meas {n : ℕ} (hn : 0 < n) {C H : ℝ}
    (hC : 0 ≤ C) (hH : 0 ≤ H) {g : ℝ → ℝ → ℝ}
    (hmeas : StronglyMeasurable (fun p : ℝ × ℝ => if p.1 ∈ U_theta n then g p.1 p.2 else 0))
    (hbdd : ∀ θ ∈ U_theta n, ∀ h : ℝ, ‖g θ h‖ ≤ C)
    (hsupp : ∀ θ ∈ U_theta n, ∀ h : ℝ, H < |h| → g θ h = 0) :
    DIntegrable n g := by
  classical
  let Φ : ℝ × ℝ → ℝ := fun p => if p.1 ∈ U_theta n then g p.1 p.2 else 0
  let bd : ℝ → ℝ := (Icc (-H) H).indicator (fun _ => C)
  have hbd_int : Integrable bd := by
    have hci : IntegrableOn (fun _ : ℝ => C) (Icc (-H) H) :=
      integrableOn_const isCompact_Icc.measure_lt_top.ne
    exact hci.integrable_indicator measurableSet_Icc
  have hslice_int : ∀ θ ∈ U_theta n, Integrable (g θ) := by
    intro θ hθ
    have hsm : StronglyMeasurable (g θ) := by
      have heq : g θ = fun h => Φ (θ, h) := by
        ext h; dsimp [Φ]; rw [if_pos hθ]
      rw [heq]
      exact hmeas.comp_measurable measurable_prodMk_left
    refine hbd_int.mono' hsm.aestronglyMeasurable (Eventually.of_forall fun h => ?_)
    by_cases hmem : h ∈ Icc (-H) H
    · dsimp [bd]
      rw [indicator_of_mem hmem]
      exact hbdd θ hθ h
    · have hgt : H < |h| := by
        by_contra hle
        push Not at hle
        exact hmem (abs_le.mp hle)
      dsimp [bd]
      rw [indicator_of_notMem hmem, hsupp θ hθ h hgt, abs_zero]
  refine ⟨hslice_int, ?_⟩
  have houter_sm : StronglyMeasurable (fun θ => ∫ h : ℝ, Φ (θ, h)) :=
    hmeas.integral_prod_right'
  have houter_ae : (fun θ => ∫ h : ℝ, g θ h) =ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)]
      fun θ => ∫ h : ℝ, Φ (θ, h) := by
    filter_upwards [ae_mem_U_theta hn] with θ hθ
    congr 1
    ext h
    dsimp [Φ]
    rw [if_pos hθ]
  have houter_aesm : AEStronglyMeasurable (fun θ => ∫ h : ℝ, g θ h)
      (volume.restrict (Ioo (0 : ℝ) Real.pi)) :=
    houter_sm.aestronglyMeasurable.congr houter_ae.symm
  let B : ℝ := ∫ h : ℝ, bd h
  have houter_bd : ∀ᵐ θ ∂(volume.restrict (Ioo (0 : ℝ) Real.pi)),
      ‖∫ h : ℝ, g θ h‖ ≤ B := by
    filter_upwards [ae_mem_U_theta hn] with θ hθ
    refine norm_integral_le_of_norm_le hbd_int (Eventually.of_forall fun h => ?_)
    by_cases hmem : h ∈ Icc (-H) H
    · dsimp [bd]
      rw [indicator_of_mem hmem]
      exact hbdd θ hθ h
    · have hgt : H < |h| := by
        by_contra hle
        push Not at hle
        exact hmem (abs_le.mp hle)
      dsimp [bd]
      rw [indicator_of_notMem hmem, hsupp θ hθ h hgt, abs_zero]
  have hIoo_lt : volume (Ioo (0 : ℝ) Real.pi) < ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  exact ⟨houter_aesm, HasFiniteIntegral.restrict_of_bounded B hIoo_lt houter_bd⟩

end CroftonLinearity
end CurvH1H2Helpers
namespace CurvH2H1Helpers
open Polynomial Complex MeasureTheory Set Filter Real Metric Topology
open scoped BigOperators Topology NNReal ENNReal
open Erdos114MobiusH2 CurvH3R1H2Helpers
open CurvH1H1Helpers CurvH1H1Helpers.Lemma4Core CurvH1H1Helpers.ElemIntHelpers CurvH1H2Helpers


section QPolyAndHolomorphicFlow

open Erdos114MobiusH2 CurvH3R1H2Helpers

lemma hasDerivWithinAt_shift_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v : E} {T s₀ t δ : ℝ} (hs₀ : 0 ≤ s₀) (hs₀δ : s₀ + δ ≤ T)
    (ht : t ∈ Ico (0 : ℝ) δ)
    (hf : HasDerivWithinAt f v (Icc 0 T) (s₀ + t)) :
    HasDerivWithinAt (fun r => f (s₀ + r)) v (Ici t) t := by
  have hshift : HasDerivWithinAt (fun r : ℝ => s₀ + r) (1 : ℝ) (Ici t) t :=
    (hasDerivWithinAt_id t (Ici t)).const_add s₀
  have hnhds : Icc 0 T ∈ 𝓝[Ici (s₀ + t)] (s₀ + t) := by
    refine mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, mem_Iio.mpr (by linarith [ht.2, hs₀δ]), ?_⟩
    rintro u ⟨hu_lt, hu_ge⟩
    exact ⟨by linarith [hs₀, ht.1, mem_Ici.mp hu_ge], (mem_Iio.mp hu_lt).le⟩
  have hf_ici := hf.mono_of_mem_nhdsWithin hnhds
  have hcomp := hf_ici.scomp t hshift fun r hr => show s₀ + r ∈ Ici (s₀ + t) by
    rw [mem_Ici] at hr ⊢; linarith
  simpa only [one_smul, Function.comp_def] using hcomp

lemma hasDerivWithinAt_Ici_of_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v : E} {a b t : ℝ} (ht : t ∈ Ico a b)
    (hf : HasDerivWithinAt f v (Icc a b) t) :
    HasDerivWithinAt f v (Ici t) t := by
  refine hf.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, ht.2, ?_⟩)
  rintro u ⟨hu1, hu2⟩
  exact ⟨ht.1.trans (mem_Ici.mp hu2), hu1.le⟩

/-- Top-down recurrence for coefficients of `(polyOf a)^2 / derivative (polyOf a)`,
indexed by remaining count `r = n + 2 - j` (`r = 0` corresponds to `j ≥ n + 2`). -/
noncomputable def qCoeffByRem {n : ℕ} (a : Fin (n - 1) → ℂ) : ℕ → ℂ
  | 0 => 0
  | r + 1 =>
    let j := n + 2 - (r + 1)
    (n : ℂ)⁻¹ * (((polyOf a) ^ 2).coeff (n - 1 + j) -
      ∑ l ∈ Finset.Ico 1 n,
        (if _hl : 1 ≤ l then qCoeffByRem a (r + 1 - l) else 0) * (polyOf a).derivative.coeff (n - 1 - l))

noncomputable def qCoeff {n : ℕ} (a : Fin (n - 1) → ℂ) (j : ℕ) : ℂ :=
  qCoeffByRem a (n + 2 - j)

noncomputable def qPoly {n : ℕ} (a : Fin (n - 1) → ℂ) : ℂ[X] :=
  ∑ j ∈ Finset.range (n + 2), Polynomial.monomial j (qCoeff a j)

lemma coeff_qPoly {n : ℕ} (a : Fin (n - 1) → ℂ) (j : ℕ) :
    (qPoly a).coeff j = qCoeff a j := by
  unfold qPoly
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  by_cases hj : j < n + 2
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro h; exact absurd (Finset.mem_range.mpr hj) h
  · have h0 : qCoeff a j = 0 := by
      unfold qCoeff
      rw [show n + 2 - j = 0 by omega, qCoeffByRem]
    rw [h0, Finset.sum_eq_zero]
    intro i hi
    have hi_lt : i < n + 2 := Finset.mem_range.mp hi
    simp [show i ≠ j by omega]

lemma qCoeff_eq_zero_of_ge {n : ℕ} (a : Fin (n - 1) → ℂ) {j : ℕ} (hj : n + 2 ≤ j) :
    qCoeff a j = 0 := by
  unfold qCoeff
  rw [show n + 2 - j = 0 by omega, qCoeffByRem]

lemma qCoeff_eq_rec {n : ℕ} (a : Fin (n - 1) → ℂ) {j : ℕ} (hj : j < n + 2) :
    qCoeff a j = (n : ℂ)⁻¹ * (((polyOf a) ^ 2).coeff (n - 1 + j) -
      ∑ l ∈ Finset.Ico 1 n, qCoeff a (j + l) * (polyOf a).derivative.coeff (n - 1 - l)) := by
  have hpos : 0 < n + 2 - j := by omega
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  unfold qCoeff
  rw [hr]
  simp only [qCoeffByRem]
  have hj' : n + 2 - (r + 1) = j := by omega
  rw [hj']
  refine congr_arg (fun S => (n : ℂ)⁻¹ * (((polyOf a) ^ 2).coeff (n - 1 + j) - S))
    (Finset.sum_congr rfl fun l hl => ?_)
  have hl1 : 1 ≤ l := (Finset.mem_Ico.mp hl).1
  have hstep : r + 1 - l = n + 2 - (j + l) := by omega
  rw [dif_pos hl1, hstep]

lemma contDiff_qCoeffByRem {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    ContDiff ℂ 2 (fun a : Fin (n - 1) → ℂ => qCoeffByRem a r) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    cases r with
    | zero =>
      simp only [qCoeffByRem]
      exact contDiff_const
    | succ r =>
      simp only [qCoeffByRem]
      have hP2 : ∀ m, ContDiff ℂ 2 (fun a : Fin (n - 1) → ℂ => ((polyOf a) ^ 2).coeff m) := by
        intro m
        simp_rw [sq]
        exact contDiff_coeff_mul (fun k => contDiff_polyOf_coeff hn k)
          (fun k => contDiff_polyOf_coeff hn k) m
      have hPd : ∀ m, ContDiff ℂ 2 (fun a : Fin (n - 1) → ℂ => (polyOf a).derivative.coeff m) := by
        intro m
        simp_rw [Polynomial.coeff_derivative]
        exact (contDiff_polyOf_coeff hn (m + 1)).mul contDiff_const
      refine contDiff_const.mul ((hP2 _).sub (ContDiff.sum fun l hl => ?_))
      have hl1 : 1 ≤ l := (Finset.mem_Ico.mp hl).1
      simp only [dif_pos hl1]
      exact (ih (r + 1 - l) (by omega)).mul (hPd _)

lemma contDiff_qPoly_eval {n : ℕ} (hn : 2 ≤ n) :
    ContDiff ℂ 2 (fun p : (Fin (n - 1) → ℂ) × ℂ => (qPoly p.1).eval p.2) := by
  have hev : (fun p : (Fin (n - 1) → ℂ) × ℂ => (qPoly p.1).eval p.2) =
      fun p => ∑ j ∈ Finset.range (n + 2), qCoeff p.1 j * p.2 ^ j := by
    ext p
    unfold qPoly
    simp [Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  rw [hev]
  refine ContDiff.sum fun j _ => ?_
  have hq : ContDiff ℂ 2 (fun p : (Fin (n - 1) → ℂ) × ℂ => qCoeff p.1 j) :=
    (contDiff_qCoeffByRem hn (n + 2 - j)).comp contDiff_fst
  exact hq.mul (contDiff_snd.pow j)

lemma polyOf_sq_mod_add_qPoly_mul_deriv {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) :
    (polyOf a) ^ 2 % (polyOf a).derivative + qPoly a * (polyOf a).derivative = (polyOf a) ^ 2 := by
  let P := polyOf a
  let P' := P.derivative
  let R := P ^ 2 - qPoly a * P'
  have hPm : P.Monic := monic_polyOf hn a
  have hPd : P.natDegree = n := natDegree_polyOf hn a
  have hP'_deg : P'.natDegree = n - 1 := natDegree_derivative_of_monic hn hPm hPd
  have hP'_lc : P'.leadingCoeff = (n : ℂ) := leadingCoeff_derivative_of_monic hn hPm hPd
  have hP'_cn : P'.coeff (n - 1) = (n : ℂ) := by
    rw [← hP'_deg]; exact hP'_lc
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hP'_ne : P' ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hP'_cn
    exact hnC hP'_cn.symm
  have hR_zero : ∀ m : ℕ, n - 1 ≤ m → R.coeff m = 0 := by
    intro m hm
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, m = n - 1 + j := ⟨m - (n - 1), by omega⟩
    rw [Polynomial.coeff_sub, sub_eq_zero]
    have hmul : (qPoly a * P').coeff (n - 1 + j) =
        ∑ l ∈ Finset.range n, qCoeff a (j + l) * P'.coeff (n - 1 - l) := by
      rw [Polynomial.coeff_mul, ← Finset.sum_filter_ne_zero]
      have hsub : Finset.filter
          (fun x : ℕ × ℕ => (qPoly a).coeff x.1 * P'.coeff x.2 ≠ 0)
          (Finset.HasAntidiagonal.antidiagonal (n - 1 + j)) ⊆
          Finset.filter (fun x : ℕ × ℕ => x.2 < n) (Finset.HasAntidiagonal.antidiagonal (n - 1 + j)) := by
        intro pq hpq
        rw [Finset.mem_filter] at hpq ⊢
        refine ⟨hpq.1, ?_⟩
        by_contra hge
        rw [not_lt] at hge
        have hlt : P'.natDegree < pq.2 := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero] at hpq
        exact hpq.2 rfl
      rw [Finset.sum_subset hsub]
      · symm
        refine Finset.sum_nbij' (fun l => (j + l, n - 1 - l)) (fun pq => n - 1 - pq.2)
          ?_ ?_ ?_ ?_ ?_
        · intro l hl
          rw [Finset.mem_range] at hl
          rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
          exact ⟨by omega, by omega⟩
        · intro pq hpq
          rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hpq
          rw [Finset.mem_range]
          omega
        · intro l hl
          rw [Finset.mem_range] at hl
          omega
        · intro pq hpq
          rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hpq
          ext <;> dsimp <;> omega
        · intro l hl
          rw [Finset.mem_range] at hl
          simp [coeff_qPoly]
      · intro pq hpq hnot
        rw [Finset.mem_filter] at hpq hnot
        by_contra hne
        exact hnot ⟨hpq.1, hne⟩
    rw [hmul]
    have hsplit : ∑ l ∈ Finset.range n, qCoeff a (j + l) * P'.coeff (n - 1 - l) =
        qCoeff a j * P'.coeff (n - 1) +
          ∑ l ∈ Finset.Ico 1 n, qCoeff a (j + l) * P'.coeff (n - 1 - l) := by
      have h0n : 0 < n := by omega
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot h0n]
      simp
    rw [hsplit, hP'_cn]
    by_cases hj : j < n + 2
    · rw [qCoeff_eq_rec a hj]
      field_simp [hnC]
      ring
    · have hj_ge : n + 2 ≤ j := not_lt.mp hj
      have hP2_deg : (P ^ 2).natDegree ≤ 2 * n := by
        rw [sq]
        exact (Polynomial.natDegree_mul_le (p := P) (q := P)).trans (by rw [hPd]; omega)
      have hP2_0 : (P ^ 2).coeff (n - 1 + j) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hq0 : qCoeff a j = 0 := qCoeff_eq_zero_of_ge a hj_ge
      have hsum0 : ∑ l ∈ Finset.Ico 1 n, qCoeff a (j + l) * P'.coeff (n - 1 - l) = 0 := by
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [qCoeff_eq_zero_of_ge a (by omega), zero_mul]
      rw [hP2_0, hq0, zero_mul, zero_add, hsum0]
  have hR_deg : R.degree < P'.degree := by
    rw [Polynomial.degree_eq_natDegree hP'_ne, hP'_deg]
    by_cases hR0 : R = 0
    · rw [hR0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree hR0]
      exact_mod_cast (by
        by_contra hge
        rw [not_lt] at hge
        exact R.leadingCoeff_ne_zero.mpr hR0 (hR_zero R.natDegree hge) : R.natDegree < n - 1)
  have hmod_deg : (P ^ 2 % P').degree < P'.degree := Polynomial.degree_mod_lt (P ^ 2) hP'_ne
  have hdiv_eq : P ^ 2 / P' = qPoly a := by
    by_contra hne
    have hnz : P ^ 2 / P' - qPoly a ≠ 0 := sub_ne_zero.mpr hne
    have hmul_eq : (P ^ 2 / P' - qPoly a) * P' = R - P ^ 2 % P' := by
      have hdm := EuclideanDomain.div_add_mod (P ^ 2) P'
      dsimp only [R]
      linear_combination hdm
    have hdeg_lhs : P'.degree ≤ ((P ^ 2 / P' - qPoly a) * P').degree := by
      rw [Polynomial.degree_mul]
      have h0 : (0 : WithBot ℕ) ≤ (P ^ 2 / P' - qPoly a).degree :=
        Nat.WithBot.coe_nonneg.trans_eq (Polynomial.degree_eq_natDegree hnz).symm
      calc P'.degree = 0 + P'.degree := (zero_add _).symm
        _ ≤ (P ^ 2 / P' - qPoly a).degree + P'.degree := by gcongr
    have hdeg_rhs : (R - P ^ 2 % P').degree < P'.degree :=
      (Polynomial.degree_sub_le R (P ^ 2 % P')).trans_lt (max_lt hR_deg hmod_deg)
    rw [hmul_eq] at hdeg_lhs
    exact not_lt_of_ge hdeg_lhs hdeg_rhs
  have hdm := EuclideanDomain.div_add_mod (P ^ 2) P'
  rw [hdiv_eq, mul_comm P' (qPoly a), add_comm] at hdm
  exact hdm

lemma eval_polyOf_sq_eq {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) (w : ℂ) :
    ((polyOf a) ^ 2 % (polyOf a).derivative).eval w +
      (polyOf a).derivative.eval w * (qPoly a).eval w = ((polyOf a).eval w) ^ 2 := by
  have h := congrArg (Polynomial.eval w) (polyOf_sq_mod_add_qPoly_mul_deriv hn a)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow] at h
  simpa only [mul_comm] using h

lemma hasDerivWithinAt_polyOf_eval {n : ℕ} (hn : 2 ≤ n)
    {y : ℝ → Fin (n - 1) → ℂ} {y' : Fin (n - 1) → ℂ}
    {φ : ℝ → ℂ} {φ' : ℂ} {s : Set ℝ} {t₀ : ℝ}
    (hy : HasDerivWithinAt y y' s t₀) (hφ : HasDerivWithinAt φ φ' s t₀) :
    HasDerivWithinAt (fun t => (polyOf (y t)).eval (φ t))
      ((polyOf y').eval (φ t₀) - (φ t₀) ^ n +
        (polyOf (y t₀)).derivative.eval (φ t₀) * φ') s t₀ := by
  have hev : ∀ t, (polyOf (y t)).eval (φ t) =
      (φ t) ^ n + ∑ k : Fin (n - 1), y t k * (φ t) ^ (k : ℕ) := by
    intro t
    unfold polyOf
    simp [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  simp_rw [hev]
  have hpow : HasDerivWithinAt (fun t => (φ t) ^ n)
      ((n : ℂ) * (φ t₀) ^ (n - 1) * φ') s t₀ := by
    have hp := (hasDerivAt_pow n (φ t₀)).comp_hasDerivWithinAt t₀ hφ
    refine hp.congr_deriv ?_
    ring
  have hyk : ∀ k : Fin (n - 1), HasDerivWithinAt (fun t => y t k) (y' k) s t₀ :=
    fun k => (hasDerivWithinAt_pi.mp hy) k
  have hterm : ∀ k : Fin (n - 1), HasDerivWithinAt (fun t => y t k * (φ t) ^ (k : ℕ))
      (y' k * (φ t₀) ^ (k : ℕ) + y t₀ k * ((k : ℕ) : ℂ) * (φ t₀) ^ ((k : ℕ) - 1) * φ') s t₀ := by
    intro k
    have hp := (hasDerivAt_pow (k : ℕ) (φ t₀)).comp_hasDerivWithinAt t₀ hφ
    refine ((hyk k).mul hp).congr_deriv ?_
    dsimp; ring
  have hsum := hpow.add (HasDerivWithinAt.fun_sum (u := Finset.univ) fun k _ => hterm k)
  refine hsum.congr_deriv ?_
  have hderiv_poly : (polyOf (y t₀)).derivative.eval (φ t₀) =
      (n : ℂ) * (φ t₀) ^ (n - 1) +
        ∑ k : Fin (n - 1), y t₀ k * ((k : ℕ) : ℂ) * (φ t₀) ^ ((k : ℕ) - 1) := by
    have hev0 : polyOf (y t₀) = X ^ n + ∑ k : Fin (n - 1), C (y t₀ k) * X ^ (k : ℕ) := rfl
    rw [hev0, derivative_add, derivative_X_pow, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    congr 1
    rw [derivative_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [derivative_C_mul_X_pow, eval_mul, eval_C, eval_pow, eval_X]
  have hy'_eval : (polyOf y').eval (φ t₀) - (φ t₀) ^ n =
      ∑ k : Fin (n - 1), y' k * (φ t₀) ^ (k : ℕ) := by
    unfold polyOf
    simp [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  rw [hderiv_poly, hy'_eval]
  simp only [add_mul, Finset.sum_mul, Finset.sum_add_distrib]
  ring

lemma polyOf_remCoeffs_eval_eq {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) (w : ℂ) :
    (polyOf (remCoeffs a)).eval w - w ^ n =
      ((polyOf a) ^ 2 % (polyOf a).derivative).eval w := by
  have hev1 : (polyOf (remCoeffs a)).eval w - w ^ n =
      ∑ k : Fin (n - 1), remCoeffs a k * w ^ (k : ℕ) := by
    unfold polyOf
    simp [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  have hR_deg : ((polyOf a) ^ 2 % (polyOf a).derivative).natDegree < n - 1 ∨
      (polyOf a) ^ 2 % (polyOf a).derivative = 0 := by
    let P' := (polyOf a).derivative
    have hPm : (polyOf a).Monic := monic_polyOf hn a
    have hPd : (polyOf a).natDegree = n := natDegree_polyOf hn a
    have hP'_deg : P'.natDegree = n - 1 := natDegree_derivative_of_monic hn hPm hPd
    have hP'_lc : P'.leadingCoeff = (n : ℂ) := leadingCoeff_derivative_of_monic hn hPm hPd
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hP'_ne : P' ≠ 0 := by
      intro h0
      rw [h0, Polynomial.leadingCoeff_zero] at hP'_lc
      exact hnC hP'_lc.symm
    by_cases h0 : (polyOf a) ^ 2 % P' = 0
    · exact Or.inr h0
    · left
      have hlt := Polynomial.degree_mod_lt ((polyOf a) ^ 2) hP'_ne
      rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hP'_ne, hP'_deg] at hlt
      exact_mod_cast hlt
  have hev2 : ((polyOf a) ^ 2 % (polyOf a).derivative).eval w =
      ∑ k : Fin (n - 1), ((polyOf a) ^ 2 % (polyOf a).derivative).coeff k * w ^ (k : ℕ) := by
    let R := (polyOf a) ^ 2 % (polyOf a).derivative
    rw [Polynomial.eval_eq_sum_range' (p := R) (n := n - 1)]
    · rw [Fin.sum_univ_eq_sum_range (fun k => R.coeff k * w ^ k)]
    · rcases hR_deg with hlt | h0
      · exact hlt
      · dsimp only [R]; rw [h0, Polynomial.natDegree_zero]; omega
  rw [hev1, hev2]
  refine Finset.sum_congr rfl fun k _ => rfl

lemma norm_polyOf_lower_bound {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ)
    {B : ℝ} (hB : ‖a‖ ≤ B) {M : ℝ} (hM : 0 ≤ M) {w : ℂ}
    (hw_ge : max 1 ((n - 1 : ℝ) * B + M + 1) ≤ ‖w‖) :
    M < ‖(polyOf a).eval w‖ := by
  have hw1 : 1 ≤ ‖w‖ := (le_max_left _ _).trans hw_ge
  have hw_gt : (n - 1 : ℝ) * B + M < ‖w‖ := by linarith [(le_max_right _ _).trans hw_ge]
  have hev : (polyOf a).eval w = w ^ n + ∑ k : Fin (n - 1), a k * w ^ (k : ℕ) := by
    unfold polyOf
    simp [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  have hle : ‖w‖ ^ n ≤ ‖(polyOf a).eval w‖ + ∑ k : Fin (n - 1), ‖a k‖ * ‖w‖ ^ (k : ℕ) := by
    calc ‖w‖ ^ n = ‖w ^ n‖ := (norm_pow w n).symm
      _ = ‖(polyOf a).eval w - ∑ k : Fin (n - 1), a k * w ^ (k : ℕ)‖ := by rw [hev, add_sub_cancel_right]
      _ ≤ ‖(polyOf a).eval w‖ + ‖∑ k : Fin (n - 1), a k * w ^ (k : ℕ)‖ := norm_sub_le _ _
      _ ≤ ‖(polyOf a).eval w‖ + ∑ k : Fin (n - 1), ‖a k * w ^ (k : ℕ)‖ := by gcongr; exact norm_sum_le _ _
      _ = ‖(polyOf a).eval w‖ + ∑ k : Fin (n - 1), ‖a k‖ * ‖w‖ ^ (k : ℕ) := by
          congr 1; exact Finset.sum_congr rfl fun k _ => by rw [norm_mul, norm_pow]
  have hsum_bd : ∑ k : Fin (n - 1), ‖a k‖ * ‖w‖ ^ (k : ℕ) ≤ (n - 1 : ℝ) * B * ‖w‖ ^ (n - 1) := by
    calc ∑ k : Fin (n - 1), ‖a k‖ * ‖w‖ ^ (k : ℕ)
        ≤ ∑ _k : Fin (n - 1), B * ‖w‖ ^ (n - 1) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hak : ‖a k‖ ≤ B := (norm_le_pi_norm a k).trans hB
          have hk_le : (k : ℕ) ≤ n - 1 := le_of_lt k.isLt
          exact mul_le_mul hak (pow_le_pow_right₀ hw1 hk_le) (pow_nonneg (norm_nonneg _) _) ((norm_nonneg a).trans hB)
      _ = (n - 1 : ℝ) * B * ‖w‖ ^ (n - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [Nat.cast_sub (by omega), Nat.cast_one]
          ring
  have hpow : ‖w‖ ^ n = ‖w‖ * ‖w‖ ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
  have h1 : 1 ≤ ‖w‖ ^ (n - 1) := one_le_pow₀ hw1
  nlinarith

lemma norm_mobius_eval_le_30 {β u : ℂ} (hβ : ‖β‖ ≤ 3 / 10) (hu : ‖u‖ ≤ 3) :
    1 / 10 ≤ ‖1 - β * u‖ ∧ ‖u / (1 - β * u)‖ ≤ 30 := by
  have hprod : ‖β * u‖ ≤ 9 / 10 := by
    rw [norm_mul]
    nlinarith [norm_nonneg β, norm_nonneg u]
  have hden : 1 / 10 ≤ ‖1 - β * u‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (β * u)
    rw [norm_one] at htri
    linarith
  refine ⟨hden, ?_⟩
  rw [norm_div]
  have hpos : 0 < ‖1 - β * u‖ := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith

lemma ode_sq_eq_mobius_signed {β u : ℂ} (hβ : ‖β‖ ≤ 3 / 10) (hu : ‖u‖ ≤ 3)
    {s₀ σ T : ℝ} (hT0 : 0 ≤ T) (h_in : ∀ s ∈ Icc (0 : ℝ) T, s₀ + σ * s ∈ Icc (0 : ℝ) 1)
    {w : ℝ → ℂ} (hw_cont : ContinuousOn w (Icc 0 T))
    (hw0 : w 0 = u / (1 - (s₀ : ℂ) * β * u))
    (hw_ode : ∀ s ∈ Icc 0 T, HasDerivWithinAt w ((σ : ℂ) * β * (w s) ^ 2) (Icc 0 T) s) :
    ∀ s ∈ Icc 0 T, w s = u / (1 - ((s₀ + σ * s : ℝ) : ℂ) * β * u) := by
  let m : ℝ → ℂ := fun s => u / (1 - ((s₀ + σ * s : ℝ) : ℂ) * β * u)
  have hm_bd : ∀ s ∈ Icc (0 : ℝ) T,
      ‖((s₀ + σ * s : ℝ) : ℂ) * β‖ ≤ 3 / 10 ∧
      1 / 10 ≤ ‖1 - ((s₀ + σ * s : ℝ) : ℂ) * β * u‖ ∧ ‖m s‖ ≤ 30 := by
    intro s hs
    have hmem := h_in s hs
    have hsβ : ‖((s₀ + σ * s : ℝ) : ℂ) * β‖ ≤ 3 / 10 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hmem.1]
      nlinarith [hmem.1, hmem.2, hβ, norm_nonneg β]
    obtain ⟨hd, hm⟩ := norm_mobius_eval_le_30 hsβ hu
    exact ⟨hsβ, hd, hm⟩
  have hm_ode : ∀ s ∈ Icc (0 : ℝ) T, HasDerivWithinAt m ((σ : ℂ) * β * (m s) ^ 2) (Icc 0 T) s := by
    intro s hs
    have hden : 1 - ((s₀ + σ * s : ℝ) : ℂ) * β * u ≠ 0 :=
      norm_ne_zero_iff.mp (by linarith [(hm_bd s hs).2.1])
    have hlin : HasDerivAt (fun t : ℝ => (1 : ℂ) - ((s₀ + σ * t : ℝ) : ℂ) * β * u)
        (-(σ : ℂ) * β * u) s := by
      have ht : HasDerivAt (fun t : ℝ => ((s₀ + σ * t : ℝ) : ℂ)) (σ : ℂ) s := by
        have h1 : HasDerivAt (fun t : ℝ => s₀ + σ * t) σ s :=
          by simpa using ((hasDerivAt_id s).const_mul σ).const_add s₀
        have h2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1
        exact h2.congr_deriv (by simp)
      refine ((hasDerivAt_const s (1 : ℂ)).sub ((ht.mul_const β).mul_const u)).congr_deriv ?_
      ring
    have hdiv := (hasDerivAt_const s u).div hlin hden
    refine hdiv.hasDerivWithinAt.congr_deriv ?_
    dsimp [m]
    field_simp [hden]
    ring
  have hm_cont : ContinuousOn m (Icc 0 T) := fun s hs => (hm_ode s hs).continuousWithinAt
  let A : Set ℝ := {s ∈ Icc 0 T | ∀ r ∈ Icc 0 s, w r = m r}
  have hm0 : m 0 = u / (1 - (s₀ : ℂ) * β * u) := by simp [m]
  have h0A : (0 : ℝ) ∈ A := by
    refine ⟨⟨le_rfl, hT0⟩, fun r hr => ?_⟩
    have hr0 : r = 0 := le_antisymm hr.2 hr.1
    subst hr0
    rw [hw0, hm0]
  have hA_bdd : BddAbove A := ⟨T, fun _ hx => hx.1.2⟩
  set t₀ := sSup A
  have ht₀_mem : t₀ ∈ Icc 0 T := ⟨le_csSup hA_bdd h0A, csSup_le ⟨0, h0A⟩ fun _ hx => hx.1.2⟩
  have ht₀_lt_eq : ∀ r ∈ Ico 0 t₀, w r = m r := by
    intro r hr
    obtain ⟨t, htA, hrt⟩ := exists_lt_of_lt_csSup ⟨0, h0A⟩ hr.2
    exact htA.2 r ⟨hr.1, hrt.le⟩
  have ht₀_pt : w t₀ = m t₀ := by
    rcases eq_or_lt_of_le ht₀_mem.1 with h0 | hpos
    · rw [← h0, hw0, hm0]
    · have hmem : Ico 0 t₀ ∈ 𝓝[<] t₀ := Ico_mem_nhdsLT hpos
      have hsub : Ico 0 t₀ ⊆ Icc 0 T := fun _ hx => ⟨hx.1, hx.2.le.trans ht₀_mem.2⟩
      have hle : 𝓝[<] t₀ ≤ 𝓝[Icc 0 T] t₀ :=
        le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (mem_of_superset hmem hsub))
      have hw_lim : Tendsto w (𝓝[<] t₀) (𝓝 (w t₀)) :=
        (hw_cont t₀ ht₀_mem).tendsto.mono_left hle
      have hm_lim : Tendsto m (𝓝[<] t₀) (𝓝 (m t₀)) :=
        (hm_cont t₀ ht₀_mem).tendsto.mono_left hle
      have hev : w =ᶠ[𝓝[<] t₀] m := Eventually.mono hmem ht₀_lt_eq
      exact tendsto_nhds_unique (hw_lim.congr' hev) hm_lim
  have ht₀_all : ∀ r ∈ Icc 0 t₀, w r = m r := by
    intro r hr
    rcases eq_or_lt_of_le hr.2 with rfl | hlt
    · exact ht₀_pt
    · exact ht₀_lt_eq r ⟨hr.1, hlt⟩
  by_cases ht₀_T : t₀ = T
  · rw [← ht₀_T]; exact ht₀_all
  have ht₀_lt_T : t₀ < T := lt_of_le_of_ne ht₀_mem.2 ht₀_T
  have hw₀_bd : ‖w t₀‖ ≤ 30 := by rw [ht₀_pt]; exact (hm_bd t₀ ht₀_mem).2.2
  have hcont_at : ContinuousWithinAt w (Icc 0 T) t₀ := hw_cont t₀ ht₀_mem
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.continuousWithinAt_iff.mp hcont_at 1 one_pos
  let δ : ℝ := min (δ₀ / 2) (T - t₀)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (sub_pos.mpr ht₀_lt_T)
  have ht₀δ_le : t₀ + δ ≤ T := by dsimp [δ]; linarith [min_le_right (δ₀ / 2) (T - t₀)]
  let w₁ : ℝ → ℂ := fun t => w (t₀ + t)
  let m₁ : ℝ → ℂ := fun t => m (t₀ + t)
  have hmem_Icc : ∀ t ∈ Icc (0 : ℝ) δ, t₀ + t ∈ Icc 0 T := fun t ht =>
    ⟨by linarith [ht₀_mem.1, ht.1], by linarith [ht.2, ht₀δ_le]⟩
  have hw₁_mem : ∀ t ∈ Icc (0 : ℝ) δ, w₁ t ∈ closedBall (0 : ℂ) 31 := by
    intro t ht
    rw [mem_closedBall_zero_iff]
    have hdist : dist (t₀ + t) t₀ < δ₀ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg ht.1]
      have : t ≤ δ₀ / 2 := ht.2.trans (min_le_left _ _)
      linarith
    have h1 := hδ₀_ball (hmem_Icc t ht) hdist
    rw [dist_eq_norm] at h1
    have htri : ‖w (t₀ + t)‖ ≤ ‖w (t₀ + t) - w t₀‖ + ‖w t₀‖ := by
      simpa using norm_add_le (w (t₀ + t) - w t₀) (w t₀)
    linarith
  have hm₁_mem : ∀ t ∈ Icc (0 : ℝ) δ, m₁ t ∈ closedBall (0 : ℂ) 31 := by
    intro t ht
    rw [mem_closedBall_zero_iff]
    exact (hm_bd (t₀ + t) (hmem_Icc t ht)).2.2.trans (by norm_num)
  let K : ℝ≥0 := ⟨2 * 31 * ((|σ| : ℝ) * (3 / 10)), by positivity⟩
  have hK : LipschitzOnWith K (fun z : ℂ => (σ : ℂ) * β * z ^ 2) (closedBall (0 : ℂ) 31) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [mem_closedBall_zero_iff] at hx hy
    rw [dist_eq_norm, dist_eq_norm]
    have hfact : (σ : ℂ) * β * x ^ 2 - (σ : ℂ) * β * y ^ 2 = (σ : ℂ) * β * (x + y) * (x - y) := by ring
    rw [hfact, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hxy : |σ| * ‖β‖ * ‖x + y‖ ≤ (K : ℝ) := by
      have h1 : |σ| * ‖β‖ ≤ |σ| * (3 / 10) := mul_le_mul_of_nonneg_left hβ (abs_nonneg _)
      have h2 : ‖x + y‖ ≤ 62 := (norm_add_le x y).trans (by linarith)
      calc |σ| * ‖β‖ * ‖x + y‖ ≤ (|σ| * (3 / 10)) * 62 :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = (K : ℝ) := by dsimp only [K]; change _ = 2 * 31 * (|σ| * (3 / 10)); ring
    exact mul_le_mul_of_nonneg_right hxy (norm_nonneg _)
  have hw₁_cont : ContinuousOn w₁ (Icc 0 δ) :=
    hw_cont.comp (continuous_const.add continuous_id).continuousOn hmem_Icc
  have hm₁_cont : ContinuousOn m₁ (Icc 0 δ) :=
    hm_cont.comp (continuous_const.add continuous_id).continuousOn hmem_Icc
  have hw₁_ode : ∀ t ∈ Ico (0 : ℝ) δ, HasDerivWithinAt w₁ ((σ : ℂ) * β * (w₁ t) ^ 2) (Ici t) t :=
    fun t ht => hasDerivWithinAt_shift_Ici ht₀_mem.1 ht₀δ_le ht
      (hw_ode (t₀ + t) (hmem_Icc t (Ico_subset_Icc_self ht)))
  have hm₁_ode : ∀ t ∈ Ico (0 : ℝ) δ, HasDerivWithinAt m₁ ((σ : ℂ) * β * (m₁ t) ^ 2) (Ici t) t :=
    fun t ht => hasDerivWithinAt_shift_Ici ht₀_mem.1 ht₀δ_le ht
      (hm_ode (t₀ + t) (hmem_Icc t (Ico_subset_Icc_self ht)))
  have hdist := dist_le_of_trajectories_ODE_of_mem (v := fun _ z => (σ : ℂ) * β * z ^ 2)
    (s := fun _ => closedBall (0 : ℂ) 31) (fun _ _ => hK)
    hw₁_cont hw₁_ode (fun t ht => hw₁_mem t (Ico_subset_Icc_self ht))
    hm₁_cont hm₁_ode (fun t ht => hm₁_mem t (Ico_subset_Icc_self ht))
    (show dist (w₁ 0) (m₁ 0) ≤ 0 by simp [w₁, m₁, ht₀_pt])
  have hmem_top : t₀ + δ ∈ A := by
    refine ⟨⟨by linarith [ht₀_mem.1], ht₀δ_le⟩, fun r hr => ?_⟩
    rcases le_or_gt r t₀ with hle | hgt
    · exact ht₀_all r ⟨hr.1, hle⟩
    · have ht_mem : r - t₀ ∈ Icc (0 : ℝ) δ := ⟨by linarith, by linarith [hr.2]⟩
      have hd0 : dist (w₁ (r - t₀)) (m₁ (r - t₀)) ≤ 0 := by
        simpa only [zero_mul] using hdist (r - t₀) ht_mem
      have heq : w₁ (r - t₀) = m₁ (r - t₀) := dist_le_zero.mp hd0
      simpa [w₁, m₁, add_sub_cancel] using heq
  have hle_sup := le_csSup hA_bdd hmem_top
  linarith

end QPolyAndHolomorphicFlow


section PhiExistenceAndHolomorphicity

open Erdos114MobiusH2 CurvH3R1H2Helpers

lemma y_raw_smul_eq_a {n : ℕ} (hn : 2 ≤ n) (R_coeff : ℝ) (a : ℂ → Fin (n - 1) → ℂ)
    (y_raw : ℂ → ℝ → Fin (n - 1) → ℂ)
    (hy0 : ∀ β ∈ closedBall (0 : ℂ) (11 / 20), y_raw β 0 = coeffsOf n (polyOf (a 0)))
    (hy1 : ∀ β ∈ closedBall (0 : ℂ) (11 / 20), y_raw β 1 = a β)
    (hy_bd : ∀ β ∈ closedBall (0 : ℂ) (11 / 20), ∀ s ∈ Icc (0 : ℝ) 1, ‖y_raw β s‖ ≤ R_coeff)
    (hy_ode : ∀ β ∈ closedBall (0 : ℂ) (11 / 20), ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (y_raw β) (β • remCoeffs (y_raw β s)) (Icc 0 1) s)
    {β : ℂ} (hβ : β ∈ closedBall (0 : ℂ) (11 / 20))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    y_raw β s = a ((s : ℂ) * β) := by
  have hsβ : (s : ℂ) * β ∈ closedBall (0 : ℂ) (11 / 20) := by
    rw [mem_closedBall_zero_iff] at hβ ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    nlinarith [hs.1, hs.2, hβ, norm_nonneg β]
  let u : ℝ → Fin (n - 1) → ℂ := fun t => y_raw β (s * t)
  let v : ℝ → Fin (n - 1) → ℂ := fun t => y_raw ((s : ℂ) * β) t
  have hst_mem : ∀ t ∈ Icc (0 : ℝ) 1, s * t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨mul_nonneg hs.1 ht.1, mul_le_one₀ hs.2 ht.1 ht.2⟩
  have hu0 : u 0 = v 0 := by
    simp only [u, v, mul_zero, hy0 β hβ, hy0 _ hsβ]
  have hu_mem : ∀ t ∈ Icc (0 : ℝ) 1, u t ∈ closedBall (0 : Fin (n - 1) → ℂ) R_coeff :=
    fun t ht => mem_closedBall_zero_iff.mpr (hy_bd β hβ _ (hst_mem t ht))
  have hv_mem : ∀ t ∈ Icc (0 : ℝ) 1, v t ∈ closedBall (0 : Fin (n - 1) → ℂ) R_coeff :=
    fun t ht => mem_closedBall_zero_iff.mpr (hy_bd _ hsβ t ht)
  have hu_ode : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt u (((s : ℂ) * β) • remCoeffs (u t)) (Ici t) t := by
    intro t ht
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simp only [u, zero_mul, Complex.ofReal_zero, zero_smul]
      exact (hasDerivWithinAt_const t (Ici t) (y_raw β 0))
    · have hsc : HasDerivWithinAt (fun r : ℝ => s * r) s (Ici t) t :=
        by simpa using (hasDerivWithinAt_id t (Ici t)).const_mul s
      have hnhds : Icc 0 1 ∈ 𝓝[Ici (s * t)] (s * t) := by
        refine mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, mem_Iio.mpr (by nlinarith [ht.2, hs.2]), ?_⟩
        rintro x ⟨hx1, hx2⟩
        exact ⟨by nlinarith [hs.1, ht.1, mem_Ici.mp hx2], (mem_Iio.mp hx1).le⟩
      have hy_ici := (hy_ode β hβ (s * t) (hst_mem t (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin hnhds
      have hcomp := hy_ici.scomp t hsc fun r hr => by
        rw [mem_Ici] at hr ⊢
        exact mul_le_mul_of_nonneg_left hr hs.1
      refine hcomp.congr_deriv ?_
      change s • (β • remCoeffs (u t)) = ((s : ℂ) * β) • remCoeffs (u t)
      rw [← Complex.coe_smul]
      simp [smul_smul]
  have hv_ode : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt v (((s : ℂ) * β) • remCoeffs (v t)) (Ici t) t :=
    fun t ht => hasDerivWithinAt_Ici_of_Icc ht (hy_ode _ hsβ t (Ico_subset_Icc_self ht))
  have hu_cont : ContinuousOn u (Icc 0 1) :=
    ContinuousOn.comp (fun t ht => (hy_ode β hβ t ht).continuousWithinAt)
      (continuous_const.mul continuous_id).continuousOn hst_mem
  have hv_cont : ContinuousOn v (Icc 0 1) := fun t ht => (hy_ode _ hsβ t ht).continuousWithinAt
  obtain ⟨K, hK⟩ := lipschitzOnWith_closedBall_of_contDiff
    (contDiff1_remCoeffs hn) (0 : Fin (n - 1) → ℂ) R_coeff
  let K' : ℝ≥0 := K
  have hK' : LipschitzOnWith K' (fun x => ((s : ℂ) * β) • remCoeffs (n := n) x) (closedBall (0 : Fin (n - 1) → ℂ) R_coeff) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul]
    have hsb1 : ‖(s : ℂ) * β‖ ≤ 1 := by
      have h1 : ‖(s : ℂ) * β‖ ≤ 11 / 20 := mem_closedBall_zero_iff.mp hsβ
      linarith
    have hl := hK.dist_le_mul x hx y hy
    rw [dist_eq_norm, dist_eq_norm] at hl
    calc ‖(s : ℂ) * β‖ * ‖remCoeffs x - remCoeffs y‖ ≤ 1 * ((K : ℝ) * ‖x - y‖) :=
          mul_le_mul hsb1 hl (norm_nonneg _) zero_le_one
      _ = (K' : ℝ) * ‖x - y‖ := one_mul _
  have hdist := dist_le_of_trajectories_ODE_of_mem (v := fun _ x => ((s : ℂ) * β) • remCoeffs (n := n) x)
    (s := fun _ => closedBall (0 : Fin (n - 1) → ℂ) R_coeff) (fun _ _ => hK')
    hu_cont hu_ode (fun t ht => hu_mem t (Ico_subset_Icc_self ht))
    hv_cont hv_ode (fun t ht => hv_mem t (Ico_subset_Icc_self ht))
    (show dist (u 0) (v 0) ≤ 0 by rw [hu0, dist_self])
  have h1 := dist_le_zero.mp (by simpa only [zero_mul] using hdist 1 (right_mem_Icc.mpr zero_le_one))
  simpa [u, v, mul_one, hy1 _ hsβ] using h1

lemma q_flow_exists_signed {n : ℕ} (hn : 2 ≤ n) (R_coeff : ℝ) (hR_pos : 0 < R_coeff)
    (a : ℂ → Fin (n - 1) → ℂ)
    (ha_cont : ContinuousOn a (closedBall (0 : ℂ) (3 / 10)))
    (ha_bd : ∀ β ∈ closedBall (0 : ℂ) (3 / 10), ‖a β‖ ≤ R_coeff)
    (ha_ode : ∀ β ∈ closedBall (0 : ℂ) (3 / 10), ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t : ℝ => a ((t : ℂ) * β)) (β • remCoeffs (a ((s : ℂ) * β))) (Icc 0 1) s)
    {β : ℂ} (hβ : β ∈ closedBall (0 : ℂ) (3 / 10))
    {s₀ σ : ℝ} (hσ : |σ| ≤ 1) (h_in : ∀ s ∈ Icc (0 : ℝ) 1, s₀ + σ * s ∈ Icc (0 : ℝ) 1)
    {z₀ u : ℂ} (hu : ‖u‖ ≤ 3)
    (hz₀ : (polyOf (a ((s₀ : ℂ) * β))).eval z₀ = u / (1 - (s₀ : ℂ) * β * u)) :
    let R_Φ : ℝ := max 1 ((n - 1 : ℝ) * R_coeff + 31)
    ∃ φ : ℝ → ℂ, φ 0 = z₀ ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ‖φ s‖ ≤ R_Φ) ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt φ ((σ : ℂ) * β * (qPoly (a (((s₀ + σ * s : ℝ) : ℂ) * β))).eval (φ s)) (Icc 0 1) s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        (polyOf (a (((s₀ + σ * s : ℝ) : ℂ) * β))).eval (φ s) =
          u / (1 - ((s₀ + σ * s : ℝ) : ℂ) * β * u)) := by
  intro R_Φ
  have hβ_n : ‖β‖ ≤ 3 / 10 := mem_closedBall_zero_iff.mp hβ
  have hR_Φ_ge : max 1 ((n - 1 : ℝ) * R_coeff + 30 + 1) ≤ R_Φ := by
    dsimp only [R_Φ]; exact max_le_max le_rfl (by linarith)
  let R_box : ℝ := R_Φ + 1
  let B_prod : ℝ := max R_coeff R_box
  have hcont_q : Continuous (fun p : (Fin (n - 1) → ℂ) × ℂ => (qPoly p.1).eval p.2) :=
    (contDiff_qPoly_eval hn).continuous
  obtain ⟨M_q, hM_q⟩ := (isCompact_closedBall (0 : (Fin (n - 1) → ℂ) × ℂ) B_prod).exists_bound_of_continuousOn
    hcont_q.continuousOn
  obtain ⟨K_q, hK_q⟩ := lipschitzOnWith_closedBall_of_contDiff
    ((contDiff_qPoly_eval hn).of_le one_le_two) (0 : (Fin (n - 1) → ℂ) × ℂ) B_prod
  let L_vf : ℝ≥0 := ⟨max M_q 1, by positivity⟩
  let N : ℕ := Nat.ceil (L_vf : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  have hN_ge : (L_vf : ℝ) ≤ N := le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_succ _)
  have hs₀_mem : s₀ ∈ Icc (0 : ℝ) 1 := by simpa using h_in 0 (left_mem_Icc.mpr zero_le_one)
  have hs₀β : (s₀ : ℂ) * β ∈ closedBall (0 : ℂ) (3 / 10) := by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs₀_mem.1]
    nlinarith [hs₀_mem.2, norm_nonneg β]
  have hz₀_bd : ‖z₀‖ ≤ R_Φ := by
    by_contra hgt
    rw [not_le] at hgt
    have hgt30 := norm_polyOf_lower_bound hn (a ((s₀ : ℂ) * β)) (ha_bd _ hs₀β) (by norm_num : (0 : ℝ) ≤ 30) (hR_Φ_ge.trans hgt.le)
    have h30 : ‖u / (1 - (s₀ : ℂ) * β * u)‖ ≤ 30 := (norm_mobius_eval_le_30 (mem_closedBall_zero_iff.mp hs₀β) hu).2
    rw [hz₀] at hgt30
    linarith
  let vf : ℝ → ℂ → ℂ := fun s w => (σ : ℂ) * β * (qPoly (a (((s₀ + σ * s : ℝ) : ℂ) * β))).eval w
  have ha_t_mem : ∀ s ∈ Icc (0 : ℝ) 1, ((s₀ + σ * s : ℝ) : ℂ) * β ∈ closedBall (0 : ℂ) (3 / 10) := by
    intro s hs
    have hm := h_in s hs
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hm.1]
    nlinarith [hm.2, norm_nonneg β]
  have ha_t_cont : ContinuousOn (fun s : ℝ => a (((s₀ + σ * s : ℝ) : ℂ) * β)) (Icc 0 1) := by
    refine ha_cont.comp ?_ (fun s hs => ha_t_mem s hs)
    exact (Complex.continuous_ofReal.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
      continuous_const |>.continuousOn
  have ha_t_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t : ℝ => a (((s₀ + σ * t : ℝ) : ℂ) * β))
        ((((σ : ℂ) * β) • remCoeffs (a (((s₀ + σ * s : ℝ) : ℂ) * β)))) (Icc 0 1) s := by
    intro s hs
    have hd_aff : HasDerivAt (fun t : ℝ => s₀ + σ * t) σ s :=
      ((hasDerivAt_const s s₀).add ((hasDerivAt_id s).const_mul σ)).congr_deriv (by ring)
    have hcomp := (ha_ode β hβ (s₀ + σ * s) (h_in s hs)).scomp s hd_aff.hasDerivWithinAt
      (fun t ht => h_in t ht)
    refine hcomp.congr_deriv ?_
    change σ • (β • remCoeffs (a (((s₀ + σ * s : ℝ) : ℂ) * β))) = _
    rw [← Complex.coe_smul, smul_smul]
  have hstep : ∀ k : ℕ, k ≤ N →
      ∃ φ : ℝ → ℂ, φ 0 = z₀ ∧
        (∀ s ∈ Icc (0 : ℝ) ((k : ℝ) / (N : ℝ)), ‖φ s‖ ≤ R_Φ) ∧
        (∀ s ∈ Icc (0 : ℝ) ((k : ℝ) / (N : ℝ)),
          HasDerivWithinAt φ (vf s (φ s)) (Icc 0 ((k : ℝ) / (N : ℝ))) s) ∧
        (∀ s ∈ Icc (0 : ℝ) ((k : ℝ) / (N : ℝ)),
          (polyOf (a (((s₀ + σ * s : ℝ) : ℂ) * β))).eval (φ s) =
            u / (1 - ((s₀ + σ * s : ℝ) : ℂ) * β * u)) := by
    intro k hkN
    induction k with
    | zero =>
      refine ⟨fun _ => z₀, rfl, fun _ _ => hz₀_bd, fun s hs => ?_, fun s hs => ?_⟩
      · simp only [Nat.cast_zero, zero_div] at hs ⊢
        have hs0 : s = 0 := le_antisymm hs.2 hs.1
        subst hs0
        exact hasDerivWithinAt_singleton_any _ _ 0
      · simp only [Nat.cast_zero, zero_div] at hs
        have hs0 : s = 0 := le_antisymm hs.2 hs.1
        subst hs0
        simpa using hz₀
    | succ k ih =>
      obtain ⟨φ_prev, hφ0, hφ_bd, hφ_ode, _⟩ := ih (Nat.le_of_succ_le hkN)
      let tmin : ℝ := (k : ℝ) / (N : ℝ)
      let tmax : ℝ := ((k + 1 : ℕ) : ℝ) / (N : ℝ)
      have ht_le : tmin ≤ tmax := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (Nat.cast_nonneg N)
      have ht0_mem : 0 ≤ tmin := div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N)
      have htmax_le1 : tmax ≤ 1 := by
        dsimp [tmax]; rw [div_le_one (by positivity)]; exact_mod_cast hkN
      let t₀ : Icc tmin tmax := ⟨tmin, left_mem_Icc.mpr ht_le⟩
      let x₀ : ℂ := φ_prev tmin
      have hx₀_bd : ‖x₀‖ ≤ R_Φ := hφ_bd tmin ⟨ht0_mem, le_rfl⟩
      have hball_sub : closedBall x₀ ((1 : ℝ≥0) : ℝ) ⊆ closedBall (0 : ℂ) R_box := by
        intro z hz
        rw [mem_closedBall_iff_norm] at hz
        rw [mem_closedBall_zero_iff]
        have htri : ‖z‖ ≤ ‖z - x₀‖ + ‖x₀‖ := by simpa using norm_add_le (z - x₀) x₀
        dsimp [R_box]; change ‖z - x₀‖ ≤ 1 at hz; linarith
      have hsub_Icc : Icc tmin tmax ⊆ Icc (0 : ℝ) 1 := fun s hs => ⟨ht0_mem.trans hs.1, hs.2.trans htmax_le1⟩
      have hPL : IsPicardLindelof vf t₀ x₀ 1 0 L_vf K_q := {
        lipschitzOnWith := fun s hs => by
          refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
          rw [dist_eq_norm, dist_eq_norm]
          dsimp [vf]
          have hmem_x : (a (((s₀ + σ * s : ℝ) : ℂ) * β), x) ∈ closedBall (0 : (Fin (n - 1) → ℂ) × ℂ) B_prod := by
            rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
            exact ⟨(ha_bd _ (ha_t_mem s (hsub_Icc hs))).trans (le_max_left _ _),
              (mem_closedBall_zero_iff.mp (hball_sub hx)).trans (le_max_right _ _)⟩
          have hmem_y : (a (((s₀ + σ * s : ℝ) : ℂ) * β), y) ∈ closedBall (0 : (Fin (n - 1) → ℂ) × ℂ) B_prod := by
            rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
            exact ⟨(ha_bd _ (ha_t_mem s (hsub_Icc hs))).trans (le_max_left _ _),
              (mem_closedBall_zero_iff.mp (hball_sub hy)).trans (le_max_right _ _)⟩
          have hl := hK_q.dist_le_mul _ hmem_x _ hmem_y
          rw [dist_eq_norm, dist_eq_norm, Prod.mk_sub_mk, Prod.norm_mk, sub_self, norm_zero,
            max_eq_right (norm_nonneg _)] at hl
          have hfact : (σ : ℂ) * β * (qPoly (a (((s₀ + σ * s : ℝ) : ℂ) * β))).eval x -
              (σ : ℂ) * β * (qPoly (a (((s₀ + σ * s : ℝ) : ℂ) * β))).eval y =
              (σ : ℂ) * β * ((qPoly (a (((s₀ + σ * s : ℝ) : ℂ) * β))).eval x -
                (qPoly (a (((s₀ + σ * s : ℝ) : ℂ) * β))).eval y) := by ring
          rw [hfact, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hsb1 : |σ| * ‖β‖ ≤ 1 := by nlinarith [abs_nonneg σ, norm_nonneg β]
          calc |σ| * ‖β‖ * ‖(qPoly _).eval x - (qPoly _).eval y‖
              ≤ 1 * ((K_q : ℝ) * ‖x - y‖) := mul_le_mul hsb1 hl (norm_nonneg _) zero_le_one
            _ = (K_q : ℝ) * ‖x - y‖ := one_mul _
        continuousOn := fun w _ => by
          have h1 : ContinuousOn (fun s => (qPoly (a (((s₀ + σ * s : ℝ) : ℂ) * β))).eval w) (Icc tmin tmax) :=
            hcont_q.comp_continuousOn ((ha_t_cont.mono hsub_Icc).prodMk continuousOn_const)
          exact continuousOn_const.mul h1
        norm_le := fun s hs x hx => by
          dsimp [vf]
          have hmem_x : (a (((s₀ + σ * s : ℝ) : ℂ) * β), x) ∈ closedBall (0 : (Fin (n - 1) → ℂ) × ℂ) B_prod := by
            rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
            exact ⟨(ha_bd _ (ha_t_mem s (hsub_Icc hs))).trans (le_max_left _ _),
              (mem_closedBall_zero_iff.mp (hball_sub hx)).trans (le_max_right _ _)⟩
          have hm1 := hM_q _ hmem_x
          simp only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hm1
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hsb1 : |σ| * ‖β‖ ≤ 1 := by nlinarith [abs_nonneg σ, norm_nonneg β]
          calc |σ| * ‖β‖ * ‖(qPoly _).eval x‖ ≤ 1 * (L_vf : ℝ) :=
                mul_le_mul hsb1 (hm1.trans (le_max_left _ _)) (norm_nonneg _) zero_le_one
            _ = (L_vf : ℝ) := one_mul _
        mul_max_le := by
          have hsub : max (tmax - t₀) (t₀ - tmin) = 1 / (N : ℝ) := by
            dsimp [t₀, tmin, tmax]
            have h1 : ((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by push_cast; ring
            rw [h1, sub_self, max_eq_left (by positivity)]
          rw [hsub]
          have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
          calc (L_vf : ℝ) * (1 / (N : ℝ)) = (L_vf : ℝ) / (N : ℝ) := by ring
            _ ≤ 1 := (div_le_one hN0).mpr hN_ge
            _ = ((1 : ℝ≥0) : ℝ) - ((0 : ℝ≥0) : ℝ) := by norm_num
      }
      obtain ⟨α, hα0, hα_ode⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
      let φ_new : ℝ → ℂ := fun s => if s ≤ tmin then φ_prev s else α s
      have hφ_patch := hasDerivWithinAt_patch ht0_mem ht_le hα0.symm hφ_ode hα_ode
      have hφ_cont : ContinuousOn φ_new (Icc 0 tmax) := fun s hs => (hφ_patch s hs).continuousWithinAt
      have hφ_new0 : φ_new 0 = z₀ := by dsimp [φ_new]; rw [if_pos ht0_mem, hφ0]
      let w : ℝ → ℂ := fun s => (polyOf (a (((s₀ + σ * s : ℝ) : ℂ) * β))).eval (φ_new s)
      have hw_ode : ∀ s ∈ Icc (0 : ℝ) tmax, HasDerivWithinAt w ((σ : ℂ) * β * (w s) ^ 2) (Icc 0 tmax) s := by
        intro s hs
        have hsub_t : Icc (0 : ℝ) tmax ⊆ Icc (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans htmax_le1⟩
        have ha_d := (ha_t_deriv s (hsub_t hs)).mono hsub_t
        have hcomp := hasDerivWithinAt_polyOf_eval hn ha_d (hφ_patch s hs)
        refine hcomp.congr_deriv ?_
        have h1 : (polyOf (((σ : ℂ) * β) • remCoeffs (a (((s₀ + σ * s : ℝ) : ℂ) * β)))).eval (φ_new s) -
            (φ_new s) ^ n =
            (σ : ℂ) * β * ((polyOf (a (((s₀ + σ * s : ℝ) : ℂ) * β)) ^ 2 %
              (polyOf (a (((s₀ + σ * s : ℝ) : ℂ) * β))).derivative).eval (φ_new s)) := by
          have hev_l : (polyOf (((σ : ℂ) * β) • remCoeffs (a (((s₀ + σ * s : ℝ) : ℂ) * β)))).eval (φ_new s) -
              (φ_new s) ^ n =
              (σ : ℂ) * β * ((polyOf (remCoeffs (a (((s₀ + σ * s : ℝ) : ℂ) * β)))).eval (φ_new s) -
                (φ_new s) ^ n) := by
            unfold polyOf
            simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
              Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
              Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hev_l, polyOf_remCoeffs_eval_eq hn]
        rw [h1]
        dsimp [w, vf]
        have hsq := eval_polyOf_sq_eq hn (a (((s₀ + σ * s : ℝ) : ℂ) * β)) (φ_new s)
        linear_combination (σ : ℂ) * β * hsq
      have hw_cont : ContinuousOn w (Icc 0 tmax) := fun s hs => (hw_ode s hs).continuousWithinAt
      have hw_eq := ode_sq_eq_mobius_signed hβ_n hu (ht0_mem.trans ht_le) (fun s hs => h_in s ⟨hs.1, hs.2.trans htmax_le1⟩)
        hw_cont (by simpa [w, hφ_new0] using hz₀) hw_ode
      have hφ_bd_new : ∀ s ∈ Icc (0 : ℝ) tmax, ‖φ_new s‖ ≤ R_Φ := by
        intro s hs
        by_contra hgt
        rw [not_le] at hgt
        have hs_mem := ha_t_mem s ⟨hs.1, hs.2.trans htmax_le1⟩
        have hgt30 := norm_polyOf_lower_bound hn (a (((s₀ + σ * s : ℝ) : ℂ) * β))
          (ha_bd _ hs_mem) (by norm_num : (0 : ℝ) ≤ 30) (hR_Φ_ge.trans hgt.le)
        have h30 : ‖w s‖ ≤ 30 := by
          rw [hw_eq s hs]
          exact (norm_mobius_eval_le_30 (mem_closedBall_zero_iff.mp hs_mem) hu).2
        change 30 < ‖w s‖ at hgt30
        linarith
      exact ⟨φ_new, hφ_new0, hφ_bd_new, hφ_patch, hw_eq⟩
  obtain ⟨φ, hφ0, hφ_bd, hφ_ode, hφ_eval⟩ := hstep N le_rfl
  have hNN : (N : ℝ) / (N : ℝ) = 1 := div_self (Nat.cast_ne_zero.mpr hN_pos.ne')
  rw [hNN] at hφ_bd hφ_ode hφ_eval
  exact ⟨φ, hφ0, hφ_bd, hφ_ode, hφ_eval⟩

/-- Uniqueness / Lipschitz dependence on initial value & parameter for the `qPoly` flow. -/
lemma q_flow_lipschitz_data {n : ℕ} (hn : 2 ≤ n) (R_coeff : ℝ)
    (a : ℂ → Fin (n - 1) → ℂ)
    (ha_cont : ContinuousOn a (closedBall (0 : ℂ) (3 / 10)))
    (ha_bd : ∀ β ∈ closedBall (0 : ℂ) (3 / 10), ‖a β‖ ≤ R_coeff)
    (ha_lip : ∃ L_a : ℝ≥0, LipschitzOnWith L_a a (closedBall (0 : ℂ) (3 / 10))) :
    let R_Φ : ℝ := max 1 ((n - 1 : ℝ) * R_coeff + 31)
    ∃ (K_w : ℝ≥0) (C_β : ℝ), 0 ≤ C_β ∧
      (∀ β ∈ closedBall (0 : ℂ) (3 / 10), ∀ s ∈ Icc (0 : ℝ) 1,
        LipschitzOnWith K_w (fun w : ℂ => β * (qPoly (a ((s : ℂ) * β))).eval w) (closedBall (0 : ℂ) R_Φ)) ∧
      (∀ β₁ ∈ closedBall (0 : ℂ) (3 / 10), ∀ β₂ ∈ closedBall (0 : ℂ) (3 / 10),
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ closedBall (0 : ℂ) R_Φ,
          ‖β₁ * (qPoly (a ((s : ℂ) * β₁))).eval w - β₂ * (qPoly (a ((s : ℂ) * β₂))).eval w‖ ≤
            C_β * ‖β₁ - β₂‖) := by
  intro R_Φ
  obtain ⟨L_a, hL_a⟩ := ha_lip
  let B_prod : ℝ := max R_coeff R_Φ
  have hcont_q : Continuous (fun p : (Fin (n - 1) → ℂ) × ℂ => (qPoly p.1).eval p.2) :=
    (contDiff_qPoly_eval hn).continuous
  obtain ⟨M_q, hM_q⟩ := (isCompact_closedBall (0 : (Fin (n - 1) → ℂ) × ℂ) B_prod).exists_bound_of_continuousOn
    hcont_q.continuousOn
  obtain ⟨K_q, hK_q⟩ := lipschitzOnWith_closedBall_of_contDiff
    ((contDiff_qPoly_eval hn).of_le one_le_two) (0 : (Fin (n - 1) → ℂ) × ℂ) B_prod
  have hM_q_nn : 0 ≤ M_q := (norm_nonneg _).trans (hM_q 0 (mem_closedBall_zero_iff.mpr (by
    rw [norm_zero]; exact le_trans (le_trans zero_le_one (le_max_left _ _)) (le_max_right _ _))))
  let C_β : ℝ := max M_q 0 + (3 / 10) * (K_q : ℝ) * (L_a : ℝ)
  refine ⟨K_q, C_β, by positivity, ?_, ?_⟩
  · intro β hβ s hs
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have hsβ : (s : ℂ) * β ∈ closedBall (0 : ℂ) (3 / 10) := by
      rw [mem_closedBall_zero_iff] at hβ ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      nlinarith [hs.1, hs.2, hβ, norm_nonneg β]
    have hmx : (a ((s : ℂ) * β), x) ∈ closedBall (0 : (Fin (n - 1) → ℂ) × ℂ) B_prod := by
      rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
      exact ⟨(ha_bd _ hsβ).trans (le_max_left _ _), (mem_closedBall_zero_iff.mp hx).trans (le_max_right _ _)⟩
    have hmy : (a ((s : ℂ) * β), y) ∈ closedBall (0 : (Fin (n - 1) → ℂ) × ℂ) B_prod := by
      rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
      exact ⟨(ha_bd _ hsβ).trans (le_max_left _ _), (mem_closedBall_zero_iff.mp hy).trans (le_max_right _ _)⟩
    have hl := hK_q.dist_le_mul _ hmx _ hmy
    rw [dist_eq_norm, dist_eq_norm, Prod.mk_sub_mk, Prod.norm_mk, sub_self, norm_zero,
      max_eq_right (norm_nonneg _)] at hl
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul]
    have hβ1 : ‖β‖ ≤ 1 := (mem_closedBall_zero_iff.mp hβ).trans (by norm_num)
    calc ‖β‖ * ‖(qPoly _).eval x - (qPoly _).eval y‖ ≤ 1 * ((K_q : ℝ) * ‖x - y‖) :=
          mul_le_mul hβ1 hl (norm_nonneg _) zero_le_one
      _ = (K_q : ℝ) * ‖x - y‖ := one_mul _
  · intro β₁ hβ₁ β₂ hβ₂ s hs w hw
    have hsβ₁ : (s : ℂ) * β₁ ∈ closedBall (0 : ℂ) (3 / 10) := by
      rw [mem_closedBall_zero_iff] at hβ₁ ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      nlinarith [hs.1, hs.2, hβ₁, norm_nonneg β₁]
    have hsβ₂ : (s : ℂ) * β₂ ∈ closedBall (0 : ℂ) (3 / 10) := by
      rw [mem_closedBall_zero_iff] at hβ₂ ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      nlinarith [hs.1, hs.2, hβ₂, norm_nonneg β₂]
    have hm1 : (a ((s : ℂ) * β₁), w) ∈ closedBall (0 : (Fin (n - 1) → ℂ) × ℂ) B_prod := by
      rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
      exact ⟨(ha_bd _ hsβ₁).trans (le_max_left _ _), (mem_closedBall_zero_iff.mp hw).trans (le_max_right _ _)⟩
    have hm2 : (a ((s : ℂ) * β₂), w) ∈ closedBall (0 : (Fin (n - 1) → ℂ) × ℂ) B_prod := by
      rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
      exact ⟨(ha_bd _ hsβ₂).trans (le_max_left _ _), (mem_closedBall_zero_iff.mp hw).trans (le_max_right _ _)⟩
    have hq_bd := hM_q _ hm1
    simp only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hq_bd
    have hl := hK_q.dist_le_mul _ hm1 _ hm2
    rw [dist_eq_norm, dist_eq_norm, Prod.mk_sub_mk, Prod.norm_mk, sub_self, norm_zero,
      max_eq_left (norm_nonneg _)] at hl
    have ha_d := hL_a.dist_le_mul _ hsβ₁ _ hsβ₂
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1] at ha_d
    have hsplit : β₁ * (qPoly (a ((s : ℂ) * β₁))).eval w - β₂ * (qPoly (a ((s : ℂ) * β₂))).eval w =
        (β₁ - β₂) * (qPoly (a ((s : ℂ) * β₁))).eval w +
          β₂ * ((qPoly (a ((s : ℂ) * β₁))).eval w - (qPoly (a ((s : ℂ) * β₂))).eval w) := by ring
    rw [hsplit]
    have h1 : ‖(β₁ - β₂) * (qPoly (a ((s : ℂ) * β₁))).eval w‖ ≤ max M_q 0 * ‖β₁ - β₂‖ := by
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hq_bd.trans (le_max_left _ _)) (norm_nonneg _)
    have h2 : ‖β₂ * ((qPoly (a ((s : ℂ) * β₁))).eval w - (qPoly (a ((s : ℂ) * β₂))).eval w)‖ ≤
        (3 / 10) * (K_q : ℝ) * (L_a : ℝ) * ‖β₁ - β₂‖ := by
      rw [norm_mul]
      have hβ₂_n : ‖β₂‖ ≤ 3 / 10 := mem_closedBall_zero_iff.mp hβ₂
      have hq_diff : ‖(qPoly (a ((s : ℂ) * β₁))).eval w - (qPoly (a ((s : ℂ) * β₂))).eval w‖ ≤
          (K_q : ℝ) * ((L_a : ℝ) * ‖β₁ - β₂‖) := by
        refine hl.trans (mul_le_mul_of_nonneg_left (ha_d.trans ?_) K_q.coe_nonneg)
        exact mul_le_mul_of_nonneg_left (by nlinarith [hs.2, norm_nonneg (β₁ - β₂)]) L_a.coe_nonneg
      calc ‖β₂‖ * ‖(qPoly _).eval w - (qPoly _).eval w‖
          ≤ (3 / 10) * ((K_q : ℝ) * ((L_a : ℝ) * ‖β₁ - β₂‖)) :=
            mul_le_mul hβ₂_n hq_diff (norm_nonneg _) (by norm_num)
        _ = (3 / 10) * (K_q : ℝ) * (L_a : ℝ) * ‖β₁ - β₂‖ := by ring
    exact (norm_add_le _ _).trans (by dsimp [C_β]; linarith)

end PhiExistenceAndHolomorphicity


section HolomorphicSqrtAndParseval

/-- Given `g` holomorphic and nonvanishing on `ball 0 R` (`0 < R`) with `g 0 = 1`,
construct a holomorphic square root `v` on `ball 0 R` with `v 0 = 1` and `v β ^ 2 = g β`. -/
lemma holomorphic_sqrt_on_ball {R : ℝ} (hR : 0 < R) {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (ball 0 R))
    (hg_ne : ∀ w ∈ ball (0 : ℂ) R, g w ≠ 0)
    (hg0 : g 0 = 1) :
    ∃ v : ℂ → ℂ,
      DifferentiableOn ℂ v (ball 0 R) ∧
      v 0 = 1 ∧
      ∀ β ∈ ball (0 : ℂ) R, v β ^ 2 = g β := by
  have hg'_diff : DifferentiableOn ℂ (deriv g) (ball 0 R) := hg_diff.deriv isOpen_ball
  let H : ℂ → ℂ := fun w => deriv g w / g w
  have hH_diff : DifferentiableOn ℂ H (ball 0 R) :=
    hg'_diff.div hg_diff (fun w hw => hg_ne w hw)
  have hH'_cont : ContinuousOn (deriv H) (ball 0 R) :=
    (hH_diff.deriv isOpen_ball).continuousOn
  have hH_cont : ContinuousOn H (ball 0 R) := hH_diff.continuousOn
  let L : ℂ → ℂ := fun w => ∫ t in (0 : ℝ)..1, w * H ((t : ℂ) * w)
  let v : ℂ → ℂ := fun w => Complex.exp ((1 / 2 : ℂ) * L w)
  have hL0 : L 0 = 0 := by simp [L]
  have hv0 : v 0 = 1 := by simp [v, hL0]
  have hL_diff : DifferentiableOn ℂ L (ball 0 R) := by
    intro β₀ hβ₀
    rw [mem_ball, dist_zero_right] at hβ₀
    let r : ℝ := (R - ‖β₀‖) / 2
    have hr_pos : 0 < r := half_pos (sub_pos.mpr hβ₀)
    let r' : ℝ := ‖β₀‖ + r
    have hr'_lt : r' < R := by dsimp [r', r]; linarith
    have hcb_sub : closedBall (0 : ℂ) r' ⊆ ball (0 : ℂ) R := fun w hw => by
      rw [mem_closedBall_zero_iff] at hw
      rw [mem_ball, dist_zero_right]
      exact hw.trans_lt hr'_lt
    have hmem_s : ∀ β ∈ ball β₀ r, ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * β ∈ closedBall (0 : ℂ) r' := by
      intro β hβ t ht
      rw [mem_ball, dist_eq_norm] at hβ
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      have htri : ‖β‖ ≤ ‖β - β₀‖ + ‖β₀‖ := by simpa using norm_add_le (β - β₀) β₀
      have hβ_le : ‖β‖ ≤ r' := by dsimp [r']; linarith
      nlinarith [norm_nonneg β, ht.1, ht.2]
    obtain ⟨M_H, hM_H⟩ := (isCompact_closedBall (0 : ℂ) r').exists_bound_of_continuousOn
      (hH_cont.mono hcb_sub)
    obtain ⟨M_dH, hM_dH⟩ := (isCompact_closedBall (0 : ℂ) r').exists_bound_of_continuousOn
      (hH'_cont.mono hcb_sub)
    have hM_H_nn : 0 ≤ M_H := (norm_nonneg _).trans (hM_H 0 (by simp; dsimp [r']; positivity))
    have hM_dH_nn : 0 ≤ M_dH := (norm_nonneg _).trans (hM_dH 0 (by simp; dsimp [r']; positivity))
    let F_int : ℂ → ℝ → ℂ := fun β t => β * H ((t : ℂ) * β)
    let F'_int : ℂ → ℝ → ℂ := fun β t => H ((t : ℂ) * β) + β * ((t : ℂ) * deriv H ((t : ℂ) * β))
    have hF_diff : ∀ t ∈ Icc (0 : ℝ) 1, ∀ β ∈ ball β₀ r,
        HasDerivAt (fun w => F_int w t) (F'_int β t) β := by
      intro t ht β hβ
      have hmem : (t : ℂ) * β ∈ ball (0 : ℂ) R := hcb_sub (hmem_s β hβ t ht)
      have hH_at : HasDerivAt H (deriv H ((t : ℂ) * β)) ((t : ℂ) * β) :=
        ((hH_diff ((t : ℂ) * β) hmem).differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt
      have hlin : HasDerivAt (fun w : ℂ => (t : ℂ) * w) (t : ℂ) β := by
        simpa using (hasDerivAt_id β).const_mul (t : ℂ)
      have hcomp := hH_at.comp β hlin
      refine ((hasDerivAt_id β).mul hcomp).congr_deriv ?_
      dsimp [F'_int]; ring
    have hF_meas : ∀ᶠ β in 𝓝 β₀, AEStronglyMeasurable (F_int β) (volume.restrict (uIoc (0 : ℝ) 1)) := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds β₀ hr_pos) fun β hβ => ?_
      have hcont_t : ContinuousOn (F_int β) (Icc 0 1) := by
        refine continuousOn_const.mul (hH_cont.comp ?_ fun t ht => hcb_sub (hmem_s β hβ t ht))
        exact (Complex.continuous_ofReal.mul continuous_const).continuousOn
      rw [uIoc_of_le zero_le_one]
      exact (hcont_t.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hF_int0 : IntervalIntegrable (F_int β₀) volume 0 1 := by
      have hcont_t : ContinuousOn (F_int β₀) (Icc 0 1) := by
        refine continuousOn_const.mul (hH_cont.comp ?_ fun t ht =>
          hcb_sub (hmem_s β₀ (Metric.mem_ball_self hr_pos) t ht))
        exact (Complex.continuous_ofReal.mul continuous_const).continuousOn
      exact hcont_t.intervalIntegrable_of_Icc zero_le_one
    have hF'_meas : AEStronglyMeasurable (F'_int β₀) (volume.restrict (uIoc (0 : ℝ) 1)) := by
      have hcont_t : ContinuousOn (F'_int β₀) (Icc 0 1) := by
        have h1 : ContinuousOn (fun t : ℝ => H ((t : ℂ) * β₀)) (Icc 0 1) :=
          hH_cont.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
            fun t ht => hcb_sub (hmem_s β₀ (Metric.mem_ball_self hr_pos) t ht)
        have h2 : ContinuousOn (fun t : ℝ => deriv H ((t : ℂ) * β₀)) (Icc 0 1) :=
          hH'_cont.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
            fun t ht => hcb_sub (hmem_s β₀ (Metric.mem_ball_self hr_pos) t ht)
        exact h1.add (continuousOn_const.mul ((Complex.continuous_ofReal.continuousOn).mul h2))
      rw [uIoc_of_le zero_le_one]
      exact (hcont_t.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hbound_le : ∀ t ∈ Icc (0 : ℝ) 1, ∀ β ∈ ball β₀ r, ‖F'_int β t‖ ≤ M_H + R * M_dH := by
      intro t ht β hβ
      have hmem := hmem_s β hβ t ht
      have h1 := hM_H _ hmem
      have h2 := hM_dH _ hmem
      have hβR : ‖β‖ ≤ R := (mem_closedBall_zero_iff.mp (by
        rw [mem_closedBall_zero_iff]
        have := hmem_s β hβ 1 (right_mem_Icc.mpr zero_le_one)
        rw [Complex.ofReal_one, one_mul, mem_closedBall_zero_iff] at this
        exact this)).trans hr'_lt.le
      dsimp [F'_int]
      have hmul : ‖β * ((t : ℂ) * deriv H ((t : ℂ) * β))‖ ≤ R * M_dH := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        exact mul_le_mul hβR ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans h2)
          (mul_nonneg ht.1 (norm_nonneg _)) (by linarith [norm_nonneg β])
      exact (norm_add_le _ _).trans (add_le_add h1 hmul)
    have hdom := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds β₀ hr_pos) hF_meas hF_int0 hF'_meas
      (ae_of_all volume fun t ht => by
        rw [uIoc_of_le zero_le_one] at ht
        exact hbound_le t (Ioc_subset_Icc_self ht))
      intervalIntegrable_const
      (ae_of_all volume fun t ht => by
        rw [uIoc_of_le zero_le_one] at ht
        exact hF_diff t (Ioc_subset_Icc_self ht))
    exact hdom.2.differentiableAt.differentiableWithinAt
  have hv_diff : DifferentiableOn ℂ v (ball 0 R) := by
    intro β hβ
    exact ((hL_diff β hβ).const_mul (1 / 2 : ℂ)).cexp
  refine ⟨v, hv_diff, hv0, fun β hβ => ?_⟩
  rw [mem_ball, dist_zero_right] at hβ
  have hray_mem : ∀ s ∈ Icc (0 : ℝ) 1, (s : ℂ) * β ∈ ball (0 : ℂ) R := by
    intro s hs
    rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    nlinarith [hs.1, hs.2, hβ, norm_nonneg β]
  have hL_ray : ∀ s ∈ Icc (0 : ℝ) 1, L ((s : ℂ) * β) = ∫ u in (0 : ℝ)..s, β * H ((u : ℂ) * β) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simp [L]
    · dsimp [L]
      have h1 : ∫ t in (0 : ℝ)..1, ((s : ℂ) * β) * H ((t : ℂ) * ((s : ℂ) * β)) =
          (s : ℂ) * ∫ t in (0 : ℝ)..1, β * H (((s * t : ℝ) : ℂ) * β) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ => ?_
        push_cast; ring
      rw [h1]
      have hcomp := intervalIntegral.integral_comp_mul_left
        (fun u : ℝ => β * H ((u : ℂ) * β)) hs_pos.ne' (a := (0 : ℝ)) (b := (1 : ℝ))
      simp only [mul_zero, mul_one] at hcomp
      rw [hcomp, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hs_pos.ne',
        Complex.ofReal_one, one_mul]
  let φ : ℝ → ℂ := fun s => g ((s : ℂ) * β) * Complex.exp (-L ((s : ℂ) * β))
  let H₀ : ℝ → ℂ := fun u => β * H (((max (0 : ℝ) (min 1 u) : ℝ) : ℂ) * β)
  have hH₀_cont : Continuous H₀ := by
    refine continuous_const.mul (hH_cont.comp_continuous ?_ fun u => ?_)
    · exact (Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.min continuous_id))).mul continuous_const
    · exact hray_mem _ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hL_ray_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t : ℝ => L ((t : ℂ) * β)) (β * H ((s : ℂ) * β)) (Icc 0 1) s := by
    intro s hs
    have hd := (intervalIntegral.integral_hasDerivAt_right
      (hH₀_cont.intervalIntegrable 0 s)
      hH₀_cont.stronglyMeasurable.stronglyMeasurableAtFilter
      hH₀_cont.continuousAt).hasDerivWithinAt (s := Icc 0 1)
    have hclamp : ∀ t ∈ Icc (0 : ℝ) 1, L ((t : ℂ) * β) = ∫ u in (0 : ℝ)..t, H₀ u := by
      intro t ht
      rw [hL_ray t ht]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le ht.1] at hu
      have hu01 : max (0 : ℝ) (min 1 u) = u := by
        rw [min_eq_right (hu.2.trans ht.2), max_eq_right hu.1]
      dsimp [H₀]; rw [hu01]
    have hEq_s : H₀ s = β * H ((s : ℂ) * β) := by
      dsimp [H₀]; rw [min_eq_right hs.2, max_eq_right hs.1]
    rw [hEq_s] at hd
    exact hd.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall hclamp) (hclamp s hs)
  have hφ_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ 0 (Icc 0 1) s := by
    intro s hs
    have hgm := hray_mem s hs
    have hg_at : HasDerivAt g (deriv g ((s : ℂ) * β)) ((s : ℂ) * β) :=
      ((hg_diff ((s : ℂ) * β) hgm).differentiableAt (isOpen_ball.mem_nhds hgm)).hasDerivAt
    have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) * β) β s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const β
    have hg_s : HasDerivWithinAt (fun t : ℝ => g ((t : ℂ) * β)) (β * deriv g ((s : ℂ) * β)) (Icc 0 1) s := by
      refine (hg_at.comp s hlin).hasDerivWithinAt.congr_deriv ?_
      ring
    have hexp_s : HasDerivWithinAt (fun t : ℝ => Complex.exp (-L ((t : ℂ) * β)))
        (-(β * H ((s : ℂ) * β)) * Complex.exp (-L ((s : ℂ) * β))) (Icc 0 1) s := by
      have hneg := (hL_ray_deriv s hs).neg
      exact ((Complex.hasDerivAt_exp (-L ((s : ℂ) * β))).comp_hasDerivWithinAt s hneg).congr_deriv (by ring)
    refine (hg_s.mul hexp_s).congr_deriv ?_
    have hne : g ((s : ℂ) * β) ≠ 0 := hg_ne ((s : ℂ) * β) hgm
    have hne' : g (β * (s : ℂ)) ≠ 0 := by simpa [mul_comm] using hne
    dsimp [H]
    field_simp [hne, hne']
    ring
  have hnorm := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le (C := 0)
    (fun s hs => (hφ_deriv s hs).hasFDerivWithinAt) (fun _ _ => by simp)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
  have hφ0 : φ 0 = 1 := by simp [φ, hg0, hL0]
  have hφ1 : φ 1 = g β * Complex.exp (-L β) := by simp [φ]
  rw [hφ1, hφ0] at hnorm
  have hexp_eq : Complex.exp (L β) = g β := by
    calc Complex.exp (L β) = (g β * Complex.exp (-L β)) * Complex.exp (L β) := by
          rw [hnorm, one_mul]
      _ = g β * (Complex.exp (-L β) * Complex.exp (L β)) := by ring
      _ = g β * Complex.exp (-L β + L β) := by rw [← Complex.exp_add]
      _ = g β := by simp
  dsimp [v]
  rw [sq, ← Complex.exp_add]
  have hadd : (1 / 2 : ℂ) * L β + (1 / 2 : ℂ) * L β = L β := by ring
  rw [hadd, hexp_eq]

/-- Self-contained 12-line finite Cauchy-Schwarz inequality. -/
private lemma circle_power_series_energy {b : ℕ → ℂ} (hb : Summable (fun k => ‖b k‖))
    {g : ℂ → ℂ} (hg : ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun k : ℕ => b k * z ^ k) (g z)) :
    HasSum (fun k => ‖b k‖ ^ 2) (Real.circleAverage (fun z => ‖g z‖ ^ 2) 0 1) := by
  classical
  let P (N : ℕ) : ℂ[X] := ∑ k ∈ Finset.range N, Polynomial.monomial k (b k)
  have hcf (N k : ℕ) : (P N).coeff k = if k < N then b k else 0 := by
    simp [P, Polynomial.coeff_monomial, Finset.sum_ite_eq']
  have hEva (N : ℕ) (z : ℂ) : (P N).eval z = ∑ k ∈ Finset.range N, b k * z ^ k := by
    simp [P, Polynomial.eval_finsetSum]
  have hpol (N : ℕ) : Real.circleAverage (fun z => ‖(P N).eval z‖ ^ 2) 0 1 =
      ∑ k ∈ Finset.range N, ‖b k‖ ^ 2 := by
    rw [← Polynomial.sum_sq_norm_coeff_eq_circleAverage]
    have hs : (P N).support ⊆ Finset.range N := by
      intro k hk; by_contra h
      exact (Polynomial.mem_support_iff.mp hk) (by simp [hcf, Finset.mem_range.mpr.mt h])
    calc ∑ k ∈ (P N).support, ‖(P N).coeff k‖ ^ 2
        = ∑ k ∈ Finset.range N, ‖(P N).coeff k‖ ^ 2 := Finset.sum_subset hs
          (fun k _ hk => by simp [Polynomial.notMem_support_iff.mp hk])
      _ = ∑ k ∈ Finset.range N, ‖b k‖ ^ 2 := Finset.sum_congr rfl (fun k hk => by rw [hcf, if_pos (Finset.mem_range.mp hk)])
  let W := circleMap 0 1
  let μ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  have hw (t : ℝ) : ‖W t‖ = 1 := by simp [W, circleMap_zero]
  have hc (N : ℕ) : Continuous (fun t : ℝ => ‖(P N).eval (W t)‖ ^ 2) := by dsimp [W]; fun_prop
  have hbnd (N : ℕ) (t : ℝ) : ‖(P N).eval (W t)‖ ≤ ∑' k, ‖b k‖ := by
    rw [hEva]; apply (norm_sum_le ..).trans
    simpa [norm_mul, norm_pow, hw] using hb.sum_le_tsum (Finset.range N) (fun k _ => norm_nonneg _)
  have H : Tendsto (fun N => ∫ t, ‖(P N).eval (W t)‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ t, ‖g (W t)‖ ^ 2 ∂μ)) := by
    apply MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (∑' k, ‖b k‖) ^ 2)
      (fun N => (hc N).aestronglyMeasurable) (integrable_const _)
    · intro N; exact ae_of_all μ fun t => by simp; gcongr; exact hbnd N t
    · exact ae_of_all μ fun t => by
        simpa only [hEva] using ((hg (W t) (hw t)).tendsto_sum_nat.norm.pow 2)
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun k => sq_nonneg _) _).mpr
  simp_rw [← hpol]
  simpa only [Real.circleAverage, intervalIntegral.integral_of_le Real.two_pi_pos.le, smul_eq_mul] using
    H.const_mul (2 * Real.pi)⁻¹

/-- Self-contained 12-line finite Cauchy-Schwarz inequality. -/
lemma finset_cs (s : Finset ℕ) (a b : ℕ → ℝ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2) * ∑ i ∈ s, b i ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 =
      2 * ((∑ i ∈ s, a i ^ 2) * ∑ i ∈ s, b i ^ 2 - (∑ i ∈ s, a i * b i) ^ 2) := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
    have hcross : ∑ i ∈ s, ∑ j ∈ s, 2 * (a i * b j) * (a j * b i) =
        2 * (∑ i ∈ s, a i * b i) ^ 2 := by
      simp_rw [show ∀ i j, 2 * (a i * b j) * (a j * b i) = 2 * ((a i * b i) * (a j * b j)) by
        intro i j; ring, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [hcross]
    ring
  linarith

/-- Pointwise Parseval + Cauchy-Schwarz inequality for any holomorphic function `v` on `ball 0 (3/10)`
with `v 0 = 1`, evaluated at `β = I * τ` (`0 < τ ≤ 1/1000`) in terms of the circle energy at radius `1/4`. -/
lemma pointwise_parseval_cs_bound {v : ℂ → ℂ}
    (hv_diff : DifferentiableOn ℂ v (ball (0 : ℂ) (3 / 10))) (hv0 : v 0 = 1)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ_le : τ ≤ 1 / 1000) :
    let e : ℝ := 4 * τ / Real.sqrt (1 - 16 * τ ^ 2)
    ‖v (Complex.I * (τ : ℂ))‖ ^ 2 - 1 ≤
      (e + e ^ 2) * (2 * Real.pi)⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖v ((1 / 4 : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))‖ ^ 2 := by
  intro e
  let c : ℕ → ℂ := fun k => ((k.factorial : ℂ)⁻¹ * iteratedDeriv k v 0)
  have hc0 : c 0 = 1 := by simp [c, hv0]
  have hsum_ball : ∀ w ∈ ball (0 : ℂ) (3 / 10), HasSum (fun k => c k * w ^ k) (v w) := by
    intro w hw
    have hs := Complex.hasSum_taylorSeries_on_ball hv_diff hw
    simpa only [c, sub_zero, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using hs
  let b : ℕ → ℂ := fun k => c k * (1 / 4 : ℂ) ^ k
  have hb0 : ‖b 0‖ ^ 2 = 1 := by simp [b, hc0]
  have hb_sum : Summable (fun k => ‖b k‖) := by
    have hw_mem : (7 / 25 : ℂ) ∈ ball (0 : ℂ) (3 / 10) := by
      rw [mem_ball, dist_zero_right]
      norm_num
    have hlim0 : Tendsto (fun k : ℕ => c k * (7 / 25 : ℂ) ^ k) atTop (𝓝 0) :=
      (hsum_ball _ hw_mem).summable.tendsto_atTop_zero
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim0 1 one_pos
    let M : ℝ := max ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      (fun k => ‖c k * (7 / 25 : ℂ) ^ k‖)) 1
    have hM_bd : ∀ k, ‖c k * (7 / 25 : ℂ) ^ k‖ ≤ M := fun k => by
      by_cases hk : k < N + 1
      · exact (Finset.le_sup' (fun j => ‖c j * (7 / 25 : ℂ) ^ j‖)
          (Finset.mem_range.mpr hk)).trans (le_max_left _ _)
      · have hd := (hN k (by omega)).le
        rw [dist_zero_right] at hd
        exact hd.trans (le_max_right _ _)
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM_bd 0)
    have hq_nn : (0 : ℝ) ≤ 25 / 28 := by norm_num
    have hq_lt : (25 / 28 : ℝ) < 1 := by norm_num
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      ((summable_geometric_of_lt_one hq_nn hq_lt).mul_left M)
    have heq : ‖b k‖ = ‖c k * (7 / 25 : ℂ) ^ k‖ * (25 / 28 : ℝ) ^ k := by
      simp only [b, norm_mul, norm_pow]
      rw [show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num, show ‖(7 / 25 : ℂ)‖ = 7 / 25 by norm_num, mul_assoc]
      congr 1
      rw [← mul_pow]
      norm_num
    rw [heq]
    exact mul_le_mul_of_nonneg_right (hM_bd k) (pow_nonneg hq_nn k)
  have hg_circ : ∀ z : ℂ, ‖z‖ = 1 →
      HasSum (fun k : ℕ => b k * z ^ k) (v ((1 / 4 : ℂ) * z)) := by
    intro z hz
    have hmem : (1 / 4 : ℂ) * z ∈ ball (0 : ℂ) (3 / 10) := by
      rw [mem_ball, dist_zero_right, norm_mul, hz, mul_one]
      norm_num
    convert hsum_ball ((1 / 4 : ℂ) * z) hmem using 1
    funext k
    dsimp [b]
    rw [mul_pow]
    ring
  have hE := circle_power_series_energy hb_sum hg_circ
  let S_val : ℝ := (2 * Real.pi)⁻¹ *
    ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖v ((1 / 4 : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))‖ ^ 2
  have hE_eq : Real.circleAverage (fun z => ‖v ((1 / 4 : ℂ) * z)‖ ^ 2) 0 1 = S_val := by
    simp only [Real.circleAverage, smul_eq_mul, circleMap_zero, Complex.ofReal_one, one_mul, S_val]
  rw [hE_eq] at hE
  have hS_ge1 : 1 ≤ S_val := by
    have h0 := hE.summable.sum_le_tsum ({0} : Finset ℕ) (fun _ _ => sq_nonneg _)
    rw [hE.tsum_eq, Finset.sum_singleton, hb0] at h0
    exact h0
  have htau_mem : Complex.I * (τ : ℂ) ∈ ball (0 : ℂ) (3 / 10) := by
    rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hτ0.le]
    linarith
  have hv_tau := hsum_ball (Complex.I * (τ : ℂ)) htau_mem
  have hv_sub_lim : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, b (k + 1) * (4 * Complex.I * (τ : ℂ)) ^ (k + 1))
      atTop (𝓝 (v (Complex.I * (τ : ℂ)) - 1)) := by
    have ht := hv_tau.tendsto_sum_nat
    have hshift : ∀ N : ℕ, (∑ k ∈ Finset.range (N + 1), c k * (Complex.I * (τ : ℂ)) ^ k) - 1 =
        ∑ k ∈ Finset.range N, b (k + 1) * (4 * Complex.I * (τ : ℂ)) ^ (k + 1) := by
      intro N
      rw [Finset.sum_range_succ']
      simp only [pow_zero, mul_one, hc0, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [b]
      have h4 : (1 / 4 : ℂ) ^ (k + 1) * (4 * Complex.I * (τ : ℂ)) ^ (k + 1) =
          (Complex.I * (τ : ℂ)) ^ (k + 1) := by
        rw [← mul_pow]
        congr 1
        ring
      dsimp only [c]
      rw [mul_assoc, mul_assoc _ ((1 / 4 : ℂ) ^ (k + 1)), h4, ← mul_assoc]
    have ht1 : Tendsto (fun N : ℕ => (∑ k ∈ Finset.range (N + 1), c k * (Complex.I * (τ : ℂ)) ^ k) - 1)
        atTop (𝓝 (v (Complex.I * (τ : ℂ)) - 1)) :=
      (ht.comp (tendsto_add_atTop_nat 1)).sub tendsto_const_nhds
    simpa only [hshift] using ht1
  have hgeom_le : ∀ N : ℕ, ∑ k ∈ Finset.range N, (16 * τ ^ 2) ^ (k + 1) ≤ e ^ 2 := by
    intro N
    have hq_nn : 0 ≤ 16 * τ ^ 2 := by positivity
    have hq_lt : 16 * τ ^ 2 < 1 := by nlinarith
    have hsum_g : ∑ k ∈ Finset.range N, (16 * τ ^ 2) ^ (k + 1) =
        16 * τ ^ 2 * ∑ k ∈ Finset.range N, (16 * τ ^ 2) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [pow_succ']
    have hle_tsum : ∑ k ∈ Finset.range N, (16 * τ ^ 2) ^ k ≤ (1 - 16 * τ ^ 2)⁻¹ :=
      (hasSum_geometric_of_lt_one hq_nn hq_lt).summable.sum_le_tsum (Finset.range N)
        (fun _ _ => pow_nonneg hq_nn _) |>.trans_eq (tsum_geometric_of_lt_one hq_nn hq_lt)
    have he_sq : e ^ 2 = 16 * τ ^ 2 * (1 - 16 * τ ^ 2)⁻¹ := by
      dsimp [e]
      have hpos : 0 < 1 - 16 * τ ^ 2 := by linarith
      rw [div_pow, Real.sq_sqrt hpos.le, div_eq_mul_inv]
      ring
    rw [hsum_g, he_sq]
    exact mul_le_mul_of_nonneg_left hle_tsum hq_nn
  have hb_tail_le : ∀ N : ℕ, ∑ k ∈ Finset.range N, ‖b (k + 1)‖ ^ 2 ≤ S_val - 1 := by
    intro N
    have h0 := hE.summable.sum_le_tsum (Finset.range (N + 1)) (fun _ _ => sq_nonneg _)
    rw [hE.tsum_eq, Finset.sum_range_succ', hb0] at h0
    linarith
  have hnorm_diff_sq : ‖v (Complex.I * (τ : ℂ)) - 1‖ ^ 2 ≤ (S_val - 1) * e ^ 2 := by
    have hlim_sq : Tendsto (fun N : ℕ => ‖∑ k ∈ Finset.range N, b (k + 1) * (4 * Complex.I * (τ : ℂ)) ^ (k + 1)‖ ^ 2)
        atTop (𝓝 (‖v (Complex.I * (τ : ℂ)) - 1‖ ^ 2)) :=
      hv_sub_lim.norm.pow 2
    refine le_of_tendsto hlim_sq (Eventually.of_forall fun N => ?_)
    have htri : ‖∑ k ∈ Finset.range N, b (k + 1) * (4 * Complex.I * (τ : ℂ)) ^ (k + 1)‖ ≤
        ∑ k ∈ Finset.range N, ‖b (k + 1)‖ * (4 * τ) ^ (k + 1) := by
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ => ?_)
      have h4norm : ‖4 * Complex.I * (τ : ℂ)‖ = 4 * τ := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg hτ0.le]
      rw [norm_mul, norm_pow, h4norm]
    have hsq1 : ‖∑ k ∈ Finset.range N, b (k + 1) * (4 * Complex.I * (τ : ℂ)) ^ (k + 1)‖ ^ 2 ≤
        (∑ k ∈ Finset.range N, ‖b (k + 1)‖ * (4 * τ) ^ (k + 1)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs := finset_cs (Finset.range N) (fun k => ‖b (k + 1)‖) (fun k => (4 * τ) ^ (k + 1))
    have hsq2 : ∑ k ∈ Finset.range N, ((4 * τ) ^ (k + 1)) ^ 2 =
        ∑ k ∈ Finset.range N, (16 * τ ^ 2) ^ (k + 1) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← pow_mul, mul_comm (k + 1) 2, pow_mul]
      ring_nf
    rw [hsq2] at hcs
    have hprod : (∑ k ∈ Finset.range N, ‖b (k + 1)‖ ^ 2) * ∑ k ∈ Finset.range N, (16 * τ ^ 2) ^ (k + 1) ≤
        (S_val - 1) * e ^ 2 :=
      mul_le_mul (hb_tail_le N) (hgeom_le N)
        (Finset.sum_nonneg fun _ _ => pow_nonneg (by positivity) _) (by linarith)
    exact hsq1.trans (hcs.trans hprod)
  have he_nn : 0 ≤ e := div_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hnorm_diff : ‖v (Complex.I * (τ : ℂ)) - 1‖ ≤ Real.sqrt (S_val - 1) * e := by
    have hrt : ‖v (Complex.I * (τ : ℂ)) - 1‖ = Real.sqrt (‖v (Complex.I * (τ : ℂ)) - 1‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm
    rw [hrt, ← Real.sqrt_sq he_nn, ← Real.sqrt_mul (by linarith)]
    exact Real.sqrt_le_sqrt hnorm_diff_sq
  let w := v (Complex.I * (τ : ℂ)) - 1
  have hv_w : v (Complex.I * (τ : ℂ)) = 1 + w := by dsimp [w]; ring
  have hnsq : ‖1 + w‖ ^ 2 = 1 + 2 * w.re + ‖w‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.one_re,
      Complex.add_im, Complex.one_im, add_zero]
    ring
  have hre : w.re ≤ ‖w‖ := Complex.re_le_norm w
  have ham : 2 * Real.sqrt (S_val - 1) ≤ S_val := by
    have hsq : 0 ≤ (1 - Real.sqrt (S_val - 1)) ^ 2 := sq_nonneg _
    have hs : Real.sqrt (S_val - 1) ^ 2 = S_val - 1 := Real.sq_sqrt (by linarith)
    nlinarith
  rw [hv_w, hnsq]
  calc (1 + 2 * w.re + ‖w‖ ^ 2) - 1
      = 2 * w.re + ‖w‖ ^ 2 := by ring
    _ ≤ 2 * ‖w‖ + ‖w‖ ^ 2 := by linarith
    _ ≤ 2 * (Real.sqrt (S_val - 1) * e) + (S_val - 1) * e ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hnorm_diff zero_le_two) hnorm_diff_sq
    _ = e * (2 * Real.sqrt (S_val - 1)) + e ^ 2 * (S_val - 1) := by ring
    _ ≤ e * S_val + e ^ 2 * S_val := by
        refine add_le_add (mul_le_mul_of_nonneg_left ham he_nn) ?_
        exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ = (e + e ^ 2) * S_val := by ring
    _ = (e + e ^ 2) * (2 * Real.pi)⁻¹ *
          ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖v ((1 / 4 : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))‖ ^ 2 := by
        dsimp only [S_val]; ring

end HolomorphicSqrtAndParseval


section CircleH2AndJordan

lemma mobius_circle_eq {β : ℂ} (hβ_im : β.im ≠ 0) {t : ℝ} (hden : 1 - β * (t : ℂ) ≠ 0) :
    ‖(t : ℂ) / (1 - β * (t : ℂ)) - (star β - β)⁻¹‖ = (2 * |β.im|)⁻¹ := by
  have hsb : star β - β = ((-2 * β.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.conj_re, Complex.conj_im] <;> ring
  have hsb_ne : star β - β ≠ 0 := by
    rw [hsb]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) hβ_im)) Complex.I_ne_zero
  have hsb_norm : ‖star β - β‖ = 2 * |β.im| := by
    rw [hsb, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    norm_num
  have hnum : (t : ℂ) * (star β - β) - (1 - β * (t : ℂ)) = -(star (1 - β * (t : ℂ))) := by
    simp only [Complex.star_def, map_sub, map_one, map_mul, Complex.conj_ofReal]
    ring
  have hnum_norm : ‖(t : ℂ) * (star β - β) - (1 - β * (t : ℂ))‖ = ‖1 - β * (t : ℂ)‖ := by
    rw [hnum, norm_neg, norm_star]
  have hdiff : (t : ℂ) / (1 - β * (t : ℂ)) - (star β - β)⁻¹ =
      ((t : ℂ) * (star β - β) - (1 - β * (t : ℂ))) / ((1 - β * (t : ℂ)) * (star β - β)) := by
    have hden' : 1 - (t : ℂ) * β ≠ 0 := by simpa [mul_comm] using hden
    field_simp [hden, hden', hsb_ne]
  rw [hdiff, norm_div, norm_mul, hnum_norm, hsb_norm]
  have hden_pos : 0 < ‖1 - β * (t : ℂ)‖ := norm_pos_iff.mpr hden
  field_simp [hden_pos.ne']

lemma intervalIntegrable_rpow_of_neg_one_lt {p : ℝ} (hp : -1 < p) (b : ℝ) (hb : 0 ≤ b) :
    IntervalIntegrable (fun x : ℝ => x ^ p) volume 0 b := by
  exact intervalIntegral.intervalIntegrable_rpow' hp

lemma intervalIntegrable_sin_rpow {n : ℕ} (hn : 6 ≤ n) :
    IntervalIntegrable (fun φ : ℝ => (2 / |Real.sin φ|) ^ (1 / (n : ℝ))) volume 0 (2 * Real.pi) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let p : ℝ := -(1 / (n : ℝ))
  let q : ℝ := 1 / (n : ℝ)
  have hp_neg1 : -1 < p := by
    dsimp [p]
    have : (1 : ℝ) / (n : ℝ) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
    linarith
  have hq_ne : q ≠ 0 := div_ne_zero one_ne_zero hn_pos.ne'
  have hp_ne : p ≠ 0 := neg_ne_zero.mpr hq_ne
  have hfn_eq : ∀ φ : ℝ, (2 / |Real.sin φ|) ^ q = 2 ^ q * |Real.sin φ| ^ p := by
    intro φ
    by_cases h0 : Real.sin φ = 0
    · simp [h0, Real.zero_rpow hq_ne, Real.zero_rpow hp_ne]
    · have ha : 0 < |Real.sin φ| := abs_pos.mpr h0
      rw [Real.div_rpow zero_le_two ha.le, div_eq_mul_inv, ← Real.rpow_neg ha.le]
  have hint_u : IntervalIntegrable (fun φ : ℝ => (2 / Real.pi * φ) ^ p) volume 0 (Real.pi / 2) := by
    have h0 := (intervalIntegrable_rpow_of_neg_one_lt hp_neg1 (Real.pi / 2) (by positivity)).const_mul
      ((2 / Real.pi) ^ p)
    refine h0.congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc, uIoc_of_le (by positivity)]
    exact ae_of_all volume fun φ hφ => (Real.mul_rpow (by positivity) hφ.1.le).symm
  have hint_q1 : IntervalIntegrable (fun φ : ℝ => |Real.sin φ| ^ p) volume 0 (Real.pi / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
    have hmeas : Measurable (fun φ : ℝ => |Real.sin φ| ^ p) :=
      Real.continuous_sin.abs.measurable.pow_const p
    have hbd := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp hint_u
    refine hbd.mono' hmeas.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine ae_of_all volume fun φ hφ => ?_
    have hsin_nn : 0 ≤ Real.sin φ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hφ.1.le (by linarith [hφ.2, Real.pi_pos])
    have hsin_pos : 0 < 2 / Real.pi * φ := mul_pos (div_pos two_pos Real.pi_pos) hφ.1
    have hjor : 2 / Real.pi * φ ≤ Real.sin φ := Real.mul_le_sin hφ.1.le hφ.2
    have hle : |Real.sin φ| ^ p ≤ (2 / Real.pi * φ) ^ p := by
      rw [abs_of_nonneg hsin_nn, Real.rpow_neg (hsin_pos.trans_le hjor).le,
        Real.rpow_neg hsin_pos.le, inv_le_inv₀ (Real.rpow_pos_of_pos (hsin_pos.trans_le hjor) q)
          (Real.rpow_pos_of_pos hsin_pos q)]
      exact Real.rpow_le_rpow hsin_pos.le hjor (by positivity)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hle
  have hint_q2 : IntervalIntegrable (fun φ : ℝ => |Real.sin φ| ^ p) volume (Real.pi / 2) Real.pi := by
    have hcomp := hint_q1.comp_sub_left Real.pi
    have h1 : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    rw [sub_zero, h1] at hcomp
    refine hcomp.symm.congr_ae ?_
    exact ae_of_all _ fun φ => by simp [Real.sin_pi_sub]
  have hint_half : IntervalIntegrable (fun φ : ℝ => |Real.sin φ| ^ p) volume 0 Real.pi :=
    hint_q1.trans hint_q2
  have hint_top : IntervalIntegrable (fun φ : ℝ => |Real.sin φ| ^ p) volume Real.pi (2 * Real.pi) := by
    have hcomp := hint_half.comp_sub_right Real.pi
    rw [zero_add, ← two_mul] at hcomp
    refine hcomp.congr_ae ?_
    exact ae_of_all _ fun φ => by simp [Real.sin_sub_pi, abs_neg]
  exact ((hint_half.trans hint_top).const_mul ((2 : ℝ) ^ q)).congr_ae
    (ae_of_all _ fun φ => (hfn_eq φ).symm)


lemma circle_jordan_integral {n : ℕ} (hn : 6 ≤ n) :
    (2 * Real.pi)⁻¹ * (2 * Real.pi + 2 * (n : ℝ)) *
      ∫ φ in (0 : ℝ)..(2 * Real.pi), (2 / |Real.sin φ|) ^ (1 / (n : ℝ)) ≤ 5 * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let p : ℝ := -(1 / (n : ℝ))
  let q : ℝ := 1 / (n : ℝ)
  have hp_neg1 : -1 < p := by
    dsimp [p]
    have : (1 : ℝ) / (n : ℝ) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
    linarith
  have hq_ne : q ≠ 0 := div_ne_zero one_ne_zero hn_pos.ne'
  have hp_ne : p ≠ 0 := neg_ne_zero.mpr hq_ne
  have hfn_eq : ∀ φ : ℝ, (2 / |Real.sin φ|) ^ q = 2 ^ q * |Real.sin φ| ^ p := by
    intro φ
    by_cases h0 : Real.sin φ = 0
    · simp [h0, Real.zero_rpow hq_ne, Real.zero_rpow hp_ne]
    · have ha : 0 < |Real.sin φ| := abs_pos.mpr h0
      rw [Real.div_rpow zero_le_two ha.le, div_eq_mul_inv, ← Real.rpow_neg ha.le]
  simp_rw [show ∀ φ : ℝ, (2 / |Real.sin φ|) ^ (1 / (n : ℝ)) = 2 ^ q * |Real.sin φ| ^ p from hfn_eq,
    intervalIntegral.integral_const_mul]
  have hint_u : IntervalIntegrable (fun φ : ℝ => (2 / Real.pi * φ) ^ p) volume 0 (Real.pi / 2) := by
    have h0 := (intervalIntegrable_rpow_of_neg_one_lt hp_neg1 (Real.pi / 2) (by positivity)).const_mul
      ((2 / Real.pi) ^ p)
    refine h0.congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc, uIoc_of_le (by positivity)]
    exact ae_of_all volume fun φ hφ => (Real.mul_rpow (by positivity) hφ.1.le).symm
  have hint_q1 : IntervalIntegrable (fun φ : ℝ => |Real.sin φ| ^ p) volume 0 (Real.pi / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
    have hmeas : Measurable (fun φ : ℝ => |Real.sin φ| ^ p) :=
      Real.continuous_sin.abs.measurable.pow_const p
    have hbd := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp hint_u
    refine hbd.mono' hmeas.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine ae_of_all volume fun φ hφ => ?_
    have hsin_nn : 0 ≤ Real.sin φ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hφ.1.le (by linarith [hφ.2, Real.pi_pos])
    have hsin_pos : 0 < 2 / Real.pi * φ := mul_pos (div_pos two_pos Real.pi_pos) hφ.1
    have hjor : 2 / Real.pi * φ ≤ Real.sin φ := Real.mul_le_sin hφ.1.le hφ.2
    have hle : |Real.sin φ| ^ p ≤ (2 / Real.pi * φ) ^ p := by
      rw [abs_of_nonneg hsin_nn, Real.rpow_neg (hsin_pos.trans_le hjor).le,
        Real.rpow_neg hsin_pos.le, inv_le_inv₀ (Real.rpow_pos_of_pos (hsin_pos.trans_le hjor) q)
          (Real.rpow_pos_of_pos hsin_pos q)]
      exact Real.rpow_le_rpow hsin_pos.le hjor (by positivity)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hle
  have hint_q2 : IntervalIntegrable (fun φ : ℝ => |Real.sin φ| ^ p) volume (Real.pi / 2) Real.pi := by
    have hcomp := hint_q1.comp_sub_left Real.pi
    have h1 : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    rw [sub_zero, h1] at hcomp
    refine hcomp.symm.congr_ae ?_
    exact ae_of_all _ fun φ => by simp [Real.sin_pi_sub]
  have hint_half : IntervalIntegrable (fun φ : ℝ => |Real.sin φ| ^ p) volume 0 Real.pi :=
    hint_q1.trans hint_q2
  have hint_top : IntervalIntegrable (fun φ : ℝ => |Real.sin φ| ^ p) volume Real.pi (2 * Real.pi) := by
    have hcomp := hint_half.comp_sub_right Real.pi
    rw [zero_add, ← two_mul] at hcomp
    refine hcomp.congr_ae ?_
    exact ae_of_all _ fun φ => by simp [Real.sin_sub_pi, abs_neg]
  have heq_q2 : ∫ φ in (Real.pi / 2)..Real.pi, |Real.sin φ| ^ p =
      ∫ φ in (0 : ℝ)..(Real.pi / 2), |Real.sin φ| ^ p := by
    have hcomp := intervalIntegral.integral_comp_sub_left (fun φ => |Real.sin φ| ^ p) Real.pi
      (a := Real.pi / 2) (b := Real.pi)
    have h1 : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    rw [sub_self, h1] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun φ _ => by simp [Real.sin_pi_sub]
  have heq_half : ∫ φ in (0 : ℝ)..Real.pi, |Real.sin φ| ^ p =
      2 * ∫ φ in (0 : ℝ)..(Real.pi / 2), |Real.sin φ| ^ p := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_q1 hint_q2, heq_q2]
    ring
  have heq_top : ∫ φ in Real.pi..(2 * Real.pi), |Real.sin φ| ^ p =
      ∫ φ in (0 : ℝ)..Real.pi, |Real.sin φ| ^ p := by
    have hcomp := intervalIntegral.integral_comp_sub_right (fun φ => |Real.sin φ| ^ p) Real.pi
      (a := Real.pi) (b := 2 * Real.pi)
    have h1 : 2 * Real.pi - Real.pi = Real.pi := by ring
    rw [sub_self, h1] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun φ _ => by simp [Real.sin_sub_pi, abs_neg]
  have htotal : ∫ φ in (0 : ℝ)..(2 * Real.pi), |Real.sin φ| ^ p =
      4 * ∫ φ in (0 : ℝ)..(Real.pi / 2), |Real.sin φ| ^ p := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_half hint_top, heq_top, heq_half]
    ring
  have hcomp_u : ∫ φ in (0 : ℝ)..(Real.pi / 2), (2 / Real.pi * φ) ^ p =
      (Real.pi / 2) * ((n : ℝ) / ((n : ℝ) - 1)) := by
    have hsub := intervalIntegral.integral_comp_mul_left (fun u : ℝ => u ^ p)
      (c := 2 / Real.pi) (by positivity) (a := (0 : ℝ)) (b := Real.pi / 2)
    have h1 : 2 / Real.pi * (Real.pi / 2) = 1 := by
      have hp0 : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp
    rw [mul_zero, h1, smul_eq_mul] at hsub
    have hrpow := integral_rpow (a := (0 : ℝ)) (b := 1) (Or.inl hp_neg1)
    have hp1_ne : p + 1 ≠ 0 := by linarith
    have hp0_neg : (0 : ℝ) ^ (p + 1) = 0 := Real.zero_rpow hp1_ne
    rw [Real.one_rpow, hp0_neg, sub_zero] at hrpow
    have hinv : (2 / Real.pi)⁻¹ = Real.pi / 2 := by rw [inv_div]
    rw [hsub, hrpow, hinv]
    have hn_ge6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith [hn_ge6]
    have hp1_eq : p + 1 = ((n : ℝ) - 1) / (n : ℝ) := by
      dsimp [p]; field_simp [hn_pos.ne']; ring
    rw [hp1_eq]
    field_simp [hn1, hn_pos.ne']
  have hle_j : ∫ φ in (0 : ℝ)..(Real.pi / 2), |Real.sin φ| ^ p ≤
      ∫ φ in (0 : ℝ)..(Real.pi / 2), (2 / Real.pi * φ) ^ p := by
    refine intervalIntegral.integral_mono_ae_restrict (by positivity) hint_q1 hint_u ?_
    change ∀ᵐ φ ∂volume.restrict (Icc (0 : ℝ) (Real.pi / 2)), |Real.sin φ| ^ p ≤ (2 / Real.pi * φ) ^ p
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    have h0_zero : volume ({(0 : ℝ)} : Set ℝ) = 0 := Real.volume_singleton
    filter_upwards [compl_mem_ae_iff.mpr h0_zero] with φ (hφ0 : φ ≠ 0) hφ_icc
    have hφ : φ ∈ Ioc (0 : ℝ) (Real.pi / 2) := ⟨lt_of_le_of_ne hφ_icc.1 (Ne.symm hφ0), hφ_icc.2⟩
    have hsin_nn : 0 ≤ Real.sin φ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hφ.1.le (by linarith [hφ.2, Real.pi_pos])
    have hsin_pos : 0 < 2 / Real.pi * φ := mul_pos (div_pos two_pos Real.pi_pos) hφ.1
    have hjor : 2 / Real.pi * φ ≤ Real.sin φ := Real.mul_le_sin hφ.1.le hφ.2
    rw [abs_of_nonneg hsin_nn, Real.rpow_neg (hsin_pos.trans_le hjor).le,
      Real.rpow_neg hsin_pos.le, inv_le_inv₀ (Real.rpow_pos_of_pos (hsin_pos.trans_le hjor) q)
        (Real.rpow_pos_of_pos hsin_pos q)]
    exact Real.rpow_le_rpow hsin_pos.le hjor (by positivity)
  have h2q : (2 : ℝ) ^ q ≤ 5 / 4 := by
    have h1 : (2 : ℝ) ^ q ≤ (2 : ℝ) ^ (1 / 6 : ℝ) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
    have h2 : ((2 : ℝ) ^ (1 / 6 : ℝ)) ^ 6 ≤ (5 / 4 : ℝ) ^ 6 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h3 : (2 : ℝ) ^ (1 / 6 : ℝ) ≤ 5 / 4 :=
      (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num) (by norm_num)).mp h2
    exact h1.trans h3
  have hn_ratio : (n : ℝ) / ((n : ℝ) - 1) ≤ 6 / 5 := by
    have hn1 : 0 < (n : ℝ) - 1 := by linarith [show (6 : ℝ) ≤ (n : ℝ) from by exact_mod_cast hn]
    rw [div_le_div_iff₀ hn1 (by norm_num)]
    linarith [show (6 : ℝ) ≤ (n : ℝ) from by exact_mod_cast hn]
  have hmain_int : ∫ φ in (0 : ℝ)..(2 * Real.pi), |Real.sin φ| ^ p ≤
      2 * Real.pi * (6 / 5) := by
    rw [htotal]
    have h1 := mul_le_mul_of_nonneg_left (hle_j.trans_eq hcomp_u) (by norm_num : (0 : ℝ) ≤ 4)
    have h2 : 4 * (Real.pi / 2 * ((n : ℝ) / ((n : ℝ) - 1))) = 2 * Real.pi * ((n : ℝ) / ((n : ℝ) - 1)) := by ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hn_ratio (by positivity))
  have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hprod_le : (2 : ℝ) ^ q * ∫ φ in (0 : ℝ)..(2 * Real.pi), |Real.sin φ| ^ p ≤
      (5 / 4) * (2 * Real.pi * (6 / 5)) :=
    mul_le_mul h2q hmain_int (intervalIntegral.integral_nonneg (by positivity) fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) (by norm_num)
  have hleft : (2 * Real.pi)⁻¹ * (2 * Real.pi + 2 * (n : ℝ)) *
      ((2 : ℝ) ^ q * ∫ φ in (0 : ℝ)..(2 * Real.pi), |Real.sin φ| ^ p) ≤
      (2 * Real.pi)⁻¹ * (2 * Real.pi + 2 * (n : ℝ)) * ((5 / 4) * (2 * Real.pi * (6 / 5))) :=
    mul_le_mul_of_nonneg_left hprod_le (by positivity)
  have hsimp : (2 * Real.pi)⁻¹ * (2 * Real.pi + 2 * (n : ℝ)) * ((5 / 4) * (2 * Real.pi * (6 / 5))) =
      3 * Real.pi + 3 * (n : ℝ) := by
    field_simp [hpi0]
    ring
  rw [hsimp] at hleft
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

lemma regular_branches_on_Icc {n : ℕ} (hn : 2 ≤ n) {F : ℂ[X]}
    (hFm : F.Monic) (hFd : F.natDegree = n)
    {lo a b hi : ℝ} (hlo : lo < a) (hab : a ≤ b) (hhi : b < hi)
    (hreg : ∀ t ∈ Icc lo hi, ∀ w : ℂ, F.eval w = (t : ℂ) → F.derivative.eval w ≠ 0) :
    ∃ z_br : Fin n → ℝ → ℂ,
      (∀ j : Fin n, ∀ t ∈ Icc lo hi,
        F.eval (z_br j t) = (t : ℂ) ∧
        HasDerivWithinAt (z_br j) ((F.derivative.eval (z_br j t))⁻¹) (Icc lo hi) t) ∧
      (∀ t ∈ Icc lo hi, Function.Injective (fun j => z_br j t)) ∧
      (∀ t ∈ Icc lo hi, ∀ w : ℂ, F.eval w = (t : ℂ) → ∃ j : Fin n, w = z_br j t) := by
  let t₀ : ℝ := (lo + hi) / 2
  have ht₀_lo : lo < t₀ := by dsimp [t₀]; linarith
  have ht₀_hi : t₀ < hi := by dsimp [t₀]; linarith
  have ht₀_mem : t₀ ∈ Icc lo hi := ⟨ht₀_lo.le, ht₀_hi.le⟩
  let q₀ : ℂ[X] := F - C (t₀ : ℂ)
  have hq₀_deg : q₀.natDegree = n := by rw [Polynomial.natDegree_sub_C, hFd]
  have hq₀_mon : q₀.Monic := hFm.sub_of_left <| Polynomial.degree_C_le.trans_lt <| by
    rw [Polynomial.degree_eq_natDegree hFm.ne_zero, hFd]; exact_mod_cast (by omega : 0 < n)
  obtain ⟨r₀, hr₀_prod⟩ := exists_roots_prod_of_monic hq₀_mon hq₀_deg
  have hr₀_eval : ∀ j : Fin n, F.eval (r₀ j) = (t₀ : ℂ) := by
    intro j
    have h0 : q₀.eval (r₀ j) = 0 := by
      rw [hr₀_prod, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    simpa [q₀, sub_eq_zero] using h0
  have hr₀_inj : Function.Injective r₀ := by
    intro j₁ j₂ heq
    by_contra hne
    have hprod_split : ∃ R : ℂ[X], q₀ = (X - C (r₀ j₁)) ^ 2 * R := by
      let S : Finset (Fin n) := Finset.univ.erase j₁
      have hj₁_nmem : j₁ ∉ S := Finset.notMem_erase j₁ _
      have hj₂_mem : j₂ ∈ S := Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j₂⟩
      let S' : Finset (Fin n) := S.erase j₂
      have hj₂_nmem : j₂ ∉ S' := Finset.notMem_erase j₂ _
      refine ⟨∏ j ∈ S', (X - C (r₀ j)), ?_⟩
      rw [hr₀_prod, ← Finset.mul_prod_erase Finset.univ (fun j => X - C (r₀ j)) (Finset.mem_univ j₁)]
      change (X - C (r₀ j₁)) * ∏ j ∈ S, (X - C (r₀ j)) = _
      rw [← Finset.mul_prod_erase S (fun j => X - C (r₀ j)) hj₂_mem, heq]
      ring
    obtain ⟨R, hR⟩ := hprod_split
    have hder : q₀.derivative = (X - C (r₀ j₁)) * (2 * R + (X - C (r₀ j₁)) * R.derivative) := by
      rw [hR, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C]
      simp only [Nat.cast_ofNat, map_ofNat]
      ring
    have hd0 : q₀.derivative.eval (r₀ j₁) = 0 := by rw [hder]; simp
    have hF0 : F.derivative.eval (r₀ j₁) = 0 := by simpa [q₀] using hd0
    exact hreg t₀ ht₀_mem (r₀ j₁) (hr₀_eval j₁) hF0
  let M_F : ℝ := ∑ k ∈ Finset.range n, ‖F.coeff k‖
  let R_F : ℝ := max 1 (M_F + max |lo| |hi| + 1)
  have hR_F_pos : 0 < R_F := by positivity
  have hw_bd_of_eval : ∀ t ∈ Icc lo hi, ∀ w : ℂ, F.eval w = (t : ℂ) → ‖w‖ ≤ R_F := by
    intro t ht w hwt
    by_contra hgt
    rw [not_le] at hgt
    have ht_le : ‖(t : ℂ)‖ ≤ max |lo| |hi| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      rcases abs_le.mp (le_max_left |lo| |hi|) with ⟨_, _⟩
      exact abs_le.mpr ⟨by linarith [ht.1, neg_abs_le lo, le_max_left |lo| |hi|],
        by linarith [ht.2, le_abs_self hi, le_max_right |lo| |hi|]⟩
    have hev : F.eval w = w ^ n + ∑ k ∈ Finset.range n, F.coeff k * w ^ k := by
      have h0 := congrArg (Polynomial.eval w) hFm.as_sum
      simpa [hFd, Polynomial.eval_finsetSum] using h0
    have hw1 : 1 ≤ ‖w‖ := (le_max_left _ _).trans hgt.le
    have hgt' : M_F + max |lo| |hi| + 1 ≤ ‖w‖ := (le_max_right _ _).trans hgt.le
    have hle : ‖w‖ ^ n ≤ ‖F.eval w‖ + ∑ k ∈ Finset.range n, ‖F.coeff k‖ * ‖w‖ ^ k := by
      calc ‖w‖ ^ n = ‖w ^ n‖ := (norm_pow w n).symm
        _ = ‖F.eval w - ∑ k ∈ Finset.range n, F.coeff k * w ^ k‖ := by rw [hev, add_sub_cancel_right]
        _ ≤ ‖F.eval w‖ + ‖∑ k ∈ Finset.range n, F.coeff k * w ^ k‖ := norm_sub_le _ _
        _ ≤ ‖F.eval w‖ + ∑ k ∈ Finset.range n, ‖F.coeff k * w ^ k‖ := by gcongr; exact norm_sum_le _ _
        _ = ‖F.eval w‖ + ∑ k ∈ Finset.range n, ‖F.coeff k‖ * ‖w‖ ^ k := by
            congr 1; exact Finset.sum_congr rfl fun k _ => by rw [norm_mul, norm_pow]
    have hterm : ∑ k ∈ Finset.range n, ‖F.coeff k‖ * ‖w‖ ^ k ≤ M_F * ‖w‖ ^ (n - 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw1 (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk))) (norm_nonneg _)
    have hpow : ‖w‖ ^ n = ‖w‖ * ‖w‖ ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
    have h1 : 1 ≤ ‖w‖ ^ (n - 1) := one_le_pow₀ hw1
    rw [hwt] at hle
    have hm_le : (M_F + max |lo| |hi| + 1) * ‖w‖ ^ (n - 1) ≤ ‖w‖ * ‖w‖ ^ (n - 1) :=
      mul_le_mul_of_nonneg_right hgt' (by positivity)
    rw [add_mul, add_mul, one_mul, ← hpow] at hm_le
    have ht_mul : ‖(t : ℂ)‖ ≤ max |lo| |hi| * ‖w‖ ^ (n - 1) := by
      nlinarith [ht_le, h1, abs_nonneg lo, le_max_left |lo| |hi|]
    linarith
  let K_F : Set ℂ := {w ∈ closedBall (0 : ℂ) R_F | ∃ t ∈ Icc lo hi, F.eval w = (t : ℂ)}
  have hK_F_comp : IsCompact K_F := by
    have hcl : IsClosed {w : ℂ | ∃ t ∈ Icc lo hi, F.eval w = (t : ℂ)} := by
      have himg : {w : ℂ | ∃ t ∈ Icc lo hi, F.eval w = (t : ℂ)} =
          (fun w : ℂ => F.eval w) ⁻¹' ((fun t : ℝ => (t : ℂ)) '' Icc lo hi) := by
        ext w; simp [eq_comm]
      rw [himg]
      exact (isCompact_Icc.image Complex.continuous_ofReal).isClosed.preimage F.continuous
    exact isCompact_closedBall (0 : ℂ) R_F |>.inter_right hcl
  have hK_F_ne0 : ∀ w ∈ K_F, F.derivative.eval w ≠ 0 := by
    rintro w ⟨_, t, ht, hwt⟩
    exact hreg t ht w hwt
  obtain ⟨M_inv, hM_inv⟩ := hK_F_comp.exists_bound_of_continuousOn
    (F.derivative.continuous.continuousOn.inv₀ hK_F_ne0)
  let δ_F : ℝ := (max M_inv 1)⁻¹
  have hδ_F_pos : 0 < δ_F := by positivity
  have hδ_F_le : ∀ w ∈ K_F, δ_F ≤ ‖F.derivative.eval w‖ := by
    intro w hw
    have h1 := hM_inv w hw
    simp only [Pi.inv_apply, norm_inv] at h1
    have hpos : 0 < ‖F.derivative.eval w‖ := norm_pos_iff.mpr (hK_F_ne0 w hw)
    have hle : ‖F.derivative.eval w‖⁻¹ ≤ max M_inv 1 := h1.trans (le_max_left _ _)
    rw [← one_div, one_div_le hpos (by positivity)] at hle
    dsimp only [δ_F]; rw [← one_div]; exact hle
  have hcd_Fd : ContDiff ℂ 1 (fun w : ℂ => F.derivative.eval w) := by
    have hev : (fun w : ℂ => F.derivative.eval w) =
        fun w => ∑ k ∈ Finset.range (F.derivative.natDegree + 1),
          F.derivative.coeff k * w ^ k := by
      ext w; rw [Polynomial.eval_eq_sum_range]
    rw [hev]
    exact ContDiff.sum fun k _ => contDiff_const.mul (contDiff_id.pow k)
  obtain ⟨K_Fd, hK_Fd⟩ := lipschitzOnWith_closedBall_of_contDiff hcd_Fd (0 : ℂ) (R_F + 1)
  let rad₀ : ℝ := min 1 (δ_F / (2 * max (K_Fd : ℝ) 1))
  have hrad₀_pos : 0 < rad₀ := by positivity
  have hU_safe : ∀ w₀ ∈ K_F, ∀ w ∈ closedBall w₀ rad₀,
      ‖w‖ ≤ R_F + 1 ∧ δ_F / 2 ≤ ‖F.derivative.eval w‖ := by
    intro w₀ hw₀ w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have hw₀_bd : ‖w₀‖ ≤ R_F := mem_closedBall_zero_iff.mp hw₀.1
    have hw_bd : ‖w‖ ≤ R_F + 1 := by
      have htri : ‖w‖ ≤ ‖w - w₀‖ + ‖w₀‖ := by simpa using norm_add_le (w - w₀) w₀
      linarith [hw.trans (min_le_left _ _)]
    have hlip := hK_Fd.dist_le_mul w (mem_closedBall_zero_iff.mpr hw_bd)
      w₀ (mem_closedBall_zero_iff.mpr (hw₀_bd.trans (by linarith)))
    rw [dist_eq_norm, dist_eq_norm] at hlip
    have hdiff : ‖F.derivative.eval w - F.derivative.eval w₀‖ ≤ δ_F / 2 := by
      have hle_r : ‖w - w₀‖ ≤ δ_F / (2 * max (K_Fd : ℝ) 1) := hw.trans (min_le_right _ _)
      have hmax : (K_Fd : ℝ) ≤ max (K_Fd : ℝ) 1 := le_max_left _ _
      calc ‖F.derivative.eval w - F.derivative.eval w₀‖
          ≤ (K_Fd : ℝ) * ‖w - w₀‖ := hlip
        _ ≤ max (K_Fd : ℝ) 1 * (δ_F / (2 * max (K_Fd : ℝ) 1)) :=
            mul_le_mul hmax hle_r (norm_nonneg _) (by positivity)
        _ = δ_F / 2 := by
            have hm : max (K_Fd : ℝ) 1 ≠ 0 := by positivity
            field_simp [hm]
    have htri2 := norm_sub_norm_le (F.derivative.eval w₀) (F.derivative.eval w)
    rw [norm_sub_rev] at htri2
    have hlb := hδ_F_le w₀ hw₀
    exact ⟨hw_bd, by linarith⟩
  let rad₀_nn : ℝ≥0 := ⟨rad₀, hrad₀_pos.le⟩
  have h_dir_ode : ∀ (dir : ℝ)
      (ht_in : ∀ s ∈ Icc (0 : ℝ) 1, t₀ + dir * s ∈ Icc lo hi)
      (z_start : ℂ) (hz_eval : F.eval z_start = (t₀ : ℂ)),
      ∃ γ : ℝ → ℂ, γ 0 = z_start ∧
        (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ K_F) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, F.eval (γ s) = ((t₀ + dir * s : ℝ) : ℂ)) ∧
        (∀ s ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt γ ((dir : ℂ) * (F.derivative.eval (γ s))⁻¹) (Icc 0 1) s) := by
    intro dir ht_in z_start hz_eval
    let L_vf : ℝ≥0 := ⟨max (|dir| * (δ_F / 2)⁻¹) 1, by positivity⟩
    let K_vf : ℝ≥0 := ⟨|dir| * (K_Fd : ℝ) * (δ_F / 2)⁻¹ ^ 2, by positivity⟩
    let N : ℕ := Nat.ceil (2 * (L_vf : ℝ) / (rad₀_nn : ℝ)) + 1
    have hN_pos : 0 < N := by positivity
    have hN_ge : 2 * (L_vf : ℝ) / (rad₀_nn : ℝ) ≤ N :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_succ _)
    let vf : ℝ → ℂ → ℂ := fun _ w => (dir : ℂ) * (F.derivative.eval w)⁻¹
    have hz_start_K : z_start ∈ K_F := ⟨mem_closedBall_zero_iff.mpr (hw_bd_of_eval t₀ ht₀_mem z_start hz_eval),
      t₀, ht₀_mem, hz_eval⟩
    have hstep : ∀ k : ℕ, k ≤ N →
        ∃ γ : ℝ → ℂ, γ 0 = z_start ∧
          (∀ s ∈ Icc (0 : ℝ) ((k : ℝ) / (N : ℝ)), γ s ∈ K_F) ∧
          (∀ s ∈ Icc (0 : ℝ) ((k : ℝ) / (N : ℝ)), F.eval (γ s) = ((t₀ + dir * s : ℝ) : ℂ)) ∧
          (∀ s ∈ Icc (0 : ℝ) ((k : ℝ) / (N : ℝ)),
            HasDerivWithinAt γ (vf s (γ s)) (Icc 0 ((k : ℝ) / (N : ℝ))) s) := by
      intro k hkN
      induction k with
      | zero =>
        refine ⟨fun _ => z_start, rfl, fun _ _ => hz_start_K, fun s hs => ?_, fun s hs => ?_⟩
        · simp only [Nat.cast_zero, zero_div] at hs
          have hs0 : s = 0 := le_antisymm hs.2 hs.1
          subst hs0; simpa using hz_eval
        · simp only [Nat.cast_zero, zero_div] at hs ⊢
          have hs0 : s = 0 := le_antisymm hs.2 hs.1
          subst hs0; exact hasDerivWithinAt_singleton_any _ _ 0
      | succ k ih =>
        obtain ⟨γ_prev, hγ0, hγ_K, hγ_ev, hγ_ode⟩ := ih (Nat.le_of_succ_le hkN)
        let tmin : ℝ := (k : ℝ) / (N : ℝ)
        let tmax : ℝ := ((k + 1 : ℕ) : ℝ) / (N : ℝ)
        have ht_le : tmin ≤ tmax := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (Nat.cast_nonneg N)
        have ht0_mem : 0 ≤ tmin := div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N)
        have htmax_le1 : tmax ≤ 1 := by dsimp [tmax]; rw [div_le_one (by positivity)]; exact_mod_cast hkN
        let s_pt : Icc tmin tmax := ⟨tmin, left_mem_Icc.mpr ht_le⟩
        let x₀ : ℂ := γ_prev tmin
        have hx₀_K : x₀ ∈ K_F := hγ_K tmin ⟨ht0_mem, le_rfl⟩
        have hPL : IsPicardLindelof vf s_pt x₀ rad₀_nn 0 L_vf K_vf := {
          lipschitzOnWith := fun _ _ => by
            refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
            rw [dist_eq_norm, dist_eq_norm]
            obtain ⟨hx_bd, hx_d⟩ := hU_safe x₀ hx₀_K x hx
            obtain ⟨hy_bd, hy_d⟩ := hU_safe x₀ hx₀_K y hy
            have hfx0 : F.derivative.eval x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
            have hfy0 : F.derivative.eval y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
            have hlip := hK_Fd.dist_le_mul y (mem_closedBall_zero_iff.mpr hy_bd)
              x (mem_closedBall_zero_iff.mpr hx_bd)
            rw [dist_eq_norm, dist_eq_norm] at hlip
            dsimp [vf]
            have hid : (dir : ℂ) * (F.derivative.eval x)⁻¹ - (dir : ℂ) * (F.derivative.eval y)⁻¹ =
                (dir : ℂ) * (F.derivative.eval y - F.derivative.eval x) /
                  (F.derivative.eval x * F.derivative.eval y) := by
              field_simp [hfx0, hfy0]
            rw [hid, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hden : (δ_F / 2) ^ 2 ≤ ‖F.derivative.eval x‖ * ‖F.derivative.eval y‖ := by
              have h1 : 0 ≤ δ_F / 2 := by positivity
              nlinarith
            have hnum : |dir| * ‖F.derivative.eval y - F.derivative.eval x‖ ≤
                |dir| * ((K_Fd : ℝ) * ‖y - x‖) :=
              mul_le_mul_of_nonneg_left hlip (abs_nonneg _)
            rw [norm_sub_rev y x] at hnum
            have hpos_d : 0 < (δ_F / 2) ^ 2 := by positivity
            calc |dir| * ‖F.derivative.eval y - F.derivative.eval x‖ /
                  (‖F.derivative.eval x‖ * ‖F.derivative.eval y‖)
                ≤ (|dir| * ((K_Fd : ℝ) * ‖x - y‖)) / ((δ_F / 2) ^ 2) :=
                  div_le_div₀ (by positivity) hnum hpos_d hden
              _ = (K_vf : ℝ) * ‖x - y‖ := by
                  change |dir| * ((K_Fd : ℝ) * ‖x - y‖) / (δ_F / 2) ^ 2 = (|dir| * (K_Fd : ℝ) * (δ_F / 2)⁻¹ ^ 2) * ‖x - y‖
                  rw [div_eq_mul_inv]; ring
          continuousOn := fun _ _ => continuousOn_const
          norm_le := fun _ _ x hx => by
            obtain ⟨_, hx_d⟩ := hU_safe x₀ hx₀_K x hx
            dsimp [vf]
            rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
            have hpos : 0 < δ_F / 2 := by positivity
            have hinv : ‖F.derivative.eval x‖⁻¹ ≤ (δ_F / 2)⁻¹ :=
              inv_anti₀ hpos hx_d
            calc |dir| * ‖F.derivative.eval x‖⁻¹ ≤ |dir| * (δ_F / 2)⁻¹ :=
                  mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
              _ ≤ (L_vf : ℝ) := le_max_left _ _
          mul_max_le := by
            have hsub : max (tmax - s_pt) (s_pt - tmin) = 1 / (N : ℝ) := by
              dsimp [s_pt, tmin, tmax]
              have h1 : ((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by push_cast; ring
              rw [h1, sub_self, max_eq_left (by positivity)]
            rw [hsub]
            have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
            have hr0 : (0 : ℝ) < (rad₀_nn : ℝ) := hrad₀_pos
            have hmul : (L_vf : ℝ) * (1 / (N : ℝ)) ≤ (rad₀_nn : ℝ) := by
              rw [mul_one_div, div_le_iff₀ hN0]
              have := (div_le_iff₀ hr0).mp hN_ge
              linarith
            simpa using hmul
        }
        obtain ⟨α, hα0, hα_ode⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
        have hα_cont : ContinuousOn α (Icc tmin tmax) := fun s hs => (hα_ode s hs).continuousWithinAt
        have hhmul_r02 : (L_vf : ℝ) * (1 / (N : ℝ)) ≤ (rad₀_nn : ℝ) / 2 := by
          have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
          have hr0 : (0 : ℝ) < (rad₀_nn : ℝ) := hrad₀_pos
          rw [mul_one_div, div_le_iff₀ hN0]
          have := (div_le_iff₀ hr0).mp hN_ge
          linarith
        have hvf_bd : ∀ s x, x ∈ closedBall x₀ (rad₀_nn : ℝ) → ‖vf s x‖ ≤ (L_vf : ℝ) := by
          intro _ x hx
          obtain ⟨_, hx_d⟩ := hU_safe x₀ hx₀_K x hx
          dsimp [vf]
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
          have hinv : ‖F.derivative.eval x‖⁻¹ ≤ (δ_F / 2)⁻¹ := inv_anti₀ (by positivity) hx_d
          calc |dir| * ‖F.derivative.eval x‖⁻¹ ≤ |dir| * (δ_F / 2)⁻¹ :=
                mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
            _ ≤ (L_vf : ℝ) := le_max_left _ _
        have hα_ball : ∀ s ∈ Icc tmin tmax, α s ∈ closedBall x₀ (rad₀_nn : ℝ) := by
          let B_set : Set ℝ := {s ∈ Icc tmin tmax | ∀ t ∈ Icc tmin s, α t ∈ closedBall x₀ (rad₀_nn : ℝ)}
          have htmin_B : tmin ∈ B_set := by
            refine ⟨left_mem_Icc.mpr ht_le, fun t ht => ?_⟩
            have hteq : t = tmin := le_antisymm ht.2 ht.1
            subst hteq; rw [hα0]; exact mem_closedBall_self rad₀_nn.2
          have hB_bdd : BddAbove B_set := ⟨tmax, fun _ hx => hx.1.2⟩
          set s₁ := sSup B_set
          have hs₁_mem : s₁ ∈ Icc tmin tmax := ⟨le_csSup hB_bdd htmin_B, csSup_le ⟨tmin, htmin_B⟩ fun _ hx => hx.1.2⟩
          have hs₁_lt : ∀ t ∈ Ico tmin s₁, α t ∈ closedBall x₀ (rad₀_nn : ℝ) := by
            intro t ht
            obtain ⟨u, huB, htu⟩ := exists_lt_of_lt_csSup ⟨tmin, htmin_B⟩ ht.2
            exact huB.2 t ⟨ht.1, htu.le⟩
          have hs₁_pt : α s₁ ∈ closedBall x₀ (rad₀_nn : ℝ) := by
            rcases eq_or_lt_of_le hs₁_mem.1 with h0 | hpos
            · rw [← h0, hα0]; exact mem_closedBall_self rad₀_nn.2
            · have hmem : Ico tmin s₁ ∈ 𝓝[<] s₁ := Ico_mem_nhdsLT hpos
              have hsub : Ico tmin s₁ ⊆ Icc tmin tmax := fun _ hx => ⟨hx.1, hx.2.le.trans hs₁_mem.2⟩
              have hle : 𝓝[<] s₁ ≤ 𝓝[Icc tmin tmax] s₁ :=
                le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (mem_of_superset hmem hsub))
              have hlim : Tendsto α (𝓝[<] s₁) (𝓝 (α s₁)) := (hα_cont s₁ hs₁_mem).tendsto.mono_left hle
              exact isClosed_closedBall.mem_of_tendsto hlim (Eventually.mono hmem hs₁_lt)
          have hs₁_all : ∀ t ∈ Icc tmin s₁, α t ∈ closedBall x₀ (rad₀_nn : ℝ) := fun t ht => by
            rcases eq_or_lt_of_le ht.2 with rfl | hlt
            · exact hs₁_pt
            · exact hs₁_lt t ⟨ht.1, hlt⟩
          have hs₁_half : ‖α s₁ - x₀‖ ≤ (rad₀_nn : ℝ) / 2 := by
            have hmv := (convex_Icc tmin s₁).norm_image_sub_le_of_norm_hasFDerivWithin_le
              (fun t ht => ((hα_ode t ⟨ht.1, ht.2.trans hs₁_mem.2⟩).mono
                (Icc_subset_Icc_right hs₁_mem.2)).hasFDerivWithinAt)
              (fun t ht => by
                rw [ContinuousLinearMap.opNorm_le_iff L_vf.coe_nonneg]
                intro r
                simp only [ContinuousLinearMap.toSpanSingleton_apply, norm_smul, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_left (hvf_bd t (α t) (hs₁_all t ht)) (abs_nonneg r) |>.trans_eq (mul_comm _ _))
              (left_mem_Icc.mpr hs₁_mem.1) (right_mem_Icc.mpr hs₁_mem.1)
            rw [hα0] at hmv
            have hlen : ‖s₁ - tmin‖ ≤ 1 / (N : ℝ) := by
              rw [Real.norm_of_nonneg (sub_nonneg.mpr hs₁_mem.1)]
              have : tmax - tmin = 1 / (N : ℝ) := by dsimp [tmin, tmax]; push_cast; ring
              linarith [hs₁_mem.2]
            exact hmv.trans ((mul_le_mul_of_nonneg_left hlen L_vf.coe_nonneg).trans hhmul_r02)
          by_cases hs₁_max : s₁ = tmax
          · rw [hs₁_max] at hs₁_all; exact hs₁_all
          · have hs₁_lt_max : s₁ < tmax := lt_of_le_of_ne hs₁_mem.2 hs₁_max
            obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.continuousWithinAt_iff.mp (hα_cont s₁ hs₁_mem)
              ((rad₀_nn : ℝ) / 2) (half_pos hrad₀_pos)
            let δ := min (δ₁ / 2) (tmax - s₁)
            have hδ_pos : 0 < δ := lt_min (half_pos hδ₁_pos) (sub_pos.mpr hs₁_lt_max)
            have hs₁δ_mem : s₁ + δ ∈ B_set := by
              refine ⟨⟨by linarith [hs₁_mem.1], by dsimp [δ]; linarith [min_le_right (δ₁ / 2) (tmax - s₁)]⟩, ?_⟩
              intro t ht
              rcases le_or_gt t s₁ with hle | hgt
              · exact hs₁_all t ⟨ht.1, hle⟩
              · rw [mem_closedBall, dist_eq_norm]
                have hdist : dist t s₁ < δ₁ := by
                  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hgt.le)]
                  have : δ ≤ δ₁ / 2 := min_le_left _ _
                  linarith [ht.2]
                have hαt := hδ₁_ball ⟨ht.1, ht.2.trans (by dsimp [δ]; linarith [min_le_right (δ₁ / 2) (tmax - s₁)])⟩ hdist
                rw [dist_eq_norm] at hαt
                have htri : ‖α t - x₀‖ ≤ ‖α t - α s₁‖ + ‖α s₁ - x₀‖ := by
                  simpa using norm_add_le (α t - α s₁) (α s₁ - x₀)
                linarith
            have := le_csSup hB_bdd hs₁δ_mem
            linarith
        let γ_new : ℝ → ℂ := fun s => if s ≤ tmin then γ_prev s else α s
        have hγ_patch := hasDerivWithinAt_patch ht0_mem ht_le hα0.symm hγ_ode hα_ode
        have hγ_new0 : γ_new 0 = z_start := by dsimp [γ_new]; rw [if_pos ht0_mem, hγ0]
        have hF_ne0 : ∀ s ∈ Icc (0 : ℝ) tmax, F.derivative.eval (γ_new s) ≠ 0 := by
          intro s hs
          rcases le_or_gt s tmin with hle | hgt
          · have hsK : γ_new s ∈ K_F := by dsimp [γ_new]; rw [if_pos hle]; exact hγ_K s ⟨hs.1, hle⟩
            exact hK_F_ne0 _ hsK
          · have hsafe := hU_safe x₀ hx₀_K (α s) (hα_ball s ⟨hgt.le, hs.2⟩)
            have hge : γ_new s = α s := by dsimp [γ_new]; rw [if_neg (not_le.mpr hgt)]
            rw [hge]
            exact norm_ne_zero_iff.mp (by linarith [hsafe.2])
        have hF_deriv_one : ∀ s ∈ Icc (0 : ℝ) tmax,
            HasDerivWithinAt (fun t => F.eval (γ_new t)) (dir : ℂ) (Icc 0 tmax) s := by
          intro s hs
          have hFd_at : HasDerivAt (fun w => F.eval w) (F.derivative.eval (γ_new s)) (γ_new s) := by
            simpa using F.hasDerivAt (γ_new s)
          refine (hFd_at.comp_hasDerivWithinAt s (hγ_patch s hs)).congr_deriv ?_
          dsimp [vf]
          rw [← mul_assoc, mul_comm (F.derivative.eval (γ_new s)) (dir : ℂ), mul_assoc,
            mul_inv_cancel₀ (hF_ne0 s hs), mul_one]
        have hF_ev_new : ∀ s ∈ Icc (0 : ℝ) tmax, F.eval (γ_new s) = ((t₀ + dir * s : ℝ) : ℂ) := by
          intro s hs
          let g_diff : ℝ → ℂ := fun t => F.eval (γ_new t) - ((t₀ + dir * t : ℝ) : ℂ)
          have hg_d : ∀ t ∈ Icc (0 : ℝ) tmax, HasDerivWithinAt g_diff 0 (Icc 0 tmax) t := by
            intro t ht
            have hlin : HasDerivAt (fun r : ℝ => ((t₀ + dir * r : ℝ) : ℂ)) (dir : ℂ) t := by
              have h1 : HasDerivAt (fun r : ℝ => t₀ + dir * r) dir t :=
                by simpa using ((hasDerivAt_id t).const_mul dir).const_add t₀
              exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1).congr_deriv (by simp)
            exact ((hF_deriv_one t ht).sub hlin.hasDerivWithinAt).congr_deriv (sub_self _)
          have hnorm := (convex_Icc (0 : ℝ) tmax).norm_image_sub_le_of_norm_hasFDerivWithin_le (C := 0)
            (fun t ht => (hg_d t ht).hasFDerivWithinAt) (fun _ _ => by simp)
            (left_mem_Icc.mpr (ht0_mem.trans ht_le)) hs
          rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
          have hg0 : g_diff 0 = 0 := by simp [g_diff, hγ_new0, hz_eval]
          rw [hg0] at hnorm
          exact sub_eq_zero.mp hnorm
        have hγ_K_new : ∀ s ∈ Icc (0 : ℝ) tmax, γ_new s ∈ K_F := fun s hs =>
          ⟨mem_closedBall_zero_iff.mpr (hw_bd_of_eval _ (ht_in s ⟨hs.1, hs.2.trans htmax_le1⟩) _ (hF_ev_new s hs)),
            t₀ + dir * s, ht_in s ⟨hs.1, hs.2.trans htmax_le1⟩, hF_ev_new s hs⟩
        exact ⟨γ_new, hγ_new0, hγ_K_new, hF_ev_new, hγ_patch⟩
    obtain ⟨γ, hγ0, hγ_K, hγ_ev, hγ_ode⟩ := hstep N le_rfl
    have hNN : (N : ℝ) / (N : ℝ) = 1 := div_self (Nat.cast_ne_zero.mpr hN_pos.ne')
    rw [hNN] at hγ_K hγ_ev hγ_ode
    exact ⟨γ, hγ0, hγ_K, hγ_ev, hγ_ode⟩
  have hL_pos : 0 < hi - t₀ := sub_pos.mpr ht₀_hi
  have hR_pos : 0 < t₀ - lo := sub_pos.mpr ht₀_lo
  have h_fwd_in : ∀ s ∈ Icc (0 : ℝ) 1, t₀ + (hi - t₀) * s ∈ Icc lo hi := fun s hs =>
    ⟨by nlinarith [ht₀_lo, hs.1], by nlinarith [hs.2, ht₀_hi]⟩
  have h_bwd_in : ∀ s ∈ Icc (0 : ℝ) 1, t₀ + (-(t₀ - lo)) * s ∈ Icc lo hi := fun s hs =>
    ⟨by nlinarith [hs.2, ht₀_lo], by nlinarith [ht₀_hi, hs.1]⟩
  choose γ_fwd hγf0 hγf_K hγf_ev hγf_ode using fun j : Fin n =>
    h_dir_ode (hi - t₀) h_fwd_in (r₀ j) (hr₀_eval j)
  choose γ_bwd hγb0 hγb_K hγb_ev hγb_ode using fun j : Fin n =>
    h_dir_ode (-(t₀ - lo)) h_bwd_in (r₀ j) (hr₀_eval j)
  let z_br : Fin n → ℝ → ℂ := fun j t =>
    if t ≤ t₀ then γ_bwd j ((t₀ - t) / (t₀ - lo)) else γ_fwd j ((t - t₀) / (hi - t₀))
  have hz_br_ev : ∀ j t, t ∈ Icc lo hi → F.eval (z_br j t) = (t : ℂ) := by
    intro j t ht
    dsimp [z_br]
    split_ifs with hle
    · have hs : (t₀ - t) / (t₀ - lo) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hle) hR_pos.le,
          (div_le_one hR_pos).mpr (by linarith [ht.1])⟩
      have hev := hγb_ev j _ hs
      have ht_eq : t₀ + -(t₀ - lo) * ((t₀ - t) / (t₀ - lo)) = t := by
        field_simp [hR_pos.ne']; ring
      simpa [ht_eq] using hev.trans (by exact_mod_cast ht_eq)
    · have hgt : t₀ < t := not_le.mp hle
      have hs : (t - t₀) / (hi - t₀) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hgt.le) hL_pos.le,
          (div_le_one hL_pos).mpr (by linarith [ht.2])⟩
      have hev := hγf_ev j _ hs
      have ht_eq : t₀ + (hi - t₀) * ((t - t₀) / (hi - t₀)) = t := by
        field_simp [hL_pos.ne']; ring
      simpa [ht_eq] using hev.trans (by exact_mod_cast ht_eq)
  have hz_br_ode : ∀ j t, t ∈ Icc lo hi →
      HasDerivWithinAt (z_br j) ((F.derivative.eval (z_br j t))⁻¹) (Icc lo hi) t := by
    intro j t ht
    let g_left : ℝ → ℂ := fun r => γ_bwd j ((t₀ - r) / (t₀ - lo))
    let g_right : ℝ → ℂ := fun r => γ_fwd j ((r - t₀) / (hi - t₀))
    have hl_ode : ∀ r ∈ Icc lo t₀, HasDerivWithinAt g_left ((F.derivative.eval (g_left r))⁻¹) (Icc lo t₀) r := by
      intro r hr
      have hs : (t₀ - r) / (t₀ - lo) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hr.2) hR_pos.le, (div_le_one hR_pos).mpr (by linarith [hr.1])⟩
      have haff : HasDerivWithinAt (fun u : ℝ => (t₀ - u) / (t₀ - lo)) (-(t₀ - lo)⁻¹) (Icc lo t₀) r := by
        have h1 : HasDerivAt (fun u : ℝ => (t₀ - u) / (t₀ - lo)) (-(t₀ - lo)⁻¹) r := by
          have hsub : HasDerivAt (fun u : ℝ => t₀ - u) (-1) r := (hasDerivAt_id r).const_sub t₀
          simpa [neg_div] using hsub.div_const (t₀ - lo)
        exact h1.hasDerivWithinAt
      have hcomp := (hγb_ode j _ hs).scomp r haff fun u hu =>
        show (t₀ - u) / (t₀ - lo) ∈ Icc (0 : ℝ) 1 from
          ⟨div_nonneg (sub_nonneg.mpr hu.2) hR_pos.le, (div_le_one hR_pos).mpr (by linarith [hu.1])⟩
      refine hcomp.congr_deriv ?_
      rw [Complex.real_smul]
      dsimp only [g_left]
      push_cast
      have hR0 : (t₀ - lo : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr hR_pos.ne'
      field_simp [hR0]
    have hr_ode : ∀ r ∈ Icc t₀ hi, HasDerivWithinAt g_right ((F.derivative.eval (g_right r))⁻¹) (Icc t₀ hi) r := by
      intro r hr
      have hs : (r - t₀) / (hi - t₀) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hr.1) hL_pos.le, (div_le_one hL_pos).mpr (by linarith [hr.2])⟩
      have haff : HasDerivWithinAt (fun u : ℝ => (u - t₀) / (hi - t₀)) ((hi - t₀)⁻¹) (Icc t₀ hi) r := by
        have h1 : HasDerivAt (fun u : ℝ => (u - t₀) / (hi - t₀)) ((hi - t₀)⁻¹) r := by
          have hsub : HasDerivAt (fun u : ℝ => u - t₀) 1 r := (hasDerivAt_id r).sub_const t₀
          simpa [one_div] using hsub.div_const (hi - t₀)
        exact h1.hasDerivWithinAt
      have hcomp := (hγf_ode j _ hs).scomp r haff fun u hu =>
        show (u - t₀) / (hi - t₀) ∈ Icc (0 : ℝ) 1 from
          ⟨div_nonneg (sub_nonneg.mpr hu.1) hL_pos.le, (div_le_one hL_pos).mpr (by linarith [hu.2])⟩
      refine hcomp.congr_deriv ?_
      rw [Complex.real_smul]
      dsimp only [g_right]
      push_cast
      have hL0 : (hi - t₀ : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr hL_pos.ne'
      field_simp [hL0]
    rcases lt_trichotomy t t₀ with hlt | rfl | hgt
    · have hnhds : Icc lo t₀ ∈ 𝓝[Icc lo hi] t := by
        refine mem_nhdsWithin.mpr ⟨Iio t₀, isOpen_Iio, hlt, ?_⟩
        rintro u ⟨hu1, hu2⟩; exact ⟨hu2.1, hu1.le⟩
      have hev : g_left =ᶠ[𝓝[Icc lo hi] t] z_br j :=
        mem_of_superset hnhds fun u hu => by dsimp [z_br]; rw [if_pos hu.2]
      have hpt : g_left t = z_br j t := by dsimp [z_br]; rw [if_pos hlt.le]
      have hres := ((hl_ode t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq hev.symm hpt.symm
      simpa [hpt] using hres
    · have hev_l : g_left =ᶠ[𝓝[Icc lo t₀] t₀] z_br j :=
        eventually_nhdsWithin_of_forall fun u hu => by dsimp [z_br]; rw [if_pos hu.2]
      have hpt_l : g_left t₀ = z_br j t₀ := by dsimp [z_br]; rw [if_pos le_rfl]
      have hu_l : HasDerivWithinAt (z_br j) ((F.derivative.eval (z_br j t₀))⁻¹) (Icc lo t₀) t₀ := by
        simpa [hpt_l] using (hl_ode t₀ ⟨ht₀_lo.le, le_rfl⟩).congr_of_eventuallyEq hev_l.symm hpt_l.symm
      have hev_r : g_right =ᶠ[𝓝[Icc t₀ hi] t₀] z_br j :=
        eventually_nhdsWithin_of_forall fun u hu => by
          dsimp [z_br]; by_cases hle : u ≤ t₀
          · have hue : u = t₀ := le_antisymm hle hu.1
            subst hue; simp [g_left, g_right, hγb0, hγf0]
          · dsimp only [g_right]; rw [if_neg hle]
      have hpt_r : g_right t₀ = z_br j t₀ := by
        dsimp [z_br, g_left, g_right]; rw [if_pos le_rfl]; simp [hγb0, hγf0]
      have hu_r : HasDerivWithinAt (z_br j) ((F.derivative.eval (z_br j t₀))⁻¹) (Icc t₀ hi) t₀ := by
        simpa [hpt_r] using (hr_ode t₀ ⟨le_rfl, ht₀_hi.le⟩).congr_of_eventuallyEq hev_r.symm hpt_r.symm
      rw [show Icc lo hi = Icc lo t₀ ∪ Icc t₀ hi from (Icc_union_Icc_eq_Icc ht₀_lo.le ht₀_hi.le).symm]
      exact hu_l.union hu_r
    · have hnhds : Icc t₀ hi ∈ 𝓝[Icc lo hi] t := by
        refine mem_nhdsWithin.mpr ⟨Ioi t₀, isOpen_Ioi, hgt, ?_⟩
        rintro u ⟨hu1, hu2⟩; exact ⟨hu1.le, hu2.2⟩
      have hev : g_right =ᶠ[𝓝[Icc lo hi] t] z_br j :=
        mem_of_superset hnhds fun u hu => by
          dsimp [z_br]; by_cases hle : u ≤ t₀
          · have hue : u = t₀ := le_antisymm hle hu.1
            subst hue; simp [g_left, g_right, hγb0, hγf0]
          · dsimp only [g_right]; rw [if_neg hle]
      have hpt : g_right t = z_br j t := by dsimp [z_br]; rw [if_neg (not_le.mpr hgt)]
      have hres := ((hr_ode t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq hev.symm hpt.symm
      simpa [hpt] using hres
  have hz_br_inj : ∀ t ∈ Icc lo hi, Function.Injective (fun j => z_br j t) := by
    intro t ht j₁ j₂ heq
    have hK_mem : ∀ j s, s ∈ Icc lo hi → z_br j s ∈ K_F := fun j s hs =>
      ⟨mem_closedBall_zero_iff.mpr (hw_bd_of_eval s hs (z_br j s) (hz_br_ev j s hs)), s, hs, hz_br_ev j s hs⟩
    let K_lip : ℝ≥0 := ⟨(K_Fd : ℝ) * δ_F⁻¹ ^ 2, by positivity⟩
    have hLip : LipschitzOnWith K_lip (fun w : ℂ => (F.derivative.eval w)⁻¹)
        {w ∈ closedBall (0 : ℂ) R_F | δ_F ≤ ‖F.derivative.eval w‖} := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rw [dist_eq_norm, dist_eq_norm]
      have hfx0 : F.derivative.eval x ≠ 0 := norm_ne_zero_iff.mp (by linarith [hx.2])
      have hfy0 : F.derivative.eval y ≠ 0 := norm_ne_zero_iff.mp (by linarith [hy.2])
      have hlip := hK_Fd.dist_le_mul y ((mem_closedBall_zero_iff.mp hy.1).trans (by linarith) |> mem_closedBall_zero_iff.mpr)
        x ((mem_closedBall_zero_iff.mp hx.1).trans (by linarith) |> mem_closedBall_zero_iff.mpr)
      rw [dist_eq_norm, dist_eq_norm] at hlip
      have hid : (F.derivative.eval x)⁻¹ - (F.derivative.eval y)⁻¹ =
          (F.derivative.eval y - F.derivative.eval x) / (F.derivative.eval x * F.derivative.eval y) := by
        field_simp [hfx0, hfy0]
      rw [hid, norm_div, norm_mul]
      have hden : δ_F ^ 2 ≤ ‖F.derivative.eval x‖ * ‖F.derivative.eval y‖ := by
        nlinarith [hx.2, hy.2, hδ_F_pos]
      rw [norm_sub_rev y x] at hlip
      calc ‖F.derivative.eval y - F.derivative.eval x‖ / (‖F.derivative.eval x‖ * ‖F.derivative.eval y‖)
          ≤ ((K_Fd : ℝ) * ‖x - y‖) / (δ_F ^ 2) := div_le_div₀ (by positivity) hlip (sq_pos_of_pos hδ_F_pos) hden
        _ = (K_lip : ℝ) * ‖x - y‖ := by
            change ((K_Fd : ℝ) * ‖x - y‖) / δ_F ^ 2 = ((K_Fd : ℝ) * δ_F⁻¹ ^ 2) * ‖x - y‖
            rw [div_eq_mul_inv]; ring
    have hLip_neg : LipschitzOnWith K_lip (fun w : ℂ => -((F.derivative.eval w)⁻¹))
        {w ∈ closedBall (0 : ℂ) R_F | δ_F ≤ ‖F.derivative.eval w‖} := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      have hd := hLip.dist_le_mul x hx y hy
      rw [dist_eq_norm, dist_eq_norm] at hd ⊢
      rwa [show -((F.derivative.eval x)⁻¹) - -((F.derivative.eval y)⁻¹) =
          (F.derivative.eval y)⁻¹ - (F.derivative.eval x)⁻¹ by ring, norm_sub_rev]
    have hz_t0 : ∀ j, z_br j t₀ = r₀ j := by intro j; dsimp [z_br]; simp [hγb0]
    apply hr₀_inj
    rw [← hz_t0 j₁, ← hz_t0 j₂]
    rcases le_or_gt t t₀ with hle | hgt
    · let u₁ : ℝ → ℂ := fun r => z_br j₁ (t + r)
      let u₂ : ℝ → ℂ := fun r => z_br j₂ (t + r)
      have hmem : ∀ j r, r ∈ Icc (0 : ℝ) (t₀ - t) →
          z_br j (t + r) ∈ {w ∈ closedBall (0 : ℂ) R_F | δ_F ≤ ‖F.derivative.eval w‖} := fun j r hr =>
        ⟨(hK_mem j (t + r) ⟨by linarith [ht.1, hr.1], by linarith [hr.2, ht₀_hi]⟩).1,
          hδ_F_le _ (hK_mem j (t + r) ⟨by linarith [ht.1, hr.1], by linarith [hr.2, ht₀_hi]⟩)⟩
      have hc : ∀ j, ContinuousOn (fun r => z_br j (t + r)) (Icc 0 (t₀ - t)) := fun j =>
        ContinuousOn.comp (fun s hs => (hz_br_ode j s hs).continuousWithinAt) (continuous_const.add continuous_id).continuousOn
          fun r hr => ⟨by linarith [ht.1, hr.1], by linarith [hr.2, ht₀_hi]⟩
      have hd : ∀ j, ∀ r ∈ Ico (0 : ℝ) (t₀ - t),
          HasDerivWithinAt (fun r => z_br j (t + r)) ((F.derivative.eval (z_br j (t + r)))⁻¹) (Ici r) r := by
        intro j r hr
        have hshift : HasDerivWithinAt (fun s : ℝ => t + s) (1 : ℝ) (Ici r) r :=
          (hasDerivWithinAt_id r (Ici r)).const_add t
        have hnhds : Icc lo hi ∈ 𝓝[Ici (t + r)] (t + r) := by
          refine mem_nhdsWithin.mpr ⟨Iio hi, isOpen_Iio, mem_Iio.mpr (by linarith [hr.2, ht₀_hi]), ?_⟩
          rintro u ⟨hu1, hu2⟩
          exact ⟨by linarith [ht.1, hr.1, mem_Ici.mp hu2], (mem_Iio.mp hu1).le⟩
        have h1 := ((hz_br_ode j (t + r) ⟨by linarith [ht.1, hr.1], by linarith [hr.2, ht₀_hi]⟩).mono_of_mem_nhdsWithin hnhds).scomp r hshift
          fun s hs => show t + s ∈ Ici (t + r) by rw [mem_Ici] at hs ⊢; linarith
        simpa only [one_smul, Function.comp_def] using h1
      have hdist := dist_le_of_trajectories_ODE_of_mem (v := fun _ w => (F.derivative.eval w)⁻¹)
        (s := fun _ => {w ∈ closedBall (0 : ℂ) R_F | δ_F ≤ ‖F.derivative.eval w‖})
        (fun _ _ => hLip) (hc j₁) (hd j₁) (fun r hr => hmem j₁ r (Ico_subset_Icc_self hr))
        (hc j₂) (hd j₂) (fun r hr => hmem j₂ r (Ico_subset_Icc_self hr))
        (show dist (u₁ 0) (u₂ 0) ≤ 0 by simp [u₁, u₂, heq])
      have h1 := dist_le_zero.mp (by simpa only [zero_mul] using hdist (t₀ - t) ⟨sub_nonneg.mpr hle, le_rfl⟩)
      simpa [add_sub_cancel] using h1
    · let u₁ : ℝ → ℂ := fun r => z_br j₁ (t - r)
      let u₂ : ℝ → ℂ := fun r => z_br j₂ (t - r)
      have hmem : ∀ j r, r ∈ Icc (0 : ℝ) (t - t₀) →
          z_br j (t - r) ∈ {w ∈ closedBall (0 : ℂ) R_F | δ_F ≤ ‖F.derivative.eval w‖} := fun j r hr =>
        ⟨(hK_mem j (t - r) ⟨by linarith [ht₀_lo, hr.2], by linarith [hr.1, ht.2]⟩).1,
          hδ_F_le _ (hK_mem j (t - r) ⟨by linarith [ht₀_lo, hr.2], by linarith [hr.1, ht.2]⟩)⟩
      have hc : ∀ j, ContinuousOn (fun r => z_br j (t - r)) (Icc 0 (t - t₀)) := fun j =>
        ContinuousOn.comp (fun s hs => (hz_br_ode j s hs).continuousWithinAt) (continuous_const.sub continuous_id).continuousOn
          fun r hr => ⟨by linarith [ht₀_lo, hr.2], by linarith [hr.1, ht.2]⟩
      have hd : ∀ j, ∀ r ∈ Ico (0 : ℝ) (t - t₀),
          HasDerivWithinAt (fun r => z_br j (t - r)) (-((F.derivative.eval (z_br j (t - r)))⁻¹)) (Ici r) r := by
        intro j r hr
        have hshift : HasDerivWithinAt (fun s : ℝ => t - s) (-1 : ℝ) (Ici r) r :=
          (hasDerivWithinAt_id r (Ici r)).const_sub t
        have hnhds : Icc lo hi ∈ 𝓝[Iic (t - r)] (t - r) := by
          refine mem_nhdsWithin.mpr ⟨Ioi lo, isOpen_Ioi, mem_Ioi.mpr (by linarith [hr.2, ht₀_lo]), ?_⟩
          rintro u ⟨hu1, hu2⟩
          exact ⟨(mem_Ioi.mp hu1).le, by linarith [hr.1, ht.2, mem_Iic.mp hu2]⟩
        have h1 := ((hz_br_ode j (t - r) ⟨by linarith [ht₀_lo, hr.2], by linarith [hr.1, ht.2]⟩).mono_of_mem_nhdsWithin hnhds).scomp r hshift
          fun s hs => show t - s ∈ Iic (t - r) by rw [mem_Iic]; rw [mem_Ici] at hs; linarith
        simpa only [neg_smul, one_smul, Function.comp_def] using h1
      have hdist := dist_le_of_trajectories_ODE_of_mem (v := fun _ w => -((F.derivative.eval w)⁻¹))
        (s := fun _ => {w ∈ closedBall (0 : ℂ) R_F | δ_F ≤ ‖F.derivative.eval w‖})
        (fun _ _ => hLip_neg) (hc j₁) (hd j₁) (fun r hr => hmem j₁ r (Ico_subset_Icc_self hr))
        (hc j₂) (hd j₂) (fun r hr => hmem j₂ r (Ico_subset_Icc_self hr))
        (show dist (u₁ 0) (u₂ 0) ≤ 0 by simp [u₁, u₂, heq])
      have h1 := dist_le_zero.mp (by simpa only [zero_mul] using hdist (t - t₀) ⟨sub_nonneg.mpr hgt.le, le_rfl⟩)
      simpa [sub_sub_cancel] using h1
  refine ⟨z_br, fun j t ht => ⟨hz_br_ev j t ht, hz_br_ode j t ht⟩, hz_br_inj, fun t ht w hwt => ?_⟩
  exact roots_of_monic_eq_image (by omega : 1 ≤ n) hFm hFd (hz_br_inj t ht) (fun j => hz_br_ev j t ht) hwt

end CircleH2AndJordan


section CroftonExhaustionAndMain

open Erdos114MobiusH2 CurvH3R1H2Helpers Lemma4Core

lemma single_arc_crofton_set {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hPm : P.Monic) (hPd : P.natDegree = n)
    {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    {γ γ' : ℝ → ℂ}
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Icc a b))
    (han' : AnalyticOnNhd ℝ γ' (Ioo (a - δ) (b + δ)))
    (hinj : InjOn γ (Ioo a b))
    {S : Set ℂ} (hmemS : ∀ t ∈ Ioo a b, P.eval (γ t) ∈ S)
    (θ : ℝ)
    (hfin_line : ∀ h₀ : ℝ, {x : ℝ | P.eval (linePt θ h₀ x) ∈ S}.Finite) :
    let f : ℝ → ℝ := fun t => (γ t * Complex.exp (-(θ : ℂ) * Complex.I)).im
    let f' : ℝ → ℝ := fun t => (γ' t * Complex.exp (-(θ : ℂ) * Complex.I)).im
    (∀ h : ℝ, {t ∈ Ioo a b | f t = h}.Finite) ∧
    Integrable (fun h : ℝ => (({t ∈ Ioo a b | f t = h}).ncard : ℝ)) ∧
    ∫ h : ℝ, (({t ∈ Ioo a b | f t = h}).ncard : ℝ) = ∫ t in Ioo a b, |f' t| := by
  intro f f'
  have hf_cont : ContinuousOn f (Icc a b) := fun t ht =>
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t ((hderiv t ht).mul_const _)).continuousAt.continuousWithinAt
  have hf_deriv : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t := fun t ht =>
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t ((hderiv t ht).mul_const _)
  have hf'_cont : ContinuousOn f' (Icc a b) :=
    Complex.continuous_im.continuousOn.comp (hcont'.mul continuousOn_const) (mapsTo_univ _ _)
  have hfin_z : ({t ∈ Ioo a b | f' t = 0}).Finite := by
    by_contra hinf
    have hinf' : Set.Infinite {t ∈ Ioo a b | f' t = 0} := hinf
    obtain ⟨t₀, ht₀_icc, ht₀_acc⟩ :=
      hinf'.exists_accPt_of_subset_isCompact isCompact_Icc (fun _ hr => Ioo_subset_Icc_self hr.1)
    rw [accPt_iff_frequently_nhdsNE] at ht₀_acc
    have hfreq : ∃ᶠ t in 𝓝[≠] t₀, f' t = 0 := ht₀_acc.mono fun _ hr => hr.2
    have hU_an : AnalyticOnNhd ℝ f' (Ioo (a - δ) (b + δ)) := by
      intro t ht
      have h1 : AnalyticAt ℝ (fun s => γ' s * Complex.exp (-(θ : ℂ) * Complex.I)) t :=
        (han' t ht).mul analyticAt_const
      exact (Complex.imCLM.analyticAt _).comp h1
    have ht₀_U : t₀ ∈ Ioo (a - δ) (b + δ) := ⟨by linarith [ht₀_icc.1], by linarith [ht₀_icc.2]⟩
    have heq0 := hU_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_Ioo ht₀_U hfreq
    have hconst_im : ∀ t ∈ Ioo a b, f t = f ((a + b) / 2) := by
      intro t ht
      have hmid : (a + b) / 2 ∈ Icc a b := ⟨by linarith, by linarith⟩
      have h0 : ∀ s ∈ Icc a b, deriv f s = 0 := by
        intro s hs
        rw [(hf_deriv s hs).deriv]
        exact heq0 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hnorm := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
        (fun s hs => (hf_deriv s hs).differentiableAt)
        (fun s hs => by rw [h0 s hs, norm_zero]) hmid (Ioo_subset_Icc_self ht)
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
      exact hnorm
    let h₀ := f ((a + b) / 2)
    let x_fn : ℝ → ℝ := fun t => (γ t * Complex.exp (-(θ : ℂ) * Complex.I)).re
    have hline_eq : ∀ t ∈ Ioo a b, linePt θ h₀ (x_fn t) = γ t := by
      intro t ht
      have hrot : (x_fn t : ℂ) + (h₀ : ℂ) * Complex.I = γ t * Complex.exp (-(θ : ℂ) * Complex.I) := by
        apply Complex.ext
        · simp [x_fn]
        · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
            Complex.I_re, mul_one, mul_zero, zero_add, add_zero]
          dsimp only [h₀, f]; exact (hconst_im t ht).symm
      dsimp [linePt]
      rw [hrot, mul_left_comm, ← Complex.exp_add]
      simp
    have hmem_fin : ∀ t ∈ Ioo a b, x_fn t ∈ {x : ℝ | P.eval (linePt θ h₀ x) ∈ S} := by
      intro t ht
      rw [mem_setOf_eq, hline_eq t ht]
      exact hmemS t ht
    have hx_inj : InjOn x_fn (Ioo a b) := by
      intro t₁ ht₁ t₂ ht₂ heq
      apply hinj ht₁ ht₂
      rw [← hline_eq t₁ ht₁, ← hline_eq t₂ ht₂, heq]
    have hinf_img : (x_fn '' Ioo a b).Infinite := (Set.Ioo_infinite hab).image hx_inj
    exact hinf_img ((hfin_line h₀).subset (by rintro _ ⟨t, ht, rfl⟩; exact hmem_fin t ht))
  obtain ⟨hint, heq, hfin_f⟩ :=
    integral_ncard_finite_zeros_Ioo hab.le hf_cont (fun t ht => hf_deriv t (Ioo_subset_Icc_self ht))
      hf'_cont hfin_z
  exact ⟨hfin_f, hint, heq⟩

lemma single_arc_crofton_integrated {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hPm : P.Monic) (hPd : P.natDegree = n)
    {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    {γ γ' : ℝ → ℂ}
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Icc a b))
    (han' : AnalyticOnNhd ℝ γ' (Ioo (a - δ) (b + δ)))
    (hinj : InjOn γ (Ioo a b))
    {S : Set ℂ} (hmemS : ∀ t ∈ Ioo a b, P.eval (γ t) ∈ S)
    {U : Set ℝ} (hU : ∀ᵐ θ ∂(volume.restrict (Ioo (0 : ℝ) Real.pi)), θ ∈ U)
    (hfin_line : ∀ θ ∈ U, ∀ h₀ : ℝ, {x : ℝ | P.eval (linePt θ h₀ x) ∈ S}.Finite) :
    (1 / 2 : ℝ) * ∫ θ in Ioo (0 : ℝ) Real.pi,
      ∫ h : ℝ, (({t ∈ Ioo a b | (γ t * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard : ℝ) =
      ∫ t in a..b, ‖γ' t‖ := by
  have hinner_eq : ∀ θ ∈ U,
      ∫ h : ℝ, (({t ∈ Ioo a b | (γ t * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard : ℝ) =
        ∫ t in Ioo a b, |(γ' t * Complex.exp (-(θ : ℂ) * Complex.I)).im| :=
    fun θ hθ => (single_arc_crofton_set hn hPm hPd hab hδ hderiv hcont' han' hinj hmemS θ (hfin_line θ hθ)).2.2
  have hae : (fun θ : ℝ =>
      ∫ h : ℝ, (({t ∈ Ioo a b | (γ t * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard : ℝ))
      =ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)]
      fun θ => ∫ t in Ioo a b, |(γ' t * Complex.exp (-(θ : ℂ) * Complex.I)).im| := by
    filter_upwards [hU] with θ hθ
    exact hinner_eq θ hθ
  rw [integral_congr_ae hae]
  let F_prod : ℝ → ℝ → ℝ := fun θ t => |(γ' t * Complex.exp (-(θ : ℂ) * Complex.I)).im|
  have hF_cont : ContinuousOn (Function.uncurry F_prod) (Icc (0 : ℝ) Real.pi ×ˢ Icc a b) := by
    refine ContinuousOn.abs (Complex.continuous_im.continuousOn.comp ?_ (mapsTo_univ _ _))
    have h1 : ContinuousOn (fun p : ℝ × ℝ => γ' p.2) (Icc (0 : ℝ) Real.pi ×ˢ Icc a b) :=
      hcont'.comp continuousOn_snd fun p hp => hp.2
    have h2 : ContinuousOn (fun p : ℝ × ℝ => Complex.exp (-(p.1 : ℂ) * Complex.I)) (Icc (0 : ℝ) Real.pi ×ˢ Icc a b) :=
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_fst).neg.mul continuous_const)).continuousOn
    exact h1.mul h2
  have hF_int : IntegrableOn (Function.uncurry F_prod) (uIoc (0 : ℝ) Real.pi ×ˢ uIoc a b) := by
    rw [uIoc_of_le Real.pi_pos.le, uIoc_of_le hab.le]
    exact ((hF_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
  have hswap : ∫ θ in (0 : ℝ)..Real.pi, ∫ t in a..b, F_prod θ t =
      ∫ t in a..b, ∫ θ in (0 : ℝ)..Real.pi, F_prod θ t :=
    intervalIntegral_intervalIntegral_swap hF_int
  have hlhs_eq : ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ t in Ioo a b, F_prod θ t =
      ∫ θ in (0 : ℝ)..Real.pi, ∫ t in a..b, F_prod θ t := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
    rw [intervalIntegral.integral_of_le hab.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hrhs_eq : ∫ t in a..b, ∫ θ in (0 : ℝ)..Real.pi, F_prod θ t =
      2 * ∫ t in a..b, ‖γ' t‖ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact integral_abs_rot_im_Ioo (γ' t)
  rw [hlhs_eq, hswap, hrhs_eq]
  ring

lemma branch_hasDerivAt_and_analytic {Q : ℂ[X]} {lo hi : ℝ} {w f f' : ℝ → ℂ}
    (hw_cont : ContinuousOn w (Ioo lo hi))
    (hf_an : AnalyticOnNhd ℝ f (Ioo lo hi))
    (hf_der : ∀ t ∈ Ioo lo hi, HasDerivAt f (f' t) t)
    (heq : ∀ t ∈ Ioo lo hi, Q.eval (w t) = f t)
    (hdne : ∀ t ∈ Ioo lo hi, Q.derivative.eval (w t) ≠ 0) :
    (∀ t ∈ Ioo lo hi, HasDerivAt w (f' t / Q.derivative.eval (w t)) t) ∧
    AnalyticOnNhd ℝ (fun t => f' t / Q.derivative.eval (w t)) (Ioo lo hi) := by
  have hloc : ∀ t₀ ∈ Ioo lo hi, ∃ g_loc : ℂ → ℂ,
      AnalyticAt ℂ g_loc (f t₀) ∧
      ((fun t => g_loc (f t)) =ᶠ[𝓝 t₀] w) ∧
      HasDerivAt g_loc ((Q.derivative.eval (w t₀))⁻¹) (f t₀) := by
    intro t₀ ht₀
    have hcont_at : ContinuousAt w t₀ :=
      (hw_cont t₀ ht₀).continuousAt (isOpen_Ioo.mem_nhds ht₀)
    have ha_Q : AnalyticAt ℂ (fun z => Q.eval z) (w t₀) :=
      AnalyticOnNhd.eval_polynomial Q (w t₀) trivial
    have hder_ne : deriv (fun z => Q.eval z) (w t₀) ≠ 0 := by
      rw [Polynomial.deriv]; exact hdne t₀ ht₀
    let g_loc := ha_Q.hasStrictDerivAt.localInverse (fun z => Q.eval z)
      (deriv (fun z => Q.eval z) (w t₀)) (w t₀) hder_ne
    have hg_an : AnalyticAt ℂ g_loc (f t₀) := by
      have h1 := ha_Q.analyticAt_localInverse hder_ne
      rwa [heq t₀ ht₀] at h1
    have hg_der : HasDerivAt g_loc ((Q.derivative.eval (w t₀))⁻¹) (f t₀) := by
      have h1 := ha_Q.hasStrictDerivAt.to_localInverse hder_ne
      rw [heq t₀ ht₀] at h1
      exact h1.hasDerivAt.congr_deriv (by rw [Polynomial.deriv])
    have hev_eq : (fun t : ℝ => g_loc (f t)) =ᶠ[𝓝 t₀] w := by
      have hev_w : ∀ᶠ z in 𝓝 (w t₀), g_loc (Q.eval z) = z :=
        ha_Q.hasStrictDerivAt.eventually_left_inverse hder_ne
      have hev_t1 : ∀ᶠ t in 𝓝 t₀, g_loc (Q.eval (w t)) = w t := hcont_at.eventually hev_w
      have hev_t2 : ∀ᶠ t in 𝓝 t₀, t ∈ Ioo lo hi := isOpen_Ioo.mem_nhds ht₀
      filter_upwards [hev_t1, hev_t2] with t ht1 ht2
      rw [← ht1, heq t ht2]
    exact ⟨g_loc, hg_an, hev_eq, hg_der⟩
  refine ⟨fun t₀ ht₀ => ?_, fun t₀ ht₀ => ?_⟩
  · obtain ⟨g_loc, _, hev_eq, hg_der⟩ := hloc t₀ ht₀
    have hcomp := hg_der.comp t₀ (hf_der t₀ ht₀)
    refine (hcomp.congr_of_eventuallyEq hev_eq.symm).congr_deriv ?_
    rw [div_eq_mul_inv, mul_comm]
  · obtain ⟨g_loc, hg_an, hev_eq, _⟩ := hloc t₀ ht₀
    have hcomp_an : AnalyticAt ℝ (fun t => g_loc (f t)) t₀ :=
      (hg_an.restrictScalars (𝕜 := ℝ)).comp (hf_an t₀ ht₀)
    have hw_an : AnalyticAt ℝ w t₀ := hcomp_an.congr hev_eq
    have ha_Qd : AnalyticAt ℝ (fun z => Q.derivative.eval z) (w t₀) :=
      ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) Q.derivative) (w t₀) trivial).restrictScalars (𝕜 := ℝ)
    have hcomp_Qd : AnalyticAt ℝ (fun t => Q.derivative.eval (w t)) t₀ := ha_Qd.comp hw_an
    have hf'_an : AnalyticAt ℝ f' t₀ := by
      have hd := (hf_an t₀ ht₀).deriv
      have heq_f' : deriv f =ᶠ[𝓝 t₀] f' := by
        filter_upwards [isOpen_Ioo.mem_nhds ht₀] with t ht
        exact (hf_der t ht).deriv
      exact hd.congr heq_f'
    exact hf'_an.div hcomp_Qd (hdne t₀ ht₀)

lemma mobius_eval_injOn {β : ℂ} (hβ : ‖β‖ ≤ 3 / 10) :
    Set.InjOn (fun u : ℂ => u / (1 - β * u)) (closedBall (0 : ℂ) 3) := by
  intro u₁ hu₁ u₂ hu₂ heq
  rw [mem_closedBall_zero_iff] at hu₁ hu₂
  have h1 : 1 - β * u₁ ≠ 0 := norm_ne_zero_iff.mp (by linarith [(norm_mobius_eval_le_30 hβ hu₁).1])
  have h2 : 1 - β * u₂ ≠ 0 := norm_ne_zero_iff.mp (by linarith [(norm_mobius_eval_le_30 hβ hu₂).1])
  have hmul : u₁ * (1 - β * u₂) = u₂ * (1 - β * u₁) := (div_eq_div_iff h1 h2).mp heq
  linear_combination hmul

end CroftonExhaustionAndMain

section HausdorffHelpers

open MeasureTheory Metric Set Real Filter Topology
open scoped ENNReal NNReal

private lemma hausdorffMeasure_one_finite_eq_zero {s : Set ℂ} (hs : s.Finite) :
    (μH[1] : Measure ℂ) s = 0 := by
  have : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ one_pos
  exact hs.measure_zero _

private lemma hausdorffMeasure_one_image_le_of_norm_le {f : ℝ → ℂ} {s : Set ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ c * ‖x - y‖) :
    (μH[1] : Measure ℂ) (f '' s) ≤ ENNReal.ofReal c * volume s := by
  have hlip : LipschitzOnWith (Real.toNNReal c) f s := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    simpa [dist_eq_norm, Real.coe_toNNReal c hc] using hf x hx y hy
  have h := hlip.hausdorffMeasure_image_le zero_le_one
  rw [ENNReal.rpow_one, hausdorffMeasure_real] at h
  exact h

private lemma hausdorffMeasure_one_image_Icc_eq_integral {a b : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → ℂ} (hinj : InjOn γ (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t) (hc : ContinuousOn γ' (Icc a b)) :
    (μH[1] : Measure ℂ) (γ '' Icc a b) = ENNReal.ofReal (∫ t in a..b, ‖γ' t‖) := by
  let arc (x y : ℝ) := γ '' Icc x y
  let L (t : ℝ) := (μH[1] : Measure ℂ).real (arc a t)
  have cont : ContinuousOn γ (Icc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have upper {x y : ℝ} (sub : Icc x y ⊆ Icc a b) {C : ℝ} (hC : 0 ≤ C)
      (h : ∀ t ∈ Icc x y, ‖γ' t‖ ≤ C) :
      (μH[1] : Measure ℂ) (arc x y) ≤ ENNReal.ofReal C * ENNReal.ofReal (y - x) := by
    rw [← Real.volume_Icc]
    apply hausdorffMeasure_one_image_le_of_norm_le hC
    intro u hu v hv
    exact (convex_Icc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hd t (sub ht)).hasDerivWithinAt) h hv hu
  obtain ⟨u, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hc.norm
  have finite {x y : ℝ} (sub : Icc x y ⊆ Icc a b) : (μH[1] : Measure ℂ) (arc x y) ≠ ⊤ :=
    ne_top_of_le_ne_top (by finiteness) (upper sub (norm_nonneg _) (fun t ht => hmax (sub ht)))
  have inc {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
      L y - L x = (μH[1] : Measure ℂ).real (arc x y) := by
    have S := Icc_subset_Icc hx hy
    have A : Icc a x ⊆ Icc a b := Icc_subset_Icc_right (hxy.trans hy)
    have null : (μH[1] : Measure ℂ) (arc a x ∩ arc x y) = 0 := by
      apply measure_mono_null _ (hausdorffMeasure_one_finite_eq_zero (Set.finite_singleton (γ x)))
      rintro _ ⟨⟨v, hv, rfl⟩, w, hw, eqn⟩
      obtain rfl := hinj (S hw) (A hv) eqn
      rw [le_antisymm hv.2 hw.1]; rfl
    have add := measure_union_add_inter (μ := (μH[1] : Measure ℂ)) (arc a x)
      (isCompact_Icc.image_of_continuousOn (cont.mono S)).measurableSet
    rw [null, add_zero, show arc a x ∪ arc x y = arc a y by
      simp only [arc, ← image_union, Icc_union_Icc_eq_Icc hx hxy]] at add
    change (μH[1] : Measure ℂ) (arc a y) = (μH[1] : Measure ℂ) (arc a x) + (μH[1] : Measure ℂ) (arc x y) at add
    exact sub_eq_iff_eq_add'.mpr (by simp only [L, Measure.real, add, ENNReal.toReal_add (finite A) (finite S)])
  have ub {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) {C : ℝ} (hC : 0 ≤ C)
      (h : ∀ t ∈ Icc x y, ‖γ' t‖ ≤ C) : L y - L x ≤ C * (y - x) := by
    rw [inc hx hxy hy]
    simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)] using
      ENNReal.toReal_mono (by finiteness) (upper (Icc_subset_Icc hx hy) hC h)
  have LC : ContinuousOn L (Icc a b) := by
    apply LipschitzOnWith.continuousOn (K := ‖γ' u‖₊)
    apply LipschitzOnWith.of_le_add_mul
    intro x hx y hy
    change L x ≤ L y + ‖γ' u‖ * dist x y
    rcases le_total x y with h | h
    · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h)]
      have := inc hx.1 h hy.2
      rw [neg_sub]; linarith [show 0 ≤ (μH[1] : Measure ℂ).real (arc x y) from MeasureTheory.measureReal_nonneg,
        mul_nonneg (norm_nonneg (γ' u)) (sub_nonneg.mpr h)]
    · have H := ub hy.1 h hx.2 (norm_nonneg _) (fun t ht => hmax (Icc_subset_Icc hy.1 hx.2 ht))
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]; linarith
  have right (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivWithinAt L ‖γ' x‖ (Ioi x) x := by
    rw [hasDerivWithinAt_iff_tendsto_slope' (s := Ioi x) (lt_irrefl x)]
    have S := Ioo_subset_Icc_self hx
    have chord := ((hasDerivWithinAt_iff_tendsto_slope' (s := Ioi x) (lt_irrefl x)).mp
      ((hd x S).hasDerivWithinAt (s := Ioi x))).norm
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have localBound := ((hc.norm.continuousAt (Icc_mem_nhds hx.1 hx.2)).eventually_lt_const
      (lt_add_of_pos_right _ (half_pos hε)))
    obtain ⟨δ, hδ, B⟩ := Metric.mem_nhds_iff.mp localBound
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx.2),
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hδ), Metric.tendsto_nhds.mp chord ε hε]
      with y (hxy : x < y) (hy : y < b) hball hch
    have pos := sub_pos.mpr hxy
    have UP := ub hx.1.le hxy.le hy.le (by positivity : 0 ≤ ‖γ' x‖ + ε / 2) (fun t ht => B (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg pos.le] at hball; linarith [ht.2]) |>.le)
    have im := intermediate_value_Icc hxy.le
      ((LipschitzWith.dist_left (γ x)).continuous.comp_continuousOn (cont.mono (Icc_subset_Icc hx.1.le hy.le)))
    change Icc (dist (γ x) (γ x)) (dist (γ y) (γ x)) ⊆ ((fun z => dist z (γ x)) ∘ γ) '' Icc x y at im
    rw [dist_self, Set.image_comp] at im
    have lower : ENNReal.ofReal (dist (γ y) (γ x)) ≤ (μH[1] : Measure ℂ) (arc x y) := by
      have H := measure_mono (μ := volume) im
      rw [Real.volume_Icc, sub_zero, ← hausdorffMeasure_real] at H
      apply H.trans
      simpa only [ENNReal.coe_one, ENNReal.rpow_one, one_mul] using
        (LipschitzWith.dist_left (γ x)).hausdorffMeasure_image_le (d := 1) zero_le_one (arc x y)
    have lo := ENNReal.toReal_mono (finite (Icc_subset_Icc hx.1.le hy.le)) lower
    rw [ENNReal.toReal_ofReal dist_nonneg] at lo
    change _ ≤ (μH[1] : Measure ℂ).real (arc x y) at lo
    rw [← inc hx.1.le hxy.le hy.le, dist_eq_norm] at lo
    rw [slope_def_module, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos pos, Real.dist_eq, abs_lt] at hch
    rw [slope_def_field, Real.dist_eq, abs_lt]
    constructor
    · have h := mul_le_mul_of_nonneg_left lo (inv_nonneg.mpr pos.le)
      rw [div_eq_mul_inv]; linarith [hch.1]
    · linarith [(div_le_iff₀ pos).mpr UP]
  have eqn := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab LC right
    (hc.norm.intervalIntegrable_of_Icc hab)
  have zero : L a = 0 := by
    simp [L, arc, Measure.real, hausdorffMeasure_one_finite_eq_zero (Set.finite_singleton (γ a))]
  rw [eqn, zero, sub_zero]
  exact (ENNReal.ofReal_toReal (finite Subset.rfl)).symm

end HausdorffHelpers

section MainProof

open Erdos114MobiusH2 CurvH3R1H2Helpers Lemma4Core

set_option maxHeartbeats 2400000 in
lemma prove_solution_aux :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro hH2 n hn τ F P hτ0 hτ_le hFm hFd hFc hFcv_raw hP0 hflow
  intro N_fn D_fn Ib_fn Mb_fn
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hFcv : ∀ x : ℂ, F.derivative.IsRoot x → ‖F.eval x‖ ≤ 1 := by
    intro x hx
    obtain ⟨him, hre⟩ := hFcv_raw x hx
    have hreal : F.eval x = ((F.eval x).re : ℂ) := Complex.ext rfl (by simpa using him)
    rw [hreal, Complex.norm_real, Real.norm_eq_abs]
    exact hre
  -- Step 1: Complex Möbius family `a(β)` on `ball 0 (11/20)`
  obtain ⟨R_coeff, hR_pos, a, y_raw, r_cv, hr_cv_mem, ha_diff, ha_crit,
      hy_raw0, hy_raw1, hy_raw_bd, hy_raw_ode⟩ :=
    ode_complex_hasDerivAt_param hn2 F hFm hFd hFc hFcv_raw
  have ha0 : a 0 = coeffsOf n F := by
    have h0mem : (0 : ℂ) ∈ closedBall (0 : ℂ) (11 / 20) := by rw [mem_closedBall_zero_iff, norm_zero]; norm_num
    have hderiv0 : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (y_raw 0) 0 (Icc 0 1) s := fun s hs => by
      simpa using hy_raw_ode 0 h0mem s hs
    have hnorm := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le (C := 0)
      (fun s hs => (hderiv0 s hs).hasFDerivWithinAt) (fun _ _ => by simp)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
    rw [← hy_raw1 0 h0mem, hnorm, hy_raw0 0 h0mem]
  have hpoly0 : polyOf (a 0) = F := by
    rw [ha0]; exact polyOf_coeffsOf hn2 hFm hFd hFc
  have hy_smul : ∀ β ∈ closedBall (0 : ℂ) (11 / 20), ∀ s ∈ Icc (0 : ℝ) 1,
      y_raw β s = a ((s : ℂ) * β) := by
    intro β hβ s hs
    exact y_raw_smul_eq_a hn2 R_coeff a y_raw
      (fun γ hγ => by rw [hy_raw0 γ hγ, hpoly0])
      hy_raw1 hy_raw_bd hy_raw_ode hβ hs
  have ha_bd3 : ∀ β ∈ closedBall (0 : ℂ) (3 / 10), ‖a β‖ ≤ R_coeff := by
    intro β hβ
    have hβ11 : β ∈ closedBall (0 : ℂ) (11 / 20) :=
      closedBall_subset_closedBall (by norm_num) hβ
    simpa [hy_raw1 β hβ11] using hy_raw_bd β hβ11 1 (right_mem_Icc.mpr zero_le_one)
  have ha_cont3 : ContinuousOn a (closedBall (0 : ℂ) (3 / 10)) :=
    ha_diff.continuousOn.mono (closedBall_subset_ball (by norm_num))
  have ha_lip3 : ∃ L_a : ℝ≥0, LipschitzOnWith L_a a (closedBall (0 : ℂ) (3 / 10)) := by
    have ha_cd : ContDiffOn ℂ 1 a (ball (0 : ℂ) (11 / 20)) := ha_diff.contDiffOn isOpen_ball
    have ha_cont_fd : ContinuousOn (fun β => fderiv ℝ a β) (closedBall (0 : ℂ) (3 / 10)) := by
      have hcd_r : ContDiffOn ℝ 1 a (ball (0 : ℂ) (11 / 20)) := ha_cd.restrict_scalars ℝ
      exact (hcd_r.continuousOn_fderivWithin isOpen_ball.uniqueDiffOn (by simp)).congr
        (fun β hβ => (fderivWithin_of_isOpen isOpen_ball hβ).symm) |>.mono (closedBall_subset_ball (by norm_num))
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (3 / 10)).exists_bound_of_continuousOn ha_cont_fd
    refine ⟨⟨max C 0, le_max_right _ _⟩,
      (convex_closedBall (0 : ℂ) (3 / 10)).lipschitzOnWith_of_nnnorm_fderiv_le
        (fun β hβ => ((ha_diff β (closedBall_subset_ball (by norm_num) hβ)).differentiableAt
          (isOpen_ball.mem_nhds (closedBall_subset_ball (by norm_num) hβ))).restrictScalars ℝ)
        (fun β hβ => ?_)⟩
    have h1 := hC β hβ
    change ‖fderiv ℝ a β‖ ≤ max C 0
    exact h1.trans (le_max_left _ _)
  have ha_ode3 : ∀ β ∈ closedBall (0 : ℂ) (3 / 10), ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t : ℝ => a ((t : ℂ) * β)) (β • remCoeffs (a ((s : ℂ) * β))) (Icc 0 1) s := by
    intro β hβ s hs
    have hβ11 : β ∈ closedBall (0 : ℂ) (11 / 20) := closedBall_subset_closedBall (by norm_num) hβ
    refine (hy_raw_ode β hβ11 s hs).congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun t ht =>
      (hy_smul β hβ11 t ht).symm) (hy_smul β hβ11 s hs).symm |>.congr_deriv ?_
    rw [hy_smul β hβ11 s hs]
  have hP1_eq : polyOf (a (Complex.I * (τ : ℂ))) = P 1 := by
    have hP_coeff : ∀ s ∈ Icc (0 : ℝ) 1, (P s).coeff (n - 1) = 0 := by
      have hderiv0 : ∀ s ∈ Icc (0 : ℝ) 1,
          HasFDerivWithinAt (fun t : ℝ => (P t).coeff (n - 1)) (0 : ℝ →L[ℝ] ℂ) (Icc 0 1) s := by
        intro s hs
        obtain ⟨hPm', hPd', hPd_flow⟩ := hflow s hs
        have hrem0 : ((P s) ^ 2 % derivative (P s)).coeff (n - 1) = 0 := by
          rw [Polynomial.mod_def, ← monicDeriv_eq_mul_inv_leadingCoeff hn2 hPm' hPd']
          have hmon := monic_monicDeriv hn2 hPm' hPd'
          have hdeg := natDegree_monicDeriv hn2 hPm' hPd'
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
    let α_P : ℝ → Fin (n - 1) → ℂ := fun s => coeffsOf n (P s)
    have hpoly_P : ∀ s ∈ Icc (0 : ℝ) 1, polyOf (α_P s) = P s := fun s hs =>
      polyOf_coeffsOf hn2 (hflow s hs).1 (hflow s hs).2.1 (hP_coeff s hs)
    have hα_P_ode : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt α_P ((Complex.I * (τ : ℂ)) • remCoeffs (α_P s)) (Icc 0 1) s := by
      intro s hs
      rw [hasDerivWithinAt_pi]
      intro k
      refine ((hflow s hs).2.2 k).congr_deriv ?_
      simp only [remCoeffs, hpoly_P s hs, Pi.smul_apply, smul_eq_mul]
    have hα_P_cont : ContinuousOn α_P (Icc 0 1) := fun s hs => (hα_P_ode s hs).continuousWithinAt
    obtain ⟨R_P, hR_P⟩ := isCompact_Icc.exists_bound_of_continuousOn hα_P_cont
    let B_P : ℝ := max R_coeff R_P
    have hτ_mem : Complex.I * (τ : ℂ) ∈ closedBall (0 : ℂ) (11 / 20) := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hτ0.le]
      linarith
    obtain ⟨K, hK⟩ := lipschitzOnWith_closedBall_of_contDiff
      (contDiff1_remCoeffs hn2) (0 : Fin (n - 1) → ℂ) B_P
    let K' : ℝ≥0 := K
    have hK' : LipschitzOnWith K' (fun x => (Complex.I * (τ : ℂ)) • remCoeffs (n := n) x) (closedBall (0 : Fin (n - 1) → ℂ) B_P) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul]
      have hτ1 : ‖Complex.I * (τ : ℂ)‖ ≤ 1 := (mem_closedBall_zero_iff.mp hτ_mem).trans (by norm_num)
      have hl := hK.dist_le_mul x hx y hy
      rw [dist_eq_norm, dist_eq_norm] at hl
      calc ‖Complex.I * (τ : ℂ)‖ * ‖remCoeffs x - remCoeffs y‖ ≤ 1 * ((K : ℝ) * ‖x - y‖) :=
            mul_le_mul hτ1 hl (norm_nonneg _) zero_le_one
        _ = (K' : ℝ) * ‖x - y‖ := one_mul _
    have hP_mem : ∀ s ∈ Icc (0 : ℝ) 1, α_P s ∈ closedBall (0 : Fin (n - 1) → ℂ) B_P := fun s hs => by
      rw [mem_closedBall_zero_iff]
      have h1 := hR_P s hs
      exact h1.trans (le_max_right _ _)
    have hy_mem : ∀ s ∈ Icc (0 : ℝ) 1, y_raw (Complex.I * (τ : ℂ)) s ∈ closedBall (0 : Fin (n - 1) → ℂ) B_P :=
      fun s hs => mem_closedBall_zero_iff.mpr ((hy_raw_bd _ hτ_mem s hs).trans (le_max_left _ _))
    have hdist := dist_le_of_trajectories_ODE_of_mem (v := fun _ x => (Complex.I * (τ : ℂ)) • remCoeffs (n := n) x)
      (s := fun _ => closedBall (0 : Fin (n - 1) → ℂ) B_P) (fun _ _ => hK')
      hα_P_cont (fun s hs => hasDerivWithinAt_Ici_of_Icc hs (hα_P_ode s (Ico_subset_Icc_self hs)))
      (fun s hs => hP_mem s (Ico_subset_Icc_self hs))
      (fun s hs => (hy_raw_ode _ hτ_mem s hs).continuousWithinAt)
      (fun s hs => hasDerivWithinAt_Ici_of_Icc hs (hy_raw_ode _ hτ_mem s (Ico_subset_Icc_self hs)))
      (fun s hs => hy_mem s (Ico_subset_Icc_self hs))
      (show dist (α_P 0) (y_raw (Complex.I * (τ : ℂ)) 0) ≤ 0 by
        have h0eq : α_P 0 = y_raw (Complex.I * (τ : ℂ)) 0 := by
          dsimp [α_P]; rw [hP0, hy_raw0 _ hτ_mem]
        rw [h0eq, dist_self])
    have heq1 := dist_le_zero.mp (by simpa only [zero_mul] using hdist 1 (right_mem_Icc.mpr zero_le_one))
    rw [hy_raw1 _ hτ_mem] at heq1
    rw [← heq1, hpoly_P 1 (right_mem_Icc.mpr zero_le_one)]
  -- Step 2: Flow `Φ β z` on `closedBall 0 (3/10) × {z | ‖F.eval z‖ ≤ 3}`
  let R_Φ : ℝ := max 1 ((n - 1 : ℝ) * R_coeff + 31)
  have hR_Φ_pos : 0 < R_Φ := by positivity
  have h_fwd_ex : ∀ β ∈ closedBall (0 : ℂ) (3 / 10), ∀ z : ℂ, ‖F.eval z‖ ≤ 3 →
      ∃ φ : ℝ → ℂ, φ 0 = z ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ‖φ s‖ ≤ R_Φ) ∧
        (∀ s ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt φ (β * (qPoly (a ((s : ℂ) * β))).eval (φ s)) (Icc 0 1) s) ∧
        (∀ s ∈ Icc (0 : ℝ) 1,
          (polyOf (a ((s : ℂ) * β))).eval (φ s) = F.eval z / (1 - (s : ℂ) * β * F.eval z)) := by
    intro β hβ z hz
    have h_in : ∀ s ∈ Icc (0 : ℝ) 1, (0 : ℝ) + 1 * s ∈ Icc (0 : ℝ) 1 := fun s hs => by simpa using hs
    have hz₀ : (polyOf (a ((0 : ℂ) * β))).eval z = F.eval z / (1 - (0 : ℂ) * β * F.eval z) := by
      simp [hpoly0]
    simpa [R_Φ] using q_flow_exists_signed hn2 R_coeff hR_pos a ha_cont3 ha_bd3 ha_ode3 hβ
      (by norm_num : |(1 : ℝ)| ≤ 1) h_in hz hz₀
  let Φ_path : ℂ → ℂ → ℝ → ℂ := fun β z => by
    classical
    exact if h : β ∈ closedBall (0 : ℂ) (3 / 10) ∧ ‖F.eval z‖ ≤ 3 then
      Classical.choose (h_fwd_ex β h.1 z h.2)
    else fun _ => z
  let Φ : ℂ → ℂ → ℂ := fun β z => Φ_path β z 1
  have hΦ_spec : ∀ β ∈ closedBall (0 : ℂ) (3 / 10), ∀ z : ℂ, ‖F.eval z‖ ≤ 3 →
      Φ_path β z 0 = z ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ‖Φ_path β z s‖ ≤ R_Φ) ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (Φ_path β z) (β * (qPoly (a ((s : ℂ) * β))).eval (Φ_path β z s)) (Icc 0 1) s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        (polyOf (a ((s : ℂ) * β))).eval (Φ_path β z s) = F.eval z / (1 - (s : ℂ) * β * F.eval z)) := by
    intro β hβ z hz
    have hmem : β ∈ closedBall (0 : ℂ) (3 / 10) ∧ ‖F.eval z‖ ≤ 3 := ⟨hβ, hz⟩
    dsimp only [Φ_path]; rw [dif_pos hmem]; exact Classical.choose_spec (h_fwd_ex β hβ z hz)
  have hΦ_eval : ∀ β ∈ closedBall (0 : ℂ) (3 / 10), ∀ z : ℂ, ‖F.eval z‖ ≤ 3 →
      (polyOf (a β)).eval (Φ β z) = F.eval z / (1 - β * F.eval z) := by
    intro β hβ z hz
    simpa [Φ] using (hΦ_spec β hβ z hz).2.2.2 1 (right_mem_Icc.mpr zero_le_one)
  have hΦ_bd : ∀ β ∈ closedBall (0 : ℂ) (3 / 10), ∀ z : ℂ, ‖F.eval z‖ ≤ 3 → ‖Φ β z‖ ≤ R_Φ :=
    fun β hβ z hz => (hΦ_spec β hβ z hz).2.1 1 (right_mem_Icc.mpr zero_le_one)
  obtain ⟨K_w, C_β, hC_β_nn, hK_w_lip, hvf_diff_β⟩ :=
    q_flow_lipschitz_data hn2 R_coeff a ha_cont3 ha_bd3 ha_lip3
  have hΦ_lip_z : ∀ β ∈ closedBall (0 : ℂ) (3 / 10), ∀ z₁ z₂ : ℂ,
      ‖F.eval z₁‖ ≤ 3 → ‖F.eval z₂‖ ≤ 3 →
      ‖Φ β z₁ - Φ β z₂‖ ≤ Real.exp (K_w : ℝ) * ‖z₁ - z₂‖ := by
    intro β hβ z₁ z₂ hz₁ hz₂
    obtain ⟨h0₁, hbd₁, hode₁, _⟩ := hΦ_spec β hβ z₁ hz₁
    obtain ⟨h0₂, hbd₂, hode₂, _⟩ := hΦ_spec β hβ z₂ hz₂
    have hdist := dist_le_of_trajectories_ODE_of_mem
      (v := fun s w => β * (qPoly (a ((s : ℂ) * β))).eval w)
      (s := fun _ => closedBall (0 : ℂ) R_Φ)
      (fun s hs => hK_w_lip β hβ s ⟨hs.1, hs.2.le⟩)
      (fun s hs => (hode₁ s hs).continuousWithinAt)
      (fun s hs => hasDerivWithinAt_Ici_of_Icc hs (hode₁ s (Ico_subset_Icc_self hs)))
      (fun s hs => mem_closedBall_zero_iff.mpr (hbd₁ s (Ico_subset_Icc_self hs)))
      (fun s hs => (hode₂ s hs).continuousWithinAt)
      (fun s hs => hasDerivWithinAt_Ici_of_Icc hs (hode₂ s (Ico_subset_Icc_self hs)))
      (fun s hs => mem_closedBall_zero_iff.mpr (hbd₂ s (Ico_subset_Icc_self hs)))
      (show dist (Φ_path β z₁ 0) (Φ_path β z₂ 0) ≤ dist z₁ z₂ by simp only [h0₁, h0₂, le_rfl])
    have h1 := hdist 1 (right_mem_Icc.mpr zero_le_one)
    rw [dist_eq_norm, dist_eq_norm, sub_zero] at h1
    simpa only [mul_one, mul_comm] using h1
  have hΦ_lip_β : ∀ β₁ ∈ closedBall (0 : ℂ) (3 / 10), ∀ β₂ ∈ closedBall (0 : ℂ) (3 / 10),
      ∀ z : ℂ, ‖F.eval z‖ ≤ 3 →
      ‖Φ β₁ z - Φ β₂ z‖ ≤ (gronwallBound 0 (K_w : ℝ) C_β 1) * ‖β₁ - β₂‖ := by
    intro β₁ hβ₁ β₂ hβ₂ z hz
    obtain ⟨h0₁, hbd₁, hode₁, _⟩ := hΦ_spec β₁ hβ₁ z hz
    obtain ⟨h0₂, hbd₂, hode₂, _⟩ := hΦ_spec β₂ hβ₂ z hz
    have hdist := dist_le_of_approx_trajectories_ODE_of_mem
      (v := fun s w => β₁ * (qPoly (a ((s : ℂ) * β₁))).eval w)
      (s := fun _ => closedBall (0 : ℂ) R_Φ)
      (fun s hs => hK_w_lip β₁ hβ₁ s ⟨hs.1, hs.2.le⟩)
      (fun s hs => (hode₁ s hs).continuousWithinAt)
      (fun s hs => hasDerivWithinAt_Ici_of_Icc hs (hode₁ s (Ico_subset_Icc_self hs)))
      (show ∀ s ∈ Ico (0 : ℝ) 1,
        dist (β₁ * (qPoly (a ((s : ℂ) * β₁))).eval (Φ_path β₁ z s))
             (β₁ * (qPoly (a ((s : ℂ) * β₁))).eval (Φ_path β₁ z s)) ≤ (0 : ℝ)
        from fun _ _ => by rw [dist_self])
      (fun s hs => mem_closedBall_zero_iff.mpr (hbd₁ s (Ico_subset_Icc_self hs)))
      (fun s hs => (hode₂ s hs).continuousWithinAt)
      (fun s hs => hasDerivWithinAt_Ici_of_Icc hs (hode₂ s (Ico_subset_Icc_self hs)))
      (fun s hs => by
        rw [dist_eq_norm]
        exact (norm_sub_rev _ _).trans_le (hvf_diff_β β₁ hβ₁ β₂ hβ₂ s (Ico_subset_Icc_self hs)
          (Φ_path β₂ z s) (mem_closedBall_zero_iff.mpr (hbd₂ s (Ico_subset_Icc_self hs)))))
      (fun s hs => mem_closedBall_zero_iff.mpr (hbd₂ s (Ico_subset_Icc_self hs)))
      (show dist (Φ_path β₁ z 0) (Φ_path β₂ z 0) ≤ 0 by simp only [h0₁, h0₂, dist_self, le_rfl])
    have h1 := hdist 1 (right_mem_Icc.mpr zero_le_one)
    have hgb : gronwallBound 0 (K_w : ℝ) (C_β * ‖β₁ - β₂‖) 1 =
        gronwallBound 0 (K_w : ℝ) C_β 1 * ‖β₁ - β₂‖ := by
      unfold gronwallBound
      split_ifs <;> ring
    rw [dist_eq_norm, sub_zero, zero_add, hgb] at h1
    exact h1
  have hΦ_injOn : ∀ β ∈ closedBall (0 : ℂ) (3 / 10),
      Set.InjOn (Φ β) {z : ℂ | ‖F.eval z‖ ≤ 3} := by
    intro β hβ z₁ hz₁ z₂ hz₂ heq
    obtain ⟨h0₁, hbd₁, hode₁, _⟩ := hΦ_spec β hβ z₁ hz₁
    obtain ⟨h0₂, hbd₂, hode₂, _⟩ := hΦ_spec β hβ z₂ hz₂
    let K_bwd : ℝ≥0 := K_w
    have hLip_bwd : ∀ s ∈ Icc (0 : ℝ) 1,
        LipschitzOnWith K_bwd (fun w : ℂ => -(β * (qPoly (a (((1 - s : ℝ) : ℂ) * β))).eval w))
          (closedBall (0 : ℂ) R_Φ) := by
      intro s hs
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      have hd := (hK_w_lip β hβ (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).dist_le_mul x hx y hy
      rw [dist_eq_norm, dist_eq_norm] at hd ⊢
      rwa [show -(β * (qPoly (a (((1 - s : ℝ) : ℂ) * β))).eval x) - -(β * (qPoly (a (((1 - s : ℝ) : ℂ) * β))).eval y) =
          β * (qPoly (a (((1 - s : ℝ) : ℂ) * β))).eval y - β * (qPoly (a (((1 - s : ℝ) : ℂ) * β))).eval x by ring,
        norm_sub_rev]
    let u₁ : ℝ → ℂ := fun s => Φ_path β z₁ (1 - s)
    let u₂ : ℝ → ℂ := fun s => Φ_path β z₂ (1 - s)
    have hrev_ode : ∀ (z : ℂ) (hz : ‖F.eval z‖ ≤ 3), ∀ s ∈ Ico (0 : ℝ) 1,
        HasDerivWithinAt (fun r => Φ_path β z (1 - r))
          (-(β * (qPoly (a (((1 - s : ℝ) : ℂ) * β))).eval (Φ_path β z (1 - s)))) (Ici s) s := by
      intro z hz s hs
      have hsub : HasDerivWithinAt (fun r : ℝ => 1 - r) (-1 : ℝ) (Ici s) s :=
        (hasDerivWithinAt_id s (Ici s)).const_sub 1
      have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝[Iic (1 - s)] (1 - s) := by
        refine mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, mem_Ioi.mpr (by linarith [hs.2]), ?_⟩
        rintro t ⟨ht1, ht2⟩; exact ⟨(mem_Ioi.mp ht1).le, by linarith [hs.1, mem_Iic.mp ht2]⟩
      have hΦs := ((hΦ_spec β hβ z hz).2.2.1 (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).mono_of_mem_nhdsWithin hnhds
      have hcomp := hΦs.scomp s hsub fun r hr => show 1 - r ∈ Iic (1 - s) by
        rw [mem_Iic]; rw [mem_Ici] at hr; linarith
      simpa only [neg_smul, one_smul, Function.comp_def] using hcomp
    have hdist := dist_le_of_trajectories_ODE_of_mem
      (v := fun s w => -(β * (qPoly (a (((1 - s : ℝ) : ℂ) * β))).eval w))
      (s := fun _ => closedBall (0 : ℂ) R_Φ)
      (fun s hs => hLip_bwd s ⟨hs.1, hs.2.le⟩)
      (ContinuousOn.comp (fun r hr => ((hΦ_spec β hβ z₁ hz₁).2.2.1 r hr).continuousWithinAt)
        (by fun_prop : ContinuousOn (fun r : ℝ => 1 - r) (Icc 0 1)) fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩)
      (hrev_ode z₁ hz₁)
      (fun s hs => mem_closedBall_zero_iff.mpr ((hΦ_spec β hβ z₁ hz₁).2.1 (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩))
      (ContinuousOn.comp (fun r hr => ((hΦ_spec β hβ z₂ hz₂).2.2.1 r hr).continuousWithinAt)
        (by fun_prop : ContinuousOn (fun r : ℝ => 1 - r) (Icc 0 1)) fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩)
      (hrev_ode z₂ hz₂)
      (fun s hs => mem_closedBall_zero_iff.mpr ((hΦ_spec β hβ z₂ hz₂).2.1 (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩))
      (show dist (u₁ 0) (u₂ 0) ≤ 0 by
        dsimp [u₁, u₂]; rw [sub_zero]
        change dist (Φ β z₁) (Φ β z₂) ≤ 0
        rw [heq, dist_self])
    have hd0 := dist_le_zero.mp (by simpa only [zero_mul] using hdist 1 (right_mem_Icc.mpr zero_le_one))
    simpa [u₁, u₂, sub_self, h0₁, h0₂] using hd0
  have hΦ_surj : ∀ β ∈ closedBall (0 : ℂ) (3 / 10), ∀ u ∈ closedBall (0 : ℂ) 3,
      ∀ w : ℂ, (polyOf (a β)).eval w = u / (1 - β * u) →
      ∃ z : ℂ, ‖F.eval z‖ ≤ 3 ∧ Φ β z = w ∧ F.eval z = u := by
    intro β hβ u hu w hwev
    rw [mem_closedBall_zero_iff] at hu
    have h_in : ∀ s ∈ Icc (0 : ℝ) 1, (1 : ℝ) + (-1 : ℝ) * s ∈ Icc (0 : ℝ) 1 := fun s hs =>
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hw0 : (polyOf (a (((1 : ℝ) : ℂ) * β))).eval w = u / (1 - ((1 : ℝ) : ℂ) * β * u) := by
      simpa using hwev
    obtain ⟨ψ, hψ0, hψ_bd, hψ_ode, hψ_ev⟩ := q_flow_exists_signed hn2 R_coeff hR_pos a
      ha_cont3 ha_bd3 ha_ode3 hβ (by norm_num : |(-1 : ℝ)| ≤ 1) h_in hu hw0
    let z := ψ 1
    have hz_eval : F.eval z = u := by
      have h1 := hψ_ev 1 (right_mem_Icc.mpr zero_le_one)
      simp only [z, add_neg_cancel, mul_neg, mul_one, Complex.ofReal_zero, zero_mul, sub_zero,
        div_one, hpoly0] at h1
      exact h1
    have hz_bd : ‖F.eval z‖ ≤ 3 := by rw [hz_eval]; exact hu
    have hψ_rev_eq : ∀ s ∈ Icc (0 : ℝ) 1, ψ (1 - s) = Φ_path β z s := by
      let u₁ : ℝ → ℂ := fun s => ψ (1 - s)
      have hu₁_cont : ContinuousOn u₁ (Icc 0 1) :=
        ContinuousOn.comp (fun s hs => (hψ_ode s hs).continuousWithinAt) (by fun_prop : ContinuousOn (fun r : ℝ => 1 - r) (Icc 0 1))
          fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hu₁_ode : ∀ s ∈ Ico (0 : ℝ) 1,
          HasDerivWithinAt u₁ (β * (qPoly (a ((s : ℂ) * β))).eval (u₁ s)) (Ici s) s := by
        intro s hs
        have hsub : HasDerivWithinAt (fun r : ℝ => 1 - r) (-1 : ℝ) (Ici s) s :=
          (hasDerivWithinAt_id s (Ici s)).const_sub 1
        have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝[Iic (1 - s)] (1 - s) := by
          refine mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, mem_Ioi.mpr (by linarith [hs.2]), ?_⟩
          rintro t ⟨ht1, ht2⟩; exact ⟨(mem_Ioi.mp ht1).le, by linarith [hs.1, mem_Iic.mp ht2]⟩
        have h1 := (hψ_ode (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).mono_of_mem_nhdsWithin hnhds
        have hcomp := h1.scomp s hsub fun r hr => show 1 - r ∈ Iic (1 - s) by
          rw [mem_Iic]; rw [mem_Ici] at hr; linarith
        refine hcomp.congr_deriv ?_
        have harg : ((1 + -1 * (1 - s) : ℝ) : ℂ) * β = (s : ℂ) * β := by push_cast; ring
        rw [harg]
        change (-1 : ℝ) • (((-1 : ℝ) : ℂ) * β * (qPoly (a ((s : ℂ) * β))).eval (u₁ s)) = _
        rw [Complex.real_smul]
        push_cast; ring
      obtain ⟨h0₂, hbd₂, hode₂, _⟩ := hΦ_spec β hβ z hz_bd
      have hdist := dist_le_of_trajectories_ODE_of_mem
        (v := fun s x => β * (qPoly (a ((s : ℂ) * β))).eval x)
        (s := fun _ => closedBall (0 : ℂ) R_Φ)
        (fun s hs => hK_w_lip β hβ s ⟨hs.1, hs.2.le⟩)
        hu₁_cont hu₁_ode (fun s hs => mem_closedBall_zero_iff.mpr (hψ_bd (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩))
        (fun s hs => (hode₂ s hs).continuousWithinAt)
        (fun s hs => hasDerivWithinAt_Ici_of_Icc hs (hode₂ s (Ico_subset_Icc_self hs)))
        (fun s hs => mem_closedBall_zero_iff.mpr (hbd₂ s (Ico_subset_Icc_self hs)))
        (show dist (u₁ 0) (Φ_path β z 0) ≤ 0 by simp [u₁, z, h0₂])
      intro s hs
      exact dist_le_zero.mp (by simpa only [zero_mul] using hdist s hs)
    have hΦz : Φ β z = w := by
      have h1 := (hψ_rev_eq 1 (right_mem_Icc.mpr zero_le_one)).symm
      simpa [Φ, sub_self, hψ0] using h1
    exact ⟨z, hz_bd, hΦz, hz_eval⟩
  have hΦ_deriv_ne0 : ∀ β ∈ closedBall (0 : ℂ) (3 / 10), ∀ z : ℂ, ‖F.eval z‖ ≤ 3 →
      (∀ c : ℂ, F.derivative.IsRoot c → F.eval z ≠ F.eval c) →
      (polyOf (a β)).derivative.eval (Φ β z) ≠ 0 := by
    intro β hβ z hz hreg hroot
    have hβ11 : ‖β‖ ≤ 11 / 20 := (mem_closedBall_zero_iff.mp hβ).trans (by norm_num)
    have hm : (polyOf (a β)).Monic := monic_polyOf hn2 (a β)
    have hd : (polyOf (a β)).natDegree = n := natDegree_polyOf hn2 (a β)
    have hcrit_eval := ha_crit β (mem_closedBall_zero_iff.mpr hβ11)
    have hcp_root : (critPoly (a β)).eval ((polyOf (a β)).eval (Φ β z)) = 0 := by
      let m_d := monicDeriv n (polyOf (a β))
      have hm_mon : m_d.Monic := monic_monicDeriv hn2 hm hd
      have hm_deg : m_d.natDegree = n - 1 := natDegree_monicDeriv hn2 hm hd
      obtain ⟨r_roots, hr_prod⟩ := exists_roots_prod_of_monic hm_mon hm_deg
      have hcp_eq := critPolyOfPoly_eq_prod hn2 hm hd hr_prod
      change (critPolyOfPoly n (polyOf (a β))).eval _ = 0
      rw [hcp_eq, Polynomial.eval_prod]
      have hmd_root : m_d.eval (Φ β z) = 0 := by
        simp [m_d, monicDeriv, hroot]
      rw [hr_prod, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hmd_root
      obtain ⟨j, _, hj⟩ := hmd_root
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp [hj]
    rw [hcrit_eval, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hcp_root
    obtain ⟨j, _, hj⟩ := hcp_root
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero, hΦ_eval β hβ z hz] at hj
    have hr_cb : (r_cv j : ℂ) ∈ closedBall (0 : ℂ) 3 := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_le.mpr (hr_cv_mem j)).trans (by norm_num)
    have hz_cb : F.eval z ∈ closedBall (0 : ℂ) 3 := mem_closedBall_zero_iff.mpr hz
    have hinj := mobius_eval_injOn (mem_closedBall_zero_iff.mp hβ) hz_cb hr_cb (by simpa [mobiusValC] using hj)
    have h0_eval := ha_crit 0 (by rw [mem_closedBall_zero_iff, norm_zero]; norm_num)
    have hcp0_eq : critPoly (a 0) = ∏ j : Fin (n - 1), (X - C (r_cv j : ℂ)) := by
      simpa [mobiusValC] using h0_eval
    have hroot0 : (critPoly (a 0)).eval (F.eval z) = 0 := by
      rw [hcp0_eq, hinj, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    have hm0 := monic_monicDeriv hn2 hFm hFd
    have hd0 := natDegree_monicDeriv hn2 hFm hFd
    obtain ⟨c0, hc0⟩ := exists_roots_prod_of_monic hm0 hd0
    have hcp0_prod := critPolyOfPoly_eq_prod hn2 hFm hFd hc0
    have hcp0_same : critPoly (a 0) = critPolyOfPoly n F := by
      change critPolyOfPoly n (polyOf (a 0)) = _; rw [hpoly0]
    rw [hcp0_same, hcp0_prod, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hroot0
    obtain ⟨k, _, hk⟩ := hroot0
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hk
    have hc_root : F.derivative.IsRoot (c0 k) := by
      have h1 : (monicDeriv n F).eval (c0 k) = 0 := by
        rw [hc0, Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
      rw [monicDeriv, Polynomial.eval_mul, Polynomial.eval_C] at h1
      exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
    exact hreg (c0 k) hc_root hk
  have hΦ_diffOn : ∀ z : ℂ, ‖F.eval z‖ ≤ 3 →
      (∀ c : ℂ, F.derivative.IsRoot c → F.eval z ≠ F.eval c) →
      DifferentiableOn ℂ (fun β => Φ β z) (ball (0 : ℂ) (3 / 10)) := by
    intro z hz hreg β₀ hβ₀
    have hβ₀_cb : β₀ ∈ closedBall (0 : ℂ) (3 / 10) := ball_subset_closedBall hβ₀
    have hβ₀_11 : β₀ ∈ ball (0 : ℂ) (11 / 20) := by
      rw [mem_ball, dist_zero_right] at hβ₀ ⊢; linarith
    let u := F.eval z
    let y₀ := Φ β₀ z
    let D₀ := (polyOf (a β₀)).derivative.eval y₀
    have hD₀ : D₀ ≠ 0 := hΦ_deriv_ne0 β₀ hβ₀_cb z hz hreg
    have hD₀_pos : 0 < ‖D₀‖ := norm_pos_iff.mpr hD₀
    have hden₀ : 1 - β₀ * u ≠ 0 :=
      norm_ne_zero_iff.mp (by linarith [(norm_mobius_eval_le_30 (mem_closedBall_zero_iff.mp hβ₀_cb) hz).1])
    have hm_at : HasDerivAt (fun β : ℂ => u / (1 - β * u)) (u ^ 2 / (1 - β₀ * u) ^ 2) β₀ := by
      have hlin : HasDerivAt (fun β : ℂ => 1 - β * u) (-u) β₀ :=
        ((hasDerivAt_const β₀ (1 : ℂ)).sub ((hasDerivAt_id β₀).mul_const u)).congr_deriv (by ring)
      refine ((hasDerivAt_const β₀ u).div hlin hden₀).congr_deriv ?_
      ring
    have ha_at : HasDerivAt a (deriv a β₀) β₀ :=
      ((ha_diff β₀ hβ₀_11).differentiableAt (isOpen_ball.mem_nhds hβ₀_11)).hasDerivAt
    have hP₀_at : HasDerivAt (fun w : ℂ => (polyOf (a β₀)).eval w) D₀ y₀ := by
      simpa [D₀] using (polyOf (a β₀)).hasDerivAt y₀
    let L_num : ℂ := u ^ 2 / (1 - β₀ * u) ^ 2 - ∑ k : Fin (n - 1), deriv a β₀ k * y₀ ^ (k : ℕ)
    let L : ℂ := L_num / D₀
    have hhas : HasDerivAt (fun β => Φ β z) L β₀ := by
      rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro ε hε
      let C_lip : ℝ := gronwallBound 0 (K_w : ℝ) C_β 1
      have hC_lip_nn : 0 ≤ C_lip := by
        dsimp [C_lip]
        by_cases hKw0 : (K_w : ℝ) = 0
        · simp only [gronwallBound_K0, hKw0, zero_add]; positivity
        · simp only [gronwallBound_of_K_ne_0 hKw0, zero_mul, zero_add, sub_zero]
          have hexp : 0 ≤ Real.exp ((K_w : ℝ) * 1) - 1 :=
            sub_nonneg.mpr (Real.one_le_exp (by positivity))
          exact mul_nonneg (div_nonneg (by positivity : 0 ≤ C_β) K_w.coe_nonneg) hexp
      have hoP : ∀ᶠ y in 𝓝 y₀, ‖(polyOf (a β₀)).eval y - (polyOf (a β₀)).eval y₀ - (y - y₀) * D₀‖ ≤
          (ε * ‖D₀‖ / (4 * max C_lip 1)) * ‖y - y₀‖ := by
        have ho := (hasDerivAt_iff_isLittleO.mp hP₀_at)
        rw [Asymptotics.isLittleO_iff] at ho
        exact ho (by positivity)
      have hcont_Φ : ContinuousAt (fun β => Φ β z) β₀ := by
        rw [Metric.continuousAt_iff]
        intro η hη
        refine ⟨min ((3 / 10 - ‖β₀‖) / 2) (η / (2 * max C_lip 1)),
          lt_min (by rw [mem_ball, dist_zero_right] at hβ₀; linarith) (by positivity), fun {β} hβ => ?_⟩
        rw [mem_ball, dist_zero_right] at hβ₀
        rw [dist_eq_norm] at hβ
        have hβ_cb : β ∈ closedBall (0 : ℂ) (3 / 10) := by
          rw [mem_closedBall_zero_iff]
          have htri : ‖β‖ ≤ ‖β - β₀‖ + ‖β₀‖ := by simpa using norm_add_le (β - β₀) β₀
          linarith [hβ.trans_le (min_le_left _ _)]
        have hlb := hΦ_lip_β β hβ_cb β₀ hβ₀_cb z hz
        rw [dist_eq_norm]
        calc ‖Φ β z - Φ β₀ z‖ ≤ C_lip * ‖β - β₀‖ := hlb
          _ ≤ max C_lip 1 * (η / (2 * max C_lip 1)) :=
              mul_le_mul (le_max_left _ _) (hβ.le.trans (min_le_right _ _)) (norm_nonneg _) (by positivity)
          _ < η := by
              have hm : 0 < max C_lip 1 := by positivity
              calc max C_lip 1 * (η / (2 * max C_lip 1)) = η / 2 := by field_simp [hm.ne']
                _ < η := by linarith
      have ho₁ := hcont_Φ.eventually hoP
      have hoM := (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hm_at))
        (show 0 < ε * ‖D₀‖ / 4 by positivity)
      have hRΦ_pow : ∀ k : Fin (n - 1), ∀ β ∈ closedBall (0 : ℂ) (3 / 10),
          ‖Φ β z‖ ^ (k : ℕ) ≤ (max R_Φ 1) ^ n := by
        intro k β hβ
        exact (pow_le_pow_left₀ (norm_nonneg _) ((hΦ_bd β hβ z hz).trans (le_max_left _ _)) _).trans
          (pow_le_pow_right₀ (le_max_right _ _) (by omega : (k : ℕ) ≤ n))
      let M_pow : ℝ := (max R_Φ 1) ^ n
      have hM_pow_pos : 0 < M_pow := by positivity
      have hoA : ∀ k : Fin (n - 1), ∀ᶠ β in 𝓝 β₀,
          ‖a β k - a β₀ k - (β - β₀) * deriv a β₀ k‖ ≤
            (ε * ‖D₀‖ / (4 * ((n : ℝ) * M_pow))) * ‖β - β₀‖ := by
        intro k
        have hak := (hasDerivAt_pi.mp ha_at) k
        exact (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hak)) (by positivity)
      have hoA_all : ∀ᶠ β in 𝓝 β₀, ∀ k : Fin (n - 1),
          ‖a β k - a β₀ k - (β - β₀) * deriv a β₀ k‖ ≤
            (ε * ‖D₀‖ / (4 * ((n : ℝ) * M_pow))) * ‖β - β₀‖ :=
        Filter.eventually_all.mpr hoA
      have hoY_pow : ∀ k : Fin (n - 1), ∀ᶠ β in 𝓝 β₀,
          ‖deriv a β₀ k * (Φ β z ^ (k : ℕ) - y₀ ^ (k : ℕ))‖ ≤
            ε * ‖D₀‖ / (4 * (n : ℝ)) := by
        intro k
        have hc : ContinuousAt (fun β => deriv a β₀ k * (Φ β z ^ (k : ℕ) - y₀ ^ (k : ℕ))) β₀ :=
          continuousAt_const.mul ((hcont_Φ.pow _).sub continuousAt_const)
        have h0 : deriv a β₀ k * (Φ β₀ z ^ (k : ℕ) - y₀ ^ (k : ℕ)) = 0 := by simp [y₀]
        have hball := Metric.continuousAt_iff.mp hc (ε * ‖D₀‖ / (4 * (n : ℝ))) (by positivity)
        obtain ⟨δ_y, hδ_y, hball'⟩ := hball
        filter_upwards [Metric.ball_mem_nhds β₀ hδ_y] with β hβ
        simpa [h0, dist_zero_right] using (hball' (Metric.mem_ball.mp hβ)).le
      have hoY_all := Filter.eventually_all.mpr hoY_pow
      have hball_nhds : ∀ᶠ β in 𝓝 β₀, β ∈ closedBall (0 : ℂ) (3 / 10) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hβ₀) (fun _ h => ball_subset_closedBall h)
      filter_upwards [ho₁, hoM, hoA_all, hoY_all, hball_nhds] with β h1 hM hA hY hβ_cb
      have hev_diff : (polyOf (a β₀)).eval (Φ β z) - (polyOf (a β₀)).eval y₀ =
          (u / (1 - β * u) - u / (1 - β₀ * u)) -
            ∑ k : Fin (n - 1), (a β k - a β₀ k) * Φ β z ^ (k : ℕ) := by
        have h1_ev := hΦ_eval β hβ_cb z hz
        have h0_ev := hΦ_eval β₀ hβ₀_cb z hz
        have hpoly_sub : (polyOf (a β)).eval (Φ β z) - (polyOf (a β₀)).eval (Φ β z) =
            ∑ k : Fin (n - 1), (a β k - a β₀ k) * Φ β z ^ (k : ℕ) := by
          unfold polyOf
          simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
            add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        dsimp [y₀, u]
        linear_combination h1_ev - h0_ev - hpoly_sub
      have hD_mul : (Φ β z - y₀ - (β - β₀) • L) * D₀ =
          (u / (1 - β * u) - u / (1 - β₀ * u) - (β - β₀) • (u ^ 2 / (1 - β₀ * u) ^ 2)) -
          ((polyOf (a β₀)).eval (Φ β z) - (polyOf (a β₀)).eval y₀ - (Φ β z - y₀) * D₀) -
          (∑ k : Fin (n - 1), (a β k - a β₀ k - (β - β₀) * deriv a β₀ k) * Φ β z ^ (k : ℕ)) -
          (β - β₀) * ∑ k : Fin (n - 1), deriv a β₀ k * (Φ β z ^ (k : ℕ) - y₀ ^ (k : ℕ)) := by
        have hLD : (Φ β z - y₀ - (β - β₀) • L) * D₀ = (Φ β z - y₀) * D₀ - (β - β₀) * L_num := by
          rw [smul_eq_mul, sub_mul, mul_assoc]
          dsimp only [L]
          rw [div_mul_cancel₀ _ hD₀]
        have hsum_id : (β - β₀) * ∑ k : Fin (n - 1), deriv a β₀ k * y₀ ^ (k : ℕ) =
            ∑ k : Fin (n - 1), (a β k - a β₀ k) * Φ β z ^ (k : ℕ) -
            ∑ k : Fin (n - 1), (a β k - a β₀ k - (β - β₀) * deriv a β₀ k) * Φ β z ^ (k : ℕ) -
            (β - β₀) * ∑ k : Fin (n - 1), deriv a β₀ k * (Φ β z ^ (k : ℕ) - y₀ ^ (k : ℕ)) := by
          simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hLD, hev_diff, smul_eq_mul]
        dsimp only [L_num]
        rw [mul_sub, hsum_id]
        ring
      have h_b1 : ‖u / (1 - β * u) - u / (1 - β₀ * u) - (β - β₀) • (u ^ 2 / (1 - β₀ * u) ^ 2)‖ ≤
          (ε * ‖D₀‖ / 4) * ‖β - β₀‖ := by simpa [smul_eq_mul] using hM
      have h_b2 : ‖(polyOf (a β₀)).eval (Φ β z) - (polyOf (a β₀)).eval y₀ - (Φ β z - y₀) * D₀‖ ≤
          (ε * ‖D₀‖ / 4) * ‖β - β₀‖ := by
        have hΦ_d := hΦ_lip_β β hβ_cb β₀ hβ₀_cb z hz
        calc ‖(polyOf (a β₀)).eval (Φ β z) - (polyOf (a β₀)).eval y₀ - (Φ β z - y₀) * D₀‖
            ≤ (ε * ‖D₀‖ / (4 * max C_lip 1)) * ‖Φ β z - y₀‖ := h1
          _ ≤ (ε * ‖D₀‖ / (4 * max C_lip 1)) * (C_lip * ‖β - β₀‖) :=
              mul_le_mul_of_nonneg_left hΦ_d (by positivity)
          _ = (ε * ‖D₀‖ / 4) * (C_lip / max C_lip 1) * ‖β - β₀‖ := by
              have hm : max C_lip 1 ≠ 0 := by positivity
              field_simp [hm]
          _ ≤ (ε * ‖D₀‖ / 4) * 1 * ‖β - β₀‖ := by
              gcongr
              exact (div_le_one (by positivity : 0 < max C_lip 1)).mpr (le_max_left _ _)
          _ = (ε * ‖D₀‖ / 4) * ‖β - β₀‖ := by ring
      have h_b3 : ‖∑ k : Fin (n - 1), (a β k - a β₀ k - (β - β₀) * deriv a β₀ k) * Φ β z ^ (k : ℕ)‖ ≤
          (ε * ‖D₀‖ / 4) * ‖β - β₀‖ := by
        calc ‖∑ k : Fin (n - 1), (a β k - a β₀ k - (β - β₀) * deriv a β₀ k) * Φ β z ^ (k : ℕ)‖
            ≤ ∑ k : Fin (n - 1), ‖(a β k - a β₀ k - (β - β₀) * deriv a β₀ k) * Φ β z ^ (k : ℕ)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _k : Fin (n - 1), ((ε * ‖D₀‖ / (4 * ((n : ℝ) * M_pow))) * ‖β - β₀‖) * M_pow := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [norm_mul, norm_pow]
              exact mul_le_mul (hA k) (hRΦ_pow k β hβ_cb) (by positivity) (by positivity)
          _ = ((n - 1 : ℕ) : ℝ) * ((ε * ‖D₀‖ / (4 * ((n : ℝ) * M_pow))) * ‖β - β₀‖ * M_pow) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ (n : ℝ) * ((ε * ‖D₀‖ / (4 * ((n : ℝ) * M_pow))) * ‖β - β₀‖ * M_pow) := by
              gcongr; exact_mod_cast Nat.sub_le n 1
          _ = (ε * ‖D₀‖ / 4) * ‖β - β₀‖ := by
              have hn_ne : (n : ℝ) ≠ 0 := by positivity
              field_simp [hn_ne, hM_pow_pos.ne']
      have h_b4 : ‖(β - β₀) * ∑ k : Fin (n - 1), deriv a β₀ k * (Φ β z ^ (k : ℕ) - y₀ ^ (k : ℕ))‖ ≤
          (ε * ‖D₀‖ / 4) * ‖β - β₀‖ := by
        rw [norm_mul]
        calc ‖β - β₀‖ * ‖∑ k : Fin (n - 1), deriv a β₀ k * (Φ β z ^ (k : ℕ) - y₀ ^ (k : ℕ))‖
            ≤ ‖β - β₀‖ * ∑ k : Fin (n - 1), ‖deriv a β₀ k * (Φ β z ^ (k : ℕ) - y₀ ^ (k : ℕ))‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
          _ ≤ ‖β - β₀‖ * ∑ _k : Fin (n - 1), (ε * ‖D₀‖ / (4 * (n : ℝ))) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hY k) (norm_nonneg _)
          _ = ‖β - β₀‖ * (((n - 1 : ℕ) : ℝ) * (ε * ‖D₀‖ / (4 * (n : ℝ)))) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ ‖β - β₀‖ * ((n : ℝ) * (ε * ‖D₀‖ / (4 * (n : ℝ)))) := by
              gcongr; exact_mod_cast Nat.sub_le n 1
          _ = (ε * ‖D₀‖ / 4) * ‖β - β₀‖ := by
              have hn_ne : (n : ℝ) ≠ 0 := by positivity
              field_simp [hn_ne]
      have htot_mul : ‖Φ β z - y₀ - (β - β₀) • L‖ * ‖D₀‖ ≤ ε * ‖D₀‖ * ‖β - β₀‖ := by
        rw [← norm_mul, hD_mul]
        have h1234 := norm_sub_le _ _ |>.trans (add_le_add (norm_sub_le _ _ |>.trans
          (add_le_add (norm_sub_le _ _ |>.trans (add_le_add h_b1 h_b2)) h_b3)) h_b4)
        linarith
      have hD₀_pos : 0 < ‖D₀‖ := norm_pos_iff.mpr hD₀
      exact le_of_mul_le_mul_right (by linarith) hD₀_pos
    exact hhas.differentiableAt.differentiableWithinAt
  -- Step 4: Holomorphic `g_fn` and Parseval bound at regular `z`
  let g_fn : ℂ → ℂ → ℂ := fun z β =>
    F.derivative.eval z / ((1 - β * F.eval z) ^ 2 * (polyOf (a β)).derivative.eval (Φ β z))
  have hg_prop : ∀ z : ℂ, ‖F.eval z‖ ≤ 3 →
      (∀ c : ℂ, F.derivative.IsRoot c → F.eval z ≠ F.eval c) →
      DifferentiableOn ℂ (g_fn z) (ball (0 : ℂ) (3 / 10)) ∧
      (∀ β ∈ ball (0 : ℂ) (3 / 10), g_fn z β ≠ 0) ∧
      g_fn z 0 = 1 := by
    intro z hz hreg
    have hFz_ne0 : F.derivative.eval z ≠ 0 := fun h0 => hreg z h0 rfl
    have hden_ne : ∀ β ∈ ball (0 : ℂ) (3 / 10),
        (1 - β * F.eval z) ^ 2 * (polyOf (a β)).derivative.eval (Φ β z) ≠ 0 := by
      intro β hβ
      have hβ_cb : β ∈ closedBall (0 : ℂ) (3 / 10) := ball_subset_closedBall hβ
      have h1 : 1 - β * F.eval z ≠ 0 :=
        norm_ne_zero_iff.mp (by linarith [(norm_mobius_eval_le_30 (mem_closedBall_zero_iff.mp hβ_cb) hz).1])
      have h2 := hΦ_deriv_ne0 β hβ_cb z hz hreg
      exact mul_ne_zero (pow_ne_zero 2 h1) h2
    have hcomp_deriv : DifferentiableOn ℂ (fun β => (polyOf (a β)).derivative.eval (Φ β z))
        (ball (0 : ℂ) (3 / 10)) := by
      have hev : (fun β => (polyOf (a β)).derivative.eval (Φ β z)) =
          fun β => (n : ℂ) * Φ β z ^ (n - 1) +
            ∑ k : Fin (n - 1), a β k * ((k : ℕ) : ℂ) * Φ β z ^ ((k : ℕ) - 1) := by
        ext β
        have hev0 : polyOf (a β) = X ^ n + ∑ k : Fin (n - 1), C (a β k) * X ^ (k : ℕ) := rfl
        rw [hev0, derivative_add, derivative_X_pow]
        simp only [eval_add, eval_mul, eval_natCast, eval_C, eval_pow, eval_X, derivative_sum, eval_finsetSum, derivative_C_mul_X_pow]
      rw [hev]
      have hΦ_d := hΦ_diffOn z hz hreg
      have ha_d3 : DifferentiableOn ℂ a (ball (0 : ℂ) (3 / 10)) :=
        ha_diff.mono (ball_subset_ball (by norm_num))
      refine ((differentiableOn_const _).mul (hΦ_d.pow _)).add
        (DifferentiableOn.fun_sum (u := Finset.univ) fun k _ => ?_)
      have hak : DifferentiableOn ℂ (fun β => a β k) (ball (0 : ℂ) (3 / 10)) :=
        fun β hβ => (differentiableWithinAt_pi.mp (ha_d3 β hβ)) k
      exact ((hak.mul (differentiableOn_const _)).mul (hΦ_d.pow _))
    have hdiff_den : DifferentiableOn ℂ (fun β => (1 - β * F.eval z) ^ 2 *
        (polyOf (a β)).derivative.eval (Φ β z)) (ball (0 : ℂ) (3 / 10)) :=
      (((differentiableOn_const _).sub (differentiableOn_id.mul (differentiableOn_const _))).pow 2).mul
        hcomp_deriv
    refine ⟨(differentiableOn_const _).div hdiff_den hden_ne, fun β hβ => ?_, ?_⟩
    · exact div_ne_zero hFz_ne0 (hden_ne β hβ)
    · have hΦ0 : Φ 0 z = z := by
        have h0mem : (0 : ℂ) ∈ closedBall (0 : ℂ) (3 / 10) := by rw [mem_closedBall_zero_iff, norm_zero]; norm_num
        have h0_spec := hΦ_spec 0 h0mem z hz
        have h0_const : ∀ s ∈ Icc (0 : ℝ) 1, (fun _ : ℝ => z) s = Φ_path 0 z s := by
          have hdist := dist_le_of_trajectories_ODE_of_mem
            (v := fun s w => (0 : ℂ) * (qPoly (a ((s : ℂ) * 0))).eval w)
            (s := fun _ => closedBall (0 : ℂ) R_Φ)
            (fun s hs => hK_w_lip 0 h0mem s ⟨hs.1, hs.2.le⟩)
            continuousOn_const
            (fun s _ => by simpa using hasDerivWithinAt_const s (Ici s) z)
            (fun _ _ => mem_closedBall_zero_iff.mpr (by
              by_contra hgt; rw [not_le] at hgt
              have h30 := norm_polyOf_lower_bound hn2 (a 0) (ha_bd3 0 h0mem) (by norm_num : (0 : ℝ) ≤ 30)
                (le_trans (max_le_max le_rfl (by linarith)) hgt.le)
              rw [hpoly0] at h30; linarith))
            (fun s hs => (h0_spec.2.2.1 s hs).continuousWithinAt)
            (fun s hs => hasDerivWithinAt_Ici_of_Icc hs (h0_spec.2.2.1 s (Ico_subset_Icc_self hs)))
            (fun s hs => mem_closedBall_zero_iff.mpr (h0_spec.2.1 s (Ico_subset_Icc_self hs)))
            (show dist ((fun _ : ℝ => z) 0) (Φ_path 0 z 0) ≤ 0 by rw [h0_spec.1, dist_self])
          intro s hs; exact dist_le_zero.mp (by simpa only [zero_mul] using hdist s hs)
        exact (h0_const 1 (right_mem_Icc.mpr zero_le_one)).symm
      simp [g_fn, hΦ0, hpoly0, hFz_ne0]
  let e_cs : ℝ := 4 * τ / Real.sqrt (1 - 16 * τ ^ 2)
  have he_cs_nn : 0 ≤ e_cs := div_nonneg (by positivity) (Real.sqrt_nonneg _)
  have he_cs_le : e_cs + e_cs ^ 2 ≤ 5 * τ := by
    have hτ2 : 16 * τ ^ 2 ≤ 16 / 1000000 := by nlinarith
    have hrt : (9 / 10 : ℝ) ≤ Real.sqrt (1 - 16 * τ ^ 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 10)]
      exact Real.sqrt_le_sqrt (by linarith)
    have he1 : e_cs ≤ 40 / 9 * τ := by
      dsimp [e_cs]
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have he_small : e_cs ≤ 1 / 100 := by linarith
    nlinarith
  have hparseval_pt : ∀ z : ℂ, ‖F.eval z‖ ≤ 3 →
      (∀ c : ℂ, F.derivative.IsRoot c → F.eval z ≠ F.eval c) →
      ‖g_fn z (Complex.I * (τ : ℂ))‖ - 1 ≤
        (e_cs + e_cs ^ 2) * (2 * Real.pi)⁻¹ *
          ∫ φ in (0 : ℝ)..(2 * Real.pi),
            ‖g_fn z ((1 / 4 : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))‖ := by
    intro z hz hreg
    obtain ⟨hg_d, hg_ne, hg0⟩ := hg_prop z hz hreg
    obtain ⟨v, hv_d, hv0, hv_sq⟩ := holomorphic_sqrt_on_ball (by norm_num : (0 : ℝ) < 3 / 10) hg_d hg_ne hg0
    have hcs := pointwise_parseval_cs_bound hv_d hv0 hτ0 hτ_le
    have htau_mem : Complex.I * (τ : ℂ) ∈ ball (0 : ℂ) (3 / 10) := by
      rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hτ0.le]
      linarith
    have hlhs : ‖v (Complex.I * (τ : ℂ))‖ ^ 2 = ‖g_fn z (Complex.I * (τ : ℂ))‖ := by
      rw [← norm_pow, hv_sq _ htau_mem]
    have hrhs : ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖v ((1 / 4 : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))‖ ^ 2 =
        ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖g_fn z ((1 / 4 : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))‖ := by
      refine intervalIntegral.integral_congr fun φ _ => ?_
      have hmem : (1 / 4 : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) ∈ ball (0 : ℂ) (3 / 10) := by
        rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
        norm_num
      rw [← norm_pow, hv_sq _ hmem]
    rw [hlhs, hrhs] at hcs
    exact hcs
  -- Step 5: Partition `[-3, 3]` at critical values + `{-3, 3}`
  have hFd_ne0 : F.derivative ≠ 0 := by
    intro h0
    have h1 := leadingCoeff_derivative_of_monic hn2 hFm hFd
    rw [h0, leadingCoeff_zero] at h1
    exact (Nat.cast_ne_zero.mpr (by omega) : (n : ℂ) ≠ 0) h1.symm
  let S_crit : Finset ℝ := {-3, 3} ∪ F.derivative.roots.toFinset.image (fun x => (F.eval x).re)
  have hS_m3 : (-3 : ℝ) ∈ S_crit := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  have hS_3 : (3 : ℝ) ∈ S_crit := Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hS_card : 2 ≤ S_crit.card := by
    have hsub : ({-3, 3} : Finset ℝ) ⊆ S_crit := Finset.subset_union_left
    have hcard2 : ({-3, 3} : Finset ℝ).card = 2 := Finset.card_pair (by norm_num)
    exact hcard2 ▸ Finset.card_le_card hsub
  let M : ℕ := S_crit.card - 1
  have hM_pos : 0 < M := by omega
  let p : Fin (M + 1) ↪o ℝ := S_crit.orderEmbOfFin (by omega)
  have hp_mem : ∀ j : Fin (M + 1), p j ∈ S_crit := fun j => Finset.orderEmbOfFin_mem S_crit (by omega) j
  have hp_range : Set.range p = (S_crit : Set ℝ) := Finset.range_orderEmbOfFin S_crit (by omega)
  have hS_icc : ∀ x ∈ S_crit, x ∈ Icc (-3 : ℝ) 3 := by
    intro x hx
    rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at hx
    rcases hx with (rfl | rfl) | ⟨c, hc, rfl⟩
    · exact ⟨le_rfl, by norm_num⟩
    · exact ⟨by norm_num, le_rfl⟩
    · rw [Multiset.mem_toFinset, Polynomial.mem_roots hFd_ne0] at hc
      have hab := abs_le.mp (hFcv_raw c hc).2
      exact ⟨by linarith, by linarith⟩
  have hp0 : p ⟨0, by omega⟩ = -3 := by
    have hmem : (-3 : ℝ) ∈ Set.range p := by rw [hp_range]; exact hS_m3
    obtain ⟨j, hj⟩ := hmem
    have hle1 : p ⟨0, by omega⟩ ≤ p j := p.monotone (Nat.zero_le j.1)
    have hle2 : -3 ≤ p ⟨0, by omega⟩ := (hS_icc _ (hp_mem ⟨0, by omega⟩)).1
    linarith
  have hpM : p ⟨M, by omega⟩ = 3 := by
    have hmem : (3 : ℝ) ∈ Set.range p := by rw [hp_range]; exact hS_3
    obtain ⟨j, hj⟩ := hmem
    have hle1 : p j ≤ p ⟨M, by omega⟩ := p.monotone (by omega : j.1 ≤ M)
    have hle2 : p ⟨M, by omega⟩ ≤ 3 := (hS_icc _ (hp_mem ⟨M, by omega⟩)).2
    linarith
  have hp_disj : ∀ m : Fin M, ∀ t ∈ Ioo (p ⟨m.1, by omega⟩) (p ⟨m.1 + 1, by omega⟩), t ∉ S_crit := by
    intro m t ht hS
    have hmem : t ∈ Set.range p := by rw [hp_range]; exact hS
    obtain ⟨j, rfl⟩ := hmem
    have h1 : m.1 < j.1 := p.lt_iff_lt.mp ht.1
    have h2 : j.1 < m.1 + 1 := p.lt_iff_lt.mp ht.2
    omega
  -- Step 6: Global DIntegrable + support bounds for `Ib` and any subset `S ⊆ Ib`
  have hP1m : (P 1).Monic := (hflow 1 (right_mem_Icc.mpr zero_le_one)).1
  have hP1d : (P 1).natDegree = n := (hflow 1 (right_mem_Icc.mpr zero_le_one)).2.1
  let M_F : ℝ := ∑ k ∈ Finset.range n, ‖F.coeff k‖
  let M_P1 : ℝ := ∑ k ∈ Finset.range n, ‖(P 1).coeff k‖
  let M_max : ℝ := max M_F M_P1
  let R_max : ℝ := max 3 (1 / τ)
  let H_cut : ℝ := M_max + R_max + 2
  have hH_cut_nn : 0 ≤ H_cut := by
    have : 0 ≤ M_F := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have : 0 ≤ M_max := this.trans (le_max_left _ _)
    have : 0 ≤ R_max := by positivity
    positivity
  have hC_nn : (0 : ℝ) ≤ (2 * n : ℕ) := Nat.cast_nonneg _
  have hU_meas : MeasurableSet (U_theta n) := U_theta_measurableSet n
  have hDI_F_sub : ∀ S : Set ℂ, S ⊆ Ib →
      (∃ K : ℕ → Set ℂ, (∀ j, IsClosed (K j)) ∧ S = ⋃ j, K j) →
      DIntegrable n (N_fn F S) := by
    intro S hSIb hS_cl
    classical
    have hSR : S ⊆ Rset := fun _ hw => (hSIb hw).1
    have hmeas : StronglyMeasurable (fun p : ℝ × ℝ => if p.1 ∈ U_theta n then N_fn F S p.1 p.2 else 0) :=
      stronglyMeasurable_ncard_indicator_of_sigmaClosed hU_meas (M := 2 * n)
        (show Continuous (Function.uncurry fun p : ℝ × ℝ => fun x : ℝ => F.eval (linePt p.1 p.2 x))
          from F.continuous.comp continuous_linePt) hS_cl
        (fun θ hθ h => (N_Rset_finite_and_le hn1 hFm hFd hθ h).1.subset fun _ hx => hSR hx)
        (fun θ hθ h => by
          have hfin := N_Rset_finite_and_le hn1 hFm hFd hθ h
          exact (Set.ncard_le_ncard (show {x | F.eval (linePt θ h x) ∈ S} ⊆ {x | F.eval (linePt θ h x) ∈ Rset} from fun _ hx => hSR hx) hfin.1).trans
            (hfin.2.trans (Nat.le_mul_of_pos_left n (by norm_num))))
    refine dIntegrable_of_bound_support_meas hn0 hC_nn hH_cut_nn hmeas ?_ ?_
    · intro θ hθ h
      have hfin := N_Rset_finite_and_le hn1 hFm hFd hθ h
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (Set.ncard_le_ncard (show {x | F.eval (linePt θ h x) ∈ S} ⊆ {x | F.eval (linePt θ h x) ∈ Rset} from fun _ hx => hSR hx) hfin.1).trans
        (hfin.2.trans (Nat.le_mul_of_pos_left n (by norm_num)))
    · intro θ hθ h hh
      have h3 : max 1 (M_F + 3 + 1) ≤ |h| := by
        have hMF : M_F ≤ M_max := le_max_left _ _
        have h3R : 3 ≤ R_max := le_max_left _ _
        have hM_nn : 0 ≤ M_F := Finset.sum_nonneg fun _ _ => norm_nonneg _
        exact max_le (by dsimp [H_cut] at hh; linarith) (by dsimp [H_cut] at hh; linarith)
      have h0 := N_eq_zero_of_subset_closedBall hn1 hFm hFd (by norm_num)
        (hSIb.trans Ib_subset_closedBall) (θ := θ) h3
      show N_fn F S θ h = 0
      dsimp [N_fn]; exact_mod_cast h0
  have hDI_P1_sub : ∀ S : Set ℂ, S ⊆ Ib →
      (∃ K : ℕ → Set ℂ, (∀ j, IsClosed (K j)) ∧ Mb τ '' S = ⋃ j, K j) →
      DIntegrable n (N_fn (P 1) (Mb_fn '' S)) := by
    intro S hSIb hS_cl
    classical
    have hSR : S ⊆ Rset := fun _ hw => (hSIb hw).1
    have hMbS : Mb τ '' S ⊆ Mb τ '' Rset := Set.image_mono hSR
    have hMb_eq : Mb_fn = Mb τ := rfl
    rw [hMb_eq]
    have hmeas : StronglyMeasurable (fun p : ℝ × ℝ =>
        if p.1 ∈ U_theta n then N_fn (P 1) (Mb τ '' S) p.1 p.2 else 0) :=
      stronglyMeasurable_ncard_indicator_of_sigmaClosed hU_meas (M := 2 * n)
        (show Continuous (Function.uncurry fun p : ℝ × ℝ => fun x : ℝ => (P 1).eval (linePt p.1 p.2 x))
          from (P 1).continuous.comp continuous_linePt) hS_cl
        (fun θ _ h => (N_Mb_Rset_finite_and_le hτ0 hn1 hP1m hP1d θ h).1.subset fun _ hx => hMbS hx)
        (fun θ _ h => by
          have hfin := N_Mb_Rset_finite_and_le hτ0 hn1 hP1m hP1d θ h
          exact (Set.ncard_le_ncard (show {x | (P 1).eval (linePt θ h x) ∈ Mb τ '' S} ⊆ {x | (P 1).eval (linePt θ h x) ∈ Mb τ '' Rset} from fun _ hx => hMbS hx) hfin.1).trans hfin.2)
    refine dIntegrable_of_bound_support_meas hn0 hC_nn hH_cut_nn hmeas ?_ ?_
    · intro θ _ h
      have hfin := N_Mb_Rset_finite_and_le hτ0 hn1 hP1m hP1d θ h
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (Set.ncard_le_ncard (show {x | (P 1).eval (linePt θ h x) ∈ Mb τ '' S} ⊆ {x | (P 1).eval (linePt θ h x) ∈ Mb τ '' Rset} from fun _ hx => hMbS hx) hfin.1).trans hfin.2
    · intro θ _ h hh
      have htau_bd : max 1 (M_P1 + (1 / τ) + 1) ≤ |h| := by
        have hMP1 : M_P1 ≤ M_max := le_max_right _ _
        have h1τ : 1 / τ ≤ R_max := le_max_right _ _
        have hMP1_nn : 0 ≤ M_P1 := Finset.sum_nonneg fun _ _ => norm_nonneg _
        have h1τ_nn : 0 ≤ 1 / τ := by positivity
        exact max_le (by dsimp [H_cut] at hh; linarith) (by dsimp [H_cut] at hh; linarith)
      have hSub : Mb τ '' S ⊆ closedBall (0 : ℂ) (1 / τ) := fun w hw => by
        rw [mem_closedBall_zero_iff]
        exact norm_le_of_mem_Mb_image_Rset hτ0 (hMbS hw)
      have h0 := N_eq_zero_of_subset_closedBall hn1 hP1m hP1d (by positivity) hSub (θ := θ) htau_bd
      show N_fn (P 1) (Mb τ '' S) θ h = 0
      dsimp [N_fn]; exact_mod_cast h0
  have hIb_eq : Ib_fn = Ib := rfl
  have hDI_F_Ib : DIntegrable n (N_fn F Ib_fn) := hIb_eq ▸ hDI_F_sub Ib subset_rfl sigmaClosed_Ib
  have hDI_P1_Ib : DIntegrable n (N_fn (P 1) (Mb_fn '' Ib_fn)) :=
    hIb_eq ▸ hDI_P1_sub Ib subset_rfl (sigmaClosed_Mb_Ib τ)
  have hDI_diff_Ib : DIntegrable n (fun θ h => N_fn (P 1) (Mb_fn '' Ib_fn) θ h - N_fn F Ib_fn θ h) :=
    hDI_P1_Ib.sub hn0 hDI_F_Ib
  -- Define `K_set k` for `k : ℕ`
  let ε_pt : ℕ → Fin M → ℝ := fun k m =>
    min ((p ⟨m.1 + 1, by omega⟩ - p ⟨m.1, by omega⟩) / 4) (1 / ((k : ℝ) + 1))
  let a_pt : ℕ → Fin M → ℝ := fun k m => p ⟨m.1, by omega⟩ + ε_pt k m
  let b_pt : ℕ → Fin M → ℝ := fun k m => p ⟨m.1 + 1, by omega⟩ - ε_pt k m
  let δ_pt : ℕ → Fin M → ℝ := fun k m => ε_pt k m / 2
  let lo_pt : ℕ → Fin M → ℝ := fun k m => a_pt k m - δ_pt k m
  let hi_pt : ℕ → Fin M → ℝ := fun k m => b_pt k m + δ_pt k m
  let K_set : ℕ → Set ℂ := fun k =>
    {w : ℂ | w.im = 0 ∧ ∃ m : Fin M, w.re ∈ Icc (a_pt k m) (b_pt k m)}
  have hK_sub_Ib : ∀ k : ℕ, K_set k ⊆ Ib := by
    intro k w hw
    rcases hw with ⟨him, m, hm⟩
    refine ⟨him, abs_le.mpr ⟨?_, ?_⟩⟩
    · have h0 : -3 ≤ p ⟨m.1, by omega⟩ := (hS_icc _ (hp_mem ⟨m.1, by omega⟩)).1
      have hε : 0 < ε_pt k m := lt_min (by linarith [p.strictMono (by simp : (⟨m.1, by omega⟩ : Fin (M + 1)) < ⟨m.1 + 1, by omega⟩)]) (by positivity)
      linarith [hm.1]
    · have h3 : p ⟨m.1 + 1, by omega⟩ ≤ 3 := (hS_icc _ (hp_mem ⟨m.1 + 1, by omega⟩)).2
      have hε : 0 < ε_pt k m := lt_min (by linarith [p.strictMono (by simp : (⟨m.1, by omega⟩ : Fin (M + 1)) < ⟨m.1 + 1, by omega⟩)]) (by positivity)
      linarith [hm.2]
  have hK_compact : ∀ k : ℕ, IsCompact (K_set k) := by
    intro k
    have heq : K_set k = ⋃ m : Fin M, (fun t : ℝ => (t : ℂ)) '' Icc (a_pt k m) (b_pt k m) := by
      ext w
      simp only [K_set, mem_setOf_eq, mem_iUnion, mem_image, mem_Icc]
      constructor
      · rintro ⟨him, m, hm⟩
        exact ⟨m, w.re, hm, Complex.ext rfl (by simp [him])⟩
      · rintro ⟨m, t, ht, rfl⟩
        exact ⟨rfl, m, by simpa using ht⟩
    rw [heq]
    exact isCompact_iUnion fun m => isCompact_Icc.image Complex.continuous_ofReal
  have hK_defect : ∀ k : ℕ,
      DIntegrable n (N_fn (P 1) (Mb_fn '' K_set k)) ∧
      DIntegrable n (N_fn F (K_set k)) ∧
      D_fn (N_fn (P 1) (Mb_fn '' K_set k)) - D_fn (N_fn F (K_set k)) ≤ 25 * (n : ℝ) * τ := by
    intro k
    have hDI_Pk : DIntegrable n (N_fn (P 1) (Mb_fn '' K_set k)) :=
      hDI_P1_sub (K_set k) (hK_sub_Ib k)
        ⟨fun _ => Mb τ '' K_set k, fun _ => ((hK_compact k).image_of_continuousOn
          ((continuousOn_Mb τ).mono (fun _ hw => (hK_sub_Ib k hw).1))).isClosed, (Set.iUnion_const _).symm⟩
    have hDI_Fk : DIntegrable n (N_fn F (K_set k)) :=
      hDI_F_sub (K_set k) (hK_sub_Ib k)
        ⟨fun _ => K_set k, fun _ => (hK_compact k).isClosed, (Set.iUnion_const _).symm⟩
    refine ⟨hDI_Pk, hDI_Fk, ?_⟩
    have hsub_geom : ∀ m : Fin M, a_pt k m < b_pt k m ∧ 0 < δ_pt k m ∧
        Icc (lo_pt k m) (hi_pt k m) ⊆ Ioo (p ⟨m.1, by omega⟩) (p ⟨m.1 + 1, by omega⟩) := by
      intro m
      have hlt : p ⟨m.1, by omega⟩ < p ⟨m.1 + 1, by omega⟩ := p.strictMono (by simp)
      have hεp : 0 < ε_pt k m := lt_min (by linarith) (by positivity)
      have hεm : ε_pt k m ≤ (p ⟨m.1 + 1, by omega⟩ - p ⟨m.1, by omega⟩) / 4 := min_le_left _ _
      refine ⟨by dsimp [a_pt, b_pt]; linarith, half_pos hεp, fun t ht => ?_⟩
      dsimp [lo_pt, hi_pt, a_pt, b_pt, δ_pt] at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hreg_Icc : ∀ m : Fin M, ∀ t ∈ Icc (lo_pt k m) (hi_pt k m), ∀ w : ℂ,
        F.eval w = (t : ℂ) → F.derivative.eval w ≠ 0 := by
      intro m t ht w hwt hroot
      have ht_ioo : t ∈ Ioo (p ⟨m.1, by omega⟩) (p ⟨m.1 + 1, by omega⟩) := (hsub_geom m).2.2 ht
      have hmem_S : t ∈ S_crit := by
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, ?_, ?_⟩)
        · rw [Multiset.mem_toFinset, Polynomial.mem_roots hFd_ne0]; exact hroot
        · rw [hwt, Complex.ofReal_re]
      exact hp_disj m t ht_ioo hmem_S
    have hlo_lt_a : ∀ m : Fin M, lo_pt k m < a_pt k m := fun m => by
      dsimp [lo_pt]; linarith [(hsub_geom m).2.1]
    have hb_lt_hi : ∀ m : Fin M, b_pt k m < hi_pt k m := fun m => by
      dsimp [hi_pt]; linarith [(hsub_geom m).2.1]
    choose z_br hz_ev_ode hz_inj hz_surj using fun m : Fin M =>
      regular_branches_on_Icc hn2 hFm hFd (hlo_lt_a m) (hsub_geom m).1.le (hb_lt_hi m) (hreg_Icc m)
    have hIcc_sub_3 : ∀ m : Fin M, Icc (lo_pt k m) (hi_pt k m) ⊆ Icc (-3 : ℝ) 3 := by
      intro m t ht
      have h1 := (hsub_geom m).2.2 ht
      have hlo3 : -3 ≤ p ⟨m.1, by omega⟩ := (hS_icc _ (hp_mem ⟨m.1, by omega⟩)).1
      have hhi3 : p ⟨m.1 + 1, by omega⟩ ≤ 3 := (hS_icc _ (hp_mem ⟨m.1 + 1, by omega⟩)).2
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have hz_eval3 : ∀ m j t, t ∈ Icc (lo_pt k m) (hi_pt k m) → ‖F.eval (z_br m j t)‖ ≤ 3 := by
      intro m j t ht
      rw [(hz_ev_ode m j t ht).1, Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.mpr (hIcc_sub_3 m ht)
    have hz_reg_cv : ∀ m j t, t ∈ Icc (lo_pt k m) (hi_pt k m) →
        ∀ c : ℂ, F.derivative.IsRoot c → F.eval (z_br m j t) ≠ F.eval c := by
      intro m j t ht c hc heq
      rw [(hz_ev_ode m j t ht).1] at heq
      have hre : t = (F.eval c).re := by rw [← heq, Complex.ofReal_re]
      have hmem_S : t ∈ S_crit := by
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, ?_, hre.symm⟩)
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hFd_ne0]; exact hc
      exact hp_disj m t ((hsub_geom m).2.2 ht) hmem_S
    -- Analyticity + HasDerivAt for `z_br m j` on `Ioo (lo_pt k m) (hi_pt k m)`
    have hz_an : ∀ m j, (∀ t ∈ Ioo (lo_pt k m) (hi_pt k m),
        HasDerivAt (z_br m j) ((F.derivative.eval (z_br m j t))⁻¹) t) ∧
        AnalyticOnNhd ℝ (fun t => (F.derivative.eval (z_br m j t))⁻¹) (Ioo (lo_pt k m) (hi_pt k m)) := by
      intro m j
      have hc : ContinuousOn (z_br m j) (Ioo (lo_pt k m) (hi_pt k m)) := fun t ht =>
        ((hz_ev_ode m j t (Ioo_subset_Icc_self ht)).2.continuousWithinAt).mono Ioo_subset_Icc_self
      have hres := branch_hasDerivAt_and_analytic (Q := F) hc
        (fun t _ => (Complex.ofRealCLM.analyticAt t))
        (fun t _ => Complex.ofRealCLM.hasDerivAt (x := t))
        (fun t ht => (hz_ev_ode m j t (Ioo_subset_Icc_self ht)).1)
        (fun t ht => hreg_Icc m t (Ioo_subset_Icc_self ht) _ (hz_ev_ode m j t (Ioo_subset_Icc_self ht)).1)
      refine ⟨fun t ht => by simpa [one_div] using hres.1 t ht,
        fun t ht => by simpa [one_div] using hres.2 t ht⟩
    -- Helper for `Φ β (z_br m j t)` HasDerivAt + AnalyticOnNhd for any `β ∈ closedBall 0 (3/10)`
    have hΦ_branch : ∀ β ∈ closedBall (0 : ℂ) (3 / 10), ∀ m j,
        (∀ t ∈ Ioo (lo_pt k m) (hi_pt k m),
          HasDerivAt (fun s => Φ β (z_br m j s))
            (((1 - β * (t : ℂ)) ^ 2 * (polyOf (a β)).derivative.eval (Φ β (z_br m j t)))⁻¹) t) ∧
        AnalyticOnNhd ℝ (fun (t : ℝ) =>
            (((1 - β * (t : ℂ)) ^ 2 * (polyOf (a β)).derivative.eval (Φ β (z_br m j t)))⁻¹))
          (Ioo (lo_pt k m) (hi_pt k m)) := by
      intro β hβ m j
      let f_mob : ℝ → ℂ := fun t => (t : ℂ) / (1 - β * (t : ℂ))
      let f'_mob : ℝ → ℂ := fun t => ((1 - β * (t : ℂ)) ^ 2)⁻¹
      have hden_mob : ∀ t ∈ Ioo (lo_pt k m) (hi_pt k m), 1 - β * (t : ℂ) ≠ 0 := by
        intro t ht
        have ht3 := abs_le.mpr (hIcc_sub_3 m (Ioo_subset_Icc_self ht))
        exact norm_ne_zero_iff.mp (by linarith [(norm_mobius_eval_le_30 (mem_closedBall_zero_iff.mp hβ)
          (by rw [Complex.norm_real, Real.norm_eq_abs]; exact ht3)).1])
      have hf_an : AnalyticOnNhd ℝ f_mob (Ioo (lo_pt k m) (hi_pt k m)) := by
        intro t ht
        have hlin : AnalyticAt ℝ (fun r : ℝ => 1 - β * (r : ℂ)) t :=
          analyticAt_const.sub (analyticAt_const.mul (Complex.ofRealCLM.analyticAt t))
        exact (Complex.ofRealCLM.analyticAt t).div hlin (hden_mob t ht)
      have hf_der : ∀ t ∈ Ioo (lo_pt k m) (hi_pt k m), HasDerivAt f_mob (f'_mob t) t := by
        intro t ht
        have hlin : HasDerivAt (fun r : ℝ => 1 - β * (r : ℂ)) (-β) t := by
          have h1 := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul β).const_sub (1 : ℂ)
          exact h1.congr_deriv (by simp)
        refine ((Complex.ofRealCLM.hasDerivAt (x := t)).div hlin (hden_mob t ht)).congr_deriv ?_
        dsimp [f'_mob]
        field_simp [hden_mob t ht]
        ring
      have hw_cont : ContinuousOn (fun t => Φ β (z_br m j t)) (Ioo (lo_pt k m) (hi_pt k m)) := by
        intro t ht
        have hz_cont : ContinuousWithinAt (z_br m j) (Ioo (lo_pt k m) (hi_pt k m)) t :=
          ((hz_an m j).1 t ht).continuousAt.continuousWithinAt
        rw [Metric.continuousWithinAt_iff] at hz_cont ⊢
        intro η hη
        let C_z := Real.exp (K_w : ℝ)
        obtain ⟨δ, hδ_pos, hδ⟩ := hz_cont (η / C_z) (div_pos hη (Real.exp_pos _))
        refine ⟨min δ (min (t - lo_pt k m) (hi_pt k m - t)),
          lt_min hδ_pos (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)), fun {s} hs hst => ?_⟩
        have hs_mem : s ∈ Icc (lo_pt k m) (hi_pt k m) := Ioo_subset_Icc_self hs
        have ht_mem : t ∈ Icc (lo_pt k m) (hi_pt k m) := Ioo_subset_Icc_self ht
        have hlip := hΦ_lip_z β hβ (z_br m j s) (z_br m j t) (hz_eval3 m j s hs_mem) (hz_eval3 m j t ht_mem)
        have hdz := hδ hs (lt_of_lt_of_le hst (min_le_left _ _))
        rw [dist_eq_norm] at hdz ⊢
        calc ‖Φ β (z_br m j s) - Φ β (z_br m j t)‖
            ≤ C_z * ‖z_br m j s - z_br m j t‖ := hlip
          _ < C_z * (η / C_z) := mul_lt_mul_of_pos_left hdz (Real.exp_pos _)
          _ = η := mul_div_cancel₀ η (Real.exp_pos _).ne'
      have hev_mob : ∀ t ∈ Ioo (lo_pt k m) (hi_pt k m),
          (polyOf (a β)).eval (Φ β (z_br m j t)) = f_mob t := by
        intro t ht
        rw [hΦ_eval β hβ _ (hz_eval3 m j t (Ioo_subset_Icc_self ht)), (hz_ev_ode m j t (Ioo_subset_Icc_self ht)).1]
      have hdne_mob : ∀ t ∈ Ioo (lo_pt k m) (hi_pt k m),
          (polyOf (a β)).derivative.eval (Φ β (z_br m j t)) ≠ 0 := fun t ht =>
        hΦ_deriv_ne0 β hβ _ (hz_eval3 m j t (Ioo_subset_Icc_self ht)) (hz_reg_cv m j t (Ioo_subset_Icc_self ht))
      have hres := branch_hasDerivAt_and_analytic (Q := polyOf (a β)) hw_cont hf_an hf_der hev_mob hdne_mob
      refine ⟨fun t ht => (hres.1 t ht).congr_deriv ?_, fun t ht => (hres.2 t ht).congr ?_⟩
      · dsimp [f'_mob]; rw [div_eq_mul_inv, mul_inv]
      · filter_upwards with r
        dsimp [f'_mob]; rw [div_eq_mul_inv, mul_inv]
    -- Disjointness across `(m, j, t)` for `z_br` and `Φ β (z_br)`
    have hz_disj : ∀ (m₁ m₂ : Fin M) (j₁ j₂ : Fin n) {t₁ t₂ : ℝ},
        t₁ ∈ Icc (a_pt k m₁) (b_pt k m₁) → t₂ ∈ Icc (a_pt k m₂) (b_pt k m₂) →
        z_br m₁ j₁ t₁ = z_br m₂ j₂ t₂ → m₁ = m₂ ∧ j₁ = j₂ ∧ t₁ = t₂ := by
      intro m₁ m₂ j₁ j₂ t₁ t₂ ht₁ ht₂ heq
      have ht₁_icc : t₁ ∈ Icc (lo_pt k m₁) (hi_pt k m₁) :=
        ⟨(hlo_lt_a m₁).le.trans ht₁.1, ht₁.2.trans (hb_lt_hi m₁).le⟩
      have ht₂_icc : t₂ ∈ Icc (lo_pt k m₂) (hi_pt k m₂) :=
        ⟨(hlo_lt_a m₂).le.trans ht₂.1, ht₂.2.trans (hb_lt_hi m₂).le⟩
      have ht_eqC : (t₁ : ℂ) = (t₂ : ℂ) := by
        rw [← (hz_ev_ode m₁ j₁ t₁ ht₁_icc).1, ← (hz_ev_ode m₂ j₂ t₂ ht₂_icc).1, heq]
      have ht_eq : t₁ = t₂ := Complex.ofReal_inj.mp ht_eqC
      subst ht_eq
      have hm_eq : m₁ = m₂ := by
        by_contra hne
        have h1 := (hsub_geom m₁).2.2 ht₁_icc
        have h2 := (hsub_geom m₂).2.2 ht₂_icc
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have : p ⟨m₁.1 + 1, by omega⟩ ≤ p ⟨m₂.1, by omega⟩ := p.monotone (Fin.mk_le_mk.mpr (by omega))
          linarith [h1.2, h2.1]
        · have : p ⟨m₂.1 + 1, by omega⟩ ≤ p ⟨m₁.1, by omega⟩ := p.monotone (Fin.mk_le_mk.mpr (by omega))
          linarith [h2.2, h1.1]
      subst hm_eq
      exact ⟨rfl, hz_inj m₁ t₁ ht₁_icc heq, rfl⟩
    -- Express `D_fn (N_fn F (K_set k))` and `D_fn (N_fn (P 1) (Mb_fn '' K_set k))` via Crofton
    let K_open : Set ℂ := {w : ℂ | w.im = 0 ∧ ∃ m : Fin M, w.re ∈ Ioo (a_pt k m) (b_pt k m)}
    let E_pts : Finset ℝ := Finset.univ.biUnion fun m : Fin M => {a_pt k m, b_pt k m}
    have hK_diff_sub : K_set k \ K_open ⊆ (fun t : ℝ => (t : ℂ)) '' (E_pts : Set ℝ) := by
      rintro w ⟨⟨him, m, hm_icc⟩, hnot⟩
      refine ⟨w.re, ?_, Complex.ext rfl (by simp [him])⟩
      rw [Finset.mem_coe, Finset.mem_biUnion]
      refine ⟨m, Finset.mem_univ m, ?_⟩
      by_contra hnot_ep
      apply hnot
      refine ⟨him, m, ?_, ?_⟩
      · exact lt_of_le_of_ne hm_icc.1 fun h => hnot_ep (by simp [← h])
      · exact lt_of_le_of_ne hm_icc.2 fun h => hnot_ep (by simp [h])
    have h_crofton_sum : ∀ (Q : ℂ[X]) (hQm : Q.Monic) (hQd : Q.natDegree = n) (S : Set ℂ)
        (z_map z'_map : Fin M → Fin n → ℝ → ℂ)
        (hz_an' : ∀ m j, (∀ t ∈ Ioo (lo_pt k m) (hi_pt k m), HasDerivAt (z_map m j) (z'_map m j t) t) ∧
          AnalyticOnNhd ℝ (z'_map m j) (Ioo (lo_pt k m) (hi_pt k m)))
        (hz_disj' : ∀ m j {t₁ t₂}, t₁ ∈ Icc (a_pt k m) (b_pt k m) → t₂ ∈ Icc (a_pt k m) (b_pt k m) →
          z_map m j t₁ = z_map m j t₂ → t₁ = t₂)
        (hz_memS : ∀ m j, ∀ t ∈ Ioo (a_pt k m) (b_pt k m), Q.eval (z_map m j t) ∈ S)
        (hfin_line' : ∀ θ ∈ U_theta n, ∀ h₀ : ℝ, {x : ℝ | Q.eval (linePt θ h₀ x) ∈ S}.Finite)
        (hK_ae' : ∀ θ ∈ U_theta n, N_fn Q S θ =ᵐ[volume] fun h =>
          ∑ m : Fin M, ∑ j : Fin n, (({t ∈ Ioo (a_pt k m) (b_pt k m) |
            (z_map m j t * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard : ℝ)),
        D_fn (N_fn Q S) = ∑ m : Fin M, ∑ j : Fin n, ∫ t in (a_pt k m)..(b_pt k m), ‖z'_map m j t‖ := by
      intro Q hQm hQd S z_map z'_map hz_an' hz_disj' hz_memS hfin_line' hK_ae'
      have h_int_arc : ∀ m j,
          IntegrableOn (fun θ : ℝ => ∫ h : ℝ, (({t ∈ Ioo (a_pt k m) (b_pt k m) |
              (z_map m j t * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard : ℝ))
            (Ioo (0 : ℝ) Real.pi) := by
        intro m j
        let F_prod : ℝ → ℝ → ℝ := fun θ t => |(z'_map m j t * Complex.exp (-(θ : ℂ) * Complex.I)).im|
        have hF_cont : ContinuousOn (Function.uncurry F_prod)
            (Icc (0 : ℝ) Real.pi ×ˢ Icc (a_pt k m) (b_pt k m)) := by
          refine ContinuousOn.abs (Complex.continuous_im.continuousOn.comp ?_ (mapsTo_univ _ _))
          have hcont' : ContinuousOn (z'_map m j) (Icc (a_pt k m) (b_pt k m)) :=
            (hz_an' m j).2.continuousOn.mono fun t ht =>
              ⟨(hlo_lt_a m).trans_le ht.1, ht.2.trans_lt (hb_lt_hi m)⟩
          exact (hcont'.comp continuousOn_snd fun p hp => hp.2).mul
            ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_fst).neg.mul
              continuous_const)).continuousOn)
        have hF_int : Integrable (Function.uncurry F_prod)
            ((volume.restrict (Ioo (0 : ℝ) Real.pi)).prod
              (volume.restrict (Ioo (a_pt k m) (b_pt k m)))) := by
          rw [Measure.prod_restrict]
          exact (hF_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
            (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
        have hint_prod : IntegrableOn (fun θ : ℝ => ∫ t in Ioo (a_pt k m) (b_pt k m), F_prod θ t)
            (Ioo (0 : ℝ) Real.pi) := hF_int.integral_prod_left
        refine hint_prod.congr_fun_ae ?_
        filter_upwards [ae_mem_U_theta hn0] with θ hθ
        exact (single_arc_crofton_set hn1 hQm hQd (hsub_geom m).1 (hsub_geom m).2.1
          (fun t ht => (hz_an' m j).1 t ⟨(hlo_lt_a m).trans_le ht.1, ht.2.trans_lt (hb_lt_hi m)⟩)
          (fun t ht => ((hz_an' m j).2 t ⟨(hlo_lt_a m).trans_le ht.1, ht.2.trans_lt (hb_lt_hi m)⟩).continuousAt.continuousWithinAt)
          (hz_an' m j).2 (fun t₁ ht₁ t₂ ht₂ heq => hz_disj' m j (Ioo_subset_Icc_self ht₁) (Ioo_subset_Icc_self ht₂) heq)
          (S := S) (hz_memS m j) θ (hfin_line' θ hθ)).2.2.symm
      have h_int_m : ∀ m : Fin M,
          IntegrableOn (fun θ : ℝ => ∑ j : Fin n, ∫ h : ℝ, (({t ∈ Ioo (a_pt k m) (b_pt k m) |
              (z_map m j t * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard : ℝ))
            (Ioo (0 : ℝ) Real.pi) := fun m =>
        integrable_finsetSum Finset.univ fun j _ => h_int_arc m j
      have h_ae_hsum : (fun θ : ℝ => ∫ h : ℝ, ∑ m : Fin M, ∑ j : Fin n,
          (({t ∈ Ioo (a_pt k m) (b_pt k m) |
              (z_map m j t * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard : ℝ))
          =ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)]
          fun θ => ∑ m : Fin M, ∑ j : Fin n, ∫ h : ℝ, (({t ∈ Ioo (a_pt k m) (b_pt k m) |
              (z_map m j t * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard : ℝ) := by
        filter_upwards [ae_mem_U_theta hn0] with θ hθ
        have hint_mj : ∀ m j, Integrable (fun h : ℝ => (({t ∈ Ioo (a_pt k m) (b_pt k m) |
            (z_map m j t * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard : ℝ)) := fun m j =>
          (single_arc_crofton_set hn1 hQm hQd (hsub_geom m).1 (hsub_geom m).2.1
            (fun t ht => (hz_an' m j).1 t ⟨(hlo_lt_a m).trans_le ht.1, ht.2.trans_lt (hb_lt_hi m)⟩)
            (fun t ht => ((hz_an' m j).2 t ⟨(hlo_lt_a m).trans_le ht.1, ht.2.trans_lt (hb_lt_hi m)⟩).continuousAt.continuousWithinAt)
            (hz_an' m j).2 (fun t₁ ht₁ t₂ ht₂ heq => hz_disj' m j (Ioo_subset_Icc_self ht₁) (Ioo_subset_Icc_self ht₂) heq)
            (S := S) (hz_memS m j) θ (hfin_line' θ hθ)).2.1
        rw [MeasureTheory.integral_finsetSum Finset.univ fun m _ =>
          integrable_finsetSum Finset.univ fun j _ => hint_mj m j]
        exact Finset.sum_congr rfl fun m _ => MeasureTheory.integral_finsetSum Finset.univ fun j _ => hint_mj m j
      dsimp [D_fn]
      rw [integral_congr_ae ((ae_mem_U_theta hn0).mono fun θ hθ => integral_congr_ae (hK_ae' θ hθ))]
      rw [integral_congr_ae h_ae_hsum]
      rw [MeasureTheory.integral_finsetSum Finset.univ fun m _ => h_int_m m, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ => h_int_arc m j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact single_arc_crofton_integrated hn1 hQm hQd (hsub_geom m).1 (hsub_geom m).2.1
        (fun t ht => (hz_an' m j).1 t ⟨(hlo_lt_a m).trans_le ht.1, ht.2.trans_lt (hb_lt_hi m)⟩)
        (fun t ht => ((hz_an' m j).2 t ⟨(hlo_lt_a m).trans_le ht.1, ht.2.trans_lt (hb_lt_hi m)⟩).continuousAt.continuousWithinAt)
        (hz_an' m j).2 (fun t₁ ht₁ t₂ ht₂ heq => hz_disj' m j (Ioo_subset_Icc_self ht₁) (Ioo_subset_Icc_self ht₂) heq)
        (S := S) (hz_memS m j) (ae_mem_U_theta hn0) hfin_line'
    have hDF_eq : D_fn (N_fn F (K_set k)) =
        ∑ m : Fin M, ∑ j : Fin n, ∫ t in (a_pt k m)..(b_pt k m), ‖F.derivative.eval (z_br m j t)‖⁻¹ := by
      -- For every θ ∈ U_theta n, outside finite h hitting preimages of E_pts,
      -- N_fn F (K_set k) θ h = ∑ m, ∑ j, ncard {t ∈ Ioo (a_pt k m) (b_pt k m) | (z_br m j t * exp(-I θ)).im = h}
      let Z_F : Finset ℂ := E_pts.biUnion fun t => (F - C (t : ℂ)).roots.toFinset
      have hK_ae : ∀ θ ∈ U_theta n, N_fn F (K_set k) θ =ᵐ[volume] fun h =>
          ∑ m : Fin M, ∑ j : Fin n,
            (({t ∈ Ioo (a_pt k m) (b_pt k m) | (z_br m j t * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard : ℝ) := by
        intro θ hθ
        let bad_h : Finset ℝ := Z_F.image fun z => (z * Complex.exp (-(θ : ℂ) * Complex.I)).im
        refine eventuallyEq_iff_exists_mem.mpr ⟨(bad_h : Set ℝ)ᶜ, mem_ae_iff.mpr (by
          rw [compl_compl]; exact bad_h.finite_toSet.measure_zero _), fun h hh => ?_⟩
        have hh_nmem : h ∉ bad_h := hh
        have hnone : ∀ x : ℝ, F.eval (linePt θ h x) ∉ K_set k \ K_open := by
          intro x hx
          obtain ⟨t, ht_E, ht_eq⟩ := hK_diff_sub hx
          have hz_mem : linePt θ h x ∈ Z_F := by
            rw [Finset.mem_biUnion]
            refine ⟨t, Finset.mem_coe.mp ht_E, ?_⟩
            rw [Multiset.mem_toFinset, Polynomial.mem_roots]
            · simp [ht_eq]
            · exact (hFm.sub_of_left (Polynomial.degree_C_le.trans_lt (by
                rw [Polynomial.degree_eq_natDegree hFm.ne_zero, hFd]; exact_mod_cast hn0))).ne_zero
          apply hh_nmem
          rw [Finset.mem_image]
          refine ⟨linePt θ h x, hz_mem, ?_⟩
          dsimp [linePt]
          rw [mul_right_comm, ← Complex.exp_add]
          simp
        have hset_eq : {x : ℝ | F.eval (linePt θ h x) ∈ K_set k} =
            ⋃ m : Fin M, ⋃ j : Fin n,
              (fun t => (z_br m j t * Complex.exp (-(θ : ℂ) * Complex.I)).re) ''
                {t ∈ Ioo (a_pt k m) (b_pt k m) | (z_br m j t * Complex.exp (-(θ : ℂ) * Complex.I)).im = h} := by
          ext x
          simp only [mem_setOf_eq, mem_iUnion, mem_image]
          constructor
          · intro hx
            have hx_open : F.eval (linePt θ h x) ∈ K_open := by
              by_contra hnot
              exact hnone x ⟨hx, hnot⟩
            rcases hx_open with ⟨him, m, hm⟩
            have hm_icc : (F.eval (linePt θ h x)).re ∈ Icc (lo_pt k m) (hi_pt k m) :=
              ⟨(hlo_lt_a m).le.trans hm.1.le, hm.2.le.trans (hb_lt_hi m).le⟩
            have hevC : F.eval (linePt θ h x) = ((F.eval (linePt θ h x)).re : ℂ) :=
              Complex.ext rfl (by simp [him])
            obtain ⟨j, hj⟩ := hz_surj m _ hm_icc (linePt θ h x) hevC
            refine ⟨m, j, (F.eval (linePt θ h x)).re, ⟨hm, ?_⟩, ?_⟩
            · rw [← hj]
              dsimp [linePt]
              rw [mul_right_comm, ← Complex.exp_add]; simp
            · rw [← hj]
              dsimp [linePt]
              rw [mul_right_comm, ← Complex.exp_add]; simp
          · rintro ⟨m, j, t, ⟨ht, him⟩, hre⟩
            have hline : linePt θ h x = z_br m j t := by
              have hrot : (x : ℂ) + (h : ℂ) * Complex.I = z_br m j t * Complex.exp (-(θ : ℂ) * Complex.I) :=
                Complex.ext (by simpa using hre.symm) (by simpa using him.symm)
              dsimp [linePt]
              rw [hrot, mul_left_comm, ← Complex.exp_add]; simp
            rw [hline, (hz_ev_ode m j t ⟨(hlo_lt_a m).le.trans ht.1.le, ht.2.le.trans (hb_lt_hi m).le⟩).1]
            exact ⟨rfl, m, Ioo_subset_Icc_self ht⟩
        -- Disjointness & ncard equality
        let arm_m : Fin M → Fin n → Set ℝ := fun m j =>
          (fun t => (z_br m j t * Complex.exp (-(θ : ℂ) * Complex.I)).re) ''
            {t ∈ Ioo (a_pt k m) (b_pt k m) | (z_br m j t * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}
        have harm_fin : ∀ m j, (arm_m m j).Finite := fun m j => by
          have hfin_t := (single_arc_crofton_set hn1 hFm hFd (hsub_geom m).1 (hsub_geom m).2.1
            (fun t ht => (hz_an m j).1 t ⟨(hlo_lt_a m).trans_le ht.1, ht.2.trans_lt (hb_lt_hi m)⟩)
            (fun t ht => ((hz_an m j).2 t ⟨(hlo_lt_a m).trans_le ht.1, ht.2.trans_lt (hb_lt_hi m)⟩).continuousAt.continuousWithinAt)
            (hz_an m j).2
            (fun t₁ ht₁ t₂ ht₂ heq => (hz_disj m m j j (Ioo_subset_Icc_self ht₁) (Ioo_subset_Icc_self ht₂) heq).2.2)
            (S := Rset) (fun t ht => by
              rw [(hz_ev_ode m j t ⟨(hlo_lt_a m).le.trans ht.1.le, ht.2.le.trans (hb_lt_hi m).le⟩).1]; simp [Rset])
            θ (fun h₀ => (N_Rset_finite_and_le hn1 hFm hFd hθ h₀).1)).1 h
          exact hfin_t.image _
        have harm_disj : Pairwise fun p₁ p₂ : Fin M × Fin n => Disjoint (arm_m p₁.1 p₁.2) (arm_m p₂.1 p₂.2) := by
          rintro ⟨m₁, j₁⟩ ⟨m₂, j₂⟩ hne
          rw [Set.disjoint_left]
          rintro x ⟨t₁, ⟨ht₁, him₁⟩, hre₁⟩ ⟨t₂, ⟨ht₂, him₂⟩, hre₂⟩
          have hrot1 : z_br m₁ j₁ t₁ * Complex.exp (-(θ : ℂ) * Complex.I) = (x : ℂ) + (h : ℂ) * Complex.I :=
            Complex.ext (hre₁.trans (by simp)) (him₁.trans (by simp))
          have hrot2 : z_br m₂ j₂ t₂ * Complex.exp (-(θ : ℂ) * Complex.I) = (x : ℂ) + (h : ℂ) * Complex.I :=
            Complex.ext (hre₂.trans (by simp)) (him₂.trans (by simp))
          have hz_eq := mul_right_cancel₀ (Complex.exp_ne_zero _) (hrot1.trans hrot2.symm)
          obtain ⟨hm, hj, _⟩ := hz_disj m₁ m₂ j₁ j₂ (Ioo_subset_Icc_self ht₁) (Ioo_subset_Icc_self ht₂) hz_eq
          exact hne (Prod.ext hm hj)
        have harm_card : ∀ m j, (arm_m m j).ncard =
            ({t ∈ Ioo (a_pt k m) (b_pt k m) | (z_br m j t * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard := by
          intro m j
          refine Set.ncard_image_of_injOn ?_
          rintro t₁ ⟨ht₁, him₁⟩ t₂ ⟨ht₂, him₂⟩ hre
          have hrot : z_br m j t₁ * Complex.exp (-(θ : ℂ) * Complex.I) =
              z_br m j t₂ * Complex.exp (-(θ : ℂ) * Complex.I) :=
            Complex.ext (by simpa using hre) (him₁.trans him₂.symm)
          have hz_eq := mul_right_cancel₀ (Complex.exp_ne_zero _) hrot
          exact (hz_disj m m j j (Ioo_subset_Icc_self ht₁) (Ioo_subset_Icc_self ht₂) hz_eq).2.2
        have hpair_eq : (⋃ m : Fin M, ⋃ j : Fin n, arm_m m j) =
            ⋃ p : Fin M × Fin n, arm_m p.1 p.2 := by
          ext x; simp
        dsimp only [N_fn]
        dsimp only [linePt] at hset_eq
        rw [hset_eq, hpair_eq, show (⋃ p : Fin M × Fin n, arm_m p.1 p.2) = ⋃ p ∈ (Finset.univ : Finset (Fin M × Fin n)), arm_m p.1 p.2 by simp]
        rw [ncard_iUnion_finset Finset.univ (fun p : Fin M × Fin n => arm_m p.1 p.2) harm_disj (fun p _ => harm_fin p.1 p.2)]
        rw [Fintype.sum_prod_type]
        push_cast
        exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by rw [harm_card m j]
      exact (h_crofton_sum F hFm hFd (K_set k) z_br (fun m j t => (F.derivative.eval (z_br m j t))⁻¹)
        hz_an (fun m j t₁ t₂ ht₁ ht₂ heq => (hz_disj m m j j ht₁ ht₂ heq).2.2)
        (fun m j t ht => by
          rw [(hz_ev_ode m j t ⟨(hlo_lt_a m).le.trans ht.1.le, ht.2.le.trans (hb_lt_hi m).le⟩).1]
          exact ⟨rfl, m, Ioo_subset_Icc_self ht⟩)
        (fun θ hθ h₀ => (N_Rset_finite_and_le hn1 hFm hFd hθ h₀).1.subset fun _ hx => (hK_sub_Ib k hx).1)
        hK_ae).trans (by simp_rw [norm_inv])
    -- Crofton formula for `D_fn (N_fn (P 1) (Mb_fn '' K_set k))`
    have hτ_mem3 : Complex.I * (τ : ℂ) ∈ closedBall (0 : ℂ) (3 / 10) := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hτ0.le]
      linarith
    let w_br : Fin M → Fin n → ℝ → ℂ := fun m j t => Φ (Complex.I * (τ : ℂ)) (z_br m j t)
    let w'_br : Fin M → Fin n → ℝ → ℂ := fun m j t =>
      ((1 - (Complex.I * (τ : ℂ)) * (t : ℂ)) ^ 2 * (P 1).derivative.eval (w_br m j t))⁻¹
    have hw_an : ∀ m j, (∀ t ∈ Ioo (lo_pt k m) (hi_pt k m),
        HasDerivAt (w_br m j) (w'_br m j t) t) ∧
        AnalyticOnNhd ℝ (w'_br m j) (Ioo (lo_pt k m) (hi_pt k m)) := by
      intro m j
      have hb := hΦ_branch (Complex.I * (τ : ℂ)) hτ_mem3 m j
      simpa only [w_br, w'_br, hP1_eq] using hb
    have hw_eval : ∀ m j t, t ∈ Icc (lo_pt k m) (hi_pt k m) →
        (P 1).eval (w_br m j t) = Mb_fn (t : ℂ) := by
      intro m j t ht
      rw [← hP1_eq]
      dsimp [w_br]
      rw [hΦ_eval (Complex.I * (τ : ℂ)) hτ_mem3 (z_br m j t) (hz_eval3 m j t ht),
        (hz_ev_ode m j t ht).1]
    have hw_inj : ∀ m t, t ∈ Icc (lo_pt k m) (hi_pt k m) →
        Function.Injective (fun j => w_br m j t) := by
      intro m t ht j₁ j₂ heq
      exact hz_inj m t ht (hΦ_injOn (Complex.I * (τ : ℂ)) hτ_mem3
        (hz_eval3 m j₁ t ht) (hz_eval3 m j₂ t ht) heq)
    have hw_surj : ∀ m t, t ∈ Icc (lo_pt k m) (hi_pt k m) →
        ∀ z : ℂ, (P 1).eval z = Mb_fn (t : ℂ) → ∃ j : Fin n, z = w_br m j t := by
      intro m t ht z hz
      exact roots_of_monic_eq_image hn1 hP1m hP1d (hw_inj m t ht) (fun j => hw_eval m j t ht) hz
    have hw_disj : ∀ (m₁ m₂ : Fin M) (j₁ j₂ : Fin n) {t₁ t₂ : ℝ},
        t₁ ∈ Icc (a_pt k m₁) (b_pt k m₁) → t₂ ∈ Icc (a_pt k m₂) (b_pt k m₂) →
        w_br m₁ j₁ t₁ = w_br m₂ j₂ t₂ → m₁ = m₂ ∧ j₁ = j₂ ∧ t₁ = t₂ := by
      intro m₁ m₂ j₁ j₂ t₁ t₂ ht₁ ht₂ heq
      have ht₁_icc : t₁ ∈ Icc (lo_pt k m₁) (hi_pt k m₁) :=
        ⟨(hlo_lt_a m₁).le.trans ht₁.1, ht₁.2.trans (hb_lt_hi m₁).le⟩
      have ht₂_icc : t₂ ∈ Icc (lo_pt k m₂) (hi_pt k m₂) :=
        ⟨(hlo_lt_a m₂).le.trans ht₂.1, ht₂.2.trans (hb_lt_hi m₂).le⟩
      have hev_mob : Mb_fn (t₁ : ℂ) = Mb_fn (t₂ : ℂ) := by
        rw [← hw_eval m₁ j₁ t₁ ht₁_icc, ← hw_eval m₂ j₂ t₂ ht₂_icc, heq]
      have ht₁_3 : (t₁ : ℂ) ∈ closedBall (0 : ℂ) 3 := by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]
        exact hIcc_sub_3 m₁ ht₁_icc
      have ht₂_3 : (t₂ : ℂ) ∈ closedBall (0 : ℂ) 3 := by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]
        exact hIcc_sub_3 m₂ ht₂_icc
      have ht_eqC : (t₁ : ℂ) = (t₂ : ℂ) := mobius_eval_injOn (mem_closedBall_zero_iff.mp hτ_mem3) ht₁_3 ht₂_3
        (by simpa [Mb] using show Mb τ (t₁ : ℂ) = Mb τ (t₂ : ℂ) from hev_mob)
      have ht_eq : t₁ = t₂ := Complex.ofReal_inj.mp ht_eqC
      subst ht_eq
      have hm_eq : m₁ = m₂ := by
        by_contra hne
        have h1 := (hsub_geom m₁).2.2 ht₁_icc
        have h2 := (hsub_geom m₂).2.2 ht₂_icc
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have : p ⟨m₁.1 + 1, by omega⟩ ≤ p ⟨m₂.1, by omega⟩ := p.monotone (Fin.mk_le_mk.mpr (by omega))
          linarith [h1.2, h2.1]
        · have : p ⟨m₂.1 + 1, by omega⟩ ≤ p ⟨m₁.1, by omega⟩ := p.monotone (Fin.mk_le_mk.mpr (by omega))
          linarith [h2.2, h1.1]
      subst hm_eq
      exact ⟨rfl, hw_inj m₁ t₁ ht₁_icc heq, rfl⟩
    have hDP_eq : D_fn (N_fn (P 1) (Mb_fn '' K_set k)) =
        ∑ m : Fin M, ∑ j : Fin n, ∫ t in (a_pt k m)..(b_pt k m), ‖w'_br m j t‖ := by
      let Z_P1 : Finset ℂ := E_pts.biUnion fun t => (P 1 - C (Mb_fn (t : ℂ))).roots.toFinset
      have hKP_ae : ∀ θ ∈ U_theta n, N_fn (P 1) (Mb_fn '' K_set k) θ =ᵐ[volume] fun h =>
          ∑ m : Fin M, ∑ j : Fin n,
            (({t ∈ Ioo (a_pt k m) (b_pt k m) | (w_br m j t * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard : ℝ) := by
        intro θ hθ
        let bad_h : Finset ℝ := Z_P1.image fun z => (z * Complex.exp (-(θ : ℂ) * Complex.I)).im
        refine eventuallyEq_iff_exists_mem.mpr ⟨(bad_h : Set ℝ)ᶜ, mem_ae_iff.mpr (by
          rw [compl_compl]; exact bad_h.finite_toSet.measure_zero _), fun h hh => ?_⟩
        have hh_nmem : h ∉ bad_h := hh
        have hnone : ∀ x : ℝ, (P 1).eval (linePt θ h x) ∉ Mb_fn '' (K_set k \ K_open) := by
          rintro x ⟨w, hw, hw_eq⟩
          obtain ⟨t, ht_E, ht_eq⟩ := hK_diff_sub hw
          have hz_mem : linePt θ h x ∈ Z_P1 := by
            rw [Finset.mem_biUnion]
            refine ⟨t, Finset.mem_coe.mp ht_E, ?_⟩
            rw [Multiset.mem_toFinset, Polynomial.mem_roots]
            · simp [hw_eq, ht_eq]
            · exact (hP1m.sub_of_left (Polynomial.degree_C_le.trans_lt (by
                rw [Polynomial.degree_eq_natDegree hP1m.ne_zero, hP1d]; exact_mod_cast hn0))).ne_zero
          apply hh_nmem
          rw [Finset.mem_image]
          refine ⟨linePt θ h x, hz_mem, ?_⟩
          dsimp [linePt]
          rw [mul_right_comm, ← Complex.exp_add]
          simp
        have hset_eq : {x : ℝ | (P 1).eval (linePt θ h x) ∈ Mb_fn '' K_set k} =
            ⋃ m : Fin M, ⋃ j : Fin n,
              (fun t => (w_br m j t * Complex.exp (-(θ : ℂ) * Complex.I)).re) ''
                {t ∈ Ioo (a_pt k m) (b_pt k m) | (w_br m j t * Complex.exp (-(θ : ℂ) * Complex.I)).im = h} := by
          ext x
          simp only [mem_setOf_eq, mem_iUnion, mem_image]
          constructor
          · rintro ⟨w, hw_K, hw_eq⟩
            have hw_open : w ∈ K_open := by
              by_contra hnot
              exact hnone x ⟨w, ⟨hw_K, hnot⟩, hw_eq⟩
            rcases hw_open with ⟨him, m, hm⟩
            have hm_icc : w.re ∈ Icc (lo_pt k m) (hi_pt k m) :=
              ⟨(hlo_lt_a m).le.trans hm.1.le, hm.2.le.trans (hb_lt_hi m).le⟩
            have hw_eqC : w = (w.re : ℂ) := Complex.ext rfl (by simp [him])
            have hevC : (P 1).eval (linePt θ h x) = Mb_fn (w.re : ℂ) := by
              exact hw_eq.symm.trans (congrArg Mb_fn hw_eqC)
            obtain ⟨j, hj⟩ := hw_surj m w.re hm_icc (linePt θ h x) hevC
            refine ⟨m, j, w.re, ⟨hm, ?_⟩, ?_⟩
            · rw [← hj]; dsimp [linePt]; rw [mul_right_comm, ← Complex.exp_add]; simp
            · rw [← hj]; dsimp [linePt]; rw [mul_right_comm, ← Complex.exp_add]; simp
          · rintro ⟨m, j, t, ⟨ht, him⟩, hre⟩
            have hline : linePt θ h x = w_br m j t := by
              have hrot : (x : ℂ) + (h : ℂ) * Complex.I = w_br m j t * Complex.exp (-(θ : ℂ) * Complex.I) :=
                Complex.ext (by simpa using hre.symm) (by simpa using him.symm)
              dsimp [linePt]; rw [hrot, mul_left_comm, ← Complex.exp_add]; simp
            rw [hline, hw_eval m j t ⟨(hlo_lt_a m).le.trans ht.1.le, ht.2.le.trans (hb_lt_hi m).le⟩]
            exact ⟨(t : ℂ), ⟨rfl, m, Ioo_subset_Icc_self ht⟩, rfl⟩
        let arm_m : Fin M → Fin n → Set ℝ := fun m j =>
          (fun t => (w_br m j t * Complex.exp (-(θ : ℂ) * Complex.I)).re) ''
            {t ∈ Ioo (a_pt k m) (b_pt k m) | (w_br m j t * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}
        have harm_fin : ∀ m j, (arm_m m j).Finite := fun m j => by
          have hfin_t := (single_arc_crofton_set hn1 hP1m hP1d (hsub_geom m).1 (hsub_geom m).2.1
            (fun t ht => (hw_an m j).1 t ⟨(hlo_lt_a m).trans_le ht.1, ht.2.trans_lt (hb_lt_hi m)⟩)
            (fun t ht => ((hw_an m j).2 t ⟨(hlo_lt_a m).trans_le ht.1, ht.2.trans_lt (hb_lt_hi m)⟩).continuousAt.continuousWithinAt)
            (hw_an m j).2
            (fun t₁ ht₁ t₂ ht₂ heq => (hw_disj m m j j (Ioo_subset_Icc_self ht₁) (Ioo_subset_Icc_self ht₂) heq).2.2)
            (S := Mb_fn '' K_set k) (fun t ht => by
              rw [hw_eval m j t ⟨(hlo_lt_a m).le.trans ht.1.le, ht.2.le.trans (hb_lt_hi m).le⟩]
              exact ⟨(t : ℂ), ⟨rfl, m, Ioo_subset_Icc_self ht⟩, rfl⟩)
            θ (fun h₀ => ((N_Mb_Rset_finite_and_le hτ0 hn1 hP1m hP1d θ h₀).1.subset fun x hx => by
              rcases hx with ⟨w, hw, hwe⟩; exact ⟨w, (hK_sub_Ib k hw).1, hwe⟩))).1 h
          exact hfin_t.image _
        have harm_disj : Pairwise fun p₁ p₂ : Fin M × Fin n => Disjoint (arm_m p₁.1 p₁.2) (arm_m p₂.1 p₂.2) := by
          rintro ⟨m₁, j₁⟩ ⟨m₂, j₂⟩ hne
          rw [Set.disjoint_left]
          rintro x ⟨t₁, ⟨ht₁, him₁⟩, hre₁⟩ ⟨t₂, ⟨ht₂, him₂⟩, hre₂⟩
          have hrot1 : w_br m₁ j₁ t₁ * Complex.exp (-(θ : ℂ) * Complex.I) = (x : ℂ) + (h : ℂ) * Complex.I :=
            Complex.ext (hre₁.trans (by simp)) (him₁.trans (by simp))
          have hrot2 : w_br m₂ j₂ t₂ * Complex.exp (-(θ : ℂ) * Complex.I) = (x : ℂ) + (h : ℂ) * Complex.I :=
            Complex.ext (hre₂.trans (by simp)) (him₂.trans (by simp))
          have hw_eq := mul_right_cancel₀ (Complex.exp_ne_zero _) (hrot1.trans hrot2.symm)
          obtain ⟨hm, hj, _⟩ := hw_disj m₁ m₂ j₁ j₂ (Ioo_subset_Icc_self ht₁) (Ioo_subset_Icc_self ht₂) hw_eq
          exact hne (Prod.ext hm hj)
        have harm_card : ∀ m j, (arm_m m j).ncard =
            ({t ∈ Ioo (a_pt k m) (b_pt k m) | (w_br m j t * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard := by
          intro m j
          refine Set.ncard_image_of_injOn ?_
          rintro t₁ ⟨ht₁, him₁⟩ t₂ ⟨ht₂, him₂⟩ hre
          have hrot : w_br m j t₁ * Complex.exp (-(θ : ℂ) * Complex.I) =
              w_br m j t₂ * Complex.exp (-(θ : ℂ) * Complex.I) :=
            Complex.ext (by simpa using hre) (him₁.trans him₂.symm)
          have hw_eq := mul_right_cancel₀ (Complex.exp_ne_zero _) hrot
          exact (hw_disj m m j j (Ioo_subset_Icc_self ht₁) (Ioo_subset_Icc_self ht₂) hw_eq).2.2
        have hpair_eq : (⋃ m : Fin M, ⋃ j : Fin n, arm_m m j) =
            ⋃ p : Fin M × Fin n, arm_m p.1 p.2 := by ext x; simp
        dsimp only [N_fn]
        dsimp only [linePt] at hset_eq
        rw [hset_eq, hpair_eq, show (⋃ p : Fin M × Fin n, arm_m p.1 p.2) = ⋃ p ∈ (Finset.univ : Finset (Fin M × Fin n)), arm_m p.1 p.2 by simp]
        rw [ncard_iUnion_finset Finset.univ (fun p : Fin M × Fin n => arm_m p.1 p.2) harm_disj (fun p _ => harm_fin p.1 p.2)]
        rw [Fintype.sum_prod_type]
        push_cast
        exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by rw [harm_card m j]
      exact h_crofton_sum (P 1) hP1m hP1d (Mb_fn '' K_set k) w_br w'_br
        hw_an (fun m j t₁ t₂ ht₁ ht₂ heq => (hw_disj m m j j ht₁ ht₂ heq).2.2)
        (fun m j t ht => by
          rw [hw_eval m j t ⟨(hlo_lt_a m).le.trans ht.1.le, ht.2.le.trans (hb_lt_hi m).le⟩]
          exact ⟨(t : ℂ), ⟨rfl, m, Ioo_subset_Icc_self ht⟩, rfl⟩)
        (fun θ _ h₀ => (N_Mb_Rset_finite_and_le hτ0 hn1 hP1m hP1d θ h₀).1.subset fun x ⟨w, hw, hwe⟩ =>
          ⟨w, (hK_sub_Ib k hw).1, hwe⟩)
        hKP_ae
    -- Express `‖g_fn (z_br m j t) β‖ * ‖F'‖⁻¹` cleanly
    have hg_norm_beta : ∀ β ∈ closedBall (0 : ℂ) (3 / 10), ∀ m j t,
        t ∈ Icc (a_pt k m) (b_pt k m) →
        ‖g_fn (z_br m j t) β‖ * ‖F.derivative.eval (z_br m j t)‖⁻¹ =
          ‖((1 - β * (t : ℂ)) ^ 2 * (polyOf (a β)).derivative.eval (Φ β (z_br m j t)))⁻¹‖ := by
      intro β _ m j t ht
      have ht_icc : t ∈ Icc (lo_pt k m) (hi_pt k m) :=
        ⟨(hlo_lt_a m).le.trans ht.1, ht.2.trans (hb_lt_hi m).le⟩
      have hFz_ne : F.derivative.eval (z_br m j t) ≠ 0 :=
        hreg_Icc m t ht_icc _ (hz_ev_ode m j t ht_icc).1
      dsimp [g_fn]
      rw [(hz_ev_ode m j t ht_icc).1, norm_div, norm_inv]
      have hpos : 0 < ‖F.derivative.eval (z_br m j t)‖ := norm_pos_iff.mpr hFz_ne
      field_simp [hpos.ne']
    have hdiff_eq : D_fn (N_fn (P 1) (Mb_fn '' K_set k)) - D_fn (N_fn F (K_set k)) =
        ∑ m : Fin M, ∑ j : Fin n, ∫ t in (a_pt k m)..(b_pt k m),
          (‖g_fn (z_br m j t) (Complex.I * (τ : ℂ))‖ - 1) * ‖F.derivative.eval (z_br m j t)‖⁻¹ := by
      rw [hDP_eq, hDF_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hw_cont : ContinuousOn (fun t => ‖w'_br m j t‖) (uIcc (a_pt k m) (b_pt k m)) := by
        rw [uIcc_of_le (hsub_geom m).1.le]
        exact ((hw_an m j).2.continuousOn.mono fun t ht =>
          ⟨(hlo_lt_a m).trans_le ht.1, ht.2.trans_lt (hb_lt_hi m)⟩).norm
      have hz_cont : ContinuousOn (fun t => ‖F.derivative.eval (z_br m j t)‖⁻¹)
          (uIcc (a_pt k m) (b_pt k m)) := by
        rw [uIcc_of_le (hsub_geom m).1.le]
        exact ((hz_an m j).2.continuousOn.mono fun t ht =>
          ⟨(hlo_lt_a m).trans_le ht.1, ht.2.trans_lt (hb_lt_hi m)⟩).norm.congr fun t _ => (norm_inv _).symm
      rw [← intervalIntegral.integral_sub hw_cont.intervalIntegrable hz_cont.intervalIntegrable]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (hsub_geom m).1.le] at ht
      have hwb : ‖w'_br m j t‖ =
          ‖g_fn (z_br m j t) (Complex.I * (τ : ℂ))‖ * ‖F.derivative.eval (z_br m j t)‖⁻¹ := by
        rw [hg_norm_beta (Complex.I * (τ : ℂ)) hτ_mem3 m j t ht]
        dsimp [w'_br, w_br]
        rw [hP1_eq]
      rw [hwb]
      ring
    -- Apply pointwise Parseval & swap integrals over `(t, φ)`
    let β_c : ℝ → ℂ := fun φ => (1 / 4 : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
    have hβ_mem : ∀ φ : ℝ, β_c φ ∈ closedBall (0 : ℂ) (3 / 10) := fun φ => by
      rw [mem_closedBall_zero_iff]
      dsimp [β_c]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      norm_num
    have hG_cont : ∀ m j, ContinuousOn (fun p : ℝ × ℝ =>
        ‖g_fn (z_br m j p.1) (β_c p.2)‖ * ‖F.derivative.eval (z_br m j p.1)‖⁻¹)
        (Icc (a_pt k m) (b_pt k m) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
      intro m j
      let G₀ : ℝ × ℝ → ℝ := fun p =>
        ‖((1 - β_c p.2 * (p.1 : ℂ)) ^ 2 * (polyOf (a (β_c p.2))).derivative.eval (Φ (β_c p.2) (z_br m j p.1)))⁻¹‖
      have hG₀_eq : Set.EqOn (fun p : ℝ × ℝ =>
          ‖g_fn (z_br m j p.1) (β_c p.2)‖ * ‖F.derivative.eval (z_br m j p.1)‖⁻¹)
          G₀ (Icc (a_pt k m) (b_pt k m) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := fun ⟨t, φ⟩ ⟨ht, _⟩ =>
        hg_norm_beta (β_c φ) (hβ_mem φ) m j t ht
      refine ContinuousOn.congr ?_ hG₀_eq
      have hden_ne : ∀ p ∈ Icc (a_pt k m) (b_pt k m) ×ˢ Icc (0 : ℝ) (2 * Real.pi),
          (1 - β_c p.2 * (p.1 : ℂ)) ^ 2 *
            (polyOf (a (β_c p.2))).derivative.eval (Φ (β_c p.2) (z_br m j p.1)) ≠ 0 := by
        rintro ⟨t, φ⟩ ⟨ht, _⟩
        have ht_icc : t ∈ Icc (lo_pt k m) (hi_pt k m) :=
          ⟨(hlo_lt_a m).le.trans ht.1, ht.2.trans (hb_lt_hi m).le⟩
        have ht3 : ‖(t : ℂ)‖ ≤ 3 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact hIcc_sub_3 m ht_icc
        have h1 : 1 - β_c φ * (t : ℂ) ≠ 0 :=
          norm_ne_zero_iff.mp (by linarith [(norm_mobius_eval_le_30 (mem_closedBall_zero_iff.mp (hβ_mem φ)) ht3).1])
        have h2 := hΦ_deriv_ne0 (β_c φ) (hβ_mem φ) (z_br m j t) (hz_eval3 m j t ht_icc)
          (hz_reg_cv m j t ht_icc)
        exact mul_ne_zero (pow_ne_zero 2 h1) h2
      have hΦ_joint : ContinuousOn (fun p : ℝ × ℝ => Φ (β_c p.2) (z_br m j p.1))
          (Icc (a_pt k m) (b_pt k m) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
        rw [Metric.continuousOn_iff]
        rintro ⟨t₁, φ₁⟩ ⟨ht₁, _⟩ η hη
        have hzc : ContinuousWithinAt (z_br m j) (Icc (a_pt k m) (b_pt k m)) t₁ :=
          ((hz_ev_ode m j t₁ ⟨(hlo_lt_a m).le.trans ht₁.1, ht₁.2.trans (hb_lt_hi m).le⟩).2.continuousWithinAt).mono
            fun r hr => ⟨(hlo_lt_a m).le.trans hr.1, hr.2.trans (hb_lt_hi m).le⟩
        have hβc : ContinuousWithinAt β_c (Icc (0 : ℝ) (2 * Real.pi)) φ₁ :=
          (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).continuousWithinAt
        rw [Metric.continuousWithinAt_iff] at hzc hβc
        let C₁ := Real.exp (K_w : ℝ) + 1
        let C₂ := (gronwallBound 0 (K_w : ℝ) C_β 1) + 1
        have hC₁_pos : 0 < C₁ := by positivity
        have hC₂_nn : 0 ≤ gronwallBound 0 (K_w : ℝ) C_β 1 := by
          by_cases hKw0 : (K_w : ℝ) = 0
          · simp only [gronwallBound_K0, hKw0]; positivity
          · simp only [gronwallBound_of_K_ne_0 hKw0, zero_mul, zero_add]
            have hexp : 0 ≤ Real.exp ((K_w : ℝ) * 1) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
            exact mul_nonneg (div_nonneg (by positivity : 0 ≤ C_β) K_w.coe_nonneg) hexp
        have hC₂_pos : 0 < C₂ := add_pos_of_nonneg_of_pos hC₂_nn one_pos
        obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := hzc (η / (2 * C₁)) (div_pos hη (mul_pos two_pos hC₁_pos))
        obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := hβc (η / (2 * C₂)) (div_pos hη (mul_pos two_pos hC₂_pos))
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨t, φ⟩ ⟨ht, hφ⟩ hdist => ?_⟩
        change max (dist t t₁) (dist φ φ₁) < min δ₁ δ₂ at hdist
        have hdt : dist t t₁ < δ₁ := (le_max_left _ _).trans_lt (hdist.trans_le (min_le_left _ _))
        have hdφ : dist φ φ₁ < δ₂ := (le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _))
        have ht_icc : t ∈ Icc (lo_pt k m) (hi_pt k m) :=
          ⟨(hlo_lt_a m).le.trans ht.1, ht.2.trans (hb_lt_hi m).le⟩
        have ht₁_icc : t₁ ∈ Icc (lo_pt k m) (hi_pt k m) :=
          ⟨(hlo_lt_a m).le.trans ht₁.1, ht₁.2.trans (hb_lt_hi m).le⟩
        have hlip1 := hΦ_lip_z (β_c φ) (hβ_mem φ) (z_br m j t) (z_br m j t₁)
          (hz_eval3 m j t ht_icc) (hz_eval3 m j t₁ ht₁_icc)
        have hlip2 := hΦ_lip_β (β_c φ) (hβ_mem φ) (β_c φ₁) (hβ_mem φ₁)
          (z_br m j t₁) (hz_eval3 m j t₁ ht₁_icc)
        have hd1 := hδ₁_spec ht hdt
        have hd2 := hδ₂_spec hφ hdφ
        rw [dist_eq_norm] at hd1 hd2 ⊢
        calc ‖Φ (β_c φ) (z_br m j t) - Φ (β_c φ₁) (z_br m j t₁)‖
            ≤ ‖Φ (β_c φ) (z_br m j t) - Φ (β_c φ) (z_br m j t₁)‖ +
              ‖Φ (β_c φ) (z_br m j t₁) - Φ (β_c φ₁) (z_br m j t₁)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ Real.exp (K_w : ℝ) * ‖z_br m j t - z_br m j t₁‖ +
              (gronwallBound 0 (K_w : ℝ) C_β 1) * ‖β_c φ - β_c φ₁‖ := add_le_add hlip1 hlip2
          _ ≤ C₁ * ‖z_br m j t - z_br m j t₁‖ + C₂ * ‖β_c φ - β_c φ₁‖ := by
              gcongr <;> [exact le_add_of_le_of_nonneg le_rfl zero_le_one; exact le_add_of_le_of_nonneg le_rfl zero_le_one]
          _ < C₁ * (η / (2 * C₁)) + C₂ * (η / (2 * C₂)) :=
              add_lt_add (mul_lt_mul_of_pos_left hd1 hC₁_pos) (mul_lt_mul_of_pos_left hd2 hC₂_pos)
          _ = η := by field_simp [hC₁_pos.ne', hC₂_pos.ne']; ring
      have hβ_cont_p : ContinuousOn (fun p : ℝ × ℝ => β_c p.2)
          (Icc (a_pt k m) (b_pt k m) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
        (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).continuousOn.comp
          continuousOn_snd fun p hp => hp.2
      have ha_cont_p : ContinuousOn (fun p : ℝ × ℝ => a (β_c p.2))
          (Icc (a_pt k m) (b_pt k m) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
        ha_cont3.comp hβ_cont_p fun p _ => hβ_mem p.2
      have hPderiv_cont : ContinuousOn (fun p : ℝ × ℝ =>
          (polyOf (a (β_c p.2))).derivative.eval (Φ (β_c p.2) (z_br m j p.1)))
          (Icc (a_pt k m) (b_pt k m) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
        have hev : (fun p : ℝ × ℝ => (polyOf (a (β_c p.2))).derivative.eval (Φ (β_c p.2) (z_br m j p.1))) =
            fun p => (n : ℂ) * Φ (β_c p.2) (z_br m j p.1) ^ (n - 1) +
              ∑ i : Fin (n - 1), a (β_c p.2) i * ((i : ℕ) : ℂ) * Φ (β_c p.2) (z_br m j p.1) ^ ((i : ℕ) - 1) := by
          ext p
          have hev0 : polyOf (a (β_c p.2)) = X ^ n + ∑ i : Fin (n - 1), C (a (β_c p.2) i) * X ^ (i : ℕ) := rfl
          rw [hev0, derivative_add, derivative_X_pow]
          simp only [eval_add, eval_mul, eval_natCast, eval_C, eval_pow, eval_X, derivative_sum, eval_finsetSum, derivative_C_mul_X_pow]
        rw [hev]
        refine (continuousOn_const.mul (hΦ_joint.pow _)).add
          (continuousOn_finsetSum Finset.univ fun i _ => ?_)
        have hai : ContinuousOn (fun p : ℝ × ℝ => a (β_c p.2) i)
            (Icc (a_pt k m) (b_pt k m) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
          (continuous_apply i).continuousOn.comp ha_cont_p fun _ _ => Set.mem_univ _
        exact (hai.mul continuousOn_const).mul (hΦ_joint.pow _)
      have h1_cont : ContinuousOn (fun p : ℝ × ℝ =>
          (1 - β_c p.2 * (p.1 : ℂ)) ^ 2 *
            (polyOf (a (β_c p.2))).derivative.eval (Φ (β_c p.2) (z_br m j p.1)))
          (Icc (a_pt k m) (b_pt k m) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
        (((continuousOn_const.sub (hβ_cont_p.mul (Complex.continuous_ofReal.continuousOn.comp continuousOn_fst fun _ _ => Set.mem_univ _))).pow 2).mul
          hPderiv_cont)
      exact (h1_cont.inv₀ hden_ne).norm
    have hG_int_prod : ∀ m j, IntegrableOn (fun p : ℝ × ℝ =>
        ‖g_fn (z_br m j p.1) (β_c p.2)‖ * ‖F.derivative.eval (z_br m j p.1)‖⁻¹)
        (uIoc (a_pt k m) (b_pt k m) ×ˢ uIoc (0 : ℝ) (2 * Real.pi)) := fun m j => by
      rw [uIoc_of_le (hsub_geom m).1.le, uIoc_of_le Real.two_pi_pos.le]
      exact ((hG_cont m j).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hparseval_step : D_fn (N_fn (P 1) (Mb_fn '' K_set k)) - D_fn (N_fn F (K_set k)) ≤
        (e_cs + e_cs ^ 2) * (2 * Real.pi)⁻¹ *
          ∫ φ in (0 : ℝ)..(2 * Real.pi), ∑ m : Fin M, ∑ j : Fin n,
            ∫ t in (a_pt k m)..(b_pt k m),
              ‖g_fn (z_br m j t) (β_c φ)‖ * ‖F.derivative.eval (z_br m j t)‖⁻¹ := by
      have hpt_int : ∀ m j,
          ∫ t in (a_pt k m)..(b_pt k m),
            (‖g_fn (z_br m j t) (Complex.I * (τ : ℂ))‖ - 1) * ‖F.derivative.eval (z_br m j t)‖⁻¹ ≤
          (e_cs + e_cs ^ 2) * (2 * Real.pi)⁻¹ *
            ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in (a_pt k m)..(b_pt k m),
              ‖g_fn (z_br m j t) (β_c φ)‖ * ‖F.derivative.eval (z_br m j t)‖⁻¹ := by
        intro m j
        have hLHS_int : IntervalIntegrable (fun t =>
            (‖g_fn (z_br m j t) (Complex.I * (τ : ℂ))‖ - 1) * ‖F.derivative.eval (z_br m j t)‖⁻¹)
            volume (a_pt k m) (b_pt k m) := by
          have hw_cont : ContinuousOn (fun t => ‖w'_br m j t‖) (uIcc (a_pt k m) (b_pt k m)) := by
            rw [uIcc_of_le (hsub_geom m).1.le]
            exact ((hw_an m j).2.continuousOn.mono fun t ht =>
              ⟨(hlo_lt_a m).trans_le ht.1, ht.2.trans_lt (hb_lt_hi m)⟩).norm
          have hz_cont : ContinuousOn (fun t => ‖F.derivative.eval (z_br m j t)‖⁻¹)
              (uIcc (a_pt k m) (b_pt k m)) := by
            rw [uIcc_of_le (hsub_geom m).1.le]
            exact ((hz_an m j).2.continuousOn.mono fun t ht =>
              ⟨(hlo_lt_a m).trans_le ht.1, ht.2.trans_lt (hb_lt_hi m)⟩).norm.congr fun t _ => (norm_inv _).symm
          have hsub :=
            (hw_cont.intervalIntegrable (μ := volume)).sub (hz_cont.intervalIntegrable (μ := volume))
          refine hsub.congr_ae ?_
          rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc,
            uIoc_of_le (hsub_geom m).1.le]
          refine ae_of_all volume fun t ht => ?_
          have hwb : ‖w'_br m j t‖ =
              ‖g_fn (z_br m j t) (Complex.I * (τ : ℂ))‖ * ‖F.derivative.eval (z_br m j t)‖⁻¹ := by
            rw [hg_norm_beta (Complex.I * (τ : ℂ)) hτ_mem3 m j t (Ioc_subset_Icc_self ht)]
            dsimp [w'_br, w_br]; rw [hP1_eq]
          rw [hwb]; ring
        have hG_int_m : Integrable (fun p : ℝ × ℝ =>
            ‖g_fn (z_br m j p.1) (β_c p.2)‖ * ‖F.derivative.eval (z_br m j p.1)‖⁻¹)
            ((volume.restrict (uIoc (a_pt k m) (b_pt k m))).prod (volume.restrict (uIoc (0 : ℝ) (2 * Real.pi)))) := by
          rw [Measure.prod_restrict]
          exact hG_int_prod m j
        have hRHS_int : IntervalIntegrable (fun t => (e_cs + e_cs ^ 2) * (2 * Real.pi)⁻¹ *
            ∫ φ in (0 : ℝ)..(2 * Real.pi),
              ‖g_fn (z_br m j t) (β_c φ)‖ * ‖F.derivative.eval (z_br m j t)‖⁻¹)
            volume (a_pt k m) (b_pt k m) := by
          have hi : IntegrableOn (fun t => ∫ φ in (0 : ℝ)..(2 * Real.pi),
              ‖g_fn (z_br m j t) (β_c φ)‖ * ‖F.derivative.eval (z_br m j t)‖⁻¹)
              (uIoc (a_pt k m) (b_pt k m)) := by
            have hip := hG_int_m.integral_prod_left
            rw [uIoc_of_le Real.two_pi_pos.le] at hip
            simp_rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le] at hip
            exact hip
          exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hsub_geom m).1.le).mpr
            (by rwa [uIoc_of_le (hsub_geom m).1.le] at hi)).const_mul _
        have hmono := intervalIntegral.integral_mono_on (hsub_geom m).1.le hLHS_int hRHS_int fun t ht => by
          have ht_icc : t ∈ Icc (lo_pt k m) (hi_pt k m) :=
            ⟨(hlo_lt_a m).le.trans ht.1, ht.2.trans (hb_lt_hi m).le⟩
          have hp := hparseval_pt (z_br m j t) (hz_eval3 m j t ht_icc) (hz_reg_cv m j t ht_icc)
          have hmul := mul_le_mul_of_nonneg_right hp
            (inv_nonneg.mpr (norm_nonneg (F.derivative.eval (z_br m j t))))
          dsimp only [β_c]
          rw [mul_assoc, ← intervalIntegral.integral_mul_const] at hmul
          exact hmul
        have hswap : (∫ t in (a_pt k m)..(b_pt k m), ∫ φ in (0 : ℝ)..(2 * Real.pi),
              ‖g_fn (z_br m j t) (β_c φ)‖ * ‖F.derivative.eval (z_br m j t)‖⁻¹) =
            ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in (a_pt k m)..(b_pt k m),
              ‖g_fn (z_br m j t) (β_c φ)‖ * ‖F.derivative.eval (z_br m j t)‖⁻¹ := by
          simp_rw [intervalIntegral.integral_of_le (hsub_geom m).1.le,
            intervalIntegral.integral_of_le Real.two_pi_pos.le]
          rw [uIoc_of_le (hsub_geom m).1.le, uIoc_of_le Real.two_pi_pos.le] at hG_int_m
          exact integral_integral_swap hG_int_m
        rw [intervalIntegral.integral_const_mul, hswap] at hmono
        exact hmono
      have hφ_int : ∀ m j, IntervalIntegrable (fun φ => ∫ t in (a_pt k m)..(b_pt k m),
          ‖g_fn (z_br m j t) (β_c φ)‖ * ‖F.derivative.eval (z_br m j t)‖⁻¹) volume 0 (2 * Real.pi) := by
        intro m j
        have hG_int_m : Integrable (fun p : ℝ × ℝ =>
            ‖g_fn (z_br m j p.1) (β_c p.2)‖ * ‖F.derivative.eval (z_br m j p.1)‖⁻¹)
            ((volume.restrict (uIoc (a_pt k m) (b_pt k m))).prod (volume.restrict (uIoc (0 : ℝ) (2 * Real.pi)))) := by
          rw [Measure.prod_restrict]; exact hG_int_prod m j
        have hip := hG_int_m.integral_prod_right
        rw [uIoc_of_le Real.two_pi_pos.le, uIoc_of_le (hsub_geom m).1.le] at hip
        have hip' : IntegrableOn (fun φ => ∫ t in (a_pt k m)..(b_pt k m),
            ‖g_fn (z_br m j t) (β_c φ)‖ * ‖F.derivative.eval (z_br m j t)‖⁻¹) (Ioc 0 (2 * Real.pi)) := by
          simp_rw [← intervalIntegral.integral_of_le (hsub_geom m).1.le] at hip
          exact hip
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr hip'
      rw [hdiff_eq]
      calc ∑ m : Fin M, ∑ j : Fin n, ∫ t in (a_pt k m)..(b_pt k m),
            (‖g_fn (z_br m j t) (Complex.I * (τ : ℂ))‖ - 1) * ‖F.derivative.eval (z_br m j t)‖⁻¹
          ≤ ∑ m : Fin M, ∑ j : Fin n, (e_cs + e_cs ^ 2) * (2 * Real.pi)⁻¹ *
              ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in (a_pt k m)..(b_pt k m),
                ‖g_fn (z_br m j t) (β_c φ)‖ * ‖F.derivative.eval (z_br m j t)‖⁻¹ :=
            Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun j _ => hpt_int m j
        _ = (e_cs + e_cs ^ 2) * (2 * Real.pi)⁻¹ *
              ∑ m : Fin M, ∑ j : Fin n, ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in (a_pt k m)..(b_pt k m),
                ‖g_fn (z_br m j t) (β_c φ)‖ * ‖F.derivative.eval (z_br m j t)‖⁻¹ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum]
        _ = (e_cs + e_cs ^ 2) * (2 * Real.pi)⁻¹ *
              ∫ φ in (0 : ℝ)..(2 * Real.pi), ∑ m : Fin M, ∑ j : Fin n,
                ∫ t in (a_pt k m)..(b_pt k m),
                  ‖g_fn (z_br m j t) (β_c φ)‖ * ‖F.derivative.eval (z_br m j t)‖⁻¹ := by
            congr 1
            symm
            exact (intervalIntegral.integral_finsetSum
              (f := fun m φ => ∑ j : Fin n, ∫ t in (a_pt k m)..(b_pt k m),
                ‖g_fn (z_br m j t) (β_c φ)‖ * ‖F.derivative.eval (z_br m j t)‖⁻¹)
              fun m _ => by
                rw [show (fun φ => ∑ j : Fin n, ∫ t in (a_pt k m)..(b_pt k m),
                      ‖g_fn (z_br m j t) (β_c φ)‖ * ‖F.derivative.eval (z_br m j t)‖⁻¹) =
                    (∑ j : Fin n, fun φ => ∫ t in (a_pt k m)..(b_pt k m),
                      ‖g_fn (z_br m j t) (β_c φ)‖ * ‖F.derivative.eval (z_br m j t)‖⁻¹) by ext φ; simp]
                exact IntervalIntegrable.sum Finset.univ fun j _ => hφ_int m j).trans
              (Finset.sum_congr rfl fun m _ =>
                intervalIntegral.integral_finsetSum
                  (f := fun j φ => ∫ t in (a_pt k m)..(b_pt k m),
                    ‖g_fn (z_br m j t) (β_c φ)‖ * ‖F.derivative.eval (z_br m j t)‖⁻¹)
                  fun j _ => hφ_int m j)
    -- Bound each slice `φ ∈ Ioo 0 (2π)` with `sin φ ≠ 0` by H2 on the rescaled circle polynomial `Q_β`
    have hslice_H2 : ∀ φ ∈ Ioo (0 : ℝ) (2 * Real.pi), Real.sin φ ≠ 0 →
        ∑ m : Fin M, ∑ j : Fin n, ∫ t in (a_pt k m)..(b_pt k m),
          ‖g_fn (z_br m j t) (β_c φ)‖ * ‖F.derivative.eval (z_br m j t)‖⁻¹ ≤
        (2 * Real.pi + 2 * (n : ℝ)) * (2 / |Real.sin φ|) ^ (1 / (n : ℝ)) := by
      intro φ hφ hsin_ne
      let β : ℂ := β_c φ
      have hβ_cb : β ∈ closedBall (0 : ℂ) (3 / 10) := hβ_mem φ
      have hβ11 : β ∈ closedBall (0 : ℂ) (11 / 20) := closedBall_subset_closedBall (by norm_num) hβ_cb
      have hβ_im : β.im ≠ 0 := by
        have him : β.im = (1 / 4 : ℝ) * Real.sin φ := by
          dsimp [β, β_c]
          rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im]
          ring
        rw [him]
        exact mul_ne_zero (by norm_num) hsin_ne
      have hT_eq : (2 * |β.im|)⁻¹ = 2 / |Real.sin φ| := by
        have him : β.im = (1 / 4 : ℝ) * Real.sin φ := by
          dsimp [β, β_c]
          rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im]
          ring
        rw [him, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        have hs_pos : 0 < |Real.sin φ| := abs_pos.mpr hsin_ne
        field_simp [hs_pos.ne']
        ring
      let T : ℝ := 2 / |Real.sin φ|
      have hT_pos : 0 < T := div_pos two_pos (abs_pos.mpr hsin_ne)
      let r : ℝ := T ^ (1 / (n : ℝ))
      have hr_pos : 0 < r := Real.rpow_pos_of_pos hT_pos _
      have hr_pow : r ^ n = T := by
        dsimp [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
        rw [one_div_mul_cancel hn_ne, Real.rpow_one]
      let w₀ : ℂ := (star β - β)⁻¹
      let P_β : ℂ[X] := polyOf (a β)
      let Q_β : ℂ[X] := C (T⁻¹ : ℂ) * ((P_β - C w₀).comp (C (r : ℂ) * X))
      have hPβ_m : P_β.Monic := monic_polyOf hn2 (a β)
      have hPβ_d : P_β.natDegree = n := natDegree_polyOf hn2 (a β)
      have hsub_d : (P_β - C w₀).natDegree = n := by rw [Polynomial.natDegree_sub_C, hPβ_d]
      have hsub_m : (P_β - C w₀).Monic := hPβ_m.sub_of_left (Polynomial.degree_C_le.trans_lt (by
        rw [Polynomial.degree_eq_natDegree hPβ_m.ne_zero, hPβ_d]; exact_mod_cast hn0))
      have hql_d : (C (r : ℂ) * X).natDegree = 1 := by
        rw [Polynomial.natDegree_C_mul (Complex.ofReal_ne_zero.mpr hr_pos.ne'), Polynomial.natDegree_X]
      have hql_lc : (C (r : ℂ) * X).leadingCoeff = (r : ℂ) := by
        rw [Polynomial.leadingCoeff, hql_d, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one]
      have hQβ_d : Q_β.natDegree = n := by
        dsimp [Q_β]
        rw [Polynomial.natDegree_C_mul (by push_cast; exact inv_ne_zero (Complex.ofReal_ne_zero.mpr hT_pos.ne')),
          Polynomial.natDegree_comp, hsub_d, hql_d, mul_one]
      have hQβ_m : Q_β.Monic := by
        dsimp [Q_β]
        rw [Polynomial.Monic, Polynomial.leadingCoeff,
          Polynomial.natDegree_C_mul (by push_cast; exact inv_ne_zero (Complex.ofReal_ne_zero.mpr hT_pos.ne')),
          Polynomial.coeff_C_mul, ← Polynomial.leadingCoeff,
          Polynomial.leadingCoeff_comp (by rw [hql_d]; norm_num),
          hsub_m.leadingCoeff, one_mul, hql_lc, hsub_d, ← Complex.ofReal_pow, hr_pow,
          ← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hT_pos.ne', Complex.ofReal_one]
      have hQβ_cv : ∀ c : ℂ, Q_β.derivative.IsRoot c → ‖Q_β.eval c‖ = 1 := by
        intro c hc
        have hd_eq : Q_β.derivative = C (T⁻¹ : ℂ) * (C (r : ℂ) * P_β.derivative.comp (C (r : ℂ) * X)) := by
          dsimp [Q_β]
          rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
            Polynomial.derivative_comp, Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
            Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
            Polynomial.derivative_X, mul_one]
        have hc_ev : Q_β.derivative.eval c = 0 := hc
        rw [hd_eq, eval_mul, eval_mul, eval_C, eval_C, eval_comp, eval_mul, eval_C, eval_X] at hc_ev
        have hc_root : P_β.derivative.IsRoot ((r : ℂ) * c) := by
          have hTne : (T⁻¹ : ℂ) ≠ 0 := by push_cast; exact inv_ne_zero (Complex.ofReal_ne_zero.mpr hT_pos.ne')
          have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
          exact (mul_eq_zero.mp ((mul_eq_zero.mp hc_ev).resolve_left hTne)).resolve_left hrne
        obtain ⟨cA, hcA⟩ := exists_roots_prod_of_monic
          (monic_monicDeriv hn2 hPβ_m hPβ_d) (natDegree_monicDeriv hn2 hPβ_m hPβ_d)
        have hprod := critPolyOfPoly_eq_prod hn2 hPβ_m hPβ_d hcA
        have hmd0 : (monicDeriv n P_β).eval ((r : ℂ) * c) = 0 := by
          rw [monicDeriv, eval_mul, eval_C, hc_root, mul_zero]
        rw [hcA, eval_prod, Finset.prod_eq_zero_iff] at hmd0
        obtain ⟨j₀, _, hj₀⟩ := hmd0
        have hrc_eq : (r : ℂ) * c = cA j₀ := sub_eq_zero.mp (by simpa using hj₀)
        have hcrit0 : (critPoly (a β)).eval (P_β.eval ((r : ℂ) * c)) = 0 := by
          change (critPolyOfPoly n P_β).eval _ = 0
          rw [hprod, eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hrc_eq])
        rw [ha_crit β hβ11, eval_prod, Finset.prod_eq_zero_iff] at hcrit0
        obtain ⟨k₀, _, hk₀⟩ := hcrit0
        have hev : P_β.eval ((r : ℂ) * c) = mobiusValC β (r_cv k₀) 1 :=
          sub_eq_zero.mp (by simpa using hk₀)
        have hβ11_n : ‖β‖ ≤ 11 / 20 := mem_closedBall_zero_iff.mp hβ11
        have hden_cv : 1 - β * (r_cv k₀ : ℂ) ≠ 0 := by
          have := mobiusValC_denom_ne_zero hβ11_n (hr_cv_mem k₀) (right_mem_Icc.mpr zero_le_one)
          simpa using this
        have hmob_eq : P_β.eval ((r : ℂ) * c) = (r_cv k₀ : ℂ) / (1 - β * (r_cv k₀ : ℂ)) := by
          rw [hev]; unfold mobiusValC; simp
        have hnorm_diff := mobius_circle_eq hβ_im hden_cv
        rw [← hmob_eq, hT_eq] at hnorm_diff
        have hQ_ev : Q_β.eval c = (T⁻¹ : ℂ) * (P_β.eval ((r : ℂ) * c) - w₀) := by
          dsimp [Q_β]; simp [eval_mul, eval_comp, eval_sub, eval_C, eval_X]
        rw [hQ_ev, norm_mul, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hT_pos.le),
          hnorm_diff, inv_mul_cancel₀ hT_pos.ne']
      have hH2_len : Erdos114.lemniscateLength Q_β ≤ ENNReal.ofReal (2 * Real.pi + 2 * (n : ℝ)) :=
        hH2 n hn Q_β hQβ_m hQβ_d hQβ_cv
      -- Disjoint injective C^1 curves `u_arc (m, j) t = r⁻¹ * Φ β (z_br m j t)` inside `lemniscate Q_β`
      let u_arc : Fin M × Fin n → ℝ → ℂ := fun p t => (r⁻¹ : ℂ) * Φ β (z_br p.1 p.2 t)
      let u'_arc : Fin M × Fin n → ℝ → ℂ := fun p t =>
        (r⁻¹ : ℂ) * ((1 - β * (t : ℂ)) ^ 2 * P_β.derivative.eval (Φ β (z_br p.1 p.2 t)))⁻¹
      let C_arc : Fin M × Fin n → Set ℂ := fun p => u_arc p '' Icc (a_pt k p.1) (b_pt k p.1)
      have hu_inj_all : ∀ p₁ p₂ : Fin M × Fin n,
          ∀ t₁ ∈ Icc (a_pt k p₁.1) (b_pt k p₁.1), ∀ t₂ ∈ Icc (a_pt k p₂.1) (b_pt k p₂.1),
          u_arc p₁ t₁ = u_arc p₂ t₂ → p₁ = p₂ ∧ t₁ = t₂ := by
        rintro ⟨m₁, j₁⟩ ⟨m₂, j₂⟩ t₁ ht₁ t₂ ht₂ heq
        dsimp only [u_arc] at heq
        have hΦ_eq := mul_left_cancel₀ (inv_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne')) heq
        have ht₁_icc : t₁ ∈ Icc (lo_pt k m₁) (hi_pt k m₁) :=
          ⟨(hlo_lt_a m₁).le.trans ht₁.1, ht₁.2.trans (hb_lt_hi m₁).le⟩
        have ht₂_icc : t₂ ∈ Icc (lo_pt k m₂) (hi_pt k m₂) :=
          ⟨(hlo_lt_a m₂).le.trans ht₂.1, ht₂.2.trans (hb_lt_hi m₂).le⟩
        have hev_mob : (t₁ : ℂ) / (1 - β * (t₁ : ℂ)) = (t₂ : ℂ) / (1 - β * (t₂ : ℂ)) := by
          have h1 := hΦ_eval β hβ_cb (z_br m₁ j₁ t₁) (hz_eval3 m₁ j₁ t₁ ht₁_icc)
          have h2 := hΦ_eval β hβ_cb (z_br m₂ j₂ t₂) (hz_eval3 m₂ j₂ t₂ ht₂_icc)
          rw [(hz_ev_ode m₁ j₁ t₁ ht₁_icc).1] at h1
          rw [(hz_ev_ode m₂ j₂ t₂ ht₂_icc).1] at h2
          rw [← h1, hΦ_eq, h2]
        have ht₁_3 : (t₁ : ℂ) ∈ closedBall (0 : ℂ) 3 := by
          rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]; exact hIcc_sub_3 m₁ ht₁_icc
        have ht₂_3 : (t₂ : ℂ) ∈ closedBall (0 : ℂ) 3 := by
          rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]; exact hIcc_sub_3 m₂ ht₂_icc
        have ht_eq : t₁ = t₂ := Complex.ofReal_inj.mp (mobius_eval_injOn (mem_closedBall_zero_iff.mp hβ_cb) ht₁_3 ht₂_3 hev_mob)
        subst ht_eq
        have hm_eq : m₁ = m₂ := by
          by_contra hne
          have h1 := (hsub_geom m₁).2.2 ht₁_icc
          have h2 := (hsub_geom m₂).2.2 ht₂_icc
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · have : p ⟨m₁.1 + 1, by omega⟩ ≤ p ⟨m₂.1, by omega⟩ := p.monotone (Fin.mk_le_mk.mpr (by omega))
            linarith [h1.2, h2.1]
          · have : p ⟨m₂.1 + 1, by omega⟩ ≤ p ⟨m₁.1, by omega⟩ := p.monotone (Fin.mk_le_mk.mpr (by omega))
            linarith [h2.2, h1.1]
        subst hm_eq
        have hj_eq : j₁ = j₂ := hz_inj m₁ t₁ ht₁_icc
          (hΦ_injOn β hβ_cb (hz_eval3 m₁ j₁ t₁ ht₁_icc) (hz_eval3 m₁ j₂ t₁ ht₁_icc) hΦ_eq)
        subst hj_eq
        exact ⟨rfl, rfl⟩
      have hu_lem : ∀ p : Fin M × Fin n, C_arc p ⊆ Erdos114.lemniscate Q_β := by
        rintro ⟨m, j⟩ _ ⟨t, ht, rfl⟩
        have ht_icc : t ∈ Icc (lo_pt k m) (hi_pt k m) :=
          ⟨(hlo_lt_a m).le.trans ht.1, ht.2.trans (hb_lt_hi m).le⟩
        have ht3 : ‖(t : ℂ)‖ ≤ 3 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact hIcc_sub_3 m ht_icc
        have hden : 1 - β * (t : ℂ) ≠ 0 :=
          norm_ne_zero_iff.mp (by linarith [(norm_mobius_eval_le_30 (mem_closedBall_zero_iff.mp hβ_cb) ht3).1])
        have hQ_ev : Q_β.eval (u_arc (m, j) t) =
            (T⁻¹ : ℂ) * (P_β.eval (Φ β (z_br m j t)) - w₀) := by
          dsimp [Q_β, u_arc]
          simp only [eval_mul, eval_comp, eval_sub, eval_C, eval_X]
          rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne'), one_mul]
        change ‖Q_β.eval (u_arc (m, j) t)‖ = 1
        rw [hQ_ev, hΦ_eval β hβ_cb (z_br m j t) (hz_eval3 m j t ht_icc), (hz_ev_ode m j t ht_icc).1,
          norm_mul, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hT_pos.le),
          mobius_circle_eq hβ_im hden, hT_eq, inv_mul_cancel₀ hT_pos.ne']
      have hu_meas : ∀ p : Fin M × Fin n, MeasurableSet (C_arc p) := fun p => by
        have hb := hΦ_branch β hβ_cb p.1 p.2
        have hcont : ContinuousOn (u_arc p) (Icc (a_pt k p.1) (b_pt k p.1)) := by
          intro t ht
          have ht_ioo : t ∈ Ioo (lo_pt k p.1) (hi_pt k p.1) :=
            ⟨(hlo_lt_a p.1).trans_le ht.1, ht.2.trans_lt (hb_lt_hi p.1)⟩
          exact ((hasDerivAt_const t ((r⁻¹ : ℂ))).mul (hb.1 t ht_ioo)).continuousAt.continuousWithinAt
        exact (isCompact_Icc.image_of_continuousOn hcont).isClosed.measurableSet
      have hu_disj : ((Finset.univ : Finset (Fin M × Fin n)) : Set (Fin M × Fin n)).PairwiseDisjoint C_arc := by
        intro p₁ _ p₂ _ hne
        apply disjoint_left.mpr
        rintro z ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
        exact hne (hu_inj_all p₁ p₂ t₁ ht₁ t₂ ht₂ heq.symm).1
      have hH_sum : ∑ p : Fin M × Fin n, (μH[1] : Measure ℂ) (C_arc p) =
          ∑ p : Fin M × Fin n, ENNReal.ofReal (r⁻¹ * ∫ t in (a_pt k p.1)..(b_pt k p.1),
            ‖g_fn (z_br p.1 p.2 t) β‖ * ‖F.derivative.eval (z_br p.1 p.2 t)‖⁻¹) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        have hb := hΦ_branch β hβ_cb p.1 p.2
        have hsub : Icc (a_pt k p.1) (b_pt k p.1) ⊆ Ioo (lo_pt k p.1) (hi_pt k p.1) := fun t ht =>
          ⟨(hlo_lt_a p.1).trans_le ht.1, ht.2.trans_lt (hb_lt_hi p.1)⟩
        have hder : ∀ t ∈ Icc (a_pt k p.1) (b_pt k p.1), HasDerivAt (u_arc p) (u'_arc p t) t :=
          fun t ht => (hb.1 t (hsub ht)).const_mul (r⁻¹ : ℂ)
        have hcont' : ContinuousOn (u'_arc p) (Icc (a_pt k p.1) (b_pt k p.1)) :=
          continuousOn_const.mul (hb.2.continuousOn.mono hsub)
        have hinj : InjOn (u_arc p) (Icc (a_pt k p.1) (b_pt k p.1)) := fun t₁ ht₁ t₂ ht₂ heq =>
          (hu_inj_all p p t₁ ht₁ t₂ ht₂ heq).2
        rw [hausdorffMeasure_one_image_Icc_eq_integral (hsub_geom p.1).1.le hinj hder hcont']
        congr 1
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le (hsub_geom p.1).1.le] at ht
        dsimp [u'_arc]
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          hg_norm_beta β hβ_cb p.1 p.2 t ht]
      have hmeasure_le : ∑ p : Fin M × Fin n, (μH[1] : Measure ℂ) (C_arc p) ≤
          ENNReal.ofReal (2 * Real.pi + 2 * (n : ℝ)) := by
        rw [← MeasureTheory.measure_biUnion_finset hu_disj fun p _ => hu_meas p]
        calc (μH[1] : Measure ℂ) (⋃ p ∈ (Finset.univ : Finset (Fin M × Fin n)), C_arc p)
            ≤ (μH[1] : Measure ℂ) (Erdos114.lemniscate Q_β) :=
              measure_mono (Set.iUnion₂_subset fun p _ => hu_lem p)
          _ = Erdos114.lemniscateLength Q_β := rfl
          _ ≤ ENNReal.ofReal (2 * Real.pi + 2 * (n : ℝ)) := hH2_len
      rw [hH_sum, ← ENNReal.ofReal_sum_of_nonneg (fun p _ => mul_nonneg (inv_nonneg.mpr hr_pos.le)
        (intervalIntegral.integral_nonneg (hsub_geom p.1).1.le fun _ _ =>
          mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _))))] at hmeasure_le
      have hreal_le : ∑ p : Fin M × Fin n, r⁻¹ * ∫ t in (a_pt k p.1)..(b_pt k p.1),
          ‖g_fn (z_br p.1 p.2 t) β‖ * ‖F.derivative.eval (z_br p.1 p.2 t)‖⁻¹ ≤
          2 * Real.pi + 2 * (n : ℝ) :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmeasure_le
      rw [← Finset.mul_sum, ← le_div_iff₀' (inv_pos.mpr hr_pos), div_inv_eq_mul] at hreal_le
      rw [Fintype.sum_prod_type] at hreal_le
      exact hreal_le
    -- Integrate over `φ ∈ 0..(2π)` and combine with `circle_jordan_integral`
    have hint_lhs : IntervalIntegrable (fun φ => ∑ m : Fin M, ∑ j : Fin n,
        ∫ t in (a_pt k m)..(b_pt k m),
          ‖g_fn (z_br m j t) (β_c φ)‖ * ‖F.derivative.eval (z_br m j t)‖⁻¹) volume 0 (2 * Real.pi) := by
      rw [show (fun φ => ∑ m : Fin M, ∑ j : Fin n, ∫ t in (a_pt k m)..(b_pt k m),
            ‖g_fn (z_br m j t) (β_c φ)‖ * ‖F.derivative.eval (z_br m j t)‖⁻¹) =
          (∑ m : Fin M, fun φ => ∑ j : Fin n, ∫ t in (a_pt k m)..(b_pt k m),
            ‖g_fn (z_br m j t) (β_c φ)‖ * ‖F.derivative.eval (z_br m j t)‖⁻¹) by ext φ; simp]
      refine IntervalIntegrable.sum Finset.univ fun m _ => ?_
      rw [show (fun φ => ∑ j : Fin n, ∫ t in (a_pt k m)..(b_pt k m),
            ‖g_fn (z_br m j t) (β_c φ)‖ * ‖F.derivative.eval (z_br m j t)‖⁻¹) =
          (∑ j : Fin n, fun φ => ∫ t in (a_pt k m)..(b_pt k m),
            ‖g_fn (z_br m j t) (β_c φ)‖ * ‖F.derivative.eval (z_br m j t)‖⁻¹) by ext φ; simp]
      refine IntervalIntegrable.sum Finset.univ fun j _ => ?_
      have hG_int_m : Integrable (fun p : ℝ × ℝ =>
          ‖g_fn (z_br m j p.1) (β_c p.2)‖ * ‖F.derivative.eval (z_br m j p.1)‖⁻¹)
          ((volume.restrict (uIoc (a_pt k m) (b_pt k m))).prod (volume.restrict (uIoc (0 : ℝ) (2 * Real.pi)))) := by
        rw [Measure.prod_restrict]; exact hG_int_prod m j
      have hip := hG_int_m.integral_prod_right
      rw [uIoc_of_le Real.two_pi_pos.le, uIoc_of_le (hsub_geom m).1.le] at hip
      have hip' : IntegrableOn (fun φ => ∫ t in (a_pt k m)..(b_pt k m),
          ‖g_fn (z_br m j t) (β_c φ)‖ * ‖F.derivative.eval (z_br m j t)‖⁻¹) (Ioc 0 (2 * Real.pi)) := by
        simp_rw [← intervalIntegral.integral_of_le (hsub_geom m).1.le] at hip
        exact hip
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr hip'
    have hint_rhs : IntervalIntegrable (fun φ : ℝ =>
        (2 * Real.pi + 2 * (n : ℝ)) * (2 / |Real.sin φ|) ^ (1 / (n : ℝ))) volume 0 (2 * Real.pi) :=
      (intervalIntegrable_sin_rpow hn).const_mul _
    have hmono_phi : ∫ φ in (0 : ℝ)..(2 * Real.pi), ∑ m : Fin M, ∑ j : Fin n,
        ∫ t in (a_pt k m)..(b_pt k m),
          ‖g_fn (z_br m j t) (β_c φ)‖ * ‖F.derivative.eval (z_br m j t)‖⁻¹ ≤
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (2 * Real.pi + 2 * (n : ℝ)) * (2 / |Real.sin φ|) ^ (1 / (n : ℝ)) := by
      refine intervalIntegral.integral_mono_ae_restrict Real.two_pi_pos.le hint_lhs hint_rhs ?_
      dsimp only [Filter.EventuallyLE]
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      have hbad_zero : volume ({0, Real.pi, 2 * Real.pi} : Set ℝ) = 0 :=
        (((Set.finite_singleton (2 * Real.pi)).insert Real.pi).insert 0).measure_zero _
      refine ae_iff.mpr (measure_mono_null (fun φ hnot => ?_) hbad_zero)
      by_contra hmem
      apply hnot
      rintro ⟨hφ_ge, hφ_le⟩
      have hne_0 : φ ≠ 0 := fun h => hmem (Or.inl h)
      have hne_pi : φ ≠ Real.pi := fun h => hmem (Or.inr (Or.inl h))
      have hne_2pi : φ ≠ 2 * Real.pi := fun h => hmem (Or.inr (Or.inr h))
      have hφ_gt : 0 < φ := lt_of_le_of_ne hφ_ge hne_0.symm
      have hsin_ne : Real.sin φ ≠ 0 := by
        intro hsin0
        obtain ⟨m_int, hm_int⟩ := Real.sin_eq_zero_iff.mp hsin0
        have hm_pos : (0 : ℝ) < (m_int : ℝ) := by
          have : 0 < (m_int : ℝ) * Real.pi := by linarith
          exact pos_of_mul_pos_left this Real.pi_pos.le
        have hm_lt : (m_int : ℝ) < 2 := by
          have : (m_int : ℝ) * Real.pi < 2 * Real.pi := by linarith [lt_of_le_of_ne hφ_le hne_2pi]
          exact lt_of_mul_lt_mul_right this Real.pi_pos.le
        have hm_z1 : (0 : ℤ) < m_int := by exact_mod_cast hm_pos
        have hm_z2 : m_int < (2 : ℤ) := by exact_mod_cast hm_lt
        have : m_int = 1 := by omega
        subst this
        push_cast at hm_int
        exact hne_pi (by linarith [hm_int])
      exact hslice_H2 φ ⟨hφ_gt, lt_of_le_of_ne hφ_le hne_2pi⟩ hsin_ne
    have hcirc := circle_jordan_integral hn
    rw [intervalIntegral.integral_const_mul] at hmono_phi
    have hpi_inv_nn : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := inv_nonneg.mpr Real.two_pi_pos.le
    have havg_le : (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), ∑ m : Fin M, ∑ j : Fin n,
        ∫ t in (a_pt k m)..(b_pt k m),
          ‖g_fn (z_br m j t) (β_c φ)‖ * ‖F.derivative.eval (z_br m j t)‖⁻¹ ≤ 5 * (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hmono_phi hpi_inv_nn
      rw [← mul_assoc] at h1
      exact h1.trans hcirc
    have havg_nn : 0 ≤ (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), ∑ m : Fin M, ∑ j : Fin n,
        ∫ t in (a_pt k m)..(b_pt k m),
          ‖g_fn (z_br m j t) (β_c φ)‖ * ‖F.derivative.eval (z_br m j t)‖⁻¹ := by
      refine mul_nonneg hpi_inv_nn (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun φ _ => ?_)
      exact Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun j _ =>
        intervalIntegral.integral_nonneg (hsub_geom m).1.le fun _ _ =>
          mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _))
    have hprod_bound : (e_cs + e_cs ^ 2) * ((2 * Real.pi)⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi), ∑ m : Fin M, ∑ j : Fin n,
          ∫ t in (a_pt k m)..(b_pt k m),
            ‖g_fn (z_br m j t) (β_c φ)‖ * ‖F.derivative.eval (z_br m j t)‖⁻¹) ≤
        (5 * τ) * (5 * (n : ℝ)) :=
      mul_le_mul he_cs_le havg_le havg_nn (by positivity)
    linarith [hparseval_step]
  -- Step 7: Exhaust `Ib \ S_crit` by `K_set k` and pass to the limit via Dominated Convergence
  let Bad_S : Set ℂ := (fun t : ℝ => (t : ℂ)) '' (S_crit : Set ℝ)
  have hBad_S_fin : Bad_S.Finite := S_crit.finite_toSet.image _
  have hK_mono : Monotone K_set := by
    intro k₁ k₂ hk w ⟨him, m, hm⟩
    refine ⟨him, m, ?_⟩
    have hε_le : ε_pt k₂ m ≤ ε_pt k₁ m := by
      dsimp [ε_pt]
      exact min_le_min le_rfl (one_div_le_one_div_of_le (by positivity) (by gcongr))
    exact ⟨by dsimp [a_pt]; linarith [hm.1], by dsimp [b_pt]; linarith [hm.2]⟩
  have hK_exhaust : ∀ w : ℂ, w ∈ Ib → w ∉ Bad_S → ∃ k : ℕ, w ∈ K_set k := by
    intro w ⟨him, hw3⟩ hw_nBad
    have hre_nS : w.re ∉ S_crit := by
      intro hs
      exact hw_nBad ⟨w.re, hs, Complex.ext rfl (by simp [him])⟩
    have hw_ab := abs_le.mp hw3
    have hre_lt3 : w.re < 3 := lt_of_le_of_ne hw_ab.2 fun h => hre_nS (by rw [h]; exact hS_3)
    have h3_lt_re : -3 < w.re := lt_of_le_of_ne hw_ab.1 fun h => hre_nS (by rw [← h]; exact hS_m3)
    let S_abv : Finset (Fin (M + 1)) := Finset.univ.filter fun j => w.re < p j
    have hS_ne : S_abv.Nonempty := ⟨⟨M, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hpM]⟩⟩
    let j₀ : Fin (M + 1) := S_abv.min' hS_ne
    have hj₀_spec : w.re < p j₀ := (Finset.mem_filter.mp (S_abv.min'_mem hS_ne)).2
    have hj₀_pos : 0 < j₀.1 := by
      by_contra h0
      have hj0 : j₀ = ⟨0, Nat.succ_pos M⟩ := Fin.ext (Nat.eq_zero_of_not_pos h0)
      rw [hj0, hp0] at hj₀_spec
      linarith
    let m : Fin M := ⟨j₀.1 - 1, by omega⟩
    have hm_lt : (⟨m.1, by omega⟩ : Fin (M + 1)) < j₀ := by change m.1 < j₀.1; dsimp [m]; omega
    have hm_nmem : (⟨m.1, by omega⟩ : Fin (M + 1)) ∉ S_abv := fun hm =>
      not_lt_of_ge (Finset.min'_le S_abv _ hm) hm_lt
    have hm_le : p ⟨m.1, by omega⟩ ≤ w.re := by
      by_contra hlt
      rw [not_le] at hlt
      exact hm_nmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    have hm_lt_w : p ⟨m.1, by omega⟩ < w.re := lt_of_le_of_ne hm_le fun h => hre_nS (by rw [← h]; exact hp_mem _)
    have hw_lt_m1 : w.re < p ⟨m.1 + 1, by omega⟩ := by
      have : (⟨m.1 + 1, by omega⟩ : Fin (M + 1)) = j₀ := Fin.ext (by dsimp [m]; omega)
      rw [this]; exact hj₀_spec
    let δ : ℝ := min (w.re - p ⟨m.1, by omega⟩) (p ⟨m.1 + 1, by omega⟩ - w.re)
    have hδ : 0 < δ := lt_min (sub_pos.mpr hm_lt_w) (sub_pos.mpr hw_lt_m1)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    have hk_le : ε_pt k m ≤ 1 / ((k : ℝ) + 1) := min_le_right _ _
    refine ⟨k, him, m, ?_, ?_⟩
    · dsimp [a_pt]; linarith [hk_le.trans_lt hk, min_le_left (w.re - p ⟨m.1, by omega⟩) (p ⟨m.1 + 1, by omega⟩ - w.re)]
    · dsimp [b_pt]; linarith [hk_le.trans_lt hk, min_le_right (w.re - p ⟨m.1, by omega⟩) (p ⟨m.1 + 1, by omega⟩ - w.re)]
  have hfin_pre : ∀ {Q : ℂ[X]}, Q.Monic → Q.natDegree = n → ∀ {S : Set ℂ}, S.Finite →
      {z : ℂ | Q.eval z ∈ S}.Finite := by
    intro Q _ hQd S hS
    have h1 : ∀ w : ℂ, {z : ℂ | Q.eval z = w}.Finite := fun w => by
      have hq_ne : Q - C w ≠ 0 := by
        have hd : (Q - C w).natDegree = n := by rw [Polynomial.natDegree_sub_C, hQd]
        intro h0; rw [h0, Polynomial.natDegree_zero] at hd; omega
      refine (Q - C w).roots.toFinset.finite_toSet.subset fun z hz => ?_
      exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr (by rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero]; exact hz)))
    rw [show {z : ℂ | Q.eval z ∈ S} = ⋃ w ∈ S, {z : ℂ | Q.eval z = w} by ext z; simp]
    exact hS.biUnion fun w _ => h1 w
  have hPre_F_fin : {z : ℂ | F.eval z ∈ Bad_S}.Finite := hfin_pre hFm hFd hBad_S_fin
  have hPre_P1_fin : {z : ℂ | (P 1).eval z ∈ Mb_fn '' Bad_S}.Finite :=
    hfin_pre hP1m hP1d (hBad_S_fin.image Mb_fn)
  have htend_F : Tendsto (fun k => D_fn (N_fn F (K_set k))) atTop (𝓝 (D_fn (N_fn F Ib_fn))) := by
    have htend_h : ∀ θ ∈ U_theta n,
        Tendsto (fun k => ∫ h : ℝ, N_fn F (K_set k) θ h) atTop (𝓝 (∫ h : ℝ, N_fn F Ib_fn θ h)) := by
      intro θ hθ
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (N_fn F Ib_fn θ)
        (fun k => ((hK_defect k).2.1.1 θ hθ).aestronglyMeasurable)
        (hDI_F_Ib.1 θ hθ)
        (fun k => ae_of_all volume fun h => by
          dsimp only [N_fn]
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast Set.ncard_le_ncard
            (show {x : ℝ | F.eval (linePt θ h x) ∈ K_set k} ⊆ {x : ℝ | F.eval (linePt θ h x) ∈ Ib_fn} from
              fun x hx => hIb_eq ▸ hK_sub_Ib k hx)
            ((N_Rset_finite_and_le hn1 hFm hFd hθ h).1.subset fun x (hx : F.eval (linePt θ h x) ∈ Ib_fn) => by
              rw [hIb_eq] at hx; exact hx.1))
        ?_
      let bad_h : Set ℝ := (fun z : ℂ => (z * Complex.exp (-(θ : ℂ) * Complex.I)).im) '' {z : ℂ | F.eval z ∈ Bad_S}
      have hbad_zero : volume bad_h = 0 := (hPre_F_fin.image _).measure_zero _
      refine ae_iff.mpr (measure_mono_null (fun h hnot => ?_) hbad_zero)
      by_contra hmem
      apply hnot
      classical
      let A : Set ℝ := {x : ℝ | F.eval (linePt θ h x) ∈ Ib_fn}
      have hA_fin : A.Finite := (N_Rset_finite_and_le hn1 hFm hFd hθ h).1.subset fun x hx => by
        dsimp only [A] at hx; rw [hIb_eq] at hx; exact hx.1
      have hA_cov : ∀ x ∈ A, ∃ k_x : ℕ, F.eval (linePt θ h x) ∈ K_set k_x := by
        intro x hx
        have hnotB : F.eval (linePt θ h x) ∉ Bad_S := by
          intro hB
          apply hmem
          refine ⟨linePt θ h x, hB, ?_⟩
          dsimp [linePt]; rw [mul_right_comm, ← Complex.exp_add]; simp
        exact hK_exhaust _ (hIb_eq ▸ hx) hnotB
      choose k_fn hk_fn using hA_cov
      let K_max : ℕ := hA_fin.toFinset.sup fun x => if hx : x ∈ A then k_fn x hx else 0
      refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨K_max, fun k hk => ?_⟩)
      have heq_set : {x : ℝ | F.eval (linePt θ h x) ∈ K_set k} = A := by
        ext x; constructor
        · intro hx; change F.eval (linePt θ h x) ∈ Ib_fn; exact hIb_eq ▸ hK_sub_Ib k hx
        · intro hx
          have hk_le : k_fn x hx ≤ K_max := by
            have h1 := Finset.le_sup (f := fun y => if hy : y ∈ A then k_fn y hy else 0)
              (hA_fin.mem_toFinset.mpr hx)
            simpa [dif_pos hx] using h1
          exact hK_mono (hk_le.trans hk) (hk_fn x hx)
      dsimp only [N_fn]; dsimp only [A, linePt] at heq_set; rw [heq_set]
    dsimp [D_fn]
    refine (MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun θ => ∫ h : ℝ, N_fn F Ib_fn θ h)
      (fun k => (hK_defect k).2.1.2.aestronglyMeasurable)
      hDI_F_Ib.2
      (fun k => by
        filter_upwards [ae_mem_U_theta hn0] with θ hθ
        have hnn : 0 ≤ ∫ h : ℝ, N_fn F (K_set k) θ h :=
          integral_nonneg fun _ => Nat.cast_nonneg _
        rw [Real.norm_of_nonneg hnn]
        exact integral_mono ((hK_defect k).2.1.1 θ hθ) (hDI_F_Ib.1 θ hθ) fun h => by
          dsimp only [N_fn]
          exact_mod_cast Set.ncard_le_ncard
            (show {x : ℝ | F.eval (linePt θ h x) ∈ K_set k} ⊆ {x : ℝ | F.eval (linePt θ h x) ∈ Ib_fn} from
              fun x hx => hIb_eq ▸ hK_sub_Ib k hx)
            ((N_Rset_finite_and_le hn1 hFm hFd hθ h).1.subset fun x (hx : F.eval (linePt θ h x) ∈ Ib_fn) => by
              rw [hIb_eq] at hx; exact hx.1))
      ((ae_mem_U_theta hn0).mono fun θ hθ => htend_h θ hθ)).const_mul _
  have htend_P1 : Tendsto (fun k => D_fn (N_fn (P 1) (Mb_fn '' K_set k))) atTop
      (𝓝 (D_fn (N_fn (P 1) (Mb_fn '' Ib_fn)))) := by
    have htend_h : ∀ θ ∈ U_theta n,
        Tendsto (fun k => ∫ h : ℝ, N_fn (P 1) (Mb_fn '' K_set k) θ h) atTop
          (𝓝 (∫ h : ℝ, N_fn (P 1) (Mb_fn '' Ib_fn) θ h)) := by
      intro θ hθ
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (N_fn (P 1) (Mb_fn '' Ib_fn) θ)
        (fun k => ((hK_defect k).1.1 θ hθ).aestronglyMeasurable)
        (hDI_P1_Ib.1 θ hθ)
        (fun k => ae_of_all volume fun h => by
          dsimp only [N_fn]
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast Set.ncard_le_ncard
            (show {x : ℝ | (P 1).eval (linePt θ h x) ∈ Mb_fn '' K_set k} ⊆
                {x : ℝ | (P 1).eval (linePt θ h x) ∈ Mb_fn '' Ib_fn} from
              fun x ⟨w, hw, hwe⟩ => ⟨w, hIb_eq ▸ hK_sub_Ib k hw, hwe⟩)
            ((N_Mb_Rset_finite_and_le hτ0 hn1 hP1m hP1d θ h).1.subset
              fun x (hx : (P 1).eval (linePt θ h x) ∈ Mb_fn '' Ib_fn) => by
                rcases hx with ⟨w, hw, hwe⟩; rw [hIb_eq] at hw; exact ⟨w, hw.1, hwe⟩))
        ?_
      let bad_h : Set ℝ := (fun z : ℂ => (z * Complex.exp (-(θ : ℂ) * Complex.I)).im) ''
        {z : ℂ | (P 1).eval z ∈ Mb_fn '' Bad_S}
      have hbad_zero : volume bad_h = 0 := (hPre_P1_fin.image _).measure_zero _
      refine ae_iff.mpr (measure_mono_null (fun h hnot => ?_) hbad_zero)
      by_contra hmem
      apply hnot
      classical
      let A : Set ℝ := {x : ℝ | (P 1).eval (linePt θ h x) ∈ Mb_fn '' Ib_fn}
      have hA_fin : A.Finite := (N_Mb_Rset_finite_and_le hτ0 hn1 hP1m hP1d θ h).1.subset fun x hx => by
        dsimp only [A] at hx; rcases hx with ⟨w, hw, hwe⟩; rw [hIb_eq] at hw; exact ⟨w, hw.1, hwe⟩
      have hA_cov : ∀ x ∈ A, ∃ k_x : ℕ, (P 1).eval (linePt θ h x) ∈ Mb_fn '' K_set k_x := by
        rintro x ⟨w, hw_Ib, hw_eq⟩
        have hw_nB : w ∉ Bad_S := by
          intro hB
          apply hmem
          refine ⟨linePt θ h x, ⟨w, hB, hw_eq⟩, ?_⟩
          dsimp [linePt]; rw [mul_right_comm, ← Complex.exp_add]; simp
        obtain ⟨k_x, hk_x⟩ := hK_exhaust w (hIb_eq ▸ hw_Ib) hw_nB
        exact ⟨k_x, w, hk_x, hw_eq⟩
      choose k_fn hk_fn using hA_cov
      let K_max : ℕ := hA_fin.toFinset.sup fun x => if hx : x ∈ A then k_fn x hx else 0
      refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨K_max, fun k hk => ?_⟩)
      have heq_set : {x : ℝ | (P 1).eval (linePt θ h x) ∈ Mb_fn '' K_set k} = A := by
        ext x; constructor
        · rintro ⟨w, hw, hwe⟩; exact ⟨w, hIb_eq ▸ hK_sub_Ib k hw, hwe⟩
        · intro hx
          have hk_le : k_fn x hx ≤ K_max := by
            have h1 := Finset.le_sup (f := fun y => if hy : y ∈ A then k_fn y hy else 0)
              (hA_fin.mem_toFinset.mpr hx)
            simpa [dif_pos hx] using h1
          rcases hk_fn x hx with ⟨w, hw_k, hwe⟩
          exact ⟨w, hK_mono (hk_le.trans hk) hw_k, hwe⟩
      dsimp only [N_fn]; dsimp only [A, linePt] at heq_set; rw [heq_set]
    dsimp [D_fn]
    refine (MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun θ => ∫ h : ℝ, N_fn (P 1) (Mb_fn '' Ib_fn) θ h)
      (fun k => (hK_defect k).1.2.aestronglyMeasurable)
      hDI_P1_Ib.2
      (fun k => by
        filter_upwards [ae_mem_U_theta hn0] with θ hθ
        have hnn : 0 ≤ ∫ h : ℝ, N_fn (P 1) (Mb_fn '' K_set k) θ h :=
          integral_nonneg fun _ => Nat.cast_nonneg _
        rw [Real.norm_of_nonneg hnn]
        exact integral_mono ((hK_defect k).1.1 θ hθ) (hDI_P1_Ib.1 θ hθ) fun h => by
          dsimp only [N_fn]
          exact_mod_cast Set.ncard_le_ncard
            (show {x : ℝ | (P 1).eval (linePt θ h x) ∈ Mb_fn '' K_set k} ⊆
                {x : ℝ | (P 1).eval (linePt θ h x) ∈ Mb_fn '' Ib_fn} from
              fun x ⟨w, hw, hwe⟩ => ⟨w, hIb_eq ▸ hK_sub_Ib k hw, hwe⟩)
            ((N_Mb_Rset_finite_and_le hτ0 hn1 hP1m hP1d θ h).1.subset
              fun x (hx : (P 1).eval (linePt θ h x) ∈ Mb_fn '' Ib_fn) => by
                rcases hx with ⟨w, hw, hwe⟩; rw [hIb_eq] at hw; exact ⟨w, hw.1, hwe⟩))
      ((ae_mem_U_theta hn0).mono fun θ hθ => htend_h θ hθ)).const_mul _
  have hdiff_25 : D_fn (N_fn (P 1) (Mb_fn '' Ib_fn)) - D_fn (N_fn F Ib_fn) ≤ 25 * (n : ℝ) * τ :=
    le_of_tendsto (htend_P1.sub htend_F) (Eventually.of_forall fun k => (hK_defect k).2.2)
  have hdiff_40 : D_fn (fun θ h => N_fn (P 1) (Mb_fn '' Ib_fn) θ h - N_fn F Ib_fn θ h) ≤ 40 * (n : ℝ) * τ := by
    have hsub_eq : D_fn (fun θ h => N_fn (P 1) (Mb_fn '' Ib_fn) θ h - N_fn F Ib_fn θ h) =
        D_fn (N_fn (P 1) (Mb_fn '' Ib_fn)) - D_fn (N_fn F Ib_fn) := by
      change CurvH1H2Helpers.D_fn _ = CurvH1H2Helpers.D_fn _ - CurvH1H2Helpers.D_fn _
      exact D_fn_sub hn0 hDI_P1_Ib hDI_F_Ib
    rw [hsub_eq]
    have hnt_nn : 0 ≤ (n : ℝ) * τ := mul_nonneg (Nat.cast_nonneg n) hτ0.le
    linarith
  exact ⟨(ae_mem_U_theta hn0).mono fun θ hθ => hDI_diff_Ib.1 θ hθ, hDI_diff_Ib.2, hdiff_40⟩

end MainProof

end CurvH2H1Helpers

theorem OMA.solution :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 :=
  CurvH2H1Helpers.prove_solution_aux
